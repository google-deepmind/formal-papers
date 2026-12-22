module

public import PaperLib.Analysis.ODE.FilippovSignum
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.ODE.QuasiFejer
import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Continuous-Time Signed Power Calculus and Fast-Terminal Finite-Time Lyapunov Comparison

This module develops continuous-time analytical infrastructure for terminal and fast-terminal
sliding mode control:

1. **Signed fractional power calculus** (`SlidingMode.signedRpow`): the odd signed power map
   $\lceil x \rfloor^p = |x|^p \mathrm{sgn}(x)$ built from `ODE.scalarSgn`, algebraic evaluation
   and scaling laws, two-sided inversion between $\lceil \cdot \rfloor^\gamma$ and
   $\lceil \cdot \rfloor^{1/\gamma}$ for $\gamma > 0$, global continuity and strict monotonicity
   for $p > 0$, and global $C^1$ differentiability on $\mathbb{R}$ with classical derivative
   $\gamma |x|^{\gamma - 1}$ for $\gamma > 1$.
2. **Euclidean $\ell^2$–$\ell^{1+\rho}$ norm comparison**
   (`SlidingMode.norm_rpow_one_add_le_sum_abs_rpow`, `SlidingMode.norm_le_sum_abs`): dimension-free
   upper bound $\|z\|_2^{1+\rho} \le \sum_i |z_i|^{1+\rho}$ on `EuclideanSpace ℝ ι` for
   $0 \le \rho \le 1$, specializing at $\rho = 0$ to $\|z\|_2 \le \sum_i |z_i|$.
3. **Fast-terminal Bernoulli finite-time Lyapunov comparison**
   (`SlidingMode.bernoulliSettlingTime`, `SlidingMode.antitoneOn_of_ae_deriv_le_bernoulli`,
   `SlidingMode.eq_zero_of_ge_of_ae_deriv_le_bernoulli`,
   `SlidingMode.euclidean_eq_zero_of_ge_of_ae_inner_deriv_le`): antitonicity and exact finite-time
   extinction at $t_0 + \frac{1}{\alpha(1-q)} \log\bigl(1 + \frac{\alpha}{\beta} V(t_0)^{1-q}\bigr)$
   for locally absolutely continuous nonnegative trajectories obeying
   $\dot{V} \le -\alpha V - \beta V^q$ almost everywhere ($0 < q < 1$), together with the
   Euclidean fast-terminal reaching corollary for
   $\langle S, \dot{S} \rangle \le -k_1 \|S\|^2 - k_2 \|S\|^{1+\rho}$.
4. **Nonsingular terminal sliding manifold reduced extinction**
   (`SlidingMode.ntsm_reduced_ae_deriv_eq`, `SlidingMode.ntsm_reduced_eq_zero_of_ge`): inversion of
   $z_1(t) + \beta^{-1} \lceil \dot{z}_1(t) \rfloor^\gamma = 0$ ($\beta > 0$, $\gamma > 1$) to
   $\dot{z}_1(t) = -\beta^{1/\gamma} \lceil z_1(t) \rfloor^{1/\gamma}$ almost everywhere and exact
   extinction by time
   $t_0 + \frac{\gamma}{\gamma - 1} |z_1(t_0)|^{(\gamma - 1)/\gamma} / \beta^{1/\gamma}$.
5. **Nontrivial witnesses and sharpness** (`SlidingMode.exists_bernoulli_finiteTime_witness`,
   `SlidingMode.exists_linear_decay_pos_for_all_time`): explicit positive finite-time Bernoulli
   trajectory alongside $C^1$ regularity of $\lceil \cdot \rfloor^{3/2}$, and exponential
   positivity counterexample when $\beta = 0$.

## Main declarations

- `SlidingMode.signedRpow`, `SlidingMode.signedRpow_def`, `SlidingMode.signedRpow_zero`,
  `SlidingMode.signedRpow_of_pos`, `SlidingMode.signedRpow_of_neg`, `SlidingMode.signedRpow_neg`,
  `SlidingMode.signedRpow_mul_of_pos`, `SlidingMode.abs_signedRpow`, `SlidingMode.mul_signedRpow`,
  `SlidingMode.signedRpow_inv_signedRpow`, `SlidingMode.signedRpow_signedRpow_inv`,
  `SlidingMode.continuous_signedRpow`, `SlidingMode.strictMono_signedRpow`,
  `SlidingMode.hasDerivAt_signedRpow`, `SlidingMode.contDiff_signedRpow_one`.
- `SlidingMode.norm_rpow_one_add_le_sum_abs_rpow`, `SlidingMode.norm_le_sum_abs`.
- `SlidingMode.bernoulliSettlingTime`, `SlidingMode.bernoulliSettlingTime_def`,
  `SlidingMode.bernoulliSettlingTime_nonneg`, `SlidingMode.bernoulliSettlingTime_zero`,
  `SlidingMode.antitoneOn_of_ae_deriv_le_bernoulli`,
  `SlidingMode.eq_zero_of_ge_of_ae_deriv_le_bernoulli`,
  `SlidingMode.euclidean_eq_zero_of_ge_of_ae_inner_deriv_le`.
- `SlidingMode.ntsm_reduced_ae_deriv_eq`, `SlidingMode.ntsm_reduced_eq_zero_of_ge`.
- `SlidingMode.exists_bernoulli_finiteTime_witness`,
  `SlidingMode.exists_linear_decay_pos_for_all_time`.

## References

* Shyam Kamal, Baby Diana, Sunidhi Pandey, Sandip Ghosh, Thach Ngoc Dinh, *Robust Constrained
  Optimization via Sliding Mode Control*, arXiv:2604.27587 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace SlidingMode

/-! ### 1. Signed Power Map and Global $C^1$ Calculus -/

section SignedRpow

/-- Signed real power map $\lceil x \rfloor^p := |x|^p \mathrm{sgn}(x)$, taking value `0` at
`x = 0` for all `p : ℝ`. -/
noncomputable def signedRpow (p x : ℝ) : ℝ :=
  |x| ^ p * ODE.scalarSgn x

/-- Definitional unfolding of `SlidingMode.signedRpow`. -/
theorem signedRpow_def (p x : ℝ) :
    signedRpow p x = |x| ^ p * ODE.scalarSgn x := rfl

@[simp, grind =]
theorem signedRpow_zero (p : ℝ) : signedRpow p 0 = 0 := by
  rw [signedRpow_def, ODE.scalarSgn_zero, mul_zero]

/-- On `(0, ∞)`, `SlidingMode.signedRpow p x` coincides with `x ^ p`. -/
theorem signedRpow_of_pos {p x : ℝ} (hx : 0 < x) : signedRpow p x = x ^ p := by
  rw [signedRpow_def, ODE.scalarSgn_of_pos hx, abs_of_pos hx, mul_one]

/-- On `(-∞, 0)`, `SlidingMode.signedRpow p x` coincides with `-((-x) ^ p)`. -/
theorem signedRpow_of_neg {p x : ℝ} (hx : x < 0) : signedRpow p x = -((-x) ^ p) := by
  rw [signedRpow_def, ODE.scalarSgn_of_neg hx, abs_of_neg hx, mul_neg_one]

@[simp, grind =]
theorem signedRpow_neg (p x : ℝ) : signedRpow p (-x) = -signedRpow p x := by
  rw [signedRpow_def, signedRpow_def, abs_neg, ODE.scalarSgn_neg, mul_neg]

/-- Positive homogeneous scaling of `SlidingMode.signedRpow`: for `c > 0`,
`signedRpow p (c * x) = c ^ p * signedRpow p x`. -/
theorem signedRpow_mul_of_pos {c : ℝ} (hc : 0 < c) (p x : ℝ) :
    signedRpow p (c * x) = c ^ p * signedRpow p x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hcx : c * x < 0 := mul_neg_of_pos_of_neg hc hx
    rw [signedRpow_of_neg hcx, signedRpow_of_neg hx, show -(c * x) = c * (-x) by ring,
      Real.mul_rpow hc.le (neg_pos.mpr hx).le, mul_neg]
  · simp
  · have hcx : 0 < c * x := mul_pos hc hx
    rw [signedRpow_of_pos hcx, signedRpow_of_pos hx, Real.mul_rpow hc.le hx.le]

/-- For `p > 0`, the absolute value of `SlidingMode.signedRpow p x` is `|x| ^ p`. -/
theorem abs_signedRpow {p : ℝ} (hp : 0 < p) (x : ℝ) :
    |signedRpow p x| = |x| ^ p := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [signedRpow_of_neg hx, abs_neg, abs_of_neg hx,
      abs_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hx) p)]
  · rw [signedRpow_zero, abs_zero, Real.zero_rpow hp.ne']
  · rw [signedRpow_of_pos hx, abs_of_pos hx, abs_of_pos (Real.rpow_pos_of_pos hx p)]

/-- For `p ≥ 0`, multiplying `x` by `SlidingMode.signedRpow p x` yields `|x| ^ (1 + p)`. -/
theorem mul_signedRpow {p : ℝ} (hp : 0 ≤ p) (x : ℝ) :
    x * signedRpow p x = |x| ^ (1 + p) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_mul, abs_zero, Real.zero_rpow (by linarith : 1 + p ≠ 0)]
  · have hpos : 0 < |x| := abs_pos.mpr hx
    calc x * signedRpow p x
        = (x * ODE.scalarSgn x) * |x| ^ p := by rw [signedRpow_def]; ring
      _ = |x| ^ (1 : ℝ) * |x| ^ p := by rw [ODE.mul_scalarSgn_eq_abs, Real.rpow_one]
      _ = |x| ^ (1 + p) := (Real.rpow_add hpos 1 p).symm

/-- For `γ > 0`, `SlidingMode.signedRpow (1 / γ)` is a left inverse of `SlidingMode.signedRpow γ`.
-/
theorem signedRpow_inv_signedRpow {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    signedRpow (1 / γ) (signedRpow γ x) = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hnx : 0 < -x := neg_pos.mpr hx
    rw [signedRpow_of_neg hx, signedRpow_neg, signedRpow_of_pos (Real.rpow_pos_of_pos hnx γ),
      ← Real.rpow_mul hnx.le, mul_one_div_cancel hγ.ne', Real.rpow_one, neg_neg]
  · simp
  · rw [signedRpow_of_pos hx, signedRpow_of_pos (Real.rpow_pos_of_pos hx γ),
      ← Real.rpow_mul hx.le, mul_one_div_cancel hγ.ne', Real.rpow_one]

/-- For `γ > 0`, `SlidingMode.signedRpow (1 / γ)` is a right inverse of `SlidingMode.signedRpow γ`.
-/
theorem signedRpow_signedRpow_inv {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    signedRpow γ (signedRpow (1 / γ) x) = x := by
  simpa only [one_div_one_div] using signedRpow_inv_signedRpow (one_div_pos.mpr hγ) x

/-- For `p > 0`, `SlidingMode.signedRpow p` is continuous on `ℝ`. -/
theorem continuous_signedRpow {p : ℝ} (hp : 0 < p) : Continuous (signedRpow p) := by
  have hc : Continuous (fun x : ℝ ↦ |x| ^ p) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr hp.le
  have hif : Continuous (fun x : ℝ ↦ if (0 : ℝ) ≤ x then |x| ^ p else -(|x| ^ p)) :=
    Continuous.if_le hc hc.neg continuous_const continuous_id fun x hx ↦ by
      simp [← hx, Real.zero_rpow hp.ne']
  refine hif.congr fun x ↦ ?_
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [not_le.mpr hx, signedRpow_of_neg hx, abs_of_neg hx]
  · simp [Real.zero_rpow hp.ne']
  · simp [hx.le, signedRpow_of_pos hx, abs_of_pos hx]

/-- For `p > 0`, `SlidingMode.signedRpow p` is strictly increasing on `ℝ`. -/
theorem strictMono_signedRpow {p : ℝ} (hp : 0 < p) : StrictMono (signedRpow p) := by
  intro x y hxy
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hxp : signedRpow p x < 0 := by
      rw [signedRpow_of_neg hx]
      exact neg_lt_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr hx) p)
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [signedRpow_of_neg hx, signedRpow_of_neg hy, neg_lt_neg_iff]
      exact Real.rpow_lt_rpow (neg_pos.mpr hy).le (neg_lt_neg hxy) hp
    · simpa using hxp
    · exact hxp.trans (by rw [signedRpow_of_pos hy]; exact Real.rpow_pos_of_pos hy p)
  · rw [signedRpow_zero, signedRpow_of_pos hxy]
    exact Real.rpow_pos_of_pos hxy p
  · have hy : 0 < y := hx.trans hxy
    rw [signedRpow_of_pos hx, signedRpow_of_pos hy]
    exact Real.rpow_lt_rpow hx.le hxy hp

/-- For `γ > 1`, `SlidingMode.signedRpow γ` is everywhere differentiable on `ℝ` with derivative
`γ * |x| ^ (γ - 1)`. -/
theorem hasDerivAt_signedRpow {γ : ℝ} (hγ : 1 < γ) (x : ℝ) :
    HasDerivAt (signedRpow γ) (γ * |x| ^ (γ - 1)) x := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : signedRpow γ =ᶠ[𝓝 x] fun y : ℝ ↦ -((-y) ^ γ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy using signedRpow_of_neg hy
    have hd := ((Real.hasDerivAt_rpow_const (p := γ) (Or.inl (neg_pos.mpr hx).ne')).comp x
      (hasDerivAt_id x).neg).neg
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hx]; ring
  · rw [abs_zero, Real.zero_rpow hγ1.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ (γ - 1)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hγ1.le
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (γ - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hγ1.ne'] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [zero_add, signedRpow_zero, sub_zero, smul_eq_mul]
    rcases lt_or_gt_of_ne ht with htn | htp
    · have hnt : 0 < -t := neg_pos.mpr htn
      rw [abs_of_neg htn, signedRpow_of_neg htn,
        show t⁻¹ * -((-t) ^ γ) = (-t)⁻¹ * (-t) ^ γ by ring, ← Real.rpow_neg_one (-t),
        ← Real.rpow_add hnt]
      congr 1; ring
    · rw [abs_of_pos htp, signedRpow_of_pos htp, ← Real.rpow_neg_one t, ← Real.rpow_add htp]
      congr 1; ring
  · have hev : signedRpow γ =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ γ := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using signedRpow_of_pos hy
    have hd := Real.hasDerivAt_rpow_const (x := x) (p := γ) (Or.inl hx.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hx]

/-- For `γ > 1`, `SlidingMode.signedRpow γ` is globally $C^1$ on `ℝ`. -/
theorem contDiff_signedRpow_one {γ : ℝ} (hγ : 1 < γ) :
    ContDiff ℝ 1 (signedRpow γ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_signedRpow hγ x).differentiableAt, ?_⟩
  have hderiv_eq : deriv (signedRpow γ) = fun x : ℝ ↦ γ * |x| ^ (γ - 1) := by
    ext x; exact (hasDerivAt_signedRpow hγ x).deriv
  rw [hderiv_eq]
  exact continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hγ).le)

end SignedRpow

/-! ### 2. Euclidean $\ell^2$–$\ell^{1+\rho}$ Norm Comparison -/

section EuclideanNormComparison

private lemma rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp₀.ne']
  | insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [Real.rpow_add_le_add_rpow hfa hsum_nn hp₀.le hp₁, ih hfs]

/-- For `0 ≤ ρ ≤ 1`, the `(1 + ρ)`-th power of the Euclidean norm is bounded above by the
coordinatewise `ℓ^{1 + ρ}` sum `∑ i, |z.ofLp i| ^ (1 + ρ)`. -/
theorem norm_rpow_one_add_le_sum_abs_rpow {ι : Type*} [Fintype ι] {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (z : EuclideanSpace ℝ ι) :
    ‖z‖ ^ (1 + ρ) ≤ ∑ i : ι, |z.ofLp i| ^ (1 + ρ) := by
  set p : ℝ := (1 + ρ) / 2
  have hp₀ : 0 < p := by dsimp [p]; linarith
  have hp₁ : p ≤ 1 := by dsimp [p]; linarith
  have hnorm_eq : ‖z‖ ^ (1 + ρ) = (∑ i : ι, |z.ofLp i| ^ 2) ^ p := by
    calc ‖z‖ ^ (1 + ρ)
        = (‖z‖ ^ (2 : ℝ)) ^ p := by
          rw [← Real.rpow_mul (norm_nonneg z)]
          congr 1; dsimp [p]; ring
      _ = (‖z‖ ^ 2) ^ p := by rw [Real.rpow_two]
      _ = (∑ i : ι, |z.ofLp i| ^ 2) ^ p := by
          rw [EuclideanSpace.real_norm_sq_eq]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ (sq_abs (z.ofLp i)).symm
  rw [hnorm_eq]
  calc (∑ i : ι, |z.ofLp i| ^ 2) ^ p
      ≤ ∑ i : ι, (|z.ofLp i| ^ 2) ^ p :=
        rpow_sum_le_sum_rpow Finset.univ (fun i ↦ |z.ofLp i| ^ 2) (fun i _ ↦ sq_nonneg _) hp₀ hp₁
    _ = ∑ i : ι, |z.ofLp i| ^ (1 + ρ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; dsimp [p]; ring

/-- The Euclidean norm on `EuclideanSpace ℝ ι` is bounded above by the `ℓ^1` norm
`∑ i, |z.ofLp i|`. -/
theorem norm_le_sum_abs {ι : Type*} [Fintype ι] (z : EuclideanSpace ℝ ι) :
    ‖z‖ ≤ ∑ i : ι, |z.ofLp i| := by
  simpa using norm_rpow_one_add_le_sum_abs_rpow le_rfl zero_le_one z

end EuclideanNormComparison

/-! ### 3. Fast-Terminal Bernoulli Finite-Time Lyapunov Comparison -/

section BernoulliComparison

/-- Fast-terminal Bernoulli settling-time functional
$\frac{1}{\alpha (1 - q)} \log\bigl(1 + \frac{\alpha}{\beta} v_0^{1 - q}\bigr)$. -/
noncomputable def bernoulliSettlingTime (α β q v₀ : ℝ) : ℝ :=
  (1 / (α * (1 - q))) * Real.log (1 + (α / β) * v₀ ^ (1 - q))

/-- Definitional unfolding of `SlidingMode.bernoulliSettlingTime`. -/
theorem bernoulliSettlingTime_def (α β q v₀ : ℝ) :
    bernoulliSettlingTime α β q v₀ =
      (1 / (α * (1 - q))) * Real.log (1 + (α / β) * v₀ ^ (1 - q)) := rfl

/-- Nonnegativity of `SlidingMode.bernoulliSettlingTime` for `α > 0`, `β > 0`, `q < 1`, and
`v₀ ≥ 0`. -/
theorem bernoulliSettlingTime_nonneg {α β q v₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hq : q < 1) (hv₀ : 0 ≤ v₀) :
    0 ≤ bernoulliSettlingTime α β q v₀ := by
  rw [bernoulliSettlingTime_def]
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hlog : 0 ≤ Real.log (1 + (α / β) * v₀ ^ (1 - q)) :=
    Real.log_nonneg (le_add_of_nonneg_right
      (mul_nonneg (div_pos hα hβ).le (Real.rpow_nonneg hv₀ (1 - q))))
  positivity

@[simp]
theorem bernoulliSettlingTime_zero {α β q : ℝ} (hq : q < 1) :
    bernoulliSettlingTime α β q 0 = 0 := by
  rw [bernoulliSettlingTime_def, Real.zero_rpow (sub_pos.mpr hq).ne', mul_zero, add_zero,
    Real.log_one, mul_zero]

/-- Any nonnegative locally absolutely continuous function `V` on `[t₀, ∞)` satisfying
`deriv V t ≤ -α * V t - β * (V t) ^ q` a.e. with `α ≥ 0` and `β ≥ 0` is antitone on `[t₀, ∞)`. -/
theorem antitoneOn_of_ae_deriv_le_bernoulli {V : ℝ → ℝ} {t₀ α β q : ℝ}
    (hV : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval V a b)
    (hV₀ : ∀ t ≥ t₀, 0 ≤ V t) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici t₀), deriv V t ≤ -α * V t - β * (V t) ^ q) :
    AntitoneOn V (Ici t₀) := by
  refine ODE.antitoneOn_of_ae_deriv_le_neg_mul_rpow (q := q) hV hV₀ hβ ?_
  filter_upwards [hderiv, ae_restrict_mem measurableSet_Ici] with t ht htmem
  have hlin : 0 ≤ α * V t := mul_nonneg hα (hV₀ t htmem)
  linarith

/-- **Fast-terminal Bernoulli finite-time extinction.** If `V` is nonnegative and locally
absolutely continuous on `[t₀, ∞)`, `α > 0`, `β > 0`, `0 < q < 1`, and
`deriv V t ≤ -α * V t - β * (V t) ^ q` almost everywhere on `[t₀, ∞)`, then `V t = 0` for all
`t ≥ t₀ + bernoulliSettlingTime α β q (V t₀)`. -/
theorem eq_zero_of_ge_of_ae_deriv_le_bernoulli {V : ℝ → ℝ} {t₀ α β q : ℝ}
    (hV : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval V a b)
    (hV₀ : ∀ t ≥ t₀, 0 ≤ V t) (hα : 0 < α) (hβ : 0 < β) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici t₀), deriv V t ≤ -α * V t - β * (V t) ^ q)
    {t : ℝ} (ht : t₀ + bernoulliSettlingTime α β q (V t₀) ≤ t) : V t = 0 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hc : 0 < α * (1 - q) := mul_pos hα h1q
  have ht₀t : t₀ ≤ t := by
    linarith [bernoulliSettlingTime_nonneg hα hβ hq₁ (hV₀ t₀ le_rfl)]
  have hanti : ∀ s ∈ Icc t₀ t, V t ≤ V s := by
    intro s hs
    have hVs_ac := hV s t hs.1 hs.2
    have hae_st : ∀ᵐ u ∂volume.restrict (Icc s t), deriv V u ≤ 0 := by
      have hsub : Icc s t ⊆ Ici t₀ := fun _ hu ↦ hs.1.trans hu.1
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hderiv,
        ae_restrict_mem measurableSet_Icc] with u hu humem
      have hu_nn : 0 ≤ V u := hV₀ u (hsub humem)
      have hurpow_nn : 0 ≤ (V u) ^ q := by
        rw [← Real.zero_rpow hq₀.ne']
        exact Real.rpow_le_rpow le_rfl hu_nn hq₀.le
      nlinarith
    have h0 := intervalIntegral.integral_mono_ae_restrict hs.2 hVs_ac.intervalIntegrable_deriv
      intervalIntegrable_const hae_st
    rw [hVs_ac.integral_deriv_eq_sub, intervalIntegral.integral_zero] at h0
    linarith
  by_contra hne
  have hVt_pos : 0 < V t := lt_of_le_of_ne (hV₀ t ht₀t) (Ne.symm hne)
  have hpos : ∀ s ∈ Icc t₀ t, 0 < V s := fun s hs ↦ hVt_pos.trans_le (hanti s hs)
  set c : ℝ := α * (1 - q)
  let e : ℝ → ℝ := fun s ↦ Real.exp (c * (s - t₀))
  let g : ℝ → ℝ := fun s ↦ (V s) ^ (1 - q) + β / α
  let ψ : ℝ → ℝ := fun s ↦ e s * g s
  have hVac : AbsolutelyContinuousOnInterval V t₀ t := hV t₀ t le_rfl ht₀t
  have he_ac : AbsolutelyContinuousOnInterval e t₀ t :=
    (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).comp_of_contDiffAt
      (φ := e) fun _ _ ↦
        (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt
  have hg_ac : AbsolutelyContinuousOnInterval g t₀ t :=
    hVac.comp_of_contDiffAt (φ := fun x : ℝ ↦ x ^ (1 - q) + β / α) fun _ ⟨s, hs, hVs⟩ ↦
      hVs ▸ (Real.contDiffAt_rpow_const_of_ne (hpos s (uIcc_of_le ht₀t ▸ hs)).ne').add
        contDiffAt_const
  have hψ_ac : AbsolutelyContinuousOnInterval ψ t₀ t := he_ac.mul hg_ac
  have hdiff : ∀ᵐ s ∂volume.restrict (Icc t₀ t), DifferentiableAt ℝ V s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact hVac.ae_differentiableAt.mono fun s hs hsmem ↦ hs (uIcc_of_le ht₀t ▸ hsmem)
  have hae_nonpos : ∀ᵐ s ∂volume.restrict (Icc t₀ t), deriv ψ s ≤ 0 := by
    filter_upwards [hdiff, ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ hs.1) hderiv,
      ae_restrict_mem measurableSet_Icc] with s hs hle hsmem
    have hs_pos : 0 < V s := hpos s hsmem
    have hde : HasDerivAt e (c * e s) s := by
      simpa [e, mul_comm] using (((hasDerivAt_id s).sub_const t₀).const_mul c).exp
    have hdg : HasDerivAt g ((1 - q) * (V s) ^ (-q) * deriv V s) s := by
      have h1 := ((Real.hasDerivAt_rpow_const (p := 1 - q) (Or.inl hs_pos.ne')).comp s
        hs.hasDerivAt).add_const (β / α)
      exact h1.congr_deriv (by rw [sub_sub_cancel_left])
    have hdψ : HasDerivAt ψ (e s * (c * g s + (1 - q) * (V s) ^ (-q) * deriv V s)) s :=
      (hde.mul hdg).congr_deriv (by ring)
    rw [hdψ.deriv]
    have hVq_pos : 0 < (V s) ^ q := Real.rpow_pos_of_pos hs_pos q
    have hVnq_pos : 0 < (V s) ^ (-q) := Real.rpow_pos_of_pos hs_pos (-q)
    have hmul_le : (1 - q) * (V s) ^ (-q) * deriv V s ≤
        -α * (1 - q) * (V s) ^ (1 - q) - β * (1 - q) := by
      calc (1 - q) * (V s) ^ (-q) * deriv V s
          ≤ (1 - q) * (V s) ^ (-q) * (-α * V s - β * (V s) ^ q) :=
            mul_le_mul_of_nonneg_left hle (mul_pos h1q hVnq_pos).le
        _ = -α * (1 - q) * ((V s) ^ (-q) * (V s) ^ (1 : ℝ)) -
              β * (1 - q) * ((V s) ^ (-q) * (V s) ^ q) := by
            rw [Real.rpow_one]; ring
        _ = -α * (1 - q) * (V s) ^ (1 - q) - β * (1 - q) := by
            rw [← Real.rpow_add hs_pos (-q) 1, ← Real.rpow_add hs_pos (-q) q,
              show -q + (1 : ℝ) = 1 - q by ring, neg_add_cancel, Real.rpow_zero, mul_one]
    have hcg : c * g s = α * (1 - q) * (V s) ^ (1 - q) + β * (1 - q) := by
      dsimp only [c, g]
      field_simp [hα.ne']
    have hinner : c * g s + (1 - q) * (V s) ^ (-q) * deriv V s ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hinner
  have hint_le : ψ t - ψ t₀ ≤ 0 := by
    have h0 := intervalIntegral.integral_mono_ae_restrict ht₀t hψ_ac.intervalIntegrable_deriv
      intervalIntegrable_const hae_nonpos
    rwa [hψ_ac.integral_deriv_eq_sub, intervalIntegral.integral_zero] at h0
  have hψ0 : ψ t₀ = (V t₀) ^ (1 - q) + β / α := by simp [ψ, e, g]
  have harg_pos : 0 < 1 + (α / β) * (V t₀) ^ (1 - q) := by
    have hv₀_nn : 0 ≤ (V t₀) ^ (1 - q) := Real.rpow_nonneg (hV₀ t₀ le_rfl) (1 - q)
    positivity
  have hexp_ge : 1 + (α / β) * (V t₀) ^ (1 - q) ≤ e t := by
    have hct_ge : Real.log (1 + (α / β) * (V t₀) ^ (1 - q)) ≤ c * (t - t₀) := by
      have hdiff_ge : bernoulliSettlingTime α β q (V t₀) ≤ t - t₀ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff_ge hc.le
      rw [bernoulliSettlingTime_def] at hmul
      have hcancel : c * ((1 / (α * (1 - q))) * Real.log (1 + (α / β) * (V t₀) ^ (1 - q))) =
          Real.log (1 + (α / β) * (V t₀) ^ (1 - q)) := by
        dsimp only [c]
        field_simp [hc.ne']
      linarith
    calc 1 + (α / β) * (V t₀) ^ (1 - q)
        = Real.exp (Real.log (1 + (α / β) * (V t₀) ^ (1 - q))) := (Real.exp_log harg_pos).symm
      _ ≤ e t := Real.exp_le_exp.mpr hct_ge
  have hψt_gt : ψ t₀ < ψ t := by
    have hVt_rpow_pos : 0 < (V t) ^ (1 - q) := Real.rpow_pos_of_pos hVt_pos (1 - q)
    have hgt_gt : β / α < g t := by dsimp [g]; linarith
    calc ψ t₀
        = (1 + (α / β) * (V t₀) ^ (1 - q)) * (β / α) := by
            rw [hψ0]; field_simp [hα.ne', hβ.ne']; ring
      _ ≤ e t * (β / α) := mul_le_mul_of_nonneg_right hexp_ge (div_pos hβ hα).le
      _ < e t * g t := mul_lt_mul_of_pos_left hgt_gt (Real.exp_pos _)
  linarith

private lemma ae_restrict_Ici_of_forall_Icc {P : ℝ → Prop} {t₀ : ℝ}
    (h : ∀ b ≥ t₀, ∀ᵐ s ∂volume.restrict (Icc t₀ b), P s) :
    ∀ᵐ s ∂volume.restrict (Ici t₀), P s := by
  have hcov : Ici t₀ = ⋃ n : ℕ, Icc t₀ (t₀ + (n : ℝ) + 1) := by
    ext s; simp only [mem_Ici, mem_iUnion, mem_Icc]
    refine ⟨fun hs ↦ ?_, fun ⟨_, hn⟩ ↦ hn.1⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (s - t₀)
    exact ⟨n, hs, by linarith⟩
  rw [hcov, ae_restrict_iUnion_iff]
  exact fun n ↦ h (t₀ + (n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- **Euclidean fast-terminal reaching corollary.** If `S : ℝ → EuclideanSpace ℝ ι` is locally
absolutely continuous on `[t₀, ∞)` and satisfies
`⟪S t, deriv S t⟫ ≤ -k₁ * ‖S t‖ ^ 2 - k₂ * ‖S t‖ ^ (1 + ρ)` almost everywhere on `[t₀, ∞)` with
`k₁ > 0`, `k₂ > 0`, and `0 < ρ < 1`, then `S t = 0` for all
`t ≥ t₀ + (1 / (k₁ * (1 - ρ))) * Real.log (1 + (k₁ / k₂) * ‖S t₀‖ ^ (1 - ρ))`. -/
theorem euclidean_eq_zero_of_ge_of_ae_inner_deriv_le {ι : Type*} [Fintype ι]
    {S : ℝ → EuclideanSpace ℝ ι} {t₀ k₁ k₂ ρ : ℝ}
    (hS : ∀ a b, t₀ ≤ a → a ≤ b → ODE.IsAbsolutelyContinuousOn S a b)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici t₀),
      inner ℝ (S t) (deriv S t) ≤ -k₁ * ‖S t‖ ^ 2 - k₂ * ‖S t‖ ^ (1 + ρ))
    {t : ℝ} (ht : t₀ + (1 / (k₁ * (1 - ρ))) * Real.log (1 + (k₁ / k₂) * ‖S t₀‖ ^ (1 - ρ)) ≤ t) :
    S t = 0 := by
  let V : ℝ → ℝ := fun s ↦ 2 * ((1 / 2 : ℝ) * ‖S s‖ ^ 2)
  have hV_eq : ∀ s, V s = ‖S s‖ ^ 2 := fun s ↦ by dsimp [V]; ring
  have hV_ac : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval V a b := fun a b ha hab ↦ by
    have hhalf := ODE.isAbsolutelyContinuousOn_half_norm_sq hab (hS a b ha hab)
    exact (ODE.isAbsolutelyContinuousOn_smul 2 hhalf).absolutelyContinuousOnInterval hab
  have hae_V : ∀ᵐ s ∂volume.restrict (Ici t₀), deriv V s = 2 * inner ℝ (S s) (deriv S s) := by
    refine ae_restrict_Ici_of_forall_Icc fun b hb ↦ ?_
    filter_upwards [ODE.ae_hasDerivAt_half_norm_sq hb (hS t₀ b le_rfl hb)] with s hs
    exact (hs.const_mul 2).deriv
  set q : ℝ := (1 + ρ) / 2
  have hq₀ : 0 < q := by dsimp [q]; linarith
  have hq₁ : q < 1 := by dsimp [q]; linarith
  have hV_rpow : ∀ s, (V s) ^ q = ‖S s‖ ^ (1 + ρ) := fun s ↦ by
    rw [hV_eq s, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; dsimp [q]; ring
  have hV_deriv : ∀ᵐ s ∂volume.restrict (Ici t₀),
      deriv V s ≤ -(2 * k₁) * V s - (2 * k₂) * (V s) ^ q := by
    filter_upwards [hae_V, hderiv] with s hds hle
    rw [hds, hV_rpow s, hV_eq s]
    linarith
  have hsettle : bernoulliSettlingTime (2 * k₁) (2 * k₂) q (V t₀) =
      (1 / (k₁ * (1 - ρ))) * Real.log (1 + (k₁ / k₂) * ‖S t₀‖ ^ (1 - ρ)) := by
    rw [bernoulliSettlingTime_def, hV_eq t₀]
    have h1 : (2 * k₁) * (1 - q) = k₁ * (1 - ρ) := by dsimp [q]; ring
    have h2 : (2 * k₁) / (2 * k₂) = k₁ / k₂ :=
      mul_div_mul_left k₁ k₂ two_ne_zero
    have h3 : (‖S t₀‖ ^ 2) ^ (1 - q) = ‖S t₀‖ ^ (1 - ρ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; dsimp [q]; ring
    rw [h1, h2, h3]
  have hVt : V t = 0 := eq_zero_of_ge_of_ae_deriv_le_bernoulli hV_ac
    (fun s _ ↦ by rw [hV_eq s]; exact sq_nonneg _)
    (by positivity) (by positivity) hq₀ hq₁ hV_deriv (by rwa [hsettle])
  rw [hV_eq t, sq_eq_zero_iff, norm_eq_zero] at hVt
  exact hVt

end BernoulliComparison

/-! ### 4. Nonsingular Terminal Sliding Manifold Reduced Extinction -/

section NTSMReduced

/-- Almost-everywhere velocity inversion on the nonsingular terminal sliding manifold: if
`z₁ t + (1 / β) * signedRpow γ (deriv z₁ t) = 0` a.e. on `[t₀, ∞)` with `β > 0` and `γ > 0`, then
`deriv z₁ t = -β ^ (1 / γ) * signedRpow (1 / γ) (z₁ t)` a.e. on `[t₀, ∞)`. -/
theorem ntsm_reduced_ae_deriv_eq {z₁ : ℝ → ℝ} {t₀ β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ)
    (hsurf : ∀ᵐ t ∂volume.restrict (Ici t₀), z₁ t + (1 / β) * signedRpow γ (deriv z₁ t) = 0) :
    ∀ᵐ t ∂volume.restrict (Ici t₀), deriv z₁ t = -β ^ (1 / γ) * signedRpow (1 / γ) (z₁ t) := by
  filter_upwards [hsurf] with t ht
  have hsr : signedRpow γ (deriv z₁ t) = -(β * z₁ t) := by
    have hmul := congrArg (fun u ↦ β * u) ht
    field_simp [hβ.ne'] at hmul
    linarith
  have hinv := congrArg (signedRpow (1 / γ)) hsr
  rw [signedRpow_inv_signedRpow hγ, signedRpow_neg, signedRpow_mul_of_pos hβ] at hinv
  linarith

/-- **Finite-time extinction on the nonsingular terminal sliding manifold.** If `z₁ : ℝ → ℝ` is
locally absolutely continuous on `[t₀, ∞)` and satisfies
`z₁ t + (1 / β) * signedRpow γ (deriv z₁ t) = 0` almost everywhere on `[t₀, ∞)` with `β > 0` and
`γ > 1`, then `z₁ t = 0` for all
`t ≥ t₀ + (γ / (γ - 1)) * |z₁ t₀| ^ ((γ - 1) / γ) / β ^ (1 / γ)`. -/
theorem ntsm_reduced_eq_zero_of_ge {z₁ : ℝ → ℝ} {t₀ β γ : ℝ}
    (hz₁ : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval z₁ a b)
    (hβ : 0 < β) (hγ : 1 < γ)
    (hsurf : ∀ᵐ t ∂volume.restrict (Ici t₀), z₁ t + (1 / β) * signedRpow γ (deriv z₁ t) = 0)
    {t : ℝ} (ht : t₀ + (γ / (γ - 1)) * |z₁ t₀| ^ ((γ - 1) / γ) / β ^ (1 / γ) ≤ t) :
    z₁ t = 0 := by
  have hγ₀ : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hae_z₁ := ntsm_reduced_ae_deriv_eq hβ hγ₀ hsurf
  let σ : ℝ → ℝ := fun s ↦ (z₁ s) ^ 2
  have hσ_ac : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval σ a b := fun a b ha hab ↦
    (hz₁ a b ha hab).comp_of_contDiffAt (φ := fun x : ℝ ↦ x ^ 2) fun _ _ ↦
      (contDiff_id.pow 2).contDiffAt
  have hdiff_z₁ : ∀ᵐ s ∂volume.restrict (Ici t₀), DifferentiableAt ℝ z₁ s := by
    refine ae_restrict_Ici_of_forall_Icc fun b hb ↦ ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    exact (hz₁ t₀ b le_rfl hb).ae_differentiableAt.mono fun s hs hsmem ↦ hs (uIcc_of_le hb ▸ hsmem)
  set q : ℝ := (1 + 1 / γ) / 2
  set α : ℝ := 2 * β ^ (1 / γ)
  have hα : 0 < α := mul_pos zero_lt_two (Real.rpow_pos_of_pos hβ (1 / γ))
  have hq : q < 1 := by
    have hinv_lt : 1 / γ < 1 := (div_lt_one hγ₀).mpr hγ
    dsimp [q]; linarith
  have hσ_deriv : ∀ᵐ s ∂volume.restrict (Ici t₀), deriv σ s ≤ -α * (σ s) ^ q := by
    filter_upwards [hdiff_z₁, hae_z₁] with s hs hds
    have hdσ : HasDerivAt σ (2 * z₁ s * deriv z₁ s) s :=
      (hs.hasDerivAt.pow 2).congr_deriv (by ring)
    rw [hdσ.deriv, hds]
    have hmul : z₁ s * signedRpow (1 / γ) (z₁ s) = |z₁ s| ^ (1 + 1 / γ) :=
      mul_signedRpow (one_div_nonneg.mpr hγ₀.le) (z₁ s)
    have hrpow_eq : (σ s) ^ q = |z₁ s| ^ (1 + 1 / γ) := by
      dsimp only [σ]
      rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; dsimp [q]; ring
    rw [hrpow_eq]
    dsimp only [α]
    linear_combination -2 * β ^ (1 / γ) * hmul
  have htime_eq : (σ t₀) ^ (1 - q) / (α * (1 - q)) =
      (γ / (γ - 1)) * |z₁ t₀| ^ ((γ - 1) / γ) / β ^ (1 / γ) := by
    have h1q_eq : 1 - q = (γ - 1) / (2 * γ) := by
      dsimp [q]; field_simp [hγ₀.ne']; ring
    have hσ0 : (σ t₀) ^ (1 - q) = |z₁ t₀| ^ ((γ - 1) / γ) := by
      dsimp only [σ]
      rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _), h1q_eq]
      congr 1; field_simp [hγ₀.ne']
    have hβr_ne : β ^ (1 / γ) ≠ 0 := (Real.rpow_pos_of_pos hβ (1 / γ)).ne'
    rw [hσ0, h1q_eq]
    dsimp only [α]
    field_simp [hγ₀.ne', hγ1.ne', hβr_ne]
  have hσt : σ t = 0 := ODE.eq_zero_of_ge_of_ae_deriv_le_neg_mul_rpow_lt_one
    hσ_ac (fun s _ ↦ sq_nonneg (z₁ s)) hα hq hσ_deriv (by rwa [htime_eq])
  exact sq_eq_zero_iff.mp hσt

end NTSMReduced

/-! ### 5. Nontrivial Witnesses and Sharpness Counterexample -/

section Witnesses

private lemma hasDerivAt_sq_max_one_sub (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max (1 - s) 0) ^ 2) (-2 * max (1 - t) 0) t := by
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ (max (1 - s) 0) ^ 2) =ᶠ[𝓝 t] fun s : ℝ ↦ (1 - s) ^ 2 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [max_eq_left (by linarith [mem_Iio.mp hs] : 0 ≤ 1 - s)]
    have hd : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2 * (1 - t)) t :=
      (((hasDerivAt_id' t).const_sub 1).pow 2).congr_deriv (by ring)
    rw [max_eq_left (by linarith : 0 ≤ 1 - t)]
    exact hd.congr_of_eventuallyEq hev
  · rw [sub_self, max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Continuous (fun h : ℝ ↦ h⁻¹ * (max (-h) 0) ^ 2) := by
      have hc : Continuous (fun h : ℝ ↦ if h ≤ 0 then h else 0) :=
        Continuous.if_le continuous_id continuous_const continuous_id continuous_const
          fun h hh ↦ hh
      refine hc.congr fun h ↦ ?_
      rcases lt_trichotomy h 0 with hh | rfl | hh
      · rw [ite_eq_left hh.le, max_eq_left (by linarith : 0 ≤ -h)]
        field_simp [hh.ne]
      · simp
      · rw [ite_eq_right (not_le.mpr hh), max_eq_right (by linarith : -h ≤ 0)]
        simp
    have hlim : Tendsto (fun h : ℝ ↦ h⁻¹ * (max (-h) 0) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : (0 : ℝ)⁻¹ * (max (-(0 : ℝ)) 0) ^ 2 = 0 := by simp
      simpa [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp [smul_eq_mul, show (1 : ℝ) - (1 + h) = -h by ring]
  · have hev : (fun s : ℝ ↦ (max (1 - s) 0) ^ 2) =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [max_eq_right (by linarith [mem_Ioi.mp hs] : 1 - s ≤ 0)]; norm_num
    rw [max_eq_right (by linarith : 1 - t ≤ 0), mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

/-- **Positive finite-time Bernoulli witness and $C^1$ fractional power.** `signedRpow (3 / 2)` is
globally $C^1$ on `ℝ`, and there exists a nonnegative locally absolutely continuous trajectory `V`
on `[0, ∞)` with `V 0 > 0` satisfying `deriv V t ≤ -V t - (V t) ^ (1 / 2)` almost everywhere on
`[0, ∞)` and reaching `V t = 0` for all `t ≥ bernoulliSettlingTime 1 1 (1 / 2) (V 0)`. -/
theorem exists_bernoulli_finiteTime_witness :
    ContDiff ℝ 1 (signedRpow (3 / 2)) ∧
      ∃ V : ℝ → ℝ,
        (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval V a b) ∧
        (∀ t ≥ 0, 0 ≤ V t) ∧
        0 < V 0 ∧
        (∀ᵐ t ∂volume.restrict (Ici 0), deriv V t ≤ -1 * V t - 1 * (V t) ^ (1 / 2 : ℝ)) ∧
        (∀ t ≥ bernoulliSettlingTime 1 1 (1 / 2) (V 0), V t = 0) := by
  refine ⟨contDiff_signedRpow_one (by norm_num : (1 : ℝ) < 3 / 2), ?_⟩
  let V : ℝ → ℝ := fun t ↦ (max (1 - t) 0) ^ 2
  have hV_c1 : ContDiff ℝ 1 V := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_sq_max_one_sub t).differentiableAt, ?_⟩
    have hderiv_eq : deriv V = fun t : ℝ ↦ -2 * max (1 - t) 0 := by
      ext t; exact (hasDerivAt_sq_max_one_sub t).deriv
    rw [hderiv_eq]
    fun_prop
  have hV_ac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval V a b := fun a b _ _ ↦
    (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).comp_of_contDiffAt
      (φ := V) fun _ _ ↦ hV_c1.contDiffAt
  have hV_nn : ∀ t ≥ 0, 0 ≤ V t := fun t _ ↦ sq_nonneg _
  have hV_deriv : ∀ᵐ t ∂volume.restrict (Ici 0),
      deriv V t ≤ -1 * V t - 1 * (V t) ^ (1 / 2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [(hasDerivAt_sq_max_one_sub t).deriv]
    set u : ℝ := max (1 - t) 0
    have hu_nn : 0 ≤ u := le_max_right _ _
    have hu_le : u ≤ 1 := max_le (by linarith [mem_Ici.mp ht]) zero_le_one
    have hrpow : (V t) ^ (1 / 2 : ℝ) = u := by
      dsimp only [V]
      rw [← Real.rpow_two, ← Real.rpow_mul hu_nn]
      norm_num
    rw [hrpow]
    dsimp only [V]
    nlinarith
  refine ⟨V, hV_ac, hV_nn, by simp [V], hV_deriv, fun t ht ↦ ?_⟩
  exact eq_zero_of_ge_of_ae_deriv_le_bernoulli hV_ac hV_nn zero_lt_one zero_lt_one
    (by norm_num) (by norm_num) hV_deriv (by linarith)

/-- **Sharpness of `β > 0` in the Bernoulli comparison.** For every `α > 0`, when `β = 0` the
trajectory `V t = Real.exp (-α * t)` is locally absolutely continuous on `[0, ∞)` with `V 0 = 1`,
`deriv V t = -α * V t` everywhere, and `V t → 0` as `t → +∞`, yet remains strictly positive
`0 < V t` for all `t ≥ 0`. -/
theorem exists_linear_decay_pos_for_all_time {α : ℝ} (hα : 0 < α) :
    ∃ V : ℝ → ℝ,
      (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval V a b) ∧
      V 0 = 1 ∧
      (∀ t : ℝ, deriv V t = -α * V t) ∧
      Tendsto V atTop (𝓝 0) ∧
      (∀ t ≥ 0, 0 < V t) := by
  let V : ℝ → ℝ := fun t ↦ Real.exp (-α * t)
  have hV_c1 : ContDiff ℝ 1 V :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hV_ac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval V a b := fun a b _ _ ↦
    (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).comp_of_contDiffAt
      (φ := V) fun _ _ ↦ hV_c1.contDiffAt
  have hV_deriv : ∀ t : ℝ, deriv V t = -α * V t := fun t ↦ by
    have hd : HasDerivAt V (-α * Real.exp (-α * t)) t := by
      simpa [V, mul_comm] using ((hasDerivAt_id t).const_mul (-α)).exp
    exact hd.deriv
  have hV_lim : Tendsto V atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ α * t) atTop atTop :=
      Tendsto.const_mul_atTop hα tendsto_id
    simpa only [V, Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  exact ⟨V, hV_ac, by simp [V], hV_deriv, hV_lim, fun t _ ↦ Real.exp_pos (-α * t)⟩

end Witnesses

end SlidingMode
