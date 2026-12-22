module

public import PaperLib.Dynamics.DifferenceEquation.MonotoneDelay
public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Dynamics.FixedPoint.MonotoneMap.OrthantOrder
public import PaperLib.Dynamics.FixedPoint.MonotoneMap.QuadraticJury
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Contraction Criteria, Companion Shifts, $2 \times 2$ Jury–Schur, and Invariant Bounds

This module extends `PaperLib.Dynamics.DifferenceEquation` with four reusable components for
autonomous discrete-time dynamical systems and higher-order difference equations:

1. **Multi-step distance and squared-norm contraction criteria**: global asymptotic stability on
   invariant sets `s` from $1$-step distance contraction
   (`Dynamics.isDiscreteGloballyAsymptoticallyStableIn_of_dist_le`), $r$-step distance contraction
   under continuity at a fixed point
   (`Dynamics.isDiscreteGloballyAsymptoticallyStableIn_of_iterate_dist_le`), Hogan–Zeilberger
   squared-norm contraction $\alpha \|T^r(x) - x^*\|^2 \le \|x - x^*\|^2$ with $\alpha > 1$
   (`Dynamics.isDiscreteGloballyAsymptoticallyStableIn_of_iterate_norm_sq_le`), and an `L^∞`
   delay contraction theorem for $m$-step delay recurrences
   (`Dynamics.isDiscreteGloballyAsymptoticallyStableIn_companionShift_of_abs_sub_le`,
   `Dynamics.tendsto_delayOrbit_of_abs_sub_le`).
2. **State-space companion shift (`companionShift`)**: embedding of $m$-step delay difference
   equations $y_{n+m} = F(y_n, \dots, y_{n+m-1})$ as autonomous first-order systems on
   `Fin m → α` (`Dynamics.companionShift`) and `EuclideanSpace ℝ (Fin m)`
   (`Dynamics.euclideanCompanionShift`), with exact orbit correspondence
   (`Dynamics.companionShift_iterate_apply`), forward invariance, continuity, and convergence
   equivalences (`Dynamics.tendsto_companionShift_iff`).
3. **$2 \times 2$ Schur–Jury equivalence and multiple-equilibrium obstruction**: exact equivalence
   between `Matrix.IsSchurStable` for $2 \times 2$ real matrices and the Jury trace–determinant
   inequalities (`Matrix.isSchurStable_finTwo_iff_jury`), planar Jacobian bridge to
   `Dynamics.IsPlanarAttractingFixedPt` (`Dynamics.isSchurStable_planarJacobianMatrix_iff`,
   `Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isPlanarAttractingFixedPt`), and failure of
   global asymptotic stability in the presence of a second equilibrium in `T2Space`
   (`Dynamics.not_isDiscreteGloballyAsymptoticallyStableIn_of_exists_ne_fixedPt`).
4. **Positive linear-fractional recurrences and invariant boundedness**: positivity and
   $(0, \infty)$-invariance of degree-$1$ positive linear-fractional difference equations
   `Dynamics.posLinearFractionalStep`, and uniform positive lower/upper bounds from
   nonnegative-coefficient polynomial invariants `P(x_n, ..., x_{n+k-1}) / (x_n ... x_{n+k-1}) = C`
   with $P(0) > 0$ and dominating monomials $X_i^{d_i} \prod_{j \ne i} X_j$ ($d_i \ge 2$) for each
   coordinate (`Dynamics.bounded_of_mvPolynomial_div_prod_invariant`), plus sharpness and planar
   witnesses.

## Main declarations

- `Dynamics.tendsto_of_iterate_dist_le`,
  `Dynamics.isDiscreteGloballyAsymptoticallyStableIn_of_dist_le`,
  `Dynamics.isDiscreteGloballyAsymptoticallyStableIn_of_iterate_dist_le`,
  `Dynamics.isDiscreteGloballyAsymptoticallyStableIn_of_norm_sq_le`,
  `Dynamics.isDiscreteGloballyAsymptoticallyStableIn_of_iterate_norm_sq_le`,
  `Dynamics.euclideanSpace_norm_sq_sub`.
- `Dynamics.companionShift`, `Dynamics.companionShift_def`, `Dynamics.companionShift_apply`,
  `Dynamics.companionShift_apply_lt`, `Dynamics.companionShift_apply_last`,
  `Dynamics.companionShift_iterate_apply`, `Dynamics.companionShift_const_eq_iff`,
  `Dynamics.mapsTo_companionShift_iff`, `Dynamics.continuousAt_companionShift`,
  `Dynamics.tendsto_companionShift_iff`, `Dynamics.euclideanCompanionShift`,
  `Dynamics.euclideanCompanionShift_def`, `Dynamics.euclideanCompanionShift_apply`,
  `Dynamics.euclideanCompanionShift_iterate_apply`,
  `Dynamics.isDiscreteGloballyAsymptoticallyStableIn_companionShift_of_abs_sub_le`,
  `Dynamics.tendsto_delayOrbit_of_abs_sub_le`.
- `Matrix.isSchurStable_finTwo_iff_jury`, `Dynamics.isSchurStable_planarJacobianMatrix_iff`,
  `Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isPlanarAttractingFixedPt`,
  `Dynamics.not_isDiscreteGloballyAsymptoticallyStableIn_of_exists_ne_fixedPt`.
- `Dynamics.posLinearFractionalStep`, `Dynamics.posLinearFractionalStep_def`,
  `Dynamics.posLinearFractionalStep_apply`, `Dynamics.posLinearFractionalStep_pos`,
  `Dynamics.posLinearFractionalStep_mapsTo_Ioi`,
  `Dynamics.delayOrbit_posLinearFractionalStep_pos`,
  `Dynamics.bounded_of_mvPolynomial_div_prod_invariant`,
  `Dynamics.unbounded_invSq_witness`, `Dynamics.isDiscreteLocallyAsymptoticallyStable_planarContr`.

## References

* George Spahn, Doron Zeilberger, *Experimenting with Discrete Dynamical Systems*,
  arXiv:2306.11929 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Topology Matrix

/-! ### 1. Multi-step distance and squared-norm contraction criteria -/

namespace Dynamics

section MetricContraction

variable {X : Type*} [PseudoMetricSpace X]

private lemma iterate_mul_mem_and_dist_le
    {T : X → X} {s : Set X} {xstar : X} {r : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hmaps : Set.MapsTo T s s)
    (hcontr : ∀ x ∈ s, dist (T^[r] x) xstar ≤ θ * dist x xstar)
    {y : X} (hy : y ∈ s) (m : ℕ) :
    T^[m * r] y ∈ s ∧ dist (T^[m * r] y) xstar ≤ θ ^ m * dist y xstar := by
  induction m with
  | zero => simp [hy]
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply]
    refine ⟨hmaps.iterate r ih.1, ?_⟩
    calc
      dist (T^[r] (T^[m * r] y)) xstar
          ≤ θ * dist (T^[m * r] y) xstar := hcontr _ ih.1
      _ ≤ θ * (θ ^ m * dist y xstar) := mul_le_mul_of_nonneg_left ih.2 hθ0
      _ = θ ^ (m + 1) * dist y xstar := by rw [pow_succ']; ring

/-- Multi-step metric contraction implies orbit convergence `T^[n] x → xstar` for every `x ∈ s`
whenever `0 < r`, `0 ≤ θ < 1`, `s` is forward invariant under `T`, and
`dist (T^[r] y) xstar ≤ θ * dist y xstar` on `s`. -/
theorem tendsto_of_iterate_dist_le
    {T : X → X} {s : Set X} {xstar : X} {r : ℕ} {θ : ℝ}
    (hr : 0 < r) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hmaps : Set.MapsTo T s s)
    (hcontr : ∀ y ∈ s, dist (T^[r] y) xstar ≤ θ * dist y xstar)
    {x : X} (hx : x ∈ s) :
    Tendsto (fun n : ℕ ↦ T^[n] x) atTop (𝓝 xstar) := by
  let K : ℝ := (Finset.range r).sup' ⟨0, Finset.mem_range.mpr hr⟩
    fun j ↦ dist (T^[j] x) xstar
  have hbound : ∀ n : ℕ, dist (T^[n] x) xstar ≤ θ ^ (n / r) * K := by
    intro n
    have hmod : n % r < r := Nat.mod_lt n hr
    have hsplit : n / r * r + n % r = n := Nat.div_add_mod' n r
    have hj_mem : T^[n % r] x ∈ s := hmaps.iterate (n % r) hx
    have hj_le : dist (T^[n % r] x) xstar ≤ K :=
      Finset.le_sup' (fun j ↦ dist (T^[j] x) xstar) (Finset.mem_range.mpr hmod)
    nth_rw 1 [← hsplit]
    rw [Function.iterate_add_apply]
    calc
      dist (T^[n / r * r] (T^[n % r] x)) xstar
          ≤ θ ^ (n / r) * dist (T^[n % r] x) xstar :=
            (iterate_mul_mem_and_dist_le hθ0 hmaps hcontr hj_mem (n / r)).2
      _ ≤ θ ^ (n / r) * K := mul_le_mul_of_nonneg_left hj_le (pow_nonneg hθ0 _)
  have hdiv : Tendsto (fun n : ℕ ↦ n / r) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    exact ⟨B * r, fun n hn ↦ (Nat.le_div_iff_mul_le hr).mpr hn⟩
  have hlim : Tendsto (fun n : ℕ ↦ θ ^ (n / r) * K) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).comp hdiv
    simpa using hpow.mul_const K
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) hbound hlim)

/-- One-step metric contraction on a forward-invariant set `s` implies discrete-time global
asymptotic stability in `s` without requiring continuity of `T`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_of_dist_le
    {T : X → X} {s : Set X} {xstar : X} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hmaps : Set.MapsTo T s s)
    (hcontr : ∀ x ∈ s, dist (T x) xstar ≤ θ * dist x xstar) :
    IsDiscreteGloballyAsymptoticallyStableIn T s xstar := by
  rw [isDiscreteGloballyAsymptoticallyStableIn_iff_dist]
  refine ⟨fun ε hε ↦ ⟨ε, hε, fun x hxs hxε n ↦ ?_⟩, fun x hxs ↦ ?_⟩
  · have hmem : T^[n] x ∈ s ∧ dist (T^[n] x) xstar ≤ θ ^ n * dist x xstar := by
      simpa only [Nat.mul_one] using
        iterate_mul_mem_and_dist_le (r := 1) hθ0 hmaps
          (fun y hy ↦ by simpa only [Function.iterate_one] using hcontr y hy) hxs n
    have hpow1 : θ ^ n ≤ 1 := pow_le_one₀ hθ0 hθ1.le
    calc
      dist (T^[n] x) xstar ≤ θ ^ n * dist x xstar := hmem.2
      _ ≤ 1 * dist x xstar := mul_le_mul_of_nonneg_right hpow1 dist_nonneg
      _ < ε := by simpa only [one_mul] using hxε
  · exact tendsto_iff_dist_tendsto_zero.mp
      (tendsto_of_iterate_dist_le (r := 1) zero_lt_one hθ0 hθ1 hmaps
        (fun y hy ↦ by simpa only [Function.iterate_one] using hcontr y hy) hxs)

private lemma iterate_continuousAt_of_isFixedPt {Y : Type*} [TopologicalSpace Y]
    {T : Y → Y} {xstar : Y} (hfix : T xstar = xstar) (hcont : ContinuousAt T xstar) (j : ℕ) :
    T^[j] xstar = xstar ∧ ContinuousAt (T^[j]) xstar := by
  induction j with
  | zero => exact ⟨rfl, continuousAt_id⟩
  | succ j ih =>
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply', ih.1, hfix]
    · rw [Function.iterate_succ']
      exact hcont.comp_of_eq ih.2 ih.1

/-- Multi-step metric contraction (`0 < r`) on a forward-invariant set `s`, paired with
`T xstar = xstar` and `ContinuousAt T xstar`, implies discrete-time global asymptotic stability
in `s`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_of_iterate_dist_le
    {T : X → X} {s : Set X} {xstar : X} {r : ℕ} {θ : ℝ}
    (hr : 0 < r) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hmaps : Set.MapsTo T s s)
    (hfix : T xstar = xstar) (hcont : ContinuousAt T xstar)
    (hcontr : ∀ x ∈ s, dist (T^[r] x) xstar ≤ θ * dist x xstar) :
    IsDiscreteGloballyAsymptoticallyStableIn T s xstar := by
  rw [isDiscreteGloballyAsymptoticallyStableIn_iff_dist]
  refine ⟨fun ε hε ↦ ?_, fun x hxs ↦ ?_⟩
  · have hstep_delta : ∀ j : Fin r, ∃ δ > 0,
        ∀ y : X, dist y xstar < δ → dist (T^[j.val] y) xstar < ε := by
      intro j
      obtain ⟨hf, hc⟩ := iterate_continuousAt_of_isFixedPt hfix hcont j.val
      have hpre := Metric.continuousAt_iff.mp hc ε hε
      simpa only [hf] using hpre
    choose δ_fn hδ_pos hδ_prop using hstep_delta
    let δ : ℝ := (Finset.univ : Finset (Fin r)).inf'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩) δ_fn
    have hδ_gt : 0 < δ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ_pos j
    refine ⟨δ, hδ_gt, fun x hxs hxδ n ↦ ?_⟩
    have hmod : n % r < r := Nat.mod_lt n hr
    have hsplit : n % r + (n / r) * r = n := by
      rw [Nat.add_comm]
      exact Nat.div_add_mod' n r
    rw [← hsplit, Function.iterate_add_apply]
    have hmr : dist (T^[(n / r) * r] x) xstar ≤ θ ^ (n / r) * dist x xstar :=
      (iterate_mul_mem_and_dist_le hθ0 hmaps hcontr hxs (n / r)).2
    have hmr_lt : dist (T^[(n / r) * r] x) xstar < δ_fn ⟨n % r, hmod⟩ := by
      have hpow1 : θ ^ (n / r) ≤ 1 := pow_le_one₀ hθ0 hθ1.le
      have hδ_le : δ ≤ δ_fn ⟨n % r, hmod⟩ :=
        Finset.inf'_le δ_fn (Finset.mem_univ ⟨n % r, hmod⟩)
      calc
        dist (T^[(n / r) * r] x) xstar ≤ θ ^ (n / r) * dist x xstar := hmr
        _ ≤ 1 * dist x xstar := mul_le_mul_of_nonneg_right hpow1 dist_nonneg
        _ < δ := by simpa only [one_mul] using hxδ
        _ ≤ δ_fn ⟨n % r, hmod⟩ := hδ_le
    exact hδ_prop ⟨n % r, hmod⟩ _ hmr_lt
  · exact tendsto_iff_dist_tendsto_zero.mp
      (tendsto_of_iterate_dist_le hr hθ0 hθ1 hmaps hcontr hxs)

end MetricContraction

section NormSqContraction

variable {E : Type*} [SeminormedAddCommGroup E]

private lemma norm_sub_le_sqrt_inv_of_alpha_sq {x y : E} {α : ℝ}
    (hα : 1 < α) (hsq : α * ‖y‖ ^ 2 ≤ ‖x‖ ^ 2) :
    ‖y‖ ≤ √(α⁻¹) * ‖x‖ := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hsq_le : ‖y‖ ^ 2 ≤ (√(α⁻¹) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hα_pos.le)]
    have hdiv := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hα_pos.le)
    have hlhs : α⁻¹ * (α * ‖y‖ ^ 2) = ‖y‖ ^ 2 := by field_simp [hα_pos.ne']
    rwa [hlhs] at hdiv
  exact le_of_sq_le_sq hsq_le (by positivity)

/-- One-step squared-norm contraction `α * ‖T x - xstar‖ ^ 2 ≤ ‖x - xstar‖ ^ 2` with `1 < α`
implies global asymptotic stability of `xstar` in `s` without requiring continuity. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_of_norm_sq_le
    {T : E → E} {s : Set E} {xstar : E} {α : ℝ}
    (hα : 1 < α) (hmaps : Set.MapsTo T s s)
    (hcontr : ∀ x ∈ s, α * ‖T x - xstar‖ ^ 2 ≤ ‖x - xstar‖ ^ 2) :
    IsDiscreteGloballyAsymptoticallyStableIn T s xstar := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hθ0 : 0 ≤ √(α⁻¹) := Real.sqrt_nonneg _
  have hθ1 : √(α⁻¹) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (inv_nonneg.mpr hα_pos.le) (inv_lt_one_of_one_lt₀ hα)
  refine isDiscreteGloballyAsymptoticallyStableIn_of_dist_le hθ0 hθ1 hmaps fun x hx ↦ ?_
  simpa only [dist_eq_norm] using norm_sub_le_sqrt_inv_of_alpha_sq hα (hcontr x hx)

/-- **Multi-step squared-norm contraction criterion** (Spahn–Zeilberger / Hogan–Zeilberger): if
`0 < r`, `1 < α`, `s` is forward invariant under `T`, `T xstar = xstar`, `ContinuousAt T xstar`,
and `α * ‖T^[r] x - xstar‖ ^ 2 ≤ ‖x - xstar‖ ^ 2` for all `x ∈ s`, then `xstar` is globally
asymptotically stable in `s` under `T`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_of_iterate_norm_sq_le
    {T : E → E} {s : Set E} {xstar : E} {r : ℕ} {α : ℝ}
    (hr : 0 < r) (hα : 1 < α) (hmaps : Set.MapsTo T s s)
    (hfix : T xstar = xstar) (hcont : ContinuousAt T xstar)
    (hcontr : ∀ x ∈ s, α * ‖T^[r] x - xstar‖ ^ 2 ≤ ‖x - xstar‖ ^ 2) :
    IsDiscreteGloballyAsymptoticallyStableIn T s xstar := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hθ0 : 0 ≤ √(α⁻¹) := Real.sqrt_nonneg _
  have hθ1 : √(α⁻¹) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (inv_nonneg.mpr hα_pos.le) (inv_lt_one_of_one_lt₀ hα)
  refine isDiscreteGloballyAsymptoticallyStableIn_of_iterate_dist_le hr hθ0 hθ1 hmaps hfix hcont
    fun x hx ↦ ?_
  simpa only [dist_eq_norm] using norm_sub_le_sqrt_inv_of_alpha_sq hα (hcontr x hx)

/-- Squared Euclidean `L²` norm difference formula on `EuclideanSpace ℝ (Fin k)`. -/
theorem euclideanSpace_norm_sq_sub {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    ‖x - y‖ ^ 2 = ∑ i : Fin k, (x i - y i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

end NormSqContraction

/-! ### 2. Companion shift embedding (`Targem`) and delay-to-vector bridges -/

section CompanionShift

variable {α : Type*} {m : ℕ}

/-- **State-space companion shift** (`Targem`) associated with an $m$-step delay step function
`F : (Fin m → α) → α`: maps `(w 0, w 1, ..., w (m - 1))` to
`(w 1, ..., w (m - 1), F w)`. -/
@[expose] def companionShift (F : (Fin m → α) → α) (w : Fin m → α) : Fin m → α :=
  fun i : Fin m ↦ if h : i.val + 1 < m then w ⟨i.val + 1, h⟩ else F w

/-- Definitional unfolding of `Dynamics.companionShift`. -/
theorem companionShift_def (F : (Fin m → α) → α) :
    companionShift F =
      fun w i ↦ if h : i.val + 1 < m then w ⟨i.val + 1, h⟩ else F w :=
  rfl

/-- Pointwise evaluation formula for `Dynamics.companionShift`. -/
@[simp, grind =]
theorem companionShift_apply (F : (Fin m → α) → α) (w : Fin m → α) (i : Fin m) :
    companionShift F w i = if h : i.val + 1 < m then w ⟨i.val + 1, h⟩ else F w :=
  rfl

/-- Shift-coordinate formula for `companionShift F w` when `i.1 + 1 < m`. -/
theorem companionShift_apply_lt (F : (Fin m → α) → α) (w : Fin m → α)
    {i : Fin m} (hi : i.val + 1 < m) :
    companionShift F w i = w ⟨i.val + 1, hi⟩ := by
  simp only [companionShift_apply, hi, ↓reduceDIte]

/-- Last-coordinate formula for `companionShift F w` when `¬ i.1 + 1 < m`. -/
theorem companionShift_apply_last (F : (Fin m → α) → α) (w : Fin m → α)
    {i : Fin m} (hi : ¬ i.val + 1 < m) :
    companionShift F w i = F w := by
  simp only [companionShift_apply, hi, ↓reduceDIte]

/-- Exact state-to-orbit correspondence: the `n`-th iterate of `companionShift F` evaluated at
coordinate `i : Fin m` equals `delayOrbit F init (n + i)`. -/
@[simp, grind =]
theorem companionShift_iterate_apply (F : (Fin m → α) → α) (init : Fin m → α)
    (n : ℕ) (i : Fin m) :
    ((companionShift F)^[n] init) i = delayOrbit F init (n + i.val) := by
  induction n generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.zero_add, delayOrbit_lt _ _ i.isLt, Fin.eta]
  | succ n ih =>
    rw [Function.iterate_succ_apply', companionShift_apply]
    by_cases hi : i.val + 1 < m
    · simp only [hi, ↓reduceDIte]
      rw [ih ⟨i.val + 1, hi⟩]
      have hidx : n + (⟨i.val + 1, hi⟩ : Fin m).val = (n + 1) + i.val := by
        dsimp
        omega
      rw [hidx]
    · simp only [hi, ↓reduceDIte]
      have him : n + 1 + i.val = n + m := by omega
      rw [him, delayOrbit_add]
      congr 1
      ext j
      exact ih j

/-- A constant vector `fun _ ↦ c` is fixed by `companionShift F` (`0 < m`) if and only if
`F (fun _ ↦ c) = c`. -/
theorem companionShift_const_eq_iff (hm : 0 < m) (F : (Fin m → α) → α) (c : α) :
    companionShift F (fun _ ↦ c) = (fun _ ↦ c) ↔ F (fun _ ↦ c) = c := by
  constructor
  · intro h
    have hi := congr_fun h ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    have hnot : ¬ (m - 1) + 1 < m := by omega
    simpa only [companionShift_apply, hnot, ↓reduceDIte] using hi
  · intro hF
    ext i
    rw [companionShift_apply]
    split_ifs <;> simp only [hF]

/-- Product set `{w : Fin m → α | ∀ i, w i ∈ s}` (`0 < m`) is forward invariant under
`companionShift F` if and only if `F` maps `s^m` into `s`. -/
theorem mapsTo_companionShift_iff (hm : 0 < m) (F : (Fin m → α) → α) (s : Set α) :
    Set.MapsTo (companionShift F) {w : Fin m → α | ∀ i, w i ∈ s}
        {w : Fin m → α | ∀ i, w i ∈ s} ↔
      Set.MapsTo F (Set.pi Set.univ fun _ : Fin m ↦ s) s := by
  constructor
  · intro hmaps w hw
    have hw' : ∀ i : Fin m, w i ∈ s := fun i ↦ hw i trivial
    have hmem := hmaps hw' ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    have hnot : ¬ (m - 1) + 1 < m := by omega
    simpa only [companionShift_apply, hnot, ↓reduceDIte] using hmem
  · intro hmaps w hw i
    rw [companionShift_apply]
    split_ifs with hi
    · exact hw ⟨i.val + 1, hi⟩
    · exact hmaps fun j _ ↦ hw j

/-- Continuity of `companionShift F` at `w` follows from `ContinuousAt F w`. -/
theorem continuousAt_companionShift [TopologicalSpace α] {F : (Fin m → α) → α} {w : Fin m → α}
    (hF : ContinuousAt F w) :
    ContinuousAt (companionShift F) w := by
  rw [continuousAt_pi]
  intro i
  rw [companionShift_def]
  by_cases hi : i.val + 1 < m
  · simp only [hi, ↓reduceDIte]
    exact continuousAt_apply ⟨i.val + 1, hi⟩ w
  · simp only [hi, ↓reduceDIte]
    exact hF

/-- Orbit convergence of `companionShift F` to a constant equilibrium `fun _ ↦ c` (`0 < m`) is
equivalent to scalar convergence `delayOrbit F init n → c`. -/
theorem tendsto_companionShift_iff [TopologicalSpace α] (hm : 0 < m)
    (F : (Fin m → α) → α) (init : Fin m → α) (c : α) :
    Tendsto (fun n : ℕ ↦ (companionShift F)^[n] init) atTop (𝓝 (fun _ ↦ c)) ↔
      Tendsto (delayOrbit F init) atTop (𝓝 c) := by
  rw [tendsto_pi_nhds]
  constructor
  · intro h
    have h0 := h ⟨0, hm⟩
    simpa only [companionShift_iterate_apply, Fin.val_zero, Nat.add_zero] using h0
  · intro h i
    have hshift : Tendsto (fun n : ℕ ↦ delayOrbit F init (n + i.val)) atTop (𝓝 c) :=
      (tendsto_add_atTop_iff_nat i.val).mpr h
    simpa only [companionShift_iterate_apply] using hshift

end CompanionShift

section EuclideanCompanionShift

variable {m : ℕ}

/-- Euclidean `PiLp 2` state-space companion shift on `EuclideanSpace ℝ (Fin m)` associated with
`F : (Fin m → ℝ) → ℝ`. -/
@[expose] def euclideanCompanionShift (F : (Fin m → ℝ) → ℝ) :
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
  fun x ↦ WithLp.toLp 2 (companionShift F x.ofLp)

/-- Definitional unfolding of `Dynamics.euclideanCompanionShift`. -/
theorem euclideanCompanionShift_def (F : (Fin m → ℝ) → ℝ) :
    euclideanCompanionShift F = fun x ↦ WithLp.toLp 2 (companionShift F x.ofLp) :=
  rfl

/-- Evaluation formula for `Dynamics.euclideanCompanionShift`. -/
@[simp, grind =]
theorem euclideanCompanionShift_apply (F : (Fin m → ℝ) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    euclideanCompanionShift F x i = companionShift F x.ofLp i :=
  rfl

/-- Exact state-to-orbit correspondence for `euclideanCompanionShift F`. -/
@[simp, grind =]
theorem euclideanCompanionShift_iterate_apply (F : (Fin m → ℝ) → ℝ)
    (init : Fin m → ℝ) (n : ℕ) (i : Fin m) :
    ((euclideanCompanionShift F)^[n] (WithLp.toLp 2 init)) i = delayOrbit F init (n + i.val) := by
  have hconj : ∀ k : ℕ, (euclideanCompanionShift F)^[k] (WithLp.toLp 2 init) =
      WithLp.toLp 2 ((companionShift F)^[k] init) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      rfl
  rw [hconj n]
  exact companionShift_iterate_apply F init n i

end EuclideanCompanionShift

section DelayAbsContraction

/-- **Global `L^∞` contraction theorem for delay companion shifts**: if `0 < m`, `0 ≤ θ < 1`,
`F` maps `I^m` into `I`, and `|F w - xstar| ≤ θ * max_i |w i - xstar|` on `I^m` (expressed as
`∀ r ≥ 0, (∀ i, |w i - xstar| ≤ r) → |F w - xstar| ≤ θ * r`), then `fun _ ↦ xstar` is globally
asymptotically stable in `{w | ∀ i, w i ∈ I}` under `companionShift F`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_companionShift_of_abs_sub_le
    {m : ℕ} (hm : 0 < m) {I : Set ℝ} {F : (Fin m → ℝ) → ℝ} {xstar θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hmaps : Set.MapsTo F (Set.pi Set.univ fun _ : Fin m ↦ I) I)
    (hcontr : ∀ w : Fin m → ℝ, (∀ i, w i ∈ I) → ∀ r ≥ 0,
      (∀ i, |w i - xstar| ≤ r) → |F w - xstar| ≤ θ * r) :
    IsDiscreteGloballyAsymptoticallyStableIn (companionShift F)
      {w : Fin m → ℝ | ∀ i, w i ∈ I} (fun _ ↦ xstar) := by
  let S : Set (Fin m → ℝ) := {w : Fin m → ℝ | ∀ i, w i ∈ I}
  have hS_maps : Set.MapsTo (companionShift F) S S :=
    (mapsTo_companionShift_iff hm F I).mpr hmaps
  have hstep_norm : ∀ w ∈ S, ‖companionShift F w - (fun _ ↦ xstar)‖ ≤ ‖w - (fun _ ↦ xstar)‖ := by
    intro w hw
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, companionShift_apply]
    split_ifs with hi
    · rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm (w - fun _ ↦ xstar) ⟨i.val + 1, hi⟩
    · have hle := hcontr w hw ‖w - (fun _ ↦ xstar)‖ (norm_nonneg _) fun j ↦ by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm (w - fun _ ↦ xstar) j
      exact hle.trans (mul_le_of_le_one_left (norm_nonneg _) hθ1.le)
  have hiter_noninc : ∀ w ∈ S, ∀ n : ℕ,
      ‖(companionShift F)^[n] w - (fun _ ↦ xstar)‖ ≤ ‖w - (fun _ ↦ xstar)‖ := by
    intro w hw n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hstep_norm _ (hS_maps.iterate n hw)).trans ih
  have hm_contr : ∀ w ∈ S,
      dist ((companionShift F)^[m] w) (fun _ ↦ xstar) ≤ θ * dist w (fun _ ↦ xstar) := by
    intro w hw
    rw [dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hθ0 (norm_nonneg _))).mpr fun i ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, companionShift_iterate_apply]
    have hm_split : m + i.val = i.val + m := Nat.add_comm m i.val
    rw [hm_split, delayOrbit_add]
    let z : Fin m → ℝ := fun j ↦ delayOrbit F w (i.val + j.val)
    have hz_eq : z = (companionShift F)^[i.val] w := by
      ext j
      exact (companionShift_iterate_apply F w i.val j).symm
    have hz_mem : ∀ j, z j ∈ I := by
      rw [hz_eq]
      exact hS_maps.iterate i.val hw
    have hz_bound : ∀ j, |z j - xstar| ≤ ‖w - (fun _ ↦ xstar)‖ := by
      intro j
      rw [hz_eq]
      let v : Fin m → ℝ := (companionShift F)^[i.val] w - fun _ : Fin m ↦ xstar
      calc
        |((companionShift F)^[i.val] w) j - xstar| = ‖v j‖ := by
          rw [Real.norm_eq_abs]
          rfl
        _ ≤ ‖v‖ := norm_le_pi_norm v j
        _ ≤ ‖w - (fun _ ↦ xstar)‖ := hiter_noninc w hw i.val
    exact hcontr z hz_mem ‖w - (fun _ : Fin m ↦ xstar)‖ (norm_nonneg _) hz_bound
  rw [isDiscreteGloballyAsymptoticallyStableIn_iff_norm]
  refine ⟨fun ε hε ↦ ⟨ε, hε, fun w hws hwε n ↦ (hiter_noninc w hws n).trans_lt hwε⟩,
    fun w hws ↦ tendsto_iff_dist_tendsto_zero.mp
      (tendsto_of_iterate_dist_le hm hθ0 hθ1 hS_maps hm_contr hws)⟩

/-- Scalar delay-orbit consequence of `L^∞` contraction on an invariant set `I`: if `0 < m`,
`0 ≤ θ < 1`, `F` maps `I^m` into `I`, and `|F w - xstar| ≤ θ * max_i |w i - xstar|` on `I^m`, then
every `delayOrbit F init` with `init` in `I` remains in `I` and converges to `xstar`. -/
theorem tendsto_delayOrbit_of_abs_sub_le
    {m : ℕ} (hm : 0 < m) {I : Set ℝ} {F : (Fin m → ℝ) → ℝ} {xstar θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hmaps : Set.MapsTo F (Set.pi Set.univ fun _ : Fin m ↦ I) I)
    (hcontr : ∀ w : Fin m → ℝ, (∀ i, w i ∈ I) → ∀ r ≥ 0,
      (∀ i, |w i - xstar| ≤ r) → |F w - xstar| ≤ θ * r)
    {init : Fin m → ℝ} (hinit : ∀ i : Fin m, init i ∈ I) :
    (∀ n : ℕ, delayOrbit F init n ∈ I) ∧ Tendsto (delayOrbit F init) atTop (𝓝 xstar) := by
  refine ⟨delayOrbit_mem_of_mapsTo hmaps hinit, ?_⟩
  have hgas :=
    isDiscreteGloballyAsymptoticallyStableIn_companionShift_of_abs_sub_le hm hθ0 hθ1 hmaps hcontr
  exact (tendsto_companionShift_iff hm F init xstar).mp (hgas.tendsto hinit)

end DelayAbsContraction

end Dynamics

/-! ### 3. $2 \times 2$ Schur–Jury equivalence and multiple-equilibrium obstruction -/

namespace Matrix

/-- **Trace–determinant Jury criterion for $2 \times 2$ real matrices**:
`A : Matrix (Fin 2) (Fin 2) ℝ` is Schur stable (`A ^ k → 0`) if and only if
`0 < 1 - A.trace + A.det`, `0 < 1 + A.trace + A.det`, and `A.det < 1`. -/
theorem isSchurStable_finTwo_iff_jury {A : Matrix (Fin 2) (Fin 2) ℝ} :
    A.IsSchurStable ↔ 0 < 1 - A.trace + A.det ∧ 0 < 1 + A.trace + A.det ∧ A.det < 1 := by
  let B : ℝ := -A.trace
  let C : ℝ := A.det
  obtain ⟨z₁, z₂, hroots⟩ := PaperLib.Dynamics.exists_isQuadraticRootPair B C
  have hchar : (A.map Complex.ofRealHom).charpoly =
      (Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂) := by
    have hcp : A.charpoly = PaperLib.Dynamics.monicQuadraticPoly B C := by
      rw [charpoly_fin_two, PaperLib.Dynamics.monicQuadraticPoly_def]
      dsimp only [B, C]
      rw [map_neg, neg_mul, sub_eq_add_neg]
    have halg : Complex.ofRealHom = algebraMap ℝ ℂ := rfl
    rw [charpoly_map, hcp, halg, ← PaperLib.Dynamics.isQuadraticRootPair_iff_map_eq]
    exact hroots
  have hspec : ∀ μ : ℂ, μ ∈ spectrum ℂ (A.map Complex.ofRealHom) ↔ μ = z₁ ∨ μ = z₂ := by
    intro μ
    rw [mem_spectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot.def, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rw [isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  have hforall : (∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ < 1) ↔
      ‖z₁‖ < 1 ∧ ‖z₂‖ < 1 := by
    constructor
    · intro h
      exact ⟨h z₁ ((hspec z₁).mpr (Or.inl rfl)), h z₂ ((hspec z₂).mpr (Or.inr rfl))⟩
    · rintro ⟨h1, h2⟩ μ hμ
      rcases (hspec μ).mp hμ with rfl | rfl <;> assumption
  rw [hforall, PaperLib.Dynamics.jury_norm_lt_one_unconditional_iff hroots]
  simp only [PaperLib.Dynamics.monicQuadraticEval_one,
    PaperLib.Dynamics.monicQuadraticEval_neg_one, B, C]
  constructor
  · rintro ⟨h1, hm1, hd⟩
    exact ⟨by linarith, by linarith, hd⟩
  · rintro ⟨h1, hm1, hd⟩
    exact ⟨by linarith, by linarith, hd⟩

end Matrix

namespace Dynamics

open PaperLib.Dynamics

private theorem hasFDerivAt_planarVec (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ)
    (hdiff : DifferentiableAt ℝ W z) :
    HasFDerivAt (planarVecEquiv.symm ∘ W ∘ planarVecEquiv)
      (Matrix.mulVecLin (planarJacobianMatrix W z)).toContinuousLinearMap
      (planarVecEquiv.symm z) := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fderiv ℝ W z
  let e : (Fin 2 → ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun v ↦ (v 0, v 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := planarVecEquiv.left_inv
      right_inv := planarVecEquiv.right_inv
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := planarVecEquiv.continuous
      continuous_invFun := planarVecEquiv.symm.continuous }
  have hW : HasFDerivAt W L z := hdiff.hasFDerivAt
  have he1 : HasFDerivAt planarVecEquiv e.toContinuousLinearMap (planarVecEquiv.symm z) :=
    e.toContinuousLinearMap.hasFDerivAt
  have he2 : HasFDerivAt planarVecEquiv.symm e.symm.toContinuousLinearMap
      (W (planarVecEquiv (planarVecEquiv.symm z))) :=
    e.symm.toContinuousLinearMap.hasFDerivAt
  have hWz : W (planarVecEquiv (planarVecEquiv.symm z)) = W z := by
    rw [planarVecEquiv.apply_symm_apply]
  rw [hWz] at he2
  have hcomp : HasFDerivAt (planarVecEquiv.symm ∘ W ∘ planarVecEquiv)
      (e.symm.toContinuousLinearMap.comp (L.comp e.toContinuousLinearMap))
      (planarVecEquiv.symm z) := by
    refine he2.comp (planarVecEquiv.symm z) ?_
    have hW' : HasFDerivAt W L (planarVecEquiv (planarVecEquiv.symm z)) := by
      rwa [planarVecEquiv.apply_symm_apply]
    exact hW'.comp (planarVecEquiv.symm z) he1
  have hlin : (e.symm.toContinuousLinearMap.comp (L.comp e.toContinuousLinearMap)) =
      (Matrix.mulVecLin (planarJacobianMatrix W z)).toContinuousLinearMap := by
    ext v i
    have hmul0 : (planarJacobianMatrix W z *ᵥ v) 0 = (L (1, 0)).1 * v 0 + (L (0, 1)).1 * v 1 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, planarJacobianMatrix_zero_zero,
        planarJacobianMatrix_zero_one, L]
    have hmul1 : (planarJacobianMatrix W z *ᵥ v) 1 = (L (1, 0)).2 * v 0 + (L (0, 1)).2 * v 1 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, planarJacobianMatrix_one_zero,
        planarJacobianMatrix_one_one, L]
    have hv_eq : e v = v 0 • (1, 0) + v 1 • (0, 1) :=
      Prod.ext (by change v 0 = v 0 * 1 + v 1 * 0; ring)
        (by change v 1 = v 0 * 0 + v 1 * 1; ring)
    have hLv : L (e v) = v 0 • L (1, 0) + v 1 • L (0, 1) := by
      rw [hv_eq, L.map_add, L.map_smul, L.map_smul]
    have he0 : ∀ p : ℝ × ℝ, (e.symm p) 0 = p.1 := fun _ ↦ rfl
    have he1' : ∀ p : ℝ × ℝ, (e.symm p) 1 = p.2 := fun _ ↦ rfl
    fin_cases i
    · change (e.symm (L (e v))) 0 = (planarJacobianMatrix W z *ᵥ v) 0
      rw [hLv, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, he0, he0, hmul0]
      ring
    · change (e.symm (L (e v))) 1 = (planarJacobianMatrix W z *ᵥ v) 1
      rw [hLv, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, he1', he1', hmul1]
      ring
  rwa [hlin] at hcomp

/-- A planar differentiable fixed point `z` of `W : ℝ × ℝ → ℝ × ℝ` satisfies
`(planarJacobianMatrix W z).IsSchurStable` if and only if it is an attracting planar fixed point
(`IsPlanarAttractingFixedPt W z`). -/
theorem isSchurStable_planarJacobianMatrix_iff {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z) :
    (planarJacobianMatrix W z).IsSchurStable ↔ IsPlanarAttractingFixedPt W z := by
  rw [Matrix.isSchurStable_finTwo_iff_jury, isPlanarAttractingFixedPt_iff_jury hfix hdiff]
  simp only [monicQuadraticEval_one, monicQuadraticEval_neg_one, planarCharPolyB_apply,
    planarCharPolyC_apply]
  constructor
  · rintro ⟨h1, hm1, hdet⟩
    exact ⟨by linarith, by linarith, hdet⟩
  · rintro ⟨h1, hm1, hdet⟩
    exact ⟨by linarith, by linarith, hdet⟩

/-- Every attracting planar fixed point (`IsPlanarAttractingFixedPt W z`, in particular whenever
the Jury inequalities `0 < F(1)`, `0 < F(-1)`, and `C < 1` hold) is discrete-time locally
asymptotically stable under `W`. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_isPlanarAttractingFixedPt
    {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} (h : IsPlanarAttractingFixedPt W z) :
    IsDiscreteLocallyAsymptoticallyStable W z := by
  let WVec : (Fin 2 → ℝ) → (Fin 2 → ℝ) := planarVecEquiv.symm ∘ W ∘ planarVecEquiv
  let vstar : Fin 2 → ℝ := planarVecEquiv.symm z
  have hvfix : WVec vstar = vstar := by
    dsimp only [WVec, vstar, Function.comp_apply]
    rw [planarVecEquiv.apply_symm_apply, h.isFixedPt]
  have hfderiv : HasFDerivAt WVec
      (Matrix.mulVecLin (planarJacobianMatrix W z)).toContinuousLinearMap vstar :=
    hasFDerivAt_planarVec W z h.differentiableAt
  have hJ : (planarJacobianMatrix W z).IsSchurStable :=
    (isSchurStable_planarJacobianMatrix_iff h.isFixedPt h.differentiableAt).mpr h
  have hstabVec : IsDiscreteLocallyAsymptoticallyStable WVec vstar :=
    isDiscreteLocallyAsymptoticallyStable_of_isSchurStable hvfix hfderiv hJ
  have hconj : Function.Semiconj planarVecEquiv WVec W := fun v ↦ by
    simp only [WVec, Function.comp_apply, planarVecEquiv.apply_symm_apply]
  have heq : IsDiscreteLocallyAsymptoticallyStable W (planarVecEquiv vstar) ↔
      IsDiscreteLocallyAsymptoticallyStable WVec vstar :=
    isDiscreteLocallyAsymptoticallyStable_homeomorph_iff planarVecEquiv hconj
  simpa only [vstar, planarVecEquiv.apply_symm_apply] using heq.mpr hstabVec

/-- **Multiple-equilibrium obstruction to global stability**: in any `T2Space`, if `s` contains a
fixed point `x₂ ≠ x₁` of `f`, then `x₁` cannot be discrete-time globally asymptotically stable
in `s` under `f`. -/
theorem not_isDiscreteGloballyAsymptoticallyStableIn_of_exists_ne_fixedPt
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : X → X} {s : Set X} {x₁ x₂ : X}
    (hx₂ : x₂ ∈ s) (hne : x₁ ≠ x₂) (hfix : Function.IsFixedPt f x₂) :
    ¬ IsDiscreteGloballyAsymptoticallyStableIn f s x₁ := by
  intro hgas
  have htend1 : Tendsto (fun n : ℕ ↦ f^[n] x₂) atTop (𝓝 x₁) := hgas.tendsto hx₂
  have hconst : ∀ n : ℕ, f^[n] x₂ = x₂ := fun n ↦ hfix.iterate n
  have htend2 : Tendsto (fun n : ℕ ↦ f^[n] x₂) atTop (𝓝 x₂) :=
    tendsto_const_nhds.congr fun n ↦ (hconst n).symm
  exact hne (tendsto_nhds_unique htend1 htend2)

end Dynamics

/-! ### 4. Linear-fractional recurrences and invariant boundedness -/

namespace Dynamics

section LinearFractional

/-- Degree-$1$ rational difference equation step operator
`(a₀ + ∑ i, a i * w i) / (b₀ + ∑ i, b i * w i)`. -/
@[expose] noncomputable def posLinearFractionalStep {k : ℕ} (a₀ : ℝ) (a : Fin k → ℝ)
    (b₀ : ℝ) (b : Fin k → ℝ) (w : Fin k → ℝ) : ℝ :=
  (a₀ + ∑ i : Fin k, a i * w i) / (b₀ + ∑ i : Fin k, b i * w i)

/-- Definitional unfolding of `Dynamics.posLinearFractionalStep`. -/
theorem posLinearFractionalStep_def {k : ℕ} (a₀ : ℝ) (a : Fin k → ℝ)
    (b₀ : ℝ) (b : Fin k → ℝ) :
    posLinearFractionalStep a₀ a b₀ b =
      fun w ↦ (a₀ + ∑ i : Fin k, a i * w i) / (b₀ + ∑ i : Fin k, b i * w i) :=
  rfl

/-- Pointwise evaluation formula for `Dynamics.posLinearFractionalStep`. -/
@[simp, grind =]
theorem posLinearFractionalStep_apply {k : ℕ} (a₀ : ℝ) (a : Fin k → ℝ)
    (b₀ : ℝ) (b : Fin k → ℝ) (w : Fin k → ℝ) :
    posLinearFractionalStep a₀ a b₀ b w =
      (a₀ + ∑ i : Fin k, a i * w i) / (b₀ + ∑ i : Fin k, b i * w i) :=
  rfl

private lemma affine_pos_of_nonneg {k : ℕ} {c₀ : ℝ} {c : Fin k → ℝ} {w : Fin k → ℝ}
    (hc₀ : 0 ≤ c₀) (hc : ∀ i, 0 ≤ c i) (hpos : 0 < c₀ ∨ ∃ i, 0 < c i)
    (hw : ∀ i, 0 < w i) :
    0 < c₀ + ∑ i : Fin k, c i * w i := by
  have hsum_nn : 0 ≤ ∑ i : Fin k, c i * w i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hw i).le
  rcases hpos with h0 | ⟨i₀, hi₀⟩
  · linarith
  · have hterm : 0 < c i₀ * w i₀ := mul_pos hi₀ (hw i₀)
    have hle : c i₀ * w i₀ ≤ ∑ i : Fin k, c i * w i :=
      Finset.single_le_sum (fun i _ ↦ mul_nonneg (hc i) (hw i).le) (Finset.mem_univ i₀)
    linarith

/-- Positivity of `posLinearFractionalStep` on `(0, ∞)^k` when coefficients are nonnegative and
both numerator and denominator have at least one strictly positive coefficient. -/
theorem posLinearFractionalStep_pos {k : ℕ} {a₀ : ℝ} {a : Fin k → ℝ} {b₀ : ℝ} {b : Fin k → ℝ}
    (ha₀ : 0 ≤ a₀) (ha : ∀ i, 0 ≤ a i) (ha_pos : 0 < a₀ ∨ ∃ i, 0 < a i)
    (hb₀ : 0 ≤ b₀) (hb : ∀ i, 0 ≤ b i) (hb_pos : 0 < b₀ ∨ ∃ i, 0 < b i)
    {w : Fin k → ℝ} (hw : ∀ i, 0 < w i) :
    0 < posLinearFractionalStep a₀ a b₀ b w :=
  div_pos (affine_pos_of_nonneg ha₀ ha ha_pos hw) (affine_pos_of_nonneg hb₀ hb hb_pos hw)

/-- Forward invariance of `(0, ∞)^k` under `posLinearFractionalStep`. -/
theorem posLinearFractionalStep_mapsTo_Ioi {k : ℕ} {a₀ : ℝ} {a : Fin k → ℝ}
    {b₀ : ℝ} {b : Fin k → ℝ}
    (ha₀ : 0 ≤ a₀) (ha : ∀ i, 0 ≤ a i) (ha_pos : 0 < a₀ ∨ ∃ i, 0 < a i)
    (hb₀ : 0 ≤ b₀) (hb : ∀ i, 0 ≤ b i) (hb_pos : 0 < b₀ ∨ ∃ i, 0 < b i) :
    Set.MapsTo (posLinearFractionalStep a₀ a b₀ b)
      (Set.pi Set.univ fun _ : Fin k ↦ Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
  fun _ hw ↦ posLinearFractionalStep_pos ha₀ ha ha_pos hb₀ hb hb_pos fun i ↦ hw i trivial

/-- Every canonical `delayOrbit` of a non-degenerate positive linear-fractional recurrence from
positive initial values remains strictly positive for all `n : ℕ`. -/
theorem delayOrbit_posLinearFractionalStep_pos {k : ℕ} {a₀ : ℝ} {a : Fin k → ℝ}
    {b₀ : ℝ} {b : Fin k → ℝ}
    (ha₀ : 0 ≤ a₀) (ha : ∀ i, 0 ≤ a i) (ha_pos : 0 < a₀ ∨ ∃ i, 0 < a i)
    (hb₀ : 0 ≤ b₀) (hb : ∀ i, 0 ≤ b i) (hb_pos : 0 < b₀ ∨ ∃ i, 0 < b i)
    {init : Fin k → ℝ} (hinit : ∀ i, 0 < init i) (n : ℕ) :
    0 < delayOrbit (posLinearFractionalStep a₀ a b₀ b) init n :=
  delayOrbit_mem_of_mapsTo (posLinearFractionalStep_mapsTo_Ioi ha₀ ha ha_pos hb₀ hb hb_pos)
    hinit n

end LinearFractional

section InvariantBoundedness

private lemma eval_mvPolynomial_nonneg_of_coeff_nonneg {k : ℕ}
    {P : MvPolynomial (Fin k) ℝ} (hP_nn : ∀ d, 0 ≤ P.coeff d)
    {u : Fin k → ℝ} (hu : ∀ i, 0 < u i) :
    0 ≤ P.eval u := by
  rw [MvPolynomial.eval_eq']
  exact Finset.sum_nonneg fun d _ ↦
    mul_nonneg (hP_nn d) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hu i).le _)

private lemma coeff_mul_monomial_le_eval {k : ℕ}
    {P : MvPolynomial (Fin k) ℝ} (hP_nn : ∀ d, 0 ≤ P.coeff d)
    {u : Fin k → ℝ} (hu : ∀ i, 0 < u i) (d : Fin k →₀ ℕ) :
    P.coeff d * (∏ i : Fin k, u i ^ d i) ≤ P.eval u := by
  by_cases hd : d ∈ P.support
  · rw [MvPolynomial.eval_eq']
    exact Finset.single_le_sum
      (fun e _ ↦ mul_nonneg (hP_nn e) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hu i).le _)) hd
  · have hzero : P.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
    rw [hzero, zero_mul]
    exact eval_mvPolynomial_nonneg_of_coeff_nonneg hP_nn hu

/-- **Repaired polynomial-invariant boundedness theorem**: let `k > 0` and let `y : ℕ → ℝ` be a
strictly positive sequence admitting a rational invariant
`P(y_n, ..., y_{n+k-1}) / (y_n ... y_{n+k-1}) = C` where `P : MvPolynomial (Fin k) ℝ` has
nonnegative coefficients, positive constant term `0 < P.coeff 0`, and for every coordinate
`i : Fin k` a positive-coefficient dominating monomial $X_i^{d_i} \prod_{j \ne i} X_j$ with
$d_i \ge 2$. Then `y` is uniformly bounded both above and away from `0`: there exist `m > 0` and
`M : ℝ` such that `m ≤ y n ≤ M` for all `n : ℕ`. -/
theorem bounded_of_mvPolynomial_div_prod_invariant {k : ℕ} (hk : 0 < k)
    (P : MvPolynomial (Fin k) ℝ) (y : ℕ → ℝ) (C : ℝ)
    (hy_pos : ∀ n : ℕ, 0 < y n)
    (hinv : ∀ n : ℕ,
      P.eval (fun i : Fin k ↦ y (n + i.val)) / (∏ i : Fin k, y (n + i.val)) = C)
    (hP_nn : ∀ d : Fin k →₀ ℕ, 0 ≤ P.coeff d)
    (hP_const : 0 < P.coeff 0)
    (hP_dom : ∀ i : Fin k, ∃ d ≥ 2,
      0 < P.coeff (Finsupp.single i d + ∑ j ∈ Finset.univ.erase i, Finsupp.single j 1)) :
    ∃ m M : ℝ, 0 < m ∧ ∀ n : ℕ, m ≤ y n ∧ y n ≤ M := by
  choose d_fn hd_ge hc_pos using hP_dom
  let upperOf : Fin k → ℝ := fun i ↦
    max 1 (C / P.coeff (Finsupp.single i (d_fn i) +
      ∑ j ∈ Finset.univ.erase i, Finsupp.single j 1))
  let h_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  let M : ℝ := Finset.univ.sup' h_ne upperOf
  have hM_ge_one : 1 ≤ M :=
    (le_max_left _ _).trans (Finset.le_sup' upperOf (Finset.mem_univ ⟨0, hk⟩))
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge_one
  have hC_pos : 0 < C := by
    have hprod0 : 0 < ∏ i : Fin k, y (0 + i.val) := Finset.prod_pos fun i _ ↦ hy_pos _
    have hP0_pos : 0 < P.eval (fun i : Fin k ↦ y (0 + i.val)) := by
      have h0 := coeff_mul_monomial_le_eval hP_nn (fun i ↦ hy_pos (0 + i.val)) 0
      simp only [FunLike.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at h0
      exact hP_const.trans_le h0
    rw [← hinv 0]
    exact div_pos hP0_pos hprod0
  have hy_upper : ∀ n : ℕ, y n ≤ M := by
    intro n
    let i₀ : Fin k := ⟨0, hk⟩
    let deg : ℕ := d_fn i₀
    let mono : Fin k →₀ ℕ :=
      Finsupp.single i₀ deg + ∑ j ∈ Finset.univ.erase i₀, Finsupp.single j 1
    let c : ℝ := P.coeff mono
    have hc_pos' : 0 < c := hc_pos i₀
    have hd_ge2 : 2 ≤ deg := hd_ge i₀
    let u : Fin k → ℝ := fun j ↦ y (n + j.val)
    have hu_pos : ∀ j : Fin k, 0 < u j := fun j ↦ hy_pos (n + j.val)
    have hprod_pos : 0 < ∏ j : Fin k, u j := Finset.prod_pos fun j _ ↦ hu_pos j
    have hP_eq : P.eval u = C * ∏ j : Fin k, u j := (div_eq_iff hprod_pos.ne').mp (hinv n)
    have hle_eval := coeff_mul_monomial_le_eval hP_nn hu_pos mono
    have hmono_apply : ∀ j : Fin k, mono j = if j = i₀ then deg else 1 := by
      have hsum_apply : ∀ (s : Finset (Fin k)) (g : Fin k → (Fin k →₀ ℕ)) (a : Fin k),
          (∑ x ∈ s, g x) a = ∑ x ∈ s, g x a := by
        intro s g a
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx => simp [hx]
      intro j
      simp only [mono, add_apply, hsum_apply, Finsupp.single_apply]
      by_cases hj : j = i₀ <;> simp [hj]
    have hprod_mono : ∏ j : Fin k, u j ^ mono j =
        u i₀ ^ (deg - 1) * ∏ j : Fin k, u j := by
      have hsplit : ∏ j : Fin k, u j ^ mono j =
          u i₀ ^ deg * ∏ j ∈ Finset.univ.erase i₀, u j := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · rw [hmono_apply i₀]; simp
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [hmono_apply j, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1,
            pow_one]
      have hsplit_base : ∏ j : Fin k, u j =
          u i₀ * ∏ j ∈ Finset.univ.erase i₀, u j :=
        (Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i₀)).symm
      rw [hsplit, hsplit_base]
      have hdeg_split : deg = (deg - 1) + 1 := by omega
      nth_rw 1 [hdeg_split]
      rw [pow_succ]
      ring
    rw [hprod_mono, hP_eq] at hle_eval
    have hpow_le : c * u i₀ ^ (deg - 1) ≤ C := by
      nlinarith [hprod_pos]
    have hyn_le_pow : u i₀ ≤ max 1 (C / c) := by
      by_cases hu1 : u i₀ ≤ 1
      · exact hu1.trans (le_max_left _ _)
      · push Not at hu1
        have h1_le_pow : u i₀ ≤ u i₀ ^ (deg - 1) := by
          have hexp : 1 ≤ deg - 1 := by omega
          simpa only [pow_one] using pow_le_pow_right₀ hu1.le hexp
        have hc_mul : c * u i₀ ≤ C := (mul_le_mul_of_nonneg_left h1_le_pow hc_pos'.le).trans hpow_le
        have hdiv : u i₀ ≤ C / c := (le_div_iff₀' hc_pos').mpr hc_mul
        exact hdiv.trans (le_max_right _ _)
    have hy0_eq : u i₀ = y n := by simp only [u, i₀]; rfl
    rw [hy0_eq] at hyn_le_pow
    exact hyn_le_pow.trans (Finset.le_sup' upperOf (Finset.mem_univ i₀))
  let m : ℝ := P.coeff 0 / (C * M ^ (k - 1))
  have hm_pos : 0 < m := by positivity
  refine ⟨m, M, hm_pos, fun n ↦ ⟨?_, hy_upper n⟩⟩
  let u : Fin k → ℝ := fun j ↦ y (n + j.val)
  have hu_pos : ∀ j : Fin k, 0 < u j := fun j ↦ hy_pos (n + j.val)
  have hprod_pos : 0 < ∏ j : Fin k, u j := Finset.prod_pos fun j _ ↦ hu_pos j
  have hP_eq : P.eval u = C * ∏ j : Fin k, u j := (div_eq_iff hprod_pos.ne').mp (hinv n)
  have hconst_le : P.coeff 0 ≤ C * ∏ j : Fin k, u j := by
    have h0 := coeff_mul_monomial_le_eval hP_nn hu_pos 0
    simp only [FunLike.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at h0
    exact h0.trans_eq hP_eq
  let i₀ : Fin k := ⟨0, hk⟩
  have hsplit : ∏ j : Fin k, u j = u i₀ * ∏ j ∈ Finset.univ.erase i₀, u j :=
    (Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i₀)).symm
  have herase_le : ∏ j ∈ Finset.univ.erase i₀, u j ≤ M ^ (k - 1) := by
    have hprod_set : ∀ s : Finset (Fin k), ∏ j ∈ s, u j ≤ ∏ _j ∈ s, M := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hy_upper (n + a.val)) ih
          (Finset.prod_nonneg fun j _ ↦ (hu_pos j).le) hM_pos.le
    calc
      ∏ j ∈ Finset.univ.erase i₀, u j
          ≤ ∏ _j ∈ Finset.univ.erase i₀, M := hprod_set _
      _ = M ^ (Finset.univ.erase i₀).card := Finset.prod_const _
      _ = M ^ (k - 1) := by rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
  have hmul_le : P.coeff 0 ≤ y n * (C * M ^ (k - 1)) := by
    have hyn : u i₀ = y n := by simp only [u, i₀]; rfl
    rw [hsplit, hyn] at hconst_le
    have h1 : C * (y n * ∏ j ∈ Finset.univ.erase i₀, u j) ≤ C * (y n * M ^ (k - 1)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left herase_le (hy_pos n).le) hC_pos.le
    calc
      P.coeff 0 ≤ C * (y n * ∏ j ∈ Finset.univ.erase i₀, u j) := hconst_le
      _ ≤ C * (y n * M ^ (k - 1)) := h1
      _ = y n * (C * M ^ (k - 1)) := by ring
  exact (div_le_iff₀ (by positivity : 0 < C * M ^ (k - 1))).mpr hmul_le

end InvariantBoundedness

/-! ### 5. Nontrivial positive and sharpness witnesses -/

section Witnesses

open PaperLib.Dynamics

private noncomputable def invSqStep (w : Fin 2 → ℝ) : ℝ :=
  1 / (w 1 ^ 2 * w 0)

private lemma invSqStep_orbit_formula (m : ℕ) :
    delayOrbit invSqStep ![2, 1] (2 * m) = 2 * ((1 / 4 : ℝ) ^ m) ∧
      delayOrbit invSqStep ![2, 1] (2 * m + 1) = (4 : ℝ) ^ m := by
  have hcancel : ∀ k : ℕ, (4 : ℝ) ^ k * (1 / 4 : ℝ) ^ k = 1 := fun k ↦ by
    rw [← mul_pow]
    norm_num
  induction m with
  | zero =>
    constructor
    · simp
    · simp
  | succ m ih =>
    have heven : delayOrbit invSqStep ![2, 1] (2 * (m + 1)) = 2 * ((1 / 4 : ℝ) ^ (m + 1)) := by
      have hstep := delayOrbit_add invSqStep ![2, 1] (2 * m)
      rw [show 2 * m + 2 = 2 * (m + 1) by omega] at hstep
      rw [hstep, invSqStep]
      have h0 : delayOrbit invSqStep ![2, 1] (2 * m + (0 : Fin 2).val) = 2 * (1 / 4 : ℝ) ^ m := ih.1
      have h1 : delayOrbit invSqStep ![2, 1] (2 * m + (1 : Fin 2).val) = (4 : ℝ) ^ m := ih.2
      rw [h0, h1]
      have hmul : ((4 : ℝ) ^ m) ^ 2 * (2 * (1 / 4 : ℝ) ^ m) = 2 * (4 : ℝ) ^ m := by
        calc
          ((4 : ℝ) ^ m) ^ 2 * (2 * (1 / 4 : ℝ) ^ m)
              = 2 * (4 : ℝ) ^ m * ((4 : ℝ) ^ m * (1 / 4 : ℝ) ^ m) := by ring
          _ = 2 * (4 : ℝ) ^ m * 1 := by rw [hcancel m]
          _ = 2 * (4 : ℝ) ^ m := mul_one _
      rw [hmul, pow_succ']
      have hinv4 : ((4 : ℝ) ^ m)⁻¹ = (1 / 4 : ℝ) ^ m := by rw [one_div, inv_pow]
      rw [one_div, mul_inv, ← hinv4]
      ring_nf
    refine ⟨heven, ?_⟩
    have hstep := delayOrbit_add invSqStep ![2, 1] (2 * m + 1)
    rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega] at hstep
    rw [hstep, invSqStep]
    have h0 : delayOrbit invSqStep ![2, 1] (2 * m + 1 + (0 : Fin 2).val) = (4 : ℝ) ^ m := ih.2
    have h1 : delayOrbit invSqStep ![2, 1] (2 * m + 1 + (1 : Fin 2).val) =
        2 * (1 / 4 : ℝ) ^ (m + 1) := by
      rw [show 2 * m + 1 + (1 : Fin 2).val = 2 * (m + 1) by omega]
      exact heven
    have hpow : (1 / 4 : ℝ) ^ (m + 1) = 1 / 4 * (1 / 4 : ℝ) ^ m := pow_succ' _ m
    rw [h0, h1, hpow]
    have hmul : (2 * (1 / 4 * (1 / 4 : ℝ) ^ m)) ^ 2 * (4 : ℝ) ^ m =
        (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ m := by
      calc
        (2 * (1 / 4 * (1 / 4 : ℝ) ^ m)) ^ 2 * (4 : ℝ) ^ m
            = (1 / 4 : ℝ) * ((4 : ℝ) ^ m * (1 / 4 : ℝ) ^ m) * (1 / 4 : ℝ) ^ m := by ring
        _ = (1 / 4 : ℝ) * 1 * (1 / 4 : ℝ) ^ m := by rw [hcancel m]
        _ = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ m := by ring
    have hinv4 : ((1 / 4 : ℝ) ^ m)⁻¹ = (4 : ℝ) ^ m := by rw [one_div, inv_pow, inv_inv]
    rw [hmul, one_div, mul_inv, hinv4, show (1 / 4 : ℝ)⁻¹ = (4 : ℝ) by norm_num, pow_succ',
      mul_comm]

/-- **Sharpness of dominating-monomial exponents in `bounded_of_mvPolynomial_div_prod_invariant`**:
the polynomial $P(X_0, X_1) = 1 + X_0^2 X_1^2$ has nonnegative coefficients and $P(0) = 1 > 0$,
and forms an invariant $P(y_n, y_{n+1}) / (y_n y_{n+1}) = 5/2$ along the strictly positive orbit
of $x_{n+1} = 1 / (x_n^2 x_{n-1})$ from $(2, 1)$, yet the orbit is unbounded (`4 ^ m` at odd
indices) because `X_0^2 X_1^2` has exponent `2` (rather than `1`) in the complementary variable. -/
theorem unbounded_invSq_witness :
    ∃ (P : MvPolynomial (Fin 2) ℝ) (y : ℕ → ℝ) (C : ℝ),
      (∀ n, 0 < y n) ∧
      (∀ n, P.eval (fun i : Fin 2 ↦ y (n + i.val)) / (y n * y (n + 1)) = C) ∧
      (∀ d : Fin 2 →₀ ℕ, 0 ≤ P.coeff d) ∧
      0 < P.coeff 0 ∧
      ∀ B : ℝ, ∃ n : ℕ, B < y n := by
  let X01 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2
  let P : MvPolynomial (Fin 2) ℝ := 1 + X01
  let y : ℕ → ℝ := delayOrbit invSqStep ![2, 1]
  have hy_pos : ∀ n : ℕ, 0 < y n := by
    intro n
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · dsimp only [y]; rw [(invSqStep_orbit_formula m).1]; positivity
    · dsimp only [y]; rw [(invSqStep_orbit_formula m).2]; positivity
  have hinv_step : ∀ n : ℕ,
      (1 + y (n + 1) ^ 2 * y (n + 2) ^ 2) / (y (n + 1) * y (n + 2)) =
        (1 + y n ^ 2 * y (n + 1) ^ 2) / (y n * y (n + 1)) := by
    intro n
    have hrec : y (n + 2) = 1 / (y (n + 1) ^ 2 * y n) := by
      have hd := delayOrbit_add invSqStep ![2, 1] n
      simpa only [y, invSqStep, Fin.val_zero, Fin.val_one, Nat.add_zero] using hd
    have h0ne : y n ≠ 0 := (hy_pos n).ne'
    have h1ne : y (n + 1) ≠ 0 := (hy_pos (n + 1)).ne'
    rw [hrec]
    field_simp
    ring
  have hinv : ∀ n : ℕ,
      P.eval (fun i : Fin 2 ↦ y (n + i.val)) / (y n * y (n + 1)) = (5 / 2 : ℝ) := by
    intro n
    have heval : ∀ m : ℕ, P.eval (fun i : Fin 2 ↦ y (m + i.val)) =
        1 + y m ^ 2 * y (m + 1) ^ 2 := fun m ↦ by
      simp [P, X01]
    rw [heval n]
    induction n with
    | zero =>
      have hy0 : y 0 = 2 := by
        simpa only [y, Nat.mul_zero, pow_zero, mul_one] using (invSqStep_orbit_formula 0).1
      have hy1 : y 1 = 1 := by
        simpa only [y, Nat.mul_zero, Nat.zero_add, pow_zero] using (invSqStep_orbit_formula 0).2
      rw [Nat.zero_add, hy0, hy1]
      norm_num
    | succ n ih =>
      exact (hinv_step n).trans ih
  have hmono : X01 = MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 2) (1 : ℝ) := by
    simp [X01, MvPolynomial.monomial_mul_monomial, MvPolynomial.X_pow_eq_monomial]
  have hcoeff_add : ∀ (p q : MvPolynomial (Fin 2) ℝ) d, (p + q).coeff d = p.coeff d + q.coeff d :=
    fun p q d ↦ by simp
  refine ⟨P, y, 5 / 2, hy_pos, hinv, fun d ↦ ?_, ?_, fun B ↦ ?_⟩
  · dsimp only [P]
    rw [hcoeff_add, MvPolynomial.coeff_one, hmono, MvPolynomial.coeff_monomial]
    split_ifs <;> positivity
  · have h01 : X01.coeff 0 = 0 := by
      rw [hmono, MvPolynomial.coeff_monomial]
      split_ifs with h0
      · exfalso
        have hc := Finsupp.ext_iff.mp h0 0
        simp at hc
      · rfl
    dsimp only [P]
    rw [hcoeff_add, AddMonoidAlgebra.coeff_one_zero, h01]
    norm_num
  · obtain ⟨m, hm⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).eventually_gt_atTop B).exists
    exact ⟨2 * m + 1, by simpa only [y, (invSqStep_orbit_formula m).2] using hm⟩

/-- Positive planar witness bridging `Matrix.isSchurStable_finTwo_iff_jury` and
`isDiscreteLocallyAsymptoticallyStable_of_isPlanarAttractingFixedPt`: the nonlinear map
`W(x, y) = (y / 4 + x ^ 2 / 4, x / 4 + y ^ 2 / 4)` has `(0, 0)` as a locally asymptotically
stable fixed point whose Jacobian is Schur stable by the $2 \times 2$ Jury inequalities. -/
theorem isDiscreteLocallyAsymptoticallyStable_planarContr :
    let W : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.2 / 4 + z.1 ^ 2 / 4, z.1 / 4 + z.2 ^ 2 / 4)
    (planarJacobianMatrix W (0, 0)).IsSchurStable ∧
      IsDiscreteLocallyAsymptoticallyStable W (0, 0) := by
  intro W
  have hfix : Function.IsFixedPt W (0, 0) := by simp [W, Function.IsFixedPt]
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((1 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hderiv : HasFDerivAt W L (0, 0) := by
    have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 / 4 + z.1 ^ 2 / 4)
        ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
      have ha : HasFDerivAt (fun z : ℝ × ℝ ↦ (1 / 4 : ℝ) * z.2)
          ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
        ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      have hb : HasFDerivAt (fun z : ℝ × ℝ ↦ (1 / 4 : ℝ) * z.1 ^ 2)
          (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
        have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))
        have hx2 := hx.pow 2
        have hmul := hx2.const_mul (1 / 4 : ℝ)
        simpa using hmul
      convert ha.add hb using 1
      · funext z
        simp only [Pi.add_apply]
        ring
      · simp
    have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 / 4 + z.2 ^ 2 / 4)
        ((1 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
      have ha : HasFDerivAt (fun z : ℝ × ℝ ↦ (1 / 4 : ℝ) * z.1)
          ((1 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
        ((1 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have hb : HasFDerivAt (fun z : ℝ × ℝ ↦ (1 / 4 : ℝ) * z.2 ^ 2)
          (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
        have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))
        have hy2 := hy.pow 2
        have hmul := hy2.const_mul (1 / 4 : ℝ)
        simpa using hmul
      convert ha.add hb using 1
      · funext z
        simp only [Pi.add_apply]
        ring
      · simp
    exact h1.prodMk h2
  have htr : Matrix.trace (planarJacobianMatrix W (0, 0)) = 0 := by
    rw [trace_planarJacobianMatrix_of_hasFDerivAt hderiv]
    simp [L]
  have hdet : Matrix.det (planarJacobianMatrix W (0, 0)) = -(1 / 16 : ℝ) := by
    rw [det_planarJacobianMatrix_of_hasFDerivAt hderiv]
    simp [L]
    norm_num
  have hJ : (planarJacobianMatrix W (0, 0)).IsSchurStable := by
    rw [Matrix.isSchurStable_finTwo_iff_jury, htr, hdet]
    norm_num
  have hattr : IsPlanarAttractingFixedPt W (0, 0) :=
    (isSchurStable_planarJacobianMatrix_iff hfix hderiv.differentiableAt).mp hJ
  exact ⟨hJ, isDiscreteLocallyAsymptoticallyStable_of_isPlanarAttractingFixedPt hattr⟩

end Witnesses

end Dynamics
