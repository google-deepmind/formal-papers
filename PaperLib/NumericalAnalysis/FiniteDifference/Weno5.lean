module

public import PaperLib.NumericalAnalysis.FiniteDifference.Weno5.Smoothness
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fifth-Order WENO Taylor Consistency, Sufficient Accuracy Conditions, and Periodic Operators

Unified fifth-order finite-difference WENO (WENO5) accuracy and periodic conservative divergence
theory (re-exporting `PaperLib.NumericalAnalysis.FiniteDifference.Weno5.Smoothness`):

1. **Conservative fifth-order linear derivative operators and explicit Taylor bounds**:
   left- and right-biased conservative linear derivative operators `weno5LinearDerivPos` and
   `weno5LinearDerivNeg`, step-reversal reflection duality `weno5LinearDerivNeg_eq_pos_neg`,
   exact degree-`≤ 5` polynomial derivative consistency (`weno5LinearFlux_diff_poly` and
   `weno5LinearDerivNeg_poly`), exact sixth-degree monomial leading truncation errors
   `∓12 * dx ^ 5`, and explicit global Lagrange-remainder bounds `(1 / 16) * M * |dx| ^ 5` on
   `C^6` functions.
2. **Shu–Osher implicit flux, local Taylor asymptotics, and sufficient fifth-order conditions**:
   sliding cell averages `weno5CellAvg`, Shu–Osher Lemma 2.1 (`hasDerivAt_weno5CellAvg`), local
   `ContDiffAt` shift and cell-average Taylor expansions (`taylor_shift_isBigO`,
   `taylor_cellAvg_isBigO`), candidate and optimal linear flux cell-average Taylor expansions,
   fifth-order linear flux-difference accuracy on point values, and both branches of the
   Henrick–Aslam–Powers / Borges–Carmona–Costa–Don sufficient condition
   (`weno5_sufficient_cond_cube` and `weno5_sufficient_cond_sq_diff`).
3. **Lax–Friedrichs flux splitting and 1D / 2D periodic conservative WENO5 divergence operators**:
   Lax–Friedrichs split fluxes `weno5SplitPos` and `weno5SplitNeg` (consistency and wave-speed
   sign monotonicity), periodic interface numerical flux `weno5NodalFlux`, 1D nodal divergence
   `weno5NodalDiv1D`, 1D Lax–Friedrichs divergence `weno5LFPeriodicDiv1D`, and 2D nodal divergence
   `weno5NodalDiv2D` on `ZMod N₁ × ZMod N₂`, with exact discrete conservation, constant
   annihilation, `ContDiff ℝ ⊤` / `ContDiff ℝ n` smoothness, and compact-ball `LipschitzOnWith`
   continuity on finite-dimensional real normed spaces.

## Main declarations

* `NumericalAnalysis.weno5LinearDerivPos`, `weno5LinearDerivNeg`,
  `weno5LinearDerivNeg_eq_pos_neg`, `weno5LinearDerivNeg_poly`,
  `weno5LinearDerivPos_pow6_sub_deriv`, `weno5LinearDerivNeg_pow6_sub_deriv`,
  `abs_weno5LinearDerivPos_sub_deriv_le`, `abs_weno5LinearDerivNeg_sub_deriv_le`.
* `NumericalAnalysis.weno5CellAvg`, `hasDerivAt_weno5CellAvg`, `taylor_shift_isBigO`,
  `taylor_cellAvg_isBigO`, `weno5FluxCand_cellAvg_taylor_isBigO`,
  `weno5LinearFlux_cellAvg_taylor_isBigO`, `weno5LinearFlux_cellAvg_taylor_shifted_isBigO`,
  `weno5LinearFlux_diff_taylor_isBigO`, `weno5_sufficient_cond_cube`,
  `weno5_sufficient_cond_sq_diff`.
* `NumericalAnalysis.weno5SplitPos`, `weno5SplitNeg`, `weno5SplitPos_add_weno5SplitNeg`,
  `deriv_weno5SplitPos_nonneg`, `deriv_weno5SplitNeg_nonpos`, `weno5NodalFlux`,
  `weno5NodalDiv1D`, `weno5LFPeriodicDiv1D`, `weno5NodalDiv2D`, `sum_weno5NodalDiv1D_eq_zero`,
  `sum_weno5LFPeriodicDiv1D_eq_zero`, `sum_weno5NodalDiv2D_eq_zero`, `weno5NodalDiv1D_const`,
  `weno5LFPeriodicDiv1D_const`, `weno5NodalDiv2D_const`, `contDiff_weno5NodalFlux`,
  `contDiff_weno5NodalDiv1D`, `contDiff_weno5LFPeriodicDiv1D`, `contDiff_weno5NodalDiv2D`,
  `exists_lipschitzOnWith_weno5NodalDiv2D`, `exists_lipschitzOnWith_weno5NodalDiv2D_grid`,
  `exists_lipschitzOnWith_weno5LFPeriodicDiv1D`.

## References

* Samala Rathan, G. Naga Raju, Ashlesha A. Bhise, *Simple smoothness indicator WENO-Z scheme for
  hyperbolic conservation laws*, arXiv:1909.13023 (2019) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology Polynomial

namespace NumericalAnalysis

private lemma contDiff_pi_eval {ι : Type*} [Fintype ι] {n : WithTop ℕ∞} (i : ι) :
    ContDiff ℝ n (fun v : ι → ℝ ↦ v i) := contDiff_apply ℝ (fun _ : ι ↦ ℝ) i

/-! ### 1. Conservative Fifth-Order Linear Derivative Operators and Explicit Taylor Bounds -/

section LinearDerivConsistency

/-- Left-biased fifth-order linear conservative flux-difference derivative operator at step `dx`. -/
@[expose]
noncomputable def weno5LinearDerivPos (dx : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (weno5LinearFlux (weno5Stencil g x dx) - weno5LinearFlux (weno5Stencil g (x - dx) dx)) / dx

/-- Right-biased fifth-order linear conservative flux-difference derivative operator at step `dx`.
-/
@[expose]
noncomputable def weno5LinearDerivNeg (dx : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (weno5LinearFluxNeg (weno5Stencil g (x + dx) dx) -
    weno5LinearFluxNeg (weno5Stencil g x dx)) / dx

/-- Defining formula for `weno5LinearDerivPos`. -/
theorem weno5LinearDerivPos_def (dx : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    weno5LinearDerivPos dx g x =
      (weno5LinearFlux (weno5Stencil g x dx) -
        weno5LinearFlux (weno5Stencil g (x - dx) dx)) / dx := rfl

/-- Defining formula for `weno5LinearDerivNeg`. -/
theorem weno5LinearDerivNeg_def (dx : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    weno5LinearDerivNeg dx g x =
      (weno5LinearFluxNeg (weno5Stencil g (x + dx) dx) -
        weno5LinearFluxNeg (weno5Stencil g x dx)) / dx := rfl

/-- Step-reversal duality `weno5LinearDerivNeg dx g x = weno5LinearDerivPos (-dx) g x`. -/
theorem weno5LinearDerivNeg_eq_pos_neg (dx : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    weno5LinearDerivNeg dx g x = weno5LinearDerivPos (-dx) g x := by
  have hrev1 : (fun j : Fin 5 ↦ weno5Stencil g (x + dx) dx j.rev) =
      weno5Stencil g (x - (-dx)) (-dx) := by
    ext j; fin_cases j <;> simp [Fin.rev, sub_eq_add_neg, add_assoc]
  have hrev2 : (fun j : Fin 5 ↦ weno5Stencil g x dx j.rev) = weno5Stencil g x (-dx) := by
    ext j; fin_cases j <;> simp [Fin.rev, sub_eq_add_neg]
  rw [weno5LinearDerivNeg_def, weno5LinearDerivPos_def, weno5LinearFluxNeg_def,
    weno5LinearFluxNeg_def, hrev1, hrev2, div_neg, ← neg_div, neg_sub]

/-- Exact degree-`≤ 5` polynomial derivative consistency of the right-biased linear operator
`weno5LinearDerivNeg` (`dx ≠ 0`). -/
theorem weno5LinearDerivNeg_poly {p : Polynomial ℝ} (hp : p.natDegree ≤ 5) (x : ℝ)
    {dx : ℝ} (hdx : dx ≠ 0) :
    weno5LinearDerivNeg dx (fun y ↦ p.eval y) x = (Polynomial.derivative p).eval x := by
  rw [weno5LinearDerivNeg_eq_pos_neg, weno5LinearDerivPos_def]
  exact weno5LinearFlux_diff_poly hp x (neg_ne_zero.mpr hdx)

/-- Exact sixth-degree monomial leading truncation error `-12 * dx ^ 5` of `weno5LinearDerivPos`. -/
theorem weno5LinearDerivPos_pow6_sub_deriv {dx : ℝ} (hdx : dx ≠ 0) (x : ℝ) :
    weno5LinearDerivPos dx (fun y : ℝ ↦ y ^ 6) x - deriv (fun y : ℝ ↦ y ^ 6) x =
      -12 * dx ^ 5 := by
  have hd : deriv (fun y : ℝ ↦ y ^ 6) x = 6 * x ^ 5 := by
    rw [(hasDerivAt_pow 6 x).deriv]; push_cast; rfl
  rw [hd, weno5LinearDerivPos_def, weno5LinearFlux_def, weno5LinearFlux_def]
  simp only [weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two, weno5Stencil_three,
    weno5Stencil_four]
  field_simp [hdx]; ring

/-- Exact sixth-degree monomial leading truncation error `12 * dx ^ 5` of `weno5LinearDerivNeg`. -/
theorem weno5LinearDerivNeg_pow6_sub_deriv {dx : ℝ} (hdx : dx ≠ 0) (x : ℝ) :
    weno5LinearDerivNeg dx (fun y : ℝ ↦ y ^ 6) x - deriv (fun y : ℝ ↦ y ^ 6) x =
      12 * dx ^ 5 := by
  rw [weno5LinearDerivNeg_eq_pos_neg, weno5LinearDerivPos_pow6_sub_deriv (neg_ne_zero.mpr hdx)]
  ring

private lemma abs_taylor5_remainder_le {g : ℝ → ℝ} {x y M : ℝ} (hg : ContDiff ℝ 6 g)
    (hM : ∀ ξ ∈ Set.uIcc x y, |iteratedDeriv 6 g ξ| ≤ M) :
    |g y - ∑ k ∈ Finset.range 6, ((k.factorial : ℝ)⁻¹ * (y - x) ^ k) * iteratedDeriv k g x| ≤
      M * |y - x| ^ 6 / 720 := by
  by_cases hxy : x = y
  · subst hxy; simp [Finset.sum_range_succ]
  · obtain ⟨ξ, hξ, hrem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (n := 5) hxy hg.contDiffOn
    have htay : taylorWithinEval g 5 (Set.uIcc x y) x y =
        ∑ k ∈ Finset.range 6, ((k.factorial : ℝ)⁻¹ * (y - x) ^ k) * iteratedDeriv k g x := by
      rw [taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk6 : (k : WithTop ℕ∞) ≤ (6 : ℕ) := by
        rw [Finset.mem_range] at hk; exact_mod_cast Nat.le_of_lt hk
      rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxy)
        (hg.of_le hk6).contDiffAt Set.left_mem_uIcc]
    have hfac : ((5 + 1 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [← htay, hrem, hfac, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 720)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM ξ (Set.uIoo_subset_uIcc_self hξ))
        (pow_nonneg (abs_nonneg _) 6)) (by norm_num)

private lemma uIcc_add_mul_subset {x dx m : ℝ} (hm : |m| ≤ 3) :
    Set.uIcc x (x + m * dx) ⊆ Set.Icc (x - 3 * |dx|) (x + 3 * |dx|) := fun _ hξ ↦ by
  have hmdx : |m * dx| ≤ 3 * |dx| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hm (abs_nonneg dx)
  exact ⟨(le_min (by linarith [abs_nonneg dx]) (by linarith [(abs_le.mp hmdx).1])).trans hξ.1,
    hξ.2.trans (max_le (by linarith [abs_nonneg dx]) (by linarith [(abs_le.mp hmdx).2]))⟩

/-- Explicit fifth-order Taylor truncation error bound for `weno5LinearDerivPos`: if `g` is
`ContDiff ℝ 6`, `dx ≠ 0`, and `|iteratedDeriv 6 g y| ≤ M` on `[x - 3 |dx|, x + 3 |dx|]`, then
`|weno5LinearDerivPos dx g x - deriv g x| ≤ (1 / 16) * M * |dx| ^ 5`. -/
theorem abs_weno5LinearDerivPos_sub_deriv_le {g : ℝ → ℝ} {dx x M : ℝ} (hdx : dx ≠ 0)
    (hg : ContDiff ℝ 6 g)
    (hM : ∀ y ∈ Set.Icc (x - 3 * |dx|) (x + 3 * |dx|), |iteratedDeriv 6 g y| ≤ M) :
    |weno5LinearDerivPos dx g x - deriv g x| ≤ (1 / 16) * M * |dx| ^ 5 := by
  let T : ℝ → ℝ := fun y ↦
    ∑ k ∈ Finset.range 6, ((k.factorial : ℝ)⁻¹ * (y - x) ^ k) * iteratedDeriv k g x
  let R : ℝ → ℝ := fun y ↦ g y - T y
  have hT_deriv : weno5LinearDerivPos dx T x = deriv g x := by
    simp only [T, weno5LinearDerivPos_def, weno5LinearFlux_def, weno5Stencil_zero,
      weno5Stencil_one, weno5Stencil_two, weno5Stencil_three, weno5Stencil_four,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial,
      iteratedDeriv_zero, iteratedDeriv_one]
    field_simp [hdx]; ring
  have hgx : g x = T x := by simp [T, Finset.sum_range_succ]
  have hdiff : weno5LinearDerivPos dx g x - deriv g x =
      (-(1 / 30) * R (x - 3 * dx) + (1 / 4) * R (x - 2 * dx) - R (x - dx) +
        (1 / 2) * R (x + dx) - (1 / 20) * R (x + 2 * dx)) / dx := by
    rw [← hT_deriv]
    simp only [R, weno5LinearDerivPos_def, weno5LinearFlux_def, weno5Stencil_zero,
      weno5Stencil_one, weno5Stencil_two, weno5Stencil_three, weno5Stencil_four,
      show x - dx - 2 * dx = x - 3 * dx by ring, show x - dx - dx = x - 2 * dx by ring,
      show x - dx + dx = x by ring, show x - dx + 2 * dx = x + dx by ring, hgx]
    ring
  have hR_le : ∀ m : ℝ, |m| ≤ 3 → |R (x + m * dx)| ≤ |m| ^ 6 / 720 * (M * |dx| ^ 6) :=
    fun m hm ↦ by
      have h1 : |g (x + m * dx) - T (x + m * dx)| ≤ M * |x + m * dx - x| ^ 6 / 720 :=
        abs_taylor5_remainder_le hg fun ξ hξ ↦ hM ξ (uIcc_add_mul_subset hm hξ)
      rw [add_sub_cancel_left, abs_mul, mul_pow] at h1; exact h1.trans_eq (by ring)
  have hb3 : |R (x - 3 * dx)| ≤ 729 / 720 * (M * |dx| ^ 6) := by
    simpa only [show x + (-3 : ℝ) * dx = x - 3 * dx by ring,
      show |(-3 : ℝ)| ^ 6 / 720 = 729 / 720 by norm_num] using hR_le (-3) (by norm_num)
  have hb2 : |R (x - 2 * dx)| ≤ 64 / 720 * (M * |dx| ^ 6) := by
    simpa only [show x + (-2 : ℝ) * dx = x - 2 * dx by ring,
      show |(-2 : ℝ)| ^ 6 / 720 = 64 / 720 by norm_num] using hR_le (-2) (by norm_num)
  have hb1 : |R (x - dx)| ≤ 1 / 720 * (M * |dx| ^ 6) := by
    simpa only [show x + (-1 : ℝ) * dx = x - dx by ring,
      show |(-1 : ℝ)| ^ 6 / 720 = 1 / 720 by norm_num] using hR_le (-1) (by norm_num)
  have hf1 : |R (x + dx)| ≤ 1 / 720 * (M * |dx| ^ 6) := by
    simpa only [one_mul, show |(1 : ℝ)| ^ 6 / 720 = 1 / 720 by norm_num] using
      hR_le 1 (by norm_num)
  have hf2 : |R (x + 2 * dx)| ≤ 64 / 720 * (M * |dx| ^ 6) := by
    simpa only [show |(2 : ℝ)| ^ 6 / 720 = 64 / 720 by norm_num] using hR_le 2 (by norm_num)
  rw [hdiff, abs_div, div_le_iff₀ (abs_pos.mpr hdx)]
  have hnum : |-(1 / 30) * R (x - 3 * dx) + (1 / 4) * R (x - 2 * dx) -
      R (x - dx) + (1 / 2) * R (x + dx) - (1 / 20) * R (x + 2 * dx)| ≤
      (1 / 30) * |R (x - 3 * dx)| + (1 / 4) * |R (x - 2 * dx)| +
        |R (x - dx)| + (1 / 2) * |R (x + dx)| + (1 / 20) * |R (x + 2 * dx)| := by
    have t1 := abs_sub (-(1 / 30) * R (x - 3 * dx) + (1 / 4) * R (x - 2 * dx) -
      R (x - dx) + (1 / 2) * R (x + dx)) ((1 / 20) * R (x + 2 * dx))
    have t2 := abs_add_le (-(1 / 30) * R (x - 3 * dx) + (1 / 4) * R (x - 2 * dx) -
      R (x - dx)) ((1 / 2) * R (x + dx))
    have t3 := abs_sub (-(1 / 30) * R (x - 3 * dx) + (1 / 4) * R (x - 2 * dx)) (R (x - dx))
    have t4 := abs_add_le (-(1 / 30) * R (x - 3 * dx)) ((1 / 4) * R (x - 2 * dx))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20)] at t1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at t2
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 30),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at t4
    linarith
  calc |-(1 / 30) * R (x - 3 * dx) + (1 / 4) * R (x - 2 * dx) - R (x - dx) +
          (1 / 2) * R (x + dx) - (1 / 20) * R (x + 2 * dx)|
      ≤ (1 / 16) * (M * |dx| ^ 6) := by linarith
    _ = (1 / 16) * M * |dx| ^ 5 * |dx| := by ring

/-- Explicit fifth-order Taylor truncation error bound for `weno5LinearDerivNeg` (`dx ≠ 0`). -/
theorem abs_weno5LinearDerivNeg_sub_deriv_le {g : ℝ → ℝ} {dx x M : ℝ} (hdx : dx ≠ 0)
    (hg : ContDiff ℝ 6 g)
    (hM : ∀ y ∈ Set.Icc (x - 3 * |dx|) (x + 3 * |dx|), |iteratedDeriv 6 g y| ≤ M) :
    |weno5LinearDerivNeg dx g x - deriv g x| ≤ (1 / 16) * M * |dx| ^ 5 := by
  rw [weno5LinearDerivNeg_eq_pos_neg]
  simpa only [abs_neg] using abs_weno5LinearDerivPos_sub_deriv_le (neg_ne_zero.mpr hdx) hg
    (by simpa only [abs_neg] using hM)

end LinearDerivConsistency

/-! ### 2. Shu–Osher Implicit Flux, Taylor Asymptotics, and Sufficient Fifth-Order Conditions -/

section TaylorAsymptotics

/-- Sliding cell average `(1 / h) * ∫ ξ in (x - h / 2)..(x + h / 2), g ξ` of a function
`g : ℝ → ℝ`. -/
@[expose]
noncomputable def weno5CellAvg (g : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (1 / h) * ∫ ξ in (x - h / 2)..(x + h / 2), g ξ

/-- Defining integral formula for `weno5CellAvg`. -/
theorem weno5CellAvg_def (g : ℝ → ℝ) (x h : ℝ) :
    weno5CellAvg g x h = (1 / h) * ∫ ξ in (x - h / 2)..(x + h / 2), g ξ := rfl

/-- **Shu–Osher Lemma 2.1**: if `g : ℝ → ℝ` is continuous and `h ≠ 0`, then the sliding cell
average `x ↦ weno5CellAvg g x h` has exact derivative `(g (x + h / 2) - g (x - h / 2)) / h` at
every `x : ℝ`. -/
theorem hasDerivAt_weno5CellAvg {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    HasDerivAt (fun y ↦ weno5CellAvg g y h) ((g (x + h / 2) - g (x - h / 2)) / h) x := by
  have hint_eq : ∀ y : ℝ, ∫ ξ in (y - h / 2)..(y + h / 2), g ξ =
      (∫ ξ in (0 : ℝ)..(y + h / 2), g ξ) - (∫ ξ in (0 : ℝ)..(y - h / 2), g ξ) := fun y ↦ by
    have h1 := hg.intervalIntegrable (μ := MeasureTheory.volume) 0 (y - h / 2)
    have h2 := hg.intervalIntegrable (μ := MeasureTheory.volume) (y - h / 2) (y + h / 2)
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hfn : (fun y ↦ weno5CellAvg g y h) =
      fun y ↦ (1 / h) * ((∫ ξ in (0 : ℝ)..(y + h / 2), g ξ) -
        (∫ ξ in (0 : ℝ)..(y - h / 2), g ξ)) := by
    ext y; rw [weno5CellAvg_def, hint_eq]
  rw [hfn]
  have hd_shift : ∀ s : ℝ, HasDerivAt (fun y ↦ ∫ ξ in (0 : ℝ)..(y + s), g ξ) (g (x + s)) x :=
    fun s ↦ by
      have h1 := intervalIntegral.integral_hasDerivAt_right
        (hg.intervalIntegrable (μ := MeasureTheory.volume) 0 (x + s))
        (hg.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 (x + s))) hg.continuousAt
      have hc := h1.comp x ((hasDerivAt_id x).add_const s)
      simpa [Function.comp_def, mul_one] using hc
  have hd_neg : HasDerivAt (fun y ↦ ∫ ξ in (0 : ℝ)..(y - h / 2), g ξ) (g (x - h / 2)) x := by
    simpa [sub_eq_add_neg] using hd_shift (-(h / 2))
  convert ((hd_shift (h / 2)).sub hd_neg).const_mul (1 / h) using 1
  field_simp [hh]

private theorem exists_taylor_bound_of_contDiffAt {f : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) :
    ∃ r > 0, ∃ C ≥ 0, ∀ y : ℝ, |y - x| < r →
      |f y - ∑ k ∈ Finset.range n, (iteratedDeriv k f x / (k.factorial : ℝ)) * (y - x) ^ k| ≤
        C * |y - x| ^ n := by
  cases n with
  | zero =>
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hf.continuousAt 1 zero_lt_one
    refine ⟨r, hr, |f x| + 1, by positivity, fun y hy ↦ ?_⟩
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
    have hdist : |f y - f x| < 1 := by
      simpa [Real.dist_eq] using hball (by simpa [Real.dist_eq] using hy)
    linarith [abs_sub_abs_le_abs_sub (f y) (f x)]
  | succ m =>
    obtain ⟨s, hs_mem, hs_cd⟩ := (hf.contDiffOn (m := m + 1) (by norm_cast)) (by simp)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hs_mem
    have hlo : (fun y ↦ f y - taylorWithinEval f (m + 1) (Metric.ball x r) x y) =o[𝓝 x]
        fun y ↦ (y - x) ^ (m + 1) := by
      have h1 := taylor_isLittleO (convex_ball x r) (Metric.mem_ball_self hr_pos)
        (hs_cd.mono hr_sub)
      rwa [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds x hr_pos)] at h1
    obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.eventually_nhds_iff.mp (hlo.bound zero_lt_one)
    have hderiv_eq : ∀ k : ℕ, iteratedDerivWithin k f (Metric.ball x r) x =
        iteratedDeriv k f x := fun k ↦
      iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hr_pos)
    refine ⟨min r r', lt_min hr_pos hr'_pos,
      1 + |iteratedDeriv (m + 1) f x| / ((m + 1).factorial : ℝ), by positivity, fun y hy ↦ ?_⟩
    have h1 := hr'_sub (by rw [Real.dist_eq]; exact lt_of_lt_of_le hy (min_le_right r r'))
    simp only [Real.norm_eq_abs, one_mul, abs_pow] at h1
    have htay : taylorWithinEval f (m + 1) (Metric.ball x r) x y =
        (∑ k ∈ Finset.range (m + 1), (iteratedDeriv k f x / (k.factorial : ℝ)) * (y - x) ^ k) +
          (iteratedDeriv (m + 1) f x / ((m + 1).factorial : ℝ)) * (y - x) ^ (m + 1) := by
      rw [taylor_within_apply, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ by rw [hderiv_eq k, smul_eq_mul]; ring
      · rw [hderiv_eq (m + 1), smul_eq_mul]; ring
    have hsplit : f y - ∑ k ∈ Finset.range (m + 1),
          (iteratedDeriv k f x / (k.factorial : ℝ)) * (y - x) ^ k =
        (f y - taylorWithinEval f (m + 1) (Metric.ball x r) x y) +
          (iteratedDeriv (m + 1) f x / ((m + 1).factorial : ℝ)) * (y - x) ^ (m + 1) := by
      rw [htay]; ring
    rw [hsplit]
    calc |(f y - taylorWithinEval f (m + 1) (Metric.ball x r) x y) +
            (iteratedDeriv (m + 1) f x / ((m + 1).factorial : ℝ)) * (y - x) ^ (m + 1)|
        ≤ |f y - taylorWithinEval f (m + 1) (Metric.ball x r) x y| +
            |(iteratedDeriv (m + 1) f x / ((m + 1).factorial : ℝ)) * (y - x) ^ (m + 1)| :=
          abs_add_le _ _
      _ ≤ |y - x| ^ (m + 1) +
            (|iteratedDeriv (m + 1) f x| / ((m + 1).factorial : ℝ)) * |y - x| ^ (m + 1) := by
          gcongr; rw [abs_mul, abs_div, abs_pow, Nat.abs_cast]
      _ = (1 + |iteratedDeriv (m + 1) f x| / ((m + 1).factorial : ℝ)) * |y - x| ^ (m + 1) := by
          ring

/-- Local `ContDiffAt ℝ n` Taylor expansion at a shifted point `x + c * h`:
`f (x + c * h) - ∑ k ∈ range n, (iteratedDeriv k f x / k!) * (c * h)^k = O(h^n)` as `h → 0`. -/
theorem taylor_shift_isBigO {f : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) (c : ℝ) :
    (fun h : ℝ ↦ f (x + c * h) -
        ∑ k ∈ Finset.range n, (iteratedDeriv k f x / (k.factorial : ℝ)) * (c * h) ^ k)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ n) := by
  obtain ⟨r, hr, C, _, hbd⟩ := exists_taylor_bound_of_contDiffAt hf
  rw [Asymptotics.isBigO_iff]; refine ⟨C * |c| ^ n, ?_⟩
  have hcont : Continuous (fun h : ℝ ↦ c * h) := continuous_const.mul continuous_id
  have hmem : Metric.ball (0 : ℝ) r ∈ 𝓝 (c * (0 : ℝ)) := by
    rw [mul_zero]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
  have hev : ∀ᶠ h in 𝓝 (0 : ℝ), |c * h| < r := by
    filter_upwards [(hcont.tendsto 0) hmem] with h hh
    simpa [Metric.mem_ball, Real.dist_eq] using hh
  filter_upwards [hev] with h hh
  have h1 := hbd (x + c * h) (by simpa [add_sub_cancel_left] using hh)
  simp only [add_sub_cancel_left] at h1
  simp only [Real.norm_eq_abs, abs_pow]
  calc |f (x + c * h) - ∑ k ∈ Finset.range n,
          (iteratedDeriv k f x / (k.factorial : ℝ)) * (c * h) ^ k|
      ≤ C * |c * h| ^ n := h1
    _ = C * |c| ^ n * |h| ^ n := by rw [abs_mul, mul_pow]; ring

/-- Local `ContDiffAt ℝ n` Taylor expansion of the sliding cell average
`weno5CellAvg g (x + c * h) h` as `h → 0` (`h ≠ 0`). -/
theorem taylor_cellAvg_isBigO {g : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hg : ContDiffAt ℝ n g x) (c : ℝ) :
    (fun h : ℝ ↦ weno5CellAvg g (x + c * h) h -
        ∑ k ∈ Finset.range n,
          (iteratedDeriv k g x / ((k + 1).factorial : ℝ)) *
            ((c + 1 / 2) ^ (k + 1) - (c - 1 / 2) ^ (k + 1)) * h ^ k)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ n) := by
  obtain ⟨r, hr, C, hC, hbd⟩ := exists_taylor_bound_of_contDiffAt hg
  obtain ⟨s, hs_mem, hs_cd⟩ := (hg.contDiffOn (m := n) (by norm_cast)) (by simp)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hs_mem
  set ρ : ℝ := min r r₁; have hρ : 0 < ρ := lt_min hr hr₁
  set M : ℝ := |c| + 1 / 2; have hM_pos : 0 < M := by positivity
  rw [Asymptotics.isBigO_iff]; refine ⟨C * M ^ n, ?_⟩
  have hev_nhds : ∀ᶠ h in 𝓝 (0 : ℝ), |h| < ρ / M := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (div_pos hρ hM_pos))] with h hh
    simpa [Real.dist_eq] using hh
  filter_upwards [nhdsWithin_le_nhds hev_nhds, self_mem_nhdsWithin] with h hh hne
  have hne' : h ≠ 0 := hne; have hMh : M * |h| < ρ := (lt_div_iff₀' hM_pos).mp hh
  set a : ℝ := x + c * h - h / 2; set b : ℝ := x + c * h + h / 2
  have hab_in : ∀ ξ ∈ Set.uIcc a b, |ξ - x| ≤ M * |h| := fun ξ hξ ↦ by
    have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
    have hcm : |c - 1 / 2| ≤ M := by
      have := abs_sub c (1 / 2); rw [hhalf] at this; exact this
    have hcp : |c + 1 / 2| ≤ M := by
      have := abs_add_le c (1 / 2); rw [hhalf] at this; exact this
    have ha_bd : |a - x| ≤ M * |h| := by
      rw [show a - x = (c - 1 / 2) * h by simp only [a]; ring, abs_mul]
      exact mul_le_mul_of_nonneg_right hcm (abs_nonneg h)
    have hb_bd : |b - x| ≤ M * |h| := by
      rw [show b - x = (c + 1 / 2) * h by simp only [b]; ring, abs_mul]
      exact mul_le_mul_of_nonneg_right hcp (abs_nonneg h)
    rw [abs_le] at ha_bd hb_bd ⊢
    rcases le_total a b with hle | hle
    · rw [Set.uIcc_of_le hle] at hξ; constructor <;> linarith [hξ.1, hξ.2]
    · rw [Set.uIcc_of_ge hle] at hξ; constructor <;> linarith [hξ.1, hξ.2]
  set P : ℝ → ℝ := fun ξ ↦
    ∑ k ∈ Finset.range n, (iteratedDeriv k g x / (k.factorial : ℝ)) * (ξ - x) ^ k
  have hg_int : IntervalIntegrable g MeasureTheory.volume a b := by
    refine ((hs_cd.continuousOn).mono fun ξ hξ ↦ hr₁_sub ?_).intervalIntegrable
    rw [Metric.mem_ball, Real.dist_eq]
    exact lt_of_le_of_lt (hab_in ξ hξ) (lt_of_lt_of_le hMh (min_le_right r r₁))
  have hsum_cont : ∀ m : ℕ, Continuous (fun ξ : ℝ ↦
      ∑ k ∈ Finset.range m, (iteratedDeriv k g x / (k.factorial : ℝ)) * (ξ - x) ^ k) := by
    intro m
    induction m with
    | zero => simpa using continuous_const
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (continuous_const.mul ((continuous_id.sub continuous_const).pow m))
  have hP_int : IntervalIntegrable P MeasureTheory.volume a b :=
    (hsum_cont n).intervalIntegrable a b
  have hP_eval : (1 / h) * ∫ ξ in a..b, P ξ =
      ∑ k ∈ Finset.range n,
        (iteratedDeriv k g x / ((k + 1).factorial : ℝ)) *
          ((c + 1 / 2) ^ (k + 1) - (c - 1 / 2) ^ (k + 1)) * h ^ k := by
    have hint_P : ∀ m : ℕ, ∫ ξ in a..b,
          (∑ k ∈ Finset.range m, (iteratedDeriv k g x / (k.factorial : ℝ)) * (ξ - x) ^ k) =
        ∑ k ∈ Finset.range m, (iteratedDeriv k g x / (k.factorial : ℝ)) *
          (((b - x) ^ (k + 1) - (a - x) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ)) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 := (hsum_cont m).intervalIntegrable (μ := MeasureTheory.volume) a b
        have h2 : IntervalIntegrable (fun ξ ↦ (iteratedDeriv m g x / (m.factorial : ℝ)) *
            (ξ - x) ^ m) MeasureTheory.volume a b :=
          (continuous_const.mul ((continuous_id.sub continuous_const).pow m)).intervalIntegrable a b
        simp_rw [Finset.sum_range_succ]
        rw [intervalIntegral.integral_add h1 h2, ih, intervalIntegral.integral_const_mul]
        congr 2
        rw [intervalIntegral.integral_comp_sub_right (f := fun t : ℝ ↦ t ^ m) x, integral_pow]
        push_cast; rfl
    rw [show ∫ ξ in a..b, P ξ = _ from hint_P n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [show a - x = (c - 1 / 2) * h by simp only [a]; ring,
      show b - x = (c + 1 / 2) * h by simp only [b]; ring, mul_pow, mul_pow, hfac]
    field_simp [hne', hfac_ne, hk1_ne]; ring
  have hdiff : weno5CellAvg g (x + c * h) h -
      ∑ k ∈ Finset.range n, (iteratedDeriv k g x / ((k + 1).factorial : ℝ)) *
          ((c + 1 / 2) ^ (k + 1) - (c - 1 / 2) ^ (k + 1)) * h ^ k =
      (1 / h) * ∫ ξ in a..b, (g ξ - P ξ) := by
    rw [weno5CellAvg_def, ← hP_eval, ← mul_sub, ← intervalIntegral.integral_sub hg_int hP_int]
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_one, abs_pow]
  have hint_bd : |∫ ξ in a..b, (g ξ - P ξ)| ≤ C * (M * |h|) ^ n * |h| := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := C * (M * |h|) ^ n) (f := fun ξ ↦ g ξ - P ξ) fun ξ hξ ↦ by
        have hξ_bd := hab_in ξ (Set.uIoc_subset_uIcc hξ)
        rw [Real.norm_eq_abs]
        exact (hbd ξ (lt_of_le_of_lt hξ_bd (lt_of_lt_of_le hMh (min_le_left r r₁)))).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hξ_bd n) hC)
    simpa [Real.norm_eq_abs, a, b,
      show x + c * h + h / 2 - (x + c * h - h / 2) = h by ring] using hle
  have hpos_h : 0 < |h| := abs_pos.mpr hne'
  calc 1 / |h| * |∫ ξ in a..b, (g ξ - P ξ)|
      ≤ 1 / |h| * (C * (M * |h|) ^ n * |h|) := by gcongr
    _ = C * M ^ n * |h| ^ n := by rw [mul_pow]; field_simp [hpos_h.ne']

private theorem taylor_shift_isBigO_punctured {f : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) (c : ℝ) :
    (fun h : ℝ ↦ f (x + c * h) -
        ∑ k ∈ Finset.range n, (iteratedDeriv k f x / (k.factorial : ℝ)) * (c * h) ^ k)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ n) :=
  (taylor_shift_isBigO hf c).mono nhdsWithin_le_nhds

private noncomputable def weno5CandCubicCoeff : Fin 3 → ℝ
  | 0 => -(1 / 4)
  | 1 => 1 / 12
  | 2 => -(1 / 12)

/-- Third-order cell-average Taylor expansions of the three candidate fluxes `weno5FluxCand k`
for `ContDiffAt ℝ 4 g x`. -/
theorem weno5FluxCand_cellAvg_taylor_isBigO {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ 4 g x) (k : Fin 3) :
    (fun h : ℝ ↦
        weno5FluxCand k (weno5Stencil (fun y ↦ weno5CellAvg g y h) x h) -
          (g (x + h / 2) +
            (match k with | 0 => -(1 / 4 : ℝ) | 1 => 1 / 12 | 2 => -(1 / 12)) *
              iteratedDeriv 3 g x * h ^ 3))
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 4) := by
  have hm2 := taylor_cellAvg_isBigO hg (-2)
  have hm1 := taylor_cellAvg_isBigO hg (-1)
  have h0 := taylor_cellAvg_isBigO hg 0
  have hp1 := taylor_cellAvg_isBigO hg 1
  have hp2 := taylor_cellAvg_isBigO hg 2
  have hhalf := taylor_shift_isBigO_punctured hg (1 / 2)
  fin_cases k
  · refine ((((hm2.const_mul_left (2 / 6 : ℝ)).add (hm1.const_mul_left (-7 / 6 : ℝ))).add
      (h0.const_mul_left (11 / 6 : ℝ))).sub hhalf).congr_left fun h ↦ ?_
    simp only [Fin.zero_eta, weno5FluxCand_zero, weno5Stencil_zero, weno5Stencil_one,
      weno5Stencil_two, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_mul, Nat.cast_one, show x + (-2 : ℝ) * h = x - 2 * h by ring,
      show x + (-1 : ℝ) * h = x - h by ring, show x + (0 : ℝ) * h = x by ring,
      show x + (1 / 2 : ℝ) * h = x + h / 2 by ring]; ring
  · refine ((((hm1.const_mul_left (-1 / 6 : ℝ)).add (h0.const_mul_left (5 / 6 : ℝ))).add
      (hp1.const_mul_left (2 / 6 : ℝ))).sub hhalf).congr_left fun h ↦ ?_
    simp only [Fin.mk_one, weno5FluxCand_one, weno5Stencil_one, weno5Stencil_two,
      weno5Stencil_three, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_mul, Nat.cast_one, show x + (-1 : ℝ) * h = x - h by ring,
      show x + (0 : ℝ) * h = x by ring, show x + (1 : ℝ) * h = x + h by ring,
      show x + (1 / 2 : ℝ) * h = x + h / 2 by ring]; ring
  · refine ((((h0.const_mul_left (2 / 6 : ℝ)).add (hp1.const_mul_left (5 / 6 : ℝ))).add
      (hp2.const_mul_left (-1 / 6 : ℝ))).sub hhalf).congr_left fun h ↦ ?_
    simp only [Fin.reduceFinMk, weno5FluxCand_two, weno5Stencil_two, weno5Stencil_three,
      weno5Stencil_four, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_mul, Nat.cast_one, show x + (0 : ℝ) * h = x by ring,
      show x + (1 : ℝ) * h = x + h by ring, show x + (1 / 2 : ℝ) * h = x + h / 2 by ring]; ring

/-- Fifth-order cell-average Taylor expansion of the optimal linear flux `weno5LinearFlux` for
`ContDiffAt ℝ 6 g x`. -/
theorem weno5LinearFlux_cellAvg_taylor_isBigO {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ 6 g x) :
    (fun h : ℝ ↦
        weno5LinearFlux (weno5Stencil (fun y ↦ weno5CellAvg g y h) x h) -
          (g (x + h / 2) - (1 / 60 : ℝ) * iteratedDeriv 5 g x * h ^ 5))
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 6) := by
  have hm2 := taylor_cellAvg_isBigO hg (-2)
  have hm1 := taylor_cellAvg_isBigO hg (-1)
  have h0 := taylor_cellAvg_isBigO hg 0
  have hp1 := taylor_cellAvg_isBigO hg 1
  have hp2 := taylor_cellAvg_isBigO hg 2
  have hhalf := taylor_shift_isBigO_punctured hg (1 / 2)
  refine ((((((hm2.const_mul_left (2 / 60 : ℝ)).add (hm1.const_mul_left (-13 / 60 : ℝ))).add
    (h0.const_mul_left (47 / 60 : ℝ))).add (hp1.const_mul_left (27 / 60 : ℝ))).add
    (hp2.const_mul_left (-3 / 60 : ℝ))).sub hhalf).congr_left fun h ↦ ?_
  simp only [weno5LinearFlux_def, weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two,
    weno5Stencil_three, weno5Stencil_four, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.factorial, Nat.cast_mul, Nat.cast_one,
    show x + (-2 : ℝ) * h = x - 2 * h by ring, show x + (-1 : ℝ) * h = x - h by ring,
    show x + (0 : ℝ) * h = x by ring, show x + (1 : ℝ) * h = x + h by ring,
    show x + (1 / 2 : ℝ) * h = x + h / 2 by ring]
  ring

private theorem contDiffAt_iteratedDeriv_of_contDiffAt {g : ℝ → ℝ} {x : ℝ} (m k : ℕ)
    (hg : ContDiffAt ℝ ((m + k : ℕ) : WithTop ℕ∞) g x) :
    ContDiffAt ℝ m (iteratedDeriv k g) x := by
  induction k generalizing g m with
  | zero => simpa using hg
  | succ k ih =>
    have hstep : ContDiffAt ℝ (((m + k : ℕ) : WithTop ℕ∞)) (deriv g) x :=
      hg.derivWithin (by norm_cast)
    rw [iteratedDeriv_succ']
    exact ih m hstep

/-- Fifth-order cell-average Taylor expansion of `g(x + h/2) - weno5LinearFlux (ḡ)` with the
leading error evaluated at the interface `x + h / 2`. -/
theorem weno5LinearFlux_cellAvg_taylor_shifted_isBigO {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ 6 g x) :
    (fun h : ℝ ↦
        g (x + h / 2) - weno5LinearFlux (weno5Stencil (fun y ↦ weno5CellAvg g y h) x h) -
          (1 / 60 : ℝ) * iteratedDeriv 5 g (x + h / 2) * h ^ 5)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 6) := by
  have hbase := (weno5LinearFlux_cellAvg_taylor_isBigO hg).neg_left
  have hd5_shift := taylor_shift_isBigO_punctured
    (contDiffAt_iteratedDeriv_of_contDiffAt 1 5 (by simpa using hg)) (1 / 2)
  have hd5_mul : (fun h : ℝ ↦ (iteratedDeriv 5 g (x + h / 2) - iteratedDeriv 5 g x) * h ^ 5)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 6) := by
    refine ((hd5_shift.mul (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 5) (𝓝[≠] 0))).congr_left
      fun h ↦ ?_).trans (Asymptotics.isBigO_of_le _ fun h ↦ ?_)
    · simp only [Finset.sum_range_one, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, pow_zero, mul_one, show x + (1 / 2 : ℝ) * h = x + h / 2 by ring]
    · simp only [Real.norm_eq_abs, pow_one, show h * h ^ 5 = h ^ 6 by ring, le_refl]
  refine (hbase.sub (hd5_mul.const_mul_left (1 / 60 : ℝ))).congr_left fun h ↦ by ring

private theorem isBigO_div_self_pow {φ : ℝ → ℝ}
    (hφ : φ =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 6)) :
    (fun h : ℝ ↦ φ h / h) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  rw [Asymptotics.isBigO_iff] at hφ ⊢
  obtain ⟨C, hC⟩ := hφ; refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with h hh hne
  simp only [Real.norm_eq_abs, abs_div, abs_pow] at hh ⊢
  rw [div_le_iff₀ (abs_pos.mpr hne)]
  calc |φ h| ≤ C * |h| ^ 6 := hh
    _ = C * |h| ^ 5 * |h| := by ring

/-- Fifth-order asymptotic accuracy of the linear flux-difference operator on point values of a
locally `C^6` function `f`. -/
theorem weno5LinearFlux_diff_taylor_isBigO {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 6 f x) :
    (fun h : ℝ ↦
        (weno5LinearFlux (weno5Stencil f x h) -
            weno5LinearFlux (weno5Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  have hm3 := taylor_shift_isBigO_punctured hf (-3)
  have hm2 := taylor_shift_isBigO_punctured hf (-2)
  have hm1 := taylor_shift_isBigO_punctured hf (-1)
  have h0 := taylor_shift_isBigO_punctured hf 0
  have hp1 := taylor_shift_isBigO_punctured hf 1
  have hp2 := taylor_shift_isBigO_punctured hf 2
  have hnum : (fun h : ℝ ↦ (weno5LinearFlux (weno5Stencil f x h) -
        weno5LinearFlux (weno5Stencil f (x - h) h)) - deriv f x * h)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 6) := by
    refine ((((((hm3.const_mul_left (-2 / 60 : ℝ)).add (hm2.const_mul_left (15 / 60 : ℝ))).add
      (hm1.const_mul_left (-60 / 60 : ℝ))).add (h0.const_mul_left (20 / 60 : ℝ))).add
      (hp1.const_mul_left (30 / 60 : ℝ))).add (hp2.const_mul_left (-3 / 60 : ℝ))).congr_left
      fun h ↦ ?_
    simp only [weno5LinearFlux_def, weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two,
      weno5Stencil_three, weno5Stencil_four, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.factorial, Nat.cast_mul, Nat.cast_one, iteratedDeriv_one,
      show x + (-3 : ℝ) * h = x - h - 2 * h by ring, show x + (-2 : ℝ) * h = x - 2 * h by ring,
      show x - h - h = x - 2 * h by ring, show x + (-1 : ℝ) * h = x - h by ring,
      show x + (0 : ℝ) * h = x by ring, show x - h + h = x by ring,
      show x + (1 : ℝ) * h = x + h by ring, show x - h + 2 * h = x + h by ring]; ring
  refine (isBigO_div_self_pow hnum).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h hne
  have hne' : h ≠ 0 := hne
  field_simp [hne']

private theorem weno5FluxCand_sub_linearFlux_taylor {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 4 f x) (k : Fin 3) (s : ℝ) :
    (fun h : ℝ ↦
        weno5FluxCand k (weno5Stencil f (x + s * h) h) -
          weno5LinearFlux (weno5Stencil f (x + s * h) h) -
          weno5CandCubicCoeff k * iteratedDeriv 3 f x * h ^ 3)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 4) := by
  have hm2 := taylor_shift_isBigO_punctured hf (s - 2)
  have hm1 := taylor_shift_isBigO_punctured hf (s - 1)
  have h0 := taylor_shift_isBigO_punctured hf s
  have hp1 := taylor_shift_isBigO_punctured hf (s + 1)
  have hp2 := taylor_shift_isBigO_punctured hf (s + 2)
  fin_cases k
  · refine (((((hm2.const_mul_left (18 / 60 : ℝ)).add (hm1.const_mul_left (-57 / 60 : ℝ))).add
      (h0.const_mul_left (63 / 60 : ℝ))).add (hp1.const_mul_left (-27 / 60 : ℝ))).add
      (hp2.const_mul_left (3 / 60 : ℝ))).congr_left fun h ↦ ?_
    simp only [Fin.zero_eta, weno5CandCubicCoeff, weno5FluxCand_zero, weno5LinearFlux_def,
      weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two, weno5Stencil_three,
      weno5Stencil_four, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_mul, Nat.cast_one,
      show x + (s - 2) * h = x + s * h - 2 * h by ring,
      show x + (s - 1) * h = x + s * h - h by ring,
      show x + (s + 1) * h = x + s * h + h by ring,
      show x + (s + 2) * h = x + s * h + 2 * h by ring]; ring
  · refine (((((hm2.const_mul_left (-2 / 60 : ℝ)).add (hm1.const_mul_left (3 / 60 : ℝ))).add
      (h0.const_mul_left (3 / 60 : ℝ))).add (hp1.const_mul_left (-7 / 60 : ℝ))).add
      (hp2.const_mul_left (3 / 60 : ℝ))).congr_left fun h ↦ ?_
    simp only [Fin.mk_one, weno5CandCubicCoeff, weno5FluxCand_one, weno5LinearFlux_def,
      weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two, weno5Stencil_three,
      weno5Stencil_four, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_mul, Nat.cast_one,
      show x + (s - 2) * h = x + s * h - 2 * h by ring,
      show x + (s - 1) * h = x + s * h - h by ring,
      show x + (s + 1) * h = x + s * h + h by ring,
      show x + (s + 2) * h = x + s * h + 2 * h by ring]; ring
  · refine (((((hm2.const_mul_left (-2 / 60 : ℝ)).add (hm1.const_mul_left (13 / 60 : ℝ))).add
      (h0.const_mul_left (-27 / 60 : ℝ))).add (hp1.const_mul_left (23 / 60 : ℝ))).add
      (hp2.const_mul_left (-7 / 60 : ℝ))).congr_left fun h ↦ ?_
    simp only [Fin.reduceFinMk, weno5CandCubicCoeff, weno5FluxCand_two, weno5LinearFlux_def,
      weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two, weno5Stencil_three,
      weno5Stencil_four, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_mul, Nat.cast_one,
      show x + (s - 2) * h = x + s * h - 2 * h by ring,
      show x + (s - 1) * h = x + s * h - h by ring,
      show x + (s + 1) * h = x + s * h + h by ring,
      show x + (s + 2) * h = x + s * h + 2 * h by ring]; ring

private theorem isBigO_mul_pow_six {a b : ℝ → ℝ} {m n : ℕ} (hmn : m + n = 6)
    (ha : a =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ m)) (hb : b =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ n)) :
    (fun h : ℝ ↦ a h * b h) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 6) := by
  refine (ha.mul hb).trans (Asymptotics.isBigO_of_le _ fun h ↦ ?_)
  simp only [← pow_add, hmn, le_refl]

private theorem isBigO_sum_fin3 {F : Fin 3 → ℝ → ℝ} {g : ℝ → ℝ}
    (hF : ∀ k : Fin 3, F k =O[𝓝[≠] 0] g) :
    (fun h : ℝ ↦ ∑ k : Fin 3, F k h) =O[𝓝[≠] 0] g :=
  (((hF 0).add (hF 1)).add (hF 2)).congr_left fun h ↦ (Fin.sum_univ_three (fun k ↦ F k h)).symm

/-- **Henrick–Aslam–Powers / Borges–Carmona–Costa–Don Sufficient Condition (Branch 1,
`O(h^3)` weight convergence)**: if `f` is `C^6` at `x` and the nonlinear weights `ωPos, ωNeg`
sum to `1` near `0` and satisfy `ωPos h k - d_k = O(h^3)` and `ωNeg h k - d_k = O(h^3)` for all
`k : Fin 3`, then the nonlinear WENO5 flux difference is fifth-order accurate at `x`. -/
theorem weno5_sufficient_cond_cube {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    {ωPos ωNeg : ℝ → Fin 3 → ℝ}
    (hsumPos : ∀ᶠ h in 𝓝[≠] 0, ∑ k : Fin 3, ωPos h k = 1)
    (hsumNeg : ∀ᶠ h in 𝓝[≠] 0, ∑ k : Fin 3, ωNeg h k = 1)
    (hPos : ∀ k : Fin 3, (fun h : ℝ ↦ ωPos h k - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h ^ 3))
    (hNeg : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωNeg h k - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h ^ 3)) :
    (fun h : ℝ ↦
        (weno5Recon (ωPos h) (weno5Stencil f x h) -
            weno5Recon (ωNeg h) (weno5Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  have hf4 : ContDiffAt ℝ 4 f x := hf.of_le (by norm_cast)
  have h4to3 : (fun h : ℝ ↦ h ^ 4) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 3) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self zero_lt_one))] with h hh
    have hlt : |h| < 1 := by simpa [Real.dist_eq] using hh
    simp only [Real.norm_eq_abs, one_mul, abs_pow]
    nlinarith [pow_nonneg (abs_nonneg h) 3, show |h| ^ 4 = |h| ^ 3 * |h| by ring]
  have hcand : ∀ (s : ℝ) (k : Fin 3),
      (fun h : ℝ ↦ weno5FluxCand k (weno5Stencil f (x + s * h) h) -
          weno5LinearFlux (weno5Stencil f (x + s * h) h)) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 3) :=
    fun s k ↦ (((weno5FluxCand_sub_linearFlux_taylor hf4 k s).trans h4to3).add
      ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝[≠] 0)).const_mul_left
        (weno5CandCubicCoeff k * iteratedDeriv 3 f x))).congr_left fun h ↦ by ring
  have hdev : ∀ (ω : ℝ → Fin 3 → ℝ) (s : ℝ),
      (∀ᶠ h in 𝓝[≠] 0, ∑ k : Fin 3, ω h k = 1) →
      (∀ k : Fin 3, (fun h : ℝ ↦ ω h k - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h ^ 3)) →
      (fun h : ℝ ↦ weno5Recon (ω h) (weno5Stencil f (x + s * h) h) -
          weno5LinearFlux (weno5Stencil f (x + s * h) h)) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 6) :=
    fun ω s hsum hω ↦ (isBigO_sum_fin3 fun k ↦ isBigO_mul_pow_six rfl (hω k) (hcand s k)).congr'
      (by filter_upwards [hsum] with h hh; exact (weno5Recon_sub_linearFlux hh _ _).symm)
      EventuallyEq.rfl
  have hdevPos : (fun h : ℝ ↦ weno5Recon (ωPos h) (weno5Stencil f x h) -
      weno5LinearFlux (weno5Stencil f x h)) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 6) :=
    (hdev ωPos 0 hsumPos hPos).congr_left fun h ↦ by simp only [zero_mul, add_zero]
  have hdevNeg : (fun h : ℝ ↦ weno5Recon (ωNeg h) (weno5Stencil f (x - h) h) -
      weno5LinearFlux (weno5Stencil f (x - h) h)) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 6) :=
    (hdev ωNeg (-1) hsumNeg hNeg).congr_left fun h ↦ by
      rw [show x + (-1 : ℝ) * h = x - h by ring]
  refine ((weno5LinearFlux_diff_taylor_isBigO hf).add
    (isBigO_div_self_pow (hdevPos.sub hdevNeg))).congr_left fun h ↦ by ring

/-- **Henrick–Aslam–Powers / Borges–Carmona–Costa–Don Sufficient Condition (Branch 2,
`O(h^2)` weight convergence plus `O(h^3)` cancellation `ωPos - ωNeg`)**: if `f` is `C^6` at `x`,
`ωPos, ωNeg` sum to `1` near `0`, `ωPos h k - d_k = O(h^2)`, `ωNeg h k - d_k = O(h^2)`, and
`ωPos h k - ωNeg h k = O(h^3)` for all `k : Fin 3`, then the nonlinear WENO5 flux difference is
fifth-order accurate at `x`. -/
theorem weno5_sufficient_cond_sq_diff {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    {ωPos ωNeg : ℝ → Fin 3 → ℝ}
    (hsumPos : ∀ᶠ h in 𝓝[≠] 0, ∑ k : Fin 3, ωPos h k = 1)
    (hsumNeg : ∀ᶠ h in 𝓝[≠] 0, ∑ k : Fin 3, ωNeg h k = 1)
    (hPos : ∀ k : Fin 3, (fun h : ℝ ↦ ωPos h k - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h ^ 2))
    (hNeg : ∀ k : Fin 3, (fun h : ℝ ↦ ωNeg h k - weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h ^ 2))
    (hDiff : ∀ k : Fin 3, (fun h : ℝ ↦ ωPos h k - ωNeg h k) =O[𝓝[≠] 0] (fun h ↦ h ^ 3)) :
    (fun h : ℝ ↦
        (weno5Recon (ωPos h) (weno5Stencil f x h) -
            weno5Recon (ωNeg h) (weno5Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  have hf4 : ContDiffAt ℝ 4 f x := hf.of_le (by norm_cast)
  have hdev : (fun h : ℝ ↦
        (weno5Recon (ωPos h) (weno5Stencil f x h) - weno5LinearFlux (weno5Stencil f x h)) -
        (weno5Recon (ωNeg h) (weno5Stencil f (x - h) h) -
          weno5LinearFlux (weno5Stencil f (x - h) h)))
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 6) := by
    have hterm : ∀ k : Fin 3,
        (fun h : ℝ ↦
          (ωPos h k - weno5LinearWeight k) *
            (weno5FluxCand k (weno5Stencil f x h) - weno5LinearFlux (weno5Stencil f x h)) -
          (ωNeg h k - weno5LinearWeight k) *
            (weno5FluxCand k (weno5Stencil f (x - h) h) -
              weno5LinearFlux (weno5Stencil f (x - h) h)))
        =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 6) := fun k ↦ by
      have hrPos : (fun h : ℝ ↦ weno5FluxCand k (weno5Stencil f x h) -
          weno5LinearFlux (weno5Stencil f x h) -
          weno5CandCubicCoeff k * iteratedDeriv 3 f x * h ^ 3) =O[𝓝[≠] 0] (fun h ↦ h ^ 4) :=
        (weno5FluxCand_sub_linearFlux_taylor hf4 k 0).congr_left fun h ↦ by
          simp only [zero_mul, add_zero]
      have hrNeg : (fun h : ℝ ↦ weno5FluxCand k (weno5Stencil f (x - h) h) -
          weno5LinearFlux (weno5Stencil f (x - h) h) -
          weno5CandCubicCoeff k * iteratedDeriv 3 f x * h ^ 3) =O[𝓝[≠] 0] (fun h ↦ h ^ 4) :=
        (weno5FluxCand_sub_linearFlux_taylor hf4 k (-1)).congr_left fun h ↦ by
          rw [show x + (-1 : ℝ) * h = x - h by ring]
      have ht1 := isBigO_mul_pow_six (m := 2) (n := 4) rfl (hPos k) hrPos
      have ht2 := isBigO_mul_pow_six (m := 2) (n := 4) rfl (hNeg k) hrNeg
      have ht3 := isBigO_mul_pow_six (m := 3) (n := 3) rfl (hDiff k)
        ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝[≠] 0)).const_mul_left
          (weno5CandCubicCoeff k * iteratedDeriv 3 f x))
      refine ((ht1.sub ht2).add ht3).congr_left fun h ↦ by ring
    refine (isBigO_sum_fin3 hterm).congr' ?_ EventuallyEq.rfl
    filter_upwards [hsumPos, hsumNeg] with h hp hn
    rw [Finset.sum_sub_distrib, ← weno5Recon_sub_linearFlux hp, ← weno5Recon_sub_linearFlux hn]
  refine ((weno5LinearFlux_diff_taylor_isBigO hf).add (isBigO_div_self_pow hdev)).congr_left
    fun h ↦ by ring

end TaylorAsymptotics

/-! ### 3. Lax–Friedrichs Split 1D / 2D Periodic Conservative WENO5 Divergence Operators -/

section Weno5Periodic

/-- Positive Lax–Friedrichs flux splitting `f⁺(u) = (1 / 2) * (f u + α * u)`. -/
@[expose]
noncomputable def weno5SplitPos (f : ℝ → ℝ) (α u : ℝ) : ℝ := (1 / 2) * (f u + α * u)

/-- Negative Lax–Friedrichs flux splitting `f⁻(u) = (1 / 2) * (f u - α * u)`. -/
@[expose]
noncomputable def weno5SplitNeg (f : ℝ → ℝ) (α u : ℝ) : ℝ := (1 / 2) * (f u - α * u)

/-- Defining formula for `weno5SplitPos`. -/
lemma weno5SplitPos_def (f : ℝ → ℝ) (α u : ℝ) :
    weno5SplitPos f α u = (1 / 2) * (f u + α * u) := rfl

/-- Defining formula for `weno5SplitNeg`. -/
lemma weno5SplitNeg_def (f : ℝ → ℝ) (α u : ℝ) :
    weno5SplitNeg f α u = (1 / 2) * (f u - α * u) := rfl

/-- Consistency of Lax–Friedrichs flux splitting: `weno5SplitPos f α u + weno5SplitNeg f α u = f u`.
-/
@[simp, grind =] theorem weno5SplitPos_add_weno5SplitNeg (f : ℝ → ℝ) (α u : ℝ) :
    weno5SplitPos f α u + weno5SplitNeg f α u = f u := by
  rw [weno5SplitPos_def, weno5SplitNeg_def]; ring

/-- Upwind monotonicity of `weno5SplitPos` when `|deriv f u| ≤ α`. -/
theorem deriv_weno5SplitPos_nonneg {f : ℝ → ℝ} {α u : ℝ} (hf : DifferentiableAt ℝ f u)
    (hα : |deriv f u| ≤ α) : 0 ≤ deriv (weno5SplitPos f α) u := by
  have hd : HasDerivAt (weno5SplitPos f α) ((1 / 2) * (deriv f u + α)) u :=
    ((hf.hasDerivAt.add ((hasDerivAt_id u).const_mul α)).const_mul (1 / 2)).congr_deriv (by ring)
  rw [hd.deriv]; linarith [(abs_le.mp hα).1]

/-- Downwind monotonicity of `weno5SplitNeg` when `|deriv f u| ≤ α`. -/
theorem deriv_weno5SplitNeg_nonpos {f : ℝ → ℝ} {α u : ℝ} (hf : DifferentiableAt ℝ f u)
    (hα : |deriv f u| ≤ α) : deriv (weno5SplitNeg f α) u ≤ 0 := by
  have hd : HasDerivAt (weno5SplitNeg f α) ((1 / 2) * (deriv f u - α)) u :=
    ((hf.hasDerivAt.sub ((hasDerivAt_id u).const_mul α)).const_mul (1 / 2)).congr_deriv (by ring)
  rw [hd.deriv]; linarith [(abs_le.mp hα).2]

/-- Periodic 1D interface WENO5 numerical flux at `i + 1/2` on `ZMod N` from split nodal arrays. -/
@[expose]
noncomputable def weno5NodalFlux {N : ℕ} (ε : ℝ) (fPos fNeg : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  weno5ReconPos ε ![fPos (i - 2), fPos (i - 1), fPos i, fPos (i + 1), fPos (i + 2)] +
    weno5ReconNeg ε ![fNeg (i - 1), fNeg i, fNeg (i + 1), fNeg (i + 2), fNeg (i + 3)]

/-- Periodic 1D conservative nodal WENO5 divergence `(F̂_i - F̂_{i - 1}) / dx` on `ZMod N`. -/
@[expose]
noncomputable def weno5NodalDiv1D {N : ℕ} (ε dx : ℝ) (fPos fNeg : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  (weno5NodalFlux ε fPos fNeg i - weno5NodalFlux ε fPos fNeg (i - 1)) / dx

/-- Periodic 1D Lax–Friedrichs split conservative WENO5 divergence operator on `ZMod N`. -/
@[expose]
noncomputable def weno5LFPeriodicDiv1D {N : ℕ} (ε dx : ℝ) (f : ℝ → ℝ) (α : ℝ)
    (u : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  weno5NodalDiv1D ε dx (fun j ↦ weno5SplitPos f α (u j)) (fun j ↦ weno5SplitNeg f α (u j)) i

/-- Periodic 2D conservative nodal WENO5 divergence operator on `ZMod N₁ × ZMod N₂`. -/
@[expose]
noncomputable def weno5NodalDiv2D {N₁ N₂ : ℕ} (ε dx₁ dx₂ : ℝ)
    (f₁Pos f₁Neg f₂Pos f₂Neg : ZMod N₁ × ZMod N₂ → ℝ) (p : ZMod N₁ × ZMod N₂) : ℝ :=
  weno5NodalDiv1D ε dx₁ (fun i ↦ f₁Pos (i, p.2)) (fun i ↦ f₁Neg (i, p.2)) p.1 +
    weno5NodalDiv1D ε dx₂ (fun j ↦ f₂Pos (p.1, j)) (fun j ↦ f₂Neg (p.1, j)) p.2

/-- Defining formula for `weno5NodalFlux`. -/
lemma weno5NodalFlux_def {N : ℕ} (ε : ℝ) (fPos fNeg : ZMod N → ℝ) (i : ZMod N) :
    weno5NodalFlux ε fPos fNeg i =
      weno5ReconPos ε ![fPos (i - 2), fPos (i - 1), fPos i, fPos (i + 1), fPos (i + 2)] +
        weno5ReconNeg ε ![fNeg (i - 1), fNeg i, fNeg (i + 1), fNeg (i + 2), fNeg (i + 3)] := rfl

/-- Defining formula for `weno5NodalDiv1D`. -/
lemma weno5NodalDiv1D_def {N : ℕ} (ε dx : ℝ) (fPos fNeg : ZMod N → ℝ) (i : ZMod N) :
    weno5NodalDiv1D ε dx fPos fNeg i =
      (weno5NodalFlux ε fPos fNeg i - weno5NodalFlux ε fPos fNeg (i - 1)) / dx := rfl

/-- Defining formula for `weno5LFPeriodicDiv1D`. -/
lemma weno5LFPeriodicDiv1D_def {N : ℕ} (ε dx : ℝ) (f : ℝ → ℝ) (α : ℝ)
    (u : ZMod N → ℝ) (i : ZMod N) :
    weno5LFPeriodicDiv1D ε dx f α u i =
      weno5NodalDiv1D ε dx (fun j ↦ weno5SplitPos f α (u j))
        (fun j ↦ weno5SplitNeg f α (u j)) i := rfl

/-- Defining formula for `weno5NodalDiv2D`. -/
lemma weno5NodalDiv2D_def {N₁ N₂ : ℕ} (ε dx₁ dx₂ : ℝ)
    (f₁Pos f₁Neg f₂Pos f₂Neg : ZMod N₁ × ZMod N₂ → ℝ) (p : ZMod N₁ × ZMod N₂) :
    weno5NodalDiv2D ε dx₁ dx₂ f₁Pos f₁Neg f₂Pos f₂Neg p =
      weno5NodalDiv1D ε dx₁ (fun i ↦ f₁Pos (i, p.2)) (fun i ↦ f₁Neg (i, p.2)) p.1 +
        weno5NodalDiv1D ε dx₂ (fun j ↦ f₂Pos (p.1, j)) (fun j ↦ f₂Neg (p.1, j)) p.2 := rfl

/-- Exact 1D discrete conservation of `weno5NodalDiv1D` over `ZMod N`. -/
theorem sum_weno5NodalDiv1D_eq_zero {N : ℕ} [NeZero N] (ε dx : ℝ) (fPos fNeg : ZMod N → ℝ) :
    ∑ i : ZMod N, weno5NodalDiv1D ε dx fPos fNeg i = 0 := by
  simp_rw [weno5NodalDiv1D_def, ← Finset.sum_div, Finset.sum_sub_distrib]
  have hshift : ∑ i : ZMod N, weno5NodalFlux ε fPos fNeg (i - 1) =
      ∑ i : ZMod N, weno5NodalFlux ε fPos fNeg i :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (weno5NodalFlux ε fPos fNeg)
  rw [hshift, sub_self, zero_div]

/-- Exact 1D discrete conservation of `weno5LFPeriodicDiv1D` over `ZMod N`. -/
theorem sum_weno5LFPeriodicDiv1D_eq_zero {N : ℕ} [NeZero N] (ε dx : ℝ) (f : ℝ → ℝ) (α : ℝ)
    (u : ZMod N → ℝ) : ∑ i : ZMod N, weno5LFPeriodicDiv1D ε dx f α u i = 0 :=
  sum_weno5NodalDiv1D_eq_zero ε dx _ _

/-- Exact 2D discrete conservation of `weno5NodalDiv2D` over `ZMod N₁ × ZMod N₂`. -/
theorem sum_weno5NodalDiv2D_eq_zero {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (ε dx₁ dx₂ : ℝ)
    (f₁Pos f₁Neg f₂Pos f₂Neg : ZMod N₁ × ZMod N₂ → ℝ) :
    ∑ p : ZMod N₁ × ZMod N₂, weno5NodalDiv2D ε dx₁ dx₂ f₁Pos f₁Neg f₂Pos f₂Neg p = 0 := by
  simp_rw [weno5NodalDiv2D_def, Finset.sum_add_distrib, Fintype.sum_prod_type]
  have h1 : ∑ i : ZMod N₁, ∑ j : ZMod N₂,
      weno5NodalDiv1D ε dx₁ (fun k ↦ f₁Pos (k, j)) (fun k ↦ f₁Neg (k, j)) i = 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ ↦ sum_weno5NodalDiv1D_eq_zero ε dx₁ _ _
  have h2 : ∑ i : ZMod N₁, ∑ j : ZMod N₂,
      weno5NodalDiv1D ε dx₂ (fun l ↦ f₂Pos (i, l)) (fun l ↦ f₂Neg (i, l)) j = 0 :=
    Finset.sum_eq_zero fun i _ ↦ sum_weno5NodalDiv1D_eq_zero ε dx₂ _ _
  rw [h1, h2, add_zero]

/-- On constant split nodal fluxes (`0 < ε`), `weno5NodalFlux` equals `cPos + cNeg`. -/
@[simp] theorem weno5NodalFlux_const {N : ℕ} {ε : ℝ} (hε : 0 < ε) (cPos cNeg : ℝ)
    (i : ZMod N) : weno5NodalFlux ε (fun _ ↦ cPos) (fun _ ↦ cNeg) i = cPos + cNeg := by
  have hvec : ∀ c : ℝ, (![c, c, c, c, c] : Fin 5 → ℝ) = fun _ ↦ c := fun c ↦ by
    ext j; fin_cases j <;> rfl
  rw [weno5NodalFlux_def, hvec cPos, hvec cNeg, weno5ReconPos_const hε, weno5ReconNeg_const hε]

/-- Constant annihilation of `weno5NodalDiv1D` for `0 < ε`. -/
@[simp] theorem weno5NodalDiv1D_const {N : ℕ} {ε : ℝ} (hε : 0 < ε) (dx cPos cNeg : ℝ)
    (i : ZMod N) : weno5NodalDiv1D ε dx (fun _ ↦ cPos) (fun _ ↦ cNeg) i = 0 := by
  rw [weno5NodalDiv1D_def, weno5NodalFlux_const hε, weno5NodalFlux_const hε, sub_self, zero_div]

/-- Constant-state annihilation of `weno5LFPeriodicDiv1D` for `0 < ε`. -/
@[simp] theorem weno5LFPeriodicDiv1D_const {N : ℕ} {ε : ℝ} (hε : 0 < ε) (dx : ℝ)
    (f : ℝ → ℝ) (α c : ℝ) (i : ZMod N) : weno5LFPeriodicDiv1D ε dx f α (fun _ ↦ c) i = 0 :=
  weno5NodalDiv1D_const hε dx (weno5SplitPos f α c) (weno5SplitNeg f α c) i

/-- Constant annihilation of `weno5NodalDiv2D` for `0 < ε`. -/
@[simp] theorem weno5NodalDiv2D_const {N₁ N₂ : ℕ} {ε : ℝ} (hε : 0 < ε)
    (dx₁ dx₂ c₁Pos c₁Neg c₂Pos c₂Neg : ℝ) (p : ZMod N₁ × ZMod N₂) :
    weno5NodalDiv2D ε dx₁ dx₂ (fun _ ↦ c₁Pos) (fun _ ↦ c₁Neg)
      (fun _ ↦ c₂Pos) (fun _ ↦ c₂Neg) p = 0 := by
  rw [weno5NodalDiv2D_def, weno5NodalDiv1D_const hε, weno5NodalDiv1D_const hε, add_zero]

/-- Composition smoothness rule for `weno5NodalFlux` (`0 < ε`). -/
theorem contDiff_weno5NodalFlux_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} [NeZero N] {n : WithTop ℕ∞} {ε : ℝ} (hε : 0 < ε)
    {FPos FNeg : E → ZMod N → ℝ} (hPos : ContDiff ℝ n FPos) (hNeg : ContDiff ℝ n FNeg) :
    ContDiff ℝ n (fun u ↦ weno5NodalFlux ε (FPos u) (FNeg u)) := by
  rw [contDiff_pi]; intro i
  have hp : ∀ j : ZMod N, ContDiff ℝ n (fun u ↦ FPos u j) := fun j ↦ (contDiff_pi_eval j).comp hPos
  have hm : ∀ j : ZMod N, ContDiff ℝ n (fun u ↦ FNeg u j) := fun j ↦ (contDiff_pi_eval j).comp hNeg
  refine (contDiff_weno5ReconPos_comp hε fun j ↦ ?_).add
    (contDiff_weno5ReconNeg_comp hε fun j ↦ ?_)
  · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    exacts [hp (i - 2), hp (i - 1), hp i, hp (i + 1), hp (i + 2)]
  · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    exacts [hm (i - 1), hm i, hm (i + 1), hm (i + 2), hm (i + 3)]

/-- Composition smoothness rule for `weno5NodalDiv1D` (`0 < ε`). -/
theorem contDiff_weno5NodalDiv1D_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} [NeZero N] {n : WithTop ℕ∞} {ε : ℝ} (hε : 0 < ε) (dx : ℝ)
    {FPos FNeg : E → ZMod N → ℝ} (hPos : ContDiff ℝ n FPos) (hNeg : ContDiff ℝ n FNeg) :
    ContDiff ℝ n (fun u ↦ weno5NodalDiv1D ε dx (FPos u) (FNeg u)) := by
  have hflux := contDiff_weno5NodalFlux_comp hε hPos hNeg
  rw [contDiff_pi]; intro i
  exact (((contDiff_pi_eval i).comp hflux).sub ((contDiff_pi_eval (i - 1)).comp hflux)).div_const dx

/-- Composition smoothness rule for `weno5NodalDiv2D` (`0 < ε`). -/
theorem contDiff_weno5NodalDiv2D_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] {n : WithTop ℕ∞} {ε : ℝ} (hε : 0 < ε) (dx₁ dx₂ : ℝ)
    {F₁Pos F₁Neg F₂Pos F₂Neg : E → ZMod N₁ × ZMod N₂ → ℝ}
    (h₁Pos : ContDiff ℝ n F₁Pos) (h₁Neg : ContDiff ℝ n F₁Neg)
    (h₂Pos : ContDiff ℝ n F₂Pos) (h₂Neg : ContDiff ℝ n F₂Neg) :
    ContDiff ℝ n (fun u ↦ weno5NodalDiv2D ε dx₁ dx₂ (F₁Pos u) (F₁Neg u) (F₂Pos u) (F₂Neg u)) := by
  rw [contDiff_pi]; intro p
  have hs1p : ContDiff ℝ n (fun u ↦ fun i : ZMod N₁ ↦ F₁Pos u (i, p.2)) :=
    contDiff_pi.mpr fun i ↦ (contDiff_pi_eval (i, p.2)).comp h₁Pos
  have hs1m : ContDiff ℝ n (fun u ↦ fun i : ZMod N₁ ↦ F₁Neg u (i, p.2)) :=
    contDiff_pi.mpr fun i ↦ (contDiff_pi_eval (i, p.2)).comp h₁Neg
  have hs2p : ContDiff ℝ n (fun u ↦ fun j : ZMod N₂ ↦ F₂Pos u (p.1, j)) :=
    contDiff_pi.mpr fun j ↦ (contDiff_pi_eval (p.1, j)).comp h₂Pos
  have hs2m : ContDiff ℝ n (fun u ↦ fun j : ZMod N₂ ↦ F₂Neg u (p.1, j)) :=
    contDiff_pi.mpr fun j ↦ (contDiff_pi_eval (p.1, j)).comp h₂Neg
  exact ((contDiff_pi_eval p.1).comp (contDiff_weno5NodalDiv1D_comp hε dx₁ hs1p hs1m)).add
    ((contDiff_pi_eval p.2).comp (contDiff_weno5NodalDiv1D_comp hε dx₂ hs2p hs2m))

/-- For `0 < ε`, `weno5NodalFlux` is `ContDiff ℝ ⊤` jointly in `(fPos, fNeg)`. -/
theorem contDiff_weno5NodalFlux {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ⊤ (fun q : (ZMod N → ℝ) × (ZMod N → ℝ) ↦ weno5NodalFlux ε q.1 q.2) :=
  contDiff_weno5NodalFlux_comp hε contDiff_fst contDiff_snd

/-- For `0 < ε`, `weno5NodalDiv1D` is `ContDiff ℝ ⊤` jointly in `(fPos, fNeg)`. -/
theorem contDiff_weno5NodalDiv1D {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 < ε) (dx : ℝ) :
    ContDiff ℝ ⊤ (fun q : (ZMod N → ℝ) × (ZMod N → ℝ) ↦ weno5NodalDiv1D ε dx q.1 q.2) :=
  contDiff_weno5NodalDiv1D_comp hε dx contDiff_fst contDiff_snd

/-- For `0 < ε` and `ContDiff ℝ n f`, `weno5LFPeriodicDiv1D ε dx f α` is `ContDiff ℝ n`. -/
theorem contDiff_weno5LFPeriodicDiv1D {N : ℕ} [NeZero N] {n : WithTop ℕ∞} {ε : ℝ} (hε : 0 < ε)
    (dx : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ n f) (α : ℝ) :
    ContDiff ℝ n (fun u : ZMod N → ℝ ↦ weno5LFPeriodicDiv1D ε dx f α u) := by
  have hp : ContDiff ℝ n (fun u : ZMod N → ℝ ↦ fun j : ZMod N ↦ weno5SplitPos f α (u j)) :=
    contDiff_pi.mpr fun j ↦ contDiff_const.mul
      ((hf.comp (contDiff_pi_eval j)).add (contDiff_const.mul (contDiff_pi_eval j)))
  have hm : ContDiff ℝ n (fun u : ZMod N → ℝ ↦ fun j : ZMod N ↦ weno5SplitNeg f α (u j)) :=
    contDiff_pi.mpr fun j ↦ contDiff_const.mul
      ((hf.comp (contDiff_pi_eval j)).sub (contDiff_const.mul (contDiff_pi_eval j)))
  exact contDiff_weno5NodalDiv1D_comp hε dx hp hm

/-- For `0 < ε`, `weno5NodalDiv2D` is `ContDiff ℝ ⊤` jointly in `(f₁Pos, f₁Neg, f₂Pos, f₂Neg)`. -/
theorem contDiff_weno5NodalDiv2D {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] {ε : ℝ} (hε : 0 < ε)
    (dx₁ dx₂ : ℝ) :
    ContDiff ℝ ⊤
      (fun q : (ZMod N₁ × ZMod N₂ → ℝ) × (ZMod N₁ × ZMod N₂ → ℝ) ×
          (ZMod N₁ × ZMod N₂ → ℝ) × (ZMod N₁ × ZMod N₂ → ℝ) ↦
        weno5NodalDiv2D ε dx₁ dx₂ q.1 q.2.1 q.2.2.1 q.2.2.2) :=
  contDiff_weno5NodalDiv2D_comp hε dx₁ dx₂ contDiff_fst (contDiff_fst.comp contDiff_snd)
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))

private lemma exists_lipschitzOnWith_norm_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} (hG : ContDiff ℝ 1 G) (R : ℝ) :
    ∃ K, LipschitzOnWith K G {u : E | ‖u‖ ≤ R} := by
  have hball : {u : E | ‖u‖ ≤ R} = Metric.closedBall (0 : E) R := by
    ext u; simp [Metric.mem_closedBall, dist_zero_right]
  rw [hball]
  exact hG.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : E) R)

/-- Compact-ball Lipschitz continuity for any `ContDiff ℝ 1` map built from `weno5NodalDiv2D` on a
finite-dimensional real normed space `E` over `{u : E | ‖u‖ ≤ R}`. -/
theorem exists_lipschitzOnWith_weno5NodalDiv2D {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] {ε : ℝ}
    (hε : 0 < ε) (dx₁ dx₂ : ℝ) {F₁Pos F₁Neg F₂Pos F₂Neg : E → ZMod N₁ × ZMod N₂ → ℝ}
    (h₁Pos : ContDiff ℝ 1 F₁Pos) (h₁Neg : ContDiff ℝ 1 F₁Neg)
    (h₂Pos : ContDiff ℝ 1 F₂Pos) (h₂Neg : ContDiff ℝ 1 F₂Neg) (R : ℝ) :
    ∃ K, LipschitzOnWith K
      (fun u ↦ weno5NodalDiv2D ε dx₁ dx₂ (F₁Pos u) (F₁Neg u) (F₂Pos u) (F₂Neg u))
      {u : E | ‖u‖ ≤ R} :=
  exists_lipschitzOnWith_norm_le (contDiff_weno5NodalDiv2D_comp hε dx₁ dx₂ h₁Pos h₁Neg h₂Pos h₂Neg)
    R

/-- Compact-ball Lipschitz continuity for 2D periodic WENO5 divergence operators on
`ZMod N₁ × ZMod N₂ → ℝ` over `{u | ‖u‖ ≤ R}`. -/
theorem exists_lipschitzOnWith_weno5NodalDiv2D_grid {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] {ε : ℝ}
    (hε : 0 < ε) (dx₁ dx₂ : ℝ)
    {F₁Pos F₁Neg F₂Pos F₂Neg : (ZMod N₁ × ZMod N₂ → ℝ) → ZMod N₁ × ZMod N₂ → ℝ}
    (h₁Pos : ContDiff ℝ 1 F₁Pos) (h₁Neg : ContDiff ℝ 1 F₁Neg)
    (h₂Pos : ContDiff ℝ 1 F₂Pos) (h₂Neg : ContDiff ℝ 1 F₂Neg) (R : ℝ) :
    ∃ K, LipschitzOnWith K
      (fun u ↦ weno5NodalDiv2D ε dx₁ dx₂ (F₁Pos u) (F₁Neg u) (F₂Pos u) (F₂Neg u))
      {u : ZMod N₁ × ZMod N₂ → ℝ | ‖u‖ ≤ R} :=
  exists_lipschitzOnWith_weno5NodalDiv2D (N₁ := N₁) (N₂ := N₂) hε dx₁ dx₂ h₁Pos h₁Neg h₂Pos
    h₂Neg R

/-- Compact-ball Lipschitz continuity for 1D Lax–Friedrichs periodic WENO5 (`0 < ε`,
`ContDiff ℝ 1 f`) on `{u : ZMod N → ℝ | ‖u‖ ≤ R}`. -/
theorem exists_lipschitzOnWith_weno5LFPeriodicDiv1D {N : ℕ} [NeZero N] {ε : ℝ} (hε : 0 < ε)
    (dx : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (α R : ℝ) :
    ∃ K, LipschitzOnWith K (fun u : ZMod N → ℝ ↦ weno5LFPeriodicDiv1D ε dx f α u)
      {u : ZMod N → ℝ | ‖u‖ ≤ R} :=
  exists_lipschitzOnWith_norm_le (contDiff_weno5LFPeriodicDiv1D (N := N) hε dx hf α) R

end Weno5Periodic

end NumericalAnalysis
