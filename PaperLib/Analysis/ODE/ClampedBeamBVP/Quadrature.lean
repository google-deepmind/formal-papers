/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.ClampedBeamBVP.Operators
public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Composite Trapezoidal Quadrature Estimates for Clamped-Beam BVP Operators

Lipschitz and arbitrary-split piecewise-$C^2$ composite trapezoidal error estimates, smooth-branch
$s$-derivative and Lipschitz bounds for the clamped-beam kernels $G_0, G_1, G_2, G_3, G_3^*$,
uniform $O(N^{-2})$ quadrature estimates for $\mathcal{G}_0, \mathcal{G}_1, \mathcal{G}_2$,
interior-node $O(N^{-2})$ and global $O(N^{-1})$ quadrature estimates for $G_3^*$, uniform
$O(N^{-1})$ discrete $L^1$ kernel convergence, and exact $1/(4N)$ error witnesses at $x = 0$ and
off-grid $x = 1/4$.

## Main declarations

* General composite trapezoidal error bounds:
  `ODE.abs_integral_sub_compositeTrapezoidal_le_of_lipschitz`,
  `ODE.abs_integral_sub_compositeTrapezoidal_le_of_split_any`.
* Kernel Lipschitz bounds: `ODE.abs_clampedBeamGreen0_sub_le`,
  `ODE.abs_clampedBeamGreen1_sub_le`, `ODE.abs_clampedBeamGreen2_sub_le`.
* Uniform operator quadrature estimates:
  `ODE.abs_clampedBeamOp0_sub_compositeTrapezoidal_le_of_bounds`,
  `ODE.abs_clampedBeamOp1_sub_compositeTrapezoidal_le_of_bounds`,
  `ODE.abs_clampedBeamOp2_sub_compositeTrapezoidal_le_of_bounds`,
  `ODE.abs_clampedBeamOp0_sub_compositeTrapezoidal_le`,
  `ODE.abs_clampedBeamOp1_sub_compositeTrapezoidal_le`,
  `ODE.abs_clampedBeamOp2_sub_compositeTrapezoidal_le`,
  `ODE.abs_clampedBeamOp3_sub_compositeTrapezoidal_node_le_of_bounds`,
  `ODE.abs_clampedBeamOp3_sub_compositeTrapezoidal_node_le`,
  `ODE.abs_clampedBeamOp3_sub_compositeTrapezoidal_le_of_bounds`,
  `ODE.abs_clampedBeamOp3_sub_compositeTrapezoidal_le`.
* Discrete $L^1$ kernel convergence and upper bounds:
  `ODE.abs_integral_abs_sub_compositeTrapezoidal_clampedBeamGreen0_le`,
  `ODE.abs_integral_abs_sub_compositeTrapezoidal_clampedBeamGreen1_le`,
  `ODE.abs_integral_abs_sub_compositeTrapezoidal_clampedBeamGreen2_le`,
  `ODE.abs_integral_abs_sub_compositeTrapezoidal_clampedBeamGreen3_le`,
  `ODE.abs_integral_abs_sub_compositeTrapezoidal_clampedBeamGreen3Star_le`,
  `ODE.compositeTrapezoidal_abs_clampedBeamGreen0_le`,
  `ODE.compositeTrapezoidal_abs_clampedBeamGreen1_le`,
  `ODE.compositeTrapezoidal_abs_clampedBeamGreen2_le`,
  `ODE.compositeTrapezoidal_abs_clampedBeamGreen3Star_le`.
* Exact $1/(4N)$ quadrature error witnesses:
  `ODE.compositeTrapezoidal_clampedBeamGreen3Star_zero_sub`,
  `ODE.compositeTrapezoidal_clampedBeamGreen3Star_quarter_sub`.

## References

* Dang Quang A, Nguyen Thanh Huong, Dang Quang Long, *Existence results and numerical solution
  of fully fourth order nonlinear functional differential equations*, arXiv:2208.05685 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace ODE

/-! ### 1. General Lipschitz and Arbitrary-Split Composite Trapezoidal Bounds -/

section SplitTrapezoidal

private lemma continuousOn_of_lipschitzOn {f : ℝ → ℝ} {a b L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|) : ContinuousOn f (Icc a b) := by
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |f y - f x| ≤ L * |y - x| := hf y hy x hx
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul' (by linarith) hdist (abs_nonneg _) (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma abs_integral_sub_trapezoidalRule_le_of_lipschitz {f : ℝ → ℝ} {u v L : ℝ}
    (huv : u ≤ v) (hL : 0 ≤ L) (hf : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, |f x - f y| ≤ L * |x - y|) :
    |(∫ s in u..v, f s) - intervalIntegral.trapezoidalRule f u v| ≤ L * (v - u) ^ 2 / 2 := by
  have hf_cont := continuousOn_of_lipschitzOn hL hf
  have hf_int := hf_cont.intervalIntegrable_of_Icc (μ := volume) huv
  have hdiff : (∫ s in u..v, f s) - intervalIntegral.trapezoidalRule f u v =
      (1 / 2 : ℝ) * ∫ s in u..v, ((f s - f u) + (f s - f v)) := by
    rw [intervalIntegral.trapezoidalRule_def, show (fun s ↦ (f s - f u) + (f s - f v)) =
        fun s ↦ 2 * f s - (f u + f v) from funext fun _ ↦ by ring,
      intervalIntegral.integral_sub (hf_int.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hmono : |∫ s in u..v, ((f s - f u) + (f s - f v))| ≤ ∫ _s in u..v, L * (v - u) := by
    refine (intervalIntegral.abs_integral_le_integral_abs huv).trans
      (intervalIntegral.integral_mono_on huv (((hf_cont.sub continuousOn_const).add
        (hf_cont.sub continuousOn_const)).abs.intervalIntegrable_of_Icc (μ := volume) huv)
        intervalIntegrable_const fun s hs ↦ (abs_add_le _ _).trans ?_)
    have h1 := hf s hs u (left_mem_Icc.mpr huv); have h2 := hf s hs v (right_mem_Icc.mpr huv)
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at h1
    rw [abs_sub_comm s v, abs_of_nonneg (sub_nonneg.mpr hs.2)] at h2; linarith
  rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |∫ s in u..v, ((f s - f u) + (f s - f v))|
      ≤ (1 / 2 : ℝ) * ∫ _s in u..v, L * (v - u) := mul_le_mul_of_nonneg_left hmono (by norm_num)
    _ = L * (v - u) ^ 2 / 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma abs_integral_sub_trapezoidalRule_le_of_bounds {f : ℝ → ℝ} {u v M : ℝ}
    (huv : u ≤ v) (hf : IntervalIntegrable f volume u v) (hM : ∀ s ∈ Icc u v, |f s| ≤ M) :
    |(∫ s in u..v, f s) - intervalIntegral.trapezoidalRule f u v| ≤ 2 * M * (v - u) := by
  have hI : |∫ s in u..v, f s| ≤ M * (v - u) :=
    (intervalIntegral.abs_integral_le_integral_abs huv).trans
      ((intervalIntegral.integral_mono_on huv hf.abs intervalIntegrable_const hM).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring))
  have hT : |intervalIntegral.trapezoidalRule f u v| ≤ M * (v - u) := by
    rw [intervalIntegral.trapezoidalRule_def, abs_mul,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr huv) zero_le_two)]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
      (hM u (left_mem_Icc.mpr huv)) (hM v (right_mem_Icc.mpr huv))))
      (div_nonneg (sub_nonneg.mpr huv) zero_le_two)).trans_eq (by ring)
  exact (abs_sub _ _).trans (by linarith)

private lemma lipschitz_on_Icc_of_hasDerivAt {g g' : ℝ → ℝ} {u v L : ℝ}
    (hg : ∀ s ∈ Icc u v, HasDerivAt g (g' s) s) (hLg : ∀ s ∈ Icc u v, |g' s| ≤ L) :
    ∀ s₁ ∈ Icc u v, ∀ s₂ ∈ Icc u v, |g s₁ - g s₂| ≤ L * |s₁ - s₂| := by
  have hle : ∀ s₁ s₂ : ℝ, s₁ ∈ Icc u v → s₂ ∈ Icc u v → s₁ ≤ s₂ →
      |g s₁ - g s₂| ≤ L * (s₂ - s₁) := fun s₁ s₂ hs₁ hs₂ h12 ↦ by
    have hsub := Icc_subset_Icc hs₁.1 hs₂.2
    simpa only [Real.norm_eq_abs, abs_sub_comm] using
      norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (f' := g')
        (fun s hs ↦ (hg s (hsub hs)).hasDerivWithinAt)
        (fun s hs ↦ by simpa only [Real.norm_eq_abs] using hLg s (hsub (Ico_subset_Icc_self hs)))
        s₂ (right_mem_Icc.mpr h12)
  intro s₁ hs₁ s₂ hs₂
  rcases le_total s₁ s₂ with h12 | h21
  · rw [abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr h12)]; exact hle s₁ s₂ hs₁ hs₂ h12
  · rw [abs_sub_comm (g s₁) (g s₂), abs_of_nonneg (sub_nonneg.mpr h21)]
    exact hle s₂ s₁ hs₂ hs₁ h21

private lemma lipschitz_on_Icc_of_split {f fL fL' fR fR' : ℝ → ℝ} {a b x L : ℝ}
    (hx : x ∈ Icc a b) (hEqL : EqOn f fL (Icc a x)) (hfL : ∀ s ∈ Icc a x, HasDerivAt fL (fL' s) s)
    (hLL : ∀ s ∈ Icc a x, |fL' s| ≤ L) (hEqR : EqOn f fR (Icc x b))
    (hfR : ∀ s ∈ Icc x b, HasDerivAt fR (fR' s) s) (hLR : ∀ s ∈ Icc x b, |fR' s| ≤ L) :
    ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, |f s₁ - f s₂| ≤ L * |s₁ - s₂| := by
  have hL_f : ∀ s₁ ∈ Icc a x, ∀ s₂ ∈ Icc a x, |f s₁ - f s₂| ≤ L * |s₁ - s₂| := fun s₁ h₁ s₂ h₂ ↦
    by rw [hEqL h₁, hEqL h₂]; exact lipschitz_on_Icc_of_hasDerivAt hfL hLL s₁ h₁ s₂ h₂
  have hR_f : ∀ s₁ ∈ Icc x b, ∀ s₂ ∈ Icc x b, |f s₁ - f s₂| ≤ L * |s₁ - s₂| := fun s₁ h₁ s₂ h₂ ↦
    by rw [hEqR h₁, hEqR h₂]; exact lipschitz_on_Icc_of_hasDerivAt hfR hLR s₁ h₁ s₂ h₂
  have hcross : ∀ u v : ℝ, u ∈ Icc a x → v ∈ Icc x b → |f u - f v| ≤ L * (v - u) :=
    fun u v hu hv ↦ by
      have h1 := hL_f u hu x (right_mem_Icc.mpr hx.1)
      have h2 := hR_f x (left_mem_Icc.mpr hx.2) v hv
      rw [abs_sub_comm u x, abs_of_nonneg (sub_nonneg.mpr hu.2)] at h1
      rw [abs_sub_comm x v, abs_of_nonneg (sub_nonneg.mpr hv.1)] at h2
      exact (show |f u - f v| = |(f u - f x) + (f x - f v)| by ring_nf).trans_le
        ((abs_add_le _ _).trans (by linarith))
  intro s₁ hs₁ s₂ hs₂
  rcases le_total s₁ x with h1L | h1R <;> rcases le_total s₂ x with h2L | h2R
  · exact hL_f s₁ ⟨hs₁.1, h1L⟩ s₂ ⟨hs₂.1, h2L⟩
  · rw [abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr (h1L.trans h2R))]
    exact hcross s₁ s₂ ⟨hs₁.1, h1L⟩ ⟨h2R, hs₂.2⟩
  · rw [abs_sub_comm (f s₁) (f s₂), abs_of_nonneg (sub_nonneg.mpr (h2L.trans h1R))]
    exact hcross s₂ s₁ ⟨hs₂.1, h2L⟩ ⟨h1R, hs₁.2⟩
  · exact hR_f s₁ ⟨h1R, hs₁.2⟩ s₂ ⟨h2R, hs₂.2⟩

private lemma trapezoidalNode_strictMono {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {j k : ℕ} (hjk : j < k) :
    intervalIntegral.trapezoidalNode a b N j < intervalIntegral.trapezoidalNode a b N k := by
  rw [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalNode_def]
  exact add_lt_add_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hjk) (intervalIntegral.trapezoidalStep_pos hab hN)) a

private lemma abs_integral_sub_compositeTrapezoidal_le_sum {f : ℝ → ℝ} {a b : ℝ} {N : ℕ}
    (hab : a ≤ b) (hN : 0 < N) (hf : IntervalIntegrable f volume a b) :
    |(∫ s in a..b, f s) - intervalIntegral.compositeTrapezoidal f a b N| ≤
      ∑ k ∈ Finset.range N,
        |(∫ s in intervalIntegral.trapezoidalNode a b N k..
            intervalIntegral.trapezoidalNode a b N (k + 1), f s) -
          intervalIntegral.trapezoidalRule f (intervalIntegral.trapezoidalNode a b N k)
            (intervalIntegral.trapezoidalNode a b N (k + 1))| := by
  let t := intervalIntegral.trapezoidalNode a b N
  have h0 := intervalIntegral.sum_integral_adjacent_intervals (a := t) (n := N) (f := f) fun k hk ↦
    hf.mono_set (by
      rw [uIcc_of_le (intervalIntegral.trapezoidalNode_mono hab N (Nat.le_succ k)), uIcc_of_le hab]
      exact Icc_subset_Icc (intervalIntegral.trapezoidalNode_mem_Icc hab hN.ne' hk.le).1
        (intervalIntegral.trapezoidalNode_mem_Icc hab hN.ne' hk).2)
  rw [show t 0 = a from intervalIntegral.trapezoidalNode_zero a b N,
    show t N = b from intervalIntegral.trapezoidalNode_self a b hN.ne'] at h0
  rw [← h0, intervalIntegral.compositeTrapezoidal_def, ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

private lemma sum_filter_panel_le {p : ℕ → Prop} [DecidablePred p] {err : ℕ → ℝ}
    {N m : ℕ} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hcard : ((Finset.range N).filter p).card ≤ m)
    (h1 : ∀ k ∈ Finset.range N, p k → err k ≤ C₁)
    (h2 : ∀ k ∈ Finset.range N, ¬p k → err k ≤ C₂) :
    ∑ k ∈ Finset.range N, err k ≤ (m : ℝ) * C₁ + (N : ℝ) * C₂ := by
  have hS1 : ∑ k ∈ (Finset.range N).filter p, err k ≤ (m : ℝ) * C₁ :=
    (Finset.sum_le_sum fun k hk ↦ h1 k (Finset.mem_filter.mp hk).1
      (Finset.mem_filter.mp hk).2).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hC₁)
  have hS2 : ∑ k ∈ (Finset.range N).filter (fun k ↦ ¬p k), err k ≤ (N : ℝ) * C₂ :=
    (Finset.sum_le_sum fun k hk ↦ h2 k (Finset.mem_filter.mp hk).1
      (Finset.mem_filter.mp hk).2).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (Finset.card_range N).le)) hC₂)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) p err]; exact add_le_add hS1 hS2

/-- **Lipschitz composite trapezoidal error bound**: if `a ≤ b`, `0 < N`, `0 ≤ L`, and `f` is
`L`-Lipschitz on `[a, b]`, then
`|(∫ s in a..b, f s) - compositeTrapezoidal f a b N| ≤ L * (b - a) ^ 2 / (2 * N)`. -/
theorem abs_integral_sub_compositeTrapezoidal_le_of_lipschitz {f : ℝ → ℝ} {a b L : ℝ} {N : ℕ}
    (hab : a ≤ b) (hN : 0 < N) (hL : 0 ≤ L)
    (hf : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|) :
    |(∫ s in a..b, f s) - intervalIntegral.compositeTrapezoidal f a b N| ≤
      L * (b - a) ^ 2 / (2 * (N : ℝ)) := by
  let t := intervalIntegral.trapezoidalNode a b N
  have hn_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine (abs_integral_sub_compositeTrapezoidal_le_sum hab hN
    ((continuousOn_of_lipschitzOn hL hf).intervalIntegrable_of_Icc hab)).trans
    ((Finset.sum_le_sum (g := fun _ ↦ L * intervalIntegral.trapezoidalStep a b N ^ 2 / 2)
      fun k hk ↦ ?_).trans_eq (by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          intervalIntegral.trapezoidalStep_def]; field_simp))
  have hk_lt := Finset.mem_range.mp hk
  have hsub : Icc (t k) (t (k + 1)) ⊆ Icc a b := Icc_subset_Icc
    (intervalIntegral.trapezoidalNode_mem_Icc hab hN.ne' hk_lt.le).1
    (intervalIntegral.trapezoidalNode_mem_Icc hab hN.ne' hk_lt).2
  simpa only [intervalIntegral.trapezoidalNode_succ_sub] using
    abs_integral_sub_trapezoidalRule_le_of_lipschitz
      (intervalIntegral.trapezoidalNode_mono hab N (Nat.le_succ k)) hL
      fun u hu v hv ↦ hf u (hsub hu) v (hsub hv)

/-- **Arbitrary-split piecewise-$C^2$ composite trapezoidal error bound**: for an arbitrary
breakpoint `x ∈ [a, b]` separating `C^2` pieces `fL` on `[a, x]` and `fR` on `[x, b]` with
first-derivative bound `L` and second-derivative bound `M`, at most one panel straddles `x`
(contributing `L * h^2 / 2`), and the remaining panels contribute `M * h^3 / 12`, giving
`|(∫ s in a..b, f s) - compositeTrapezoidal f a b N| ≤ (M * (b - a)^3 + 6 * L * (b - a)^2) /
(12 * N^2)`. -/
theorem abs_integral_sub_compositeTrapezoidal_le_of_split_any
    {f fL fL' fL'' fR fR' fR'' : ℝ → ℝ} {a b x M L : ℝ} {N : ℕ}
    (hab : a ≤ b) (hN : 0 < N) (hx : x ∈ Icc a b) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hEqL : EqOn f fL (Icc a x)) (hfL : ∀ s ∈ Icc a x, HasDerivAt fL (fL' s) s)
    (hfL' : ∀ s ∈ Icc a x, HasDerivAt fL' (fL'' s) s) (hfL'' : IntervalIntegrable fL'' volume a x)
    (hLL : ∀ s ∈ Icc a x, |fL' s| ≤ L) (hML : ∀ s ∈ Icc a x, |fL'' s| ≤ M)
    (hEqR : EqOn f fR (Icc x b)) (hfR : ∀ s ∈ Icc x b, HasDerivAt fR (fR' s) s)
    (hfR' : ∀ s ∈ Icc x b, HasDerivAt fR' (fR'' s) s) (hfR'' : IntervalIntegrable fR'' volume x b)
    (hLR : ∀ s ∈ Icc x b, |fR' s| ≤ L) (hMR : ∀ s ∈ Icc x b, |fR'' s| ≤ M) :
    |(∫ s in a..b, f s) - intervalIntegral.compositeTrapezoidal f a b N| ≤
      (M * (b - a) ^ 3 + 6 * L * (b - a) ^ 2) / (12 * (N : ℝ) ^ 2) := by
  classical
  let t := intervalIntegral.trapezoidalNode a b N; let h := intervalIntegral.trapezoidalStep a b N
  have hLip := lipschitz_on_Icc_of_split hx hEqL hfL hLL hEqR hfR hLR
  have hf_int := (continuousOn_of_lipschitzOn hL hLip).intervalIntegrable_of_Icc (μ := volume) hab
  let p : ℕ → Prop := fun k ↦ t k < x ∧ x < t (k + 1)
  let err : ℕ → ℝ := fun k ↦ |(∫ s in t k..t (k + 1), f s) -
    intervalIntegral.trapezoidalRule f (t k) (t (k + 1))|
  have hcard : ((Finset.range N).filter p).card ≤ 1 := Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ by
    rcases (Finset.mem_filter.mp hk₁).2 with ⟨hk₁L, hk₁R⟩
    rcases (Finset.mem_filter.mp hk₂).2 with ⟨hk₂L, hk₂R⟩
    by_contra hne; rcases lt_or_gt_of_ne hne with h12 | h21
    · exact absurd (hk₁R.trans_le (intervalIntegral.trapezoidalNode_mono hab N h12))
        (not_lt.mpr hk₂L.le)
    · exact absurd (hk₂R.trans_le (intervalIntegral.trapezoidalNode_mono hab N h21))
        (not_lt.mpr hk₁L.le)
  have h1 : ∀ k ∈ Finset.range N, p k → err k ≤ L * h ^ 2 / 2 := fun k hk _ ↦ by
    have hk_lt := Finset.mem_range.mp hk
    have hsub : Icc (t k) (t (k + 1)) ⊆ Icc a b := Icc_subset_Icc
      (intervalIntegral.trapezoidalNode_mem_Icc hab hN.ne' hk_lt.le).1
      (intervalIntegral.trapezoidalNode_mem_Icc hab hN.ne' hk_lt).2
    simpa only [err, h, intervalIntegral.trapezoidalNode_succ_sub] using
      abs_integral_sub_trapezoidalRule_le_of_lipschitz
        (intervalIntegral.trapezoidalNode_mono hab N (Nat.le_succ k)) hL
        fun u hu v hv ↦ hLip u (hsub hu) v (hsub hv)
  have h2 : ∀ k ∈ Finset.range N, ¬p k → err k ≤ M * h ^ 3 / 12 := fun k hk hnp ↦ by
    have hk_lt := Finset.mem_range.mp hk
    have hle := intervalIntegral.trapezoidalNode_mono hab N (Nat.le_succ k)
    have hpiece : ∀ {u v : ℝ} {g g' g'' : ℝ → ℝ}, u ≤ v → Icc (t k) (t (k + 1)) ⊆ Icc u v →
        EqOn f g (Icc u v) → (∀ s ∈ Icc u v, HasDerivAt g (g' s) s) →
        (∀ s ∈ Icc u v, HasDerivAt g' (g'' s) s) → IntervalIntegrable g'' volume u v →
        (∀ s ∈ Icc u v, |g'' s| ≤ M) → err k ≤ M * h ^ 3 / 12 :=
      fun {u v g g' g''} huv hsub hEq hg hg' hg'' hMg ↦ by
        have htrap : intervalIntegral.trapezoidalRule f (t k) (t (k + 1)) =
            intervalIntegral.trapezoidalRule g (t k) (t (k + 1)) := by
          rw [intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalRule_def,
            hEq (hsub (left_mem_Icc.mpr hle)), hEq (hsub (right_mem_Icc.mpr hle))]
        dsimp only [err]; rw [intervalIntegral.integral_congr (a := t k) (b := t (k + 1))
          (μ := volume) (fun _ hs ↦ hEq (hsub (uIcc_of_le hle ▸ hs))), htrap,
          show h = intervalIntegral.trapezoidalStep a b N from rfl,
          ← intervalIntegral.trapezoidalNode_succ_sub a b N k]
        exact intervalIntegral.abs_integral_sub_trapezoidalRule_le hle (fun s hs ↦ hg s (hsub hs))
          (fun s hs ↦ hg' s (hsub hs)) (hg''.mono_set (by
            rw [uIcc_of_le hle, uIcc_of_le huv]; exact hsub)) (fun s hs ↦ hMg s (hsub hs))
    rcases le_or_gt (t (k + 1)) x with hle_x | hgt_x
    · exact hpiece hx.1 (Icc_subset_Icc
        (intervalIntegral.trapezoidalNode_mem_Icc hab hN.ne' hk_lt.le).1 hle_x)
        hEqL hfL hfL' hfL'' hML
    · exact hpiece hx.2 (Icc_subset_Icc (le_of_not_gt fun hlt ↦ hnp ⟨hlt, hgt_x⟩)
        (intervalIntegral.trapezoidalNode_mem_Icc hab hN.ne' hk_lt).2)
        hEqR hfR hfR' hfR'' hMR
  have hh_nn : 0 ≤ h := intervalIntegral.trapezoidalStep_nonneg hab N
  have hn_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine (abs_integral_sub_compositeTrapezoidal_le_sum hab hN hf_int).trans
    ((sum_filter_panel_le (by positivity) (by positivity) hcard h1 h2).trans_eq ?_)
  dsimp only [h]; rw [intervalIntegral.trapezoidalStep_def]; field_simp; ring

end SplitTrapezoidal

/-! ### 2. Smooth-Branch $s$-Derivative Bounds and Kernel Lipschitz Bounds -/

section BranchAndLipschitz

private lemma hasDerivAt_poly3 {f : ℝ → ℝ} {f' : ℝ} (a₀ a₁ a₂ a₃ s : ℝ)
    (hf : ∀ t, f t = a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3)
    (hf' : f' = a₁ + 2 * a₂ * s + 3 * a₃ * s ^ 2) : HasDerivAt f f' s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a₁ * t) a₁ s :=
    ((hasDerivAt_const s a₁).fun_mul (hasDerivAt_id s)).congr_deriv (by ring)
  convert (((hasDerivAt_const s a₀).fun_add h1).fun_add
    ((hasDerivAt_const s a₂).fun_mul (hasDerivAt_pow 2 s))).fun_add
    ((hasDerivAt_const s a₃).fun_mul (hasDerivAt_pow 3 s)) using 1
  · exact funext hf
  · rw [hf']; ring

private lemma reflect_hasDerivAt {p p' p'' q q' q'' : ℝ → ℝ} (ε : ℝ)
    (hp : ∀ s, HasDerivAt p (p' s) s) (hp' : ∀ s, HasDerivAt p' (p'' s) s)
    (hq : ∀ u, q u = ε * p (1 - u)) (hq' : ∀ u, q' u = -(ε * p' (1 - u)))
    (hq'' : ∀ u, q'' u = ε * p'' (1 - u)) (s : ℝ) :
    HasDerivAt q (q' s) s ∧ HasDerivAt q' (q'' s) s := by
  have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s :=
    ((hasDerivAt_const s 1).sub (hasDerivAt_id s)).congr_deriv (by ring)
  rw [show q = fun u ↦ ε * p (1 - u) from funext hq,
    show q' = fun u ↦ -(ε * p' (1 - u)) from funext hq', hq'' s]
  exact ⟨(((hp (1 - s)).comp s hsub).const_mul ε).congr_deriv (by ring),
    ((((hp' (1 - s)).comp s hsub).const_mul ε).neg).congr_deriv (by ring)⟩

private noncomputable def p0 (t s : ℝ) :=
  (1 / 6 : ℝ) * (s ^ 2 * (1 - t) ^ 2 * (3 * t - s - 2 * t * s))
private noncomputable def p0' (t s : ℝ) := (1 / 2 : ℝ) * (1 - t) ^ 2 * s * (2 * t - (1 + 2 * t) * s)
private noncomputable def p0'' (t s : ℝ) : ℝ := (1 - t) ^ 2 * (t - (1 + 2 * t) * s)
private noncomputable def q0 (t s : ℝ) : ℝ := p0 (1 - t) (1 - s)
private noncomputable def q0' (t s : ℝ) : ℝ := -p0' (1 - t) (1 - s)
private noncomputable def q0'' (t s : ℝ) : ℝ := p0'' (1 - t) (1 - s)
private noncomputable def p1 (t s : ℝ) := (1 / 2 : ℝ) * (s ^ 2 * (1 - t) * (1 - 3 * t + 2 * t * s))
private noncomputable def p1' (t s : ℝ) : ℝ := (1 - t) * s * (1 - 3 * t + 3 * t * s)
private noncomputable def p1'' (t s : ℝ) : ℝ := (1 - t) * (1 - 3 * t + 6 * t * s)
private noncomputable def q1 (t s : ℝ) : ℝ := -p1 (1 - t) (1 - s)
private noncomputable def q1' (t s : ℝ) : ℝ := p1' (1 - t) (1 - s)
private noncomputable def q1'' (t s : ℝ) : ℝ := -p1'' (1 - t) (1 - s)
private noncomputable def p2 (t s : ℝ) : ℝ := s ^ 2 * (3 * t - 2 + s * (1 - 2 * t))
private noncomputable def p2' (t s : ℝ) : ℝ := 2 * (3 * t - 2) * s + 3 * (1 - 2 * t) * s ^ 2
private noncomputable def p2'' (t s : ℝ) : ℝ := 2 * (3 * t - 2) + 6 * (1 - 2 * t) * s
private noncomputable def q2 (t s : ℝ) : ℝ := p2 (1 - t) (1 - s)
private noncomputable def q2' (t s : ℝ) : ℝ := -p2' (1 - t) (1 - s)
private noncomputable def q2'' (t s : ℝ) : ℝ := p2'' (1 - t) (1 - s)
private noncomputable def p3 (_t s : ℝ) : ℝ := s ^ 2 * (3 - 2 * s)
private noncomputable def p3' (_t s : ℝ) : ℝ := 6 * s * (1 - s)
private noncomputable def p3'' (_t s : ℝ) : ℝ := 6 * (1 - 2 * s)
private noncomputable def q3 (t s : ℝ) : ℝ := -p3 (1 - t) (1 - s)
private noncomputable def q3' (t s : ℝ) : ℝ := p3' (1 - t) (1 - s)
private noncomputable def q3'' (t s : ℝ) : ℝ := -p3'' (1 - t) (1 - s)

private lemma p0_deriv t s : HasDerivAt (p0 t) (p0' t s) s ∧ HasDerivAt (p0' t) (p0'' t s) s :=
  ⟨hasDerivAt_poly3 0 0 ((1 - t) ^ 2 * t / 2) (-((1 - t) ^ 2 * (1 + 2 * t) / 6)) s
    (fun _ ↦ by dsimp only [p0]; ring) (by dsimp only [p0']; ring),
   hasDerivAt_poly3 0 ((1 - t) ^ 2 * t) (-((1 - t) ^ 2 * (1 + 2 * t) / 2)) 0 s
    (fun _ ↦ by dsimp only [p0']; ring) (by dsimp only [p0'']; ring)⟩
private lemma q0_deriv t s : HasDerivAt (q0 t) (q0' t s) s ∧ HasDerivAt (q0' t) (q0'' t s) s :=
  reflect_hasDerivAt 1 (fun u ↦ (p0_deriv (1 - t) u).1) (fun u ↦ (p0_deriv (1 - t) u).2)
    (fun _ ↦ by dsimp only [q0]; ring) (fun _ ↦ by dsimp only [q0']; ring)
    (fun _ ↦ by dsimp only [q0'']; ring) s
private lemma p1_deriv t s : HasDerivAt (p1 t) (p1' t s) s ∧ HasDerivAt (p1' t) (p1'' t s) s :=
  ⟨hasDerivAt_poly3 0 0 ((1 - t) * (1 - 3 * t) / 2) ((1 - t) * t) s
    (fun _ ↦ by dsimp only [p1]; ring) (by dsimp only [p1']; ring),
   hasDerivAt_poly3 0 ((1 - t) * (1 - 3 * t)) (3 * (1 - t) * t) 0 s
    (fun _ ↦ by dsimp only [p1']; ring) (by dsimp only [p1'']; ring)⟩
private lemma q1_deriv t s : HasDerivAt (q1 t) (q1' t s) s ∧ HasDerivAt (q1' t) (q1'' t s) s :=
  reflect_hasDerivAt (-1) (fun u ↦ (p1_deriv (1 - t) u).1) (fun u ↦ (p1_deriv (1 - t) u).2)
    (fun _ ↦ by dsimp only [q1]; ring) (fun _ ↦ by dsimp only [q1']; ring)
    (fun _ ↦ by dsimp only [q1'']; ring) s
private lemma p2_deriv t s : HasDerivAt (p2 t) (p2' t s) s ∧ HasDerivAt (p2' t) (p2'' t s) s :=
  ⟨hasDerivAt_poly3 0 0 (3 * t - 2) (1 - 2 * t) s
    (fun _ ↦ by dsimp only [p2]; ring) (by dsimp only [p2']; ring),
   hasDerivAt_poly3 0 (2 * (3 * t - 2)) (3 * (1 - 2 * t)) 0 s
    (fun _ ↦ by dsimp only [p2']; ring) (by dsimp only [p2'']; ring)⟩
private lemma q2_deriv t s : HasDerivAt (q2 t) (q2' t s) s ∧ HasDerivAt (q2' t) (q2'' t s) s :=
  reflect_hasDerivAt 1 (fun u ↦ (p2_deriv (1 - t) u).1) (fun u ↦ (p2_deriv (1 - t) u).2)
    (fun _ ↦ by dsimp only [q2]; ring) (fun _ ↦ by dsimp only [q2']; ring)
    (fun _ ↦ by dsimp only [q2'']; ring) s
private lemma p3_deriv t s : HasDerivAt (p3 t) (p3' t s) s ∧ HasDerivAt (p3' t) (p3'' t s) s :=
  ⟨hasDerivAt_poly3 0 0 3 (-2) s (fun _ ↦ by dsimp only [p3]; ring) (by dsimp only [p3']; ring),
   hasDerivAt_poly3 0 6 (-6) 0 s (fun _ ↦ by dsimp only [p3']; ring) (by dsimp only [p3'']; ring)⟩
private lemma q3_deriv t s : HasDerivAt (q3 t) (q3' t s) s ∧ HasDerivAt (q3' t) (q3'' t s) s :=
  reflect_hasDerivAt (-1) (fun u ↦ (p3_deriv (1 - t) u).1) (fun u ↦ (p3_deriv (1 - t) u).2)
    (fun _ ↦ by dsimp only [q3]; ring) (fun _ ↦ by dsimp only [q3']; ring)
    (fun _ ↦ by dsimp only [q3'']; ring) s

private lemma p0_bounds {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) t) :
    |p0 t s| ≤ 1 / 192 ∧ |p0' t s| ≤ 1 / 32 ∧ |p0'' t s| ≤ 4 / 27 := by
  have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
  have : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have htq : t ^ 2 * (1 - t) ^ 2 ≤ 1 / 16 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have h0 : |p0 t s| ≤ 1 / 192 := by
    have hnn := clampedBeamGreen0_nonneg ht hs01; have hle := clampedBeamGreen0_le_inv192 ht hs01
    rw [clampedBeamGreen0_of_le hs.2] at hnn hle; dsimp only [p0]; rwa [abs_of_nonneg hnn]
  have h1 : |p0' t s| ≤ 1 / 32 := by
    dsimp only [p0']; rw [abs_le]
    rcases le_or_gt 0 (2 * t - (1 + 2 * t) * s) with hpos | hneg
    · have hquad := sq_nonneg (2 * t - 2 * (1 + 2 * t) * s)
      have hmid : (1 + 2 * t) * ((1 / 2 : ℝ) * (1 - t) ^ 2 * s * (2 * t - (1 + 2 * t) * s)) ≤
          (1 + 2 * t) * (1 / 32) := by
        have h1 := mul_le_mul_of_nonneg_left (by nlinarith :
          4 * (1 + 2 * t) * s * (2 * t - (1 + 2 * t) * s) ≤ 4 * t ^ 2)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) (sq_nonneg (1 - t)))
        linarith [htq, ht.1]
      exact ⟨by nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (sq_nonneg (1 - t))) hs.1, hpos], le_of_mul_le_mul_left hmid (by linarith [ht.1])⟩
    · have h2t1 : 0 ≤ 2 * t - 1 := by nlinarith [ht.1, hs.2]
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hs.2
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (1 - t))))
        (by nlinarith [ht.1, hs.2] : (1 + 2 * t) * s - 2 * t ≤ t * (2 * t - 1))
        (by linarith) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) ht.1)
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left htq (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (by linarith [ht.2] : 2 * t - 1 ≤ 1) h2t1 (by norm_num)
      have hup := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg (1 - t))) hs.1) hneg.le
      exact ⟨by linarith, by linarith⟩
  have h2 : |p0'' t s| ≤ 4 / 27 := by
    dsimp only [p0'']; rw [abs_le]
    have ht_lo : -(2 * t ^ 2) ≤ t - (1 + 2 * t) * s := by nlinarith [ht.1, hs.2]
    have ht_hi : t - (1 + 2 * t) * s ≤ t := by nlinarith [ht.1, hs.1]
    have : 4 - 27 * (t * (1 - t) ^ 2) = (1 - 3 * t) ^ 2 * (4 - 3 * t) := by ring
    have hsq := sq_nonneg (1 - t)
    have hup : t * (1 - t) ^ 2 ≤ 4 / 27 :=
      by nlinarith [mul_nonneg (sq_nonneg (1 - 3 * t)) (by linarith [ht.2] : 0 ≤ 4 - 3 * t)]
    exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨h0, h1, h2⟩

private lemma p1_bounds {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) t) :
    |p1 t s| ≤ 1 / 24 ∧ |p1' t s| ≤ 1 / 12 ∧ |p1'' t s| ≤ 1 := by
  have h13 : (1 - t) * (3 * t - 1) ≤ 1 / 3 := by nlinarith [sq_nonneg (t - 2 / 3)]
  have h0 : |p1 t s| ≤ 1 / 24 := by
    dsimp only [p1]; rw [abs_le]
    rcases le_or_gt 0 (1 - 3 * t + 2 * t * s) with hpos | hneg
    · have : 1 - 3 * t + 2 * t ^ 2 = (1 - t) * (1 - 2 * t) := by ring
      have hlin : 1 - 3 * t + 2 * t * s ≤ (1 - t) * (1 - 2 * t) := by nlinarith [ht.1, hs.2]
      have hup : (1 / 2 : ℝ) * (s ^ 2 * (1 - t) * (1 - 3 * t + 2 * t * s)) ≤ 1 / 24 := by
        rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · simp
        · have h12t : 0 ≤ 1 - 2 * t :=
            le_of_not_gt fun _ ↦ by nlinarith [sub_pos.mpr ht1, hlin, hpos]
          have : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
          have htq : t ^ 2 * (1 - t) ^ 2 ≤ 1 / 16 :=
            by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
          have hstep :=
            mul_le_mul_of_nonneg_left hlin (mul_nonneg (sq_nonneg s) (sub_nonneg.mpr ht.2))
          nlinarith [mul_le_mul_of_nonneg_right (by nlinarith [hs.1, hs.2] : s ^ 2 ≤ t ^ 2)
              (mul_nonneg (sq_nonneg (1 - t)) h12t),
            mul_le_mul htq (by linarith [ht.1] : 1 - 2 * t ≤ 1) h12t (by norm_num)]
      exact ⟨by nlinarith [mul_nonneg (mul_nonneg (sq_nonneg s) (sub_nonneg.mpr ht.2)) hpos], hup⟩
    · have h31 : 0 < 3 * t - 1 := by nlinarith [hs.1, ht.1]
      have : (3 * t - 1) ^ 3 - 27 * (t * s) ^ 2 * (3 * t - 1 - 2 * t * s) =
          (3 * t - 1 - 3 * t * s) ^ 2 * (3 * t - 1 + 6 * t * s) := by ring
      have hamgm : 27 * (t * s) ^ 2 * (3 * t - 1 - 2 * t * s) ≤ (3 * t - 1) ^ 3 := by
        nlinarith [sq_nonneg (3 * t - 1 - 3 * t * s), mul_nonneg ht.1 hs.1]
      have hcube : (3 * t - 1) ^ 3 ≤ (3 * t - 1) * (2 * t) ^ 2 := by
        rw [pow_succ']; exact mul_le_mul_of_nonneg_left (by nlinarith [h31, ht.2]) h31.le
      have hdiv : 27 * s ^ 2 * (3 * t - 1 - 2 * t * s) ≤ 4 * (3 * t - 1) :=
        le_of_mul_le_mul_left (by linarith : t ^ 2 * _ ≤ t ^ 2 * _) (sq_pos_of_pos (by linarith))
      have hmul : 27 * (1 - t) * s ^ 2 * (3 * t - 1 - 2 * t * s) ≤ 4 / 3 :=
        ((mul_le_mul_of_nonneg_left hdiv (sub_nonneg.mpr ht.2)).trans_eq' (by ring)).trans
          (by linarith)
      have hup := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (sq_nonneg s) (sub_nonneg.mpr ht.2)) hneg.le
      exact ⟨by linarith, by linarith⟩
  have h1 : |p1' t s| ≤ 1 / 12 := by
    dsimp only [p1']; rw [abs_le]
    rcases le_or_gt 0 (1 - 3 * t + 3 * t * s) with hpos | hneg
    · have h1 := mul_le_mul (by nlinarith [sub_nonneg.mpr ht.2, hs.2] : (1 - t) * s ≤ t * (1 - t))
        (by nlinarith [ht.1, hs.2] : 1 - 3 * t + 3 * t * s ≤ 1 - 3 * t * (1 - t)) hpos
        (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
      exact ⟨by nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hs.1) hpos],
        h1.trans (by nlinarith [sq_nonneg (t * (1 - t) - 1 / 6)])⟩
    · have h31 : 0 < 3 * t - 1 := by nlinarith [hs.1, ht.1]
      have hquad := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (3 * t - 1 - 6 * t * s)] :
        12 * t * s * (3 * t - 1 - 3 * t * s) ≤ (3 * t - 1) ^ 2) (sub_nonneg.mpr ht.2)
      have h2 := mul_le_mul h13 (by linarith [ht.2] : 3 * t - 1 ≤ 2 * t) h31.le (by norm_num)
      have hbd := le_of_mul_le_mul_left (by
        linarith : t * (12 * ((1 - t) * s * (3 * t - 1 - 3 * t * s))) ≤ t * (2 / 3)) (by linarith)
      have hup := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr ht.2) hs.1) hneg.le
      exact ⟨by linarith, by linarith⟩
  have h2 : |p1'' t s| ≤ 1 := by
    dsimp only [p1'']; rw [abs_le]; have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hlo := mul_le_mul_of_nonneg_left
      (by nlinarith [ht.1, hs.1] : 1 - 3 * t ≤ 1 - 3 * t + 6 * t * s) h1t
    have hup := mul_le_mul_of_nonneg_left
      (by nlinarith [ht.1, hs.2] : 1 - 3 * t + 6 * t * s ≤ 1 - 3 * t + 6 * t ^ 2) h1t
    have hpoly : 1 - (1 - t) * (1 - 3 * t + 6 * t ^ 2) = t * (6 * (t - 3 / 4) ^ 2 + 5 / 8) := by
      ring
    have hnn := mul_nonneg ht.1 (by positivity : 0 ≤ 6 * (t - 3 / 4) ^ 2 + 5 / 8)
    exact ⟨by linarith, by linarith⟩
  exact ⟨h0, h1, h2⟩

private lemma p2_bounds {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) t) :
    |p2 t s| ≤ 4 / 27 ∧ |p2' t s| ≤ 1 ∧ |p2'' t s| ≤ 4 := by
  have hs1 : s ≤ 1 := hs.2.trans ht.2
  have h0 : |p2 t s| ≤ 4 / 27 := by
    dsimp only [p2]; rw [abs_le]
    have h1 : s ^ 2 * (3 * t - 2 + s * (1 - 2 * t)) - s ^ 2 * (3 * s - 2 + s * (1 - 2 * s)) =
        (t - s) * s ^ 2 * (3 - 2 * s) := by ring
    have h2 : s ^ 2 * (3 * s - 2 + s * (1 - 2 * s)) = -(2 * (s * (1 - s)) ^ 2) := by ring
    have h3 : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    have h4 : s ^ 2 * (3 * 1 - 2 + s * (1 - 2 * 1)) - s ^ 2 * (3 * t - 2 + s * (1 - 2 * t)) =
        (1 - t) * s ^ 2 * (3 - 2 * s) := by ring
    have h5 : 4 - 27 * (s ^ 2 * (3 * 1 - 2 + s * (1 - 2 * 1))) =
        (3 * s - 2) ^ 2 * (1 + 3 * s) := by ring
    have hnn1 := mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg s)
    have hnn2 := mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg s)
    have hss := mul_nonneg hs.1 (sub_nonneg.mpr hs1)
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (3 * s - 2), hs.1]⟩
  have h1 : |p2' t s| ≤ 1 := by
    dsimp only [p2']; rw [abs_le]
    have hL : (2 * (3 * t - 2) * s + 3 * (1 - 2 * t) * s ^ 2) -
        (2 * (3 * s - 2) * s + 3 * (1 - 2 * s) * s ^ 2) = 6 * (t - s) * s * (1 - s) := by ring
    have hR : (2 * (3 * 1 - 2) * s + 3 * (1 - 2 * 1) * s ^ 2) -
        (2 * (3 * t - 2) * s + 3 * (1 - 2 * t) * s ^ 2) = 6 * (1 - t) * s * (1 - s) := by ring
    have hS : 1 + (2 * (3 * s - 2) * s + 3 * (1 - 2 * s) * s ^ 2) =
        (1 - s) * (6 * (s - 1 / 4) ^ 2 + 5 / 8) := by ring
    have hnn1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hs.1) (sub_nonneg.mpr hs1)
    have hnn2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hs.1) (sub_nonneg.mpr hs1)
    exact ⟨by nlinarith [sub_nonneg.mpr hs1, sq_nonneg (s - 1 / 4)],
      by nlinarith [sq_nonneg (s - 1 / 3)]⟩
  have h2 : |p2'' t s| ≤ 4 := by
    dsimp only [p2'']; rw [abs_le]
    have hL : 2 * (3 * t - 2) + 6 * (1 - 2 * t) * t = -4 + 12 * (t * (1 - t)) := by ring
    have hlo : -4 ≤ 2 * (3 * t - 2) + 6 * (1 - 2 * t) * t :=
      by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    have hhi : 2 * (3 * t - 2) + 6 * (1 - 2 * t) * t ≤ 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    rcases le_or_gt 0 (1 - 2 * t) with hpos | hneg
    · exact ⟨by nlinarith [ht.1, hs.1], by nlinarith [hs.2]⟩
    · exact ⟨by nlinarith [hs.2], by nlinarith [ht.2, hs.1]⟩
  exact ⟨h0, h1, h2⟩

private lemma p3_bounds {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : |p3' t s| ≤ 3 / 2 ∧ |p3'' t s| ≤ 6 :=
  by dsimp only [p3', p3'']; rw [abs_le, abs_le]; exact
    ⟨⟨by nlinarith [hs.1, hs.2], by nlinarith [sq_nonneg (s - 1 / 2)]⟩,
     ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩⟩
private lemma q0_bounds {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc t 1) :
    |q0 t s| ≤ 1 / 192 ∧ |q0' t s| ≤ 1 / 32 ∧ |q0'' t s| ≤ 4 / 27 := by
  simpa only [q0, q0', q0'', abs_neg] using p0_bounds
    ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩ ⟨sub_nonneg.mpr hs.2, sub_le_sub_left hs.1 1⟩
private lemma q1_bounds {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc t 1) :
    |q1 t s| ≤ 1 / 24 ∧ |q1' t s| ≤ 1 / 12 ∧ |q1'' t s| ≤ 1 := by
  simpa only [q1, q1', q1'', abs_neg] using p1_bounds
    ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩ ⟨sub_nonneg.mpr hs.2, sub_le_sub_left hs.1 1⟩
private lemma q2_bounds {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc t 1) :
    |q2 t s| ≤ 4 / 27 ∧ |q2' t s| ≤ 1 ∧ |q2'' t s| ≤ 4 := by
  simpa only [q2, q2', q2'', abs_neg] using p2_bounds
    ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩ ⟨sub_nonneg.mpr hs.2, sub_le_sub_left hs.1 1⟩

private lemma q3_bounds {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |q3' t s| ≤ 3 / 2 ∧ |q3'' t s| ≤ 6 := by
  simpa only [q3', q3'', abs_neg] using
    p3_bounds (t := 1 - t) ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩

private lemma clampedBeamGreen0_eq_q0 {t s : ℝ} (h : t ≤ s) : clampedBeamGreen0 t s = q0 t s := by
  rw [clampedBeamGreen0_of_ge h]; dsimp only [q0, p0]; ring
private lemma clampedBeamGreen1_eq_q1 {t s : ℝ} (h : t ≤ s) : clampedBeamGreen1 t s = q1 t s := by
  rw [clampedBeamGreen1_of_ge h]; dsimp only [q1, p1]; ring
private lemma clampedBeamGreen2_eq_q2 {t s : ℝ} (h : t ≤ s) : clampedBeamGreen2 t s = q2 t s := by
  rw [clampedBeamGreen2_of_ge h]; dsimp only [q2, p2]; ring
private lemma clampedBeamGreen3_eq_q3 {t s : ℝ} (h : t ≤ s) : clampedBeamGreen3 t s = q3 t s := by
  rw [clampedBeamGreen3_of_ge h]; dsimp only [q3, p3]; ring
private lemma clampedBeamGreen3Star_eq_q3 {t s : ℝ} (h : t < s) :
    clampedBeamGreen3Star t s = q3 t s := by
  rw [clampedBeamGreen3Star_of_gt h]; dsimp only [q3, p3]; ring

/-- Uniform `1 / 32`-Lipschitz bound in `s` for `ODE.clampedBeamGreen0 x s` on `[0, 1]`. -/
theorem abs_clampedBeamGreen0_sub_le {x s₁ s₂ : ℝ} (hx : x ∈ Icc 0 1) (hs₁ : s₁ ∈ Icc 0 1)
    (hs₂ : s₂ ∈ Icc 0 1) :
    |clampedBeamGreen0 x s₁ - clampedBeamGreen0 x s₂| ≤ (1 / 32 : ℝ) * |s₁ - s₂| :=
  lipschitz_on_Icc_of_split hx (fun _ hs ↦ clampedBeamGreen0_of_le hs.2)
    (fun s _ ↦ (p0_deriv x s).1) (fun _ hs ↦ (p0_bounds hx hs).2.1)
    (fun _ hs ↦ clampedBeamGreen0_eq_q0 hs.1) (fun s _ ↦ (q0_deriv x s).1)
    (fun _ hs ↦ (q0_bounds hx hs).2.1) s₁ hs₁ s₂ hs₂

/-- Uniform `1 / 12`-Lipschitz bound in `s` for `ODE.clampedBeamGreen1 x s` on `[0, 1]`. -/
theorem abs_clampedBeamGreen1_sub_le {x s₁ s₂ : ℝ} (hx : x ∈ Icc 0 1) (hs₁ : s₁ ∈ Icc 0 1)
    (hs₂ : s₂ ∈ Icc 0 1) :
    |clampedBeamGreen1 x s₁ - clampedBeamGreen1 x s₂| ≤ (1 / 12 : ℝ) * |s₁ - s₂| :=
  lipschitz_on_Icc_of_split hx (fun _ hs ↦ clampedBeamGreen1_of_le hs.2)
    (fun s _ ↦ (p1_deriv x s).1) (fun _ hs ↦ (p1_bounds hx hs).2.1)
    (fun _ hs ↦ clampedBeamGreen1_eq_q1 hs.1) (fun s _ ↦ (q1_deriv x s).1)
    (fun _ hs ↦ (q1_bounds hx hs).2.1) s₁ hs₁ s₂ hs₂

/-- Uniform `1`-Lipschitz bound in `s` for `ODE.clampedBeamGreen2 x s` on `[0, 1]`. -/
theorem abs_clampedBeamGreen2_sub_le {x s₁ s₂ : ℝ} (hx : x ∈ Icc 0 1) (hs₁ : s₁ ∈ Icc 0 1)
    (hs₂ : s₂ ∈ Icc 0 1) : |clampedBeamGreen2 x s₁ - clampedBeamGreen2 x s₂| ≤ |s₁ - s₂| := by
  simpa only [one_mul] using lipschitz_on_Icc_of_split hx
    (fun _ hs ↦ clampedBeamGreen2_of_le hs.2) (fun s _ ↦ (p2_deriv x s).1)
    (fun _ hs ↦ (p2_bounds hx hs).2.1) (fun _ hs ↦ clampedBeamGreen2_eq_q2 hs.1)
    (fun s _ ↦ (q2_deriv x s).1) (fun _ hs ↦ (q2_bounds hx hs).2.1) s₁ hs₁ s₂ hs₂

end BranchAndLipschitz

/-! ### 3. Uniform Operator Quadrature Error Bounds -/

section OperatorQuadrature

private lemma hasDerivAt_paste_Icc {g g' p₀ p₀' p₁ p₁' : ℝ → ℝ}
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' s) (Icc 0 1) s)
    (hp₀ : ∀ s, HasDerivAt p₀ (p₀' s) s) (hp₁ : ∀ s, HasDerivAt p₁ (p₁' s) s)
    (h0 : p₀ 0 = g 0) (h0' : p₀' 0 = g' 0) (h1 : p₁ 1 = g 1) (h1' : p₁' 1 = g' 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ if t < 0 then p₀ t else if t ≤ 1 then g t else p₁ t) (g' s) s := by
  let G : ℝ → ℝ := fun t ↦ if t < 0 then p₀ t else if t ≤ 1 then g t else p₁ t
  have hM : EqOn G g (Icc 0 1) := fun _ ht ↦ by
    simp only [G, ite_eq_right (not_lt.mpr ht.1), ite_eq_left ht.2]
  have hL : EqOn G p₀ (Iic 0) := fun _ ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp only [G, lt_self_iff_false, ↓reduceIte, zero_le_one, h0]
    · simp only [G, ite_eq_left hlt]
  have hR : EqOn G p₁ (Ici 1) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp only [G, show ¬(1 : ℝ) < 0 by norm_num, ↓reduceIte, le_refl, h1]
    · simp only [G, ite_eq_right (by linarith : ¬t < 0), ite_eq_right (not_le.mpr hlt)]
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · have hU := (h0' ▸ (hp₀ 0).hasDerivWithinAt.congr_of_mem hL self_mem_Iic).union
      ((hg 0 (left_mem_Icc.mpr (zero_le_one (α := ℝ)))).congr_of_mem hM
        (left_mem_Icc.mpr (zero_le_one (α := ℝ))))
    rw [show Iic (0 : ℝ) ∪ Icc 0 1 = Iic 1 by
      ext t; simp only [mem_union, mem_Iic, mem_Icc]
      exact ⟨by rintro (h | ⟨_, h⟩) <;> linarith,
        fun h ↦ by rcases le_total t 0 with h0 | h0; exacts [Or.inl h0, Or.inr ⟨h0, h⟩]⟩] at hU
    exact hU.hasDerivAt (Iic_mem_nhds zero_lt_one)
  · rcases eq_or_lt_of_le hs.2 with rfl | hs1
    · have hU := ((hg 1 (right_mem_Icc.mpr (zero_le_one (α := ℝ)))).congr_of_mem hM
        (right_mem_Icc.mpr (zero_le_one (α := ℝ)))).union
        (h1' ▸ (hp₁ 1).hasDerivWithinAt.congr_of_mem hR self_mem_Ici)
      rw [show Icc (0 : ℝ) 1 ∪ Ici 1 = Ici 0 by
        ext t; simp only [mem_union, mem_Icc, mem_Ici]
        exact ⟨by rintro (⟨h, _⟩ | h) <;> linarith,
          fun h ↦ by rcases le_total t 1 with h1 | h1; exacts [Or.inl ⟨h, h1⟩, Or.inr h1]⟩] at hU
      exact hU.hasDerivAt (Ici_mem_nhds zero_lt_one)
    · exact ((hg s hs).congr_of_mem hM hs).hasDerivAt (Icc_mem_nhds hs0 hs1)

private lemma exists_c2_extend_Icc_zero_one {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) :
    ∃ φe φe' φe'' : ℝ → ℝ, EqOn φe φ (Icc 0 1) ∧ EqOn φe' (derivWithin φ (Icc 0 1)) (Icc 0 1) ∧
      EqOn φe'' (iteratedDerivWithin 2 φ (Icc 0 1)) (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φe (φe' s) s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φe' (φe'' s) s) ∧ ContinuousOn φe'' (Icc 0 1) := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  let d₁ := derivWithin φ (Icc 0 1); let d₂ := iteratedDerivWithin 2 φ (Icc 0 1)
  let pL : ℝ → ℝ := fun t ↦ φ 0 + d₁ 0 * t + d₂ 0 / 2 * t ^ 2
  let pL' : ℝ → ℝ := fun t ↦ d₁ 0 + d₂ 0 * t
  let pR : ℝ → ℝ := fun t ↦ φ 1 + d₁ 1 * (t - 1) + d₂ 1 / 2 * (t - 1) ^ 2
  let pR' : ℝ → ℝ := fun t ↦ d₁ 1 + d₂ 1 * (t - 1)
  let φe : ℝ → ℝ := fun t ↦ if t < 0 then pL t else if t ≤ 1 then φ t else pR t
  let φe' : ℝ → ℝ := fun t ↦ if t < 0 then pL' t else if t ≤ 1 then d₁ t else pR' t
  let φe'' : ℝ → ℝ := fun t ↦ if t < 0 then d₂ 0 else if t ≤ 1 then d₂ t else d₂ 1
  have he0 : EqOn φe φ (Icc 0 1) :=
    fun _ hs ↦ by simp only [φe, ite_eq_right (not_lt.mpr hs.1), ite_eq_left hs.2]
  have he1 : EqOn φe' d₁ (Icc 0 1) :=
    fun _ hs ↦ by simp only [φe', ite_eq_right (not_lt.mpr hs.1), ite_eq_left hs.2]
  have he2 : EqOn φe'' d₂ (Icc 0 1) :=
    fun _ hs ↦ by simp only [φe'', ite_eq_right (not_lt.mpr hs.1), ite_eq_left hs.2]
  refine ⟨φe, φe', φe'', he0, he1, he2, fun s hs ↦ ?_, fun s hs ↦ ?_,
    (hφ.continuousOn_iteratedDerivWithin le_rfl hud).congr he2⟩
  · rw [he1 hs]; exact hasDerivAt_paste_Icc (p₀ := pL) (p₀' := pL') (p₁ := pR) (p₁' := pR')
      (fun t ht ↦ (hφ.differentiableOn (by norm_num) t ht).hasDerivWithinAt)
      (fun t ↦ hasDerivAt_poly3 (φ 0) (d₁ 0) (d₂ 0 / 2) 0 t
        (fun _ ↦ by dsimp only [pL]; ring) (by dsimp only [pL']; ring))
      (fun t ↦ hasDerivAt_poly3 (φ 1 - d₁ 1 + d₂ 1 / 2) (d₁ 1 - d₂ 1) (d₂ 1 / 2) 0 t
        (fun _ ↦ by dsimp only [pR]; ring) (by dsimp only [pR']; ring))
      (by simp [pL]) (by dsimp only [pL', d₁]; ring) (by simp [pR])
      (by dsimp only [pR', d₁]; ring) hs
  · rw [he2 hs]; exact hasDerivAt_paste_Icc (g := d₁) (g' := d₂) (p₀ := pL')
      (p₀' := fun _ ↦ d₂ 0) (p₁ := pR') (p₁' := fun _ ↦ d₂ 1) (fun t ht ↦ by
        have h2 : derivWithin d₁ (Icc 0 1) t = d₂ t := by
          dsimp only [d₁, d₂]; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
        rw [← h2]; exact ((hφ.derivWithin hud (by norm_num)).differentiableOn one_ne_zero t
          ht).hasDerivWithinAt)
      (fun t ↦ hasDerivAt_poly3 (d₁ 0) (d₂ 0) 0 0 t (fun _ ↦ by dsimp only [pL']; ring) (by ring))
      (fun t ↦ hasDerivAt_poly3 (d₁ 1 - d₂ 1) (d₂ 1) 0 0 t
        (fun _ ↦ by dsimp only [pR']; ring) (by ring))
      (by dsimp only [pL', d₁]; ring) rfl (by dsimp only [pR', d₁]; ring) rfl hs

private lemma exists_c2_bounds_on_Icc {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) :
    ∃ M₀ M₁ M₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ (∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ M₀) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, |derivWithin φ (Icc 0 1) s| ≤ M₁) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin 2 φ (Icc 0 1) s| ≤ M₂) := by
  have hud := uniqueDiffOn_Icc zero_lt_one
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr (zero_le_one (α := ℝ))⟩
  obtain ⟨s₀, _, hM₀⟩ := isCompact_Icc.exists_isMaxOn hne hφ.continuousOn.abs
  obtain ⟨s₁, _, hM₁⟩ := isCompact_Icc.exists_isMaxOn hne
    (hφ.continuousOn_derivWithin hud (by norm_num)).abs
  obtain ⟨s₂, _, hM₂⟩ := isCompact_Icc.exists_isMaxOn hne
    (hφ.continuousOn_iteratedDerivWithin le_rfl hud).abs
  exact ⟨|φ s₀|, |derivWithin φ (Icc 0 1) s₁|, |iteratedDerivWithin 2 φ (Icc 0 1) s₂|,
    abs_nonneg _, abs_nonneg _, abs_nonneg _, fun _ h ↦ hM₀ h, fun _ h ↦ hM₁ h, fun _ h ↦ hM₂ h⟩

private lemma c2_prod_deriv_bound {φ φe φe' φe'' : ℝ → ℝ} {A₀ A₁ A₂ M₀ M₁ M₂ r₀ r₁ r₂ s : ℝ}
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (he0 : EqOn φe φ (Icc 0 1))
    (he1 : EqOn φe' (derivWithin φ (Icc 0 1)) (Icc 0 1))
    (he2 : EqOn φe'' (iteratedDerivWithin 2 φ (Icc 0 1)) (Icc 0 1))
    (hM₀ : ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ M₀)
    (hM₁ : ∀ s ∈ Icc (0 : ℝ) 1, |derivWithin φ (Icc 0 1) s| ≤ M₁)
    (hM₂ : ∀ s ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin 2 φ (Icc 0 1) s| ≤ M₂)
    (hr₀ : |r₀| ≤ A₀) (hr₁ : |r₁| ≤ A₁) (hr₂ : |r₂| ≤ A₂) (hs : s ∈ Icc (0 : ℝ) 1) :
    |r₂ * φe s + 2 * r₁ * φe' s + r₀ * φe'' s| ≤ A₂ * M₀ + 2 * A₁ * M₁ + A₀ * M₂ :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    (by rw [abs_mul, he0 hs]; exact mul_le_mul hr₂ (hM₀ s hs) (abs_nonneg _) hA₂)
    (by rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he1 hs]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hr₁ (by norm_num)) (hM₁ s hs)
          (abs_nonneg _) (by positivity))))
    (by rw [abs_mul, he2 hs]; exact mul_le_mul hr₀ (hM₂ s hs) (abs_nonneg _) hA₀))

private lemma abs_clampedBeam_kernel_sub_compositeTrapezoidal_le
    {K k₀ k₁ k₂ q₀ q₁ q₂ : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {A₀ A₁ A₂ M₀ M₁ M₂ x : ℝ} {N : ℕ}
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) (hN : 0 < N) (hx : x ∈ Icc 0 1)
    (hM₀ : ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ M₀)
    (hM₁ : ∀ s ∈ Icc (0 : ℝ) 1, |derivWithin φ (Icc 0 1) s| ≤ M₁)
    (hM₂ : ∀ s ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin 2 φ (Icc 0 1) s| ≤ M₂)
    (hk : ∀ s, HasDerivAt (k₀ x) (k₁ x s) s ∧ HasDerivAt (k₁ x) (k₂ x s) s)
    (hq : ∀ s, HasDerivAt (q₀ x) (q₁ x s) s ∧ HasDerivAt (q₁ x) (q₂ x s) s)
    (hk_cont : Continuous (k₂ x)) (hq_cont : Continuous (q₂ x))
    (hKL : ∀ s ∈ Icc (0 : ℝ) x, K x s = k₀ x s ∧ |k₀ x s| ≤ A₀ ∧ |k₁ x s| ≤ A₁ ∧ |k₂ x s| ≤ A₂)
    (hKR : ∀ s ∈ Icc x (1 : ℝ),
      K x s = q₀ x s ∧ |q₀ x s| ≤ A₀ ∧ |q₁ x s| ≤ A₁ ∧ |q₂ x s| ≤ A₂) :
    |(∫ s in (0 : ℝ)..1, K x s * φ s) -
        intervalIntegral.compositeTrapezoidal (fun s ↦ K x s * φ s) 0 1 N| ≤
      ((A₂ + 6 * A₁) * M₀ + (2 * A₁ + 6 * A₀) * M₁ + A₀ * M₂) / (12 * (N : ℝ) ^ 2) := by
  obtain ⟨φe, φe', φe'', he0, he1, he2, hde, hde', hce''⟩ := exists_c2_extend_Icc_zero_one hφ
  have h0m : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0 h0m)
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0 h0m)
  let L : ℝ := A₁ * M₀ + A₀ * M₁; let M : ℝ := A₂ * M₀ + 2 * A₁ * M₁ + A₀ * M₂
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0 h0m)
  have hsubL : Icc (0 : ℝ) x ⊆ Icc 0 1 := Icc_subset_Icc_right hx.2
  have hsubR : Icc x (1 : ℝ) ⊆ Icc 0 1 := Icc_subset_Icc_left hx.1
  have hd1 : ∀ r₀ r₁ s : ℝ, |r₀| ≤ A₀ → |r₁| ≤ A₁ → s ∈ Icc (0 : ℝ) 1 →
      |r₁ * φe s + r₀ * φe' s| ≤ L := fun r₀ r₁ s hr₀ hr₁ hs ↦
    (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul, he0 hs]; exact mul_le_mul hr₁ (hM₀ s hs) (abs_nonneg _) hA₁)
      (by rw [abs_mul, he1 hs]; exact mul_le_mul hr₀ (hM₁ s hs) (abs_nonneg _) hA₀))
  have hsi : ∀ {u v : ℝ} {r₀ r₁ r₂ : ℝ → ℝ}, u ≤ v → Icc u v ⊆ Icc 0 1 →
      (∀ s, HasDerivAt r₀ (r₁ s) s ∧ HasDerivAt r₁ (r₂ s) s) → Continuous r₂ →
      IntervalIntegrable (fun s ↦ r₂ s * φe s + 2 * r₁ s * φe' s + r₀ s * φe'' s) volume u v :=
    fun huv hsub hr hrc ↦
      ((((((hrc.continuousOn.mono hsub).mul (fun s hs ↦
          (hde s (hsub hs)).continuousAt.continuousWithinAt)).add
        (((continuous_const.mul (continuous_iff_continuousAt.mpr fun s ↦
          (hr s).2.continuousAt)).continuousOn.mono hsub).mul (fun s hs ↦
          (hde' s (hsub hs)).continuousAt.continuousWithinAt))).add
        (((continuous_iff_continuousAt.mpr fun s ↦ (hr s).1.continuousAt).continuousOn.mono
          hsub).mul (hce''.mono hsub))).intervalIntegrable_of_Icc huv))
  exact (abs_integral_sub_compositeTrapezoidal_le_of_split_any (f := fun s ↦ K x s * φ s)
    (fL := fun s ↦ k₀ x s * φe s) (fL' := fun s ↦ k₁ x s * φe s + k₀ x s * φe' s)
    (fL'' := fun s ↦ k₂ x s * φe s + 2 * k₁ x s * φe' s + k₀ x s * φe'' s)
    (fR := fun s ↦ q₀ x s * φe s) (fR' := fun s ↦ q₁ x s * φe s + q₀ x s * φe' s)
    (fR'' := fun s ↦ q₂ x s * φe s + 2 * q₁ x s * φe' s + q₀ x s * φe'' s)
    (a := 0) (b := 1) (x := x) (M := M) (L := L) zero_le_one hN hx (by positivity) (by positivity)
    (fun s hs ↦ by dsimp only; rw [(hKL s hs).1, he0 (hsubL hs)])
    (fun s hs ↦ (hk s).1.mul (hde s (hsubL hs)))
    (fun s hs ↦ by
      convert ((hk s).2.mul (hde s (hsubL hs))).add ((hk s).1.mul (hde' s (hsubL hs))) using 1
      ring)
    (hsi hx.1 hsubL hk hk_cont)
    (fun s hs ↦ let ⟨_, b0, b1, _⟩ := hKL s hs; hd1 (k₀ x s) (k₁ x s) s b0 b1 (hsubL hs))
    (fun s hs ↦ let ⟨_, b0, b1, b2⟩ := hKL s hs
      c2_prod_deriv_bound hA₀ hA₁ hA₂ he0 he1 he2 hM₀ hM₁ hM₂ b0 b1 b2 (hsubL hs))
    (fun s hs ↦ by dsimp only; rw [(hKR s hs).1, he0 (hsubR hs)])
    (fun s hs ↦ (hq s).1.mul (hde s (hsubR hs)))
    (fun s hs ↦ by
      convert ((hq s).2.mul (hde s (hsubR hs))).add ((hq s).1.mul (hde' s (hsubR hs))) using 1
      ring)
    (hsi hx.2 hsubR hq hq_cont)
    (fun s hs ↦ let ⟨_, b0, b1, _⟩ := hKR s hs; hd1 (q₀ x s) (q₁ x s) s b0 b1 (hsubR hs))
    (fun s hs ↦ let ⟨_, b0, b1, b2⟩ := hKR s hs
      c2_prod_deriv_bound hA₀ hA₁ hA₂ he0 he1 he2 hM₀ hM₁ hM₂ b0 b1 b2 (hsubR hs))).trans_eq
    (by dsimp only [M, L]; ring)

/-- Explicit-constant uniform $O(N^{-2})$ composite trapezoidal quadrature error bound for
`ODE.clampedBeamOp0 φ` at an arbitrary evaluation point `x ∈ [0, 1]`. -/
theorem abs_clampedBeamOp0_sub_compositeTrapezoidal_le_of_bounds
    {φ : ℝ → ℝ} {M₀ M₁ M₂ x : ℝ} {N : ℕ}
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) (hN : 0 < N) (hx : x ∈ Icc 0 1)
    (hM₀ : ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ M₀)
    (hM₁ : ∀ s ∈ Icc (0 : ℝ) 1, |derivWithin φ (Icc 0 1) s| ≤ M₁)
    (hM₂ : ∀ s ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin 2 φ (Icc 0 1) s| ≤ M₂) :
    |clampedBeamOp0 φ x -
        intervalIntegral.compositeTrapezoidal (fun s ↦ clampedBeamGreen0 x s * φ s) 0 1 N| ≤
      ((145 / 432 : ℝ) * M₀ + (3 / 32) * M₁ + (1 / 192) * M₂) / (12 * (N : ℝ) ^ 2) := by
  rw [clampedBeamOp0_apply]
  exact (abs_clampedBeam_kernel_sub_compositeTrapezoidal_le
    (K := clampedBeamGreen0) (k₀ := p0) (k₁ := p0') (k₂ := p0'') (q₀ := q0) (q₁ := q0')
    (q₂ := q0'') (A₀ := 1 / 192) (A₁ := 1 / 32) (A₂ := 4 / 27) (by norm_num) (by norm_num)
    (by norm_num) hφ hN hx hM₀ hM₁ hM₂ (p0_deriv x) (q0_deriv x)
    (by change Continuous fun s ↦ (1 - x) ^ 2 * (x - (1 + 2 * x) * s); fun_prop)
    (by change Continuous fun s ↦ (1 - (1 - x)) ^ 2 * ((1 - x) - (1 + 2 * (1 - x)) * (1 - s))
        fun_prop)
    (fun _ hs ↦ ⟨clampedBeamGreen0_of_le hs.2, p0_bounds hx hs⟩)
    (fun _ hs ↦ ⟨clampedBeamGreen0_eq_q0 hs.1, q0_bounds hx hs⟩)).trans_eq (by ring)

/-- Explicit-constant uniform $O(N^{-2})$ composite trapezoidal quadrature error bound for
`ODE.clampedBeamOp1 φ` at an arbitrary evaluation point `x ∈ [0, 1]`. -/
theorem abs_clampedBeamOp1_sub_compositeTrapezoidal_le_of_bounds
    {φ : ℝ → ℝ} {M₀ M₁ M₂ x : ℝ} {N : ℕ}
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) (hN : 0 < N) (hx : x ∈ Icc 0 1)
    (hM₀ : ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ M₀)
    (hM₁ : ∀ s ∈ Icc (0 : ℝ) 1, |derivWithin φ (Icc 0 1) s| ≤ M₁)
    (hM₂ : ∀ s ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin 2 φ (Icc 0 1) s| ≤ M₂) :
    |clampedBeamOp1 φ x -
        intervalIntegral.compositeTrapezoidal (fun s ↦ clampedBeamGreen1 x s * φ s) 0 1 N| ≤
      ((3 / 2 : ℝ) * M₀ + (5 / 12) * M₁ + (1 / 24) * M₂) / (12 * (N : ℝ) ^ 2) := by
  rw [clampedBeamOp1_apply]
  exact (abs_clampedBeam_kernel_sub_compositeTrapezoidal_le
    (K := clampedBeamGreen1) (k₀ := p1) (k₁ := p1') (k₂ := p1'') (q₀ := q1) (q₁ := q1')
    (q₂ := q1'') (A₀ := 1 / 24) (A₁ := 1 / 12) (A₂ := 1) (by norm_num) (by norm_num)
    (by norm_num) hφ hN hx hM₀ hM₁ hM₂ (p1_deriv x) (q1_deriv x)
    (by change Continuous fun s ↦ (1 - x) * (1 - 3 * x + 6 * x * s); fun_prop)
    (by change Continuous fun s ↦ -((1 - (1 - x)) * (1 - 3 * (1 - x) + 6 * (1 - x) * (1 - s)))
        fun_prop)
    (fun _ hs ↦ ⟨clampedBeamGreen1_of_le hs.2, p1_bounds hx hs⟩)
    (fun _ hs ↦ ⟨clampedBeamGreen1_eq_q1 hs.1, q1_bounds hx hs⟩)).trans_eq (by ring)

/-- Explicit-constant uniform $O(N^{-2})$ composite trapezoidal quadrature error bound for
`ODE.clampedBeamOp2 φ` at an arbitrary evaluation point `x ∈ [0, 1]`. -/
theorem abs_clampedBeamOp2_sub_compositeTrapezoidal_le_of_bounds
    {φ : ℝ → ℝ} {M₀ M₁ M₂ x : ℝ} {N : ℕ}
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) (hN : 0 < N) (hx : x ∈ Icc 0 1)
    (hM₀ : ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ M₀)
    (hM₁ : ∀ s ∈ Icc (0 : ℝ) 1, |derivWithin φ (Icc 0 1) s| ≤ M₁)
    (hM₂ : ∀ s ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin 2 φ (Icc 0 1) s| ≤ M₂) :
    |clampedBeamOp2 φ x -
        intervalIntegral.compositeTrapezoidal (fun s ↦ clampedBeamGreen2 x s * φ s) 0 1 N| ≤
      (10 * M₀ + (26 / 9 : ℝ) * M₁ + (4 / 27) * M₂) / (12 * (N : ℝ) ^ 2) := by
  rw [clampedBeamOp2_apply]
  exact (abs_clampedBeam_kernel_sub_compositeTrapezoidal_le
    (K := clampedBeamGreen2) (k₀ := p2) (k₁ := p2') (k₂ := p2'') (q₀ := q2) (q₁ := q2')
    (q₂ := q2'') (A₀ := 4 / 27) (A₁ := 1) (A₂ := 4) (by norm_num) (by norm_num) (by norm_num)
    hφ hN hx hM₀ hM₁ hM₂ (p2_deriv x) (q2_deriv x)
    (by change Continuous fun s ↦ 2 * (3 * x - 2) + 6 * (1 - 2 * x) * s; fun_prop)
    (by change Continuous fun s ↦ 2 * (3 * (1 - x) - 2) + 6 * (1 - 2 * (1 - x)) * (1 - s)
        fun_prop)
    (fun _ hs ↦ ⟨clampedBeamGreen2_of_le hs.2, p2_bounds hx hs⟩)
    (fun _ hs ↦ ⟨clampedBeamGreen2_eq_q2 hs.1, q2_bounds hx hs⟩)).trans_eq (by ring)

private lemma exists_op_quad_c2 {E : ℕ → ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Icc 0 1))
    (h : ∀ {M₀ M₁ M₂ x : ℝ} {N : ℕ}, 0 < N → x ∈ Icc 0 1 →
      (∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ M₀) → (∀ s ∈ Icc (0 : ℝ) 1, |derivWithin φ (Icc 0 1) s| ≤ M₁) →
      (∀ s ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin 2 φ (Icc 0 1) s| ≤ M₂) →
      |E N x| ≤ (a₀ * M₀ + a₁ * M₁ + a₂ * M₂) / (12 * (N : ℝ) ^ 2)) :
    ∃ C ≥ 0, ∀ {N : ℕ} {x : ℝ}, 0 < N → x ∈ Icc 0 1 → |E N x| ≤ C / (N : ℝ) ^ 2 :=
  let ⟨M₀, M₁, M₂, _, _, _, hm0, hm1, hm2⟩ := exists_c2_bounds_on_Icc hφ
  ⟨(a₀ * M₀ + a₁ * M₁ + a₂ * M₂) / 12, by positivity,
    fun hN hx ↦ (h hN hx hm0 hm1 hm2).trans_eq (by ring)⟩

/-- Uniform $O(N^{-2})$ composite trapezoidal quadrature error bound for `ODE.clampedBeamOp0 φ`
across all `x ∈ [0, 1]`. -/
theorem abs_clampedBeamOp0_sub_compositeTrapezoidal_le {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) : ∃ C ≥ 0, ∀ {N : ℕ} {x : ℝ}, 0 < N → x ∈ Icc 0 1 →
      |clampedBeamOp0 φ x -
        intervalIntegral.compositeTrapezoidal (fun s ↦ clampedBeamGreen0 x s * φ s) 0 1 N| ≤
        C / (N : ℝ) ^ 2 :=
  exists_op_quad_c2 (by norm_num) (by norm_num) (by norm_num) hφ fun hN hx hm0 hm1 hm2 ↦
    abs_clampedBeamOp0_sub_compositeTrapezoidal_le_of_bounds hφ hN hx hm0 hm1 hm2

/-- Uniform $O(N^{-2})$ composite trapezoidal quadrature error bound for `ODE.clampedBeamOp1 φ`
across all `x ∈ [0, 1]`. -/
theorem abs_clampedBeamOp1_sub_compositeTrapezoidal_le {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) : ∃ C ≥ 0, ∀ {N : ℕ} {x : ℝ}, 0 < N → x ∈ Icc 0 1 →
      |clampedBeamOp1 φ x -
        intervalIntegral.compositeTrapezoidal (fun s ↦ clampedBeamGreen1 x s * φ s) 0 1 N| ≤
        C / (N : ℝ) ^ 2 :=
  exists_op_quad_c2 (by norm_num) (by norm_num) (by norm_num) hφ fun hN hx hm0 hm1 hm2 ↦
    abs_clampedBeamOp1_sub_compositeTrapezoidal_le_of_bounds hφ hN hx hm0 hm1 hm2

/-- Uniform $O(N^{-2})$ composite trapezoidal quadrature error bound for `ODE.clampedBeamOp2 φ`
across all `x ∈ [0, 1]`. -/
theorem abs_clampedBeamOp2_sub_compositeTrapezoidal_le {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) : ∃ C ≥ 0, ∀ {N : ℕ} {x : ℝ}, 0 < N → x ∈ Icc 0 1 →
      |clampedBeamOp2 φ x -
        intervalIntegral.compositeTrapezoidal (fun s ↦ clampedBeamGreen2 x s * φ s) 0 1 N| ≤
        C / (N : ℝ) ^ 2 :=
  exists_op_quad_c2 (by norm_num) (by norm_num) (by norm_num) hφ fun hN hx hm0 hm1 hm2 ↦
    abs_clampedBeamOp2_sub_compositeTrapezoidal_le_of_bounds hφ hN hx hm0 hm1 hm2

private lemma clampedBeamGreen3Star_f_setup {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Icc 0 1))
    {M₀ M₁ M₂ : ℝ} (x : ℝ) (hM₀ : ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ M₀)
    (hM₁ : ∀ s ∈ Icc (0 : ℝ) 1, |derivWithin φ (Icc 0 1) s| ≤ M₁)
    (hM₂ : ∀ s ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin 2 φ (Icc 0 1) s| ≤ M₂) :
    ∃ fL fL' fL'' fR fR' fR'' : ℝ → ℝ,
      (∀ s ∈ Icc (0 : ℝ) 1, fL s = p3 x s * φ s ∧ fR s = q3 x s * φ s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt fL (fL' s) s ∧ HasDerivAt fL' (fL'' s) s ∧
        |fL'' s| ≤ 6 * M₀ + 3 * M₁ + M₂) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt fR (fR' s) s ∧ HasDerivAt fR' (fR'' s) s ∧
        |fR'' s| ≤ 6 * M₀ + 3 * M₁ + M₂) ∧
      ContinuousOn fL'' (Icc 0 1) ∧ ContinuousOn fR'' (Icc 0 1) := by
  obtain ⟨φe, φe', φe'', he0, he1, he2, hde, hde', hce''⟩ := exists_c2_extend_Icc_zero_one hφ
  let fL : ℝ → ℝ := fun s ↦ p3 x s * φe s
  let fL' : ℝ → ℝ := fun s ↦ p3' x s * φe s + p3 x s * φe' s
  let fL'' : ℝ → ℝ := fun s ↦ p3'' x s * φe s + 2 * p3' x s * φe' s + p3 x s * φe'' s
  let fR : ℝ → ℝ := fun s ↦ q3 x s * φe s
  let fR' : ℝ → ℝ := fun s ↦ q3' x s * φe s + q3 x s * φe' s
  let fR'' : ℝ → ℝ := fun s ↦ q3'' x s * φe s + 2 * q3' x s * φe' s + q3 x s * φe'' s
  have hp3_bd : ∀ u s : ℝ, s ∈ Icc (0 : ℝ) 1 → |p3 u s| ≤ 1 := fun _ s hs ↦ by
    have h0 : 0 ≤ s ^ 2 * (3 - 2 * s) := mul_nonneg (sq_nonneg _) (by linarith [hs.2])
    have : 1 - s ^ 2 * (3 - 2 * s) = (1 - s) ^ 2 * (1 + 2 * s) := by ring
    dsimp only [p3]; rw [abs_of_nonneg h0]; nlinarith [sq_nonneg (1 - s), hs.1]
  have hfc : ∀ {g g' : ℝ → ℝ}, (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' s) s) →
      ContinuousOn g (Icc 0 1) := fun hg s hs ↦ (hg s hs).continuousAt.continuousWithinAt
  have hbd' : ∀ {r₀ r₁ r₂ s : ℝ}, |r₀| ≤ 1 → |r₁| ≤ 3 / 2 → |r₂| ≤ 6 → s ∈ Icc (0 : ℝ) 1 →
      |r₂ * φe s + 2 * r₁ * φe' s + r₀ * φe'' s| ≤ 6 * M₀ + 3 * M₁ + M₂ :=
    fun hr₀ hr₁ hr₂ hs ↦ (c2_prod_deriv_bound zero_le_one (by norm_num) (by norm_num)
      he0 he1 he2 hM₀ hM₁ hM₂ hr₀ hr₁ hr₂ hs).trans_eq (by ring)
  refine ⟨fL, fL', fL'', fR, fR', fR'',
    fun s hs ↦ ⟨by dsimp only [fL]; rw [he0 hs], by dsimp only [fR]; rw [he0 hs]⟩,
    fun s hs ↦ ⟨(p3_deriv x s).1.mul (hde s hs),
      (((p3_deriv x s).2.mul (hde s hs)).add ((p3_deriv x s).1.mul (hde' s hs))).congr_deriv
        (by ring),
      hbd' (hp3_bd x s hs) (p3_bounds hs).1 (p3_bounds hs).2 hs⟩,
    fun s hs ↦ ⟨(q3_deriv x s).1.mul (hde s hs),
      (((q3_deriv x s).2.mul (hde s hs)).add ((q3_deriv x s).1.mul (hde' s hs))).congr_deriv
        (by ring),
      hbd' (by
          simpa only [q3, abs_neg] using
            hp3_bd (1 - x) (1 - s) ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩)
        (q3_bounds hs).1 (q3_bounds hs).2 hs⟩,
    (((by change Continuous fun s ↦ 6 * (1 - 2 * s); fun_prop :
        Continuous (p3'' x)).continuousOn.mul (hfc hde)).add
      ((continuous_const.mul (by change Continuous fun s ↦ 6 * s * (1 - s); fun_prop :
        Continuous (p3' x))).continuousOn.mul (hfc hde'))).add
      ((by change Continuous fun s ↦ s ^ 2 * (3 - 2 * s); fun_prop :
        Continuous (p3 x)).continuousOn.mul hce''),
    (((by change Continuous fun s ↦ -(6 * (1 - 2 * (1 - s))); fun_prop :
        Continuous (q3'' x)).continuousOn.mul (hfc hde)).add
      ((continuous_const.mul (by change Continuous fun s ↦ 6 * (1 - s) * (1 - (1 - s)); fun_prop :
        Continuous (q3' x))).continuousOn.mul (hfc hde'))).add
      ((by change Continuous fun s ↦ -((1 - s) ^ 2 * (3 - 2 * (1 - s))); fun_prop :
        Continuous (q3 x)).continuousOn.mul hce'')⟩

private lemma trapezoidalRule_c2_piece_err {g f₀ f₀' f₀'' : ℝ → ℝ} {M : ℝ} {N k : ℕ}
    (hN : 0 < N) (hk : k < N) (hEq : EqOn g f₀
      (Icc (intervalIntegral.trapezoidalNode 0 1 N k)
        (intervalIntegral.trapezoidalNode 0 1 N (k + 1))))
    (hf₀ : ∀ s ∈ Icc 0 1, HasDerivAt f₀ (f₀' s) s ∧ HasDerivAt f₀' (f₀'' s) s ∧ |f₀'' s| ≤ M)
    (hc₀ : ContinuousOn f₀'' (Icc 0 1)) :
    |(∫ s in intervalIntegral.trapezoidalNode 0 1 N k..
        intervalIntegral.trapezoidalNode 0 1 N (k + 1), g s) -
      intervalIntegral.trapezoidalRule g (intervalIntegral.trapezoidalNode 0 1 N k)
        (intervalIntegral.trapezoidalNode 0 1 N (k + 1))| ≤
      M * intervalIntegral.trapezoidalStep 0 1 N ^ 3 / 12 := by
  let t := intervalIntegral.trapezoidalNode 0 1 N
  have hsub : Icc (t k) (t (k + 1)) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc
    (intervalIntegral.trapezoidalNode_mem_Icc zero_le_one hN.ne' hk.le).1
    (intervalIntegral.trapezoidalNode_mem_Icc zero_le_one hN.ne' hk).2
  have hle := intervalIntegral.trapezoidalNode_mono zero_le_one N (Nat.le_succ k)
  have htrap_eq : intervalIntegral.trapezoidalRule g (t k) (t (k + 1)) =
      intervalIntegral.trapezoidalRule f₀ (t k) (t (k + 1)) := by
    rw [intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalRule_def,
      hEq (left_mem_Icc.mpr hle), hEq (right_mem_Icc.mpr hle)]
  rw [intervalIntegral.integral_congr (a := t k) (b := t (k + 1)) (μ := volume)
      (fun _ hs ↦ hEq (uIcc_of_le hle ▸ hs)), htrap_eq,
    ← intervalIntegral.trapezoidalNode_succ_sub 0 1 N k]
  exact intervalIntegral.abs_integral_sub_trapezoidalRule_le hle
    (fun s hs ↦ (hf₀ s (hsub hs)).1) (fun s hs ↦ (hf₀ s (hsub hs)).2.1)
    ((hc₀.mono hsub).intervalIntegrable_of_Icc hle) (fun s hs ↦ (hf₀ s (hsub hs)).2.2)

/-- Interior-node $O(N^{-2})$ composite trapezoidal quadrature error bound for
`ODE.clampedBeamOp3 φ` using the midpoint-averaged kernel `ODE.clampedBeamGreen3Star`:
for every interior grid node `tᵢ = i / N` (`0 < i < N`),
`|clampedBeamOp3 φ tᵢ - compositeTrapezoidal (G₃*(tᵢ, ·) * φ) 0 1 N| ≤
(6 M₀ + 3 M₁ + M₂) / (12 N²)`. -/
theorem abs_clampedBeamOp3_sub_compositeTrapezoidal_node_le_of_bounds
    {φ : ℝ → ℝ} {M₀ M₁ M₂ : ℝ} {N i : ℕ}
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) (hN : 0 < N) (hi0 : 0 < i) (hiN : i < N)
    (hM₀ : ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ M₀)
    (hM₁ : ∀ s ∈ Icc (0 : ℝ) 1, |derivWithin φ (Icc 0 1) s| ≤ M₁)
    (hM₂ : ∀ s ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin 2 φ (Icc 0 1) s| ≤ M₂) :
    |clampedBeamOp3 φ (intervalIntegral.trapezoidalNode 0 1 N i) -
        intervalIntegral.compositeTrapezoidal
          (fun s ↦ clampedBeamGreen3Star (intervalIntegral.trapezoidalNode 0 1 N i) s * φ s)
          0 1 N| ≤
      (6 * M₀ + 3 * M₁ + M₂) / (12 * (N : ℝ) ^ 2) := by
  let t := intervalIntegral.trapezoidalNode 0 1 N
  let x : ℝ := t i; let h : ℝ := intervalIntegral.trapezoidalStep 0 1 N
  have hx : x ∈ Icc (0 : ℝ) 1 := intervalIntegral.trapezoidalNode_mem_Icc zero_le_one hN.ne' hiN.le
  obtain ⟨fL, fL', fL'', fR, fR', fR'', hf_eq, hfL, hfR, hcL, hcR⟩ :=
    clampedBeamGreen3Star_f_setup hφ x hM₀ hM₁ hM₂
  have hfL_c : ContinuousOn fL (Icc 0 1) := fun s hs ↦ (hfL s hs).1.continuousAt.continuousWithinAt
  have hfR_c : ContinuousOn fR (Icc 0 1) := fun s hs ↦ (hfR s hs).1.continuousAt.continuousWithinAt
  have hL_ae : ∀ᵐ s ∂volume, s ∈ Ι 0 x → clampedBeamGreen3 x s * φ s = fL s := by
    filter_upwards [Measure.ae_ne volume x] with s hne hs
    have hlt := lt_of_le_of_ne (uIoc_of_le hx.1 ▸ hs).2 hne
    rw [(hf_eq s ⟨(uIoc_of_le hx.1 ▸ hs).1.le, hlt.le.trans hx.2⟩).1,
      clampedBeamGreen3_of_lt hlt]; dsimp only [p3]
  have hR_ae : ∀ᵐ s ∂volume, s ∈ Ι x 1 → clampedBeamGreen3 x s * φ s = fR s := by
    filter_upwards [Measure.ae_ne volume x] with s _ hs; rw [uIoc_of_le hx.2] at hs
    rw [(hf_eq s ⟨hx.1.trans hs.1.le, hs.2⟩).2, clampedBeamGreen3_eq_q3 hs.1.le]
  have hL' : (fun s ↦ clampedBeamGreen3 x s * φ s) =ᵐ[volume.restrict (Ι 0 x)] fL := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]; exact hL_ae
  have hR' : (fun s ↦ clampedBeamGreen3 x s * φ s) =ᵐ[volume.restrict (Ι x 1)] fR := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]; exact hR_ae
  have hop_split : clampedBeamOp3 φ x = (∫ s in (0 : ℝ)..x, fL s) + ∫ s in x..1, fR s := by
    rw [clampedBeamOp3_apply, ← intervalIntegral.integral_add_adjacent_intervals
      (((hfL_c.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc
        (μ := volume) hx.1).congr_ae hL'.symm)
      (((hfR_c.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc
        (μ := volume) hx.2).congr_ae hR'.symm),
      intervalIntegral.integral_congr_ae hL_ae, intervalIntegral.integral_congr_ae hR_ae]
  have hsub_Icc : ∀ k < N, Icc (t k) (t (k + 1)) ⊆ Icc (0 : ℝ) 1 := fun k hk ↦
    Icc_subset_Icc (intervalIntegral.trapezoidalNode_mem_Icc zero_le_one hN.ne' hk.le).1
      (intervalIntegral.trapezoidalNode_mem_Icc zero_le_one hN.ne' hk).2
  have hI_L : ∫ s in (0 : ℝ)..x, fL s = ∑ k ∈ Finset.Ico 0 i, ∫ s in t k..t (k + 1), fL s := by
    have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := t) (n := i)
      (f := fL) fun k hk ↦ (hfL_c.mono (hsub_Icc k (hk.trans hiN))).intervalIntegrable_of_Icc
        (intervalIntegral.trapezoidalNode_mono zero_le_one N (Nat.le_succ k))
    rw [show t 0 = 0 from intervalIntegral.trapezoidalNode_zero 0 1 N] at hs
    rw [Nat.Ico_zero_eq_range, hs]
  have hI_R : ∫ s in x..1, fR s = ∑ k ∈ Finset.Ico i N, ∫ s in t k..t (k + 1), fR s := by
    have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun k ↦ t (i + k)) (n := N - i) (f := fR) fun k hk ↦
      (hfR_c.mono (hsub_Icc (i + k) (by omega))).intervalIntegrable_of_Icc
        (intervalIntegral.trapezoidalNode_mono zero_le_one N (Nat.le_succ _))
    rw [add_zero, show t (i + (N - i)) = 1 by
      rw [Nat.add_sub_cancel' hiN.le]
      exact intervalIntegral.trapezoidalNode_self 0 1 hN.ne'] at hs
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_assoc], hs]
  let g : ℝ → ℝ := fun s ↦ clampedBeamGreen3Star x s * φ s
  have hgL : ∀ k < i, g (t k) = fL (t k) := fun k hk ↦ by
    dsimp only [g]
    rw [clampedBeamGreen3Star_of_lt (trapezoidalNode_strictMono zero_lt_one hN hk),
      (hf_eq (t k) (intervalIntegral.trapezoidalNode_mem_Icc zero_le_one hN.ne'
        (hk.trans hiN).le)).1]; dsimp only [p3]
  have hgR : ∀ k, i < k → k ≤ N → g (t k) = fR (t k) := fun k hik hkN ↦ by
    dsimp only [g]
    rw [clampedBeamGreen3Star_eq_q3 (trapezoidalNode_strictMono zero_lt_one hN hik),
      (hf_eq (t k) (intervalIntegral.trapezoidalNode_mem_Icc zero_le_one hN.ne' hkN)).2]
  have hT_L : ∑ k ∈ Finset.Ico 0 i, intervalIntegral.trapezoidalRule g (t k) (t (k + 1)) =
      (∑ k ∈ Finset.Ico 0 i, intervalIntegral.trapezoidalRule fL (t k) (t (k + 1))) -
        (h / 4) * φ x := by
    have hterm : ∀ k ∈ Finset.Ico 0 i, intervalIntegral.trapezoidalRule g (t k) (t (k + 1)) =
        intervalIntegral.trapezoidalRule fL (t k) (t (k + 1)) -
          if k = i - 1 then (h / 4) * φ x else 0 := fun k hk ↦ by
      have hki := (Finset.mem_Ico.mp hk).2
      split_ifs with hlast
      · have htx : t (k + 1) = x := by rw [show k + 1 = i by omega]
        have hstep : x - t k = h := by
          rw [← htx, intervalIntegral.trapezoidalNode_succ_sub 0 1 N k]
        have hgx : g x = fL x - (1 / 2 : ℝ) * φ x := by
          dsimp only [g]; rw [clampedBeamGreen3Star_self, (hf_eq x hx).1]; dsimp only [p3]; ring
        rw [intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalRule_def, hgL k hki,
          htx, hgx, hstep]; ring
      · rw [sub_zero, intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalRule_def,
          hgL k hki, hgL (k + 1) (by omega)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_Ico, Nat.zero_le, true_and, show i - 1 < i by omega, ↓reduceIte]
  have hT_R : ∑ k ∈ Finset.Ico i N, intervalIntegral.trapezoidalRule g (t k) (t (k + 1)) =
      (∑ k ∈ Finset.Ico i N, intervalIntegral.trapezoidalRule fR (t k) (t (k + 1))) +
        (h / 4) * φ x := by
    have hterm : ∀ k ∈ Finset.Ico i N, intervalIntegral.trapezoidalRule g (t k) (t (k + 1)) =
        intervalIntegral.trapezoidalRule fR (t k) (t (k + 1)) +
          if k = i then (h / 4) * φ x else 0 := fun k hk ↦ by
      rcases Finset.mem_Ico.mp hk with ⟨hik, hkN⟩
      split_ifs with hfirst
      · have htx : t k = x := by rw [hfirst]
        have hstep : t (k + 1) - x = h := by
          rw [← htx, intervalIntegral.trapezoidalNode_succ_sub 0 1 N k]
        have hgx : g x = fR x + (1 / 2 : ℝ) * φ x := by
          dsimp only [g]; rw [clampedBeamGreen3Star_self, (hf_eq x hx).2]; dsimp only [q3, p3]; ring
        rw [intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalRule_def,
          hgR (k + 1) (by omega) hkN, htx, hgx, hstep]; ring
      · rw [add_zero, intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalRule_def,
          hgR k (lt_of_le_of_ne hik (Ne.symm hfirst)) hkN.le, hgR (k + 1) (by omega) hkN]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_Ico, le_rfl, hiN, and_self, ↓reduceIte]
  have hdiff : clampedBeamOp3 φ x - intervalIntegral.compositeTrapezoidal g 0 1 N =
      (∑ k ∈ Finset.Ico 0 i, ((∫ s in t k..t (k + 1), fL s) -
          intervalIntegral.trapezoidalRule fL (t k) (t (k + 1)))) +
        ∑ k ∈ Finset.Ico i N, ((∫ s in t k..t (k + 1), fR s) -
          intervalIntegral.trapezoidalRule fR (t k) (t (k + 1))) := by
    rw [hop_split, hI_L, hI_R, intervalIntegral.compositeTrapezoidal_def, ← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le i) hiN.le, hT_L, hT_R, show ∀ a b c d e : ℝ,
      (a + b) - (c - e + (d + e)) = (a - c) + (b - d) from fun _ _ _ _ _ ↦ by ring,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hn_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 := (Finset.sum_le_sum (g := fun _ ↦ (6 * M₀ + 3 * M₁ + M₂) * h ^ 3 / 12) fun k hk ↦
    trapezoidalRule_c2_piece_err hN ((Finset.mem_Ico.mp hk).2.trans hiN)
      (fun _ _ ↦ rfl) hfL hcL).trans_eq (by
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; rw [Nat.sub_zero])
  have h2 : ∑ k ∈ Finset.Ico i N, |(∫ s in t k..t (k + 1), fR s) -
      intervalIntegral.trapezoidalRule fR (t k) (t (k + 1))| ≤
      ((N - i : ℕ) : ℝ) * ((6 * M₀ + 3 * M₁ + M₂) * h ^ 3 / 12) :=
    (Finset.sum_le_sum fun k hk ↦ trapezoidalRule_c2_piece_err hN (Finset.mem_Ico.mp hk).2
      (fun _ _ ↦ rfl) hfR hcR).trans_eq (by
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; rfl)
  refine (((abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
    (Finset.abs_sum_le_sum_abs _ _))).trans_eq' (congrArg abs hdiff.symm)).trans
    ((add_le_add h1 h2).trans_eq ?_)
  rw [Nat.cast_sub hiN.le]; dsimp only [h]; rw [intervalIntegral.trapezoidalStep_def]; field_simp
  ring

/-- Uniform interior-node $O(N^{-2})$ composite trapezoidal quadrature error bound for
`ODE.clampedBeamOp3 φ` using `ODE.clampedBeamGreen3Star`. -/
theorem abs_clampedBeamOp3_sub_compositeTrapezoidal_node_le {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) : ∃ C ≥ 0, ∀ {N i : ℕ}, 0 < N → 0 < i → i < N →
      |clampedBeamOp3 φ (intervalIntegral.trapezoidalNode 0 1 N i) -
        intervalIntegral.compositeTrapezoidal
          (fun s ↦ clampedBeamGreen3Star (intervalIntegral.trapezoidalNode 0 1 N i) s * φ s)
          0 1 N| ≤
        C / (N : ℝ) ^ 2 :=
  let ⟨M₀, M₁, M₂, _, _, _, hm0, hm1, hm2⟩ := exists_c2_bounds_on_Icc hφ
  ⟨(6 * M₀ + 3 * M₁ + M₂) / 12, by positivity, fun hN hi0 hiN ↦
    (abs_clampedBeamOp3_sub_compositeTrapezoidal_node_le_of_bounds
      hφ hN hi0 hiN hm0 hm1 hm2).trans_eq (by ring)⟩

private lemma card_straddling_Icc_le_two {a b x : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) :
    ((Finset.range N).filter (fun k ↦ intervalIntegral.trapezoidalNode a b N k ≤ x ∧
      x ≤ intervalIntegral.trapezoidalNode a b N (k + 1))).card ≤ 2 := by
  classical
  let t := intervalIntegral.trapezoidalNode a b N
  let S := (Finset.range N).filter (fun k ↦ t k ≤ x ∧ x ≤ t (k + 1))
  change S.card ≤ 2
  by_cases hne : S.Nonempty
  · let k₀ := S.min' hne
    have hsub : S ⊆ {k₀, k₀ + 1} := fun k hk ↦ by
      have hle : k ≤ k₀ + 1 := by
        by_contra hlt
        exact absurd ((Finset.mem_filter.mp (S.min'_mem hne)).2.2.trans_lt
          (trapezoidalNode_strictMono hab hN (not_le.mp hlt)))
          (not_lt.mpr (Finset.mem_filter.mp hk).2.1)
      have hge := S.min'_le k hk
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; norm_num

/-- Global explicit-constant $O(N^{-1})$ composite trapezoidal quadrature error bound for
`ODE.clampedBeamOp3 φ` using `ODE.clampedBeamGreen3Star` at an arbitrary `x : ℝ`. -/
theorem abs_clampedBeamOp3_sub_compositeTrapezoidal_le_of_bounds
    {φ : ℝ → ℝ} {M₀ M₁ M₂ : ℝ} (x : ℝ) {N : ℕ} (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) (hN : 0 < N)
    (hM₀ : ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ M₀)
    (hM₁ : ∀ s ∈ Icc (0 : ℝ) 1, |derivWithin φ (Icc 0 1) s| ≤ M₁)
    (hM₂ : ∀ s ∈ Icc (0 : ℝ) 1, |iteratedDerivWithin 2 φ (Icc 0 1) s| ≤ M₂) :
    |clampedBeamOp3 φ x -
        intervalIntegral.compositeTrapezoidal (fun s ↦ clampedBeamGreen3Star x s * φ s) 0 1 N| ≤
      4 * M₀ / (N : ℝ) + (6 * M₀ + 3 * M₁ + M₂) / (12 * (N : ℝ) ^ 2) := by
  classical
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0 (left_mem_Icc.mpr zero_le_one))
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0 (left_mem_Icc.mpr zero_le_one))
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0 (left_mem_Icc.mpr zero_le_one))
  let t := intervalIntegral.trapezoidalNode 0 1 N; let h := intervalIntegral.trapezoidalStep 0 1 N
  have hh_nn : 0 ≤ h := intervalIntegral.trapezoidalStep_nonneg zero_le_one N
  obtain ⟨fL, fL', fL'', fR, fR', fR'', hf_eq, hfL, hfR, hcL, hcR⟩ :=
    clampedBeamGreen3Star_f_setup hφ x hM₀ hM₁ hM₂
  have hfL_c : ContinuousOn fL (Icc 0 1) := fun s hs ↦ (hfL s hs).1.continuousAt.continuousWithinAt
  have hfR_c : ContinuousOn fR (Icc 0 1) := fun s hs ↦ (hfR s hs).1.continuousAt.continuousWithinAt
  let g : ℝ → ℝ := fun s ↦ clampedBeamGreen3Star x s * φ s
  let H : ℝ → ℝ := fun s ↦ fR s + (Iio x).indicator (fun u ↦ fL u - fR u) s
  have hg_int : IntervalIntegrable g volume 0 1 := by
    have hLR := (hfL_c.sub hfR_c).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    refine ((hfR_c.intervalIntegrable_of_Icc zero_le_one).add (intervalIntegrable_iff.mpr
      ((intervalIntegrable_iff.mp hLR).indicator measurableSet_Iio))).congr_ae (by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [Measure.ae_ne volume x] with s hne hs
      have hs01 : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (uIoc_of_le (zero_le_one (α := ℝ)) ▸ hs)
      dsimp only [H, g]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [Set.indicator_of_mem (mem_Iio.mpr hlt), Pi.sub_apply, add_sub_cancel,
          clampedBeamGreen3Star_of_lt hlt, (hf_eq s hs01).1]; dsimp only [p3]
      · rw [Set.indicator_of_notMem (mem_Iio.not.mpr (not_lt.mpr hgt.le)), add_zero,
          clampedBeamGreen3Star_eq_q3 hgt, (hf_eq s hs01).2])
  have hsub_Icc : ∀ k < N, Icc (t k) (t (k + 1)) ⊆ Icc (0 : ℝ) 1 := fun k hk ↦
    Icc_subset_Icc (intervalIntegral.trapezoidalNode_mem_Icc zero_le_one hN.ne' hk.le).1
      (intervalIntegral.trapezoidalNode_mem_Icc zero_le_one hN.ne' hk).2
  let p : ℕ → Prop := fun k ↦ t k ≤ x ∧ x ≤ t (k + 1)
  let err : ℕ → ℝ := fun k ↦ |(∫ s in t k..t (k + 1), g s) -
    intervalIntegral.trapezoidalRule g (t k) (t (k + 1))|
  have herr_strad : ∀ k ∈ Finset.range N, p k → err k ≤ 2 * M₀ * h := fun k hk _ ↦ by
    have hsub := hsub_Icc k (Finset.mem_range.mp hk)
    have hle := intervalIntegral.trapezoidalNode_mono zero_le_one N (Nat.le_succ k)
    simpa only [err, h, intervalIntegral.trapezoidalNode_succ_sub] using
      abs_integral_sub_trapezoidalRule_le_of_bounds hle
        (hg_int.mono_set (by rw [uIcc_of_le hle, uIcc_of_le (zero_le_one (α := ℝ))]; exact hsub))
        fun s hs ↦ by
          dsimp only [g]; rw [abs_mul]; simpa only [one_mul] using
            mul_le_mul (abs_clampedBeamGreen3Star_le (t := x) (hsub hs)) (hM₀ s (hsub hs))
              (abs_nonneg _) zero_le_one
  have herr_smooth : ∀ k ∈ Finset.range N, ¬p k →
      err k ≤ (6 * M₀ + 3 * M₁ + M₂) * h ^ 3 / 12 := fun k hk hnp ↦ by
    have hk_lt := Finset.mem_range.mp hk; have hsub := hsub_Icc k hk_lt
    rcases lt_or_ge (t (k + 1)) x with hlt_x | hge
    · exact trapezoidalRule_c2_piece_err hN hk_lt (fun s hs ↦ by
        dsimp only [g]
        rw [clampedBeamGreen3Star_of_lt (hs.2.trans_lt hlt_x), (hf_eq s (hsub hs)).1]
        dsimp only [p3]) hfL hcL
    · exact trapezoidalRule_c2_piece_err hN hk_lt (fun s hs ↦ by
        dsimp only [g]; rw [clampedBeamGreen3Star_eq_q3
          ((lt_of_not_ge fun hle_k ↦ hnp ⟨hle_k, hge⟩).trans_le hs.1), (hf_eq s (hsub hs)).2])
        hfR hcR
  have hn_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [clampedBeamOp3_eq_star]
  refine (abs_integral_sub_compositeTrapezoidal_le_sum zero_le_one hN hg_int).trans
    ((sum_filter_panel_le (by positivity) (by positivity)
      (card_straddling_Icc_le_two zero_lt_one hN) herr_strad herr_smooth).trans_eq ?_)
  dsimp only [h]; rw [intervalIntegral.trapezoidalStep_def]; field_simp; ring

/-- Global uniform $O(N^{-1})$ composite trapezoidal quadrature error bound for
`ODE.clampedBeamOp3 φ` using `ODE.clampedBeamGreen3Star` across all `x ∈ [0, 1]`. -/
theorem abs_clampedBeamOp3_sub_compositeTrapezoidal_le {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Icc 0 1)) : ∃ C ≥ 0, ∀ {N : ℕ} {x : ℝ}, 0 < N → x ∈ Icc 0 1 →
      |clampedBeamOp3 φ x -
        intervalIntegral.compositeTrapezoidal (fun s ↦ clampedBeamGreen3Star x s * φ s) 0 1 N| ≤
        C / (N : ℝ) := by
  obtain ⟨M₀, M₁, M₂, hM₀_nn, hM₁_nn, hM₂_nn, hm0, hm1, hm2⟩ := exists_c2_bounds_on_Icc hφ
  refine ⟨4 * M₀ + (6 * M₀ + 3 * M₁ + M₂) / 12, by positivity, fun {N x} hN _ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h2 : (6 * M₀ + 3 * M₁ + M₂) / (12 * (N : ℝ) ^ 2) ≤
      (6 * M₀ + 3 * M₁ + M₂) / 12 / (N : ℝ) := by
    rw [div_div, mul_comm 12 (N : ℝ)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith [hn_pos, (Nat.one_le_cast (α := ℝ)).mpr hN])
  exact (abs_clampedBeamOp3_sub_compositeTrapezoidal_le_of_bounds x hφ hN hm0 hm1 hm2).trans
    ((add_le_add le_rfl h2).trans_eq (by ring))

end OperatorQuadrature

/-! ### 4. Discrete $L^1$ Kernel Convergence and Upper Bounds -/

section DiscreteL1

private lemma abs_integral_abs_sub_trap_lip {K : ℝ → ℝ} {L : ℝ} {N : ℕ} (hN : 0 < N) (hL : 0 ≤ L)
    (hLip : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, |K s₁ - K s₂| ≤ L * |s₁ - s₂|) :
    |(∫ s in (0 : ℝ)..1, |K s|) - intervalIntegral.compositeTrapezoidal (fun s ↦ |K s|) 0 1 N| ≤
      L / (2 * (N : ℝ)) :=
  (abs_integral_sub_compositeTrapezoidal_le_of_lipschitz zero_le_one hN hL fun _ hs₁ _ hs₂ ↦
    (abs_abs_sub_abs_le_abs_sub _ _).trans (hLip _ hs₁ _ hs₂)).trans_eq (by ring)

/-- Uniform $O(N^{-1})$ discrete $L^1$ quadrature convergence for `|ODE.clampedBeamGreen0 x ·|`
with explicit constant `1 / 64`. -/
theorem abs_integral_abs_sub_compositeTrapezoidal_clampedBeamGreen0_le {x : ℝ} {N : ℕ}
    (hx : x ∈ Icc 0 1) (hN : 0 < N) :
    |(∫ s in (0 : ℝ)..1, |clampedBeamGreen0 x s|) -
        intervalIntegral.compositeTrapezoidal (fun s ↦ |clampedBeamGreen0 x s|) 0 1 N| ≤
      1 / (64 * (N : ℝ)) :=
  (abs_integral_abs_sub_trap_lip hN (by norm_num) fun _ hs₁ _ hs₂ ↦
    abs_clampedBeamGreen0_sub_le hx hs₁ hs₂).trans_eq (by ring)

/-- Uniform $O(N^{-1})$ discrete $L^1$ quadrature convergence for `|ODE.clampedBeamGreen1 x ·|`
with explicit constant `1 / 24`. -/
theorem abs_integral_abs_sub_compositeTrapezoidal_clampedBeamGreen1_le {x : ℝ} {N : ℕ}
    (hx : x ∈ Icc 0 1) (hN : 0 < N) :
    |(∫ s in (0 : ℝ)..1, |clampedBeamGreen1 x s|) -
        intervalIntegral.compositeTrapezoidal (fun s ↦ |clampedBeamGreen1 x s|) 0 1 N| ≤
      1 / (24 * (N : ℝ)) :=
  (abs_integral_abs_sub_trap_lip hN (by norm_num) fun _ hs₁ _ hs₂ ↦
    abs_clampedBeamGreen1_sub_le hx hs₁ hs₂).trans_eq (by ring)

/-- Uniform $O(N^{-1})$ discrete $L^1$ quadrature convergence for `|ODE.clampedBeamGreen2 x ·|`
with explicit constant `1 / 2`. -/
theorem abs_integral_abs_sub_compositeTrapezoidal_clampedBeamGreen2_le {x : ℝ} {N : ℕ}
    (hx : x ∈ Icc 0 1) (hN : 0 < N) :
    |(∫ s in (0 : ℝ)..1, |clampedBeamGreen2 x s|) -
        intervalIntegral.compositeTrapezoidal (fun s ↦ |clampedBeamGreen2 x s|) 0 1 N| ≤
      1 / (2 * (N : ℝ)) :=
  (abs_integral_abs_sub_trap_lip hN zero_le_one fun _ hs₁ _ hs₂ ↦ by
    simpa only [one_mul] using abs_clampedBeamGreen2_sub_le hx hs₁ hs₂).trans_eq (by ring)

private lemma abs_integral_abs_sub_compositeTrapezoidal_green3_aux {K : ℝ → ℝ} {x : ℝ} {N : ℕ}
    (hN : 0 < N) (hK_int : IntervalIntegrable (fun s ↦ |K s|) volume 0 1)
    (hK_bd : ∀ s ∈ Icc (0 : ℝ) 1, |K s| ≤ 1)
    (hKL : ∀ s, s < x → K s = p3 x s) (hKR : ∀ s, x < s → K s = q3 x s) :
    |(∫ s in (0 : ℝ)..1, |K s|) - intervalIntegral.compositeTrapezoidal (fun s ↦ |K s|) 0 1 N| ≤
      11 / (4 * (N : ℝ)) := by
  classical
  let t := intervalIntegral.trapezoidalNode 0 1 N; let h := intervalIntegral.trapezoidalStep 0 1 N
  have hh_nn : 0 ≤ h := intervalIntegral.trapezoidalStep_nonneg zero_le_one N
  have hsub_Icc : ∀ k < N, Icc (t k) (t (k + 1)) ⊆ Icc (0 : ℝ) 1 := fun k hk ↦
    Icc_subset_Icc (intervalIntegral.trapezoidalNode_mem_Icc zero_le_one hN.ne' hk.le).1
      (intervalIntegral.trapezoidalNode_mem_Icc zero_le_one hN.ne' hk).2
  let p : ℕ → Prop := fun k ↦ t k ≤ x ∧ x ≤ t (k + 1)
  let err : ℕ → ℝ := fun k ↦ |(∫ s in t k..t (k + 1), |K s|) -
    intervalIntegral.trapezoidalRule (fun s ↦ |K s|) (t k) (t (k + 1))|
  have herr_strad : ∀ k ∈ Finset.range N, p k → err k ≤ h := fun k hk _ ↦ by
    have hsub := hsub_Icc k (Finset.mem_range.mp hk)
    have hle := intervalIntegral.trapezoidalNode_mono zero_le_one N (Nat.le_succ k)
    have hI_le := (intervalIntegral.integral_mono_on hle (hK_int.mono_set (by
      rw [uIcc_of_le hle, uIcc_of_le (zero_le_one (α := ℝ))]; exact hsub))
      intervalIntegrable_const fun s hs ↦ hK_bd s (hsub hs)).trans_eq (by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
        intervalIntegral.trapezoidalNode_succ_sub])
    have hT_le : intervalIntegral.trapezoidalRule (fun s ↦ |K s|) (t k) (t (k + 1)) ≤ h := by
      rw [intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalNode_succ_sub]
      nlinarith [hh_nn, hK_bd (t k) (hsub (left_mem_Icc.mpr hle)),
        hK_bd (t (k + 1)) (hsub (right_mem_Icc.mpr hle))]
    dsimp only [err]; rw [abs_le]
    have hI0 : 0 ≤ ∫ s in t k..t (k + 1), |K s| :=
      intervalIntegral.integral_nonneg hle fun _ _ ↦ abs_nonneg _
    have hT0 := intervalIntegral.trapezoidalRule_nonneg (f := fun s ↦ |K s|) hle
      (abs_nonneg _) (abs_nonneg _)
    constructor <;> linarith
  have herr_smooth : ∀ k ∈ Finset.range N, ¬p k → err k ≤ 3 / 2 * h ^ 2 / 2 := fun k hk hnp ↦ by
    have hsub := hsub_Icc k (Finset.mem_range.mp hk)
    have hle := intervalIntegral.trapezoidalNode_mono zero_le_one N (Nat.le_succ k)
    simpa only [err, h, intervalIntegral.trapezoidalNode_succ_sub] using
      abs_integral_sub_trapezoidalRule_le_of_lipschitz hle (by norm_num)
        fun s₁ hs₁ s₂ hs₂ ↦ (abs_abs_sub_abs_le_abs_sub _ _).trans (by
          rcases lt_or_ge (t (k + 1)) x with hlt_x | hge
          · rw [hKL s₁ (hs₁.2.trans_lt hlt_x), hKL s₂ (hs₂.2.trans_lt hlt_x)]
            exact lipschitz_on_Icc_of_hasDerivAt (u := 0) (v := 1) (L := 3 / 2)
              (fun s _ ↦ (p3_deriv x s).1) (fun _ hs ↦ (p3_bounds hs).1)
              s₁ (hsub hs₁) s₂ (hsub hs₂)
          · have hgt_x := lt_of_not_ge fun hle_k ↦ hnp ⟨hle_k, hge⟩
            rw [hKR s₁ (hgt_x.trans_le hs₁.1), hKR s₂ (hgt_x.trans_le hs₂.1)]
            exact lipschitz_on_Icc_of_hasDerivAt (u := 0) (v := 1) (L := 3 / 2)
              (fun s _ ↦ (q3_deriv x s).1) (fun _ hs ↦ (q3_bounds hs).1)
              s₁ (hsub hs₁) s₂ (hsub hs₂))
  have hn_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine (abs_integral_sub_compositeTrapezoidal_le_sum zero_le_one hN hK_int).trans
    ((sum_filter_panel_le hh_nn (by positivity)
      (card_straddling_Icc_le_two zero_lt_one hN) herr_strad herr_smooth).trans_eq ?_)
  dsimp only [h]; rw [intervalIntegral.trapezoidalStep_def]; field_simp; ring

/-- Uniform $O(N^{-1})$ discrete $L^1$ quadrature convergence for `|ODE.clampedBeamGreen3 x ·|`
with explicit constant `11 / 4` for all `x : ℝ`. -/
theorem abs_integral_abs_sub_compositeTrapezoidal_clampedBeamGreen3_le (x : ℝ) {N : ℕ}
    (hN : 0 < N) : |(∫ s in (0 : ℝ)..1, |clampedBeamGreen3 x s|) -
        intervalIntegral.compositeTrapezoidal (fun s ↦ |clampedBeamGreen3 x s|) 0 1 N| ≤
      11 / (4 * (N : ℝ)) :=
  abs_integral_abs_sub_compositeTrapezoidal_green3_aux hN
    (intervalIntegrable_clampedBeamGreen3 x).abs (fun _ hs ↦ abs_clampedBeamGreen3_le (t := x) hs)
    (fun _ hlt ↦ by rw [clampedBeamGreen3_of_lt hlt]; dsimp only [p3])
    (fun _ hgt ↦ clampedBeamGreen3_eq_q3 hgt.le)

/-- Uniform $O(N^{-1})$ discrete $L^1$ quadrature convergence for `|ODE.clampedBeamGreen3Star x ·|`
with explicit constant `11 / 4` for all `x : ℝ`. -/
theorem abs_integral_abs_sub_compositeTrapezoidal_clampedBeamGreen3Star_le (x : ℝ) {N : ℕ}
    (hN : 0 < N) : |(∫ s in (0 : ℝ)..1, |clampedBeamGreen3Star x s|) -
        intervalIntegral.compositeTrapezoidal (fun s ↦ |clampedBeamGreen3Star x s|) 0 1 N| ≤
      11 / (4 * (N : ℝ)) :=
  abs_integral_abs_sub_compositeTrapezoidal_green3_aux hN
    (intervalIntegrable_clampedBeamGreen3Star x).abs
    (fun _ hs ↦ abs_clampedBeamGreen3Star_le (t := x) hs)
    (fun _ hlt ↦ by rw [clampedBeamGreen3Star_of_lt hlt]; dsimp only [p3])
    (fun _ hgt ↦ clampedBeamGreen3Star_eq_q3 hgt)

/-- Discrete $L^1$ composite-trapezoidal upper bound for `ODE.clampedBeamGreen0`. -/
theorem compositeTrapezoidal_abs_clampedBeamGreen0_le {x : ℝ} {N : ℕ} (hx : x ∈ Icc 0 1)
    (hN : 0 < N) : intervalIntegral.compositeTrapezoidal (fun s ↦ |clampedBeamGreen0 x s|) 0 1 N ≤
      1 / 384 + 1 / (64 * (N : ℝ)) := by
  linarith [integral_abs_clampedBeamGreen0_le hx,
    (abs_le.mp (abs_integral_abs_sub_compositeTrapezoidal_clampedBeamGreen0_le hx hN)).1]

/-- Discrete $L^1$ composite-trapezoidal upper bound for `ODE.clampedBeamGreen1`. -/
theorem compositeTrapezoidal_abs_clampedBeamGreen1_le {x : ℝ} {N : ℕ} (hx : x ∈ Icc 0 1)
    (hN : 0 < N) : intervalIntegral.compositeTrapezoidal (fun s ↦ |clampedBeamGreen1 x s|) 0 1 N ≤
      1 / (72 * Real.sqrt 3) + 1 / (24 * (N : ℝ)) := by
  linarith [integral_abs_clampedBeamGreen1_le hx,
    (abs_le.mp (abs_integral_abs_sub_compositeTrapezoidal_clampedBeamGreen1_le hx hN)).1]

/-- Discrete $L^1$ composite-trapezoidal upper bound for `ODE.clampedBeamGreen2`. -/
theorem compositeTrapezoidal_abs_clampedBeamGreen2_le {x : ℝ} {N : ℕ} (hx : x ∈ Icc 0 1)
    (hN : 0 < N) : intervalIntegral.compositeTrapezoidal (fun s ↦ |clampedBeamGreen2 x s|) 0 1 N ≤
      1 / 12 + 1 / (2 * (N : ℝ)) := by
  linarith [integral_abs_clampedBeamGreen2_le hx,
    (abs_le.mp (abs_integral_abs_sub_compositeTrapezoidal_clampedBeamGreen2_le hx hN)).1]

/-- Discrete $L^1$ composite-trapezoidal upper bound for `ODE.clampedBeamGreen3Star`. -/
theorem compositeTrapezoidal_abs_clampedBeamGreen3Star_le {x : ℝ} {N : ℕ} (hx : x ∈ Icc 0 1)
    (hN : 0 < N) :
    intervalIntegral.compositeTrapezoidal (fun s ↦ |clampedBeamGreen3Star x s|) 0 1 N ≤
      1 / 2 + 11 / (4 * (N : ℝ)) := by
  linarith [integral_abs_clampedBeamGreen3Star_le hx,
    (abs_le.mp (abs_integral_abs_sub_compositeTrapezoidal_clampedBeamGreen3Star_le x hN)).1]

end DiscreteL1

/-! ### 5. Exact $1/(4N)$ Quadrature Error Witnesses -/

section Witnesses

private lemma compositeTrapezoidal_cubic_unit {N : ℕ} (hN : 0 < N) :
    intervalIntegral.compositeTrapezoidal (fun s : ℝ ↦ s ^ 2 * (3 - 2 * s)) 0 1 N = 1 / 2 := by
  let p : ℝ → ℝ := fun s ↦ s ^ 2 * (3 - 2 * s); let t := intervalIntegral.trapezoidalNode 0 1 N
  let g : ℕ → ℝ := fun k ↦ intervalIntegral.trapezoidalRule p (t k) (t (k + 1))
  have hn0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have ht_symm : ∀ k ≤ N, 1 - t k = t (N - k) := fun k hk ↦ by
    dsimp only [t]; rw [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalNode_def,
      intervalIntegral.trapezoidalStep_def, Nat.cast_sub hk]; field_simp; ring
  have hpair : ∀ k < N, g k + g (N - 1 - k) = 1 / (N : ℝ) := fun k hk ↦ by
    have h1 := ht_symm k hk.le; have h2 := ht_symm (k + 1) hk; dsimp only [g]
    rw [intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalRule_def,
      intervalIntegral.trapezoidalNode_succ_sub 0 1 N k,
      intervalIntegral.trapezoidalNode_succ_sub 0 1 N (N - 1 - k),
      intervalIntegral.trapezoidalStep_def, show N - 1 - k + 1 = N - k by omega,
      show N - 1 - k = N - (k + 1) by omega, ← h1, ← h2]
    dsimp only [p]; ring_nf
  have h2sum : 2 * intervalIntegral.compositeTrapezoidal p 0 1 N = 1 := by
    rw [intervalIntegral.compositeTrapezoidal_def, two_mul]
    conv_lhs => rhs; rw [← Finset.sum_range_reflect g N]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k hk ↦ hpair k (Finset.mem_range.mp hk)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  linarith

/-- Exact boundary quadrature error witness: for all `N ≥ 1`,
`compositeTrapezoidal (clampedBeamGreen3Star 0) 0 1 N - clampedBeamOp3 (fun _ ↦ 1) 0 =
1 / (4 * N)`. -/
theorem compositeTrapezoidal_clampedBeamGreen3Star_zero_sub {N : ℕ} (hN : 0 < N) :
    intervalIntegral.compositeTrapezoidal (clampedBeamGreen3Star 0) 0 1 N -
      clampedBeamOp3 (fun _ ↦ 1) 0 = 1 / (4 * (N : ℝ)) := by
  let p : ℝ → ℝ := fun s ↦ s ^ 2 * (3 - 2 * s); let t := intervalIntegral.trapezoidalNode 0 1 N
  have hsum_G : ∑ k ∈ Finset.Ico 1 N, clampedBeamGreen3Star 0 (t k) =
      (∑ k ∈ Finset.Ico 1 N, p (t k)) - ((N - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl fun k hk ↦ clampedBeamGreen3Star_of_gt (by
      simpa only [t, intervalIntegral.trapezoidalNode_zero] using
        trapezoidalNode_strictMono zero_lt_one hN (Finset.mem_Ico.mp hk).1),
      Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  have hdiff_T : intervalIntegral.compositeTrapezoidal (clampedBeamGreen3Star 0) 0 1 N -
      intervalIntegral.compositeTrapezoidal p 0 1 N = -(1 : ℝ) + 1 / (4 * (N : ℝ)) := by
    have hn0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico
        (clampedBeamGreen3Star 0) 0 1 hN.ne',
      intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico p 0 1 hN.ne', hsum_G,
      clampedBeamGreen3Star_self, clampedBeamGreen3Star_of_gt zero_lt_one,
      intervalIntegral.trapezoidalStep_def, Nat.cast_sub hN]; field_simp; ring
  linarith [compositeTrapezoidal_cubic_unit hN,
    clampedBeamOp3_const_one (left_mem_Icc.mpr zero_le_one)]

/-- Exact off-grid quadrature error witness: for all `m : ℕ` and `N = 4 * m + 1`,
`compositeTrapezoidal (clampedBeamGreen3Star (1 / 4)) 0 1 N -
clampedBeamOp3 (fun _ ↦ 1) (1 / 4) = 1 / (4 * N)`. -/
theorem compositeTrapezoidal_clampedBeamGreen3Star_quarter_sub (m : ℕ) :
    let N := 4 * m + 1
    intervalIntegral.compositeTrapezoidal (clampedBeamGreen3Star (1 / 4)) 0 1 N -
      clampedBeamOp3 (fun _ ↦ 1) (1 / 4) = 1 / (4 * (N : ℝ)) := by
  intro N; have hN : 0 < N := Nat.succ_pos _; have hn_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_eq : (N : ℝ) = 4 * (m : ℝ) + 1 := by dsimp only [N]; push_cast; ring
  let p : ℝ → ℝ := fun s ↦ s ^ 2 * (3 - 2 * s); let t := intervalIntegral.trapezoidalNode 0 1 N
  have ht_val : ∀ k : ℕ, t k = (k : ℝ) / (N : ℝ) := fun k ↦ by
    dsimp only [t]; rw [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def]
    ring
  have hsum_L : ∑ k ∈ Finset.Ico 1 (m + 1), clampedBeamGreen3Star (1 / 4) (t k) =
      ∑ k ∈ Finset.Ico 1 (m + 1), p (t k) := Finset.sum_congr rfl fun k hk ↦ by
    have hkm : (k : ℝ) ≤ m := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2)
    rw [clampedBeamGreen3Star_of_lt
      (by rw [ht_val, div_lt_div_iff₀ hn_pos (by norm_num)]; linarith)]
  have hsum_R : ∑ k ∈ Finset.Ico (m + 1) N, clampedBeamGreen3Star (1 / 4) (t k) =
      (∑ k ∈ Finset.Ico (m + 1) N, p (t k)) - ((3 * m : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl fun k hk ↦ by
        have hmk : (m : ℝ) + 1 ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
        exact clampedBeamGreen3Star_of_gt
          (by rw [ht_val, div_lt_div_iff₀ (by norm_num) hn_pos]; linarith),
      Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      show N - (m + 1) = 3 * m by dsimp only [N]; omega]
  have hsum_G : ∑ k ∈ Finset.Ico 1 N, clampedBeamGreen3Star (1 / 4) (t k) =
      (∑ k ∈ Finset.Ico 1 N, p (t k)) - ((3 * m : ℕ) : ℝ) := by
    have hm1 : m + 1 ≤ N := by dsimp only [N]; omega
    rw [← Finset.sum_Ico_consecutive (fun k ↦ clampedBeamGreen3Star (1 / 4) (t k))
        (Nat.le_add_left 1 m) hm1,
      ← Finset.sum_Ico_consecutive (fun k ↦ p (t k)) (Nat.le_add_left 1 m) hm1, hsum_L, hsum_R]
    ring
  have hdiff_T : intervalIntegral.compositeTrapezoidal (clampedBeamGreen3Star (1 / 4)) 0 1 N -
      intervalIntegral.compositeTrapezoidal p 0 1 N = -(3 * (m : ℝ) + 1 / 2) / (N : ℝ) := by
    rw [intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico
        (clampedBeamGreen3Star (1 / 4)) 0 1 hN.ne',
      intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico p 0 1 hN.ne', hsum_G,
      clampedBeamGreen3Star_of_lt (by norm_num), clampedBeamGreen3Star_of_gt (by norm_num),
      intervalIntegral.trapezoidalStep_def]
    push_cast; field_simp; ring
  exact (show intervalIntegral.compositeTrapezoidal (clampedBeamGreen3Star (1 / 4)) 0 1 N -
      clampedBeamOp3 (fun _ ↦ 1) (1 / 4) =
      (1 / 2 : ℝ) + -(3 * (m : ℝ) + 1 / 2) / (N : ℝ) - -(1 / 4 : ℝ) by
      linarith [compositeTrapezoidal_cubic_unit hN,
        clampedBeamOp3_const_one (⟨by norm_num, by norm_num⟩ : (1 / 4 : ℝ) ∈ Icc 0 1)]).trans
    (by field_simp; rw [hN_eq]; ring)

end Witnesses

end ODE
