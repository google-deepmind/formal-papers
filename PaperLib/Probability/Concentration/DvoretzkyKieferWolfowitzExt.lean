/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Tactic.FinCases
import TauCeti.Probability.Quantile

/-!
# Dvoretzky--Kiefer--Wolfowitz--Massart Empirical Distribution Inequalities

This module proves the sharp one-sided and two-sided Dvoretzky--Kiefer--Wolfowitz--Massart
inequalities for empirical distribution functions under standard Lean axioms, valid for every
sample size $N \ge 1$ and every deviation threshold $\lambda \ge 0$:

1. **One-sided uniform inequality** (`ProbabilityTheory.one_sided_dkw_uniform`,
   `ProbabilityTheory.one_sided_dkw_uniform_Iic`): for mutually independent $\mathrm{Unif}[0, 1]$
   random variables $U_1, \dots, U_N$ and any $\lambda \ge 0$,
   \[
     \mu\Bigl\{\omega : \sqrt{N} \sup_{t \in [0, 1]}
       \Bigl(\frac{1}{N}\sum_{i=1}^N \mathbf{1}_{U_i(\omega) \le t} - t\Bigr) > \lambda\Bigr\}
     \le \exp(-2\lambda^2).
   \]
   The proof constructs an explicit nonnegative product martingale
   $M_s(V) = \prod_{i=1}^N \bigl(q\,\mathbf{1}_{V_i \le s} + \frac{1 - q s}{1 - s}\,
   \mathbf{1}_{V_i > s}\bigr)$ for $V_i = 1 - U_i$ with an explicit parameter
   $q = q(\varepsilon) \in (0, 1)$, applies Doob's maximal inequality (`MeasureTheory.maximal_ineq`)
   on finite increasing rational grids, and exhausts $\mathbb{Q} \cap (\varepsilon, 1)$.
2. **Super-uniform and general-distribution corollaries**
   (`ProbabilityTheory.one_sided_dkw_superUniform`, `ProbabilityTheory.one_sided_dkw_general`,
   `ProbabilityTheory.two_sided_dkw_general`): inverse-transform quantile coupling via
   `MeasureTheory.Measure.measurePreserving_quantile` extends the bound to independent
   super-uniform variables and to arbitrary i.i.d. real-valued random variables (including laws
   with atoms), yielding the sharp two-sided constant $2 \exp(-2\lambda^2)$.
3. **Sharpness witness** (`ProbabilityTheory.exists_dependent_uniform_refuting_dkw`): dropping
   independence refutes the inequality already for $N = 2$ with $U_0 = U_1 \sim \mathrm{Unif}[0, 1]$
   and $\lambda = \sqrt{2}/2$, where the exceedance probability $1/2$ strictly exceeds $e^{-1}$.

## Main declarations

* `ProbabilityTheory.one_sided_dkw_uniform`: sharp one-sided DKW inequality for independent
  $\mathrm{Unif}[0, 1]$ random variables (`μ.map (U i) = volume.restrict (Set.Icc 0 1)`).
* `ProbabilityTheory.one_sided_dkw_uniform_Iic`: equivalent formulation assuming the pointwise
  uniform CDF $\mu\{U_i \le x\} = \max(0, \min(x, 1))$.
* `ProbabilityTheory.one_sided_dkw_superUniform`: sharp one-sided DKW inequality for independent
  super-uniform random variables.
* `ProbabilityTheory.one_sided_dkw_general`: sharp one-sided DKW inequality for i.i.d. real-valued
  random variables with arbitrary common distribution.
* `ProbabilityTheory.two_sided_dkw_general`: sharp two-sided DKW--Massart inequality with constant
  $2$ for i.i.d. real-valued random variables.
* `ProbabilityTheory.exists_dependent_uniform_refuting_dkw`: sharpness counterexample when
  independence is dropped.

## References

* Romain Périer, Gilles Blanchard, Sebastian Döhler, Guillermo Durand, Etienne Roquain,
  *Confidence envelopes for the false discoveries with heterogeneous data*, arXiv:2604.11812
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Analytic lower bound for the product martingale exponent -/

section AnalyticBound

/-- Denominator $D(x) = x e^x - e^x + 1$ appearing in the optimal martingale parameter. -/
private noncomputable def dkwDen (x : ℝ) : ℝ :=
  x * Real.exp x - Real.exp x + 1

private lemma hasDerivAt_dkwDen (t : ℝ) : HasDerivAt dkwDen (t * Real.exp t) t := by
  unfold dkwDen
  have h1 := ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_exp t)).fun_sub (Real.hasDerivAt_exp t)
  convert h1.fun_add (hasDerivAt_const t (1 : ℝ)) using 1
  ring

private lemma dkwDen_pos {x : ℝ} (hx : 0 < x) : 0 < dkwDen x := by
  have hmono : StrictMonoOn dkwDen (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hasDerivAt_dkwDen t).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hasDerivAt_dkwDen t).deriv]
        exact mul_pos ht (Real.exp_pos t))
  simpa [dkwDen] using hmono self_mem_Ici hx.le hx

private lemma sq_div_two_le_dkwDen {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ dkwDen x := by
  let g : ℝ → ℝ := fun t ↦ dkwDen t - t ^ 2 / 2
  have hg' : ∀ t : ℝ, HasDerivAt g (t * (Real.exp t - 1)) t := fun t ↦ by
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
    convert (hasDerivAt_dkwDen t).fun_sub h2 using 1; ring
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hg' t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg' t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hg' t).deriv]
        exact mul_nonneg ht.le (sub_nonneg.mpr (Real.one_le_exp ht.le)))
  have hge : 0 ≤ g x := by simpa [g, dkwDen] using hmono self_mem_Ici hx hx
  dsimp only [g] at hge
  linarith

private lemma dkwAux_poly_pos {u : ℝ} (hu : 0 < u) :
    0 < (u - 2) * Real.exp u + u + 2 := by
  let p : ℝ → ℝ := fun t ↦ (t - 2) * Real.exp t + t + 2
  have hp' : ∀ t : ℝ, HasDerivAt p (dkwDen t) t := fun t ↦ by
    have h1 := ((hasDerivAt_id' t).fun_sub (hasDerivAt_const t (2 : ℝ))).fun_mul
      (Real.hasDerivAt_exp t)
    convert (h1.fun_add (hasDerivAt_id' t)).fun_add (hasDerivAt_const t (2 : ℝ)) using 1
    dsimp only [dkwDen]; ring
  have hp_mono : StrictMonoOn p (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun s _ ↦ (hp' s).continuousAt.continuousWithinAt)
      (fun s hs ↦ by rw [interior_Ici] at hs; rw [(hp' s).deriv]; exact dkwDen_pos hs)
  simpa [p] using hp_mono self_mem_Ici hu.le hu

/-- The Bernoulli generating function $\phi(u) = u / (e^u - 1)$ achieves its global minimum on
$(0, \infty)$ under the linear drift $u \mapsto A \phi(u) + (x / 4) u$ at $u = x$. -/
private lemma dkw_bernoulli_min {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    let A := x * (Real.exp x - 1) ^ 2 / (4 * dkwDen x)
    A * (x / (Real.exp x - 1)) + (x / 4) * x ≤ A * (u / (Real.exp u - 1)) + (x / 4) * u := by
  intro A
  have hDpos : 0 < dkwDen x := dkwDen_pos hx
  have hApos : 0 < A := div_pos
    (mul_pos hx (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)))) (by linarith)
  let φ : ℝ → ℝ := fun t ↦ t / (Real.exp t - 1)
  let φ' : ℝ → ℝ := fun t ↦ -dkwDen t / (Real.exp t - 1) ^ 2
  have hφ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hne : Real.exp t - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
    convert (hasDerivAt_id' t).fun_div
      ((Real.hasDerivAt_exp t).fun_sub (hasDerivAt_const t 1)) hne using 1
    dsimp only [φ', dkwDen]; ring
  have hφ'_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt φ' (Real.exp t * ((t - 2) * Real.exp t + t + 2) / (Real.exp t - 1) ^ 3) t :=
    fun t ht ↦ by
      have hne : Real.exp t - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
      have hden : HasDerivAt (fun s ↦ (Real.exp s - 1) ^ 2)
          (2 * (Real.exp t - 1) * Real.exp t) t := by
        convert ((Real.hasDerivAt_exp t).fun_sub (hasDerivAt_const t (1 : ℝ))).fun_pow 2 using 1
        ring
      convert (hasDerivAt_dkwDen t).fun_neg.fun_div hden (pow_ne_zero 2 hne) using 1
      unfold dkwDen; field_simp [hne]; ring
  have hφ'_mono : StrictMonoOn φ' (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht ↦ (hφ'_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioi] at ht; rw [(hφ'_deriv t ht).deriv]
        exact div_pos (mul_pos (Real.exp_pos t) (dkwAux_poly_pos ht))
          (pow_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)) 3))
  let ψ : ℝ → ℝ := fun t ↦ A * φ t + (x / 4) * t
  have hψ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt ψ (A * φ' t + x / 4) t := fun t ht ↦ by
    convert ((hφ_deriv t ht).const_mul A).fun_add ((hasDerivAt_id' t).const_mul (x / 4)) using 1
    ring
  have hcrit : A * φ' x + x / 4 = 0 := by
    have hne : Real.exp x - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
    dsimp only [A, φ']; field_simp [hne, hDpos.ne']; ring
  rcases le_total u x with hux | hxu
  · exact antitoneOn_of_deriv_nonpos (convex_Ioc 0 x)
      (fun t ht ↦ (hψ_deriv t ht.1).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioc] at ht
        exact (hψ_deriv t ht.1).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioc] at ht; rw [(hψ_deriv t ht.1).deriv, ← hcrit]
        nlinarith [hφ'_mono ht.1 hx ht.2])
      ⟨hu, hux⟩ ⟨hx, le_rfl⟩ hux
  · exact monotoneOn_of_deriv_nonneg (convex_Ici x)
      (fun t ht ↦ (hψ_deriv t (hx.trans_le ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact (hψ_deriv t (hx.trans ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hψ_deriv t (hx.trans ht)).deriv, ← hcrit]
        nlinarith [hφ'_mono hx (hx.trans ht) ht])
      self_mem_Ici hxu hxu

private lemma dkwFactor_poly_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (x ^ 2 - x - 1) * Real.exp (2 * x) + (x ^ 2 + x + 2) * Real.exp x - 1 := by
  let g : ℝ → ℝ := fun t ↦ (t ^ 2 - t - 1) * Real.exp (2 * t) + (t ^ 2 + t + 2) * Real.exp t - 1
  let h : ℝ → ℝ := fun t ↦ (2 * t ^ 2 - 3) * Real.exp t + (t ^ 2 + 3 * t + 3)
  let h' : ℝ → ℝ := fun t ↦ (2 * t ^ 2 + 4 * t - 3) * Real.exp t + (2 * t + 3)
  have nonneg_of_deriv {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0) (hd : ∀ t, HasDerivAt f (f' t) t)
      (hpos : ∀ t, 0 < t → 0 ≤ f' t) : ∀ t, 0 ≤ t → 0 ≤ f t := fun t ht ↦
    hf0.trans (monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [interior_Ici] at hs; rw [(hd s).deriv]; exact hpos s hs)
      self_mem_Ici ht ht)
  have hh'' : ∀ t : ℝ, HasDerivAt h' ((2 * t ^ 2 + 8 * t + 1) * Real.exp t + 2) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2 + 4 * s - 3) (4 * t + 4) t := by
      convert (((hasDerivAt_pow 2 t).const_mul 2).fun_add
        ((hasDerivAt_id' t).const_mul 4)).fun_sub (hasDerivAt_const t 3) using 1; ring
    have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s + 3) 2 t := by
      convert ((hasDerivAt_id' t).const_mul 2).fun_add (hasDerivAt_const t 3) using 1; ring
    convert (h1.fun_mul (Real.hasDerivAt_exp t)).fun_add h3 using 1; ring
  have hh'_nonneg := nonneg_of_deriv (by simp [h']) hh'' fun s hs ↦ by
    have hpos : 0 < 2 * s ^ 2 + 8 * s + 1 := by nlinarith
    linarith [mul_pos hpos (Real.exp_pos s)]
  have hh' : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2 - 3) (4 * t) t := by
      convert ((hasDerivAt_pow 2 t).const_mul 2).fun_sub (hasDerivAt_const t 3) using 1; ring
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 3 * s + 3) (2 * t + 3) t := by
      convert ((hasDerivAt_pow 2 t).fun_add ((hasDerivAt_id' t).const_mul 3)).fun_add
        (hasDerivAt_const t 3) using 1; ring
    convert (h1.fun_mul (Real.hasDerivAt_exp t)).fun_add h3 using 1; dsimp only [h']; ring
  have hh_nonneg := nonneg_of_deriv (by simp [h]) hh' fun s hs ↦ hh'_nonneg s hs.le
  have hg' : ∀ t : ℝ, HasDerivAt g (Real.exp t * h t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 - s - 1) (2 * t - 1) t := by
      convert ((hasDerivAt_pow 2 t).fun_sub (hasDerivAt_id' t)).fun_sub
        (hasDerivAt_const t 1) using 1; ring
    have he2 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
      convert ((hasDerivAt_id' t).const_mul 2).exp using 1; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + s + 2) (2 * t + 1) t := by
      convert ((hasDerivAt_pow 2 t).fun_add (hasDerivAt_id' t)).fun_add
        (hasDerivAt_const t 2) using 1; ring
    convert ((h1.fun_mul he2).fun_add (h2.fun_mul (Real.hasDerivAt_exp t))).fun_sub
      (hasDerivAt_const t 1) using 1
    dsimp only [h]
    rw [show Real.exp (2 * t) = Real.exp t * Real.exp t by rw [two_mul, Real.exp_add]]
    ring
  exact nonneg_of_deriv (by simp [g]; norm_num) hg'
    (fun s hs ↦ mul_nonneg (Real.exp_pos s).le (hh_nonneg s hs.le)) x hx

/-- At $x = 4\varepsilon > 0$, the minimum martingale exponent is at least
$x^2 / 8 = 2\varepsilon^2$. -/
private lemma dkw_min_exponent_ge {x : ℝ} (hx : 0 < x) :
    let A := x * (Real.exp x - 1) ^ 2 / (4 * dkwDen x)
    x ^ 2 / 8 ≤ x ^ 3 * Real.exp x / (4 * dkwDen x) - Real.log (1 + A) := by
  let N : ℝ → ℝ := fun t ↦ 4 * dkwDen t + t * (Real.exp t - 1) ^ 2
  let f : ℝ → ℝ := fun t ↦
    t ^ 3 * Real.exp t / (4 * dkwDen t) - Real.log (N t / (4 * dkwDen t)) - t ^ 2 / 8
  have hNpos : ∀ t : ℝ, 0 < t → 0 < N t := fun t ht ↦ by
    dsimp only [N]
    have h1 : 0 < 4 * dkwDen t := mul_pos (by norm_num) (dkwDen_pos ht)
    have h2 : 0 ≤ t * (Real.exp t - 1) ^ 2 := mul_nonneg ht.le (sq_nonneg _)
    linarith
  have hf_eq : ∀ t : ℝ, 0 < t →
      f t = t ^ 3 * Real.exp t / (4 * dkwDen t) -
        Real.log (1 + t * (Real.exp t - 1) ^ 2 / (4 * dkwDen t)) - t ^ 2 / 8 := fun t ht ↦ by
    have hDne : 4 * dkwDen t ≠ 0 := (mul_pos (by norm_num) (dkwDen_pos ht)).ne'
    dsimp only [f, N]; rw [add_div, div_self hDne]
  have hf_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt f
        ((t * Real.exp t + t - 2 * Real.exp t + 2) ^ 2 *
          ((t ^ 2 - t - 1) * Real.exp (2 * t) + (t ^ 2 + t + 2) * Real.exp t - 1) /
          (4 * dkwDen t ^ 2 * N t)) t := fun t ht ↦ by
    have hDpos : 0 < dkwDen t := dkwDen_pos ht
    have hDne : dkwDen t ≠ 0 := hDpos.ne'
    have h4Dne : 4 * dkwDen t ≠ 0 := (mul_pos (by norm_num) hDpos).ne'
    have hNne : N t ≠ 0 := (hNpos t ht).ne'
    have h4D' : HasDerivAt (fun s ↦ 4 * dkwDen s) (4 * t * Real.exp t) t := by
      convert (hasDerivAt_dkwDen t).const_mul (4 : ℝ) using 1; ring
    have hterm1 : HasDerivAt (fun s ↦ s ^ 3 * Real.exp s / (4 * dkwDen s))
        (((3 * t ^ 2 + t ^ 3) * Real.exp t * (4 * dkwDen t) -
          t ^ 3 * Real.exp t * (4 * t * Real.exp t)) / (4 * dkwDen t) ^ 2) t := by
      have hnum : HasDerivAt (fun s ↦ s ^ 3 * Real.exp s) ((3 * t ^ 2 + t ^ 3) * Real.exp t) t := by
        convert (hasDerivAt_pow 3 t).fun_mul (Real.hasDerivAt_exp t) using 1; ring
      exact hnum.fun_div h4D' h4Dne
    have hN' : HasDerivAt N
        (4 * t * Real.exp t + (Real.exp t - 1) ^ 2 + 2 * t * (Real.exp t - 1) * Real.exp t) t := by
      have hsq : HasDerivAt (fun s ↦ (Real.exp s - 1) ^ 2)
          (2 * (Real.exp t - 1) * Real.exp t) t := by
        convert ((Real.hasDerivAt_exp t).fun_sub (hasDerivAt_const t (1 : ℝ))).fun_pow 2 using 1
        ring
      convert h4D'.fun_add ((hasDerivAt_id' t).fun_mul hsq) using 1; ring
    have hlog := (hN'.fun_div h4D' h4Dne).log (div_ne_zero hNne h4Dne)
    have hterm3 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 8) (t / 4) t := by
      convert (hasDerivAt_pow 2 t).div_const (8 : ℝ) using 1; ring
    convert (hterm1.fun_sub hlog).fun_sub hterm3 using 1
    have hexp2 : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [two_mul, Real.exp_add]
    rw [hexp2]
    field_simp [hDne, hNne, h4Dne]
    dsimp only [N, dkwDen]
    ring
  have hf_mono : MonotoneOn f (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioi] at ht
        exact (hf_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Ioi] at ht; rw [(hf_deriv t ht).deriv]
        exact div_nonneg
          (mul_nonneg (sq_nonneg _) (dkwFactor_poly_nonneg ht.le))
          (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hNpos t ht).le))
  have hf_tendsto : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t ^ 3 * Real.exp t / (4 * dkwDen t)) (𝓝[>] 0) (𝓝 0) := by
      have hub : Tendsto (fun t : ℝ ↦ t * Real.exp t / 2) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ ↦ t * Real.exp t / 2) := by fun_prop
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
        (eventually_nhdsWithin_of_forall fun t ht ↦
          div_nonneg (mul_nonneg (pow_nonneg ht.le 3) (Real.exp_pos t).le)
            (mul_nonneg (by norm_num) (dkwDen_pos ht).le))
        (eventually_nhdsWithin_of_forall fun t ht ↦ by
          have ht0 : 0 < t := ht
          have hlb := sq_div_two_le_dkwDen ht0.le
          have hDpos := dkwDen_pos ht0
          rw [div_le_div_iff₀ (mul_pos (by norm_num) hDpos) (by norm_num : (0 : ℝ) < 2)]
          have h2 : 2 * t ^ 2 ≤ 4 * dkwDen t := by linarith
          have h3 : t ^ 3 * Real.exp t * 2 = (t * Real.exp t) * (2 * t ^ 2) := by ring
          nlinarith [mul_pos ht0 (Real.exp_pos t)])
    have hA_tend : Tendsto (fun t : ℝ ↦ t * (Real.exp t - 1) ^ 2 / (4 * dkwDen t))
        (𝓝[>] 0) (𝓝 0) := by
      have hexp_slope : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.exp t - 1)) (𝓝[>] 0) (𝓝 1) := by
        simpa [Real.exp_zero] using (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
      have hexp_zero : Tendsto (fun t : ℝ ↦ Real.exp t - 1) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ ↦ Real.exp t - 1) := by fun_prop
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have hub : Tendsto (fun t : ℝ ↦ (t⁻¹ * (Real.exp t - 1)) * (Real.exp t - 1) / 2)
          (𝓝[>] 0) (𝓝 0) := by
        simpa using (hexp_slope.mul hexp_zero).div_const (2 : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
        (eventually_nhdsWithin_of_forall fun t ht ↦
          div_nonneg (mul_nonneg ht.le (sq_nonneg _))
            (mul_nonneg (by norm_num) (dkwDen_pos ht).le))
        (eventually_nhdsWithin_of_forall fun t ht ↦ by
          have ht0 : 0 < t := ht
          have hlb := sq_div_two_le_dkwDen ht0.le
          have hDpos := dkwDen_pos ht0
          rw [show (t⁻¹ * (Real.exp t - 1)) * (Real.exp t - 1) / 2 =
            (Real.exp t - 1) ^ 2 / (2 * t) by field_simp [ht0.ne']]
          rw [div_le_div_iff₀ (mul_pos (by norm_num) hDpos) (mul_pos (by norm_num) ht0)]
          nlinarith [sq_nonneg (Real.exp t - 1)])
    have hlog_tend : Tendsto (fun t : ℝ ↦ Real.log (N t / (4 * dkwDen t))) (𝓝[>] 0) (𝓝 0) := by
      have hev : (fun t : ℝ ↦ Real.log (N t / (4 * dkwDen t))) =ᶠ[𝓝[>] 0]
          (fun t : ℝ ↦ Real.log (1 + t * (Real.exp t - 1) ^ 2 / (4 * dkwDen t))) :=
        eventually_nhdsWithin_of_forall fun t ht ↦ by
          have hDne : 4 * dkwDen t ≠ 0 := (mul_pos (by norm_num) (dkwDen_pos ht)).ne'
          dsimp only [N]; rw [add_div, div_self hDne]
      refine Tendsto.congr' hev.symm ?_
      have h1A : Tendsto (fun t : ℝ ↦ 1 + t * (Real.exp t - 1) ^ 2 / (4 * dkwDen t))
          (𝓝[>] 0) (𝓝 1) := by simpa using tendsto_const_nhds.add hA_tend
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp h1A
    have h3 : Tendsto (fun t : ℝ ↦ t ^ 2 / 8) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ t ^ 2 / 8) := by fun_prop
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa [f] using (h1.sub hlog_tend).sub h3
  have hf_nonneg : 0 ≤ f x := by
    refine le_of_tendsto hf_tendsto ?_
    filter_upwards [Ioo_mem_nhdsGT hx] with t ht
    exact hf_mono ht.1 hx ht.2.le
  rw [hf_eq x hx] at hf_nonneg
  dsimp only
  linarith

/-- Main analytic inequality for the DKW product martingale: for every $\varepsilon \in (0, 1)$,
there exists $q \in (0, 1)$ such that for all $s \in [\varepsilon, 1)$, $N \ge 1$, and
$k \in \{0, \dots, N\}$ with $k \le N(s - \varepsilon)$,
$\exp(2 N \varepsilon^2) \le \bigl(\frac{1 - q s}{1 - s}\bigr)^{N - k} q^k$. -/
private lemma exists_dkw_martingale_param {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ q : ℝ, q ∈ Ioo (0 : ℝ) 1 ∧
      ∀ (N k : ℕ) {s : ℝ}, s ∈ Ico ε 1 → k ≤ N → (k : ℝ) ≤ (N : ℝ) * (s - ε) →
        Real.exp (2 * (N : ℝ) * ε ^ 2) ≤ ((1 - q * s) / (1 - s)) ^ (N - k) * q ^ k := by
  set x : ℝ := 4 * ε
  have hx : 0 < x := by linarith
  have hDpos : 0 < dkwDen x := dkwDen_pos hx
  set A : ℝ := x * (Real.exp x - 1) ^ 2 / (4 * dkwDen x)
  have hApos : 0 < A :=
    div_pos (mul_pos hx (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)))) (by linarith)
  set q : ℝ := (1 + A)⁻¹
  have hq0 : 0 < q := inv_pos.mpr (by linarith)
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  refine ⟨q, ⟨hq0, hq1⟩, fun N k s hs hkN hk ↦ ?_⟩
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hratio_gt_one : 1 < (1 - q * s) / (1 - s) := by
    rw [one_lt_div h1s]; have hs0 : 0 < s := hε0.trans_le hs.1; nlinarith
  have hratio_pos : 0 < (1 - q * s) / (1 - s) := zero_lt_one.trans hratio_gt_one
  set r : ℝ := (1 - q * s) / (q * (1 - s))
  have hr_gt_one : 1 < r := by
    dsimp only [r]; rw [one_lt_div (mul_pos hq0 h1s)]; nlinarith
  set u : ℝ := Real.log r
  have hu : 0 < u := Real.log_pos hr_gt_one
  have hexp_u : Real.exp u = r := Real.exp_log (zero_lt_one.trans hr_gt_one)
  have hA_eq : (1 - q) / q = A := by
    dsimp only [q]
    have h1A : 1 + A ≠ 0 := by linarith
    field_simp [h1A]
    ring
  have h1s_eq : 1 - s = A / (Real.exp u - 1) := by
    have heu : Real.exp u - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)).ne'
    have hexp_sub : Real.exp u - 1 = A / (1 - s) := by
      rw [hexp_u]; dsimp only [r]; rw [← hA_eq]
      field_simp [hq0.ne', h1s.ne']; ring
    rw [hexp_sub]; field_simp [hApos.ne', h1s.ne']
  have hG_ge : 2 * ε ^ 2 ≤
      (1 - s + ε) * Real.log ((1 - q * s) / (1 - s)) + (s - ε) * Real.log q := by
    have hlog_ratio : Real.log ((1 - q * s) / (1 - s)) = Real.log q + u := by
      have hprod : (1 - q * s) / (1 - s) = q * r := by
        dsimp only [r]; field_simp [hq0.ne', h1s.ne']
      rw [hprod, Real.log_mul hq0.ne' (zero_lt_one.trans hr_gt_one).ne']
    have hG_eq : (1 - s + ε) * Real.log ((1 - q * s) / (1 - s)) + (s - ε) * Real.log q =
        A * (u / (Real.exp u - 1)) + ε * u - Real.log (1 + A) := by
      rw [hlog_ratio, show Real.log q = -Real.log (1 + A) by simp [q]]
      have h1 : (1 - s + ε) * (-Real.log (1 + A) + u) + (s - ε) * (-Real.log (1 + A)) =
          (1 - s) * u + ε * u - Real.log (1 + A) := by ring
      rw [h1, h1s_eq]; ring
    rw [hG_eq]
    have hmin := dkw_bernoulli_min hx hu
    have hge := dkw_min_exponent_ge hx
    have hval_eq : A * (x / (Real.exp x - 1)) + (x / 4) * x =
        x ^ 3 * Real.exp x / (4 * dkwDen x) := by
      dsimp only [A]
      have hene : Real.exp x - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
      field_simp [hene, hDpos.ne']; unfold dkwDen; ring
    have hεx : x / 4 = ε := by dsimp only [x]; ring
    have h2ε2 : x ^ 2 / 8 = 2 * ε ^ 2 := by dsimp only [x]; ring
    rw [hεx] at hmin; rw [h2ε2] at hge
    linarith
  have hlog_step : Real.log q ≤ Real.log ((1 - q * s) / (1 - s)) :=
    Real.log_le_log hq0 (hq1.le.trans hratio_gt_one.le)
  have hlog_lhs_le : 2 * (N : ℝ) * ε ^ 2 ≤
      ((N - k : ℕ) : ℝ) * Real.log ((1 - q * s) / (1 - s)) + (k : ℝ) * Real.log q := by
    rw [Nat.cast_sub hkN]
    have h1 : 2 * (N : ℝ) * ε ^ 2 ≤
        (N : ℝ) * ((1 - s + ε) * Real.log ((1 - q * s) / (1 - s)) + (s - ε) * Real.log q) := by
      linarith [mul_le_mul_of_nonneg_left hG_ge (Nat.cast_nonneg N)]
    have hdiff : ((N : ℝ) - (k : ℝ)) * Real.log ((1 - q * s) / (1 - s)) + (k : ℝ) * Real.log q -
        (N : ℝ) * ((1 - s + ε) * Real.log ((1 - q * s) / (1 - s)) + (s - ε) * Real.log q) =
        ((N : ℝ) * (s - ε) - (k : ℝ)) * (Real.log ((1 - q * s) / (1 - s)) - Real.log q) := by ring
    have hnonneg : 0 ≤ ((N : ℝ) * (s - ε) - (k : ℝ)) *
        (Real.log ((1 - q * s) / (1 - s)) - Real.log q) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hrhs_pos : 0 < ((1 - q * s) / (1 - s)) ^ (N - k) * q ^ k :=
    mul_pos (pow_pos hratio_pos _) (pow_pos hq0 _)
  rw [← Real.exp_log hrhs_pos, Real.log_mul (pow_pos hratio_pos _).ne' (pow_pos hq0 _).ne',
    Real.log_pow, Real.log_pow]
  exact Real.exp_le_exp.mpr hlog_lhs_le

end AnalyticBound

/-! ### Exact product martingale on `Unif(0, 1)^N` and Doob's maximal inequality -/

section ProductMartingale

private noncomputable def unifUnit : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

private noncomputable def prodUnif (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N ↦ unifUnit

private lemma isProbabilityMeasure_unifUnit : IsProbabilityMeasure unifUnit := by
  constructor
  rw [unifUnit, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma isProbabilityMeasure_prodUnif (N : ℕ) : IsProbabilityMeasure (prodUnif N) := by
  have := isProbabilityMeasure_unifUnit
  unfold prodUnif; infer_instance

private lemma empAvg_le_one {N : ℕ} (x : Fin N → ℝ) (t : ℝ) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i) ≤ 1 := by
  by_cases hN0 : N = 0
  · simp [hN0]
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    have hsum : ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i) ≤ (N : ℝ) :=
      (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ by
        by_cases h : x i ≤ t <;> simp [h]).trans (by simp)
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)).trans_eq
      (inv_mul_cancel₀ hNpos.ne')

private lemma unifUnit_real_Iic {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    unifUnit.real (Iic a) = a := by
  rw [unifUnit, measureReal_def, Measure.restrict_apply measurableSet_Iic,
    show Iic a ∩ Icc (0 : ℝ) 1 = Icc 0 a from Set.ext fun x ↦
      ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ha1⟩⟩,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ha0]

private lemma unifUnit_real_Ioi {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    unifUnit.real (Ioi a) = 1 - a := by
  rw [unifUnit, measureReal_def, Measure.restrict_apply measurableSet_Ioi,
    show Ioi a ∩ Icc (0 : ℝ) 1 = Ioc a 1 from Set.ext fun x ↦
      ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ha0.trans h1.le, h2⟩⟩,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr ha1)]

private lemma unifUnit_real_Ioc {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    unifUnit.real (Ioc a b) = b - a := by
  rw [unifUnit, measureReal_def, Measure.restrict_apply measurableSet_Ioc,
    show Ioc a b ∩ Icc (0 : ℝ) 1 = Ioc a b from Set.ext fun x ↦
      ⟨fun h ↦ h.1, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, ha0.trans h1.le, h2.trans hb1⟩⟩,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Single-coordinate martingale factor $m_{q, s}(v) = q\,\mathbf{1}_{v \le s} +
\frac{1 - q s}{1 - s}\,\mathbf{1}_{v > s}$. -/
private noncomputable def dkwFactor (q s v : ℝ) : ℝ :=
  if v ≤ s then q else (1 - q * s) / (1 - s)

private lemma dkwFactor_nonneg {q s : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (v : ℝ) : 0 ≤ dkwFactor q s v := by
  unfold dkwFactor; split_ifs
  · exact hq.1.le
  · exact div_nonneg (by nlinarith [hq.1, hq.2, hs.1, hs.2]) (sub_pos.mpr hs.2).le

private lemma dkwFactor_measurable (q s : ℝ) : Measurable (dkwFactor q s) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

private lemma dkwFactor_integrable (q s : ℝ) : Integrable (dkwFactor q s) unifUnit := by
  have := isProbabilityMeasure_unifUnit
  exact Integrable.of_bound (dkwFactor_measurable q s).aestronglyMeasurable
    (max |q| |(1 - q * s) / (1 - s)|) (Eventually.of_forall fun v ↦ by
      unfold dkwFactor; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _])

private lemma integral_dkwFactor_eq_one {q s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∫ v, dkwFactor q s v ∂unifUnit = 1 := by
  have h1 : ∀ v : ℝ, dkwFactor q s v =
      (Iic s).indicator (fun _ ↦ q) v + (Ioi s).indicator (fun _ ↦ (1 - q * s) / (1 - s)) v :=
    fun v ↦ by by_cases hv : v ≤ s <;> simp [dkwFactor, hv, not_lt, lt_of_not_ge]
  have := isProbabilityMeasure_unifUnit
  simp_rw [h1]
  rw [integral_add ((integrable_const q).indicator measurableSet_Iic)
    ((integrable_const _).indicator measurableSet_Ioi),
    integral_indicator_const q measurableSet_Iic, integral_indicator_const _ measurableSet_Ioi,
    smul_eq_mul, smul_eq_mul, unifUnit_real_Iic hs.1.le hs.2.le, unifUnit_real_Ioi hs.1.le hs.2.le]
  field_simp [(sub_pos.mpr hs.2).ne']; ring

private lemma setIntegral_dkwFactor_Ioi_eq {q s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hst : s ≤ t) :
    ∫ v in Ioi s, dkwFactor q t v ∂unifUnit = ∫ v in Ioi s, dkwFactor q s v ∂unifUnit := by
  have := isProbabilityMeasure_unifUnit
  have hdisj : Disjoint (Ioc s t) (Ioi t) := disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
  have hunion : Ioi s = Ioc s t ∪ Ioi t := Set.ext fun v ↦
    ⟨fun hv ↦ if hvt : v ≤ t then Or.inl ⟨hv, hvt⟩ else Or.inr (lt_of_not_ge hvt),
      fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ hst.trans_lt h2)⟩
  have hlhs : ∫ v in Ioi s, dkwFactor q t v ∂unifUnit = 1 - q * s := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (dkwFactor_integrable q t).integrableOn (dkwFactor_integrable q t).integrableOn]
    have h1 : ∫ v in Ioc s t, dkwFactor q t v ∂unifUnit = (t - s) * q := by
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ q)
          (fun v hv ↦ by simp [dkwFactor, hv.2]),
        setIntegral_const, smul_eq_mul, unifUnit_real_Ioc hs.1.le hst ht.2.le]
    have h2 : ∫ v in Ioi t, dkwFactor q t v ∂unifUnit = 1 - q * t := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (1 - q * t) / (1 - t))
          (fun v hv ↦ by simp [dkwFactor, not_le.mpr hv]),
        setIntegral_const, smul_eq_mul, unifUnit_real_Ioi ht.1.le ht.2.le]
      field_simp [(sub_pos.mpr ht.2).ne']
    rw [h1, h2]; ring
  have hrhs : ∫ v in Ioi s, dkwFactor q s v ∂unifUnit = 1 - q * s := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (1 - q * s) / (1 - s))
        (fun v hv ↦ by simp [dkwFactor, not_le.mpr hv]),
      setIntegral_const, smul_eq_mul, unifUnit_real_Ioi hs.1.le hs.2.le]
    field_simp [(sub_pos.mpr hs.2).ne']
  rw [hlhs, hrhs]

/-- Finite discrete coordinate-threshold indicator map generating the discrete filtration. -/
private noncomputable def dkwGridMap (N : ℕ) (t : ℕ → ℝ) (k : ℕ) (ω : Fin N → ℝ) :
    Fin (k + 1) → Fin N → Bool :=
  fun j i ↦ decide (ω i ≤ t j.val)

private lemma measurable_dkwGridMap (N : ℕ) (t : ℕ → ℝ) (k : ℕ) :
    Measurable (dkwGridMap N t k) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ by
    have hite : (fun ω : Fin N → ℝ ↦ dkwGridMap N t k ω j i) =
        fun ω ↦ if ω i ≤ t j.val then true else false := by
      ext ω; unfold dkwGridMap; by_cases h : ω i ≤ t j.val <;> simp [h]
    rw [hite]
    exact Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
      measurable_const measurable_const

private noncomputable def dkwFiltration (N : ℕ) (t : ℕ → ℝ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin N → ℝ)) where
  seq k := MeasurableSpace.comap (dkwGridMap N t k) inferInstance
  mono' k l hkl := by
    dsimp only
    let proj : (Fin (l + 1) → Fin N → Bool) → (Fin (k + 1) → Fin N → Bool) :=
      fun b j i ↦ b ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_right hkl 1)⟩ i
    rw [show dkwGridMap N t k = proj ∘ dkwGridMap N t l from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (fun _ _ ↦ MeasurableSet.of_discrete)
  le' k := (measurable_dkwGridMap N t k).comap_le

private noncomputable def dkwMartingale (N : ℕ) (q : ℝ) (t : ℕ → ℝ) (k : ℕ)
    (ω : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N, dkwFactor q (t k) (ω i)

private lemma dkwMartingale_submartingale {N : ℕ} {q : ℝ} {t : ℕ → ℝ}
    (ht_mono : Monotone t) (ht_mem : ∀ k, t k ∈ Ioo (0 : ℝ) 1) :
    Submartingale (dkwMartingale N q t) (dkwFiltration N t) (prodUnif N) := by
  classical
  have := isProbabilityMeasure_unifUnit
  have := isProbabilityMeasure_prodUnif N
  have hadp : StronglyAdapted (dkwFiltration N t) (dkwMartingale N q t) := fun k ↦ by
    let g : (Fin (k + 1) → Fin N → Bool) → ℝ :=
      fun b ↦ ∏ i : Fin N, if b (Fin.last k) i then q else (1 - q * t k) / (1 - t k)
    have hcomp : dkwMartingale N q t k = g ∘ dkwGridMap N t k := by
      ext ω; simp only [Function.comp_apply, dkwMartingale, g, dkwGridMap, dkwFactor, Fin.val_last,
        decide_eq_true_eq]
    rw [hcomp]
    exact (Measurable.of_discrete.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hint : ∀ k, Integrable (dkwMartingale N q t k) (prodUnif N) := fun k ↦ by
    let M : ℝ := max |q| |(1 - q * t k) / (1 - t k)|
    refine Integrable.of_bound ((hadp k).mono ((dkwFiltration N t).le k)).aestronglyMeasurable
      (M ^ N) (Eventually.of_forall fun ω ↦ ?_)
    rw [dkwMartingale, Real.norm_eq_abs, Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (g := fun _ ↦ M) (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
      unfold dkwFactor; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]).trans_eq
      (by simp)
  refine submartingale_of_setIntegral_le_succ hadp hint fun k s hs ↦ ?_
  rcases hs with ⟨S, -, rfl⟩
  let SF : Finset (Fin (k + 1) → Fin N → Bool) := S.toFinset
  have hdisj_eq : dkwGridMap N t k ⁻¹' S = ⋃ b ∈ SF, dkwGridMap N t k ⁻¹' ({b} : Set _) := by
    ext ω; simp [SF]
  have hfiber_meas : ∀ b : Fin (k + 1) → Fin N → Bool,
      MeasurableSet (dkwGridMap N t k ⁻¹' ({b} : Set _)) :=
    fun b ↦ (measurable_dkwGridMap N t k) MeasurableSet.of_discrete
  have hpair : PairwiseDisjoint (SF : Set _) (fun b ↦ dkwGridMap N t k ⁻¹' ({b} : Set _)) :=
    fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦
      hne ((mem_singleton_iff.mp h1).symm.trans (mem_singleton_iff.mp h2))
  rw [hdisj_eq,
    integral_biUnion_finset SF (fun b _ ↦ hfiber_meas b) hpair (fun _ _ ↦ (hint k).integrableOn),
    integral_biUnion_finset SF (fun b _ ↦ hfiber_meas b) hpair
      (fun _ _ ↦ (hint (k + 1)).integrableOn)]
  refine Finset.sum_le_sum fun b _ ↦ le_of_eq ?_
  let I : Fin N → Set ℝ := fun i ↦ ⋂ j : Fin (k + 1), if b j i then Iic (t j.val) else Ioi (t j.val)
  have hI_meas : ∀ i, MeasurableSet (I i) := fun i ↦
    MeasurableSet.iInter fun j ↦ by split_ifs <;> [exact measurableSet_Iic; exact measurableSet_Ioi]
  have hrect : dkwGridMap N t k ⁻¹' ({b} : Set _) = Set.univ.pi I := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, Set.mem_pi, mem_univ, forall_true_left, I,
      mem_iInter]
    constructor
    · intro h i j
      have hji := congr_fun (congr_fun h j) i
      dsimp only [dkwGridMap] at hji
      cases hbij : b j i <;> simpa [hbij] using hji
    · intro h
      ext j i
      have hij := h i j
      dsimp only [dkwGridMap]
      cases hbij : b j i <;> simpa [hbij] using hij
  rw [hrect, prodUnif, Measure.restrict_pi_pi (μ := fun _ : Fin N ↦ unifUnit) I]
  simp only [dkwMartingale]
  rw [integral_fintype_prod_eq_prod (f := fun _ v ↦ dkwFactor q (t k) v),
    integral_fintype_prod_eq_prod (f := fun _ v ↦ dkwFactor q (t (k + 1)) v)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hlast : b (Fin.last k) i = true
  · refine setIntegral_congr_fun (hI_meas i) fun v hv ↦ ?_
    have hv1 : v ≤ t k := by simpa [hlast] using mem_iInter.mp hv (Fin.last k)
    simp [dkwFactor, hv1, hv1.trans (ht_mono (Nat.le_succ k))]
  · by_cases hex : ∃ j : Fin (k + 1), b j i = true
    · obtain ⟨j, hj⟩ := hex
      have hempty : I i = ∅ := eq_empty_of_forall_notMem fun v hv ↦
        not_lt.mpr ((by simpa [hj] using mem_iInter.mp hv j : v ≤ t j.val).trans
          (ht_mono (Nat.lt_succ_iff.mp j.isLt)))
            (by simpa [hlast] using mem_iInter.mp hv (Fin.last k))
      simp [hempty]
    · push Not at hex
      have hI_eq : I i = Ioi (t k) := by
        ext v; simp only [I, mem_iInter, mem_Ioi]
        refine ⟨fun hv ↦ by simpa [hlast] using hv (Fin.last k), fun hv j ↦ ?_⟩
        simp only [Bool.eq_false_iff.mpr (hex j), Bool.false_eq_true, ↓reduceIte, mem_Ioi]
        exact (ht_mono (Nat.lt_succ_iff.mp j.isLt)).trans_lt hv
      rw [hI_eq]
      exact (setIntegral_dkwFactor_Ioi_eq (ht_mem k) (ht_mem (k + 1))
        (ht_mono (Nat.le_succ k))).symm

private lemma dkw_finite_grid_le {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {K : ℕ} {t : ℕ → ℝ} (ht_mono : Monotone t) (ht_mem : ∀ k, t k ∈ Ico ε 1) :
    (prodUnif N).real {ω | ∃ k ≤ K,
      ε < t k - (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic (t k)).indicator (fun _ ↦ (1 : ℝ)) (ω i)} ≤
      Real.exp (-2 * (N : ℝ) * ε ^ 2) := by
  have := isProbabilityMeasure_unifUnit
  have := isProbabilityMeasure_prodUnif N
  obtain ⟨q, hq, hbound⟩ := exists_dkw_martingale_param hε0 hε1
  have ht_ioo : ∀ k, t k ∈ Ioo (0 : ℝ) 1 := fun k ↦ ⟨hε0.trans_le (ht_mem k).1, (ht_mem k).2⟩
  have hsub := dkwMartingale_submartingale (N := N) (q := q) ht_mono ht_ioo
  have hnonneg : 0 ≤ dkwMartingale N q t := fun k ω ↦
    Finset.prod_nonneg fun i _ ↦ dkwFactor_nonneg hq (ht_ioo k) (ω i)
  set c : ℝ≥0 := ⟨Real.exp (2 * (N : ℝ) * ε ^ 2), (Real.exp_pos _).le⟩
  have hmax := MeasureTheory.maximal_ineq hsub hnonneg (ε := c) K
  have hIntK : ∫ ω, dkwMartingale N q t K ω ∂(prodUnif N) = 1 := by
    rw [prodUnif]; simp only [dkwMartingale]
    rw [integral_fintype_prod_eq_prod (f := fun _ v ↦ dkwFactor q (t K) v)]
    simp [integral_dkwFactor_eq_one (ht_ioo K)]
  have hset_sub :
      {ω | ∃ k ≤ K,
        ε < t k - (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic (t k)).indicator (fun _ ↦ (1 : ℝ)) (ω i)} ⊆
      {ω | (c : ℝ) ≤ (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ dkwMartingale N q t k ω} := by
    intro ω ⟨k, hkK, hlt⟩
    simp only [mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range]
    refine ⟨k, Nat.lt_succ_of_le hkK, ?_⟩
    set S : Finset (Fin N) := Finset.univ.filter fun i ↦ ω i ≤ t k
    have hsum_eq : ∑ i : Fin N, (Iic (t k)).indicator (fun _ ↦ (1 : ℝ)) (ω i) = (S.card : ℝ) := by
      simp [S, indicator, Finset.sum_boole]
    have hcard_le : S.card ≤ N := by simpa using Finset.card_le_univ S
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hS_le : (S.card : ℝ) ≤ (N : ℝ) * (t k - ε) := by
      rw [hsum_eq] at hlt
      have h2 := mul_le_mul_of_nonneg_left
        (show (N : ℝ)⁻¹ * (S.card : ℝ) ≤ t k - ε by linarith) hNpos.le
      rwa [mul_inv_cancel_left₀ hNpos.ne'] at h2
    have hM_eq :
        dkwMartingale N q t k ω = ((1 - q * t k) / (1 - t k)) ^ (N - S.card) * q ^ S.card := by
      rw [dkwMartingale, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ ω i ≤ t k)]
      have h1 : ∏ i ∈ S, dkwFactor q (t k) (ω i) = q ^ S.card :=
        (Finset.prod_congr rfl (g := fun _ ↦ q) fun i hi ↦ by
          simp [dkwFactor, (Finset.mem_filter.mp hi).2]).trans (by simp)
      have hcard_compl : (Finset.univ.filter (fun i : Fin N ↦ ¬ ω i ≤ t k)).card = N - S.card := by
        have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
          (p := fun i ↦ ω i ≤ t k)
        simp only [Finset.card_univ, Fintype.card_fin] at hadd; change S.card + _ = N at hadd; omega
      have h2 : ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ ω i ≤ t k), dkwFactor q (t k) (ω i) =
          ((1 - q * t k) / (1 - t k)) ^ (N - S.card) :=
        (Finset.prod_congr rfl (g := fun _ ↦ (1 - q * t k) / (1 - t k)) fun i hi ↦ by
          simp [dkwFactor, (Finset.mem_filter.mp hi).2]).trans
          (by rw [Finset.prod_const, hcard_compl])
      rw [h1, h2, mul_comm]
    rw [hM_eq]; exact hbound N S.card (ht_mem k) hcard_le hS_le
  have hsup_meas : MeasurableSet {ω | (c : ℝ) ≤ (Finset.range (K + 1)).sup'
      Finset.nonempty_range_add_one fun k ↦ dkwMartingale N q t k ω} := by
    rw [show {ω | (c : ℝ) ≤ (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ dkwMartingale N q t k ω} =
        {ω | (c : ℝ) ≤ ((Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
          (dkwMartingale N q t)) ω} by simp_rw [Finset.sup'_apply]]
    exact measurableSet_le measurable_const
      (Finset.measurable_sup' Finset.nonempty_range_add_one fun k _ ↦
        ((hsub.stronglyAdapted k).mono ((dkwFiltration N t).le k)).measurable)
  have hmax_real :
      (c : ℝ) * (prodUnif N).real {ω | (c : ℝ) ≤ (Finset.range (K + 1)).sup'
        Finset.nonempty_range_add_one fun k ↦ dkwMartingale N q t k ω} ≤ 1 := by
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmax
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def,
      ENNReal.toReal_ofReal (setIntegral_nonneg hsup_meas fun ω _ ↦ hnonneg K ω)] at htoReal
    have hle1 : ∫ ω in {ω | (c : ℝ) ≤ (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ dkwMartingale N q t k ω}, dkwMartingale N q t K ω ∂(prodUnif N) ≤ 1 := by
      rw [← hIntK]
      exact setIntegral_le_integral (hsub.integrable K) (Eventually.of_forall (hnonneg K))
    exact htoReal.trans hle1
  have hc_pos : (0 : ℝ) < c := Real.exp_pos _
  have hmul : (c : ℝ) * (prodUnif N).real {ω | ∃ k ≤ K,
      ε < t k - (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic (t k)).indicator (fun _ ↦ (1 : ℝ)) (ω i)} ≤ 1 :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hset_sub) hc_pos.le).trans hmax_real
  calc (prodUnif N).real {ω | ∃ k ≤ K,
        ε < t k - (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic (t k)).indicator (fun _ ↦ (1 : ℝ)) (ω i)}
      ≤ 1 / (c : ℝ) := (le_div_iff₀' hc_pos).mpr hmul
    _ = Real.exp (-2 * (N : ℝ) * ε ^ 2) := by
        change 1 / Real.exp (2 * (N : ℝ) * ε ^ 2) = _
        rw [one_div, ← Real.exp_neg]; congr 1; ring

private lemma exists_rat_Ioo_sub_gt {N : ℕ} {ε s : ℝ} {ω : Fin N → ℝ} (hs : s ∈ Ioo ε 1)
    (hlt : ε < s - (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic s).indicator (fun _ ↦ (1 : ℝ)) (ω i)) :
    ∃ r : ℚ, (r : ℝ) ∈ Ioo ε 1 ∧
      ε < (r : ℝ) - (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic (r : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (ω i) := by
  let above : Finset (Fin N) := Finset.univ.filter fun i ↦ s < ω i
  let δ : ℝ := if h : above.Nonempty then min (above.inf' h ω) 1 else 1
  have hsδ : s < δ := by
    dsimp only [δ]; split_ifs with h
    · exact lt_min ((Finset.lt_inf'_iff _).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2) hs.2
    · exact hs.2
  obtain ⟨r, hsr, hrδ⟩ := exists_rat_btwn hsδ
  refine ⟨r, ⟨hs.1.trans hsr, hrδ.trans_le (by
    dsimp only [δ]; split_ifs <;> [exact min_le_right _ _; exact le_rfl])⟩, ?_⟩
  have hsum_eq : ∑ i : Fin N, (Iic (r : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (ω i) =
      ∑ i : Fin N, (Iic s).indicator (fun _ ↦ (1 : ℝ)) (ω i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : ω i ≤ s
      · simp [hi, hi.trans hsr.le]
      · have hmem : i ∈ above := Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hi⟩
        have hle_min : δ ≤ ω i := by
          dsimp only [δ]; rw [dite_eq_left ⟨i, hmem⟩]
          exact (min_le_left _ _).trans (Finset.inf'_le ω hmem)
        simp [hi, not_le.mpr (hrδ.trans_le hle_min)]
  rw [hsum_eq]; linarith

private lemma dkw_prodUnif_sub_le {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (prodUnif N).real {ω | ∃ s ∈ Ioo ε 1,
      ε < s - (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic s).indicator (fun _ ↦ (1 : ℝ)) (ω i)} ≤
      Real.exp (-2 * (N : ℝ) * ε ^ 2) := by
  have := isProbabilityMeasure_unifUnit
  have := isProbabilityMeasure_prodUnif N
  let Qset : Set ℚ := {r : ℚ | ε < (r : ℝ) ∧ (r : ℝ) < 1}
  have hQne : Nonempty Qset := by
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn hε1; exact ⟨⟨r, h1, h2⟩⟩
  let e : ℕ → Qset := (exists_surjective_nat Qset).choose
  have he : Function.Surjective e := (exists_surjective_nat Qset).choose_spec
  let A : ℕ → Set (Fin N → ℝ) := fun n ↦
    {ω | ∃ j ≤ n, ε < ((e j).val : ℝ) -
      (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic ((e j).val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (ω i)}
  have hA_mono : Monotone A := fun m n hmn ω ⟨j, hjm, hlt⟩ ↦ ⟨j, hjm.trans hmn, hlt⟩
  have hA_union : (⋃ n, A n) = {ω | ∃ s ∈ Ioo ε 1,
      ε < s - (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic s).indicator (fun _ ↦ (1 : ℝ)) (ω i)} := by
    ext ω; simp only [mem_iUnion, A, mem_ofPred_eq]
    constructor
    · rintro ⟨_, j, _, hlt⟩; exact ⟨((e j).val : ℝ), (e j).property, hlt⟩
    · rintro ⟨s, hs, hlt⟩
      obtain ⟨r, hr, hlt'⟩ := exists_rat_Ioo_sub_gt hs hlt
      obtain ⟨j, hj⟩ := he ⟨r, hr⟩
      exact ⟨j, j, le_rfl, by
        rwa [show ((e j).val : ℝ) = (r : ℝ) from congrArg (fun z : Qset ↦ (z.val : ℝ)) hj]⟩
  have hA_bound : ∀ n : ℕ, (prodUnif N).real (A n) ≤ Real.exp (-2 * (N : ℝ) * ε ^ 2) := fun n ↦ by
    let S : Finset ℝ := (Finset.range (n + 1)).image fun j ↦ ((e j).val : ℝ)
    have hSne : S.Nonempty := ⟨((e 0).val : ℝ), Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
    let L : List ℝ := S.sort (· ≤ ·)
    have hL_len : 0 < L.length := by
      have h1 : 0 < S.card := hSne.card_pos
      have h2 : L.length = S.card := Finset.length_sort _
      omega
    have hL_pair : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    have hL_mem : ∀ x ∈ L, x ∈ Ico ε 1 := fun x hx ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp hx)
      exact ⟨(e j).property.1.le, (e j).property.2⟩
    let K : ℕ := L.length - 1
    let t : ℕ → ℝ := fun k ↦ if hk : k < L.length then L[k] else L[K]
    have ht_mono : Monotone t := fun i j hij ↦ by
      dsimp only [t]; split_ifs with hi hj hj
      · rcases hij.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hL_pair i j hi hj hlt
      · rcases (show i ≤ K by omega).eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hL_pair i K hi (by omega) hlt
      · exact absurd (hij.trans_lt hj) hi
      · exact le_rfl
    have ht_mem : ∀ k, t k ∈ Ico ε 1 := fun k ↦ by
      dsimp only [t]; split_ifs with hk
      · exact hL_mem L[k] (List.getElem_mem hk)
      · exact hL_mem L[K] (List.getElem_mem (by omega))
    have hsub : A n ⊆ {ω | ∃ k ≤ K,
        ε < t k - (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic (t k)).indicator (fun _ ↦ (1 : ℝ)) (ω i)} := by
      intro ω ⟨j, hjn, hlt⟩
      have hjL : ((e j).val : ℝ) ∈ L :=
        (Finset.mem_sort (· ≤ ·)).mpr
          (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
      obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hjL
      exact ⟨k, by omega, by simpa [t, hk, hke] using hlt⟩
    exact (measureReal_mono hsub).trans (dkw_finite_grid_le hN hε0 hε1 ht_mono ht_mem)
  have htend : Tendsto (fun n ↦ (prodUnif N).real (A n)) atTop
      (𝓝 ((prodUnif N).real (⋃ n, A n))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
      (tendsto_measure_iUnion_atTop hA_mono)
  rw [← hA_union]
  exact le_of_tendsto htend (Eventually.of_forall hA_bound)

private lemma prodUnif_ae_mem_Ioo (N : ℕ) :
    ∀ᵐ u : Fin N → ℝ ∂(prodUnif N), ∀ i : Fin N, u i ∈ Ioo (0 : ℝ) 1 := by
  have := isProbabilityMeasure_unifUnit
  refine ae_all_iff.mpr fun i ↦ ?_
  have hnull : unifUnit (Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [unifUnit, ← MeasureTheory.restrict_Ioo_eq_restrict_Icc,
      Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
  exact ae_iff.mpr (Measure.pi_eval_preimage_null (fun _ : Fin N ↦ unifUnit) hnull)

private lemma measurePreserving_one_sub_unifUnit :
    MeasurePreserving (fun u : ℝ ↦ 1 - u) unifUnit unifUnit := by
  refine ⟨measurable_const.sub measurable_id, ?_⟩
  have hmp : MeasurePreserving (fun u : ℝ ↦ 1 - u) volume volume :=
    Measure.measurePreserving_sub_left volume (1 : ℝ)
  have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
    ext u; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
  have hemb : MeasurableEmbedding (fun u : ℝ ↦ 1 - u) :=
    (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding
  ext s hs
  rw [unifUnit, Measure.map_apply hemb.measurable hs,
    Measure.restrict_apply (hemb.measurable hs), Measure.restrict_apply hs,
    ← hpre, ← preimage_inter, ← Measure.map_apply hemb.measurable (hs.inter measurableSet_Icc),
    hmp.map_eq, hpre]

private lemma measurable_empSum {N : ℕ} (t : (Fin N → ℝ) → ℝ) (ht : Measurable t) :
    Measurable fun u : Fin N → ℝ ↦
      ∑ i : Fin N, (Iic (t u)).indicator (fun _ ↦ (1 : ℝ)) (u i) :=
  Finset.measurable_sum Finset.univ fun i _ ↦ by
    have hite : (fun u : Fin N → ℝ ↦ (Iic (t u)).indicator (fun _ ↦ (1 : ℝ)) (u i)) =
        fun u ↦ if u i ≤ t u then (1 : ℝ) else 0 := by ext u; simp [indicator]
    rw [hite]
    exact Measurable.ite (measurableSet_le (measurable_pi_apply i) ht)
      measurable_const measurable_const

private lemma uniformExcess_bddAbove {N : ℕ} (u : Fin N → ℝ) :
    BddAbove ((fun t : ℝ ↦ (N : ℝ)⁻¹ *
      (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (u i)) - t) '' Icc (0 : ℝ) 1) :=
  ⟨1, by rintro _ ⟨t, ht, rfl⟩; linarith [empAvg_le_one u t, ht.1]⟩

private lemma measurableSet_uniformExcess_gt {N : ℕ} (hN : 0 < N) (lam : ℝ) :
    MeasurableSet {u : Fin N → ℝ | lam < Real.sqrt (N : ℝ) *
      sSup ((fun t : ℝ ↦ (N : ℝ)⁻¹ *
        (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (u i)) - t) '' Icc (0 : ℝ) 1)} := by
  have hsqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have heq : {u : Fin N → ℝ | lam < Real.sqrt (N : ℝ) *
      sSup ((fun t : ℝ ↦ (N : ℝ)⁻¹ *
        (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (u i)) - t) '' Icc (0 : ℝ) 1)} =
      {u : Fin N → ℝ | ∃ t ∈ Icc (0 : ℝ) 1, lam / Real.sqrt (N : ℝ) <
        (N : ℝ)⁻¹ * (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (u i)) - t} := by
    ext u; simp only [mem_ofPred_eq, ← div_lt_iff₀' hsqrt]
    rw [lt_csSup_iff (uniformExcess_bddAbove u) ((nonempty_Icc.mpr zero_le_one).image _)]
    simp only [mem_image, exists_exists_and_eq_and]
  rw [heq]
  have hfin : {u : Fin N → ℝ | ∃ t ∈ Icc (0 : ℝ) 1, lam / Real.sqrt (N : ℝ) <
      (N : ℝ)⁻¹ * (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (u i)) - t} =
      {u : Fin N → ℝ | lam / Real.sqrt (N : ℝ) <
        (N : ℝ)⁻¹ * (∑ i : Fin N, (Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (u i)) - 0} ∪
      ⋃ j : Fin N, {u : Fin N → ℝ | u j ∈ Icc (0 : ℝ) 1 ∧ lam / Real.sqrt (N : ℝ) <
        (N : ℝ)⁻¹ * (∑ i : Fin N, (Iic (u j)).indicator (fun _ ↦ (1 : ℝ)) (u i)) - u j} := by
    ext u; simp only [mem_ofPred_eq, mem_union, mem_iUnion]
    constructor
    · rintro ⟨t, ht, hlt⟩
      let S : Finset (Fin N) := Finset.univ.filter fun i ↦ u i ∈ Icc (0 : ℝ) t
      by_cases hSne : S.Nonempty
      · obtain ⟨j, hjS, hjmax⟩ := S.exists_max_image u hSne
        have hjt : u j ∈ Icc (0 : ℝ) t := (Finset.mem_filter.mp hjS).2
        right; refine ⟨j, ⟨hjt.1, hjt.2.trans ht.2⟩, ?_⟩
        have hsum : ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (u i) =
            ∑ i : Fin N, (Iic (u j)).indicator (fun _ ↦ (1 : ℝ)) (u i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases hi : u i ≤ t
            · have hiu : u i ≤ u j := if h0 : 0 ≤ u i then
                hjmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0, hi⟩) else by linarith [hjt.1]
              simp [hi, hiu]
            · simp [hi, show ¬ u i ≤ u j by linarith [hjt.2]]
        rw [← hsum]; linarith [hjt.2]
      · left
        have hsum : ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (u i) =
            ∑ i : Fin N, (Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (u i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases hi : u i ≤ t
            · have h0 : u i ≤ 0 := by
                by_contra hpos
                exact hSne ⟨i, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ i, (lt_of_not_ge hpos).le, hi⟩⟩
              simp [hi, h0]
            · simp [hi, show ¬ u i ≤ 0 by linarith [ht.1]]
        rw [← hsum]; linarith [ht.1]
    · rintro (h0 | ⟨j, hj, hlt⟩)
      · exact ⟨0, left_mem_Icc.mpr zero_le_one, h0⟩
      · exact ⟨u j, hj, hlt⟩
  rw [hfin]
  refine (measurableSet_lt measurable_const
    ((measurable_const.mul (measurable_empSum _ measurable_const)).sub measurable_const)).union
    (MeasurableSet.iUnion fun j ↦ ((measurable_pi_apply j) measurableSet_Icc).inter
      (measurableSet_lt measurable_const
        ((measurable_const.mul (measurable_empSum (fun u ↦ u j) (measurable_pi_apply j))).sub
          (measurable_pi_apply j))))

private lemma one_sided_dkw_prodUnif {N : ℕ} (hN : 0 < N) {lam : ℝ} (hlam : 0 ≤ lam) :
    (prodUnif N).real {u : Fin N → ℝ | lam < Real.sqrt (N : ℝ) *
      sSup ((fun t : ℝ ↦ (N : ℝ)⁻¹ *
        (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (u i)) - t) '' Icc (0 : ℝ) 1)} ≤
      Real.exp (-2 * lam ^ 2) := by
  have := isProbabilityMeasure_unifUnit
  have := isProbabilityMeasure_prodUnif N
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp [measureReal_le_one (μ := prodUnif N)]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  set ε : ℝ := lam / Real.sqrt (N : ℝ)
  have hε0 : 0 < ε := div_pos hlam_pos hsqrt
  by_cases hε1 : ε < 1
  · let rev : (Fin N → ℝ) → (Fin N → ℝ) := fun u i ↦ 1 - u i
    have hmp : MeasurePreserving rev (prodUnif N) (prodUnif N) :=
      MeasureTheory.measurePreserving_pi (fun _ : Fin N ↦ unifUnit) (fun _ : Fin N ↦ unifUnit)
        fun _ ↦ measurePreserving_one_sub_unifUnit
    set E : Set (Fin N → ℝ) := {u | lam < Real.sqrt (N : ℝ) *
      sSup ((fun t : ℝ ↦ (N : ℝ)⁻¹ *
        (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (u i)) - t) '' Icc (0 : ℝ) 1)}
    set B : Set (Fin N → ℝ) := {ω | ∃ s ∈ Ioo ε 1,
      ε < s - (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic s).indicator (fun _ ↦ (1 : ℝ)) (ω i)}
    have hae_sub : ∀ᵐ u ∂(prodUnif N), u ∈ E → rev u ∈ B := by
      filter_upwards [prodUnif_ae_mem_Ioo N] with u hu hE
      obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ :=
        (lt_csSup_iff (uniformExcess_bddAbove u) ((nonempty_Icc.mpr zero_le_one).image _)).mp
          ((div_lt_iff₀' hsqrt).mpr hE)
      dsimp only at hlt
      have hcount : ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (u i) =
          (N : ℝ) - ∑ i : Fin N, (Iio (1 - t)).indicator (fun _ ↦ (1 : ℝ)) (rev u i) := by
        have hadd : ∑ i : Fin N, ((Iic t).indicator (fun _ ↦ (1 : ℝ)) (u i) +
            (Iio (1 - t)).indicator (fun _ ↦ (1 : ℝ)) (rev u i)) = (N : ℝ) := by
          calc _ = ∑ _i : Fin N, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
                dsimp only [rev]; by_cases hi : u i ≤ t
                · simp [hi, show ¬ 1 - u i < 1 - t by linarith]
                · simp [hi, show 1 - u i < 1 - t by linarith]
            _ = (N : ℝ) := by simp
        rw [Finset.sum_add_distrib] at hadd; linarith
      have hrew : (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (u i) - t =
          (1 - t) - (N : ℝ)⁻¹ *
            ∑ i : Fin N, (Iio (1 - t)).indicator (fun _ ↦ (1 : ℝ)) (rev u i) := by
        rw [hcount, mul_sub, inv_mul_cancel₀ hNpos.ne']; ring
      rw [hrew] at hlt
      have hs_gt : ε < 1 - t := by
        have hnonneg : 0 ≤ (N : ℝ)⁻¹ *
            ∑ i : Fin N, (Iio (1 - t)).indicator (fun _ ↦ (1 : ℝ)) (rev u i) :=
          mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun i _ ↦
            indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        linarith
      set gap : ℝ := (1 - t) - (N : ℝ)⁻¹ *
        ∑ i : Fin N, (Iio (1 - t)).indicator (fun _ ↦ (1 : ℝ)) (rev u i) - ε
      set s' : ℝ := max ((ε + (1 - t)) / 2) ((1 - t) - gap / 2)
      have hs'_lt : s' < 1 - t := max_lt (by linarith) (by dsimp only [gap]; linarith)
      refine ⟨s', ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
        hs'_lt.trans_le (by linarith [ht.1])⟩, ?_⟩
      have hsum_le : ∑ i : Fin N, (Iic s').indicator (fun _ ↦ (1 : ℝ)) (rev u i) ≤
          ∑ i : Fin N, (Iio (1 - t)).indicator (fun _ ↦ (1 : ℝ)) (rev u i) :=
        Finset.sum_le_sum fun i _ ↦ indicator_le_indicator_of_subset
          (fun y hy ↦ (mem_Iic.mp hy).trans_lt hs'_lt) (fun _ ↦ zero_le_one) _
      have hs'_ge : (1 - t) - gap / 2 ≤ s' := le_max_right _ _
      have hmul_le := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)
      dsimp only [gap] at hs'_ge; linarith
    have hle_pre : (prodUnif N).real E ≤ (prodUnif N).real (rev ⁻¹' B) := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
    have hB_meas : MeasurableSet B := by
      have hB_eq : B = ⋃ r : {r : ℚ // ε < (r : ℝ) ∧ (r : ℝ) < 1},
          {ω : Fin N → ℝ | ε < (r.val : ℝ) -
            (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic (r.val : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (ω i)} := by
        ext ω; simp only [B, mem_ofPred_eq, mem_iUnion]
        exact ⟨fun ⟨s, hs, hlt⟩ ↦ let ⟨r, hr, h⟩ := exists_rat_Ioo_sub_gt hs hlt; ⟨⟨r, hr⟩, h⟩,
          fun ⟨⟨r, hr⟩, hlt⟩ ↦ ⟨(r : ℝ), hr, hlt⟩⟩
      rw [hB_eq]
      exact MeasurableSet.iUnion fun r ↦ measurableSet_lt measurable_const
        (measurable_const.sub (measurable_const.mul (measurable_empSum _ measurable_const)))
    have hpre_eq : (prodUnif N).real (rev ⁻¹' B) = (prodUnif N).real B := by
      rw [← map_measureReal_apply hmp.measurable hB_meas, hmp.map_eq]
    have hlam_eq : -2 * (N : ℝ) * ε ^ 2 = -2 * lam ^ 2 := by
      dsimp only [ε]; rw [div_pow, Real.sq_sqrt hNpos.le]; field_simp [hNpos.ne']
    rw [hpre_eq] at hle_pre
    exact hle_pre.trans (hlam_eq ▸ dkw_prodUnif_sub_le hN hε0 hε1)
  · have hge1 : 1 ≤ ε := le_of_not_gt hε1
    have hempty : {u : Fin N → ℝ | lam < Real.sqrt (N : ℝ) *
        sSup ((fun t : ℝ ↦ (N : ℝ)⁻¹ *
          (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (u i)) - t) '' Icc (0 : ℝ) 1)} = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu ↦ ?_
      have hsup_le : sSup ((fun t : ℝ ↦ (N : ℝ)⁻¹ *
          (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (u i)) - t) '' Icc (0 : ℝ) 1) ≤ 1 :=
        csSup_le ((nonempty_Icc.mpr zero_le_one).image _)
          (by rintro _ ⟨t, ht, rfl⟩; linarith [empAvg_le_one u t, ht.1])
      have h2 : Real.sqrt (N : ℝ) * ε = lam := mul_div_cancel₀ lam hsqrt.ne'
      have hle_lam := (mul_le_mul_of_nonneg_left (hsup_le.trans hge1) hsqrt.le).trans_eq h2
      exact not_lt.mpr hle_lam (mem_ofPred.mp hu)
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le

end ProductMartingale

/-! ### Sharp one-sided and two-sided DKW--Massart inequalities -/

section MainTheorems

private lemma le_quantile_of_superUniform {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsuper : ∀ t ∈ Icc (0 : ℝ) 1, ν.real (Iic t) ≤ t) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    u ≤ ν.quantile u := by
  by_contra hlt
  push Not at hlt
  let x := (max 0 (ν.quantile u) + u) / 2
  have hx0 : 0 ≤ x := by dsimp only [x]; linarith [le_max_left (0 : ℝ) (ν.quantile u), hu.1]
  have hxu : x < u := by dsimp only [x]; linarith [max_lt hu.1 hlt]
  have hqx : ν.quantile u ≤ x := by
    dsimp only [x]; linarith [le_max_right (0 : ℝ) (ν.quantile u), hu.1, hlt]
  have hcdf : u ≤ ν.real (Iic x) := by
    rw [← cdf_eq_real]; exact (ν.quantile_le_iff hu.1 hu.2).mp hqx
  linarith [hsuper x ⟨hx0, hxu.le.trans hu.2.le⟩]

/-- **One-sided Dvoretzky--Kiefer--Wolfowitz--Massart inequality for super-uniform variables.**
For mutually independent measurable random variables $U_1, \dots, U_N$ ($N \ge 1$) satisfying
$\mu\{U_i \le t\} \le t$ for all $t \in [0, 1]$, and any $\lambda \ge 0$,
\[
  \mu\Bigl\{\omega : \sqrt{N} \sup_{t \in [0, 1]}
    \Bigl(\frac{1}{N} \sum_{i=1}^N \mathbf{1}_{U_i(\omega) \le t} - t\Bigr) > \lambda\Bigr\}
  \le \exp(-2\lambda^2).
\] -/
theorem one_sided_dkw_superUniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {U : Fin N → Ω → ℝ}
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U μ)
    (hU_super : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, μ.real {ω | U i ω ≤ t} ≤ t)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    μ.real {ω | lam < Real.sqrt (N : ℝ) *
      sSup ((fun t : ℝ ↦ (N : ℝ)⁻¹ *
        (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U i ω)) - t) '' Icc (0 : ℝ) 1)} ≤
      Real.exp (-2 * lam ^ 2) := by
  have := isProbabilityMeasure_unifUnit
  have := isProbabilityMeasure_prodUnif N
  let ν : Fin N → Measure ℝ := fun i ↦ μ.map (U i)
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hU_meas i).aemeasurable).mpr inferInstance
  let Q : (Fin N → ℝ) → (Fin N → ℝ) := fun u i ↦ (ν i).quantile (u i)
  have hmpQ : MeasurePreserving Q (prodUnif N) (Measure.pi ν) :=
    MeasureTheory.measurePreserving_pi (fun _ : Fin N ↦ unifUnit) ν fun i ↦ by
      have := hν_prob i
      rw [show unifUnit = volume.restrict (Ioo (0 : ℝ) 1) from
        (MeasureTheory.restrict_Ioo_eq_restrict_Icc (μ := volume)).symm]
      exact Measure.measurePreserving_quantile (ν i)
  have hmapU : μ.map (fun ω i ↦ U i ω) = Measure.pi ν :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hU_meas i).aemeasurable)).mp hU_indep
  set E : Set (Fin N → ℝ) := {u | lam < Real.sqrt (N : ℝ) *
    sSup ((fun t : ℝ ↦ (N : ℝ)⁻¹ *
      (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (u i)) - t) '' Icc (0 : ℝ) 1)}
  have hE_meas : MeasurableSet E := measurableSet_uniformExcess_gt hN lam
  have hU_pi : Measurable (fun ω i ↦ U i ω) := measurable_pi_iff.mpr hU_meas
  change μ.real ((fun ω i ↦ U i ω) ⁻¹' E) ≤ _
  rw [← map_measureReal_apply hU_pi hE_meas, hmapU, ← hmpQ.map_eq,
    map_measureReal_apply hmpQ.measurable hE_meas]
  have hae_sub : ∀ᵐ u ∂(prodUnif N), u ∈ Q ⁻¹' E → u ∈ E := by
    filter_upwards [prodUnif_ae_mem_Ioo N] with u hu hQ
    have hsup_le :
        sSup ((fun t : ℝ ↦ (N : ℝ)⁻¹ *
          (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (Q u i)) - t) '' Icc (0 : ℝ) 1) ≤
        sSup ((fun t : ℝ ↦ (N : ℝ)⁻¹ *
          (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (u i)) - t) '' Icc (0 : ℝ) 1) := by
      refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      refine le_trans ?_ (le_csSup (uniformExcess_bddAbove u) ⟨t, ht, rfl⟩)
      have hsum_le : ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (Q u i) ≤
          ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (u i) :=
        Finset.sum_le_sum fun i _ ↦ by
          have := hν_prob i
          have hsuper_i : ∀ s ∈ Icc (0 : ℝ) 1, (ν i).real (Iic s) ≤ s := fun s hs ↦ by
            rw [map_measureReal_apply (hU_meas i) measurableSet_Iic]; exact hU_super i s hs
          have hle : u i ≤ Q u i := le_quantile_of_superUniform hsuper_i (hu i)
          by_cases hq : Q u i ≤ t
          · simp [hq, hle.trans hq]
          · rw [indicator_of_notMem hq]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
      linarith [mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg N))]
    exact lt_of_lt_of_le hQ (mul_le_mul_of_nonneg_left hsup_le (Real.sqrt_nonneg _))
  have hle : (prodUnif N).real (Q ⁻¹' E) ≤ (prodUnif N).real E := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
  exact hle.trans (one_sided_dkw_prodUnif hN hlam)

/-- **One-sided Dvoretzky--Kiefer--Wolfowitz--Massart inequality for uniform `[0, 1]` variables.**
For mutually independent measurable random variables $U_1, \dots, U_N$ ($N \ge 1$) each having law
$\mathrm{Unif}[0, 1]$ (`volume.restrict (Set.Icc 0 1)`), and any $\lambda \ge 0$,
\[
  \mu\Bigl\{\omega : \sqrt{N} \sup_{t \in [0, 1]}
    \Bigl(\frac{1}{N} \sum_{i=1}^N \mathbf{1}_{U_i(\omega) \le t} - t\Bigr) > \lambda\Bigr\}
  \le \exp(-2\lambda^2).
\] -/
theorem one_sided_dkw_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {U : Fin N → Ω → ℝ}
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U μ)
    (hU_unif : ∀ i, μ.map (U i) = volume.restrict (Icc (0 : ℝ) 1))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    μ.real {ω | lam < Real.sqrt (N : ℝ) *
      sSup ((fun t : ℝ ↦ (N : ℝ)⁻¹ *
        (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U i ω)) - t) '' Icc (0 : ℝ) 1)} ≤
      Real.exp (-2 * lam ^ 2) := by
  refine one_sided_dkw_superUniform hN hU_meas hU_indep (fun i t ht ↦ ?_) hlam
  have hpre : {ω | U i ω ≤ t} = U i ⁻¹' Iic t := rfl
  rw [hpre, ← map_measureReal_apply (hU_meas i) measurableSet_Iic, hU_unif i]
  exact (unifUnit_real_Iic ht.1 ht.2).le

/-- **Pointwise-CDF formulation of the one-sided uniform DKW inequality.** -/
theorem one_sided_dkw_uniform_Iic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {U : Fin N → Ω → ℝ}
    (hU_meas : ∀ i, Measurable (U i)) (hU_indep : iIndepFun U μ)
    (hU_cdf : ∀ i x, μ.real {ω | U i ω ≤ x} = max 0 (min x 1))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    μ.real {ω | lam < Real.sqrt (N : ℝ) *
      sSup ((fun t : ℝ ↦ (N : ℝ)⁻¹ *
        (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U i ω)) - t) '' Icc (0 : ℝ) 1)} ≤
      Real.exp (-2 * lam ^ 2) :=
  one_sided_dkw_superUniform hN hU_meas hU_indep (fun i t ht ↦ by
    rw [hU_cdf i t, min_eq_left ht.2, max_eq_right ht.1]) hlam

private lemma generalExcess_bddAbove {N : ℕ} (F : ℝ → ℝ) (hF0 : ∀ t, 0 ≤ F t) (x : Fin N → ℝ) :
    BddAbove (Set.range fun t : ℝ ↦ (N : ℝ)⁻¹ *
      (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i)) - F t) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  linarith [empAvg_le_one x t, hF0 t]

private lemma measurableSet_generalExcess_gt {N : ℕ} (hN : 0 < N) (ν : Measure ℝ) (lam : ℝ) :
    MeasurableSet {x : Fin N → ℝ | lam < Real.sqrt (N : ℝ) *
      sSup (Set.range fun t : ℝ ↦ (N : ℝ)⁻¹ *
        (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i)) - cdf ν t)} := by
  have hsqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have heq : {x : Fin N → ℝ | lam < Real.sqrt (N : ℝ) *
      sSup (Set.range fun t : ℝ ↦ (N : ℝ)⁻¹ *
        (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i)) - cdf ν t)} =
      {x : Fin N → ℝ | ∃ t : ℝ, lam / Real.sqrt (N : ℝ) <
        (N : ℝ)⁻¹ * (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i)) - cdf ν t} := by
    ext x; simp only [mem_ofPred_eq, ← div_lt_iff₀' hsqrt]
    rw [lt_csSup_iff (generalExcess_bddAbove (cdf ν) (cdf_nonneg ν) x) (Set.range_nonempty _)]
    simp only [mem_range, exists_exists_eq_and]
  rw [heq]
  have hfin : {x : Fin N → ℝ | ∃ t : ℝ, lam / Real.sqrt (N : ℝ) <
      (N : ℝ)⁻¹ * (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i)) - cdf ν t} =
      {x : Fin N → ℝ | lam / Real.sqrt (N : ℝ) < 0} ∪
      ⋃ j : Fin N, {x : Fin N → ℝ | lam / Real.sqrt (N : ℝ) <
        (N : ℝ)⁻¹ * (∑ i : Fin N, (Iic (x j)).indicator (fun _ ↦ (1 : ℝ)) (x i)) -
          cdf ν (x j)} := by
    ext x; simp only [mem_ofPred_eq, mem_union, mem_iUnion]
    constructor
    · rintro ⟨t, hlt⟩
      let S : Finset (Fin N) := Finset.univ.filter fun i ↦ x i ≤ t
      by_cases hSne : S.Nonempty
      · obtain ⟨j, hjS, hjmax⟩ := S.exists_max_image x hSne
        have hjt : x j ≤ t := (Finset.mem_filter.mp hjS).2
        right; refine ⟨j, ?_⟩
        have hsum : ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i) =
            ∑ i : Fin N, (Iic (x j)).indicator (fun _ ↦ (1 : ℝ)) (x i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases hi : x i ≤ t
            · simp [hi, hjmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)]
            · simp [hi, show ¬ x i ≤ x j by linarith]
        rw [← hsum]; linarith [monotone_cdf ν hjt]
      · left
        have hzero : ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            have hnot : ¬ x i ≤ t := fun h ↦
              hSne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
            simp [hnot]
        rw [hzero, mul_zero, zero_sub] at hlt
        linarith [cdf_nonneg ν t]
    · rintro (h0 | ⟨j, hlt⟩)
      · obtain ⟨a, ha⟩ := eventually_atBot.mp
          ((tendsto_cdf_atBot ν).eventually (eventually_lt_nhds (neg_pos.mpr h0)))
        refine ⟨a, ?_⟩
        have hnonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic a).indicator (fun _ ↦ (1 : ℝ)) (x i) :=
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
            (Finset.sum_nonneg fun i _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        linarith [ha a le_rfl]
      · exact ⟨x j, hlt⟩
  rw [hfin]
  exact (MeasurableSet.const _).union (MeasurableSet.iUnion fun j ↦
    measurableSet_lt measurable_const ((measurable_const.mul
      (measurable_empSum (fun x ↦ x j) (measurable_pi_apply j))).sub
        ((monotone_cdf ν).measurable.comp (measurable_pi_apply j))))

/-- **One-sided Dvoretzky--Kiefer--Wolfowitz--Massart inequality for arbitrary i.i.d. real laws.**
For mutually independent measurable random variables $X_1, \dots, X_N$ ($N \ge 1$) with common
distribution $\nu$ (arbitrary, possibly with atoms) and any $\lambda \ge 0$,
\[
  \mu\Bigl\{\omega : \sqrt{N} \sup_{t \in \mathbb{R}}
    \Bigl(\frac{1}{N} \sum_{i=1}^N \mathbf{1}_{X_i(\omega) \le t} - F_\nu(t)\Bigr) > \lambda\Bigr\}
  \le \exp(-2\lambda^2).
\] -/
theorem one_sided_dkw_general {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hX_law : ∀ i, μ.map (X i) = ν)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    μ.real {ω | lam < Real.sqrt (N : ℝ) *
      sSup (Set.range fun t : ℝ ↦ (N : ℝ)⁻¹ *
        (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω)) - cdf ν t)} ≤
      Real.exp (-2 * lam ^ 2) := by
  have := isProbabilityMeasure_unifUnit
  have := isProbabilityMeasure_prodUnif N
  let Q : (Fin N → ℝ) → (Fin N → ℝ) := fun u i ↦ ν.quantile (u i)
  have hmpQ : MeasurePreserving Q (prodUnif N) (Measure.pi fun _ : Fin N ↦ ν) :=
    MeasureTheory.measurePreserving_pi (fun _ : Fin N ↦ unifUnit) (fun _ : Fin N ↦ ν) fun _ ↦ by
      rw [show unifUnit = volume.restrict (Ioo (0 : ℝ) 1) from
        (MeasureTheory.restrict_Ioo_eq_restrict_Icc (μ := volume)).symm]
      exact Measure.measurePreserving_quantile ν
  have hmapX : μ.map (fun ω i ↦ X i ω) = Measure.pi fun _ : Fin N ↦ ν := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX_meas i).aemeasurable)).mp hX_indep]
    congr 1; funext i; exact hX_law i
  set E_gen : Set (Fin N → ℝ) := {x | lam < Real.sqrt (N : ℝ) *
    sSup (Set.range fun t : ℝ ↦ (N : ℝ)⁻¹ *
      (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (x i)) - cdf ν t)}
  set E_unif : Set (Fin N → ℝ) := {u | lam < Real.sqrt (N : ℝ) *
    sSup ((fun s : ℝ ↦ (N : ℝ)⁻¹ *
      (∑ i : Fin N, (Iic s).indicator (fun _ ↦ (1 : ℝ)) (u i)) - s) '' Icc (0 : ℝ) 1)}
  have hE_meas : MeasurableSet E_gen := measurableSet_generalExcess_gt hN ν lam
  change μ.real ((fun ω i ↦ X i ω) ⁻¹' E_gen) ≤ _
  rw [← map_measureReal_apply (measurable_pi_iff.mpr hX_meas) hE_meas, hmapX, ← hmpQ.map_eq,
    map_measureReal_apply hmpQ.measurable hE_meas]
  have hae_sub : ∀ᵐ u ∂(prodUnif N), u ∈ Q ⁻¹' E_gen → u ∈ E_unif := by
    filter_upwards [prodUnif_ae_mem_Ioo N] with u hu hQ
    have hsup_le :
        sSup (Set.range fun t : ℝ ↦ (N : ℝ)⁻¹ *
          (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (Q u i)) - cdf ν t) ≤
        sSup ((fun s : ℝ ↦ (N : ℝ)⁻¹ *
          (∑ i : Fin N, (Iic s).indicator (fun _ ↦ (1 : ℝ)) (u i)) - s) '' Icc (0 : ℝ) 1) := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩; dsimp only
      set s : ℝ := cdf ν t
      have hs : s ∈ Icc (0 : ℝ) 1 := ⟨cdf_nonneg ν t, cdf_le_one ν t⟩
      rcases hs.2.eq_or_lt with hs1 | hs1
      · have h0_le : 0 ≤ sSup ((fun s : ℝ ↦ (N : ℝ)⁻¹ *
            (∑ i : Fin N, (Iic s).indicator (fun _ ↦ (1 : ℝ)) (u i)) - s) '' Icc (0 : ℝ) 1) :=
          le_trans (by
            have hnonneg : 0 ≤ (N : ℝ)⁻¹ *
                ∑ i : Fin N, (Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (u i) :=
              mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
                (Finset.sum_nonneg fun i _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            linarith) (le_csSup (uniformExcess_bddAbove u) ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩)
        linarith [empAvg_le_one (Q u) t]
      · have hsum_eq : ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (Q u i) =
            ∑ i : Fin N, (Iic s).indicator (fun _ ↦ (1 : ℝ)) (u i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hiff : Q u i ≤ t ↔ u i ≤ s := ν.quantile_le_iff (hu i).1 (hu i).2
            by_cases h : u i ≤ s <;> simp [h, hiff]
        rw [hsum_eq]; exact le_csSup (uniformExcess_bddAbove u) ⟨s, hs, rfl⟩
    exact lt_of_lt_of_le hQ (mul_le_mul_of_nonneg_left hsup_le (Real.sqrt_nonneg _))
  have hle : (prodUnif N).real (Q ⁻¹' E_gen) ≤ (prodUnif N).real E_unif := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
  exact hle.trans (one_sided_dkw_prodUnif hN hlam)

/-- **Two-sided Dvoretzky--Kiefer--Wolfowitz--Massart inequality for arbitrary i.i.d. real laws.**
For mutually independent measurable random variables $X_1, \dots, X_N$ ($N \ge 1$) with common
distribution $\nu$ and any $\lambda \ge 0$,
\[
  \mu\Bigl\{\omega : \sqrt{N} \sup_{t \in \mathbb{R}}
    \Bigl|\frac{1}{N} \sum_{i=1}^N \mathbf{1}_{X_i(\omega) \le t} - F_\nu(t)\Bigr| > \lambda\Bigr\}
  \le 2 \exp(-2\lambda^2).
\] -/
theorem two_sided_dkw_general {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {X : Fin N → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X μ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hX_law : ∀ i, μ.map (X i) = ν)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    μ.real {ω | lam < Real.sqrt (N : ℝ) *
      sSup (Set.range fun t : ℝ ↦ |(N : ℝ)⁻¹ *
        (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω)) - cdf ν t|)} ≤
      2 * Real.exp (-2 * lam ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  let Y : Fin N → Ω → ℝ := fun i ω ↦ -X i ω
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (hX_meas i).neg
  have hY_indep : iIndepFun Y μ := hX_indep.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  let ν' : Measure ℝ := ν.map Neg.neg
  have hν'_prob : IsProbabilityMeasure ν' :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hY_law : ∀ i, μ.map (Y i) = ν' := fun i ↦ by
    dsimp only [Y, ν']; rw [← hX_law i, Measure.map_map measurable_neg (hX_meas i)]; rfl
  set Epos : Set Ω := {ω | lam < Real.sqrt (N : ℝ) *
    sSup (Set.range fun t : ℝ ↦ (N : ℝ)⁻¹ *
      (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω)) - cdf ν t)}
  set Eneg : Set Ω := {ω | lam < Real.sqrt (N : ℝ) *
    sSup (Set.range fun s : ℝ ↦ (N : ℝ)⁻¹ *
      (∑ i : Fin N, (Iic s).indicator (fun _ ↦ (1 : ℝ)) (Y i ω)) - cdf ν' s)}
  have hsub : {ω | lam < Real.sqrt (N : ℝ) *
      sSup (Set.range fun t : ℝ ↦ |(N : ℝ)⁻¹ *
        (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω)) - cdf ν t|)} ⊆
      Epos ∪ Eneg := by
    intro ω hω
    have hbdd_abs : BddAbove (Set.range fun t : ℝ ↦ |(N : ℝ)⁻¹ *
        (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω)) - cdf ν t|) :=
      ⟨2, by
        rintro _ ⟨t, rfl⟩
        have h1 : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω) :=
          mul_nonneg (inv_nonneg.mpr hNpos.le)
            (Finset.sum_nonneg fun i _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        rw [abs_le]
        constructor <;> linarith [empAvg_le_one (fun i ↦ X i ω) t, cdf_nonneg ν t, cdf_le_one ν t]⟩
    obtain ⟨_, ⟨t, rfl⟩, hlt⟩ :=
      (lt_csSup_iff hbdd_abs (Set.range_nonempty _)).mp ((div_lt_iff₀' hsqrt).mpr hω)
    rcases lt_abs.mp hlt with hpos | hneg
    · exact Or.inl ((div_lt_iff₀' hsqrt).mp (lt_of_lt_of_le hpos
        (le_csSup (generalExcess_bddAbove (cdf ν) (cdf_nonneg ν) (fun i ↦ X i ω)) ⟨t, rfl⟩)))
    · right
      have hcdf_eq : cdf ν t = 1 - ν'.real (Iio (-t)) := by
        rw [cdf_eq_real]
        have hcomp : ν.real (Iic t) + ν.real (Ioi t) = 1 := by
          have h1 := measureReal_add_measureReal_compl (μ := ν) (s := Iic t) measurableSet_Iic
          rw [compl_Iic, probReal_univ] at h1; exact h1
        have hmap_iio : ν'.real (Iio (-t)) = ν.real (Ioi t) := by
          dsimp only [ν']; rw [map_measureReal_apply measurable_neg measurableSet_Iio]
          congr 1; ext x; simp
        linarith
      have hsum_eq : (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω) =
          1 - (N : ℝ)⁻¹ * ∑ i : Fin N, (Iio (-t)).indicator (fun _ ↦ (1 : ℝ)) (Y i ω) := by
        have hadd : ∑ i : Fin N, ((Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω) +
            (Iio (-t)).indicator (fun _ ↦ (1 : ℝ)) (Y i ω)) = (N : ℝ) := by
          calc _ = ∑ _i : Fin N, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
                dsimp only [Y]; by_cases hi : X i ω ≤ t
                · simp [hi, show ¬ -X i ω < -t by linarith]
                · simp [hi, show -X i ω < -t by linarith]
            _ = (N : ℝ) := by simp
        rw [Finset.sum_add_distrib] at hadd
        have := congrArg (fun z : ℝ ↦ (N : ℝ)⁻¹ * z) hadd
        rw [mul_add, inv_mul_cancel₀ hNpos.ne'] at this; linarith
      let below : Finset (Fin N) := Finset.univ.filter fun i ↦ Y i ω < -t
      let s' : ℝ := if h : below.Nonempty then below.sup' h (fun i ↦ Y i ω) else -t - 1
      have hs'_lt : s' < -t := by
        dsimp only [s']; split_ifs with h
        · exact (Finset.sup'_lt_iff _).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
        · linarith
      have hsum_s' : ∑ i : Fin N, (Iic s').indicator (fun _ ↦ (1 : ℝ)) (Y i ω) =
          ∑ i : Fin N, (Iio (-t)).indicator (fun _ ↦ (1 : ℝ)) (Y i ω) :=
        Finset.sum_congr rfl fun i _ ↦ by
          by_cases hi : Y i ω < -t
          · have hmem : i ∈ below := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
            have hle : Y i ω ≤ s' := by
              dsimp only [s']; rw [dite_eq_left ⟨i, hmem⟩]
              exact Finset.le_sup' (fun j ↦ Y j ω) hmem
            simp [hi, hle]
          · simp [hi, show ¬ Y i ω ≤ s' by linarith]
      have hcdf_s' : cdf ν' s' ≤ ν'.real (Iio (-t)) := by
        rw [cdf_eq_real]; exact measureReal_mono fun y hy ↦ (mem_Iic.mp hy).trans_lt hs'_lt
      have hlt_s' : lam / Real.sqrt (N : ℝ) <
          (N : ℝ)⁻¹ * ∑ i : Fin N, (Iic s').indicator (fun _ ↦ (1 : ℝ)) (Y i ω) - cdf ν' s' := by
        rw [hsum_s']; linarith
      exact (div_lt_iff₀' hsqrt).mp (lt_of_lt_of_le hlt_s'
        (le_csSup (generalExcess_bddAbove (cdf ν') (cdf_nonneg ν') (fun i ↦ Y i ω)) ⟨s', rfl⟩))
  calc μ.real {ω | lam < Real.sqrt (N : ℝ) *
        sSup (Set.range fun t : ℝ ↦ |(N : ℝ)⁻¹ *
          (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (X i ω)) - cdf ν t|)}
      ≤ μ.real (Epos ∪ Eneg) := measureReal_mono hsub
    _ ≤ μ.real Epos + μ.real Eneg := measureReal_union_le Epos Eneg
    _ ≤ Real.exp (-2 * lam ^ 2) + Real.exp (-2 * lam ^ 2) :=
        add_le_add (one_sided_dkw_general hN hX_meas hX_indep hX_law hlam)
          (one_sided_dkw_general hN hY_meas hY_indep hY_law hlam)
    _ = 2 * Real.exp (-2 * lam ^ 2) := by ring

end MainTheorems

/-! ### Sharpness witness when independence is dropped -/

section Sharpness

/-- **Sharpness of independence in the one-sided DKW inequality.**
For $N = 2$, taking $U_0 = U_1 \sim \mathrm{Unif}[0, 1]$ identically (dropping mutual
independence) and $\lambda = \sqrt{2}/2$, the one-sided exceedance probability is at least $1/2$,
strictly exceeding $\exp(-2\lambda^2) = e^{-1}$. -/
theorem exists_dependent_uniform_refuting_dkw :
    ∃ (N : ℕ) (_ : 0 < N) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ)
      (U : Fin N → ℝ → ℝ) (lam : ℝ),
      0 ≤ lam ∧
      (∀ i, Measurable (U i)) ∧
      (∀ i, μ.map (U i) = volume.restrict (Icc (0 : ℝ) 1)) ∧
      Real.exp (-2 * lam ^ 2) <
        μ.real {ω | lam < Real.sqrt (N : ℝ) *
          sSup ((fun t : ℝ ↦ (N : ℝ)⁻¹ *
            (∑ i : Fin N, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (U i ω)) - t) '' Icc (0 : ℝ) 1)} := by
  have := isProbabilityMeasure_unifUnit
  refine ⟨2, by norm_num, unifUnit, isProbabilityMeasure_unifUnit, fun _ ω ↦ ω,
    Real.sqrt 2 / 2, by positivity, fun _ ↦ measurable_id, fun _ ↦ Measure.map_id, ?_⟩
  have hsub : Ico (0 : ℝ) (1 / 2) ⊆
      {ω : ℝ | Real.sqrt 2 / 2 < Real.sqrt (2 : ℕ) *
        sSup ((fun t : ℝ ↦ ((2 : ℕ) : ℝ)⁻¹ *
          (∑ _i : Fin 2, (Iic t).indicator (fun _ ↦ (1 : ℝ)) ω) - t) '' Icc (0 : ℝ) 1)} := by
    intro ω hω
    have hsup_ge : 1 - ω ≤ sSup ((fun t : ℝ ↦ ((2 : ℕ) : ℝ)⁻¹ *
        (∑ _i : Fin 2, (Iic t).indicator (fun _ ↦ (1 : ℝ)) ω) - t) '' Icc (0 : ℝ) 1) := by
      have hval : ((2 : ℕ) : ℝ)⁻¹ *
          (∑ _i : Fin 2, (Iic ω).indicator (fun _ ↦ (1 : ℝ)) ω) - ω = 1 - ω := by simp
      rw [← hval]
      exact le_csSup (uniformExcess_bddAbove (fun _ : Fin 2 ↦ ω))
        ⟨ω, ⟨hω.1, hω.2.le.trans (by norm_num)⟩, rfl⟩
    have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : (1 / 2 : ℝ) < 1 - ω := by linarith [hω.2]
    have h2 : Real.sqrt 2 / 2 < Real.sqrt 2 * (1 - ω) := by nlinarith
    change Real.sqrt 2 / 2 < _
    simpa only [Nat.cast_ofNat] using h2.trans_le (mul_le_mul_of_nonneg_left hsup_ge hsqrt2.le)
  have hmeas_ge : (1 / 2 : ℝ) ≤ unifUnit.real {ω : ℝ | Real.sqrt 2 / 2 < Real.sqrt (2 : ℕ) *
      sSup ((fun t : ℝ ↦ ((2 : ℕ) : ℝ)⁻¹ *
        (∑ _i : Fin 2, (Iic t).indicator (fun _ ↦ (1 : ℝ)) ω) - t) '' Icc (0 : ℝ) 1)} := by
    refine le_trans ?_ (measureReal_mono hsub)
    rw [unifUnit, measureReal_def, Measure.restrict_apply measurableSet_Ico,
      show Ico (0 : ℝ) (1 / 2) ∩ Icc (0 : ℝ) 1 = Ico 0 (1 / 2) by
        ext x; simp only [mem_inter_iff, mem_Ico, mem_Icc]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1, h.2.le.trans (by norm_num)⟩⟩,
      Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by norm_num)]
  have hexp_lt : Real.exp (-2 * (Real.sqrt 2 / 2) ^ 2) < 1 / 2 := by
    have hsq : -2 * (Real.sqrt 2 / 2) ^ 2 = -1 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [hsq, Real.exp_neg]
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  exact hexp_lt.trans_le hmeas_ge

end Sharpness

end ProbabilityTheory
