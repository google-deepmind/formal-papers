/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Quadrature.PiecewiseC2Trapezoid

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Order.Interval.Finite

/-!
# Piecewise-$C^2$ Composite Trapezoidal Quadrature Variants

Complementary quadrature infrastructure building on
`PaperLib.NumericalAnalysis.Quadrature.PiecewiseC2Trapezoid` for compact real intervals $[a, b]$
($a \le b$), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Single-panel Lipschitz bound and automatic Lipschitz regularity**:
   `Quadrature.abs_integral_sub_trapezoidalRule_le_of_lipschitz` (obtained as a corollary of the
   sharper midpoint-splitting bound `Quadrature.abs_integral_sub_trapezoidalRule_le_of_lipschitzOn`)
   and `Quadrature.lipschitzOn_of_continuousOn_hasDerivAt_off_finset` (recovering global
   $L$-Lipschitz regularity on $[a, b]$ from continuity on $[a, b]$ and $|f'| \le L$ off a finite
   breakpoint set $F$).
2. **Interior-$C^2$ Peano representation and single-panel bound**:
   `Quadrature.integral_sub_trapezoidalRule_eq_peano_of_Ioo` and
   `Quadrature.abs_integral_sub_trapezoidalRule_le_of_Ioo` establish the exact Peano remainder
   identity requiring only continuity of $f, f'$ on $[a, b]$, differentiability on $(a, b)$, and
   interval-integrability of $f''$, permitting corners at grid nodes.
3. **Piecewise-$C^2$ composite $O(n^{-2})$ convergence**:
   `Quadrature.abs_integral_sub_compositeTrapezoidal_le_of_piecewise_C2` and
   `Quadrature.tendsto_compositeTrapezoidal_of_piecewise_C2` combine the panel-decomposition
   theorem `Quadrature.abs_integral_sub_compositeTrapezoidal_le_of_lipschitzOn_of_panel_bound`
   with `Quadrature.abs_integral_sub_trapezoidalRule_le_of_Ioo`.
4. **Sharpness witnesses**: positive evaluation on $[0, 1]$ for the piecewise-quadratic/affine
   $C^1$ integrand $t \mapsto \mathbf{1}_{t \le 1/2}\,t^2 + \mathbf{1}_{t > 1/2}\,(t - 1/4)$ and
   the kinked integrand $t \mapsto |t - 1/2|$ (including exact $\Theta(n^{-2})$ saturation
   $-1 / (4 n^2)$ on odd grids).

## Main results

- `Quadrature.abs_integral_sub_trapezoidalRule_le_of_lipschitz`
- `Quadrature.lipschitzOn_of_continuousOn_hasDerivAt_off_finset`
- `Quadrature.integral_sub_trapezoidalRule_eq_peano_of_Ioo`
- `Quadrature.abs_integral_sub_trapezoidalRule_le_of_Ioo`
- `Quadrature.abs_integral_sub_compositeTrapezoidal_le_of_piecewise_C2`
- `Quadrature.tendsto_compositeTrapezoidal_of_piecewise_C2`
- `Quadrature.abs_integral_sub_compositeTrapezoidal_pwQuad_le`
- `Quadrature.abs_integral_sub_compositeTrapezoidal_abs_sub_half_le`
- `Quadrature.integral_sub_compositeTrapezoidal_abs_sub_half_odd`

## References

- P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic Press,
  1984, `doi:10.1016/c2013-0-10566-1`, ISBN `9780122063602`.
- E. Süli and D. F. Mayers, *An Introduction to Numerical Analysis*, Cambridge University Press,
  2003, `doi:10.1017/cbo9780511801181`, ISBN `9780511801181`.
- H. Braß and K. Petras, *Quadrature Theory*, Mathematical Surveys and Monographs **178**,
  American Mathematical Society, 2011, `doi:10.1090/surv/178`.
* Ryan H. Vogt, Sarah Strikwerda, *Solving Bang-Bang Problems Using The Immersed Interface
  Method and Integer Programming*, arXiv:2104.08649 (2021) (source licensed under CC BY 4.0).

## Tags

numerical quadrature, composite trapezoidal rule, Peano kernel, Lipschitz, piecewise C2
-/

public section

namespace Quadrature

open Filter MeasureTheory Set intervalIntegral
open scoped Topology Interval

/-! ### 1. Single-Panel Lipschitz Bound and Automatic Lipschitz Regularity -/

section Lipschitz

/-- **Single-panel Lipschitz error bound** for `intervalIntegral.trapezoidalRule`: if `a ≤ b`,
`0 ≤ L`, and `f` is `L`-Lipschitz on `Icc a b`, then
`|(∫ x in a..b, f x) - trapezoidalRule f a b| ≤ (L / 2) * (b - a) ^ 2`. -/
theorem abs_integral_sub_trapezoidalRule_le_of_lipschitz
    {f : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|) :
    |(∫ x in a..b, f x) - trapezoidalRule f a b| ≤ (L / 2) * (b - a) ^ 2 := by
  have hsharp := abs_integral_sub_trapezoidalRule_le_of_lipschitzOn hab hL hlip
  have hle : L * (b - a) ^ 2 / 4 ≤ (L / 2) * (b - a) ^ 2 := by
    have hsq : 0 ≤ (b - a) ^ 2 := sq_nonneg _
    nlinarith
  exact hsharp.trans hle

/-- **Automatic Lipschitz bound from bounded derivative off a finite breakpoint set**: if `a ≤ b`,
`f` is continuous on `Icc a b`, and on `Ioo a b \ (F : Set ℝ)` `f` has derivative `f'` satisfying
`|f' t| ≤ L`, then `f` is `L`-Lipschitz on `Icc a b`. -/
theorem lipschitzOn_of_continuousOn_hasDerivAt_off_finset
    {f f' : ℝ → ℝ} {a b L : ℝ} {F : Finset ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Ioo a b \ (F : Set ℝ), |f' t| ≤ L) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y| := by
  rcases hab.eq_or_lt with rfl | _
  · intro x hx y hy
    rw [Icc_self, mem_singleton_iff] at hx hy
    simp [hx, hy]
  have hmono : ∀ c d : ℝ, c ≤ d → Icc c d ⊆ Icc a b → |f d - f c| ≤ L * (d - c) := by
    intro c d hcd hsub
    refine TauCeti.Icc_induction_of_disjoint_Ioo (p := F) (s := Icc a b)
      (Q := fun u v ↦ |f v - f u| ≤ L * (v - u)) ?_ ?_ hcd hsub
    · intro u v huv huv_sub hdisj
      rcases huv.eq_or_lt with rfl | huv_lt
      · simp
      · have hIoo : Ioo u v ⊆ Ioo a b \ (F : Set ℝ) := fun t ht ↦
          ⟨⟨(huv_sub (left_mem_Icc.mpr huv)).1.trans_lt ht.1,
            ht.2.trans_le (huv_sub (right_mem_Icc.mpr huv)).2⟩,
            Set.disjoint_right.mp hdisj ht⟩
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' huv_lt
          (hcont.mono huv_sub) (fun t ht ↦ hderiv t (hIoo ht))
        have hdiff : f v - f u = f' ξ * (v - u) := by
          rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr huv_lt.ne')]
        rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr huv)]
        exact mul_le_mul_of_nonneg_right (hbound ξ (hIoo hξ)) (sub_nonneg.mpr huv)
    · intro u m v _ _ _ hum hmv
      calc
        |f v - f u| = |(f v - f m) + (f m - f u)| := by ring_nf
        _ ≤ |f v - f m| + |f m - f u| := abs_add_le _ _
        _ ≤ L * (v - m) + L * (m - u) := add_le_add hmv hum
        _ = L * (v - u) := by ring
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (f x) (f y), abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hmono x y hxy (Icc_subset_Icc hx.1 hy.2)
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hmono y x hyx (Icc_subset_Icc hy.1 hx.2)

end Lipschitz

/-! ### 2. Interior-`C²` Peano Kernel Identity and Single-Panel Bound -/

section InteriorPeano

private lemma integral_peano_kernel_of_le (a b : ℝ) :
    ∫ x in a..b, (b - x) * (x - a) = (b - a) ^ 3 / 6 := by
  have heq : ∫ x in a..b, (b - x) * (x - a) =
      ∫ x in a..b, (-x ^ 2 + (a + b) * x - a * b) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  have h1 : IntervalIntegrable (fun x : ℝ ↦ -x ^ 2) volume a b :=
    (continuous_pow 2).neg.intervalIntegrable a b
  have h2 : IntervalIntegrable (fun x : ℝ ↦ (a + b) * x) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  rw [heq, intervalIntegral.integral_sub (h1.add h2) intervalIntegrable_const,
    intervalIntegral.integral_add h1 h2, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, integral_pow, integral_id,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Interior-$C^2$ Peano kernel error identity** for `intervalIntegral.trapezoidalRule`: if
`a ≤ b`, `f` and `f'` are continuous on `Icc a b`, `f` has derivative `f'` on `Ioo a b`, `f'` has
derivative `f''` on `Ioo a b`, and `f''` is interval-integrable on `a..b`, then
`(∫ x in a..b, f x) - trapezoidalRule f a b = (1 / 2) * ∫ x in a..b, (x - a) * (x - b) * f'' x`.
Endpoint derivatives at `a` and `b` are not required. -/
theorem integral_sub_trapezoidalRule_eq_peano_of_Ioo {f f' f'' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf'_cont : ContinuousOn f' (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hf'' : IntervalIntegrable f'' volume a b) :
    (∫ x in a..b, f x) - trapezoidalRule f a b =
      (1 / 2) * ∫ x in a..b, (x - a) * (x - b) * f'' x := by
  let K : ℝ → ℝ := fun x ↦ (1 / 2) * ((x - a) * (x - b))
  let K' : ℝ → ℝ := fun x ↦ x - (a + b) / 2
  let G : ℝ → ℝ := fun x ↦ K x * f' x - K' x * f x
  have hK_cont : Continuous K := by fun_prop
  have hK'_cont : Continuous K' := by fun_prop
  have hG_cont : ContinuousOn G (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (hK_cont.continuousOn.mul hf'_cont).sub (hK'_cont.continuousOn.mul hf_cont)
  have hG_deriv : ∀ x ∈ Ioo (min a b) (max a b),
      HasDerivWithinAt G (K x * f'' x - f x) (Ioi x) x := by
    intro x hx
    rw [min_eq_left hab, max_eq_right hab] at hx
    have hK : HasDerivAt K (K' x) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
      have h2 : HasDerivAt (fun t : ℝ ↦ t - b) 1 x := (hasDerivAt_id x).sub_const b
      convert ((h1.mul h2).const_mul (1 / 2 : ℝ)) using 1
      dsimp only [K']
      ring
    have hK' : HasDerivAt K' 1 x := (hasDerivAt_id x).sub_const ((a + b) / 2)
    have hG_at : HasDerivAt G (K x * f'' x - f x) x := by
      convert (hK.mul (hf' x hx)).sub (hK'.mul (hf x hx)) using 1
      ring
    exact hG_at.hasDerivWithinAt
  have hKf'' : IntervalIntegrable (fun x ↦ K x * f'' x) volume a b := by
    simpa only [mul_comm] using hf''.continuousOn_mul hK_cont.continuousOn
  have hf_int : IntervalIntegrable f volume a b := hf_cont.intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    hG_cont hG_deriv (hKf''.sub hf_int)
  rw [intervalIntegral.integral_sub hKf'' hf_int] at hftc
  have hGb : G b = -((b - a) / 2 * f b) := by
    dsimp only [G, K, K']
    ring
  have hGa : G a = (b - a) / 2 * f a := by
    dsimp only [G, K, K']
    ring
  have hpull : (1 / 2) * ∫ x in a..b, (x - a) * (x - b) * f'' x =
      ∫ x in a..b, K x * f'' x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [K]
    ring
  rw [hpull]
  rw [hGb, hGa] at hftc
  rw [trapezoidalRule_def]
  linarith

/-- **Sharp single-panel interior-$C^2$ error bound** for `intervalIntegral.trapezoidalRule`:
if `a ≤ b`, `f` and `f'` are continuous on `Icc a b`, `f` has derivative `f'` on `Ioo a b`, `f'`
has derivative `f''` on `Ioo a b`, `f''` is interval-integrable on `a..b`, and `|f'' x| ≤ M` on
`Ioo a b`, then `|(∫ x in a..b, f x) - trapezoidalRule f a b| ≤ M * (b - a) ^ 3 / 12`. -/
theorem abs_integral_sub_trapezoidalRule_le_of_Ioo {f f' f'' : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf'_cont : ContinuousOn f' (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hf'' : IntervalIntegrable f'' volume a b)
    (hM : ∀ x ∈ Ioo a b, |f'' x| ≤ M) :
    |(∫ x in a..b, f x) - trapezoidalRule f a b| ≤ M * (b - a) ^ 3 / 12 := by
  rw [integral_sub_trapezoidalRule_eq_peano_of_Ioo hab hf_cont hf'_cont hf hf' hf'', abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hbound : |∫ x in a..b, (x - a) * (x - b) * f'' x| ≤
      ∫ x in a..b, M * ((b - x) * (x - a)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    refine intervalIntegral.integral_mono_on_of_le_Ioo hab ?_ ?_ ?_
    · have hcont : ContinuousOn (fun x : ℝ ↦ (x - a) * (x - b)) [[a, b]] :=
        (by fun_prop : Continuous fun x : ℝ ↦ (x - a) * (x - b)).continuousOn
      exact (hf''.continuousOn_mul hcont).abs
    · exact (by fun_prop : Continuous fun x : ℝ ↦ M * ((b - x) * (x - a))).intervalIntegrable a b
    · intro x hx
      have hx1 : 0 ≤ x - a := sub_nonneg.mpr hx.1.le
      have hx2 : 0 ≤ b - x := sub_nonneg.mpr hx.2.le
      have hker : |(x - a) * (x - b)| = (b - x) * (x - a) := by
        rw [show (x - a) * (x - b) = -((b - x) * (x - a)) by ring, abs_neg,
          abs_of_nonneg (mul_nonneg hx2 hx1)]
      rw [abs_mul, hker, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM x hx) (mul_nonneg hx2 hx1)
  calc
    (1 / 2) * |∫ x in a..b, (x - a) * (x - b) * f'' x|
        ≤ (1 / 2) * ∫ x in a..b, M * ((b - x) * (x - a)) :=
          mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = (1 / 2) * (M * ∫ x in a..b, (b - x) * (x - a)) := by
          rw [intervalIntegral.integral_const_mul]
    _ = (1 / 2) * (M * ((b - a) ^ 3 / 6)) := by
          rw [integral_peano_kernel_of_le]
    _ = M * (b - a) ^ 3 / 12 := by ring

end InteriorPeano

/-! ### 3. Piecewise-`C²` Composite Error Bound and Nodal Perturbation Stability -/

section CompositePiecewise

/-- **Piecewise-$C^2$ composite trapezoidal $O(h^2)$ error theorem**: suppose `a ≤ b`, `0 < n`,
`0 ≤ L`, `0 ≤ M`, `f` is continuous and `L`-Lipschitz on `Icc a b`, and on every closed subinterval
`[c, d] ⊆ Icc a b` (`c ≤ d`) whose open interior `Ioo c d` is disjoint from a finite breakpoint set
`F`, `f` admits local `C^2` derivatives `f', f''` with `ContinuousOn f' (Icc c d)`,
`HasDerivAt f (f' x) x` and `HasDerivAt f' (f'' x) x` on `Ioo c d`,
`IntervalIntegrable f'' volume c d`, and `|f'' x| ≤ M` on `Ioo c d`. Splitting the `n`
uniform panels into regular panels (avoiding `F`)
and at most `F.card` irregular panels (straddling a breakpoint in `F`) gives
`|(∫ x in a..b, f x) - compositeTrapezoidal f a b n| ≤
  M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) + (F.card : ℝ) * (L / 2) * (b - a) ^ 2 / (n : ℝ) ^ 2`. -/
theorem abs_integral_sub_compositeTrapezoidal_le_of_piecewise_C2
    {f : ℝ → ℝ} {a b L M : ℝ} {n : ℕ} {F : Finset ℝ}
    (hab : a ≤ b) (hn : 0 < n) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hcont : ContinuousOn f (Icc a b))
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|)
    (hC2 : ∀ c d : ℝ, c ≤ d → Icc c d ⊆ Icc a b → Disjoint (F : Set ℝ) (Ioo c d) →
      ∃ f' f'' : ℝ → ℝ, ContinuousOn f' (Icc c d) ∧
        (∀ x ∈ Ioo c d, HasDerivAt f (f' x) x) ∧
        (∀ x ∈ Ioo c d, HasDerivAt f' (f'' x) x) ∧
        IntervalIntegrable f'' volume c d ∧
        (∀ x ∈ Ioo c d, |f'' x| ≤ M)) :
    |(∫ x in a..b, f x) - compositeTrapezoidal f a b n| ≤
      M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) +
        (F.card : ℝ) * (L / 2) * (b - a) ^ 2 / (n : ℝ) ^ 2 := by
  have hpiece := abs_integral_sub_compositeTrapezoidal_le_of_lipschitzOn_of_panel_bound
    hab hn hL hM hlip fun u v huv hsub hno ↦ by
      have hdisj : Disjoint (F : Set ℝ) (Ioo u v) :=
        Set.disjoint_left.mpr fun s hs ↦ hno s (Finset.mem_coe.mp hs)
      obtain ⟨f', f'', hf'_cont, hf_deriv, hf'_deriv, hf''_int, hf''_bound⟩ :=
        hC2 u v huv.le hsub hdisj
      exact abs_integral_sub_trapezoidalRule_le_of_Ioo huv.le
        (hcont.mono hsub) hf'_cont hf_deriv hf'_deriv hf''_int hf''_bound
  have hcoeff : (F.card : ℝ) * L / 4 ≤ (F.card : ℝ) * (L / 2) := by
    have hnn : 0 ≤ (F.card : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL
    linarith
  have hsq : 0 ≤ ((b - a) / (n : ℝ)) ^ 2 := sq_nonneg _
  have hle : ((F.card : ℝ) * L / 4 + M * (b - a) / 12) * ((b - a) / (n : ℝ)) ^ 2 ≤
      M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) +
        (F.card : ℝ) * (L / 2) * (b - a) ^ 2 / (n : ℝ) ^ 2 := by
    calc
      ((F.card : ℝ) * L / 4 + M * (b - a) / 12) * ((b - a) / (n : ℝ)) ^ 2
          ≤ ((F.card : ℝ) * (L / 2) + M * (b - a) / 12) * ((b - a) / (n : ℝ)) ^ 2 := by
            nlinarith
      _ = M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) +
            (F.card : ℝ) * (L / 2) * (b - a) ^ 2 / (n : ℝ) ^ 2 := by
            ring
  exact hpiece.trans hle

/-- **Asymptotic convergence for piecewise-$C^2$ integrands**: under the hypotheses of
`abs_integral_sub_compositeTrapezoidal_le_of_piecewise_C2`,
`compositeTrapezoidal f a b n → ∫ x in a..b, f x` as `n → ∞`. -/
theorem tendsto_compositeTrapezoidal_of_piecewise_C2
    {f : ℝ → ℝ} {a b L M : ℝ} {F : Finset ℝ}
    (hab : a ≤ b) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hcont : ContinuousOn f (Icc a b))
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|)
    (hC2 : ∀ c d : ℝ, c ≤ d → Icc c d ⊆ Icc a b → Disjoint (F : Set ℝ) (Ioo c d) →
      ∃ f' f'' : ℝ → ℝ, ContinuousOn f' (Icc c d) ∧
        (∀ x ∈ Ioo c d, HasDerivAt f (f' x) x) ∧
        (∀ x ∈ Ioo c d, HasDerivAt f' (f'' x) x) ∧
        IntervalIntegrable f'' volume c d ∧
        (∀ x ∈ Ioo c d, |f'' x| ≤ M)) :
    Tendsto (fun n ↦ compositeTrapezoidal f a b n) atTop (nhds (∫ x in a..b, f x)) := by
  let C : ℝ := M * (b - a) ^ 3 / 12 + (F.card : ℝ) * (L / 2) * (b - a) ^ 2
  have hC_nn : 0 ≤ C := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    exact add_nonneg (div_nonneg (mul_nonneg hM (pow_nonneg hba 3)) (by norm_num))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hL zero_le_two)) (pow_nonneg hba 2))
  have hzero : Tendsto (fun n : ℕ ↦ C / (n : ℝ) ^ 2) atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa only [mul_zero, div_eq_mul_inv] using hinv.const_mul C
  rw [Metric.tendsto_atTop] at hzero ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hzero ε hε
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn)
  have hle := abs_integral_sub_compositeTrapezoidal_le_of_piecewise_C2
    hab hn_pos hL hM hcont hlip hC2
  have hbound_eq : M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) +
      (F.card : ℝ) * (L / 2) * (b - a) ^ 2 / (n : ℝ) ^ 2 = C / (n : ℝ) ^ 2 := by
    dsimp only [C]
    ring
  have hN_n := hN n (le_trans (le_max_left N 1) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC_nn (sq_nonneg _))] at hN_n
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (hbound_eq ▸ hle) hN_n

end CompositePiecewise

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma le_or_ge_of_notMem_Ioo {c d p : ℝ} (hp : p ∉ Ioo c d) : d ≤ p ∨ p ≤ c := by
  by_contra hcon
  push Not at hcon
  exact hp ⟨hcon.2, hcon.1⟩

private lemma sum_range_nat_cast (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (k : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Positive piecewise-$C^2$ witness on `[0, 1]`**: the continuous piecewise quadratic/affine
function `f(t) = if t ≤ 1 / 2 then t ^ 2 else t - 1 / 4` (with `f'(t) = 2 * t` on `[0, 1 / 2]` and
`f'(t) = 1` on `[1 / 2, 1]`, and a second-derivative jump of `2` at `t = 1 / 2`) satisfies
`abs_integral_sub_compositeTrapezoidal_le_of_piecewise_C2` with `F = {1 / 2}`, `L = 1`, `M = 2`,
yielding the $O(n^{-2})$ composite trapezoidal error bound `2 / (3 * (n : ℝ) ^ 2)` for every
`0 < n`. -/
theorem abs_integral_sub_compositeTrapezoidal_pwQuad_le {n : ℕ} (hn : 0 < n) :
    let f : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then t ^ 2 else t - 1 / 4
    |(∫ t in (0 : ℝ)..1, f t) - compositeTrapezoidal f 0 1 n| ≤ 2 / (3 * (n : ℝ) ^ 2) := by
  intro f
  have hcont : ContinuousOn f (Icc 0 1) :=
    (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht ↦ by
      dsimp only [id] at ht
      rw [ht]
      norm_num).continuousOn
  let f' : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 2 * t else 1
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1 \ (({1 / 2} : Finset ℝ) : Set ℝ),
      HasDerivAt f (f' t) t := by
    intro t ht
    have hne : t ≠ 1 / 2 := by simpa using ht.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hf'_eq : f' t = 2 * t := ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h
      rw [hf'_eq]
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        convert hasDerivAt_pow 2 t using 1
        ring
      refine hsq.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hlt] with s hs
      exact ite_eq_left_iff.mpr fun h ↦ absurd hs.le h
    · have hf'_eq : f' t = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)
      rw [hf'_eq]
      have hlin : HasDerivAt (fun s : ℝ ↦ s - 1 / 4) 1 t :=
        (hasDerivAt_id t).sub_const (1 / 4 : ℝ)
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hgt] with s hs
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs)
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1 \ (({1 / 2} : Finset ℝ) : Set ℝ), |f' t| ≤ 1 := by
    intro t ht
    dsimp only [f']
    split_ifs with hle
    · rw [abs_of_nonneg (by linarith [ht.1.1])]
      linarith
    · norm_num
  have hlip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ 1 * |x - y| :=
    lipschitzOn_of_continuousOn_hasDerivAt_off_finset zero_le_one hcont hderiv hbound
  have hC2 : ∀ c d : ℝ, c ≤ d → Icc c d ⊆ Icc (0 : ℝ) 1 →
      Disjoint (({1 / 2} : Finset ℝ) : Set ℝ) (Ioo c d) →
      ∃ g' g'' : ℝ → ℝ, ContinuousOn g' (Icc c d) ∧
        (∀ x ∈ Ioo c d, HasDerivAt f (g' x) x) ∧
        (∀ x ∈ Ioo c d, HasDerivAt g' (g'' x) x) ∧
        IntervalIntegrable g'' volume c d ∧
        (∀ x ∈ Ioo c d, |g'' x| ≤ 2) := by
    intro c d _ _ hdisj
    have hnot : (1 / 2 : ℝ) ∉ Ioo c d := Set.disjoint_left.mp hdisj (by simp)
    rcases le_or_ge_of_notMem_Ioo hnot with hd | hc
    · refine ⟨fun x ↦ 2 * x, fun _ ↦ 2, (by fun_prop : Continuous fun x : ℝ ↦ 2 * x).continuousOn,
        fun x hx ↦ ?_, fun x _ ↦ ?_, intervalIntegrable_const, fun _ _ ↦ by norm_num⟩
      · have hx_lt : x < 1 / 2 := hx.2.trans_le hd
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x) x := by
          convert hasDerivAt_pow 2 x using 1
          ring
        refine hsq.congr_of_eventuallyEq ?_
        filter_upwards [gt_mem_nhds hx_lt] with s hs
        exact ite_eq_left_iff.mpr fun h ↦ absurd hs.le h
      · simpa only [mul_one] using (hasDerivAt_id' x).const_mul 2
    · refine ⟨fun _ ↦ 1, fun _ ↦ 0, continuousOn_const, fun x hx ↦ ?_,
        fun x _ ↦ hasDerivAt_const x 1, intervalIntegrable_const, fun _ _ ↦ by norm_num⟩
      have hx_gt : 1 / 2 < x := hc.trans_lt hx.1
      have hlin : HasDerivAt (fun s : ℝ ↦ s - 1 / 4) 1 x :=
        (hasDerivAt_id x).sub_const (1 / 4 : ℝ)
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hx_gt] with s hs
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs)
  have hpw := abs_integral_sub_compositeTrapezoidal_le_of_piecewise_C2
    (F := ({1 / 2} : Finset ℝ)) zero_le_one hn zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
    hcont hlip hC2
  refine hpw.trans_eq ?_
  simp only [Finset.card_singleton, Nat.cast_one]
  ring

/-- **Positive kinked sharpness witness on `[0, 1]`**: the piecewise-affine function
`t ↦ |t - 1 / 2|` (which has `L = 1` and `M = 0` off `F = {1 / 2}`) satisfies the $O(n^{-2})$
bound `|(∫ t in 0..1, |t - 1 / 2|) - compositeTrapezoidal (fun t ↦ |t - 1 / 2|) 0 1 n| ≤
  1 / (2 * (n : ℝ) ^ 2)` for every `0 < n`. -/
theorem abs_integral_sub_compositeTrapezoidal_abs_sub_half_le {n : ℕ} (hn : 0 < n) :
    |(∫ t in (0 : ℝ)..1, |t - 1 / 2|) -
        compositeTrapezoidal (fun t ↦ |t - 1 / 2|) 0 1 n| ≤
      1 / (2 * (n : ℝ) ^ 2) := by
  have hsharp := abs_integral_sub_compositeTrapezoidal_kinkedHalf_le hn
  have hle : 1 / (4 * (n : ℝ) ^ 2) ≤ 1 / (2 * (n : ℝ) ^ 2) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hn)
    gcongr
    norm_num
  exact hsharp.trans hle

/-- **Exact $\Theta(n^{-2})$ kink saturation on odd grids**: on `[0, 1]` with `n = 2 * m + 1`, the
kinked function `t ↦ |t - 1 / 2|` (which has `M = 0` off `F = {1 / 2}`) has exact composite
trapezoidal error `-(1 / (4 * ((2 * m + 1 : ℕ) : ℝ) ^ 2))`, matching the $O(n^{-2})$ rate up to
a constant factor of `2`. -/
theorem integral_sub_compositeTrapezoidal_abs_sub_half_odd (m : ℕ) :
    (∫ t in (0 : ℝ)..1, |t - 1 / 2|) -
        compositeTrapezoidal (fun t ↦ |t - 1 / 2|) 0 1 (2 * m + 1) =
      -(1 / (4 * ((2 * m + 1 : ℕ) : ℝ) ^ 2)) := by
  have hint : ∫ t in (0 : ℝ)..1, |t - 1 / 2| = 1 / 4 := by
    have hcont : Continuous (fun t : ℝ ↦ |t - 1 / 2|) :=
      (continuous_id.sub continuous_const).abs
    have hid : IntervalIntegrable (fun t : ℝ ↦ t) volume (0 : ℝ) (1 / 2) :=
      (by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable _ _
    have hid2 : IntervalIntegrable (fun t : ℝ ↦ t) volume (1 / 2 : ℝ) 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable _ _
    have hL : ∫ t in (0 : ℝ)..(1 / 2), |t - 1 / 2| = 1 / 8 := by
      have hc : ∫ t in (0 : ℝ)..(1 / 2), |t - 1 / 2| = ∫ t in (0 : ℝ)..(1 / 2), (1 / 2 - t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
      rw [hc, intervalIntegral.integral_sub intervalIntegrable_const hid,
        intervalIntegral.integral_const, smul_eq_mul, integral_id]
      norm_num
    have hR : ∫ t in (1 / 2 : ℝ)..1, |t - 1 / 2| = 1 / 8 := by
      have hc : ∫ t in (1 / 2 : ℝ)..1, |t - 1 / 2| = ∫ t in (1 / 2 : ℝ)..1, (t - 1 / 2) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
        exact abs_of_nonneg (sub_nonneg.mpr ht.1)
      rw [hc, intervalIntegral.integral_sub hid2 intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1), hL, hR]
    norm_num
  let n : ℕ := 2 * m + 1
  have hn : n ≠ 0 := Nat.succ_ne_zero (2 * m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    dsimp only [n]
    positivity
  have hcomp_eq : compositeTrapezoidal (fun t ↦ |t - 1 / 2|) 0 1 n =
      (1 / (n : ℝ)) *
        ((1 / 2 : ℝ) + ∑ k ∈ Finset.Ico 1 n, |(k : ℝ) / (n : ℝ) - 1 / 2|) := by
    rw [compositeTrapezoidal_eq_step_mul_sum_Ico _ 0 1 hn, trapezoidalStep_def, sub_zero]
    have h01 : (|(0 : ℝ) - 1 / 2| + |(1 : ℝ) - 1 / 2|) / 2 = 1 / 2 := by norm_num
    rw [h01]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [trapezoidalNode_def, trapezoidalStep_def, sub_zero, zero_add, mul_one_div]
  have hsum_split : ∑ k ∈ Finset.Ico 1 n, |(k : ℝ) / (n : ℝ) - 1 / 2| =
      (∑ k ∈ Finset.Ico 1 (m + 1), |(k : ℝ) / (n : ℝ) - 1 / 2|) +
        ∑ k ∈ Finset.Ico (m + 1) n, |(k : ℝ) / (n : ℝ) - 1 / 2| :=
    (Finset.sum_Ico_consecutive (fun k ↦ |(k : ℝ) / (n : ℝ) - 1 / 2|)
      (Nat.succ_le_succ (Nat.zero_le m)) (by dsimp only [n]; omega)).symm
  have hleft_sum : ∑ k ∈ Finset.Ico 1 (m + 1), |(k : ℝ) / (n : ℝ) - 1 / 2| =
      ∑ k ∈ Finset.Ico 1 (m + 1), (1 / 2 - (k : ℝ) / (n : ℝ)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
    have hlt : (k : ℝ) / (n : ℝ) < 1 / 2 := by
      rw [div_lt_div_iff₀ hn_pos two_pos, mul_comm (k : ℝ) 2, one_mul]
      exact_mod_cast (by omega : 2 * k < 2 * m + 1)
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
  have hright_sum : ∑ k ∈ Finset.Ico (m + 1) n, |(k : ℝ) / (n : ℝ) - 1 / 2| =
      ∑ k ∈ Finset.Ico 1 (m + 1), (1 / 2 - (k : ℝ) / (n : ℝ)) := by
    have hcongr : ∑ k ∈ Finset.Ico (m + 1) n, |(k : ℝ) / (n : ℝ) - 1 / 2| =
        ∑ k ∈ Finset.Ico (m + 1) n, ((k : ℝ) / (n : ℝ) - 1 / 2) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ge : m + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hge : 1 / 2 < (k : ℝ) / (n : ℝ) := by
        rw [div_lt_div_iff₀ two_pos hn_pos, one_mul, mul_comm (k : ℝ) 2]
        exact_mod_cast (by omega : 2 * m + 1 < 2 * k)
      exact abs_of_nonneg (sub_nonneg.mpr hge.le)
    rw [hcongr]
    refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
      exact Finset.mem_Ico.mpr
        ⟨by dsimp only [n] at hk2 ⊢; omega, by dsimp only [n] at hk1 ⊢; omega⟩
    · intro k₁ hk₁ k₂ hk₂ h
      rcases Finset.mem_Ico.mp hk₁ with ⟨_, h1⟩
      rcases Finset.mem_Ico.mp hk₂ with ⟨_, h2⟩
      omega
    · intro j hj
      rcases Finset.mem_Ico.mp hj with ⟨hj1, hj2⟩
      exact ⟨n - j, Finset.mem_Ico.mpr ⟨by dsimp only [n] at hj2 ⊢; omega,
        by dsimp only [n] at hj1 ⊢; omega⟩, by dsimp only [n] at hj2 ⊢; omega⟩
    · intro k hk
      have hk_le : k ≤ n := (Finset.mem_Ico.mp hk).2.le
      rw [Nat.cast_sub hk_le, sub_div, div_self hn_pos.ne']
      ring
  have hIco_eval : ∑ k ∈ Finset.Ico 1 (m + 1), (1 / 2 - (k : ℝ) / (n : ℝ)) =
      (m : ℝ) / 2 - (m : ℝ) * ((m : ℝ) + 1) / (2 * (n : ℝ)) := by
    have hsplit_range : ∑ k ∈ Finset.range (m + 1), (k : ℝ) =
        (0 : ℝ) + ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ m)]
      simp
    have hsum_k : ∑ k ∈ Finset.Ico 1 (m + 1), (k : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      linarith [sum_range_nat_cast m]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, add_tsub_cancel_right,
      nsmul_eq_mul, ← Finset.sum_div, hsum_k]
    ring
  rw [hint, hcomp_eq, hsum_split, hleft_sum, hright_sum, hIco_eval]
  have hn_cast : (n : ℝ) = 2 * (m : ℝ) + 1 := by
    dsimp only [n]
    push_cast
    ring
  rw [hn_cast]
  have hden : (2 * (m : ℝ) + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  field_simp
  ring

end Witnesses

end Quadrature
