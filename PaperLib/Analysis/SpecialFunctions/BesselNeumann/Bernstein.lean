module

public import PaperLib.Analysis.SpecialFunctions.Bessel

import PaperLib.Analysis.Contour.HigherOrderPole
import PaperLib.Analysis.Contour.SeriesSummation
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.ConditionalInt
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Bernstein's Inequality for Entire Functions of Exponential Type and Bessel Functions

This module establishes the classical Riesz–Boas interpolation formula and Bernstein's derivative
inequality for bounded entire functions of exponential type at most $1$, together with its
corollary for integer-order Bessel functions of the first kind:

1. **Riesz–Boas interpolation formula** (`Complex.rieszBoas_deriv_eq_tsum`): for any entire
   function `f : ℂ → ℂ` satisfying `∃ M, ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp |z.im|` and bounded on
   `ℝ`, the derivative at every `x : ℝ` satisfies
   $$f'(x) = -\frac{1}{\pi^2} \sum_{n \in \mathbb{Z}} \frac{(-1)^n}{(n - 1/2)^2}\,
   f\bigl(x + \pi (n - 1/2)\bigr),$$
   proved via contour integration of
   $\frac{\pi}{\sin(\pi w)} \frac{f(x + \pi(w - 1/2))}{(w - 1/2)^2}$
   around expanding half-integer squares `TauCeti.Contour.halfIntSquare N`.
2. **Bernstein's inequality** (`Complex.norm_deriv_le_of_exponentialType_one`): if `f : ℂ → ℂ` is
   entire with exponential type at most $1$ (`∃ M, ∀ z, ‖f z‖ ≤ M * Real.exp |z.im|`) and
   `∀ t : ℝ, ‖f t‖ ≤ B`, then `∀ x : ℝ, ‖deriv f x‖ ≤ B`.
3. **Integer-order Bessel exponential type and derivative bound**:
   `Complex.norm_besselJ_int_le_exp_abs_im`, `Complex.norm_besselJ_natCast_le_exp_abs_im`,
   `Real.abs_deriv_besselJ_int_le_iSup`, and `Real.abs_deriv_besselJ_natCast_le_iSup`.
4. **Sharpness witness**: `Complex.sin` and `Real.sin` achieve equality in Bernstein's inequality
   at `0`.

## Main declarations

* `Complex.rieszBoas_deriv_eq_tsum`: Riesz–Boas interpolation series for entire functions of
  exponential type at most $1$ bounded on `ℝ`.
* `Complex.norm_deriv_le_of_exponentialType_one`: Bernstein's inequality on `ℝ` for entire
  functions of exponential type at most $1$.
* `Complex.norm_besselJ_int_le_exp_abs_im`, `Complex.norm_besselJ_natCast_le_exp_abs_im`:
  exponential-type bound `‖Complex.besselJ n z‖ ≤ Real.exp |z.im|` for integer orders.
* `Real.abs_deriv_besselJ_int_le_iSup`, `Real.abs_deriv_besselJ_natCast_le_iSup`: Bernstein's
  derivative inequality `|deriv (Real.besselJ n) x| ≤ ⨆ y : ℝ, |Real.besselJ n y|`.
* `Complex.bernstein_sin_sharpness_witness`, `Real.bernstein_sin_sharpness_witness`: sharpness
  witnesses showing equality at `0` for `sin`.

## References

* Xiang He, Renjin Jiang, Fanghua Lin, Zuoqin Wang, *New Qualitative and Quantitative Estimates
  for Neumann Eigenvalues toward Pólya's Conjecture*, arXiv:2610.19455 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter Set Topology
open scoped Real
open TauCeti.Contour

namespace Complex

/-! ### Exponential lower bound for `sin (π z)` on half-integer squares -/

private lemma normSq_sin_pi_mul_eq (z : ℂ) :
    Complex.normSq (Complex.sin ((Real.pi : ℂ) * z)) =
      Real.sin (Real.pi * z.re) ^ 2 + Real.sinh (Real.pi * z.im) ^ 2 := by
  have hz : (Real.pi : ℂ) * z =
      ((Real.pi * z.re : ℝ) : ℂ) + ((Real.pi * z.im : ℝ) : ℂ) * I := by
    nth_rw 1 [← re_add_im z]
    push_cast
    ring
  rw [hz, Complex.sin_add_mul_I, ← ofReal_sin, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sinh,
    ← ofReal_mul, ← ofReal_mul, Complex.normSq_add_mul_I]
  linear_combination Real.sin (Real.pi * z.re) ^ 2 * Real.cosh_sq_sub_sinh_sq (Real.pi * z.im) +
    Real.sinh (Real.pi * z.im) ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * z.re)

private lemma quarter_exp_le_norm_sin_pi_mul_of_mem_frontier_halfIntSquare {N : ℕ} {z : ℂ}
    (hz : z ∈ frontier (halfIntSquare N)) :
    Real.exp (Real.pi * |z.im|) / 4 ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
  rw [mem_frontier_halfIntSquare_iff] at hz
  have hnormSq : ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 =
      Real.sin (Real.pi * z.re) ^ 2 + Real.sinh (Real.pi * z.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_sin_pi_mul_eq]
  have hpos : (0 : ℝ) ≤ (N : ℝ) + 1 / 2 := by positivity
  rcases max_choice |z.re| |z.im| with hmax | hmax
  · have hre : |z.re| = (N : ℝ) + 1 / 2 := hmax.symm.trans hz
    have hcos0 : Real.cos (Real.pi * z.re) = 0 := by
      rcases (abs_eq hpos).mp hre with h | h
      · rw [h, show Real.pi * ((N : ℝ) + 1 / 2) = Real.pi / 2 + (N : ℝ) * Real.pi by ring,
          Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
      · rw [h, show Real.pi * -((N : ℝ) + 1 / 2) = -(Real.pi / 2 + (N : ℝ) * Real.pi) by ring,
          Real.cos_neg, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
    have hsin1 : Real.sin (Real.pi * z.re) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (Real.pi * z.re)
      rw [hcos0] at this
      linarith
    have hcosh_sq : ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 = Real.cosh (Real.pi * |z.im|) ^ 2 := by
      rw [hnormSq, hsin1]
      have habs : Real.sinh (Real.pi * z.im) ^ 2 = Real.sinh (Real.pi * |z.im|) ^ 2 := by
        rcases le_total 0 z.im with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, mul_neg, Real.sinh_neg, neg_sq]
      rw [habs]
      linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * |z.im|)]
    have hcosh_eq : ‖Complex.sin ((Real.pi : ℂ) * z)‖ = Real.cosh (Real.pi * |z.im|) := by
      nlinarith [norm_nonneg (Complex.sin ((Real.pi : ℂ) * z)),
        Real.cosh_pos (Real.pi * |z.im|)]
    rw [hcosh_eq, Real.cosh_eq]
    have h1 : 0 < Real.exp (-(Real.pi * |z.im|)) := Real.exp_pos _
    have h2 : 0 < Real.exp (Real.pi * |z.im|) := Real.exp_pos _
    linarith
  · have him : |z.im| = (N : ℝ) + 1 / 2 := hmax.symm.trans hz
    have hy : 1 ≤ Real.pi * |z.im| := by
      rw [him]
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    have hexp_ge : 2 ≤ Real.exp (2 * (Real.pi * |z.im|)) := by
      have := Real.add_one_le_exp (2 * (Real.pi * |z.im|))
      linarith
    have hexp_neg : Real.exp (-(Real.pi * |z.im|)) ≤ Real.exp (Real.pi * |z.im|) / 2 := by
      rw [le_div_iff₀ zero_lt_two]
      have hmul : Real.exp (2 * (Real.pi * |z.im|)) * Real.exp (-(Real.pi * |z.im|)) =
          Real.exp (Real.pi * |z.im|) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc Real.exp (-(Real.pi * |z.im|)) * 2
          = 2 * Real.exp (-(Real.pi * |z.im|)) := mul_comm _ _
        _ ≤ Real.exp (2 * (Real.pi * |z.im|)) * Real.exp (-(Real.pi * |z.im|)) :=
            mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos _).le
        _ = Real.exp (Real.pi * |z.im|) := hmul
    have hsinh_ge : Real.exp (Real.pi * |z.im|) / 4 ≤ Real.sinh (Real.pi * |z.im|) := by
      rw [Real.sinh_eq]
      linarith
    have habs : Real.sinh (Real.pi * z.im) ^ 2 = Real.sinh (Real.pi * |z.im|) ^ 2 := by
      rcases le_total 0 z.im with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, Real.sinh_neg, neg_sq]
    have hsq : Real.sinh (Real.pi * |z.im|) ^ 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 := by
      rw [hnormSq, habs]
      linarith [sq_nonneg (Real.sin (Real.pi * z.re))]
    have hsinh_nn : 0 ≤ Real.sinh (Real.pi * |z.im|) :=
      le_trans (by positivity) hsinh_ge
    have hsinh_le : Real.sinh (Real.pi * |z.im|) ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ := by
      nlinarith [norm_nonneg (Complex.sin ((Real.pi : ℂ) * z)), hsinh_nn]
    exact hsinh_ge.trans hsinh_le

/-! ### Riesz–Boas interpolation formula -/

private lemma norm_integral_halfIntSquareBoundary_le_aux {N : ℕ} {g : ℂ → ℂ} {B : ℝ}
    (hg_cont : ContinuousOn g (frontier (halfIntSquare N)))
    (hg_le : ∀ z ∈ frontier (halfIntSquare N), ‖g z‖ ≤ B) :
    ‖∫ t in (0 : ℝ)..4, deriv (halfIntSquareBoundary N) t • g (halfIntSquareBoundary N t)‖ ≤
      8 * ((N : ℝ) + 1 / 2) * B := by
  rw [halfIntSquareBoundary_def, halfIntSquare_def] at *
  rw [Complex.integral_rectBoundary hg_cont, halfIntSquareLower_re, halfIntSquareUpper_re,
    halfIntSquareLower_im, halfIntSquareUpper_im]
  set R : ℝ := (N : ℝ) + 1 / 2
  have hR : 0 ≤ R := by positivity
  have hleR : -R ≤ R := by linarith
  have hlen : |R - -R| = 2 * R := by rw [sub_neg_eq_add, abs_of_nonneg (by linarith), two_mul]
  have hhor (y : ℝ) (hy : |y| = R) : ‖∫ x : ℝ in -R..R, g (x + y * I)‖ ≤ B * |R - -R| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ hg_le _ ?_
    rw [uIoc_of_le hleR] at hx
    rw [← halfIntSquare_def, mem_frontier_halfIntSquare_iff]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, hy, max_eq_right (abs_le.mpr ⟨hx.1.le, hx.2⟩)]
    rfl
  have hver (x : ℝ) (hx : |x| = R) : ‖∫ y : ℝ in -R..R, g (x + y * I)‖ ≤ B * |R - -R| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ hg_le _ ?_
    rw [uIoc_of_le hleR] at hy
    rw [← halfIntSquare_def, mem_frontier_halfIntSquare_iff]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, hx, max_eq_left (abs_le.mpr ⟨hy.1.le, hy.2⟩)]
    rfl
  have hb1 := hhor (-R) (by rw [abs_neg, abs_of_nonneg hR])
  have hb2 := hhor R (abs_of_nonneg hR)
  have hb3 := hver R (abs_of_nonneg hR)
  have hb4 := hver (-R) (by rw [abs_neg, abs_of_nonneg hR])
  calc
    ‖(∫ x : ℝ in -R..R, g (x + (-R : ℝ) * I)) - (∫ x : ℝ in -R..R, g (x + (R : ℝ) * I)) +
        I • (∫ y : ℝ in -R..R, g ((R : ℝ) + y * I)) -
        I • (∫ y : ℝ in -R..R, g ((-R : ℝ) + y * I))‖
      ≤ ‖∫ x : ℝ in -R..R, g (x + (-R : ℝ) * I)‖ + ‖∫ x : ℝ in -R..R, g (x + (R : ℝ) * I)‖ +
          ‖I • ∫ y : ℝ in -R..R, g ((R : ℝ) + y * I)‖ +
          ‖I • ∫ y : ℝ in -R..R, g ((-R : ℝ) + y * I)‖ := by
        grw [norm_sub_le, norm_add_le, norm_sub_le]
    _ ≤ B * |R - -R| + B * |R - -R| + B * |R - -R| + B * |R - -R| := by
        simp only [norm_smul, norm_I, one_mul]; linarith
    _ = 8 * R * B := by rw [hlen]; ring

private lemma summable_inv_sub_half_sq :
    Summable fun n : ℤ ↦ ((n : ℝ) - 1 / 2) ^ (-2 : ℤ) := by
  have h1 : Summable fun n : ℤ ↦ 4 * (1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left 4
  have h2 : Summable fun n : ℤ ↦
      if n = 0 then (4 : ℝ) else ((n : ℝ) - 1 / 2) ^ (-2 : ℤ) := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
      (h1.add (summable_of_ne_finset_zero (s := {0}) (f := fun n : ℤ ↦ if n = 0 then (4 : ℝ) else 0)
        fun n hn ↦ ite_eq_right (Finset.notMem_singleton.mp hn)))
    · split_ifs <;> positivity
    · by_cases hn : n = 0
      · subst hn; simp
      · simp only [hn, ↓reduceIte, add_zero, zpow_neg, zpow_two]
        have hge : |(n : ℝ)| / 2 ≤ |(n : ℝ) - 1 / 2| := by
          have h1n : (1 : ℝ) ≤ |(n : ℝ)| := by
            have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
            exact_mod_cast this
          have htri : |(n : ℝ)| - 1 / 2 ≤ |(n : ℝ) - 1 / 2| := by
            have := abs_sub_abs_le_abs_sub (n : ℝ) (1 / 2 : ℝ)
            simpa [abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)] using this
          linarith
        have hpos : 0 < |(n : ℝ)| / 2 := by
          have : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
          linarith
        have hsq : ((n : ℝ) ^ 2) / 4 ≤ ((n : ℝ) - 1 / 2) ^ 2 := by
          calc (n : ℝ) ^ 2 / 4 = (|(n : ℝ)| / 2) ^ 2 := by rw [div_pow, sq_abs]; norm_num
            _ ≤ |(n : ℝ) - 1 / 2| ^ 2 := sq_le_sq' (by linarith) hge
            _ = ((n : ℝ) - 1 / 2) ^ 2 := sq_abs _
        have hpos2 : 0 < (n : ℝ) ^ 2 / 4 := by
          have : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)
          linarith
        calc (((n : ℝ) - 1 / 2) * ((n : ℝ) - 1 / 2))⁻¹
            = (((n : ℝ) - 1 / 2) ^ 2)⁻¹ := by rw [sq]
          _ ≤ ((n : ℝ) ^ 2 / 4)⁻¹ := inv_anti₀ hpos2 hsq
          _ = 4 * (1 / (n : ℝ) ^ 2) := by field_simp
  exact h2.congr fun n ↦ by
    by_cases hn : n = 0
    · subst hn; norm_num
    · simp [hn]

/-- **Riesz–Boas interpolation formula** for entire functions of exponential type at most `1`:
if `f : ℂ → ℂ` is entire, satisfies `∃ M, ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp |z.im|`, and is bounded
on `ℝ` (`∃ B, ∀ t : ℝ, ‖f t‖ ≤ B`), then at every `x : ℝ`,
`deriv f x = -(π ^ 2)⁻¹ * ∑' n : ℤ, (-1) ^ n * f (x + π * (n - 1 / 2)) / (n - 1 / 2) ^ 2`. -/
theorem rieszBoas_deriv_eq_tsum {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (htype : ∃ M : ℝ, ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp |z.im|)
    (hbdd : ∃ B : ℝ, ∀ t : ℝ, ‖f (t : ℂ)‖ ≤ B) (x : ℝ) :
    deriv f (x : ℂ) =
      -((Real.pi : ℂ) ^ 2)⁻¹ *
        ∑' n : ℤ, (-1 : ℂ) ^ n * f ((x : ℂ) + (Real.pi : ℂ) * ((n : ℂ) - 1 / 2)) /
          ((n : ℂ) - 1 / 2) ^ 2 := by
  obtain ⟨M, hM⟩ := htype
  obtain ⟨B, hB⟩ := hbdd
  have hM_nn : 0 ≤ max M 0 := le_max_right M 0
  set M' : ℝ := max M 0
  have hM' : ∀ z : ℂ, ‖f z‖ ≤ M' * Real.exp |z.im| := fun z ↦
    (hM z).trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (Real.exp_pos _).le)
  have hB_nn : 0 ≤ B := (norm_nonneg (f 0)).trans (by simpa using hB 0)
  let g : ℂ → ℂ := fun w ↦ f ((x : ℂ) + (Real.pi : ℂ) * (w - 1 / 2))
  let F : ℂ → ℂ := fun w ↦
    ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w)) * (g w / (w - 1 / 2) ^ 2)
  have hg_diff : Differentiable ℂ g :=
    hf.comp ((differentiable_const _).add
      ((differentiable_const _).mul (differentiable_id.sub_const _)))
  have hg_an (w : ℂ) : AnalyticAt ℂ g w := hg_diff.analyticAt w
  have hhalf_ne_int : ∀ n : ℤ, (1 / 2 : ℂ) ≠ (n : ℂ) := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp only [one_div, inv_re, re_ofNat, normSq_ofNat, intCast_re] at hre
    have hcast : ((2 * n : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
    have hi : 2 * n = 1 := by exact_mod_cast hcast
    omega
  -- Residue of F at w = 1 / 2 equals π^2 * deriv f x
  have hres_half : residue F (1 / 2 : ℂ) = (Real.pi : ℂ) ^ 2 * deriv f (x : ℂ) := by
    let H : ℂ → ℂ := fun w ↦ ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w)) * g w
    have hsin_half : Complex.sin ((Real.pi : ℂ) * (1 / 2 : ℂ)) = 1 := by
      rw [show (Real.pi : ℂ) * (1 / 2 : ℂ) = (Real.pi : ℂ) / 2 by ring, Complex.sin_pi_div_two]
    have hcos_half : Complex.cos ((Real.pi : ℂ) * (1 / 2 : ℂ)) = 0 := by
      rw [show (Real.pi : ℂ) * (1 / 2 : ℂ) = (Real.pi : ℂ) / 2 by ring, Complex.cos_pi_div_two]
    have hsin_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w)) (1 / 2 : ℂ) :=
      Complex.analyticAt_sin.comp_of_eq (AnalyticAt.fun_mul analyticAt_const analyticAt_id) rfl
    have hH_an : AnalyticAt ℂ H (1 / 2 : ℂ) :=
      (analyticAt_const.div hsin_an (by rw [hsin_half]; exact one_ne_zero)).mul (hg_an _)
    have hEqNE : (fun w ↦ (w - (1 / 2 : ℂ)) ^ 2 • F w) =ᶠ[𝓝[≠] (1 / 2 : ℂ)] H := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw0 : (w - (1 / 2 : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hw)
      simp only [F, H, smul_eq_mul]
      rw [mul_left_comm, mul_div_cancel₀ _ hw0]
    rw [residue_eq_of_analyticAt_eventuallyEq_pow_sub_smul (m := 2) (by decide) hH_an hEqNE]
    simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
      iteratedDeriv_one]
    have hdsin : HasDerivAt (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w)) 0 (1 / 2 : ℂ) := by
      refine (((hasDerivAt_id (1 / 2 : ℂ)).const_mul (Real.pi : ℂ)).csin).congr_deriv ?_
      dsimp only [id_eq]; rw [hcos_half]; ring
    have hdquot : HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w))
        0 (1 / 2 : ℂ) := by
      refine ((hasDerivAt_const (1 / 2 : ℂ) (Real.pi : ℂ)).fun_div hdsin
        (by rw [hsin_half]; exact one_ne_zero)).congr_deriv ?_
      rw [hsin_half]; ring
    have hlin : HasDerivAt (fun w : ℂ ↦ (x : ℂ) + (Real.pi : ℂ) * (w - 1 / 2))
        (Real.pi : ℂ) (1 / 2 : ℂ) := by
      simpa using (((hasDerivAt_id (1 / 2 : ℂ)).sub_const (1 / 2 : ℂ)).const_mul
        (Real.pi : ℂ)).const_add (x : ℂ)
    have hdg : HasDerivAt g (deriv f (x : ℂ) * (Real.pi : ℂ)) (1 / 2 : ℂ) :=
      (hf (x : ℂ)).hasDerivAt.comp_of_eq (1 / 2 : ℂ) hlin (by ring)
    have hdH := hdquot.fun_mul hdg
    rw [hdH.deriv, hsin_half]
    ring
  -- Contour integral over halfIntSquareBoundary N for N ≥ 1
  have hcontour (N : ℕ) (hN : 1 ≤ N) :
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        (∫ t in (0 : ℝ)..4, deriv (halfIntSquareBoundary N) t • F (halfIntSquareBoundary N t)) =
      (Real.pi : ℂ) ^ 2 * deriv f (x : ℂ) +
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (-1 : ℂ) ^ n * g (n : ℂ) / ((n : ℂ) - 1 / 2) ^ 2 := by
    classical
    set U : Set ℂ := Ioo (-((N : ℝ) + 3 / 4)) ((N : ℝ) + 3 / 4) ×ℂ
      Ioo (-((N : ℝ) + 3 / 4)) ((N : ℝ) + 3 / 4)
    have hQ_sub : halfIntSquare N ⊆ U := fun z hz ↦ by
      rcases mem_halfIntSquare_iff.mp hz with ⟨hr, hi⟩
      rcases abs_le.mp hr with ⟨r1, r2⟩
      rcases abs_le.mp hi with ⟨i1, i2⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    set ZN : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    set T : Finset ℂ := insert (1 / 2 : ℂ) (ZN.image Int.cast) with hT_def
    have hhalf_notin : (1 / 2 : ℂ) ∉ ZN.image Int.cast := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨n, -, hn⟩
      exact hhalf_ne_int n hn.symm
    have hU_int : ∀ z ∈ U, ∀ n : ℤ, z = (n : ℂ) → n ∈ ZN := by
      rintro z ⟨⟨r1, r2⟩, -⟩ n rfl
      simp only [intCast_re] at r1 r2
      have j1 : -(N : ℤ) - 1 < n := by
        exact_mod_cast (show (-(N : ℤ) : ℝ) - 1 < n by push_cast; linarith)
      have j2 : n < (N : ℤ) + 1 := by
        exact_mod_cast (show (n : ℝ) < (N : ℤ) + 1 by push_cast; linarith)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hF_diff : DifferentiableOn ℂ F (U \ (↑T : Set ℂ)) := by
      refine DifferentiableOn.mul ?_ ?_
      · refine DifferentiableOn.div (differentiableOn_const _)
          (Complex.differentiable_sin.comp
            ((differentiable_const _).mul differentiable_id)).differentiableOn ?_
        rintro z ⟨hzU, hzT⟩ hsin0
        obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.mp hsin0
        have hzn : z = (n : ℂ) := by
          have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
          exact mul_left_cancel₀ hpi (hn.trans (mul_comm _ _))
        apply hzT
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (hzn ▸ Finset.mem_image_of_mem Int.cast (hU_int _ hzU n hzn)))
      · refine DifferentiableOn.div hg_diff.differentiableOn
          ((differentiable_id.sub_const _).pow 2).differentiableOn ?_
        rintro z ⟨-, hzT⟩
        refine pow_ne_zero 2 (sub_ne_zero.mpr fun hz ↦ hzT ?_)
        exact Finset.mem_coe.mpr (hz ▸ Finset.mem_insert_self _ _)
    have hhalf_in : (1 / 2 : ℂ) ∈ Ioo (halfIntSquareLower N).re (halfIntSquareUpper N).re ×ℂ
        Ioo (halfIntSquareLower N).im (halfIntSquareUpper N).im := by
      have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
      simp only [mem_reProdIm, mem_Ioo, halfIntSquareLower_re, halfIntSquareUpper_re,
        halfIntSquareLower_im, halfIntSquareUpper_im, one_div, inv_re, re_ofNat, normSq_ofNat,
        inv_im, im_ofNat, neg_zero, zero_div]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hoff : ∀ t ∈ uIcc (0 : ℝ) 4, halfIntSquareBoundary N t ∉ (↑T : Set ℂ) := by
      intro t _ htT
      have hfr : halfIntSquareBoundary N t ∈ frontier (halfIntSquare N) := by
        rw [halfIntSquareBoundary_def, halfIntSquare_def]
        exact Complex.rectBoundary_mem_frontier t
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp htT) with hs | hn
      · have hint : halfIntSquareBoundary N t ∈ interior (halfIntSquare N) := by
          rw [halfIntSquare_def,
            Complex.interior_rectangle (by simp; linarith) (by simp; linarith)]
          exact hs ▸ hhalf_in
        exact disjoint_left.mp disjoint_interior_frontier hint hfr
      · rcases Finset.mem_image.mp hn with ⟨n, -, hn_eq⟩
        exact notMem_intCast_of_mem_frontier_halfIntSquare hfr n hn_eq.symm
    have hcrt := classicalResidueTheorem_nullHomologous (γ := halfIntSquareBoundary N)
      (isOpen_Ioo.reProdIm isOpen_Ioo) hF_diff
      (by
        rw [halfIntSquareBoundary_def]
        exact (Complex.isPiecewiseC1On_rectBoundary _ _).absolutelyContinuousOnInterval)
      (fun t _ ↦ hQ_sub (by
        rw [halfIntSquareBoundary_def, halfIntSquare_def]
        exact Complex.rectBoundary_mem_rectangle t))
      (by simp) hoff
      (by
        rw [halfIntSquareBoundary_def]
        exact isNullHomologous_rectBoundary (halfIntSquare_def N ▸ hQ_sub))
    rw [hcrt, smul_eq_mul, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero, hT_def,
      Finset.sum_insert hhalf_notin]
    congr 1
    · rw [halfIntSquareBoundary_def, windingNumber_rectBoundary_eq_one hhalf_in, one_smul,
        hres_half]
    · rw [Finset.sum_image (fun a _ b _ hab ↦ Int.cast_injective hab)]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hin := Complex.mem_Ioo_reProdIm_of_mem_rectangle
        (z := halfIntSquareLower N) (w := halfIntSquareUpper N)
        (by simp; linarith) (by simp; linarith)
        (halfIntSquare_def N ▸ intCast_mem_halfIntSquare_iff.mpr hn)
        (fun hfr ↦ notMem_intCast_of_mem_frontier_halfIntSquare (halfIntSquare_def N ▸ hfr) n rfl)
      have hq_an : AnalyticAt ℂ (fun w : ℂ ↦ g w / (w - 1 / 2) ^ 2) (n : ℂ) :=
        (hg_an (n : ℂ)).div ((analyticAt_id.sub analyticAt_const).pow 2)
          (pow_ne_zero 2 (sub_ne_zero.mpr (hhalf_ne_int n).symm))
      rw [halfIntSquareBoundary_def, windingNumber_rectBoundary_eq_one hin, one_smul,
        residue_pi_div_sin_pi_mul_mul_intCast n hq_an]
      ring
  -- Contour integral vanishes as N → ∞
  have hint_zero : Tendsto (fun N : ℕ ↦
      (2 * (Real.pi : ℂ) * I)⁻¹ *
        (∫ t in (0 : ℝ)..4, deriv (halfIntSquareBoundary N) t • F (halfIntSquareBoundary N t)))
      atTop (𝓝 0) := by
    have hraw : Tendsto (fun N : ℕ ↦
        ∫ t in (0 : ℝ)..4, deriv (halfIntSquareBoundary N) t • F (halfIntSquareBoundary N t))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm'
        (a := fun N : ℕ ↦ 8 * ((N : ℝ) + 1 / 2) * (4 * Real.pi * M' / (N : ℝ) ^ 2)) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hcont : ContinuousOn F (frontier (halfIntSquare N)) := by
          refine ContinuousOn.mul ?_ ?_
          · refine ContinuousOn.div continuousOn_const
              (Complex.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn ?_
            intro z hz
            exact sin_pi_mul_ne_zero_of_mem_frontier_halfIntSquare hz
          · refine ContinuousOn.div hg_diff.continuous.continuousOn
              ((continuous_id.sub continuous_const).pow 2).continuousOn ?_
            intro z hz
            refine pow_ne_zero 2 (sub_ne_zero.mpr fun hzeq ↦ ?_)
            have hzn := le_norm_of_mem_frontier_halfIntSquare hz
            rw [hzeq] at hzn
            have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
            rw [hnorm_half] at hzn
            linarith
        refine norm_integral_halfIntSquareBoundary_le_aux hcont fun z hz ↦ ?_
        have hsin_ge := quarter_exp_le_norm_sin_pi_mul_of_mem_frontier_halfIntSquare hz
        have hsin_pos : 0 < ‖Complex.sin ((Real.pi : ℂ) * z)‖ :=
          lt_of_lt_of_le (by positivity) hsin_ge
        have him_g : |((x : ℂ) + (Real.pi : ℂ) * (z - 1 / 2)).im| = Real.pi * |z.im| := by
          have him_eq : ((x : ℂ) + (Real.pi : ℂ) * (z - 1 / 2)).im = Real.pi * z.im := by
            simp [mul_im]
          rw [him_eq, abs_mul, abs_of_pos Real.pi_pos]
        have hg_le : ‖g z‖ ≤ M' * Real.exp (Real.pi * |z.im|) := by
          simpa [g, him_g] using hM' ((x : ℂ) + (Real.pi : ℂ) * (z - 1 / 2))
        have hdist : (N : ℝ) ≤ ‖z - (1 / 2 : ℂ)‖ := by
          have hzn := le_norm_of_mem_frontier_halfIntSquare hz
          have htri := norm_sub_norm_le z (1 / 2 : ℂ)
          have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
          rw [hnorm_half] at htri
          linarith
        have hdist_sq : (N : ℝ) ^ 2 ≤ ‖z - (1 / 2 : ℂ)‖ ^ 2 :=
          sq_le_sq' (by linarith) hdist
        have hdist_pos : 0 < ‖z - (1 / 2 : ℂ)‖ ^ 2 :=
          lt_of_lt_of_le (by positivity) hdist_sq
        have h1 : ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)‖ ≤
            4 * Real.pi / Real.exp (Real.pi * |z.im|) := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
          rw [div_le_div_iff₀ hsin_pos (Real.exp_pos _)]
          linarith [mul_le_mul_of_nonneg_left hsin_ge Real.pi_pos.le]
        have h2 : ‖g z / (z - 1 / 2) ^ 2‖ ≤ M' * Real.exp (Real.pi * |z.im|) / (N : ℝ) ^ 2 := by
          rw [norm_div, norm_pow]
          calc ‖g z‖ / ‖z - 1 / 2‖ ^ 2
              ≤ (M' * Real.exp (Real.pi * |z.im|)) / ‖z - 1 / 2‖ ^ 2 :=
                div_le_div_of_nonneg_right hg_le hdist_pos.le
            _ ≤ (M' * Real.exp (Real.pi * |z.im|)) / (N : ℝ) ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hdist_sq
        rw [show F z = ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) * (g z / (z - 1 / 2) ^ 2)
          from rfl, norm_mul]
        calc ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)‖ * ‖g z / (z - 1 / 2) ^ 2‖
            ≤ (4 * Real.pi / Real.exp (Real.pi * |z.im|)) *
                (M' * Real.exp (Real.pi * |z.im|) / (N : ℝ) ^ 2) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = 4 * Real.pi * M' / (N : ℝ) ^ 2 := by
              have hexp_ne : Real.exp (Real.pi * |z.im|) ≠ 0 := (Real.exp_pos _).ne'
              field_simp [hexp_ne]
      · have hrewrite :
            (fun N : ℕ ↦ 8 * ((N : ℝ) + 1 / 2) * (4 * Real.pi * M' / (N : ℝ) ^ 2)) =ᶠ[atTop]
            fun N : ℕ ↦ (32 * Real.pi * M') * (1 / (N : ℝ)) +
              (16 * Real.pi * M') * (1 / ((N : ℝ) ^ 2)) := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hN0]
          ring
        rw [tendsto_congr' hrewrite]
        have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_atTop_nhds_zero_nat
        have h2 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) ^ 2)) atTop (𝓝 0) := by
          simpa [one_div, inv_pow] using h1.pow 2
        simpa using (h1.const_mul (32 * Real.pi * M')).add (h2.const_mul (16 * Real.pi * M'))
    simpa using hraw.const_mul (2 * (Real.pi : ℂ) * I)⁻¹
  -- Summability of the bilateral Riesz–Boas series
  have hsum : Summable fun n : ℤ ↦
      (-1 : ℂ) ^ n * g (n : ℂ) / ((n : ℂ) - 1 / 2) ^ 2 := by
    refine Summable.of_norm ?_
    have hdom : Summable fun n : ℤ ↦ B * ((n : ℝ) - 1 / 2) ^ (-2 : ℤ) :=
      summable_inv_sub_half_sq.mul_left B
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
    have hg_real : ‖g (n : ℂ)‖ ≤ B := by
      have harg : (x : ℂ) + (Real.pi : ℂ) * ((n : ℂ) - 1 / 2) =
          ((x + Real.pi * ((n : ℝ) - 1 / 2) : ℝ) : ℂ) := by push_cast; ring
      rw [show g (n : ℂ) = f ((x : ℂ) + (Real.pi : ℂ) * ((n : ℂ) - 1 / 2)) from rfl, harg]
      exact hB _
    have hden : ‖((n : ℂ) - 1 / 2) ^ 2‖ = ((n : ℝ) - 1 / 2) ^ 2 := by
      rw [show ((n : ℂ) - 1 / 2) = (((n : ℝ) - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, hden,
      zpow_neg, zpow_two, ← sq, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hg_real (inv_nonneg.mpr (sq_nonneg _))
  -- Combine symmetric partial sums with contour limit
  have hsymm : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (-1 : ℂ) ^ n * g (n : ℂ) / ((n : ℂ) - 1 / 2) ^ 2)
      atTop (𝓝 (∑' n : ℤ, (-1 : ℂ) ^ n * g (n : ℂ) / ((n : ℂ) - 1 / 2) ^ 2)) :=
    SummationFilter.hasSum_symmetricIcc_iff.mp
      (hsum.hasSum.mono_left (SummationFilter.symmetricIcc ℤ).le_atTop)
  have hsum_lim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (-1 : ℂ) ^ n * g (n : ℂ) / ((n : ℂ) - 1 / 2) ^ 2)
      atTop (𝓝 (-((Real.pi : ℂ) ^ 2 * deriv f (x : ℂ)))) := by
    have hev : (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (-1 : ℂ) ^ n * g (n : ℂ) / ((n : ℂ) - 1 / 2) ^ 2) =ᶠ[atTop]
        fun N : ℕ ↦ (2 * (Real.pi : ℂ) * I)⁻¹ *
          (∫ t in (0 : ℝ)..4, deriv (halfIntSquareBoundary N) t • F (halfIntSquareBoundary N t)) -
          (Real.pi : ℂ) ^ 2 * deriv f (x : ℂ) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      linear_combination -(hcontour N hN)
    rw [tendsto_congr' hev]
    simpa using hint_zero.sub_const ((Real.pi : ℂ) ^ 2 * deriv f (x : ℂ))
  have heq := tendsto_nhds_unique hsymm hsum_lim
  have hpi2 : (Real.pi : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr Real.pi_ne_zero)
  calc deriv f (x : ℂ)
      = -((Real.pi : ℂ) ^ 2)⁻¹ * (-((Real.pi : ℂ) ^ 2 * deriv f (x : ℂ))) := by
          field_simp [hpi2]
    _ = -((Real.pi : ℂ) ^ 2)⁻¹ * ∑' n : ℤ, (-1 : ℂ) ^ n * g (n : ℂ) / ((n : ℂ) - 1 / 2) ^ 2 := by
          rw [heq]

private lemma norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have hre1 : (-z * I).re = z.im := by simp
  have hre2 : (z * I).re = -z.im := by simp
  have hn1 : ‖exp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, hre1]
    exact Real.exp_le_exp.mpr (le_abs_self z.im)
  have hn2 : ‖exp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp, hre2]
    exact Real.exp_le_exp.mpr (neg_le_abs z.im)
  calc ‖(exp (-z * I) - exp (z * I)) * I / 2‖
      = ‖exp (-z * I) - exp (z * I)‖ / 2 := by
          rw [norm_div, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
    _ ≤ (‖exp (-z * I)‖ + ‖exp (z * I)‖) / 2 := by gcongr; exact norm_sub_le _ _
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 := by linarith
    _ = Real.exp |z.im| := by ring

private lemma tsum_inv_sub_half_sq :
    ∑' n : ℤ, ((n : ℝ) - 1 / 2) ^ (-2 : ℤ) = Real.pi ^ 2 := by
  have hrb := rieszBoas_deriv_eq_tsum Complex.differentiable_sin
    ⟨1, fun z ↦ by simpa using norm_sin_le_exp_abs_im z⟩
    ⟨1, fun t ↦ by
      rw [← ofReal_sin, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one t⟩
    0
  rw [Complex.deriv_sin, Complex.ofReal_zero, Complex.cos_zero] at hrb
  have hterm (n : ℤ) :
      (-1 : ℂ) ^ n * Complex.sin (0 + (Real.pi : ℂ) * ((n : ℂ) - 1 / 2)) / ((n : ℂ) - 1 / 2) ^ 2 =
        -((((n : ℝ) - 1 / 2) ^ (-2 : ℤ) : ℝ) : ℂ) := by
    have hsin : Complex.sin (0 + (Real.pi : ℂ) * ((n : ℂ) - 1 / 2)) = -((-1 : ℂ) ^ n) := by
      rw [zero_add, show (Real.pi : ℂ) * ((n : ℂ) - 1 / 2) =
        (((n : ℝ) * Real.pi - Real.pi / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_sin,
        Real.sin_sub_pi_div_two, Real.cos_int_mul_pi]
      push_cast
      rfl
    have hsign : (-1 : ℂ) ^ n * (-((-1 : ℂ) ^ n)) = -1 := by
      rw [mul_neg, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
        show n + n = 2 * n by ring, zpow_mul]
      norm_num
    rw [hsin, hsign]
    have hcast : ((n : ℂ) - 1 / 2) ^ 2 = ((((n : ℝ) - 1 / 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, zpow_neg, zpow_two, ← sq, ofReal_inv, neg_div, one_div]
  simp_rw [hterm, tsum_neg, ← Complex.ofReal_tsum] at hrb
  have hpi2 : (Real.pi : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hc : ((∑' n : ℤ, ((n : ℝ) - 1 / 2) ^ (-2 : ℤ) : ℝ) : ℂ) = ((Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_pow]
    rw [neg_mul, mul_neg, neg_neg] at hrb
    exact ((inv_mul_eq_iff_eq_mul₀ hpi2).mp hrb.symm).trans (mul_one _)
  exact Complex.ofReal_injective hc

/-! ### Bernstein's inequality for entire functions of exponential type at most `1` -/

/-- **Bernstein's inequality for entire functions of exponential type at most `1`**: if
`f : ℂ → ℂ` is entire (`Differentiable ℂ f`), satisfies `∃ M, ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp |z.im|`,
and is uniformly bounded by `B` on `ℝ` (`∀ t : ℝ, ‖f t‖ ≤ B`), then `‖deriv f x‖ ≤ B` for every
`x : ℝ`. -/
theorem norm_deriv_le_of_exponentialType_one {f : ℂ → ℂ} {B : ℝ}
    (hf : Differentiable ℂ f)
    (htype : ∃ M : ℝ, ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp |z.im|)
    (hbdd : ∀ t : ℝ, ‖f (t : ℂ)‖ ≤ B) (x : ℝ) :
    ‖deriv f (x : ℂ)‖ ≤ B := by
  have hB_nn : 0 ≤ B := (norm_nonneg (f 0)).trans (by simpa using hbdd 0)
  rw [rieszBoas_deriv_eq_tsum hf htype ⟨B, hbdd⟩ x, norm_mul, norm_neg, norm_inv, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hterm_le (n : ℤ) :
      ‖(-1 : ℂ) ^ n * f ((x : ℂ) + (Real.pi : ℂ) * ((n : ℂ) - 1 / 2)) / ((n : ℂ) - 1 / 2) ^ 2‖ ≤
        B * ((n : ℝ) - 1 / 2) ^ (-2 : ℤ) := by
    have harg : (x : ℂ) + (Real.pi : ℂ) * ((n : ℂ) - 1 / 2) =
        ((x + Real.pi * ((n : ℝ) - 1 / 2) : ℝ) : ℂ) := by push_cast; ring
    have hden : ‖((n : ℂ) - 1 / 2) ^ 2‖ = ((n : ℝ) - 1 / 2) ^ 2 := by
      rw [show ((n : ℂ) - 1 / 2) = (((n : ℝ) - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, hden, harg,
      zpow_neg, zpow_two, ← sq, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hbdd _) (inv_nonneg.mpr (sq_nonneg _))
  have hdom : Summable fun n : ℤ ↦ B * ((n : ℝ) - 1 / 2) ^ (-2 : ℤ) :=
    summable_inv_sub_half_sq.mul_left B
  have hsn : Summable fun n : ℤ ↦
      ‖(-1 : ℂ) ^ n * f ((x : ℂ) + (Real.pi : ℂ) * ((n : ℂ) - 1 / 2)) / ((n : ℂ) - 1 / 2) ^ 2‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdom
  calc (Real.pi ^ 2)⁻¹ *
        ‖∑' n : ℤ, (-1 : ℂ) ^ n * f ((x : ℂ) + (Real.pi : ℂ) * ((n : ℂ) - 1 / 2)) /
          ((n : ℂ) - 1 / 2) ^ 2‖
      ≤ (Real.pi ^ 2)⁻¹ *
          ∑' n : ℤ, ‖(-1 : ℂ) ^ n * f ((x : ℂ) + (Real.pi : ℂ) * ((n : ℂ) - 1 / 2)) /
            ((n : ℂ) - 1 / 2) ^ 2‖ := by
        gcongr
        exact norm_tsum_le_tsum_norm hsn
    _ ≤ (Real.pi ^ 2)⁻¹ * ∑' n : ℤ, B * ((n : ℝ) - 1 / 2) ^ (-2 : ℤ) :=
        mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum hterm_le hsn hdom) (by positivity)
    _ = (Real.pi ^ 2)⁻¹ * (B * Real.pi ^ 2) := by
        rw [tsum_mul_left, tsum_inv_sub_half_sq]
    _ = B := by
        have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
        field_simp [hpi2]

/-! ### Exponential type and Bernstein inequality for integer-order Bessel functions -/

/-- Exponential-type bound `‖Complex.besselJ n z‖ ≤ Real.exp |z.im|` for every integer order
`n : ℤ` and `z : ℂ`, deduced from Bessel's integral representation. -/
theorem norm_besselJ_int_le_exp_abs_im (n : ℤ) (z : ℂ) :
    ‖Complex.besselJ (n : ℂ) z‖ ≤ Real.exp |z.im| := by
  rw [Complex.besselJ_int_eq_integral n z, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hint : ‖∫ θ in (-Real.pi)..Real.pi, exp (I * (z * Real.sin θ - n * θ))‖ ≤
      Real.exp |z.im| * |Real.pi - -Real.pi| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ ?_
    rw [Complex.norm_exp]
    have hre : (I * (z * (Real.sin θ : ℂ) - (n : ℂ) * θ)).re = -(z.im * Real.sin θ) := by
      simp only [mul_re, mul_im, sub_re, sub_im, I_re, I_im, ofReal_re, ofReal_im, intCast_re,
        intCast_im]
      ring
    rw [hre]
    refine Real.exp_le_exp.mpr ?_
    calc -(z.im * Real.sin θ) ≤ |z.im * Real.sin θ| := neg_le_abs _
      _ = |z.im| * |Real.sin θ| := abs_mul _ _
      _ ≤ |z.im| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg _)
      _ = |z.im| := mul_one _
  have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
    rw [sub_neg_eq_add, abs_of_pos (by linarith [Real.pi_pos]), two_mul]
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (-Real.pi)..Real.pi, exp (I * (z * Real.sin θ - n * θ))‖
      ≤ (2 * Real.pi)⁻¹ * (Real.exp |z.im| * |Real.pi - -Real.pi|) := by gcongr
    _ = Real.exp |z.im| := by rw [hlen]; field_simp [Real.pi_ne_zero]

/-- Exponential-type bound `‖Complex.besselJ n z‖ ≤ Real.exp |z.im|` for every natural order
`n : ℕ` and `z : ℂ`. -/
theorem norm_besselJ_natCast_le_exp_abs_im (n : ℕ) (z : ℂ) :
    ‖Complex.besselJ (n : ℂ) z‖ ≤ Real.exp |z.im| := by
  simpa using norm_besselJ_int_le_exp_abs_im (n : ℤ) z

/-- Sharpness witness for `Complex.norm_deriv_le_of_exponentialType_one`: `Complex.sin` is entire,
satisfies `‖Complex.sin z‖ ≤ Real.exp |z.im|` on `ℂ` and `‖Complex.sin t‖ ≤ 1` on `ℝ`, and
attains equality `‖deriv Complex.sin 0‖ = 1`. -/
theorem bernstein_sin_sharpness_witness :
    Differentiable ℂ Complex.sin ∧
      (∀ z : ℂ, ‖Complex.sin z‖ ≤ 1 * Real.exp |z.im|) ∧
      (∀ t : ℝ, ‖Complex.sin (t : ℂ)‖ ≤ 1) ∧
      ‖deriv Complex.sin (0 : ℝ)‖ = 1 :=
  ⟨Complex.differentiable_sin,
    fun z ↦ by simpa using norm_sin_le_exp_abs_im z,
    fun t ↦ by rw [← ofReal_sin, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one t,
    by simp [Complex.deriv_sin]⟩

end Complex

namespace Real

/-- **Bernstein's inequality for integer-order Bessel functions**: for every `n : ℤ` and `x : ℝ`,
`|deriv (Real.besselJ n) x| ≤ ⨆ y : ℝ, |Real.besselJ n y|`. -/
theorem abs_deriv_besselJ_int_le_iSup (n : ℤ) (x : ℝ) :
    |deriv (besselJ (n : ℝ)) x| ≤ ⨆ y : ℝ, |besselJ (n : ℝ) y| := by
  have hbdd : BddAbove (range fun y : ℝ ↦ |besselJ (n : ℝ) y|) :=
    ⟨1, forall_mem_range.mpr fun y ↦ abs_besselJ_int_le_one n y⟩
  have hdiff : Differentiable ℂ (Complex.besselJ (n : ℂ)) := fun z ↦
    (Complex.analyticAt_besselJ_int n z).differentiableAt
  have hB : ∀ t : ℝ, ‖Complex.besselJ (n : ℂ) (t : ℂ)‖ ≤ ⨆ y : ℝ, |besselJ (n : ℝ) y| := fun t ↦ by
    rw [← ofReal_besselJ_intCast n t, Complex.norm_real, Real.norm_eq_abs]
    exact le_ciSup hbdd t
  have hbern := Complex.norm_deriv_le_of_exponentialType_one hdiff
    ⟨1, fun z ↦ by simpa using Complex.norm_besselJ_int_le_exp_abs_im n z⟩ hB x
  have hderiv_eq : ((deriv (besselJ (n : ℝ)) x : ℝ) : ℂ) =
      deriv (Complex.besselJ (n : ℂ)) (x : ℂ) := by
    have hc : HasDerivAt (fun t : ℝ ↦ Complex.besselJ (n : ℂ) (t : ℂ))
        (deriv (Complex.besselJ (n : ℂ)) (x : ℂ)) x :=
      (hdiff (x : ℂ)).hasDerivAt.comp_ofReal
    have hr : HasDerivAt (fun t : ℝ ↦ ((besselJ (n : ℝ) t : ℝ) : ℂ))
        ((deriv (besselJ (n : ℝ)) x : ℝ) : ℂ) x :=
      (hasDerivAt_besselJ_int n x).differentiableAt.hasDerivAt.ofReal_comp
    have heq : (fun t : ℝ ↦ ((besselJ (n : ℝ) t : ℝ) : ℂ)) =
        fun t : ℝ ↦ Complex.besselJ (n : ℂ) (t : ℂ) :=
      funext (ofReal_besselJ_intCast n)
    exact (heq ▸ hr).unique hc
  simpa [← hderiv_eq] using hbern

/-- **Bernstein's inequality for natural-order Bessel functions**: for every `n : ℕ` and `x : ℝ`,
`|deriv (Real.besselJ n) x| ≤ ⨆ y : ℝ, |Real.besselJ n y|`. -/
theorem abs_deriv_besselJ_natCast_le_iSup (n : ℕ) (x : ℝ) :
    |deriv (besselJ (n : ℝ)) x| ≤ ⨆ y : ℝ, |besselJ (n : ℝ) y| := by
  simpa using abs_deriv_besselJ_int_le_iSup (n : ℤ) x

/-- Sharpness witness on `ℝ`: `Real.sin` satisfies `|deriv Real.sin 0| = 1 = ⨆ y, |Real.sin y|`. -/
theorem bernstein_sin_sharpness_witness :
    |deriv Real.sin 0| = ⨆ y : ℝ, |Real.sin y| ∧ (⨆ y : ℝ, |Real.sin y|) = 1 := by
  have hbdd : BddAbove (range fun y : ℝ ↦ |Real.sin y|) :=
    ⟨1, forall_mem_range.mpr Real.abs_sin_le_one⟩
  have hsup : (⨆ y : ℝ, |Real.sin y|) = 1 := by
    refine le_antisymm (ciSup_le Real.abs_sin_le_one) ?_
    have h1 : |Real.sin (Real.pi / 2)| ≤ ⨆ y : ℝ, |Real.sin y| := le_ciSup hbdd (Real.pi / 2)
    simpa [Real.sin_pi_div_two] using h1
  exact ⟨by simp [hsup], hsup⟩

end Real

end
