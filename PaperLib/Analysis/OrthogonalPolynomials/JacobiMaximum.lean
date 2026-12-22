module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Uniform Endpoint Maximum Theorem for Classical Jacobi Polynomials

Proves the classical Szegő uniform endpoint maximum theorem for Jacobi polynomials
`Polynomial.jacobiPoly ℝ α β n` on `[-1, 1]` whenever `-1 < α`, `-1 < β`, and
`-1 / 2 ≤ max α β`, using the elementary Sonin energy function
`jacobiSoninEnergy α β n x = y(x)^2 + ((1 - x^2) / (n * (n + α + β + 1))) * (y'(x))^2`
associated with the Jacobi differential equation, together with a sharpness witness in the
complementary regime `max α β < -1 / 2`.

## Main declarations

* `Polynomial.jacobiSoninEnergy`, `Polynomial.jacobiSoninEnergy_def`,
  `Polynomial.jacobiSoninEnergy_one`, `Polynomial.jacobiSoninEnergy_neg_one`,
  `Polynomial.sq_eval_jacobiPoly_le_jacobiSoninEnergy`,
  `Polynomial.hasDerivAt_jacobiSoninEnergy`: Sonin energy function for `jacobiPoly ℝ α β n` and
  its exact derivative identity from `jacobiPoly_ode`.
* `Polynomial.choose_add_le_choose_add`: monotonicity of `a ↦ Ring.choose (a + n) n` on
  `(-1, ∞)`.
* `Polynomial.abs_eval_jacobiPoly_le_eval_one`: endpoint maximum at `x = 1` when
  `-1 / 2 ≤ α`, `-1 < β`, and `β ≤ α`.
* `Polynomial.abs_eval_jacobiPoly_le_abs_eval_neg_one`: endpoint maximum at `x = -1` when
  `-1 < α`, `-1 / 2 ≤ β`, and `α ≤ β`.
* `Polynomial.abs_eval_jacobiPoly_le_max_endpoints`: uniform bound by the larger endpoint value
  `max |(jacobiPoly ℝ α β n).eval 1| |(jacobiPoly ℝ α β n).eval (-1)|`.
* `Polynomial.abs_eval_jacobiPoly_le_choose_max`: uniform bound
  `|(jacobiPoly ℝ α β n).eval x| ≤ Ring.choose (max α β + n) n` on `[-1, 1]`.
* `Polynomial.isGreatest_abs_eval_jacobiPoly_Icc`: exact maximum attainment
  `IsGreatest ((fun x ↦ |(jacobiPoly ℝ α β n).eval x|) '' Set.Icc (-1 : ℝ) 1)`
  `(Ring.choose (max α β + n) n)`.
* `Polynomial.exists_abs_eval_jacobiPoly_gt_choose_max_of_lt_neg_half`: sharpness counterexample
  at `α = β = -3 / 4`, `n = 2`, `x = 0` showing that the condition `-1 / 2 ≤ max α β` cannot be
  dropped.

## References

* Henrik Garde, Markus Hirvensalo, Nuutti Hyvönen, *Infinite-dimensional Lipschitz stability in
  the Calderón problem and general Zernike bases*, arXiv:2502.16264 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Set
open scoped Nat

namespace Polynomial

section SoninEnergy

/-- The Sonin energy function attached to the Jacobi polynomial `jacobiPoly ℝ α β n`:
`E(x) = P_n^{(α,β)}(x)^2 + ((1 - x^2) / (n * (n + α + β + 1))) * (P_n^{(α,β)})'(x)^2`. -/
noncomputable def jacobiSoninEnergy (α β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ((jacobiPoly ℝ α β n).eval x) ^ 2 +
    ((1 - x ^ 2) / ((n : ℝ) * ((n : ℝ) + α + β + 1))) *
      ((jacobiPoly ℝ α β n).derivative.eval x) ^ 2

/-- Definitional expansion of `Polynomial.jacobiSoninEnergy`. -/
theorem jacobiSoninEnergy_def (α β : ℝ) (n : ℕ) (x : ℝ) :
    jacobiSoninEnergy α β n x =
      ((jacobiPoly ℝ α β n).eval x) ^ 2 +
        ((1 - x ^ 2) / ((n : ℝ) * ((n : ℝ) + α + β + 1))) *
          ((jacobiPoly ℝ α β n).derivative.eval x) ^ 2 :=
  (rfl)

/-- Value of `jacobiSoninEnergy` at the right endpoint `x = 1`. -/
@[simp, grind =]
theorem jacobiSoninEnergy_one (α β : ℝ) (n : ℕ) :
    jacobiSoninEnergy α β n 1 = ((jacobiPoly ℝ α β n).eval 1) ^ 2 := by
  simp [jacobiSoninEnergy_def]

/-- Value of `jacobiSoninEnergy` at the left endpoint `x = -1`. -/
@[simp, grind =]
theorem jacobiSoninEnergy_neg_one (α β : ℝ) (n : ℕ) :
    jacobiSoninEnergy α β n (-1) = ((jacobiPoly ℝ α β n).eval (-1)) ^ 2 := by
  simp [jacobiSoninEnergy_def]

/-- On `[-1, 1]`, the squared Jacobi polynomial is bounded above by its Sonin energy for
`-1 < α`, `-1 < β`, and `1 ≤ n`. -/
theorem sq_eval_jacobiPoly_le_jacobiSoninEnergy {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤ jacobiSoninEnergy α β n x := by
  rw [jacobiSoninEnergy_def]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hden : 0 < (n : ℝ) * ((n : ℝ) + α + β + 1) := mul_pos (by linarith) (by linarith)
  have hterm : 0 ≤ ((1 - x ^ 2) / ((n : ℝ) * ((n : ℝ) + α + β + 1))) *
      ((jacobiPoly ℝ α β n).derivative.eval x) ^ 2 :=
    mul_nonneg (div_nonneg h1x hden.le) (sq_nonneg _)
  linarith

/-- Exact derivative of the Jacobi Sonin energy function via `jacobiPoly_ode`:
`E'(x) = 2 * ((P_n^{(α,β)})'(x))^2 / (n * (n + α + β + 1)) * ((α + β + 1) * x + (α - β))`
whenever `n * (n + α + β + 1) ≠ 0`. -/
theorem hasDerivAt_jacobiSoninEnergy {α β : ℝ} {n : ℕ}
    (hlam : (n : ℝ) * ((n : ℝ) + α + β + 1) ≠ 0) (x : ℝ) :
    HasDerivAt (jacobiSoninEnergy α β n)
      (2 * ((jacobiPoly ℝ α β n).derivative.eval x) ^ 2 / ((n : ℝ) * ((n : ℝ) + α + β + 1)) *
        ((α + β + 1) * x + (α - β))) x := by
  set P := jacobiPoly ℝ α β n
  set lam : ℝ := (n : ℝ) * ((n : ℝ) + α + β + 1)
  have hP : HasDerivAt (fun t ↦ P.eval t) (P.derivative.eval x) x := P.hasDerivAt x
  have hP' : HasDerivAt (fun t ↦ P.derivative.eval t) (P.derivative.derivative.eval x) x :=
    P.derivative.hasDerivAt x
  have h1 : HasDerivAt (fun t ↦ (P.eval t) ^ 2) (2 * P.eval x * P.derivative.eval x) x :=
    (hP.pow 2).congr_deriv (by ring)
  have h2a : HasDerivAt (fun t ↦ (1 - t ^ 2) / lam) (-2 * x / lam) x := by
    have hx2 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x :=
      ((hasDerivAt_pow 2 x).const_sub (1 : ℝ)).congr_deriv (by ring)
    exact hx2.div_const lam
  have h2b : HasDerivAt (fun t ↦ (P.derivative.eval t) ^ 2)
      (2 * P.derivative.eval x * P.derivative.derivative.eval x) x :=
    (hP'.pow 2).congr_deriv (by ring)
  have hsum : HasDerivAt (jacobiSoninEnergy α β n)
      (2 * P.eval x * P.derivative.eval x +
        ((-2 * x / lam) * (P.derivative.eval x) ^ 2 +
          ((1 - x ^ 2) / lam) * (2 * P.derivative.eval x * P.derivative.derivative.eval x))) x :=
    h1.add (h2a.mul h2b)
  refine hsum.congr_deriv ?_
  have hode : (1 - x ^ 2) * P.derivative.derivative.eval x +
      ((β - α) - (α + β + 2) * x) * P.derivative.eval x + lam * P.eval x = 0 := by
    simpa [P, lam, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one,
      eval_ofNat] using congrArg (eval x) (jacobiPoly_ode ℝ α β n)
  have hdiff : (2 * P.eval x * P.derivative.eval x +
      ((-2 * x / lam) * (P.derivative.eval x) ^ 2 +
        ((1 - x ^ 2) / lam) * (2 * P.derivative.eval x * P.derivative.derivative.eval x))) -
      (2 * (P.derivative.eval x) ^ 2 / lam * ((α + β + 1) * x + (α - β))) = 0 := by
    field_simp [hlam]
    linear_combination 2 * P.derivative.eval x * hode
  linarith

end SoninEnergy

section Monotonicity

private lemma factorial_mul_choose_eq_ascPochhammer (r : ℝ) (n : ℕ) :
    (n ! : ℝ) * Ring.choose (r + n - 1) n = (ascPochhammer ℝ n).eval r := by
  have h1 : (n ! : ℝ) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma ascPochhammer_eval_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    (ascPochhammer ℝ n).eval a ≤ (ascPochhammer ℝ n).eval b := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have hpos : 0 ≤ (ascPochhammer ℝ k).eval a := by
      clear ih hab
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [ascPochhammer_succ_eval]
        exact mul_nonneg ihm (by linarith [Nat.cast_nonneg (α := ℝ) m])
    exact mul_le_mul ih (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (hpos.trans ih)

/-- Monotonicity of the real binomial coefficient `a ↦ Ring.choose (a + n) n` on `(-1, ∞)`. -/
theorem choose_add_le_choose_add {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) (n : ℕ) :
    Ring.choose (a + n) n ≤ Ring.choose (b + n) n := by
  have hfac : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h1 := factorial_mul_choose_eq_ascPochhammer (a + 1) n
  have h2 := factorial_mul_choose_eq_ascPochhammer (b + 1) n
  rw [show a + 1 + (n : ℝ) - 1 = a + n by ring] at h1
  rw [show b + 1 + (n : ℝ) - 1 = b + n by ring] at h2
  have hle : (n ! : ℝ) * Ring.choose (a + n) n ≤ (n ! : ℝ) * Ring.choose (b + n) n := by
    rw [h1, h2]
    exact ascPochhammer_eval_mono (by linarith) (by linarith) n
  exact le_of_mul_le_mul_left hle hfac

end Monotonicity

section EndpointMaximum

private lemma sq_eval_jacobiPoly_le_sq_eval_one_of_pos {α β : ℝ} (hα : -1 / 2 ≤ α)
    (hβ : -1 < β) (hβα : β ≤ α) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤ ((jacobiPoly ℝ α β n).eval 1) ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlam_pos : 0 < (n : ℝ) * ((n : ℝ) + α + β + 1) := mul_pos (by linarith) (by linarith)
  have hderiv : ∀ t : ℝ, HasDerivAt (jacobiSoninEnergy α β n)
      (2 * ((jacobiPoly ℝ α β n).derivative.eval t) ^ 2 / ((n : ℝ) * ((n : ℝ) + α + β + 1)) *
        ((α + β + 1) * t + (α - β))) t :=
    fun t ↦ hasDerivAt_jacobiSoninEnergy hlam_pos.ne' t
  have hEcont : Continuous (jacobiSoninEnergy α β n) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
  have hEdiff : Differentiable ℝ (jacobiSoninEnergy α β n) :=
    fun t ↦ (hderiv t).differentiableAt
  have hsq : ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤ jacobiSoninEnergy α β n x :=
    sq_eval_jacobiPoly_le_jacobiSoninEnergy (by linarith) hβ hn hx
  have hmono_of_nonneg : ∀ a b : ℝ,
      (∀ t ∈ Set.Ioo a b, 0 ≤ (α + β + 1) * t + (α - β)) →
      MonotoneOn (jacobiSoninEnergy α β n) (Set.Icc a b) := by
    intro a b hL
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hEcont.continuousOn
      hEdiff.differentiableOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hderiv t).deriv]
    exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hlam_pos.le) (hL t ht)
  have hanti_of_nonpos : ∀ a b : ℝ,
      (∀ t ∈ Set.Ioo a b, (α + β + 1) * t + (α - β) ≤ 0) →
      AntitoneOn (jacobiSoninEnergy α β n) (Set.Icc a b) := by
    intro a b hL
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hEcont.continuousOn
      hEdiff.differentiableOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hderiv t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hlam_pos.le) (hL t ht)
  have hle_one : jacobiSoninEnergy α β n x ≤ jacobiSoninEnergy α β n 1 := by
    rcases lt_or_ge β (-1 / 2 : ℝ) with hβlt | hβge
    · have hmono : MonotoneOn (jacobiSoninEnergy α β n) (Set.Icc (-1 : ℝ) 1) := by
        refine hmono_of_nonneg (-1) 1 fun t ht ↦ ?_
        have hL1 : 0 ≤ (α + β + 1) * 1 + (α - β) := by linarith
        have hLm1 : 0 ≤ (α + β + 1) * (-1) + (α - β) := by linarith
        nlinarith [ht.1, ht.2]
      exact hmono hx ⟨by norm_num, le_rfl⟩ hx.2
    · rcases eq_or_lt_of_le (by linarith : (0 : ℝ) ≤ α + β + 1) with hsum0 | hsumpos
      · have hαeq : α = -1 / 2 := by linarith
        have hβeq : β = -1 / 2 := by linarith
        have hmono : MonotoneOn (jacobiSoninEnergy α β n) (Set.Icc (-1 : ℝ) 1) :=
          hmono_of_nonneg (-1) 1 fun t _ ↦ by rw [hαeq, hβeq]; norm_num
        exact hmono hx ⟨by norm_num, le_rfl⟩ hx.2
      · set x₀ : ℝ := (β - α) / (α + β + 1)
        have hx₀_ge : -1 ≤ x₀ := by
          rw [le_div_iff₀ hsumpos]; linarith
        have hx₀_le : x₀ ≤ 1 := by
          rw [div_le_iff₀ hsumpos]; linarith
        rcases le_total x x₀ with hxx₀ | hx₀x
        · have hanti : AntitoneOn (jacobiSoninEnergy α β n) (Set.Icc (-1 : ℝ) x₀) := by
            refine hanti_of_nonpos (-1) x₀ fun t ht ↦ ?_
            have ht' : (α + β + 1) * t ≤ β - α := by
              have := (le_div_iff₀' hsumpos).mp ht.2.le
              linarith
            linarith
          have hle_neg1 : jacobiSoninEnergy α β n x ≤ jacobiSoninEnergy α β n (-1) :=
            hanti ⟨le_rfl, hx₀_ge⟩ ⟨hx.1, hxx₀⟩ hx.1
          have hneg1_le_one : jacobiSoninEnergy α β n (-1) ≤ jacobiSoninEnergy α β n 1 := by
            rw [jacobiSoninEnergy_neg_one, jacobiSoninEnergy_one, eval_neg_one_jacobiPoly,
              eval_one_jacobiPoly, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq,
              one_pow, one_mul]
            have hβpos : 0 < Ring.choose (β + n) n := by
              simpa [eval_one_jacobiPoly] using eval_one_jacobiPoly_pos hβ α n
            have hch : Ring.choose (β + n) n ≤ Ring.choose (α + n) n :=
              choose_add_le_choose_add hβ hβα n
            exact pow_le_pow_left₀ hβpos.le hch 2
          exact hle_neg1.trans hneg1_le_one
        · have hmono : MonotoneOn (jacobiSoninEnergy α β n) (Set.Icc x₀ 1) := by
            refine hmono_of_nonneg x₀ 1 fun t ht ↦ ?_
            have ht' : β - α ≤ (α + β + 1) * t := by
              have := (div_le_iff₀' hsumpos).mp ht.1.le
              linarith
            linarith
          exact hmono ⟨hx₀x, hx.2⟩ ⟨hx₀_le, le_rfl⟩ hx.2
  rw [jacobiSoninEnergy_one] at hle_one
  exact hsq.trans hle_one

/-- **Szegő endpoint maximum at `x = 1`**: when `-1 / 2 ≤ α`, `-1 < β`, and `β ≤ α`, every
classical Jacobi polynomial satisfies
`|(jacobiPoly ℝ α β n).eval x| ≤ (jacobiPoly ℝ α β n).eval 1` for all `x ∈ [-1, 1]`. -/
theorem abs_eval_jacobiPoly_le_eval_one {α β : ℝ} (hα : -1 / 2 ≤ α) (hβ : -1 < β)
    (hβα : β ≤ α) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(jacobiPoly ℝ α β n).eval x| ≤ (jacobiPoly ℝ α β n).eval 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hpos : 0 < (jacobiPoly ℝ α β n).eval 1 := eval_one_jacobiPoly_pos (by linarith) β n
    have hsq := sq_eval_jacobiPoly_le_sq_eval_one_of_pos hα hβ hβα hn hx
    rw [← sq_abs ((jacobiPoly ℝ α β n).eval x), ← sq_abs ((jacobiPoly ℝ α β n).eval 1)] at hsq
    have habs : |(jacobiPoly ℝ α β n).eval x| ≤ |(jacobiPoly ℝ α β n).eval 1| :=
      le_of_sq_le_sq hsq (abs_nonneg _)
    rwa [abs_of_pos hpos] at habs

/-- **Szegő endpoint maximum at `x = -1`**: when `-1 < α`, `-1 / 2 ≤ β`, and `α ≤ β`, every
classical Jacobi polynomial satisfies
`|(jacobiPoly ℝ α β n).eval x| ≤ |(jacobiPoly ℝ α β n).eval (-1)|` for all `x ∈ [-1, 1]`. -/
theorem abs_eval_jacobiPoly_le_abs_eval_neg_one {α β : ℝ} (hα : -1 < α) (hβ : -1 / 2 ≤ β)
    (hαβ : α ≤ β) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(jacobiPoly ℝ α β n).eval x| ≤ |(jacobiPoly ℝ α β n).eval (-1)| := by
  have hnegx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hsym := abs_eval_jacobiPoly_le_eval_one hβ hα hαβ n hnegx
  have hlhs : |(jacobiPoly ℝ α β n).eval x| = |(jacobiPoly ℝ β α n).eval (-x)| := by
    have h := jacobiPoly_eval_neg ℝ β α n x
    rw [h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hrhs : |(jacobiPoly ℝ α β n).eval (-1)| = (jacobiPoly ℝ β α n).eval 1 := by
    rw [eval_neg_one_jacobiPoly, eval_one_jacobiPoly, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
    have hpos : 0 < Ring.choose (β + n) n := by
      simpa [eval_one_jacobiPoly] using eval_one_jacobiPoly_pos (by linarith) α n
    exact abs_of_pos hpos
  rw [hlhs, hrhs]
  exact hsym

/-- **Uniform endpoint maximum (endpoint form)**: when `-1 < α`, `-1 < β`, and
`-1 / 2 ≤ max α β`, the maximum of `|(jacobiPoly ℝ α β n).eval x|` on `[-1, 1]` is bounded by
the larger endpoint value
`max |(jacobiPoly ℝ α β n).eval 1| |(jacobiPoly ℝ α β n).eval (-1)|`. -/
theorem abs_eval_jacobiPoly_le_max_endpoints {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hmax : -1 / 2 ≤ max α β) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(jacobiPoly ℝ α β n).eval x| ≤
      max |(jacobiPoly ℝ α β n).eval 1| |(jacobiPoly ℝ α β n).eval (-1)| := by
  rcases le_total β α with hβα | hαβ
  · have hα' : -1 / 2 ≤ α := by rwa [max_eq_left hβα] at hmax
    have hle := abs_eval_jacobiPoly_le_eval_one hα' hβ hβα n hx
    exact (hle.trans (le_abs_self _)).trans (le_max_left _ _)
  · have hβ' : -1 / 2 ≤ β := by rwa [max_eq_right hαβ] at hmax
    exact (abs_eval_jacobiPoly_le_abs_eval_neg_one hα hβ' hαβ n hx).trans (le_max_right _ _)

/-- **Szegő uniform maximum bound (binomial form)**: when `-1 < α`, `-1 < β`, and
`-1 / 2 ≤ max α β`, every classical Jacobi polynomial satisfies
`|(jacobiPoly ℝ α β n).eval x| ≤ Ring.choose (max α β + n) n` for all `x ∈ [-1, 1]`. -/
theorem abs_eval_jacobiPoly_le_choose_max {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hmax : -1 / 2 ≤ max α β) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(jacobiPoly ℝ α β n).eval x| ≤ Ring.choose (max α β + n) n := by
  rcases le_total β α with hβα | hαβ
  · have hα' : -1 / 2 ≤ α := by rwa [max_eq_left hβα] at hmax
    rw [max_eq_left hβα, ← eval_one_jacobiPoly ℝ α β n]
    exact abs_eval_jacobiPoly_le_eval_one hα' hβ hβα n hx
  · have hβ' : -1 / 2 ≤ β := by rwa [max_eq_right hαβ] at hmax
    have hle := abs_eval_jacobiPoly_le_abs_eval_neg_one hα hβ' hαβ n hx
    rw [eval_neg_one_jacobiPoly, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hle
    have hpos : 0 < Ring.choose (β + n) n := by
      simpa [eval_one_jacobiPoly] using eval_one_jacobiPoly_pos hβ α n
    rw [abs_of_pos hpos] at hle
    rwa [max_eq_right hαβ]

/-- **Exact maximum of `|P_n^{(α,β)}|` on `[-1, 1]`**: when `-1 < α`, `-1 < β`, and
`-1 / 2 ≤ max α β`, the value `Ring.choose (max α β + n) n` is attained at an endpoint and is
the greatest value of `|(jacobiPoly ℝ α β n).eval x|` on `[-1, 1]`. -/
theorem isGreatest_abs_eval_jacobiPoly_Icc {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hmax : -1 / 2 ≤ max α β) (n : ℕ) :
    IsGreatest ((fun x ↦ |(jacobiPoly ℝ α β n).eval x|) '' Set.Icc (-1 : ℝ) 1)
      (Ring.choose (max α β + n) n) := by
  refine ⟨?_, ?_⟩
  · rcases le_total β α with hβα | hαβ
    · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
      dsimp only
      have hpos : 0 < Ring.choose (α + n) n := by
        simpa [eval_one_jacobiPoly] using eval_one_jacobiPoly_pos hα β n
      rw [eval_one_jacobiPoly, max_eq_left hβα, abs_of_pos hpos]
    · refine ⟨-1, ⟨le_rfl, by norm_num⟩, ?_⟩
      dsimp only
      have hpos : 0 < Ring.choose (β + n) n := by
        simpa [eval_one_jacobiPoly] using eval_one_jacobiPoly_pos hβ α n
      rw [eval_neg_one_jacobiPoly, max_eq_right hαβ, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, abs_of_pos hpos]
  · rintro _ ⟨x, hx, rfl⟩
    exact abs_eval_jacobiPoly_le_choose_max hα hβ hmax n hx

/-- **Sharpness of the threshold `-1 / 2 ≤ max α β`**: for `α = β = -3 / 4` (where
`-1 < α, β` but `max α β = -3 / 4 < -1 / 2`), at `n = 2` and `x = 0` we have
`|P_2^{(-3/4, -3/4)}(0)| = 5 / 16 > 5 / 32 = Ring.choose (-3 / 4 + 2) 2`. -/
theorem exists_abs_eval_jacobiPoly_gt_choose_max_of_lt_neg_half :
    Ring.choose (max (-3 / 4 : ℝ) (-3 / 4 : ℝ) + (2 : ℕ)) 2 <
      |(jacobiPoly ℝ (-3 / 4 : ℝ) (-3 / 4 : ℝ) 2).eval 0| := by
  have hch2 : ∀ r : ℝ, Ring.choose r 2 = r * (r - 1) / 2 := by
    intro r
    have h1 := factorial_mul_choose_eq_ascPochhammer (r - 1) 2
    rw [show r - 1 + ((2 : ℕ) : ℝ) - 1 = r by push_cast; ring] at h1
    simp only [Nat.factorial_two, Nat.cast_ofNat, ascPochhammer_succ_eval, ascPochhammer_zero,
      eval_one, one_mul, Nat.cast_zero, add_zero, Nat.cast_one] at h1
    linarith
  have hval : (jacobiPoly ℝ (-3 / 4 : ℝ) (-3 / 4 : ℝ) 2).eval 0 = -(5 / 16 : ℝ) := by
    rw [jacobiPoly_def, eval_finsetSum]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one,
      Nat.cast_ofNat, Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl,
      Ring.choose_zero_right, Ring.choose_one_right, hch2]
    norm_num
  rw [hval, max_self, Nat.cast_ofNat, hch2]
  norm_num

end EndpointMaximum

end Polynomial
