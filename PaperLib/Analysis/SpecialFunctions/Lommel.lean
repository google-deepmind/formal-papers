module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GeneralizedOneTwo

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Lommel Functions of the First Kind

Complex and real analytic theory of Lommel's function of the first kind `s_{μ, ν}(z)`
(NIST DLMF §11.9; Watson, *A Treatise on the Theory of Bessel Functions*, §10.7;
Gray–Mathews 1895; Gradshteyn–Ryzhik §8.570):

1. **Definitions and symmetry**: `Complex.lommelS` and `Real.lommelS`, order parity
   `s_{μ, -ν} = s_{μ, ν}`, origin values when `μ + 1 ≠ 0`, and real compatibility on `[0, ∞)`.
2. **Power series and regularity**: convergent series (`hasSum_lommelS_factor`, `hasSum_lommelS`),
   holomorphy on `Complex.slitPlane`, and `C^∞` smoothness on `(0, ∞)`.
3. **Inhomogeneous Lommel differential equation**: via the contiguous operator identity
   `(b₁ + w D_w)(b₂ + w D_w) ₁F₂(1; b₁ + 1, b₂ + 1; w) = b₁ b₂ + w ₁F₂(1; b₁ + 1, b₂ + 1; w)`,
   first and second derivatives and `z ^ 2 * s'' + z * s' + (z ^ 2 - ν ^ 2) * s = z ^ (μ + 1)`
   on `Complex.slitPlane` and `(0, ∞)` when `(μ ∓ ν + 1) + 2 * n ≠ 0` for all `n : ℕ`.
4. **Elementary closed forms and sharpness**: `Real.lommelS_half_half`,
   `Real.lommelS_three_halves_half`, and `Real.lommelS_neg_half_half_not_ode`.

## Main declarations

* `Complex.lommelS`, `Complex.lommelS_def`, `Complex.lommelS_symm_order`,
  `Complex.lommelS_zero_of_add_one_ne_zero`, `Real.lommelS`, `Real.lommelS_def`,
  `Real.lommelS_symm_order`, `Real.lommelS_zero_of_add_one_ne_zero`,
  `Real.complex_lommelS_ofReal_of_nonneg`.
* `Complex.hasSum_lommelS_factor`, `Complex.hasSum_lommelS`, `Real.hasSum_lommelS_factor`,
  `Real.hasSum_lommelS`.
* `Complex.analyticAt_lommelS`, `Complex.analyticOnNhd_lommelS`,
  `Complex.differentiableAt_lommelS`, `Real.contDiffOn_lommelS_Ioi`,
  `Real.continuousOn_lommelS_Ioi`.
* `Complex.hasDerivAt_lommelS`, `Complex.deriv_lommelS`, `Complex.hasDerivAt_deriv_lommelS`,
  `Complex.lommelS_ode`.
* `Real.hasDerivAt_lommelS`, `Real.deriv_lommelS`, `Real.hasDerivAt_deriv_lommelS`,
  `Real.lommelS_ode`.
* `Real.lommelS_half_half`, `Real.lommelS_three_halves_half`,
  `Real.lommelS_neg_half_half_not_ode`.

## References

* A. Curcio, G. Dattoli, E. Di Palma, P. Natalini, P. E. Ricci, *Nearly cosine series and
  generalized trigonometric functions*, arXiv:2410.22850 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Nat Topology

section Helpers

private lemma eval_ascPochhammer_succ_left_helper {R : Type*} [CommSemiring R]
    (n : ℕ) (a : R) :
    (ascPochhammer R (n + 1)).eval a = a * (ascPochhammer R n).eval (a + 1) := by
  have h1 : (Polynomial.X + 1 : Polynomial R) =
      (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1,
    ascPochhammer_eval_comp]
  simp

private lemma eval_ascPochhammer_one_helper (R : Type*) [CommSemiring R] (n : ℕ) :
    (ascPochhammer R n).eval 1 = (n ! : R) := by
  induction n with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring

private lemma eval_ascPochhammer_two_helper (R : Type*) [CommSemiring R] (n : ℕ) :
    (ascPochhammer R n).eval 2 = ((n + 1)! : R) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hfact : ((k + 2)! : R) = ((k + 2 : ℕ) : R) * ((k + 1)! : R) := by
      rw [← Nat.cast_mul, Nat.factorial_succ]
    rw [ascPochhammer_succ_eval, ih, show k + 1 + 1 = k + 2 by ring, hfact]; push_cast; ring

private lemma two_mul_eval_ascPochhammer_three (R : Type*) [CommSemiring R] (n : ℕ) :
    2 * (ascPochhammer R n).eval 3 = ((n + 2)! : R) := by
  induction n with
  | zero => simp [Nat.factorial]
  | succ k ih =>
    have hfact : ((k + 3)! : R) = ((k + 3 : ℕ) : R) * ((k + 2)! : R) := by
      rw [← Nat.cast_mul, Nat.factorial_succ]
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih,
      show (3 : R) + (k : R) = ((k + 3 : ℕ) : R) by push_cast; ring,
      show k + 1 + 2 = k + 3 by ring, hfact]
    ring

private lemma ascPochhammer_eval_ne_zero {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval b ≠ 0 := by
  induction n with
  | zero => simp
  | succ k ih => exact (ascPochhammer_succ_eval k b).symm ▸ mul_ne_zero ih (hb k)

private lemma succ_add_nat_ne_zero {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (n : ℕ) :
    (b + 1) + n ≠ 0 := by
  simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hb (n + 1)

private lemma half_add_three_ne_zero_of_complex {a : ℂ}
    (ha : ∀ n : ℕ, a + 1 + 2 * n ≠ 0) (n : ℕ) :
    (a + 3) / 2 + n ≠ 0 := by
  intro h0; apply ha (n + 1); push_cast; linear_combination 2 * h0

private lemma half_add_three_ne_zero_of_real {a : ℝ}
    (ha : ∀ n : ℕ, a + 1 + 2 * n ≠ 0) (n : ℕ) :
    (a + 3) / 2 + n ≠ 0 := by
  intro h0; apply ha (n + 1); push_cast; linear_combination 2 * h0

private lemma two_mul_pochhammer_half_half (n : ℕ) :
    2 * (ascPochhammer ℝ n).eval (3 / 2) * (ascPochhammer ℝ n).eval 2 * 4 ^ n =
      ((2 * n + 2)! : ℝ) := by
  induction n with
  | zero => norm_num [Nat.factorial]
  | succ k ih =>
    have h1 : (3 / 2 + (k : ℝ)) * (2 + (k : ℝ)) * 4 =
        ((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 4 : ℕ) : ℝ) := by push_cast; ring
    have h2 : ((2 * (k + 1) + 2)! : ℝ) =
        ((2 * k + 4 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 2)! : ℝ) := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]; ring
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ]
    calc _ = (2 * (ascPochhammer ℝ k).eval (3 / 2) * (ascPochhammer ℝ k).eval 2 * 4 ^ k) *
          ((3 / 2 + (k : ℝ)) * (2 + (k : ℝ)) * 4) := by ring
      _ = _ := by rw [ih, h1, h2]; ring

private lemma six_mul_pochhammer_three_halves_half (n : ℕ) :
    6 * (ascPochhammer ℝ n).eval 2 * (ascPochhammer ℝ n).eval (5 / 2) * 4 ^ n =
      ((2 * n + 3)! : ℝ) := by
  induction n with
  | zero => norm_num [Nat.factorial]
  | succ k ih =>
    have h1 : (2 + (k : ℝ)) * (5 / 2 + (k : ℝ)) * 4 =
        ((2 * k + 4 : ℕ) : ℝ) * ((2 * k + 5 : ℕ) : ℝ) := by push_cast; ring
    have h2 : ((2 * (k + 1) + 3)! : ℝ) =
        ((2 * k + 5 : ℕ) : ℝ) * ((2 * k + 4 : ℕ) : ℝ) * ((2 * k + 3)! : ℝ) := by
      rw [show 2 * (k + 1) + 3 = (2 * k + 4) + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]; ring
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ]
    calc _ = (6 * (ascPochhammer ℝ k).eval 2 * (ascPochhammer ℝ k).eval (5 / 2) * 4 ^ k) *
          ((2 + (k : ℝ)) * (5 / 2 + (k : ℝ)) * 4) := by ring
      _ = _ := by rw [ih, h1, h2]; ring

end Helpers

namespace Complex

/-! ### Complex Lommel Function `Complex.lommelS` -/

/-- Lommel's function of the first kind `s_{μ, ν}(z)` on `ℂ`. -/
def lommelS (μ ν z : ℂ) : ℂ :=
  z ^ (μ + 1) / ((μ - ν + 1) * (μ + ν + 1)) *
    hypergeometric1F2 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2) (-(z ^ 2 / 4))

/-- Defining formula for `Complex.lommelS`. -/
theorem lommelS_def (μ ν z : ℂ) :
    lommelS μ ν z =
      z ^ (μ + 1) / ((μ - ν + 1) * (μ + ν + 1)) *
        hypergeometric1F2 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2) (-(z ^ 2 / 4)) := by
  rfl

/-- Order parity `Complex.lommelS μ (-ν) z = Complex.lommelS μ ν z`. -/
theorem lommelS_symm_order (μ ν z : ℂ) :
    lommelS μ (-ν) z = lommelS μ ν z := by
  simp only [lommelS_def, sub_neg_eq_add, ← sub_eq_add_neg]
  rw [mul_comm (μ + ν + 1) (μ - ν + 1), hypergeometric1F2_symm_lower]

/-- Origin vanishing `Complex.lommelS μ ν 0 = 0` whenever `μ + 1 ≠ 0`. -/
theorem lommelS_zero_of_add_one_ne_zero {μ : ℂ} (hμ : μ + 1 ≠ 0) (ν : ℂ) :
    lommelS μ ν 0 = 0 := by
  simp [lommelS_def, zero_cpow hμ]

/-- Convergent series for the `₁F₂` factor of `Complex.lommelS μ ν z`. -/
theorem hasSum_lommelS_factor {μ ν : ℂ}
    (h₁ : ∀ n : ℕ, (μ - ν + 3) / 2 + n ≠ 0)
    (h₂ : ∀ n : ℕ, (μ + ν + 3) / 2 + n ≠ 0) (z : ℂ) :
    HasSum
      (fun n : ℕ ↦ (-1) ^ n * z ^ (2 * n) /
        ((ascPochhammer ℂ n).eval ((μ - ν + 3) / 2) *
          (ascPochhammer ℂ n).eval ((μ + ν + 3) / 2) * 4 ^ n))
      (hypergeometric1F2 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2) (-(z ^ 2 / 4))) := by
  refine (hasSum_hypergeometric1F2 1 h₁ h₂ (-(z ^ 2 / 4))).congr_fun fun n ↦ ?_
  have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hpow : (-(z ^ 2 / 4)) ^ n = (-1) ^ n * z ^ (2 * n) / 4 ^ n := by
    rw [show -(z ^ 2 / 4) = (-1) * z ^ 2 / 4 by ring, div_pow, mul_pow, ← pow_mul]
  rw [eval_ascPochhammer_one_helper, hpow]
  field_simp [hfac]

/-- Convergent power series representation of `Complex.lommelS μ ν z`. -/
theorem hasSum_lommelS {μ ν : ℂ}
    (h₁ : ∀ n : ℕ, (μ - ν + 3) / 2 + n ≠ 0)
    (h₂ : ∀ n : ℕ, (μ + ν + 3) / 2 + n ≠ 0) (z : ℂ) :
    HasSum
      (fun n : ℕ ↦ (-1) ^ n * z ^ (μ + 1) * z ^ (2 * n) /
        ((μ - ν + 1) * (μ + ν + 1) *
          ((ascPochhammer ℂ n).eval ((μ - ν + 3) / 2) *
            (ascPochhammer ℂ n).eval ((μ + ν + 3) / 2) * 4 ^ n)))
      (lommelS μ ν z) := by
  rw [lommelS_def]
  refine ((hasSum_lommelS_factor h₁ h₂ z).mul_left
    (z ^ (μ + 1) / ((μ - ν + 1) * (μ + ν + 1)))).congr_fun fun n ↦ ?_
  rw [div_mul_div_comm]; ring_nf

/-- `Complex.lommelS μ ν` is complex-analytic at every `z ∈ Complex.slitPlane`. -/
@[fun_prop]
theorem analyticAt_lommelS {μ ν z : ℂ} (hz : z ∈ slitPlane)
    (h₁ : ∀ n : ℕ, (μ - ν + 3) / 2 + n ≠ 0)
    (h₂ : ∀ n : ℕ, (μ + ν + 3) / 2 + n ≠ 0) :
    AnalyticAt ℂ (lommelS μ ν) z := by
  rw [funext (lommelS_def μ ν)]
  have hp : AnalyticAt ℂ (fun w : ℂ ↦ w ^ (μ + 1) / ((μ - ν + 1) * (μ + ν + 1))) z :=
    (analyticAt_id.cpow analyticAt_const hz).div_const
  have hw : AnalyticAt ℂ (fun w : ℂ ↦ -(w ^ 2 / 4)) z :=
    ((analyticAt_id.pow 2).div_const).neg
  exact hp.mul (((analyticOnNhd_hypergeometric1F2 1 h₁ h₂) _ (Set.mem_univ _)).comp hw)

/-- `Complex.lommelS μ ν` is complex-analytic on `Complex.slitPlane`. -/
@[fun_prop]
theorem analyticOnNhd_lommelS {μ ν : ℂ}
    (h₁ : ∀ n : ℕ, (μ - ν + 3) / 2 + n ≠ 0)
    (h₂ : ∀ n : ℕ, (μ + ν + 3) / 2 + n ≠ 0) :
    AnalyticOnNhd ℂ (lommelS μ ν) slitPlane :=
  fun _ hz ↦ analyticAt_lommelS hz h₁ h₂

/-- `Complex.lommelS μ ν` is complex-differentiable at every `z ∈ Complex.slitPlane`. -/
theorem differentiableAt_lommelS {μ ν z : ℂ} (hz : z ∈ slitPlane)
    (h₁ : ∀ n : ℕ, (μ - ν + 3) / 2 + n ≠ 0)
    (h₂ : ∀ n : ℕ, (μ + ν + 3) / 2 + n ≠ 0) :
    DifferentiableAt ℂ (lommelS μ ν) z :=
  (analyticAt_lommelS hz h₁ h₂).differentiableAt

/-- First derivative of `Complex.lommelS μ ν` at `z ∈ Complex.slitPlane` in `HasDerivAt` form. -/
theorem hasDerivAt_lommelS {μ ν z : ℂ} (hz : z ∈ slitPlane)
    (h₁ : ∀ n : ℕ, (μ - ν + 3) / 2 + n ≠ 0)
    (h₂ : ∀ n : ℕ, (μ + ν + 3) / 2 + n ≠ 0) :
    HasDerivAt (lommelS μ ν)
      (z ^ μ / ((μ - ν + 1) * (μ + ν + 1)) *
        ((μ + 1) *
            hypergeometric1F2 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2) (-(z ^ 2 / 4)) -
          2 * z ^ 2 / ((μ - ν + 3) * (μ + ν + 3)) *
            hypergeometric1F2 2 ((μ - ν + 5) / 2) ((μ + ν + 5) / 2) (-(z ^ 2 / 4)))) z := by
  have hz_ne : z ≠ 0 := slitPlane_ne_zero hz
  have hp : HasDerivAt (fun y : ℂ ↦ y ^ (μ + 1)) ((μ + 1) * z ^ μ) z := by
    simpa [add_sub_cancel_right] using (hasStrictDerivAt_cpow_const (c := μ + 1) hz).hasDerivAt
  have hw : HasDerivAt (fun y : ℂ ↦ -(y ^ 2 / 4)) (-(z / 2)) z := by
    have hsq : HasDerivAt (fun y : ℂ ↦ y ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    exact ((hsq.div_const 4).neg).congr_deriv (by ring)
  have hf := (hasDerivAt_hypergeometric1F2 1 h₁ h₂ (-(z ^ 2 / 4))).comp z hw
  refine (((hp.mul hf).div_const ((μ - ν + 1) * (μ + ν + 1))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · dsimp only [Function.comp_def]
    rw [lommelS_def, div_mul_eq_mul_div]; rfl
  · dsimp only [Function.comp_def]
    have hzpow : z ^ (μ + 1) = z ^ μ * z := by rw [cpow_add _ _ hz_ne, cpow_one]
    have hb1 : (μ - ν + 3) / 2 ≠ 0 := by simpa using h₁ 0
    have hb2 : (μ + ν + 3) / 2 ≠ 0 := by simpa using h₂ 0
    rw [hzpow, show (1 + 1 : ℂ) = 2 by norm_num,
      show (μ - ν + 3) / 2 + 1 = (μ - ν + 5) / 2 by ring,
      show (μ + ν + 3) / 2 + 1 = (μ + ν + 5) / 2 by ring]
    field_simp [hb1, hb2]; ring

/-- Derivative formula for `Complex.lommelS μ ν` at `z ∈ Complex.slitPlane`. -/
theorem deriv_lommelS {μ ν z : ℂ} (hz : z ∈ slitPlane)
    (h₁ : ∀ n : ℕ, (μ - ν + 3) / 2 + n ≠ 0)
    (h₂ : ∀ n : ℕ, (μ + ν + 3) / 2 + n ≠ 0) :
    deriv (lommelS μ ν) z =
      z ^ μ / ((μ - ν + 1) * (μ + ν + 1)) *
        ((μ + 1) *
            hypergeometric1F2 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2) (-(z ^ 2 / 4)) -
          2 * z ^ 2 / ((μ - ν + 3) * (μ + ν + 3)) *
            hypergeometric1F2 2 ((μ - ν + 5) / 2) ((μ + ν + 5) / 2) (-(z ^ 2 / 4))) :=
  (hasDerivAt_lommelS hz h₁ h₂).deriv

private lemma hypergeometric1F2_one_contiguous_ode {b₁ b₂ : ℂ}
    (hb₁ : ∀ n : ℕ, (b₁ + 1) + n ≠ 0) (hb₂ : ∀ n : ℕ, (b₂ + 1) + n ≠ 0) (w : ℂ) :
    b₁ * b₂ * hypergeometric1F2 1 (b₁ + 1) (b₂ + 1) w +
        (b₁ + b₂ + 1) * w * deriv (hypergeometric1F2 1 (b₁ + 1) (b₂ + 1)) w +
        w ^ 2 * deriv (deriv (hypergeometric1F2 1 (b₁ + 1) (b₂ + 1))) w =
      b₁ * b₂ + w * hypergeometric1F2 1 (b₁ + 1) (b₂ + 1) w := by
  let F : ℂ → ℂ := hypergeometric1F2 1 (b₁ + 1) (b₂ + 1)
  let c : ℕ → ℂ := fun n ↦
    ((ascPochhammer ℂ n).eval (b₁ + 1) * (ascPochhammer ℂ n).eval (b₂ + 1))⁻¹
  have hb₁' := succ_add_nat_ne_zero hb₁; have hb₂' := succ_add_nat_ne_zero hb₂
  have hb₁'' := succ_add_nat_ne_zero hb₁'; have hb₂'' := succ_add_nat_ne_zero hb₂'
  have hsumF : HasSum (fun n : ℕ ↦ c n * w ^ n) (F w) := by
    refine (hasSum_hypergeometric1F2 1 hb₁ hb₂ w).congr_fun fun n ↦ ?_
    have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [eval_ascPochhammer_one_helper]; dsimp only [c]; field_simp [hfac]
  have hshiftF : HasSum (fun m : ℕ ↦ c (m + 1) * w ^ (m + 1)) (F w - 1) := by
    simpa [c] using (hasSum_nat_add_iff' 1).mpr hsumF
  have hd1 : ∀ u : ℂ, deriv F u =
      1 / ((b₁ + 1) * (b₂ + 1)) * hypergeometric1F2 2 (b₁ + 1 + 1) (b₂ + 1 + 1) u := fun u ↦ by
    simpa [show (1 + 1 : ℂ) = 2 by norm_num] using deriv_hypergeometric1F2 1 hb₁ hb₂ u
  have hsumD1 : HasSum (fun m : ℕ ↦ ((m : ℂ) + 1) * c (m + 1) * w ^ (m + 1))
      (w * deriv F w) := by
    have hs := ((hasSum_hypergeometric1F2 2 hb₁' hb₂' w).mul_left
      (1 / ((b₁ + 1) * (b₂ + 1)))).mul_left w
    rw [← hd1 w] at hs
    refine hs.congr_fun fun m ↦ ?_
    have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have ha1 : (ascPochhammer ℂ (m + 1)).eval (b₁ + 1) ≠ 0 := ascPochhammer_eval_ne_zero hb₁ _
    have ha2 : (ascPochhammer ℂ (m + 1)).eval (b₂ + 1) ≠ 0 := ascPochhammer_eval_ne_zero hb₂ _
    rw [eval_ascPochhammer_two_helper, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    dsimp only [c]
    rw [eval_ascPochhammer_succ_left_helper m (b₁ + 1)] at ha1 ⊢
    rw [eval_ascPochhammer_succ_left_helper m (b₂ + 1)] at ha2 ⊢
    field_simp [hm, ha1, ha2]
  have hd2 : deriv (deriv F) w =
      1 / ((b₁ + 1) * (b₂ + 1)) * (2 / ((b₁ + 1 + 1) * (b₂ + 1 + 1)) *
        hypergeometric1F2 3 (b₁ + 1 + 1 + 1) (b₂ + 1 + 1 + 1) w) := by
    rw [show deriv F = fun u ↦ 1 / ((b₁ + 1) * (b₂ + 1)) *
      hypergeometric1F2 2 (b₁ + 1 + 1) (b₂ + 1 + 1) u from funext hd1,
      ((hasDerivAt_hypergeometric1F2 2 hb₁' hb₂' w).const_mul _).deriv,
      show (2 + 1 : ℂ) = 3 by norm_num]
  have hsumD2_shift : HasSum
      (fun k : ℕ ↦ ((k : ℂ) + 1) * ((k : ℂ) + 2) * c (k + 2) * w ^ (k + 2))
      (w ^ 2 * deriv (deriv F) w) := by
    have hs := (((hasSum_hypergeometric1F2 3 hb₁'' hb₂'' w).mul_left
      (2 / ((b₁ + 1 + 1) * (b₂ + 1 + 1)))).mul_left (1 / ((b₁ + 1) * (b₂ + 1)))).mul_left
      (w ^ 2)
    rw [← hd2] at hs
    refine hs.congr_fun fun k ↦ ?_
    have hk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have h1 : (ascPochhammer ℂ (k + 2)).eval (b₁ + 1) =
        (b₁ + 1) * (b₁ + 1 + 1) * (ascPochhammer ℂ k).eval (b₁ + 1 + 1 + 1) := by
      rw [eval_ascPochhammer_succ_left_helper (k + 1) (b₁ + 1),
        eval_ascPochhammer_succ_left_helper k (b₁ + 1 + 1), mul_assoc]
    have h2 : (ascPochhammer ℂ (k + 2)).eval (b₂ + 1) =
        (b₂ + 1) * (b₂ + 1 + 1) * (ascPochhammer ℂ k).eval (b₂ + 1 + 1 + 1) := by
      rw [eval_ascPochhammer_succ_left_helper (k + 1) (b₂ + 1),
        eval_ascPochhammer_succ_left_helper k (b₂ + 1 + 1), mul_assoc]
    have h3 : (ascPochhammer ℂ k).eval 3 =
        ((k : ℂ) + 2) * ((k : ℂ) + 1) * (k ! : ℂ) / 2 := by
      have hm := two_mul_eval_ascPochhammer_three ℂ k
      rw [Nat.factorial_succ, Nat.factorial_succ] at hm
      push_cast at hm; linear_combination hm / 2
    dsimp only [c]
    rw [h1, h2, h3, pow_add]
    set p₁ := (ascPochhammer ℂ k).eval (b₁ + 1 + 1 + 1)
    set p₂ := (ascPochhammer ℂ k).eval (b₂ + 1 + 1 + 1)
    set kf : ℂ := (k ! : ℂ)
    simp only [div_eq_mul_inv, mul_inv]
    rw [show ((k : ℂ) + 2) * ((k : ℂ) + 1) * kf * (2 : ℂ)⁻¹ * (p₁⁻¹ * p₂⁻¹ * kf⁻¹) =
        ((k : ℂ) + 2) * ((k : ℂ) + 1) * (kf * kf⁻¹) * (2 : ℂ)⁻¹ * (p₁⁻¹ * p₂⁻¹) by ring,
      mul_inv_cancel₀ hk]
    ring
  have hsumD2 : HasSum (fun m : ℕ ↦ (m : ℂ) * ((m : ℂ) + 1) * c (m + 1) * w ^ (m + 1))
      (w ^ 2 * deriv (deriv F) w) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_mul,
      zero_mul, sub_zero]
    refine hsumD2_shift.congr_fun fun k ↦ ?_
    push_cast; ring
  have hcomb := ((hshiftF.mul_left (b₁ * b₂)).add (hsumD1.mul_left (b₁ + b₂ + 1))).add hsumD2
  have heq : b₁ * b₂ * (F w - 1) + (b₁ + b₂ + 1) * (w * deriv F w) +
      w ^ 2 * deriv (deriv F) w = w * F w := by
    refine hcomb.unique ((hsumF.mul_left w).congr_fun fun m ↦ ?_)
    have ha1 := ascPochhammer_eval_ne_zero hb₁ m; have ha2 := ascPochhammer_eval_ne_zero hb₂ m
    have hm1 := hb₁ m; have hm2 := hb₂ m
    dsimp only [c]; rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ]
    field_simp [ha1, ha2, hm1, hm2]; ring
  linear_combination heq

/-- Second derivative of `Complex.lommelS μ ν` at `z ∈ Complex.slitPlane` when
`(μ - ν + 1) + 2 * n ≠ 0` and `(μ + ν + 1) + 2 * n ≠ 0` for all `n : ℕ`. -/
theorem hasDerivAt_deriv_lommelS {μ ν z : ℂ} (hz : z ∈ slitPlane)
    (h₁ : ∀ n : ℕ, (μ - ν + 1) + 2 * n ≠ 0)
    (h₂ : ∀ n : ℕ, (μ + ν + 1) + 2 * n ≠ 0) :
    HasDerivAt (deriv (lommelS μ ν))
      ((z ^ (μ + 1) - z * deriv (lommelS μ ν) z -
        (z ^ 2 - ν ^ 2) * lommelS μ ν z) / z ^ 2) z := by
  have hz_ne : z ≠ 0 := slitPlane_ne_zero hz
  have h₁' : ∀ n : ℕ, (μ - ν + 3) / 2 + n ≠ 0 :=
    half_add_three_ne_zero_of_complex (by simpa [add_assoc] using h₁)
  have h₂' : ∀ n : ℕ, (μ + ν + 3) / 2 + n ≠ 0 :=
    half_add_three_ne_zero_of_complex (by simpa [add_assoc] using h₂)
  let b₁ : ℂ := (μ - ν + 1) / 2; let b₂ : ℂ := (μ + ν + 1) / 2
  have hb₁ : ∀ n : ℕ, (b₁ + 1) + n ≠ 0 := fun n ↦ by
    simpa [b₁, show (μ - ν + 1) / 2 + 1 = (μ - ν + 3) / 2 by ring] using h₁' n
  have hb₂ : ∀ n : ℕ, (b₂ + 1) + n ≠ 0 := fun n ↦ by
    simpa [b₂, show (μ + ν + 1) / 2 + 1 = (μ + ν + 3) / 2 by ring] using h₂' n
  let F : ℂ → ℂ := hypergeometric1F2 1 (b₁ + 1) (b₂ + 1)
  let G : ℂ → ℂ := fun u ↦ (μ + 1) * F u + 2 * u * deriv F u
  let C : ℂ := ((μ - ν + 1) * (μ + ν + 1))⁻¹
  have hd_F : ∀ u : ℂ, deriv F u =
      1 / (((μ - ν + 3) / 2) * ((μ + ν + 3) / 2)) *
        hypergeometric1F2 2 ((μ - ν + 5) / 2) ((μ + ν + 5) / 2) u := fun u ↦ by
    dsimp only [F, b₁, b₂]
    rw [show (μ - ν + 1) / 2 + 1 = (μ - ν + 3) / 2 by ring,
      show (μ + ν + 1) / 2 + 1 = (μ + ν + 3) / 2 by ring]
    simpa [show (1 + 1 : ℂ) = 2 by norm_num,
      show (μ - ν + 3) / 2 + 1 = (μ - ν + 5) / 2 by ring,
      show (μ + ν + 3) / 2 + 1 = (μ + ν + 5) / 2 by ring] using
      deriv_hypergeometric1F2 1 h₁' h₂' u
  have heq : deriv (lommelS μ ν) =ᶠ[𝓝 z] fun y : ℂ ↦ C * (y ^ μ * G (-(y ^ 2 / 4))) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with y hy
    rw [deriv_lommelS hy h₁' h₂']; dsimp only [C, G, F, b₁, b₂]
    rw [hd_F, show (μ - ν + 1) / 2 + 1 = (μ - ν + 3) / 2 by ring,
      show (μ + ν + 1) / 2 + 1 = (μ + ν + 3) / 2 by ring]
    have hb10 : (μ - ν + 3) / 2 ≠ 0 := by simpa using h₁' 0
    have hb20 : (μ + ν + 3) / 2 ≠ 0 := by simpa using h₂' 0
    field_simp [hb10, hb20]; ring
  let w : ℂ := -(z ^ 2 / 4)
  have hF_an := analyticOnNhd_hypergeometric1F2 1 hb₁ hb₂
  have hG : HasDerivAt G ((μ + 3) * deriv F w + 2 * w * deriv (deriv F) w) w := by
    have h1 : HasDerivAt F (deriv F w) w := (hF_an w (Set.mem_univ w)).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (deriv F) (deriv (deriv F) w) w :=
      (hF_an.deriv w (Set.mem_univ w)).differentiableAt.hasDerivAt
    have hlin : HasDerivAt (fun u : ℂ ↦ 2 * u) 2 w := by
      simpa using (hasDerivAt_id w).const_mul (2 : ℂ)
    exact ((h1.const_mul (μ + 1)).add (hlin.mul h2)).congr_deriv (by ring)
  have hw : HasDerivAt (fun y : ℂ ↦ -(y ^ 2 / 4)) (-(z / 2)) z := by
    have hsq : HasDerivAt (fun y : ℂ ↦ y ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    exact ((hsq.div_const 4).neg).congr_deriv (by ring)
  have hpow : HasDerivAt (fun y : ℂ ↦ y ^ μ) (μ * z ^ (μ - 1)) z :=
    (hasStrictDerivAt_cpow_const (c := μ) hz).hasDerivAt
  refine (((hpow.mul (hG.comp z hw)).const_mul C).congr_of_eventuallyEq heq).congr_deriv ?_
  have hz1 : z ^ (μ + 1) = z ^ μ * z := by rw [cpow_add _ _ hz_ne, cpow_one]
  have hz2 : z ^ 2 * z ^ (μ - 1) = z ^ (μ + 1) := by
    rw [← cpow_natCast z 2, ← cpow_add _ _ hz_ne]; congr 1; push_cast; ring
  have hz3 : z ^ 2 * z ^ μ * (-(z / 2)) = z ^ (μ + 1) * (2 * w) := by
    dsimp only [w]; rw [hz1]; ring
  have hd_eq : z * deriv (lommelS μ ν) z = C * (z ^ (μ + 1) * G w) := by
    rw [Filter.EventuallyEq.eq_of_nhds heq, hz1]; ring
  have hs_eq : (z ^ 2 - ν ^ 2) * lommelS μ ν z =
      C * (z ^ (μ + 1) * ((-4 * w - ν ^ 2) * F w)) := by
    rw [lommelS_def]; dsimp only [C, F, b₁, b₂, w]
    rw [show (μ - ν + 1) / 2 + 1 = (μ - ν + 3) / 2 by ring,
      show (μ + ν + 1) / 2 + 1 = (μ + ν + 3) / 2 by ring]; ring
  have hcontig : b₁ * b₂ * F w + (b₁ + b₂ + 1) * w * deriv F w + w ^ 2 * deriv (deriv F) w =
      b₁ * b₂ + w * F w := hypergeometric1F2_one_contiguous_ode hb₁ hb₂ w
  have hC0 : (μ - ν + 1) * (μ + ν + 1) ≠ 0 :=
    mul_ne_zero (by simpa using h₁ 0) (by simpa using h₂ 0)
  have hcancel : C * (4 * (b₁ * b₂)) = 1 := by
    have h4b : 4 * (b₁ * b₂) = (μ - ν + 1) * (μ + ν + 1) := by dsimp only [b₁, b₂]; ring
    rw [h4b]; exact inv_mul_cancel₀ hC0
  have h4 : (μ + 1) * G w + 2 * w * ((μ + 3) * deriv F w + 2 * w * deriv (deriv F) w) +
      (-4 * w - ν ^ 2) * F w =
      4 * (b₁ * b₂ * F w + (b₁ + b₂ + 1) * w * deriv F w +
        w ^ 2 * deriv (deriv F) w - w * F w) := by dsimp only [G, b₁, b₂]; ring
  have halg : C * (μ * z ^ (μ - 1) * G w + z ^ μ * (((μ + 3) * deriv F w + 2 * w *
      deriv (deriv F) w) * (-(z / 2)))) * z ^ 2 +
      z * deriv (lommelS μ ν) z + (z ^ 2 - ν ^ 2) * lommelS μ ν z = z ^ (μ + 1) := by
    calc _ = C * (μ * (z ^ 2 * z ^ (μ - 1)) * G w + (z ^ 2 * z ^ μ * (-(z / 2))) *
            ((μ + 3) * deriv F w + 2 * w * deriv (deriv F) w)) +
            C * (z ^ (μ + 1) * G w) + C * (z ^ (μ + 1) * ((-4 * w - ν ^ 2) * F w)) := by
          rw [hd_eq, hs_eq]; ring
      _ = C * z ^ (μ + 1) * ((μ + 1) * G w + 2 * w * ((μ + 3) * deriv F w + 2 * w *
            deriv (deriv F) w) + (-4 * w - ν ^ 2) * F w) := by rw [hz2, hz3]; ring
      _ = (C * (4 * (b₁ * b₂))) * z ^ (μ + 1) := by rw [h4, hcontig]; ring
      _ = z ^ (μ + 1) := by rw [hcancel, one_mul]
  dsimp only [Function.comp_def]
  exact eq_div_of_mul_eq (pow_ne_zero 2 hz_ne) (by linear_combination halg)

/-- Inhomogeneous Lommel ODE on `Complex.slitPlane`:
`z ^ 2 * s''(z) + z * s'(z) + (z ^ 2 - ν ^ 2) * s(z) = z ^ (μ + 1)`. -/
theorem lommelS_ode {μ ν z : ℂ} (hz : z ∈ slitPlane)
    (h₁ : ∀ n : ℕ, (μ - ν + 1) + 2 * n ≠ 0)
    (h₂ : ∀ n : ℕ, (μ + ν + 1) + 2 * n ≠ 0) :
    z ^ 2 * deriv (deriv (lommelS μ ν)) z + z * deriv (lommelS μ ν) z +
        (z ^ 2 - ν ^ 2) * lommelS μ ν z =
      z ^ (μ + 1) := by
  rw [(hasDerivAt_deriv_lommelS hz h₁ h₂).deriv]
  field_simp [slitPlane_ne_zero hz]; ring

end Complex

namespace Real

/-! ### Real Lommel Function `Real.lommelS` -/

/-- Real Lommel function of the first kind `s_{μ, ν}(x)`. -/
def lommelS (μ ν x : ℝ) : ℝ :=
  x ^ (μ + 1) / ((μ - ν + 1) * (μ + ν + 1)) *
    hypergeometric1F2 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2) (-(x ^ 2 / 4))

/-- Defining formula for `Real.lommelS`. -/
theorem lommelS_def (μ ν x : ℝ) :
    lommelS μ ν x =
      x ^ (μ + 1) / ((μ - ν + 1) * (μ + ν + 1)) *
        hypergeometric1F2 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2) (-(x ^ 2 / 4)) := by
  rfl

/-- Order parity `Real.lommelS μ (-ν) x = Real.lommelS μ ν x`. -/
theorem lommelS_symm_order (μ ν x : ℝ) :
    lommelS μ (-ν) x = lommelS μ ν x := by
  simp only [lommelS_def, sub_neg_eq_add, ← sub_eq_add_neg]
  rw [mul_comm (μ + ν + 1) (μ - ν + 1), hypergeometric1F2_symm_lower]

/-- Origin vanishing `Real.lommelS μ ν 0 = 0` whenever `μ + 1 ≠ 0`. -/
theorem lommelS_zero_of_add_one_ne_zero {μ : ℝ} (hμ : μ + 1 ≠ 0) (ν : ℝ) :
    lommelS μ ν 0 = 0 := by
  simp [lommelS_def, Real.zero_rpow hμ]

/-- Real-complex compatibility: for `0 ≤ x`,
`Complex.lommelS (μ : ℂ) (ν : ℂ) (x : ℂ) = (Real.lommelS μ ν x : ℂ)`. -/
theorem complex_lommelS_ofReal_of_nonneg (μ ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Complex.lommelS (μ : ℂ) (ν : ℂ) (x : ℂ) = (lommelS μ ν x : ℂ) := by
  have hhg := complex_hypergeometric1F2_ofReal 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2)
    (-(x ^ 2 / 4))
  push_cast at hhg
  rw [Complex.lommelS_def, lommelS_def, hhg, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_cpow hx (μ + 1)]
  push_cast; rfl

/-- Convergent series for the `₁F₂` factor of `Real.lommelS μ ν x`. -/
theorem hasSum_lommelS_factor {μ ν : ℝ}
    (h₁ : ∀ n : ℕ, (μ - ν + 3) / 2 + n ≠ 0)
    (h₂ : ∀ n : ℕ, (μ + ν + 3) / 2 + n ≠ 0) (x : ℝ) :
    HasSum
      (fun n : ℕ ↦ (-1) ^ n * x ^ (2 * n) /
        ((ascPochhammer ℝ n).eval ((μ - ν + 3) / 2) *
          (ascPochhammer ℝ n).eval ((μ + ν + 3) / 2) * 4 ^ n))
      (hypergeometric1F2 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2) (-(x ^ 2 / 4))) := by
  refine (hasSum_hypergeometric1F2 1 h₁ h₂ (-(x ^ 2 / 4))).congr_fun fun n ↦ ?_
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hpow : (-(x ^ 2 / 4)) ^ n = (-1) ^ n * x ^ (2 * n) / 4 ^ n := by
    rw [show -(x ^ 2 / 4) = (-1) * x ^ 2 / 4 by ring, div_pow, mul_pow, ← pow_mul]
  rw [eval_ascPochhammer_one_helper, hpow]
  field_simp [hfac]

/-- Convergent power series representation of `Real.lommelS μ ν x`. -/
theorem hasSum_lommelS {μ ν : ℝ}
    (h₁ : ∀ n : ℕ, (μ - ν + 3) / 2 + n ≠ 0)
    (h₂ : ∀ n : ℕ, (μ + ν + 3) / 2 + n ≠ 0) (x : ℝ) :
    HasSum
      (fun n : ℕ ↦ (-1) ^ n * x ^ (μ + 1) * x ^ (2 * n) /
        ((μ - ν + 1) * (μ + ν + 1) *
          ((ascPochhammer ℝ n).eval ((μ - ν + 3) / 2) *
            (ascPochhammer ℝ n).eval ((μ + ν + 3) / 2) * 4 ^ n)))
      (lommelS μ ν x) := by
  rw [lommelS_def]
  refine ((hasSum_lommelS_factor h₁ h₂ x).mul_left
    (x ^ (μ + 1) / ((μ - ν + 1) * (μ + ν + 1)))).congr_fun fun n ↦ ?_
  rw [div_mul_div_comm]; ring_nf

/-- `Real.lommelS μ ν` is `C^∞`-smooth on `(0, ∞)`. -/
@[fun_prop]
theorem contDiffOn_lommelS_Ioi {μ ν : ℝ}
    (h₁ : ∀ n : ℕ, (μ - ν + 3) / 2 + n ≠ 0)
    (h₂ : ∀ n : ℕ, (μ + ν + 3) / 2 + n ≠ 0) :
    ContDiffOn ℝ ∞ (lommelS μ ν) (Set.Ioi 0) := by
  rw [funext (lommelS_def μ ν)]
  have hp : ContDiffOn ℝ ∞ (fun x : ℝ ↦ x ^ (μ + 1) / ((μ - ν + 1) * (μ + ν + 1)))
      (Set.Ioi 0) :=
    (contDiffOn_id.rpow_const_of_ne fun x (hx : 0 < x) ↦ hx.ne').div_const _
  exact hp.mul ((contDiff_hypergeometric1F2 1 h₁ h₂).comp (by fun_prop)).contDiffOn

/-- `Real.lommelS μ ν` is continuous on `(0, ∞)`. -/
@[fun_prop]
theorem continuousOn_lommelS_Ioi {μ ν : ℝ}
    (h₁ : ∀ n : ℕ, (μ - ν + 3) / 2 + n ≠ 0)
    (h₂ : ∀ n : ℕ, (μ + ν + 3) / 2 + n ≠ 0) :
    ContinuousOn (lommelS μ ν) (Set.Ioi 0) :=
  (contDiffOn_lommelS_Ioi h₁ h₂).continuousOn

/-- First derivative of `Real.lommelS μ ν` at `x > 0` in `HasDerivAt` form. -/
theorem hasDerivAt_lommelS {μ ν x : ℝ} (hx : 0 < x)
    (h₁ : ∀ n : ℕ, (μ - ν + 3) / 2 + n ≠ 0)
    (h₂ : ∀ n : ℕ, (μ + ν + 3) / 2 + n ≠ 0) :
    HasDerivAt (lommelS μ ν)
      (x ^ μ / ((μ - ν + 1) * (μ + ν + 1)) *
        ((μ + 1) *
            hypergeometric1F2 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2) (-(x ^ 2 / 4)) -
          2 * x ^ 2 / ((μ - ν + 3) * (μ + ν + 3)) *
            hypergeometric1F2 2 ((μ - ν + 5) / 2) ((μ + ν + 5) / 2) (-(x ^ 2 / 4)))) x := by
  have heq : lommelS μ ν =ᶠ[𝓝 x]
      fun t : ℝ ↦ (Complex.lommelS (μ : ℂ) (ν : ℂ) (t : ℂ)).re := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [complex_lommelS_ofReal_of_nonneg μ ν ht.le, Complex.ofReal_re]
  have h₁C : ∀ n : ℕ, ((μ : ℂ) - (ν : ℂ) + 3) / 2 + n ≠ 0 := fun n ↦ by exact_mod_cast h₁ n
  have h₂C : ∀ n : ℕ, ((μ : ℂ) + (ν : ℂ) + 3) / 2 + n ≠ 0 := fun n ↦ by exact_mod_cast h₂ n
  have hc := (Complex.hasDerivAt_lommelS (Complex.ofReal_mem_slitPlane.mpr hx)
    h₁C h₂C).comp_ofReal
  refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc).congr_of_eventuallyEq
    heq).congr_deriv ?_
  have hhg1 := complex_hypergeometric1F2_ofReal 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2)
    (-(x ^ 2 / 4))
  have hhg2 := complex_hypergeometric1F2_ofReal 2 ((μ - ν + 5) / 2) ((μ + ν + 5) / 2)
    (-(x ^ 2 / 4))
  push_cast at hhg1 hhg2
  change (_ : ℂ).re = _
  rw [← Complex.ofReal_cpow hx.le μ, hhg1, hhg2]
  norm_cast

/-- Derivative formula for `Real.lommelS μ ν` at `x > 0`. -/
theorem deriv_lommelS {μ ν x : ℝ} (hx : 0 < x)
    (h₁ : ∀ n : ℕ, (μ - ν + 3) / 2 + n ≠ 0)
    (h₂ : ∀ n : ℕ, (μ + ν + 3) / 2 + n ≠ 0) :
    deriv (lommelS μ ν) x =
      x ^ μ / ((μ - ν + 1) * (μ + ν + 1)) *
        ((μ + 1) *
            hypergeometric1F2 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2) (-(x ^ 2 / 4)) -
          2 * x ^ 2 / ((μ - ν + 3) * (μ + ν + 3)) *
            hypergeometric1F2 2 ((μ - ν + 5) / 2) ((μ + ν + 5) / 2) (-(x ^ 2 / 4))) :=
  (hasDerivAt_lommelS hx h₁ h₂).deriv

private lemma complex_deriv_lommelS_ofReal_of_pos {μ ν t : ℝ} (ht : 0 < t)
    (h₁ : ∀ n : ℕ, (μ - ν + 3) / 2 + n ≠ 0)
    (h₂ : ∀ n : ℕ, (μ + ν + 3) / 2 + n ≠ 0) :
    deriv (Complex.lommelS (μ : ℂ) (ν : ℂ)) (t : ℂ) =
      ((deriv (lommelS μ ν) t : ℝ) : ℂ) := by
  have h₁C : ∀ n : ℕ, ((μ : ℂ) - (ν : ℂ) + 3) / 2 + n ≠ 0 := fun n ↦ by exact_mod_cast h₁ n
  have h₂C : ∀ n : ℕ, ((μ : ℂ) + (ν : ℂ) + 3) / 2 + n ≠ 0 := fun n ↦ by exact_mod_cast h₂ n
  have hhg1 := complex_hypergeometric1F2_ofReal 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2)
    (-(t ^ 2 / 4))
  have hhg2 := complex_hypergeometric1F2_ofReal 2 ((μ - ν + 5) / 2) ((μ + ν + 5) / 2)
    (-(t ^ 2 / 4))
  push_cast at hhg1 hhg2
  rw [Complex.deriv_lommelS (Complex.ofReal_mem_slitPlane.mpr ht) h₁C h₂C,
    deriv_lommelS ht h₁ h₂, ← Complex.ofReal_cpow ht.le μ, hhg1, hhg2]
  push_cast; rfl

/-- Second derivative of `Real.lommelS μ ν` at `x > 0` when `(μ - ν + 1) + 2 * n ≠ 0` and
`(μ + ν + 1) + 2 * n ≠ 0` for all `n : ℕ`. -/
theorem hasDerivAt_deriv_lommelS {μ ν x : ℝ} (hx : 0 < x)
    (h₁ : ∀ n : ℕ, (μ - ν + 1) + 2 * n ≠ 0)
    (h₂ : ∀ n : ℕ, (μ + ν + 1) + 2 * n ≠ 0) :
    HasDerivAt (deriv (lommelS μ ν))
      ((x ^ (μ + 1) - x * deriv (lommelS μ ν) x -
        (x ^ 2 - ν ^ 2) * lommelS μ ν x) / x ^ 2) x := by
  have h₁' : ∀ n : ℕ, (μ - ν + 3) / 2 + n ≠ 0 :=
    half_add_three_ne_zero_of_real (by simpa [add_assoc] using h₁)
  have h₂' : ∀ n : ℕ, (μ + ν + 3) / 2 + n ≠ 0 :=
    half_add_three_ne_zero_of_real (by simpa [add_assoc] using h₂)
  have heq : deriv (lommelS μ ν) =ᶠ[𝓝 x]
      fun t : ℝ ↦ (deriv (Complex.lommelS (μ : ℂ) (ν : ℂ)) (t : ℂ)).re := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [complex_deriv_lommelS_ofReal_of_pos ht h₁' h₂', Complex.ofReal_re]
  have h₁C : ∀ n : ℕ, ((μ : ℂ) - (ν : ℂ) + 1) + 2 * n ≠ 0 := fun n ↦ by exact_mod_cast h₁ n
  have h₂C : ∀ n : ℕ, ((μ : ℂ) + (ν : ℂ) + 1) + 2 * n ≠ 0 := fun n ↦ by exact_mod_cast h₂ n
  have hc := (Complex.hasDerivAt_deriv_lommelS (Complex.ofReal_mem_slitPlane.mpr hx)
    h₁C h₂C).comp_ofReal
  refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc).congr_of_eventuallyEq
    heq).congr_deriv ?_
  change (_ : ℂ).re = _
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_cpow hx.le (μ + 1),
    complex_deriv_lommelS_ofReal_of_pos hx h₁' h₂',
    complex_lommelS_ofReal_of_nonneg μ ν hx.le]
  norm_cast

/-- Inhomogeneous Lommel ODE on `(0, ∞)`:
`x ^ 2 * s''(x) + x * s'(x) + (x ^ 2 - ν ^ 2) * s(x) = x ^ (μ + 1)`. -/
theorem lommelS_ode {μ ν x : ℝ} (hx : 0 < x)
    (h₁ : ∀ n : ℕ, (μ - ν + 1) + 2 * n ≠ 0)
    (h₂ : ∀ n : ℕ, (μ + ν + 1) + 2 * n ≠ 0) :
    x ^ 2 * deriv (deriv (lommelS μ ν)) x + x * deriv (lommelS μ ν) x +
        (x ^ 2 - ν ^ 2) * lommelS μ ν x =
      x ^ (μ + 1) := by
  rw [(hasDerivAt_deriv_lommelS hx h₁ h₂).deriv]
  field_simp [pow_ne_zero 2 hx.ne']; ring

/-! ### Elementary Closed Forms and Sharpness Witness -/

/-- Closed form `Real.lommelS (1 / 2) (1 / 2) x = x ^ (-(1 / 2 : ℝ)) * (1 - Real.cos x)` for
`x > 0`. -/
theorem lommelS_half_half {x : ℝ} (hx : 0 < x) :
    lommelS (1 / 2) (1 / 2) x = x ^ (-(1 / 2 : ℝ)) * (1 - Real.cos x) := by
  have h₁ : ∀ n : ℕ, ((1 / 2 : ℝ) - 1 / 2 + 3) / 2 + n ≠ 0 := fun n ↦ by positivity
  have h₂ : ∀ n : ℕ, ((1 / 2 : ℝ) + 1 / 2 + 3) / 2 + n ≠ 0 := fun n ↦ by positivity
  have hcos : HasSum (fun n : ℕ ↦ (-1) ^ n * x ^ (2 * n + 2) / ((2 * n + 2)! : ℝ))
      (1 - Real.cos x) := by
    have h := ((hasSum_nat_add_iff' 1).mpr (hasSum_cos x)).neg
    simp only [Finset.sum_range_one, pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, mul_one, neg_sub] at h
    refine h.congr_fun fun n ↦ ?_
    rw [pow_succ]; simp [mul_add]; ring
  have hL : HasSum (fun n : ℕ ↦ (-1) ^ n * x ^ (2 * n + 2) / ((2 * n + 2)! : ℝ))
      (x ^ (1 / 2 : ℝ) * lommelS (1 / 2) (1 / 2) x) := by
    refine ((hasSum_lommelS h₁ h₂ x).mul_left (x ^ (1 / 2 : ℝ))).congr_fun fun n ↦ ?_
    have hp : x ^ (1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) + 1) = x ^ 2 := by
      rw [← Real.rpow_add hx, show (1 / 2 : ℝ) + (1 / 2 + 1) = (2 : ℝ) by norm_num, Real.rpow_two]
    symm
    calc _ = (-1) ^ n * (x ^ (1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) + 1)) * x ^ (2 * n) /
          (2 * (ascPochhammer ℝ n).eval (3 / 2) * (ascPochhammer ℝ n).eval 2 * 4 ^ n) := by
          norm_num; ring
      _ = _ := by rw [hp, two_mul_pochhammer_half_half, pow_add]; ring
  have hinv : x ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  rw [← hL.unique hcos, ← mul_assoc, hinv, one_mul]

/-- Closed form `Real.lommelS (3 / 2) (1 / 2) x = x ^ (-(1 / 2 : ℝ)) * (x - Real.sin x)` for
`x > 0`. -/
theorem lommelS_three_halves_half {x : ℝ} (hx : 0 < x) :
    lommelS (3 / 2) (1 / 2) x = x ^ (-(1 / 2 : ℝ)) * (x - Real.sin x) := by
  have h₁ : ∀ n : ℕ, ((3 / 2 : ℝ) - 1 / 2 + 3) / 2 + n ≠ 0 := fun n ↦ by positivity
  have h₂ : ∀ n : ℕ, ((3 / 2 : ℝ) + 1 / 2 + 3) / 2 + n ≠ 0 := fun n ↦ by positivity
  have hsin : HasSum (fun n : ℕ ↦ (-1) ^ n * x ^ (2 * n + 3) / ((2 * n + 3)! : ℝ))
      (x - Real.sin x) := by
    have h := ((hasSum_nat_add_iff' 1).mpr (hasSum_sin x)).neg
    simp only [Finset.sum_range_one, pow_zero, mul_zero, zero_add, pow_one, one_mul,
      Nat.factorial_one, Nat.cast_one, div_one, neg_sub] at h
    refine h.congr_fun fun n ↦ ?_
    rw [pow_succ]; simp [mul_add, add_assoc]; ring
  have hL : HasSum (fun n : ℕ ↦ (-1) ^ n * x ^ (2 * n + 3) / ((2 * n + 3)! : ℝ))
      (x ^ (1 / 2 : ℝ) * lommelS (3 / 2) (1 / 2) x) := by
    refine ((hasSum_lommelS h₁ h₂ x).mul_left (x ^ (1 / 2 : ℝ))).congr_fun fun n ↦ ?_
    have hp : x ^ (1 / 2 : ℝ) * x ^ ((3 / 2 : ℝ) + 1) = x ^ 3 := by
      rw [← Real.rpow_add hx, show (1 / 2 : ℝ) + (3 / 2 + 1) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    symm
    calc _ = (-1) ^ n * (x ^ (1 / 2 : ℝ) * x ^ ((3 / 2 : ℝ) + 1)) * x ^ (2 * n) /
          (6 * (ascPochhammer ℝ n).eval 2 * (ascPochhammer ℝ n).eval (5 / 2) * 4 ^ n) := by
          norm_num; ring
      _ = _ := by rw [hp, six_mul_pochhammer_three_halves_half, pow_add]; ring
  have hinv : x ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  rw [← hL.unique hsin, ← mul_assoc, hinv, one_mul]

/-- Sharpness witness for `Real.lommelS_ode`: at `μ = -1 / 2`, `ν = 1 / 2` (where
`(μ - ν + 1) = 0`), `Real.lommelS (-1 / 2) (1 / 2)` vanishes identically and fails the ODE at
`x = 1`. -/
theorem lommelS_neg_half_half_not_ode :
    (1 : ℝ) ^ 2 * deriv (deriv (lommelS (-(1 / 2)) (1 / 2))) 1 +
        1 * deriv (lommelS (-(1 / 2)) (1 / 2)) 1 +
        ((1 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2) * lommelS (-(1 / 2)) (1 / 2) 1 ≠
      (1 : ℝ) ^ (-(1 / 2 : ℝ) + 1) := by
  have hfn : lommelS (-(1 / 2)) (1 / 2) = fun _ : ℝ ↦ 0 := by
    ext t; rw [lommelS_def]; norm_num
  rw [hfn]; norm_num

end Real

end
