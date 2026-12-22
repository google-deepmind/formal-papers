module

public import PaperLib.Analysis.Real.LogarithmicMean

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Leach--Sholander Mean Comparison Inequalities for the Logarithmic Mean

This module formalizes the Leach--Sholander (1983) sharp cubic comparison between the weighted
geometric--arithmetic mean `a * b * ((a + b) / 2)` (i.e., `G(a, b)² * A(a, b)`) and the cubed
binary logarithmic mean `(Real.logarithmicMean a b)³`, together with its application to the
transcendental level-set equation `x * exp (-x) = β * exp (-β)`.

The analytic engine is the hyperbolic inequality `s³ * cosh s < (sinh s)³` for `s > 0`, proved via
the power series expansion of `sinh (3 * s) - 3 * sinh s - 4 * s³ * cosh s`, whose Taylor
coefficients at odd powers `s ^ (2 * k + 3)` vanish for `k = 0, 1` and are strictly positive for
all `k ≥ 2`. Substituting `s = log (b / a) / 2 > 0` for `0 < a < b` yields strict separation
`a * b * ((a + b) / 2) < (Real.logarithmicMean a b)³`, global nonnegativity-guarded inequality on
`[0, ∞) × [0, ∞)`, and exact equality characterization `a = b` on `(0, ∞) × (0, ∞)`.

## Main declarations

* `Real.sinh_cube_gt_mul_cosh`: strict hyperbolic comparison `s ^ 3 * cosh s < sinh s ^ 3` for
  `0 < s`.
* `Real.geomMean_sq_mul_arithMean_lt_logarithmicMean_cube`: strict Leach--Sholander inequality
  `a * b * ((a + b) / 2) < (logarithmicMean a b) ^ 3` for `0 < a < b`.
* `Real.geomMean_sq_mul_arithMean_le_logarithmicMean_cube`: non-strict Leach--Sholander inequality
  `a * b * ((a + b) / 2) ≤ (logarithmicMean a b) ^ 3` on `[0, ∞) × [0, ∞)`.
* `Real.geomMean_sq_mul_arithMean_eq_logarithmicMean_cube_iff`: equality characterization
  `a * b * ((a + b) / 2) = (logarithmicMean a b) ^ 3 ↔ a = b` on `(0, ∞) × (0, ∞)`.
* `Real.mul_exp_neg_eq_imp_quadratic_lt`: for `0 < x < β` with `x * exp (-x) = β * exp (-β)`,
  deduces `logarithmicMean x β = 1`, `x * β * ((x + β) / 2) < 1`,
  `x * β ^ 2 + x ^ 2 * β - 2 < 0`, and `β < (-x + √(x ^ 2 + 8 / x)) / 2`.
* `Real.geomMean_sq_mul_arithMean_lt_logarithmicMean_cube_witness`,
  `Real.geomMean_sq_mul_arithMean_eq_logarithmicMean_cube_witness`,
  `Real.mul_exp_neg_eq_imp_quadratic_lt_witness`,
  `Real.geomMean_sq_mul_arithMean_zero_boundary_witness`: concrete separation, equality,
  level-set, and boundary witnesses.

## References

* Alvan Arulandu, *Resolving the Edge of a Quantum Pyramid*, arXiv:2606.14698 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Real

open scoped Nat

private lemma hasSum_pos {f : ℕ → ℝ} {a : ℝ} (hsum : HasSum f a)
    (hnonneg : ∀ n, 0 ≤ f n) {i : ℕ} (hi : 0 < f i) : 0 < a :=
  hasSum_lt hnonneg hi hasSum_zero hsum

private lemma four_mul_triple_add_three_lt_three_pow (m : ℕ) :
    4 * (2 * m + 7) * (2 * m + 6) * (2 * m + 5) + 3 < 3 ^ (2 * m + 7) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h1 : 2 * (m + 1) + 7 ≤ 3 * (2 * m + 5) := by omega
    have h2 : 2 * (m + 1) + 6 ≤ 3 * (2 * m + 6) := by omega
    have h3 : 2 * (m + 1) + 5 = 2 * m + 7 := by omega
    calc
      4 * (2 * (m + 1) + 7) * (2 * (m + 1) + 6) * (2 * (m + 1) + 5) + 3
          ≤ 4 * (3 * (2 * m + 5)) * (3 * (2 * m + 6)) * (2 * m + 7) + 3 := by
            rw [h3]
            gcongr
      _ = 9 * (4 * (2 * m + 7) * (2 * m + 6) * (2 * m + 5)) + 3 := by ring
      _ < 9 * (4 * (2 * m + 7) * (2 * m + 6) * (2 * m + 5) + 3) := by omega
      _ < 9 * 3 ^ (2 * m + 7) := by gcongr
      _ = 3 ^ (2 * (m + 1) + 7) := by
          rw [show 2 * (m + 1) + 7 = (2 * m + 7) + 2 by omega, pow_add]
          ring

private lemma sinh_three_mul_sub_eq {s : ℝ} :
    sinh (3 * s) - 3 * sinh s = 4 * sinh s ^ 3 := by
  rw [sinh_eq, sinh_eq, show (3 : ℝ) * s = ↑(3 : ℕ) * s by norm_num,
    show -(↑(3 : ℕ) * s) = ↑(3 : ℕ) * (-s) by ring, exp_natCast_mul, exp_natCast_mul, exp_neg]
  have hexp : exp s ≠ 0 := exp_ne_zero s
  field_simp [hexp]
  ring

private lemma factorial_two_mul_add_three (k : ℕ) :
    ((2 * k + 3)! : ℝ) =
      (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k)! : ℝ) := by
  have hnat : (2 * k + 3)! = (2 * k + 3) * (2 * k + 2) * (2 * k + 1) * (2 * k)! := by
    rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
      show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
      show 2 * k + 1 = (2 * k) + 1 by omega, Nat.factorial_succ]
    ring
  exact_mod_cast hnat

/-- Strict hyperbolic inequality `s ^ 3 * cosh s < sinh s ^ 3` for all `0 < s`. -/
theorem sinh_cube_gt_mul_cosh {s : ℝ} (hs : 0 < s) :
    s ^ 3 * cosh s < sinh s ^ 3 := by
  have h1 : HasSum (fun k : ℕ ↦ (3 * s) ^ (2 * k + 3) / ↑(2 * k + 3)!)
      (sinh (3 * s) - 3 * s) := by
    have h := (hasSum_nat_add_iff' 1).mpr (hasSum_sinh (3 * s))
    simpa [Finset.sum_range_one, Nat.mul_add, Nat.add_assoc] using h
  have h2 : HasSum (fun k : ℕ ↦ 3 * (s ^ (2 * k + 3) / ↑(2 * k + 3)!))
      (3 * sinh s - 3 * s) := by
    have h := (hasSum_nat_add_iff' 1).mpr ((hasSum_sinh s).mul_left 3)
    simpa [Finset.sum_range_one, Nat.mul_add, Nat.add_assoc] using h
  have h3 : HasSum (fun k : ℕ ↦ 4 * s ^ 3 * (s ^ (2 * k) / ↑(2 * k)!))
      (4 * s ^ 3 * cosh s) :=
    (hasSum_cosh s).mul_left (4 * s ^ 3)
  let f : ℕ → ℝ := fun k ↦
    ((3 : ℝ) ^ (2 * k + 3) - 3 - 4 * (2 * k + 3) * (2 * k + 2) * (2 * k + 1)) *
      s ^ (2 * k + 3) / ↑(2 * k + 3)!
  have hf_eq : ∀ k : ℕ,
      ((3 * s) ^ (2 * k + 3) / ↑(2 * k + 3)! - 3 * (s ^ (2 * k + 3) / ↑(2 * k + 3)!)) -
        4 * s ^ 3 * (s ^ (2 * k) / ↑(2 * k)!) = f k := fun k ↦ by
    dsimp [f]
    have hfac := factorial_two_mul_add_three k
    have h1n : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
    have h2n : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have h3n : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hfn : ((2 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac, mul_pow, show s ^ (2 * k + 3) = s ^ 3 * s ^ (2 * k) by ring]
    field_simp [h1n, h2n, h3n, hfn]
  have hsum_f : HasSum f (sinh (3 * s) - 3 * sinh s - 4 * s ^ 3 * cosh s) := by
    have hsub := (h1.sub h2).sub h3
    rw [show (sinh (3 * s) - 3 * s) - (3 * sinh s - 3 * s) - 4 * s ^ 3 * cosh s =
      sinh (3 * s) - 3 * sinh s - 4 * s ^ 3 * cosh s by ring] at hsub
    exact hsub.congr_fun fun k ↦ (hf_eq k).symm
  have hshift : HasSum (fun m : ℕ ↦ f (m + 2))
      (sinh (3 * s) - 3 * sinh s - 4 * s ^ 3 * cosh s) := by
    have h := (hasSum_nat_add_iff' 2).mpr hsum_f
    have h0 : f 0 = 0 := by dsimp [f]; norm_num
    have h1' : f 1 = 0 := by dsimp [f]; norm_num
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1', zero_add, sub_zero] at h
    exact h
  have hpos_m : ∀ m : ℕ, 0 < f (m + 2) := fun m ↦ by
    dsimp [f]
    have hnat : 4 * (2 * m + 7) * (2 * m + 6) * (2 * m + 5) + 3 < 3 ^ (2 * m + 7) :=
      four_mul_triple_add_three_lt_three_pow m
    have hreal : (4 * (2 * (m : ℝ) + 7) * (2 * (m : ℝ) + 6) * (2 * (m : ℝ) + 5) + 3) <
        (3 : ℝ) ^ (2 * (m + 2) + 3) := by
      rw [show 2 * (m + 2) + 3 = 2 * m + 7 by omega]
      exact_mod_cast hnat
    have hcoeff : 0 < (3 : ℝ) ^ (2 * (m + 2) + 3) - 3 -
        4 * (2 * ((m + 2 : ℕ) : ℝ) + 3) * (2 * ((m + 2 : ℕ) : ℝ) + 2) *
          (2 * ((m + 2 : ℕ) : ℝ) + 1) := by
      push_cast
      linarith
    have hspow : 0 < s ^ (2 * (m + 2) + 3) := pow_pos hs _
    have hfacp : (0 : ℝ) < ↑(2 * (m + 2) + 3)! :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hdiff_pos : 0 < sinh (3 * s) - 3 * sinh s - 4 * s ^ 3 * cosh s :=
    hasSum_pos hshift (fun m ↦ (hpos_m m).le) (hpos_m 0)
  linarith [sinh_three_mul_sub_eq (s := s)]

/-- **Leach--Sholander strict mean comparison inequality**: for `0 < a` and `a < b`,
`a * b * ((a + b) / 2) < (Real.logarithmicMean a b) ^ 3`. -/
theorem geomMean_sq_mul_arithMean_lt_logarithmicMean_cube {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    a * b * ((a + b) / 2) < (logarithmicMean a b) ^ 3 := by
  have hb : 0 < b := lt_trans ha hab
  let s := log (b / a) / 2
  have hs : 0 < s := div_pos (log_pos ((one_lt_div ha).mpr hab)) zero_lt_two
  have hexp2 : exp (2 * s) = b / a := by
    rw [show 2 * s = log (b / a) by dsimp [s]; ring, exp_log (div_pos hb ha)]
  have hexp_sq : exp s ^ 2 = b / a := by
    rw [← exp_natCast_mul]
    simpa using hexp2
  have hexp_cube : exp s ^ 3 = exp (3 * s) := by
    rw [← exp_natCast_mul]
    ring_nf
  have hlhs : a * b * ((a + b) / 2) = a ^ 3 * exp (3 * s) * cosh s := by
    rw [cosh_eq, show (3 : ℝ) * s = s + 2 * s by ring, exp_add, exp_neg, hexp2]
    have hexp_ne : exp s ≠ 0 := exp_ne_zero s
    calc
      a * b * ((a + b) / 2) = a ^ 3 * (b / a) * (b / a + 1) / 2 := by
        field_simp [ha.ne']
        ring
      _ = a ^ 3 * (b / a) * (exp s ^ 2 + 1) / 2 := by rw [hexp_sq]
      _ = a ^ 3 * (exp s * (b / a)) * ((exp s + (exp s)⁻¹) / 2) := by
        field_simp [hexp_ne]
  have hrhs : logarithmicMean a b = a * exp s * sinh s / s := by
    rw [logarithmicMean_of_pos_ne ha hb hab.ne, sinh_eq, exp_neg]
    have hlog : log a - log b = -(2 * s) := by
      rw [← neg_sub (log b) (log a), ← log_div hb.ne' ha.ne']
      dsimp [s]
      ring
    have hexp_ne : exp s ≠ 0 := exp_ne_zero s
    rw [hlog]
    calc
      (a - b) / -(2 * s) = a * (b / a - 1) / (2 * s) := by
        field_simp [ha.ne', hs.ne']
        ring
      _ = a * (exp s ^ 2 - 1) / (2 * s) := by rw [hexp_sq]
      _ = a * exp s * ((exp s - (exp s)⁻¹) / 2) / s := by
        field_simp [hexp_ne, hs.ne']
  have hcube : (logarithmicMean a b) ^ 3 = a ^ 3 * exp (3 * s) * (sinh s ^ 3 / s ^ 3) := by
    rw [hrhs]
    calc
      (a * exp s * sinh s / s) ^ 3 = a ^ 3 * exp s ^ 3 * (sinh s ^ 3 / s ^ 3) := by ring
      _ = a ^ 3 * exp (3 * s) * (sinh s ^ 3 / s ^ 3) := by rw [hexp_cube]
  have hsinh : cosh s < sinh s ^ 3 / s ^ 3 :=
    (lt_div_iff₀' (pow_pos hs 3)).mpr (sinh_cube_gt_mul_cosh hs)
  rw [hlhs, hcube]
  exact mul_lt_mul_of_pos_left hsinh (mul_pos (pow_pos ha 3) (exp_pos (3 * s)))

/-- **Leach--Sholander mean comparison inequality**: for all `0 ≤ a` and `0 ≤ b`,
`a * b * ((a + b) / 2) ≤ (Real.logarithmicMean a b) ^ 3`. -/
theorem geomMean_sq_mul_arithMean_le_logarithmicMean_cube {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b * ((a + b) / 2) ≤ (logarithmicMean a b) ^ 3 := by
  rcases eq_or_lt_of_le ha with rfl | hap
  · simp
  rcases eq_or_lt_of_le hb with rfl | hbp
  · simp
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (geomMean_sq_mul_arithMean_lt_logarithmicMean_cube hap hab).le
  · rw [logarithmicMean_self ha]
    ring_nf
    exact le_rfl
  · rw [logarithmicMean_comm a b, mul_comm a b, add_comm a b]
    exact (geomMean_sq_mul_arithMean_lt_logarithmicMean_cube hbp hba).le

/-- **Equality case of the Leach--Sholander inequality**: for `0 < a` and `0 < b`,
`a * b * ((a + b) / 2) = (Real.logarithmicMean a b) ^ 3 ↔ a = b`. -/
theorem geomMean_sq_mul_arithMean_eq_logarithmicMean_cube_iff {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    a * b * ((a + b) / 2) = (logarithmicMean a b) ^ 3 ↔ a = b := by
  refine ⟨fun heq ↦ ?_, fun hab ↦ ?_⟩
  · rcases lt_trichotomy a b with hab | rfl | hba
    · exact absurd heq (geomMean_sq_mul_arithMean_lt_logarithmicMean_cube ha hab).ne
    · rfl
    · have hlt := geomMean_sq_mul_arithMean_lt_logarithmicMean_cube hb hba
      rw [logarithmicMean_comm b a, mul_comm b a, add_comm b a] at hlt
      exact absurd heq hlt.ne
  · subst hab
    rw [logarithmicMean_self ha.le]
    ring

/-- **Level-set quadratic upper bound**: whenever `0 < x < β` satisfy
`x * exp (-x) = β * exp (-β)`, one has `logarithmicMean x β = 1`,
`x * β * ((x + β) / 2) < 1`, `x * β ^ 2 + x ^ 2 * β - 2 < 0`, and
`β < (-x + √(x ^ 2 + 8 / x)) / 2`. -/
theorem mul_exp_neg_eq_imp_quadratic_lt {x β : ℝ} (hx : 0 < x) (hxβ : x < β)
    (heq : x * exp (-x) = β * exp (-β)) :
    logarithmicMean x β = 1 ∧
      x * β * ((x + β) / 2) < 1 ∧
      x * β ^ 2 + x ^ 2 * β - 2 < 0 ∧
      β < (-x + √(x ^ 2 + 8 / x)) / 2 := by
  have hβ : 0 < β := lt_trans hx hxβ
  have hlog_eq : log x - log β = x - β := by
    have hlog := congrArg log heq
    rw [log_mul hx.ne' (exp_pos (-x)).ne', log_mul hβ.ne' (exp_pos (-β)).ne',
      log_exp, log_exp] at hlog
    linarith
  have hlm : logarithmicMean x β = 1 := by
    have hmul := logarithmicMean_mul_sub_log hx hβ
    rw [hlog_eq] at hmul
    exact mul_right_cancel₀ (sub_ne_zero.mpr hxβ.ne) (by linarith)
  have hmean : x * β * ((x + β) / 2) < 1 := by
    have hlt := geomMean_sq_mul_arithMean_lt_logarithmicMean_cube hx hxβ
    rwa [hlm, one_pow] at hlt
  have hpoly : x * β ^ 2 + x ^ 2 * β - 2 < 0 := by
    have hrew : x * β ^ 2 + x ^ 2 * β = 2 * (x * β * ((x + β) / 2)) := by ring
    linarith
  have hquad : β < (-x + √(x ^ 2 + 8 / x)) / 2 := by
    have hsq : (2 * x * β + x ^ 2) ^ 2 =
        x ^ 2 * (x ^ 2 + 8 / x) + 4 * x * (x * β ^ 2 + x ^ 2 * β - 2) := by
      field_simp [hx.ne']
      ring
    have hlt_sq : (2 * x * β + x ^ 2) ^ 2 < x ^ 2 * (x ^ 2 + 8 / x) := by nlinarith
    have hlt_sqrt : 2 * x * β + x ^ 2 < x * √(x ^ 2 + 8 / x) := by
      calc
        2 * x * β + x ^ 2 < √(x ^ 2 * (x ^ 2 + 8 / x)) := lt_sqrt_of_sq_lt hlt_sq
        _ = √(x ^ 2) * √(x ^ 2 + 8 / x) := sqrt_mul (sq_nonneg x) _
        _ = x * √(x ^ 2 + 8 / x) := by rw [sqrt_sq hx.le]
    have h2x : 2 * x * β < 2 * x * ((-x + √(x ^ 2 + 8 / x)) / 2) := by linarith
    exact lt_of_mul_lt_mul_left h2x (by positivity)
  exact ⟨hlm, hmean, hpoly, hquad⟩

section Witnesses

/-- Active strict separation witness at `(1, exp 2)` for
`Real.geomMean_sq_mul_arithMean_lt_logarithmicMean_cube`. -/
theorem geomMean_sq_mul_arithMean_lt_logarithmicMean_cube_witness :
    (1 : ℝ) * exp 2 * ((1 + exp 2) / 2) < (logarithmicMean 1 (exp 2)) ^ 3 :=
  geomMean_sq_mul_arithMean_lt_logarithmicMean_cube one_pos (one_lt_exp_iff.mpr zero_lt_two)

/-- Active equality witness at `(2, 2)` for
`Real.geomMean_sq_mul_arithMean_eq_logarithmicMean_cube_iff`. -/
theorem geomMean_sq_mul_arithMean_eq_logarithmicMean_cube_witness :
    (2 : ℝ) * 2 * ((2 + 2) / 2) = (logarithmicMean 2 2) ^ 3 :=
  (geomMean_sq_mul_arithMean_eq_logarithmicMean_cube_iff zero_lt_two zero_lt_two).mpr rfl

/-- Active level-set witness at `(x, β) = ((exp 1 - 1)⁻¹, exp 1 / (exp 1 - 1))` for
`Real.mul_exp_neg_eq_imp_quadratic_lt`. -/
theorem mul_exp_neg_eq_imp_quadratic_lt_witness :
    let x := (exp 1 - 1)⁻¹
    let β := exp 1 / (exp 1 - 1)
    logarithmicMean x β = 1 ∧
      x * β * ((x + β) / 2) < 1 ∧
      x * β ^ 2 + x ^ 2 * β - 2 < 0 ∧
      β < (-x + √(x ^ 2 + 8 / x)) / 2 := by
  intro x β
  have he1 : 1 < exp 1 := one_lt_exp_iff.mpr zero_lt_one
  have hden : 0 < exp 1 - 1 := sub_pos.mpr he1
  have hx : 0 < x := inv_pos.mpr hden
  have hxβ : x < β := by
    dsimp [x, β]
    rw [← one_div]
    exact div_lt_div_of_pos_right he1 hden
  have hdiff : -β = -x + (-1) := by
    dsimp [x, β]
    field_simp [hden.ne']
    ring
  have heq : x * exp (-x) = β * exp (-β) := by
    rw [hdiff, exp_add]
    dsimp [x, β]
    have hexp1 : exp 1 * exp (-1) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    calc
      (exp 1 - 1)⁻¹ * exp (-x) = (exp 1 * exp (-1)) * ((exp 1 - 1)⁻¹ * exp (-x)) := by
        rw [hexp1, one_mul]
      _ = exp 1 / (exp 1 - 1) * (exp (-x) * exp (-1)) := by ring
  exact mul_exp_neg_eq_imp_quadratic_lt hx hxβ heq

/-- Zero-boundary witness `(0, 2)` showing that positivity `0 < a` and `0 < b` in
`Real.geomMean_sq_mul_arithMean_eq_logarithmicMean_cube_iff` cannot be relaxed to `0 ≤ a` and
`0 ≤ b`. -/
theorem geomMean_sq_mul_arithMean_zero_boundary_witness :
    (0 : ℝ) * 2 * ((0 + 2) / 2) = (logarithmicMean 0 2) ^ 3 ∧ (0 : ℝ) ≠ 2 := by
  simp

end Witnesses

end Real

end

end
