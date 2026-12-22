module

public import PaperLib.Analysis.OrthogonalPolynomials.Wilson.Integral
public import PaperLib.Analysis.SpecialFunctions.Racah

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Wilson Polynomials: Hypergeometric Form, Orthogonality, and Three-Term Recurrence

This module develops the algebraic, hypergeometric, and `L²`-orthogonality theory of the
four-parameter Wilson polynomials in `Y = x²` for real parameters `a, b, c, d`, built on
`PaperLib.Analysis.OrthogonalPolynomials.Wilson.Integral`, `Hypergeometric.terminating4F3One`,
and `Hypergeometric.terminatingGeneralized_pfaffSaalschutz`.

## Main declarations

* Basis: `Polynomial.wilsonBasisPoly`, `Polynomial.eval_wilsonBasisPoly_sq_complex`,
  `Polynomial.wilsonWeight_add_nat_a`, `Polynomial.wilsonWeight_add_nat_b`.
* Polynomials: `Polynomial.normalizedWilsonPoly`, `Polynomial.wilsonPoly`,
  `Polynomial.eval_normalizedWilsonPoly_neg_sq`, `Polynomial.degree_normalizedWilsonPoly`,
  `Polynomial.leadingCoeff_normalizedWilsonPoly`,
  `Polynomial.exists_sum_normalizedWilsonPoly_of_degree_le`,
  `Polynomial.eval_normalizedWilsonPoly_eq_terminating4F3One`.
* Orthogonality & norms: `Polynomial.wilsonNormSq`, `Polynomial.wilsonNormSq_eq_gamma`,
  `Polynomial.wilsonNormSq_succ_div`, `Polynomial.integral_Ioi_normalizedWilsonPoly_mul_of_ne`,
  `Polynomial.integral_Ioi_normalizedWilsonPoly_sq`, `Polynomial.integral_Ioi_wilsonPoly_sq`.
* Three-term recurrence: `Polynomial.wilsonRecA`, `Polynomial.wilsonRecC`,
  `Polynomial.wilson_three_term_recurrence_zero`, `Polynomial.wilson_three_term_recurrence`.
* Witnesses: `Polynomial.normalizedWilsonPoly_half_one_witness`,
  `Polynomial.wilsonNormSq_half_zero_witness`, `Polynomial.wilsonNormSq_half_one_witness`.

## References

* Hongrui Yuan, *The Casimir on the $K$-fixed tensor square of the minimal representation of
  $G_{2(2)}$*, arXiv:2610.24656 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped Real ComplexConjugate Nat

namespace Polynomial

/-! ### Private Helpers -/

private lemma ascPochhammer_eval_pos {u : ℝ} (hu : 0 < u) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval u := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)

private lemma real_Gamma_add_nat {u : ℝ} (hu : 0 < u) (n : ℕ) :
    Real.Gamma (u + n) = Real.Gamma u * (ascPochhammer ℝ n).eval u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 < u + (n : ℝ) := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hpos.ne', ih, ascPochhammer_succ_eval]
    ring

private lemma ascPochhammer_eval_top_pos {S : ℝ} (hS : 0 < S) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval ((n : ℝ) + S - 1) := by
  cases n with
  | zero => simp
  | succ m => exact ascPochhammer_eval_pos (by push_cast; linarith) (m + 1)

private lemma ascPochhammer_eval_neg_self (n : ℕ) :
    (ascPochhammer ℝ n).eval (-(n : ℝ)) = (-1 : ℝ) ^ n * (n ! : ℝ) := by
  have h := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := ℝ) n n
  rw [Nat.choose_self, Nat.cast_one, mul_one] at h
  exact (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mp h

private lemma degree_C_mul_le' (c : ℝ) (p : ℝ[X]) : (C c * p).degree ≤ p.degree := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [degree_C_mul hc]

private lemma withBot_le_of_lt_succ {x : WithBot ℕ} {m : ℕ}
    (hx : x < ((m + 1 : ℕ) : WithBot ℕ)) : x ≤ (m : WithBot ℕ) := by
  cases x with
  | bot => exact bot_le
  | coe k => exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hx))

private lemma degree_lt_of_coeff_eq_zero {p : ℝ[X]} {n : ℕ}
    (hle : p.degree ≤ (n : WithBot ℕ)) (hc : p.coeff n = 0) : p.degree < (n : WithBot ℕ) := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hp0 : p ≠ 0 := fun h0 ↦ by rw [h0, degree_zero] at heq; exact WithBot.bot_ne_coe heq
    have hlc := leadingCoeff_ne_zero.mpr hp0
    rw [leadingCoeff, natDegree_eq_of_degree_eq_some heq] at hlc; exact hlc hc

private lemma exists_poly_sum_of_degree_eq {P : ℕ → ℝ[X]}
    (hdeg : ∀ k, (P k).degree = (k : WithBot ℕ)) :
    ∀ (m : ℕ) (q : ℝ[X]), q.degree < (m : WithBot ℕ) →
      ∃ c : ℕ → ℝ, q = ∑ k ∈ range m, C (c k) * P k := by
  intro m; induction m with
  | zero =>
    intro q hq; refine ⟨fun _ ↦ 0, ?_⟩; rw [range_zero, sum_empty]
    by_contra hq0
    exact not_lt_of_ge (by
      rw [degree_eq_natDegree hq0]; exact WithBot.coe_le_coe.mpr (Nat.zero_le _)) hq
  | succ m ih =>
    intro q hq
    have hPm_ne : P m ≠ 0 := fun h0 ↦ by
      have := hdeg m; rw [h0, degree_zero] at this; exact WithBot.bot_ne_coe this
    let α : ℝ := q.coeff m / (P m).leadingCoeff
    let r : ℝ[X] := q - C α * P m
    have hr_le : r.degree ≤ (m : WithBot ℕ) := (degree_sub_le _ _).trans
      (max_le (withBot_le_of_lt_succ hq) ((degree_C_mul_le' α (P m)).trans (le_of_eq (hdeg m))))
    have hr_coeff : r.coeff m = 0 := by
      have hPm_c : (P m).coeff m = (P m).leadingCoeff := by
        rw [leadingCoeff, natDegree_eq_of_degree_eq_some (hdeg m)]
      rw [show r = q - C α * P m from rfl, coeff_sub, coeff_C_mul, hPm_c,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hPm_ne), sub_self]
    obtain ⟨c, hc⟩ := ih r (degree_lt_of_coeff_eq_zero hr_le hr_coeff)
    refine ⟨fun k ↦ if k = m then α else c k, ?_⟩
    rw [sum_range_succ]; simp only [ite_true]
    rw [sum_congr rfl fun k hk ↦ by rw [ite_eq_right (ne_of_lt (mem_range.mp hk))], ← hc]; ring

private lemma map_ascPochhammer_ofReal (k : ℕ) (u : ℝ) :
    (((ascPochhammer ℝ k).eval u : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (u : ℂ) := by
  change (Complex.ofRealHom ((ascPochhammer ℝ k).eval u)) = (ascPochhammer ℂ k).eval (u : ℂ)
  rw [← eval_map_apply, ascPochhammer_map]; rfl

private lemma wilsonNormSq_den_pos {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval (a + b) * (ascPochhammer ℝ n).eval (a + c) *
      (ascPochhammer ℝ n).eval (a + d) :=
  mul_pos (mul_pos (ascPochhammer_eval_pos (by linarith) n)
    (ascPochhammer_eval_pos (by linarith) n)) (ascPochhammer_eval_pos (by linarith) n)

private lemma wilsonGamma_pos {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < Real.Gamma (a + b) * Real.Gamma (a + c) * Real.Gamma (a + d) *
      Real.Gamma (b + c) * Real.Gamma (b + d) * Real.Gamma (c + d) /
      Real.Gamma (a + b + c + d) := by
  have := Real.Gamma_pos_of_pos (by linarith : 0 < a + b)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < a + c)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < a + d)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < b + c)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < b + d)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < c + d)
  have := Real.Gamma_pos_of_pos (by linarith : 0 < a + b + c + d)
  positivity

/-! ### Section 1: Shifted Quadratic Pochhammer Basis -/

section WilsonBasis

/-- Shifted quadratic Pochhammer polynomial `∏ m ∈ range j, (X + C ((a + m) ^ 2))`. -/
noncomputable def wilsonBasisPoly (a : ℝ) (j : ℕ) : ℝ[X] :=
  ∏ m ∈ range j, (X + C ((a + m) ^ 2))

/-- Definitional expansion of `Polynomial.wilsonBasisPoly`. -/
theorem wilsonBasisPoly_def (a : ℝ) (j : ℕ) :
    wilsonBasisPoly a j = ∏ m ∈ range j, (X + C ((a + m) ^ 2)) := by rfl

/-- Degree-`0` shifted quadratic Pochhammer polynomial is `1`. -/
@[simp]
theorem wilsonBasisPoly_zero (a : ℝ) : wilsonBasisPoly a 0 = 1 := by simp [wilsonBasisPoly_def]

/-- One-step multiplicative recurrence for `wilsonBasisPoly`. -/
theorem wilsonBasisPoly_succ (a : ℝ) (j : ℕ) :
    wilsonBasisPoly a (j + 1) = wilsonBasisPoly a j * (X + C ((a + j) ^ 2)) := by
  rw [wilsonBasisPoly_def, wilsonBasisPoly_def, prod_range_succ]

/-- Pointwise evaluation of `wilsonBasisPoly`. -/
theorem eval_wilsonBasisPoly (a : ℝ) (j : ℕ) (y : ℝ) :
    (wilsonBasisPoly a j).eval y = ∏ m ∈ range j, (y + (a + m) ^ 2) := by
  rw [wilsonBasisPoly_def, eval_prod]; exact prod_congr rfl fun m _ ↦ by simp

/-- Evaluating `wilsonBasisPoly a j` at `-(a ^ 2)` gives `1` for `j = 0` and `0` for `j ≥ 1`. -/
@[simp]
theorem eval_wilsonBasisPoly_neg_sq (a : ℝ) (j : ℕ) :
    (wilsonBasisPoly a j).eval (-(a ^ 2)) = if j = 0 then 1 else 0 := by
  cases j with
  | zero => simp
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero j), eval_wilsonBasisPoly]
    exact prod_eq_zero (mem_range.mpr (Nat.succ_pos j)) (by simp)

/-- `wilsonBasisPoly a j` is monic for all `a : ℝ` and `j : ℕ`. -/
theorem monic_wilsonBasisPoly (a : ℝ) (j : ℕ) : (wilsonBasisPoly a j).Monic := by
  rw [wilsonBasisPoly_def]; exact monic_prod_of_monic _ _ fun m _ ↦ monic_X_add_C _

/-- Exact degree of `wilsonBasisPoly a j` in `WithBot ℕ`. -/
theorem degree_wilsonBasisPoly (a : ℝ) (j : ℕ) :
    (wilsonBasisPoly a j).degree = (j : WithBot ℕ) := by
  induction j with
  | zero => simp
  | succ j ih => rw [wilsonBasisPoly_succ, degree_mul, ih, degree_X_add_C, Nat.cast_succ]

/-- Exact natural degree of `wilsonBasisPoly a j`. -/
theorem natDegree_wilsonBasisPoly (a : ℝ) (j : ℕ) : (wilsonBasisPoly a j).natDegree = j :=
  natDegree_eq_of_degree_eq_some (degree_wilsonBasisPoly a j)

private lemma coeff_wilsonBasisPoly_self (a : ℝ) (j : ℕ) :
    (wilsonBasisPoly a j).coeff j = 1 := by
  have h := (monic_wilsonBasisPoly a j).leadingCoeff
  rwa [leadingCoeff, natDegree_wilsonBasisPoly] at h

/-- Complex Pochhammer factorization `(wilsonBasisPoly a j).eval (x²) = (a+ix)_j (a-ix)_j`. -/
theorem eval_wilsonBasisPoly_sq_complex (a x : ℝ) (j : ℕ) :
    (((wilsonBasisPoly a j).eval (x ^ 2) : ℝ) : ℂ) =
      (ascPochhammer ℂ j).eval ((a : ℂ) + (x : ℂ) * Complex.I) *
        (ascPochhammer ℂ j).eval ((a : ℂ) - (x : ℂ) * Complex.I) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [wilsonBasisPoly_succ, eval_mul, eval_add, eval_X, eval_C, Complex.ofReal_mul, ih,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval]; push_cast
    have hstep : (((a : ℂ) + (j : ℂ) + (x : ℂ) * Complex.I) *
        ((a : ℂ) + (j : ℂ) - (x : ℂ) * Complex.I)) =
        (x : ℂ) ^ 2 + ((a : ℂ) + (j : ℂ)) ^ 2 := by
      linear_combination -(x : ℂ) ^ 2 * Complex.I_sq
    rw [← hstep]; ring

/-- Shifting `a` by `j : ℕ` multiplies `wilsonWeight` by `(wilsonBasisPoly a j).eval (x ^ 2)`. -/
theorem wilsonWeight_add_nat_a {a : ℝ} (ha : 0 < a) (b c d x : ℝ) (j : ℕ) :
    wilsonWeight (a + j) b c d x =
      (wilsonBasisPoly a j).eval (x ^ 2) * wilsonWeight a b c d x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, ← add_assoc, wilsonWeight_shift_a (by positivity), ih,
      wilsonBasisPoly_succ, eval_mul, eval_add, eval_X, eval_C]; ring

/-- Shifting `b` by `k : ℕ` multiplies `wilsonWeight` by `(wilsonBasisPoly b k).eval (x ^ 2)`. -/
theorem wilsonWeight_add_nat_b (a : ℝ) {b : ℝ} (hb : 0 < b) (c d x : ℝ) (k : ℕ) :
    wilsonWeight a (b + k) c d x =
      (wilsonBasisPoly b k).eval (x ^ 2) * wilsonWeight a b c d x := by
  rw [← wilsonWeight_swap_ab, wilsonWeight_add_nat_a hb, wilsonWeight_swap_ab]

end WilsonBasis

/-! ### Section 2: Normalized and Standard Wilson Polynomials -/

section WilsonPoly

/-- The `n`-th normalized Wilson polynomial `\widetilde{W}_n(Y; a, b, c, d)` in `ℝ[X]`. -/
noncomputable def normalizedWilsonPoly (a b c d : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ range (n + 1),
    C (((ascPochhammer ℝ j).eval (-(n : ℝ)) *
        (ascPochhammer ℝ j).eval ((n : ℝ) + a + b + c + d - 1)) /
      ((j ! : ℝ) * (ascPochhammer ℝ j).eval (a + b) *
        (ascPochhammer ℝ j).eval (a + c) * (ascPochhammer ℝ j).eval (a + d))) *
      wilsonBasisPoly a j

/-- Definitional expansion of `Polynomial.normalizedWilsonPoly`. -/
theorem normalizedWilsonPoly_def (a b c d : ℝ) (n : ℕ) :
    normalizedWilsonPoly a b c d n =
      ∑ j ∈ range (n + 1),
        C (((ascPochhammer ℝ j).eval (-(n : ℝ)) *
            (ascPochhammer ℝ j).eval ((n : ℝ) + a + b + c + d - 1)) /
          ((j ! : ℝ) * (ascPochhammer ℝ j).eval (a + b) *
            (ascPochhammer ℝ j).eval (a + c) * (ascPochhammer ℝ j).eval (a + d))) *
          wilsonBasisPoly a j := by rfl

/-- The `n`-th standard Wilson polynomial `W_n(Y; a, b, c, d)` in `ℝ[X]`. -/
noncomputable def wilsonPoly (a b c d : ℝ) (n : ℕ) : ℝ[X] :=
  C ((ascPochhammer ℝ n).eval (a + b) * (ascPochhammer ℝ n).eval (a + c) *
      (ascPochhammer ℝ n).eval (a + d)) *
    normalizedWilsonPoly a b c d n

/-- Definitional expansion of `Polynomial.wilsonPoly`. -/
theorem wilsonPoly_def (a b c d : ℝ) (n : ℕ) :
    wilsonPoly a b c d n =
      C ((ascPochhammer ℝ n).eval (a + b) * (ascPochhammer ℝ n).eval (a + c) *
          (ascPochhammer ℝ n).eval (a + d)) *
        normalizedWilsonPoly a b c d n := by rfl

/-- Degree-`0` normalized Wilson polynomial is `1`. -/
@[simp]
theorem normalizedWilsonPoly_zero (a b c d : ℝ) : normalizedWilsonPoly a b c d 0 = 1 := by
  simp [normalizedWilsonPoly_def]

/-- Degree-`0` standard Wilson polynomial is `1`. -/
@[simp]
theorem wilsonPoly_zero (a b c d : ℝ) : wilsonPoly a b c d 0 = 1 := by simp [wilsonPoly_def]

/-- Degree-`1` normalized Wilson polynomial. -/
theorem normalizedWilsonPoly_one (a b c d : ℝ) :
    normalizedWilsonPoly a b c d 1 =
      1 - C ((a + b + c + d) / ((a + b) * (a + c) * (a + d))) * (X + C (a ^ 2)) := by
  rw [normalizedWilsonPoly_def, sum_range_succ, sum_range_one]
  simp only [ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, mul_one, one_mul, div_one, wilsonBasisPoly_zero, map_one]
  rw [wilsonBasisPoly_succ, wilsonBasisPoly_zero, one_mul, Nat.cast_zero, add_zero,
    show (1 : ℝ) + a + b + c + d - 1 = a + b + c + d by ring,
    show (-(1 : ℝ) * (a + b + c + d)) / ((a + b) * (a + c) * (a + d)) =
      -((a + b + c + d) / ((a + b) * (a + c) * (a + d))) by ring, map_neg]; ring

/-- Normalization `(normalizedWilsonPoly a b c d n).eval (-(a ^ 2)) = 1`. -/
@[simp]
theorem eval_normalizedWilsonPoly_neg_sq (a b c d : ℝ) (n : ℕ) :
    (normalizedWilsonPoly a b c d n).eval (-(a ^ 2)) = 1 := by
  rw [normalizedWilsonPoly_def, eval_finsetSum, sum_eq_single 0]
  · simp
  · intro j _ hj0; simp [hj0]
  · intro h0; exact absurd (mem_range.mpr (Nat.succ_pos n)) h0

/-- Upper degree bound `(normalizedWilsonPoly a b c d n).degree ≤ n`. -/
theorem degree_normalizedWilsonPoly_le (a b c d : ℝ) (n : ℕ) :
    (normalizedWilsonPoly a b c d n).degree ≤ (n : WithBot ℕ) := by
  rw [normalizedWilsonPoly_def]
  refine (degree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ (degree_C_mul_le' _ _).trans ?_)
  rw [degree_wilsonBasisPoly]; exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (mem_range.mp hj))

/-- Exact `n`-th coefficient of `normalizedWilsonPoly a b c d n`. -/
theorem coeff_normalizedWilsonPoly_self (a b c d : ℝ) (n : ℕ) :
    (normalizedWilsonPoly a b c d n).coeff n =
      (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval ((n : ℝ) + a + b + c + d - 1) /
        ((ascPochhammer ℝ n).eval (a + b) * (ascPochhammer ℝ n).eval (a + c) *
          (ascPochhammer ℝ n).eval (a + d)) := by
  rw [normalizedWilsonPoly_def, finsetSum_coeff, sum_range_succ]
  have hlt : ∑ j ∈ range n,
      (C (((ascPochhammer ℝ j).eval (-(n : ℝ)) *
          (ascPochhammer ℝ j).eval ((n : ℝ) + a + b + c + d - 1)) /
        ((j ! : ℝ) * (ascPochhammer ℝ j).eval (a + b) *
          (ascPochhammer ℝ j).eval (a + c) * (ascPochhammer ℝ j).eval (a + d))) *
        wilsonBasisPoly a j).coeff n = 0 :=
    sum_eq_zero fun j hj ↦ coeff_eq_zero_of_degree_lt <| (degree_C_mul_le' _ _).trans_lt (by
      rw [degree_wilsonBasisPoly]; exact WithBot.coe_lt_coe.mpr (mem_range.mp hj))
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hlt, zero_add, coeff_C_mul, coeff_wilsonBasisPoly_self, mul_one, ascPochhammer_eval_neg_self]
  set D := (ascPochhammer ℝ n).eval (a + b) * (ascPochhammer ℝ n).eval (a + c) *
    (ascPochhammer ℝ n).eval (a + d)
  rw [show (n ! : ℝ) * (ascPochhammer ℝ n).eval (a + b) * (ascPochhammer ℝ n).eval (a + c) *
      (ascPochhammer ℝ n).eval (a + d) = (n ! : ℝ) * D by dsimp only [D]; ring]
  by_cases hD : D = 0
  · simp [hD]
  · field_simp [hnf, hD]

private lemma coeff_normalizedWilsonPoly_self_ne_zero {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    (normalizedWilsonPoly a b c d n).coeff n ≠ 0 := by
  rw [coeff_normalizedWilsonPoly_self]
  have htop := (ascPochhammer_eval_top_pos (by linarith : 0 < a + b + c + d) n).ne'
  rw [show (n : ℝ) + (a + b + c + d) - 1 = (n : ℝ) + a + b + c + d - 1 by ring] at htop
  exact div_ne_zero (mul_ne_zero (pow_ne_zero n (by norm_num)) htop)
    (wilsonNormSq_den_pos ha hb hc hd n).ne'

/-- Exact degree of `normalizedWilsonPoly a b c d n` for `a, b, c, d > 0`. -/
theorem degree_normalizedWilsonPoly {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    (normalizedWilsonPoly a b c d n).degree = (n : WithBot ℕ) :=
  le_antisymm (degree_normalizedWilsonPoly_le a b c d n)
    (le_degree_of_ne_zero (coeff_normalizedWilsonPoly_self_ne_zero ha hb hc hd n))

/-- Exact natural degree of `normalizedWilsonPoly a b c d n` for `a, b, c, d > 0`. -/
theorem natDegree_normalizedWilsonPoly {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    (normalizedWilsonPoly a b c d n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_normalizedWilsonPoly ha hb hc hd n)

/-- Exact leading coefficient of `normalizedWilsonPoly a b c d n` for `a, b, c, d > 0`. -/
theorem leadingCoeff_normalizedWilsonPoly {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    (normalizedWilsonPoly a b c d n).leadingCoeff =
      (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval ((n : ℝ) + a + b + c + d - 1) /
        ((ascPochhammer ℝ n).eval (a + b) * (ascPochhammer ℝ n).eval (a + c) *
          (ascPochhammer ℝ n).eval (a + d)) := by
  rw [leadingCoeff, natDegree_normalizedWilsonPoly ha hb hc hd n, coeff_normalizedWilsonPoly_self]

/-- Exact degree of `wilsonPoly a b c d n` for `a, b, c, d > 0`. -/
theorem degree_wilsonPoly {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    (wilsonPoly a b c d n).degree = (n : WithBot ℕ) := by
  rw [wilsonPoly_def, degree_C_mul (wilsonNormSq_den_pos ha hb hc hd n).ne',
    degree_normalizedWilsonPoly ha hb hc hd n]

/-- Exact natural degree of `wilsonPoly a b c d n` for `a, b, c, d > 0`. -/
theorem natDegree_wilsonPoly {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    (wilsonPoly a b c d n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_wilsonPoly ha hb hc hd n)

/-- Every polynomial `q : ℝ[X]` of degree `≤ n` expands as an `ℝ`-linear combination of the
normalized Wilson polynomials `normalizedWilsonPoly a b c d k` for `0 ≤ k ≤ n`. -/
theorem exists_sum_normalizedWilsonPoly_of_degree_le {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {n : ℕ} {q : ℝ[X]}
    (hq : q.degree ≤ (n : WithBot ℕ)) :
    ∃ coeff : ℕ → ℝ,
      q = ∑ k ∈ range (n + 1), C (coeff k) * normalizedWilsonPoly a b c d k :=
  exists_poly_sum_of_degree_eq (degree_normalizedWilsonPoly ha hb hc hd) (n + 1) q
    (hq.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)))

/-- Terminating `₄F₃(1)` hypergeometric representation of `normalizedWilsonPoly` over `ℂ`. -/
theorem eval_normalizedWilsonPoly_eq_terminating4F3One (a b c d x : ℝ) (n : ℕ) :
    (((normalizedWilsonPoly a b c d n).eval (x ^ 2) : ℝ) : ℂ) =
      Hypergeometric.terminating4F3One n ((n : ℂ) + a + b + c + d - 1)
        ((a : ℂ) + Complex.I * (x : ℂ)) ((a : ℂ) - Complex.I * (x : ℂ))
        ((a : ℂ) + b) ((a : ℂ) + c) ((a : ℂ) + d) := by
  rw [normalizedWilsonPoly_def, eval_finsetSum, Complex.ofReal_sum,
    Hypergeometric.terminating4F3One_def, Hypergeometric.terminatingGeneralized_def]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [eval_mul, eval_C, Complex.ofReal_mul, eval_wilsonBasisPoly_sq_complex,
    Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one, Complex.ofReal_div, Complex.ofReal_mul,
    map_ascPochhammer_ofReal, Complex.ofReal_neg, Complex.ofReal_natCast, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_one]
  rw [show (a : ℂ) + (x : ℂ) * Complex.I = (a : ℂ) + Complex.I * (x : ℂ) by ring,
    show (a : ℂ) - (x : ℂ) * Complex.I = (a : ℂ) - Complex.I * (x : ℂ) by ring]; ring

end WilsonPoly

/-! ### Section 3: Orthogonality and Exact Squared Norms -/

section Orthogonality

/-- Exact squared `L²`-norm of `normalizedWilsonPoly` against `wilsonWeight` on `(0, ∞)`. -/
noncomputable def wilsonNormSq (a b c d : ℝ) (n : ℕ) : ℝ :=
  (n ! : ℝ) * (ascPochhammer ℝ n).eval ((n : ℝ) + a + b + c + d - 1) *
    (ascPochhammer ℝ n).eval (b + c) * (ascPochhammer ℝ n).eval (b + d) *
    (ascPochhammer ℝ n).eval (c + d) /
    ((ascPochhammer ℝ n).eval (a + b) * (ascPochhammer ℝ n).eval (a + c) *
      (ascPochhammer ℝ n).eval (a + d) * (ascPochhammer ℝ (2 * n)).eval (a + b + c + d)) *
    (Real.Gamma (a + b) * Real.Gamma (a + c) * Real.Gamma (a + d) *
      Real.Gamma (b + c) * Real.Gamma (b + d) * Real.Gamma (c + d) /
      Real.Gamma (a + b + c + d))

/-- Definitional expansion of `Polynomial.wilsonNormSq`. -/
theorem wilsonNormSq_def (a b c d : ℝ) (n : ℕ) :
    wilsonNormSq a b c d n =
      (n ! : ℝ) * (ascPochhammer ℝ n).eval ((n : ℝ) + a + b + c + d - 1) *
        (ascPochhammer ℝ n).eval (b + c) * (ascPochhammer ℝ n).eval (b + d) *
        (ascPochhammer ℝ n).eval (c + d) /
        ((ascPochhammer ℝ n).eval (a + b) * (ascPochhammer ℝ n).eval (a + c) *
          (ascPochhammer ℝ n).eval (a + d) * (ascPochhammer ℝ (2 * n)).eval (a + b + c + d)) *
        (Real.Gamma (a + b) * Real.Gamma (a + c) * Real.Gamma (a + d) *
          Real.Gamma (b + c) * Real.Gamma (b + d) * Real.Gamma (c + d) /
          Real.Gamma (a + b + c + d)) := by rfl

/-- At `n = 0`, `wilsonNormSq` reduces to the Wilson beta integral formula. -/
theorem wilsonNormSq_zero (a b c d : ℝ) :
    wilsonNormSq a b c d 0 =
      Real.Gamma (a + b) * Real.Gamma (a + c) * Real.Gamma (a + d) *
        Real.Gamma (b + c) * Real.Gamma (b + d) * Real.Gamma (c + d) /
        Real.Gamma (a + b + c + d) := by simp [wilsonNormSq_def]

/-- Strict positivity of `wilsonNormSq a b c d n` for `a, b, c, d > 0` and `n : ℕ`. -/
theorem wilsonNormSq_pos {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    0 < wilsonNormSq a b c d n := by
  rw [wilsonNormSq_def]
  have : 0 < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have : 0 < (ascPochhammer ℝ n).eval ((n : ℝ) + a + b + c + d - 1) := by
    have h := ascPochhammer_eval_top_pos (by linarith : 0 < a + b + c + d) n
    rwa [show (n : ℝ) + (a + b + c + d) - 1 = (n : ℝ) + a + b + c + d - 1 by ring] at h
  have := ascPochhammer_eval_pos (by linarith : 0 < b + c) n
  have := ascPochhammer_eval_pos (by linarith : 0 < b + d) n
  have := ascPochhammer_eval_pos (by linarith : 0 < c + d) n
  have := ascPochhammer_eval_pos (by linarith : 0 < a + b) n
  have := ascPochhammer_eval_pos (by linarith : 0 < a + c) n
  have := ascPochhammer_eval_pos (by linarith : 0 < a + d) n
  have := ascPochhammer_eval_pos (by linarith : 0 < a + b + c + d) (2 * n)
  have := wilsonGamma_pos ha hb hc hd
  positivity

/-- Gamma-function representation of `wilsonNormSq a b c d n` for `a, b, c, d > 0`. -/
theorem wilsonNormSq_eq_gamma {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    wilsonNormSq a b c d n =
      (n ! : ℝ) * (ascPochhammer ℝ n).eval ((n : ℝ) + a + b + c + d - 1) *
        Real.Gamma (n + a + b) * Real.Gamma (n + a + c) * Real.Gamma (n + a + d) *
        Real.Gamma (n + b + c) * Real.Gamma (n + b + d) * Real.Gamma (n + c + d) /
        (((ascPochhammer ℝ n).eval (a + b) * (ascPochhammer ℝ n).eval (a + c) *
          (ascPochhammer ℝ n).eval (a + d)) ^ 2 * Real.Gamma (2 * n + a + b + c + d)) := by
  have hGa : ∀ {u : ℝ}, 0 < u →
      Real.Gamma ((n : ℝ) + u) = Real.Gamma u * (ascPochhammer ℝ n).eval u := fun hu ↦ by
    rw [add_comm]; exact real_Gamma_add_nat hu n
  have hS : Real.Gamma (2 * n + a + b + c + d) =
      Real.Gamma (a + b + c + d) * (ascPochhammer ℝ (2 * n)).eval (a + b + c + d) := by
    rw [show (2 : ℝ) * n + a + b + c + d = (a + b + c + d) + ((2 * n : ℕ) : ℝ) by
      push_cast; ring]
    exact real_Gamma_add_nat (by linarith) (2 * n)
  have hden := (wilsonNormSq_den_pos ha hb hc hd n).ne'
  have h9 := (ascPochhammer_eval_pos (by linarith : 0 < a + b + c + d) (2 * n)).ne'
  have hG := (Real.Gamma_pos_of_pos (by linarith : 0 < a + b + c + d)).ne'
  rw [wilsonNormSq_def, show (n : ℝ) + a + b = n + (a + b) by ring, hGa (by linarith),
    show (n : ℝ) + a + c = n + (a + c) by ring, hGa (by linarith),
    show (n : ℝ) + a + d = n + (a + d) by ring, hGa (by linarith),
    show (n : ℝ) + b + c = n + (b + c) by ring, hGa (by linarith),
    show (n : ℝ) + b + d = n + (b + d) by ring, hGa (by linarith),
    show (n : ℝ) + c + d = n + (c + d) by ring, hGa (by linarith), hS]
  field_simp [hden, h9, hG]

private lemma ascPochhammer_top_succ (S : ℝ) (n : ℕ) :
    ((n : ℝ) + S - 1) * (ascPochhammer ℝ (n + 1)).eval ((n : ℝ) + S) =
      (2 * (n : ℝ) + S - 1) * (2 * (n : ℝ) + S) *
        (ascPochhammer ℝ n).eval ((n : ℝ) + S - 1) := by
  have h := TauCeti.ascPochhammer_succ_eval_left (R := ℝ) (n + 1) ((n : ℝ) + S - 1)
  rw [show (n : ℝ) + S - 1 + 1 = (n : ℝ) + S by ring] at h
  rw [← h, ascPochhammer_succ_eval, ascPochhammer_succ_eval]; push_cast; ring

/-- Consecutive squared-norm ratio `wilsonNormSq 1 / wilsonNormSq 0`. -/
theorem wilsonNormSq_one_div_zero {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    wilsonNormSq a b c d 1 / wilsonNormSq a b c d 0 =
      (b + c) * (b + d) * (c + d) /
        ((a + b) * (a + c) * (a + d) * (a + b + c + d + 1)) := by
  have h2 : (ascPochhammer ℝ (2 * 1)).eval (a + b + c + d) =
      (a + b + c + d) * (a + b + c + d + 1) := by
    rw [mul_one, ascPochhammer_succ_eval, ascPochhammer_one, eval_X, Nat.cast_one]
  rw [wilsonNormSq_def, wilsonNormSq_zero,
    mul_div_cancel_right₀ _ (wilsonGamma_pos ha hb hc hd).ne', h2]
  simp only [Nat.factorial_one, Nat.cast_one, ascPochhammer_one, eval_X, one_mul]
  rw [show (1 : ℝ) + a + b + c + d - 1 = a + b + c + d by ring]
  have h1 : a + b + c + d ≠ 0 := by linarith
  have h2 : a + b + c + d + 1 ≠ 0 := by linarith
  have h3 : a + b ≠ 0 := by linarith
  have h4 : a + c ≠ 0 := by linarith
  have h5 : a + d ≠ 0 := by linarith
  field_simp [h1, h2, h3, h4, h5]

/-- Consecutive squared-norm ratio `wilsonNormSq (n + 1) / wilsonNormSq n` for `1 ≤ n`. -/
theorem wilsonNormSq_succ_div {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) :
    wilsonNormSq a b c d (n + 1) / wilsonNormSq a b c d n =
      ((n + 1 : ℝ) * (2 * n + a + b + c + d - 1) * (n + b + c) * (n + b + d) * (n + c + d)) /
        ((n + a + b + c + d - 1) * (n + a + b) * (n + a + c) * (n + a + d) *
          (2 * n + a + b + c + d + 1)) := by
  set S : ℝ := a + b + c + d
  have hS : 0 < S := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have htop_eq : (ascPochhammer ℝ (n + 1)).eval ((n : ℝ) + S) =
      (2 * (n : ℝ) + S - 1) * (2 * (n : ℝ) + S) *
        (ascPochhammer ℝ n).eval ((n : ℝ) + S - 1) / ((n : ℝ) + S - 1) :=
    eq_div_of_mul_eq (by linarith) (by rw [mul_comm]; exact ascPochhammer_top_succ S n)
  have h2n : (ascPochhammer ℝ (2 * (n + 1))).eval S =
      (ascPochhammer ℝ (2 * n)).eval S * (2 * n + S) * (2 * n + S + 1) := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval]; push_cast; ring
  have hfac : (((n + 1)! : ℕ) : ℝ) = (n + 1 : ℝ) * (n ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hS1 : (((n + 1 : ℕ) : ℝ) + a + b + c + d - 1) = (n : ℝ) + S := by
    push_cast; dsimp only [S]; ring
  rw [wilsonNormSq_def, wilsonNormSq_def, mul_div_mul_right _ _ (wilsonGamma_pos ha hb hc hd).ne',
    hS1, show ((n : ℝ) + a + b + c + d - 1) = (n : ℝ) + S - 1 by dsimp only [S]; ring,
    show 2 * (n : ℝ) + a + b + c + d - 1 = 2 * (n : ℝ) + S - 1 by dsimp only [S]; ring,
    show 2 * (n : ℝ) + a + b + c + d + 1 = 2 * (n : ℝ) + S + 1 by dsimp only [S]; ring,
    show a + b + c + d = S from rfl, hfac, h2n, htop_eq,
    ascPochhammer_succ_eval n (b + c), ascPochhammer_succ_eval n (b + d),
    ascPochhammer_succ_eval n (c + d), ascPochhammer_succ_eval n (a + b),
    ascPochhammer_succ_eval n (a + c), ascPochhammer_succ_eval n (a + d),
    show b + c + (n : ℝ) = n + b + c by ring, show b + d + (n : ℝ) = n + b + d by ring,
    show c + d + (n : ℝ) = n + c + d by ring, show a + b + (n : ℝ) = n + a + b by ring,
    show a + c + (n : ℝ) = n + a + c by ring, show a + d + (n : ℝ) = n + a + d by ring]
  have hp1 : (n : ℝ) + S - 1 ≠ 0 := by linarith
  have hp2 : 2 * (n : ℝ) + S ≠ 0 := by linarith
  have hp3 : 2 * (n : ℝ) + S + 1 ≠ 0 := by linarith
  have hp4 : (n : ℝ) + a + b ≠ 0 := by linarith
  have hp5 : (n : ℝ) + a + c ≠ 0 := by linarith
  have hp6 : (n : ℝ) + a + d ≠ 0 := by linarith
  have hq1 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hq2 := (ascPochhammer_eval_top_pos hS n).ne'
  have hq3 := (ascPochhammer_eval_pos (by linarith : 0 < b + c) n).ne'
  have hq4 := (ascPochhammer_eval_pos (by linarith : 0 < b + d) n).ne'
  have hq5 := (ascPochhammer_eval_pos (by linarith : 0 < c + d) n).ne'
  have hq6 := (ascPochhammer_eval_pos (by linarith : 0 < a + b) n).ne'
  have hq7 := (ascPochhammer_eval_pos (by linarith : 0 < a + c) n).ne'
  have hq8 := (ascPochhammer_eval_pos (by linarith : 0 < a + d) n).ne'
  have hq9 := (ascPochhammer_eval_pos hS (2 * n)).ne'
  field_simp [hp1, hp2, hp3, hp4, hp5, hp6, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9]

/-- For `a, b, c, d > 0` and any `p : ℝ[X]`, `x ↦ p.eval (x ^ 2) * wilsonWeight a b c d x`
is integrable on `ℝ`. -/
theorem integrable_eval_sq_mul_wilsonWeight {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (p : ℝ[X]) :
    Integrable (fun x : ℝ ↦ p.eval (x ^ 2) * wilsonWeight a b c d x) volume := by
  have heq : (fun x : ℝ ↦ p.eval (x ^ 2) * wilsonWeight a b c d x) =
      fun x : ℝ ↦ ∑ k ∈ p.support, p.coeff k * (x ^ (2 * k) * wilsonWeight a b c d x) := by
    ext x; rw [eval_eq_sum, sum_def, sum_mul]
    exact sum_congr rfl fun k _ ↦ by rw [← pow_mul]; ring
  rw [heq]
  exact integrable_finsetSum p.support fun k _ ↦
    (integrable_pow_mul_wilsonWeight ha hb hc hd (2 * k)).const_mul (p.coeff k)

private lemma integrableOn_Ioi_mul_eval_sq {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (p q : ℝ[X]) :
    IntegrableOn (fun x : ℝ ↦ p.eval (x ^ 2) * q.eval (x ^ 2) * wilsonWeight a b c d x)
      (Set.Ioi 0) volume :=
  ((integrable_eval_sq_mul_wilsonWeight ha hb hc hd (p * q)).integrableOn).congr
    (ae_of_all _ fun x ↦ by simp [eval_mul])

private lemma integral_Ioi_normalizedWilsonPoly_mul_wilsonBasisPoly {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n k : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
      (normalizedWilsonPoly a b c d n).eval (x ^ 2) * (wilsonBasisPoly b k).eval (x ^ 2) *
        wilsonWeight a b c d x =
      ((ascPochhammer ℝ n).eval (c + d) * (ascPochhammer ℝ n).eval (-(k : ℝ)) *
          (ascPochhammer ℝ k).eval (b + c) * (ascPochhammer ℝ k).eval (b + d) *
          (ascPochhammer ℝ k).eval (a + b)) /
        ((ascPochhammer ℝ n).eval (a + b) * (ascPochhammer ℝ k).eval (a + b + c + d) *
          (ascPochhammer ℝ n).eval (a + b + c + d + k)) *
        ∫ x in Set.Ioi (0 : ℝ), wilsonWeight a b c d x := by
  set S : ℝ := a + b + c + d
  have hS : 0 < S := by linarith
  have hbk : 0 < b + (k : ℝ) := by positivity
  let coeff_j : ℕ → ℝ := fun j ↦
    ((ascPochhammer ℝ j).eval (-(n : ℝ)) * (ascPochhammer ℝ j).eval ((n : ℝ) + S - 1)) /
      ((j ! : ℝ) * (ascPochhammer ℝ j).eval (a + b) *
        (ascPochhammer ℝ j).eval (a + c) * (ascPochhammer ℝ j).eval (a + d))
  have hexpand : (fun x : ℝ ↦ (normalizedWilsonPoly a b c d n).eval (x ^ 2) *
        (wilsonBasisPoly b k).eval (x ^ 2) * wilsonWeight a b c d x) =
      fun x : ℝ ↦ ∑ j ∈ range (n + 1), coeff_j j * wilsonWeight (a + j) (b + k) c d x := by
    ext x; rw [normalizedWilsonPoly_def, eval_finsetSum, sum_mul, sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [eval_mul, eval_C, wilsonWeight_add_nat_a ha, wilsonWeight_add_nat_b a hb]
    dsimp only [coeff_j, S]; ring_nf
  rw [hexpand, integral_finsetSum _ fun j _ ↦
    (integrableOn_Ioi_wilsonWeight (by positivity) hbk hc hd).const_mul (coeff_j j)]
  have hIb : ∫ x in Set.Ioi (0 : ℝ), wilsonWeight a (b + k) c d x =
      ((ascPochhammer ℝ k).eval (a + b) * (ascPochhammer ℝ k).eval (b + c) *
        (ascPochhammer ℝ k).eval (b + d) / (ascPochhammer ℝ k).eval S) *
        ∫ x in Set.Ioi (0 : ℝ), wilsonWeight a b c d x := by
    have h1 := integral_Ioi_wilsonWeight_shift_a hb ha hc hd k
    simp_rw [wilsonWeight_swap_ab] at h1; rwa [show b + a = a + b by ring] at h1
  have hterm : ∀ j ∈ range (n + 1),
      ∫ x in Set.Ioi (0 : ℝ), coeff_j j * wilsonWeight (a + j) (b + k) c d x =
        Hypergeometric.generalizedCoeff ![-(n : ℝ), (n : ℝ) + S - 1, a + b + k]
          ![a + b, S + k] 1 j *
          ∫ x in Set.Ioi (0 : ℝ), wilsonWeight a (b + k) c d x := fun j _ ↦ by
    rw [integral_const_mul, integral_Ioi_wilsonWeight_shift_a ha hbk hc hd j, ← mul_assoc]
    congr 1
    rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one]
    dsimp only [coeff_j]
    rw [show a + (b + (k : ℝ)) = a + b + k by ring,
      show a + b + (k : ℝ) + c + d = S + k by dsimp only [S]; ring]
    have h1 := (ascPochhammer_eval_pos (by linarith : 0 < a + c) j).ne'
    have h2 := (ascPochhammer_eval_pos (by linarith : 0 < a + d) j).ne'
    have h3 := (ascPochhammer_eval_pos (by linarith : 0 < a + b) j).ne'
    have h4 := (ascPochhammer_eval_pos (by positivity : 0 < S + k) j).ne'
    have h5 : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [h1, h2, h3, h4, h5]
  rw [sum_congr rfl hterm, ← sum_mul]
  have hE := (ascPochhammer_eval_pos (by linarith : 0 < a + b) n).ne'
  have hEAB_eq : (a + b) - ((n : ℝ) + S - 1) - (a + b + k) = 1 - (S + k) - n := by ring
  have hrefl : ∀ x : ℝ,
      (ascPochhammer ℝ n).eval (1 - x - n) = (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval x :=
    fun x ↦ by simpa using TauCeti.ascPochhammer_eval_one_sub_sub_add x n 0
  have hEAB : (ascPochhammer ℝ n).eval ((a + b) - ((n : ℝ) + S - 1) - (a + b + k)) ≠ 0 := by
    rw [hEAB_eq, hrefl]
    exact mul_ne_zero (pow_ne_zero n (by norm_num))
      (ascPochhammer_eval_pos (by positivity : 0 < S + k) n).ne'
  have hps := Hypergeometric.terminatingGeneralized_pfaffSaalschutz
    (K := ℝ) n ((n : ℝ) + S - 1) (a + b + k) (a + b) hE hEAB
  rw [Hypergeometric.terminatingGeneralized_def,
    show 1 + ((n : ℝ) + S - 1) + (a + b + k) - (a + b) - n = S + k by ring] at hps
  rw [hps, hIb, ← mul_assoc]; congr 1
  rw [hEAB_eq, show (a + b) - ((n : ℝ) + S - 1) = 1 - (c + d) - n by dsimp only [S]; ring,
    show (a + b) - (a + b + k) = -(k : ℝ) by ring, hrefl, hrefl]
  have hsign : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hSk_n := (ascPochhammer_eval_pos (by positivity : 0 < S + k) n).ne'
  have hSk_k := (ascPochhammer_eval_pos hS k).ne'
  field_simp [hsign, hE, hSk_n, hSk_k]

/-- Orthogonality of `normalizedWilsonPoly a b c d n` against `wilsonBasisPoly b k` for `k < n`. -/
theorem integral_Ioi_normalizedWilsonPoly_mul_wilsonBasisPoly_of_lt {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {n k : ℕ} (hk : k < n) :
    ∫ x in Set.Ioi (0 : ℝ),
      (normalizedWilsonPoly a b c d n).eval (x ^ 2) * (wilsonBasisPoly b k).eval (x ^ 2) *
        wilsonWeight a b c d x = 0 := by
  rw [integral_Ioi_normalizedWilsonPoly_mul_wilsonBasisPoly ha hb hc hd n k,
    ascPochhammer_eval_neg_natCast_of_lt hk]; simp

/-- Diagonal pairing of `normalizedWilsonPoly a b c d n` against `wilsonBasisPoly b n`. -/
theorem integral_Ioi_normalizedWilsonPoly_mul_wilsonBasisPoly_self {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
      (normalizedWilsonPoly a b c d n).eval (x ^ 2) * (wilsonBasisPoly b n).eval (x ^ 2) *
        wilsonWeight a b c d x =
      ((-1 : ℝ) ^ n * (n ! : ℝ) * (ascPochhammer ℝ n).eval (b + c) *
          (ascPochhammer ℝ n).eval (b + d) * (ascPochhammer ℝ n).eval (c + d) /
        (ascPochhammer ℝ (2 * n)).eval (a + b + c + d)) *
        ∫ x in Set.Ioi (0 : ℝ), wilsonWeight a b c d x := by
  rw [integral_Ioi_normalizedWilsonPoly_mul_wilsonBasisPoly ha hb hc hd n n]; congr 1
  have h2n : (ascPochhammer ℝ (2 * n)).eval (a + b + c + d) =
      (ascPochhammer ℝ n).eval (a + b + c + d) *
        (ascPochhammer ℝ n).eval (a + b + c + d + n) := by
    rw [two_mul, TauCeti.ascPochhammer_add_eval]
  have hab := (ascPochhammer_eval_pos (by linarith : 0 < a + b) n).ne'
  have hS1 := (ascPochhammer_eval_pos (by linarith : 0 < a + b + c + d) n).ne'
  have hS2 := (ascPochhammer_eval_pos (by positivity : 0 < a + b + c + d + n) n).ne'
  rw [ascPochhammer_eval_neg_self, h2n]; field_simp [hab, hS1, hS2]

/-- Orthogonality of `normalizedWilsonPoly a b c d n` against every `q` of degree `< n`. -/
theorem integral_Ioi_normalizedWilsonPoly_mul_of_degree_lt {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {n : ℕ} {q : ℝ[X]}
    (hq : q.degree < (n : WithBot ℕ)) :
    ∫ x in Set.Ioi (0 : ℝ),
      (normalizedWilsonPoly a b c d n).eval (x ^ 2) * q.eval (x ^ 2) *
        wilsonWeight a b c d x = 0 := by
  obtain ⟨c_coeff, rfl⟩ := exists_poly_sum_of_degree_eq (degree_wilsonBasisPoly b) n q hq
  have hexpand : (fun x : ℝ ↦ (normalizedWilsonPoly a b c d n).eval (x ^ 2) *
        (∑ k ∈ range n, C (c_coeff k) * wilsonBasisPoly b k).eval (x ^ 2) *
        wilsonWeight a b c d x) =
      fun x : ℝ ↦ ∑ k ∈ range n, c_coeff k *
        ((normalizedWilsonPoly a b c d n).eval (x ^ 2) * (wilsonBasisPoly b k).eval (x ^ 2) *
          wilsonWeight a b c d x) := by
    ext x; rw [eval_finsetSum, mul_sum, sum_mul]
    exact sum_congr rfl fun k _ ↦ by rw [eval_mul, eval_C]; ring
  rw [hexpand, integral_finsetSum _ fun k _ ↦
    (integrableOn_Ioi_mul_eval_sq ha hb hc hd _ _).const_mul (c_coeff k)]
  refine sum_eq_zero fun k hk ↦ ?_
  rw [integral_const_mul, integral_Ioi_normalizedWilsonPoly_mul_wilsonBasisPoly_of_lt
    ha hb hc hd (mem_range.mp hk), mul_zero]

/-- Orthogonality of distinct normalized Wilson polynomials (`m ≠ n`) on `(0, ∞)`. -/
theorem integral_Ioi_normalizedWilsonPoly_mul_of_ne {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in Set.Ioi (0 : ℝ),
      (normalizedWilsonPoly a b c d m).eval (x ^ 2) *
        (normalizedWilsonPoly a b c d n).eval (x ^ 2) * wilsonWeight a b c d x = 0 := by
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hdeg := (degree_normalizedWilsonPoly_le a b c d m).trans_lt (WithBot.coe_lt_coe.mpr hlt)
    rw [show (fun x : ℝ ↦ (normalizedWilsonPoly a b c d m).eval (x ^ 2) *
        (normalizedWilsonPoly a b c d n).eval (x ^ 2) * wilsonWeight a b c d x) =
        fun x : ℝ ↦ (normalizedWilsonPoly a b c d n).eval (x ^ 2) *
          (normalizedWilsonPoly a b c d m).eval (x ^ 2) * wilsonWeight a b c d x by ext x; ring]
    exact integral_Ioi_normalizedWilsonPoly_mul_of_degree_lt ha hb hc hd hdeg
  · exact integral_Ioi_normalizedWilsonPoly_mul_of_degree_lt ha hb hc hd
      ((degree_normalizedWilsonPoly_le a b c d n).trans_lt (WithBot.coe_lt_coe.mpr hgt))

/-- Exact squared `L²`-norm of `normalizedWilsonPoly a b c d n` on `(0, ∞)`. -/
theorem integral_Ioi_normalizedWilsonPoly_sq {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
      (normalizedWilsonPoly a b c d n).eval (x ^ 2) *
        (normalizedWilsonPoly a b c d n).eval (x ^ 2) * wilsonWeight a b c d x =
      wilsonNormSq a b c d n := by
  let cₙ : ℝ := (normalizedWilsonPoly a b c d n).coeff n
  let r : ℝ[X] := normalizedWilsonPoly a b c d n - C cₙ * wilsonBasisPoly b n
  have hr_deg : r.degree < (n : WithBot ℕ) :=
    degree_lt_of_coeff_eq_zero ((degree_sub_le _ _).trans (max_le
      (degree_normalizedWilsonPoly_le a b c d n)
      ((degree_C_mul_le' _ _).trans (le_of_eq (degree_wilsonBasisPoly b n))))) <| by
      rw [show r = normalizedWilsonPoly a b c d n - C cₙ * wilsonBasisPoly b n from rfl,
        coeff_sub, coeff_C_mul, coeff_wilsonBasisPoly_self, mul_one, sub_self]
  have hsplit : (fun x : ℝ ↦ (normalizedWilsonPoly a b c d n).eval (x ^ 2) *
        (normalizedWilsonPoly a b c d n).eval (x ^ 2) * wilsonWeight a b c d x) =
      fun x : ℝ ↦ (normalizedWilsonPoly a b c d n).eval (x ^ 2) * r.eval (x ^ 2) *
        wilsonWeight a b c d x + cₙ * ((normalizedWilsonPoly a b c d n).eval (x ^ 2) *
          (wilsonBasisPoly b n).eval (x ^ 2) * wilsonWeight a b c d x) := by
    ext x; simp only [r, eval_sub, eval_mul, eval_C]; ring
  rw [hsplit, integral_add (integrableOn_Ioi_mul_eval_sq ha hb hc hd _ _)
      ((integrableOn_Ioi_mul_eval_sq ha hb hc hd _ _).const_mul cₙ),
    integral_Ioi_normalizedWilsonPoly_mul_of_degree_lt ha hb hc hd hr_deg, zero_add,
    integral_const_mul, integral_Ioi_normalizedWilsonPoly_mul_wilsonBasisPoly_self ha hb hc hd n,
    integral_Ioi_wilsonWeight ha hb hc hd, ← mul_assoc, wilsonNormSq_def]
  congr 1; dsimp only [cₙ]; rw [coeff_normalizedWilsonPoly_self]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
  have h1 := (ascPochhammer_eval_pos (by linarith : 0 < a + b) n).ne'
  have h2 := (ascPochhammer_eval_pos (by linarith : 0 < a + c) n).ne'
  have h3 := (ascPochhammer_eval_pos (by linarith : 0 < a + d) n).ne'
  have h4 := (ascPochhammer_eval_pos (by linarith : 0 < a + b + c + d) (2 * n)).ne'
  rw [show (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval ((n : ℝ) + a + b + c + d - 1) /
      ((ascPochhammer ℝ n).eval (a + b) * (ascPochhammer ℝ n).eval (a + c) *
        (ascPochhammer ℝ n).eval (a + d)) *
      ((-1 : ℝ) ^ n * (n ! : ℝ) * (ascPochhammer ℝ n).eval (b + c) *
        (ascPochhammer ℝ n).eval (b + d) * (ascPochhammer ℝ n).eval (c + d) /
        (ascPochhammer ℝ (2 * n)).eval (a + b + c + d)) =
      ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (n ! : ℝ) *
        (ascPochhammer ℝ n).eval ((n : ℝ) + a + b + c + d - 1) *
        (ascPochhammer ℝ n).eval (b + c) * (ascPochhammer ℝ n).eval (b + d) *
        (ascPochhammer ℝ n).eval (c + d) /
        ((ascPochhammer ℝ n).eval (a + b) * (ascPochhammer ℝ n).eval (a + c) *
          (ascPochhammer ℝ n).eval (a + d) * (ascPochhammer ℝ (2 * n)).eval (a + b + c + d)) by
      field_simp [h1, h2, h3, h4], hsign, one_mul]

/-- Combined orthogonality and squared-norm relation for `normalizedWilsonPoly` on `(0, ∞)`. -/
theorem integral_Ioi_normalizedWilsonPoly_mul {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (m n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
      (normalizedWilsonPoly a b c d m).eval (x ^ 2) *
        (normalizedWilsonPoly a b c d n).eval (x ^ 2) * wilsonWeight a b c d x =
      if m = n then wilsonNormSq a b c d n else 0 := by
  split_ifs with h
  · subst h; exact integral_Ioi_normalizedWilsonPoly_sq ha hb hc hd m
  · exact integral_Ioi_normalizedWilsonPoly_mul_of_ne ha hb hc hd h

/-- Orthogonality of distinct standard Wilson polynomials (`m ≠ n`) on `(0, ∞)`. -/
theorem integral_Ioi_wilsonPoly_mul_of_ne {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in Set.Ioi (0 : ℝ),
      (wilsonPoly a b c d m).eval (x ^ 2) * (wilsonPoly a b c d n).eval (x ^ 2) *
        wilsonWeight a b c d x = 0 := by
  set pm := (ascPochhammer ℝ m).eval (a + b) * (ascPochhammer ℝ m).eval (a + c) *
    (ascPochhammer ℝ m).eval (a + d)
  set pn := (ascPochhammer ℝ n).eval (a + b) * (ascPochhammer ℝ n).eval (a + c) *
    (ascPochhammer ℝ n).eval (a + d)
  rw [show (fun x : ℝ ↦ (wilsonPoly a b c d m).eval (x ^ 2) *
        (wilsonPoly a b c d n).eval (x ^ 2) * wilsonWeight a b c d x) =
      fun x : ℝ ↦ (pm * pn) * ((normalizedWilsonPoly a b c d m).eval (x ^ 2) *
        (normalizedWilsonPoly a b c d n).eval (x ^ 2) * wilsonWeight a b c d x) by
        ext x; simp only [wilsonPoly_def, eval_mul, eval_C, pm, pn]; ring,
    integral_const_mul, integral_Ioi_normalizedWilsonPoly_mul_of_ne ha hb hc hd hmn, mul_zero]

/-- Exact squared `L²`-norm of `wilsonPoly a b c d n` on `(0, ∞)`. -/
theorem integral_Ioi_wilsonPoly_sq {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ),
      (wilsonPoly a b c d n).eval (x ^ 2) * (wilsonPoly a b c d n).eval (x ^ 2) *
        wilsonWeight a b c d x =
      (n ! : ℝ) * (ascPochhammer ℝ n).eval ((n : ℝ) + a + b + c + d - 1) *
        Real.Gamma (n + a + b) * Real.Gamma (n + a + c) * Real.Gamma (n + a + d) *
        Real.Gamma (n + b + c) * Real.Gamma (n + b + d) * Real.Gamma (n + c + d) /
        Real.Gamma (2 * n + a + b + c + d) := by
  set pn := (ascPochhammer ℝ n).eval (a + b) * (ascPochhammer ℝ n).eval (a + c) *
    (ascPochhammer ℝ n).eval (a + d)
  have hpn : pn ≠ 0 := (wilsonNormSq_den_pos ha hb hc hd n).ne'
  have hG : Real.Gamma (2 * n + a + b + c + d) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  rw [show (fun x : ℝ ↦ (wilsonPoly a b c d n).eval (x ^ 2) *
        (wilsonPoly a b c d n).eval (x ^ 2) * wilsonWeight a b c d x) =
      fun x : ℝ ↦ pn ^ 2 * ((normalizedWilsonPoly a b c d n).eval (x ^ 2) *
        (normalizedWilsonPoly a b c d n).eval (x ^ 2) * wilsonWeight a b c d x) by
        ext x; simp only [wilsonPoly_def, eval_mul, eval_C, pn]; ring,
    integral_const_mul, integral_Ioi_normalizedWilsonPoly_sq ha hb hc hd n,
    wilsonNormSq_eq_gamma ha hb hc hd n, show (ascPochhammer ℝ n).eval (a + b) *
      (ascPochhammer ℝ n).eval (a + c) * (ascPochhammer ℝ n).eval (a + d) = pn from rfl]
  field_simp [hpn, hG]

end Orthogonality

/-! ### Section 4: Three-Term Recurrence Relation -/

section Recurrence

/-- Upper three-term recurrence coefficient `A_n` of the normalized Wilson polynomials. -/
noncomputable def wilsonRecA (a b c d : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + a + b + c + d - 1) * ((n : ℝ) + a + b) *
    ((n : ℝ) + a + c) * ((n : ℝ) + a + d) /
    ((2 * (n : ℝ) + a + b + c + d - 1) * (2 * (n : ℝ) + a + b + c + d))

/-- Definitional expansion of `Polynomial.wilsonRecA`. -/
theorem wilsonRecA_def (a b c d : ℝ) (n : ℕ) :
    wilsonRecA a b c d n =
      ((n : ℝ) + a + b + c + d - 1) * ((n : ℝ) + a + b) *
        ((n : ℝ) + a + c) * ((n : ℝ) + a + d) /
        ((2 * (n : ℝ) + a + b + c + d - 1) * (2 * (n : ℝ) + a + b + c + d)) := by rfl

/-- Value of `wilsonRecA a b c d 0` whenever `a + b + c + d ≠ 1`. -/
theorem wilsonRecA_zero {a b c d : ℝ} (hS : a + b + c + d ≠ 1) :
    wilsonRecA a b c d 0 = (a + b) * (a + c) * (a + d) / (a + b + c + d) := by
  rw [wilsonRecA_def]; simp only [Nat.cast_zero, zero_add, mul_zero]
  rw [mul_assoc (a + b + c + d - 1), mul_assoc (a + b + c + d - 1),
    mul_div_mul_left _ _ (sub_ne_zero.mpr hS)]

/-- Strict positivity of `wilsonRecA a b c d n` for `a, b, c, d > 0` and `1 ≤ n`. -/
theorem wilsonRecA_pos {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) :
    0 < wilsonRecA a b c d n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [wilsonRecA_def]
  have : 0 < (n : ℝ) + a + b + c + d - 1 := by linarith
  have : 0 < (n : ℝ) + a + b := by linarith
  have : 0 < (n : ℝ) + a + c := by linarith
  have : 0 < (n : ℝ) + a + d := by linarith
  have : 0 < 2 * (n : ℝ) + a + b + c + d - 1 := by linarith
  have : 0 < 2 * (n : ℝ) + a + b + c + d := by linarith
  positivity

/-- Lower three-term recurrence coefficient `C_n` of the normalized Wilson polynomials. -/
noncomputable def wilsonRecC (a b c d : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) + b + c - 1) * ((n : ℝ) + b + d - 1) * ((n : ℝ) + c + d - 1) /
    ((2 * (n : ℝ) + a + b + c + d - 2) * (2 * (n : ℝ) + a + b + c + d - 1))

/-- Definitional expansion of `Polynomial.wilsonRecC`. -/
theorem wilsonRecC_def (a b c d : ℝ) (n : ℕ) :
    wilsonRecC a b c d n =
      (n : ℝ) * ((n : ℝ) + b + c - 1) * ((n : ℝ) + b + d - 1) * ((n : ℝ) + c + d - 1) /
        ((2 * (n : ℝ) + a + b + c + d - 2) * (2 * (n : ℝ) + a + b + c + d - 1)) := by rfl

/-- At `n = 0`, `wilsonRecC a b c d 0 = 0`. -/
@[simp]
theorem wilsonRecC_zero (a b c d : ℝ) : wilsonRecC a b c d 0 = 0 := by simp [wilsonRecC_def]

/-- Strict positivity of `wilsonRecC a b c d n` for `a, b, c, d > 0` and `1 ≤ n`. -/
theorem wilsonRecC_pos {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) :
    0 < wilsonRecC a b c d n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [wilsonRecC_def]
  have : 0 < (n : ℝ) := by linarith
  have : 0 < (n : ℝ) + b + c - 1 := by linarith
  have : 0 < (n : ℝ) + b + d - 1 := by linarith
  have : 0 < (n : ℝ) + c + d - 1 := by linarith
  have : 0 < 2 * (n : ℝ) + a + b + c + d - 2 := by linarith
  have : 0 < 2 * (n : ℝ) + a + b + c + d - 1 := by linarith
  positivity

/-- Pole-free `n = 0` three-term recurrence for `normalizedWilsonPoly`, valid for all
`a, b, c, d > 0` (including when `a + b + c + d = 1`). -/
theorem wilson_three_term_recurrence_zero {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    -(X + C (a ^ 2)) * normalizedWilsonPoly a b c d 0 =
      C ((a + b) * (a + c) * (a + d) / (a + b + c + d)) *
        (normalizedWilsonPoly a b c d 1 - normalizedWilsonPoly a b c d 0) := by
  rw [normalizedWilsonPoly_zero, normalizedWilsonPoly_one, mul_one, sub_sub_cancel_left,
    mul_neg, ← mul_assoc, ← map_mul]
  have h1 : a + b + c + d ≠ 0 := by linarith
  have h2 : a + b ≠ 0 := by linarith
  have h3 : a + c ≠ 0 := by linarith
  have h4 : a + d ≠ 0 := by linarith
  rw [show ((a + b) * (a + c) * (a + d) / (a + b + c + d)) *
      ((a + b + c + d) / ((a + b) * (a + c) * (a + d))) = 1 by field_simp [h1, h2, h3, h4],
    map_one, one_mul]

private lemma coeff_ratio_normalizedWilsonPoly_neg_succ {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) :
    -((normalizedWilsonPoly a b c d n).coeff n) =
      wilsonRecA a b c d n * (normalizedWilsonPoly a b c d (n + 1)).coeff (n + 1) := by
  set S : ℝ := a + b + c + d
  have hS : 0 < S := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hS1 : (((n + 1 : ℕ) : ℝ) + a + b + c + d - 1) = (n : ℝ) + S := by
    push_cast; dsimp only [S]; ring
  rw [coeff_normalizedWilsonPoly_self, coeff_normalizedWilsonPoly_self, wilsonRecA_def, hS1,
    ascPochhammer_succ_eval n (a + b), ascPochhammer_succ_eval n (a + c),
    ascPochhammer_succ_eval n (a + d), pow_succ]
  have h1 : (n : ℝ) + S - 1 ≠ 0 := by linarith
  have h2 : 2 * (n : ℝ) + S - 1 ≠ 0 := by linarith
  have h2' : (n : ℝ) * 2 + S - 1 ≠ 0 := by linarith
  have h3 : 2 * (n : ℝ) + S ≠ 0 := by linarith
  have h4 : (n : ℝ) + a + b ≠ 0 := by linarith
  have h5 : (n : ℝ) + a + c ≠ 0 := by linarith
  have h6 : (n : ℝ) + a + d ≠ 0 := by linarith
  have hp1 := (ascPochhammer_eval_pos (by linarith : 0 < a + b) n).ne'
  have hp2 := (ascPochhammer_eval_pos (by linarith : 0 < a + c) n).ne'
  have hp3 := (ascPochhammer_eval_pos (by linarith : 0 < a + d) n).ne'
  have htop_eq : (ascPochhammer ℝ (n + 1)).eval ((n : ℝ) + S) =
      (2 * (n : ℝ) + S - 1) * (2 * (n : ℝ) + S) *
        (ascPochhammer ℝ n).eval ((n : ℝ) + S - 1) / ((n : ℝ) + S - 1) :=
    eq_div_of_mul_eq h1 (by rw [mul_comm]; exact ascPochhammer_top_succ S n)
  rw [htop_eq, show a + b + (n : ℝ) = (n : ℝ) + a + b by ring,
    show a + c + (n : ℝ) = (n : ℝ) + a + c by ring,
    show a + d + (n : ℝ) = (n : ℝ) + a + d by ring,
    show (n : ℝ) + a + b + c + d - 1 = (n : ℝ) + S - 1 by dsimp only [S]; ring,
    show 2 * (n : ℝ) + a + b + c + d - 1 = 2 * (n : ℝ) + S - 1 by dsimp only [S]; ring,
    show 2 * (n : ℝ) + a + b + c + d = 2 * (n : ℝ) + S by dsimp only [S]; ring]
  field_simp [h1, h2, h2', h3, h4, h5, h6, hp1, hp2, hp3]

private lemma wilsonRecC_mul_normSq {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (m : ℕ) :
    wilsonRecC a b c d (m + 1) * wilsonNormSq a b c d m =
      -((normalizedWilsonPoly a b c d m).coeff m /
        (normalizedWilsonPoly a b c d (m + 1)).coeff (m + 1)) *
        wilsonNormSq a b c d (m + 1) := by
  have hm_norm : wilsonNormSq a b c d m ≠ 0 := (wilsonNormSq_pos ha hb hc hd m).ne'
  have hc_ne := coeff_normalizedWilsonPoly_self_ne_zero ha hb hc hd (m + 1)
  cases m with
  | zero =>
    have hnorm1 : wilsonNormSq a b c d 1 = ((b + c) * (b + d) * (c + d) /
        ((a + b) * (a + c) * (a + d) * (a + b + c + d + 1))) * wilsonNormSq a b c d 0 :=
      (div_eq_iff hm_norm).mp (wilsonNormSq_one_div_zero ha hb hc hd)
    rw [hnorm1, wilsonRecC_def, coeff_normalizedWilsonPoly_self, coeff_normalizedWilsonPoly_self]
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, pow_zero, pow_one, ascPochhammer_zero,
      ascPochhammer_one, eval_one, eval_X, one_mul, div_one, neg_one_mul]
    have hS : a + b + c + d ≠ 0 := by linarith
    have hS1 : a + b + c + d + 1 ≠ 0 := by linarith
    have hab : a + b ≠ 0 := by linarith
    have hac : a + c ≠ 0 := by linarith
    have had : a + d ≠ 0 := by linarith
    rw [show (1 : ℝ) + a + b + c + d - 1 = a + b + c + d by ring,
      show 2 * (1 : ℝ) + a + b + c + d - 2 = a + b + c + d by ring,
      show 2 * (1 : ℝ) + a + b + c + d - 1 = a + b + c + d + 1 by ring,
      show (1 : ℝ) + b + c - 1 = b + c by ring,
      show (1 : ℝ) + b + d - 1 = b + d by ring, show (1 : ℝ) + c + d - 1 = c + d by ring]
    field_simp [hS, hS1, hab, hac, had]
  | succ k =>
    have hge : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hA : -((normalizedWilsonPoly a b c d (k + 1)).coeff (k + 1) /
        (normalizedWilsonPoly a b c d (k + 2)).coeff (k + 2)) = wilsonRecA a b c d (k + 1) := by
      rw [← neg_div, coeff_ratio_normalizedWilsonPoly_neg_succ ha hb hc hd hge,
        mul_div_cancel_right₀ _ hc_ne]
    have hnorm2 := (div_eq_iff hm_norm).mp (wilsonNormSq_succ_div ha hb hc hd hge)
    rw [show (k + 1) + 1 = k + 2 from rfl] at hnorm2
    rw [hA, hnorm2, ← mul_assoc]; congr 1
    rw [wilsonRecC_def, wilsonRecA_def]
    have ht : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hge
    have hkcast : (((k + 1 + 1 : ℕ) : ℝ)) = ((k + 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hkcast]; generalize ((k + 1 : ℕ) : ℝ) = t at ht ⊢
    have h1 : t + a + b + c + d - 1 ≠ 0 := by linarith
    have h2 : t + a + b ≠ 0 := by linarith
    have h3 : t + a + c ≠ 0 := by linarith
    have h4 : t + a + d ≠ 0 := by linarith
    have h5 : 2 * t + a + b + c + d - 1 ≠ 0 := by linarith
    have h5' : t * 2 + a + b + c + d - 1 ≠ 0 := by linarith
    have h6 : 2 * t + a + b + c + d ≠ 0 := by linarith
    have h7 : 2 * t + a + b + c + d + 1 ≠ 0 := by linarith
    rw [show 2 * (t + 1) + a + b + c + d - 2 = 2 * t + a + b + c + d by ring,
      show 2 * (t + 1) + a + b + c + d - 1 = 2 * t + a + b + c + d + 1 by ring,
      show t + 1 + b + c - 1 = t + b + c by ring,
      show t + 1 + b + d - 1 = t + b + d by ring, show t + 1 + c + d - 1 = t + c + d by ring]
    field_simp [h1, h2, h3, h4, h5, h5', h6, h7]

private lemma degree_shift_sub_lt {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) (α : ℝ)
    (hα : -((normalizedWilsonPoly a b c d n).coeff n) =
      α * (normalizedWilsonPoly a b c d (n + 1)).coeff (n + 1)) :
    (-(X + C (a ^ 2)) * normalizedWilsonPoly a b c d n -
      C α * normalizedWilsonPoly a b c d (n + 1)).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
  refine degree_lt_of_coeff_eq_zero ((degree_sub_le _ _).trans (max_le ?_ ?_)) ?_
  · rw [neg_mul, degree_neg, degree_mul, degree_X_add_C,
      degree_normalizedWilsonPoly ha hb hc hd n]; norm_cast; omega
  · exact (degree_C_mul_le' _ _).trans (le_of_eq (degree_normalizedWilsonPoly ha hb hc hd (n + 1)))
  · have hP0 : (normalizedWilsonPoly a b c d n).coeff (n + 1) = 0 :=
      coeff_eq_zero_of_degree_lt ((degree_normalizedWilsonPoly_le a b c d n).trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)))
    rw [coeff_sub, neg_mul, coeff_neg, coeff_C_mul, add_mul, coeff_add, coeff_X_mul,
      coeff_C_mul, hP0, mul_zero, add_zero, hα, sub_self]

/-- **Three-term recurrence relation for normalized Wilson polynomials** for `a, b, c, d > 0`
and `1 ≤ n`. -/
theorem wilson_three_term_recurrence {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (n : ℕ) (hn : 1 ≤ n) :
    -(X + C (a ^ 2)) * normalizedWilsonPoly a b c d n =
      C (wilsonRecA a b c d n) * normalizedWilsonPoly a b c d (n + 1) -
      C (wilsonRecA a b c d n + wilsonRecC a b c d n) * normalizedWilsonPoly a b c d n +
      C (wilsonRecC a b c d n) * normalizedWilsonPoly a b c d (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  let A := wilsonRecA a b c d (m + 1)
  let C_c := wilsonRecC a b c d (m + 1)
  let P := normalizedWilsonPoly a b c d
  let R : ℝ[X] := -(X + C (a ^ 2)) * P (m + 1) - C A * P (m + 2) - C C_c * P m
  have hdiff_lt := degree_shift_sub_lt ha hb hc hd (m + 1) A
    (coeff_ratio_normalizedWilsonPoly_neg_succ ha hb hc hd (Nat.succ_le_succ (Nat.zero_le m)))
  have hR_le : R.degree ≤ ((m + 1 : ℕ) : WithBot ℕ) :=
    (degree_sub_le _ _).trans (max_le (withBot_le_of_lt_succ hdiff_lt)
      ((degree_C_mul_le' _ _).trans
        ((le_of_eq (degree_normalizedWilsonPoly ha hb hc hd m)).trans (by norm_cast; omega))))
  obtain ⟨β, hβ⟩ := exists_sum_normalizedWilsonPoly_of_degree_le ha hb hc hd hR_le
  have hβ_zero : ∀ k ∈ range (m + 1), β k = 0 := fun k hk ↦ by
    have hk_lt : k < m + 1 := mem_range.mp hk
    have hpair_R : ∫ x in Set.Ioi (0 : ℝ), R.eval (x ^ 2) * (P k).eval (x ^ 2) *
        wilsonWeight a b c d x = β k * wilsonNormSq a b c d k := by
      rw [show (fun x : ℝ ↦ R.eval (x ^ 2) * (P k).eval (x ^ 2) * wilsonWeight a b c d x) =
          fun x : ℝ ↦ ∑ j ∈ range (m + 2), β j *
            ((P j).eval (x ^ 2) * (P k).eval (x ^ 2) * wilsonWeight a b c d x) by
          ext x; rw [hβ, eval_finsetSum, sum_mul, sum_mul]
          exact sum_congr rfl fun j _ ↦ by simp [P, eval_mul, eval_C]; ring,
        integral_finsetSum _ fun j _ ↦
          (integrableOn_Ioi_mul_eval_sq ha hb hc hd _ _).const_mul (β j), sum_eq_single k]
      · rw [integral_const_mul, integral_Ioi_normalizedWilsonPoly_sq ha hb hc hd k]
      · intro j _ hjk
        rw [integral_const_mul, integral_Ioi_normalizedWilsonPoly_mul_of_ne ha hb hc hd hjk,
          mul_zero]
      · intro hk_not; exact absurd (mem_range.mpr (by omega)) hk_not
    have hpair_zero : ∫ x in Set.Ioi (0 : ℝ), R.eval (x ^ 2) * (P k).eval (x ^ 2) *
        wilsonWeight a b c d x = 0 := by
      have hint_a := integrableOn_Ioi_mul_eval_sq ha hb hc hd (P (m + 1)) (-(X + C (a ^ 2)) * P k)
      have hint_b := (integrableOn_Ioi_mul_eval_sq ha hb hc hd (P (m + 2)) (P k)).const_mul A
      have hint_c := (integrableOn_Ioi_mul_eval_sq ha hb hc hd (P m) (P k)).const_mul C_c
      rw [show (fun x : ℝ ↦ R.eval (x ^ 2) * (P k).eval (x ^ 2) * wilsonWeight a b c d x) =
          fun x : ℝ ↦ ((P (m + 1)).eval (x ^ 2) * (-(X + C (a ^ 2)) * P k).eval (x ^ 2) *
            wilsonWeight a b c d x - A * ((P (m + 2)).eval (x ^ 2) * (P k).eval (x ^ 2) *
            wilsonWeight a b c d x)) - C_c * ((P m).eval (x ^ 2) * (P k).eval (x ^ 2) *
            wilsonWeight a b c d x) by
          ext x; simp only [R, eval_sub, eval_mul, eval_neg, eval_add, eval_X, eval_C]; ring]
      have hsub1 := integral_sub (hint_a.sub hint_b) hint_c
      dsimp only [Pi.sub_apply] at hsub1
      rw [hsub1, integral_sub hint_a hint_b, integral_const_mul, integral_const_mul,
        integral_Ioi_normalizedWilsonPoly_mul_of_ne ha hb hc hd (by omega : m + 2 ≠ k),
        mul_zero, sub_zero]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk_lt) with hkm | hkm
      · have hdeg_lt : (-(X + C (a ^ 2)) * P k).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
          rw [neg_mul, degree_neg, degree_mul, degree_X_add_C,
            degree_normalizedWilsonPoly ha hb hc hd k]; norm_cast; omega
        rw [integral_Ioi_normalizedWilsonPoly_mul_of_degree_lt ha hb hc hd hdeg_lt,
          integral_Ioi_normalizedWilsonPoly_mul_of_ne ha hb hc hd (by omega : m ≠ k),
          mul_zero, sub_zero]
      · subst hkm
        rw [integral_Ioi_normalizedWilsonPoly_sq ha hb hc hd k]
        let α : ℝ := -((P k).coeff k / (P (k + 1)).coeff (k + 1))
        let rem : ℝ[X] := -(X + C (a ^ 2)) * P k - C α * P (k + 1)
        have hrem_deg : rem.degree < ((k + 1 : ℕ) : WithBot ℕ) :=
          degree_shift_sub_lt ha hb hc hd k α (by
            have hne := coeff_normalizedWilsonPoly_self_ne_zero ha hb hc hd (k + 1)
            dsimp only [α, P]; rw [neg_mul, div_mul_cancel₀ _ hne])
        have hrem_int :
            ∫ x in Set.Ioi (0 : ℝ), (P (k + 1)).eval (x ^ 2) *
                (-(X + C (a ^ 2)) * P k).eval (x ^ 2) * wilsonWeight a b c d x =
              ∫ x in Set.Ioi (0 : ℝ),
                ((P (k + 1)).eval (x ^ 2) * rem.eval (x ^ 2) * wilsonWeight a b c d x +
                  α * ((P (k + 1)).eval (x ^ 2) * (P (k + 1)).eval (x ^ 2) *
                    wilsonWeight a b c d x)) :=
          setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
            simp only [rem, eval_sub, eval_mul, eval_C]; ring
        rw [hrem_int,
          integral_add (integrableOn_Ioi_mul_eval_sq ha hb hc hd _ _)
            ((integrableOn_Ioi_mul_eval_sq ha hb hc hd _ _).const_mul α),
          integral_Ioi_normalizedWilsonPoly_mul_of_degree_lt ha hb hc hd hrem_deg, zero_add,
          integral_const_mul, integral_Ioi_normalizedWilsonPoly_sq ha hb hc hd (k + 1)]
        dsimp only [α, C_c, P]; rw [← wilsonRecC_mul_normSq ha hb hc hd k, sub_self]
    exact (mul_eq_zero.mp (hpair_R.symm.trans hpair_zero)).resolve_right
      (wilsonNormSq_pos ha hb hc hd k).ne'
  have hR_eq : R = C (β (m + 1)) * P (m + 1) := by
    rw [hβ, sum_range_succ, sum_eq_zero fun k hk ↦ by rw [hβ_zero k hk, map_zero, zero_mul],
      zero_add]
  have hβ_val : β (m + 1) = -(A + C_c) := by
    have hev := congrArg (eval (-(a ^ 2))) hR_eq
    simp only [R, P, eval_sub, eval_mul, eval_neg, eval_add, eval_X, eval_C,
      eval_normalizedWilsonPoly_neg_sq, neg_add_cancel, neg_zero, mul_one] at hev
    linarith
  rw [hβ_val, map_neg] at hR_eq; dsimp only [R, A, C_c, P] at hR_eq; linear_combination hR_eq

end Recurrence

/-! ### Section 5: Non-Vacuity Witnesses -/

section Witnesses

/-- Witness at `(1/2, 1/2, 1/2, 1/2)`, `n = 1`:
`\widetilde{W}_1(X; 1/2, 1/2, 1/2, 1/2) = 1 - 2 (X + 1/4)`. -/
theorem normalizedWilsonPoly_half_one_witness :
    normalizedWilsonPoly (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 =
      C 1 - C 2 * (X + C (1 / 4)) := by
  rw [normalizedWilsonPoly_one]; norm_num

/-- Squared-norm witness at `(1/2, 1/2, 1/2, 1/2)`, `n = 0`. -/
theorem wilsonNormSq_half_zero_witness :
    wilsonNormSq (1 / 2) (1 / 2) (1 / 2) (1 / 2) 0 = 1 := by
  rw [wilsonNormSq_zero]
  norm_num [Real.Gamma_one, show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]

/-- Squared-norm witness at `(1/2, 1/2, 1/2, 1/2)`, `n = 1`. -/
theorem wilsonNormSq_half_one_witness :
    wilsonNormSq (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 = 1 / 3 := by
  have h0 := wilsonNormSq_half_zero_witness
  have h1 := wilsonNormSq_one_div_zero (a := 1 / 2) (b := 1 / 2) (c := 1 / 2) (d := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [h0, div_one] at h1; norm_num at h1; exact h1

end Witnesses

end Polynomial
