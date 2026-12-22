module

public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import Mathlib.NumberTheory.Real.GoldenRatio

import PaperLib.Algebra.ContinuedFractions.Approximation
import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries

/-!
# Diophantine Approximation Coefficients and Optimality of Continued-Fraction Bounds

Develops the Diophantine approximation coefficient `Real.approxCoeff x q = q.den ^ 2 * |x - q|`
for `x : ℝ` and `q : ℚ`, bridges between `GenContFract.of x`, `Real.convergent`, and
`1`-indexed simple continued-fraction continuants `(cfNumSeqInt, cfDenSeq)`, and establishes
Legendre's theorem, Hurwitz's theorem, optimality of both constants (`1 / 2` and `1 / √5`),
and Borel's three-convergent theorem in approximation-coefficient form:

1. **Approximation coefficients (`Real.approxCoeff`)**: definition, nonnegativity, relational
   equivalences (`Real.approxCoeff_lt_iff`, `Real.approxCoeff_le_iff`), vanishing
   characterization, coprime integer-quotient evaluation, and bridges to
   `(GenContFract.cfNumSeqInt, GenContFract.cfDenSeq)` and `Real.convergent`.
2. **Irrational continued-fraction continuants**: exact identification of
   `(GenContFract.of x).nums`, `(GenContFract.of x).dens`, `(GenContFract.of x).convs`, and
   `x.convergent` with `cfNumSeqInt ⌊x⌋ (cfDigit (Int.fract x))` and
   `cfDenSeq (cfDigit (Int.fract x))`.
3. **Legendre's theorem and optimality of `1 / 2`**: `Real.approxCoeff x q < 1 / 2` forces `q` to
   be a convergent `(GenContFract.of x).convs n`, whereas for every `ε > 1 / 2` there exist
   irrational `x` and rational `q` with `Real.approxCoeff x q < ε` and `q` not a convergent.
4. **Hurwitz's theorem and optimality of `1 / √5`**: for every irrational `x`, infinitely many
   rationals satisfy `Real.approxCoeff x q < 1 / √5`, whereas for every `ε < 1 / √5` only
   finitely many rationals satisfy `Real.approxCoeff ((√5 - 1) / 2) q < ε`.
5. **Borel's three-convergent bridge**: at least one of any three consecutive convergents
   `n, n + 1, n + 2` satisfies `Real.approxCoeff v (v.convergent k) < 1 / √5`.
6. **Witnesses**: exact values and strict separations at `Real.goldenRatio`, `(√5 - 1) / 2`,
   `2 / 3`, and `1 / 2 - √2 / 10`.

## Main declarations

- `Real.approxCoeff`, `Real.approxCoeff_def`, `Real.approxCoeff_nonneg`,
  `Real.approxCoeff_lt_iff`, `Real.approxCoeff_le_iff`, `Real.approxCoeff_eq_zero_iff`,
  `Real.approxCoeff_ratCast_self`, `Real.approxCoeff_div_intCast`,
  `Real.approxCoeff_cfConvergent_eq`, `Real.approxCoeff_finEvalInt_eq`,
  `Real.approxCoeff_convergent_eq`.
- `GenContFract.one_le_cfDigit_fract`, `GenContFract.of_s_get?_eq_cfDigit`,
  `GenContFract.of_nums_eq_cfNumSeqInt`, `GenContFract.of_dens_eq_cfDenSeq`,
  `GenContFract.of_convs_eq_cfNumSeqInt_div_cfDenSeq`,
  `GenContFract.convergent_eq_cfNumSeqInt_div_cfDenSeq`.
- `Real.exists_convs_eq_of_approxCoeff_lt_half`,
  `Real.exists_cfConvergent_eq_of_approxCoeff_lt_half`,
  `Real.exists_irrational_rat_approxCoeff_lt_and_forall_convs_ne`.
- `Real.infinite_rat_approxCoeff_lt_inv_sqrt_five`,
  `Real.finite_rat_approxCoeff_golden_sub_one_lt`,
  `Real.exists_irrational_finite_rat_approxCoeff_lt`.
- `GenContFract.borel_approxCoeff_of_convs`,
  `GenContFract.exists_approxCoeff_lt_inv_sqrt_five_of_three_convs`,
  `GenContFract.exists_cfConvergent_approxCoeff_lt_inv_sqrt_five`.
- `Real.goldenRatio_approxCoeff_witness`, `Real.two_thirds_approxCoeff_witness`,
  `Real.legendre_half_sharpness_witness`.

## References

* Slade Sanderson, *Superoptimal continued fractions*, arXiv:2508.19743 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter GenContFract Set
open GenContFract (of)

namespace Real

/-! ### Approximation Coefficients and Convergent Bridges -/

/-- The Diophantine approximation coefficient `q.den ^ 2 * |x - q|` of a rational number `q`
with respect to a real number `x`. -/
noncomputable def approxCoeff (x : ℝ) (q : ℚ) : ℝ :=
  (q.den : ℝ) ^ 2 * |x - (q : ℝ)|

/-- Definitional formula for `Real.approxCoeff`. -/
theorem approxCoeff_def (x : ℝ) (q : ℚ) :
    approxCoeff x q = (q.den : ℝ) ^ 2 * |x - (q : ℝ)| := rfl

/-- Nonnegativity of `Real.approxCoeff`. -/
@[simp]
theorem approxCoeff_nonneg (x : ℝ) (q : ℚ) : 0 ≤ approxCoeff x q := by
  rw [approxCoeff_def]
  positivity

/-- Relational equivalence `approxCoeff x q < c ↔ |x - q| < c / q.den ^ 2`. -/
theorem approxCoeff_lt_iff {x : ℝ} {q : ℚ} {c : ℝ} :
    approxCoeff x q < c ↔ |x - (q : ℝ)| < c / (q.den : ℝ) ^ 2 := by
  have hd : (0 : ℝ) < (q.den : ℝ) ^ 2 := by
    have : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.pos
    positivity
  rw [approxCoeff_def, mul_comm, ← lt_div_iff₀ hd]

/-- Relational equivalence `approxCoeff x q ≤ c ↔ |x - q| ≤ c / q.den ^ 2`. -/
theorem approxCoeff_le_iff {x : ℝ} {q : ℚ} {c : ℝ} :
    approxCoeff x q ≤ c ↔ |x - (q : ℝ)| ≤ c / (q.den : ℝ) ^ 2 := by
  have hd : (0 : ℝ) < (q.den : ℝ) ^ 2 := by
    have : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.pos
    positivity
  rw [approxCoeff_def, mul_comm, ← le_div_iff₀ hd]

/-- Vanishing characterization: `approxCoeff x q = 0` if and only if `x = q`. -/
@[simp, grind =]
theorem approxCoeff_eq_zero_iff {x : ℝ} {q : ℚ} : approxCoeff x q = 0 ↔ x = (q : ℝ) := by
  have hd : (q.den : ℝ) ^ 2 ≠ 0 := by
    have : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    positivity
  rw [approxCoeff_def, mul_eq_zero, or_iff_right hd, abs_eq_zero, sub_eq_zero]

/-- Exact vanishing of `Real.approxCoeff` at a rational number evaluated against itself. -/
@[simp, grind =]
theorem approxCoeff_ratCast_self (q : ℚ) : approxCoeff (q : ℝ) q = 0 :=
  approxCoeff_eq_zero_iff.mpr rfl

/-- Evaluation of `Real.approxCoeff` at a coprime quotient `(p : ℚ) / d` with `0 < d`. -/
theorem approxCoeff_div_intCast (x : ℝ) {p : ℤ} {d : ℕ} (hd : 0 < d)
    (hcop : IsCoprime p (d : ℤ)) :
    approxCoeff x ((p : ℚ) / d) = (d : ℝ) ^ 2 * |x - (p : ℝ) / d| := by
  have hden : (((p : ℚ) / (d : ℤ)).den) = d := by
    have hcopN : Nat.Coprime p.natAbs (d : ℤ).natAbs := Int.isCoprime_iff_gcd_eq_one.mp hcop
    simpa [Int.natAbs_natCast] using Rat.den_div_eq_of_coprime (Nat.cast_pos.mpr hd) hcopN
  rw [approxCoeff_def]
  have hden' : ((p : ℚ) / d).den = d := by simpa using hden
  rw [hden']
  push_cast
  rfl

/-- Evaluation of `Real.approxCoeff` at the `n`-th convergent fraction
`(cfNumSeqInt a₀ a n : ℚ) / cfDenSeq a n` using coprimality `isCoprime_cfNumSeqInt_cfDenSeq`. -/
theorem approxCoeff_cfConvergent_eq (x : ℝ) (a₀ : ℤ) (a : ℕ → ℕ) {n : ℕ}
    (hd : 0 < cfDenSeq a n) :
    approxCoeff x ((cfNumSeqInt a₀ a n : ℚ) / cfDenSeq a n) =
      (cfDenSeq a n : ℝ) ^ 2 * |x - (cfNumSeqInt a₀ a n : ℝ) / cfDenSeq a n| :=
  approxCoeff_div_intCast x hd (isCoprime_cfNumSeqInt_cfDenSeq a₀ a n)

/-- Evaluation of `Real.approxCoeff` at a convergent fraction in terms of `finEvalInt`. -/
theorem approxCoeff_finEvalInt_eq (x : ℝ) (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    approxCoeff x ((cfNumSeqInt a₀ a n : ℚ) / cfDenSeq a n) =
      (cfDenSeq a n : ℝ) ^ 2 * |x - finEvalInt a₀ a n| := by
  rw [approxCoeff_cfConvergent_eq x a₀ a (cfDenSeq_pos ha), finEvalInt_eq_div a₀ ha]

/-- Exact formula for `Real.approxCoeff x (x.convergent n)` in terms of `(of x).dens` and
`(of x).convs`. -/
theorem approxCoeff_convergent_eq (x : ℝ) (n : ℕ) :
    approxCoeff x (x.convergent n) = (of x).dens n ^ 2 * |x - (of x).convs n| := by
  rw [approxCoeff_def, den_convergent, convs_eq_convergent]

end Real

namespace GenContFract

/-! ### Irrational Continued-Fraction Continuants and Convergents -/

/-- For an irrational real number `x`, every positive-indexed partial quotient
`cfDigit (Int.fract x) k` is at least `1`. -/
theorem one_le_cfDigit_fract {x : ℝ} (hx : Irrational x) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ cfDigit (Int.fract x) k := by
  have hfr_mem : Int.fract x ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hfr_irr : Irrational (Int.fract x) := by
    rw [Int.fract]
    exact hx.sub_intCast ⌊x⌋
  exact (irrational_iff_forall_one_le_cfDigit hfr_mem).mp hfr_irr k hk

/-- For an irrational real number `x`, the `k`-th partial fraction of `GenContFract.of x` is
`⟨1, cfDigit (Int.fract x) (k + 1)⟩`. -/
theorem of_s_get?_eq_cfDigit {x : ℝ} (hx : Irrational x) (k : ℕ) :
    (of x).s.get? k = some ⟨1, (cfDigit (Int.fract x) (k + 1) : ℝ)⟩ := by
  have hs := Dynamics.genContFract_of_s_get? hx k
  have hfr_mem : Int.fract x ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  rw [Dynamics.cfPartQuot_succ x k, ← cfDigit_succ_cast_real hfr_mem k] at hs
  exact hs

private lemma of_nums_dens_eq_cfSeq {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (of x).nums n = (cfNumSeqInt ⌊x⌋ (cfDigit (Int.fract x)) n : ℝ) ∧
      (of x).dens n = (cfDenSeq (cfDigit (Int.fract x)) n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp [zeroth_num_eq_h, of_h_eq_floor, zeroth_den_eq_one]
    · have hs0 := of_s_get?_eq_cfDigit hx 0
      rw [first_num_eq hs0, first_den_eq hs0, of_h_eq_floor]
      dsimp only
      rw [cfNumSeqInt_one, cfDenSeq_def, cfDen_one]
      push_cast
      exact ⟨by ring, rfl⟩
    · have hs := of_s_get?_eq_cfDigit hx (k + 1)
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hnum := nums_recurrence hs ih0.1 ih1.1
      have hden := dens_recurrence hs ih0.2 ih1.2
      rw [show k + 1 + 1 = k + 2 by omega] at hnum hden ⊢
      refine ⟨?_, ?_⟩
      · rw [hnum, cfNumSeqInt_add_two]
        dsimp only
        push_cast
        ring
      · rw [hden]
        simp only [cfDenSeq_def, cfDen_add_two]
        push_cast
        ring

/-- For an irrational real number `x`, `(of x).nums n` equals
`cfNumSeqInt ⌊x⌋ (cfDigit (Int.fract x)) n`. -/
theorem of_nums_eq_cfNumSeqInt {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (of x).nums n = (cfNumSeqInt ⌊x⌋ (cfDigit (Int.fract x)) n : ℝ) :=
  (of_nums_dens_eq_cfSeq hx n).1

/-- For an irrational real number `x`, `(of x).dens n` equals
`cfDenSeq (cfDigit (Int.fract x)) n`. -/
theorem of_dens_eq_cfDenSeq {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (of x).dens n = (cfDenSeq (cfDigit (Int.fract x)) n : ℝ) :=
  (of_nums_dens_eq_cfSeq hx n).2

/-- For an irrational real number `x`, `(of x).convs n` equals
`cfNumSeqInt ⌊x⌋ (cfDigit (Int.fract x)) n / cfDenSeq (cfDigit (Int.fract x)) n`. -/
theorem of_convs_eq_cfNumSeqInt_div_cfDenSeq {x : ℝ} (hx : Irrational x) (n : ℕ) :
    (of x).convs n =
      (cfNumSeqInt ⌊x⌋ (cfDigit (Int.fract x)) n : ℝ) / cfDenSeq (cfDigit (Int.fract x)) n := by
  rw [conv_eq_num_div_den, of_nums_eq_cfNumSeqInt hx n, of_dens_eq_cfDenSeq hx n]

/-- For an irrational real number `x`, the rational convergent `x.convergent n` equals
`(cfNumSeqInt ⌊x⌋ (cfDigit (Int.fract x)) n : ℚ) / cfDenSeq (cfDigit (Int.fract x)) n`. -/
theorem convergent_eq_cfNumSeqInt_div_cfDenSeq {x : ℝ} (hx : Irrational x) (n : ℕ) :
    x.convergent n =
      (cfNumSeqInt ⌊x⌋ (cfDigit (Int.fract x)) n : ℚ) / cfDenSeq (cfDigit (Int.fract x)) n := by
  apply Rat.cast_injective (α := ℝ)
  rw [← Real.convs_eq_convergent, of_convs_eq_cfNumSeqInt_div_cfDenSeq hx n]
  push_cast
  rfl

end GenContFract

namespace Real

/-! ### Legendre's Theorem and Optimality of `1 / 2` -/

/-- **Legendre's theorem** in `Real.approxCoeff` form: if `approxCoeff x q < 1 / 2`, then `q` is a
convergent of `GenContFract.of x`. -/
theorem exists_convs_eq_of_approxCoeff_lt_half {x : ℝ} {q : ℚ} (hq : approxCoeff x q < 1 / 2) :
    ∃ n, (of x).convs n = q := by
  refine exists_convs_eq_rat ?_
  have hlt := approxCoeff_lt_iff.mp hq
  rwa [show (1 / 2 : ℝ) / (q.den : ℝ) ^ 2 = 1 / (2 * (q.den : ℝ) ^ 2) by ring] at hlt

/-- For an irrational real number `x`, any rational `q` with `approxCoeff x q < 1 / 2` equals a
canonical simple continued-fraction convergent
`cfNumSeqInt ⌊x⌋ (cfDigit (Int.fract x)) n / cfDenSeq (cfDigit (Int.fract x)) n`. -/
theorem exists_cfConvergent_eq_of_approxCoeff_lt_half {x : ℝ} (hx : Irrational x) {q : ℚ}
    (hq : approxCoeff x q < 1 / 2) :
    ∃ n, (q : ℝ) =
      (cfNumSeqInt ⌊x⌋ (cfDigit (Int.fract x)) n : ℝ) / cfDenSeq (cfDigit (Int.fract x)) n := by
  obtain ⟨n, hn⟩ := exists_convs_eq_of_approxCoeff_lt_half hq
  exact ⟨n, hn.symm.trans (of_convs_eq_cfNumSeqInt_div_cfDenSeq hx n)⟩

private lemma of_convs_ne_one_of_pos_lt_half {x : ℝ} (hx_pos : 0 < x)
    (hx_half : x < 1 / 2) (n : ℕ) : (of x).convs n ≠ 1 := by
  have hfloor_x : ⌊x⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hfr_x : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx_pos.le, by linarith⟩
  have htwo_lt : (2 : ℝ) < (Int.fract x)⁻¹ := by
    rw [hfr_x, ← one_div, lt_div_iff₀ hx_pos]
    linarith
  have hfloor_inv : (2 : ℝ) ≤ (⌊(Int.fract x)⁻¹⌋ : ℝ) := by
    exact_mod_cast Int.le_floor.mpr (by exact_mod_cast htwo_lt.le)
  have hconv1 : (of x).convs 1 ≤ 1 / 2 := by
    rw [convs_succ, zeroth_conv_eq_h, of_h_eq_floor, hfloor_x, Int.cast_zero, zero_add]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hfloor_inv
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact ne_of_lt ((PaperLib.GenContFract.of_convs_even_le x k).trans_lt (by linarith))
  · have hle : (of x).convs (2 * k + 1) ≤ (of x).convs 1 :=
      (PaperLib.ContFract.antitone_convs_odd (ContFract.of x)) (Nat.zero_le k)
    exact ne_of_lt ((hle.trans hconv1).trans_lt (by norm_num))

/-- **Optimality of `1 / 2` in Legendre's theorem**: for every `ε > 1 / 2`, there exist an
irrational real number `x` and a rational `q` with `approxCoeff x q < ε` such that `q` is not a
convergent of `GenContFract.of x`. -/
theorem exists_irrational_rat_approxCoeff_lt_and_forall_convs_ne {ε : ℝ} (hε : 1 / 2 < ε) :
    ∃ x : ℝ, Irrational x ∧ ∃ q : ℚ, approxCoeff x q < ε ∧ ∀ n, (of x).convs n ≠ (q : ℝ) := by
  set r : ℝ := min (ε - 1 / 2) (1 / 2)
  have hr : 0 < r := lt_min (sub_pos.mpr hε) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (√2 / r)
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < m := lt_trans (div_pos (Real.sqrt_pos.mpr (by norm_num)) hr) hm
    exact Nat.cast_pos.mp this
  set δ : ℝ := √2 / m
  have hδ_pos : 0 < δ := div_pos (Real.sqrt_pos.mpr (by norm_num)) (Nat.cast_pos.mpr hm_pos)
  have hδ_lt_r : δ < r := by
    rw [show δ = √2 / m from rfl, div_lt_iff₀ (Nat.cast_pos.mpr hm_pos)]
    rw [div_lt_iff₀ hr] at hm
    linarith
  have hδ_lt_eps : δ < ε - 1 / 2 := lt_of_lt_of_le hδ_lt_r (min_le_left _ _)
  have hδ_lt_half : δ < 1 / 2 := lt_of_lt_of_le hδ_lt_r (min_le_right _ _)
  have hδ_irr : Irrational δ := by
    simpa [δ, div_eq_mul_inv, mul_comm] using
      irrational_sqrt_two.ratCast_mul (q := (1 / (m : ℚ))) (by positivity)
  set x : ℝ := 1 / 2 - δ
  have hx_eq : x = 1 / 2 - δ := rfl
  have hx_irr : Irrational x := by
    simpa [x] using hδ_irr.ratCast_sub (1 / 2 : ℚ)
  have hx_pos : 0 < x := by linarith
  have hx_lt_half : x < 1 / 2 := by linarith
  refine ⟨x, hx_irr, 1, ?_, ?_⟩
  · rw [approxCoeff_def]
    simp only [Rat.den_one, Nat.cast_one, one_pow, one_mul, Rat.cast_one]
    rw [abs_of_neg (by linarith), neg_sub]
    linarith
  · simpa using fun n ↦ of_convs_ne_one_of_pos_lt_half hx_pos hx_lt_half n

/-! ### Hurwitz's Theorem and Optimality of `1 / √5` -/

/-- **Hurwitz's theorem** in `Real.approxCoeff` form: for every irrational real number `x`,
infinitely many rationals `q` satisfy `approxCoeff x q < 1 / √5`. -/
theorem infinite_rat_approxCoeff_lt_inv_sqrt_five {x : ℝ} (hx : Irrational x) :
    {q : ℚ | approxCoeff x q < 1 / √5}.Infinite := by
  refine
    (PaperLib.Real.infinite_image_convergent_abs_sub_lt_one_div_sqrt_five_mul_den_sq hx).mono ?_
  rintro q ⟨k, hk, rfl⟩
  rw [Set.mem_ofPred_eq, approxCoeff_lt_iff]
  simpa [div_eq_mul_inv, mul_comm] using hk

private lemma golden_sub_one_irrational : Irrational ((√5 - 1) / 2) := by
  convert goldenConj_irrational.neg using 1
  simp only [goldenConj]
  ring

private lemma golden_sub_one_quad_factor (p : ℤ) {d : ℕ} (hd : 0 < d) :
    ((p ^ 2 + p * (d : ℤ) - (d : ℤ) ^ 2 : ℤ) : ℝ) =
      (d : ℝ) ^ 2 * ((p : ℝ) / d - (√5 - 1) / 2) * ((p : ℝ) / d - (√5 - 1) / 2 + √5) := by
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  push_cast
  field_simp [hdR]
  nlinarith [hsq5]

private lemma quad_golden_sub_one_ne_zero (p : ℤ) {d : ℕ} (hd : 0 < d) :
    p ^ 2 + p * (d : ℤ) - (d : ℤ) ^ 2 ≠ 0 := by
  intro h0
  have h0R : ((p ^ 2 + p * (d : ℤ) - (d : ℤ) ^ 2 : ℤ) : ℝ) = 0 := by exact_mod_cast h0
  rw [golden_sub_one_quad_factor p hd] at h0R
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rcases mul_eq_zero.mp h0R with h1 | h2
  · rcases mul_eq_zero.mp h1 with hd0 | hroot
    · exact hdR (sq_eq_zero_iff.mp hd0)
    · exact golden_sub_one_irrational.ne_rational p d (by push_cast; linarith)
  · have hirr : Irrational ((√5 - 1) / 2 - √5) := by
      rw [show (√5 - 1) / 2 - √5 = -goldenRatio by simp only [goldenRatio]; ring]
      exact goldenRatio_irrational.neg
    exact hirr.ne_rational p d (by push_cast; linarith)

/-- For every `ε < 1 / √5`, only finitely many rationals `q` satisfy
`approxCoeff ((√5 - 1) / 2) q < ε`. -/
theorem finite_rat_approxCoeff_golden_sub_one_lt {ε : ℝ} (hε : ε < 1 / √5) :
    {q : ℚ | approxCoeff ((√5 - 1) / 2) q < ε}.Finite := by
  by_cases hε_pos : 0 < ε
  · set x : ℝ := (√5 - 1) / 2
    have hs5_pos : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
    have hε_sqrt5 : ε * √5 < 1 := (lt_div_iff₀ hs5_pos).mp hε
    have hgap_pos : 0 < 1 - ε * √5 := sub_pos.mpr hε_sqrt5
    obtain ⟨D, hD⟩ := exists_nat_gt (ε ^ 2 / (1 - ε * √5))
    obtain ⟨P, hP⟩ := exists_nat_gt ((D : ℝ) * (|x| + ε))
    have hbox : (Set.image (fun pd : ℤ × ℕ ↦ (pd.1 : ℚ) / pd.2)
        (Set.Icc (-(P : ℤ)) P ×ˢ Set.Icc 1 D)).Finite :=
      ((Set.finite_Icc (-(P : ℤ)) P).prod (Set.finite_Icc 1 D)).image _
    refine hbox.subset fun q hq ↦ ?_
    rw [Set.mem_ofPred_eq] at hq
    set p : ℤ := q.num
    set d : ℕ := q.den
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr q.pos
    have hN1 : (1 : ℝ) ≤ |((p ^ 2 + p * (d : ℤ) - (d : ℤ) ^ 2 : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (quad_golden_sub_one_ne_zero p q.pos)
    have hfac : ((p ^ 2 + p * (d : ℤ) - (d : ℤ) ^ 2 : ℤ) : ℝ) =
        (d : ℝ) ^ 2 * ((q : ℝ) - x) * ((q : ℝ) - x + √5) := by
      simpa [Rat.cast_def, x, p, d] using golden_sub_one_quad_factor p q.pos
    have herr_lt : |x - (q : ℝ)| < ε / (d : ℝ) ^ 2 := approxCoeff_lt_iff.mp hq
    have hother_lt : |(q : ℝ) - x + √5| < √5 + ε / (d : ℝ) ^ 2 := by
      calc |(q : ℝ) - x + √5|
          ≤ |(q : ℝ) - x| + |√5| := abs_add_le _ _
        _ = |x - (q : ℝ)| + √5 := by rw [abs_sub_comm, abs_of_pos hs5_pos]
        _ < √5 + ε / (d : ℝ) ^ 2 := by linarith
    have hprod_lt : (1 : ℝ) < ε * (√5 + ε / (d : ℝ) ^ 2) := by
      calc (1 : ℝ) ≤ |((p ^ 2 + p * (d : ℤ) - (d : ℤ) ^ 2 : ℤ) : ℝ)| := hN1
        _ = (d : ℝ) ^ 2 * |x - (q : ℝ)| * |(q : ℝ) - x + √5| := by
            rw [hfac, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_sub_comm]
        _ = approxCoeff x q * |(q : ℝ) - x + √5| := by rw [approxCoeff_def]
        _ ≤ approxCoeff x q * (√5 + ε / (d : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hother_lt.le (approxCoeff_nonneg x q)
        _ < ε * (√5 + ε / (d : ℝ) ^ 2) :=
            mul_lt_mul_of_pos_right hq (by positivity)
    have hd_sq_lt : (d : ℝ) ^ 2 < ε ^ 2 / (1 - ε * √5) := by
      rw [lt_div_iff₀ hgap_pos]
      have hmul : (d : ℝ) ^ 2 < (d : ℝ) ^ 2 * (ε * (√5 + ε / (d : ℝ) ^ 2)) :=
        lt_mul_of_one_lt_right (by positivity) hprod_lt
      have hsimp : (d : ℝ) ^ 2 * (ε * (√5 + ε / (d : ℝ) ^ 2)) =
          (d : ℝ) ^ 2 * (ε * √5) + ε ^ 2 := by
        field_simp [hd_pos.ne']
      linarith
    have hd_le_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast q.pos
      nlinarith
    have hd_lt_D : d ≤ D := by
      have : (d : ℝ) < D := lt_of_le_of_lt hd_le_sq (hd_sq_lt.trans hD)
      exact Nat.le_of_lt (Nat.cast_lt.mp this)
    have hq_abs_lt : |(q : ℝ)| < |x| + ε := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast q.pos
        nlinarith
      have hdiff_lt : |(q : ℝ) - x| < ε := by
        rw [abs_sub_comm]
        exact herr_lt.trans_le (div_le_self hε_pos.le hd1)
      calc |(q : ℝ)| = |x + ((q : ℝ) - x)| := by ring_nf
        _ ≤ |x| + |(q : ℝ) - x| := abs_add_le _ _
        _ < |x| + ε := by linarith
    have hp_abs_lt : |(p : ℝ)| < P := by
      have hpeq : |(p : ℝ)| = (d : ℝ) * |(q : ℝ)| := by
        rw [← abs_of_pos hd_pos, ← abs_mul]
        congr 1
        dsimp [p, d]
        rw [Rat.cast_def]
        field_simp [hd_pos.ne']
      rw [hpeq]
      have hdR : (d : ℝ) ≤ D := by exact_mod_cast hd_lt_D
      calc (d : ℝ) * |(q : ℝ)| ≤ (D : ℝ) * (|x| + ε) :=
            mul_le_mul hdR hq_abs_lt.le (abs_nonneg _) (Nat.cast_nonneg _)
        _ < P := hP
    have hp_bounds : -(P : ℤ) ≤ p ∧ p ≤ P := by
      have hp_lt_Z : |p| < P := by exact_mod_cast hp_abs_lt
      exact abs_le.mp hp_lt_Z.le
    refine ⟨(p, d), ⟨hp_bounds, ⟨q.pos, hd_lt_D⟩⟩, ?_⟩
    simpa [p, d] using (Rat.num_div_den q)
  · have hemp : {q : ℚ | approxCoeff ((√5 - 1) / 2) q < ε} = ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (le_of_not_gt hε_pos).trans (approxCoeff_nonneg _ q)
    rw [hemp]
    exact Set.finite_empty

/-- **Optimality of `1 / √5` in Hurwitz's theorem**: for every `ε < 1 / √5`, there exists an
irrational real number `x` with only finitely many rationals `q` satisfying
`approxCoeff x q < ε`. -/
theorem exists_irrational_finite_rat_approxCoeff_lt {ε : ℝ} (hε : ε < 1 / √5) :
    ∃ x : ℝ, Irrational x ∧ {q : ℚ | approxCoeff x q < ε}.Finite :=
  ⟨(√5 - 1) / 2, golden_sub_one_irrational, finite_rat_approxCoeff_golden_sub_one_lt hε⟩

end Real

namespace GenContFract

/-! ### Borel's Three-Convergent Theorem -/

/-- **Borel's three-convergent theorem** in `Real.approxCoeff` form (disjunctive statement). -/
theorem borel_approxCoeff_of_convs (v : ℝ) (n : ℕ) :
    Real.approxCoeff v (v.convergent n) < 1 / Real.sqrt 5 ∨
      Real.approxCoeff v (v.convergent (n + 1)) < 1 / Real.sqrt 5 ∨
      Real.approxCoeff v (v.convergent (n + 2)) < 1 / Real.sqrt 5 := by
  have hconv (k : ℕ) :
      Real.approxCoeff v (v.convergent k) < 1 / Real.sqrt 5 ↔
        |v - (of v).convs k| < 1 / (Real.sqrt 5 * (of v).dens k ^ 2) := by
    rw [Real.approxCoeff_lt_iff, Real.den_convergent, Real.convs_eq_convergent]
    simp [div_eq_mul_inv, mul_comm]
  simpa only [hconv] using PaperLib.GenContFract.borel_of_convs v n

/-- **Borel's three-convergent theorem**: among any three consecutive convergents `n, n + 1, n + 2`
of `v : ℝ`, at least one satisfies `Real.approxCoeff v (v.convergent k) < 1 / √5`. -/
theorem exists_approxCoeff_lt_inv_sqrt_five_of_three_convs (v : ℝ) (n : ℕ) :
    ∃ k, (k = n ∨ k = n + 1 ∨ k = n + 2) ∧
      Real.approxCoeff v (v.convergent k) < 1 / Real.sqrt 5 := by
  rcases borel_approxCoeff_of_convs v n with h | h | h
  · exact ⟨n, Or.inl rfl, h⟩
  · exact ⟨n + 1, Or.inr (Or.inl rfl), h⟩
  · exact ⟨n + 2, Or.inr (Or.inr rfl), h⟩

/-- For an irrational real number `x` and every `n : ℕ`, at least one of the three consecutive
canonical simple continued-fraction convergents `n, n + 1, n + 2` has `approxCoeff < 1 / √5`. -/
theorem exists_cfConvergent_approxCoeff_lt_inv_sqrt_five {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ∃ k, (k = n ∨ k = n + 1 ∨ k = n + 2) ∧
      Real.approxCoeff x
        ((cfNumSeqInt ⌊x⌋ (cfDigit (Int.fract x)) k : ℚ) / cfDenSeq (cfDigit (Int.fract x)) k) <
        1 / Real.sqrt 5 := by
  obtain ⟨k, hk, hlt⟩ := exists_approxCoeff_lt_inv_sqrt_five_of_three_convs x n
  rw [convergent_eq_cfNumSeqInt_div_cfDenSeq hx k] at hlt
  exact ⟨k, hk, hlt⟩

end GenContFract

namespace Real

/-! ### Domain-Authentic Witnesses -/

/-- Exact golden-ratio witness separating Legendre's `1 / 2` bound from Hurwitz's `1 / √5` bound:
`(1 / 2)` and `(3 / 2)` satisfy `1 / √5 < approxCoeff < 1 / 2`, while `(2 / 3)` and `(5 / 3)`
satisfy `approxCoeff < 1 / √5`. -/
theorem goldenRatio_approxCoeff_witness :
    approxCoeff ((√5 - 1) / 2) (1 / 2) = 2 * (√5 - 2) ∧
      approxCoeff goldenRatio (3 / 2) = 2 * (√5 - 2) ∧
      1 / √5 < approxCoeff goldenRatio (3 / 2) ∧
      approxCoeff goldenRatio (3 / 2) < 1 / 2 ∧
      approxCoeff ((√5 - 1) / 2) (2 / 3) = 3 * (7 - 3 * √5) / 2 ∧
      approxCoeff goldenRatio (5 / 3) = 3 * (7 - 3 * √5) / 2 ∧
      approxCoeff goldenRatio (5 / 3) < 1 / √5 := by
  have hs5_pos : (0 : ℝ) < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt2 : 2 < √5 := by nlinarith
  have h3s5_lt7 : 3 * √5 < 7 := by nlinarith
  have hden2 : (1 / 2 : ℚ).den = 2 := by norm_num
  have hden32 : (3 / 2 : ℚ).den = 2 := by norm_num
  have hden23 : (2 / 3 : ℚ).den = 3 := by norm_num
  have hden53 : (5 / 3 : ℚ).den = 3 := by norm_num
  have h12 : approxCoeff ((√5 - 1) / 2) (1 / 2) = 2 * (√5 - 2) := by
    rw [approxCoeff_def, hden2]; push_cast
    rw [show ((√5 - 1) / 2 - 1 / 2 : ℝ) = (√5 - 2) / 2 by ring, abs_of_nonneg (by linarith)]
    ring
  have h32 : approxCoeff goldenRatio (3 / 2) = 2 * (√5 - 2) := by
    rw [approxCoeff_def, hden32]; push_cast
    rw [show goldenRatio - 3 / 2 = (√5 - 2) / 2 by simp [goldenRatio]; ring,
      abs_of_nonneg (by linarith)]
    ring
  have h23 : approxCoeff ((√5 - 1) / 2) (2 / 3) = 3 * (7 - 3 * √5) / 2 := by
    rw [approxCoeff_def, hden23]
    push_cast
    rw [show ((√5 - 1) / 2 - 2 / 3 : ℝ) = -((7 - 3 * √5) / 6) by ring,
      abs_neg, abs_of_nonneg (by linarith [h3s5_lt7])]
    ring
  have h53 : approxCoeff goldenRatio (5 / 3) = 3 * (7 - 3 * √5) / 2 := by
    rw [approxCoeff_def, hden53]
    push_cast
    rw [show goldenRatio - 5 / 3 = -((7 - 3 * √5) / 6) by simp [goldenRatio]; ring,
      abs_neg, abs_of_nonneg (by linarith [h3s5_lt7])]
    ring
  have hlo : 1 / √5 < 2 * (√5 - 2) := by
    rw [div_lt_iff₀ hs5_pos]
    have : 4 * √5 < 9 := by nlinarith
    nlinarith [hsq5]
  have hhi : 2 * (√5 - 2) < 1 / 2 := by
    have : 4 * √5 < 9 := by nlinarith
    linarith
  have h53_lt : 3 * (7 - 3 * √5) / 2 < 1 / √5 := by
    rw [lt_div_iff₀ hs5_pos]
    have : 21 * √5 < 47 := by nlinarith
    nlinarith [hsq5]
  exact ⟨h12, h32, h32 ▸ hlo, h32 ▸ hhi, h23, h53, h53 ▸ h53_lt⟩

/-- Concrete rational witness at `2 / 3`: exact vanishing at `2 / 3`, Legendre membership at `1`
(`approxCoeff = 1 / 3 < 1 / 2`), and separation at `1 / 2` (`approxCoeff = 2 / 3 > 1 / 2`). -/
theorem two_thirds_approxCoeff_witness :
    approxCoeff (2 / 3 : ℝ) (2 / 3) = 0 ∧
      approxCoeff (2 / 3 : ℝ) 1 = 1 / 3 ∧
      (∃ n, (of (2 / 3 : ℝ)).convs n = 1) ∧
      approxCoeff (2 / 3 : ℝ) (1 / 2) = 2 / 3 ∧
      1 / 2 < approxCoeff (2 / 3 : ℝ) (1 / 2) := by
  have h23 : approxCoeff (2 / 3 : ℝ) (2 / 3) = 0 := by
    simp
  have h1 : approxCoeff (2 / 3 : ℝ) 1 = 1 / 3 := by
    rw [approxCoeff_def]
    simp only [Rat.den_one, Nat.cast_one, one_pow, one_mul, Rat.cast_one]
    norm_num
  have hconv : ∃ n, (of (2 / 3 : ℝ)).convs n = 1 := by
    simpa using exists_convs_eq_of_approxCoeff_lt_half (x := (2 / 3 : ℝ)) (q := 1)
      (by linarith [h1])
  have h12 : approxCoeff (2 / 3 : ℝ) (1 / 2) = 2 / 3 := by
    have hden2 : (1 / 2 : ℚ).den = 2 := by norm_num
    rw [approxCoeff_def, hden2]
    push_cast
    norm_num
  exact ⟨h23, h1, hconv, h12, by linarith⟩

/-- Explicit Legendre `1 / 2` sharpness witness at `x = 1 / 2 - √2 / 10`: `x` is irrational,
`approxCoeff x 1 = 1 / 2 + √2 / 10 < 7 / 10`, yet `1` is never a convergent of `of x`. -/
theorem legendre_half_sharpness_witness :
    Irrational (1 / 2 - √2 / 10) ∧
      approxCoeff (1 / 2 - √2 / 10) 1 = 1 / 2 + √2 / 10 ∧
      approxCoeff (1 / 2 - √2 / 10) 1 < 7 / 10 ∧
      ∀ n, (of (1 / 2 - √2 / 10)).convs n ≠ 1 := by
  set x : ℝ := 1 / 2 - √2 / 10
  have hx_eq : x = 1 / 2 - √2 / 10 := rfl
  have hs2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt : √2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hx_irr : Irrational x := by
    have hδ : Irrational (√2 / 10) := by
      simpa [div_eq_mul_inv, mul_comm] using
        irrational_sqrt_two.ratCast_mul (q := (1 / 10 : ℚ)) (by norm_num)
    simpa [x] using hδ.ratCast_sub (1 / 2 : ℚ)
  have happ : approxCoeff x 1 = 1 / 2 + √2 / 10 := by
    rw [approxCoeff_def]
    simp only [Rat.den_one, Nat.cast_one, one_pow, one_mul, Rat.cast_one]
    rw [abs_of_neg (by linarith), neg_sub]
    linarith
  exact ⟨hx_irr, happ, by linarith, fun n ↦
    of_convs_ne_one_of_pos_lt_half (by linarith) (by linarith) n⟩

end Real
