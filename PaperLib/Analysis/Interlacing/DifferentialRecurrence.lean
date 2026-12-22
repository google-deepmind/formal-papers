module

public import PaperLib.Analysis.Interlacing.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Finset.Powerset

import PaperLib.Analysis.Interlacing.LiuWang
import PaperLib.Analysis.Interlacing.Wagner

/-!
# Differential Recurrences, Derivative Interlacing, and Fisk's Root-Deletion Identity

Real-rootedness and interlacing tools under standard Lean axioms:

1. **Gauss–Lucas / Rolle derivative interlacing**: for any positive-leading real-rooted polynomial
   `p ∈ ℝ[X]` of degree at least `1`, its derivative `p'` is positive-leading real-rooted and
   interlaces `p` (`p' ≪ p`).
2. **Liu–Wang differential-recurrence theorem**: a sequence of polynomials with nonnegative
   coefficients and degree increasing by `1` at each step satisfying
   `P_{n+1}(X) = (a_{n+1} X + b_{n+1}) P_n(X) + X (c_{n+1} X + d_{n+1}) P_n'(X)` with
   `c_{n+1} ≤ 0`, `d_{n+1} ≥ 0`, and `(P 0).Splits` consists of nonpositive real-rooted
   polynomials with `P_n ≪ P_{n+1}` for all `n`. A sharpness counterexample shows that the base
   splitting hypothesis `(P 0).Splits` cannot be omitted.
3. **Positive-root factorization**: every nonpositive real-rooted polynomial `f ∈ ℝ[X]` with
   `f(0) = 1` factors as `∏ i, (1 + r_i X)` with strictly positive `r_i`, and conversely any finite
   product of factors `1 + r_i X` (`r_i > 0`) is nonpositive real-rooted.
4. **Fisk's iterated root-deletion identity**: over any commutative ring `R`, the weighted
   root-deletion sums `G_j(X) = ∑_{|I| = j} (∏_{i ∈ I} (1 + r_i)) ∏_{i ∉ I} (1 + r_i X)` satisfy
   the differential recurrence `(j + 1) G_{j+1}(X) = (n - j) G_j(X) + (1 - X) G_j'(X)` for all
   `j : ℕ` (both sides vanishing for `j > n`).

## Main declarations

- `Polynomial.IsPosLeadRealRooted.natDegree_derivative`,
  `Polynomial.IsPosLeadRealRooted.derivative`,
  `Polynomial.IsPosLeadRealRooted.derivative_brandenInterlaces`,
  `Polynomial.IsNonposRealRooted.derivative`
- `Polynomial.isNonposRealRooted_and_brandenInterlaces_of_differentialRecurrence`,
  `Polynomial.isNonposRealRooted_of_differentialRecurrence`,
  `Polynomial.splits_of_differentialRecurrence`,
  `Polynomial.brandenInterlaces_of_differentialRecurrence`,
  `Polynomial.exists_differentialRecurrence_not_splits_without_base`
- `Polynomial.isNonposRealRooted_prod_one_add_C_mul_X`,
  `Polynomial.exists_pos_factors_of_isNonposRealRooted_eval_zero_one`
- `Polynomial.rootDeletionPoly`, `Polynomial.rootDeletionFactor`,
  `Polynomial.rootDeletionWeight`, `Polynomial.rootDeletionSum`,
  `Polynomial.rootDeletionSum_succ_eq`, `Polynomial.rootDeletionSum_one_eq`,
  `Polynomial.two_mul_rootDeletionSum_two_eq`

## References

* Jianxi Mao, *Eulerian triangle is totally positive of order 3*, arXiv:2608.29224 (2026)
  (source licensed under CC0 1.0).
-/

public section

open Finset

namespace Polynomial

/-! ### Derivative real-rootedness and interlacing -/

section DerivativeInterlacing

private lemma complex_sub_real_ne_zero {z : ℂ} (hz : 0 < z.im) (r : ℝ) :
    z - (r : ℂ) ≠ 0 := by
  intro h
  have him : (z - (r : ℂ)).im = 0 := by rw [h]; simp
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at him
  linarith

private lemma im_inv_sub_real_neg {z : ℂ} (hz : 0 < z.im) (r : ℝ) :
    ((z - (r : ℂ))⁻¹).im < 0 := by
  rw [Complex.inv_im]
  have hne : z - (r : ℂ) ≠ 0 := complex_sub_real_ne_zero hz r
  have hns : 0 < Complex.normSq (z - (r : ℂ)) := Complex.normSq_pos.mpr hne
  have him : (z - (r : ℂ)).im = z.im := by simp
  rw [him]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hz) hns

private lemma aeval_complex_prod_X_sub_C_ne_zero (s : Multiset ℝ) {z : ℂ} (hz : 0 < z.im) :
    aeval z (s.map fun r : ℝ ↦ X - C r).prod ≠ 0 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X, aeval_C]
    exact mul_ne_zero (complex_sub_real_ne_zero hz a) ih

private lemma aeval_complex_derivative_prod_X_sub_C_div (s : Multiset ℝ) {z : ℂ} (hz : 0 < z.im) :
    aeval z (derivative (s.map fun r : ℝ ↦ X - C r).prod) /
        aeval z (s.map fun r : ℝ ↦ X - C r).prod =
      (s.map fun r : ℝ ↦ (z - (r : ℂ))⁻¹).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    set q : ℝ[X] := (s.map fun r : ℝ ↦ X - C r).prod
    have hq : aeval z q ≠ 0 := aeval_complex_prod_X_sub_C_ne_zero s hz
    have hza : z - (a : ℂ) ≠ 0 := complex_sub_real_ne_zero hz a
    have hderiv : derivative ((X - C a) * q) = q + (X - C a) * derivative q := by
      simp [derivative_mul]
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    change aeval z (derivative ((X - C a) * q)) / aeval z ((X - C a) * q) =
      (z - (a : ℂ))⁻¹ + (s.map fun r : ℝ ↦ (z - (r : ℂ))⁻¹).sum
    rw [hderiv, ← ih]
    simp only [map_add, map_mul, map_sub, aeval_X, aeval_C, Complex.coe_algebraMap]
    rw [add_div, mul_comm (z - (a : ℂ)) (aeval z q), div_mul_eq_div_div, div_self hq, one_div,
      mul_comm (aeval z q) (z - (a : ℂ)), mul_div_mul_left _ _ hza]

private lemma im_sum_inv_sub_real_nonpos (s : Multiset ℝ) {z : ℂ} (hz : 0 < z.im) :
    ((s.map fun r : ℝ ↦ (z - (r : ℂ))⁻¹).sum).im ≤ 0 := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
    linarith [im_inv_sub_real_neg hz a]

private lemma im_sum_inv_sub_real_neg {s : Multiset ℝ} (hs : s ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    ((s.map fun r : ℝ ↦ (z - (r : ℂ))⁻¹).sum).im < 0 := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hs
  rw [← Multiset.cons_erase ha]
  simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
  linarith [im_inv_sub_real_neg hz a, im_sum_inv_sub_real_nonpos (s.erase a) hz]

private lemma im_aeval_derivative_div_neg {p : ℝ[X]} (hp : p.IsPosLeadRealRooted)
    (hdeg : 1 ≤ p.natDegree) {z : ℂ} (hz : 0 < z.im) :
    (aeval z p.derivative / aeval z p).im < 0 := by
  have hp_eq : p = C p.leadingCoeff * (p.roots.map fun r ↦ X - C r).prod :=
    hp.splits.eq_prod_roots
  have hderiv : p.derivative =
      C p.leadingCoeff * derivative (p.roots.map fun r ↦ X - C r).prod := by
    conv_lhs => rw [hp_eq]
    simp [derivative_mul]
  have hlead_ne : (p.leadingCoeff : ℂ) ≠ 0 := by
    exact_mod_cast hp.leadingCoeff_pos.ne'
  have hdiv : aeval z p.derivative / aeval z p =
      (p.roots.map fun r : ℝ ↦ (z - (r : ℂ))⁻¹).sum := by
    conv_lhs =>
      arg 1
      rw [hderiv]
    conv_lhs =>
      arg 2
      rw [hp_eq]
    simp only [map_mul, aeval_C, Complex.coe_algebraMap]
    rw [mul_div_mul_left _ _ hlead_ne]
    exact aeval_complex_derivative_prod_X_sub_C_div p.roots hz
  rw [hdiv]
  have hroots_ne : p.roots ≠ 0 := by
    intro h0
    have hcard := hp.card_roots_eq_natDegree
    rw [h0, Multiset.card_zero] at hcard
    omega
  exact im_sum_inv_sub_real_neg hroots_ne hz

private lemma derivative_leadingCoeff_pos_of_pos_lead {p : ℝ[X]} (hlead : 0 < p.leadingCoeff)
    (hdeg : 1 ≤ p.natDegree) :
    p.derivative.natDegree = p.natDegree - 1 ∧ 0 < p.derivative.leadingCoeff := by
  have hdeg_pos : (0 : ℝ) < (p.natDegree : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnd : p.derivative.natDegree = p.natDegree - 1 := by
    apply le_antisymm (natDegree_derivative_le p)
    apply le_natDegree_of_ne_zero
    rw [coeff_derivative, Nat.sub_add_cancel hdeg, ← Nat.cast_add_one, Nat.sub_add_cancel hdeg]
    exact mul_ne_zero hlead.ne' hdeg_pos.ne'
  refine ⟨hnd, ?_⟩
  rw [leadingCoeff, hnd, coeff_derivative, Nat.sub_add_cancel hdeg, ← Nat.cast_add_one,
    Nat.sub_add_cancel hdeg]
  exact mul_pos hlead hdeg_pos

/-- The derivative of a positive-leading real-rooted polynomial of degree at least `1` has degree
`p.natDegree - 1`. -/
theorem IsPosLeadRealRooted.natDegree_derivative {p : ℝ[X]} (hp : p.IsPosLeadRealRooted)
    (hdeg : 1 ≤ p.natDegree) :
    p.derivative.natDegree = p.natDegree - 1 :=
  (derivative_leadingCoeff_pos_of_pos_lead hp.leadingCoeff_pos hdeg).1

/-- Gauss–Lucas / Rolle real-rootedness of the derivative: if `p ∈ ℝ[X]` is positive-leading
real-rooted of degree at least `1`, then `p'` is also positive-leading real-rooted. -/
theorem IsPosLeadRealRooted.derivative {p : ℝ[X]} (hp : p.IsPosLeadRealRooted)
    (hdeg : 1 ≤ p.natDegree) :
    p.derivative.IsPosLeadRealRooted := by
  have hlead : 0 < p.derivative.leadingCoeff :=
    (derivative_leadingCoeff_pos_of_pos_lead hp.leadingCoeff_pos hdeg).2
  have hne : p.derivative ≠ 0 := by
    intro h0
    rw [h0, leadingCoeff_zero] at hlead
    exact lt_irrefl 0 hlead
  have hsplits : p.derivative.Splits := by
    refine splits_of_aeval_complex_ne_zero hne fun z hz h0 ↦ ?_
    have him := im_aeval_derivative_div_neg hp hdeg hz
    rw [h0, zero_div, Complex.zero_im] at him
    exact lt_irrefl 0 him
  exact (isPosLeadRealRooted_iff p.derivative).mpr ⟨hsplits, hlead⟩

/-- Rolle / Gauss–Lucas interlacing: if `p ∈ ℝ[X]` is positive-leading real-rooted of degree at
least `1`, then its derivative interlaces `p` (`p' ≪ p`). -/
theorem IsPosLeadRealRooted.derivative_brandenInterlaces {p : ℝ[X]} (hp : p.IsPosLeadRealRooted)
    (hdeg : 1 ≤ p.natDegree) :
    p.derivative.BrandenInterlaces p :=
  brandenInterlaces_of_im_div_nonpos (hp.derivative hdeg) hp fun _ hz ↦
    (im_aeval_derivative_div_neg hp hdeg hz).le

/-- The derivative of a nonpositive real-rooted polynomial of degree at least `1` is nonpositive
real-rooted. -/
theorem IsNonposRealRooted.derivative {p : ℝ[X]} (hp : p.IsNonposRealRooted)
    (hdeg : 1 ≤ p.natDegree) :
    p.derivative.IsNonposRealRooted :=
  (hp.isPosLeadRealRooted.derivative_brandenInterlaces hdeg).isNonposRealRooted_left hp
    (hp.isPosLeadRealRooted.derivative hdeg).ne_zero

end DerivativeInterlacing

/-! ### Liu–Wang differential-recurrence real-rootedness -/

section DifferentialRecurrence

/-- Liu–Wang's differential-recurrence real-rootedness theorem: suppose `P : ℕ → ℝ[X]` has
nonnegative coefficients, strictly increasing degree `deg P_{n+1} = deg P_n + 1`, splits at
`n = 0`, and satisfies the differential recurrence
`P_{n+1} = (a_{n+1} X + b_{n+1}) P_n + X (c_{n+1} X + d_{n+1}) P_n'` with `c_{n+1} ≤ 0` and
`0 ≤ d_{n+1}` for all `n`. Then every `P n` is nonpositive real-rooted and interlaces
`P (n + 1)`. -/
theorem isNonposRealRooted_and_brandenInterlaces_of_differentialRecurrence
    {P : ℕ → ℝ[X]} {a b c d : ℕ → ℝ}
    (hP0 : (P 0).Splits)
    (hcoeff : ∀ n k, 0 ≤ (P n).coeff k)
    (hdeg : ∀ n, (P (n + 1)).natDegree = (P n).natDegree + 1)
    (hrec : ∀ n, P (n + 1) = (C (a (n + 1)) * X + C (b (n + 1))) * P n +
      X * (C (c (n + 1)) * X + C (d (n + 1))) * (P n).derivative)
    (hc : ∀ n, c (n + 1) ≤ 0)
    (hd : ∀ n, 0 ≤ d (n + 1)) :
    ∀ n, (P n).IsNonposRealRooted ∧ (P n).BrandenInterlaces (P (n + 1)) := by
  have hne : ∀ n, P n ≠ 0 := by
    intro n h0
    have h1 : P (n + 1) = 0 := by simp [hrec n, h0]
    have hd1 := hdeg n
    rw [h1, natDegree_zero] at hd1
    omega
  have hlead : ∀ n, 0 < (P n).leadingCoeff := fun n ↦
    leadingCoeff_pos_of_coeff_nonneg (hne n) (hcoeff n)
  have hstep : ∀ n, (P n).IsNonposRealRooted →
      (P (n + 1)).IsNonposRealRooted ∧ (P n).BrandenInterlaces (P (n + 1)) := by
    intro n hn
    by_cases hdeg0 : (P n).natDegree = 0
    · have hdeg1 : (P (n + 1)).natDegree = 1 := by rw [hdeg n, hdeg0]
      have hsp1 : (P (n + 1)).Splits := Splits.of_natDegree_le_one (by omega)
      have hpos1 : (P (n + 1)).IsPosLeadRealRooted :=
        (isPosLeadRealRooted_iff _).mpr ⟨hsp1, hlead (n + 1)⟩
      have hn1 : (P (n + 1)).IsNonposRealRooted :=
        hpos1.isNonposRealRooted_of_coeff_nonneg (hcoeff (n + 1))
      refine ⟨hn1, brandenInterlaces_of_hasInterlacingRoots hn.isPosLeadRealRooted hpos1 ?_⟩
      rw [hasInterlacingRoots_iff]
      have hlen0 : (P n).sortedRootsDesc.length = 0 := by
        rw [length_sortedRootsDesc_of_splits hn.splits, hdeg0]
      have hlen1 : (P (n + 1)).sortedRootsDesc.length = 1 := by
        rw [length_sortedRootsDesc_of_splits hsp1, hdeg1]
      refine ⟨Or.inr (by omega), fun i hi ↦ by omega, fun i hi ↦ by omega⟩
    · have hdeg_pos : 1 ≤ (P n).natDegree := by omega
      have hderiv_pos : (P n).derivative.IsPosLeadRealRooted :=
        hn.isPosLeadRealRooted.derivative hdeg_pos
      have hderiv_int : (P n).derivative.BrandenInterlaces (P n) :=
        hn.isPosLeadRealRooted.derivative_brandenInterlaces hdeg_pos
      have hderiv_deg : (P n).derivative.natDegree = (P n).natDegree - 1 :=
        hn.isPosLeadRealRooted.natDegree_derivative hdeg_pos
      have hlw := brandenInterlaces_of_liuWang
        (f := P n) (g := (P n).derivative) (F := P (n + 1)) (G := P n)
        (a := C (a (n + 1)) * X + C (b (n + 1)))
        (b := X * (C (c (n + 1)) * X + C (d (n + 1))))
        (c := C 1) (d := 0)
        (hlead n) hderiv_pos.leadingCoeff_pos (hlead (n + 1)) (hlead n)
        (hrec n) (by simp) (Or.inr (hdeg n))
        hn.splits hderiv_pos.splits hderiv_int
        (by
          intro r hr
          have hmem : r ∈ (P n).roots := (mem_roots (hne n)).mpr hr
          have hr_le : r ≤ 0 := hn.root_le_zero hmem
          have hc_le : c (n + 1) ≤ 0 := hc n
          have hd_ge : 0 ≤ d (n + 1) := hd n
          simp only [mul_zero, zero_sub, eval_neg, eval_mul, eval_add, eval_X, eval_C]
          nlinarith [sq_nonneg r])
        (Or.inl ⟨1, zero_lt_one, rfl, by omega⟩)
      exact ⟨hlw.2.1.isNonposRealRooted_of_coeff_nonneg (hcoeff (n + 1)), hlw.2.2⟩
  have hNRR : ∀ n, (P n).IsNonposRealRooted := by
    intro n
    induction n with
    | zero =>
      exact ((isPosLeadRealRooted_iff _).mpr ⟨hP0, hlead 0⟩).isNonposRealRooted_of_coeff_nonneg
        (hcoeff 0)
    | succ n ih => exact (hstep n ih).1
  exact fun n ↦ ⟨hNRR n, (hstep n (hNRR n)).2⟩

/-- Real-rootedness projection of Liu–Wang's differential-recurrence theorem. -/
theorem isNonposRealRooted_of_differentialRecurrence
    {P : ℕ → ℝ[X]} {a b c d : ℕ → ℝ}
    (hP0 : (P 0).Splits)
    (hcoeff : ∀ n k, 0 ≤ (P n).coeff k)
    (hdeg : ∀ n, (P (n + 1)).natDegree = (P n).natDegree + 1)
    (hrec : ∀ n, P (n + 1) = (C (a (n + 1)) * X + C (b (n + 1))) * P n +
      X * (C (c (n + 1)) * X + C (d (n + 1))) * (P n).derivative)
    (hc : ∀ n, c (n + 1) ≤ 0)
    (hd : ∀ n, 0 ≤ d (n + 1)) (n : ℕ) :
    (P n).IsNonposRealRooted :=
  (isNonposRealRooted_and_brandenInterlaces_of_differentialRecurrence
    hP0 hcoeff hdeg hrec hc hd n).1

/-- Splitting projection of Liu–Wang's differential-recurrence theorem. -/
theorem splits_of_differentialRecurrence
    {P : ℕ → ℝ[X]} {a b c d : ℕ → ℝ}
    (hP0 : (P 0).Splits)
    (hcoeff : ∀ n k, 0 ≤ (P n).coeff k)
    (hdeg : ∀ n, (P (n + 1)).natDegree = (P n).natDegree + 1)
    (hrec : ∀ n, P (n + 1) = (C (a (n + 1)) * X + C (b (n + 1))) * P n +
      X * (C (c (n + 1)) * X + C (d (n + 1))) * (P n).derivative)
    (hc : ∀ n, c (n + 1) ≤ 0)
    (hd : ∀ n, 0 ≤ d (n + 1)) (n : ℕ) :
    (P n).Splits :=
  (isNonposRealRooted_of_differentialRecurrence hP0 hcoeff hdeg hrec hc hd n).splits

/-- Interlacing projection of Liu–Wang's differential-recurrence theorem. -/
theorem brandenInterlaces_of_differentialRecurrence
    {P : ℕ → ℝ[X]} {a b c d : ℕ → ℝ}
    (hP0 : (P 0).Splits)
    (hcoeff : ∀ n k, 0 ≤ (P n).coeff k)
    (hdeg : ∀ n, (P (n + 1)).natDegree = (P n).natDegree + 1)
    (hrec : ∀ n, P (n + 1) = (C (a (n + 1)) * X + C (b (n + 1))) * P n +
      X * (C (c (n + 1)) * X + C (d (n + 1))) * (P n).derivative)
    (hc : ∀ n, c (n + 1) ≤ 0)
    (hd : ∀ n, 0 ≤ d (n + 1)) (n : ℕ) :
    (P n).BrandenInterlaces (P (n + 1)) :=
  (isNonposRealRooted_and_brandenInterlaces_of_differentialRecurrence
    hP0 hcoeff hdeg hrec hc hd n).2

/-- Sharpness of the base-case splitting hypothesis `(P 0).Splits`: the sequence
`P n = X ^ n * (X ^ 2 + 1)` satisfies all remaining hypotheses of Liu–Wang's differential
recurrence with `a = 1`, `b = c = d = 0`, yet no `P n` splits over `ℝ`. -/
theorem exists_differentialRecurrence_not_splits_without_base :
    ∃ (P : ℕ → ℝ[X]) (a b c d : ℕ → ℝ),
      (∀ n k, 0 ≤ (P n).coeff k) ∧
      (∀ n, (P (n + 1)).natDegree = (P n).natDegree + 1) ∧
      (∀ n, P (n + 1) = (C (a (n + 1)) * X + C (b (n + 1))) * P n +
        X * (C (c (n + 1)) * X + C (d (n + 1))) * (P n).derivative) ∧
      (∀ n, c (n + 1) ≤ 0) ∧
      (∀ n, 0 ≤ d (n + 1)) ∧
      ∀ n, ¬ (P n).Splits := by
  let q : ℝ[X] := X ^ 2 + 1
  have hq_monic : q.Monic := by
    simpa [q] using (monic_X_pow (R := ℝ) 2).add_of_left (by simp)
  have hq_ne : q ≠ 0 := hq_monic.ne_zero
  have hq_deg : q.natDegree = 2 := by
    have : (1 : ℝ[X]).natDegree < (X ^ 2 : ℝ[X]).natDegree := by simp
    simp [q, natDegree_add_eq_left_of_natDegree_lt this]
  refine ⟨fun n ↦ X ^ n * q, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, ?_, ?_, ?_,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl, ?_⟩
  · intro n k
    refine coeff_mul_nonneg ?_ ?_ k
    · intro j
      rw [coeff_X_pow]
      split_ifs <;> positivity
    · intro j
      simp only [q, coeff_add, coeff_X_pow, coeff_one]
      split_ifs <;> positivity
  · intro n
    have hne : ∀ m, (X ^ m : ℝ[X]) ≠ 0 := fun m ↦ pow_ne_zero m X_ne_zero
    rw [natDegree_mul (hne (n + 1)) hq_ne, natDegree_mul (hne n) hq_ne,
      natDegree_X_pow, natDegree_X_pow, hq_deg]
  · intro n
    simp only [map_one, map_zero, one_mul, add_zero, zero_mul, mul_zero]
    rw [pow_succ', mul_assoc]
  · intro n hsp
    have hne : X ^ n * q ≠ 0 := mul_ne_zero (pow_ne_zero n X_ne_zero) hq_ne
    have hq_sp : q.Splits := hsp.of_dvd hne (dvd_mul_left q (X ^ n))
    exact not_isPosLeadRealRooted_X_sq_add_one
      ((isPosLeadRealRooted_iff q).mpr ⟨hq_sp, by rw [hq_monic.leadingCoeff]; exact zero_lt_one⟩)

end DifferentialRecurrence

/-! ### Positive-root factorization -/

section PositiveFactorization

private lemma isNonposRealRooted_one_add_C_mul_X {t : ℝ} (ht : 0 < t) :
    (1 + C t * X).IsNonposRealRooted := by
  have heq : (1 + C t * X : ℝ[X]) = C t * (X + C t⁻¹) := by
    rw [mul_add, ← C_mul, mul_inv_cancel₀ ht.ne', map_one, add_comm]
  rw [heq]
  exact isNonposRealRooted_mul (isNonposRealRooted_C_of_pos ht)
    (isNonposRealRooted_X_add_C_of_nonneg (inv_nonneg.mpr ht.le))

/-- Any finite product `∏ i ∈ s, (1 + C (r i) * X)` with strictly positive parameters `r i > 0`
is nonpositive real-rooted. -/
theorem isNonposRealRooted_prod_one_add_C_mul_X {ι : Type*} (s : Finset ι) {r : ι → ℝ}
    (hr : ∀ i ∈ s, 0 < r i) :
    (∏ i ∈ s, (1 + C (r i) * X)).IsNonposRealRooted := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isNonposRealRooted_mul
      (isNonposRealRooted_one_add_C_mul_X (hr a (mem_insert_self a s)))
      (ih fun i hi ↦ hr i (mem_insert_of_mem hi))

private lemma list_map_prod_eq_fin_prod {α β : Type*} [CommMonoid β] (l : List α) (g : α → β) :
    (l.map g).prod = ∏ i : Fin l.length, g l[i] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Fin.prod_univ_succ]
    rw [ih]
    rfl

/-- Positive-root factorization: every nonpositive real-rooted polynomial `f ∈ ℝ[X]` with
`f(0) = 1` factors as `∏ i : Fin f.natDegree, (1 + C (r i) * X)` with strictly positive
parameters `r i > 0`. -/
theorem exists_pos_factors_of_isNonposRealRooted_eval_zero_one {f : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hf0 : f.eval 0 = 1) :
    ∃ r : Fin f.natDegree → ℝ,
      (∀ i, 0 < r i) ∧ f = ∏ i : Fin f.natDegree, (1 + C (r i) * X) := by
  have hlen : f.sortedRootsDesc.length = f.natDegree :=
    length_sortedRootsDesc_of_splits hf.splits
  let e : Fin f.natDegree ≃ Fin f.sortedRootsDesc.length := finCongr hlen.symm
  let a : Fin f.natDegree → ℝ := fun i ↦ -f.sortedRootsDesc[e i]
  have ha_pos : ∀ i, 0 < a i := by
    intro i
    have hmem : f.sortedRootsDesc[e i] ∈ f.roots :=
      (mem_sortedRootsDesc).mp (List.getElem_mem _)
    have hle : f.sortedRootsDesc[e i] ≤ 0 := hf.root_le_zero hmem
    have hne : f.sortedRootsDesc[e i] ≠ 0 := by
      intro h0
      have hev : f.eval f.sortedRootsDesc[e i] = 0 := isRoot_of_mem_roots hmem
      rw [h0] at hev
      linarith
    have hlt : f.sortedRootsDesc[e i] < 0 := lt_of_le_of_ne hle hne
    dsimp only [a]
    linarith
  let r : Fin f.natDegree → ℝ := fun i ↦ (a i)⁻¹
  have hr_pos : ∀ i, 0 < r i := fun i ↦ inv_pos.mpr (ha_pos i)
  refine ⟨r, hr_pos, ?_⟩
  have hprod_roots : (f.roots.map fun x ↦ X - C x).prod =
      ∏ i : Fin f.natDegree, (X + C (a i)) := by
    rw [← coe_sortedRootsDesc f, Multiset.map_coe, Multiset.prod_coe,
      list_map_prod_eq_fin_prod]
    rw [← e.prod_comp (fun j : Fin f.sortedRootsDesc.length ↦ X - C f.sortedRootsDesc[j])]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [a, sub_eq_add_neg]
  have hfactor : ∀ i : Fin f.natDegree,
      X + C (a i) = C (a i) * (1 + C (r i) * X) := by
    intro i
    rw [mul_add, mul_one, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (ha_pos i).ne',
      map_one, one_mul, add_comm]
  have hf_eq : f = C (f.leadingCoeff * ∏ i : Fin f.natDegree, a i) *
      ∏ i : Fin f.natDegree, (1 + C (r i) * X) := by
    calc f = C f.leadingCoeff * (f.roots.map fun x ↦ X - C x).prod :=
          hf.splits.eq_prod_roots
      _ = C f.leadingCoeff * ∏ i : Fin f.natDegree, (X + C (a i)) := by rw [hprod_roots]
      _ = C f.leadingCoeff * ∏ i : Fin f.natDegree, (C (a i) * (1 + C (r i) * X)) := by
          congr 1; exact Finset.prod_congr rfl fun i _ ↦ hfactor i
      _ = C f.leadingCoeff * ((∏ i : Fin f.natDegree, C (a i)) *
            ∏ i : Fin f.natDegree, (1 + C (r i) * X)) := by
          rw [Finset.prod_mul_distrib]
      _ = C (f.leadingCoeff * ∏ i : Fin f.natDegree, a i) *
            ∏ i : Fin f.natDegree, (1 + C (r i) * X) := by
          rw [← mul_assoc, ← map_prod, ← C_mul]
  have hconst : f.leadingCoeff * ∏ i : Fin f.natDegree, a i = 1 := by
    have hev := congr_arg (eval 0) hf_eq
    rw [hf0] at hev
    simp only [eval_mul, eval_C, eval_prod, eval_add, eval_one, eval_X, mul_zero, add_zero,
      Finset.prod_const_one, mul_one] at hev
    exact hev.symm
  conv_lhs => rw [hf_eq]
  rw [hconst, map_one, one_mul]

end PositiveFactorization

/-! ### Fisk's iterated root-deletion polynomials and recurrence -/

section RootDeletion

variable {R : Type*} [CommRing R]

/-- Given parameters `r : Fin n → R` and a deleted index set `I : Finset (Fin n)`, the
root-deletion polynomial `∏ i ∈ Iᶜ, (1 + C (r i) * X)`. -/
noncomputable def rootDeletionPoly {n : ℕ} (r : Fin n → R) (I : Finset (Fin n)) : R[X] :=
  ∏ i ∈ Iᶜ, (1 + C (r i) * X)

/-- Given parameters `r : Fin n → R` and an index set `I : Finset (Fin n)`, the complementary
factor polynomial `∏ i ∈ I, (1 + C (r i) * X)`. -/
noncomputable def rootDeletionFactor {n : ℕ} (r : Fin n → R) (I : Finset (Fin n)) : R[X] :=
  ∏ i ∈ I, (1 + C (r i) * X)

/-- Given parameters `r : Fin n → R` and a deleted index set `I : Finset (Fin n)`, the
root-deletion weight `∏ i ∈ I, (1 + r i)`. -/
def rootDeletionWeight {n : ℕ} (r : Fin n → R) (I : Finset (Fin n)) : R :=
  ∏ i ∈ I, (1 + r i)

/-- Fisk's `j`-th weighted root-deletion sum
`∑_{|I| = j} C (∏ i ∈ I, (1 + r i)) * ∏ i ∈ Iᶜ, (1 + C (r i) * X)`. -/
noncomputable def rootDeletionSum {n : ℕ} (r : Fin n → R) (j : ℕ) : R[X] :=
  ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
    C (rootDeletionWeight r I) * rootDeletionPoly r I

/-- Definitional unfolding lemma for `Polynomial.rootDeletionPoly`. -/
theorem rootDeletionPoly_def {n : ℕ} (r : Fin n → R) (I : Finset (Fin n)) :
    rootDeletionPoly r I = ∏ i ∈ Iᶜ, (1 + C (r i) * X) := by rfl

/-- Definitional unfolding lemma for `Polynomial.rootDeletionFactor`. -/
theorem rootDeletionFactor_def {n : ℕ} (r : Fin n → R) (I : Finset (Fin n)) :
    rootDeletionFactor r I = ∏ i ∈ I, (1 + C (r i) * X) := by rfl

/-- Definitional unfolding lemma for `Polynomial.rootDeletionWeight`. -/
theorem rootDeletionWeight_def {n : ℕ} (r : Fin n → R) (I : Finset (Fin n)) :
    rootDeletionWeight r I = ∏ i ∈ I, (1 + r i) := by rfl

/-- Definitional unfolding lemma for `Polynomial.rootDeletionSum`. -/
theorem rootDeletionSum_def {n : ℕ} (r : Fin n → R) (j : ℕ) :
    rootDeletionSum r j =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        C (rootDeletionWeight r I) * rootDeletionPoly r I := by rfl

/-- Deleting no indices yields the full product `∏ i, (1 + C (r i) * X)`. -/
@[simp]
theorem rootDeletionPoly_empty {n : ℕ} (r : Fin n → R) :
    rootDeletionPoly r ∅ = ∏ i : Fin n, (1 + C (r i) * X) := by
  simp [rootDeletionPoly_def]

/-- Deleting all indices yields the constant polynomial `1`. -/
@[simp]
theorem rootDeletionPoly_univ {n : ℕ} (r : Fin n → R) :
    rootDeletionPoly r Finset.univ = 1 := by
  simp [rootDeletionPoly_def]

/-- The empty root-deletion factor is `1`. -/
@[simp]
theorem rootDeletionFactor_empty {n : ℕ} (r : Fin n → R) :
    rootDeletionFactor r ∅ = 1 := by
  simp [rootDeletionFactor_def]

/-- The full root-deletion factor is `∏ i, (1 + C (r i) * X)`. -/
@[simp]
theorem rootDeletionFactor_univ {n : ℕ} (r : Fin n → R) :
    rootDeletionFactor r Finset.univ = ∏ i : Fin n, (1 + C (r i) * X) := by
  simp [rootDeletionFactor_def]

/-- The empty root-deletion weight is `1`. -/
@[simp]
theorem rootDeletionWeight_empty {n : ℕ} (r : Fin n → R) :
    rootDeletionWeight r ∅ = 1 := by
  simp [rootDeletionWeight_def]

/-- The `0`-th root-deletion sum is the full polynomial `rootDeletionPoly r ∅`. -/
@[simp]
theorem rootDeletionSum_zero {n : ℕ} (r : Fin n → R) :
    rootDeletionSum r 0 = rootDeletionPoly r ∅ := by
  simp [rootDeletionSum_def]

/-- For `j > n`, the `j`-th root-deletion sum vanishes. -/
@[simp]
theorem rootDeletionSum_of_gt {n : ℕ} (r : Fin n → R) {j : ℕ} (hj : n < j) :
    rootDeletionSum r j = 0 := by
  rw [rootDeletionSum_def, Finset.powersetCard_eq_empty.mpr (by simpa using hj),
    Finset.sum_empty]

/-- Every root-deletion polynomial evaluates to `1` at `0`. -/
@[simp]
theorem eval_zero_rootDeletionPoly {n : ℕ} (r : Fin n → R) (I : Finset (Fin n)) :
    (rootDeletionPoly r I).eval 0 = 1 := by
  simp [rootDeletionPoly_def, eval_prod]

/-- Every root-deletion factor evaluates to `1` at `0`. -/
@[simp]
theorem eval_zero_rootDeletionFactor {n : ℕ} (r : Fin n → R) (I : Finset (Fin n)) :
    (rootDeletionFactor r I).eval 0 = 1 := by
  simp [rootDeletionFactor_def, eval_prod]

/-- Multiplying the root-deletion polynomial by its complementary factor recovers the full
product `rootDeletionPoly r ∅`. -/
theorem rootDeletionPoly_mul_rootDeletionFactor {n : ℕ} (r : Fin n → R) (I : Finset (Fin n)) :
    rootDeletionPoly r I * rootDeletionFactor r I = rootDeletionPoly r ∅ := by
  have hunion : Iᶜ ∪ I = Finset.univ := by
    ext x
    simp
  rw [rootDeletionPoly_def, rootDeletionFactor_def, rootDeletionPoly_empty,
    ← Finset.prod_union disjoint_compl_left, hunion]

/-- For nested index sets `I ⊆ U`, the polynomial `rootDeletionPoly r I` factors as
`rootDeletionPoly r U * rootDeletionFactor r (U \ I)`. -/
theorem rootDeletionPoly_eq_mul_of_subset {n : ℕ} (r : Fin n → R) {I U : Finset (Fin n)}
    (hIU : I ⊆ U) :
    rootDeletionPoly r I = rootDeletionPoly r U * rootDeletionFactor r (U \ I) := by
  rw [rootDeletionPoly_def, rootDeletionPoly_def, rootDeletionFactor_def]
  have hdisj : Disjoint Uᶜ (U \ I) :=
    Finset.disjoint_left.mpr fun x hxU hxUI ↦ (Finset.mem_compl.mp hxU) (Finset.mem_sdiff.mp hxUI).1
  have hunion : Uᶜ ∪ (U \ I) = Iᶜ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff]
    constructor
    · rintro (hxU | ⟨_, hxI⟩)
      · exact fun hxI ↦ hxU (hIU hxI)
      · exact hxI
    · intro hxI
      by_cases hxU : x ∈ U
      · exact Or.inr ⟨hxU, hxI⟩
      · exact Or.inl hxU
  rw [← Finset.prod_union hdisj, hunion]

/-- Insertion formula for `rootDeletionFactor`. -/
theorem rootDeletionFactor_insert {n : ℕ} (r : Fin n → R) {i : Fin n} {I : Finset (Fin n)}
    (hi : i ∉ I) :
    rootDeletionFactor r (insert i I) = (1 + C (r i) * X) * rootDeletionFactor r I := by
  rw [rootDeletionFactor_def, rootDeletionFactor_def, Finset.prod_insert hi]

/-- Insertion formula for `rootDeletionWeight`. -/
theorem rootDeletionWeight_insert {n : ℕ} (r : Fin n → R) {i : Fin n} {I : Finset (Fin n)}
    (hi : i ∉ I) :
    rootDeletionWeight r (insert i I) = (1 + r i) * rootDeletionWeight r I := by
  rw [rootDeletionWeight_def, rootDeletionWeight_def, Finset.prod_insert hi]

/-- Splitting off a single factor `(1 + C (r i) * X)` from `rootDeletionPoly r I` when
`i ∉ I`. -/
theorem rootDeletionPoly_eq_mul_insert {n : ℕ} (r : Fin n → R) {i : Fin n} {I : Finset (Fin n)}
    (hi : i ∉ I) :
    rootDeletionPoly r I = (1 + C (r i) * X) * rootDeletionPoly r (insert i I) := by
  have hsub : I ⊆ insert i I := Finset.subset_insert i I
  rw [rootDeletionPoly_eq_mul_of_subset r hsub, mul_comm]
  congr 1
  have hsdiff : insert i I \ I = {i} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hxI, hnot⟩
      · rfl
      · exact absurd hxI hnot
    · rintro rfl
      exact ⟨Or.inl rfl, hi⟩
  rw [hsdiff, rootDeletionFactor_def, Finset.prod_singleton]

/-- Every root-deletion polynomial with strictly positive real parameters is nonpositive
real-rooted. -/
theorem isNonposRealRooted_rootDeletionPoly {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (I : Finset (Fin n)) :
    (rootDeletionPoly r I).IsNonposRealRooted := by
  rw [rootDeletionPoly_def]
  exact isNonposRealRooted_prod_one_add_C_mul_X Iᶜ fun i _ ↦ hr i

/-- Every root-deletion factor with strictly positive real parameters is nonpositive
real-rooted. -/
theorem isNonposRealRooted_rootDeletionFactor {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (I : Finset (Fin n)) :
    (rootDeletionFactor r I).IsNonposRealRooted := by
  rw [rootDeletionFactor_def]
  exact isNonposRealRooted_prod_one_add_C_mul_X I fun i _ ↦ hr i

private lemma derivative_prod_one_add_C_mul_X {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (r : ι → R) :
    (∏ i ∈ s, (1 + C (r i) * X)).derivative =
      ∑ i ∈ s, C (r i) * ∏ k ∈ s.erase i, (1 + C (r k) * X) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, ih]
    have hd : (1 + C (r a) * X).derivative = C (r a) := by simp
    rw [hd, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    have hna : a ∉ s.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert hna]
    ring

private lemma derivative_rootDeletionPoly {n : ℕ} (r : Fin n → R) (I : Finset (Fin n)) :
    (rootDeletionPoly r I).derivative =
      ∑ i ∈ Iᶜ, C (r i) * rootDeletionPoly r (insert i I) := by
  rw [rootDeletionPoly_def, derivative_prod_one_add_C_mul_X]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  congr 1
  rw [rootDeletionPoly_def]
  congr 1
  ext k
  simp [Finset.mem_erase, Finset.mem_compl]

private lemma sum_powersetCard_insert {M : Type*} [AddCommMonoid M] {n : ℕ}
    (j : ℕ) (F : Finset (Fin n) → M) :
    ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∑ i ∈ Iᶜ, F (insert i I) =
      (j + 1) • ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (j + 1), F J := by
  have hlhs : ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j, ∑ i ∈ Iᶜ, F (insert i I) =
      ∑ p ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).sigma (fun I ↦ Iᶜ),
        F (insert p.2 p.1) := by
    rw [Finset.sum_sigma']
  have hrhs : (j + 1) • ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (j + 1), F J =
      ∑ q ∈ ((Finset.univ : Finset (Fin n)).powersetCard (j + 1)).sigma (fun J ↦ J), F q.1 := by
    rw [Finset.sum_sigma, Finset.smul_sum]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have hcard : J.card = j + 1 := (Finset.mem_powersetCard.mp hJ).2
    dsimp only
    rw [Finset.sum_const, hcard]
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_compl] at hp ⊢
    exact ⟨by rw [Finset.card_insert_of_notMem hp.2, hp.1], Finset.mem_insert_self p.2 p.1⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_compl] at hp₁ hp₂
    cases p₁ with | mk I₁ i₁ =>
    cases p₂ with | mk I₂ i₂ =>
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hins, rfl⟩
    have hI : I₁ = I₂ := by
      have := congr_arg (fun s : Finset (Fin n) ↦ s.erase i₁) hins
      simpa [Finset.erase_insert hp₁.2, Finset.erase_insert hp₂.2] using this
    subst hI
    rfl
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hq
    refine ⟨⟨q.1.erase q.2, q.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_compl, Finset.mem_erase, not_and]
      exact ⟨by rw [Finset.card_erase_of_mem hq.2, hq.1]; omega, fun h _ ↦ h rfl⟩
    · simp [Finset.insert_erase hq.2]

/-- Fisk's iterated root-deletion differential recurrence over any commutative ring `R`: for all
`j : ℕ`,
`((j + 1 : ℕ) : R) * G_{j+1}(X) = ((n - j : ℕ) : R) * G_j(X) + (1 - X) * G_j'(X)`
(where both sides vanish identically whenever `j > n`). -/
theorem rootDeletionSum_succ_eq {n : ℕ} (r : Fin n → R) (j : ℕ) :
    C ((j + 1 : ℕ) : R) * rootDeletionSum r (j + 1) =
      C ((n - j : ℕ) : R) * rootDeletionSum r j + (1 - X) * (rootDeletionSum r j).derivative := by
  have hterm : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
      C ((n - j : ℕ) : R) * (C (rootDeletionWeight r I) * rootDeletionPoly r I) +
        (1 - X) * (C (rootDeletionWeight r I) * rootDeletionPoly r I).derivative =
      ∑ i ∈ Iᶜ, C (rootDeletionWeight r (insert i I)) * rootDeletionPoly r (insert i I) := by
    intro I hI
    have hcard : I.card = j := (Finset.mem_powersetCard.mp hI).2
    have hcompl_card : Iᶜ.card = n - j := by
      rw [Finset.card_compl, Fintype.card_fin, hcard]
    have hsum_const : C ((n - j : ℕ) : R) * (C (rootDeletionWeight r I) * rootDeletionPoly r I) =
        ∑ _i ∈ Iᶜ, C (rootDeletionWeight r I) * rootDeletionPoly r I := by
      rw [Finset.sum_const, hcompl_card, nsmul_eq_mul, C_eq_natCast]
    have hderiv_term :
        (1 - X) * (C (rootDeletionWeight r I) * rootDeletionPoly r I).derivative =
          ∑ i ∈ Iᶜ, (1 - X) * (C (rootDeletionWeight r I) *
            (C (r i) * rootDeletionPoly r (insert i I))) := by
      rw [derivative_C_mul, derivative_rootDeletionPoly, Finset.mul_sum, Finset.mul_sum]
    rw [hsum_const, hderiv_term, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hni : i ∉ I := Finset.mem_compl.mp hi
    rw [rootDeletionPoly_eq_mul_insert r hni, rootDeletionWeight_insert r hni, map_mul, map_add,
      map_one]
    ring
  have hsum : C ((n - j : ℕ) : R) * rootDeletionSum r j +
      (1 - X) * (rootDeletionSum r j).derivative =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        ∑ i ∈ Iᶜ, C (rootDeletionWeight r (insert i I)) * rootDeletionPoly r (insert i I) := by
    rw [rootDeletionSum_def, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hterm
  rw [hsum, sum_powersetCard_insert j (fun J ↦ C (rootDeletionWeight r J) * rootDeletionPoly r J),
    nsmul_eq_mul, C_eq_natCast, rootDeletionSum_def]

/-- First-step specialization (`j = 0`) of Fisk's root-deletion recurrence. -/
theorem rootDeletionSum_one_eq {n : ℕ} (r : Fin n → R) :
    rootDeletionSum r 1 =
      C (n : R) * rootDeletionPoly r ∅ + (1 - X) * (rootDeletionPoly r ∅).derivative := by
  simpa using rootDeletionSum_succ_eq r 0

/-- Second-step specialization (`j = 1`) of Fisk's root-deletion recurrence, valid for all `n`. -/
theorem two_mul_rootDeletionSum_two_eq {n : ℕ} (r : Fin n → R) :
    C (2 : R) * rootDeletionSum r 2 =
      C ((n - 1 : ℕ) : R) * rootDeletionSum r 1 + (1 - X) * (rootDeletionSum r 1).derivative := by
  have h := rootDeletionSum_succ_eq r 1
  simpa [Nat.cast_ofNat] using h

end RootDeletion

end Polynomial
