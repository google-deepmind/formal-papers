module

public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Even--Odd Alternation, Best Rational Approximations, and Vahlen--Borel Theorems

For regular continued fractions over a strictly ordered field, positive partial denominators force
strictly positive denominator continuants and split the convergents into a monotone even
subsequence and an antitone odd subsequence. Over a strictly ordered floor field, `GenContFract.of`
brackets the target value between even and odd convergents, yields the Lagrange--Khinchin best
approximation characterization, and satisfies Vahlen's and Borel's quadratic error bounds, all
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.GenContFract.IsBestApproxFirstKind`, `PaperLib.GenContFract.IsBestApproxSecondKind`:
  best rational approximations of the first and second kinds.

## Main results

* `PaperLib.ContFract.zero_le_contsAux_b`, `PaperLib.ContFract.dens_pos`,
  `PaperLib.ContFract.dens_ne_zero`, `PaperLib.ContFract.convs_succ_sub_convs`,
  `PaperLib.ContFract.convs_add_two_sub_convs`, `PaperLib.ContFract.monotone_convs_even`,
  `PaperLib.ContFract.antitone_convs_odd`, `PaperLib.ContFract.convs_even_le_odd`,
  `PaperLib.ContFract.convs_even_lt_even_succ_iff`,
  `PaperLib.ContFract.convs_odd_succ_lt_odd_iff`, `PaperLib.ContFract.convs_even_lt_odd_iff`:
  denominator positivity, increments, and even--odd alternation.
* `PaperLib.GenContFract.of_convs_even_le`, `PaperLib.GenContFract.le_of_convs_odd`,
  `PaperLib.GenContFract.of_convs_even_lt_iff`, `PaperLib.GenContFract.lt_of_convs_odd_iff`,
  `PaperLib.GenContFract.sub_of_convs_mul_sub_of_convs_succ_nonpos`,
  `PaperLib.GenContFract.abs_sub_of_convs_add_abs_sub_of_convs_succ`,
  `PaperLib.GenContFract.abs_dens_mul_sub_nums_succ_lt`:
  bracketing, error partition, and linear decay.
* `PaperLib.GenContFract.IsBestApproxSecondKind.coprime`,
  `PaperLib.GenContFract.IsBestApproxSecondKind.isCoprime`,
  `PaperLib.GenContFract.IsBestApproxSecondKind.isBestApproxFirstKind`,
  `PaperLib.GenContFract.abs_dens_mul_sub_nums_le_of_lt_dens_succ`,
  `PaperLib.GenContFract.abs_dens_mul_sub_nums_lt_of_lt_dens_succ`,
  `PaperLib.GenContFract.isBestApproxSecondKind_of_nums_dens`,
  `PaperLib.GenContFract.isBestApproxFirstKind_of_nums_dens`,
  `PaperLib.GenContFract.isBestApproxSecondKind_floor_one_iff`,
  `PaperLib.GenContFract.exists_nums_dens_eq_of_isBestApproxSecondKind`:
  best rational approximations and Lagrange--Khinchin characterization, with witnesses
  `PaperLib.GenContFract.isBestApproxSecondKind_seven_tenths_two_three`,
  `PaperLib.GenContFract.isBestApproxFirstKind_seven_tenths_one_two`,
  `PaperLib.GenContFract.not_isBestApproxFirstKind_seven_tenths_zero_one`, and
  `PaperLib.GenContFract.not_isBestApproxFirstKind_zero_zero_two` on `ℚ`.
* `PaperLib.GenContFract.vahlen_of_convs`, `PaperLib.GenContFract.borel_of_convs`,
  `PaperLib.Real.infinite_image_convergent_abs_sub_lt_one_div_sqrt_five_mul_den_sq`,
  `PaperLib.Real.infinite_convergent_abs_sub_lt_one_div_sqrt_five_mul_den_sq`:
  Vahlen and Borel theorems.

## References

* A. Ya. Khinchin, *Continued Fractions*, University of Chicago Press, 1963.
* C. D. Olds, *Continued Fractions*, Mathematical Association of America, 1963,
  `ISBN 978-0-88385-926-1`, `doi:10.5948/upo9780883859261`.
* P. Flajolet, *Combinatorial aspects of continued fractions*, Discrete Mathematics 32 (1980),
  125–161, `doi:10.1016/0012-365x(80)90050-3`.
* J. Wu, *A remark on the growth of the denominators of convergents*, Monatshefte für Mathematik
  147 (2006), no. 3, 259–264, `doi:10.1007/s00605-005-0356-6`.
* Dan S. Borgnia, Ashvin Vishwanath, Robert-Jan Slager, *Rational Approximations of
  Quasi-Periodic Problems via Projected Green's Functions*, arXiv:2109.13933 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace ContFract
section Alternation
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-- Every auxiliary denominator continuant `Bₙ₋₁` of `c : ContFract K` is nonnegative. -/
theorem zero_le_contsAux_b (c : _root_.ContFract K) (n : ℕ) :
    0 ≤ ((c : GenContFract K).contsAux n).b := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  match n with
  | 0 => simp [GenContFract.zeroth_contAux_eq_one_zero]
  | 1 => simp [GenContFract.first_contAux_eq_h_one]
  | n + 2 =>
    rcases hs : (c : GenContFract K).s.get? n with _ | gp
    · exact GenContFract.contsAux_stable_step_of_terminated (g := (c : GenContFract K)) hs ▸
        ih (n + 1) (by omega)
    · have ha := (c : SimpContFract K).property n gp.a (GenContFract.partNum_eq_s_a hs)
      have hb := c.property n gp.b (GenContFract.partDen_eq_s_b hs)
      have h0 := ih n (by omega); have h1 := ih (n + 1) (by omega)
      rw [GenContFract.contsAux_recurrence hs rfl rfl, ha]; dsimp only; positivity

/-- Every denominator continuant `Bₙ` of `c : ContFract K` is strictly positive. -/
theorem dens_pos (c : _root_.ContFract K) (n : ℕ) : 0 < (c : GenContFract K).dens n := by
  induction n with
  | zero => simp [GenContFract.zeroth_den_eq_one]
  | succ n ih =>
    rcases hs : (c : GenContFract K).s.get? n with _ | gp
    · rwa [GenContFract.dens_stable_of_terminated n.le_succ hs]
    · have ha := (c : SimpContFract K).property n gp.a (GenContFract.partNum_eq_s_a hs)
      have hb := c.property n gp.b (GenContFract.partDen_eq_s_b hs)
      have hprev := zero_le_contsAux_b c n
      rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux,
        GenContFract.contsAux_recurrence hs rfl rfl, ha]
      rw [GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux] at ih
      dsimp only; positivity

/-- Every denominator continuant `Bₙ` of `c : ContFract K` is nonzero. -/
theorem dens_ne_zero (c : _root_.ContFract K) (n : ℕ) : (c : GenContFract K).dens n ≠ 0 :=
  (dens_pos c n).ne'

/-- If a regular continued fraction `c` has not terminated at index `n`, its one-step convergent
difference satisfies `Cₙ₊₁ - Cₙ = (-1) ^ n / (Bₙ Bₙ₊₁)`. -/
theorem convs_succ_sub_convs {c : _root_.ContFract K} {n : ℕ}
    (hn : ¬(c : GenContFract K).TerminatedAt n) :
    (c : GenContFract K).convs (n + 1) - (c : GenContFract K).convs n =
      (-1) ^ n / ((c : GenContFract K).dens n * (c : GenContFract K).dens (n + 1)) := by
  have hdet := (c : SimpContFract K).determinant hn
  have hB₀ := dens_ne_zero c n; have hB₁ := dens_ne_zero c (n + 1)
  rw [GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den,
    div_sub_div _ _ hB₁ hB₀, div_eq_div_iff (mul_ne_zero hB₁ hB₀) (mul_ne_zero hB₀ hB₁)]
  linear_combination -hdet * (c : GenContFract K).dens n * (c : GenContFract K).dens (n + 1)

/-- If a regular continued fraction `c` has `(n + 1)`-st partial denominator `b`, its two-step
convergent difference satisfies `Cₙ₊₂ - Cₙ = (-1) ^ n * b / (Bₙ Bₙ₊₂)`. -/
theorem convs_add_two_sub_convs {c : _root_.ContFract K} {n : ℕ} {b : K}
    (hb : (c : GenContFract K).partDens.get? (n + 1) = some b) :
    (c : GenContFract K).convs (n + 2) - (c : GenContFract K).convs n =
      (-1) ^ n * b / ((c : GenContFract K).dens n * (c : GenContFract K).dens (n + 2)) := by
  obtain ⟨gp, hs, rfl⟩ := GenContFract.exists_s_b_of_partDen hb
  have ha := (c : SimpContFract K).property (n + 1) gp.a (GenContFract.partNum_eq_s_a hs)
  have hn1 : ¬(c : GenContFract K).TerminatedAt (n + 1) := by
    rw [GenContFract.terminatedAt_iff_s_none, hs]; exact Option.some_ne_none _
  have hdet := (c : SimpContFract K).determinant (mt (GenContFract.terminated_stable n.le_succ) hn1)
  have hnum := GenContFract.nums_recurrence hs rfl rfl
  have hden := GenContFract.dens_recurrence hs rfl rfl
  rw [ha, one_mul] at hnum hden
  have hB₀ := dens_ne_zero c n; have hB₂ := dens_ne_zero c (n + 2)
  rw [GenContFract.conv_eq_num_div_den, GenContFract.conv_eq_num_div_den,
    div_sub_div _ _ hB₂ hB₀, div_eq_div_iff (mul_ne_zero hB₂ hB₀) (mul_ne_zero hB₀ hB₂),
    hnum, hden]
  linear_combination -gp.b * hdet *
    (c : GenContFract K).dens n * (gp.b * (c : GenContFract K).dens (n + 1) +
      (c : GenContFract K).dens n)

private lemma convs_even_lt_even_succ_of_not_terminated {c : _root_.ContFract K} {k : ℕ}
    (hk : ¬(c : GenContFract K).TerminatedAt (2 * k)) :
    (c : GenContFract K).convs (2 * k) < (c : GenContFract K).convs (2 * k + 2) := by
  rcases hb : (c : GenContFract K).partDens.get? (2 * k + 1) with _ | b
  · rw [GenContFract.convs_stable_of_terminated (by omega : 2 * k + 1 ≤ 2 * k + 2)
      (GenContFract.terminatedAt_iff_partDen_none.mpr hb)]
    have hstep := convs_succ_sub_convs hk; rw [pow_mul, neg_one_sq, one_pow] at hstep
    linarith [div_pos one_pos (mul_pos (dens_pos c (2 * k)) (dens_pos c (2 * k + 1)))]
  · have hstep := convs_add_two_sub_convs hb; rw [pow_mul, neg_one_sq, one_pow, one_mul] at hstep
    linarith [div_pos (c.property (2 * k + 1) b hb)
      (mul_pos (dens_pos c (2 * k)) (dens_pos c (2 * k + 2)))]

/-- `C₂ₖ < C₂ₖ₊₂` holds iff `c : ContFract K` has not terminated at `2 * k`. -/
@[simp]
theorem convs_even_lt_even_succ_iff (c : _root_.ContFract K) (k : ℕ) :
    (c : GenContFract K).convs (2 * k) < (c : GenContFract K).convs (2 * k + 2) ↔
      ¬(c : GenContFract K).TerminatedAt (2 * k) :=
  ⟨fun h ht ↦ lt_irrefl _
    (GenContFract.convs_stable_of_terminated (by omega : 2 * k ≤ 2 * k + 2) ht ▸ h),
    convs_even_lt_even_succ_of_not_terminated⟩

/-- The even-indexed convergent subsequence `k ↦ C₂ₖ` of `c : ContFract K` is monotone. -/
theorem monotone_convs_even (c : _root_.ContFract K) :
    Monotone fun k ↦ (c : GenContFract K).convs (2 * k) :=
  monotone_nat_of_le_succ fun k ↦ by
    by_cases ht : (c : GenContFract K).TerminatedAt (2 * k)
    · exact (GenContFract.convs_stable_of_terminated (by omega : 2 * k ≤ 2 * (k + 1)) ht).ge
    · simpa only [Nat.mul_add, Nat.mul_one] using (convs_even_lt_even_succ_of_not_terminated ht).le

private lemma convs_odd_succ_lt_odd_of_not_terminated {c : _root_.ContFract K} {k : ℕ}
    (hk : ¬(c : GenContFract K).TerminatedAt (2 * k + 1)) :
    (c : GenContFract K).convs (2 * k + 3) < (c : GenContFract K).convs (2 * k + 1) := by
  have hpow : (-1 : K) ^ (2 * k + 1) = -1 := by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  rcases hb : (c : GenContFract K).partDens.get? ((2 * k + 1) + 1) with _ | b
  · rw [GenContFract.convs_stable_of_terminated (by omega : 2 * k + 2 ≤ 2 * k + 3)
      (GenContFract.terminatedAt_iff_partDen_none.mpr hb)]
    have hstep := convs_succ_sub_convs hk; rw [hpow, neg_div] at hstep
    linarith [div_pos one_pos (mul_pos (dens_pos c (2 * k + 1)) (dens_pos c (2 * k + 2)))]
  · have hstep := convs_add_two_sub_convs hb; rw [hpow, neg_one_mul, neg_div] at hstep
    linarith [div_pos (c.property ((2 * k + 1) + 1) b hb)
      (mul_pos (dens_pos c (2 * k + 1)) (dens_pos c (2 * k + 3)))]

/-- `C₂ₖ₊₃ < C₂ₖ₊₁` holds iff `c : ContFract K` has not terminated at `2 * k + 1`. -/
@[simp]
theorem convs_odd_succ_lt_odd_iff (c : _root_.ContFract K) (k : ℕ) :
    (c : GenContFract K).convs (2 * k + 3) < (c : GenContFract K).convs (2 * k + 1) ↔
      ¬(c : GenContFract K).TerminatedAt (2 * k + 1) :=
  ⟨fun h ht ↦ lt_irrefl _
    (GenContFract.convs_stable_of_terminated (by omega : 2 * k + 1 ≤ 2 * k + 3) ht ▸ h),
    convs_odd_succ_lt_odd_of_not_terminated⟩

/-- The odd-indexed convergent subsequence `k ↦ C₂ₖ₊₁` of `c : ContFract K` is antitone. -/
theorem antitone_convs_odd (c : _root_.ContFract K) :
    Antitone fun k ↦ (c : GenContFract K).convs (2 * k + 1) :=
  antitone_nat_of_succ_le fun k ↦ by
    by_cases ht : (c : GenContFract K).TerminatedAt (2 * k + 1)
    · exact (GenContFract.convs_stable_of_terminated (by omega : 2 * k + 1 ≤ 2 * (k + 1) + 1) ht).le
    · simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using
        (convs_odd_succ_lt_odd_of_not_terminated ht).le

private lemma convs_even_lt_succ_of_not_terminated {c : _root_.ContFract K} {n : ℕ}
    (hn : ¬(c : GenContFract K).TerminatedAt (2 * n)) :
    (c : GenContFract K).convs (2 * n) < (c : GenContFract K).convs (2 * n + 1) := by
  have hstep := convs_succ_sub_convs hn; rw [pow_mul, neg_one_sq, one_pow] at hstep
  linarith [div_pos one_pos (mul_pos (dens_pos c (2 * n)) (dens_pos c (2 * n + 1)))]

private lemma convs_even_le_succ (c : _root_.ContFract K) (n : ℕ) :
    (c : GenContFract K).convs (2 * n) ≤ (c : GenContFract K).convs (2 * n + 1) := by
  by_cases hn : (c : GenContFract K).TerminatedAt (2 * n)
  · exact (GenContFract.convs_stable_of_terminated (by omega) hn).ge
  · exact (convs_even_lt_succ_of_not_terminated hn).le

/-- Every even-indexed convergent of `c : ContFract K` is at most every odd-indexed convergent. -/
theorem convs_even_le_odd (c : _root_.ContFract K) (k m : ℕ) :
    (c : GenContFract K).convs (2 * k) ≤ (c : GenContFract K).convs (2 * m + 1) :=
  (monotone_convs_even c (le_max_left k m)).trans <|
    (convs_even_le_succ c (max k m)).trans (antitone_convs_odd c (le_max_right k m))

/-- `C₂ₖ < C₂ₘ₊₁` holds iff `c : ContFract K` has not terminated at `min (2 * k) (2 * m + 1)`. -/
@[simp]
theorem convs_even_lt_odd_iff (c : _root_.ContFract K) (k m : ℕ) :
    (c : GenContFract K).convs (2 * k) < (c : GenContFract K).convs (2 * m + 1) ↔
      ¬(c : GenContFract K).TerminatedAt (min (2 * k) (2 * m + 1)) := by
  refine ⟨fun h ht ↦ ?_, fun hnt ↦ ?_⟩
  · rw [GenContFract.convs_stable_of_terminated (min_le_left (2 * k) (2 * m + 1)) ht,
      GenContFract.convs_stable_of_terminated (min_le_right (2 * k) (2 * m + 1)) ht] at h
    exact lt_irrefl _ h
  · rcases le_or_gt (2 * k) (2 * m + 1) with hle | hgt
    · rw [min_eq_left hle] at hnt
      rcases eq_or_lt_of_le (show k ≤ m by omega) with rfl | hlt
      · exact convs_even_lt_succ_of_not_terminated hnt
      · exact (convs_even_lt_even_succ_of_not_terminated hnt).trans_le
          ((monotone_convs_even c hlt).trans (convs_even_le_succ c m))
    · rw [min_eq_right hgt.le] at hnt
      have hmk := antitone_convs_odd c (show m + 1 ≤ k by omega)
      exact ((convs_even_le_succ c k).trans hmk).trans_lt
        (convs_odd_succ_lt_odd_of_not_terminated hnt)
end Alternation
end ContFract

namespace GenContFract
open _root_.GenContFract
open _root_.GenContFract (of)
section Bracketing
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
private lemma of_dens_pos (v : K) (n : ℕ) : 0 < (of v).dens n :=
  ContFract.dens_pos (_root_.ContFract.of v) n

private lemma sub_of_convs_pos_or_neg {v : K} {n : ℕ} (hn : ¬(of v).TerminatedAt n) :
    ∃ d : K, 0 < d ∧ v - (of v).convs n = (-1) ^ n / d := by
  obtain ⟨gp, hs⟩ := Option.ne_none_iff_exists'.1 hn
  obtain ⟨ifp', hstream', -⟩ := IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hs
  obtain ⟨ifp, hstream, hfr, -⟩ := IntFractPair.succ_nth_stream_eq_some_iff.1 hstream'
  have hB : 0 < ((of v).contsAux (n + 1)).b := of_dens_pos v n
  have hpB : 0 ≤ ((of v).contsAux n).b := zero_le_of_contsAux_b
  have hfr' : 0 < ifp.fr⁻¹ :=
    inv_pos.2 ((IntFractPair.nth_stream_fr_nonneg hstream).lt_of_ne' hfr)
  exact ⟨((of v).contsAux (n + 1)).b *
    (ifp.fr⁻¹ * ((of v).contsAux (n + 1)).b + ((of v).contsAux n).b), by positivity, by
    rw [sub_convs_eq hstream, ite_eq_right hfr]⟩

private lemma of_convs_even_lt_of_not_terminated {v : K} {k : ℕ}
    (hk : ¬(of v).TerminatedAt (2 * k)) : (of v).convs (2 * k) < v := by
  obtain ⟨d, hd, heq⟩ := sub_of_convs_pos_or_neg hk
  rw [pow_mul, neg_one_sq, one_pow] at heq; linarith [div_pos one_pos hd]

/-- `(of v).convs (2 * k) < v` holds iff `GenContFract.of v` has not terminated at `2 * k`. -/
@[simp]
theorem of_convs_even_lt_iff (v : K) (k : ℕ) :
    (of v).convs (2 * k) < v ↔ ¬(of v).TerminatedAt (2 * k) := by
  refine ⟨fun h ht ↦ ?_, of_convs_even_lt_of_not_terminated⟩
  rw [← of_correctness_of_terminatedAt ht] at h; exact lt_irrefl _ h

/-- Every even-indexed convergent of `GenContFract.of v` is at most `v`. -/
theorem of_convs_even_le (v : K) (k : ℕ) : (of v).convs (2 * k) ≤ v := by
  by_cases ht : (of v).TerminatedAt (2 * k)
  · exact (of_correctness_of_terminatedAt ht).symm.le
  · exact (of_convs_even_lt_of_not_terminated ht).le

private lemma lt_of_convs_odd_of_not_terminated {v : K} {k : ℕ}
    (hk : ¬(of v).TerminatedAt (2 * k + 1)) : v < (of v).convs (2 * k + 1) := by
  obtain ⟨d, hd, heq⟩ := sub_of_convs_pos_or_neg hk
  have hpow : (-1 : K) ^ (2 * k + 1) = -1 := by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hpow, neg_div] at heq; linarith [div_pos one_pos hd]

/-- `v < (of v).convs (2 * k + 1)` holds iff `of v` has not terminated at `2 * k + 1`. -/
@[simp]
theorem lt_of_convs_odd_iff (v : K) (k : ℕ) :
    v < (of v).convs (2 * k + 1) ↔ ¬(of v).TerminatedAt (2 * k + 1) := by
  refine ⟨fun h ht ↦ ?_, lt_of_convs_odd_of_not_terminated⟩
  rw [← of_correctness_of_terminatedAt ht] at h; exact lt_irrefl _ h

/-- Every odd-indexed convergent of `GenContFract.of v` is at least `v`. -/
theorem le_of_convs_odd (v : K) (k : ℕ) : v ≤ (of v).convs (2 * k + 1) := by
  by_cases ht : (of v).TerminatedAt (2 * k + 1)
  · exact (of_correctness_of_terminatedAt ht).le
  · exact (lt_of_convs_odd_of_not_terminated ht).le

/-- Consecutive convergent errors `v - Cₙ` and `v - Cₙ₊₁` of `of v` have opposite signs. -/
theorem sub_of_convs_mul_sub_of_convs_succ_nonpos (v : K) (n : ℕ) :
    (v - (of v).convs n) * (v - (of v).convs (n + 1)) ≤ 0 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (of_convs_even_le v k))
      (sub_nonpos.mpr (le_of_convs_odd v k))
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_convs_odd v k))
      (sub_nonneg.mpr (of_convs_even_le v (k + 1)))

/-- Consecutive approximation errors of `GenContFract.of v` partition `|Cₙ₊₁ - Cₙ|`. -/
theorem abs_sub_of_convs_add_abs_sub_of_convs_succ (v : K) (n : ℕ) :
    |v - (of v).convs n| + |v - (of v).convs (n + 1)| =
      |(of v).convs (n + 1) - (of v).convs n| := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 := of_convs_even_le v k; have h2 := le_of_convs_odd v k
    rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2),
      abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]; ring
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    have h1 := le_of_convs_odd v k; have h2 := of_convs_even_le v (k + 1)
    rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonneg (sub_nonneg.mpr h2),
      abs_of_nonpos (sub_nonpos.mpr (h2.trans h1))]; ring

private lemma dens_mul_sub_nums_eq_dens_mul_sub_convs (v : K) (n : ℕ) :
    (of v).dens n * v - (of v).nums n = (of v).dens n * (v - (of v).convs n) := by
  rw [conv_eq_num_div_den, mul_sub, mul_div_cancel₀ _ (of_dens_pos v n).ne']

private lemma abs_dens_mul_sub_nums_eq {v : K} {n : ℕ} {ifp : IntFractPair K}
    (hstream : IntFractPair.stream v n = some ifp) (hfr : ifp.fr ≠ 0) :
    |(of v).dens n * v - (of v).nums n| =
      1 / (ifp.fr⁻¹ * (of v).dens n + ((of v).contsAux n).b) := by
  set B : K := (of v).dens n; set pB : K := ((of v).contsAux n).b
  have hB : 0 < B := of_dens_pos v n; have hpB : 0 ≤ pB := zero_le_of_contsAux_b
  have hfr' : 0 < ifp.fr⁻¹ :=
    inv_pos.2 ((IntFractPair.nth_stream_fr_nonneg hstream).lt_of_ne' hfr)
  have herr : v - (of v).convs n = (-1) ^ n / (B * (ifp.fr⁻¹ * B + pB)) := by
    simpa only [ite_eq_right hfr, ← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b] using
      sub_convs_eq hstream
  rw [dens_mul_sub_nums_eq_dens_mul_sub_convs, herr, abs_mul, abs_of_pos hB, abs_div, abs_pow,
    abs_neg, abs_one, one_pow, abs_of_pos (mul_pos hB (by positivity)), mul_one_div,
    div_mul_eq_div_div, div_self hB.ne', one_div]

/-- When `of v` has not terminated at `n`, `|Bₙ₊₁ v - Aₙ₊₁| < |Bₙ v - Aₙ|`. -/
theorem abs_dens_mul_sub_nums_succ_lt {v : K} {n : ℕ} (hn : ¬(of v).TerminatedAt n) :
    |(of v).dens (n + 1) * v - (of v).nums (n + 1)| < |(of v).dens n * v - (of v).nums n| := by
  obtain ⟨gp, hs⟩ := Option.ne_none_iff_exists'.1 hn
  obtain ⟨ifp', hstream', hb⟩ := IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hs
  obtain ⟨ifp, hstream, hfr, hof⟩ := IntFractPair.succ_nth_stream_eq_some_iff.1 hstream'
  set B : K := (of v).dens n; set pB : K := ((of v).contsAux n).b
  have hB : 0 < B := of_dens_pos v n; have hpB : 0 ≤ pB := zero_le_of_contsAux_b
  have hfr' : 0 < ifp.fr⁻¹ :=
    inv_pos.2 ((IntFractPair.nth_stream_fr_nonneg hstream).lt_of_ne' hfr)
  have hrhs := abs_dens_mul_sub_nums_eq hstream hfr
  by_cases ht1 : (of v).TerminatedAt (n + 1)
  · rw [dens_mul_sub_nums_eq_dens_mul_sub_convs, ← of_correctness_of_terminatedAt ht1,
      sub_self, mul_zero, abs_zero, hrhs]; positivity
  · have hfr'_ne : ifp'.fr ≠ 0 := fun hz ↦
      ht1 (of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr
        (IntFractPair.stream_eq_none_of_fr_eq_zero hstream' hz))
    rw [abs_dens_mul_sub_nums_eq hstream' hfr'_ne, hrhs]
    have hdens_succ : (of v).dens (n + 1) = (⌊ifp.fr⁻¹⌋ : K) * B + pB := by
      rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, contsAux_recurrence hs rfl rfl,
        of_partNum_eq_one (partNum_eq_s_a hs), ← hb, ← hof]
      simp [IntFractPair.of, B, pB, den_eq_conts_b, nth_cont_eq_succ_nth_contAux]
    have hinv_gt_one : 1 < ifp'.fr⁻¹ :=
      (one_lt_inv₀ ((IntFractPair.nth_stream_fr_nonneg hstream').lt_of_ne' hfr'_ne)).mpr
        (IntFractPair.nth_stream_fr_lt_one hstream')
    have hB1 : 0 < (of v).dens (n + 1) := of_dens_pos v (n + 1)
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have hc : ((of v).contsAux (n + 1)).b = B := rfl; rw [hc]
    linarith [hdens_succ, mul_lt_mul_of_pos_right (Int.lt_floor_add_one ifp.fr⁻¹) hB,
      mul_lt_mul_of_pos_right hinv_gt_one hB1]
end Bracketing
section BestApproxDefs
variable {K : Type*} [Field K] [LinearOrder K]
/-- An integer pair `(p, q)` is a best rational approximation of the first kind to `v : K` if
`0 < q`, `IsCoprime p q`, and every rational `p' / q'` in `K` with `0 < q' ≤ q` and
`p / q ≠ p' / q'` has strictly larger distance to `v`. -/
@[expose]
def IsBestApproxFirstKind (v : K) (p q : ℤ) : Prop :=
  0 < q ∧ IsCoprime p q ∧ ∀ p' q' : ℤ, 0 < q' → q' ≤ q → (p : K) / q ≠ (p' : K) / q' →
    |v - (p : K) / q| < |v - (p' : K) / q'|

/-- Unfolding equivalence characterizing `PaperLib.GenContFract.IsBestApproxFirstKind`. -/
@[grind =]
theorem isBestApproxFirstKind_iff {v : K} {p q : ℤ} :
    IsBestApproxFirstKind v p q ↔
      0 < q ∧ IsCoprime p q ∧ ∀ p' q' : ℤ, 0 < q' → q' ≤ q → (p : K) / q ≠ (p' : K) / q' →
        |v - (p : K) / q| < |v - (p' : K) / q'| := Iff.rfl

/-- An integer pair `(p, q)` is a best rational approximation of the second kind to `v : K` if
`0 < q` and every distinct integer pair `(p', q')` with `0 < q' ≤ q` has strictly larger linear
form error `|q' * v - p'|`. -/
@[expose]
def IsBestApproxSecondKind (v : K) (p q : ℤ) : Prop :=
  0 < q ∧ ∀ p' q' : ℤ, 0 < q' → q' ≤ q → (p', q') ≠ (p, q) →
    |(q : K) * v - p| < |(q' : K) * v - p'|

/-- Unfolding equivalence characterizing `PaperLib.GenContFract.IsBestApproxSecondKind`. -/
@[grind =]
theorem isBestApproxSecondKind_iff {v : K} {p q : ℤ} :
    IsBestApproxSecondKind v p q ↔
      0 < q ∧ ∀ p' q' : ℤ, 0 < q' → q' ≤ q → (p', q') ≠ (p, q) →
        |(q : K) * v - p| < |(q' : K) * v - p'| := Iff.rfl
end BestApproxDefs
section BestApproxProps
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-- Every best approximation of the second kind `(p, q)` satisfies `p.natAbs.Coprime q.natAbs`. -/
theorem IsBestApproxSecondKind.coprime {v : K} {p q : ℤ}
    (h : IsBestApproxSecondKind v p q) : Nat.Coprime p.natAbs q.natAbs := by
  rw [Nat.Coprime]; by_contra hne
  have hd_gt : 1 < p.gcd q :=
    Nat.lt_of_le_of_ne (Int.gcd_pos_of_ne_zero_right p h.1.ne') (Ne.symm hne)
  set d : ℤ := ↑(p.gcd q)
  have hdZ_gt : (1 : ℤ) < d := Nat.one_lt_cast.mpr hd_gt
  have hdZ_pos : (0 : ℤ) < d := zero_lt_one.trans hdZ_gt
  set p' := p / d; set q' := q / d
  have hp_eq : p = d * p' := (Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)).symm
  have hq_eq : q = d * q' := (Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)).symm
  have hq'_pos : 0 < q' := by nlinarith [h.1]
  have hq'_lt : q' < q := by nlinarith
  have hlt := h.2 p' q' hq'_pos hq'_lt.le (fun heq ↦ hq'_lt.ne (congrArg Prod.snd heq))
  have hscale : |(q : K) * v - p| = (d : K) * |(q' : K) * v - p'| := by
    rw [hp_eq, hq_eq]; push_cast
    rw [show (d : K) * q' * v - d * p' = d * ((q' : K) * v - p') by ring,
      abs_mul, abs_of_pos (Int.cast_pos.mpr hdZ_pos)]
  exact not_lt_of_ge (hscale ▸ le_mul_of_one_le_left (abs_nonneg _) (mod_cast hdZ_gt.le)) hlt

/-- Every best rational approximation of the second kind `(p, q)` satisfies `IsCoprime p q`. -/
theorem IsBestApproxSecondKind.isCoprime {v : K} {p q : ℤ}
    (h : IsBestApproxSecondKind v p q) : IsCoprime p q :=
  Int.isCoprime_iff_gcd_eq_one.mpr h.coprime

/-- Every best rational approximation of the second kind is also of the first kind. -/
theorem IsBestApproxSecondKind.isBestApproxFirstKind {v : K} {p q : ℤ}
    (h : IsBestApproxSecondKind v p q) : IsBestApproxFirstKind v p q := by
  refine ⟨h.1, h.isCoprime, fun p' q' hq'_pos hq'_le hne ↦ ?_⟩
  have hpq_ne : (p', q') ≠ (p, q) := by rintro ⟨rfl, rfl⟩; exact hne rfl
  have hqR : (0 : K) < q := Int.cast_pos.mpr h.1
  have hq'R : (0 : K) < q' := Int.cast_pos.mpr hq'_pos
  rw [show v - (p : K) / q = ((q : K) * v - p) / q by rw [sub_div, mul_div_cancel_left₀ _ hqR.ne'],
    show v - (p' : K) / q' = ((q' : K) * v - p') / q' by
      rw [sub_div, mul_div_cancel_left₀ _ hq'R.ne'],
    abs_div, abs_div, abs_of_pos hqR, abs_of_pos hq'R]
  exact (div_lt_div_of_pos_right (h.2 p' q' hq'_pos hq'_le hpq_ne) hqR).trans_le
    (div_le_div_of_nonneg_left (abs_nonneg _) hq'R (Int.cast_le.mpr hq'_le))
end BestApproxProps
section CoprimeContinuants
variable {K : Type*} [Field K] [LinearOrder K] [FloorRing K]
private lemma exists_int_contsAux_eq (v : K) (n : ℕ) :
    ∃ a b : ℤ, (of v).contsAux n = { a := (a : K), b := (b : K) } := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  match n with
  | 0 => exact ⟨1, 0, by simp [zeroth_contAux_eq_one_zero]⟩
  | 1 => exact ⟨⌊v⌋, 1, by simp [first_contAux_eq_h_one, of_h_eq_floor]⟩
  | n + 2 =>
    rcases hs : (of v).s.get? n with _ | gp
    · obtain ⟨a, b, h⟩ := ih (n + 1) (by omega)
      exact ⟨a, b, by rw [contsAux_stable_step_of_terminated hs, h]⟩
    · obtain ⟨a₀, b₀, h₀⟩ := ih n (by omega)
      obtain ⟨a₁, b₁, h₁⟩ := ih (n + 1) (by omega)
      obtain ⟨ifp, -, hifp⟩ := IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hs
      have ha : gp.a = 1 := of_partNum_eq_one (partNum_eq_s_a hs)
      refine ⟨ifp.b * a₁ + a₀, ifp.b * b₁ + b₀, ?_⟩
      rw [contsAux_recurrence hs h₀ h₁, ha, ← hifp]
      simp [Int.cast_add, Int.cast_mul]

private lemma isCoprime_of_nums_dens_int (v : K) (n : ℕ) {a b : ℤ}
    (ha : (of v).nums n = a) (hb : (of v).dens n = b) : IsCoprime a b := by
  induction n generalizing a b with
  | zero =>
    rw [zeroth_den_eq_one] at hb
    obtain rfl : b = 1 := by exact_mod_cast hb.symm
    exact isCoprime_one_right
  | succ k ih =>
    obtain ⟨a₀, b₀, h₀⟩ := exists_int_contsAux_eq v (k + 1)
    have hA₀ : (of v).nums k = a₀ := by rw [num_eq_conts_a, nth_cont_eq_succ_nth_contAux, h₀]
    have hB₀ : (of v).dens k = b₀ := by rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, h₀]
    by_cases ht : (of v).TerminatedAt k
    · exact ih (nums_stable_of_terminated k.le_succ ht ▸ ha)
        (dens_stable_of_terminated k.le_succ ht ▸ hb)
    · have hdet : (of v).nums k * (of v).dens (k + 1) - (of v).dens k * (of v).nums (k + 1) =
          (-1) ^ (k + 1) := (SimpContFract.of v).determinant ht
      rw [hA₀, hB₀, ha, hb] at hdet
      have hdetZ : a₀ * b - b₀ * a = (-1) ^ (k + 1) := by exact_mod_cast hdet
      set u : ℤ := (-1) ^ (k + 1)
      have hu : u * u = 1 := by rw [← mul_pow]; simp
      exact ⟨-b₀ * u, a₀ * u, by linear_combination u * hdetZ + hu⟩
end CoprimeContinuants
section Lagrange
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
private lemma exists_int_of_nums_dens (v : K) (n : ℕ) :
    ∃ a b : ℤ, (of v).nums n = a ∧ (of v).dens n = b ∧ 0 < b ∧ IsCoprime a b := by
  obtain ⟨a, b, h⟩ := exists_int_contsAux_eq v (n + 1)
  have hA : (of v).nums n = a := by rw [num_eq_conts_a, nth_cont_eq_succ_nth_contAux, h]
  have hB : (of v).dens n = b := by rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, h]
  exact ⟨a, b, hA, hB, Int.cast_pos.mp (hB ▸ of_dens_pos v n),
    isCoprime_of_nums_dens_int v n hA hB⟩

private lemma abs_add_eq_of_mul_nonneg {x y : K} (hxy : 0 ≤ x * y) : |x + y| = |x| + |y| := by
  have hsq : |x + y| ^ 2 = (|x| + |y|) ^ 2 := by
    rw [sq_abs]
    calc (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
      _ = |x| ^ 2 + 2 * (|x| * |y|) + |y| ^ 2 := by
        rw [sq_abs, sq_abs, ← abs_mul, abs_of_nonneg hxy]
      _ = (|x| + |y|) ^ 2 := by ring
  nlinarith [abs_nonneg (x + y), abs_nonneg x, abs_nonneg y]

private lemma abs_dens_mul_sub_nums_pos {v : K} {n : ℕ} (hn : ¬(of v).TerminatedAt n) :
    0 < |(of v).dens n * v - (of v).nums n| := by
  obtain ⟨d, hd, heq⟩ := sub_of_convs_pos_or_neg hn; have hBn := of_dens_pos v n
  rw [dens_mul_sub_nums_eq_dens_mul_sub_convs, abs_mul, abs_of_pos hBn,
    heq, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hd]
  exact mul_pos hBn (div_pos one_pos hd)

private lemma linear_error_cramer {v : K} {n : ℕ} {p' q' : ℤ}
    (hn : ¬(of v).TerminatedAt n) (hq'_pos : 0 < (q' : K))
    (hq'_lt : (q' : K) < (of v).dens (n + 1))
    (hne : (of v).dens n * p' ≠ (of v).nums n * q') :
    ∃ α β : ℤ, α ≠ 0 ∧ β ≠ 0 ∧ α * β < 0 ∧
      (q' : K) = α * (of v).dens n + β * (of v).dens (n + 1) ∧
      |(q' : K) * v - p'| =
        |(α : K)| * |(of v).dens n * v - (of v).nums n| +
          |(β : K)| * |(of v).dens (n + 1) * v - (of v).nums (n + 1)| := by
  obtain ⟨a₀, b₀, hA₀, hB₀, hb₀_pos, -⟩ := exists_int_of_nums_dens v n
  obtain ⟨a₁, b₁, hA₁, hB₁, -, -⟩ := exists_int_of_nums_dens v (n + 1)
  have hdetK : (of v).nums n * (of v).dens (n + 1) - (of v).dens n * (of v).nums (n + 1) =
      (-1) ^ (n + 1) := (SimpContFract.of v).determinant hn
  rw [hA₀, hB₀, hA₁, hB₁] at hdetK
  set u : ℤ := (-1) ^ (n + 1)
  have hdetZ : a₀ * b₁ - b₀ * a₁ = u := by exact_mod_cast hdetK
  have hu : u * u = 1 := by rw [← mul_pow]; simp
  set α : ℤ := u * (p' * b₁ - q' * a₁); set β : ℤ := u * (a₀ * q' - b₀ * p')
  have hp'_eq : p' = α * a₀ + β * a₁ := by
    calc p' = p' * (u * (a₀ * b₁ - b₀ * a₁)) := by rw [hdetZ, hu, mul_one]
      _ = α * a₀ + β * a₁ := by ring
  have hq'_eq : q' = α * b₀ + β * b₁ := by
    calc q' = q' * (u * (a₀ * b₁ - b₀ * a₁)) := by rw [hdetZ, hu, mul_one]
      _ = α * b₀ + β * b₁ := by ring
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hu; exact zero_ne_one hu
  have hβ_ne : β ≠ 0 := mul_ne_zero hu_ne fun hsub ↦
    hne (by rw [hA₀, hB₀]; exact_mod_cast (sub_eq_zero.mp hsub).symm)
  have hq'Z_pos : 0 < q' := Int.cast_pos.mp hq'_pos
  have hq'Z_lt : q' < b₁ := Int.cast_lt.mp (hB₁ ▸ hq'_lt)
  have hb₀_le_b₁ : b₀ ≤ b₁ := Int.cast_le.mp (hB₀ ▸ hB₁ ▸ of_den_mono (v := v) (n := n))
  have hαβ_neg : α * β < 0 := by
    rcases lt_or_gt_of_ne hβ_ne with hβ_lt | hβ_gt
    · exact mul_neg_of_pos_of_neg (by nlinarith [show β ≤ -1 by omega]) hβ_lt
    · exact mul_neg_of_neg_of_pos (by nlinarith [show 1 ≤ β by omega]) hβ_gt
  have hq'K_eq : (q' : K) = α * (of v).dens n + β * (of v).dens (n + 1) := by
    rw [hB₀, hB₁, hq'_eq]; push_cast; ring
  have hp'K_eq : (p' : K) = α * (of v).nums n + β * (of v).nums (n + 1) := by
    rw [hA₀, hA₁, hp'_eq]; push_cast; ring
  have hα_ne : α ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hαβ_neg; exact lt_irrefl 0 hαβ_neg
  refine ⟨α, β, hα_ne, hβ_ne, hαβ_neg, hq'K_eq, ?_⟩
  let E₀ : K := (of v).dens n * v - (of v).nums n
  let E₁ : K := (of v).dens (n + 1) * v - (of v).nums (n + 1)
  have herr_prod : E₀ * E₁ ≤ 0 := by
    dsimp only [E₀, E₁]
    rw [dens_mul_sub_nums_eq_dens_mul_sub_convs, dens_mul_sub_nums_eq_dens_mul_sub_convs,
      show ((of v).dens n * (v - (of v).convs n)) *
          ((of v).dens (n + 1) * (v - (of v).convs (n + 1))) =
          ((of v).dens n * (of v).dens (n + 1)) *
            ((v - (of v).convs n) * (v - (of v).convs (n + 1))) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_pos (of_dens_pos v n) (of_dens_pos v (n + 1))).le
      (sub_of_convs_mul_sub_of_convs_succ_nonpos v n)
  have hsame_sign : 0 ≤ ((α : K) * E₀) * ((β : K) * E₁) := by
    rw [show ((α : K) * E₀) * ((β : K) * E₁) = ((α : K) * β) * (E₀ * E₁) by ring]
    exact mul_nonneg_of_nonpos_of_nonpos (mod_cast hαβ_neg.le) herr_prod
  rw [show (q' : K) * v - p' = (α : K) * E₀ + (β : K) * E₁ by
      rw [hq'K_eq, hp'K_eq]; simp only [E₀, E₁]; ring,
    abs_add_eq_of_mul_nonneg hsame_sign, abs_mul, abs_mul]

/-- Every integer pair `(p', q')` with `0 < q' < Bₙ₊₁(v)` and `Bₙ(v) p' ≠ Aₙ(v) q'` has linear
error at least `|Bₙ(v) v - Aₙ(v)|`. -/
theorem abs_dens_mul_sub_nums_le_of_lt_dens_succ {v : K} {n : ℕ} {p' q' : ℤ}
    (hq'_pos : 0 < (q' : K)) (hq'_lt : (q' : K) < (of v).dens (n + 1))
    (hne : (of v).dens n * p' ≠ (of v).nums n * q') :
    |(of v).dens n * v - (of v).nums n| ≤ |(q' : K) * v - p'| := by
  by_cases hn : (of v).TerminatedAt n
  · rw [dens_mul_sub_nums_eq_dens_mul_sub_convs, ← of_correctness_of_terminatedAt hn,
      sub_self, mul_zero, abs_zero]; exact abs_nonneg _
  · obtain ⟨α, β, hα_ne, -, -, -, hdecomp⟩ := linear_error_cramer hn hq'_pos hq'_lt hne
    rw [hdecomp]
    exact (le_mul_of_one_le_left (abs_nonneg _) (mod_cast Int.one_le_abs hα_ne)).trans
      (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)))

/-- When `GenContFract.of v` has not terminated at `n + 1`, every integer pair `(p', q')` with
`0 < q' < Bₙ₊₁(v)` and `Bₙ(v) p' ≠ Aₙ(v) q'` satisfies the strict inequality
`|Bₙ(v) v - Aₙ(v)| < |q' v - p'|`. -/
theorem abs_dens_mul_sub_nums_lt_of_lt_dens_succ {v : K} {n : ℕ} {p' q' : ℤ}
    (hn1 : ¬(of v).TerminatedAt (n + 1)) (hq'_pos : 0 < (q' : K))
    (hq'_lt : (q' : K) < (of v).dens (n + 1))
    (hne : (of v).dens n * p' ≠ (of v).nums n * q') :
    |(of v).dens n * v - (of v).nums n| < |(q' : K) * v - p'| := by
  obtain ⟨α, β, hα_ne, hβ_ne, -, -, hdecomp⟩ :=
    linear_error_cramer (mt (terminated_stable n.le_succ) hn1) hq'_pos hq'_lt hne
  rw [hdecomp]
  exact (le_mul_of_one_le_left (abs_nonneg _) (mod_cast Int.one_le_abs hα_ne)).trans_lt
    (lt_add_of_pos_right _
      (mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hβ_ne)) (abs_dens_mul_sub_nums_pos hn1)))

private lemma abs_dens_mul_sub_nums_lt_one_half {v : K} {n : ℕ}
    (hn_ge : 1 ≤ n) (hn : ¬(of v).TerminatedAt n) :
    |(of v).dens n * v - (of v).nums n| < 1 / 2 := by
  obtain ⟨gp, hs⟩ := Option.ne_none_iff_exists'.1 hn
  obtain ⟨ifp', hstream', -⟩ := IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hs
  obtain ⟨ifp, hstream, hfr, -⟩ := IntFractPair.succ_nth_stream_eq_some_iff.1 hstream'
  have hB_ge_one : 1 ≤ (of v).dens n :=
    zeroth_den_eq_one (g := of v) ▸
      monotone_nat_of_le_succ (fun k ↦ of_den_mono (v := v) (n := k)) n.zero_le
  have hpB_ge_one : 1 ≤ ((of v).contsAux n).b := by
    rcases n with _ | k; · omega
    · exact zeroth_den_eq_one (g := of v) ▸
        monotone_nat_of_le_succ (fun m ↦ of_den_mono (v := v) (n := m)) k.zero_le
  rw [abs_dens_mul_sub_nums_eq hstream hfr]
  refine one_div_lt_one_div_of_lt two_pos ?_
  nlinarith [(one_lt_inv₀ ((IntFractPair.nth_stream_fr_nonneg hstream).lt_of_ne' hfr)).mpr
    (IntFractPair.nth_stream_fr_lt_one hstream)]

private lemma coprime_ne_proportional {a b p' q' : ℤ}
    (hcop : IsCoprime a b) (hq'_pos : 0 < q') (hq'_le : q' ≤ b)
    (hne : (p', q') ≠ (a, b)) : b * p' ≠ a * q' := by
  intro heq
  obtain rfl : q' = b :=
    le_antisymm hq'_le (Int.le_of_dvd hq'_pos (hcop.symm.dvd_of_dvd_mul_left ⟨p', heq.symm⟩))
  exact hne (Prod.ext (mul_left_cancel₀ hq'_pos.ne' (heq.trans (mul_comm a q'))) rfl)

private lemma two_mul_dens_le_succ_of_terminatedAt_succ {v : K} {n : ℕ}
    (ht : ¬(of v).TerminatedAt n) (ht1 : (of v).TerminatedAt (n + 1)) :
    2 * (of v).dens n ≤ (of v).dens (n + 1) := by
  obtain ⟨gp, hs⟩ := Option.ne_none_iff_exists'.1 ht
  obtain ⟨ifp', hstream', hgp_b⟩ := IntFractPair.exists_succ_get?_stream_of_gcf_of_get?_eq_some hs
  obtain ⟨ifp, hstream, hfr, hof⟩ := IntFractPair.succ_nth_stream_eq_some_iff.1 hstream'
  have hfr'_zero : ifp'.fr = 0 := by
    rcases IntFractPair.succ_nth_stream_eq_none_iff.mp
        (of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mp ht1) with h1 | ⟨_, h2, hz⟩
    · rw [hstream'] at h1; cases h1
    · rw [hstream'] at h2; injection h2 with h2; exact h2 ▸ hz
  have hinv_eq_floor : ifp.fr⁻¹ = ⌊ifp.fr⁻¹⌋ := by
    rw [← hof] at hfr'_zero; simpa only [IntFractPair.of, Int.fract, sub_eq_zero] using hfr'_zero
  have hinv_gt_one : 1 < ifp.fr⁻¹ :=
    (one_lt_inv₀ ((IntFractPair.nth_stream_fr_nonneg hstream).lt_of_ne' hfr)).mpr
      (IntFractPair.nth_stream_fr_lt_one hstream)
  have hfloor_gt_one : 1 < ⌊ifp.fr⁻¹⌋ :=
    Int.cast_lt.mp (by simpa using (hinv_eq_floor ▸ hinv_gt_one : (1 : K) < ⌊ifp.fr⁻¹⌋))
  have hfloor_ge_two : (2 : K) ≤ gp.b := by
    rw [← hgp_b, ← hof]; exact mod_cast (show 2 ≤ ⌊ifp.fr⁻¹⌋ by omega)
  exact (mul_le_mul_of_nonneg_right hfloor_ge_two (of_dens_pos v n).le).trans
    (le_of_succ_get?_den (partDen_eq_s_b hs))

/-- Every active positive-index continuant pair `(Aₙ(v), Bₙ(v)) = (a, b)` (`n ≥ 1`, not terminated
at `n - 1`) of `GenContFract.of v` is a best rational approximation of the second kind to `v`. -/
theorem isBestApproxSecondKind_of_nums_dens {v : K} {n : ℕ} {a b : ℤ}
    (hn_ge : 1 ≤ n) (hn_pred : ¬(of v).TerminatedAt (n - 1))
    (ha : (of v).nums n = a) (hb : (of v).dens n = b) :
    IsBestApproxSecondKind v a b := by
  have hfib := succ_nth_fib_le_of_nth_den (v := v) (Or.inr hn_pred)
  have hfib_pos : (0 : K) < (Nat.fib (n + 1) : K) := Nat.cast_pos.mpr (Nat.fib_pos.mpr n.succ_pos)
  have hb_pos : 0 < b := Int.cast_pos.mp (hb ▸ hfib_pos.trans_le hfib)
  have hcop : IsCoprime a b := isCoprime_of_nums_dens_int v n ha hb
  refine ⟨hb_pos, fun p' q' hq'_pos hq'_le hpq_ne ↦ ?_⟩
  rw [← ha, ← hb]
  by_cases ht : (of v).TerminatedAt n
  · rw [dens_mul_sub_nums_eq_dens_mul_sub_convs, ← of_correctness_of_terminatedAt ht,
      sub_self, mul_zero, abs_zero, abs_pos, sub_ne_zero]
    intro heq
    have hB_ne : (b : K) ≠ 0 := Int.cast_ne_zero.mpr hb_pos.ne'
    have hmulK : (b : K) * p' = a * q' := by
      rw [of_correctness_of_terminatedAt ht, conv_eq_num_div_den, ha, hb] at heq
      field_simp at heq; linarith
    exact coprime_ne_proportional hcop hq'_pos hq'_le hpq_ne (by exact_mod_cast hmulK)
  · rcases hq'_le.eq_or_lt with rfl | hq'_lt
    · have hp'_ne : p' ≠ a := fun hp ↦ hpq_ne (Prod.ext hp rfl)
      have herr_lt := abs_dens_mul_sub_nums_lt_one_half hn_ge ht
      have hdiff_ge : (1 : K) ≤ |(a : K) - p'| :=
        mod_cast Int.one_le_abs (sub_ne_zero.mpr hp'_ne.symm)
      have htri : |(a : K) - p'| ≤ |(q' : K) * v - p'| + |(of v).dens n * v - (of v).nums n| := by
        rw [ha, hb, show (a : K) - p' = ((q' : K) * v - p') - ((q' : K) * v - a) by ring]
        exact abs_sub _ _
      linarith
    · have hneK : (of v).dens n * p' ≠ (of v).nums n * q' := by
        rw [ha, hb]; exact fun heq ↦
          coprime_ne_proportional hcop hq'_pos hq'_lt.le hpq_ne (by exact_mod_cast heq)
      have hq'K_pos : 0 < (q' : K) := Int.cast_pos.mpr hq'_pos
      have hq'K_lt_succ : (q' : K) < (of v).dens (n + 1) :=
        (hb ▸ Int.cast_lt.mpr hq'_lt).trans_le (of_den_mono (v := v) (n := n))
      by_cases ht1 : (of v).TerminatedAt (n + 1)
      · obtain ⟨α, β, -, hβ_ne, -, hq'K_eq, hdecomp⟩ :=
          linear_error_cramer ht hq'K_pos hq'K_lt_succ hneK
        have hb₁_ge_two_b := two_mul_dens_le_succ_of_terminatedAt_succ ht ht1
        obtain ⟨_, b₁, -, hB₁, -, -⟩ := exists_int_of_nums_dens v (n + 1)
        have hb₁Z_ge : 2 * b ≤ b₁ := by rw [hb, hB₁] at hb₁_ge_two_b; exact_mod_cast hb₁_ge_two_b
        have hq'Z_eq : q' = α * b + β * b₁ := by rw [hb, hB₁] at hq'K_eq; exact_mod_cast hq'K_eq
        have hα_abs_ge_two : 2 ≤ |α| := by
          rcases lt_or_gt_of_ne hβ_ne with hβ_lt | hβ_gt
          · exact le_trans (by nlinarith [show β ≤ -1 by omega] : 2 ≤ α) (le_abs_self α)
          · exact le_trans (by nlinarith [show 1 ≤ β by omega] : 2 ≤ -α) (neg_le_abs α)
        have hαK_ge_two : (2 : K) ≤ |(α : K)| := mod_cast hα_abs_ge_two
        rw [hdecomp]
        nlinarith [abs_dens_mul_sub_nums_pos ht, mul_nonneg (abs_nonneg (β : K))
          (abs_nonneg ((of v).dens (n + 1) * v - (of v).nums (n + 1)))]
      · exact abs_dens_mul_sub_nums_lt_of_lt_dens_succ ht1 hq'K_pos hq'K_lt_succ hneK

/-- Every active positive-index continuant pair `(Aₙ(v), Bₙ(v)) = (a, b)` (`n ≥ 1`, not terminated
at `n - 1`) of `GenContFract.of v` is a best rational approximation of the first kind to `v`. -/
theorem isBestApproxFirstKind_of_nums_dens {v : K} {n : ℕ} {a b : ℤ}
    (hn_ge : 1 ≤ n) (hn_pred : ¬(of v).TerminatedAt (n - 1))
    (ha : (of v).nums n = a) (hb : (of v).dens n = b) :
    IsBestApproxFirstKind v a b :=
  (isBestApproxSecondKind_of_nums_dens hn_ge hn_pred ha hb).isBestApproxFirstKind

/-- `(⌊v⌋, 1)` is a best approximation of the second kind to `v` iff `v - ⌊v⌋ < 1 / 2`. -/
@[simp high]
theorem isBestApproxSecondKind_floor_one_iff (v : K) :
    IsBestApproxSecondKind v ⌊v⌋ 1 ↔ v - ⌊v⌋ < 1 / 2 := by
  have hr0 : 0 ≤ v - ⌊v⌋ := sub_nonneg.mpr (Int.floor_le v)
  have hr1 : v - ⌊v⌋ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one v)
  constructor
  · intro h
    have htest := h.2 (⌊v⌋ + 1) 1 one_pos le_rfl (by simp)
    simp only [Int.cast_one, Int.cast_add, one_mul] at htest
    rw [abs_of_nonneg hr0, abs_of_nonpos (show v - (⌊v⌋ + 1) ≤ 0 by linarith)] at htest; linarith
  · intro hr
    refine ⟨one_pos, fun p' q' hq'_pos hq'_le hpq_ne ↦ ?_⟩
    obtain rfl : q' = 1 := le_antisymm hq'_le hq'_pos
    simp only [Int.cast_one, one_mul, abs_of_nonneg hr0]
    rcases lt_or_gt_of_ne (fun hp ↦ hpq_ne (Prod.ext hp rfl) : p' ≠ ⌊v⌋) with hlt | hgt
    · have hp_le : (p' : K) ≤ (⌊v⌋ : K) - 1 := mod_cast (show p' ≤ ⌊v⌋ - 1 by omega)
      rw [abs_of_nonneg (show 0 ≤ v - p' by linarith)]; linarith
    · have hp_ge : (⌊v⌋ : K) + 1 ≤ p' := mod_cast (show ⌊v⌋ + 1 ≤ p' by omega)
      rw [abs_of_nonpos (show v - p' ≤ 0 by linarith)]; linarith

private lemma exists_index_dens_le_lt_succ {v : K} {q : ℤ} (hq : 1 ≤ q)
    (h_not_term : ∀ N, (of v).TerminatedAt N → (q : K) < (of v).dens N) :
    ∃ n : ℕ, ¬(of v).TerminatedAt n ∧ (of v).dens n ≤ q ∧ (q : K) < (of v).dens (n + 1) := by
  have hex_gt : ∃ M : ℕ, (q : K) < (of v).dens M := by
    by_cases hterm : (of v).Terminates
    · obtain ⟨N, hN⟩ := hterm; exact ⟨N, h_not_term N hN⟩
    · refine ⟨q.toNat + 4, ?_⟩
      have hfib := succ_nth_fib_le_of_nth_den (v := v) (n := q.toNat + 4)
        (Or.inr fun hk ↦ hterm ⟨_, hk⟩)
      have hfib_ge : q.toNat + 4 + 1 ≤ Nat.fib (q.toNat + 4 + 1) := Nat.le_fib_self (by omega)
      have hq_nat : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (by omega)
      exact (Int.cast_lt.mpr (show q < ↑(Nat.fib (q.toNat + 4 + 1)) by omega)).trans_le
        (by simpa using hfib)
  obtain ⟨M, hM⟩ := hex_gt
  induction M with
  | zero => rw [zeroth_den_eq_one] at hM; exact absurd hM (not_lt_of_ge (mod_cast hq))
  | succ m ih =>
    rcases lt_or_ge (q : K) ((of v).dens m) with hlt | hge
    · exact ih hlt
    · exact ⟨m, fun htm ↦ not_lt_of_ge hge (dens_stable_of_terminated m.le_succ htm ▸ hM),
        hge, hM⟩

/-- **Lagrange--Khinchin converse**: every best rational approximation of the second kind `(p, q)`
to `v` arises as a continuant pair `(Aₙ(v), Bₙ(v)) = (p, q)` of `GenContFract.of v`. -/
theorem exists_nums_dens_eq_of_isBestApproxSecondKind {v : K} {p q : ℤ}
    (h : IsBestApproxSecondKind v p q) :
    ∃ n : ℕ, (of v).nums n = p ∧ (of v).dens n = q := by
  by_cases hex_term : ∃ N, (of v).TerminatedAt N ∧ (of v).dens N ≤ q
  · obtain ⟨N, hN, hBN_le⟩ := hex_term
    obtain ⟨aN, bN, hAN, hBN, hbN_pos, -⟩ := exists_int_of_nums_dens v N
    by_cases hpq : (p, q) = (aN, bN)
    · injection hpq with hp hq; exact ⟨N, hAN.trans (by rw [hp]), hBN.trans (by rw [hq])⟩
    · have hlt := h.2 aN bN hbN_pos (Int.cast_le.mp (hBN ▸ hBN_le)) (Ne.symm hpq)
      have hzero : (bN : K) * v - aN = 0 := by
        rw [← hAN, ← hBN, dens_mul_sub_nums_eq_dens_mul_sub_convs,
          ← of_correctness_of_terminatedAt hN, sub_self, mul_zero]
      rw [hzero, abs_zero] at hlt; exact absurd hlt (not_lt_of_ge (abs_nonneg _))
  · push Not at hex_term
    obtain ⟨n, -, hBn_le, hq_lt_succ⟩ := exists_index_dens_le_lt_succ h.1 hex_term
    obtain ⟨an, bn, hAn, hBn, hbn_pos, hcop⟩ := exists_int_of_nums_dens v n
    by_cases hpq : (p, q) = (an, bn)
    · injection hpq with hp hq; exact ⟨n, hAn.trans (by rw [hp]), hBn.trans (by rw [hq])⟩
    · have hlt := h.2 an bn hbn_pos (Int.cast_le.mp (hBn ▸ hBn_le)) (Ne.symm hpq)
      rw [← hAn, ← hBn] at hlt
      by_cases hprop : (of v).dens n * p = (of v).nums n * q
      · rw [hAn, hBn] at hprop
        obtain ⟨m, rfl⟩ := hcop.symm.dvd_of_dvd_mul_left ⟨p, (by exact_mod_cast hprop.symm)⟩
        have hm_pos : 0 < m := by nlinarith [h.1]
        have hp_eq : p = an * m := mul_left_cancel₀ hbn_pos.ne' (by
          have : bn * p = an * (bn * m) := by exact_mod_cast hprop
          linarith)
        have hscale : |(bn * m : ℤ) * v - p| = (m : K) * |(bn : K) * v - an| := by
          rw [hp_eq]; push_cast
          rw [show (bn : K) * m * v - an * m = m * ((bn : K) * v - an) by ring,
            abs_mul, abs_of_pos (Int.cast_pos.mpr hm_pos)]
        rw [hAn, hBn] at hlt
        exact absurd hlt (not_lt_of_ge
          (hscale ▸ le_mul_of_one_le_left (abs_nonneg _) (mod_cast hm_pos)))
      · exact absurd hlt (not_lt_of_ge
          (abs_dens_mul_sub_nums_le_of_lt_dens_succ (Int.cast_pos.mpr h.1) hq_lt_succ hprop))
end Lagrange
section Vahlen
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]
private lemma abs_sub_of_convs_add_succ_eq_one_div {v : K} {n : ℕ}
    (hn : ¬(of v).TerminatedAt n) :
    |v - (of v).convs n| + |v - (of v).convs (n + 1)| =
      1 / ((of v).dens n * (of v).dens (n + 1)) := by
  have hstep : (of v).convs (n + 1) - (of v).convs n =
      (-1) ^ n / ((of v).dens n * (of v).dens (n + 1)) :=
    ContFract.convs_succ_sub_convs (c := _root_.ContFract.of v) hn
  rw [abs_sub_of_convs_add_abs_sub_of_convs_succ, hstep, abs_div, abs_pow, abs_neg, abs_one,
    one_pow, abs_of_pos (mul_pos (of_dens_pos v n) (of_dens_pos v (n + 1)))]

private lemma dens_sq_add_dens_sq_le {v : K} {j : ℕ} {c : K} (hc : 0 < c)
    (hj : ¬(of v).TerminatedAt j)
    (h0 : 1 / (c * (of v).dens j ^ 2) ≤ |v - (of v).convs j|)
    (h1 : 1 / (c * (of v).dens (j + 1) ^ 2) ≤ |v - (of v).convs (j + 1)|) :
    (of v).dens j ^ 2 + (of v).dens (j + 1) ^ 2 ≤ c * (of v).dens j * (of v).dens (j + 1) := by
  have hB₀ := of_dens_pos v j; have hB₁ := of_dens_pos v (j + 1)
  have hsum := abs_sub_of_convs_add_succ_eq_one_div hj
  have hineq : 1 / (c * (of v).dens j ^ 2) + 1 / (c * (of v).dens (j + 1) ^ 2) ≤
      1 / ((of v).dens j * (of v).dens (j + 1)) := by linarith
  have hclear := mul_le_mul_of_nonneg_left hineq
    (by positivity : 0 < c * (of v).dens j ^ 2 * (of v).dens (j + 1) ^ 2).le
  have hlhs : c * (of v).dens j ^ 2 * (of v).dens (j + 1) ^ 2 *
      (1 / (c * (of v).dens j ^ 2) + 1 / (c * (of v).dens (j + 1) ^ 2)) =
      (of v).dens (j + 1) ^ 2 + (of v).dens j ^ 2 := by field_simp
  have hrhs : c * (of v).dens j ^ 2 * (of v).dens (j + 1) ^ 2 *
      (1 / ((of v).dens j * (of v).dens (j + 1))) =
      c * (of v).dens j * (of v).dens (j + 1) := by field_simp
  linarith

/-- **Vahlen's theorem**: for every `v` in a strictly ordered floor field and every `n : ℕ`, at
least one of two consecutive convergents `Cₙ`, `Cₙ₊₁` of `GenContFract.of v` satisfies
`|v - Cₖ| < 1 / (2 * Bₖ ^ 2)`. -/
theorem vahlen_of_convs (v : K) (n : ℕ) :
    |v - (of v).convs n| < 1 / (2 * (of v).dens n ^ 2) ∨
      |v - (of v).convs (n + 1)| < 1 / (2 * (of v).dens (n + 1) ^ 2) := by
  have hB₀ := of_dens_pos v n; have hB₁ := of_dens_pos v (n + 1)
  by_cases ht0 : (of v).TerminatedAt n
  · left; rw [← of_correctness_of_terminatedAt ht0, sub_self, abs_zero]; positivity
  · by_cases ht1 : (of v).TerminatedAt (n + 1)
    · right; rw [← of_correctness_of_terminatedAt ht1, sub_self, abs_zero]; positivity
    · by_contra hcon; push Not at hcon; rcases hcon with ⟨h0, h1⟩
      have hquad := dens_sq_add_dens_sq_le two_pos ht0 h0 h1
      have hBeq : (of v).dens (n + 1) = (of v).dens n := by
        have hsq : ((of v).dens (n + 1) - (of v).dens n) ^ 2 ≤ 0 := by nlinarith
        linarith [sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))]
      rcases n with _ | k
      · have hsum := abs_sub_of_convs_add_succ_eq_one_div ht0
        rw [zero_add] at h1 hsum hBeq
        have hB₀_eq : (of v).dens 0 = 1 := zeroth_den_eq_one
        have hB₁_eq : (of v).dens 1 = 1 := hBeq.trans hB₀_eq
        have herr0_ge : 1 / 2 ≤ |v - (of v).convs 0| := by simpa [hB₀_eq] using h0
        have herr1_ge : 1 / 2 ≤ |v - (of v).convs 1| := by simpa [hB₁_eq] using h1
        have hsum_eq : |v - (of v).convs 0| + |v - (of v).convs 1| = 1 := by
          simpa [hB₀_eq, hB₁_eq] using hsum
        have hfr_eq : Int.fract v = 1 / 2 := by
          have herr0_eq : |v - (of v).convs 0| = 1 / 2 := by linarith
          rwa [zeroth_conv_eq_h, of_h_eq_floor, ← Int.fract,
            abs_of_nonneg (Int.fract_nonneg v)] at herr0_eq
        have hs0 : (of v).s.get? 0 = some ⟨1, (2 : K)⟩ := by
          have hh : (of v).s.get? 0 = some ⟨1, ⌊(Int.fract v)⁻¹⌋⟩ :=
            of_s_head (by linarith : Int.fract v ≠ 0)
          rw [hfr_eq, one_div, inv_inv, show (2 : K) = ((2 : ℤ) : K) by norm_num,
            Int.floor_intCast] at hh
          simpa using hh
        linarith [first_den_eq hs0]
      · obtain ⟨gp, hs⟩ := Option.ne_none_iff_exists'.1 ht0
        have hb_ge := of_one_le_get?_partDen (partDen_eq_s_b hs)
        have hrec := dens_recurrence hs rfl rfl
        rw [of_partNum_eq_one (partNum_eq_s_a hs), one_mul] at hrec
        linarith [hrec, of_dens_pos v k,
          mul_le_mul_of_nonneg_right hb_ge (of_dens_pos v (k + 1)).le]
end Vahlen
section Borel
private lemma sq_add_sq_ne_five_mul_sq {x y : ℤ} (hcop : IsCoprime x y) :
    (x ^ 2 + y ^ 2) ^ 2 ≠ 5 * x ^ 2 * y ^ 2 := by
  intro heq
  have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hdvd_sq : (5 : ℤ) ∣ (x ^ 2 + y ^ 2) ^ 2 := ⟨x ^ 2 * y ^ 2, by linarith⟩
  have hdvd_sum : (5 : ℤ) ∣ x ^ 2 + y ^ 2 := hp5.dvd_of_dvd_pow hdvd_sq
  have hdiv : 5 ∣ x ∧ 5 ∣ y := by
    have hdvd25 : (25 : ℤ) ∣ 5 * x ^ 2 * y ^ 2 := by
      rw [← heq]; obtain ⟨k, hk⟩ := hdvd_sum; exact ⟨k ^ 2, by rw [hk]; ring⟩
    obtain ⟨m, hm⟩ := hdvd25
    rcases hp5.dvd_or_dvd (⟨m, by linarith⟩ : (5 : ℤ) ∣ x ^ 2 * y ^ 2) with h5x2 | h5y2
    · have h5x := hp5.dvd_of_dvd_pow h5x2
      exact ⟨h5x, hp5.dvd_of_dvd_pow
        ((Int.dvd_add_right (dvd_trans h5x ⟨x, by ring⟩)).mp hdvd_sum)⟩
    · have h5y := hp5.dvd_of_dvd_pow h5y2
      exact ⟨hp5.dvd_of_dvd_pow
        ((Int.dvd_add_left (dvd_trans h5y ⟨y, by ring⟩)).mp hdvd_sum), h5y⟩
  rcases Int.isUnit_iff.mp (hcop.isUnit_of_dvd' hdiv.1 hdiv.2) with h | h <;> omega

private lemma dens_ratio_bounds_of_ge_sqrt_five {v : ℝ} {j : ℕ}
    (hj : ¬(of v).TerminatedAt j)
    (h0 : 1 / (Real.sqrt 5 * (of v).dens j ^ 2) ≤ |v - (of v).convs j|)
    (h1 : 1 / (Real.sqrt 5 * (of v).dens (j + 1) ^ 2) ≤ |v - (of v).convs (j + 1)|) :
    (Real.sqrt 5 - 1) / 2 < (of v).dens j / (of v).dens (j + 1) ∧
      (of v).dens (j + 1) / (of v).dens j < (Real.sqrt 5 + 1) / 2 := by
  have hB₀ := of_dens_pos v j; have hB₁ := of_dens_pos v (j + 1)
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hle := dens_sq_add_dens_sq_le hs5 hj h0 h1
  obtain ⟨a₀, b₀, hA₀, hB₀Z, -, -⟩ := exists_int_of_nums_dens v j
  obtain ⟨a₁, b₁, hA₁, hB₁Z, -, -⟩ := exists_int_of_nums_dens v (j + 1)
  have hdetK : (of v).nums j * (of v).dens (j + 1) - (of v).dens j * (of v).nums (j + 1) =
      (-1) ^ (j + 1) := (SimpContFract.of v).determinant hj
  rw [hA₀, hB₀Z, hA₁, hB₁Z] at hdetK
  have hdetZ : a₀ * b₁ - b₀ * a₁ = (-1) ^ (j + 1) := by exact_mod_cast hdetK
  set u : ℤ := (-1) ^ (j + 1)
  have hu : u * u = 1 := by rw [← mul_pow]; simp
  have hcopB : IsCoprime b₀ b₁ := ⟨-a₁ * u, a₀ * u, by linear_combination u * hdetZ + hu⟩
  have hne_sqR : ((of v).dens j ^ 2 + (of v).dens (j + 1) ^ 2) ^ 2 ≠
      5 * (of v).dens j ^ 2 * (of v).dens (j + 1) ^ 2 := by
    rw [hB₀Z, hB₁Z]; exact_mod_cast sq_add_sq_ne_five_mul_sq hcopB
  have hlt : (of v).dens j ^ 2 + (of v).dens (j + 1) ^ 2 <
      Real.sqrt 5 * (of v).dens j * (of v).dens (j + 1) :=
    hle.lt_of_ne fun heq ↦ hne_sqR <| by
      rw [heq, show (Real.sqrt 5 * (of v).dens j * (of v).dens (j + 1)) ^ 2 =
        Real.sqrt 5 ^ 2 * (of v).dens j ^ 2 * (of v).dens (j + 1) ^ 2 by ring, hsq5]
  have hmono : (of v).dens j ≤ (of v).dens (j + 1) := of_den_mono
  have hs5_bounds : 1 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := ⟨by nlinarith, by nlinarith⟩
  constructor
  · rw [div_lt_div_iff₀ two_pos hB₁]
    have hprod : ((Real.sqrt 5 - 1) * (of v).dens (j + 1) - 2 * (of v).dens j) *
        ((Real.sqrt 5 + 1) * (of v).dens (j + 1) - 2 * (of v).dens j) < 0 := by nlinarith [hsq5]
    nlinarith [show 0 < (Real.sqrt 5 + 1) * (of v).dens (j + 1) - 2 * (of v).dens j by nlinarith]
  · rw [div_lt_div_iff₀ hB₀ two_pos]
    have hprod : (2 * (of v).dens (j + 1) - (Real.sqrt 5 - 1) * (of v).dens j) *
        (2 * (of v).dens (j + 1) - (Real.sqrt 5 + 1) * (of v).dens j) < 0 := by nlinarith [hsq5]
    nlinarith [show 0 < 2 * (of v).dens (j + 1) - (Real.sqrt 5 - 1) * (of v).dens j by nlinarith]

/-- **Borel's three-convergent theorem**: for every real number `v` and every `n : ℕ`, at least one
of three consecutive convergents `Cₙ`, `Cₙ₊₁`, `Cₙ₊₂` of `GenContFract.of v` satisfies
`|v - Cₖ| < 1 / (√5 * Bₖ ^ 2)`. -/
theorem borel_of_convs (v : ℝ) (n : ℕ) :
    |v - (of v).convs n| < 1 / (Real.sqrt 5 * (of v).dens n ^ 2) ∨
      |v - (of v).convs (n + 1)| < 1 / (Real.sqrt 5 * (of v).dens (n + 1) ^ 2) ∨
      |v - (of v).convs (n + 2)| < 1 / (Real.sqrt 5 * (of v).dens (n + 2) ^ 2) := by
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  by_cases ht0 : (of v).TerminatedAt n
  · left; have := of_dens_pos v n
    rw [← of_correctness_of_terminatedAt ht0, sub_self, abs_zero]; positivity
  · by_cases ht1 : (of v).TerminatedAt (n + 1)
    · right; left; have := of_dens_pos v (n + 1)
      rw [← of_correctness_of_terminatedAt ht1, sub_self, abs_zero]; positivity
    · by_cases ht2 : (of v).TerminatedAt (n + 2)
      · right; right; have := of_dens_pos v (n + 2)
        rw [← of_correctness_of_terminatedAt ht2, sub_self, abs_zero]; positivity
      · by_contra hcon; push Not at hcon; rcases hcon with ⟨h0, h1, h2⟩
        have hb0 := (dens_ratio_bounds_of_ge_sqrt_five ht0 h0 h1).1
        have hb1 := (dens_ratio_bounds_of_ge_sqrt_five ht1 h1 h2).2
        obtain ⟨gp, hs⟩ := Option.ne_none_iff_exists'.1 ht1
        have hd_ge := of_one_le_get?_partDen (partDen_eq_s_b hs)
        have hrec := dens_recurrence hs rfl rfl
        rw [of_partNum_eq_one (partNum_eq_s_a hs), one_mul] at hrec
        have hB₁ := of_dens_pos v (n + 1)
        have hratio_rec : 1 + (of v).dens n / (of v).dens (n + 1) ≤
            (of v).dens (n + 2) / (of v).dens (n + 1) := by
          rw [hrec, add_div, mul_div_cancel_right₀ _ hB₁.ne']; linarith
        linarith
end Borel
section Witnesses
private lemma abs_seven_tenths_mul_sub_gt {p' q' p₀ : ℤ}
    (hlow : p' < p₀ → (1 : ℚ) / 10 < (q' : ℚ) * (7 / 10) - p')
    (hhigh : p₀ < p' → (1 : ℚ) / 10 < p' - (q' : ℚ) * (7 / 10)) (hne : p' ≠ p₀) :
    |(3 : ℚ) * (7 / 10) - 2| < |(q' : ℚ) * (7 / 10) - p'| := by
  rw [show |(3 : ℚ) * (7 / 10) - 2| = 1 / 10 by norm_num]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hlow hlt).trans_le (le_abs_self _)
  · exact (hhigh hgt).trans_le (by rw [← abs_neg, neg_sub]; exact le_abs_self _)

private lemma abs_seven_tenths_sub_div_gt {p' q' p₀ : ℤ}
    (hlow : p' < p₀ → (1 : ℚ) / 5 < 7 / 10 - (p' : ℚ) / q')
    (hhigh : p₀ < p' → (1 : ℚ) / 5 < (p' : ℚ) / q' - 7 / 10) (hne : p' ≠ p₀) :
    |(7 / 10 : ℚ) - (1 : ℤ) / (2 : ℤ)| < |(7 / 10 : ℚ) - (p' : ℚ) / q'| := by
  rw [show |(7 / 10 : ℚ) - (1 : ℤ) / (2 : ℤ)| = 1 / 5 by norm_num]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hlow hlt).trans_le (le_abs_self _)
  · exact (hhigh hgt).trans_le (by rw [← abs_neg, neg_sub]; exact le_abs_self _)

/-- Positive witness on `ℚ`: `(2, 3)` is a best approximation of the second kind to `7 / 10`. -/
theorem isBestApproxSecondKind_seven_tenths_two_three :
    IsBestApproxSecondKind (7 / 10 : ℚ) 2 3 := by
  refine ⟨by decide, fun p' q' hq'_pos hq'_le hpq_ne ↦ ?_⟩
  rcases (show q' = 1 ∨ q' = 2 ∨ q' = 3 by omega) with rfl | rfl | rfl
  · rcases eq_or_ne p' 1 with rfl | hne; · norm_num
    · exact abs_seven_tenths_mul_sub_gt
        (fun hlt ↦ by linarith [show (p' : ℚ) ≤ 0 from mod_cast (show p' ≤ 0 by omega)])
        (fun hgt ↦ by linarith [show (2 : ℚ) ≤ p' from mod_cast (show 2 ≤ p' by omega)]) hne
  · rcases eq_or_ne p' 1 with rfl | hne; · norm_num
    · exact abs_seven_tenths_mul_sub_gt
        (fun hlt ↦ by linarith [show (p' : ℚ) ≤ 0 from mod_cast (show p' ≤ 0 by omega)])
        (fun hgt ↦ by linarith [show (2 : ℚ) ≤ p' from mod_cast (show 2 ≤ p' by omega)]) hne
  · exact abs_seven_tenths_mul_sub_gt
      (fun hlt ↦ by linarith [show (p' : ℚ) ≤ 1 from mod_cast (show p' ≤ 1 by omega)])
      (fun hgt ↦ by linarith [show (3 : ℚ) ≤ p' from mod_cast (show 3 ≤ p' by omega)])
      (fun hp ↦ hpq_ne (Prod.ext hp rfl))

/-- Separation witness on `ℚ`: `(1, 2)` is first-kind best for `7 / 10`, but not second-kind. -/
theorem isBestApproxFirstKind_seven_tenths_one_two :
    IsBestApproxFirstKind (7 / 10 : ℚ) 1 2 ∧
      ¬IsBestApproxSecondKind (7 / 10 : ℚ) 1 2 := by
  refine ⟨⟨by decide, isCoprime_one_left, fun p' q' hq'_pos hq'_le hne ↦ ?_⟩, fun h ↦ ?_⟩
  · rcases (show q' = 1 ∨ q' = 2 by omega) with rfl | rfl
    · rcases eq_or_ne p' 1 with rfl | hp_ne; · norm_num
      · exact abs_seven_tenths_sub_div_gt
          (fun hlt ↦ by
            push_cast; linarith [show (p' : ℚ) ≤ 0 from mod_cast (show p' ≤ 0 by omega)])
          (fun hgt ↦ by
            push_cast; linarith [show (2 : ℚ) ≤ p' from mod_cast (show 2 ≤ p' by omega)])
          hp_ne
    · exact abs_seven_tenths_sub_div_gt (p₀ := 1)
        (fun hlt ↦ by
          push_cast; linarith [show (p' : ℚ) ≤ 0 from mod_cast (show p' ≤ 0 by omega)])
        (fun hgt ↦ by
          push_cast; linarith [show (2 : ℚ) ≤ p' from mod_cast (show 2 ≤ p' by omega)])
        (fun hp ↦ hne (by rw [hp]))
  · have hlt := h.2 1 1 (by decide) (by decide) (by decide); norm_num at hlt

/-- Negative witness on `ℚ`: `(0, 1)` is not a best approximation of the first kind to `7 / 10`. -/
theorem not_isBestApproxFirstKind_seven_tenths_zero_one :
    ¬IsBestApproxFirstKind (7 / 10 : ℚ) 0 1 := by
  intro h; have hlt := h.2.2 1 1 (by decide) (by decide) (by norm_num); norm_num at hlt

/-- Negative witness on `ℚ`: `(0, 2)` is not a best approximation of the first kind to `0`,
since `0` and `2` are not coprime. -/
theorem not_isBestApproxFirstKind_zero_zero_two :
    ¬IsBestApproxFirstKind (0 : ℚ) 0 2 := by
  intro h
  have hunit : IsUnit (2 : ℤ) := isCoprime_zero_left.mp h.2.1
  rcases Int.isUnit_iff.mp hunit with h2 | h2 <;> omega
end Witnesses
end GenContFract

namespace Real
private lemma den_convergent (ξ : ℝ) (n : ℕ) :
    ((ξ.convergent n).den : ℝ) = (_root_.GenContFract.of ξ).dens n := by
  obtain ⟨a, b, ha, hb, hb_pos, hcop⟩ := GenContFract.exists_int_of_nums_dens ξ n
  have hconv : ξ.convergent n = (a : ℚ) / (b : ℚ) := Rat.cast_injective (α := ℝ) <| by
    rw [← _root_.Real.convs_eq_convergent, _root_.GenContFract.conv_eq_num_div_den, ha, hb]
    push_cast; rfl
  rw [hconv, hb]
  exact_mod_cast Rat.den_div_eq_of_coprime hb_pos (Int.isCoprime_iff_nat_coprime.mp hcop)

private lemma tendsto_den_convergent {ξ : ℝ} (hξ : Irrational ξ) :
    Filter.Tendsto (fun n ↦ (ξ.convergent n).den) Filter.atTop Filter.atTop := by
  have hnt : ∀ n, ¬(_root_.GenContFract.of ξ).TerminatedAt n := fun n ht ↦ by
    obtain ⟨q, hq⟩ := (_root_.GenContFract.terminates_iff_rat ξ).mp ⟨n, ht⟩
    exact hξ ⟨q, hq.symm⟩
  refine Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨max N 4, fun n hn ↦ ?_⟩
  have hfib : (Nat.fib (n + 1) : ℝ) ≤ (_root_.GenContFract.of ξ).dens n :=
    _root_.GenContFract.succ_nth_fib_le_of_nth_den (Or.inr (hnt (n - 1)))
  rw [← den_convergent] at hfib
  have hle : n + 1 ≤ Nat.fib (n + 1) := Nat.le_fib_self (by omega)
  have hden : n + 1 ≤ (ξ.convergent n).den := hle.trans (by exact_mod_cast hfib)
  omega

/-- For every irrational real number `ξ`, the set of reduced-convergent approximations
`ξ.convergent k` satisfying Hurwitz's bound
`|ξ - ξ.convergent k| < 1 / (√5 * (ξ.convergent k).den ^ 2)` is infinite as a subset of `ℚ`. -/
theorem infinite_image_convergent_abs_sub_lt_one_div_sqrt_five_mul_den_sq {ξ : ℝ}
    (hξ : Irrational ξ) :
    (ξ.convergent '' {k : ℕ |
      |ξ - ξ.convergent k| < 1 / (_root_.Real.sqrt 5 * (ξ.convergent k).den ^ 2)}).Infinite := by
  let S : Set ℕ :=
    {k : ℕ | |ξ - ξ.convergent k| < 1 / (_root_.Real.sqrt 5 * (ξ.convergent k).den ^ 2)}
  have hS_inf : S.Infinite := Set.infinite_iff_exists_gt.mpr fun n ↦ by
    have hconv (k : ℕ) :
        |ξ - (_root_.GenContFract.of ξ).convs k| <
          1 / (_root_.Real.sqrt 5 * (_root_.GenContFract.of ξ).dens k ^ 2) ↔ k ∈ S := by
      simp only [S, Set.mem_ofPred_eq, _root_.Real.convs_eq_convergent, den_convergent]
    rcases GenContFract.borel_of_convs ξ (n + 1) with h | h | h
    · exact ⟨n + 1, (hconv _).mp h, by omega⟩
    · exact ⟨n + 2, (hconv _).mp h, by omega⟩
    · exact ⟨n + 3, (hconv _).mp h, by omega⟩
  intro hfin
  obtain ⟨M, hM⟩ := (hfin.image Rat.den).bddAbove
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_den_convergent hξ).eventually_gt_atTop M)
  obtain ⟨k, hkS, hk_gt⟩ := Set.infinite_iff_exists_gt.mp hS_inf N
  exact not_lt_of_ge (hM ⟨ξ.convergent k, ⟨k, hkS, rfl⟩, rfl⟩) (hN k hk_gt.le)

/-- **Borel's irrationality corollary**: for every irrational real number `ξ`, infinitely many
convergent indices `k : ℕ` satisfy `|ξ - ξ.convergent k| < 1 / (√5 * (ξ.convergent k).den ^ 2)`. -/
theorem infinite_convergent_abs_sub_lt_one_div_sqrt_five_mul_den_sq {ξ : ℝ}
    (hξ : Irrational ξ) :
    {k : ℕ | |ξ - ξ.convergent k| < 1 / (_root_.Real.sqrt 5 * (ξ.convergent k).den ^ 2)}.Infinite :=
  (infinite_image_convergent_abs_sub_lt_one_div_sqrt_five_mul_den_sq hξ).of_image ξ.convergent
end Real

end PaperLib
