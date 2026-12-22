module

public import TauCeti.KnotTheory.BraidWord.SeifertCircle
public import TauCeti.KnotTheory.Markov.Closure
public import TauCeti.KnotTheory.PDCode.ResolvedCircle.Adjacent

/-!
# Seifert-Circle Degree Bounds and Positive Braids

This module establishes Seifert-state exponent bounds for the Jones polynomial of oriented planar
diagram codes and closed braids, together with the exact minimum-degree monomial and non-unknotting
theorems for closures of positive braid words.

For any oriented diagram code `D: OrientedPDCode n` and smoothing state `s: Fin n → Bool`, the
Hamming distance from `D.seifertState` splits into the number of positive crossings smoothed by
`false` and the number of negative crossings smoothed by `true`. Rewriting `D.jonesStateWeight s` in
terms of these two flip counts and bounding `D.toPDCode.stateLoopCount s` along the cube of
resolutions confines every nonzero monomial of `D.jonesPolynomial` to an interval determined by the
writhe, crossing-sign counts, and Seifert circle count.

For the closure `w.closure` of a braid word `w: BraidWord (k + 1)`, the Seifert circle count equals
`k + 1`, yielding explicit closed-braid degree bounds in the positive and negative letter counts.
Moreover, at every crossing `c` of a closed braid, the two smoothed arcs of the horizontal Seifert
resolution lie on distinct strand positions and therefore on two distinct Seifert circles
(`TauCeti.BraidWord.card_circlesAt_seifertState_closure`). When `w` is a positive braid word, every
non-Seifert state merges two Seifert circles on its first flipped crossing, strictly raising its
minimum Laurent exponent above `w.length - k`. Consequently, the `T ^ (w.length - k)` coefficient of
`w.closure.jonesPolynomial` is `(-1) ^ (w.length + k)`, forcing `w.closure.jonesPolynomial ≠ 1` and
ruling out Reidemeister equivalence to the unknot (and Markov equivalence to `⟨0, 1⟩`) whenever
`k < w.length`.

## Main declarations

- `TauCeti.OrientedPDCode.card_filter_ne_seifertState`: decomposition of the Hamming distance from
  `seifertState` into positive `B`-flips and negative `A`-flips.
- `TauCeti.OrientedPDCode.jonesStateWeight_eq_pow_mul_T`: Seifert-flip monomial formula for
  `jonesStateWeight`.
- `TauCeti.OrientedPDCode.coeff_neg_T_add_T_neg_pow_eq_zero_of_lt`,
  `TauCeti.OrientedPDCode.coeff_neg_T_add_T_neg_pow_eq_zero_of_gt`,
  `TauCeti.OrientedPDCode.coeff_neg_T_add_T_neg_pow_neg`,
  `TauCeti.OrientedPDCode.coeff_neg_T_add_T_neg_pow_pos`: support bounds and extremal coefficients
  of powers of the Jones loop factor `-(T 1 + T (-1))`.
- `TauCeti.OrientedPDCode.coeff_jonesPolynomial_eq_zero_of_lt`,
  `TauCeti.OrientedPDCode.coeff_jonesPolynomial_eq_zero_of_gt`,
  `TauCeti.OrientedPDCode.degree_jonesPolynomial_le`: Seifert-circle degree bounds for the Jones
  polynomial of an oriented diagram code.
- `TauCeti.BraidWord.positiveCrossingCount_closure`,
  `TauCeti.BraidWord.negativeCrossingCount_closure`,
  `TauCeti.BraidWord.stateLoopCount_seifertState_closure`: crossing-sign counts and Seifert circle
  count of a braid closure.
- `TauCeti.BraidWord.coeff_jonesPolynomial_closure_eq_zero_of_lt`,
  `TauCeti.BraidWord.coeff_jonesPolynomial_closure_eq_zero_of_gt`,
  `TauCeti.BraidWord.degree_jonesPolynomial_closure_le`: degree bounds for the Jones polynomial of a
  closed braid on `k + 1` strands.
- `TauCeti.BraidWord.IsPositive`, `TauCeti.BraidWord.isPositive_iff`,
  `TauCeti.BraidWord.isPositive_single_pos`, `TauCeti.BraidWord.not_isPositive_single_neg`:
  positive braid words, structural simplification rules, and non-vacuity witnesses on `BraidWord 2`.
- `TauCeti.BraidWord.card_circlesAt_seifertState_closure`: two distinct Seifert circles pass through
  every crossing of a closed braid.
- `TauCeti.BraidWord.IsPositive.coeff_jonesPolynomial_closure_min`,
  `TauCeti.BraidWord.IsPositive.jonesPolynomial_closure_ne_zero`,
  `TauCeti.BraidWord.IsPositive.jonesPolynomial_closure_ne_one`,
  `TauCeti.BraidWord.IsPositive.not_reidemeisterEquiv_closure_unknot`,
  `TauCeti.BraidWord.IsPositive.not_markovEquiv_toBraid_one`: exact minimum-degree coefficient and
  non-unknotting theorems for positive closed braids.

## Source correspondence

-
  `TauCeti.OrientedPDCode.jonesStateWeight_eq_pow_mul_T`,
  `TauCeti.OrientedPDCode.degree_jonesPolynomial_le`,
  `TauCeti.BraidWord.degree_jonesPolynomial_closure_le`,
  `TauCeti.BraidWord.IsPositive`,
  `TauCeti.BraidWord.card_circlesAt_seifertState_closure`,
  `TauCeti.BraidWord.IsPositive.coeff_jonesPolynomial_closure_min`,
  `TauCeti.BraidWord.IsPositive.not_reidemeisterEquiv_closure_unknot`
-
  `TauCeti.OrientedPDCode.positiveCrossingCount`,
  `TauCeti.OrientedPDCode.negativeCrossingCount`,
  `TauCeti.BraidWord.positiveCrossingCount_closure`,
  `TauCeti.BraidWord.negativeCrossingCount_closure`,
  `TauCeti.BraidWord.stateLoopCount_seifertState_closure`,
  `TauCeti.BraidWord.IsPositive`,
  `TauCeti.BraidWord.isPositive_def`,
  `TauCeti.BraidWord.isPositive_iff`,
  `TauCeti.BraidWord.isPositive_nil`,
  `TauCeti.BraidWord.isPositive_cons`,
  `TauCeti.BraidWord.isPositive_append`,
  `TauCeti.BraidWord.isPositive_strandIncl`,
  `TauCeti.BraidWord.isPositive_reverse`,
  `TauCeti.BraidWord.isPositive_single_pos`,
  `TauCeti.BraidWord.not_isPositive_single_neg`
-
  `TauCeti.OrientedPDCode.card_filter_ne_seifertState`,
  `TauCeti.OrientedPDCode.jonesStateWeight_eq_pow_mul_T`,
  `TauCeti.OrientedPDCode.coeff_neg_T_add_T_neg_pow_eq_zero_of_lt`,
  `TauCeti.OrientedPDCode.coeff_neg_T_add_T_neg_pow_eq_zero_of_gt`,
  `TauCeti.OrientedPDCode.coeff_neg_T_add_T_neg_pow_neg`,
  `TauCeti.OrientedPDCode.coeff_neg_T_add_T_neg_pow_pos`,
  `TauCeti.OrientedPDCode.coeff_jonesPolynomial_eq_zero_of_lt`,
  `TauCeti.OrientedPDCode.coeff_jonesPolynomial_eq_zero_of_gt`,
  `TauCeti.OrientedPDCode.degree_jonesPolynomial_le`,
  `TauCeti.BraidWord.coeff_jonesPolynomial_closure_eq_zero_of_lt`,
  `TauCeti.BraidWord.coeff_jonesPolynomial_closure_eq_zero_of_gt`,
  `TauCeti.BraidWord.degree_jonesPolynomial_closure_le`,
  `TauCeti.BraidWord.card_circlesAt_seifertState_closure`,
  `TauCeti.BraidWord.IsPositive.seifertState_closure`,
  `TauCeti.BraidWord.IsPositive.positiveCrossingCount_closure`,
  `TauCeti.BraidWord.IsPositive.negativeCrossingCount_closure`,
  `TauCeti.BraidWord.IsPositive.writhe_closure`,
  `TauCeti.BraidWord.IsPositive.coeff_jonesPolynomial_closure_eq_zero_of_lt`,
  `TauCeti.BraidWord.IsPositive.coeff_jonesPolynomial_closure_min`,
  `TauCeti.BraidWord.IsPositive.jonesPolynomial_closure_ne_zero`,
  `TauCeti.BraidWord.IsPositive.jonesPolynomial_closure_ne_one`,
  `TauCeti.BraidWord.IsPositive.not_reidemeisterEquiv_closure_unknot`,
  `TauCeti.BraidWord.IsPositive.not_markovEquiv_toBraid_one`
-/

public section

namespace TauCeti

open Finset LaurentPolynomial

private lemma coeff_T_mul (e d : ℤ) (f : ℤ[T;T⁻¹]) :
    (T e * f).coeff d = f.coeff (d - e) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      add_apply, add_apply, hp, hq]
  | C_mul_T b a =>
    rw [T_mul, mul_T_assoc, ← single_eq_C_mul_T, ← single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h₁ h₂ <;> omega

private lemma coeff_neg_one_pow_mul (m : ℕ) (d : ℤ) (f : ℤ[T;T⁻¹]) :
    ((-1 : ℤ[T;T⁻¹]) ^ m * f).coeff d = (-1 : ℤ) ^ m * f.coeff d := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, neg_one_mul, AddMonoidAlgebra.coeff_neg, neg_apply, ih,
      pow_succ', neg_one_mul, neg_mul]

private lemma coeff_neg_T_add_T_neg_pow_succ (m : ℕ) (d : ℤ) :
    ((-(T 1 + T (-1)) : ℤ[T;T⁻¹]) ^ (m + 1)).coeff d =
      -((((-(T 1 + T (-1)) : ℤ[T;T⁻¹]) ^ m).coeff (d - 1)) +
        (((-(T 1 + T (-1)) : ℤ[T;T⁻¹]) ^ m).coeff (d + 1))) := by
  rw [pow_succ', neg_mul, add_mul, AddMonoidAlgebra.coeff_neg, neg_apply,
    AddMonoidAlgebra.coeff_add, add_apply, coeff_T_mul, coeff_T_mul, sub_neg_eq_add]

private lemma degree_le_of_coeff_eq_zero {f : ℤ[T;T⁻¹]} {b : ℤ}
    (h : ∀ d, b < d → f.coeff d = 0) :
    f.degree ≤ b := by
  refine Finset.max_le fun d hd ↦ WithBot.coe_le_coe.mpr ?_
  by_contra hlt
  exact Finsupp.mem_support_iff.mp hd (h d (lt_of_not_ge hlt))

namespace OrientedPDCode

section GeneralDiagram

variable {n : ℕ}

/-- The number of crossings where a state `s` differs from the Seifert state equals the number of
positive crossings smoothed by `false` plus the number of negative crossings smoothed by `true`. -/
theorem card_filter_ne_seifertState (D : OrientedPDCode n) (s : Fin n → Bool) :
    #{i : Fin n | s i ≠ D.seifertState i} =
      #{i : Fin n | D.crossingSign i = 1 ∧ s i = false} +
        #{i : Fin n | D.crossingSign i = -1 ∧ s i = true} := by
  have hdisj : Disjoint
      (univ.filter fun i : Fin n ↦ D.crossingSign i = 1 ∧ s i = false)
      (univ.filter fun i : Fin n ↦ D.crossingSign i = -1 ∧ s i = true) :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by omega
  have hunion :
      (univ.filter fun i : Fin n ↦ s i ≠ D.seifertState i) =
        (univ.filter fun i : Fin n ↦ D.crossingSign i = 1 ∧ s i = false) ∪
          (univ.filter fun i : Fin n ↦ D.crossingSign i = -1 ∧ s i = true) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union]
    rcases D.crossingSign_eq_one_or_neg_one i with h | h
    · have hs := D.seifertState_eq_true_iff.mpr h
      cases s i <;> simp [h, hs]
    · have hs := D.seifertState_eq_false_iff.mpr h
      cases s i <;> simp [h, hs]
  exact (congrArg Finset.card hunion).trans (Finset.card_union_of_disjoint hdisj)

/-- In the Jones state sum, the weight of a state `s` is `(-1)^n` times the Laurent monomial whose
exponent shifts `D.writhe` by `+1` for each positive crossing smoothed by `false` and by `-1` for
each negative crossing smoothed by `true`. -/
theorem jonesStateWeight_eq_pow_mul_T (D : OrientedPDCode n) (s : Fin n → Bool) :
    D.jonesStateWeight s =
      (-1 : ℤ[T;T⁻¹]) ^ n *
        T (D.writhe + (#{i : Fin n | D.crossingSign i = 1 ∧ s i = false} : ℤ) -
          (#{i : Fin n | D.crossingSign i = -1 ∧ s i = true} : ℤ)) := by
  rw [D.jonesStateWeight_def]
  have hneg : ∀ i : Fin n,
      -(T (if D.crossingSign i = 1 then bif s i then 1 else 2
          else bif s i then -2 else -1) : ℤ[T;T⁻¹]) =
        (-1 : ℤ[T;T⁻¹]) *
          T (if D.crossingSign i = 1 then bif s i then 1 else 2
            else bif s i then -2 else -1) := fun _ ↦ neg_eq_neg_one_mul _
  simp_rw [hneg]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← LaurentPolynomial.T_sum]
  congr 2
  rw [D.writhe_def, Finset.natCast_card_filter, Finset.natCast_card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases D.crossingSign_eq_one_or_neg_one i with h | h <;> cases s i <;> simp [h]

/-- Every Laurent exponent strictly below `-m` has coefficient zero in `(-(T 1 + T (-1))) ^ m`. -/
theorem coeff_neg_T_add_T_neg_pow_eq_zero_of_lt {m : ℕ} {d : ℤ} (hd : d < -(m : ℤ)) :
    ((-(T 1 + T (-1)) : ℤ[T;T⁻¹]) ^ m).coeff d = 0 := by
  induction m generalizing d with
  | zero =>
    rw [pow_zero, ← T_zero, T_apply, ite_eq_right_iff]
    omega
  | succ m ih =>
    rw [coeff_neg_T_add_T_neg_pow_succ, ih (by omega), ih (by omega)]
    simp

/-- Every Laurent exponent strictly above `m` has coefficient zero in `(-(T 1 + T (-1))) ^ m`. -/
theorem coeff_neg_T_add_T_neg_pow_eq_zero_of_gt {m : ℕ} {d : ℤ} (hd : (m : ℤ) < d) :
    ((-(T 1 + T (-1)) : ℤ[T;T⁻¹]) ^ m).coeff d = 0 := by
  induction m generalizing d with
  | zero =>
    rw [pow_zero, ← T_zero, T_apply, ite_eq_right_iff]
    omega
  | succ m ih =>
    rw [coeff_neg_T_add_T_neg_pow_succ, ih (by omega), ih (by omega)]
    simp

/-- The lowest-degree coefficient of `(-(T 1 + T (-1))) ^ m`, at `T ^ (-m)`, equals `(-1) ^ m`. -/
theorem coeff_neg_T_add_T_neg_pow_neg (m : ℕ) :
    ((-(T 1 + T (-1)) : ℤ[T;T⁻¹]) ^ m).coeff (-(m : ℤ)) = (-1 : ℤ) ^ m := by
  induction m with
  | zero =>
    simp [← T_zero]
  | succ m ih =>
    rw [coeff_neg_T_add_T_neg_pow_succ,
      coeff_neg_T_add_T_neg_pow_eq_zero_of_lt (m := m) (d := -((m + 1 : ℕ) : ℤ) - 1) (by omega),
      zero_add, show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by omega, ih, pow_succ', neg_one_mul]

/-- The highest-degree coefficient of `(-(T 1 + T (-1))) ^ m`, at `T ^ m`, equals `(-1) ^ m`. -/
theorem coeff_neg_T_add_T_neg_pow_pos (m : ℕ) :
    ((-(T 1 + T (-1)) : ℤ[T;T⁻¹]) ^ m).coeff (m : ℤ) = (-1 : ℤ) ^ m := by
  induction m with
  | zero =>
    simp [← T_zero]
  | succ m ih =>
    rw [coeff_neg_T_add_T_neg_pow_succ,
      coeff_neg_T_add_T_neg_pow_eq_zero_of_gt (m := m) (d := ((m + 1 : ℕ) : ℤ) + 1) (by omega),
      add_zero, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, ih, pow_succ', neg_one_mul]

private lemma stateLoopCount_le_seifertState_add_flips (D : OrientedPDCode n)
    (s : Fin n → Bool) :
    D.toPDCode.stateLoopCount s ≤
      D.toPDCode.stateLoopCount D.seifertState +
        #{i : Fin n | D.crossingSign i = 1 ∧ s i = false} +
          #{i : Fin n | D.crossingSign i = -1 ∧ s i = true} := by
  have hle := D.toPDCode.stateLoopCount_le_add_card_filter_ne D.seifertState s
  have hsymm : #{i : Fin n | D.seifertState i ≠ s i} = #{i : Fin n | s i ≠ D.seifertState i} :=
    congrArg Finset.card (Finset.filter_congr fun _ _ ↦ ne_comm)
  rw [hsymm, D.card_filter_ne_seifertState s, ← add_assoc] at hle
  exact hle

/-- Lower Seifert-circle degree bound for an oriented diagram code: if the Seifert smoothing has at
least one circle, every Laurent exponent strictly below
`D.writhe - 2 * D.negativeCrossingCount - (D.toPDCode.stateLoopCount D.seifertState - 1)` has
coefficient zero in `D.jonesPolynomial`. -/
theorem coeff_jonesPolynomial_eq_zero_of_lt (D : OrientedPDCode n)
    (hseif : 1 ≤ D.toPDCode.stateLoopCount D.seifertState) {d : ℤ}
    (hd : d < D.writhe - 2 * (D.negativeCrossingCount : ℤ) -
      ((D.toPDCode.stateLoopCount D.seifertState : ℤ) - 1)) :
    D.jonesPolynomial.coeff d = 0 := by
  rw [D.jonesPolynomial_def, AddMonoidAlgebra.coeff_sum, sum_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [D.jonesStateWeight_eq_pow_mul_T s, mul_assoc, coeff_neg_one_pow_mul, coeff_T_mul]
  have hloop := D.stateLoopCount_le_seifertState_add_flips s
  have hfneg : #{i : Fin n | D.crossingSign i = -1 ∧ s i = true} ≤ D.negativeCrossingCount := by
    rw [D.negativeCrossingCount_def]
    exact Finset.card_le_card fun i hi ↦ by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact hi.1
  rw [coeff_neg_T_add_T_neg_pow_eq_zero_of_lt (by omega), mul_zero]

/-- Upper Seifert-circle degree bound for an oriented diagram code: if the Seifert smoothing has at
least one circle, every Laurent exponent strictly above
`D.writhe + 2 * D.positiveCrossingCount + (D.toPDCode.stateLoopCount D.seifertState - 1)` has
coefficient zero in `D.jonesPolynomial`. -/
theorem coeff_jonesPolynomial_eq_zero_of_gt (D : OrientedPDCode n)
    (hseif : 1 ≤ D.toPDCode.stateLoopCount D.seifertState) {d : ℤ}
    (hd : D.writhe + 2 * (D.positiveCrossingCount : ℤ) +
      ((D.toPDCode.stateLoopCount D.seifertState : ℤ) - 1) < d) :
    D.jonesPolynomial.coeff d = 0 := by
  rw [D.jonesPolynomial_def, AddMonoidAlgebra.coeff_sum, sum_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [D.jonesStateWeight_eq_pow_mul_T s, mul_assoc, coeff_neg_one_pow_mul, coeff_T_mul]
  have hloop := D.stateLoopCount_le_seifertState_add_flips s
  have hfpos : #{i : Fin n | D.crossingSign i = 1 ∧ s i = false} ≤ D.positiveCrossingCount := by
    rw [D.positiveCrossingCount_def]
    exact Finset.card_le_card fun i hi ↦ by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact hi.1
  rw [coeff_neg_T_add_T_neg_pow_eq_zero_of_gt (by omega), mul_zero]

/-- If the Seifert smoothing of `D` has at least one circle, the Laurent degree of
`D.jonesPolynomial` is at most
`D.writhe + 2 * D.positiveCrossingCount + (D.toPDCode.stateLoopCount D.seifertState - 1)`. -/
theorem degree_jonesPolynomial_le (D : OrientedPDCode n)
    (hseif : 1 ≤ D.toPDCode.stateLoopCount D.seifertState) :
    D.jonesPolynomial.degree ≤
      (D.writhe + 2 * (D.positiveCrossingCount : ℤ) +
        ((D.toPDCode.stateLoopCount D.seifertState : ℤ) - 1) : ℤ) :=
  degree_le_of_coeff_eq_zero fun _ hd ↦ D.coeff_jonesPolynomial_eq_zero_of_gt hseif hd

end GeneralDiagram

end OrientedPDCode

namespace BraidWord

open BraidGroup PDCode OrientedPDCode

private lemma card_fin_filter_getElem {α : Type*} (l : List α) (p : α → Bool) :
    #{j : Fin l.length | p l[j.val] = true} = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hstep := Fin.card_filter_univ_succ'
      (p := fun j : Fin (t.length + 1) ↦ p (a :: t)[j.val] = true)
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      ih] at hstep
    rw [List.filter_cons]
    refine hstep.trans ?_
    by_cases hpa : p a = true <;> simp [hpa, Nat.add_comm]

section ClosedBraidBounds

/-- The positive crossing count of the closure of a braid word equals the number of letters of
sign `1`. -/
theorem positiveCrossingCount_closure {m : ℕ} (w : BraidWord m) :
    w.closure.positiveCrossingCount = (w.filter fun x ↦ x.2 = 1).length := by
  rw [OrientedPDCode.positiveCrossingCount_def,
    ← card_fin_filter_getElem w (fun x ↦ decide (x.2 = 1))]
  refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
  rw [crossingSign_closure, decide_eq_true_eq, Units.ext_iff, Units.val_one]

/-- The negative crossing count of the closure of a braid word equals the number of letters of
sign `-1`. -/
theorem negativeCrossingCount_closure {m : ℕ} (w : BraidWord m) :
    w.closure.negativeCrossingCount = (w.filter fun x ↦ x.2 = -1).length := by
  rw [OrientedPDCode.negativeCrossingCount_def,
    ← card_fin_filter_getElem w (fun x ↦ decide (x.2 = -1))]
  refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
  rw [crossingSign_closure, decide_eq_true_eq, Units.ext_iff, Units.val_neg, Units.val_one]

/-- The Seifert smoothing of the closure of a braid word on `m` strands has `m` circles. -/
@[simp, grind =]
theorem stateLoopCount_seifertState_closure {m : ℕ} (w : BraidWord m) :
    w.closure.toPDCode.stateLoopCount w.closure.seifertState = m := by
  rw [← PDCode.card_resolvedCircle, w.card_seifertCircle_closure]

/-- Lower degree bound for the Jones polynomial of a closed braid on `k + 1` strands: every Laurent
exponent strictly below `c₊ - 3 * c₋ - k` has coefficient zero. -/
theorem coeff_jonesPolynomial_closure_eq_zero_of_lt {k : ℕ} (w : BraidWord (k + 1)) {d : ℤ}
    (hd : d < (w.closure.positiveCrossingCount : ℤ) -
      3 * (w.closure.negativeCrossingCount : ℤ) - k) :
    w.closure.jonesPolynomial.coeff d = 0 := by
  refine w.closure.coeff_jonesPolynomial_eq_zero_of_lt (by simp) ?_
  rw [w.closure.writhe_eq_positiveCrossingCount_sub_negativeCrossingCount,
    w.stateLoopCount_seifertState_closure]
  omega

/-- Upper degree bound for the Jones polynomial of a closed braid on `k + 1` strands: every Laurent
exponent strictly above `3 * c₊ - c₋ + k` has coefficient zero. -/
theorem coeff_jonesPolynomial_closure_eq_zero_of_gt {k : ℕ} (w : BraidWord (k + 1)) {d : ℤ}
    (hd : 3 * (w.closure.positiveCrossingCount : ℤ) -
      (w.closure.negativeCrossingCount : ℤ) + k < d) :
    w.closure.jonesPolynomial.coeff d = 0 := by
  refine w.closure.coeff_jonesPolynomial_eq_zero_of_gt (by simp) ?_
  rw [w.closure.writhe_eq_positiveCrossingCount_sub_negativeCrossingCount,
    w.stateLoopCount_seifertState_closure]
  omega

/-- The Laurent degree of the Jones polynomial of a closed braid on `k + 1` strands is at most
`3 * c₊ - c₋ + k`. -/
theorem degree_jonesPolynomial_closure_le {k : ℕ} (w : BraidWord (k + 1)) :
    w.closure.jonesPolynomial.degree ≤
      (3 * (w.closure.positiveCrossingCount : ℤ) -
        (w.closure.negativeCrossingCount : ℤ) + k : ℤ) :=
  degree_le_of_coeff_eq_zero fun _ hd ↦ w.coeff_jonesPolynomial_closure_eq_zero_of_gt hd

end ClosedBraidBounds

/-! ### Positive braid words and the Seifert saddle -/

section PositiveBraids

/-- A braid word is positive if every letter in the word has crossing sign `1`. -/
def IsPositive {n : ℕ} (w : BraidWord n) : Prop :=
  ∀ x ∈ w, x.2 = 1

/-- Definitional characterization of `TauCeti.BraidWord.IsPositive`. -/
theorem isPositive_def {n : ℕ} (w : BraidWord n) :
    w.IsPositive = ∀ x ∈ w, x.2 = 1 :=
  (rfl)

/-- A braid word is positive if and only if every letter has sign `1`. -/
@[grind =]
theorem isPositive_iff {n : ℕ} {w : BraidWord n} :
    w.IsPositive ↔ ∀ x ∈ w, x.2 = 1 :=
  (Iff.rfl)

/-- The empty braid word on `n` strands is positive. -/
@[simp, grind =]
theorem isPositive_nil {n : ℕ} : IsPositive ([] : BraidWord n) := by
  simp [isPositive_iff]

/-- Prepending a letter preserves positivity if and only if the letter has sign `1` and the tail is
positive. -/
@[simp, grind =]
theorem isPositive_cons {n : ℕ} (x : Fin (n - 1) × ℤˣ) (w : BraidWord n) :
    IsPositive (x :: w) ↔ x.2 = 1 ∧ w.IsPositive := by
  simp [isPositive_iff]

/-- A concatenation of braid words is positive if and only if both factors are positive. -/
@[simp, grind =]
theorem isPositive_append {n : ℕ} (u v : BraidWord n) :
    IsPositive (u ++ v) ↔ u.IsPositive ∧ v.IsPositive := by
  simp only [isPositive_iff, List.mem_append, or_imp, forall_and]

/-- Adjoining an uncrossed top strand preserves positivity. -/
@[simp, grind =]
theorem isPositive_strandIncl {n : ℕ} (w : BraidWord (n + 1)) :
    IsPositive w.strandIncl ↔ w.IsPositive := by
  simp only [isPositive_iff, strandIncl_def, List.mem_map, Prod.forall]
  constructor
  · intro h a b hab
    exact h a.castSucc b ⟨(a, b), hab, rfl⟩
  · rintro h a b ⟨⟨c, d⟩, hcd, hEq⟩
    cases hEq
    exact h c d hcd

/-- Reversing the order of letters in a braid word preserves positivity. -/
@[simp, grind =]
theorem isPositive_reverse {n : ℕ} (w : BraidWord n) :
    IsPositive w.reverse ↔ w.IsPositive := by
  simp [isPositive_iff]

/-- The single positive crossing `[(0, 1)]` on two strands is a positive braid word. -/
theorem isPositive_single_pos : IsPositive ([(0, 1)] : BraidWord 2) := by
  simp [isPositive_iff]

/-- The single negative crossing `[(0, -1)]` on two strands is not a positive braid word. -/
theorem not_isPositive_single_neg : ¬ IsPositive ([(0, -1)] : BraidWord 2) := by
  simp [isPositive_iff]

/-- At every crossing `c` of a closed braid, exactly two distinct Seifert circles pass through `c`,
corresponding to the two adjacent strand positions of the `c`-th letter. -/
theorem card_circlesAt_seifertState_closure {n : ℕ} (w : BraidWord n) (c : Fin w.length) :
    #(w.closure.toPDCode.circlesAt w.closure.seifertState c) = 2 := by
  rw [PDCode.card_circlesAt_eq_two_iff]
  have h01 : (⟦w.closure.crossing c 1⟧ : w.closure.CrossingCircle w.closure.seifertState) =
      ⟦w.closure.crossing c 0⟧ := by
    have hsm := PDCode.CrossingCircle.mk_crossing_slotSmoothing
      (D := w.closure.toPDCode) (s := w.closure.seifertState) c 0
    rwa [w.smoothingChoice_seifertState_closure c,
      show slotSmoothing true 0 = 1 by rw [slotSmoothing_true]; decide] at hsm
  intro heq
  have hout :
      (⟦w.closure.crossing c (w.outgoingSlot c (strandSucc w[c.val].1))⟧ :
        w.closure.CrossingCircle w.closure.seifertState) =
      ⟦w.closure.crossing c (w.outgoingSlot c (strand w[c.val].1))⟧ := by
    rw [w.outgoingSlot_strandSucc c, w.outgoingSlot_strand c, h01, heq]
  exact strand_ne_strandSucc w[c.val].1
    (w.eq_of_seifertCircle_mk_closure_outgoingSlot_eq
      (w.mem_crossingsAt_strandSucc c) (w.mem_crossingsAt_strand c) hout).symm

/-- Every crossing of the closure of a positive braid word has crossing sign `1`. -/
theorem IsPositive.crossingSign_closure {n : ℕ} {w : BraidWord n} (hw : w.IsPositive)
    (j : Fin w.length) :
    w.closure.crossingSign j = 1 := by
  rw [BraidWord.crossingSign_closure, hw w[j.val] (List.getElem_mem j.isLt), Units.val_one]

/-- For a positive braid word, the Seifert state of its closure selects the `A`-smoothing (`true`)
at every crossing. -/
theorem IsPositive.seifertState_closure {n : ℕ} {w : BraidWord n} (hw : w.IsPositive) :
    w.closure.seifertState = fun _ ↦ true := by
  funext j
  exact w.closure.seifertState_eq_true_iff.mpr (hw.crossingSign_closure j)

/-- The closure of a positive braid word of length `ℓ` has `ℓ` positive crossings. -/
theorem IsPositive.positiveCrossingCount_closure {n : ℕ} {w : BraidWord n} (hw : w.IsPositive) :
    w.closure.positiveCrossingCount = w.length := by
  rw [BraidWord.positiveCrossingCount_closure,
    List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (hw x hx)]

/-- The closure of a positive braid word has zero negative crossings. -/
theorem IsPositive.negativeCrossingCount_closure {n : ℕ} {w : BraidWord n} (hw : w.IsPositive) :
    w.closure.negativeCrossingCount = 0 := by
  rw [BraidWord.negativeCrossingCount_closure, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x hx
  rw [hw x hx]
  decide

/-- The writhe of the closure of a positive braid word equals its word length. -/
theorem IsPositive.writhe_closure {n : ℕ} {w : BraidWord n} (hw : w.IsPositive) :
    w.closure.writhe = w.length := by
  rw [w.closure.writhe_eq_positiveCrossingCount_sub_negativeCrossingCount,
    hw.positiveCrossingCount_closure, hw.negativeCrossingCount_closure, Nat.cast_zero, sub_zero]

/-- For a positive braid word on `k + 1` strands, every Laurent exponent strictly below
`w.length - k` has coefficient zero in the Jones polynomial of its closure. -/
theorem IsPositive.coeff_jonesPolynomial_closure_eq_zero_of_lt {k : ℕ} {w : BraidWord (k + 1)}
    (hw : w.IsPositive) {d : ℤ} (hd : d < (w.length : ℤ) - k) :
    w.closure.jonesPolynomial.coeff d = 0 := by
  refine w.coeff_jonesPolynomial_closure_eq_zero_of_lt ?_
  rw [hw.positiveCrossingCount_closure, hw.negativeCrossingCount_closure]
  omega

/-- For a positive braid word `w` on `k + 1` strands, the minimum-degree coefficient of
`w.closure.jonesPolynomial` at `T ^ (w.length - k)` equals `(-1) ^ (w.length + k)`. -/
theorem IsPositive.coeff_jonesPolynomial_closure_min {k : ℕ} {w : BraidWord (k + 1)}
    (hw : w.IsPositive) :
    w.closure.jonesPolynomial.coeff ((w.length : ℤ) - k) = (-1 : ℤ) ^ (w.length + k) := by
  rw [w.closure.jonesPolynomial_def, AddMonoidAlgebra.coeff_sum, sum_apply]
  have hfneg_zero (s : Fin w.length → Bool) :
      #{j : Fin w.length | w.closure.crossingSign j = -1 ∧ s j = true} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    rw [hw.crossingSign_closure j]
    simp
  rw [Finset.sum_eq_single w.closure.seifertState]
  · have hfpos_zero :
        #{j : Fin w.length |
          w.closure.crossingSign j = 1 ∧ w.closure.seifertState j = false} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      rw [hw.seifertState_closure]
      simp
    have hseif_sub : w.closure.toPDCode.stateLoopCount w.closure.seifertState - 1 = k := by
      rw [w.stateLoopCount_seifertState_closure, Nat.add_sub_cancel]
    rw [w.closure.jonesStateWeight_eq_pow_mul_T, hw.writhe_closure, hfpos_zero,
      hfneg_zero w.closure.seifertState, Nat.cast_zero, add_zero, sub_zero, hseif_sub,
      mul_assoc, coeff_neg_one_pow_mul, coeff_T_mul,
      show (w.length : ℤ) - (k : ℤ) - (w.length : ℤ) = -(k : ℤ) by omega,
      OrientedPDCode.coeff_neg_T_add_T_neg_pow_neg, ← pow_add]
  · intro s _ hs
    obtain ⟨c, hsc⟩ := Function.ne_iff.mp hs
    have hsc_false : s c = false := by
      rw [hw.seifertState_closure] at hsc
      exact Bool.eq_false_iff.mpr hsc
    let s₁ : Fin w.length → Bool := Function.update w.closure.seifertState c false
    have hst : ∀ j, j ≠ c → w.closure.seifertState j = s₁ j := fun j hj ↦ by
      simp [s₁, hj]
    have hc_ne : w.closure.seifertState c ≠ s₁ c := by
      simp [s₁, hw.seifertState_closure]
    have h2 := w.card_circlesAt_seifertState_closure c
    have h1 := w.closure.toPDCode.card_circlesAt_eq_one_of_card_circlesAt_eq_two hst hc_ne h2
    have hadd := w.closure.toPDCode.stateLoopCount_add_card_circlesAt hst
    rw [w.stateLoopCount_seifertState_closure, h1, h2] at hadd
    have hs₁_loops : w.closure.toPDCode.stateLoopCount s₁ = k := by omega
    have hle_loops := w.closure.toPDCode.stateLoopCount_le_add_card_filter_ne s₁ s
    have hpos_loops : 1 ≤ w.closure.toPDCode.stateLoopCount s :=
      w.closure.toPDCode.one_le_stateLoopCount (Fin.pos c).ne' s
    have hfilter_eq :
        (univ.filter fun j : Fin w.length ↦ w.closure.crossingSign j = 1 ∧ s j = false) =
          insert c (univ.filter fun j : Fin w.length ↦ s₁ j ≠ s j) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, hw.crossingSign_closure j]
      by_cases hj : j = c
      · subst hj
        simp [s₁, hsc_false]
      · simp only [s₁, hj, Function.update_of_ne hj, false_or, hw.seifertState_closure]
        cases s j <;> decide
    have hc_notMem : c ∉ (univ.filter fun j : Fin w.length ↦ s₁ j ≠ s j) := by
      simp [s₁, hsc_false]
    have hcard_pos :
        #{j : Fin w.length | w.closure.crossingSign j = 1 ∧ s j = false} =
          #{j : Fin w.length | s₁ j ≠ s j} + 1 :=
      (congrArg Finset.card hfilter_eq).trans (Finset.card_insert_of_notMem hc_notMem)
    rw [w.closure.jonesStateWeight_eq_pow_mul_T s, hw.writhe_closure, hfneg_zero s,
      Nat.cast_zero, sub_zero, mul_assoc, coeff_neg_one_pow_mul, coeff_T_mul,
      OrientedPDCode.coeff_neg_T_add_T_neg_pow_eq_zero_of_lt (by omega), mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- The Jones polynomial of the closure of any positive braid word on `k + 1` strands is nonzero. -/
theorem IsPositive.jonesPolynomial_closure_ne_zero {k : ℕ} {w : BraidWord (k + 1)}
    (hw : w.IsPositive) :
    w.closure.jonesPolynomial ≠ 0 := by
  intro hzero
  have hcoeff := congrArg (fun f : ℤ[T;T⁻¹] ↦ f.coeff ((w.length : ℤ) - k)) hzero
  rw [hw.coeff_jonesPolynomial_closure_min, AddMonoidAlgebra.coeff_zero,
    zero_apply] at hcoeff
  exact pow_ne_zero (w.length + k) (by decide : (-1 : ℤ) ≠ 0) hcoeff

/-- If a positive braid word `w` on `k + 1` strands has length strictly greater than `k`, then the
Jones polynomial of its closure is not `1`. -/
theorem IsPositive.jonesPolynomial_closure_ne_one {k : ℕ} {w : BraidWord (k + 1)}
    (hw : w.IsPositive) (h : k < w.length) :
    w.closure.jonesPolynomial ≠ 1 := by
  intro hone
  have hcoeff := congrArg (fun f : ℤ[T;T⁻¹] ↦ f.coeff ((w.length : ℤ) - k)) hone
  have hzero : (1 : ℤ[T;T⁻¹]).coeff ((w.length : ℤ) - k) = 0 := by
    rw [← T_zero, T_apply, ite_eq_right_iff]
    omega
  rw [hw.coeff_jonesPolynomial_closure_min, hzero] at hcoeff
  exact pow_ne_zero (w.length + k) (by decide : (-1 : ℤ) ≠ 0) hcoeff

/-- If a positive braid word `w` on `k + 1` strands has length strictly greater than `k`, its
oriented closure diagram is not Reidemeister equivalent to the crossing-free unknot. -/
theorem IsPositive.not_reidemeisterEquiv_closure_unknot {k : ℕ} {w : BraidWord (k + 1)}
    (hw : w.IsPositive) (h : k < w.length) (o : Bool) :
    ¬ OrientedPDCode.ReidemeisterEquiv w.closure (OrientedPDCode.unknot o) := by
  intro heq
  have hj := heq.jonesPolynomial_eq
  rw [OrientedPDCode.jonesPolynomial_unknot] at hj
  exact hw.jonesPolynomial_closure_ne_one h hj

/-- If a positive braid word `w` on `k + 1` strands has length strictly greater than `k`, the
Markov braid `⟨k, w.toBraid⟩` is not Markov equivalent to the one-strand trivial braid `⟨0, 1⟩`. -/
theorem IsPositive.not_markovEquiv_toBraid_one {k : ℕ} {w : BraidWord (k + 1)}
    (hw : w.IsPositive) (h : k < w.length) :
    ¬ MarkovEquiv ⟨k, w.toBraid⟩ ⟨0, 1⟩ := by
  intro hM
  have hR := hM.reidemeisterEquiv_closure (w := w) (w' := ([] : BraidWord 1)) rfl toBraid_nil
  have hunknot : closure ([] : BraidWord 1) = OrientedPDCode.unknot true := by
    rw [closure_nil]
    exact OrientedPDCode.unlinkEquiv.symm.injective (by simp)
  rw [hunknot] at hR
  exact hw.not_reidemeisterEquiv_closure_unknot h true hR

end PositiveBraids

end BraidWord

end TauCeti
