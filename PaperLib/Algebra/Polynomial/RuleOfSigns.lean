module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Algebra.Polynomial.Splits

import TauCeti.Algebra.Polynomial.Coeff.SignVariations
import TauCeti.Algebra.Polynomial.CompNegX
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Algebra.Polynomial.Taylor

/-!
# Exact Descartes' Rule of Signs and Derivative Sign Variations for Split Polynomials

This module extends `Mathlib.Algebra.Polynomial.RuleOfSigns`,
`TauCeti.Algebra.Polynomial.Coeff.SignVariations`, and `TauCeti.Algebra.Polynomial.Taylor` with the
variation–reflection bound, exact Descartes' rule of signs for split univariate polynomials, the
ascending coefficient-list and leading-zero-count root-signature formula, and exact shifted
root counting via iterated derivatives over linearly ordered strict ordered commutative rings.

## Main declarations

* `List.leadingZeroCount`, `List.leadingZeroCount_def`, `List.leadingZeroCount_nil`,
  `List.leadingZeroCount_zero_cons`, `List.leadingZeroCount_cons_of_ne_zero`,
  `List.leadingZeroCount_map_sign`: number of leading zeros of a list in a linearly ordered type
  with zero (without requiring `DecidableEq`).
* `Polynomial.signVariations_add_signVariations_comp_neg_X_le`,
  `Polynomial.signVariations_add_signVariations_comp_neg_X_le_natDegree`: the
  variation–reflection bound `P.signVariations + (P.comp (-X)).signVariations ≤
  P.natDegree - P.natTrailingDegree`.
* `Polynomial.roots_countP_neg_eq_pos_comp_neg_X`,
  `Polynomial.roots_countP_neg_le_signVariations_comp_neg_X`: negative-root count identity and
  Descartes' upper bound for negative roots.
* `Polynomial.roots_countP_pos_eq_signVariations_of_card_roots`,
  `Polynomial.roots_countP_neg_eq_signVariations_comp_neg_X_of_card_roots`,
  `Polynomial.roots_countP_pos_eq_signVariations_of_splits`,
  `Polynomial.roots_countP_neg_eq_signVariations_comp_neg_X_of_splits`: exact Descartes' rule of
  signs for positive and negative roots of split polynomials.
* `Polynomial.signVariations_eq_signVariations_ofFn_append_one`,
  `Polynomial.leadingZeroCount_ofFn_append_one`,
  `Polynomial.roots_countP_pos_sub_countP_neg_eq_of_card_roots`,
  `Polynomial.roots_countP_pos_sub_countP_neg_eq_of_splits`: ascending coefficient-sign list,
  leading-zero multiplicity at `0`, and monic split root-signature identity.
* `Polynomial.roots_taylor`,
  `Polynomial.sign_eval_iterate_derivative_eq_sign_coeff_taylor`,
  `Polynomial.roots_countP_gt_eq_signVariations_of_card_roots`,
  `Polynomial.roots_countP_gt_eq_signVariations_of_splits`,
  `Polynomial.roots_countP_lt_eq_signVariations_of_card_roots`,
  `Polynomial.roots_countP_lt_eq_signVariations_of_splits`,
  `Polynomial.leadingZeroCount_iterate_derivative_eq_count_roots`: exact shifted root counting and
  root-multiplicity extraction via iterated formal derivatives.
* `Polynomial.split_quartic_witness_int`,
  `Polynomial.split_quartic_deriv_signVariations_witness_int`,
  `Polynomial.not_splits_quadratic_signVariations_witness`,
  `Polynomial.strict_signVariations_reflection_bound_witness`: concrete split polynomial
  witnesses and sharpness counterexamples.

## References

* Hoon Hong, Daniel Profili, J. Rafael Sendra, *Conditions for eigenvalue configurations of two
  real symmetric matrices (signature approach)*, arXiv:2401.00866 (2024) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace List

section LeadingZeroCount

variable {α β : Type*} [Zero α] [LinearOrder α] [Zero β] [LinearOrder β]

/-- The number of leading zero entries of a list `l` in a linearly ordered type with zero. -/
def leadingZeroCount (l : List α) : ℕ :=
  (l.takeWhile (fun x ↦ SignType.sign x == 0)).length

/-- Definitional equality for `List.leadingZeroCount`. -/
theorem leadingZeroCount_def (l : List α) :
    leadingZeroCount l = (l.takeWhile (fun x ↦ SignType.sign x == 0)).length :=
  rfl

@[simp, grind =]
theorem leadingZeroCount_nil : leadingZeroCount ([] : List α) = 0 :=
  rfl

@[simp, grind =]
theorem leadingZeroCount_zero_cons (l : List α) :
    leadingZeroCount ((0 : α) :: l) = leadingZeroCount l + 1 := by
  simp [leadingZeroCount_def]

@[simp, grind =]
theorem leadingZeroCount_cons_of_ne_zero {a : α} (l : List α) (ha : a ≠ 0) :
    leadingZeroCount (a :: l) = 0 := by
  have hs : SignType.sign a ≠ 0 := sign_ne_zero.mpr ha
  simp [leadingZeroCount_def, hs]

/-- The leading zero count never exceeds the length of the list. -/
theorem leadingZeroCount_le_length (l : List α) : l.leadingZeroCount ≤ l.length :=
  (List.takeWhile_prefix _).length_le

/-- `List.leadingZeroCount` depends only on the elementwise `SignType.sign` list. -/
theorem leadingZeroCount_congr {l₁ : List α} {l₂ : List β}
    (h : l₁.map SignType.sign = l₂.map SignType.sign) :
    leadingZeroCount l₁ = leadingZeroCount l₂ := by
  have hlen : l₁.length = l₂.length := by
    simpa using congrArg List.length h
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rcases eq_or_ne a 0 with rfl | ha
      · have hb : b = 0 := sign_eq_zero_iff.mp (by rw [← h.1, sign_zero])
        subst hb
        simp [ih h.2 hlen]
      · have hb : b ≠ 0 := fun hb0 ↦ ha (sign_eq_zero_iff.mp (by rw [h.1, hb0, sign_zero]))
        rw [leadingZeroCount_cons_of_ne_zero _ ha, leadingZeroCount_cons_of_ne_zero _ hb]

/-- Mapping a zero-preserving/zero-detecting function preserves `List.leadingZeroCount`. -/
theorem leadingZeroCount_map {f : α → β} (hf : ∀ x, SignType.sign (f x) = SignType.sign x)
    (l : List α) : leadingZeroCount (l.map f) = leadingZeroCount l :=
  leadingZeroCount_congr (by rw [List.map_map]; exact List.map_congr_left fun x _ ↦ hf x)

@[simp, grind =]
theorem leadingZeroCount_map_sign (l : List α) :
    leadingZeroCount (l.map SignType.sign) = leadingZeroCount l :=
  leadingZeroCount_map (fun x ↦ by cases SignType.sign x <;> decide) l

/-- Prepending `n` zeros increases `List.leadingZeroCount` by `n`. -/
@[simp]
theorem leadingZeroCount_replicate_zero_append (n : ℕ) (l : List α) :
    leadingZeroCount (List.replicate n (0 : α) ++ l) = n + leadingZeroCount l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, leadingZeroCount_zero_cons, ih]
    omega

/-- The leading zero count of `n` zeros is `n`. -/
@[simp]
theorem leadingZeroCount_replicate_zero (n : ℕ) :
    leadingZeroCount (List.replicate n (0 : α)) = n := by
  simpa using leadingZeroCount_replicate_zero_append n ([] : List α)

/-- Every index strictly below `l.leadingZeroCount` holds `0`. -/
theorem getElem_eq_zero_of_lt_leadingZeroCount {l : List α} {i : ℕ}
    (hi : i < l.leadingZeroCount) :
    l[i]'(hi.trans_le (leadingZeroCount_le_length l)) = 0 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    by_cases ha : a = 0
    · subst ha
      cases i with
      | zero => rfl
      | succ i =>
        rw [leadingZeroCount_zero_cons] at hi
        exact ih (Nat.succ_lt_succ_iff.mp hi)
    · rw [leadingZeroCount_cons_of_ne_zero l ha] at hi
      simp at hi

/-- When `l.leadingZeroCount < l.length`, the entry at index `l.leadingZeroCount` is nonzero. -/
theorem getElem_leadingZeroCount_ne_zero {l : List α} (h : l.leadingZeroCount < l.length) :
    l[l.leadingZeroCount]'h ≠ 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : a = 0
    · subst ha
      simp only [leadingZeroCount_zero_cons, List.length_cons] at h ⊢
      exact ih (Nat.succ_lt_succ_iff.mp h)
    · simp [leadingZeroCount_cons_of_ne_zero l ha, ha]

/-- Characterization of `List.leadingZeroCount` as the index of the first nonzero entry. -/
theorem leadingZeroCount_eq_of_forall_lt_eq_zero {l : List α} {k : ℕ} (hk : k < l.length)
    (hz : ∀ (i : ℕ) (hi : i < k), l[i]'(hi.trans hk) = 0) (hnz : l[k]'hk ≠ 0) :
    l.leadingZeroCount = k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    cases k with
    | zero =>
      have ha : a ≠ 0 := by simpa using hnz
      exact leadingZeroCount_cons_of_ne_zero l ha
    | succ k =>
      have ha : a = 0 := hz 0 (Nat.zero_lt_succ k)
      subst ha
      rw [leadingZeroCount_zero_cons]
      congr 1
      refine ih (Nat.succ_lt_succ_iff.mp hk) (fun i hi ↦ ?_) (by simpa using hnz)
      exact hz (i + 1) (Nat.succ_lt_succ hi)

end LeadingZeroCount

end List

namespace Polynomial

/-! ### 1. Reflection `X ↦ -X` and Variation–Reflection Bound -/

section ReflectionBound

/-- When `P.eraseLead ≠ 0`, erasing the leading term preserves `natTrailingDegree`. -/
theorem natTrailingDegree_eraseLead_eq {R : Type*} [Semiring R] {P : R[X]}
    (hQ : P.eraseLead ≠ 0) :
    P.eraseLead.natTrailingDegree = P.natTrailingDegree := by
  have hP : P ≠ 0 := by
    rintro rfl
    simp at hQ
  have hlt : P.eraseLead.natDegree < P.natDegree := by
    have hpos : 0 < P.natDegree := natDegree_pos_of_eraseLead_ne_zero hQ
    have hle : P.eraseLead.natDegree ≤ P.natDegree - 1 := eraseLead_natDegree_le P
    omega
  have hQm : P.coeff P.eraseLead.natTrailingDegree ≠ 0 := by
    have hne : P.eraseLead.coeff P.eraseLead.natTrailingDegree ≠ 0 :=
      coeff_natTrailingDegree_ne_zero.mpr hQ
    have hm_lt : P.eraseLead.natTrailingDegree < P.natDegree :=
      (natTrailingDegree_le_natDegree P.eraseLead).trans_lt hlt
    rwa [eraseLead_coeff_of_ne _ hm_lt.ne] at hne
  have hPt_le : P.natTrailingDegree ≤ P.eraseLead.natTrailingDegree :=
    natTrailingDegree_le_of_ne_zero hQm
  have hPt_lt : P.natTrailingDegree < P.natDegree :=
    hPt_le.trans_lt ((natTrailingDegree_le_natDegree P.eraseLead).trans_lt hlt)
  have hQt : P.eraseLead.coeff P.natTrailingDegree ≠ 0 := by
    rw [eraseLead_coeff_of_ne _ hPt_lt.ne]
    exact coeff_natTrailingDegree_ne_zero.mpr hP
  exact le_antisymm (natTrailingDegree_le_of_ne_zero hQt) hPt_le

private lemma sign_neg_one_pow_mul {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (m : ℕ) (x : R) :
    SignType.sign ((-1 : R) ^ m * x) = (-1 : SignType) ^ m * SignType.sign x := by
  rw [sign_mul, sign_pow, Left.sign_neg, sign_one]

private lemma sign_ite_pair_sum {s₁ s₂ : SignType} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) {d k : ℕ}
    (hdk : k < d) :
    (if s₁ = -s₂ then 1 else 0) +
      (if (-1 : SignType) ^ d * s₁ = -((-1 : SignType) ^ k * s₂) then 1 else 0) ≤ d - k := by
  by_cases h1 : d - k = 1
  · have hd : d = k + 1 := by omega
    subst hd
    have hp : (-1 : SignType) ^ (k + 1) = -((-1 : SignType) ^ k) := by
      rw [pow_succ, mul_neg_one]
    rw [hp]
    have hpow : (-1 : SignType) ^ k = 1 ∨ (-1 : SignType) ^ k = -1 :=
      neg_one_pow_eq_or SignType k
    rcases hpow with hk | hk <;> rw [hk] <;>
      rcases s₁.trichotomy with rfl | rfl | rfl <;>
      rcases s₂.trichotomy with rfl | rfl | rfl <;>
      simp_all
  · have h2 : 2 ≤ d - k := by omega
    split_ifs <;> omega

/-- **Variation–reflection bound**: over any linearly ordered strict ordered ring `R`, the sum of
the sign variations of `P` and of `P(-X)` is at most `P.natDegree - P.natTrailingDegree`. -/
theorem signVariations_add_signVariations_comp_neg_X_le {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] (P : R[X]) :
    P.signVariations + (P.comp (-X)).signVariations ≤ P.natDegree - P.natTrailingDegree := by
  generalize hn : P.natDegree = n
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases hP : P = 0
    · simp [hP]
    by_cases hQ : P.eraseLead = 0
    · have hP_neg : (P.comp (-X)).eraseLead = 0 := by
        rw [eraseLead_comp_neg_X, hQ, zero_comp]
      have hs1 : SignType.sign P.leadingCoeff ≠ 0 := sign_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP)
      have hV1 : P.signVariations = 0 := by
        rw [signVariations_eq_eraseLead_add_ite hP, hQ, signVariations_zero, leadingCoeff_zero,
          sign_zero, neg_zero, ite_eq_right hs1]
      have hP_neg0 : P.comp (-X) ≠ 0 := mt comp_neg_X_eq_zero_iff.mp hP
      have hs2 : SignType.sign (P.comp (-X)).leadingCoeff ≠ 0 :=
        sign_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP_neg0)
      have hV2 : (P.comp (-X)).signVariations = 0 := by
        rw [signVariations_eq_eraseLead_add_ite hP_neg0, hP_neg, signVariations_zero,
          leadingCoeff_zero, sign_zero, neg_zero, ite_eq_right hs2]
      rw [hV1, hV2]
      exact Nat.zero_le _
    · have hk_lt : P.eraseLead.natDegree < P.natDegree := by
        have hpos : 0 < P.natDegree := natDegree_pos_of_eraseLead_ne_zero hQ
        have hle : P.eraseLead.natDegree ≤ P.natDegree - 1 := eraseLead_natDegree_le P
        omega
      have hih := ih P.eraseLead.natDegree (hn ▸ hk_lt) P.eraseLead rfl
      have htrail : P.eraseLead.natTrailingDegree = P.natTrailingDegree :=
        natTrailingDegree_eraseLead_eq hQ
      have hP_neg0 : P.comp (-X) ≠ 0 := mt comp_neg_X_eq_zero_iff.mp hP
      have hV1 := signVariations_eq_eraseLead_add_ite hP
      have hV2 := signVariations_eq_eraseLead_add_ite hP_neg0
      rw [eraseLead_comp_neg_X, comp_neg_X_leadingCoeff_eq, comp_neg_X_leadingCoeff_eq,
        sign_neg_one_pow_mul, sign_neg_one_pow_mul] at hV2
      have hs1 : SignType.sign P.leadingCoeff ≠ 0 := by simp [hP]
      have hs2 : SignType.sign P.eraseLead.leadingCoeff ≠ 0 := by simp [hQ]
      have hstep := sign_ite_pair_sum hs1 hs2 hk_lt
      have htrail_le : P.natTrailingDegree ≤ P.eraseLead.natDegree := by
        rw [← htrail]
        exact natTrailingDegree_le_natDegree P.eraseLead
      omega

/-- Corollary of `Polynomial.signVariations_add_signVariations_comp_neg_X_le`:
`P.signVariations + (P.comp (-X)).signVariations ≤ P.natDegree`. -/
theorem signVariations_add_signVariations_comp_neg_X_le_natDegree {R : Type*} [Ring R]
    [LinearOrder R] [IsStrictOrderedRing R] (P : R[X]) :
    P.signVariations + (P.comp (-X)).signVariations ≤ P.natDegree :=
  (signVariations_add_signVariations_comp_neg_X_le P).trans (Nat.sub_le _ _)

end ReflectionBound

/-! ### 2. Negative Roots and Exact Descartes' Rule for Split Polynomials -/

section ExactDescartes

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The number of negative roots of `P` (counted with multiplicity) equals the number of positive
roots of `P(-X)`. -/
theorem roots_countP_neg_eq_pos_comp_neg_X (P : R[X]) :
    P.roots.countP (· < 0) = (P.comp (-X)).roots.countP (0 < ·) := by
  rw [roots_comp_neg_X, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
  exact Multiset.countP_congr rfl fun x _ ↦ propext neg_pos.symm

/-- **Descartes' Rule of Signs for negative roots**: the number of negative roots of `P` (counted
with multiplicity) is at most `(P.comp (-X)).signVariations`. -/
theorem roots_countP_neg_le_signVariations_comp_neg_X (P : R[X]) :
    P.roots.countP (· < 0) ≤ (P.comp (-X)).signVariations := by
  rw [roots_countP_neg_eq_pos_comp_neg_X]
  exact (P.comp (-X)).roots_countP_pos_le_signVariations

/-- Partition of `P.roots` into positive roots, negative roots, and the zero root (whose
multiplicity is `P.natTrailingDegree`). -/
theorem roots_countP_pos_add_countP_neg_add_natTrailingDegree (P : R[X]) :
    P.roots.countP (0 < ·) + P.roots.countP (· < 0) + P.natTrailingDegree = P.roots.card := by
  rw [← count_zero_roots P]
  have hpart (s : Multiset R) :
      s.countP (0 < ·) + s.countP (· < 0) + s.count 0 = s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.count_cons, Multiset.card_cons]
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · rw [ite_eq_right ha.not_gt, ite_eq_left ha, ite_eq_right ha.ne.symm]; omega
      · rw [ite_eq_right (lt_irrefl (0 : R)), ite_eq_left rfl]; omega
      · rw [ite_eq_left ha, ite_eq_right ha.not_gt, ite_eq_right ha.ne]; omega
  exact hpart P.roots

/-- For any polynomial `P` over a linearly ordered strict ordered commutative ring, the total
number of nonzero roots (counted with multiplicity) is at most `P.natDegree - P.natTrailingDegree`.
-/
theorem roots_countP_pos_add_countP_neg_le (P : R[X]) :
    P.roots.countP (0 < ·) + P.roots.countP (· < 0) ≤ P.natDegree - P.natTrailingDegree := by
  have hpart := roots_countP_pos_add_countP_neg_add_natTrailingDegree P
  have hcard := card_roots' P
  omega

/-- **Exact Descartes' Rule of Signs (positive roots, root-count form)**: if `P` has as many
roots (counted with multiplicity) as its degree, then the number of positive roots equals
`P.signVariations`. -/
theorem roots_countP_pos_eq_signVariations_of_card_roots {P : R[X]}
    (hP : P.roots.card = P.natDegree) :
    P.roots.countP (0 < ·) = P.signVariations := by
  have hpart := roots_countP_pos_add_countP_neg_add_natTrailingDegree P
  have hpos := P.roots_countP_pos_le_signVariations
  have hneg := P.roots_countP_neg_le_signVariations_comp_neg_X
  have hbound := signVariations_add_signVariations_comp_neg_X_le P
  omega

/-- **Exact Descartes' Rule of Signs (negative roots, root-count form)**: if `P` has as many
roots (counted with multiplicity) as its degree, then the number of negative roots equals
`(P.comp (-X)).signVariations`. -/
theorem roots_countP_neg_eq_signVariations_comp_neg_X_of_card_roots {P : R[X]}
    (hP : P.roots.card = P.natDegree) :
    P.roots.countP (· < 0) = (P.comp (-X)).signVariations := by
  have hpart := roots_countP_pos_add_countP_neg_add_natTrailingDegree P
  have hpos := P.roots_countP_pos_le_signVariations
  have hneg := P.roots_countP_neg_le_signVariations_comp_neg_X
  have hbound := signVariations_add_signVariations_comp_neg_X_le P
  omega

/-- Equality in the variation–reflection bound whenever `P.roots.card = P.natDegree`. -/
theorem signVariations_add_signVariations_comp_neg_X_eq_of_card_roots {P : R[X]}
    (hP : P.roots.card = P.natDegree) :
    P.signVariations + (P.comp (-X)).signVariations = P.natDegree - P.natTrailingDegree := by
  have hpart := roots_countP_pos_add_countP_neg_add_natTrailingDegree P
  have h1 := roots_countP_pos_eq_signVariations_of_card_roots hP
  have h2 := roots_countP_neg_eq_signVariations_comp_neg_X_of_card_roots hP
  omega

/-- **Exact Descartes' Rule of Signs (positive roots, `Splits` form)**: if `P` splits over `R`,
then the number of positive roots of `P` equals `P.signVariations`. -/
theorem roots_countP_pos_eq_signVariations_of_splits {P : R[X]} (hP : P.Splits) :
    P.roots.countP (0 < ·) = P.signVariations :=
  roots_countP_pos_eq_signVariations_of_card_roots (splits_iff_card_roots.mp hP)

/-- **Exact Descartes' Rule of Signs (negative roots, `Splits` form)**: if `P` splits over `R`,
then the number of negative roots of `P` equals `(P.comp (-X)).signVariations`. -/
theorem roots_countP_neg_eq_signVariations_comp_neg_X_of_splits {P : R[X]} (hP : P.Splits) :
    P.roots.countP (· < 0) = (P.comp (-X)).signVariations :=
  roots_countP_neg_eq_signVariations_comp_neg_X_of_card_roots (splits_iff_card_roots.mp hP)

/-- Equality in the variation–reflection bound whenever `P.Splits`. -/
theorem signVariations_add_signVariations_comp_neg_X_eq_of_splits {P : R[X]} (hP : P.Splits) :
    P.signVariations + (P.comp (-X)).signVariations = P.natDegree - P.natTrailingDegree :=
  signVariations_add_signVariations_comp_neg_X_eq_of_card_roots (splits_iff_card_roots.mp hP)

end ExactDescartes

/-! ### 3. Ascending Coefficient Sign List, Leading Zero Count, and Root Signature -/

section AscendingListAndSignature

/-- For a monic polynomial `P` of degree `n` over a linearly ordered strict ordered semiring,
`P.signVariations` equals the sign variations of the ascending coefficient-sign list
`(List.ofFn fun j : Fin n ↦ SignType.sign (P.coeff j.val)) ++ [1]`. -/
theorem signVariations_eq_signVariations_ofFn_append_one {R : Type*} [Semiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {P : R[X]} {n : ℕ} (hmon : P.Monic) (hdeg : P.natDegree = n) :
    List.signVariations ((List.ofFn fun j : Fin n ↦ SignType.sign (P.coeff j.val)) ++ [1]) =
      P.signVariations := by
  have hn : P.coeff n = 1 := by
    rw [← hdeg]
    exact hmon.leadingCoeff
  have hmap :
      ((List.range (n + 1)).map P.coeff).map SignType.sign =
        (List.ofFn fun j : Fin n ↦ SignType.sign (P.coeff j.val)) ++ [1] := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    have hi_le : i ≤ n := Nat.le_of_lt_succ (by simpa using hi₁)
    rcases lt_or_eq_of_le hi_le with hi | rfl
    · simp [hi]
    · simp [hn]
  rw [signVariations_eq_signVariations_map_coeff_range hdeg.le,
    ← List.signVariations_map_sign ((List.range (n + 1)).map P.coeff), hmap]

/-- For a monic polynomial `P` of degree `n` over a linearly ordered strict ordered ring,
`(P.comp (-X)).signVariations` equals the sign variations of the alternating ascending sign list
`(List.ofFn fun j : Fin n ↦ (-1 : SignType) ^ j.val * SignType.sign (P.coeff j.val)) ++
[(-1 : SignType) ^ n]`. -/
theorem signVariations_comp_neg_X_eq_signVariations_ofFn {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {P : R[X]} {n : ℕ} (hmon : P.Monic) (hdeg : P.natDegree = n) :
    List.signVariations
        ((List.ofFn fun j : Fin n ↦ (-1 : SignType) ^ j.val * SignType.sign (P.coeff j.val)) ++
          [(-1 : SignType) ^ n]) =
      (P.comp (-X)).signVariations := by
  have hdeg_neg : (P.comp (-X)).natDegree = n := by rw [natDegree_comp_neg_X, hdeg]
  have hn : P.coeff n = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
  have hmap :
      ((List.range (n + 1)).map (P.comp (-X)).coeff).map SignType.sign =
        (List.ofFn fun j : Fin n ↦
          (-1 : SignType) ^ j.val * SignType.sign (P.coeff j.val)) ++ [(-1 : SignType) ^ n] := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    have hi_le : i ≤ n := Nat.le_of_lt_succ (by simpa using hi₁)
    rcases lt_or_eq_of_le hi_le with hi | heq
    · simp [hi, coeff_comp_neg_X, sign_neg_one_pow_mul]
    · subst heq
      simp [coeff_comp_neg_X, hn, sign_pow]
  rw [signVariations_eq_signVariations_map_coeff_range hdeg_neg.le,
    ← List.signVariations_map_sign ((List.range (n + 1)).map (P.comp (-X)).coeff), hmap]

/-- For a monic polynomial `P` of degree `n` over a linearly ordered strict ordered semiring, the
leading zero count of the ascending coefficient-sign list
`(List.ofFn fun j : Fin n ↦ SignType.sign (P.coeff j.val)) ++ [1]` equals
`P.natTrailingDegree`. -/
theorem leadingZeroCount_ofFn_append_one {R : Type*} [Semiring R] [LinearOrder R]
    [IsStrictOrderedRing R] {P : R[X]} {n : ℕ} (hmon : P.Monic) (hdeg : P.natDegree = n) :
    List.leadingZeroCount ((List.ofFn fun j : Fin n ↦ SignType.sign (P.coeff j.val)) ++ [1]) =
      P.natTrailingDegree := by
  have hP : P ≠ 0 := hmon.ne_zero
  set l : List SignType := (List.ofFn fun j : Fin n ↦ SignType.sign (P.coeff j.val)) ++ [1]
  have hlen : l.length = n + 1 := by simp [l]
  have hk_lt : P.natTrailingDegree < l.length := by
    rw [hlen, ← hdeg]
    exact Nat.lt_succ_of_le (natTrailingDegree_le_natDegree P)
  refine List.leadingZeroCount_eq_of_forall_lt_eq_zero hk_lt (fun i hi ↦ ?_) ?_
  · have hin : i < n := by
      have hle : P.natTrailingDegree ≤ n := hdeg ▸ natTrailingDegree_le_natDegree P
      omega
    rw [List.getElem_append_left (by simpa using hin), List.getElem_ofFn]
    simp [coeff_eq_zero_of_lt_natTrailingDegree hi]
  · have hle : P.natTrailingDegree ≤ n := hdeg ▸ natTrailingDegree_le_natDegree P
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn]
      exact sign_ne_zero.mpr (coeff_natTrailingDegree_ne_zero.mpr hP)
    · rw [List.getElem_append_right (by simpa using heq.ge)]
      simp [heq]

/-- For a monic polynomial `P` of degree `n` over a linearly ordered strict ordered commutative
ring, the leading zero count of the ascending coefficient-sign list equals the multiplicity of `0`
as a root of `P`. -/
theorem leadingZeroCount_ofFn_append_one_eq_count_zero {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {P : R[X]} {n : ℕ} (hmon : P.Monic) (hdeg : P.natDegree = n) :
    List.leadingZeroCount ((List.ofFn fun j : Fin n ↦ SignType.sign (P.coeff j.val)) ++ [1]) =
      P.roots.count 0 := by
  rw [leadingZeroCount_ofFn_append_one hmon hdeg, count_zero_roots]

/-- **Monic split root-signature identity (root-count form)**: if `P` is monic of degree `n` with
`P.roots.card = n`, then `(P.roots.countP (0 < ·) : ℤ) - (P.roots.countP (· < 0) : ℤ)` equals
`2 * (List.signVariations (s ++ [1]) : ℤ) + (List.leadingZeroCount (s ++ [1]) : ℤ) - (n : ℤ)`,
where `s := List.ofFn fun j : Fin n ↦ SignType.sign (P.coeff j.val)`. -/
theorem roots_countP_pos_sub_countP_neg_eq_of_card_roots {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {P : R[X]} {n : ℕ} (hmon : P.Monic) (hdeg : P.natDegree = n)
    (hcard : P.roots.card = n) :
    let s : List SignType := List.ofFn fun j : Fin n ↦ SignType.sign (P.coeff j.val)
    (P.roots.countP (0 < ·) : ℤ) - (P.roots.countP (· < 0) : ℤ) =
      2 * (List.signVariations (s ++ [1]) : ℤ) + (List.leadingZeroCount (s ++ [1]) : ℤ) -
        (n : ℤ) := by
  intro s
  have hpart := roots_countP_pos_add_countP_neg_add_natTrailingDegree P
  have hpos := roots_countP_pos_eq_signVariations_of_card_roots (hdeg.symm ▸ hcard)
  have hvar : List.signVariations (s ++ [1]) = P.signVariations :=
    signVariations_eq_signVariations_ofFn_append_one hmon hdeg
  have hzero : List.leadingZeroCount (s ++ [1]) = P.natTrailingDegree :=
    leadingZeroCount_ofFn_append_one hmon hdeg
  omega

/-- **Monic split root-signature identity (`Splits` form)**: if `P` is monic of degree `n` and
splits over `R`, then `(P.roots.countP (0 < ·) : ℤ) - (P.roots.countP (· < 0) : ℤ)` equals
`2 * (List.signVariations (s ++ [1]) : ℤ) + (List.leadingZeroCount (s ++ [1]) : ℤ) - (n : ℤ)`,
where `s := List.ofFn fun j : Fin n ↦ SignType.sign (P.coeff j.val)`. -/
theorem roots_countP_pos_sub_countP_neg_eq_of_splits {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {P : R[X]} {n : ℕ} (hmon : P.Monic) (hdeg : P.natDegree = n)
    (hsplit : P.Splits) :
    let s : List SignType := List.ofFn fun j : Fin n ↦ SignType.sign (P.coeff j.val)
    (P.roots.countP (0 < ·) : ℤ) - (P.roots.countP (· < 0) : ℤ) =
      2 * (List.signVariations (s ++ [1]) : ℤ) + (List.leadingZeroCount (s ++ [1]) : ℤ) -
        (n : ℤ) :=
  roots_countP_pos_sub_countP_neg_eq_of_card_roots hmon hdeg
    ((splits_iff_card_roots.mp hsplit).trans hdeg)

end AscendingListAndSignature

/-! ### 4. Shifted Root Counting via Taylor Shifts and Iterated Derivatives -/

section TaylorShiftedDescartes

/-- Shifting `P` by `b` via `Polynomial.taylor b P` shifts the root multiset by `-b`. -/
@[simp]
theorem roots_taylor {R : Type*} [CommRing R] [IsDomain R] (b : R) (P : R[X]) :
    (taylor b P).roots = P.roots.map (· - b) := by
  simpa [taylor_apply, C_1, one_mul, Ring.inverse_one] using
    roots_comp_C_mul_X_add_C P 1 b isUnit_one

/-- Over a linearly ordered strict ordered ring, the sign of `(derivative^[k] P).eval b` equals
the sign of the `k`-th coefficient of `Polynomial.taylor b P`. -/
theorem sign_eval_iterate_derivative_eq_sign_coeff_taylor {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] (P : R[X]) (b : R) (k : ℕ) :
    SignType.sign ((derivative^[k] P).eval b) = SignType.sign ((taylor b P).coeff k) := by
  have hderiv : derivative^[k] P = (Nat.factorial k) • hasseDeriv k P :=
    (congrFun (factorial_smul_hasseDeriv (R := R) (k := k)) P).symm
  have hfac_pos : (0 : R) < (Nat.factorial k : R) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [hderiv, eval_smul, nsmul_eq_mul, sign_mul, sign_pos hfac_pos, one_mul, taylor_coeff]

private lemma list_ofFn_sign_deriv_eq {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] (P : R[X]) (b : R) (m : ℕ) :
    (List.ofFn fun k : Fin m ↦ SignType.sign ((derivative^[k.val] P).eval b)) =
      List.ofFn fun k : Fin m ↦ SignType.sign ((taylor b P).coeff k.val) := by
  congr 1
  funext k
  exact sign_eval_iterate_derivative_eq_sign_coeff_taylor P b k.val

private lemma roots_taylor_countP_pos {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (b : R) (P : R[X]) :
    (taylor b P).roots.countP (0 < ·) = P.roots.countP (b < ·) := by
  rw [roots_taylor, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
  exact Multiset.countP_congr rfl fun x _ ↦ propext sub_pos

private lemma roots_taylor_countP_neg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (b : R) (P : R[X]) :
    (taylor b P).roots.countP (· < 0) = P.roots.countP (· < b) := by
  rw [roots_taylor, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
  exact Multiset.countP_congr rfl fun x _ ↦ propext sub_lt_zero

private lemma monic_taylor_of_monic {R : Type*} [CommRing R] {P : R[X]} (hmon : P.Monic) (b : R) :
    (taylor b P).Monic := by
  simpa [Monic] using leadingCoeff_taylor b P ▸ hmon.leadingCoeff

private lemma card_roots_taylor_eq {R : Type*} [CommRing R] [IsDomain R] {P : R[X]} {m : ℕ}
    (hdeg : P.natDegree = m) (hcard : P.roots.card = m) (b : R) :
    (taylor b P).roots.card = (taylor b P).natDegree := by
  rw [roots_taylor, Multiset.card_map, natDegree_taylor, hdeg, hcard]

/-- **Shifted exact Descartes' rule (roots `> b`, root-count form)**: if `P` is monic of degree
`m` with `P.roots.card = m`, then for every `b : R`, the number of roots of `P` strictly greater
than `b` (counted with multiplicity) equals the sign variations of the derivative-sign list at `b`
appended with `1`. -/
theorem roots_countP_gt_eq_signVariations_of_card_roots {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {P : R[X]} {m : ℕ} (hmon : P.Monic) (hdeg : P.natDegree = m)
    (hcard : P.roots.card = m) (b : R) :
    P.roots.countP (b < ·) =
      List.signVariations
        ((List.ofFn fun k : Fin m ↦ SignType.sign ((derivative^[k.val] P).eval b)) ++ [1]) := by
  rw [list_ofFn_sign_deriv_eq,
    signVariations_eq_signVariations_ofFn_append_one (monic_taylor_of_monic hmon b)
      (by rw [natDegree_taylor, hdeg]),
    ← roots_countP_pos_eq_signVariations_of_card_roots (card_roots_taylor_eq hdeg hcard b),
    roots_taylor_countP_pos]

/-- **Shifted exact Descartes' rule (roots `> b`, `Splits` form)**: if `P` is monic of degree `m`
and splits over `R`, then for every `b : R`, `P.roots.countP (b < ·)` equals the sign variations
of the derivative-sign list at `b` appended with `1`. -/
theorem roots_countP_gt_eq_signVariations_of_splits {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {P : R[X]} {m : ℕ} (hmon : P.Monic) (hdeg : P.natDegree = m)
    (hsplit : P.Splits) (b : R) :
    P.roots.countP (b < ·) =
      List.signVariations
        ((List.ofFn fun k : Fin m ↦ SignType.sign ((derivative^[k.val] P).eval b)) ++ [1]) :=
  roots_countP_gt_eq_signVariations_of_card_roots hmon hdeg
    ((splits_iff_card_roots.mp hsplit).trans hdeg) b

/-- **Shifted exact Descartes' rule (roots `< b`, root-count form)**: if `P` is monic of degree
`m` with `P.roots.card = m`, then for every `b : R`, the number of roots of `P` strictly less than
`b` (counted with multiplicity) equals the sign variations of the alternating derivative-sign list
at `b` appended with `(-1) ^ m`. -/
theorem roots_countP_lt_eq_signVariations_of_card_roots {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {P : R[X]} {m : ℕ} (hmon : P.Monic) (hdeg : P.natDegree = m)
    (hcard : P.roots.card = m) (b : R) :
    P.roots.countP (· < b) =
      List.signVariations
        ((List.ofFn fun k : Fin m ↦
            (-1 : SignType) ^ k.val * SignType.sign ((derivative^[k.val] P).eval b)) ++
          [(-1 : SignType) ^ m]) := by
  have hfun :
      (List.ofFn fun k : Fin m ↦
          (-1 : SignType) ^ k.val * SignType.sign ((derivative^[k.val] P).eval b)) =
        List.ofFn fun k : Fin m ↦
          (-1 : SignType) ^ k.val * SignType.sign ((taylor b P).coeff k.val) := by
    congr 1; funext k; rw [sign_eval_iterate_derivative_eq_sign_coeff_taylor]
  rw [hfun, signVariations_comp_neg_X_eq_signVariations_ofFn (monic_taylor_of_monic hmon b)
      (by rw [natDegree_taylor, hdeg]),
    ← roots_countP_neg_eq_signVariations_comp_neg_X_of_card_roots
      (card_roots_taylor_eq hdeg hcard b),
    roots_taylor_countP_neg]

/-- **Shifted exact Descartes' rule (roots `< b`, `Splits` form)**: if `P` is monic of degree `m`
and splits over `R`, then for every `b : R`, `P.roots.countP (· < b)` equals the sign variations
of the alternating derivative-sign list at `b` appended with `(-1) ^ m`. -/
theorem roots_countP_lt_eq_signVariations_of_splits {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {P : R[X]} {m : ℕ} (hmon : P.Monic) (hdeg : P.natDegree = m)
    (hsplit : P.Splits) (b : R) :
    P.roots.countP (· < b) =
      List.signVariations
        ((List.ofFn fun k : Fin m ↦
            (-1 : SignType) ^ k.val * SignType.sign ((derivative^[k.val] P).eval b)) ++
          [(-1 : SignType) ^ m]) :=
  roots_countP_lt_eq_signVariations_of_card_roots hmon hdeg
    ((splits_iff_card_roots.mp hsplit).trans hdeg) b

/-- For any monic polynomial `P` of degree `m` over a linearly ordered strict ordered commutative
ring, the leading zero count of the derivative-sign list at `b` appended with `1` equals
`P.rootMultiplicity b`. -/
theorem leadingZeroCount_iterate_derivative_eq_rootMultiplicity {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {P : R[X]} {m : ℕ} (hmon : P.Monic)
    (hdeg : P.natDegree = m) (b : R) :
    List.leadingZeroCount
        ((List.ofFn fun k : Fin m ↦ SignType.sign ((derivative^[k.val] P).eval b)) ++ [1]) =
      P.rootMultiplicity b := by
  rw [list_ofFn_sign_deriv_eq,
    leadingZeroCount_ofFn_append_one (monic_taylor_of_monic hmon b)
      (by rw [natDegree_taylor, hdeg]),
    natTrailingDegree_taylor]

/-- For any monic polynomial `P` of degree `m` over a linearly ordered strict ordered commutative
ring, the leading zero count of the derivative-sign list at `b` appended with `1` equals
`P.roots.count b`. -/
theorem leadingZeroCount_iterate_derivative_eq_count_roots {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {P : R[X]} {m : ℕ} (hmon : P.Monic) (hdeg : P.natDegree = m)
    (b : R) :
    List.leadingZeroCount
        ((List.ofFn fun k : Fin m ↦ SignType.sign ((derivative^[k.val] P).eval b)) ++ [1]) =
      P.roots.count b := by
  rw [leadingZeroCount_iterate_derivative_eq_rootMultiplicity hmon hdeg b, count_roots]

/-- **Shifted monic split root-signature identity (root-count form)**: for `P` monic of degree `m`
with `P.roots.card = m` and any `b : R`, letting
`d := List.ofFn fun k : Fin m ↦ SignType.sign ((derivative^[k.val] P).eval b)`,
`(P.roots.countP (b < ·) : ℤ) - (P.roots.countP (· < b) : ℤ) =
2 * (List.signVariations (d ++ [1]) : ℤ) + (List.leadingZeroCount (d ++ [1]) : ℤ) - (m : ℤ)`. -/
theorem roots_countP_gt_sub_countP_lt_eq_of_card_roots {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {P : R[X]} {m : ℕ} (hmon : P.Monic) (hdeg : P.natDegree = m)
    (hcard : P.roots.card = m) (b : R) :
    let d : List SignType := List.ofFn fun k : Fin m ↦ SignType.sign ((derivative^[k.val] P).eval b)
    (P.roots.countP (b < ·) : ℤ) - (P.roots.countP (· < b) : ℤ) =
      2 * (List.signVariations (d ++ [1]) : ℤ) + (List.leadingZeroCount (d ++ [1]) : ℤ) -
        (m : ℤ) := by
  intro d
  have hQcard : (taylor b P).roots.card = m := by rw [roots_taylor, Multiset.card_map, hcard]
  have hsig := roots_countP_pos_sub_countP_neg_eq_of_card_roots (monic_taylor_of_monic hmon b)
    (by rw [natDegree_taylor, hdeg]) hQcard
  dsimp only at hsig
  have hd : d = List.ofFn fun k : Fin m ↦ SignType.sign ((taylor b P).coeff k.val) :=
    list_ofFn_sign_deriv_eq P b m
  rw [← roots_taylor_countP_pos b P, ← roots_taylor_countP_neg b P, hd]
  exact hsig

/-- **Shifted monic split root-signature identity (`Splits` form)**: for `P` monic of degree `m`
that splits over `R` and any `b : R`, letting
`d := List.ofFn fun k : Fin m ↦ SignType.sign ((derivative^[k.val] P).eval b)`,
`(P.roots.countP (b < ·) : ℤ) - (P.roots.countP (· < b) : ℤ) =
2 * (List.signVariations (d ++ [1]) : ℤ) + (List.leadingZeroCount (d ++ [1]) : ℤ) - (m : ℤ)`. -/
theorem roots_countP_gt_sub_countP_lt_eq_of_splits {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {P : R[X]} {m : ℕ} (hmon : P.Monic) (hdeg : P.natDegree = m)
    (hsplit : P.Splits) (b : R) :
    let d : List SignType := List.ofFn fun k : Fin m ↦ SignType.sign ((derivative^[k.val] P).eval b)
    (P.roots.countP (b < ·) : ℤ) - (P.roots.countP (· < b) : ℤ) =
      2 * (List.signVariations (d ++ [1]) : ℤ) + (List.leadingZeroCount (d ++ [1]) : ℤ) -
        (m : ℤ) :=
  roots_countP_gt_sub_countP_lt_eq_of_card_roots hmon hdeg
    ((splits_iff_card_roots.mp hsplit).trans hdeg) b

end TaylorShiftedDescartes

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma countP_singleton {α : Type*} (p : α → Prop) [DecidablePred p] (a : α) :
    ({a} : Multiset α).countP p = if p a then 1 else 0 := by
  rw [← Multiset.cons_zero a, Multiset.countP_cons, Multiset.countP_zero, zero_add]

private theorem natDegree_split_quartic_int :
    ((X - 1) ^ 2 * (X + 2) * X : ℤ[X]).natDegree = 4 := by
  have hexp : ((X - 1) ^ 2 * (X + 2) * X : ℤ[X]) = X ^ 4 - 3 * X ^ 2 + 2 * X := by ring
  have h2 : (-3 * X ^ 2 : ℤ[X]).natDegree ≤ 2 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_neg, natDegree_ofNat, natDegree_X_pow]
  have h1 : (2 * X : ℤ[X]).natDegree ≤ 1 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_ofNat, natDegree_X]
  have hlow : (-3 * X ^ 2 + 2 * X : ℤ[X]).natDegree < (X ^ 4 : ℤ[X]).natDegree := by
    have hsum : (-3 * X ^ 2 + 2 * X : ℤ[X]).natDegree ≤ 2 :=
      (natDegree_add_le _ _).trans (max_le h2 (h1.trans (by omega)))
    rw [natDegree_X_pow]
    omega
  rw [hexp, show X ^ 4 - 3 * X ^ 2 + 2 * X = X ^ 4 + (-3 * X ^ 2 + 2 * X) by ring,
    natDegree_add_eq_left_of_natDegree_lt hlow, natDegree_X_pow]

/-- Concrete split-polynomial witness over `ℤ`: `P = (X - 1)^2 * (X + 2) * X` splits with
`natDegree = 4`, positive root count `2 = P.signVariations`, negative root count
`1 = (P.comp (-X)).signVariations`, zero multiplicity `1`, root signature `2 - 1 = 1`, and exact
shifted derivative sign counts at `b = 1` and `b = -1`. -/
theorem split_quartic_witness_int :
    let P : ℤ[X] := (X - 1) ^ 2 * (X + 2) * X
    P.Monic ∧ P.natDegree = 4 ∧ P.Splits ∧
      P.roots.countP (0 < ·) = 2 ∧ P.roots.countP (· < 0) = 1 ∧ P.roots.count 0 = 1 ∧
      P.signVariations = 2 ∧ (P.comp (-X)).signVariations = 1 ∧
      (P.roots.countP (0 < ·) : ℤ) - (P.roots.countP (· < 0) : ℤ) = 1 ∧
      P.roots.countP (1 < ·) = 0 ∧ P.roots.count 1 = 2 ∧
      P.roots.countP (-1 < ·) = 3 ∧ P.roots.count (-1) = 0 := by
  intro P
  have hmon : P.Monic := by
    have h1 : (X - 1 : ℤ[X]).Monic := by simpa [C_1] using monic_X_sub_C (1 : ℤ)
    have h2 : (X + 2 : ℤ[X]).Monic := by simpa [C_ofNat] using monic_X_add_C (2 : ℤ)
    exact ((h1.pow 2).mul h2).mul monic_X
  have hdeg : P.natDegree = 4 := natDegree_split_quartic_int
  have hsplit : P.Splits := by
    dsimp [P]
    refine (((Splits.X_sub_C 1).pow 2).mul ?_).mul Splits.X
    simpa [C_ofNat] using Splits.X_add_C (2 : ℤ)
  have hroots : P.roots = 2 • ({1} : Multiset ℤ) + {-2} + {0} := by
    have hp0 : (X - 1 : ℤ[X]) ^ 2 ≠ 0 := by
      have h1 : (X - 1 : ℤ[X]).Monic := by simpa [C_1] using monic_X_sub_C (1 : ℤ)
      exact (h1.pow 2).ne_zero
    have hp1 : (X + 2 : ℤ[X]) ≠ 0 := by
      have h2 : (X + 2 : ℤ[X]).Monic := by simpa [C_ofNat] using monic_X_add_C (2 : ℤ)
      exact h2.ne_zero
    have hp2 : (X - 1 : ℤ[X]) ^ 2 * (X + 2) ≠ 0 := mul_ne_zero hp0 hp1
    have hP0 : P ≠ 0 := hmon.ne_zero
    dsimp [P]
    rw [roots_mul hP0, roots_mul hp2, roots_pow, roots_X,
      show (X - 1 : ℤ[X]) = X - C 1 by simp, roots_X_sub_C,
      show (X + 2 : ℤ[X]) = X + C 2 by simp, roots_X_add_C]
  have hpos : P.roots.countP (0 < ·) = 2 := by
    rw [hroots]; simp [Multiset.countP_add, countP_singleton]
  have hneg : P.roots.countP (· < 0) = 1 := by
    rw [hroots]; simp [Multiset.countP_add, countP_singleton]
  have hz : P.roots.count 0 = 1 := by rw [hroots]; simp [Multiset.count_add]
  have hVpos : P.signVariations = 2 :=
    (roots_countP_pos_eq_signVariations_of_splits hsplit).symm.trans hpos
  have hVneg : (P.comp (-X)).signVariations = 1 :=
    (roots_countP_neg_eq_signVariations_comp_neg_X_of_splits hsplit).symm.trans hneg
  have hsig : (P.roots.countP (0 < ·) : ℤ) - (P.roots.countP (· < 0) : ℤ) = 1 := by
    rw [hpos, hneg]; norm_num
  have hgt1 : P.roots.countP (1 < ·) = 0 := by
    rw [hroots]; simp [Multiset.countP_add, countP_singleton]
  have hc1 : P.roots.count 1 = 2 := by rw [hroots]; simp [Multiset.count_add]
  have hgt_neg1 : P.roots.countP (-1 < ·) = 3 := by
    rw [hroots]; simp [Multiset.countP_add, countP_singleton]
  have hc_neg1 : P.roots.count (-1) = 0 := by rw [hroots]; simp
  exact ⟨hmon, hdeg, hsplit, hpos, hneg, hz, hVpos, hVneg, hsig, hgt1, hc1, hgt_neg1, hc_neg1⟩

/-- Derivative and coefficient sign-variation witness at `b = 0, 1, -1` for the split quartic
`P = (X - 1)^2 * (X + 2) * X` over `ℤ`. -/
theorem split_quartic_deriv_signVariations_witness_int :
    let P : ℤ[X] := (X - 1) ^ 2 * (X + 2) * X
    List.signVariations ((List.ofFn fun j : Fin 4 ↦ SignType.sign (P.coeff j.val)) ++ [1]) = 2 ∧
      List.leadingZeroCount
        ((List.ofFn fun j : Fin 4 ↦ SignType.sign (P.coeff j.val)) ++ [1]) = 1 ∧
      List.signVariations
        ((List.ofFn fun k : Fin 4 ↦ SignType.sign ((derivative^[k.val] P).eval 1)) ++ [1]) = 0 ∧
      List.leadingZeroCount
        ((List.ofFn fun k : Fin 4 ↦ SignType.sign ((derivative^[k.val] P).eval 1)) ++ [1]) = 2 ∧
      List.signVariations
        ((List.ofFn fun k : Fin 4 ↦ SignType.sign ((derivative^[k.val] P).eval (-1))) ++ [1]) =
        3 := by
  intro P
  obtain ⟨hmon, hdeg, hsplit, -, -, hz, hVpos, -, -, hgt1, hc1, hgt_neg1, -⟩ :=
    split_quartic_witness_int
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [signVariations_eq_signVariations_ofFn_append_one hmon hdeg, hVpos]
  · rw [leadingZeroCount_ofFn_append_one_eq_count_zero hmon hdeg, hz]
  · rw [← roots_countP_gt_eq_signVariations_of_splits hmon hdeg hsplit 1, hgt1]
  · rw [leadingZeroCount_iterate_derivative_eq_count_roots hmon hdeg 1, hc1]
  · rw [← roots_countP_gt_eq_signVariations_of_splits hmon hdeg hsplit (-1), hgt_neg1]

private lemma natDegree_two_sub_two_mul_X_le {R : Type*} [Ring R] :
    (2 - 2 * X : R[X]).natDegree ≤ 1 := by
  have h1 : (2 * X : R[X]).natDegree ≤ 1 := by
    refine natDegree_mul_le.trans ?_
    rw [← C_ofNat, natDegree_C, zero_add]
    exact natDegree_X_le
  have h0 : (2 : R[X]).natDegree = 0 := by rw [← C_ofNat, natDegree_C]
  exact (natDegree_sub_le _ _).trans (max_le (by omega) h1)

private lemma natDegree_quadratic_sub_two_X_add_two {R : Type*} [Ring R] [Nontrivial R] :
    (X ^ 2 - 2 * X + 2 : R[X]).natDegree = 2 := by
  have hlow : (2 - 2 * X : R[X]).natDegree < (X ^ 2 : R[X]).natDegree := by
    rw [natDegree_X_pow]
    exact natDegree_two_sub_two_mul_X_le.trans_lt (by omega)
  rw [show (X ^ 2 - 2 * X + 2 : R[X]) = X ^ 2 + (2 - 2 * X) by abel,
    natDegree_add_eq_left_of_natDegree_lt hlow, natDegree_X_pow]

/-- Sharpness counterexample when `P` does not split: over any linearly ordered strict ordered
commutative ring `R` (such as `ℝ` or `ℚ`), `Q = X^2 - 2 * X + 2` is monic of degree `2` with
`Q.signVariations = 2`, yet `Q.roots.countP (0 < ·) = 0 ≠ Q.signVariations` and `¬ Q.Splits`. -/
theorem not_splits_quadratic_signVariations_witness {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    let Q : R[X] := X ^ 2 - 2 * X + 2
    Q.Monic ∧ Q.natDegree = 2 ∧ Q.signVariations = 2 ∧ Q.roots.countP (0 < ·) = 0 ∧
      Q.roots.countP (0 < ·) ≠ Q.signVariations ∧ ¬ Q.Splits := by
  intro Q
  have hQ_eq : Q = (X - 1) ^ 2 + 1 := by dsimp [Q]; ring
  have hmon : Q.Monic := by
    have hlow : (2 - 2 * X : R[X]).degree < ((2 : ℕ) : WithBot ℕ) :=
      (degree_le_of_natDegree_le natDegree_two_sub_two_mul_X_le).trans_lt (by decide)
    rw [show Q = X ^ 2 + (2 - 2 * X) by dsimp [Q]; ring]
    exact monic_X_pow_add hlow
  have hdeg : Q.natDegree = 2 := natDegree_quadratic_sub_two_X_add_two
  have hQpos (x : R) : 0 < Q.eval x := by
    rw [hQ_eq]
    have hsq : (0 : R) ≤ (x - 1) ^ 2 := sq_nonneg (x - 1)
    have h1 : (0 : R) < 1 := zero_lt_one
    simp only [eval_add, eval_pow, eval_sub, eval_X, eval_one]; linarith
  have hroots : Q.roots = 0 :=
    (roots_eq_zero_iff_not_isRoot hmon.ne_zero).mpr fun x hx ↦ (hQpos x).ne' hx
  have hcount : Q.roots.countP (0 < ·) = 0 := by simp [hroots]
  have hV : Q.signVariations = 2 := by
    have hlist :
        ((List.range (Q.natDegree + 1)).map Q.coeff).map SignType.sign = [1, -1, 1] := by
      rw [hdeg, List.range_succ, List.range_succ, List.range_one]
      have hQ_C : Q = X ^ 2 - C 2 * X + C 2 := by dsimp [Q]; rw [C_ofNat]
      have hc0 : Q.coeff 0 = 2 := by
        rw [hQ_C, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]; simp
      have hc1 : Q.coeff 1 = -2 := by
        rw [hQ_C, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]; simp
      have hc2 : Q.coeff 2 = 1 := by
        rw [hQ_C, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]; simp
      have hs0 : SignType.sign (2 : R) = 1 := sign_pos two_pos
      have hs1 : SignType.sign (-2 : R) = -1 := sign_neg (neg_lt_zero.mpr two_pos)
      have hs2 : SignType.sign (1 : R) = 1 := sign_one
      simp [hc0, hc1, hc2, hs0, hs1, hs2]
    rw [signVariations_eq_signVariations_map_coeff_range le_rfl, ← List.signVariations_map_sign,
      hlist]
    decide
  have hne : Q.roots.countP (0 < ·) ≠ Q.signVariations := by rw [hcount, hV]; decide
  have hnsplit : ¬ Q.Splits := by rw [splits_iff_card_roots, hroots, hdeg]; simp
  exact ⟨hmon, hdeg, hV, hcount, hne, hnsplit⟩

/-- Sharpness witness for the variation–reflection bound: `Q = X^2 + 1` has
`Q.signVariations + (Q.comp (-X)).signVariations = 0 < 2 = Q.natDegree - Q.natTrailingDegree`. -/
theorem strict_signVariations_reflection_bound_witness {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    let Q : R[X] := X ^ 2 + 1
    Q.signVariations + (Q.comp (-X)).signVariations = 0 ∧
      Q.natDegree - Q.natTrailingDegree = 2 ∧
      Q.signVariations + (Q.comp (-X)).signVariations < Q.natDegree - Q.natTrailingDegree := by
  intro Q
  have hQ_neg : Q.comp (-X) = Q := by dsimp [Q]; simp
  have hdeg : Q.natDegree = 2 := by
    dsimp [Q]; rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  have htrail : Q.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr (by simp [Q]))
  have hV : Q.signVariations = 0 := by
    have hlist :
        ((List.range (Q.natDegree + 1)).map Q.coeff).map SignType.sign = [1, 0, 1] := by
      rw [hdeg, List.range_succ, List.range_succ, List.range_one]
      have hQ_C : Q = X ^ 2 + C 1 := by dsimp [Q]; rw [C_1]
      have hc0 : Q.coeff 0 = 1 := by rw [hQ_C, coeff_add, coeff_X_pow, coeff_C]; simp
      have hc1 : Q.coeff 1 = 0 := by rw [hQ_C, coeff_add, coeff_X_pow, coeff_C]; simp
      have hc2 : Q.coeff 2 = 1 := by rw [hQ_C, coeff_add, coeff_X_pow, coeff_C]; simp
      simp [hc0, hc1, hc2]
    rw [signVariations_eq_signVariations_map_coeff_range le_rfl, ← List.signVariations_map_sign,
      hlist]
    decide
  rw [hQ_neg, hV, hdeg, htrail]; omega

end Witnesses

end Polynomial
