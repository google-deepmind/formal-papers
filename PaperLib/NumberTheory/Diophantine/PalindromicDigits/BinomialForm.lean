module

public import PaperLib.NumberTheory.Diophantine.PalindromicDigits.Basic
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic

/-!
# Multiple and Binomial-Form Base-b Representations

This module develops multiple base-$b$ representations (`PaperLib.Nat.IsMultipleRepr`),
binomial-coefficient digit lists (`PaperLib.Nat.binomialDigits`), and binomial-form base-$b$
representations (`PaperLib.Nat.IsBinomialFormInBase`), together with exact digit criteria,
prime-power base restrictions for powers of $2$, sharp middle-binomial-coefficient bounds, and
concrete witnesses.

## Main declarations

- `PaperLib.Nat.IsMultipleRepr`, `PaperLib.Nat.isMultipleRepr_def`,
  `PaperLib.Nat.isMultipleRepr_iff`, `PaperLib.Nat.IsMultipleRepr.digits_eq`,
  `PaperLib.Nat.isMultipleRepr_iff_digits`, `PaperLib.Nat.IsMultipleRepr.isPalindromicInBase`:
  scalar-multiple base-$b$ digit representations and palindrome preservation.
- `PaperLib.Nat.binomialDigits`, `PaperLib.Nat.binomialDigits_def`,
  `PaperLib.Nat.binomialDigits_length`, `PaperLib.Nat.binomialDigits_ne_nil`,
  `PaperLib.Nat.binomialDigits_getLast`, `PaperLib.Nat.binomialDigits_palindrome`,
  `PaperLib.Nat.ofDigits_binomialDigits`, `PaperLib.Nat.mem_binomialDigits_le`:
  binomial-coefficient digit sequences.
- `PaperLib.Nat.IsBinomialFormInBase`, `PaperLib.Nat.isBinomialFormInBase_def`,
  `PaperLib.Nat.isBinomialFormInBase_iff`, `PaperLib.Nat.IsBinomialFormInBase.one_lt_base`,
  `PaperLib.Nat.IsBinomialFormInBase.pos`,
  `PaperLib.Nat.IsBinomialFormInBase.isPalindromicInBase`,
  `PaperLib.Nat.isBinomialFormInBase_of_mul_choose_lt`,
  `PaperLib.Nat.isBinomialFormInBase_iff_exists_mul_choose_lt`,
  `PaperLib.Nat.isBinomialFormInBase_two_pow_of_le`,
  `PaperLib.Nat.exists_base_eq_two_pow_sub_one_of_isBinomialFormInBase`: binomial-form base-$b$
  representations and characterization for powers of $2$.
- `PaperLib.Nat.choose_ceil_half_le_two_pow_pred`,
  `PaperLib.Nat.eight_mul_choose_ceil_half_le_three_mul_two_pow`,
  `PaperLib.Nat.two_pow_mul_choose_ceil_half_lt_two_pow_sub_one`: elementary middle-binomial
  bounds and sufficient numerical conditions for $2^n$ to have binomial form in base $2^x - 1$.
- `PaperLib.Nat.isBinomialFormInBase_three_sixteen`,
  `PaperLib.Nat.not_isBinomialFormInBase_four_four`: concrete positive and negative witnesses.

## References

* Donald L. Kreher, Douglas R. Stinson, *On min-base palindromic representations of powers of
  2*, arXiv:2401.07351 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### Multiple Base-b Representations -/

/-- A positive natural number `N` is a *multiple representation* of `M` with multiplier `α > 0`
in base `b > 1` if `N = α * M` and scaling every base-`b` digit of `M` by `α` remains `< b`. -/
@[expose]
def IsMultipleRepr (b α M N : ℕ) : Prop :=
  1 < b ∧ 0 < α ∧ 0 < M ∧ N = α * M ∧ ∀ d ∈ Nat.digits b M, α * d < b

/-- Definitional equality for `PaperLib.Nat.IsMultipleRepr`. -/
theorem isMultipleRepr_def (b α M N : ℕ) :
    IsMultipleRepr b α M N =
      (1 < b ∧ 0 < α ∧ 0 < M ∧ N = α * M ∧ ∀ d ∈ Nat.digits b M, α * d < b) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsMultipleRepr`. -/
@[grind =]
theorem isMultipleRepr_iff {b α M N : ℕ} :
    IsMultipleRepr b α M N ↔
      1 < b ∧ 0 < α ∧ 0 < M ∧ N = α * M ∧ ∀ d ∈ Nat.digits b M, α * d < b :=
  Iff.rfl

/-- Scaling property of base-`b` digits under `PaperLib.Nat.IsMultipleRepr`. -/
theorem IsMultipleRepr.digits_eq {b α M N : ℕ} (h : IsMultipleRepr b α M N) :
    Nat.digits b N = (Nat.digits b M).map (α * ·) := by
  rcases h with ⟨hb, hα, hM, rfl, hlt⟩
  have hof : Nat.ofDigits b ((Nat.digits b M).map (α * ·)) = α * M := by
    rw [← Nat.mul_ofDigits, Nat.ofDigits_digits]
  rw [← hof]
  refine Nat.digits_ofDigits b hb ((Nat.digits b M).map (α * ·)) ?_ ?_
  · intro d hd
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hd
    exact hlt m hm
  · intro hne
    have hneM : Nat.digits b M ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hM.ne'
    have hmap : ((Nat.digits b M).map (α * ·)).getLast hne =
        α * (Nat.digits b M).getLast hneM :=
      List.getLast_map hne
    rw [hmap]
    exact Nat.mul_ne_zero hα.ne' (Nat.getLast_digit_ne_zero b hM.ne')

/-- Digit-map characterization of `PaperLib.Nat.IsMultipleRepr`. -/
theorem isMultipleRepr_iff_digits {b α M N : ℕ} :
    IsMultipleRepr b α M N ↔
      1 < b ∧ 0 < α ∧ 0 < M ∧ Nat.digits b N = (Nat.digits b M).map (α * ·) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, h.digits_eq⟩
  · rintro ⟨hb, hα, hM, hdig⟩
    refine ⟨hb, hα, hM, ?_, ?_⟩
    · calc
        N = Nat.ofDigits b (Nat.digits b N) := (Nat.ofDigits_digits b N).symm
        _ = Nat.ofDigits b ((Nat.digits b M).map (α * ·)) := by rw [hdig]
        _ = α * Nat.ofDigits b (Nat.digits b M) := (Nat.mul_ofDigits α).symm
        _ = α * M := by rw [Nat.ofDigits_digits]
    · intro d hd
      have hmem : α * d ∈ Nat.digits b N := by
        rw [hdig]
        exact List.mem_map_of_mem hd
      exact Nat.digits_lt_base hb hmem

/-- A multiple representation of a base-`b` palindrome is again palindromic in base `b`. -/
theorem IsMultipleRepr.isPalindromicInBase {b α M N : ℕ}
    (hM : IsPalindromicInBase b M) (h : IsMultipleRepr b α M N) :
    IsPalindromicInBase b N := by
  refine ⟨h.1, ?_, ?_⟩
  · rw [h.2.2.2.1]
    exact Nat.mul_pos h.2.1 h.2.2.1
  · rw [h.digits_eq]
    exact hM.palindrome.map (α * ·)

/-! ### Binomial-Coefficient Digit Lists -/

private lemma choose_le_choose_ceil_half (k i : ℕ) :
    k.choose i ≤ k.choose ((k + 1) / 2) := by
  refine (Nat.choose_le_middle i k).trans_eq ?_
  have hdiv : (k + 1) / 2 = k / 2 ∨ (k + 1) / 2 = k - k / 2 := by omega
  rcases hdiv with h1 | h2
  · rw [h1]
  · rw [h2, Nat.choose_symm (Nat.div_le_self k 2)]

/-- The list `[k.choose 0, k.choose 1, ..., k.choose k]` of binomial coefficients of order `k`. -/
@[expose]
def binomialDigits (k : ℕ) : List ℕ :=
  (List.range (k + 1)).map (k.choose ·)

/-- Definitional equality for `PaperLib.Nat.binomialDigits`. -/
theorem binomialDigits_def (k : ℕ) :
    binomialDigits k = (List.range (k + 1)).map (k.choose ·) :=
  rfl

/-- Length of `PaperLib.Nat.binomialDigits k` (`k + 1`). -/
@[simp]
theorem binomialDigits_length (k : ℕ) : (binomialDigits k).length = k + 1 := by
  simp [binomialDigits]

/-- The binomial digit list `PaperLib.Nat.binomialDigits k` is always nonempty. -/
theorem binomialDigits_ne_nil (k : ℕ) : binomialDigits k ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, binomialDigits_length]
  exact Nat.succ_pos k

/-- The leading (last) digit of `PaperLib.Nat.binomialDigits k` is `k.choose k = 1`. -/
theorem binomialDigits_getLast (k : ℕ) :
    (binomialDigits k).getLast (binomialDigits_ne_nil k) = 1 := by
  have hne : binomialDigits k ≠ [] := binomialDigits_ne_nil k
  have hne_r : List.range (k + 1) ≠ [] := List.range_ne_nil.mpr (Nat.succ_ne_zero k)
  have hlast_r : (List.range (k + 1)).getLast hne_r = k := by simp [List.range_succ]
  dsimp only [binomialDigits] at hne ⊢
  rw [List.getLast_map hne, hlast_r, Nat.choose_self]

/-- The binomial digit list `PaperLib.Nat.binomialDigits k` is a palindrome. -/
theorem binomialDigits_palindrome (k : ℕ) : (binomialDigits k).Palindrome := by
  refine List.Palindrome.of_reverse_eq ?_
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  have hi : i < k + 1 := by simpa using hi2
  simp only [List.getElem_reverse, binomialDigits, List.getElem_map, List.getElem_range,
    List.length_map, List.length_range]
  have hsub : k + 1 - 1 - i = k - i := by omega
  rw [hsub]
  exact Nat.choose_symm (by omega)

/-- Evaluating `PaperLib.Nat.binomialDigits k` in base `b` yields `(1 + b) ^ k`. -/
theorem ofDigits_binomialDigits (b k : ℕ) :
    Nat.ofDigits b (binomialDigits k) = (1 + b) ^ k := by
  rw [Nat.ofDigits_eq_sum_mapIdx, binomialDigits]
  have hmap : ((List.range (k + 1)).map (k.choose ·)).mapIdx (fun i a ↦ a * b ^ i) =
      (List.range (k + 1)).map (fun i ↦ k.choose i * b ^ i) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp
  have hsum : ∀ n : ℕ, ((List.range n).map (fun i ↦ k.choose i * b ^ i)).sum =
      ∑ i ∈ Finset.range n, k.choose i * b ^ i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]
  rw [hmap, hsum (k + 1), add_comm 1 b, add_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Every entry of `PaperLib.Nat.binomialDigits k` is bounded above by the middle coefficient
`k.choose ((k + 1) / 2)`. -/
theorem mem_binomialDigits_le (k : ℕ) {d : ℕ} (hd : d ∈ binomialDigits k) :
    d ≤ k.choose ((k + 1) / 2) := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd
  exact choose_le_choose_ceil_half k i

/-! ### Binomial-Form Base-b Representations -/

/-- A positive natural number `N` has *binomial form in base `b`* if `1 < b`, `0 < N`, and its
canonical base-`b` digit list has the form `(binomialDigits k).map (α * ·)` for some `α > 0`
and `k : ℕ`. -/
@[expose]
def IsBinomialFormInBase (b N : ℕ) : Prop :=
  1 < b ∧ 0 < N ∧ ∃ α k : ℕ, 0 < α ∧ Nat.digits b N = (binomialDigits k).map (α * ·)

/-- Definitional equality for `PaperLib.Nat.IsBinomialFormInBase`. -/
theorem isBinomialFormInBase_def (b N : ℕ) :
    IsBinomialFormInBase b N =
      (1 < b ∧ 0 < N ∧ ∃ α k : ℕ, 0 < α ∧ Nat.digits b N = (binomialDigits k).map (α * ·)) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsBinomialFormInBase`. -/
@[grind =]
theorem isBinomialFormInBase_iff {b N : ℕ} :
    IsBinomialFormInBase b N ↔
      1 < b ∧ 0 < N ∧ ∃ α k : ℕ, 0 < α ∧ Nat.digits b N = (binomialDigits k).map (α * ·) :=
  Iff.rfl

/-- The base of a binomial-form representation exceeds `1`. -/
theorem IsBinomialFormInBase.one_lt_base {b N : ℕ} (h : IsBinomialFormInBase b N) : 1 < b :=
  h.1

/-- The represented integer in a binomial-form representation is positive. -/
theorem IsBinomialFormInBase.pos {b N : ℕ} (h : IsBinomialFormInBase b N) : 0 < N :=
  h.2.1

/-- Every binomial-form representation in base `b` is palindromic in base `b`. -/
theorem IsBinomialFormInBase.isPalindromicInBase {b N : ℕ} (h : IsBinomialFormInBase b N) :
    IsPalindromicInBase b N := by
  rcases h with ⟨hb, hN, α, k, -, hdig⟩
  refine ⟨hb, hN, ?_⟩
  rw [hdig]
  exact (binomialDigits_palindrome k).map (α * ·)

/-- Sufficient numerical criterion for a binomial-form representation: if `0 < α`,
`α * k.choose ((k + 1) / 2) < b`, and `N = α * (1 + b) ^ k`, then `N` has binomial form in
base `b` with scaled binomial digits `(binomialDigits k).map (α * ·)`. -/
theorem isBinomialFormInBase_of_mul_choose_lt {b α k N : ℕ}
    (hα : 0 < α) (hlt : α * k.choose ((k + 1) / 2) < b) (hN : N = α * (1 + b) ^ k) :
    IsBinomialFormInBase b N ∧ Nat.digits b N = (binomialDigits k).map (α * ·) := by
  have hmid_pos : 0 < k.choose ((k + 1) / 2) := Nat.choose_pos (by omega)
  have hmul_pos : 0 < α * k.choose ((k + 1) / 2) := Nat.mul_pos hα hmid_pos
  have hb : 1 < b := by omega
  have hNpos : 0 < N := by
    rw [hN]
    exact Nat.mul_pos hα (pow_pos (by omega) k)
  have hof : Nat.ofDigits b ((binomialDigits k).map (α * ·)) = N := by
    rw [← Nat.mul_ofDigits, ofDigits_binomialDigits, hN]
  have hdig : Nat.digits b N = (binomialDigits k).map (α * ·) := by
    rw [← hof]
    refine Nat.digits_ofDigits b hb ((binomialDigits k).map (α * ·)) ?_ ?_
    · intro d hd
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      exact lt_of_le_of_lt (Nat.mul_le_mul_left α (mem_binomialDigits_le k hc)) hlt
    · intro hne
      rw [List.getLast_map hne, binomialDigits_getLast, mul_one]
      exact hα.ne'
  exact ⟨⟨hb, hNpos, α, k, hα, hdig⟩, hdig⟩

/-- Exact arithmetic characterization of `PaperLib.Nat.IsBinomialFormInBase`. -/
theorem isBinomialFormInBase_iff_exists_mul_choose_lt {b N : ℕ} :
    IsBinomialFormInBase b N ↔
      ∃ α k, 0 < α ∧ α * k.choose ((k + 1) / 2) < b ∧ N = α * (1 + b) ^ k := by
  constructor
  · rintro ⟨hb, -, α, k, hα, hdig⟩
    refine ⟨α, k, hα, ?_, ?_⟩
    · have hmem_bin : k.choose ((k + 1) / 2) ∈ binomialDigits k := by
        refine List.mem_map.mpr ⟨(k + 1) / 2, ?_, rfl⟩
        exact List.mem_range.mpr (by omega)
      have hmem : α * k.choose ((k + 1) / 2) ∈ Nat.digits b N := by
        rw [hdig]
        exact List.mem_map_of_mem hmem_bin
      exact Nat.digits_lt_base hb hmem
    · calc
        N = Nat.ofDigits b (Nat.digits b N) := (Nat.ofDigits_digits b N).symm
        _ = Nat.ofDigits b ((binomialDigits k).map (α * ·)) := by rw [hdig]
        _ = α * Nat.ofDigits b (binomialDigits k) := (Nat.mul_ofDigits α).symm
        _ = α * (1 + b) ^ k := by rw [ofDigits_binomialDigits]
  · rintro ⟨α, k, hα, hlt, hN⟩
    exact (isBinomialFormInBase_of_mul_choose_lt hα hlt hN).1

/-- Specialization of `PaperLib.Nat.isBinomialFormInBase_of_mul_choose_lt` to powers of `2` in
base `b = 2 ^ x - 1`. -/
theorem isBinomialFormInBase_two_pow_of_le {n x k r b : ℕ}
    (hn : n = x * k + r) (hb : b = 2 ^ x - 1) (hlt : 2 ^ r * k.choose ((k + 1) / 2) < b) :
    IsBinomialFormInBase b (2 ^ n) ∧
      Nat.digits b (2 ^ n) = (binomialDigits k).map (2 ^ r * ·) := by
  have hmid_pos : 0 < k.choose ((k + 1) / 2) := Nat.choose_pos (by omega)
  have hb_ge : 2 ≤ b := by
    have hprod : 1 ≤ 2 ^ r * k.choose ((k + 1) / 2) :=
      Nat.mul_pos (pow_pos two_pos r) hmid_pos
    omega
  have hpow_ge : 1 ≤ 2 ^ x := Nat.one_le_pow x 2 two_pos
  have h1b : 1 + b = 2 ^ x := by omega
  have hN : 2 ^ n = 2 ^ r * (1 + b) ^ k := by
    rw [h1b, hn, ← pow_mul, add_comm (x * k) r, pow_add]
  exact isBinomialFormInBase_of_mul_choose_lt (pow_pos two_pos r) hlt hN

/-- Any binomial-form representation of `2 ^ n` with at least two digits has base `b = 2 ^ x - 1`
for some `2 ≤ x ≤ n` and multiplier `2 ^ r`. -/
theorem exists_base_eq_two_pow_sub_one_of_isBinomialFormInBase {b n : ℕ}
    (h : IsBinomialFormInBase b (2 ^ n)) (hlen : 2 ≤ (Nat.digits b (2 ^ n)).length) :
    ∃ x, 2 ≤ x ∧ x ≤ n ∧ b = 2 ^ x - 1 ∧
      ∃ r, Nat.digits b (2 ^ n) =
        (binomialDigits ((Nat.digits b (2 ^ n)).length - 1)).map (2 ^ r * ·) := by
  rcases h with ⟨hb, -, α, k, -, hdig⟩
  have hlen_k : (Nat.digits b (2 ^ n)).length = k + 1 := by
    rw [hdig, List.length_map, binomialDigits_length]
  have hk_eq : k = (Nat.digits b (2 ^ n)).length - 1 := by omega
  have hk_pos : 1 ≤ k := by omega
  have hpow : 2 ^ n = α * (1 + b) ^ k := by
    calc
      2 ^ n = Nat.ofDigits b (Nat.digits b (2 ^ n)) := (Nat.ofDigits_digits b (2 ^ n)).symm
      _ = Nat.ofDigits b ((binomialDigits k).map (α * ·)) := by rw [hdig]
      _ = α * Nat.ofDigits b (binomialDigits k) := (Nat.mul_ofDigits α).symm
      _ = α * (1 + b) ^ k := by rw [ofDigits_binomialDigits]
  have hdvd_pow : b + 1 ∣ 2 ^ n := by
    have hdvd1 : b + 1 ∣ (1 + b) ^ k := by
      rw [add_comm b 1]
      exact dvd_pow_self (1 + b) (by omega)
    exact dvd_trans hdvd1 ⟨α, by rw [hpow, mul_comm]⟩
  obtain ⟨x, hxn, hbx⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_pow
  have hx2 : 2 ≤ x := by
    by_contra! hx_lt
    have hx_le1 : x ≤ 1 := by omega
    have hpow2 : 2 ^ x ≤ 2 ^ 1 := Nat.pow_le_pow_right two_pos hx_le1
    omega
  have hdvd_alpha : α ∣ 2 ^ n := ⟨(1 + b) ^ k, hpow⟩
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_alpha
  refine ⟨x, hx2, hxn, by omega, r, ?_⟩
  rw [← hk_eq, ← hr]
  exact hdig

/-! ### Middle-Binomial Bounds and Binary-Power Criterion -/

private lemma choose_ceil_half_succ_le (k : ℕ) :
    (k + 1).choose ((k + 2) / 2) ≤ 2 * k.choose ((k + 1) / 2) := by
  set m : ℕ := k / 2
  rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
  · have hk_eq : k = 2 * m := by omega
    have hd1 : (k + 1) / 2 = m := by omega
    have hd2 : (k + 2) / 2 = m + 1 := by omega
    rw [hd1, hd2, hk_eq, Nat.choose_symm_half]
    have hmul := Nat.choose_mul_succ_eq (2 * m) m
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [hsub] at hmul
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos m)
    rw [← hmul]
    calc
      (2 * m).choose m * (2 * m + 1) ≤ (2 * m).choose m * (2 * (m + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (2 * m).choose m * (m + 1) := by ring
  · have hk_eq : k = 2 * m + 1 := by omega
    have hd1 : (k + 1) / 2 = m + 1 := by omega
    have hd2 : (k + 2) / 2 = m + 1 := by omega
    rw [hd1, hd2, hk_eq]
    rw [show 2 * m + 1 + 1 = (2 * m + 1) + 1 by rfl]
    rw [Nat.choose_succ_succ (2 * m + 1) m, Nat.choose_symm_half]
    omega

/-- Elementary upper bound `k.choose ((k + 1) / 2) ≤ 2 ^ (k - 1)` for `2 ≤ k`. -/
theorem choose_ceil_half_le_two_pow_pred {k : ℕ} (hk : 2 ≤ k) :
    k.choose ((k + 1) / 2) ≤ 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hsucc : (k + 1).choose ((k + 2) / 2) ≤ 2 * k.choose ((k + 1) / 2) :=
      choose_ceil_half_succ_le k
    have hpow : 2 * 2 ^ (k - 1) = 2 ^ k := by
      have hk_eq : (k - 1).succ = k := by omega
      rw [← pow_succ', hk_eq]
    have hmul : 2 * k.choose ((k + 1) / 2) ≤ 2 * 2 ^ (k - 1) :=
      Nat.mul_le_mul_left 2 ih
    have hk2 : (k + 1 + 1) / 2 = (k + 2) / 2 := rfl
    rw [hk2, Nat.add_sub_cancel]
    exact hsucc.trans (hmul.trans_eq hpow)

/-- Sharper middle-binomial bound `8 * k.choose ((k + 1) / 2) ≤ 3 * 2 ^ k` for `3 ≤ k` (sharp at
`k = 3` and `k = 4`). -/
theorem eight_mul_choose_ceil_half_le_three_mul_two_pow {k : ℕ} (hk : 3 ≤ k) :
    8 * k.choose ((k + 1) / 2) ≤ 3 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    have hsucc : (k + 1).choose ((k + 2) / 2) ≤ 2 * k.choose ((k + 1) / 2) :=
      choose_ceil_half_succ_le k
    calc
      8 * (k + 1).choose ((k + 1 + 1) / 2)
          ≤ 8 * (2 * k.choose ((k + 1) / 2)) := Nat.mul_le_mul_left 8 hsucc
      _ = 2 * (8 * k.choose ((k + 1) / 2)) := by ring
      _ ≤ 2 * (3 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
      _ = 3 * 2 ^ (k + 1) := by rw [pow_succ']; ring

/-- Numerical bound ensuring `2 ^ r * k.choose ((k + 1) / 2) < 2 ^ x - 1` when `2 ≤ x` and either
`k ≤ x - r` (with `r < x` when `k = 0`) or `3 ≤ k ≤ x - r + 1` with `3 ≤ x`. -/
theorem two_pow_mul_choose_ceil_half_lt_two_pow_sub_one {x k r : ℕ} (hx : 2 ≤ x)
    (h : (k ≤ x - r ∧ (k = 0 → r < x)) ∨ (3 ≤ k ∧ k ≤ x - r + 1 ∧ 3 ≤ x)) :
    2 ^ r * k.choose ((k + 1) / 2) < 2 ^ x - 1 := by
  have hhalf_lt : 2 ^ (x - 1) < 2 ^ x - 1 := by
    have h2 : 2 ^ 1 ≤ 2 ^ (x - 1) := Nat.pow_le_pow_right two_pos (by omega)
    have hpow : 2 ^ x = 2 * 2 ^ (x - 1) := by
      have hx_eq : (x - 1).succ = x := by omega
      rw [← pow_succ', hx_eq]
    omega
  rcases h with ⟨hk_le, hk0⟩ | ⟨hk3, hk_le, hx3⟩
  · rcases Nat.lt_trichotomy k 1 with hk_zero | rfl | hk_ge2
    · have hk_eq0 : k = 0 := by omega
      subst hk_eq0
      have hr_lt : r < x := hk0 rfl
      have hr : r ≤ x - 1 := by omega
      have hpow : 2 ^ r ≤ 2 ^ (x - 1) := Nat.pow_le_pow_right two_pos hr
      have h12 : (0 + 1) / 2 = 0 := by decide
      rw [h12, Nat.choose_zero_right, mul_one]
      exact lt_of_le_of_lt hpow hhalf_lt
    · have hr : r ≤ x - 1 := by omega
      have hpow : 2 ^ r ≤ 2 ^ (x - 1) := Nat.pow_le_pow_right two_pos hr
      have h12 : (1 + 1) / 2 = 1 := by decide
      rw [h12, Nat.choose_self, mul_one]
      exact lt_of_le_of_lt hpow hhalf_lt
    · have hk2 : 2 ≤ k := by omega
      have hexp : r + (k - 1) ≤ x - 1 := by omega
      calc
        2 ^ r * k.choose ((k + 1) / 2)
            ≤ 2 ^ r * 2 ^ (k - 1) :=
              Nat.mul_le_mul_left (2 ^ r) (choose_ceil_half_le_two_pow_pred hk2)
        _ = 2 ^ (r + (k - 1)) := (pow_add 2 r (k - 1)).symm
        _ ≤ 2 ^ (x - 1) := Nat.pow_le_pow_right two_pos hexp
        _ < 2 ^ x - 1 := hhalf_lt
  · have hexp : r + k ≤ x + 1 := by omega
    have h8_le : 8 * (2 ^ r * k.choose ((k + 1) / 2)) ≤ 6 * 2 ^ x := by
      calc
        8 * (2 ^ r * k.choose ((k + 1) / 2))
            = 2 ^ r * (8 * k.choose ((k + 1) / 2)) := by ring
        _ ≤ 2 ^ r * (3 * 2 ^ k) :=
              Nat.mul_le_mul_left (2 ^ r) (eight_mul_choose_ceil_half_le_three_mul_two_pow hk3)
        _ = 3 * 2 ^ (r + k) := by rw [pow_add]; ring
        _ ≤ 3 * 2 ^ (x + 1) := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right two_pos hexp)
        _ = 6 * 2 ^ x := by rw [pow_succ']; ring
    have hpow8 : 8 ≤ 2 ^ x := by
      calc
        8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ x := Nat.pow_le_pow_right two_pos hx3
    have hlt_8 : 8 * (2 ^ r * k.choose ((k + 1) / 2)) < 8 * (2 ^ x - 1) := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt_8

/-! ### Concrete Witnesses -/

/-- Positive witness: `16 = 2 ^ 4` has binomial form `(1, 2, 1)_3` in base `3`. -/
theorem isBinomialFormInBase_three_sixteen : IsBinomialFormInBase 3 16 :=
  (isBinomialFormInBase_of_mul_choose_lt (b := 3) (α := 1) (k := 2) (N := 16)
    one_pos (by decide) (by decide)).1

/-- Negative witness: `4` does not have binomial form in base `4` (`4 ∣ 4`, so it is not even
palindromic in base `4`). -/
theorem not_isBinomialFormInBase_four_four : ¬ IsBinomialFormInBase 4 4 :=
  fun h ↦ h.isPalindromicInBase.not_dvd (dvd_refl 4)

end PaperLib.Nat
