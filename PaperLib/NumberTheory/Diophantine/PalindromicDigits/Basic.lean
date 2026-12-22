module

public import Mathlib.Data.List.Palindrome
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic

/-!
# Base-b Palindromic Representations and Minimum Palindromic Bases

This module develops the foundational theory of base-$b$ palindromic representations of positive
natural numbers (`PaperLib.Nat.IsPalindromicInBase`), fixed-length palindromes
(`PaperLib.Nat.IsPalindromicOfDigitsLen`), and the minimum palindromic base function
`PaperLib.Nat.minPalindromicBase` via Mathlib's `Nat.digits` and `List.Palindrome`.

It also proves even-length divisibility (`b + 1 ∣ N`), the prime-power base characterization
($b = p^x - 1$) for even-length palindromic powers $p^n$, base-$z$ representations of $z^n$ and
$z^n \pm 1$, the evaluation `minPalindromicBase (2 ^ n ± 1) = 2` for $n \ge 1$, K. Brown's theorem
characterizing numbers with `minPalindromicBase N = N - 1`, and concrete benchmark evaluations.

## Main declarations

- `PaperLib.Nat.IsPalindromicInBase`, `PaperLib.Nat.isPalindromicInBase_def`,
  `PaperLib.Nat.isPalindromicInBase_iff`, `PaperLib.Nat.IsPalindromicInBase.one_lt_base`,
  `PaperLib.Nat.IsPalindromicInBase.pos`, `PaperLib.Nat.IsPalindromicInBase.palindrome`,
  `PaperLib.Nat.IsPalindromicInBase.digits_ne_nil`, `PaperLib.Nat.IsPalindromicInBase.not_dvd`,
  `PaperLib.Nat.isPalindromicInBase_iff_reverse_eq`,
  `PaperLib.Nat.isPalindromicInBase_iff_ofDigits`, `PaperLib.Nat.isPalindromicInBase_of_lt`.
- `PaperLib.Nat.IsPalindromicOfDigitsLen`, `PaperLib.Nat.isPalindromicOfDigitsLen_def`,
  `PaperLib.Nat.isPalindromicOfDigitsLen_iff`,
  `PaperLib.Nat.IsPalindromicOfDigitsLen.isPalindromicInBase`,
  `PaperLib.Nat.IsPalindromicOfDigitsLen.length_eq`, `PaperLib.Nat.three_digit_palindrome_iff`.
- `PaperLib.Nat.exists_isPalindromicInBase`, `PaperLib.Nat.digits_sub_one_self`,
  `PaperLib.Nat.isPalindromicInBase_sub_one`, `PaperLib.Nat.minPalindromicBase`,
  `PaperLib.Nat.minPalindromicBase_def`, `PaperLib.Nat.minPalindromicBase_zero`,
  `PaperLib.Nat.isPalindromicInBase_minPalindromicBase`,
  `PaperLib.Nat.one_lt_minPalindromicBase`, `PaperLib.Nat.minPalindromicBase_pos`,
  `PaperLib.Nat.minPalindromicBase_le`, `PaperLib.Nat.le_minPalindromicBase_iff`,
  `PaperLib.Nat.minPalindromicBase_eq_iff`, `PaperLib.Nat.minPalindromicBase_le_sub_one`.
- `PaperLib.Nat.add_one_dvd_ofDigits_of_palindrome_even`,
  `PaperLib.Nat.add_one_dvd_of_isPalindromicInBase_even`,
  `PaperLib.Nat.exists_base_eq_prime_pow_sub_one_of_even_digits`.
- `PaperLib.Nat.digits_pow`, `PaperLib.Nat.digits_pow_add_one`,
  `PaperLib.Nat.isPalindromicOfDigitsLen_pow_add_one`, `PaperLib.Nat.digits_pow_sub_one`,
  `PaperLib.Nat.isPalindromicOfDigitsLen_pow_sub_one`, `PaperLib.Nat.ofDigits_replicate_one`,
  `PaperLib.Nat.minPalindromicBase_two_pow_add_one`,
  `PaperLib.Nat.minPalindromicBase_two_pow_sub_one`.
- `PaperLib.Nat.eq_three_four_six_or_prime_of_minPalindromicBase_eq_sub_one`: K. Brown's theorem.
- `PaperLib.Nat.not_isPalindromicInBase_two_two`, `PaperLib.Nat.minPalindromicBase_one`,
  `PaperLib.Nat.minPalindromicBase_two`, `PaperLib.Nat.minPalindromicBase_three`,
  `PaperLib.Nat.minPalindromicBase_four`, `PaperLib.Nat.minPalindromicBase_five`,
  `PaperLib.Nat.minPalindromicBase_six`, `PaperLib.Nat.minPalindromicBase_nine`,
  `PaperLib.Nat.minPalindromicBase_thirteen`: concrete benchmark evaluations.

## References

* Donald L. Kreher, Douglas R. Stinson, *On min-base palindromic representations of powers of
  2*, arXiv:2401.07351 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### Base-b Palindromic Representations -/

/-- A positive natural number `N` is *palindromic in base `b`* if `1 < b`, `0 < N`, and its
canonical base-`b` digit list `Nat.digits b N` is a palindrome. -/
@[expose]
def IsPalindromicInBase (b N : ℕ) : Prop :=
  1 < b ∧ 0 < N ∧ (Nat.digits b N).Palindrome

/-- Definitional equality for `PaperLib.Nat.IsPalindromicInBase`. -/
theorem isPalindromicInBase_def (b N : ℕ) :
    IsPalindromicInBase b N = (1 < b ∧ 0 < N ∧ (Nat.digits b N).Palindrome) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsPalindromicInBase`. -/
@[grind =]
theorem isPalindromicInBase_iff {b N : ℕ} :
    IsPalindromicInBase b N ↔ 1 < b ∧ 0 < N ∧ (Nat.digits b N).Palindrome :=
  Iff.rfl

/-- Base of a palindromic representation exceeds `1`. -/
theorem IsPalindromicInBase.one_lt_base {b N : ℕ} (h : IsPalindromicInBase b N) : 1 < b :=
  h.1

/-- Represented integer in a palindromic representation is positive. -/
theorem IsPalindromicInBase.pos {b N : ℕ} (h : IsPalindromicInBase b N) : 0 < N :=
  h.2.1

/-- Canonical digit list of a palindromic representation is a `List.Palindrome`. -/
theorem IsPalindromicInBase.palindrome {b N : ℕ} (h : IsPalindromicInBase b N) :
    (Nat.digits b N).Palindrome :=
  h.2.2

/-- Canonical digit list of a palindromic representation is nonempty. -/
theorem IsPalindromicInBase.digits_ne_nil {b N : ℕ} (h : IsPalindromicInBase b N) :
    Nat.digits b N ≠ [] :=
  Nat.digits_ne_nil_iff_ne_zero.mpr h.pos.ne'

/-- A base-`b` palindrome cannot be divisible by `b`, since its trailing digit equals its nonzero
leading digit. -/
theorem IsPalindromicInBase.not_dvd {b N : ℕ} (h : IsPalindromicInBase b N) : ¬ b ∣ N := by
  intro hdvd
  have hne : Nat.digits b N ≠ [] := h.digits_ne_nil
  have hlast : (Nat.digits b N).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero b h.pos.ne'
  have hhead : (Nat.digits b N).head hne = N % b := by
    have hdef := Nat.digits_def' h.one_lt_base h.pos
    simp [hdef]
  have hrev : (Nat.digits b N).reverse.head (List.reverse_ne_nil_iff.mpr hne) =
      (Nat.digits b N).getLast hne :=
    List.head_reverse (List.reverse_ne_nil_iff.mpr hne)
  have hpal_eq : (Nat.digits b N).reverse = Nat.digits b N := h.palindrome.reverse_eq
  have hhead_eq_last : (Nat.digits b N).head hne = (Nat.digits b N).getLast hne := by
    simpa [hpal_eq] using hrev
  have hmod : N % b = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
  exact hlast (by rw [← hhead_eq_last, hhead, hmod])

/-- Reversal characterization of `PaperLib.Nat.IsPalindromicInBase`. -/
theorem isPalindromicInBase_iff_reverse_eq {b N : ℕ} :
    IsPalindromicInBase b N ↔ 1 < b ∧ 0 < N ∧ (Nat.digits b N).reverse = Nat.digits b N := by
  simp [isPalindromicInBase_iff, List.Palindrome.iff_reverse_eq]

/-- Bridge between `PaperLib.Nat.IsPalindromicInBase` and an explicit palindromic base-`b` digit
list `L` evaluating to `N` via `Nat.ofDigits`. -/
theorem isPalindromicInBase_iff_ofDigits {b N : ℕ} :
    IsPalindromicInBase b N ↔
      ∃ (L : List ℕ) (hL : L ≠ []),
        L.getLast hL ≠ 0 ∧ (∀ d ∈ L, d < b) ∧ L.Palindrome ∧ Nat.ofDigits b L = N := by
  constructor
  · intro h
    refine ⟨Nat.digits b N, h.digits_ne_nil, Nat.getLast_digit_ne_zero b h.pos.ne', ?_,
      h.palindrome, Nat.ofDigits_digits b N⟩
    intro d hd
    exact Nat.digits_lt_base h.one_lt_base hd
  · rintro ⟨L, hL, hlast, hlt, hpal, hof⟩
    have hlast_lt : L.getLast hL < b := hlt _ (List.getLast_mem hL)
    have hb : 1 < b := by omega
    have hdig : Nat.digits b N = L := by
      rw [← hof]
      exact Nat.digits_ofDigits b hb L hlt (fun _ ↦ hlast)
    have hN : 0 < N := by
      refine Nat.pos_of_ne_zero fun h0 ↦ hL ?_
      rw [← hdig, h0, Nat.digits_zero]
    exact ⟨hb, hN, hdig ▸ hpal⟩

/-- Every positive integer `N < b` with `1 < b` is a one-digit palindrome in base `b`. -/
theorem isPalindromicInBase_of_lt {b N : ℕ} (hb : 1 < b) (hN : 0 < N) (hNb : N < b) :
    IsPalindromicInBase b N := by
  refine ⟨hb, hN, ?_⟩
  rw [Nat.digits_of_lt b N hN.ne' hNb]
  exact List.Palindrome.singleton N

/-! ### Fixed-Length Palindromes -/

/-- A positive natural number `N` is a *`d`-digit palindrome in base `b`* if it is palindromic in
base `b` and its base-`b` digit expansion has length `d`. -/
@[expose]
def IsPalindromicOfDigitsLen (b d N : ℕ) : Prop :=
  IsPalindromicInBase b N ∧ (Nat.digits b N).length = d

/-- Definitional equality for `PaperLib.Nat.IsPalindromicOfDigitsLen`. -/
theorem isPalindromicOfDigitsLen_def (b d N : ℕ) :
    IsPalindromicOfDigitsLen b d N = (IsPalindromicInBase b N ∧ (Nat.digits b N).length = d) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsPalindromicOfDigitsLen`. -/
@[simp, grind =]
theorem isPalindromicOfDigitsLen_iff {b d N : ℕ} :
    IsPalindromicOfDigitsLen b d N ↔ IsPalindromicInBase b N ∧ (Nat.digits b N).length = d :=
  Iff.rfl

/-- Underlying palindromic representation of a fixed-length palindrome. -/
theorem IsPalindromicOfDigitsLen.isPalindromicInBase {b d N : ℕ}
    (h : IsPalindromicOfDigitsLen b d N) : IsPalindromicInBase b N :=
  h.1

/-- Digit length of a fixed-length palindrome. -/
theorem IsPalindromicOfDigitsLen.length_eq {b d N : ℕ}
    (h : IsPalindromicOfDigitsLen b d N) : (Nat.digits b N).length = d :=
  h.2

/-- Exact characterization of 3-digit base-`b` palindromes as `c + d * b + c * b ^ 2` with
`0 < c < b` and `d < b`. -/
theorem three_digit_palindrome_iff {b N : ℕ} :
    IsPalindromicOfDigitsLen b 3 N ↔
      1 < b ∧ ∃ c d, 0 < c ∧ c < b ∧ d < b ∧ N = c + d * b + c * b ^ 2 := by
  constructor
  · rintro ⟨hpal, hlen⟩
    have hb : 1 < b := hpal.one_lt_base
    have hN : 0 < N := hpal.pos
    rcases List.length_eq_three.mp hlen with ⟨a₀, a₁, a₂, hdig⟩
    have hrev : [a₂, a₁, a₀] = [a₀, a₁, a₂] := by
      have hpr := hpal.palindrome.reverse_eq
      simpa [hdig] using hpr
    have ha₂ : a₂ = a₀ := (List.cons.inj hrev).1
    rw [ha₂] at hdig
    have ha₀_lt : a₀ < b := Nat.digits_lt_base hb (by rw [hdig]; simp)
    have ha₁_lt : a₁ < b := Nat.digits_lt_base hb (by rw [hdig]; simp)
    have hlast : a₀ ≠ 0 := by
      have hl := Nat.getLast_digit_ne_zero b hN.ne'
      simpa [hdig] using hl
    have hof : N = a₀ + a₁ * b + a₀ * b ^ 2 := by
      calc
        N = Nat.ofDigits b (Nat.digits b N) := (Nat.ofDigits_digits b N).symm
        _ = Nat.ofDigits b [a₀, a₁, a₀] := by rw [hdig]
        _ = a₀ + a₁ * b + a₀ * b ^ 2 := by simp [Nat.ofDigits_cons]; ring
    exact ⟨hb, a₀, a₁, Nat.pos_of_ne_zero hlast, ha₀_lt, ha₁_lt, hof⟩
  · rintro ⟨hb, c, d, hc_pos, hcb, hdb, rfl⟩
    have hof : Nat.ofDigits b [c, d, c] = c + d * b + c * b ^ 2 := by
      simp [Nat.ofDigits_cons]
      ring
    have hdig : Nat.digits b (c + d * b + c * b ^ 2) = [c, d, c] := by
      rw [← hof]
      refine Nat.digits_ofDigits b hb [c, d, c] ?_ (fun _ ↦ by simpa using hc_pos.ne')
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hN : 0 < c + d * b + c * b ^ 2 := by positivity
    have hpal : ([c, d, c] : List ℕ).Palindrome :=
      List.Palindrome.cons_concat c (List.Palindrome.singleton d)
    exact ⟨⟨hb, hN, hdig ▸ hpal⟩, by rw [hdig]; rfl⟩

/-! ### Existence and Minimum Palindromic Base -/

/-- Every positive natural number `N` is palindromic in at least one base `b > 1`. -/
theorem exists_isPalindromicInBase {N : ℕ} (hN : 0 < N) : ∃ b, IsPalindromicInBase b N :=
  ⟨max 2 (N + 1), isPalindromicInBase_of_lt (by omega) hN (by omega)⟩

/-- For `3 ≤ N`, the base-`(N - 1)` digit representation of `N` is `[1, 1]`. -/
theorem digits_sub_one_self {N : ℕ} (hN : 3 ≤ N) : Nat.digits (N - 1) N = [1, 1] := by
  have hof : Nat.ofDigits (N - 1) [1, 1] = N := by
    simp [Nat.ofDigits_cons]
    omega
  nth_rw 2 [← hof]
  refine Nat.digits_ofDigits (N - 1) (by omega) [1, 1] ?_ (by decide)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> omega

/-- Every `N ≥ 3` is palindromic in base `N - 1` (with digits `[1, 1]`). -/
theorem isPalindromicInBase_sub_one {N : ℕ} (hN : 3 ≤ N) : IsPalindromicInBase (N - 1) N := by
  refine ⟨by omega, by omega, ?_⟩
  rw [digits_sub_one_self hN]
  decide

/-- The *minimum palindromic base* `minPalindromicBase N` (commonly denoted $b(N)$) is the least
base `b > 1` in which `N` is palindromic, and `0` when `N = 0`. -/
@[expose]
noncomputable def minPalindromicBase (N : ℕ) : ℕ := by
  classical exact if h : ∃ b, IsPalindromicInBase b N then Nat.find h else 0

/-- Definitional unfolding of `PaperLib.Nat.minPalindromicBase`. -/
theorem minPalindromicBase_def (N : ℕ) :
    minPalindromicBase N = by
      classical exact if h : ∃ b, IsPalindromicInBase b N then Nat.find h else 0 :=
  rfl

@[simp]
theorem minPalindromicBase_zero : minPalindromicBase 0 = 0 := by
  classical
  have hnone : ¬ ∃ b, IsPalindromicInBase b 0 := by
    rintro ⟨b, hb⟩
    exact Nat.lt_irrefl 0 hb.pos
  simp only [minPalindromicBase_def, hnone, ↓reduceDIte]

/-- For every `N > 0`, `N` is palindromic in base `minPalindromicBase N`. -/
theorem isPalindromicInBase_minPalindromicBase {N : ℕ} (hN : 0 < N) :
    IsPalindromicInBase (minPalindromicBase N) N := by
  classical
  have hex : ∃ b, IsPalindromicInBase b N := exists_isPalindromicInBase hN
  simp only [minPalindromicBase_def, hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-- For every `N > 0`, `1 < minPalindromicBase N`. -/
theorem one_lt_minPalindromicBase {N : ℕ} (hN : 0 < N) : 1 < minPalindromicBase N :=
  (isPalindromicInBase_minPalindromicBase hN).one_lt_base

/-- For every `N > 0`, `0 < minPalindromicBase N`. -/
theorem minPalindromicBase_pos {N : ℕ} (hN : 0 < N) : 0 < minPalindromicBase N :=
  zero_lt_one.trans (one_lt_minPalindromicBase hN)

/-- Any palindromic base `b` for `N` gives an upper bound `minPalindromicBase N ≤ b`. -/
theorem minPalindromicBase_le {b N : ℕ} (hb : IsPalindromicInBase b N) :
    minPalindromicBase N ≤ b := by
  classical
  have hex : ∃ c, IsPalindromicInBase c N := ⟨b, hb⟩
  simp only [minPalindromicBase_def, hex, ↓reduceDIte]
  exact Nat.find_min' hex hb

/-- Lower-bound characterization for `PaperLib.Nat.minPalindromicBase`. -/
theorem le_minPalindromicBase_iff {N k : ℕ} (hN : 0 < N) :
    k ≤ minPalindromicBase N ↔ ∀ b < k, ¬ IsPalindromicInBase b N := by
  classical
  have hex : ∃ b, IsPalindromicInBase b N := exists_isPalindromicInBase hN
  simp only [minPalindromicBase_def, hex, ↓reduceDIte, Nat.le_find_iff]

/-- Exact characterization of `minPalindromicBase N = b` for `0 < N`. -/
theorem minPalindromicBase_eq_iff {b N : ℕ} (hN : 0 < N) :
    minPalindromicBase N = b ↔ IsPalindromicInBase b N ∧ ∀ c < b, ¬ IsPalindromicInBase c N := by
  classical
  have hex : ∃ c, IsPalindromicInBase c N := exists_isPalindromicInBase hN
  simp only [minPalindromicBase_def, hex, ↓reduceDIte, Nat.find_eq_iff]

/-- Universal upper bound `minPalindromicBase N ≤ N - 1` for all `N ≥ 3`. -/
theorem minPalindromicBase_le_sub_one {N : ℕ} (hN : 3 ≤ N) : minPalindromicBase N ≤ N - 1 :=
  minPalindromicBase_le (isPalindromicInBase_sub_one hN)

/-! ### Even-Length Palindrome Divisibility and Prime-Power Bases -/

/-- Any even-length palindromic digit list `L` satisfies `b + 1 ∣ Nat.ofDigits b L`. -/
theorem add_one_dvd_ofDigits_of_palindrome_even {b : ℕ} {L : List ℕ}
    (hpal : L.Palindrome) (hlen : Even L.length) : b + 1 ∣ Nat.ofDigits b L := by
  let dig : List ℤ := L.map fun n : ℕ ↦ (n : ℤ)
  have hlen_dig : Even dig.length := by rwa [List.length_map]
  have halt : dig.alternatingSum = 0 := by
    have hrev := dig.alternatingSum_reverse
    rw [(hpal.map _).reverse_eq, _root_.pow_succ', hlen_dig.neg_one_pow,
      mul_one, neg_one_zsmul] at hrev
    exact eq_zero_of_neg_eq hrev.symm
  have hdvd : ((b + 1 : ℕ) : ℤ) ∣ Nat.ofDigits (b : ℤ) L - Nat.ofDigits (-1 : ℤ) L := by
    refine Nat.dvd_ofDigits_sub_ofDigits ?_ L
    exact ⟨1, by push_cast; ring⟩
  rw [Nat.ofDigits_neg_one, show (L.map fun n : ℕ ↦ (n : ℤ)) = dig from rfl, halt, sub_zero,
    ← Nat.coe_ofDigits] at hdvd
  exact Int.natCast_dvd_natCast.mp hdvd

/-- Any number `N` with an even-length palindromic representation in base `b` satisfies
`b + 1 ∣ N`. -/
theorem add_one_dvd_of_isPalindromicInBase_even {b N : ℕ}
    (hpal : IsPalindromicInBase b N) (hlen : Even (Nat.digits b N).length) : b + 1 ∣ N := by
  rw [← Nat.ofDigits_digits b N]
  exact add_one_dvd_ofDigits_of_palindrome_even hpal.palindrome hlen

/-- If a prime power `p ^ n` has an even-length palindromic representation in base `b`, then
`b = p ^ x - 1` for some `1 ≤ x ≤ n`. -/
theorem exists_base_eq_prime_pow_sub_one_of_even_digits {p n b : ℕ} (hp : p.Prime)
    (hpal : IsPalindromicInBase b (p ^ n)) (hlen : Even (Nat.digits b (p ^ n)).length) :
    ∃ x, 1 ≤ x ∧ x ≤ n ∧ b = p ^ x - 1 := by
  have hdvd : b + 1 ∣ p ^ n := add_one_dvd_of_isPalindromicInBase_even hpal hlen
  obtain ⟨x, hxn, hbx⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hb1 : 1 < b := hpal.one_lt_base
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hbx
    omega
  exact ⟨x, Nat.pos_of_ne_zero hx0, hxn, by omega⟩

/-! ### Base-z Powers and Binary Powers `2 ^ n ± 1` -/

/-- Base-`z` digit expansion of `z ^ n` for `2 ≤ z`. -/
theorem digits_pow {z n : ℕ} (hz : 2 ≤ z) : Nat.digits z (z ^ n) = List.replicate n 0 ++ [1] := by
  have h1 : Nat.digits z 1 = [1] := Nat.digits_of_lt z 1 one_ne_zero hz
  simpa [h1] using Nat.digits_base_pow_mul (b := z) (k := n) (m := 1) hz one_pos

/-- Base-`z` digit expansion of `z ^ n + 1` for `2 ≤ z` and `1 ≤ n`. -/
theorem digits_pow_add_one {z n : ℕ} (hz : 2 ≤ z) (hn : 1 ≤ n) :
    Nat.digits z (z ^ n + 1) = [1] ++ List.replicate (n - 1) 0 ++ [1] := by
  have h1 : Nat.digits z 1 = [1] := Nat.digits_of_lt z 1 one_ne_zero hz
  have hrep := Nat.digits_append_zeroes_append_digits (b := z) (k := n - 1) (m := 1) (n := 1)
    hz one_pos
  rw [h1, List.length_singleton, Nat.add_sub_of_le hn, mul_one, add_comm 1 (z ^ n)] at hrep
  exact hrep.symm

/-- For `2 ≤ z` and `1 ≤ n`, `z ^ n + 1` is an `(n + 1)`-digit palindrome in base `z`. -/
theorem isPalindromicOfDigitsLen_pow_add_one {z n : ℕ} (hz : 2 ≤ z) (hn : 1 ≤ n) :
    IsPalindromicOfDigitsLen z (n + 1) (z ^ n + 1) := by
  have hdig := digits_pow_add_one hz hn
  have hpal : (Nat.digits z (z ^ n + 1)).Palindrome := by
    rw [hdig, List.append_assoc]
    exact List.Palindrome.cons_concat 1 (List.Palindrome.of_reverse_eq List.reverse_replicate)
  have hlen : (Nat.digits z (z ^ n + 1)).length = n + 1 := by
    simp only [hdig, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega
  exact ⟨⟨hz, Nat.succ_pos _, hpal⟩, hlen⟩

/-- Geometric-series identity `(z - 1) * Nat.ofDigits z (List.replicate n 1) + 1 = z ^ n` for
`1 ≤ z`. -/
theorem ofDigits_replicate_one (z n : ℕ) (hz : 1 ≤ z) :
    (z - 1) * Nat.ofDigits z (List.replicate n 1) + 1 = z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons]
    calc
      (z - 1) * (1 + z * Nat.ofDigits z (List.replicate n 1)) + 1
          = (z - 1 + 1) + z * ((z - 1) * Nat.ofDigits z (List.replicate n 1)) := by ring
      _ = z + z * ((z - 1) * Nat.ofDigits z (List.replicate n 1)) := by
          rw [Nat.sub_add_cancel hz]
      _ = z * ((z - 1) * Nat.ofDigits z (List.replicate n 1) + 1) := by ring
      _ = z * z ^ n := by rw [ih]
      _ = z ^ (n + 1) := by rw [pow_succ']

/-- Base-`z` digit expansion of `z ^ n - 1` for `2 ≤ z` and `1 ≤ n`. -/
theorem digits_pow_sub_one {z n : ℕ} (hz : 2 ≤ z) (hn : 1 ≤ n) :
    Nat.digits z (z ^ n - 1) = List.replicate n (z - 1) := by
  cases n with
  | zero => omega
  | succ k =>
    have hmul : Nat.ofDigits z (List.replicate (k + 1) (z - 1)) =
        (z - 1) * Nat.ofDigits z (List.replicate (k + 1) 1) := by
      rw [Nat.mul_ofDigits, List.map_replicate, mul_one]
    have hof : Nat.ofDigits z (List.replicate (k + 1) (z - 1)) = z ^ (k + 1) - 1 := by
      have hgeom := ofDigits_replicate_one z (k + 1) (by omega)
      omega
    rw [← hof]
    refine Nat.digits_ofDigits z hz (List.replicate (k + 1) (z - 1)) ?_ ?_
    · intro d hd
      rw [List.mem_replicate] at hd
      omega
    · intro hne
      rw [List.getLast_replicate hne]
      omega

/-- For `2 ≤ z` and `1 ≤ n`, `z ^ n - 1` is an `n`-digit palindrome in base `z`. -/
theorem isPalindromicOfDigitsLen_pow_sub_one {z n : ℕ} (hz : 2 ≤ z) (hn : 1 ≤ n) :
    IsPalindromicOfDigitsLen z n (z ^ n - 1) := by
  have hdig := digits_pow_sub_one hz hn
  have hpow : 2 ≤ z ^ n := by
    calc
      2 ≤ z := hz
      _ = z ^ 1 := (pow_one z).symm
      _ ≤ z ^ n := Nat.pow_le_pow_right (by omega) hn
  have hpal : (Nat.digits z (z ^ n - 1)).Palindrome := by
    rw [hdig]
    exact List.Palindrome.of_reverse_eq List.reverse_replicate
  have hlen : (Nat.digits z (z ^ n - 1)).length = n := by
    rw [hdig, List.length_replicate]
  exact ⟨⟨hz, by omega, hpal⟩, hlen⟩

/-- Every `2 ^ n + 1` with `n ≥ 1` has minimum palindromic base `2`. -/
theorem minPalindromicBase_two_pow_add_one {n : ℕ} (hn : 1 ≤ n) :
    minPalindromicBase (2 ^ n + 1) = 2 := by
  have hpal : IsPalindromicInBase 2 (2 ^ n + 1) :=
    (isPalindromicOfDigitsLen_pow_add_one le_rfl hn).isPalindromicInBase
  have hle : minPalindromicBase (2 ^ n + 1) ≤ 2 := minPalindromicBase_le hpal
  have hgt : 1 < minPalindromicBase (2 ^ n + 1) := one_lt_minPalindromicBase hpal.pos
  omega

/-- Every `2 ^ n - 1` with `n ≥ 1` has minimum palindromic base `2`. -/
theorem minPalindromicBase_two_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    minPalindromicBase (2 ^ n - 1) = 2 := by
  have hpal : IsPalindromicInBase 2 (2 ^ n - 1) :=
    (isPalindromicOfDigitsLen_pow_sub_one le_rfl hn).isPalindromicInBase
  have hle : minPalindromicBase (2 ^ n - 1) ≤ 2 := minPalindromicBase_le hpal
  have hgt : 1 < minPalindromicBase (2 ^ n - 1) := one_lt_minPalindromicBase hpal.pos
  omega

/-! ### K. Brown's Theorem and Concrete Benchmark Evaluations -/

private lemma not_isPalindromicInBase_of_ofDigits {b N : ℕ} (hb : 1 < b) {L : List ℕ}
    (hlast : ∀ h : L ≠ [], L.getLast h ≠ 0) (hlt : ∀ d ∈ L, d < b)
    (hof : Nat.ofDigits b L = N) (hnot : ¬ L.Palindrome) : ¬ IsPalindromicInBase b N := by
  intro h
  have hdig : Nat.digits b N = L := hof ▸ Nat.digits_ofDigits b hb L hlt hlast
  exact hnot (hdig ▸ h.palindrome)

/-- Negative witness: `2` is not palindromic in base `2` (`digits 2 2 = [0, 1]`). -/
theorem not_isPalindromicInBase_two_two : ¬ IsPalindromicInBase 2 2 :=
  fun h ↦ h.not_dvd (by decide)

/-- Benchmark evaluation: `minPalindromicBase 1 = 2`. -/
theorem minPalindromicBase_one : minPalindromicBase 1 = 2 := by
  simpa using minPalindromicBase_two_pow_sub_one (n := 1) le_rfl

/-- Benchmark evaluation: `minPalindromicBase 2 = 3`. -/
theorem minPalindromicBase_two : minPalindromicBase 2 = 3 := by
  refine (minPalindromicBase_eq_iff (by decide : 0 < 2)).mpr
    ⟨isPalindromicInBase_of_lt (by decide) (by decide) (by decide), fun c hc ↦ ?_⟩
  interval_cases c
  · exact fun h ↦ absurd h.one_lt_base (by decide)
  · exact fun h ↦ absurd h.one_lt_base (by decide)
  · exact not_isPalindromicInBase_two_two

/-- Benchmark evaluation: `minPalindromicBase 3 = 2`. -/
theorem minPalindromicBase_three : minPalindromicBase 3 = 2 := by
  simpa using minPalindromicBase_two_pow_add_one (n := 1) le_rfl

/-- Benchmark evaluation: `minPalindromicBase 4 = 3`. -/
theorem minPalindromicBase_four : minPalindromicBase 4 = 3 := by
  have h3 : IsPalindromicInBase 3 4 := isPalindromicInBase_sub_one (N := 4) (by decide)
  refine (minPalindromicBase_eq_iff (by decide : 0 < 4)).mpr ⟨h3, fun c hc ↦ ?_⟩
  interval_cases c
  · exact fun h ↦ absurd h.one_lt_base (by decide)
  · exact fun h ↦ absurd h.one_lt_base (by decide)
  · exact fun h ↦ h.not_dvd (by decide)

/-- Benchmark evaluation: `minPalindromicBase 5 = 2`. -/
theorem minPalindromicBase_five : minPalindromicBase 5 = 2 := by
  simpa using minPalindromicBase_two_pow_add_one (n := 2) (by decide)

/-- Benchmark evaluation: `minPalindromicBase 6 = 5`. -/
theorem minPalindromicBase_six : minPalindromicBase 6 = 5 := by
  have h5 : IsPalindromicInBase 5 6 := isPalindromicInBase_sub_one (N := 6) (by decide)
  refine (minPalindromicBase_eq_iff (by decide : 0 < 6)).mpr ⟨h5, fun c hc ↦ ?_⟩
  interval_cases c
  · exact fun h ↦ absurd h.one_lt_base (by decide)
  · exact fun h ↦ absurd h.one_lt_base (by decide)
  · exact fun h ↦ h.not_dvd (by decide)
  · exact fun h ↦ h.not_dvd (by decide)
  · exact not_isPalindromicInBase_of_ofDigits (by decide) (L := [2, 1]) (by decide)
      (by decide) (by decide) (by decide)

/-- Benchmark evaluation: `minPalindromicBase 9 = 2`. -/
theorem minPalindromicBase_nine : minPalindromicBase 9 = 2 := by
  simpa using minPalindromicBase_two_pow_add_one (n := 3) (by decide)

/-- Benchmark evaluation: `minPalindromicBase 13 = 3`. -/
theorem minPalindromicBase_thirteen : minPalindromicBase 13 = 3 := by
  have h3 : IsPalindromicInBase 3 13 := isPalindromicInBase_iff_ofDigits.mpr
    ⟨[1, 1, 1], by decide, by decide, by decide, by decide, by decide⟩
  refine (minPalindromicBase_eq_iff (by decide : 0 < 13)).mpr ⟨h3, fun c hc ↦ ?_⟩
  interval_cases c
  · exact fun h ↦ absurd h.one_lt_base (by decide)
  · exact fun h ↦ absurd h.one_lt_base (by decide)
  · exact not_isPalindromicInBase_of_ofDigits (by decide) (L := [1, 0, 1, 1]) (by decide)
      (by decide) (by decide) (by decide)

/-- **K. Brown's theorem**: any positive integer `N` with `minPalindromicBase N = N - 1` satisfies
`N ∈ {3, 4, 6}` or `N > 6` is prime. -/
theorem eq_three_four_six_or_prime_of_minPalindromicBase_eq_sub_one {N : ℕ} (hN : 0 < N)
    (hb : minPalindromicBase N = N - 1) : N = 3 ∨ N = 4 ∨ N = 6 ∨ (6 < N ∧ N.Prime) := by
  have hgt : 1 < minPalindromicBase N := one_lt_minPalindromicBase hN
  have h3 : 3 ≤ N := by omega
  rcases Nat.lt_or_ge N 7 with hlt7 | hge7
  · interval_cases N
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exfalso
      have h5 : minPalindromicBase 5 = 2 := minPalindromicBase_five
      omega
    · exact Or.inr (Or.inr (Or.inl rfl))
  · refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))
    by_contra hnp
    set p : ℕ := N.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ N := Nat.minFac_dvd N
    set q : ℕ := N / p
    have hNq : N = p * q := (Nat.mul_div_cancel' hp_dvd).symm
    have hpsq : p ^ 2 ≤ N := Nat.minFac_sq_le_self hN hnp
    have hpq : p ≤ q := by
      have hmul : p * p ≤ p * q := by nlinarith [sq p]
      exact Nat.le_of_mul_le_mul_left hmul hp.pos
    by_cases hgap : p + 2 ≤ q
    · set B : ℕ := q - 1
      have hB1 : 1 < B := by have := hp.two_le; omega
      have hpB : p < B := by omega
      have hpalB : IsPalindromicInBase B N := by
        refine isPalindromicInBase_iff_ofDigits.mpr ⟨[p, p], by simp, ?_, ?_, ?_, ?_⟩
        · simpa using hp.ne_zero
        · intro d hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;> exact hpB
        · exact List.Palindrome.cons_concat p List.Palindrome.nil
        · calc
            Nat.ofDigits B [p, p] = p + B * p := by simp [Nat.ofDigits_cons]
            _ = p * (B + 1) := by ring
            _ = p * q := by rw [Nat.sub_add_cancel (by omega)]
            _ = N := hNq.symm
      have hB_lt : B < N - 1 := by
        have h2p : 2 ≤ p := hp.two_le
        have hqN : q < N := by nlinarith
        omega
      have hmin : minPalindromicBase N ≤ B := minPalindromicBase_le hpalB
      omega
    · have hp_ne_two : p ≠ 2 := by
        rintro hp2
        rw [hp2] at hNq
        omega
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hp_odd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with hp2 | hodd
        · exact False.elim (hp_ne_two hp2)
        · exact hodd
      have hqp_ne : q ≠ p + 1 := by
        rintro hqp
        have h2q : 2 ∣ q := ⟨(p + 1) / 2, by omega⟩
        have h2N : 2 ∣ N := dvd_trans h2q ⟨p, by rw [hNq, mul_comm]⟩
        have hmin2 : N.minFac ≤ 2 := Nat.minFac_le_of_dvd le_rfl h2N
        change p ≤ 2 at hmin2
        omega
      have hqp : q = p := by omega
      have hNsq : N = p * p := by rw [hNq, hqp]
      by_cases hp3_eq : p = 3
      · have hN9 : N = 9 := by rw [hNsq, hp3_eq]
        rw [hN9] at hb
        have h9 : minPalindromicBase 9 = 2 := minPalindromicBase_nine
        omega
      · have hp4 : 4 ≤ p := by omega
        set B : ℕ := p - 1
        have hB2 : 2 < B := by omega
        have hpalB : IsPalindromicOfDigitsLen B 3 N := by
          refine three_digit_palindrome_iff.mpr ⟨by omega, 1, 2, one_pos, by omega, hB2, ?_⟩
          have hp_eq : p = B + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm
          rw [hNsq, hp_eq]
          ring
        have hpN : p < N := by nlinarith
        have hB_lt : B < N - 1 := by omega
        have hmin : minPalindromicBase N ≤ B := minPalindromicBase_le hpalB.isPalindromicInBase
        omega

end PaperLib.Nat
