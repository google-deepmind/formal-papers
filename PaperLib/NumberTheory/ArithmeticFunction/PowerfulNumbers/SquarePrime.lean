module

public import PaperLib.NumberTheory.ArithmeticFunction.PowerfulNumbers.SquarefreeCube
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Square-Prime Numbers: Structure, Counting Upper Bound, Gaps, and Bertrand Property

This module develops foundational arithmetic and analytic properties of *square-prime* (SP)
natural numbers $n = p k^2$ with $p$ prime and $k \ge 2$, building on
`PaperLib.NumberTheory.ArithmeticFunction.PowerfulNumbers.SquarefreeCube`:
* `PaperLib.Nat.IsSquarePrime n`: predicate and decidability, equivalence with
  `p * k ^ 2 = n` ($p$ prime, $2 \le k$) and with the canonical decomposition
  `Nat.Prime (Nat.squarefreeCore n) ∧ 1 < PaperLib.Nat.squarePart n`, lower bound `8 ≤ n`, and
  initial values;
* `PaperLib.Nat.nextSquarePrime x` and `PaperLib.Nat.nthSquarePrime r`: least square-prime
  strictly above `x`, the strictly increasing enumeration `r ↦ sp_{r+1}` starting at
  `8, 12, 18, 20, 27, 28, 32, ...`, and the twin pair `(27, 28)`;
* `PaperLib.Nat.squarePrimeFinset` and `PaperLib.Nat.squarePrimeCount`: finite set and counting
  function $\mathrm{SP}(M) = |\{n \le M \mid \mathrm{IsSquarePrime}(n)\}|$, Chebyshev-based upper
  bound $\mathrm{SP}(M) \le 20 M / \log M$ for $M \ge 2$, and arbitrarily long runs of consecutive
  non-square-prime natural numbers (`PaperLib.Nat.exists_consecutive_not_isSquarePrime`);
* `PaperLib.Nat.exists_isSquarePrime_between`: Bertrand-type existence of a square-prime strictly
  between $n$ and $2n$ for all $n \ge 5$ (and its sharpness at $n \le 4$).

## Main declarations

- `PaperLib.Nat.IsSquarePrime`, `PaperLib.Nat.isSquarePrime_def`,
  `PaperLib.Nat.isSquarePrime_iff`, `PaperLib.Nat.isSquarePrime_iff_squarefreeCore_and_squarePart`,
  `PaperLib.Nat.isSquarePrime_mul_sq`, `PaperLib.Nat.IsSquarePrime.eight_le`,
  `PaperLib.Nat.IsSquarePrime.exists_prime_mul_sq`:
  definition, canonical decomposition equivalence, and structural bounds for square-prime numbers
- `PaperLib.Nat.nextSquarePrime`, `PaperLib.Nat.nextSquarePrime_isSquarePrime`,
  `PaperLib.Nat.lt_nextSquarePrime`, `PaperLib.Nat.nextSquarePrime_le_of_isSquarePrime`,
  `PaperLib.Nat.nthSquarePrime`, `PaperLib.Nat.nthSquarePrime_zero`,
  `PaperLib.Nat.nthSquarePrime_succ`, `PaperLib.Nat.strictMono_nthSquarePrime`,
  `PaperLib.Nat.isSquarePrime_nthSquarePrime`:
  successor search and strictly increasing enumeration of square-prime numbers
- `PaperLib.Nat.squarePrimeFinset`, `PaperLib.Nat.squarePrimeCount`,
  `PaperLib.Nat.squarePrimeCount_def`, `PaperLib.Nat.squarePrimeCount_le`,
  `PaperLib.Nat.exists_consecutive_not_isSquarePrime`:
  counting function, explicit `O(M / log M)` upper bound, and arbitrarily long SP-free gaps
- `PaperLib.Nat.exists_isSquarePrime_between`: existence of an SP number strictly between `n` and
  `2 * n` for all `5 ≤ n`
- `PaperLib.Nat.squarePrime_twins_twentySeven_twentyEight`,
  `PaperLib.Nat.not_exists_isSquarePrime_between_le_four`:
  benchmark twin pair and sharpness check at `n ≤ 4`

## References

* Raghavendra N. Bhat, *An Algebraic Structure for Square-Prime Numbers*, arXiv:2303.14296
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat (squarefreeCore)

/-! ### Definition and Canonical Core Characterization -/

section DefinitionAndBasic

/-- A natural number `n` is *square-prime* (`PaperLib.Nat.IsSquarePrime n`) if `n = p * k ^ 2` for
some prime `p` and natural number `k ≥ 2`, equivalently when its squarefree core is prime and its
square part exceeds `1`. -/
@[expose] def IsSquarePrime (n : ℕ) : Prop :=
  Nat.Prime (squarefreeCore n) ∧ 1 < squarePart n

/-- Explicit definition of `PaperLib.Nat.IsSquarePrime`. -/
theorem isSquarePrime_def (n : ℕ) :
    IsSquarePrime n = (Nat.Prime (squarefreeCore n) ∧ 1 < squarePart n) :=
  rfl

/-- Canonical squarefree-core characterization of `PaperLib.Nat.IsSquarePrime`. -/
theorem isSquarePrime_iff_squarefreeCore_and_squarePart {n : ℕ} :
    IsSquarePrime n ↔ Nat.Prime (squarefreeCore n) ∧ 1 < squarePart n :=
  Iff.rfl

/-- Existence characterization of square-prime numbers: `n` is square-prime if and only if
`n = p * k ^ 2` for some prime `p` and `2 ≤ k`. -/
@[grind =]
theorem isSquarePrime_iff {n : ℕ} :
    IsSquarePrime n ↔ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ n = p * k ^ 2 := by
  constructor
  · rintro ⟨hp, hk⟩
    refine ⟨squarefreeCore n, squarePart n, hp, hk, ?_⟩
    rw [mul_comm, squarePart_sq_mul_squarefreeCore]
  · rintro ⟨p, k, hp, hk, rfl⟩
    have hcore : squarefreeCore (k ^ 2 * p) = p :=
      (squarefreeCore_eq_iff hp.squarefree).mpr ⟨k, by omega, rfl⟩
    have hpart : squarePart (k ^ 2 * p) = k :=
      (squarePart_eq_iff (by omega)).mpr ⟨p, hp.squarefree, rfl⟩
    rw [isSquarePrime_iff_squarefreeCore_and_squarePart, mul_comm p (k ^ 2), hcore, hpart]
    exact ⟨hp, hk⟩

/-- Every product `p * k ^ 2` with `p` prime and `2 ≤ k` is square-prime. -/
theorem isSquarePrime_mul_sq {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    IsSquarePrime (p * k ^ 2) :=
  isSquarePrime_iff.mpr ⟨p, k, hp, hk, rfl⟩

/-- Every square-prime number admits an explicit prime-times-square factorization `n = p * k ^ 2`
with `p` prime and `2 ≤ k`. -/
theorem IsSquarePrime.exists_prime_mul_sq {n : ℕ} (hn : IsSquarePrime n) :
    ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ n = p * k ^ 2 :=
  isSquarePrime_iff.mp hn

/-- Decidable instance for `PaperLib.Nat.IsSquarePrime`. -/
instance instDecidablePredIsSquarePrime : DecidablePred IsSquarePrime :=
  fun n ↦ inferInstanceAs (Decidable (Nat.Prime (squarefreeCore n) ∧ 1 < squarePart n))

/-- Every square-prime number satisfies `8 ≤ n`. -/
theorem IsSquarePrime.eight_le {n : ℕ} (hn : IsSquarePrime n) : 8 ≤ n := by
  obtain ⟨p, k, hp, hk, rfl⟩ := hn.exists_prime_mul_sq
  have hp2 : 2 ≤ p := hp.two_le
  have hk4 : 4 ≤ k ^ 2 := by nlinarith
  nlinarith

/-- Every square-prime number is positive. -/
theorem IsSquarePrime.pos {n : ℕ} (hn : IsSquarePrime n) : 0 < n :=
  lt_of_lt_of_le (by decide) hn.eight_le

/-- `0` is not square-prime. -/
theorem not_isSquarePrime_zero : ¬ IsSquarePrime 0 :=
  fun h ↦ by have := h.eight_le; omega

/-- `1` is not square-prime. -/
theorem not_isSquarePrime_one : ¬ IsSquarePrime 1 :=
  fun h ↦ by have := h.eight_le; omega

/-- `8 = 2 * 2 ^ 2` is square-prime. -/
theorem isSquarePrime_eight : IsSquarePrime 8 :=
  isSquarePrime_mul_sq Nat.prime_two le_rfl

/-- `27 = 3 * 3 ^ 2` and `28 = 7 * 2 ^ 2` form a twin square-prime pair. -/
theorem squarePrime_twins_twentySeven_twentyEight : IsSquarePrime 27 ∧ IsSquarePrime 28 :=
  ⟨isSquarePrime_mul_sq Nat.prime_three (by decide : 2 ≤ 3),
    isSquarePrime_mul_sq (by decide : Nat.Prime 7) (by decide : 2 ≤ 2)⟩

end DefinitionAndBasic

/-! ### Successor Function and Strictly Increasing Enumeration -/

section Enumeration

/-- For every `x : ℕ`, there exists a square-prime strictly greater than `x`
(for example `2 * (x + 2) ^ 2`). -/
theorem exists_isSquarePrime_gt (x : ℕ) : ∃ s : ℕ, x < s ∧ IsSquarePrime s := by
  refine ⟨2 * (x + 2) ^ 2, ?_, isSquarePrime_mul_sq Nat.prime_two (by omega)⟩
  nlinarith

/-- The least square-prime number strictly greater than `x : ℕ`. -/
@[expose] def nextSquarePrime (x : ℕ) : ℕ :=
  Nat.find (exists_isSquarePrime_gt x)

/-- Explicit unfolding equation for `PaperLib.Nat.nextSquarePrime`. -/
theorem nextSquarePrime_def (x : ℕ) :
    nextSquarePrime x = Nat.find (exists_isSquarePrime_gt x) :=
  rfl

/-- `nextSquarePrime x` is square-prime for every `x : ℕ`. -/
theorem nextSquarePrime_isSquarePrime (x : ℕ) : IsSquarePrime (nextSquarePrime x) :=
  (Nat.find_spec (exists_isSquarePrime_gt x)).2

/-- `x < nextSquarePrime x` for every `x : ℕ`. -/
theorem lt_nextSquarePrime (x : ℕ) : x < nextSquarePrime x :=
  (Nat.find_spec (exists_isSquarePrime_gt x)).1

/-- Minimality of `nextSquarePrime`: every square-prime `s > x` satisfies
`nextSquarePrime x ≤ s`. -/
theorem nextSquarePrime_le_of_isSquarePrime {x s : ℕ} (hx : x < s) (hs : IsSquarePrime s) :
    nextSquarePrime x ≤ s :=
  Nat.find_min' (exists_isSquarePrime_gt x) ⟨hx, hs⟩

/-- Characterization of `nextSquarePrime`: `nextSquarePrime x = s` if and only if `x < s`,
`IsSquarePrime s`, and no `t` with `x < t < s` is square-prime. -/
theorem nextSquarePrime_eq_iff {x s : ℕ} :
    nextSquarePrime x = s ↔
      x < s ∧ IsSquarePrime s ∧ ∀ t : ℕ, x < t → t < s → ¬ IsSquarePrime t := by
  constructor
  · rintro rfl
    exact ⟨lt_nextSquarePrime x, nextSquarePrime_isSquarePrime x, fun t hxt hts ht ↦
      Nat.lt_irrefl t (lt_of_lt_of_le hts (nextSquarePrime_le_of_isSquarePrime hxt ht))⟩
  · rintro ⟨hxs, hs, hmin⟩
    refine le_antisymm (nextSquarePrime_le_of_isSquarePrime hxs hs) ?_
    by_contra hlt
    exact hmin (nextSquarePrime x) (lt_nextSquarePrime x) (not_le.mp hlt)
      (nextSquarePrime_isSquarePrime x)

/-- Zero-indexed enumeration `nthSquarePrime r` of square-prime numbers
(`nthSquarePrime 0 = 8`, `nthSquarePrime 1 = 12`, ...). -/
@[expose] def nthSquarePrime : ℕ → ℕ
  | 0 => nextSquarePrime 0
  | r + 1 => nextSquarePrime (nthSquarePrime r)

/-- Explicit value `nthSquarePrime 0 = nextSquarePrime 0`. -/
theorem nthSquarePrime_zero_def : nthSquarePrime 0 = nextSquarePrime 0 :=
  rfl

/-- Concrete value `nthSquarePrime 0 = 8`. -/
@[simp, grind =]
theorem nthSquarePrime_zero : nthSquarePrime 0 = 8 := by
  rw [nthSquarePrime_zero_def]
  refine nextSquarePrime_eq_iff.mpr ⟨by omega, isSquarePrime_eight, fun t _ hlt ht ↦ ?_⟩
  have := ht.eight_le
  omega

/-- Successor recurrence `nthSquarePrime (r + 1) = nextSquarePrime (nthSquarePrime r)`. -/
@[simp]
theorem nthSquarePrime_succ (r : ℕ) :
    nthSquarePrime (r + 1) = nextSquarePrime (nthSquarePrime r) :=
  rfl

/-- Every `nthSquarePrime r` is square-prime. -/
theorem isSquarePrime_nthSquarePrime (r : ℕ) : IsSquarePrime (nthSquarePrime r) := by
  cases r with
  | zero =>
    rw [nthSquarePrime_zero]
    exact isSquarePrime_eight
  | succ r => exact nextSquarePrime_isSquarePrime (nthSquarePrime r)

/-- `nthSquarePrime` is strictly increasing. -/
theorem strictMono_nthSquarePrime : StrictMono nthSquarePrime :=
  strictMono_nat_of_lt_succ fun r ↦ lt_nextSquarePrime (nthSquarePrime r)

/-- Every square-prime number appears in the range of `nthSquarePrime`. -/
theorem exists_nthSquarePrime_eq {s : ℕ} (hs : IsSquarePrime s) :
    ∃ r : ℕ, nthSquarePrime r = s := by
  have hex : ∃ r : ℕ, s ≤ nthSquarePrime r :=
    ⟨s, strictMono_nthSquarePrime.id_le s⟩
  let r := Nat.find hex
  have hrs : s ≤ nthSquarePrime r := Nat.find_spec hex
  cases hr : r with
  | zero =>
    have h8 : 8 ≤ s := hs.eight_le
    have hrs0 : s ≤ nthSquarePrime 0 := hr ▸ hrs
    rw [nthSquarePrime_zero] at hrs0
    exact ⟨0, by rw [nthSquarePrime_zero]; omega⟩
  | succ r' =>
    have hlt_find : r' < r := hr ▸ Nat.lt_succ_self r'
    have hlt : nthSquarePrime r' < s := not_le.mp (Nat.find_min hex hlt_find)
    have hle : nextSquarePrime (nthSquarePrime r') ≤ s :=
      nextSquarePrime_le_of_isSquarePrime hlt hs
    rw [← nthSquarePrime_succ] at hle
    have hrs' : s ≤ nthSquarePrime (r' + 1) := hr ▸ hrs
    exact ⟨r' + 1, le_antisymm hle hrs'⟩

/-- Monotonicity of `nthSquarePrime` gives `r + 8 ≤ nthSquarePrime r`. -/
theorem add_eight_le_nthSquarePrime (r : ℕ) : r + 8 ≤ nthSquarePrime r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hlt := lt_nextSquarePrime (nthSquarePrime r)
    rw [← nthSquarePrime_succ] at hlt
    omega

end Enumeration

/-! ### Counting Function, Upper Bound, and Arbitrarily Long SP-Free Gaps -/

section CountingAndGaps

/-- The finset of square-prime natural numbers `≤ M`. -/
@[expose] def squarePrimeFinset (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter IsSquarePrime

/-- The square-prime counting function `SP(M) = |{n ≤ M | IsSquarePrime n}|`. -/
@[expose] def squarePrimeCount (M : ℕ) : ℕ :=
  (squarePrimeFinset M).card

/-- Explicit definition of `PaperLib.Nat.squarePrimeCount`. -/
theorem squarePrimeCount_def (M : ℕ) :
    squarePrimeCount M = ((Finset.Icc 1 M).filter IsSquarePrime).card :=
  rfl

/-- `squarePrimeCount` is monotone. -/
theorem monotone_squarePrimeCount : Monotone squarePrimeCount := by
  intro a b hab
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hab))

/-- For `M < 8`, `squarePrimeCount M = 0`. -/
theorem squarePrimeCount_eq_zero_of_lt_eight {M : ℕ} (hM : M < 8) : squarePrimeCount M = 0 := by
  rw [squarePrimeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn hsp
  have h1 := (Finset.mem_Icc.mp hn).2
  have h2 := hsp.eight_le
  omega

/-- Every square-prime `n ≤ M` has `k ^ 2 ≤ M / 2` and `p ≤ M / k ^ 2`, so `squarePrimeFinset M`
embeds into a sigma finset indexed by `2 ≤ k ≤ Nat.sqrt (M / 2)` and primes `p ≤ M / k ^ 2`. -/
private lemma squarePrimeCount_le_sum_primeCounting (M : ℕ) :
    squarePrimeCount M ≤
      ∑ k ∈ Finset.Icc 2 (Nat.sqrt (M / 2)), Nat.primeCounting (M / k ^ 2) := by
  rw [squarePrimeCount_def]
  let S : Finset ((_ : ℕ) × ℕ) :=
    (Finset.Icc 2 (Nat.sqrt (M / 2))).sigma fun k ↦ Nat.primesLE (M / k ^ 2)
  have hcard : S.card = ∑ k ∈ Finset.Icc 2 (Nat.sqrt (M / 2)), Nat.primeCounting (M / k ^ 2) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Nat.primesLE_card_eq_primeCounting (M / k ^ 2)
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun n ↦ ⟨squarePart n, squarefreeCore n⟩) ?_ ?_
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨_, hnM⟩, hnsp⟩ := hn
    have hp : Nat.Prime (squarefreeCore n) := hnsp.1
    have hk : 2 ≤ squarePart n := hnsp.2
    have hmul : (squarePart n) ^ 2 * squarefreeCore n = n :=
      squarePart_sq_mul_squarefreeCore n
    have h2le : 2 ≤ squarefreeCore n := hp.two_le
    have hsq : (squarePart n) ^ 2 ≤ M / 2 := by
      refine Nat.le_div_iff_mul_le (by decide) |>.mpr ?_
      have hmul2 : (squarePart n) ^ 2 * 2 ≤ (squarePart n) ^ 2 * squarefreeCore n :=
        Nat.mul_le_mul_left _ h2le
      omega
    have hk_le : squarePart n ≤ Nat.sqrt (M / 2) :=
      Nat.le_sqrt.mpr (by simpa [sq] using hsq)
    have hp_le : squarefreeCore n ≤ M / (squarePart n) ^ 2 := by
      refine Nat.le_div_iff_mul_le (pow_pos (by omega) 2) |>.mpr ?_
      rw [mul_comm]
      omega
    exact Finset.mem_coe.mpr <| Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨hk, hk_le⟩, Nat.mem_primesLE.mpr ⟨hp_le, hp⟩⟩
  · intro a _ b _ hab
    have h1 : squarePart a = squarePart b := congrArg Sigma.fst hab
    have h2 : squarefreeCore a = squarefreeCore b := by
      have := Sigma.ext_iff.mp hab
      exact eq_of_heq this.2
    rw [← squarePart_sq_mul_squarefreeCore a, ← squarePart_sq_mul_squarefreeCore b, h1, h2]

private lemma primeCounting_le_two_mul_div_log {x : ℝ} (hx : 2 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 6 * x / Real.log x := by
  have hx1 : 1 < x := by linarith
  have hcheb : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ Real.log 4 * x / Real.log √x + √x :=
    Chebyshev.pi_le_log4_mul_div hx1
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hsqrt_pos : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have hlog_sqrt : Real.log √x = Real.log x / 2 := Real.log_sqrt (by linarith)
  have hlog_le : Real.log √x ≤ √x := Real.log_le_self hsqrt_pos.le
  have hsqrt_le : √x ≤ 2 * x / Real.log x := by
    have h1 : √x * Real.log √x ≤ √x * √x :=
      mul_le_mul_of_nonneg_left hlog_le hsqrt_pos.le
    rw [Real.mul_self_sqrt (by linarith), hlog_sqrt] at h1
    have h2 : √x * Real.log x ≤ 2 * x := by linarith
    exact (le_div_iff₀ hlogx).mpr h2
  have hlog4_le : Real.log 4 ≤ 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hlog2 := Real.log_two_lt_d9
    linarith
  have hterm1 : Real.log 4 * x / Real.log √x = 2 * Real.log 4 * x / Real.log x := by
    rw [hlog_sqrt]
    field_simp
  have hterm2 : 2 * Real.log 4 * x / Real.log x ≤ 4 * x / Real.log x := by
    refine div_le_div_of_nonneg_right ?_ hlogx.le
    nlinarith
  have hsum_add : 4 * x / Real.log x + 2 * x / Real.log x = 6 * x / Real.log x := by ring
  linarith

private lemma sum_telescoping_inv_Icc (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
      1 / ((a : ℝ) - 1) - 1 / (b : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp
  | succ b hab ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hb1 : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    push_cast
    ring

private lemma sum_inv_sq_le_one (a b : ℕ) (ha : 2 ≤ a) :
    ∑ k ∈ Finset.Icc a b, ((1 : ℝ) / (k : ℝ) ^ 2) ≤ 1 := by
  calc ∑ k ∈ Finset.Icc a b, ((1 : ℝ) / (k : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.Icc a b, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast le_trans ha (Finset.mem_Icc.mp hk).1
        have hkpos : 0 < (k : ℝ) := by linarith
        have hk1pos : 0 < (k : ℝ) - 1 := by linarith
        rw [div_sub_div _ _ hk1pos.ne' hkpos.ne', one_mul, mul_one, sub_sub_cancel,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    _ ≤ 1 := by
      rcases lt_or_ge b a with hba | hab
      · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
        simp [hemp]
      · rw [sum_telescoping_inv_Icc a b ha hab]
        have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
        have hb0 : 0 ≤ (1 : ℝ) / (b : ℝ) := by positivity
        have ha1 : (1 : ℝ) / ((a : ℝ) - 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith) (by linarith)
        linarith

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 :=
  lt_trans (by norm_num) Real.log_two_gt_d9

/-- Quantitative Chebyshev-type upper bound on the square-prime counting function:
for every integer `M ≥ 2`, `SP(M) ≤ 20 * M / log M`. -/
theorem squarePrimeCount_le {M : ℕ} (hM : 2 ≤ M) :
    (squarePrimeCount M : ℝ) ≤ 20 * (M : ℝ) / Real.log (M : ℝ) := by
  have hMreal : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  rcases lt_or_ge M 16 with hM16 | hM16
  · have hlt8_or : M < 8 ∨ 8 ≤ M := lt_or_ge M 8
    rcases hlt8_or with h8 | h8
    · rw [squarePrimeCount_eq_zero_of_lt_eight h8, Nat.cast_zero]
      positivity
    · have hsp_le : squarePrimeCount M ≤ M := by
        rw [squarePrimeCount_def]
        calc ((Finset.Icc 1 M).filter IsSquarePrime).card
            ≤ (Finset.Icc 1 M).card := Finset.card_filter_le _ _
          _ = M := by simp
      have hlog16 : Real.log (M : ℝ) ≤ Real.log 16 :=
        Real.log_le_log (by linarith) (by exact_mod_cast hM16.le)
      have hlog16_val : Real.log (16 : ℝ) = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
        norm_num
      have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have hM_le : (M : ℝ) ≤ 20 * (M : ℝ) / Real.log (M : ℝ) := by
        rw [le_div_iff₀ hlogM]
        nlinarith
      exact le_trans (by exact_mod_cast hsp_le) hM_le
  · have hsum0 : (squarePrimeCount M : ℝ) ≤
        ∑ k ∈ Finset.Icc 2 (Nat.sqrt (M / 2)), (Nat.primeCounting (M / k ^ 2) : ℝ) := by
      exact_mod_cast squarePrimeCount_le_sum_primeCounting M
    let K : ℕ := Nat.sqrt (Nat.sqrt M)
    have hK2 : 2 ≤ K := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by omega))
    have hK_sq : K ^ 2 ≤ Nat.sqrt M := by
      simpa [sq] using Nat.sqrt_le (Nat.sqrt M)
    have hK4 : K ^ 4 ≤ M := by
      calc K ^ 4 = (K ^ 2) ^ 2 := by ring
        _ ≤ (Nat.sqrt M) ^ 2 := Nat.pow_le_pow_left hK_sq 2
        _ ≤ M := by simpa [sq] using Nat.sqrt_le M
    have hsplit : Finset.Icc 2 (Nat.sqrt (M / 2)) ⊆
        Finset.Icc 2 K ∪ Finset.Icc (K + 1) (Nat.sqrt (M / 2)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Icc 2 K) (Finset.Icc (K + 1) (Nat.sqrt (M / 2))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    have hsum1 :
        ∑ k ∈ Finset.Icc 2 (Nat.sqrt (M / 2)), (Nat.primeCounting (M / k ^ 2) : ℝ) ≤
          ∑ k ∈ Finset.Icc 2 K, (Nat.primeCounting (M / k ^ 2) : ℝ) +
            ∑ k ∈ Finset.Icc (K + 1) (Nat.sqrt (M / 2)),
              (Nat.primeCounting (M / k ^ 2) : ℝ) := by
      calc ∑ k ∈ Finset.Icc 2 (Nat.sqrt (M / 2)), (Nat.primeCounting (M / k ^ 2) : ℝ)
          ≤ ∑ k ∈ Finset.Icc 2 K ∪ Finset.Icc (K + 1) (Nat.sqrt (M / 2)),
              (Nat.primeCounting (M / k ^ 2) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun _ _ _ ↦ Nat.cast_nonneg _)
        _ = _ := Finset.sum_union hdisj
    have hsmall : ∑ k ∈ Finset.Icc 2 K, (Nat.primeCounting (M / k ^ 2) : ℝ) ≤
        12 * (M : ℝ) / Real.log (M : ℝ) := by
      have hterm : ∀ k ∈ Finset.Icc 2 K,
          (Nat.primeCounting (M / k ^ 2) : ℝ) ≤
            (12 * (M : ℝ) / Real.log (M : ℝ)) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hM_div_ge_sqrt : Real.sqrt (M : ℝ) ≤ (M : ℝ) / (k : ℝ) ^ 2 := by
          have hk4_real : (k : ℝ) ^ 4 ≤ (M : ℝ) := by
            have hk4_nat : k ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left hk.2 4
            exact_mod_cast hk4_nat.trans hK4
          have hk2_sq : ((k : ℝ) ^ 2) ^ 2 ≤ (M : ℝ) := by nlinarith
          have hk2_le_sqrt : (k : ℝ) ^ 2 ≤ Real.sqrt (M : ℝ) := Real.le_sqrt_of_sq_le hk2_sq
          rw [le_div_iff₀ (pow_pos hk_pos 2)]
          calc Real.sqrt (M : ℝ) * (k : ℝ) ^ 2 ≤ Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) :=
                mul_le_mul_of_nonneg_left hk2_le_sqrt (Real.sqrt_nonneg _)
            _ = (M : ℝ) := Real.mul_self_sqrt (by linarith)
        have h2_le_div : (2 : ℝ) ≤ (M : ℝ) / (k : ℝ) ^ 2 := by
          have h4_le_sqrt : (4 : ℝ) ≤ Real.sqrt (M : ℝ) :=
            Real.le_sqrt_of_sq_le (by exact_mod_cast hM16)
          linarith
        have hpi_mono : Nat.primeCounting (M / k ^ 2) ≤
            Nat.primeCounting ⌊(M : ℝ) / (k : ℝ) ^ 2⌋₊ := by
          refine Nat.monotone_primeCounting ?_
          rw [Nat.le_floor_iff (by positivity)]
          have hk2pos : (0 : ℝ) < (k : ℝ) ^ 2 := pow_pos hk_pos 2
          rw [le_div_iff₀ hk2pos]
          have hnat : M / k ^ 2 * k ^ 2 ≤ M := Nat.div_mul_le_self M (k ^ 2)
          exact_mod_cast hnat
        have hpi_le : (Nat.primeCounting ⌊(M : ℝ) / (k : ℝ) ^ 2⌋₊ : ℝ) ≤
            6 * ((M : ℝ) / (k : ℝ) ^ 2) / Real.log ((M : ℝ) / (k : ℝ) ^ 2) :=
          primeCounting_le_two_mul_div_log h2_le_div
        have hlog_div : Real.log (M : ℝ) / 2 ≤ Real.log ((M : ℝ) / (k : ℝ) ^ 2) := by
          rw [← Real.log_sqrt (by linarith)]
          exact Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hM_div_ge_sqrt
        have hterm1 : 6 * ((M : ℝ) / (k : ℝ) ^ 2) / Real.log ((M : ℝ) / (k : ℝ) ^ 2) ≤
            6 * ((M : ℝ) / (k : ℝ) ^ 2) / (Real.log (M : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_div
        have hpi_cast : (Nat.primeCounting (M / k ^ 2) : ℝ) ≤
            (Nat.primeCounting ⌊(M : ℝ) / (k : ℝ) ^ 2⌋₊ : ℝ) := by exact_mod_cast hpi_mono
        calc (Nat.primeCounting (M / k ^ 2) : ℝ)
            ≤ 6 * ((M : ℝ) / (k : ℝ) ^ 2) / (Real.log (M : ℝ) / 2) := by linarith
          _ = (12 * (M : ℝ) / Real.log (M : ℝ)) * ((1 : ℝ) / (k : ℝ) ^ 2) := by ring
      calc ∑ k ∈ Finset.Icc 2 K, (Nat.primeCounting (M / k ^ 2) : ℝ)
          ≤ ∑ k ∈ Finset.Icc 2 K,
              (12 * (M : ℝ) / Real.log (M : ℝ)) * ((1 : ℝ) / (k : ℝ) ^ 2) :=
            Finset.sum_le_sum hterm
        _ = (12 * (M : ℝ) / Real.log (M : ℝ)) *
              ∑ k ∈ Finset.Icc 2 K, ((1 : ℝ) / (k : ℝ) ^ 2) := by rw [← Finset.mul_sum]
        _ ≤ (12 * (M : ℝ) / Real.log (M : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_le_one 2 K le_rfl) (by positivity)
        _ = 12 * (M : ℝ) / Real.log (M : ℝ) := mul_one _
    have hlarge : ∑ k ∈ Finset.Icc (K + 1) (Nat.sqrt (M / 2)),
        (Nat.primeCounting (M / k ^ 2) : ℝ) ≤ 8 * (M : ℝ) / Real.log (M : ℝ) := by
      have hterm : ∀ k ∈ Finset.Icc (K + 1) (Nat.sqrt (M / 2)),
          (Nat.primeCounting (M / k ^ 2) : ℝ) ≤
            (M : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
        have hpi_le : Nat.primeCounting (M / k ^ 2) ≤ M / k ^ 2 := by
          have hsub : Nat.primesLE (M / k ^ 2) ⊆ Finset.Icc 1 (M / k ^ 2) := by
            intro p hp
            rw [Nat.mem_primesLE] at hp
            exact Finset.mem_Icc.mpr ⟨hp.2.one_le, hp.1⟩
          calc Nat.primeCounting (M / k ^ 2)
              = (Nat.primesLE (M / k ^ 2)).card := (Nat.primesLE_card_eq_primeCounting _).symm
            _ ≤ (Finset.Icc 1 (M / k ^ 2)).card := Finset.card_le_card hsub
            _ = M / k ^ 2 := by simp
        have hdiv_le : ((M / k ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) / (k : ℝ) ^ 2 := by
          have hk2pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
          rw [le_div_iff₀ hk2pos]
          have hnat : M / k ^ 2 * k ^ 2 ≤ M := Nat.div_mul_le_self M (k ^ 2)
          exact_mod_cast hnat
        have hinv_le : (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
          have hkpos : 0 < (k : ℝ) := by linarith
          have hk1pos : 0 < (k : ℝ) - 1 := by linarith
          rw [div_sub_div _ _ hk1pos.ne' hkpos.ne', one_mul, mul_one, sub_sub_cancel,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        calc (Nat.primeCounting (M / k ^ 2) : ℝ)
            ≤ ((M / k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hpi_le
          _ ≤ (M : ℝ) / (k : ℝ) ^ 2 := hdiv_le
          _ = (M : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) := by ring
          _ ≤ (M : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv_le (by linarith)
      have htele : ∑ k ∈ Finset.Icc (K + 1) (Nat.sqrt (M / 2)),
          (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤ 1 / (K : ℝ) := by
        rcases lt_or_ge (Nat.sqrt (M / 2)) (K + 1) with hlt | hle
        · have hemp : Finset.Icc (K + 1) (Nat.sqrt (M / 2)) = ∅ :=
            Finset.Icc_eq_empty (by omega)
          rw [hemp, Finset.sum_empty]
          positivity
        · rw [sum_telescoping_inv_Icc (K + 1) (Nat.sqrt (M / 2)) (by omega) hle]
          have hlast : 0 ≤ (1 : ℝ) / ((Nat.sqrt (M / 2) : ℝ)) := by positivity
          have hfirst : (1 : ℝ) / (((K + 1 : ℕ) : ℝ) - 1) = 1 / (K : ℝ) := by
            push_cast; ring_nf
          linarith
      have hM_div_K : (M : ℝ) / (K : ℝ) ≤ 8 * (M : ℝ) / Real.log (M : ℝ) := by
        have hKpos : 0 < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
        have hlog_le_K : Real.log (M : ℝ) ≤ 8 * (K : ℝ) := by
          have hM_lt : M < (K + 1) ^ 4 := by
            have h1 : Nat.sqrt M < (K + 1) ^ 2 := by
              simpa [sq] using Nat.lt_succ_sqrt (Nat.sqrt M)
            have h2 : Nat.sqrt M + 1 ≤ (K + 1) ^ 2 := h1
            have h3 : M < (Nat.sqrt M + 1) ^ 2 := by
              simpa [sq] using Nat.lt_succ_sqrt M
            have h4 : (Nat.sqrt M + 1) ^ 2 ≤ ((K + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
            nlinarith
          have hM_lt_real : (M : ℝ) ≤ ((K : ℝ) + 1) ^ 4 := by
            exact_mod_cast hM_lt.le
          have hK_plus_le : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by
            have hK2r : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
            linarith
          have hM_le_2K4 : (M : ℝ) ≤ (2 * (K : ℝ)) ^ 4 := by
            have : ((K : ℝ) + 1) ^ 4 ≤ (2 * (K : ℝ)) ^ 4 := by gcongr
            linarith
          have h1 : Real.log (M : ℝ) ≤ 4 * Real.log (2 * (K : ℝ)) := by
            have hlog_mono := Real.log_le_log (by linarith) hM_le_2K4
            rw [Real.log_pow] at hlog_mono
            simpa using hlog_mono
          have hlog_2K : Real.log (2 * (K : ℝ)) ≤ 2 * (K : ℝ) :=
            Real.log_le_self (by positivity)
          linarith
        calc (M : ℝ) / (K : ℝ) = (M : ℝ) * (1 / (K : ℝ)) := by ring
          _ ≤ (M : ℝ) * (8 / Real.log (M : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            rw [div_le_div_iff₀ hKpos hlogM]
            linarith
          _ = 8 * (M : ℝ) / Real.log (M : ℝ) := by ring
      calc ∑ k ∈ Finset.Icc (K + 1) (Nat.sqrt (M / 2)), (Nat.primeCounting (M / k ^ 2) : ℝ)
          ≤ ∑ k ∈ Finset.Icc (K + 1) (Nat.sqrt (M / 2)),
              (M : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := Finset.sum_le_sum hterm
        _ = (M : ℝ) * ∑ k ∈ Finset.Icc (K + 1) (Nat.sqrt (M / 2)),
              (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ (M : ℝ) * (1 / (K : ℝ)) := mul_le_mul_of_nonneg_left htele (by linarith)
        _ = (M : ℝ) / (K : ℝ) := by ring
        _ ≤ 8 * (M : ℝ) / Real.log (M : ℝ) := hM_div_K
    have hadd : 12 * (M : ℝ) / Real.log (M : ℝ) + 8 * (M : ℝ) / Real.log (M : ℝ) =
        20 * (M : ℝ) / Real.log (M : ℝ) := by ring
    linarith

private lemma exists_nat_mul_lt_log (c : ℝ) : ∃ M : ℕ, 2 ≤ M ∧ c < Real.log (M : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * c)
  refine ⟨2 ^ (N + 1), Nat.one_lt_two_pow (by omega), ?_⟩
  have hcast : ((2 ^ (N + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (N + 1) := by push_cast; rfl
  rw [hcast, Real.log_pow]
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1 : ((N : ℝ) + 1) * (1 / 2) < ((N : ℝ) + 1) * Real.log 2 :=
    mul_lt_mul_of_pos_left hlog2 hN1
  have h2 : c < ((N : ℝ) + 1) * (1 / 2) := by linarith
  push_cast at h1 ⊢
  linarith

/-- For every natural number `n`, there exists a block of `n` consecutive natural numbers none of
which is square-prime. -/
theorem exists_consecutive_not_isSquarePrime (n : ℕ) :
    ∃ a : ℕ, ∀ i : ℕ, i < n → ¬ IsSquarePrime (a + i) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨0, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  by_contra hnone
  push Not at hnone
  have hstep : ∀ a : ℕ, ∃ i : ℕ, i < n ∧ IsSquarePrime (a + i) := hnone
  obtain ⟨M₀, hM₀2, hM₀log⟩ := exists_nat_mul_lt_log (40 * (n : ℝ))
  let M : ℕ := n * (M₀ + 1)
  have hM2 : 2 ≤ M := by
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    calc 2 ≤ M₀ := hM₀2
      _ ≤ 1 * (M₀ + 1) := by omega
      _ ≤ n * (M₀ + 1) := Nat.mul_le_mul_right (M₀ + 1) hn1
  have hM_ge : M₀ + 1 ≤ M := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn0)
  have hlog_ge : 40 * (n : ℝ) < Real.log (M : ℝ) := by
    refine lt_of_lt_of_le hM₀log (Real.log_le_log ?_ ?_)
    · exact_mod_cast (by omega : 0 < M₀)
    · exact_mod_cast (by omega : M₀ ≤ M)
  have hcard : M₀ + 1 ≤ squarePrimeCount M := by
    let f : ℕ → ℕ := fun j ↦ Nat.find (hstep (j * n + 1)) + (j * n + 1)
    have hf_inj : Set.InjOn f (Finset.range (M₀ + 1)) := by
      intro j₁ _ j₂ _ heq
      have hi₁ : Nat.find (hstep (j₁ * n + 1)) < n :=
        (Nat.find_spec (hstep (j₁ * n + 1))).1
      have hi₂ : Nat.find (hstep (j₂ * n + 1)) < n :=
        (Nat.find_spec (hstep (j₂ * n + 1))).1
      have hdiv : (f j₁ - 1) / n = (f j₂ - 1) / n := congrArg (fun t ↦ (t - 1) / n) heq
      have hq₁ : (f j₁ - 1) / n = j₁ := by
        have hmul1 : j₁ * n = n * j₁ := Nat.mul_comm j₁ n
        have heq1 : f j₁ - 1 = Nat.find (hstep (j₁ * n + 1)) + n * j₁ := by
          dsimp [f]; rw [hmul1]
        rw [heq1, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hn0),
          Nat.div_eq_of_lt hi₁, zero_add]
      have hq₂ : (f j₂ - 1) / n = j₂ := by
        have hmul2 : j₂ * n = n * j₂ := Nat.mul_comm j₂ n
        have heq2 : f j₂ - 1 = Nat.find (hstep (j₂ * n + 1)) + n * j₂ := by
          dsimp [f]; rw [hmul2]
        rw [heq2, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hn0),
          Nat.div_eq_of_lt hi₂, zero_add]
      rw [hq₁, hq₂] at hdiv
      exact hdiv
    have hf_sub : (Finset.range (M₀ + 1)).image f ⊆ squarePrimeFinset M := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      have hj_lt : j < M₀ + 1 := Finset.mem_range.mp hj
      have hsp := Nat.find_spec (hstep (j * n + 1))
      rw [squarePrimeFinset, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by dsimp [f]; omega, ?_⟩, ?_⟩
      · calc f j = Nat.find (hstep (j * n + 1)) + (j * n + 1) := rfl
          _ ≤ n + j * n := by omega
          _ = (j + 1) * n := by ring
          _ ≤ (M₀ + 1) * n := Nat.mul_le_mul_right n (by omega)
          _ = M := Nat.mul_comm _ _
      · simpa [f, add_comm] using hsp.2
    calc M₀ + 1 = (Finset.range (M₀ + 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (M₀ + 1)).image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ squarePrimeCount M := Finset.card_le_card hf_sub
  have hsp_lt : (squarePrimeCount M : ℝ) < (M : ℝ) / (2 * (n : ℝ)) := by
    have hbound := squarePrimeCount_le hM2
    have hlog_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hdiv : 20 * (M : ℝ) / Real.log (M : ℝ) < (M : ℝ) / (2 * (n : ℝ)) := by
      rw [div_lt_div_iff₀ hlog_pos (by positivity)]
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      nlinarith
    exact lt_of_le_of_lt hbound hdiv
  have hM_le_card : (M : ℝ) ≤ (n : ℝ) * (squarePrimeCount M : ℝ) := by
    have hnat : M ≤ n * squarePrimeCount M := by
      calc M = n * (M₀ + 1) := rfl
        _ ≤ n * squarePrimeCount M := Nat.mul_le_mul_left n hcard
    exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hcontr : (M : ℝ) < (n : ℝ) * ((M : ℝ) / (2 * (n : ℝ))) :=
    lt_of_le_of_lt hM_le_card (mul_lt_mul_of_pos_left hsp_lt hn_pos)
  have hhalf : (n : ℝ) * ((M : ℝ) / (2 * (n : ℝ))) = (M : ℝ) / 2 := by
    field_simp
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  linarith

end CountingAndGaps

/-! ### Bertrand-Type Property for Square-Prime Numbers -/

section BertrandProperty

/-- For every natural number `n ≥ 5`, there exists a square-prime number strictly between `n`
and `2 * n`. -/
theorem exists_isSquarePrime_between {n : ℕ} (hn : 5 ≤ n) :
    ∃ s : ℕ, n < s ∧ s < 2 * n ∧ IsSquarePrime s := by
  by_cases hn8 : n < 8
  · exact ⟨8, by omega, by omega, isSquarePrime_eight⟩
  · have h8 : 8 ≤ n := not_lt.mp hn8
    set q : ℕ := n / 4
    have hq2 : 2 ≤ q := by omega
    obtain ⟨p, hp, hqp, hp2q⟩ := Nat.exists_prime_lt_and_le_two_mul q (by omega)
    have hp_lt : p < 2 * q := by
      refine lt_of_le_of_ne hp2q ?_
      intro heq
      have hcomp : ¬ Nat.Prime (2 * q) := Nat.not_prime_mul (by decide) (by omega)
      exact hcomp (heq ▸ hp)
    refine ⟨4 * p, by omega, by omega, ?_⟩
    rw [mul_comm]
    exact isSquarePrime_mul_sq hp le_rfl

/-- Sharpness of the `5 ≤ n` threshold in `PaperLib.Nat.exists_isSquarePrime_between`: for
`n ≤ 4`, no square-prime number lies strictly between `n` and `2 * n`. -/
theorem not_exists_isSquarePrime_between_le_four {n : ℕ} (hn : n ≤ 4) :
    ¬ ∃ s : ℕ, n < s ∧ s < 2 * n ∧ IsSquarePrime s := by
  rintro ⟨s, _, hs2, hs⟩
  have h8 := hs.eight_le
  omega

end BertrandProperty

end PaperLib.Nat
