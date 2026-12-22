module

public import PaperLib.NumberTheory.Divisor.CompositeSequence.Basic
public import Mathlib.NumberTheory.FermatPsp
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Euler–Jacobi Pseudoprimes, Primover Numbers, and Overpseudoprimes

This module develops reusable theory for base-$a$ Euler–Jacobi probable primes and pseudoprimes,
primover numbers, and overpseudoprimes (Castillo–García-Pulgarín–Shevelev–Velásquez-Soto, 2012):

1. **Euler–Jacobi probable primes & pseudoprimes (`PaperLib.Nat.EulerJacobiProbablePrime`,
   `PaperLib.Nat.EulerJacobiPsp`)**: an odd integer $n > 1$ coprime to $b$ satisfying
   $b^{(n - 1) / 2} \equiv \left(\frac{b}{n}\right) \pmod n$ (Jacobi symbol). Every odd prime not
   dividing $b$ is an Euler–Jacobi probable prime, and every Euler–Jacobi probable prime
   (respectively pseudoprime) is a Fermat probable prime (`Nat.ProbablePrime`, respectively
   `Nat.FermatPsp`).
2. **Primover numbers & overpseudoprimes (`PaperLib.Nat.IsPrimover`,
   `PaperLib.Nat.Overpseudoprime`)**: an integer $n > 1$ coprime to $a$ such that every divisor
   $d > 1$ of $n$ has the same multiplicative order $\mathrm{ord}_d(a) = \mathrm{ord}_n(a)$
   (equivalently, every prime divisor $q \mid n$ has $\mathrm{ord}_q(a) = \mathrm{ord}_n(a)$). Every
   primover number is a Fermat probable prime, and every odd primover number is an Euler–Jacobi
   probable prime (hence every odd overpseudoprime is both a Fermat pseudoprime and an Euler–Jacobi
   pseudoprime).
3. **Witnesses & separation**: positive overpseudoprime witnesses (`2047 = 23 \cdot 89` base $2$,
   `121 = 11^2` base $3$) and negative separation witnesses (`341 = 11 \cdot 31` base $2$ and
   `91 = 7 \cdot 13` base $3$ are Fermat pseudoprimes that are neither primover nor Euler–Jacobi
   probable primes).

## Main declarations

- `PaperLib.Nat.EulerJacobiProbablePrime`,
  `PaperLib.Nat.eulerJacobiProbablePrime_iff`,
  `PaperLib.Nat.instDecidableEulerJacobiProbablePrime`,
  `PaperLib.Nat.Prime.eulerJacobiProbablePrime`,
  `PaperLib.Nat.EulerJacobiProbablePrime.probablePrime`.
- `PaperLib.Nat.EulerJacobiPsp`,
  `PaperLib.Nat.eulerJacobiPsp_iff`, `PaperLib.Nat.eulerJacobiPsp_iff_isComposite`,
  `PaperLib.Nat.instDecidableEulerJacobiPsp`, `PaperLib.Nat.EulerJacobiPsp.isComposite`,
  `PaperLib.Nat.EulerJacobiPsp.fermatPsp`.
- `PaperLib.Nat.IsPrimover`, `PaperLib.Nat.isPrimover_iff`,
  `PaperLib.Nat.isPrimover_of_prime`,
  `PaperLib.Nat.isPrimover_iff_forall_prime_dvd_orderOf_eq`,
  `PaperLib.Nat.IsPrimover.orderOf_dvd_sub_one`, `PaperLib.Nat.IsPrimover.probablePrime`,
  `PaperLib.Nat.IsPrimover.eulerJacobiProbablePrime`.
- `PaperLib.Nat.Overpseudoprime`,
  `PaperLib.Nat.overpseudoprime_iff`, `PaperLib.Nat.overpseudoprime_iff_isComposite`,
  `PaperLib.Nat.Overpseudoprime.isComposite`, `PaperLib.Nat.Overpseudoprime.fermatPsp`,
  `PaperLib.Nat.Overpseudoprime.eulerJacobiPsp`.
- Concrete witnesses: `PaperLib.Nat.overpseudoprime_2047_two`,
  `PaperLib.Nat.overpseudoprime_121_three`, `PaperLib.Nat.fermatPsp_341_two`,
  `PaperLib.Nat.not_eulerJacobiProbablePrime_341_two`, `PaperLib.Nat.not_isPrimover_341_two`,
  `PaperLib.Nat.fermatPsp_91_three`, `PaperLib.Nat.not_eulerJacobiProbablePrime_91_three`,
  `PaperLib.Nat.not_isPrimover_91_three`.

## References

* Tejas R. Rao, *Effective Primality Test for $p2^n+1$, $p$ prime, $n>1$*, arXiv:1811.06070
  (2018) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Nat

/-! ### 1. Euler–Jacobi Probable Primes and Pseudoprimes -/

section EulerJacobi

/-- An odd natural number `n > 1` is an *Euler–Jacobi probable prime* to base `b` if `b` is
coprime to `n` and `b ^ ((n - 1) / 2) ≡ J(b | n) (mod n)`. -/
@[expose] def EulerJacobiProbablePrime (n b : ℕ) : Prop :=
  Odd n ∧ 1 < n ∧ b.Coprime n ∧ (b : ZMod n) ^ ((n - 1) / 2) = (jacobiSym (b : ℤ) n : ZMod n)

/-- Unfolding characterization of `PaperLib.Nat.EulerJacobiProbablePrime`. -/
@[grind =]
theorem eulerJacobiProbablePrime_iff {n b : ℕ} :
    EulerJacobiProbablePrime n b ↔
      Odd n ∧ 1 < n ∧ b.Coprime n ∧
        (b : ZMod n) ^ ((n - 1) / 2) = (jacobiSym (b : ℤ) n : ZMod n) :=
  Iff.rfl

/-- Decidability of `PaperLib.Nat.EulerJacobiProbablePrime`. -/
instance instDecidableEulerJacobiProbablePrime (n b : ℕ) :
    Decidable (EulerJacobiProbablePrime n b) :=
  decidable_of_iff
    (n % 2 = 1 ∧ 1 < n ∧ b.Coprime n ∧
      (b : ZMod n) ^ ((n - 1) / 2) = (jacobiSym (b : ℤ) n : ZMod n))
    (by simp [eulerJacobiProbablePrime_iff, _root_.Nat.odd_iff])

/-- An `EulerJacobiProbablePrime n b` is odd. -/
theorem EulerJacobiProbablePrime.odd {n b : ℕ} (h : EulerJacobiProbablePrime n b) : Odd n :=
  h.1

/-- An `EulerJacobiProbablePrime n b` is strictly greater than `1`. -/
theorem EulerJacobiProbablePrime.one_lt {n b : ℕ} (h : EulerJacobiProbablePrime n b) : 1 < n :=
  h.2.1

/-- An `EulerJacobiProbablePrime n b` is coprime to `b`. -/
theorem EulerJacobiProbablePrime.coprime {n b : ℕ} (h : EulerJacobiProbablePrime n b) :
    b.Coprime n :=
  h.2.2.1

/-- Euler–Jacobi congruence for `EulerJacobiProbablePrime n b`. -/
theorem EulerJacobiProbablePrime.pow_eq {n b : ℕ} (h : EulerJacobiProbablePrime n b) :
    (b : ZMod n) ^ ((n - 1) / 2) = (jacobiSym (b : ℤ) n : ZMod n) :=
  h.2.2.2

/-- Every odd prime `p` coprime to `b` is an Euler–Jacobi probable prime to base `b`. -/
theorem Prime.eulerJacobiProbablePrime {p b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hcp : b.Coprime p) : EulerJacobiProbablePrime p b := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  refine ⟨hodd, hp.one_lt, hcp, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hdiv : (p - 1) / 2 = p / 2 := by
    have hm := _root_.Nat.odd_iff.mp hodd
    omega
  rw [hdiv, ← jacobiSym.legendreSym.to_jacobiSym p (b : ℤ), legendreSym.eq_pow, Int.cast_natCast]

/-- Every Euler–Jacobi probable prime to base `b` is a Fermat probable prime to base `b`. -/
theorem EulerJacobiProbablePrime.probablePrime {n b : ℕ}
    (h : EulerJacobiProbablePrime n b) : _root_.Nat.ProbablePrime n b := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    have h1 := _root_.Nat.coprime_zero_left n |>.mp h.coprime
    have hlt := h.one_lt
    omega
  rw [_root_.Nat.probablePrime_iff_zmod_one n hb0]
  have hodd := _root_.Nat.odd_iff.mp h.odd
  have hne : n - 1 = 2 * ((n - 1) / 2) := by omega
  have hgcd : _root_.Int.gcd (b : ℤ) n = 1 := by
    simpa [_root_.Int.gcd_natCast_natCast] using h.coprime
  calc
    (b : ZMod n) ^ (n - 1) = ((b : ZMod n) ^ ((n - 1) / 2)) ^ 2 := by
      conv_lhs => rw [hne]
      rw [pow_mul']
    _ = ((jacobiSym (b : ℤ) n : ZMod n)) ^ 2 := by rw [h.pow_eq]
    _ = ((jacobiSym (b : ℤ) n ^ 2 : ℤ) : ZMod n) := by push_cast; rfl
    _ = 1 := by rw [jacobiSym.sq_one hgcd, Int.cast_one]

/-- A natural number `n` is an *Euler–Jacobi pseudoprime* to base `b` if it is a composite
Euler–Jacobi probable prime to base `b`. -/
@[expose] def EulerJacobiPsp (n b : ℕ) : Prop :=
  EulerJacobiProbablePrime n b ∧ ¬ n.Prime

/-- Unfolding characterization of `PaperLib.Nat.EulerJacobiPsp`. -/
@[grind =]
theorem eulerJacobiPsp_iff {n b : ℕ} :
    EulerJacobiPsp n b ↔ EulerJacobiProbablePrime n b ∧ ¬ n.Prime :=
  Iff.rfl

/-- Characterization of `PaperLib.Nat.EulerJacobiPsp` via `PaperLib.Nat.IsComposite`. -/
theorem eulerJacobiPsp_iff_isComposite {n b : ℕ} :
    EulerJacobiPsp n b ↔ EulerJacobiProbablePrime n b ∧ IsComposite n := by
  refine ⟨fun h ↦ ⟨h.1, h.1.one_lt, h.2⟩, fun h ↦ ⟨h.1, h.2.not_prime⟩⟩

/-- Decidability of `PaperLib.Nat.EulerJacobiPsp`. -/
instance instDecidableEulerJacobiPsp (n b : ℕ) : Decidable (EulerJacobiPsp n b) :=
  decidable_of_iff (EulerJacobiProbablePrime n b ∧ ¬ n.Prime) eulerJacobiPsp_iff.symm

/-- The underlying Euler–Jacobi probable prime witness of an `EulerJacobiPsp`. -/
theorem EulerJacobiPsp.eulerJacobiProbablePrime {n b : ℕ} (h : EulerJacobiPsp n b) :
    EulerJacobiProbablePrime n b :=
  h.1

/-- Every Euler–Jacobi pseudoprime fails to be prime. -/
theorem EulerJacobiPsp.not_prime {n b : ℕ} (h : EulerJacobiPsp n b) : ¬ n.Prime :=
  h.2

/-- Every Euler–Jacobi pseudoprime is composite (`PaperLib.Nat.IsComposite`). -/
theorem EulerJacobiPsp.isComposite {n b : ℕ} (h : EulerJacobiPsp n b) : IsComposite n :=
  ⟨h.1.one_lt, h.2⟩

/-- Every Euler–Jacobi pseudoprime to base `b` is a Fermat pseudoprime to base `b`. -/
theorem EulerJacobiPsp.fermatPsp {n b : ℕ} (h : EulerJacobiPsp n b) : _root_.Nat.FermatPsp n b :=
  ⟨h.1.probablePrime, h.2, h.1.one_lt⟩

end EulerJacobi

/-! ### 2. Primover Numbers and Overpseudoprimes -/

section Primover

private lemma orderOf_zmod_dvd_of_dvd {a m n : ℕ} (hmn : m ∣ n) :
    orderOf (a : ZMod m) ∣ orderOf (a : ZMod n) := by
  have h := congrArg (ZMod.castHom hmn (ZMod m)) (pow_orderOf_eq_one (a : ZMod n))
  rw [map_pow, map_natCast, map_one] at h
  exact orderOf_dvd_of_pow_eq_one h

private lemma orderOf_zmod_pos {n a : ℕ} (hn : 1 < n) (hcp : a.Coprime n) :
    0 < orderOf (a : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  rw [← ZMod.coe_unitOfCoprime a hcp, orderOf_units]
  exact orderOf_pos (ZMod.unitOfCoprime a hcp)

private lemma orderOf_zmod_dvd_sub_one_of_prime {q a : ℕ} (hq : q.Prime) (hcp : a.Coprime q) :
    orderOf (a : ZMod q) ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  refine ZMod.orderOf_dvd_card_sub_one ?_
  intro h0
  have hqdvd : q ∣ a := (ZMod.natCast_eq_zero_iff a q).mp h0
  have hq1 : q ∣ 1 := _root_.Nat.dvd_gcd hqdvd (dvd_refl q) |>.trans (by rw [hcp.gcd_eq_one])
  exact hq.not_dvd_one hq1

/-- A natural number `n > 1` coprime to `a` is *primover* to base `a` if every divisor `d > 1` of
`n` satisfies `orderOf (a : ZMod d) = orderOf (a : ZMod n)`. -/
@[expose] def IsPrimover (n a : ℕ) : Prop :=
  1 < n ∧ a.Coprime n ∧ ∀ d : ℕ, d ∣ n → 1 < d → orderOf (a : ZMod d) = orderOf (a : ZMod n)

/-- Unfolding characterization of `PaperLib.Nat.IsPrimover`. -/
@[grind =]
theorem isPrimover_iff {n a : ℕ} :
    IsPrimover n a ↔
      1 < n ∧ a.Coprime n ∧
        ∀ d : ℕ, d ∣ n → 1 < d → orderOf (a : ZMod d) = orderOf (a : ZMod n) :=
  Iff.rfl

/-- Any primover number is strictly greater than `1`. -/
theorem IsPrimover.one_lt {n a : ℕ} (h : IsPrimover n a) : 1 < n :=
  h.1

/-- Any primover number to base `a` is coprime to `a`. -/
theorem IsPrimover.coprime {n a : ℕ} (h : IsPrimover n a) : a.Coprime n :=
  h.2.1

/-- Every divisor `d > 1` of a primover number `n` shares the multiplicative order of `a` mod
`n`. -/
theorem IsPrimover.orderOf_eq {n a d : ℕ} (h : IsPrimover n a) (hd : d ∣ n) (hd1 : 1 < d) :
    orderOf (a : ZMod d) = orderOf (a : ZMod n) :=
  h.2.2 d hd hd1

/-- Every prime `p` coprime to `a` is primover to base `a`. -/
theorem isPrimover_of_prime {p a : ℕ} (hp : p.Prime) (hcp : a.Coprime p) : IsPrimover p a := by
  refine ⟨hp.one_lt, hcp, fun d hd hd1 ↦ ?_⟩
  rcases hp.eq_one_or_self_of_dvd d hd with rfl | rfl
  · omega
  · rfl

/-- A natural number `n > 1` coprime to `a` is primover to base `a` if and only if every prime
divisor `q ∣ n` satisfies `orderOf (a : ZMod q) = orderOf (a : ZMod n)`. -/
theorem isPrimover_iff_forall_prime_dvd_orderOf_eq {n a : ℕ} :
    IsPrimover n a ↔
      1 < n ∧ a.Coprime n ∧
        ∀ q : ℕ, q.Prime → q ∣ n → orderOf (a : ZMod q) = orderOf (a : ZMod n) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun q hq hqn ↦ h.2.2 q hqn hq.one_lt⟩, ?_⟩
  rintro ⟨hn, hcp, hprimes⟩
  refine ⟨hn, hcp, fun d hd hd1 ↦ ?_⟩
  let q := d.minFac
  have hq : q.Prime := _root_.Nat.minFac_prime hd1.ne'
  have hqd : q ∣ d := _root_.Nat.minFac_dvd d
  have hqn : q ∣ n := hqd.trans hd
  have h1 : orderOf (a : ZMod q) ∣ orderOf (a : ZMod d) := orderOf_zmod_dvd_of_dvd hqd
  have h2 : orderOf (a : ZMod d) ∣ orderOf (a : ZMod n) := orderOf_zmod_dvd_of_dvd hd
  rw [hprimes q hq hqn] at h1
  exact _root_.Nat.dvd_antisymm h2 h1

/-- If `n` is primover to base `a`, then `orderOf (a : ZMod n) ∣ n - 1`. -/
theorem IsPrimover.orderOf_dvd_sub_one {n a : ℕ} (h : IsPrimover n a) :
    orderOf (a : ZMod n) ∣ n - 1 := by
  let k := orderOf (a : ZMod n)
  have hk_pos : 0 < k := orderOf_zmod_pos h.one_lt h.coprime
  rcases eq_or_ne k 1 with hk1 | hk_ne1
  · change k ∣ n - 1
    rw [hk1]
    exact one_dvd (n - 1)
  have _hk_gt1 : 1 < k := by omega
  have : NeZero k := ⟨hk_pos.ne'⟩
  have hcast_prod :
      (n : ZMod k) = (n.primeFactorsList.map (_root_.Nat.cast : ℕ → ZMod k)).prod := by
    conv_lhs => rw [← _root_.Nat.prod_primeFactorsList (by have := h.one_lt; omega : n ≠ 0)]
    rw [_root_.Nat.cast_list_prod]
  have hmem_one : ∀ x ∈ n.primeFactorsList.map (_root_.Nat.cast : ℕ → ZMod k), x = 1 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨q, hqm, rfl⟩
    have hq : q.Prime := _root_.Nat.prime_of_mem_primeFactorsList hqm
    have hqn : q ∣ n := _root_.Nat.dvd_of_mem_primeFactorsList hqm
    have hcpq : a.Coprime q := h.coprime.coprime_dvd_right hqn
    have hkdvd : k ∣ q - 1 := by
      dsimp only [k]
      rw [← h.orderOf_eq hqn hq.one_lt]
      exact orderOf_zmod_dvd_sub_one_of_prime hq hcpq
    obtain ⟨t, ht⟩ := hkdvd
    have hq_eq : q = 1 + k * t := by have := hq.one_lt; omega
    rw [hq_eq]
    simp [_root_.Nat.cast_add, _root_.Nat.cast_mul]
  have hn_zmod : (n : ZMod k) = 1 := by
    rw [hcast_prod, List.prod_eq_one hmem_one]
  have hmod : n ≡ 1 [MOD k] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa using hn_zmod
  have hsub : k ∣ n - 1 := (_root_.Nat.modEq_iff_dvd' (by have := h.one_lt; omega)).mp hmod.symm
  exact hsub

/-- Every primover number to base `a` is a Fermat probable prime to base `a`. -/
theorem IsPrimover.probablePrime {n a : ℕ} (h : IsPrimover n a) :
    _root_.Nat.ProbablePrime n a := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    have h1 := _root_.Nat.coprime_zero_left n |>.mp h.coprime
    have hlt := h.one_lt
    omega
  rw [_root_.Nat.probablePrime_iff_zmod_one n ha0]
  exact orderOf_dvd_iff_pow_eq_one.mp h.orderOf_dvd_sub_one

private lemma isPrimover_half_pow_eq_neg_one {n a m : ℕ} (hn_odd : Odd n)
    (h : IsPrimover n a) (hm_pos : 0 < m) (hk : orderOf (a : ZMod n) = 2 * m) :
    (a : ZMod n) ^ m = -1 := by
  have ha0 : 0 < a := by
    rcases _root_.Nat.eq_zero_or_pos a with rfl | hpos
    · have h1 := _root_.Nat.coprime_zero_left n |>.mp h.coprime
      have hlt := h.one_lt
      omega
    · exact hpos
  have h1_le_pow : 1 ≤ a ^ m := _root_.Nat.one_le_pow m a ha0
  have hdvd_pow : n ∣ a ^ (2 * m) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, _root_.Nat.cast_sub (_root_.Nat.one_le_pow (2 * m) a ha0),
      _root_.Nat.cast_pow, _root_.Nat.cast_one, sub_eq_zero, ← hk]
    exact pow_orderOf_eq_one (a : ZMod n)
  have hsq_eq : (a ^ m - 1) * (a ^ m + 1) = a ^ (2 * m) - 1 := by
    calc
      (a ^ m - 1) * (a ^ m + 1) = (a ^ m) ^ 2 - 1 ^ 2 := by
        rw [mul_comm, ← _root_.Nat.sq_sub_sq]
      _ = a ^ (2 * m) - 1 := by rw [one_pow, ← pow_mul, mul_comm m 2]
  have hdvd_mul : n ∣ (a ^ m - 1) * (a ^ m + 1) := by
    rw [hsq_eq]
    exact hdvd_pow
  have hcop : n.Coprime (a ^ m - 1) := by
    refine _root_.Nat.coprime_of_dvd fun q hq hqn hq_sub ↦ ?_
    have : Fact q.Prime := ⟨hq⟩
    have hq_odd : q ≠ 2 := hn_odd.ne_two_of_dvd_nat hqn
    have hord_q : orderOf (a : ZMod q) = 2 * m := by
      rw [h.orderOf_eq hqn hq.one_lt, hk]
    have hq_one : (a : ZMod q) ^ m = 1 := by
      rw [← ZMod.natCast_eq_zero_iff, _root_.Nat.cast_sub h1_le_pow, _root_.Nat.cast_pow,
        _root_.Nat.cast_one, sub_eq_zero] at hq_sub
      exact hq_sub
    have hord_dvd_m : orderOf (a : ZMod q) ∣ m := orderOf_dvd_of_pow_eq_one hq_one
    rw [hord_q] at hord_dvd_m
    have hle := _root_.Nat.le_of_dvd hm_pos hord_dvd_m
    omega
  have hdvd_add : n ∣ a ^ m + 1 := hcop.dvd_of_dvd_mul_left hdvd_mul
  rw [eq_neg_iff_add_eq_zero]
  exact_mod_cast (ZMod.natCast_eq_zero_iff (a ^ m + 1) n).mpr hdvd_add

private lemma zmod_two_mul_prod_one_add_mul {k : ℕ} (hk_even : Even k)
    (l : List ℕ) :
    ((l.map fun t ↦ 1 + k * t).prod : ZMod (2 * k)) =
      1 + (k : ZMod (2 * k)) * (l.sum : ZMod (2 * k)) := by
  have hk_sq : (k : ZMod (2 * k)) * (k : ZMod (2 * k)) = 0 := by
    obtain ⟨m, rfl⟩ := hk_even
    rw [← _root_.Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    refine ⟨m, ?_⟩
    ring
  induction l with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, _root_.Nat.cast_add,
      _root_.Nat.cast_mul, _root_.Nat.cast_one]
    rw [ih]
    calc
      (1 + (k : ZMod (2 * k)) * (t : ZMod (2 * k))) *
          (1 + (k : ZMod (2 * k)) * (ts.sum : ZMod (2 * k)))
        = 1 + (k : ZMod (2 * k)) * ((t : ZMod (2 * k)) + (ts.sum : ZMod (2 * k))) +
            ((k : ZMod (2 * k)) * (k : ZMod (2 * k))) *
              ((t : ZMod (2 * k)) * (ts.sum : ZMod (2 * k))) := by ring
      _ = 1 + (k : ZMod (2 * k)) * ((t : ZMod (2 * k)) + (ts.sum : ZMod (2 * k))) := by
        rw [hk_sq, zero_mul, add_zero]

/-- Every odd primover number to base `a` is an Euler–Jacobi probable prime to base `a`
(Castillo–García-Pulgarín–Shevelev–Velásquez-Soto / Shevelev). -/
theorem IsPrimover.eulerJacobiProbablePrime {n a : ℕ} (h : IsPrimover n a) (hn_odd : Odd n) :
    EulerJacobiProbablePrime n a := by
  refine ⟨hn_odd, h.one_lt, h.coprime, ?_⟩
  let k := orderOf (a : ZMod n)
  have hk_pos : 0 < k := orderOf_zmod_pos h.one_lt h.coprime
  have hn_ne0 : n ≠ 0 := by have := h.one_lt; omega
  have hjac_prod :
      jacobiSym (a : ℤ) n = (n.primeFactorsList.map fun q ↦ jacobiSym (a : ℤ) q).prod := by
    conv_lhs => rw [← _root_.Nat.prod_primeFactorsList hn_ne0]
    exact jacobiSym.list_prod_right fun q hqm ↦
      (_root_.Nat.pos_of_mem_primeFactorsList hqm).ne'
  rcases _root_.Nat.even_or_odd k with hk_even | hk_odd
  · obtain ⟨m, hm_eq⟩ := hk_even
    have hk_eq : k = 2 * m := by omega
    have hm_pos : 0 < m := by omega
    have hpow_m : (a : ZMod n) ^ m = -1 :=
      isPrimover_half_pow_eq_neg_one hn_odd h hm_pos hk_eq
    let t : ℕ → ℕ := fun q ↦ (q - 1) / k
    have hq_eq : ∀ q ∈ n.primeFactorsList, q = 1 + k * t q := by
      intro q hqm
      have hq : q.Prime := _root_.Nat.prime_of_mem_primeFactorsList hqm
      have hqn : q ∣ n := _root_.Nat.dvd_of_mem_primeFactorsList hqm
      have hcpq : a.Coprime q := h.coprime.coprime_dvd_right hqn
      have hkdvd : k ∣ q - 1 := by
        dsimp only [k]
        rw [← h.orderOf_eq hqn hq.one_lt]
        exact orderOf_zmod_dvd_sub_one_of_prime hq hcpq
      have hq1 : 1 ≤ q := hq.one_lt.le
      have hmul : k * t q = q - 1 := _root_.Nat.mul_div_cancel' hkdvd
      omega
    have hjac_q : ∀ q ∈ n.primeFactorsList, jacobiSym (a : ℤ) q = (-1 : ℤ) ^ (t q) := by
      intro q hqm
      have hq : q.Prime := _root_.Nat.prime_of_mem_primeFactorsList hqm
      have hqn : q ∣ n := _root_.Nat.dvd_of_mem_primeFactorsList hqm
      have hq_odd : q ≠ 2 := hn_odd.ne_two_of_dvd_nat hqn
      have hqt := hq_eq q hqm
      have : Fact q.Prime := ⟨hq⟩
      have hcpq : a.Coprime q := h.coprime.coprime_dvd_right hqn
      have hq_ord_dvd : orderOf (a : ZMod q) ∣ k := by
        dsimp only [k]
        rw [h.orderOf_eq hqn hq.one_lt]
      have ha_pow_k : (a : ZMod q) ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp hq_ord_dvd
      have ha_pow_m_sq : ((a : ZMod q) ^ m) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, ← hk_eq, ha_pow_k]
      have ha_pow_m_ne : (a : ZMod q) ^ m ≠ 1 := by
        intro h1
        have hdvd_m : orderOf (a : ZMod q) ∣ m := orderOf_dvd_of_pow_eq_one h1
        rw [h.orderOf_eq hqn hq.one_lt] at hdvd_m
        change k ∣ m at hdvd_m
        rw [hk_eq] at hdvd_m
        have := _root_.Nat.le_of_dvd hm_pos hdvd_m
        omega
      have ha_pow_m : (a : ZMod q) ^ m = -1 :=
        (sq_eq_one_iff.mp ha_pow_m_sq).resolve_left ha_pow_m_ne
      have hq_div : q / 2 = m * t q := by
        have hqt' : q = 1 + 2 * (m * t q) := by
          calc q = 1 + k * t q := hqt
            _ = 1 + (2 * m) * t q := by rw [hk_eq]
            _ = 1 + 2 * (m * t q) := by ring
        omega
      have hzmod : (jacobiSym (a : ℤ) q : ZMod q) = (-1 : ZMod q) ^ (t q) := by
        rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow, Int.cast_natCast,
          hq_div, pow_mul, ha_pow_m]
      rcases jacobiSym.eq_one_or_neg_one (a := (a : ℤ)) (b := q)
          (by simpa [_root_.Int.gcd_natCast_natCast] using hcpq) with hj | hj
      · rw [hj]
        rcases neg_one_pow_eq_or ℤ (t q) with ht | ht
        · exact ht.symm
        · exfalso
          have htq : (-1 : ZMod q) ^ (t q) = -1 := by
            have := congrArg (Int.cast : ℤ → ZMod q) ht
            simpa using this
          rw [hj, htq] at hzmod
          have h2z : ((2 : ℕ) : ZMod q) = 0 := by
            have : (1 : ZMod q) + 1 = 0 := by
              calc (1 : ZMod q) + 1 = 1 + (-1) := by rw [← hzmod]; simp
                _ = 0 := add_neg_cancel 1
            simpa [_root_.Nat.cast_ofNat, one_add_one_eq_two] using this
          exact hq_odd ((_root_.Nat.prime_dvd_prime_iff_eq hq _root_.Nat.prime_two).mp
            ((ZMod.natCast_eq_zero_iff 2 q).mp h2z))
      · rw [hj]
        rcases neg_one_pow_eq_or ℤ (t q) with ht | ht
        · exfalso
          have htq : (-1 : ZMod q) ^ (t q) = 1 := by
            have := congrArg (Int.cast : ℤ → ZMod q) ht
            simpa using this
          rw [hj, htq] at hzmod
          have h2z : ((2 : ℕ) : ZMod q) = 0 := by
            have : (1 : ZMod q) + 1 = 0 := by
              calc (1 : ZMod q) + 1 = 1 - (-1 : ZMod q) := by ring
                _ = 1 - 1 := by rw [show (-1 : ZMod q) = 1 by simpa using hzmod]
                _ = 0 := sub_self 1
            simpa [_root_.Nat.cast_ofNat, one_add_one_eq_two] using this
          exact hq_odd ((_root_.Nat.prime_dvd_prime_iff_eq hq _root_.Nat.prime_two).mp
            ((ZMod.natCast_eq_zero_iff 2 q).mp h2z))
        · exact ht.symm
    let S := (n.primeFactorsList.map t).sum
    have hjac_eq : jacobiSym (a : ℤ) n = (-1 : ℤ) ^ S := by
      rw [hjac_prod]
      have hmap : n.primeFactorsList.map (fun q ↦ jacobiSym (a : ℤ) q) =
          n.primeFactorsList.map (fun q ↦ (-1 : ℤ) ^ (t q)) :=
        List.map_congr_left fun q hqm ↦ hjac_q q hqm
      rw [hmap]
      change (List.map (fun q ↦ (-1 : ℤ) ^ (t q)) n.primeFactorsList).prod =
        (-1 : ℤ) ^ (n.primeFactorsList.map t).sum
      induction n.primeFactorsList with
      | nil => simp
      | cons q qs ih => simp [List.map_cons, List.prod_cons, List.sum_cons, pow_add, ih]
    have hn_prod_eq : n = (n.primeFactorsList.map fun q ↦ 1 + k * t q).prod := by
      conv_lhs => rw [← _root_.Nat.prod_primeFactorsList hn_ne0, ← List.map_id n.primeFactorsList]
      exact congrArg List.prod (List.map_congr_left hq_eq)
    have h2k_eq : (n : ZMod (2 * k)) = 1 + (k : ZMod (2 * k)) * (S : ZMod (2 * k)) := by
      have h1 := zmod_two_mul_prod_one_add_mul ⟨m, by omega⟩ (n.primeFactorsList.map t)
      rw [List.map_map] at h1
      have h2 : (List.map ((fun t ↦ 1 + k * t) ∘ t) n.primeFactorsList).prod = n := by
        simpa [Function.comp_def] using hn_prod_eq.symm
      rw [h2] at h1
      exact h1
    have hn_ge1 : 1 ≤ n := h.one_lt.le
    rcases _root_.Nat.even_or_odd S with hS_even | hS_odd
    · obtain ⟨u, hu⟩ := hS_even
      have hS2 : S = 2 * u := by omega
      have h2k_dvd_n1 : 2 * k ∣ n - 1 := by
        have h1 : (n : ℤ) ≡ (1 + (k : ℤ) * (2 * (u : ℤ))) [ZMOD ((2 * k : ℕ) : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]
          simpa [hS2, _root_.Nat.cast_add, _root_.Nat.cast_mul, _root_.Nat.cast_ofNat,
            _root_.Nat.cast_one] using h2k_eq
        have hd : (2 * k : ℤ) ∣ (n : ℤ) - 1 - 2 * k * u := by
          have := _root_.Int.modEq_iff_dvd.mp h1.symm
          push_cast at this
          convert this using 1
          ring
        have hd2 : (2 * k : ℤ) ∣ (n : ℤ) - 1 := by
          have hmul : (2 * k : ℤ) ∣ (2 * k : ℤ) * u := dvd_mul_right _ _
          have := dvd_add hd hmul
          convert this using 1
          ring
        zify [hn_ge1]
        exact hd2
      have hk_dvd_half : k ∣ (n - 1) / 2 := by
        obtain ⟨v, hv⟩ := h2k_dvd_n1
        refine ⟨v, ?_⟩
        rw [hv, mul_assoc, _root_.Nat.mul_div_right _ (by omega)]
      have ha_lhs : (a : ZMod n) ^ ((n - 1) / 2) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp hk_dvd_half
      rw [ha_lhs, hjac_eq, hS2, pow_mul, neg_one_sq, one_pow, Int.cast_one]
    · obtain ⟨u, hu⟩ := hS_odd
      have hS2 : S = 2 * u + 1 := by omega
      have hmod_z : ((n : ℤ) - 1 : ℤ) ≡ (k : ℤ) [ZMOD ((2 * k : ℕ) : ℤ)] := by
        have h1 : (n : ℤ) ≡ (1 + (k : ℤ) * (2 * (u : ℤ) + 1)) [ZMOD ((2 * k : ℕ) : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]
          simpa [hS2, _root_.Nat.cast_add, _root_.Nat.cast_mul, _root_.Nat.cast_ofNat,
            _root_.Nat.cast_one] using h2k_eq
        rw [_root_.Int.modEq_iff_dvd] at h1 ⊢
        obtain ⟨v, hv⟩ := h1
        push_cast at hv ⊢
        refine ⟨v - u, ?_⟩
        linarith
      obtain ⟨v, hv⟩ := _root_.Int.modEq_iff_dvd.mp hmod_z.symm
      push_cast at hv
      have hv_nn : 0 ≤ v := by
        have _hn_pos : (0 : ℤ) ≤ (n : ℤ) - 1 := by omega
        nlinarith
      have hhalf_eq : (n - 1) / 2 = k * v.toNat + m := by
        have h1 : (n : ℤ) - 1 = k + 2 * (k : ℤ) * v := by linarith
        have h2 : ((n - 1 : ℕ) : ℤ) = 2 * ((m : ℤ) + (k : ℤ) * v) := by
          rw [_root_.Nat.cast_sub hn_ge1, _root_.Nat.cast_one, h1, hk_eq]
          push_cast
          ring
        have h3 : (n - 1 : ℕ) = 2 * (k * v.toNat + m) := by
          have hv' : (v.toNat : ℤ) = v := _root_.Int.toNat_of_nonneg hv_nn
          zify
          rw [hv', h2]
          ring
        omega
      have ha_lhs : (a : ZMod n) ^ ((n - 1) / 2) = -1 := by
        rw [hhalf_eq, pow_add, pow_mul, pow_orderOf_eq_one (a : ZMod n), one_pow, one_mul, hpow_m]
      rw [ha_lhs, hjac_eq, hS2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one,
        Int.cast_neg, Int.cast_one]
  · have hodd_n1 : Even (n - 1) := by
      obtain ⟨r, hr⟩ := hn_odd
      exact ⟨r, by omega⟩
    have hk_dvd_half : k ∣ (n - 1) / 2 := by
      have hkd : k ∣ 2 * ((n - 1) / 2) := by
        have h2 : 2 * ((n - 1) / 2) = n - 1 := by
          obtain ⟨r, hr⟩ := hodd_n1
          omega
        rw [h2]
        exact h.orderOf_dvd_sub_one
      exact (_root_.Nat.coprime_comm.mp hk_odd.coprime_two_left).dvd_of_dvd_mul_left hkd
    have ha_lhs : (a : ZMod n) ^ ((n - 1) / 2) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hk_dvd_half
    have hjac_q : ∀ q ∈ n.primeFactorsList, jacobiSym (a : ℤ) q = 1 := by
      intro q hqm
      have hq : q.Prime := _root_.Nat.prime_of_mem_primeFactorsList hqm
      have hqn : q ∣ n := _root_.Nat.dvd_of_mem_primeFactorsList hqm
      have hq_odd : q ≠ 2 := hn_odd.ne_two_of_dvd_nat hqn
      have hcpq : a.Coprime q := h.coprime.coprime_dvd_right hqn
      have hkdvd : k ∣ q - 1 := by
        dsimp only [k]
        rw [← h.orderOf_eq hqn hq.one_lt]
        exact orderOf_zmod_dvd_sub_one_of_prime hq hcpq
      have hq_even : Even (q - 1) := by
        obtain ⟨r, hr⟩ := hq.odd_of_ne_two hq_odd
        exact ⟨r, by omega⟩
      have hk_dvd_qhalf : k ∣ q / 2 := by
        have hq2 : 2 * (q / 2) = q - 1 := by
          obtain ⟨r, hr⟩ := hq_even
          omega
        have hkd2 : k ∣ 2 * (q / 2) := hq2 ▸ hkdvd
        exact (_root_.Nat.coprime_comm.mp hk_odd.coprime_two_left).dvd_of_dvd_mul_left hkd2
      have ha_q_pow : (a : ZMod q) ^ (q / 2) = 1 := by
        have hord_dvd : orderOf (a : ZMod q) ∣ q / 2 := by
          rw [h.orderOf_eq hqn hq.one_lt]
          exact hk_dvd_qhalf
        exact orderOf_dvd_iff_pow_eq_one.mp hord_dvd
      have : Fact q.Prime := ⟨hq⟩
      have hzmod : (jacobiSym (a : ℤ) q : ZMod q) = 1 := by
        rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow, Int.cast_natCast, ha_q_pow]
      rcases jacobiSym.eq_one_or_neg_one (a := (a : ℤ)) (b := q)
          (by simpa [_root_.Int.gcd_natCast_natCast] using hcpq) with hj | hj
      · exact hj
      · exfalso
        rw [hj] at hzmod
        have h2z : ((2 : ℕ) : ZMod q) = 0 := by
          have : (1 : ZMod q) + 1 = 0 := by
            calc (1 : ZMod q) + 1 = 1 - (-1 : ZMod q) := by ring
              _ = 1 - 1 := by rw [show (-1 : ZMod q) = 1 by simpa using hzmod]
              _ = 0 := sub_self 1
          simpa [_root_.Nat.cast_ofNat, one_add_one_eq_two] using this
        exact hq_odd ((_root_.Nat.prime_dvd_prime_iff_eq hq _root_.Nat.prime_two).mp
          ((ZMod.natCast_eq_zero_iff 2 q).mp h2z))
    have hjac_eq : jacobiSym (a : ℤ) n = 1 := by
      rw [hjac_prod]
      exact List.prod_eq_one fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨q, hqm, rfl⟩
        exact hjac_q q hqm
    rw [ha_lhs, hjac_eq, Int.cast_one]

/-- A natural number `n` is an *overpseudoprime* to base `a` if it is a composite primover
number to base `a`. -/
@[expose] def Overpseudoprime (n a : ℕ) : Prop :=
  IsPrimover n a ∧ ¬ n.Prime

/-- Unfolding characterization of `PaperLib.Nat.Overpseudoprime`. -/
@[grind =]
theorem overpseudoprime_iff {n a : ℕ} :
    Overpseudoprime n a ↔ IsPrimover n a ∧ ¬ n.Prime :=
  Iff.rfl

/-- Characterization of `PaperLib.Nat.Overpseudoprime` via `PaperLib.Nat.IsComposite`. -/
theorem overpseudoprime_iff_isComposite {n a : ℕ} :
    Overpseudoprime n a ↔ IsPrimover n a ∧ IsComposite n :=
  ⟨fun h ↦ ⟨h.1, h.1.one_lt, h.2⟩, fun h ↦ ⟨h.1, h.2.not_prime⟩⟩

/-- The underlying primover witness of an `Overpseudoprime`. -/
theorem Overpseudoprime.isPrimover {n a : ℕ} (h : Overpseudoprime n a) : IsPrimover n a :=
  h.1

/-- Every overpseudoprime fails to be prime. -/
theorem Overpseudoprime.not_prime {n a : ℕ} (h : Overpseudoprime n a) : ¬ n.Prime :=
  h.2

/-- Every overpseudoprime is composite (`PaperLib.Nat.IsComposite`). -/
theorem Overpseudoprime.isComposite {n a : ℕ} (h : Overpseudoprime n a) : IsComposite n :=
  ⟨h.1.one_lt, h.2⟩

/-- Every overpseudoprime to base `a` is a Fermat pseudoprime to base `a`. -/
theorem Overpseudoprime.fermatPsp {n a : ℕ} (h : Overpseudoprime n a) : _root_.Nat.FermatPsp n a :=
  ⟨h.1.probablePrime, h.2, h.1.one_lt⟩

/-- Every odd overpseudoprime to base `a` is an Euler–Jacobi pseudoprime to base `a`. -/
theorem Overpseudoprime.eulerJacobiPsp {n a : ℕ} (h : Overpseudoprime n a) (hn : Odd n) :
    EulerJacobiPsp n a :=
  ⟨h.1.eulerJacobiProbablePrime hn, h.2⟩

end Primover

/-! ### 3. Witnesses and Separation Counterexamples -/

section Witnesses

private lemma orderOf_two_zmod_prime_23 : orderOf (2 : ZMod 23) = 11 := by
  have : Fact (_root_.Nat.Prime 11) := ⟨by norm_num⟩
  exact orderOf_eq_prime (p := 11) (by decide) (by decide)

private lemma orderOf_two_zmod_prime_89 : orderOf (2 : ZMod 89) = 11 := by
  have : Fact (_root_.Nat.Prime 11) := ⟨by norm_num⟩
  exact orderOf_eq_prime (p := 11) (by decide) (by decide)

/-- Positive overpseudoprime witness: $2047 = 23 \cdot 89$ is an overpseudoprime to base $2$
(every prime factor has multiplicative order $11$ of $2$). -/
theorem overpseudoprime_2047_two : Overpseudoprime 2047 2 := by
  have h23 : _root_.Nat.Prime 23 := by norm_num
  have h89 : _root_.Nat.Prime 89 := by norm_num
  have hfac : (2047 : ℕ) = 23 * 89 := by norm_num
  have hpow2047 : (2 : ZMod 2047) ^ 11 = 1 := by
    rw [show (2 : ZMod 2047) = ((2 : ℕ) : ZMod 2047) by rfl, ← _root_.Nat.cast_pow,
      ← sub_eq_zero, ← _root_.Nat.cast_one, ← _root_.Nat.cast_sub (by norm_num),
      ZMod.natCast_eq_zero_iff]
    norm_num
  have hne1_2047 : (2 : ZMod 2047) ≠ 1 := by
    intro h
    have hd : 2047 ∣ 2 - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, _root_.Nat.cast_sub (by norm_num), _root_.Nat.cast_one,
        sub_eq_zero]
      simpa using h
    omega
  have hord2047 : orderOf (2 : ZMod 2047) = 11 := by
    have : Fact (_root_.Nat.Prime 11) := ⟨by norm_num⟩
    exact orderOf_eq_prime hpow2047 hne1_2047
  have hprim : IsPrimover 2047 2 := by
    rw [isPrimover_iff_forall_prime_dvd_orderOf_eq]
    refine ⟨by norm_num, by norm_num, fun q hq hqd ↦ ?_⟩
    rw [hfac] at hqd
    rcases hq.dvd_mul.mp hqd with hq23 | hq89
    · have heq : q = 23 := (_root_.Nat.prime_dvd_prime_iff_eq hq h23).mp hq23
      subst heq
      change orderOf (2 : ZMod 23) = orderOf (2 : ZMod 2047)
      rw [orderOf_two_zmod_prime_23, hord2047]
    · have heq : q = 89 := (_root_.Nat.prime_dvd_prime_iff_eq hq h89).mp hq89
      subst heq
      change orderOf (2 : ZMod 89) = orderOf (2 : ZMod 2047)
      rw [orderOf_two_zmod_prime_89, hord2047]
  refine ⟨hprim, fun hp ↦ ?_⟩
  have h23_dvd : 23 ∣ 2047 := ⟨89, by norm_num⟩
  rcases hp.eq_one_or_self_of_dvd 23 h23_dvd with h | h <;> omega

/-- Positive overpseudoprime witness: $121 = 11^2$ is an overpseudoprime to base $3$
(a Wieferich prime square with $\mathrm{ord}_{11}(3) = \mathrm{ord}_{121}(3) = 5$). -/
theorem overpseudoprime_121_three : Overpseudoprime 121 3 := by
  have h11 : _root_.Nat.Prime 11 := by norm_num
  have hpow121 : (3 : ZMod 121) ^ 5 = 1 := by decide
  have hne1_121 : (3 : ZMod 121) ≠ 1 := by decide
  have hord121 : orderOf (3 : ZMod 121) = 5 := by
    have : Fact (_root_.Nat.Prime 5) := ⟨by norm_num⟩
    exact orderOf_eq_prime hpow121 hne1_121
  have hord11 : orderOf (3 : ZMod 11) = 5 := by
    have : Fact (_root_.Nat.Prime 5) := ⟨by norm_num⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have hprim : IsPrimover 121 3 := by
    rw [isPrimover_iff_forall_prime_dvd_orderOf_eq]
    refine ⟨by norm_num, by norm_num, fun q hq hqd ↦ ?_⟩
    have hq11 : q = 11 := by
      rw [show (121 : ℕ) = 11 ^ 2 by norm_num] at hqd
      exact (_root_.Nat.prime_dvd_prime_iff_eq hq h11).mp (hq.dvd_of_dvd_pow hqd)
    subst hq11
    change orderOf (3 : ZMod 11) = orderOf (3 : ZMod 121)
    rw [hord11, hord121]
  refine ⟨hprim, fun hp ↦ ?_⟩
  have h11_dvd : 11 ∣ 121 := ⟨11, by norm_num⟩
  rcases hp.eq_one_or_self_of_dvd 11 h11_dvd with h | h <;> omega

/-- Fermat pseudoprime separation: $341 = 11 \cdot 31$ is a Fermat pseudoprime to base $2$. -/
theorem fermatPsp_341_two : _root_.Nat.FermatPsp 341 2 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [_root_.Nat.probablePrime_iff_zmod_one 341 (by norm_num)]
    have h20 : ((2 : ℕ) : ZMod 341) ^ 20 = 1 := by decide
    rw [show 341 - 1 = 20 * 17 by norm_num, pow_mul, h20, one_pow]
  · intro hp
    have h11_dvd : 11 ∣ 341 := ⟨31, by norm_num⟩
    rcases hp.eq_one_or_self_of_dvd 11 h11_dvd with h | h <;> omega

/-- Sharpness witness: $341 = 11 \cdot 31$ is not an Euler–Jacobi probable prime to base $2$. -/
theorem not_eulerJacobiProbablePrime_341_two : ¬ EulerJacobiProbablePrime 341 2 := by
  intro h
  have hpow := h.pow_eq
  have hjac : jacobiSym (2 : ℤ) 341 = -1 := by norm_num
  rw [show ((2 : ℕ) : ℤ) = (2 : ℤ) by rfl, hjac] at hpow
  have h20 : ((2 : ℕ) : ZMod 341) ^ 20 = 1 := by decide
  have h10 : ((2 : ℕ) : ZMod 341) ^ 10 = 1024 := by decide
  have hlhs : ((2 : ℕ) : ZMod 341) ^ ((341 - 1) / 2) = 1024 := by
    rw [show (341 - 1) / 2 = 20 * 8 + 10 by norm_num, pow_add, pow_mul, h20, one_pow, one_mul,
      h10]
  rw [hlhs] at hpow
  exact absurd hpow (by decide)

/-- Sharpness witness: $341 = 11 \cdot 31$ is not primover to base $2$. -/
theorem not_isPrimover_341_two : ¬ IsPrimover 341 2 := by
  intro h
  exact not_eulerJacobiProbablePrime_341_two (h.eulerJacobiProbablePrime ⟨170, rfl⟩)

/-- Fermat pseudoprime separation: $91 = 7 \cdot 13$ is a Fermat pseudoprime to base $3$. -/
theorem fermatPsp_91_three : _root_.Nat.FermatPsp 91 3 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [_root_.Nat.probablePrime_iff_zmod_one 91 (by norm_num)]
    decide
  · intro hp
    have h7_dvd : 7 ∣ 91 := ⟨13, by norm_num⟩
    rcases hp.eq_one_or_self_of_dvd 7 h7_dvd with h | h <;> omega

/-- Sharpness witness: $91 = 7 \cdot 13$ is not an Euler–Jacobi probable prime to base $3$. -/
theorem not_eulerJacobiProbablePrime_91_three : ¬ EulerJacobiProbablePrime 91 3 := by
  intro h
  have hpow := h.pow_eq
  have hjac : jacobiSym (3 : ℤ) 91 = -1 := by norm_num
  rw [show ((3 : ℕ) : ℤ) = (3 : ℤ) by rfl, hjac] at hpow
  have hbad : ¬ ((3 : ZMod 91) ^ 45 = -1) := by decide
  exact hbad (by simpa using hpow)

/-- Sharpness witness: $91 = 7 \cdot 13$ is not primover to base $3$. -/
theorem not_isPrimover_91_three : ¬ IsPrimover 91 3 := by
  intro h
  exact not_eulerJacobiProbablePrime_91_three (h.eulerJacobiProbablePrime ⟨45, rfl⟩)

end Witnesses

end Nat

end PaperLib
