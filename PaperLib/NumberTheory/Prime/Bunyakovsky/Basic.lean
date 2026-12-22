module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Polynomial.Content

import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.NatPrime
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Bunyakovsky's Conjecture and Polynomial Prime Values

This module formalizes the canonical (under standard Lean axioms) statement of Bunyakovsky's
(Bouniakowsky's) conjecture following Mathlib's `RiemannHypothesis` pattern: an integer polynomial
`f ∈ ℤ[X]` with positive leading coefficient, irreducible over `ℤ`, and having no fixed prime
divisor (`PaperLib.Polynomial.IsBunyakovsky`) should take infinitely many positive prime values
`f(n)` for `n ≥ 1` (`PaperLib.Polynomial.HasInfinitelyManyPrimeValues`).

Every declaration in this module uses only standard Lean axioms (zero `megatheorem`, zero
`@[megatheorem_corollary]`, zero `sorry`, zero custom axioms).

## Main declarations

- `PaperLib.Polynomial.HasNoFixedPrimeDivisor`, `PaperLib.Polynomial.hasNoFixedPrimeDivisor_def`,
  `PaperLib.Polynomial.hasNoFixedPrimeDivisor_iff`,
  `PaperLib.Polynomial.hasNoFixedPrimeDivisor_tfae`:
  five-way equivalence characterizing fixed-divisor freeness over `n ≥ 1`, over `n : ℤ`,
  prime-by-prime over `n ≥ 1`, prime-by-prime over `n : ℤ`, and non-vanishing modulo `p` in
  `ZMod p`. Also `PaperLib.Polynomial.HasNoFixedPrimeDivisor.ne_zero` and
  `PaperLib.Polynomial.HasNoFixedPrimeDivisor.isPrimitive`.
- `PaperLib.Polynomial.IsBunyakovsky`, `PaperLib.Polynomial.isBunyakovsky_def`,
  `PaperLib.Polynomial.isBunyakovsky_iff`, `PaperLib.Polynomial.IsBunyakovsky.leadingCoeff_pos`,
  `PaperLib.Polynomial.IsBunyakovsky.irreducible`,
  `PaperLib.Polynomial.IsBunyakovsky.hasNoFixedPrimeDivisor`,
  `PaperLib.Polynomial.IsBunyakovsky.ne_zero`, `PaperLib.Polynomial.IsBunyakovsky.natDegree_pos`,
  `PaperLib.Polynomial.IsBunyakovsky.isPrimitive`,
  `PaperLib.Polynomial.IsBunyakovsky.content_eq_one`.
- `PaperLib.Polynomial.HasInfinitelyManyPrimeValues`,
  `PaperLib.Polynomial.hasInfinitelyManyPrimeValues_def`,
  `PaperLib.Polynomial.hasInfinitelyManyPrimeValues_iff`,
  `PaperLib.Polynomial.hasInfinitelyManyPrimeValues_iff_natPrime`,
  `PaperLib.Polynomial.hasInfinitelyManyPrimeValues_iff_frequently`,
  `PaperLib.Polynomial.hasInfinitelyManyPrimeValues_iff_forall_exists`,
  `PaperLib.Polynomial.hasInfinitelyManyPrimeValues_iff_prime_of_leadingCoeff_pos`.
- `PaperLib.Polynomial.BunyakovskyConjecture`, `PaperLib.Polynomial.bunyakovskyConjecture_def`,
  `PaperLib.Polynomial.bunyakovskyConjecture_iff`,
  `PaperLib.Polynomial.BunyakovskyConjecture.exists_prime_value_gt`,
  `PaperLib.Polynomial.BunyakovskyConjecture.landau_sq_add_one`:
  canonical open-conjecture predicate and (under standard Lean axioms) conditional consequences.
- Growth & necessity of all three hypotheses:
  `PaperLib.Polynomial.exists_forall_eval_gt_of_leadingCoeff_pos`,
  `PaperLib.Polynomial.exists_forall_eval_lt_of_leadingCoeff_neg`,
  `PaperLib.Polynomial.not_hasInfinitelyManyPrimeValues_of_leadingCoeff_neg`,
  `PaperLib.Polynomial.finite_eval_mem_units_or_zero_of_natDegree_pos`,
  `PaperLib.Polynomial.eventually_composite_eval_of_mul`,
  `PaperLib.Polynomial.not_hasInfinitelyManyPrimeValues_of_mul`,
  `PaperLib.Polynomial.not_hasInfinitelyManyPrimeValues_of_fixed_prime_divisor`.
- Textbook fixed-divisor example `f(X) = X ^ 2 + X + 2`:
  `PaperLib.Polynomial.bunyakovskyFixedDivisorPoly`, positive leading coefficient, irreducibility,
  primitivity (`content = 1`), constant parity (`2 ∣ f(n)`), failure of `IsBunyakovsky`, exact
  prime-value set `{-1, 0}` over `ℤ`, and non-primality for all `n ≥ 1`.
- Unconditional linear case (Dirichlet's theorem on primes in arithmetic progressions):
  `PaperLib.Polynomial.infinite_prime_int_mul_add_of_coprime`,
  `PaperLib.Polynomial.infinite_prime_mul_add_of_coprime`,
  `PaperLib.Polynomial.IsBunyakovsky.hasInfinitelyManyPrimeValues_of_natDegree_eq_one` (full
  linear case for arbitrary integer constant term `b : ℤ`, positive or negative).
- Positive and negative witnesses for `PaperLib.Polynomial.IsBunyakovsky`: `X`, `X ^ 2 + 1`, `-X`,
  `C 2`, `X ^ 2 - 1`, `X ^ 2 + X + 2`.

## References

- V. Bouniakowsky, *Nouveaux théorèmes relatifs à la distinction des nombres premiers et à la
  décomposition des entiers en facteurs*, Mémoires de l'Académie Impériale des Sciences de
  Saint-Pétersbourg, 6e série, Sciences Mathématiques et Physiques, 6 (1857), 305–329.
- R. K. Guy, *Unsolved Problems in Number Theory*, Springer, New York, 1981.
  DOI: 10.1007/978-1-4757-1738-9.
- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed.,
  Graduate Texts in Mathematics 84, Springer, New York, 1990.
  DOI: 10.1007/978-1-4757-2103-4.
* Kalyan Chakraborty, Shubham Gupta, Azizul Hoque, *On a conjecture of Franušić and Jadrijević:
  Counter-examples*, arXiv:2211.05010 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter _root_.Polynomial

namespace PaperLib.Polynomial

/-! ### 1. Fixed Prime Divisors -/

/-- An integer polynomial `f : ℤ[X]` has *no fixed prime divisor* (also written
$\gcd(f(1), f(2), \dots) = 1$) if the only natural number `d` dividing `f.eval n` for all
positive integers `n ≥ 1` is `d = 1`. -/
@[expose]
def HasNoFixedPrimeDivisor (f : ℤ[X]) : Prop :=
  ∀ d : ℕ, (∀ n : ℕ, 1 ≤ n → (d : ℤ) ∣ f.eval (n : ℤ)) → d = 1

/-- Definitional equality for `PaperLib.Polynomial.HasNoFixedPrimeDivisor`. -/
lemma hasNoFixedPrimeDivisor_def (f : ℤ[X]) :
    HasNoFixedPrimeDivisor f =
      (∀ d : ℕ, (∀ n : ℕ, 1 ≤ n → (d : ℤ) ∣ f.eval (n : ℤ)) → d = 1) :=
  rfl

/-- Unfolding characterization of `PaperLib.Polynomial.HasNoFixedPrimeDivisor`. -/
@[grind =]
theorem hasNoFixedPrimeDivisor_iff {f : ℤ[X]} :
    HasNoFixedPrimeDivisor f ↔
      ∀ d : ℕ, (∀ n : ℕ, 1 ≤ n → (d : ℤ) ∣ f.eval (n : ℤ)) → d = 1 :=
  Iff.rfl

private lemma eval_zmod_eq_zero_iff_dvd (f : ℤ[X]) (p : ℕ) (n : ℤ) :
    (f.map (Int.castRingHom (ZMod p))).eval (n : ZMod p) = 0 ↔ (p : ℤ) ∣ f.eval n := by
  have hev :
      (f.map (Int.castRingHom (ZMod p))).eval (n : ZMod p) = ((f.eval n : ℤ) : ZMod p) := by
    simp
  rw [hev, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Five-way equivalence for `PaperLib.Polynomial.HasNoFixedPrimeDivisor`:
1. Every `d : ℕ` dividing `f(n)` for all `n ≥ 1` equals `1`.
2. Every `d : ℕ` dividing `f(n)` for all `n : ℤ` equals `1`.
3. Every prime `p` fails to divide `f(n)` for some `n : ℕ` with `1 ≤ n`.
4. Every prime `p` fails to divide `f(n)` for some `n : ℤ`.
5. For every prime `p`, the reduction `f mod p` does not vanish identically on `ZMod p`. -/
theorem hasNoFixedPrimeDivisor_tfae (f : ℤ[X]) :
    List.TFAE
      [ HasNoFixedPrimeDivisor f,
        ∀ d : ℕ, (∀ n : ℤ, (d : ℤ) ∣ f.eval n) → d = 1,
        ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ ¬ ((p : ℤ) ∣ f.eval (n : ℤ)),
        ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p : ℤ) ∣ f.eval n),
        ∀ p : ℕ, p.Prime → ∃ r : ZMod p, (f.map (Int.castRingHom (ZMod p))).eval r ≠ 0 ] := by
  tfae_have 1 → 3 := by
    intro h p hp
    by_contra hall
    push Not at hall
    exact hp.ne_one (h p hall)
  tfae_have 3 → 4 := by
    intro h p hp
    obtain ⟨n, -, hn⟩ := h p hp
    exact ⟨(n : ℤ), hn⟩
  tfae_have 4 → 5 := by
    intro h p hp
    obtain ⟨n, hn⟩ := h p hp
    refine ⟨(n : ZMod p), ?_⟩
    rwa [ne_eq, eval_zmod_eq_zero_iff_dvd]
  tfae_have 5 → 3 := by
    intro h p hp
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨r, hr⟩ := h p hp
    refine ⟨r.val + p, by have := hp.two_le; omega, ?_⟩
    rw [← eval_zmod_eq_zero_iff_dvd]
    have hcast : (((r.val + p : ℕ) : ℤ) : ZMod p) = r := by
      simp
    rwa [hcast]
  tfae_have 3 → 1 := by
    intro h d hd
    by_contra hd1
    rcases eq_or_ne d 0 with rfl | _hd0
    · obtain ⟨n, hn1, hn⟩ := h 2 Nat.prime_two
      have h0 : f.eval (n : ℤ) = 0 := zero_dvd_iff.mp (hd n hn1)
      exact hn (by simp [h0])
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      obtain ⟨n, hn1, hn⟩ := h p hp
      exact hn (dvd_trans (Int.natCast_dvd_natCast.mpr hpd) (hd n hn1))
  tfae_have 1 → 2 := by
    intro h d hd
    exact h d fun n _ ↦ hd (n : ℤ)
  tfae_have 2 → 4 := by
    intro h p hp
    by_contra hall
    push Not at hall
    exact hp.ne_one (h p hall)
  tfae_finish

theorem hasNoFixedPrimeDivisor_iff_forall_int {f : ℤ[X]} :
    HasNoFixedPrimeDivisor f ↔ ∀ d : ℕ, (∀ n : ℤ, (d : ℤ) ∣ f.eval n) → d = 1 :=
  (hasNoFixedPrimeDivisor_tfae f).out 1 2

theorem hasNoFixedPrimeDivisor_iff_forall_prime_nat {f : ℤ[X]} :
    HasNoFixedPrimeDivisor f ↔
      ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ ¬ ((p : ℤ) ∣ f.eval (n : ℤ)) :=
  (hasNoFixedPrimeDivisor_tfae f).out 1 3

theorem hasNoFixedPrimeDivisor_iff_forall_prime_int {f : ℤ[X]} :
    HasNoFixedPrimeDivisor f ↔ ∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ ((p : ℤ) ∣ f.eval n) :=
  (hasNoFixedPrimeDivisor_tfae f).out 1 4

theorem hasNoFixedPrimeDivisor_iff_zmod {f : ℤ[X]} :
    HasNoFixedPrimeDivisor f ↔
      ∀ p : ℕ, p.Prime → ∃ r : ZMod p, (f.map (Int.castRingHom (ZMod p))).eval r ≠ 0 :=
  (hasNoFixedPrimeDivisor_tfae f).out 1 5

/-- A polynomial with no fixed prime divisor is nonzero. -/
theorem HasNoFixedPrimeDivisor.ne_zero {f : ℤ[X]} (hf : HasNoFixedPrimeDivisor f) : f ≠ 0 := by
  rintro rfl
  have h2 : (2 : ℕ) = 1 := hf 2 fun _ _ ↦ by simp
  omega

/-- Every natural number dividing all coefficients of `f` equals `1` if `f` has no fixed prime
divisor. -/
theorem HasNoFixedPrimeDivisor.eq_one_of_dvd_coeff {f : ℤ[X]} (hf : HasNoFixedPrimeDivisor f)
    {d : ℕ} (hd : ∀ k : ℕ, (d : ℤ) ∣ f.coeff k) : d = 1 := by
  refine hf d fun n _ ↦ ?_
  rw [_root_.Polynomial.eval_eq_sum_range]
  exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left (hd k) _

/-- A polynomial with no fixed prime divisor has `content = 1` (i.e., is primitive). -/
theorem HasNoFixedPrimeDivisor.isPrimitive {f : ℤ[X]} (hf : HasNoFixedPrimeDivisor f) :
    f.IsPrimitive := by
  rw [_root_.Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  have hcdvd : ∀ k : ℕ, r ∣ f.coeff k := fun k ↦ by
    rcases hr with ⟨g, rfl⟩
    simp
  have habs : r.natAbs = 1 := hf.eq_one_of_dvd_coeff fun k ↦ Int.natAbs_dvd.mpr (hcdvd k)
  exact Int.isUnit_iff_natAbs_eq.mpr habs

/-- A polynomial with no fixed prime divisor has `f.content = 1`. -/
theorem HasNoFixedPrimeDivisor.content_eq_one {f : ℤ[X]} (hf : HasNoFixedPrimeDivisor f) :
    f.content = 1 :=
  (_root_.Polynomial.isPrimitive_iff_content_eq_one).mp hf.isPrimitive

/-! ### 2. Bunyakovsky Polynomials -/

/-- An integer polynomial `f : ℤ[X]` is a *Bunyakovsky* (or *Bouniakowsky*) polynomial if:
(a) its leading coefficient is strictly positive (`0 < f.leadingCoeff`),
(b) `f` is irreducible over `ℤ`, and
(c) `f` has no fixed prime divisor (`HasNoFixedPrimeDivisor f`). -/
@[expose]
def IsBunyakovsky (f : ℤ[X]) : Prop :=
  0 < f.leadingCoeff ∧ Irreducible f ∧ HasNoFixedPrimeDivisor f

/-- Definitional equality for `PaperLib.Polynomial.IsBunyakovsky`. -/
lemma isBunyakovsky_def (f : ℤ[X]) :
    IsBunyakovsky f = (0 < f.leadingCoeff ∧ Irreducible f ∧ HasNoFixedPrimeDivisor f) :=
  rfl

/-- Unfolding characterization of `PaperLib.Polynomial.IsBunyakovsky`. -/
@[grind =]
theorem isBunyakovsky_iff {f : ℤ[X]} :
    IsBunyakovsky f ↔ 0 < f.leadingCoeff ∧ Irreducible f ∧ HasNoFixedPrimeDivisor f :=
  Iff.rfl

theorem IsBunyakovsky.leadingCoeff_pos {f : ℤ[X]} (hf : IsBunyakovsky f) : 0 < f.leadingCoeff :=
  hf.1

theorem IsBunyakovsky.irreducible {f : ℤ[X]} (hf : IsBunyakovsky f) : Irreducible f :=
  hf.2.1

theorem IsBunyakovsky.hasNoFixedPrimeDivisor {f : ℤ[X]} (hf : IsBunyakovsky f) :
    HasNoFixedPrimeDivisor f :=
  hf.2.2

theorem IsBunyakovsky.ne_zero {f : ℤ[X]} (hf : IsBunyakovsky f) : f ≠ 0 :=
  hf.hasNoFixedPrimeDivisor.ne_zero

theorem IsBunyakovsky.isPrimitive {f : ℤ[X]} (hf : IsBunyakovsky f) : f.IsPrimitive :=
  hf.hasNoFixedPrimeDivisor.isPrimitive

theorem IsBunyakovsky.content_eq_one {f : ℤ[X]} (hf : IsBunyakovsky f) : f.content = 1 :=
  hf.hasNoFixedPrimeDivisor.content_eq_one

/-- Every Bunyakovsky polynomial has positive degree (`1 ≤ f.natDegree`): a constant irreducible
polynomial `C p` with `p > 0` has fixed prime divisor `p`. -/
theorem IsBunyakovsky.natDegree_pos {f : ℤ[X]} (hf : IsBunyakovsky f) : 0 < f.natDegree := by
  by_contra hdeg
  have h0 : f.natDegree = 0 := by omega
  have hfC : f = C (f.coeff 0) := _root_.Polynomial.eq_C_of_natDegree_eq_zero h0
  set c := f.coeff 0
  have hc_pos : 0 < c := by
    have := hf.leadingCoeff_pos
    rw [hfC, _root_.Polynomial.leadingCoeff_C] at this
    exact this
  have h1 : c.toNat = 1 := hf.hasNoFixedPrimeDivisor c.toNat fun n _ ↦ by
    rw [hfC, _root_.Polynomial.eval_C, Int.toNat_of_nonneg (by omega)]
  have hc1 : c = 1 := by omega
  rw [hfC, hc1, map_one] at hf
  exact hf.irreducible.not_isUnit isUnit_one

/-! ### 3. Growth of Integer Polynomials -/

/-- For any integer polynomial `f : ℤ[X]` with positive degree and positive leading coefficient,
`f.eval n` exceeds any bound `M : ℤ` for all sufficiently large `n : ℕ`. -/
theorem exists_forall_eval_gt_of_leadingCoeff_pos {f : ℤ[X]} (hdeg : 0 < f.natDegree)
    (hlc : 0 < f.leadingCoeff) (M : ℤ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M < f.eval (n : ℤ) := by
  set d := f.natDegree
  set B : ℤ := ∑ k ∈ Finset.range d, |f.coeff k|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set N : ℕ := max 1 ((B + |M| + 2).toNat)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast le_trans (le_max_left 1 _) hn
  have hnn : (0 : ℤ) ≤ (n : ℤ) := by omega
  have hB_le : B + |M| + 2 ≤ (n : ℤ) := by
    have h1 : (B + |M| + 2).toNat ≤ n := le_trans (le_max_right 1 _) hn
    have hnn0 : 0 ≤ B + |M| + 2 := by linarith [abs_nonneg M]
    have := Int.toNat_of_nonneg hnn0
    omega
  have hev : f.eval (n : ℤ) =
      f.leadingCoeff * (n : ℤ) ^ d + ∑ k ∈ Finset.range d, f.coeff k * (n : ℤ) ^ k := by
    rw [_root_.Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm,
      _root_.Polynomial.leadingCoeff]
  have htail : |∑ k ∈ Finset.range d, f.coeff k * (n : ℤ) ^ k| ≤ B * (n : ℤ) ^ (d - 1) := by
    calc |∑ k ∈ Finset.range d, f.coeff k * (n : ℤ) ^ k|
        ≤ ∑ k ∈ Finset.range d, |f.coeff k * (n : ℤ) ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range d, |f.coeff k| * (n : ℤ) ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hnn k)]
      _ ≤ ∑ k ∈ Finset.range d, |f.coeff k| * (n : ℤ) ^ (d - 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkd : k ≤ d - 1 := by
            have := Finset.mem_range.mp hk
            omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 hkd) (abs_nonneg _)
      _ = B * (n : ℤ) ^ (d - 1) := by rw [← Finset.sum_mul]
  have hpow_pos : (1 : ℤ) ≤ (n : ℤ) ^ (d - 1) := one_le_pow₀ hn1
  have hsplit : (n : ℤ) ^ d = (n : ℤ) * (n : ℤ) ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
  have hlow : -(B * (n : ℤ) ^ (d - 1)) ≤ ∑ k ∈ Finset.range d, f.coeff k * (n : ℤ) ^ k :=
    (abs_le.mp htail).1
  have hmain : (n : ℤ) * (n : ℤ) ^ (d - 1) ≤ f.leadingCoeff * (n : ℤ) ^ d := by
    rw [hsplit]
    have hlc1 : (1 : ℤ) ≤ f.leadingCoeff := by omega
    have hprod_nn : 0 ≤ (n : ℤ) * (n : ℤ) ^ (d - 1) := mul_nonneg hnn (pow_nonneg hnn (d - 1))
    simpa [one_mul] using mul_le_mul_of_nonneg_right hlc1 hprod_nn
  have hdiff : (|M| + 2) * (n : ℤ) ^ (d - 1) ≤ ((n : ℤ) - B) * (n : ℤ) ^ (d - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hnn (d - 1))
  have hM : M < (|M| + 2) * (n : ℤ) ^ (d - 1) := by
    have : |M| + 2 ≤ (|M| + 2) * (n : ℤ) ^ (d - 1) :=
      le_mul_of_one_le_right (by linarith [abs_nonneg M]) hpow_pos
    linarith [le_abs_self M]
  linarith

/-- Symmetric negative growth: if `0 < f.natDegree` and `f.leadingCoeff < 0`, then `f.eval n < M`
for all sufficiently large `n : ℕ`. -/
theorem exists_forall_eval_lt_of_leadingCoeff_neg {f : ℤ[X]} (hdeg : 0 < f.natDegree)
    (hlc : f.leadingCoeff < 0) (M : ℤ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f.eval (n : ℤ) < M := by
  have hdeg' : 0 < (-f).natDegree := by simpa using hdeg
  have hlc' : 0 < (-f).leadingCoeff := by simp [_root_.Polynomial.leadingCoeff_neg, hlc]
  obtain ⟨N, hN⟩ := exists_forall_eval_gt_of_leadingCoeff_pos hdeg' hlc' (-M)
  refine ⟨N, fun n hn ↦ ?_⟩
  have := hN n hn
  simp only [_root_.Polynomial.eval_neg] at this
  omega

/-! ### 4. Infinitely Many Positive Prime Values & Canonical Conjecture -/

/-- An integer polynomial `f : ℤ[X]` *has infinitely many prime values* if the set of positive
natural numbers `n ≥ 1` for which `f.eval n` is a positive prime integer is infinite.
Positivity `0 < f.eval n` is explicit because negative primes (e.g. `-2`) satisfy `Prime` in `ℤ`. -/
@[expose]
def HasInfinitelyManyPrimeValues (f : ℤ[X]) : Prop :=
  {n : ℕ | 1 ≤ n ∧ 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))}.Infinite

/-- Definitional equality for `PaperLib.Polynomial.HasInfinitelyManyPrimeValues`. -/
lemma hasInfinitelyManyPrimeValues_def (f : ℤ[X]) :
    HasInfinitelyManyPrimeValues f =
      {n : ℕ | 1 ≤ n ∧ 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))}.Infinite :=
  rfl

/-- Unfolding characterization of `PaperLib.Polynomial.HasInfinitelyManyPrimeValues`. -/
@[simp, grind =]
theorem hasInfinitelyManyPrimeValues_iff {f : ℤ[X]} :
    HasInfinitelyManyPrimeValues f ↔
      {n : ℕ | 1 ≤ n ∧ 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))}.Infinite :=
  Iff.rfl

/-- Equivalence expressing positive prime values via `Nat.Prime (f.eval n).toNat`. -/
theorem hasInfinitelyManyPrimeValues_iff_natPrime {f : ℤ[X]} :
    HasInfinitelyManyPrimeValues f ↔
      {n : ℕ | 1 ≤ n ∧ 0 < f.eval (n : ℤ) ∧ (f.eval (n : ℤ)).toNat.Prime}.Infinite := by
  have heq :
      {n : ℕ | 1 ≤ n ∧ 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))} =
        {n : ℕ | 1 ≤ n ∧ 0 < f.eval (n : ℤ) ∧ (f.eval (n : ℤ)).toNat.Prime} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, hpos, hp⟩
      refine ⟨h1, hpos, ?_⟩
      rwa [Int.prime_iff_natAbs_prime, ← Int.toNat_of_nonneg (by omega : 0 ≤ f.eval (n : ℤ)),
        Int.natAbs_natCast] at hp
    · rintro ⟨h1, hpos, hp⟩
      refine ⟨h1, hpos, ?_⟩
      rw [Int.prime_iff_natAbs_prime, ← Int.toNat_of_nonneg (by omega : 0 ≤ f.eval (n : ℤ)),
        Int.natAbs_natCast]
      exact hp
  rw [hasInfinitelyManyPrimeValues_iff, heq]

/-- Universal quantifier characterization of `HasInfinitelyManyPrimeValues`. -/
theorem hasInfinitelyManyPrimeValues_iff_forall_exists {f : ℤ[X]} :
    HasInfinitelyManyPrimeValues f ↔
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ)) := by
  rw [hasInfinitelyManyPrimeValues_iff, Set.infinite_iff_exists_gt]
  constructor
  · intro h N
    obtain ⟨n, hn, hgt⟩ := h (max N 1)
    exact ⟨n, le_trans (le_max_left _ _) hgt.le, hn.1, hn.2.1, hn.2.2⟩
  · intro h N
    obtain ⟨n, hge, h1, hpos, hp⟩ := h (N + 1)
    exact ⟨n, ⟨h1, hpos, hp⟩, by omega⟩

/-- Filter `Frequently` characterization of `HasInfinitelyManyPrimeValues`. -/
theorem hasInfinitelyManyPrimeValues_iff_frequently {f : ℤ[X]} :
    HasInfinitelyManyPrimeValues f ↔
      ∃ᶠ n : ℕ in atTop, 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ)) := by
  rw [hasInfinitelyManyPrimeValues_iff_forall_exists, Filter.frequently_atTop]
  constructor
  · intro h N
    obtain ⟨n, hge, -, hpos, hp⟩ := h N
    exact ⟨n, hge, hpos, hp⟩
  · intro h N
    obtain ⟨n, hge, hpos, hp⟩ := h (max N 1)
    exact ⟨n, le_trans (le_max_left _ _) hge, le_trans (le_max_right _ _) hge, hpos, hp⟩

/-- When `f` has positive degree and positive leading coefficient, `f.eval n` is eventually
positive, so the positivity clause `0 < f.eval n` can be omitted from the set of prime values. -/
theorem hasInfinitelyManyPrimeValues_iff_prime_of_leadingCoeff_pos {f : ℤ[X]}
    (hdeg : 0 < f.natDegree) (hlc : 0 < f.leadingCoeff) :
    HasInfinitelyManyPrimeValues f ↔
      {n : ℕ | 1 ≤ n ∧ Prime (f.eval (n : ℤ))}.Infinite := by
  rw [hasInfinitelyManyPrimeValues_iff]
  constructor
  · intro hinf
    refine hinf.mono ?_
    rintro n ⟨h1, -, hp⟩
    exact ⟨h1, hp⟩
  · intro hinf
    obtain ⟨N, hN⟩ := exists_forall_eval_gt_of_leadingCoeff_pos hdeg hlc 0
    have hdiff : ({n : ℕ | 1 ≤ n ∧ Prime (f.eval (n : ℤ))} \
        {n : ℕ | 1 ≤ n ∧ 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))}).Finite := by
      refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
      change n < N
      by_contra hge
      exact hn.2 ⟨hn.1.1, hN n (by omega), hn.1.2⟩
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have hsub : {n : ℕ | 1 ≤ n ∧ Prime (f.eval (n : ℤ))} ⊆
        {n : ℕ | 1 ≤ n ∧ 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))} ∪
        ({n : ℕ | 1 ≤ n ∧ Prime (f.eval (n : ℤ))} \
          {n : ℕ | 1 ≤ n ∧ 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))}) :=
      fun n hn ↦ by
        by_cases hpos : 0 < f.eval (n : ℤ)
        · exact Or.inl ⟨hn.1, hpos, hn.2⟩
        · exact Or.inr ⟨hn, fun h ↦ hpos h.2.1⟩
    exact hinf ((hfin.union hdiff).subset hsub)

/-- **Bunyakovsky's (Bouniakowsky's) Conjecture (1857)**: every integer polynomial `f ∈ ℤ[X]`
with positive leading coefficient, irreducible over `ℤ`, and having no fixed prime divisor takes
infinitely many positive prime values `f(n)` for `n ≥ 1`.

Stated as a canonical (under standard Lean axioms) `Prop` following Mathlib's `RiemannHypothesis`
pattern. -/
@[expose]
def BunyakovskyConjecture : Prop :=
  ∀ f : ℤ[X], IsBunyakovsky f → HasInfinitelyManyPrimeValues f

/-- Definitional equality for `PaperLib.Polynomial.BunyakovskyConjecture`. -/
lemma bunyakovskyConjecture_def :
    BunyakovskyConjecture = (∀ f : ℤ[X], IsBunyakovsky f → HasInfinitelyManyPrimeValues f) :=
  rfl

/-- Unfolding characterization of `PaperLib.Polynomial.BunyakovskyConjecture`. -/
@[grind =]
theorem bunyakovskyConjecture_iff :
    BunyakovskyConjecture ↔ ∀ f : ℤ[X], IsBunyakovsky f → HasInfinitelyManyPrimeValues f :=
  Iff.rfl

/-- Conditional consequence: under Bunyakovsky's conjecture, every Bunyakovsky polynomial attains
a positive prime value above every index bound `N`. -/
theorem BunyakovskyConjecture.exists_prime_value_gt (hB : BunyakovskyConjecture)
    {f : ℤ[X]} (hf : IsBunyakovsky f) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ)) :=
  hasInfinitelyManyPrimeValues_iff_forall_exists.mp (hB f hf) N

/-! ### 5. Necessity of the Three Hypotheses -/

/-- Necessity of condition (a): if `f` has positive degree and negative leading coefficient, then
`f` attains only finitely many positive values and hence fails `HasInfinitelyManyPrimeValues`. -/
theorem not_hasInfinitelyManyPrimeValues_of_leadingCoeff_neg {f : ℤ[X]} (hdeg : 0 < f.natDegree)
    (hlc : f.leadingCoeff < 0) : ¬ HasInfinitelyManyPrimeValues f := by
  obtain ⟨N, hN⟩ := exists_forall_eval_lt_of_leadingCoeff_neg hdeg hlc 0
  intro hinf
  obtain ⟨n, hge, -, hpos, -⟩ := hasInfinitelyManyPrimeValues_iff_forall_exists.mp hinf N
  have := hN n hge
  omega

/-- A non-constant integer polynomial takes values in `{-1, 0, 1}` at only finitely many
integers. -/
theorem finite_eval_mem_units_or_zero_of_natDegree_pos {g : ℤ[X]} (hg : 0 < g.natDegree) :
    {n : ℤ | g.eval n = -1 ∨ g.eval n = 0 ∨ g.eval n = 1}.Finite := by
  have hne : ∀ c : ℤ, g - C c ≠ 0 := fun c hc ↦ by
    have hdeg0 : (g - C c).natDegree = g.natDegree := _root_.Polynomial.natDegree_sub_C
    rw [hc, _root_.Polynomial.natDegree_zero] at hdeg0
    omega
  have hfin : ∀ c : ℤ, {n : ℤ | g.eval n = c}.Finite := fun c ↦ by
    refine ((g - C c).roots.toFinset.finite_toSet).subset fun n hn ↦ ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, _root_.Polynomial.mem_roots (hne c),
      _root_.Polynomial.IsRoot.def, _root_.Polynomial.eval_sub, _root_.Polynomial.eval_C,
      sub_eq_zero]
    exact hn
  have hsub : {n : ℤ | g.eval n = -1 ∨ g.eval n = 0 ∨ g.eval n = 1} ⊆
      {n : ℤ | g.eval n = -1} ∪ ({n : ℤ | g.eval n = 0} ∪ {n : ℤ | g.eval n = 1}) :=
    fun n hn ↦ by rcases hn with h | h | h <;> simp [h]
  exact ((hfin (-1)).union ((hfin 0).union (hfin 1))).subset hsub

/-- Necessity of condition (b): if `f = g * h` is a nontrivial factorization in `ℤ[X]` with
positive leading coefficient, then `f(n)` is eventually strictly greater than `1` and non-prime
(composite in `ℤ`). -/
theorem eventually_composite_eval_of_mul {g h : ℤ[X]} (hg : 0 < g.natDegree)
    (hh : 0 < h.natDegree) (hlc : 0 < (g * h).leadingCoeff) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 < (g * h).eval (n : ℤ) ∧ ¬ Prime ((g * h).eval (n : ℤ)) := by
  have hdeg : 0 < (g * h).natDegree := by
    have hg0 : g ≠ 0 := by intro h0; simp [h0] at hg
    have hh0 : h ≠ 0 := by intro h0; simp [h0] at hh
    rw [_root_.Polynomial.natDegree_mul hg0 hh0]
    omega
  obtain ⟨N₀, hN₀⟩ := exists_forall_eval_gt_of_leadingCoeff_pos hdeg hlc 1
  have hfg :
      {n : ℕ | g.eval (n : ℤ) = -1 ∨ g.eval (n : ℤ) = 0 ∨ g.eval (n : ℤ) = 1}.Finite :=
    (finite_eval_mem_units_or_zero_of_natDegree_pos hg).preimage Nat.cast_injective.injOn
  have hfh :
      {n : ℕ | h.eval (n : ℤ) = -1 ∨ h.eval (n : ℤ) = 0 ∨ h.eval (n : ℤ) = 1}.Finite :=
    (finite_eval_mem_units_or_zero_of_natDegree_pos hh).preimage Nat.cast_injective.injOn
  obtain ⟨Bg, hBg⟩ := hfg.bddAbove
  obtain ⟨Bh, hBh⟩ := hfh.bddAbove
  refine ⟨max N₀ (max (Bg + 1) (Bh + 1)), fun n hn ↦ ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hnBg : Bg + 1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnBh : Bh + 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  refine ⟨hN₀ n hn0, fun hp ↦ ?_⟩
  rw [_root_.Polynomial.eval_mul] at hp
  have hg_nu : ¬ IsUnit (g.eval (n : ℤ)) := by
    rw [Int.isUnit_iff]
    rintro (h1 | h1)
    · have : n ≤ Bg := hBg (Or.inr (Or.inr h1)); omega
    · have : n ≤ Bg := hBg (Or.inl h1); omega
  have hh_nu : ¬ IsUnit (h.eval (n : ℤ)) := by
    rw [Int.isUnit_iff]
    rintro (h1 | h1)
    · have : n ≤ Bh := hBh (Or.inr (Or.inr h1)); omega
    · have : n ≤ Bh := hBh (Or.inl h1); omega
  rcases hp.irreducible.isUnit_or_isUnit rfl with hu | hu
  · exact hg_nu hu
  · exact hh_nu hu

/-- A nontrivial product `g * h` with positive leading coefficient cannot have infinitely many
prime values. -/
theorem not_hasInfinitelyManyPrimeValues_of_mul {g h : ℤ[X]} (hg : 0 < g.natDegree)
    (hh : 0 < h.natDegree) (hlc : 0 < (g * h).leadingCoeff) :
    ¬ HasInfinitelyManyPrimeValues (g * h) := by
  obtain ⟨N, hN⟩ := eventually_composite_eval_of_mul hg hh hlc
  intro hinf
  obtain ⟨n, hge, -, -, hp⟩ := hasInfinitelyManyPrimeValues_iff_forall_exists.mp hinf N
  exact (hN n hge).2 hp

/-- Necessity of condition (c): if a prime `p` divides `f.eval n` for all `n ≥ 1` and
`0 < f.natDegree`, then `f` takes positive prime values at only finitely many `n ≥ 1`. -/
theorem not_hasInfinitelyManyPrimeValues_of_fixed_prime_divisor {f : ℤ[X]} (hdeg : 0 < f.natDegree)
    {p : ℕ} (hp : p.Prime) (hdvd : ∀ n : ℕ, 1 ≤ n → (p : ℤ) ∣ f.eval (n : ℤ)) :
    ¬ HasInfinitelyManyPrimeValues f := by
  have hne : f - C (p : ℤ) ≠ 0 := by
    intro h0
    have hd : (f - C (p : ℤ)).natDegree = f.natDegree := _root_.Polynomial.natDegree_sub_C
    rw [h0, _root_.Polynomial.natDegree_zero] at hd
    omega
  have hfin : {n : ℕ | f.eval (n : ℤ) = (p : ℤ)}.Finite := by
    have hZ : {z : ℤ | f.eval z = (p : ℤ)}.Finite := by
      refine ((f - C (p : ℤ)).roots.toFinset.finite_toSet).subset fun z hz ↦ ?_
      simp only [Finset.mem_coe, Multiset.mem_toFinset, _root_.Polynomial.mem_roots hne,
        _root_.Polynomial.IsRoot.def, _root_.Polynomial.eval_sub, _root_.Polynomial.eval_C,
        sub_eq_zero]
      exact hz
    exact hZ.preimage Nat.cast_injective.injOn
  intro hinf
  refine hinf (hfin.subset fun n hn ↦ ?_)
  rcases hn with ⟨hn1, hpos, hprime⟩
  rcases hdvd n hn1 with ⟨k, hk⟩
  rcases hprime.irreducible.isUnit_or_isUnit hk with hu | hu
  · have : (p : ℤ) = 1 ∨ (p : ℤ) = -1 := Int.isUnit_iff.mp hu
    have hp2 := hp.two_le
    omega
  · rcases Int.isUnit_iff.mp hu with rfl | rfl
    · simp only [mul_one] at hk
      exact hk
    · have : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      omega

/-! ### 6. The Fixed-Divisor Example `X ^ 2 + X + 2` -/

/-- The classical Bouniakowsky example `f(X) = X ^ 2 + X + 2`, which has positive leading
coefficient, is irreducible over `ℤ`, and has primitive coefficients (`content = 1`), yet is
always even and therefore prime only at `n ∈ {-1, 0}` (never for `n ≥ 1`). -/
@[expose]
noncomputable def bunyakovskyFixedDivisorPoly : ℤ[X] :=
  X ^ 2 + X + C 2

@[simp, grind =]
theorem eval_bunyakovskyFixedDivisorPoly (n : ℤ) :
    bunyakovskyFixedDivisorPoly.eval n = n ^ 2 + n + 2 := by
  simp [bunyakovskyFixedDivisorPoly]

theorem leadingCoeff_bunyakovskyFixedDivisorPoly :
    bunyakovskyFixedDivisorPoly.leadingCoeff = 1 := by
  have hmon : bunyakovskyFixedDivisorPoly.Monic := by
    unfold bunyakovskyFixedDivisorPoly
    have hlt : (X + C (2 : ℤ)).degree < (X ^ 2 : ℤ[X]).degree := by
      compute_degree!
    rw [add_assoc]
    exact (_root_.Polynomial.monic_X_pow 2).add_of_left hlt
  exact hmon.leadingCoeff

theorem natDegree_bunyakovskyFixedDivisorPoly :
    bunyakovskyFixedDivisorPoly.natDegree = 2 := by
  unfold bunyakovskyFixedDivisorPoly
  compute_degree!

theorem two_dvd_eval_bunyakovskyFixedDivisorPoly (n : ℤ) :
    (2 : ℤ) ∣ bunyakovskyFixedDivisorPoly.eval n := by
  rw [eval_bunyakovskyFixedDivisorPoly]
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨2 * k ^ 2 + k + 1, by ring⟩
  · exact ⟨2 * k ^ 2 + 3 * k + 2, by ring⟩

theorem content_bunyakovskyFixedDivisorPoly :
    bunyakovskyFixedDivisorPoly.content = 1 := by
  have hmon : bunyakovskyFixedDivisorPoly.Monic := by
    rw [_root_.Polynomial.Monic, leadingCoeff_bunyakovskyFixedDivisorPoly]
  exact hmon.isPrimitive.content_eq_one

theorem irreducible_bunyakovskyFixedDivisorPoly :
    Irreducible bunyakovskyFixedDivisorPoly := by
  have hmon : bunyakovskyFixedDivisorPoly.Monic := by
    rw [_root_.Polynomial.Monic, leadingCoeff_bunyakovskyFixedDivisorPoly]
  have hdeg : bunyakovskyFixedDivisorPoly.natDegree = 2 := natDegree_bunyakovskyFixedDivisorPoly
  have hne : bunyakovskyFixedDivisorPoly ≠ 0 := hmon.ne_zero
  refine ⟨fun hu ↦ by
      have := _root_.Polynomial.natDegree_eq_zero_of_isUnit hu
      omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h0 ↦ hne (by simp [hab, h0])
  have hb0 : b ≠ 0 := fun h0 ↦ hne (by simp [hab, h0])
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← _root_.Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
    rw [← _root_.Polynomial.leadingCoeff_mul, ← hab, hmon.leadingCoeff]
  have ha_unit_lc : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlc⟩
  have hb_unit_lc : IsUnit b.leadingCoeff :=
    isUnit_iff_exists_inv.mpr ⟨a.leadingCoeff, mul_comm a.leadingCoeff _ ▸ hlc⟩
  by_cases ha : a.natDegree = 0
  · left
    rw [_root_.Polynomial.eq_C_of_natDegree_eq_zero ha]
    have hc : a.coeff 0 = a.leadingCoeff := by rw [_root_.Polynomial.leadingCoeff, ha]
    rw [hc]
    exact ha_unit_lc.map C
  · by_cases hb : b.natDegree = 0
    · right
      rw [_root_.Polynomial.eq_C_of_natDegree_eq_zero hb]
      have hc : b.coeff 0 = b.leadingCoeff := by rw [_root_.Polynomial.leadingCoeff, hb]
      rw [hc]
      exact hb_unit_lc.map C
    · exfalso
      have ha1 : a.natDegree = 1 := by omega
      have hroot : ∃ r : ℤ, a.eval r = 0 := by
        rcases Int.isUnit_iff.mp ha_unit_lc with h1 | h1
        · refine ⟨-(a.coeff 0), ?_⟩
          rw [_root_.Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq ha1)]
          have hc1 : a.coeff 1 = 1 := by simpa [_root_.Polynomial.leadingCoeff, ha1] using h1
          simp [hc1]
        · refine ⟨a.coeff 0, ?_⟩
          rw [_root_.Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq ha1)]
          have hc1 : a.coeff 1 = -1 := by simpa [_root_.Polynomial.leadingCoeff, ha1] using h1
          simp [hc1]
      obtain ⟨r, hr⟩ := hroot
      have hfr : bunyakovskyFixedDivisorPoly.eval r = 0 := by
        rw [hab, _root_.Polynomial.eval_mul, hr, zero_mul]
      rw [eval_bunyakovskyFixedDivisorPoly] at hfr
      nlinarith [sq_nonneg (2 * r + 1)]

theorem not_isBunyakovsky_bunyakovskyFixedDivisorPoly :
    ¬ IsBunyakovsky bunyakovskyFixedDivisorPoly := by
  intro hf
  have h2 : (2 : ℕ) = 1 := hf.hasNoFixedPrimeDivisor 2 fun n _ ↦
    two_dvd_eval_bunyakovskyFixedDivisorPoly (n : ℤ)
  omega

/-- Over all of `ℤ`, `X ^ 2 + X + 2` attains prime values precisely at `n ∈ {-1, 0}` (where the
value is `2`). -/
theorem setOf_prime_eval_bunyakovskyFixedDivisorPoly :
    {n : ℤ | Prime (bunyakovskyFixedDivisorPoly.eval n)} = {-1, 0} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    eval_bunyakovskyFixedDivisorPoly]
  constructor
  · intro hp
    have hdvd : (2 : ℤ) ∣ n ^ 2 + n + 2 := by
      simpa [eval_bunyakovskyFixedDivisorPoly] using two_dvd_eval_bunyakovskyFixedDivisorPoly n
    rcases hdvd with ⟨k, hk⟩
    rcases hp.irreducible.isUnit_or_isUnit hk with hu | hu
    · exact False.elim (by simp [Int.isUnit_iff] at hu)
    · rcases Int.isUnit_iff.mp hu with rfl | rfl
      · have hprod : n * (n + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hprod with rfl | h
        · exact Or.inr rfl
        · exact Or.inl (by omega)
      · have hpos : 0 < n ^ 2 + n + 2 := by nlinarith [sq_nonneg (2 * n + 1)]
        omega
  · rintro (rfl | rfl)
    · simpa using Nat.prime_iff_prime_int.mp Nat.prime_two
    · simpa using Nat.prime_iff_prime_int.mp Nat.prime_two

/-- For every positive integer `n ≥ 1`, `n ^ 2 + n + 2` is strictly greater than `2` and even,
hence never prime. -/
theorem not_prime_eval_bunyakovskyFixedDivisorPoly_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ¬ Prime (bunyakovskyFixedDivisorPoly.eval (n : ℤ)) := by
  intro hp
  have hmem : (n : ℤ) ∈ ({-1, 0} : Set ℤ) := by
    rw [← setOf_prime_eval_bunyakovskyFixedDivisorPoly]
    exact hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  omega

/-! ### 7. Unconditional Proof of the Linear Case (Dirichlet's Theorem) -/

/-- Dirichlet's theorem over `ℤ`: for every `a > 0` and `b : ℤ` with `Int.gcd a b = 1`, there are
infinitely many `n ≥ 1` such that `a * n + b` is a positive prime integer. Note `b` may be
positive, zero, or negative. -/
theorem infinite_prime_int_mul_add_of_coprime {a b : ℤ} (ha : 0 < a) (hcop : Int.gcd a b = 1) :
    {n : ℕ | 1 ≤ n ∧ 0 < a * (n : ℤ) + b ∧ Prime (a * (n : ℤ) + b)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  set q : ℕ := a.toNat
  have hq_eq : (q : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have hq0 : q ≠ 0 := by omega
  have hcopZ : IsCoprime b (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    simpa [hq_eq] using hcop
  set N1 : ℕ := max N 1
  set B : ℕ := max (N1 * q + b.natAbs + 1) (b.natAbs + 2)
  obtain ⟨p, hgt, hp_prime, hmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq B hq0 hcopZ
  have hdvd : (q : ℤ) ∣ (p : ℤ) - b := by
    have h0 : ((p : ℤ) - b : ZMod q) = 0 := by
      rw [sub_eq_zero]
      exact (ZMod.intCast_eq_intCast_iff (p : ℤ) b q).mpr hmod
    rw [← Int.cast_sub] at h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((p : ℤ) - b) q).mp h0
  rcases hdvd with ⟨m, hm⟩
  have hpb : (p : ℤ) = a * m + b := by
    rw [hq_eq] at hm
    linarith
  have hm_ge : (N1 : ℤ) < m := by
    have h1 : (N1 : ℤ) * (q : ℤ) + (b.natAbs : ℤ) + 1 < (p : ℤ) := by
      have hB : N1 * q + b.natAbs + 1 < p := lt_of_le_of_lt (le_max_left _ _) hgt
      exact_mod_cast hB
    have hb_le : b ≤ (b.natAbs : ℤ) := Int.le_natAbs
    have hmul : a * (N1 : ℤ) < a * m := by
      rw [hq_eq] at h1
      linarith
    exact lt_of_mul_lt_mul_left hmul (by omega)
  have hm_nn : 0 ≤ m := by omega
  set n : ℕ := m.toNat
  have hn_eq : (n : ℤ) = m := Int.toNat_of_nonneg hm_nn
  refine ⟨n, ⟨?_, ?_, ?_⟩, ?_⟩
  · have h1 : 1 ≤ N1 := le_max_right N 1
    omega
  · rw [hn_eq, ← hpb]
    exact_mod_cast hp_prime.pos
  · rw [hn_eq, ← hpb]
    exact Nat.prime_iff_prime_int.mp hp_prime
  · have : (N1 : ℤ) < (n : ℤ) := by rwa [hn_eq]
    have hle : N ≤ N1 := le_max_left N 1
    omega

/-- Classical `ℕ` form of Dirichlet's theorem: for `a > 0` and `a.Coprime b`, there are infinitely
many `n : ℕ` with `a * n + b` prime. -/
theorem infinite_prime_mul_add_of_coprime {a b : ℕ} (ha : 0 < a) (hcop : a.Coprime b) :
    {n : ℕ | (a * n + b).Prime}.Infinite := by
  have hgcd : Int.gcd (a : ℤ) (b : ℤ) = 1 := by
    simpa [Int.gcd_natCast_natCast] using hcop
  have hinf := infinite_prime_int_mul_add_of_coprime (by exact_mod_cast ha : (0 : ℤ) < a) hgcd
  refine hinf.mono ?_
  intro n hn
  have hpZ : Prime (((a * n + b : ℕ) : ℤ)) := by
    simpa [Nat.cast_add, Nat.cast_mul] using hn.2.2
  exact Nat.prime_iff_prime_int.mpr hpZ

/-- **Full Linear Case of Bunyakovsky's Conjecture (Dirichlet's Theorem)**:
every degree-`1` Bunyakovsky polynomial `f ∈ ℤ[X]` (with arbitrary integer constant term,
positive or negative!) attains infinitely many positive prime values. -/
theorem IsBunyakovsky.hasInfinitelyManyPrimeValues_of_natDegree_eq_one {f : ℤ[X]}
    (hf : IsBunyakovsky f) (hdeg : f.natDegree = 1) : HasInfinitelyManyPrimeValues f := by
  set a : ℤ := f.coeff 1
  set b : ℤ := f.coeff 0
  have ha_eq : a = f.leadingCoeff := by
    rw [_root_.Polynomial.leadingCoeff, hdeg]
  have ha_pos : 0 < a := ha_eq ▸ hf.leadingCoeff_pos
  have hf_eq : f = C a * X + C b := by
    simpa [a, b, mul_comm] using _root_.Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg)
  have hcop : Int.gcd a b = 1 := by
    refine hf.hasNoFixedPrimeDivisor.eq_one_of_dvd_coeff fun k ↦ ?_
    rw [hf_eq]
    rcases k with _ | _ | k
    · simp only [coeff_add, coeff_C_mul, coeff_X_zero, mul_zero, coeff_C_zero, zero_add]
      exact Int.gcd_dvd_right a b
    · simp only [coeff_add, coeff_C_mul_X, coeff_C_succ, add_zero]
      exact Int.gcd_dvd_left a b
    · have h0 : (C a * X + C b).coeff (k + 2) = 0 := by
        rw [coeff_add, coeff_C_mul, coeff_X_of_ne_one (by omega), mul_zero, coeff_C_succ, add_zero]
      rw [h0]
      exact dvd_zero (Int.gcd a b : ℤ)
  have heval : ∀ n : ℕ, f.eval (n : ℤ) = a * (n : ℤ) + b := fun n ↦ by
    rw [hf_eq]
    simp
  rw [hasInfinitelyManyPrimeValues_iff]
  simpa [heval] using infinite_prime_int_mul_add_of_coprime ha_pos hcop

/-! ### 8. Positive & Negative Witnesses and Landau's Problem -/

/-- Positive witness: `X : ℤ[X]` is a Bunyakovsky polynomial. -/
theorem isBunyakovsky_X : IsBunyakovsky (X : ℤ[X]) := by
  refine ⟨by simp, _root_.Polynomial.prime_X.irreducible, ?_⟩
  intro d hd
  have h1 : (d : ℤ) ∣ 1 := by simpa using hd 1 le_rfl
  exact_mod_cast Int.eq_one_of_dvd_one (Nat.cast_nonneg d) h1

/-- Positive witness: `X ^ 2 + 1 : ℤ[X]` is a Bunyakovsky polynomial. -/
theorem isBunyakovsky_sq_add_one : IsBunyakovsky (X ^ 2 + 1 : ℤ[X]) := by
  have hmon : (X ^ 2 + 1 : ℤ[X]).Monic := by
    have hlt : (1 : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by compute_degree!
    exact (_root_.Polynomial.monic_X_pow 2).add_of_left hlt
  have hdeg : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  refine ⟨by rw [hmon.leadingCoeff]; norm_num, ?_, ?_⟩
  · refine ⟨fun hu ↦ by
      have := _root_.Polynomial.natDegree_eq_zero_of_isUnit hu
      omega, fun a b hab ↦ ?_⟩
    have hne : (X ^ 2 + 1 : ℤ[X]) ≠ 0 := hmon.ne_zero
    have ha0 : a ≠ 0 := fun h0 ↦ hne (by simp [hab, h0])
    have hb0 : b ≠ 0 := fun h0 ↦ hne (by simp [hab, h0])
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← _root_.Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← _root_.Polynomial.leadingCoeff_mul, ← hab, hmon.leadingCoeff]
    have ha_u : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlc⟩
    have hb_u : IsUnit b.leadingCoeff :=
      isUnit_iff_exists_inv.mpr ⟨a.leadingCoeff, mul_comm a.leadingCoeff _ ▸ hlc⟩
    by_cases ha : a.natDegree = 0
    · left
      rw [_root_.Polynomial.eq_C_of_natDegree_eq_zero ha, show a.coeff 0 = a.leadingCoeff by
        rw [_root_.Polynomial.leadingCoeff, ha]]
      exact ha_u.map C
    · by_cases hb : b.natDegree = 0
      · right
        rw [_root_.Polynomial.eq_C_of_natDegree_eq_zero hb, show b.coeff 0 = b.leadingCoeff by
          rw [_root_.Polynomial.leadingCoeff, hb]]
        exact hb_u.map C
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        obtain ⟨r, hr⟩ : ∃ r : ℤ, a.eval r = 0 := by
          rcases Int.isUnit_iff.mp ha_u with h1 | h1
          · refine ⟨-(a.coeff 0), ?_⟩
            rw [_root_.Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq ha1)]
            have hc1 : a.coeff 1 = 1 := by simpa [_root_.Polynomial.leadingCoeff, ha1] using h1
            simp [hc1]
          · refine ⟨a.coeff 0, ?_⟩
            rw [_root_.Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq ha1)]
            have hc1 : a.coeff 1 = -1 := by simpa [_root_.Polynomial.leadingCoeff, ha1] using h1
            simp [hc1]
        have hfr : (X ^ 2 + 1 : ℤ[X]).eval r = 0 := by
          rw [hab, _root_.Polynomial.eval_mul, hr, zero_mul]
        simp only [eval_add, eval_pow, eval_X, eval_one] at hfr
        nlinarith [sq_nonneg r]
  · intro d hd
    have h1 : (d : ℤ) ∣ 2 := by simpa using hd 1 le_rfl
    have h2 : (d : ℤ) ∣ 5 := by simpa using hd 2 (by omega)
    have h1' : d ∣ 2 := Int.natCast_dvd_natCast.mp h1
    have h2' : d ∣ 5 := Int.natCast_dvd_natCast.mp h2
    have hgcd : d ∣ Nat.gcd 2 5 := Nat.dvd_gcd h1' h2'
    exact Nat.dvd_one.mp (by simpa using hgcd)

/-- Conditional consequence (Landau's fourth problem): Bunyakovsky's conjecture implies there are
infinitely many primes of the form `n ^ 2 + 1`. -/
theorem BunyakovskyConjecture.landau_sq_add_one (hB : BunyakovskyConjecture) :
    {n : ℕ | (n ^ 2 + 1).Prime}.Infinite := by
  have hinf :=
    hasInfinitelyManyPrimeValues_iff_natPrime.mp (hB (X ^ 2 + 1) isBunyakovsky_sq_add_one)
  refine hinf.mono fun n hn ↦ ?_
  have hev : (X ^ 2 + 1 : ℤ[X]).eval (n : ℤ) = ((n ^ 2 + 1 : ℕ) : ℤ) := by simp
  have hp := hn.2.2
  rw [hev, Int.toNat_natCast] at hp
  exact hp

/-- Negative witness: `-X` fails positive leading coefficient. -/
theorem not_isBunyakovsky_neg_X : ¬ IsBunyakovsky (-X : ℤ[X]) := by
  intro hf
  have h := hf.leadingCoeff_pos
  simp [_root_.Polynomial.leadingCoeff_neg] at h

/-- Negative witness: constant prime `C 2` fails `HasNoFixedPrimeDivisor` (and `natDegree_pos`). -/
theorem not_isBunyakovsky_C_two : ¬ IsBunyakovsky (C 2 : ℤ[X]) := by
  intro hf
  have := hf.natDegree_pos
  simp at this

/-- Negative witness: `X ^ 2 - 1 = (X - 1)(X + 1)` fails irreducibility. -/
theorem not_isBunyakovsky_sq_sub_one : ¬ IsBunyakovsky (X ^ 2 - 1 : ℤ[X]) := by
  intro hf
  have hfac : (X ^ 2 - 1 : ℤ[X]) = (X - 1) * (X + 1) := by ring
  rcases hf.irreducible.isUnit_or_isUnit hfac with hu | hu
  · have h := _root_.Polynomial.natDegree_eq_zero_of_isUnit hu
    have h1 : (X - 1 : ℤ[X]).natDegree = 1 := by compute_degree!
    omega
  · have h := _root_.Polynomial.natDegree_eq_zero_of_isUnit hu
    have h1 : (X + 1 : ℤ[X]).natDegree = 1 := by compute_degree!
    omega

end PaperLib.Polynomial
