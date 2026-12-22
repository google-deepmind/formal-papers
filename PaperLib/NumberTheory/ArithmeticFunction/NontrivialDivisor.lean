module

public import PaperLib.NumberTheory.ArithmeticFunction.FixedLengthFactorization
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.Binomial

/-!
# MacMahon Non-Trivial Divisor Functions and Associated Divisor Powers

This module develops the Dirichlet-convolution, combinatorial, and prime-factorization theory of
MacMahon's non-trivial divisor function $c_L = (\zeta - \mathbf{1})^{*L}$ and Lettington–Schmidt's
associated divisor function $c_L^{(-L)} = (\mathbf{1} - \mu)^{*L}$ under standard Lean axioms:

1. **`Ω`-filtration in the Dirichlet algebra (`ArithmeticFunction`)**: general vanishing of
   Dirichlet powers `(f ^ r) n = 0` and `(f ^ r * h) n = 0` whenever `f 1 = 0` and `Ω(n) < r`.
2. **MacMahon and associated divisor powers**: the non-trivial divisor indicator
   `ArithmeticFunction.zetaSubOne`, MacMahon's power `ArithmeticFunction.nontrivialDivisor`, the
   Möbius partner `ArithmeticFunction.oneSubMoebius`, Lettington–Schmidt's power
   `ArithmeticFunction.assocDivisorNeg`, and the convolution bridge
   `assocDivisorNeg L * (ζ : ArithmeticFunction ℤ) ^ L = nontrivialDivisor L`.
3. **Combinatorial enumeration bridges**:
   `nontrivialDivisor L n = #(Nat.fixedLengthFactorizations L n)` and
   `assocDivisorNeg L n = (-1) ^ (Ω(n) + L) * #(Nat.sqfreeOrderedFactorizations L n)`, with
   sign-cancelled, `natAbs`, `Ω`-vanishing, and maximal-length multinomial corollaries.
4. **MacMahon and Lettington–Schmidt prime-factorization formulas**: prime-exponent formulas for
   `ζ ^ m` and `μ ^ k`, upper-negation for `Ring.choose`, MacMahon's formula for
   `nontrivialDivisor L n` (`Nat.choose` and `Ring.choose` forms), and Lettington–Schmidt's formula
   for `assocDivisorNeg L n` (`Ring.choose` and `Nat.choose` forms).

## Main declarations

* `ArithmeticFunction.pow_apply_eq_zero_of_cardFactors_lt`,
  `ArithmeticFunction.pow_mul_apply_eq_zero_of_cardFactors_lt`: `Ω`-filtration vanishing of
  Dirichlet powers of arithmetic functions vanishing at `1`.
* `ArithmeticFunction.zetaSubOne`, `ArithmeticFunction.nontrivialDivisor`,
  `ArithmeticFunction.oneSubMoebius`, `ArithmeticFunction.assocDivisorNeg`,
  `ArithmeticFunction.assocDivisorNeg_mul_zeta_pow`: MacMahon and Lettington–Schmidt divisor powers.
* `ArithmeticFunction.nontrivialDivisor_eq_card_fixedLengthFactorizations`,
  `ArithmeticFunction.assocDivisorNeg_eq_signed_card_sqfreeOrderedFactorizations`,
  `ArithmeticFunction.neg_one_pow_mul_assocDivisorNeg`,
  `ArithmeticFunction.natAbs_assocDivisorNeg`: combinatorial bridges to ordered factorizations.
* `ArithmeticFunction.zeta_pow_apply_of_ne_zero`, `ArithmeticFunction.moebius_pow_apply_of_ne_zero`,
  `ArithmeticFunction.moebius_pow_apply_eq_prod_ringChoose`,
  `ArithmeticFunction.cast_nontrivialDivisor_eq_sum_choose`,
  `ArithmeticFunction.cast_nontrivialDivisor_eq_sum_ringChoose`,
  `ArithmeticFunction.assocDivisorNeg_eq_sum_ringChoose`,
  `ArithmeticFunction.assocDivisorNeg_eq_sum_choose`: MacMahon and Lettington–Schmidt formulas.

## References

* Harry Hylock, Matthew C. Lettington, Karl Michael Schmidt, *On c-polynomial factorisations*,
  arXiv:2609.38567 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace ArithmeticFunction

open scoped zeta Moebius Omega

/-! ### `Ω`-filtration vanishing in the Dirichlet algebra -/

section OmegaFiltration
/-- `Ω`-filtration vanishing of Dirichlet powers: if `f 1 = 0`, then `(f ^ r) n = 0` whenever
`Ω(n) < r`. -/
theorem pow_apply_eq_zero_of_cardFactors_lt {R : Type*} [Semiring R] {f : ArithmeticFunction R}
    (hf1 : f 1 = 0) {r n : ℕ} (h : cardFactors n < r) :
    (f ^ r) n = 0 := by
  induction r generalizing n with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ r ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact map_zero
    · rw [_root_.pow_succ', ArithmeticFunction.mul_apply]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hab
      obtain ⟨ha0, hb0⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hab
      rcases eq_or_ne ab.1 1 with ha1 | ha1
      · rw [ha1, hf1, zero_mul]
      · have hΩa : 1 ≤ cardFactors ab.1 := cardFactors_pos_iff_one_lt.mpr (by omega)
        have hΩn : cardFactors n = cardFactors ab.1 + cardFactors ab.2 := by
          rw [← hprod, cardFactors_mul ha0 hb0]
        rw [ih (by omega), mul_zero]

/-- `Ω`-filtration vanishing of convolved Dirichlet powers: if `f 1 = 0`, then `(f ^ r * h) n = 0`
for any `h : ArithmeticFunction R` whenever `Ω(n) < r`. -/
theorem pow_mul_apply_eq_zero_of_cardFactors_lt {R : Type*} [Semiring R]
    {f : ArithmeticFunction R} (hf1 : f 1 = 0) (h : ArithmeticFunction R) {r n : ℕ}
    (hlt : cardFactors n < r) :
    (f ^ r * h) n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact map_zero
  · rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hab
    obtain ⟨ha0, hb0⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hab
    have hΩn : cardFactors n = cardFactors ab.1 + cardFactors ab.2 := by
      rw [← hprod, cardFactors_mul ha0 hb0]
    rw [pow_apply_eq_zero_of_cardFactors_lt hf1 (by omega), zero_mul]
end OmegaFiltration

/-! ### MacMahon and associated divisor powers -/

section DivisorPowerDefs
/-- The non-trivial divisor indicator `ζ - 1` on `ℕ`, taking value `1` on integers `n > 1` and `0`
at `n = 0` and `n = 1`. -/
def zetaSubOne : ArithmeticFunction ℕ where
  toFun n := if 1 < n then 1 else 0
  map_zero' := rfl

/-- Definitional unfolding of `ArithmeticFunction.zetaSubOne`. -/
theorem zetaSubOne_def : zetaSubOne = ⟨fun n ↦ if 1 < n then 1 else 0, rfl⟩ := by rfl

@[simp, grind =]
theorem zetaSubOne_apply (n : ℕ) : zetaSubOne n = if 1 < n then 1 else 0 := by rfl

/-- `zetaSubOne` vanishes at `1`. -/
theorem zetaSubOne_one : zetaSubOne 1 = 0 := by rfl

/-- On integers `n > 1`, `zetaSubOne n = 1`. -/
theorem zetaSubOne_apply_of_one_lt {n : ℕ} (hn : 1 < n) : zetaSubOne n = 1 := by simp [hn]

@[simp, grind =]
theorem zetaSubOne_add_one : zetaSubOne + 1 = ζ := by ext (_ | _ | _) <;> simp

/-- Over any ring `R`, casting `zetaSubOne` into `ArithmeticFunction R` yields `ζ - 1`. -/
theorem coe_zetaSubOne {R : Type*} [Ring R] :
    (zetaSubOne : ArithmeticFunction R) = (ζ : ArithmeticFunction R) - 1 := by
  ext (_ | _ | _) <;> simp

/-- MacMahon's `L`-th non-trivial divisor function `c_L = (ζ - 1)^{*L}` in
`ArithmeticFunction ℕ`. -/
def nontrivialDivisor (L : ℕ) : ArithmeticFunction ℕ := zetaSubOne ^ L

/-- Definitional unfolding of `ArithmeticFunction.nontrivialDivisor`. -/
theorem nontrivialDivisor_def (L : ℕ) : nontrivialDivisor L = zetaSubOne ^ L := by rfl

@[simp, grind =]
theorem nontrivialDivisor_zero : nontrivialDivisor 0 = 1 := by rfl

@[simp, grind =]
theorem nontrivialDivisor_one : nontrivialDivisor 1 = zetaSubOne := by
  exact _root_.pow_one zetaSubOne

/-- Multiplicative step `nontrivialDivisor (L + 1) = zetaSubOne * nontrivialDivisor L`. -/
theorem nontrivialDivisor_succ (L : ℕ) :
    nontrivialDivisor (L + 1) = zetaSubOne * nontrivialDivisor L := by
  exact _root_.pow_succ' zetaSubOne L

/-- Convolution law `nontrivialDivisor (L₁ + L₂) = nontrivialDivisor L₁ * nontrivialDivisor L₂`. -/
theorem nontrivialDivisor_add (L₁ L₂ : ℕ) :
    nontrivialDivisor (L₁ + L₂) = nontrivialDivisor L₁ * nontrivialDivisor L₂ := by
  exact _root_.pow_add zetaSubOne L₁ L₂

private lemma natCoe_pow_aux {R : Type*} [Semiring R] (f : ArithmeticFunction ℕ) (L : ℕ) :
    ((f ^ L : ArithmeticFunction ℕ) : ArithmeticFunction R) = (f : ArithmeticFunction R) ^ L := by
  induction L with
  | zero => simp
  | succ L ih => rw [_root_.pow_succ', natCoe_mul, ih, _root_.pow_succ']

/-- Over any ring `R`, casting `nontrivialDivisor L` into `ArithmeticFunction R` yields
`(ζ - 1) ^ L`. -/
theorem coe_nontrivialDivisor {R : Type*} [Ring R] (L : ℕ) :
    (nontrivialDivisor L : ArithmeticFunction R) = ((ζ : ArithmeticFunction R) - 1) ^ L := by
  rw [nontrivialDivisor_def, natCoe_pow_aux, coe_zetaSubOne]

/-- The associated Möbius partner `1 - μ` in `ArithmeticFunction ℤ`, vanishing at `0` and `1` and
taking value `-μ(n)` for `n > 1`. -/
def oneSubMoebius : ArithmeticFunction ℤ := 1 - ArithmeticFunction.moebius

/-- Definitional unfolding of `ArithmeticFunction.oneSubMoebius`. -/
theorem oneSubMoebius_def : oneSubMoebius = 1 - ArithmeticFunction.moebius := by rfl

/-- Pointwise evaluation of `ArithmeticFunction.oneSubMoebius`. -/
theorem oneSubMoebius_apply (n : ℕ) :
    oneSubMoebius n = (1 : ArithmeticFunction ℤ) n - μ n := by rfl

@[simp, grind =]
theorem oneSubMoebius_one : oneSubMoebius 1 = 0 := by simp [oneSubMoebius_def]

/-- For `n > 1`, `oneSubMoebius n = -μ n`. -/
theorem oneSubMoebius_apply_of_one_lt {n : ℕ} (hn : 1 < n) : oneSubMoebius n = -μ n := by
  rw [oneSubMoebius_def, sub_apply, one_apply_ne hn.ne', zero_sub]

/-- At any prime `p`, `oneSubMoebius p = 1`. -/
theorem oneSubMoebius_apply_prime {p : ℕ} (hp : p.Prime) : oneSubMoebius p = 1 := by
  rw [oneSubMoebius_apply_of_one_lt hp.one_lt, moebius_apply_prime hp, neg_neg]

/-- Fundamental convolution identity `(1 - μ) * ζ = ζ - 1` in `ArithmeticFunction ℤ`. -/
@[simp, grind =]
theorem oneSubMoebius_mul_zeta :
    oneSubMoebius * (ζ : ArithmeticFunction ℤ) = zetaSubOne := by
  rw [oneSubMoebius_def, sub_mul, one_mul, moebius_mul_coe_zeta, coe_zetaSubOne]

/-- Lettington–Schmidt's associated divisor function `c_L^{(-L)} = (1 - μ)^{*L}` in
`ArithmeticFunction ℤ`. -/
def assocDivisorNeg (L : ℕ) : ArithmeticFunction ℤ := oneSubMoebius ^ L

/-- Definitional unfolding of `ArithmeticFunction.assocDivisorNeg`. -/
theorem assocDivisorNeg_def (L : ℕ) : assocDivisorNeg L = oneSubMoebius ^ L := by rfl

@[simp, grind =]
theorem assocDivisorNeg_zero : assocDivisorNeg 0 = 1 := by rfl

@[simp, grind =]
theorem assocDivisorNeg_one : assocDivisorNeg 1 = oneSubMoebius := by
  exact _root_.pow_one oneSubMoebius

/-- Multiplicative step `assocDivisorNeg (L + 1) = oneSubMoebius * assocDivisorNeg L`. -/
theorem assocDivisorNeg_succ (L : ℕ) :
    assocDivisorNeg (L + 1) = oneSubMoebius * assocDivisorNeg L := by
  exact _root_.pow_succ' oneSubMoebius L

/-- Convolution law `assocDivisorNeg (L₁ + L₂) = assocDivisorNeg L₁ * assocDivisorNeg L₂`. -/
theorem assocDivisorNeg_add (L₁ L₂ : ℕ) :
    assocDivisorNeg (L₁ + L₂) = assocDivisorNeg L₁ * assocDivisorNeg L₂ := by
  exact _root_.pow_add oneSubMoebius L₁ L₂

/-- Convolving `assocDivisorNeg L` with `ζ ^ L` in `ArithmeticFunction ℤ` recovers
`nontrivialDivisor L`. -/
theorem assocDivisorNeg_mul_zeta_pow (L : ℕ) :
    assocDivisorNeg L * (ζ : ArithmeticFunction ℤ) ^ L = nontrivialDivisor L := by
  rw [assocDivisorNeg_def, ← mul_pow, oneSubMoebius_mul_zeta, nontrivialDivisor_def,
    natCoe_pow_aux]
end DivisorPowerDefs

/-! ### Combinatorial bridges to ordered factorizations -/

section CombinatorialBridges
/-- MacMahon's `nontrivialDivisor L n` equals the exact number of length-`L` ordered non-trivial
factorizations of `n`. -/
theorem nontrivialDivisor_eq_card_fixedLengthFactorizations (L n : ℕ) :
    nontrivialDivisor L n = #(Nat.fixedLengthFactorizations L n) := by
  induction L generalizing n with
  | zero =>
    rw [nontrivialDivisor_zero, ArithmeticFunction.one_apply,
      Nat.card_fixedLengthFactorizations_zero]
  | succ L ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [nontrivialDivisor_succ, ArithmeticFunction.mul_apply,
        Nat.card_fixedLengthFactorizations_succ_eq_sum_divisorsAntidiagonal, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [zetaSubOne_apply, ih ab.2]
      split_ifs <;> simp

/-- Boundary evaluation `c_0(1) = 1`. -/
theorem nontrivialDivisor_zero_one : nontrivialDivisor 0 1 = 1 := by rfl

/-- Boundary evaluation `c_0(n) = 0` for `n ≠ 1`. -/
theorem nontrivialDivisor_zero_of_ne_one {n : ℕ} (hn : n ≠ 1) : nontrivialDivisor 0 n = 0 := by
  rw [nontrivialDivisor_zero, one_apply_ne hn]

/-- Boundary evaluation `c_1(n) = 1` for `n > 1`. -/
theorem nontrivialDivisor_one_of_one_lt {n : ℕ} (hn : 1 < n) : nontrivialDivisor 1 n = 1 := by
  rw [nontrivialDivisor_one, zetaSubOne_apply_of_one_lt hn]

/-- Whenever `Ω(n) < L`, `nontrivialDivisor L n = 0`. -/
theorem nontrivialDivisor_eq_zero_of_cardFactors_lt {L n : ℕ} (hL : cardFactors n < L) :
    nontrivialDivisor L n = 0 := by
  rw [nontrivialDivisor_def]
  exact pow_apply_eq_zero_of_cardFactors_lt zetaSubOne_one hL

/-- At the maximal length `L = Ω(n)` for `n ≠ 0`, `nontrivialDivisor (Ω n) n` equals the
prime-exponent multinomial coefficient. -/
theorem nontrivialDivisor_cardFactors_eq_multinomial {n : ℕ} (hn : n ≠ 0) :
    nontrivialDivisor (cardFactors n) n = Nat.multinomial n.primeFactors n.factorization := by
  rw [nontrivialDivisor_eq_card_fixedLengthFactorizations,
    Nat.fixedLengthFactorizations_cardFactors_eq_primeOrderedFactorizations,
    Nat.card_primeOrderedFactorizations_cardFactors hn]

/-- Signed combinatorial formula for Lettington–Schmidt's `assocDivisorNeg L n`:
`c_L^{(-L)}(n) = (-1) ^ (Ω(n) + L) * #(Nat.sqfreeOrderedFactorizations L n)`. -/
theorem assocDivisorNeg_eq_signed_card_sqfreeOrderedFactorizations (L n : ℕ) :
    assocDivisorNeg L n =
      (-1) ^ (cardFactors n + L) * (#(Nat.sqfreeOrderedFactorizations L n) : ℤ) := by
  induction L generalizing n with
  | zero =>
    rw [assocDivisorNeg_zero, ArithmeticFunction.one_apply,
      Nat.card_sqfreeOrderedFactorizations_zero]
    split_ifs with hn <;> simp [hn]
  | succ L ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [assocDivisorNeg_succ, ArithmeticFunction.mul_apply,
        Nat.card_sqfreeOrderedFactorizations_succ_eq_sum_divisorsAntidiagonal,
        Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hab
      obtain ⟨ha0, hb0⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hab
      split_ifs with hsq
      · obtain ⟨ha1, hasq⟩ := hsq
        have hΩn : cardFactors n = cardFactors ab.1 + cardFactors ab.2 := by
          rw [← hprod, cardFactors_mul ha0 hb0]
        have hu : oneSubMoebius ab.1 = (-1) ^ (cardFactors ab.1 + 1) := by
          rw [oneSubMoebius_apply_of_one_lt ha1, moebius_apply_of_squarefree hasq,
            _root_.pow_succ, mul_neg_one]
        rw [hu, ih ab.2, ← mul_assoc, ← _root_.pow_add]
        have hexp : cardFactors ab.1 + 1 + (cardFactors ab.2 + L) = cardFactors n + (L + 1) := by
          omega
        rw [hexp]
      · simp only [not_and_or, not_lt] at hsq
        rcases hsq with ha1 | hnsq
        · have ha_eq : ab.1 = 1 := by omega
          rw [ha_eq, oneSubMoebius_one, zero_mul]
        · rcases eq_or_ne ab.1 1 with ha_eq | ha_ne
          · rw [ha_eq, oneSubMoebius_one, zero_mul]
          · rw [oneSubMoebius_apply_of_one_lt (by omega),
              moebius_eq_zero_of_not_squarefree hnsq, neg_zero, zero_mul]

/-- Multiplying `assocDivisorNeg L n` by `(-1) ^ (Ω(n) + L)` recovers the exact count of length-`L`
ordered square-free non-trivial factorizations of `n`. -/
theorem neg_one_pow_mul_assocDivisorNeg (L n : ℕ) :
    (-1) ^ (cardFactors n + L) * assocDivisorNeg L n =
      #(Nat.sqfreeOrderedFactorizations L n) := by
  rw [assocDivisorNeg_eq_signed_card_sqfreeOrderedFactorizations, ← mul_assoc, ← _root_.pow_add,
    ← two_mul, _root_.pow_mul, neg_one_sq, one_pow, one_mul]

/-- The absolute value `(assocDivisorNeg L n).natAbs` equals the exact count of length-`L` ordered
square-free non-trivial factorizations of `n`. -/
theorem natAbs_assocDivisorNeg (L n : ℕ) :
    (assocDivisorNeg L n).natAbs = #(Nat.sqfreeOrderedFactorizations L n) := by
  rw [assocDivisorNeg_eq_signed_card_sqfreeOrderedFactorizations, Int.natAbs_mul,
    Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, Int.natAbs_natCast]

/-- Boundary evaluation `c_0^{(-0)}(1) = 1`. -/
theorem assocDivisorNeg_zero_one : assocDivisorNeg 0 1 = 1 := by rfl

/-- Boundary evaluation `c_0^{(-0)}(n) = 0` for `n ≠ 1`. -/
theorem assocDivisorNeg_zero_of_ne_one {n : ℕ} (hn : n ≠ 1) : assocDivisorNeg 0 n = 0 := by
  rw [assocDivisorNeg_zero, one_apply_ne hn]

/-- Whenever `Ω(n) < L`, `assocDivisorNeg L n = 0`. -/
theorem assocDivisorNeg_eq_zero_of_cardFactors_lt {L n : ℕ} (hL : cardFactors n < L) :
    assocDivisorNeg L n = 0 := by
  rw [assocDivisorNeg_def]
  exact pow_apply_eq_zero_of_cardFactors_lt oneSubMoebius_one hL

/-- At the maximal length `L = Ω(n)` for `n ≠ 0`, `assocDivisorNeg (Ω n) n` equals the
prime-exponent multinomial coefficient. -/
theorem assocDivisorNeg_cardFactors_eq_multinomial {n : ℕ} (hn : n ≠ 0) :
    assocDivisorNeg (cardFactors n) n = Nat.multinomial n.primeFactors n.factorization := by
  rw [assocDivisorNeg_eq_signed_card_sqfreeOrderedFactorizations, ← two_mul, _root_.pow_mul,
    neg_one_sq, one_pow, one_mul,
    Nat.sqfreeOrderedFactorizations_cardFactors_eq_primeOrderedFactorizations,
    Nat.card_primeOrderedFactorizations_cardFactors hn]
end CombinatorialBridges

/-! ### MacMahon and Lettington–Schmidt prime-factorization formulas -/

section MacMahonAndLettingtonSchmidt
private lemma isMultiplicative_dirichlet_pow {R : Type*} [CommSemiring R]
    {f : ArithmeticFunction R} (hf : f.IsMultiplicative) (m : ℕ) :
    (f ^ m).IsMultiplicative := by
  induction m with
  | zero => exact isMultiplicative_one
  | succ m ih => rw [_root_.pow_succ']; exact hf.mul ih

private lemma sum_range_choose_add (r a : ℕ) :
    ∑ j ∈ Finset.range (a + 1), (j + r).choose j = (a + (r + 1)).choose a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, show a + 1 + (r + 1) = a + (r + 1) + 1 by omega,
      show a + 1 + r = a + (r + 1) by omega, Nat.choose_succ_succ]

private lemma zeta_pow_prime_pow (m : ℕ) {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : 1 ≤ a) :
    (ζ ^ m) (p ^ a) = (a + m - 1).choose a := by
  cases m with
  | zero =>
    have hgt : 1 < p ^ a := one_lt_pow₀ hp.one_lt (by omega)
    rw [_root_.pow_zero, one_apply_ne hgt.ne', Nat.add_zero,
      Nat.choose_eq_zero_of_lt (by omega : a - 1 < a)]
  | succ r =>
    have hsucc : ∀ t b : ℕ, (ζ ^ (t + 1)) (p ^ b) = (b + t).choose b := by
      intro t
      induction t with
      | zero =>
        intro b
        rw [_root_.pow_one, zeta_apply_ne (pow_ne_zero b hp.ne_zero), Nat.add_zero, Nat.choose_self]
      | succ t ih =>
        intro b
        rw [_root_.pow_succ', zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
        simp only [ih]
        exact sum_range_choose_add t b
    rw [hsucc r a, show a + (r + 1) - 1 = a + r by omega]

/-- Prime-factorization formula for the `m`-th Dirichlet power `ζ ^ m` at any `n ≠ 0`. -/
theorem zeta_pow_apply_of_ne_zero (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (ζ ^ m) n = ∏ p ∈ n.primeFactors, (n.factorization p + m - 1).choose (n.factorization p) := by
  rw [(isMultiplicative_dirichlet_pow isMultiplicative_zeta m).multiplicative_factorization _ hn,
    Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  exact zeta_pow_prime_pow m hp_pr
    (hp_pr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp))

private lemma moebius_pow_prime_pow (k : ℕ) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (μ ^ k) (p ^ a) = (-1) ^ a * (k.choose a : ℤ) := by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ b =>
      have hgt : 1 < p ^ (b + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero b)
      rw [_root_.pow_zero, one_apply_ne hgt.ne', Nat.choose_zero_succ, Nat.cast_zero, mul_zero]
  | succ k ih =>
    rw [_root_.pow_succ', ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal fun x y ↦ μ x * (μ ^ k) y,
      Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    cases a with
    | zero => simpa using ih 0
    | succ b =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have htail : ∑ i ∈ Finset.range b,
          μ (p ^ (i + 2)) * (μ ^ k) (p ^ (b + 1) / p ^ (i + 2)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [moebius_apply_prime_pow hp (by omega), ite_eq_right_iff.mpr fun h ↦ by omega,
            zero_mul]
      have hdiv0 : p ^ (b + 1) / p ^ 0 = p ^ (b + 1) := by simp
      have hdiv1 : p ^ (b + 1) / p ^ 1 = p ^ b := by
        rw [Nat.pow_div (by omega : 1 ≤ b + 1) hp.pos, Nat.add_sub_cancel]
      rw [htail, zero_add, hdiv0, hdiv1, _root_.pow_zero, moebius_apply_one, _root_.pow_one,
        moebius_apply_prime hp, ih (b + 1), ih b, Nat.choose_succ_succ, Nat.cast_add]
      ring

/-- Upper-negation identity `Ring.choose ((a : ℤ) - k - 1) a = (-1) ^ a * k.choose a` for all
`a k : ℕ`. -/
theorem ringChoose_sub_one_eq_neg_one_pow (a k : ℕ) :
    Ring.choose ((a : ℤ) - (k : ℤ) - 1) a = (-1) ^ a * (k.choose a : ℤ) := by
  have hrew : ((a : ℤ) - (k : ℤ) - 1) = -((k : ℤ) + 1 - (a : ℤ)) := by ring
  rw [hrew, Ring.choose_neg, show (k : ℤ) + 1 - (a : ℤ) + (a : ℤ) - 1 = (k : ℤ) by ring,
    Ring.choose_natCast, Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul]
  simp

/-- Prime-factorization formula for the `k`-th Dirichlet power `μ ^ k` at any `n ≠ 0` in terms of
`Nat.choose`. -/
theorem moebius_pow_apply_of_ne_zero (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (μ ^ k) n =
      ∏ p ∈ n.primeFactors, ((-1) ^ n.factorization p * (k.choose (n.factorization p) : ℤ)) := by
  rw [(isMultiplicative_dirichlet_pow isMultiplicative_moebius k).multiplicative_factorization _ hn,
    Finsupp.prod, Nat.support_factorization]
  exact Finset.prod_congr rfl fun p hp ↦
    moebius_pow_prime_pow k (Nat.prime_of_mem_primeFactors hp) (n.factorization p)

/-- Prime-factorization formula for `μ ^ k` at any `n ≠ 0` in terms of `Ring.choose`. -/
theorem moebius_pow_apply_eq_prod_ringChoose (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (μ ^ k) n =
      ∏ p ∈ n.primeFactors,
        Ring.choose ((n.factorization p : ℤ) - (k : ℤ) - 1) (n.factorization p) := by
  rw [moebius_pow_apply_of_ne_zero k hn]
  exact Finset.prod_congr rfl fun p _ ↦ (ringChoose_sub_one_eq_neg_one_pow _ k).symm

private lemma sum_apply_int {ι : Type*} (s : Finset ι) (F : ι → ArithmeticFunction ℤ) (n : ℕ) :
    (∑ i ∈ s, F i) n = ∑ i ∈ s, F i n := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma intCast_mul_apply (c : ℤ) (f : ArithmeticFunction ℤ) (n : ℕ) :
    ((c : ArithmeticFunction ℤ) * f) n = c * f n := by
  rw [← zsmul_one, smul_mul_assoc, one_mul]; rfl

/-- **MacMahon's formula** (`Nat.choose` form): for every `n ≠ 0` and `L : ℕ`,
`(c_L(n) : ℤ) = ∑ k ∈ range (L + 1), (-1)^k * L.choose k * ∏ p ∈ n.primeFactors,
(v_p(n) + L - k - 1).choose (v_p(n))`. -/
theorem cast_nontrivialDivisor_eq_sum_choose {n : ℕ} (hn : n ≠ 0) (L : ℕ) :
    (nontrivialDivisor L n : ℤ) =
      ∑ k ∈ Finset.range (L + 1),
        (-1) ^ k * (L.choose k : ℤ) *
          ∏ p ∈ n.primeFactors,
            ((n.factorization p + L - k - 1).choose (n.factorization p) : ℤ) := by
  have hexp : (nontrivialDivisor L : ArithmeticFunction ℤ) =
      ∑ k ∈ Finset.range (L + 1),
        (((-1 : ℤ) ^ k * (L.choose k : ℤ) : ℤ) : ArithmeticFunction ℤ) *
          (ζ : ArithmeticFunction ℤ) ^ (L - k) := by
    rw [coe_nontrivialDivisor, sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast; ring
  have heval := congrArg (fun f : ArithmeticFunction ℤ ↦ f n) hexp
  rw [natCoe_apply, sum_apply_int] at heval; rw [heval]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [intCast_mul_apply, ← natCoe_pow_aux, natCoe_apply, zeta_pow_apply_of_ne_zero (L - k) hn,
    Nat.cast_prod]
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have ha : 1 ≤ n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  rw [show n.factorization p + (L - k) - 1 = n.factorization p + L - k - 1 by omega]

/-- **MacMahon's formula** (`Ring.choose` form): for every `n ≠ 0` and `L : ℕ`,
`(c_L(n) : ℤ)` is given by replacing the inner binomial factor with
`Ring.choose ((v_p(n) : ℤ) + L - k - 1) (v_p(n))`. -/
theorem cast_nontrivialDivisor_eq_sum_ringChoose {n : ℕ} (hn : n ≠ 0) (L : ℕ) :
    (nontrivialDivisor L n : ℤ) =
      ∑ k ∈ Finset.range (L + 1),
        (-1) ^ k * (L.choose k : ℤ) *
          ∏ p ∈ n.primeFactors,
            Ring.choose ((n.factorization p : ℤ) + (L : ℤ) - (k : ℤ) - 1)
              (n.factorization p) := by
  rw [cast_nontrivialDivisor_eq_sum_choose hn L]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have ha : 1 ≤ n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have hcast : ((n.factorization p + L - k - 1 : ℕ) : ℤ) =
      (n.factorization p : ℤ) + (L : ℤ) - (k : ℤ) - 1 := by omega
  rw [← hcast, Ring.choose_natCast]

/-- **Lettington–Schmidt's formula** (`Ring.choose` form): for every `n ≠ 0` and `L : ℕ`,
`c_L^{(-L)}(n) = ∑ k ∈ range (L + 1), (-1)^k * L.choose k * ∏ p ∈ n.primeFactors,
Ring.choose ((v_p(n) : ℤ) - k - 1) (v_p(n))`. -/
theorem assocDivisorNeg_eq_sum_ringChoose {n : ℕ} (hn : n ≠ 0) (L : ℕ) :
    assocDivisorNeg L n =
      ∑ k ∈ Finset.range (L + 1),
        (-1) ^ k * (L.choose k : ℤ) *
          ∏ p ∈ n.primeFactors,
            Ring.choose ((n.factorization p : ℤ) - (k : ℤ) - 1) (n.factorization p) := by
  have hexp : assocDivisorNeg L =
      ∑ k ∈ Finset.range (L + 1),
        (((-1 : ℤ) ^ k * (L.choose k : ℤ) : ℤ) : ArithmeticFunction ℤ) * μ ^ k := by
    rw [assocDivisorNeg_def, oneSubMoebius_def, sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_pow, one_pow, mul_one]; push_cast; ring
  have heval := congrArg (fun f : ArithmeticFunction ℤ ↦ f n) hexp
  rw [sum_apply_int] at heval; rw [heval]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intCast_mul_apply, moebius_pow_apply_eq_prod_ringChoose k hn]

/-- **Lettington–Schmidt's formula** (`Nat.choose` form): for every `n ≠ 0` and `L : ℕ`,
`c_L^{(-L)}(n) = ∑ k ∈ range (L + 1), (-1)^k * L.choose k * ∏ p ∈ n.primeFactors,
((-1) ^ v_p(n) * k.choose (v_p(n)))`. -/
theorem assocDivisorNeg_eq_sum_choose {n : ℕ} (hn : n ≠ 0) (L : ℕ) :
    assocDivisorNeg L n =
      ∑ k ∈ Finset.range (L + 1),
        (-1) ^ k * (L.choose k : ℤ) *
          ∏ p ∈ n.primeFactors,
            ((-1) ^ n.factorization p * (k.choose (n.factorization p) : ℤ)) := by
  rw [assocDivisorNeg_eq_sum_ringChoose hn L]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  exact Finset.prod_congr rfl fun p _ ↦ ringChoose_sub_one_eq_neg_one_pow _ k
end MacMahonAndLettingtonSchmidt

end ArithmeticFunction
