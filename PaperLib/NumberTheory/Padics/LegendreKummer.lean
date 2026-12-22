module

public import PaperLib.NumberTheory.Padics.MoritaGamma
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Legendre's Formula, Kummer's Carry Theorem, and Prime-Power Factorial Congruences

Base-`p` carry counts `Nat.padicCarries`, Kummer's theorem on the `p`-adic valuation of binomial
coefficients, Legendre's carry-digit identity for factorials and multinomial sums, zero-block
borrow lower bounds, and prime-power block congruences for `p`-coprime factorials and odd double
factorials.

## Main declarations

* `Nat.padicCarries`, `Nat.padicCarries_comm`, `Nat.padicCarries_eq_card_Ico`,
  `Nat.pow_le_mod_add_mod_iff`: base-`p` carry count for natural-number addition and modular
  characterization of carries.
* `Nat.factorization_add_choose_eq_padicCarries`, `Nat.factorization_choose_eq_padicCarries`,
  `Nat.padicValNat_choose_eq_padicCarries`: Kummer's theorem equating the `p`-adic multiplicity of
  binomial coefficients to base-`p` carry counts.
* `Nat.factorization_factorial_add`, `Nat.digits_sum_add_add_mul_padicCarries`,
  `Nat.sub_one_mul_padicCarries_eq_digits_sum`, `Nat.digits_sum_add_le`, `Nat.digits_sum_le`,
  `Nat.digits_sum_pos_of_pos`, `Nat.padicCarries_add_assoc`, `Nat.factorization_factorial_sum`,
  `Nat.sum_factorization_factorial_le`: Legendre's carry-digit identity, digit-sum subadditivity,
  associativity of carry counts, and factorial valuation bounds over finite sums.
* `Nat.one_le_padicCarries_of_mod_lt`, `Nat.sub_le_padicCarries_of_zero_block`: carry lower
  bounds from modular borrows and zero-digit blocks.
* `Nat.coprimeFactorial_add_pow_modEq`, `Nat.coprimeFactorial_two_two_mul`,
  `Nat.doubleFactorial_two_mul_add_pow_modEq`,
  `Nat.factorial_div_pow_mul_factorial_add_pow_modEq`, `Nat.factorial_div_pow_add_pow_modEq`:
  prime-power block congruences for `p`-coprime factorials, odd double factorials, and
  `p`-excised factorial quotients.

## References

* Christian Krattenthaler, Thomas W. Müller, *The congruence properties of Romik's sequence of
  Taylor coefficients of Jacobi's theta function $\theta_3$*, arXiv:2304.11471 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Finset Nat

namespace Nat

section Carries

/-- The number of base-`p` carries when adding `a` and `b` in `ℕ`, defined as the count of
indices `i ∈ {1, …, Nat.log p (a + b)}` where `p ^ i ≤ a % p ^ i + b % p ^ i`. -/
def padicCarries (p a b : ℕ) : ℕ :=
  #{i ∈ Finset.Ico 1 (Nat.log p (a + b) + 1) | p ^ i ≤ a % p ^ i + b % p ^ i}

/-- Definitional unfolding of `Nat.padicCarries`. -/
theorem padicCarries_def (p a b : ℕ) :
    padicCarries p a b =
      #{i ∈ Finset.Ico 1 (Nat.log p (a + b) + 1) | p ^ i ≤ a % p ^ i + b % p ^ i} := by
  rfl

/-- Base-`p` carry count is symmetric in the two addends. -/
theorem padicCarries_comm (p a b : ℕ) : padicCarries p a b = padicCarries p b a := by
  simp only [padicCarries_def, Nat.add_comm a b, Nat.add_comm (a % _)]

/-- Adding `0` on the left produces no base-`p` carries. -/
@[simp, grind =]
theorem padicCarries_zero_left (p b : ℕ) : padicCarries p 0 b = 0 := by
  rw [padicCarries_def]
  rcases le_or_gt p 1 with hp | hp
  · rw [Nat.log_of_left_le_one hp]
    simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    simp only [Nat.zero_mod, zero_add, not_le]
    exact Nat.mod_lt b (pow_pos (by omega) i)

/-- Adding `0` on the right produces no base-`p` carries. -/
@[simp, grind =]
theorem padicCarries_zero_right (p a : ℕ) : padicCarries p a 0 = 0 := by
  rw [padicCarries_comm, padicCarries_zero_left]

/-- For `1 < p` and any upper bound `B > Nat.log p (a + b)`, `padicCarries p a b` equals the
number of indices `i ∈ Finset.Ico 1 B` satisfying `p ^ i ≤ a % p ^ i + b % p ^ i`. -/
theorem padicCarries_eq_card_Ico {p a b B : ℕ} (hp : 1 < p) (hB : Nat.log p (a + b) < B) :
    padicCarries p a b = #{i ∈ Finset.Ico 1 B | p ^ i ≤ a % p ^ i + b % p ^ i} := by
  rw [padicCarries_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨fun ⟨⟨hi1, hi2⟩, hle⟩ ↦ ⟨⟨hi1, by omega⟩, hle⟩, fun ⟨⟨hi1, _⟩, hle⟩ ↦ ⟨⟨hi1, ?_⟩, hle⟩⟩
  have hpow : p ^ i ≤ a + b := hle.trans (Nat.add_le_add (Nat.mod_le a _) (Nat.mod_le b _))
  exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp hpow)

/-- For `0 < p`, a carry occurs at position `i` (`p ^ i ≤ a % p ^ i + b % p ^ i`) if and only
if `(a + b) % p ^ i < a % p ^ i`. -/
theorem pow_le_mod_add_mod_iff {p i a b : ℕ} (hp : 0 < p) :
    p ^ i ≤ a % p ^ i + b % p ^ i ↔ (a + b) % p ^ i < a % p ^ i := by
  have hm : 0 < p ^ i := pow_pos hp i
  have ha : a % p ^ i < p ^ i := Nat.mod_lt a hm
  have hb : b % p ^ i < p ^ i := Nat.mod_lt b hm
  rw [Nat.add_mod]
  generalize a % p ^ i = r₁ at ha ⊢
  generalize b % p ^ i = r₂ at hb ⊢
  by_cases h : p ^ i ≤ r₁ + r₂
  · obtain ⟨d, hd⟩ : ∃ d, r₁ + r₂ = d + p ^ i := ⟨_, (Nat.sub_add_cancel h).symm⟩
    rw [hd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

end Carries

section Kummer

/-- **Kummer's theorem (additive form)**: for a prime `p`, the multiplicity of `p` in
`(a + b).choose a` equals `padicCarries p a b`. -/
theorem factorization_add_choose_eq_padicCarries {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    ((a + b).choose a).factorization p = padicCarries p a b := by
  rw [add_comm a b, Nat.factorization_choose' hp (by rw [add_comm b a]; exact Nat.lt_succ_self _)]
  simp only [padicCarries_def]

/-- **Kummer's theorem**: for a prime `p` and `k ≤ n`, the multiplicity of `p` in `n.choose k`
equals `padicCarries p k (n - k)`. -/
theorem factorization_choose_eq_padicCarries {p : ℕ} (hp : p.Prime) {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k).factorization p = padicCarries p k (n - k) := by
  conv_lhs => rw [← Nat.add_sub_of_le hkn]
  exact factorization_add_choose_eq_padicCarries hp k (n - k)

/-- **Kummer's theorem (`padicValNat` form)**: for a prime `p` and `k ≤ n`, `padicValNat p
(n.choose k)` equals `padicCarries p k (n - k)`. -/
theorem padicValNat_choose_eq_padicCarries {p : ℕ} (hp : p.Prime) {n k : ℕ} (hkn : k ≤ n) :
    padicValNat p (n.choose k) = padicCarries p k (n - k) := by
  rw [padicValNat_def, ← Nat.factorization_def _ hp, factorization_choose_eq_padicCarries hp hkn]

end Kummer

section Legendre

/-- For a prime `p`, the multiplicity of `p` in `(a + b)!` equals the sum of the multiplicities
in `a!` and `b!` plus `padicCarries p a b`. -/
theorem factorization_factorial_add {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    (a + b)!.factorization p =
      (a)!.factorization p + (b)!.factorization p + padicCarries p a b := by
  have hmul : (a + b)! = (a + b).choose a * ((a)! * (b)!) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left] at h
    linarith
  have hchoose_ne : (a + b).choose a ≠ 0 := (Nat.choose_pos (Nat.le_add_right a b)).ne'
  have hab_ne : (a)! * (b)! ≠ 0 := mul_ne_zero (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b)
  rw [hmul, Nat.factorization_mul hchoose_ne hab_ne, FunLike.coe_add, Pi.add_apply,
    Nat.factorization_mul (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b), FunLike.coe_add,
    Pi.add_apply, factorization_add_choose_eq_padicCarries hp a b]
  ring

/-- **Legendre's carry-digit identity**: for a prime `p`, the base-`p` digit sum of `a + b` plus
`(p - 1) * padicCarries p a b` equals the sum of the base-`p` digit sums of `a` and `b`. -/
theorem digits_sum_add_add_mul_padicCarries {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    (p.digits (a + b)).sum + (p - 1) * padicCarries p a b =
      (p.digits a).sum + (p.digits b).sum := by
  have ha := Nat.sub_one_mul_factorization_factorial (n := a) hp
  have hb := Nat.sub_one_mul_factorization_factorial (n := b) hp
  have hab := Nat.sub_one_mul_factorization_factorial (n := a + b) hp
  have hsa : (p.digits a).sum ≤ a := Nat.digit_sum_le p a
  have hsb : (p.digits b).sum ≤ b := Nat.digit_sum_le p b
  have hsab : (p.digits (a + b)).sum ≤ a + b := Nat.digit_sum_le p (a + b)
  have hmul : (p - 1) * (a + b)!.factorization p =
      (p - 1) * (a)!.factorization p + (p - 1) * (b)!.factorization p +
        (p - 1) * padicCarries p a b := by
    rw [factorization_factorial_add hp a b]
    ring
  rw [ha, hb, hab] at hmul
  omega

/-- Subtraction form of Legendre's carry-digit identity: `(p - 1) * padicCarries p a b` equals
`(p.digits a).sum + (p.digits b).sum - (p.digits (a + b)).sum`. -/
theorem sub_one_mul_padicCarries_eq_digits_sum {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    (p - 1) * padicCarries p a b =
      (p.digits a).sum + (p.digits b).sum - (p.digits (a + b)).sum := by
  have h := digits_sum_add_add_mul_padicCarries hp a b
  omega

/-- Subadditivity of the base-`p` digit sum: `(p.digits (a + b)).sum ≤ (p.digits a).sum +
(p.digits b).sum`. -/
theorem digits_sum_add_le {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    (p.digits (a + b)).sum ≤ (p.digits a).sum + (p.digits b).sum := by
  have h := digits_sum_add_add_mul_padicCarries hp a b
  omega

/-- For a prime `p`, the sum of base-`p` digits of `n` is at most `n`. -/
theorem digits_sum_le {p : ℕ} (hp : p.Prime) (n : ℕ) : (p.digits n).sum ≤ n :=
  calc
    (p.digits n).sum ≤ Nat.ofDigits p (p.digits n) := Nat.sum_le_ofDigits (p.digits n) hp.one_le
    _ = n := Nat.ofDigits_digits p n

/-- For a prime `p` and positive `n`, the sum of base-`p` digits of `n` is positive. -/
theorem digits_sum_pos_of_pos {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 0 < n) :
    0 < (p.digits n).sum := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [Nat.digits_def' hp.one_lt hn, List.sum_cons]
    rcases lt_or_ge n p with hnp | hpn
    · rw [Nat.mod_eq_of_lt hnp]
      omega
    · have hdiv_pos : 0 < n / p := Nat.div_pos hpn hp.pos
      have hdiv_lt : n / p < n := Nat.div_lt_self hn hp.one_lt
      have ih_div := ih (n / p) hdiv_lt hdiv_pos
      omega

/-- Associativity cocycle identity for base-`p` carry counts: `padicCarries p a (b + c) +
padicCarries p b c = padicCarries p (a + b) c + padicCarries p a b`. -/
theorem padicCarries_add_assoc {p : ℕ} (hp : p.Prime) (a b c : ℕ) :
    padicCarries p a (b + c) + padicCarries p b c =
      padicCarries p (a + b) c + padicCarries p a b := by
  have h1 : (a + (b + c))!.factorization p =
      (a)!.factorization p + (b)!.factorization p + (c)!.factorization p +
        (padicCarries p a (b + c) + padicCarries p b c) := by
    rw [factorization_factorial_add hp a (b + c), factorization_factorial_add hp b c]
    ring
  have h2 : ((a + b) + c)!.factorization p =
      (a)!.factorization p + (b)!.factorization p + (c)!.factorization p +
        (padicCarries p (a + b) c + padicCarries p a b) := by
    rw [factorization_factorial_add hp (a + b) c, factorization_factorial_add hp a b]
    ring
  rw [← add_assoc a b c] at h1
  omega

/-- Legendre's identity for the factorial of a finite sum: `(p - 1) * (∑ x ∈ s, f x)!.factorization
p + (p.digits (∑ x ∈ s, f x)).sum = ∑ x ∈ s, f x`. -/
theorem factorization_factorial_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (f : ι → ℕ) :
    (p - 1) * (∑ x ∈ s, f x)!.factorization p + (p.digits (∑ x ∈ s, f x)).sum =
      ∑ x ∈ s, f x := by
  rw [Nat.sub_one_mul_factorization_factorial hp, Nat.sub_add_cancel (Nat.digit_sum_le p _)]

/-- Superadditivity of prime-power factorial valuation over finite sums:
`∑ x ∈ s, (f x)!.factorization p ≤ (∑ x ∈ s, f x)!.factorization p`. -/
theorem sum_factorization_factorial_le {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (f : ι → ℕ) :
    ∑ x ∈ s, (f x)!.factorization p ≤ (∑ x ∈ s, f x)!.factorization p := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, factorization_factorial_add hp]
    omega

end Legendre

section BorrowBounds

/-- If `(a + b) % p ^ k < a % p ^ k` for `1 < p` and `1 ≤ k`, then adding `a` and `b` in base `p`
produces at least one carry. -/
theorem one_le_padicCarries_of_mod_lt {p k a b : ℕ} (hp : 1 < p) (hk : 1 ≤ k)
    (h : (a + b) % p ^ k < a % p ^ k) : 1 ≤ padicCarries p a b := by
  have hcarry : p ^ k ≤ a % p ^ k + b % p ^ k := (pow_le_mod_add_mod_iff (by omega)).mpr h
  have hle_sum : p ^ k ≤ a + b :=
    hcarry.trans (Nat.add_le_add (Nat.mod_le a _) (Nat.mod_le b _))
  exact Finset.card_pos.mpr
    ⟨k, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hk, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp hle_sum)⟩, hcarry⟩⟩

/-- If `a + b = q * p ^ α + r` with `r < a < p ^ (β + 1)` and `β + 1 ≤ α`, then adding `a` and `b`
in base `p` produces at least `α - β` carries, one at each index `i ∈ {β + 1, …, α}`. -/
theorem sub_le_padicCarries_of_zero_block {p α β q r a b : ℕ} (hp : 1 < p) (hβα : β + 1 ≤ α)
    (hab : a + b = q * p ^ α + r) (hra : r < a) (ha : a < p ^ (β + 1)) :
    α - β ≤ padicCarries p a b := by
  have hsub : Finset.Ico (β + 1) (α + 1) ⊆
      {i ∈ Finset.Ico 1 (Nat.log p (a + b) + 1) | p ^ i ≤ a % p ^ i + b % p ^ i} := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hpow_le : p ^ (β + 1) ≤ p ^ i := Nat.pow_le_pow_right hp.le hi.1
    have hai : a < p ^ i := ha.trans_le hpow_le
    have hri : r < p ^ i := hra.trans hai
    have hab_mod : (a + b) % p ^ i = r := by
      rw [hab, show α = i + (α - i) by omega, pow_add,
        show q * (p ^ i * p ^ (α - i)) = (q * p ^ (α - i)) * p ^ i by ring,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hri]
    have hlt_mod : (a + b) % p ^ i < a % p ^ i := by
      rw [hab_mod, Nat.mod_eq_of_lt hai]
      exact hra
    have hcarry : p ^ i ≤ a % p ^ i + b % p ^ i :=
      (pow_le_mod_add_mod_iff (by omega)).mpr hlt_mod
    have hle_sum : p ^ i ≤ a + b :=
      hcarry.trans (Nat.add_le_add (Nat.mod_le a _) (Nat.mod_le b _))
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp hle_sum)⟩,
        hcarry⟩
  calc
    α - β = (Finset.Ico (β + 1) (α + 1)).card := by rw [Nat.card_Ico]; omega
    _ ≤ padicCarries p a b := Finset.card_le_card hsub

end BorrowBounds

section BlockCongruences

private lemma coprimeFactorial_add_pow_one_modEq {p : ℕ} [hp : Fact p.Prime] {e : ℕ}
    (he : 1 ≤ e) (hpe : p ≠ 2 ∨ e ≠ 2) (N : ℕ) :
    (Nat.coprimeFactorial p (N + p ^ e) : ℤ) ≡
      (if p = 2 then 1 else -1) * (Nat.coprimeFactorial p N : ℤ) [ZMOD (p ^ e : ℤ)] := by
  have hmor := PadicInt.moritaSeq_add_pow_modEq (p := p) he hpe (N + 1)
  rw [show N + 1 + p ^ e = (N + p ^ e) + 1 by omega,
    PadicInt.moritaSeq_succ_eq_neg_one_pow_mul_coprimeFactorial,
    PadicInt.moritaSeq_succ_eq_neg_one_pow_mul_coprimeFactorial] at hmor
  have hmul := hmor.mul_left ((-1 : ℤ) ^ (N + p ^ e + 1))
  have hpow_lhs : (-1 : ℤ) ^ (N + p ^ e + 1) * (-1 : ℤ) ^ (N + p ^ e + 1) = 1 := by
    rw [← pow_add, ← two_mul, (even_two.mul_right _).neg_one_pow]
  have hpow_rhs :
      (-1 : ℤ) ^ (N + p ^ e + 1) * (-1 : ℤ) ^ (N + 1) = if p = 2 then 1 else -1 := by
    rw [← pow_add, show N + p ^ e + 1 + (N + 1) = 2 * (N + 1) + p ^ e by ring, pow_add,
      (even_two.mul_right _).neg_one_pow, one_mul]
    rcases eq_or_ne p 2 with rfl | hp2
    · simp only [↓reduceIte]
      exact (Nat.even_pow.mpr ⟨even_two, by omega⟩).neg_one_pow
    · simp only [hp2, ↓reduceIte]
      exact (hp.out.eq_two_or_odd'.resolve_left hp2).pow.neg_one_pow
  rw [← mul_assoc, hpow_lhs, one_mul, ← mul_assoc, hpow_rhs] at hmul
  exact hmul

/-- **Prime-power block congruence for `p`-coprime factorials**: for a prime `p` and `1 ≤ e` with
`p ≠ 2 ∨ e ≠ 2`, shifting `N` by `a * p ^ e` multiplies `Nat.coprimeFactorial p N` by `1` when
`p = 2` and by `(-1) ^ a` when `p` is odd, modulo `p ^ e`. -/
theorem coprimeFactorial_add_pow_modEq {p : ℕ} [Fact p.Prime] {e : ℕ} (he : 1 ≤ e)
    (hpe : p ≠ 2 ∨ e ≠ 2) (N a : ℕ) :
    (Nat.coprimeFactorial p (N + a * p ^ e) : ℤ) ≡
      (if p = 2 then 1 else (-1 : ℤ) ^ a) * (Nat.coprimeFactorial p N : ℤ)
        [ZMOD (p ^ e : ℤ)] := by
  induction a with
  | zero => simp [Int.ModEq.refl]
  | succ a ih =>
    rw [show N + (a + 1) * p ^ e = (N + a * p ^ e) + p ^ e by ring]
    have h1 := coprimeFactorial_add_pow_one_modEq he hpe (N + a * p ^ e)
    have h2 := ih.mul_left (if p = 2 then 1 else -1)
    rw [show (if p = 2 then 1 else -1) *
        ((if p = 2 then 1 else (-1 : ℤ) ^ a) * (Nat.coprimeFactorial p N : ℤ)) =
        (if p = 2 then 1 else (-1 : ℤ) ^ (a + 1)) * (Nat.coprimeFactorial p N : ℤ) by
      split_ifs <;> ring] at h2
    exact h1.trans h2

/-- For every `n : ℕ`, the `2`-coprime factorial `Nat.coprimeFactorial 2 (2 * n)` equals the odd
double factorial `(2 * n - 1)‼`. -/
theorem coprimeFactorial_two_two_mul (n : ℕ) :
    Nat.coprimeFactorial 2 (2 * n) = (2 * n - 1)‼ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      coprimeFactorial_succ_of_dvd ⟨n + 1, by omega⟩,
      coprimeFactorial_succ_of_not_dvd (by omega), ih,
      show (2 * n + 1) + 1 - 1 = 2 * n + 1 by omega, doubleFactorial_add_one]

/-- **Prime-power block congruence for odd double factorials**: for `3 ≤ e` and `n, a : ℕ`,
`(2 * n + a * 2 ^ e - 1)‼ ≡ (2 * n - 1)‼ [MOD 2 ^ e]`. -/
theorem doubleFactorial_two_mul_add_pow_modEq {e : ℕ} (he : 3 ≤ e) (n a : ℕ) :
    (2 * n + a * 2 ^ e - 1)‼ ≡ (2 * n - 1)‼ [MOD 2 ^ e] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmul : 2 * n + a * 2 ^ e = 2 * (n + a * 2 ^ (e - 1)) := by
    rw [show 2 ^ e = 2 ^ ((e - 1) + 1) by congr 1; omega, pow_succ]
    ring
  rw [← Int.natCast_modEq_iff, Nat.cast_pow, Nat.cast_ofNat, hmul, ← coprimeFactorial_two_two_mul,
    ← hmul, ← coprimeFactorial_two_two_mul]
  simpa using coprimeFactorial_add_pow_modEq (p := 2) (by omega) (.inr (by omega)) (2 * n) a

/-- Division form of exact factorial splitting: `n! / p ^ (n / p) = (n / p)! * coprimeFactorial p
n`. -/
theorem factorial_div_pow_eq_factorial_mul_coprimeFactorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n ! / p ^ (n / p) = (n / p)! * Nat.coprimeFactorial p n := by
  rw [Nat.factorial_eq_pow_mul_factorial_mul_coprimeFactorial hp n, mul_assoc,
    Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]

/-- Expression of `Nat.coprimeFactorial p n` as `n! / (p ^ (n / p) * (n / p)!)`. -/
theorem factorial_div_pow_mul_factorial_eq_coprimeFactorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n ! / (p ^ (n / p) * (n / p)!) = Nat.coprimeFactorial p n := by
  rw [Nat.factorial_eq_pow_mul_factorial_mul_coprimeFactorial hp n,
    Nat.mul_div_cancel_left _ (mul_pos (pow_pos hp.pos _) (Nat.factorial_pos _))]

/-- **Prime-power block congruence for `p`-excised factorial quotients**: for a prime `p` and
`1 ≤ e` with `p ≠ 2 ∨ e ≠ 2`, `M! / (p ^ (M / p) * (M / p)!)` satisfies the `p ^ e` block
congruence upon shifting `M` by `a * p ^ e`. -/
theorem factorial_div_pow_mul_factorial_add_pow_modEq {p : ℕ} [hp : Fact p.Prime] {e : ℕ}
    (he : 1 ≤ e) (hpe : p ≠ 2 ∨ e ≠ 2) (N a : ℕ) :
    (((N + a * p ^ e)! /
        (p ^ ((N + a * p ^ e) / p) * ((N + a * p ^ e) / p)!) : ℕ) : ℤ) ≡
      (if p = 2 then 1 else (-1 : ℤ) ^ a) *
        (((N ! / (p ^ (N / p) * (N / p)!) : ℕ) : ℤ)) [ZMOD (p ^ e : ℤ)] := by
  rw [factorial_div_pow_mul_factorial_eq_coprimeFactorial hp.out,
    factorial_div_pow_mul_factorial_eq_coprimeFactorial hp.out]
  exact coprimeFactorial_add_pow_modEq he hpe N a

/-- **Prime-power block congruence for `n! / p ^ (n / p)`**: since
`n! / p ^ (n / p) = (n / p)! * Nat.coprimeFactorial p n` and
`(N + a * p ^ e) / p = N / p + a * p ^ (e - 1)` for `1 ≤ e`, shifting `N` by `a * p ^ e` replaces
`(N / p)!` by `(N / p + a * p ^ (e - 1))!` alongside the sign factor. -/
theorem factorial_div_pow_add_pow_modEq {p : ℕ} [hp : Fact p.Prime] {e : ℕ} (he : 1 ≤ e)
    (hpe : p ≠ 2 ∨ e ≠ 2) (N a : ℕ) :
    (((N + a * p ^ e)! / p ^ ((N + a * p ^ e) / p) : ℕ) : ℤ) ≡
      (if p = 2 then 1 else (-1 : ℤ) ^ a) *
        (((N / p + a * p ^ (e - 1))! : ℕ) : ℤ) * (Nat.coprimeFactorial p N : ℤ)
        [ZMOD (p ^ e : ℤ)] := by
  have hdiv : (N + a * p ^ e) / p = N / p + a * p ^ (e - 1) := by
    rw [show a * p ^ e = (a * p ^ (e - 1)) * p by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel he],
      Nat.add_mul_div_right _ _ hp.out.pos]
  rw [factorial_div_pow_eq_factorial_mul_coprimeFactorial hp.out, hdiv, Nat.cast_mul]
  have hcong := (coprimeFactorial_add_pow_modEq he hpe N a).mul_left
    (((N / p + a * p ^ (e - 1))! : ℕ) : ℤ)
  rw [show (((N / p + a * p ^ (e - 1))! : ℕ) : ℤ) *
      ((if p = 2 then 1 else (-1 : ℤ) ^ a) * (Nat.coprimeFactorial p N : ℤ)) =
      (if p = 2 then 1 else (-1 : ℤ) ^ a) *
        (((N / p + a * p ^ (e - 1))! : ℕ) : ℤ) * (Nat.coprimeFactorial p N : ℤ) by
    ring] at hcong
  exact hcong

end BlockCongruences

end Nat

end
