/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Shifted Divisor Convolution Kernels, Unconditional Summability, and Open Conjectures

This module develops the reusable index carrier, unconditional divisor growth and Taylor
cancellation estimates, unconditional absolute summability theorems (under standard Lean axioms),
and canonical open-conjecture predicates for infinite shifted divisor convolution sums over nonzero
integer pairs $n_1 + n_2 = n$ ($n \neq 0$) arising in string-theoretic scattering amplitudes and
analytic number theory.

Because infinite series in Lean evaluate to $0$ by totalization when not summable, establishing
unconditional absolute summability of every series before stating the conjectural identities ensures
that all three open conjectures carry their genuine analytic content with zero totalization vacuity.

## Main definitions

* `ArithmeticFunction.ShiftedConvPair`: canonical `@[ext]` index structure of pairs
  $(n_1, n_2) \in (\mathbb{Z} \setminus \{0\})^2$ satisfying $n_1 + n_2 = n$, equipped with
  coordinate subtraction identities (`snd_eq_sub`, `fst_eq_sub`, `fst_ne_self`, `snd_ne_self`),
  symmetry equivalence `swap`, negation equivalence `negEquiv`, subtype projection equivalence
  `equivSubtype`, `natEmbedding`, `DecidableEq`, and `Countable` and `Infinite` instances.
* `ArithmeticFunction.chesterKernel`, `ArithmeticFunction.chesterKernel_def`,
  `ArithmeticFunction.fedosovaKlingerLoganKernel₁`,
  `ArithmeticFunction.fedosovaKlingerLoganKernel₁_def`,
  `ArithmeticFunction.fedosovaKlingerLoganKernel₂`,
  `ArithmeticFunction.fedosovaKlingerLoganKernel₂_def`:
  the three real-valued weight kernels for shifted $\sigma_2$ and $\sigma_0$ convolutions, together
  with negation and swap invariances.
* `ArithmeticFunction.ChesterShiftedConvolutionConjecture`,
  `ArithmeticFunction.FedosovaKlingerLoganFirstConjecture`,
  `ArithmeticFunction.FedosovaKlingerLoganSecondConjecture`,
  `ArithmeticFunction.FedosovaKlingerLoganZeroConjecture`:
  canonical open-conjecture `Prop` predicates with `_def` and `_iff` lemmas, eliminators, and
  unconditional reductions to positive shifts $n > 0$.

## Main results

* `ArithmeticFunction.card_divisors_le_rpow_one_third`,
  `ArithmeticFunction.sigma_zero_le_rpow_one_third`,
  `ArithmeticFunction.sigma_two_le_cube`,
  `ArithmeticFunction.sigma_two_cast_le_cube`,
  `ArithmeticFunction.sigma_two_le_rpow_seven_thirds`:
  elementary sublinear power bound $\sigma_0(k) \le 256\, k^{1/3}$ for $k \neq 0$ and polynomial
  bounds $\sigma_2(k) \le k^3$ and $\sigma_2(k) \le 256\, k^{7/3}$.
* `ArithmeticFunction.abs_log_one_sub_add_sum_le`,
  `ArithmeticFunction.abs_chesterKernel_le`,
  `ArithmeticFunction.abs_fedosovaKlingerLoganKernel₁_le`,
  `ArithmeticFunction.abs_fedosovaKlingerLoganKernel₂_le`:
  sharp asymptotic Taylor cancellation bounds of orders $O(|n|^6 / |m|^6)$, $O(|n|^2 / |m|^2)$,
  and $O(|n|^4 / |m|^4)$ for $|m| \ge 2|n|$ ($n \neq 0$).
* `ArithmeticFunction.summable_chesterShiftedConv_real`,
  `ArithmeticFunction.summable_chesterShiftedConv`,
  `ArithmeticFunction.summable_fedosovaKlingerLoganFirst`,
  `ArithmeticFunction.summable_fedosovaKlingerLoganFirst_complex`,
  `ArithmeticFunction.summable_fedosovaKlingerLoganSecond`,
  `ArithmeticFunction.summable_fedosovaKlingerLoganSecond_complex`:
  unconditional summability in $\mathbb{R}$ and $\mathbb{C}$ of all three conjectural series for
  every $n \neq 0$.
* `ArithmeticFunction.chesterShiftedConvolutionConjecture_iff_pos`,
  `ArithmeticFunction.fedosovaKlingerLoganFirstConjecture_iff_pos`,
  `ArithmeticFunction.fedosovaKlingerLoganSecondConjecture_iff_pos`,
  `ArithmeticFunction.fedosovaKlingerLoganZeroConjecture_iff_pos`:
  unconditional reductions of the open conjectures to positive shifts $n > 0$.

## References

* M. B. Green, S. D. Miller, and P. Vanhove, *Commun. Number Theory Phys.* **9** (2015),
  307–344, `doi:10.4310/CNTP.2015.v9.n2.a3`.
* S. M. Chester, M. B. Green, S. S. Pufu, Y. Wang, and C. Wen, *J. High Energy Phys.*
  **2021**, no. 4, Paper No. 212, `doi:10.1007/JHEP04(2021)212`.
* K. Fedosova and K. Klinger-Logan, *J. Number Theory* **260** (2024), 151–172,
  `doi:10.1016/j.jnt.2024.01.012`.
* Kim Klinger-Logan, Ksenia Fedosova, *Shifted convolution sums motivated by string theory*,
  arXiv:2307.03144 (2023) (source licensed under CC BY 4.0).

## Tags

arithmetic function, divisor function, shifted convolution, summability, open conjecture
-/

public section

namespace ArithmeticFunction

/-! ### 1. Nonzero Integer Shifted-Convolution Carrier -/

/-- An ordered pair $(n_1, n_2)$ of nonzero integers whose sum equals the shift $n \in \mathbb{Z}$,
serving as the canonical index type for bilateral shifted arithmetic convolutions. -/
@[ext]
structure ShiftedConvPair (n : ℤ) where
  /-- First nonzero integer summand $n_1$. -/
  fst : ℤ
  /-- Second nonzero integer summand $n_2$. -/
  snd : ℤ
  /-- Nonvanishing of the first summand: $n_1 \neq 0$. -/
  fst_ne_zero : fst ≠ 0
  /-- Nonvanishing of the second summand: $n_2 \neq 0$. -/
  snd_ne_zero : snd ≠ 0
  /-- Additive shift relation: $n_1 + n_2 = n$. -/
  add_eq : fst + snd = n

/-- Decidable equality on `ShiftedConvPair n`, checking equality of both coordinates. -/
instance instDecidableEqShiftedConvPair {n : ℤ} : DecidableEq (ShiftedConvPair n) :=
  fun p q ↦
    if h1 : p.fst = q.fst then
      if h2 : p.snd = q.snd then isTrue (ShiftedConvPair.ext h1 h2)
      else isFalse fun h ↦ h2 (congrArg ShiftedConvPair.snd h)
    else isFalse fun h ↦ h1 (congrArg ShiftedConvPair.fst h)

namespace ShiftedConvPair

/-- The second coordinate of `p : ShiftedConvPair n` equals `n - p.fst`. -/
theorem snd_eq_sub {n : ℤ} (p : ShiftedConvPair n) : p.snd = n - p.fst := by
  linarith [p.add_eq]

/-- The first coordinate of `p : ShiftedConvPair n` equals `n - p.snd`. -/
theorem fst_eq_sub {n : ℤ} (p : ShiftedConvPair n) : p.fst = n - p.snd := by
  linarith [p.add_eq]

/-- The first coordinate of `p : ShiftedConvPair n` is distinct from `n` since `p.snd ≠ 0`. -/
theorem fst_ne_self {n : ℤ} (p : ShiftedConvPair n) : p.fst ≠ n := by
  intro h
  exact p.snd_ne_zero (by linarith [p.add_eq])

/-- The second coordinate of `p : ShiftedConvPair n` is distinct from `n` since `p.fst ≠ 0`. -/
theorem snd_ne_self {n : ℤ} (p : ShiftedConvPair n) : p.snd ≠ n := by
  intro h
  exact p.fst_ne_zero (by linarith [p.add_eq])

/-- Two elements of `ShiftedConvPair n` are equal if their first coordinates agree. -/
theorem ext_fst {n : ℤ} {p q : ShiftedConvPair n} (h : p.fst = q.fst) : p = q := by
  ext
  · exact h
  · rw [p.snd_eq_sub, q.snd_eq_sub, h]

/-- Two elements of `ShiftedConvPair n` are equal if their second coordinates agree. -/
theorem ext_snd {n : ℤ} {p q : ShiftedConvPair n} (h : p.snd = q.snd) : p = q := by
  ext
  · rw [p.fst_eq_sub, q.fst_eq_sub, h]
  · exact h

/-- Coordinate-swapping involution `(n₁, n₂) ↦ (n₂, n₁)` on `ShiftedConvPair n`. -/
@[expose]
def swap (n : ℤ) : ShiftedConvPair n ≃ ShiftedConvPair n where
  toFun p := ⟨p.snd, p.fst, p.snd_ne_zero, p.fst_ne_zero, by linarith [p.add_eq]⟩
  invFun p := ⟨p.snd, p.fst, p.snd_ne_zero, p.fst_ne_zero, by linarith [p.add_eq]⟩
  left_inv p := by ext <;> rfl
  right_inv p := by ext <;> rfl

/-- Pointwise evaluation formula for `swap n`. -/
@[simp, grind =]
theorem swap_apply (n : ℤ) (p : ShiftedConvPair n) :
    swap n p = ⟨p.snd, p.fst, p.snd_ne_zero, p.fst_ne_zero, by linarith [p.add_eq]⟩ :=
  rfl

/-- Pointwise evaluation formula for `(swap n).symm`. -/
@[simp, grind =]
theorem swap_symm_apply (n : ℤ) (p : ShiftedConvPair n) :
    (swap n).symm p = ⟨p.snd, p.fst, p.snd_ne_zero, p.fst_ne_zero, by linarith [p.add_eq]⟩ :=
  rfl

/-- Coordinate-negation equivalence `(n₁, n₂) ↦ (-n₁, -n₂)` identifying `ShiftedConvPair n` with
`ShiftedConvPair (-n)`. -/
@[expose]
def negEquiv (n : ℤ) : ShiftedConvPair n ≃ ShiftedConvPair (-n) where
  toFun p := ⟨-p.fst, -p.snd, neg_ne_zero.mpr p.fst_ne_zero, neg_ne_zero.mpr p.snd_ne_zero,
    by linarith [p.add_eq]⟩
  invFun q := ⟨-q.fst, -q.snd, neg_ne_zero.mpr q.fst_ne_zero, neg_ne_zero.mpr q.snd_ne_zero,
    by linarith [q.add_eq]⟩
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

/-- Pointwise evaluation formula for `negEquiv n`. -/
@[simp, grind =]
theorem negEquiv_apply (n : ℤ) (p : ShiftedConvPair n) :
    negEquiv n p = ⟨-p.fst, -p.snd, neg_ne_zero.mpr p.fst_ne_zero,
      neg_ne_zero.mpr p.snd_ne_zero, by linarith [p.add_eq]⟩ :=
  rfl

/-- Pointwise evaluation formula for `(negEquiv n).symm`. -/
@[simp, grind =]
theorem negEquiv_symm_apply (n : ℤ) (q : ShiftedConvPair (-n)) :
    (negEquiv n).symm q = ⟨-q.fst, -q.snd, neg_ne_zero.mpr q.fst_ne_zero,
      neg_ne_zero.mpr q.snd_ne_zero, by linarith [q.add_eq]⟩ :=
  rfl

/-- Projection equivalence identifying `ShiftedConvPair n` with `{m : ℤ // m ≠ 0 ∧ m ≠ n}` via
`p ↦ p.fst` and `m ↦ (m, n - m)`. -/
@[expose]
def equivSubtype (n : ℤ) : ShiftedConvPair n ≃ {m : ℤ // m ≠ 0 ∧ m ≠ n} where
  toFun p := ⟨p.fst, p.fst_ne_zero, p.fst_ne_self⟩
  invFun m := ⟨m.val, n -
    m.val, m.property.1, sub_ne_zero.mpr m.property.2.symm, add_sub_cancel m.val n⟩
  left_inv _ := ext_fst rfl
  right_inv _ := Subtype.ext rfl

/-- Pointwise evaluation formula for `equivSubtype n`. -/
@[simp, grind =]
theorem equivSubtype_apply (n : ℤ) (p : ShiftedConvPair n) :
    equivSubtype n p = ⟨p.fst, p.fst_ne_zero, p.fst_ne_self⟩ :=
  rfl

/-- Pointwise evaluation formula for `(equivSubtype n).symm`. -/
@[simp, grind =]
theorem equivSubtype_symm_apply (n : ℤ) (m : {m : ℤ // m ≠ 0 ∧ m ≠ n}) :
    (equivSubtype n).symm m =
      ⟨m.val, n - m.val, m.property.1, sub_ne_zero.mpr m.property.2.symm, add_sub_cancel m.val n⟩ :=
  rfl

/-- `ShiftedConvPair n` is countable for every shift `n : ℤ`. -/
instance instCountable (n : ℤ) : Countable (ShiftedConvPair n) :=
  (equivSubtype n).injective.countable

/-- Explicit infinite family of elements in `ShiftedConvPair n` indexed by `k : ℕ`, with first
coordinate `|n| + k + 1`. -/
@[expose]
def natEmbedding (n : ℤ) (k : ℕ) : ShiftedConvPair n :=
  ⟨|n| + (k : ℤ) + 1, n - (|n| + (k : ℤ) + 1),
    by have := abs_nonneg n; omega,
    by have := le_abs_self n; omega,
    add_sub_cancel _ _⟩

private lemma natEmbedding_injective (n : ℤ) : Function.Injective (natEmbedding n) := by
  intro j k h
  have hfst : (natEmbedding n j).fst = (natEmbedding n k).fst := congrArg fst h
  dsimp only [natEmbedding] at hfst
  omega

/-- `ShiftedConvPair n` is infinite for every shift `n : ℤ`. -/
instance instInfinite (n : ℤ) : Infinite (ShiftedConvPair n) :=
  Infinite.of_injective (natEmbedding n) (natEmbedding_injective n)

end ShiftedConvPair

/-! ### 2. Unconditional Divisor Power Bounds -/

private lemma nat_succ_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => omega
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

private lemma nat_succ_cube_le_sixty_four_mul_two_pow (a : ℕ) :
    (a + 1) ^ 3 ≤ 64 * 2 ^ a := by
  induction a with
  | zero => omega
  | succ a ih =>
    match a with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | m + 3 =>
      calc (m + 5) ^ 3
          ≤ (m + 5) ^ 3 + (m ^ 3 + 9 * m ^ 2 + 21 * m + 3) := Nat.le_add_right _ _
        _ = 2 * (m + 4) ^ 3 := by ring
        _ ≤ 2 * (64 * 2 ^ (m + 3)) := Nat.mul_le_mul_left 2 ih
        _ = 64 * 2 ^ (m + 4) := by ring

private lemma prime_factor_cube_le {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a + 1) ^ 3 ≤ (if p < 8 then 64 else 1) * p ^ a := by
  split_ifs with h8
  · exact (nat_succ_cube_le_sixty_four_mul_two_pow a).trans
      (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hp.two_le a))
  · simp only [one_mul]
    have hp8 : 8 ≤ p := not_lt.mp h8
    calc (a + 1) ^ 3 ≤ (2 ^ a) ^ 3 := Nat.pow_le_pow_left (nat_succ_le_two_pow a) 3
      _ = 8 ^ a := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ p ^ a := Nat.pow_le_pow_left hp8 a

private lemma card_primeFactors_lt_eight_le (k : ℕ) :
    (k.primeFactors.filter (· < 8)).card ≤ 4 := by
  have hsub : k.primeFactors.filter (· < 8) ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hprime : p.Prime := (Nat.mem_primeFactors.mp hp.1).1
    have h2 : 2 ≤ p := hprime.two_le
    have h8 : p < 8 := hp.2
    interval_cases p
    · decide
    · decide
    · exfalso; exact absurd hprime (by decide)
    · decide
    · exfalso; exact absurd hprime (by decide)
    · decide
  exact (Finset.card_le_card hsub).trans (by decide)

private lemma card_divisors_cube_le {k : ℕ} (hk : k ≠ 0) :
    (Nat.divisors k).card ^ 3 ≤ 256 ^ 3 * k := by
  have hprod_k : ∏ p ∈ k.primeFactors, p ^ k.factorization p = k := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hk
  calc (Nat.divisors k).card ^ 3
      = (∏ p ∈ k.primeFactors, (k.factorization p + 1)) ^ 3 := by rw [Nat.card_divisors hk]
    _ = ∏ p ∈ k.primeFactors, (k.factorization p + 1) ^ 3 := by rw [Finset.prod_pow]
    _ ≤ ∏ p ∈ k.primeFactors, ((if p < 8 then 64 else 1) * p ^ k.factorization p) :=
        Finset.prod_le_prod fun p hp ↦
          prime_factor_cube_le (Nat.mem_primeFactors.mp hp).1 _
    _ = (∏ p ∈ k.primeFactors, if p < 8 then 64 else 1) *
          (∏ p ∈ k.primeFactors, p ^ k.factorization p) := Finset.prod_mul_distrib
    _ = 64 ^ (k.primeFactors.filter (· < 8)).card * k := by
        rw [← Finset.prod_filter, Finset.prod_const, hprod_k]
    _ ≤ 64 ^ 4 * k :=
        Nat.mul_le_mul_right k
          (Nat.pow_le_pow_right (by omega) (card_primeFactors_lt_eight_le k))
    _ = 256 ^ 3 * k := by norm_num

/-- Elementary sublinear power bound on the divisor-counting function: for every nonzero natural
number `k ≠ 0`, `((Nat.divisors k).card : ℝ) ≤ 256 * (k : ℝ) ^ (1 / 3 : ℝ)`. -/
theorem card_divisors_le_rpow_one_third {k : ℕ} (hk : k ≠ 0) :
    ((Nat.divisors k).card : ℝ) ≤ 256 * (k : ℝ) ^ (1 / 3 : ℝ) := by
  have hcube : ((Nat.divisors k).card : ℝ) ^ (3 : ℕ) ≤ (256 : ℝ) ^ (3 : ℕ) * (k : ℝ) := by
    exact_mod_cast card_divisors_cube_le hk
  have hrpow := Real.rpow_le_rpow (by positivity) hcube (by positivity : (0 : ℝ) ≤ 1 / 3)
  have hlhs : (((Nat.divisors k).card : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) =
      ((Nat.divisors k).card : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hrhs : ((256 : ℝ) ^ (3 : ℕ) * (k : ℝ)) ^ (1 / 3 : ℝ) =
      256 * (k : ℝ) ^ (1 / 3 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    norm_num
  linarith

/-- Elementary sublinear power bound on `ArithmeticFunction.sigma 0`: for every nonzero natural
number `k ≠ 0`, `(sigma 0 k : ℝ) ≤ 256 * (k : ℝ) ^ (1 / 3 : ℝ)`. -/
theorem sigma_zero_le_rpow_one_third {k : ℕ} (hk : k ≠ 0) :
    (sigma 0 k : ℝ) ≤ 256 * (k : ℝ) ^ (1 / 3 : ℝ) := by
  rw [sigma_zero_apply]
  exact card_divisors_le_rpow_one_third hk

private lemma sigma_two_le_card_divisors_mul_sq {k : ℕ} (hk : k ≠ 0) :
    sigma 2 k ≤ k.divisors.card * k ^ 2 := by
  rw [sigma_apply]
  calc ∑ d ∈ k.divisors, d ^ 2
      ≤ ∑ _d ∈ k.divisors, k ^ 2 :=
        Finset.sum_le_sum fun d hd ↦
          Nat.pow_le_pow_left
            (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) (Nat.mem_divisors.mp hd).1) 2
    _ = k.divisors.card * k ^ 2 := by rw [Finset.sum_const, smul_eq_mul]

/-- Natural-number cubic upper bound `sigma 2 k ≤ k ^ 3` for all `k : ℕ`. -/
theorem sigma_two_le_cube (k : ℕ) : sigma 2 k ≤ k ^ 3 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hsub : k.divisors ⊆ Finset.Icc 1 k := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hk),
        Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hd.1⟩
    calc sigma 2 k
        ≤ k.divisors.card * k ^ 2 := sigma_two_le_card_divisors_mul_sq hk
      _ ≤ k * k ^ 2 := by
          have hcard : k.divisors.card ≤ k := by simpa using Finset.card_le_card hsub
          exact Nat.mul_le_mul_right (k ^ 2) hcard
      _ = k ^ 3 := by ring

/-- Real-cast cubic upper bound `(sigma 2 k : ℝ) ≤ (k : ℝ) ^ 3` for all `k : ℕ`. -/
theorem sigma_two_cast_le_cube (k : ℕ) : (sigma 2 k : ℝ) ≤ (k : ℝ) ^ 3 := by
  exact_mod_cast sigma_two_le_cube k

/-- Sub-cubic power bound `(sigma 2 k : ℝ) ≤ 256 * (k : ℝ) ^ (7 / 3 : ℝ)` for every nonzero
natural number `k ≠ 0`, obtained by combining `d ^ 2 ≤ k ^ 2` with
`card_divisors_le_rpow_one_third`. -/
theorem sigma_two_le_rpow_seven_thirds {k : ℕ} (hk : k ≠ 0) :
    (sigma 2 k : ℝ) ≤ 256 * (k : ℝ) ^ (7 / 3 : ℝ) := by
  have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hcast : (sigma 2 k : ℝ) ≤ ((Nat.divisors k).card : ℝ) * (k : ℝ) ^ (2 : ℕ) := by
    exact_mod_cast sigma_two_le_card_divisors_mul_sq hk
  calc (sigma 2 k : ℝ)
      ≤ ((Nat.divisors k).card : ℝ) * (k : ℝ) ^ (2 : ℕ) := hcast
    _ ≤ (256 * (k : ℝ) ^ (1 / 3 : ℝ)) * (k : ℝ) ^ (2 : ℕ) := by
        gcongr
        exact card_divisors_le_rpow_one_third hk
    _ = 256 * ((k : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (2 : ℝ)) := by
        rw [← Real.rpow_two]
        ring
    _ = 256 * (k : ℝ) ^ (7 / 3 : ℝ) := by
        rw [← Real.rpow_add hkpos]
        norm_num

/-! ### 3. Weight Kernels and Symmetries -/

/-- The weight kernel for the Chester--Green--Pufu--Wang--Wen shifted $\sigma_2$ convolution:
$$\varphi_{\mathrm{C}}(n; n_1, n_2) = 30 - \frac{n^2}{4 n_1^2} - \frac{n^2}{4 n_2^2}
  - \frac{3 n}{n_1} - \frac{3 n}{n_2}
  + \left(15 - \frac{30 n_1}{n}\right) \log |n_1|
  + \left(15 - \frac{30 n_2}{n}\right) \log |n_2|.$$ -/
@[expose]
noncomputable def chesterKernel (n n₁ n₂ : ℤ) : ℝ :=
  30 - (n : ℝ) ^ 2 / (4 * (n₁ : ℝ) ^ 2) - (n : ℝ) ^ 2 / (4 * (n₂ : ℝ) ^ 2)
    - 3 * (n : ℝ) / (n₁ : ℝ) - 3 * (n : ℝ) / (n₂ : ℝ)
    + (15 - 30 * (n₁ : ℝ) / (n : ℝ)) * Real.log |(n₁ : ℝ)|
    + (15 - 30 * (n₂ : ℝ) / (n : ℝ)) * Real.log |(n₂ : ℝ)|

/-- Definitional formula for `chesterKernel`. -/
theorem chesterKernel_def (n n₁ n₂ : ℤ) :
    chesterKernel n n₁ n₂ =
      30 - (n : ℝ) ^ 2 / (4 * (n₁ : ℝ) ^ 2) - (n : ℝ) ^ 2 / (4 * (n₂ : ℝ) ^ 2)
        - 3 * (n : ℝ) / (n₁ : ℝ) - 3 * (n : ℝ) / (n₂ : ℝ)
        + (15 - 30 * (n₁ : ℝ) / (n : ℝ)) * Real.log |(n₁ : ℝ)|
        + (15 - 30 * (n₂ : ℝ) / (n : ℝ)) * Real.log |(n₂ : ℝ)| :=
  rfl

/-- Negation invariance of `chesterKernel` under `(n, n₁, n₂) ↦ (-n, -n₁, -n₂)`. -/
@[simp, grind =]
theorem chesterKernel_neg (n n₁ n₂ : ℤ) :
    chesterKernel (-n) (-n₁) (-n₂) = chesterKernel n n₁ n₂ := by
  simp only [chesterKernel, Int.cast_neg, even_two.neg_pow, abs_neg]
  ring_nf

/-- Symmetry of `chesterKernel` under swapping `n₁` and `n₂`. -/
theorem chesterKernel_swap (n n₁ n₂ : ℤ) :
    chesterKernel n n₂ n₁ = chesterKernel n n₁ n₂ := by
  simp only [chesterKernel]
  ring

/-- The first weight kernel of Fedosova and Klinger-Logan for shifted $\sigma_0$ convolutions:
$$\varphi_{\mathrm{FKL}, 1}(n; n_1, n_2)
  = 2 + \frac{n_2 - n_1}{n} \log \frac{|n_1|}{|n_2|}.$$ -/
@[expose]
noncomputable def fedosovaKlingerLoganKernel₁ (n n₁ n₂ : ℤ) : ℝ :=
  2 + ((n₂ : ℝ) - (n₁ : ℝ)) / (n : ℝ) * Real.log (|(n₁ : ℝ)| / |(n₂ : ℝ)|)

/-- Definitional formula for `fedosovaKlingerLoganKernel₁`. -/
theorem fedosovaKlingerLoganKernel₁_def (n n₁ n₂ : ℤ) :
    fedosovaKlingerLoganKernel₁ n n₁ n₂ =
      2 + ((n₂ : ℝ) - (n₁ : ℝ)) / (n : ℝ) * Real.log (|(n₁ : ℝ)| / |(n₂ : ℝ)|) :=
  rfl

/-- Negation invariance of `fedosovaKlingerLoganKernel₁` under `(n, n₁, n₂) ↦ (-n, -n₁, -n₂)`. -/
@[simp, grind =]
theorem fedosovaKlingerLoganKernel₁_neg (n n₁ n₂ : ℤ) :
    fedosovaKlingerLoganKernel₁ (-n) (-n₁) (-n₂) = fedosovaKlingerLoganKernel₁ n n₁ n₂ := by
  simp only [fedosovaKlingerLoganKernel₁, Int.cast_neg, abs_neg]
  have hdiv : (-(n₂ : ℝ) - -(n₁ : ℝ)) / -(n : ℝ) = ((n₂ : ℝ) - (n₁ : ℝ)) / (n : ℝ) := by
    rw [show -(n₂ : ℝ) - -(n₁ : ℝ) = -((n₂ : ℝ) - (n₁ : ℝ)) by ring, neg_div_neg_eq]
  rw [hdiv]

/-- Symmetry of `fedosovaKlingerLoganKernel₁` under swapping nonzero `n₁` and `n₂`. -/
theorem fedosovaKlingerLoganKernel₁_swap (n : ℤ) {n₁ n₂ : ℤ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) :
    fedosovaKlingerLoganKernel₁ n n₂ n₁ = fedosovaKlingerLoganKernel₁ n n₁ n₂ := by
  simp only [fedosovaKlingerLoganKernel₁]
  have hpos₁ : 0 < |(n₁ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn₁)
  have hpos₂ : 0 < |(n₂ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn₂)
  rw [Real.log_div hpos₂.ne' hpos₁.ne', Real.log_div hpos₁.ne' hpos₂.ne']
  ring

/-- The second weight kernel of Fedosova and Klinger-Logan for shifted $\sigma_0$ convolutions:
$$\varphi_{\mathrm{FKL}, 2}(n; n_1, n_2)
  = \frac{11}{3} - \frac{20 n_1}{n} + \frac{20 n_1^2}{n^2}
    + P\!\left(\frac{n_1}{n}\right) \log |n_1|
    + P\!\left(\frac{n_2}{n}\right) \log |n_2|,$$
where $P(x) = 1 - 12 x + 30 x^2 - 20 x^3$. -/
@[expose]
noncomputable def fedosovaKlingerLoganKernel₂ (n n₁ n₂ : ℤ) : ℝ :=
  11 / 3 - 20 * (n₁ : ℝ) / (n : ℝ) + 20 * (n₁ : ℝ) ^ 2 / (n : ℝ) ^ 2
    + (1 - 12 * (n₁ : ℝ) / (n : ℝ) + 30 * (n₁ : ℝ) ^ 2 / (n : ℝ) ^ 2
        - 20 * (n₁ : ℝ) ^ 3 / (n : ℝ) ^ 3) * Real.log |(n₁ : ℝ)|
    + (1 - 12 * (n₂ : ℝ) / (n : ℝ) + 30 * (n₂ : ℝ) ^ 2 / (n : ℝ) ^ 2
        - 20 * (n₂ : ℝ) ^ 3 / (n : ℝ) ^ 3) * Real.log |(n₂ : ℝ)|

/-- Definitional formula for `fedosovaKlingerLoganKernel₂`. -/
theorem fedosovaKlingerLoganKernel₂_def (n n₁ n₂ : ℤ) :
    fedosovaKlingerLoganKernel₂ n n₁ n₂ =
      11 / 3 - 20 * (n₁ : ℝ) / (n : ℝ) + 20 * (n₁ : ℝ) ^ 2 / (n : ℝ) ^ 2
        + (1 - 12 * (n₁ : ℝ) / (n : ℝ) + 30 * (n₁ : ℝ) ^ 2 / (n : ℝ) ^ 2
            - 20 * (n₁ : ℝ) ^ 3 / (n : ℝ) ^ 3) * Real.log |(n₁ : ℝ)|
        + (1 - 12 * (n₂ : ℝ) / (n : ℝ) + 30 * (n₂ : ℝ) ^ 2 / (n : ℝ) ^ 2
            - 20 * (n₂ : ℝ) ^ 3 / (n : ℝ) ^ 3) * Real.log |(n₂ : ℝ)| :=
  rfl

/-- Negation invariance of `fedosovaKlingerLoganKernel₂` under `(n, n₁, n₂) ↦ (-n, -n₁, -n₂)`. -/
@[simp, grind =]
theorem fedosovaKlingerLoganKernel₂_neg (n n₁ n₂ : ℤ) :
    fedosovaKlingerLoganKernel₂ (-n) (-n₁) (-n₂) = fedosovaKlingerLoganKernel₂ n n₁ n₂ := by
  have hcube (x : ℝ) : (-x) ^ 3 = -x ^ 3 := by ring
  simp only [fedosovaKlingerLoganKernel₂, Int.cast_neg, even_two.neg_pow, hcube, abs_neg]
  ring_nf

/-- Symmetry of `fedosovaKlingerLoganKernel₂` under swapping `(n₁, n₂)` when `n ≠ 0` and
`n₁ + n₂ = n`. -/
theorem fedosovaKlingerLoganKernel₂_swap {n n₁ n₂ : ℤ} (hn : n ≠ 0) (hadd : n₁ + n₂ = n) :
    fedosovaKlingerLoganKernel₂ n n₂ n₁ = fedosovaKlingerLoganKernel₂ n n₁ n₂ := by
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hn₂ : (n₂ : ℝ) = (n : ℝ) - (n₁ : ℝ) := by
    have hcast : (n₁ : ℝ) + (n₂ : ℝ) = (n : ℝ) := by exact_mod_cast hadd
    linarith
  simp only [fedosovaKlingerLoganKernel₂, hn₂]
  field_simp [hnR]
  ring

/-! ### 4. Logarithmic Taylor Cancellation and Asymptotic Kernel Bounds -/

/-- Elementary Taylor remainder bound for `Real.log (1 - u)` on `|u| ≤ 1 / 2`: for every `M : ℕ`,
`|Real.log (1 - u) + ∑ j ∈ Finset.Icc 1 M, u ^ j / (j : ℝ)| ≤ 2 * |u| ^ (M + 1)`. -/
theorem abs_log_one_sub_add_sum_le {u : ℝ} (hu : |u| ≤ 1 / 2) (M : ℕ) :
    |Real.log (1 - u) + ∑ j ∈ Finset.Icc 1 M, u ^ j / (j : ℝ)| ≤ 2 * |u| ^ (M + 1) := by
  have hu1 : |u| < 1 := by linarith
  have hsum : ∑ j ∈ Finset.Icc 1 M, u ^ j / (j : ℝ) =
      ∑ i ∈ Finset.range M, u ^ (i + 1) / ((i : ℝ) + 1) := by
    symm
    refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ fun i _ ↦ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro a _ b _ h
      exact Nat.succ.inj h
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_Icc] at hj
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_range]
      exact ⟨j - 1, by omega, by omega⟩
    · push_cast
      rfl
  rw [hsum, add_comm]
  calc |(∑ i ∈ Finset.range M, u ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - u)|
      ≤ |u| ^ (M + 1) / (1 - |u|) := Real.abs_log_sub_add_sum_range_le hu1 M
    _ ≤ |u| ^ (M + 1) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ = 2 * |u| ^ (M + 1) := by ring

private lemma abs_log_one_sub_taylor₂ {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 - u) + (u + u ^ 2 / 2)| ≤ 2 * |u| ^ 3 := by
  have h := abs_log_one_sub_add_sum_le hu 2
  have hsum : ∑ j ∈ Finset.Icc (1 : ℕ) 2, u ^ j / (j : ℝ) = u + u ^ 2 / 2 := by
    have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    norm_num
  rwa [hsum] at h

private lemma abs_log_one_sub_taylor₆ {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 - u) +
        (u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + u ^ 5 / 5 + u ^ 6 / 6)| ≤ 2 * |u| ^ 7 := by
  have h := abs_log_one_sub_add_sum_le hu 6
  have hsum : ∑ j ∈ Finset.Icc (1 : ℕ) 6, u ^ j / (j : ℝ) =
      u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + u ^ 5 / 5 + u ^ 6 / 6 := by
    have hIcc : Finset.Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} := by decide
    rw [hIcc]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    norm_num
    ring
  rwa [hsum] at h

private lemma shifted_ratio_props {n m : ℤ} (hn : n ≠ 0) (hm : 2 * |(n : ℝ)| ≤ |(m : ℝ)|) :
    0 < |(m : ℝ)| ∧ (m : ℝ) ≠ 0 ∧ (n : ℝ) / (m : ℝ) ≠ 0 ∧
      |(n : ℝ) / (m : ℝ)| ≤ 1 / 2 ∧ 1 / 2 ≤ 1 - (n : ℝ) / (m : ℝ) ∧
      (n : ℝ) = ((n : ℝ) / (m : ℝ)) * (m : ℝ) ∧
      ((n - m : ℤ) : ℝ) = -(m : ℝ) * (1 - (n : ℝ) / (m : ℝ)) := by
  have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have hm_pos : 0 < |(m : ℝ)| := by linarith
  have hm_ne : (m : ℝ) ≠ 0 := abs_pos.mp hm_pos
  have hu_ne : (n : ℝ) / (m : ℝ) ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hn) hm_ne
  have hu_le : |(n : ℝ) / (m : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, div_le_iff₀ hm_pos]; linarith
  have hn_eq : (n : ℝ) = ((n : ℝ) / (m : ℝ)) * (m : ℝ) := (div_mul_cancel₀ (n : ℝ) hm_ne).symm
  refine ⟨hm_pos, hm_ne, hu_ne, hu_le, by linarith [le_abs_self ((n : ℝ) / (m : ℝ))], hn_eq, ?_⟩
  rw [Int.cast_sub]; nth_rw 1 [hn_eq]; ring

private lemma log_abs_sub_eq_add_log {n m : ℤ} (hn : n ≠ 0) (hm : 2 * |(n : ℝ)| ≤ |(m : ℝ)|) :
    Real.log |((n - m : ℤ) : ℝ)| = Real.log |(m : ℝ)| + Real.log (1 - (n : ℝ) / (m : ℝ)) := by
  obtain ⟨hm_pos, _, _, _, h1u_ge, _, hnm_eq⟩ := shifted_ratio_props hn hm
  have h1u_pos : 0 < 1 - (n : ℝ) / (m : ℝ) := by linarith
  rw [hnm_eq, abs_mul, abs_neg, abs_of_pos h1u_pos, Real.log_mul hm_pos.ne' h1u_pos.ne']

private lemma abs_div_pow_le {E u : ℝ} {d k : ℕ} (hu : u ≠ 0) (hE : |E| ≤ 2 * |u| ^ (k + d)) :
    |E / u ^ d| ≤ 2 * |u| ^ k := by
  rw [abs_div, abs_pow]
  calc |E| / |u| ^ d ≤ (2 * |u| ^ (k + d)) / |u| ^ d :=
        div_le_div_of_nonneg_right hE (pow_nonneg (abs_nonneg u) d)
    _ = 2 * |u| ^ k := by
        have hu_abs_ne : |u| ≠ 0 := abs_ne_zero.mpr hu
        rw [pow_add]
        field_simp [hu_abs_ne]

private lemma abs_quad_le {a b c u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    |a - b * u + c * u ^ 2| ≤ a + b * |u| + c * |u| ^ 2 := by
  have h1 : |a - b * u + c * u ^ 2| ≤ |a - b * u| + |c * u ^ 2| := abs_add_le _ _
  have h2 : |a - b * u| ≤ |a| + |b * u| := abs_sub a (b * u)
  rw [abs_of_nonneg ha, abs_mul, abs_of_nonneg hb] at h2
  rw [abs_mul, abs_of_nonneg hc, abs_pow] at h1
  linarith

/-- Sharp sixth-order asymptotic cancellation bound for `chesterKernel`: whenever `n ≠ 0` and
`2 * |(n : ℝ)| ≤ |(m : ℝ)|`,
`|chesterKernel n m (n - m)| ≤ 110 * |(n : ℝ)| ^ 6 / |(m : ℝ)| ^ 6`. -/
theorem abs_chesterKernel_le {n m : ℤ} (hn : n ≠ 0) (hm : 2 * |(n : ℝ)| ≤ |(m : ℝ)|) :
    |chesterKernel n m (n - m)| ≤ 110 * |(n : ℝ)| ^ 6 / |(m : ℝ)| ^ 6 := by
  obtain ⟨_, hm_ne, hu_ne, hu_le, h1u_ge, hn_eq, hnm_eq⟩ := shifted_ratio_props hn hm
  set u : ℝ := (n : ℝ) / (m : ℝ)
  have h1u_pos : 0 < 1 - u := by linarith
  have hlog_nm : Real.log |((n - m : ℤ) : ℝ)| = Real.log |(m : ℝ)| + Real.log (1 - u) :=
    log_abs_sub_eq_add_log hn hm
  set E := Real.log (1 - u) + (u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + u ^ 5 / 5 + u ^ 6 / 6)
  have hlog_sub : Real.log (1 - u) =
      -(u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + u ^ 5 / 5 + u ^ 6 / 6) + E := by
    simp only [E]; ring
  have hident : chesterKernel n m (n - m) =
      u ^ 6 * (17 / 4 - 7 * u + 5 / 2 * u ^ 2) / (1 - u) ^ 2 + (30 - 15 * u) * (E / u) := by
    rw [chesterKernel_def, hlog_nm, hlog_sub, hnm_eq, hn_eq]
    field_simp [hm_ne, hu_ne, h1u_pos.ne']; ring
  have hpoly_le : |17 / 4 - 7 * u + 5 / 2 * u ^ 2| ≤ 17 / 2 := by
    calc |17 / 4 - 7 * u + 5 / 2 * u ^ 2|
        ≤ 17 / 4 + 7 * |u| + 5 / 2 * |u| ^ 2 :=
          abs_quad_le (by norm_num) (by norm_num) (by norm_num)
      _ ≤ 17 / 4 + 7 * (1 / 2) + 5 / 2 * (1 / 2) ^ 2 := by gcongr
      _ ≤ 17 / 2 := by norm_num
  have hlin_le : |30 - 15 * u| ≤ 75 / 2 := by
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hu_le).1, (abs_le.mp hu_le).2]
  have hEu_le : |E / u| ≤ 2 * |u| ^ 6 := by
    simpa only [pow_one] using
      abs_div_pow_le (d := 1) (k := 6) hu_ne (abs_log_one_sub_taylor₆ hu_le)
  have hsq_ge : (1 / 4 : ℝ) ≤ (1 - u) ^ 2 := by nlinarith
  rw [hident]
  calc |u ^ 6 * (17 / 4 - 7 * u + 5 / 2 * u ^ 2) / (1 - u) ^ 2 + (30 - 15 * u) * (E / u)|
      ≤ |u ^ 6 * (17 / 4 - 7 * u + 5 / 2 * u ^ 2) / (1 - u) ^ 2| +
          |(30 - 15 * u) * (E / u)| := abs_add_le _ _
    _ = |u| ^ 6 * |17 / 4 - 7 * u + 5 / 2 * u ^ 2| / (1 - u) ^ 2 +
          |30 - 15 * u| * |E / u| := by
        rw [abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos (sq_pos_of_pos h1u_pos)]
    _ ≤ |u| ^ 6 * (17 / 2) / (1 / 4) + (75 / 2) * (2 * |u| ^ 6) := by gcongr
    _ ≤ 110 * |u| ^ 6 := by linarith [pow_nonneg (abs_nonneg u) 6]
    _ = 110 * |(n : ℝ)| ^ 6 / |(m : ℝ)| ^ 6 := by
        rw [abs_div, div_pow, mul_div_assoc]

/-- Sharp second-order asymptotic cancellation bound for `fedosovaKlingerLoganKernel₁`: whenever
`n ≠ 0` and `2 * |(n : ℝ)| ≤ |(m : ℝ)|`,
`|fedosovaKlingerLoganKernel₁ n m (n - m)| ≤ 6 * |(n : ℝ)| ^ 2 / |(m : ℝ)| ^ 2`. -/
theorem abs_fedosovaKlingerLoganKernel₁_le {n m : ℤ} (hn : n ≠ 0)
    (hm : 2 * |(n : ℝ)| ≤ |(m : ℝ)|) :
    |fedosovaKlingerLoganKernel₁ n m (n - m)| ≤ 6 * |(n : ℝ)| ^ 2 / |(m : ℝ)| ^ 2 := by
  obtain ⟨hm_pos, hm_ne, hu_ne, hu_le, h1u_ge, hn_eq, hnm_eq⟩ := shifted_ratio_props hn hm
  set u : ℝ := (n : ℝ) / (m : ℝ)
  have h1u_pos : 0 < 1 - u := by linarith
  have hlog_ratio : Real.log (|(m : ℝ)| / |((n - m : ℤ) : ℝ)|) = -Real.log (1 - u) := by
    rw [hnm_eq, abs_mul, abs_neg, abs_of_pos h1u_pos, div_mul_eq_div_div,
      div_self hm_pos.ne', one_div, Real.log_inv]
  set E := Real.log (1 - u) + (u + u ^ 2 / 2)
  have hlog_sub : Real.log (1 - u) = -(u + u ^ 2 / 2) + E := by simp only [E]; ring
  have hident : fedosovaKlingerLoganKernel₁ n m (n - m) = u ^ 2 / 2 + (2 - u) * (E / u) := by
    rw [fedosovaKlingerLoganKernel₁_def, hlog_ratio, hlog_sub, hnm_eq, hn_eq]
    field_simp [hm_ne, hu_ne]; ring
  have hlin_le : |2 - u| ≤ 5 / 2 := by
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hu_le).1, (abs_le.mp hu_le).2]
  have hEu_le : |E / u| ≤ 2 * |u| ^ 2 := by
    simpa only [pow_one] using
      abs_div_pow_le (d := 1) (k := 2) hu_ne (abs_log_one_sub_taylor₂ hu_le)
  rw [hident]
  calc |u ^ 2 / 2 + (2 - u) * (E / u)|
      ≤ |u ^ 2 / 2| + |(2 - u) * (E / u)| := abs_add_le _ _
    _ = |u| ^ 2 / 2 + |2 - u| * |E / u| := by rw [abs_div, abs_pow, abs_mul]; norm_num
    _ ≤ |u| ^ 2 / 2 + (5 / 2) * (2 * |u| ^ 2) := by gcongr
    _ ≤ 6 * |u| ^ 2 := by linarith [sq_nonneg |u|]
    _ = 6 * |(n : ℝ)| ^ 2 / |(m : ℝ)| ^ 2 := by rw [abs_div, div_pow, mul_div_assoc]

/-- Sharp fourth-order asymptotic cancellation bound for `fedosovaKlingerLoganKernel₂`: whenever
`n ≠ 0` and `2 * |(n : ℝ)| ≤ |(m : ℝ)|`,
`|fedosovaKlingerLoganKernel₂ n m (n - m)| ≤ 82 * |(n : ℝ)| ^ 4 / |(m : ℝ)| ^ 4`. -/
theorem abs_fedosovaKlingerLoganKernel₂_le {n m : ℤ} (hn : n ≠ 0)
    (hm : 2 * |(n : ℝ)| ≤ |(m : ℝ)|) :
    |fedosovaKlingerLoganKernel₂ n m (n - m)| ≤ 82 * |(n : ℝ)| ^ 4 / |(m : ℝ)| ^ 4 := by
  obtain ⟨_, hm_ne, hu_ne, hu_le, _, hn_eq, hnm_eq⟩ := shifted_ratio_props hn hm
  set u : ℝ := (n : ℝ) / (m : ℝ)
  have hlog_nm : Real.log |((n - m : ℤ) : ℝ)| = Real.log |(m : ℝ)| + Real.log (1 - u) :=
    log_abs_sub_eq_add_log hn hm
  set E := Real.log (1 - u) + (u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + u ^ 5 / 5 + u ^ 6 / 6)
  have hlog_sub : Real.log (1 - u) =
      -(u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + u ^ 5 / 5 + u ^ 6 / 6) + E := by
    simp only [E]; ring
  have hident : fedosovaKlingerLoganKernel₂ n m (n - m) =
      u ^ 4 * (57 / 20 - 9 / 5 * u + 1 / 6 * u ^ 2) +
        (20 - 30 * u + 12 * u ^ 2 - u ^ 3) * (E / u ^ 3) := by
    rw [fedosovaKlingerLoganKernel₂_def, hlog_nm, hlog_sub, hnm_eq, hn_eq]
    field_simp [hm_ne, hu_ne]; ring
  have hpoly₁ : |57 / 20 - 9 / 5 * u + 1 / 6 * u ^ 2| ≤ 4 := by
    calc |57 / 20 - 9 / 5 * u + 1 / 6 * u ^ 2|
        ≤ 57 / 20 + 9 / 5 * |u| + 1 / 6 * |u| ^ 2 :=
          abs_quad_le (by norm_num) (by norm_num) (by norm_num)
      _ ≤ 57 / 20 + 9 / 5 * (1 / 2) + 1 / 6 * (1 / 2) ^ 2 := by gcongr
      _ ≤ 4 := by norm_num
  have hpoly₂ : |20 - 30 * u + 12 * u ^ 2 - u ^ 3| ≤ 77 / 2 := by
    have hq := abs_quad_le (a := 20) (b := 30) (c := 12) (u := u)
      (by norm_num) (by norm_num) (by norm_num)
    have htri : |20 - 30 * u + 12 * u ^ 2 - u ^ 3| ≤
        |20 - 30 * u + 12 * u ^ 2| + |u| ^ 3 := by
      rw [← abs_pow]
      exact abs_sub (20 - 30 * u + 12 * u ^ 2) (u ^ 3)
    have hbound : 20 + 30 * |u| + 12 * |u| ^ 2 + |u| ^ 3 ≤
        20 + 30 * (1 / 2 : ℝ) + 12 * (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 3 := by gcongr
    linarith
  have hEu_le : |E / u ^ 3| ≤ 2 * |u| ^ 4 :=
    abs_div_pow_le (d := 3) (k := 4) hu_ne (abs_log_one_sub_taylor₆ hu_le)
  rw [hident]
  calc |u ^ 4 * (57 / 20 - 9 / 5 * u + 1 / 6 * u ^ 2) +
          (20 - 30 * u + 12 * u ^ 2 - u ^ 3) * (E / u ^ 3)|
      ≤ |u ^ 4 * (57 / 20 - 9 / 5 * u + 1 / 6 * u ^ 2)| +
          |(20 - 30 * u + 12 * u ^ 2 - u ^ 3) * (E / u ^ 3)| := abs_add_le _ _
    _ = |u| ^ 4 * |57 / 20 - 9 / 5 * u + 1 / 6 * u ^ 2| +
          |20 - 30 * u + 12 * u ^ 2 - u ^ 3| * |E / u ^ 3| := by rw [abs_mul, abs_mul, abs_pow]
    _ ≤ |u| ^ 4 * 4 + (77 / 2) * (2 * |u| ^ 4) := by gcongr
    _ ≤ 82 * |u| ^ 4 := by linarith [pow_nonneg (abs_nonneg u) 4]
    _ = 82 * |(n : ℝ)| ^ 4 / |(m : ℝ)| ^ 4 := by rw [abs_div, div_pow, mul_div_assoc]

/-! ### 5. Unconditional Summability on `ShiftedConvPair n` -/

private lemma summable_pair_rpow_neg_four_thirds (n : ℤ) :
    Summable (fun p : ShiftedConvPair n ↦ |(p.fst : ℝ)| ^ (-4 / 3 : ℝ)) := by
  have hnat : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-4 / 3 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hint : Summable (fun m : ℤ ↦ |(m : ℝ)| ^ (-4 / 3 : ℝ)) := by
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa only [Int.cast_natCast, Nat.abs_cast] using hnat
    · simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast] using hnat
  have hsub : Summable (fun m : {m : ℤ // m ≠ 0 ∧ m ≠ n} ↦ |(m.val : ℝ)| ^ (-4 / 3 : ℝ)) :=
    hint.subtype _
  exact (ShiftedConvPair.equivSubtype n).summable_iff.mpr hsub

private lemma finite_small_fst (n : ℤ) :
    ({p : ShiftedConvPair n | |(p.fst : ℝ)| < 2 * |(n : ℝ)| + 2} :
      Set (ShiftedConvPair n)).Finite := by
  let B : ℤ := 2 * |n| + 2
  have hsub : ({p : ShiftedConvPair n | |(p.fst : ℝ)| < 2 * |(n : ℝ)| + 2} :
      Set (ShiftedConvPair n)) ⊆ ShiftedConvPair.fst ⁻¹' (Finset.Icc (-B) B : Set ℤ) := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_Icc]
    have habs : |p.fst| ≤ B := by
      have hcast : (|p.fst| : ℝ) ≤ (B : ℝ) := by
        simpa only [B, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_abs] using hp.le
      exact_mod_cast hcast
    exact abs_le.mp habs
  exact ((Finset.finite_toSet (Finset.Icc (-B) B)).preimage
    (fun _ _ _ _ h ↦ ShiftedConvPair.ext_fst h)).subset hsub

private lemma summable_of_eventually_rpow_le {n : ℤ} {f : ShiftedConvPair n → ℝ} {C : ℝ}
    (hf : ∀ p : ShiftedConvPair n, 2 * |(n : ℝ)| + 2 ≤ |(p.fst : ℝ)| →
      |f p| ≤ C * |(p.fst : ℝ)| ^ (-4 / 3 : ℝ)) :
    Summable f := by
  have hg : Summable (fun p : ShiftedConvPair n ↦ C * |(p.fst : ℝ)| ^ (-4 / 3 : ℝ)) :=
    (summable_pair_rpow_neg_four_thirds n).mul_left C
  refine Summable.of_norm_bounded_eventually hg ?_
  rw [Filter.eventually_cofinite]
  refine (finite_small_fst n).subset fun p hp ↦ ?_
  simp only [Real.norm_eq_abs, Set.mem_ofPred_eq] at hp ⊢
  by_contra hge
  exact hp (hf p (not_lt.mp hge))

private lemma cast_natAbs_eq_abs (m : ℤ) : (m.natAbs : ℝ) = |(m : ℝ)| := by
  have h : ((m.natAbs : ℤ) : ℝ) = |(m : ℝ)| := by
    rw [Int.natCast_natAbs, Int.cast_abs]
  simpa only [Int.cast_natCast] using h

private lemma snd_abs_le_two_mul_fst {n : ℤ} (p : ShiftedConvPair n)
    (hp : 2 * |(n : ℝ)| + 2 ≤ |(p.fst : ℝ)|) :
    |(p.snd : ℝ)| ≤ 2 * |(p.fst : ℝ)| := by
  have hsnd : (p.snd : ℝ) = (n : ℝ) - (p.fst : ℝ) := by
    rw [p.snd_eq_sub, Int.cast_sub]
  rw [hsnd]
  calc |(n : ℝ) - (p.fst : ℝ)|
      ≤ |(n : ℝ)| + |(p.fst : ℝ)| := abs_sub (n : ℝ) (p.fst : ℝ)
    _ ≤ 2 * |(p.fst : ℝ)| := by linarith [abs_nonneg (n : ℝ)]

private lemma sigma_two_pair_mul_le {n : ℤ} (p : ShiftedConvPair n)
    (hp : 2 * |(n : ℝ)| + 2 ≤ |(p.fst : ℝ)|) :
    (sigma 2 p.fst.natAbs : ℝ) * (sigma 2 p.snd.natAbs : ℝ) ≤
      256 * (256 * (2 : ℝ) ^ (7 / 3 : ℝ)) * |(p.fst : ℝ)| ^ (14 / 3 : ℝ) := by
  have hfst_pos : 0 < |(p.fst : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
  have hsnd_le : |(p.snd : ℝ)| ≤ 2 * |(p.fst : ℝ)| := snd_abs_le_two_mul_fst p hp
  have hσ₁ : (sigma 2 p.fst.natAbs : ℝ) ≤ 256 * |(p.fst : ℝ)| ^ (7 / 3 : ℝ) := by
    have h := sigma_two_le_rpow_seven_thirds (Int.natAbs_ne_zero.mpr p.fst_ne_zero)
    rwa [cast_natAbs_eq_abs] at h
  have hσ₂ : (sigma 2 p.snd.natAbs : ℝ) ≤
      256 * (2 : ℝ) ^ (7 / 3 : ℝ) * |(p.fst : ℝ)| ^ (7 / 3 : ℝ) := by
    have h := sigma_two_le_rpow_seven_thirds (Int.natAbs_ne_zero.mpr p.snd_ne_zero)
    rw [cast_natAbs_eq_abs] at h
    calc (sigma 2 p.snd.natAbs : ℝ)
        ≤ 256 * |(p.snd : ℝ)| ^ (7 / 3 : ℝ) := h
      _ ≤ 256 * (2 * |(p.fst : ℝ)|) ^ (7 / 3 : ℝ) := by gcongr
      _ = 256 * (2 : ℝ) ^ (7 / 3 : ℝ) * |(p.fst : ℝ)| ^ (7 / 3 : ℝ) := by
          rw [Real.mul_rpow (by positivity) hfst_pos.le]; ring
  calc (sigma 2 p.fst.natAbs : ℝ) * (sigma 2 p.snd.natAbs : ℝ)
      ≤ (256 * |(p.fst : ℝ)| ^ (7 / 3 : ℝ)) *
          (256 * (2 : ℝ) ^ (7 / 3 : ℝ) * |(p.fst : ℝ)| ^ (7 / 3 : ℝ)) := by gcongr
    _ = 256 * (256 * (2 : ℝ) ^ (7 / 3 : ℝ)) *
          (|(p.fst : ℝ)| ^ (7 / 3 : ℝ) * |(p.fst : ℝ)| ^ (7 / 3 : ℝ)) := by ring
    _ = 256 * (256 * (2 : ℝ) ^ (7 / 3 : ℝ)) * |(p.fst : ℝ)| ^ (14 / 3 : ℝ) := by
        rw [← Real.rpow_add hfst_pos]; norm_num

/-- Unconditional summability in `ℝ` of the Chester--Green--Pufu--Wang--Wen shifted $\sigma_2$
convolution series for every nonzero shift `n ≠ 0`. -/
theorem summable_chesterShiftedConv_real {n : ℤ} (hn : n ≠ 0) :
    Summable (fun p : ShiftedConvPair n ↦
      chesterKernel n p.fst p.snd *
        (sigma 2 p.fst.natAbs : ℝ) * (sigma 2 p.snd.natAbs : ℝ)) := by
  refine summable_of_eventually_rpow_le
    (C := 110 * |(n : ℝ)| ^ 6 * (256 * (256 * (2 : ℝ) ^ (7 / 3 : ℝ)))) fun p hp ↦ ?_
  have hm_ge : 2 * |(n : ℝ)| ≤ |(p.fst : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
  have hfst_pos : 0 < |(p.fst : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
  have hker : |chesterKernel n p.fst p.snd| ≤ 110 * |(n : ℝ)| ^ 6 / |(p.fst : ℝ)| ^ 6 := by
    rw [p.snd_eq_sub]
    exact abs_chesterKernel_le hn hm_ge
  have hσ := sigma_two_pair_mul_le p hp
  have hrpow_eq : |(p.fst : ℝ)| ^ (14 / 3 : ℝ) / |(p.fst : ℝ)| ^ (6 : ℕ) =
      |(p.fst : ℝ)| ^ (-4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hfst_pos]
    norm_num
  simp only [abs_mul, Nat.abs_cast]
  rw [mul_assoc (|chesterKernel n p.fst p.snd|)]
  calc |chesterKernel n p.fst p.snd| *
        ((sigma 2 p.fst.natAbs : ℝ) * (sigma 2 p.snd.natAbs : ℝ))
      ≤ (110 * |(n : ℝ)| ^ 6 / |(p.fst : ℝ)| ^ 6) *
          (256 * (256 * (2 : ℝ) ^ (7 / 3 : ℝ)) * |(p.fst : ℝ)| ^ (14 / 3 : ℝ)) := by gcongr
    _ = 110 * |(n : ℝ)| ^ 6 * (256 * (256 * (2 : ℝ) ^ (7 / 3 : ℝ))) *
          (|(p.fst : ℝ)| ^ (14 / 3 : ℝ) / |(p.fst : ℝ)| ^ (6 : ℕ)) := by ring
    _ = 110 * |(n : ℝ)| ^ 6 * (256 * (256 * (2 : ℝ) ^ (7 / 3 : ℝ))) *
          |(p.fst : ℝ)| ^ (-4 / 3 : ℝ) := by rw [hrpow_eq]
    _ = _ := by ring

/-- Unconditional summability in `ℂ` of the Chester--Green--Pufu--Wang--Wen shifted $\sigma_2$
convolution series for every nonzero shift `n ≠ 0`. -/
theorem summable_chesterShiftedConv {n : ℤ} (hn : n ≠ 0) :
    Summable (fun p : ShiftedConvPair n ↦
      (chesterKernel n p.fst p.snd : ℂ) *
        (sigma 2 p.fst.natAbs : ℂ) * (sigma 2 p.snd.natAbs : ℂ)) := by
  have h := Complex.summable_ofReal.mpr (summable_chesterShiftedConv_real hn)
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using h

private lemma sigma_zero_pair_mul_le {n : ℤ} (p : ShiftedConvPair n)
    (hp : 2 * |(n : ℝ)| + 2 ≤ |(p.fst : ℝ)|) :
    (sigma 0 p.fst.natAbs : ℝ) * (sigma 0 p.snd.natAbs : ℝ) ≤
      256 * (256 * (2 : ℝ) ^ (1 / 3 : ℝ)) * |(p.fst : ℝ)| ^ (2 / 3 : ℝ) := by
  have hfst_pos : 0 < |(p.fst : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
  have hsnd_le : |(p.snd : ℝ)| ≤ 2 * |(p.fst : ℝ)| := snd_abs_le_two_mul_fst p hp
  have hσ₁ : (sigma 0 p.fst.natAbs : ℝ) ≤ 256 * |(p.fst : ℝ)| ^ (1 / 3 : ℝ) := by
    have h := sigma_zero_le_rpow_one_third (Int.natAbs_ne_zero.mpr p.fst_ne_zero)
    rwa [cast_natAbs_eq_abs] at h
  have hσ₂ : (sigma 0 p.snd.natAbs : ℝ) ≤
      256 * (2 : ℝ) ^ (1 / 3 : ℝ) * |(p.fst : ℝ)| ^ (1 / 3 : ℝ) := by
    have h := sigma_zero_le_rpow_one_third (Int.natAbs_ne_zero.mpr p.snd_ne_zero)
    rw [cast_natAbs_eq_abs] at h
    calc (sigma 0 p.snd.natAbs : ℝ)
        ≤ 256 * |(p.snd : ℝ)| ^ (1 / 3 : ℝ) := h
      _ ≤ 256 * (2 * |(p.fst : ℝ)|) ^ (1 / 3 : ℝ) := by gcongr
      _ = 256 * (2 : ℝ) ^ (1 / 3 : ℝ) * |(p.fst : ℝ)| ^ (1 / 3 : ℝ) := by
          rw [Real.mul_rpow (by positivity) hfst_pos.le]; ring
  calc (sigma 0 p.fst.natAbs : ℝ) * (sigma 0 p.snd.natAbs : ℝ)
      ≤ (256 * |(p.fst : ℝ)| ^ (1 / 3 : ℝ)) *
          (256 * (2 : ℝ) ^ (1 / 3 : ℝ) * |(p.fst : ℝ)| ^ (1 / 3 : ℝ)) := by gcongr
    _ = 256 * (256 * (2 : ℝ) ^ (1 / 3 : ℝ)) *
          (|(p.fst : ℝ)| ^ (1 / 3 : ℝ) * |(p.fst : ℝ)| ^ (1 / 3 : ℝ)) := by ring
    _ = 256 * (256 * (2 : ℝ) ^ (1 / 3 : ℝ)) * |(p.fst : ℝ)| ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hfst_pos]; norm_num

/-- Unconditional summability in `ℝ` of the first Fedosova--Klinger-Logan shifted $\sigma_0$
convolution series for every nonzero shift `n ≠ 0`. -/
theorem summable_fedosovaKlingerLoganFirst {n : ℤ} (hn : n ≠ 0) :
    Summable (fun p : ShiftedConvPair n ↦
      (sigma 0 p.fst.natAbs : ℝ) * (sigma 0 p.snd.natAbs : ℝ) *
        fedosovaKlingerLoganKernel₁ n p.fst p.snd) := by
  refine summable_of_eventually_rpow_le
    (C := 256 * (256 * (2 : ℝ) ^ (1 / 3 : ℝ)) * (6 * |(n : ℝ)| ^ 2)) fun p hp ↦ ?_
  have hm_ge : 2 * |(n : ℝ)| ≤ |(p.fst : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
  have hfst_pos : 0 < |(p.fst : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
  have hker : |fedosovaKlingerLoganKernel₁ n p.fst p.snd| ≤
      6 * |(n : ℝ)| ^ 2 / |(p.fst : ℝ)| ^ 2 := by
    rw [p.snd_eq_sub]; exact abs_fedosovaKlingerLoganKernel₁_le hn hm_ge
  have hσ := sigma_zero_pair_mul_le p hp
  have hrpow_eq : |(p.fst : ℝ)| ^ (2 / 3 : ℝ) / |(p.fst : ℝ)| ^ (2 : ℕ) =
      |(p.fst : ℝ)| ^ (-4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hfst_pos]; norm_num
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc (sigma 0 p.fst.natAbs : ℝ) * (sigma 0 p.snd.natAbs : ℝ) *
        |fedosovaKlingerLoganKernel₁ n p.fst p.snd|
      ≤ (256 * (256 * (2 : ℝ) ^ (1 / 3 : ℝ)) * |(p.fst : ℝ)| ^ (2 / 3 : ℝ)) *
          (6 * |(n : ℝ)| ^ 2 / |(p.fst : ℝ)| ^ 2) := by gcongr
    _ = 256 * (256 * (2 : ℝ) ^ (1 / 3 : ℝ)) * (6 * |(n : ℝ)| ^ 2) *
          (|(p.fst : ℝ)| ^ (2 / 3 : ℝ) / |(p.fst : ℝ)| ^ (2 : ℕ)) := by ring
    _ = 256 * (256 * (2 : ℝ) ^ (1 / 3 : ℝ)) * (6 * |(n : ℝ)| ^ 2) *
          |(p.fst : ℝ)| ^ (-4 / 3 : ℝ) := by rw [hrpow_eq]

/-- Unconditional summability in `ℂ` of the first Fedosova--Klinger-Logan shifted $\sigma_0$
convolution series for every nonzero shift `n ≠ 0`. -/
theorem summable_fedosovaKlingerLoganFirst_complex {n : ℤ} (hn : n ≠ 0) :
    Summable (fun p : ShiftedConvPair n ↦
      (sigma 0 p.fst.natAbs : ℂ) * (sigma 0 p.snd.natAbs : ℂ) *
        (fedosovaKlingerLoganKernel₁ n p.fst p.snd : ℂ)) := by
  have h := Complex.summable_ofReal.mpr (summable_fedosovaKlingerLoganFirst hn)
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using h

/-- Unconditional summability in `ℝ` of the second Fedosova--Klinger-Logan shifted $\sigma_0$
convolution series for every nonzero shift `n ≠ 0`. -/
theorem summable_fedosovaKlingerLoganSecond {n : ℤ} (hn : n ≠ 0) :
    Summable (fun p : ShiftedConvPair n ↦
      (sigma 0 p.fst.natAbs : ℝ) * (sigma 0 p.snd.natAbs : ℝ) *
        fedosovaKlingerLoganKernel₂ n p.fst p.snd) := by
  refine summable_of_eventually_rpow_le
    (C := 256 * (256 * (2 : ℝ) ^ (1 / 3 : ℝ)) * (82 * |(n : ℝ)| ^ 4)) fun p hp ↦ ?_
  have hm_ge : 2 * |(n : ℝ)| ≤ |(p.fst : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
  have hfst_ge1 : 1 ≤ |(p.fst : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
  have hfst_pos : 0 < |(p.fst : ℝ)| := by linarith
  have hker : |fedosovaKlingerLoganKernel₂ n p.fst p.snd| ≤
      82 * |(n : ℝ)| ^ 4 / |(p.fst : ℝ)| ^ 4 := by
    rw [p.snd_eq_sub]; exact abs_fedosovaKlingerLoganKernel₂_le hn hm_ge
  have hσ := sigma_zero_pair_mul_le p hp
  have hrpow_le : |(p.fst : ℝ)| ^ (2 / 3 : ℝ) / |(p.fst : ℝ)| ^ (4 : ℕ) ≤
      |(p.fst : ℝ)| ^ (-4 / 3 : ℝ) := by
    have heq : |(p.fst : ℝ)| ^ (2 / 3 : ℝ) / |(p.fst : ℝ)| ^ (4 : ℕ) =
        |(p.fst : ℝ)| ^ (-10 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub hfst_pos]; norm_num
    rw [heq]
    exact Real.rpow_le_rpow_of_exponent_le hfst_ge1 (by norm_num)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc (sigma 0 p.fst.natAbs : ℝ) * (sigma 0 p.snd.natAbs : ℝ) *
        |fedosovaKlingerLoganKernel₂ n p.fst p.snd|
      ≤ (256 * (256 * (2 : ℝ) ^ (1 / 3 : ℝ)) * |(p.fst : ℝ)| ^ (2 / 3 : ℝ)) *
          (82 * |(n : ℝ)| ^ 4 / |(p.fst : ℝ)| ^ 4) := by gcongr
    _ = 256 * (256 * (2 : ℝ) ^ (1 / 3 : ℝ)) * (82 * |(n : ℝ)| ^ 4) *
          (|(p.fst : ℝ)| ^ (2 / 3 : ℝ) / |(p.fst : ℝ)| ^ (4 : ℕ)) := by ring
    _ ≤ 256 * (256 * (2 : ℝ) ^ (1 / 3 : ℝ)) * (82 * |(n : ℝ)| ^ 4) *
          |(p.fst : ℝ)| ^ (-4 / 3 : ℝ) := by gcongr

/-- Unconditional summability in `ℂ` of the second Fedosova--Klinger-Logan shifted $\sigma_0$
convolution series for every nonzero shift `n ≠ 0`. -/
theorem summable_fedosovaKlingerLoganSecond_complex {n : ℤ} (hn : n ≠ 0) :
    Summable (fun p : ShiftedConvPair n ↦
      (sigma 0 p.fst.natAbs : ℂ) * (sigma 0 p.snd.natAbs : ℂ) *
        (fedosovaKlingerLoganKernel₂ n p.fst p.snd : ℂ)) := by
  have h := Complex.summable_ofReal.mpr (summable_fedosovaKlingerLoganSecond hn)
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using h

/-! ### 6. Canonical Open-Conjecture Predicates and Reduction to Positive Shifts -/

private lemma forall_ne_zero_iff_pos {P : ℤ → Prop} (hneg : ∀ n : ℤ, P (-n) → P n) :
    (∀ {n : ℤ}, n ≠ 0 → P n) ↔ (∀ {n : ℤ}, 0 < n → P n) := by
  refine ⟨fun h n hn ↦ h hn.ne', fun hpos n hn ↦ ?_⟩
  rcases lt_trichotomy 0 n with hgt | rfl | hlt
  · exact hpos hgt
  · exact absurd rfl hn
  · exact hneg n (hpos (neg_pos.mpr hlt))

/-- The **Chester--Green--Pufu--Wang--Wen Shifted $\sigma_2$ Convolution Conjecture**
(S. M. Chester, M. B. Green, S. S. Pufu, Y. Wang, and C. Wen, *J. High Energy Phys.* 2021, no. 4,
Paper No. 212; K. Fedosova and K. Klinger-Logan, *J. Number Theory* (2024),
DOI: 10.1016/j.jnt.2024.01.012, Eq. (1.1)): for every nonzero integer $n \neq 0$, the
unconditionally convergent shifted $\sigma_2$ convolution weighted by `chesterKernel` satisfies
$$\sum_{\substack{n_1 + n_2 = n \\ n_1, n_2 \in \mathbb{Z} \setminus \{0\}}}
  \varphi_{\mathrm{C}}(n; n_1, n_2)\,\sigma_2(|n_1|)\,\sigma_2(|n_2|)
  = 2\,\sigma_2(|n|)\left(\frac{\zeta(2)\,n^2}{4} + 15\,\zeta'(-2)\right).$$ -/
@[expose]
def ChesterShiftedConvolutionConjecture : Prop :=
  ∀ {n : ℤ}, n ≠ 0 →
    (∑' p : ShiftedConvPair n,
      (chesterKernel n p.fst p.snd : ℂ) *
        (sigma 2 p.fst.natAbs : ℂ) *
        (sigma 2 p.snd.natAbs : ℂ)) =
      2 * (sigma 2 n.natAbs : ℂ) *
        (riemannZeta 2 * (n : ℂ) ^ 2 / 4 + 15 * deriv riemannZeta (-2))

/-- Definitional equality for `ChesterShiftedConvolutionConjecture`. -/
theorem chesterShiftedConvolutionConjecture_def :
    ChesterShiftedConvolutionConjecture =
      ∀ {n : ℤ}, n ≠ 0 →
        (∑' p : ShiftedConvPair n,
          (chesterKernel n p.fst p.snd : ℂ) *
            (sigma 2 p.fst.natAbs : ℂ) *
            (sigma 2 p.snd.natAbs : ℂ)) =
          2 * (sigma 2 n.natAbs : ℂ) *
            (riemannZeta 2 * (n : ℂ) ^ 2 / 4 + 15 * deriv riemannZeta (-2)) :=
  rfl

/-- Unfolding characterization of `ChesterShiftedConvolutionConjecture`. -/
theorem chesterShiftedConvolutionConjecture_iff :
    ChesterShiftedConvolutionConjecture ↔
      ∀ {n : ℤ}, n ≠ 0 →
        (∑' p : ShiftedConvPair n,
          (chesterKernel n p.fst p.snd : ℂ) *
            (sigma 2 p.fst.natAbs : ℂ) *
            (sigma 2 p.snd.natAbs : ℂ)) =
          2 * (sigma 2 n.natAbs : ℂ) *
            (riemannZeta 2 * (n : ℂ) ^ 2 / 4 + 15 * deriv riemannZeta (-2)) :=
  Iff.rfl

/-- Eliminator for `ChesterShiftedConvolutionConjecture` at a nonzero shift `n ≠ 0`. -/
theorem ChesterShiftedConvolutionConjecture.tsum_eq
    (h : ChesterShiftedConvolutionConjecture) {n : ℤ} (hn : n ≠ 0) :
    (∑' p : ShiftedConvPair n,
      (chesterKernel n p.fst p.snd : ℂ) *
        (sigma 2 p.fst.natAbs : ℂ) *
        (sigma 2 p.snd.natAbs : ℂ)) =
      2 * (sigma 2 n.natAbs : ℂ) *
        (riemannZeta 2 * (n : ℂ) ^ 2 / 4 + 15 * deriv riemannZeta (-2)) :=
  h hn

/-- Unconditional reduction of `ChesterShiftedConvolutionConjecture` to positive shifts `0 < n`
via `ShiftedConvPair.negEquiv`. -/
theorem chesterShiftedConvolutionConjecture_iff_pos :
    ChesterShiftedConvolutionConjecture ↔
      ∀ {n : ℤ}, 0 < n →
        (∑' p : ShiftedConvPair n,
          (chesterKernel n p.fst p.snd : ℂ) *
            (sigma 2 p.fst.natAbs : ℂ) *
            (sigma 2 p.snd.natAbs : ℂ)) =
          2 * (sigma 2 n.natAbs : ℂ) *
            (riemannZeta 2 * (n : ℂ) ^ 2 / 4 + 15 * deriv riemannZeta (-2)) :=
  forall_ne_zero_iff_pos fun n heq ↦ by
    rw [← (ShiftedConvPair.negEquiv n).tsum_eq] at heq
    simpa only [ShiftedConvPair.negEquiv_apply, chesterKernel_neg, Int.natAbs_neg,
      Int.cast_neg, even_two.neg_pow] using heq

/-- The **First Fedosova--Klinger-Logan Shifted $\sigma_0$ Convolution Conjecture**
(K. Fedosova and K. Klinger-Logan, *J. Number Theory* (2024), DOI: 10.1016/j.jnt.2024.01.012,
Conjecture 1.3, Eq. (1.13)): for every nonzero integer $n \neq 0$,
$$\sum_{\substack{n_1 + n_2 = n \\ n_1, n_2 \in \mathbb{Z} \setminus \{0\}}}
  \sigma_0(|n_1|)\,\sigma_0(|n_2|)
  \left(2 + \frac{n_2 - n_1}{n} \log \frac{|n_1|}{|n_2|}\right)
  = \sigma_0(|n|)\,\bigl(2 - \log(4 \pi^2 |n|)\bigr).$$ -/
@[expose]
def FedosovaKlingerLoganFirstConjecture : Prop :=
  ∀ {n : ℤ}, n ≠ 0 →
    (∑' p : ShiftedConvPair n,
      (sigma 0 p.fst.natAbs : ℝ) *
        (sigma 0 p.snd.natAbs : ℝ) *
        fedosovaKlingerLoganKernel₁ n p.fst p.snd) =
      (sigma 0 n.natAbs : ℝ) *
        (2 - Real.log (4 * Real.pi ^ 2 * |(n : ℝ)|))

/-- Definitional equality for `FedosovaKlingerLoganFirstConjecture`. -/
theorem fedosovaKlingerLoganFirstConjecture_def :
    FedosovaKlingerLoganFirstConjecture =
      ∀ {n : ℤ}, n ≠ 0 →
        (∑' p : ShiftedConvPair n,
          (sigma 0 p.fst.natAbs : ℝ) *
            (sigma 0 p.snd.natAbs : ℝ) *
            fedosovaKlingerLoganKernel₁ n p.fst p.snd) =
          (sigma 0 n.natAbs : ℝ) *
            (2 - Real.log (4 * Real.pi ^ 2 * |(n : ℝ)|)) :=
  rfl

/-- Unfolding characterization of `FedosovaKlingerLoganFirstConjecture`. -/
theorem fedosovaKlingerLoganFirstConjecture_iff :
    FedosovaKlingerLoganFirstConjecture ↔
      ∀ {n : ℤ}, n ≠ 0 →
        (∑' p : ShiftedConvPair n,
          (sigma 0 p.fst.natAbs : ℝ) *
            (sigma 0 p.snd.natAbs : ℝ) *
            fedosovaKlingerLoganKernel₁ n p.fst p.snd) =
          (sigma 0 n.natAbs : ℝ) *
            (2 - Real.log (4 * Real.pi ^ 2 * |(n : ℝ)|)) :=
  Iff.rfl

/-- Eliminator for `FedosovaKlingerLoganFirstConjecture` at a nonzero shift `n ≠ 0`. -/
theorem FedosovaKlingerLoganFirstConjecture.tsum_eq
    (h : FedosovaKlingerLoganFirstConjecture) {n : ℤ} (hn : n ≠ 0) :
    (∑' p : ShiftedConvPair n,
      (sigma 0 p.fst.natAbs : ℝ) *
        (sigma 0 p.snd.natAbs : ℝ) *
        fedosovaKlingerLoganKernel₁ n p.fst p.snd) =
      (sigma 0 n.natAbs : ℝ) *
        (2 - Real.log (4 * Real.pi ^ 2 * |(n : ℝ)|)) :=
  h hn

/-- Unconditional reduction of `FedosovaKlingerLoganFirstConjecture` to positive shifts `0 < n`
via `ShiftedConvPair.negEquiv`. -/
theorem fedosovaKlingerLoganFirstConjecture_iff_pos :
    FedosovaKlingerLoganFirstConjecture ↔
      ∀ {n : ℤ}, 0 < n →
        (∑' p : ShiftedConvPair n,
          (sigma 0 p.fst.natAbs : ℝ) *
            (sigma 0 p.snd.natAbs : ℝ) *
            fedosovaKlingerLoganKernel₁ n p.fst p.snd) =
          (sigma 0 n.natAbs : ℝ) *
            (2 - Real.log (4 * Real.pi ^ 2 * |(n : ℝ)|)) :=
  forall_ne_zero_iff_pos fun n heq ↦ by
    rw [← (ShiftedConvPair.negEquiv n).tsum_eq] at heq
    simpa only [ShiftedConvPair.negEquiv_apply, fedosovaKlingerLoganKernel₁_neg,
      Int.natAbs_neg, Int.cast_neg, abs_neg] using heq

/-- The **Second Fedosova--Klinger-Logan Shifted $\sigma_0$ Convolution Conjecture**
(K. Fedosova and K. Klinger-Logan, *J. Number Theory* (2024), DOI: 10.1016/j.jnt.2024.01.012,
Conjecture 1.3, Eq. (1.14)): for every nonzero integer $n \neq 0$,
$$\sum_{\substack{n_1 + n_2 = n \\ n_1, n_2 \in \mathbb{Z} \setminus \{0\}}}
  \sigma_0(|n_1|)\,\sigma_0(|n_2|)\,\varphi_{\mathrm{FKL}, 2}(n; n_1, n_2)
  = \sigma_0(|n|)\left(\frac{11}{3} - \log(4 \pi^2 |n|)\right).$$ -/
@[expose]
def FedosovaKlingerLoganSecondConjecture : Prop :=
  ∀ {n : ℤ}, n ≠ 0 →
    (∑' p : ShiftedConvPair n,
      (sigma 0 p.fst.natAbs : ℝ) *
        (sigma 0 p.snd.natAbs : ℝ) *
        fedosovaKlingerLoganKernel₂ n p.fst p.snd) =
      (sigma 0 n.natAbs : ℝ) *
        (11 / 3 - Real.log (4 * Real.pi ^ 2 * |(n : ℝ)|))

/-- Definitional equality for `FedosovaKlingerLoganSecondConjecture`. -/
theorem fedosovaKlingerLoganSecondConjecture_def :
    FedosovaKlingerLoganSecondConjecture =
      ∀ {n : ℤ}, n ≠ 0 →
        (∑' p : ShiftedConvPair n,
          (sigma 0 p.fst.natAbs : ℝ) *
            (sigma 0 p.snd.natAbs : ℝ) *
            fedosovaKlingerLoganKernel₂ n p.fst p.snd) =
          (sigma 0 n.natAbs : ℝ) *
            (11 / 3 - Real.log (4 * Real.pi ^ 2 * |(n : ℝ)|)) :=
  rfl

/-- Unfolding characterization of `FedosovaKlingerLoganSecondConjecture`. -/
theorem fedosovaKlingerLoganSecondConjecture_iff :
    FedosovaKlingerLoganSecondConjecture ↔
      ∀ {n : ℤ}, n ≠ 0 →
        (∑' p : ShiftedConvPair n,
          (sigma 0 p.fst.natAbs : ℝ) *
            (sigma 0 p.snd.natAbs : ℝ) *
            fedosovaKlingerLoganKernel₂ n p.fst p.snd) =
          (sigma 0 n.natAbs : ℝ) *
            (11 / 3 - Real.log (4 * Real.pi ^ 2 * |(n : ℝ)|)) :=
  Iff.rfl

/-- Eliminator for `FedosovaKlingerLoganSecondConjecture` at a nonzero shift `n ≠ 0`. -/
theorem FedosovaKlingerLoganSecondConjecture.tsum_eq
    (h : FedosovaKlingerLoganSecondConjecture) {n : ℤ} (hn : n ≠ 0) :
    (∑' p : ShiftedConvPair n,
      (sigma 0 p.fst.natAbs : ℝ) *
        (sigma 0 p.snd.natAbs : ℝ) *
        fedosovaKlingerLoganKernel₂ n p.fst p.snd) =
      (sigma 0 n.natAbs : ℝ) *
        (11 / 3 - Real.log (4 * Real.pi ^ 2 * |(n : ℝ)|)) :=
  h hn

/-- Unconditional reduction of `FedosovaKlingerLoganSecondConjecture` to positive shifts `0 < n`
via `ShiftedConvPair.negEquiv`. -/
theorem fedosovaKlingerLoganSecondConjecture_iff_pos :
    FedosovaKlingerLoganSecondConjecture ↔
      ∀ {n : ℤ}, 0 < n →
        (∑' p : ShiftedConvPair n,
          (sigma 0 p.fst.natAbs : ℝ) *
            (sigma 0 p.snd.natAbs : ℝ) *
            fedosovaKlingerLoganKernel₂ n p.fst p.snd) =
          (sigma 0 n.natAbs : ℝ) *
            (11 / 3 - Real.log (4 * Real.pi ^ 2 * |(n : ℝ)|)) :=
  forall_ne_zero_iff_pos fun n heq ↦ by
    rw [← (ShiftedConvPair.negEquiv n).tsum_eq] at heq
    simpa only [ShiftedConvPair.negEquiv_apply, fedosovaKlingerLoganKernel₂_neg,
      Int.natAbs_neg, Int.cast_neg, abs_neg] using heq

/-- The combined **Fedosova--Klinger-Logan Shifted $\sigma_0$ Convolution Conjecture**
(K. Fedosova and K. Klinger-Logan, *J. Number Theory* (2024), DOI: 10.1016/j.jnt.2024.01.012,
Conjecture 1.3), bundling both conjectural identities Eq. (1.13) and Eq. (1.14). -/
@[expose]
def FedosovaKlingerLoganZeroConjecture : Prop :=
  FedosovaKlingerLoganFirstConjecture ∧ FedosovaKlingerLoganSecondConjecture

/-- Definitional equality for `FedosovaKlingerLoganZeroConjecture`. -/
theorem fedosovaKlingerLoganZeroConjecture_def :
    FedosovaKlingerLoganZeroConjecture =
      (FedosovaKlingerLoganFirstConjecture ∧ FedosovaKlingerLoganSecondConjecture) :=
  rfl

/-- Unfolding characterization of `FedosovaKlingerLoganZeroConjecture`. -/
@[simp, grind =]
theorem fedosovaKlingerLoganZeroConjecture_iff :
    FedosovaKlingerLoganZeroConjecture ↔
      FedosovaKlingerLoganFirstConjecture ∧ FedosovaKlingerLoganSecondConjecture :=
  Iff.rfl

/-- Unconditional reduction of `FedosovaKlingerLoganZeroConjecture` to positive shifts `0 < n`. -/
theorem fedosovaKlingerLoganZeroConjecture_iff_pos :
    FedosovaKlingerLoganZeroConjecture ↔
      (∀ {n : ℤ}, 0 < n →
        (∑' p : ShiftedConvPair n,
          (sigma 0 p.fst.natAbs : ℝ) *
            (sigma 0 p.snd.natAbs : ℝ) *
            fedosovaKlingerLoganKernel₁ n p.fst p.snd) =
          (sigma 0 n.natAbs : ℝ) *
            (2 - Real.log (4 * Real.pi ^ 2 * |(n : ℝ)|))) ∧
      (∀ {n : ℤ}, 0 < n →
        (∑' p : ShiftedConvPair n,
          (sigma 0 p.fst.natAbs : ℝ) *
            (sigma 0 p.snd.natAbs : ℝ) *
            fedosovaKlingerLoganKernel₂ n p.fst p.snd) =
          (sigma 0 n.natAbs : ℝ) *
            (11 / 3 - Real.log (4 * Real.pi ^ 2 * |(n : ℝ)|))) := by
  rw [fedosovaKlingerLoganZeroConjecture_iff, fedosovaKlingerLoganFirstConjecture_iff_pos,
    fedosovaKlingerLoganSecondConjecture_iff_pos]

end ArithmeticFunction
