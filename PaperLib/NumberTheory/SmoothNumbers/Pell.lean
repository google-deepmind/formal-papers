module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.SmoothNumbers

import PaperLib.NumberTheory.SmoothNumbers.Basic
import TauCeti.NumberTheory.SmoothNumbers.Basic
import TauCeti.NumberTheory.SmoothNumbers.Count
import TauCeti.NumberTheory.SmoothNumbers.FactoredNumbers
import TauCeti.NumberTheory.SmoothNumbers.MaxPrimeFac
import TauCeti.NumberTheory.SmoothNumbers.Rankin

/-!
# `B`-Smooth Rationals, Squarefree Cores, and Smooth Pell Reductions

This module develops $B$-smooth positive rational numbers (`Rat.IsSmooth`), the canonical
squarefree-square decomposition $n = \ell(n)\,b(n)^2$ of a natural number into its squarefree core
`Nat.squarefreeCore` and square-root part `Nat.squareRootPart`, and the Størmer–Lehmer reduction
of consecutive $B$-smooth integer products $r(r + 1)$ to Pell equations $x^2 - D y^2 = 1$
parametrized by the $2^{\pi(B)}$ squarefree $B$-smooth positive integers, following:
* `Rat.IsSmooth B q`: positive rationals whose reduced numerator (in absolute value) and reduced
  denominator lie in `Nat.smoothNumbers (B + 1)`, bridged via `TauCeti.NumberTheory.SmoothNumbers`
  to vanishing of `padicValRat p q` at all primes `p > B`, together with closure under
  multiplication, inversion, division, and bound monotonicity;
* `Nat.squarefreeCore` and `Nat.squareRootPart`: explicit prime-factorization formulas for
  $\ell(n)$ and $b(n)$ (with $\ell(0) = b(0) = 0$), strict positivity and squarefreeness for
  $n \ge 1$, the identity $\ell(n)\,b(n)^2 = n$, uniqueness of the decomposition $d c^2 = n$, and
  square-scaling laws $\ell(m^2 n) = \ell(n)$ ($m \ne 0$) and $b(m^2 n) = m\,b(n)$;
* Størmer–Lehmer Pell reduction $(2r + 1)^2 - \ell(4r(r + 1))\,b(4r(r + 1))^2 = 1$, preservation
  of `Nat.smoothNumbers` under $\ell$ and $b$, and the canonical bijection
  `Nat.squarefreeSmoothEquivPowerset` between squarefree $B$-smooth positive integers and
  `(Nat.primesLE B).powerset` of cardinality $2^{\pi(B)}$.

## Main declarations

- `Rat.IsSmooth`, `Rat.isSmooth_iff_padicValRat_eq_zero`, `Rat.IsSmooth.div_natCast`,
  `Rat.IsSmooth.mul`, `Rat.IsSmooth.inv`, `Rat.IsSmooth.div`: $B$-smooth positive rationals,
  `p`-adic valuation characterization, and multiplicative group closure
- `Nat.squarefreeCore`, `Nat.squareRootPart`, `Nat.squarefreeCore_mul_sq_squareRootPart`,
  `Nat.eq_squarefreeCore_and_squareRootPart_of_mul_sq_eq`, `Nat.squarefreeCore_sq_mul`,
  `Nat.squareRootPart_sq_mul`: canonical squarefree core $\ell(n)$ and square-root part $b(n)$,
  uniqueness, and square-scaling laws
- `Nat.pell_eq_of_squarefreeCore_four_mul_consec`,
  `Nat.squarefreeCore_four_mul_consec_mem_smoothNumbers`: Størmer–Lehmer Pell equation reduction
  for consecutive smooth products
- `Nat.squarefreeSmoothFinset`, `Nat.squarefreeSmoothEquivPowerset`,
  `Nat.card_squarefreeSmoothFinset`: finite enumeration and $2^{\pi(B)}$ cardinality of squarefree
  $B$-smooth positive integers
-/

@[expose] public section

/-! ### `B`-Smooth Positive Rationals -/

namespace Rat

/-- A rational number `q : ℚ` is `B`-*smooth* (`Rat.IsSmooth B q`) if `0 < q` and both the
absolute value of its reduced numerator `q.num.natAbs` and its reduced denominator `q.den` belong
to `Nat.smoothNumbers (B + 1)`. -/
def IsSmooth (B : ℕ) (q : ℚ) : Prop :=
  0 < q ∧ q.num.natAbs ∈ Nat.smoothNumbers (B + 1) ∧ q.den ∈ Nat.smoothNumbers (B + 1)

/-- Explicit definition of `Rat.IsSmooth`. -/
theorem isSmooth_def (B : ℕ) (q : ℚ) :
    IsSmooth B q =
      (0 < q ∧ q.num.natAbs ∈ Nat.smoothNumbers (B + 1) ∧ q.den ∈ Nat.smoothNumbers (B + 1)) :=
  rfl

/-- Equivalence characterization of `Rat.IsSmooth`: `q` is `B`-smooth if and only if `0 < q` and
both `q.num.natAbs` and `q.den` belong to `Nat.smoothNumbers (B + 1)`. -/
@[simp, grind =]
theorem isSmooth_iff {B : ℕ} {q : ℚ} :
    IsSmooth B q ↔
      0 < q ∧ q.num.natAbs ∈ Nat.smoothNumbers (B + 1) ∧ q.den ∈ Nat.smoothNumbers (B + 1) :=
  Iff.rfl

/-- `1 : ℚ` is `B`-smooth for every bound `B : ℕ`. -/
theorem isSmooth_one (B : ℕ) : IsSmooth B 1 := by
  refine ⟨one_pos, ?_, ?_⟩ <;> simp [Nat.mem_smoothNumbers]

/-- `p`-adic valuation characterization of `B`-smooth rationals: `q : ℚ` is `B`-smooth if and only
if `0 < q` and `padicValRat p q = 0` for every prime `p > B`. -/
theorem isSmooth_iff_padicValRat_eq_zero {B : ℕ} {q : ℚ} :
    IsSmooth B q ↔ 0 < q ∧ ∀ p : ℕ, p.Prime → B < p → padicValRat p q = 0 := by
  rw [isSmooth_iff]
  refine and_congr_right fun hq ↦ ?_
  rw [Nat.smoothNumbers_succ_eq_factoredNumbers_primesLE,
    ← TauCeti.forall_padicValRat_eq_zero_iff_mem_factoredNumbers hq.ne']
  refine forall₂_congr fun p hp ↦ ?_
  have hmem : p ∉ B.primesLE ↔ B < p := by
    simp [Nat.mem_primesLE, hp]
  rw [hmem]

/-- For any two `B`-smooth positive integers `a, b ∈ Nat.smoothNumbers (B + 1)`, their rational
quotient `(a : ℚ) / (b : ℚ)` is `B`-smooth. -/
theorem IsSmooth.div_natCast {B a b : ℕ}
    (ha : a ∈ Nat.smoothNumbers (B + 1)) (hb : b ∈ Nat.smoothNumbers (B + 1)) :
    IsSmooth B ((a : ℚ) / (b : ℚ)) := by
  have ha0 : 0 < a := Nat.pos_of_mem_smoothNumbers ha
  have hb0 : 0 < b := Nat.pos_of_mem_smoothNumbers hb
  have hq : ((a : ℚ) / (b : ℚ)) = Rat.divInt (a : ℤ) (b : ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast]
  refine ⟨div_pos (Nat.cast_pos.mpr ha0) (Nat.cast_pos.mpr hb0), ?_, ?_⟩
  · refine Nat.mem_smoothNumbers_of_dvd ha ?_
    have hdvd : ((a : ℚ) / (b : ℚ)).num ∣ (a : ℤ) := by
      rw [hq]
      exact Rat.num_dvd (a : ℤ) (Int.natCast_ne_zero.mpr hb0.ne')
    simpa using Int.natAbs_dvd_natAbs.mpr hdvd
  · refine Nat.mem_smoothNumbers_of_dvd hb ?_
    have hdvd : (((a : ℚ) / (b : ℚ)).den : ℤ) ∣ (b : ℤ) := by
      rw [hq]
      exact Rat.den_dvd (a : ℤ) (b : ℤ)
    exact Int.ofNat_dvd.mp hdvd

/-- The product of two `B`-smooth rationals is `B`-smooth. -/
theorem IsSmooth.mul {B : ℕ} {q₁ q₂ : ℚ} (hq₁ : IsSmooth B q₁) (hq₂ : IsSmooth B q₂) :
    IsSmooth B (q₁ * q₂) := by
  rw [isSmooth_iff_padicValRat_eq_zero] at hq₁ hq₂ ⊢
  refine ⟨mul_pos hq₁.1 hq₂.1, fun p hp hpB ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.mul hq₁.1.ne' hq₂.1.ne', hq₁.2 p hp hpB, hq₂.2 p hp hpB, add_zero]

/-- The multiplicative inverse of a `B`-smooth rational is `B`-smooth. -/
theorem IsSmooth.inv {B : ℕ} {q : ℚ} (hq : IsSmooth B q) : IsSmooth B q⁻¹ := by
  rw [isSmooth_iff_padicValRat_eq_zero] at hq ⊢
  refine ⟨inv_pos.mpr hq.1, fun p hp hpB ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.inv, hq.2 p hp hpB, _root_.neg_zero]

/-- The quotient of two `B`-smooth rationals is `B`-smooth. -/
theorem IsSmooth.div {B : ℕ} {q₁ q₂ : ℚ} (hq₁ : IsSmooth B q₁) (hq₂ : IsSmooth B q₂) :
    IsSmooth B (q₁ / q₂) := by
  rw [div_eq_mul_inv]
  exact hq₁.mul hq₂.inv

/-- `Rat.IsSmooth` is monotone in the smoothness bound `B`. -/
theorem IsSmooth.mono {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) {q : ℚ} (hq : IsSmooth B₁ q) :
    IsSmooth B₂ q := by
  rw [isSmooth_iff] at hq ⊢
  exact ⟨hq.1, Nat.smoothNumbers_mono (Nat.add_le_add_right hB 1) hq.2.1,
    Nat.smoothNumbers_mono (Nat.add_le_add_right hB 1) hq.2.2⟩

/-- Positive witness on `ℚ`: `3 / 2` is `3`-smooth. -/
theorem isSmooth_three_three_halves : IsSmooth 3 (3 / 2 : ℚ) := by
  simpa using IsSmooth.div_natCast (B := 3) (a := 3) (b := 2)
    (Nat.mem_smoothNumbers_succ_of_le (by decide) (by decide))
    (Nat.mem_smoothNumbers_succ_of_le (by decide) (by decide))

/-- Negative witness on `ℚ`: `5 / 2` is not `3`-smooth because `5 > 3`. -/
theorem not_isSmooth_three_five_halves : ¬ IsSmooth 3 (5 / 2 : ℚ) := by
  intro h
  have hnum : (5 / 2 : ℚ).num = 5 :=
    Rat.num_div_eq_of_coprime (a := 5) (b := 2) (by decide) (by decide)
  have h5 : (5 / 2 : ℚ).num.natAbs = 5 := by rw [hnum]; rfl
  have hmem : 5 ∈ Nat.smoothNumbers (3 + 1) := h5 ▸ h.2.1
  have hlt : 5 < 3 + 1 := Nat.mem_smoothNumbers'.mp hmem 5 (by decide) dvd_rfl
  omega

end Rat

/-! ### Squarefree Core, Square-Root Part, and Størmer–Lehmer Pell Reductions -/

namespace Nat

section SquarefreeCore

/-- The *squarefree core* $\ell(n)$ of a natural number `n`, defined as `0` at `n = 0` and as the
product of the prime factors `p` of `n` having odd `p`-adic valuation `n.factorization p % 2 = 1`
for `n ≠ 0`. -/
def squarefreeCore (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors with n.factorization p % 2 = 1, p

/-- Explicit definition of `Nat.squarefreeCore`. -/
theorem squarefreeCore_def (n : ℕ) :
    squarefreeCore n =
      if n = 0 then 0 else ∏ p ∈ n.primeFactors with n.factorization p % 2 = 1, p :=
  rfl

/-- The *square-root part* $b(n)$ of a natural number `n`, defined as `0` at `n = 0` and as
`∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)` for `n ≠ 0`. -/
def squareRootPart (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)

/-- Explicit definition of `Nat.squareRootPart`. -/
theorem squareRootPart_def (n : ℕ) :
    squareRootPart n =
      if n = 0 then 0 else ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2) :=
  rfl

/-- The squarefree core of `0` is `0`. -/
@[simp]
theorem squarefreeCore_zero : squarefreeCore 0 = 0 :=
  rfl

/-- The squarefree core of `1` is `1`. -/
@[simp]
theorem squarefreeCore_one : squarefreeCore 1 = 1 := by
  simp [squarefreeCore]

/-- The square-root part of `0` is `0`. -/
@[simp]
theorem squareRootPart_zero : squareRootPart 0 = 0 :=
  rfl

/-- The square-root part of `1` is `1`. -/
@[simp]
theorem squareRootPart_one : squareRootPart 1 = 1 := by
  simp [squareRootPart]

/-- For every positive natural number `0 < n`, `squarefreeCore n` is strictly positive. -/
theorem squarefreeCore_pos {n : ℕ} (hn : 0 < n) : 0 < squarefreeCore n := by
  rw [squarefreeCore, ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne']
  exact Finset.prod_pos fun p hp ↦ Nat.pos_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)

/-- For every positive natural number `0 < n`, `squareRootPart n` is strictly positive. -/
theorem squareRootPart_pos {n : ℕ} (hn : 0 < n) : 0 < squareRootPart n := by
  rw [squareRootPart, ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne']
  exact Finset.prod_pos fun p hp ↦ pow_pos (Nat.pos_of_mem_primeFactors hp) _

private lemma squarefree_prod_of_prime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun _ hp _ hq hpq ↦ coprime_iff_isRelPrime.mp <| (coprime_primes (hS _ hp) (hS _ hq)).mpr hpq)
    fun _ hp ↦ (hS _ hp).prime.squarefree

/-- For every nonzero natural number `n ≠ 0`, `squarefreeCore n` is squarefree. -/
theorem squarefree_squarefreeCore {n : ℕ} (hn : n ≠ 0) : Squarefree (squarefreeCore n) := by
  rw [squarefreeCore, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
  exact squarefree_prod_of_prime fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)

/-- Canonical squarefree-square identity: every natural number `n` satisfies
`squarefreeCore n * (squareRootPart n) ^ 2 = n`. -/
theorem squarefreeCore_mul_sq_squareRootPart (n : ℕ) :
    squarefreeCore n * (squareRootPart n) ^ 2 = n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [squarefreeCore, squareRootPart, ite_eq_right_iff.mpr fun h ↦ absurd h hn,
    ite_eq_right_iff.mpr fun h ↦ absurd h hn, ← Finset.prod_pow]
  have h1 : (∏ p ∈ n.primeFactors with n.factorization p % 2 = 1, p) =
      ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p ↦ n.factorization p % 2 = 1)
      (fun p ↦ p ^ (n.factorization p % 2))]
    have heven : (∏ p ∈ n.primeFactors with ¬ n.factorization p % 2 = 1,
        p ^ (n.factorization p % 2)) = 1 := by
      refine Finset.prod_eq_one fun p hp ↦ ?_
      have hmod : n.factorization p % 2 = 0 := by
        have := (Finset.mem_filter.mp hp).2
        omega
      simp [hmod]
    rw [heven, mul_one]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2, pow_one]
  rw [h1, ← Finset.prod_mul_distrib]
  have h2 : (∏ p ∈ n.primeFactors,
      p ^ (n.factorization p % 2) * (p ^ (n.factorization p / 2)) ^ 2) =
      ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [← pow_mul, ← pow_add, mul_comm _ 2, Nat.mod_add_div]
  rw [h2]
  exact Nat.prod_factorization_pow_eq_self hn

/-- For every `n : ℕ`, `squarefreeCore n` divides `n`. -/
theorem squarefreeCore_dvd (n : ℕ) : squarefreeCore n ∣ n :=
  ⟨(squareRootPart n) ^ 2, (squarefreeCore_mul_sq_squareRootPart n).symm⟩

/-- For every `n : ℕ`, `(squareRootPart n) ^ 2` divides `n`. -/
theorem sq_squareRootPart_dvd (n : ℕ) : (squareRootPart n) ^ 2 ∣ n :=
  ⟨squarefreeCore n, by rw [mul_comm, squarefreeCore_mul_sq_squareRootPart]⟩

/-- For every `n : ℕ`, `squareRootPart n` divides `n`. -/
theorem squareRootPart_dvd (n : ℕ) : squareRootPart n ∣ n :=
  (dvd_pow_self _ two_ne_zero).trans (sq_squareRootPart_dvd n)

/-- Uniqueness of the squarefree-square decomposition: if `n ≠ 0` and `d * c ^ 2 = n` with
`Squarefree d` and `0 < c`, then `d = squarefreeCore n` and `c = squareRootPart n`. -/
theorem eq_squarefreeCore_and_squareRootPart_of_mul_sq_eq {n d c : ℕ}
    (hn : n ≠ 0) (hd : Squarefree d) (hc : 0 < c) (h : d * c ^ 2 = n) :
    d = squarefreeCore n ∧ c = squareRootPart n := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hc0 : c ≠ 0 := hc.ne'
  have hsfc_pos := squarefreeCore_pos (Nat.pos_of_ne_zero hn)
  have hsrp_pos := squareRootPart_pos (Nat.pos_of_ne_zero hn)
  have hfac_n : ∀ p, n.factorization p = d.factorization p + 2 * c.factorization p := by
    intro p
    rw [← h, Nat.factorization_mul hd0 (pow_ne_zero 2 hc0), add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hfac_core : ∀ p, n.factorization p =
      (squarefreeCore n).factorization p + 2 * (squareRootPart n).factorization p := by
    intro p
    conv_lhs => rw [← squarefreeCore_mul_sq_squareRootPart n]
    rw [Nat.factorization_mul hsfc_pos.ne' (pow_ne_zero 2 hsrp_pos.ne'), add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul]
  refine ⟨Nat.eq_of_factorization_eq hd0 hsfc_pos.ne' fun p ↦ ?_,
    Nat.eq_of_factorization_eq hc0 hsrp_pos.ne' fun p ↦ ?_⟩
  · have h1 := hfac_n p
    have h2 := hfac_core p
    have h3 := hd.natFactorization_le_one p
    have h4 := (squarefree_squarefreeCore hn).natFactorization_le_one p
    omega
  · have h1 := hfac_n p
    have h2 := hfac_core p
    have h3 := hd.natFactorization_le_one p
    have h4 := (squarefree_squarefreeCore hn).natFactorization_le_one p
    omega

/-- If `n` is squarefree, then `squarefreeCore n = n`. -/
theorem squarefreeCore_eq_self_of_squarefree {n : ℕ} (hn : Squarefree n) :
    squarefreeCore n = n :=
  ((eq_squarefreeCore_and_squareRootPart_of_mul_sq_eq hn.ne_zero hn zero_lt_one (by simp)).1).symm

/-- If `n` is squarefree, then `squareRootPart n = 1`. -/
theorem squareRootPart_eq_one_of_squarefree {n : ℕ} (hn : Squarefree n) :
    squareRootPart n = 1 :=
  ((eq_squarefreeCore_and_squareRootPart_of_mul_sq_eq hn.ne_zero hn zero_lt_one (by simp)).2).symm

/-- Square-scaling invariance of `Nat.squarefreeCore`: for `m ≠ 0` and any `n : ℕ`,
`squarefreeCore (m ^ 2 * n) = squarefreeCore n`. -/
theorem squarefreeCore_sq_mul {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    squarefreeCore (m ^ 2 * n) = squarefreeCore n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hmn : m ^ 2 * n ≠ 0 := mul_ne_zero (pow_ne_zero 2 hm) hn
  have heq : squarefreeCore n * (m * squareRootPart n) ^ 2 = m ^ 2 * n := by
    calc
      squarefreeCore n * (m * squareRootPart n) ^ 2
        = m ^ 2 * (squarefreeCore n * (squareRootPart n) ^ 2) := by ring
      _ = m ^ 2 * n := by rw [squarefreeCore_mul_sq_squareRootPart]
  exact ((eq_squarefreeCore_and_squareRootPart_of_mul_sq_eq hmn (squarefree_squarefreeCore hn)
    (mul_pos (Nat.pos_of_ne_zero hm) (squareRootPart_pos (Nat.pos_of_ne_zero hn))) heq).1).symm

/-- Square-scaling homogeneity of `Nat.squareRootPart`: for all `m, n : ℕ`,
`squareRootPart (m ^ 2 * n) = m * squareRootPart n`. -/
theorem squareRootPart_sq_mul (m n : ℕ) :
    squareRootPart (m ^ 2 * n) = m * squareRootPart n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hmn : m ^ 2 * n ≠ 0 := mul_ne_zero (pow_ne_zero 2 hm) hn
  have heq : squarefreeCore n * (m * squareRootPart n) ^ 2 = m ^ 2 * n := by
    calc
      squarefreeCore n * (m * squareRootPart n) ^ 2
        = m ^ 2 * (squarefreeCore n * (squareRootPart n) ^ 2) := by ring
      _ = m ^ 2 * n := by rw [squarefreeCore_mul_sq_squareRootPart]
  exact ((eq_squarefreeCore_and_squareRootPart_of_mul_sq_eq hmn (squarefree_squarefreeCore hn)
    (mul_pos (Nat.pos_of_ne_zero hm) (squareRootPart_pos (Nat.pos_of_ne_zero hn))) heq).2).symm

end SquarefreeCore

section PellReduction

/-- If `n ∈ Nat.smoothNumbers k`, then its squarefree core `squarefreeCore n` also belongs to
`Nat.smoothNumbers k`. -/
theorem squarefreeCore_mem_smoothNumbers {k n : ℕ} (hn : n ∈ Nat.smoothNumbers k) :
    squarefreeCore n ∈ Nat.smoothNumbers k :=
  Nat.mem_smoothNumbers_of_dvd hn (squarefreeCore_dvd n)

/-- If `n ∈ Nat.smoothNumbers k`, then its square-root part `squareRootPart n` also belongs to
`Nat.smoothNumbers k`. -/
theorem squareRootPart_mem_smoothNumbers {k n : ℕ} (hn : n ∈ Nat.smoothNumbers k) :
    squareRootPart n ∈ Nat.smoothNumbers k :=
  Nat.mem_smoothNumbers_of_dvd hn (squareRootPart_dvd n)

/-- Multiplying `n` by `4` preserves its squarefree core:
`squarefreeCore (4 * n) = squarefreeCore n`. -/
theorem squarefreeCore_four_mul (n : ℕ) :
    squarefreeCore (4 * n) = squarefreeCore n := by
  have h4 : 4 * n = 2 ^ 2 * n := by ring
  rw [h4, squarefreeCore_sq_mul two_ne_zero]

/-- Multiplying `n` by `4` doubles its square-root part:
`squareRootPart (4 * n) = 2 * squareRootPart n`. -/
theorem squareRootPart_four_mul (n : ℕ) :
    squareRootPart (4 * n) = 2 * squareRootPart n := by
  have h4 : 4 * n = 2 ^ 2 * n := by ring
  rw [h4, squareRootPart_sq_mul]

/-- Størmer–Lehmer Pell reduction: for every `r : ℕ`, setting `x = 2 * r + 1`,
`D = squarefreeCore (4 * r * (r + 1))`, and `y = squareRootPart (4 * r * (r + 1))` yields an
integer solution to the Pell equation `x ^ 2 - D * y ^ 2 = 1`. -/
theorem pell_eq_of_squarefreeCore_four_mul_consec (r : ℕ) :
    ((2 * r + 1 : ℕ) : ℤ) ^ 2 -
      (squarefreeCore (4 * r * (r + 1)) : ℤ) *
        (squareRootPart (4 * r * (r + 1)) : ℤ) ^ 2 = 1 := by
  have hmul : (squarefreeCore (4 * r * (r + 1)) : ℤ) *
      (squareRootPart (4 * r * (r + 1)) : ℤ) ^ 2 = ((4 * r * (r + 1) : ℕ) : ℤ) := by
    exact_mod_cast squarefreeCore_mul_sq_squareRootPart (4 * r * (r + 1))
  rw [hmul]
  push_cast
  ring

/-- If a consecutive product `r * (r + 1)` belongs to `Nat.smoothNumbers k`, then the Pell
radicand `squarefreeCore (4 * r * (r + 1))` also belongs to `Nat.smoothNumbers k`. -/
theorem squarefreeCore_four_mul_consec_mem_smoothNumbers {k r : ℕ}
    (h : r * (r + 1) ∈ Nat.smoothNumbers k) :
    squarefreeCore (4 * r * (r + 1)) ∈ Nat.smoothNumbers k := by
  rw [mul_assoc, squarefreeCore_four_mul]
  exact squarefreeCore_mem_smoothNumbers h

/-- The finite set $\mathcal{S}_{\mathrm{sf}}(B)$ of squarefree `B`-smooth positive integers,
defined as the image of `(Nat.primesLE B).powerset` under `S ↦ ∏ p ∈ S, p`. -/
def squarefreeSmoothFinset (B : ℕ) : Finset ℕ :=
  (Nat.primesLE B).powerset.image (fun S ↦ ∏ p ∈ S, p)

/-- Explicit definition of `Nat.squarefreeSmoothFinset`. -/
theorem squarefreeSmoothFinset_def (B : ℕ) :
    squarefreeSmoothFinset B = (Nat.primesLE B).powerset.image (fun S ↦ ∏ p ∈ S, p) :=
  rfl

/-- A natural number `D` belongs to `Nat.squarefreeSmoothFinset B` if and only if `D` is
squarefree and `B`-smooth (`D ∈ Nat.smoothNumbers (B + 1)`). -/
@[simp, grind =]
theorem mem_squarefreeSmoothFinset_iff {B D : ℕ} :
    D ∈ squarefreeSmoothFinset B ↔ Squarefree D ∧ D ∈ Nat.smoothNumbers (B + 1) := by
  rw [squarefreeSmoothFinset, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, rfl⟩
    rw [Finset.mem_powerset] at hS
    have hprime : ∀ p ∈ S, p.Prime := fun p hp ↦ Nat.prime_of_mem_primesLE (hS hp)
    have hsq : Squarefree (∏ p ∈ S, p) := squarefree_prod_of_prime hprime
    refine ⟨hsq, ?_⟩
    rw [mem_smoothNumbers_succ_iff_primeFactors_subset, Nat.primeFactors_prod hprime]
    exact ⟨hsq.ne_zero, hS⟩
  · rintro ⟨hsq, hsm⟩
    rw [mem_smoothNumbers_succ_iff_primeFactors_subset] at hsm
    exact ⟨D.primeFactors, Finset.mem_powerset.mpr hsm.2, Nat.prod_primeFactors_of_squarefree hsq⟩

/-- Canonical bijection between `{D : ℕ // Squarefree D ∧ D ∈ Nat.smoothNumbers (B + 1)}`
and `(Nat.primesLE B).powerset`, sending `D` to `D.primeFactors` and `S` to `∏ p ∈ S, p`. -/
def squarefreeSmoothEquivPowerset (B : ℕ) :
    {D : ℕ // Squarefree D ∧ D ∈ Nat.smoothNumbers (B + 1)} ≃ (Nat.primesLE B).powerset where
  toFun D := ⟨D.val.primeFactors, by
    exact Finset.mem_powerset.mpr
      (mem_smoothNumbers_succ_iff_primeFactors_subset.mp D.property.2).2⟩
  invFun S := ⟨∏ p ∈ S.val, p, by
    have hS : S.val ⊆ Nat.primesLE B := Finset.mem_powerset.mp S.property
    have hprime : ∀ p ∈ S.val, p.Prime := fun p hp ↦ Nat.prime_of_mem_primesLE (hS hp)
    have hsq : Squarefree (∏ p ∈ S.val, p) := squarefree_prod_of_prime hprime
    refine ⟨hsq, mem_smoothNumbers_succ_iff_primeFactors_subset.mpr ?_⟩
    rw [Nat.primeFactors_prod hprime]
    exact ⟨hsq.ne_zero, hS⟩⟩
  left_inv D := by exact Subtype.ext (Nat.prod_primeFactors_of_squarefree D.property.1)
  right_inv S := by
    ext p
    have hS : S.val ⊆ Nat.primesLE B := Finset.mem_powerset.mp S.property
    have hprime : ∀ q ∈ S.val, q.Prime := fun q hq ↦ Nat.prime_of_mem_primesLE (hS hq)
    simp [Nat.primeFactors_prod hprime]

/-- Forward evaluation of `Nat.squarefreeSmoothEquivPowerset B`: it sends a squarefree `B`-smooth
positive integer `D` to its finite set of prime factors `D.1.primeFactors`. -/
@[simp, grind =]
theorem squarefreeSmoothEquivPowerset_apply (B : ℕ)
    (D : {D : ℕ // Squarefree D ∧ D ∈ Nat.smoothNumbers (B + 1)}) :
    ((squarefreeSmoothEquivPowerset B D : (Nat.primesLE B).powerset) : Finset ℕ) =
      D.val.primeFactors :=
  rfl

/-- Inverse evaluation of `Nat.squarefreeSmoothEquivPowerset B`: it sends a subset `S` of
`Nat.primesLE B` to the product `∏ p ∈ S.1, p`. -/
@[simp, grind =]
theorem squarefreeSmoothEquivPowerset_symm_apply (B : ℕ)
    (S : (Nat.primesLE B).powerset) :
    ((squarefreeSmoothEquivPowerset B).symm S : ℕ) = ∏ p ∈ S.val, p :=
  rfl

/-- The number of squarefree `B`-smooth positive integers equals `2 ^ Nat.primeCounting B`. -/
theorem card_squarefreeSmoothFinset (B : ℕ) :
    (squarefreeSmoothFinset B).card = 2 ^ Nat.primeCounting B := by
  rw [squarefreeSmoothFinset, Finset.card_image_of_injOn, Finset.card_powerset,
    Nat.primesLE_card_eq_primeCounting]
  intro S₁ hS₁ S₂ hS₂ hprod
  rw [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset] at hS₁ hS₂
  have hp₁ : ∀ p ∈ S₁, p.Prime := fun p hp ↦ Nat.prime_of_mem_primesLE (hS₁ hp)
  have hp₂ : ∀ p ∈ S₂, p.Prime := fun p hp ↦ Nat.prime_of_mem_primesLE (hS₂ hp)
  rw [← Nat.primeFactors_prod hp₁, ← Nat.primeFactors_prod hp₂]
  exact congrArg Nat.primeFactors hprod

end PellReduction

end Nat
