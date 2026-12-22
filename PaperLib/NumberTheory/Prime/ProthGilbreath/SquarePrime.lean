module

public import PaperLib.NumberTheory.ArithmeticFunction.PowerfulNumbers.SquarePrime
public import PaperLib.NumberTheory.Prime.ProthGilbreath.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Square-Prime Numbers, Binary Gaps, and Alternating Left-Edge Ones

This module builds on canonical square-prime numbers `PaperLib.Nat.IsSquarePrime` from
`PaperLib.NumberTheory.ArithmeticFunction.PowerfulNumbers.SquarePrime` (`p * k ^ 2` with `p` prime
and `2 ≤ k`), proves via Pell replication that every power of two `2 ^ k` occurs infinitely often
as a gap between square-prime numbers, introduces the eastern-edge operator
`PaperLib.ProthGilbreath.eastEdge` and a general two-column bordering principle, and constructs a
strictly increasing sequence of square-prime numbers whose iterated absolute-difference triangle
has `1` at every odd row on the left edge.

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.ProthGilbreath.InfiniteSquarePrimeGaps`: predicate that infinitely many pairs of
  square-prime numbers `(a, b)` satisfy `b < a` and `a - b = x`, with
  `infiniteSquarePrimeGaps_iff`.
- `PaperLib.ProthGilbreath.eastEdge`: eastern-edge entry `d_{m - 1 - j}^{(j)}(u)` at length `m`
  and row `j`.

## Main results

- `PaperLib.ProthGilbreath.isSquarePrime_mul_sq`,
  `PaperLib.ProthGilbreath.isSquarePrime_unique`,
  `PaperLib.ProthGilbreath.not_isSquarePrime_two`,
  `PaperLib.ProthGilbreath.not_isSquarePrime_four`: square scaling, unique canonical factorization
  `k ^ 2 * p`, and small non-square-prime witnesses for `PaperLib.Nat.IsSquarePrime` (defined in
  `PaperLib.NumberTheory.ArithmeticFunction.PowerfulNumbers.SquarePrime`).
- `PaperLib.ProthGilbreath.InfiniteSquarePrimeGaps.exists_gt`,
  `PaperLib.ProthGilbreath.infiniteSquarePrimeGaps_of_distinct_primes`,
  `PaperLib.ProthGilbreath.infiniteSquarePrimeGaps_one`,
  `PaperLib.ProthGilbreath.infiniteSquarePrimeGaps_two`,
  `PaperLib.ProthGilbreath.infiniteSquarePrimeGaps_sq_mul`,
  `PaperLib.ProthGilbreath.infiniteSquarePrimeGaps_two_pow`: Pell replication of square-prime
  pairs and infinitely many pairs at every gap `2 ^ k`.
- `PaperLib.ProthGilbreath.eastEdge_zero`, `PaperLib.ProthGilbreath.eastEdge_succ_self`,
  `PaperLib.ProthGilbreath.eastEdge_eq_of_eqOn`, `PaperLib.ProthGilbreath.eastEdge_append_succ`,
  `PaperLib.ProthGilbreath.borderTwoStep`, `PaperLib.ProthGilbreath.borderTwoStep_of_eqOn`,
  `PaperLib.ProthGilbreath.exists_strictMono_squarePrime_absDiffLeftEdge_odd_eq_one`: eastern edge,
  two-column bordering, and existence of a strictly increasing square-prime sequence with
  alternating `1`s on the left edge.

## References

- R. N. Bhat, *Distribution of Square-Prime Numbers*, Missouri J. Math. Sci. (2022),
  `doi:10.35834/2022/3401121`.
- A. M. Odlyzko, *Iterated absolute values of differences of consecutive primes*,
  Math. Comp. **61** (1993), no. 203, 373–380, `doi:10.1090/s0025-5718-1993-1182247-7`.
- G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman,
  *An Introduction to the Theory of Numbers*, 6th ed., Oxford University Press, 2008,
  `doi:10.1093/oso/9780199219858.001.0001`.
- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed.,
  Springer, 1990, `doi:10.1007/978-1-4757-2103-4`.
* Raghavendra N Bhat, Cristian Cobeli, Alexandru Zaharescu, *On Quasi-Periodicity in
  Proth-Gilbreath Triangles*, arXiv:2307.11776 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace PaperLib.ProthGilbreath

/-! ### 1. Square-Prime Scaling, Uniqueness, and Witnesses -/

/-- Multiplying a square-prime number by the square of a positive integer gives a square-prime
number. -/
theorem isSquarePrime_mul_sq {n d : ℕ} (hn : Nat.IsSquarePrime n) (hd : 0 < d) :
    Nat.IsSquarePrime (n * d ^ 2) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := Nat.isSquarePrime_iff.mp hn
  rw [mul_assoc, ← mul_pow]
  exact Nat.isSquarePrime_mul_sq hp (hk.trans (Nat.le_mul_of_pos_right k hd))

/-- Uniqueness of the representation `k ^ 2 * p` for `0 < k` and `p` prime. -/
theorem isSquarePrime_unique {k₁ k₂ p₁ p₂ : ℕ} (hk₁ : 0 < k₁)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (h : k₁ ^ 2 * p₁ = k₂ ^ 2 * p₂) :
    k₁ = k₂ ∧ p₁ = p₂ := by
  have hn₀ : k₁ ^ 2 * p₁ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hk₁.ne') hp₁.ne_zero
  have hk₂ : k₂ ≠ 0 := by
    intro hk
    rw [hk, zero_pow two_ne_zero, zero_mul] at h
    exact hn₀ h
  have hp_eq : p₁ = p₂ := by
    by_contra hne
    have hfac := congrArg (fun m ↦ m.factorization p₁) h
    rw [Nat.factorization_mul (pow_ne_zero 2 hk₁.ne') hp₁.ne_zero,
      Nat.factorization_mul (pow_ne_zero 2 hk₂) hp₂.ne_zero,
      Nat.factorization_pow, Nat.factorization_pow] at hfac
    simp only [add_apply, smul_apply, smul_eq_mul,
      hp₁.factorization_self] at hfac
    have hzero : p₂.factorization p₁ = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
        hne ((hp₂.eq_one_or_self_of_dvd p₁ hdvd).resolve_left hp₁.ne_one)
    rw [hzero] at hfac
    omega
  subst hp_eq
  have hsq : k₁ ^ 2 = k₂ ^ 2 := Nat.mul_right_cancel hp₁.pos h
  exact ⟨Nat.pow_left_injective two_ne_zero hsq, rfl⟩

/-- Non-example witness: `2` is not square-prime. -/
theorem not_isSquarePrime_two : ¬ Nat.IsSquarePrime 2 :=
  fun h ↦ by have := h.eight_le; omega

/-- Non-example witness: `4` is not square-prime. -/
theorem not_isSquarePrime_four : ¬ Nat.IsSquarePrime 4 :=
  fun h ↦ by have := h.eight_le; omega

/-! ### 2. Infinite Square-Prime Gaps at Powers of Two -/

/-- A natural number `x` is an *infinite square-prime gap* if infinitely many pairs `(a, b)` of
square-prime numbers satisfy `b < a` and `a - b = x`. -/
def InfiniteSquarePrimeGaps (x : ℕ) : Prop :=
  Set.Infinite
    {p : ℕ × ℕ | Nat.IsSquarePrime p.1 ∧ Nat.IsSquarePrime p.2 ∧ p.2 < p.1 ∧ p.1 - p.2 = x}

/-- Characterization of `PaperLib.ProthGilbreath.InfiniteSquarePrimeGaps`. -/
theorem infiniteSquarePrimeGaps_iff (x : ℕ) :
    InfiniteSquarePrimeGaps x ↔
      Set.Infinite
        {p : ℕ × ℕ |
          Nat.IsSquarePrime p.1 ∧ Nat.IsSquarePrime p.2 ∧ p.2 < p.1 ∧ p.1 - p.2 = x} :=
  Iff.rfl

/-- An infinite gap family supplies square-prime pairs `(a, b)` with `N < b < a` and
`a - b = x` for every threshold `N`. -/
theorem InfiniteSquarePrimeGaps.exists_gt {x : ℕ} (hx : InfiniteSquarePrimeGaps x) (N : ℕ) :
    ∃ a b : ℕ, N < b ∧ b < a ∧ Nat.IsSquarePrime a ∧ Nat.IsSquarePrime b ∧ a - b = x := by
  by_contra hnone
  push Not at hnone
  let S : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | Nat.IsSquarePrime p.1 ∧ Nat.IsSquarePrime p.2 ∧ p.2 < p.1 ∧ p.1 - p.2 = x}
  have hsub : S ⊆ Set.Iic (N + x) ×ˢ Set.Iic N := by
    rintro ⟨a, b⟩ ⟨ha, hb, hba, hdiff⟩
    have hbN : b ≤ N := by
      by_contra hgt
      exact hnone a b (lt_of_not_ge hgt) hba ha hb hdiff
    refine ⟨?_, hbN⟩
    change a ≤ N + x
    omega
  have hfin : S.Finite := ((Set.finite_Iic (N + x)).prod (Set.finite_Iic N)).subset hsub
  exact hx hfin

/-- Pell replication: any integer solution `(p : ℤ) * u₀ ^ 2 - (q : ℤ) * v₀ ^ 2 = x` with
distinct primes `p ≠ q` and `1 ≤ u₀, v₀` generates infinitely many square-prime pairs at gap
`x`. -/
theorem infiniteSquarePrimeGaps_of_distinct_primes {p q u₀ v₀ x : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hu₀ : 1 ≤ u₀) (hv₀ : 1 ≤ v₀)
    (h : (p : ℤ) * (u₀ : ℤ) ^ 2 - (q : ℤ) * (v₀ : ℤ) ^ 2 = x) :
    InfiniteSquarePrimeGaps x := by
  have hd_pos : (0 : ℤ) < (p : ℤ) * (q : ℤ) := by
    exact_mod_cast mul_pos hp.pos hq.pos
  have hd_nsq : ¬ IsSquare ((p : ℤ) * (q : ℤ)) := by
    have hsq : Squarefree (p * q) :=
      (Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr hpq)).mpr
        ⟨hp.squarefree, hq.squarefree⟩
    have hsqZ : Squarefree ((p * q : ℕ) : ℤ) := Int.squarefree_natCast.mpr hsq
    rintro ⟨r, hr⟩
    have hr' : ((p * q : ℕ) : ℤ) = r * r := by push_cast; exact hr
    have hunit : IsUnit r := hsqZ r ⟨1, by rw [hr', mul_one]⟩
    have h4 : 4 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
    rcases Int.isUnit_iff.mp hunit with rfl | rfl
    · have : p * q = 1 := by exact_mod_cast hr'
      omega
    · have : p * q = 1 := by exact_mod_cast (by simpa using hr' : ((p * q : ℕ) : ℤ) = 1)
      omega
  obtain ⟨a, hax, hay⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hd_pos hd_nsq
  have hx_pos : ∀ n : ℕ, 0 < (a ^ n).x := fun n ↦
    Pell.Solution₁.x_pow_pos (zero_lt_one.trans hax) n
  have hy_nonneg : ∀ n : ℕ, 0 ≤ (a ^ n).y := by
    intro n
    cases n with
    | zero => simp
    | succ n => exact (Pell.Solution₁.y_pow_succ_pos (zero_lt_one.trans hax) hay n).le
  have hx_strict : StrictMono (fun n : ℕ ↦ (a ^ n).x) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    rw [pow_succ, Pell.Solution₁.x_mul]
    have h1 := hx_pos n
    have h2 := hy_nonneg n
    have hmul : 0 ≤ (p : ℤ) * (q : ℤ) * ((a ^ n).y * a.y) :=
      mul_nonneg hd_pos.le (mul_nonneg h2 hay.le)
    nlinarith
  let X : ℕ → ℕ := fun n ↦ (a ^ (n + 1)).x.toNat
  let Y : ℕ → ℕ := fun n ↦ (a ^ (n + 1)).y.toNat
  have hX_cast : ∀ n, (X n : ℤ) = (a ^ (n + 1)).x := fun n ↦
    Int.toNat_of_nonneg (hx_pos (n + 1)).le
  have hY_cast : ∀ n, (Y n : ℤ) = (a ^ (n + 1)).y := fun n ↦
    Int.toNat_of_nonneg (hy_nonneg (n + 1))
  have hX_ge_two : ∀ n, 2 ≤ X n := by
    intro n
    have h1 : (a ^ 0).x < (a ^ (n + 1)).x := hx_strict (Nat.zero_lt_succ n)
    simp only [pow_zero, Pell.Solution₁.x_one] at h1
    have hX := hX_cast n
    omega
  have hX_strict : StrictMono X := by
    intro m n hmn
    have hm := hX_cast m
    have hn := hX_cast n
    have hlt := hx_strict (Nat.succ_lt_succ hmn)
    simp only [Nat.succ_eq_add_one] at hlt
    omega
  let U : ℕ → ℕ := fun n ↦ X n * u₀ + q * Y n * v₀
  let V : ℕ → ℕ := fun n ↦ X n * v₀ + p * Y n * u₀
  let f : ℕ → ℕ × ℕ := fun n ↦ ((U n) ^ 2 * p, (V n) ^ 2 * q)
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have hfst := congrArg Prod.fst hmn
    have hUeq : U m = U n :=
      Nat.pow_left_injective two_ne_zero (Nat.mul_right_cancel hp.pos hfst)
    have hY_mono : Monotone Y := by
      intro i j hij
      rcases hij.eq_or_lt with rfl | hlt
      · rfl
      · have hpi := (a ^ (i + 1)).prop
        have hpj := (a ^ (j + 1)).prop
        have hltX : (a ^ (i + 1)).x < (a ^ (j + 1)).x := hx_strict (Nat.succ_lt_succ hlt)
        have hltX2 : (a ^ (i + 1)).x ^ 2 < (a ^ (j + 1)).x ^ 2 := by nlinarith [hx_pos (i + 1)]
        have hYsq :
            (p : ℤ) * (q : ℤ) * (a ^ (i + 1)).y ^ 2 <
              (p : ℤ) * (q : ℤ) * (a ^ (j + 1)).y ^ 2 := by
          linarith
        have hYsq' : (a ^ (i + 1)).y ^ 2 < (a ^ (j + 1)).y ^ 2 :=
          lt_of_mul_lt_mul_left hYsq hd_pos.le
        have hyi := hy_nonneg (i + 1)
        have hyj := hy_nonneg (j + 1)
        have hy_lt : (a ^ (i + 1)).y < (a ^ (j + 1)).y := by nlinarith
        have hyic := hY_cast i
        have hyjc := hY_cast j
        omega
    dsimp only [U] at hUeq
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have h1 : X m * u₀ < X n * u₀ := Nat.mul_lt_mul_of_pos_right (hX_strict hlt) hu₀
      have h2 : q * Y m * v₀ ≤ q * Y n * v₀ := by
        gcongr
        exact hY_mono hlt.le
      omega
    · rfl
    · have h1 : X n * u₀ < X m * u₀ := Nat.mul_lt_mul_of_pos_right (hX_strict hgt) hu₀
      have h2 : q * Y n * v₀ ≤ q * Y m * v₀ := by
        gcongr
        exact hY_mono hgt.le
      omega
  have hx_pos_nat : 0 < x := by
    by_contra hx0
    have hx_eq : x = 0 := by omega
    subst hx_eq
    have heqZ : (p : ℤ) * (u₀ : ℤ) ^ 2 = (q : ℤ) * (v₀ : ℤ) ^ 2 := sub_eq_zero.mp h
    have heqN : u₀ ^ 2 * p = v₀ ^ 2 * q := by
      have : p * u₀ ^ 2 = q * v₀ ^ 2 := by exact_mod_cast heqZ
      linarith
    exact hpq (isSquarePrime_unique hu₀ hp hq heqN).2
  have hmaps : ∀ n, f n ∈
      {pair : ℕ × ℕ | Nat.IsSquarePrime pair.1 ∧ Nat.IsSquarePrime pair.2 ∧
        pair.2 < pair.1 ∧ pair.1 - pair.2 = x} := by
    intro n
    have hU2 : 2 ≤ U n := by
      have : 2 ≤ X n * u₀ := by nlinarith [hX_ge_two n, hu₀]
      dsimp only [U]
      omega
    have hV2 : 2 ≤ V n := by
      have : 2 ≤ X n * v₀ := by nlinarith [hX_ge_two n, hv₀]
      dsimp only [V]
      omega
    have hpell : (X n : ℤ) ^ 2 - (p : ℤ) * (q : ℤ) * (Y n : ℤ) ^ 2 = 1 := by
      rw [hX_cast, hY_cast]
      exact (a ^ (n + 1)).prop
    have hid :
        (p : ℤ) * (U n : ℤ) ^ 2 - (q : ℤ) * (V n : ℤ) ^ 2 =
          ((X n : ℤ) ^ 2 - (p : ℤ) * (q : ℤ) * (Y n : ℤ) ^ 2) *
            ((p : ℤ) * (u₀ : ℤ) ^ 2 - (q : ℤ) * (v₀ : ℤ) ^ 2) := by
      simp only [U, V]
      push_cast
      ring
    rw [hpell, one_mul, h] at hid
    have hdiffZ : ((U n ^ 2 * p : ℕ) : ℤ) - ((V n ^ 2 * q : ℕ) : ℤ) = (x : ℤ) := by
      push_cast
      linarith [hid]
    have hlt : V n ^ 2 * q < U n ^ 2 * p := by
      have : ((V n ^ 2 * q : ℕ) : ℤ) < ((U n ^ 2 * p : ℕ) : ℤ) := by omega
      exact_mod_cast this
    have hsub : U n ^ 2 * p - V n ^ 2 * q = x := by omega
    exact ⟨Nat.isSquarePrime_iff.mpr ⟨p, U n, hp, hU2, mul_comm _ _⟩,
      Nat.isSquarePrime_iff.mpr ⟨q, V n, hq, hV2, mul_comm _ _⟩, hlt, hsub⟩
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hf_inj)
  rintro pair ⟨n, rfl⟩
  exact hmaps n

/-- Infinitely many pairs of consecutive square-prime numbers have gap `1`. -/
theorem infiniteSquarePrimeGaps_one : InfiniteSquarePrimeGaps 1 :=
  @infiniteSquarePrimeGaps_of_distinct_primes 3 2 1 1 1 (by norm_num) (by norm_num) (by decide)
    le_rfl le_rfl (by norm_num)

/-- Infinitely many pairs of square-prime numbers have gap `2`. -/
theorem infiniteSquarePrimeGaps_two : InfiniteSquarePrimeGaps 2 :=
  @infiniteSquarePrimeGaps_of_distinct_primes 5 3 1 1 2 (by norm_num) (by norm_num) (by decide)
    le_rfl le_rfl (by norm_num)

/-- Scaling an infinite gap family by `d ^ 2` (`0 < d`) yields an infinite gap family at
`d ^ 2 * x`. -/
theorem infiniteSquarePrimeGaps_sq_mul {x d : ℕ} (hx : InfiniteSquarePrimeGaps x) (hd : 0 < d) :
    InfiniteSquarePrimeGaps (d ^ 2 * x) := by
  let f : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 * d ^ 2, p.2 * d ^ 2)
  have hd2 : 0 < d ^ 2 := pow_pos hd 2
  have hf_inj : Function.Injective f := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab
    simp only [f, Prod.mk.injEq] at hab
    exact Prod.ext (Nat.mul_right_cancel hd2 hab.1) (Nat.mul_right_cancel hd2 hab.2)
  have himg := hx.image (hf_inj.injOn)
  refine himg.mono ?_
  rintro _ ⟨⟨a, b⟩, ⟨ha, hb, hba, hdiff⟩, rfl⟩
  refine ⟨isSquarePrime_mul_sq ha hd, isSquarePrime_mul_sq hb hd,
    Nat.mul_lt_mul_of_pos_right hba hd2, ?_⟩
  simp only [f]
  rw [← Nat.mul_sub_right_distrib, hdiff, mul_comm]

/-- Every power of two `2 ^ k` is an infinite square-prime gap. -/
theorem infiniteSquarePrimeGaps_two_pow (k : ℕ) : InfiniteSquarePrimeGaps (2 ^ k) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hm : 2 ^ (2 * m) = (2 ^ m) ^ 2 * 1 := by ring
    rw [hm]
    exact infiniteSquarePrimeGaps_sq_mul infiniteSquarePrimeGaps_one (by positivity)
  · have hm : 2 ^ (2 * m + 1) = (2 ^ m) ^ 2 * 2 := by ring
    rw [hm]
    exact infiniteSquarePrimeGaps_sq_mul infiniteSquarePrimeGaps_two (by positivity)

/-! ### 3. Eastern Edge, Two-Column Bordering, and Alternating Left-Edge Ones -/

/-- The eastern (rightmost) edge entry at row `j` of the prefix of length `m` of `u`, given by
`d_{m - 1 - j}^{(j)}(u)`. -/
def eastEdge (u : ℕ → ℕ) (m j : ℕ) : ℕ :=
  PaperLib.Nat.absDiffEntry u j (m - 1 - j)

/-- Definitional unfolding of `PaperLib.ProthGilbreath.eastEdge`. -/
theorem eastEdge_def (u : ℕ → ℕ) (m j : ℕ) :
    eastEdge u m j = PaperLib.Nat.absDiffEntry u j (m - 1 - j) := by rfl

/-- Row `0` of the eastern edge at length `m` is `u (m - 1)`. -/
@[simp, grind =]
theorem eastEdge_zero (u : ℕ → ℕ) (m : ℕ) : eastEdge u m 0 = u (m - 1) := by
  rw [eastEdge_def, Nat.sub_zero, PaperLib.Nat.absDiffEntry_zero]

/-- At row `m` of the prefix of length `m + 1`, the eastern edge coincides with the left edge. -/
@[simp, grind =]
theorem eastEdge_succ_self (u : ℕ → ℕ) (m : ℕ) :
    eastEdge u (m + 1) m = PaperLib.Nat.absDiffLeftEdge u m := by
  rw [eastEdge_def, Nat.add_sub_cancel, Nat.sub_self, PaperLib.Nat.absDiffLeftEdge_def]

/-- For `j < m`, the eastern-edge entry `eastEdge u m j` depends only on `u 0, ..., u (m - 1)`. -/
theorem eastEdge_eq_of_eqOn {u v : ℕ → ℕ} {m j : ℕ} (hj : j < m)
    (h : ∀ r, r < m → u r = v r) : eastEdge u m j = eastEdge v m j := by
  rw [eastEdge_def, eastEdge_def]
  exact PaperLib.Nat.absDiffEntry_eq_of_eqOn fun r _ hr₂ ↦ h r (by omega)

/-- Appending one column shifts the eastern edge via adjacent absolute differences: for `j < m`,
`eastEdge u (m + 1) (j + 1) = |eastEdge u (m + 1) j - eastEdge u m j|`. -/
theorem eastEdge_append_succ (u : ℕ → ℕ) {m j : ℕ} (hj : j < m) :
    eastEdge u (m + 1) (j + 1) = Nat.dist (eastEdge u (m + 1) j) (eastEdge u m j) := by
  rw [eastEdge_def, eastEdge_def, eastEdge_def]
  have h1 : m + 1 - 1 - (j + 1) = m - 1 - j := by omega
  have h2 : m - 1 - j + 1 = m + 1 - 1 - j := by omega
  rw [h1, PaperLib.Nat.absDiffEntry_succ, h2]

private theorem eastEdge_append_one_eq_sub {u : ℕ → ℕ} {m : ℕ}
    (hsum : (∑ i ∈ Finset.range m, eastEdge u m i) ≤ u m) :
    ∀ j, j ≤ m → eastEdge u (m + 1) j = u m - ∑ i ∈ Finset.range j, eastEdge u m i := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hjm : j < m := by omega
    rw [eastEdge_append_succ u hjm, ih hjm.le, Finset.sum_range_succ]
    have hle : (∑ i ∈ Finset.range j, eastEdge u m i) + eastEdge u m j ≤ u m := by
      calc (∑ i ∈ Finset.range j, eastEdge u m i) + eastEdge u m j
          = ∑ i ∈ Finset.range (j + 1), eastEdge u m i := (Finset.sum_range_succ _ j).symm
        _ ≤ ∑ i ∈ Finset.range m, eastEdge u m i :=
            Finset.sum_le_sum_of_subset (Finset.range_mono hj)
        _ ≤ u m := hsum
    have hsub : eastEdge u m j ≤ u m - ∑ i ∈ Finset.range j, eastEdge u m i := by omega
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hsub]
    omega

/-- Two-column bordering: if `u (m + 1) = u m + Δ` and `u m ≥ 2 * ∑_{i < m} eastEdge u m i + Δ`,
then the odd eastern-edge entries at length `m + 2` start at `Δ` and satisfy the alternating
recurrence `e''_{2r + 3} = |e''_{2r + 1} - e_{2r + 1}|` for `2r + 1 < m`. -/
theorem borderTwoStep {u : ℕ → ℕ} {m Δ : ℕ}
    (hdiff : u (m + 1) = u m + Δ)
    (hlarge : 2 * (∑ i ∈ Finset.range m, eastEdge u m i) + Δ ≤ u m) :
    eastEdge u (m + 2) 1 = Δ ∧
      ∀ r, 2 * r + 1 < m →
        eastEdge u (m + 2) (2 * r + 3) =
          Nat.dist (eastEdge u (m + 2) (2 * r + 1)) (eastEdge u m (2 * r + 1)) := by
  let S : ℕ → ℕ := fun j ↦ ∑ i ∈ Finset.range j, eastEdge u m i
  have hS_le : ∀ j, j ≤ m → S j ≤ S m := fun j hj ↦
    Finset.sum_le_sum_of_subset (Finset.range_mono hj)
  have hsum : S m ≤ u m := by
    dsimp only [S]
    omega
  have he1 : ∀ j, j ≤ m → eastEdge u (m + 1) j = u m - S j :=
    eastEdge_append_one_eq_sub hsum
  let c : ℕ → ℕ := Nat.rec Δ fun r cur ↦ Nat.dist cur (eastEdge u m (2 * r + 1))
  have hc_zero : c 0 = Δ := rfl
  have hc_succ : ∀ r, c (r + 1) = Nat.dist (c r) (eastEdge u m (2 * r + 1)) := fun _ ↦ rfl
  have hc_bound : ∀ r, c r ≤ Δ + S (2 * r) := by
    intro r
    induction r with
    | zero =>
      rw [hc_zero]
      omega
    | succ r ih =>
      have hdist : c (r + 1) ≤ c r + eastEdge u m (2 * r + 1) := by
        rw [hc_succ]
        unfold Nat.dist
        omega
      have hS2 : S (2 * (r + 1)) = S (2 * r) + eastEdge u m (2 * r) + eastEdge u m (2 * r + 1) := by
        change ∑ i ∈ Finset.range (2 * r + 2), eastEdge u m i = _
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
      omega
  have he2_base : eastEdge u (m + 2) 1 = Δ := by
    rw [eastEdge_append_succ u (by omega : 0 < m + 1), eastEdge_zero, eastEdge_zero,
      Nat.add_sub_cancel, Nat.add_sub_cancel, hdiff]
    unfold Nat.dist
    omega
  have hclaim : ∀ r,
      (2 * r ≤ m → eastEdge u (m + 2) (2 * r + 1) = c r) ∧
      (2 * r + 1 ≤ m → eastEdge u (m + 2) (2 * r + 2) = u m - S (2 * r + 1) - c r) := by
    intro r
    induction r with
    | zero =>
      refine ⟨fun _ ↦ he2_base.trans hc_zero.symm, fun hm1 ↦ ?_⟩
      rw [eastEdge_append_succ u (by omega : 1 < m + 1), he2_base, hc_zero, he1 1 hm1]
      have hbd : Δ ≤ u m - S 1 := by
        have := hS_le 1 hm1
        dsimp only [S] at *
        omega
      rw [Nat.dist_eq_sub_of_le hbd]
    | succ r ih =>
      have hodd : 2 * (r + 1) ≤ m → eastEdge u (m + 2) (2 * (r + 1) + 1) = c (r + 1) := by
        intro hm2
        have hprev := ih.2 (by omega)
        have he_prev := he1 (2 * r + 2) hm2
        rw [show 2 * (r + 1) + 1 = (2 * r + 2) + 1 by omega,
          eastEdge_append_succ u (by omega : 2 * r + 2 < m + 1), hprev, he_prev]
        have hS_step : S (2 * r + 2) = S (2 * r + 1) + eastEdge u m (2 * r + 1) := by
          change ∑ i ∈ Finset.range (2 * r + 1 + 1), eastEdge u m i = _
          rw [Finset.sum_range_succ]
        have hbd1 : S (2 * r + 1) + c r ≤ u m := by
          have := hc_bound r
          have := hS_le (2 * r) (by omega)
          have := hS_le (2 * r + 1) (by omega)
          dsimp only [S] at *
          omega
        have hbd2 : S (2 * r + 1) + eastEdge u m (2 * r + 1) ≤ u m := by
          rw [← hS_step]
          exact (hS_le (2 * r + 2) hm2).trans hsum
        rw [hc_succ, hS_step]
        unfold Nat.dist
        omega
      refine ⟨hodd, fun hm3 ↦ ?_⟩
      have hprev_odd := hodd (by omega)
      have he_cur := he1 (2 * (r + 1) + 1) hm3
      rw [show 2 * (r + 1) + 2 = (2 * (r + 1) + 1) + 1 by omega,
        eastEdge_append_succ u (by omega : 2 * (r + 1) + 1 < m + 1), hprev_odd, he_cur]
      have hbd : c (r + 1) ≤ u m - S (2 * (r + 1) + 1) := by
        have := hc_bound (r + 1)
        have := hS_le (2 * (r + 1)) (by omega)
        have := hS_le (2 * (r + 1) + 1) hm3
        dsimp only [S] at *
        omega
      rw [Nat.dist_eq_sub_of_le hbd]
  refine ⟨he2_base, fun r hr ↦ ?_⟩
  rw [show 2 * r + 3 = 2 * (r + 1) + 1 by omega, (hclaim (r + 1)).1 (by omega),
    (hclaim r).1 (by omega), hc_succ]

/-- Two-column bordering relative to a reference prefix `u`: if `v` agrees with `u` below `m`,
satisfies `v (m + 1) = v m + Δ`, and `v m ≥ 2 * ∑_{i < m} eastEdge u m i + Δ`, then `v`
preserves all earlier left-edge entries `j < m` and satisfies the odd eastern-edge recurrence
at length `m + 2` relative to `eastEdge u m`. -/
theorem borderTwoStep_of_eqOn {u v : ℕ → ℕ} {m Δ : ℕ}
    (huv : ∀ r, r < m → v r = u r)
    (hdiff : v (m + 1) = v m + Δ)
    (hlarge : 2 * (∑ i ∈ Finset.range m, eastEdge u m i) + Δ ≤ v m) :
    (∀ j, j < m → PaperLib.Nat.absDiffLeftEdge v j = PaperLib.Nat.absDiffLeftEdge u j) ∧
      eastEdge v (m + 2) 1 = Δ ∧
      ∀ r, 2 * r + 1 < m →
        eastEdge v (m + 2) (2 * r + 3) =
          Nat.dist (eastEdge v (m + 2) (2 * r + 1)) (eastEdge u m (2 * r + 1)) := by
  have hsum_eq : ∑ i ∈ Finset.range m, eastEdge v m i = ∑ i ∈ Finset.range m, eastEdge u m i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact eastEdge_eq_of_eqOn (Finset.mem_range.mp hi) huv
  have hlarge_v : 2 * (∑ i ∈ Finset.range m, eastEdge v m i) + Δ ≤ v m := by
    rwa [hsum_eq]
  obtain ⟨h1, hstep⟩ := borderTwoStep hdiff hlarge_v
  refine ⟨fun j hj ↦ ?_, h1, fun r hr ↦ ?_⟩
  · rw [PaperLib.Nat.absDiffLeftEdge_def, PaperLib.Nat.absDiffLeftEdge_def]
    exact PaperLib.Nat.absDiffEntry_eq_of_eqOn fun r _ hr₂ ↦ huv r (by omega)
  · rw [hstep r hr, eastEdge_eq_of_eqOn hr huv]

/-- There exists a strictly increasing sequence `A : ℕ → ℕ` of square-prime numbers whose
iterated absolute-difference triangle has `1` at every odd row on the left edge. -/
theorem exists_strictMono_squarePrime_absDiffLeftEdge_odd_eq_one :
    ∃ A : ℕ → ℕ, StrictMono A ∧ (∀ n, Nat.IsSquarePrime (A n)) ∧
      (∀ k, PaperLib.Nat.absDiffLeftEdge A (2 * k + 1) = 1) := by
  let P : ℕ → (ℕ → ℕ) → Prop := fun k u ↦
    (∀ n, n < 2 * (k + 1) → Nat.IsSquarePrime (u n)) ∧
    (∀ i j, i < j → j < 2 * (k + 1) → u i < u j) ∧
    (∀ r, r ≤ k → eastEdge u (2 * (k + 1)) (2 * r + 1) = 2 ^ (k - r))
  have hstep : ∀ k (u : ℕ → ℕ), P k u →
      ∃ v : ℕ → ℕ, P (k + 1) v ∧ ∀ r, r < 2 * (k + 1) → v r = u r := by
    intro k u ⟨hsp, hmono, heast⟩
    let m : ℕ := 2 * (k + 1)
    let N : ℕ := max (u (m - 1)) (2 * (∑ i ∈ Finset.range m, eastEdge u m i) + 2 ^ (k + 1))
    obtain ⟨a, b, hNb, hba, ha, hb, hdiff⟩ := (infiniteSquarePrimeGaps_two_pow (k + 1)).exists_gt N
    let v : ℕ → ℕ := fun n ↦ if n < m then u n else if n = m then b else a
    have huv : ∀ r, r < m → v r = u r := fun r hr ↦ by
      dsimp only [v]
      exact ite_eq_left hr
    have hvm : v m = b := by simp [v]
    have hvm1 : v (m + 1) = a := by simp [v]
    have hvdiff : v (m + 1) = v m + 2 ^ (k + 1) := by
      rw [hvm, hvm1]
      omega
    have hvlarge : 2 * (∑ i ∈ Finset.range m, eastEdge u m i) + 2 ^ (k + 1) ≤ v m := by
      rw [hvm]
      have : 2 * (∑ i ∈ Finset.range m, eastEdge u m i) + 2 ^ (k + 1) ≤ N := le_max_right _ _
      omega
    obtain ⟨_, h1, hrec⟩ := borderTwoStep_of_eqOn huv hvdiff hvlarge
    refine ⟨v, ⟨?_, ?_, ?_⟩, huv⟩
    · intro n hn
      by_cases hnm : n < m
      · rw [huv n hnm]
        exact hsp n hnm
      · by_cases hneq : n = m
        · subst hneq
          rwa [hvm]
        · simp only [v, hnm, ↓reduceIte, hneq]
          exact ha
    · intro i j hij hj
      have h_lt_b : ∀ r, r < m → u r < b := by
        intro r hr
        have hle : u r ≤ u (m - 1) := by
          rcases eq_or_lt_of_le (by omega : r ≤ m - 1) with rfl | hrlt
          · rfl
          · exact (hmono r (m - 1) hrlt (by omega)).le
        have hN : u (m - 1) ≤ N := le_max_left _ _
        omega
      by_cases hjm : j < m
      · rw [huv i (by omega), huv j hjm]
        exact hmono i j hij hjm
      · by_cases hjeq : j = m
        · subst hjeq
          rw [huv i hij, hvm]
          exact h_lt_b i hij
        · have hj1 : j = m + 1 := by omega
          subst hj1
          rw [hvm1]
          by_cases him : i < m
          · rw [huv i him]
            exact (h_lt_b i him).trans hba
          · have hieq : i = m := by omega
            subst hieq
            rw [hvm]
            exact hba
    · intro r hr
      have hm_eq : 2 * (k + 1 + 1) = m + 2 := by omega
      rw [hm_eq]
      induction r with
      | zero => simpa using h1
      | succ r ihr =>
        have hrk : r ≤ k := by omega
        have hrlt : 2 * r + 1 < m := by omega
        rw [show 2 * (r + 1) + 1 = 2 * r + 3 by omega, hrec r hrlt, ihr (by omega), heast r hrk]
        have hpow : 2 ^ (k + 1 - r) = 2 * 2 ^ (k - r) := by
          rw [show k + 1 - r = (k - r) + 1 by omega, pow_succ']
        rw [hpow, show k + 1 - (r + 1) = k - r by omega]
        unfold Nat.dist
        omega
  have h0 : P 0 (fun n ↦ if n = 0 then 27 else 28) := by
    refine ⟨?_, ?_, ?_⟩
    · intro n hn
      interval_cases n
      · exact Nat.squarePrime_twins_twentySeven_twentyEight.1
      · exact Nat.squarePrime_twins_twentySeven_twentyEight.2
    · intro i j hij hj
      have hi0 : i = 0 := by omega
      have hj1 : j = 1 := by omega
      subst hi0
      subst hj1
      simp
    · intro r hr
      have hr0 : r = 0 := by omega
      subst hr0
      rw [eastEdge_succ_self, PaperLib.Nat.absDiffLeftEdge_succ, PaperLib.Nat.absDiffEntry_zero,
        PaperLib.Nat.absDiffEntry_zero]
      decide
  let seqP : (k : ℕ) → { u : ℕ → ℕ // P k u } :=
    Nat.rec ⟨_, h0⟩ fun k ih ↦
      ⟨Classical.choose (hstep k ih.val ih.property), (Classical.choose_spec
          (hstep k ih.val ih.property)).1⟩
  have hagree_succ : ∀ k r, r < 2 * (k + 1) → (seqP (k + 1)).val r = (seqP k).val r := fun k r hr ↦
    (Classical.choose_spec (hstep k (seqP k).val (seqP k).property)).2 r hr
  have hagree_add : ∀ k d r, r < 2 * (k + 1) → (seqP (k + d)).val r = (seqP k).val r := by
    intro k d
    induction d with
    | zero => intro _ _; rfl
    | succ d ih =>
      intro r hr
      rw [show k + (d + 1) = (k + d) + 1 by omega, hagree_succ (k + d) r (by omega), ih r hr]
  have hagree : ∀ k₁ k₂ r, k₁ ≤ k₂ → r < 2 * (k₁ + 1) → (seqP k₂).val r = (seqP k₁).val r := by
    intro k₁ k₂ r hk hr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hagree_add k₁ d r hr
  let A : ℕ → ℕ := fun n ↦ (seqP (n / 2)).val n
  have hA_eq : ∀ k n, n < 2 * (k + 1) → A n = (seqP k).val n := by
    intro k n hn
    dsimp only [A]
    exact (hagree (n / 2) k n (by omega) (by omega)).symm
  refine ⟨A, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hA_eq j i (by omega), hA_eq j j (by omega)]
    exact (seqP j).property.2.1 i j hij (by omega)
  · intro n
    exact (seqP (n / 2)).property.1 n (by omega)
  · intro k
    have hleft : PaperLib.Nat.absDiffLeftEdge A (2 * k + 1) =
        PaperLib.Nat.absDiffLeftEdge (seqP k).val (2 * k + 1) := by
      rw [PaperLib.Nat.absDiffLeftEdge_def, PaperLib.Nat.absDiffLeftEdge_def]
      exact PaperLib.Nat.absDiffEntry_eq_of_eqOn fun r _ hr₂ ↦ hA_eq k r (by omega)
    have hsucc : PaperLib.Nat.absDiffLeftEdge (seqP k).val (2 * k + 1) =
        eastEdge (seqP k).val (2 * (k + 1)) (2 * k + 1) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, eastEdge_succ_self]
    rw [hleft, hsucc]
    simpa [Nat.sub_self] using (seqP k).property.2.2 k le_rfl

end PaperLib.ProthGilbreath
