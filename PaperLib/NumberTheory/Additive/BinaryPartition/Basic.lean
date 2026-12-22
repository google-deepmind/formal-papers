module

public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Binary Partitions, Generating Functions, and Mahler Recurrences

This module develops the foundational theory of **binary partitions** of a natural number $n$
— integer partitions `p : n.Partition` all of whose parts are powers of two — and the **binary
partition function** $b(n) = \mathrm{binaryPartition}(n)$, together with its ordinary generating
series $B(X) = \sum_{n=0}^{\infty} b(n) X^n$, the Thue–Morse sign series
$T(X) = \sum_{n=0}^{\infty} \varepsilon_{\mathrm{TM}}(n) X^n$, Mahler's functional equations,
exact recurrences, combinatorial halving/parity equivalences, and parity modulo $2$.

## Main declarations

- `PaperLib.Nat.IsTwoPow`, `PaperLib.Nat.isTwoPow_def`, `PaperLib.Nat.isTwoPow_iff_pow_log`,
  `PaperLib.Nat.instDecidablePredIsTwoPow`: predicate characterizing powers of two $m = 2^k$ with
  logarithmic decidability and `@[simp]` parity/power calculus.
- `PaperLib.Nat.binaryPartitions`, `PaperLib.Nat.binaryPartition`: the finite set of binary
  partitions of $n$ on Mathlib's `Nat.Partition n` and its cardinality $b(n)$, with positivity
  `PaperLib.Nat.binaryPartition_pos` and base values.
- `PaperLib.Nat.binaryPartitionSeries`, `PaperLib.Nat.thueMorseSeries`: ordinary generating series
  $B(X) = \sum b(n) X^n$ over any semiring $R$ and $T(X) = \sum \varepsilon_{\mathrm{TM}}(n) X^n$
  over any ring $R$.
- `PaperLib.Nat.hasProd_one_sub_X_two_pow`, `PaperLib.Nat.coeff_prod_range_one_sub_X_two_pow`,
  `PaperLib.Nat.thueMorseSeries_eq_tprod`, `PaperLib.Nat.hasProd_binaryPartitionSeries`,
  `PaperLib.Nat.tprod_one_sub_X_two_pow_mul_binaryPartitionSeries`,
  `PaperLib.Nat.thueMorseSeries_mul_binaryPartitionSeries`,
  `PaperLib.Nat.binaryPartitionSeries_mul_thueMorseSeries`,
  `PaperLib.Nat.isUnit_binaryPartitionSeries`, `PaperLib.Nat.isUnit_thueMorseSeries`: Euler-type
  infinite product representations and inverse reciprocity $T(X) B(X) = 1$ in
  $R\llbracket X \rrbracket$.
- `PaperLib.Nat.thueMorseSeries_eq_one_sub_X_mul_expand`,
  `PaperLib.Nat.one_sub_X_mul_binaryPartitionSeries`: Mahler functional equations
  $T(X) = (1 - X) T(X^2)$ and $(1 - X) B(X) = B(X^2)$.
- `PaperLib.Nat.binaryPartition_two_mul_add_one`, `PaperLib.Nat.binaryPartition_two_mul_add_two`,
  `PaperLib.Nat.binaryPartition_two_mul`, `PaperLib.Nat.binaryPartition_two_mul_eq_sum`,
  `PaperLib.Nat.binaryPartition_eq_sum_range_div_two`, `PaperLib.Nat.binaryPartition_mono`: Mahler
  recurrences, partial-sum formulas, and monotonicity.
- `PaperLib.Nat.binaryPartitionsOddEquiv`, `PaperLib.Nat.binaryPartitionsHalvingEquiv`,
  `PaperLib.Nat.binaryPartitionsEvenEquiv`: explicit combinatorial parity and halving bijections on
  `PaperLib.Nat.binaryPartitions`.
- `PaperLib.Nat.two_dvd_binaryPartition`, `PaperLib.Nat.even_binaryPartition`,
  `PaperLib.Nat.binaryPartition_mod_two`,
  `PaperLib.Nat.binaryPartitionSeries_eq_one_add_X_of_charP`, and small exact values up to
  `PaperLib.Nat.binaryPartition_sixteen` ($b(16) = 36$).

## References

* Bartosz Sobolewski, Maciej Ulas, *Values of binary partition function represented by a sum of
  three squares*, arXiv:2211.16622 (2022) (source licensed under CC BY 4.0).
-/

public section

open PowerSeries (X)
open scoped PowerSeries PowerSeries.WithPiTopology

namespace PaperLib.Nat

open _root_.Nat

/-! ### Powers of two and binary partitions -/

/-- Predicate holding when a natural number `m` is a power of two (`m = 2 ^ k` for some `k`). -/
def IsTwoPow (m : ℕ) : Prop :=
  ∃ k : ℕ, m = 2 ^ k

/-- Definitional characterization of `Nat.IsTwoPow`. -/
theorem isTwoPow_def (m : ℕ) : IsTwoPow m ↔ ∃ k : ℕ, m = 2 ^ k :=
  Iff.rfl

/-- A natural number `m` is a power of two if and only if `2 ^ Nat.log 2 m = m`. -/
theorem isTwoPow_iff_pow_log (m : ℕ) : IsTwoPow m ↔ 2 ^ Nat.log 2 m = m := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [Nat.log_pow one_lt_two]
  · intro h
    exact ⟨Nat.log 2 m, h.symm⟩

/-- Logarithmic decidability instance for `Nat.IsTwoPow`. -/
instance instDecidablePredIsTwoPow : DecidablePred IsTwoPow :=
  fun m ↦ decidable_of_iff (2 ^ Nat.log 2 m = m) (isTwoPow_iff_pow_log m).symm

/-- Zero is not a power of two. -/
@[simp]
theorem isTwoPow_zero_iff : IsTwoPow 0 ↔ False :=
  ⟨fun ⟨k, hk⟩ ↦ pow_ne_zero k two_ne_zero hk.symm, False.elim⟩

/-- One is a power of two (`1 = 2 ^ 0`). -/
@[simp]
theorem isTwoPow_one : IsTwoPow 1 :=
  ⟨0, rfl⟩

/-- Two is a power of two (`2 = 2 ^ 1`). -/
@[simp]
theorem isTwoPow_two : IsTwoPow 2 :=
  ⟨1, rfl⟩

/-- Every `2 ^ k` is a power of two. -/
@[simp]
theorem isTwoPow_two_pow (k : ℕ) : IsTwoPow (2 ^ k) :=
  ⟨k, rfl⟩

/-- Every power of two is strictly positive. -/
theorem IsTwoPow.pos {m : ℕ} (hm : IsTwoPow m) : 0 < m := by
  obtain ⟨k, rfl⟩ := hm
  exact pow_pos two_pos k

/-- Every power of two is nonzero. -/
theorem IsTwoPow.ne_zero {m : ℕ} (hm : IsTwoPow m) : m ≠ 0 :=
  hm.pos.ne'

/-- Products of powers of two are powers of two. -/
theorem IsTwoPow.mul {m n : ℕ} (hm : IsTwoPow m) (hn : IsTwoPow n) : IsTwoPow (m * n) := by
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := hn
  exact ⟨a + b, (pow_add 2 a b).symm⟩

/-- Doubling preserves the power-of-two property. -/
@[simp, grind =]
theorem isTwoPow_two_mul_iff {m : ℕ} : IsTwoPow (2 * m) ↔ IsTwoPow m := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [pow_zero] at hk
      omega
    | succ k =>
      rw [pow_succ'] at hk
      exact ⟨k, by omega⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, by rw [pow_succ']⟩

/-- Right-multiplication by `2` preserves the power-of-two property. -/
@[simp, grind =]
theorem isTwoPow_mul_two_iff {m : ℕ} : IsTwoPow (m * 2) ↔ IsTwoPow m := by
  rw [mul_comm, isTwoPow_two_mul_iff]

/-- The only odd power of two is `1` (`2 * m + 1` with `m = 0`). -/
@[simp, grind =]
theorem isTwoPow_two_mul_add_one_iff {m : ℕ} : IsTwoPow (2 * m + 1) ↔ m = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [pow_zero] at hk
      omega
    | succ k =>
      rw [pow_succ'] at hk
      omega
  · rintro rfl
    exact isTwoPow_one

/-- Every power of two is either `1` or even. -/
theorem IsTwoPow.eq_one_or_even {m : ℕ} (hm : IsTwoPow m) : m = 1 ∨ Even m := by
  obtain ⟨k, rfl⟩ := hm
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
    rw [pow_succ']
    exact Or.inr ⟨2 ^ k, by omega⟩

/-- Every power of two other than `1` is divisible by `2`. -/
theorem IsTwoPow.two_dvd {m : ℕ} (hm : IsTwoPow m) (hm1 : m ≠ 1) : 2 ∣ m := by
  rcases hm.eq_one_or_even with rfl | hev
  · exact absurd rfl hm1
  · exact even_iff_two_dvd.mp hev

/-- Halving a power of two other than `1` yields a power of two. -/
theorem IsTwoPow.div_two {m : ℕ} (hm : IsTwoPow m) (hm1 : m ≠ 1) : IsTwoPow (m / 2) := by
  obtain ⟨k, hk⟩ := hm.two_dvd hm1
  rw [hk, Nat.mul_div_cancel_left _ two_pos]
  rw [hk] at hm
  exact isTwoPow_two_mul_iff.mp hm

/-- The finite set of **binary partitions** of `n`, consisting of those partitions `p : n.Partition`
whose parts are all powers of two. -/
def binaryPartitions (n : ℕ) : Finset n.Partition :=
  Nat.Partition.restricted n IsTwoPow

/-- Definitional unfolding of `PaperLib.Nat.binaryPartitions`. -/
theorem binaryPartitions_def (n : ℕ) :
    binaryPartitions n = Nat.Partition.restricted n IsTwoPow := by
  rfl

/-- Membership characterization for `PaperLib.Nat.binaryPartitions n`: every part is a power of
two. -/
@[grind =]
theorem mem_binaryPartitions_iff {n : ℕ} {p : n.Partition} :
    p ∈ binaryPartitions n ↔ ∀ i ∈ p.parts, IsTwoPow i := by
  simp [binaryPartitions_def, Nat.Partition.restricted]

/-- The **binary partition function** $b(n)$, counting partitions of `n` into powers of two. -/
def binaryPartition (n : ℕ) : ℕ :=
  (binaryPartitions n).card

/-- Definitional unfolding of `PaperLib.Nat.binaryPartition`. -/
theorem binaryPartition_def (n : ℕ) : binaryPartition n = (binaryPartitions n).card := by
  rfl

/-- The unique partition of `0` is a binary partition. -/
@[simp]
theorem binaryPartitions_zero : binaryPartitions 0 = {default} := by
  ext p
  simp [mem_binaryPartitions_iff, Subsingleton.elim p default]

/-- The unique partition `(1)` of `1` is a binary partition. -/
@[simp]
theorem binaryPartitions_one : binaryPartitions 1 = {Nat.Partition.indiscrete 1} := by
  ext p
  simp [mem_binaryPartitions_iff, Subsingleton.elim p (Nat.Partition.indiscrete 1)]

/-- Base value $b(0) = 1$. -/
@[simp]
theorem binaryPartition_zero : binaryPartition 0 = 1 := by
  simp [binaryPartition_def]

/-- Base value $b(1) = 1$. -/
@[simp]
theorem binaryPartition_one : binaryPartition 1 = 1 := by
  simp [binaryPartition_def]

/-- Every natural number `n` admits at least one binary partition (namely into `n` copies of `1`),
so `0 < binaryPartition n`. -/
theorem binaryPartition_pos (n : ℕ) : 0 < binaryPartition n := by
  rw [binaryPartition_def, Finset.card_pos]
  refine ⟨⟨Multiset.replicate n 1, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [Multiset.eq_of_mem_replicate hi]
    exact Nat.zero_lt_one
  · simp
  · rw [mem_binaryPartitions_iff]
    intro i hi
    rw [Multiset.eq_of_mem_replicate hi]
    exact isTwoPow_one

/-- For every natural number `n`, `binaryPartition n ≠ 0`. -/
theorem binaryPartition_ne_zero (n : ℕ) : binaryPartition n ≠ 0 :=
  (binaryPartition_pos n).ne'

/-! ### Generating functions and Mahler functional equations -/

/-- The ordinary generating series $\sum_{n=0}^{\infty} b(n) X^n \in R\llbracket X \rrbracket$
of the binary partition function over a semiring `R`. -/
noncomputable def binaryPartitionSeries (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ (binaryPartition n : R)

/-- Definitional unfolding of `PaperLib.Nat.binaryPartitionSeries`. -/
theorem binaryPartitionSeries_def (R : Type*) [Semiring R] :
    binaryPartitionSeries R = PowerSeries.mk fun n ↦ (binaryPartition n : R) := by
  rfl

/-- The `n`-th coefficient of `binaryPartitionSeries R` is `(binaryPartition n : R)`. -/
@[simp, grind =]
theorem coeff_binaryPartitionSeries (R : Type*) [Semiring R] (n : ℕ) :
    (binaryPartitionSeries R).coeff n = (binaryPartition n : R) := by
  rw [binaryPartitionSeries_def]
  exact PowerSeries.coeff_mk n _

/-- The constant coefficient of `binaryPartitionSeries R` is `1`. -/
@[simp]
theorem constantCoeff_binaryPartitionSeries (R : Type*) [Semiring R] :
    (binaryPartitionSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_binaryPartitionSeries, binaryPartition_zero,
    Nat.cast_one]

/-- Mapping coefficients along a semiring homomorphism preserves `binaryPartitionSeries`. -/
@[simp]
theorem map_binaryPartitionSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (binaryPartitionSeries R) = binaryPartitionSeries S := by
  ext n
  simp

/-- The generating series $\sum_{n=0}^{\infty} \varepsilon_{\mathrm{TM}}(n) X^n$ of the
`±1`-valued Thue–Morse sign sequence in $R\llbracket X \rrbracket$ over a ring `R`. -/
noncomputable def thueMorseSeries (R : Type*) [Ring R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ (TauCeti.thueMorseSign n : R)

/-- Definitional unfolding of `PaperLib.Nat.thueMorseSeries`. -/
theorem thueMorseSeries_def (R : Type*) [Ring R] :
    thueMorseSeries R = PowerSeries.mk fun n ↦ (TauCeti.thueMorseSign n : R) := by
  rfl

/-- The `n`-th coefficient of `thueMorseSeries R` is `(TauCeti.thueMorseSign n : R)`. -/
@[simp, grind =]
theorem coeff_thueMorseSeries (R : Type*) [Ring R] (n : ℕ) :
    (thueMorseSeries R).coeff n = (TauCeti.thueMorseSign n : R) := by
  rw [thueMorseSeries_def]
  exact PowerSeries.coeff_mk n _

/-- The constant coefficient of `thueMorseSeries R` is `1`. -/
@[simp]
theorem constantCoeff_thueMorseSeries (R : Type*) [Ring R] :
    (thueMorseSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_thueMorseSeries, TauCeti.thueMorseSign_zero,
    Int.cast_one]

/-- Mapping coefficients along a ring homomorphism preserves `thueMorseSeries`. -/
@[simp]
theorem map_thueMorseSeries {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    PowerSeries.map f (thueMorseSeries R) = thueMorseSeries S := by
  ext n
  simp

private lemma coeff_one_sub_X_mul_expand_two_mul {R : Type*} [CommRing R] (F : PowerSeries R)
    (n : ℕ) :
    ((1 - X) * PowerSeries.expand 2 two_ne_zero F).coeff (2 * n) = F.coeff n := by
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero => simp
  | succ k =>
    have hnot : ¬ 2 ∣ (2 * k + 1) := by omega
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ hnot, sub_zero,
      show 2 * k + 1 + 1 = 2 * (k + 1) by omega, PowerSeries.coeff_expand_mul]

private lemma coeff_one_sub_X_mul_expand_two_mul_add_one {R : Type*} [CommRing R]
    (F : PowerSeries R) (n : ℕ) :
    ((1 - X) * PowerSeries.expand 2 two_ne_zero F).coeff (2 * n + 1) = -F.coeff n := by
  have hnot : ¬ 2 ∣ (2 * n + 1) := by omega
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ hnot,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_mul, zero_sub]

/-- Mahler functional equation for the Thue–Morse sign generating series:
`thueMorseSeries R = (1 - X) * PowerSeries.expand 2 two_ne_zero (thueMorseSeries R)`. -/
theorem thueMorseSeries_eq_one_sub_X_mul_expand (R : Type*) [CommRing R] :
    thueMorseSeries R = (1 - X) * PowerSeries.expand 2 two_ne_zero (thueMorseSeries R) := by
  ext m
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · rw [coeff_one_sub_X_mul_expand_two_mul, coeff_thueMorseSeries, coeff_thueMorseSeries,
      TauCeti.thueMorseSign_two_mul]
  · rw [coeff_one_sub_X_mul_expand_two_mul_add_one, coeff_thueMorseSeries, coeff_thueMorseSeries,
      TauCeti.thueMorseSign_two_mul_add_one, Int.cast_neg]

/-- Uniqueness of solutions to the Thue–Morse Mahler functional equation with constant term `1`. -/
theorem eq_thueMorseSeries_of_eq_one_sub_X_mul_expand {R : Type*} [CommRing R]
    {f : PowerSeries R} (hf0 : f.constantCoeff = 1)
    (hf : f = (1 - X) * PowerSeries.expand 2 two_ne_zero f) :
    f = thueMorseSeries R := by
  ext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
    · cases n with
      | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hf0
      | succ k =>
        have hcoeff := congrArg (PowerSeries.coeff (2 * (k + 1))) hf
        rw [coeff_one_sub_X_mul_expand_two_mul] at hcoeff
        rw [hcoeff, ih (k + 1) (by omega), coeff_thueMorseSeries, coeff_thueMorseSeries,
          TauCeti.thueMorseSign_two_mul]
    · have hcoeff := congrArg (PowerSeries.coeff (2 * n + 1)) hf
      rw [coeff_one_sub_X_mul_expand_two_mul_add_one] at hcoeff
      rw [hcoeff, ih n (by omega), coeff_thueMorseSeries, coeff_thueMorseSeries,
        TauCeti.thueMorseSign_two_mul_add_one, Int.cast_neg]

private lemma prod_range_one_sub_X_two_pow_succ (R : Type*) [CommRing R] (N : ℕ) :
    ∏ k ∈ Finset.range (N + 1), (1 - X ^ (2 ^ k) : PowerSeries R) =
      (1 - X) * PowerSeries.expand 2 two_ne_zero
        (∏ k ∈ Finset.range N, (1 - X ^ (2 ^ k) : PowerSeries R)) := by
  rw [Finset.prod_range_succ', pow_zero, pow_one, mul_comm,
    map_prod (PowerSeries.expand 2 two_ne_zero)]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp [pow_succ', pow_mul]

/-- The finite partial product `∏ k ∈ Finset.range N, (1 - X ^ (2 ^ k))` agrees with
`thueMorseSeries R` in all degrees `d < 2 ^ N`. -/
theorem coeff_prod_range_one_sub_X_two_pow {R : Type*} [CommRing R] {N d : ℕ} (hd : d < 2 ^ N) :
    (∏ k ∈ Finset.range N, (1 - X ^ (2 ^ k) : PowerSeries R)).coeff d =
      (thueMorseSeries R).coeff d := by
  induction N generalizing d with
  | zero =>
    obtain rfl : d = 0 := by simpa using hd
    simp
  | succ N ih =>
    rw [prod_range_one_sub_X_two_pow_succ, thueMorseSeries_eq_one_sub_X_mul_expand R]
    rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
    · have hlt : m < 2 ^ N := by rw [pow_succ'] at hd; omega
      rw [coeff_one_sub_X_mul_expand_two_mul, coeff_one_sub_X_mul_expand_two_mul, ih hlt]
    · have hlt : m < 2 ^ N := by rw [pow_succ'] at hd; omega
      rw [coeff_one_sub_X_mul_expand_two_mul_add_one,
        coeff_one_sub_X_mul_expand_two_mul_add_one, ih hlt]

/-- Multipliability of the infinite product `∏_{k ≥ 0} (1 - X ^ (2 ^ k))` in
`PowerSeries.WithPiTopology` over any topological commutative ring `R`. -/
theorem multipliable_one_sub_X_two_pow (R : Type*) [CommRing R] [TopologicalSpace R] :
    Multipliable fun k : ℕ ↦ (1 - X ^ (2 ^ k) : PowerSeries R) := by
  nontriviality R
  simp_rw [sub_eq_add_neg]
  apply PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n ↦ Filter.eventually_atTop.mpr ⟨n, ?_⟩
  intro k hk
  rw [PowerSeries.order_neg, PowerSeries.order_X_pow]
  exact Nat.cast_lt.mpr (hk.trans_lt Nat.lt_two_pow_self)

/-- Euler-type infinite product representation `∏_{k ≥ 0} (1 - X ^ (2 ^ k)) = thueMorseSeries R`
in `PowerSeries.WithPiTopology` over any topological commutative ring `R`. -/
theorem hasProd_one_sub_X_two_pow (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun k : ℕ ↦ (1 - X ^ (2 ^ k) : PowerSeries R)) (thueMorseSeries R) := by
  have hprod := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun k : ℕ ↦ (1 - X ^ (2 ^ k) : PowerSeries R)) (fun n ↦ Finset.range (n + 1))
    fun n k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      have hle : n + 1 ≤ 2 ^ k := hk.trans (Nat.lt_two_pow_self.le)
      have hsub : (1 - X ^ (2 ^ k) : PowerSeries R) - 1 = -X ^ (2 ^ k) := by ring
      rw [hsub]
      exact dvd_neg.mpr (pow_dvd_pow X hle)
  have heq : PowerSeries.mk (fun n ↦ PowerSeries.coeff n
      (∏ k ∈ Finset.range (n + 1), (1 - X ^ (2 ^ k) : PowerSeries R))) = thueMorseSeries R := by
    ext n
    rw [PowerSeries.coeff_mk]
    exact coeff_prod_range_one_sub_X_two_pow (Nat.lt_trans Nat.lt_two_pow_self
      (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self n)))
  rwa [heq] at hprod

/-- Equality form `thueMorseSeries R = ∏' k, (1 - X ^ (2 ^ k))` over any Hausdorff topological
commutative ring `R`. -/
theorem thueMorseSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    thueMorseSeries R = ∏' k : ℕ, (1 - X ^ (2 ^ k)) :=
  (hasProd_one_sub_X_two_pow R).tprod_eq.symm

/-- Infinite product representation
`∏_{k ≥ 0} ∑_{j ≥ 0} X ^ (2 ^ k * j) = binaryPartitionSeries R`
over any Hausdorff topological commutative semiring `R`. -/
theorem hasProd_binaryPartitionSeries (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalSemiring R] :
    HasProd (fun k : ℕ ↦ ∑' j : ℕ, (X : PowerSeries R) ^ (2 ^ k * j))
      (binaryPartitionSeries R) := by
  have hr : HasProd (fun i : ℕ ↦ if IsTwoPow (i + 1) then
        ∑' j : ℕ, (X : PowerSeries R) ^ ((i + 1) * j) else 1)
      (binaryPartitionSeries R) := by
    simpa only [binaryPartitionSeries_def, binaryPartition_def, binaryPartitions_def] using
      Nat.Partition.hasProd_powerSeriesMk_card_restricted R IsTwoPow
  let e : ℕ → ℕ := fun k ↦ 2 ^ k - 1
  have hinj : Function.Injective e := fun a b hab ↦ by
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have hpow : 2 ^ a = 2 ^ b := by
      dsimp [e] at hab
      omega
    exact (Nat.pow_right_injective (by decide : 1 < 2)) hpow
  have hoff : ∀ i : ℕ, i ∉ Set.range e →
      (if IsTwoPow (i + 1) then ∑' j : ℕ, (X : PowerSeries R) ^ ((i + 1) * j) else 1) = 1 := by
    intro i hi
    have hnot : ¬ IsTwoPow (i + 1) := by
      rintro ⟨k, hk⟩
      apply hi
      refine ⟨k, ?_⟩
      dsimp [e]
      omega
    simp [hnot]
  refine ((hinj.hasProd_iff hoff).mpr hr).congr_fun fun k ↦ ?_
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hk : e k + 1 = 2 ^ k := by
    dsimp [e]
    omega
  simp [hk]

/-- Equality form `binaryPartitionSeries R = ∏' k, ∑' j, X ^ (2 ^ k * j)` over any Hausdorff
topological commutative semiring `R`. -/
theorem binaryPartitionSeries_eq_tprod (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalSemiring R] :
    binaryPartitionSeries R = ∏' k : ℕ, ∑' j : ℕ, (X : PowerSeries R) ^ (2 ^ k * j) :=
  (hasProd_binaryPartitionSeries R).tprod_eq.symm

/-- **Thue–Morse / binary partition reciprocity** over `ℤ`:
`thueMorseSeries ℤ * binaryPartitionSeries ℤ = 1`. -/
private theorem thueMorseSeries_mul_binaryPartitionSeries_int :
    thueMorseSeries ℤ * binaryPartitionSeries ℤ = 1 := by
  let topZ : TopologicalSpace ℤ := ⊥
  have discZ : DiscreteTopology ℤ := ⟨rfl⟩
  have hT : HasProd (fun k : ℕ ↦ (1 - X ^ (2 ^ k) : PowerSeries ℤ)) (thueMorseSeries ℤ) :=
    hasProd_one_sub_X_two_pow ℤ
  have hB : HasProd (fun k : ℕ ↦ ∑' j : ℕ, (X : PowerSeries ℤ) ^ (2 ^ k * j))
      (binaryPartitionSeries ℤ) :=
    hasProd_binaryPartitionSeries ℤ
  have hmul := hT.mul hB
  have h1 : (fun k : ℕ ↦ (1 - (X : PowerSeries ℤ) ^ (2 ^ k)) *
      ∑' j : ℕ, (X : PowerSeries ℤ) ^ (2 ^ k * j)) = fun _ ↦ (1 : PowerSeries ℤ) := by
    ext1 k
    simp_rw [pow_mul]
    exact PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero (by simp)
  rw [h1] at hmul
  exact hmul.unique hasProd_one

/-- **Thue–Morse / binary partition reciprocity**: over every commutative ring `R`,
`thueMorseSeries R * binaryPartitionSeries R = 1`. -/
theorem thueMorseSeries_mul_binaryPartitionSeries (R : Type*) [CommRing R] :
    thueMorseSeries R * binaryPartitionSeries R = 1 := by
  have hmap := congrArg (PowerSeries.map (Int.castRingHom R))
    thueMorseSeries_mul_binaryPartitionSeries_int
  simpa using hmap

/-- **Binary partition / Thue–Morse reciprocity (commuted)**: over every commutative ring `R`,
`binaryPartitionSeries R * thueMorseSeries R = 1`. -/
theorem binaryPartitionSeries_mul_thueMorseSeries (R : Type*) [CommRing R] :
    binaryPartitionSeries R * thueMorseSeries R = 1 := by
  rw [mul_comm, thueMorseSeries_mul_binaryPartitionSeries]

/-- Infinite product form of reciprocity: over any Hausdorff topological commutative ring `R`,
`(∏' k, (1 - X ^ (2 ^ k))) * binaryPartitionSeries R = 1`. -/
theorem tprod_one_sub_X_two_pow_mul_binaryPartitionSeries (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (∏' k : ℕ, (1 - X ^ (2 ^ k) : PowerSeries R)) * binaryPartitionSeries R = 1 := by
  rw [← thueMorseSeries_eq_tprod, thueMorseSeries_mul_binaryPartitionSeries]

/-- Over any commutative ring `R`, `binaryPartitionSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_binaryPartitionSeries (R : Type*) [CommRing R] :
    IsUnit (binaryPartitionSeries R) :=
  .of_mul_eq_one_right (thueMorseSeries R) (thueMorseSeries_mul_binaryPartitionSeries R)

/-- Over any commutative ring `R`, `thueMorseSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_thueMorseSeries (R : Type*) [CommRing R] :
    IsUnit (thueMorseSeries R) :=
  .of_mul_eq_one_right (binaryPartitionSeries R) (binaryPartitionSeries_mul_thueMorseSeries R)

/-- Over any commutative ring `R`, the ring inverse of `binaryPartitionSeries R` is
`thueMorseSeries R`. -/
theorem ringInverse_binaryPartitionSeries (R : Type*) [CommRing R] :
    Ring.inverse (binaryPartitionSeries R) = thueMorseSeries R := by
  have hu := isUnit_binaryPartitionSeries R
  calc Ring.inverse (binaryPartitionSeries R)
      = (thueMorseSeries R * binaryPartitionSeries R) * Ring.inverse (binaryPartitionSeries R) := by
          rw [thueMorseSeries_mul_binaryPartitionSeries, one_mul]
    _ = thueMorseSeries R * (binaryPartitionSeries R * Ring.inverse (binaryPartitionSeries R)) :=
          mul_assoc _ _ _
    _ = thueMorseSeries R := by rw [Ring.mul_inverse_cancel _ hu, mul_one]

/-- Over any commutative ring `R`, the ring inverse of `thueMorseSeries R` is
`binaryPartitionSeries R`. -/
theorem ringInverse_thueMorseSeries (R : Type*) [CommRing R] :
    Ring.inverse (thueMorseSeries R) = binaryPartitionSeries R := by
  have hu := isUnit_thueMorseSeries R
  calc Ring.inverse (thueMorseSeries R)
      = (binaryPartitionSeries R * thueMorseSeries R) * Ring.inverse (thueMorseSeries R) := by
          rw [binaryPartitionSeries_mul_thueMorseSeries, one_mul]
    _ = binaryPartitionSeries R * (thueMorseSeries R * Ring.inverse (thueMorseSeries R)) :=
          mul_assoc _ _ _
    _ = binaryPartitionSeries R := by rw [Ring.mul_inverse_cancel _ hu, mul_one]

/-- Over any field `K`, `(binaryPartitionSeries K)⁻¹ = thueMorseSeries K`. -/
theorem inv_binaryPartitionSeries (K : Type*) [Field K] :
    (binaryPartitionSeries K)⁻¹ = thueMorseSeries K :=
  (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr (thueMorseSeries_mul_binaryPartitionSeries K)

/-- Over any field `K`, `(thueMorseSeries K)⁻¹ = binaryPartitionSeries K`. -/
theorem inv_thueMorseSeries (K : Type*) [Field K] :
    (thueMorseSeries K)⁻¹ = binaryPartitionSeries K :=
  (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr (binaryPartitionSeries_mul_thueMorseSeries K)

/-- **Mahler's functional equation** for the binary partition generating series: over any
commutative ring `R`, `(1 - X) * binaryPartitionSeries R` equals
`PowerSeries.expand 2 two_ne_zero (binaryPartitionSeries R)`. -/
theorem one_sub_X_mul_binaryPartitionSeries (R : Type*) [CommRing R] :
    (1 - X) * binaryPartitionSeries R =
      PowerSeries.expand 2 two_ne_zero (binaryPartitionSeries R) := by
  calc (1 - X) * binaryPartitionSeries R
      = (1 - X) * (PowerSeries.expand 2 two_ne_zero (thueMorseSeries R) *
          PowerSeries.expand 2 two_ne_zero (binaryPartitionSeries R)) *
          binaryPartitionSeries R := by
          rw [← map_mul, thueMorseSeries_mul_binaryPartitionSeries, map_one, mul_one]
    _ = ((1 - X) * PowerSeries.expand 2 two_ne_zero (thueMorseSeries R) *
          binaryPartitionSeries R) *
          PowerSeries.expand 2 two_ne_zero (binaryPartitionSeries R) := by ring
    _ = (thueMorseSeries R * binaryPartitionSeries R) *
          PowerSeries.expand 2 two_ne_zero (binaryPartitionSeries R) := by
          rw [← thueMorseSeries_eq_one_sub_X_mul_expand]
    _ = PowerSeries.expand 2 two_ne_zero (binaryPartitionSeries R) := by
          rw [thueMorseSeries_mul_binaryPartitionSeries, one_mul]

/-! ### Recurrences, partial sums, and combinatorial equivalences -/

/-- Odd-argument identity: `binaryPartition (2 * n + 1) = binaryPartition (2 * n)` for all
`n : ℕ`. -/
theorem binaryPartition_two_mul_add_one (n : ℕ) :
    binaryPartition (2 * n + 1) = binaryPartition (2 * n) := by
  have hcoeff := congrArg (PowerSeries.coeff (2 * n + 1))
    (one_sub_X_mul_binaryPartitionSeries ℤ)
  have hnot : ¬ 2 ∣ (2 * n + 1) := by omega
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ hnot, coeff_binaryPartitionSeries,
    coeff_binaryPartitionSeries] at hcoeff
  omega

/-- Even-argument Mahler recurrence (successor form):
`binaryPartition (2 * (n + 1)) = binaryPartition (2 * n + 1) + binaryPartition (n + 1)`. -/
theorem binaryPartition_two_mul_add_two (n : ℕ) :
    binaryPartition (2 * (n + 1)) = binaryPartition (2 * n + 1) + binaryPartition (n + 1) := by
  have hcoeff := congrArg (PowerSeries.coeff (2 * (n + 1)))
    (one_sub_X_mul_binaryPartitionSeries ℤ)
  rw [sub_mul, one_mul, map_sub, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
    PowerSeries.coeff_succ_X_mul, show 2 * n + 1 + 1 = 2 * (n + 1) by omega,
    PowerSeries.coeff_expand_mul, coeff_binaryPartitionSeries, coeff_binaryPartitionSeries,
    coeff_binaryPartitionSeries] at hcoeff
  omega

/-- Even-argument Mahler recurrence in terms of `2 * n`:
`binaryPartition (2 * (n + 1)) = binaryPartition (2 * n) + binaryPartition (n + 1)`. -/
theorem binaryPartition_two_mul_succ (n : ℕ) :
    binaryPartition (2 * (n + 1)) = binaryPartition (2 * n) + binaryPartition (n + 1) := by
  rw [binaryPartition_two_mul_add_two, binaryPartition_two_mul_add_one]

/-- Positive-index even Mahler recurrence: for `0 < n`,
`binaryPartition (2 * n) = binaryPartition (2 * n - 1) + binaryPartition n`. -/
theorem binaryPartition_two_mul {n : ℕ} (hn : 0 < n) :
    binaryPartition (2 * n) = binaryPartition (2 * n - 1) + binaryPartition n := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ k =>
    have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hsub]
    exact binaryPartition_two_mul_add_two k

/-- Partial-sum recurrence at even arguments:
`binaryPartition (2 * n) = ∑ k ∈ Finset.range (n + 1), binaryPartition k`. -/
theorem binaryPartition_two_mul_eq_sum (n : ℕ) :
    binaryPartition (2 * n) = ∑ k ∈ Finset.range (n + 1), binaryPartition k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ _ (n + 1), ← ih, binaryPartition_two_mul_succ]

/-- Partial-sum recurrence at odd arguments:
`binaryPartition (2 * n + 1) = ∑ k ∈ Finset.range (n + 1), binaryPartition k`. -/
theorem binaryPartition_two_mul_add_one_eq_sum (n : ℕ) :
    binaryPartition (2 * n + 1) = ∑ k ∈ Finset.range (n + 1), binaryPartition k := by
  rw [binaryPartition_two_mul_add_one, binaryPartition_two_mul_eq_sum]

/-- Unified partial-sum recurrence:
`binaryPartition n = ∑ k ∈ Finset.range (n / 2 + 1), binaryPartition k`. -/
theorem binaryPartition_eq_sum_range_div_two (n : ℕ) :
    binaryPartition n = ∑ k ∈ Finset.range (n / 2 + 1), binaryPartition k := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simpa [Nat.mul_div_right _ two_pos] using binaryPartition_two_mul_eq_sum m
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    simpa [hdiv] using binaryPartition_two_mul_add_one_eq_sum m

/-- One-step monotonicity of `Nat.binaryPartition`. -/
theorem binaryPartition_le_binaryPartition_succ (n : ℕ) :
    binaryPartition n ≤ binaryPartition (n + 1) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [binaryPartition_two_mul_add_one]
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, binaryPartition_two_mul_add_two]
    exact Nat.le_add_right _ _

/-- `Nat.binaryPartition` is monotone on `ℕ`. -/
theorem binaryPartition_mono : Monotone binaryPartition :=
  monotone_nat_of_le_succ binaryPartition_le_binaryPartition_succ

private lemma even_sum_of_forall_even {s : Multiset ℕ} (hs : ∀ i ∈ s, Even i) : Even s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact (hs a (Multiset.mem_cons_self a s)).add
      (ih fun i hi ↦ hs i (Multiset.mem_cons_of_mem hi))

/-- Every binary partition of an odd integer `2 * n + 1` contains at least one part equal to `1`. -/
theorem one_mem_of_mem_binaryPartitions_odd {n : ℕ} {p : (2 * n + 1).Partition}
    (hp : p ∈ binaryPartitions (2 * n + 1)) : 1 ∈ p.parts := by
  by_contra h1
  have hev : ∀ i ∈ p.parts, Even i := fun i hi ↦ by
    have hpow : IsTwoPow i := (mem_binaryPartitions_iff.mp hp) i hi
    rcases hpow.eq_one_or_even with rfl | heven
    · exact absurd hi h1
    · exact heven
  have hsum : Even (2 * n + 1) := p.parts_sum ▸ even_sum_of_forall_even hev
  exact (Nat.not_even_two_mul_add_one n) hsum

/-- Combinatorial parity bijection between binary partitions of `2 * n + 1` and binary partitions of
`2 * n`, removing/inserting a part equal to `1`. -/
def binaryPartitionsOddEquiv (n : ℕ) :
    ↥(binaryPartitions (2 * n + 1)) ≃ ↥(binaryPartitions (2 * n)) where
  toFun p :=
    ⟨⟨p.val.parts.erase 1, fun hi ↦ p.val.parts_pos (Multiset.erase_subset 1 _ hi), by
      have hsum := congrArg Multiset.sum
        (Multiset.cons_erase (one_mem_of_mem_binaryPartitions_odd p.property))
      rw [Multiset.sum_cons, p.val.parts_sum] at hsum; omega⟩,
      mem_binaryPartitions_iff.mpr fun i hi ↦
        (mem_binaryPartitions_iff.mp p.property) i (Multiset.erase_subset 1 _ hi)⟩
  invFun q :=
    ⟨⟨1 ::ₘ q.val.parts,
      fun hi ↦ (Multiset.mem_cons.mp hi).elim (fun h ↦ h ▸ Nat.zero_lt_one) q.val.parts_pos,
      by rw [Multiset.sum_cons, q.val.parts_sum]; omega⟩,
      mem_binaryPartitions_iff.mpr fun i hi ↦
        (Multiset.mem_cons.mp hi).elim (fun h ↦ h ▸ isTwoPow_one)
          ((mem_binaryPartitions_iff.mp q.property) i)⟩
  left_inv p := Subtype.ext <| Nat.Partition.ext <|
    Multiset.cons_erase (one_mem_of_mem_binaryPartitions_odd p.property)
  right_inv q := Subtype.ext <| Nat.Partition.ext <| Multiset.erase_cons_head 1 q.val.parts

/-- Part-multiset formula for the forward map of `PaperLib.Nat.binaryPartitionsOddEquiv`. -/
@[simp]
theorem binaryPartitionsOddEquiv_apply_parts (n : ℕ) (p : ↥(binaryPartitions (2 * n + 1))) :
    (binaryPartitionsOddEquiv n p).val.parts = p.val.parts.erase 1 := by
  rfl

/-- Part-multiset formula for the inverse map of `PaperLib.Nat.binaryPartitionsOddEquiv`. -/
@[simp]
theorem binaryPartitionsOddEquiv_symm_apply_parts (n : ℕ) (q : ↥(binaryPartitions (2 * n))) :
    ((binaryPartitionsOddEquiv n).symm q).val.parts = 1 ::ₘ q.val.parts := by
  rfl

/-- Combinatorial halving bijection between binary partitions of `2 * n` having no part equal to `1`
and all binary partitions of `n`, halving/doubling every part. -/
def binaryPartitionsHalvingEquiv (n : ℕ) :
    {p : (2 * n).Partition // p ∈ binaryPartitions (2 * n) ∧ 1 ∉ p.parts} ≃
      ↥(binaryPartitions n) where
  toFun p :=
    have hdvd : ∀ i ∈ p.val.parts, 2 ∣ i := fun i hi ↦
      ((mem_binaryPartitions_iff.mp p.property.1) i hi).two_dvd fun h1 ↦ p.property.2 (h1 ▸ hi)
    have hmap_back : (p.val.parts.map (· / 2)).map (2 * ·) = p.val.parts := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id p.val.parts]
      refine Multiset.map_congr rfl fun i hi ↦ ?_
      obtain ⟨k, rfl⟩ := hdvd i hi
      dsimp; omega
    have hsum : (p.val.parts.map (· / 2)).sum = n := by
      have h1 : ((p.val.parts.map (· / 2)).map (2 * ·)).sum =
          2 * (p.val.parts.map (· / 2)).sum := by
        rw [Multiset.sum_map_mul_left, Multiset.map_id']
      rw [hmap_back, p.val.parts_sum] at h1
      omega
    ⟨⟨p.val.parts.map (· / 2),
      fun hj ↦ by
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hj
        obtain ⟨k, rfl⟩ := hdvd i hi
        have hpos : 0 < 2 * k := p.val.parts_pos hi
        omega,
      hsum⟩,
      mem_binaryPartitions_iff.mpr fun j hj ↦ by
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hj
        exact ((mem_binaryPartitions_iff.mp p.property.1) i hi).div_two fun h1 ↦
          p.property.2 (h1 ▸ hi)⟩
  invFun q :=
    ⟨⟨q.val.parts.map (2 * ·),
      fun hi ↦ by
        obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hi
        exact Nat.mul_pos two_pos (q.val.parts_pos hj),
      by rw [Multiset.sum_map_mul_left, Multiset.map_id', q.val.parts_sum]⟩,
      ⟨mem_binaryPartitions_iff.mpr fun i hi ↦ by
        obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hi
        exact isTwoPow_two_mul_iff.mpr ((mem_binaryPartitions_iff.mp q.property) j hj),
      fun h1 ↦ by obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp h1; omega⟩⟩
  left_inv p := by
    apply Subtype.ext; apply Nat.Partition.ext
    have hdvd : ∀ i ∈ p.val.parts, 2 ∣ i := fun i hi ↦
      ((mem_binaryPartitions_iff.mp p.property.1) i hi).two_dvd fun h1 ↦ p.property.2 (h1 ▸ hi)
    dsimp; rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id p.val.parts]
    refine Multiset.map_congr rfl fun i hi ↦ ?_
    obtain ⟨k, rfl⟩ := hdvd i hi
    dsimp; omega
  right_inv q := by
    apply Subtype.ext; apply Nat.Partition.ext
    dsimp; rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id q.val.parts]
    exact Multiset.map_congr rfl fun j _ ↦ by dsimp; omega

/-- Part-multiset formula for the forward map of `PaperLib.Nat.binaryPartitionsHalvingEquiv`. -/
@[simp]
theorem binaryPartitionsHalvingEquiv_apply_parts (n : ℕ)
    (p : {p : (2 * n).Partition // p ∈ binaryPartitions (2 * n) ∧ 1 ∉ p.parts}) :
    (binaryPartitionsHalvingEquiv n p).val.parts = p.val.parts.map (· / 2) := by
  rfl

/-- Part-multiset formula for the inverse map of `PaperLib.Nat.binaryPartitionsHalvingEquiv`. -/
@[simp]
theorem binaryPartitionsHalvingEquiv_symm_apply_parts (n : ℕ) (q : ↥(binaryPartitions n)) :
    ((binaryPartitionsHalvingEquiv n).symm q).val.parts = q.val.parts.map (2 * ·) := by
  rfl

/-- Combinatorial splitting bijection decomposing `binaryPartitions (2 * (n + 1))` into partitions
containing `1` (mapped to `binaryPartitions (2 * n + 1)`) and partitions omitting `1` (mapped to
`binaryPartitions (n + 1)`). -/
def binaryPartitionsEvenEquiv (n : ℕ) :
    ↥(binaryPartitions (2 * (n + 1))) ≃
      ↥(binaryPartitions (2 * n + 1)) ⊕ ↥(binaryPartitions (n + 1)) where
  toFun p :=
    if h1 : 1 ∈ p.val.parts then
      Sum.inl ⟨⟨p.val.parts.erase 1, fun hi ↦ p.val.parts_pos (Multiset.erase_subset 1 _ hi), by
        have hsum := congrArg Multiset.sum (Multiset.cons_erase h1)
        rw [Multiset.sum_cons, p.val.parts_sum] at hsum; omega⟩,
        mem_binaryPartitions_iff.mpr fun i hi ↦
          (mem_binaryPartitions_iff.mp p.property) i (Multiset.erase_subset 1 _ hi)⟩
    else
      Sum.inr (binaryPartitionsHalvingEquiv (n + 1) ⟨p.val, p.property, h1⟩)
  invFun
    | Sum.inl q =>
      ⟨⟨1 ::ₘ q.val.parts,
        fun hi ↦ (Multiset.mem_cons.mp hi).elim (fun h ↦ h ▸ Nat.zero_lt_one) q.val.parts_pos,
        by rw [Multiset.sum_cons, q.val.parts_sum]; omega⟩,
        mem_binaryPartitions_iff.mpr fun i hi ↦
          (Multiset.mem_cons.mp hi).elim (fun h ↦ h ▸ isTwoPow_one)
            ((mem_binaryPartitions_iff.mp q.property) i)⟩
    | Sum.inr r =>
      let p := (binaryPartitionsHalvingEquiv (n + 1)).symm r
      ⟨p.val, p.property.1⟩
  left_inv p := by
    by_cases h1 : 1 ∈ p.val.parts
    · simp only [h1, ↓reduceDIte]
      exact Subtype.ext <| Nat.Partition.ext <| Multiset.cons_erase h1
    · simp only [h1, ↓reduceDIte]
      have hl := congrArg (fun x ↦ x.val)
        ((binaryPartitionsHalvingEquiv (n + 1)).left_inv ⟨p.val, p.property, h1⟩)
      exact Subtype.ext hl
  right_inv
    | Sum.inl q => by
      simp only [Multiset.mem_cons, true_or, ↓reduceDIte]
      exact congrArg Sum.inl <| Subtype.ext <| Nat.Partition.ext <|
        Multiset.erase_cons_head 1 q.val.parts
    | Sum.inr r => by
      have hnot : 1 ∉ ((binaryPartitionsHalvingEquiv (n + 1)).symm r).val.parts :=
        ((binaryPartitionsHalvingEquiv (n + 1)).symm r).property.2
      simp only [hnot, ↓reduceDIte]
      exact congrArg Sum.inr ((binaryPartitionsHalvingEquiv (n + 1)).right_inv r)

/-! ### Parity modulo 2 and concrete small values -/

/-- For every `n ≥ 2`, `binaryPartition n` is divisible by `2`. -/
theorem two_dvd_binaryPartition {n : ℕ} (hn : 2 ≤ n) : 2 ∣ binaryPartition n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases m with _ | _ | k
      · omega
      · rw [show 2 * 1 = 2 * (0 + 1) by rfl, binaryPartition_two_mul_succ]
        simp
      · rw [binaryPartition_two_mul_succ]
        exact dvd_add (ih (2 * (k + 1)) (by omega) (by omega))
          (ih (k + 2) (by omega) (by omega))
    · rw [binaryPartition_two_mul_add_one]
      exact ih (2 * m) (by omega) (by omega)

/-- For every `n ≥ 2`, `binaryPartition n` is even. -/
theorem even_binaryPartition {n : ℕ} (hn : 2 ≤ n) : Even (binaryPartition n) :=
  even_iff_two_dvd.mpr (two_dvd_binaryPartition hn)

/-- Complete residue of `binaryPartition n` modulo `2`: `1` for `n < 2`, and `0` for `n ≥ 2`. -/
theorem binaryPartition_mod_two (n : ℕ) :
    binaryPartition n % 2 = if n < 2 then 1 else 0 := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  · simp [Nat.not_lt.mpr hn, Nat.dvd_iff_mod_eq_zero.mp (two_dvd_binaryPartition hn)]

/-- Over any semiring `R` of characteristic `2`, `binaryPartitionSeries R = 1 + X`. -/
theorem binaryPartitionSeries_eq_one_add_X_of_charP {R : Type*} [Semiring R] [CharP R 2] :
    binaryPartitionSeries R = 1 + X := by
  ext n
  rw [coeff_binaryPartitionSeries, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
  rcases n with _ | _ | k
  · simp
  · simp
  · have hdvd : 2 ∣ binaryPartition (k + 2) := two_dvd_binaryPartition (by omega)
    rw [(CharP.cast_eq_zero_iff R 2 _).mpr hdvd]
    simp

private lemma binaryPartition_even_step {m k a b n₁ n₂ : ℕ} (hm : m = 2 * (k + 1))
    (hn₁ : n₁ = 2 * k) (hn₂ : n₂ = k + 1) (ha : binaryPartition n₁ = a)
    (hb : binaryPartition n₂ = b) : binaryPartition m = a + b := by
  rw [hm, binaryPartition_two_mul_succ, ← hn₁, ← hn₂, ha, hb]

private lemma binaryPartition_odd_step {m k a : ℕ} (hm : m = 2 * k + 1) {n₁ : ℕ}
    (hn₁ : n₁ = 2 * k) (ha : binaryPartition n₁ = a) : binaryPartition m = a := by
  rw [hm, binaryPartition_two_mul_add_one, ← hn₁, ha]

/-- Concrete value $b(2) = 2$. -/
theorem binaryPartition_two : binaryPartition 2 = 2 :=
  binaryPartition_even_step (k := 0) rfl rfl rfl binaryPartition_zero binaryPartition_one

/-- Concrete value $b(3) = 2$. -/
theorem binaryPartition_three : binaryPartition 3 = 2 :=
  binaryPartition_odd_step (k := 1) rfl rfl binaryPartition_two

/-- Concrete value $b(4) = 4$. -/
theorem binaryPartition_four : binaryPartition 4 = 4 :=
  binaryPartition_even_step (k := 1) rfl rfl rfl binaryPartition_two binaryPartition_two

/-- Concrete value $b(5) = 4$. -/
theorem binaryPartition_five : binaryPartition 5 = 4 :=
  binaryPartition_odd_step (k := 2) rfl rfl binaryPartition_four

/-- Concrete value $b(6) = 6$. -/
theorem binaryPartition_six : binaryPartition 6 = 6 :=
  binaryPartition_even_step (k := 2) rfl rfl rfl binaryPartition_four binaryPartition_three

/-- Concrete value $b(7) = 6$. -/
theorem binaryPartition_seven : binaryPartition 7 = 6 :=
  binaryPartition_odd_step (k := 3) rfl rfl binaryPartition_six

/-- Concrete value $b(8) = 10$. -/
theorem binaryPartition_eight : binaryPartition 8 = 10 :=
  binaryPartition_even_step (k := 3) rfl rfl rfl binaryPartition_six binaryPartition_four

/-- Concrete value $b(9) = 10$. -/
theorem binaryPartition_nine : binaryPartition 9 = 10 :=
  binaryPartition_odd_step (k := 4) rfl rfl binaryPartition_eight

/-- Concrete value $b(10) = 14$. -/
theorem binaryPartition_ten : binaryPartition 10 = 14 :=
  binaryPartition_even_step (k := 4) rfl rfl rfl binaryPartition_eight binaryPartition_five

/-- Concrete value $b(11) = 14$. -/
theorem binaryPartition_eleven : binaryPartition 11 = 14 :=
  binaryPartition_odd_step (k := 5) rfl rfl binaryPartition_ten

/-- Concrete value $b(12) = 20$. -/
theorem binaryPartition_twelve : binaryPartition 12 = 20 :=
  binaryPartition_even_step (k := 5) rfl rfl rfl binaryPartition_ten binaryPartition_six

/-- Concrete value $b(13) = 20$. -/
theorem binaryPartition_thirteen : binaryPartition 13 = 20 :=
  binaryPartition_odd_step (k := 6) rfl rfl binaryPartition_twelve

/-- Concrete value $b(14) = 26$. -/
theorem binaryPartition_fourteen : binaryPartition 14 = 26 :=
  binaryPartition_even_step (k := 6) rfl rfl rfl binaryPartition_twelve binaryPartition_seven

/-- Concrete value $b(15) = 26$. -/
theorem binaryPartition_fifteen : binaryPartition 15 = 26 :=
  binaryPartition_odd_step (k := 7) rfl rfl binaryPartition_fourteen

/-- Concrete value $b(16) = 36$. -/
theorem binaryPartition_sixteen : binaryPartition 16 = 36 :=
  binaryPartition_even_step (k := 7) rfl rfl rfl binaryPartition_fourteen binaryPartition_eight

end PaperLib.Nat
