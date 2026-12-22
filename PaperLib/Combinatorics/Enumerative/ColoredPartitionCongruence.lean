module

public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import Mathlib.Data.ZMod.Basic

/-!
# Constant-Weight Colored Partition Series and Elementary Congruences Modulo 3, 5, 7, and 9

This module bridges constant-weight colored partitions (`Combinatorics.ColoredPartition`,
`Combinatorics.weightedPartitionCount`, and `PowerSeries.weightedPartitionSeries` at multiplicity
`fun _ ↦ r`) with powers of `Nat.Partition.partitionSeries`, proves the characteristic-$p$
Frobenius power identity for `PowerSeries.pentagonalSeries`, establishes Ramanujan's congruences
modulo $5$ and $7$ for $p(n)$, and derives congruences modulo $3$ and $9$ for $p_{-3}(n)$.

## Main declarations

- `PowerSeries.weightedPartitionSeries_zero_fun`, `PowerSeries.weightedPartitionSeries_const`,
  `PowerSeries.weightedPartitionSeries_const_mul_pentagonalSeries_pow`:
  constant-weight colored partition series identity $P_{-r, R}(X) = P_R(X)^r$ and pentagonal
  reciprocity $P_{-r, R}(X)\, E_R(X)^r = 1$.
- `Combinatorics.weightedPartitionCount_const_three_one`,
  `Combinatorics.weightedPartitionCount_const_three_two`,
  `Combinatorics.exists_coloredPartition_const_three_two_witness`:
  low-order evaluations $p_{-3}(1) = 3$, $p_{-3}(2) = 9$, and concrete non-vacuity witnesses on
  `Combinatorics.ColoredPartition (fun _ ↦ 3) 2`.
- `PowerSeries.pentagonalSeries_pow_prime_eq_expand`,
  `Nat.Partition.partitionSeries_mul_expand_pentagonalSeries_mod_five`,
  `PowerSeries.dissect_five_four_pentagonalSeries_mul_jacobiCubeSeries`,
  `Nat.Partition.dissect_five_four_partitionSeries_zmod5`,
  `Nat.Partition.card_partition_five_mul_add_four_mod_five`,
  `Nat.Partition.partitionSeries_mul_expand_pentagonalSeries_mod_seven`,
  `PowerSeries.dissect_seven_five_jacobiCubeSeries_sq`,
  `Nat.Partition.dissect_seven_five_partitionSeries_zmod7`,
  `Nat.Partition.card_partition_seven_mul_add_five_mod_seven`:
  characteristic-$p$ Frobenius identity and Ramanujan's congruences modulo $5$ and $7$.
- `PowerSeries.weightedPartitionSeries_const_three_mod_three`,
  `Combinatorics.weightedPartitionCount_const_three_mod_three`,
  `PowerSeries.dissect_three_two_weightedPartitionSeries_three_mod_nine`,
  `Combinatorics.weightedPartitionCount_const_three_mod_nine`:
  congruences for $p_{-3}(n)$ modulo $3$ and $9$.

## References

* James A. Sellers, Roberto Tauraso, *Arithmetic properties of MacMahon-type sums of divisors*,
  arXiv:2411.11404 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Part 1: Constant-Weight Colored Partition Series and Pentagonal Reciprocity -/

namespace PowerSeries

/-- The zero-weight generating series `weightedPartitionSeries R (fun _ ↦ 0)` equals `1`. -/
theorem weightedPartitionSeries_zero_fun (R : Type*) [Semiring R] :
    weightedPartitionSeries R (fun _ ↦ 0) = 1 := by
  ext n
  rw [coeff_weightedPartitionSeries, Combinatorics.weightedPartitionCount_zero_fun, coeff_one]
  split_ifs <;> simp

/-- Over any semiring `R`, the constant-weight `r`-colored partition generating series
`weightedPartitionSeries R (fun _ ↦ r)` equals `Nat.Partition.partitionSeries R ^ r`. -/
theorem weightedPartitionSeries_const (r : ℕ) (R : Type*) [Semiring R] :
    weightedPartitionSeries R (fun _ ↦ r) = Nat.Partition.partitionSeries R ^ r := by
  induction r with
  | zero => exact (weightedPartitionSeries_zero_fun R).trans (pow_zero _).symm
  | succ r ih =>
    ext n
    have hfun : (fun _ : ℕ ↦ r + 1) = fun k ↦ (fun _ ↦ r) k + (fun _ ↦ 1) k := rfl
    rw [coeff_weightedPartitionSeries, hfun, Combinatorics.weightedPartitionCount_add, pow_succ,
      ← ih, coeff_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Nat.cast_mul, coeff_weightedPartitionSeries, Nat.Partition.coeff_partitionSeries,
      Combinatorics.weightedPartitionCount_const_one]

/-- **Generating-series reciprocity for `r`-colored partitions**: over every commutative ring `R`,
`weightedPartitionSeries R (fun _ ↦ r) * pentagonalSeries R ^ r = 1`. -/
theorem weightedPartitionSeries_const_mul_pentagonalSeries_pow (r : ℕ) (R : Type*) [CommRing R] :
    weightedPartitionSeries R (fun _ ↦ r) * pentagonalSeries R ^ r = 1 := by
  rw [weightedPartitionSeries_const, ← mul_pow,
    Nat.Partition.partitionSeries_mul_pentagonalSeries, one_pow]

/-! ### Part 2: Characteristic-$p$ Frobenius Identity for `pentagonalSeries` -/

private theorem charP_powerSeries (R : Type*) [Semiring R] (p : ℕ) [CharP R p] :
    CharP (R⟦X⟧) p where
  cast_eq_zero_iff k := by
    rw [← map_natCast (C (R := R)) k]
    constructor
    · intro hk
      have h0 := congrArg constantCoeff hk
      simpa [CharP.cast_eq_zero_iff R p] using h0
    · intro hk
      rw [← CharP.cast_eq_zero_iff R p] at hk
      simp [hk]

private theorem hasProd_pow_nat {M ι : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M] {f : ι → M} {a : M} (hf : HasProd f a) (k : ℕ) :
    HasProd (fun i ↦ f i ^ k) (a ^ k) := by
  induction k with
  | zero => simp [hasProd_one]
  | succ k ih => simpa [pow_succ] using ih.mul hf

/-- Over `ZMod p` for prime `p`, Euler's pentagonal series satisfies the Frobenius power identity
`pentagonalSeries (ZMod p) ^ p = expand p _ (pentagonalSeries (ZMod p))`. -/
theorem pentagonalSeries_pow_prime_eq_expand (p : ℕ) [Fact p.Prime] :
    pentagonalSeries (ZMod p) ^ p =
      expand p (Fact.out : p.Prime).ne_zero (pentagonalSeries (ZMod p)) := by
  let topZ : TopologicalSpace (ZMod p) := ⊥
  have discZ : DiscreteTopology (ZMod p) := ⟨rfl⟩
  have hchar : CharP ((ZMod p)⟦X⟧) p := charP_powerSeries (ZMod p) p
  have hp_base := WithPiTopology.hasProd_one_sub_X_pow (ZMod p)
  have hpow : HasProd (fun n : ℕ ↦ (1 - (X : (ZMod p)⟦X⟧) ^ (n + 1)) ^ p)
      (pentagonalSeries (ZMod p) ^ p) :=
    hasProd_pow_nat hp_base p
  have hpow_term : (fun n : ℕ ↦ (1 - (X : (ZMod p)⟦X⟧) ^ (n + 1)) ^ p) =
      fun n : ℕ ↦ 1 - (X : (ZMod p)⟦X⟧) ^ (p * (n + 1)) := by
    funext n
    rw [sub_pow_char, one_pow, ← pow_mul, mul_comm (n + 1) p]
  rw [hpow_term] at hpow
  have hexp : HasProd (fun n : ℕ ↦ 1 - (X : (ZMod p)⟦X⟧) ^ (p * (n + 1)))
      (expand p (Fact.out : p.Prime).ne_zero (pentagonalSeries (ZMod p))) := by
    convert hasProd_expand_comp hp_base p (Fact.out : p.Prime).ne_zero using 2 with n
    rw [map_sub, map_one, map_pow, expand_X, ← pow_mul]
  exact hpow.unique hexp

/-- All coefficients at indices `5 * N + 4` in
`pentagonalSeries (ZMod 5) * jacobiCubeSeries (ZMod 5)` vanish. -/
theorem dissect_five_four_pentagonalSeries_mul_jacobiCubeSeries :
    dissect 5 4 (pentagonalSeries (ZMod 5) * jacobiCubeSeries (ZMod 5)) = 0 := by
  have hid : ∀ x y : ZMod 5,
      3 * (x - 1) ^ 2 + (y - 2) ^ 2 = x * (3 * x - 1) + y * (y + 1) - 3 := by decide
  have hquad : ∀ a b : ZMod 5, 3 * a ^ 2 + b ^ 2 = 0 → b = 0 := by decide
  ext N
  rw [coeff_dissect, coeff_mul, map_zero]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  by_cases ha : ab.1 ∈ Set.range pentagonal
  · obtain ⟨k, hk⟩ := ha
    by_cases hb : ∃ m : ℕ, m * (m + 1) / 2 = ab.2
    · obtain ⟨m, hm⟩ := hb
      have h2p := two_mul_natCast_pentagonal k
      have htri : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
      have hsum_nat : pentagonal k + m * (m + 1) / 2 = 5 * N + 4 := by omega
      have hsum_int :
          (k * (3 * k - 1) : ℤ) + ((m * (m + 1) : ℕ) : ℤ) = 2 * ((5 * N + 4 : ℕ) : ℤ) := by
        have hsum_z :
            (pentagonal k : ℤ) + ((m * (m + 1) / 2 : ℕ) : ℤ) =
              ((5 * N + 4 : ℕ) : ℤ) := by exact_mod_cast hsum_nat
        have htri_z : (2 : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) = ((m * (m + 1) : ℕ) : ℤ) := by
          exact_mod_cast htri
        linarith
      have hcast := congrArg (Int.cast : ℤ → ZMod 5) hsum_int
      push_cast at hcast
      have hrhs : (2 * (5 * (N : ZMod 5) + 4) : ZMod 5) = 3 := by
        have h5 : (5 : ZMod 5) = 0 := rfl
        rw [h5, zero_mul, zero_add]
        decide
      rw [hrhs] at hcast
      have hzero : 3 * ((k : ZMod 5) - 1) ^ 2 + ((m : ZMod 5) - 2) ^ 2 = 0 := by
        rw [hid, hcast, sub_self]
      have hm2 : (m : ZMod 5) = 2 := sub_eq_zero.mp (hquad _ _ hzero)
      have h2m1 : (2 * (m : ZMod 5) + 1 : ZMod 5) = 0 := by
        rw [hm2]
        decide
      rw [← hm, coeff_jacobiCubeSeries_tri, h2m1, mul_zero, mul_zero]
    · push Not at hb
      rw [coeff_jacobiCubeSeries_eq_zero (ZMod 5) hb, mul_zero]
  · rw [coeff_pentagonalSeries_eq_zero (ZMod 5) ha, zero_mul]

/-- All coefficients at indices `7 * N + 5` in `jacobiCubeSeries (ZMod 7) ^ 2` vanish. -/
theorem dissect_seven_five_jacobiCubeSeries_sq :
    dissect 7 5 (jacobiCubeSeries (ZMod 7) ^ 2) = 0 := by
  have hsq : ∀ u v : ZMod 7, u ^ 2 + v ^ 2 = 0 → u = 0 := by decide
  ext N
  rw [coeff_dissect, sq, coeff_mul, map_zero]
  refine Finset.sum_eq_zero fun km hkm ↦ ?_
  rw [Finset.mem_antidiagonal] at hkm
  by_cases hk : ∃ k : ℕ, k * (k + 1) / 2 = km.1
  · obtain ⟨k, hkeq⟩ := hk
    by_cases hm : ∃ m : ℕ, m * (m + 1) / 2 = km.2
    · obtain ⟨m, hmeq⟩ := hm
      have htri1 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
      have htri2 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
      have hsum_sq : (2 * k + 1) ^ 2 + (2 * m + 1) ^ 2 = 7 * (8 * N + 6) := by
        have hsum_nat : k * (k + 1) / 2 + m * (m + 1) / 2 = 7 * N + 5 := by omega
        linarith
      have hcast := congrArg (Nat.cast : ℕ → ZMod 7) hsum_sq
      push_cast at hcast
      have h7 : (7 : ZMod 7) = 0 := rfl
      rw [h7, zero_mul] at hcast
      have h2k1 : (2 * (k : ZMod 7) + 1 : ZMod 7) = 0 := hsq _ _ hcast
      rw [← hkeq, coeff_jacobiCubeSeries_tri, h2k1, mul_zero, zero_mul]
    · push Not at hm
      rw [coeff_jacobiCubeSeries_eq_zero (ZMod 7) hm, mul_zero]
  · push Not at hk
    rw [coeff_jacobiCubeSeries_eq_zero (ZMod 7) hk, zero_mul]

end PowerSeries

/-! ### Part 3: Ramanujan's Partition Congruences Modulo 5 and 7 -/

namespace Nat.Partition

/-- Over `ZMod 5`, multiplying `partitionSeries (ZMod 5)` by
`expand 5 _ (pentagonalSeries (ZMod 5))` yields
`pentagonalSeries (ZMod 5) * jacobiCubeSeries (ZMod 5)`. -/
theorem partitionSeries_mul_expand_pentagonalSeries_mod_five :
    partitionSeries (ZMod 5) *
        PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.pentagonalSeries (ZMod 5)) =
      PowerSeries.pentagonalSeries (ZMod 5) * PowerSeries.jacobiCubeSeries (ZMod 5) := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [← PowerSeries.pentagonalSeries_pow_prime_eq_expand 5,
    show PowerSeries.pentagonalSeries (ZMod 5) ^ 5 =
      PowerSeries.pentagonalSeries (ZMod 5) *
        (PowerSeries.pentagonalSeries (ZMod 5) * PowerSeries.pentagonalSeries (ZMod 5) ^ 3)
      by ring,
    ← mul_assoc, partitionSeries_mul_pentagonalSeries, one_mul,
    PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]

/-- The `(5, 4)`-dissection of `partitionSeries (ZMod 5)` vanishes identically. -/
theorem dissect_five_four_partitionSeries_zmod5 :
    PowerSeries.dissect 5 4 (partitionSeries (ZMod 5)) = 0 := by
  have h := congrArg (PowerSeries.dissect 5 4) partitionSeries_mul_expand_pentagonalSeries_mod_five
  rw [PowerSeries.dissect_mul_expand (NeZero.ne 5) (by decide),
    PowerSeries.dissect_five_four_pentagonalSeries_mul_jacobiCubeSeries] at h
  exact (PowerSeries.isUnit_pentagonalSeries (ZMod 5)).mul_left_eq_zero.mp h

/-- **Ramanujan's congruence modulo 5**: `p(5 * N + 4) ≡ 0 [MOD 5]` for every `N : ℕ`. -/
theorem card_partition_five_mul_add_four_mod_five (N : ℕ) :
    Fintype.card (Nat.Partition (5 * N + 4)) ≡ 0 [MOD 5] := by
  rw [Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff, ← coeff_partitionSeries,
    ← PowerSeries.coeff_dissect 5 4, dissect_five_four_partitionSeries_zmod5, map_zero]

/-- Over `ZMod 7`, multiplying `partitionSeries (ZMod 7)` by
`expand 7 _ (pentagonalSeries (ZMod 7))` yields `jacobiCubeSeries (ZMod 7) ^ 2`. -/
theorem partitionSeries_mul_expand_pentagonalSeries_mod_seven :
    partitionSeries (ZMod 7) *
        PowerSeries.expand 7 (NeZero.ne 7) (PowerSeries.pentagonalSeries (ZMod 7)) =
      PowerSeries.jacobiCubeSeries (ZMod 7) ^ 2 := by
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [← PowerSeries.pentagonalSeries_pow_prime_eq_expand 7,
    show PowerSeries.pentagonalSeries (ZMod 7) ^ 7 =
      PowerSeries.pentagonalSeries (ZMod 7) * (PowerSeries.pentagonalSeries (ZMod 7) ^ 3) ^ 2
      by ring,
    ← mul_assoc, partitionSeries_mul_pentagonalSeries, one_mul,
    PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]

/-- The `(7, 5)`-dissection of `partitionSeries (ZMod 7)` vanishes identically. -/
theorem dissect_seven_five_partitionSeries_zmod7 :
    PowerSeries.dissect 7 5 (partitionSeries (ZMod 7)) = 0 := by
  have h := congrArg (PowerSeries.dissect 7 5) partitionSeries_mul_expand_pentagonalSeries_mod_seven
  rw [PowerSeries.dissect_mul_expand (NeZero.ne 7) (by decide),
    PowerSeries.dissect_seven_five_jacobiCubeSeries_sq] at h
  exact (PowerSeries.isUnit_pentagonalSeries (ZMod 7)).mul_left_eq_zero.mp h

/-- **Ramanujan's congruence modulo 7**: `p(7 * N + 5) ≡ 0 [MOD 7]` for every `N : ℕ`. -/
theorem card_partition_seven_mul_add_five_mod_seven (N : ℕ) :
    Fintype.card (Nat.Partition (7 * N + 5)) ≡ 0 [MOD 7] := by
  rw [Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff, ← coeff_partitionSeries,
    ← PowerSeries.coeff_dissect 7 5, dissect_seven_five_partitionSeries_zmod7, map_zero]

end Nat.Partition

/-! ### Part 4: Low-Order Evaluations and Congruences for $p_{-3}(n)$ Modulo 3 and 9 -/

namespace Combinatorics

private theorem weightedPartitionCount_const_succ (r n : ℕ) :
    weightedPartitionCount (fun _ ↦ r + 1) n =
      ∑ x ∈ Finset.antidiagonal n,
        weightedPartitionCount (fun _ ↦ r) x.1 * Fintype.card (Nat.Partition x.2) := by
  have hfun : (fun _ : ℕ ↦ r + 1) = fun k ↦ (fun _ ↦ r) k + (fun _ ↦ 1) k := rfl
  rw [hfun, weightedPartitionCount_add]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [weightedPartitionCount_const_one]

private theorem card_partition_two : Fintype.card (Nat.Partition 2) = 2 := by
  have hsum := Nat.Partition.sum_Icc_pentagonal_card_partition 2
  have hset : (Finset.Icc (-(2 : ℕ) : ℤ) (2 : ℕ)).filter
      (fun k ↦ pentagonal k ≤ 2) = {-1, 0, 1} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hk1, hk2⟩, hp⟩
      rcases show k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 by omega with
        rfl | rfl | rfl | rfl | rfl <;> simp_all [pentagonal_def]
    · rintro (rfl | rfl | rfl) <;> simp [pentagonal_def]
  rw [hset] at hsum
  simp [pentagonal_def] at hsum
  omega

/-- Concrete evaluation `p_{-3}(1) = 3`. -/
theorem weightedPartitionCount_const_three_one :
    weightedPartitionCount (fun _ ↦ 3) 1 = 3 := by
  simp

/-- Concrete evaluation `p_{-3}(2) = 9`. -/
theorem weightedPartitionCount_const_three_two :
    weightedPartitionCount (fun _ ↦ 3) 2 = 9 := by
  have had1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have had2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  simp [weightedPartitionCount_const_succ, weightedPartitionCount_zero_fun, had1, had2,
    card_partition_two]

/-- Non-vacuity witness on canonical `Combinatorics.ColoredPartition (fun _ ↦ 3) 2`: the type
is nontrivial and exhibits both a single-color partition `{(2, 0)}` and a split partition
`{(1, 0), (1, 1)}`. -/
theorem exists_coloredPartition_const_three_two_witness :
    Nontrivial (ColoredPartition (fun _ ↦ 3) 2) ∧
      ∃ p₁ p₂ : ColoredPartition (fun _ ↦ 3) 2,
        p₁ ≠ p₂ ∧ p₁.parts.count (2, 0) = 1 ∧ p₂.parts.count (1, 0) = 1 := by
  let p₁ : ColoredPartition (fun _ ↦ 3) 2 :=
    { parts := {(2, 0)}
      parts_pos hp := by simp only [Multiset.mem_singleton] at hp; rw [hp]; decide
      parts_color hp := by simp only [Multiset.mem_singleton] at hp; rw [hp]; decide
      parts_sum := by simp }
  let p₂ : ColoredPartition (fun _ ↦ 3) 2 :=
    { parts := (1, 0) ::ₘ {(1, 1)}
      parts_pos hp := by
        simp only [Multiset.mem_cons, Multiset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> decide
      parts_color hp := by
        simp only [Multiset.mem_cons, Multiset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> decide
      parts_sum := by simp }
  have hc1 : p₁.parts.count (2, 0) = 1 := by simp [p₁]
  have hc2 : p₂.parts.count (2, 0) = 0 := by simp [p₂]
  have hne : p₁ ≠ p₂ := by
    intro h
    have hc := congrArg (fun p : ColoredPartition (fun _ ↦ 3) 2 ↦ p.parts.count (2, 0)) h
    omega
  have hc2' : p₂.parts.count (1, 0) = 1 := by simp [p₂]
  exact ⟨⟨⟨p₁, p₂, hne⟩⟩, p₁, p₂, hne, hc1, hc2'⟩

end Combinatorics

namespace PowerSeries

/-- Over `ZMod 3`, the `3`-colored partition generating series satisfies
`weightedPartitionSeries (ZMod 3) (fun _ ↦ 3) =
expand 3 _ (Nat.Partition.partitionSeries (ZMod 3))`. -/
theorem weightedPartitionSeries_const_three_mod_three :
    weightedPartitionSeries (ZMod 3) (fun _ ↦ 3) =
      expand 3 (NeZero.ne 3) (Nat.Partition.partitionSeries (ZMod 3)) := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hrec := weightedPartitionSeries_const_mul_pentagonalSeries_pow 3 (ZMod 3)
  rw [pentagonalSeries_pow_prime_eq_expand 3] at hrec
  have hexp : expand 3 (NeZero.ne 3) (Nat.Partition.partitionSeries (ZMod 3)) *
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3)) = 1 := by
    rw [← map_mul, Nat.Partition.partitionSeries_mul_pentagonalSeries, map_one]
  exact (isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 3)).mul_right_cancel
    (hrec.trans hexp.symm)

private lemma tri_mod_three_cases (m : ℕ) :
    m * (m + 1) / 2 % 3 = 0 ∨ (m * (m + 1) / 2 % 3 = 1 ∧ 3 ∣ 2 * m + 1) := by
  have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
  set q := m / 3
  have hm_eq : m = 3 * q + m % 3 := (Nat.div_add_mod m 3).symm
  rcases show m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 by omega with h | h | h
  · have hk : 2 * (m * (m + 1) / 2) = 3 * (q * (3 * q + 1)) := by
      rw [h2, hm_eq, h, add_zero]
      ring
    left
    omega
  · have hk : 2 * (m * (m + 1) / 2) = 3 * (3 * q ^ 2 + 3 * q) + 2 := by
      rw [h2]; conv_lhs => rw [hm_eq, h]
      ring
    right
    exact ⟨by omega, ⟨2 * q + 1, by omega⟩⟩
  · have hk : 2 * (m * (m + 1) / 2) = 3 * ((3 * q + 2) * (q + 1)) := by
      rw [h2, hm_eq, h]
      ring
    left
    omega

private lemma dissect_three_two_jacobiCubeSeries_zmod9 :
    dissect 3 2 (jacobiCubeSeries (ZMod 9)) = 0 := by
  ext n
  rw [coeff_dissect, map_zero]
  refine coeff_jacobiCubeSeries_eq_zero (ZMod 9) fun m hm ↦ ?_
  rcases tri_mod_three_cases m with h0 | ⟨h1, _⟩ <;> omega

private lemma three_dvd_coeff_jacobiCubeSeries_three_mul_add_one (n : ℕ) :
    (3 : ℤ) ∣ coeff (3 * n + 1) (jacobiCubeSeries ℤ) := by
  rw [coeff_jacobiCubeSeries]
  dsimp only
  split_ifs with h
  · set m := (Nat.sqrt (8 * (3 * n + 1) + 1) - 1) / 2
    have hmod : m * (m + 1) / 2 % 3 = 1 := by omega
    have hdvd : 3 ∣ 2 * m + 1 := by
      rcases tri_mod_three_cases m with h0 | ⟨_, hd⟩
      · omega
      · exact hd
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨(-1 : ℤ) ^ m * (t : ℤ), ?_⟩
    have htz : (2 * (m : ℤ) + 1) = 3 * (t : ℤ) := by exact_mod_cast ht
    rw [htz]
    ring
  · exact dvd_zero 3

/-- The `(3, 2)`-dissection of `weightedPartitionSeries (ZMod 9) (fun _ ↦ 3)` vanishes
identically. -/
theorem dissect_three_two_weightedPartitionSeries_three_mod_nine :
    dissect 3 2 (weightedPartitionSeries (ZMod 9) (fun _ ↦ 3)) = 0 := by
  let J := jacobiCubeSeries (ZMod 9)
  let A : (ZMod 9)⟦X⟧ := dissect 3 0 J
  let C : (ZMod 9)⟦X⟧ := mk fun n ↦
    ((coeff (3 * n + 1) (jacobiCubeSeries ℤ) / 3 : ℤ) : ZMod 9)
  have hD1 : dissect 3 1 J = (3 : ZMod 9) • C := by
    ext n
    rw [coeff_dissect, map_smul, smul_eq_mul, coeff_mk, ← Int.cast_ofNat 3, ← Int.cast_mul,
      Int.mul_ediv_cancel' (three_dvd_coeff_jacobiCubeSeries_three_mul_add_one n)]
    simp only [J, coeff_jacobiCubeSeries]
    split_ifs
    · push_cast
      rfl
    · simp
  let E : (ZMod 9)⟦X⟧ := X * expand 3 (NeZero.ne 3) C
  have hJ_split : J = expand 3 (NeZero.ne 3) A + (3 : ZMod 9) • E := by
    have hsum := eq_sum_expand_dissect (NeZero.ne 3) J
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul,
      pow_one] at hsum
    change J = expand 3 (NeZero.ne 3) A + X * expand 3 (NeZero.ne 3) (dissect 3 1 J) +
      X ^ 2 * expand 3 (NeZero.ne 3) (dissect 3 2 J) at hsum
    rw [dissect_three_two_jacobiCubeSeries_zmod9, map_zero, mul_zero, add_zero, hD1,
      expand_smul, mul_smul_comm] at hsum
    exact hsum
  let B : (ZMod 9)⟦X⟧ := invOfUnit A 1
  have hA0 : constantCoeff A = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_dissect, mul_zero, add_zero,
      coeff_zero_eq_constantCoeff, constantCoeff_jacobiCubeSeries]
  have hAB : A * B = 1 := mul_invOfUnit A 1 hA0
  have hE_sq : ((3 : ZMod 9) • E) ^ 2 = 0 := by
    rw [smul_pow]
    have h9 : (3 : ZMod 9) ^ 2 = 0 := by decide
    rw [h9, zero_smul]
  have hJ_mul :
      J * (expand 3 (NeZero.ne 3) A - (3 : ZMod 9) • E) =
        expand 3 (NeZero.ne 3) (A ^ 2) := by
    calc J * (expand 3 (NeZero.ne 3) A - (3 : ZMod 9) • E)
        = (expand 3 (NeZero.ne 3) A) ^ 2 - ((3 : ZMod 9) • E) ^ 2 := by rw [hJ_split]; ring
      _ = expand 3 (NeZero.ne 3) (A ^ 2) := by rw [hE_sq, sub_zero, map_pow]
  have hrec : weightedPartitionSeries (ZMod 9) (fun _ ↦ 3) * J = 1 := by
    simpa [J, pentagonalSeries_cube_eq_jacobiCubeSeries] using
      weightedPartitionSeries_const_mul_pentagonalSeries_pow 3 (ZMod 9)
  have hexp_inv : expand 3 (NeZero.ne 3) (A ^ 2) * expand 3 (NeZero.ne 3) (B ^ 2) = 1 := by
    rw [← map_mul, show A ^ 2 * B ^ 2 = (A * B) ^ 2 by ring, hAB, one_pow, map_one]
  have hcol : weightedPartitionSeries (ZMod 9) (fun _ ↦ 3) =
      (expand 3 (NeZero.ne 3) A - (3 : ZMod 9) • E) * expand 3 (NeZero.ne 3) (B ^ 2) := by
    calc weightedPartitionSeries (ZMod 9) (fun _ ↦ 3)
        = weightedPartitionSeries (ZMod 9) (fun _ ↦ 3) *
            (expand 3 (NeZero.ne 3) (A ^ 2) * expand 3 (NeZero.ne 3) (B ^ 2)) := by
          rw [hexp_inv, mul_one]
      _ = (weightedPartitionSeries (ZMod 9) (fun _ ↦ 3) * J) *
            ((expand 3 (NeZero.ne 3) A - (3 : ZMod 9) • E) * expand 3 (NeZero.ne 3) (B ^ 2)) := by
          rw [← hJ_mul]; ring
      _ = (expand 3 (NeZero.ne 3) A - (3 : ZMod 9) • E) * expand 3 (NeZero.ne 3) (B ^ 2) := by
          rw [hrec, one_mul]
  have hdis_E : dissect 3 2 E = 0 := by
    ext n
    rw [coeff_dissect, map_zero]
    dsimp only [E]
    rw [← pow_one (X : (ZMod 9)⟦X⟧), coeff_X_pow_mul']
    simp only [show 1 ≤ 3 * n + 2 by omega, ↓reduceIte,
      show 3 * n + 2 - 1 = 3 * n + 1 by omega]
    exact coeff_expand_of_not_dvd 3 (NeZero.ne 3) C (by omega)
  rw [hcol, dissect_mul_expand (NeZero.ne 3) (by decide), dissect_sub,
    dissect_expand_of_pos_of_lt (NeZero.ne 3) (by decide) (by decide),
    dissect_smul, hdis_E, smul_zero, sub_zero, zero_mul]

end PowerSeries

namespace Combinatorics

/-- **Mod-3 congruences for `p_{-3}(n)`**: for every `k : ℕ`, both
`weightedPartitionCount (fun _ ↦ 3) (3 * k + 1) ≡ 0 [MOD 3]` and
`weightedPartitionCount (fun _ ↦ 3) (3 * k + 2) ≡ 0 [MOD 3]`. -/
theorem weightedPartitionCount_const_three_mod_three (k : ℕ) :
    weightedPartitionCount (fun _ ↦ 3) (3 * k + 1) ≡ 0 [MOD 3] ∧
      weightedPartitionCount (fun _ ↦ 3) (3 * k + 2) ≡ 0 [MOD 3] := by
  constructor <;>
  · rw [Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff,
      ← PowerSeries.coeff_weightedPartitionSeries (ZMod 3) (fun _ ↦ 3),
      PowerSeries.weightedPartitionSeries_const_three_mod_three,
      PowerSeries.coeff_expand_of_not_dvd]
    omega

/-- **Ramanujan's mod-9 congruence for `p_{-3}(n)`**: for every `k : ℕ`,
`weightedPartitionCount (fun _ ↦ 3) (3 * k + 2) ≡ 0 [MOD 9]`. -/
theorem weightedPartitionCount_const_three_mod_nine (k : ℕ) :
    weightedPartitionCount (fun _ ↦ 3) (3 * k + 2) ≡ 0 [MOD 9] := by
  rw [Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff,
    ← PowerSeries.coeff_weightedPartitionSeries (ZMod 9) (fun _ ↦ 3),
    ← PowerSeries.coeff_dissect 3 2,
    PowerSeries.dissect_three_two_weightedPartitionSeries_three_mod_nine, map_zero]

end Combinatorics
