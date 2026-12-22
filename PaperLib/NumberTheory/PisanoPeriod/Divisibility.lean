module

public import PaperLib.NumberTheory.PisanoPeriod.Defs

import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-!
# Matrix Characterization, Divisibility Laws, LCM Decomposition, and Wyler's Theorem

This module develops the structural divisibility theory and Wyler's order classification for
modular Horadam sequences `horadam 0 1 a b` and $K$-Fibonacci sequences `kFib K`, building on
`PaperLib.NumberTheory.PisanoPeriod.Defs`:

1. **Matrix and periodicity characterizations**: boundary-congruence divisibility criteria and the
   exact equivalence `abFibMatrix (a : ZMod m) (b : ZMod m) ^ k = 1 ↔ pisanoPeriod a b m ∣ k`.
2. **Rank shift, subtraction, and rank divisibility**: shift and subtraction formulas in `ZMod m`,
   multiplicative-index formulas along `q * pisanoRank a b m`, the fundamental divisibility
   equivalence `m ∣ horadam 0 1 a b k ↔ pisanoRank a b m ∣ k` (and specializations to `kFib` and
   `Nat.fib`), and unconditional `pisanoRank_dvd_pisanoPeriod`.
3. **Pisano order characterization and `π = α * β`**: identification of `pisanoOrder a b m` with
   `pisanoPeriod a b m / pisanoRank a b m` and `orderOf (pisanoResidue a b m)`, together with
   `pisanoPeriod_eq_pisanoRank_mul_pisanoOrder` for all `a, b, m`.
4. **Modulus monotonicity and LCM laws**: divisibility monotonicity across `d ∣ m`, binary LCM
   laws for `pisanoRank` and `pisanoPeriod`, and prime-power factorization decompositions.
5. **$K$-Fibonacci negative-index and reflection identities**: two-sided integer periodicity of
   `kFibInt` modulo `m` and reflection identities for `pisanoPeriod K 1 m - n` and
   `pisanoRank K 1 m - n`.
6. **General Renault bound and Wyler's theorem**: `pisanoOrder a b m ∣ 2 * orderOf (-b : ZMod m)`,
   exact dichotomy `pisanoOrder a b m ∈ {r, 2 * r}`, and the complete classification of
   `pisanoOrder K 1 m` on general moduli and odd prime powers.

## Main declarations

* `PaperLib.LinearRecurrence.pisanoPeriod_dvd_of_zmod_eq`,
  `PaperLib.LinearRecurrence.abFibMatrix_pow_eq_one_iff`,
  `PaperLib.LinearRecurrence.abFibMatrix_pow_pisanoPeriod`: matrix and periodicity criteria.
* `PaperLib.LinearRecurrence.horadam_zmod_add_pisanoRank`,
  `PaperLib.LinearRecurrence.horadam_zmod_sub_pisanoRank`,
  `PaperLib.LinearRecurrence.kFib_zmod_sub_pisanoRank`,
  `PaperLib.LinearRecurrence.horadam_zmod_mul_pisanoRank_add`,
  `PaperLib.LinearRecurrence.horadam_zmod_mul_pisanoRank_add_one`: rank-shift and subtraction laws.
* `PaperLib.LinearRecurrence.horadam_zmod_eq_zero_iff_pisanoRank_dvd`,
  `PaperLib.LinearRecurrence.dvd_horadam_iff_pisanoRank_dvd`,
  `PaperLib.LinearRecurrence.kFib_zmod_eq_zero_iff_pisanoRank_dvd`,
  `PaperLib.LinearRecurrence.dvd_kFib_iff_pisanoRank_dvd`,
  `PaperLib.LinearRecurrence.fib_dvd_iff_pisanoRank_dvd`,
  `PaperLib.LinearRecurrence.pisanoRank_dvd_pisanoPeriod`: rank divisibility laws.
* `PaperLib.LinearRecurrence.pisanoOrder_eq_div`,
  `PaperLib.LinearRecurrence.pisanoPeriod_eq_pisanoRank_mul_pisanoOrder`,
  `PaperLib.LinearRecurrence.pisanoOrder_eq_orderOf_pisanoResidue`,
  `PaperLib.LinearRecurrence.pisanoResidue_pow_pisanoOrder`: order characterization and
  `π = α * β`.
* `PaperLib.LinearRecurrence.pisanoRank_dvd_of_dvd`,
  `PaperLib.LinearRecurrence.pisanoPeriod_dvd_of_dvd`,
  `PaperLib.LinearRecurrence.pisanoRank_lcm`, `PaperLib.LinearRecurrence.pisanoPeriod_lcm`,
  `PaperLib.LinearRecurrence.pisanoRank_eq_lcm_primeFactors`,
  `PaperLib.LinearRecurrence.pisanoPeriod_eq_lcm_primeFactors`: modulus monotonicity and LCM laws.
* `PaperLib.LinearRecurrence.kFib_pisanoPeriod_sub`,
  `PaperLib.LinearRecurrence.kFib_pisanoRank_sub`,
  `PaperLib.LinearRecurrence.kFibInt_zmod_periodic_pisanoPeriod`: $K$-Fibonacci reflection and
  two-sided periodicity identities.
* `PaperLib.LinearRecurrence.pisanoOrder_dvd_two_mul_orderOf`,
  `PaperLib.LinearRecurrence.pisanoOrder_eq_or_eq_two_mul`,
  `PaperLib.LinearRecurrence.pisanoOrder_kFib_dvd_four`,
  `PaperLib.LinearRecurrence.pisanoOrder_kFib_mem`,
  `PaperLib.LinearRecurrence.pisanoOrder_kFib_of_odd_pisanoRank_le_two`,
  `PaperLib.LinearRecurrence.pisanoOrder_kFib_of_odd_pisanoRank`,
  `PaperLib.LinearRecurrence.pisanoPeriod_kFib_of_odd_pisanoRank`,
  `PaperLib.LinearRecurrence.pisanoOrder_kFib_of_even_pisanoRank`,
  `PaperLib.LinearRecurrence.pisanoResidue_kFib_of_even_pisanoRank_odd_prime_pow`,
  `PaperLib.LinearRecurrence.pisanoOrder_kFib_odd_prime_pow_eq_four_iff`,
  `PaperLib.LinearRecurrence.pisanoOrder_kFib_odd_prime_pow_eq_two_iff`,
  `PaperLib.LinearRecurrence.pisanoOrder_kFib_odd_prime_pow_eq_one_iff`,
  `PaperLib.LinearRecurrence.pisanoOrder_kFib_odd_prime_eq_four_iff`,
  `PaperLib.LinearRecurrence.pisanoOrder_kFib_odd_prime_eq_two_iff`,
  `PaperLib.LinearRecurrence.pisanoOrder_kFib_odd_prime_eq_one_iff`: Renault bound and Wyler's
  theorem.

Concrete non-vacuity checks are included at the end of the file as `example` blocks.

## References

* Brennan Benfield, Oliver Lippard, *Connecting Zeros in Pisano Periods to Prime Factors of
  $K$-Fibonacci Numbers*, arXiv:2407.20048 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.LinearRecurrence

open _root_.LinearRecurrence

private lemma intCast_horadam_eq (a b : ℤ) (m n : ℕ) :
    ((horadam (0 : ℤ) 1 a b n : ℤ) : ZMod m) = (horadam (0 : ℤ) 1 a b n : ZMod m) := by
  simpa using horadam_map (Int.castRingHom (ZMod m)) (0 : ℤ) 1 a b n

private lemma horadam_zmod_map_mulVec_one_zero (a b : ℤ) (m n : ℕ) :
    (abFibMatrix (a : ZMod m) (b : ZMod m) ^ n).mulVec ![1, 0] =
      ![(horadam (0 : ℤ) 1 a b (n + 1) : ZMod m),
        (horadam (0 : ℤ) 1 a b n : ZMod m)] := by
  rw [abFibMatrix_pow_mulVec_one_zero]
  ext i
  fin_cases i <;> simp

private lemma horadam_succ_zmod_eq_one_iff_dvd (a b : ℤ) (m k : ℕ) :
    (horadam (0 : ℤ) 1 a b (k + 1) : ZMod m) = 1 ↔
      (m : ℤ) ∣ horadam (0 : ℤ) 1 a b (k + 1) - 1 := by
  rw [← intCast_horadam_eq, ← sub_eq_zero,
    show ((horadam (0 : ℤ) 1 a b (k + 1) : ℤ) : ZMod m) - 1 =
      ((horadam (0 : ℤ) 1 a b (k + 1) - 1 : ℤ) : ZMod m) by simp,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

/-! ### Matrix and periodicity characterizations -/

section MatrixCharacterization

/-- If `horadam 0 1 a b k ≡ 0 (mod m)` and `horadam 0 1 a b (k + 1) ≡ 1 (mod m)` with `1 ≤ m` and
`Nat.Coprime b.natAbs m`, then `pisanoPeriod a b m ∣ k`. -/
theorem pisanoPeriod_dvd_of_zmod_eq {a b : ℤ} {m k : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) (hk0 : (horadam (0 : ℤ) 1 a b k : ZMod m) = 0)
    (hk1 : (horadam (0 : ℤ) 1 a b (k + 1) : ZMod m) = 1) :
    pisanoPeriod a b m ∣ k :=
  (pisanoPeriod_dvd_iff_periodic hm hb).mpr ((periodic_horadam_zmod_iff a b m k).mpr ⟨hk0, hk1⟩)

/-- For `1 ≤ m` and `Nat.Coprime b.natAbs m`, `abFibMatrix (a : ZMod m) (b : ZMod m) ^ k = 1` if
and only if `pisanoPeriod a b m ∣ k`. -/
theorem abFibMatrix_pow_eq_one_iff {a b : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) (k : ℕ) :
    abFibMatrix (a : ZMod m) (b : ZMod m) ^ k = 1 ↔ pisanoPeriod a b m ∣ k := by
  rw [pisanoPeriod_eq_orderOf hm hb, orderOf_dvd_iff_pow_eq_one]

/-- Unconditionally for all `a, b : ℤ` and `m : ℕ`,
`abFibMatrix (a : ZMod m) (b : ZMod m) ^ pisanoPeriod a b m = 1`. -/
theorem abFibMatrix_pow_pisanoPeriod (a b : ℤ) (m : ℕ) :
    abFibMatrix (a : ZMod m) (b : ZMod m) ^ pisanoPeriod a b m = 1 := by
  by_cases hm : 1 ≤ m
  · by_cases hb : Nat.Coprime b.natAbs m
    · exact (abFibMatrix_pow_eq_one_iff hm hb _).mpr dvd_rfl
    · rw [pisanoPeriod_of_not_coprime hb, pow_zero]
  · have hm0 : m = 0 := by omega
    subst hm0
    rw [pisanoPeriod_zero, pow_zero]

end MatrixCharacterization

/-! ### Rank shift, subtraction, and rank divisibility -/

section RankDivisibility

/-- Rank-shift formula in `ZMod m`: when `1 ≤ m` and `Nat.Coprime b.natAbs m`, shifting the index
by `pisanoRank a b m` scales `(horadam 0 1 a b n : ZMod m)` by `pisanoResidue a b m`. -/
theorem horadam_zmod_add_pisanoRank {a b : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) (n : ℕ) :
    (horadam (0 : ℤ) 1 a b (n + pisanoRank a b m) : ZMod m) =
      pisanoResidue a b m * (horadam (0 : ℤ) 1 a b n : ZMod m) := by
  let M : Matrix (Fin 2) (Fin 2) (ZMod m) := abFibMatrix (a : ZMod m) (b : ZMod m)
  have hvec :
      (M ^ (n + pisanoRank a b m)).mulVec ![1, 0] =
        pisanoResidue a b m • (M ^ n).mulVec ![1, 0] := by
    calc
      (M ^ (n + pisanoRank a b m)).mulVec ![1, 0]
          = (M ^ pisanoRank a b m * M ^ n).mulVec ![1, 0] := by rw [add_comm, pow_add]
      _ = (M ^ pisanoRank a b m).mulVec ((M ^ n).mulVec ![1, 0]) := by
          rw [← Matrix.mulVec_mulVec]
      _ = (pisanoResidue a b m • (1 : Matrix (Fin 2) (Fin 2) (ZMod m))).mulVec
            ((M ^ n).mulVec ![1, 0]) := by rw [abFibMatrix_pow_pisanoRank hm hb]
      _ = pisanoResidue a b m • (M ^ n).mulVec ![1, 0] := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  have h1 := congrFun hvec 1
  rw [horadam_zmod_map_mulVec_one_zero, horadam_zmod_map_mulVec_one_zero] at h1
  simpa [intCast_horadam_eq] using h1

/-- Rank-subtraction formula in `ZMod m`: when `1 ≤ m`, `Nat.Coprime b.natAbs m`, and
`pisanoRank a b m ≤ n`, subtracting `pisanoRank a b m` scales by `(pisanoResidue a b m)⁻¹`. -/
theorem horadam_zmod_sub_pisanoRank {a b : ℤ} {m n : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) (hn : pisanoRank a b m ≤ n) :
    (horadam (0 : ℤ) 1 a b (n - pisanoRank a b m) : ZMod m) =
      (pisanoResidue a b m)⁻¹ * (horadam (0 : ℤ) 1 a b n : ZMod m) := by
  have hadd := horadam_zmod_add_pisanoRank (a := a) hm hb (n - pisanoRank a b m)
  rw [Nat.sub_add_cancel hn] at hadd
  rw [hadd, ← mul_assoc, ZMod.inv_mul_of_unit _ (isUnit_pisanoResidue hm hb), one_mul]

/-- $K$-Fibonacci rank-subtraction formula in `ZMod m` for `1 ≤ m` and `pisanoRank K 1 m ≤ n`. -/
theorem kFib_zmod_sub_pisanoRank {K : ℤ} {m n : ℕ} (hm : 1 ≤ m)
    (hn : pisanoRank K 1 m ≤ n) :
    ((kFib K (n - pisanoRank K 1 m) : ℤ) : ZMod m) =
      (pisanoResidue K 1 m)⁻¹ * ((kFib K n : ℤ) : ZMod m) := by
  have h := horadam_zmod_sub_pisanoRank (a := K) (b := 1) hm (by simp) hn
  rw [← intCast_horadam_eq, ← intCast_horadam_eq] at h
  simpa [kFib_eq_horadam] using h

/-- Rank-multiple shift formula in `ZMod m`:
`(horadam 0 1 a b (q * pisanoRank a b m + r) : ZMod m) =
pisanoResidue a b m ^ q * (horadam 0 1 a b r : ZMod m)`. -/
theorem horadam_zmod_mul_pisanoRank_add {a b : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) (q r : ℕ) :
    (horadam (0 : ℤ) 1 a b (q * pisanoRank a b m + r) : ZMod m) =
      pisanoResidue a b m ^ q * (horadam (0 : ℤ) 1 a b r : ZMod m) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hidx : (q + 1) * pisanoRank a b m + r = (q * pisanoRank a b m + r) + pisanoRank a b m := by
      ring
    rw [hidx, horadam_zmod_add_pisanoRank hm hb, ih, pow_succ']
    ring

/-- Shifted rank-multiple formula at residue `1`:
`(horadam 0 1 a b (q * pisanoRank a b m + 1) : ZMod m) = pisanoResidue a b m ^ q`. -/
theorem horadam_zmod_mul_pisanoRank_add_one {a b : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) (q : ℕ) :
    (horadam (0 : ℤ) 1 a b (q * pisanoRank a b m + 1) : ZMod m) =
      pisanoResidue a b m ^ q := by
  simpa using horadam_zmod_mul_pisanoRank_add hm hb q 1

/-- Fundamental rank-divisibility equivalence in `ZMod m`: for `1 ≤ m` and
`Nat.Coprime b.natAbs m`, `(horadam 0 1 a b k : ZMod m) = 0 ↔ pisanoRank a b m ∣ k`. -/
theorem horadam_zmod_eq_zero_iff_pisanoRank_dvd {a b : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) (k : ℕ) :
    (horadam (0 : ℤ) 1 a b k : ZMod m) = 0 ↔ pisanoRank a b m ∣ k := by
  constructor
  · intro hk
    set α := pisanoRank a b m
    have hα : 0 < α := pisanoRank_pos hm hb
    have hdiv : (k / α) * α + k % α = k := by
      rw [mul_comm, Nat.div_add_mod]
    have hmul := horadam_zmod_mul_pisanoRank_add (a := a) hm hb (k / α) (k % α)
    rw [hdiv, hk] at hmul
    have hu : IsUnit (pisanoResidue a b m ^ (k / α)) := (isUnit_pisanoResidue hm hb).pow _
    have hrem : (horadam (0 : ℤ) 1 a b (k % α) : ZMod m) = 0 :=
      hu.mul_right_eq_zero.mp hmul.symm
    by_cases hrem0 : k % α = 0
    · exact Nat.dvd_of_mod_eq_zero hrem0
    · exact absurd hrem (horadam_zmod_ne_zero_of_lt_pisanoRank hm hb (Nat.pos_of_ne_zero hrem0)
        (Nat.mod_lt k hα))
  · rintro ⟨q, rfl⟩
    have hidx : pisanoRank a b m * q = q * pisanoRank a b m + 0 := by ring
    have hadd := horadam_zmod_mul_pisanoRank_add (a := a) hm hb q 0
    rw [← hidx] at hadd
    rw [hadd]
    simp

/-- Fundamental rank-divisibility equivalence in `ℤ`: for `1 ≤ m` and `Nat.Coprime b.natAbs m`,
`(m : ℤ) ∣ horadam 0 1 a b k ↔ pisanoRank a b m ∣ k`. -/
theorem dvd_horadam_iff_pisanoRank_dvd {a b : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) (k : ℕ) :
    (m : ℤ) ∣ horadam 0 1 a b k ↔ pisanoRank a b m ∣ k := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, intCast_horadam_eq,
    horadam_zmod_eq_zero_iff_pisanoRank_dvd hm hb]

/-- Rank-divisibility equivalence for `kFib K` in `ZMod m` when `1 ≤ m`. -/
theorem kFib_zmod_eq_zero_iff_pisanoRank_dvd {K : ℤ} {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ((kFib K k : ℤ) : ZMod m) = 0 ↔ pisanoRank K 1 m ∣ k := by
  have h := horadam_zmod_eq_zero_iff_pisanoRank_dvd (a := K) (b := 1) hm (by simp) k
  rw [← intCast_horadam_eq] at h
  simpa [kFib_eq_horadam] using h

/-- Rank-divisibility equivalence for `kFib K` in `ℤ` when `1 ≤ m`. -/
theorem dvd_kFib_iff_pisanoRank_dvd {K : ℤ} {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (m : ℤ) ∣ kFib K k ↔ pisanoRank K 1 m ∣ k := by
  rw [kFib_eq_horadam]
  exact dvd_horadam_iff_pisanoRank_dvd hm (by simp) k

/-- Rank-divisibility equivalence for `Nat.fib` when `1 ≤ m`:
`m ∣ Nat.fib k ↔ pisanoRank 1 1 m ∣ k`. -/
theorem fib_dvd_iff_pisanoRank_dvd {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    m ∣ Nat.fib k ↔ pisanoRank 1 1 m ∣ k := by
  rw [← Int.natCast_dvd_natCast, ← kFib_one_eq_fib]
  exact dvd_kFib_iff_pisanoRank_dvd hm k

/-- Unconditionally for all `a, b : ℤ` and `m : ℕ`, `pisanoRank a b m ∣ pisanoPeriod a b m`. -/
theorem pisanoRank_dvd_pisanoPeriod (a b : ℤ) (m : ℕ) :
    pisanoRank a b m ∣ pisanoPeriod a b m := by
  by_cases hm : 1 ≤ m
  · by_cases hb : Nat.Coprime b.natAbs m
    · rw [← horadam_zmod_eq_zero_iff_pisanoRank_dvd hm hb]
      exact ((periodic_horadam_zmod_iff a b m _).mp (periodic_pisanoPeriod hm hb)).1
    · rw [pisanoRank_of_not_coprime hb, pisanoPeriod_of_not_coprime hb]
  · have hm0 : m = 0 := by omega
    subst hm0
    rw [pisanoRank_zero, pisanoPeriod_zero]

end RankDivisibility

/-! ### Order characterization and `π = α * β` -/

section OrderCharacterization

/-- Quotient formula `pisanoOrder a b m = pisanoPeriod a b m / pisanoRank a b m` when `1 ≤ m` and
`Nat.Coprime b.natAbs m`. -/
theorem pisanoOrder_eq_div {a b : ℤ} {m : ℕ} (hm : 1 ≤ m) (hb : Nat.Coprime b.natAbs m) :
    pisanoOrder a b m = pisanoPeriod a b m / pisanoRank a b m := by
  set α := pisanoRank a b m
  set π := pisanoPeriod a b m
  have hα : 0 < α := pisanoRank_pos hm hb
  have hdvd : α ∣ π := pisanoRank_dvd_pisanoPeriod a b m
  rw [pisanoOrder_eq_card hm hb]
  have hfilt :
      (Finset.range π).filter (fun k ↦ (horadam (0 : ℤ) 1 a b k : ZMod m) = 0) =
        (Finset.range (π / α)).image (fun i ↦ α * i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image,
      horadam_zmod_eq_zero_iff_pisanoRank_dvd hm hb]
    constructor
    · rintro ⟨hk_lt, i, rfl⟩
      refine ⟨i, ?_, rfl⟩
      exact (Nat.lt_div_iff_mul_lt' hdvd i).mpr (by simpa [mul_comm] using hk_lt)
    · rintro ⟨i, hi_lt, rfl⟩
      refine ⟨?_, i, rfl⟩
      have hmul := (Nat.lt_div_iff_mul_lt' hdvd i).mp hi_lt
      simpa [mul_comm] using hmul
  rw [hfilt, Finset.card_image_of_injective _ (mul_right_injective₀ hα.ne'), Finset.card_range]

/-- Fundamental factorization `pisanoPeriod a b m = pisanoRank a b m * pisanoOrder a b m`,
holding unconditionally for all `a, b : ℤ` and `m : ℕ`. -/
theorem pisanoPeriod_eq_pisanoRank_mul_pisanoOrder (a b : ℤ) (m : ℕ) :
    pisanoPeriod a b m = pisanoRank a b m * pisanoOrder a b m := by
  by_cases hm : 1 ≤ m
  · by_cases hb : Nat.Coprime b.natAbs m
    · rw [pisanoOrder_eq_div hm hb, Nat.mul_div_cancel' (pisanoRank_dvd_pisanoPeriod a b m)]
    · rw [pisanoPeriod_of_not_coprime hb, pisanoRank_of_not_coprime hb,
        pisanoOrder_of_not_coprime hb]
  · have hm0 : m = 0 := by omega
    subst hm0
    simp

private lemma smul_one_pow_eq_one_iff {m : ℕ} (c : ZMod m) (q : ℕ) :
    (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod m))) ^ q = 1 ↔ c ^ q = 1 := by
  have hpow : (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod m))) ^ q = c ^ q • 1 := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, pow_succ, mul_comm]
  rw [hpow]
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod m) ↦ M 0 0) h
    simpa using h00
  · intro h
    rw [h, one_smul]

/-- For `1 ≤ m` and `Nat.Coprime b.natAbs m`, `pisanoOrder a b m` equals the multiplicative order
of `pisanoResidue a b m` in `ZMod m`. -/
theorem pisanoOrder_eq_orderOf_pisanoResidue {a b : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) :
    pisanoOrder a b m = orderOf (pisanoResidue a b m) := by
  have hiff : ∀ q : ℕ, pisanoOrder a b m ∣ q ↔ pisanoResidue a b m ^ q = 1 := by
    intro q
    calc
      pisanoOrder a b m ∣ q
          ↔ pisanoRank a b m * pisanoOrder a b m ∣ pisanoRank a b m * q :=
          (Nat.mul_dvd_mul_iff_left (pisanoRank_pos hm hb)).symm
      _ ↔ pisanoPeriod a b m ∣ pisanoRank a b m * q := by
          rw [← pisanoPeriod_eq_pisanoRank_mul_pisanoOrder]
      _ ↔ abFibMatrix (a : ZMod m) (b : ZMod m) ^ (pisanoRank a b m * q) = 1 :=
          (abFibMatrix_pow_eq_one_iff hm hb (pisanoRank a b m * q)).symm
      _ ↔ (abFibMatrix (a : ZMod m) (b : ZMod m) ^ pisanoRank a b m) ^ q = 1 := by
          rw [pow_mul]
      _ ↔ (pisanoResidue a b m • (1 : Matrix (Fin 2) (Fin 2) (ZMod m))) ^ q = 1 := by
          rw [abFibMatrix_pow_pisanoRank hm hb]
      _ ↔ pisanoResidue a b m ^ q = 1 := smul_one_pow_eq_one_iff _ q
  have hdvd1 : orderOf (pisanoResidue a b m) ∣ pisanoOrder a b m :=
    orderOf_dvd_of_pow_eq_one ((hiff _).mp dvd_rfl)
  have hdvd2 : pisanoOrder a b m ∣ orderOf (pisanoResidue a b m) :=
    (hiff _).mpr (pow_orderOf_eq_one _)
  exact Nat.dvd_antisymm hdvd2 hdvd1

/-- Raising `pisanoResidue a b m` to `pisanoOrder a b m` yields `1` in `ZMod m` whenever `1 ≤ m`
and `Nat.Coprime b.natAbs m` (including `m = 1`). -/
theorem pisanoResidue_pow_pisanoOrder {a b : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) :
    pisanoResidue a b m ^ pisanoOrder a b m = 1 := by
  rw [pisanoOrder_eq_orderOf_pisanoResidue hm hb, pow_orderOf_eq_one]

end OrderCharacterization

/-! ### Modulus monotonicity and LCM laws -/

section ModulusMonotonicityAndLCM

private lemma int_dvd_lcm_iff {m₁ m₂ : ℕ} {z : ℤ} :
    ((Nat.lcm m₁ m₂ : ℕ) : ℤ) ∣ z ↔ (m₁ : ℤ) ∣ z ∧ (m₂ : ℤ) ∣ z := by
  simp only [Int.natCast_dvd]
  exact Nat.lcm_dvd_iff

/-- Monotonicity of `pisanoRank` under divisibility: if `1 ≤ d`, `d ∣ m`, and
`Nat.Coprime b.natAbs m`, then `pisanoRank a b d ∣ pisanoRank a b m`. -/
theorem pisanoRank_dvd_of_dvd {a b : ℤ} {d m : ℕ} (hd : 1 ≤ d) (hdm : d ∣ m)
    (hb : Nat.Coprime b.natAbs m) :
    pisanoRank a b d ∣ pisanoRank a b m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pisanoRank_zero]
    exact dvd_zero _
  · have hbd : Nat.Coprime b.natAbs d := hb.coprime_dvd_right hdm
    rw [← dvd_horadam_iff_pisanoRank_dvd hd hbd]
    exact dvd_trans (Int.natCast_dvd_natCast.mpr hdm)
      ((dvd_horadam_iff_pisanoRank_dvd hm hb _).mpr dvd_rfl)

/-- Monotonicity of `pisanoPeriod` under divisibility: if `1 ≤ d`, `d ∣ m`, and
`Nat.Coprime b.natAbs m`, then `pisanoPeriod a b d ∣ pisanoPeriod a b m`. -/
theorem pisanoPeriod_dvd_of_dvd {a b : ℤ} {d m : ℕ} (hd : 1 ≤ d) (hdm : d ∣ m)
    (hb : Nat.Coprime b.natAbs m) :
    pisanoPeriod a b d ∣ pisanoPeriod a b m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pisanoPeriod_zero]
    exact dvd_zero _
  · have hbd : Nat.Coprime b.natAbs d := hb.coprime_dvd_right hdm
    have hper := (periodic_horadam_zmod_iff a b m _).mp (periodic_pisanoPeriod hm hb)
    have h0_m : (m : ℤ) ∣ horadam 0 1 a b (pisanoPeriod a b m) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, intCast_horadam_eq]
      exact hper.1
    have h1_m : (m : ℤ) ∣ horadam 0 1 a b (pisanoPeriod a b m + 1) - 1 :=
      (horadam_succ_zmod_eq_one_iff_dvd a b m _).mp hper.2
    have h0_d : (horadam (0 : ℤ) 1 a b (pisanoPeriod a b m) : ZMod d) = 0 := by
      rw [← intCast_horadam_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_trans (Int.natCast_dvd_natCast.mpr hdm) h0_m
    have h1_d : (horadam (0 : ℤ) 1 a b (pisanoPeriod a b m + 1) : ZMod d) = 1 :=
      (horadam_succ_zmod_eq_one_iff_dvd a b d _).mpr
        (dvd_trans (Int.natCast_dvd_natCast.mpr hdm) h1_m)
    exact pisanoPeriod_dvd_of_zmod_eq hd hbd h0_d h1_d

/-- LCM law for `pisanoRank` on coprime-to-`b` positive moduli `m₁, m₂`. -/
theorem pisanoRank_lcm {a b : ℤ} {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hb₁ : Nat.Coprime b.natAbs m₁) (hb₂ : Nat.Coprime b.natAbs m₂) :
    pisanoRank a b (Nat.lcm m₁ m₂) = Nat.lcm (pisanoRank a b m₁) (pisanoRank a b m₂) := by
  have hlcm_pos : 1 ≤ Nat.lcm m₁ m₂ := Nat.lcm_pos hm₁ hm₂
  have hblcm : Nat.Coprime b.natAbs (Nat.lcm m₁ m₂) :=
    (hb₁.mul_right hb₂).coprime_dvd_right (Nat.lcm_dvd_mul m₁ m₂)
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← dvd_horadam_iff_pisanoRank_dvd hlcm_pos hblcm, int_dvd_lcm_iff]
    exact ⟨(dvd_horadam_iff_pisanoRank_dvd hm₁ hb₁ _).mpr (Nat.dvd_lcm_left _ _),
      (dvd_horadam_iff_pisanoRank_dvd hm₂ hb₂ _).mpr (Nat.dvd_lcm_right _ _)⟩
  · exact Nat.lcm_dvd
      (pisanoRank_dvd_of_dvd hm₁ (Nat.dvd_lcm_left m₁ m₂) hblcm)
      (pisanoRank_dvd_of_dvd hm₂ (Nat.dvd_lcm_right m₁ m₂) hblcm)

/-- LCM law for `pisanoPeriod` on coprime-to-`b` positive moduli `m₁, m₂`. -/
theorem pisanoPeriod_lcm {a b : ℤ} {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (hb₁ : Nat.Coprime b.natAbs m₁) (hb₂ : Nat.Coprime b.natAbs m₂) :
    pisanoPeriod a b (Nat.lcm m₁ m₂) = Nat.lcm (pisanoPeriod a b m₁) (pisanoPeriod a b m₂) := by
  have hlcm_pos : 1 ≤ Nat.lcm m₁ m₂ := Nat.lcm_pos hm₁ hm₂
  have hblcm : Nat.Coprime b.natAbs (Nat.lcm m₁ m₂) :=
    (hb₁.mul_right hb₂).coprime_dvd_right (Nat.lcm_dvd_mul m₁ m₂)
  refine Nat.dvd_antisymm ?_ ?_
  · set L := Nat.lcm (pisanoPeriod a b m₁) (pisanoPeriod a b m₂)
    have hper1 := (periodic_horadam_zmod_iff a b m₁ L).mp
      ((pisanoPeriod_dvd_iff_periodic hm₁ hb₁).mp (Nat.dvd_lcm_left _ _))
    have hper2 := (periodic_horadam_zmod_iff a b m₂ L).mp
      ((pisanoPeriod_dvd_iff_periodic hm₂ hb₂).mp (Nat.dvd_lcm_right _ _))
    have h0 : (horadam (0 : ℤ) 1 a b L : ZMod (Nat.lcm m₁ m₂)) = 0 := by
      rw [← intCast_horadam_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, int_dvd_lcm_iff]
      exact ⟨by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, intCast_horadam_eq]; exact hper1.1,
        by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, intCast_horadam_eq]; exact hper2.1⟩
    have h1 : (horadam (0 : ℤ) 1 a b (L + 1) : ZMod (Nat.lcm m₁ m₂)) = 1 := by
      rw [horadam_succ_zmod_eq_one_iff_dvd, int_dvd_lcm_iff]
      exact ⟨(horadam_succ_zmod_eq_one_iff_dvd a b m₁ L).mp hper1.2,
        (horadam_succ_zmod_eq_one_iff_dvd a b m₂ L).mp hper2.2⟩
    exact pisanoPeriod_dvd_of_zmod_eq hlcm_pos hblcm h0 h1
  · exact Nat.lcm_dvd
      (pisanoPeriod_dvd_of_dvd hm₁ (Nat.dvd_lcm_left m₁ m₂) hblcm)
      (pisanoPeriod_dvd_of_dvd hm₂ (Nat.dvd_lcm_right m₁ m₂) hblcm)

private lemma pisano_finset_lcm {α : Type*} {a b : ℤ} {F : ℤ → ℤ → ℕ → ℕ}
    (h1 : F a b 1 = 1)
    (hlcm : ∀ {m₁ m₂ : ℕ}, 1 ≤ m₁ → 1 ≤ m₂ → Nat.Coprime b.natAbs m₁ →
      Nat.Coprime b.natAbs m₂ → F a b (Nat.lcm m₁ m₂) = Nat.lcm (F a b m₁) (F a b m₂))
    (s : Finset α) (g : α → ℕ)
    (hg : ∀ x ∈ s, 1 ≤ g x ∧ Nat.Coprime b.natAbs (g x)) :
    1 ≤ s.lcm g ∧ Nat.Coprime b.natAbs (s.lcm g) ∧
      F a b (s.lcm g) = s.lcm (fun x ↦ F a b (g x)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [h1]
  | @insert x s hx ih =>
    have hxg := hg x (Finset.mem_insert_self x s)
    have hsg := ih fun y hy ↦ hg y (Finset.mem_insert_of_mem hy)
    rw [Finset.lcm_insert, Finset.lcm_insert]
    change 1 ≤ Nat.lcm (g x) (s.lcm g) ∧
      Nat.Coprime b.natAbs (Nat.lcm (g x) (s.lcm g)) ∧
      F a b (Nat.lcm (g x) (s.lcm g)) = Nat.lcm (F a b (g x)) (s.lcm (fun x ↦ F a b (g x)))
    refine ⟨Nat.lcm_pos hxg.1 hsg.1,
      (hxg.2.mul_right hsg.2.1).coprime_dvd_right (Nat.lcm_dvd_mul _ _), ?_⟩
    rw [hlcm hxg.1 hsg.1 hxg.2 hsg.2.1, hsg.2.2]

private lemma lcm_primeFactors_eq_self {m : ℕ} (hm : 1 ≤ m) :
    m.primeFactors.lcm (fun p ↦ p ^ m.factorization p) = m := by
  have hm0 : m ≠ 0 := by omega
  have hprod : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hm0]
  conv_rhs => rw [← hprod]
  refine Finset.lcm_eq_prod fun p hp q hq hpq ↦ Nat.Coprime.pow _ _ ?_
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).mpr hpq

/-- Prime-power LCM decomposition for `pisanoRank`: for `1 ≤ m` and `Nat.Coprime b.natAbs m`,
`pisanoRank a b m = m.primeFactors.lcm (fun p ↦ pisanoRank a b (p ^ m.factorization p))`. -/
theorem pisanoRank_eq_lcm_primeFactors {a b : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) :
    pisanoRank a b m = m.primeFactors.lcm (fun p ↦ pisanoRank a b (p ^ m.factorization p)) := by
  have h := (pisano_finset_lcm (pisanoRank_one a b) pisanoRank_lcm m.primeFactors
    (fun p ↦ p ^ m.factorization p) fun p hp ↦ ⟨Nat.one_le_pow _ _
      (Nat.prime_of_mem_primeFactors hp).pos, hb.coprime_dvd_right (Nat.ordProj_dvd m p)⟩).2.2
  rwa [lcm_primeFactors_eq_self hm] at h

/-- Prime-power LCM decomposition for `pisanoPeriod`: for `1 ≤ m` and `Nat.Coprime b.natAbs m`,
`pisanoPeriod a b m = m.primeFactors.lcm (fun p ↦ pisanoPeriod a b (p ^ m.factorization p))`. -/
theorem pisanoPeriod_eq_lcm_primeFactors {a b : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) :
    pisanoPeriod a b m =
      m.primeFactors.lcm (fun p ↦ pisanoPeriod a b (p ^ m.factorization p)) := by
  have h := (pisano_finset_lcm (pisanoPeriod_one a b) pisanoPeriod_lcm m.primeFactors
    (fun p ↦ p ^ m.factorization p) fun p hp ↦ ⟨Nat.one_le_pow _ _
      (Nat.prime_of_mem_primeFactors hp).pos, hb.coprime_dvd_right (Nat.ordProj_dvd m p)⟩).2.2
  rwa [lcm_primeFactors_eq_self hm] at h

end ModulusMonotonicityAndLCM

/-! ### $K$-Fibonacci negative-index and reflection identities -/

section KFibonacciReflection

private lemma kFibInt_zmod_add_nat_eq_mul {K : ℤ} {m s : ℕ} (c : ZMod m)
    (hs : ∀ n : ℕ, ((kFib K (n + s) : ℤ) : ZMod m) = c * ((kFib K n : ℤ) : ZMod m)) (x : ℤ) :
    (kFibInt K (x + s) : ZMod m) = c * (kFibInt K x : ZMod m) := by
  have hstep : ∀ y : ℤ,
      (kFibInt K (y + 2 + s) : ZMod m) = c * (kFibInt K (y + 2) : ZMod m) →
      (kFibInt K (y + 1 + s) : ZMod m) = c * (kFibInt K (y + 1) : ZMod m) →
      (kFibInt K (y + s) : ZMod m) = c * (kFibInt K y : ZMod m) := by
    intro y hy2 hy1
    have hys : kFibInt K (y + s) =
        kFibInt K (y + 2 + s) - K * kFibInt K (y + 1 + s) := by
      have hrec := kFibInt_add_two K (y + s)
      rw [show y + s + 2 = y + 2 + s by omega, show y + s + 1 = y + 1 + s by omega] at hrec
      omega
    have hy : kFibInt K y = kFibInt K (y + 2) - K * kFibInt K (y + 1) := by
      have hrec := kFibInt_add_two K y
      omega
    rw [hys, hy]
    push_cast
    rw [hy2, hy1]
    ring
  have hnonneg : ∀ n : ℕ,
      (kFibInt K ((n : ℤ) + s) : ZMod m) = c * (kFibInt K (n : ℤ) : ZMod m) := by
    intro n
    rw [← Nat.cast_add, kFibInt_natCast, kFibInt_natCast]
    exact hs n
  have hneg : ∀ k : ℕ,
      (kFibInt K (-(k : ℤ) + s) : ZMod m) = c * (kFibInt K (-(k : ℤ)) : ZMod m) ∧
      (kFibInt K (-(k : ℤ) + 1 + s) : ZMod m) = c * (kFibInt K (-(k : ℤ) + 1) : ZMod m) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simpa using hnonneg 0, by simpa using hnonneg 1⟩
    | succ k ih =>
      have h1 : (-(↑(k + 1) : ℤ) + 1 : ℤ) = -(k : ℤ) := by omega
      have h2 : (-(↑(k + 1) : ℤ) + 2 : ℤ) = -(k : ℤ) + 1 := by omega
      refine ⟨?_, ?_⟩
      · refine hstep (-(↑(k + 1) : ℤ)) ?_ ?_
        · rw [show -(↑(k + 1) : ℤ) + 2 + s = -(k : ℤ) + 1 + s by omega, h2]
          exact ih.2
        · rw [show -(↑(k + 1) : ℤ) + 1 + s = -(k : ℤ) + s by omega, h1]
          exact ih.1
      · simpa [h1] using ih.1
  obtain ⟨k, rfl | rfl⟩ := x.eq_nat_or_neg
  · exact hnonneg k
  · exact (hneg k).1

/-- Two-sided integer periodicity of `kFibInt K` modulo `m` with period `pisanoPeriod K 1 m`
whenever `1 ≤ m`. -/
theorem kFibInt_zmod_periodic_pisanoPeriod {K : ℤ} {m : ℕ} (hm : 1 ≤ m) (x : ℤ) :
    (kFibInt K (x + pisanoPeriod K 1 m) : ZMod m) = (kFibInt K x : ZMod m) := by
  have hper : ∀ n : ℕ,
      ((kFib K (n + pisanoPeriod K 1 m) : ℤ) : ZMod m) = 1 * ((kFib K n : ℤ) : ZMod m) := by
    intro n
    have hp := periodic_pisanoPeriod (a := K) (b := 1) hm (by simp) n
    dsimp only at hp
    simpa [kFib_eq_horadam, intCast_horadam_eq] using hp
  simpa using kFibInt_zmod_add_nat_eq_mul (1 : ZMod m) hper x

/-- Reflection identity modulo `m` around `pisanoPeriod K 1 m`: for `1 ≤ m` and
`n ≤ pisanoPeriod K 1 m`, `(kFib K (pisanoPeriod K 1 m - n) : ZMod m) =
(-1 : ZMod m) ^ (n + 1) * (kFib K n : ZMod m)`. -/
theorem kFib_pisanoPeriod_sub {K : ℤ} {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ pisanoPeriod K 1 m) :
    ((kFib K (pisanoPeriod K 1 m - n) : ℤ) : ZMod m) =
      (-1 : ZMod m) ^ (n + 1) * ((kFib K n : ℤ) : ZMod m) := by
  have h := kFibInt_zmod_periodic_pisanoPeriod (K := K) hm (-(n : ℤ))
  have hsub : (-(n : ℤ) + (pisanoPeriod K 1 m : ℤ)) = ((pisanoPeriod K 1 m - n : ℕ) : ℤ) := by
    omega
  rw [hsub, kFibInt_natCast, kFibInt_neg_natCast] at h
  simpa using h

/-- Reflection identity modulo `m` around `pisanoRank K 1 m`: for `1 ≤ m` and
`n ≤ pisanoRank K 1 m`, `(kFib K (pisanoRank K 1 m - n) : ZMod m) =
pisanoResidue K 1 m * (-1 : ZMod m) ^ (n + 1) * (kFib K n : ZMod m)`. -/
theorem kFib_pisanoRank_sub {K : ℤ} {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ pisanoRank K 1 m) :
    ((kFib K (pisanoRank K 1 m - n) : ℤ) : ZMod m) =
      pisanoResidue K 1 m * (-1 : ZMod m) ^ (n + 1) * ((kFib K n : ℤ) : ZMod m) := by
  have hrank : ∀ j : ℕ,
      ((kFib K (j + pisanoRank K 1 m) : ℤ) : ZMod m) =
        pisanoResidue K 1 m * ((kFib K j : ℤ) : ZMod m) := by
    intro j
    have ha := horadam_zmod_add_pisanoRank (a := K) (b := 1) hm (by simp) j
    rw [← intCast_horadam_eq, ← intCast_horadam_eq] at ha
    simpa [kFib_eq_horadam] using ha
  have h := kFibInt_zmod_add_nat_eq_mul (pisanoResidue K 1 m) hrank (-(n : ℤ))
  have hsub : (-(n : ℤ) + (pisanoRank K 1 m : ℤ)) = ((pisanoRank K 1 m - n : ℕ) : ℤ) := by
    omega
  rw [hsub, kFibInt_natCast, kFibInt_neg_natCast] at h
  simpa [mul_assoc] using h

end KFibonacciReflection

/-! ### General Renault bound and Wyler's theorem -/

section RenaultAndWyler

private lemma neg_one_ne_one_zmod {m : ℕ} (hm : 3 ≤ m) : (-1 : ZMod m) ≠ 1 := by
  intro h
  have h12 := ZMod.neg_one_eq_one_iff.mp h
  omega

/-- **General Renault bound.** For `1 ≤ m` and `Nat.Coprime b.natAbs m`,
`pisanoOrder a b m ∣ 2 * orderOf (-b : ZMod m)`. -/
theorem pisanoOrder_dvd_two_mul_orderOf {a b : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) :
    pisanoOrder a b m ∣ 2 * orderOf (-b : ZMod m) := by
  rw [pisanoOrder_eq_orderOf_pisanoResidue hm hb]
  refine orderOf_dvd_of_pow_eq_one ?_
  calc
    pisanoResidue a b m ^ (2 * orderOf (-b : ZMod m))
        = (pisanoResidue a b m ^ 2) ^ orderOf (-b : ZMod m) := by rw [pow_mul]
    _ = ((-b : ZMod m) ^ pisanoRank a b m) ^ orderOf (-b : ZMod m) := by
        rw [pisanoResidue_sq hm hb]
    _ = ((-b : ZMod m) ^ orderOf (-b : ZMod m)) ^ pisanoRank a b m := by
        rw [← pow_mul, mul_comm, pow_mul]
    _ = 1 := by rw [pow_orderOf_eq_one, one_pow]

/-- **Wyler's theorem for general `(a, b)`.** For `1 ≤ m` and `Nat.Coprime b.natAbs m`, setting
`r := orderOf ((-b : ZMod m) ^ pisanoRank a b m)`, we have
`(pisanoOrder a b m = r ∨ pisanoOrder a b m = 2 * r) ∧ (Even r → pisanoOrder a b m = 2 * r)`. -/
theorem pisanoOrder_eq_or_eq_two_mul {a b : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) :
    let r := orderOf ((-b : ZMod m) ^ pisanoRank a b m)
    (pisanoOrder a b m = r ∨ pisanoOrder a b m = 2 * r) ∧
      (Even r → pisanoOrder a b m = 2 * r) := by
  intro r
  have hr_eq : r = pisanoOrder a b m / Nat.gcd (pisanoOrder a b m) 2 := by
    dsimp only [r]
    rw [← pisanoResidue_sq hm hb, pisanoOrder_eq_orderOf_pisanoResidue hm hb,
      orderOf_pow' _ (by decide : 2 ≠ 0)]
  have hgcd_dvd : Nat.gcd (pisanoOrder a b m) 2 ∣ 2 := Nat.gcd_dvd_right _ _
  rcases (Nat.dvd_prime Nat.prime_two).mp hgcd_dvd with h1 | h2
  · rw [h1, Nat.div_one] at hr_eq
    have hodd : ¬ Even r := by
      rw [hr_eq]
      rintro ⟨k, hk⟩
      have h2dvd : 2 ∣ pisanoOrder a b m := ⟨k, by omega⟩
      have hgcd2 : Nat.gcd (pisanoOrder a b m) 2 = 2 := Nat.gcd_eq_right h2dvd
      omega
    exact ⟨Or.inl hr_eq.symm, fun hr ↦ absurd hr hodd⟩
  · have h2dvd : 2 ∣ pisanoOrder a b m := h2 ▸ Nat.gcd_dvd_left _ _
    rw [h2] at hr_eq
    have hmul : pisanoOrder a b m = 2 * r := by
      rw [hr_eq, mul_comm, Nat.div_mul_cancel h2dvd]
    exact ⟨Or.inr hmul, fun _ ↦ hmul⟩

/-- For any $K$-Fibonacci sequence and `1 ≤ m`, `pisanoOrder K 1 m ∣ 4`. -/
theorem pisanoOrder_kFib_dvd_four {K : ℤ} {m : ℕ} (hm : 1 ≤ m) :
    pisanoOrder K 1 m ∣ 4 := by
  rw [pisanoOrder_eq_orderOf_pisanoResidue hm (by simp)]
  refine orderOf_dvd_of_pow_eq_one ?_
  calc
    pisanoResidue K 1 m ^ 4 = (pisanoResidue K 1 m ^ 2) ^ 2 := by ring
    _ = ((-1 : ZMod m) ^ pisanoRank K 1 m) ^ 2 := by
        simpa using congrArg (· ^ 2) (pisanoResidue_sq (a := K) (b := 1) hm (by simp))
    _ = ((-1 : ZMod m) ^ 2) ^ pisanoRank K 1 m := by rw [← pow_mul, mul_comm, pow_mul]
    _ = 1 := by simp

/-- For any $K$-Fibonacci sequence and `1 ≤ m`, `pisanoOrder K 1 m ∈ {1, 2, 4}`. -/
theorem pisanoOrder_kFib_mem {K : ℤ} {m : ℕ} (hm : 1 ≤ m) :
    pisanoOrder K 1 m = 1 ∨ pisanoOrder K 1 m = 2 ∨ pisanoOrder K 1 m = 4 := by
  have hdvd := pisanoOrder_kFib_dvd_four (K := K) hm
  have hpos := pisanoOrder_pos (a := K) (b := 1) hm (by simp)
  have hle : pisanoOrder K 1 m ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hcases : pisanoOrder K 1 m = 1 ∨ pisanoOrder K 1 m = 2 ∨
      pisanoOrder K 1 m = 3 ∨ pisanoOrder K 1 m = 4 := by omega
  rcases hcases with h1 | h2 | h3 | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · rw [h3] at hdvd; exact absurd hdvd (by decide)
  · exact Or.inr (Or.inr h4)

/-- For `1 ≤ m ≤ 2` and odd `pisanoRank K 1 m`, `pisanoOrder K 1 m = 1`. -/
theorem pisanoOrder_kFib_of_odd_pisanoRank_le_two {K : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hm2 : m ≤ 2) (hodd : Odd (pisanoRank K 1 m)) :
    pisanoOrder K 1 m = 1 := by
  have hm12 : m = 1 ∨ m = 2 := by omega
  rcases hm12 with rfl | rfl
  · exact pisanoOrder_one K 1
  · have hsq := pisanoResidue_sq (a := K) (b := 1) hm (by simp)
    rw [Int.cast_one, hodd.neg_one_pow] at hsq
    have hω : pisanoResidue K 1 2 = 1 := by
      have hlt : (pisanoResidue K 1 2).val < 2 := ZMod.val_lt _
      have hval : (pisanoResidue K 1 2).val = 0 ∨ (pisanoResidue K 1 2).val = 1 := by omega
      rcases hval with hv | hv
      · have h0 : pisanoResidue K 1 2 = 0 := by
          rw [← ZMod.natCast_zmod_val (pisanoResidue K 1 2), hv, Nat.cast_zero]
        rw [h0] at hsq
        exfalso
        revert hsq
        decide
      · rw [← ZMod.natCast_zmod_val (pisanoResidue K 1 2), hv, Nat.cast_one]
    rw [pisanoOrder_eq_orderOf_pisanoResidue hm (by simp), hω, orderOf_one]

/-- For `3 ≤ m` and odd `pisanoRank K 1 m`, `pisanoOrder K 1 m = 4`. -/
theorem pisanoOrder_kFib_of_odd_pisanoRank {K : ℤ} {m : ℕ} (hm : 3 ≤ m)
    (hodd : Odd (pisanoRank K 1 m)) :
    pisanoOrder K 1 m = 4 := by
  have hm1 : 1 ≤ m := by omega
  have hw := pisanoOrder_eq_or_eq_two_mul (a := K) (b := 1) hm1 (by simp)
  dsimp only at hw
  have hneg : (-((1 : ℤ) : ZMod m)) ^ pisanoRank K 1 m = -1 := by
    rw [Int.cast_one, hodd.neg_one_pow]
  have hord : orderOf (-1 : ZMod m) = 2 := by
    refine (orderOf_eq_iff (by decide : 0 < 2)).mpr ⟨by norm_num, fun k hk hkpos ↦ ?_⟩
    have hk1 : k = 1 := by omega
    subst hk1
    simpa using neg_one_ne_one_zmod hm
  have hpow : (-(1 : ℤ) : ZMod m) ^ pisanoRank K 1 m = -1 := by
    simpa using hneg
  rw [hpow, hord] at hw
  exact hw.2 (by decide)

/-- For `3 ≤ m` and odd `pisanoRank K 1 m`, `pisanoPeriod K 1 m = 4 * pisanoRank K 1 m`. -/
theorem pisanoPeriod_kFib_of_odd_pisanoRank {K : ℤ} {m : ℕ} (hm : 3 ≤ m)
    (hodd : Odd (pisanoRank K 1 m)) :
    pisanoPeriod K 1 m = 4 * pisanoRank K 1 m := by
  rw [pisanoPeriod_eq_pisanoRank_mul_pisanoOrder, pisanoOrder_kFib_of_odd_pisanoRank hm hodd,
    mul_comm]

/-- For `1 ≤ m` and even `pisanoRank K 1 m`, `pisanoOrder K 1 m = 1 ∨ pisanoOrder K 1 m = 2`. -/
theorem pisanoOrder_kFib_of_even_pisanoRank {K : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (heven : Even (pisanoRank K 1 m)) :
    pisanoOrder K 1 m = 1 ∨ pisanoOrder K 1 m = 2 := by
  have hw := pisanoOrder_eq_or_eq_two_mul (a := K) (b := 1) hm (by simp)
  dsimp only at hw
  have hpos : (-(1 : ℤ) : ZMod m) ^ pisanoRank K 1 m = 1 := by
    rw [Int.cast_one, heven.neg_one_pow]
  rw [hpos, orderOf_one, mul_one] at hw
  exact hw.1

/-- For an odd prime power `p ^ e` (`p ≠ 2`, `1 ≤ e`), if `pisanoRank K 1 (p ^ e) = 2 * t`, then
`pisanoResidue K 1 (p ^ e) = (-1 : ZMod (p ^ e)) ^ (t + 1)`. -/
theorem pisanoResidue_kFib_of_even_pisanoRank_odd_prime_pow {K : ℤ} {p e t : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) (ht : pisanoRank K 1 (p ^ e) = 2 * t) :
    pisanoResidue K 1 (p ^ e) = (-1 : ZMod (p ^ e)) ^ (t + 1) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpe1 : 1 ≤ p ^ e := le_trans (by decide : 1 ≤ 3)
    (le_trans hp3 (Nat.le_self_pow (by omega) p))
  have hα_pos : 0 < pisanoRank K 1 (p ^ e) := pisanoRank_pos hpe1 (by simp)
  have ht_pos : 1 ≤ t := by omega
  have hdvd_double : ((p ^ e : ℕ) : ℤ) ∣ kFib K (2 * t) := by
    rw [dvd_kFib_iff_pisanoRank_dvd hpe1, ht]
  rw [kFib_two_mul] at hdvd_double
  have hnot_dvd_F : ¬ (p : ℤ) ∣ kFib K t := by
    intro hpF
    have hdisc := kLucas_sq_sub_mul_kFib_sq K t
    have hnot_dvd_L : ¬ (p : ℤ) ∣ kLucas K t := by
      intro hpL
      have hp4 : (p : ℤ) ∣ 4 * (-1 : ℤ) ^ t := by
        rw [← hdisc]
        exact dvd_sub (dvd_pow hpL (by decide)) (dvd_mul_of_dvd_right (dvd_pow hpF (by decide)) _)
      have hp_dvd4 : p ∣ 4 := by
        rw [← Int.natCast_dvd_natCast]
        have hdvd_abs : (p : ℤ) ∣ ((4 * (-1 : ℤ) ^ t).natAbs : ℤ) :=
          dvd_trans hp4 (Int.dvd_natAbs.mpr dvd_rfl)
        have habs : (4 * (-1 : ℤ) ^ t).natAbs = 4 := by
          rw [Int.natAbs_mul, Int.natAbs_pow, show (-1 : ℤ).natAbs = 1 by decide, one_pow, mul_one]
          decide
        simpa [habs] using hdvd_abs
      have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using hp_dvd4)
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hp_dvd2 |>.resolve_left hp.ne_one)
    have hcop_L : Nat.Coprime (p ^ e) (kLucas K t).natAbs := by
      refine Nat.Coprime.pow_left e ?_
      exact hp.coprime_iff_not_dvd.mpr fun h ↦ hnot_dvd_L (Int.natCast_dvd.mpr h)
    have hpe_dvd_F : ((p ^ e : ℕ) : ℤ) ∣ kFib K t := by
      rw [Int.natCast_dvd] at hdvd_double ⊢
      rw [Int.natAbs_mul] at hdvd_double
      exact hcop_L.dvd_of_dvd_mul_right hdvd_double
    have hFzmod : ((kFib K t : ℤ) : ZMod (p ^ e)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpe_dvd_F
    rw [kFib_eq_horadam, intCast_horadam_eq] at hFzmod
    exact horadam_zmod_ne_zero_of_lt_pisanoRank hpe1 (by simp) ht_pos (by omega) hFzmod
  have hcop_F : Nat.Coprime (p ^ e) (kFib K t).natAbs := by
    refine Nat.Coprime.pow_left e ?_
    exact hp.coprime_iff_not_dvd.mpr fun h ↦ hnot_dvd_F (Int.natCast_dvd.mpr h)
  have hpe_dvd_L : ((p ^ e : ℕ) : ℤ) ∣ kLucas K t := by
    rw [Int.natCast_dvd] at hdvd_double ⊢
    rw [Int.natAbs_mul] at hdvd_double
    exact hcop_F.dvd_of_dvd_mul_left hdvd_double
  have hLzmod : ((kLucas K t : ℤ) : ZMod (p ^ e)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpe_dvd_L
  rw [kLucas_eq_kFib_add ht_pos, Int.cast_add] at hLzmod
  have hsub_eq : ((kFib K (t - 1) : ℤ) : ZMod (p ^ e)) =
      -((kFib K (t + 1) : ℤ) : ZMod (p ^ e)) :=
    eq_neg_of_add_eq_zero_right hLzmod
  have hmat : kFib K (2 * t + 1) = kFib K (t + 1) ^ 2 + kFib K t ^ 2 := by
    have hpow : abFibMatrix K 1 ^ (2 * t) = abFibMatrix K 1 ^ t * abFibMatrix K 1 ^ t := by
      rw [← pow_add, show t + t = 2 * t by omega]
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) hpow
    rw [abFibMatrix_kFib_pow_eq K (by omega : 1 ≤ 2 * t),
      abFibMatrix_kFib_pow_eq K ht_pos, Matrix.mul_apply, Fin.sum_univ_two] at h00
    simpa [sq] using h00
  have hres : pisanoResidue K 1 (p ^ e) = ((kFib K (2 * t + 1) : ℤ) : ZMod (p ^ e)) := by
    rw [pisanoResidue_def, ht, kFib_eq_horadam, intCast_horadam_eq]
  rw [hres, hmat, Int.cast_add, Int.cast_pow, Int.cast_pow]
  have hcs := congrArg (Int.cast (R := ZMod (p ^ e))) (kFib_sq_sub_mul (K := K) ht_pos)
  push_cast at hcs
  calc
    ((kFib K (t + 1) : ℤ) : ZMod (p ^ e)) ^ 2 + ((kFib K t : ℤ) : ZMod (p ^ e)) ^ 2
        = ((kFib K t : ℤ) : ZMod (p ^ e)) ^ 2 -
            ((kFib K (t + 1) : ℤ) : ZMod (p ^ e)) * -((kFib K (t + 1) : ℤ) : ZMod (p ^ e)) := by
          ring
    _ = ((kFib K t : ℤ) : ZMod (p ^ e)) ^ 2 -
            ((kFib K (t + 1) : ℤ) : ZMod (p ^ e)) * ((kFib K (t - 1) : ℤ) : ZMod (p ^ e)) := by
          rw [← hsub_eq]
    _ = (-1 : ZMod (p ^ e)) ^ (t + 1) := hcs

private lemma three_le_odd_prime_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    3 ≤ p ^ e := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  exact le_trans hp3 (Nat.le_self_pow (by omega) p)

private lemma pisanoOrder_kFib_odd_prime_pow_iff_triple {K : ℤ} {p e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    (pisanoOrder K 1 (p ^ e) = 4 ↔ Odd (pisanoRank K 1 (p ^ e))) ∧
    (pisanoOrder K 1 (p ^ e) = 2 ↔ pisanoRank K 1 (p ^ e) % 4 = 0) ∧
    (pisanoOrder K 1 (p ^ e) = 1 ↔ pisanoRank K 1 (p ^ e) % 4 = 2) := by
  have hpe3 := three_le_odd_prime_pow hp hp2 he
  have hpe1 : 1 ≤ p ^ e := by omega
  have hodd_val : Odd (pisanoRank K 1 (p ^ e)) → pisanoOrder K 1 (p ^ e) = 4 :=
    pisanoOrder_kFib_of_odd_pisanoRank hpe3
  have h0_val : pisanoRank K 1 (p ^ e) % 4 = 0 → pisanoOrder K 1 (p ^ e) = 2 := by
    intro hmod
    have ht : pisanoRank K 1 (p ^ e) = 2 * (pisanoRank K 1 (p ^ e) / 2) := by omega
    have heven_t : Even (pisanoRank K 1 (p ^ e) / 2) := ⟨pisanoRank K 1 (p ^ e) / 4, by omega⟩
    have hω := pisanoResidue_kFib_of_even_pisanoRank_odd_prime_pow (K := K) hp hp2 he ht
    rw [heven_t.add_one.neg_one_pow] at hω
    rw [pisanoOrder_eq_orderOf_pisanoResidue hpe1 (by simp), hω]
    refine (orderOf_eq_iff (by decide : 0 < 2)).mpr ⟨by norm_num, fun k hk hkpos ↦ ?_⟩
    have hk1 : k = 1 := by omega
    subst hk1
    simpa using neg_one_ne_one_zmod hpe3
  have h2_val : pisanoRank K 1 (p ^ e) % 4 = 2 → pisanoOrder K 1 (p ^ e) = 1 := by
    intro hmod
    have ht : pisanoRank K 1 (p ^ e) = 2 * (pisanoRank K 1 (p ^ e) / 2) := by omega
    have hodd_t : Odd (pisanoRank K 1 (p ^ e) / 2) := ⟨pisanoRank K 1 (p ^ e) / 4, by omega⟩
    have hω := pisanoResidue_kFib_of_even_pisanoRank_odd_prime_pow (K := K) hp hp2 he ht
    rw [hodd_t.add_one.neg_one_pow] at hω
    rw [pisanoOrder_eq_orderOf_pisanoResidue hpe1 (by simp), hω, orderOf_one]
  have hm0 : pisanoRank K 1 (p ^ e) % 4 = 0 ∨ pisanoRank K 1 (p ^ e) % 4 = 1 ∨
      pisanoRank K 1 (p ^ e) % 4 = 2 ∨ pisanoRank K 1 (p ^ e) % 4 = 3 := by omega
  rcases hm0 with hm | hm | hm | hm
  · have hb := h0_val hm
    refine ⟨⟨fun _ ↦ by omega, fun ho ↦ ?_⟩, ⟨fun _ ↦ hm, fun _ ↦ hb⟩,
      ⟨fun _ ↦ by omega, fun h2 ↦ by omega⟩⟩
    have := hodd_val ho; omega
  · have ho : Odd (pisanoRank K 1 (p ^ e)) := ⟨pisanoRank K 1 (p ^ e) / 4 * 2, by omega⟩
    have hb := hodd_val ho
    exact ⟨⟨fun _ ↦ ho, fun _ ↦ hb⟩, ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩,
      ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩⟩
  · have hb := h2_val hm
    refine ⟨⟨fun _ ↦ by omega, fun ho ↦ ?_⟩, ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩,
      ⟨fun _ ↦ hm, fun _ ↦ hb⟩⟩
    have := hodd_val ho; omega
  · have ho : Odd (pisanoRank K 1 (p ^ e)) := ⟨pisanoRank K 1 (p ^ e) / 4 * 2 + 1, by omega⟩
    have hb := hodd_val ho
    exact ⟨⟨fun _ ↦ ho, fun _ ↦ hb⟩, ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩,
      ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩⟩

/-- Wyler's odd-prime-power order-`4` criterion: for an odd prime `p` (`p ≠ 2`) and `1 ≤ e`,
`pisanoOrder K 1 (p ^ e) = 4 ↔ Odd (pisanoRank K 1 (p ^ e))`. -/
theorem pisanoOrder_kFib_odd_prime_pow_eq_four_iff {K : ℤ} {p e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    pisanoOrder K 1 (p ^ e) = 4 ↔ Odd (pisanoRank K 1 (p ^ e)) :=
  (pisanoOrder_kFib_odd_prime_pow_iff_triple hp hp2 he).1

/-- Wyler's odd-prime-power order-`2` criterion: for an odd prime `p` (`p ≠ 2`) and `1 ≤ e`,
`pisanoOrder K 1 (p ^ e) = 2 ↔ pisanoRank K 1 (p ^ e) % 4 = 0`. -/
theorem pisanoOrder_kFib_odd_prime_pow_eq_two_iff {K : ℤ} {p e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    pisanoOrder K 1 (p ^ e) = 2 ↔ pisanoRank K 1 (p ^ e) % 4 = 0 :=
  (pisanoOrder_kFib_odd_prime_pow_iff_triple hp hp2 he).2.1

/-- Wyler's odd-prime-power order-`1` criterion: for an odd prime `p` (`p ≠ 2`) and `1 ≤ e`,
`pisanoOrder K 1 (p ^ e) = 1 ↔ pisanoRank K 1 (p ^ e) % 4 = 2`. -/
theorem pisanoOrder_kFib_odd_prime_pow_eq_one_iff {K : ℤ} {p e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    pisanoOrder K 1 (p ^ e) = 1 ↔ pisanoRank K 1 (p ^ e) % 4 = 2 :=
  (pisanoOrder_kFib_odd_prime_pow_iff_triple hp hp2 he).2.2

/-- Wyler's odd-prime order-`4` criterion: for an odd prime `p` (`p ≠ 2`),
`pisanoOrder K 1 p = 4 ↔ Odd (pisanoRank K 1 p)`. -/
theorem pisanoOrder_kFib_odd_prime_eq_four_iff {K : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    pisanoOrder K 1 p = 4 ↔ Odd (pisanoRank K 1 p) := by
  simpa using pisanoOrder_kFib_odd_prime_pow_eq_four_iff (K := K) hp hp2 (e := 1) le_rfl

/-- Wyler's odd-prime order-`2` criterion: for an odd prime `p` (`p ≠ 2`),
`pisanoOrder K 1 p = 2 ↔ pisanoRank K 1 p % 4 = 0`. -/
theorem pisanoOrder_kFib_odd_prime_eq_two_iff {K : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    pisanoOrder K 1 p = 2 ↔ pisanoRank K 1 p % 4 = 0 := by
  simpa using pisanoOrder_kFib_odd_prime_pow_eq_two_iff (K := K) hp hp2 (e := 1) le_rfl

/-- Wyler's odd-prime order-`1` criterion: for an odd prime `p` (`p ≠ 2`),
`pisanoOrder K 1 p = 1 ↔ pisanoRank K 1 p % 4 = 2`. -/
theorem pisanoOrder_kFib_odd_prime_eq_one_iff {K : ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    pisanoOrder K 1 p = 1 ↔ pisanoRank K 1 p % 4 = 2 := by
  simpa using pisanoOrder_kFib_odd_prime_pow_eq_one_iff (K := K) hp hp2 (e := 1) le_rfl

end RenaultAndWyler

/-! ### Non-vacuity and concrete examples -/

section Examples

private lemma pisanoRank_eq_of_bounds {a b : ℤ} {m k : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) (hk : 1 ≤ k)
    (h0 : (horadam (0 : ℤ) 1 a b k : ZMod m) = 0)
    (hneq : ∀ j : Fin k, 1 ≤ j.val → (horadam (0 : ℤ) 1 a b j.val : ZMod m) ≠ 0) :
    pisanoRank a b m = k := by
  refine le_antisymm (pisanoRank_le_of_eq_zero hm hb hk h0) ?_
  by_contra! hlt
  have hpos := pisanoRank_pos (a := a) hm hb
  exact hneq ⟨pisanoRank a b m, hlt⟩ hpos (horadam_pisanoRank_zmod hm hb)

-- Fibonacci modulo `5`: `pisanoRank 1 1 5 = 5`, `pisanoResidue 1 1 5 = 3`,
-- `pisanoOrder 1 1 5 = 4`, and `pisanoPeriod 1 1 5 = 20`.
example :
    pisanoRank 1 1 5 = 5 ∧ pisanoResidue 1 1 5 = 3 ∧
      pisanoOrder 1 1 5 = 4 ∧ pisanoPeriod 1 1 5 = 20 := by
  have hrk : pisanoRank 1 1 5 = 5 :=
    pisanoRank_eq_of_bounds (by decide) (by decide) (by decide) (by decide) (by decide)
  have hres : pisanoResidue 1 1 5 = 3 := by
    rw [pisanoResidue_def, hrk]
    decide
  have hord : pisanoOrder 1 1 5 = 4 := by
    rw [pisanoOrder_kFib_odd_prime_eq_four_iff (by decide) (by decide), hrk]
    decide
  have hpi : pisanoPeriod 1 1 5 = 20 := by
    rw [pisanoPeriod_eq_pisanoRank_mul_pisanoOrder, hrk, hord]
  exact ⟨hrk, hres, hord, hpi⟩

-- Pell (`K = 2`) sequence modulo `7`: `pisanoRank 2 1 7 = 6`, `pisanoResidue 2 1 7 = 1`,
-- `pisanoOrder 2 1 7 = 1`, and `pisanoPeriod 2 1 7 = 6`.
example :
    pisanoRank 2 1 7 = 6 ∧ pisanoResidue 2 1 7 = 1 ∧
      pisanoOrder 2 1 7 = 1 ∧ pisanoPeriod 2 1 7 = 6 := by
  have hrk : pisanoRank 2 1 7 = 6 :=
    pisanoRank_eq_of_bounds (by decide) (by decide) (by decide) (by decide) (by decide)
  have hres : pisanoResidue 2 1 7 = 1 := by
    rw [pisanoResidue_def, hrk]
    decide
  have hord : pisanoOrder 2 1 7 = 1 := by
    rw [pisanoOrder_kFib_odd_prime_eq_one_iff (by decide) (by decide), hrk]
  have hpi : pisanoPeriod 2 1 7 = 6 := by
    rw [pisanoPeriod_eq_pisanoRank_mul_pisanoOrder, hrk, hord, mul_one]
  exact ⟨hrk, hres, hord, hpi⟩

-- Non-unit `(a, b) = (4, -1)` examples at `m = 3` (`α = 3, ω = 2, β = 2, π = 6`) and `m = 6`
-- (`α = 6, ω = 1, β = 1, π = 6`), exercising Renault/Wyler doubling and LCM decomposition.
example :
    (pisanoRank 4 (-1) 3 = 3 ∧ pisanoResidue 4 (-1) 3 = 2 ∧
      pisanoOrder 4 (-1) 3 = 2 ∧ pisanoPeriod 4 (-1) 3 = 6) ∧
    (pisanoRank 4 (-1) 6 = 6 ∧ pisanoResidue 4 (-1) 6 = 1 ∧
      pisanoOrder 4 (-1) 6 = 1 ∧ pisanoPeriod 4 (-1) 6 = 6) := by
  have hrk2 : pisanoRank 4 (-1) 2 = 2 :=
    pisanoRank_eq_of_bounds (by decide) (by decide) (by decide) (by decide) (by decide)
  have hres2 : pisanoResidue 4 (-1) 2 = 1 := by rw [pisanoResidue_def, hrk2]; decide
  have hord2 : pisanoOrder 4 (-1) 2 = 1 := by
    rw [pisanoOrder_eq_orderOf_pisanoResidue (by decide) (by decide), hres2, orderOf_one]
  have hpi2 : pisanoPeriod 4 (-1) 2 = 2 := by
    rw [pisanoPeriod_eq_pisanoRank_mul_pisanoOrder, hrk2, hord2, mul_one]
  have hrk3 : pisanoRank 4 (-1) 3 = 3 :=
    pisanoRank_eq_of_bounds (by decide) (by decide) (by decide) (by decide) (by decide)
  have hres3 : pisanoResidue 4 (-1) 3 = 2 := by rw [pisanoResidue_def, hrk3]; decide
  have hord3 : pisanoOrder 4 (-1) 3 = 2 := by
    rw [pisanoOrder_eq_orderOf_pisanoResidue (by decide) (by decide), hres3]
    refine (orderOf_eq_iff (by decide : 0 < 2)).mpr ⟨by decide, fun k hk hkpos ↦ ?_⟩
    have hk1 : k = 1 := by omega
    subst hk1; decide
  have hpi3 : pisanoPeriod 4 (-1) 3 = 6 := by
    rw [pisanoPeriod_eq_pisanoRank_mul_pisanoOrder, hrk3, hord3]
  have hrk6 : pisanoRank 4 (-1) 6 = 6 := by
    have hl := pisanoRank_lcm (a := 4) (b := -1) (m₁ := 2) (m₂ := 3)
      (by decide) (by decide) (by decide) (by decide)
    rw [hrk2, hrk3] at hl
    simpa [show Nat.lcm 2 3 = 6 by decide] using hl
  have hpi6 : pisanoPeriod 4 (-1) 6 = 6 := by
    have hl := pisanoPeriod_lcm (a := 4) (b := -1) (m₁ := 2) (m₂ := 3)
      (by decide) (by decide) (by decide) (by decide)
    rw [hpi2, hpi3] at hl
    simpa [show Nat.lcm 2 3 = 6 by decide, show Nat.lcm 2 6 = 6 by decide] using hl
  have hres6 : pisanoResidue 4 (-1) 6 = 1 := by rw [pisanoResidue_def, hrk6]; decide
  have hord6 : pisanoOrder 4 (-1) 6 = 1 := by
    rw [pisanoOrder_eq_div (by decide) (by decide), hpi6, hrk6]
  exact ⟨⟨hrk3, hres3, hord3, hpi3⟩, ⟨hrk6, hres6, hord6, hpi6⟩⟩

end Examples

end PaperLib.LinearRecurrence
