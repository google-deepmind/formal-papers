module

public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.SmoothNumbers

import Mathlib.RingTheory.Radical.NatInt
import TauCeti.NumberTheory.LcmUpto

/-!
# Smooth Numbers, Powersmoothness, Radical Partitions, and Smooth Reciprocal Sums

This module develops foundational arithmetic properties of $B$-smooth, $B_1$-powersmooth, and
$R$-radical-smooth natural numbers on top of `Mathlib.NumberTheory.SmoothNumbers` and
`TauCeti.NumberTheory.LcmUpto`, following:
* $B$-smooth positive integers `Nat.smoothNumbers (B + 1)` characterized via prime divisors,
  `Nat.primesLE B`, `Nat.factoredNumbers`, and the greatest prime factor `Nat.maxPrimeFac`;
* $B_1$-powersmooth positive integers (`Nat.IsPowerSmooth`), closure under divisors and
  monotonicity in the bound, and equivalences (`List.TFAE`) with divisibility into the stage-one
  least common multiple multiplier `Nat.lcmUpto B₁`, prime-power divisors, and `p`-primary parts
  `ordProj[p] m`, together with concrete separation witnesses distinguishing smoothness from
  powersmoothness;
* $R$-radical-smooth integers (`Nat.IsRadicalSmooth`), their five-way equivalence (`List.TFAE`)
  with prime-factor inclusion, `Nat.factoredNumbers R.primeFactors`, and divisibility of
  `UniqueFactorizationMonoid.radical`, and the unique canonical factorization
  `h = radicalPart R h * radicalCoprimePart R h` into $R$-radical-smooth and $R$-coprime factors;
* bounded intervals of $R$-radical-smooth integers (`Nat.radicalSmoothIcc`) and $P$-factored
  integers (`Nat.factoredNumbersIcc`), the smooth divisor reciprocal square-root sum
  `Nat.smoothReciprocalSum`, and finite Euler-product upper bounds for reciprocal power sums.

## Main declarations

- `Nat.primesBelow_add_one`, `Nat.mem_smoothNumbers_succ_iff`,
  `Nat.mem_smoothNumbers_succ_iff_primeFactors_subset`,
  `Nat.smoothNumbers_succ_eq_factoredNumbers_primesLE`,
  `Nat.mem_smoothNumbers_succ_iff_maxPrimeFac_le`: characterizations of $B$-smooth positive
  integers $m \in \mathcal{S}(B + 1)$
- `Nat.IsPowerSmooth`, `Nat.IsPowerSmooth.dvd_lcmUpto`, `Nat.isPowerSmooth_iff_dvd_lcmUpto`,
  `Nat.isPowerSmooth_tfae`, `Nat.prime_pow_log_dvd_lcmUpto`: $B_1$-powersmoothness and stage-one
  `Nat.lcmUpto` divisibility characterizations
- `Nat.IsRadicalSmooth`, `Nat.isRadicalSmooth_tfae`, `Nat.radicalPart`,
  `Nat.radicalCoprimePart`, `Nat.radicalPart_mul_radicalCoprimePart`,
  `Nat.eq_radicalPart_and_radicalCoprimePart_of_mul_eq`: $R$-radical-smoothness and unique
  canonical factorization into $R$-radical-smooth and $R$-coprime parts
- `Nat.radicalSmoothIcc`, `Nat.factoredNumbersIcc`, `Nat.smoothReciprocalSum`,
  `Nat.sum_factoredNumbersIcc_rpow_neg_le_prod`,
  `Nat.sum_radicalSmoothIcc_rpow_neg_le_prod_inv_one_sub`,
  `Nat.smoothReciprocalSum_le_prod_inv_one_sub`: bounded smooth intervals, smooth reciprocal sums,
  and finite Euler-product upper bounds

## References

* Victor Y. Wang, *Prime Hasse principles via Diophantine second moments*, arXiv:2304.08674
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open UniqueFactorizationMonoid

namespace Nat

/-! ### `B`-Smooth Positive Integers and Greatest Prime Factor Characterizations -/

section SmoothNumbers

/-- The finite set of primes strictly below `B + 1` coincides with `Nat.primesLE B`. -/
@[simp]
theorem primesBelow_add_one (B : ℕ) : (B + 1).primesBelow = B.primesLE :=
  rfl

/-- A natural number `m` belongs to `Nat.smoothNumbers (B + 1)` (i.e., is `B`-smooth) if and only
if `0 < m` and every prime divisor `p ∣ m` satisfies `p ≤ B`. -/
theorem mem_smoothNumbers_succ_iff {B m : ℕ} :
    m ∈ Nat.smoothNumbers (B + 1) ↔ 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ≤ B := by
  refine ⟨fun hm ↦ ⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hm), fun p hp hpm ↦
      Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp hm p hp hpm)⟩,
    fun ⟨_, h⟩ ↦ Nat.mem_smoothNumbers'.mpr fun p hp hpm ↦ Nat.lt_succ_of_le (h p hp hpm)⟩

/-- The set `Nat.smoothNumbers (B + 1)` of `B`-smooth positive integers coincides with the set of
`B.primesLE`-factored numbers `Nat.factoredNumbers B.primesLE`. -/
theorem smoothNumbers_succ_eq_factoredNumbers_primesLE (B : ℕ) :
    Nat.smoothNumbers (B + 1) = Nat.factoredNumbers B.primesLE := by
  rw [Nat.smoothNumbers_eq_factoredNumbers_primesBelow, primesBelow_add_one]

/-- A natural number `m` belongs to `Nat.smoothNumbers (B + 1)` if and only if `m ≠ 0` and every
prime factor of `m` lies in `Nat.primesLE B`. -/
theorem mem_smoothNumbers_succ_iff_primeFactors_subset {B m : ℕ} :
    m ∈ Nat.smoothNumbers (B + 1) ↔ m ≠ 0 ∧ m.primeFactors ⊆ B.primesLE := by
  rw [smoothNumbers_succ_eq_factoredNumbers_primesLE,
    Nat.mem_factoredNumbers_iff_primeFactors_subset]

/-- For `1 ≤ B`, a natural number `m` belongs to `Nat.smoothNumbers (B + 1)` if and only if
`m ≠ 0` and its greatest prime factor `m.maxPrimeFac` is at most `B`. -/
theorem mem_smoothNumbers_succ_iff_maxPrimeFac_le {B m : ℕ} (hB : 1 ≤ B) :
    m ∈ Nat.smoothNumbers (B + 1) ↔ m ≠ 0 ∧ m.maxPrimeFac ≤ B := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [mem_smoothNumbers]
  rcases eq_or_ne m 1 with rfl | hm1
  · simp [mem_smoothNumbers, hB]
  · have hm_gt : 1 < m := by omega
    rw [mem_smoothNumbers_succ_iff, maxPrimeFac_le_iff hm_gt]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨hm0, h⟩, fun ⟨_, h⟩ ↦ ⟨Nat.pos_of_ne_zero hm0, h⟩⟩

/-- Every element of `Nat.smoothNumbers k` is strictly positive. -/
theorem pos_of_mem_smoothNumbers {k m : ℕ} (hm : m ∈ Nat.smoothNumbers k) : 0 < m :=
  Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hm)

/-- Every positive integer `m` with `0 < m ≤ B` belongs to `Nat.smoothNumbers (B + 1)`. -/
theorem mem_smoothNumbers_succ_of_le {B m : ℕ} (hm0 : 0 < m) (hmB : m ≤ B) :
    m ∈ Nat.smoothNumbers (B + 1) :=
  Nat.mem_smoothNumbers_of_lt hm0 (Nat.lt_succ_of_le hmB)

end SmoothNumbers

/-! ### Powersmooth Positive Integers and Stage-One `Nat.lcmUpto` Multipliers -/

section PowerSmooth

/-- A natural number `m` is `B₁`-*powersmooth* (`Nat.IsPowerSmooth B₁ m`) if `0 < m` and every
prime-power divisor `p ^ e ∣ m` (with `p` prime and `e : ℕ`) satisfies `p ^ e ≤ B₁`. -/
def IsPowerSmooth (B₁ m : ℕ) : Prop :=
  0 < m ∧ ∀ p e : ℕ, p.Prime → p ^ e ∣ m → p ^ e ≤ B₁

/-- Explicit definition of `Nat.IsPowerSmooth`. -/
theorem isPowerSmooth_def (B₁ m : ℕ) :
    IsPowerSmooth B₁ m = (0 < m ∧ ∀ p e : ℕ, p.Prime → p ^ e ∣ m → p ^ e ≤ B₁) :=
  rfl

/-- Equivalence characterization of `Nat.IsPowerSmooth`: `m` is `B₁`-powersmooth if and only if
`0 < m` and every prime-power divisor `p ^ e ∣ m` satisfies `p ^ e ≤ B₁`. -/
@[simp, grind =]
theorem isPowerSmooth_iff {B₁ m : ℕ} :
    IsPowerSmooth B₁ m ↔ 0 < m ∧ ∀ p e : ℕ, p.Prime → p ^ e ∣ m → p ^ e ≤ B₁ :=
  Iff.rfl

/-- Every `B₁`-powersmooth integer is strictly positive. -/
theorem IsPowerSmooth.pos {B₁ m : ℕ} (hm : IsPowerSmooth B₁ m) : 0 < m :=
  hm.1

/-- Every `B₁`-powersmooth integer is `B₁`-smooth (`m ∈ Nat.smoothNumbers (B₁ + 1)`). -/
theorem IsPowerSmooth.mem_smoothNumbers_succ {B₁ m : ℕ} (hm : IsPowerSmooth B₁ m) :
    m ∈ Nat.smoothNumbers (B₁ + 1) := by
  rw [mem_smoothNumbers_succ_iff]
  refine ⟨hm.1, fun p hp hpm ↦ ?_⟩
  simpa using hm.2 p 1 hp (by simpa using hpm)

/-- Any divisor of a `B₁`-powersmooth integer is `B₁`-powersmooth. -/
theorem IsPowerSmooth.of_dvd {B₁ m d : ℕ} (hm : IsPowerSmooth B₁ m) (hdm : d ∣ m) :
    IsPowerSmooth B₁ d :=
  ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hm.1.ne' hdm),
    fun p e hp hpd ↦ hm.2 p e hp (hpd.trans hdm)⟩

/-- Powersmoothness is monotone in the bound `B₁`. -/
theorem IsPowerSmooth.mono {B₁ B₂ m : ℕ} (hB : B₁ ≤ B₂) (hm : IsPowerSmooth B₁ m) :
    IsPowerSmooth B₂ m :=
  ⟨hm.1, fun p e hp hpm ↦ (hm.2 p e hp hpm).trans hB⟩

/-- The integer `1` is `B₁`-powersmooth for every `B₁ ≥ 1`. -/
theorem isPowerSmooth_one {B₁ : ℕ} (hB : 1 ≤ B₁) : IsPowerSmooth B₁ 1 :=
  ⟨Nat.zero_lt_one, fun _ _ _ hpe ↦ (Nat.le_of_dvd Nat.zero_lt_one hpe).trans hB⟩

/-- For every prime `p ≤ B₁`, the maximal prime power `p ^ Nat.log p B₁` at most `B₁` divides
`B₁.lcmUpto`. -/
theorem prime_pow_log_dvd_lcmUpto {B₁ p : ℕ} (hp : p.Prime) (hpB : p ≤ B₁) :
    p ^ Nat.log p B₁ ∣ B₁.lcmUpto := by
  have hB_ne : B₁ ≠ 0 := by
    have := hp.pos
    omega
  exact Nat.dvd_lcmUpto (pow_pos hp.pos _) (Nat.pow_log_le_self p hB_ne)

/-- Every `B₁`-powersmooth integer divides the stage-one multiplier `B₁.lcmUpto`. -/
theorem IsPowerSmooth.dvd_lcmUpto {B₁ m : ℕ} (hm : IsPowerSmooth B₁ m) :
    m ∣ B₁.lcmUpto := by
  rw [dvd_lcmUpto_iff]
  intro q hq hqm
  obtain ⟨p, e, hp, _, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  exact hm.2 p e hp hqm

/-- For `1 ≤ B₁`, an integer `m` is `B₁`-powersmooth if and only if `m` divides `B₁.lcmUpto`. -/
theorem isPowerSmooth_iff_dvd_lcmUpto {B₁ m : ℕ} (hB : 1 ≤ B₁) :
    IsPowerSmooth B₁ m ↔ m ∣ B₁.lcmUpto := by
  refine ⟨IsPowerSmooth.dvd_lcmUpto, fun h ↦ ?_⟩
  have hm0 : 0 < m := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (lcmUpto_ne_zero B₁) h)
  refine ⟨hm0, fun p e hp hpe ↦ ?_⟩
  rcases eq_or_ne e 0 with rfl | he
  · simpa using hB
  · exact dvd_lcmUpto_iff.mp h (p ^ e) (hp.prime.isPrimePow.pow he) hpe

/-- Four-way equivalence for `B₁`-powersmoothness (`1 ≤ B₁`):
1. `IsPowerSmooth B₁ m`;
2. `m ∣ B₁.lcmUpto`;
3. every prime-power divisor `q` of `m` satisfies `q ≤ B₁`;
4. `m ≠ 0` and every prime divisor `p ∣ m` has `p`-primary part `ordProj[p] m ≤ B₁`. -/
theorem isPowerSmooth_tfae {B₁ : ℕ} (hB : 1 ≤ B₁) (m : ℕ) :
    List.TFAE [IsPowerSmooth B₁ m, m ∣ B₁.lcmUpto, ∀ q, IsPrimePow q → q ∣ m → q ≤ B₁,
      m ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ m → ordProj[p] m ≤ B₁] := by
  tfae_have 1 ↔ 2 := isPowerSmooth_iff_dvd_lcmUpto hB
  tfae_have 2 ↔ 3 := dvd_lcmUpto_iff
  tfae_have 2 ↔ 4 := dvd_lcmUpto_iff_ordProj_le
  tfae_finish

/-- Concrete non-vacuity witness: `4` is `5`-powersmooth. -/
theorem isPowerSmooth_five_four : IsPowerSmooth 5 4 :=
  (isPowerSmooth_iff_dvd_lcmUpto (by decide)).mpr (Nat.dvd_lcmUpto (by decide) (by decide))

/-- Concrete witness: `8` is `5`-smooth (`8 ∈ Nat.smoothNumbers 6`). -/
theorem mem_smoothNumbers_six_eight : 8 ∈ Nat.smoothNumbers 6 := by
  have h8 : (8 : ℕ) = 2 ^ 3 * 1 := by rfl
  rw [h8]
  exact Nat.smoothNumbers_mono (by decide : 3 ≤ 6)
    (Nat.pow_mul_mem_smoothNumbers (by decide) 3
      (Nat.mem_smoothNumbers_of_lt (by decide) (by decide)))

/-- Separation witness between smoothness and powersmoothness: `8` is `5`-smooth
(`mem_smoothNumbers_six_eight`) but not `5`-powersmooth because `2 ^ 3 = 8 > 5`. -/
theorem not_isPowerSmooth_five_eight : ¬ IsPowerSmooth 5 8 := by
  rw [isPowerSmooth_iff]
  rintro ⟨_, h⟩
  have h8 : 2 ^ 3 ≤ 5 := h 2 3 Nat.prime_two dvd_rfl
  omega

end PowerSmooth

/-! ### Radical-Smooth Integers and Canonical Radical-Coprime Factorization -/

section RadicalSmooth

/-- A natural number `e` is `R`-*radical-smooth* (`Nat.IsRadicalSmooth R e`) if every prime divisor
of `e` also divides `R`. -/
def IsRadicalSmooth (R e : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ e → p ∣ R

/-- Explicit definition of `Nat.IsRadicalSmooth`. -/
theorem isRadicalSmooth_def (R e : ℕ) :
    IsRadicalSmooth R e = ∀ p : ℕ, p.Prime → p ∣ e → p ∣ R :=
  rfl

/-- Equivalence characterization of `Nat.IsRadicalSmooth`: `e` is `R`-radical-smooth if and only
if every prime divisor of `e` divides `R`. -/
@[grind =]
theorem isRadicalSmooth_iff {R e : ℕ} :
    IsRadicalSmooth R e ↔ ∀ p : ℕ, p.Prime → p ∣ e → p ∣ R :=
  Iff.rfl

/-- `1` is `R`-radical-smooth for every modulus `R`. -/
@[simp]
theorem isRadicalSmooth_one (R : ℕ) : IsRadicalSmooth R 1 := by
  intro p hp hdiv
  exact absurd (Nat.dvd_one.mp hdiv) hp.ne_one

/-- Every natural number `R` is radical-smooth with respect to itself. -/
theorem isRadicalSmooth_self (R : ℕ) : IsRadicalSmooth R R :=
  fun _ _ h ↦ h

/-- Any divisor of an `R`-radical-smooth integer is `R`-radical-smooth. -/
theorem IsRadicalSmooth.of_dvd {R e d : ℕ} (he : IsRadicalSmooth R e) (hde : d ∣ e) :
    IsRadicalSmooth R d :=
  fun p hp hpd ↦ he p hp (hpd.trans hde)

/-- The product of two `R`-radical-smooth integers is `R`-radical-smooth. -/
theorem IsRadicalSmooth.mul {R a b : ℕ} (ha : IsRadicalSmooth R a) (hb : IsRadicalSmooth R b) :
    IsRadicalSmooth R (a * b) := by
  intro p hp hpab
  rcases hp.dvd_mul.mp hpab with hpa | hpb
  · exact ha p hp hpa
  · exact hb p hp hpb

/-- Any power `e ^ k` of an `R`-radical-smooth integer `e` is `R`-radical-smooth. -/
theorem IsRadicalSmooth.pow {R e : ℕ} (he : IsRadicalSmooth R e) (k : ℕ) :
    IsRadicalSmooth R (e ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact isRadicalSmooth_one R
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul he

/-- For nonzero `R` and `e`, `e` is `R`-radical-smooth if and only if
`e.primeFactors ⊆ R.primeFactors`. -/
theorem isRadicalSmooth_iff_primeFactors_subset {R e : ℕ} (hR : R ≠ 0) (he : e ≠ 0) :
    IsRadicalSmooth R e ↔ e.primeFactors ⊆ R.primeFactors := by
  refine ⟨fun h p hp ↦ ?_, fun h p hp hpe ↦ ?_⟩
  · rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, h p hp.1 hp.2.1, hR⟩
  · exact Nat.dvd_of_mem_primeFactors (h (Nat.mem_primeFactors.mpr ⟨hp, hpe, he⟩))

/-- For nonzero `R` and `e`, `e` is `R`-radical-smooth if and only if `e` belongs to
`Nat.factoredNumbers R.primeFactors`. -/
theorem isRadicalSmooth_iff_mem_factoredNumbers {R e : ℕ} (hR : R ≠ 0) (he : e ≠ 0) :
    IsRadicalSmooth R e ↔ e ∈ Nat.factoredNumbers R.primeFactors := by
  rw [isRadicalSmooth_iff_primeFactors_subset hR he,
    Nat.mem_factoredNumbers_iff_primeFactors_subset, and_iff_right he]

/-- For nonzero `R` and `e`, `e` is `R`-radical-smooth if and only if `radical e ∣ radical R`. -/
theorem isRadicalSmooth_iff_radical_dvd_radical {R e : ℕ} (hR : R ≠ 0) (he : e ≠ 0) :
    IsRadicalSmooth R e ↔ radical e ∣ radical R := by
  rw [isRadicalSmooth_iff_primeFactors_subset hR he,
    ← UniqueFactorizationMonoid.primeFactors_eq_natPrimeFactors,
    ← radical_dvd_radical_iff_primeFactors_subset_primeFactors]

/-- For nonzero `R` and `e`, `e` is `R`-radical-smooth if and only if `radical e ∣ R`. -/
theorem isRadicalSmooth_iff_radical_dvd {R e : ℕ} (hR : R ≠ 0) (he : e ≠ 0) :
    IsRadicalSmooth R e ↔ radical e ∣ R := by
  rw [isRadicalSmooth_iff_primeFactors_subset hR he, Nat.radical_dvd_iff hR]

/-- Five-way equivalence for `R`-radical-smoothness when `R ≠ 0` and `e ≠ 0`:
1. `IsRadicalSmooth R e`;
2. `e.primeFactors ⊆ R.primeFactors`;
3. `e ∈ Nat.factoredNumbers R.primeFactors`;
4. `radical e ∣ radical R`;
5. `radical e ∣ R`. -/
theorem isRadicalSmooth_tfae {R e : ℕ} (hR : R ≠ 0) (he : e ≠ 0) :
    List.TFAE [IsRadicalSmooth R e, e.primeFactors ⊆ R.primeFactors,
      e ∈ Nat.factoredNumbers R.primeFactors, radical e ∣ radical R, radical e ∣ R] := by
  tfae_have 1 ↔ 2 := isRadicalSmooth_iff_primeFactors_subset hR he
  tfae_have 1 ↔ 3 := isRadicalSmooth_iff_mem_factoredNumbers hR he
  tfae_have 1 ↔ 4 := isRadicalSmooth_iff_radical_dvd_radical hR he
  tfae_have 1 ↔ 5 := isRadicalSmooth_iff_radical_dvd hR he
  tfae_finish

/-- Positive witness: `12` is `6`-radical-smooth (even though `12` does not divide `6`). -/
theorem isRadicalSmooth_six_twelve : IsRadicalSmooth 6 12 := by
  have h2 : IsRadicalSmooth 6 2 := (isRadicalSmooth_self 6).of_dvd (by decide)
  have h6 : IsRadicalSmooth 6 6 := isRadicalSmooth_self 6
  simpa using h2.mul h6

/-- Negative witness: `10` is not `6`-radical-smooth because `5 ∣ 10` while `¬ 5 ∣ 6`. -/
theorem not_isRadicalSmooth_six_ten : ¬ IsRadicalSmooth 6 10 := by
  rw [isRadicalSmooth_iff]
  intro h
  have h5 : 5 ∣ 6 := h 5 (by decide) (by decide)
  omega

/-- The `R`-radical-smooth part $h_R$ of a natural number `h`, defined as the product of the
`p`-primary factors `p ^ (h.factorization p)` over all prime factors `p` of `h` dividing `R`. -/
def radicalPart (R h : ℕ) : ℕ :=
  ∏ p ∈ h.primeFactors with p ∣ R, p ^ (h.factorization p)

/-- Explicit definition of `Nat.radicalPart`. -/
theorem radicalPart_def (R h : ℕ) :
    radicalPart R h = ∏ p ∈ h.primeFactors with p ∣ R, p ^ (h.factorization p) :=
  rfl

/-- The `R`-radical-smooth part of `0` is `1`. -/
@[simp]
theorem radicalPart_zero (R : ℕ) : radicalPart R 0 = 1 := by
  simp [radicalPart]

/-- The `R`-radical-smooth part of `1` is `1`. -/
@[simp]
theorem radicalPart_one (R : ℕ) : radicalPart R 1 = 1 := by
  simp [radicalPart]

/-- The `R`-coprime part $h_R^\perp$ of a natural number `h`, defined as the product of the
`p`-primary factors `p ^ (h.factorization p)` over all prime factors `p` of `h` not dividing `R`. -/
def radicalCoprimePart (R h : ℕ) : ℕ :=
  ∏ p ∈ h.primeFactors with ¬ p ∣ R, p ^ (h.factorization p)

/-- Explicit definition of `Nat.radicalCoprimePart`. -/
theorem radicalCoprimePart_def (R h : ℕ) :
    radicalCoprimePart R h = ∏ p ∈ h.primeFactors with ¬ p ∣ R, p ^ (h.factorization p) :=
  rfl

/-- The `R`-coprime part of `0` is `1`. -/
@[simp]
theorem radicalCoprimePart_zero (R : ℕ) : radicalCoprimePart R 0 = 1 := by
  simp [radicalCoprimePart]

/-- The `R`-coprime part of `1` is `1`. -/
@[simp]
theorem radicalCoprimePart_one (R : ℕ) : radicalCoprimePart R 1 = 1 := by
  simp [radicalCoprimePart]

/-- The `R`-radical-smooth part `radicalPart R h` is strictly positive for all `R, h : ℕ`. -/
theorem radicalPart_pos (R h : ℕ) : 0 < radicalPart R h :=
  Finset.prod_pos fun p hp ↦
    pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)) _

/-- The `R`-coprime part `radicalCoprimePart R h` is strictly positive for all `R, h : ℕ`. -/
theorem radicalCoprimePart_pos (R h : ℕ) : 0 < radicalCoprimePart R h :=
  Finset.prod_pos fun p hp ↦
    pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)) _

/-- Every nonzero natural number `h` factors as the product of its `R`-radical-smooth part
`radicalPart R h` and its `R`-coprime part `radicalCoprimePart R h`. -/
theorem radicalPart_mul_radicalCoprimePart (R : ℕ) {h : ℕ} (hh : h ≠ 0) :
    radicalPart R h * radicalCoprimePart R h = h := by
  rw [radicalPart, radicalCoprimePart, Finset.prod_filter_mul_prod_filter_not]
  exact Nat.prod_factorization_pow_eq_self hh

/-- For all `R, h : ℕ`, `radicalPart R h` divides `h`. -/
theorem radicalPart_dvd (R h : ℕ) : radicalPart R h ∣ h := by
  rcases eq_or_ne h 0 with rfl | hh
  · exact dvd_zero _
  · exact ⟨radicalCoprimePart R h, (radicalPart_mul_radicalCoprimePart R hh).symm⟩

/-- For all `R, h : ℕ`, `radicalCoprimePart R h` divides `h`. -/
theorem radicalCoprimePart_dvd (R h : ℕ) : radicalCoprimePart R h ∣ h := by
  rcases eq_or_ne h 0 with rfl | hh
  · exact dvd_zero _
  · exact ⟨radicalPart R h, by rw [mul_comm, radicalPart_mul_radicalCoprimePart R hh]⟩

/-- For all `R, h : ℕ`, `radicalPart R h` is `R`-radical-smooth. -/
theorem isRadicalSmooth_radicalPart (R h : ℕ) : IsRadicalSmooth R (radicalPart R h) := by
  intro q hq hqdvd
  rw [radicalPart] at hqdvd
  rcases Prime.dvd_finsetProd_iff hq.prime _ |>.mp hqdvd with ⟨p, hp, hqp⟩
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)
  have hq_eq_p : q = p := (hp_prime.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqp) |>.symm
  exact hq_eq_p ▸ (Finset.mem_filter.mp hp).2

/-- For all `R, h : ℕ`, `radicalCoprimePart R h` is coprime to `R`. -/
theorem coprime_radicalCoprimePart (R h : ℕ) : (radicalCoprimePart R h).Coprime R := by
  refine Nat.coprime_of_dvd fun q hq hqdvd hqR ↦ ?_
  rw [radicalCoprimePart] at hqdvd
  rcases Prime.dvd_finsetProd_iff hq.prime _ |>.mp hqdvd with ⟨p, hp, hqp⟩
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)
  have hq_eq_p : q = p := (hp_prime.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqp) |>.symm
  exact (Finset.mem_filter.mp hp).2 (hq_eq_p ▸ hqR)

/-- For all `R, h : ℕ`, `radicalPart R h` and `radicalCoprimePart R h` are coprime. -/
theorem coprime_radicalPart_radicalCoprimePart (R h : ℕ) :
    (radicalPart R h).Coprime (radicalCoprimePart R h) := by
  refine Nat.coprime_of_dvd fun q hq hq1 hq2 ↦ ?_
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hq2, isRadicalSmooth_radicalPart R h q hq hq1⟩
    (coprime_radicalCoprimePart R h)

/-- Uniqueness of the radical-coprime factorization: if `h ≠ 0` factors as `a * b = h` with
`0 < a`, `IsRadicalSmooth R a`, and `b.Coprime R`, then `a = radicalPart R h` and
`b = radicalCoprimePart R h`. -/
theorem eq_radicalPart_and_radicalCoprimePart_of_mul_eq {R h a b : ℕ}
    (hh : h ≠ 0) (ha0 : 0 < a) (ha : IsRadicalSmooth R a) (hb : b.Coprime R) (hab : a * b = h) :
    a = radicalPart R h ∧ b = radicalCoprimePart R h := by
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hh)
  have ha_eq : a = radicalPart R h := by
    refine Nat.eq_of_factorization_eq ha0.ne' (radicalPart_pos R h).ne' fun p ↦ ?_
    have hmul_fac : h.factorization p = a.factorization p + b.factorization p := by
      rw [← hab, Nat.factorization_mul ha0.ne' hb0, add_apply]
    have hmul_rad : h.factorization p =
        (radicalPart R h).factorization p + (radicalCoprimePart R h).factorization p := by
      conv_lhs => rw [← radicalPart_mul_radicalCoprimePart R hh]
      rw [Nat.factorization_mul (radicalPart_pos R h).ne' (radicalCoprimePart_pos R h).ne',
        add_apply]
    by_cases hp : p.Prime
    · by_cases hpR : p ∣ R
      · have hpb : ¬ p ∣ b := fun hdiv ↦
          Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hdiv, hpR⟩ hb
        have hpc : ¬ p ∣ radicalCoprimePart R h := fun hdiv ↦
          Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hdiv, hpR⟩ (coprime_radicalCoprimePart R h)
        rw [Nat.factorization_eq_zero_of_not_dvd hpb, add_zero] at hmul_fac
        rw [Nat.factorization_eq_zero_of_not_dvd hpc, add_zero] at hmul_rad
        omega
      · have hpa : ¬ p ∣ a := fun hdiv ↦ hpR (ha p hp hdiv)
        have hpr : ¬ p ∣ radicalPart R h := fun hdiv ↦
          hpR (isRadicalSmooth_radicalPart R h p hp hdiv)
        rw [Nat.factorization_eq_zero_of_not_dvd hpa, Nat.factorization_eq_zero_of_not_dvd hpr]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  refine ⟨ha_eq, ?_⟩
  apply Nat.mul_left_cancel (radicalPart_pos R h)
  calc
    radicalPart R h * b = a * b := by rw [ha_eq]
    _ = h := hab
    _ = radicalPart R h * radicalCoprimePart R h := (radicalPart_mul_radicalCoprimePart R hh).symm

end RadicalSmooth

/-! ### Bounded Smooth Intervals, Reciprocal Sums, and Finite Euler Product Bounds -/

section SmoothReciprocalBounds

/-- The finite set $\mathcal{E}(R, H)$ of `R`-radical-smooth positive integers in `{1, ..., H}`. -/
def radicalSmoothIcc (R H : ℕ) : Finset ℕ :=
  (Finset.Icc 1 H).filter (fun e ↦ ∀ p ∈ e.primeFactors, p ∣ R)

/-- Explicit definition of `Nat.radicalSmoothIcc`. -/
theorem radicalSmoothIcc_def (R H : ℕ) :
    radicalSmoothIcc R H = (Finset.Icc 1 H).filter (fun e ↦ ∀ p ∈ e.primeFactors, p ∣ R) :=
  rfl

/-- An integer `e` belongs to `Nat.radicalSmoothIcc R H` if and only if `1 ≤ e ≤ H` and `e` is
`R`-radical-smooth. -/
@[simp, grind =]
theorem mem_radicalSmoothIcc {R H e : ℕ} :
    e ∈ radicalSmoothIcc R H ↔ (1 ≤ e ∧ e ≤ H) ∧ IsRadicalSmooth R e := by
  simp only [radicalSmoothIcc, Finset.mem_filter, Finset.mem_Icc, IsRadicalSmooth]
  refine and_congr_right fun he ↦ ?_
  have he0 : e ≠ 0 := by omega
  exact ⟨fun h p hp hpe ↦ h p (Nat.mem_primeFactors.mpr ⟨hp, hpe, he0⟩),
    fun h p hp ↦ h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩

/-- For `R ≠ 0`, `e ∈ radicalSmoothIcc R H` if and only if `1 ≤ e ≤ H` and
`e.primeFactors ⊆ R.primeFactors`. -/
theorem mem_radicalSmoothIcc_iff_primeFactors_subset {R H e : ℕ} (hR : R ≠ 0) :
    e ∈ radicalSmoothIcc R H ↔ (1 ≤ e ∧ e ≤ H) ∧ e.primeFactors ⊆ R.primeFactors := by
  rw [mem_radicalSmoothIcc]
  exact and_congr_right fun he ↦ isRadicalSmooth_iff_primeFactors_subset hR (by omega)

/-- For `R ≠ 0`, `e ∈ radicalSmoothIcc R H` if and only if
`e ∈ Nat.factoredNumbers R.primeFactors` and `e ≤ H`. -/
theorem mem_radicalSmoothIcc_iff_mem_factoredNumbers {R H e : ℕ} (hR : R ≠ 0) :
    e ∈ radicalSmoothIcc R H ↔ e ∈ Nat.factoredNumbers R.primeFactors ∧ e ≤ H := by
  rw [mem_radicalSmoothIcc_iff_primeFactors_subset hR,
    Nat.mem_factoredNumbers_iff_primeFactors_subset]
  exact ⟨fun ⟨⟨he1, heH⟩, hsub⟩ ↦ ⟨⟨by omega, hsub⟩, heH⟩,
    fun ⟨⟨he0, hsub⟩, heH⟩ ↦ ⟨⟨by omega, heH⟩, hsub⟩⟩

/-- For `R ≠ 0`, `e ∈ radicalSmoothIcc R H` if and only if `1 ≤ e ≤ H` and
`radical e ∣ radical R`. -/
theorem mem_radicalSmoothIcc_iff_radical_dvd_radical {R H e : ℕ} (hR : R ≠ 0) :
    e ∈ radicalSmoothIcc R H ↔ (1 ≤ e ∧ e ≤ H) ∧ radical e ∣ radical R := by
  rw [mem_radicalSmoothIcc]
  exact and_congr_right fun he ↦ isRadicalSmooth_iff_radical_dvd_radical hR (by omega)

/-- For `R ≠ 0`, `e ∈ radicalSmoothIcc R H` if and only if `1 ≤ e ≤ H` and `radical e ∣ R`. -/
theorem mem_radicalSmoothIcc_iff_radical_dvd {R H e : ℕ} (hR : R ≠ 0) :
    e ∈ radicalSmoothIcc R H ↔ (1 ≤ e ∧ e ≤ H) ∧ radical e ∣ R := by
  rw [mem_radicalSmoothIcc]
  exact and_congr_right fun he ↦ isRadicalSmooth_iff_radical_dvd hR (by omega)

/-- The finite set $\mathcal{E}_P(H)$ of positive integers `e ∈ {1, ..., H}` whose prime factors
all belong to `P`. -/
def factoredNumbersIcc (P : Finset ℕ) (H : ℕ) : Finset ℕ :=
  (Finset.Icc 1 H).filter (fun e ↦ e.primeFactors ⊆ P)

/-- Explicit definition of `Nat.factoredNumbersIcc`. -/
theorem factoredNumbersIcc_def (P : Finset ℕ) (H : ℕ) :
    factoredNumbersIcc P H = (Finset.Icc 1 H).filter (fun e ↦ e.primeFactors ⊆ P) :=
  rfl

/-- An integer `e` belongs to `Nat.factoredNumbersIcc P H` if and only if `1 ≤ e ≤ H` and
`e.primeFactors ⊆ P`. -/
@[simp, grind =]
theorem mem_factoredNumbersIcc {P : Finset ℕ} {H e : ℕ} :
    e ∈ factoredNumbersIcc P H ↔ (1 ≤ e ∧ e ≤ H) ∧ e.primeFactors ⊆ P := by
  simp [factoredNumbersIcc]

/-- An integer `e` belongs to `factoredNumbersIcc P H` if and only if `e ∈ Nat.factoredNumbers P`
and `e ≤ H`. -/
theorem mem_factoredNumbersIcc_iff_mem_factoredNumbers {P : Finset ℕ} {H e : ℕ} :
    e ∈ factoredNumbersIcc P H ↔ e ∈ Nat.factoredNumbers P ∧ e ≤ H := by
  rw [mem_factoredNumbersIcc, Nat.mem_factoredNumbers_iff_primeFactors_subset]
  exact ⟨fun ⟨⟨he1, heH⟩, hsub⟩ ↦ ⟨⟨by omega, hsub⟩, heH⟩,
    fun ⟨⟨he0, hsub⟩, heH⟩ ↦ ⟨⟨by omega, heH⟩, hsub⟩⟩

/-- Coercion of `Nat.factoredNumbersIcc P H` to `Set ℕ` equals
`Nat.factoredNumbers P ∩ Set.Iic H`. -/
@[simp, grind =]
theorem coe_factoredNumbersIcc (P : Finset ℕ) (H : ℕ) :
    (factoredNumbersIcc P H : Set ℕ) = Nat.factoredNumbers P ∩ Set.Iic H := by
  ext e
  simp only [Finset.mem_coe, Set.mem_inter_iff, Set.mem_Iic,
    mem_factoredNumbersIcc_iff_mem_factoredNumbers]

/-- The smooth divisor reciprocal square-root sum
$S_{1/2}(R, H) = \sum_{e \in \mathcal{E}(R, H)} e^{-1/2}$. -/
noncomputable def smoothReciprocalSum (R H : ℕ) : ℝ :=
  ∑ e ∈ radicalSmoothIcc R H, (e : ℝ) ^ (-(1 / 2 : ℝ))

/-- Explicit evaluation of `Nat.smoothReciprocalSum`. -/
@[simp, grind =]
theorem smoothReciprocalSum_apply (R H : ℕ) :
    smoothReciprocalSum R H = ∑ e ∈ radicalSmoothIcc R H, (e : ℝ) ^ (-(1 / 2 : ℝ)) :=
  rfl

/-- The smooth divisor reciprocal square-root sum `smoothReciprocalSum R H` is nonnegative. -/
theorem smoothReciprocalSum_nonneg (R H : ℕ) : 0 ≤ smoothReciprocalSum R H :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Finite Euler-product upper bound over `Nat.factoredNumbersIcc`: for any finite set of primes
`P`, bound `H : ℕ`, and real exponent `s : ℝ`,
$\sum_{e \in \mathcal{E}_P(H)} e^{-s} \le \prod_{p \in P} \sum_{j=0}^H (p^{-s})^j$. -/
theorem sum_factoredNumbersIcc_rpow_neg_le_prod (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (H : ℕ) (s : ℝ) :
    ∑ e ∈ factoredNumbersIcc P H, (e : ℝ) ^ (-s) ≤
      ∏ p ∈ P, ∑ j ∈ Finset.range (H + 1), ((p : ℝ) ^ (-s)) ^ j := by
  classical
  induction P using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : factoredNumbersIcc ∅ H ⊆ {1} := by
      intro e he
      rw [mem_factoredNumbersIcc, Finset.subset_empty, Nat.primeFactors_eq_empty] at he
      rcases he.2 with rfl | rfl
      · omega
      · simp
    calc
      ∑ e ∈ factoredNumbersIcc ∅ H, (e : ℝ) ^ (-s) ≤ ∑ e ∈ ({1} : Finset ℕ), (e : ℝ) ^ (-s) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = 1 := by simp
  | insert q P hqP ih =>
    have hq : q.Prime := hP q (Finset.mem_insert_self q P)
    have hP' : ∀ p ∈ P, p.Prime := fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hqP]
    let f : ℕ → ℕ × ℕ := fun e ↦ (e.factorization q, ordCompl[q] e)
    have hf_inj : Set.InjOn f (factoredNumbersIcc (insert q P) H) := by
      intro e₁ _ e₂ _ hf
      calc
        e₁ = q ^ (f e₁).1 * (f e₁).2 := (Nat.ordProj_mul_ordCompl_eq_self e₁ q).symm
        _ = q ^ (f e₂).1 * (f e₂).2 := by rw [hf]
        _ = e₂ := Nat.ordProj_mul_ordCompl_eq_self e₂ q
    have hf_sub : (factoredNumbersIcc (insert q P) H).image f ⊆
        Finset.range (H + 1) ×ˢ factoredNumbersIcc P H := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
      rw [mem_factoredNumbersIcc] at he
      have he0 : e ≠ 0 := by omega
      rw [Finset.mem_product, Finset.mem_range, mem_factoredNumbersIcc]
      refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · have hlt : e.factorization q < e :=
          (Nat.lt_pow_self hq.one_lt).trans_le (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd e q))
        exact Nat.lt_succ_of_le (hlt.le.trans he.1.2)
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.ordCompl_pos q he0).ne'
      · exact (Nat.div_le_self e _).trans he.1.2
      · intro p hp
        have hp_dvd : p ∣ ordCompl[q] e := Nat.dvd_of_mem_primeFactors hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_e : p ∈ e.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd.trans (Nat.ordCompl_dvd e q), he0⟩
        rcases Finset.mem_insert.mp (he.2 hp_e) with rfl | hpP
        · exact False.elim (Nat.not_dvd_ordCompl hq he0 hp_dvd)
        · exact hpP
    have hterm : ∀ e ∈ factoredNumbersIcc (insert q P) H,
        (e : ℝ) ^ (-s) = ((q : ℝ) ^ (-s)) ^ (f e).1 * ((f e).2 : ℝ) ^ (-s) := by
      intro e _
      have he_eq : e = q ^ (f e).1 * (f e).2 := (Nat.ordProj_mul_ordCompl_eq_self e q).symm
      conv_lhs => rw [he_eq]
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((q : ℝ) ^ (-s)),
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (q : ℝ),
        ← Real.rpow_mul (by positivity), mul_comm (-s)]
    calc
      ∑ e ∈ factoredNumbersIcc (insert q P) H, (e : ℝ) ^ (-s) =
          ∑ e ∈ factoredNumbersIcc (insert q P) H,
            (((q : ℝ) ^ (-s)) ^ (f e).1 * ((f e).2 : ℝ) ^ (-s)) :=
        Finset.sum_congr rfl hterm
      _ = ∑ x ∈ (factoredNumbersIcc (insert q P) H).image f,
            (((q : ℝ) ^ (-s)) ^ x.1 * (x.2 : ℝ) ^ (-s)) :=
        (Finset.sum_image
          (f := fun x : ℕ × ℕ ↦ ((q : ℝ) ^ (-s)) ^ x.1 * (x.2 : ℝ) ^ (-s)) hf_inj).symm
      _ ≤ ∑ x ∈ Finset.range (H + 1) ×ˢ factoredNumbersIcc P H,
            (((q : ℝ) ^ (-s)) ^ x.1 * (x.2 : ℝ) ^ (-s)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun _ _ _ ↦ by positivity
      _ = (∑ j ∈ Finset.range (H + 1), ((q : ℝ) ^ (-s)) ^ j) *
            ∑ d ∈ factoredNumbersIcc P H, (d : ℝ) ^ (-s) := by
        simp only [Finset.sum_product, ← Finset.sum_mul_sum]
      _ ≤ (∑ j ∈ Finset.range (H + 1), ((q : ℝ) ^ (-s)) ^ j) *
            ∏ p ∈ P, ∑ j ∈ Finset.range (H + 1), ((p : ℝ) ^ (-s)) ^ j := by
        gcongr
        exact ih hP'

/-- Finite Euler-product upper bound for reciprocal power sums over `Nat.radicalSmoothIcc`:
for any `1 ≤ R`, `H : ℕ`, and `s : ℝ`,
$\sum_{e \in \mathcal{E}(R, H)} e^{-s} \le \prod_{p \in \mathcal{P}(R)} \sum_{j=0}^H (p^{-s})^j$. -/
theorem sum_radicalSmoothIcc_rpow_neg_le_prod_sum_range {R : ℕ} (hR : 1 ≤ R) (H : ℕ) (s : ℝ) :
    ∑ e ∈ radicalSmoothIcc R H, (e : ℝ) ^ (-s) ≤
      ∏ p ∈ R.primeFactors, ∑ j ∈ Finset.range (H + 1), ((p : ℝ) ^ (-s)) ^ j := by
  have h_eq : radicalSmoothIcc R H = factoredNumbersIcc R.primeFactors H := by
    ext e
    rw [mem_radicalSmoothIcc_iff_primeFactors_subset (by omega), mem_factoredNumbersIcc]
  rw [h_eq]
  exact sum_factoredNumbersIcc_rpow_neg_le_prod R.primeFactors
    (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) H s

/-- Closed-form geometric-series upper bound on the finite Euler product over a set of primes `P`:
for `0 < s`, $\prod_{p \in P} \sum_{j=0}^H (p^{-s})^j \le \prod_{p \in P} (1 - p^{-s})^{-1}$. -/
theorem prod_sum_range_rpow_neg_le_prod_inv_one_sub (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (H : ℕ) {s : ℝ} (hs : 0 < s) :
    ∏ p ∈ P, ∑ j ∈ Finset.range (H + 1), ((p : ℝ) ^ (-s)) ^ j ≤
      ∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹ := by
  gcongr with p hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
  have hlt : (p : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hpos : 0 < 1 - (p : ℝ) ^ (-s) := by linarith
  have hpow_nonneg : 0 ≤ ((p : ℝ) ^ (-s)) ^ (H + 1) := by positivity
  rw [geom_sum_eq hlt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  calc
    (1 - ((p : ℝ) ^ (-s)) ^ (H + 1)) / (1 - (p : ℝ) ^ (-s)) ≤ 1 / (1 - (p : ℝ) ^ (-s)) := by
      gcongr
      linarith
    _ = (1 - (p : ℝ) ^ (-s))⁻¹ := one_div _

/-- Closed-form Euler-product upper bound for reciprocal power sums over `Nat.radicalSmoothIcc`:
for any `1 ≤ R`, `H : ℕ`, and `0 < s`,
$\sum_{e \in \mathcal{E}(R, H)} e^{-s} \le \prod_{p \in \mathcal{P}(R)} (1 - p^{-s})^{-1}$. -/
theorem sum_radicalSmoothIcc_rpow_neg_le_prod_inv_one_sub {R : ℕ} (hR : 1 ≤ R) (H : ℕ)
    {s : ℝ} (hs : 0 < s) :
    ∑ e ∈ radicalSmoothIcc R H, (e : ℝ) ^ (-s) ≤
      ∏ p ∈ R.primeFactors, (1 - (p : ℝ) ^ (-s))⁻¹ :=
  (sum_radicalSmoothIcc_rpow_neg_le_prod_sum_range hR H s).trans
    (prod_sum_range_rpow_neg_le_prod_inv_one_sub R.primeFactors
      (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) H hs)

/-- Truncated Euler-product upper bound for `Nat.smoothReciprocalSum`: for `1 ≤ R` and `H : ℕ`,
$S_{1/2}(R, H) \le \prod_{p \in \mathcal{P}(R)} \sum_{j=0}^H (p^{-1/2})^j$. -/
theorem smoothReciprocalSum_le_prod_sum_range {R : ℕ} (hR : 1 ≤ R) (H : ℕ) :
    smoothReciprocalSum R H ≤
      ∏ p ∈ R.primeFactors, ∑ j ∈ Finset.range (H + 1), ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ j :=
  sum_radicalSmoothIcc_rpow_neg_le_prod_sum_range hR H (1 / 2)

/-- Closed-form Euler-product upper bound for `Nat.smoothReciprocalSum`: for `1 ≤ R` and `H : ℕ`,
$S_{1/2}(R, H) \le \prod_{p \in \mathcal{P}(R)} (1 - p^{-1/2})^{-1}$. -/
theorem smoothReciprocalSum_le_prod_inv_one_sub {R : ℕ} (hR : 1 ≤ R) (H : ℕ) :
    smoothReciprocalSum R H ≤
      ∏ p ∈ R.primeFactors, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
  (smoothReciprocalSum_le_prod_sum_range hR H).trans
    (prod_sum_range_rpow_neg_le_prod_inv_one_sub R.primeFactors
      (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) H (by norm_num))

end SmoothReciprocalBounds

end Nat
