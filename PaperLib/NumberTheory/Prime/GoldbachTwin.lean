module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Filter.Defs

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Goldbach's Conjecture, Twin Primes, and Dubner's Conjecture

This module introduces canonical foundational definitions and unconditional equivalences for twin
primes, twin prime members, binary Goldbach representations, the Goldbach conjecture, the twin prime
conjecture, and Dubner's both-twin Goldbach conjecture.

Every theorem in this module is proved unconditionally under standard Lean axioms
(`{propext, Classical.choice, Quot.sound}`).

## Main definitions

- `PaperLib.Nat.IsLowerTwinPrime`, `PaperLib.Nat.IsUpperTwinPrime`: predicates for lesser and
  greater twin primes.
- `PaperLib.Nat.IsTwinPrimeMember`, `PaperLib.Nat.twinPrimeMemberSet`,
  `PaperLib.Nat.twinPrimeMemberCount`: twin prime member predicate, set, and counting function
  $\pi_{\mathcal{T}}(n) = \#\{1 \le t \le n : t \in \mathcal{T}\}$.
- `PaperLib.Nat.IsGoldbachSum`, `PaperLib.Nat.GoldbachConjecture`: binary Goldbach sum predicate
  and the binary Goldbach conjecture.
- `PaperLib.Nat.TwinPrimeConjecture`: canonical twin prime conjecture.
- `PaperLib.Nat.IsDubnerSum`, `PaperLib.Nat.DubnerConjecture`: Dubner sum predicate and Dubner's
  both-twin Goldbach conjecture.

## Main results

- `PaperLib.Nat.isUpperTwinPrime_iff_exists`, `PaperLib.Nat.isUpperTwinPrime_add_two_iff`,
  `PaperLib.Nat.isTwinPrimeMember_iff_three_le`: structural characterizations of twin prime
  members.
- `PaperLib.Nat.twinPrimeMemberCount_eq_count`, `PaperLib.Nat.monotone_twinPrimeMemberCount`,
  `PaperLib.Nat.twinPrimeMemberCount_le_primeCounting`,
  `PaperLib.Nat.twinPrimeMemberCount_le_two_mul_count_lower`: counting bounds for
  $\pi_{\mathcal{T}}(n)$.
- `PaperLib.Nat.goldbachConjecture_iff_two_mul`: even-index characterization of Goldbach's
  conjecture.
- `PaperLib.Nat.twinPrimeConjecture_iff_forall`,
  `PaperLib.Nat.twinPrimeConjecture_iff_infinite_members`,
  `PaperLib.Nat.twinPrimeConjecture_iff_tendsto_count`: equivalent formulations of the twin prime
  conjecture.
- `PaperLib.Nat.isGoldbachSum_of_even_le_4208`, `PaperLib.Nat.DubnerConjecture.twinPrimeConjecture`,
  `PaperLib.Nat.DubnerConjecture.goldbachConjecture`,
  `PaperLib.Nat.DubnerConjecture.goldbach_and_twinPrime`: exhaustive verification up to `4208` and
  unconditional implications from Dubner's conjecture to both Goldbach's conjecture and the twin
  prime conjecture.

## References

- G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008, doi:10.1093/oso/9780199219858.001.0001.
- G. H. Hardy and J. E. Littlewood, "Some problems of 'Partitio numerorum'; III: On the expression
  of a number as a sum of primes", *Acta Mathematica* 44 (1923), 1–70,
  doi:10.1007/bf02403921.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*, Cambridge
  Studies in Advanced Mathematics 97, Cambridge University Press, 2007,
  doi:10.1017/cbo9780511618314.
- P. Ribenboim, *The New Book of Prime Number Records*, Springer-Verlag, New York, 1996,
  doi:10.1007/978-1-4612-0759-7.
* Tushar Pandey, *An intermediate conjecture between Goldbach and Dubner: every even number is
  the sum of a prime and a twin prime*, arXiv:2608.02381 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Filter

namespace PaperLib.Nat

/-! ### 1. Twin Primes and Twin Prime Members -/

/-- A natural number `p` is a *lower twin prime* if both `p` and `p + 2` are prime. -/
def IsLowerTwinPrime (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime

/-- Definitional unfolding of `PaperLib.Nat.IsLowerTwinPrime`. -/
lemma isLowerTwinPrime_def (p : ℕ) :
    IsLowerTwinPrime p = (p.Prime ∧ (p + 2).Prime) := by
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsLowerTwinPrime`. -/
@[simp, grind =]
theorem isLowerTwinPrime_iff {p : ℕ} :
    IsLowerTwinPrime p ↔ p.Prime ∧ (p + 2).Prime := by
  rfl

/-- Decidability instance for `PaperLib.Nat.IsLowerTwinPrime`. -/
instance instDecidablePredIsLowerTwinPrime : DecidablePred IsLowerTwinPrime :=
  fun p ↦ decidable_of_iff (p.Prime ∧ (p + 2).Prime) isLowerTwinPrime_iff.symm

/-- If `p` is a lower twin prime, then `p` is prime. -/
theorem IsLowerTwinPrime.prime {p : ℕ} (hp : IsLowerTwinPrime p) : p.Prime :=
  hp.1

/-- If `p` is a lower twin prime, then `p + 2` is prime. -/
theorem IsLowerTwinPrime.add_two_prime {p : ℕ} (hp : IsLowerTwinPrime p) : (p + 2).Prime :=
  hp.2

/-- Every lower twin prime satisfies `3 ≤ p`. -/
theorem IsLowerTwinPrime.three_le {p : ℕ} (hp : IsLowerTwinPrime p) : 3 ≤ p := by
  by_contra hlt
  have hp2 : p = 2 := by have := hp.prime.two_le; omega
  subst hp2
  exact absurd hp.add_two_prime (by decide)

/-- Every lower twin prime is odd. -/
theorem IsLowerTwinPrime.odd {p : ℕ} (hp : IsLowerTwinPrime p) : Odd p :=
  hp.prime.odd_of_ne_two (by have := hp.three_le; omega)

/-- A natural number `p` is an *upper twin prime* if both `p` and `p - 2` are prime. -/
def IsUpperTwinPrime (p : ℕ) : Prop :=
  p.Prime ∧ (p - 2).Prime

/-- Definitional unfolding of `PaperLib.Nat.IsUpperTwinPrime`. -/
lemma isUpperTwinPrime_def (p : ℕ) :
    IsUpperTwinPrime p = (p.Prime ∧ (p - 2).Prime) := by
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsUpperTwinPrime`. -/
@[simp, grind =]
theorem isUpperTwinPrime_iff {p : ℕ} :
    IsUpperTwinPrime p ↔ p.Prime ∧ (p - 2).Prime := by
  rfl

/-- Decidability instance for `PaperLib.Nat.IsUpperTwinPrime`. -/
instance instDecidablePredIsUpperTwinPrime : DecidablePred IsUpperTwinPrime :=
  fun p ↦ decidable_of_iff (p.Prime ∧ (p - 2).Prime) isUpperTwinPrime_iff.symm

/-- If `p` is an upper twin prime, then `p` is prime. -/
theorem IsUpperTwinPrime.prime {p : ℕ} (hp : IsUpperTwinPrime p) : p.Prime :=
  hp.1

/-- If `p` is an upper twin prime, then `p - 2` is prime. -/
theorem IsUpperTwinPrime.sub_two_prime {p : ℕ} (hp : IsUpperTwinPrime p) : (p - 2).Prime :=
  hp.2

/-- Every upper twin prime satisfies `5 ≤ p`. -/
theorem IsUpperTwinPrime.five_le {p : ℕ} (hp : IsUpperTwinPrime p) : 5 ≤ p := by
  have hsub2 : 2 ≤ p - 2 := hp.sub_two_prime.two_le
  have hp4 : p ≠ 4 := by
    rintro rfl
    exact absurd hp.prime (by decide)
  omega

/-- Every upper twin prime is `q + 2` for a lower twin prime `q`. -/
theorem isUpperTwinPrime_iff_exists {p : ℕ} :
    IsUpperTwinPrime p ↔ ∃ q : ℕ, IsLowerTwinPrime q ∧ p = q + 2 := by
  constructor
  · intro hp
    have h5 := hp.five_le
    refine ⟨p - 2, ⟨hp.sub_two_prime, ?_⟩, (Nat.sub_add_cancel (by omega)).symm⟩
    rw [Nat.sub_add_cancel (by omega)]
    exact hp.prime
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq.add_two_prime, by simpa using hq.prime⟩

/-- `p + 2` is an upper twin prime if and only if `p` is a lower twin prime. -/
theorem isUpperTwinPrime_add_two_iff {p : ℕ} :
    IsUpperTwinPrime (p + 2) ↔ IsLowerTwinPrime p := by
  simp only [isUpperTwinPrime_iff, isLowerTwinPrime_iff, Nat.add_sub_cancel, and_comm]

/-- A natural number `t` is a *twin prime member* if `t` is either a lower or an upper twin
prime. -/
def IsTwinPrimeMember (t : ℕ) : Prop :=
  IsLowerTwinPrime t ∨ IsUpperTwinPrime t

/-- Definitional unfolding of `PaperLib.Nat.IsTwinPrimeMember`. -/
lemma isTwinPrimeMember_def (t : ℕ) :
    IsTwinPrimeMember t = (IsLowerTwinPrime t ∨ IsUpperTwinPrime t) := by
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsTwinPrimeMember`. -/
@[simp, grind =]
theorem isTwinPrimeMember_iff {t : ℕ} :
    IsTwinPrimeMember t ↔ t.Prime ∧ ((t + 2).Prime ∨ (t - 2).Prime) := by
  simp only [IsTwinPrimeMember, isLowerTwinPrime_iff, isUpperTwinPrime_iff, and_or_left]

/-- Decidability instance for `PaperLib.Nat.IsTwinPrimeMember`. -/
instance instDecidablePredIsTwinPrimeMember : DecidablePred IsTwinPrimeMember :=
  fun t ↦ decidable_of_iff (IsLowerTwinPrime t ∨ IsUpperTwinPrime t) (by rw [isTwinPrimeMember_def])

/-- Every twin prime member is prime. -/
theorem IsTwinPrimeMember.prime {t : ℕ} (ht : IsTwinPrimeMember t) : t.Prime :=
  (isTwinPrimeMember_iff.mp ht).1

/-- Every lower twin prime is a twin prime member. -/
theorem IsLowerTwinPrime.isTwinPrimeMember {p : ℕ} (hp : IsLowerTwinPrime p) :
    IsTwinPrimeMember p :=
  Or.inl hp

/-- Every upper twin prime is a twin prime member. -/
theorem IsUpperTwinPrime.isTwinPrimeMember {p : ℕ} (hp : IsUpperTwinPrime p) :
    IsTwinPrimeMember p :=
  Or.inr hp

/-- Every twin prime member satisfies `3 ≤ t`. -/
theorem IsTwinPrimeMember.three_le {t : ℕ} (ht : IsTwinPrimeMember t) : 3 ≤ t := by
  rcases ht with hl | hu
  · exact hl.three_le
  · exact le_trans (by decide : 3 ≤ 5) hu.five_le

/-- Every twin prime member is odd. -/
theorem IsTwinPrimeMember.odd {t : ℕ} (ht : IsTwinPrimeMember t) : Odd t :=
  ht.prime.odd_of_ne_two (by have := ht.three_le; omega)

/-- `2` is not a twin prime member. -/
theorem IsTwinPrimeMember.ne_two {t : ℕ} (ht : IsTwinPrimeMember t) : t ≠ 2 := by
  have := ht.three_le; omega

/-- Characterization of `PaperLib.Nat.IsTwinPrimeMember` with an explicit `3 ≤ t` guard. -/
theorem isTwinPrimeMember_iff_three_le {t : ℕ} :
    IsTwinPrimeMember t ↔ 3 ≤ t ∧ t.Prime ∧ ((t + 2).Prime ∨ (t - 2).Prime) :=
  ⟨fun ht ↦ ⟨ht.three_le, (isTwinPrimeMember_iff.mp ht)⟩,
   fun ⟨_, h⟩ ↦ isTwinPrimeMember_iff.mpr h⟩

/-- Concrete witness: `3` is a lower twin prime. -/
theorem isLowerTwinPrime_three : IsLowerTwinPrime 3 := by decide

/-- Concrete negative witness: `3` is not an upper twin prime. -/
theorem not_isUpperTwinPrime_three : ¬ IsUpperTwinPrime 3 := by decide

/-- Concrete witness: `5` is both a lower and an upper twin prime. -/
theorem isLowerTwinPrime_five : IsLowerTwinPrime 5 := by decide

/-- Concrete witness: `5` is an upper twin prime. -/
theorem isUpperTwinPrime_five : IsUpperTwinPrime 5 := by decide

/-- Concrete witness: `3` is a twin prime member. -/
theorem isTwinPrimeMember_three : IsTwinPrimeMember 3 := by decide

/-- Concrete witness: `5` is a twin prime member. -/
theorem isTwinPrimeMember_five : IsTwinPrimeMember 5 := by decide

/-- Concrete witness: `11` is a twin prime member. -/
theorem isTwinPrimeMember_eleven : IsTwinPrimeMember 11 := by decide

/-- Concrete negative witness: `2` is not a twin prime member. -/
theorem not_isTwinPrimeMember_two : ¬ IsTwinPrimeMember 2 := by decide

/-- Concrete negative witness: `23` is prime but not a twin prime member. -/
theorem not_isTwinPrimeMember_twentyThree : ¬ IsTwinPrimeMember 23 := by decide

/-- The set $\mathcal{T}$ of all twin prime members. -/
def twinPrimeMemberSet : Set ℕ :=
  {t : ℕ | IsTwinPrimeMember t}

/-- Definitional unfolding of `PaperLib.Nat.twinPrimeMemberSet`. -/
lemma twinPrimeMemberSet_def : twinPrimeMemberSet = {t : ℕ | IsTwinPrimeMember t} := by
  rfl

/-- Membership characterization for `PaperLib.Nat.twinPrimeMemberSet`. -/
@[simp, grind =]
theorem mem_twinPrimeMemberSet_iff {t : ℕ} :
    t ∈ twinPrimeMemberSet ↔ IsTwinPrimeMember t := by
  rfl

/-- The counting function $\pi_{\mathcal{T}}(n) = \#\{1 \le t \le n : t \in \mathcal{T}\}$. -/
def twinPrimeMemberCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter IsTwinPrimeMember).card

/-- Definitional unfolding of `PaperLib.Nat.twinPrimeMemberCount`. -/
lemma twinPrimeMemberCount_def (n : ℕ) :
    twinPrimeMemberCount n = ((Finset.Icc 1 n).filter IsTwinPrimeMember).card := by
  rfl

/-- Identification of `PaperLib.Nat.twinPrimeMemberCount n` with
`Nat.count IsTwinPrimeMember (n + 1)`. -/
theorem twinPrimeMemberCount_eq_count (n : ℕ) :
    twinPrimeMemberCount n = Nat.count IsTwinPrimeMember (n + 1) := by
  rw [twinPrimeMemberCount_def, Nat.count_eq_card_filter_range]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  refine ⟨fun ⟨⟨_, _htn⟩, ht⟩ ↦ ⟨by omega, ht⟩, fun ⟨_htn, ht⟩ ↦ ⟨⟨?_, by omega⟩, ht⟩⟩
  exact ht.prime.one_le

/-- `PaperLib.Nat.twinPrimeMemberCount 0 = 0`. -/
@[simp, grind =]
theorem twinPrimeMemberCount_zero : twinPrimeMemberCount 0 = 0 := by
  simp [twinPrimeMemberCount_def]

/-- `PaperLib.Nat.twinPrimeMemberCount 1 = 0`. -/
@[simp, grind =]
theorem twinPrimeMemberCount_one : twinPrimeMemberCount 1 = 0 := by
  decide

/-- `PaperLib.Nat.twinPrimeMemberCount 2 = 0`. -/
@[simp, grind =]
theorem twinPrimeMemberCount_two : twinPrimeMemberCount 2 = 0 := by
  decide

/-- Concrete evaluation: `PaperLib.Nat.twinPrimeMemberCount 3 = 1`. -/
theorem twinPrimeMemberCount_three : twinPrimeMemberCount 3 = 1 := by
  decide

/-- Concrete evaluation: `PaperLib.Nat.twinPrimeMemberCount 5 = 2`. -/
theorem twinPrimeMemberCount_five : twinPrimeMemberCount 5 = 2 := by
  decide

/-- Concrete evaluation: `PaperLib.Nat.twinPrimeMemberCount 20 = 7`
(twin members `3, 5, 7, 11, 13, 17, 19`). -/
theorem twinPrimeMemberCount_twenty : twinPrimeMemberCount 20 = 7 := by
  decide

/-- Monotonicity of `PaperLib.Nat.twinPrimeMemberCount`. -/
@[gcongr]
theorem monotone_twinPrimeMemberCount : Monotone twinPrimeMemberCount := by
  intro m n hmn
  rw [twinPrimeMemberCount_def, twinPrimeMemberCount_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hmn))

/-- Step recurrence when `n + 1` is a twin prime member. -/
theorem twinPrimeMemberCount_succ_of_isTwinPrimeMember {n : ℕ} (hn : IsTwinPrimeMember (n + 1)) :
    twinPrimeMemberCount (n + 1) = twinPrimeMemberCount n + 1 := by
  simp only [twinPrimeMemberCount_eq_count, Nat.count_succ, hn, ↓reduceIte]

/-- Step recurrence when `n + 1` is not a twin prime member. -/
theorem twinPrimeMemberCount_succ_of_not_isTwinPrimeMember {n : ℕ}
    (hn : ¬ IsTwinPrimeMember (n + 1)) :
    twinPrimeMemberCount (n + 1) = twinPrimeMemberCount n := by
  simp only [twinPrimeMemberCount_eq_count, Nat.count_succ, hn, ↓reduceIte, add_zero]

/-- Upper bound `twinPrimeMemberCount n ≤ π n` by mathlib's prime counting function. -/
theorem twinPrimeMemberCount_le_primeCounting (n : ℕ) :
    twinPrimeMemberCount n ≤ n.primeCounting := by
  rw [twinPrimeMemberCount_eq_count, Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting']
  exact Nat.count_mono_left fun _ _ ht ↦ ht.prime

/-- Upper bound `twinPrimeMemberCount n ≤ 2 * Nat.count IsLowerTwinPrime (n + 1)` relating twin
prime members to lower twin primes up to `n`. -/
theorem twinPrimeMemberCount_le_two_mul_count_lower (n : ℕ) :
    twinPrimeMemberCount n ≤ 2 * Nat.count IsLowerTwinPrime (n + 1) := by
  rw [twinPrimeMemberCount_def, Nat.count_eq_card_filter_range]
  set S := (Finset.Icc 1 n).filter IsTwinPrimeMember
  set L := (Finset.range (n + 1)).filter IsLowerTwinPrime
  have hsub : S ⊆ L ∪ L.image (· + 2) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    rcases ht.2 with hl | hu
    · exact Or.inl ⟨by omega, hl⟩
    · refine Or.inr ⟨t - 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · have h5 := hu.five_le
        refine ⟨hu.sub_two_prime, ?_⟩
        rw [Nat.sub_add_cancel (by omega)]
        exact hu.prime
      · have h5 := hu.five_le
        omega
  calc S.card ≤ (L ∪ L.image (· + 2)).card := Finset.card_le_card hsub
    _ ≤ L.card + (L.image (· + 2)).card := Finset.card_union_le _ _
    _ ≤ L.card + L.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * L.card := by omega

/-! ### 2. Goldbach's Conjecture, Twin Prime Conjecture, and Dubner's Conjecture -/

/-- A natural number `n` is a *Goldbach sum* if `n = p + q` for some primes `p` and `q`. -/
def IsGoldbachSum (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

/-- Definitional unfolding of `PaperLib.Nat.IsGoldbachSum`. -/
lemma isGoldbachSum_def (n : ℕ) :
    IsGoldbachSum n = ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsGoldbachSum`. -/
theorem isGoldbachSum_iff {n : ℕ} :
    IsGoldbachSum n ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  rfl

/-- Concrete witness: `4 = 2 + 2` is a Goldbach sum. -/
theorem isGoldbachSum_four : IsGoldbachSum 4 :=
  ⟨2, 2, Nat.prime_two, Nat.prime_two, rfl⟩

/-- Concrete witness: `5 = 2 + 3` is a Goldbach sum. -/
theorem isGoldbachSum_five : IsGoldbachSum 5 :=
  ⟨2, 3, Nat.prime_two, Nat.prime_three, rfl⟩

/-- Concrete witness: `6 = 3 + 3` is a Goldbach sum. -/
theorem isGoldbachSum_six : IsGoldbachSum 6 :=
  ⟨3, 3, Nat.prime_three, Nat.prime_three, rfl⟩

/-- Concrete negative witness: `3` is not a sum of two primes. -/
theorem not_isGoldbachSum_three : ¬ IsGoldbachSum 3 := by
  rintro ⟨p, q, hp, hq, hpq⟩
  have := hp.two_le
  have := hq.two_le
  omega

/-- Concrete negative witness: `11` is not a sum of two primes (`9 = 11 - 2` is composite). -/
theorem not_isGoldbachSum_eleven : ¬ IsGoldbachSum 11 := by
  rintro ⟨p, q, hp, hq, hpq⟩
  rcases hp.eq_two_or_odd with rfl | hp_odd
  · have hq9 : q = 9 := by omega
    subst hq9
    exact absurd hq (by decide)
  · rcases hq.eq_two_or_odd with rfl | hq_odd
    · have hp9 : p = 9 := by omega
      subst hp9
      exact absurd hp (by decide)
    · have _hodd_p : p % 2 = 1 := hp_odd
      have _hodd_q : q % 2 = 1 := hq_odd
      omega

/-- **Binary Goldbach Conjecture**: every even integer `n ≥ 4` is the sum of two primes. -/
def GoldbachConjecture : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → IsGoldbachSum n

/-- Definitional unfolding of `PaperLib.Nat.GoldbachConjecture`. -/
lemma goldbachConjecture_def :
    GoldbachConjecture = (∀ n : ℕ, Even n → 4 ≤ n → IsGoldbachSum n) := by
  rfl

/-- Unfolding characterization of `PaperLib.Nat.GoldbachConjecture`. -/
theorem goldbachConjecture_iff :
    GoldbachConjecture ↔ ∀ n : ℕ, Even n → 4 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  rfl

/-- Equivalent formulation of `PaperLib.Nat.GoldbachConjecture` indexed by `k ≥ 2` with sum
`2 * k`. -/
theorem goldbachConjecture_iff_two_mul :
    GoldbachConjecture ↔ ∀ k : ℕ, 2 ≤ k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * k := by
  constructor
  · intro h k hk
    exact h (2 * k) (even_two_mul k) (by omega)
  · rintro h n ⟨k, rfl⟩ hn
    obtain ⟨p, q, hp, hq, hpq⟩ := h k (by omega)
    exact ⟨p, q, hp, hq, by omega⟩

/-- **Twin Prime Conjecture**: there are infinitely many twin prime pairs `(p, p + 2)`. -/
def TwinPrimeConjecture : Prop :=
  Set.Infinite {p : ℕ | IsLowerTwinPrime p}

/-- Definitional unfolding of `PaperLib.Nat.TwinPrimeConjecture`. -/
lemma twinPrimeConjecture_def :
    TwinPrimeConjecture = Set.Infinite {p : ℕ | IsLowerTwinPrime p} := by
  rfl

/-- Unfolding characterization of `PaperLib.Nat.TwinPrimeConjecture`. -/
theorem twinPrimeConjecture_iff :
    TwinPrimeConjecture ↔ Set.Infinite {p : ℕ | IsLowerTwinPrime p} := by
  rfl

/-- Equivalent unbounded-prime characterization of `PaperLib.Nat.TwinPrimeConjecture`. -/
theorem twinPrimeConjecture_iff_forall :
    TwinPrimeConjecture ↔ ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ (p + 2).Prime := by
  rw [twinPrimeConjecture_iff, Set.infinite_iff_exists_gt]
  constructor
  · intro h N
    obtain ⟨p, hp, hNp⟩ := h N
    exact ⟨p, hNp.le, hp.prime, hp.add_two_prime⟩
  · intro h N
    obtain ⟨p, hNp, hp, hp2⟩ := h (N + 1)
    exact ⟨p, ⟨hp, hp2⟩, by omega⟩

/-- Equivalence between `PaperLib.Nat.TwinPrimeConjecture` and infinitude of twin prime members
`PaperLib.Nat.twinPrimeMemberSet`. -/
theorem twinPrimeConjecture_iff_infinite_members :
    TwinPrimeConjecture ↔ twinPrimeMemberSet.Infinite := by
  constructor
  · intro h
    rw [twinPrimeConjecture_iff, Set.infinite_iff_exists_gt] at h
    rw [Set.infinite_iff_exists_gt]
    intro N
    obtain ⟨p, hp, hNp⟩ := h N
    exact ⟨p, hp.isTwinPrimeMember, hNp⟩
  · intro h
    rw [Set.infinite_iff_exists_gt] at h
    rw [twinPrimeConjecture_iff, Set.infinite_iff_exists_gt]
    intro N
    obtain ⟨t, ht, hNt⟩ := h (N + 2)
    rcases ht with hl | hu
    · exact ⟨t, hl, by omega⟩
    · obtain ⟨q, hq, rfl⟩ := isUpperTwinPrime_iff_exists.mp hu
      exact ⟨q, hq, by omega⟩

/-- Equivalence between `PaperLib.Nat.TwinPrimeConjecture` and divergence of
`PaperLib.Nat.twinPrimeMemberCount` to `+∞`. -/
theorem twinPrimeConjecture_iff_tendsto_count :
    TwinPrimeConjecture ↔ Tendsto twinPrimeMemberCount atTop atTop := by
  rw [twinPrimeConjecture_iff_infinite_members]
  constructor
  · intro h
    rw [tendsto_atTop_atTop]
    intro B
    induction B with
    | zero => exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨t, ht, hNt⟩ := (Set.infinite_iff_exists_gt.mp h) (max N 1)
      refine ⟨t, fun m hm ↦ ?_⟩
      have hcard_lt : twinPrimeMemberCount (t - 1) < twinPrimeMemberCount t := by
        have ht1 : t - 1 + 1 = t := Nat.sub_add_cancel ht.prime.one_le
        have hstep := twinPrimeMemberCount_succ_of_isTwinPrimeMember (by rwa [ht1])
        rw [ht1] at hstep
        omega
      have hle_N : k ≤ twinPrimeMemberCount (t - 1) :=
        (hN N le_rfl).trans (monotone_twinPrimeMemberCount (by omega))
      exact (Nat.succ_le_of_lt (lt_of_le_of_lt hle_N hcard_lt)).trans
        (monotone_twinPrimeMemberCount hm)
  · intro h
    rw [Set.infinite_iff_exists_gt]
    intro N
    obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp h) (twinPrimeMemberCount N + 1)
    by_contra hno
    push Not at hno
    have heq : (Finset.Icc 1 (max M N)).filter IsTwinPrimeMember =
        (Finset.Icc 1 N).filter IsTwinPrimeMember := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨⟨h1, _⟩, ht⟩ ↦ ⟨⟨h1, hno t ht⟩, ht⟩, fun ⟨⟨h1, h2⟩, ht⟩ ↦ ⟨⟨h1, ?_⟩, ht⟩⟩
      exact h2.trans (le_max_right M N)
    have hle : twinPrimeMemberCount (max M N) ≤ twinPrimeMemberCount N := by
      simp only [twinPrimeMemberCount_def, heq, le_rfl]
    have hge := hM (max M N) (le_max_left M N)
    omega

/-- A natural number `n` is a *Dubner sum* if `n = t₁ + t₂` for twin prime members `t₁, t₂`. -/
def IsDubnerSum (n : ℕ) : Prop :=
  ∃ t₁ t₂ : ℕ, IsTwinPrimeMember t₁ ∧ IsTwinPrimeMember t₂ ∧ t₁ + t₂ = n

/-- Definitional unfolding of `PaperLib.Nat.IsDubnerSum`. -/
lemma isDubnerSum_def (n : ℕ) :
    IsDubnerSum n = ∃ t₁ t₂ : ℕ, IsTwinPrimeMember t₁ ∧ IsTwinPrimeMember t₂ ∧ t₁ + t₂ = n := by
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsDubnerSum`. -/
theorem isDubnerSum_iff {n : ℕ} :
    IsDubnerSum n ↔ ∃ t₁ t₂ : ℕ, IsTwinPrimeMember t₁ ∧ IsTwinPrimeMember t₂ ∧ t₁ + t₂ = n := by
  rfl

/-- Every Dubner sum is a Goldbach sum. -/
theorem IsDubnerSum.isGoldbachSum {n : ℕ} (hn : IsDubnerSum n) : IsGoldbachSum n := by
  obtain ⟨t₁, t₂, ht₁, ht₂, hsum⟩ := hn
  exact ⟨t₁, t₂, ht₁.prime, ht₂.prime, hsum⟩

/-- Every Dubner sum is even, since every twin prime member is odd. -/
theorem IsDubnerSum.even {n : ℕ} (hn : IsDubnerSum n) : Even n := by
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := hn
  exact ht₁.odd.add_odd ht₂.odd

/-- Concrete witness: `6 = 3 + 3` is a Dubner sum. -/
theorem isDubnerSum_six : IsDubnerSum 6 :=
  ⟨3, 3, isTwinPrimeMember_three, isTwinPrimeMember_three, rfl⟩

/-- Concrete negative witness: `4` is not a Dubner sum (all twin members are `≥ 3`). -/
theorem not_isDubnerSum_four : ¬ IsDubnerSum 4 := by
  rintro ⟨t₁, t₂, ht₁, ht₂, hsum⟩
  have := ht₁.three_le
  have := ht₂.three_le
  omega

/-- Concrete negative witness: `98` is not a Dubner sum (an element of OEIS A007534). -/
theorem not_isDubnerSum_98 : ¬ IsDubnerSum 98 := by
  rintro ⟨t₁, t₂, ht₁, ht₂, hsum⟩
  have h1 : t₁ ≤ 98 := by omega
  have hchk : ∀ t ∈ (Finset.Icc 3 98).filter IsTwinPrimeMember, ¬ IsTwinPrimeMember (98 - t) := by
    decide
  exact hchk t₁ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht₁.three_le, h1⟩, ht₁⟩)
    (by rwa [show 98 - t₁ = t₂ by omega])

/-- **Dubner's Conjecture**: every even integer `n > 4208` is a sum of two twin prime members. -/
def DubnerConjecture : Prop :=
  ∀ n : ℕ, Even n → 4208 < n → IsDubnerSum n

/-- Definitional unfolding of `PaperLib.Nat.DubnerConjecture`. -/
lemma dubnerConjecture_def :
    DubnerConjecture = ∀ n : ℕ, Even n → 4208 < n → IsDubnerSum n := by
  rfl

/-- Unfolding characterization of `PaperLib.Nat.DubnerConjecture`. -/
theorem dubnerConjecture_iff :
    DubnerConjecture ↔ ∀ n : ℕ, Even n → 4208 < n → IsDubnerSum n := by
  rfl

/-- Dubner's conjecture implies the twin prime conjecture unconditionally. -/
theorem DubnerConjecture.twinPrimeConjecture (h : DubnerConjecture) : TwinPrimeConjecture := by
  rw [twinPrimeConjecture_iff_infinite_members]
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  have hmax : ∀ t : ℕ, IsTwinPrimeMember t → t ≤ M := fun t ht ↦ hM ht
  have hev : Even (2 * M + 4210) := ⟨M + 2105, by omega⟩
  obtain ⟨t₁, t₂, ht₁, ht₂, hsum⟩ := h (2 * M + 4210) hev (by omega)
  have ht1 := hmax t₁ ht₁
  have ht2 := hmax t₂ ht₂
  omega

private def allRangeBool (P : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => if b ≤ a then true else if a + 1 = b then P a else false
  | d + 1, a, b => if b ≤ a then true else if a + 1 = b then P a
      else allRangeBool P d a ((a + b) / 2) && allRangeBool P d ((a + b) / 2) b

private lemma allRangeBool_spec {P : ℕ → Bool} :
    ∀ d a b, allRangeBool P d a b = true → ∀ n, a ≤ n → n < b → P n = true
  | 0, a, b, h, n, h1, h2 => by
    simp only [allRangeBool] at h
    split_ifs at h with hba h1b
    · omega
    · exact (by omega : n = a) ▸ h
  | d + 1, a, b, h, n, h1, h2 => by
    simp only [allRangeBool] at h
    split_ifs at h with hba h1b
    · omega
    · exact (by omega : n = a) ▸ h
    · simp only [Bool.and_eq_true] at h
      exact if hlt : n < (a + b) / 2 then allRangeBool_spec d a ((a + b) / 2) h.1 n h1 hlt
        else allRangeBool_spec d ((a + b) / 2) b h.2 n (by omega) h2

private def smallPrimes61 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private lemma primes_le_64_mem :
    allRangeBool (fun q ↦ !decide q.Prime || smallPrimes61.contains q) 7 0 65 = true := by
  decide

private def isPrimeLe4208 (m : ℕ) : Bool :=
  decide (2 ≤ m) && smallPrimes61.all fun q ↦ (m == q) || (m % q != 0)

private lemma prime_of_isPrimeLe4208 {m : ℕ} (hm : m ≤ 4208)
    (hok : isPrimeLe4208 m = true) : m.Prime := by
  simp only [isPrimeLe4208, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hok
  by_contra hnp
  have _hm2 : 2 ≤ m := hok.1
  have hqpr : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hqle : m.minFac ≤ 64 := by
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hnp
    rw [sq] at hsq
    by_contra hlt
    have : 65 * 65 ≤ m.minFac * m.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hmem : m.minFac ∈ smallPrimes61 := by
    have hspec := allRangeBool_spec 7 0 65 primes_le_64_mem m.minFac (Nat.zero_le _) (by omega)
    simpa [hqpr] using hspec
  rcases hok.2 m.minFac hmem with heq | hndvd
  · exact hnp (heq ▸ hqpr)
  · exact hndvd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))

private def hasSmallGoldbachWitness (n : ℕ) : Bool :=
  let ps : List ℕ :=
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
     97, 101, 103]
  ps.any fun p ↦ decide (p ≤ n) && isPrimeLe4208 (n - p)

private lemma isGoldbachSum_of_hasSmallGoldbachWitness {n : ℕ} (hle : n ≤ 4208)
    (h : hasSmallGoldbachWitness n = true) : IsGoldbachSum n := by
  simp only [hasSmallGoldbachWitness, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨p, hp_mem, hp_le, hnp⟩ := h
  have hp : p.Prime := by
    fin_cases hp_mem <;> decide
  exact ⟨p, n - p, hp, prime_of_isPrimeLe4208 (Nat.sub_le_of_le_add (by omega)) hnp,
    Nat.add_sub_of_le hp_le⟩

private lemma goldbach_block_1 :
    allRangeBool (fun k ↦ hasSmallGoldbachWitness (2 * k)) 8 2 251 = true := by decide

private lemma goldbach_block_2 :
    allRangeBool (fun k ↦ hasSmallGoldbachWitness (2 * k)) 8 251 501 = true := by decide

private lemma goldbach_block_3 :
    allRangeBool (fun k ↦ hasSmallGoldbachWitness (2 * k)) 8 501 751 = true := by decide

private lemma goldbach_block_4 :
    allRangeBool (fun k ↦ hasSmallGoldbachWitness (2 * k)) 8 751 1001 = true := by decide

private lemma goldbach_block_5 :
    allRangeBool (fun k ↦ hasSmallGoldbachWitness (2 * k)) 8 1001 1251 = true := by decide

private lemma goldbach_block_6 :
    allRangeBool (fun k ↦ hasSmallGoldbachWitness (2 * k)) 8 1251 1501 = true := by decide

private lemma goldbach_block_7 :
    allRangeBool (fun k ↦ hasSmallGoldbachWitness (2 * k)) 8 1501 1751 = true := by decide

private lemma goldbach_block_8 :
    allRangeBool (fun k ↦ hasSmallGoldbachWitness (2 * k)) 8 1751 2001 = true := by decide

private lemma goldbach_block_9 :
    allRangeBool (fun k ↦ hasSmallGoldbachWitness (2 * k)) 8 2001 2105 = true := by decide

/-- Exhaustive verification that every even integer `4 ≤ n ≤ 4208` is a Goldbach sum. -/
theorem isGoldbachSum_of_even_le_4208 {n : ℕ} (he : Even n) (h4 : 4 ≤ n) (hle : n ≤ 4208) :
    IsGoldbachSum n := by
  obtain ⟨k, rfl⟩ := he
  have hk2 : 2 ≤ k := by omega
  have hk2105 : k < 2105 := by omega
  refine isGoldbachSum_of_hasSmallGoldbachWitness hle ?_
  have hmem : ∀ a b : ℕ,
      allRangeBool (fun m ↦ hasSmallGoldbachWitness (2 * m)) 8 a b = true →
      a ≤ k → k < b → hasSmallGoldbachWitness (k + k) = true := fun a b hall hak hkb ↦ by
    rw [show k + k = 2 * k by omega]
    exact allRangeBool_spec 8 a b hall k hak hkb
  by_cases c1 : k ≤ 250
  · exact hmem 2 251 goldbach_block_1 hk2 (by omega)
  · by_cases c2 : k ≤ 500
    · exact hmem 251 501 goldbach_block_2 (by omega) (by omega)
    · by_cases c3 : k ≤ 750
      · exact hmem 501 751 goldbach_block_3 (by omega) (by omega)
      · by_cases c4 : k ≤ 1000
        · exact hmem 751 1001 goldbach_block_4 (by omega) (by omega)
        · by_cases c5 : k ≤ 1250
          · exact hmem 1001 1251 goldbach_block_5 (by omega) (by omega)
          · by_cases c6 : k ≤ 1500
            · exact hmem 1251 1501 goldbach_block_6 (by omega) (by omega)
            · by_cases c7 : k ≤ 1750
              · exact hmem 1501 1751 goldbach_block_7 (by omega) (by omega)
              · by_cases c8 : k ≤ 2000
                · exact hmem 1751 2001 goldbach_block_8 (by omega) (by omega)
                · exact hmem 2001 2105 goldbach_block_9 (by omega) hk2105

/-- Dubner's conjecture implies the binary Goldbach conjecture unconditionally. -/
theorem DubnerConjecture.goldbachConjecture (h : DubnerConjecture) : GoldbachConjecture := by
  intro n he h4
  by_cases hle : n ≤ 4208
  · exact isGoldbachSum_of_even_le_4208 he h4 hle
  · exact (h n he (by omega)).isGoldbachSum

/-- Dubner's conjecture implies the conjunction `GoldbachConjecture ∧ TwinPrimeConjecture`. -/
theorem DubnerConjecture.goldbach_and_twinPrime (h : DubnerConjecture) :
    GoldbachConjecture ∧ TwinPrimeConjecture :=
  ⟨h.goldbachConjecture, h.twinPrimeConjecture⟩

end PaperLib.Nat
