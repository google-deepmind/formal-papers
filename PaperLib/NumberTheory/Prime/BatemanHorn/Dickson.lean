module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.NumberTheory.Prime.Bunyakovsky.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Int.NatPrime
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Dickson's Conjecture and the First Hardy–Littlewood Twin Prime Conjecture

Formalization of Dickson's conjecture (Dickson 1904) and the first Hardy–Littlewood twin prime
conjecture (Hardy–Littlewood 1923, Conjecture B), including unconditional base cases,
congruence-obstruction witnesses, Euler-product convergence, and conditional consequences.

## Main declarations

- `PaperLib.Nat.HasNoLinearCongruenceObstruction`,
  `PaperLib.Nat.hasNoLinearCongruenceObstruction_def`,
  `PaperLib.Nat.hasNoLinearCongruenceObstruction_iff`,
  `PaperLib.Nat.hasNoLinearCongruenceObstruction_iff_zmod`,
  `PaperLib.Nat.exists_zmod_forall_add_mul_ne_zero_of_card_lt`,
  `PaperLib.Nat.hasNoLinearCongruenceObstruction_of_forall_prime_le`.
- `PaperLib.Nat.DicksonConjecture`, `PaperLib.Nat.dicksonConjecture_def`,
  `PaperLib.Nat.dicksonConjecture_iff`, `PaperLib.Nat.DicksonConjecture.to_type0`,
  `PaperLib.Nat.dicksonConjecture_empty`, `PaperLib.Nat.dicksonConjecture_unit`.
- `PaperLib.Nat.hasNoLinearCongruenceObstruction_twin_sophie_germain`,
  `PaperLib.Nat.not_hasNoLinearCongruenceObstruction_consecutive`,
  `PaperLib.Nat.not_hasNoLinearCongruenceObstruction_triplet`.
- `PaperLib.Nat.DicksonConjecture.twinSophieGermainPrimes_infinite`,
  `PaperLib.Nat.DicksonConjecture.twinPrimes_infinite`,
  `PaperLib.Nat.DicksonConjecture.sophieGermainPrimes_infinite`.
- `PaperLib.Nat.twinPrimeCount`, `PaperLib.Nat.twinPrimeCount_def`,
  `PaperLib.Nat.twinPrimeCount_mono`, `PaperLib.Nat.twinPrimeCount_eq_zero_of_lt_three`,
  `PaperLib.Nat.twinPrimeCount_bddAbove_of_finite`.
- `PaperLib.Nat.hardyLittlewoodTwinPrimeConstant`,
  `PaperLib.Nat.hardyLittlewoodTwinPrimeConstant_def`,
  `PaperLib.Nat.multipliable_hardyLittlewoodTwinPrimeConstant`,
  `PaperLib.Nat.hardyLittlewoodTwinPrimeConstant_pos`.
- `PaperLib.Nat.HardyLittlewoodTwinPrimeConjecture`,
  `PaperLib.Nat.hardyLittlewoodTwinPrimeConjecture_def`,
  `PaperLib.Nat.hardyLittlewoodTwinPrimeConjecture_iff`,
  `PaperLib.Nat.HardyLittlewoodTwinPrimeConjecture.dyadic_twinPrimeCount_isEquivalent`,
  `PaperLib.Nat.HardyLittlewoodTwinPrimeConjecture.eventually_dyadic_twinPrimeCount_ge`,
  `PaperLib.Nat.HardyLittlewoodTwinPrimeConjecture.eventually_twinPrimeCount_half_lt`,
  `PaperLib.Nat.HardyLittlewoodTwinPrimeConjecture.twinPrimes_infinite`.

## References

- L. E. Dickson (1904), *A new extension of Dirichlet's theorem on prime numbers*,
  Messenger of Math. 33, 155–161.
- G. H. Hardy and J. E. Littlewood (1923), *Some problems of 'Partitio numerorum'; III: On the
  expression of a number as a sum of primes*, Acta Math. 44, 1–70, `doi:10.1007/bf02403921`.
- H. L. Montgomery and R. C. Vaughan (2007), *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Univ. Press, `doi:10.1017/cbo9780511618314`.
* Thomas Garrison, Chris Seiler, Andrew Knowles, *Weakly Consecutive Sequences*,
  arXiv:2401.09497 (2024) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter
open scoped Topology

namespace PaperLib.Nat

/-! ### 1. Linear Congruence-Obstruction Freeness and Dickson's Conjecture -/

/-- A family of affine-linear forms `n ↦ a i + b i * n` has *no linear congruence obstruction*
if for every prime `p`, there exists `n : ℤ` such that `p` divides none of `a i + b i * n`. -/
@[expose]
def HasNoLinearCongruenceObstruction {ι : Type*} (a : ι → ℤ) (b : ι → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ n : ℤ, ∀ i : ι, ¬ ((p : ℤ) ∣ a i + (b i : ℤ) * n)

/-- Definitional equality for `PaperLib.Nat.HasNoLinearCongruenceObstruction`. -/
lemma hasNoLinearCongruenceObstruction_def {ι : Type*} (a : ι → ℤ) (b : ι → ℕ) :
    HasNoLinearCongruenceObstruction a b =
      (∀ p : ℕ, p.Prime → ∃ n : ℤ, ∀ i : ι, ¬ ((p : ℤ) ∣ a i + (b i : ℤ) * n)) := rfl

/-- Unfolding characterization of `PaperLib.Nat.HasNoLinearCongruenceObstruction`. -/
@[grind =]
theorem hasNoLinearCongruenceObstruction_iff {ι : Type*} {a : ι → ℤ} {b : ι → ℕ} :
    HasNoLinearCongruenceObstruction a b ↔
      ∀ p : ℕ, p.Prime → ∃ n : ℤ, ∀ i : ι, ¬ ((p : ℤ) ∣ a i + (b i : ℤ) * n) := Iff.rfl

private lemma zmod_add_mul_eq_zero_iff_dvd (a : ℤ) (b p : ℕ) (n : ℤ) :
    (a : ZMod p) + (b : ZMod p) * (n : ZMod p) = 0 ↔ (p : ℤ) ∣ a + (b : ℤ) * n := by
  have hcast : ((a + (b : ℤ) * n : ℤ) : ZMod p) = (a : ZMod p) + (b : ZMod p) * (n : ZMod p) := by
    simp
  rw [← hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma exists_zmod_of_exists_int {ι : Type*} {a : ι → ℤ} {b : ι → ℕ} {p : ℕ}
    (h : ∃ n : ℤ, ∀ i : ι, ¬ ((p : ℤ) ∣ a i + (b i : ℤ) * n)) :
    ∃ r : ZMod p, ∀ i : ι, (a i : ZMod p) + (b i : ZMod p) * r ≠ 0 := by
  obtain ⟨n, hn⟩ := h
  exact ⟨(n : ZMod p), fun i hi ↦ hn i ((zmod_add_mul_eq_zero_iff_dvd (a i) (b i) p n).mp hi)⟩

/-- Residue-field characterization of `PaperLib.Nat.HasNoLinearCongruenceObstruction`. -/
theorem hasNoLinearCongruenceObstruction_iff_zmod {ι : Type*} {a : ι → ℤ} {b : ι → ℕ} :
    HasNoLinearCongruenceObstruction a b ↔
      ∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ i : ι, (a i : ZMod p) + (b i : ZMod p) * r ≠ 0 := by
  refine ⟨fun h p hp ↦ exists_zmod_of_exists_int (h p hp), fun h p hp ↦ ?_⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨r, hr⟩ := h p hp
  refine ⟨(r.val : ℤ), fun i hdvd ↦ hr i ?_⟩
  have hval : ((r.val : ℤ) : ZMod p) = r := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← hval]
  exact (zmod_add_mul_eq_zero_iff_dvd (a i) (b i) p (r.val : ℤ)).mpr hdvd

/-- Pigeonhole root-counting bound in `ZMod p`: if `p` is prime with `Fintype.card ι < p` and `p`
divides none of `b i`, then some `r : ZMod p` avoids all congruences `a i + b i * r ≡ 0`. -/
theorem exists_zmod_forall_add_mul_ne_zero_of_card_lt {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (b : ι → ℕ) {p : ℕ} (hp : p.Prime)
    (hcard : Fintype.card ι < p) (hb : ∀ i : ι, ¬ (p ∣ b i)) :
    ∃ r : ZMod p, ∀ i : ι, (a i : ZMod p) + (b i : ZMod p) * r ≠ 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let bad : Finset (ZMod p) := Finset.univ.image fun i : ι ↦ -(a i : ZMod p) * (b i : ZMod p)⁻¹
  have hbad_lt : bad.card < (Finset.univ : Finset (ZMod p)).card := by
    calc bad.card ≤ (Finset.univ : Finset ι).card := Finset.card_image_le
      _ = Fintype.card ι := Finset.card_univ
      _ < p := hcard
      _ = Fintype.card (ZMod p) := (ZMod.card p).symm
      _ = (Finset.univ : Finset (ZMod p)).card := Finset.card_univ.symm
  by_contra hall
  push Not at hall
  have hsub : (Finset.univ : Finset (ZMod p)) ⊆ bad := by
    intro r _
    obtain ⟨i, hi⟩ := hall r
    have hbi : (b i : ZMod p) ≠ 0 := fun hb0 ↦ hb i ((ZMod.natCast_eq_zero_iff (b i) p).mp hb0)
    have hr_eq : r = -(a i : ZMod p) * (b i : ZMod p)⁻¹ := by
      have h1 : (b i : ZMod p) * r = -(a i : ZMod p) := eq_neg_of_add_eq_zero_right hi
      calc r = (b i : ZMod p)⁻¹ * ((b i : ZMod p) * r) := by rw [inv_mul_cancel_left₀ hbi]
        _ = -(a i : ZMod p) * (b i : ZMod p)⁻¹ := by rw [h1]; ring
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hr_eq.symm⟩
  exact hbad_lt.not_ge (Finset.card_le_card hsub)

/-- Finite-prime reduction for `PaperLib.Nat.HasNoLinearCongruenceObstruction` up to `B`. -/
theorem hasNoLinearCongruenceObstruction_of_forall_prime_le {ι : Type*} [Fintype ι]
    (a : ι → ℤ) (b : ι → ℕ) (B : ℕ) (hcard : Fintype.card ι ≤ B)
    (hb : ∀ i : ι, 0 < b i ∧ b i ≤ B)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ B → ∃ n : ℤ, ∀ i : ι, ¬ ((p : ℤ) ∣ a i + (b i : ℤ) * n)) :
    HasNoLinearCongruenceObstruction a b := by
  rw [hasNoLinearCongruenceObstruction_iff_zmod]
  intro p hp
  by_cases hpB : p ≤ B
  · exact exists_zmod_of_exists_int (hsmall p hp hpB)
  · exact exists_zmod_forall_add_mul_ne_zero_of_card_lt a b hp
      (lt_of_le_of_lt hcard (_root_.Nat.lt_of_not_le hpB))
      (fun i ↦ _root_.Nat.not_dvd_of_pos_of_lt (hb i).1
        (lt_of_le_of_lt (hb i).2 (_root_.Nat.lt_of_not_le hpB)))

/-- **Dickson's Conjecture (1904)**: for any finite family of linear forms `a i + b i * n` with
`0 < b i` having no linear congruence obstruction, infinitely many `n > 0` yield primes. -/
@[expose]
def DicksonConjecture : Prop :=
  ∀ {ι : Type*} [Fintype ι] (a : ι → ℤ) (b : ι → ℕ),
    (∀ i, 0 < b i) → HasNoLinearCongruenceObstruction a b →
    {n : ℕ | 0 < n ∧ ∀ i, ∃ q : ℕ, q.Prime ∧ a i + (b i : ℤ) * n = q}.Infinite

/-- Definitional equality for `PaperLib.Nat.DicksonConjecture`. -/
lemma dicksonConjecture_def.{u} :
    DicksonConjecture.{u} =
      (∀ {ι : Type u} [Fintype ι] (a : ι → ℤ) (b : ι → ℕ),
        (∀ i, 0 < b i) → HasNoLinearCongruenceObstruction a b →
        {n : ℕ | 0 < n ∧ ∀ i, ∃ q : ℕ, q.Prime ∧ a i + (b i : ℤ) * n = q}.Infinite) := rfl

/-- Unfolding characterization of `PaperLib.Nat.DicksonConjecture`. -/
@[grind =]
theorem dicksonConjecture_iff.{u} :
    DicksonConjecture.{u} ↔
      ∀ {ι : Type u} [Fintype ι] (a : ι → ℤ) (b : ι → ℕ),
        (∀ i, 0 < b i) → HasNoLinearCongruenceObstruction a b →
        {n : ℕ | 0 < n ∧ ∀ i, ∃ q : ℕ, q.Prime ∧ a i + (b i : ℤ) * n = q}.Infinite := Iff.rfl

/-- Universe-lifting specialization of `PaperLib.Nat.DicksonConjecture` to `Type 0`. -/
theorem DicksonConjecture.to_type0.{u} (hD : DicksonConjecture.{u}) : DicksonConjecture.{0} := by
  rw [dicksonConjecture_iff] at hD ⊢
  intro ι _ a b hb hobs
  refine Set.Infinite.mono (fun n hn ↦ ?_)
    (hD (fun x : ULift.{u} ι ↦ a x.down) (fun x : ULift.{u} ι ↦ b x.down)
      (fun x ↦ hb x.down) fun p hp ↦ ?_)
  · exact ⟨hn.1, fun i ↦ hn.2 ⟨i⟩⟩
  · obtain ⟨m, hm⟩ := hobs p hp
    exact ⟨m, fun x ↦ hm x.down⟩

/-! ### 2. Unconditional Base Cases and Congruence Obstruction Witnesses -/

/-- Empty-index base case of Dickson's conjecture. -/
theorem dicksonConjecture_empty :
    ∀ (a : Empty → ℤ) (b : Empty → ℕ),
      {n : ℕ | 0 < n ∧ ∀ i, ∃ q : ℕ, q.Prime ∧ a i + (b i : ℤ) * n = q}.Infinite := by
  intro _ _
  rw [Set.infinite_iff_exists_gt]
  exact fun N ↦ ⟨N + 1, ⟨_root_.Nat.succ_pos N, fun i ↦ Empty.elim i⟩,
    _root_.Nat.lt_succ_self N⟩

/-- Univariate base case of Dickson's conjecture (Dirichlet's theorem on primes in arithmetic
progressions). -/
theorem dicksonConjecture_unit :
    ∀ (a : Unit → ℤ) (b : Unit → ℕ),
      (∀ i, 0 < b i) → HasNoLinearCongruenceObstruction a b →
      {n : ℕ | 0 < n ∧ ∀ i, ∃ q : ℕ, q.Prime ∧ a i + (b i : ℤ) * n = q}.Infinite := by
  intro a b hb hobs
  have hb_pos : (0 : ℤ) < (b () : ℤ) := Int.natCast_pos.mpr (hb ())
  have hcop : Int.gcd (b () : ℤ) (a ()) = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := _root_.Nat.exists_prime_and_dvd hne
    obtain ⟨n, hn⟩ := hobs p hp
    apply hn ()
    exact dvd_add
      (dvd_trans (Int.natCast_dvd_natCast.mpr hpd) (Int.gcd_dvd_right (b () : ℤ) (a ())))
      (dvd_mul_of_dvd_left
        (dvd_trans (Int.natCast_dvd_natCast.mpr hpd) (Int.gcd_dvd_left (b () : ℤ) (a ()))) n)
  have hdir := PaperLib.Polynomial.infinite_prime_int_mul_add_of_coprime hb_pos hcop
  refine Set.Infinite.mono (fun n hn ↦ ?_) hdir
  refine ⟨_root_.Nat.succ_le_iff.mp hn.1, fun i ↦ ?_⟩
  rcases i with ⟨⟩
  have hval_pos : 0 < a () + (b () : ℤ) * (n : ℤ) := by linarith [hn.2.1]
  have hval_prime : _root_.Prime (a () + (b () : ℤ) * (n : ℤ)) := by
    simpa [add_comm] using hn.2.2
  have hq_cast : (((a () + (b () : ℤ) * (n : ℤ)).toNat : ℕ) : ℤ) =
      a () + (b () : ℤ) * (n : ℤ) := Int.toNat_of_nonneg hval_pos.le
  exact ⟨(a () + (b () : ℤ) * (n : ℤ)).toNat,
    _root_.Nat.prime_iff_prime_int.mpr (by simpa [hq_cast] using hval_prime), hq_cast.symm⟩

/-- Admissible simultaneous twin and Sophie Germain constellation `n, 2n + 1, n + 2` has no
linear congruence obstruction (`n = 1` at `p = 2`, `n = 2` at `p = 3`,
and root counting for `p ≥ 5`). -/
theorem hasNoLinearCongruenceObstruction_twin_sophie_germain :
    HasNoLinearCongruenceObstruction ![0, 1, 2] ![1, 2, 1] := by
  refine hasNoLinearCongruenceObstruction_of_forall_prime_le ![0, 1, 2] ![1, 2, 1] 3
    (by simp) (fun i ↦ by fin_cases i <;> decide) fun p hp hp3 ↦ ?_
  have hp2 : 2 ≤ p := hp.two_le
  rcases (by omega : p = 2 ∨ p = 3) with rfl | rfl
  · exact ⟨1, fun i ↦ by fin_cases i <;> decide⟩
  · exact ⟨2, fun i ↦ by fin_cases i <;> decide⟩

/-- Negative witness: `n, n + 1` has a congruence obstruction at `p = 2`. -/
theorem not_hasNoLinearCongruenceObstruction_consecutive :
    ¬ HasNoLinearCongruenceObstruction ![0, 1] ![1, 1] := by
  intro h; obtain ⟨n, hn⟩ := h 2 _root_.Nat.prime_two
  have h0 : ¬ ((2 : ℤ) ∣ n) := by simpa using hn 0
  have h1 : ¬ ((2 : ℤ) ∣ 1 + n) := by simpa using hn 1
  omega

/-- Negative witness: `n, n + 2, n + 4` has a congruence obstruction at `p = 3`. -/
theorem not_hasNoLinearCongruenceObstruction_triplet :
    ¬ HasNoLinearCongruenceObstruction ![0, 2, 4] ![1, 1, 1] := by
  intro h; obtain ⟨n, hn⟩ := h 3 _root_.Nat.prime_three
  have h0 : ¬ ((3 : ℤ) ∣ n) := by simpa using hn 0
  have h2 : ¬ ((3 : ℤ) ∣ 2 + n) := by simpa using hn 1
  have h4 : ¬ ((3 : ℤ) ∣ 4 + n) := by simpa using hn 2
  omega

/-! ### 3. Conditional Consequences of Dickson's Conjecture -/

/-- Under Dickson's conjecture, there are infinitely many simultaneous twin and Sophie Germain
primes `p` (with `p`, `2p + 1`, and `p + 2` all prime). -/
theorem DicksonConjecture.twinSophieGermainPrimes_infinite (hD : DicksonConjecture) :
    {p : ℕ | p.Prime ∧ (2 * p + 1).Prime ∧ (p + 2).Prime}.Infinite := by
  have hinf := hD.to_type0 ![0, 1, 2] ![1, 2, 1] (fun i ↦ by fin_cases i <;> decide)
    hasNoLinearCongruenceObstruction_twin_sophie_germain
  refine hinf.mono fun n hn ↦ ?_
  obtain ⟨q0, hq0, heq0⟩ := hn.2 0
  obtain ⟨q1, hq1, heq1⟩ := hn.2 1
  obtain ⟨q2, hq2, heq2⟩ := hn.2 2
  have heq0' : (n : ℤ) = (q0 : ℤ) := by simpa using heq0
  have heq1' : 1 + 2 * (n : ℤ) = (q1 : ℤ) := by simpa using heq1
  have heq2' : 2 + (n : ℤ) = (q2 : ℤ) := by simpa using heq2
  exact ⟨(by omega : n = q0) ▸ hq0, (by omega : 2 * n + 1 = q1) ▸ hq1,
    (by omega : n + 2 = q2) ▸ hq2⟩

/-- Under Dickson's conjecture, there are infinitely many twin primes `p`. -/
theorem DicksonConjecture.twinPrimes_infinite (hD : DicksonConjecture) :
    {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite := by
  refine hD.twinSophieGermainPrimes_infinite.mono fun _ hp ↦ ?_
  exact ⟨hp.1, hp.2.2⟩

/-- Under Dickson's conjecture, there are infinitely many Sophie Germain primes `p`. -/
theorem DicksonConjecture.sophieGermainPrimes_infinite (hD : DicksonConjecture) :
    {p : ℕ | p.Prime ∧ (2 * p + 1).Prime}.Infinite := by
  refine hD.twinSophieGermainPrimes_infinite.mono fun _ hp ↦ ?_
  exact ⟨hp.1, hp.2.1⟩

/-! ### 4. The Twin Prime Counting Function and Twin Prime Constant -/

/-- The twin prime counting function `π₂(X)`, counting primes `p ≤ X` with `p + 2` prime. -/
@[expose]
noncomputable def twinPrimeCount (X : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊X⌋₊).filter (fun p ↦ p.Prime ∧ (p + 2).Prime)).card

/-- Definitional equality for `PaperLib.Nat.twinPrimeCount`. -/
lemma twinPrimeCount_def (X : ℝ) :
    twinPrimeCount X = ((Finset.Icc 1 ⌊X⌋₊).filter (fun p ↦ p.Prime ∧ (p + 2).Prime)).card :=
  rfl

/-- `PaperLib.Nat.twinPrimeCount` is monotone on `ℝ`. -/
theorem twinPrimeCount_mono : Monotone twinPrimeCount := fun _ _ hXY ↦
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right
    (_root_.Nat.floor_mono hXY)))

/-- For `X < 3`, there are no twin primes `p ≤ X`, so `PaperLib.Nat.twinPrimeCount X = 0`. -/
@[simp]
theorem twinPrimeCount_eq_zero_of_lt_three {X : ℝ} (hX : X < 3) :
    twinPrimeCount X = 0 := by
  rw [twinPrimeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  have hfl : ⌊X⌋₊ ≤ 2 := by
    rcases lt_or_ge X 0 with hneg | hnn
    · rw [_root_.Nat.floor_of_nonpos hneg.le]; exact _root_.Nat.zero_le 2
    · have hlt : ⌊X⌋₊ < 3 := (_root_.Nat.floor_lt hnn).mpr (by exact_mod_cast hX); omega
  have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
  have hp2 : p ≤ 2 := (Finset.mem_Icc.mp hp).2.trans hfl
  rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl
  · exact fun h ↦ _root_.Nat.not_prime_one h.1
  · exact fun h ↦ by norm_num at h

/-- If the set of twin primes were finite, `PaperLib.Nat.twinPrimeCount X` would be bounded
above. -/
theorem twinPrimeCount_bddAbove_of_finite (hfin : {p : ℕ | p.Prime ∧ (p + 2).Prime}.Finite) :
    ∃ N : ℕ, ∀ X : ℝ, twinPrimeCount X ≤ N := by
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N, fun X ↦ ?_⟩
  rw [twinPrimeCount_def]
  have hsub : (Finset.Icc 1 ⌊X⌋₊).filter (fun p ↦ p.Prime ∧ (p + 2).Prime) ⊆ Finset.Icc 1 N := by
    intro p hp; rw [Finset.mem_filter, Finset.mem_Icc] at hp
    exact Finset.mem_Icc.mpr ⟨hp.1.1, hN hp.2⟩
  exact (Finset.card_le_card hsub).trans (by simp)

/-- The Hardy–Littlewood twin prime constant
`C₂ = ∏_{p > 2} (1 - 1 / (p - 1) ^ 2) ≈ 0.6601618...`. -/
@[expose]
noncomputable def hardyLittlewoodTwinPrimeConstant : ℝ :=
  ∏' p : _root_.Nat.Primes, if 2 < (p : ℕ) then 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2 else 1

/-- Definitional equality for `PaperLib.Nat.hardyLittlewoodTwinPrimeConstant`. -/
lemma hardyLittlewoodTwinPrimeConstant_def :
    hardyLittlewoodTwinPrimeConstant =
      ∏' p : _root_.Nat.Primes,
        if 2 < (p : ℕ) then 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2 else 1 := rfl

private noncomputable def hlTwinFactor (p : _root_.Nat.Primes) : ℝ :=
  if 2 < (p : ℕ) then 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2 else 1

private noncomputable def hlTwinShift (p : _root_.Nat.Primes) : ℝ :=
  if 2 < (p : ℕ) then -(1 / (((p : ℕ) : ℝ) - 1) ^ 2) else 0

private lemma hlTwinFactor_eq_one_add (p : _root_.Nat.Primes) :
    hlTwinFactor p = 1 + hlTwinShift p := by
  dsimp only [hlTwinFactor, hlTwinShift]; split_ifs <;> ring

private lemma hlTwinFactor_pos (p : _root_.Nat.Primes) : 0 < hlTwinFactor p := by
  dsimp only [hlTwinFactor]; split_ifs with hp
  · have hp3 : (3 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hp
    have hdiv : 1 / (((p : ℕ) : ℝ) - 1) ^ 2 ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  · exact zero_lt_one

private lemma summable_hlTwinShift : Summable hlTwinShift := by
  have hbase : Summable (fun p : _root_.Nat.Primes ↦ 4 * (1 / ((p : ℕ) : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr _root_.Nat.one_lt_two).comp_injective
      Subtype.val_injective).mul_left 4
  refine hbase.of_norm_bounded fun p ↦ ?_
  dsimp only [hlTwinShift]; split_ifs with hp
  · have hp3 : (3 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hp
    have hp_pos : (0 : ℝ) < (p : ℕ) := by linarith
    have hsub_pos : (0 : ℝ) < ((p : ℕ) : ℝ) - 1 := by linarith
    rw [Real.norm_of_nonpos (neg_nonpos.mpr (by positivity))]
    have hdiv : 1 / (((p : ℕ) : ℝ) - 1) ^ 2 ≤ 4 * (1 / ((p : ℕ) : ℝ) ^ 2) := by
      rw [mul_one_div, div_le_div_iff₀ (pow_pos hsub_pos 2) (pow_pos hp_pos 2)]; nlinarith
    linarith
  · simp

private lemma summable_log_hlTwinFactor :
    Summable (fun p : _root_.Nat.Primes ↦ Real.log (hlTwinFactor p)) := by
  simpa only [← hlTwinFactor_eq_one_add] using
    Real.summable_log_one_add_of_summable summable_hlTwinShift

/-- The Euler product defining `PaperLib.Nat.hardyLittlewoodTwinPrimeConstant` is multipliable. -/
theorem multipliable_hardyLittlewoodTwinPrimeConstant :
    Multipliable
      (fun p : _root_.Nat.Primes ↦
        if 2 < (p : ℕ) then 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2 else 1) :=
  Real.multipliable_of_summable_log hlTwinFactor_pos summable_log_hlTwinFactor

/-- The Hardy–Littlewood twin prime constant is strictly positive (`0 < C₂`). -/
theorem hardyLittlewoodTwinPrimeConstant_pos : 0 < hardyLittlewoodTwinPrimeConstant := by
  rw [hardyLittlewoodTwinPrimeConstant_def]
  change 0 < ∏' p : _root_.Nat.Primes, hlTwinFactor p
  rw [← Real.rexp_tsum_eq_tprod hlTwinFactor_pos summable_log_hlTwinFactor]
  exact Real.exp_pos _

/-! ### 5. The First Hardy–Littlewood Twin Prime Conjecture and Dyadic Lower Bounds -/

/-- **First Hardy–Littlewood Twin Prime Conjecture (Hardy–Littlewood 1923, Conjecture B)**:
`π₂(X) ~ 2 C₂ X / (log X)^2` as `X → ∞`. -/
@[expose]
def HardyLittlewoodTwinPrimeConjecture : Prop :=
  (fun X : ℝ ↦ (twinPrimeCount X : ℝ)) ~[Filter.atTop]
    (fun X : ℝ ↦ 2 * hardyLittlewoodTwinPrimeConstant * (X / (Real.log X) ^ 2))

/-- Definitional equality for `PaperLib.Nat.HardyLittlewoodTwinPrimeConjecture`. -/
lemma hardyLittlewoodTwinPrimeConjecture_def :
    HardyLittlewoodTwinPrimeConjecture =
      ((fun X : ℝ ↦ (twinPrimeCount X : ℝ)) ~[Filter.atTop]
        (fun X : ℝ ↦ 2 * hardyLittlewoodTwinPrimeConstant * (X / (Real.log X) ^ 2))) := rfl

/-- Unfolding characterization of `PaperLib.Nat.HardyLittlewoodTwinPrimeConjecture`. -/
@[simp, grind =]
theorem hardyLittlewoodTwinPrimeConjecture_iff :
    HardyLittlewoodTwinPrimeConjecture ↔
      (fun X : ℝ ↦ (twinPrimeCount X : ℝ)) ~[Filter.atTop]
        (fun X : ℝ ↦ 2 * hardyLittlewoodTwinPrimeConstant * (X / (Real.log X) ^ 2)) := Iff.rfl

private lemma tendsto_dyadic_log_ratio :
    Tendsto (fun X : ℝ ↦ ((X / 2) / (Real.log (X / 2)) ^ 2) / (X / (Real.log X) ^ 2))
      atTop (𝓝 (1 / 2)) := by
  have hsub : Tendsto (fun X : ℝ ↦ 1 - Real.log 2 / Real.log X) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  have htarget : Tendsto (fun X : ℝ ↦ (1 / 2 : ℝ) * ((1 - Real.log 2 / Real.log X)⁻¹) ^ 2)
      atTop (𝓝 (1 / 2)) := by
    simpa using ((hsub.inv₀ one_ne_zero).pow 2).const_mul (1 / 2 : ℝ)
  refine htarget.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with X hX
  have hX_pos : 0 < X := by linarith
  have hlogX_ne : Real.log X ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hlogX2_ne : Real.log (X / 2) ≠ 0 := (Real.log_pos (by linarith : 1 < X / 2)).ne'
  rw [Real.log_div hX_pos.ne' two_ne_zero] at hlogX2_ne ⊢
  field_simp

/-- Under the first Hardy–Littlewood twin prime conjecture, for every `0 < c < C₂ / (log 2)^2`,
the dyadic twin prime count `π₂(X) - π₂(X / 2)` is eventually at least `c * (X / (log₂ X)^2)`. -/
theorem HardyLittlewoodTwinPrimeConjecture.eventually_dyadic_twinPrimeCount_ge
    (hHL : HardyLittlewoodTwinPrimeConjecture) {c : ℝ} (hc0 : 0 < c)
    (hc : c < hardyLittlewoodTwinPrimeConstant / (Real.log 2) ^ 2) :
    ∀ᶠ X : ℝ in Filter.atTop,
      c * (X / (Real.logb 2 X) ^ 2) ≤ (twinPrimeCount X : ℝ) - (twinPrimeCount (X / 2) : ℝ) := by
  set C₂ : ℝ := hardyLittlewoodTwinPrimeConstant
  have hC₂ : 0 < C₂ := hardyLittlewoodTwinPrimeConstant_pos
  let M : ℝ → ℝ := fun X ↦ X / (Real.log X) ^ 2
  have hM_pos : ∀ᶠ X : ℝ in atTop, 0 < M X :=
    (eventually_gt_atTop (1 : ℝ)).mono fun _ hX ↦
      _root_.div_pos (zero_lt_one.trans hX) (pow_pos (Real.log_pos hX) 2)
  have hratio_one : Tendsto (fun X : ℝ ↦ (twinPrimeCount X : ℝ) / (2 * C₂ * M X)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one
      (hM_pos.mono fun _ h ↦ (mul_pos (mul_pos zero_lt_two hC₂) h).ne')).mp hHL
  have hlim1 : Tendsto (fun X : ℝ ↦ (twinPrimeCount X : ℝ) / M X) atTop (𝓝 (2 * C₂)) := by
    refine ((hratio_one.const_mul (2 * C₂)).congr' ?_).trans (by simp)
    filter_upwards [hM_pos] with X hMX
    have hMX_ne : M X ≠ 0 := hMX.ne'
    field_simp
  have hlim2 : Tendsto (fun X : ℝ ↦ (twinPrimeCount (X / 2) : ℝ) / M X) atTop (𝓝 C₂) := by
    have hprod := ((hratio_one.comp (tendsto_id.atTop_div_const zero_lt_two)).const_mul
      (2 * C₂)).mul tendsto_dyadic_log_ratio
    rw [show 2 * C₂ * 1 * (1 / 2 : ℝ) = C₂ by ring] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with X hX
    have hX_ne : X ≠ 0 := (by linarith : 0 < X).ne'
    have hlogX : Real.log X ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlogX2 : Real.log (X / 2) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hMX_ne : M X ≠ 0 :=
      (_root_.div_pos (by linarith) (pow_pos (Real.log_pos (by linarith)) 2)).ne'
    have hMX2_ne : M (X / 2) ≠ 0 :=
      (_root_.div_pos (by linarith) (pow_pos (Real.log_pos (by linarith)) 2)).ne'
    dsimp only [M, Function.comp_apply, id_eq] at hMX_ne hMX2_ne ⊢; field_simp
  have hdiff_lim :
      Tendsto (fun X : ℝ ↦ ((twinPrimeCount X : ℝ) - (twinPrimeCount (X / 2) : ℝ)) / M X)
        atTop (𝓝 C₂) := by
    simpa [sub_div, show 2 * C₂ - C₂ = C₂ by ring] using hlim1.sub hlim2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_lim :
      Tendsto (fun X : ℝ ↦ ((twinPrimeCount X : ℝ) - (twinPrimeCount (X / 2) : ℝ)) /
        (c * (X / (Real.logb 2 X) ^ 2))) atTop (𝓝 ((C₂ / (Real.log 2) ^ 2) / c)) := by
    refine ((hdiff_lim.div_const ((Real.log 2) ^ 2)).div_const c).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    have hc_ne : c ≠ 0 := hc0.ne'
    have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
    have hlogX_ne : Real.log X ≠ 0 := (Real.log_pos hX).ne'
    have hX_ne : X ≠ 0 := (zero_lt_one.trans hX).ne'
    rw [Real.logb]; dsimp only [M]; field_simp
  filter_upwards [hlogb_lim.eventually (Ioi_mem_nhds ((one_lt_div hc0).mpr hc)),
    eventually_gt_atTop (1 : ℝ)] with X hX_gt hX1
  have hlogb_pos : 0 < Real.logb 2 X := _root_.div_pos (Real.log_pos hX1) hlog2_pos
  have hB_pos : 0 < c * (X / (Real.logb 2 X) ^ 2) :=
    mul_pos hc0 (_root_.div_pos (zero_lt_one.trans hX1) (pow_pos hlogb_pos 2))
  exact ((one_lt_div hB_pos).mp hX_gt).le

/-- Under the first Hardy–Littlewood twin prime conjecture, `π₂(X / 2) < π₂(X)` for all
sufficiently large `X`, so every dyadic interval `(X / 2, X]` contains at least one twin prime. -/
theorem HardyLittlewoodTwinPrimeConjecture.eventually_twinPrimeCount_half_lt
    (hHL : HardyLittlewoodTwinPrimeConjecture) :
    ∀ᶠ X : ℝ in Filter.atTop, twinPrimeCount (X / 2) < twinPrimeCount X := by
  have hC₂ : 0 < hardyLittlewoodTwinPrimeConstant := hardyLittlewoodTwinPrimeConstant_pos
  have hlog2 : 0 < (Real.log 2) ^ 2 := pow_pos (Real.log_pos one_lt_two) 2
  set c : ℝ := hardyLittlewoodTwinPrimeConstant / (2 * (Real.log 2) ^ 2)
  have hc0 : 0 < c := _root_.div_pos hC₂ (mul_pos zero_lt_two hlog2)
  have hc : c < hardyLittlewoodTwinPrimeConstant / (Real.log 2) ^ 2 := by
    dsimp only [c]; rw [div_lt_div_iff₀ (mul_pos zero_lt_two hlog2) hlog2]; nlinarith
  filter_upwards [hHL.eventually_dyadic_twinPrimeCount_ge hc0 hc, eventually_gt_atTop (1 : ℝ)]
    with X hge hX1
  have hpos : 0 < c * (X / (Real.logb 2 X) ^ 2) := mul_pos hc0
    (_root_.div_pos (zero_lt_one.trans hX1)
      (pow_pos (_root_.div_pos (Real.log_pos hX1) (Real.log_pos one_lt_two)) 2))
  exact _root_.Nat.cast_lt.mp (sub_pos.mp (lt_of_lt_of_le hpos hge))

/-- Under the first Hardy–Littlewood twin prime conjecture, there are infinitely many twin
primes. -/
theorem HardyLittlewoodTwinPrimeConjecture.twinPrimes_infinite
    (hHL : HardyLittlewoodTwinPrimeConjecture) :
    {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite := by
  by_contra hfin; rw [Set.not_infinite] at hfin
  obtain ⟨N, hN⟩ := twinPrimeCount_bddAbove_of_finite hfin
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hHL.eventually_twinPrimeCount_half_lt
  set X₁ : ℝ := max X₀ 1
  have hX₁_pos : 0 < X₁ := lt_of_lt_of_le zero_lt_one (le_max_right X₀ 1)
  let f : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * X₁
  have hf_ge : ∀ k : ℕ, X₀ ≤ f k := fun k ↦
    (le_max_left X₀ 1).trans (by have := one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := k); nlinarith)
  have hle : ∀ k : ℕ, k ≤ twinPrimeCount (f k) := fun k ↦ by
    induction k with
    | zero => exact _root_.Nat.zero_le _
    | succ k ih =>
        have hstep := hX₀ (f (k + 1)) (hf_ge (k + 1))
        rw [show f (k + 1) / 2 = f k by dsimp only [f]; rw [pow_succ]; ring] at hstep
        omega
  exact absurd (hle (N + 1)) (not_le_of_gt (_root_.Nat.lt_succ_of_le (hN (f (N + 1)))))

end PaperLib.Nat
