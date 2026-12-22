/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD

/-!
# Small-Prime Chinese Remainder Theorem Reconstruction and Finite-Field Lagrange Interpolation

This module develops explicit polynomial-time arithmetic over small primes and finite fields
`ZMod p` on multi-stack Turing machines (`Computability.ComputableInPolyTime`), proved strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Small-prime product lower bound** (`crtM`, `isPrimeBool`, `crtPrimes`, `crtPrimesPrefix`,
   `crtPrimes_prod_gt`, `crtPrimesPrefix_prod_gt`): using the central binomial factorization bound
   (`Nat.four_pow_lt_mul_centralBinom`, `Nat.prod_pow_factorization_choose`), for every `L ≥ 1024`
   and `B ≤ L`, the primes in `(L, 2 * crtM L B]` have product exceeding `2 ^ B`; taking the first
   `B` such primes (`crtPrimesPrefix L B`) preserves the `2 ^ B` product lower bound while bounding
   the prime count by `B` independently of `L`.
2. **Modular inverse and Chinese Remainder Theorem reconstruction** (`invMod`, `mul_invMod_mod`,
   `cast_invMod`, `crtReconstruct`, `crtReconstruct_eq`) together with polynomial-time certificates.
3. **Concrete polynomial-time Lagrange interpolation over `ZMod p` and Lipton's line decoder**
   (`tableMatrixMod`, `lagrangeBasisNat`, `lagrangeEvalNat`, `cast_lagrangeEvalNat_eq_eval`,
   `liptonDecodeNat`, `liptonDecodeNat_eq_permanent`).

## Main definitions

* `PaperLib.Computability.Complexity.crtM`, `PaperLib.Computability.Complexity.crtPrimes`,
  `PaperLib.Computability.Complexity.crtPrimesPrefix`: small-prime range parameters and generators.
* `PaperLib.Computability.Complexity.invMod`,
  `PaperLib.Computability.Complexity.crtReconstruct`: modular inversion and CRT recovery.
* `PaperLib.Computability.Complexity.tableMatrixMod`,
  `PaperLib.Computability.Complexity.lagrangeBasisNat`,
  `PaperLib.Computability.Complexity.lagrangeEvalNat`,
  `PaperLib.Computability.Complexity.liptonDecodeNat`: finite-field matrix reduction, Lagrange
  interpolation, and Lipton line decoder.

## Main results

* `PaperLib.Computability.Complexity.crtPrimes_prod_gt`,
  `PaperLib.Computability.Complexity.crtPrimesPrefix_prod_gt`: prime-product lower bounds.
* `PaperLib.Computability.Complexity.crtReconstruct_eq`: exact CRT recovery for distinct primes.
* `PaperLib.Computability.Complexity.cast_lagrangeEvalNat_eq_eval`,
  `PaperLib.Computability.Complexity.liptonDecodeNat_eq_permanent`: algebraic exactness of concrete
  Lagrange interpolation and Lipton's permanent line decoder.

## References

* R. J. Lipton, *New Directions in Testing* (1991), in Distributed Computing and Cryptography,
  DIMACS Series in Discrete Mathematics and Theoretical Computer Science, Vol. 2, American
  Mathematical Society, 191–202, ISBN 978-0-8218-6590-3.
* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra* (3rd ed., 2013), Cambridge
  University Press, Chapter 5, ISBN 978-1-107-03903-2.

## Tags

Chinese Remainder Theorem, prime products, Lagrange interpolation, Lipton random self-reduction,
polynomial time
-/

public section

namespace PaperLib.Computability.Complexity

open Finset Matrix Polynomial _root_.Computability PaperLib.Computability
  PaperLib.Computability.PolyCombinators

/-! ### 1. Small-prime product bound and Chinese Remainder Theorem reconstruction -/

/-- Upper half-bound parameter `crtM L B := 4 * (L + 1) * (L.size + 2) + B` so that the primes in
`(L, 2 * crtM L B]` have product strictly exceeding `2 ^ B` whenever `1024 ≤ L` and `B ≤ L`. -/
def crtM (L B : ℕ) : ℕ :=
  4 * (L + 1) * (L.size + 2) + B

private lemma sixteen_mul_add_le_two_pow_pred {s : ℕ} (hs : 11 ≤ s) :
    16 * (s + 2) + 2 ≤ 2 ^ (s - 1) := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 16 * (k + 1 + 2) + 2 ≤ 2 * (16 * (k + 2) + 2) := by omega
    calc
      16 * (k + 1 + 2) + 2 ≤ 2 * (16 * (k + 2) + 2) := h1
      _ ≤ 2 * 2 ^ (k - 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1 - 1) := by
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, Nat.pow_succ]; ring

theorem two_mul_crtM_le_sq {L B : ℕ} (hL : 1024 ≤ L) (hB : B ≤ L) :
    2 * crtM L B ≤ L ^ 2 := by
  have hL_size_ge : 11 ≤ L.size := by
    have hnot : ¬ L < 2 ^ 10 := by omega
    have hns : ¬ L.size ≤ 10 := fun h ↦ hnot (Nat.size_le.mp h)
    omega
  have hpow_le : 2 ^ (L.size - 1) ≤ L := by
    by_contra hlt
    push Not at hlt
    have hsz : L.size ≤ L.size - 1 := Nat.size_le.mpr hlt
    omega
  have h16 : 16 * (L.size + 2) + 2 ≤ L :=
    (sixteen_mul_add_le_two_pow_pred hL_size_ge).trans hpow_le
  dsimp only [crtM]
  calc
    2 * (4 * (L + 1) * (L.size + 2) + B)
      = 8 * (L + 1) * (L.size + 2) + 2 * B := by ring
    _ ≤ 8 * (2 * L) * (L.size + 2) + 2 * L := by
        have h1 : L + 1 ≤ 2 * L := by omega
        have h2 : 8 * (L + 1) * (L.size + 2) ≤ 8 * (2 * L) * (L.size + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 h1)
        omega
    _ = L * (16 * (L.size + 2) + 2) := by ring
    _ ≤ L * L := Nat.mul_le_mul_left L h16
    _ = L ^ 2 := by ring

/-- Trial-division primality test (polynomial time in unary `p`). -/
def isPrimeBool (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all fun d ↦ decide (d < 2) || decide (p % d ≠ 0)

theorem isPrimeBool_eq_true_iff (p : ℕ) : isPrimeBool p = true ↔ p.Prime := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true]
  constructor
  · rintro ⟨hp2, hall⟩
    rw [Nat.prime_def_lt']
    refine ⟨hp2, fun m hm2 hmp hdvd ↦ ?_⟩
    rcases hall m hmp with hlt | hne
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    refine ⟨hp.two_le, fun d hd ↦ ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · refine Or.inr fun hmod ↦ ?_
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

/-- List of all primes `p` with `L < p ≤ 2 * crtM L B`. -/
def crtPrimes (L B : ℕ) : List ℕ :=
  (List.range (2 * crtM L B + 1)).filter fun p ↦ decide (L < p) && isPrimeBool p

theorem mem_crtPrimes_iff {L B p : ℕ} :
    p ∈ crtPrimes L B ↔ L < p ∧ p ≤ 2 * crtM L B ∧ p.Prime := by
  simp only [crtPrimes, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    isPrimeBool_eq_true_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h1, h3⟩

theorem nodup_crtPrimes (L B : ℕ) : (crtPrimes L B).Nodup :=
  List.nodup_range.filter _

private lemma list_prod_eq_toFinset_prod {l : List ℕ} (hl : l.Nodup) :
    l.prod = ∏ p ∈ l.toFinset, p := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rw [List.prod_cons, List.toFinset_cons, Finset.prod_insert (by simpa using hl.1), ih hl.2]

/-- **Small-prime product bound**: for `1024 ≤ L` and `B ≤ L`, the product of primes in
`(L, 2 * crtM L B]` strictly exceeds `2 ^ B`. -/
theorem crtPrimes_prod_gt {L B : ℕ} (hL : 1024 ≤ L) (hB : B ≤ L) :
    2 ^ B < (crtPrimes L B).prod := by
  set m := crtM L B
  have hmul : 4 * (L + 1) ≤ 4 * (L + 1) * (L.size + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hm4 : 4 ≤ m := by dsimp only [m, crtM]; omega
  have h2m_le : 2 * m ≤ L ^ 2 := two_mul_crtM_le_sq hL hB
  have h2m_pos : 0 < 2 * m := by omega
  have hcb_eq : Nat.centralBinom m =
      ∏ p ∈ range (2 * m + 1), p ^ ((2 * m).choose m).factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact (Nat.prod_pow_factorization_choose (2 * m) m (by omega)).symm
  have hL_le_2m : L ≤ 2 * m := by dsimp only [m, crtM]; omega
  have hsplit : range (2 * m + 1) = range (L + 1) ∪ Ioc L (2 * m) := by
    ext x; simp only [mem_range, mem_union, mem_Ioc]; omega
  have hdisj : Disjoint (range (L + 1)) (Ioc L (2 * m)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [mem_range, mem_Ioc] at hx1 hx2; omega
  have hsmall :
      ∏ p ∈ range (L + 1), p ^ ((2 * m).choose m).factorization p ≤ (2 * m) ^ (L + 1) := by
    calc
      ∏ p ∈ range (L + 1), p ^ ((2 * m).choose m).factorization p
        ≤ ∏ _p ∈ range (L + 1), (2 * m) :=
          Finset.prod_le_prod fun p _ ↦ Nat.pow_factorization_choose_le h2m_pos
      _ = (2 * m) ^ (L + 1) := by simp
  have hlarge :
      ∏ p ∈ Ioc L (2 * m), p ^ ((2 * m).choose m).factorization p ≤ (crtPrimes L B).prod := by
    have hprod_fin :
        (crtPrimes L B).prod = ∏ p ∈ (Ioc L (2 * m)).filter Nat.Prime, p := by
      rw [list_prod_eq_toFinset_prod (nodup_crtPrimes L B)]
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext p
      simp only [List.mem_toFinset, mem_crtPrimes_iff, mem_filter, mem_Ioc]
      tauto
    rw [hprod_fin, ← Finset.prod_filter_mul_prod_filter_not (Ioc L (2 * m)) Nat.Prime]
    have hnonprime :
        ∏ p ∈ (Ioc L (2 * m)).filter (fun p ↦ ¬ p.Prime),
            p ^ ((2 * m).choose m).factorization p = 1 := by
      refine Finset.prod_eq_one fun p hp ↦ ?_
      rw [mem_filter] at hp
      rw [Nat.factorization_eq_zero_of_not_prime _ hp.2, pow_zero]
    rw [hnonprime, mul_one]
    refine Finset.prod_le_prod fun p hp ↦ ?_
    rw [mem_filter, mem_Ioc] at hp
    have hsq : 2 * m < p ^ 2 := lt_of_le_of_lt h2m_le (Nat.pow_lt_pow_left hp.1.1 (by norm_num))
    have hle1 : ((2 * m).choose m).factorization p ≤ 1 := Nat.factorization_choose_le_one hsq
    have hp1 : 1 ≤ p := hp.2.one_le
    calc
      p ^ ((2 * m).choose m).factorization p ≤ p ^ 1 := Nat.pow_le_pow_right hp1 hle1
      _ = p := pow_one p
  have hfour : 4 ^ m < m * Nat.centralBinom m := Nat.four_pow_lt_mul_centralBinom m hm4
  have hcb_ub : m * Nat.centralBinom m ≤ (2 * m) ^ (L + 2) * (crtPrimes L B).prod := by
    rw [hcb_eq, hsplit, Finset.prod_union hdisj]
    calc
      m * ((∏ p ∈ range (L + 1), p ^ ((2 * m).choose m).factorization p) *
            (∏ p ∈ Ioc L (2 * m), p ^ ((2 * m).choose m).factorization p))
        ≤ (2 * m) * ((2 * m) ^ (L + 1) * (crtPrimes L B).prod) := by
          refine Nat.mul_le_mul (by omega) (Nat.mul_le_mul hsmall hlarge)
      _ = (2 * m) ^ (L + 2) * (crtPrimes L B).prod := by
          rw [show L + 2 = (L + 1) + 1 by omega, pow_succ']; ring
  have h4m_gt : (2 * m) ^ (L + 2) * 2 ^ B < 4 ^ m := by
    have h2m_lt : 2 * m < 2 ^ (2 * L.size) := by
      have hL_lt : L < 2 ^ L.size := Nat.lt_size_self L
      calc
        2 * m ≤ L ^ 2 := h2m_le
        _ < (2 ^ L.size) ^ 2 := Nat.pow_lt_pow_left hL_lt (by norm_num)
        _ = 2 ^ (2 * L.size) := by rw [mul_comm 2, Nat.pow_mul]
    have hexp_le : (2 * L.size) * (L + 2) + B ≤ 2 * m := by
      dsimp only [m, crtM]
      have h1 : L + 2 ≤ 2 * (L + 1) := by omega
      have h2 : 2 * L.size * (L + 2) ≤ 2 * L.size * (2 * (L + 1)) :=
        Nat.mul_le_mul_left _ h1
      have h3 : 2 * L.size * (2 * (L + 1)) ≤ 2 * (4 * (L + 1) * (L.size + 2)) := by nlinarith
      omega
    calc
      (2 * m) ^ (L + 2) * 2 ^ B
        < (2 ^ (2 * L.size)) ^ (L + 2) * 2 ^ B :=
          Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h2m_lt (by omega)) (by positivity)
      _ = 2 ^ (2 * L.size * (L + 2) + B) := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) hexp_le
      _ = (2 ^ 2) ^ m := Nat.pow_mul 2 2 m
      _ = 4 ^ m := by norm_num
  have hlt : (2 * m) ^ (L + 2) * 2 ^ B < (2 * m) ^ (L + 2) * (crtPrimes L B).prod :=
    lt_of_lt_of_le (h4m_gt.trans hfour) hcb_ub
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- Prefix of at most `B` primes from `crtPrimes L B`: still has product strictly exceeding `2 ^ B`
whenever `1024 ≤ L` and `1 ≤ B ≤ L`, while keeping the prime count `≤ B` independently of `L`. -/
def crtPrimesPrefix (L B : ℕ) : List ℕ :=
  (crtPrimes L B).take B

theorem length_crtPrimesPrefix_le (L B : ℕ) : (crtPrimesPrefix L B).length ≤ B :=
  List.length_take_le B (crtPrimes L B)

theorem nodup_crtPrimesPrefix (L B : ℕ) : (crtPrimesPrefix L B).Nodup :=
  (nodup_crtPrimes L B).take

theorem mem_crtPrimes_of_mem_crtPrimesPrefix {L B p : ℕ} (hp : p ∈ crtPrimesPrefix L B) :
    p ∈ crtPrimes L B :=
  List.mem_of_mem_take hp

theorem crtPrimesPrefix_prod_gt {L B : ℕ} (hL : 1024 ≤ L) (hB1 : 1 ≤ B) (hB : B ≤ L) :
    2 ^ B < (crtPrimesPrefix L B).prod := by
  by_cases hlen : (crtPrimes L B).length ≤ B
  · rw [crtPrimesPrefix, List.take_of_length_le hlen]
    exact crtPrimes_prod_gt hL hB
  · have hlen_eq : (crtPrimesPrefix L B).length = B := by
      simp [crtPrimesPrefix]; omega
    have hgt : ∀ p ∈ crtPrimesPrefix L B, 3 ≤ p := fun p hp ↦ by
      have hmem := mem_crtPrimes_iff.mp (mem_crtPrimes_of_mem_crtPrimesPrefix hp)
      omega
    have hpow_le : ∀ l : List ℕ, (∀ p ∈ l, 3 ≤ p) → 3 ^ l.length ≤ l.prod := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a as ih =>
        intro ha
        rw [List.length_cons, pow_succ', List.prod_cons]
        exact Nat.mul_le_mul (ha a List.mem_cons_self)
          (ih fun p hp ↦ ha p (List.mem_cons_of_mem _ hp))
    have h23 : 2 ^ B < 3 ^ B := Nat.pow_lt_pow_left (by norm_num) (by omega)
    calc
      2 ^ B < 3 ^ B := h23
      _ = 3 ^ (crtPrimesPrefix L B).length := by rw [hlen_eq]
      _ ≤ (crtPrimesPrefix L B).prod := hpow_le _ hgt

/-- Modular inverse of `a` modulo `p` by linear search over `0 .. p - 1` (polynomial time for
unary `p`). -/
def invMod (p a : ℕ) : ℕ :=
  ((List.range p).find? fun x ↦ decide ((a * x) % p = 1)).getD 0

theorem invMod_lt {p a : ℕ} (hp : 0 < p) : invMod p a < p := by
  unfold invMod
  cases hf : (List.range p).find? fun x ↦ decide ((a * x) % p = 1) with
  | none => simpa
  | some x =>
    have hmem := List.mem_of_find?_eq_some hf
    simpa using List.mem_range.mp hmem

theorem mul_invMod_mod {p a : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) :
    (a * invMod p a) % p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  let x₀ : ℕ := ((a : ZMod p)⁻¹).val
  have hx₀_lt : x₀ < p := ZMod.val_lt _
  have hx₀_mul : (a * x₀) % p = 1 := by
    have h1 : ((a * x₀ : ℕ) : ZMod p) = 1 := by
      push_cast; simp [x₀, mul_inv_cancel₀ ha0]
    have h2 : ((a * x₀) % p : ℕ) = (1 : ZMod p).val := by
      rw [← ZMod.val_natCast, h1]
    rw [h2, ZMod.val_one]
  unfold invMod
  cases hf : (List.range p).find? fun x ↦ decide ((a * x) % p = 1) with
  | none =>
    have hnone := List.find?_eq_none.mp hf x₀ (List.mem_range.mpr hx₀_lt)
    simp [hx₀_mul] at hnone
  | some x =>
    have hsat := List.find?_some hf
    simpa using hsat

theorem cast_invMod {p a : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) :
    (invMod p a : ZMod p) = (a : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have h1 : (a : ZMod p) * (invMod p a : ZMod p) = 1 := by
    have hmod := mul_invMod_mod hp ha
    have hcast : (((a * invMod p a) % p : ℕ) : ZMod p) = (1 : ℕ) := by rw [hmod]
    simpa [ZMod.natCast_mod] using hcast
  calc
    (invMod p a : ZMod p)
      = (a : ZMod p)⁻¹ * ((a : ZMod p) * (invMod p a : ZMod p)) := by
        rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
    _ = (a : ZMod p)⁻¹ := by rw [h1, mul_one]

/-- Explicit Chinese Remainder Theorem reconstruction from moduli `ps` and residues `rs`. -/
def crtReconstruct (ps rs : List ℕ) : ℕ :=
  let M := ps.prod
  ((ps.zip rs).foldl (fun acc pr ↦
    let p := pr.1
    let r := pr.2
    let Mi := M / p
    acc + (r % p) * Mi * invMod p (Mi % p)) 0) % M

private lemma crt_foldl_eq_sum (M : ℕ) (l : List (ℕ × ℕ)) (init : ℕ) :
    l.foldl (fun acc pr ↦ acc + (pr.2 % pr.1) * (M / pr.1) * invMod pr.1 ((M / pr.1) % pr.1))
        init =
      init + (l.map fun pr ↦ (pr.2 % pr.1) * (M / pr.1) * invMod pr.1 ((M / pr.1) % pr.1)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma prime_dvd_list_prod {p : ℕ} (hp : p.Prime) {l : List ℕ} (h : p ∣ l.prod) :
    ∃ q ∈ l, p ∣ q := by
  induction l with
  | nil => exact absurd h (by simp [hp.ne_one])
  | cons a as ih =>
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | has
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨q, hq, hd⟩ := ih has
      exact ⟨q, List.mem_cons_of_mem _ hq, hd⟩

/-- **Exact CRT recovery**: for any list of distinct primes `ps` and any `X < ps.prod`,
`crtReconstruct ps (ps.map (X % ·)) = X`. -/
theorem crtReconstruct_eq {ps : List ℕ} (hprime : ∀ p ∈ ps, p.Prime) (hnodup : ps.Nodup)
    {X : ℕ} (hX : X < ps.prod) :
    crtReconstruct ps (ps.map (X % ·)) = X := by
  set M := ps.prod
  have hM_pos : 0 < M := List.prod_pos fun p hp ↦ (hprime p hp).pos
  set S := ((ps.zip (ps.map (X % ·))).foldl (fun acc pr ↦
    acc + (pr.2 % pr.1) * (M / pr.1) * invMod pr.1 ((M / pr.1) % pr.1)) 0)
  have hzip_map : ∀ (M' : ℕ) (l : List ℕ),
      (l.zip (l.map (X % ·))).map (fun pr ↦
        (pr.2 % pr.1) * (M' / pr.1) * invMod pr.1 ((M' / pr.1) % pr.1)) =
      l.map fun p ↦ (X % p) * (M' / p) * invMod p ((M' / p) % p) := by
    intro M' l; induction l with
    | nil => rfl
    | cons p l ih => simp [List.zip_cons_cons, ih]
  have hS_eq : S = (ps.map fun p ↦ (X % p) * (M / p) * invMod p ((M / p) % p)).sum := by
    dsimp only [S]
    rw [crt_foldl_eq_sum, Nat.zero_add, hzip_map]
  have hmod_each : ∀ p ∈ ps, S % p = X % p := by
    intro p hp
    have hp_prime : p.Prime := hprime p hp
    have : Fact p.Prime := ⟨hp_prime⟩
    suffices hcast : (S : ZMod p) = (X : ZMod p) by
      rw [← ZMod.val_natCast (n := p), ← ZMod.val_natCast (n := p), hcast]
    rw [hS_eq, Nat.cast_list_sum, List.map_map]
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hp
    have hnot1 : p ∉ l₁ := by
      rw [List.nodup_append] at hnodup
      exact fun h ↦ hnodup.2.2 p h p List.mem_cons_self rfl
    have hnot2 : p ∉ l₂ := by
      rw [List.nodup_append, List.nodup_cons] at hnodup
      exact hnodup.2.1.1
    have hzero_other : ∀ q ∈ l₁ ++ l₂,
        (((X % q) * (M / q) * invMod q ((M / q) % q) : ℕ) : ZMod p) = 0 := by
      intro q hq
      have hqp : q ≠ p := by
        intro h; subst h
        rcases List.mem_append.mp hq with h1 | h2
        · exact hnot1 h1
        · exact hnot2 h2
      have hq_mem : q ∈ l₁ ++ p :: l₂ := by
        rcases List.mem_append.mp hq with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      have hqdvd : q ∣ M := List.dvd_prod hq_mem
      have hp_dvd_Mq : p ∣ M / q := by
        have hmul : q * (M / q) = M := Nat.mul_div_cancel' hqdvd
        have hpM : p ∣ q * (M / q) := by rw [hmul]; exact List.dvd_prod hp
        rcases hp_prime.dvd_mul.mp hpM with hpq | hdiv
        · exact False.elim (hqp ((hprime q hq_mem).eq_one_or_self_of_dvd p hpq |>.resolve_left
            hp_prime.ne_one).symm)
        · exact hdiv
      push_cast
      rw [(ZMod.natCast_eq_zero_iff (M / q) p).mpr hp_dvd_Mq, mul_zero, zero_mul]
    have hM_div_p : M / p = (l₁ ++ l₂).prod := by
      dsimp only [M]
      rw [List.prod_append, List.prod_cons, List.prod_append,
        show l₁.prod * (p * l₂.prod) = p * (l₁.prod * l₂.prod) by ring,
        Nat.mul_div_cancel_left _ hp_prime.pos]
    have hp_ndvd : ¬ p ∣ M / p := by
      rw [hM_div_p]
      intro hdvd
      obtain ⟨q, hq_mem, hpq⟩ := prime_dvd_list_prod hp_prime hdvd
      have hq_in : q ∈ l₁ ++ p :: l₂ := by
        rcases List.mem_append.mp hq_mem with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      have heq : q = p :=
        ((hprime q hq_in).eq_one_or_self_of_dvd p hpq).resolve_left hp_prime.ne_one |>.symm
      subst heq
      rcases List.mem_append.mp hq_mem with h1 | h2
      · exact hnot1 h1
      · exact hnot2 h2
    have hterm_p : (((X % p) * (M / p) * invMod p ((M / p) % p) : ℕ) : ZMod p) = (X : ZMod p) := by
      have hp_ndvd_mod : ¬ p ∣ (M / p) % p := by
        rwa [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod, ← Nat.dvd_iff_mod_eq_zero]
      have hinv := mul_invMod_mod hp_prime hp_ndvd_mod
      have h1 : (((M / p) * invMod p ((M / p) % p) : ℕ) : ZMod p) = 1 := by
        have hmod_eq : ((M / p) * invMod p ((M / p) % p)) % p = 1 := by
          calc
            ((M / p) * invMod p ((M / p) % p)) % p
              = (((M / p) % p) * (invMod p ((M / p) % p) % p)) % p := Nat.mul_mod _ _ _
            _ = ((((M / p) % p) % p) * (invMod p ((M / p) % p) % p)) % p := by rw [Nat.mod_mod]
            _ = (((M / p) % p) * invMod p ((M / p) % p)) % p := (Nat.mul_mod _ _ _).symm
            _ = 1 := hinv
        have hc : ((((M / p) * invMod p ((M / p) % p)) % p : ℕ) : ZMod p) = (1 : ℕ) := by
          rw [hmod_eq]
        simpa [ZMod.natCast_mod] using hc
      push_cast
      rw [ZMod.natCast_mod, mul_assoc]
      have h1' : ((M / p : ℕ) : ZMod p) * (invMod p ((M / p) % p) : ZMod p) = 1 := by
        simpa using h1
      rw [h1', mul_one]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, Function.comp_def]
    have hs1 : (l₁.map fun q ↦ (((X % q) * (M / q) * invMod q ((M / q) % q) : ℕ) : ZMod p)).sum =
        0 := List.sum_eq_zero fun x hx ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact hzero_other q (List.mem_append_left _ hq)
    have hs2 : (l₂.map fun q ↦ (((X % q) * (M / q) * invMod q ((M / q) % q) : ℕ) : ZMod p)).sum =
        0 := List.sum_eq_zero fun x hx ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact hzero_other q (List.mem_append_right _ hq)
    rw [hs1, hs2, zero_add, add_zero, hterm_p]
  let d : ℕ := if X ≤ S % M then S % M - X else X - S % M
  have hdiff_dvd : ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → l.Nodup →
      (∀ p ∈ l, p ∣ d) → l.prod ∣ d := by
    intro l; induction l with
    | nil => intro _ _ _; simp
    | cons p l ih =>
      intro hpr hnd hd
      rw [List.nodup_cons] at hnd
      have hp_pr : p.Prime := hpr p List.mem_cons_self
      have hl_pr : ∀ q ∈ l, q.Prime := fun q hq ↦ hpr q (List.mem_cons_of_mem _ hq)
      have hl_dvd := ih hl_pr hnd.2 fun q hq ↦ hd q (List.mem_cons_of_mem _ hq)
      have hp_dvd := hd p List.mem_cons_self
      have hcop : Nat.Coprime p l.prod := by
        rw [hp_pr.coprime_iff_not_dvd]
        intro hpdvd
        obtain ⟨q, hq, hpq⟩ := prime_dvd_list_prod hp_pr hpdvd
        have heq : q = p := ((hl_pr q hq).eq_one_or_self_of_dvd p hpq).resolve_left hp_pr.ne_one
          |>.symm
        exact hnd.1 (heq ▸ hq)
      rw [List.prod_cons]
      exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hl_dvd
  have hMdvd : M ∣ d := by
    refine hdiff_dvd ps hprime hnodup fun p hp ↦ ?_
    have hpdvdM : p ∣ M := List.dvd_prod hp
    have hmod_eq : (S % M) % p = X % p := by
      rw [Nat.mod_mod_of_dvd S hpdvdM, hmod_each p hp]
    dsimp only [d]
    split_ifs with hle
    · exact (Nat.modEq_iff_dvd' hle).mp hmod_eq.symm
    · exact (Nat.modEq_iff_dvd' (Nat.le_of_not_ge hle)).mp hmod_eq
  have hSM_lt : S % M < M := Nat.mod_lt S hM_pos
  have hd_lt : d < M := by dsimp only [d]; split_ifs <;> omega
  have hd0 : d = 0 := Nat.eq_zero_of_dvd_of_lt hMdvd hd_lt
  change S % M = X
  dsimp only [d] at hd0
  split_ifs at hd0 <;> omega

/-! ### 2. Concrete Lagrange interpolation over `ZMod p` and Lipton line decoding -/

/-- Concrete matrix over `ZMod p` read from a `List (List ℕ)` table of size `k × k`. -/
def tableMatrixMod (p k : ℕ) (A : List (List ℕ)) : Matrix (Fin k) (Fin k) (ZMod p) :=
  Matrix.of fun i j ↦ (((A.getD i.val []).getD j.val 0 : ℕ) : ZMod p)

@[simp]
theorem tableMatrixMod_apply (p k : ℕ) (A : List (List ℕ)) (i j : Fin k) :
    tableMatrixMod p k A i j = (((A.getD i.val []).getD j.val 0 : ℕ) : ZMod p) := by rfl

/-- Concrete `i`-th Lagrange basis value at `t` modulo `p` for nodes `xs`. -/
def lagrangeBasisNat (p : ℕ) (xs : List ℕ) (i t : ℕ) : ℕ :=
  let xi := xs.getD i 0
  let num := (xs.zipIdx.foldl (fun acc q ↦
    if q.2 = i then acc else (acc * ((t % p + p - q.1 % p) % p)) % p) 1) % p
  let den := (xs.zipIdx.foldl (fun acc q ↦
    if q.2 = i then acc else (acc * ((xi % p + p - q.1 % p) % p)) % p) 1) % p
  (num * invMod p den) % p

/-- Concrete Lagrange interpolation at `t` modulo `p` from nodes `xs` and values `ys`. -/
def lagrangeEvalNat (p : ℕ) (xs ys : List ℕ) (t : ℕ) : ℕ :=
  ((List.range xs.length).foldl (fun acc i ↦
    (acc + (ys.getD i 0 % p) * lagrangeBasisNat p xs i t) % p) 0) % p

theorem lagrangeEvalNat_lt {p : ℕ} (hp : 0 < p) (xs ys : List ℕ) (t : ℕ) :
    lagrangeEvalNat p xs ys t < p :=
  Nat.mod_lt _ hp

private lemma foldl_lagrange_prod_cast {p i : ℕ} (hp : 0 < p) (a : ℕ) (l : List (ℕ × ℕ))
    (init : ℕ) :
    ((l.foldl (fun acc q ↦
        if q.2 = i then acc else (acc * ((a % p + p - q.1 % p) % p)) % p) init : ℕ) : ZMod p) =
      (init : ZMod p) *
        (l.map fun q ↦ if q.2 = i then (1 : ZMod p) else (a : ZMod p) - q.1).prod := by
  induction l generalizing init with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    split_ifs with hqi
    · rw [ih, one_mul]
    · rw [ih, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod]
      have hle : q.1 % p ≤ a % p + p := by
        have := Nat.mod_lt q.1 hp; omega
      have hsub_cast : (((a % p + p - q.1 % p : ℕ) : ZMod p)) = (a : ZMod p) - (q.1 : ZMod p) := by
        rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
          ZMod.natCast_self, add_zero]
      rw [hsub_cast, mul_assoc]

/-- **Algebraic exactness of `lagrangeEvalNat`**: if `p` is prime, the nodes `xs` are distinct in
`ZMod p`, and `P : (ZMod p)[X]` has `P.natDegree < xs.length` with `ys[i] = P(xs[i])`, then
`(lagrangeEvalNat p xs ys t : ZMod p) = P.eval t`. -/
theorem cast_lagrangeEvalNat_eq_eval {p : ℕ} (hp : p.Prime) {xs ys : List ℕ}
    (hinj : ∀ i j : Fin xs.length, (xs[i.val] : ZMod p) = (xs[j.val] : ZMod p) → i = j)
    {P : (ZMod p)[X]} (hdeg : P.natDegree < xs.length)
    (hy : ∀ i : Fin xs.length, (ys.getD i.val 0 : ZMod p) = P.eval (xs[i.val] : ZMod p))
    (t : ℕ) :
    (lagrangeEvalNat p xs ys t : ZMod p) = P.eval (t : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  let v : Fin xs.length → ZMod p := fun i ↦ (xs[i.val] : ZMod p)
  have hvinj : Function.Injective v := fun i j h ↦ hinj i j h
  have hbasis (i : Fin xs.length) :
      (lagrangeBasisNat p xs i.val t : ZMod p) =
        (Lagrange.basis univ v i).eval (t : ZMod p) := by
    unfold lagrangeBasisNat
    set num := (xs.zipIdx.foldl (fun acc q ↦
      if q.2 = i.val then acc else (acc * ((t % p + p - q.1 % p) % p)) % p) 1) % p
    set den := (xs.zipIdx.foldl (fun acc q ↦
      if q.2 = i.val then acc
      else (acc * (((xs.getD i.val 0) % p + p - q.1 % p) % p)) % p) 1) % p
    have hxi : xs.getD i.val 0 = xs[i.val] := by simp [List.getD_eq_getElem?_getD, i.isLt]
    have hlist_prod (a : ℕ) :
        (xs.zipIdx.map fun q ↦ if q.2 = i.val then (1 : ZMod p) else (a : ZMod p) - q.1).prod =
          ∏ j ∈ univ.erase i, ((a : ZMod p) - v j) := by
      have hof : xs.zipIdx = List.ofFn fun j : Fin xs.length ↦ (xs[j.val], j.val) := by
        apply List.ext_getElem (by simp)
        intro j hj _; simp [List.getElem_zipIdx]
      rw [hof, List.map_ofFn, List.prod_ofFn]
      have hite :
          (∏ j : Fin xs.length, if j.val = i.val then (1 : ZMod p) else (a : ZMod p) - v j) =
            ∏ j ∈ univ.erase i, ((a : ZMod p) - v j) := by
        rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
        simp only [↓reduceIte, one_mul]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j.val ≠ i.val := fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)
        simp [hne, v]
      simpa [Function.comp_def, v] using hite
    have hnum_cast : (num : ZMod p) = ∏ j ∈ univ.erase i, ((t : ZMod p) - v j) := by
      dsimp only [num]
      rw [ZMod.natCast_mod, foldl_lagrange_prod_cast hp.pos, Nat.cast_one, one_mul, hlist_prod]
    have hden_cast : (den : ZMod p) = ∏ j ∈ univ.erase i, (v i - v j) := by
      dsimp only [den]
      rw [hxi, ZMod.natCast_mod, foldl_lagrange_prod_cast hp.pos, Nat.cast_one, one_mul, hlist_prod]
    have hden_ne : (den : ZMod p) ≠ 0 := by
      rw [hden_cast]
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr ?_
      exact fun h ↦ (mem_erase.mp hj).1 (hvinj h).symm
    have hp_ndvd : ¬ p ∣ den := by rwa [← ZMod.natCast_eq_zero_iff]
    rw [ZMod.natCast_mod, Nat.cast_mul, cast_invMod hp hp_ndvd, hnum_cast, hden_cast]
    rw [Lagrange.basis, eval_prod]
    simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X,
      Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_comm]
  have hfold_sum : ∀ m ≤ xs.length,
      (((List.range m).foldl (fun acc i ↦
          (acc + (ys.getD i 0 % p) * lagrangeBasisNat p xs i t) % p) 0 : ℕ) : ZMod p) =
        ∑ i : Fin m, (ys.getD i.val 0 : ZMod p) * (lagrangeBasisNat p xs i.val t : ZMod p) := by
    intro m _; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ZMod.natCast_mod,
        Nat.cast_add, ih (by omega), Nat.cast_mul, ZMod.natCast_mod, Fin.sum_univ_castSucc]
      rfl
  unfold lagrangeEvalNat
  rw [ZMod.natCast_mod, hfold_sum xs.length le_rfl]
  have hsum_eq :
      ∑ i : Fin xs.length, (ys.getD i.val 0 : ZMod p) * (lagrangeBasisNat p xs i.val t : ZMod p) =
        ∑ i : Fin xs.length, P.eval (v i) * (Lagrange.basis univ v i).eval (t : ZMod p) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hy i, hbasis i]
  rw [hsum_eq]
  have hdeg_lt : P.degree < #(univ : Finset (Fin xs.length)) := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hdeg)
  have hPeq := Lagrange.eq_interpolate (s := univ) hvinj.injOn hdeg_lt
  have hev := congrArg (eval (t : ZMod p)) hPeq
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] at hev
  exact hev.symm

/-- Concrete Lipton line interpolation decoder at `0` modulo `p` from values at `1, ..., N + 1`. -/
def liptonDecodeNat (p N : ℕ) (ys : List ℕ) : ℕ :=
  lagrangeEvalNat p ((List.range (N + 1)).map (· + 1)) ys 0

theorem liptonDecodeNat_lt {p N : ℕ} (hp : 0 < p) (ys : List ℕ) :
    liptonDecodeNat p N ys < p :=
  lagrangeEvalNat_lt hp _ _ _

private noncomputable def permanentLinePoly {R : Type*} [CommRing R] {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) R) : R[X] :=
  ∑ σ : Equiv.Perm (Fin N), ∏ i : Fin N, (C (A (σ i) i) + X * C (B (σ i) i))

private lemma eval_permanentLinePoly {R : Type*} [CommRing R] {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) R) (t : R) :
    (permanentLinePoly A B).eval t = (A + t • B).permanent := by
  unfold permanentLinePoly
  rw [eval_finsetSum, Matrix.permanent]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [eval_add, eval_C, eval_mul, eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

private lemma natDegree_permanentLinePoly_le {R : Type*} [CommRing R] {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) R) :
    (permanentLinePoly A B).natDegree ≤ N := by
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  change (∏ i : Fin N, (C (A (σ i) i) + X * C (B (σ i) i))).natDegree ≤ N
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have h1 : ∀ i ∈ (univ : Finset (Fin N)),
      (C (A (σ i) i) + X * C (B (σ i) i)).natDegree ≤ 1 := fun i _ ↦ by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine Polynomial.natDegree_mul_le.trans ?_
    have hx : (X : R[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
    simp only [Polynomial.natDegree_C, add_zero]
    exact hx
  exact (Finset.sum_le_sum h1).trans (by simp)

/-- **Exactness of concrete Lipton decoding**: for `p.Prime` with `N + 1 < p`, if `ys` holds
`(A + (i + 1) • R).permanent` for `i < N + 1`, then `(liptonDecodeNat p N ys : ZMod p) =
A.permanent`. -/
theorem liptonDecodeNat_eq_permanent {p N : ℕ} (hp : p.Prime) (hNp : N + 1 < p)
    (A R : Matrix (Fin N) (Fin N) (ZMod p)) (ys : List ℕ)
    (hys : ∀ i : Fin (N + 1),
      (ys.getD i.val 0 : ZMod p) = (A + ((i.val + 1 : ℕ) : ZMod p) • R).permanent) :
    (liptonDecodeNat p N ys : ZMod p) = A.permanent := by
  have : Fact p.Prime := ⟨hp⟩
  let xs := (List.range (N + 1)).map (· + 1)
  have hxs_len : xs.length = N + 1 := by simp [xs]
  have hinj : ∀ i j : Fin xs.length, (xs[i.val] : ZMod p) = (xs[j.val] : ZMod p) → i = j := by
    intro i j hij
    have hi : i.val < N + 1 := hxs_len ▸ i.isLt
    have hj : j.val < N + 1 := hxs_len ▸ j.isLt
    have h1 : xs[i.val] = i.val + 1 := by simp [xs]
    have h2 : xs[j.val] = j.val + 1 := by simp [xs]
    rw [h1, h2] at hij
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hval
    exact Fin.ext (by omega)
  have hdeg : (permanentLinePoly A R).natDegree < xs.length := by
    rw [hxs_len]; exact Nat.lt_succ_of_le (natDegree_permanentLinePoly_le A R)
  have hy' : ∀ i : Fin xs.length,
      (ys.getD i.val 0 : ZMod p) = (permanentLinePoly A R).eval (xs[i.val] : ZMod p) := by
    intro i
    have hi : i.val < N + 1 := hxs_len ▸ i.isLt
    have h1 : xs[i.val] = i.val + 1 := by simp [xs]
    rw [h1, eval_permanentLinePoly]
    exact hys ⟨i.val, hi⟩
  have hres := cast_lagrangeEvalNat_eq_eval hp hinj hdeg hy' 0
  simpa [liptonDecodeNat, xs, eval_permanentLinePoly] using hres

/-! ### 3. Polynomial-time certificates for primes, `invMod`, CRT, and Lagrange interpolation -/

/-- Zero-terminated unary list encoding `ps ↦ ps.flatMap (fun d ↦ replicate d true ++ [false])`. -/
@[expose] def encodeUnaryNatList (ps : List ℕ) : List Bool :=
  ps.flatMap fun d ↦ List.replicate d true ++ [false]

private lemma length_encodeUnaryNatList_cons (d : ℕ) (ps : List ℕ) :
    (encodeUnaryNatList (d :: ps)).length = d + 1 + (encodeUnaryNatList ps).length := by
  simp [encodeUnaryNatList]; omega

private lemma unaryList_false_count (ps : List ℕ) :
    ((List.range (encodeUnaryNatList ps).length).filter fun i ↦
      !((encodeUnaryNatList ps).getD i false)).length = ps.length := by
  have hcount : ∀ bs : List Bool,
      ((List.range bs.length).filter fun i ↦ !(bs.getD i false)).length = bs.count false := by
    intro bs; induction bs with
    | nil => simp
    | cons b bs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.filter_cons]
      have hmap : ((List.range bs.length).map Nat.succ).filter
          (fun i ↦ !((b :: bs).getD i false)) =
          ((List.range bs.length).filter fun i ↦ !(bs.getD i false)).map Nat.succ := by
        rw [List.filter_map]; rfl
      cases b
      · simp only [List.getD_cons_zero, Bool.not_false, ↓reduceIte, List.length_cons, hmap,
          List.length_map, ih, List.count_cons, beq_self_eq_true]
      · simp only [List.getD_cons_zero, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmap,
          List.length_map, ih, List.count_cons, beq_iff_eq, Bool.true_eq_false, add_zero]
  rw [hcount]
  induction ps with
  | nil => simp [encodeUnaryNatList]
  | cons d ps ih =>
    simp only [encodeUnaryNatList, List.flatMap_cons, List.count_append, List.count_replicate,
      List.count_singleton, List.length_cons] at ih ⊢
    simp [ih]; omega

private lemma unaryList_getD_eq (ps : List ℕ) (k : ℕ) :
    ((List.range (encodeUnaryNatList ps).length).filter fun i ↦
      (encodeUnaryNatList ps).getD i false &&
        decide (((List.range i).filter fun j ↦
          !((encodeUnaryNatList ps).getD j false)).length = k)).length = ps.getD k 0 := by
  have hstep : ∀ (bs₁ bs₂ : List Bool) (c : ℕ) (P : ℕ → Bool),
      ((List.range (bs₁.length + bs₂.length)).filter P).length =
        ((List.range bs₁.length).filter P).length +
          ((List.range bs₂.length).filter (fun i ↦ P (bs₁.length + i))).length := by
    intro bs₁ bs₂ _ P
    have hr : List.range (bs₁.length + bs₂.length) =
        List.range bs₁.length ++ (List.range bs₂.length).map (bs₁.length + ·) := by
      induction bs₂.length with
      | zero => simp
      | succ m ih =>
        rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append, List.map_singleton,
          ← List.append_assoc, ih]
    rw [hr, List.filter_append, List.length_append, List.filter_map, List.length_map]; rfl
  induction ps generalizing k with
  | nil => simp [encodeUnaryNatList]
  | cons d ps ih =>
    set blk := List.replicate d true ++ [false]
    set rest := encodeUnaryNatList ps
    have hcat : encodeUnaryNatList (d :: ps) = blk ++ rest := by
      simp [encodeUnaryNatList, blk, rest]
    have hblen : blk.length = d + 1 := by simp [blk]
    have hblk_get : ∀ i < d, (blk ++ rest).getD i false = true := fun i hi ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [blk]; omega),
        List.getElem?_append_left (by simp [hi])]; simp [hi]
    have hblk_end : (blk ++ rest).getD d false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [blk]),
        List.getElem?_append_right (by simp)]; simp
    have hrest_get : ∀ i, (blk ++ rest).getD (blk.length + i) false = rest.getD i false :=
      fun i ↦ by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    have hfalse_lt : ∀ i ≤ d,
        ((List.range i).filter fun j ↦ !((blk ++ rest).getD j false)).length = 0 := fun i hi ↦ by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro j hj
      rw [hblk_get j (by have := List.mem_range.mp hj; omega)]
      simp
    have hfalse_ge : ∀ i,
        ((List.range (blk.length + i)).filter fun j ↦ !((blk ++ rest).getD j false)).length =
          1 + ((List.range i).filter fun j ↦ !(rest.getD j false)).length := fun i ↦ by
      have hr : List.range (blk.length + i) =
          List.range blk.length ++ (List.range i).map (blk.length + ·) := by
        induction i with
        | zero => simp
        | succ m ihm =>
          rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append,
            List.map_singleton, ← List.append_assoc, ihm]
      rw [hr, List.filter_append, List.length_append, List.filter_map, List.length_map]
      have h1 : ((List.range blk.length).filter fun j ↦ !((blk ++ rest).getD j false)).length = 1 :=
        by
        rw [hblen, List.range_succ, List.filter_append, List.length_append, hfalse_lt d le_rfl,
          zero_add, List.filter_singleton, hblk_end]; rfl
      have h2 : (List.range i).filter ((fun j ↦ !((blk ++ rest).getD j false)) ∘ (blk.length + ·)) =
          (List.range i).filter fun j ↦ !(rest.getD j false) :=
        List.filter_congr fun j _ ↦ by
          dsimp only [Function.comp_def]
          rw [hrest_get j]
      rw [h1, h2]
    rw [hcat, List.length_append, hstep blk rest 0]
    cases k with
    | zero =>
      have hL : ((List.range blk.length).filter fun i ↦ (blk ++ rest).getD i false &&
          decide (((List.range i).filter fun j ↦ !((blk ++ rest).getD j false)).length = 0)).length
          = d := by
        rw [hblen, List.range_succ, List.filter_append, List.length_append, List.filter_singleton]
        have hend : ((blk ++ rest).getD d false &&
            decide (((List.range d).filter fun j ↦ !((blk ++ rest).getD j false)).length = 0)) =
            false := by rw [hblk_end]; rfl
        rw [hend]
        simp only [Bool.cond_false, List.length_nil, add_zero]
        have hall : ((List.range d).filter fun i ↦ (blk ++ rest).getD i false &&
            decide (((List.range i).filter fun j ↦ !((blk ++ rest).getD j false)).length = 0)) =
            List.range d := List.filter_eq_self.mpr fun i hi ↦ by
          have hi' := List.mem_range.mp hi
          rw [hblk_get i hi', hfalse_lt i hi'.le]; rfl
        rw [hall, List.length_range]
      have hR : ((List.range rest.length).filter fun i ↦
          (blk ++ rest).getD (blk.length + i) false &&
            decide (((List.range (blk.length + i)).filter fun j ↦
              !((blk ++ rest).getD j false)).length = 0)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro i _; rw [hfalse_ge i, decide_eq_false (by omega), Bool.and_false]
        exact Bool.false_ne_true
      rw [hL, hR, add_zero]; rfl
    | succ k' =>
      have hL : ((List.range blk.length).filter fun i ↦ (blk ++ rest).getD i false &&
          decide (((List.range i).filter fun j ↦
            !((blk ++ rest).getD j false)).length = k' + 1)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro i hi
        have hi' : i ≤ d := by have := List.mem_range.mp hi; omega
        rw [hfalse_lt i hi', decide_eq_false (by omega), Bool.and_false]
        exact Bool.false_ne_true
      have hR : ((List.range rest.length).filter fun i ↦
          (blk ++ rest).getD (blk.length + i) false &&
            decide (((List.range (blk.length + i)).filter fun j ↦
              !((blk ++ rest).getD j false)).length = k' + 1)).length = ps.getD k' 0 := by
        have hcongr : ((List.range rest.length).filter fun i ↦
            (blk ++ rest).getD (blk.length + i) false &&
              decide (((List.range (blk.length + i)).filter fun j ↦
                !((blk ++ rest).getD j false)).length = k' + 1)) =
            ((List.range rest.length).filter fun i ↦
              rest.getD i false &&
                decide (((List.range i).filter fun j ↦ !(rest.getD j false)).length = k')) :=
          List.filter_congr fun i _ ↦ by
            rw [hrest_get i, hfalse_ge i]
            have hdec : decide
                (1 + ((List.range i).filter fun j ↦ !(rest.getD j false)).length = k' + 1) =
                decide (((List.range i).filter fun j ↦ !(rest.getD j false)).length = k') :=
              decide_eq_decide.mpr (by omega)
            rw [hdec]
        rw [hcongr]; exact ih k'
      rw [hL, zero_add, hR]; rfl

private lemma computableInPolyTime_length_unaryList :
    ComputableInPolyTime encodeUnaryNatList unaryUnit List.length := by
  have hraw : ComputableInPolyTime encodeUnaryNatList (id : List Bool → List Bool)
      encodeUnaryNatList :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  exact ((plen hraw).count_lt (pget_d (pfst.comp hraw) psnd).not).of_eq fun ps ↦
    unaryList_false_count ps

private lemma computableInPolyTime_getD_unaryList :
    ComputableInPolyTime (encodeProdList encodeUnaryNatList unaryUnit) unaryUnit
      (fun q : List ℕ × ℕ ↦ q.1.getD q.2 0) := by
  let E := encodeProdList encodeUnaryNatList unaryUnit
  let E1 := encodeProdList E unaryUnit
  have hraw0 : ComputableInPolyTime encodeUnaryNatList (id : List Bool → List Bool)
      encodeUnaryNatList :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hraw : ComputableInPolyTime E id (fun q ↦ encodeUnaryNatList q.1) := pfst.comp hraw0
  have hk : ComputableInPolyTime E unaryUnit Prod.snd := psnd
  have hcnt : ComputableInPolyTime E1 unaryUnit (fun r ↦
      ((List.range r.2).filter fun j ↦ !((encodeUnaryNatList r.1.1).getD j false)).length) :=
    psnd.count_lt (pget_d ((pfst.comp pfst).comp hraw) psnd).not
  exact ((plen hraw).count_lt ((pget_d (pfst.comp hraw) psnd).and (peq hcnt (pfst.comp hk)))).of_eq
    fun q ↦ unaryList_getD_eq q.1 q.2

theorem computableInPolyTime_crtM {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} {L B : γ → ℕ}
    (hL : ComputableInPolyTime ea unaryUnit L) (hB : ComputableInPolyTime ea unaryUnit B) :
    ComputableInPolyTime ea unaryUnit (fun c ↦ crtM (L c) (B c)) := by
  have hsz : ComputableInPolyTime ea unaryUnit (fun c ↦ (L c).size) :=
    ((hL.comp computableInPolyTime_unary_to_binary).comp
      (computableInPolyTime_length encodeBinaryNat)).of_eq fun c ↦ by
      simp [encodeBinaryNat_def, Nat.size_eq_bits_len]
  exact padd (pmul (pmul (pconst 4) (padd hL (pconst 1))) (padd hsz (pconst 2))) hB

theorem computableInPolyTime_isPrimeBool :
    ComputableInPolyTime unaryUnit encodeBool isPrimeBool := by
  have hge2 : ComputableInPolyTime unaryUnit encodeBool (fun p ↦ decide (2 ≤ p)) :=
    ple (pconst 2) (computableInPolyTime_id unaryUnit)
  have hall : ComputableInPolyTime unaryUnit encodeBool
      (fun p ↦ (List.range p).all fun d ↦ decide (d < 2) || decide (p % d ≠ 0)) :=
    (computableInPolyTime_id unaryUnit).forall_lt
      ((plt psnd (pconst 2)).or (peq (pmod pfst psnd) (pconst 0)).not)
  exact (hge2.and hall).of_eq fun p ↦ by
    unfold isPrimeBool
    congr 1

theorem computableInPolyTime_crtPrimes {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ} {L B : γ → ℕ}
    (hL : ComputableInPolyTime ea unaryUnit L) (hB : ComputableInPolyTime ea unaryUnit B) :
    ComputableInPolyTime ea encodeUnaryNatList (fun c ↦ crtPrimes (L c) (B c)) := by
  have hM := computableInPolyTime_crtM hL hB
  let E1 := encodeProdList ea unaryUnit
  have hpred : ComputableInPolyTime E1 encodeBool
      (fun q : γ × ℕ ↦ decide (L q.1 < q.2) && isPrimeBool q.2) :=
    (plt (pfst.comp hL) psnd).and (psnd.comp computableInPolyTime_isPrimeBool)
  have htok : ComputableInPolyTime E1 id
      (fun q : γ × ℕ ↦ if decide (L q.1 < q.2) && isPrimeBool q.2 then
        List.replicate q.2 true ++ [false] else []) :=
    ComputableInPolyTime.ite hpred
      (papp ((psnd.prodMk (pconst true)).comp computableInPolyTime_list_replicate) (pconst [false]))
      (pconst [])
  have hbuilt := (padd (pmul (pconst 2) hM) (pconst 1)).build_flatMap_bool htok
  exact computableInPolyTime_of_encode_eq hbuilt fun c ↦ by
    unfold encodeUnaryNatList crtPrimes
    generalize List.range (2 * crtM (L c) (B c) + 1) = l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, List.flatMap_cons]
      by_cases h : (decide (L c < x) && isPrimeBool x) = true <;> simp [h, ih]

theorem computableInPolyTime_crtPrimesPrefix {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    {L B : γ → ℕ}
    (hL : ComputableInPolyTime ea unaryUnit L) (hB : ComputableInPolyTime ea unaryUnit B) :
    ComputableInPolyTime ea encodeUnaryNatList (fun c ↦ crtPrimesPrefix (L c) (B c)) := by
  have hps := computableInPolyTime_crtPrimes hL hB
  have hlen := hps.comp computableInPolyTime_length_unaryList
  have hmin : ComputableInPolyTime ea unaryUnit
      (fun c ↦ min (crtPrimes (L c) (B c)).length (B c)) :=
    (psub hlen (psub hlen hB)).of_eq fun c ↦ by dsimp only [Function.comp_apply]; omega
  let E1 := encodeProdList ea unaryUnit
  have hget : ComputableInPolyTime E1 unaryUnit
      (fun q ↦ (crtPrimes (L q.1) (B q.1)).getD q.2 0) :=
    ((pfst.comp hps).prodMk psnd).comp computableInPolyTime_getD_unaryList
  have htok : ComputableInPolyTime E1 id
      (fun q ↦ List.replicate ((crtPrimes (L q.1) (B q.1)).getD q.2 0) true ++ [false]) :=
    papp ((hget.prodMk (pconst true)).comp computableInPolyTime_list_replicate) (pconst [false])
  exact computableInPolyTime_of_encode_eq (hmin.build_flatMap_bool htok) fun c ↦ by
    unfold encodeUnaryNatList crtPrimesPrefix
    have htake : (crtPrimes (L c) (B c)).take (B c) =
        (List.range (min (crtPrimes (L c) (B c)).length (B c))).map
          fun i ↦ (crtPrimes (L c) (B c)).getD i 0 := by
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
      simp only [List.length_map, List.length_range] at hi2
      have hiL : i < (crtPrimes (L c) (B c)).length := lt_of_lt_of_le hi2 (min_le_left _ _)
      simp [List.getD_eq_getElem?_getD, hiL]
    rw [htake, List.flatMap_map]; rfl

private lemma invMod_eq_findFirstLt (p a : ℕ) :
    invMod p a =
      let k := findFirstLt p (fun x ↦ decide ((a * x) % p = 1))
      if k < p then k else 0 := by
  unfold invMod
  dsimp only
  have hspec := findFirstLt_spec p (fun x ↦ decide ((a * x) % p = 1))
  by_cases hex : ∃ k < p, decide ((a * k) % p = 1) = true
  · obtain ⟨hflt, hfsat, hfmin⟩ := hspec.1 hex
    simp only [hflt, ↓reduceIte]
    set k₀ := findFirstLt p (fun x ↦ decide ((a * x) % p = 1))
    have hfind : (List.range p).find? (fun x ↦ decide ((a * x) % p = 1)) = some k₀ := by
      rw [List.find?_eq_some_iff_append]
      refine ⟨hfsat, List.range k₀, (List.range (p - (k₀ + 1))).map ((k₀ + 1) + ·), ?_, ?_⟩
      · refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
        simp only [List.length_range] at hi1
        rw [List.getElem_range]
        by_cases h1 : i < k₀
        · rw [List.getElem_append_left (by simp [h1]), List.getElem_range]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_range]
          rcases eq_or_lt_of_le (Nat.le_of_not_lt h1) with rfl | h2
          · simp
          · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show i - k₀ ≠ 0 by omega)
            have hj_eq : j = i - k₀ - 1 := by omega
            simp only [hj, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
            omega
      · intro j hj; simp [hfmin j (List.mem_range.mp hj)]
    rw [hfind]; rfl
  · push Not at hex
    have hall : ∀ k < p, decide ((a * k) % p = 1) = false := fun k hk ↦
      Bool.eq_false_iff.mpr (hex k hk)
    rw [hspec.2 hall]
    simp only [lt_irrefl, ↓reduceIte]
    have hnone : (List.range p).find? (fun x ↦ decide ((a * x) % p = 1)) = none :=
      List.find?_eq_none.mpr fun x hx ↦ by simp [hall x (List.mem_range.mp hx)]
    rw [hnone]; rfl

theorem computableInPolyTime_invMod :
    ComputableInPolyTime (encodeProdList unaryUnit encodeBinaryNat) encodeBinaryNat
      (fun q : ℕ × ℕ ↦ invMod q.1 q.2) := by
  let E := encodeProdList unaryUnit encodeBinaryNat
  let E1 := encodeProdList E unaryUnit
  have hp : ComputableInPolyTime E unaryUnit Prod.fst := pfst
  have ha : ComputableInPolyTime E encodeBinaryNat Prod.snd := psnd
  have hp1 := ((pfst (ea := E) (eb := unaryUnit)).comp hp).comp computableInPolyTime_unary_to_binary
  have ha1 := (pfst (ea := E) (eb := unaryUnit)).comp ha
  have hx1 := (psnd (ea := E) (eb := unaryUnit)).comp computableInPolyTime_unary_to_binary
  have hP : ComputableInPolyTime E1 encodeBool
      (fun r : (ℕ × ℕ) × ℕ ↦ decide ((r.1.2 * r.2) % r.1.1 = 1)) :=
    ((((ha1.prodMk hx1).comp computableInPolyTime_mul_nat_binary).prodMk hp1).comp
      computableInPolyTime_mod_nat_binary).prodMk (pconst 1) |>.comp
      computableInPolyTime_eq_nat_binary
  have hfind := computableInPolyTime_findFirst_lt hp hP
  exact (ComputableInPolyTime.ite (plt hfind hp)
    (hfind.comp computableInPolyTime_unary_to_binary) (pconst 0)).of_eq fun q ↦ by
    dsimp only [Function.comp_apply, id_eq]
    simpa only [decide_eq_true_eq] using (invMod_eq_findFirstLt q.1 q.2).symm

private lemma prod_le_two_pow_encodeUnaryNatList (ps : List ℕ) :
    ps.prod ≤ 2 ^ (encodeUnaryNatList ps).length := by
  induction ps with
  | nil => simp [encodeUnaryNatList]
  | cons p ps ih =>
    rw [List.prod_cons, length_encodeUnaryNatList_cons, pow_add]
    have hp : p ≤ 2 ^ (p + 1) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact Nat.mul_le_mul hp ih

private lemma length_encBinNatList_singleton_le (v B : ℕ) (hv : v < 2 ^ B) :
    (encodeBinaryNatList [v]).length ≤ 2 * B + 2 := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
    intro bs; induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have h1 := length_encodeBinaryNat_le_of_lt_two_pow v B hv
  rw [encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_nil, List.length_append, hfm]
  simp; omega

private lemma computableInPolyTime_getD_default1 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fL : α → List ℕ} {fi : α → ℕ}
    (hL : ComputableInPolyTime ea encodeBinaryNatList fL)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (fL x).getD (fi x) 1) :=
  (ComputableInPolyTime.ite (plt hi (hL.comp computableInPolyTime_length_binNatList))
    ((hL.prodMk hi).comp computableInPolyTime_getD_binNatList) (pconst 1)).of_eq fun x ↦ by
      by_cases h : fi x < (fL x).length <;> simp [h, List.getD_eq_getElem?_getD]

private lemma computableInPolyTime_headD_default1 {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fL : α → List ℕ} (hL : ComputableInPolyTime ea encodeBinaryNatList fL) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (fL x).headD 1) :=
  (computableInPolyTime_getD_default1 hL (pconst 0)).of_eq fun x ↦ by cases fL x <;> rfl

private def ulistProdStep (p : (List ℕ × ℕ) × List ℕ) : List ℕ :=
  [p.2.headD 1 * p.1.1.getD p.1.2 0]

private lemma iterNatList_ulistProdStep (ps : List ℕ) (k : ℕ) (hk : k ≤ ps.length) :
    iterNatList ulistProdStep (fun _ ↦ [1]) ps k = [(ps.take k).prod] := by
  induction k with
  | zero => simp [iterNatList_zero]
  | succ k ih =>
    have hlt : k < ps.length := by omega
    rw [iterNatList_succ, ih (by omega)]
    simp only [ulistProdStep, List.headD_cons]
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.prod_append,
      List.prod_singleton, List.getD_eq_getElem _ _ hlt]

theorem computableInPolyTime_listProd_unary :
    ComputableInPolyTime encodeUnaryNatList encodeBinaryNat List.prod := by
  let E1 := encodeProdList encodeUnaryNatList unaryUnit
  let Est := encodeProdList E1 encodeBinaryNatList
  have hacc := computableInPolyTime_headD_default1 (ea := Est) (fL := Prod.snd) psnd
  have hel := ((pfst (ea := E1) (eb := encodeBinaryNatList)).comp
    computableInPolyTime_getD_unaryList).comp computableInPolyTime_unary_to_binary
  have hstep : ComputableInPolyTime Est encodeBinaryNatList ulistProdStep :=
    ((hacc.prodMk hel).comp computableInPolyTime_mul_nat_binary).comp
      computableInPolyTime_singleton_binNatList
  have hiter := computableInPolyTime_iterate_natList computableInPolyTime_length_unaryList
    (pconst [1]) hstep (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) fun ps k hk ↦ by
      rw [iterNatList_ulistProdStep ps k hk]
      have hlen_le : (encodeUnaryNatList (ps.take k)).length ≤ (encodeUnaryNatList ps).length := by
        conv_rhs => rw [← List.take_append_drop k ps]
        simp only [encodeUnaryNatList, List.flatMap_append, List.length_append]
        exact Nat.le_add_right _ _
      have hpow : (ps.take k).prod < 2 ^ ((encodeUnaryNatList ps).length + 1) :=
        ((prod_le_two_pow_encodeUnaryNatList (ps.take k)).trans
          (Nat.pow_le_pow_right (by omega) hlen_le)).trans_lt
          (Nat.pow_lt_pow_right (by omega) (by omega))
      have hb := length_encBinNatList_singleton_le _ ((encodeUnaryNatList ps).length + 1) hpow
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
  exact (computableInPolyTime_headD_default1 hiter).of_eq fun ps ↦ by
    rw [iterNatList_ulistProdStep ps ps.length le_rfl, List.take_length]; rfl

theorem computableInPolyTime_crtReconstruct :
    ComputableInPolyTime (encodeProdList encodeUnaryNatList encodeBinaryNatList) encodeBinaryNat
      (fun q : List ℕ × List ℕ ↦ crtReconstruct q.1 q.2) := by
  let E := encodeProdList encodeUnaryNatList encodeBinaryNatList
  let E1 := encodeProdList E unaryUnit
  have hps : ComputableInPolyTime E encodeUnaryNatList Prod.fst := pfst
  have hrs : ComputableInPolyTime E encodeBinaryNatList Prod.snd := psnd
  have hM : ComputableInPolyTime E encodeBinaryNat (fun q ↦ q.1.prod) :=
    hps.comp computableInPolyTime_listProd_unary
  have hlen1 := hps.comp computableInPolyTime_length_unaryList
  have hlen2 := hrs.comp computableInPolyTime_length_binNatList
  have hmin : ComputableInPolyTime E unaryUnit (fun q ↦ min q.1.length q.2.length) :=
    (psub hlen1 (psub hlen1 hlen2)).of_eq fun q ↦ by dsimp only [Function.comp_apply]; omega
  have hp_u : ComputableInPolyTime E1 unaryUnit (fun r ↦ r.1.1.getD r.2 0) :=
    ((pfst.comp hps).prodMk psnd).comp computableInPolyTime_getD_unaryList
  have hp_b := hp_u.comp computableInPolyTime_unary_to_binary
  have hr_b : ComputableInPolyTime E1 encodeBinaryNat (fun r ↦ r.1.2.getD r.2 0) :=
    ((pfst.comp hrs).prodMk psnd).comp computableInPolyTime_getD_binNatList
  have hMi := ((pfst.comp hM).prodMk hp_b).comp computableInPolyTime_div_nat_binary
  have hrem := (hr_b.prodMk hp_b).comp computableInPolyTime_mod_nat_binary
  have hMi_mod := (hMi.prodMk hp_b).comp computableInPolyTime_mod_nat_binary
  have hinv := (hp_u.prodMk hMi_mod).comp computableInPolyTime_invMod
  have hterm : ComputableInPolyTime E1 encodeBinaryNat
      (fun r ↦ (r.1.2.getD r.2 0 % r.1.1.getD r.2 0) * (r.1.1.prod / r.1.1.getD r.2 0) *
        invMod (r.1.1.getD r.2 0) ((r.1.1.prod / r.1.1.getD r.2 0) % r.1.1.getD r.2 0)) :=
    (((hrem.prodMk hMi).comp computableInPolyTime_mul_nat_binary).prodMk hinv).comp
      computableInPolyTime_mul_nat_binary
  have hsum := computableInPolyTime_sum_range_binNat hmin hterm
  exact ((hsum.prodMk hM).comp computableInPolyTime_mod_nat_binary).of_eq fun q ↦ by
    rcases q with ⟨ps, rs⟩
    dsimp only [Function.comp_apply, crtReconstruct]
    rw [crt_foldl_eq_sum, Nat.zero_add]
    congr 1
    have hzip : ps.zip rs = (List.range (min ps.length rs.length)).map
        fun k ↦ (ps.getD k 0, rs.getD k 0) := by
      refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
      simp only [List.length_map, List.length_range] at hk2
      have hk1' : k < ps.length := lt_of_lt_of_le hk2 (min_le_left _ _)
      have hk2' : k < rs.length := lt_of_lt_of_le hk2 (min_le_right _ _)
      simp [List.getD_eq_getElem?_getD, hk1', hk2']
    rw [hzip, List.map_map]
    have hsum_range : ∀ n (g : ℕ → ℕ), ∑ k ∈ Finset.range n, g k = ((List.range n).map g).sum := by
      intro n g; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton, ih]
    rw [hsum_range]; rfl

private def lagProdStep {γ : Type} (p i a : γ → ℕ) (xs : γ → List ℕ)
    (r : (γ × ℕ) × List ℕ) : List ℕ :=
  let c := r.1.1; let j := r.1.2; let acc := r.2.headD 1
  if j = i c then [acc]
  else [(acc * ((a c % p c + p c - (xs c).getD j 0 % p c) % p c)) % p c]

private lemma iterNatList_lagProdStep {γ : Type} (p i a : γ → ℕ) (xs : γ → List ℕ) (c : γ)
    (m : ℕ) (hm : m ≤ (xs c).length) :
    iterNatList (lagProdStep p i a xs) (fun _ ↦ [1]) c m =
      [(((xs c).take m).zipIdx.foldl (fun acc q ↦
        if q.2 = i c then acc else (acc * ((a c % p c + p c - q.1 % p c) % p c)) % p c) 1)] := by
  induction m with
  | zero => simp [iterNatList_zero]
  | succ m ih =>
    have hlt : m < (xs c).length := by omega
    rw [iterNatList_succ, ih (by omega)]
    simp only [lagProdStep, List.headD_cons]
    have htake : ((xs c).take (m + 1)).zipIdx = ((xs c).take m).zipIdx ++ [((xs c)[m], m)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.zipIdx_append]
      simp [Nat.min_eq_left hlt.le]
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hlt]
    split_ifs <;> rfl

private lemma lagrangeBasisNat_zero_mod (xs : List ℕ) (i t : ℕ) :
    lagrangeBasisNat 0 xs i t = 0 := by
  simp [lagrangeBasisNat, invMod]

private lemma computableInPolyTime_lagProdCore :
    ComputableInPolyTime
      (encodeProdList unaryUnit
        (encodeProdList encodeBinaryNatList (encodeProdList unaryUnit encodeBinaryNat)))
      encodeBinaryNat
      (fun c : ℕ × List ℕ × ℕ × ℕ ↦
        if c.1 = 0 then 0
        else (c.2.1.zipIdx.foldl (fun acc q ↦
          if q.2 = c.2.2.1 then acc
          else (acc * ((c.2.2.2 % c.1 + c.1 - q.1 % c.1) % c.1)) % c.1) 1) % c.1) := by
  let E := encodeProdList unaryUnit
    (encodeProdList encodeBinaryNatList (encodeProdList unaryUnit encodeBinaryNat))
  let E1 := encodeProdList E unaryUnit
  let Est := encodeProdList E1 encodeBinaryNatList
  have hp : ComputableInPolyTime E unaryUnit Prod.fst := pfst
  have hxs : ComputableInPolyTime E encodeBinaryNatList (fun c ↦ c.2.1) := psnd.comp pfst
  have hi : ComputableInPolyTime E unaryUnit (fun c ↦ c.2.2.1) := psnd.comp (psnd.comp pfst)
  have ha : ComputableInPolyTime E encodeBinaryNat (fun c ↦ c.2.2.2) := psnd.comp (psnd.comp psnd)
  have hc : ComputableInPolyTime Est E (fun r ↦ r.1.1) :=
    (pfst (ea := E1) (eb := encodeBinaryNatList)).comp (pfst (ea := E) (eb := unaryUnit))
  have hj : ComputableInPolyTime Est unaryUnit (fun r ↦ r.1.2) :=
    (pfst (ea := E1) (eb := encodeBinaryNatList)).comp (psnd (ea := E) (eb := unaryUnit))
  have hacc := computableInPolyTime_headD_default1 (ea := Est) (fL := Prod.snd) psnd
  have hp_b := (hc.comp hp).comp computableInPolyTime_unary_to_binary
  have ha_b := hc.comp ha
  have hxj := ((hc.comp hxs).prodMk hj).comp computableInPolyTime_getD_binNatList
  have hfac := (((((ha_b.prodMk hp_b).comp computableInPolyTime_mod_nat_binary).prodMk hp_b).comp
    computableInPolyTime_add_nat_binary).prodMk
    ((hxj.prodMk hp_b).comp computableInPolyTime_mod_nat_binary) |>.comp
    computableInPolyTime_sub_nat_binary).prodMk hp_b |>.comp computableInPolyTime_mod_nat_binary
  have hmul := (((hacc.prodMk hfac).comp computableInPolyTime_mul_nat_binary).prodMk hp_b).comp
    computableInPolyTime_mod_nat_binary
  have hstep : ComputableInPolyTime Est encodeBinaryNatList
      (fun r ↦ if r.1.1.1 = 0 then [1]
        else lagProdStep Prod.fst (fun c ↦ c.2.2.1) (fun c ↦ c.2.2.2) (fun c ↦ c.2.1) r) :=
    (ComputableInPolyTime.ite (peq (hc.comp hp) (pconst 0)) (pconst [1])
      (ComputableInPolyTime.ite (peq hj (hc.comp hi))
        (hacc.comp computableInPolyTime_singleton_binNatList)
        (hmul.comp computableInPolyTime_singleton_binNatList))).of_eq fun r ↦ by
      by_cases hp0 : r.1.1.1 = 0
      · simp [hp0]
      · by_cases hji : r.1.2 = r.1.1.2.2.1 <;> simp [hp0, lagProdStep, hji]
  have hiter := computableInPolyTime_iterate_natList
    (hxs.comp computableInPolyTime_length_binNatList) (pconst [1]) hstep
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 6) fun c m hm ↦ by
      by_cases hp0 : c.1 = 0
      · have hconst : ∀ k, iterNatList
            (fun r ↦ if r.1.1.1 = 0 then [1]
              else lagProdStep Prod.fst (fun x ↦ x.2.2.1) (fun x ↦ x.2.2.2) (fun x ↦ x.2.1) r)
            (fun _ ↦ [1]) c k = [1] := fun k ↦ by
          induction k with
          | zero => simp [iterNatList_zero]
          | succ k ih => rw [iterNatList_succ, ih]; simp [hp0]
        rw [hconst m]
        have hb := length_encBinNatList_singleton_le 1 1 (by decide)
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
      · have heq : ∀ k, iterNatList
            (fun r ↦ if r.1.1.1 = 0 then [1]
              else lagProdStep Prod.fst (fun x ↦ x.2.2.1) (fun x ↦ x.2.2.2) (fun x ↦ x.2.1) r)
            (fun _ ↦ [1]) c k =
            iterNatList
              (lagProdStep Prod.fst (fun x ↦ x.2.2.1) (fun x ↦ x.2.2.2) (fun x ↦ x.2.1))
              (fun _ ↦ [1]) c k := fun k ↦ by
          induction k with
          | zero => simp [iterNatList_zero]
          | succ k ih => rw [iterNatList_succ, iterNatList_succ, ih]; simp [hp0]
        have hm' : m ≤ c.2.1.length := hm
        rw [heq m, iterNatList_lagProdStep Prod.fst (fun x ↦ x.2.2.1) (fun x ↦ x.2.2.2)
          (fun x ↦ x.2.1) c m hm']
        have hlt_val : ∀ (l : List (ℕ × ℕ)) (init : ℕ), init ≤ max 1 c.1 →
            l.foldl (fun acc q ↦
              if q.2 = c.2.2.1 then acc
              else (acc * ((c.2.2.2 % c.1 + c.1 - q.1 % c.1) % c.1)) % c.1)
              init ≤ max 1 c.1 := by
          intro l; induction l with
          | nil => intro init h; exact h
          | cons q qs ih =>
            intro init h; simp only [List.foldl_cons]; apply ih
            split_ifs
            · exact h
            · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)).le.trans (le_max_right _ _)
        have hle1 := hlt_val ((c.2.1.take m).zipIdx) 1 (le_max_left _ _)
        have hpL : c.1 ≤ (E c).length := by simp [E]
        have hpow : ((c.2.1.take m).zipIdx.foldl (fun acc q ↦
            if q.2 = c.2.2.1 then acc
            else (acc * ((c.2.2.2 % c.1 + c.1 - q.1 % c.1) % c.1)) % c.1) 1) <
            2 ^ ((E c).length + 2) := by
          have h1 : max 1 c.1 < 2 ^ ((E c).length + 2) := by
            have hlt := Nat.lt_two_pow_self (n := (E c).length + 2); omega
          exact lt_of_le_of_lt hle1 h1
        have hb := length_encBinNatList_singleton_le _ ((E c).length + 2) hpow
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
  have hmod := ((computableInPolyTime_headD_default1 hiter).prodMk
    (hp.comp computableInPolyTime_unary_to_binary)).comp computableInPolyTime_mod_nat_binary
  exact (ComputableInPolyTime.ite (peq hp (pconst 0)) (pconst 0) hmod).of_eq fun c ↦ by
    by_cases hp0 : c.1 = 0
    · simp [hp0]
    · have heq : ∀ k, iterNatList
          (fun r ↦ if r.1.1.1 = 0 then [1]
            else lagProdStep Prod.fst (fun x ↦ x.2.2.1) (fun x ↦ x.2.2.2) (fun x ↦ x.2.1) r)
          (fun _ ↦ [1]) c k =
          iterNatList
            (lagProdStep Prod.fst (fun x ↦ x.2.2.1) (fun x ↦ x.2.2.2) (fun x ↦ x.2.1))
            (fun _ ↦ [1]) c k := fun k ↦ by
        induction k with
        | zero => simp [iterNatList_zero]
        | succ k ih => rw [iterNatList_succ, iterNatList_succ, ih]; simp [hp0]
      simp only [hp0, decide_false, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
      rw [heq, iterNatList_lagProdStep _ _ _ _ c c.2.1.length le_rfl, List.take_length]
      rfl

theorem computableInPolyTime_lagrangeBasisNat {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    {p i t : γ → ℕ} {xs : γ → List ℕ}
    (hp : ComputableInPolyTime ea unaryUnit p)
    (hxs : ComputableInPolyTime ea encodeBinaryNatList xs)
    (hi : ComputableInPolyTime ea unaryUnit i)
    (ht : ComputableInPolyTime ea encodeBinaryNat t) :
    ComputableInPolyTime ea encodeBinaryNat
      (fun c ↦ lagrangeBasisNat (p c) (xs c) (i c) (t c)) := by
  have hnum := (hp.prodMk (hxs.prodMk (hi.prodMk ht))).comp computableInPolyTime_lagProdCore
  have hxi := (hxs.prodMk hi).comp computableInPolyTime_getD_binNatList
  have hden := (hp.prodMk (hxs.prodMk (hi.prodMk hxi))).comp computableInPolyTime_lagProdCore
  have hinv := (hp.prodMk hden).comp computableInPolyTime_invMod
  have hp_b := hp.comp computableInPolyTime_unary_to_binary
  exact (ComputableInPolyTime.ite (peq hp (pconst 0)) (pconst 0)
    (((hnum.prodMk hinv).comp computableInPolyTime_mul_nat_binary).prodMk hp_b |>.comp
      computableInPolyTime_mod_nat_binary)).of_eq fun c ↦ by
    by_cases hp0 : p c = 0
    · simp [hp0, lagrangeBasisNat_zero_mod]
    · simp [hp0, lagrangeBasisNat]

theorem computableInPolyTime_lagrangeEvalNat {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    {p t : γ → ℕ} {xs ys : γ → List ℕ}
    (hp : ComputableInPolyTime ea unaryUnit p)
    (hxs : ComputableInPolyTime ea encodeBinaryNatList xs)
    (hys : ComputableInPolyTime ea encodeBinaryNatList ys)
    (ht : ComputableInPolyTime ea encodeBinaryNat t) :
    ComputableInPolyTime ea encodeBinaryNat
      (fun c ↦ lagrangeEvalNat (p c) (xs c) (ys c) (t c)) := by
  let E1 := encodeProdList ea unaryUnit
  have hbasis := computableInPolyTime_lagrangeBasisNat (ea := E1)
    ((pfst (ea := ea) (eb := unaryUnit)).comp hp)
    ((pfst (ea := ea) (eb := unaryUnit)).comp hxs)
    (psnd (ea := ea) (eb := unaryUnit))
    ((pfst (ea := ea) (eb := unaryUnit)).comp ht)
  have hp_b := ((pfst (ea := ea) (eb := unaryUnit)).comp hp).comp
    computableInPolyTime_unary_to_binary
  have hy_i := (((pfst (ea := ea) (eb := unaryUnit)).comp hys).prodMk
    (psnd (ea := ea) (eb := unaryUnit))).comp computableInPolyTime_getD_binNatList
  have hterm : ComputableInPolyTime E1 encodeBinaryNat
      (fun r ↦ ((ys r.1).getD r.2 0 % p r.1) * lagrangeBasisNat (p r.1) (xs r.1) r.2 (t r.1)) :=
    (((hy_i.prodMk hp_b).comp computableInPolyTime_mod_nat_binary).prodMk hbasis).comp
      computableInPolyTime_mul_nat_binary
  have hsum := computableInPolyTime_sum_range_binNat
    (hxs.comp computableInPolyTime_length_binNatList) hterm
  exact ((hsum.prodMk (hp.comp computableInPolyTime_unary_to_binary)).comp
    computableInPolyTime_mod_nat_binary).of_eq fun c ↦ by
    unfold lagrangeEvalNat
    have hfold_mod : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
        (l.foldl (fun acc i ↦ (acc + f i) % p c) init) % p c =
          (init + (l.map f).sum) % p c := by
      intro l f; induction l with
      | nil => intro init; simp
      | cons x xs ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hsum_range : ∀ n (g : ℕ → ℕ), ∑ i ∈ Finset.range n, g i = ((List.range n).map g).sum := by
      intro n g; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton, ih]
    dsimp only [Function.comp_apply, id_eq]
    rw [hfold_mod, Nat.zero_add, hsum_range]

theorem computableInPolyTime_liptonDecodeNat {γ γΓ : Type} [Finite γΓ] {ea : γ → List γΓ}
    {p N : γ → ℕ} {ys : γ → List ℕ}
    (hp : ComputableInPolyTime ea unaryUnit p)
    (hN : ComputableInPolyTime ea unaryUnit N)
    (hys : ComputableInPolyTime ea encodeBinaryNatList ys) :
    ComputableInPolyTime ea encodeBinaryNat (fun c ↦ liptonDecodeNat (p c) (N c) (ys c)) := by
  have hnodes : ComputableInPolyTime ea encodeBinaryNatList
      (fun c ↦ (List.range (N c + 1)).map (· + 1)) :=
    computableInPolyTime_build_binNatList (padd hN (pconst 1))
      ((padd psnd (pconst 1)).comp computableInPolyTime_unary_to_binary)
  exact computableInPolyTime_lagrangeEvalNat hp hnodes hys (pconst 0)

-- Non-vacuity check: `isPrimeBool 7 = true`, `invMod 7 3 = 5`, and CRT recovery on `[3, 5]`.
private example :
    isPrimeBool 7 = true ∧ invMod 7 3 = 5 ∧ crtReconstruct [3, 5] [2, 1] = 11 :=
  ⟨by decide, by decide, by decide⟩

end PaperLib.Computability.Complexity
