module

public import PaperLib.NumberTheory.PisanoPeriod.Divisibility
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Lifting the Exponent, Prime-Power Lifting, and Odd-Modulus Order Classification

This module develops $p$-adic Lifting the Exponent (LTE) for modular Horadam sequences
`horadam 0 1 a b`, prime-power lifting for Pisano periods and ranks of appearance (including
Renault's dyadic stabilization laws), and the resulting invariance and rank classification of the
Pisano order `pisanoOrder K 1 m` on odd prime powers and general odd moduli:

1. **Lifting the Exponent for `horadam 0 1 a b`**: binomial expansion of `abFibMatrix a b ^ d` in
   the form `w • 1 + u • J`, proving exact $p$-adic valuation lifting at odd primes and in both
   dyadic regimes (`v₂(U_{α(2)}) ≥ 2` and `v₂(U_{α(2)}) = 1`).
2. **Prime-power rank and period lifting**: step dichotomies
   `pisanoPeriod a b (p ^ (e + 1)) ∈ {pisanoPeriod a b (p ^ e), p * pisanoPeriod a b (p ^ e)}`
   and similarly for `pisanoRank`, together with exact stabilization-exponent formulas at odd
   primes and powers of `2`, and Renault's dyadic `IsGreatest` stabilization formulas for `2 ^ e`.
3. **Odd-modulus Pisano order classification**: `pisanoOrder K 1 (p ^ e) = pisanoOrder K 1 p` for
   odd primes `p`, and the three-way characterization of `pisanoOrder K 1 m ∈ {1, 2, 4}` for every
   odd `m ≥ 1` alongside prime-factor characterizations for orders `1` and `4`.

## Main declarations

* `LinearRecurrence.abFibMatrix_pow_eq_smul_add`,
  `LinearRecurrence.not_prime_dvd_horadam_pisanoRank_add_one`: matrix decomposition at a modular
  zero index and non-divisibility of the companion entry.
* `LinearRecurrence.padicValInt_horadam_mul_pisanoRank_of_odd`,
  `LinearRecurrence.padicValInt_two_horadam_mul_pisanoRank_of_ge_two`,
  `LinearRecurrence.padicValInt_two_horadam_mul_pisanoRank_of_eq_one_odd`,
  `LinearRecurrence.four_dvd_horadam_two_mul_pisanoRank_two`,
  `LinearRecurrence.padicValInt_two_horadam_mul_pisanoRank_of_eq_one_even`: odd-prime and dyadic
  Lifting the Exponent formulas for `horadam 0 1 a b`.
* `LinearRecurrence.pisanoPeriod_prime_pow_succ_cases`,
`LinearRecurrence.pisanoPeriod_prime_pow_eq_pow_mul`,
`LinearRecurrence.pisanoRank_prime_pow_succ_cases`,
`LinearRecurrence.pisanoRank_prime_pow_eq_pow_mul`,
`LinearRecurrence.pisanoPeriod_odd_prime_pow_eq`, `LinearRecurrence.pisanoPeriod_four_cases`,
`LinearRecurrence.pisanoPeriod_two_pow_eq`: prime-power lifting laws.
* `LinearRecurrence.pisanoPeriod_two_pow_eq_max`, `LinearRecurrence.pisanoRank_two_pow_eq_max`,
`LinearRecurrence.pisanoPeriod_kFib_two_pow_eq_max`,
`LinearRecurrence.pisanoRank_kFib_two_pow_eq_max`: Renault's dyadic stabilization laws.
* `LinearRecurrence.pisanoOrder_kFib_odd_prime_pow`,
  `LinearRecurrence.pisanoOrder_kFib_eq_four_iff_odd_rank`,
  `LinearRecurrence.pisanoOrder_kFib_eq_four_iff`,
  `LinearRecurrence.pisanoOrder_kFib_eq_two_iff_of_odd`,
  `LinearRecurrence.pisanoOrder_kFib_eq_one_iff_of_odd`,
  `LinearRecurrence.pisanoOrder_kFib_eq_one_iff_forall_primeFactors_of_odd`,
  `LinearRecurrence.pisanoOrder_kFib_eq_four_iff_forall_primeFactors_of_odd`: odd prime-power
  order invariance and odd-modulus order classification.
* `LinearRecurrence.pisano_fib_twentyfive_witness`, `LinearRecurrence.pisano_fib_dyadic_witness`,
`LinearRecurrence.pisano_fib_odd_order_witnesses`: non-vacuity and concrete witnesses.
## References
- Brennan Benfield, Oliver Lippard, *Connecting Zeros in Pisano Periods to Prime
  Factors of $K$-Fibonacci Numbers*, arXiv:2407.20048 (2024) (CC BY 4.0).
-/

@[expose] public section

namespace LinearRecurrence
open PaperLib.LinearRecurrence

private lemma intCast_horadam_eq (a b : ℤ) (m n : ℕ) :
    ((horadam (0 : ℤ) 1 a b n : ℤ) : ZMod m) = (horadam (0 : ℤ) 1 a b n : ZMod m) := by
  simpa using horadam_map (Int.castRingHom (ZMod m)) (0 : ℤ) 1 a b n

private lemma mat_mul_natCast (A : Matrix (Fin 2) (Fin 2) ℤ) (c : ℕ) :
    A * (c : ℕ) = (c : ℤ) • A := by
  induction c with
  | zero => simp
  | succ c ih => push_cast; rw [mul_add, mul_one, ih, add_smul, one_smul]

/-! ### Lifting the Exponent (LTE) for `horadam 0 1 a b` -/

section LiftingTheExponent

private def lteJ (a b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => b
    | 1, 0 => 1
    | 1, 1 => -a

private lemma lteJ_one_zero (a b : ℤ) : lteJ a b 1 0 = 1 :=
  rfl

private lemma lteJ_sq_one_zero (a b : ℤ) : (lteJ a b ^ 2) 1 0 = -a := by
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
  simp [lteJ]

/-- Matrix power decomposition at an index `d ≥ 1`:
`abFibMatrix a b ^ d = horadam 0 1 a b (d + 1) • 1 + horadam 0 1 a b d • J`. -/
theorem abFibMatrix_pow_eq_smul_add (a b : ℤ) {d : ℕ} (hd : 1 ≤ d) :
    abFibMatrix a b ^ d =
      horadam (0 : ℤ) 1 a b (d + 1) • (1 : Matrix (Fin 2) (Fin 2) ℤ) +
        horadam (0 : ℤ) 1 a b d • Matrix.of fun i j : Fin 2 ↦
          match i, j with
          | 0, 0 => 0
          | 0, 1 => b
          | 1, 0 => 1
          | 1, 1 => -a := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hrec : b * horadam (0 : ℤ) 1 a b r =
      horadam (0 : ℤ) 1 a b (r + 2) - a * horadam (0 : ℤ) 1 a b (r + 1) := by
    have h := horadam_add_two (0 : ℤ) 1 a b r; omega
  rw [abFibMatrix_pow_eq a b hd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Nat.add_sub_cancel] <;> norm_num <;> linarith [hrec]

/-- Non-divisibility of `horadam 0 1 a b (pisanoRank a b p + 1)` by a prime `p` with
`Nat.Coprime b.natAbs p`. -/
theorem not_prime_dvd_horadam_pisanoRank_add_one {a b : ℤ} {p : ℕ} (hp : p.Prime)
    (hb : Nat.Coprime b.natAbs p) :
    ¬ (p : ℤ) ∣ horadam (0 : ℤ) 1 a b (pisanoRank a b p + 1) := by
  intro hdvd
  have h0 : (horadam (0 : ℤ) 1 a b (pisanoRank a b p + 1) : ZMod p) = 0 := by
    rw [← intCast_horadam_eq]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  have hres : pisanoResidue a b p = 0 := by rw [pisanoResidue_def]; exact h0
  have hu := isUnit_pisanoResidue (a := a) (b := b) hp.one_lt.le hb
  rw [hres] at hu
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have : Nontrivial (ZMod p) := ZMod.nontrivial p
  exact not_isUnit_zero hu

private lemma smul_one_pow {R : Type*} [CommRing R] (w : R) (k : ℕ) :
    (w • (1 : Matrix (Fin 2) (Fin 2) R)) ^ k = w ^ k • 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, pow_succ, mul_comm]

private lemma horadam_mul_eq_sum_choose (a b : ℤ) {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    let w := horadam (0 : ℤ) 1 a b (d + 1)
    let u := horadam (0 : ℤ) 1 a b d
    horadam (0 : ℤ) 1 a b (n * d) =
      (n : ℤ) * w ^ (n - 1) * u +
        ∑ j ∈ Finset.Ico 2 (n + 1),
          (Nat.choose n j : ℤ) * w ^ (n - j) * u ^ j * (lteJ a b ^ j) 1 0 := by
  intro w u
  have hmat :
      abFibMatrix a b ^ (n * d) =
        (u • lteJ a b + w • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ^ n := by
    rw [mul_comm, pow_mul, abFibMatrix_pow_eq_smul_add a b hd, add_comm]
    rfl
  have hcomm : Commute (u • lteJ a b) (w • (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, smul_smul, smul_smul, mul_comm u w]
  have hbin := hcomm.add_pow n
  have hLHS : ((abFibMatrix a b ^ (n * d)) 1 0) = horadam (0 : ℤ) 1 a b (n * d) :=
    abFibMatrix_pow_one_zero a b (n * d)
  have hsum :
      (∑ j ∈ Finset.range (n + 1), (u • lteJ a b) ^ j *
        (w • (1 : Matrix (Fin 2) (Fin 2) ℤ)) ^ (n - j) * (Nat.choose n j : ℕ)) 1 0 =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℤ) * w ^ (n - j) * u ^ j * (lteJ a b ^ j) 1 0 := by
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_pow, smul_one_pow, Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul,
      mat_mul_natCast, Matrix.smul_apply, smul_eq_mul, Matrix.smul_apply, smul_eq_mul]
    ring
  have hent := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) (hmat.trans hbin)
  rw [hLHS, hsum, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1)]
    at hent
  have h0 : (Nat.choose n 0 : ℤ) * w ^ (n - 0) * u ^ 0 * (lteJ a b ^ 0) 1 0 = 0 := by simp
  rw [h0, zero_add] at hent
  by_cases hn1 : n = 1
  · subst hn1; simpa [lteJ_one_zero] using hent
  · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n + 1)] at hent
    simpa [Nat.choose_one_right, lteJ_one_zero, mul_comm, mul_left_comm, mul_assoc, add_assoc]
      using hent

private lemma add_two_le_three_pow {k : ℕ} (hk : 1 ≤ k) : k + 2 ≤ 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ']; omega

private lemma add_two_le_two_pow {k : ℕ} (hk : 2 ≤ k) : k + 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ']; omega

private lemma multiplicity_add_two_le_of_odd {p j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : 2 ≤ j) : multiplicity p j + 2 ≤ j := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rcases eq_or_ne (multiplicity p j) 0 with h0 | hpos
  · omega
  · have h1 : 1 ≤ multiplicity p j := Nat.one_le_iff_ne_zero.mpr hpos
    have hpow : p ^ multiplicity p j ≤ j := Nat.le_of_dvd (by omega) (pow_multiplicity_dvd p j)
    exact le_trans (add_two_le_three_pow h1) (le_trans (Nat.pow_le_pow_left hp3 _) hpow)

private lemma lte_tail_dvd {p r v_n j n : ℕ} {u : ℤ} (hp : p.Prime) (hr : 1 ≤ r)
    (hpr : p ≠ 2 ∨ 2 ≤ r) (hj2 : 2 ≤ j) (hjn : j ≤ n)
    (hvn : p ^ v_n ∣ n) (hu : (p : ℤ) ^ r ∣ u) :
    (p : ℤ) ^ (v_n + r + 1) ∣ (Nat.choose n j : ℤ) * u ^ j := by
  have hu_nat : p ^ r ∣ u.natAbs := by rw [← Int.natCast_dvd, Nat.cast_pow]; exact hu
  have hu_pow : p ^ (r * j) ∣ u.natAbs ^ j := by rw [pow_mul]; exact pow_dvd_pow_of_dvd hu_nat j
  have hvj_le : multiplicity p j + r + 1 ≤ r * j := by
    set vj := multiplicity p j
    rcases hpr with hp2 | hr2
    · have hmul : r * (vj + 2) ≤ r * j :=
        Nat.mul_le_mul_left r (multiplicity_add_two_le_of_odd hp hp2 hj2)
      nlinarith
    · rcases (by omega : vj = 0 ∨ vj = 1 ∨ 2 ≤ vj) with hv0 | hv1 | hv2
      · rw [hv0]; nlinarith
      · rw [hv1]; nlinarith
      · have hj_ge : vj + 2 ≤ j := le_trans (add_two_le_two_pow hv2)
          (le_trans (Nat.pow_le_pow_left hp.two_le vj)
            (Nat.le_of_dvd (by omega) (pow_multiplicity_dvd p j)))
        have hmul := Nat.mul_le_mul_left r hj_ge; nlinarith
  have hnat : p ^ (v_n + r + 1) ∣ Nat.choose n j * u.natAbs ^ j := by
    rcases le_or_gt v_n (multiplicity p j) with hle | hlt
    · exact dvd_trans (pow_dvd_pow p (by omega)) (dvd_mul_of_dvd_right hu_pow (Nat.choose n j))
    · set vj := multiplicity p j
      have hfac : j.factorization p = vj := Nat.factorization_def j hp
      have hord : p ^ vj * ordCompl[p] j = j := by
        simpa [hfac] using Nat.ordProj_mul_ordCompl_eq_self j p
      have hq_cop : Nat.Coprime (p ^ (v_n - vj)) (ordCompl[p] j) :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))).pow_left _
      have hbinom : n * Nat.choose (n - 1) (j - 1) = Nat.choose n j * j := by
        have h := Nat.add_one_mul_choose_eq (n - 1) (j - 1)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel (by omega : 1 ≤ j)] at h
      have hdiv_lhs : p ^ v_n ∣ Nat.choose n j * (p ^ vj * ordCompl[p] j) := by
        rw [hord, ← hbinom]; exact dvd_mul_of_dvd_left hvn _
      have hdiv_step :
          p ^ vj * p ^ (v_n - vj) ∣ p ^ vj * (Nat.choose n j * ordCompl[p] j) := by
        rw [← pow_add, show vj + (v_n - vj) = v_n by omega]
        simpa only [mul_left_comm, mul_assoc] using hdiv_lhs
      have hdiv_choose : p ^ (v_n - vj) ∣ Nat.choose n j :=
        hq_cop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos vj)).mp hdiv_step)
      have hmul : p ^ ((v_n - vj) + r * j) ∣ Nat.choose n j * u.natAbs ^ j := by
        rw [pow_add]; exact mul_dvd_mul hdiv_choose hu_pow
      exact dvd_trans (pow_dvd_pow p (by omega)) hmul
  rw [← Nat.cast_pow, Int.natCast_dvd]
  simpa [Int.natAbs_mul, Int.natAbs_pow] using hnat

private lemma lte_ne_zero_and_valuation_step {a b : ℤ} {p d n : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (hn : 1 ≤ n) (hdu : (p : ℤ) ∣ horadam (0 : ℤ) 1 a b d)
    (hdw : ¬ (p : ℤ) ∣ horadam (0 : ℤ) 1 a b (d + 1))
    (hu_ne : horadam (0 : ℤ) 1 a b d ≠ 0)
    (hpr : p ≠ 2 ∨ 2 ≤ padicValInt p (horadam (0 : ℤ) 1 a b d)) :
    horadam (0 : ℤ) 1 a b (n * d) ≠ 0 ∧
      padicValInt p (horadam (0 : ℤ) 1 a b (n * d)) =
        multiplicity p n + padicValInt p (horadam (0 : ℤ) 1 a b d) := by
  have : Fact p.Prime := ⟨hp⟩
  set u := horadam (0 : ℤ) 1 a b d
  set w := horadam (0 : ℤ) 1 a b (d + 1)
  set v_n := multiplicity p n
  set r := padicValInt p u
  have hr1 : 1 ≤ r := ((padicValInt_dvd_iff 1 u).mp (by simpa using hdu)).resolve_left hu_ne
  have hvn : p ^ v_n ∣ n := pow_multiplicity_dvd p n
  have hur : (p : ℤ) ^ r ∣ u := padicValInt_dvd u
  have heq := horadam_mul_eq_sum_choose a b hd hn
  set tail := ∑ j ∈ Finset.Ico 2 (n + 1),
    (Nat.choose n j : ℤ) * w ^ (n - j) * u ^ j * (lteJ a b ^ j) 1 0
  have htail : (p : ℤ) ^ (v_n + r + 1) ∣ tail := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hj_mem := Finset.mem_Ico.mp hj
    have hdvd := lte_tail_dvd hp hr1 hpr hj_mem.1 (by omega) hvn hur
    rw [show (Nat.choose n j : ℤ) * w ^ (n - j) * u ^ j * (lteJ a b ^ j) 1 0 =
        ((Nat.choose n j : ℤ) * u ^ j) * (w ^ (n - j) * (lteJ a b ^ j) 1 0) by ring]
    exact dvd_mul_of_dvd_left hdvd _
  have hw_ne : w ≠ 0 := by intro h0; rw [h0] at hdw; exact hdw (dvd_zero _)
  have hndvd_w_pow : ¬ (p : ℤ) ∣ w ^ (n - 1) := fun h ↦
    hdw ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h)
  have hmain_ne : (n : ℤ) * w ^ (n - 1) * u ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Int.natCast_ne_zero.mpr (by omega)) (pow_ne_zero _ hw_ne)) hu_ne
  have hmain_val : padicValInt p ((n : ℤ) * w ^ (n - 1) * u) = v_n + r := by
    rw [padicValInt.mul (mul_ne_zero (Int.natCast_ne_zero.mpr (by omega)) (pow_ne_zero _ hw_ne))
        hu_ne,
      padicValInt.mul (Int.natCast_ne_zero.mpr (by omega)) (pow_ne_zero _ hw_ne),
      padicValInt.of_nat, padicValInt.eq_zero_of_not_dvd hndvd_w_pow, add_zero]
  have hmain_dvd : (p : ℤ) ^ (v_n + r) ∣ (n : ℤ) * w ^ (n - 1) * u := by
    rw [← hmain_val]; exact padicValInt_dvd _
  have hdvd_lhs : (p : ℤ) ^ (v_n + r) ∣ horadam (0 : ℤ) 1 a b (n * d) := by
    rw [heq]; exact dvd_add hmain_dvd (dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ _)) htail)
  have hndvd_lhs : ¬ (p : ℤ) ^ (v_n + r + 1) ∣ horadam (0 : ℤ) 1 a b (n * d) := by
    intro hdvd_succ
    rw [heq] at hdvd_succ
    have hle := ((padicValInt_dvd_iff (v_n + r + 1) _).mp
      ((dvd_add_left htail).mp hdvd_succ)).resolve_left hmain_ne
    change v_n + r + 1 ≤ padicValInt p ((n : ℤ) * w ^ (n - 1) * u) at hle
    rw [hmain_val] at hle
    omega
  have hlhs_ne : horadam (0 : ℤ) 1 a b (n * d) ≠ 0 := by
    intro h0; rw [h0] at hndvd_lhs; exact hndvd_lhs (dvd_zero _)
  have hle1 := ((padicValInt_dvd_iff (v_n + r) _).mp hdvd_lhs).resolve_left hlhs_ne
  have hlt2 : ¬ v_n + r + 1 ≤ padicValInt p (horadam (0 : ℤ) 1 a b (n * d)) := fun h ↦
    hndvd_lhs ((padicValInt_dvd_iff (v_n + r + 1) _).mpr (Or.inr h))
  exact ⟨hlhs_ne, by omega⟩

/-- **Odd-prime Lifting the Exponent for `horadam 0 1 a b`.** For an odd prime `p` with
`Nat.Coprime b.natAbs p`, if `horadam 0 1 a b (pisanoRank a b p) ≠ 0`, then for every `n ≥ 1`,
`padicValInt p (horadam 0 1 a b (n * pisanoRank a b p)) =
multiplicity p n + padicValInt p (horadam 0 1 a b (pisanoRank a b p))`. -/
theorem padicValInt_horadam_mul_pisanoRank_of_odd {a b : ℤ} {p n : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hb : Nat.Coprime b.natAbs p)
    (hu : horadam (0 : ℤ) 1 a b (pisanoRank a b p) ≠ 0) (hn : 1 ≤ n) :
    padicValInt p (horadam (0 : ℤ) 1 a b (n * pisanoRank a b p)) =
      multiplicity p n + padicValInt p (horadam (0 : ℤ) 1 a b (pisanoRank a b p)) := by
  have hr_pos := pisanoRank_pos (a := a) hp.one_lt.le hb
  have hdu : (p : ℤ) ∣ horadam (0 : ℤ) 1 a b (pisanoRank a b p) :=
    (dvd_horadam_iff_pisanoRank_dvd hp.one_lt.le hb _).mpr dvd_rfl
  exact (lte_ne_zero_and_valuation_step hp hr_pos hn hdu
    (not_prime_dvd_horadam_pisanoRank_add_one hp hb) hu (Or.inl hp2)).2

/-- **Dyadic Lifting the Exponent (`v₂ ≥ 2` regime).** When `Nat.Coprime b.natAbs 2`,
`horadam 0 1 a b (pisanoRank a b 2) ≠ 0`, and
`2 ≤ padicValInt 2 (horadam 0 1 a b (pisanoRank a b 2))`, every `n ≥ 1` satisfies
`padicValInt 2 (horadam 0 1 a b (n * pisanoRank a b 2)) =
multiplicity 2 n + padicValInt 2 (horadam 0 1 a b (pisanoRank a b 2))`. -/
theorem padicValInt_two_horadam_mul_pisanoRank_of_ge_two {a b : ℤ} {n : ℕ}
    (hb : Nat.Coprime b.natAbs 2)
    (hu : horadam (0 : ℤ) 1 a b (pisanoRank a b 2) ≠ 0)
    (hge : 2 ≤ padicValInt 2 (horadam (0 : ℤ) 1 a b (pisanoRank a b 2))) (hn : 1 ≤ n) :
    padicValInt 2 (horadam (0 : ℤ) 1 a b (n * pisanoRank a b 2)) =
      multiplicity 2 n + padicValInt 2 (horadam (0 : ℤ) 1 a b (pisanoRank a b 2)) := by
  have hr_pos := pisanoRank_pos (a := a) (by decide : 1 ≤ 2) hb
  have hdu : (2 : ℤ) ∣ horadam (0 : ℤ) 1 a b (pisanoRank a b 2) :=
    (dvd_horadam_iff_pisanoRank_dvd (by decide : 1 ≤ 2) hb _).mpr dvd_rfl
  exact (lte_ne_zero_and_valuation_step Nat.prime_two hr_pos hn hdu
    (not_prime_dvd_horadam_pisanoRank_add_one Nat.prime_two hb) hu (Or.inr hge)).2

/-- **Dyadic Lifting the Exponent (`v₂ = 1`, odd multiplier).** When `Nat.Coprime b.natAbs 2`,
`horadam 0 1 a b (pisanoRank a b 2) ≠ 0`, and
`padicValInt 2 (horadam 0 1 a b (pisanoRank a b 2)) = 1`, every odd `n` satisfies
`padicValInt 2 (horadam 0 1 a b (n * pisanoRank a b 2)) = 1`. -/
theorem padicValInt_two_horadam_mul_pisanoRank_of_eq_one_odd {a b : ℤ} {n : ℕ}
    (hb : Nat.Coprime b.natAbs 2)
    (hu : horadam (0 : ℤ) 1 a b (pisanoRank a b 2) ≠ 0)
    (heq : padicValInt 2 (horadam (0 : ℤ) 1 a b (pisanoRank a b 2)) = 1) (hn : Odd n) :
    padicValInt 2 (horadam (0 : ℤ) 1 a b (n * pisanoRank a b 2)) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn_pos : 1 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  have hr_pos := pisanoRank_pos (a := a) (by decide : 1 ≤ 2) hb
  set u := horadam (0 : ℤ) 1 a b (pisanoRank a b 2)
  set w := horadam (0 : ℤ) 1 a b (pisanoRank a b 2 + 1)
  have h2u : (2 : ℤ) ∣ u := (dvd_horadam_iff_pisanoRank_dvd (by decide) hb _).mpr dvd_rfl
  have hndvd_w : ¬ (2 : ℤ) ∣ w := not_prime_dvd_horadam_pisanoRank_add_one Nat.prime_two hb
  have hw_ne : w ≠ 0 := by intro h0; rw [h0] at hndvd_w; exact hndvd_w (dvd_zero _)
  have hndvd_w_pow : ¬ (2 : ℤ) ∣ w ^ (n - 1) := fun h ↦
    hndvd_w ((Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h)
  have hndvd_n : ¬ (2 : ℤ) ∣ (n : ℤ) := fun h ↦
    hn.not_two_dvd_nat (Int.natCast_dvd_natCast.mp h)
  have heq_sum := horadam_mul_eq_sum_choose a b hr_pos hn_pos
  set tail := ∑ j ∈ Finset.Ico 2 (n + 1),
    (Nat.choose n j : ℤ) * w ^ (n - j) * u ^ j * (lteJ a b ^ j) 1 0
  have h4_tail : (4 : ℤ) ∣ tail := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hj_mem := Finset.mem_Ico.mp hj
    have h4u : (4 : ℤ) ∣ u ^ j := by
      have h42 : (4 : ℤ) ∣ u ^ 2 := by obtain ⟨q, hq⟩ := h2u; exact ⟨q ^ 2, by rw [hq]; ring⟩
      exact dvd_trans h42 (pow_dvd_pow u hj_mem.1)
    rw [show (Nat.choose n j : ℤ) * w ^ (n - j) * u ^ j * (lteJ a b ^ j) 1 0 =
        u ^ j * ((Nat.choose n j : ℤ) * w ^ (n - j) * (lteJ a b ^ j) 1 0) by ring]
    exact dvd_mul_of_dvd_left h4u _
  have hmain_ne : (n : ℤ) * w ^ (n - 1) * u ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Int.natCast_ne_zero.mpr (by omega)) (pow_ne_zero _ hw_ne)) hu
  have hmain_val : padicValInt 2 ((n : ℤ) * w ^ (n - 1) * u) = 1 := by
    rw [padicValInt.mul (mul_ne_zero (Int.natCast_ne_zero.mpr (by omega)) (pow_ne_zero _ hw_ne))
        hu,
      padicValInt.mul (Int.natCast_ne_zero.mpr (by omega)) (pow_ne_zero _ hw_ne),
      padicValInt.eq_zero_of_not_dvd hndvd_n, padicValInt.eq_zero_of_not_dvd hndvd_w_pow,
      zero_add, zero_add, heq]
  have h2_lhs : ((2 : ℕ) : ℤ) ^ 1 ∣ horadam (0 : ℤ) 1 a b (n * pisanoRank a b 2) := by
    rw [heq_sum, pow_one]
    exact dvd_add (dvd_mul_of_dvd_right h2u _) (dvd_trans (by decide : (2 : ℤ) ∣ 4) h4_tail)
  have h4_ndvd : ¬ (4 : ℤ) ∣ horadam (0 : ℤ) 1 a b (n * pisanoRank a b 2) := by
    intro h4
    rw [heq_sum] at h4
    have h4_main : ((2 : ℕ) : ℤ) ^ 2 ∣ (n : ℤ) * w ^ (n - 1) * u := by
      simpa [show ((2 : ℕ) : ℤ) ^ 2 = 4 by norm_num] using (dvd_add_left h4_tail).mp h4
    have h2le := ((padicValInt_dvd_iff 2 _).mp h4_main).resolve_left hmain_ne
    rw [hmain_val] at h2le
    omega
  have hlhs_ne : horadam (0 : ℤ) 1 a b (n * pisanoRank a b 2) ≠ 0 := by
    intro h0; rw [h0] at h4_ndvd; exact h4_ndvd (dvd_zero _)
  have h1le := ((padicValInt_dvd_iff 1 _).mp h2_lhs).resolve_left hlhs_ne
  have hlt2 : ¬ 2 ≤ padicValInt 2 (horadam (0 : ℤ) 1 a b (n * pisanoRank a b 2)) := fun h ↦
    h4_ndvd (by simpa using (padicValInt_dvd_iff 2 _).mpr (Or.inr h))
  omega

/-- Whenever `Nat.Coprime b.natAbs 2`, `4 ∣ horadam 0 1 a b (2 * pisanoRank a b 2)`. -/
theorem four_dvd_horadam_two_mul_pisanoRank_two {a b : ℤ} (hb : Nat.Coprime b.natAbs 2) :
    (4 : ℤ) ∣ horadam (0 : ℤ) 1 a b (2 * pisanoRank a b 2) := by
  have hr_pos := pisanoRank_pos (a := a) (by decide : 1 ≤ 2) hb
  have heq := horadam_mul_eq_sum_choose a b hr_pos (by decide : 1 ≤ 2)
  dsimp only at heq
  have hico : Finset.Ico 2 (2 + 1) = {2} := by decide
  rw [hico, Finset.sum_singleton] at heq
  simp only [Nat.cast_ofNat, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
    one_mul, lteJ_sq_one_zero] at heq
  obtain ⟨q, hq⟩ := (dvd_horadam_iff_pisanoRank_dvd (by decide : 1 ≤ 2) hb _).mpr dvd_rfl
  rw [heq, hq]
  exact ⟨q * (horadam (0 : ℤ) 1 a b (pisanoRank a b 2 + 1) - a * q), by ring⟩

/-- **Dyadic Lifting the Exponent (`v₂ = 1`, even multiplier).** When `Nat.Coprime b.natAbs 2` and
`horadam 0 1 a b (2 * pisanoRank a b 2) ≠ 0`, every positive even `n` satisfies
`padicValInt 2 (horadam 0 1 a b (n * pisanoRank a b 2)) =
multiplicity 2 n + padicValInt 2 (horadam 0 1 a b (2 * pisanoRank a b 2)) - 1`. -/
theorem padicValInt_two_horadam_mul_pisanoRank_of_eq_one_even {a b : ℤ} {n : ℕ}
    (hb : Nat.Coprime b.natAbs 2)
    (hu2 : horadam (0 : ℤ) 1 a b (2 * pisanoRank a b 2) ≠ 0)
    (hn : Even n) (hn0 : 1 ≤ n) :
    padicValInt 2 (horadam (0 : ℤ) 1 a b (n * pisanoRank a b 2)) =
      multiplicity 2 n + padicValInt 2 (horadam (0 : ℤ) 1 a b (2 * pisanoRank a b 2)) - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, rfl⟩ := hn
  have hk_pos : 1 ≤ k := by omega
  have h2r_pos : 1 ≤ 2 * pisanoRank a b 2 := by
    have := pisanoRank_pos (a := a) (by decide : 1 ≤ 2) hb; omega
  have h4u2 := four_dvd_horadam_two_mul_pisanoRank_two (a := a) hb
  have h2u2 := dvd_trans (by decide : (2 : ℤ) ∣ 4) h4u2
  have h2ge : 2 ≤ padicValInt 2 (horadam (0 : ℤ) 1 a b (2 * pisanoRank a b 2)) :=
    ((padicValInt_dvd_iff 2 _).mp (by simpa [pow_two] using h4u2)).resolve_left hu2
  have hndvd_w2 : ¬ (2 : ℤ) ∣ horadam (0 : ℤ) 1 a b (2 * pisanoRank a b 2 + 1) := by
    intro h2
    have h0 : (horadam (0 : ℤ) 1 a b (2 * pisanoRank a b 2 + 1) : ZMod 2) = 0 := by
      rw [← intCast_horadam_eq]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2
    rw [horadam_zmod_mul_pisanoRank_add_one (by decide : 1 ≤ 2) hb 2] at h0
    have hres_u := (isUnit_pisanoResidue (a := a) (b := b) (by decide : 1 ≤ 2) hb).pow 2
    rw [h0] at hres_u
    exact not_isUnit_zero hres_u
  have hstep := (lte_ne_zero_and_valuation_step Nat.prime_two h2r_pos hk_pos h2u2 hndvd_w2 hu2
    (Or.inr h2ge)).2
  rw [show (k + k) * pisanoRank a b 2 = k * (2 * pisanoRank a b 2) by ring, hstep]
  have hmult : multiplicity 2 (k + k) = multiplicity 2 k + 1 := by
    rw [show k + k = 2 * k by ring, Nat.multiplicity_mul (by decide) (by omega),
      Nat.Prime.multiplicity_self, add_comm]
  rw [hmult]
  omega

end LiftingTheExponent

/-! ### Prime-power rank and period lifting -/

section PrimePowerLifting

private lemma dvd_of_dvd_prime_mul {p x y : ℕ} (hp : p.Prime) (hx : 1 ≤ x)
    (hxy : x ∣ y) (hyp : y ∣ p * x) : y = p * x ∨ y = x := by
  obtain ⟨k, rfl⟩ := hxy
  rw [mul_comm x k] at hyp
  rcases (Nat.dvd_prime hp).mp ((Nat.mul_dvd_mul_iff_right hx).mp hyp) with hk1 | hkp
  · subst hk1; exact Or.inr (mul_one x)
  · subst hkp; exact Or.inl (mul_comm x k)

private lemma mat_one_add_pow_prime {p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s)
    (hps : p ≠ 2 ∨ 2 ≤ s) (B : Matrix (Fin 2) (Fin 2) ℤ) :
    ∃ B' : Matrix (Fin 2) (Fin 2) ℤ,
      (1 + (p : ℤ) ^ s • B) ^ p = 1 + (p : ℤ) ^ (s + 1) • B' ∧
        ∀ i j, (B' i j : ZMod p) = (B i j : ZMod p) := by
  have hcomm : Commute ((p : ℤ) ^ s • B) (1 : Matrix (Fin 2) (Fin 2) ℤ) := Commute.one_right _
  have hbin := hcomm.add_pow p
  rw [add_comm (1 : Matrix (Fin 2) (Fin 2) ℤ) ((p : ℤ) ^ s • B), hbin,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos p),
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_lt_succ hp.pos)]
  have h0 : ((p : ℤ) ^ s • B) ^ 0 * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (p - 0) *
      (Nat.choose p 0 : ℕ) = 1 := by simp
  have h1 : ((p : ℤ) ^ s • B) ^ 1 * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (p - 1) *
      (Nat.choose p 1 : ℕ) = (p : ℤ) ^ (s + 1) • B := by
    rw [pow_one, one_pow, mul_one, Nat.choose_one_right, mat_mul_natCast, smul_smul, pow_succ']
  rw [h0, h1, ← add_assoc]
  have htail_entry : ∀ j ∈ Finset.Ico 2 (p + 1),
      ∃ C : Matrix (Fin 2) (Fin 2) ℤ,
        ((p : ℤ) ^ s • B) ^ j * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (p - j) *
          (Nat.choose p j : ℕ) = (p : ℤ) ^ (s + 2) • C := by
    intro j hj
    have hj_mem := Finset.mem_Ico.mp hj
    rw [one_pow, mul_one, smul_pow, ← pow_mul, mat_mul_natCast, smul_smul]
    by_cases hjp : j = p
    · subst j
      rw [Nat.choose_self, Nat.cast_one, one_mul]
      have hexp : s + 2 ≤ s * p := by
        rcases hps with hp2 | hs2
        · have hp3 : 3 ≤ p := by have := hp.two_le; omega
          nlinarith
        · have hp2 : 2 ≤ p := hp.two_le; nlinarith
      refine ⟨(p : ℤ) ^ (s * p - (s + 2)) • B ^ p, ?_⟩
      rw [smul_smul, ← pow_add, show s + 2 + (s * p - (s + 2)) = s * p by omega]
    · obtain ⟨q, hq⟩ := hp.dvd_choose_self (k := j) (by omega) (by omega)
      have h2s : 2 * s ≤ s * j := by nlinarith [hj_mem.1]
      have hexp : s + 2 ≤ 1 + s * j := by omega
      refine ⟨((q : ℤ) * (p : ℤ) ^ (1 + s * j - (s + 2))) • B ^ j, ?_⟩
      rw [smul_smul, hq, Nat.cast_mul]
      congr 1
      calc
        (p : ℤ) * (q : ℤ) * (p : ℤ) ^ (s * j)
            = (q : ℤ) * (p : ℤ) ^ (1 + s * j) := by rw [pow_add, pow_one]; ring
        _ = (p : ℤ) ^ (s + 2) * ((q : ℤ) * (p : ℤ) ^ (1 + s * j - (s + 2))) := by
            rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hexp]
  choose C hC using fun j (hj : j ∈ Finset.Ico 2 (p + 1)) ↦ htail_entry j hj
  set Csum : Matrix (Fin 2) (Fin 2) ℤ := ∑ j ∈ Finset.Ico 2 (p + 1),
    if hj : j ∈ Finset.Ico 2 (p + 1) then C j hj else 0
  have hsum_eq :
      ∑ j ∈ Finset.Ico 2 (p + 1),
        ((p : ℤ) ^ s • B) ^ j * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (p - j) *
          (Nat.choose p j : ℕ) = (p : ℤ) ^ (s + 2) • Csum := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    change _ = (p : ℤ) ^ (s + 2) • (if hj : j ∈ Finset.Ico 2 (p + 1) then C j hj else 0)
    split_ifs
    exact hC j hj
  rw [hsum_eq]
  refine ⟨B + (p : ℤ) • Csum, ?_, ?_⟩
  · rw [add_assoc, smul_add]; congr 2; rw [smul_smul, ← pow_succ]
  · intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]

private lemma mat_one_add_pow_not_dvd {p s c : ℕ} (B : Matrix (Fin 2) (Fin 2) ℤ) :
    ∃ C : Matrix (Fin 2) (Fin 2) ℤ,
      (1 + (p : ℤ) ^ s • B) ^ c = 1 + (p : ℤ) ^ s • ((c : ℤ) • B + (p : ℤ) ^ s • C) := by
  by_cases hc0 : c = 0
  · subst hc0; exact ⟨0, by simp⟩
  have hcomm : Commute ((p : ℤ) ^ s • B) (1 : Matrix (Fin 2) (Fin 2) ℤ) := Commute.one_right _
  have hbin := hcomm.add_pow c
  rw [add_comm (1 : Matrix (Fin 2) (Fin 2) ℤ) ((p : ℤ) ^ s • B), hbin,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < c + 1)]
  have h0 : ((p : ℤ) ^ s • B) ^ 0 * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (c - 0) *
      (Nat.choose c 0 : ℕ) = 1 := by simp
  rw [h0]
  by_cases hc1 : c = 1
  · subst hc1; refine ⟨0, by simp⟩
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < c + 1)]
  have h1 : ((p : ℤ) ^ s • B) ^ 1 * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (c - 1) *
      (Nat.choose c 1 : ℕ) = (p : ℤ) ^ s • ((c : ℤ) • B) := by
    rw [pow_one, one_pow, mul_one, Nat.choose_one_right, mat_mul_natCast, smul_smul, smul_smul,
      mul_comm]
  rw [h1, ← add_assoc]
  have htail : ∀ j ∈ Finset.Ico 2 (c + 1),
      ∃ D : Matrix (Fin 2) (Fin 2) ℤ,
        ((p : ℤ) ^ s • B) ^ j * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (c - j) *
          (Nat.choose c j : ℕ) = (p : ℤ) ^ (2 * s) • D := by
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
    have h2s : 2 * s ≤ s * j := by nlinarith
    rw [one_pow, mul_one, smul_pow, ← pow_mul, mat_mul_natCast, smul_smul]
    refine ⟨((Nat.choose c j : ℤ) * (p : ℤ) ^ (s * j - 2 * s)) • B ^ j, ?_⟩
    rw [smul_smul, mul_left_comm, ← pow_add, show 2 * s + (s * j - 2 * s) = s * j by omega]
  choose D hD using fun j (hj : j ∈ Finset.Ico 2 (c + 1)) ↦ htail j hj
  set Dsum : Matrix (Fin 2) (Fin 2) ℤ := ∑ j ∈ Finset.Ico 2 (c + 1),
    if hj : j ∈ Finset.Ico 2 (c + 1) then D j hj else 0
  have hsum_eq :
      ∑ j ∈ Finset.Ico 2 (c + 1),
        ((p : ℤ) ^ s • B) ^ j * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (c - j) *
          (Nat.choose c j : ℕ) = (p : ℤ) ^ (2 * s) • Dsum := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    change _ = (p : ℤ) ^ (2 * s) • (if hj : j ∈ Finset.Ico 2 (c + 1) then D j hj else 0)
    split_ifs
    exact hD j hj
  rw [hsum_eq]
  refine ⟨Dsum, ?_⟩
  rw [add_assoc, smul_add]; congr 2; rw [smul_smul, ← pow_add, two_mul]

private lemma mat_one_add_pow_mul_prime_pow {p s t c e : ℕ} (hp : p.Prime) (hs : 1 ≤ s)
    (hps : p ≠ 2 ∨ 2 ≤ s) (hc : ¬ p ∣ c) {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hB : ∃ i j, ¬ (p : ℤ) ∣ B i j) :
    (∀ i j, (p : ℤ) ^ e ∣ ((1 + (p : ℤ) ^ s • B) ^ (c * p ^ t) - 1) i j) ↔ e ≤ s + t := by
  have hpow_t : ∀ k : ℕ, ∃ B_k : Matrix (Fin 2) (Fin 2) ℤ,
      (1 + (p : ℤ) ^ s • B) ^ (p ^ k) = 1 + (p : ℤ) ^ (s + k) • B_k ∧
        ∀ i j, (B_k i j : ZMod p) = (B i j : ZMod p) := by
    intro k
    induction k with
    | zero => exact ⟨B, by simp, fun _ _ ↦ rfl⟩
    | succ k ih =>
      obtain ⟨Bk, hBk, hBmod⟩ := ih
      obtain ⟨Bnext, hBnext, hBnext_mod⟩ :=
        mat_one_add_pow_prime (s := s + k) hp (by omega) (hps.imp id fun h ↦ by omega) Bk
      refine ⟨Bnext, ?_, fun i j ↦ (hBnext_mod i j).trans (hBmod i j)⟩
      rw [pow_succ, pow_mul, hBk, hBnext, show s + (k + 1) = s + k + 1 by omega]
  obtain ⟨Bt, hBt, hBt_mod⟩ := hpow_t t
  obtain ⟨C, hC⟩ := mat_one_add_pow_not_dvd (p := p) (s := s + t) (c := c) Bt
  rw [mul_comm c (p ^ t), pow_mul, hBt, hC, add_sub_cancel_left]
  constructor
  · intro hdvd
    by_contra! hlt
    obtain ⟨i0, j0, hi0j0⟩ := hB
    have hdvd_entry : (p : ℤ) ^ (s + t + 1) ∣
        ((p : ℤ) ^ (s + t) • ((c : ℤ) • Bt + (p : ℤ) ^ (s + t) • C)) i0 j0 :=
      dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) (hdvd i0 j0)
    rw [Matrix.smul_apply, smul_eq_mul, pow_succ] at hdvd_entry
    have hdvd_p : (p : ℤ) ∣ ((c : ℤ) • Bt + (p : ℤ) ^ (s + t) • C) i0 j0 :=
      (mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr hp.ne_zero))).mp hdvd_entry
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      at hdvd_p
    have hp_dvd_cB : (p : ℤ) ∣ (c : ℤ) * Bt i0 j0 :=
      (dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)).mp hdvd_p
    have hp_dvd_B : (p : ℤ) ∣ Bt i0 j0 :=
      ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hp_dvd_cB).resolve_left fun h ↦
        hc (Int.natCast_dvd_natCast.mp h)
    have hmod0 : (Bt i0 j0 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd_B
    rw [hBt_mod] at hmod0
    exact hi0j0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod0)
  · intro hle i j
    rw [Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hle) _

private lemma matrix_zmod_eq_one_iff_dvd {m k : ℕ} (a b : ℤ) :
    abFibMatrix (a : ZMod m) (b : ZMod m) ^ k = 1 ↔
      ∀ i j : Fin 2, (m : ℤ) ∣ (abFibMatrix a b ^ k - 1) i j := by
  have hmap : abFibMatrix (a : ZMod m) (b : ZMod m) ^ k =
      (abFibMatrix a b ^ k).map (Int.castRingHom (ZMod m)) := by
    rw [Matrix.map_pow (f := Int.castRingHom (ZMod m)), map_abFibMatrix]; rfl
  rw [hmap]
  constructor
  · intro h i j
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod m) ↦ M i j) h
    simp only [Matrix.map_apply, Int.coe_castRingHom] at hij
    have hone : ((1 : Matrix (Fin 2) (Fin 2) (ZMod m)) i j) =
        (((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod m) := by
      fin_cases i <;> fin_cases j <;> simp
    rw [hone, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at hij
    simpa [Matrix.sub_apply] using hij
  · intro h
    ext i j
    have hij := h i j
    rw [Matrix.sub_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero] at hij
    have hone : ((1 : Matrix (Fin 2) (Fin 2) (ZMod m)) i j) =
        (((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod m) := by
      fin_cases i <;> fin_cases j <;> simp
    simpa [Matrix.map_apply, Int.coe_castRingHom, hone] using hij

/-- Step dichotomy for prime-power Pisano periods: for any prime `p` with
`Nat.Coprime b.natAbs p` and `1 ≤ e`,
`pisanoPeriod a b (p ^ (e + 1)) = p * pisanoPeriod a b (p ^ e) ∨
pisanoPeriod a b (p ^ (e + 1)) = pisanoPeriod a b (p ^ e)`. -/
theorem pisanoPeriod_prime_pow_succ_cases {a b : ℤ} {p e : ℕ} (hp : p.Prime)
    (hb : Nat.Coprime b.natAbs p) (he : 1 ≤ e) :
    pisanoPeriod a b (p ^ (e + 1)) = p * pisanoPeriod a b (p ^ e) ∨
      pisanoPeriod a b (p ^ (e + 1)) = pisanoPeriod a b (p ^ e) := by
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.pos
  have hpe1_pos : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
  have hb_pe : Nat.Coprime b.natAbs (p ^ e) := hb.pow_right e
  have hb_pe1 : Nat.Coprime b.natAbs (p ^ (e + 1)) := hb.pow_right (e + 1)
  have hdvd1 := pisanoPeriod_dvd_of_dvd (a := a) hpe_pos (Nat.pow_dvd_pow p (Nat.le_succ e)) hb_pe1
  set π := pisanoPeriod a b (p ^ e)
  have hπ_pos : 1 ≤ π := pisanoPeriod_pos hpe_pos hb_pe
  have hdvd_mat := (matrix_zmod_eq_one_iff_dvd (m := p ^ e) (k := π) a b).mp
    (abFibMatrix_pow_pisanoPeriod a b (p ^ e))
  have hex_mat : ∃ A : Matrix (Fin 2) (Fin 2) ℤ, abFibMatrix a b ^ π = 1 + (p : ℤ) ^ e • A := by
    have hent : ∀ i j : Fin 2, ∃ c : ℤ, (abFibMatrix a b ^ π - 1) i j = (p : ℤ) ^ e * c := fun i j ↦
      by exact_mod_cast hdvd_mat i j
    choose A hA using hent
    refine ⟨Matrix.of A, ?_⟩
    ext i j
    have hij := hA i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul] at hij ⊢
    omega
  obtain ⟨A, hA⟩ := hex_mat
  have hdvd_next : ∀ i j : Fin 2,
      ((p ^ (e + 1) : ℕ) : ℤ) ∣ (abFibMatrix a b ^ (p * π) - 1) i j := by
    rw [mul_comm, pow_mul, hA]
    rcases eq_or_ne p 2 with rfl | hp2
    · rcases (by omega : e = 1 ∨ 2 ≤ e) with rfl | he2
      · have hsq : (1 + ((2 : ℕ) : ℤ) ^ 1 • A) ^ 2 = 1 + (4 : ℤ) • (A + A ^ 2) := by
          have h2 : ((2 : ℕ) : ℤ) ^ 1 = 2 := by norm_num
          rw [h2, sq, add_mul, mul_add, mul_add]
          simp only [one_mul, mul_one]
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq 2, ← sq A, smul_add,
            show (4 : ℤ) = 2 + 2 by norm_num, add_smul, show (2 : ℤ) ^ 2 = 2 + 2 by norm_num,
            add_smul]
          abel
        rw [hsq, add_sub_cancel_left]
        intro i j
        simp only [Matrix.smul_apply, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        exact dvd_mul_right _ _
      · obtain ⟨B', hB', _⟩ := mat_one_add_pow_prime Nat.prime_two he (Or.inr he2) A
        rw [hB', add_sub_cancel_left]
        intro i j
        simp only [Matrix.smul_apply, smul_eq_mul, Nat.cast_pow]
        exact dvd_mul_right _ _
    · obtain ⟨B', hB', _⟩ := mat_one_add_pow_prime hp he (Or.inl hp2) A
      rw [hB', add_sub_cancel_left]
      intro i j
      simp only [Matrix.smul_apply, smul_eq_mul, Nat.cast_pow]
      exact dvd_mul_right _ _
  have hdvd2 : pisanoPeriod a b (p ^ (e + 1)) ∣ p * π := by
    rw [← abFibMatrix_pow_eq_one_iff hpe1_pos hb_pe1, matrix_zmod_eq_one_iff_dvd]
    exact hdvd_next
  exact dvd_of_dvd_prime_mul hp hπ_pos hdvd1 hdvd2

/-- Prime-power scaling formula for `pisanoPeriod`: for any prime `p` with
`Nat.Coprime b.natAbs p` and `1 ≤ e`, `pisanoPeriod a b (p ^ e) = p ^ c * pisanoPeriod a b p`
for some `c ≤ e - 1`. -/
theorem pisanoPeriod_prime_pow_eq_pow_mul {a b : ℤ} {p e : ℕ} (hp : p.Prime)
    (hb : Nat.Coprime b.natAbs p) (he : 1 ≤ e) :
    ∃ c : ℕ, c ≤ e - 1 ∧ pisanoPeriod a b (p ^ e) = p ^ c * pisanoPeriod a b p := by
  induction e, he using Nat.le_induction with
  | base => exact ⟨0, by omega, by simp⟩
  | succ e he ih =>
    obtain ⟨c, hc_le, hc_eq⟩ := ih
    rcases pisanoPeriod_prime_pow_succ_cases (a := a) hp hb he with hmul | heq
    · exact ⟨c + 1, by omega, by rw [hmul, hc_eq, ← mul_assoc, pow_succ']⟩
    · exact ⟨c, by omega, heq.trans hc_eq⟩

/-- Step dichotomy for prime-power ranks of appearance: for any prime `p` with
`Nat.Coprime b.natAbs p` and `1 ≤ e`,
`pisanoRank a b (p ^ (e + 1)) = p * pisanoRank a b (p ^ e) ∨
pisanoRank a b (p ^ (e + 1)) = pisanoRank a b (p ^ e)`. -/
theorem pisanoRank_prime_pow_succ_cases {a b : ℤ} {p e : ℕ} (hp : p.Prime)
    (hb : Nat.Coprime b.natAbs p) (he : 1 ≤ e) :
    pisanoRank a b (p ^ (e + 1)) = p * pisanoRank a b (p ^ e) ∨
      pisanoRank a b (p ^ (e + 1)) = pisanoRank a b (p ^ e) := by
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.pos
  have hpe1_pos : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
  have hb_pe : Nat.Coprime b.natAbs (p ^ e) := hb.pow_right e
  have hb_pe1 : Nat.Coprime b.natAbs (p ^ (e + 1)) := hb.pow_right (e + 1)
  have hdvd1 := pisanoRank_dvd_of_dvd (a := a) hpe_pos (Nat.pow_dvd_pow p (Nat.le_succ e)) hb_pe1
  set α := pisanoRank a b (p ^ e)
  have hα_pos : 1 ≤ α := pisanoRank_pos hpe_pos hb_pe
  have hpe_dvd_u : (p : ℤ) ^ e ∣ horadam (0 : ℤ) 1 a b α := by
    simpa using (dvd_horadam_iff_pisanoRank_dvd hpe_pos hb_pe α).mpr dvd_rfl
  have heq := horadam_mul_eq_sum_choose a b hα_pos hp.pos
  have hdvd_p_u : (p : ℤ) ^ (e + 1) ∣ (p : ℤ) * horadam (0 : ℤ) 1 a b (α + 1) ^ (p - 1) *
      horadam (0 : ℤ) 1 a b α := by
    rw [mul_assoc, mul_comm (horadam (0 : ℤ) 1 a b (α + 1) ^ (p - 1)), ← mul_assoc]
    exact dvd_mul_of_dvd_left (by rw [pow_succ']; exact mul_dvd_mul_left (p : ℤ) hpe_dvd_u) _
  have hdvd_tail : (p : ℤ) ^ (e + 1) ∣
      ∑ j ∈ Finset.Ico 2 (p + 1),
        (Nat.choose p j : ℤ) * horadam (0 : ℤ) 1 a b (α + 1) ^ (p - j) *
          horadam (0 : ℤ) 1 a b α ^ j * (lteJ a b ^ j) 1 0 := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hj_mem := Finset.mem_Ico.mp hj
    have hpow_j : (p : ℤ) ^ (e * j) ∣ horadam (0 : ℤ) 1 a b α ^ j := by
      rw [pow_mul (p : ℤ) e j]; exact pow_dvd_pow_of_dvd hpe_dvd_u j
    by_cases hjp : j = p
    · subst j
      have hexp : e + 1 ≤ e * p := by have hp2 : 2 ≤ p := hp.two_le; nlinarith
      have hdvd_pow := dvd_trans (pow_dvd_pow (p : ℤ) hexp) hpow_j
      rw [show (Nat.choose p p : ℤ) * horadam (0 : ℤ) 1 a b (α + 1) ^ (p - p) *
          horadam (0 : ℤ) 1 a b α ^ p * (lteJ a b ^ p) 1 0 =
          horadam (0 : ℤ) 1 a b α ^ p * ((Nat.choose p p : ℤ) *
            horadam (0 : ℤ) 1 a b (α + 1) ^ (p - p) * (lteJ a b ^ p) 1 0) by ring]
      exact dvd_mul_of_dvd_left hdvd_pow _
    · have hpdvd : p ∣ Nat.choose p j := hp.dvd_choose_self (by omega) (by omega)
      have hpow_e1 :
          (p : ℤ) ^ (e + 1) ∣ (Nat.choose p j : ℤ) * horadam (0 : ℤ) 1 a b α ^ j := by
        have hp_int : (p : ℤ) ∣ (Nat.choose p j : ℤ) := by exact_mod_cast hpdvd
        have hpe_le := dvd_trans (pow_dvd_pow (p : ℤ) (by nlinarith [hj_mem.1] : e ≤ e * j))
          hpow_j
        rw [pow_succ']
        exact mul_dvd_mul hp_int hpe_le
      rw [show (Nat.choose p j : ℤ) * horadam (0 : ℤ) 1 a b (α + 1) ^ (p - j) *
          horadam (0 : ℤ) 1 a b α ^ j * (lteJ a b ^ j) 1 0 =
          ((Nat.choose p j : ℤ) * horadam (0 : ℤ) 1 a b α ^ j) *
            (horadam (0 : ℤ) 1 a b (α + 1) ^ (p - j) * (lteJ a b ^ j) 1 0) by ring]
      exact dvd_mul_of_dvd_left hpow_e1 _
  have hdvd_next : ((p ^ (e + 1) : ℕ) : ℤ) ∣ horadam (0 : ℤ) 1 a b (p * α) := by
    rw [Nat.cast_pow, heq]; exact dvd_add hdvd_p_u hdvd_tail
  have hdvd2 := (dvd_horadam_iff_pisanoRank_dvd hpe1_pos hb_pe1 _).mp hdvd_next
  exact dvd_of_dvd_prime_mul hp hα_pos hdvd1 hdvd2

/-- Prime-power scaling formula for `pisanoRank`: for any prime `p` with
`Nat.Coprime b.natAbs p` and `1 ≤ e`, `pisanoRank a b (p ^ e) = p ^ c * pisanoRank a b p`
for some `c ≤ e - 1`. -/
theorem pisanoRank_prime_pow_eq_pow_mul {a b : ℤ} {p e : ℕ} (hp : p.Prime)
    (hb : Nat.Coprime b.natAbs p) (he : 1 ≤ e) :
    ∃ c : ℕ, c ≤ e - 1 ∧ pisanoRank a b (p ^ e) = p ^ c * pisanoRank a b p := by
  induction e, he using Nat.le_induction with
  | base => exact ⟨0, by omega, by simp⟩
  | succ e he ih =>
    obtain ⟨c, hc_le, hc_eq⟩ := ih
    rcases pisanoRank_prime_pow_succ_cases (a := a) hp hb he with hmul | heq
    · exact ⟨c + 1, by omega, by rw [hmul, hc_eq, ← mul_assoc, pow_succ']⟩
    · exact ⟨c, by omega, heq.trans hc_eq⟩

private lemma pisanoPeriod_prime_pow_eq_of_matrix_lift {a b : ℤ} {p s₀ e : ℕ}
    (hp : p.Prime) (hb : Nat.Coprime b.natAbs p) (hs₀ : 1 ≤ s₀) (hps : p ≠ 2 ∨ 2 ≤ s₀)
    (he : s₀ ≤ e)
    (hdvd : ∀ i j : Fin 2, (p : ℤ) ^ s₀ ∣ (abFibMatrix a b ^ pisanoPeriod a b (p ^ s₀) - 1) i j)
    (hndvd : ∃ i j : Fin 2,
      ¬ (p : ℤ) ^ (s₀ + 1) ∣ (abFibMatrix a b ^ pisanoPeriod a b (p ^ s₀) - 1) i j) :
    pisanoPeriod a b (p ^ e) = p ^ (e - s₀) * pisanoPeriod a b (p ^ s₀) := by
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.pos
  have hps_pos : 1 ≤ p ^ s₀ := Nat.one_le_pow _ _ hp.pos
  have hb_pe : Nat.Coprime b.natAbs (p ^ e) := hb.pow_right e
  set π₀ := pisanoPeriod a b (p ^ s₀)
  have hent : ∃ B : Matrix (Fin 2) (Fin 2) ℤ, abFibMatrix a b ^ π₀ = 1 + (p : ℤ) ^ s₀ • B := by
    have hex : ∀ i j, ∃ c : ℤ, (abFibMatrix a b ^ π₀ - 1) i j = (p : ℤ) ^ s₀ * c := hdvd
    choose B hB using hex
    refine ⟨Matrix.of B, ?_⟩
    ext i j
    have hij := hB i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul] at hij ⊢
    omega
  obtain ⟨B, hB⟩ := hent
  have hB_ndvd : ∃ i j : Fin 2, ¬ (p : ℤ) ∣ B i j := by
    obtain ⟨i0, j0, hi0j0⟩ := hndvd
    refine ⟨i0, j0, fun h ↦ hi0j0 ?_⟩
    have hpow : (abFibMatrix a b ^ π₀ - 1) i0 j0 = (p : ℤ) ^ s₀ * B i0 j0 := by
      rw [hB, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]
    rw [hpow, pow_succ]
    exact mul_dvd_mul_left _ h
  have hπ₀_dvd := pisanoPeriod_dvd_of_dvd (a := a) hps_pos (Nat.pow_dvd_pow p he) hb_pe
  obtain ⟨q, hq_eq⟩ := hπ₀_dvd
  have hq_pos : 1 ≤ q := by
    have hpos := pisanoPeriod_pos (a := a) hpe_pos hb_pe
    rcases Nat.eq_zero_or_pos q with rfl | hqp
    · rw [mul_zero] at hq_eq; omega
    · exact hqp
  obtain ⟨t, c, hp_ndvd_c, hq_decomp⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.ne_of_gt hq_pos) p hp.ne_one
  have hiff : ∀ k_e : ℕ,
      ((∀ i j, (p : ℤ) ^ k_e ∣ (abFibMatrix a b ^ (p ^ t * c * π₀) - 1) i j) ↔ k_e ≤ s₀ + t) := by
    intro k_e
    rw [show p ^ t * c * π₀ = π₀ * (c * p ^ t) by ring, pow_mul, hB]
    exact mat_one_add_pow_mul_prime_pow hp hs₀ hps hp_ndvd_c hB_ndvd
  have hpe_dvd_π : ∀ i j, (p : ℤ) ^ e ∣ (abFibMatrix a b ^ pisanoPeriod a b (p ^ e) - 1) i j := by
    have h := (matrix_zmod_eq_one_iff_dvd (m := p ^ e) (k := pisanoPeriod a b (p ^ e)) a b).mp
      (abFibMatrix_pow_pisanoPeriod a b (p ^ e))
    simpa [Nat.cast_pow] using h
  rw [hq_eq, hq_decomp, show π₀ * (p ^ t * c) = p ^ t * c * π₀ by ring] at hpe_dvd_π
  have he_le : e ≤ s₀ + t := (hiff e).mp hpe_dvd_π
  have het : e - s₀ ≤ t := by omega
  have hcand_eq : abFibMatrix (a : ZMod (p ^ e)) (b : ZMod (p ^ e)) ^ (p ^ (e - s₀) * π₀) = 1 := by
    rw [matrix_zmod_eq_one_iff_dvd]
    have h1 := (mat_one_add_pow_mul_prime_pow (c := 1) (t := e - s₀) (e := e)
      hp hs₀ hps (fun h ↦ hp.not_dvd_one h) hB_ndvd).mpr (by omega)
    rw [one_mul] at h1
    rw [mul_comm (p ^ (e - s₀)) π₀, pow_mul, hB]
    simpa [Nat.cast_pow] using h1
  have hπ_dvd_cand := (abFibMatrix_pow_eq_one_iff hpe_pos hb_pe _).mp hcand_eq
  have hcand_dvd_π : p ^ (e - s₀) * π₀ ∣ pisanoPeriod a b (p ^ e) := by
    rw [hq_eq, hq_decomp, show π₀ * (p ^ t * c) = p ^ t * π₀ * c by ring]
    exact dvd_trans (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p het) π₀) (dvd_mul_right _ c)
  exact Nat.dvd_antisymm hπ_dvd_cand hcand_dvd_π

/-- Odd-prime power period lifting under `M ^ π_p ≠ 1`: if `e₀ ≥ 1` is the exact `p`-adic
valuation of `abFibMatrix a b ^ pisanoPeriod a b p - 1`, then
`pisanoPeriod a b (p ^ e) = p ^ (e - e₀) * pisanoPeriod a b p` for all `e ≥ 1`. -/
theorem pisanoPeriod_odd_prime_pow_eq {a b : ℤ} {p e₀ e : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hb : Nat.Coprime b.natAbs p) (he₀ : 1 ≤ e₀)
    (hdvd : ∀ i j : Fin 2, (p : ℤ) ^ e₀ ∣ (abFibMatrix a b ^ pisanoPeriod a b p - 1) i j)
    (hndvd : ∃ i j : Fin 2,
      ¬ (p : ℤ) ^ (e₀ + 1) ∣ (abFibMatrix a b ^ pisanoPeriod a b p - 1) i j)
    (he : 1 ≤ e) :
    pisanoPeriod a b (p ^ e) = p ^ (e - e₀) * pisanoPeriod a b p := by
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.pos
  have hb_pe : Nat.Coprime b.natAbs (p ^ e) := hb.pow_right e
  by_cases hle : e ≤ e₀
  · rw [show e - e₀ = 0 by omega, pow_zero, one_mul]
    refine Nat.dvd_antisymm ?_
      (pisanoPeriod_dvd_of_dvd hp.one_lt.le (dvd_pow_self p (by omega)) hb_pe)
    rw [← abFibMatrix_pow_eq_one_iff hpe_pos hb_pe, matrix_zmod_eq_one_iff_dvd]
    intro i j
    simpa [Nat.cast_pow] using dvd_trans (pow_dvd_pow (p : ℤ) hle) (hdvd i j)
  · have hpi_e0 : pisanoPeriod a b (p ^ e₀) = pisanoPeriod a b p := by
      have hpe0_pos : 1 ≤ p ^ e₀ := Nat.one_le_pow _ _ hp.pos
      have hb_pe0 : Nat.Coprime b.natAbs (p ^ e₀) := hb.pow_right e₀
      refine Nat.dvd_antisymm ?_
        (pisanoPeriod_dvd_of_dvd hp.one_lt.le (dvd_pow_self p (by omega)) hb_pe0)
      rw [← abFibMatrix_pow_eq_one_iff hpe0_pos hb_pe0, matrix_zmod_eq_one_iff_dvd]
      simpa [Nat.cast_pow] using hdvd
    have hlift := pisanoPeriod_prime_pow_eq_of_matrix_lift (a := a) (b := b) hp hb he₀
      (Or.inl hp2) (by omega : e₀ ≤ e) (hpi_e0.symm ▸ hdvd) (hpi_e0.symm ▸ hndvd)
    rwa [hpi_e0] at hlift

/-- Dichotomy for `pisanoPeriod a b 4` when `Nat.Coprime b.natAbs 2`. -/
theorem pisanoPeriod_four_cases {a b : ℤ} (hb : Nat.Coprime b.natAbs 2) :
    (pisanoPeriod a b 4 = pisanoPeriod a b 2 ∨ pisanoPeriod a b 4 = 2 * pisanoPeriod a b 2) ∧
      (pisanoPeriod a b 4 = pisanoPeriod a b 2 ↔
        ∀ i j : Fin 2, (4 : ℤ) ∣ (abFibMatrix a b ^ pisanoPeriod a b 2 - 1) i j) := by
  have hstep := pisanoPeriod_prime_pow_succ_cases (a := a) (b := b) Nat.prime_two hb (e := 1) le_rfl
  norm_num at hstep
  refine ⟨or_comm.mp hstep, ?_⟩
  constructor
  · intro heq
    have h4 := (matrix_zmod_eq_one_iff_dvd (m := 4) (k := pisanoPeriod a b 4) a b).mp
      (abFibMatrix_pow_pisanoPeriod a b 4)
    simpa [heq] using h4
  · intro h4
    refine Nat.dvd_antisymm ?_ (pisanoPeriod_dvd_of_dvd (by decide) (by decide) (hb.pow_right 2))
    rw [← abFibMatrix_pow_eq_one_iff (by decide : 1 ≤ 4) (hb.pow_right 2),
      matrix_zmod_eq_one_iff_dvd]
    simpa using h4

/-- Dyadic period lifting under `M ^ π_4 ≠ 1`: if `e₁ ≥ 2` is the exact `2`-adic valuation of
`abFibMatrix a b ^ pisanoPeriod a b 4 - 1`, then
`pisanoPeriod a b (2 ^ e) = 2 ^ (e - e₁) * pisanoPeriod a b 4` for all `e ≥ 2`. -/
theorem pisanoPeriod_two_pow_eq {a b : ℤ} {e₁ e : ℕ} (hb : Nat.Coprime b.natAbs 2)
    (he₁ : 2 ≤ e₁)
    (hdvd : ∀ i j : Fin 2, (2 : ℤ) ^ e₁ ∣ (abFibMatrix a b ^ pisanoPeriod a b 4 - 1) i j)
    (hndvd : ∃ i j : Fin 2,
      ¬ (2 : ℤ) ^ (e₁ + 1) ∣ (abFibMatrix a b ^ pisanoPeriod a b 4 - 1) i j)
    (he : 2 ≤ e) :
    pisanoPeriod a b (2 ^ e) = 2 ^ (e - e₁) * pisanoPeriod a b 4 := by
  have h2e_pos : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
  have hb_2e : Nat.Coprime b.natAbs (2 ^ e) := hb.pow_right e
  have h4_eq : (2 : ℕ) ^ 2 = 4 := by decide
  by_cases hle : e ≤ e₁
  · rw [show e - e₁ = 0 by omega, pow_zero, one_mul]
    have h4_dvd_2e : 4 ∣ 2 ^ e := h4_eq ▸ Nat.pow_dvd_pow 2 he
    refine Nat.dvd_antisymm ?_ (pisanoPeriod_dvd_of_dvd (by decide) h4_dvd_2e hb_2e)
    rw [← abFibMatrix_pow_eq_one_iff h2e_pos hb_2e, matrix_zmod_eq_one_iff_dvd]
    intro i j
    simpa [Nat.cast_pow] using dvd_trans (pow_dvd_pow (2 : ℤ) hle) (hdvd i j)
  · have hpi_e1 : pisanoPeriod a b (2 ^ e₁) = pisanoPeriod a b 4 := by
      have h2e1_pos : 1 ≤ 2 ^ e₁ := Nat.one_le_pow _ _ (by decide)
      have hb_2e1 : Nat.Coprime b.natAbs (2 ^ e₁) := hb.pow_right e₁
      have h4_dvd_2e1 : 4 ∣ 2 ^ e₁ := h4_eq ▸ Nat.pow_dvd_pow 2 he₁
      refine Nat.dvd_antisymm ?_ (pisanoPeriod_dvd_of_dvd (by decide) h4_dvd_2e1 hb_2e1)
      rw [← abFibMatrix_pow_eq_one_iff h2e1_pos hb_2e1, matrix_zmod_eq_one_iff_dvd]
      simpa [Nat.cast_pow] using hdvd
    have hlift := pisanoPeriod_prime_pow_eq_of_matrix_lift (a := a) (b := b) Nat.prime_two hb
      (by omega : 1 ≤ e₁) (Or.inr he₁) (by omega : e₁ ≤ e)
      (hpi_e1.symm ▸ hdvd) (hpi_e1.symm ▸ hndvd)
    rwa [hpi_e1] at hlift

private lemma isGreatest_Icc_filter_two_pow {e : ℕ} (he : 2 ≤ e) (f : ℕ → ℕ) :
    let S : Finset ℕ := (Finset.Icc 2 e).filter fun s ↦ f (2 ^ s) = f 4
    have h2S : 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, he⟩, by norm_num⟩
    let e' := S.max' ⟨2, h2S⟩
    2 ≤ e' ∧ e' ≤ e ∧ f (2 ^ e') = f 4 ∧
      IsGreatest {s : ℕ | 2 ≤ s ∧ s ≤ e ∧ f (2 ^ s) = f 4} e' ∧
      (e' < e → f (2 ^ (e' + 1)) ≠ f (2 ^ e')) := by
  classical
  intro S h2S e'
  have he'F := Finset.mem_filter.mp (Finset.max'_mem S ⟨2, h2S⟩)
  have he'I := Finset.mem_Icc.mp he'F.1
  have hgreatest : IsGreatest {s : ℕ | 2 ≤ s ∧ s ≤ e ∧ f (2 ^ s) = f 4} e' :=
    ⟨⟨he'I.1, he'I.2, he'F.2⟩, fun s hs ↦
      Finset.le_max' S s (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs.1, hs.2.1⟩, hs.2.2⟩)⟩
  refine ⟨he'I.1, he'I.2, he'F.2, hgreatest, fun hlt hsame ↦ ?_⟩
  have hs_mem : e' + 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hsame.trans he'F.2⟩
  have hle := Finset.le_max' S (e' + 1) hs_mem
  omega

/-- **Renault's dyadic period formula.** For any `a, b : ℤ` with `Nat.Coprime b.natAbs 2` and
`2 ≤ e`, letting `e'` be greatest in `[2, e]` such that
`pisanoPeriod a b (2 ^ e') = pisanoPeriod a b 4`, we have
`pisanoPeriod a b (2 ^ e) = 2 ^ (e - e') * pisanoPeriod a b 4`. -/
theorem pisanoPeriod_two_pow_eq_max {a b : ℤ} {e : ℕ} (hb : Nat.Coprime b.natAbs 2)
    (he : 2 ≤ e) :
    ∃ e' : ℕ,
      IsGreatest {s : ℕ | 2 ≤ s ∧ s ≤ e ∧ pisanoPeriod a b (2 ^ s) = pisanoPeriod a b 4} e' ∧
        pisanoPeriod a b (2 ^ e) = 2 ^ (e - e') * pisanoPeriod a b 4 := by
  obtain ⟨he'2, he'e_le, he'eq, hgreatest, hnext⟩ :=
    isGreatest_Icc_filter_two_pow he (pisanoPeriod a b)
  refine ⟨_, hgreatest, ?_⟩
  rcases eq_or_lt_of_le he'e_le with he'e | he'_lt
  · rw [he'e, Nat.sub_self, pow_zero, one_mul, ← he'e, he'eq]
  · have hneq_next := hnext he'_lt
    set e' := ((Finset.Icc 2 e).filter fun s ↦ pisanoPeriod a b (2 ^ s) = pisanoPeriod a b 4).max'
      ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, he⟩, by norm_num⟩⟩
    have h2e'_pos : 1 ≤ 2 ^ e' := Nat.one_le_pow _ _ (by decide)
    have h2e1_pos : 1 ≤ 2 ^ (e' + 1) := Nat.one_le_pow _ _ (by decide)
    have hb_2e1 : Nat.Coprime b.natAbs (2 ^ (e' + 1)) := hb.pow_right (e' + 1)
    have hdvd_e' : ∀ i j : Fin 2,
        (2 : ℤ) ^ e' ∣ (abFibMatrix a b ^ pisanoPeriod a b (2 ^ e') - 1) i j := by
      have h := (matrix_zmod_eq_one_iff_dvd (m := 2 ^ e')
        (k := pisanoPeriod a b (2 ^ e')) a b).mp (abFibMatrix_pow_pisanoPeriod a b (2 ^ e'))
      simpa [Nat.cast_pow] using h
    have hndvd_e' : ∃ i j : Fin 2,
        ¬ (2 : ℤ) ^ (e' + 1) ∣ (abFibMatrix a b ^ pisanoPeriod a b (2 ^ e') - 1) i j := by
      by_contra! hdvd_all
      have heq_mat :
          abFibMatrix (a : ZMod (2 ^ (e' + 1))) (b : ZMod (2 ^ (e' + 1))) ^
            pisanoPeriod a b (2 ^ e') = 1 := by
        rw [matrix_zmod_eq_one_iff_dvd]
        simpa [Nat.cast_pow] using hdvd_all
      have hdvd_a := (abFibMatrix_pow_eq_one_iff h2e1_pos hb_2e1 _).mp heq_mat
      have hdvd_b := pisanoPeriod_dvd_of_dvd (a := a) h2e'_pos
        (Nat.pow_dvd_pow 2 (Nat.le_succ e')) hb_2e1
      exact hneq_next (Nat.dvd_antisymm hdvd_a hdvd_b)
    have hlift := pisanoPeriod_prime_pow_eq_of_matrix_lift (a := a) (b := b) Nat.prime_two hb
      (by omega : 1 ≤ e') (Or.inr he'2) (by omega : e' ≤ e) hdvd_e' hndvd_e'
    rwa [he'eq] at hlift

/-- **Renault's dyadic rank formula.** For any `a, b : ℤ` with `Nat.Coprime b.natAbs 2` and
`2 ≤ e`, letting `e'` be greatest in `[2, e]` such that
`pisanoRank a b (2 ^ e') = pisanoRank a b 4`, we have
`pisanoRank a b (2 ^ e) = 2 ^ (e - e') * pisanoRank a b 4`. -/
theorem pisanoRank_two_pow_eq_max {a b : ℤ} {e : ℕ} (hb : Nat.Coprime b.natAbs 2)
    (he : 2 ≤ e) :
    ∃ e' : ℕ, IsGreatest {s : ℕ | 2 ≤ s ∧ s ≤ e ∧ pisanoRank a b (2 ^ s) = pisanoRank a b 4} e' ∧
      pisanoRank a b (2 ^ e) = 2 ^ (e - e') * pisanoRank a b 4 := by
  obtain ⟨he'2, he'e_le, he'eq, hgreatest, hnext⟩ :=
    isGreatest_Icc_filter_two_pow he (pisanoRank a b)
  refine ⟨_, hgreatest, ?_⟩
  rcases eq_or_lt_of_le he'e_le with he'e | he'_lt
  · rw [he'e, Nat.sub_self, pow_zero, one_mul, ← he'e, he'eq]
  · have hneq_next := hnext he'_lt
    set e' := ((Finset.Icc 2 e).filter fun s ↦ pisanoRank a b (2 ^ s) = pisanoRank a b 4).max'
      ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, he⟩, by norm_num⟩⟩
    have h2e'_pos : 1 ≤ 2 ^ e' := Nat.one_le_pow _ _ (by decide)
    have hb_2e' : Nat.Coprime b.natAbs (2 ^ e') := hb.pow_right e'
    have h2e_pos : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
    have hb_2e : Nat.Coprime b.natAbs (2 ^ e) := hb.pow_right e
    set α₀ := pisanoRank a b (2 ^ e')
    set u := horadam (0 : ℤ) 1 a b α₀
    have hα₀_pos : 1 ≤ α₀ := pisanoRank_pos h2e'_pos hb_2e'
    have h2e'_dvd : ((2 : ℕ) : ℤ) ^ e' ∣ u := by
      simpa [Nat.cast_pow] using (dvd_horadam_iff_pisanoRank_dvd h2e'_pos hb_2e' α₀).mpr dvd_rfl
    have h2e1_ndvd : ¬ ((2 : ℕ) : ℤ) ^ (e' + 1) ∣ u := by
      intro hdvd
      have h2e1_pos : 1 ≤ 2 ^ (e' + 1) := Nat.one_le_pow _ _ (by decide)
      have hr_dvd := (dvd_horadam_iff_pisanoRank_dvd h2e1_pos (hb.pow_right (e' + 1)) α₀).mp
        (by simpa [Nat.cast_pow] using hdvd)
      have hr_dvd2 := pisanoRank_dvd_of_dvd (a := a) h2e'_pos
        (Nat.pow_dvd_pow 2 (Nat.le_succ e')) (hb.pow_right (e' + 1))
      exact hneq_next (Nat.dvd_antisymm hr_dvd hr_dvd2)
    have hu_ne : u ≠ 0 := by intro h0; rw [h0] at h2e1_ndvd; exact h2e1_ndvd (dvd_zero _)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hval_u : padicValInt 2 u = e' := by
      have hge := ((padicValInt_dvd_iff e' u).mp h2e'_dvd).resolve_left hu_ne
      have hlt : ¬ e' + 1 ≤ padicValInt 2 u := fun h ↦
        h2e1_ndvd ((padicValInt_dvd_iff (e' + 1) u).mpr (Or.inr h))
      omega
    have h2u : (2 : ℤ) ∣ u := dvd_trans (dvd_pow_self (2 : ℤ) (by omega)) h2e'_dvd
    have hndvd_w : ¬ (2 : ℤ) ∣ horadam (0 : ℤ) 1 a b (α₀ + 1) := by
      intro hw
      have h2_dvd_2e' : 2 ∣ 2 ^ e' := dvd_pow_self 2 (by omega)
      have hw2 : ((horadam (0 : ℤ) 1 a b (α₀ + 1) : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hw
      have hu_res := isUnit_pisanoResidue (a := a) (b := b) h2e'_pos hb_2e'
      have hu2 : IsUnit ((horadam (0 : ℤ) 1 a b (α₀ + 1) : ℤ) : ZMod 2) := by
        have hcast : ZMod.castHom h2_dvd_2e' (ZMod 2) (pisanoResidue a b (2 ^ e')) =
            ((horadam (0 : ℤ) 1 a b (α₀ + 1) : ℤ) : ZMod 2) := by
          rw [pisanoResidue_def, ← intCast_horadam_eq, map_intCast]
        rw [← hcast]
        exact (ZMod.castHom h2_dvd_2e' (ZMod 2)).isUnit_map hu_res
      rw [hw2] at hu2
      exact not_isUnit_zero hu2
    have hlte : ∀ m : ℕ, 1 ≤ m →
        horadam (0 : ℤ) 1 a b (m * α₀) ≠ 0 ∧
          padicValInt 2 (horadam (0 : ℤ) 1 a b (m * α₀)) = multiplicity 2 m + e' := by
      intro m hm
      have h := lte_ne_zero_and_valuation_step Nat.prime_two hα₀_pos hm h2u hndvd_w hu_ne
        (Or.inr (by rw [show horadam (0 : ℤ) 1 a b α₀ = u from rfl, hval_u]; omega))
      rwa [show horadam (0 : ℤ) 1 a b α₀ = u from rfl, hval_u] at h
    have hdvd_target : ((2 ^ e : ℕ) : ℤ) ∣ horadam (0 : ℤ) 1 a b (2 ^ (e - e') * α₀) := by
      rw [Nat.cast_pow]
      refine (padicValInt_dvd_iff e _).mpr (Or.inr ?_)
      rw [(hlte (2 ^ (e - e')) (Nat.one_le_pow _ _ (by decide))).2, Nat.multiplicity_prime_pow]
      omega
    have hR_dvd1 := (dvd_horadam_iff_pisanoRank_dvd h2e_pos hb_2e _).mp hdvd_target
    have hα₀_dvd_R := pisanoRank_dvd_of_dvd (a := a) h2e'_pos (Nat.pow_dvd_pow 2 he'e_le) hb_2e
    obtain ⟨m, hm_eq⟩ := hα₀_dvd_R
    have hm_pos : 1 ≤ m := by
      have hpos := pisanoRank_pos (a := a) h2e_pos hb_2e
      rcases Nat.eq_zero_or_pos m with rfl | hmp
      · rw [mul_zero] at hm_eq; omega
      · exact hmp
    have hdvd_R : (2 : ℤ) ^ e ∣ horadam (0 : ℤ) 1 a b (m * α₀) := by
      rw [mul_comm m α₀, ← hm_eq]
      simpa [Nat.cast_pow] using (dvd_horadam_iff_pisanoRank_dvd h2e_pos hb_2e _).mpr dvd_rfl
    have hm_val : e ≤ multiplicity 2 m + e' := by
      have hlt := hlte m hm_pos
      rw [← hlt.2]
      exact ((padicValInt_dvd_iff e _).mp hdvd_R).resolve_left hlt.1
    have h2t_dvd_m : 2 ^ (e - e') ∣ m :=
      dvd_trans (pow_dvd_pow 2 (by omega)) (pow_multiplicity_dvd 2 m)
    have hR_dvd2 : 2 ^ (e - e') * α₀ ∣ pisanoRank a b (2 ^ e) := by
      rw [hm_eq, mul_comm α₀ m]; exact Nat.mul_dvd_mul_right h2t_dvd_m α₀
    rw [Nat.dvd_antisymm hR_dvd1 hR_dvd2, he'eq]

/-- Specialization of Renault's dyadic period formula to `kFib K` for `2 ≤ e`. -/
theorem pisanoPeriod_kFib_two_pow_eq_max (K : ℤ) {e : ℕ} (he : 2 ≤ e) :
    ∃ e' : ℕ,
      IsGreatest {s : ℕ | 2 ≤ s ∧ s ≤ e ∧ pisanoPeriod K 1 (2 ^ s) = pisanoPeriod K 1 4} e' ∧
        pisanoPeriod K 1 (2 ^ e) = 2 ^ (e - e') * pisanoPeriod K 1 4 :=
  pisanoPeriod_two_pow_eq_max (a := K) (b := 1) (by simp) he

/-- Specialization of Renault's dyadic rank formula to `kFib K` for `2 ≤ e`. -/
theorem pisanoRank_kFib_two_pow_eq_max (K : ℤ) {e : ℕ} (he : 2 ≤ e) :
    ∃ e' : ℕ, IsGreatest {s : ℕ | 2 ≤ s ∧ s ≤ e ∧ pisanoRank K 1 (2 ^ s) = pisanoRank K 1 4} e' ∧
      pisanoRank K 1 (2 ^ e) = 2 ^ (e - e') * pisanoRank K 1 4 :=
  pisanoRank_two_pow_eq_max (a := K) (b := 1) (by simp) he

end PrimePowerLifting

/-! ### Odd prime-power order invariance and odd-modulus order classification -/

section OddModulusOrder

private lemma not_prime_dvd_pisanoOrder_kFib {K : ℤ} {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : 1 ≤ m) : ¬ p ∣ pisanoOrder K 1 m := by
  intro hdvd
  rcases pisanoOrder_kFib_mem (K := K) hm with h | h | h <;> rw [h] at hdvd
  · exact hp.not_dvd_one hdvd
  · exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hp.ne_one)
  · rw [show (4 : ℕ) = 2 ^ 2 by norm_num] at hdvd
    exact hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)).resolve_left hp.ne_one)

/-- Invariance of `pisanoOrder K 1` on odd prime powers: for any odd prime `p` (`p ≠ 2`), `1 ≤ e`,
and `K : ℤ`, `pisanoOrder K 1 (p ^ e) = pisanoOrder K 1 p`. -/
theorem pisanoOrder_kFib_odd_prime_pow (K : ℤ) {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 1 ≤ e) :
    pisanoOrder K 1 (p ^ e) = pisanoOrder K 1 p := by
  have hp_pos : 1 ≤ p := hp.one_lt.le
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.pos
  obtain ⟨c₁, _, hc₁⟩ := pisanoPeriod_prime_pow_eq_pow_mul (a := K) (b := 1) hp (by simp) he
  obtain ⟨c₂, _, hc₂⟩ := pisanoRank_prime_pow_eq_pow_mul (a := K) (b := 1) hp (by simp) he
  have hprod_p := pisanoPeriod_eq_pisanoRank_mul_pisanoOrder K 1 p
  have hprod_pe := pisanoPeriod_eq_pisanoRank_mul_pisanoOrder K 1 (p ^ e)
  have hmul : pisanoRank K 1 p * (p ^ c₁ * pisanoOrder K 1 p) =
      pisanoRank K 1 p * (p ^ c₂ * pisanoOrder K 1 (p ^ e)) := by
    calc
      pisanoRank K 1 p * (p ^ c₁ * pisanoOrder K 1 p)
          = p ^ c₁ * (pisanoRank K 1 p * pisanoOrder K 1 p) := by ring
      _ = pisanoPeriod K 1 (p ^ e) := by rw [← hprod_p, hc₁]
      _ = (p ^ c₂ * pisanoRank K 1 p) * pisanoOrder K 1 (p ^ e) := by rw [hprod_pe, hc₂]
      _ = pisanoRank K 1 p * (p ^ c₂ * pisanoOrder K 1 (p ^ e)) := by ring
  have heq := Nat.eq_of_mul_eq_mul_left (pisanoRank_pos hp_pos (by simp)) hmul
  have hfac := congrArg (fun n ↦ n.factorization p) heq
  have hord1_pos : pisanoOrder K 1 p ≠ 0 := (pisanoOrder_pos hp_pos (by simp)).ne'
  have hord2_pos : pisanoOrder K 1 (p ^ e) ≠ 0 := (pisanoOrder_pos hpe_pos (by simp)).ne'
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hord1_pos,
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hord2_pos,
    FunLike.coe_add, FunLike.coe_add, Pi.add_apply, Pi.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same, hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (not_prime_dvd_pisanoOrder_kFib hp hp2 hp_pos),
    Nat.factorization_eq_zero_of_not_dvd (not_prime_dvd_pisanoOrder_kFib hp hp2 hpe_pos),
    add_zero, add_zero] at hfac
  rw [hfac] at heq
  exact (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos c₂) heq).symm

/-- For every `3 ≤ m` and `K : ℤ`, `pisanoOrder K 1 m = 4 ↔ Odd (pisanoRank K 1 m)`. -/
theorem pisanoOrder_kFib_eq_four_iff_odd_rank {K : ℤ} {m : ℕ} (hm : 3 ≤ m) :
    pisanoOrder K 1 m = 4 ↔ Odd (pisanoRank K 1 m) := by
  constructor
  · intro h4
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    rcases pisanoOrder_kFib_of_even_pisanoRank (by omega) hev with h1 | h2 <;> omega
  · exact pisanoOrder_kFib_of_odd_pisanoRank hm

/-- For every `3 ≤ m` and `K : ℤ`,
`pisanoOrder K 1 m = 4 ↔ pisanoRank K 1 m % 4 = 1 ∨ pisanoRank K 1 m % 4 = 3`. -/
theorem pisanoOrder_kFib_eq_four_iff {K : ℤ} {m : ℕ} (hm : 3 ≤ m) :
    pisanoOrder K 1 m = 4 ↔ pisanoRank K 1 m % 4 = 1 ∨ pisanoRank K 1 m % 4 = 3 := by
  rw [pisanoOrder_kFib_eq_four_iff_odd_rank hm]
  constructor
  · rintro ⟨k, hk⟩; omega
  · rintro (h | h)
    · exact ⟨2 * (pisanoRank K 1 m / 4), by omega⟩
    · exact ⟨2 * (pisanoRank K 1 m / 4) + 1, by omega⟩

private lemma kFib_two_factorization_eq_iff {K : ℤ} {m : ℕ} (hm : 1 ≤ m) :
    (pisanoOrder K 1 m = 1 ↔
      (pisanoPeriod K 1 m).factorization 2 = (pisanoRank K 1 m).factorization 2) ∧
    (pisanoOrder K 1 m = 2 ↔
      (pisanoPeriod K 1 m).factorization 2 = (pisanoRank K 1 m).factorization 2 + 1) ∧
    (pisanoOrder K 1 m = 4 ↔
      (pisanoPeriod K 1 m).factorization 2 = (pisanoRank K 1 m).factorization 2 + 2) := by
  have hfac : (pisanoPeriod K 1 m).factorization 2 =
      (pisanoRank K 1 m).factorization 2 + (pisanoOrder K 1 m).factorization 2 := by
    rw [pisanoPeriod_eq_pisanoRank_mul_pisanoOrder,
      Nat.factorization_mul (pisanoRank_pos hm (by simp)).ne' (pisanoOrder_pos hm (by simp)).ne',
      FunLike.coe_add, Pi.add_apply]
  have hf1 : (1 : ℕ).factorization 2 = 0 := by simp
  have hf2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
  have hf4 : (4 : ℕ).factorization 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.prime_two.factorization_pow]; simp
  rcases pisanoOrder_kFib_mem (K := K) hm with h | h | h <;> rw [h] at hfac ⊢
  · rw [hf1, add_zero] at hfac
    exact ⟨⟨fun _ ↦ hfac, fun _ ↦ rfl⟩, ⟨fun _ ↦ by omega, fun h' ↦ by omega⟩,
      ⟨fun _ ↦ by omega, fun h' ↦ by omega⟩⟩
  · rw [hf2] at hfac
    exact ⟨⟨fun _ ↦ by omega, fun h' ↦ by omega⟩, ⟨fun _ ↦ hfac, fun _ ↦ rfl⟩,
      ⟨fun _ ↦ by omega, fun h' ↦ by omega⟩⟩
  · rw [hf4] at hfac
    exact ⟨⟨fun _ ↦ by omega, fun h' ↦ by omega⟩, ⟨fun _ ↦ by omega, fun h' ↦ by omega⟩,
      ⟨fun _ ↦ hfac, fun _ ↦ rfl⟩⟩

private lemma two_factorization_rank_of_odd_prime_pow {K : ℤ} {p e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    (pisanoOrder K 1 (p ^ e) = 1 → (pisanoRank K 1 (p ^ e)).factorization 2 = 1) ∧
    (pisanoOrder K 1 (p ^ e) = 2 → 2 ≤ (pisanoRank K 1 (p ^ e)).factorization 2) ∧
    (pisanoOrder K 1 (p ^ e) = 4 → (pisanoRank K 1 (p ^ e)).factorization 2 = 0) := by
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.pos
  have hα_pos : pisanoRank K 1 (p ^ e) ≠ 0 := (pisanoRank_pos hpe_pos (by simp)).ne'
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h4 ↦ ?_⟩
  · have hmod := (pisanoOrder_kFib_odd_prime_pow_eq_one_iff hp hp2 he).mp h1
    have hge := (Nat.prime_two.pow_dvd_iff_le_factorization hα_pos).mp (by omega : 2 ^ 1 ∣ _)
    have hlt := mt (Nat.prime_two.pow_dvd_iff_le_factorization hα_pos).mpr
      (by omega : ¬ 2 ^ 2 ∣ _)
    omega
  · have hmod := (pisanoOrder_kFib_odd_prime_pow_eq_two_iff hp hp2 he).mp h2
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hα_pos).mp (by omega : 2 ^ 2 ∣ _)
  · have hodd := (pisanoOrder_kFib_odd_prime_pow_eq_four_iff hp hp2 he).mp h4
    exact Nat.factorization_eq_zero_of_not_dvd hodd.not_two_dvd_nat

private lemma odd_prime_pow_factorization_rank_ge_two_imp {K : ℤ} {p e : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e)
    (hge : 2 ≤ (pisanoRank K 1 (p ^ e)).factorization 2) :
    pisanoOrder K 1 (p ^ e) = 2 ∧
      (pisanoPeriod K 1 (p ^ e)).factorization 2 =
        (pisanoRank K 1 (p ^ e)).factorization 2 + 1 := by
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.pos
  obtain ⟨h1, _, h4⟩ := two_factorization_rank_of_odd_prime_pow (K := K) hp hp2 he
  have hord2 : pisanoOrder K 1 (p ^ e) = 2 := by
    rcases pisanoOrder_kFib_mem (K := K) hpe_pos with ho | ho | ho
    · exact absurd (h1 ho) (by omega)
    · exact ho
    · exact absurd (h4 ho) (by omega)
  exact ⟨hord2, (kFib_two_factorization_eq_iff hpe_pos).2.1.mp hord2⟩

private lemma pisano_lcm_factorization_two {K : ℤ} {m : ℕ} (hm : 1 ≤ m) :
    (pisanoRank K 1 m).factorization 2 =
        m.primeFactors.sup (fun p ↦ (pisanoRank K 1 (p ^ m.factorization p)).factorization 2) ∧
      (pisanoPeriod K 1 m).factorization 2 =
        m.primeFactors.sup
          (fun p ↦ (pisanoPeriod K 1 (p ^ m.factorization p)).factorization 2) := by
  have hrank := pisanoRank_eq_lcm_primeFactors (a := K) (b := 1) hm (by simp)
  have hper := pisanoPeriod_eq_lcm_primeFactors (a := K) (b := 1) hm (by simp)
  have hr_ne : ∀ p ∈ m.primeFactors, pisanoRank K 1 (p ^ m.factorization p) ≠ 0 := fun p hp ↦
    (pisanoRank_pos (Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos) (by simp)).ne'
  have hp_ne : ∀ p ∈ m.primeFactors, pisanoPeriod K 1 (p ^ m.factorization p) ≠ 0 := fun p hp ↦
    (pisanoPeriod_pos (Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos) (by simp)).ne'
  exact ⟨by rw [hrank, Finset.factorization_lcm hr_ne 2],
    by rw [hper, Finset.factorization_lcm hp_ne 2]⟩

/-- Order-`1` characterization on odd moduli: for `1 ≤ m` with `Odd m`,
`pisanoOrder K 1 m = 1 ↔ ¬ 4 ∣ pisanoPeriod K 1 m`. -/
theorem pisanoOrder_kFib_eq_one_iff_of_odd {K : ℤ} {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) :
    pisanoOrder K 1 m = 1 ↔ ¬ 4 ∣ pisanoPeriod K 1 m := by
  obtain ⟨hr_sup, hp_sup⟩ := pisano_lcm_factorization_two (K := K) hm
  have hm0 : m ≠ 0 := by omega
  have hπ_pos : pisanoPeriod K 1 m ≠ 0 := (pisanoPeriod_pos hm (by simp)).ne'
  have h4_iff : 4 ∣ pisanoPeriod K 1 m ↔ 2 ≤ (pisanoPeriod K 1 m).factorization 2 := by
    simpa [show (2 : ℕ) ^ 2 = 4 by norm_num] using
      Nat.prime_two.pow_dvd_iff_le_factorization hπ_pos (k := 2)
  rw [h4_iff]
  constructor
  · intro h1 h2le
    have heq := (kFib_two_factorization_eq_iff hm).1.mp h1
    have hr_pos : 0 < (pisanoRank K 1 m).factorization 2 := by omega
    rw [hr_sup] at hr_pos
    obtain ⟨q, hqm, hq_eq⟩ := Finset.exists_mem_eq_sup m.primeFactors
      (Finset.nonempty_of_ne_empty fun hemp ↦ by simp [hemp] at hr_pos)
      (fun p ↦ (pisanoRank K 1 (p ^ m.factorization p)).factorization 2)
    have hq_prime := Nat.prime_of_mem_primeFactors hqm
    have hq2 : q ≠ 2 := fun h ↦ hodd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hqm)
    have hqe := Nat.Prime.factorization_pos_of_dvd hq_prime hm0 (Nat.dvd_of_mem_primeFactors hqm)
    have hq_ge : 2 ≤ (pisanoRank K 1 (q ^ m.factorization q)).factorization 2 := by
      rw [heq, hr_sup] at h2le; omega
    have hq_step := (odd_prime_pow_factorization_rank_ge_two_imp hq_prime hq2 hqe hq_ge).2
    have hq_le : (pisanoPeriod K 1 (q ^ m.factorization q)).factorization 2 ≤
        (pisanoPeriod K 1 m).factorization 2 := hp_sup ▸ Finset.le_sup
      (f := fun p ↦ (pisanoPeriod K 1 (p ^ m.factorization p)).factorization 2) hqm
    omega
  · intro hlt
    rcases pisanoOrder_kFib_mem (K := K) hm with h1 | h2 | h4
    · exact h1
    · have heq2 := (kFib_two_factorization_eq_iff hm).2.1.mp h2
      have hvα0 : (pisanoRank K 1 m).factorization 2 = 0 := by omega
      have hvπ1 : (pisanoPeriod K 1 m).factorization 2 = 1 := by omega
      rw [hp_sup] at hvπ1
      obtain ⟨q, hqm, hq_eq⟩ := Finset.exists_mem_eq_sup m.primeFactors
        (Finset.nonempty_of_ne_empty fun hemp ↦ by simp [hemp] at hvπ1)
        (fun p ↦ (pisanoPeriod K 1 (p ^ m.factorization p)).factorization 2)
      have hq_prime := Nat.prime_of_mem_primeFactors hqm
      have hq2 : q ≠ 2 := fun h ↦ hodd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hqm)
      have hqe := Nat.Prime.factorization_pos_of_dvd hq_prime hm0 (Nat.dvd_of_mem_primeFactors hqm)
      have hq_pe_pos : 1 ≤ q ^ m.factorization q := Nat.one_le_pow _ _ hq_prime.pos
      have hqvπ1 : (pisanoPeriod K 1 (q ^ m.factorization q)).factorization 2 = 1 := by
        rw [← hq_eq]; exact hvπ1
      obtain ⟨hq_v1, hq_v2, hq_v4⟩ :=
        two_factorization_rank_of_odd_prime_pow (K := K) hq_prime hq2 hqe
      have hq_ord1 : pisanoOrder K 1 (q ^ m.factorization q) = 1 := by
        rcases pisanoOrder_kFib_mem (K := K) hq_pe_pos with ho | ho | ho
        · exact ho
        · have := (kFib_two_factorization_eq_iff hq_pe_pos).2.1.mp ho; have := hq_v2 ho; omega
        · have := (kFib_two_factorization_eq_iff hq_pe_pos).2.2.mp ho; have := hq_v4 ho; omega
      have hqvα1 := hq_v1 hq_ord1
      have hq_le : (pisanoRank K 1 (q ^ m.factorization q)).factorization 2 ≤
          (pisanoRank K 1 m).factorization 2 := hr_sup ▸ Finset.le_sup
        (f := fun p ↦ (pisanoRank K 1 (p ^ m.factorization p)).factorization 2) hqm
      omega
    · have heq4 := (kFib_two_factorization_eq_iff hm).2.2.mp h4; omega

/-- Order-`2` characterization on odd moduli: for `1 ≤ m` with `Odd m`,
`pisanoOrder K 1 m = 2 ↔ 4 ∣ pisanoPeriod K 1 m ∧ 2 ∣ pisanoRank K 1 m`. -/
theorem pisanoOrder_kFib_eq_two_iff_of_odd {K : ℤ} {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) :
    pisanoOrder K 1 m = 2 ↔ 4 ∣ pisanoPeriod K 1 m ∧ 2 ∣ pisanoRank K 1 m := by
  by_cases hm1 : m = 1
  · subst hm1; simp
  · have hm3 : 3 ≤ m := by obtain ⟨k, rfl⟩ := hodd; omega
    have hone := pisanoOrder_kFib_eq_one_iff_of_odd (K := K) hm hodd
    have hfour := pisanoOrder_kFib_eq_four_iff_odd_rank (K := K) hm3
    rcases pisanoOrder_kFib_mem (K := K) hm with h | h | h <;> rw [h]
    · exact ⟨fun h12 ↦ absurd h12 (by decide), fun ⟨hdvd, _⟩ ↦ absurd hdvd (hone.mp h)⟩
    · have hdvd4 : 4 ∣ pisanoPeriod K 1 m := by_contra fun hn ↦ by have := hone.mpr hn; omega
      have h2dvd : 2 ∣ pisanoRank K 1 m :=
        even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (mt hfour.mpr (by omega)))
      exact ⟨fun _ ↦ ⟨hdvd4, h2dvd⟩, fun _ ↦ rfl⟩
    · have hodd_r : Odd (pisanoRank K 1 m) := hfour.mp h
      exact ⟨fun h42 ↦ absurd h42 (by decide), fun ⟨_, h2⟩ ↦ absurd h2 hodd_r.not_two_dvd_nat⟩

private lemma odd_primeFactor_spec {m p : ℕ} (hm0 : m ≠ 0) (hodd : Odd m)
    (hpm : p ∈ m.primeFactors) :
    p.Prime ∧ p ≠ 2 ∧ 1 ≤ m.factorization p ∧ 1 ≤ p ^ m.factorization p := by
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hp2 : p ≠ 2 := fun h ↦ hodd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hpm)
  have he := Nat.Prime.factorization_pos_of_dvd hp hm0 (Nat.dvd_of_mem_primeFactors hpm)
  exact ⟨hp, hp2, he, Nat.one_le_pow _ _ hp.pos⟩

/-- Prime-factor characterization of order `1` on odd moduli: for `1 ≤ m` with `Odd m`,
`pisanoOrder K 1 m = 1 ↔ ∀ p ∈ m.primeFactors, pisanoOrder K 1 p = 1`. -/
theorem pisanoOrder_kFib_eq_one_iff_forall_primeFactors_of_odd {K : ℤ} {m : ℕ}
    (hm : 1 ≤ m) (hodd : Odd m) :
    pisanoOrder K 1 m = 1 ↔ ∀ p ∈ m.primeFactors, pisanoOrder K 1 p = 1 := by
  rw [pisanoOrder_kFib_eq_one_iff_of_odd hm hodd]
  have hπ_pos : pisanoPeriod K 1 m ≠ 0 := (pisanoPeriod_pos hm (by simp)).ne'
  have h4_iff : ¬ 4 ∣ pisanoPeriod K 1 m ↔ (pisanoPeriod K 1 m).factorization 2 ≤ 1 := by
    have h := Nat.prime_two.pow_dvd_iff_le_factorization hπ_pos (k := 2); norm_num at h; omega
  rw [h4_iff, (pisano_lcm_factorization_two (K := K) hm).2, Finset.sup_le_iff]
  refine forall₂_congr fun p hpm ↦ ?_
  obtain ⟨hp, hp2, he, hpe_pos⟩ := odd_primeFactor_spec (by omega) hodd hpm
  rw [← pisanoOrder_kFib_odd_prime_pow K hp hp2 he]
  obtain ⟨hv1, hv2, hv4⟩ := two_factorization_rank_of_odd_prime_pow (K := K) hp hp2 he
  constructor
  · intro hle
    rcases pisanoOrder_kFib_mem (K := K) hpe_pos with ho | ho | ho
    · exact ho
    · have := (kFib_two_factorization_eq_iff hpe_pos).2.1.mp ho; have := hv2 ho; omega
    · have := (kFib_two_factorization_eq_iff hpe_pos).2.2.mp ho; have := hv4 ho; omega
  · intro ho
    have := (kFib_two_factorization_eq_iff hpe_pos).1.mp ho; have := hv1 ho; omega

/-- Prime-factor characterization of order `4` on odd moduli `3 ≤ m`:
`pisanoOrder K 1 m = 4 ↔ ∀ p ∈ m.primeFactors, pisanoOrder K 1 p = 4`. -/
theorem pisanoOrder_kFib_eq_four_iff_forall_primeFactors_of_odd {K : ℤ} {m : ℕ}
    (hm : 3 ≤ m) (hodd : Odd m) :
    pisanoOrder K 1 m = 4 ↔ ∀ p ∈ m.primeFactors, pisanoOrder K 1 p = 4 := by
  have hm1 : 1 ≤ m := by omega
  rw [pisanoOrder_kFib_eq_four_iff_odd_rank hm]
  have hr_pos : pisanoRank K 1 m ≠ 0 := (pisanoRank_pos hm1 (by simp)).ne'
  have hodd_iff : Odd (pisanoRank K 1 m) ↔ (pisanoRank K 1 m).factorization 2 = 0 := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    have h := Nat.prime_two.pow_dvd_iff_le_factorization hr_pos (k := 1); norm_num at h; omega
  rw [hodd_iff, (pisano_lcm_factorization_two (K := K) hm1).1, ← Nat.le_zero, Finset.sup_le_iff]
  refine forall₂_congr fun p hpm ↦ ?_
  obtain ⟨hp, hp2, he, hpe_pos⟩ := odd_primeFactor_spec (by omega) hodd hpm
  rw [← pisanoOrder_kFib_odd_prime_pow K hp hp2 he]
  obtain ⟨hv1, hv2, hv4⟩ := two_factorization_rank_of_odd_prime_pow (K := K) hp hp2 he
  constructor
  · intro hle
    rcases pisanoOrder_kFib_mem (K := K) hpe_pos with ho | ho | ho
    · have := hv1 ho; omega
    · have := hv2 ho; omega
    · exact ho
  · intro ho; have := hv4 ho; omega

end OddModulusOrder

/-! ### Non-vacuity and concrete witnesses -/

section Witnesses

private lemma pisanoRank_eq_of_witness {a b : ℤ} {m k : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) (hk : 1 ≤ k)
    (h0 : (horadam (0 : ℤ) 1 a b k : ZMod m) = 0)
    (hneq : ∀ j : Fin k, 1 ≤ j.val → (horadam (0 : ℤ) 1 a b j.val : ZMod m) ≠ 0) :
    pisanoRank a b m = k := by
  refine le_antisymm (pisanoRank_le_of_eq_zero hm hb hk h0) ?_
  by_contra! hlt
  exact hneq ⟨pisanoRank a b m, hlt⟩ (pisanoRank_pos hm hb) (horadam_pisanoRank_zmod hm hb)

private lemma pisanoPeriod_eq_of_witness {a b : ℤ} {m k : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) (hk : 1 ≤ k)
    (hmat : abFibMatrix (a : ZMod m) (b : ZMod m) ^ k = 1)
    (hneq : ∀ j : Fin k, 1 ≤ j.val → j.val ∣ k →
      abFibMatrix (a : ZMod m) (b : ZMod m) ^ j.val ≠ 1) :
    pisanoPeriod a b m = k := by
  have hdvd : pisanoPeriod a b m ∣ k := (abFibMatrix_pow_eq_one_iff hm hb k).mp hmat
  have hle : pisanoPeriod a b m ≤ k := Nat.le_of_dvd hk hdvd
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact heq
  · exact absurd (abFibMatrix_pow_pisanoPeriod a b m)
      (hneq ⟨pisanoPeriod a b m, hlt⟩ (pisanoPeriod_pos hm hb) hdvd)

private lemma pisano_kFib_one_five :
    pisanoRank 1 1 5 = 5 ∧ pisanoResidue 1 1 5 = 3 ∧
      pisanoOrder 1 1 5 = 4 ∧ pisanoPeriod 1 1 5 = 20 := by
  have hrk : pisanoRank 1 1 5 = 5 :=
    pisanoRank_eq_of_witness (by decide) (by decide) (by decide) (by decide) (by decide)
  have hres : pisanoResidue 1 1 5 = 3 := by rw [pisanoResidue_def, hrk]; decide
  have hord : pisanoOrder 1 1 5 = 4 := by
    rw [pisanoOrder_kFib_odd_prime_eq_four_iff (by decide) (by decide), hrk]; decide
  exact ⟨hrk, hres, hord, by rw [pisanoPeriod_eq_pisanoRank_mul_pisanoOrder, hrk, hord]⟩

/-- Prime-power lifting witness for Fibonacci modulo `25 = 5^2`:
`pisanoOrder 1 1 25 = 4`, `pisanoPeriod 1 1 25 = 100`, and `pisanoRank 1 1 25 = 25`. -/
theorem pisano_fib_twentyfive_witness :
    pisanoOrder 1 1 25 = 4 ∧ pisanoPeriod 1 1 25 = 100 ∧ pisanoRank 1 1 25 = 25 := by
  obtain ⟨_, _, hord5, hpi5⟩ := pisano_kFib_one_five
  have hord25 : pisanoOrder 1 1 25 = 4 := by
    simpa [show (5 : ℕ) ^ 2 = 25 by decide, hord5] using
      pisanoOrder_kFib_odd_prime_pow (p := 5) (e := 2) 1 (by decide) (by decide) (by decide)
  have hdvd5 : ∀ i j : Fin 2,
      (5 : ℤ) ^ 1 ∣ (abFibMatrix (1 : ℤ) 1 ^ pisanoPeriod 1 1 5 - 1) i j := by
    rw [hpi5]; intro i j; fin_cases i <;> fin_cases j <;> decide
  have hndvd25 : ∃ i j : Fin 2,
      ¬ (5 : ℤ) ^ (1 + 1) ∣ (abFibMatrix (1 : ℤ) 1 ^ pisanoPeriod 1 1 5 - 1) i j :=
    ⟨1, 0, by rw [hpi5]; decide⟩
  have hpi25 : pisanoPeriod 1 1 25 = 100 := by
    simpa [show (5 : ℕ) ^ 2 = 25 by decide, hpi5] using pisanoPeriod_odd_prime_pow_eq (a := 1)
      (b := 1) (p := 5) (e₀ := 1) (e := 2) (by decide) (by decide) (by decide) le_rfl hdvd5
      hndvd25 (by decide)
  have hrank25 : pisanoRank 1 1 25 = 25 := by
    have hprod := pisanoPeriod_eq_pisanoRank_mul_pisanoOrder 1 1 25
    rw [hpi25, hord25] at hprod; omega
  exact ⟨hord25, hpi25, hrank25⟩

/-- Dyadic Fibonacci lifting witness at `m = 2, 4, 8`:
`π(2) = 3, α(2) = 3, ω(2) = 1`; `π(4) = 6, α(4) = 6, ω(4) = 1`;
`π(8) = 12, α(8) = 6, ω(8) = 2`. -/
theorem pisano_fib_dyadic_witness :
    pisanoPeriod 1 1 2 = 3 ∧ pisanoRank 1 1 2 = 3 ∧ pisanoOrder 1 1 2 = 1 ∧
      pisanoPeriod 1 1 4 = 6 ∧ pisanoRank 1 1 4 = 6 ∧ pisanoOrder 1 1 4 = 1 ∧
      pisanoPeriod 1 1 8 = 12 ∧ pisanoRank 1 1 8 = 6 ∧ pisanoOrder 1 1 8 = 2 := by
  obtain ⟨hpi2, hrk2, hord2, _⟩ := pisano_fib_two_witness
  have hrk4 : pisanoRank 1 1 4 = 6 :=
    pisanoRank_eq_of_witness (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpi4 : pisanoPeriod 1 1 4 = 6 := by
    have hcases := pisanoPeriod_four_cases (a := 1) (b := 1) (by decide)
    have hndvd4 :
        ¬ ∀ i j : Fin 2, (4 : ℤ) ∣ (abFibMatrix (1 : ℤ) 1 ^ pisanoPeriod 1 1 2 - 1) i j := by
      intro h; have h10 := h 1 0; rw [hpi2] at h10; revert h10; decide
    rcases hcases.1 with heq | hmul
    · exact absurd (hcases.2.mp heq) hndvd4
    · rw [hmul, hpi2]
  have hord4 : pisanoOrder 1 1 4 = 1 := by
    rw [pisanoOrder_eq_div (by decide) (by decide), hpi4, hrk4]
  have hrk8 : pisanoRank 1 1 8 = 6 :=
    pisanoRank_eq_of_witness (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpi8 : pisanoPeriod 1 1 8 = 12 := by
    have hdvd4 : ∀ i j : Fin 2,
        (2 : ℤ) ^ 2 ∣ (abFibMatrix (1 : ℤ) 1 ^ pisanoPeriod 1 1 4 - 1) i j := by
      rw [hpi4]; intro i j; fin_cases i <;> fin_cases j <;> decide
    have hndvd8 : ∃ i j : Fin 2,
        ¬ (2 : ℤ) ^ (2 + 1) ∣ (abFibMatrix (1 : ℤ) 1 ^ pisanoPeriod 1 1 4 - 1) i j :=
      ⟨0, 0, by rw [hpi4]; decide⟩
    simpa [show (2 : ℕ) ^ 3 = 8 by decide, hpi4] using pisanoPeriod_two_pow_eq (a := 1) (b := 1)
      (e₁ := 2) (e := 3) (by decide) le_rfl hdvd4 hndvd8 (by decide)
  have hord8 : pisanoOrder 1 1 8 = 2 := by
    rw [pisanoOrder_eq_div (by decide) (by decide), hpi8, hrk8]
  exact ⟨hpi2, hrk2, hord2, hpi4, hrk4, hord4, hpi8, hrk8, hord8⟩

/-- Odd-modulus Fibonacci order classification witnesses realizing orders `1`, `2`, and `4`:
`m = 11` (`π = 10, α = 10, ω = 1`), `m = 15` (`π = 40, α = 20, ω = 2`), and
`m = 65` (`π = 140, α = 35, ω = 4`). -/
theorem pisano_fib_odd_order_witnesses :
    (pisanoOrder 1 1 11 = 1 ∧ pisanoPeriod 1 1 11 = 10 ∧ pisanoRank 1 1 11 = 10) ∧
    (pisanoOrder 1 1 15 = 2 ∧ pisanoPeriod 1 1 15 = 40 ∧ pisanoRank 1 1 15 = 20) ∧
    (pisanoOrder 1 1 65 = 4 ∧ pisanoPeriod 1 1 65 = 140 ∧ pisanoRank 1 1 65 = 35) := by
  have hrk11 : pisanoRank 1 1 11 = 10 :=
    pisanoRank_eq_of_witness (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpi11 : pisanoPeriod 1 1 11 = 10 :=
    pisanoPeriod_eq_of_witness (by decide) (by decide) (by decide) (by decide) (by decide)
  have hord11 : pisanoOrder 1 1 11 = 1 := by
    rw [pisanoOrder_kFib_eq_one_iff_of_odd (by decide) (by decide), hpi11]; decide
  obtain ⟨hpi3, hrk3, _, _⟩ := pisano_fib_three_witness
  obtain ⟨hrk5, _, _, hpi5⟩ := pisano_kFib_one_five
  have hrk15 : pisanoRank 1 1 15 = 20 := by
    have hl := pisanoRank_lcm (a := 1) (b := 1) (m₁ := 3) (m₂ := 5)
      (by decide) (by decide) (by decide) (by decide)
    rw [hrk3, hrk5] at hl
    simpa [show Nat.lcm 3 5 = 15 by decide, show Nat.lcm 4 5 = 20 by decide] using hl
  have hpi15 : pisanoPeriod 1 1 15 = 40 := by
    have hl := pisanoPeriod_lcm (a := 1) (b := 1) (m₁ := 3) (m₂ := 5)
      (by decide) (by decide) (by decide) (by decide)
    rw [hpi3, hpi5] at hl
    simpa [show Nat.lcm 3 5 = 15 by decide, show Nat.lcm 8 20 = 40 by decide] using hl
  have hord15 : pisanoOrder 1 1 15 = 2 := by
    rw [pisanoOrder_kFib_eq_two_iff_of_odd (by decide) (by decide), hpi15, hrk15]; decide
  have hrk13 : pisanoRank 1 1 13 = 7 :=
    pisanoRank_eq_of_witness (by decide) (by decide) (by decide) (by decide) (by decide)
  have hrk65 : pisanoRank 1 1 65 = 35 := by
    have hl := pisanoRank_lcm (a := 1) (b := 1) (m₁ := 5) (m₂ := 13)
      (by decide) (by decide) (by decide) (by decide)
    rw [hrk5, hrk13] at hl
    simpa [show Nat.lcm 5 13 = 65 by decide, show Nat.lcm 5 7 = 35 by decide] using hl
  have hord65 : pisanoOrder 1 1 65 = 4 := by
    rw [pisanoOrder_kFib_eq_four_iff_odd_rank (by decide), hrk65]; decide
  have hpi65 : pisanoPeriod 1 1 65 = 140 := by
    rw [pisanoPeriod_eq_pisanoRank_mul_pisanoOrder, hrk65, hord65]
  exact ⟨⟨hord11, hpi11, hrk11⟩, ⟨hord15, hpi15, hrk15⟩, ⟨hord65, hpi65, hrk65⟩⟩

end Witnesses

end LinearRecurrence
