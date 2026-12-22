module

public import PaperLib.NumberTheory.AlmostPrime.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import PaperLib.NumberTheory.AlmostPrime.LinearTuple
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Positivity

/-!
# Semiprime Clusters, Sifted Minorants, and Multidimensional Sieve Hypotheses

Canonical definitions and foundational arithmetic API for squarefree semiprimes ($E_2$-numbers,
reusing `Nat.e2Set 0` from `PaperLib.NumberTheory.AlmostPrime.Defs`), the $\rho$-cluster gap
$\liminf_{n \to \infty} (q_{n+\rho} - q_n)$, Sono's sifted $E_2$-minorant $\beta_{N,\eta}$, the
dyadic Bombieri--Vinogradov hypotheses $\mathrm{BV}[\theta, \mathcal{P}]$ and
$\mathrm{BV}[\theta, E_2]$, admissible $k$-tuples, and the $W$-trick modulus with Chinese Remainder
Theorem coprime residue classes.

## Main declarations

- $E_2$-numbers and cluster gaps: `SemiprimeSieve.IsSemiprimeDistinct`,
  `SemiprimeSieve.isSemiprimeDistinct_iff_mem_e2Set`,
  `SemiprimeSieve.isSemiprimeDistinct_iff_isSemiprime_and_squarefree`,
  `SemiprimeSieve.nthSemiprimeDistinct`, `SemiprimeSieve.nthSemiprimeDistinct_strictMono`,
  `SemiprimeSieve.clusterGapLimInf`, `SemiprimeSieve.clusterGapLimInf_eq_liminf_succ`.
- Sifted minorant and $\mathrm{BV}$ hypotheses: `SemiprimeSieve.IsSonoMinorantNumber`,
  `SemiprimeSieve.sonoMinorant`, `SemiprimeSieve.sonoMinorantInt`, `SemiprimeSieve.piBetaMod`,
  `SemiprimeSieve.piBetaCoprime`, `SemiprimeSieve.piFlat`, `SemiprimeSieve.piFlatMod`,
  `SemiprimeSieve.maxPiBetaDiscrepancy`, `SemiprimeSieve.maxPiFlatDiscrepancy`,
  `SemiprimeSieve.BombieriVinogradovSemiprime`, `SemiprimeSieve.BombieriVinogradovPrimes`.
- Admissible $k$-tuples and the $W$-trick: `SemiprimeSieve.IsAdmissibleTuple`,
  `SemiprimeSieve.tupleDiam`, `SemiprimeSieve.wTrickCutoff`, `SemiprimeSieve.wTrickModulus`,
  `SemiprimeSieve.IsAdmissibleTuple.exists_coprime_wTrickModulus`.

## References

* Genheng Zhao, *A note on large clusters of $E_2$-numbers*, arXiv:2609.35548 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory
open scoped ArithmeticFunction.Omega

namespace SemiprimeSieve

/-! ### Squarefree semiprimes ($E_2$-numbers) and cluster gaps -/

section Semiprimes

/-- An $E_2$-number is a natural number in `Nat.e2Set 0`, i.e., a squarefree semiprime equal to
the product $p_1 p_2$ of two distinct primes $p_1 \ne p_2$. -/
def IsSemiprimeDistinct (n : ℕ) : Prop :=
  n ∈ Nat.e2Set 0

/-- Definitional formula for `SemiprimeSieve.IsSemiprimeDistinct`. -/
theorem isSemiprimeDistinct_def (n : ℕ) :
    IsSemiprimeDistinct n = (n ∈ Nat.e2Set 0) := by
  rfl

/-- Canonical membership bridge between `SemiprimeSieve.IsSemiprimeDistinct` and `Nat.e2Set 0`. -/
theorem isSemiprimeDistinct_iff_mem_e2Set (n : ℕ) :
    IsSemiprimeDistinct n ↔ n ∈ Nat.e2Set 0 := by
  rfl

/-- Unfolding characterization of `SemiprimeSieve.IsSemiprimeDistinct`. -/
@[simp, grind =]
theorem isSemiprimeDistinct_iff (n : ℕ) :
    IsSemiprimeDistinct n ↔ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ n = p₁ * p₂ := by
  rw [isSemiprimeDistinct_iff_mem_e2Set, Nat.mem_e2Set_iff]
  exact ⟨fun ⟨p₁, p₂, hp₁, hp₂, hne, _, _, hm⟩ ↦ ⟨p₁, p₂, hp₁, hp₂, hne, hm⟩,
    fun ⟨p₁, p₂, hp₁, hp₂, hne, hm⟩ ↦ ⟨p₁, p₂, hp₁, hp₂, hne, hp₁.pos, hp₂.pos, hm⟩⟩

/-- Bridge to Mathlib's `Nat.IsSemiprime` and `Squarefree`: a natural number is an $E_2$-number if
and only if it is a squarefree semiprime. -/
theorem isSemiprimeDistinct_iff_isSemiprime_and_squarefree (n : ℕ) :
    IsSemiprimeDistinct n ↔ n.IsSemiprime ∧ Squarefree n := by
  rw [isSemiprimeDistinct_iff_mem_e2Set, Nat.mem_e2Set_iff_isSemiprime_and_squarefree]
  exact ⟨fun ⟨hs, hsq, _⟩ ↦ ⟨hs, hsq⟩,
    fun ⟨hs, hsq⟩ ↦ ⟨hs, hsq, fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos⟩⟩

/-- Every $E_2$-number is positive. -/
theorem IsSemiprimeDistinct.pos {n : ℕ} (hn : IsSemiprimeDistinct n) : 0 < n :=
  Nat.pos_of_mem_e2Set hn

/-- Every $E_2$-number is at least $6$. -/
theorem IsSemiprimeDistinct.six_le {n : ℕ} (hn : IsSemiprimeDistinct n) : 6 ≤ n :=
  Nat.six_le_of_mem_e2Set hn

/-- Benchmark witness: $6 = 2 \cdot 3$ is an $E_2$-number. -/
theorem isSemiprimeDistinct_six : IsSemiprimeDistinct 6 :=
  Nat.prime_two.mul_mem_e2Set Nat.prime_three (by decide) (by decide) (by decide)

/-- Benchmark witness: $10 = 2 \cdot 5$ is an $E_2$-number. -/
theorem isSemiprimeDistinct_ten : IsSemiprimeDistinct 10 :=
  Nat.prime_two.mul_mem_e2Set Nat.prime_five (by decide) (by decide) (by decide)

/-- Negative benchmark: $4 = 2^2$ is not an $E_2$-number because its prime factors coincide. -/
theorem not_isSemiprimeDistinct_four : ¬ IsSemiprimeDistinct 4 := by
  rw [isSemiprimeDistinct_iff_isSemiprime_and_squarefree]
  rintro ⟨-, hsq⟩
  exact Nat.prime_two.not_isUnit (hsq 2 ⟨1, by norm_num⟩)

/-- Negative benchmark: no prime number is an $E_2$-number. -/
theorem not_isSemiprimeDistinct_prime {p : ℕ} (hp : p.Prime) : ¬ IsSemiprimeDistinct p := by
  rw [isSemiprimeDistinct_iff]
  rintro ⟨p₁, p₂, hp₁, hp₂, -, rfl⟩
  exact Nat.not_prime_mul hp₁.ne_one hp₂.ne_one hp

/-- There are infinitely many $E_2$-numbers (reused from `Nat.infinite_e2Set 0`). -/
theorem infinite_setOf_isSemiprimeDistinct : {n : ℕ | IsSemiprimeDistinct n}.Infinite :=
  Nat.infinite_e2Set 0

/-- Zero-indexed strictly increasing enumeration of the $E_2$-numbers ($q_0 = 6, q_1 = 10, \dots$).
-/
noncomputable def nthSemiprimeDistinct (n : ℕ) : ℕ :=
  Nat.nth IsSemiprimeDistinct n

/-- Definitional formula for `SemiprimeSieve.nthSemiprimeDistinct`. -/
theorem nthSemiprimeDistinct_def (n : ℕ) :
    nthSemiprimeDistinct n = Nat.nth IsSemiprimeDistinct n := by
  rfl

/-- `SemiprimeSieve.nthSemiprimeDistinct` is strictly increasing. -/
theorem nthSemiprimeDistinct_strictMono : StrictMono nthSemiprimeDistinct :=
  Nat.nth_strictMono infinite_setOf_isSemiprimeDistinct

/-- Every value of `SemiprimeSieve.nthSemiprimeDistinct` is an $E_2$-number. -/
theorem isSemiprimeDistinct_nthSemiprimeDistinct (n : ℕ) :
    IsSemiprimeDistinct (nthSemiprimeDistinct n) :=
  Nat.nth_mem_of_infinite infinite_setOf_isSemiprimeDistinct n

/-- The first $E_2$-number is $6$. -/
@[simp]
theorem nthSemiprimeDistinct_zero : nthSemiprimeDistinct 0 = 6 := by
  rw [nthSemiprimeDistinct_def, Nat.nth_zero]
  exact le_antisymm (Nat.sInf_le isSemiprimeDistinct_six)
    (le_csInf ⟨6, isSemiprimeDistinct_six⟩ fun _ hm ↦ hm.six_le)

/-- The $\rho$-cluster gap $\liminf_{n \to \infty} (q_{n+\rho} - q_n)$ in
$\mathbb{R}_{\ge 0}^\infty$, taking value $\top$ if the gap sequence diverges. -/
noncomputable def clusterGapLimInf (ρ : ℕ) : ENNReal :=
  Filter.liminf
    (fun n : ℕ ↦ ((nthSemiprimeDistinct (n + ρ) - nthSemiprimeDistinct n : ℕ) : ENNReal))
    Filter.atTop

/-- Definitional formula for `SemiprimeSieve.clusterGapLimInf`. -/
theorem clusterGapLimInf_def (ρ : ℕ) :
    clusterGapLimInf ρ =
      Filter.liminf
        (fun n : ℕ ↦ ((nthSemiprimeDistinct (n + ρ) - nthSemiprimeDistinct n : ℕ) : ENNReal))
        Filter.atTop := by
  rfl

/-- Shifting from $0$-indexed to $1$-indexed enumeration leaves `clusterGapLimInf` unchanged. -/
theorem clusterGapLimInf_eq_liminf_succ (ρ : ℕ) :
    clusterGapLimInf ρ =
      Filter.liminf
        (fun n : ℕ ↦
          ((nthSemiprimeDistinct (n + 1 + ρ) - nthSemiprimeDistinct (n + 1) : ℕ) : ENNReal))
        Filter.atTop := by
  rw [clusterGapLimInf_def, ← Filter.liminf_nat_add _ 1]

end Semiprimes

/-! ### Sono's sifted minorant and Bombieri--Vinogradov distribution hypotheses -/

section MinorantAndBV

/-- Predicate characterizing integers $n = p_1 p_2$ in the support of Sono's sifted minorant
$\beta_{N,\eta}$: primes $p_1, p_2$ satisfy $N^\eta < p_1 \le N^{1/2} < p_2$. -/
def IsSonoMinorantNumber (N : ℕ) (η : ℝ) (n : ℕ) : Prop :=
  ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧
    (N : ℝ) ^ η < (p₁ : ℝ) ∧ (p₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) ∧ (N : ℝ) ^ (1 / 2 : ℝ) < (p₂ : ℝ) ∧
    n = p₁ * p₂

/-- Definitional formula for `SemiprimeSieve.IsSonoMinorantNumber`. -/
theorem isSonoMinorantNumber_def (N : ℕ) (η : ℝ) (n : ℕ) :
    IsSonoMinorantNumber N η n =
      (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧
        (N : ℝ) ^ η < (p₁ : ℝ) ∧ (p₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) ∧
        (N : ℝ) ^ (1 / 2 : ℝ) < (p₂ : ℝ) ∧ n = p₁ * p₂) := by
  rfl

/-- Unfolding characterization of `SemiprimeSieve.IsSonoMinorantNumber`. -/
@[simp, grind =]
theorem isSonoMinorantNumber_iff (N : ℕ) (η : ℝ) (n : ℕ) :
    IsSonoMinorantNumber N η n ↔
      ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧
        (N : ℝ) ^ η < (p₁ : ℝ) ∧ (p₁ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) ∧
        (N : ℝ) ^ (1 / 2 : ℝ) < (p₂ : ℝ) ∧ n = p₁ * p₂ := by
  rfl

/-- Every number satisfying `SemiprimeSieve.IsSonoMinorantNumber` is an $E_2$-number. -/
theorem IsSonoMinorantNumber.isSemiprimeDistinct {N : ℕ} {η : ℝ} {n : ℕ}
    (hn : IsSonoMinorantNumber N η n) : IsSemiprimeDistinct n := by
  rcases hn with ⟨p₁, p₂, hp₁, hp₂, -, hle, hlt, rfl⟩
  exact hp₁.mul_mem_e2Set hp₂ (fun heq ↦ by subst heq; linarith) hp₁.pos hp₂.pos

/-- Sono's sifted $E_2$-minorant $\beta_{N,\eta}(n) \in \{0, 1\}$. -/
noncomputable def sonoMinorant (N : ℕ) (η : ℝ) (n : ℕ) : ℝ := by
  classical exact if IsSonoMinorantNumber N η n then 1 else 0

/-- Definitional formula for `SemiprimeSieve.sonoMinorant`. -/
theorem sonoMinorant_def (N : ℕ) (η : ℝ) (n : ℕ) :
    sonoMinorant N η n = by classical exact if IsSonoMinorantNumber N η n then 1 else 0 := by
  rfl

/-- Integer-argument extension of `SemiprimeSieve.sonoMinorant`, vanishing on negative integers. -/
noncomputable def sonoMinorantInt (N : ℕ) (η : ℝ) (z : ℤ) : ℝ :=
  if 0 ≤ z then sonoMinorant N η z.toNat else 0

/-- Definitional formula for `SemiprimeSieve.sonoMinorantInt`. -/
theorem sonoMinorantInt_def (N : ℕ) (η : ℝ) (z : ℤ) :
    sonoMinorantInt N η z = if 0 ≤ z then sonoMinorant N η z.toNat else 0 := by
  rfl

/-- On nonnegative integers cast from `ℕ`, `SemiprimeSieve.sonoMinorantInt` agrees with
`SemiprimeSieve.sonoMinorant`. -/
@[simp]
theorem sonoMinorantInt_natCast (N : ℕ) (η : ℝ) (n : ℕ) :
    sonoMinorantInt N η (n : ℤ) = sonoMinorant N η n := by
  simp [sonoMinorantInt_def]

/-- Nonnegativity of `SemiprimeSieve.sonoMinorant`. -/
theorem sonoMinorant_nonneg (N : ℕ) (η : ℝ) (n : ℕ) : 0 ≤ sonoMinorant N η n := by
  rw [sonoMinorant_def]
  split_ifs <;> norm_num

/-- Upper bound `sonoMinorant N η n ≤ 1`. -/
theorem sonoMinorant_le_one (N : ℕ) (η : ℝ) (n : ℕ) : sonoMinorant N η n ≤ 1 := by
  rw [sonoMinorant_def]
  split_ifs <;> norm_num

/-- Nonnegativity of `SemiprimeSieve.sonoMinorantInt`. -/
theorem sonoMinorantInt_nonneg (N : ℕ) (η : ℝ) (z : ℤ) : 0 ≤ sonoMinorantInt N η z := by
  rw [sonoMinorantInt_def]
  split_ifs
  · exact sonoMinorant_nonneg N η z.toNat
  · exact le_rfl

/-- Upper bound `sonoMinorantInt N η z ≤ 1`. -/
theorem sonoMinorantInt_le_one (N : ℕ) (η : ℝ) (z : ℤ) : sonoMinorantInt N η z ≤ 1 := by
  rw [sonoMinorantInt_def]
  split_ifs
  · exact sonoMinorant_le_one N η z.toNat
  · norm_num

/-- Positivity characterization for `SemiprimeSieve.sonoMinorantInt`. -/
theorem sonoMinorantInt_pos_iff (N : ℕ) (η : ℝ) (z : ℤ) :
    0 < sonoMinorantInt N η z ↔ 0 ≤ z ∧ IsSonoMinorantNumber N η z.toNat := by
  rw [sonoMinorantInt_def, sonoMinorant_def]
  by_cases hz : 0 ≤ z
  · simp only [hz, ↓reduceIte, true_and]
    split_ifs with hminor
    · simp only [zero_lt_one, true_iff]; exact hminor
    · simp only [lt_self_iff_false, false_iff]; exact hminor
  · simp [hz]

/-- Dichotomy `sonoMinorantInt N η z = 1 ∨ sonoMinorantInt N η z = 0`. -/
theorem sonoMinorantInt_eq_one_or_zero (N : ℕ) (η : ℝ) (z : ℤ) :
    sonoMinorantInt N η z = 1 ∧ (0 ≤ z ∧ IsSonoMinorantNumber N η z.toNat) ∨
      sonoMinorantInt N η z = 0 := by
  rw [sonoMinorantInt_def, sonoMinorant_def]
  by_cases hz : 0 ≤ z
  · simp only [hz, ↓reduceIte, true_and]
    split_ifs with hminor
    · exact Or.inl ⟨rfl, hminor⟩
    · exact Or.inr rfl
  · simp [hz]

/-- Dyadic congruence-class count $\pi_\beta(N; q, a) = \sum_{N < n \le 2N,\; n \equiv a \pmod q}
\beta_{N,\eta}(n)$. -/
noncomputable def piBetaMod (N : ℕ) (η : ℝ) (q : ℕ) (a : ℤ) : ℝ :=
  ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD q]), sonoMinorant N η n

/-- Definitional formula for `SemiprimeSieve.piBetaMod`. -/
theorem piBetaMod_def (N : ℕ) (η : ℝ) (q : ℕ) (a : ℤ) :
    piBetaMod N η q a =
      ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD q]),
        sonoMinorant N η n := by
  rfl

/-- Dyadic coprime count $\pi_{\beta,q}(N) = \sum_{N < n \le 2N,\; (n,q) = 1} \beta_{N,\eta}(n)$.
-/
noncomputable def piBetaCoprime (N : ℕ) (η : ℝ) (q : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ ↦ n.Coprime q), sonoMinorant N η n

/-- Definitional formula for `SemiprimeSieve.piBetaCoprime`. -/
theorem piBetaCoprime_def (N : ℕ) (η : ℝ) (q : ℕ) :
    piBetaCoprime N η q =
      ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ ↦ n.Coprime q), sonoMinorant N η n := by
  rfl

/-- Dyadic prime count $\pi^\flat(N) = \#\{p \text{ prime} : N \le p < 2N\}$. -/
def piFlat (N : ℕ) : ℕ :=
  ((Finset.Ico N (2 * N)).filter Nat.Prime).card

/-- Definitional formula for `SemiprimeSieve.piFlat`. -/
theorem piFlat_def (N : ℕ) :
    piFlat N = ((Finset.Ico N (2 * N)).filter Nat.Prime).card := by
  rfl

/-- Dyadic congruence-class prime count
$\pi^\flat(N; q, a) = \#\{p \text{ prime} : N \le p < 2N,\; p \equiv a \pmod q\}$. -/
def piFlatMod (N q : ℕ) (a : ℤ) : ℕ :=
  ((Finset.Ico N (2 * N)).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q])).card

/-- Definitional formula for `SemiprimeSieve.piFlatMod`. -/
theorem piFlatMod_def (N q : ℕ) (a : ℤ) :
    piFlatMod N q a =
      ((Finset.Ico N (2 * N)).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD q])).card := by
  rfl

/-- Maximum coprime residue-class discrepancy
$\max_{(a,q)=1} |\pi_\beta(N; q, a) - \pi_{\beta,q}(N)/\varphi(q)|$. -/
noncomputable def maxPiBetaDiscrepancy (N : ℕ) (η : ℝ) (q : ℕ) : ℝ :=
  ((((Finset.range q).filter (·.Coprime q)).sup fun a : ℕ ↦
    Real.toNNReal |piBetaMod N η q a - piBetaCoprime N η q / (Nat.totient q : ℝ)| : NNReal) : ℝ)

/-- Definitional formula for `SemiprimeSieve.maxPiBetaDiscrepancy`. -/
theorem maxPiBetaDiscrepancy_def (N : ℕ) (η : ℝ) (q : ℕ) :
    maxPiBetaDiscrepancy N η q =
      ((((Finset.range q).filter (·.Coprime q)).sup fun a : ℕ ↦
        Real.toNNReal |piBetaMod N η q a - piBetaCoprime N η q / (Nat.totient q : ℝ)| : NNReal) :
        ℝ) := by
  rfl

/-- At modulus $q = 0$, `SemiprimeSieve.maxPiBetaDiscrepancy` vanishes. -/
@[simp]
theorem maxPiBetaDiscrepancy_zero (N : ℕ) (η : ℝ) : maxPiBetaDiscrepancy N η 0 = 0 := by
  simp [maxPiBetaDiscrepancy_def]

/-- At modulus $q = 1$, `SemiprimeSieve.maxPiBetaDiscrepancy` vanishes. -/
@[simp]
theorem maxPiBetaDiscrepancy_one (N : ℕ) (η : ℝ) : maxPiBetaDiscrepancy N η 1 = 0 := by
  rw [maxPiBetaDiscrepancy_def]
  have hflt : (Finset.range 1).filter (·.Coprime 1) = {0} := by ext a; simp
  rw [hflt, Finset.sup_singleton]
  have hmod : piBetaMod N η 1 (0 : ℕ) = piBetaCoprime N η 1 := by
    rw [piBetaMod_def, piBetaCoprime_def]
    exact Finset.sum_congr (Finset.ext fun n ↦ by simp [Int.ModEq]) fun _ _ ↦ rfl
  rw [hmod, Nat.totient_one, Nat.cast_one, div_one, sub_self, abs_zero]
  simp

/-- Nonnegativity of `SemiprimeSieve.maxPiBetaDiscrepancy`. -/
theorem maxPiBetaDiscrepancy_nonneg (N : ℕ) (η : ℝ) (q : ℕ) :
    0 ≤ maxPiBetaDiscrepancy N η q :=
  NNReal.coe_nonneg _

private lemma exists_mem_range_coprime_modEq {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hc : IsCoprime a (q : ℤ)) :
    ∃ r ∈ (Finset.range q).filter (·.Coprime q), (r : ℤ) ≡ a [ZMOD q] := by
  have hq_pos : (0 : ℤ) < q := Nat.cast_pos.mpr hq
  let r : ℕ := (a % (q : ℤ)).toNat
  have hr_mod : (r : ℤ) ≡ a [ZMOD q] :=
    Int.toNat_of_nonneg (Int.emod_nonneg a hq_pos.ne') ▸ Int.mod_modEq a q
  refine ⟨r, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := Int.emod_lt_of_pos a hq_pos; omega), ?_⟩, hr_mod⟩
  have hcast : ((r : ℕ) : ZMod q) = (a : ZMod q) := by
    simpa using (ZMod.intCast_eq_intCast_iff (r : ℤ) a q).mpr hr_mod
  rw [← ZMod.isUnit_iff_coprime, hcast]
  rcases hc with ⟨u, v, huv⟩
  have hcast2 := congr_arg (Int.cast : ℤ → ZMod q) huv
  push_cast at hcast2
  rw [ZMod.natCast_self, mul_zero, add_zero, mul_comm] at hcast2
  exact IsUnit.of_mul_eq_one (u : ZMod q) hcast2

private lemma piBetaMod_congr (N : ℕ) (η : ℝ) (q : ℕ) {a b : ℤ} (hab : a ≡ b [ZMOD q]) :
    piBetaMod N η q a = piBetaMod N η q b := by
  rw [piBetaMod_def, piBetaMod_def]
  refine Finset.sum_congr (Finset.ext fun n ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hab⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hab.symm⟩⟩

/-- Every coprime integer residue class $a \in \mathbb{Z}$ with $\gcd(a, q) = 1$ ($q \ge 1$)
satisfies $|\pi_\beta(N; q, a) - \pi_{\beta,q}(N)/\varphi(q)| \le \mathrm{maxPiBetaDiscrepancy}$.
-/
theorem abs_piBetaMod_sub_le_maxPiBetaDiscrepancy (N : ℕ) (η : ℝ) {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hc : IsCoprime a (q : ℤ)) :
    |piBetaMod N η q a - piBetaCoprime N η q / (Nat.totient q : ℝ)| ≤
      maxPiBetaDiscrepancy N η q := by
  obtain ⟨r, hr_mem, hr_mod⟩ := exists_mem_range_coprime_modEq hq hc
  rw [← piBetaMod_congr N η q hr_mod, maxPiBetaDiscrepancy_def]
  have hcoe := NNReal.coe_le_coe.mpr (Finset.le_sup
    (f := fun b : ℕ ↦ Real.toNNReal
      |piBetaMod N η q b - piBetaCoprime N η q / (Nat.totient q : ℝ)|) hr_mem)
  rwa [Real.coe_toNNReal _ (abs_nonneg _)] at hcoe

/-- Maximum coprime residue-class discrepancy
$\max_{(a,q)=1} |\pi^\flat(N; q, a) - \pi^\flat(N)/\varphi(q)|$. -/
noncomputable def maxPiFlatDiscrepancy (N q : ℕ) : ℝ :=
  ((((Finset.range q).filter (·.Coprime q)).sup fun a : ℕ ↦
    Real.toNNReal |(piFlatMod N q a : ℝ) - (piFlat N : ℝ) / (Nat.totient q : ℝ)| : NNReal) : ℝ)

/-- Definitional formula for `SemiprimeSieve.maxPiFlatDiscrepancy`. -/
theorem maxPiFlatDiscrepancy_def (N q : ℕ) :
    maxPiFlatDiscrepancy N q =
      ((((Finset.range q).filter (·.Coprime q)).sup fun a : ℕ ↦
        Real.toNNReal |(piFlatMod N q a : ℝ) - (piFlat N : ℝ) / (Nat.totient q : ℝ)| : NNReal) :
        ℝ) := by
  rfl

/-- At modulus $q = 0$, `SemiprimeSieve.maxPiFlatDiscrepancy` vanishes. -/
@[simp]
theorem maxPiFlatDiscrepancy_zero (N : ℕ) : maxPiFlatDiscrepancy N 0 = 0 := by
  simp [maxPiFlatDiscrepancy_def]

/-- At modulus $q = 1$, `SemiprimeSieve.maxPiFlatDiscrepancy` vanishes. -/
@[simp]
theorem maxPiFlatDiscrepancy_one (N : ℕ) : maxPiFlatDiscrepancy N 1 = 0 := by
  rw [maxPiFlatDiscrepancy_def]
  have hflt : (Finset.range 1).filter (·.Coprime 1) = {0} := by ext a; simp
  rw [hflt, Finset.sup_singleton]
  have hmod : piFlatMod N 1 (0 : ℕ) = piFlat N := by
    rw [piFlatMod_def, piFlat_def]
    congr 1; ext p; simp [Int.ModEq]
  rw [hmod, Nat.totient_one, Nat.cast_one, div_one, sub_self, abs_zero]
  simp

/-- Nonnegativity of `SemiprimeSieve.maxPiFlatDiscrepancy`. -/
theorem maxPiFlatDiscrepancy_nonneg (N q : ℕ) : 0 ≤ maxPiFlatDiscrepancy N q :=
  NNReal.coe_nonneg _

private lemma piFlatMod_congr (N q : ℕ) {a b : ℤ} (hab : a ≡ b [ZMOD q]) :
    piFlatMod N q a = piFlatMod N q b := by
  rw [piFlatMod_def, piFlatMod_def]
  congr 1; ext p
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨h1, hp, h2⟩ ↦ ⟨h1, hp, h2.trans hab⟩,
    fun ⟨h1, hp, h2⟩ ↦ ⟨h1, hp, h2.trans hab.symm⟩⟩

/-- Every coprime integer residue class $a \in \mathbb{Z}$ with $\gcd(a, q) = 1$ ($q \ge 1$)
satisfies $|\pi^\flat(N; q, a) - \pi^\flat(N)/\varphi(q)| \le \mathrm{maxPiFlatDiscrepancy}$. -/
theorem abs_piFlatMod_sub_le_maxPiFlatDiscrepancy (N : ℕ) {q : ℕ} (hq : 1 ≤ q) {a : ℤ}
    (hc : IsCoprime a (q : ℤ)) :
    |(piFlatMod N q a : ℝ) - (piFlat N : ℝ) / (Nat.totient q : ℝ)| ≤
      maxPiFlatDiscrepancy N q := by
  obtain ⟨r, hr_mem, hr_mod⟩ := exists_mem_range_coprime_modEq hq hc
  rw [← piFlatMod_congr N q hr_mod, maxPiFlatDiscrepancy_def]
  have hcoe := NNReal.coe_le_coe.mpr (Finset.le_sup
    (f := fun b : ℕ ↦ Real.toNNReal
      |(piFlatMod N q b : ℝ) - (piFlat N : ℝ) / (Nat.totient q : ℝ)|) hr_mem)
  rwa [Real.coe_toNNReal _ (abs_nonneg _)] at hcoe

/-- Sono's Bombieri--Vinogradov hypothesis $\mathrm{BV}[\theta, E_2]$ for the sifted
$E_2$-minorant $\beta_{N,\eta}$ at level $\theta$. -/
def BombieriVinogradovSemiprime (θ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 4 → ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, 0 < B →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (θ - ε)⌋₊,
        ((ArithmeticFunction.moebius q : ℝ) ^ 2) * maxPiBetaDiscrepancy N η q) ≤
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ B

/-- Definitional formula for `SemiprimeSieve.BombieriVinogradovSemiprime`. -/
theorem bombieriVinogradovSemiprime_def (θ : ℝ) :
    BombieriVinogradovSemiprime θ =
      (∀ η : ℝ, 0 < η → η < 1 / 4 → ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, 0 < B →
        ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
          (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (θ - ε)⌋₊,
            ((ArithmeticFunction.moebius q : ℝ) ^ 2) * maxPiBetaDiscrepancy N η q) ≤
            C * (N : ℝ) / (Real.log (N : ℝ)) ^ B) := by
  rfl

/-- Unfolding characterization of `SemiprimeSieve.BombieriVinogradovSemiprime`. -/
@[simp, grind =]
theorem bombieriVinogradovSemiprime_iff (θ : ℝ) :
    BombieriVinogradovSemiprime θ ↔
      ∀ η : ℝ, 0 < η → η < 1 / 4 → ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, 0 < B →
        ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
          (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (θ - ε)⌋₊,
            ((ArithmeticFunction.moebius q : ℝ) ^ 2) * maxPiBetaDiscrepancy N η q) ≤
            C * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
  rfl

/-- Monotonicity of $\mathrm{BV}[\theta, E_2]$ in the distribution level $\theta$. -/
theorem BombieriVinogradovSemiprime.mono {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂)
    (h₂ : BombieriVinogradovSemiprime θ₂) : BombieriVinogradovSemiprime θ₁ := by
  intro η hη₀ hη₁ ε hε B hB
  obtain ⟨C, hC, hbound⟩ := h₂ η hη₀ hη₁ (ε + (θ₂ - θ₁)) (by linarith) B hB
  refine ⟨C, hC, fun N hN ↦ ?_⟩
  have hsub : θ₂ - (ε + (θ₂ - θ₁)) = θ₁ - ε := by ring
  rw [hsub] at hbound
  exact hbound N hN

/-- Sono's dyadic Bombieri--Vinogradov hypothesis $\mathrm{BV}[\theta, \mathcal{P}]$ for primes
at level $\theta$. -/
def BombieriVinogradovPrimes (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, 0 < B →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (θ - ε)⌋₊,
        ((ArithmeticFunction.moebius q : ℝ) ^ 2) * maxPiFlatDiscrepancy N q) ≤
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ B

/-- Definitional formula for `SemiprimeSieve.BombieriVinogradovPrimes`. -/
theorem bombieriVinogradovPrimes_def (θ : ℝ) :
    BombieriVinogradovPrimes θ =
      (∀ ε : ℝ, 0 < ε → ∀ B : ℝ, 0 < B →
        ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
          (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (θ - ε)⌋₊,
            ((ArithmeticFunction.moebius q : ℝ) ^ 2) * maxPiFlatDiscrepancy N q) ≤
            C * (N : ℝ) / (Real.log (N : ℝ)) ^ B) := by
  rfl

/-- Unfolding characterization of `SemiprimeSieve.BombieriVinogradovPrimes`. -/
@[simp, grind =]
theorem bombieriVinogradovPrimes_iff (θ : ℝ) :
    BombieriVinogradovPrimes θ ↔
      ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, 0 < B →
        ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
          (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (θ - ε)⌋₊,
            ((ArithmeticFunction.moebius q : ℝ) ^ 2) * maxPiFlatDiscrepancy N q) ≤
            C * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
  rfl

/-- Monotonicity of $\mathrm{BV}[\theta, \mathcal{P}]$ in the distribution level $\theta$. -/
theorem BombieriVinogradovPrimes.mono {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂)
    (h₂ : BombieriVinogradovPrimes θ₂) : BombieriVinogradovPrimes θ₁ := by
  intro ε hε B hB
  obtain ⟨C, hC, hbound⟩ := h₂ (ε + (θ₂ - θ₁)) (by linarith) B hB
  refine ⟨C, hC, fun N hN ↦ ?_⟩
  have hsub : θ₂ - (ε + (θ₂ - θ₁)) = θ₁ - ε := by ring
  rw [hsub] at hbound
  exact hbound N hN

end MinorantAndBV

/-! ### Admissible $k$-tuples and the $W$-trick -/

section AdmissibleAndWTrick

/-- A $k$-tuple $h : \mathrm{Fin}\,k \to \mathbb{Z}$ is *admissible* if its entries are
distinct and its image modulo every prime $p$ omits at least one residue class. -/
def IsAdmissibleTuple {k : ℕ} (h : Fin k → ℤ) : Prop :=
  Function.Injective h ∧ ∀ p : ℕ, p.Prime →
    (Finset.univ.image (fun m : Fin k ↦ (h m : ZMod p))).card < p

/-- Definitional formula for `SemiprimeSieve.IsAdmissibleTuple`. -/
theorem isAdmissibleTuple_def {k : ℕ} (h : Fin k → ℤ) :
    IsAdmissibleTuple h =
      (Function.Injective h ∧ ∀ p : ℕ, p.Prime →
        (Finset.univ.image (fun m : Fin k ↦ (h m : ZMod p))).card < p) := by
  rfl

/-- Unfolding characterization of `SemiprimeSieve.IsAdmissibleTuple`. -/
@[simp, grind =]
theorem isAdmissibleTuple_iff {k : ℕ} (h : Fin k → ℤ) :
    IsAdmissibleTuple h ↔
      Function.Injective h ∧ ∀ p : ℕ, p.Prime →
        (Finset.univ.image (fun m : Fin k ↦ (h m : ZMod p))).card < p := by
  rfl

/-- The diameter $\mathrm{diam}(\mathcal{H}) = \max_{i,j} |h_i - h_j|$ of an integer tuple. -/
def tupleDiam {k : ℕ} (h : Fin k → ℤ) : ℕ :=
  (Finset.univ ×ˢ Finset.univ).sup (fun ij : Fin k × Fin k ↦ (h ij.1 - h ij.2).natAbs)

/-- Definitional formula for `SemiprimeSieve.tupleDiam`. -/
theorem tupleDiam_def {k : ℕ} (h : Fin k → ℤ) :
    tupleDiam h =
      (Finset.univ ×ˢ Finset.univ).sup (fun ij : Fin k × Fin k ↦ (h ij.1 - h ij.2).natAbs) := by
  rfl

/-- Every pairwise distance $|h_i - h_j|$ is bounded above by `SemiprimeSieve.tupleDiam h`. -/
theorem natAbs_sub_le_tupleDiam {k : ℕ} (h : Fin k → ℤ) (i j : Fin k) :
    (h i - h j).natAbs ≤ tupleDiam h := by
  rw [tupleDiam_def]
  have hmem : (i, j) ∈ (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩
  exact Finset.le_sup (f := fun ij : Fin k × Fin k ↦ (h ij.1 - h ij.2).natAbs) hmem

/-- For $2 \le k$, `SemiprimeSieve.tupleDiam h` coincides with $\max_{i < j} |h_i - h_j|$. -/
theorem tupleDiam_eq_sup_lt {k : ℕ} (_hk : 2 ≤ k) (h : Fin k → ℤ) :
    tupleDiam h =
      ((Finset.univ ×ˢ Finset.univ).filter (fun ij : Fin k × Fin k ↦ ij.1 < ij.2)).sup
        (fun ij : Fin k × Fin k ↦ (h ij.1 - h ij.2).natAbs) := by
  rw [tupleDiam_def]
  refine le_antisymm ?_ (Finset.sup_mono (Finset.filter_subset _ _))
  refine Finset.sup_le fun ij _ ↦ ?_
  rcases lt_trichotomy ij.1 ij.2 with hlt | heq | hgt
  · have hmem : (ij.1, ij.2) ∈
        (Finset.univ ×ˢ Finset.univ).filter (fun xy : Fin k × Fin k ↦ xy.1 < xy.2) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ ij.1, Finset.mem_univ ij.2⟩, hlt⟩
    exact Finset.le_sup (f := fun xy : Fin k × Fin k ↦ (h xy.1 - h xy.2).natAbs) hmem
  · simp [heq]
  · have hswap : (h ij.1 - h ij.2).natAbs = (h ij.2 - h ij.1).natAbs := by
      rw [← Int.natAbs_neg, neg_sub]
    rw [hswap]
    have hmem : (ij.2, ij.1) ∈
        (Finset.univ ×ˢ Finset.univ).filter (fun xy : Fin k × Fin k ↦ xy.1 < xy.2) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ ij.2, Finset.mem_univ ij.1⟩, hgt⟩
    exact Finset.le_sup (f := fun xy : Fin k × Fin k ↦ (h xy.1 - h xy.2).natAbs) hmem

/-- The $W$-trick prime cutoff $D_0(N) = \log\log\log N$. -/
noncomputable def wTrickCutoff (N : ℕ) : ℝ :=
  Real.log (Real.log (Real.log (N : ℝ)))

/-- Definitional formula for `SemiprimeSieve.wTrickCutoff`. -/
theorem wTrickCutoff_def (N : ℕ) :
    wTrickCutoff N = Real.log (Real.log (Real.log (N : ℝ))) := by
  rfl

/-- The $W$-trick modulus $W(N) = \prod_{p \le \lfloor \log\log\log N \rfloor_+} p$. -/
noncomputable def wTrickModulus (N : ℕ) : ℕ :=
  ((Finset.Icc 1 ⌊wTrickCutoff N⌋₊).filter Nat.Prime).prod id

/-- Definitional formula for `SemiprimeSieve.wTrickModulus`. -/
theorem wTrickModulus_def (N : ℕ) :
    wTrickModulus N = ((Finset.Icc 1 ⌊wTrickCutoff N⌋₊).filter Nat.Prime).prod id := by
  rfl

/-- The $W$-trick modulus is always positive. -/
theorem wTrickModulus_pos (N : ℕ) : 0 < wTrickModulus N := by
  rw [wTrickModulus_def]
  exact Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp hp).2.pos

/-- Euler's totient of the $W$-trick modulus is always positive. -/
theorem totient_wTrickModulus_pos (N : ℕ) : 0 < Nat.totient (wTrickModulus N) :=
  Nat.totient_pos.mpr (wTrickModulus_pos N)

/-- The $W$-trick modulus is squarefree. -/
theorem squarefree_wTrickModulus (N : ℕ) : Squarefree (wTrickModulus N) := by
  rw [wTrickModulus_def]
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq ↦ ?_) fun p hp ↦ ?_
  · have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
    have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes hp_pr hq_pr).mpr hpq)
  · exact (Finset.mem_filter.mp hp).2.squarefree

private lemma exists_coprime_prime {k : ℕ} {h : Fin k → ℤ} (hh : IsAdmissibleTuple h)
    {p : ℕ} (hp : p.Prime) :
    ∃ b : ℤ, ∀ m : Fin k, IsCoprime (b + h m) (p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  let posImg : Finset (ZMod p) := Finset.univ.image (fun m : Fin k ↦ (h m : ZMod p))
  let img : Finset (ZMod p) := posImg.image (fun x : ZMod p ↦ -x)
  have hcard : img.card < Fintype.card (ZMod p) := by
    rw [Finset.card_image_of_injective posImg neg_injective, ZMod.card p]
    exact hh.2 p hp
  have hne : img ≠ Finset.univ := fun hEq ↦ by
    rw [hEq, Finset.card_univ] at hcard
    exact lt_irrefl _ hcard
  obtain ⟨c, _, hc_not⟩ : ∃ c ∈ (Finset.univ : Finset (ZMod p)), c ∉ img := by
    by_contra! hsub
    exact hne (Finset.eq_univ_of_forall fun x ↦ hsub x (Finset.mem_univ x))
  refine ⟨(c.val : ℤ), fun m ↦ ?_⟩
  refine ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr ?_).symm
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hzero
  apply hc_not
  rw [Finset.mem_image]
  refine ⟨(h m : ZMod p), Finset.mem_image_of_mem _ (Finset.mem_univ m), ?_⟩
  push_cast at hzero
  rw [ZMod.natCast_zmod_val] at hzero
  exact (eq_neg_of_add_eq_zero_left hzero).symm

private lemma exists_coprime_finset_prod {k : ℕ} {h : Fin k → ℤ} (hh : IsAdmissibleTuple h)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ ν₀ : ℤ, ∀ m : Fin k, IsCoprime (ν₀ + h m) ((S.prod id : ℕ) : ℤ) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ ↦ by simp [isCoprime_one_right]⟩
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    obtain ⟨a, ha⟩ := ih fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨b, hb⟩ := exists_coprime_prime hh hp
    let M : ℕ := S.prod id
    have hcop_nat : M.Coprime p :=
      Nat.Coprime.prod_left fun q hq ↦
        (Nat.coprime_primes (hS q (Finset.mem_insert_of_mem hq)) hp).mpr
          (fun hqp ↦ hpS (hqp ▸ hq))
    obtain ⟨u, v, huv⟩ : IsCoprime (M : ℤ) (p : ℤ) := hcop_nat.isCoprime
    refine ⟨b * u * (M : ℤ) + a * v * (p : ℤ), fun m ↦ ?_⟩
    rw [Finset.prod_insert hpS, id_eq, Nat.cast_mul]
    refine IsCoprime.mul_right ?_ ?_
    · have hrel : b * u * (M : ℤ) + a * v * (p : ℤ) + h m =
          (b + h m) + (a - b) * v * (p : ℤ) := by
        linear_combination b * huv
      rw [hrel]
      exact (IsCoprime.add_mul_right_left_iff (z := (a - b) * v)).mpr (hb m)
    · have hrel : b * u * (M : ℤ) + a * v * (p : ℤ) + h m =
          (a + h m) + (b - a) * u * (M : ℤ) := by
        linear_combination a * huv
      rw [hrel]
      exact (IsCoprime.add_mul_right_left_iff (z := (b - a) * u)).mpr (ha m)

/-- By the Chinese Remainder Theorem, for every admissible $k$-tuple $h$ and every $N \in
\mathbb{N}$, there exists an integer residue $\nu_0$ such that $\gcd(\nu_0 + h_m, W(N)) = 1$ for
every $m \in \mathrm{Fin}\,k$. -/
theorem IsAdmissibleTuple.exists_coprime_wTrickModulus {k : ℕ} {h : Fin k → ℤ}
    (hh : IsAdmissibleTuple h) (N : ℕ) :
    ∃ ν₀ : ℤ, ∀ m : Fin k, IsCoprime (ν₀ + h m) (wTrickModulus N : ℤ) := by
  rw [wTrickModulus_def]
  exact exists_coprime_finset_prod hh _ fun _ hp ↦ (Finset.mem_filter.mp hp).2

end AdmissibleAndWTrick

end SemiprimeSieve
