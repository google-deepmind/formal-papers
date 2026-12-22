module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
import PaperLib.NumberTheory.Sieve.SelbergMultiplicative
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sieve Upper Bound for Integers with Even Valuation at Primes Congruent to $2 \pmod 3$

Positive integers whose $r$-adic valuation $\nu_r(n)$ is even at every prime $r \equiv 2 \pmod 3$
are precisely the positive norms of Eisenstein integers in $\mathbb{Z}[\omega]$ (equivalently, the
positive integers represented by the binary quadratic form $x^2 + x y + y^2$). Following Landau
(1908) and Serre, *Divisibilité de certaines fonctions arithmétiques*, Enseign. Math. (2) 22
(1976), 227--260, every such integer factors as $n = d^2 m$ where $m$ has no prime divisor
$r \equiv 2 \pmod 3$. Combining Selberg's $\Lambda^2$ upper-bound sieve with the unconditional
reciprocal-prime asymptotic for $p \equiv 1 \pmod 3$ yields the $O(N / \sqrt{\log N})$ upper bound
for both the sifted set and the full even-valuation counting set up to $N$, whence the set has
natural density zero.

## Main declarations

- **Valuation predicate and counting sets**: `Nat.HasEvenModThreeVal`,
  `Nat.hasEvenModThreeVal_def`, `Nat.hasEvenModThreeVal_iff_primeFactors`,
  `Nat.hasEvenModThreeVal_iff`, `Nat.instDecidablePredHasEvenModThreeVal`,
  `Nat.HasEvenModThreeVal.one`, `Nat.HasEvenModThreeVal.mul`, `Nat.HasEvenModThreeVal.sq`,
  `Nat.noModThreeTwoPrimeSet`, `Nat.noModThreeTwoPrimeSet_def`, `Nat.mem_noModThreeTwoPrimeSet`,
  `Nat.noModThreeTwoPrimeSet_zero`, `Nat.noModThreeTwoPrimeSet_mono`,
  `Nat.card_noModThreeTwoPrimeSet_le`, `Nat.evenModThreePrimeValSet`,
  `Nat.evenModThreePrimeValSet_def`, `Nat.mem_evenModThreePrimeValSet`,
  `Nat.mem_evenModThreePrimeValSet_iff_hasEvenModThreeVal`, `Nat.evenModThreePrimeValSet_zero`,
  `Nat.evenModThreePrimeValSet_mono`, `Nat.noModThreeTwoPrimeSet_subset_evenModThreePrimeValSet`,
  `Nat.card_evenModThreePrimeValSet_le`.
- **Square-part decomposition**: `Nat.HasEvenModThreeVal.exists_eq_sq_mul_no_mod_three_two`,
  `Nat.card_evenModThreePrimeValSet_le_sum_sq_div`.
- **Selberg sieve and asymptotic upper bounds**: `Nat.exists_card_noModThreeTwoPrimeSet_le`,
  `Nat.exists_card_evenModThreePrimeValSet_le`, `Nat.isBigO_card_noModThreeTwoPrimeSet`,
  `Nat.isBigO_card_evenModThreePrimeValSet`, `Nat.tendsto_card_evenModThreePrimeValSet_div`.

## References

* Hannah Lang, Hamilton Wan, Nancy Xu, *Distributions of hook lengths divisible by two or
  three*, arXiv:2207.06486 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Nat

/-! ### Valuation predicate and finite counting sets -/

/-- A positive integer $n$ satisfies `Nat.HasEvenModThreeVal n` if every prime
$r \equiv 2 \pmod 3$ divides $n$ to an even exponent $\nu_r(n)$. -/
def HasEvenModThreeVal (n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ r : ℕ, r.Prime → r % 3 = 2 → Even (n.factorization r)

/-- Definitional characterization of `Nat.HasEvenModThreeVal`. -/
theorem hasEvenModThreeVal_def (n : ℕ) :
    HasEvenModThreeVal n ↔ n ≠ 0 ∧ ∀ r : ℕ, r.Prime → r % 3 = 2 → Even (n.factorization r) := by
  rfl

/-- Finite prime-factor characterization of `Nat.HasEvenModThreeVal`. -/
theorem hasEvenModThreeVal_iff_primeFactors {n : ℕ} :
    HasEvenModThreeVal n ↔
      n ≠ 0 ∧ ∀ r ∈ n.primeFactors, r % 3 = 2 → 2 ∣ n.factorization r := by
  rw [hasEvenModThreeVal_def]
  refine and_congr_right fun hn0 ↦ ⟨fun h r hr hr2 ↦
    even_iff_two_dvd.mp (h r (Nat.prime_of_mem_primeFactors hr) hr2), fun h r hr hr2 ↦ ?_⟩
  by_cases hdvd : r ∣ n
  · exact even_iff_two_dvd.mpr (h r (Nat.mem_primeFactors.mpr ⟨hr, hdvd, hn0⟩) hr2)
  · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]; exact Even.zero

/-- Constructive decidability of `Nat.HasEvenModThreeVal` via prime factors. -/
instance instDecidablePredHasEvenModThreeVal : DecidablePred HasEvenModThreeVal :=
  fun _ ↦ decidable_of_iff' _ hasEvenModThreeVal_iff_primeFactors

/-- Positivity-normalized characterization of `Nat.HasEvenModThreeVal`. -/
theorem hasEvenModThreeVal_iff {n : ℕ} :
    HasEvenModThreeVal n ↔ 1 ≤ n ∧ ∀ r : ℕ, r.Prime → r % 3 = 2 → Even (n.factorization r) := by
  rw [hasEvenModThreeVal_def, Nat.one_le_iff_ne_zero]

/-- The integer $1$ has even $r$-adic valuation ($0$) at every prime $r \equiv 2 \pmod 3$. -/
theorem HasEvenModThreeVal.one : HasEvenModThreeVal 1 := ⟨one_ne_zero, fun _ _ _ ↦ by simp⟩

/-- Multiplicative closure of `Nat.HasEvenModThreeVal`. -/
theorem HasEvenModThreeVal.mul {a b : ℕ} (ha : HasEvenModThreeVal a) (hb : HasEvenModThreeVal b) :
    HasEvenModThreeVal (a * b) := by
  refine ⟨mul_ne_zero ha.1 hb.1, fun r hr hr2 ↦ ?_⟩
  rw [Nat.factorization_mul ha.1 hb.1, FunLike.coe_add, Pi.add_apply]
  exact (ha.2 r hr hr2).add (hb.2 r hr hr2)

/-- Every nonzero square $d^2$ satisfies `Nat.HasEvenModThreeVal`. -/
theorem HasEvenModThreeVal.sq {d : ℕ} (hd : d ≠ 0) : HasEvenModThreeVal (d ^ 2) := by
  refine ⟨pow_ne_zero 2 hd, fun r _ _ ↦ ?_⟩
  rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact even_two_mul _

/-- Finite set of integers $n \in [1, N]$ having no prime factor $r \equiv 2 \pmod 3$. -/
def noModThreeTwoPrimeSet (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n ↦ ∀ r ∈ n.primeFactors, r % 3 ≠ 2

/-- Definitional unfolding of `Nat.noModThreeTwoPrimeSet`. -/
theorem noModThreeTwoPrimeSet_def (N : ℕ) :
    noModThreeTwoPrimeSet N =
      (Finset.Icc 1 N).filter fun n ↦ ∀ r ∈ n.primeFactors, r % 3 ≠ 2 := by rfl

/-- Membership characterization of `Nat.noModThreeTwoPrimeSet`. -/
@[simp, grind =]
theorem mem_noModThreeTwoPrimeSet {N n : ℕ} :
    n ∈ noModThreeTwoPrimeSet N ↔
      1 ≤ n ∧ n ≤ N ∧ ∀ r : ℕ, r.Prime → r % 3 = 2 → ¬ r ∣ n := by
  rw [noModThreeTwoPrimeSet_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]
  refine and_congr_right fun hn1 ↦ and_congr_right fun _ ↦ ?_
  have hn0 : n ≠ 0 := by omega
  exact ⟨fun h r hr hr2 hdvd ↦ h r (Nat.mem_primeFactors.mpr ⟨hr, hdvd, hn0⟩) hr2,
    fun h r hr hr2 ↦ h r (Nat.prime_of_mem_primeFactors hr) hr2 (Nat.dvd_of_mem_primeFactors hr)⟩

/-- At $N = 0$, `Nat.noModThreeTwoPrimeSet` is empty. -/
@[simp, grind =]
theorem noModThreeTwoPrimeSet_zero : noModThreeTwoPrimeSet 0 = ∅ := by
  ext n; simp only [mem_noModThreeTwoPrimeSet, Finset.notMem_empty, iff_false]; omega

/-- Monotonicity of `Nat.noModThreeTwoPrimeSet`. -/
theorem noModThreeTwoPrimeSet_mono {M N : ℕ} (h : M ≤ N) :
    noModThreeTwoPrimeSet M ⊆ noModThreeTwoPrimeSet N := fun _ hn ↦ by
  rcases mem_noModThreeTwoPrimeSet.mp hn with ⟨h1, hM, hpr⟩
  exact mem_noModThreeTwoPrimeSet.mpr ⟨h1, hM.trans h, hpr⟩

/-- Trivial cardinality bound `#(noModThreeTwoPrimeSet N) ≤ N`. -/
theorem card_noModThreeTwoPrimeSet_le (N : ℕ) : (noModThreeTwoPrimeSet N).card ≤ N :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- Finite set of integers $n \in [1, N]$ whose $r$-adic valuation is even at all primes
$r \equiv 2 \pmod 3$. -/
def evenModThreePrimeValSet (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n ↦ ∀ r ∈ n.primeFactors, r % 3 = 2 → 2 ∣ n.factorization r

/-- Definitional unfolding of `Nat.evenModThreePrimeValSet`. -/
theorem evenModThreePrimeValSet_def (N : ℕ) :
    evenModThreePrimeValSet N = (Finset.Icc 1 N).filter
      fun n ↦ ∀ r ∈ n.primeFactors, r % 3 = 2 → 2 ∣ n.factorization r := by rfl

/-- Equivalence between `Nat.evenModThreePrimeValSet` membership and `Nat.HasEvenModThreeVal`. -/
theorem mem_evenModThreePrimeValSet_iff_hasEvenModThreeVal {N n : ℕ} :
    n ∈ evenModThreePrimeValSet N ↔ n ≤ N ∧ HasEvenModThreeVal n := by
  rw [evenModThreePrimeValSet_def, Finset.mem_filter, Finset.mem_Icc,
    hasEvenModThreeVal_iff_primeFactors]
  constructor
  · rintro ⟨⟨hn1, hnN⟩, hpf⟩
    exact ⟨hnN, by omega, hpf⟩
  · rintro ⟨hnN, hn0, hpf⟩
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hn0, hnN⟩, hpf⟩

/-- Membership characterization of `Nat.evenModThreePrimeValSet`. -/
@[simp, grind =]
theorem mem_evenModThreePrimeValSet {N n : ℕ} :
    n ∈ evenModThreePrimeValSet N ↔
      1 ≤ n ∧ n ≤ N ∧ ∀ r : ℕ, r.Prime → r % 3 = 2 → Even (n.factorization r) := by
  rw [mem_evenModThreePrimeValSet_iff_hasEvenModThreeVal, hasEvenModThreeVal_iff]
  tauto

/-- At $N = 0$, `Nat.evenModThreePrimeValSet` is empty. -/
@[simp, grind =]
theorem evenModThreePrimeValSet_zero : evenModThreePrimeValSet 0 = ∅ := by
  ext n; simp only [mem_evenModThreePrimeValSet, Finset.notMem_empty, iff_false]; omega

/-- Monotonicity of `Nat.evenModThreePrimeValSet`. -/
theorem evenModThreePrimeValSet_mono {M N : ℕ} (h : M ≤ N) :
    evenModThreePrimeValSet M ⊆ evenModThreePrimeValSet N := fun _ hn ↦ by
  rcases mem_evenModThreePrimeValSet.mp hn with ⟨h1, hM, hpr⟩
  exact mem_evenModThreePrimeValSet.mpr ⟨h1, hM.trans h, hpr⟩

/-- Every integer in `Nat.noModThreeTwoPrimeSet N` lies in `Nat.evenModThreePrimeValSet N`. -/
theorem noModThreeTwoPrimeSet_subset_evenModThreePrimeValSet (N : ℕ) :
    noModThreeTwoPrimeSet N ⊆ evenModThreePrimeValSet N := fun _ hn ↦ by
  rcases mem_noModThreeTwoPrimeSet.mp hn with ⟨h1, hN, hpr⟩
  refine mem_evenModThreePrimeValSet.mpr ⟨h1, hN, fun r hr hr2 ↦ ?_⟩
  rw [Nat.factorization_eq_zero_of_not_dvd (hpr r hr hr2)]
  exact Even.zero

/-- Trivial cardinality bound `#(evenModThreePrimeValSet N) ≤ N`. -/
theorem card_evenModThreePrimeValSet_le (N : ℕ) : (evenModThreePrimeValSet N).card ≤ N :=
  (Finset.card_filter_le _ _).trans (by simp)

/-! ### Square-part and sifted-part decomposition -/

/-- Every integer satisfying `Nat.HasEvenModThreeVal` factors as $n = d^2 m$ with $d, m \ge 1$ and
$m$ free of prime factors $r \equiv 2 \pmod 3$. -/
theorem HasEvenModThreeVal.exists_eq_sq_mul_no_mod_three_two {n : ℕ} (hn : HasEvenModThreeVal n) :
    ∃ d m : ℕ, 1 ≤ d ∧ 1 ≤ m ∧ n = d ^ 2 * m ∧ ∀ r : ℕ, r.Prime → r % 3 = 2 → ¬ r ∣ m := by
  let P₂ := n.primeFactors.filter fun r ↦ r % 3 = 2
  let P₁ := n.primeFactors.filter fun r ↦ ¬ r % 3 = 2
  let d := ∏ r ∈ P₂, r ^ (n.factorization r / 2)
  let m := ∏ r ∈ P₁, r ^ n.factorization r
  have hd1 : 1 ≤ d := Finset.prod_pos fun _ hr ↦ pow_pos
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos _
  have hm1 : 1 ≤ m := Finset.prod_pos fun _ hr ↦ pow_pos
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos _
  have hd_sq : d ^ 2 = ∏ r ∈ P₂, r ^ n.factorization r := by
    dsimp [d]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rcases Finset.mem_filter.mp hr with ⟨hr_pf, hr2⟩
    have hev := hn.2 r (Nat.prime_of_mem_primeFactors hr_pf) hr2
    rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp hev)]
  have hmul : d ^ 2 * m = n := by
    rw [hd_sq]
    dsimp [m, P₂, P₁]
    rw [Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun r ↦ r % 3 = 2)
      (fun r ↦ r ^ n.factorization r)]
    exact (Nat.prod_primeFactors_pow_factorization hn.1).symm
  refine ⟨d, m, hd1, hm1, hmul.symm, fun q hq hq2 hqm ↦ ?_⟩
  rcases (hq.prime.dvd_finsetProd_iff _).mp hqm with ⟨r, hrP₁, hqr_pow⟩
  rcases Finset.mem_filter.mp hrP₁ with ⟨hr_pf, hr_ne2⟩
  have hqr := hq.dvd_of_dvd_pow hqr_pow
  have hqe : q = r := ((Nat.dvd_prime (Nat.prime_of_mem_primeFactors hr_pf)).mp hqr).resolve_left
    hq.ne_one
  exact hr_ne2 (hqe ▸ hq2)

/-- Square-part decomposition bound:
`#(evenModThreePrimeValSet N) ≤ ∑_{1 ≤ d ≤ √N} #(noModThreeTwoPrimeSet (N / d^2))`. -/
theorem card_evenModThreePrimeValSet_le_sum_sq_div (N : ℕ) :
    (evenModThreePrimeValSet N).card ≤
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt N), (noModThreeTwoPrimeSet (N / d ^ 2)).card := by
  let S := (Finset.Icc 1 (Nat.sqrt N)).sigma fun d ↦ noModThreeTwoPrimeSet (N / d ^ 2)
  let pairMul : (Σ _ : ℕ, ℕ) → ℕ := fun p ↦ p.1 ^ 2 * p.2
  have hsub : evenModThreePrimeValSet N ⊆ S.image pairMul := fun n hn ↦ by
    rcases mem_evenModThreePrimeValSet_iff_hasEvenModThreeVal.mp hn with ⟨hnN, hval⟩
    rcases hval.exists_eq_sq_mul_no_mod_three_two with ⟨d, m, hd1, hm1, hn_eq, hm_no⟩
    have hd_sq_le : d * d ≤ n := by rw [hn_eq]; nlinarith
    have hd_sqrt : d ≤ Nat.sqrt N := Nat.le_sqrt.mpr (hd_sq_le.trans hnN)
    have hm_div : m ≤ N / d ^ 2 :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
    exact Finset.mem_image.mpr ⟨⟨d, m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_sqrt⟩,
      mem_noModThreeTwoPrimeSet.mpr ⟨hm1, hm_div, hm_no⟩⟩, hn_eq.symm⟩
  calc (evenModThreePrimeValSet N).card
      ≤ (S.image pairMul).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = ∑ d ∈ Finset.Icc 1 (Nat.sqrt N), (noModThreeTwoPrimeSet (N / d ^ 2)).card :=
      Finset.card_sigma _ _

/-! ### Elementary telescoping and logarithm estimates -/

private lemma sum_Icc_inv_mul_pred_le {a b : ℕ} (ha : 2 ≤ a) :
    (∑ k ∈ Finset.Icc a b, 1 / (((k : ℝ) - 1) * (k : ℝ))) ≤ 1 / ((a : ℝ) - 1) := by
  have ha1_pos : (0 : ℝ) < (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  by_cases hab : a ≤ b
  · have htel : ∀ m : ℕ, a ≤ m →
        (∑ k ∈ Finset.Icc a m, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ))) =
          1 / ((a : ℝ) - 1) - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ k _ ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        push_cast
        ring
    have heq : (∑ k ∈ Finset.Icc a b, 1 / (((k : ℝ) - 1) * (k : ℝ))) =
        ∑ k ∈ Finset.Icc a b, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast ha.trans (Finset.mem_Icc.mp hk).1
      field_simp [show (k : ℝ) - 1 ≠ 0 by linarith, show (k : ℝ) ≠ 0 by linarith]
      ring
    rw [heq, htel b hab]
    linarith [show (0 : ℝ) ≤ 1 / (b : ℝ) by positivity]
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]
    exact (_root_.div_pos one_pos ha1_pos).le

private lemma sum_Icc_inv_sq_tail_le {B S : ℕ} (hB : 1 ≤ B) :
    (∑ d ∈ Finset.Icc (B + 1) S, 1 / (d : ℝ) ^ 2) ≤ 1 / (B : ℝ) := by
  refine (Finset.sum_le_sum fun d hd ↦ ?_).trans
    ((sum_Icc_inv_mul_pred_le (a := B + 1) (b := S) (by omega)).trans_eq
      (by push_cast; ring))
  have hd2 : (2 : ℝ) ≤ d := by
    have : B + 1 ≤ d := (Finset.mem_Icc.mp hd).1
    exact_mod_cast (by omega : 2 ≤ d)
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hdp : (0 : ℝ) < d := by linarith
  exact one_div_le_one_div_of_le (mul_pos hd1 hdp) (by nlinarith)

private lemma sum_Icc_one_inv_sq_le_two (B : ℕ) :
    (∑ d ∈ Finset.Icc 1 B, 1 / (d : ℝ) ^ 2) ≤ 2 := by
  by_cases hB : 1 ≤ B
  · have hsplit : Finset.Icc 1 B = insert 1 (Finset.Icc 2 B) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail := sum_Icc_inv_sq_tail_le (B := 1) (S := B) le_rfl
    norm_num at htail ⊢
    linarith
  · rw [Finset.Icc_eq_empty hB, Finset.sum_empty]
    norm_num

private lemma exp_exp_one_le_and_three_le_log {z : ℕ} (hz : 27 ≤ z) :
    Real.exp (Real.exp 1) ≤ (z : ℝ) ∧ (3 : ℝ) ≤ Real.log (z : ℝ) := by
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he3 : Real.exp 3 < 27 := by
    have hadd : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [hadd]
    nlinarith [sq_nonneg (Real.exp 1)]
  have hz27 : (27 : ℝ) ≤ z := by exact_mod_cast hz
  have he3_z : Real.exp 3 ≤ (z : ℝ) := he3.le.trans hz27
  refine ⟨(Real.exp_le_exp.mpr he1.le).trans he3_z, ?_⟩
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 3) he3_z

private lemma log_pos_of_two_le_nat {M : ℕ} (hM : 2 ≤ M) : 0 < Real.log (M : ℝ) :=
  Real.log_pos (by exact_mod_cast hM)

private lemma sqrt_log_le_sqrt_nat {M : ℕ} (hM : 2 ≤ M) :
    Real.sqrt (Real.log (M : ℝ)) ≤ Real.sqrt (M : ℝ) := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  exact Real.sqrt_le_sqrt ((Real.log_le_sub_one_of_pos hMp).trans (by linarith))

private lemma card_filter_dvd_Icc (M : ℕ) {d : ℕ} (hd : 0 < d) :
    ((Finset.Icc 1 M).filter (d ∣ ·)).card = M / d := by
  have hcard : (Finset.Icc 1 (M / d)).card = M / d := by simp
  rw [← hcard]
  refine (Finset.card_bij (fun k _ ↦ k * d)
    (fun k hk ↦ ?_) (fun _ _ _ _ heq ↦ Nat.mul_right_cancel hd heq) (fun n hn ↦ ?_)).symm
  · rcases Finset.mem_Icc.mp hk with ⟨hk1, hkM⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hk1 hd,
      (Nat.le_div_iff_mul_le hd).mp hkM⟩, dvd_mul_left d k⟩
  · rcases Finset.mem_filter.mp hn with ⟨hnIcc, k, rfl⟩
    rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnM⟩
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hd).mpr (by linarith)⟩,
      mul_comm k d⟩
    exact Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hn1

/-! ### Complementary Euler product bound and Selberg sieve on `noModThreeTwoPrimeSet` -/

private lemma exists_inv_prod_primes_not_mod_three_two_le :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℕ, 27 ≤ z →
      (∏ p ∈ (Finset.Icc 1 z).filter (fun p ↦ p.Prime ∧ p % 3 ≠ 2),
        (1 - 1 / (p : ℝ)))⁻¹ ≤ K * Real.sqrt (Real.log (z : ℝ)) := by
  obtain ⟨C₀, hC₀, hprog⟩ := Nat.exists_abs_sum_inv_primesCongrOne_sub_le 1 one_pos
  let L : ℝ := 1 + 1 / 3 + C₀ * (1 + Real.log 3) / 2
  refine ⟨Real.exp L, Real.exp_pos L, fun z hz ↦ ?_⟩
  let S := (Finset.Icc 1 z).filter fun p ↦ p.Prime ∧ p % 3 ≠ 2
  rcases exp_exp_one_le_and_three_le_log hz with ⟨hz_ee, hz_log3⟩
  have hprod_exp : (∏ p ∈ S, (1 - 1 / (p : ℝ)))⁻¹ ≤
      Real.exp (∑ p ∈ S, 1 / ((p : ℝ) - 1)) := by
    rw [← Finset.prod_inv_distrib]
    refine (Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)).trans_eq (Real.exp_sum S _).symm
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.two_le
      have h1 : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
        linarith [one_div_le_one_div_of_le two_pos hp2]
      exact inv_nonneg.mpr h1.le
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.two_le
      have hrew : (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
        ring
      rw [hrew]
      linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 1))]
  have hsplit_sum : (∑ p ∈ S, 1 / ((p : ℝ) - 1)) =
      (∑ p ∈ S, 1 / (p : ℝ)) + ∑ p ∈ S, 1 / (((p : ℝ) - 1) * (p : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.two_le
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    ring
  have hquad_le : (∑ p ∈ S, 1 / (((p : ℝ) - 1) * (p : ℝ))) ≤ 1 := by
    have hsub : S ⊆ Finset.Icc 2 z := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpIcc, hpr, _⟩
      exact Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Icc.mp hpIcc).2⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ ?_).trans
      ((sum_Icc_inv_mul_pred_le (a := 2) (b := z) le_rfl).trans_eq (by norm_num))
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
  have hS_sub : S ⊆ insert 3 (Nat.primesCongrOne 3 (z : ℝ)) := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpIcc, hpr, hp_ne2⟩
    have hpz : p ≤ z := (Finset.mem_Icc.mp hpIcc).2
    have hmod : p % 3 = 0 ∨ p % 3 = 1 := by omega
    rcases hmod with h0 | h1
    · have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have hp3 : p = 3 :=
        (((Nat.dvd_prime hpr).mp hdvd).resolve_left (by decide)).symm
      subst hp3
      exact Finset.mem_insert_self 3 _
    · exact Finset.mem_insert_of_mem (Nat.mem_primesCongrOne_iff.mpr
        ⟨hpr, by exact_mod_cast hpz, h1⟩)
  have hinv_le : (∑ p ∈ S, 1 / (p : ℝ)) ≤
      1 / 3 + ∑ p ∈ Nat.primesCongrOne 3 (z : ℝ), 1 / (p : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity).trans ?_
    by_cases h3 : 3 ∈ Nat.primesCongrOne 3 (z : ℝ)
    · rw [Finset.insert_eq_of_mem h3]; linarith
    · rw [Finset.sum_insert h3]; norm_num
  have htot3 : (3 : ℕ).totient = 2 := by decide
  have hprog3 := hprog 3 (by omega) (z : ℝ) hz_ee (by simpa [Real.rpow_one] using hz_log3)
  rw [htot3, Nat.cast_ofNat, Nat.cast_ofNat] at hprog3
  have hcong_le : (∑ p ∈ Nat.primesCongrOne 3 (z : ℝ), 1 / (p : ℝ)) ≤
      Real.log (Real.log (z : ℝ)) / 2 + C₀ * (1 + Real.log 3) / 2 := by
    linarith [(abs_le.mp hprog3).2]
  have hsum_le : (∑ p ∈ S, 1 / ((p : ℝ) - 1)) ≤ L + Real.log (Real.log (z : ℝ)) / 2 := by
    dsimp [L]; linarith
  have hlog_pos : 0 < Real.log (z : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (Real.log (z : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hexp_half : Real.exp (Real.log (Real.log (z : ℝ)) / 2) = Real.sqrt (Real.log (z : ℝ)) := by
    have hlog_sq : Real.log (Real.sqrt (Real.log (z : ℝ)) ^ 2) =
        2 * Real.log (Real.sqrt (Real.log (z : ℝ))) := by
      rw [Real.log_pow]; ring
    rw [Real.sq_sqrt hlog_pos.le] at hlog_sq
    have hdiv : Real.log (Real.log (z : ℝ)) / 2 = Real.log (Real.sqrt (Real.log (z : ℝ))) := by
      linarith
    rw [hdiv, Real.exp_log hsqrt_pos]
  calc (∏ p ∈ S, (1 - 1 / (p : ℝ)))⁻¹
      ≤ Real.exp (∑ p ∈ S, 1 / ((p : ℝ) - 1)) := hprod_exp
    _ ≤ Real.exp (L + Real.log (Real.log (z : ℝ)) / 2) := Real.exp_le_exp.mpr hsum_le
    _ = Real.exp L * Real.sqrt (Real.log (z : ℝ)) := by rw [Real.exp_add, hexp_half]

private lemma squarefree_prod_primesMod_three_two (z : ℕ) :
    Squarefree (∏ p ∈ Nat.primesMod 3 2 (z : ℝ), p) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun _ hp₁ _ hp₂ hne ↦ Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Nat.mem_primesMod_iff.mp hp₁).1
        (Nat.mem_primesMod_iff.mp hp₂).1).mpr hne))
    fun _ hp ↦ (Nat.mem_primesMod_iff.mp hp).1.squarefree

private noncomputable def modThreeTwoBoundingSieve (M z : ℕ) : BoundingSieve where
  support := Finset.Icc 1 M
  prodPrimes := ∏ p ∈ Nat.primesMod 3 2 (z : ℝ), p
  prodPrimes_squarefree := squarefree_prod_primesMod_three_two z
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  totalMass := (M : ℝ)
  nu := ArithmeticFunction.prodPrimeFactors fun p ↦ 1 / (p : ℝ)
  nu_mult := by arith_mult
  nu_pos_of_prime p hp _ := by
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
      Finset.prod_singleton]
    exact _root_.div_pos one_pos (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime p hp _ := by
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
      Finset.prod_singleton]
    exact (div_lt_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.one_lt)

private lemma modThreeTwoBoundingSieve_card_le_siftedSum (M z : ℕ) :
    ((noModThreeTwoPrimeSet M).card : ℝ) ≤ (modThreeTwoBoundingSieve M z).siftedSum := by
  let s := modThreeTwoBoundingSieve M z
  rw [BoundingSieve.siftedSum_eq_sum_support_mul_ite]
  have hterm : ∀ n ∈ noModThreeTwoPrimeSet M,
      (1 : ℝ) = s.weights n * if Nat.gcd s.prodPrimes n = 1 then 1 else 0 := fun n hn ↦ by
    rcases mem_noModThreeTwoPrimeSet.mp hn with ⟨_, _, hno⟩
    have hcop : Nat.gcd s.prodPrimes n = 1 :=
      Nat.Coprime.prod_left fun p hp ↦ by
        rcases Nat.mem_primesMod_iff.mp hp with ⟨hpr, _, hmod⟩
        have hp_mod : p % 3 = 2 := by
          have h1 : (p : ℤ) % 3 = (2 : ℤ) % 3 := hmod
          exact_mod_cast h1
        exact hpr.coprime_iff_not_dvd.mpr (hno p hpr hp_mod)
    simp only [hcop, ↓reduceIte, mul_one]
    rfl
  have hcard : ((noModThreeTwoPrimeSet M).card : ℝ) =
      ∑ n ∈ noModThreeTwoPrimeSet M,
        s.weights n * if Nat.gcd s.prodPrimes n = 1 then 1 else 0 := by
    rw [← Finset.sum_congr rfl hterm]
    simp
  rw [hcard]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ ↦
    mul_nonneg (s.weights_nonneg n) (by split_ifs <;> norm_num)

private lemma modThreeTwoBoundingSieve_err_le_sq (M z : ℕ) :
    (∑ d₁ ∈ (modThreeTwoBoundingSieve M z).prodPrimes.divisors with d₁ ≤ z,
      ∑ d₂ ∈ (modThreeTwoBoundingSieve M z).prodPrimes.divisors with d₂ ≤ z,
        |(modThreeTwoBoundingSieve M z).rem (d₁.lcm d₂)|) ≤ (z : ℝ) ^ 2 := by
  let s := modThreeTwoBoundingSieve M z
  have hrem : ∀ d : ℕ, d ∣ s.prodPrimes → |s.rem d| ≤ 1 := fun d hdP ↦ by
    have hd_sq : Squarefree d := s.prodPrimes_squarefree.squarefree_of_dvd hdP
    have hd0 : 0 < d := Nat.pos_of_ne_zero hd_sq.ne_zero
    have hdp : (0 : ℝ) < d := by exact_mod_cast hd0
    have hnu : s.nu d = 1 / (d : ℝ) := by
      dsimp [s, modThreeTwoBoundingSieve]
      rw [ArithmeticFunction.prodPrimeFactors_apply hd_sq.ne_zero]
      simp_rw [one_div]
      rw [Finset.prod_inv_distrib, ← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree hd_sq]
    have hmult : s.multSum d = ((M / d : ℕ) : ℝ) := by
      rw [BoundingSieve.multSum]
      dsimp [s, modThreeTwoBoundingSieve]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_filter_dvd_Icc M hd0]
    rw [BoundingSieve.rem, hmult, hnu]
    dsimp [s, modThreeTwoBoundingSieve]
    have hlo : ((M / d : ℕ) : ℝ) * d ≤ M := by exact_mod_cast Nat.div_mul_le_self M d
    have hhi₀ : (M : ℝ) < ((M / d : ℕ) : ℝ) * d + d := by
      exact_mod_cast Nat.lt_div_mul_add hd0
    have hhi : (M : ℝ) < (((M / d : ℕ) : ℝ) + 1) * d := by linarith
    have hdiv_lo : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / d := (le_div_iff₀ hdp).mpr hlo
    have hdiv_hi : (M : ℝ) / d < ((M / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hdp).mpr hhi
    rw [one_div_mul_eq_div, abs_le]
    constructor <;> linarith
  let D := s.prodPrimes.divisors.filter (· ≤ z)
  have hD_card : D.card ≤ z := by
    have hsub : D ⊆ Finset.Icc 1 z := fun d hd ↦ by
      rcases Finset.mem_filter.mp hd with ⟨hd_div, hdz⟩
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd_div, hdz⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hterm : ∀ d₁ ∈ D, ∀ d₂ ∈ D, |s.rem (d₁.lcm d₂)| ≤ 1 := fun d₁ hd₁ d₂ hd₂ ↦
    hrem _ (Nat.lcm_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1)
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1))
  calc (∑ d₁ ∈ D, ∑ d₂ ∈ D, |s.rem (d₁.lcm d₂)|)
      ≤ ∑ _ ∈ D, ∑ _ ∈ D, (1 : ℝ) :=
        Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum fun d₂ hd₂ ↦ hterm d₁ hd₁ d₂ hd₂
    _ = (D.card : ℝ) * (D.card : ℝ) := by simp [mul_comm]
    _ ≤ (z : ℝ) * (z : ℝ) := by gcongr
    _ = (z : ℝ) ^ 2 := (sq (z : ℝ)).symm

private lemma modThreeTwoBoundingSieve_selbergSum_ge (M : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    (∏ p ∈ (Finset.Icc 1 z).filter (fun p ↦ p.Prime ∧ p % 3 ≠ 2), (1 - 1 / (p : ℝ))) *
      Real.log (z : ℝ) ≤ (modThreeTwoBoundingSieve M z).selbergSum z := by
  let s := modThreeTwoBoundingSieve M z
  let S := (Finset.Icc 1 z).filter fun p ↦ p.Prime ∧ p % 3 ≠ 2
  have hS_prime : ∀ p ∈ S, p.Prime := fun _ hp ↦ (Finset.mem_filter.mp hp).2.1
  have hE_nn : 0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := Finset.prod_nonneg fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS_prime p hp).two_le
    linarith [one_div_le_one_div_of_le two_pos hp2]
  have hw1 : (1 : ℝ) ≤ ((z + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ z + 1)
  have hlog_le : Real.log (z : ℝ) ≤ Real.log ((z + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hz) (by exact_mod_cast Nat.le_succ z)
  have hchain :=
    (mul_le_mul_of_nonneg_left (hlog_le.trans (Real.log_le_sum_Ico_inv hw1)) hE_nn).trans
      ((Finset.prod_one_sub_inv_mul_sum_Ico_le_sum_Ico_coprime S hS_prime ((z + 1 : ℕ) : ℝ)).trans
        (Finset.sum_Ico_coprime_inv_le_sum_squarefree_prod_inv_sub_one S ((z + 1 : ℕ) : ℝ)))
  refine hchain.trans ?_
  rw [Nat.ceil_natCast (z + 1), BoundingSieve.selbergSum_def]
  have hsub : (Finset.Ico 1 (z + 1)).filter (fun d ↦ Squarefree d ∧ ∀ p ∈ S, ¬ p ∣ d) ⊆
      s.prodPrimes.divisors.filter (· ≤ z) := fun d hd ↦ by
    rcases Finset.mem_filter.mp hd with ⟨hdIco, hd_sq, hd_noS⟩
    rcases Finset.mem_Ico.mp hdIco with ⟨hd1, hdz1⟩
    have hdz : d ≤ z := by omega
    have hdP : d ∣ s.prodPrimes := by
      rw [← Nat.prod_primeFactors_of_squarefree hd_sq]
      refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp ↦ ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hpz : p ≤ z := (Nat.le_of_dvd hd1 hpd).trans hdz
      have hp_mod2 : p % 3 = 2 := by
        by_contra hne
        exact hd_noS p
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hpz⟩, hpr, hne⟩) hpd
      have hzmod : (p : ℤ) ≡ 2 [ZMOD 3] := by
        change (p : ℤ) % 3 = 2 % 3
        exact_mod_cast hp_mod2
      exact Nat.mem_primesMod_iff.mpr ⟨hpr, by exact_mod_cast hpz, hzmod⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdP, s.prodPrimes_ne_zero⟩, hdz⟩
  have hterm_eq : ∀ d ∈ s.prodPrimes.divisors.filter (· ≤ z),
      ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 1)) = s.selbergTerms d := fun d hd ↦ by
    have hdP := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hd_sq := s.prodPrimes_squarefree.squarefree_of_dvd hdP
    rw [BoundingSieve.selbergTerms_apply]
    have hnu_d : s.nu d = ∏ p ∈ d.primeFactors, (1 / (p : ℝ)) := by
      dsimp [s, modThreeTwoBoundingSieve]
      rw [ArithmeticFunction.prodPrimeFactors_apply hd_sq.ne_zero]
    rw [hnu_d, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hnu_p : s.nu p = 1 / (p : ℝ) := by
      dsimp [s, modThreeTwoBoundingSieve]
      rw [ArithmeticFunction.prodPrimeFactors_apply hpr.ne_zero, hpr.primeFactors,
        Finset.prod_singleton]
    rw [hnu_p]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun d hd _ ↦ ?_).trans_eq
    (Finset.sum_congr rfl hterm_eq)
  exact (hterm_eq d hd).symm ▸ (s.selbergTerms_pos
    (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)).le

/-- Selberg upper-bound sieve estimate for integers up to $N$ free of prime divisors
$r \equiv 2 \pmod 3$: there exists $C > 0$ such that
`#(noModThreeTwoPrimeSet N) ≤ C * N / √(log N)` for all $N \ge 2$. -/
theorem exists_card_noModThreeTwoPrimeSet_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ((noModThreeTwoPrimeSet N).card : ℝ) ≤
        C * (N : ℝ) / Real.sqrt (Real.log (N : ℝ)) := by
  obtain ⟨K, hK, hEuler⟩ := exists_inv_prod_primes_not_mod_three_two_le
  let C : ℝ := max 729 (Real.sqrt 5 * K + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, hC_pos, fun M hM ↦ ?_⟩
  have hlogM_pos : 0 < Real.log (M : ℝ) := log_pos_of_two_le_nat hM
  have hsqrt_logM_pos : 0 < Real.sqrt (Real.log (M : ℝ)) := Real.sqrt_pos.mpr hlogM_pos
  by_cases hlarge : 27 ^ 4 ≤ M
  · let z := Nat.sqrt (Nat.sqrt M)
    have hz27 : 27 ≤ z := by
      have h1 : 27 ^ 2 ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by omega)
      exact Nat.le_sqrt.mpr (by omega)
    have hz1 : 1 ≤ z := by omega
    let s := modThreeTwoBoundingSieve M z
    have hsieve := (modThreeTwoBoundingSieve_card_le_siftedSum M z).trans
      ((s.siftedSum_le_div_selbergSum_add hz1).trans
        (_root_.add_le_add le_rfl (modThreeTwoBoundingSieve_err_le_sq M z)))
    let S := (Finset.Icc 1 z).filter fun p ↦ p.Prime ∧ p % 3 ≠ 2
    let E := ∏ p ∈ S, (1 - 1 / (p : ℝ))
    have hE_pos : 0 < E := Finset.prod_pos fun p hp ↦ by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.two_le
      linarith [one_div_le_one_div_of_le two_pos hp2]
    have hlogz_pos : 0 < Real.log (z : ℝ) := log_pos_of_two_le_nat (by omega)
    have hsqrt_logz_pos : 0 < Real.sqrt (Real.log (z : ℝ)) := Real.sqrt_pos.mpr hlogz_pos
    have hV_ge : Real.sqrt (Real.log (z : ℝ)) / K ≤ s.selbergSum z := by
      have h1 := modThreeTwoBoundingSieve_selbergSum_ge M hz1
      have h2 := hEuler z hz27
      have hE_ge : (K * Real.sqrt (Real.log (z : ℝ)))⁻¹ ≤ E := by
        rw [← inv_inv E]
        exact inv_anti₀ (inv_pos.mpr hE_pos) h2
      calc Real.sqrt (Real.log (z : ℝ)) / K
          = (K * Real.sqrt (Real.log (z : ℝ)))⁻¹ * Real.log (z : ℝ) := by
            have hsq := Real.sq_sqrt hlogz_pos.le
            field_simp [hK.ne', hsqrt_logz_pos.ne']
            linarith
        _ ≤ E * Real.log (z : ℝ) := mul_le_mul_of_nonneg_right hE_ge hlogz_pos.le
        _ ≤ s.selbergSum z := h1
    have hMz5 : M ≤ z ^ 5 := by
      have hs1 : Nat.sqrt M < (z + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (Nat.sqrt M)
      have hs2 : M < (Nat.sqrt M + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt M
      have hpow4 : M ≤ (z + 1) ^ 4 := by
        calc M ≤ (Nat.sqrt M + 1) ^ 2 := hs2.le
          _ ≤ ((z + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hs1 2
          _ = (z + 1) ^ 4 := by ring
      have hz2 : z + 1 ≤ 2 * z := by omega
      have h16 : (z + 1) ^ 4 ≤ 16 * z ^ 4 := by
        calc (z + 1) ^ 4 ≤ (2 * z) ^ 4 := Nat.pow_le_pow_left hz2 4
          _ = 16 * z ^ 4 := by ring
      have h5 : 16 * z ^ 4 ≤ z ^ 5 := by
        calc 16 * z ^ 4 ≤ z * z ^ 4 := Nat.mul_le_mul_right (z ^ 4) (by omega)
          _ = z ^ 5 := by ring
      exact hpow4.trans (h16.trans h5)
    have hlogM_le : Real.log (M : ℝ) ≤ 5 * Real.log (z : ℝ) := by
      have hcast : (M : ℝ) ≤ (z : ℝ) ^ 5 := by exact_mod_cast hMz5
      calc Real.log (M : ℝ) ≤ Real.log ((z : ℝ) ^ 5) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) hcast
        _ = 5 * Real.log (z : ℝ) := by rw [Real.log_pow]; norm_num
    have hsqrt_cmp : Real.sqrt (Real.log (M : ℝ)) / Real.sqrt 5 ≤
        Real.sqrt (Real.log (z : ℝ)) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      simpa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5), mul_comm] using
        Real.sqrt_le_sqrt hlogM_le
    have hmain_term : s.totalMass / s.selbergSum z ≤
        (Real.sqrt 5 * K) * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := by
      have hV_pos : 0 < Real.sqrt (Real.log (M : ℝ)) / (Real.sqrt 5 * K) := by positivity
      have hV_cmp : Real.sqrt (Real.log (M : ℝ)) / (Real.sqrt 5 * K) ≤ s.selbergSum z := by
        calc Real.sqrt (Real.log (M : ℝ)) / (Real.sqrt 5 * K)
            = (Real.sqrt (Real.log (M : ℝ)) / Real.sqrt 5) / K := by ring
          _ ≤ Real.sqrt (Real.log (z : ℝ)) / K := by gcongr
          _ ≤ s.selbergSum z := hV_ge
      dsimp [s, modThreeTwoBoundingSieve]
      calc (M : ℝ) / s.selbergSum z
          ≤ (M : ℝ) / (Real.sqrt (Real.log (M : ℝ)) / (Real.sqrt 5 * K)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg M) hV_pos hV_cmp
        _ = (Real.sqrt 5 * K) * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := by
            field_simp [hsqrt_logM_pos.ne', hK.ne']
    have herr_term : (z : ℝ) ^ 2 ≤ (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := by
      have hz2_le : z ^ 2 ≤ Nat.sqrt M := by simpa [sq] using Nat.sqrt_le (Nat.sqrt M)
      have hz4_le : (z ^ 2) ^ 2 ≤ M :=
        (Nat.pow_le_pow_left hz2_le 2).trans (by simpa [sq] using Nat.sqrt_le M)
      have hz2_sqrt : (z : ℝ) ^ 2 ≤ Real.sqrt (M : ℝ) :=
        Real.le_sqrt_of_sq_le (by exact_mod_cast hz4_le)
      calc (z : ℝ) ^ 2 ≤ Real.sqrt (M : ℝ) := hz2_sqrt
        _ = (M : ℝ) / Real.sqrt (M : ℝ) := (Real.div_sqrt).symm
        _ ≤ (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg M) hsqrt_logM_pos (sqrt_log_le_sqrt_nat hM)
    have hsum_bound : ((noModThreeTwoPrimeSet M).card : ℝ) ≤
        (Real.sqrt 5 * K + 1) * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := by
      have := hsieve.trans (_root_.add_le_add hmain_term herr_term)
      linarith [show (Real.sqrt 5 * K) * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) +
          (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) =
        (Real.sqrt 5 * K + 1) * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) by ring]
    exact hsum_bound.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg M)) hsqrt_logM_pos.le)
  · have hM_lt : (M : ℝ) ≤ (729 : ℝ) ^ 2 := by
      have : M ≤ 27 ^ 4 := by omega
      exact_mod_cast (by omega : M ≤ 729 ^ 2)
    have hsqrt_le : Real.sqrt (Real.log (M : ℝ)) ≤ 729 :=
      (sqrt_log_le_sqrt_nat hM).trans (by simpa [Real.sqrt_sq] using Real.sqrt_le_sqrt hM_lt)
    calc ((noModThreeTwoPrimeSet M).card : ℝ)
        ≤ (M : ℝ) := by exact_mod_cast card_noModThreeTwoPrimeSet_le M
      _ = Real.sqrt (Real.log (M : ℝ)) * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := by
          field_simp [hsqrt_logM_pos.ne']
      _ ≤ 729 * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := by gcongr
      _ ≤ C * (M : ℝ) / Real.sqrt (Real.log (M : ℝ)) := by gcongr; exact le_max_left _ _

/-! ### Main upper bound and natural density zero for `evenModThreePrimeValSet` -/

private lemma sum_card_noModThreeTwoPrimeSet_small_le {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hsifted : ∀ N : ℕ, 2 ≤ N → ((noModThreeTwoPrimeSet N).card : ℝ) ≤
      C₁ * (N : ℝ) / Real.sqrt (Real.log (N : ℝ)))
    {N : ℕ} (hN16 : 16 ≤ N) :
    (∑ d ∈ Finset.Icc 1 (Nat.sqrt (Nat.sqrt N)),
      ((noModThreeTwoPrimeSet (N / d ^ 2)).card : ℝ)) ≤
      (2 * Real.sqrt 3 * C₁) * (N : ℝ) / Real.sqrt (Real.log (N : ℝ)) := by
  let B := Nat.sqrt (Nat.sqrt N)
  have hsqrtN4 : 4 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have hsqrt_logN_pos : 0 < Real.sqrt (Real.log (N : ℝ)) :=
    Real.sqrt_pos.mpr (log_pos_of_two_le_nat (by omega))
  have hterm : ∀ d ∈ Finset.Icc 1 B,
      ((noModThreeTwoPrimeSet (N / d ^ 2)).card : ℝ) ≤
        (Real.sqrt 3 * C₁ * (N : ℝ) / Real.sqrt (Real.log (N : ℝ))) *
          (1 / (d : ℝ) ^ 2) := fun d hd ↦ by
    rcases Finset.mem_Icc.mp hd with ⟨hd1, hdB⟩
    have hd2_le : d ^ 2 ≤ Nat.sqrt N :=
      (Nat.pow_le_pow_left hdB 2).trans (by simpa [sq] using Nat.sqrt_le (Nat.sqrt N))
    have hsqrt_le_M : Nat.sqrt N ≤ N / d ^ 2 :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr
        ((Nat.mul_le_mul_left (Nat.sqrt N) hd2_le).trans (Nat.sqrt_le N))
    have hM4 : 4 ≤ N / d ^ 2 := hsqrtN4.trans hsqrt_le_M
    have hN_le_M3 : N ≤ (N / d ^ 2) ^ 3 := by
      have hs : N < (Nat.sqrt N + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
      have h2s : Nat.sqrt N + 1 ≤ 2 * Nat.sqrt N := by omega
      have h4s : (Nat.sqrt N + 1) ^ 2 ≤ 4 * (Nat.sqrt N) ^ 2 := by
        calc (Nat.sqrt N + 1) ^ 2 ≤ (2 * Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left h2s 2
          _ = 4 * (Nat.sqrt N) ^ 2 := by ring
      have hc : 4 * (Nat.sqrt N) ^ 2 ≤ (N / d ^ 2) ^ 3 := by
        calc 4 * (Nat.sqrt N) ^ 2 ≤ (N / d ^ 2) * (N / d ^ 2) ^ 2 :=
              Nat.mul_le_mul hM4 (Nat.pow_le_pow_left hsqrt_le_M 2)
          _ = (N / d ^ 2) ^ 3 := by ring
      exact hs.le.trans (h4s.trans hc)
    have hlog_cmp : Real.log (N : ℝ) ≤ 3 * Real.log ((N / d ^ 2 : ℕ) : ℝ) := by
      have hcast : (N : ℝ) ≤ ((N / d ^ 2 : ℕ) : ℝ) ^ 3 := by exact_mod_cast hN_le_M3
      calc Real.log (N : ℝ) ≤ Real.log (((N / d ^ 2 : ℕ) : ℝ) ^ 3) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hcast
        _ = 3 * Real.log ((N / d ^ 2 : ℕ) : ℝ) := by rw [Real.log_pow]; norm_num
    have hsqrt_M : Real.sqrt (Real.log (N : ℝ)) / Real.sqrt 3 ≤
        Real.sqrt (Real.log ((N / d ^ 2 : ℕ) : ℝ)) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      simpa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm] using
        Real.sqrt_le_sqrt hlog_cmp
    have hM_div : ((N / d ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) ^ 2 := by
      have h := Nat.cast_div_le (m := N) (n := d ^ 2) (α := ℝ)
      rwa [Nat.cast_pow] at h
    have hpos_div : 0 < Real.sqrt (Real.log (N : ℝ)) / Real.sqrt 3 := by positivity
    calc ((noModThreeTwoPrimeSet (N / d ^ 2)).card : ℝ)
        ≤ C₁ * ((N / d ^ 2 : ℕ) : ℝ) / Real.sqrt (Real.log ((N / d ^ 2 : ℕ) : ℝ)) :=
          hsifted (N / d ^ 2) (by omega)
      _ ≤ C₁ * ((N : ℝ) / (d : ℝ) ^ 2) / (Real.sqrt (Real.log (N : ℝ)) / Real.sqrt 3) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hM_div hC₁.le) hpos_div hsqrt_M
      _ = (Real.sqrt 3 * C₁ * (N : ℝ) / Real.sqrt (Real.log (N : ℝ))) * (1 / (d : ℝ) ^ 2) := by
          field_simp [hsqrt_logN_pos.ne', show (d : ℝ) ≠ 0 by positivity]
  calc (∑ d ∈ Finset.Icc 1 B, ((noModThreeTwoPrimeSet (N / d ^ 2)).card : ℝ))
      ≤ ∑ d ∈ Finset.Icc 1 B,
          (Real.sqrt 3 * C₁ * (N : ℝ) / Real.sqrt (Real.log (N : ℝ))) *
            (1 / (d : ℝ) ^ 2) := Finset.sum_le_sum hterm
    _ = (Real.sqrt 3 * C₁ * (N : ℝ) / Real.sqrt (Real.log (N : ℝ))) *
          ∑ d ∈ Finset.Icc 1 B, 1 / (d : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (Real.sqrt 3 * C₁ * (N : ℝ) / Real.sqrt (Real.log (N : ℝ))) * 2 :=
          mul_le_mul_of_nonneg_left (sum_Icc_one_inv_sq_le_two B) (by positivity)
    _ = (2 * Real.sqrt 3 * C₁) * (N : ℝ) / Real.sqrt (Real.log (N : ℝ)) := by ring

private lemma sum_card_noModThreeTwoPrimeSet_tail_le {N : ℕ} (hN16 : 16 ≤ N) :
    (∑ d ∈ Finset.Icc (Nat.sqrt (Nat.sqrt N) + 1) (Nat.sqrt N),
      ((noModThreeTwoPrimeSet (N / d ^ 2)).card : ℝ)) ≤
      2 * (N : ℝ) / Real.sqrt (Real.log (N : ℝ)) := by
  let B := Nat.sqrt (Nat.sqrt N)
  have hB2 : 2 ≤ B := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by omega))
  have hsqrt_logN_pos : 0 < Real.sqrt (Real.log (N : ℝ)) :=
    Real.sqrt_pos.mpr (log_pos_of_two_le_nat (by omega))
  have hterm : ∀ d ∈ Finset.Icc (B + 1) (Nat.sqrt N),
      ((noModThreeTwoPrimeSet (N / d ^ 2)).card : ℝ) ≤ (N : ℝ) * (1 / (d : ℝ) ^ 2) := fun d _ ↦ by
    have hM_div : ((N / d ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) ^ 2 := by
      have h := Nat.cast_div_le (m := N) (n := d ^ 2) (α := ℝ)
      rwa [Nat.cast_pow] at h
    calc ((noModThreeTwoPrimeSet (N / d ^ 2)).card : ℝ)
        ≤ ((N / d ^ 2 : ℕ) : ℝ) := by exact_mod_cast card_noModThreeTwoPrimeSet_le _
      _ ≤ (N : ℝ) / (d : ℝ) ^ 2 := hM_div
      _ = (N : ℝ) * (1 / (d : ℝ) ^ 2) := div_eq_mul_one_div _ _
  have hNB4 : N ≤ (B + 1) ^ 4 := by
    have hs1 : Nat.sqrt N < (B + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (Nat.sqrt N)
    have hs2 : N < (Nat.sqrt N + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
    calc N ≤ (Nat.sqrt N + 1) ^ 2 := hs2.le
      _ ≤ ((B + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hs1 2
      _ = (B + 1) ^ 4 := by ring
  have hlog_le_4B2 : Real.log (N : ℝ) ≤ (2 * (B : ℝ)) ^ 2 := by
    have hcast : (N : ℝ) ≤ ((B + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast hNB4
    have hBp1 : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
    have hlogB1 : Real.log ((B + 1 : ℕ) : ℝ) ≤ (B : ℝ) := by
      have := Real.log_le_sub_one_of_pos hBp1; push_cast at this ⊢; linarith
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
    calc Real.log (N : ℝ) ≤ Real.log (((B + 1 : ℕ) : ℝ) ^ 4) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hcast
      _ = 4 * Real.log ((B + 1 : ℕ) : ℝ) := by rw [Real.log_pow]; norm_num
      _ ≤ 4 * (B : ℝ) := by linarith
      _ ≤ (2 * (B : ℝ)) ^ 2 := by nlinarith
  have hsqrt_le_2B : Real.sqrt (Real.log (N : ℝ)) ≤ 2 * (B : ℝ) :=
    (Real.sqrt_le_sqrt hlog_le_4B2).trans_eq (Real.sqrt_sq (by positivity))
  have hinv_B : 1 / (B : ℝ) ≤ 2 / Real.sqrt (Real.log (N : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) hsqrt_logN_pos]; linarith
  calc (∑ d ∈ Finset.Icc (B + 1) (Nat.sqrt N),
          ((noModThreeTwoPrimeSet (N / d ^ 2)).card : ℝ))
      ≤ ∑ d ∈ Finset.Icc (B + 1) (Nat.sqrt N), (N : ℝ) * (1 / (d : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (N : ℝ) * ∑ d ∈ Finset.Icc (B + 1) (Nat.sqrt N), 1 / (d : ℝ) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (N : ℝ) * (1 / (B : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_tail_le (by omega)) (Nat.cast_nonneg N)
    _ ≤ (N : ℝ) * (2 / Real.sqrt (Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hinv_B (Nat.cast_nonneg N)
    _ = 2 * (N : ℝ) / Real.sqrt (Real.log (N : ℝ)) := by ring

/-- Landau--Serre upper bound for integers up to $N$ with even valuation at all primes
$r \equiv 2 \pmod 3$: there exists $C > 0$ such that
`#(evenModThreePrimeValSet N) ≤ C * N / √(log N)` for all $N \ge 2$. -/
theorem exists_card_evenModThreePrimeValSet_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ((evenModThreePrimeValSet N).card : ℝ) ≤
        C * (N : ℝ) / Real.sqrt (Real.log (N : ℝ)) := by
  obtain ⟨C₁, hC₁, hsifted⟩ := exists_card_noModThreeTwoPrimeSet_le
  let C : ℝ := max 4 (2 * Real.sqrt 3 * C₁ + 2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  have hsqrt_logN_pos : 0 < Real.sqrt (Real.log (N : ℝ)) :=
    Real.sqrt_pos.mpr (log_pos_of_two_le_nat hN)
  by_cases hN16 : 16 ≤ N
  · let B := Nat.sqrt (Nat.sqrt N)
    have hpart : Finset.Icc 1 (Nat.sqrt N) =
        Finset.Icc 1 B ∪ Finset.Icc (B + 1) (Nat.sqrt N) := by
      have hB_le_sqrtN : B ≤ Nat.sqrt N :=
        (by nlinarith : B ≤ B * B).trans (Nat.sqrt_le (Nat.sqrt N))
      ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 B) (Finset.Icc (B + 1) (Nat.sqrt N)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
    have hdecomp : ((evenModThreePrimeValSet N).card : ℝ) ≤
        (∑ d ∈ Finset.Icc 1 B, ((noModThreeTwoPrimeSet (N / d ^ 2)).card : ℝ)) +
          ∑ d ∈ Finset.Icc (B + 1) (Nat.sqrt N),
            ((noModThreeTwoPrimeSet (N / d ^ 2)).card : ℝ) := by
      have hcast : ((evenModThreePrimeValSet N).card : ℝ) ≤
          ∑ d ∈ Finset.Icc 1 (Nat.sqrt N), ((noModThreeTwoPrimeSet (N / d ^ 2)).card : ℝ) := by
        exact_mod_cast card_evenModThreePrimeValSet_le_sum_sq_div N
      rwa [hpart, Finset.sum_union hdisj] at hcast
    have hsmall := sum_card_noModThreeTwoPrimeSet_small_le hC₁ hsifted hN16
    have htail := sum_card_noModThreeTwoPrimeSet_tail_le hN16
    have htot : ((evenModThreePrimeValSet N).card : ℝ) ≤
        (2 * Real.sqrt 3 * C₁ + 2) * (N : ℝ) / Real.sqrt (Real.log (N : ℝ)) := by
      have := hdecomp.trans (_root_.add_le_add hsmall htail)
      linarith [show (2 * Real.sqrt 3 * C₁) * (N : ℝ) / Real.sqrt (Real.log (N : ℝ)) +
          2 * (N : ℝ) / Real.sqrt (Real.log (N : ℝ)) =
        (2 * Real.sqrt 3 * C₁ + 2) * (N : ℝ) / Real.sqrt (Real.log (N : ℝ)) by ring]
    exact htot.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg N)) hsqrt_logN_pos.le)
  · have hN_le : (N : ℝ) ≤ (4 : ℝ) ^ 2 := by exact_mod_cast (by omega : N ≤ 16)
    have hsqrt_le : Real.sqrt (Real.log (N : ℝ)) ≤ 4 :=
      (sqrt_log_le_sqrt_nat hN).trans (by simpa [Real.sqrt_sq] using Real.sqrt_le_sqrt hN_le)
    calc ((evenModThreePrimeValSet N).card : ℝ)
        ≤ (N : ℝ) := by exact_mod_cast card_evenModThreePrimeValSet_le N
      _ = Real.sqrt (Real.log (N : ℝ)) * (N : ℝ) / Real.sqrt (Real.log (N : ℝ)) := by
          field_simp [hsqrt_logN_pos.ne']
      _ ≤ 4 * (N : ℝ) / Real.sqrt (Real.log (N : ℝ)) := by gcongr
      _ ≤ C * (N : ℝ) / Real.sqrt (Real.log (N : ℝ)) := by gcongr; exact le_max_left _ _

/-- Asymptotic $O(N / \sqrt{\log N})$ bound for `Nat.noModThreeTwoPrimeSet`. -/
theorem isBigO_card_noModThreeTwoPrimeSet :
    (fun N : ℕ ↦ ((noModThreeTwoPrimeSet N).card : ℝ)) =O[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) / Real.sqrt (Real.log (N : ℝ))) := by
  obtain ⟨C, _, hbound⟩ := exists_card_noModThreeTwoPrimeSet_le
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)), ← mul_div_assoc]
  exact hbound N hN

/-- Asymptotic $O(N / \sqrt{\log N})$ bound for `Nat.evenModThreePrimeValSet`. -/
theorem isBigO_card_evenModThreePrimeValSet :
    (fun N : ℕ ↦ ((evenModThreePrimeValSet N).card : ℝ)) =O[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) / Real.sqrt (Real.log (N : ℝ))) := by
  obtain ⟨C, _, hbound⟩ := exists_card_evenModThreePrimeValSet_le
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)), ← mul_div_assoc]
  exact hbound N hN

/-- Natural density zero: `#(evenModThreePrimeValSet N) / N → 0` as $N \to \infty$. -/
theorem tendsto_card_evenModThreePrimeValSet_div :
    Filter.Tendsto (fun N : ℕ ↦ ((evenModThreePrimeValSet N).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  obtain ⟨C, _, hbound⟩ := exists_card_evenModThreePrimeValSet_le
  have hsqrt_atTop : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b ^ 2, fun _ hx ↦
      (le_max_right 0 b).trans ((Real.sqrt_sq (le_max_left 0 b)).symm.trans_le
        (Real.sqrt_le_sqrt hx))⟩
  have hupper_zero :
      Filter.Tendsto (fun N : ℕ ↦ C / Real.sqrt (Real.log (N : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (hsqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_zero
    (Filter.Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩)
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  calc ((evenModThreePrimeValSet N).card : ℝ) / (N : ℝ)
      ≤ (C * (N : ℝ) / Real.sqrt (Real.log (N : ℝ))) / (N : ℝ) :=
        div_le_div_of_nonneg_right (hbound N hN) hNp.le
    _ = C / Real.sqrt (Real.log (N : ℝ)) := by
        rw [div_right_comm, mul_div_cancel_right₀ C hNp.ne']

end Nat
