module

public import PaperLib.Combinatorics.Enumerative.QuasiPolynomial
public import PaperLib.Combinatorics.Enumerative.VectorPartition.ScalarPartition
public import PaperLib.NumberTheory.BernoulliPolynomial.DiscreteAntidifference
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Sylvester Waves and Quasi-Polynomiality of Scalar Partitions

Sylvester's wave decomposition for scalar partition counts
$W(s, \mathbf{d}) = \sum_{n} W_n(s, \mathbf{d})$ over the positive divisors $n$ of the generator
weights $d_i > 0$:
1. Factoring $\prod_i (1 - t^{d_i})$ over $\mathbb{Q}[X]$ into powers of cyclotomic polynomials
   $\Phi_n(X)^{m(n)}$, where $m(n) = \#\{i \mid n \mid d_i\}$.
2. Extracting the partial-fraction decomposition of
   $(-1)^{|\iota|} / \prod_n \Phi_n(X)^{m(n)}$ (whose quotient vanishes identically when $\iota$ is
   nonempty) to define the Sylvester wave `PaperLib.Combinatorics.sylvesterWave d n s` for every
   $s \in \mathbb{N}$ (with zero initial transient).
3. Clearing $\Phi_n(X)$ into $1 - X^n$ and proving that every Sylvester wave
   `PaperLib.Combinatorics.sylvesterWave d n` is globally a quasi-polynomial of period $n$ whose
   constituent polynomials have degree strictly less than $m(n)$ and expand in the Bernoulli
   polynomial basis `Polynomial.bernoulliBasis` from
   `PaperLib.NumberTheory.BernoulliPolynomial.DiscreteAntidifference`.

## Main declarations

- `PaperLib.Combinatorics.divisorSupport`, `PaperLib.Combinatorics.divisorMultiplicity`: positive
  divisors of generator weights and their divisibility multiplicities.
- `PaperLib.Combinatorics.prod_one_sub_X_pow_eq_cyclotomic`: cyclotomic factorization of
  $\prod_i (1 - X^{d_i})$ in $\mathbb{Q}[X]$.
- `PaperLib.Combinatorics.sylvesterNumerator`: unique partial-fraction numerator associated with
  divisor $n$.
- `PaperLib.Combinatorics.sylvesterWave`,
  `PaperLib.Combinatorics.scalarPartitionCount_eq_sum_sylvesterWave`: the $n$-th Sylvester wave and
  Sylvester's exact global wave expansion for all $s \in \mathbb{N}$.
- `PaperLib.Combinatorics.sylvesterWave_isQuasiPolynomialOfPeriod`,
  `PaperLib.Combinatorics.scalarPartitionCount_isQuasiPolynomialOfPeriod_lcm`,
  `PaperLib.Combinatorics.scalarPartitionCount_isQuasiPolynomial`: global quasi-polynomiality of
  each wave (with period $n$ and constituent degree $< m(n)$) and of the scalar partition count.
- `PaperLib.Combinatorics.sylvesterWave_constituents_in_bernoulliBasis`: exact representation of
  each Sylvester wave's constituent polynomials as finite $\mathbb{Q}$-linear combinations of
  Bernoulli polynomials $B_k(X)$ ($k < m(n)$).

## References

* Boris Y. Rubinstein, *Unbounded knapsack problem and double partitions*, arXiv:2506.23499
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial

namespace PaperLib.Combinatorics

section DivisorsAndCyclotomic

variable {ι : Type*} [Fintype ι]

/-- Finite set of all positive divisors of the generator weights `d : ι → ℕ`. -/
def divisorSupport (d : ι → ℕ) : Finset ℕ :=
  univ.biUnion fun i ↦ (d i).divisors

/-- Definitional unfolding of `PaperLib.Combinatorics.divisorSupport`. -/
theorem divisorSupport_def (d : ι → ℕ) :
    divisorSupport d = univ.biUnion fun i ↦ (d i).divisors := by rfl

/-- Characterization of membership in `PaperLib.Combinatorics.divisorSupport` for positive
weights. -/
@[simp, grind =] theorem mem_divisorSupport {d : ι → ℕ} (hd : ∀ i, 0 < d i) {n : ℕ} :
    n ∈ divisorSupport d ↔ 0 < n ∧ ∃ i, n ∣ d i := by
  simp only [divisorSupport_def, mem_biUnion, mem_univ, true_and, Nat.mem_divisors]
  constructor
  · rintro ⟨i, hdiv, _⟩
    exact ⟨Nat.pos_of_dvd_of_pos hdiv (hd i), i, hdiv⟩
  · rintro ⟨_, i, hdiv⟩
    exact ⟨i, hdiv, (hd i).ne'⟩

/-- Every element of `PaperLib.Combinatorics.divisorSupport d` is strictly positive. -/
theorem pos_of_mem_divisorSupport {d : ι → ℕ} {n : ℕ} (hn : n ∈ divisorSupport d) : 0 < n := by
  rw [divisorSupport_def, mem_biUnion] at hn
  rcases hn with ⟨i, _, hi⟩
  exact Nat.pos_of_mem_divisors hi

/-- Number of generator indices `i` whose weight `d i` is divisible by `n`. -/
def divisorMultiplicity (d : ι → ℕ) (n : ℕ) : ℕ :=
  #{i : ι | n ∣ d i}

/-- Definitional unfolding of `PaperLib.Combinatorics.divisorMultiplicity`. -/
theorem divisorMultiplicity_def (d : ι → ℕ) (n : ℕ) :
    divisorMultiplicity d n = #{i : ι | n ∣ d i} := by rfl

/-- When all weights are positive, `0 < divisorMultiplicity d n` iff `n ∈ divisorSupport d`. -/
@[simp, grind =] theorem divisorMultiplicity_pos_iff {d : ι → ℕ} (hd : ∀ i, 0 < d i) {n : ℕ} :
    0 < divisorMultiplicity d n ↔ n ∈ divisorSupport d := by
  rw [divisorMultiplicity_def, Finset.card_pos, mem_divisorSupport hd]
  simp only [Finset.Nonempty, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨Nat.pos_of_dvd_of_pos hi (hd i), i, hi⟩
  · rintro ⟨_, i, hi⟩
    exact ⟨i, hi⟩

/-- Factorization of $\prod_i (1 - X^{d_i})$ over $\mathbb{Q}[X]$ into powers of cyclotomic
polynomials indexed by `PaperLib.Combinatorics.divisorSupport d`. -/
theorem prod_one_sub_X_pow_eq_cyclotomic {d : ι → ℕ} (hd : ∀ i, 0 < d i) :
    ∏ i : ι, (1 - Polynomial.X ^ d i : ℚ[X]) =
      (-1 : ℚ[X]) ^ Fintype.card ι *
        ∏ n ∈ divisorSupport d, (Polynomial.cyclotomic n ℚ) ^ divisorMultiplicity d n := by
  have hfac : ∀ i : ι, (1 - Polynomial.X ^ d i : ℚ[X]) =
      (-1 : ℚ[X]) * ∏ n ∈ (d i).divisors, Polynomial.cyclotomic n ℚ := by
    intro i
    rw [Polynomial.prod_cyclotomic_eq_X_pow_sub_one (hd i) ℚ]
    ring
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  congr 1
  have hrewrite : ∀ i : ι,
      ∏ n ∈ (d i).divisors, Polynomial.cyclotomic n ℚ =
        ∏ n ∈ divisorSupport d, if n ∣ d i then Polynomial.cyclotomic n ℚ else 1 := by
    intro i
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext n
    simp only [mem_filter, mem_divisorSupport hd, Nat.mem_divisors]
    constructor
    · rintro ⟨hdvd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (hd i), i, hdvd⟩, hdvd⟩
    · rintro ⟨_, hdvd⟩
      exact ⟨hdvd, (hd i).ne'⟩
  simp_rw [hrewrite]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    divisorMultiplicity_def]

/-- Power-series cyclotomic clearing identity for scalar partition generating series:
$$\Big(\prod_{n \in \mathrm{divisorSupport}(d)} \Phi_n(X)^{m(n)}\Big)
  \sum_{s \ge 0} W(s, d)\, X^s = (-1)^{|\iota|}.$$ -/
theorem prod_cyclotomic_mul_scalarPartitionSeries {d : ι → ℕ} (hd : ∀ i, 0 < d i) :
    (∏ n ∈ divisorSupport d,
        ((Polynomial.cyclotomic n ℚ : ℚ[X]) ^ divisorMultiplicity d n : PowerSeries ℚ)) *
      PowerSeries.mk (fun s : ℕ ↦ (scalarPartitionCount d s : ℚ)) =
        (-1 : PowerSeries ℚ) ^ Fintype.card ι := by
  have hgf := PowerSeries.mk_scalarPartitionCount_mul_prod_one_sub_X_pow (R := ℚ) hd
  have hcyc : (∏ i : ι, (1 - PowerSeries.X ^ d i : PowerSeries ℚ)) =
      (-1 : PowerSeries ℚ) ^ Fintype.card ι *
        ∏ n ∈ divisorSupport d,
          ((Polynomial.cyclotomic n ℚ : ℚ[X]) ^ divisorMultiplicity d n : PowerSeries ℚ) := by
    have hc := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ))
      (prod_one_sub_X_pow_eq_cyclotomic hd)
    simp only [map_mul, map_pow, map_neg, map_one, map_prod, map_sub] at hc
    simpa using hc
  calc (∏ n ∈ divisorSupport d,
          ((Polynomial.cyclotomic n ℚ : ℚ[X]) ^ divisorMultiplicity d n : PowerSeries ℚ)) *
        PowerSeries.mk (fun s : ℕ ↦ (scalarPartitionCount d s : ℚ))
      = ((-1 : PowerSeries ℚ) ^ Fintype.card ι * (-1 : PowerSeries ℚ) ^ Fintype.card ι) *
          ((∏ n ∈ divisorSupport d,
            ((Polynomial.cyclotomic n ℚ : ℚ[X]) ^ divisorMultiplicity d n : PowerSeries ℚ)) *
            PowerSeries.mk (fun s : ℕ ↦ (scalarPartitionCount d s : ℚ))) := by
        rw [← mul_pow, show (-1 : PowerSeries ℚ) * (-1) = 1 by ring, one_pow, one_mul]
    _ = (-1 : PowerSeries ℚ) ^ Fintype.card ι *
          (PowerSeries.mk (fun s : ℕ ↦ (scalarPartitionCount d s : ℚ)) *
            ∏ i : ι, (1 - PowerSeries.X ^ d i : PowerSeries ℚ)) := by
        rw [hcyc]; ring
    _ = (-1 : PowerSeries ℚ) ^ Fintype.card ι := by rw [hgf, mul_one]

private lemma prod_cyclotomic_natDegree {d : ι → ℕ} (hd : ∀ i, 0 < d i) :
    (∏ n ∈ divisorSupport d,
      (Polynomial.cyclotomic n ℚ) ^ divisorMultiplicity d n).natDegree = ∑ i : ι, d i := by
  have hC : ((-1 : ℚ[X]) ^ Fintype.card ι) = Polynomial.C ((-1 : ℚ) ^ Fintype.card ι) := by
    simp
  have h1 : ((-1 : ℚ[X]) ^ Fintype.card ι *
      ∏ n ∈ divisorSupport d,
        (Polynomial.cyclotomic n ℚ) ^ divisorMultiplicity d n).natDegree =
      (∏ n ∈ divisorSupport d,
        (Polynomial.cyclotomic n ℚ) ^ divisorMultiplicity d n).natDegree := by
    rw [hC, Polynomial.natDegree_C_mul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
  rw [← h1, ← prod_one_sub_X_pow_eq_cyclotomic hd]
  have hprod : ∏ i : ι, (1 - Polynomial.X ^ d i : ℚ[X]) =
      (-1 : ℚ[X]) ^ Fintype.card ι * ∏ i : ι, (Polynomial.X ^ d i - 1 : ℚ[X]) := by
    have hi : ∀ i : ι, (1 - Polynomial.X ^ d i : ℚ[X]) = (-1) * (Polynomial.X ^ d i - 1) :=
      fun _ ↦ by ring
    simp_rw [hi, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [hprod, hC, Polynomial.natDegree_C_mul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),
    Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_pow_sub_C _ (hd i).ne']
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]

/-- Existence and uniqueness of the canonical partial-fraction numerators for
$(-1)^{|\iota|} / \prod_{n \in \mathrm{divisorSupport}(d)} \Phi_n(X)^{m(n)}$ in $\mathbb{Q}[X]$. -/
theorem exists_unique_sylvesterNumerator [Nonempty ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i) :
    ∃! r : ℕ → ℚ[X],
      (∀ n ∈ divisorSupport d,
        (r n).degree < ((Polynomial.cyclotomic n ℚ) ^ divisorMultiplicity d n).degree) ∧
      (∀ n ∉ divisorSupport d, r n = 0) ∧
      (-1 : ℚ[X]) ^ Fintype.card ι =
        ∑ n ∈ divisorSupport d, r n *
          ∏ k ∈ (divisorSupport d).erase n,
            (Polynomial.cyclotomic k ℚ) ^ divisorMultiplicity d k := by
  classical
  let s := divisorSupport d
  let G : ℕ → ℚ[X] := fun n ↦ (Polynomial.cyclotomic n ℚ) ^ divisorMultiplicity d n
  have hG_monic : ∀ n ∈ s, (G n).Monic := fun n _ ↦ (Polynomial.cyclotomic.monic n ℚ).pow _
  have hG_cop : Set.Pairwise (s : Set ℕ) fun m n ↦ IsCoprime (G m) (G n) := fun m _ n _ hmn ↦
    (Polynomial.cyclotomic.isCoprime_rat hmn).pow
  obtain ⟨q, r0, hr0_deg, hpf⟩ :=
    Polynomial.eq_quo_mul_prod_add_sum_rem_mul_prod (R := ℚ) (s := s)
      ((-1 : ℚ[X]) ^ Fintype.card ι) hG_monic hG_cop
  have hprod_monic : (∏ n ∈ s, G n).Monic := Polynomial.monic_prod_of_monic s G hG_monic
  have hsum_deg :
      (∑ n ∈ s, r0 n * ∏ k ∈ s.erase n, G k).degree < (∏ n ∈ s, G n).degree := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff
      (by rw [bot_lt_iff_ne_bot, Polynomial.degree_ne_bot]; exact hprod_monic.ne_zero)]
    intro n hn
    have h_erase : (∏ k ∈ s.erase n, G k).Monic :=
      Polynomial.monic_prod_of_monic _ G fun k hk ↦ hG_monic k (Finset.mem_of_mem_erase hk)
    rw [← Finset.mul_prod_erase s G hn, mul_comm (G n), (hG_monic n hn).degree_mul]
    refine (Polynomial.degree_mul_le (r0 n) (∏ k ∈ s.erase n, G k)).trans_lt ?_
    rw [add_comm, WithBot.add_lt_add_iff_left
      (by rw [Polynomial.degree_ne_bot]; exact h_erase.ne_zero)]
    exact hr0_deg n hn
  have hprod_pos : (0 : WithBot ℕ) < (∏ n ∈ s, G n).degree := by
    rw [Polynomial.degree_eq_natDegree hprod_monic.ne_zero, prod_cyclotomic_natDegree hd]
    exact WithBot.coe_lt_coe.mpr (Finset.sum_pos (fun i _ ↦ hd i) Finset.univ_nonempty)
  have hq0 : q = 0 := by
    by_contra hq_ne
    have hlhs_deg : ((-1 : ℚ[X]) ^ Fintype.card ι).degree ≤ 0 := by
      have hC : ((-1 : ℚ[X]) ^ Fintype.card ι) = Polynomial.C ((-1 : ℚ) ^ Fintype.card ι) := by
        simp
      rw [hC]; exact Polynomial.degree_C_le
    have hqprod_deg : (∏ n ∈ s, G n).degree ≤ (q * ∏ n ∈ s, G n).degree := by
      rw [hprod_monic.degree_mul, add_comm]
      exact le_add_of_nonneg_right (by
        rw [Polynomial.degree_eq_natDegree hq_ne]; exact Nat.cast_nonneg _)
    have hadd_deg : (q * ∏ n ∈ s, G n + ∑ n ∈ s, r0 n * ∏ k ∈ s.erase n, G k).degree =
        (q * ∏ n ∈ s, G n).degree :=
      Polynomial.degree_add_eq_left_of_degree_lt (lt_of_lt_of_le hsum_deg hqprod_deg)
    rw [hpf, hadd_deg] at hlhs_deg
    exact not_lt_of_ge hlhs_deg (lt_of_lt_of_le hprod_pos hqprod_deg)
  have hpf0 : (-1 : ℚ[X]) ^ Fintype.card ι = ∑ n ∈ s, r0 n * ∏ k ∈ s.erase n, G k := by
    simpa [hq0] using hpf
  let r : ℕ → ℚ[X] := fun n ↦ if n ∈ s then r0 n else 0
  refine ⟨r, ⟨fun n hn ↦ ?_, fun n hn ↦ ite_eq_right hn, ?_⟩, fun r' hr' ↦ ?_⟩
  · dsimp only [r, G]
    rw [ite_eq_left hn]
    exact hr0_deg n hn
  · refine hpf0.trans (Finset.sum_congr rfl fun n hn ↦ ?_)
    dsimp only [r, G]
    rw [ite_eq_left hn]
  · ext1 n
    by_cases hn : n ∈ s
    · have hsum_eq :
          (0 : ℚ[X]) * ∏ k ∈ s, G k + ∑ k ∈ s, r k * ∏ j ∈ s.erase k, G j =
            0 * ∏ k ∈ s, G k + ∑ k ∈ s, r' k * ∏ j ∈ s.erase k, G j := by
        have hr_sum : ∑ k ∈ s, r k * ∏ j ∈ s.erase k, G j = (-1 : ℚ[X]) ^ Fintype.card ι := by
          rw [hpf0]
          exact Finset.sum_congr rfl fun k hk ↦ by dsimp only [r, G]; rw [ite_eq_left hk]
        rw [zero_mul, zero_add, zero_add, hr_sum, hr'.2.2]
      have huniq := Polynomial.quo_mul_prod_add_sum_rem_mul_prod_unique hG_monic hG_cop
        (q₁ := 0) (q₂ := 0) (r₁ := r) (r₂ := r')
        (fun k hk ↦ by dsimp only [r]; rw [ite_eq_left hk]; exact hr0_deg k hk) hr'.1 hsum_eq
      exact (huniq.2 n hn).symm
    · dsimp only [r]
      rw [hr'.2.1 n hn, ite_eq_right hn]

end DivisorsAndCyclotomic

section SylvesterWaveDefs

variable {ι : Type*} [Fintype ι]

/-- Canonical partial-fraction numerator polynomial in $\mathbb{Q}[X]$ associated to divisor `n`
for generator weights `d : ι → ℕ` (defined as `0` off `divisorSupport d` or when `ι` is empty or
any weight vanishes). -/
noncomputable def sylvesterNumerator (d : ι → ℕ) (n : ℕ) : ℚ[X] := by
  classical
  exact if h : Nonempty ι ∧ ∀ i, 0 < d i then
    (@exists_unique_sylvesterNumerator ι _ h.1 d h.2).exists.choose n
  else 0

/-- Definitional unfolding of `PaperLib.Combinatorics.sylvesterNumerator`. -/
theorem sylvesterNumerator_def (d : ι → ℕ) (n : ℕ) :
    sylvesterNumerator d n = by
      classical
      exact if h : Nonempty ι ∧ ∀ i, 0 < d i then
        (@exists_unique_sylvesterNumerator ι _ h.1 d h.2).exists.choose n
      else 0 := by rfl

/-- Outside `divisorSupport d`, `PaperLib.Combinatorics.sylvesterNumerator` vanishes identically. -/
@[simp, grind =] theorem sylvesterNumerator_of_notMem {d : ι → ℕ} {n : ℕ}
    (hn : n ∉ divisorSupport d) : sylvesterNumerator d n = 0 := by
  classical
  by_cases h : Nonempty ι ∧ ∀ i, 0 < d i
  · rw [sylvesterNumerator_def, dite_eq_left h]
    exact (@exists_unique_sylvesterNumerator ι _ h.1 d h.2).exists.choose_spec.2.1 n hn
  · rw [sylvesterNumerator_def, dite_eq_right h]

/-- Degree bound for `PaperLib.Combinatorics.sylvesterNumerator`: for every
`n ∈ divisorSupport d`, $\deg(\mathrm{sylvesterNumerator}\, d\, n) < \deg(\Phi_n(X)^{m(n)})$. -/
theorem sylvesterNumerator_degree_lt [Nonempty ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i) {n : ℕ}
    (hn : n ∈ divisorSupport d) :
    (sylvesterNumerator d n).degree <
      ((Polynomial.cyclotomic n ℚ) ^ divisorMultiplicity d n).degree := by
  classical
  have h : Nonempty ι ∧ ∀ i, 0 < d i := ⟨inferInstance, hd⟩
  rw [sylvesterNumerator_def, dite_eq_left h]
  exact (@exists_unique_sylvesterNumerator ι _ h.1 d h.2).exists.choose_spec.1 n hn

/-- Partial fraction identity for `PaperLib.Combinatorics.sylvesterNumerator`:
$$(-1)^{|\iota|} = \sum_{n \in \mathrm{divisorSupport}(d)}
  \mathrm{sylvesterNumerator}(d, n) \prod_{k \neq n} \Phi_k(X)^{m(k)}.$$ -/
theorem sylvesterNumerator_partial_fraction [Nonempty ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i) :
    (-1 : ℚ[X]) ^ Fintype.card ι =
      ∑ n ∈ divisorSupport d, sylvesterNumerator d n *
        ∏ k ∈ (divisorSupport d).erase n,
          (Polynomial.cyclotomic k ℚ) ^ divisorMultiplicity d k := by
  classical
  have h : Nonempty ι ∧ ∀ i, 0 < d i := ⟨inferInstance, hd⟩
  have hspec := (@exists_unique_sylvesterNumerator ι _ h.1 d h.2).exists.choose_spec.2.2
  refine hspec.trans (Finset.sum_congr rfl fun n _ ↦ ?_)
  rw [sylvesterNumerator_def, dite_eq_left h]

/-- Uniqueness of the partial-fraction numerators `PaperLib.Combinatorics.sylvesterNumerator`. -/
theorem sylvesterNumerator_unique [Nonempty ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i)
    {r : ℕ → ℚ[X]}
    (hdeg : ∀ n ∈ divisorSupport d,
      (r n).degree < ((Polynomial.cyclotomic n ℚ) ^ divisorMultiplicity d n).degree)
    (hzero : ∀ n ∉ divisorSupport d, r n = 0)
    (hpf : (-1 : ℚ[X]) ^ Fintype.card ι =
      ∑ n ∈ divisorSupport d, r n *
        ∏ k ∈ (divisorSupport d).erase n,
          (Polynomial.cyclotomic k ℚ) ^ divisorMultiplicity d k) :
    r = sylvesterNumerator d := by
  classical
  have h : Nonempty ι ∧ ∀ i, 0 < d i := ⟨inferInstance, hd⟩
  have hun := @exists_unique_sylvesterNumerator ι _ h.1 d h.2
  have h1 := hun.unique ⟨hdeg, hzero, hpf⟩ hun.exists.choose_spec
  ext1 n
  simpa [sylvesterNumerator_def, dite_eq_left h] using congrFun h1 n

private lemma cyclotomic_coeff_zero_ne_zero {n : ℕ} (hn : 0 < n) :
    (Polynomial.cyclotomic n ℚ).coeff 0 ≠ 0 := by
  intro h0
  have hdvd : Polynomial.cyclotomic n ℚ ∣ Polynomial.X ^ n - 1 := by
    rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℚ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩)
  rcases hdvd with ⟨q, hq⟩
  have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 0) hq
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, AddMonoidAlgebra.coeff_one_zero,
    Polynomial.mul_coeff_zero, h0, zero_mul] at hc
  rw [ite_eq_right hn.ne] at hc
  norm_num at hc

private lemma isUnit_cyclotomic_pow_powerSeries {n m : ℕ} (hn : 0 < n) :
    IsUnit (((Polynomial.cyclotomic n ℚ ^ m : ℚ[X]) : PowerSeries ℚ)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
    Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
    ← Polynomial.coeff_zero_eq_eval_zero]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero m (cyclotomic_coeff_zero_ne_zero hn))

/-- The $n$-th **Sylvester wave** $W_n(s, \mathbf{d}) \in \mathbb{Q}$ ($s \in \mathbb{N}$),
defined as the coefficient of $t^s$ in
$\mathrm{sylvesterNumerator}(d, n)(t) / \Phi_n(t)^{m(n)}$ when $n \in \mathrm{divisorSupport}(d)$
and all weights are positive (defaulting to `0` otherwise). -/
noncomputable def sylvesterWave (d : ι → ℕ) (n s : ℕ) : ℚ := by
  classical
  exact if Nonempty ι ∧ ∀ i, 0 < d i then
    if n ∈ divisorSupport d then
      PowerSeries.coeff s
        (((sylvesterNumerator d n : ℚ[X]) : PowerSeries ℚ) *
          Ring.inverse
            (((Polynomial.cyclotomic n ℚ ^ divisorMultiplicity d n : ℚ[X]) :
              PowerSeries ℚ)))
    else 0
  else 0

/-- Definitional unfolding of `PaperLib.Combinatorics.sylvesterWave`. -/
theorem sylvesterWave_def (d : ι → ℕ) (n s : ℕ) :
    sylvesterWave d n s = by
      classical
      exact if Nonempty ι ∧ ∀ i, 0 < d i then
        if n ∈ divisorSupport d then
          PowerSeries.coeff s
            (((sylvesterNumerator d n : ℚ[X]) : PowerSeries ℚ) *
              Ring.inverse
                (((Polynomial.cyclotomic n ℚ ^ divisorMultiplicity d n : ℚ[X]) :
                  PowerSeries ℚ)))
        else 0
      else 0 := by rfl

/-- Outside `divisorSupport d`, the Sylvester wave `PaperLib.Combinatorics.sylvesterWave d n s`
vanishes identically. -/
@[simp, grind =] theorem sylvesterWave_of_notMem {d : ι → ℕ} {n : ℕ}
    (hn : n ∉ divisorSupport d) (s : ℕ) : sylvesterWave d n s = 0 := by
  classical
  rw [sylvesterWave_def]
  by_cases h1 : Nonempty ι ∧ ∀ i, 0 < d i
  · rw [ite_eq_left h1, ite_eq_right hn]
  · rw [ite_eq_right h1]

private lemma mk_sylvesterWave_eq [Nonempty ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i) {n : ℕ}
    (hn : n ∈ divisorSupport d) :
    PowerSeries.mk (sylvesterWave d n) =
      ((sylvesterNumerator d n : ℚ[X]) : PowerSeries ℚ) *
        Ring.inverse
          (((Polynomial.cyclotomic n ℚ ^ divisorMultiplicity d n : ℚ[X]) : PowerSeries ℚ)) := by
  ext s
  have h : Nonempty ι ∧ ∀ i, 0 < d i := ⟨inferInstance, hd⟩
  rw [PowerSeries.coeff_mk, sylvesterWave_def, ite_eq_left h, ite_eq_left hn]

/-- **Sylvester wave decomposition**: for any nonempty finite family of positive integer weights
`d : ι → ℕ` and every $s \in \mathbb{N}$,
$$W(s, \mathbf{d}) = \sum_{n \in \mathrm{divisorSupport}(d)} W_n(s, \mathbf{d}).$$ -/
theorem scalarPartitionCount_eq_sum_sylvesterWave [Nonempty ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i)
    (s : ℕ) :
    (scalarPartitionCount d s : ℚ) = ∑ n ∈ divisorSupport d, sylvesterWave d n s := by
  let G : ℕ → PowerSeries ℚ := fun n ↦
    ((Polynomial.cyclotomic n ℚ ^ divisorMultiplicity d n : ℚ[X]) : PowerSeries ℚ)
  have hG_unit : ∀ n ∈ divisorSupport d, IsUnit (G n) := fun n hn ↦
    isUnit_cyclotomic_pow_powerSeries (pos_of_mem_divisorSupport hn)
  let P : PowerSeries ℚ := ∏ n ∈ divisorSupport d, G n
  have hP_unit : IsUnit P :=
    Finset.prod_induction _ (fun x ↦ IsUnit x) (fun _ _ ha hb ↦ ha.mul hb) isUnit_one hG_unit
  have hLHS : P * PowerSeries.mk (fun k : ℕ ↦ (scalarPartitionCount d k : ℚ)) =
      (-1 : PowerSeries ℚ) ^ Fintype.card ι := by
    simpa [P, G, Polynomial.coe_pow] using prod_cyclotomic_mul_scalarPartitionSeries hd
  have hRHS : P * ∑ n ∈ divisorSupport d, PowerSeries.mk (sylvesterWave d n) =
      (-1 : PowerSeries ℚ) ^ Fintype.card ι := by
    rw [Finset.mul_sum]
    have hterm : ∀ n ∈ divisorSupport d,
        P * PowerSeries.mk (sylvesterWave d n) =
          ((sylvesterNumerator d n : ℚ[X]) : PowerSeries ℚ) *
            ∏ k ∈ (divisorSupport d).erase n, G k := by
      intro n hn
      rw [mk_sylvesterWave_eq hd hn]
      dsimp only [P]
      rw [← Finset.mul_prod_erase (divisorSupport d) G hn]
      have hinv : G n * Ring.inverse (G n) = 1 :=
        Ring.mul_inverse_cancel (G n) (hG_unit n hn)
      calc (G n * ∏ k ∈ (divisorSupport d).erase n, G k) *
            (((sylvesterNumerator d n : ℚ[X]) : PowerSeries ℚ) * Ring.inverse (G n))
          = ((sylvesterNumerator d n : ℚ[X]) : PowerSeries ℚ) *
              ((G n * Ring.inverse (G n)) * ∏ k ∈ (divisorSupport d).erase n, G k) := by ring
        _ = ((sylvesterNumerator d n : ℚ[X]) : PowerSeries ℚ) *
              ∏ k ∈ (divisorSupport d).erase n, G k := by rw [hinv, one_mul]
    rw [Finset.sum_congr rfl hterm]
    have hpf := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ))
      (sylvesterNumerator_partial_fraction hd)
    simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_prod] at hpf
    simpa [G] using hpf.symm
  have hseries : PowerSeries.mk (fun k : ℕ ↦ (scalarPartitionCount d k : ℚ)) =
      ∑ n ∈ divisorSupport d, PowerSeries.mk (sylvesterWave d n) :=
    hP_unit.mul_left_cancel (hLHS.trans hRHS.symm)
  have hcoeff := congrArg (PowerSeries.coeff s) hseries
  simpa using hcoeff

end SylvesterWaveDefs

section QuasiPolynomialAndBernoulli

private lemma one_sub_X_pow_mul_mk_eq_poly_implies_qp {n d : ℕ} (hn : 0 < n) (W : PowerSeries ℚ)
    (A : ℚ[X]) (hdeg : A.degree < (((d + 1) * n : ℕ) : WithBot ℕ))
    (hmul : (((1 - Polynomial.X ^ n) ^ (d + 1) : ℚ[X]) : PowerSeries ℚ) * W =
      (A : PowerSeries ℚ)) :
    ∃ P : Fin n → ℚ[X],
      (∀ r : Fin n, (P r).degree < ((d + 1 : ℕ) : WithBot ℕ)) ∧
      (∀ s : ℕ, W.coeff s = (P ⟨s % n, Nat.mod_lt s hn⟩).eval (s : ℚ)) := by
  let B₀ : PowerSeries ℚ := PowerSeries.mk fun q : ℕ ↦ ((Nat.choose (d + q) d : ℕ) : ℚ)
  let B : PowerSeries ℚ := PowerSeries.expand n hn.ne' B₀
  have hB₀ : B₀ * (1 - PowerSeries.X) ^ (d + 1) = 1 := by
    simpa [B₀] using PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℚ d
  have hB : B * (1 - PowerSeries.X ^ n) ^ (d + 1) = 1 := by
    have hexp := congrArg (PowerSeries.expand n hn.ne') hB₀
    simpa [B, map_mul, map_pow, map_sub, map_one, PowerSeries.expand_X] using hexp
  have hW : W = (A : PowerSeries ℚ) * B := by
    calc W = (B * (1 - PowerSeries.X ^ n) ^ (d + 1)) * W := by rw [hB, one_mul]
      _ = B * ((((1 - Polynomial.X ^ n) ^ (d + 1) : ℚ[X]) : PowerSeries ℚ) * W) := by
        push_cast; ring
      _ = (A : PowerSeries ℚ) * B := by rw [hmul, mul_comm]
  have hA_zero : ∀ k : ℕ, (d + 1) * n ≤ k → A.coeff k = 0 := fun k hk ↦
    Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg (WithBot.coe_le_coe.mpr hk))
  have hW_coeff : ∀ (r : Fin n) (q : ℕ),
      W.coeff (q * n + r.val) =
        ∑ j ∈ range (d + 1),
          if j ≤ q then A.coeff (j * n + r.val) * ((Nat.choose (d + (q - j)) d : ℕ) : ℚ)
          else 0 := by
    intro r q
    have hB_coeff : ∀ y : ℕ,
        B.coeff y = if n ∣ y then ((Nat.choose (d + y / n) d : ℕ) : ℚ) else 0 := by
      intro y
      dsimp only [B, B₀]
      rw [PowerSeries.coeff_expand n hn.ne']
      split_ifs with hdvd
      · rw [PowerSeries.coeff_mk]
      · rfl
    have hsplit_sum :
        ((A : PowerSeries ℚ) * B).coeff (q * n + r.val) =
          ∑ k ∈ range (q + 1), A.coeff ((q - k) * n + r.val) *
            ((Nat.choose (d + k) d : ℕ) : ℚ) := by
      rw [mul_comm (A : PowerSeries ℚ) B, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦
          B.coeff x * (A : PowerSeries ℚ).coeff y)]
      have hterm : ∀ m ∈ range (q * n + r.val + 1),
          B.coeff m * (A : PowerSeries ℚ).coeff (q * n + r.val - m) =
            if n ∣ m then A.coeff ((q - m / n) * n + r.val) *
              ((Nat.choose (d + m / n) d : ℕ) : ℚ)
            else 0 := by
        intro m hm
        rw [Polynomial.coeff_coe, hB_coeff]
        split_ifs with hdvd
        · rcases hdvd with ⟨k, rfl⟩
          have hk_le : k ≤ q := by
            have hle : n * k ≤ q * n + r.val := by
              have := Finset.mem_range.mp hm; omega
            have hlt : r.val < n := r.isLt
            nlinarith
          have hk_div : n * k / n = k := Nat.mul_div_right k hn
          have hsub_eq : q * n + r.val - n * k = (q - k) * n + r.val := by
            rw [mul_comm n k, Nat.sub_add_comm (Nat.mul_le_mul_right n hk_le), Nat.sub_mul]
          rw [hk_div, hsub_eq, mul_comm]
        · rw [zero_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      refine Finset.sum_bij (fun m _ ↦ m / n) (fun m hm ↦ ?_) (fun a ha b hb hab ↦ ?_)
        (fun k hk ↦ ⟨k * n, ?_, ?_⟩) (fun m _ ↦ rfl)
      · rw [Finset.mem_filter, Finset.mem_range] at hm
        rcases hm.2 with ⟨k, rfl⟩
        rw [Nat.mul_div_right k hn, Finset.mem_range]
        have hlt := r.isLt
        nlinarith
      · rw [Finset.mem_filter] at ha hb
        rcases ha.2 with ⟨ka, rfl⟩
        rcases hb.2 with ⟨kb, rfl⟩
        rw [Nat.mul_div_right ka hn, Nat.mul_div_right kb hn] at hab
        rw [hab]
      · rw [Finset.mem_filter, Finset.mem_range]
        have hklt := Finset.mem_range.mp hk
        exact ⟨by nlinarith [r.isLt], dvd_mul_left n k⟩
      · exact Nat.mul_div_cancel k hn
    rw [hW, hsplit_sum]
    have hrev : ∑ k ∈ range (q + 1),
        A.coeff ((q - k) * n + r.val) * ((Nat.choose (d + k) d : ℕ) : ℚ) =
        ∑ j ∈ range (q + 1),
          A.coeff (j * n + r.val) * ((Nat.choose (d + (q - j)) d : ℕ) : ℚ) := by
      rw [← Finset.sum_range_reflect (fun j ↦
        A.coeff (j * n + r.val) * ((Nat.choose (d + (q - j)) d : ℕ) : ℚ)) (q + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show q + 1 - 1 - k = q - k by omega, show q - (q - k) = k by omega]
    rw [hrev]
    let g : ℕ → ℚ := fun j ↦
      A.coeff (j * n + r.val) * ((Nat.choose (d + (q - j)) d : ℕ) : ℚ)
    have hsplit_left :
        ∑ j ∈ range (q + 1), g j =
          ∑ j ∈ range (min (q + 1) (d + 1)), g j := by
      refine (Finset.sum_subset (Finset.range_mono (min_le_left _ _)) fun j hj hjnot ↦ ?_).symm
      rw [Finset.mem_range] at hj hjnot
      have hge : d + 1 ≤ j := by omega
      have hle_mul : (d + 1) * n ≤ j * n + r.val := by
        nlinarith [Nat.le_add_right (j * n) r.val]
      simp [g, hA_zero (j * n + r.val) hle_mul]
    have hsplit_right :
        ∑ j ∈ range (d + 1), (if j ≤ q then g j else 0) =
          ∑ j ∈ range (min (q + 1) (d + 1)), g j := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hsplit_left, hsplit_right]
  let P_res : Fin n → ℚ[X] := fun r ↦
    ∑ j ∈ range (d + 1),
      Polynomial.C (A.coeff (j * n + r.val) / (d.factorial : ℚ)) *
        (_root_.descPochhammer ℚ d).comp
          (Polynomial.X + Polynomial.C ((d : ℚ) - (j : ℚ)))
  have hP_res_deg : ∀ r : Fin n, (P_res r).degree < ((d + 1 : ℕ) : WithBot ℕ) := by
    intro r
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (d + 1))).mpr fun j _ ↦ ?_
    have hcomp_deg :
        ((_root_.descPochhammer ℚ d).comp
          (Polynomial.X + Polynomial.C ((d : ℚ) - (j : ℚ)))).natDegree ≤ d := by
      refine (Polynomial.natDegree_comp_le).trans ?_
      rw [_root_.descPochhammer_natDegree, Polynomial.natDegree_X_add_C, mul_one]
    have hmul_deg :
        (Polynomial.C (A.coeff (j * n + r.val) / (d.factorial : ℚ)) *
          (_root_.descPochhammer ℚ d).comp
            (Polynomial.X + Polynomial.C ((d : ℚ) - (j : ℚ)))).degree ≤ (d : WithBot ℕ) := by
      refine (Polynomial.degree_mul_le _ _).trans ?_
      have hC_deg :
          (Polynomial.C (A.coeff (j * n + r.val) / (d.factorial : ℚ))).degree ≤ (0 : ℕ) :=
        Polynomial.degree_C_le
      have hcomp_deg' :
          ((_root_.descPochhammer ℚ d).comp
            (Polynomial.X + Polynomial.C ((d : ℚ) - (j : ℚ)))).degree ≤ (d : ℕ) :=
        Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hcomp_deg)
      simpa using add_le_add hC_deg hcomp_deg'
    exact lt_of_le_of_lt hmul_deg (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))
  have hP_res_eval : ∀ (r : Fin n) (q : ℕ),
      (P_res r).eval (q : ℚ) = W.coeff (q * n + r.val) := by
    intro r q
    rw [hW_coeff r q]
    dsimp only [P_res]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have hsub_cast : (q : ℚ) + ((d : ℚ) - (j : ℚ)) = ((q + (d - j) : ℕ) : ℚ) := by
      rw [← Nat.cast_sub hj_le, ← Nat.cast_add]
    split_ifs with hjq
    · have hcast : (q : ℚ) + ((d : ℚ) - (j : ℚ)) = ((d + (q - j) : ℕ) : ℚ) := by
        rw [hsub_cast, show q + (d - j) = d + (q - j) by omega]
      rw [hcast, _root_.descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      have hfac : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      field_simp [hfac]
    · have hlt : q < j := not_le.mp hjq
      have hcast : (q : ℚ) + ((d : ℚ) - (j : ℚ)) = ((q + d - j : ℕ) : ℚ) := by
        rw [hsub_cast, show q + (d - j) = q + d - j by omega]
      rw [hcast, _root_.descPochhammer_eval_natCast_of_lt (by omega), mul_zero]
  let P : Fin n → ℚ[X] := fun r ↦
    (P_res r).comp (Polynomial.C ((n : ℚ)⁻¹) * (Polynomial.X - Polynomial.C (r.val : ℚ)))
  refine ⟨P, fun r ↦ ?_, fun s ↦ ?_⟩
  · have hlin_deg :
        (Polynomial.C ((n : ℚ)⁻¹) * (Polynomial.X - Polynomial.C (r.val : ℚ))).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_sub_C]
    have hP_nat : (P r).natDegree ≤ d := by
      refine (Polynomial.natDegree_comp_le).trans ?_
      have hPr_nat : (P_res r).natDegree ≤ d := by
        by_cases hp0 : P_res r = 0
        · simp [hp0]
        · have h := hP_res_deg r
          rw [Polynomial.degree_eq_natDegree hp0] at h
          exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp h)
      exact (Nat.mul_le_mul_left _ hlin_deg).trans (by simpa using hPr_nat)
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP_nat))
  · set r : Fin n := ⟨s % n, Nat.mod_lt s hn⟩
    set q : ℕ := s / n
    have hs_eq : s = q * n + r.val := by
      simpa [q, r, mul_comm] using (Nat.div_add_mod s n).symm
    have hlin_eval :
        (Polynomial.C ((n : ℚ)⁻¹) * (Polynomial.X - Polynomial.C (r.val : ℚ))).eval (s : ℚ) =
          (q : ℚ) := by
      have hcast : (s : ℚ) = (q : ℚ) * (n : ℚ) + (r.val : ℚ) := by exact_mod_cast hs_eq
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
        hcast]
      field_simp [Nat.cast_ne_zero.mpr hn.ne']
      ring
    dsimp only [P]
    rw [Polynomial.eval_comp, hlin_eval, hP_res_eval r q, ← hs_eq]

variable {ι : Type*} [Fintype ι]

/-- Exact global quasi-polynomiality of each Sylvester wave: for every nonempty finite family of
positive weights `d : ι → ℕ` and every divisor $n \in \mathrm{divisorSupport}(d)$, the wave
$s \mapsto W_n(s, \mathbf{d})$ is a quasi-polynomial of period $n$ whose constituent polynomials all
have degree strictly less than `divisorMultiplicity d n` (with no initial transient). -/
theorem sylvesterWave_exists_constituents [Nonempty ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i) {n : ℕ}
    (hn : n ∈ divisorSupport d) :
    ∃ P : Fin n → ℚ[X],
      (∀ r : Fin n, (P r).degree < (divisorMultiplicity d n : WithBot ℕ)) ∧
      (∀ s : ℕ, sylvesterWave d n s = (P ⟨s % n, Nat.mod_lt s (pos_of_mem_divisorSupport hn)⟩).eval
        (s : ℚ)) := by
  have hn_pos : 0 < n := pos_of_mem_divisorSupport hn
  have hm_pos : 0 < divisorMultiplicity d n := (divisorMultiplicity_pos_iff hd).mpr hn
  set m : ℕ := divisorMultiplicity d n
  set m' : ℕ := m - 1
  have hm_eq : m = m' + 1 := (Nat.sub_add_cancel hm_pos).symm
  let H : ℚ[X] := -∏ k ∈ n.properDivisors, Polynomial.cyclotomic k ℚ
  have hH_mul : H * Polynomial.cyclotomic n ℚ = 1 - Polynomial.X ^ n := by
    have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn_pos ℚ
    rw [← Nat.cons_self_properDivisors hn_pos.ne', Finset.prod_cons] at hprod
    calc H * Polynomial.cyclotomic n ℚ
        = -(Polynomial.cyclotomic n ℚ * ∏ k ∈ n.properDivisors, Polynomial.cyclotomic k ℚ) := by
          dsimp only [H]; ring
      _ = -(Polynomial.X ^ n - 1) := by rw [hprod]
      _ = 1 - Polynomial.X ^ n := by ring
  have hH_monic_neg : (-H).Monic := by
    simpa [H] using Polynomial.monic_prod_of_monic n.properDivisors _ fun k _ ↦
      Polynomial.cyclotomic.monic k ℚ
  have hH_ne : H ≠ 0 := neg_ne_zero.mp hH_monic_neg.ne_zero
  have hH_deg : H.natDegree + (Polynomial.cyclotomic n ℚ).natDegree = n := by
    have hdeg1 : (H * Polynomial.cyclotomic n ℚ).natDegree =
        H.natDegree + (Polynomial.cyclotomic n ℚ).natDegree :=
      Polynomial.natDegree_mul hH_ne (Polynomial.cyclotomic_ne_zero n ℚ)
    have hdeg2 : (1 - Polynomial.X ^ n : ℚ[X]).natDegree = n := by
      rw [show (1 - Polynomial.X ^ n : ℚ[X]) = -(Polynomial.X ^ n - Polynomial.C 1) by simp,
        Polynomial.natDegree_neg, Polynomial.natDegree_X_pow_sub_C]
    rw [← hdeg1, hH_mul, hdeg2]
  let A : ℚ[X] := sylvesterNumerator d n * H ^ m
  have hA_deg : A.degree < ((m * n : ℕ) : WithBot ℕ) := by
    have hnum_deg : (sylvesterNumerator d n).degree <
        (m * (Polynomial.cyclotomic n ℚ).natDegree : ℕ) := by
      have h1 := sylvesterNumerator_degree_lt hd hn
      have hG_monic : ((Polynomial.cyclotomic n ℚ) ^ m).Monic :=
        (Polynomial.cyclotomic.monic n ℚ).pow m
      rw [Polynomial.degree_eq_natDegree hG_monic.ne_zero, Polynomial.natDegree_pow] at h1
      exact h1
    have hHm_deg : (H ^ m).degree ≤ (m * H.natDegree : ℕ) :=
      Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr Polynomial.natDegree_pow_le)
    refine (Polynomial.degree_mul_le _ _).trans_lt ?_
    have hsum : m * (Polynomial.cyclotomic n ℚ).natDegree + m * H.natDegree = m * n := by
      rw [← mul_add, add_comm, hH_deg]
    have hsum_cast : ((m * (Polynomial.cyclotomic n ℚ).natDegree : ℕ) : WithBot ℕ) +
        ((m * H.natDegree : ℕ) : WithBot ℕ) = ((m * n : ℕ) : WithBot ℕ) := by
      rw [← Nat.cast_add, hsum]
    rw [← hsum_cast]
    exact WithBot.add_lt_add_of_lt_of_le
      (Polynomial.degree_ne_bot.mpr (pow_ne_zero m hH_ne)) hnum_deg hHm_deg
  have hmul_ps :
      (((1 - Polynomial.X ^ n) ^ m : ℚ[X]) : PowerSeries ℚ) * PowerSeries.mk (sylvesterWave d n) =
        (A : PowerSeries ℚ) := by
    rw [mk_sylvesterWave_eq hd hn]
    have hpow : (1 - Polynomial.X ^ n : ℚ[X]) ^ m = H ^ m * (Polynomial.cyclotomic n ℚ) ^ m := by
      rw [← hH_mul, mul_pow]
    have hinv : (((Polynomial.cyclotomic n ℚ ^ m : ℚ[X]) : PowerSeries ℚ)) *
        Ring.inverse (((Polynomial.cyclotomic n ℚ ^ m : ℚ[X]) : PowerSeries ℚ)) = 1 :=
      Ring.mul_inverse_cancel _ (isUnit_cyclotomic_pow_powerSeries hn_pos)
    calc (((1 - Polynomial.X ^ n) ^ m : ℚ[X]) : PowerSeries ℚ) *
          (((sylvesterNumerator d n : ℚ[X]) : PowerSeries ℚ) *
            Ring.inverse (((Polynomial.cyclotomic n ℚ ^ m : ℚ[X]) : PowerSeries ℚ)))
        = (((sylvesterNumerator d n * H ^ m : ℚ[X]) : PowerSeries ℚ)) *
            ((((Polynomial.cyclotomic n ℚ ^ m : ℚ[X]) : PowerSeries ℚ)) *
              Ring.inverse (((Polynomial.cyclotomic n ℚ ^ m : ℚ[X]) : PowerSeries ℚ))) := by
          rw [hpow, Polynomial.coe_mul, Polynomial.coe_mul]; ring
      _ = (A : PowerSeries ℚ) := by rw [hinv, mul_one]
  rw [hm_eq] at hA_deg hmul_ps ⊢
  simpa using one_sub_X_pow_mul_mk_eq_poly_implies_qp hn_pos (PowerSeries.mk (sylvesterWave d n)) A
    hA_deg hmul_ps

/-- Every Sylvester wave `PaperLib.Combinatorics.sylvesterWave d n`
($n \in \mathrm{divisorSupport}(d)$) is globally a quasi-polynomial of period $n$ over
$\mathbb{Q}$. -/
theorem sylvesterWave_isQuasiPolynomialOfPeriod [Nonempty ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i)
    {n : ℕ} (hn : n ∈ divisorSupport d) :
    IsQuasiPolynomialOfPeriod ℚ n (sylvesterWave d n) := by
  obtain ⟨P, _, hP⟩ := sylvesterWave_exists_constituents hd hn
  exact ⟨pos_of_mem_divisorSupport hn, P, hP⟩

/-- Every Sylvester wave `PaperLib.Combinatorics.sylvesterWave d n` is a quasi-polynomial over
$\mathbb{Q}$. -/
theorem sylvesterWave_isQuasiPolynomial [Nonempty ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i) (n : ℕ) :
    IsQuasiPolynomial ℚ (sylvesterWave d n) := by
  by_cases hn : n ∈ divisorSupport d
  · exact (sylvesterWave_isQuasiPolynomialOfPeriod hd hn).isQuasiPolynomial
  · exact ⟨1, zero_lt_one, fun _ ↦ 0, fun s ↦ by simp [sylvesterWave_of_notMem hn s]⟩

/-- The scalar partition counting function $s \mapsto W(s, \mathbf{d})$ is globally a
quasi-polynomial of period $\mathrm{lcm}\{n \in \mathrm{divisorSupport}(d)\}$ over $\mathbb{Q}$
(with zero initial transient). -/
theorem scalarPartitionCount_isQuasiPolynomialOfPeriod_lcm [Nonempty ι] {d : ι → ℕ}
    (hd : ∀ i, 0 < d i) :
    IsQuasiPolynomialOfPeriod ℚ ((divisorSupport d).lcm id)
      (fun s : ℕ ↦ (scalarPartitionCount d s : ℚ)) := by
  let L : ℕ := (divisorSupport d).lcm id
  have hL_ne : L ≠ 0 := by
    refine Finset.lcm_ne_zero_iff.mpr fun n hn ↦ ?_
    exact (pos_of_mem_divisorSupport hn).ne'
  have hL_pos : 0 < L := Nat.pos_of_ne_zero hL_ne
  have hsum : ∀ S : Finset ℕ, S ⊆ divisorSupport d →
      IsQuasiPolynomialOfPeriod ℚ L (fun s : ℕ ↦ ∑ n ∈ S, sylvesterWave d n s) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      simpa using (isQuasiPolynomialOfPeriod_const (0 : ℚ)).of_dvd (one_dvd L) hL_pos
    | @insert a S ha ih =>
      have ha_mem : a ∈ divisorSupport d := hS (Finset.mem_insert_self a S)
      have hS_sub : S ⊆ divisorSupport d := fun x hx ↦ hS (Finset.mem_insert_of_mem hx)
      have ha_qp : IsQuasiPolynomialOfPeriod ℚ L (sylvesterWave d a) :=
        (sylvesterWave_isQuasiPolynomialOfPeriod hd ha_mem).of_dvd
          (Finset.dvd_lcm ha_mem) hL_pos
      simpa [Finset.sum_insert ha] using ha_qp.add (ih hS_sub)
  rcases hsum (divisorSupport d) Subset.rfl with ⟨_, P, hP⟩
  refine ⟨hL_pos, P, fun s ↦ ?_⟩
  dsimp only
  rw [scalarPartitionCount_eq_sum_sylvesterWave hd s]
  exact hP s

/-- The scalar partition counting function $s \mapsto W(s, \mathbf{d})$ is a quasi-polynomial
over $\mathbb{Q}$. -/
theorem scalarPartitionCount_isQuasiPolynomial [Nonempty ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i) :
    IsQuasiPolynomial ℚ (fun s : ℕ ↦ (scalarPartitionCount d s : ℚ)) :=
  (scalarPartitionCount_isQuasiPolynomialOfPeriod_lcm hd).isQuasiPolynomial

/-- **Bernoulli-basis expansion of Sylvester waves**: for every nonempty family of positive weights
`d : ι → ℕ` and divisor $n \in \mathrm{divisorSupport}(d)$, the constituent polynomials $P_r$ of
$W_n(s, \mathbf{d})$ lie in the $\mathbb{Q}$-span of $\{B_k(X) : k < m(n)\}$ and expand uniquely in
`Polynomial.bernoulliBasis` over `k < divisorMultiplicity d n`. -/
theorem sylvesterWave_constituents_in_bernoulliBasis [Nonempty ι] {d : ι → ℕ}
    (hd : ∀ i, 0 < d i) {n : ℕ} (hn : n ∈ divisorSupport d) :
    ∃ P : Fin n → ℚ[X],
      (∀ r : Fin n,
        P r ∈ Submodule.span ℚ (Polynomial.bernoulli '' Set.Iic (divisorMultiplicity d n - 1)) ∧
        P r = ∑ k ∈ range (divisorMultiplicity d n),
          (Polynomial.bernoulliBasis.repr (P r) k) • Polynomial.bernoulli k) ∧
      (∀ s : ℕ, sylvesterWave d n s =
        (P ⟨s % n, Nat.mod_lt s (pos_of_mem_divisorSupport hn)⟩).eval (s : ℚ)) := by
  classical
  obtain ⟨P, hdeg, hP⟩ := sylvesterWave_exists_constituents hd hn
  set m : ℕ := divisorMultiplicity d n
  have hm_pos : 0 < m := (divisorMultiplicity_pos_iff hd).mpr hn
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
  refine ⟨P, fun r ↦ ?_, hP⟩
  have hmem_span : P r ∈ Submodule.span ℚ (Polynomial.bernoulli '' Set.Iic (m - 1)) := by
    rw [Polynomial.span_bernoulli_Iic_eq_degreeLE, ← Polynomial.degreeLT_succ_eq_degreeLE,
      hm_eq, Polynomial.mem_degreeLT]
    exact hdeg r
  refine ⟨hmem_span, ?_⟩
  rw [Submodule.mem_span_image_iff_exists_fun] at hmem_span
  rcases hmem_span with ⟨s, hs_sub, c, hc_eq⟩
  have hrepr_vanish : ∀ k : ℕ, m ≤ k → Polynomial.bernoulliBasis.repr (P r) k = 0 := by
    intro k hk
    rw [← hc_eq, map_sum]
    change (FunLike.evalAddMonoidHom (ℕ →₀ ℚ) k)
      (∑ i : s, Polynomial.bernoulliBasis.repr (c i • Polynomial.bernoulli i.val)) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj_le : j.val ≤ m - 1 := hs_sub j.property
    have hjk : k ≠ j.val := by omega
    have hbasis_j : Polynomial.bernoulli j.val = Polynomial.bernoulliBasis j.val :=
      (Polynomial.bernoulliBasis_apply j.val).symm
    simp only [FunLike.evalAddMonoidHom_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, hbasis_j, Polynomial.bernoulliBasis.repr_self, Finsupp.single_apply,
      ite_eq_right hjk, mul_zero]
  have hsupp_sub : (Polynomial.bernoulliBasis.repr (P r)).support ⊆ range m := by
    intro k hk
    rw [Finset.mem_range]
    by_contra hge
    exact (Finsupp.mem_support_iff.mp hk) (hrepr_vanish k (not_lt.mp hge))
  have hdecomp : P r = (Polynomial.bernoulliBasis.repr (P r)).sum fun k a ↦
      a • Polynomial.bernoulliBasis k := by
    simpa [Finsupp.linearCombination_apply] using
      (Polynomial.bernoulliBasis.linearCombination_repr (P r)).symm
  rw [Finsupp.sum_of_support_subset _ hsupp_sub _
    (fun k _ ↦ zero_smul ℚ (Polynomial.bernoulliBasis k))] at hdecomp
  refine hdecomp.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Polynomial.bernoulliBasis_apply]

/- Non-vacuity and exact evaluation witness for `d = ![1, 2]`:
`divisorSupport d = {1, 2}`, $W_1(s, \{1, 2\}) = \frac{2s + 3}{4}$,
$W_2(s, \{1, 2\}) = \frac{(-1)^s}{4}$, and
$W_1(4, \{1, 2\}) + W_2(4, \{1, 2\}) = W(4, \{1, 2\}) = 3$. -/
example :
    let d : Fin 2 → ℕ := ![1, 2]
    divisorSupport d = {1, 2} ∧
      (∀ s : ℕ, sylvesterWave d 1 s = (2 * (s : ℚ) + 3) / 4) ∧
      (∀ s : ℕ, sylvesterWave d 2 s = (-1 : ℚ) ^ s / 4) ∧
      sylvesterWave d 1 4 + sylvesterWave d 2 4 = (scalarPartitionCount d 4 : ℚ) ∧
      (scalarPartitionCount d 4 : ℚ) = 3 := by
  let d : Fin 2 → ℕ := ![1, 2]
  have hd : ∀ i : Fin 2, 0 < d i := by intro i; fin_cases i <;> decide
  have hsupp : divisorSupport d = {1, 2} := by
    ext n
    rw [mem_divisorSupport hd]
    simp only [Fin.exists_fin_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_insert, mem_singleton, d]
    constructor
    · rintro ⟨hn, hdvd1 | hdvd2⟩
      · have h1 : n = 1 := Nat.eq_one_of_dvd_one hdvd1
        exact Or.inl h1
      · have h2 := Nat.le_of_dvd (by decide) hdvd2
        omega
    · rintro (rfl | rfl)
      · exact ⟨by decide, Or.inl (dvd_refl 1)⟩
      · exact ⟨by decide, Or.inr (dvd_refl 2)⟩
  have hm1 : divisorMultiplicity d 1 = 2 := by
    rw [divisorMultiplicity_def]
    decide
  have hm2 : divisorMultiplicity d 2 = 1 := by
    rw [divisorMultiplicity_def]
    decide
  let r0 : ℕ → ℚ[X] := fun n ↦
    if n = 1 then Polynomial.C (3 / 4) - Polynomial.C (1 / 4) * Polynomial.X
    else if n = 2 then Polynomial.C (1 / 4)
    else 0
  have hr0_eq : r0 = sylvesterNumerator d := by
    refine sylvesterNumerator_unique hd ?_ ?_ ?_
    · intro n hn
      rw [hsupp, mem_insert, mem_singleton] at hn
      rcases hn with rfl | rfl
      · rw [hm1, Polynomial.cyclotomic_one]
        have h1 : (r0 1).degree ≤ (1 : ℕ) := by
          dsimp only [r0]
          rw [ite_eq_left rfl]
          refine (Polynomial.degree_sub_le _ _).trans (max_le
            (Polynomial.degree_C_le.trans (by decide)) ?_)
          exact (Polynomial.degree_mul_le _ _).trans (by simp)
        have h2 : ((Polynomial.X - 1 : ℚ[X]) ^ 2).degree = (2 : ℕ) := by
          have hm : ((Polynomial.X - 1 : ℚ[X]) ^ 2).Monic := (Polynomial.monic_X_sub_C 1).pow 2
          rw [Polynomial.degree_eq_natDegree hm.ne_zero, Polynomial.natDegree_pow,
            ← Polynomial.C_1, Polynomial.natDegree_X_sub_C, mul_one]
        rw [h2]
        exact lt_of_le_of_lt h1 (by decide)
      · rw [hm2, pow_one, Polynomial.cyclotomic_two]
        have h1 : (r0 2).degree ≤ (0 : ℕ) := by
          dsimp only [r0]
          rw [ite_eq_right (by decide), ite_eq_left rfl]
          exact Polynomial.degree_C_le
        have h2 : (Polynomial.X + 1 : ℚ[X]).degree = (1 : ℕ) := Polynomial.degree_X_add_C 1
        rw [h2]
        exact lt_of_le_of_lt h1 (by decide)
    · intro n hn
      rw [hsupp, mem_insert, mem_singleton] at hn
      push Not at hn
      dsimp only [r0]
      rw [ite_eq_right hn.1, ite_eq_right hn.2]
    · rw [hsupp, Fintype.card_fin, Finset.sum_pair (by decide)]
      have he1 : ({1, 2} : Finset ℕ).erase 1 = {2} := by decide
      have he2 : ({1, 2} : Finset ℕ).erase 2 = {1} := by decide
      rw [he1, he2, Finset.prod_singleton, Finset.prod_singleton, hm1, hm2,
        Polynomial.cyclotomic_one, Polynomial.cyclotomic_two]
      dsimp only [r0]
      rw [ite_eq_left rfl, ite_eq_right (by decide : (2 : ℕ) ≠ 1), ite_eq_left rfl]
      have hc34 : Polynomial.C (3 / 4 : ℚ) = Polynomial.C (1 / 4 : ℚ) * 3 := by
        rw [← map_ofNat (Polynomial.C : ℚ →+* ℚ[X]) 3, ← Polynomial.C_mul]
        norm_num
      have h4 : Polynomial.C (1 / 4 : ℚ) * 4 = 1 := by
        rw [← map_ofNat (Polynomial.C : ℚ →+* ℚ[X]) 4, ← Polynomial.C_mul]
        norm_num
      calc (-1 : ℚ[X]) ^ 2
          = 1 := by ring
        _ = Polynomial.C (1 / 4 : ℚ) * 4 := h4.symm
        _ = Polynomial.C (1 / 4 : ℚ) *
              ((3 - Polynomial.X) * (Polynomial.X + 1) + (Polynomial.X - 1) ^ 2) := by ring
        _ = (Polynomial.C (3 / 4) - Polynomial.C (1 / 4) * Polynomial.X) *
              (Polynomial.X + 1) ^ 1 +
              Polynomial.C (1 / 4) * (Polynomial.X - 1) ^ 2 := by
            rw [hc34]; ring
  have hnum1 :
      sylvesterNumerator d 1 = Polynomial.C (3 / 4) - Polynomial.C (1 / 4) * Polynomial.X := by
    rw [← hr0_eq]
    simp [r0]
  have hnum2 : sylvesterNumerator d 2 = Polynomial.C (1 / 4) := by
    rw [← hr0_eq]
    simp [r0]
  have hw1 : ∀ s : ℕ, sylvesterWave d 1 s = (2 * (s : ℚ) + 3) / 4 := by
    intro s
    have h1mem : 1 ∈ divisorSupport d := by rw [hsupp]; simp
    have hG1 : IsUnit (((Polynomial.cyclotomic 1 ℚ ^ divisorMultiplicity d 1 : ℚ[X]) :
        PowerSeries ℚ)) := isUnit_cyclotomic_pow_powerSeries (by decide)
    have hmul :
        (((Polynomial.cyclotomic 1 ℚ ^ divisorMultiplicity d 1 : ℚ[X]) : PowerSeries ℚ)) *
          PowerSeries.mk (fun k : ℕ ↦ (2 * (k : ℚ) + 3) / 4) =
          ((sylvesterNumerator d 1 : ℚ[X]) : PowerSeries ℚ) := by
      rw [hm1, Polynomial.cyclotomic_one, hnum1]
      set F : PowerSeries ℚ := PowerSeries.mk fun k : ℕ ↦ (2 * (k : ℚ) + 3) / 4
      have h2C : PowerSeries.C (2 : ℚ) = 2 := map_ofNat PowerSeries.C 2
      have hsq : (((Polynomial.X - 1 : ℚ[X]) ^ 2 : ℚ[X]) : PowerSeries ℚ) * F =
          F - PowerSeries.C (2 : ℚ) * (PowerSeries.X ^ 1 * F) + PowerSeries.X ^ 2 * F := by
        rw [h2C]
        push_cast
        ring
      rw [hsq]
      ext k
      rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
        PowerSeries.coeff_X_pow_mul', Polynomial.coeff_coe, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      rcases k with _ | _ | k
      · simp [F]
      · simp [F]; ring
      · simp only [show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega, ↓reduceIte,
          show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, F, PowerSeries.coeff_mk]
        rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
        push_cast; ring
    have hps_eq : PowerSeries.mk (sylvesterWave d 1) =
        PowerSeries.mk (fun k : ℕ ↦ (2 * (k : ℚ) + 3) / 4) := by
      refine hG1.mul_left_cancel ?_
      calc (((Polynomial.cyclotomic 1 ℚ ^ divisorMultiplicity d 1 : ℚ[X]) : PowerSeries ℚ)) *
            PowerSeries.mk (sylvesterWave d 1)
          = ((sylvesterNumerator d 1 : ℚ[X]) : PowerSeries ℚ) *
              ((((Polynomial.cyclotomic 1 ℚ ^ divisorMultiplicity d 1 : ℚ[X]) :
                  PowerSeries ℚ)) *
                Ring.inverse (((Polynomial.cyclotomic 1 ℚ ^ divisorMultiplicity d 1 : ℚ[X]) :
                  PowerSeries ℚ))) := by
            rw [mk_sylvesterWave_eq hd h1mem]; ring
        _ = ((sylvesterNumerator d 1 : ℚ[X]) : PowerSeries ℚ) := by
            rw [Ring.mul_inverse_cancel _ hG1, mul_one]
        _ = _ := hmul.symm
    simpa using congrArg (PowerSeries.coeff s) hps_eq
  have hw2 : ∀ s : ℕ, sylvesterWave d 2 s = (-1 : ℚ) ^ s / 4 := by
    intro s
    have h2mem : 2 ∈ divisorSupport d := by rw [hsupp]; simp
    have hG2 : IsUnit (((Polynomial.cyclotomic 2 ℚ ^ divisorMultiplicity d 2 : ℚ[X]) :
        PowerSeries ℚ)) := isUnit_cyclotomic_pow_powerSeries (by decide)
    have hmul :
        (((Polynomial.cyclotomic 2 ℚ ^ divisorMultiplicity d 2 : ℚ[X]) : PowerSeries ℚ)) *
          PowerSeries.mk (fun k : ℕ ↦ (-1 : ℚ) ^ k / 4) =
          ((sylvesterNumerator d 2 : ℚ[X]) : PowerSeries ℚ) := by
      rw [hm2, pow_one, Polynomial.cyclotomic_two, hnum2]
      set F : PowerSeries ℚ := PowerSeries.mk fun k : ℕ ↦ (-1 : ℚ) ^ k / 4
      have hlin : (((Polynomial.X + 1 : ℚ[X]) : PowerSeries ℚ)) * F =
          PowerSeries.X ^ 1 * F + F := by
        push_cast; ring
      rw [hlin]
      ext k
      rw [map_add, PowerSeries.coeff_X_pow_mul', Polynomial.coeff_coe, Polynomial.coeff_C]
      rcases k with _ | k
      · simp [F]
      · simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, show k + 1 ≠ 0 by omega, F,
          PowerSeries.coeff_mk, Nat.add_sub_cancel]
        rw [pow_succ']
        ring
    have hps_eq : PowerSeries.mk (sylvesterWave d 2) =
        PowerSeries.mk (fun k : ℕ ↦ (-1 : ℚ) ^ k / 4) := by
      refine hG2.mul_left_cancel ?_
      calc (((Polynomial.cyclotomic 2 ℚ ^ divisorMultiplicity d 2 : ℚ[X]) : PowerSeries ℚ)) *
            PowerSeries.mk (sylvesterWave d 2)
          = ((sylvesterNumerator d 2 : ℚ[X]) : PowerSeries ℚ) *
              ((((Polynomial.cyclotomic 2 ℚ ^ divisorMultiplicity d 2 : ℚ[X]) :
                  PowerSeries ℚ)) *
                Ring.inverse (((Polynomial.cyclotomic 2 ℚ ^ divisorMultiplicity d 2 : ℚ[X]) :
                  PowerSeries ℚ))) := by
            rw [mk_sylvesterWave_eq hd h2mem]; ring
        _ = ((sylvesterNumerator d 2 : ℚ[X]) : PowerSeries ℚ) := by
            rw [Ring.mul_inverse_cancel _ hG2, mul_one]
        _ = _ := hmul.symm
    simpa using congrArg (PowerSeries.coeff s) hps_eq
  have hsum4 : sylvesterWave d 1 4 + sylvesterWave d 2 4 = (scalarPartitionCount d 4 : ℚ) := by
    change sylvesterWave d 1 4 + sylvesterWave d 2 4 = (scalarPartitionCount d ((4 : ℕ) : ℤ) : ℚ)
    rw [scalarPartitionCount_eq_sum_sylvesterWave hd 4, hsupp, Finset.sum_pair (by decide)]
  have hval4 : (scalarPartitionCount d 4 : ℚ) = 3 := by
    simpa [d] using congrArg (Nat.cast : ℕ → ℚ) scalarPartitionCount_one_two_four
  exact ⟨hsupp, hw1, hw2, hsum4, hval4⟩

end QuasiPolynomialAndBernoulli

end PaperLib.Combinatorics
