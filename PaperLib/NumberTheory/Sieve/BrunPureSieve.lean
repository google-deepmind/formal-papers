module

public import PaperLib.NumberTheory.Sieve.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Primorial

/-!
# Pure Combinatorial Sieve Setup, Sandwich Bounds, and Multi-Interval Brun Weights

This module develops the combinatorial sieve setup with excluded primes, upper/lower Möbius
sieve-weight sandwich inequalities, Bonferroni's alternating sieve inequalities, and multi-interval
Brun pure-sieve weights with their finite Euler-product approximation:
* `Nat.totalSieveMass`, `Nat.siftingPrimes`, `Nat.siftingPrimeProd`, `Nat.siftedSeqSum`,
  `Nat.progressionSeqSum`, `Nat.progressionRemainder`, `Nat.sieveDivisors`, and `BoundingSieve`
  bridges;
* `Nat.IsSupportedOnSieveDivisors`, `Nat.moebiusSieveWeight`, sandwich bounds, and Legendre–Möbius;
* `Nat.truncatedMoebiusWeight`, `Nat.filteredTruncatedMoebiusWeight`, `Nat.brunInd`,
  `Nat.brunWeight`, `Finset.brunPowersetSum`, and `Finset.brunTheta`.

## Main declarations

- `Nat.totalSieveMass`, `Nat.siftingPrimes`, `Nat.siftingPrimeProd`, `Nat.siftedSeqSum`,
  `Nat.progressionSeqSum`, `Nat.progressionRemainder`, `Nat.sieveDivisors`
- `BoundingSieve.multSum_eq_progressionSeqSum`, `BoundingSieve.rem_eq_progressionRemainder`,
  `BoundingSieve.siftedSum_eq_siftedSeqSum`
- `Nat.IsSupportedOnSieveDivisors`, `Nat.moebiusSieveWeight`,
  `Nat.siftedSeqSum_le_main_add_rem_of_isUpperMoebius`,
  `Nat.main_sub_rem_le_siftedSeqSum_of_isLowerMoebius`, `Nat.siftedSeqSum_eq_moebius_main_add_rem`
- `Nat.truncatedMoebiusWeight`, `Nat.filteredTruncatedMoebiusWeight`, `Nat.brunInd`,
  `Nat.brunWeight`, `Nat.isUpperMoebius_brunWeight_true`, `Nat.isLowerMoebius_brunWeight_false`,
  `Nat.isUpperMoebius_truncatedMoebiusWeight_even`, `Nat.isLowerMoebius_truncatedMoebiusWeight_odd`
- `Finset.brunPowersetSum`, `Finset.brunTheta`, `Nat.brunPowersetSum_brunInd_true_nonneg`,
  `Nat.brunPowersetSum_brunInd_true_le`, `Nat.le_brunPowersetSum_brunInd_false`

## References

* Yuchen Ding, *A counterexample of two Romanov type conjectures*, arXiv:2205.08511 (2022)
  (source licensed under CC BY 4.0).
-/
@[expose] public section
namespace Nat
/-- The total mass $X(a, N) := \sum_{n=1}^N a_n$ of a finite sequence $(a_n)_{1 \le n \le N}$. -/
def totalSieveMass (a : ℕ → ℝ) (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, a n

/-- Definitional formula for `Nat.totalSieveMass`. -/
lemma totalSieveMass_def (a : ℕ → ℝ) (N : ℕ) : totalSieveMass a N = ∑ n ∈ Finset.Icc 1 N, a n := rfl

/-- At $N = 0$, `Nat.totalSieveMass` vanishes. -/
@[simp, grind =] lemma totalSieveMass_zero (a : ℕ → ℝ) : totalSieveMass a 0 = 0 := by
  simp [totalSieveMass_def]

/-- For a constant sequence $c$, `Nat.totalSieveMass` evaluates to $N \cdot c$. -/
@[simp] lemma totalSieveMass_const (c : ℝ) (N : ℕ) : totalSieveMass (fun _ ↦ c) N = N * c := by
  simp [totalSieveMass_def]

/-- The finite set of sifting primes $p \le \lfloor z \rfloor_+$ outside a finite set $B$. -/
noncomputable def siftingPrimes (B : Finset ℕ) (z : ℝ) : Finset ℕ :=
  (Finset.range (⌊z⌋₊ + 1)).filter (fun p ↦ p.Prime ∧ p ∉ B)

/-- Definitional formula for `Nat.siftingPrimes`. -/
lemma siftingPrimes_def (B : Finset ℕ) (z : ℝ) :
    siftingPrimes B z = (Finset.range (⌊z⌋₊ + 1)).filter (fun p ↦ p.Prime ∧ p ∉ B) := rfl

/-- Membership characterization for `Nat.siftingPrimes`. -/
@[simp, grind =] lemma mem_siftingPrimes_iff {B : Finset ℕ} {z : ℝ} {p : ℕ} :
    p ∈ siftingPrimes B z ↔ p < ⌊z⌋₊ + 1 ∧ p.Prime ∧ p ∉ B :=
  Finset.mem_filter.trans <| by rw [Finset.mem_range]

/-- For $z \ge 0$, $p \in \mathcal{P}(B, z)$ iff $p$ is prime, $p \notin B$, and $p \le z$. -/
theorem mem_siftingPrimes_iff_le {B : Finset ℕ} {z : ℝ} (hz : 0 ≤ z) {p : ℕ} :
    p ∈ siftingPrimes B z ↔ p.Prime ∧ p ∉ B ∧ (p : ℝ) ≤ z := by
  rw [mem_siftingPrimes_iff, Nat.lt_succ_iff, Nat.le_floor_iff hz]; tauto

/-- Every element of `Nat.siftingPrimes B z` is prime. -/
lemma prime_of_mem_siftingPrimes {B : Finset ℕ} {z : ℝ} {p : ℕ} (hp : p ∈ siftingPrimes B z) :
    p.Prime := (mem_siftingPrimes_iff.mp hp).2.1

/-- Every element of `Nat.siftingPrimes B z` lies outside the excluded set $B$. -/
lemma notMem_of_mem_siftingPrimes {B : Finset ℕ} {z : ℝ} {p : ℕ} (hp : p ∈ siftingPrimes B z) :
    p ∉ B := (mem_siftingPrimes_iff.mp hp).2.2

/-- Every element of `Nat.siftingPrimes B z` satisfies $p \le \lfloor z \rfloor_+$. -/
lemma le_floor_of_mem_siftingPrimes {B : Finset ℕ} {z : ℝ} {p : ℕ} (hp : p ∈ siftingPrimes B z) :
    p ≤ ⌊z⌋₊ := Nat.lt_succ_iff.mp (mem_siftingPrimes_iff.mp hp).1

/-- For any finite set $B \subseteq \mathbb{N}$ and $z \in \mathbb{R}$,
$\mathcal{P}(B, z) = \mathrm{primesLE}(\lfloor z \rfloor_+) \setminus B$. -/
theorem siftingPrimes_eq_primesLE_sdiff (B : Finset ℕ) (z : ℝ) :
    siftingPrimes B z = Nat.primesLE ⌊z⌋₊ \ B := by
  ext p; refine ⟨fun hp ↦ Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr
    ⟨le_floor_of_mem_siftingPrimes hp, prime_of_mem_siftingPrimes hp⟩,
      notMem_of_mem_siftingPrimes hp⟩, fun hp ↦ ?_⟩
  rcases Finset.mem_sdiff.mp hp with ⟨hpz, hpB⟩
  exact mem_siftingPrimes_iff.mpr ⟨Nat.lt_succ_of_le (Nat.le_of_mem_primesLE hpz),
    Nat.prime_of_mem_primesLE hpz, hpB⟩

/-- With no excluded primes, $\mathcal{P}(\emptyset, z)$ equals `Nat.primesLE ⌊z⌋₊`. -/
@[simp, grind =] theorem siftingPrimes_empty (z : ℝ) : siftingPrimes ∅ z = Nat.primesLE ⌊z⌋₊ := by
  rw [siftingPrimes_eq_primesLE_sdiff, Finset.sdiff_empty]

/-- The sifting prime product $P_z(B, z) := \prod_{p \in \mathcal{P}(B, z)} p$. -/
noncomputable def siftingPrimeProd (B : Finset ℕ) (z : ℝ) : ℕ := ∏ p ∈ siftingPrimes B z, p

/-- Definitional formula for `Nat.siftingPrimeProd`. -/
lemma siftingPrimeProd_def (B : Finset ℕ) (z : ℝ) :
    siftingPrimeProd B z = ∏ p ∈ siftingPrimes B z, p := rfl

/-- For every finite set $B \subseteq \mathbb{N}$ and $z \in \mathbb{R}$, $P_z(B, z) > 0$. -/
theorem siftingPrimeProd_pos (B : Finset ℕ) (z : ℝ) : 0 < siftingPrimeProd B z :=
  Finset.prod_pos fun _ hp ↦ (prime_of_mem_siftingPrimes hp).pos

/-- For every finite set $B \subseteq \mathbb{N}$ and $z \in \mathbb{R}$, $P_z(B, z)$ is
squarefree. -/
theorem squarefree_siftingPrimeProd (B : Finset ℕ) (z : ℝ) : Squarefree (siftingPrimeProd B z) := by
  rw [siftingPrimeProd_def]
  exact Finset.squarefree_prod_of_pairwise_isCoprime
    (fun _ hp _ hq hpq ↦ coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (prime_of_mem_siftingPrimes hp) (prime_of_mem_siftingPrimes hq)).mpr
        hpq))
    (fun _ hp ↦ (prime_of_mem_siftingPrimes hp).squarefree)

/-- With no excluded primes, $P_z(\emptyset, z)$ equals the primorial $\lfloor z \rfloor_+\#$. -/
@[simp, grind =]
theorem siftingPrimeProd_empty (z : ℝ) : siftingPrimeProd ∅ z = primorial ⌊z⌋₊ := by
  rw [siftingPrimeProd_def, siftingPrimes_empty, primorial_eq_prod_primesLE]

/-- A prime $p$ divides $P_z(B, z)$ if and only if $p \in \mathcal{P}(B, z)$. -/
theorem dvd_siftingPrimeProd_iff_of_prime {B : Finset ℕ} {z : ℝ} {p : ℕ} (hp : p.Prime) :
    p ∣ siftingPrimeProd B z ↔ p ∈ siftingPrimes B z := by
  rw [siftingPrimeProd_def, Prime.dvd_finsetProd_iff hp.prime]
  refine ⟨fun ⟨q, hq, hpq⟩ ↦ ?_, fun h ↦ ⟨p, h, dvd_rfl⟩⟩
  exact (((Nat.dvd_prime (prime_of_mem_siftingPrimes hq)).mp hpq).resolve_left hp.ne_one) ▸ hq

/-- The sifted sequence sum $S(a, N, P) := \sum_{1 \le n \le N,\, \gcd(n, P) = 1} a_n$. -/
def siftedSeqSum (a : ℕ → ℝ) (N P : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N with Nat.gcd n P = 1, a n

/-- Definitional formula for `Nat.siftedSeqSum`. -/
lemma siftedSeqSum_def (a : ℕ → ℝ) (N P : ℕ) :
    siftedSeqSum a N P = ∑ n ∈ Finset.Icc 1 N with Nat.gcd n P = 1, a n := rfl

/-- Bridge identifying `Nat.siftedSeqSum` with `Finset.siftedSum` on `Finset.Icc 1 N`. -/
@[grind =] theorem siftedSeqSum_eq_siftedSum (a : ℕ → ℝ) (N P : ℕ) :
    siftedSeqSum a N P = (Finset.Icc 1 N).siftedSum a (Nat.gcd · P) := rfl

/-- Unfiltered indicator-sum representation of `Nat.siftedSeqSum`. -/
lemma siftedSeqSum_eq_sum_mul_ite (a : ℕ → ℝ) (N P : ℕ) :
    siftedSeqSum a N P = ∑ n ∈ Finset.Icc 1 N, a n * (if Nat.gcd n P = 1 then (1 : ℝ) else 0) :=
  (Finset.Icc 1 N).siftedSum_eq_sum_mul_ite a (Nat.gcd · P)

/-- At $N = 0$, `Nat.siftedSeqSum` vanishes. -/
@[simp, grind =] lemma siftedSeqSum_zero (a : ℕ → ℝ) (P : ℕ) : siftedSeqSum a 0 P = 0 := by
  simp [siftedSeqSum_def]

/-- At sifting modulus $P = 1$, $S(a, N, 1) = X(a, N)$. -/
@[simp, grind =] theorem siftedSeqSum_one (a : ℕ → ℝ) (N : ℕ) :
    siftedSeqSum a N 1 = totalSieveMass a N := by simp [siftedSeqSum_def, totalSieveMass_def]

/-- The progression sum $A_d(a, N) := \sum_{1 \le n \le N,\, d \mid n} a_n$ over multiples of
$d$. -/
def progressionSeqSum (a : ℕ → ℝ) (N d : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N with d ∣ n, a n

/-- Definitional formula for `Nat.progressionSeqSum`. -/
lemma progressionSeqSum_def (a : ℕ → ℝ) (N d : ℕ) :
    progressionSeqSum a N d = ∑ n ∈ Finset.Icc 1 N with d ∣ n, a n := rfl

/-- At $N = 0$, `Nat.progressionSeqSum` vanishes. -/
@[simp, grind =]
lemma progressionSeqSum_zero (a : ℕ → ℝ) (d : ℕ) : progressionSeqSum a 0 d = 0 := by
  simp [progressionSeqSum_def]

/-- At divisor $d = 1$, `Nat.progressionSeqSum` equals `Nat.totalSieveMass`. -/
@[simp, grind =] lemma progressionSeqSum_one (a : ℕ → ℝ) (N : ℕ) :
    progressionSeqSum a N 1 = totalSieveMass a N := by
  simp [progressionSeqSum_def, totalSieveMass_def]

/-- The progression remainder $r(a, N, \beta, X; d) := A_d(a, N) - \beta(d) X$. -/
def progressionRemainder (a : ℕ → ℝ) (N : ℕ) (β : ℕ → ℝ) (X : ℝ) (d : ℕ) : ℝ :=
  progressionSeqSum a N d - β d * X

/-- Definitional evaluation of `Nat.progressionRemainder`. -/
@[simp, grind =] lemma progressionRemainder_apply (a : ℕ → ℝ) (N : ℕ) (β : ℕ → ℝ) (X : ℝ) (d : ℕ) :
    progressionRemainder a N β X d = progressionSeqSum a N d - β d * X := rfl

/-- Decomposition $A_d(a, N) = \beta(d) X + r(a, N, \beta, X; d)$ for every $d \in \mathbb{N}$. -/
theorem progressionSeqSum_eq_mul_add_progressionRemainder
    (a : ℕ → ℝ) (N : ℕ) (β : ℕ → ℝ) (X : ℝ) (d : ℕ) :
    progressionSeqSum a N d = β d * X + progressionRemainder a N β X d := by
  rw [progressionRemainder_apply]; ring

/-- The finite set of divisors $d \in \mathrm{divisors}(P)$ satisfying $(d : \mathbb{R}) \le D$. -/
noncomputable def sieveDivisors (P : ℕ) (D : ℝ) : Finset ℕ :=
  P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D)

/-- Definitional formula for `Nat.sieveDivisors`. -/
lemma sieveDivisors_def (P : ℕ) (D : ℝ) :
    sieveDivisors P D = P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D) := rfl

/-- Membership characterization for `Nat.sieveDivisors`. -/
@[simp, grind =] lemma mem_sieveDivisors_iff {P : ℕ} {D : ℝ} {d : ℕ} :
    d ∈ sieveDivisors P D ↔ d ∈ P.divisors ∧ (d : ℝ) ≤ D := Finset.mem_filter

/-- At modulus $P = 0$, `Nat.sieveDivisors` is empty. -/
@[simp, grind =] lemma sieveDivisors_zero (D : ℝ) : sieveDivisors 0 D = ∅ := by
  rw [sieveDivisors_def, Nat.divisors_zero, Finset.filter_empty]
end Nat
namespace BoundingSieve
/-- For a `BoundingSieve` supported on $\{1, \dots, N\}$, `BoundingSieve.multSum` at $d$ equals
`Nat.progressionSeqSum` of its weights up to $N$ at $d$. -/
theorem multSum_eq_progressionSeqSum (s : BoundingSieve) {N : ℕ}
    (hsupp : s.support = Finset.Icc 1 N) (d : ℕ) :
    s.multSum d = Nat.progressionSeqSum s.weights N d := by
  rw [BoundingSieve.multSum, hsupp, Nat.progressionSeqSum_def, Finset.sum_filter]

/-- For a `BoundingSieve` supported on $\{1, \dots, N\}$, `BoundingSieve.rem` at $d$ equals
`Nat.progressionRemainder` of its weights, density, and total mass at $d$. -/
theorem rem_eq_progressionRemainder (s : BoundingSieve) {N : ℕ}
    (hsupp : s.support = Finset.Icc 1 N) (d : ℕ) :
    s.rem d = Nat.progressionRemainder s.weights N s.nu s.totalMass d := by
  rw [BoundingSieve.rem, multSum_eq_progressionSeqSum s hsupp, Nat.progressionRemainder_apply]

/-- For a `BoundingSieve` supported on $\{1, \dots, N\}$, `BoundingSieve.siftedSum` equals
`Nat.siftedSeqSum` of its weights up to $N$ at its sifting modulus product. -/
theorem siftedSum_eq_siftedSeqSum (s : BoundingSieve) {N : ℕ} (hsupp : s.support = Finset.Icc 1 N) :
    s.siftedSum = Nat.siftedSeqSum s.weights N s.prodPrimes := by
  rw [s.siftedSum_eq_finset_siftedSum, hsupp, Nat.siftedSeqSum_eq_siftedSum]
  exact congrArg _ (funext fun n ↦ Nat.gcd_comm s.prodPrimes n)
end BoundingSieve
namespace Nat
/-- A sieve weight $w : \mathbb{N} \to \mathbb{R}$ is supported on the truncated divisors of $P$
up to level $D$ if $w(d) = 0$ for every divisor $d \in \mathrm{divisors}(P)$ with $D < d$. -/
def IsSupportedOnSieveDivisors (P : ℕ) (D : ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ d ∈ P.divisors, D < (d : ℝ) → w d = 0

/-- Definitional characterization of `Nat.IsSupportedOnSieveDivisors`. -/
@[simp, grind =] lemma isSupportedOnSieveDivisors_iff {P : ℕ} {D : ℝ} {w : ℕ → ℝ} :
    IsSupportedOnSieveDivisors P D w ↔ ∀ d ∈ P.divisors, D < (d : ℝ) → w d = 0 := Iff.rfl

/-- At any level $D \ge 1$, $\mathbf{1}_{d = 1}$ is supported on $\mathcal{D}(P, D)$. -/
lemma isSupportedOnSieveDivisors_ite_eq_one (P : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    IsSupportedOnSieveDivisors P D (fun d ↦ if d = 1 then (1 : ℝ) else 0) :=
  fun _ _ hgt ↦ ite_eq_right (by rintro rfl; norm_num at hgt; linarith)

/-- Concrete positive witness for `Nat.IsSupportedOnSieveDivisors` at $P = 2$, $D = 1$. -/
lemma exists_isSupportedOnSieveDivisors : ∃ w : ℕ → ℝ, IsSupportedOnSieveDivisors 2 1 w :=
  ⟨fun d ↦ if d = 1 then 1 else 0, isSupportedOnSieveDivisors_ite_eq_one 2 le_rfl⟩

/-- For $P \ne 0$ and $D < P$, $w(d) = 1$ is not supported on $\mathcal{D}(P, D)$. -/
lemma not_isSupportedOnSieveDivisors_const_one {P : ℕ} (hP : P ≠ 0) {D : ℝ} (hD : D < (P : ℝ)) :
    ¬ IsSupportedOnSieveDivisors P D (fun _ ↦ (1 : ℝ)) :=
  fun h ↦ one_ne_zero (h P (Nat.mem_divisors_self P hP) hD)

/-- Concrete negative witness for `Nat.IsSupportedOnSieveDivisors` at $P = 2$, $D = 1$. -/
lemma exists_not_isSupportedOnSieveDivisors : ∃ w : ℕ → ℝ, ¬ IsSupportedOnSieveDivisors 2 1 w :=
  ⟨fun _ ↦ 1, not_isSupportedOnSieveDivisors_const_one (by decide) (by norm_num)⟩

/-- Restriction of a divisor sum over $d \mid P$ to $\mathcal{D}(P, D)$ under divisor support. -/
theorem IsSupportedOnSieveDivisors.sum_divisors_mul_eq {P : ℕ} {D : ℝ} {w : ℕ → ℝ}
    (hw : IsSupportedOnSieveDivisors P D w) (f : ℕ → ℝ) :
    ∑ d ∈ P.divisors, w d * f d = ∑ d ∈ sieveDivisors P D, w d * f d := by
  symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot ↦ ?_
  rw [mem_sieveDivisors_iff] at hnot; rw [hw d hd (lt_of_not_ge fun hle ↦ hnot ⟨hd, hle⟩), zero_mul]

/-- Double-sum interchange over $1 \le n \le N$ and $d \mid \gcd(n, P)$ for $P \ne 0$. -/
theorem sum_mul_sum_divisors_gcd_eq_sum_divisors_mul_progressionSeqSum {P : ℕ} (hP : P ≠ 0)
    (a : ℕ → ℝ) (N : ℕ) (w : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, a n * (∑ d ∈ (Nat.gcd n P).divisors, w d) =
      ∑ d ∈ P.divisors, w d * progressionSeqSum a N d := by
  have hg : ∀ n, (Nat.gcd n P).divisors = P.divisors.filter (· ∣ n) := fun n ↦ by
    ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
    exact ⟨fun ⟨⟨hdn, hdP⟩, _⟩ ↦ ⟨⟨hdP, hP⟩, hdn⟩,
      fun ⟨⟨hdP, _⟩, hdn⟩ ↦ ⟨⟨hdn, hdP⟩, Nat.gcd_ne_zero_right hP⟩⟩
  trans ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ P.divisors, if d ∣ n then a n * w d else 0
  · exact Finset.sum_congr rfl fun n _ ↦ by rw [hg n, Finset.mul_sum, Finset.sum_filter]
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [progressionSeqSum_def, Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Main-term and remainder decomposition of the sieve-weight double sum over $d \mid P$. -/
theorem sum_mul_sum_divisors_gcd_eq_main_add_rem {P : ℕ} (hP : P ≠ 0)
    (a : ℕ → ℝ) (N : ℕ) (β : ℕ → ℝ) (X : ℝ) (w : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, a n * (∑ d ∈ (Nat.gcd n P).divisors, w d) =
      X * (∑ d ∈ P.divisors, w d * β d) +
        ∑ d ∈ P.divisors, w d * progressionRemainder a N β X d := by
  rw [sum_mul_sum_divisors_gcd_eq_sum_divisors_mul_progressionSeqSum hP a N w,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ ↦ by
    rw [progressionSeqSum_eq_mul_add_progressionRemainder a N β X d]; ring

/-- Truncated divisor-level decomposition of the sieve-weight double sum on $\mathcal{D}(P, D)$. -/
theorem sum_mul_sum_divisors_gcd_eq_sum_sieveDivisors {P : ℕ} (hP : P ≠ 0) {D : ℝ}
    (a : ℕ → ℝ) (N : ℕ) (β : ℕ → ℝ) (X : ℝ) {w : ℕ → ℝ} (hw : IsSupportedOnSieveDivisors P D w) :
    ∑ n ∈ Finset.Icc 1 N, a n * (∑ d ∈ (Nat.gcd n P).divisors, w d) =
      X * (∑ d ∈ sieveDivisors P D, w d * β d) +
        ∑ d ∈ sieveDivisors P D, w d * progressionRemainder a N β X d := by
  rw [sum_mul_sum_divisors_gcd_eq_main_add_rem hP a N β X w,
    hw.sum_divisors_mul_eq β, hw.sum_divisors_mul_eq (progressionRemainder a N β X)]

/-- The real-valued Möbius sieve weight $d \mapsto (\mu(d) : \mathbb{R})$. -/
def moebiusSieveWeight (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℝ)

/-- Definitional evaluation of `Nat.moebiusSieveWeight`. -/
@[simp, grind =] lemma moebiusSieveWeight_apply (d : ℕ) :
    moebiusSieveWeight d = (ArithmeticFunction.moebius d : ℝ) := rfl

/-- `Nat.moebiusSieveWeight` vanishes on non-squarefree natural numbers. -/
lemma moebiusSieveWeight_of_not_squarefree {d : ℕ} (hd : ¬ Squarefree d) :
    moebiusSieveWeight d = 0 := by simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]

/-- Divisor sum identity $\sum_{d \in \mathrm{divisors}(n)} \mu_{\mathbb{R}}(d) = \mathbf{1}_{n=1}$
valid for all $n \in \mathbb{N}$. -/
theorem sum_divisors_moebiusSieveWeight (n : ℕ) :
    ∑ d ∈ n.divisors, moebiusSieveWeight d = if n = 1 then (1 : ℝ) else 0 := by
  have h1 : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ)) = if n = 1 then 1 else 0 := by
    have hmul :
        (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
        (1 : ArithmeticFunction ℤ) n := by rw [ArithmeticFunction.moebius_mul_coe_zeta]
    rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmul
  simpa using congr_arg (Int.cast : ℤ → ℝ) h1

/-- The exact Möbius weight $d \mapsto \mu_{\mathbb{R}}(d)$ is an upper Möbius weight. -/
theorem isUpperMoebius_moebiusSieveWeight : BoundingSieve.IsUpperMoebius moebiusSieveWeight :=
  fun n ↦ (sum_divisors_moebiusSieveWeight n).symm.le

/-- The exact Möbius weight $d \mapsto \mu_{\mathbb{R}}(d)$ is a lower Möbius weight. -/
theorem isLowerMoebius_moebiusSieveWeight : BoundingSieve.IsLowerMoebius moebiusSieveWeight :=
  fun n ↦ (sum_divisors_moebiusSieveWeight n).le

/-- Every real Möbius weight value satisfies $|\mu_{\mathbb{R}}(d)| \le 1$. -/
theorem abs_moebiusSieveWeight_le_one (d : ℕ) : |moebiusSieveWeight d| ≤ 1 := by
  rw [moebiusSieveWeight_apply]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one

/-- Upper sifted-sum sandwich inequality on $\mathcal{D}(P, D)$ for upper Möbius weights. -/
theorem siftedSeqSum_le_main_add_rem_of_isUpperMoebius {P : ℕ} (hP : P ≠ 0) {D : ℝ}
    {a : ℕ → ℝ} {N : ℕ} (β : ℕ → ℝ) (X : ℝ) {w : ℕ → ℝ}
    (ha : ∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) (hw : BoundingSieve.IsUpperMoebius w)
    (hsupp : IsSupportedOnSieveDivisors P D w) :
    siftedSeqSum a N P ≤
      X * (∑ d ∈ sieveDivisors P D, w d * β d) +
        ∑ d ∈ sieveDivisors P D, |w d| * |progressionRemainder a N β X d| := by
  rw [siftedSeqSum_eq_sum_mul_ite]
  refine (Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left (hw _) (ha n hn)).trans ?_
  rw [sum_mul_sum_divisors_gcd_eq_sum_sieveDivisors hP a N β X hsupp]
  have hrem : ∑ d ∈ sieveDivisors P D, w d * progressionRemainder a N β X d ≤
      ∑ d ∈ sieveDivisors P D, |w d| * |progressionRemainder a N β X d| :=
    Finset.sum_le_sum fun _ _ ↦ by rw [← abs_mul]; exact le_abs_self _
  linarith

/-- Lower sifted-sum sandwich inequality on $\mathcal{D}(P, D)$ for lower Möbius weights. -/
theorem main_sub_rem_le_siftedSeqSum_of_isLowerMoebius {P : ℕ} (hP : P ≠ 0) {D : ℝ}
    {a : ℕ → ℝ} {N : ℕ} (β : ℕ → ℝ) (X : ℝ) {w : ℕ → ℝ}
    (ha : ∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) (hw : BoundingSieve.IsLowerMoebius w)
    (hsupp : IsSupportedOnSieveDivisors P D w) :
    X * (∑ d ∈ sieveDivisors P D, w d * β d) -
        ∑ d ∈ sieveDivisors P D, |w d| * |progressionRemainder a N β X d| ≤
      siftedSeqSum a N P := by
  rw [siftedSeqSum_eq_sum_mul_ite]
  refine le_trans ?_ (Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left (hw _) (ha n hn))
  rw [sum_mul_sum_divisors_gcd_eq_sum_sieveDivisors hP a N β X hsupp]
  have hrem : -(∑ d ∈ sieveDivisors P D, |w d| * |progressionRemainder a N β X d|) ≤
      ∑ d ∈ sieveDivisors P D, w d * progressionRemainder a N β X d := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun _ _ ↦ by rw [← abs_mul]; exact neg_abs_le _
  linarith

/-- Exact Legendre–Möbius decomposition of $S(a, N, P)$ for $P \ne 0$. -/
theorem siftedSeqSum_eq_moebius_main_add_rem {P : ℕ} (hP : P ≠ 0)
    (a : ℕ → ℝ) (N : ℕ) (β : ℕ → ℝ) (X : ℝ) :
    siftedSeqSum a N P =
      X * (∑ d ∈ P.divisors, moebiusSieveWeight d * β d) +
        ∑ d ∈ P.divisors, moebiusSieveWeight d * progressionRemainder a N β X d := by
  rw [← sum_mul_sum_divisors_gcd_eq_main_add_rem hP a N β X moebiusSieveWeight,
    siftedSeqSum_eq_sum_mul_ite]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [sum_divisors_moebiusSieveWeight (Nat.gcd n P)]
end Nat
namespace Finset
/-- Weighted powerset sum $\sum_{A \subseteq X} (-1)^{|A|}\,g(A)\prod_{p \in A} \beta(p)$. -/
noncomputable def brunPowersetSum {ι : Type*} (β : ι → ℝ) (g : Finset ι → ℝ) (X : Finset ι) : ℝ :=
  ∑ A ∈ X.powerset, (-1 : ℝ) ^ A.card * g A * ∏ p ∈ A, β p

/-- Definitional formula for `Finset.brunPowersetSum`. -/
lemma brunPowersetSum_def {ι : Type*} (β : ι → ℝ) (g : Finset ι → ℝ) (X : Finset ι) :
    brunPowersetSum β g X = ∑ A ∈ X.powerset, (-1 : ℝ) ^ A.card * g A * ∏ p ∈ A, β p := rfl

/-- On the empty set, `Finset.brunPowersetSum` evaluates to $g(\emptyset)$. -/
@[simp, grind =] lemma brunPowersetSum_empty {ι : Type*} (β : ι → ℝ) (g : Finset ι → ℝ) :
    brunPowersetSum β g ∅ = g ∅ := by simp [brunPowersetSum_def]

/-- Multiplicative splitting of `Finset.brunPowersetSum` over disjoint finite sets $Y$ and $Z$ when
$g(A_1 \cup A_2) = g_1(A_1) g_2(A_2)$ for $A_1 \subseteq Y$ and $A_2 \subseteq Z$. -/
lemma brunPowersetSum_split {ι : Type*} [DecidableEq ι] {β : ι → ℝ} {g g₁ g₂ : Finset ι → ℝ}
    {Y Z : Finset ι} (hYZ : Disjoint Y Z) (hg : ∀ A₁ ⊆ Y, ∀ A₂ ⊆ Z, g (A₁ ∪ A₂) = g₁ A₁ * g₂ A₂) :
    brunPowersetSum β g (Y ∪ Z) = brunPowersetSum β g₁ Y * brunPowersetSum β g₂ Z := by
  simp only [brunPowersetSum_def, Finset.sum_mul_sum, ← Finset.sum_product']; symm
  refine Finset.sum_bij' (fun p _ ↦ p.1 ∪ p.2) (fun A _ ↦ (A ∩ Y, A ∩ Z)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A₁, A₂⟩ hp; rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    exact Finset.mem_powerset.mpr (Finset.union_subset
      ((Finset.mem_powerset.mp h1).trans Finset.subset_union_left)
      ((Finset.mem_powerset.mp h2).trans Finset.subset_union_right))
  · exact fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · rintro ⟨A₁, A₂⟩ hp; rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rw [Finset.mem_powerset] at h1 h2; ext x <;> simp only [Finset.mem_inter, Finset.mem_union]
    · exact ⟨fun ⟨hx, hxY⟩ ↦ hx.elim id fun hx2 ↦ False.elim (Finset.disjoint_left.mp hYZ hxY
        (h2 hx2)), fun hx1 ↦ ⟨Or.inl hx1, h1 hx1⟩⟩
    · exact ⟨fun ⟨hx, hxZ⟩ ↦ hx.elim (fun hx1 ↦ False.elim (Finset.disjoint_left.mp hYZ (h1 hx1)
        hxZ)) id, fun hx2 ↦ ⟨Or.inr hx2, h2 hx2⟩⟩
  · exact fun A hA ↦ (Finset.inter_union_distrib_left A Y Z).symm.trans
      (Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hA))
  · rintro ⟨A₁, A₂⟩ hp; rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rw [Finset.mem_powerset] at h1 h2; have hd : Disjoint A₁ A₂ := hYZ.mono h1 h2
    rw [Finset.card_union_of_disjoint hd, pow_add, hg A₁ h1 A₂ h2, Finset.prod_union hd]; ring

/-- Closed-form alternating sum $\sum_{A \subseteq X,\, |A| \le \ell} (-1)^{|A|}$ in terms of
binomial coefficients. -/
lemma sum_powerset_card_le_neg_one_pow (X : Finset ℕ) (ℓ : ℕ) :
    (∑ A ∈ X.powerset with A.card ≤ ℓ, (-1 : ℝ) ^ A.card) =
      if X = ∅ then 1 else if X.card ≤ ℓ then 0 else (-1 : ℝ) ^ ℓ * (X.card - 1).choose ℓ := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.powerset_empty, Finset.filter_singleton]; simp
  · rw [ite_eq_right hne.ne_empty]; have hcard_pos : 1 ≤ X.card := Finset.one_le_card.mpr hne
    split_ifs with hle
    · rw [Finset.filter_eq_self.mpr fun A hA ↦
        (Finset.card_le_card (Finset.mem_powerset.mp hA)).trans hle]
      have h0 : ∑ A ∈ X.powerset, (-1 : ℤ) ^ A.card = 0 := by
        simpa [hne.ne_empty] using Finset.sum_powerset_neg_one_pow_card (x := X)
      simpa using congr_arg (Int.cast : ℤ → ℝ) h0
    · have hfilter : (X.powerset.filter (fun A ↦ A.card ≤ ℓ)) =
          (Finset.range (ℓ + 1)).biUnion (fun j ↦ X.powersetCard j) := by
        ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard, Nat.lt_succ_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨A.card, h2, h1, rfl⟩, fun ⟨j, hj, h1, h2⟩ ↦ ⟨h1, h2 ▸ hj⟩⟩
      rw [hfilter, Finset.sum_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun A h1 h2 ↦
        hij ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2))]
      trans ∑ j ∈ Finset.range (ℓ + 1), ((Nat.choose X.card j : ℕ) : ℝ) * (-1 : ℝ) ^ j
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_congr rfl (fun A hA ↦ by rw [(Finset.mem_powersetCard.mp hA).2]),
          Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      · have hint := Int.alternating_sum_range_choose_eq_choose (n := X.card - 1) (m := ℓ)
        rw [Nat.sub_add_cancel hcard_pos] at hint
        simpa [mul_comm, Int.cast_sum] using congr_arg (Int.cast : ℤ → ℝ) hint

/-- Elementary symmetric polynomial upper bound
$\sum_{|A| = k,\, A \subseteq S} \prod_{p \in A} \beta(p) \le (\sum_{p \in S} \beta(p))^k / k!$
for nonnegative weights $\beta$ on $S$. -/
lemma sum_powersetCard_prod_le_pow_div_factorial {ι : Type*} {S : Finset ι} {β : ι → ℝ}
    (hβ : ∀ p ∈ S, 0 ≤ β p) (k : ℕ) :
    (∑ A ∈ S.powersetCard k, ∏ p ∈ A, β p) ≤ (∑ p ∈ S, β p) ^ k / (k.factorial : ℝ) := by
  classical
  rw [le_div_iff₀ (by positivity)]
  induction S using Finset.cons_induction generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k => rw [Finset.powersetCard_eq_empty.mpr (by simp)]; simp
  | cons a s has ih =>
    have ha : 0 ≤ β a := hβ a (Finset.mem_cons_self a s)
    have hs : ∀ p ∈ s, 0 ≤ β p := fun p hp ↦ hβ p (Finset.mem_cons_of_mem hp); cases k with
    | zero => simp
    | succ k =>
      rw [Finset.sum_cons, Finset.cons_eq_insert, Finset.powersetCard_succ_insert has,
        Finset.sum_union (Finset.disjoint_left.mpr fun A h1 h2 ↦ by
          rcases Finset.mem_image.mp h2 with ⟨B, _, rfl⟩
          exact has ((Finset.mem_powersetCard.mp h1).1 (Finset.mem_insert_self a B)))]
      have hmap : (∑ A ∈ Finset.image (insert a) (s.powersetCard k), ∏ p ∈ A, β p) =
          β a * ∑ B ∈ s.powersetCard k, ∏ p ∈ B, β p := by
        rw [Finset.sum_image (fun B₁ h1 B₂ h2 h ↦ by
          have ha1 : a ∉ B₁ := fun m ↦ has ((Finset.mem_powersetCard.mp h1).1 m)
          have ha2 : a ∉ B₂ := fun m ↦ has ((Finset.mem_powersetCard.mp h2).1 m)
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using
            congr_arg (Finset.erase · a) h), Finset.mul_sum]
        exact Finset.sum_congr rfl fun B hB ↦
          Finset.prod_insert (fun haB ↦ has ((Finset.mem_powersetCard.mp hB).1 haB))
      rw [hmap, add_mul]
      have ih0 : (β a * ∑ B ∈ s.powersetCard k, ∏ p ∈ B, β p) * ((k + 1).factorial : ℝ) ≤
          ((k + 1 : ℕ) : ℝ) * β a * (∑ p ∈ s, β p) ^ k := by
        rw [Nat.factorial_succ, Nat.cast_mul, show (β a * ∑ B ∈ s.powersetCard k, ∏ p ∈ B, β p) *
          (((k + 1 : ℕ) : ℝ) * k.factorial) = ((k + 1 : ℕ) : ℝ) * β a *
            ((∑ B ∈ s.powersetCard k, ∏ p ∈ B, β p) * k.factorial) by ring]
        exact mul_le_mul_of_nonneg_left (ih hs k) (by positivity)
      have hbinom : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v →
          v ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * u * v ^ k ≤ (u + v) ^ (k + 1) := by
        intro u v hu hv; clear ih ih0 hmap; induction k with
        | zero => simp [add_comm]
        | succ m ihm =>
          have hstep := mul_le_mul_of_nonneg_left ihm (add_nonneg hu hv)
          have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) * u ^ 2 * v ^ m := by positivity
          push_cast at hstep hnn ⊢
          linarith [show (u + v) * (v ^ (m + 1) + ((m : ℝ) + 1) * u * v ^ m) =
            v ^ (m + 1 + 1) + ((m : ℝ) + 1 + 1) * u * v ^ (m + 1) +
              ((m : ℝ) + 1) * u ^ 2 * v ^ m by ring,
            show (u + v) * (u + v) ^ (m + 1) = (u + v) ^ (m + 1 + 1) by ring]
      exact (add_le_add (ih hs (k + 1)) ih0).trans (hbinom ha (Finset.sum_nonneg hs))

/-- Relative truncation error factor
$\theta(\beta, c_1, S, m) := \exp(c_1 B_S)\,B_S^{2m+1} / (2m+1)!$ on $S$. -/
noncomputable def brunTheta {ι : Type*} (β : ι → ℝ) (c₁ : ℝ) (S : Finset ι) (m : ℕ) : ℝ :=
  Real.exp (c₁ * ∑ p ∈ S, β p) * ((∑ p ∈ S, β p) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ))

/-- Definitional evaluation of `Finset.brunTheta`. -/
@[simp, grind =] lemma brunTheta_apply {ι : Type*} (β : ι → ℝ) (c₁ : ℝ) (S : Finset ι) (m : ℕ) :
    brunTheta β c₁ S m =
      Real.exp (c₁ * ∑ p ∈ S, β p) *
        ((∑ p ∈ S, β p) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) := rfl

/-- Nonnegativity of `Finset.brunTheta` when $\beta$ is nonnegative on $S$. -/
lemma brunTheta_nonneg {ι : Type*} {S : Finset ι} {β : ι → ℝ} (c₁ : ℝ)
    (hβ : ∀ p ∈ S, 0 ≤ β p) (m : ℕ) : 0 ≤ brunTheta β c₁ S m := by
  rw [brunTheta_apply]; have : 0 ≤ ∑ p ∈ S, β p := Finset.sum_nonneg hβ; positivity
end Finset
namespace Nat
/-- Powerset reindexing of a Möbius-weighted divisor sum over $d \mid n$ for $1 \le n$ in terms
of the prime-factor powerset of $n$. -/
lemma sum_divisors_moebiusSieveWeight_mul_primeFactors {n : ℕ} (hn : 1 ≤ n)
    (g : Finset ℕ → ℝ) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, moebiusSieveWeight d * g d.primeFactors * f d =
      ∑ A ∈ n.primeFactors.powerset, (-1 : ℝ) ^ A.card * g A * f (∏ p ∈ A, p) := by
  have hmoe : ∀ {A : Finset ℕ}, (∀ p ∈ A, p.Prime) →
      moebiusSieveWeight (∏ p ∈ A, p) = (-1 : ℝ) ^ A.card := by
    intro A hA; induction A using Finset.cons_induction with
    | empty => simp
    | cons p s hps ih =>
      have hp : p.Prime := hA p (Finset.mem_cons_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hA q (Finset.mem_cons_of_mem hq)
      have hndvd : ¬ p ∣ ∏ q ∈ s, q := fun hdvd ↦ by
        rcases (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd with ⟨q, hq, hpq⟩
        exact hps (((Nat.dvd_prime (hs q hq)).mp hpq |>.resolve_left hp.ne_one) ▸ hq)
      rw [Finset.prod_cons, Finset.card_cons, pow_succ, moebiusSieveWeight_apply,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
          (hp.coprime_iff_not_dvd.mpr hndvd),
        ArithmeticFunction.moebius_apply_prime hp, Int.cast_mul, Int.cast_neg, Int.cast_one,
        ← moebiusSieveWeight_apply, ih hs]; ring
  calc ∑ d ∈ n.divisors, moebiusSieveWeight d * g d.primeFactors * f d
      = ∑ d ∈ n.divisors with Squarefree d, moebiusSieveWeight d * g d.primeFactors * f d := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ ↦ ?_
        by_cases hsf : Squarefree d
        · simp [hsf]
        · rw [ite_eq_right hsf, moebiusSieveWeight_of_not_squarefree hsf, zero_mul, zero_mul]
    _ = ∑ A ∈ (UniqueFactorizationMonoid.normalizedFactors n).toFinset.powerset,
          moebiusSieveWeight A.val.prod * g A.val.prod.primeFactors * f A.val.prod :=
        Nat.sum_divisors_filter_squarefree (by omega)
    _ = ∑ A ∈ n.primeFactors.powerset, (-1 : ℝ) ^ A.card * g A * f (∏ p ∈ A, p) := by
        rw [Nat.factors_eq]; refine Finset.sum_congr rfl fun A hA ↦ ?_
        have hAp : ∀ p ∈ A, p.Prime := fun p hp ↦
          Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hA hp)
        have hAprod : A.val.prod = ∏ p ∈ A, p := by
          rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
        rw [hAprod, hmoe hAp, Nat.primeFactors_prod hAp]

/-- Finite Euler-product expansion over the powerset of `S`. -/
lemma sum_powerset_neg_one_pow_mul_prod (S : Finset ℕ) (β : ℕ → ℝ) :
    (∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card * ∏ p ∈ A, β p) = ∏ p ∈ S, (1 - β p) := by
  simpa [sub_eq_add_neg, add_comm, Finset.prod_neg] using
    (Finset.prod_add (fun p ↦ -β p) (fun _ ↦ (1 : ℝ)) S).symm

/-- Truncated Möbius weight $\lambda_m(d) := \mu_{\mathbb{R}}(d)$ when $\omega(d) \le m$ and $0$
otherwise. -/
noncomputable def truncatedMoebiusWeight (m d : ℕ) : ℝ :=
  if d.primeFactors.card ≤ m then moebiusSieveWeight d else 0

/-- Definitional evaluation of `Nat.truncatedMoebiusWeight`. -/
@[simp, grind =] lemma truncatedMoebiusWeight_apply (m d : ℕ) :
    truncatedMoebiusWeight m d = if d.primeFactors.card ≤ m then moebiusSieveWeight d else 0 := rfl

/-- Filtered truncated Möbius weight restricting prime-factor counting to
$S \subseteq \mathbb{N}$. -/
noncomputable def filteredTruncatedMoebiusWeight (S : Finset ℕ) (m d : ℕ) : ℝ :=
  if (d.primeFactors ∩ S).card ≤ m then moebiusSieveWeight d else 0

/-- Definitional evaluation of `Nat.filteredTruncatedMoebiusWeight`. -/
@[simp, grind =] lemma filteredTruncatedMoebiusWeight_apply (S : Finset ℕ) (m d : ℕ) :
    filteredTruncatedMoebiusWeight S m d =
      if (d.primeFactors ∩ S).card ≤ m then moebiusSieveWeight d else 0 := rfl

/-- Recursive upper (`true`) and lower (`false`) Brun subset indicator across $K$ prime
intervals. -/
noncomputable def brunInd (S : ℕ → Finset ℕ) (m : ℕ → ℕ) : Bool → ℕ → Finset ℕ → ℝ
  | _, 0, _ => 1
  | true, K + 1, A => (if (A ∩ S K).card ≤ 2 * m K then 1 else 0) * brunInd S m true K A
  | false, K + 1, A =>
      (if (A ∩ S K).card ≤ 2 * m K then 1 else 0) * brunInd S m false K A +
        (if (A ∩ S K).card = 2 * m K + 1 then 1 else 0) * brunInd S m true K A

/-- Base evaluation `brunInd S m b 0 A = 1`. -/
@[simp, grind =] lemma brunInd_zero (S : ℕ → Finset ℕ) (m : ℕ → ℕ) (b : Bool) (A : Finset ℕ) :
    brunInd S m b 0 A = 1 := rfl

/-- Recursive step equation for the upper (`true`) Brun subset indicator. -/
@[simp, grind =] lemma brunInd_true_succ (S : ℕ → Finset ℕ) (m : ℕ → ℕ) (K : ℕ) (A : Finset ℕ) :
    brunInd S m true (K + 1) A =
      (if (A ∩ S K).card ≤ 2 * m K then 1 else 0) * brunInd S m true K A := rfl

/-- Recursive step equation for the lower (`false`) Brun subset indicator. -/
@[simp, grind =] lemma brunInd_false_succ (S : ℕ → Finset ℕ) (m : ℕ → ℕ) (K : ℕ) (A : Finset ℕ) :
    brunInd S m false (K + 1) A =
      (if (A ∩ S K).card ≤ 2 * m K then 1 else 0) * brunInd S m false K A +
        (if (A ∩ S K).card = 2 * m K + 1 then 1 else 0) * brunInd S m true K A := rfl

/-- On the empty prime set, `Nat.brunInd` evaluates to $1$. -/
lemma brunInd_empty (S : ℕ → Finset ℕ) (m : ℕ → ℕ) (b : Bool) (K : ℕ) : brunInd S m b K ∅ = 1 := by
  induction K generalizing b with
  | zero => rfl
  | succ K ih => cases b <;> simp [ih]

/-- Multi-interval Brun sieve weight
$\lambda^{\pm}_K(d) := \mu_{\mathbb{R}}(d)\,\chi^{\pm}_K(\mathrm{primeFactors}(d))$. -/
noncomputable def brunWeight (S : ℕ → Finset ℕ) (m : ℕ → ℕ) (upper : Bool) (K d : ℕ) : ℝ :=
  moebiusSieveWeight d * brunInd S m upper K d.primeFactors

/-- Definitional evaluation of `Nat.brunWeight`. -/
@[simp, grind =] lemma brunWeight_apply (S : ℕ → Finset ℕ) (m : ℕ → ℕ) (upper : Bool) (K d : ℕ) :
    brunWeight S m upper K d = moebiusSieveWeight d * brunInd S m upper K d.primeFactors := rfl

/-- Every multi-interval Brun subset indicator takes values in $\{0, 1\}$. -/
theorem brunInd_eq_zero_or_one (S : ℕ → Finset ℕ) (m : ℕ → ℕ) (b : Bool) (K : ℕ)
    (A : Finset ℕ) : brunInd S m b K A = 0 ∨ brunInd S m b K A = 1 := by
  induction K generalizing b with
  | zero => exact Or.inr rfl
  | succ K ih =>
    cases b
    · simp only [brunInd_false_succ]
      by_cases hle : (A ∩ S K).card ≤ 2 * m K
      · simpa [hle, show (A ∩ S K).card ≠ 2 * m K + 1 by omega] using ih false
      · by_cases heq : (A ∩ S K).card = 2 * m K + 1
        · simpa [hle, heq] using ih true
        · simp [hle, heq]
    · simp only [brunInd_true_succ]
      by_cases hle : (A ∩ S K).card ≤ 2 * m K
      · simpa [hle] using ih true
      · simp [hle]

/-- Every multi-interval Brun sieve weight satisfies $|\lambda^{\pm}_K(d)| \le 1$. -/
theorem abs_brunWeight_le_one (S : ℕ → Finset ℕ) (m : ℕ → ℕ) (b : Bool) (K d : ℕ) :
    |brunWeight S m b K d| ≤ 1 := by
  rcases brunInd_eq_zero_or_one S m b K d.primeFactors with h | h
  · rw [brunWeight_apply, h, mul_zero, abs_zero]; exact zero_le_one
  · rw [brunWeight_apply, h, mul_one]; exact abs_moebiusSieveWeight_le_one d

/-- If $|A \cap S_k| > 2 m_k + 1$ for some index $k < K$, `Nat.brunInd` vanishes on $A$. -/
theorem brunInd_eq_zero_of_exists_lt_card {S : ℕ → Finset ℕ} {m : ℕ → ℕ} {b : Bool} {K : ℕ}
    {A : Finset ℕ} (h : ∃ k < K, 2 * m k + 1 < (A ∩ S k).card) : brunInd S m b K A = 0 := by
  induction K generalizing b with
  | zero => rcases h with ⟨_, hk, _⟩; omega
  | succ K ih =>
    rcases h with ⟨k, hk, hgt⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · cases b <;> simp [ih (b := true) ⟨k, hlt, hgt⟩, ih (b := false) ⟨k, hlt, hgt⟩]
    · cases b <;> simp [show ¬ (A ∩ S k).card ≤ 2 * m k by omega,
        show (A ∩ S k).card ≠ 2 * m k + 1 by omega]

/-- `Nat.brunInd` depends only on $A \cap U$ for any finite set $U$ containing
$\bigcup_{k < K} S_k$. -/
lemma brunInd_inter_of_subset (S : ℕ → Finset ℕ) (m : ℕ → ℕ) (b : Bool) (K : ℕ)
    {U : Finset ℕ} (hU : (Finset.range K).biUnion S ⊆ U) (A : Finset ℕ) :
    brunInd S m b K (A ∩ U) = brunInd S m b K A := by
  induction K generalizing b U with
  | zero => rfl
  | succ K ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_subset_iff] at hU
    cases b <;> simp [Finset.inter_assoc, Finset.inter_eq_right.mpr hU.1, ih _ hU.2]

private lemma brunPowersetSum_one_eq_zero_of_not_subset {g : Finset ℕ → ℝ} {U X : Finset ℕ}
    (hnot : ¬ X ⊆ U) (hg : ∀ A, g (A ∩ U) = g A) :
    Finset.brunPowersetSum (fun _ ↦ 1) g X = 0 := by
  rw [← Finset.sdiff_union_inter X U,
    Finset.brunPowersetSum_split (Finset.disjoint_sdiff_inter X U)
      (g₁ := fun _ ↦ 1) (g₂ := g) (fun A₁ h1 A₂ h2 ↦ by
        rw [one_mul, ← hg (A₁ ∪ A₂), Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp
            ((Finset.sdiff_disjoint (s := U) (t := X)).mono_left h1),
          Finset.empty_union, Finset.inter_eq_left.mpr (h2.trans Finset.inter_subset_right)])]
  have h0 : ∑ B ∈ (X \ U).powerset, (-1 : ℤ) ^ B.card = 0 := by
    simpa [(Finset.sdiff_nonempty.mpr hnot).ne_empty] using
      Finset.sum_powerset_neg_one_pow_card (x := X \ U)
  have hz : Finset.brunPowersetSum (fun _ ↦ 1) (fun _ ↦ 1) (X \ U) = 0 := by
    simp only [Finset.brunPowersetSum_def, Finset.prod_const_one, mul_one]; exact_mod_cast h0
  rw [hz, zero_mul]

private lemma brunPowersetSum_mul_brunInd {β : ℕ → ℝ} {S : ℕ → Finset ℕ} {m : ℕ → ℕ}
    (P : ℕ → Prop) [DecidablePred P] (b : Bool) {K : ℕ} {X : Finset ℕ}
    (hdisj : Disjoint (S K) ((Finset.range K).biUnion S))
    (hX : X ⊆ (Finset.range (K + 1)).biUnion S) :
    Finset.brunPowersetSum β
        (fun A ↦ (if P (A ∩ S K).card then 1 else 0) * brunInd S m b K A) X =
      (∑ B ∈ (X ∩ S K).powerset with P B.card, (-1 : ℝ) ^ B.card * ∏ p ∈ B, β p) *
        Finset.brunPowersetSum β (brunInd S m b K) (X ∩ (Finset.range K).biUnion S) := by
  have hunion : (X ∩ S K) ∪ (X ∩ (Finset.range K).biUnion S) = X := by
    rw [← Finset.inter_union_distrib_left]
    rw [Finset.range_add_one, Finset.biUnion_insert] at hX; exact Finset.inter_eq_left.mpr hX
  conv_lhs => rw [← hunion]
  rw [Finset.brunPowersetSum_split (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)
    (g₁ := fun A ↦ if P A.card then 1 else 0) (g₂ := brunInd S m b K) (fun A₁ h1 A₂ h2 ↦ by
      rw [Finset.union_inter_distrib_right,
        Finset.inter_eq_left.mpr (h1.trans Finset.inter_subset_right),
        Finset.disjoint_iff_inter_eq_empty.mp
          (hdisj.symm.mono (h2.trans Finset.inter_subset_right) subset_rfl), Finset.union_empty,
        ← brunInd_inter_of_subset S m b K subset_rfl (A₁ ∪ A₂), Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp
          (hdisj.mono (h1.trans Finset.inter_subset_right) subset_rfl),
        Finset.inter_eq_left.mpr (h2.trans Finset.inter_subset_right), Finset.empty_union])]
  congr 1; simp only [Finset.brunPowersetSum_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private lemma pairwiseDisjoint_range_succ_iff {S : ℕ → Finset ℕ} {K : ℕ} :
    Set.PairwiseDisjoint (↑(Finset.range (K + 1)) : Set ℕ) S ↔
      Disjoint (S K) ((Finset.range K).biUnion S) ∧
        Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) S := by
  rw [Finset.range_add_one, Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem (by simp),
    Finset.disjoint_biUnion_right, and_comm]; simp

private lemma brunPowersetSum_brunInd_false_succ_of_subset (β : ℕ → ℝ) {S : ℕ → Finset ℕ}
    (m : ℕ → ℕ) {K : ℕ} {X : Finset ℕ} (hdK : Disjoint (S K) ((Finset.range K).biUnion S))
    (hsub : X ⊆ (Finset.range (K + 1)).biUnion S) :
    Finset.brunPowersetSum β (brunInd S m false (K + 1)) X =
      (∑ B ∈ (X ∩ S K).powerset with B.card ≤ 2 * m K, (-1 : ℝ) ^ B.card * ∏ p ∈ B, β p) *
        Finset.brunPowersetSum β (brunInd S m false K) (X ∩ (Finset.range K).biUnion S) +
      (∑ B ∈ (X ∩ S K).powerset with B.card = 2 * m K + 1, (-1 : ℝ) ^ B.card * ∏ p ∈ B, β p) *
        Finset.brunPowersetSum β (brunInd S m true K) (X ∩ (Finset.range K).biUnion S) := by
  have hlin : Finset.brunPowersetSum β (brunInd S m false (K + 1)) X =
      Finset.brunPowersetSum β
        (fun A ↦ (if (A ∩ S K).card ≤ 2 * m K then 1 else 0) * brunInd S m false K A) X +
      Finset.brunPowersetSum β
        (fun A ↦ (if (A ∩ S K).card = 2 * m K + 1 then 1 else 0) * brunInd S m true K A) X := by
    simp only [Finset.brunPowersetSum_def, brunInd_false_succ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin, brunPowersetSum_mul_brunInd (· ≤ 2 * m K) false hdK hsub,
    brunPowersetSum_mul_brunInd (· = 2 * m K + 1) true hdK hsub]

private lemma brunPowersetSum_one_brunInd_bounds {S : ℕ → Finset ℕ} (m : ℕ → ℕ) {K : ℕ}
    (hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) S) (X : Finset ℕ) :
    0 ≤ Finset.brunPowersetSum (fun _ ↦ 1) (brunInd S m true K) X ∧
      Finset.brunPowersetSum (fun _ ↦ 1) (brunInd S m false K) X ≤ if X = ∅ then 1 else 0 := by
  induction K generalizing X with
  | zero =>
    by_cases hX : X = ∅
    · subst hX; simp
    · rw [ite_eq_right hX, brunPowersetSum_one_eq_zero_of_not_subset
        (fun h ↦ hX (Finset.subset_empty.mp h)) (fun _ ↦ rfl),
        brunPowersetSum_one_eq_zero_of_not_subset
          (fun h ↦ hX (Finset.subset_empty.mp h)) (fun _ ↦ rfl)]; exact ⟨le_rfl, le_rfl⟩
  | succ K ih =>
    rcases pairwiseDisjoint_range_succ_iff.mp hdisj with ⟨hdK, hpw⟩
    by_cases hsub : X ⊆ (Finset.range (K + 1)).biUnion S
    · have hY1_nn : 0 ≤ ∑ B ∈ (X ∩ S K).powerset with B.card ≤ 2 * m K, (-1 : ℝ) ^ B.card := by
        rw [Finset.sum_powerset_card_le_neg_one_pow]; split_ifs
        · positivity
        · exact le_rfl
        · rw [pow_mul, neg_one_sq, one_pow, one_mul]; positivity
      have ht : 0 ≤ Finset.brunPowersetSum (fun _ ↦ 1) (brunInd S m true (K + 1)) X := by
        have htrue : brunInd S m true (K + 1) =
            fun A ↦ (if (A ∩ S K).card ≤ 2 * m K then 1 else 0) * brunInd S m true K A := rfl
        rw [htrue, brunPowersetSum_mul_brunInd (· ≤ 2 * m K) true hdK hsub]
        simpa [Finset.prod_const_one] using mul_nonneg hY1_nn (ih hpw _).1
      refine ⟨ht, ?_⟩; by_cases hX0 : X = ∅
      · subst hX0; simp [brunInd_empty]
      · rw [ite_eq_right hX0, brunPowersetSum_brunInd_false_succ_of_subset (fun _ ↦ 1) m hdK hsub]
        simp only [Finset.prod_const_one, mul_one]; set Z := X ∩ (Finset.range K).biUnion S
        rcases Finset.eq_empty_or_nonempty Z with hZ0 | hZne
        · have hYne : (X ∩ S K).Nonempty := by
            by_contra hYe; rw [Finset.not_nonempty_iff_eq_empty] at hYe
            have hXU : X = (X ∩ S K) ∪ Z := by
              rw [← Finset.inter_union_distrib_left]
              rw [Finset.range_add_one, Finset.biUnion_insert] at hsub
              exact (Finset.inter_eq_left.mpr hsub).symm
            exact hX0 (by rw [hXU, hYe, hZ0, Finset.empty_union])
          rw [hZ0, Finset.brunPowersetSum_empty, Finset.brunPowersetSum_empty, brunInd_empty,
            brunInd_empty, mul_one, mul_one]
          have hcomb : (∑ B ∈ (X ∩ S K).powerset with B.card ≤ 2 * m K, (-1 : ℝ) ^ B.card) +
              (∑ B ∈ (X ∩ S K).powerset with B.card = 2 * m K + 1, (-1 : ℝ) ^ B.card) =
              ∑ B ∈ (X ∩ S K).powerset with B.card ≤ 2 * m K + 1, (-1 : ℝ) ^ B.card := by
            simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun B _ ↦ ?_
            by_cases h1 : B.card ≤ 2 * m K <;> by_cases h2 : B.card = 2 * m K + 1 <;>
              simp [h1, h2, show B.card ≤ 2 * m K + 1 ↔ B.card ≤ 2 * m K ∨ B.card = 2 * m K + 1
                by omega]
          rw [hcomb, Finset.sum_powerset_card_le_neg_one_pow, ite_eq_right hYne.ne_empty]; split_ifs
          · exact le_rfl
          · rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
            linarith [show (0 : ℝ) ≤ ((X ∩ S K).card - 1).choose (2 * m K + 1) by positivity]
        · have hY2_np :
              ∑ B ∈ (X ∩ S K).powerset with B.card = 2 * m K + 1, (-1 : ℝ) ^ B.card ≤ 0 :=
            Finset.sum_nonpos fun B hB ↦ by
              rw [(Finset.mem_filter.mp hB).2, pow_succ, pow_mul, neg_one_sq, one_pow]; norm_num
          have hZ_lo : Finset.brunPowersetSum (fun _ ↦ 1) (brunInd S m false K) Z ≤ 0 := by
            simpa [hZne.ne_empty] using (ih hpw Z).2
          exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hY1_nn hZ_lo)
            (mul_nonpos_of_nonpos_of_nonneg hY2_np (ih hpw Z).1)
    · have hX0 : X ≠ ∅ := fun h ↦ hsub (h ▸ Finset.empty_subset _)
      rw [ite_eq_right hX0, brunPowersetSum_one_eq_zero_of_not_subset hsub
        (brunInd_inter_of_subset S m true (K + 1) subset_rfl),
        brunPowersetSum_one_eq_zero_of_not_subset hsub
          (brunInd_inter_of_subset S m false (K + 1) subset_rfl)]; exact ⟨le_rfl, le_rfl⟩

private lemma sum_divisors_brunWeight (S : ℕ → Finset ℕ) (m : ℕ → ℕ) (b : Bool) (K : ℕ) {n : ℕ}
    (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, brunWeight S m b K d =
      Finset.brunPowersetSum (fun _ ↦ 1) (brunInd S m b K) n.primeFactors :=
  (Finset.sum_congr rfl fun _ _ ↦ by simp).trans
    ((sum_divisors_moebiusSieveWeight_mul_primeFactors hn (brunInd S m b K)
      (fun _ ↦ 1)).trans (by simp [Finset.brunPowersetSum_def]))

/-- Multi-interval Brun upper sieve inequality across pairwise disjoint prime sets
$(S_k)_{k < K}$. -/
theorem isUpperMoebius_brunWeight_true {S : ℕ → Finset ℕ} (m : ℕ → ℕ) {K : ℕ}
    (hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) S) :
    BoundingSieve.IsUpperMoebius (brunWeight S m true K) := by
  intro n; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [sum_divisors_brunWeight S m true K hn]; by_cases hn1 : n = 1
    · subst hn1; simp [brunInd_empty]
    · rw [ite_eq_right hn1]; exact (brunPowersetSum_one_brunInd_bounds m hdisj n.primeFactors).1

/-- Multi-interval Brun lower sieve inequality across pairwise disjoint prime sets
$(S_k)_{k < K}$. -/
theorem isLowerMoebius_brunWeight_false {S : ℕ → Finset ℕ} (m : ℕ → ℕ) {K : ℕ}
    (hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) S) :
    BoundingSieve.IsLowerMoebius (brunWeight S m false K) := by
  intro n; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [sum_divisors_brunWeight S m false K hn]; by_cases hn1 : n = 1
    · subst hn1; simp [brunInd_empty]
    · have hne : n.primeFactors ≠ ∅ := by rw [Ne, Nat.primeFactors_eq_empty]; omega
      simpa [hn1, hne] using (brunPowersetSum_one_brunInd_bounds m hdisj n.primeFactors).2

/-- Filtered Bonferroni upper sieve inequality on a single prime set $S$ at even order $2 m$. -/
theorem isUpperMoebius_filteredTruncatedMoebiusWeight_even (S : Finset ℕ) (m : ℕ) :
    BoundingSieve.IsUpperMoebius (filteredTruncatedMoebiusWeight S (2 * m)) := by
  have heq : filteredTruncatedMoebiusWeight S (2 * m) =
      brunWeight (fun _ ↦ S) (fun _ ↦ m) true 1 := by
    ext d; simp [filteredTruncatedMoebiusWeight_apply, brunWeight_apply]
  rw [heq]; exact isUpperMoebius_brunWeight_true _ (by simp)

/-- Filtered Bonferroni lower sieve inequality on a single prime set $S$ at odd order $2 m + 1$. -/
theorem isLowerMoebius_filteredTruncatedMoebiusWeight_odd (S : Finset ℕ) (m : ℕ) :
    BoundingSieve.IsLowerMoebius (filteredTruncatedMoebiusWeight S (2 * m + 1)) := by
  have heq : filteredTruncatedMoebiusWeight S (2 * m + 1) =
      brunWeight (fun _ ↦ S) (fun _ ↦ m) false 1 := by
    ext d; simp only [filteredTruncatedMoebiusWeight_apply, brunWeight_apply, brunInd_false_succ,
      brunInd_zero, mul_one]
    by_cases hle : (d.primeFactors ∩ S).card ≤ 2 * m <;>
      by_cases he : (d.primeFactors ∩ S).card = 2 * m + 1 <;>
      simp [hle, he, show (d.primeFactors ∩ S).card ≤ 2 * m + 1 ↔
        (d.primeFactors ∩ S).card ≤ 2 * m ∨ (d.primeFactors ∩ S).card = 2 * m + 1 by omega]
  rw [heq]; exact isLowerMoebius_brunWeight_false _ (by simp)

/-- Bonferroni's upper sieve inequality at even prime-factor cutoff $2 m$. -/
theorem isUpperMoebius_truncatedMoebiusWeight_even (m : ℕ) :
    BoundingSieve.IsUpperMoebius (truncatedMoebiusWeight (2 * m)) := by
  intro n; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine (isUpperMoebius_filteredTruncatedMoebiusWeight_even n.primeFactors m n).trans_eq
      (Finset.sum_congr rfl fun d hd ↦ ?_)
    simp [filteredTruncatedMoebiusWeight_apply, truncatedMoebiusWeight_apply,
      Finset.inter_eq_left.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn.ne')]

/-- Bonferroni's lower sieve inequality at odd prime-factor cutoff $2 m + 1$. -/
theorem isLowerMoebius_truncatedMoebiusWeight_odd (m : ℕ) :
    BoundingSieve.IsLowerMoebius (truncatedMoebiusWeight (2 * m + 1)) := by
  intro n; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine (Finset.sum_congr rfl fun d hd ↦ ?_).trans_le
      (isLowerMoebius_filteredTruncatedMoebiusWeight_odd n.primeFactors m n)
    simp [filteredTruncatedMoebiusWeight_apply, truncatedMoebiusWeight_apply,
      Finset.inter_eq_left.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn.ne')]

private lemma sum_Ico_pow_div_factorial_le {x : ℝ} {n M : ℕ} (hx : 0 ≤ x) (hxn : 2 * x ≤ (n : ℝ)) :
    ∑ k ∈ Finset.Ico n M, x ^ k / (k.factorial : ℝ) ≤ 2 * (x ^ n / (n.factorial : ℝ)) := by
  rcases lt_or_ge M n with hlt | hle
  · rw [Finset.Ico_eq_empty (not_lt.mpr hlt.le), Finset.sum_empty]; positivity
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
    suffices h : ∑ j ∈ Finset.range d, x ^ (n + j) / ((n + j).factorial : ℝ) ≤
        (x ^ n / (n.factorial : ℝ)) * (2 - 2 * (1 / 2 : ℝ) ^ d) by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact h.trans (by nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ d by positivity,
        show (0 : ℝ) ≤ x ^ n / (n.factorial : ℝ) by positivity])
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hterm : x ^ (n + d) / ((n + d).factorial : ℝ) ≤
          (x ^ n / (n.factorial : ℝ)) * (1 / 2 : ℝ) ^ d := by
        clear ih; induction d with
        | zero => simp
        | succ j ihj =>
          have hn_pos : (0 : ℝ) < (n + j + 1 : ℕ) := by exact_mod_cast (by omega : 0 < n + j + 1)
          have hxr : x / ((n + j + 1 : ℕ) : ℝ) ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by
            have : (n : ℝ) ≤ ((n + j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n (j + 1)
            linarith)
          rw [show x ^ (n + (j + 1)) / ((n + (j + 1)).factorial : ℝ) =
            (x ^ (n + j) / ((n + j).factorial : ℝ)) * (x / ((n + j + 1 : ℕ) : ℝ)) by
              rw [← add_assoc, pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring, pow_succ,
            ← mul_assoc]
          exact mul_le_mul ihj hxr (by positivity) (by positivity)
      linarith

/-- Numerical bound $e^{1/2} \le 2$. -/
lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  linarith [show (1 / 2 : ℝ) * Real.exp (1 / 2) ≤ 1 by
    simpa [inv_mul_cancel₀ hexp.ne'] using mul_le_mul_of_nonneg_right h hexp.le]

private lemma exp_neg_mul_le_one_sub {c₁ x : ℝ} (hc₁ : 1 < c₁) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1 - 1 / c₁) : Real.exp (-(c₁ * x)) ≤ 1 - x := by
  have hc1_pos : 0 < c₁ := zero_lt_one.trans hc₁
  have hpos : 0 < 1 - x := by linarith [one_div_pos.mpr hc1_pos]
  have h1c : 1 / c₁ ≤ 1 - x := by linarith
  have hquot : x / (1 - x) ≤ c₁ * x := by
    have hle := div_le_div_of_nonneg_left hx0 (one_div_pos.mpr hc1_pos) h1c
    rwa [one_div, div_inv_eq_mul, mul_comm] at hle
  have hexp : 1 / (1 - x) ≤ Real.exp (c₁ * x) := by
    have hsplit : 1 / (1 - x) = x / (1 - x) + 1 := by field_simp [hpos.ne']; ring
    linarith [Real.add_one_le_exp (c₁ * x)]
  rw [Real.exp_neg]; exact inv_le_of_inv_le₀ hpos (by simpa [one_div] using hexp)

private lemma one_le_exp_mul_prod_one_sub {S : Finset ℕ} {β : ℕ → ℝ} {c₁ : ℝ}
    (hc₁ : 1 < c₁) (hS : ∀ p ∈ S, 0 ≤ β p ∧ β p ≤ 1 - 1 / c₁) :
    1 ≤ Real.exp (c₁ * ∑ p ∈ S, β p) * ∏ p ∈ S, (1 - β p) := by
  have hexp : Real.exp (-(c₁ * ∑ p ∈ S, β p)) ≤ ∏ p ∈ S, (1 - β p) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Real.exp_nonneg _)
      fun p hp ↦ exp_neg_mul_le_one_sub hc₁ (hS p hp).1 (hS p hp).2
  simpa [← Real.exp_add] using mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg (c₁ * ∑ p ∈ S, β p))

private lemma abs_sum_powerset_le_sub_prod_le {S : Finset ℕ} {β : ℕ → ℝ} {c₁ : ℝ} {m : ℕ}
    (hc₁ : 1 < c₁) (hS : ∀ p ∈ S, 0 ≤ β p ∧ β p ≤ 1 - 1 / c₁)
    (hB_le : 2 * ∑ p ∈ S, β p ≤ ((2 * m + 1 : ℕ) : ℝ)) :
    |(∑ A ∈ S.powerset with A.card ≤ 2 * m, (-1 : ℝ) ^ A.card * ∏ p ∈ A, β p) -
        ∏ p ∈ S, (1 - β p)| ≤
      2 * Finset.brunTheta β c₁ S m * ∏ p ∈ S, (1 - β p) := by
  have hβ : ∀ p ∈ S, 0 ≤ β p := fun p hp ↦ (hS p hp).1
  have hdiff : (∏ p ∈ S, (1 - β p)) -
      (∑ A ∈ S.powerset with A.card ≤ 2 * m, (-1 : ℝ) ^ A.card * ∏ p ∈ A, β p) =
      ∑ A ∈ S.powerset with ¬ A.card ≤ 2 * m, (-1 : ℝ) ^ A.card * ∏ p ∈ A, β p := by
    rw [← sum_powerset_neg_one_pow_mul_prod,
      ← Finset.sum_filter_add_sum_filter_not S.powerset (fun A ↦ A.card ≤ 2 * m)]; ring
  have hpart : (S.powerset.filter (fun A ↦ ¬ A.card ≤ 2 * m)) =
      (Finset.Ico (2 * m + 1) (S.card + 1)).biUnion (fun k ↦ S.powersetCard k) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_Ico, Finset.mem_powersetCard]
    exact ⟨fun ⟨hAS, hgt⟩ ↦ ⟨A.card, ⟨by omega, Nat.lt_succ_of_le (Finset.card_le_card hAS)⟩,
      hAS, rfl⟩, fun ⟨k, ⟨hk1, _⟩, hAS, hcard⟩ ↦ ⟨hAS, by omega⟩⟩
  rw [abs_sub_comm, hdiff, hpart]
  calc |∑ A ∈ (Finset.Ico (2 * m + 1) (S.card + 1)).biUnion (fun k ↦ S.powersetCard k),
          (-1 : ℝ) ^ A.card * ∏ p ∈ A, β p|
      ≤ ∑ A ∈ (Finset.Ico (2 * m + 1) (S.card + 1)).biUnion (fun k ↦ S.powersetCard k),
          ∏ p ∈ A, β p := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A hA ↦ by
        rcases Finset.mem_biUnion.mp hA with ⟨_, _, h⟩
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg
          (Finset.prod_nonneg fun p hp ↦ hβ p ((Finset.mem_powersetCard.mp h).1 hp))])
    _ = ∑ k ∈ Finset.Ico (2 * m + 1) (S.card + 1), ∑ A ∈ S.powersetCard k, ∏ p ∈ A, β p :=
        Finset.sum_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun A h1 h2 ↦
          hij ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
    _ ≤ ∑ k ∈ Finset.Ico (2 * m + 1) (S.card + 1), (∑ p ∈ S, β p) ^ k / (k.factorial : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_powersetCard_prod_le_pow_div_factorial hβ k
    _ ≤ 2 * ((∑ p ∈ S, β p) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) :=
        sum_Ico_pow_div_factorial_le (Finset.sum_nonneg hβ) hB_le
    _ ≤ 2 * Finset.brunTheta β c₁ S m * ∏ p ∈ S, (1 - β p) := by
        rw [Finset.brunTheta_apply]
        have hterm : 0 ≤ (∑ p ∈ S, β p) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) := by
          have : 0 ≤ ∑ p ∈ S, β p := Finset.sum_nonneg hβ; positivity
        nlinarith [mul_le_mul_of_nonneg_left (one_le_exp_mul_prod_one_sub hc₁ hS)
          (mul_nonneg zero_le_two hterm)]

private lemma sum_powerset_eq_odd_eq_neg_sum_powersetCard (S : Finset ℕ) (β : ℕ → ℝ) (m : ℕ) :
    (∑ A ∈ S.powerset with A.card = 2 * m + 1, (-1 : ℝ) ^ A.card * ∏ p ∈ A, β p) =
      -(∑ A ∈ S.powersetCard (2 * m + 1), ∏ p ∈ A, β p) := by
  rw [Finset.powersetCard_eq_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [(Finset.mem_filter.mp hA).2, pow_succ, pow_mul, neg_one_sq, one_pow]; ring

private lemma sum_powerset_eq_odd_nonpos {S : Finset ℕ} {β : ℕ → ℝ} (m : ℕ)
    (hβ : ∀ p ∈ S, 0 ≤ β p) :
    (∑ A ∈ S.powerset with A.card = 2 * m + 1, (-1 : ℝ) ^ A.card * ∏ p ∈ A, β p) ≤ 0 := by
  rw [sum_powerset_eq_odd_eq_neg_sum_powersetCard, neg_nonpos]
  exact Finset.sum_nonneg fun A hA ↦
    Finset.prod_nonneg fun p hp ↦ hβ p ((Finset.mem_powersetCard.mp hA).1 hp)

private lemma neg_brunTheta_mul_prod_le_sum_powerset_eq {S : Finset ℕ} {β : ℕ → ℝ} {c₁ : ℝ} (m : ℕ)
    (hc₁ : 1 < c₁) (hS : ∀ p ∈ S, 0 ≤ β p ∧ β p ≤ 1 - 1 / c₁) :
    -(Finset.brunTheta β c₁ S m * ∏ p ∈ S, (1 - β p)) ≤
      (∑ A ∈ S.powerset with A.card = 2 * m + 1, (-1 : ℝ) ^ A.card * ∏ p ∈ A, β p) := by
  have hβ : ∀ p ∈ S, 0 ≤ β p := fun p hp ↦ (hS p hp).1
  rw [sum_powerset_eq_odd_eq_neg_sum_powersetCard]
  have hterm : 0 ≤ (∑ p ∈ S, β p) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) := by
    have : 0 ≤ ∑ p ∈ S, β p := Finset.sum_nonneg hβ; positivity
  refine neg_le_neg ((Finset.sum_powersetCard_prod_le_pow_div_factorial hβ (2 * m + 1)).trans ?_)
  rw [Finset.brunTheta_apply]
  nlinarith [mul_le_mul_of_nonneg_left (one_le_exp_mul_prod_one_sub hc₁ hS) hterm]
section BrunPowersetApprox
private lemma brunPowersetSum_brunInd_bounds {β : ℕ → ℝ} {c₁ : ℝ} {S : ℕ → Finset ℕ} {m : ℕ → ℕ}
    {K : ℕ} (hc₁ : 1 < c₁) (hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) S)
    (hS : ∀ k < K, (∀ p ∈ S k, 0 ≤ β p ∧ β p ≤ 1 - 1 / c₁) ∧
      2 * ∑ p ∈ S k, β p ≤ ((2 * m k + 1 : ℕ) : ℝ))
    (htheta : ∑ k ∈ Finset.range K, Finset.brunTheta β c₁ (S k) (m k) ≤ 1 / 8) :
    0 ≤ Finset.brunPowersetSum β (brunInd S m true K) ((Finset.range K).biUnion S) ∧
      Finset.brunPowersetSum β (brunInd S m true K) ((Finset.range K).biUnion S) ≤
        Real.exp (2 * ∑ k ∈ Finset.range K, Finset.brunTheta β c₁ (S k) (m k)) *
          ∏ p ∈ (Finset.range K).biUnion S, (1 - β p) ∧
      (1 - 4 * ∑ k ∈ Finset.range K, Finset.brunTheta β c₁ (S k) (m k)) *
          (∏ p ∈ (Finset.range K).biUnion S, (1 - β p)) ≤
        Finset.brunPowersetSum β (brunInd S m false K) ((Finset.range K).biUnion S) := by
  have hc1_pos : 0 < c₁ := zero_lt_one.trans hc₁; induction K with
  | zero => simp [brunInd_empty]
  | succ K ih =>
    rcases pairwiseDisjoint_range_succ_iff.mp hdisj with ⟨hdK, hpw⟩
    have hSK := hS K (Nat.lt_succ_self K); have hrest := fun k hk ↦ hS k (Nat.lt_succ_of_lt hk)
    set θK := Finset.brunTheta β c₁ (S K) (m K)
    set θR := ∑ k ∈ Finset.range K, Finset.brunTheta β c₁ (S k) (m k)
    have hθK : 0 ≤ θK := Finset.brunTheta_nonneg c₁ (fun p hp ↦ (hSK.1 p hp).1) (m K)
    have hθR : 0 ≤ θR := Finset.sum_nonneg fun k hk ↦
      Finset.brunTheta_nonneg c₁ (fun p hp ↦ ((hrest k (Finset.mem_range.mp hk)).1 p hp).1) (m k)
    rw [Finset.sum_range_succ] at htheta ⊢
    rcases ih hpw hrest (by linarith) with ⟨hM_nn, hM_hi, hM_lo⟩
    set UK := ∑ A ∈ (S K).powerset with A.card ≤ 2 * m K, (-1 : ℝ) ^ A.card * ∏ p ∈ A, β p
    set WK := ∑ A ∈ (S K).powerset with A.card = 2 * m K + 1, (-1 : ℝ) ^ A.card * ∏ p ∈ A, β p
    set MT := Finset.brunPowersetSum β (brunInd S m true K) ((Finset.range K).biUnion S)
    set MF := Finset.brunPowersetSum β (brunInd S m false K) ((Finset.range K).biUnion S)
    set VS := ∏ p ∈ S K, (1 - β p); set VU := ∏ p ∈ (Finset.range K).biUnion S, (1 - β p)
    have hself : (Finset.range (K + 1)).biUnion S ∩ S K = S K := by
      rw [Finset.range_add_one, Finset.biUnion_insert]
      exact Finset.inter_eq_right.mpr Finset.subset_union_left
    have hrange : (Finset.range (K + 1)).biUnion S ∩ (Finset.range K).biUnion S =
        (Finset.range K).biUnion S := by
      rw [Finset.range_add_one, Finset.biUnion_insert]
      exact Finset.inter_eq_right.mpr Finset.subset_union_right
    have htrue_step : Finset.brunPowersetSum β (brunInd S m true (K + 1))
        ((Finset.range (K + 1)).biUnion S) = UK * MT := by
      have htrue : brunInd S m true (K + 1) =
          fun A ↦ (if (A ∩ S K).card ≤ 2 * m K then 1 else 0) * brunInd S m true K A := rfl
      rw [htrue, brunPowersetSum_mul_brunInd (· ≤ 2 * m K) true hdK subset_rfl, hself, hrange]
    have hfalse_step : Finset.brunPowersetSum β (brunInd S m false (K + 1))
        ((Finset.range (K + 1)).biUnion S) = UK * MF + WK * MT := by
      rw [brunPowersetSum_brunInd_false_succ_of_subset β m hdK subset_rfl, hself, hrange]
    rw [htrue_step, hfalse_step, show (∏ p ∈ (Finset.range (K + 1)).biUnion S, (1 - β p)) =
      VS * VU by rw [Finset.range_add_one, Finset.biUnion_insert, Finset.prod_union hdK]]
    have hVS : 0 ≤ VS := Finset.prod_nonneg fun p hp ↦
      by linarith [(hSK.1 p hp).2, one_div_pos.mpr hc1_pos]
    have hVU : 0 ≤ VU := Finset.prod_nonneg fun p hp ↦ by
      rcases Finset.mem_biUnion.mp hp with ⟨k, hk, hpk⟩
      linarith [((hrest k (Finset.mem_range.mp hk)).1 p hpk).2, one_div_pos.mpr hc1_pos]
    have habs := abs_le.mp (abs_sum_powerset_le_sub_prod_le hc₁ hSK.1 hSK.2)
    have hU_lo : (1 - 2 * θK) * VS ≤ UK := by linarith
    have hU_nn : 0 ≤ UK := (mul_nonneg (by linarith : 0 ≤ 1 - 2 * θK) hVS).trans hU_lo
    have hU_hi : UK ≤ Real.exp (2 * θK) * VS := (by linarith : UK ≤ (2 * θK + 1) * VS).trans
      (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hVS)
    refine ⟨mul_nonneg hU_nn hM_nn, (mul_le_mul hU_hi hM_hi hM_nn
      (mul_nonneg (Real.exp_nonneg _) hVS)).trans_eq (by rw [mul_add, Real.exp_add]; ring), ?_⟩
    have hW_lo := neg_brunTheta_mul_prod_le_sum_powerset_eq (m K) hc₁ hSK.1
    have hW_np := sum_powerset_eq_odd_nonpos (m K) (fun p hp ↦ (hSK.1 p hp).1)
    have hM_hi2 : MT ≤ 2 * VU := hM_hi.trans (mul_le_mul_of_nonneg_right
      ((Real.exp_le_exp.mpr (by linarith)).trans exp_half_le_two) hVU)
    have h1 := mul_le_mul hU_lo hM_lo (mul_nonneg (by linarith : 0 ≤ 1 - 4 * θR) hVU) hU_nn
    have h2 := (mul_le_mul_of_nonneg_right hW_lo (mul_nonneg zero_le_two hVU)).trans
      (mul_le_mul_of_nonpos_left hM_hi2 hW_np)
    have hnn : 0 ≤ 8 * θK * θR * (VS * VU) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hθK) hθR) (mul_nonneg hVS hVU)
    linarith [show ((1 - 2 * θK) * VS) * ((1 - 4 * θR) * VU) + -(θK * VS) * (2 * VU) =
      (1 - 4 * (θR + θK)) * (VS * VU) + 8 * θK * θR * (VS * VU) by ring]

/-- Nonnegativity of the multi-interval upper Brun powerset sum. -/
theorem brunPowersetSum_brunInd_true_nonneg {β : ℕ → ℝ} {c₁ : ℝ} {S : ℕ → Finset ℕ} {m : ℕ → ℕ}
    {K : ℕ} (hc₁ : 1 < c₁) (hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) S)
    (hS : ∀ k < K, (∀ p ∈ S k, 0 ≤ β p ∧ β p ≤ 1 - 1 / c₁) ∧
      2 * ∑ p ∈ S k, β p ≤ ((2 * m k + 1 : ℕ) : ℝ))
    (htheta : ∑ k ∈ Finset.range K, Finset.brunTheta β c₁ (S k) (m k) ≤ 1 / 8) :
    0 ≤ Finset.brunPowersetSum β (brunInd S m true K) ((Finset.range K).biUnion S) :=
  (brunPowersetSum_brunInd_bounds hc₁ hdisj hS htheta).1

/-- Multi-interval Brun upper product bound across pairwise disjoint prime intervals. -/
theorem brunPowersetSum_brunInd_true_le {β : ℕ → ℝ} {c₁ : ℝ} {S : ℕ → Finset ℕ} {m : ℕ → ℕ}
    {K : ℕ} (hc₁ : 1 < c₁) (hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) S)
    (hS : ∀ k < K, (∀ p ∈ S k, 0 ≤ β p ∧ β p ≤ 1 - 1 / c₁) ∧
      2 * ∑ p ∈ S k, β p ≤ ((2 * m k + 1 : ℕ) : ℝ))
    (htheta : ∑ k ∈ Finset.range K, Finset.brunTheta β c₁ (S k) (m k) ≤ 1 / 8) :
    Finset.brunPowersetSum β (brunInd S m true K) ((Finset.range K).biUnion S) ≤
      Real.exp (2 * ∑ k ∈ Finset.range K, Finset.brunTheta β c₁ (S k) (m k)) *
        ∏ p ∈ (Finset.range K).biUnion S, (1 - β p) :=
  (brunPowersetSum_brunInd_bounds hc₁ hdisj hS htheta).2.1

/-- Multi-interval Brun lower product bound across pairwise disjoint prime intervals. -/
theorem le_brunPowersetSum_brunInd_false {β : ℕ → ℝ} {c₁ : ℝ} {S : ℕ → Finset ℕ} {m : ℕ → ℕ}
    {K : ℕ} (hc₁ : 1 < c₁) (hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) S)
    (hS : ∀ k < K, (∀ p ∈ S k, 0 ≤ β p ∧ β p ≤ 1 - 1 / c₁) ∧
      2 * ∑ p ∈ S k, β p ≤ ((2 * m k + 1 : ℕ) : ℝ))
    (htheta : ∑ k ∈ Finset.range K, Finset.brunTheta β c₁ (S k) (m k) ≤ 1 / 8) :
    (1 - 4 * ∑ k ∈ Finset.range K, Finset.brunTheta β c₁ (S k) (m k)) *
        (∏ p ∈ (Finset.range K).biUnion S, (1 - β p)) ≤
      Finset.brunPowersetSum β (brunInd S m false K) ((Finset.range K).biUnion S) :=
  (brunPowersetSum_brunInd_bounds hc₁ hdisj hS htheta).2.2
end BrunPowersetApprox
end Nat
