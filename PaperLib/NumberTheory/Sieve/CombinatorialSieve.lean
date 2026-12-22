module

public import PaperLib.NumberTheory.Sieve.BrunPureSieve
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import PaperLib.NumberTheory.EulerProduct.MeisselMertens

/-!
# The Fundamental Lemma of the Combinatorial Sieve and Geometric Brun Sieve Cutoff

This module formalizes combinatorial sieve axioms $(A_0)$, $(A_1)$, $(A_2)$, the sifting Euler
product, Mertens' First Theorem on sifting intervals, the unconditional Fundamental Lemma via the
square-root Brun ladder, and the geometric Brun sieve cutoff interval (`Nat.IsSquarefreeOutside`,
`Nat.SatisfiesSieveAxiomA0`, `Nat.SatisfiesSieveAxiomA1`, `Nat.SatisfiesSieveAxiomA2`,
`Nat.sieveEulerProd`, `Nat.brunLadderWeight`, `Nat.siftedSeqSum_le_of_satisfiesSieveAxioms`,
`Nat.le_siftedSeqSum_of_satisfiesSieveAxioms`, and `Nat.geometricSiftingPrimes`).

## Main declarations

- `Nat.IsSquarefreeOutside`, `Nat.SatisfiesSieveAxiomA0`, `Nat.SatisfiesSieveAxiomA1`,
  `Nat.sievePrimeLogSum`, `Nat.SatisfiesSieveAxiomA2`, `Nat.sieveEulerProd`
- `Nat.mertensLogWeight`, `Nat.sum_Icc_vonMangoldt_mul_div`,
  `Nat.abs_sum_primesLE_mertensLogWeight_sub_log_le`, `Nat.abs_sievePrimeLogSum_inv_sub_log_le`,
  `Nat.satisfiesSieveAxiomA0_inv_cast`, `Nat.satisfiesSieveAxiomA2_inv_cast`,
  `Nat.satisfiesSieveAxiomA1_const_one_inv`
- `Nat.brunBaseOrder`, `Nat.fundamentalLemmaExponent`, `Nat.brunLadderLength`,
  `Nat.brunLadderStep`, `Nat.brunLadderWeight`, `Nat.siftedSeqSum_le_of_satisfiesSieveAxioms`,
  `Nat.le_siftedSeqSum_of_satisfiesSieveAxioms`, `Nat.exists_satisfiesSieveAxioms`
- `Nat.geometricBrunRatio`, `Nat.geometricBrunCutoff`, `Nat.geometricSiftingPrimes`,
  `Nat.mem_sdiff_geometricSiftingPrimes_iff`, `Nat.sum_geometricSiftingPrimes_le`,
  `Nat.isSupportedOnSieveDivisors_filteredTruncatedMoebiusWeight`
-/

@[expose] public section
namespace Nat
/-- A natural number $d$ is squarefree outside a finite set $B \subseteq \mathbb{N}$ if $d$ is
squarefree and no element of $B$ divides $d$. -/
def IsSquarefreeOutside (B : Finset ℕ) (d : ℕ) : Prop := Squarefree d ∧ ∀ p ∈ B, ¬ p ∣ d

/-- Definitional characterization of `Nat.IsSquarefreeOutside`. -/
@[simp, grind =] lemma isSquarefreeOutside_iff {B : Finset ℕ} {d : ℕ} :
    IsSquarefreeOutside B d ↔ Squarefree d ∧ ∀ p ∈ B, ¬ p ∣ d := Iff.rfl

/-- A prime $p \notin B$ is squarefree outside $B$ whenever $1 \notin B$. -/
lemma isSquarefreeOutside_prime {B : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpB : p ∉ B)
    (h1 : 1 ∉ B) : IsSquarefreeOutside B p := by
  refine ⟨hp.squarefree, fun q hq hqp ↦ ?_⟩
  rcases (Nat.dvd_prime hp).mp hqp with rfl | rfl <;> contradiction

/-- Every finite product of distinct primes outside a prime set $B$ is squarefree outside $B$. -/
theorem isSquarefreeOutside_prod_of_primes {B S : Finset ℕ} (hB : ∀ q ∈ B, q.Prime)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∉ B) : IsSquarefreeOutside B (∏ p ∈ S, p) := by
  refine ⟨Finset.squarefree_prod_of_pairwise_isCoprime
    (fun _ hp _ hq hpq ↦ coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hS _ hp).1 (hS _ hq).1).mpr hpq))
    (fun _ hp ↦ (hS _ hp).1.squarefree), fun q hq hqdvd ↦ ?_⟩
  rcases (Prime.dvd_finsetProd_iff (hB q hq).prime _).mp hqdvd with ⟨p, hp, hqp⟩
  exact (hS p hp).2 ((((Nat.dvd_prime (hS p hp).1).mp hqp).resolve_left (hB q hq).ne_one) ▸ hq)

/-- Positive witness for `Nat.IsSquarefreeOutside` at $B = \{2\}$. -/
lemma exists_isSquarefreeOutside : ∃ d : ℕ, IsSquarefreeOutside {2} d :=
  ⟨3, Nat.prime_three.squarefree, by decide⟩

/-- Negative witness: $0$ is not squarefree outside any finite set $B$. -/
lemma not_isSquarefreeOutside_zero (B : Finset ℕ) : ¬ IsSquarefreeOutside B 0 := fun h ↦
  h.1.ne_zero rfl

/-- Non-tautology witness for `Nat.IsSquarefreeOutside` at $B = \{2\}$. -/
lemma exists_not_isSquarefreeOutside : ∃ d : ℕ, ¬ IsSquarefreeOutside {2} d := ⟨0, by simp⟩

/-- Sieve axiom $(A_0)$: $c_1 > 1$, $\beta(1) = 1$, $\beta$ is coprime-multiplicative on integers
squarefree outside $B$, and $0 \le \beta(p) \le 1 - 1 / c_1$ for every prime $p \notin B$. -/
def SatisfiesSieveAxiomA0 (B : Finset ℕ) (β : ℕ → ℝ) (c₁ : ℝ) : Prop :=
  1 < c₁ ∧ β 1 = 1 ∧
    (∀ d₁ d₂ : ℕ, IsSquarefreeOutside B d₁ → IsSquarefreeOutside B d₂ →
      Nat.Coprime d₁ d₂ → β (d₁ * d₂) = β d₁ * β d₂) ∧
    ∀ p : ℕ, p.Prime → p ∉ B → 0 ≤ β p ∧ β p ≤ 1 - 1 / c₁

/-- Definitional characterization of `Nat.SatisfiesSieveAxiomA0`. -/
@[simp, grind =] lemma satisfiesSieveAxiomA0_iff {B : Finset ℕ} {β : ℕ → ℝ} {c₁ : ℝ} :
    SatisfiesSieveAxiomA0 B β c₁ ↔ 1 < c₁ ∧ β 1 = 1 ∧
      (∀ d₁ d₂ : ℕ, IsSquarefreeOutside B d₁ → IsSquarefreeOutside B d₂ →
        Nat.Coprime d₁ d₂ → β (d₁ * d₂) = β d₁ * β d₂) ∧
      ∀ p : ℕ, p.Prime → p ∉ B → 0 ≤ β p ∧ β p ≤ 1 - 1 / c₁ := Iff.rfl
namespace SatisfiesSieveAxiomA0
section
variable {B S : Finset ℕ} {β : ℕ → ℝ} {c₁ z : ℝ} {d₁ d₂ p : ℕ}
/-- Under `Nat.SatisfiesSieveAxiomA0`, the density constant satisfies $1 < c_1$. -/
lemma one_lt (h : SatisfiesSieveAxiomA0 B β c₁) : 1 < c₁ := h.1

/-- Under `Nat.SatisfiesSieveAxiomA0`, $\beta(1) = 1$. -/
lemma apply_one (h : SatisfiesSieveAxiomA0 B β c₁) : β 1 = 1 := h.2.1

/-- Under `Nat.SatisfiesSieveAxiomA0`, $\beta$ is multiplicative on coprime integers squarefree
outside $B$. -/
lemma map_mul_of_coprime (h : SatisfiesSieveAxiomA0 B β c₁) (hd₁ : IsSquarefreeOutside B d₁)
    (hd₂ : IsSquarefreeOutside B d₂) (hcop : Nat.Coprime d₁ d₂) : β (d₁ * d₂) = β d₁ * β d₂ :=
  h.2.2.1 d₁ d₂ hd₁ hd₂ hcop

/-- Under `Nat.SatisfiesSieveAxiomA0`, $0 \le \beta(p)$ for every prime $p \notin B$. -/
lemma prime_nonneg (h : SatisfiesSieveAxiomA0 B β c₁) (hp : p.Prime) (hpB : p ∉ B) : 0 ≤ β p :=
  (h.2.2.2 p hp hpB).1

/-- Under `Nat.SatisfiesSieveAxiomA0`, $\beta(p) \le 1 - 1 / c_1$ for every prime $p \notin B$. -/
lemma prime_le_one_sub_one_div (h : SatisfiesSieveAxiomA0 B β c₁) (hp : p.Prime) (hpB : p ∉ B) :
    β p ≤ 1 - 1 / c₁ := (h.2.2.2 p hp hpB).2

/-- Under `Nat.SatisfiesSieveAxiomA0`, $0 < 1 - \beta(p)$ for every prime $p \notin B$. -/
lemma one_sub_prime_pos (h : SatisfiesSieveAxiomA0 B β c₁) (hp : p.Prime) (hpB : p ∉ B) :
    0 < 1 - β p := by
  linarith [h.prime_le_one_sub_one_div hp hpB, one_div_pos.mpr (zero_lt_one.trans h.one_lt)]

/-- Under `Nat.SatisfiesSieveAxiomA0`, $0 \le \beta(p)$ for every $p \in \mathcal{P}(B, z)$. -/
lemma nonneg_of_mem_siftingPrimes (h : SatisfiesSieveAxiomA0 B β c₁) (hp : p ∈ siftingPrimes B z) :
    0 ≤ β p := h.prime_nonneg (prime_of_mem_siftingPrimes hp) (notMem_of_mem_siftingPrimes hp)

/-- Under `Nat.SatisfiesSieveAxiomA0`, $\beta(p) \le 1 - 1 / c_1$ for every
$p \in \mathcal{P}(B, z)$. -/
lemma le_one_sub_one_div_of_mem_siftingPrimes (h : SatisfiesSieveAxiomA0 B β c₁)
    (hp : p ∈ siftingPrimes B z) : β p ≤ 1 - 1 / c₁ :=
  h.prime_le_one_sub_one_div (prime_of_mem_siftingPrimes hp) (notMem_of_mem_siftingPrimes hp)

/-- Under `Nat.SatisfiesSieveAxiomA0`, $0 < 1 - \beta(p)$ for every $p \in \mathcal{P}(B, z)$. -/
lemma one_sub_pos_of_mem_siftingPrimes (h : SatisfiesSieveAxiomA0 B β c₁)
    (hp : p ∈ siftingPrimes B z) : 0 < 1 - β p :=
  h.one_sub_prime_pos (prime_of_mem_siftingPrimes hp) (notMem_of_mem_siftingPrimes hp)

/-- Under `Nat.SatisfiesSieveAxiomA0`, $\prod_{p \in S} (1 - \beta(p)) \ge 0$ for every subset
$S \subseteq \mathcal{P}(B, z)$. -/
lemma prod_one_sub_nonneg_of_subset (h : SatisfiesSieveAxiomA0 B β c₁)
    (hS : S ⊆ siftingPrimes B z) : 0 ≤ ∏ p ∈ S, (1 - β p) :=
  Finset.prod_nonneg fun _ hp ↦ (h.one_sub_pos_of_mem_siftingPrimes (hS hp)).le
end
end SatisfiesSieveAxiomA0
/-- The reciprocal density $\beta(d) = 1 / d$ satisfies `Nat.SatisfiesSieveAxiomA0` with
$c_1 = 2$. -/
theorem satisfiesSieveAxiomA0_inv_cast (B : Finset ℕ) :
    SatisfiesSieveAxiomA0 B (fun d ↦ 1 / (d : ℝ)) 2 :=
  ⟨one_lt_two, by norm_num, fun _ _ _ _ _ ↦ by push_cast; ring, fun p hp _ ↦ ⟨by positivity, by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (by exact_mod_cast hp.two_le : (2 : ℝ) ≤ p)]⟩⟩

/-- Negative witness: $\beta = 0$ fails `Nat.SatisfiesSieveAxiomA0`. -/
lemma not_satisfiesSieveAxiomA0_zero (B : Finset ℕ) (c₁ : ℝ) :
    ¬ SatisfiesSieveAxiomA0 B (fun _ ↦ (0 : ℝ)) c₁ := fun h ↦ one_ne_zero h.apply_one.symm

/-- Sieve axiom $(A_1)$: $1 \le D < X$, $0 \le C_B$, and
$\sum_{d \in \mathcal{D}(P, D)} |r(a, N, \beta, X; d)| \le C_B X / (\log X)^{\gamma}$. -/
def SatisfiesSieveAxiomA1 (a : ℕ → ℝ) (N : ℕ) (β : ℕ → ℝ) (X D : ℝ) (P : ℕ) (γ C_B : ℝ) : Prop :=
  1 ≤ D ∧ D < X ∧ 0 ≤ C_B ∧
    ∑ d ∈ sieveDivisors P D, |progressionRemainder a N β X d| ≤ C_B * (X / (Real.log X) ^ γ)

/-- Definitional characterization of `Nat.SatisfiesSieveAxiomA1`. -/
@[simp, grind =]
lemma satisfiesSieveAxiomA1_iff {a : ℕ → ℝ} {N : ℕ} {β : ℕ → ℝ} {X D : ℝ} {P : ℕ} {γ C_B : ℝ} :
    SatisfiesSieveAxiomA1 a N β X D P γ C_B ↔ 1 ≤ D ∧ D < X ∧ 0 ≤ C_B ∧
      ∑ d ∈ sieveDivisors P D, |progressionRemainder a N β X d| ≤
        C_B * (X / (Real.log X) ^ γ) := Iff.rfl
namespace SatisfiesSieveAxiomA1
section
variable {a : ℕ → ℝ} {N P : ℕ} {β : ℕ → ℝ} {X D γ C_B : ℝ}
/-- Under `Nat.SatisfiesSieveAxiomA1`, the level of distribution satisfies $1 \le D$. -/
lemma one_le_level (h : SatisfiesSieveAxiomA1 a N β X D P γ C_B) : 1 ≤ D := h.1

/-- Under `Nat.SatisfiesSieveAxiomA1`, the level of distribution satisfies $D < X$. -/
lemma level_lt_mass (h : SatisfiesSieveAxiomA1 a N β X D P γ C_B) : D < X := h.2.1

/-- Under `Nat.SatisfiesSieveAxiomA1`, the main-term mass parameter satisfies $0 \le X$. -/
lemma mass_nonneg (h : SatisfiesSieveAxiomA1 a N β X D P γ C_B) : 0 ≤ X := by
  linarith [h.one_le_level, h.level_lt_mass]

/-- Under `Nat.SatisfiesSieveAxiomA1`, the remainder constant satisfies $0 \le C_B$. -/
lemma const_nonneg (h : SatisfiesSieveAxiomA1 a N β X D P γ C_B) : 0 ≤ C_B := h.2.2.1

/-- Remainder-sum bound extracted from `Nat.SatisfiesSieveAxiomA1`. -/
lemma sum_abs_progressionRemainder_le (h : SatisfiesSieveAxiomA1 a N β X D P γ C_B) :
    ∑ d ∈ sieveDivisors P D, |progressionRemainder a N β X d| ≤ C_B * (X / (Real.log X) ^ γ) :=
  h.2.2.2
end
end SatisfiesSieveAxiomA1
/-- Negative witness: $C_B = -1$ fails `Nat.SatisfiesSieveAxiomA1`. -/
lemma not_satisfiesSieveAxiomA1_neg_const (a : ℕ → ℝ) (N : ℕ) (β : ℕ → ℝ) (X D : ℝ) (P : ℕ)
    (γ : ℝ) : ¬ SatisfiesSieveAxiomA1 a N β X D P γ (-1) := fun h ↦ by linarith [h.const_nonneg]

/-- Logarithmic prime sum $L(B, \beta; w, z) := \sum_{p \in \mathcal{P}(B, z),\, p \ge w}
\beta(p)\log p$. -/
noncomputable def sievePrimeLogSum (B : Finset ℕ) (β : ℕ → ℝ) (w z : ℝ) : ℝ :=
  ∑ p ∈ (siftingPrimes B z).filter (fun p : ℕ ↦ w ≤ (p : ℝ)), β p * Real.log (p : ℝ)

/-- Definitional formula for `Nat.sievePrimeLogSum`. -/
@[simp, grind =] lemma sievePrimeLogSum_eq_sum_filter (B : Finset ℕ) (β : ℕ → ℝ) (w z : ℝ) :
    sievePrimeLogSum B β w z =
      ∑ p ∈ (siftingPrimes B z).filter (fun p : ℕ ↦ w ≤ (p : ℝ)), β p * Real.log (p : ℝ) := rfl

/-- Sieve axiom $(A_2)$ of dimension $t > 0$ and error $c_2 \ge 0$ on $2 \le w \le z$. -/
def SatisfiesSieveAxiomA2 (B : Finset ℕ) (β : ℕ → ℝ) (z t c₂ : ℝ) : Prop :=
  0 < t ∧ 0 ≤ c₂ ∧ ∀ w : ℝ, 2 ≤ w → w ≤ z → |sievePrimeLogSum B β w z - t * Real.log (z / w)| ≤ c₂

/-- Definitional characterization of `Nat.SatisfiesSieveAxiomA2`. -/
@[simp, grind =] lemma satisfiesSieveAxiomA2_iff {B : Finset ℕ} {β : ℕ → ℝ} {z t c₂ : ℝ} :
    SatisfiesSieveAxiomA2 B β z t c₂ ↔ 0 < t ∧ 0 ≤ c₂ ∧
      ∀ w : ℝ, 2 ≤ w → w ≤ z → |sievePrimeLogSum B β w z - t * Real.log (z / w)| ≤ c₂ := Iff.rfl
namespace SatisfiesSieveAxiomA2
section
variable {B : Finset ℕ} {β : ℕ → ℝ} {z t c₂ w : ℝ}
/-- Under `Nat.SatisfiesSieveAxiomA2`, the sieve dimension satisfies $0 < t$. -/
lemma dim_pos (h : SatisfiesSieveAxiomA2 B β z t c₂) : 0 < t := h.1

/-- Under `Nat.SatisfiesSieveAxiomA2`, the error constant satisfies $0 \le c_2$. -/
lemma err_nonneg (h : SatisfiesSieveAxiomA2 B β z t c₂) : 0 ≤ c₂ := h.2.1

/-- Two-sided logarithmic prime-sum deviation bound extracted from `Nat.SatisfiesSieveAxiomA2`. -/
lemma abs_sievePrimeLogSum_sub_le (h : SatisfiesSieveAxiomA2 B β z t c₂) (hw2 : 2 ≤ w)
    (hwz : w ≤ z) : |sievePrimeLogSum B β w z - t * Real.log (z / w)| ≤ c₂ := h.2.2 w hw2 hwz

/-- Upper bound $L(B, \beta; w, z) \le t \log(z / w) + c_2$ under `Nat.SatisfiesSieveAxiomA2`. -/
lemma sievePrimeLogSum_le (h : SatisfiesSieveAxiomA2 B β z t c₂) (hw2 : 2 ≤ w) (hwz : w ≤ z) :
    sievePrimeLogSum B β w z ≤ t * Real.log (z / w) + c₂ := by
  linarith [(abs_le.mp (h.abs_sievePrimeLogSum_sub_le hw2 hwz)).2]

/-- Lower bound $t \log(z / w) - c_2 \le L(B, \beta; w, z)$ under `Nat.SatisfiesSieveAxiomA2`. -/
lemma le_sievePrimeLogSum (h : SatisfiesSieveAxiomA2 B β z t c₂) (hw2 : 2 ≤ w) (hwz : w ≤ z) :
    t * Real.log (z / w) - c₂ ≤ sievePrimeLogSum B β w z := by
  linarith [(abs_le.mp (h.abs_sievePrimeLogSum_sub_le hw2 hwz)).1]
end
end SatisfiesSieveAxiomA2
/-- Negative witness: dimension $t = 0$ fails `Nat.SatisfiesSieveAxiomA2`. -/
lemma not_satisfiesSieveAxiomA2_zero_dim (B : Finset ℕ) (β : ℕ → ℝ) (z c₂ : ℝ) :
    ¬ SatisfiesSieveAxiomA2 B β z 0 c₂ := fun h ↦ lt_irrefl 0 h.dim_pos

/-- Sifting Euler product $V(B, \beta, z) := \prod_{p \in \mathcal{P}(B, z)} (1 - \beta(p))$. -/
noncomputable def sieveEulerProd (B : Finset ℕ) (β : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∏ p ∈ siftingPrimes B z, (1 - β p)

/-- Definitional formula for `Nat.sieveEulerProd`. -/
@[simp, grind =] lemma sieveEulerProd_eq_prod (B : Finset ℕ) (β : ℕ → ℝ) (z : ℝ) :
    sieveEulerProd B β z = ∏ p ∈ siftingPrimes B z, (1 - β p) := rfl

/-- Strict positivity $V(B, \beta, z) > 0$ under `Nat.SatisfiesSieveAxiomA0`. -/
theorem sieveEulerProd_pos {B : Finset ℕ} {β : ℕ → ℝ} {c₁ : ℝ}
    (hA0 : SatisfiesSieveAxiomA0 B β c₁) (z : ℝ) : 0 < sieveEulerProd B β z :=
  Finset.prod_pos fun _ hp ↦ hA0.one_sub_pos_of_mem_siftingPrimes hp

private lemma apply_prod_primes_of_satisfiesSieveAxiomA0 {B A : Finset ℕ} {β : ℕ → ℝ} {c₁ : ℝ}
    (hB : ∀ q ∈ B, q.Prime) (hA0 : SatisfiesSieveAxiomA0 B β c₁)
    (hA : ∀ p ∈ A, p.Prime ∧ p ∉ B) : β (∏ p ∈ A, p) = ∏ p ∈ A, β p := by
  have h1B : 1 ∉ B := fun h1 ↦ Nat.not_prime_one (hB 1 h1)
  induction A using Finset.cons_induction with
  | empty => simp [hA0.apply_one]
  | cons p s hps ih =>
    have hp := hA p (Finset.mem_cons_self p s)
    have hs : ∀ q ∈ s, q.Prime ∧ q ∉ B := fun q hq ↦ hA q (Finset.mem_cons_of_mem hq)
    have hndvd : ¬ p ∣ ∏ q ∈ s, q := fun hdvd ↦ by
      rcases (Prime.dvd_finsetProd_iff hp.1.prime _).mp hdvd with ⟨q, hq, hpq⟩
      exact hps (((Nat.dvd_prime (hs q hq).1).mp hpq |>.resolve_left hp.1.ne_one) ▸ hq)
    rw [Finset.prod_cons, Finset.prod_cons,
      hA0.map_mul_of_coprime (isSquarefreeOutside_prime hp.1 hp.2 h1B)
        (isSquarefreeOutside_prod_of_primes hB hs) (hp.1.coprime_iff_not_dvd.mpr hndvd), ih hs]

private lemma sum_divisors_siftingPrimeProd_moebiusSieveWeight_mul {B : Finset ℕ} {β : ℕ → ℝ}
    {c₁ : ℝ} (hB : ∀ q ∈ B, q.Prime) (hA0 : SatisfiesSieveAxiomA0 B β c₁)
    (g : Finset ℕ → ℝ) (z : ℝ) :
    ∑ d ∈ (siftingPrimeProd B z).divisors, moebiusSieveWeight d * g d.primeFactors * β d =
      Finset.brunPowersetSum β g (siftingPrimes B z) := by
  rw [sum_divisors_moebiusSieveWeight_mul_primeFactors (siftingPrimeProd_pos B z) g β,
    siftingPrimeProd_def, Nat.primeFactors_prod fun _ hp ↦ prime_of_mem_siftingPrimes hp,
    Finset.brunPowersetSum_def]
  exact Finset.sum_congr rfl fun A hA ↦ congr_arg _ (apply_prod_primes_of_satisfiesSieveAxiomA0
    hB hA0 fun p hp ↦ ⟨prime_of_mem_siftingPrimes (Finset.mem_powerset.mp hA hp),
      notMem_of_mem_siftingPrimes (Finset.mem_powerset.mp hA hp)⟩)

/-- Exact Möbius divisor-sum identity $\sum_{d \mid P(B, z)} \mu_{\mathbb{R}}(d)\beta(d)
= V(B, \beta, z)$ under `Nat.SatisfiesSieveAxiomA0`. -/
theorem sum_divisors_moebius_mul_eq_sieveEulerProd {B : Finset ℕ} {β : ℕ → ℝ} {c₁ : ℝ}
    (hB : ∀ q ∈ B, q.Prime) (hA0 : SatisfiesSieveAxiomA0 B β c₁) (z : ℝ) :
    ∑ d ∈ (siftingPrimeProd B z).divisors, moebiusSieveWeight d * β d = sieveEulerProd B β z := by
  simpa [Finset.brunPowersetSum_def, sieveEulerProd_eq_prod, sum_powerset_neg_one_pow_mul_prod]
    using sum_divisors_siftingPrimeProd_moebiusSieveWeight_mul hB hA0 (fun _ ↦ 1) z

/-- Mertens logarithmic prime weight $w_{\mathrm{M}}(n) := (\log n) / n$ on $\mathbb{N}$. -/
noncomputable def mertensLogWeight (n : ℕ) : ℝ := Real.log n / n

/-- Definitional evaluation of `Nat.mertensLogWeight`. -/
@[simp, grind =] lemma mertensLogWeight_apply (n : ℕ) : mertensLogWeight n = Real.log n / n := rfl

/-- Nonnegativity of `Nat.mertensLogWeight` for every $n \in \mathbb{N}$. -/
lemma mertensLogWeight_nonneg (n : ℕ) : 0 ≤ mertensLogWeight n :=
  div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n)

private lemma mertens_log_floor_approx {x : ℝ} (hx : 2 ≤ x) :
    |Real.log x - Real.log (⌊x⌋₊ : ℝ)| ≤ 1 := by
  have hf1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr (by linarith)
  have hf_pos : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast hf1
  have hlt : x ≤ 2 * (⌊x⌋₊ : ℝ) := by
    have : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hf1
    linarith [Nat.lt_floor_add_one x]
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hf_pos (Nat.floor_le (by linarith)))),
    ← Real.log_div (by linarith) hf_pos.ne']
  exact (Real.log_le_log (_root_.div_pos (by linarith) hf_pos) ((div_le_iff₀ hf_pos).mpr hlt)).trans
    (by linarith [Real.log_le_sub_one_of_pos two_pos])

/-- Chebyshev's divisor-sum identity $\sum_{d=1}^N \Lambda(d)\lfloor N / d \rfloor
= \sum_{n=1}^N \log n$. -/
theorem sum_Icc_vonMangoldt_mul_div (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt d * ((N / d : ℕ) : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, Real.log n := by
  have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum ArithmeticFunction.vonMangoldt N
  simp only [ArithmeticFunction.vonMangoldt_mul_zeta] at h
  rw [show (1 : ℕ) = 0 + 1 from rfl, Finset.Icc_add_one_left_eq_Ioc]
  simpa [mul_comm] using h.symm

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← Real.mul_self_sqrt hx.le]
    rw [Real.log_mul hs.ne' hs.ne']; ring
  linarith [Real.log_le_sub_one_of_pos hs]

private lemma sub_one_le_cast_div (N : ℕ) {d : ℕ} (hd : 0 < d) :
    (N : ℝ) / d - 1 ≤ ((N / d : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hmod : (N : ℝ) = d * ((N / d : ℕ) : ℝ) + ((N % d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod N d).symm
  have hlt : ((N % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt N hd
  rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]; linarith

/-- Mertens' First Theorem for primes up to $N \ge 1$:
$\bigl|\sum_{p \le N} (\log p) / p - \log N\bigr| \le 9$. -/
theorem abs_sum_primesLE_mertensLogWeight_sub_log_le {N : ℕ} (hN : 1 ≤ N) :
    |(∑ p ∈ Nat.primesLE N, mertensLogWeight p) - Real.log (N : ℝ)| ≤ 9 := by
  rcases eq_or_lt_of_le hN with rfl | hgt
  · rw [Finset.eq_empty_of_forall_notMem fun p hp ↦
      not_le_of_gt (Nat.prime_of_mem_primesLE hp).one_lt (Nat.le_of_mem_primesLE hp)]
    norm_num
  · have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
    have h := EulerProduct.abs_sum_primesLE_log_div_sub_log_le h2
    rw [Nat.floor_natCast] at h; exact h.trans (by norm_num)

/-- Uniform sifting-interval Mertens bound for $\beta(d) = 1 / d$ on $2 \le w \le z$. -/
theorem abs_sievePrimeLogSum_inv_sub_log_le (B : Finset ℕ) {w z : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z) :
    |sievePrimeLogSum B (fun d ↦ 1 / (d : ℝ)) w z - Real.log (z / w)| ≤
      21 + ∑ q ∈ B, mertensLogWeight q := by
  have hz2 : 2 ≤ z := hw.trans hwz
  have hfw1 : 1 ≤ ⌊w⌋₊ := (Nat.one_le_floor_iff w).mpr (by linarith)
  have hfz1 : 1 ≤ ⌊z⌋₊ := (Nat.one_le_floor_iff z).mpr (by linarith)
  let Sfull : Finset ℕ := (Nat.primesLE ⌊z⌋₊).filter (fun p : ℕ ↦ w ≤ (p : ℝ))
  let Sdiff : Finset ℕ := Nat.primesLE ⌊z⌋₊ \ Nat.primesLE ⌊w⌋₊
  have hsub_diff : Sdiff ⊆ Sfull := fun p hp ↦ by
    rcases Finset.mem_sdiff.mp hp with ⟨hpz, hpw⟩
    have hgt : ⌊w⌋₊ < p := lt_of_not_ge fun hle ↦
      hpw (Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primesLE hpz⟩)
    have hle : (⌊w⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hgt
    exact Finset.mem_filter.mpr ⟨hpz, by linarith [Nat.lt_floor_add_one w]⟩
  have hrem_sub : Sfull \ Sdiff ⊆ {⌊w⌋₊} := fun p hp ↦ by
    rcases Finset.mem_sdiff.mp hp with ⟨hpf, hpnd⟩; rcases Finset.mem_filter.mp hpf with ⟨hpz, hwp⟩
    have hpw : p ≤ ⌊w⌋₊ := by
      by_contra h; exact hpnd (Finset.mem_sdiff.mpr ⟨hpz, fun hm ↦ h (Nat.le_of_mem_primesLE hm)⟩)
    exact Finset.mem_singleton.mpr (Nat.cast_injective (R := ℝ)
      (le_antisymm (by exact_mod_cast hpw) ((Nat.floor_le (by linarith)).trans hwp)))
  have hSdiff_sum : ∑ p ∈ Sdiff, mertensLogWeight p =
      (∑ p ∈ Nat.primesLE ⌊z⌋₊, mertensLogWeight p) - ∑ p ∈ Nat.primesLE ⌊w⌋₊, mertensLogWeight p :=
    Finset.sum_sdiff_eq_sub fun p hp ↦ Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_mem_primesLE hp).trans (Nat.floor_mono hwz), Nat.prime_of_mem_primesLE hp⟩
  have hSfull_ge : ∑ p ∈ Sdiff, mertensLogWeight p ≤ ∑ p ∈ Sfull, mertensLogWeight p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_diff fun p _ _ ↦ mertensLogWeight_nonneg p
  have hSfull_le : ∑ p ∈ Sfull, mertensLogWeight p ≤ ∑ p ∈ Sdiff, mertensLogWeight p + 1 := by
    rw [← Finset.sum_sdiff hsub_diff]
    have hpos : (0 : ℝ) < ⌊w⌋₊ := by exact_mod_cast hfw1
    linarith [(Finset.sum_le_sum_of_subset_of_nonneg hrem_sub fun p _ _ ↦
      mertensLogWeight_nonneg p).trans (by
        rw [Finset.sum_singleton, mertensLogWeight_apply, div_le_one hpos]
        linarith [Real.log_le_sub_one_of_pos hpos])]
  have hsieve_eq : sievePrimeLogSum B (fun d : ℕ ↦ 1 / (d : ℝ)) w z =
      ∑ p ∈ Sfull \ B, mertensLogWeight p := by
    rw [sievePrimeLogSum_eq_sum_filter, siftingPrimes_eq_primesLE_sdiff,
      show (Nat.primesLE ⌊z⌋₊ \ B).filter (fun p : ℕ ↦ w ≤ (p : ℝ)) = Sfull \ B by
        ext p; simp [Sfull, and_right_comm]]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mertensLogWeight_apply, one_div_mul_eq_div]
  have hsieve_le : ∑ p ∈ Sfull \ B, mertensLogWeight p ≤ ∑ p ∈ Sfull, mertensLogWeight p :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p _ _ ↦ mertensLogWeight_nonneg p
  have hsieve_ge : ∑ p ∈ Sfull, mertensLogWeight p - ∑ q ∈ B, mertensLogWeight q ≤
      ∑ p ∈ Sfull \ B, mertensLogWeight p := by
    linarith [show ∑ p ∈ Sfull \ B, mertensLogWeight p +
      ∑ p ∈ Sfull ∩ B, mertensLogWeight p = ∑ p ∈ Sfull, mertensLogWeight p by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Sfull B), Finset.sdiff_union_inter],
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right (s₁ := Sfull) (s₂ := B))
        fun q _ _ ↦ mertensLogWeight_nonneg q]
  have hMz := abs_le.mp (abs_sum_primesLE_mertensLogWeight_sub_log_le hfz1)
  have hMw := abs_le.mp (abs_sum_primesLE_mertensLogWeight_sub_log_le hfw1)
  have hLz := abs_le.mp (mertens_log_floor_approx hz2)
  have hLw := abs_le.mp (mertens_log_floor_approx hw)
  rw [hsieve_eq, Real.log_div (by linarith) (by linarith), abs_le]
  exact ⟨by linarith, by linarith [Finset.sum_nonneg fun q (_ : q ∈ B) ↦ mertensLogWeight_nonneg q]⟩

/-- Reciprocal density $\beta(d) = 1 / d$ satisfies `Nat.SatisfiesSieveAxiomA2` of dimension
$t = 1$. -/
theorem satisfiesSieveAxiomA2_inv_cast (B : Finset ℕ) (z : ℝ) :
    SatisfiesSieveAxiomA2 B (fun d ↦ 1 / (d : ℝ)) z 1 (21 + ∑ q ∈ B, mertensLogWeight q) :=
  ⟨zero_lt_one, add_nonneg (by norm_num) (Finset.sum_nonneg fun q _ ↦ mertensLogWeight_nonneg q),
    fun _ hw2 hwz ↦ by simpa [one_mul] using abs_sievePrimeLogSum_inv_sub_log_le B hw2 hwz⟩

/-- Constant sequence $a_n = 1$ with $\beta(d) = 1 / d$ satisfies `Nat.SatisfiesSieveAxiomA1`
whenever $P \ne 0$, $1 \le D$, and $D^2 < N$. -/
theorem satisfiesSieveAxiomA1_const_one_inv {N P : ℕ} {D : ℝ} (hP : P ≠ 0) (hD : 1 ≤ D)
    (hDN : D ^ 2 < (N : ℝ)) :
    SatisfiesSieveAxiomA1 (fun _ ↦ (1 : ℝ)) N (fun d ↦ 1 / (d : ℝ)) (N : ℝ) D P 1 2 := by
  have hD_pos : 0 < D := zero_lt_one.trans_le hD
  have hDN_lt : D < (N : ℝ) := (by nlinarith : D ≤ D ^ 2).trans_lt hDN
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans (hD.trans_lt hDN_lt)
  refine ⟨hD, hDN_lt, by norm_num, ?_⟩
  have hrem_le : ∀ d ∈ sieveDivisors P D,
      |progressionRemainder (fun _ ↦ (1 : ℝ)) N (fun d ↦ 1 / (d : ℝ)) (N : ℝ) d| ≤ 1 := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos
      (Nat.dvd_of_mem_divisors (mem_sieveDivisors_iff.mp hd).1) (Nat.pos_of_ne_zero hP)
    have hcard : ((Finset.Icc 1 N).filter (d ∣ ·)) =
        (Finset.Icc 1 (N / d)).map ⟨(d * ·), mul_right_injective₀ hd_pos.ne'⟩ := by
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨⟨hm1, hmN⟩, k, hmk⟩ ↦ ⟨k, ⟨Nat.pos_of_mul_pos_left (hmk ▸ hm1),
        (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)⟩, hmk.symm⟩,
        fun ⟨k, ⟨hk1, hkN⟩, hmk⟩ ↦ ⟨⟨hmk ▸ Nat.mul_pos hd_pos hk1,
        hmk ▸ (mul_comm d k) ▸ (Nat.le_div_iff_mul_le hd_pos).mp hkN⟩, ⟨k, hmk.symm⟩⟩⟩
    have hprog : progressionSeqSum (fun _ ↦ (1 : ℝ)) N d = ((N / d : ℕ) : ℝ) := by
      rw [progressionSeqSum_def, Finset.sum_const, hcard, Finset.card_map,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    rw [progressionRemainder_apply, hprog, one_div_mul_eq_div, abs_le]
    exact ⟨by linarith [sub_one_le_cast_div N hd_pos],
      by linarith [Nat.cast_div_le (m := N) (n := d) (α := ℝ)]⟩
  have hsum_le_D : ∑ d ∈ sieveDivisors P D,
      |progressionRemainder (fun _ ↦ (1 : ℝ)) N (fun d ↦ 1 / (d : ℝ)) (N : ℝ) d| ≤ D :=
    (Finset.sum_le_sum hrem_le).trans <| (Finset.sum_le_sum_of_subset_of_nonneg
      (t := Finset.Icc 1 ⌊D⌋₊) (fun d hd ↦ Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors (mem_sieveDivisors_iff.mp hd).1,
          Nat.le_floor (mem_sieveDivisors_iff.mp hd).2⟩) fun _ _ _ ↦ zero_le_one).trans <| by
      simpa using Nat.floor_le hD_pos.le
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (hD.trans_lt hDN_lt)
  have hD_lt_sqrt : D < Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq hD_pos.le]; exact Real.sqrt_lt_sqrt (sq_nonneg D) hDN
  refine hsum_le_D.trans ?_
  rw [Real.rpow_one, ← mul_div_assoc, le_div_iff₀ hlog_pos]
  nlinarith [mul_le_mul hD_lt_sqrt.le (log_le_two_mul_sqrt hN_pos) hlog_pos.le
    (Real.sqrt_pos.mpr hN_pos).le, Real.mul_self_sqrt hN_pos.le]

/-- Base truncation order $b_0(t, c_1, c_2) := \lceil (c_1 + 2)(t + 2 c_2 / \log 2) \rceil_+ + 2$.
-/
noncomputable def brunBaseOrder (t c₁ c₂ : ℝ) : ℕ := ⌈(c₁ + 2) * (t + 2 * c₂ / Real.log 2)⌉₊ + 2

/-- Definitional evaluation of `Nat.brunBaseOrder`. -/
@[simp, grind =] lemma brunBaseOrder_apply (t c₁ c₂ : ℝ) :
    brunBaseOrder t c₁ c₂ = ⌈(c₁ + 2) * (t + 2 * c₂ / Real.log 2)⌉₊ + 2 := rfl

/-- Fundamental Lemma exponent threshold $s_0(t, c_1, c_2) := 4 b_0(t, c_1, c_2) + 9$. -/
noncomputable def fundamentalLemmaExponent (t c₁ c₂ : ℝ) : ℝ := 4 * (brunBaseOrder t c₁ c₂ : ℝ) + 9

/-- Definitional evaluation of `Nat.fundamentalLemmaExponent`. -/
@[simp, grind =] lemma fundamentalLemmaExponent_apply (t c₁ c₂ : ℝ) :
    fundamentalLemmaExponent t c₁ c₂ = 4 * (brunBaseOrder t c₁ c₂ : ℝ) + 9 := rfl

/-- Dyadic ladder length $K(z)$ in the square-root Brun ladder up to $z$. -/
noncomputable def brunLadderLength (z : ℝ) : ℕ :=
  if 4 ≤ z then Nat.log 2 ⌊Real.log z / Real.log 2⌋₊ else 0

/-- Definitional evaluation of `Nat.brunLadderLength`. -/
@[simp, grind =] lemma brunLadderLength_apply (z : ℝ) :
    brunLadderLength z = if 4 ≤ z then Nat.log 2 ⌊Real.log z / Real.log 2⌋₊ else 0 := rfl

/-- The $k$-th square-root Brun ladder interval $S_k(B, z)$. -/
noncomputable def brunLadderStep (B : Finset ℕ) (z : ℝ) (k : ℕ) : Finset ℕ :=
  (siftingPrimes B z).filter fun p : ℕ ↦
    z ^ ((2 : ℝ)⁻¹ ^ (k + 1)) ≤ (p : ℝ) ∧ (k = 0 ∨ (p : ℝ) < z ^ ((2 : ℝ)⁻¹ ^ k))

/-- Definitional formula for `Nat.brunLadderStep`. -/
lemma brunLadderStep_def (B : Finset ℕ) (z : ℝ) (k : ℕ) :
    brunLadderStep B z k = (siftingPrimes B z).filter fun p : ℕ ↦
      z ^ ((2 : ℝ)⁻¹ ^ (k + 1)) ≤ (p : ℝ) ∧ (k = 0 ∨ (p : ℝ) < z ^ ((2 : ℝ)⁻¹ ^ k)) := rfl

/-- Membership characterization for `Nat.brunLadderStep`. -/
@[simp, grind =] lemma mem_brunLadderStep_iff {B : Finset ℕ} {z : ℝ} {k p : ℕ} :
    p ∈ brunLadderStep B z k ↔
      p ∈ siftingPrimes B z ∧ z ^ ((2 : ℝ)⁻¹ ^ (k + 1)) ≤ (p : ℝ) ∧
        (k = 0 ∨ (p : ℝ) < z ^ ((2 : ℝ)⁻¹ ^ k)) := Finset.mem_filter

/-- Multi-interval Brun ladder sieve weight (`true` for $\lambda^+$, `false` for $\lambda^-$). -/
noncomputable def brunLadderWeight (upper : Bool) (B : Finset ℕ) (t c₁ c₂ z : ℝ) (d : ℕ) : ℝ :=
  brunWeight (brunLadderStep B z) (fun k ↦ brunBaseOrder t c₁ c₂ + k) upper (brunLadderLength z) d

/-- Definitional evaluation of `Nat.brunLadderWeight`. -/
@[simp, grind =]
lemma brunLadderWeight_apply (upper : Bool) (B : Finset ℕ) (t c₁ c₂ z : ℝ) (d : ℕ) :
    brunLadderWeight upper B t c₁ c₂ z d =
      brunWeight (brunLadderStep B z) (fun k ↦ brunBaseOrder t c₁ c₂ + k) upper
        (brunLadderLength z) d := rfl

/-- Every Brun ladder sieve weight satisfies $|\lambda^{\pm}(d)| \le 1$. -/
lemma abs_brunLadderWeight_le_one (upper : Bool) (B : Finset ℕ) (t c₁ c₂ z : ℝ) (d : ℕ) :
    |brunLadderWeight upper B t c₁ c₂ z d| ≤ 1 := abs_brunWeight_le_one _ _ upper _ d

private lemma biUnion_brunLadderStep_subset (B : Finset ℕ) (z : ℝ) (K : ℕ) :
    (Finset.range K).biUnion (brunLadderStep B z) ⊆ siftingPrimes B z := fun _ hp ↦ by
  rcases Finset.mem_biUnion.mp hp with ⟨_, _, hpk⟩; exact (mem_brunLadderStep_iff.mp hpk).1

/-- The square-root Brun ladder intervals `Nat.brunLadderStep B z k` are pairwise disjoint across
$k \in s$. -/
lemma pairwiseDisjoint_brunLadderStep (B : Finset ℕ) (z : ℝ) (s : Set ℕ) :
    s.PairwiseDisjoint (brunLadderStep B z) := by
  have hlt_disj : ∀ {i j : ℕ}, i < j → Disjoint (brunLadderStep B z i) (brunLadderStep B z j) := by
    intro i j hlt; by_cases hz1 : 1 ≤ z
    · refine Finset.disjoint_left.mpr fun p hpi hpj ↦ ?_
      have hi := (mem_brunLadderStep_iff.mp hpi).2.1
      have hj := ((mem_brunLadderStep_iff.mp hpj).2.2).resolve_left (by omega)
      linarith [Real.rpow_le_rpow_of_exponent_le hz1
        (pow_le_pow_of_le_one (a := (2 : ℝ)⁻¹) (by norm_num) (by norm_num) (by omega : i + 1 ≤ j))]
    · refine Finset.disjoint_left.mpr fun p hpi _ ↦ ?_
      have hp := (mem_brunLadderStep_iff.mp hpi).1
      have hfz0 : ⌊z⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      have := (prime_of_mem_siftingPrimes hp).two_le
      have := le_floor_of_mem_siftingPrimes hp; omega
  exact fun i _ j _ hij ↦ (lt_or_gt_of_ne hij).elim hlt_disj fun hgt ↦ (hlt_disj hgt).symm

private lemma rpow_brunLadderLength_mem_Ico {z : ℝ} (hz2 : 2 ≤ z) :
    2 ≤ z ^ ((2 : ℝ)⁻¹ ^ brunLadderLength z) ∧ z ^ ((2 : ℝ)⁻¹ ^ brunLadderLength z) < 4 := by
  have hz_pos : 0 < z := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  rw [brunLadderLength_apply]; split_ifs with hz4
  · set u := Real.log z / Real.log 2; set K := Nat.log 2 ⌊u⌋₊
    have hu2 : 2 ≤ u := (le_div_iff₀ hlog2).mpr (hlog4 ▸ Real.log_le_log (by norm_num) hz4)
    have hfu2 : 2 ≤ ⌊u⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hu2)
    have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ K := by positivity
    have hlo : (2 : ℝ) ^ K ≤ u := (show (2 : ℝ) ^ K ≤ ⌊u⌋₊ by
      rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)).trans
      (Nat.floor_le (by linarith))
    have hhi : u < (2 : ℝ) ^ (K + 1) := (Nat.lt_floor_add_one u).trans_le (by
      rw [← Nat.cast_ofNat, ← Nat.cast_pow]
      exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two ⌊u⌋₊)
    refine ⟨(Real.log_le_log_iff two_pos (Real.rpow_pos_of_pos hz_pos _)).mp ?_,
      (Real.log_lt_log_iff (Real.rpow_pos_of_pos hz_pos _) (by norm_num)).mp ?_⟩
    · rw [Real.log_rpow hz_pos]
      simpa [← mul_assoc, ← mul_pow] using
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hlog2).mp hlo) hpow_pos.le
    · rw [Real.log_rpow hz_pos, hlog4]
      simpa [pow_succ, ← mul_assoc, ← mul_pow] using
        mul_lt_mul_of_pos_left ((div_lt_iff₀ hlog2).mp hhi) hpow_pos
  · exact ⟨by simpa using hz2, by simpa using lt_of_not_ge hz4⟩

private lemma siftingPrimes_sdiff_brunLadderStep_subset {B : Finset ℕ} {z : ℝ} (hz2 : 2 ≤ z) :
    siftingPrimes B z \ (Finset.range (brunLadderLength z)).biUnion (brunLadderStep B z) ⊆
      {2, 3} := by
  intro p hp; rcases Finset.mem_sdiff.mp hp with ⟨hp_sift, hp_not⟩
  have hp_prime : p.Prime := prime_of_mem_siftingPrimes hp_sift
  have hp_lt4 : (p : ℝ) < 4 := by
    by_contra! hp4
    have hK_ge1 : 1 ≤ brunLadderLength z := by
      by_contra! hK0; have hlt4 := (rpow_brunLadderLength_mem_Ico hz2).2
      rw [Nat.lt_one_iff.mp hK0, pow_zero, Real.rpow_one] at hlt4
      have hpz : (p : ℝ) ≤ z := ((mem_siftingPrimes_iff_le (by linarith)).mp hp_sift).2.2; linarith
    have hex : ∀ j : ℕ, 1 ≤ j → z ^ ((2 : ℝ)⁻¹ ^ j) ≤ (p : ℝ) →
        ∃ k < j, p ∈ brunLadderStep B z k := by
      intro j hj; induction j, hj using Nat.le_induction with
      | base => exact fun h1 ↦ ⟨0, Nat.zero_lt_one,
          mem_brunLadderStep_iff.mpr ⟨hp_sift, by simpa using h1, Or.inl rfl⟩⟩
      | succ m _ ihm =>
        intro hm1; by_cases hlt : (p : ℝ) < z ^ ((2 : ℝ)⁻¹ ^ m)
        · exact ⟨m, Nat.lt_succ_self m, mem_brunLadderStep_iff.mpr ⟨hp_sift, hm1, Or.inr hlt⟩⟩
        · rcases ihm (not_lt.mp hlt) with ⟨k, hk, hmem⟩
          exact ⟨k, hk.trans (Nat.lt_succ_self m), hmem⟩
    rcases hex (brunLadderLength z) hK_ge1 (((rpow_brunLadderLength_mem_Ico hz2).2).le.trans hp4)
      with ⟨k, hk, hmem⟩
    exact hp_not (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, hmem⟩)
  have hp3 : p ≤ 3 := by by_contra! hgt; linarith [show (4 : ℝ) ≤ p by exact_mod_cast hgt]
  have := hp_prime.two_le; simp only [Finset.mem_insert, Finset.mem_singleton]; omega

private lemma sum_brunLadderStep_le {B : Finset ℕ} {β : ℕ → ℝ} {c₁ z t c₂ : ℝ} {k : ℕ}
    (hA0 : SatisfiesSieveAxiomA0 B β c₁) (hA2 : SatisfiesSieveAxiomA2 B β z t c₂)
    (hk : k < brunLadderLength z) :
    ∑ p ∈ brunLadderStep B z k, β p ≤ t + 2 * c₂ / Real.log 2 := by
  have hz4 : 4 ≤ z := by by_contra hz4; rw [brunLadderLength_apply, ite_eq_right hz4] at hk; omega
  have hz_pos : 0 < z := by linarith
  set w₁ := z ^ ((2 : ℝ)⁻¹ ^ (k + 1)); set w₂ := z ^ ((2 : ℝ)⁻¹ ^ k)
  have hw1_ge2 : 2 ≤ w₁ := ((rpow_brunLadderLength_mem_Ico (by linarith)).1).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))
  have hw2_le_z : w₂ ≤ z := (Real.rpow_le_rpow_of_exponent_le (by linarith)
    (pow_le_one₀ (by norm_num) (by norm_num))).trans_eq (Real.rpow_one z)
  have hw1_le_w2 : w₁ ≤ w₂ := Real.rpow_le_rpow_of_exponent_le (by linarith)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogw1 : Real.log 2 ≤ Real.log w₁ := Real.log_le_log two_pos hw1_ge2
  have hlogw1_pos : 0 < Real.log w₁ := hlog2.trans_le hlogw1
  have hlogw2 : Real.log w₂ = 2 * Real.log w₁ := by
    simp only [w₁, w₂, Real.log_rpow hz_pos, pow_succ]; ring
  have hlog_sum : ∑ p ∈ brunLadderStep B z k, β p * Real.log (p : ℝ) ≤
      t * Real.log w₁ + 2 * c₂ := by
    rcases eq_or_ne k 0 with rfl | hk0
    · have hle : ∑ p ∈ brunLadderStep B z 0, β p * Real.log (p : ℝ) ≤
          sievePrimeLogSum B β w₁ z := by
        rw [sievePrimeLogSum_eq_sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Finset.mem_filter.mpr
          ⟨(mem_brunLadderStep_iff.mp hp).1, (mem_brunLadderStep_iff.mp hp).2.1⟩) fun p hp _ ↦
          mul_nonneg (hA0.nonneg_of_mem_siftingPrimes (Finset.mem_filter.mp hp).1)
            (Real.log_natCast_nonneg p)
      have hzw1 : Real.log (z / w₁) = Real.log w₁ := by
        have hw2z : w₂ = z := by simp [w₂]
        rw [Real.log_div hz_pos.ne' (by linarith), ← hw2z, hlogw2]; ring
      have h1 := hA2.sievePrimeLogSum_le hw1_ge2 (hw1_le_w2.trans hw2_le_z)
      rw [hzw1] at h1; linarith [hA2.err_nonneg]
    · have hunion : (siftingPrimes B z).filter (fun p : ℕ ↦ w₁ ≤ (p : ℝ)) =
          brunLadderStep B z k ∪ (siftingPrimes B z).filter (fun p : ℕ ↦ w₂ ≤ (p : ℝ)) := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, mem_brunLadderStep_iff]
        exact ⟨fun ⟨hp, h1⟩ ↦ if h2 : (p : ℝ) < w₂ then Or.inl ⟨hp, h1, Or.inr h2⟩
          else Or.inr ⟨hp, not_lt.mp h2⟩,
          fun h ↦ h.elim (fun ⟨hp, h1, _⟩ ↦ ⟨hp, h1⟩) (fun ⟨hp, h2⟩ ↦ ⟨hp, hw1_le_w2.trans h2⟩)⟩
      have hdiff : ∑ p ∈ brunLadderStep B z k, β p * Real.log (p : ℝ) =
          sievePrimeLogSum B β w₁ z - sievePrimeLogSum B β w₂ z := by
        simp only [sievePrimeLogSum_eq_sum_filter]; rw [hunion, Finset.sum_union
          (Finset.disjoint_left.mpr fun p h1 h2 ↦ not_le.mpr
            (((mem_brunLadderStep_iff.mp h1).2.2).resolve_left hk0) (Finset.mem_filter.mp h2).2)]
        ring
      have h1 := hA2.sievePrimeLogSum_le hw1_ge2 (hw1_le_w2.trans hw2_le_z)
      have h2 := hA2.le_sievePrimeLogSum (hw1_ge2.trans hw1_le_w2) hw2_le_z
      linarith [show t * Real.log (z / w₁) - t * Real.log (z / w₂) = t * Real.log w₁ by
        rw [← mul_sub, Real.log_div hz_pos.ne' (by linarith),
          Real.log_div hz_pos.ne' (by linarith), hlogw2]; ring]
  have hsum_mul : (∑ p ∈ brunLadderStep B z k, β p) * Real.log w₁ ≤
      ∑ p ∈ brunLadderStep B z k, β p * Real.log (p : ℝ) := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith) (mem_brunLadderStep_iff.mp hp).2.1)
      (hA0.nonneg_of_mem_siftingPrimes (mem_brunLadderStep_iff.mp hp).1)
  refine (((le_div_iff₀ hlogw1_pos).mpr (hsum_mul.trans hlog_sum)).trans_eq ?_).trans
    (add_le_add_right (div_le_div_of_nonneg_left (by linarith [hA2.err_nonneg]) hlog2 hlogw1) t)
  rw [add_div, mul_div_cancel_right₀ _ hlogw1_pos.ne', mul_div_assoc]

private lemma sum_brunTheta_brunLadderStep_le {B : Finset ℕ} {β : ℕ → ℝ} {c₁ z t c₂ : ℝ}
    (hA0 : SatisfiesSieveAxiomA0 B β c₁) (hA2 : SatisfiesSieveAxiomA2 B β z t c₂) :
    ∑ k ∈ Finset.range (brunLadderLength z),
      Finset.brunTheta β c₁ (brunLadderStep B z k) (brunBaseOrder t c₁ c₂ + k) ≤ 1 / 8 := by
  set M := t + 2 * c₂ / Real.log 2; set b₀ := brunBaseOrder t c₁ c₂; set N := 2 * ⌈(c₁ + 2) * M⌉₊
  have hexp_N : Real.exp ((c₁ + 2) * M) ≤ (2 : ℝ) ^ N :=
    (Real.exp_le_exp.mpr (by
      simp only [N, Nat.cast_mul, Nat.cast_ofNat]
      linarith [Nat.le_ceil ((c₁ + 2) * M)] : (c₁ + 2) * M ≤ (N : ℝ) * (1 / 2))).trans
      ((Real.exp_natCast_mul N (1 / 2)).trans_le
        (pow_le_pow_left₀ (Real.exp_nonneg _) exp_half_le_two N))
  have hterm : ∀ k ∈ Finset.range (brunLadderLength z),
      Finset.brunTheta β c₁ (brunLadderStep B z k) (b₀ + k) ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ k := by
    intro k hk; set S := brunLadderStep B z k; set n := 2 * (b₀ + k) + 1
    have hBS_nn : 0 ≤ ∑ p ∈ S, β p := Finset.sum_nonneg fun p hp ↦
      hA0.nonneg_of_mem_siftingPrimes (mem_brunLadderStep_iff.mp hp).1
    have hBS_le : ∑ p ∈ S, β p ≤ M := sum_brunLadderStep_le hA0 hA2 (Finset.mem_range.mp hk)
    have hpow_fac : (∑ p ∈ S, β p) ^ n / (n.factorial : ℝ) ≤
        (1 / 2 : ℝ) ^ n * Real.exp (2 * ∑ p ∈ S, β p) := by
      rw [show (∑ p ∈ S, β p) ^ n / (n.factorial : ℝ) =
        (1 / 2 : ℝ) ^ n * ((2 * ∑ p ∈ S, β p) ^ n / (n.factorial : ℝ)) by
          rw [mul_div_assoc', ← mul_pow]; congr 2; ring]
      exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) n)
        (by positivity)
    rw [Finset.brunTheta_apply]
    have hexp_le : Real.exp ((c₁ + 2) * ∑ p ∈ S, β p) ≤ (2 : ℝ) ^ N :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hBS_le (by linarith [hA0.one_lt]))).trans
        hexp_N
    have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (N + 4 + k) := pow_le_pow_of_le_one
      (by norm_num) (by norm_num) (by simp only [n, b₀, brunBaseOrder_apply, N, M]; omega)
    refine (((mul_le_mul_of_nonneg_left hpow_fac (Real.exp_nonneg _)).trans_eq
      (by rw [add_mul, Real.exp_add]; ring)).trans
      (mul_le_mul hexp_le hpow_le (by positivity) (by positivity))).trans_eq ?_
    rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow]; norm_num
  refine (Finset.sum_le_sum hterm).trans ?_
  have ht := Finset.sum_range_sub' (fun k ↦ 2 * (1 / 2 : ℝ) ^ k) (brunLadderLength z)
  simp_rw [show ∀ k, 2 * (1 / 2 : ℝ) ^ k - 2 * (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k from
    fun k ↦ by rw [pow_succ]; ring] at ht; rw [← Finset.mul_sum, ht]
  linarith [show (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ brunLadderLength z by positivity]

/-- Under $2 \le z$, $s_0(t, c_1, c_2) \le s$, and $z^s \le D$, `Nat.brunLadderWeight` is supported
on sieve divisors of $P(B, z)$ up to level $D$. -/
lemma isSupportedOnSieveDivisors_brunLadderWeight (b : Bool) (B : Finset ℕ)
    {t c₁ c₂ z s D : ℝ} (hz2 : 2 ≤ z) (hs : fundamentalLemmaExponent t c₁ c₂ ≤ s) (hD : z ^ s ≤ D) :
    IsSupportedOnSieveDivisors (siftingPrimeProd B z) D (brunLadderWeight b B t c₁ c₂ z) := by
  intro d hd hgt; have hdvd : d ∣ siftingPrimeProd B z := Nat.dvd_of_mem_divisors hd
  rw [brunLadderWeight_apply, brunWeight_apply]; by_contra hne
  have hind_ne := right_ne_zero_of_mul hne
  have hsf : Squarefree d := (squarefree_siftingPrimeProd B z).squarefree_of_dvd hdvd
  have hd_sub : d.primeFactors ⊆ siftingPrimes B z :=
    (Nat.primeFactors_mono hdvd (siftingPrimeProd_pos B z).ne').trans
      (Nat.primeFactors_prod (fun _ hp ↦ prime_of_mem_siftingPrimes hp)).le
  set K := brunLadderLength z; set b₀ := brunBaseOrder t c₁ c₂
  set U := (Finset.range K).biUnion (brunLadderStep B z); set R := siftingPrimes B z \ U
  have hpart_d : d.primeFactors = (d.primeFactors ∩ R) ∪ (d.primeFactors ∩ U) := by
    rw [← Finset.inter_union_distrib_left,
      Finset.sdiff_union_of_subset (biUnion_brunLadderStep_subset B z K),
      Finset.inter_eq_left.mpr hd_sub]
  have hdisj_RU : Disjoint (d.primeFactors ∩ R) (d.primeFactors ∩ U) :=
    (Finset.sdiff_disjoint (s := U) (t := siftingPrimes B z)).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hR_prod : (∏ p ∈ d.primeFactors ∩ R, (p : ℝ)) ≤ z ^ (3 : ℝ) := by
    have hle6 : (∏ p ∈ d.primeFactors ∩ R, (p : ℝ)) ≤ 6 := by
      rw [← Nat.cast_prod]; exact_mod_cast (Finset.prod_le_prod_of_subset_of_one_le
        (Finset.inter_subset_right.trans (siftingPrimes_sdiff_brunLadderStep_subset hz2))
        fun p hp _ ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega).trans_eq
        (by norm_num)
    linarith [(by norm_num : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ)).trans_le
      (Real.rpow_le_rpow zero_le_two hz2 (by norm_num))]
  have hU_eq : d.primeFactors ∩ U =
      (Finset.range K).biUnion (fun k ↦ d.primeFactors ∩ brunLadderStep B z k) := by
    ext p; simp only [U, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun ⟨hp, k, hk, hpk⟩ ↦ ⟨k, hk, hp, hpk⟩, fun ⟨k, hk, hp, hpk⟩ ↦ ⟨hp, k, hk, hpk⟩⟩
  have hpw_step : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ)
      (fun k ↦ d.primeFactors ∩ brunLadderStep B z k) :=
    fun i hi j hj hij ↦ (pairwiseDisjoint_brunLadderStep B z _ hi hj hij).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hstep_prod : ∀ k ∈ Finset.range K,
      (∏ p ∈ d.primeFactors ∩ brunLadderStep B z k, (p : ℝ)) ≤
        z ^ (((2 * b₀ + 1 : ℝ) + 2 * (k : ℝ)) * (2 : ℝ)⁻¹ ^ k) := fun k hk ↦ by
    have hcard : (d.primeFactors ∩ brunLadderStep B z k).card ≤ 2 * (b₀ + k) + 1 :=
      by_contra fun hgt_c ↦ hind_ne (brunInd_eq_zero_of_exists_lt_card
        ⟨k, Finset.mem_range.mp hk, not_le.mp hgt_c⟩)
    refine ((Finset.prod_le_prod₀ (g := fun _ ↦ z ^ ((2 : ℝ)⁻¹ ^ k))
      (fun _ _ ↦ Nat.cast_nonneg _) fun p hp ↦ ?_).trans_eq (Finset.prod_const _)).trans
      ((pow_le_pow_right₀ (Real.one_le_rpow (by linarith) (by positivity)) hcard).trans_eq ?_)
    · rcases (mem_brunLadderStep_iff.mp (Finset.mem_inter.mp hp).2).2.2 with rfl | hlt
      · simp [((mem_siftingPrimes_iff_le (by linarith)).mp
          (mem_brunLadderStep_iff.mp (Finset.mem_inter.mp hp).2).1).2.2]
      · exact hlt.le
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
  have hU_prod : (∏ p ∈ d.primeFactors ∩ U, (p : ℝ)) ≤ z ^ (4 * (b₀ : ℝ) + 6) := by
    rw [hU_eq, Finset.prod_biUnion hpw_step]
    refine ((Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      hstep_prod).trans_eq (c := z ^ ∑ k ∈ Finset.range K,
        ((2 * (b₀ : ℝ) + 1 + 2 * (k : ℝ)) * (2 : ℝ)⁻¹ ^ k)) ?_).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
    · clear hstep_prod hpw_step hU_eq hpart_d hdisj_RU hind_ne hne
      induction K with
      | zero => simp
      | succ m ihm => rw [Finset.prod_range_succ, Finset.sum_range_succ,
          Real.rpow_add (by linarith), ihm]
    · let F : ℕ → ℝ := fun k ↦ (2 * (2 * (b₀ : ℝ) + 1) + 4 * ((k : ℝ) + 1)) * (2 : ℝ)⁻¹ ^ k
      have ht := Finset.sum_range_sub' F K
      simp_rw [show ∀ k, F k - F (k + 1) = ((2 * (b₀ : ℝ) + 1) + 2 * (k : ℝ)) * (2 : ℝ)⁻¹ ^ k
        from fun k ↦ by simp only [F, Nat.cast_add, Nat.cast_one, pow_succ]; ring] at ht
      rw [ht]; linarith [show 0 ≤ F K by positivity,
        show F 0 = 4 * (b₀ : ℝ) + 6 by simp only [F, Nat.cast_zero, pow_zero]; ring]
  have hd_prod : (d : ℝ) =
      (∏ p ∈ d.primeFactors ∩ R, (p : ℝ)) * (∏ p ∈ d.primeFactors ∩ U, (p : ℝ)) := by
    rw [← Finset.prod_union hdisj_RU, ← hpart_d, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree hsf]
  have hd_le_exp : (d : ℝ) ≤ z ^ fundamentalLemmaExponent t c₁ c₂ :=
    (hd_prod ▸ mul_le_mul hR_prod hU_prod (Finset.prod_nonneg fun _ _ ↦ by positivity)
      (by positivity)).trans_eq (by
        rw [← Real.rpow_add (by linarith), fundamentalLemmaExponent_apply]; congr 1; ring)
  linarith [hd_le_exp.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) hs).trans hD)]

private lemma sum_divisors_brunLadderWeight_eq (b : Bool) {B : Finset ℕ} {β : ℕ → ℝ} {c₁ : ℝ}
    {z t c₂ : ℝ} (hB : ∀ q ∈ B, q.Prime) (hA0 : SatisfiesSieveAxiomA0 B β c₁) :
    (∑ d ∈ (siftingPrimeProd B z).divisors, brunLadderWeight b B t c₁ c₂ z d * β d) =
      (∏ p ∈ siftingPrimes B z \ (Finset.range (brunLadderLength z)).biUnion (brunLadderStep B z),
        (1 - β p)) *
      Finset.brunPowersetSum β
        (brunInd (brunLadderStep B z) (fun k ↦ brunBaseOrder t c₁ c₂ + k) b (brunLadderLength z))
        ((Finset.range (brunLadderLength z)).biUnion (brunLadderStep B z)) := by
  set S := brunLadderStep B z; set m := fun k ↦ brunBaseOrder t c₁ c₂ + k
  set K := brunLadderLength z; set U := (Finset.range K).biUnion S; set R := siftingPrimes B z \ U
  have hRU_disj : Disjoint R U := Finset.sdiff_disjoint
  have hRU_union : R ∪ U = siftingPrimes B z :=
    Finset.sdiff_union_of_subset (biUnion_brunLadderStep_subset B z K)
  have h2 : (∑ d ∈ (siftingPrimeProd B z).divisors, brunLadderWeight b B t c₁ c₂ z d * β d) =
      Finset.brunPowersetSum β (brunInd S m b K) (siftingPrimes B z) :=
    sum_divisors_siftingPrimeProd_moebiusSieveWeight_mul hB hA0 (brunInd S m b K) z
  rw [h2, ← hRU_union,
    Finset.brunPowersetSum_split hRU_disj (g₁ := fun _ ↦ 1) (g₂ := brunInd S m b K)
      (fun A₁ h1 A₂ h2 ↦ by
        rw [one_mul, ← brunInd_inter_of_subset S m b K subset_rfl (A₁ ∪ A₂),
          Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (hRU_disj.mono_left h1), Finset.empty_union,
          Finset.inter_eq_left.mpr h2])]
  congr 1; simp only [Finset.brunPowersetSum_def, mul_one]
  exact sum_powerset_neg_one_pow_mul_prod R β

private lemma two_mul_sum_brunLadderStep_le {B : Finset ℕ} {β : ℕ → ℝ} {c₁ z t c₂ : ℝ}
    (hA0 : SatisfiesSieveAxiomA0 B β c₁) (hA2 : SatisfiesSieveAxiomA2 B β z t c₂)
    {k : ℕ} (hk : k < brunLadderLength z) :
    2 * ∑ p ∈ brunLadderStep B z k, β p ≤ ((2 * (brunBaseOrder t c₁ c₂ + k) + 1 : ℕ) : ℝ) := by
  have hB_le := sum_brunLadderStep_le hA0 hA2 hk
  have hM_pos : 0 < t + 2 * c₂ / Real.log 2 := add_pos_of_pos_of_nonneg hA2.dim_pos
    (div_nonneg (by linarith [hA2.err_nonneg]) (Real.log_pos one_lt_two).le)
  have hb0 : t + 2 * c₂ / Real.log 2 ≤ (brunBaseOrder t c₁ c₂ : ℝ) := by
    rw [brunBaseOrder_apply]; push_cast
    nlinarith [hA0.one_lt, Nat.le_ceil ((c₁ + 2) * (t + 2 * c₂ / Real.log 2))]
  push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma brunLadderStep_bounds {B : Finset ℕ} {β : ℕ → ℝ} {c₁ z t c₂ : ℝ}
    (hA0 : SatisfiesSieveAxiomA0 B β c₁) (hA2 : SatisfiesSieveAxiomA2 B β z t c₂) :
    ∀ k < brunLadderLength z,
      (∀ p ∈ brunLadderStep B z k, 0 ≤ β p ∧ β p ≤ 1 - 1 / c₁) ∧
        2 * ∑ p ∈ brunLadderStep B z k, β p ≤ ((2 * (brunBaseOrder t c₁ c₂ + k) + 1 : ℕ) : ℝ) :=
  fun _ hk ↦ ⟨fun _ hp ↦
    ⟨hA0.nonneg_of_mem_siftingPrimes (mem_brunLadderStep_iff.mp hp).1,
      hA0.le_one_sub_one_div_of_mem_siftingPrimes (mem_brunLadderStep_iff.mp hp).1⟩,
    two_mul_sum_brunLadderStep_le hA0 hA2 hk⟩

private lemma prod_sdiff_mul_prod_biUnion_eq_sieveEulerProd (B : Finset ℕ) (β : ℕ → ℝ) (z : ℝ) :
    (∏ p ∈ siftingPrimes B z \ (Finset.range (brunLadderLength z)).biUnion (brunLadderStep B z),
        (1 - β p)) *
      (∏ p ∈ (Finset.range (brunLadderLength z)).biUnion (brunLadderStep B z), (1 - β p)) =
      sieveEulerProd B β z := by
  rw [← Finset.prod_union Finset.sdiff_disjoint,
    Finset.sdiff_union_of_subset (biUnion_brunLadderStep_subset B z (brunLadderLength z)),
    sieveEulerProd_eq_prod]
section FundamentalLemmaBounds
variable {a : ℕ → ℝ} {B : Finset ℕ} {N : ℕ} {β : ℕ → ℝ} {X D z t c₁ c₂ s γ C_B : ℝ}
/-- Upper square-root Brun ladder main-term bound $\sum_{d \mid P(B, z)} \lambda^+(d)\beta(d)
\le 2 V(B, \beta, z)$. -/
theorem sum_divisors_brunLadderWeight_true_le (hB : ∀ q ∈ B, q.Prime)
    (hA0 : SatisfiesSieveAxiomA0 B β c₁) (hA2 : SatisfiesSieveAxiomA2 B β z t c₂) :
    ∑ d ∈ (siftingPrimeProd B z).divisors, brunLadderWeight true B t c₁ c₂ z d * β d ≤
      2 * sieveEulerProd B β z := by
  have hVU_nn := hA0.prod_one_sub_nonneg_of_subset
    (biUnion_brunLadderStep_subset B z (brunLadderLength z))
  have hhi := (brunPowersetSum_brunInd_true_le hA0.one_lt (pairwiseDisjoint_brunLadderStep B z _)
    (brunLadderStep_bounds hA0 hA2) (sum_brunTheta_brunLadderStep_le hA0 hA2)).trans
    (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr (by
      linarith [sum_brunTheta_brunLadderStep_le hA0 hA2])).trans exp_half_le_two) hVU_nn)
  rw [sum_divisors_brunLadderWeight_eq true hB hA0,
    ← prod_sdiff_mul_prod_biUnion_eq_sieveEulerProd B β z]
  exact (mul_le_mul_of_nonneg_left hhi
    (hA0.prod_one_sub_nonneg_of_subset Finset.sdiff_subset)).trans_eq (by ring)

/-- Lower square-root Brun ladder main-term bound $\frac{1}{2} V(B, \beta, z)
\le \sum_{d \mid P(B, z)} \lambda^-(d)\beta(d)$. -/
theorem le_sum_divisors_brunLadderWeight_false (hB : ∀ q ∈ B, q.Prime)
    (hA0 : SatisfiesSieveAxiomA0 B β c₁) (hA2 : SatisfiesSieveAxiomA2 B β z t c₂) :
    (1 / 2) * sieveEulerProd B β z ≤
      ∑ d ∈ (siftingPrimeProd B z).divisors, brunLadderWeight false B t c₁ c₂ z d * β d := by
  have hVU_nn := hA0.prod_one_sub_nonneg_of_subset
    (biUnion_brunLadderStep_subset B z (brunLadderLength z))
  have hθ := sum_brunTheta_brunLadderStep_le hA0 hA2
  have hlo := (mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ _) hVU_nn).trans
    (le_brunPowersetSum_brunInd_false hA0.one_lt (pairwiseDisjoint_brunLadderStep B z _)
      (brunLadderStep_bounds hA0 hA2) hθ)
  rw [sum_divisors_brunLadderWeight_eq false hB hA0,
    ← prod_sdiff_mul_prod_biUnion_eq_sieveEulerProd B β z]
  exact (by ring : (1 / 2 : ℝ) * (_ * _) = _ * ((1 / 2 : ℝ) * _)).trans_le
    (mul_le_mul_of_nonneg_left hlo (hA0.prod_one_sub_nonneg_of_subset Finset.sdiff_subset))

/-- Unconditional Fundamental Lemma upper sifted bound before substituting $(A_1)$. -/
theorem siftedSeqSum_le_two_mul_sieveEulerProd_add_rem (ha : ∀ n ∈ Finset.Icc 1 N, 0 ≤ a n)
    (hX : 0 ≤ X) (hB : ∀ q ∈ B, q.Prime) (hA0 : SatisfiesSieveAxiomA0 B β c₁)
    (hA2 : SatisfiesSieveAxiomA2 B β z t c₂) (hz2 : 2 ≤ z)
    (hs : fundamentalLemmaExponent t c₁ c₂ ≤ s) (hD : z ^ s ≤ D) :
    siftedSeqSum a N (siftingPrimeProd B z) ≤ 2 * X * sieveEulerProd B β z +
      ∑ d ∈ sieveDivisors (siftingPrimeProd B z) D, |progressionRemainder a N β X d| := by
  have hsupp := isSupportedOnSieveDivisors_brunLadderWeight true B hz2 hs hD
  have hsift := siftedSeqSum_le_main_add_rem_of_isUpperMoebius (siftingPrimeProd_pos B z).ne' β X
    ha (by rw [funext (brunLadderWeight_apply true B t c₁ c₂ z)]; exact
      isUpperMoebius_brunWeight_true _ (pairwiseDisjoint_brunLadderStep B z _)) hsupp
  have hmain : X * (∑ d ∈ sieveDivisors (siftingPrimeProd B z) D,
      brunLadderWeight true B t c₁ c₂ z d * β d) ≤ 2 * X * sieveEulerProd B β z := by
    rw [← hsupp.sum_divisors_mul_eq β]
    linarith [mul_le_mul_of_nonneg_left (sum_divisors_brunLadderWeight_true_le hB hA0 hA2) hX]
  linarith [Finset.sum_le_sum (s := sieveDivisors (siftingPrimeProd B z) D) fun d _ ↦
    mul_le_of_le_one_left (abs_nonneg (progressionRemainder a N β X d))
      (abs_brunLadderWeight_le_one true B t c₁ c₂ z d)]

/-- Unconditional Fundamental Lemma lower sifted bound before substituting $(A_1)$. -/
theorem half_mul_sieveEulerProd_sub_rem_le_siftedSeqSum (ha : ∀ n ∈ Finset.Icc 1 N, 0 ≤ a n)
    (hX : 0 ≤ X) (hB : ∀ q ∈ B, q.Prime) (hA0 : SatisfiesSieveAxiomA0 B β c₁)
    (hA2 : SatisfiesSieveAxiomA2 B β z t c₂) (hz2 : 2 ≤ z)
    (hs : fundamentalLemmaExponent t c₁ c₂ ≤ s) (hD : z ^ s ≤ D) :
    (1 / 2) * X * sieveEulerProd B β z -
        ∑ d ∈ sieveDivisors (siftingPrimeProd B z) D, |progressionRemainder a N β X d| ≤
      siftedSeqSum a N (siftingPrimeProd B z) := by
  have hsupp := isSupportedOnSieveDivisors_brunLadderWeight false B hz2 hs hD
  have hsift := main_sub_rem_le_siftedSeqSum_of_isLowerMoebius (siftingPrimeProd_pos B z).ne' β X
    ha (by rw [funext (brunLadderWeight_apply false B t c₁ c₂ z)]; exact
      isLowerMoebius_brunWeight_false _ (pairwiseDisjoint_brunLadderStep B z _)) hsupp
  have hmain : (1 / 2) * X * sieveEulerProd B β z ≤ X * ∑ d ∈ sieveDivisors
      (siftingPrimeProd B z) D, brunLadderWeight false B t c₁ c₂ z d * β d := by
    rw [← hsupp.sum_divisors_mul_eq β]
    linarith [mul_le_mul_of_nonneg_left (le_sum_divisors_brunLadderWeight_false hB hA0 hA2) hX]
  linarith [Finset.sum_le_sum (s := sieveDivisors (siftingPrimeProd B z) D) fun d _ ↦
    mul_le_of_le_one_left (abs_nonneg (progressionRemainder a N β X d))
      (abs_brunLadderWeight_le_one false B t c₁ c₂ z d)]

/-- Unconditional Fundamental Lemma upper bound under $(A_0)$, $(A_1)$, and $(A_2)$. -/
theorem siftedSeqSum_le_of_satisfiesSieveAxioms (ha : ∀ n ∈ Finset.Icc 1 N, 0 ≤ a n)
    (hB : ∀ q ∈ B, q.Prime) (hA0 : SatisfiesSieveAxiomA0 B β c₁)
    (hA1 : SatisfiesSieveAxiomA1 a N β X D (siftingPrimeProd B z) γ C_B)
    (hA2 : SatisfiesSieveAxiomA2 B β z t c₂) (hz2 : 2 ≤ z)
    (hs : fundamentalLemmaExponent t c₁ c₂ ≤ s) (hD : z ^ s ≤ D) :
    siftedSeqSum a N (siftingPrimeProd B z) ≤
      2 * X * sieveEulerProd B β z + C_B * (X / (Real.log X) ^ γ) := by
  linarith [siftedSeqSum_le_two_mul_sieveEulerProd_add_rem ha hA1.mass_nonneg hB hA0 hA2 hz2 hs hD,
    hA1.sum_abs_progressionRemainder_le]

/-- Unconditional Fundamental Lemma lower bound under $(A_0)$, $(A_1)$, and $(A_2)$. -/
theorem le_siftedSeqSum_of_satisfiesSieveAxioms (ha : ∀ n ∈ Finset.Icc 1 N, 0 ≤ a n)
    (hB : ∀ q ∈ B, q.Prime) (hA0 : SatisfiesSieveAxiomA0 B β c₁)
    (hA1 : SatisfiesSieveAxiomA1 a N β X D (siftingPrimeProd B z) γ C_B)
    (hA2 : SatisfiesSieveAxiomA2 B β z t c₂) (hz2 : 2 ≤ z)
    (hs : fundamentalLemmaExponent t c₁ c₂ ≤ s) (hD : z ^ s ≤ D) :
    (1 / 2) * X * sieveEulerProd B β z - C_B * (X / (Real.log X) ^ γ) ≤
      siftedSeqSum a N (siftingPrimeProd B z) := by
  linarith [half_mul_sieveEulerProd_sub_rem_le_siftedSeqSum ha hA1.mass_nonneg hB hA0 hA2 hz2 hs hD,
    hA1.sum_abs_progressionRemainder_le]
end FundamentalLemmaBounds
/-- Joint satisfiability of $(A_0)$, $(A_1)$, and $(A_2)$ in the non-singleton regime $z > 2$. -/
theorem exists_satisfiesSieveAxioms :
    ∃ (a : ℕ → ℝ) (B : Finset ℕ) (N : ℕ) (β : ℕ → ℝ) (X D z t c₁ c₂ s γ C_B : ℝ),
      (∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) ∧ (∀ q ∈ B, q.Prime) ∧ 2 < z ∧ 9 * t < s ∧
      fundamentalLemmaExponent t c₁ c₂ ≤ s ∧ z ^ s ≤ D ∧ SatisfiesSieveAxiomA0 B β c₁ ∧
      SatisfiesSieveAxiomA1 a N β X D (siftingPrimeProd B z) γ C_B ∧
      SatisfiesSieveAxiomA2 B β z t c₂ := by
  set c₂ : ℝ := 21 + ∑ q ∈ (∅ : Finset ℕ), mertensLogWeight q
  set s : ℝ := max 10 (fundamentalLemmaExponent 1 2 c₂); set D : ℝ := (3 : ℝ) ^ s
  set N : ℕ := ⌈D ^ 2⌉₊ + 1; have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hD_ge1 : 1 ≤ D := Real.one_le_rpow (by norm_num) hs_pos.le
  have hDN : D ^ 2 < (N : ℝ) := by
    simp only [N, Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil (D ^ 2)]
  exact ⟨fun _ ↦ 1, ∅, N, fun d ↦ 1 / (d : ℝ), N, D, 3, 1, 2, c₂, s, 1, 2,
    fun _ _ ↦ zero_le_one, by simp, by norm_num,
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), le_max_right _ _, le_rfl,
    satisfiesSieveAxiomA0_inv_cast ∅,
    satisfiesSieveAxiomA1_const_one_inv (siftingPrimeProd_pos ∅ 3).ne' hD_ge1 hDN,
    satisfiesSieveAxiomA2_inv_cast ∅ 3⟩

/-- Geometric Brun exponent ratio $\theta(t, s) := (s + 9 t) / (2 s)$. -/
noncomputable def geometricBrunRatio (t s : ℝ) : ℝ := (s + 9 * t) / (2 * s)

/-- Definitional evaluation of `Nat.geometricBrunRatio`. -/
@[simp, grind =] lemma geometricBrunRatio_apply (t s : ℝ) :
    geometricBrunRatio t s = (s + 9 * t) / (2 * s) := rfl

/-- Strict lower bound $1 / 2 < \theta(t, s)$ whenever $t > 0$ and $s > 0$. -/
lemma one_half_lt_geometricBrunRatio {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    1 / 2 < geometricBrunRatio t s := by
  rw [geometricBrunRatio_apply, div_lt_div_iff₀ zero_lt_two (by positivity)]; linarith

/-- Strict upper bound $\theta(t, s) < 1$ whenever $t > 0$ and $9 t < s$. -/
lemma geometricBrunRatio_lt_one {t s : ℝ} (ht : 0 < t) (hs : 9 * t < s) :
    geometricBrunRatio t s < 1 := by
  have : 0 < s := by linarith
  rw [geometricBrunRatio_apply, div_lt_one (by positivity)]; linarith

/-- Lower sifting cutoff $w(z, t, s) := \max(2, z^{\theta(t, s)})$ for the geometric Brun
interval. -/
noncomputable def geometricBrunCutoff (z t s : ℝ) : ℝ := max 2 (z ^ geometricBrunRatio t s)

/-- Definitional evaluation of `Nat.geometricBrunCutoff`. -/
@[simp, grind =] lemma geometricBrunCutoff_apply (z t s : ℝ) :
    geometricBrunCutoff z t s = max 2 (z ^ geometricBrunRatio t s) := rfl

/-- Upper bound $w(z, t, s) \le z$ whenever $z \ge 2$, $t > 0$, and $9 t < s$. -/
lemma geometricBrunCutoff_le {z t s : ℝ} (hz : 2 ≤ z) (ht : 0 < t) (hs : 9 * t < s) :
    geometricBrunCutoff z t s ≤ z := by
  rw [geometricBrunCutoff_apply, max_le_iff]
  exact ⟨hz, (Real.rpow_le_rpow_of_exponent_le (by linarith)
    (geometricBrunRatio_lt_one ht hs).le).trans (Real.rpow_one z).le⟩

/-- Ratio bound $z / w(z, t, s) \le w(z, t, s)$ whenever $z \ge 2$, $t > 0$, and $9 t < s$. -/
lemma div_geometricBrunCutoff_le {z t s : ℝ} (hz : 2 ≤ z) (ht : 0 < t) (hs : 9 * t < s) :
    z / geometricBrunCutoff z t s ≤ geometricBrunCutoff z t s := by
  have hs_pos : 0 < s := by linarith
  have hw_pos : 0 < geometricBrunCutoff z t s := zero_lt_two.trans_le (le_max_left 2 _)
  rw [div_le_iff₀ hw_pos]
  have hsqrt : z ^ (1 / 2 : ℝ) ≤ geometricBrunCutoff z t s :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (one_half_lt_geometricBrunRatio ht hs_pos).le).trans (le_max_right 2 _)
  have hmul : z ^ (1 / 2 : ℝ) * z ^ (1 / 2 : ℝ) = z := by
    rw [← Real.rpow_add (by linarith : 0 < z)]; norm_num
  nlinarith [Real.rpow_pos_of_pos (by linarith : 0 < z) (1 / 2 : ℝ)]

/-- High sifting prime finset $\mathcal{P}_{\mathrm{geom}}(B, z, t, s)$ in $[w(z, t, s), z]$. -/
noncomputable def geometricSiftingPrimes (B : Finset ℕ) (z t s : ℝ) : Finset ℕ :=
  (siftingPrimes B z).filter (fun p : ℕ ↦ geometricBrunCutoff z t s ≤ (p : ℝ))

/-- Definitional formula for `Nat.geometricSiftingPrimes`. -/
lemma geometricSiftingPrimes_def (B : Finset ℕ) (z t s : ℝ) :
    geometricSiftingPrimes B z t s =
      (siftingPrimes B z).filter (fun p : ℕ ↦ geometricBrunCutoff z t s ≤ (p : ℝ)) := rfl

/-- Membership characterization for `Nat.geometricSiftingPrimes`. -/
@[simp, grind =] lemma mem_geometricSiftingPrimes_iff {B : Finset ℕ} {z t s : ℝ} {p : ℕ} :
    p ∈ geometricSiftingPrimes B z t s ↔
      p ∈ siftingPrimes B z ∧ geometricBrunCutoff z t s ≤ (p : ℝ) := Finset.mem_filter

/-- Uniform prime-density bound $\sum_{p \in \mathcal{P}_{\mathrm{geom}}} \beta(p)
\le t + c_2 / \log 2$ for $z \ge 2$ and $9 t < s$. -/
theorem sum_geometricSiftingPrimes_le {B : Finset ℕ} {β : ℕ → ℝ} {c₁ z t c₂ s : ℝ}
    (hA0 : SatisfiesSieveAxiomA0 B β c₁) (hA2 : SatisfiesSieveAxiomA2 B β z t c₂)
    (hz2 : 2 ≤ z) (hs : 9 * t < s) :
    ∑ p ∈ geometricSiftingPrimes B z t s, β p ≤ t + c₂ / Real.log 2 := by
  set w := geometricBrunCutoff z t s; have hw2 : 2 ≤ w := le_max_left 2 _
  have hwz : w ≤ z := geometricBrunCutoff_le hz2 hA2.dim_pos hs
  have hw_pos : 0 < w := zero_lt_two.trans_le hw2
  have hlogw_pos : 0 < Real.log w := Real.log_pos (one_lt_two.trans_le hw2)
  have hterm : (∑ p ∈ geometricSiftingPrimes B z t s, β p) * Real.log w ≤
      sievePrimeLogSum B β w z := by
    rw [Finset.sum_mul, sievePrimeLogSum_eq_sum_filter]
    exact Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
      (Real.log_le_log hw_pos (Finset.mem_filter.mp hp).2)
      (hA0.nonneg_of_mem_siftingPrimes (Finset.mem_filter.mp hp).1)
  have hlog_zw : Real.log (z / w) ≤ Real.log w := Real.log_le_log
    (_root_.div_pos (hw_pos.trans_le hwz) hw_pos) (div_geometricBrunCutoff_le hz2 hA2.dim_pos hs)
  have hsum_le : sievePrimeLogSum B β w z ≤ t * Real.log w + c₂ := by
    nlinarith [hA2.sievePrimeLogSum_le hw2 hwz, hA2.dim_pos]
  refine (((le_div_iff₀ hlogw_pos).mpr (hterm.trans hsum_le)).trans_eq
    (by rw [add_div, mul_div_cancel_right₀ t hlogw_pos.ne'])).trans
    (add_le_add_right (div_le_div_of_nonneg_left hA2.err_nonneg (Real.log_pos one_lt_two)
      (Real.log_le_log zero_lt_two hw2)) t)

private lemma mem_sdiff_geometricSiftingPrimes_iff_lt {B : Finset ℕ} {z t s : ℝ} {p : ℕ} :
    p ∈ siftingPrimes B z \ geometricSiftingPrimes B z t s ↔
      p ∈ siftingPrimes B z ∧ (p : ℝ) < z ^ geometricBrunRatio t s := by
  rw [Finset.mem_sdiff, mem_geometricSiftingPrimes_iff, not_and, geometricBrunCutoff_apply]
  refine and_congr_right fun hp_mem ↦ ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem_siftingPrimes hp_mem).two_le
  exact ⟨fun hnot ↦ lt_of_not_ge fun hge ↦ hnot hp_mem (max_le hp2 hge),
    fun hlt _ hge ↦ not_lt_of_ge ((le_max_right 2 _).trans hge) hlt⟩

/-- Low-prime exponent characterization $p \notin \mathcal{P}_{\mathrm{geom}}
\iff p^{2s} < z^{s + 9t}$ for $z > 0$ and $s > 0$. -/
theorem mem_sdiff_geometricSiftingPrimes_iff {B : Finset ℕ} {z t s : ℝ} {p : ℕ}
    (hz : 0 < z) (hs : 0 < s) :
    p ∈ siftingPrimes B z \ geometricSiftingPrimes B z t s ↔
      p ∈ siftingPrimes B z ∧ (p : ℝ) ^ (2 * s) < z ^ (s + 9 * t) := by
  rw [mem_sdiff_geometricSiftingPrimes_iff_lt]
  refine and_congr_right fun hp_mem ↦ ?_
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (prime_of_mem_siftingPrimes hp_mem).pos
  have h2s_pos : 0 < 2 * s := by positivity
  have hpow_eq : (z ^ geometricBrunRatio t s) ^ (2 * s) = z ^ (s + 9 * t) := by
    rw [← Real.rpow_mul hz.le, geometricBrunRatio_apply, div_mul_cancel₀ _ h2s_pos.ne']
  rw [← hpow_eq, Real.rpow_lt_rpow_iff hp_pos.le (Real.rpow_nonneg hz.le _) h2s_pos]

/-- Divisor support of `Nat.filteredTruncatedMoebiusWeight` on $\mathcal{D}(P(B, z), D)$ when
$z \ge 1$ and $P(B, z^{\theta(t, s)})\,z^\ell \le D$. -/
theorem isSupportedOnSieveDivisors_filteredTruncatedMoebiusWeight (B : Finset ℕ) {z t s D : ℝ}
    (ℓ : ℕ) (hz : 1 ≤ z)
    (hpow : (siftingPrimeProd B (z ^ geometricBrunRatio t s) : ℝ) * z ^ ℓ ≤ D) :
    IsSupportedOnSieveDivisors (siftingPrimeProd B z) D
      (filteredTruncatedMoebiusWeight (geometricSiftingPrimes B z t s) ℓ) := by
  rw [isSupportedOnSieveDivisors_iff]; intro d hd hlt; by_cases hsf : Squarefree d
  · rw [filteredTruncatedMoebiusWeight_apply, ite_eq_right_iff]; intro hcard
    set S := geometricSiftingPrimes B z t s
    have hd_eq : d = (∏ p ∈ d.primeFactors \ S, p) * (∏ p ∈ d.primeFactors ∩ S, p) := by
      have hprod := Finset.prod_sdiff
        (Finset.inter_subset_left : d.primeFactors ∩ S ⊆ d.primeFactors) (f := id)
      rw [Finset.sdiff_inter_self_left] at hprod
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
      exact hprod.symm
    have hd1_le :
        ∏ p ∈ d.primeFactors \ S, p ≤ siftingPrimeProd B (z ^ geometricBrunRatio t s) :=
      Nat.le_of_dvd (siftingPrimeProd_pos B _) <| by
        rw [siftingPrimeProd_def]
        refine Finset.prod_dvd_prod_of_subset (d.primeFactors \ S)
          (siftingPrimes B (z ^ geometricBrunRatio t s)) id fun p hp ↦ ?_
        rcases Finset.mem_sdiff.mp hp with ⟨hp_fac, hp_not⟩
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_fac
        have hp_mem : p ∈ siftingPrimes B z := (dvd_siftingPrimeProd_iff_of_prime hp_prime).mp
          ((Nat.dvd_of_mem_primeFactors hp_fac).trans (Nat.dvd_of_mem_divisors hd))
        have hlt_p : (p : ℝ) < z ^ geometricBrunRatio t s :=
          (mem_sdiff_geometricSiftingPrimes_iff_lt.mp (Finset.mem_sdiff.mpr ⟨hp_mem, hp_not⟩)).2
        exact (mem_siftingPrimes_iff_le (Real.rpow_nonneg (zero_le_one.trans hz) _)).mpr
          ⟨hp_prime, notMem_of_mem_siftingPrimes hp_mem, hlt_p.le⟩
    have hd2_real : ((∏ p ∈ d.primeFactors ∩ S, p : ℕ) : ℝ) ≤ z ^ ℓ :=
      ((show ((∏ p ∈ d.primeFactors ∩ S, p : ℕ) : ℝ) ≤ (⌊z⌋₊ : ℝ) ^ (d.primeFactors ∩ S).card by
          exact_mod_cast Finset.prod_le_pow_card (d.primeFactors ∩ S) id ⌊z⌋₊ fun p hp ↦
            le_floor_of_mem_siftingPrimes
              (mem_geometricSiftingPrimes_iff.mp (Finset.mem_inter.mp hp).2).1).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg ⌊z⌋₊) (Nat.floor_le (zero_le_one.trans hz)) _)).trans
        (pow_le_pow_right₀ hz hcard)
    have hd_cast : (d : ℝ) = ((∏ p ∈ d.primeFactors \ S, p : ℕ) : ℝ) *
        ((∏ p ∈ d.primeFactors ∩ S, p : ℕ) : ℝ) := by exact_mod_cast hd_eq
    linarith [(hd_cast ▸ mul_le_mul (by exact_mod_cast hd1_le) hd2_real (by positivity)
      (by positivity)).trans hpow]
  · rw [filteredTruncatedMoebiusWeight_apply, moebiusSieveWeight_of_not_squarefree hsf, ite_self]
end Nat
