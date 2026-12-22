module

public import PaperLib.NumberTheory.Sieve.LinearFormSieve
public import Mathlib.NumberTheory.AlmostPrime

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Squarefree Semiprimes, Exact Quotients, and Admissible Linear-Form Tuples

Standard Lean axioms arithmetic and algebraic foundations for squarefree semiprimes $E_2(C)$ with
lower bounds
on their prime factors, exact integer quotients $(m / r) \in E_2(C)$ guarded against truncated
natural division, and admissible tuples of integer linear forms $L_i(n) = a_i n + b_i$.

## Main declarations

- `Nat.e2Set`, `Nat.mem_e2Set_iff_isSemiprime_and_squarefree`, `Nat.card_divisors_of_mem_e2Set`,
  `Nat.coprime_of_mem_e2Set`, `Nat.coprime_of_mem_e2Set_sup_primeFactors`: squarefree semiprimes
  $E_2(C)$ with prime factors $> C$, bridge to `Nat.IsSemiprime` and `Squarefree`, divisor count
  $\tau(m) = 4$, and coprimality criteria.
- `Nat.IsExactE2Quotient`, `Nat.isExactE2Quotient_iff_exists`,
  `Nat.isExactE2Quotient_iff_rat_div_mem`: exact $E_2(C)$-quotients $r \mid m \land m / r \in
  E_2(C)$ and equivalence with rational division in $\mathbb{Q}$.
- `Int.IsAdmissibleLinearFormTuple`, `Int.linearFormDiscriminant_ne_zero_iff`,
  `Int.linearFormSolutionCount_lt_of_exists_not_dvd`, `Int.linearFormSolutionCount_lt_of_prime_gt`,
  `Int.linearFormDiscriminant_add_mul`, `Int.linearFormSolutionCount_add_mul`,
  `Int.isAdmissibleLinearFormTuple_add_mul_iff`: admissible integer linear-form tuples, local
  non-divisibility and degree-$g$ criteria, subtuple monotonicity, and integer-shift invariance.

## References

* Sean Eberhard, *Ratios of consecutive values of the divisor function*, arXiv:2505.00727 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ArithmeticFunction.Omega

namespace Nat

/-! ### Squarefree semiprimes $E_2(C)$ -/

/-- The set $E_2(C)$ of squarefree semiprimes $m = p_1 p_2$ whose two distinct prime factors both
exceed $C$. -/
def e2Set (C : ℕ) : Set ℕ :=
  {m : ℕ | ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ C < p₁ ∧ C < p₂ ∧ m = p₁ * p₂}

/-- Definitional unfolding of `Nat.e2Set`. -/
lemma e2Set_def (C : ℕ) :
    e2Set C =
      {m : ℕ | ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ C < p₁ ∧ C < p₂ ∧ m = p₁ * p₂} := rfl

@[simp, grind =]
lemma mem_e2Set_iff {C m : ℕ} :
    m ∈ e2Set C ↔ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ C < p₁ ∧ C < p₂ ∧ m = p₁ * p₂ :=
  Iff.rfl

/-- Ordered prime-factor characterization $m = p_1 p_2$ with $C < p_1 < p_2$ for `Nat.e2Set`. -/
theorem mem_e2Set_iff_lt {C m : ℕ} :
    m ∈ e2Set C ↔ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ C < p₁ ∧ m = p₁ * p₂ := by
  rw [mem_e2Set_iff]
  refine ⟨?_, fun ⟨p₁, p₂, hp₁, hp₂, hlt, hC₁, hm⟩ ↦
    ⟨p₁, p₂, hp₁, hp₂, hlt.ne, hC₁, hC₁.trans hlt, hm⟩⟩
  rintro ⟨p₁, p₂, hp₁, hp₂, hne, hC₁, hC₂, rfl⟩
  rcases hne.lt_or_gt with hlt | hgt
  · exact ⟨p₁, p₂, hp₁, hp₂, hlt, hC₁, rfl⟩
  · exact ⟨p₂, p₁, hp₂, hp₁, hgt, hC₂, mul_comm p₁ p₂⟩

/-- The product of two distinct primes exceeding $C$ belongs to `Nat.e2Set C`. -/
theorem Prime.mul_mem_e2Set {p₁ p₂ C : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (hC₁ : C < p₁) (hC₂ : C < p₂) : p₁ * p₂ ∈ e2Set C :=
  ⟨p₁, p₂, hp₁, hp₂, hne, hC₁, hC₂, rfl⟩

/-- Antitonicity $E_2(C_2) \subseteq E_2(C_1)$ for $C_1 \le C_2$. -/
theorem e2Set_anti {C₁ C₂ : ℕ} (h : C₁ ≤ C₂) : e2Set C₂ ⊆ e2Set C₁ := by
  rintro m ⟨p₁, p₂, hp₁, hp₂, hne, hC₁, hC₂, rfl⟩
  exact ⟨p₁, p₂, hp₁, hp₂, hne, h.trans_lt hC₁, h.trans_lt hC₂, rfl⟩

/-- Every element of `Nat.e2Set C` is at least $6$. -/
theorem six_le_of_mem_e2Set {C m : ℕ} (hm : m ∈ e2Set C) : 6 ≤ m := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hlt, -, rfl⟩ := mem_e2Set_iff_lt.mp hm
  have hp₁2 : 2 ≤ p₁ := hp₁.two_le
  have hp₂3 : 3 ≤ p₂ := by omega
  nlinarith

/-- Every element of `Nat.e2Set C` is strictly positive. -/
theorem pos_of_mem_e2Set {C m : ℕ} (hm : m ∈ e2Set C) : 0 < m :=
  lt_of_lt_of_le (by decide : 0 < 6) (six_le_of_mem_e2Set hm)

@[simp high]
lemma not_zero_mem_e2Set (C : ℕ) : 0 ∉ e2Set C :=
  fun h ↦ (pos_of_mem_e2Set h).ne' rfl

@[simp high]
lemma not_one_mem_e2Set (C : ℕ) : 1 ∉ e2Set C :=
  fun h ↦ by have := six_le_of_mem_e2Set h; omega

/-- Every element of `Nat.e2Set C` with $C \ge 2$ is odd. -/
theorem odd_of_mem_e2Set_of_two_le {C m : ℕ} (hC : 2 ≤ C) (hm : m ∈ e2Set C) : Odd m := by
  obtain ⟨p₁, p₂, hp₁, hp₂, -, hC₁, hC₂, rfl⟩ := hm
  have h1 : p₁ ≠ 2 := by omega
  have h2 : p₂ ≠ 2 := by omega
  exact (hp₁.odd_of_ne_two h1).mul (hp₂.odd_of_ne_two h2)

/-- Characterization of `Nat.e2Set C` via `Nat.IsSemiprime`, `Squarefree`, and prime factors
exceeding $C$. -/
theorem mem_e2Set_iff_isSemiprime_and_squarefree {C m : ℕ} :
    m ∈ e2Set C ↔ m.IsSemiprime ∧ Squarefree m ∧ ∀ p ∈ m.primeFactors, C < p := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p₁, p₂, hp₁, hp₂, hne, hC₁, hC₂, rfl⟩
    refine ⟨hp₁.mul_isAlmostPrime_two hp₂,
      Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hp₁ hp₂).mpr hne,
        hp₁.squarefree, hp₂.squarefree⟩, ?_⟩
    intro p hp
    obtain ⟨hp_prime, hp_dvd, -⟩ := Nat.mem_primeFactors.mp hp
    rcases hp_prime.dvd_mul.mp hp_dvd with hd₁ | hd₂
    · exact ((Nat.prime_dvd_prime_iff_eq hp_prime hp₁).mp hd₁) ▸ hC₁
    · exact ((Nat.prime_dvd_prime_iff_eq hp_prime hp₂).mp hd₂) ▸ hC₂
  · rintro ⟨⟨hm0, hΩ⟩, hsq, hC⟩
    rw [ArithmeticFunction.cardFactors_apply] at hΩ
    obtain ⟨p₁, p₂, hlist⟩ := List.length_eq_two.mp hΩ
    have hprod : p₁ * p₂ = m := by
      have hp := Nat.prod_primeFactorsList hm0
      rw [hlist, List.prod_cons, List.prod_cons, List.prod_nil, mul_one] at hp
      exact hp
    have hp₁ : p₁.Prime :=
      Nat.prime_of_mem_primeFactorsList (hlist ▸ List.mem_cons_self)
    have hp₂ : p₂.Prime :=
      Nat.prime_of_mem_primeFactorsList (hlist ▸ List.mem_cons_of_mem p₁ List.mem_cons_self)
    have hne : p₁ ≠ p₂ := fun heq ↦ by
      subst heq
      exact hp₁.not_isUnit (hsq p₁ ⟨1, by omega⟩)
    have hm₁ : p₁ ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp₁, ⟨p₂, hprod.symm⟩, hm0⟩
    have hm₂ : p₂ ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp₂, ⟨p₁, by rw [← hprod, mul_comm]⟩, hm0⟩
    exact ⟨p₁, p₂, hp₁, hp₂, hne, hC p₁ hm₁, hC p₂ hm₂, hprod.symm⟩

/-- Every element of `Nat.e2Set C` has exactly $4$ positive divisors. -/
theorem card_divisors_of_mem_e2Set {C m : ℕ} (hm : m ∈ e2Set C) : m.divisors.card = 4 := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hne, -, -, rfl⟩ := hm
  rw [((Nat.coprime_primes hp₁ hp₂).mpr hne).card_divisors_mul, hp₁.divisors, hp₂.divisors,
    Finset.card_pair hp₁.ne_one.symm, Finset.card_pair hp₂.ne_one.symm]

/-- No prime $p \le C$ divides an element of `Nat.e2Set C`. -/
theorem not_dvd_of_mem_e2Set_of_le {C m p : ℕ} (hm : m ∈ e2Set C) (hp : p.Prime) (hle : p ≤ C) :
    ¬ p ∣ m := by
  intro hdvd
  have hmem : p ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hdvd, (pos_of_mem_e2Set hm).ne'⟩
  have hgt := (mem_e2Set_iff_isSemiprime_and_squarefree.mp hm).2.2 p hmem
  omega

/-- Every $m \in E_2(C)$ is coprime to any nonzero $k$ whose prime factors do not exceed $C$. -/
theorem coprime_of_mem_e2Set {C m k : ℕ} (hm : m ∈ e2Set C) (hk : k ≠ 0)
    (hfac : ∀ p ∈ k.primeFactors, p ≤ C) : m.Coprime k := by
  refine Nat.coprime_of_dvd' fun p hp hpm hpk ↦ ?_
  have hp_mem : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpk, hk⟩
  exact (not_dvd_of_mem_e2Set_of_le hm hp (hfac p hp_mem) hpm).elim

/-- Every $m \in E_2(C)$ is coprime to any integer $k$ satisfying $0 < k \le C$. -/
theorem coprime_of_mem_e2Set_of_le {C m k : ℕ} (hm : m ∈ e2Set C) (hk0 : 0 < k) (hkC : k ≤ C) :
    m.Coprime k :=
  coprime_of_mem_e2Set hm hk0.ne' fun _ hp ↦ (Nat.le_of_mem_primeFactors hp).trans hkC

/-- Every $m \in E_2(\sup_{p \mid k} p)$ is coprime to $k$ when $k \ne 0$. -/
theorem coprime_of_mem_e2Set_sup_primeFactors {m k : ℕ}
    (hm : m ∈ e2Set (k.primeFactors.sup id)) (hk : k ≠ 0) : m.Coprime k :=
  coprime_of_mem_e2Set hm hk fun _ hp ↦ Finset.le_sup (f := id) hp

/-- Symmetric form of `Nat.coprime_of_mem_e2Set_sup_primeFactors`. -/
theorem coprime_right_of_mem_e2Set_sup_primeFactors {m k : ℕ}
    (hm : m ∈ e2Set (k.primeFactors.sup id)) (hk : k ≠ 0) : k.Coprime m :=
  (coprime_of_mem_e2Set_sup_primeFactors hm hk).symm

/-! ### Exact $E_2(C)$-quotients -/

/-- Exact $E_2(C)$-quotient predicate requiring $r \mid m$ and $m / r \in E_2(C)$ (guarding
truncated natural division). -/
def IsExactE2Quotient (r m C : ℕ) : Prop :=
  r ∣ m ∧ m / r ∈ e2Set C

/-- Definitional unfolding of `Nat.IsExactE2Quotient`. -/
lemma isExactE2Quotient_def (r m C : ℕ) :
    IsExactE2Quotient r m C ↔ r ∣ m ∧ m / r ∈ e2Set C := Iff.rfl

@[simp, grind =]
lemma isExactE2Quotient_one_left {m C : ℕ} :
    IsExactE2Quotient 1 m C ↔ m ∈ e2Set C := by
  simp [isExactE2Quotient_def]

@[simp]
lemma not_isExactE2Quotient_zero_left {m C : ℕ} : ¬ IsExactE2Quotient 0 m C := by
  rintro ⟨_, h⟩
  rw [Nat.div_zero] at h
  exact not_zero_mem_e2Set C h

@[simp]
lemma not_isExactE2Quotient_zero_right {r C : ℕ} : ¬ IsExactE2Quotient r 0 C := by
  rintro ⟨_, h⟩
  rw [Nat.zero_div] at h
  exact not_zero_mem_e2Set C h

/-- Multiplicative witness characterization of `Nat.IsExactE2Quotient`. -/
theorem isExactE2Quotient_iff_exists {r m C : ℕ} :
    IsExactE2Quotient r m C ↔ r ≠ 0 ∧ ∃ q ∈ e2Set C, m = r * q := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hr : r ≠ 0 := fun hr0 ↦ not_isExactE2Quotient_zero_left (hr0 ▸ h)
    exact ⟨hr, m / r, h.2, (Nat.mul_div_cancel' h.1).symm⟩
  · rintro ⟨hr, q, hq, rfl⟩
    exact ⟨⟨q, rfl⟩, by rwa [Nat.mul_div_right q (Nat.pos_of_ne_zero hr)]⟩

/-- Antitonicity of `Nat.IsExactE2Quotient` in the prime-factor threshold $C$. -/
theorem IsExactE2Quotient.anti {r m C₁ C₂ : ℕ} (h : C₁ ≤ C₂) (hm : IsExactE2Quotient r m C₂) :
    IsExactE2Quotient r m C₁ :=
  ⟨hm.1, e2Set_anti h hm.2⟩

/-- Equivalence between `Nat.IsExactE2Quotient r m C` (for $r \ne 0$) and membership of the
rational quotient $(m : \mathbb{Q}) / (r : \mathbb{Q})$ in the cast image of `Nat.e2Set C`. -/
theorem isExactE2Quotient_iff_rat_div_mem {r m C : ℕ} (hr : r ≠ 0) :
    IsExactE2Quotient r m C ↔ ((m : ℚ) / (r : ℚ)) ∈ ((↑) : ℕ → ℚ) '' e2Set C := by
  rw [isExactE2Quotient_iff_exists]
  have hrq : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  refine ⟨fun ⟨_, q, hq, hm⟩ ↦ ⟨q, hq, ?_⟩, fun ⟨q, hq, hdiv⟩ ↦ ⟨hr, q, hq, ?_⟩⟩
  · subst hm
    rw [Nat.cast_mul, mul_div_cancel_left₀ _ hrq]
  · have hmul : (m : ℚ) = (r : ℚ) * (q : ℚ) := by
      rw [hdiv, mul_div_cancel₀ _ hrq]
    exact_mod_cast hmul

end Nat

namespace Int

/-! ### Admissible integer linear-form tuples -/

/-- A $g$-tuple of integer linear forms $L_i(n) = a_i n + b_i$ is *admissible* if for every prime
$p$, the number of congruence roots $\rho_{a,b}(p)$ modulo $p$ is strictly less than $p$. -/
def IsAdmissibleLinearFormTuple (g : ℕ) (a b : Fin g → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → linearFormSolutionCount g a b p < p

/-- Definitional unfolding of `Int.IsAdmissibleLinearFormTuple`. -/
lemma isAdmissibleLinearFormTuple_def (g : ℕ) (a b : Fin g → ℤ) :
    IsAdmissibleLinearFormTuple g a b ↔ ∀ p : ℕ, p.Prime → linearFormSolutionCount g a b p < p :=
  Iff.rfl

/-- Alias characterization for `Int.IsAdmissibleLinearFormTuple`. -/
lemma isAdmissibleLinearFormTuple_iff {g : ℕ} {a b : Fin g → ℤ} :
    IsAdmissibleLinearFormTuple g a b ↔ ∀ p : ℕ, p.Prime → linearFormSolutionCount g a b p < p :=
  Iff.rfl

/-- Nonvanishing criterion for `Int.linearFormDiscriminant`. -/
theorem linearFormDiscriminant_ne_zero_iff {g : ℕ} {a b : Fin g → ℤ} :
    linearFormDiscriminant g a b ≠ 0 ↔
      (∀ i : Fin g, a i ≠ 0) ∧ ∀ i j : Fin g, i < j → a i * b j - a j * b i ≠ 0 := by
  rw [linearFormDiscriminant_def, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.prod_ne_zero_iff]
  refine ⟨fun ⟨ha, hp⟩ ↦ ⟨fun i ↦ ha i (Finset.mem_univ i),
    fun i j hij ↦ hp ⟨(i, j), hij⟩ (Finset.mem_univ _)⟩,
    fun ⟨ha, hp⟩ ↦ ⟨fun i _ ↦ ha i, fun p _ ↦ hp p.val.1 p.val.2 p.property⟩⟩

/-- The congruence solution count $\rho_{a,b}(m)$ is strictly less than $m$ if and only if some
$n \in [0, m)$ avoids divisibility of $\prod_i (a_i n + b_i)$ by $m$. -/
theorem linearFormSolutionCount_lt_iff_exists_not_dvd {g : ℕ} {a b : Fin g → ℤ} {m : ℕ} :
    linearFormSolutionCount g a b m < m ↔
      ∃ n < m, ¬ (m : ℤ) ∣ ∏ i : Fin g, (a i * ↑n + b i) := by
  rw [linearFormSolutionCount_def]
  let S := (Finset.range m).filter fun n : ℕ ↦ (∏ i : Fin g, (a i * ↑n + b i)) % ↑m = 0
  change S.card < m ↔ _
  refine ⟨fun hlt ↦ ?_, fun ⟨n, hn, hndvd⟩ ↦ ?_⟩
  · have hne : S ≠ Finset.range m := fun heq ↦ by
      rw [heq, Finset.card_range] at hlt
      exact lt_irrefl m hlt
    have hnot : ¬ Finset.range m ⊆ S := fun hsub ↦
      hne (Finset.Subset.antisymm (Finset.filter_subset _ _) hsub)
    obtain ⟨n, hn_mem, hn_not⟩ := Finset.not_subset.mp hnot
    rw [Finset.mem_filter, not_and] at hn_not
    exact ⟨n, Finset.mem_range.mp hn_mem,
      fun hdvd ↦ hn_not hn_mem (Int.emod_eq_zero_of_dvd hdvd)⟩
  · refine (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩).trans_eq
      (Finset.card_range m)
    have hmem := hsub (Finset.mem_range.mpr hn)
    rw [Finset.mem_filter] at hmem
    exact hndvd (Int.dvd_of_emod_eq_zero hmem.2)

/-- Witness criterion showing $\rho_{a,b}(m) < m$ from a single residue $n < m$ where $m$ does not
divide $\prod_i (a_i n + b_i)$. -/
theorem linearFormSolutionCount_lt_of_exists_not_dvd {g : ℕ} {a b : Fin g → ℤ} {m n : ℕ}
    (hn : n < m) (hndvd : ¬ (m : ℤ) ∣ ∏ i : Fin g, (a i * ↑n + b i)) :
    linearFormSolutionCount g a b m < m :=
  linearFormSolutionCount_lt_iff_exists_not_dvd.mpr ⟨n, hn, hndvd⟩

/-- Over any prime $p$, if no linear form $a_i x + b_i$ vanishes identically modulo $p$, then the
local solution count satisfies $\rho_{a,b}(p) \le g$. -/
theorem linearFormSolutionCount_le_of_prime {g : ℕ} {a b : Fin g → ℤ} {p : ℕ} (hp : p.Prime)
    (hnondeg : ∀ i : Fin g, ¬ ((p : ℤ) ∣ a i ∧ (p : ℤ) ∣ b i)) :
    linearFormSolutionCount g a b p ≤ g := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [linearFormSolutionCount_eq_card_zmod]
  let Z : Fin g → Finset (ZMod p) := fun i ↦
    Finset.univ.filter fun x : ZMod p ↦ (a i : ZMod p) * x + (b i : ZMod p) = 0
  have hsub : (Finset.univ.filter
      fun x : ZMod p ↦ ∏ i : Fin g, ((a i : ZMod p) * x + (b i : ZMod p)) = 0) ⊆
      Finset.univ.biUnion Z := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hx.2
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hx.1, hi⟩⟩
  have hZ : ∀ i : Fin g, (Z i).card ≤ 1 := fun i ↦ by
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    rw [Finset.mem_filter] at hx hy
    by_cases hai : (a i : ZMod p) = 0
    · rw [hai, zero_mul, zero_add] at hx
      exfalso
      exact hnondeg i ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd (a i) p).mp hai,
        (ZMod.intCast_zmod_eq_zero_iff_dvd (b i) p).mp hx.2⟩
    · have hmul : (a i : ZMod p) * x = (a i : ZMod p) * y := by
        linear_combination hx.2 - hy.2
      exact mul_left_cancel₀ hai hmul
  calc
    (Finset.univ.filter
        fun x : ZMod p ↦ ∏ i : Fin g, ((a i : ZMod p) * x + (b i : ZMod p)) = 0).card
      ≤ (Finset.univ.biUnion Z).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin g, (Z i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin g, 1 := Finset.sum_le_sum fun i _ ↦ hZ i
    _ = g := by simp

/-- Automatic local admissibility $\rho_{a,b}(p) < p$ for primes $p > g$ when no $a_i x + b_i$
vanishes identically modulo $p$. -/
theorem linearFormSolutionCount_lt_of_prime_gt {g : ℕ} {a b : Fin g → ℤ} {p : ℕ} (hp : p.Prime)
    (hpg : g < p) (hnondeg : ∀ i : Fin g, ¬ ((p : ℤ) ∣ a i ∧ (p : ℤ) ∣ b i)) :
    linearFormSolutionCount g a b p < p :=
  (linearFormSolutionCount_le_of_prime hp hnondeg).trans_lt hpg

/-- Subtuple monotonicity of `Int.linearFormSolutionCount` along an injective index map. -/
theorem linearFormSolutionCount_comp_le {g' g : ℕ} (a b : Fin g → ℤ) {f : Fin g' → Fin g}
    (hf : Function.Injective f) (m : ℕ) :
    linearFormSolutionCount g' (a ∘ f) (b ∘ f) m ≤ linearFormSolutionCount g a b m := by
  rw [linearFormSolutionCount_def, linearFormSolutionCount_def]
  refine Finset.card_le_card fun n hn ↦ ?_
  rw [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, ?_⟩
  rw [← Int.dvd_iff_emod_eq_zero] at hn ⊢
  let e : Fin g' ↪ Fin g := ⟨f, hf⟩
  have hprod : (∏ k : Fin g', (a (f k) * ↑n + b (f k))) =
      ∏ i ∈ Finset.univ.map e, (a i * ↑n + b i) :=
    (Finset.prod_map Finset.univ e fun i ↦ a i * ↑n + b i).symm
  exact (hprod ▸ hn.2).trans
    (Finset.prod_dvd_prod_of_subset _ Finset.univ
      (fun i : Fin g ↦ a i * (n : ℤ) + b i) (Finset.subset_univ _))

/-- Any injective subtuple of an admissible linear-form tuple is admissible. -/
theorem IsAdmissibleLinearFormTuple.comp_injective {g' g : ℕ} {a b : Fin g → ℤ}
    (hadm : IsAdmissibleLinearFormTuple g a b) {f : Fin g' → Fin g}
    (hf : Function.Injective f) :
    IsAdmissibleLinearFormTuple g' (a ∘ f) (b ∘ f) :=
  fun p hp ↦ (linearFormSolutionCount_comp_le a b hf p).trans_lt (hadm p hp)

/-- Strict-monotone subtuples preserve nonvanishing of `Int.linearFormDiscriminant`. -/
theorem linearFormDiscriminant_comp_ne_zero {g' g : ℕ} {a b : Fin g → ℤ}
    (hdisc : linearFormDiscriminant g a b ≠ 0) {f : Fin g' → Fin g} (hf : StrictMono f) :
    linearFormDiscriminant g' (a ∘ f) (b ∘ f) ≠ 0 := by
  obtain ⟨ha, hp⟩ := linearFormDiscriminant_ne_zero_iff.mp hdisc
  exact linearFormDiscriminant_ne_zero_iff.mpr ⟨fun k ↦ ha (f k), fun k l hkl ↦ hp _ _ (hf hkl)⟩

/-- Invariance of `Int.linearFormDiscriminant` under integer shifts $b_i \mapsto b_i + a_i k$. -/
@[simp]
theorem linearFormDiscriminant_add_mul (g : ℕ) (a b : Fin g → ℤ) (k : ℤ) :
    linearFormDiscriminant g a (fun i ↦ b i + a i * k) = linearFormDiscriminant g a b := by
  rw [linearFormDiscriminant_def, linearFormDiscriminant_def]
  congr 1
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  ring

/-- Invariance of `Int.linearFormSolutionCount` under integer shifts $b_i \mapsto b_i + a_i k$. -/
@[simp]
theorem linearFormSolutionCount_add_mul (g : ℕ) (a b : Fin g → ℤ) (k : ℤ) (m : ℕ) :
    linearFormSolutionCount g a (fun i ↦ b i + a i * k) m = linearFormSolutionCount g a b m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have : NeZero m := ⟨hm0⟩
  rw [linearFormSolutionCount_eq_card_zmod, linearFormSolutionCount_eq_card_zmod]
  refine Finset.card_bij (fun x _ ↦ x + (k : ZMod m))
    (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ add_right_cancel h) (fun y hy ↦ ⟨y - (k : ZMod m), ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Int.cast_add, Int.cast_mul] at hx ⊢
    convert hx using 1
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Int.cast_add, Int.cast_mul] at hy ⊢
    convert hy using 1
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  · ring

/-- Invariance of `Int.IsAdmissibleLinearFormTuple` under integer shifts
$b_i \mapsto b_i + a_i k$. -/
@[simp]
theorem isAdmissibleLinearFormTuple_add_mul_iff (g : ℕ) (a b : Fin g → ℤ) (k : ℤ) :
    IsAdmissibleLinearFormTuple g a (fun i ↦ b i + a i * k) ↔
      IsAdmissibleLinearFormTuple g a b := by
  simp [isAdmissibleLinearFormTuple_def]

end Int
