module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Divisible
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Data.Nat.Prime.Basic

/-!
# Subrings and Subgroups of $\mathbb{Q}$ Localized at Prime Sets and Prüfer Quotients

This module develops subrings and additive subgroups $\mathbb{Z}[J^{-1}]$ and $\mathbb{Z}[1/p]$ of
$\mathbb{Q}$ localized at sets of prime numbers, proves that $\mathbb{Z}[1/p]$ realizes the ring
localization of $\mathbb{Z}$ away from a prime $p$, establishes extraction of prime reciprocals
$1/p \in A$ for non-integer subgroups $1 \in A \le \mathbb{Q}$, and proves nontriviality,
$p$-torsion, and divisibility (`IsDivisibleBy`) of the Prüfer $p$-group
$\mathbb{Z}/p^\infty = \mathbb{Z}[1/p] / \mathbb{Z}$.

## Main declarations

- `Rat.subringInvPrimes`, `Rat.subringInvPrime`, `Rat.addSubgroupInvPrimes`,
  `Rat.addSubgroupInvPrime`, `Rat.intSubgroupInInvPrimes`: prime-localized subrings and additive
  subgroups $\mathbb{Z}[J^{-1}]$ and $\mathbb{Z}[\{p\}^{-1}]$ of $\mathbb{Q}$, together with the
  embedded integer subgroup $\mathbb{Z} \le \mathbb{Z}[J^{-1}]$.
- `Rat.isLocalization_away_subringInvPrime`, `Rat.instIsLocalizationAwaySubringInvPrime`:
  `IsLocalization.Away` characterization and instance on `Rat.subringInvPrime p` for prime $p$.
- `AddSubgroup.exists_inv_prime_mem_of_one_mem_of_not_le_zmultiples`: extraction of $1/p \in A$ for
  non-integer additive subgroups $1 \in A \le \mathbb{Q}$.
- `Rat.PruferGroup`, `Rat.pruferQuotientMk`, `Rat.PruferGroup.nontrivial`,
  `Rat.PruferGroup.subsingleton_of_not_prime`, `Rat.PruferGroup.exists_pow_smul_eq_zero`,
  `Rat.PruferGroup.divisibleBy_int`, `Rat.PruferGroup.instIsDivisibleByNat`: Prüfer $p$-group
  $\mathbb{Z}/p^\infty$ and its nontriviality, $p$-torsion, and divisibility structure (with
  `IsDivisibleBy (Rat.PruferGroup p) ℤ` inferred via `AddGroup.instIsDivisibleByIntOfNat`).

## References

* A. Mućka, A. Romanowska, *Geometry of dyadic polygons I: the structure of dyadic triangles*,
  arXiv:2510.05467 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Rat

/-- For a set $J \subseteq \mathbb{N}$ of natural numbers, `Rat.subringInvPrimes J` is the subring
$\mathbb{Z}[J^{-1}] \le \mathbb{Q}$ consisting of all rational numbers $q \in \mathbb{Q}$ every
prime divisor of whose reduced denominator belongs to $J$. -/
def subringInvPrimes (J : Set ℕ) : Subring ℚ where
  carrier := {q : ℚ | ∀ p : ℕ, p.Prime → p ∣ q.den → p ∈ J}
  mul_mem' {q₁ q₂} h₁ h₂ p hp hdiv := by
    have hdvd : p ∣ q₁.den * q₂.den := dvd_trans hdiv (Rat.mul_den_dvd q₁ q₂)
    exact (hp.dvd_mul.mp hdvd).elim (h₁ p hp) (h₂ p hp)
  one_mem' p hp hdiv := by rw [Rat.den_one] at hdiv; exact absurd (Nat.dvd_one.mp hdiv) hp.ne_one
  add_mem' {q₁ q₂} h₁ h₂ p hp hdiv := by
    have hdvd : p ∣ q₁.den * q₂.den := dvd_trans hdiv (Rat.add_den_dvd q₁ q₂)
    exact (hp.dvd_mul.mp hdvd).elim (h₁ p hp) (h₂ p hp)
  zero_mem' p hp hdiv := by rw [Rat.zero_den] at hdiv; exact absurd (Nat.dvd_one.mp hdiv) hp.ne_one
  neg_mem' hq p hp hdiv := by rw [Rat.neg_den] at hdiv; exact hq p hp hdiv

/-- Underlying carrier set of `Rat.subringInvPrimes J`. -/
theorem subringInvPrimes_def (J : Set ℕ) :
    (subringInvPrimes J : Set ℚ) = {q : ℚ | ∀ p : ℕ, p.Prime → p ∣ q.den → p ∈ J} :=
  rfl

/-- For $p \in \mathbb{N}$, `Rat.subringInvPrime p` is the prime-singleton localized subring
$\mathbb{Z}[\{p\}^{-1}] \le \mathbb{Q}$, coinciding with $\mathbb{Z}[1/p]$ when $p$ is prime and
with the integer subring when $p$ is not prime. -/
abbrev subringInvPrime (p : ℕ) : Subring ℚ :=
  subringInvPrimes {p}

/-- Membership characterization for `Rat.subringInvPrimes J` in terms of prime divisors of
`q.den`. -/
@[simp, grind =]
theorem mem_subringInvPrimes {J : Set ℕ} {q : ℚ} :
    q ∈ subringInvPrimes J ↔ ∀ p : ℕ, p.Prime → p ∣ q.den → p ∈ J :=
  Iff.rfl

/-- Monotonicity of $J \mapsto \mathbb{Z}[J^{-1}]$ as subrings of $\mathbb{Q}$. -/
theorem subringInvPrimes_mono {J₁ J₂ : Set ℕ} (h : J₁ ⊆ J₂) :
    subringInvPrimes J₁ ≤ subringInvPrimes J₂ :=
  fun _ hq p hp hdiv ↦ h (hq p hp hdiv)

/-- For a set $J \subseteq \mathbb{N}$, `Rat.addSubgroupInvPrimes J` is the additive subgroup
$\mathbb{Z}[J^{-1}] \le \mathbb{Q}$ underlying `Rat.subringInvPrimes J`. -/
def addSubgroupInvPrimes (J : Set ℕ) : AddSubgroup ℚ :=
  (subringInvPrimes J).toAddSubgroup

/-- Definitional formula for `Rat.addSubgroupInvPrimes J` as
`(subringInvPrimes J).toAddSubgroup`. -/
theorem addSubgroupInvPrimes_def (J : Set ℕ) :
    addSubgroupInvPrimes J = (subringInvPrimes J).toAddSubgroup :=
  rfl

/-- For $p \in \mathbb{N}$, `Rat.addSubgroupInvPrime p` is the prime-singleton localized additive
subgroup $\mathbb{Z}[\{p\}^{-1}] \le \mathbb{Q}$. -/
abbrev addSubgroupInvPrime (p : ℕ) : AddSubgroup ℚ :=
  addSubgroupInvPrimes {p}

/-- Membership characterization for `Rat.addSubgroupInvPrimes J` in terms of prime divisors of
`q.den`. -/
@[simp, grind =]
theorem mem_addSubgroupInvPrimes {J : Set ℕ} {q : ℚ} :
    q ∈ addSubgroupInvPrimes J ↔ ∀ p : ℕ, p.Prime → p ∣ q.den → p ∈ J :=
  Iff.rfl

/-- Every integer $n \in \mathbb{Z}$ belongs to $\mathbb{Z}[J^{-1}]$ for any
$J \subseteq \mathbb{N}$. -/
theorem intCast_mem_addSubgroupInvPrimes (J : Set ℕ) (n : ℤ) :
    (n : ℚ) ∈ addSubgroupInvPrimes J :=
  intCast_mem (subringInvPrimes J) n

/-- Monotonicity of $J \mapsto \mathbb{Z}[J^{-1}]$ as additive subgroups of $\mathbb{Q}$. -/
theorem addSubgroupInvPrimes_mono {J₁ J₂ : Set ℕ} (h : J₁ ⊆ J₂) :
    addSubgroupInvPrimes J₁ ≤ addSubgroupInvPrimes J₂ :=
  fun _ hq p hp hdiv ↦ h (hq p hp hdiv)

private lemma zmultiples_one_le_addSubgroupInvPrimes (J : Set ℕ) :
    AddSubgroup.zmultiples (1 : ℚ) ≤ addSubgroupInvPrimes J :=
  AddSubgroup.zmultiples_le.mpr (subringInvPrimes J).one_mem

private lemma mem_zmultiples_one_iff_den_eq_one (q : ℚ) :
    q ∈ AddSubgroup.zmultiples (1 : ℚ) ↔ q.den = 1 := by
  rw [AddSubgroup.mem_zmultiples_iff]
  refine ⟨by rintro ⟨n, rfl⟩; simp, fun hden ↦ ⟨q.num, ?_⟩⟩
  have hq := Rat.num_div_den q
  rw [hden, Nat.cast_one, div_one] at hq
  simpa using hq

/-- When $J = \emptyset$, $\mathbb{Z}[\emptyset^{-1}] \le \mathbb{Q}$ equals the subgroup
$\mathbb{Z} \cdot 1$ of integers in $\mathbb{Q}$. -/
@[simp, grind =]
theorem addSubgroupInvPrimes_empty :
    addSubgroupInvPrimes ∅ = AddSubgroup.zmultiples (1 : ℚ) := by
  refine le_antisymm (fun q hq ↦ ?_) (zmultiples_one_le_addSubgroupInvPrimes ∅)
  rw [mem_zmultiples_one_iff_den_eq_one]
  by_contra hne
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
  exact hq p hp hdvd

/-- When $m \in \mathbb{N}$ is not prime, $\mathbb{Z}[\{m\}^{-1}]$ reduces to
$\mathbb{Z} \cdot 1$. -/
theorem addSubgroupInvPrime_of_not_prime {m : ℕ} (hm : ¬ m.Prime) :
    addSubgroupInvPrime m = AddSubgroup.zmultiples (1 : ℚ) := by
  refine le_antisymm (fun q hq ↦ ?_) (zmultiples_one_le_addSubgroupInvPrimes {m})
  rw [mem_zmultiples_one_iff_den_eq_one]
  by_contra hne
  obtain ⟨l, hl, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have hlm : l = m := hq l hl hdvd
  exact hm (hlm ▸ hl)

private lemma mul_mem_addSubgroupInvPrimes {J : Set ℕ} {q₁ q₂ : ℚ}
    (h₁ : q₁ ∈ addSubgroupInvPrimes J) (h₂ : q₂ ∈ addSubgroupInvPrimes J) :
    q₁ * q₂ ∈ addSubgroupInvPrimes J :=
  (subringInvPrimes J).mul_mem h₁ h₂

/-- For any prime $p$ and $k \in \mathbb{N}$, $((p : \mathbb{Q})^k)^{-1}$ belongs to
$\mathbb{Z}[1/p]$. -/
theorem inv_natCast_pow_mem_addSubgroupInvPrime {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((p : ℚ) ^ k)⁻¹ ∈ addSubgroupInvPrime p := by
  have hinv : (p : ℚ)⁻¹ ∈ addSubgroupInvPrime p := by
    intro l hl hdiv
    rw [Rat.den_inv, Rat.num_natCast] at hdiv
    split_ifs at hdiv with h0
    · exact absurd (Nat.dvd_one.mp hdiv) hl.ne_one
    · rw [Int.natAbs_natCast] at hdiv
      exact (Nat.dvd_prime hp).mp hdiv |>.resolve_left hl.ne_one
  rw [← inv_pow]
  exact (subringInvPrime p).pow_mem hinv k

private lemma inv_natCast_mem_addSubgroupInvPrime {p : ℕ} (hp : p.Prime) :
    (p : ℚ)⁻¹ ∈ addSubgroupInvPrime p := by
  simpa using inv_natCast_pow_mem_addSubgroupInvPrime hp 1

/-- Positive membership witness for `Rat.subringInvPrime`: $1/2 \in \mathbb{Z}[1/2]$. -/
theorem half_mem_subringInvPrime_two : (1 / 2 : ℚ) ∈ subringInvPrime 2 := by
  rw [mem_subringInvPrimes, ← mem_addSubgroupInvPrimes, show (1 / 2 : ℚ) = ((2 : ℕ) : ℚ)⁻¹ by
    norm_num]
  exact inv_natCast_mem_addSubgroupInvPrime Nat.prime_two

/-- Negative membership witness for `Rat.subringInvPrime`: $1/3 \notin \mathbb{Z}[1/2]$. -/
theorem third_notMem_subringInvPrime_two : (1 / 3 : ℚ) ∉ subringInvPrime 2 := by
  intro h
  have hmem : 3 ∈ ({2} : Set ℕ) := by
    refine h 3 Nat.prime_three ?_
    rw [show (1 / 3 : ℚ) = ((3 : ℕ) : ℚ)⁻¹ by norm_num, Rat.den_inv, Rat.num_natCast]
    simp
  norm_num at hmem

/-- Positive membership witness for `Rat.addSubgroupInvPrime`: $1/2 \in \mathbb{Z}[1/2]$. -/
theorem half_mem_addSubgroupInvPrime_two : (1 / 2 : ℚ) ∈ addSubgroupInvPrime 2 :=
  half_mem_subringInvPrime_two

/-- Negative membership witness for `Rat.addSubgroupInvPrime`: $1/3 \notin \mathbb{Z}[1/2]$. -/
theorem third_notMem_addSubgroupInvPrime_two : (1 / 3 : ℚ) ∉ addSubgroupInvPrime 2 :=
  third_notMem_subringInvPrime_two

/-- If an additive subgroup $A \le \mathbb{Q}$ contains $1$ and is not contained in
$\mathbb{Z} \cdot 1$, then there exists a prime $p$ such that $(p : \mathbb{Q})^{-1} \in A$. -/
theorem _root_.AddSubgroup.exists_inv_prime_mem_of_one_mem_of_not_le_zmultiples
    {A : AddSubgroup ℚ} (h1 : (1 : ℚ) ∈ A) (hnot : ¬ A ≤ AddSubgroup.zmultiples (1 : ℚ)) :
    ∃ p : ℕ, p.Prime ∧ (p : ℚ)⁻¹ ∈ A := by
  obtain ⟨q, hqA, hqnot⟩ := Set.not_subset.mp hnot
  rw [SetLike.mem_coe, mem_zmultiples_one_iff_den_eq_one] at hqnot
  obtain ⟨p, hp, m, hden⟩ := Nat.exists_prime_and_dvd hqnot
  refine ⟨p, hp, ?_⟩
  have hcop : IsCoprime q.num (p : ℤ) := by
    have hcop0 : IsCoprime (q.num.natAbs : ℤ) (p : ℤ) :=
      (q.reduced.coprime_dvd_right ⟨m, hden⟩).isCoprime
    rcases Int.natAbs_eq q.num with hnum | hnum
    · rwa [hnum]
    · rw [hnum]; exact hcop0.neg_left
  rcases hcop with ⟨a, b, hab⟩
  have hq_mul : (m : ℚ) * q = (q.num : ℚ) * (p : ℚ)⁻¹ := by
    have hm0 : (m : ℚ) ≠ 0 := fun hm ↦ by
      have hm' : m = 0 := by exact_mod_cast hm
      rw [hm', mul_zero] at hden; exact q.den_nz hden
    calc (m : ℚ) * q = (m : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by rw [Rat.num_div_den q]
      _ = (m : ℚ) * ((q.num : ℚ) / ((p : ℚ) * (m : ℚ))) := by rw [hden, Nat.cast_mul]
      _ = (q.num : ℚ) / (p : ℚ) := by rw [← div_div, mul_div_cancel₀ _ hm0]
      _ = (q.num : ℚ) * (p : ℚ)⁻¹ := div_eq_mul_inv _ _
  have hinv_eq : (p : ℚ)⁻¹ = (a * m : ℤ) • q + b • (1 : ℚ) := by
    have hab_rat : (a : ℚ) * (q.num : ℚ) + (b : ℚ) * (p : ℚ) = 1 := by exact_mod_cast hab
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    calc (p : ℚ)⁻¹ = ((a : ℚ) * (q.num : ℚ) + (b : ℚ) * (p : ℚ)) * (p : ℚ)⁻¹ := by
          rw [hab_rat, one_mul]
      _ = (a : ℚ) * ((q.num : ℚ) * (p : ℚ)⁻¹) + (b : ℚ) * ((p : ℚ) * (p : ℚ)⁻¹) := by ring
      _ = (a : ℚ) * ((m : ℚ) * q) + (b : ℚ) * 1 := by rw [← hq_mul, mul_inv_cancel₀ hp0]
      _ = (a * m : ℤ) • q + b • (1 : ℚ) := by simp [zsmul_eq_mul, mul_assoc]
  rw [hinv_eq]
  exact A.add_mem (A.zsmul_mem hqA (a * m)) (A.zsmul_mem h1 b)

/-- The additive subgroup of integers inside $\mathbb{Z}[J^{-1}]$, defined as the preimage of
$\mathbb{Z} \cdot 1 \le \mathbb{Q}$ under the subtype inclusion. -/
def intSubgroupInInvPrimes (J : Set ℕ) : AddSubgroup (addSubgroupInvPrimes J) :=
  (AddSubgroup.zmultiples (1 : ℚ)).comap (addSubgroupInvPrimes J).subtype

/-- Definitional formula for `Rat.intSubgroupInInvPrimes J` as the preimage of
`AddSubgroup.zmultiples 1`. -/
theorem intSubgroupInInvPrimes_def (J : Set ℕ) :
    intSubgroupInInvPrimes J =
      (AddSubgroup.zmultiples (1 : ℚ)).comap (addSubgroupInvPrimes J).subtype :=
  rfl

/-- Membership characterization for `Rat.intSubgroupInInvPrimes J`. -/
@[simp, grind =]
theorem mem_intSubgroupInInvPrimes {J : Set ℕ} {x : addSubgroupInvPrimes J} :
    x ∈ intSubgroupInInvPrimes J ↔ (x : ℚ) ∈ AddSubgroup.zmultiples (1 : ℚ) :=
  Iff.rfl

/-- The Prüfer $p$-group $\mathbb{Z}/p^\infty := \mathbb{Z}[\{p\}^{-1}] / \mathbb{Z}$. -/
def PruferGroup (p : ℕ) : Type :=
  addSubgroupInvPrime p ⧸ intSubgroupInInvPrimes {p}

namespace PruferGroup

/-- Additive commutative group structure on `Rat.PruferGroup p`. -/
instance instAddCommGroup (p : ℕ) : AddCommGroup (PruferGroup p) :=
  inferInstanceAs (AddCommGroup (addSubgroupInvPrime p ⧸ intSubgroupInInvPrimes {p}))

end PruferGroup

/-- The canonical quotient homomorphism
$\mathbb{Z}[\{p\}^{-1}] \twoheadrightarrow \mathbb{Z}/p^\infty$. -/
def pruferQuotientMk (p : ℕ) : addSubgroupInvPrime p →+ PruferGroup p :=
  QuotientAddGroup.mk' (intSubgroupInInvPrimes {p})

/-- Definitional formula for `Rat.pruferQuotientMk p` as `QuotientAddGroup.mk'`. -/
theorem pruferQuotientMk_def (p : ℕ) :
    pruferQuotientMk p = QuotientAddGroup.mk' (intSubgroupInInvPrimes {p}) :=
  rfl

/-- A rational element of $\mathbb{Z}[\{p\}^{-1}]$ maps to $0$ in `Rat.PruferGroup p` if and only
if it lies in `Rat.intSubgroupInInvPrimes {p}`. -/
@[simp, grind =]
theorem pruferQuotientMk_eq_zero_iff {p : ℕ} {x : addSubgroupInvPrime p} :
    pruferQuotientMk p x = 0 ↔ x ∈ intSubgroupInInvPrimes {p} :=
  QuotientAddGroup.eq_zero_iff x

/-- The kernel of `Rat.pruferQuotientMk p` is `Rat.intSubgroupInInvPrimes {p}`. -/
@[simp, grind =]
theorem ker_pruferQuotientMk (p : ℕ) :
    (pruferQuotientMk p).ker = intSubgroupInInvPrimes {p} :=
  QuotientAddGroup.ker_mk' (intSubgroupInInvPrimes {p})

/-- `Rat.pruferQuotientMk p` is surjective for every $p \in \mathbb{N}$. -/
theorem pruferQuotientMk_surjective (p : ℕ) : Function.Surjective (pruferQuotientMk p) :=
  QuotientAddGroup.mk'_surjective (intSubgroupInInvPrimes {p})

private lemma nat_eq_prime_pow_of_prime_dvd_eq {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, n ≠ 0 → (∀ l : ℕ, l.Prime → l ∣ n → l = p) → ∃ k : ℕ, n = p ^ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn0 hdiv
    by_cases hn1 : n = 1
    · exact ⟨0, by rw [hn1, pow_zero]⟩
    · obtain ⟨l, hl, hldvd⟩ := Nat.exists_prime_and_dvd hn1
      rw [hdiv l hl hldvd] at hldvd
      obtain ⟨m, rfl⟩ := hldvd
      have hm0 : m ≠ 0 := fun hm ↦ hn0 (by rw [hm, mul_zero])
      have hmlt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
      obtain ⟨k, rfl⟩ := ih m hmlt hm0 fun q hq hqdvd ↦ hdiv q hq (dvd_mul_of_dvd_right hqdvd p)
      exact ⟨k + 1, by rw [pow_succ']⟩

/-- For any prime $p$, a rational number $q \in \mathbb{Q}$ belongs to $\mathbb{Z}[1/p]$ if and
only if $q = a / p^k$ for some $a \in \mathbb{Z}$ and $k \in \mathbb{N}$. -/
theorem mem_addSubgroupInvPrime_iff_exists_div_pow {p : ℕ} (hp : p.Prime) {q : ℚ} :
    q ∈ addSubgroupInvPrime p ↔ ∃ a : ℤ, ∃ k : ℕ, q = (a : ℚ) / (p : ℚ) ^ k := by
  constructor
  · intro hq
    obtain ⟨k, hden⟩ := nat_eq_prime_pow_of_prime_dvd_eq hp q.den q.den_nz hq
    refine ⟨q.num, k, ?_⟩
    have hq_eq := Rat.num_div_den q
    rw [hden, Nat.cast_pow] at hq_eq
    exact hq_eq.symm
  · rintro ⟨a, k, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem_addSubgroupInvPrimes (intCast_mem_addSubgroupInvPrimes {p} a)
      (inv_natCast_pow_mem_addSubgroupInvPrime hp k)

/-- For a prime $p \in \mathbb{N}$, the subring `Rat.subringInvPrime p` ($\mathbb{Z}[1/p]$)
satisfies the universal property of the localization of $\mathbb{Z}$ away from $p$. -/
theorem isLocalization_away_subringInvPrime {p : ℕ} (hp : p.Prime) :
    IsLocalization.Away (p : ℤ) (subringInvPrime p) := by
  refine IsLocalization.Away.mk (p : ℤ) ?_ ?_ ?_
  · refine ⟨⟨⟨(p : ℚ), intCast_mem_addSubgroupInvPrimes {p} p⟩,
      ⟨(p : ℚ)⁻¹, inv_natCast_mem_addSubgroupInvPrime hp⟩, ?_, ?_⟩, rfl⟩
    · ext; exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)
    · ext; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)
  · rintro ⟨q, hq⟩
    obtain ⟨a, k, rfl⟩ := (mem_addSubgroupInvPrime_iff_exists_div_pow hp).mp hq
    refine ⟨k, a, ?_⟩
    ext; push_cast
    exact div_mul_cancel₀ (a : ℚ) (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero))
  · intro a b hab
    refine ⟨0, ?_⟩
    have hq : (a : ℚ) = (b : ℚ) := by simpa using congrArg Subtype.val hab
    simp [Int.cast_injective hq]

/-- `IsLocalization.Away (p : ℤ)` instance on `Rat.subringInvPrime p` under `[Fact p.Prime]`. -/
instance instIsLocalizationAwaySubringInvPrime (p : ℕ) [Fact p.Prime] :
    IsLocalization.Away (p : ℤ) (subringInvPrime p) :=
  isLocalization_away_subringInvPrime Fact.out

namespace PruferGroup

/-- For any prime $p$, the Prüfer $p$-group $\mathbb{Z}/p^\infty$ is nontrivial, witnessed by the
coset of $1/p \notin \mathbb{Z}$. -/
theorem nontrivial {p : ℕ} (hp : p.Prime) : Nontrivial (PruferGroup p) := by
  refine ⟨⟨pruferQuotientMk p ⟨(p : ℚ)⁻¹, inv_natCast_mem_addSubgroupInvPrime hp⟩, 0, ?_⟩⟩
  intro h
  rw [pruferQuotientMk_eq_zero_iff, mem_intSubgroupInInvPrimes,
    mem_zmultiples_one_iff_den_eq_one] at h
  dsimp at h
  rw [Rat.den_inv, Rat.num_natCast] at h
  split_ifs at h with h0
  · exact Nat.cast_ne_zero.mpr hp.ne_zero h0
  · rw [Int.natAbs_natCast] at h
    exact hp.ne_one h

/-- Global `Nontrivial` instance on `Rat.PruferGroup p` under `[Fact p.Prime]`. -/
instance instNontrivial (p : ℕ) [Fact p.Prime] : Nontrivial (PruferGroup p) :=
  PruferGroup.nontrivial Fact.out

/-- Sharpness witness: when $m \in \mathbb{N}$ is not prime, `Rat.PruferGroup m` is a
subsingleton. -/
theorem subsingleton_of_not_prime {m : ℕ} (hm : ¬ m.Prime) :
    Subsingleton (PruferGroup m) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := pruferQuotientMk_surjective m a
  obtain ⟨y, rfl⟩ := pruferQuotientMk_surjective m b
  have hx0 : pruferQuotientMk m x = 0 := by
    rw [pruferQuotientMk_eq_zero_iff, mem_intSubgroupInInvPrimes,
      ← addSubgroupInvPrime_of_not_prime hm]
    exact x.property
  have hy0 : pruferQuotientMk m y = 0 := by
    rw [pruferQuotientMk_eq_zero_iff, mem_intSubgroupInInvPrimes,
      ← addSubgroupInvPrime_of_not_prime hm]
    exact y.property
  exact hx0.trans hy0.symm

/-- Every element of the Prüfer $p$-group $\mathbb{Z}/p^\infty$ is annihilated by $p^k$ for some
$k \in \mathbb{N}$. -/
theorem exists_pow_smul_eq_zero {p : ℕ} (hp : p.Prime) (x : PruferGroup p) :
    ∃ k : ℕ, (p ^ k) • x = 0 := by
  obtain ⟨⟨q, hq⟩, rfl⟩ := pruferQuotientMk_surjective p x
  obtain ⟨k, hden⟩ := nat_eq_prime_pow_of_prime_dvd_eq hp q.den q.den_nz hq
  refine ⟨k, ?_⟩
  rw [← map_nsmul, pruferQuotientMk_eq_zero_iff, mem_intSubgroupInInvPrimes,
    AddSubgroup.mem_zmultiples_iff]
  refine ⟨q.num, ?_⟩
  have hpk0 : ((p ^ k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k hp.ne_zero)
  have hq_mul : ((p ^ k : ℕ) : ℚ) * q = (q.num : ℚ) := by
    calc ((p ^ k : ℕ) : ℚ) * q = ((p ^ k : ℕ) : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
          rw [Rat.num_div_den q]
      _ = ((p ^ k : ℕ) : ℚ) * ((q.num : ℚ) / ((p ^ k : ℕ) : ℚ)) := by rw [hden]
      _ = (q.num : ℚ) := mul_div_cancel₀ _ hpk0
  rw [zsmul_one, AddSubmonoidClass.coe_nsmul, nsmul_eq_mul, hq_mul]

/-- For any prime $p$, the Prüfer $p$-group $\mathbb{Z}/p^\infty$ is divisible by nonzero natural
numbers. -/
theorem divisibleBy_nat {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, n ≠ 0 → ∀ x : PruferGroup p, ∃ y : PruferGroup p, n • y = x := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn0 x
    by_cases hn1 : n = 1
    · exact ⟨x, by rw [hn1, one_smul]⟩
    · obtain ⟨l, hl, m, rfl⟩ := Nat.exists_prime_and_dvd hn1
      have hm0 : m ≠ 0 := fun hm ↦ hn0 (by rw [hm, mul_zero])
      have hmlt : m < l * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hl.one_lt
      have hlz : ∃ z : PruferGroup p, l • z = x := by
        by_cases hlp : l = p
        · subst hlp
          obtain ⟨⟨q, hq⟩, rfl⟩ := pruferQuotientMk_surjective l x
          refine ⟨pruferQuotientMk l ⟨(l : ℚ)⁻¹ * q,
            mul_mem_addSubgroupInvPrimes (inv_natCast_mem_addSubgroupInvPrime hp) hq⟩, ?_⟩
          rw [← map_nsmul]; congr 1
          ext
          rw [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero), one_mul]
        · obtain ⟨k, hk⟩ := PruferGroup.exists_pow_smul_eq_zero hp x
          rcases (((Nat.coprime_primes hl hp).mpr hlp).pow_right k).isCoprime with ⟨a, b, hab⟩
          refine ⟨a • x, ?_⟩
          have hpk : ((p ^ k : ℕ) : ℤ) • x = 0 := by rw [natCast_zsmul]; exact hk
          calc l • (a • x) = ((l : ℤ) * a) • x := by rw [← natCast_zsmul, mul_zsmul]
            _ = (a * (l : ℤ) + b * ((p ^ k : ℕ) : ℤ)) • x - (b * ((p ^ k : ℕ) : ℤ)) • x := by
              rw [mul_comm (l : ℤ) a, add_zsmul, add_sub_cancel_right]
            _ = (1 : ℤ) • x - b • (((p ^ k : ℕ) : ℤ) • x) := by rw [hab, mul_zsmul]
            _ = x := by rw [one_zsmul, hpk, zsmul_zero, sub_zero]
      obtain ⟨z, hz⟩ := hlz
      obtain ⟨y, hy⟩ := ih m hmlt hm0 z
      exact ⟨y, by rw [mul_smul, hy, hz]⟩

/-- For any prime $p$, the Prüfer $p$-group $\mathbb{Z}/p^\infty$ is divisible by nonzero integers:
for every $x \in \mathbb{Z}/p^\infty$ and $n \ne 0$ in $\mathbb{Z}$, there exists
$y \in \mathbb{Z}/p^\infty$ with $n \cdot y = x$. -/
theorem divisibleBy_int {p : ℕ} (hp : p.Prime) (x : PruferGroup p)
    {n : ℤ} (hn : n ≠ 0) : ∃ y : PruferGroup p, n • y = x := by
  obtain ⟨y, hy⟩ := PruferGroup.divisibleBy_nat hp n.natAbs (Int.natAbs_ne_zero.mpr hn) x
  rcases Int.natAbs_eq n with h | h
  · exact ⟨y, by rw [h, natCast_zsmul, hy]⟩
  · exact ⟨-y, by rw [h, neg_zsmul, zsmul_neg, neg_neg, natCast_zsmul, hy]⟩

/-- `IsDivisibleBy` instance by $\mathbb{N}$ on `Rat.PruferGroup p` under `[Fact p.Prime]`. -/
instance instIsDivisibleByNat (p : ℕ) [Fact p.Prime] :
    IsDivisibleBy (PruferGroup p) ℕ where
  exists_div x {n} hn := PruferGroup.divisibleBy_nat Fact.out n hn x

end PruferGroup

end Rat

