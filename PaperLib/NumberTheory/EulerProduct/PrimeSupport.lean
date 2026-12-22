module

public import TauCeti.NumberTheory.SmoothNumbers.FactoredNumbers
public import Mathlib.NumberTheory.EulerProduct.Basic

import Mathlib.Data.Finset.NatDivisors

/-!
# Prime-Supported Natural Number Sets, Coprime Splittings, and Conditional Euler Products

Extends `Mathlib.NumberTheory.SmoothNumbers` and `Mathlib.NumberTheory.EulerProduct.Basic` with
arbitrary prime-supported sets `Nat.primeSupportSet P`, prime supports `Nat.supportPrimes S`,
canonical coprime splitting bijections, finitary Euler products under prime-power cutoffs,
partial-sum decompositions and conditional `Tendsto` Euler products, and absolute-convergence
splitting bridges.

## Main declarations

- `Nat.primeSupportSet`, `Nat.primeSupportSet_def`, `Nat.mem_primeSupportSet_iff`,
  `Nat.primeSupportSet_coe_finset`, `Nat.smoothNumbers_succ_eq_primeSupportSet`,
  `Nat.primeSupportSet_compl_eq_coprime`, `Nat.supportPrimes`, `Nat.supportPrimes_primeSupportSet`,
  `Nat.six_mem_primeSupportSet_two_three`, `Nat.five_notMem_primeSupportSet_two_three`.
- `Nat.primeSupportSetEquiv`, `Nat.eq_primeSupportSetEquiv_symm_fst_of_mul`,
  `Nat.eq_primeSupportSetEquiv_symm_snd_of_mul`, `Nat.factoredNumbersCoprimeEquiv`,
  `Nat.factoredNumbersIccEquiv`, `Nat.sum_Icc_eq_sum_factoredNumbers_mul`.
- `EulerProduct.dvd_prod_pow_of_mem_factoredNumbers_of_ne_zero`,
  `EulerProduct.sum_divisors_prod_pow_eq_prod_Iic`, `EulerProduct.sum_factoredNumbers_eq_prod_Iic`,
  `EulerProduct.hasSum_factoredNumbers_eq_prod_Iic`,
  `EulerProduct.tsum_factoredNumbers_eq_prod_Iic`.
- `EulerProduct.sum_Icc_eq_sum_factoredNumbers_mul_coprime`,
  `EulerProduct.tendsto_sum_Icc_of_finite_factoredSupport`,
  `EulerProduct.tendsto_sum_Icc_of_primePow_cutoff`,
  `EulerProduct.tendsto_sum_Icc_two_cutoff_witness`.
- `EulerProduct.hasSum_primeSupportSet_of_summable`, `EulerProduct.hasSum_split_of_summable`,
  `EulerProduct.tsum_split_of_summable`, `EulerProduct.tsum_eq_prod_mul_tsum_primeSupportSet_compl`,
  `EulerProduct.hasProd_compl_primeSupportSet_of_summable`.
-/

@[expose] public section

namespace Nat

section PrimeSupportSet

/-- Positive natural numbers all of whose prime divisors belong to `P : Set ℕ`. -/
def primeSupportSet (P : Set ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ P}

theorem primeSupportSet_def (P : Set ℕ) :
    primeSupportSet P = {n : ℕ | 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ P} := rfl

@[simp, grind =]
theorem mem_primeSupportSet_iff {P : Set ℕ} {n : ℕ} :
    n ∈ primeSupportSet P ↔ 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ P := Iff.rfl

theorem mem_primeSupportSet_iff_primeFactors_subset {P : Set ℕ} {n : ℕ} :
    n ∈ primeSupportSet P ↔ n ≠ 0 ∧ (n.primeFactors : Set ℕ) ⊆ P := by
  refine ⟨fun ⟨hn, hP⟩ ↦ ⟨hn.ne', fun p hp ↦ ?_⟩, fun ⟨hn, hP⟩ ↦ ⟨Nat.pos_of_ne_zero hn, ?_⟩⟩
  · rw [Finset.mem_coe, Nat.mem_primeFactors] at hp; exact hP p hp.1 hp.2.1
  · exact fun p hp hpn ↦ hP (Finset.mem_coe.mpr (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩))

theorem pos_of_mem_primeSupportSet {P : Set ℕ} {n : ℕ} (h : n ∈ primeSupportSet P) : 0 < n := h.1

theorem ne_zero_of_mem_primeSupportSet {P : Set ℕ} {n : ℕ} (h : n ∈ primeSupportSet P) :
    n ≠ 0 := h.1.ne'

@[simp]
theorem primeSupportSet_empty : primeSupportSet (∅ : Set ℕ) = {1} := by
  ext n
  rw [mem_primeSupportSet_iff_primeFactors_subset, Set.subset_empty_iff,
    Finset.coe_eq_empty, Nat.primeFactors_eq_empty, Set.mem_singleton_iff]; grind

@[simp]
theorem primeSupportSet_univ : primeSupportSet (Set.univ : Set ℕ) = {n : ℕ | 0 < n} := by
  ext n; simp

theorem one_mem_primeSupportSet (P : Set ℕ) : 1 ∈ primeSupportSet P :=
  ⟨Nat.one_pos, fun _ hp h1 ↦ absurd (Nat.dvd_one.mp h1) hp.ne_one⟩

theorem zero_notMem_primeSupportSet (P : Set ℕ) : 0 ∉ primeSupportSet P := by simp

theorem mul_mem_primeSupportSet {P : Set ℕ} {m n : ℕ}
    (hm : m ∈ primeSupportSet P) (hn : n ∈ primeSupportSet P) : m * n ∈ primeSupportSet P :=
  ⟨mul_pos hm.1 hn.1, fun p hp hpmn ↦ (hp.dvd_mul.mp hpmn).elim (hm.2 p hp) (hn.2 p hp)⟩

theorem pow_mem_primeSupportSet {P : Set ℕ} {n : ℕ} (hn : n ∈ primeSupportSet P) (k : ℕ) :
    n ^ k ∈ primeSupportSet P := by
  induction k with
  | zero => simpa using one_mem_primeSupportSet P
  | succ k ih => rw [pow_succ]; exact mul_mem_primeSupportSet ih hn

theorem prime_pow_mem_primeSupportSet {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P) (k : ℕ) :
    p ^ k ∈ primeSupportSet P :=
  pow_mem_primeSupportSet ⟨hp.pos, fun _ hq hqp ↦ (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp ▸ hpP⟩ k

theorem mem_primeSupportSet_of_dvd {P : Set ℕ} {m n : ℕ}
    (hn : n ∈ primeSupportSet P) (hmn : m ∣ n) : m ∈ primeSupportSet P :=
  ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn.1.ne' hmn),
    fun p hp hpm ↦ hn.2 p hp (hpm.trans hmn)⟩

@[gcongr]
theorem primeSupportSet_mono {P Q : Set ℕ} (hPQ : P ⊆ Q) : primeSupportSet P ⊆ primeSupportSet Q :=
  fun _ hn ↦ ⟨hn.1, fun p hp hpn ↦ hPQ (hn.2 p hp hpn)⟩

/-- For `S : Finset ℕ`, `Nat.primeSupportSet (S : Set ℕ)` agrees with `Nat.factoredNumbers S`. -/
theorem primeSupportSet_coe_finset (S : Finset ℕ) :
    primeSupportSet (S : Set ℕ) = Nat.factoredNumbers S := by
  ext n; rw [mem_primeSupportSet_iff_primeFactors_subset,
    Nat.mem_factoredNumbers_iff_primeFactors_subset]; simp

/-- `Nat.smoothNumbers (Q + 1)` equals `Nat.primeSupportSet {p : ℕ | p.Prime ∧ p ≤ Q}`. -/
theorem smoothNumbers_succ_eq_primeSupportSet (Q : ℕ) :
    Nat.smoothNumbers (Q + 1) = primeSupportSet {p : ℕ | p.Prime ∧ p ≤ Q} := by
  ext n
  refine ⟨fun hn ↦ ⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hn), fun p hp hpn ↦
      ⟨hp, Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp hn p hp hpn)⟩⟩,
    fun ⟨_, h⟩ ↦ Nat.mem_smoothNumbers'.mpr fun p hp hpn ↦ Nat.lt_succ_of_le (h p hp hpn).2⟩

/-- For `P ⊆ {p | p.Prime}`, `Nat.primeSupportSet {p | p.Prime ∧ p ∉ P}` consists of positive
integers coprime to every `p ∈ P`. -/
theorem primeSupportSet_compl_eq_coprime {P : Set ℕ} (hP : P ⊆ {p : ℕ | p.Prime}) :
    primeSupportSet {p : ℕ | p.Prime ∧ p ∉ P} = {r : ℕ | 0 < r ∧ ∀ p ∈ P, r.Coprime p} := by
  ext r
  refine ⟨fun ⟨hr, h⟩ ↦ ⟨hr, fun p hpP ↦ ?_⟩, fun ⟨hr, h⟩ ↦ ⟨hr, fun q hq hqr ↦ ⟨hq, fun hqP ↦ ?_⟩⟩⟩
  · exact ((hP hpP).coprime_iff_not_dvd.mpr fun hpr ↦ (h p (hP hpP) hpr).2 hpP).symm
  · exact hq.not_dvd_one ((h q hqP) ▸ Nat.dvd_gcd hqr dvd_rfl)

theorem mem_primeSupportSet_compl_iff_coprime {P : Set ℕ} (hP : P ⊆ {p : ℕ | p.Prime}) {r : ℕ} :
    r ∈ primeSupportSet {p : ℕ | p.Prime ∧ p ∉ P} ↔ 0 < r ∧ ∀ p ∈ P, r.Coprime p :=
  Set.ext_iff.mp (primeSupportSet_compl_eq_coprime hP) r

theorem coprime_of_mem_primeSupportSet {P : Set ℕ} {s r : ℕ} (hs : s ∈ primeSupportSet P)
    (hr : r ∈ primeSupportSet {p : ℕ | p.Prime ∧ p ∉ P}) : s.Coprime r :=
  Nat.coprime_of_dvd fun p hp hps hpr ↦ (hr.2 p hp hpr).2 (hs.2 p hp hps)

/-- The set of prime numbers dividing at least one element of `S : Set ℕ`. -/
def supportPrimes (S : Set ℕ) : Set ℕ := {p : ℕ | p.Prime ∧ ∃ s ∈ S, p ∣ s}

theorem supportPrimes_def (S : Set ℕ) :
    supportPrimes S = {p : ℕ | p.Prime ∧ ∃ s ∈ S, p ∣ s} := rfl

@[simp, grind =]
theorem mem_supportPrimes_iff {S : Set ℕ} {p : ℕ} :
    p ∈ supportPrimes S ↔ p.Prime ∧ ∃ s ∈ S, p ∣ s := Iff.rfl

@[simp] theorem supportPrimes_empty : supportPrimes (∅ : Set ℕ) = ∅ := by ext p; simp

@[simp]
theorem supportPrimes_singleton_one : supportPrimes ({1} : Set ℕ) = ∅ := by
  ext p; simp only [mem_supportPrimes_iff, Set.mem_singleton_iff, exists_eq_left,
    Set.mem_empty_iff_false, iff_false, not_and]; exact fun hp h1 ↦ hp.not_dvd_one h1

theorem supportPrimes_singleton {n : ℕ} (hn : n ≠ 0) :
    supportPrimes {n} = (n.primeFactors : Set ℕ) := by ext p; simp [Nat.mem_primeFactors, hn]

@[gcongr]
theorem supportPrimes_mono {S T : Set ℕ} (hST : S ⊆ T) : supportPrimes S ⊆ supportPrimes T :=
  fun _ ⟨hp, s, hs, hps⟩ ↦ ⟨hp, s, hST hs, hps⟩

theorem supportPrimes_primeSupportSet_subset (P : Set ℕ) : supportPrimes (primeSupportSet P) ⊆ P :=
  fun p ⟨hp, _, hs, hps⟩ ↦ hs.2 p hp hps

/-- When `P ⊆ {p : ℕ | p.Prime}`, `Nat.supportPrimes (Nat.primeSupportSet P) = P`. -/
theorem supportPrimes_primeSupportSet {P : Set ℕ} (hP : P ⊆ {p : ℕ | p.Prime}) :
    supportPrimes (primeSupportSet P) = P := by
  refine Set.Subset.antisymm (supportPrimes_primeSupportSet_subset P) fun p hpP ↦ ?_
  exact ⟨hP hpP, p, pow_one p ▸ prime_pow_mem_primeSupportSet (hP hpP) hpP 1, dvd_rfl⟩

theorem subset_primeSupportSet_supportPrimes {S : Set ℕ} (hS : ∀ s ∈ S, 0 < s) :
    S ⊆ primeSupportSet (supportPrimes S) :=
  fun s hs ↦ ⟨hS s hs, fun _ hp hps ↦ ⟨hp, _, hs, hps⟩⟩

/-- Positive witness: `6 ∈ Nat.primeSupportSet {2, 3}`. -/
theorem six_mem_primeSupportSet_two_three : (6 : ℕ) ∈ primeSupportSet {2, 3} :=
  mul_mem_primeSupportSet (pow_one 2 ▸ prime_pow_mem_primeSupportSet Nat.prime_two (Or.inl rfl) 1)
    (pow_one 3 ▸ prime_pow_mem_primeSupportSet Nat.prime_three (Or.inr rfl) 1)

/-- Negative witness: `5 ∉ Nat.primeSupportSet {2, 3}`. -/
theorem five_notMem_primeSupportSet_two_three : (5 : ℕ) ∉ primeSupportSet {2, 3} := by
  intro h; have hmem := h.2 5 (by decide) dvd_rfl; simp at hmem

end PrimeSupportSet

section CoprimeSplitting

/-- Filtered prime-power product membership in `Nat.primeSupportSet P`. -/
theorem prod_filter_primeFactors_mem_primeSupportSet {P : Set ℕ} {Q : ℕ → Prop} [DecidablePred Q]
    (n : ℕ) (hQP : ∀ p, p.Prime → Q p → p ∈ P) :
    (∏ p ∈ n.primeFactors with Q p, p ^ n.factorization p) ∈ primeSupportSet P := by
  refine ⟨Finset.prod_pos fun p hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _, fun q hq hqdvd ↦ ?_⟩
  rcases hq.prime.dvd_finsetProd_iff _ |>.mp hqdvd with ⟨p, hp, hqp⟩
  have hm := Finset.mem_filter.mp hp
  exact hQP q hq (((Nat.prime_dvd_prime_iff_eq hq
    (Nat.prime_of_mem_primeFactors hm.1)).mp (hq.dvd_of_dvd_pow hqp)) ▸ hm.2)

/-- Splitting `n.primeFactors` along `Q` factors any nonzero `n` into complementary products. -/
private lemma prod_filter_primeFactors_mul_prod_filter_not (Q : ℕ → Prop) [DecidablePred Q]
    {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors with Q p, p ^ n.factorization p) *
        (∏ p ∈ n.primeFactors with ¬ Q p, p ^ n.factorization p) = n := by
  rw [Finset.prod_filter_mul_prod_filter_not]; exact Nat.prod_factorization_pow_eq_self hn

private lemma factorization_prod_filter_primeFactors (S : ℕ → Prop) [DecidablePred S] (n q : ℕ) :
    (∏ p ∈ n.primeFactors with S p, p ^ n.factorization p).factorization q =
      if S q then n.factorization q else 0 := by
  have hnz : ∀ p ∈ n.primeFactors.filter S, p ^ n.factorization p ≠ 0 := fun p hp ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
  rw [Nat.factorization_prod_apply hnz]
  have hterm : ∀ p ∈ n.primeFactors.filter S,
      (p ^ n.factorization p).factorization q = if q = p then n.factorization p else 0 :=
    fun p hp ↦ by
      rw [(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).factorization_pow,
        Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  by_cases hq : q ∈ n.primeFactors.filter S
  · simp [hq, (Finset.mem_filter.mp hq).2]
  · by_cases hqS : S q
    · have hnot : q ∉ n.primeFactors := fun hmem ↦ hq (Finset.mem_filter.mpr ⟨hmem, hqS⟩)
      rw [← Nat.support_factorization] at hnot
      simp [hq, hqS, Finsupp.notMem_support_iff.mp hnot]
    · simp [hq, hqS]

private lemma factorization_eq_zero_of_not_mem_primeSupportSet {P : Set ℕ} {n q : ℕ}
    (hn : n ∈ primeSupportSet P) (hqP : q ∉ P) : n.factorization q = 0 := by
  by_cases hq : q.Prime
  · exact Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦ hqP (hn.2 q hq hdvd)
  · exact Nat.factorization_eq_zero_of_not_prime n hq

private lemma split_left_inv_aux (P : Set ℕ) [DecidablePred (· ∈ P)] {s r : ℕ}
    (hs : s ∈ primeSupportSet P) (hr : r ∈ primeSupportSet {p : ℕ | p.Prime ∧ p ∉ P}) :
    (∏ p ∈ (s * r).primeFactors with p ∈ P, p ^ (s * r).factorization p) = s ∧
      (∏ p ∈ (s * r).primeFactors with p ∉ P, p ^ (s * r).factorization p) = r := by
  have h1 : (∏ p ∈ (s * r).primeFactors with p ∈ P, p ^ (s * r).factorization p) ≠ 0 :=
    (prod_filter_primeFactors_mem_primeSupportSet (P := P) (s * r) fun _ _ h ↦ h).1.ne'
  have h2 : (∏ p ∈ (s * r).primeFactors with p ∉ P, p ^ (s * r).factorization p) ≠ 0 :=
    (prod_filter_primeFactors_mem_primeSupportSet (P := {p : ℕ | p.Prime ∧ p ∉ P}) (s * r)
      fun _ hp h ↦ ⟨hp, h⟩).1.ne'
  refine ⟨Nat.eq_of_factorization_eq h1 hs.1.ne' fun q ↦ ?_,
    Nat.eq_of_factorization_eq h2 hr.1.ne' fun q ↦ ?_⟩
  · rw [factorization_prod_filter_primeFactors (· ∈ P), Nat.factorization_mul hs.1.ne' hr.1.ne',
      add_apply]
    split_ifs with hqP
    · rw [factorization_eq_zero_of_not_mem_primeSupportSet hr fun h ↦ h.2 hqP, add_zero]
    · exact (factorization_eq_zero_of_not_mem_primeSupportSet hs hqP).symm
  · rw [factorization_prod_filter_primeFactors (· ∉ P), Nat.factorization_mul hs.1.ne' hr.1.ne',
      add_apply]
    split_ifs with hqP
    · exact (factorization_eq_zero_of_not_mem_primeSupportSet hr fun h ↦ h.2 hqP).symm
    · rw [factorization_eq_zero_of_not_mem_primeSupportSet hs hqP, zero_add]

/-- Canonical coprime splitting bijection `Nat.primeSupportSet P ×
Nat.primeSupportSet {p : ℕ | p.Prime ∧ p ∉ P} ≃ {q : ℕ // 0 < q}` for arbitrary `P : Set ℕ`. -/
noncomputable def primeSupportSetEquiv (P : Set ℕ) :
    primeSupportSet P × primeSupportSet {p : ℕ | p.Prime ∧ p ∉ P} ≃ {q : ℕ // 0 < q} where
  toFun sr := ⟨(sr.1 : ℕ) * sr.2, mul_pos sr.1.property.1 sr.2.property.1⟩
  invFun q :=
    let _ := Classical.decPred (· ∈ P)
    (⟨∏ p ∈ q.val.primeFactors with p ∈ P, p ^ q.val.factorization p,
        prod_filter_primeFactors_mem_primeSupportSet q.val fun _ _ h ↦ h⟩,
      ⟨∏ p ∈ q.val.primeFactors with p ∉ P, p ^ q.val.factorization p,
        prod_filter_primeFactors_mem_primeSupportSet q.val fun _ hp h ↦ ⟨hp, h⟩⟩)
  left_inv := by
    rintro ⟨⟨s, hs⟩, ⟨r, hr⟩⟩
    let _ := Classical.decPred (· ∈ P)
    obtain ⟨h1, h2⟩ := split_left_inv_aux P hs hr
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  right_inv q := by
    let _ := Classical.decPred (· ∈ P)
    exact Subtype.ext (prod_filter_primeFactors_mul_prod_filter_not (· ∈ P) q.property.ne')

@[simp] theorem primeSupportSetEquiv_apply (P : Set ℕ)
    (sr : primeSupportSet P × primeSupportSet {p : ℕ | p.Prime ∧ p ∉ P}) :
    (primeSupportSetEquiv P sr : ℕ) = (sr.1 : ℕ) * sr.2 := rfl

@[simp] theorem primeSupportSetEquiv_symm_apply_fst (P : Set ℕ) [DecidablePred (· ∈ P)]
    (q : {n : ℕ // 0 < n}) :
    (((primeSupportSetEquiv P).symm q).1 : ℕ) =
      ∏ p ∈ q.val.primeFactors with p ∈ P, p ^ q.val.factorization p := by
  dsimp only [primeSupportSetEquiv, Equiv.coe_fn_symm_mk]
  exact Finset.prod_congr (by ext p; simp) fun _ _ ↦ rfl

@[simp] theorem primeSupportSetEquiv_symm_apply_snd (P : Set ℕ) [DecidablePred (· ∈ P)]
    (q : {n : ℕ // 0 < n}) :
    (((primeSupportSetEquiv P).symm q).2 : ℕ) =
      ∏ p ∈ q.val.primeFactors with p ∉ P, p ^ q.val.factorization p := by
  dsimp only [primeSupportSetEquiv, Equiv.coe_fn_symm_mk]
  exact Finset.prod_congr (by ext p; simp) fun _ _ ↦ rfl

theorem primeSupportSetEquiv_symm_mul (P : Set ℕ) (q : {n : ℕ // 0 < n}) :
    (((primeSupportSetEquiv P).symm q).1 : ℕ) * ((primeSupportSetEquiv P).symm q).2 = q.val := by
  rw [← primeSupportSetEquiv_apply P ((primeSupportSetEquiv P).symm q)]
  exact congrArg Subtype.val ((primeSupportSetEquiv P).apply_symm_apply q)

/-- Uniqueness of the `P`-supported left factor in `Nat.primeSupportSetEquiv`. -/
theorem eq_primeSupportSetEquiv_symm_fst_of_mul {P : Set ℕ} {s r : ℕ} {q : {n : ℕ // 0 < n}}
    (hs : s ∈ primeSupportSet P) (hr : r ∈ primeSupportSet {p : ℕ | p.Prime ∧ p ∉ P})
    (hmul : s * r = q.val) : s = (((primeSupportSetEquiv P).symm q).1 : ℕ) := by
  have hq : q = primeSupportSetEquiv P (⟨s, hs⟩, ⟨r, hr⟩) := Subtype.ext hmul.symm
  rw [hq, Equiv.symm_apply_apply]

/-- Uniqueness of the `P`-coprime right factor in `Nat.primeSupportSetEquiv`. -/
theorem eq_primeSupportSetEquiv_symm_snd_of_mul {P : Set ℕ} {s r : ℕ} {q : {n : ℕ // 0 < n}}
    (hs : s ∈ primeSupportSet P) (hr : r ∈ primeSupportSet {p : ℕ | p.Prime ∧ p ∉ P})
    (hmul : s * r = q.val) : r = (((primeSupportSetEquiv P).symm q).2 : ℕ) := by
  have hq : q = primeSupportSetEquiv P (⟨s, hs⟩, ⟨r, hr⟩) := Subtype.ext hmul.symm
  rw [hq, Equiv.symm_apply_apply]

/-- Constructive coprime splitting bijection for finite prime set `F : Finset ℕ`. -/
def factoredNumbersCoprimeEquiv (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) :
    Nat.factoredNumbers F × {r : ℕ // 0 < r ∧ ∀ p ∈ F, r.Coprime p} ≃ {q : ℕ // 0 < q} where
  toFun sr := ⟨(sr.1 : ℕ) * sr.2, mul_pos (Nat.pos_of_ne_zero sr.1.property.1) sr.2.property.1⟩
  invFun q :=
    (⟨∏ p ∈ q.val.primeFactors with p ∈ F, p ^ q.val.factorization p,
      (primeSupportSet_coe_finset F) ▸
        prod_filter_primeFactors_mem_primeSupportSet q.val fun _ _ h ↦ h⟩,
      ⟨∏ p ∈ q.val.primeFactors with p ∉ F, p ^ q.val.factorization p,
        (mem_primeSupportSet_compl_iff_coprime fun p hp ↦ hF p hp).mp
          (prod_filter_primeFactors_mem_primeSupportSet q.val fun _ hp h ↦ ⟨hp, h⟩)⟩)
  left_inv := by
    rintro ⟨⟨s, hs⟩, ⟨r, hr⟩⟩
    obtain ⟨h1, h2⟩ := split_left_inv_aux (F : Set ℕ) ((primeSupportSet_coe_finset F).symm ▸ hs)
      ((mem_primeSupportSet_compl_iff_coprime fun p hp ↦ hF p hp).mpr hr)
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  right_inv q := by
    exact Subtype.ext (prod_filter_primeFactors_mul_prod_filter_not (· ∈ F) q.property.ne')

@[simp] theorem factoredNumbersCoprimeEquiv_apply (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime)
    (sr : Nat.factoredNumbers F × {r : ℕ // 0 < r ∧ ∀ p ∈ F, r.Coprime p}) :
    (factoredNumbersCoprimeEquiv F hF sr : ℕ) = (sr.1 : ℕ) * sr.2 := rfl

@[simp] theorem factoredNumbersCoprimeEquiv_symm_apply_fst (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime)
    (q : {n : ℕ // 0 < n}) : (((factoredNumbersCoprimeEquiv F hF).symm q).1 : ℕ) =
      ∏ p ∈ q.val.primeFactors with p ∈ F, p ^ q.val.factorization p := rfl

@[simp] theorem factoredNumbersCoprimeEquiv_symm_apply_snd (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime)
    (q : {n : ℕ // 0 < n}) : (((factoredNumbersCoprimeEquiv F hF).symm q).2 : ℕ) =
      ∏ p ∈ q.val.primeFactors with p ∉ F, p ^ q.val.factorization p := rfl

theorem factoredNumbersCoprimeEquiv_symm_mul (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime)
    (q : {n : ℕ // 0 < n}) : (((factoredNumbersCoprimeEquiv F hF).symm q).1 : ℕ) *
      ((factoredNumbersCoprimeEquiv F hF).symm q).2 = q.val :=
  prod_filter_primeFactors_mul_prod_filter_not (· ∈ F) q.property.ne'

/-- Finite bijection splitting `q ∈ Finset.Icc 1 Q` into `(s, r)` with `s ∈ Nat.factoredNumbers F`,
`0 < r`, `∀ p ∈ F, r.Coprime p`, and `r ≤ Q / s`. -/
def factoredNumbersIccEquiv (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) (Q : ℕ) :
    {sr : ℕ × ℕ //
      sr.1 ∈ Nat.factoredNumbers F ∧ 0 < sr.2 ∧ (∀ p ∈ F, sr.2.Coprime p) ∧ sr.2 ≤ Q / sr.1} ≃
      {q : ℕ // q ∈ Finset.Icc 1 Q} where
  toFun sr := ⟨sr.val.1 * sr.val.2,
    Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.pos_of_ne_zero sr.property.1.1)
    sr.property.2.1, mul_comm sr.val.1 sr.val.2 ▸
      (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero sr.property.1.1)).mp sr.property.2.2.2⟩⟩
  invFun q :=
    let sp := (factoredNumbersCoprimeEquiv F hF).symm ⟨q.val, (Finset.mem_Icc.mp q.property).1⟩
    ⟨(sp.1.val, sp.2.val), ⟨sp.1.property, sp.2.property.1, sp.2.property.2,
      (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero sp.1.property.1)).mpr
        (by rw [mul_comm,
          factoredNumbersCoprimeEquiv_symm_mul]; exact (Finset.mem_Icc.mp q.property).2)⟩⟩
  left_inv sr := by
    apply Subtype.ext
    have hinv := (factoredNumbersCoprimeEquiv F hF).left_inv
      (⟨sr.val.1, sr.property.1⟩, ⟨sr.val.2, sr.property.2.1, sr.property.2.2.1⟩)
    exact Prod.ext (congrArg (fun x ↦ x.1.val) hinv) (congrArg (fun x ↦ x.2.val) hinv)
  right_inv q := Subtype.ext
    (factoredNumbersCoprimeEquiv_symm_mul F hF ⟨q.val, (Finset.mem_Icc.mp q.property).1⟩)

@[simp] theorem factoredNumbersIccEquiv_apply (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) (Q : ℕ)
    (sr : {sr : ℕ × ℕ // sr.1 ∈ Nat.factoredNumbers F ∧ 0 < sr.2 ∧
      (∀ p ∈ F, sr.2.Coprime p) ∧ sr.2 ≤ Q / sr.1}) :
    (factoredNumbersIccEquiv F hF Q sr : ℕ) = sr.val.1 * sr.val.2 := rfl

@[simp] theorem factoredNumbersIccEquiv_symm_apply_fst (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime)
    (Q : ℕ) (q : {q : ℕ // q ∈ Finset.Icc 1 Q}) : ((factoredNumbersIccEquiv F hF Q).symm q).val.1 =
      ∏ p ∈ q.val.primeFactors with p ∈ F, p ^ q.val.factorization p := rfl

@[simp] theorem factoredNumbersIccEquiv_symm_apply_snd (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime)
    (Q : ℕ) (q : {q : ℕ // q ∈ Finset.Icc 1 Q}) : ((factoredNumbersIccEquiv F hF Q).symm q).val.2 =
      ∏ p ∈ q.val.primeFactors with p ∉ F, p ^ q.val.factorization p := rfl

/-- Reindexes `∑ q ∈ Finset.Icc 1 Q, h q` along the coprime splitting `q = s * r` with
`s ∈ Nat.factoredNumbers F` and `∀ p ∈ F, r.Coprime p`. -/
theorem sum_Icc_eq_sum_factoredNumbers_mul {M : Type*} [AddCommMonoid M]
    (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) (Q : ℕ) (h : ℕ → M) :
    ∑ q ∈ Finset.Icc 1 Q, h q =
      ∑ s ∈ (Finset.Icc 1 Q).filter (· ∈ Nat.factoredNumbers F),
        ∑ r ∈ (Finset.Icc 1 (Q / s)).filter (fun r ↦ ∀ p ∈ F, r.Coprime p), h (s * r) := by
  rw [Finset.sum_sigma' _ _ (fun s r ↦ h (s * r))]
  refine Finset.sum_nbij' (fun q ↦ if hq : 0 < q then
      let sp := (factoredNumbersCoprimeEquiv F hF).symm ⟨q, hq⟩; ⟨sp.1.val, sp.2.val⟩ else ⟨1, 1⟩)
    (fun sr ↦ sr.1 * sr.2) ?_ ?_ ?_ ?_ ?_
  · intro q hq; have hq_icc := Finset.mem_Icc.mp hq; have hq_pos : 0 < q := hq_icc.1
    simp only [hq_pos, ↓reduceDIte, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
    set sp := (factoredNumbersCoprimeEquiv F hF).symm ⟨q, hq_pos⟩
    have hmul : sp.1.val * sp.2.val = q := factoredNumbersCoprimeEquiv_symm_mul F hF ⟨q, hq_pos⟩
    have hs_pos : 0 < sp.1.val := Nat.pos_of_ne_zero sp.1.property.1
    exact ⟨⟨⟨hs_pos, (Nat.le_mul_of_pos_right _ sp.2.property.1).trans (hmul.symm ▸ hq_icc.2)⟩,
      sp.1.property⟩,
      ⟨sp.2.property.1, (Nat.le_div_iff_mul_le hs_pos).mpr <| by
        rw [mul_comm, hmul]; exact hq_icc.2⟩,
      sp.2.property.2⟩
  · intro sr hsr; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hsr
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hsr.1.1.1 hsr.2.1.1,
      mul_comm sr.1 sr.2 ▸ (Nat.le_div_iff_mul_le hsr.1.1.1).mp hsr.2.1.2⟩
  · intro q hq; have hq_pos : 0 < q := (Finset.mem_Icc.mp hq).1
    simp only [hq_pos, ↓reduceDIte]; exact factoredNumbersCoprimeEquiv_symm_mul F hF ⟨q, hq_pos⟩
  · intro sr hsr; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hsr
    simp only [Nat.mul_pos hsr.1.1.1 hsr.2.1.1, ↓reduceDIte]
    have hinv := (factoredNumbersCoprimeEquiv F hF).left_inv
      (⟨sr.1, hsr.1.2⟩, ⟨sr.2, hsr.2.1.1, hsr.2.2⟩)
    exact Sigma.ext (congrArg (fun x ↦ x.1.val) hinv) (heq_of_eq (congrArg (fun x ↦ x.2.val) hinv))
  · intro q hq; have hq_pos : 0 < q := (Finset.mem_Icc.mp hq).1
    simp only [hq_pos, ↓reduceDIte]; rw [factoredNumbersCoprimeEquiv_symm_mul F hF ⟨q, hq_pos⟩]

end CoprimeSplitting

end Nat

namespace EulerProduct

open Filter Finset
open scoped Topology

section FinitaryCutoff

private lemma prod_pow_ne_zero {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) (B : ℕ → ℕ) :
    (∏ p ∈ F, p ^ B p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hF p hp).ne_zero

private lemma prod_pow_mem_factoredNumbers {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) (B : ℕ → ℕ) :
    (∏ p ∈ F, p ^ B p) ∈ Nat.factoredNumbers F := by
  refine Nat.mem_factoredNumbers_of_primeFactors_subset (prod_pow_ne_zero hF B) fun q hq ↦ ?_
  rcases Nat.mem_primeFactors.mp hq with ⟨hq_prime, hq_dvd, _⟩
  rcases hq_prime.prime.dvd_finsetProd_iff _ |>.mp hq_dvd with ⟨p, hp, hqp⟩
  rwa [(Nat.prime_dvd_prime_iff_eq hq_prime (hF p hp)).mp (hq_prime.dvd_of_dvd_pow hqp)]

/-- If `f` is coprime-multiplicative with `f 1 = 1` and `f (p ^ k) = 0` for `p ∈ F`, `k > B p`,
then every `s ∈ Nat.factoredNumbers F` with `f s ≠ 0` divides `∏ p ∈ F, p ^ B p`. -/
theorem dvd_prod_pow_of_mem_factoredNumbers_of_ne_zero {A : Type*} [CommSemiring A]
    {f : ℕ → A} (hf₁ : f 1 = 1) (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    {F : Finset ℕ} {B : ℕ → ℕ} (hB : ∀ p ∈ F, ∀ k : ℕ, B p < k → f (p ^ k) = 0)
    {s : ℕ} (hs : s ∈ Nat.factoredNumbers F) (hfs : f s ≠ 0) : s ∣ ∏ p ∈ F, p ^ B p := by
  have hs0 : s ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hs
  have hsub : s.primeFactors ⊆ F := (Nat.mem_factoredNumbers_iff_primeFactors_subset.mp hs).2
  have hf_eq : f s = s.factorization.prod fun p k ↦ f (p ^ k) :=
    Nat.multiplicative_factorization f (fun _ _ h ↦ hmul h) hf₁ hs0
  have hle : ∀ p ∈ s.primeFactors, s.factorization p ≤ B p := fun p hp ↦ by
    by_contra! hgt; exact hfs (hf_eq.trans (Finset.prod_eq_zero (by simpa using hp)
      (hB p (hsub hp) (s.factorization p) hgt)))
  rw [← Nat.prod_factorization_pow_eq_self hs0]
  exact (Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦
    Nat.pow_dvd_pow p (hle p hp)).trans (Finset.prod_dvd_prod_of_subset s.primeFactors F _ hsub)

theorem mem_divisors_filter_factoredNumbers_of_ne_zero {A : Type*} [CommSemiring A]
    {f : ℕ → A} (hf₁ : f 1 = 1) (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) {B : ℕ → ℕ}
    (hB : ∀ p ∈ F, ∀ k : ℕ, B p < k → f (p ^ k) = 0) {s : ℕ} (hs : s ∈ Nat.factoredNumbers F)
    (hfs : f s ≠ 0) : s ∈ (∏ p ∈ F, p ^ B p).divisors.filter (· ∈ Nat.factoredNumbers F) :=
  Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨dvd_prod_pow_of_mem_factoredNumbers_of_ne_zero hf₁ hmul hB hs hfs,
      prod_pow_ne_zero hF B⟩, hs⟩

/-- Finitary Euler product over `(∏ p ∈ F, p ^ B p).divisors`. -/
theorem sum_divisors_prod_pow_eq_prod_Iic {A : Type*} [CommSemiring A]
    {f : ℕ → A} (hf₁ : f 1 = 1) (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) (B : ℕ → ℕ) :
    ∑ s ∈ (∏ p ∈ F, p ^ B p).divisors, f s = ∏ p ∈ F, ∑ k ∈ Finset.Iic (B p), f (p ^ k) := by
  classical
  induction F using Finset.induction with
  | empty => simp [hf₁]
  | insert p F' hpF' ih =>
    have hp : p.Prime := hF p (Finset.mem_insert_self p F')
    have hF' : ∀ q ∈ F', q.Prime := fun q hq ↦ hF q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpF', Finset.prod_insert hpF']
    have hcop : (p ^ B p).Coprime (∏ q ∈ F', q ^ B q) := Nat.Coprime.pow_left (B p)
      (Nat.Coprime.prod_right fun q hq ↦ Nat.Coprime.pow_right (B q)
        ((Nat.coprime_primes hp (hF' q hq)).mpr fun h ↦ hpF' (h ▸ hq)))
    have hsum_div : ∑ s ∈ (p ^ B p * ∏ q ∈ F', q ^ B q).divisors, f s =
        ∑ x ∈ (p ^ B p).divisors ×ˢ (∏ q ∈ F', q ^ B q).divisors, f (x.1 * x.2) := by
      rw [hcop.divisors_mul, Finset.sum_map, ← Finset.sum_attach
        ((p ^ B p).divisors ×ˢ (∏ q ∈ F', q ^ B q).divisors) (fun x ↦ f (x.1 * x.2))]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hsum_div]
    have hterm : ∀ x ∈ (p ^ B p).divisors ×ˢ (∏ q ∈ F', q ^ B q).divisors,
        f (x.1 * x.2) = f x.1 * f x.2 := fun ⟨_, _⟩ hx ↦
      hmul ((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hx).1))
        |>.coprime_dvd_right (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hx).2))
    rw [Finset.sum_congr rfl hterm, Finset.sum_product' _ _ (fun a b ↦ f a * f b),
      ← Finset.sum_mul_sum, ih hF']
    congr 1; rw [Nat.sum_divisors_prime_pow hp]
    exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl

/-- Finitary Euler product over any `S₀ ⊆ Nat.factoredNumbers F` supporting `f` when `f (p ^ k)`
vanishes for `k > B p`. -/
theorem sum_factoredNumbers_eq_prod_Iic {A : Type*} [CommSemiring A]
    {f : ℕ → A} (hf₁ : f 1 = 1) (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) {B : ℕ → ℕ}
    (hB : ∀ p ∈ F, ∀ k : ℕ, B p < k → f (p ^ k) = 0)
    {S₀ : Finset ℕ} (hS₀ : ∀ s ∈ S₀, s ∈ Nat.factoredNumbers F)
    (hsupp : ∀ s ∈ Nat.factoredNumbers F, s ∉ S₀ → f s = 0) :
    ∑ s ∈ S₀, f s = ∏ p ∈ F, ∑ k ∈ Finset.Iic (B p), f (p ^ k) := by
  classical
  let D := (∏ p ∈ F, p ^ B p).divisors
  have h1 : ∑ s ∈ S₀, f s = ∑ s ∈ S₀ ∪ D, f s :=
    Finset.sum_subset Finset.subset_union_left fun s hs hsS₀ ↦
      hsupp s (Nat.mem_factoredNumbers_of_dvd (prod_pow_mem_factoredNumbers hF B)
        (Nat.dvd_of_mem_divisors ((Finset.mem_union.mp hs).resolve_left hsS₀))) hsS₀
  have h2 : ∑ s ∈ D, f s = ∑ s ∈ S₀ ∪ D, f s := by
    refine Finset.sum_subset Finset.subset_union_right fun s hs hsD ↦ ?_
    by_contra hfs
    exact hsD (Nat.mem_divisors.mpr ⟨dvd_prod_pow_of_mem_factoredNumbers_of_ne_zero hf₁ hmul hB
      (hS₀ s ((Finset.mem_union.mp hs).resolve_right hsD)) hfs, prod_pow_ne_zero hF B⟩)
  rw [h1, ← h2]; exact sum_divisors_prod_pow_eq_prod_Iic hf₁ hmul hF B

theorem sum_factoredNumbers_eq_prod_Iic_of_divisors_subset {A : Type*} [CommSemiring A]
    {f : ℕ → A} (hf₁ : f 1 = 1) (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) {B : ℕ → ℕ}
    (hB : ∀ p ∈ F, ∀ k : ℕ, B p < k → f (p ^ k) = 0) {S₀ : Finset ℕ}
    (hS₀ : ∀ s ∈ S₀, s ∈ Nat.factoredNumbers F) (hdiv : (∏ p ∈ F, p ^ B p).divisors ⊆ S₀) :
    ∑ s ∈ S₀, f s = ∏ p ∈ F, ∑ k ∈ Finset.Iic (B p), f (p ^ k) :=
  sum_factoredNumbers_eq_prod_Iic hf₁ hmul hF hB hS₀ fun s hs hsS₀ ↦ by
    by_contra hfs
    exact hsS₀ (hdiv (Nat.mem_divisors.mpr
      ⟨dvd_prod_pow_of_mem_factoredNumbers_of_ne_zero hf₁ hmul hB hs hfs, prod_pow_ne_zero hF B⟩))

/-- `HasSum` finitary Euler product over `Nat.factoredNumbers F` under prime-power cutoffs. -/
theorem hasSum_factoredNumbers_eq_prod_Iic {A : Type*} [CommSemiring A] [TopologicalSpace A]
    {f : ℕ → A} (hf₁ : f 1 = 1) (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) {B : ℕ → ℕ}
    (hB : ∀ p ∈ F, ∀ k : ℕ, B p < k → f (p ^ k) = 0) :
    HasSum (fun s : Nat.factoredNumbers F ↦ f s)
      (∏ p ∈ F, ∑ k ∈ Finset.Iic (B p), f (p ^ k)) := by
  let D : Finset (Nat.factoredNumbers F) :=
    (∏ p ∈ F, p ^ B p).divisors.attach.map
      ⟨fun (d : (∏ p ∈ F, p ^ B p).divisors) ↦ ⟨d.val, Nat.mem_factoredNumbers_of_dvd
        (prod_pow_mem_factoredNumbers hF B) (Nat.dvd_of_mem_divisors d.property)⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Nat.factoredNumbers F → ℕ) h)⟩
  have hzero : ∀ s : Nat.factoredNumbers F, s ∉ D → f s = 0 := fun s hsD ↦ by
    by_contra hfs
    exact hsD (Finset.mem_map.mpr ⟨⟨s.val, Nat.mem_divisors.mpr
      ⟨dvd_prod_pow_of_mem_factoredNumbers_of_ne_zero hf₁ hmul hB s.property hfs,
        prod_pow_ne_zero hF B⟩⟩, Finset.mem_attach _ _, rfl⟩)
  have hsum_eq : ∑ s ∈ D, f s = ∏ p ∈ F, ∑ k ∈ Finset.Iic (B p), f (p ^ k) := by
    rw [Finset.sum_map]; change ∑ d ∈ (∏ p ∈ F, p ^ B p).divisors.attach, f d.val = _
    rw [Finset.sum_attach (∏ p ∈ F, p ^ B p).divisors (fun d ↦ f d)]
    exact sum_divisors_prod_pow_eq_prod_Iic hf₁ hmul hF B
  rw [← hsum_eq]; exact hasSum_sum_of_ne_finset_zero hzero

/-- `tsum` finitary Euler product over `Nat.factoredNumbers F` under prime-power cutoffs. -/
theorem tsum_factoredNumbers_eq_prod_Iic {A : Type*} [CommSemiring A] [TopologicalSpace A]
    [T2Space A] {f : ℕ → A} (hf₁ : f 1 = 1)
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) {B : ℕ → ℕ}
    (hB : ∀ p ∈ F, ∀ k : ℕ, B p < k → f (p ^ k) = 0) :
    (∑' s : Nat.factoredNumbers F, f s) = ∏ p ∈ F, ∑ k ∈ Finset.Iic (B p), f (p ^ k) :=
  (hasSum_factoredNumbers_eq_prod_Iic hf₁ hmul hF hB).tsum_eq

end FinitaryCutoff

section ConditionalEulerProduct

/-- Exact partial-sum decomposition when `f` vanishes outside `S₀` on `Nat.factoredNumbers F`. -/
theorem sum_Icc_eq_sum_factoredNumbers_mul_coprime {A : Type*} [CommSemiring A]
    {f : ℕ → A} (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) {S₀ : Finset ℕ}
    (hS₀ : ∀ s ∈ S₀, s ∈ Nat.factoredNumbers F)
    (hsupp : ∀ s ∈ Nat.factoredNumbers F, s ∉ S₀ → f s = 0) (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, f q = ∑ s ∈ S₀,
      f s * ∑ r ∈ (Finset.Icc 1 (Q / s)).filter (fun r ↦ ∀ p ∈ F, r.Coprime p), f r := by
  classical
  rw [Nat.sum_Icc_eq_sum_factoredNumbers_mul F hF Q f]
  have hF_sub : F ⊆ (∏ p ∈ F, p).primeFactors := fun p hp ↦
    Nat.mem_primeFactors.mpr ⟨hF p hp, Finset.dvd_prod_of_mem _ hp,
      Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hF q hq).ne_zero⟩
  have hmul_inner : ∀ s ∈ (Finset.Icc 1 Q).filter (· ∈ Nat.factoredNumbers F),
      (∑ r ∈ (Finset.Icc 1 (Q / s)).filter (fun r ↦ ∀ p ∈ F, r.Coprime p), f (s * r)) =
        f s * ∑ r ∈ (Finset.Icc 1 (Q / s)).filter (fun r ↦ ∀ p ∈ F, r.Coprime p), f r := by
    intro s hs; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r hr ↦ hmul <|
      Nat.coprime_of_mem_factoredNumbers
        (Nat.factoredNumbers_mono hF_sub (Finset.mem_filter.mp hs).2)
        (Nat.Coprime.prod_right (Finset.mem_filter.mp hr).2)
  rw [Finset.sum_congr rfl hmul_inner]
  let g : ℕ → A := fun s ↦
    f s * ∑ r ∈ (Finset.Icc 1 (Q / s)).filter (fun r ↦ ∀ p ∈ F, r.Coprime p), f r
  let U := (Finset.Icc 1 Q).filter (· ∈ Nat.factoredNumbers F)
  have hU : ∑ s ∈ U, g s = ∑ s ∈ U ∪ S₀, g s :=
    Finset.sum_subset Finset.subset_union_left fun s hs hsU ↦ by
      have hs_fact := hS₀ s ((Finset.mem_union.mp hs).resolve_left hsU)
      have hgt : Q < s := by
        by_contra! hle
        exact hsU (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hs_fact.1, hle⟩, hs_fact⟩)
      simp [g, Nat.div_eq_of_lt hgt]
  have hS : ∑ s ∈ S₀, g s = ∑ s ∈ U ∪ S₀, g s := Finset.sum_subset Finset.subset_union_right
    fun s hs hsS₀ ↦ by
      simp [g, hsupp s (Finset.mem_filter.mp ((Finset.mem_union.mp hs).resolve_right hsS₀)).2 hsS₀]
  exact hU.trans hS.symm

/-- Conditional Euler product factorization along `Finset.Icc 1 Q` for finitely supported
`f` on `Nat.factoredNumbers F`. -/
theorem tendsto_sum_Icc_of_finite_factoredSupport {A : Type*} [CommSemiring A]
    [TopologicalSpace A] [ContinuousAdd A] [ContinuousMul A]
    {f : ℕ → A} (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) {S₀ : Finset ℕ}
    (hS₀ : ∀ s ∈ S₀, s ∈ Nat.factoredNumbers F)
    (hsupp : ∀ s ∈ Nat.factoredNumbers F, s ∉ S₀ → f s = 0) {L : A}
    (hL : Tendsto (fun N ↦ ∑ r ∈ (Finset.Icc 1 N).filter (fun r ↦ ∀ p ∈ F, r.Coprime p), f r)
      atTop (𝓝 L)) :
    Tendsto (fun Q ↦ ∑ q ∈ Finset.Icc 1 Q, f q) atTop (𝓝 ((∑ s ∈ S₀, f s) * L)) := by
  have h_eq : (fun Q ↦ ∑ q ∈ Finset.Icc 1 Q, f q) = fun Q ↦ ∑ s ∈ S₀,
      f s * ∑ r ∈ (Finset.Icc 1 (Q / s)).filter (fun r ↦ ∀ p ∈ F, r.Coprime p), f r :=
    funext (sum_Icc_eq_sum_factoredNumbers_mul_coprime hmul hF hS₀ hsupp)
  rw [h_eq, Finset.sum_mul]
  exact tendsto_finsetSum S₀ fun s hs ↦
    (hL.comp (Nat.tendsto_div_const_atTop (hS₀ s hs).1)).const_mul _

/-- Conditional Euler product factorization under a prime-power cutoff `B`. -/
theorem tendsto_sum_Icc_of_primePow_cutoff {A : Type*} [CommSemiring A]
    [TopologicalSpace A] [ContinuousAdd A] [ContinuousMul A] {f : ℕ → A} (hf₁ : f 1 = 1)
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) {B : ℕ → ℕ}
    (hB : ∀ p ∈ F, ∀ k : ℕ, B p < k → f (p ^ k) = 0) {L : A}
    (hL : Tendsto (fun N ↦ ∑ r ∈ (Finset.Icc 1 N).filter (fun r ↦ ∀ p ∈ F, r.Coprime p), f r)
      atTop (𝓝 L)) :
    Tendsto (fun Q ↦ ∑ q ∈ Finset.Icc 1 Q, f q) atTop
      (𝓝 ((∏ p ∈ F, ∑ k ∈ Finset.Iic (B p), f (p ^ k)) * L)) := by
  rw [← sum_divisors_prod_pow_eq_prod_Iic hf₁ hmul hF B]
  exact tendsto_sum_Icc_of_finite_factoredSupport hmul hF
    (fun s hs ↦ Nat.mem_factoredNumbers_of_dvd
      (prod_pow_mem_factoredNumbers hF B) (Nat.dvd_of_mem_divisors hs))
    (fun s hs hsS₀ ↦ by
      by_contra hfs
      exact hsS₀ (Nat.mem_divisors.mpr ⟨dvd_prod_pow_of_mem_factoredNumbers_of_ne_zero
        hf₁ hmul hB hs hfs, prod_pow_ne_zero hF B⟩))
    hL

/-- Concrete witness on `ℝ` for `EulerProduct.tendsto_sum_Icc_of_primePow_cutoff` at `F = {2}`. -/
theorem tendsto_sum_Icc_two_cutoff_witness :
    let f : ℕ → ℝ := fun n ↦ if n = 1 then 1 else if n = 2 then 2 else 0
    (∏ p ∈ ({2} : Finset ℕ), ∑ k ∈ Finset.Iic 1, f (p ^ k)) = 3 ∧
      Tendsto
        (fun N ↦ ∑ r ∈ (Finset.Icc 1 N).filter (fun r ↦ ∀ p ∈ ({2} : Finset ℕ), r.Coprime p), f r)
        atTop (𝓝 1) ∧
      Tendsto (fun Q ↦ ∑ q ∈ Finset.Icc 1 Q, f q) atTop (𝓝 3) := by
  intro f
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n hcop
    rcases eq_or_ne m 0 with rfl | hm0; · simp [f]
    rcases eq_or_ne n 0 with rfl | hn0; · simp [f]
    rcases eq_or_ne m 1 with rfl | hm1; · simp [f]
    rcases eq_or_ne n 1 with rfl | hn1; · simp [f]
    have h4 : 4 ≤ m * n := Nat.mul_le_mul (show 2 ≤ m by omega) (show 2 ≤ n by omega)
    rw [show f (m * n) = 0 by simp [f, show m * n ≠ 1 by omega, show m * n ≠ 2 by omega]]
    by_cases hm2 : m = 2
    · subst hm2; simp [f, hn1, show n ≠ 2 from fun h ↦ by subst h; simp at hcop]
    · simp [f, hm1, hm2]
  have hF : ∀ p ∈ ({2} : Finset ℕ), p.Prime := fun p hp ↦
    (Finset.mem_singleton.mp hp) ▸ Nat.prime_two
  have hB : ∀ p ∈ ({2} : Finset ℕ), ∀ k : ℕ, 1 < k → f (p ^ k) = 0 := fun p hp k hk ↦ by
    rw [Finset.mem_singleton.mp hp]
    have h4 : 4 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
    simp only [f, ite_eq_right (show 2 ^ k ≠ 1 by omega), ite_eq_right (show 2 ^ k ≠ 2 by omega)]
  have hfactor : (∏ p ∈ ({2} : Finset ℕ), ∑ k ∈ Finset.Iic 1, f (p ^ k)) = 3 := by
    rw [Finset.prod_singleton, show Finset.Iic 1 = ({0, 1} : Finset ℕ) by decide,
      Finset.sum_pair (by decide)]; simp [f]; norm_num
  have hL : Tendsto
      (fun N ↦ ∑ r ∈ (Finset.Icc 1 N).filter (fun r ↦ ∀ p ∈ ({2} : Finset ℕ), r.Coprime p), f r)
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Finset.sum_eq_single 1]
    · simp [f]
    · intro r hr hr1
      have hrcop := (Finset.mem_filter.mp hr).2 2 (Finset.mem_singleton_self 2)
      simp [f, hr1, show r ≠ 2 from fun h ↦ by subst h; simp at hrcop]
    · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, by simp⟩)).elim
  have hT := tendsto_sum_Icc_of_primePow_cutoff (by simp [f]) hmul hF hB hL
  rw [hfactor, mul_one] at hT; exact ⟨hfactor, hL, hT⟩

end ConditionalEulerProduct

section AbsoluteConvergence

/-- For norm-summable coprime-multiplicative `f : ℕ → R` with `f 1 = 1` and finite prime set `F`,
`f` sums over `Nat.primeSupportSet (F : Set ℕ)` to `∏ p ∈ F, ∑' k : ℕ, f (p ^ k)`. -/
theorem hasSum_primeSupportSet_of_summable {R : Type*} [NormedCommRing R] [CompleteSpace R]
    {f : ℕ → R} (hf₁ : f 1 = 1) (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hsum : Summable (fun n ↦ ‖f n‖)) {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) :
    HasSum (fun s : Nat.primeSupportSet (F : Set ℕ) ↦ f s)
      (∏ p ∈ F, ∑' k : ℕ, f (p ^ k)) := by
  have h_ep := (summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum hf₁ hmul
    (fun {p} hp ↦ hsum.comp_injective (Nat.pow_right_injective hp.one_lt)) F).2
  rw [Finset.filter_true_of_mem hF] at h_ep
  exact (Set.equivOfEq (Nat.primeSupportSet_coe_finset F)).hasSum_iff.mpr h_ep

/-- Variant of `EulerProduct.hasSum_primeSupportSet_of_summable` indexed by `Nat.factoredNumbers F`.
-/
theorem hasSum_factoredNumbers_of_summable {R : Type*} [NormedCommRing R] [CompleteSpace R]
    {f : ℕ → R} (hf₁ : f 1 = 1) (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hsum : Summable (fun n ↦ ‖f n‖)) {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) :
    HasSum (fun s : Nat.factoredNumbers F ↦ f s) (∏ p ∈ F, ∑' k : ℕ, f (p ^ k)) :=
  (Set.equivOfEq (Nat.primeSupportSet_coe_finset F)).symm.hasSum_iff.mpr
    (hasSum_primeSupportSet_of_summable hf₁ hmul hsum hF)

/-- Multiplicative `HasSum` splitting over `Nat.primeSupportSet P` and its prime complement. -/
theorem hasSum_split_of_summable {R : Type*} [NormedCommRing R] [CompleteSpace R]
    {f : ℕ → R} (hf₀ : f 0 = 0) (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hsum : Summable (fun n ↦ ‖f n‖)) (P : Set ℕ) :
    HasSum (fun q : ℕ ↦ f q) ((∑' s : Nat.primeSupportSet P, f s) *
      ∑' r : Nat.primeSupportSet {p : ℕ | p.Prime ∧ p ∉ P}, f r) := by
  have hs_norm : Summable (fun s : Nat.primeSupportSet P ↦ ‖f s‖) := hsum.subtype _
  have hr_norm : Summable (fun r : Nat.primeSupportSet {p : ℕ | p.Prime ∧ p ∉ P} ↦ ‖f r‖) :=
    hsum.subtype _
  have hmul_hasSum :
      HasSum (fun sr : Nat.primeSupportSet P × Nat.primeSupportSet {p : ℕ | p.Prime ∧ p ∉ P} ↦
        f (Nat.primeSupportSetEquiv P sr)) ((∑' s : Nat.primeSupportSet P, f s) *
          ∑' r : Nat.primeSupportSet {p : ℕ | p.Prime ∧ p ∉ P}, f r) := by
    refine (hs_norm.of_norm.hasSum.mul hr_norm.of_norm.hasSum
      (summable_mul_of_summable_norm hs_norm hr_norm)).congr_fun fun sr ↦ ?_
    rw [Nat.primeSupportSetEquiv_apply]
    exact hmul (Nat.coprime_of_mem_primeSupportSet sr.1.property sr.2.property)
  refine (Subtype.val_injective (p := fun n : ℕ ↦ 0 < n) |>.hasSum_iff ?_).mp
    ((Nat.primeSupportSetEquiv P).hasSum_iff.mp hmul_hasSum)
  intro n hn; have hn0 : n = 0 := by by_contra hne; exact hn ⟨⟨n, Nat.pos_of_ne_zero hne⟩, rfl⟩
  exact hn0 ▸ hf₀

/-- Multiplicative `tsum` splitting over `Nat.primeSupportSet P` and its prime complement. -/
theorem tsum_split_of_summable {R : Type*} [NormedCommRing R] [CompleteSpace R]
    {f : ℕ → R} (hf₀ : f 0 = 0) (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hsum : Summable (fun n ↦ ‖f n‖)) (P : Set ℕ) : (∑' n : ℕ, f n) =
      (∑' s : Nat.primeSupportSet P, f s) *
        ∑' r : Nat.primeSupportSet {p : ℕ | p.Prime ∧ p ∉ P}, f r :=
  (hasSum_split_of_summable hf₀ hmul hsum P).tsum_eq

/-- For finite prime set `F`, `f` sums over `ℕ` to the `F`-Euler product times the `F`-coprime
series. -/
theorem hasSum_eq_prod_mul_tsum_primeSupportSet_compl {R : Type*} [NormedCommRing R]
    [CompleteSpace R] {f : ℕ → R} (hf₀ : f 0 = 0) (hf₁ : f 1 = 1)
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hsum : Summable (fun n ↦ ‖f n‖)) {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) :
    HasSum (fun q : ℕ ↦ f q) ((∏ p ∈ F, ∑' k : ℕ, f (p ^ k)) *
      ∑' r : Nat.primeSupportSet {p : ℕ | p.Prime ∧ p ∉ (F : Set ℕ)}, f r) := by
  have h1 := (hasSum_primeSupportSet_of_summable hf₁ hmul hsum hF).tsum_eq
  simpa [h1] using hasSum_split_of_summable hf₀ hmul hsum (F : Set ℕ)

/-- Multiplicative Euler-factor splitting identity for `∑' n : ℕ, f n` over a finite prime set
`F`. -/
theorem tsum_eq_prod_mul_tsum_primeSupportSet_compl {R : Type*} [NormedCommRing R]
    [CompleteSpace R] {f : ℕ → R} (hf₀ : f 0 = 0) (hf₁ : f 1 = 1)
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hsum : Summable (fun n ↦ ‖f n‖)) {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) :
    (∑' n : ℕ, f n) = (∏ p ∈ F, ∑' k : ℕ, f (p ^ k)) *
      ∑' r : Nat.primeSupportSet {p : ℕ | p.Prime ∧ p ∉ (F : Set ℕ)}, f r :=
  (hasSum_eq_prod_mul_tsum_primeSupportSet_compl hf₀ hf₁ hmul hsum hF).tsum_eq

/-- For any `P : Set ℕ`, the partial Euler product over primes `p ∉ P` converges unconditionally to
`∑' r : Nat.primeSupportSet {p | p.Prime ∧ p ∉ P}, f r`. -/
theorem hasProd_compl_primeSupportSet_of_summable {R : Type*} [NormedCommRing R]
    [CompleteSpace R] {f : ℕ → R} (hf₁ : f 1 = 1)
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hsum : Summable (fun n ↦ ‖f n‖)) (P : Set ℕ) :
    HasProd (fun p : {p : Nat.Primes // (p : ℕ) ∉ P} ↦ ∑' k : ℕ, f ((p : ℕ) ^ k))
      (∑' r : Nat.primeSupportSet {p : ℕ | p.Prime ∧ p ∉ P}, f r) := by
  classical
  let Pcomp : Set ℕ := {p : ℕ | p.Prime ∧ p ∉ P}
  let g : ℕ → R := fun n ↦ if n ∈ Nat.primeSupportSet Pcomp then f n else 0
  have hg₀ : g 0 = 0 := ite_eq_right (Nat.zero_notMem_primeSupportSet _)
  have hg₁ : g 1 = 1 := (ite_eq_left (Nat.one_mem_primeSupportSet _)).trans hf₁
  have hg_mul : ∀ {m n : ℕ}, Nat.Coprime m n → g (m * n) = g m * g n := by
    intro m n hcop
    by_cases hm : m ∈ Nat.primeSupportSet Pcomp <;> by_cases hn : n ∈ Nat.primeSupportSet Pcomp
    · simp only [g, ite_eq_left hm, ite_eq_left hn,
        ite_eq_left (Nat.mul_mem_primeSupportSet hm hn), hmul hcop]
    · simp only [g, ite_eq_right (fun h ↦ hn (Nat.mem_primeSupportSet_of_dvd h (dvd_mul_left n m))),
        ite_eq_right hn, mul_zero]
    · simp only [g, ite_eq_right (fun h ↦ hm (Nat.mem_primeSupportSet_of_dvd h
        (dvd_mul_right m n))), ite_eq_right hm, zero_mul]
    · simp only [g, ite_eq_right (fun h ↦ hm (Nat.mem_primeSupportSet_of_dvd h
        (dvd_mul_right m n))), ite_eq_right hm, zero_mul]
  have hg_sum : Summable (fun n ↦ ‖g n‖) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by dsimp only [g]; split_ifs <;> simp) hsum
  have htsum_g : (∑' n : ℕ, g n) = ∑' r : Nat.primeSupportSet Pcomp, f r :=
    HasSum.tsum_eq ((Subtype.val_injective.hasSum_iff (f := g) fun n hn ↦
      ite_eq_right fun h ↦ hn ⟨⟨n, h⟩, rfl⟩).mp
      ((hsum.subtype _).of_norm.hasSum.congr_fun fun r ↦ by
        dsimp only [g, Function.comp_def]; exact ite_eq_left r.property))
  have hep := eulerProduct_hasProd hg₁ hg_mul hg_sum hg₀
  rw [htsum_g] at hep
  refine (hasProd_subtype_iff_mulIndicator (f := fun p : Nat.Primes ↦ ∑' k : ℕ, f ((p : ℕ) ^ k))
    (s := {p : Nat.Primes | (p : ℕ) ∉ P})).mpr (hep.congr_fun fun p ↦ ?_)
  by_cases hpP : (p : ℕ) ∈ P
  · have h_zero : ∀ k : ℕ, k ≠ 0 → g ((p : ℕ) ^ k) = 0 := fun k hk ↦
      ite_eq_right fun hmem ↦ (hmem.2 (p : ℕ) p.property (dvd_pow_self _ hk)).2 hpP
    have hts : (∑' k : ℕ, g ((p : ℕ) ^ k)) = 1 := by rw [tsum_eq_single 0 h_zero, pow_zero, hg₁]
    simp [hpP, hts]
  · have hts : (∑' k : ℕ, g ((p : ℕ) ^ k)) = ∑' k : ℕ, f ((p : ℕ) ^ k) := tsum_congr fun k ↦
      ite_eq_left (Nat.prime_pow_mem_primeSupportSet p.property (⟨p.property,
        hpP⟩ : (p : ℕ) ∈ Pcomp) k)
    simp [hpP, hts]

end AbsoluteConvergence

end EulerProduct
