module

public import PaperLib.NumberTheory.EulerProduct.PrimeSupport
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Set Coprimality, Coprime Factorizations, and Möbius Euler Products

Extends `PaperLib.NumberTheory.EulerProduct.PrimeSupport` with set-wise coprimality
`Nat.CoprimeToSet`, canonical coprime factorization predicates `Nat.IsCoprimeFactorization`, the
order isomorphism `Nat.primeSupportOrderIso` between sets of primes and prime-supported sets,
unconditional convergence and non-vanishing criteria for Möbius Euler products over arbitrary prime
complements, and smooth-number limits for norm-summable coprime-multiplicative series.

## Main declarations

- `Nat.CoprimeToSet`, `Nat.coprimeToSet_def`, `Nat.coprimeToSet_iff`,
  `Nat.coprimeToSet_iff_coprimeToSet_primeSupportSet`,
  `Nat.coprimeToSet_iff_mem_primeSupportSet_compl`, `Nat.coprimeToSet_primeFactors_iff`,
  `Nat.coprimeToSet_coe_finset_iff`, `Nat.five_coprimeToSet_two_nine`,
  `Nat.not_six_coprimeToSet_two_nine`.
- `Nat.IsCoprimeFactorization`, `Nat.isCoprimeFactorization_def`, `Nat.isCoprimeFactorization_iff`,
  `Nat.isCoprimeFactorization_primeSupportSet_compl`,
  `Nat.isCoprimeFactorization_primeSupportSet_iff`, `Nat.primeSupportOrderIso`,
  `Nat.isCoprimeFactorization_primeSupportSet_two_witness`,
  `Nat.not_isCoprimeFactorization_same_two_witness`.
- `EulerProduct.summable_norm_primes_of_summable_mul_moebius`,
  `EulerProduct.summable_norm_primes_compl_of_summable_mul_moebius`,
  `EulerProduct.summable_norm_primes_of_summable_mul_moebius_sq`,
  `EulerProduct.multipliable_one_sub_primes_compl`, `EulerProduct.multipliable_one_sub_primes`,
  `EulerProduct.tprod_one_sub_ne_zero_iff_of_summable_norm`,
  `EulerProduct.hasProd_one_sub_compl_of_summable_mul_moebius`,
  `EulerProduct.tsum_mul_moebius_primeSupportSet_compl_eq_tprod`,
  `EulerProduct.tsum_mul_moebius_eq_tprod`, `EulerProduct.hasSum_smoothNumbers_succ_eq_prod`,
  `EulerProduct.tendsto_tsum_smoothNumbers_succ`,
  `EulerProduct.tendsto_prod_primesBelow_tsum_prime_pow`.

## References

* Mohammed Seddik, *Index, Prime Ideal Factorization in simplest Quartic Fields and counting
  their discriminants*, arXiv:1801.02232 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

section CoprimeToSet

/-- `Nat.CoprimeToSet r S` holds when `r` is coprime to every element `s ∈ S`. -/
def CoprimeToSet (r : ℕ) (S : Set ℕ) : Prop :=
  ∀ s ∈ S, r.Coprime s

theorem coprimeToSet_def (r : ℕ) (S : Set ℕ) :
    CoprimeToSet r S = ∀ s ∈ S, r.Coprime s := rfl

@[simp, grind =]
theorem coprimeToSet_iff {r : ℕ} {S : Set ℕ} :
    CoprimeToSet r S ↔ ∀ s ∈ S, r.Coprime s := Iff.rfl

theorem coprimeToSet_empty (r : ℕ) : CoprimeToSet r ∅ := by simp

theorem one_coprimeToSet (S : Set ℕ) : CoprimeToSet 1 S := by simp

theorem coprimeToSet_mono {r : ℕ} {S T : Set ℕ} (hST : S ⊆ T) (hT : CoprimeToSet r T) :
    CoprimeToSet r S := fun s hs ↦ hT s (hST hs)

theorem mul_coprimeToSet {r₁ r₂ : ℕ} {S : Set ℕ}
    (h₁ : CoprimeToSet r₁ S) (h₂ : CoprimeToSet r₂ S) : CoprimeToSet (r₁ * r₂) S :=
  fun s hs ↦ (h₁ s hs).mul_left (h₂ s hs)

/-- For `P ⊆ {p | p.Prime}`, `r` is coprime to `P` iff `r` is coprime to every element of
`Nat.primeSupportSet P`. -/
theorem coprimeToSet_iff_coprimeToSet_primeSupportSet {r : ℕ} {P : Set ℕ}
    (hP : P ⊆ {p : ℕ | p.Prime}) :
    CoprimeToSet r P ↔ CoprimeToSet r (primeSupportSet P) := by
  refine ⟨fun h s hs ↦ ?_, fun h p hp ↦ ?_⟩
  · refine Nat.coprime_of_dvd fun p hp hpr hps ↦ ?_
    have hcop : r.Coprime p := h p (hs.2 p hp hps)
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpr dvd_rfl)
  · exact h p (pow_one p ▸ prime_pow_mem_primeSupportSet (hP hp) hp 1)

/-- For `P ⊆ {p | p.Prime}` and `0 < r`, `Nat.CoprimeToSet r P` holds iff `r` belongs to
`Nat.primeSupportSet {p | p.Prime ∧ p ∉ P}`. -/
theorem coprimeToSet_iff_mem_primeSupportSet_compl {r : ℕ} {P : Set ℕ}
    (hP : P ⊆ {p : ℕ | p.Prime}) (hr : 0 < r) :
    CoprimeToSet r P ↔ r ∈ primeSupportSet {p : ℕ | p.Prime ∧ p ∉ P} := by
  rw [mem_primeSupportSet_compl_iff_coprime hP, coprimeToSet_iff]
  exact ⟨fun h ↦ ⟨hr, h⟩, fun h ↦ h.2⟩

/-- `Nat.CoprimeToSet r (d.primeFactors : Set ℕ)` holds iff `r.Coprime d` (for `d ≠ 0`). -/
theorem coprimeToSet_primeFactors_iff {r d : ℕ} (hd : d ≠ 0) :
    CoprimeToSet r (d.primeFactors : Set ℕ) ↔ r.Coprime d := by
  refine ⟨fun h ↦ Nat.coprime_of_dvd fun p hp hpr hpd ↦ ?_, fun h p hp ↦ ?_⟩
  · have hcop := h p (Finset.mem_coe.mpr (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd⟩))
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpr dvd_rfl)
  · exact h.coprime_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_coe.mp hp))

/-- For a finite set `F : Finset ℕ`, `Nat.CoprimeToSet r (F : Set ℕ)` iff `∀ p ∈ F, r.Coprime p`. -/
theorem coprimeToSet_coe_finset_iff {r : ℕ} {F : Finset ℕ} :
    CoprimeToSet r (F : Set ℕ) ↔ ∀ p ∈ F, r.Coprime p := by
  simp [coprimeToSet_iff]

/-- Positive witness: `5` is coprime to every element of `{2, 9}`. -/
theorem five_coprimeToSet_two_nine : CoprimeToSet 5 ({2, 9} : Set ℕ) := by
  rintro s (rfl | rfl) <;> decide

/-- Negative witness: `6` is not coprime to `{2, 9}`. -/
theorem not_six_coprimeToSet_two_nine : ¬ CoprimeToSet 6 ({2, 9} : Set ℕ) := by
  intro h; have h2 : Nat.Coprime 6 2 := h 2 (Or.inl rfl); norm_num at h2

end CoprimeToSet

section CoprimeFactorization

/-- `Nat.IsCoprimeFactorization S R` holds when every positive natural number `q` admits a unique
coprime factorization `q = s * r` with `s ∈ S` and `r ∈ R`. -/
def IsCoprimeFactorization (S R : Set ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → ∃! sr : ℕ × ℕ, sr.1 ∈ S ∧ sr.2 ∈ R ∧ sr.1.Coprime sr.2 ∧ sr.1 * sr.2 = q

theorem isCoprimeFactorization_def (S R : Set ℕ) :
    IsCoprimeFactorization S R =
      ∀ q : ℕ, 0 < q →
        ∃! sr : ℕ × ℕ, sr.1 ∈ S ∧ sr.2 ∈ R ∧ sr.1.Coprime sr.2 ∧ sr.1 * sr.2 = q := rfl

@[simp, grind =]
theorem isCoprimeFactorization_iff {S R : Set ℕ} :
    IsCoprimeFactorization S R ↔
      ∀ q : ℕ, 0 < q →
        ∃! sr : ℕ × ℕ, sr.1 ∈ S ∧ sr.2 ∈ R ∧ sr.1.Coprime sr.2 ∧ sr.1 * sr.2 = q := Iff.rfl

theorem isCoprimeFactorization_symm {S R : Set ℕ} (h : IsCoprimeFactorization S R) :
    IsCoprimeFactorization R S := by
  intro q hq
  rcases h q hq with ⟨⟨s, r⟩, ⟨hs, hr, hcop, hmul⟩, huniq⟩
  refine ⟨(r, s), ⟨hr, hs, hcop.symm, mul_comm r s ▸ hmul⟩, ?_⟩
  rintro ⟨r', s'⟩ ⟨hr', hs', hcop', hmul'⟩
  have heq := huniq (s', r') ⟨hs', hr', hcop'.symm, mul_comm s' r' ▸ hmul'⟩
  exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)

/-- For any `P : Set ℕ`, `Nat.primeSupportSet P` and `Nat.primeSupportSet {p | p.Prime ∧ p ∉ P}`
form a coprime factorization of the positive natural numbers. -/
theorem isCoprimeFactorization_primeSupportSet_compl (P : Set ℕ) :
    IsCoprimeFactorization (primeSupportSet P) (primeSupportSet {p : ℕ | p.Prime ∧ p ∉ P}) := by
  intro q hq
  let sp := (primeSupportSetEquiv P).symm ⟨q, hq⟩
  refine ⟨(sp.1.val, sp.2.val),
    ⟨sp.1.property, sp.2.property, coprime_of_mem_primeSupportSet sp.1.property sp.2.property,
      primeSupportSetEquiv_symm_mul P ⟨q, hq⟩⟩, ?_⟩
  rintro ⟨s, r⟩ ⟨hs, hr, _, hmul⟩
  exact Prod.ext
    (eq_primeSupportSetEquiv_symm_fst_of_mul (q := ⟨q, hq⟩) hs hr hmul)
    (eq_primeSupportSetEquiv_symm_snd_of_mul (q := ⟨q, hq⟩) hs hr hmul)

/-- For prime sets `P₁, P₂ ⊆ {p | p.Prime}`, `Nat.primeSupportSet P₁` and `Nat.primeSupportSet P₂`
form a coprime factorization iff `P₁` and `P₂` partition the set of all primes. -/
theorem isCoprimeFactorization_primeSupportSet_iff {P₁ P₂ : Set ℕ}
    (hP₁ : P₁ ⊆ {p : ℕ | p.Prime}) (hP₂ : P₂ ⊆ {p : ℕ | p.Prime}) :
    IsCoprimeFactorization (primeSupportSet P₁) (primeSupportSet P₂) ↔
      Disjoint P₁ P₂ ∧ P₁ ∪ P₂ = {p : ℕ | p.Prime} := by
  constructor
  · intro h
    refine ⟨Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_, Set.Subset.antisymm (Set.union_subset hP₁ hP₂)
      fun p hp ↦ ?_⟩
    · have hpp : p.Prime := hP₁ hp₁
      have hp_mem₁ : p ∈ primeSupportSet P₁ := pow_one p ▸ prime_pow_mem_primeSupportSet hpp hp₁ 1
      have hp_mem₂ : p ∈ primeSupportSet P₂ := pow_one p ▸ prime_pow_mem_primeSupportSet hpp hp₂ 1
      rcases h p hpp.pos with ⟨_, _, huniq⟩
      have h1 := huniq (p, 1) ⟨hp_mem₁, one_mem_primeSupportSet P₂, Nat.coprime_one_right p,
        mul_one p⟩
      have h2 := huniq (1, p) ⟨one_mem_primeSupportSet P₁, hp_mem₂, Nat.coprime_one_left p,
        one_mul p⟩
      exact hpp.ne_one (congrArg Prod.fst (h1.trans h2.symm))
    · rcases h p hp.pos with ⟨⟨s, r⟩, ⟨hs, hr, _, hmul⟩, _⟩
      rcases hp.eq_one_or_self_of_dvd s ⟨r, hmul.symm⟩ with hs1 | hsp
      · rw [hs1, one_mul] at hmul
        exact Or.inr ((mem_primeSupportSet_iff.mp (hmul ▸ hr)).2 p hp dvd_rfl)
      · exact Or.inl ((mem_primeSupportSet_iff.mp (hsp ▸ hs)).2 p hp dvd_rfl)
  · rintro ⟨hdisj, hunion⟩
    have hP₂_eq : P₂ = {p : ℕ | p.Prime ∧ p ∉ P₁} := by
      ext p
      refine ⟨fun hp₂ ↦ ⟨hP₂ hp₂, fun hp₁ ↦ Set.disjoint_left.mp hdisj hp₁ hp₂⟩, fun ⟨hp, hp₁⟩ ↦ ?_⟩
      have hmem : p ∈ P₁ ∪ P₂ := hunion.symm ▸ hp
      exact hmem.resolve_left hp₁
    rw [hP₂_eq]
    exact isCoprimeFactorization_primeSupportSet_compl P₁

/-- Order isomorphism between subsets of primes and prime-supported sets of natural numbers. -/
def primeSupportOrderIso :
    {P : Set ℕ // P ⊆ {p : ℕ | p.Prime}} ≃o
      {S : Set ℕ // ∃ P ⊆ {p : ℕ | p.Prime}, S = primeSupportSet P} where
  toFun P := ⟨primeSupportSet P.val, ⟨P.val, P.property, rfl⟩⟩
  invFun S := ⟨supportPrimes S.val, fun _ hp ↦ (mem_supportPrimes_iff.mp hp).1⟩
  left_inv P := Subtype.ext (supportPrimes_primeSupportSet P.property)
  right_inv := by
    rintro ⟨S, ⟨P, hP, rfl⟩⟩
    exact Subtype.ext (congrArg primeSupportSet (supportPrimes_primeSupportSet hP))
  map_rel_iff' := by
    rintro ⟨P, hP⟩ ⟨Q, hQ⟩
    simp only [Subtype.mk_le_mk]
    refine ⟨fun h p hp ↦ ?_, primeSupportSet_mono⟩
    have hmem : p ∈ primeSupportSet Q :=
      h (pow_one p ▸ prime_pow_mem_primeSupportSet (hP hp) hp 1)
    exact (mem_primeSupportSet_iff.mp hmem).2 p (hP hp) dvd_rfl

@[simp]
theorem primeSupportOrderIso_apply_coe (P : {P : Set ℕ // P ⊆ {p : ℕ | p.Prime}}) :
    (primeSupportOrderIso P : Set ℕ) = primeSupportSet P.val := rfl

@[simp]
theorem primeSupportOrderIso_symm_apply_coe
    (S : {S : Set ℕ // ∃ P ⊆ {p : ℕ | p.Prime}, S = primeSupportSet P}) :
    (primeSupportOrderIso.symm S : Set ℕ) = supportPrimes S.val := rfl

/-- Positive witness: `Nat.primeSupportSet {2}` and its prime complement form a coprime
factorization. -/
theorem isCoprimeFactorization_primeSupportSet_two_witness :
    IsCoprimeFactorization (primeSupportSet {2})
      (primeSupportSet {p : ℕ | p.Prime ∧ p ∉ ({2} : Set ℕ)}) :=
  isCoprimeFactorization_primeSupportSet_compl {2}

/-- Negative witness: `Nat.primeSupportSet {2}` paired with itself is not a coprime factorization
(the prime `2` has two distinct factorizations `2 * 1` and `1 * 2`). -/
theorem not_isCoprimeFactorization_same_two_witness :
    ¬ IsCoprimeFactorization (primeSupportSet {2}) (primeSupportSet {2}) := by
  have hsub : ({2} : Set ℕ) ⊆ {p : ℕ | p.Prime} := fun p hp ↦ by
    rw [Set.mem_singleton_iff] at hp; exact hp ▸ Nat.prime_two
  rw [isCoprimeFactorization_primeSupportSet_iff hsub hsub]
  rintro ⟨hdisj, _⟩
  exact Set.disjoint_left.mp hdisj (Set.mem_singleton 2) (Set.mem_singleton 2)

end CoprimeFactorization

end Nat

namespace EulerProduct

open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction.Moebius

section MoebiusEulerProduct

/-- For any `G : ℕ → ℂ` such that `q ↦ ‖G q * μ q‖` is summable, `p ↦ ‖G p‖` is summable over
all primes `Nat.Primes`. -/
theorem summable_norm_primes_of_summable_mul_moebius {G : ℕ → ℂ}
    (hsum : Summable (fun q : ℕ ↦ ‖G q * (μ q : ℂ)‖)) :
    Summable (fun p : Nat.Primes ↦ ‖G p‖) := by
  have hsub : Summable (fun p : Nat.Primes ↦ ‖G (p : ℕ) * (μ (p : ℕ) : ℂ)‖) :=
    hsum.comp_injective Subtype.val_injective
  refine hsub.congr fun p ↦ ?_
  rw [ArithmeticFunction.moebius_apply_prime p.property, Int.cast_neg, Int.cast_one, mul_neg,
      mul_one,
    norm_neg]

/-- For any `P : Set ℕ` and `G : ℕ → ℂ` with `q ↦ ‖G q * μ q‖` summable, `p ↦ ‖G p‖` is summable
over primes `p ∉ P`. -/
theorem summable_norm_primes_compl_of_summable_mul_moebius {G : ℕ → ℂ}
    (hsum : Summable (fun q : ℕ ↦ ‖G q * (μ q : ℂ)‖)) (P : Set ℕ) :
    Summable (fun p : {p : Nat.Primes // (p : ℕ) ∉ P} ↦ ‖G p.val‖) :=
  (summable_norm_primes_of_summable_mul_moebius hsum).comp_injective Subtype.val_injective

/-- Variant of `EulerProduct.summable_norm_primes_of_summable_mul_moebius` starting from
`Summable (fun q : ℕ ↦ ‖G q‖ * ((μ q : ℤ) ^ 2 : ℝ))`. -/
theorem summable_norm_primes_of_summable_mul_moebius_sq {G : ℕ → ℂ}
    (hsum : Summable (fun q : ℕ ↦ ‖G q‖ * ((μ q : ℤ) ^ 2 : ℝ))) :
    Summable (fun p : Nat.Primes ↦ ‖G p‖) := by
  refine summable_norm_primes_of_summable_mul_moebius (hsum.congr fun q ↦ ?_)
  rw [norm_mul, Complex.norm_intCast]
  rcases ArithmeticFunction.moebius_eq_or q with h | h | h <;> simp [h]

/-- For any `P : Set ℕ` and `G : ℕ → ℂ` with `q ↦ ‖G q * μ q‖` summable, the infinite product
`∏' p : {p : Nat.Primes // (p : ℕ) ∉ P}, (1 - G p)` converges unconditionally. -/
theorem multipliable_one_sub_primes_compl {G : ℕ → ℂ}
    (hsum : Summable (fun q : ℕ ↦ ‖G q * (μ q : ℂ)‖)) (P : Set ℕ) :
    Multipliable (fun p : {p : Nat.Primes // (p : ℕ) ∉ P} ↦ 1 - G p.val) :=
  multipliable_one_sub_of_summable (summable_norm_primes_compl_of_summable_mul_moebius hsum P)

/-- For any `G : ℕ → ℂ` with `q ↦ ‖G q * μ q‖` summable, the infinite product
`∏' p : Nat.Primes, (1 - G p)` converges unconditionally. -/
theorem multipliable_one_sub_primes {G : ℕ → ℂ}
    (hsum : Summable (fun q : ℕ ↦ ‖G q * (μ q : ℂ)‖)) :
    Multipliable (fun p : Nat.Primes ↦ 1 - G p) :=
  multipliable_one_sub_of_summable (summable_norm_primes_of_summable_mul_moebius hsum)

/-- For any norm-summable family `f : ι → ℂ`, the infinite product `∏' i, (1 - f i)` is nonzero
if and only if every factor `1 - f i` is nonzero (equivalently `∀ i, f i ≠ 1`). -/
theorem tprod_one_sub_ne_zero_iff_of_summable_norm {ι : Type*} {f : ι → ℂ}
    (hsum : Summable (fun i ↦ ‖f i‖)) :
    (∏' i : ι, (1 - f i)) ≠ 0 ↔ ∀ i : ι, f i ≠ 1 := by
  constructor
  · intro hne i hi
    apply hne
    exact tprod_of_exists_eq_zero ⟨i, by rw [hi, sub_self]⟩
  · intro hne
    have hneg_sum : Summable (fun i ↦ ‖-f i‖) := by simpa using hsum
    have hfac : ∀ i : ι, 1 + (-f i) ≠ 0 := fun i ↦ by
      rw [← sub_eq_add_neg, sub_ne_zero]; exact (hne i).symm
    simpa [← sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable hfac hneg_sum

private lemma tsum_mul_moebius_prime_pow {G : ℕ → ℂ} (hG₁ : G 1 = 1) (p : Nat.Primes) :
    (∑' k : ℕ, G ((p : ℕ) ^ k) * (μ ((p : ℕ) ^ k) : ℂ)) = 1 - G p := by
  have hzero : ∀ k : ℕ, k ∉ ({0, 1} : Finset ℕ) → G ((p : ℕ) ^ k) * (μ ((p : ℕ) ^ k) : ℂ) = 0 := by
    intro k hk
    have hk0 : k ≠ 0 := fun h ↦ hk (by simp [h])
    have hk1 : k ≠ 1 := fun h ↦ hk (by simp [h])
    rw [ArithmeticFunction.moebius_apply_prime_pow p.property hk0, ite_eq_right hk1, Int.cast_zero,
      mul_zero]
  rw [tsum_eq_sum hzero, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one, hG₁,
    ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime p.property]
  simp [sub_eq_add_neg]

private lemma mul_moebius_coprime {G : ℕ → ℂ}
    (hGmul : ∀ {m n : ℕ}, 0 < m → 0 < n → m.Coprime n → G (m * n) = G m * G n)
    {m n : ℕ} (hcop : m.Coprime n) :
    G (m * n) * (μ (m * n) : ℂ) = (G m * (μ m : ℂ)) * (G n * (μ n : ℂ)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [hGmul (Nat.pos_of_ne_zero hm0) (Nat.pos_of_ne_zero hn0) hcop,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul]
  ring

/-- Möbius Euler product (`HasProd` form) over the prime complement of an arbitrary `P : Set ℕ`. -/
theorem hasProd_one_sub_compl_of_summable_mul_moebius {G : ℕ → ℂ}
    (hG₁ : G 1 = 1)
    (hGmul : ∀ {m n : ℕ}, 0 < m → 0 < n → m.Coprime n → G (m * n) = G m * G n)
    (hsum : Summable (fun q : ℕ ↦ ‖G q * (μ q : ℂ)‖)) (P : Set ℕ) :
    HasProd (fun p : {p : Nat.Primes // (p : ℕ) ∉ P} ↦ 1 - G p.val)
      (∑' r : Nat.primeSupportSet {p : ℕ | p.Prime ∧ p ∉ P}, G r * (μ r : ℂ)) := by
  have hf₁ : G 1 * (μ 1 : ℂ) = 1 := by simp [hG₁]
  have hep := hasProd_compl_primeSupportSet_of_summable
    (f := fun q : ℕ ↦ G q * (μ q : ℂ)) hf₁ (mul_moebius_coprime hGmul) hsum P
  exact hep.congr_fun fun p ↦ (tsum_mul_moebius_prime_pow hG₁ p.val).symm

/-- Möbius Euler product (`tsum = tprod` form) over the prime complement of an arbitrary
`P : Set ℕ`. -/
theorem tsum_mul_moebius_primeSupportSet_compl_eq_tprod {G : ℕ → ℂ}
    (hG₁ : G 1 = 1)
    (hGmul : ∀ {m n : ℕ}, 0 < m → 0 < n → m.Coprime n → G (m * n) = G m * G n)
    (hsum : Summable (fun q : ℕ ↦ ‖G q * (μ q : ℂ)‖)) (P : Set ℕ) :
    (∑' r : Nat.primeSupportSet {p : ℕ | p.Prime ∧ p ∉ P}, G r * (μ r : ℂ)) =
      ∏' p : {p : Nat.Primes // (p : ℕ) ∉ P}, (1 - G p.val) :=
  (hasProd_one_sub_compl_of_summable_mul_moebius hG₁ hGmul hsum P).tprod_eq.symm

/-- Full-`ℕ` Möbius Euler product identity:
`∑' q : ℕ, G q * μ q = ∏' p : Nat.Primes, (1 - G p)`. -/
theorem tsum_mul_moebius_eq_tprod {G : ℕ → ℂ}
    (hG₁ : G 1 = 1)
    (hGmul : ∀ {m n : ℕ}, 0 < m → 0 < n → m.Coprime n → G (m * n) = G m * G n)
    (hsum : Summable (fun q : ℕ ↦ ‖G q * (μ q : ℂ)‖)) :
    (∑' q : ℕ, G q * (μ q : ℂ)) = ∏' p : Nat.Primes, (1 - G p) := by
  have hf₀ : G 0 * (μ 0 : ℂ) = 0 := by simp
  have hf₁ : G 1 * (μ 1 : ℂ) = 1 := by simp [hG₁]
  have hep := eulerProduct_hasProd (f := fun q : ℕ ↦ G q * (μ q : ℂ))
    hf₁ (mul_moebius_coprime hGmul) hsum hf₀
  exact (hep.congr_fun fun p ↦ (tsum_mul_moebius_prime_pow hG₁ p).symm).tprod_eq.symm

end MoebiusEulerProduct

section SmoothNumberLimit

/-- For a norm-summable coprime-multiplicative function `f : ℕ → R` with `f 1 = 1`, the sum over
`(Q + 1)`-smooth numbers equals the finite Euler product over primes `p ≤ Q`. -/
theorem hasSum_smoothNumbers_succ_eq_prod {R : Type*} [NormedCommRing R] [CompleteSpace R]
    {f : ℕ → R} (hf₁ : f 1 = 1)
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hsum : Summable (fun n ↦ ‖f n‖)) (Q : ℕ) :
    HasSum (fun s : Nat.smoothNumbers (Q + 1) ↦ f s)
      (∏ p ∈ Nat.primesBelow (Q + 1), ∑' k : ℕ, f (p ^ k)) :=
  (summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hf₁ hmul
    (fun {_} hp ↦ hsum.comp_injective (Nat.pow_right_injective hp.one_lt)) (Q + 1)).2

/-- For a norm-summable function `f : ℕ → R` with `f 0 = 0`, the sums over `(Q + 1)`-smooth
numbers converge to `∑' n : ℕ, f n` as `Q → ∞`. -/
theorem tendsto_tsum_smoothNumbers_succ {R : Type*} [NormedCommRing R] [CompleteSpace R]
    {f : ℕ → R} (hf₀ : f 0 = 0) (hsum : Summable (fun n ↦ ‖f n‖)) :
    Tendsto (fun Q : ℕ ↦ ∑' s : Nat.smoothNumbers (Q + 1), f s) atTop (𝓝 (∑' n : ℕ, f n)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := norm_tsum_smoothNumbers_sub_tsum_lt hsum.of_norm hf₀ hε
  refine ⟨N₀, fun Q hQ ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  exact hN₀ (Q + 1) (hQ.trans (Nat.le_succ Q))

/-- For a norm-summable coprime-multiplicative function `f : ℕ → R` with `f 0 = 0` and `f 1 = 1`,
the finite Euler products over `Nat.primesBelow (Q + 1)` converge to `∑' n : ℕ, f n` as `Q → ∞`. -/
theorem tendsto_prod_primesBelow_tsum_prime_pow {R : Type*} [NormedCommRing R] [CompleteSpace R]
    {f : ℕ → R} (hf₀ : f 0 = 0) (hf₁ : f 1 = 1)
    (hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hsum : Summable (fun n ↦ ‖f n‖)) :
    Tendsto (fun Q : ℕ ↦ ∏ p ∈ Nat.primesBelow (Q + 1), ∑' k : ℕ, f (p ^ k))
      atTop (𝓝 (∑' n : ℕ, f n)) := by
  refine (tendsto_tsum_smoothNumbers_succ hf₀ hsum).congr fun Q ↦ ?_
  exact (hasSum_smoothNumbers_succ_eq_prod hf₁ hmul hsum Q).tsum_eq

end SmoothNumberLimit

end EulerProduct
