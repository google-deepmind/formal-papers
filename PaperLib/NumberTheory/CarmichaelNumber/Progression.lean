/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
public import Mathlib.NumberTheory.CarmichaelNumber

/-!
# Carmichael Numbers in Arithmetic Progressions and Exceptional-Modulus Interfaces

This module develops reusable infrastructure for Carmichael numbers in arithmetic progressions
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Residue-class counting**: scoped computable decidability of `Nat.IsCarmichael` via Korselt's
   criterion, finite sets `PaperLib.Nat.carmichaelInAPFinset` and counts
   `PaperLib.Nat.carmichaelCountMod`, congruence and monotonicity API, and minimality of `561`.
2. **Korselt subset-product criterion and prime-product injectivity**:
   `PaperLib.Nat.isCarmichael_prod_of_prime_of_dvd` and `PaperLib.Nat.eq_of_prod_prime_eq`.
3. **Carmichael residue-class exponent**: `PaperLib.Real.carmichaelResidueExponent` together with
   its boundary values, left monotonicity, and joint continuity on `[0, ∞) × [0, 1]`.
4. **Banks--Pomerance conjecture and Korselt progression obstructions**:
   `PaperLib.Nat.BanksPomeranceConjecture`, necessity of `Nat.Coprime (Nat.gcd a M) (2 * φ(gcd))`,
   and the general prime-shift congruence obstruction `a ≡ 1 [MOD gcd(M, p - 1)]`.
5. **Exceptional-modulus prime distribution interface**:
   `PaperLib.Nat.HasExceptionalModulusPrimes`, its antitonicity in `B`, unconditional `B = 0` and
   polylogarithmic Siegel--Walfisz base cases, and coprimality and `B ≥ 1` sharpness bounds.

## Main definitions

- `PaperLib.Nat.instDecidablePredIsCarmichael`, `PaperLib.Nat.carmichaelInAPFinset`,
  `PaperLib.Nat.carmichaelCountMod`.
- `PaperLib.Real.carmichaelResidueExponent`.
- `PaperLib.Nat.BanksPomeranceConjecture`, `PaperLib.Nat.HasExceptionalModulusPrimes`.

## Main results

- `PaperLib.Nat.mem_carmichaelInAPFinset_iff`, `PaperLib.Nat.carmichaelInAPFinset_congr`,
  `PaperLib.Nat.carmichaelCountMod_congr`, `PaperLib.Nat.carmichaelInAPFinset_mod`,
  `PaperLib.Nat.carmichaelCountMod_mod`, `PaperLib.Nat.carmichaelInAPFinset_mod_one`,
  `PaperLib.Nat.carmichaelCountMod_mod_one`, `PaperLib.Nat.carmichaelInAPFinset_mono`,
  `PaperLib.Nat.carmichaelCountMod_mono`,
  `PaperLib.Nat.carmichaelCountMod_eq_zero_of_lt_modulus_of_eq_one`.
- `PaperLib.Nat.isCarmichael_prod_of_prime_of_dvd`, `PaperLib.Nat.eq_of_prod_prime_eq`.
- `PaperLib.Nat.carmichaelInAPFinset_eq_empty_of_lt_561`,
  `PaperLib.Nat.carmichaelCountMod_eq_zero_of_lt_561`.
- `PaperLib.Real.carmichaelResidueExponent_zero_left`,
  `PaperLib.Real.carmichaelResidueExponent_zero_right`,
  `PaperLib.Real.carmichaelResidueExponent_mono_left`,
  `PaperLib.Real.continuousOn_carmichaelResidueExponent`.
- `PaperLib.Nat.coprime_gcd_two_mul_totient_of_isCarmichael_of_modEq`,
  `PaperLib.Nat.modEq_one_gcd_prime_sub_one_of_isCarmichael_of_modEq`.
- `PaperLib.Nat.HasExceptionalModulusPrimes.mono`, `PaperLib.Nat.hasExceptionalModulusPrimes_zero`,
  `PaperLib.Nat.exists_primesMod_gt_half_of_le_log_rpow`,
  `PaperLib.Nat.exists_primesMod_gt_half_of_le_log_rpow_of_rpow_le`,
  `PaperLib.Nat.card_primesMod_le_one_of_one_lt_gcd`,
  `PaperLib.Nat.not_hasExceptionalModulusPrimes_of_one_le`.

## References

- W. R. Alford, A. Granville, and C. Pomerance, *There are infinitely many Carmichael numbers*,
  Ann. of Math. (2) **139** (1994), no. 3, 703--722, DOI: 10.2307/2118576.
- W. D. Banks and C. Pomerance, *On Carmichael numbers in arithmetic progressions*,
  J. Aust. Math. Soc. **88** (2010), no. 3, 313--321, DOI: 10.1017/S1446788710000169.
- R. K. Guy, *Unsolved Problems in Number Theory*, Springer, 1981,
  DOI: 10.1007/978-1-4757-1738-9.
* Carl Pomerance, *A note on Carmichael numbers in residue classes*, arXiv:2101.09906 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace PaperLib

namespace Nat

/-! ### Carmichael numbers in residue classes -/

/-- Computable decidability of `Nat.IsCarmichael` via Korselt's prime-factor criterion, scoped to
`PaperLib.Nat`. -/
scoped instance instDecidablePredIsCarmichael : DecidablePred _root_.Nat.IsCarmichael := fun _ ↦
  decidable_of_iff _ _root_.Nat.isCarmichael_iff_korselt_primeFactorsList.symm

/-- Finite set of Carmichael numbers $n \le \lfloor X \rfloor_+$ satisfying
$n \equiv a \pmod M$. -/
noncomputable def carmichaelInAPFinset (a M : ℕ) (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter fun n ↦ n.IsCarmichael ∧ n ≡ a [MOD M]

/-- Definitional equation for `PaperLib.Nat.carmichaelInAPFinset`. -/
theorem carmichaelInAPFinset_def (a M : ℕ) (X : ℝ) :
    carmichaelInAPFinset a M X =
      (Finset.Icc 1 ⌊X⌋₊).filter fun n ↦ n.IsCarmichael ∧ n ≡ a [MOD M] := by rfl

/-- Counting function $C(X; M, a)$ of Carmichael numbers $n \le X$ satisfying
$n \equiv a \pmod M$. -/
noncomputable def carmichaelCountMod (a M : ℕ) (X : ℝ) : ℕ :=
  (carmichaelInAPFinset a M X).card

/-- Definitional equation for `PaperLib.Nat.carmichaelCountMod`. -/
theorem carmichaelCountMod_def (a M : ℕ) (X : ℝ) :
    carmichaelCountMod a M X = (carmichaelInAPFinset a M X).card := by rfl

/-- Real-threshold membership characterization of `PaperLib.Nat.carmichaelInAPFinset`, valid for
all $a, M, n \in \mathbb{N}$ and all $X \in \mathbb{R}$. -/
@[grind =]
theorem mem_carmichaelInAPFinset_iff {a M : ℕ} {X : ℝ} {n : ℕ} :
    n ∈ carmichaelInAPFinset a M X ↔ n.IsCarmichael ∧ (n : ℝ) ≤ X ∧ n ≡ a [MOD M] := by
  rw [carmichaelInAPFinset_def, mem_filter, mem_Icc]
  refine ⟨fun ⟨⟨_, hle⟩, hc, hm⟩ ↦ ⟨hc, ?_, hm⟩, fun ⟨hc, hle, hm⟩ ↦ ⟨⟨?_, ?_⟩, hc, hm⟩⟩
  · by_cases hX : 0 ≤ X
    · exact (_root_.Nat.le_floor_iff hX).mp hle
    · rw [_root_.Nat.floor_of_nonpos (not_le.mp hX).le] at hle
      exact absurd hle (by have := hc.two_lt; omega)
  · have := hc.two_lt; omega
  · exact _root_.Nat.le_floor hle

/-- Congruence invariance of `PaperLib.Nat.carmichaelInAPFinset` in the residue parameter $a$. -/
theorem carmichaelInAPFinset_congr {a₁ a₂ M : ℕ} (ha : a₁ ≡ a₂ [MOD M]) (X : ℝ) :
    carmichaelInAPFinset a₁ M X = carmichaelInAPFinset a₂ M X := by
  ext n; simp only [mem_carmichaelInAPFinset_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨(·.trans ha), (·.trans ha.symm)⟩

/-- Congruence invariance of `PaperLib.Nat.carmichaelCountMod` in the residue parameter $a$. -/
theorem carmichaelCountMod_congr {a₁ a₂ M : ℕ} (ha : a₁ ≡ a₂ [MOD M]) (X : ℝ) :
    carmichaelCountMod a₁ M X = carmichaelCountMod a₂ M X := by
  rw [carmichaelCountMod_def, carmichaelCountMod_def, carmichaelInAPFinset_congr ha X]

/-- Reducing the residue modulo $M$ preserves `PaperLib.Nat.carmichaelInAPFinset`. -/
@[simp] theorem carmichaelInAPFinset_mod (a M : ℕ) (X : ℝ) :
    carmichaelInAPFinset (a % M) M X = carmichaelInAPFinset a M X :=
  carmichaelInAPFinset_congr (_root_.Nat.mod_modEq a M) X

/-- Reducing the residue modulo $M$ preserves `PaperLib.Nat.carmichaelCountMod`. -/
@[simp] theorem carmichaelCountMod_mod (a M : ℕ) (X : ℝ) :
    carmichaelCountMod (a % M) M X = carmichaelCountMod a M X :=
  carmichaelCountMod_congr (_root_.Nat.mod_modEq a M) X

/-- At modulus $M = 1$, `PaperLib.Nat.carmichaelInAPFinset` filters `Finset.Icc 1 ⌊X⌋₊` by
`Nat.IsCarmichael`. -/
@[simp] theorem carmichaelInAPFinset_mod_one (a : ℕ) (X : ℝ) :
    carmichaelInAPFinset a 1 X = (Finset.Icc 1 ⌊X⌋₊).filter _root_.Nat.IsCarmichael := by
  ext n; simp only [carmichaelInAPFinset_def, mem_filter, _root_.Nat.modEq_one, and_true]

/-- At modulus $M = 1$, `PaperLib.Nat.carmichaelCountMod` counts all Carmichael numbers in
`Finset.Icc 1 ⌊X⌋₊`. -/
@[simp] theorem carmichaelCountMod_mod_one (a : ℕ) (X : ℝ) :
    carmichaelCountMod a 1 X = ((Finset.Icc 1 ⌊X⌋₊).filter _root_.Nat.IsCarmichael).card := by
  rw [carmichaelCountMod_def, carmichaelInAPFinset_mod_one]

/-- Monotonicity of `PaperLib.Nat.carmichaelInAPFinset` in the real cutoff $X$. -/
@[gcongr]
theorem carmichaelInAPFinset_mono {a M : ℕ} {X₁ X₂ : ℝ} (hX : X₁ ≤ X₂) :
    carmichaelInAPFinset a M X₁ ⊆ carmichaelInAPFinset a M X₂ := fun _ hn ↦ by
  rcases mem_carmichaelInAPFinset_iff.mp hn with ⟨hc, hle, hm⟩
  exact mem_carmichaelInAPFinset_iff.mpr ⟨hc, hle.trans hX, hm⟩

/-- Monotonicity of `PaperLib.Nat.carmichaelCountMod` in the real cutoff $X$. -/
@[gcongr]
theorem carmichaelCountMod_mono {a M : ℕ} {X₁ X₂ : ℝ} (hX : X₁ ≤ X₂) :
    carmichaelCountMod a M X₁ ≤ carmichaelCountMod a M X₂ :=
  Finset.card_le_card (carmichaelInAPFinset_mono hX)

/-- For $X < M$, there are no Carmichael numbers $n \le X$ satisfying $n \equiv 1 \pmod M$, since
every Carmichael number exceeds $2$ and the least positive representative of $1 \pmod M$ is $1$. -/
theorem carmichaelCountMod_eq_zero_of_lt_modulus_of_eq_one {M : ℕ} {X : ℝ} (hX : X < M) :
    carmichaelCountMod 1 M X = 0 := by
  rw [carmichaelCountMod_def, Finset.card_eq_zero, eq_empty_iff_forall_notMem]
  intro n hn; rcases mem_carmichaelInAPFinset_iff.mp hn with ⟨hc, hle, hmod⟩
  have hn2 : 2 < n := hc.two_lt
  have hnM : n < M := by exact_mod_cast hle.trans_lt hX
  have heq : n % M = 1 % M := hmod
  rw [_root_.Nat.mod_eq_of_lt hnM, _root_.Nat.mod_eq_of_lt (by omega : 1 < M)] at heq; omega

/-! ### Korselt subset-product criterion and prime-product injectivity -/

private lemma exists_mem_dvd_of_prime_dvd_prod {S : Finset ℕ} {f : ℕ → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ x ∈ S, f x) : ∃ x ∈ S, p ∣ f x := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [prod_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, mem_insert_self a s, hpa⟩
    · obtain ⟨x, hxs, hpx⟩ := ih hps; exact ⟨x, mem_insert_of_mem hxs, hpx⟩

private lemma mem_of_prime_dvd_prod_primes {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime) {q : ℕ}
    (hq : q.Prime) (hdvd : q ∣ ∏ p ∈ S, p) : q ∈ S := by
  obtain ⟨p, hpS, hqp⟩ := exists_mem_dvd_of_prime_dvd_prod hq hdvd
  rwa [(_root_.Nat.prime_dvd_prime_iff_eq hq (hprime p hpS)).mp hqp]

/-- Korselt subset-product criterion: if $S$ is a finite set of at least two primes such that
$p - 1 \mid m$ for every $p \in S$ and $\prod_{p \in S} p \equiv 1 \pmod m$, then
$\prod_{p \in S} p$ is a Carmichael number. -/
theorem isCarmichael_prod_of_prime_of_dvd {S : Finset ℕ} {m : ℕ} (hcard : 2 ≤ S.card)
    (hprime : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p - 1 ∣ m)
    (hmod : (∏ p ∈ S, p) ≡ 1 [MOD m]) :
    (∏ p ∈ S, p).IsCarmichael := by
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hp₂_er : p₂ ∈ S.erase p₁ := mem_erase.mpr ⟨hne.symm, hp₂⟩
  have hrest_ge1 : 1 ≤ ∏ q ∈ (S.erase p₁).erase p₂, q :=
    Finset.one_le_prod fun q hq ↦ (hprime q (mem_of_mem_erase (mem_of_mem_erase hq))).one_le
  have hdecomp : ∏ p ∈ S, p = p₁ * (p₂ * ∏ q ∈ (S.erase p₁).erase p₂, q) := by
    rw [← prod_erase_mul _ _ hp₁, ← prod_erase_mul _ _ hp₂_er]; ring
  have h4_le : 4 ≤ ∏ p ∈ S, p := by
    rw [hdecomp]
    exact _root_.Nat.mul_le_mul (hprime p₁ hp₁).two_le
      (_root_.Nat.mul_le_mul (hprime p₂ hp₂).two_le hrest_ge1)
  rw [_root_.Nat.isCarmichael_iff_korselt]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro hpr
    rcases hpr.eq_one_or_self_of_dvd p₁ (dvd_prod_of_mem _ hp₁) with h1 | hself
    · exact (hprime p₁ hp₁).ne_one h1
    · have hp₁_pos : 0 < p₁ := (hprime p₁ hp₁).pos
      have hmul2 : p₁ * 2 ≤ p₁ * (p₂ * ∏ q ∈ (S.erase p₁).erase p₂, q) :=
        _root_.Nat.mul_le_mul_left p₁ (_root_.Nat.mul_le_mul (hprime p₂ hp₂).two_le hrest_ge1)
      rw [← hdecomp, ← hself] at hmul2; omega
  · refine _root_.Nat.squarefree_iff_prime_squarefree.mpr fun q hq hqq ↦ ?_
    have hqS : q ∈ S := mem_of_prime_dvd_prod_primes hprime hq ((dvd_mul_left q q).trans hqq)
    rw [← prod_erase_mul _ _ hqS, mul_dvd_mul_iff_right hq.ne_zero] at hqq
    exact (notMem_erase q S)
      (mem_of_prime_dvd_prod_primes (fun p hp ↦ hprime p (mem_of_mem_erase hp)) hq hqq)
  · intro q hq hqn
    have hqS : q ∈ S := mem_of_prime_dvd_prod_primes hprime hq hqn
    exact (hdvd q hqS).trans
      ((_root_.Nat.modEq_iff_dvd' (by omega : 1 ≤ ∏ p ∈ S, p)).mp hmod.symm)

/-- Distinct finite sets of primes have distinct products: the product map
$S \mapsto \prod_{p \in S} p$ is injective on finite sets of primes. -/
theorem eq_of_prod_prime_eq {S₁ S₂ : Finset ℕ} (h₁ : ∀ p ∈ S₁, p.Prime)
    (h₂ : ∀ p ∈ S₂, p.Prime) (hprod : ∏ p ∈ S₁, p = ∏ p ∈ S₂, p) :
    S₁ = S₂ := by
  refine Subset.antisymm (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · exact mem_of_prime_dvd_prod_primes h₂ (h₁ p hp) (hprod ▸ dvd_prod_of_mem _ hp)
  · exact mem_of_prime_dvd_prod_primes h₁ (h₂ p hp) (hprod.symm ▸ dvd_prod_of_mem _ hp)

/-! ### Least Carmichael number $561$ -/

private lemma dvd_mul_sub_one_of_dvd_triple {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hdvd : r - 1 ∣ p * q * r - 1) : r - 1 ∣ p * q - 1 := by
  have hpq : 1 ≤ p * q := _root_.Nat.mul_pos hp hq
  have hpqr : 1 ≤ p * q * r := _root_.Nat.mul_pos hpq hr
  have heq : p * q * r - 1 = (r - 1) * (p * q) + (p * q - 1) := by zify [hpq, hr, hpqr]; ring
  rw [heq] at hdvd; exact (_root_.Nat.dvd_add_right ⟨p * q, rfl⟩).mp hdvd

private lemma no_korselt_triple_lt_561 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqr : q < r) (hlt : p * q * r < 561)
    (hdq : q - 1 ∣ p * q * r - 1) (hdr : r - 1 ∣ p * q * r - 1) : False := by
  have hdr' : r - 1 ∣ p * q - 1 := dvd_mul_sub_one_of_dvd_triple hp.one_le hq.one_le hr.one_le hdr
  have hp7 : p ≤ 7 := by
    by_contra hp8
    have : 8 * 9 * 10 ≤ p * q * r :=
      _root_.Nat.mul_le_mul (_root_.Nat.mul_le_mul (by omega) (by omega)) (by omega)
    omega
  have hp_mem : p ∈ ({3, 5, 7} : Finset ℕ) :=
    (by decide : ∀ x ∈ Icc 3 7, x.Prime → x ∈ ({3, 5, 7} : Finset ℕ)) p (mem_Icc.mpr ⟨hp3, hp7⟩) hp
  rcases mem_insert.mp hp_mem with rfl | hp_rest
  · have hq13 : q ≤ 13 := by nlinarith
    have hq_mem : q ∈ ({5, 7, 11, 13} : Finset ℕ) :=
      (by decide : ∀ x ∈ Icc 4 13, x.Prime → x ∈ ({5, 7, 11, 13} : Finset ℕ)) q
        (mem_Icc.mpr ⟨by omega, hq13⟩) hq
    rcases mem_insert.mp hq_mem with rfl | hq_r1
    · have hr15 : r ≤ 15 := by have := _root_.Nat.le_of_dvd (by omega) hdr'; omega
      exact (by decide : ∀ x ∈ Icc 6 15, ¬ (x.Prime ∧ x - 1 ∣ 14)) r
        (mem_Icc.mpr ⟨by omega, hr15⟩) ⟨hr, hdr'⟩
    · rcases mem_insert.mp hq_r1 with rfl | hq_r2
      · have hr21 : r ≤ 21 := by have := _root_.Nat.le_of_dvd (by omega) hdr'; omega
        exact (by decide : ∀ x ∈ Icc 8 21, ¬ (x.Prime ∧ 6 ∣ 21 * x - 1 ∧ x - 1 ∣ 20)) r
          (mem_Icc.mpr ⟨by omega, hr21⟩) ⟨hr, hdq, hdr'⟩
      · rcases mem_insert.mp hq_r2 with rfl | hq_r3
        · have hr16 : r ≤ 16 := by omega
          exact (by decide : ∀ x ∈ Icc 12 16, ¬ (x.Prime ∧ x - 1 ∣ 32)) r
            (mem_Icc.mpr ⟨by omega, hr16⟩) ⟨hr, hdr'⟩
        · rw [mem_singleton] at hq_r3; subst hq_r3
          have hr_eq : r = 14 := by omega
          subst hr_eq; exact absurd hr (by decide)
  · rcases mem_insert.mp hp_rest with rfl | hp7_eq
    · have hq10 : q ≤ 10 := by nlinarith
      have hq_eq : q = 7 :=
        (by decide : ∀ x ∈ Icc 6 10, x.Prime → x = 7) q (mem_Icc.mpr ⟨by omega, hq10⟩) hq
      subst hq_eq
      have hr16 : r ≤ 16 := by omega
      exact (by decide : ∀ x ∈ Icc 8 16, ¬ (x.Prime ∧ x - 1 ∣ 34)) r
        (mem_Icc.mpr ⟨by omega, hr16⟩) ⟨hr, hdr'⟩
    · rw [mem_singleton] at hp7_eq; subst hp7_eq
      have hq11 : 11 ≤ q := by
        by_contra hq10
        exact (by decide : ∀ x ∈ Icc 8 10, ¬ x.Prime) q (mem_Icc.mpr ⟨by omega, by omega⟩) hq
      have : 7 * 11 * 12 ≤ 7 * q * r :=
        _root_.Nat.mul_le_mul (_root_.Nat.mul_le_mul le_rfl hq11) (by omega)
      omega

-- Structural proof that no natural number strictly below 561 is a Carmichael number.
private lemma not_isCarmichael_of_lt_561 {n : ℕ} (hn_lt : n < 561) : ¬ n.IsCarmichael := by
  intro hn
  have hodd : Odd n := hn.odd; have hsq : Squarefree n := hn.squarefree
  have hcard : 3 ≤ n.primeFactors.card := hn.three_le_card_primeFactors
  have hprod : ∏ p ∈ n.primeFactors, p = n := _root_.Nat.prod_primeFactors_of_squarefree hsq
  have hodd_mem : ∀ x ∈ n.primeFactors, x.Prime ∧ 3 ≤ x := fun x hx ↦ by
    have hpr : x.Prime := _root_.Nat.prime_of_mem_primeFactors hx
    have hx_odd : Odd x := hodd.of_dvd_nat (_root_.Nat.dvd_of_mem_primeFactors hx)
    refine ⟨hpr, ?_⟩
    rcases eq_or_lt_of_le hpr.two_le with rfl | hgt
    · exact absurd hx_odd (by decide)
    · omega
  let S₀ := n.primeFactors; have hcard₀ : 3 ≤ S₀.card := hcard
  have hne₀ : S₀.Nonempty := Finset.card_pos.mp (by omega)
  let p := S₀.min' hne₀; have hp_mem : p ∈ S₀ := min'_mem S₀ hne₀
  let S₁ := S₀.erase p
  have hcard₁ : 2 ≤ S₁.card := by rw [Finset.card_erase_of_mem hp_mem]; omega
  have hne₁ : S₁.Nonempty := Finset.card_pos.mp (by omega)
  let q := S₁.min' hne₁; have hq_mem₁ : q ∈ S₁ := min'_mem S₁ hne₁
  have hq_mem : q ∈ S₀ := mem_of_mem_erase hq_mem₁
  let S₂ := S₁.erase q
  have hcard₂ : 1 ≤ S₂.card := by rw [Finset.card_erase_of_mem hq_mem₁]; omega
  have hne₂ : S₂.Nonempty := Finset.card_pos.mp (by omega)
  let r := S₂.min' hne₂; have hr_mem₂ : r ∈ S₂ := min'_mem S₂ hne₂
  have hr_mem₁ : r ∈ S₁ := mem_of_mem_erase hr_mem₂
  have hr_mem : r ∈ S₀ := mem_of_mem_erase hr_mem₁
  have hpq : p < q := lt_of_le_of_ne (min'_le S₀ q hq_mem) (ne_of_mem_erase hq_mem₁).symm
  have hqr : q < r := lt_of_le_of_ne (min'_le S₁ r hr_mem₁) (ne_of_mem_erase hr_mem₂).symm
  let S₃ := S₂.erase r
  by_cases hne₃ : S₃.Nonempty
  · let s := S₃.min' hne₃; have hs_mem₃ : s ∈ S₃ := min'_mem S₃ hne₃
    have hs_mem₂ : s ∈ S₂ := mem_of_mem_erase hs_mem₃
    have hs_mem : s ∈ S₀ := mem_of_mem_erase (mem_of_mem_erase hs_mem₂)
    have hrs : r < s := lt_of_le_of_ne (min'_le S₂ s hs_mem₂) (ne_of_mem_erase hs_mem₃).symm
    have hp3 : 3 ≤ p := (hodd_mem p hp_mem).2
    have hq5 : 5 ≤ q := by
      have hq_pr := (hodd_mem q hq_mem).1; by_contra hq4; have hq_eq : q = 4 := by omega
      rw [hq_eq] at hq_pr; exact absurd hq_pr (by decide)
    have hr7 : 7 ≤ r := by
      have hr_pr := (hodd_mem r hr_mem).1; by_contra hr6; have hr_eq : r = 6 := by omega
      rw [hr_eq] at hr_pr; exact absurd hr_pr (by decide)
    have hs11 : 11 ≤ s := by
      have hs_pr := (hodd_mem s hs_mem).1; by_contra hs10
      exact (by decide : ∀ x ∈ Icc 8 10, ¬ x.Prime) s (mem_Icc.mpr ⟨by omega, by omega⟩) hs_pr
    have hsub : ({p, q, r, s} : Finset ℕ) ⊆ S₀ := fun x hx ↦ by
      rcases mem_insert.mp hx with rfl | h1; · exact hp_mem
      rcases mem_insert.mp h1 with rfl | h2; · exact hq_mem
      rcases mem_insert.mp h2 with rfl | h3; · exact hr_mem
      rw [mem_singleton] at h3; subst h3; exact hs_mem
    have hprod4 : ∏ x ∈ ({p, q, r, s} : Finset ℕ), x = p * q * r * s := by
      rw [prod_insert (by simp; omega), prod_insert (by simp; omega),
        prod_insert (by simp; omega), prod_singleton]; ring
    have hle_n : p * q * r * s ≤ n := by
      rw [← hprod4, ← hprod]
      exact Finset.prod_le_prod_of_subset_of_one_le hsub fun x hx _ ↦ (hodd_mem x hx).1.one_le
    have h1155 : 3 * 5 * 7 * 11 ≤ p * q * r * s :=
      _root_.Nat.mul_le_mul (_root_.Nat.mul_le_mul (_root_.Nat.mul_le_mul hp3 hq5) hr7) hs11
    omega
  · rw [not_nonempty_iff_eq_empty] at hne₃
    have hn_eq : p * q * r = n := by
      rw [← hprod]
      have h0 : ∏ x ∈ S₀, x = p * ∏ x ∈ S₁, x := by rw [← prod_erase_mul _ _ hp_mem, mul_comm]
      have h1 : ∏ x ∈ S₁, x = q * ∏ x ∈ S₂, x := by rw [← prod_erase_mul _ _ hq_mem₁, mul_comm]
      have h2 : ∏ x ∈ S₂, x = r * ∏ x ∈ S₃, x := by rw [← prod_erase_mul _ _ hr_mem₂, mul_comm]
      rw [h0, h1, h2, hne₃, prod_empty]; ring
    exact no_korselt_triple_lt_561 (hodd_mem p hp_mem).1 (hodd_mem q hq_mem).1
      (hodd_mem r hr_mem).1 (hodd_mem p hp_mem).2 hpq hqr (hn_eq ▸ hn_lt)
      (hn_eq ▸ hn.prime_sub_one_dvd (hodd_mem q hq_mem).1
        (_root_.Nat.dvd_of_mem_primeFactors hq_mem))
      (hn_eq ▸ hn.prime_sub_one_dvd (hodd_mem r hr_mem).1
        (_root_.Nat.dvd_of_mem_primeFactors hr_mem))

/-- Below $561$, `PaperLib.Nat.carmichaelInAPFinset` is empty for every residue class and
modulus. -/
theorem carmichaelInAPFinset_eq_empty_of_lt_561 {a M : ℕ} {X : ℝ} (hX : X < 561) :
    carmichaelInAPFinset a M X = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro n hn
  rcases mem_carmichaelInAPFinset_iff.mp hn with ⟨hc, hle, _⟩
  exact not_isCarmichael_of_lt_561 (by exact_mod_cast hle.trans_lt hX) hc

/-- Below $561$, `PaperLib.Nat.carmichaelCountMod` vanishes for every residue class and modulus. -/
theorem carmichaelCountMod_eq_zero_of_lt_561 {a M : ℕ} {X : ℝ} (hX : X < 561) :
    carmichaelCountMod a M X = 0 := by
  rw [carmichaelCountMod_def, carmichaelInAPFinset_eq_empty_of_lt_561 hX, Finset.card_empty]

-- Non-vacuity check: `561` lies in `carmichaelInAPFinset 1 1 561`.
example : 561 ∈ carmichaelInAPFinset 1 1 561 :=
  mem_carmichaelInAPFinset_iff.mpr ⟨_root_.Nat.isCarmichael_561, by norm_num, by decide⟩

end Nat

namespace Real

/-! ### Carmichael residue-class exponent -/

/-- Carmichael residue-class exponent
$\frac{B}{1 + \delta B} (\mathrm{binEntropy}(\delta) - \delta \log 2)$ associated with an
exceptional-modulus prime level $B$ and subset density $\delta$. -/
noncomputable def carmichaelResidueExponent (B δ : ℝ) : ℝ :=
  (B / (1 + δ * B)) * (_root_.Real.binEntropy δ - δ * _root_.Real.log 2)

/-- Definitional equation for `PaperLib.Real.carmichaelResidueExponent`. -/
theorem carmichaelResidueExponent_def (B δ : ℝ) :
    carmichaelResidueExponent B δ =
      (B / (1 + δ * B)) * (_root_.Real.binEntropy δ - δ * _root_.Real.log 2) := by rfl

/-- At level $B = 0$, `PaperLib.Real.carmichaelResidueExponent` vanishes. -/
@[simp]
theorem carmichaelResidueExponent_zero_left (δ : ℝ) :
    carmichaelResidueExponent 0 δ = 0 := by
  simp [carmichaelResidueExponent_def]

/-- At subset density $\delta = 0$, `PaperLib.Real.carmichaelResidueExponent` vanishes. -/
@[simp]
theorem carmichaelResidueExponent_zero_right (B : ℝ) :
    carmichaelResidueExponent B 0 = 0 := by
  simp [carmichaelResidueExponent_def]

/-- Monotonicity of `PaperLib.Real.carmichaelResidueExponent` in the level $B \ge 0$ whenever
$\delta \ge 0$ and $\mathrm{binEntropy}(\delta) - \delta \log 2 \ge 0$. -/
theorem carmichaelResidueExponent_mono_left {B₁ B₂ δ : ℝ} (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂)
    (hδ : 0 ≤ δ) (hent : 0 ≤ _root_.Real.binEntropy δ - δ * _root_.Real.log 2) :
    carmichaelResidueExponent B₁ δ ≤ carmichaelResidueExponent B₂ δ := by
  rw [carmichaelResidueExponent_def, carmichaelResidueExponent_def]
  refine mul_le_mul_of_nonneg_right ?_ hent
  have hd₁ : 0 < 1 + δ * B₁ := by nlinarith
  have hd₂ : 0 < 1 + δ * B₂ := by nlinarith
  rw [div_le_div_iff₀ hd₁ hd₂]
  nlinarith

/-- Joint continuity of `PaperLib.Real.carmichaelResidueExponent` on $[0, \infty) \times [0, 1]$. -/
theorem continuousOn_carmichaelResidueExponent :
    ContinuousOn (fun p : ℝ × ℝ ↦ carmichaelResidueExponent p.1 p.2)
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 ∈ Set.Icc 0 1} := by
  refine ContinuousOn.mul ?_ ?_
  · refine continuousOn_fst.div (continuousOn_const.add (continuousOn_snd.mul continuousOn_fst))
      fun p hp ↦ ?_
    linarith [mul_nonneg hp.2.1 hp.1]
  · exact (_root_.Real.binEntropy_continuous.comp continuous_snd).continuousOn.sub
      (continuousOn_snd.mul continuousOn_const)

end Real

namespace Nat

/-! ### Banks--Pomerance conjecture and exceptional-modulus prime distribution interface -/

/-- The **Banks--Pomerance Odd-Cyclic Progression Conjecture** (W. D. Banks and C. Pomerance,
*On Carmichael numbers in arithmetic progressions*, J. Aust. Math. Soc. **88** (2010), 313--321):
for every modulus $M > 0$ satisfying $\gcd(M, 2\varphi(M)) = 1$ and every $a \in \mathbb{N}$,
there are infinitely many Carmichael numbers $n \equiv a \pmod M$. -/
def BanksPomeranceConjecture : Prop :=
  ∀ a M : ℕ, 0 < M → _root_.Nat.Coprime M (2 * M.totient) →
    {n : ℕ | n.IsCarmichael ∧ n ≡ a [MOD M]}.Infinite

/-- Definitional equation for `PaperLib.Nat.BanksPomeranceConjecture`. -/
theorem banksPomeranceConjecture_def :
    BanksPomeranceConjecture =
      (∀ a M : ℕ, 0 < M → _root_.Nat.Coprime M (2 * M.totient) →
        {n : ℕ | n.IsCarmichael ∧ n ≡ a [MOD M]}.Infinite) := by rfl

/-- Equivalence unfolding `PaperLib.Nat.BanksPomeranceConjecture`. -/
theorem banksPomeranceConjecture_iff :
    BanksPomeranceConjecture ↔
      ∀ a M : ℕ, 0 < M → _root_.Nat.Coprime M (2 * M.totient) →
        {n : ℕ | n.IsCarmichael ∧ n ≡ a [MOD M]}.Infinite := by rfl

/-- Necessity of the odd-cyclic common-divisor condition: if $n$ is a Carmichael number satisfying
$n \equiv a \pmod M$, then $g = \gcd(a, M)$ satisfies $\gcd(g, 2\varphi(g)) = 1$. -/
theorem coprime_gcd_two_mul_totient_of_isCarmichael_of_modEq {n a M : ℕ} (hn : n.IsCarmichael)
    (hmod : n ≡ a [MOD M]) :
    _root_.Nat.Coprime (_root_.Nat.gcd a M) (2 * (_root_.Nat.gcd a M).totient) := by
  let d := _root_.Nat.gcd a M
  have hd_dvd_n : d ∣ n := (_root_.Nat.modEq_zero_iff_dvd.mp
    ((hmod.of_dvd (_root_.Nat.gcd_dvd_right a M)).trans (_root_.Nat.modEq_zero_iff_dvd.mpr
      (_root_.Nat.gcd_dvd_left a M))))
  have hd_odd : Odd d := hn.odd.of_dvd_nat hd_dvd_n
  have hd_sq : Squarefree d := hn.squarefree.squarefree_of_dvd hd_dvd_n
  refine _root_.Nat.coprime_of_dvd' fun p hp hpd hp2t ↦ ?_
  have hp_ne2 : p ≠ 2 := by
    rintro rfl; exact _root_.Nat.not_even_iff_odd.mpr hd_odd (even_iff_two_dvd.mpr hpd)
  have hpt : p ∣ d.totient := (hp.dvd_mul.mp hp2t).resolve_left fun hp2 ↦
    hp_ne2 ((_root_.Nat.prime_dvd_prime_iff_eq hp _root_.Nat.prime_two).mp hp2)
  have htot_prod : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) →
      (∏ q ∈ S, q).totient = ∏ q ∈ S, (q - 1) := by
    intro S hS; classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have ha_pr : a.Prime := hS a (mem_insert_self a s)
      have hs_pr : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (mem_insert_of_mem hq)
      have hcop : _root_.Nat.Coprime a (∏ q ∈ s, q) := _root_.Nat.Coprime.prod_right fun q hq ↦
        (_root_.Nat.coprime_primes ha_pr (hs_pr q hq)).mpr (fun heq ↦ ha (heq ▸ hq))
      rw [prod_insert ha, prod_insert ha, _root_.Nat.totient_mul hcop,
        _root_.Nat.totient_prime ha_pr, ih hs_pr]
  have htot_eq : d.totient = ∏ q ∈ d.primeFactors, (q - 1) := by
    conv_lhs => rw [← _root_.Nat.prod_primeFactors_of_squarefree hd_sq]
    exact htot_prod d.primeFactors fun q hq ↦ _root_.Nat.prime_of_mem_primeFactors hq
  rw [htot_eq] at hpt
  obtain ⟨q, hqd, hpq1⟩ := exists_mem_dvd_of_prime_dvd_prod hp hpt
  have hpn1 : p ∣ n - 1 := hpq1.trans (hn.prime_sub_one_dvd
    (_root_.Nat.prime_of_mem_primeFactors hqd)
    ((_root_.Nat.dvd_of_mem_primeFactors hqd).trans hd_dvd_n))
  have hn1 : 1 ≤ n := by have := hn.two_lt; omega
  simpa [_root_.Nat.sub_sub_self hn1] using _root_.Nat.dvd_sub (hpd.trans hd_dvd_n) hpn1

/-- General Korselt progression obstruction: if $n$ is a Carmichael number with
$n \equiv a \pmod M$ and a prime $p$ divides both $a$ and $M$, then
$a \equiv 1 \pmod{\gcd(M, p - 1)}$. -/
theorem modEq_one_gcd_prime_sub_one_of_isCarmichael_of_modEq {n a M p : ℕ} (hn : n.IsCarmichael)
    (hmod : n ≡ a [MOD M]) (hp : p.Prime) (hpa : p ∣ a) (hpM : p ∣ M) :
    a ≡ 1 [MOD _root_.Nat.gcd M (p - 1)] := by
  have hpn : p ∣ n := _root_.Nat.modEq_zero_iff_dvd.mp
    ((hmod.of_dvd hpM).trans (_root_.Nat.modEq_zero_iff_dvd.mpr hpa))
  have hp1_dvd : p - 1 ∣ n - 1 := hn.prime_sub_one_dvd hp hpn
  have hn1 : n ≡ 1 [MOD p - 1] :=
    (_root_.Nat.modEq_iff_dvd' (by have := hn.two_lt; omega)).mpr hp1_dvd |>.symm
  exact (hmod.symm.of_dvd (_root_.Nat.gcd_dvd_left M (p - 1))).trans
    (hn1.of_dvd (_root_.Nat.gcd_dvd_right M (p - 1)))

-- Sharpness check: the common-divisor condition alone is not sufficient when `M` is not odd-cyclic
-- (e.g. `(a, M) = (15, 20)` has `gcd(15, 20) = 5` odd-cyclic, yet `15 ≢ 1 [MOD gcd(20, 4)]`).
example : _root_.Nat.Coprime (_root_.Nat.gcd 15 20) (2 * (_root_.Nat.gcd 15 20).totient) ∧
    ¬ ∃ n : ℕ, n.IsCarmichael ∧ n ≡ 15 [MOD 20] := by
  refine ⟨by decide, fun ⟨n, hn, hmod⟩ ↦ ?_⟩
  have hobs := modEq_one_gcd_prime_sub_one_of_isCarmichael_of_modEq hn hmod
    (by decide : _root_.Nat.Prime 5) ⟨3, by norm_num⟩ ⟨4, by norm_num⟩
  exact absurd hobs (by decide)

/-- Exceptional-modulus prime lower-bound property at exponent $B \in \mathbb{R}$: there exist
$D \in \mathbb{N}$ and $x_0 \ge e^2$ such that for every $x \ge x_0$, outside a set $\mathcal{D}$
of at most $D$ exceptional divisors exceeding $\log x$, every modulus $1 \le n \le x^B$ not
divisible by any $d \in \mathcal{D}$, every coprime residue $b \in \mathbb{Z}$, and every
$z \ge n x^{1 - B}$ satisfy $\pi(\lfloor z \rfloor_+) / (2 \varphi(n)) <
\#\mathrm{primesMod}(n, b, z)$. -/
def HasExceptionalModulusPrimes (B : ℝ) : Prop :=
  ∃ D : ℕ, ∃ x₀ : ℝ, _root_.Real.exp 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∃ calD : Finset ℕ, calD.card ≤ D ∧ (∀ d ∈ calD, _root_.Real.log x < (d : ℝ)) ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ B → (∀ d ∈ calD, ¬ d ∣ n) →
        ∀ b : ℤ, Int.gcd b n = 1 → ∀ z : ℝ, (n : ℝ) * x ^ (1 - B) ≤ z →
          (_root_.Nat.primeCounting ⌊z⌋₊ : ℝ) / (2 * (n.totient : ℝ)) <
            ((_root_.Nat.primesMod n b z).card : ℝ)

/-- Definitional equation for `PaperLib.Nat.HasExceptionalModulusPrimes`. -/
theorem hasExceptionalModulusPrimes_def (B : ℝ) :
    HasExceptionalModulusPrimes B =
      (∃ D : ℕ, ∃ x₀ : ℝ, _root_.Real.exp 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
        ∃ calD : Finset ℕ, calD.card ≤ D ∧ (∀ d ∈ calD, _root_.Real.log x < (d : ℝ)) ∧
          ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ B → (∀ d ∈ calD, ¬ d ∣ n) →
            ∀ b : ℤ, Int.gcd b n = 1 → ∀ z : ℝ, (n : ℝ) * x ^ (1 - B) ≤ z →
              (_root_.Nat.primeCounting ⌊z⌋₊ : ℝ) / (2 * (n.totient : ℝ)) <
                ((_root_.Nat.primesMod n b z).card : ℝ)) := by rfl

/-- Equivalence unfolding `PaperLib.Nat.HasExceptionalModulusPrimes`. -/
theorem hasExceptionalModulusPrimes_iff {B : ℝ} :
    HasExceptionalModulusPrimes B ↔
      ∃ D : ℕ, ∃ x₀ : ℝ, _root_.Real.exp 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
        ∃ calD : Finset ℕ, calD.card ≤ D ∧ (∀ d ∈ calD, _root_.Real.log x < (d : ℝ)) ∧
          ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ B → (∀ d ∈ calD, ¬ d ∣ n) →
            ∀ b : ℤ, Int.gcd b n = 1 → ∀ z : ℝ, (n : ℝ) * x ^ (1 - B) ≤ z →
              (_root_.Nat.primeCounting ⌊z⌋₊ : ℝ) / (2 * (n.totient : ℝ)) <
                ((_root_.Nat.primesMod n b z).card : ℝ) := by rfl

/-- Monotonicity of `PaperLib.Nat.HasExceptionalModulusPrimes` in the exponent $B$: if
$B_1 \le B_2$, then `HasExceptionalModulusPrimes B₂` implies `HasExceptionalModulusPrimes B₁`. -/
theorem HasExceptionalModulusPrimes.mono {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂)
    (h : HasExceptionalModulusPrimes B₂) : HasExceptionalModulusPrimes B₁ := by
  rcases h with ⟨D, x₀, hx₀, hmain⟩
  refine ⟨D, x₀, hx₀, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x :=
    (by linarith [_root_.Real.add_one_le_exp (2 : ℝ)] : (1 : ℝ) ≤ _root_.Real.exp 2).trans
      (hx₀.trans hx)
  obtain ⟨calD, hcard, hdlog, hmod⟩ := hmain x hx
  refine ⟨calD, hcard, hdlog, fun n hn1 hnB₁ hd b hcop z hz ↦ ?_⟩
  have hnB₂ : (n : ℝ) ≤ x ^ B₂ := hnB₁.trans (_root_.Real.rpow_le_rpow_of_exponent_le hx1 hB)
  have hz₂ : (n : ℝ) * x ^ (1 - B₂) ≤ z :=
    (mul_le_mul_of_nonneg_left (_root_.Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
      (_root_.Nat.cast_nonneg n)).trans hz
  exact hmod n hn1 hnB₂ hd b hcop z hz₂

/-- Trivial base level $B = 0$ of `PaperLib.Nat.HasExceptionalModulusPrimes` under standard Lean
axioms (where $1 \le n \le x^0 = 1$ forces $n = 1$ and $\mathcal{D} = \emptyset$). -/
theorem hasExceptionalModulusPrimes_zero : HasExceptionalModulusPrimes 0 := by
  refine ⟨0, _root_.Real.exp 2, le_rfl,
    fun x hx ↦ ⟨∅, le_rfl, by simp, fun n hn1 hn0 _ b _ z hz ↦ ?_⟩⟩
  have hn_eq : n = 1 := by
    rw [_root_.Real.rpow_zero] at hn0; have : n ≤ 1 := by exact_mod_cast hn0
    omega
  subst hn_eq
  rw [_root_.Nat.primesMod_one_left, _root_.Nat.primesLE_card_eq_primeCounting,
    _root_.Nat.totient_one, _root_.Nat.cast_one, mul_one]
  have hz2 : 2 ≤ z := by
    rw [_root_.Nat.cast_one, one_mul, sub_zero, _root_.Real.rpow_one] at hz
    linarith [_root_.Real.add_one_le_exp (2 : ℝ)]
  have hpc_pos : 0 < _root_.Nat.primeCounting ⌊z⌋₊ := by
    rw [← _root_.Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_pos.mpr
      ⟨2, _root_.Nat.mem_primesLE.mpr ⟨_root_.Nat.le_floor (by norm_cast), _root_.Nat.prime_two⟩⟩
  have hposR : (0 : ℝ) < _root_.Nat.primeCounting ⌊z⌋₊ := by exact_mod_cast hpc_pos
  linarith

private lemma thetaIntMod_eq_sum_primesMod (z : ℝ) (n : ℕ) (b : ℤ) :
    Chebyshev.thetaIntMod z n b = ∑ p ∈ _root_.Nat.primesMod n b z, _root_.Real.log (p : ℝ) := by
  rw [Chebyshev.thetaIntMod_def]; refine Finset.sum_congr (ext fun p ↦ ?_) fun _ _ ↦ rfl
  rw [mem_filter, mem_Ioc, _root_.Nat.mem_primesMod_iff_le_floor]
  exact ⟨fun ⟨⟨_, hle⟩, hp, hm⟩ ↦ ⟨hp, hle, hm⟩, fun ⟨hp, hle, hm⟩ ↦ ⟨⟨hp.pos, hle⟩, hp, hm⟩⟩

private lemma exists_primesMod_gt_half_single_scale (A : ℝ) (hA : 0 < A) :
    ∃ z₀ : ℝ, _root_.Real.exp 2 ≤ z₀ ∧
      ∀ z : ℝ, z₀ ≤ z → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (_root_.Real.log z) ^ A →
        ∀ b : ℤ, Int.gcd b n = 1 →
          (_root_.Nat.primeCounting ⌊z⌋₊ : ℝ) / (2 * (n.totient : ℝ)) <
            ((_root_.Nat.primesMod n b z).card : ℝ) := by
  obtain ⟨C₁, hC₁, hSW₁⟩ := Chebyshev.exists_siegel_walfisz_thetaIntMod A (A + 1) hA
  obtain ⟨C₀, hC₀, hSW₀⟩ := Chebyshev.exists_siegel_walfisz_thetaIntMod 1 1 zero_lt_one
  let U : ℝ := max 500 (max (4 * C₁) (25 * C₀))
  refine ⟨_root_.Real.exp U,
    _root_.Real.exp_le_exp.mpr ((by norm_num : (2 : ℝ) ≤ 500).trans (le_max_left _ _)),
    fun z hz n hn1 hnA b hgcd ↦ ?_⟩
  have hU500 : 500 ≤ U := le_max_left _ _
  have hUC₁ : 4 * C₁ ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hUC₀ : 25 * C₀ ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  have hz_pos : 0 < z := lt_of_lt_of_le (_root_.Real.exp_pos U) hz
  have hz3 : 3 ≤ z :=
    ((by linarith [_root_.Real.add_one_le_exp U] : (3 : ℝ) ≤ _root_.Real.exp U)).trans hz
  have hlogz_ge : U ≤ _root_.Real.log z := by
    simpa [_root_.Real.log_exp] using _root_.Real.log_le_log (_root_.Real.exp_pos U) hz
  have hlogz_pos : 0 < _root_.Real.log z := by linarith
  have htp : (0 : ℝ) < n.totient := by exact_mod_cast _root_.Nat.totient_pos.mpr hn1
  have htot_le : (n.totient : ℝ) ≤ (_root_.Real.log z) ^ A :=
    (by exact_mod_cast _root_.Nat.totient_le n : (n.totient : ℝ) ≤ n).trans hnA
  have hsw_n := hSW₁ z hz3 n hn1 hnA b (Int.isCoprime_iff_gcd_eq_one.mpr hgcd)
  have herr_n : C₁ * z / (_root_.Real.log z) ^ (A + 1) ≤ z / (4 * (n.totient : ℝ)) := by
    rw [_root_.Real.rpow_add hlogz_pos, _root_.Real.rpow_one,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 4 * C₁ * (n.totient : ℝ) ≤ (_root_.Real.log z) ^ A * _root_.Real.log z := calc
      4 * C₁ * (n.totient : ℝ) ≤ U * (_root_.Real.log z) ^ A :=
        mul_le_mul hUC₁ htot_le htp.le (by linarith)
      _ ≤ _root_.Real.log z * (_root_.Real.log z) ^ A :=
        mul_le_mul_of_nonneg_right hlogz_ge (by positivity)
      _ = (_root_.Real.log z) ^ A * _root_.Real.log z := mul_comm _ _
    nlinarith
  have hθ_lo : 3 * z / (4 * (n.totient : ℝ)) ≤ Chebyshev.thetaIntMod z n b := by
    have hsub : z / (n.totient : ℝ) - z / (4 * (n.totient : ℝ)) =
        3 * z / (4 * (n.totient : ℝ)) := by field_simp [htp.ne']; ring
    linarith [(abs_le.mp hsw_n).1]
  have hθ_up_card : Chebyshev.thetaIntMod z n b ≤
      ((_root_.Nat.primesMod n b z).card : ℝ) * _root_.Real.log z := by
    rw [thetaIntMod_eq_sum_primesMod]
    exact (Finset.sum_le_sum (g := fun _ ↦ _root_.Real.log z) fun p hp ↦
      _root_.Real.log_le_log (by exact_mod_cast (_root_.Nat.mem_primesMod_iff.mp hp).1.pos)
        (_root_.Nat.mem_primesMod_iff.mp hp).2.1).trans_eq (by simp)
  have hcard_lo : 3 * z / (4 * (n.totient : ℝ) * _root_.Real.log z) ≤
      ((_root_.Nat.primesMod n b z).card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := hθ_lo.trans hθ_up_card
    rwa [div_le_iff₀ (by positivity),
      show ((_root_.Nat.primesMod n b z).card : ℝ) * _root_.Real.log z * (4 * (n.totient : ℝ)) =
        ((_root_.Nat.primesMod n b z).card : ℝ) * (4 * (n.totient : ℝ) * _root_.Real.log z)
        by ring] at hmul
  let y : ℝ := z ^ (4 / 5 : ℝ); let P := _root_.Nat.primesLE ⌊z⌋₊
  let P₁ := P.filter fun p : ℕ ↦ (p : ℝ) ≤ y; let P₂ := P.filter fun p : ℕ ↦ ¬ ((p : ℝ) ≤ y)
  have hP_card : (_root_.Nat.primeCounting ⌊z⌋₊ : ℝ) = (P₁.card : ℝ) + (P₂.card : ℝ) := by
    rw [← _root_.Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := P)
      (p := fun p : ℕ ↦ (p : ℝ) ≤ y)).symm
  have hy_pos : 0 < y := _root_.Real.rpow_pos_of_pos hz_pos _
  have hP₁_le : (P₁.card : ℝ) ≤ y := by
    have hsub : P₁ ⊆ Finset.Icc 1 ⌊y⌋₊ := fun p hp ↦ mem_Icc.mpr
      ⟨(_root_.Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.one_le,
        _root_.Nat.le_floor (mem_filter.mp hp).2⟩
    exact ((by exact_mod_cast card_le_card hsub : (P₁.card : ℝ) ≤ (Finset.Icc 1 ⌊y⌋₊).card).trans
      (by simp)).trans (_root_.Nat.floor_le hy_pos.le)
  have hy_le_zlog : y ≤ z / (10 * _root_.Real.log z) := by
    have hexp := _root_.Real.sum_le_exp_of_nonneg (x := _root_.Real.log z / 5) (by positivity) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, _root_.Nat.factorial]
      at hexp
    have hz15 : 10 * _root_.Real.log z ≤ z ^ (1 / 5 : ℝ) := by
      rw [_root_.Real.rpow_def_of_pos hz_pos,
        show _root_.Real.log z * (1 / 5 : ℝ) = _root_.Real.log z / 5 by ring]
      nlinarith
    have hsplit : y * z ^ (1 / 5 : ℝ) = z := by
      dsimp [y]
      rw [← _root_.Real.rpow_add hz_pos, show (4 / 5 : ℝ) + 1 / 5 = 1 by norm_num,
        _root_.Real.rpow_one]
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hz15 hy_pos.le).trans_eq hsplit
  have hsw_1 := hSW₀ z hz3 1 le_rfl
    (by rw [_root_.Real.rpow_one, _root_.Nat.cast_one]; linarith) 0
    (isCoprime_zero_left.mpr isUnit_one)
  rw [_root_.Nat.totient_one, _root_.Nat.cast_one, div_one, _root_.Real.rpow_one] at hsw_1
  have hθ1_up : Chebyshev.thetaIntMod z 1 0 ≤ (26 / 25 : ℝ) * z := by
    have h2 : C₀ * z / _root_.Real.log z ≤ (1 / 25 : ℝ) * z := by
      rw [div_le_iff₀ hlogz_pos]; nlinarith
    linarith [(abs_le.mp hsw_1).2]
  have hP₂_le : (P₂.card : ℝ) ≤ (13 / 10 : ℝ) * (z / _root_.Real.log z) := by
    have hlog_y : _root_.Real.log y = (4 / 5 : ℝ) * _root_.Real.log z := by
      dsimp [y]; rw [_root_.Real.log_rpow hz_pos, mul_comm]
    have hsum_lo : (P₂.card : ℝ) * ((4 / 5 : ℝ) * _root_.Real.log z) ≤
        Chebyshev.thetaIntMod z 1 0 := by
      rw [thetaIntMod_eq_sum_primesMod, _root_.Nat.primesMod_one_left]
      calc (P₂.card : ℝ) * ((4 / 5 : ℝ) * _root_.Real.log z)
          = ∑ _p ∈ P₂, _root_.Real.log y := by simp [hlog_y]
        _ ≤ ∑ p ∈ P₂, _root_.Real.log (p : ℝ) := Finset.sum_le_sum fun p hp ↦
            _root_.Real.log_le_log hy_pos (not_le.mp (mem_filter.mp hp).2).le
        _ ≤ ∑ p ∈ P, _root_.Real.log (p : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
            (filter_subset _ _) fun _ _ _ ↦ _root_.Real.log_natCast_nonneg _
    have hrew : (13 / 10 : ℝ) * (z / _root_.Real.log z) =
        ((26 / 25 : ℝ) * z) / ((4 / 5 : ℝ) * _root_.Real.log z) := by
      field_simp [hlogz_pos.ne']; norm_num
    rw [hrew]; exact (le_div_iff₀ (by positivity)).mpr (hsum_lo.trans hθ1_up)
  have hpi_le : (_root_.Nat.primeCounting ⌊z⌋₊ : ℝ) ≤ (7 / 5 : ℝ) * (z / _root_.Real.log z) := by
    have : z / (10 * _root_.Real.log z) + (13 / 10 : ℝ) * (z / _root_.Real.log z) =
        (7 / 5 : ℝ) * (z / _root_.Real.log z) := by ring
    linarith [hP_card, hP₁_le.trans hy_le_zlog, hP₂_le]
  have hdiv_le : (_root_.Nat.primeCounting ⌊z⌋₊ : ℝ) / (2 * (n.totient : ℝ)) ≤
      7 * z / (10 * (n.totient : ℝ) * _root_.Real.log z) :=
    (div_le_div_of_nonneg_right hpi_le (by positivity)).trans_eq
      (by field_simp [htp.ne', hlogz_pos.ne']; ring)
  have hstrict : 7 * z / (10 * (n.totient : ℝ) * _root_.Real.log z) <
      3 * z / (4 * (n.totient : ℝ) * _root_.Real.log z) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < z * (n.totient : ℝ) * _root_.Real.log z := by positivity
    nlinarith
  exact (hdiv_le.trans_lt hstrict).trans_le hcard_lo

/-- Polylogarithmic Siegel--Walfisz base case for the exceptional-modulus prime lower bound (with
empty exceptional set $\mathcal{D} = \emptyset$): for every $A > 0$, there exists $x_0 \ge e^2$
such that for all $x \ge x_0$, all $1 \le n \le (\log x)^A$, all $b \in \mathbb{Z}$ with
$\gcd(b, n) = 1$, and all $z \ge x$,
$\pi(\lfloor z \rfloor_+) / (2 \varphi(n)) < \#\mathrm{primesMod}(n, b, z)$. -/
theorem exists_primesMod_gt_half_of_le_log_rpow (A : ℝ) (hA : 0 < A) :
    ∃ x₀ : ℝ, _root_.Real.exp 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (_root_.Real.log x) ^ A →
        ∀ b : ℤ, Int.gcd b n = 1 → ∀ z : ℝ, x ≤ z →
          (_root_.Nat.primeCounting ⌊z⌋₊ : ℝ) / (2 * (n.totient : ℝ)) <
            ((_root_.Nat.primesMod n b z).card : ℝ) := by
  obtain ⟨z₀, hz₀, hmain⟩ := exists_primesMod_gt_half_single_scale A hA
  refine ⟨z₀, hz₀, fun x hx n hn1 hnA b hgcd z hxz ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (_root_.Real.exp_pos 2) (hz₀.trans hx)
  have hlogx_pos : 0 < _root_.Real.log x :=
    _root_.Real.log_pos (lt_of_lt_of_le (by linarith [_root_.Real.add_one_le_exp (2 : ℝ)])
      (hz₀.trans hx))
  exact hmain z (hx.trans hxz) n hn1
    (hnA.trans (_root_.Real.rpow_le_rpow hlogx_pos.le (_root_.Real.log_le_log hx_pos hxz) hA.le))
    b hgcd

/-- Power-cutoff polylogarithmic Siegel--Walfisz base case: for every $A > 0$ and $c > 0$ (such as
$c = 1 - B$ when $B < 1$), there exists $x_0 \ge e^2$ such that for all $x \ge x_0$, all
$1 \le n \le (\log x)^A$, all $b \in \mathbb{Z}$ with $\gcd(b, n) = 1$, and all $z \ge x^c$,
$\pi(\lfloor z \rfloor_+) / (2 \varphi(n)) < \#\mathrm{primesMod}(n, b, z)$. -/
theorem exists_primesMod_gt_half_of_le_log_rpow_of_rpow_le (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ∃ x₀ : ℝ, _root_.Real.exp 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (_root_.Real.log x) ^ A →
        ∀ b : ℤ, Int.gcd b n = 1 → ∀ z : ℝ, x ^ c ≤ z →
          (_root_.Nat.primeCounting ⌊z⌋₊ : ℝ) / (2 * (n.totient : ℝ)) <
            ((_root_.Nat.primesMod n b z).card : ℝ) := by
  obtain ⟨z₀, hz₀, hmain⟩ := exists_primesMod_gt_half_single_scale (A + 1) (by linarith)
  let L : ℝ := max (max 2 (_root_.Real.log z₀ / c)) ((1 / c) ^ (A + 1))
  refine ⟨_root_.Real.exp L, _root_.Real.exp_le_exp.mpr ((le_max_left 2 _).trans (le_max_left _ _)),
    fun x hx n hn1 hnA b hgcd z hxz ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (_root_.Real.exp_pos L) hx
  have hlogx_ge : L ≤ _root_.Real.log x := by
    simpa [_root_.Real.log_exp] using _root_.Real.log_le_log (_root_.Real.exp_pos L) hx
  have hlogx_ge2 : 2 ≤ _root_.Real.log x :=
    ((le_max_left 2 _).trans (le_max_left _ _)).trans hlogx_ge
  have hz₀_le : z₀ ≤ z := by
    have h1 : _root_.Real.log z₀ / c ≤ _root_.Real.log x :=
      ((le_max_right 2 _).trans (le_max_left _ _)).trans hlogx_ge
    have h2 : _root_.Real.log z₀ ≤ _root_.Real.log (x ^ c) := by
      rw [_root_.Real.log_rpow hx_pos]
      linarith [mul_comm (_root_.Real.log x) c, (div_le_iff₀ hc).mp h1]
    exact (_root_.Real.exp_log (lt_of_lt_of_le (_root_.Real.exp_pos 2) hz₀)).symm.trans_le
      ((_root_.Real.exp_le_exp.mpr h2).trans_eq
        (_root_.Real.exp_log (_root_.Real.rpow_pos_of_pos hx_pos c)) |>.trans hxz)
  have hlogz_ge : c * _root_.Real.log x ≤ _root_.Real.log z := by
    have h := _root_.Real.log_le_log (_root_.Real.rpow_pos_of_pos hx_pos c) hxz
    rw [_root_.Real.log_rpow hx_pos] at h; linarith
  have hlogz_pos : 0 < _root_.Real.log z := lt_of_lt_of_le (by positivity) hlogz_ge
  have hnAz : (n : ℝ) ≤ (_root_.Real.log z) ^ (A + 1) := by
    have hlogx_le : _root_.Real.log x ≤ (1 / c) * _root_.Real.log z := by
      rw [one_div_mul_eq_div, le_div_iff₀' hc]; exact hlogz_ge
    have hc_pow : (1 / c) ^ A ≤ _root_.Real.log z := by
      have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hlogx_ge) hc.le
      rw [_root_.Real.rpow_add (by positivity), _root_.Real.rpow_one,
        show c * ((1 / c) ^ A * (1 / c)) = (1 / c) ^ A by field_simp [hc.ne']] at hmul
      exact hmul.trans hlogz_ge
    calc (n : ℝ) ≤ (_root_.Real.log x) ^ A := hnA
      _ ≤ ((1 / c) * _root_.Real.log z) ^ A :=
          _root_.Real.rpow_le_rpow (by linarith) hlogx_le hA.le
      _ = (1 / c) ^ A * (_root_.Real.log z) ^ A :=
          _root_.Real.mul_rpow (by positivity) hlogz_pos.le
      _ ≤ _root_.Real.log z * (_root_.Real.log z) ^ A :=
          mul_le_mul_of_nonneg_right hc_pow (by positivity)
      _ = (_root_.Real.log z) ^ (A + 1) := by
          rw [_root_.Real.rpow_add hlogz_pos, _root_.Real.rpow_one, mul_comm]
  exact hmain z hz₀_le n hn1 hnAz b hgcd

/-- Coprimality sharpness for `PaperLib.Nat.HasExceptionalModulusPrimes`: if $\gcd(b, n) > 1$,
then at most one prime $p \le z$ satisfies $p \equiv b \pmod n$. -/
theorem card_primesMod_le_one_of_one_lt_gcd {n : ℕ} {b : ℤ} (hg : 1 < Int.gcd b n) (z : ℝ) :
    (_root_.Nat.primesMod n b z).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
  let q := (Int.gcd b n).minFac
  have hq : q.Prime := _root_.Nat.minFac_prime (by omega)
  have hdvd_p : ∀ {p : ℕ}, p ∈ _root_.Nat.primesMod n b z → p = q := fun {p} hp ↦ by
    rcases _root_.Nat.mem_primesMod_iff.mp hp with ⟨hpr, _, hmod⟩
    have hgn : ((Int.gcd b n : ℕ) : ℤ) ∣ (p : ℤ) - b :=
      (Int.gcd_dvd_right b n).trans hmod.symm.dvd
    have hgpZ : ((Int.gcd b n : ℕ) : ℤ) ∣ (p : ℤ) := by
      simpa using dvd_add hgn (Int.gcd_dvd_left b n)
    exact ((_root_.Nat.prime_dvd_prime_iff_eq hq hpr).mp
      ((_root_.Nat.minFac_dvd (Int.gcd b n)).trans (Int.ofNat_dvd.mp hgpZ))).symm
  exact (hdvd_p hp₁).trans (hdvd_p hp₂).symm

/-- Level-of-distribution sharpness: `PaperLib.Nat.HasExceptionalModulusPrimes B` is false for
every $B \ge 1$. -/
theorem not_hasExceptionalModulusPrimes_of_one_le {B : ℝ} (hB : 1 ≤ B) :
    ¬ HasExceptionalModulusPrimes B := by
  rintro ⟨D, x₀, hx₀, hmain⟩
  let x : ℝ := max x₀ (_root_.Real.exp 3)
  obtain ⟨calD, _, hdlog, hmod⟩ := hmain x (le_max_left _ _)
  have he3 : _root_.Real.exp 3 ≤ x := le_max_right _ _
  have hx4 : 4 ≤ x :=
    (by linarith [_root_.Real.add_one_le_exp (3 : ℝ)] : (4 : ℝ) ≤ _root_.Real.exp 3).trans he3
  have hlogx3 : 3 ≤ _root_.Real.log x := by
    simpa [_root_.Real.log_exp] using _root_.Real.log_le_log (_root_.Real.exp_pos 3) he3
  have h3_le_xB : ((3 : ℕ) : ℝ) ≤ x ^ B := calc
    ((3 : ℕ) : ℝ) ≤ x := by norm_num; linarith
    _ = x ^ (1 : ℝ) := (_root_.Real.rpow_one x).symm
    _ ≤ x ^ B := _root_.Real.rpow_le_rpow_of_exponent_le (by linarith) hB
  have hnodvd : ∀ d ∈ calD, ¬ d ∣ 3 := fun d hd hdiv ↦
    not_lt.mpr (by exact_mod_cast _root_.Nat.le_of_dvd (by omega) hdiv : (d : ℝ) ≤ 3)
      (hlogx3.trans_lt (hdlog d hd))
  have hz_le : ((3 : ℕ) : ℝ) * x ^ (1 - B) ≤ 3 := by
    have hpow_le : x ^ (1 - B) ≤ 1 :=
      _root_.Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    push_cast; linarith
  have hlt := hmod 3 (by omega) h3_le_xB hnodvd 1 (by decide) 3 hz_le
  have hemp : _root_.Nat.primesMod 3 1 3 = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro p hp
    rcases _root_.Nat.mem_primesMod_iff.mp hp with ⟨hpr, hp3, hpmod⟩
    exact (by decide : ∀ q ∈ (Icc 2 3 : Finset ℕ), ¬ ((q : ℤ) ≡ 1 [ZMOD 3])) p
      (mem_Icc.mpr ⟨hpr.two_le, by exact_mod_cast hp3⟩) hpmod
  have hpc_pos : 0 < _root_.Nat.primeCounting ⌊(3 : ℝ)⌋₊ := by
    rw [show ⌊(3 : ℝ)⌋₊ = 3 by norm_num, ← _root_.Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_pos.mpr ⟨2, _root_.Nat.mem_primesLE.mpr ⟨by omega, _root_.Nat.prime_two⟩⟩
  have htot_pos : (0 : ℝ) < (3 : ℕ).totient := by
    exact_mod_cast _root_.Nat.totient_pos.mpr (by omega)
  rw [hemp, Finset.card_empty, _root_.Nat.cast_zero] at hlt
  have hpos_lhs :
      0 < (_root_.Nat.primeCounting ⌊(3 : ℝ)⌋₊ : ℝ) / (2 * ((3 : ℕ).totient : ℝ)) :=
    _root_.div_pos (by exact_mod_cast hpc_pos) (by positivity)
  linarith

end Nat

end PaperLib
