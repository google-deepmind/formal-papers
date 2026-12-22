/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorization.Basic

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Data.Int.ChineseRemainder

/-!
# Generalized Chinese Remainder Theorem, Diagonal-Shift Orbits, and LCM-Preserving Divisors

This module develops reusable arithmetic infrastructure around the generalized Chinese Remainder
Theorem for possibly non-coprime moduli, diagonal-shift congruence orbits on product residue
rings, the canonical prime-valuation decomposition of pairs of positive integers governing
`lcm`-preserving divisors, largest proper divisors via minimal prime factors, and a `2`-adic
congruence bridge. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `Int.generalizedCRT`: canonical Bézout-reduced representative in `ℕ` for a simultaneous pair of
  congruences `x ≡ a₁ [ZMOD m]` and `x ≡ a₂ [ZMOD n]`.
* `Nat.eqValPart`, `Nat.gtValPart`, `Nat.ltValPart`: canonical pairwise coprime prime-valuation
  parts splitting `m`, `n`, `Nat.gcd m n`, and `Nat.lcm m n`.

## Main results

* `Int.exists_modEq_and_modEq_iff_gcd_dvd`, `Int.modEq_and_modEq_iff_modEq_lcm_nat`,
  `Int.existsUnique_modEq_and_modEq`: solvability criterion `gcd(m, n) ∣ a₁ - a₂`, uniqueness
  modulo `lcm(m, n)`, and unique representative in `[0, lcm(m, n))` for `m, n > 0`.
* `Int.exists_add_modEq_iff_gcd_dvd`, `Int.existsUnique_add_modEq_zero_left`,
  `Int.existsUnique_add_modEq_zero_right`: solvability of diagonal-shift congruences and unique
  canonical orbit representatives `(0, r)` and `(r, 0)` with `r < gcd(m, n)`.
* `Nat.lcm_eq_lcm_and_lcm_eq_lcm_iff`, `Nat.lcm_eq_lcm_and_lcm_eq_lcm_iff_exists_dvd`,
  `Nat.forall_lcm_eq_imp_eq_lcm_iff`: prime-valuation characterization, parametric classification,
  and uniqueness criterion for `lcm`-preserving divisors.
* `Nat.div_minFac_dvd_and_lt`, `Nat.le_div_minFac_of_dvd_of_lt`, `Nat.dvd_div_minFac_iff`,
  `Nat.dvd_div_minFac_of_dvd_of_lt_of_isPrimePow`, `Nat.not_forall_dvd_div_minFac`: sharp
  largest proper divisor bound `k ≤ m / m.minFac`, exact divisibility criteria, and composite
  counterexample `(m, k) = (12, 4)`.
* `Int.two_pow_factorization_dvd_sub_of_modEq`: `2`-adic valuation transfer across coprime moduli.

## References

* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990]
  (1990), Graduate Texts in Mathematics 84, xiv+389, Chapters 1 and 3,
  doi:10.1007/978-1-4757-2103-4, ISBN 0-387-97329-X.
* [H. Cohen, *A Course in Computational Algebraic Number Theory*][cohen1993] (1993), Graduate Texts
  in Mathematics 138, Chapter 1, Section 1.3, doi:10.1007/978-3-662-02945-9.
* Lukas Kölsch, Lucas Krompholz, Gohar M. Kyureghyan, *Factorization and irreducibility of
  composed products*, arXiv:2402.14613 (2024) (source licensed under CC BY 4.0).

## Tags

Chinese remainder theorem, congruences, lcm, factorization, p-adic valuation
-/

public section

namespace Int

/-! ### Generalized Chinese Remainder Theorem for possibly non-coprime moduli -/

/-- A system of two integer congruences `x ≡ a₁ [ZMOD m]` and `x ≡ a₂ [ZMOD n]` admits a
simultaneous integer solution if and only if `Nat.gcd m n` divides `a₁ - a₂`. Holds for all
natural-number moduli `m, n : ℕ`, including `0`. -/
theorem exists_modEq_and_modEq_iff_gcd_dvd (a₁ a₂ : ℤ) (m n : ℕ) :
    (∃ x : ℤ, x ≡ a₁ [ZMOD m] ∧ x ≡ a₂ [ZMOD n]) ↔ (Nat.gcd m n : ℤ) ∣ a₁ - a₂ := by
  rw [Int.exists_modEq_and_modEq_iff_modEq_gcd, Int.gcd_natCast_natCast, Int.modEq_iff_dvd,
    ← Int.dvd_neg, neg_sub]

/-- Two integers are simultaneously congruent modulo `m` and modulo `n` if and only if they are
congruent modulo `Nat.lcm m n`. -/
theorem modEq_and_modEq_iff_modEq_lcm_nat (x y : ℤ) (m n : ℕ) :
    x ≡ y [ZMOD m] ∧ x ≡ y [ZMOD n] ↔ x ≡ y [ZMOD Nat.lcm m n] := by
  rw [Int.modEq_and_modEq_iff_modEq_lcm, Int.lcm_natCast_natCast]

/-- Two integers congruent to the same residues modulo `m` and `n` are congruent modulo
`Nat.lcm m n`. -/
theorem modEq_lcm_of_modEq_and_modEq {x y a₁ a₂ : ℤ} {m n : ℕ}
    (hx₁ : x ≡ a₁ [ZMOD m]) (hx₂ : x ≡ a₂ [ZMOD n])
    (hy₁ : y ≡ a₁ [ZMOD m]) (hy₂ : y ≡ a₂ [ZMOD n]) :
    x ≡ y [ZMOD Nat.lcm m n] :=
  (modEq_and_modEq_iff_modEq_lcm_nat x y m n).mp ⟨hx₁.trans hy₁.symm, hx₂.trans hy₂.symm⟩

/-- Canonical Bézout-reduced representative in `ℕ` for a pair of congruences `x ≡ a₁ [ZMOD m]` and
`x ≡ a₂ [ZMOD n]`. When `0 < m`, `0 < n`, and `Nat.gcd m n ∣ a₁ - a₂`, this yields the unique
solution in `[0, Nat.lcm m n)`. -/
@[expose] def generalizedCRT (a₁ a₂ : ℤ) (m n : ℕ) : ℕ :=
  ((a₁ - (m : ℤ) * (Nat.gcdA m n * ((a₁ - a₂) / Nat.gcd m n))) % Nat.lcm m n).toNat

/-- Definitional formula for `Int.generalizedCRT`. -/
theorem generalizedCRT_def (a₁ a₂ : ℤ) (m n : ℕ) :
    generalizedCRT a₁ a₂ m n =
      ((a₁ - (m : ℤ) * (Nat.gcdA m n * ((a₁ - a₂) / Nat.gcd m n))) % Nat.lcm m n).toNat :=
  rfl

/-- For positive moduli `m, n > 0`, `Int.generalizedCRT a₁ a₂ m n` lies strictly below
`Nat.lcm m n`. -/
theorem generalizedCRT_lt (a₁ a₂ : ℤ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    generalizedCRT a₁ a₂ m n < Nat.lcm m n := by
  rw [generalizedCRT_def]
  have hlcm : (0 : ℤ) < Nat.lcm m n := Int.natCast_pos.mpr (Nat.lcm_pos hm hn)
  rw [Int.toNat_lt (Int.emod_nonneg _ hlcm.ne')]
  exact Int.emod_lt_of_pos _ hlcm

private theorem generalizedCRT_cast_eq (a₁ a₂ : ℤ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (generalizedCRT a₁ a₂ m n : ℤ) =
      (a₁ - (m : ℤ) * (Nat.gcdA m n * ((a₁ - a₂) / Nat.gcd m n))) % Nat.lcm m n := by
  have hlcm : (Nat.lcm m n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.lcm_pos hm hn).ne'
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hlcm)

/-- When `m, n > 0`, `Int.generalizedCRT a₁ a₂ m n` satisfies the first congruence
`x ≡ a₁ [ZMOD m]`. -/
theorem generalizedCRT_modEq_left (a₁ a₂ : ℤ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (generalizedCRT a₁ a₂ m n : ℤ) ≡ a₁ [ZMOD m] := by
  rw [generalizedCRT_cast_eq a₁ a₂ hm hn]
  have hmod :
      (a₁ - (m : ℤ) * (Nat.gcdA m n * ((a₁ - a₂) / Nat.gcd m n))) % Nat.lcm m n ≡
        a₁ - (m : ℤ) * (Nat.gcdA m n * ((a₁ - a₂) / Nat.gcd m n)) [ZMOD Nat.lcm m n] :=
    Int.mod_modEq _ _
  have hm_lcm : (m : ℤ) ∣ Nat.lcm m n := Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left m n)
  exact (hmod.of_dvd hm_lcm).trans (Int.sub_modulus_mul_modEq_iff.mpr .rfl)

/-- When `m, n > 0` and `Nat.gcd m n ∣ a₁ - a₂`, `Int.generalizedCRT a₁ a₂ m n` satisfies the
second congruence `x ≡ a₂ [ZMOD n]`. -/
theorem generalizedCRT_modEq_right {a₁ a₂ : ℤ} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hdvd : (Nat.gcd m n : ℤ) ∣ a₁ - a₂) :
    (generalizedCRT a₁ a₂ m n : ℤ) ≡ a₂ [ZMOD n] := by
  rw [generalizedCRT_cast_eq a₁ a₂ hm hn]
  have hmod :
      (a₁ - (m : ℤ) * (Nat.gcdA m n * ((a₁ - a₂) / Nat.gcd m n))) % Nat.lcm m n ≡
        a₁ - (m : ℤ) * (Nat.gcdA m n * ((a₁ - a₂) / Nat.gcd m n)) [ZMOD Nat.lcm m n] :=
    Int.mod_modEq _ _
  have hn_lcm : (n : ℤ) ∣ Nat.lcm m n := Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right m n)
  refine (hmod.of_dvd hn_lcm).trans ?_
  rw [Int.modEq_iff_dvd]
  refine ⟨-(Nat.gcdB m n * ((a₁ - a₂) / Nat.gcd m n)), ?_⟩
  have hq : (Nat.gcd m n : ℤ) * ((a₁ - a₂) / Nat.gcd m n) = a₁ - a₂ :=
    Int.mul_ediv_cancel' hdvd
  have hbez : (Nat.gcd m n : ℤ) = m * Nat.gcdA m n + n * Nat.gcdB m n :=
    Nat.gcd_eq_gcd_ab m n
  calc
    a₂ - (a₁ - (m : ℤ) * (Nat.gcdA m n * ((a₁ - a₂) / Nat.gcd m n)))
      = (m : ℤ) * Nat.gcdA m n * ((a₁ - a₂) / Nat.gcd m n) - (a₁ - a₂) := by ring
    _ = ((m : ℤ) * Nat.gcdA m n - (Nat.gcd m n : ℤ)) * ((a₁ - a₂) / Nat.gcd m n) := by
          nth_rw 2 [← hq]; ring
    _ = (n : ℤ) * -(Nat.gcdB m n * ((a₁ - a₂) / Nat.gcd m n)) := by rw [hbez]; ring

/-- When both residues coincide, `Int.generalizedCRT a a m n` reduces to `(a % Nat.lcm m n).toNat`.
-/
@[simp]
theorem generalizedCRT_self (a : ℤ) (m n : ℕ) :
    generalizedCRT a a m n = (a % Nat.lcm m n).toNat := by
  simp [generalizedCRT_def]

/-- For unit moduli `m = 1` and `n = 1`, `Int.generalizedCRT a₁ a₂ 1 1` vanishes. -/
@[simp]
theorem generalizedCRT_one_one (a₁ a₂ : ℤ) : generalizedCRT a₁ a₂ 1 1 = 0 := by
  simp [generalizedCRT_def]

/-- **Generalized Chinese Remainder Theorem (Existence and Uniqueness)**: for positive moduli
`m, n > 0` satisfying `(Nat.gcd m n : ℤ) ∣ a₁ - a₂`, there exists a unique natural number
`x < Nat.lcm m n` solving `x ≡ a₁ [ZMOD m]` and `x ≡ a₂ [ZMOD n]`. -/
theorem existsUnique_modEq_and_modEq {a₁ a₂ : ℤ} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hdvd : (Nat.gcd m n : ℤ) ∣ a₁ - a₂) :
    ∃! x : ℕ, x < Nat.lcm m n ∧ (x : ℤ) ≡ a₁ [ZMOD m] ∧ (x : ℤ) ≡ a₂ [ZMOD n] := by
  refine ⟨generalizedCRT a₁ a₂ m n, ⟨generalizedCRT_lt a₁ a₂ hm hn,
    generalizedCRT_modEq_left a₁ a₂ hm hn, generalizedCRT_modEq_right hm hn hdvd⟩, ?_⟩
  rintro y ⟨hy_lt, hy₁, hy₂⟩
  have hlcm : (y : ℤ) ≡ (generalizedCRT a₁ a₂ m n : ℤ) [ZMOD Nat.lcm m n] :=
    modEq_lcm_of_modEq_and_modEq hy₁ hy₂
      (generalizedCRT_modEq_left a₁ a₂ hm hn) (generalizedCRT_modEq_right hm hn hdvd)
  rw [Int.natCast_modEq_iff] at hlcm
  exact hlcm.eq_of_lt_of_lt hy_lt (generalizedCRT_lt a₁ a₂ hm hn)

/-- Classical coprime Chinese Remainder Theorem deduced from `Int.existsUnique_modEq_and_modEq`. -/
theorem existsUnique_modEq_and_modEq_of_coprime (a₁ a₂ : ℤ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    ∃! x : ℕ, x < m * n ∧ (x : ℤ) ≡ a₁ [ZMOD m] ∧ (x : ℤ) ≡ a₂ [ZMOD n] := by
  have hdvd : (Nat.gcd m n : ℤ) ∣ a₁ - a₂ := by
    rw [hcop.gcd_eq_one, Nat.cast_one]
    exact one_dvd _
  simpa [hcop.lcm_eq_mul] using existsUnique_modEq_and_modEq hm hn hdvd

/-! ### Diagonal-shift congruences and canonical orbit representatives -/

/-- Shifting an additive congruence `i + t ≡ u [ZMOD m]` to isolate `t`. -/
theorem add_modEq_iff_modEq_sub (i t u : ℤ) (m : ℕ) :
    i + t ≡ u [ZMOD m] ↔ t ≡ u - i [ZMOD m] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  have h : u - (i + t) = (u - i) - t := by ring
  rw [h]

/-- **Diagonal-shift congruence criterion**: a pair `(i, j)` can be shifted by a common integer
`t` to match `(u, v)` modulo `(m, n)` if and only if `Nat.gcd m n` divides `(u - i) - (v - j)`. -/
theorem exists_add_modEq_iff_gcd_dvd (u v i j : ℤ) (m n : ℕ) :
    (∃ t : ℤ, i + t ≡ u [ZMOD m] ∧ j + t ≡ v [ZMOD n]) ↔
      (Nat.gcd m n : ℤ) ∣ (u - i) - (v - j) := by
  simp_rw [add_modEq_iff_modEq_sub]
  exact exists_modEq_and_modEq_iff_gcd_dvd (u - i) (v - j) m n

/-- Two pairs `(i₁, j₁)` and `(i₂, j₂)` lie in the same diagonal-shift orbit modulo `(m, n)` if and
only if their coordinate differences `i₁ - j₁` and `i₂ - j₂` are congruent modulo `Nat.gcd m n`. -/
theorem exists_add_modEq_pair_iff_sub_modEq (i₁ j₁ i₂ j₂ : ℤ) (m n : ℕ) :
    (∃ t : ℤ, i₁ + t ≡ i₂ [ZMOD m] ∧ j₁ + t ≡ j₂ [ZMOD n]) ↔
      i₁ - j₁ ≡ i₂ - j₂ [ZMOD Nat.gcd m n] := by
  rw [exists_add_modEq_iff_gcd_dvd, Int.modEq_iff_dvd]
  have h : (i₂ - i₁) - (j₂ - j₁) = (i₂ - j₂) - (i₁ - j₁) := by ring
  rw [h]

/-- Every integer `a` has a unique residue `r : ℕ` with `r < k` modulo a positive natural number
`k > 0`. -/
theorem existsUnique_nat_modEq (a : ℤ) {k : ℕ} (hk : 0 < k) :
    ∃! r : ℕ, r < k ∧ (r : ℤ) ≡ a [ZMOD k] := by
  obtain ⟨r, hr_lt, hr_mod⟩ := Int.existsUnique_equiv_nat a (Int.natCast_pos.mpr hk)
  refine ⟨r, ⟨Int.ofNat_lt.mp hr_lt, hr_mod⟩, ?_⟩
  rintro s ⟨hs_lt, hs_mod⟩
  have hsr : (s : ℤ) ≡ (r : ℤ) [ZMOD k] := hs_mod.trans hr_mod.symm
  rw [Int.natCast_modEq_iff] at hsr
  exact hsr.eq_of_lt_of_lt hs_lt (Int.ofNat_lt.mp hr_lt)

private theorem gcd_pos_of_pos_of_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    0 < Nat.gcd m n := by
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  obtain ⟨rfl, rfl⟩ := Nat.gcd_eq_zero_iff.mp h
  omega

/-- **Canonical diagonal-orbit representative (left-zero normalization)**: for positive moduli
`m, n > 0` and any `(i, j) : ℤ × ℤ`, there exists a unique `r : ℕ` with `r < Nat.gcd m n` such
that `(i, j)` is diagonally congruent to `(0, r)` modulo `(m, n)`. -/
theorem existsUnique_add_modEq_zero_left {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (i j : ℤ) :
    ∃! r : ℕ, r < Nat.gcd m n ∧
      ∃ t : ℤ, i + t ≡ 0 [ZMOD m] ∧ j + t ≡ (r : ℤ) [ZMOD n] := by
  have hgcd : 0 < Nat.gcd m n := gcd_pos_of_pos_of_pos hm hn
  have hiff : ∀ r : ℕ,
      (∃ t : ℤ, i + t ≡ 0 [ZMOD m] ∧ j + t ≡ (r : ℤ) [ZMOD n]) ↔
        (r : ℤ) ≡ j - i [ZMOD Nat.gcd m n] := by
    intro r
    rw [exists_add_modEq_iff_gcd_dvd, Int.modEq_iff_dvd]
    have h : (0 - i) - ((r : ℤ) - j) = (j - i) - (r : ℤ) := by ring
    rw [h]
  simp_rw [hiff]
  exact existsUnique_nat_modEq (j - i) hgcd

/-- **Canonical diagonal-orbit representative (right-zero normalization)**: for positive moduli
`m, n > 0` and any `(i, j) : ℤ × ℤ`, there exists a unique `r : ℕ` with `r < Nat.gcd m n` such
that `(i, j)` is diagonally congruent to `(r, 0)` modulo `(m, n)`. -/
theorem existsUnique_add_modEq_zero_right {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (i j : ℤ) :
    ∃! r : ℕ, r < Nat.gcd m n ∧
      ∃ t : ℤ, i + t ≡ (r : ℤ) [ZMOD m] ∧ j + t ≡ 0 [ZMOD n] := by
  have hgcd : 0 < Nat.gcd m n := gcd_pos_of_pos_of_pos hm hn
  have hiff : ∀ r : ℕ,
      (∃ t : ℤ, i + t ≡ (r : ℤ) [ZMOD m] ∧ j + t ≡ 0 [ZMOD n]) ↔
        (r : ℤ) ≡ i - j [ZMOD Nat.gcd m n] := by
    intro r
    rw [exists_add_modEq_iff_gcd_dvd, Int.modEq_iff_dvd, ← Int.dvd_neg]
    have h : -(((r : ℤ) - i) - (0 - j)) = (i - j) - (r : ℤ) := by ring
    rw [h]
  simp_rw [hiff]
  exact existsUnique_nat_modEq (i - j) hgcd

end Int

namespace Nat

/-! ### LCM-preserving divisors and canonical prime-valuation decomposition -/

private theorem max_eq_max_and_max_eq_max_iff (a b c : ℕ) :
    (max c a = max a b ∧ max c b = max a b) ↔ (c ≤ max a b ∧ (a ≠ b → c = max a b)) := by
  omega

/-- A positive natural number `r` satisfies `Nat.lcm r m = Nat.lcm m n = Nat.lcm r n` if and
only if `r ∣ Nat.lcm m n` and for every prime `p` where `m` and `n` have unequal $p$-adic
valuations, `r` attains `max (m.factorization p) (n.factorization p)`. -/
theorem lcm_eq_lcm_and_lcm_eq_lcm_iff {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) :
    (Nat.lcm r m = Nat.lcm m n ∧ Nat.lcm r n = Nat.lcm m n) ↔
      (r ∣ Nat.lcm m n ∧
        ∀ p : ℕ, p.Prime → m.factorization p ≠ n.factorization p →
          r.factorization p = max (m.factorization p) (n.factorization p)) := by
  have hm0 : m ≠ 0 := hm.ne'
  have hn0 : n ≠ 0 := hn.ne'
  have hr0 : r ≠ 0 := hr.ne'
  have hlcm0 : Nat.lcm m n ≠ 0 := Nat.lcm_ne_zero hm0 hn0
  have hrm0 : Nat.lcm r m ≠ 0 := Nat.lcm_ne_zero hr0 hm0
  have hrn0 : Nat.lcm r n ≠ 0 := Nat.lcm_ne_zero hr0 hn0
  rw [← Nat.factorization_prime_le_iff_dvd hr0 hlcm0]
  have hpt : ∀ p : ℕ,
      (max (r.factorization p) (m.factorization p) =
          max (m.factorization p) (n.factorization p) ∧
        max (r.factorization p) (n.factorization p) =
          max (m.factorization p) (n.factorization p)) ↔
      (r.factorization p ≤ max (m.factorization p) (n.factorization p) ∧
        (m.factorization p ≠ n.factorization p →
          r.factorization p = max (m.factorization p) (n.factorization p))) :=
    fun p ↦ max_eq_max_and_max_eq_max_iff (m.factorization p) (n.factorization p)
      (r.factorization p)
  constructor
  · rintro ⟨hrm, hrn⟩
    have hrm_p : ∀ p : ℕ, max (r.factorization p) (m.factorization p) =
        max (m.factorization p) (n.factorization p) := by
      intro p
      have h := DFunLike.congr_fun (congrArg Nat.factorization hrm) p
      rwa [Nat.factorization_lcm hr0 hm0, Nat.factorization_lcm hm0 hn0,
        Finsupp.sup_apply, Finsupp.sup_apply] at h
    have hrn_p : ∀ p : ℕ, max (r.factorization p) (n.factorization p) =
        max (m.factorization p) (n.factorization p) := by
      intro p
      have h := DFunLike.congr_fun (congrArg Nat.factorization hrn) p
      rwa [Nat.factorization_lcm hr0 hn0, Nat.factorization_lcm hm0 hn0,
        Finsupp.sup_apply, Finsupp.sup_apply] at h
    refine ⟨fun p _ ↦ ?_, fun p _ hne ↦ ?_⟩
    · rw [Nat.factorization_lcm hm0 hn0, Finsupp.sup_apply]
      exact (hpt p).mp ⟨hrm_p p, hrn_p p⟩ |>.1
    · exact (hpt p).mp ⟨hrm_p p, hrn_p p⟩ |>.2 hne
  · rintro ⟨hle, heq⟩
    have hboth : ∀ p : ℕ,
        max (r.factorization p) (m.factorization p) =
          max (m.factorization p) (n.factorization p) ∧
        max (r.factorization p) (n.factorization p) =
          max (m.factorization p) (n.factorization p) := by
      intro p
      by_cases hp : p.Prime
      · have h1 := hle p hp
        rw [Nat.factorization_lcm hm0 hn0, Finsupp.sup_apply] at h1
        exact (hpt p).mpr ⟨h1, heq p hp⟩
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    constructor
    · apply Nat.eq_of_factorization_eq hrm0 hlcm0
      intro p
      rw [Nat.factorization_lcm hr0 hm0, Nat.factorization_lcm hm0 hn0,
        Finsupp.sup_apply, Finsupp.sup_apply]
      exact (hboth p).1
    · apply Nat.eq_of_factorization_eq hrn0 hlcm0
      intro p
      rw [Nat.factorization_lcm hr0 hn0, Nat.factorization_lcm hm0 hn0,
        Finsupp.sup_apply, Finsupp.sup_apply]
      exact (hboth p).2

/-- The equal-valuation part of `m` and `n`: the product of `p ^ (m.factorization p)` over all
primes `p` with `m.factorization p = n.factorization p`. -/
@[expose] def eqValPart (m n : ℕ) : ℕ :=
  m.factorization.prod fun p k ↦ if m.factorization p = n.factorization p then p ^ k else 1

/-- The strictly-greater-valuation part of `m` relative to `n`: the product of
`p ^ (m.factorization p)` over all primes `p` with `n.factorization p < m.factorization p`. -/
@[expose] def gtValPart (m n : ℕ) : ℕ :=
  m.factorization.prod fun p k ↦ if n.factorization p < m.factorization p then p ^ k else 1

/-- The strictly-lesser-valuation part of `m` relative to `n`: the product of
`p ^ (m.factorization p)` over all primes `p` with `m.factorization p < n.factorization p`. -/
@[expose] def ltValPart (m n : ℕ) : ℕ :=
  m.factorization.prod fun p k ↦ if m.factorization p < n.factorization p then p ^ k else 1

/-- Definitional formula for `Nat.eqValPart`. -/
theorem eqValPart_def (m n : ℕ) :
    eqValPart m n =
      m.factorization.prod fun p k ↦ if m.factorization p = n.factorization p then p ^ k else 1 :=
  rfl

/-- Definitional formula for `Nat.gtValPart`. -/
theorem gtValPart_def (m n : ℕ) :
    gtValPart m n =
      m.factorization.prod fun p k ↦ if n.factorization p < m.factorization p then p ^ k else 1 :=
  rfl

/-- Definitional formula for `Nat.ltValPart`. -/
theorem ltValPart_def (m n : ℕ) :
    ltValPart m n =
      m.factorization.prod fun p k ↦ if m.factorization p < n.factorization p then p ^ k else 1 :=
  rfl

private theorem prod_factorization_ite_eq_filter (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (m.factorization.prod fun p k ↦ if P p then p ^ k else 1) =
      (m.factorization.filter P).prod (· ^ ·) := by
  rw [Finsupp.prod, Finsupp.prod, Finsupp.support_filter, Finset.prod_filter]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  split_ifs with h
  · simp [h]
  · rfl

private theorem filter_le_self (f : ℕ →₀ ℕ) (P : ℕ → Prop) [DecidablePred P] :
    f.filter P ≤ f := by
  intro q
  rw [Finsupp.filter_apply]
  split_ifs <;> simp

private theorem factorization_prod_ite (m : ℕ) (P : ℕ → Prop) [DecidablePred P] (q : ℕ) :
    (m.factorization.prod fun p k ↦ if P p then p ^ k else 1).factorization q =
      if P q then m.factorization q else 0 := by
  rw [prod_factorization_ite_eq_filter,
    Nat.factorization_prod_pow_eq_self_of_le_factorization (filter_le_self m.factorization P),
    Finsupp.filter_apply]

private theorem pos_prod_factorization_ite (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    0 < m.factorization.prod fun p k ↦ if P p then p ^ k else 1 := by
  refine Nat.pos_of_ne_zero (Finsupp.prod_ne_zero_iff.mpr fun p hp ↦ ?_)
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  split_ifs
  · exact pow_ne_zero _ hprime.ne_zero
  · exact one_ne_zero

private theorem coprime_prod_factorization_ite {m₁ m₂ : ℕ}
    {P₁ P₂ : ℕ → Prop} [DecidablePred P₁] [DecidablePred P₂]
    (hdisj : ∀ p : ℕ, ¬(P₁ p ∧ P₂ p)) :
    Nat.Coprime
      (m₁.factorization.prod fun p k ↦ if P₁ p then p ^ k else 1)
      (m₂.factorization.prod fun p k ↦ if P₂ p then p ^ k else 1) := by
  rw [← not_not (a := Nat.Coprime _ _), Nat.Prime.not_coprime_iff_dvd]
  push Not
  intro p hp h1 h2
  have hp1 : 0 < (m₁.factorization.prod fun r k ↦ if P₁ r then r ^ k else 1).factorization p :=
    hp.factorization_pos_of_dvd (pos_prod_factorization_ite m₁ P₁).ne' h1
  have hp2 : 0 < (m₂.factorization.prod fun r k ↦ if P₂ r then r ^ k else 1).factorization p :=
    hp.factorization_pos_of_dvd (pos_prod_factorization_ite m₂ P₂).ne' h2
  rw [factorization_prod_ite] at hp1 hp2
  split_ifs at hp1 hp2 with hP1 hP2
  · exact hdisj p ⟨hP1, hP2⟩
  · omega
  · omega
  · omega

/-- `Nat.eqValPart m n` is always positive. -/
theorem eqValPart_pos (m n : ℕ) : 0 < eqValPart m n :=
  pos_prod_factorization_ite m _

/-- `Nat.gtValPart m n` is always positive. -/
theorem gtValPart_pos (m n : ℕ) : 0 < gtValPart m n :=
  pos_prod_factorization_ite m _

/-- `Nat.ltValPart m n` is always positive. -/
theorem ltValPart_pos (m n : ℕ) : 0 < ltValPart m n :=
  pos_prod_factorization_ite m _

/-- Prime factorization of `Nat.eqValPart m n`. -/
@[simp]
theorem factorization_eqValPart (m n q : ℕ) :
    (eqValPart m n).factorization q =
      if m.factorization q = n.factorization q then m.factorization q else 0 :=
  factorization_prod_ite m _ q

/-- Prime factorization of `Nat.gtValPart m n`. -/
@[simp]
theorem factorization_gtValPart (m n q : ℕ) :
    (gtValPart m n).factorization q =
      if n.factorization q < m.factorization q then m.factorization q else 0 :=
  factorization_prod_ite m _ q

/-- Prime factorization of `Nat.ltValPart m n`. -/
@[simp]
theorem factorization_ltValPart (m n q : ℕ) :
    (ltValPart m n).factorization q =
      if m.factorization q < n.factorization q then m.factorization q else 0 :=
  factorization_prod_ite m _ q

/-- `Nat.eqValPart 0 n` equals `1`. -/
@[simp]
theorem eqValPart_zero_left (n : ℕ) : eqValPart 0 n = 1 := by
  simp [eqValPart_def]

/-- `Nat.eqValPart m 0` equals `1`. -/
@[simp]
theorem eqValPart_zero_right (m : ℕ) : eqValPart m 0 = 1 := by
  apply Nat.eq_of_factorization_eq (eqValPart_pos m 0).ne' Nat.one_ne_zero
  intro p
  simp only [factorization_eqValPart, Nat.factorization_zero, FunLike.coe_zero, Pi.zero_apply]
  split_ifs with h <;> simp [h]

/-- `Nat.gtValPart 0 n` equals `1`. -/
@[simp]
theorem gtValPart_zero_left (n : ℕ) : gtValPart 0 n = 1 := by
  simp [gtValPart_def]

/-- `Nat.ltValPart 0 n` equals `1`. -/
@[simp]
theorem ltValPart_zero_left (n : ℕ) : ltValPart 0 n = 1 := by
  simp [ltValPart_def]

/-- `Nat.ltValPart m 0` equals `1`. -/
@[simp]
theorem ltValPart_zero_right (m : ℕ) : ltValPart m 0 = 1 := by
  simp [ltValPart_def]

/-- `Nat.gtValPart m m` equals `1`. -/
@[simp]
theorem gtValPart_self (m : ℕ) : gtValPart m m = 1 := by
  simp [gtValPart_def]

/-- `Nat.ltValPart m m` equals `1`. -/
@[simp]
theorem ltValPart_self (m : ℕ) : ltValPart m m = 1 := by
  simp [ltValPart_def]

/-- `Nat.eqValPart` is symmetric in its two arguments. -/
theorem eqValPart_comm (m n : ℕ) : eqValPart m n = eqValPart n m := by
  apply Nat.eq_of_factorization_eq (eqValPart_pos m n).ne' (eqValPart_pos n m).ne'
  intro p
  simp only [factorization_eqValPart]
  split_ifs with h1 h2 h2
  · exact h1
  · exact False.elim (h2 h1.symm)
  · exact False.elim (h1 h2.symm)
  · rfl

/-- Canonical three-way coprime factorization of `m > 0` relative to `n`:
`m = Nat.eqValPart m n * Nat.gtValPart m n * Nat.ltValPart m n`. -/
theorem eq_eqValPart_mul_gtValPart_mul_ltValPart {m : ℕ} (hm : 0 < m) (n : ℕ) :
    m = eqValPart m n * gtValPart m n * ltValPart m n := by
  have hprod_ne : eqValPart m n * gtValPart m n * ltValPart m n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (eqValPart_pos m n).ne' (gtValPart_pos m n).ne')
      (ltValPart_pos m n).ne'
  apply Nat.eq_of_factorization_eq hm.ne' hprod_ne
  intro p
  rw [Nat.factorization_mul (mul_ne_zero (eqValPart_pos m n).ne' (gtValPart_pos m n).ne')
      (ltValPart_pos m n).ne',
    Nat.factorization_mul (eqValPart_pos m n).ne' (gtValPart_pos m n).ne']
  simp only [FunLike.coe_add, Pi.add_apply, factorization_eqValPart,
    factorization_gtValPart, factorization_ltValPart]
  rcases lt_trichotomy (m.factorization p) (n.factorization p) with hlt | heq | hgt
  · simp [hlt.ne, hlt.not_gt, hlt]
  · simp [heq]
  · simp [hgt.ne', hgt, hgt.not_gt]

/-- Canonical three-way coprime factorization of `n > 0` relative to `m`:
`n = Nat.eqValPart m n * Nat.gtValPart n m * Nat.ltValPart n m`. -/
theorem eq_eqValPart_mul_gtValPart_mul_ltValPart_right (m : ℕ) {n : ℕ} (hn : 0 < n) :
    n = eqValPart m n * gtValPart n m * ltValPart n m := by
  rw [eqValPart_comm m n]
  exact eq_eqValPart_mul_gtValPart_mul_ltValPart hn m

/-- `Nat.eqValPart m n` and `Nat.gtValPart m n` are coprime. -/
theorem coprime_eqValPart_gtValPart (m n : ℕ) :
    Nat.Coprime (eqValPart m n) (gtValPart m n) :=
  coprime_prod_factorization_ite fun _ ⟨h1, h2⟩ ↦ h2.ne' h1

/-- `Nat.eqValPart m n` and `Nat.ltValPart m n` are coprime. -/
theorem coprime_eqValPart_ltValPart (m n : ℕ) :
    Nat.Coprime (eqValPart m n) (ltValPart m n) :=
  coprime_prod_factorization_ite fun _ ⟨h1, h2⟩ ↦ h2.ne h1

/-- `Nat.gtValPart m n` and `Nat.ltValPart m n` are coprime. -/
theorem coprime_gtValPart_ltValPart (m n : ℕ) :
    Nat.Coprime (gtValPart m n) (ltValPart m n) :=
  coprime_prod_factorization_ite fun _ ⟨h1, h2⟩ ↦ Nat.lt_asymm h1 h2

/-- `Nat.gtValPart m n` and `Nat.gtValPart n m` are coprime. -/
theorem coprime_gtValPart_gtValPart (m n : ℕ) :
    Nat.Coprime (gtValPart m n) (gtValPart n m) :=
  coprime_prod_factorization_ite fun _ ⟨h1, h2⟩ ↦ Nat.lt_asymm h1 h2

/-- `Nat.ltValPart m n` divides `Nat.gtValPart n m`. -/
theorem ltValPart_dvd_gtValPart (m n : ℕ) : ltValPart m n ∣ gtValPart n m := by
  rw [← Nat.factorization_le_iff_dvd (ltValPart_pos m n).ne' (gtValPart_pos n m).ne']
  intro p
  simp only [factorization_ltValPart, factorization_gtValPart]
  split_ifs with h
  · exact h.le
  · exact Nat.zero_le _

/-- Canonical prime-valuation factorization of `Nat.lcm m n` for `m, n > 0`:
`Nat.lcm m n = Nat.eqValPart m n * Nat.gtValPart n m * Nat.gtValPart m n`. -/
theorem lcm_eq_eqValPart_mul_gtValPart_mul_gtValPart {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Nat.lcm m n = eqValPart m n * gtValPart n m * gtValPart m n := by
  have hprod_ne : eqValPart m n * gtValPart n m * gtValPart m n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (eqValPart_pos m n).ne' (gtValPart_pos n m).ne')
      (gtValPart_pos m n).ne'
  apply Nat.eq_of_factorization_eq (Nat.lcm_ne_zero hm.ne' hn.ne') hprod_ne
  intro p
  rw [Nat.factorization_lcm hm.ne' hn.ne',
    Nat.factorization_mul (mul_ne_zero (eqValPart_pos m n).ne' (gtValPart_pos n m).ne')
      (gtValPart_pos m n).ne',
    Nat.factorization_mul (eqValPart_pos m n).ne' (gtValPart_pos n m).ne']
  simp only [Finsupp.sup_apply, FunLike.coe_add, Pi.add_apply,
    factorization_eqValPart, factorization_gtValPart]
  rcases lt_trichotomy (m.factorization p) (n.factorization p) with hlt | heq | hgt
  · simp [hlt.ne, hlt, hlt.not_gt, hlt.le]
  · simp [heq]
  · simp [hgt.ne', hgt.not_gt, hgt, hgt.le]

/-- Canonical prime-valuation factorization of `Nat.gcd m n` for `m, n > 0`:
`Nat.gcd m n = Nat.eqValPart m n * Nat.ltValPart m n * Nat.ltValPart n m`. -/
theorem gcd_eq_eqValPart_mul_ltValPart_mul_ltValPart {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Nat.gcd m n = eqValPart m n * ltValPart m n * ltValPart n m := by
  have hprod_ne : eqValPart m n * ltValPart m n * ltValPart n m ≠ 0 :=
    mul_ne_zero (mul_ne_zero (eqValPart_pos m n).ne' (ltValPart_pos m n).ne')
      (ltValPart_pos n m).ne'
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left n hm).ne' hprod_ne
  intro p
  rw [Nat.factorization_gcd hm.ne' hn.ne',
    Nat.factorization_mul (mul_ne_zero (eqValPart_pos m n).ne' (ltValPart_pos m n).ne')
      (ltValPart_pos n m).ne',
    Nat.factorization_mul (eqValPart_pos m n).ne' (ltValPart_pos m n).ne']
  simp only [Finsupp.inf_apply, FunLike.coe_add, Pi.add_apply,
    factorization_eqValPart, factorization_ltValPart]
  rcases lt_trichotomy (m.factorization p) (n.factorization p) with hlt | heq | hgt
  · simp [hlt.ne, hlt, hlt.not_gt, hlt.le]
  · simp [heq]
  · simp [hgt.ne', hgt.not_gt, hgt, hgt.le]

/-- Complete parameterization of all natural numbers `r` satisfying
`Nat.lcm r m = Nat.lcm m n ∧ Nat.lcm r n = Nat.lcm m n` for positive `m, n > 0`: they are
precisely the products `o' * Nat.gtValPart n m * Nat.gtValPart m n` with
`o' ∣ Nat.eqValPart m n`. -/
theorem lcm_eq_lcm_and_lcm_eq_lcm_iff_exists_dvd {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (r : ℕ) :
    (Nat.lcm r m = Nat.lcm m n ∧ Nat.lcm r n = Nat.lcm m n) ↔
      ∃ o' : ℕ, o' ∣ eqValPart m n ∧ r = o' * gtValPart n m * gtValPart m n := by
  set B := gtValPart n m * gtValPart m n
  have hBpos : 0 < B := mul_pos (gtValPart_pos n m) (gtValPart_pos m n)
  have hlcm_eq : Nat.lcm m n = eqValPart m n * B := by
    rw [lcm_eq_eqValPart_mul_gtValPart_mul_gtValPart hm hn, mul_assoc]
  constructor
  · rintro ⟨hrm, hrn⟩
    have hrpos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · rw [Nat.lcm_zero_left] at hrm
        exact False.elim ((Nat.lcm_pos hm hn).ne' hrm.symm)
      · exact hr
    obtain ⟨hrdvd, hrval⟩ := (lcm_eq_lcm_and_lcm_eq_lcm_iff hm hn hrpos).mp ⟨hrm, hrn⟩
    have hBdvd : B ∣ r := by
      rw [← Nat.factorization_le_iff_dvd hBpos.ne' hrpos.ne']
      intro p
      by_cases hp : p.Prime
      · rw [Nat.factorization_mul (gtValPart_pos n m).ne' (gtValPart_pos m n).ne']
        simp only [FunLike.coe_add, Pi.add_apply, factorization_gtValPart]
        by_cases hne : m.factorization p = n.factorization p
        · simp [hne]
        · have hrp := hrval p hp hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp [hlt, hlt.not_gt, hrp, max_eq_right hlt.le]
          · simp [hgt.not_gt, hgt, hrp, max_eq_left hgt.le]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    refine ⟨r / B, ?_, ?_⟩
    · rw [hlcm_eq] at hrdvd
      obtain ⟨k, hk⟩ := hBdvd
      rw [hk, Nat.mul_div_cancel_left k hBpos]
      rw [hk, mul_comm B k] at hrdvd
      exact (Nat.mul_dvd_mul_iff_right hBpos).mp hrdvd
    · rw [mul_assoc, Nat.div_mul_cancel hBdvd]
  · rintro ⟨o', ho'dvd, rfl⟩
    have ho'pos : 0 < o' := Nat.pos_of_dvd_of_pos ho'dvd (eqValPart_pos m n)
    have hrpos : 0 < o' * gtValPart n m * gtValPart m n :=
      mul_pos (mul_pos ho'pos (gtValPart_pos n m)) (gtValPart_pos m n)
    rw [lcm_eq_lcm_and_lcm_eq_lcm_iff hm hn hrpos]
    refine ⟨?_, ?_⟩
    · rw [hlcm_eq, mul_assoc]
      exact Nat.mul_dvd_mul_right ho'dvd B
    · intro p _hp hne
      have ho'p : o'.factorization p = 0 := by
        have hle := (Nat.factorization_le_iff_dvd ho'pos.ne' (eqValPart_pos m n).ne').mpr ho'dvd p
        have heqp : (eqValPart m n).factorization p = 0 := by
          simp [factorization_eqValPart, hne]
        omega
      rw [Nat.factorization_mul (mul_ne_zero ho'pos.ne' (gtValPart_pos n m).ne')
          (gtValPart_pos m n).ne',
        Nat.factorization_mul ho'pos.ne' (gtValPart_pos n m).ne']
      simp only [FunLike.coe_add, Pi.add_apply, ho'p, zero_add, factorization_gtValPart]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hlt, hlt.not_gt, max_eq_right hlt.le]
      · simp [hgt.not_gt, hgt, max_eq_left hgt.le]

/-- For positive `m, n > 0`, `Nat.eqValPart m n = 1` if and only if every prime `p ∣ m * n`
has distinct $p$-adic valuations in `m` and `n`. -/
theorem eqValPart_eq_one_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    eqValPart m n = 1 ↔
      ∀ p : ℕ, p.Prime → p ∣ m * n → m.factorization p ≠ n.factorization p := by
  constructor
  · intro heq1 p hp hpmn heqp
    have hpos : 0 < (m * n).factorization p :=
      hp.factorization_pos_of_dvd (mul_ne_zero hm.ne' hn.ne') hpmn
    rw [Nat.factorization_mul hm.ne' hn.ne', FunLike.coe_add, Pi.add_apply, heqp] at hpos
    have heq_val : (eqValPart m n).factorization p = m.factorization p := by
      simp [factorization_eqValPart, heqp]
    rw [heq1, Nat.factorization_one, FunLike.coe_zero, Pi.zero_apply] at heq_val
    omega
  · intro hdiff
    apply Nat.eq_of_factorization_eq (eqValPart_pos m n).ne' Nat.one_ne_zero
    intro p
    rw [Nat.factorization_one, FunLike.coe_zero, Pi.zero_apply, factorization_eqValPart]
    split_ifs with heq
    · by_cases hp : p.Prime
      · by_cases hpmn : p ∣ m * n
        · exact False.elim (hdiff p hp hpmn heq)
        · have hnotm : ¬p ∣ m := fun h ↦ hpmn (dvd_mul_of_dvd_left h n)
          exact Nat.factorization_eq_zero_of_not_dvd hnotm
      · exact Nat.factorization_eq_zero_of_not_prime m hp
    · rfl

/-- **Uniqueness criterion for LCM-preserving divisors**: for positive `m, n > 0`, `r = Nat.lcm m n`
is the unique divisor of `Nat.lcm m n` satisfying `Nat.lcm r m = Nat.lcm m n = Nat.lcm r n` if
and only if `m.factorization p ≠ n.factorization p` for every prime `p ∣ m * n`. -/
theorem forall_lcm_eq_imp_eq_lcm_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (∀ r : ℕ, r ∣ Nat.lcm m n → Nat.lcm r m = Nat.lcm m n →
      Nat.lcm r n = Nat.lcm m n → r = Nat.lcm m n) ↔
      ∀ p : ℕ, p.Prime → p ∣ m * n → m.factorization p ≠ n.factorization p := by
  rw [← eqValPart_eq_one_iff hm hn]
  set B := gtValPart n m * gtValPart m n
  have hBpos : 0 < B := mul_pos (gtValPart_pos n m) (gtValPart_pos m n)
  have hlcm_eq : Nat.lcm m n = eqValPart m n * B := by
    rw [lcm_eq_eqValPart_mul_gtValPart_mul_gtValPart hm hn, mul_assoc]
  constructor
  · intro huniq
    have hB_lcm : Nat.lcm B m = Nat.lcm m n ∧ Nat.lcm B n = Nat.lcm m n := by
      rw [lcm_eq_lcm_and_lcm_eq_lcm_iff_exists_dvd hm hn B]
      exact ⟨1, one_dvd _, by simp [B]⟩
    have hB_dvd : B ∣ Nat.lcm m n := by
      rw [hlcm_eq]
      exact dvd_mul_left B _
    have hBeq : B = Nat.lcm m n := huniq B hB_dvd hB_lcm.1 hB_lcm.2
    rw [hlcm_eq] at hBeq
    nth_rw 1 [← one_mul B] at hBeq
    exact (Nat.mul_right_cancel hBpos hBeq).symm
  · intro heq1 r _ hrm hrn
    obtain ⟨o', ho'dvd, hr_eq⟩ := (lcm_eq_lcm_and_lcm_eq_lcm_iff_exists_dvd hm hn r).mp ⟨hrm, hrn⟩
    rw [heq1, Nat.dvd_one] at ho'dvd
    rw [hr_eq, ho'dvd, one_mul, hlcm_eq, heq1, one_mul]

/-! ### Largest proper divisor and 2-adic congruence bridge -/

/-- For `m > 1`, `m / m.minFac` is a proper divisor of `m`. -/
theorem div_minFac_dvd_and_lt {m : ℕ} (hm : 1 < m) :
    m / m.minFac ∣ m ∧ m / m.minFac < m := by
  have hm0 : 0 < m := Nat.zero_lt_of_lt hm
  have hp : Nat.Prime m.minFac := Nat.minFac_prime hm.ne'
  exact ⟨Nat.div_dvd_of_dvd (Nat.minFac_dvd m), Nat.div_lt_self hm0 hp.one_lt⟩

/-- **Largest proper divisor bound**: for `m > 1`, every proper divisor `k ∣ m` with `k < m`
satisfies `k ≤ m / m.minFac`. -/
theorem le_div_minFac_of_dvd_of_lt {m k : ℕ} (hm : 1 < m) (hk : k ∣ m) (hlt : k < m) :
    k ≤ m / m.minFac := by
  obtain ⟨q, hq⟩ := hk
  have hqgt : 1 < q := by
    by_contra hle
    have hqle : q ≤ 1 := Nat.le_of_not_lt hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hqle with rfl | rfl
    · simp at hq
      omega
    · simp only [mul_one] at hq
      omega
  have hp : q.minFac.Prime := Nat.minFac_prime hqgt.ne'
  have hpm : q.minFac ∣ m := hq ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd q) k
  have hmin_le : m.minFac ≤ q.minFac := Nat.minFac_le_of_dvd hp.two_le hpm
  have hq_le : q.minFac ≤ q := Nat.minFac_le (Nat.zero_lt_of_lt hqgt)
  rw [Nat.le_div_iff_mul_le (Nat.minFac_pos m)]
  calc
    k * m.minFac ≤ k * q := Nat.mul_le_mul_left k (hmin_le.trans hq_le)
    _ = m := hq.symm

/-- Exact characterization of divisors `k ∣ m` that divide `m / m.minFac`: `k ∣ m / m.minFac` if
and only if `k * m.minFac ∣ m`. -/
theorem dvd_div_minFac_iff (m k : ℕ) :
    k ∣ m / m.minFac ↔ k * m.minFac ∣ m := by
  rw [Nat.dvd_div_iff_mul_dvd (Nat.minFac_dvd m), mul_comm]

/-- A divisor `k ∣ m` coprime to `m.minFac` divides `m / m.minFac`. -/
theorem dvd_div_minFac_of_dvd_of_coprime {m k : ℕ}
    (hk : k ∣ m) (hcop : Nat.Coprime k m.minFac) :
    k ∣ m / m.minFac := by
  rw [dvd_div_minFac_iff]
  exact hcop.mul_dvd_of_dvd_of_dvd hk (Nat.minFac_dvd m)

/-- A divisor `k ∣ m` divides `m / m.minFac` whenever `m.minFac ∣ m / k`. -/
theorem dvd_div_minFac_of_dvd_of_minFac_dvd_div {m k : ℕ}
    (hk : k ∣ m) (hmin : m.minFac ∣ m / k) :
    k ∣ m / m.minFac := by
  rw [dvd_div_minFac_iff]
  obtain ⟨q, hq⟩ := hmin
  have hkm : k * (m / k) = m := Nat.mul_div_cancel' hk
  refine ⟨q, ?_⟩
  calc
    m = k * (m / k) := hkm.symm
    _ = k * (m.minFac * q) := by rw [hq]
    _ = k * m.minFac * q := by ring

/-- A divisor `k ∣ m` divides `m / m.minFac` whenever the `m.minFac`-adic valuation of `k` is
strictly smaller than that of `m`. -/
theorem dvd_div_minFac_of_dvd_of_factorization_lt {m k : ℕ}
    (hm : 1 < m) (hk : k ∣ m) (hval : k.factorization m.minFac < m.factorization m.minFac) :
    k ∣ m / m.minFac := by
  have hm0 : 0 < m := Nat.zero_lt_of_lt hm
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hk hm0
  have hp : Nat.Prime m.minFac := Nat.minFac_prime hm.ne'
  rw [dvd_div_minFac_iff, ← Nat.factorization_le_iff_dvd (mul_ne_zero hk0.ne' hp.ne_zero) hm0.ne']
  intro q
  rw [Nat.factorization_mul hk0.ne' hp.ne_zero, hp.factorization, FunLike.coe_add, Pi.add_apply]
  rcases eq_or_ne q m.minFac with rfl | hne
  · rw [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_eq_of_ne hne, add_zero]
    exact (Nat.factorization_le_iff_dvd hk0.ne' hm0.ne').mpr hk q

/-- When `m` is a prime power (`IsPrimePow m`), every proper divisor `k < m` divides
`m / m.minFac`. -/
theorem dvd_div_minFac_of_dvd_of_lt_of_isPrimePow {m k : ℕ}
    (hm : IsPrimePow m) (hk : k ∣ m) (hlt : k < m) :
    k ∣ m / m.minFac := by
  have hm1 : 1 < m := hm.one_lt
  have hm0 : 0 < m := Nat.zero_lt_of_lt hm1
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hk hm0
  obtain ⟨p, e, hp, he, rfl⟩ := hm
  have hp' : Nat.Prime p := Nat.prime_iff.mpr hp
  have hmin : (p ^ e).minFac = p := hp'.pow_minFac he.ne'
  refine dvd_div_minFac_of_dvd_of_factorization_lt hm1 hk ?_
  rw [hmin, hp'.factorization_pow, Finsupp.single_eq_same]
  by_contra hge
  have hle : e ≤ k.factorization p := Nat.le_of_not_lt hge
  have hdvd : p ^ e ∣ k := by
    rw [← Nat.factorization_le_iff_dvd hm0.ne' hk0.ne']
    intro q
    rw [hp'.factorization_pow]
    rcases eq_or_ne q p with rfl | hne
    · rw [Finsupp.single_eq_same]
      exact hle
    · rw [Finsupp.single_eq_of_ne hne]
      exact Nat.zero_le _
  exact Nat.not_le_of_gt hlt (Nat.le_of_dvd hk0 hdvd)

/-- Counterexample showing that `k ∣ m / m.minFac` does not hold in general for composite `m` with
multiple prime factors: for `m = 12` and `k = 4`, we have `1 < 12`, `4 ∣ 12`, and `4 < 12`, yet
`12 / 12.minFac = 6` and `¬(4 ∣ 6)`. -/
theorem not_forall_dvd_div_minFac :
    ¬ (∀ m k : ℕ, 1 < m → k ∣ m → k < m → k ∣ m / m.minFac) := by
  intro h
  have hdvd : 4 ∣ 12 / (12 : ℕ).minFac := h 12 4 (by omega) ⟨3, rfl⟩ (by omega)
  have hmin : (12 : ℕ).minFac = 2 := by decide
  rw [hmin] at hdvd
  omega

end Nat

namespace Int

/-- **$2$-adic congruence bridge**: if `m, n > 0` are coprime with `2 ∣ m`, and `s ≡ k [ZMOD m]`
and `t ≡ 0 [ZMOD m]`, then `2 ^ (m * n).factorization 2` divides `t - s` if and only if
`2 ^ m.factorization 2` divides `k`. -/
theorem two_pow_factorization_dvd_sub_of_modEq {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) (h2m : 2 ∣ m)
    {k s t : ℤ} (hsm : s ≡ k [ZMOD m]) (htm : t ≡ 0 [ZMOD m]) :
    (2 ^ (m * n).factorization 2 : ℤ) ∣ t - s ↔ (2 ^ m.factorization 2 : ℤ) ∣ k := by
  have hnot2n : ¬(2 ∣ n) := fun h2n ↦ by
    have h2gcd : 2 ∣ Nat.gcd m n := Nat.dvd_gcd h2m h2n
    rw [hcop.gcd_eq_one] at h2gcd
    omega
  have hfac_eq : (m * n).factorization 2 = m.factorization 2 := by
    rw [Nat.factorization_mul hm.ne' hn.ne', FunLike.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot2n, add_zero]
  rw [hfac_eq]
  have hpow_dvd_m : (2 ^ m.factorization 2 : ℤ) ∣ (m : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd m 2)
  have hs2 : s ≡ k [ZMOD (2 ^ m.factorization 2 : ℕ)] := hsm.of_dvd hpow_dvd_m
  have ht2 : t ≡ 0 [ZMOD (2 ^ m.factorization 2 : ℕ)] := htm.of_dvd hpow_dvd_m
  have hsub2 : t - s ≡ -k [ZMOD (2 ^ m.factorization 2 : ℕ)] := by
    simpa using ht2.sub hs2
  have hdvd_iff :
      (2 ^ m.factorization 2 : ℤ) ∣ t - s ↔ (2 ^ m.factorization 2 : ℤ) ∣ -k := by
    simpa [Nat.cast_pow] using hsub2.dvd_iff
  exact hdvd_iff.trans Int.dvd_neg

end Int

/-! ### Concrete non-vacuity and separation witnesses -/

namespace Int

/-- Non-vacuity witness for `Int.existsUnique_modEq_and_modEq` at `(m, n) = (12, 18)`:
`x = 29 < 36 = Nat.lcm 12 18` solves `x ≡ 5 [ZMOD 12]` and `x ≡ 11 [ZMOD 18]`. -/
theorem witness_generalizedCRT_12_18 :
    Int.generalizedCRT 5 11 12 18 = 29 ∧
      (29 : ℤ) ≡ 5 [ZMOD (12 : ℕ)] ∧ (29 : ℤ) ≡ 11 [ZMOD (18 : ℕ)] := by
  refine ⟨?_, by decide, by decide⟩
  have huniq := Int.existsUnique_modEq_and_modEq (a₁ := 5) (a₂ := 11) (m := 12) (n := 18)
    (by omega) (by omega) (by decide)
  have hcrt : Int.generalizedCRT 5 11 12 18 < Nat.lcm 12 18 ∧
      (Int.generalizedCRT 5 11 12 18 : ℤ) ≡ 5 [ZMOD (12 : ℕ)] ∧
      (Int.generalizedCRT 5 11 12 18 : ℤ) ≡ 11 [ZMOD (18 : ℕ)] :=
    ⟨Int.generalizedCRT_lt 5 11 (by omega) (by omega),
      Int.generalizedCRT_modEq_left 5 11 (by omega) (by omega),
      Int.generalizedCRT_modEq_right (by omega) (by omega) (by decide)⟩
  have h29 : 29 < Nat.lcm 12 18 ∧ (29 : ℤ) ≡ 5 [ZMOD (12 : ℕ)] ∧
      (29 : ℤ) ≡ 11 [ZMOD (18 : ℕ)] := by decide
  exact huniq.unique hcrt h29

/-- Obstruction witness at `(m, n) = (12, 18)`: since `Nat.gcd 12 18 = 6` does not divide
`5 - 7 = -2`, `x ≡ 5 [ZMOD 12]` and `x ≡ 7 [ZMOD 18]` has no integer solution. -/
theorem witness_not_exists_modEq_12_18 :
    ¬ ∃ x : ℤ, x ≡ 5 [ZMOD (12 : ℕ)] ∧ x ≡ 7 [ZMOD (18 : ℕ)] := by
  rw [Int.exists_modEq_and_modEq_iff_gcd_dvd]
  decide

/-- Canonical diagonal-orbit representative witness for `(i, j) = (2, 5)` modulo `(12, 18)`:
`r = 3 < 6 = Nat.gcd 12 18` is the unique representative with `(2 + t, 5 + t) ≡ (0, r)`. -/
theorem witness_diag_orbit_12_18 :
    (3 < Nat.gcd 12 18 ∧
        ∃ t : ℤ, 2 + t ≡ 0 [ZMOD (12 : ℕ)] ∧ 5 + t ≡ (3 : ℤ) [ZMOD (18 : ℕ)]) ∧
      ∀ r : ℕ, r < Nat.gcd 12 18 →
        (∃ t : ℤ, 2 + t ≡ 0 [ZMOD (12 : ℕ)] ∧ 5 + t ≡ (r : ℤ) [ZMOD (18 : ℕ)]) → r = 3 := by
  have huniq := Int.existsUnique_add_modEq_zero_left (m := 12) (n := 18) (by omega) (by omega) 2 5
  have hw : 3 < Nat.gcd 12 18 ∧
      ∃ t : ℤ, 2 + t ≡ 0 [ZMOD (12 : ℕ)] ∧ 5 + t ≡ (3 : ℤ) [ZMOD (18 : ℕ)] :=
    ⟨by decide, -2, by decide, by decide⟩
  exact ⟨hw, fun r hr hEx ↦ huniq.unique ⟨hr, hEx⟩ hw⟩

end Int

namespace Nat

private theorem factorization_two_pow_mul_three_pow (a b : ℕ) :
    (2 ^ a * 3 ^ b).factorization = Finsupp.single 2 a + Finsupp.single 3 b := by
  rw [Nat.factorization_mul (pow_ne_zero a (by decide)) (pow_ne_zero b (by decide)),
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]

/-- Separation witness (unique LCM-preserving divisor at `m = 12, n = 18`): because `12 = 2^2 * 3`
and `18 = 2 * 3^2` have distinct $p$-adic valuations at every prime dividing `12 * 18`,
`Nat.eqValPart 12 18 = 1` and `r = 36` is the unique divisor of `36` with
`Nat.lcm r 12 = 36 = Nat.lcm r 18`. -/
theorem witness_lcm_unique_12_18 :
    Nat.eqValPart 12 18 = 1 ∧
      ∀ r : ℕ, r ∣ Nat.lcm 12 18 → Nat.lcm r 12 = Nat.lcm 12 18 →
        Nat.lcm r 18 = Nat.lcm 12 18 → r = 36 := by
  have h12 : (12 : ℕ).factorization = Finsupp.single 2 2 + Finsupp.single 3 1 := by
    simpa [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by norm_num] using factorization_two_pow_mul_three_pow 2 1
  have h18 : (18 : ℕ).factorization = Finsupp.single 2 1 + Finsupp.single 3 2 := by
    simpa [show (18 : ℕ) = 2 ^ 1 * 3 ^ 2 by norm_num] using factorization_two_pow_mul_three_pow 1 2
  have hdiff : ∀ p : ℕ, p.Prime → p ∣ 12 * 18 →
      (12 : ℕ).factorization p ≠ (18 : ℕ).factorization p := by
    intro p hp hpmn
    have hp_mem : p ∈ (12 * 18 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpmn, by decide⟩
    have hset : (12 * 18 : ℕ).primeFactors = {2, 3} := by
      rw [show (12 * 18 : ℕ) = 2 ^ 3 * 3 ^ 3 from by norm_num,
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_pow 2 (by norm_num), Nat.primeFactors_pow 3 (by norm_num),
        Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
      rfl
    rw [hset] at hp_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
    rcases hp_mem with rfl | rfl <;> simp [h12, h18]
  have heq1 : Nat.eqValPart 12 18 = 1 :=
    (Nat.eqValPart_eq_one_iff (by omega) (by omega)).mpr hdiff
  have huniq :=
    (Nat.forall_lcm_eq_imp_eq_lcm_iff (m := 12) (n := 18) (by omega) (by omega)).mpr hdiff
  refine ⟨heq1, fun r hr h1 h2 ↦ ?_⟩
  have hlcm : Nat.lcm 12 18 = 36 := by decide
  exact (huniq r hr h1 h2).trans hlcm

/-- Separation witness (non-unique LCM-preserving divisors at `m = 6, n = 12`): because
`6 = 2 * 3` and `12 = 2^2 * 3` share valuation `1` at `p = 3`, `Nat.eqValPart 6 12 = 3`, and both
`r = 4` (`o' = 1`) and `r = 12` (`o' = 3`) satisfy `Nat.lcm r 6 = 12 = Nat.lcm r 12`. -/
theorem witness_lcm_nonunique_6_12 :
    Nat.eqValPart 6 12 = 3 ∧
      (Nat.lcm 4 6 = Nat.lcm 6 12 ∧ Nat.lcm 4 12 = Nat.lcm 6 12) ∧
      (Nat.lcm 12 6 = Nat.lcm 6 12 ∧ Nat.lcm 12 12 = Nat.lcm 6 12) := by
  refine ⟨?_, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  have h6_pos : 0 < 6 := by omega
  have h12_pos : 0 < 12 := by omega
  have h6 : (6 : ℕ).factorization = Finsupp.single 2 1 + Finsupp.single 3 1 := by
    simpa [show (6 : ℕ) = 2 ^ 1 * 3 ^ 1 by norm_num] using factorization_two_pow_mul_three_pow 1 1
  have h12 : (12 : ℕ).factorization = Finsupp.single 2 2 + Finsupp.single 3 1 := by
    simpa [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by norm_num] using factorization_two_pow_mul_three_pow 2 1
  obtain ⟨o1, ho1_dvd, h4_eq⟩ :=
    (Nat.lcm_eq_lcm_and_lcm_eq_lcm_iff_exists_dvd h6_pos h12_pos 4).mp ⟨by decide, by decide⟩
  have hnot2_eq : ¬(2 ∣ Nat.eqValPart 6 12) := by
    intro h2
    have hpos : 0 < (Nat.eqValPart 6 12).factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd (Nat.eqValPart_pos 6 12).ne' h2
    simp [Nat.factorization_eqValPart, h6, h12] at hpos
  have ho1_odd : ¬(2 ∣ o1) := fun h2 ↦ hnot2_eq (h2.trans ho1_dvd)
  have ho1_dvd4 : o1 ∣ 2 ^ 2 :=
    ⟨Nat.gtValPart 12 6 * Nat.gtValPart 6 12, by rw [← mul_assoc, ← h4_eq]; norm_num⟩
  obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ho1_dvd4
  have hk0 : k = 0 := by
    by_contra hk_ne
    exact ho1_odd (dvd_pow_self 2 hk_ne)
  have hB4 : Nat.gtValPart 12 6 * Nat.gtValPart 6 12 = 4 := by
    rw [hk0, pow_zero, one_mul] at h4_eq
    exact h4_eq.symm
  have hprod : Nat.eqValPart 6 12 * (Nat.gtValPart 12 6 * Nat.gtValPart 6 12) = 12 := by
    rw [← mul_assoc, ← Nat.lcm_eq_eqValPart_mul_gtValPart_mul_gtValPart h6_pos h12_pos]
    decide
  rw [hB4] at hprod
  omega

end Nat

end
