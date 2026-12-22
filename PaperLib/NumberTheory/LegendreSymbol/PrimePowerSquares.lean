/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic

import TauCeti.Data.Int.ChineseRemainder
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.PrincipalUnits
import TauCeti.Data.ZMod.UnitSquare

/-!
# Squares Modulo Prime Powers and Polynomial Congruence Roots

This module develops two groups of results on congruences modulo prime powers, proved
unconditionally under standard Lean axioms:

1. **Squares in $\mathbb{Z}/p^e\mathbb{Z}$ and squarefree discriminants (`ZMod`)**:
   equivalence between `IsSquare (a : ZMod m)` and solvability of $x^2 \equiv a \pmod{m}$;
   Hensel lifting for odd prime powers (`ZMod.isSquare_intCast_prime_pow_iff`), characterizing
   squares modulo $p^e$ ($e \ge 1$, $p \nmid a$) via $\left(\frac{a}{p}\right) = 1$;
   dyadic lifting (`ZMod.isSquare_intCast_two_pow_forall_iff_modEq_eight`,
   `ZMod.isSquare_intCast_two_pow_forall_iff_exists`), characterizing odd integers that are
   squares modulo $2^e$ for all $e \ge 1$ by $a \equiv 1 \pmod 8$; and criteria for squarefree
   integers modulo $8$, $2^e$, and $p^2$ (`ZMod.isSquare_eight_iff_modEq_one_of_squarefree`,
   `ZMod.isSquare_intCast_two_pow_forall_iff_modEq_eight_of_squarefree`,
   `ZMod.not_isSquare_eight_of_squarefree`,
   `ZMod.isSquare_intCast_two_pow_forall_iff_of_squarefree`,
   `ZMod.not_isSquare_prime_sq_of_squarefree`).
2. **Global-to-prime-power roots of integer polynomials (`Polynomial`)**:
   Chinese Remainder Theorem reduction of solvability of $f(x) \equiv 0 \pmod{m}$ for all $m > 0$
   to solvability modulo every prime power $p^e$ ($e \ge 1$)
   (`Polynomial.exists_root_zmod_forall_pos_iff_prime_pow`), and a valuation pigeonhole
   obstruction showing that if none of $g_i$ ($i \in \iota$) has a root modulo $p^k$, then
   $\prod_i g_i$ has no root modulo $p^{k |\iota|}$ (`Polynomial.not_exists_root_zmod_pow_mul`).

## Main results

* `ZMod.isSquare_intCast_iff_modEq`: `IsSquare (a : ZMod m)` iff
  $\exists x,\ x^2 \equiv a \pmod m$.
* `ZMod.isSquare_intCast_prime_pow_iff`: for an odd prime $p \nmid a$ and $e \ge 1$,
  `IsSquare (a : ZMod (p ^ e))` iff `legendreSym p a = 1`.
* `ZMod.isSquare_intCast_two_pow_forall_iff_modEq_eight`: an odd integer $a$ is a square modulo
  $2^e$ for all $e \ge 1$ iff $a \equiv 1 \pmod 8$.
* `ZMod.isSquare_intCast_two_pow_forall_iff_exists`: an odd integer $a$ is a square modulo $2^e$
  for all $e \ge 1$ iff $\exists m \in \mathbb{Z},\ a = 8 m + 1$.
* `ZMod.isSquare_eight_iff_modEq_one_of_squarefree`: a squarefree integer $a$ is a square modulo
  $8$ iff $a \equiv 1 \pmod 8$.
* `ZMod.isSquare_intCast_two_pow_forall_iff_modEq_eight_of_squarefree`: a squarefree integer $a$
  is a square modulo $2^e$ for all $e \ge 1$ iff $a \equiv 1 \pmod 8$.
* `ZMod.not_isSquare_eight_of_squarefree`: a squarefree integer $a \neq 1$ not of the form
  $8m + 1$ ($m \neq 0$) is not a square modulo $8$.
* `ZMod.isSquare_intCast_two_pow_forall_iff_of_squarefree`: a squarefree integer $a \neq 1$ is a
  square modulo $2^e$ for all $e \ge 1$ iff $\exists m \neq 0,\ a = 8 m + 1$.
* `ZMod.not_isSquare_prime_sq_of_squarefree`: if $p$ is an odd prime, $a$ is squarefree, and
  `legendreSym p a ≠ 1`, then $a$ is not a square modulo $p^2$.
* `Polynomial.exists_root_zmod_forall_pos_iff_prime_pow`: CRT reduction of polynomial roots
  modulo all positive integers to all positive prime powers.
* `Polynomial.not_exists_root_zmod_pow_mul`: if no $g_i$ has a root modulo $p^k$, then
  $\prod_i g_i$ has no root modulo $p^{k |\iota|}$.

## References

* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990]
  (1990), Graduate Texts in Mathematics 84, Chapter 4, Section 1; Chapter 5, Section 1,
  doi:10.1007/978-1-4757-2103-4, ISBN 0-387-97329-X.
* G. A. Jones and J. M. Jones, *Elementary Number Theory*, Springer, 1998, pp. 135--136.
* A. M. Hyde and B. K. Spearman (2013), Lemma 2.5.
* Bhawesh Mishra, *Polynomials Consisting of Quadratic Factors with Roots Modulo Any Positive
  Integer*, arXiv:2102.08379 (2021) (source licensed under CC BY 4.0).

## Tags

Legendre symbol, quadratic residue, Hensel lifting, prime power, polynomial congruence
-/

public section

namespace ZMod

/-- An integer `a` is a square in `ZMod m` if and only if the congruence
$x^2 \equiv a \pmod{m}$ has an integer solution `x`. -/
theorem isSquare_intCast_iff_modEq (m : ℕ) (a : ℤ) :
    IsSquare (a : ZMod m) ↔ ∃ x : ℤ, x ^ 2 ≡ a [ZMOD m] := by
  rw [isSquare_iff_exists_sq, ZMod.intCast_surjective.exists]
  exact exists_congr fun x ↦ by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, eq_comm]

/-- For an odd prime `p`, exponent `e ≥ 1`, and integer `a` not divisible by `p`, `a` is a square
modulo `p ^ e` if and only if its Legendre symbol modulo `p` equals `1`. -/
theorem isSquare_intCast_prime_pow_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {e : ℕ}
    (he : 1 ≤ e) {a : ℤ} (hpa : ¬ (p : ℤ) ∣ a) :
    IsSquare (a : ZMod (p ^ e)) ↔ legendreSym p a = 1 := by
  have ha0 : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [legendreSym.eq_one_iff p ha0]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p k.succ_ne_zero
  constructor
  · intro hsq
    simpa [ZMod.castHom_apply] using hsq.map (ZMod.castHom hdvd (ZMod p))
  · rintro ⟨y, hy⟩
    set π := ZMod.castHom hdvd (ZMod p)
    obtain ⟨x₀, hx₀⟩ := ZMod.castHom_surjective hdvd y
    have hx₀_unit : IsUnit x₀ := by
      refine (ZMod.isUnit_prime_pow_iff_castHom_ne_zero p (k + 1) k.succ_ne_zero x₀).mpr fun h0 ↦ ?_
      rw [hx₀] at h0
      exact ha0 (by rw [hy, h0, mul_zero])
    have ha_unit : IsUnit (a : ZMod (p ^ (k + 1))) :=
      (ZMod.isUnit_prime_pow_iff_castHom_ne_zero p (k + 1) k.succ_ne_zero _).mpr <| by
        simpa [π] using ha0
    set ua : (ZMod (p ^ (k + 1)))ˣ := ha_unit.unit
    set ux₀ : (ZMod (p ^ (k + 1)))ˣ := hx₀_unit.unit
    set u : (ZMod (p ^ (k + 1)))ˣ := ua * (ux₀ ^ 2)⁻¹
    have hu : ZMod.unitsMap hdvd u = 1 := by
      simp only [u, map_mul, map_inv, mul_inv_eq_one]
      ext
      simp only [ZMod.unitsMap_val, map_pow, IsUnit.unit_spec, ua, ux₀]
      change ZMod.castHom hdvd (ZMod p) (a : ZMod (p ^ (k + 1))) = (π x₀) ^ 2
      rw [map_intCast, hx₀, hy, sq]
    obtain ⟨v, hv⟩ := ZMod.isSquare_of_unitsMap_eq_one Fact.out hp2 hu
    refine ⟨((v * ux₀ : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))), ?_⟩
    have hua : (v * ux₀) ^ 2 = ua := by
      rw [mul_pow, sq v, ← hv]
      simp [u]
    simpa [sq, ua] using (congrArg Units.val hua).symm

private lemma zmod_eight_sq_cases (x : ZMod 8) :
    x ^ 2 = 0 ∨ x ^ 2 = 1 ∨ x ^ 2 = 4 := by
  revert x
  decide

private lemma four_dvd_or_modEq_one_eight_of_isSquare {a : ℤ} (h : IsSquare (a : ZMod 8)) :
    (4 : ℤ) ∣ a ∨ a ≡ 1 [ZMOD 8] := by
  rw [isSquare_iff_exists_sq] at h
  obtain ⟨x, hx⟩ := h
  rcases zmod_eight_sq_cases x with hx0 | hx1 | hx4
  · left
    have h8a : (8 : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 8).mp (hx.trans hx0)
    exact dvd_trans (by decide : (4 : ℤ) ∣ 8) h8a
  · right
    exact (ZMod.intCast_eq_intCast_iff a 1 8).mp (by simpa [hx1] using hx)
  · left
    have h8a : (8 : ℤ) ∣ 4 - a :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub a 4 8).mp (by simpa [hx4] using hx)
    obtain ⟨t, ht⟩ := h8a
    exact ⟨1 - 2 * t, by linarith⟩

private lemma not_four_dvd_of_squarefree {a : ℤ} (ha : Squarefree a) : ¬ (4 : ℤ) ∣ a := by
  intro h4
  have hu : IsUnit (2 : ℤ) := ha 2 (dvd_trans (by decide : (2 : ℤ) * 2 ∣ 4) h4)
  revert hu
  decide

/-- An odd integer `a` is a square modulo `2 ^ e` for every `e ≥ 1` if and only if
$a \equiv 1 \pmod 8$. -/
theorem isSquare_intCast_two_pow_forall_iff_modEq_eight {a : ℤ} (ha : Odd a) :
    (∀ e : ℕ, 1 ≤ e → IsSquare (a : ZMod (2 ^ e))) ↔ a ≡ 1 [ZMOD 8] := by
  constructor
  · intro h
    rcases four_dvd_or_modEq_one_eight_of_isSquare (by simpa using h 3 (by decide)) with
      ⟨m, rfl⟩ | h1
    · obtain ⟨k, hk⟩ := ha
      omega
    · exact h1
  · intro hmod e he
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
    obtain ⟨u, hu⟩ := ZMod.exists_unit_sq_mul_intCast_eq_of_modEq_eight k odd_one hmod
    refine ⟨(u : ZMod (2 ^ (k + 1))), ?_⟩
    simpa [sq] using hu.symm

/-- An odd integer `a` is a square modulo `2 ^ e` for every `e ≥ 1` if and only if
$a = 8m + 1$ for some integer `m`. -/
theorem isSquare_intCast_two_pow_forall_iff_exists {a : ℤ} (ha : Odd a) :
    (∀ e : ℕ, 1 ≤ e → IsSquare (a : ZMod (2 ^ e))) ↔ ∃ m : ℤ, a = 8 * m + 1 := by
  rw [isSquare_intCast_two_pow_forall_iff_modEq_eight ha, Int.modEq_comm, Int.modEq_iff_add_fac]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m, by ring⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, by ring⟩

/-- A squarefree integer `a` is a square modulo `8` if and only if $a \equiv 1 \pmod 8$. -/
theorem isSquare_eight_iff_modEq_one_of_squarefree {a : ℤ} (ha : Squarefree a) :
    IsSquare (a : ZMod 8) ↔ a ≡ 1 [ZMOD 8] := by
  constructor
  · intro hsq
    rcases four_dvd_or_modEq_one_eight_of_isSquare hsq with h4 | h1
    · exact absurd h4 (not_four_dvd_of_squarefree ha)
    · exact h1
  · intro h1
    exact (isSquare_intCast_iff_modEq 8 a).mpr ⟨1, by rw [one_pow]; exact h1.symm⟩

/-- A squarefree integer `a` is a square modulo `2 ^ e` for every `e ≥ 1` if and only if
$a \equiv 1 \pmod 8$. -/
theorem isSquare_intCast_two_pow_forall_iff_modEq_eight_of_squarefree {a : ℤ}
    (ha : Squarefree a) :
    (∀ e : ℕ, 1 ≤ e → IsSquare (a : ZMod (2 ^ e))) ↔ a ≡ 1 [ZMOD 8] := by
  constructor
  · intro h
    exact (isSquare_eight_iff_modEq_one_of_squarefree ha).mp (by simpa using h 3 (by decide))
  · intro h1
    have hodd : Odd a := by
      obtain ⟨m, hm⟩ := Int.modEq_iff_add_fac.mp h1.symm
      exact ⟨4 * m, by linarith⟩
    exact (isSquare_intCast_two_pow_forall_iff_modEq_eight hodd).mpr h1

/-- A squarefree integer `a ≠ 1` that cannot be written as `8 * m + 1` with `m ≠ 0` is not a
square modulo `8`. -/
theorem not_isSquare_eight_of_squarefree {a : ℤ} (ha : Squarefree a) (ha1 : a ≠ 1)
    (h8 : ¬ ∃ m : ℤ, m ≠ 0 ∧ a = 8 * m + 1) : ¬ IsSquare (a : ZMod 8) := by
  rw [isSquare_eight_iff_modEq_one_of_squarefree ha]
  intro h1
  obtain ⟨m, hm⟩ := Int.modEq_iff_add_fac.mp h1.symm
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact ha1 (by linarith)
  exact h8 ⟨m, hm0, by linarith⟩

/-- A squarefree integer `a ≠ 1` is a square modulo `2 ^ e` for every `e ≥ 1` if and only if
$a = 8m + 1$ for some nonzero integer `m`. -/
theorem isSquare_intCast_two_pow_forall_iff_of_squarefree {a : ℤ} (ha : Squarefree a)
    (ha1 : a ≠ 1) :
    (∀ e : ℕ, 1 ≤ e → IsSquare (a : ZMod (2 ^ e))) ↔ ∃ m : ℤ, m ≠ 0 ∧ a = 8 * m + 1 := by
  rw [isSquare_intCast_two_pow_forall_iff_modEq_eight_of_squarefree ha, Int.modEq_comm,
    Int.modEq_iff_add_fac]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_, by linarith⟩
    rintro rfl
    exact ha1 (by linarith)
  · rintro ⟨m, _, rfl⟩
    exact ⟨m, by ring⟩

/-- If `p` is an odd prime, `a` is squarefree, and `legendreSym p a ≠ 1`, then `a` is not a
square modulo `p ^ 2`. -/
theorem not_isSquare_prime_sq_of_squarefree {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ℤ}
    (ha : Squarefree a) (hleg : legendreSym p a ≠ 1) : ¬ IsSquare (a : ZMod (p ^ 2)) := by
  intro hsq
  by_cases hpa : (p : ℤ) ∣ a
  · obtain ⟨x, hx⟩ := (isSquare_intCast_iff_modEq (p ^ 2) a).mp hsq
    have hp_sq_div : (p : ℤ) ^ 2 ∣ a - x ^ 2 := by simpa using Int.modEq_iff_dvd.mp hx
    have hp_div_xsq : (p : ℤ) ∣ x ^ 2 := by
      have hp_div_sub : (p : ℤ) ∣ a - x ^ 2 := dvd_trans (dvd_pow_self _ two_ne_zero) hp_sq_div
      simpa [sub_sub_cancel] using dvd_sub hpa hp_div_sub
    have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    have hp_sq_div_xsq : (p : ℤ) ^ 2 ∣ x ^ 2 :=
      pow_dvd_pow_of_dvd (hp_prime.dvd_of_dvd_pow hp_div_xsq) 2
    have hp_sq_div_a : (p : ℤ) ^ 2 ∣ a := by simpa using Int.dvd_add hp_sq_div hp_sq_div_xsq
    exact hp_prime.not_isUnit (ha (p : ℤ) (by simpa [sq] using hp_sq_div_a))
  · exact hleg ((isSquare_intCast_prime_pow_iff hp2 (by decide) hpa).mp hsq)

end ZMod

namespace Polynomial

private lemma eval_modEq_of_modEq (f : Polynomial ℤ) {x y : ℤ} {n : ℕ}
    (hxy : x ≡ y [ZMOD n]) : f.eval x ≡ f.eval y [ZMOD n] :=
  Int.modEq_iff_dvd.mpr ((Int.modEq_iff_dvd.mp hxy).trans (Polynomial.sub_dvd_eval_sub y x f))

/-- An integer polynomial `f` has a root modulo every positive integer `m` if and only if it has
a root modulo every positive prime power `p ^ e` (`p` prime, `e ≥ 1`). -/
theorem exists_root_zmod_forall_pos_iff_prime_pow (f : Polynomial ℤ) :
    (∀ m : ℕ, 0 < m → ∃ x : ℤ, f.eval x ≡ 0 [ZMOD m]) ↔
      (∀ p : ℕ, p.Prime → ∀ e : ℕ, 1 ≤ e → ∃ x : ℤ, f.eval x ≡ 0 [ZMOD (p ^ e)]) := by
  constructor
  · intro h p hp e he
    exact h (p ^ e) (pow_pos hp.pos e)
  · intro h m hm
    induction m using Nat.recOnPosPrimePosCoprime with
    | prime_pow p e hp he => exact h p hp e he
    | zero => exact absurd hm (lt_irrefl 0)
    | one => exact ⟨0, Int.modEq_one⟩
    | coprime a b ha hb hcop iha ihb =>
      obtain ⟨xa, hxa⟩ := iha (lt_trans zero_lt_one ha)
      obtain ⟨xb, hxb⟩ := ihb (lt_trans zero_lt_one hb)
      have hcompat : xa ≡ xb [ZMOD ↑(Int.gcd (a : ℤ) (b : ℤ))] := by
        simpa [Int.gcd_natCast_natCast, hcop] using Int.modEq_one
      obtain ⟨x, hxa', hxb'⟩ := Int.exists_modEq_and_modEq_of_modEq_gcd hcompat
      refine ⟨x, ?_⟩
      have hfa : f.eval x ≡ 0 [ZMOD (a : ℤ)] := (eval_modEq_of_modEq f hxa').trans hxa
      have hfb : f.eval x ≡ 0 [ZMOD (b : ℤ)] := (eval_modEq_of_modEq f hxb').trans hxb
      have hcop' : (a : ℤ).natAbs.Coprime (b : ℤ).natAbs := by simpa using hcop
      simpa using (Int.modEq_and_modEq_iff_modEq_mul hcop').mp ⟨hfa, hfb⟩

/-- If none of the integer polynomials `g i` (`i : ι`) has a root modulo `p ^ k`, then their
product `∏ i : ι, g i` has no root modulo `p ^ (k * Fintype.card ι)`. -/
theorem not_exists_root_zmod_pow_mul {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → Polynomial ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ)
    (hg : ∀ i : ι, ¬ ∃ x : ℤ, (g i).eval x ≡ 0 [ZMOD (p ^ k)]) :
    ¬ ∃ x : ℤ, (∏ i : ι, g i).eval x ≡ 0 [ZMOD (p ^ (k * Fintype.card ι))] := by
  rintro ⟨x, hx⟩
  rw [Polynomial.eval_prod] at hx
  have hdiv : ((p ^ (k * Fintype.card ι) : ℕ) : ℤ) ∣ ∏ i : ι, (g i).eval x :=
    Int.modEq_zero_iff_dvd.mp hx
  have hdiv_nat : p ^ (k * Fintype.card ι) ∣ ∏ i : ι, ((g i).eval x).natAbs := by
    rw [← Int.natAbs_prod]
    exact Int.natCast_dvd.mp hdiv
  have hi_ndvd : ∀ i : ι, ¬ p ^ k ∣ ((g i).eval x).natAbs := by
    intro i hi
    exact hg i ⟨x, Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd.mpr hi)⟩
  have hi_ne : ∀ i : ι, ((g i).eval x).natAbs ≠ 0 := by
    intro i hi0
    exact hi_ndvd i (hi0 ▸ dvd_zero _)
  have hi_lt : ∀ i : ι, (((g i).eval x).natAbs).factorization p < k := by
    intro i
    have hnot := hi_ndvd i
    rwa [hp.pow_dvd_iff_le_factorization (hi_ne i), not_le] at hnot
  have hprod_ne : ∏ i : ι, ((g i).eval x).natAbs ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hi_ne i
  have hfac_prod :
      (∏ i : ι, ((g i).eval x).natAbs).factorization p =
        ∑ i : ι, (((g i).eval x).natAbs).factorization p :=
    Nat.factorization_prod_apply fun i _ ↦ hi_ne i
  have hsum_lt :
      ∑ i : ι, (((g i).eval x).natAbs).factorization p < ∑ _i : ι, k :=
    Finset.sum_lt_sum (fun i _ ↦ (hi_lt i).le)
      ⟨Classical.arbitrary ι, Finset.mem_univ _, hi_lt _⟩
  have hle : k * Fintype.card ι ≤ (∏ i : ι, ((g i).eval x).natAbs).factorization p :=
    (hp.pow_dvd_iff_le_factorization hprod_ne).mp hdiv_nat
  rw [hfac_prod] at hle
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm (Fintype.card ι) k]
    at hsum_lt
  omega

end Polynomial
