/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.Finite.PowerSums

/-!
# Carlitz's Permutation Theorem over Prime Finite Fields

This module proves Carlitz's 1960 theorem characterizing maps $f : \mathbb{Z}/p\mathbb{Z} \to
\mathbb{Z}/p\mathbb{Z}$ ($3 \le p$ prime) preserving $(x - y)^{(p - 1) / 2}$: any such map is
bijective and affine ($f(x) = a x + b$ with $a \neq 0$). For $p = 3$ this is immediate from
$(3 - 1)/2 = 1$; for $5 \le p$ we use Carlitz's Lagrange-moment polynomial argument. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `FiniteField.bijective_of_sub_pow_half_eq`: any map preserving $(x - y)^{(p - 1) / 2}$ over
  $\mathbb{Z}/p\mathbb{Z}$ ($3 \le p$ prime) is bijective.
* `FiniteField.exists_affine_of_bijective_sub_pow_half_eq`: bijective difference-power preserving
  maps over $\mathbb{Z}/p\mathbb{Z}$ ($3 \le p$ prime) are affine with nonzero slope.
* `FiniteField.exists_affine_of_sub_pow_half_eq`: Carlitz's permutation theorem over
  $\mathbb{Z}/p\mathbb{Z}$ ($3 \le p$ prime).
* `FiniteField.witness_carlitz_affine_zmod_five`,
  `FiniteField.witness_carlitz_cube_not_sub_pow_half_zmod_five`: concrete positive and negative
  examples over $\mathbb{Z}/5\mathbb{Z}$.

## References

* L. Carlitz, *A theorem on permutations in a finite field*, Proc. Amer. Math. Soc. **11** (1960),
  456–459, doi:10.1090/S0002-9939-1960-0117223-6.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications **20**, Cambridge University Press, 1997, doi:10.1017/CBO9780511525926.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Graduate
  Texts in Mathematics **84**, Springer, 1990, doi:10.1007/978-1-4757-2103-4.
* Štefan Gyürki, *An infinite family of intransitive directed strongly regular graphs with rank
  6 Weisfeiler--Leman closure*, arXiv:2609.25282 (2026) (source licensed under CC BY 4.0).

## Tags

carlitz, permutation polynomial, finite field, quadratic residue, affine map
-/

public section

namespace FiniteField

private lemma two_mul_half_sub_one {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    2 * ((p - 1) / 2) = p - 1 := by
  rcases hp.eq_two_or_odd with rfl | hodd <;> omega

private lemma sum_zmod_pow_of_lt {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k < 2 * (p - 1)) :
    ∑ y : ZMod p, y ^ k = if k = p - 1 then -1 else 0 := by
  simpa [ZMod.card] using TauCeti.FiniteField.sum_pow_of_lt (F := ZMod p)
    (by simpa [ZMod.card] using hk)

private lemma nat_choose_ne_zero_zmod {p m j : ℕ} (hp : Nat.Prime p) (hm : m < p) (hj : j ≤ m) :
    (m.choose j : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ m.choose j := (ZMod.natCast_eq_zero_iff (m.choose j) p).mp h0
  have hfac := Nat.choose_mul_factorial_mul_factorial hj
  exact (hp.dvd_factorial.not.2 (not_le_of_gt hm))
    (hdvd.trans ⟨j.factorial * (m - j).factorial, by rw [← hfac, mul_assoc]⟩)

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (g : ι → Polynomial R) (k : ℕ) : (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]

private lemma eval_finset_sum' {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (g : ι → Polynomial R) (x : R) : (∑ i ∈ s, g i).eval x = ∑ i ∈ s, (g i).eval x :=
  map_sum (Polynomial.evalRingHom x) g s

private lemma coeff_X_sub_C_pow {R : Type*} [CommRing R] (a : R) (m k : ℕ) :
    ((Polynomial.X - Polynomial.C a) ^ m).coeff k = (m.choose k : R) * (-a) ^ (m - k) := by
  simpa [sub_eq_add_neg, mul_comm] using Polynomial.coeff_X_add_C_pow (-a) m k

private noncomputable def momentPoly {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p) (r m : ℕ) :
    Polynomial (ZMod p) :=
  ∑ y : ZMod p, Polynomial.C (y ^ r) * (Polynomial.X - Polynomial.C (f y)) ^ m

private lemma natDegree_momentPoly_le {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p) (r m : ℕ) :
    (momentPoly f r m).natDegree ≤ m := by
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun y _ ↦ ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_pow_le).trans ?_)
  exact (Nat.mul_le_mul_left _ (Polynomial.natDegree_X_sub_C_le (f y))).trans (by simp)

private lemma coeff_momentPoly {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p) {r m j : ℕ}
    (hj : j ≤ m) :
    (momentPoly f r m).coeff (m - j) =
      (m.choose j : ZMod p) * (-1 : ZMod p) ^ j * ∑ y : ZMod p, y ^ r * f y ^ j := by
  unfold momentPoly
  rw [coeff_finset_sum]
  simp_rw [Polynomial.coeff_C_mul, coeff_X_sub_C_pow,
    Nat.sub_sub_self hj, Nat.choose_symm hj]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [neg_eq_neg_one_mul, mul_pow]
  ring

private lemma eval_momentPoly_eq {p : ℕ} [Fact p.Prime] (f : ZMod p → ZMod p) (r m : ℕ)
    (hpow : ∀ x y : ZMod p, (f x - f y) ^ m = (x - y) ^ m) (x : ZMod p) :
    (momentPoly f r m).eval (f x) =
      ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ZMod p) * (-1 : ZMod p) ^ (m - i) * x ^ i *
          ∑ y : ZMod p, y ^ (r + (m - i)) := by
  unfold momentPoly
  rw [eval_finset_sum']
  have h1 : ∀ y : ZMod p,
      (Polynomial.C (y ^ r) * (Polynomial.X - Polynomial.C (f y)) ^ m).eval (f x) =
        y ^ r * ∑ i ∈ Finset.range (m + 1),
          x ^ i * (-y) ^ (m - i) * (m.choose i : ZMod p) := fun y ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, hpow x y, sub_eq_add_neg, add_pow]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [neg_eq_neg_one_mul y, mul_pow, pow_add]
  ring

private lemma eq_of_natDegree_lt_of_eval_eq {p : ℕ} [Fact p.Prime] {P Q : Polynomial (ZMod p)}
    (hP : P.natDegree < p) (hQ : Q.natDegree < p)
    (heval : ∀ x : ZMod p, P.eval x = Q.eval x) : P = Q := by
  have hcard : (P - Q).natDegree < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_le P Q) (max_lt hP hQ)
  exact sub_eq_zero.mp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Finset.univ
    (fun x _ ↦ by rw [Polynomial.eval_sub, heval x, sub_self]) hcard)

private lemma sum_pow_mul_f_pow_eq_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {f : ZMod p → ZMod p} (hbij : Function.Bijective f)
    (hpow : ∀ x y : ZMod p, (f x - f y) ^ ((p - 1) / 2) = (x - y) ^ ((p - 1) / 2))
    {r j : ℕ} (hr : r ≤ (p - 1) / 2) (hj : j < (p - 1) / 2) :
    ∑ y : ZMod p, y ^ r * f y ^ j = 0 := by
  set m := (p - 1) / 2
  have hp : Nat.Prime p := Fact.out
  have hm2 : 2 * m = p - 1 := two_mul_half_sub_one hp (by omega)
  have hm_lt : m < p := by omega
  let c : ZMod p := if r < m then 0 else (-1 : ZMod p) ^ (m + 1)
  have heval_fx : ∀ x : ZMod p, (momentPoly f r m).eval (f x) = (Polynomial.C c).eval (f x) := by
    intro x
    rw [Polynomial.eval_C, eval_momentPoly_eq f r m hpow x]
    rcases lt_or_eq_of_le hr with hrl | rfl
    · have hc : c = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hrl h
      rw [hc]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_le : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [sum_zmod_pow_of_lt (by omega), ite_eq_right (by omega), mul_zero]
    · have hc : c = (-1 : ZMod p) ^ (m + 1) := ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl m)
      rw [Finset.sum_eq_single 0]
      · rw [sum_zmod_pow_of_lt (by omega), ite_eq_left (by omega)]
        simp [hc, pow_succ]
      · intro i hi hi0
        have hi_le : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [sum_zmod_pow_of_lt (by omega), ite_eq_right (by omega), mul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0
  have heval : ∀ t : ZMod p, (momentPoly f r m).eval t = (Polynomial.C c).eval t := fun t ↦ by
    obtain ⟨x, rfl⟩ := hbij.surjective t; exact heval_fx x
  have hpoly_eq : momentPoly f r m = Polynomial.C c :=
    eq_of_natDegree_lt_of_eval_eq (lt_of_le_of_lt (natDegree_momentPoly_le f r m) hm_lt)
      (by simpa using hp.pos) heval
  have hcoeff : (momentPoly f r m).coeff (m - j) = 0 := by
    rw [hpoly_eq, Polynomial.coeff_C_of_ne_zero (by omega)]
  rw [coeff_momentPoly f (le_of_lt hj)] at hcoeff
  have hmul_ne : (m.choose j : ZMod p) * (-1 : ZMod p) ^ j ≠ 0 :=
    mul_ne_zero (nat_choose_ne_zero_zmod hp hm_lt (le_of_lt hj))
      (pow_ne_zero j (neg_ne_zero.mpr one_ne_zero))
  exact (mul_eq_zero.mp hcoeff).resolve_left hmul_ne

private noncomputable def lagrangePoly {p : ℕ} [Fact p.Prime] (g : ZMod p → ZMod p) :
    Polynomial (ZMod p) :=
  ∑ y : ZMod p, Polynomial.C (g y) * (1 - (Polynomial.X - Polynomial.C y) ^ (p - 1))

private lemma eval_lagrangePoly {p : ℕ} [Fact p.Prime] (g : ZMod p → ZMod p) (x : ZMod p) :
    (lagrangePoly g).eval x = g x := by
  have hp : Nat.Prime p := Fact.out
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  unfold lagrangePoly
  rw [eval_finset_sum', Finset.sum_eq_single x]
  · simp [hp1]
  · intro y _ hyx; simp [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr (Ne.symm hyx))]
  · intro hx; exact absurd (Finset.mem_univ x) hx

private lemma natDegree_lagrangePoly_le {p : ℕ} [Fact p.Prime] (g : ZMod p → ZMod p) :
    (lagrangePoly g).natDegree ≤ p - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun y _ ↦ ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans ?_)
  simp only [Polynomial.natDegree_one, zero_le, max_eq_right]
  refine (Polynomial.natDegree_pow_le).trans ?_
  exact (Nat.mul_le_mul_left _ (Polynomial.natDegree_X_sub_C_le y)).trans (by simp)

private lemma natDegree_lagrangePoly_le_of_moments_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hm2 : 2 * ((p - 1) / 2) = p - 1) (g : ZMod p → ZMod p)
    (hmom : ∀ r ≤ (p - 1) / 2, ∑ y : ZMod p, y ^ r * g y = 0) :
    (lagrangePoly g).natDegree ≤ (p - 1) / 2 - 1 := by
  set m := (p - 1) / 2
  have hm_ge2 : 2 ≤ m := by omega
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  have hk_ne0 : k ≠ 0 := by omega
  rcases le_or_gt p k with hpk | hkp
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_lagrangePoly_le g) (by omega))
  · unfold lagrangePoly
    rw [coeff_finset_sum]
    have hterm : ∀ y : ZMod p,
        (Polynomial.C (g y) * (1 - (Polynomial.X - Polynomial.C y) ^ (p - 1))).coeff k =
          -(((p - 1).choose k : ZMod p) * (-1 : ZMod p) ^ (p - 1 - k)) *
            (y ^ (p - 1 - k) * g y) := fun y ↦ by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk_ne0), zero_sub,
        coeff_X_sub_C_pow y (p - 1) k, neg_eq_neg_one_mul y, mul_pow]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [hmom (p - 1 - k) (by omega), mul_zero]

/-- Any function `f : ZMod p → ZMod p` (`3 ≤ p` prime) satisfying
`(f x - f y) ^ ((p - 1) / 2) = (x - y) ^ ((p - 1) / 2)` for all `x, y` is bijective. -/
theorem bijective_of_sub_pow_half_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {f : ZMod p → ZMod p}
    (hpow : ∀ x y : ZMod p, (f x - f y) ^ ((p - 1) / 2) = (x - y) ^ ((p - 1) / 2)) :
    Function.Bijective f := by
  refine (Fintype.bijective_iff_injective_and_card f).2 ⟨?_, rfl⟩
  intro x y hxy
  by_contra hne
  have hm0 : (p - 1) / 2 ≠ 0 := by omega
  have hzero : (x - y) ^ ((p - 1) / 2) = 0 := by
    rw [← hpow x y, hxy, sub_self, zero_pow hm0]
  exact pow_ne_zero ((p - 1) / 2) (sub_ne_zero.mpr hne) hzero

/-- Any bijective function `f : ZMod p → ZMod p` (`3 ≤ p` prime) satisfying
`(f x - f y) ^ ((p - 1) / 2) = (x - y) ^ ((p - 1) / 2)` for all `x, y` is affine with nonzero
slope. -/
theorem exists_affine_of_bijective_sub_pow_half_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {f : ZMod p → ZMod p} (hbij : Function.Bijective f)
    (hpow : ∀ x y : ZMod p, (f x - f y) ^ ((p - 1) / 2) = (x - y) ^ ((p - 1) / 2)) :
    ∃ a b : ZMod p, a ≠ 0 ∧ ∀ x : ZMod p, f x = a * x + b := by
  have hp : Nat.Prime p := Fact.out
  rcases eq_or_ne p 3 with rfl | hp_ne3
  · -- Step 1: When p = 3, (p - 1) / 2 = 1 and the condition is directly linear.
    refine ⟨1, f 0, one_ne_zero, fun x ↦ ?_⟩
    have hx := hpow x 0
    have hexp : (3 - 1) / 2 = 1 := rfl
    rw [hexp, pow_one, pow_one, sub_zero] at hx
    calc
      f x = (f x - f 0) + f 0 := by ring
      _ = 1 * x + f 0 := by rw [hx, one_mul]
  · -- Step 2: For p ≥ 5, form the Lagrange interpolant F of degree ≤ (p - 1) / 2 - 1.
    set m := (p - 1) / 2
    have hm2 : 2 * m = p - 1 := two_mul_half_sub_one hp hp3
    have hp5 : 5 ≤ p := by omega
    have hm_ge2 : 2 ≤ m := by omega
    have hmom : ∀ j < m, ∀ r ≤ m, ∑ y : ZMod p, y ^ r * f y ^ j = 0 := fun j hj r hr ↦
      sum_pow_mul_f_pow_eq_zero hp5 hbij hpow hr hj
    let F := lagrangePoly f
    have hF_eval : ∀ x : ZMod p, F.eval x = f x := eval_lagrangePoly f
    have hF_deg : F.natDegree ≤ m - 1 := by
      refine natDegree_lagrangePoly_le_of_moments_zero hp5 hm2 f fun r hr ↦ ?_
      simpa using hmom 1 (by omega) r hr
    set d := F.natDegree
    have hd_ne0 : d ≠ 0 := fun hd0 ↦ by
      have hC : F = Polynomial.C (F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      exact zero_ne_one (hbij.injective (by rw [← hF_eval 0, ← hF_eval 1, hC]; simp))
    -- Step 3: Rule out d ≥ 2 by comparing F ^ j with the interpolant G of x ↦ f x ^ j.
    have hd_le1 : d ≤ 1 := by
      by_contra hd_gt1
      have hd2 : 2 ≤ d := by omega
      have hm3 : 3 ≤ m := by omega
      let j := (m - 1) / d + 1
      have hj_lt_m : j < m := by
        have hdiv : (m - 1) / d ≤ (m - 1) / 2 := Nat.div_le_div_left hd2 (by omega)
        omega
      have hj_mul_ge : m ≤ j * d := by
        have hlt : m - 1 < j * d := by
          simpa [j, mul_comm] using Nat.lt_mul_div_succ (m - 1) (by omega : 0 < d)
        omega
      have hj_mul_lt_p : j * d < p := by
        have hdiv_le := Nat.div_mul_le_self (m - 1) d
        have hjd_eq : j * d = (m - 1) / d * d + d := by simp [j, add_mul]
        omega
      let G := lagrangePoly (fun y : ZMod p ↦ f y ^ j)
      have hG_deg : G.natDegree ≤ m - 1 :=
        natDegree_lagrangePoly_le_of_moments_zero hp5 hm2 _ (hmom j hj_lt_m)
      have hF_ne0 : F ≠ 0 := fun h0 ↦ by simp [d, h0] at hd_ne0
      have hFj_deg : (F ^ j).natDegree = j * d := by
        rw [Polynomial.natDegree_pow', mul_comm]
        exact pow_ne_zero j (Polynomial.leadingCoeff_ne_zero.mpr hF_ne0)
      have hFG : F ^ j = G :=
        eq_of_natDegree_lt_of_eval_eq (by rw [hFj_deg]; exact hj_mul_lt_p) (by omega)
          fun x ↦ by rw [Polynomial.eval_pow, hF_eval, eval_lagrangePoly]
      have hcontra : j * d ≤ m - 1 := by rw [← hFj_deg, hFG]; exact hG_deg
      omega
    -- Step 4: Since d = 1, extract the affine coefficients of F.
    have hF_lin : F = Polynomial.C (F.coeff 1) * Polynomial.X + Polynomial.C (F.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one hd_le1
    refine ⟨F.coeff 1, F.coeff 0, fun ha0 ↦ ?_, fun x ↦ ?_⟩
    · have hFc : F = Polynomial.C (F.coeff 0) := by simpa [ha0] using hF_lin
      exact hd_ne0 (by dsimp [d]; rw [hFc, Polynomial.natDegree_C])
    · rw [← hF_eval x, hF_lin]; simp

/-- Carlitz's permutation theorem over `ZMod p` (`3 ≤ p` prime): any map
`f : ZMod p → ZMod p` satisfying `(f x - f y) ^ ((p - 1) / 2) = (x - y) ^ ((p - 1) / 2)` for all
`x, y` is an affine map `x ↦ a * x + b` with `a ≠ 0`. -/
theorem exists_affine_of_sub_pow_half_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {f : ZMod p → ZMod p}
    (hpow : ∀ x y : ZMod p, (f x - f y) ^ ((p - 1) / 2) = (x - y) ^ ((p - 1) / 2)) :
    ∃ a b : ZMod p, a ≠ 0 ∧ ∀ x : ZMod p, f x = a * x + b :=
  exists_affine_of_bijective_sub_pow_half_eq hp3 (bijective_of_sub_pow_half_eq hp3 hpow) hpow

/-- Positive witness on `ZMod 5`: the non-identity affine map `x ↦ 4 * x + 3` satisfies
`((4 * x + 3) - (4 * y + 3)) ^ ((5 - 1) / 2) = (x - y) ^ ((5 - 1) / 2)` with `4 ≠ 0`. -/
theorem witness_carlitz_affine_zmod_five :
    (∀ x y : ZMod 5, ((4 * x + 3) - (4 * y + 3)) ^ ((5 - 1) / 2) =
      (x - y) ^ ((5 - 1) / 2)) ∧ (4 : ZMod 5) ≠ 0 := by
  refine ⟨fun x y ↦ ?_, by decide⟩
  have h4 : (4 : ZMod 5) ^ 2 = 1 := by decide
  change ((4 * x + 3) - (4 * y + 3)) ^ 2 = (x - y) ^ 2
  calc
    ((4 * x + 3) - (4 * y + 3)) ^ 2 = (4 : ZMod 5) ^ 2 * (x - y) ^ 2 := by ring
    _ = (x - y) ^ 2 := by rw [h4, one_mul]

/-- Negative witness on `ZMod 5`: `x ↦ x ^ 3` is bijective on `ZMod 5` yet does not preserve
`(x - y) ^ ((5 - 1) / 2)`. -/
theorem witness_carlitz_cube_not_sub_pow_half_zmod_five :
    Function.Bijective (fun x : ZMod 5 ↦ x ^ 3) ∧
      ¬ (∀ x y : ZMod 5, (x ^ 3 - y ^ 3) ^ ((5 - 1) / 2) = (x - y) ^ ((5 - 1) / 2)) := by
  refine ⟨?_, ?_⟩
  · have hinv : ∀ x : ZMod 5, (x ^ 3) ^ 3 = x := by decide
    exact Function.Involutive.bijective hinv
  · intro h
    have h21 := h 2 1
    revert h21
    decide

end FiniteField
