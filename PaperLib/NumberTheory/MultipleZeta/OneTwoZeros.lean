module

public import PaperLib.NumberTheory.MultipleZeta.OneTwoRecurrence

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing of Alternating $(1, \overline{2})$-Block Generating Polynomials at Negative Cubes

This module proves that the finite alternating $(1, \overline{2})$-block generating polynomials
$S_k(t)$ converge to $0$ as $k \to \infty$ at every negative cube $t = -m^3$ ($m \ge 1$).

The proof constructs a nontrivial polynomial solution $(Q, R)$ of degree at most $2(m - 1)$ to a
coupled symmetry-constrained linear system via rank-nullity, shows $Q(1) \ne 0$, establishes an
exact closed-form expression for $S_{2r-1}(-m^3)$ and $S_{2r}(-m^3)$ in terms of $Q(r)$, $R(r)$,
the partial product `MultipleZeta.cubicPartialProd`, and the falling-rising denominator
$\prod_{j=0}^{m-1} (r + j)(2r - 1 - 2j)$, and deduces $O(r^{-2})$ decay as $r \to \infty$.

## Main declarations

- `MultipleZeta.tendsto_altOneTwoPolyReal_neg_cube`: $\lim_{k \to \infty} S_k(-m^3) = 0$ on
  $\mathbb{R}$ for every $m \ge 1$
- `MultipleZeta.tendsto_altOneTwoPoly_neg_cube`: $\lim_{k \to \infty} S_k(-m^3) = 0$ on
  $\mathbb{C}$ for every $m \ge 1$

## References

* Ce Xu, Jianqiang Zhao, *On Some Unramified Families of Motivic Euler Sums*, arXiv:2309.06925
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace MultipleZeta

open Filter Finset Polynomial
open scoped Topology

section NegativeCubes

private lemma poly_funext {p q : ℚ[X]} (h : ∀ x : ℚ, p.eval x = q.eval x) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hcard : ((Finset.range ((p - q).natDegree + 1)).image (fun n : ℕ ↦ (n : ℚ))).card ≤
      (p - q).roots.toFinset.card := by
    refine Finset.card_le_card fun x hx ↦ ?_
    rw [Finset.mem_image] at hx
    obtain ⟨n, _, rfl⟩ := hx
    rw [Multiset.mem_toFinset, mem_roots hsub, IsRoot.def, eval_sub, h, sub_self]
  have hcard_im : ((Finset.range ((p - q).natDegree + 1)).image (fun n : ℕ ↦ (n : ℚ))).card =
      (p - q).natDegree + 1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro i j hij; exact Nat.cast_injective hij
  have hle : (p - q).roots.toFinset.card ≤ (p - q).natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots' _)
  omega

private lemma coeff_mul_X_ite (p : ℚ[X]) (n : ℕ) :
    (p * X).coeff n = if 1 ≤ n then p.coeff (n - 1) else 0 := by
  cases n with
  | zero => simp
  | succ k => simp [coeff_mul_X]

private lemma finset_sum_coeff' {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff ℚ n) f s

private lemma coeff_comp_neg_X' (p : ℚ[X]) (n : ℕ) :
    (p.comp (-X)).coeff n = (-1 : ℚ) ^ n * p.coeff n := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, finset_sum_coeff']
  have hterm : ∀ k ∈ p.support,
      (C (p.coeff k) * (-X : ℚ[X]) ^ k).coeff n =
        if k = n then (-1 : ℚ) ^ n * p.coeff n else 0 := by
    intro k _
    have hpow : (-X : ℚ[X]) ^ k = C ((-1 : ℚ) ^ k) * X ^ k := by
      rw [neg_eq_neg_one_mul, mul_pow, ← C_1, ← C_neg, ← C_pow]
    rw [hpow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
    by_cases hkn : k = n
    · subst hkn; simp; ring
    · simp [hkn, Ne.symm hkn]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [notMem_support_iff.mp hmem, mul_zero]

private lemma quad_pow_coeffs (c d : ℚ) : ∀ j : ℕ,
    (∀ n : ℕ, 2 * j < n → ((X ^ 2 + C c * X + C d) ^ j).coeff n = 0) ∧
    ((X ^ 2 + C c * X + C d) ^ j).coeff (2 * j) = 1 ∧
    (1 ≤ j → ((X ^ 2 + C c * X + C d) ^ j).coeff (2 * j - 1) = (j : ℚ) * c)
  | 0 => by
    refine ⟨fun n hn ↦ ?_, by simp, by omega⟩
    rw [pow_zero, coeff_one]
    simp [Nat.ne_of_gt hn]
  | j + 1 => by
    obtain ⟨hhi, htop, hsub⟩ := quad_pow_coeffs c d j
    set p : ℚ[X] := (X ^ 2 + C c * X + C d) ^ j
    have hmul : (X ^ 2 + C c * X + C d) ^ (j + 1) =
        p * X ^ 2 + C c * (p * X) + C d * p := by
      rw [pow_succ]
      ring
    have hcoeff : ∀ n : ℕ, ((X ^ 2 + C c * X + C d) ^ (j + 1)).coeff n =
        (if 2 ≤ n then p.coeff (n - 2) else 0) +
        c * (if 1 ≤ n then p.coeff (n - 1) else 0) +
        d * p.coeff n := by
      intro n
      rw [hmul, coeff_add, coeff_add, coeff_mul_X_pow', coeff_C_mul, coeff_mul_X_ite, coeff_C_mul]
    refine ⟨fun n hn ↦ ?_, ?_, fun _ ↦ ?_⟩
    · rw [hcoeff n]
      have h0 : p.coeff n = 0 := hhi n (by omega)
      have h1 : (if 1 ≤ n then p.coeff (n - 1) else 0) = 0 := by
        split_ifs with hn1
        · exact hhi (n - 1) (by omega)
        · rfl
      have h2 : (if 2 ≤ n then p.coeff (n - 2) else 0) = 0 := by
        split_ifs with hn2
        · exact hhi (n - 2) (by omega)
        · rfl
      rw [h0, h1, h2]
      ring
    · rw [hcoeff (2 * (j + 1))]
      have hge2 : 2 ≤ 2 * (j + 1) := by omega
      have hge1 : 1 ≤ 2 * (j + 1) := by omega
      have hsub2 : 2 * (j + 1) - 2 = 2 * j := by omega
      have h0 : p.coeff (2 * (j + 1)) = 0 := hhi _ (by omega)
      have h1 : p.coeff (2 * (j + 1) - 1) = 0 := hhi _ (by omega)
      simp only [hge2, hge1, ↓reduceIte, hsub2, htop, h1, h0]
      ring
    · rw [hcoeff (2 * (j + 1) - 1)]
      have hge1 : 1 ≤ 2 * (j + 1) - 1 := by omega
      have hsub1 : 2 * (j + 1) - 1 - 1 = 2 * j := by omega
      have h0 : p.coeff (2 * (j + 1) - 1) = 0 := hhi _ (by omega)
      rcases j with _ | j'
      · have htop0 : p.coeff 0 = 1 := by simpa using htop
        simp only [Nat.zero_add, mul_one, Nat.reduceSub, Nat.not_ofNat_le_one, ↓reduceIte,
          le_refl, tsub_self, htop0, h0]
        ring
      · have hge2 : 2 ≤ 2 * (j' + 1 + 1) - 1 := by omega
        have hsub2 : 2 * (j' + 1 + 1) - 1 - 2 = 2 * (j' + 1) - 1 := by omega
        have hprev := hsub (by omega)
        simp only [hge2, hge1, ↓reduceIte, hsub2, hsub1, hprev, htop, h0]
        push_cast
        ring

private noncomputable def qBasis (j : ℕ) : ℚ[X] :=
  (X ^ 2 + C (-(1 / 2 : ℚ)) * X + C 0) ^ j

private noncomputable def rBasis (j : ℕ) : ℚ[X] :=
  (X ^ 2 + C (1 / 2 : ℚ) * X + C 0) ^ j

private lemma qBasis_symm (j : ℕ) :
    (qBasis j).comp (-X + C (1 / 2 : ℚ)) = qBasis j := by
  refine poly_funext fun x ↦ ?_
  unfold qBasis
  simp only [eval_comp, eval_pow, eval_add, eval_mul, eval_neg, eval_X, eval_C]
  ring

private lemma rBasis_symm (j : ℕ) :
    (rBasis j).comp (-X - C (1 / 2 : ℚ)) = rBasis j := by
  refine poly_funext fun x ↦ ?_
  unfold rBasis
  simp only [eval_comp, eval_pow, eval_add, eval_sub, eval_mul, eval_neg, eval_X, eval_C]
  ring

private lemma qBasis_comp_add_one (j : ℕ) :
    (qBasis j).comp (X + 1) = (X ^ 2 + C (3 / 2 : ℚ) * X + C (1 / 2 : ℚ)) ^ j := by
  refine poly_funext fun x ↦ ?_
  unfold qBasis
  simp only [eval_comp, eval_pow, eval_add, eval_mul, eval_X, eval_C, eval_one]
  ring

private lemma rBasis_comp_add_one (j : ℕ) :
    (rBasis j).comp (X + 1) = (X ^ 2 + C (5 / 2 : ℚ) * X + C (3 / 2 : ℚ)) ^ j := by
  refine poly_funext fun x ↦ ?_
  unfold rBasis
  simp only [eval_comp, eval_pow, eval_add, eval_mul, eval_X, eval_C, eval_one]
  ring

private noncomputable def polyEq1 (m : ℕ) (Q R : ℚ[X]) : ℚ[X] :=
  (2 * X + 1) * (2 * X - C ((2 * m : ℚ) - 1)) * Q.comp (X + 1) +
    (4 * X + 1) * R - 4 * X * (X + C (m : ℚ)) * Q

private noncomputable def polyEq2 (m : ℕ) (Q R : ℚ[X]) : ℚ[X] :=
  C (4 : ℚ) * ((X + 1) ^ 2 - C (m : ℚ) * (X + 1) + C ((m : ℚ) ^ 2)) * R.comp (X + 1) +
    (4 * X + 3) * Q.comp (X + 1) -
    ((2 * X + 1) ^ 2 + C (2 * (m : ℚ)) * (2 * X + 1) + C (4 * (m : ℚ) ^ 2)) * R

private lemma polyEq1_antisymm (m : ℕ) {Q R : ℚ[X]}
    (hQ : Q.comp (-X + C (1 / 2 : ℚ)) = Q) (hR : R.comp (-X - C (1 / 2 : ℚ)) = R) :
    (polyEq1 m Q R).comp (-X - C (1 / 2 : ℚ)) = -polyEq1 m Q R := by
  refine poly_funext fun x ↦ ?_
  have hQ1 : Q.eval (-x - 1 / 2 + 1) = Q.eval x := by
    have h := congr_arg (eval x) hQ
    simp only [eval_comp, eval_add, eval_neg, eval_X, eval_C] at h
    convert h using 2; ring
  have hQ2 : Q.eval (-x - 1 / 2) = Q.eval (x + 1) := by
    have h := congr_arg (eval (x + 1)) hQ
    simp only [eval_comp, eval_add, eval_neg, eval_X, eval_C] at h
    convert h using 2; ring
  have hR1 : R.eval (-x - 1 / 2) = R.eval x := by
    have h := congr_arg (eval x) hR
    simp only [eval_comp, eval_sub, eval_neg, eval_X, eval_C] at h
    exact h
  unfold polyEq1
  simp only [eval_comp, eval_neg, eval_sub, eval_add, eval_mul, eval_X, eval_C, eval_one,
    eval_ofNat]
  rw [hQ1, hQ2, hR1]
  ring

private lemma polyEq2_antisymm (m : ℕ) {Q R : ℚ[X]}
    (hQ : Q.comp (-X + C (1 / 2 : ℚ)) = Q) (hR : R.comp (-X - C (1 / 2 : ℚ)) = R) :
    (polyEq2 m Q R).comp (-X - C (3 / 2 : ℚ)) = -polyEq2 m Q R := by
  refine poly_funext fun x ↦ ?_
  have hR1 : R.eval (-x - 3 / 2 + 1) = R.eval x := by
    have h := congr_arg (eval x) hR
    simp only [eval_comp, eval_sub, eval_neg, eval_X, eval_C] at h
    convert h using 2; ring
  have hR2 : R.eval (-x - 3 / 2) = R.eval (x + 1) := by
    have h := congr_arg (eval (x + 1)) hR
    simp only [eval_comp, eval_sub, eval_neg, eval_X, eval_C] at h
    convert h using 2; ring
  have hQ1 : Q.eval (-x - 3 / 2 + 1) = Q.eval (x + 1) := by
    have h := congr_arg (eval (x + 1)) hQ
    simp only [eval_comp, eval_add, eval_neg, eval_X, eval_C] at h
    convert h using 2; ring
  unfold polyEq2
  simp only [eval_comp, eval_neg, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    eval_one, eval_ofNat]
  rw [hR1, hR2, hQ1]
  ring

private lemma coeff_shift_of_deg_le {p : ℚ[X]} {d : ℕ} (c : ℚ)
    (hhi : ∀ n, d < n → p.coeff n = 0) :
    (∀ n, d < n → (p.comp (X + C c)).coeff n = 0) ∧
    (p.comp (X + C c)).coeff d = p.coeff d := by
  have hdeg : p.natDegree ≤ d := by
    by_contra hlt
    push Not at hlt
    exact (leadingCoeff_ne_zero.mpr (by
      intro hp0; simp [hp0] at hlt)) (hhi p.natDegree hlt)
  have hcomp_deg : (p.comp (X + C c)).natDegree ≤ d := by
    calc (p.comp (X + C c)).natDegree ≤ p.natDegree * (X + C c).natDegree :=
          natDegree_comp_le
      _ ≤ p.natDegree * 1 := by
          gcongr
          exact (natDegree_X_add_C c).le
      _ = p.natDegree := mul_one _
      _ ≤ d := hdeg
  refine ⟨fun n hn ↦ coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hcomp_deg hn), ?_⟩
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, finset_sum_coeff']
  have hterm : ∀ k ∈ p.support,
      (C (p.coeff k) * (X + C c) ^ k).coeff d = if k = d then p.coeff d else 0 := by
    intro k hk
    have hkd : k ≤ d := by
      by_contra hgt
      push Not at hgt
      exact (mem_support_iff.mp hk) (hhi k hgt)
    rw [coeff_C_mul]
    rcases eq_or_lt_of_le hkd with rfl | hlt
    · simp only [↓reduceIte]
      have hmon : ((X + C c : ℚ[X]) ^ k).coeff k = 1 := by
        have hm : ((X + C c : ℚ[X]) ^ k).Monic := (monic_X_add_C c).pow k
        have hd : ((X + C c : ℚ[X]) ^ k).natDegree = k := by
          rw [natDegree_pow, natDegree_X_add_C, mul_one]
        simpa only [Polynomial.leadingCoeff, hd] using hm.leadingCoeff
      rw [hmon, mul_one]
    · simp only [ne_of_lt hlt, ↓reduceIte]
      have hd : ((X + C c : ℚ[X]) ^ k).natDegree < d := by
        rw [natDegree_pow, natDegree_X_add_C, mul_one]
        exact hlt
      rw [coeff_eq_zero_of_natDegree_lt hd, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · exact (notMem_support_iff.mp hmem).symm

private lemma odd_poly_eq_zero_of_odd_coeffs {s : ℚ[X]} {m : ℕ}
    (hodd : s.comp (-X) = -s)
    (hhi : ∀ n, 2 * m ≤ n → s.coeff n = 0)
    (hodd_c : ∀ j : Fin m, s.coeff (2 * j.val + 1) = 0) :
    s = 0 := by
  ext n
  rw [coeff_zero]
  by_cases hlt : n < 2 * m
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h := congr_arg (fun p : ℚ[X] ↦ p.coeff (k + k)) hodd
      rw [coeff_comp_neg_X', coeff_neg] at h
      have hpow : (-1 : ℚ) ^ (k + k) = 1 := by
        rw [← two_mul, pow_mul]
        norm_num
      rw [hpow, one_mul] at h
      linarith
    · exact hodd_c ⟨k, by omega⟩
  · exact hhi n (by omega)

private lemma polyEq1_qBasis_coeffs (m j : ℕ) (hj : j < m) :
    (∀ n, 2 * m - 1 < n → (polyEq1 m (qBasis j) 0).coeff n = 0) ∧
    (polyEq1 m (qBasis j) 0).coeff (2 * m - 1) = if j + 1 = m then -4 else 0 := by
  have hform : polyEq1 m (qBasis j) 0 =
      (C 4 * X ^ 2 + C (4 - 4 * (m : ℚ)) * X + C (1 - 2 * (m : ℚ))) *
        (X ^ 2 + C (3 / 2 : ℚ) * X + C (1 / 2 : ℚ)) ^ j -
      (C 4 * X ^ 2 + C (4 * (m : ℚ)) * X) *
        (X ^ 2 + C (-(1 / 2 : ℚ)) * X + C 0) ^ j := by
    unfold polyEq1
    rw [qBasis_comp_add_one, qBasis, mul_zero, add_zero]
    simp only [map_sub, map_mul, map_ofNat, map_one]
    ring
  set p1 : ℚ[X] := (X ^ 2 + C (3 / 2 : ℚ) * X + C (1 / 2 : ℚ)) ^ j
  set p2 : ℚ[X] := (X ^ 2 + C (-(1 / 2 : ℚ)) * X + C 0) ^ j
  obtain ⟨h1hi, h1top, h1sub⟩ := quad_pow_coeffs (3 / 2 : ℚ) (1 / 2 : ℚ) j
  obtain ⟨h2hi, h2top, h2sub⟩ := quad_pow_coeffs (-(1 / 2 : ℚ)) 0 j
  change ∀ n, 2 * j < n → p1.coeff n = 0 at h1hi
  change p1.coeff (2 * j) = 1 at h1top
  change 1 ≤ j → p1.coeff (2 * j - 1) = (j : ℚ) * (3 / 2 : ℚ) at h1sub
  change ∀ n, 2 * j < n → p2.coeff n = 0 at h2hi
  change p2.coeff (2 * j) = 1 at h2top
  change 1 ≤ j → p2.coeff (2 * j - 1) = (j : ℚ) * (-(1 / 2 : ℚ)) at h2sub
  have hcoeff : ∀ n : ℕ, (polyEq1 m (qBasis j) 0).coeff n =
      4 * (if 2 ≤ n then p1.coeff (n - 2) - p2.coeff (n - 2) else 0) +
      (4 - 4 * (m : ℚ)) * (if 1 ≤ n then p1.coeff (n - 1) else 0) -
      (4 * (m : ℚ)) * (if 1 ≤ n then p2.coeff (n - 1) else 0) +
      (1 - 2 * (m : ℚ)) * p1.coeff n := by
    intro n
    have hre : polyEq1 m (qBasis j) 0 =
        C 4 * ((p1 - p2) * X ^ 2) +
        C (4 - 4 * (m : ℚ)) * (p1 * X) -
        C (4 * (m : ℚ)) * (p2 * X) +
        C (1 - 2 * (m : ℚ)) * p1 := by
      rw [hform]; ring
    rw [hre, coeff_add, coeff_sub, coeff_add, coeff_C_mul, coeff_mul_X_pow',
      coeff_C_mul, coeff_mul_X_ite, coeff_C_mul, coeff_mul_X_ite, coeff_C_mul]
    split_ifs <;> simp
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · rw [hcoeff n]
    have h2 : (if 2 ≤ n then p1.coeff (n - 2) - p2.coeff (n - 2) else 0) = 0 := by
      split_ifs with hn2
      · rcases eq_or_lt_of_le (show 2 * j ≤ n - 2 by omega) with heq | hlt
        · rw [← heq, h1top, h2top, sub_self]
        · rw [h1hi _ hlt, h2hi _ hlt, sub_self]
      · rfl
    have h1a : (if 1 ≤ n then p1.coeff (n - 1) else 0) = 0 := by
      split_ifs with hn1
      · exact h1hi _ (by omega)
      · rfl
    have h1b : (if 1 ≤ n then p2.coeff (n - 1) else 0) = 0 := by
      split_ifs with hn1
      · exact h2hi _ (by omega)
      · rfl
    have h0 : p1.coeff n = 0 := h1hi _ (by omega)
    rw [h2, h1a, h1b, h0]
    ring
  · rw [hcoeff (2 * m - 1)]
    by_cases heq : j + 1 = m
    · simp only [heq, ↓reduceIte]
      subst heq
      have hge1 : 1 ≤ 2 * (j + 1) - 1 := by omega
      have hsub1 : 2 * (j + 1) - 1 - 1 = 2 * j := by omega
      have h0 : p1.coeff (2 * (j + 1) - 1) = 0 := h1hi _ (by omega)
      rcases j with _ | j'
      · have h1t : p1.coeff 0 = 1 := h1top
        have h2t : p2.coeff 0 = 1 := h2top
        simp only [Nat.zero_add, mul_one, Nat.reduceSub, Nat.not_ofNat_le_one, ↓reduceIte,
          le_refl, tsub_self, h1t, h2t, h0]
        ring
      · have hge2 : 2 ≤ 2 * (j' + 1 + 1) - 1 := by omega
        have hsub2 : 2 * (j' + 1 + 1) - 1 - 2 = 2 * (j' + 1) - 1 := by omega
        have h1s := h1sub (by omega)
        have h2s := h2sub (by omega)
        simp only [hge2, hge1, ↓reduceIte, hsub2, hsub1, h1s, h2s, h1top, h2top, h0]
        push_cast
        ring
    · simp only [heq, ↓reduceIte]
      have h2 : (if 2 ≤ 2 * m - 1 then
          p1.coeff (2 * m - 1 - 2) - p2.coeff (2 * m - 1 - 2) else 0) = 0 := by
        split_ifs with hn2
        · rw [h1hi _ (by omega), h2hi _ (by omega), sub_self]
        · rfl
      have h1a : (if 1 ≤ 2 * m - 1 then p1.coeff (2 * m - 1 - 1) else 0) = 0 := by
        split_ifs with hn1
        · exact h1hi _ (by omega)
        · rfl
      have h1b : (if 1 ≤ 2 * m - 1 then p2.coeff (2 * m - 1 - 1) else 0) = 0 := by
        split_ifs with hn1
        · exact h2hi _ (by omega)
        · rfl
      have h0 : p1.coeff (2 * m - 1) = 0 := h1hi _ (by omega)
      rw [h2, h1a, h1b, h0]
      ring

private lemma polyEq1_rBasis_coeffs (m j : ℕ) (hj : j < m) :
    (∀ n, 2 * m - 1 < n → (polyEq1 m 0 (rBasis j)).coeff n = 0) ∧
    (polyEq1 m 0 (rBasis j)).coeff (2 * m - 1) = if j + 1 = m then 4 else 0 := by
  have hform : polyEq1 m 0 (rBasis j) = C 4 * (rBasis j * X) + rBasis j := by
    unfold polyEq1
    simp only [Polynomial.zero_comp, mul_zero, zero_add, sub_zero, map_ofNat]
    ring
  obtain ⟨hhi, htop, _⟩ := quad_pow_coeffs (1 / 2 : ℚ) 0 j
  change ∀ n, 2 * j < n → (rBasis j).coeff n = 0 at hhi
  change (rBasis j).coeff (2 * j) = 1 at htop
  have hcoeff : ∀ n : ℕ, (polyEq1 m 0 (rBasis j)).coeff n =
      4 * (if 1 ≤ n then (rBasis j).coeff (n - 1) else 0) + (rBasis j).coeff n := by
    intro n
    rw [hform, coeff_add, coeff_C_mul, coeff_mul_X_ite]
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · rw [hcoeff n]
    have h1 : (if 1 ≤ n then (rBasis j).coeff (n - 1) else 0) = 0 := by
      split_ifs with hn1
      · exact hhi _ (by omega)
      · rfl
    rw [h1, hhi _ (by omega)]
    ring
  · rw [hcoeff (2 * m - 1)]
    by_cases heq : j + 1 = m
    · simp only [heq, ↓reduceIte]
      subst heq
      have hge1 : 1 ≤ 2 * (j + 1) - 1 := by omega
      have hsub1 : 2 * (j + 1) - 1 - 1 = 2 * j := by omega
      have h0 : (rBasis j).coeff (2 * (j + 1) - 1) = 0 := hhi _ (by omega)
      simp only [hge1, ↓reduceIte, hsub1, htop, h0]
      ring
    · simp only [heq, ↓reduceIte]
      have h1 : (if 1 ≤ 2 * m - 1 then (rBasis j).coeff (2 * m - 1 - 1) else 0) = 0 := by
        split_ifs with hn1
        · exact hhi _ (by omega)
        · rfl
      rw [h1, hhi _ (by omega)]
      ring

private lemma polyEq2_rBasis_coeffs (m j : ℕ) (hj : j < m) :
    (∀ n, 2 * m - 1 < n → (polyEq2 m 0 (rBasis j)).coeff n = 0) ∧
    (polyEq2 m 0 (rBasis j)).coeff (2 * m - 1) = if j + 1 = m then -4 else 0 := by
  have hform : polyEq2 m 0 (rBasis j) =
      (C 4 * X ^ 2 + C (8 - 4 * (m : ℚ)) * X + C (4 - 4 * (m : ℚ) + 4 * (m : ℚ) ^ 2)) *
        (X ^ 2 + C (5 / 2 : ℚ) * X + C (3 / 2 : ℚ)) ^ j -
      (C 4 * X ^ 2 + C (4 + 4 * (m : ℚ)) * X + C (1 + 2 * (m : ℚ) + 4 * (m : ℚ) ^ 2)) *
        (X ^ 2 + C (1 / 2 : ℚ) * X + C 0) ^ j := by
    unfold polyEq2
    rw [rBasis_comp_add_one, rBasis, Polynomial.zero_comp, mul_zero, add_zero]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
    ring
  set p1 : ℚ[X] := (X ^ 2 + C (5 / 2 : ℚ) * X + C (3 / 2 : ℚ)) ^ j
  set p2 : ℚ[X] := (X ^ 2 + C (1 / 2 : ℚ) * X + C 0) ^ j
  obtain ⟨h1hi, h1top, h1sub⟩ := quad_pow_coeffs (5 / 2 : ℚ) (3 / 2 : ℚ) j
  obtain ⟨h2hi, h2top, h2sub⟩ := quad_pow_coeffs (1 / 2 : ℚ) 0 j
  change ∀ n, 2 * j < n → p1.coeff n = 0 at h1hi
  change p1.coeff (2 * j) = 1 at h1top
  change 1 ≤ j → p1.coeff (2 * j - 1) = (j : ℚ) * (5 / 2 : ℚ) at h1sub
  change ∀ n, 2 * j < n → p2.coeff n = 0 at h2hi
  change p2.coeff (2 * j) = 1 at h2top
  change 1 ≤ j → p2.coeff (2 * j - 1) = (j : ℚ) * (1 / 2 : ℚ) at h2sub
  have hcoeff : ∀ n : ℕ, (polyEq2 m 0 (rBasis j)).coeff n =
      4 * (if 2 ≤ n then p1.coeff (n - 2) - p2.coeff (n - 2) else 0) +
      (8 - 4 * (m : ℚ)) * (if 1 ≤ n then p1.coeff (n - 1) else 0) -
      (4 + 4 * (m : ℚ)) * (if 1 ≤ n then p2.coeff (n - 1) else 0) +
      (4 - 4 * (m : ℚ) + 4 * (m : ℚ) ^ 2) * p1.coeff n -
      (1 + 2 * (m : ℚ) + 4 * (m : ℚ) ^ 2) * p2.coeff n := by
    intro n
    have hre : polyEq2 m 0 (rBasis j) =
        C 4 * ((p1 - p2) * X ^ 2) +
        C (8 - 4 * (m : ℚ)) * (p1 * X) -
        C (4 + 4 * (m : ℚ)) * (p2 * X) +
        C (4 - 4 * (m : ℚ) + 4 * (m : ℚ) ^ 2) * p1 -
        C (1 + 2 * (m : ℚ) + 4 * (m : ℚ) ^ 2) * p2 := by
      rw [hform]; ring
    rw [hre, coeff_sub, coeff_add, coeff_sub, coeff_add, coeff_C_mul, coeff_mul_X_pow',
      coeff_C_mul, coeff_mul_X_ite, coeff_C_mul, coeff_mul_X_ite, coeff_C_mul, coeff_C_mul]
    split_ifs <;> simp
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · rw [hcoeff n]
    have h2 : (if 2 ≤ n then p1.coeff (n - 2) - p2.coeff (n - 2) else 0) = 0 := by
      split_ifs with hn2
      · rcases eq_or_lt_of_le (show 2 * j ≤ n - 2 by omega) with heq | hlt
        · rw [← heq, h1top, h2top, sub_self]
        · rw [h1hi _ hlt, h2hi _ hlt, sub_self]
      · rfl
    have h1a : (if 1 ≤ n then p1.coeff (n - 1) else 0) = 0 := by
      split_ifs with hn1
      · exact h1hi _ (by omega)
      · rfl
    have h1b : (if 1 ≤ n then p2.coeff (n - 1) else 0) = 0 := by
      split_ifs with hn1
      · exact h2hi _ (by omega)
      · rfl
    rw [h2, h1a, h1b, h1hi _ (by omega), h2hi _ (by omega)]
    ring
  · rw [hcoeff (2 * m - 1)]
    by_cases heq : j + 1 = m
    · simp only [heq, ↓reduceIte]
      subst heq
      have hge1 : 1 ≤ 2 * (j + 1) - 1 := by omega
      have hsub1 : 2 * (j + 1) - 1 - 1 = 2 * j := by omega
      have h0a : p1.coeff (2 * (j + 1) - 1) = 0 := h1hi _ (by omega)
      have h0b : p2.coeff (2 * (j + 1) - 1) = 0 := h2hi _ (by omega)
      rcases j with _ | j'
      · have h1t : p1.coeff 0 = 1 := h1top
        have h2t : p2.coeff 0 = 1 := h2top
        simp only [Nat.zero_add, mul_one, Nat.reduceSub, Nat.not_ofNat_le_one, ↓reduceIte,
          le_refl, tsub_self, h1t, h2t, h0a, h0b]
        ring
      · have hge2 : 2 ≤ 2 * (j' + 1 + 1) - 1 := by omega
        have hsub2 : 2 * (j' + 1 + 1) - 1 - 2 = 2 * (j' + 1) - 1 := by omega
        have h1s := h1sub (by omega)
        have h2s := h2sub (by omega)
        simp only [hge2, hge1, ↓reduceIte, hsub2, hsub1, h1s, h2s, h1top, h2top, h0a, h0b]
        push_cast
        ring
    · simp only [heq, ↓reduceIte]
      have h2 : (if 2 ≤ 2 * m - 1 then
          p1.coeff (2 * m - 1 - 2) - p2.coeff (2 * m - 1 - 2) else 0) = 0 := by
        split_ifs with hn2
        · rw [h1hi _ (by omega), h2hi _ (by omega), sub_self]
        · rfl
      have h1a : (if 1 ≤ 2 * m - 1 then p1.coeff (2 * m - 1 - 1) else 0) = 0 := by
        split_ifs with hn1
        · exact h1hi _ (by omega)
        · rfl
      have h1b : (if 1 ≤ 2 * m - 1 then p2.coeff (2 * m - 1 - 1) else 0) = 0 := by
        split_ifs with hn1
        · exact h2hi _ (by omega)
        · rfl
      rw [h2, h1a, h1b, h1hi _ (by omega), h2hi _ (by omega)]
      ring

private lemma polyEq2_qBasis_coeffs (m j : ℕ) (hj : j < m) :
    (∀ n, 2 * m - 1 < n → (polyEq2 m (qBasis j) 0).coeff n = 0) ∧
    (polyEq2 m (qBasis j) 0).coeff (2 * m - 1) = if j + 1 = m then 4 else 0 := by
  set p1 : ℚ[X] := (X ^ 2 + C (3 / 2 : ℚ) * X + C (1 / 2 : ℚ)) ^ j
  have hform : polyEq2 m (qBasis j) 0 = C 4 * (p1 * X) + C 3 * p1 := by
    unfold polyEq2
    rw [qBasis_comp_add_one, Polynomial.zero_comp, mul_zero, zero_add, mul_zero, sub_zero]
    simp only [map_ofNat]
    dsimp only [p1]
    ring
  obtain ⟨hhi, htop, _⟩ := quad_pow_coeffs (3 / 2 : ℚ) (1 / 2 : ℚ) j
  change ∀ n, 2 * j < n → p1.coeff n = 0 at hhi
  change p1.coeff (2 * j) = 1 at htop
  have hcoeff : ∀ n : ℕ, (polyEq2 m (qBasis j) 0).coeff n =
      4 * (if 1 ≤ n then p1.coeff (n - 1) else 0) + 3 * p1.coeff n := by
    intro n
    rw [hform, coeff_add, coeff_C_mul, coeff_mul_X_ite, coeff_C_mul]
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · rw [hcoeff n]
    have h1 : (if 1 ≤ n then p1.coeff (n - 1) else 0) = 0 := by
      split_ifs with hn1
      · exact hhi _ (by omega)
      · rfl
    rw [h1, hhi _ (by omega)]
    ring
  · rw [hcoeff (2 * m - 1)]
    by_cases heq : j + 1 = m
    · simp only [heq, ↓reduceIte]
      subst heq
      have hge1 : 1 ≤ 2 * (j + 1) - 1 := by omega
      have hsub1 : 2 * (j + 1) - 1 - 1 = 2 * j := by omega
      have h0 : p1.coeff (2 * (j + 1) - 1) = 0 := hhi _ (by omega)
      simp only [hge1, ↓reduceIte, hsub1, htop, h0]
      ring
    · simp only [heq, ↓reduceIte]
      have h1 : (if 1 ≤ 2 * m - 1 then p1.coeff (2 * m - 1 - 1) else 0) = 0 := by
        split_ifs with hn1
        · exact hhi _ (by omega)
        · rfl
      rw [h1, hhi _ (by omega)]
      ring

private lemma polyEq1_linear (m : ℕ) (a b : Fin m → ℚ) :
    polyEq1 m (∑ j : Fin m, C (a j) * qBasis j.val) (∑ j : Fin m, C (b j) * rBasis j.val) =
      ∑ j : Fin m, C (a j) * polyEq1 m (qBasis j.val) 0 +
      ∑ j : Fin m, C (b j) * polyEq1 m 0 (rBasis j.val) := by
  unfold polyEq1
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.zero_comp,
    mul_zero, add_zero, sub_zero, zero_add]
  rw [add_sub_right_comm]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma polyEq2_linear (m : ℕ) (a b : Fin m → ℚ) :
    polyEq2 m (∑ j : Fin m, C (a j) * qBasis j.val) (∑ j : Fin m, C (b j) * rBasis j.val) =
      ∑ j : Fin m, C (a j) * polyEq2 m (qBasis j.val) 0 +
      ∑ j : Fin m, C (b j) * polyEq2 m 0 (rBasis j.val) := by
  unfold polyEq2
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.zero_comp,
    mul_zero, add_zero, sub_zero, zero_add]
  rw [add_sub_right_comm, add_comm]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma exists_poly_solution_neg_cube {m : ℕ} (hm : 1 ≤ m) :
    ∃ Q R : ℚ[X],
      Q.eval 1 ≠ 0 ∧
      Q.natDegree ≤ 2 * (m - 1) ∧
      R.natDegree ≤ 2 * (m - 1) ∧
      polyEq1 m Q R = 0 ∧
      polyEq2 m Q R = 0 := by
  let Qof : (Fin m → ℚ) → ℚ[X] := fun a ↦ ∑ j : Fin m, C (a j) * qBasis j.val
  let Rof : (Fin m → ℚ) → ℚ[X] := fun b ↦ ∑ j : Fin m, C (b j) * rBasis j.val
  let S1 : (Fin m → ℚ) × (Fin m → ℚ) → ℚ[X] :=
    fun v ↦ (polyEq1 m (Qof v.1) (Rof v.2)).comp (X + C (-(1 / 4 : ℚ)))
  let S2 : (Fin m → ℚ) × (Fin m → ℚ) → ℚ[X] :=
    fun v ↦ (polyEq2 m (Qof v.1) (Rof v.2)).comp (X + C (-(3 / 4 : ℚ)))
  have hQ_add : ∀ a₁ a₂, Qof (a₁ + a₂) = Qof a₁ + Qof a₂ := by
    intro a₁ a₂; simp only [Qof, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have hQ_smul : ∀ (c : ℚ) a, Qof (c • a) = C c * Qof a := by
    intro c a; simp only [Qof, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]
  have hR_add : ∀ b₁ b₂, Rof (b₁ + b₂) = Rof b₁ + Rof b₂ := by
    intro b₁ b₂; simp only [Rof, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have hR_smul : ∀ (c : ℚ) b, Rof (c • b) = C c * Rof b := by
    intro c b; simp only [Rof, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]
  have hS1_add : ∀ v₁ v₂, S1 (v₁ + v₂) = S1 v₁ + S1 v₂ := by
    intro v₁ v₂
    dsimp only [S1, Prod.fst_add, Prod.snd_add]
    rw [hQ_add, hR_add]
    unfold polyEq1
    simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp]
    ring
  have hS1_smul : ∀ (c : ℚ) v, S1 (c • v) = C c * S1 v := by
    intro c v
    dsimp only [S1, Prod.smul_fst, Prod.smul_snd]
    rw [hQ_smul, hR_smul]
    unfold polyEq1
    simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp]
    ring
  have hS2_add : ∀ v₁ v₂, S2 (v₁ + v₂) = S2 v₁ + S2 v₂ := by
    intro v₁ v₂
    dsimp only [S2, Prod.fst_add, Prod.snd_add]
    rw [hQ_add, hR_add]
    unfold polyEq2
    simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp]
    ring
  have hS2_smul : ∀ (c : ℚ) v, S2 (c • v) = C c * S2 v := by
    intro c v
    dsimp only [S2, Prod.smul_fst, Prod.smul_snd]
    rw [hQ_smul, hR_smul]
    unfold polyEq2
    simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp]
    ring
  let T : ((Fin m → ℚ) × (Fin m → ℚ)) →ₗ[ℚ] ((Fin m → ℚ) × (Fin (m - 1) → ℚ)) :=
    { toFun := fun v ↦ (fun j ↦ (S1 v).coeff (2 * j.val + 1), fun j ↦ (S2 v).coeff (2 * j.val + 1))
      map_add' := fun v₁ v₂ ↦ by
        ext j
        · simp [hS1_add]
        · simp [hS2_add]
      map_smul' := fun c v ↦ by
        ext j
        · simp [hS1_smul]
        · simp [hS2_smul] }
  have hlt : Module.finrank ℚ ((Fin m → ℚ) × (Fin (m - 1) → ℚ)) <
      Module.finrank ℚ ((Fin m → ℚ) × (Fin m → ℚ)) := by
    simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
    omega
  have hker_nontriv : ∃ v : (Fin m → ℚ) × (Fin m → ℚ), v ≠ 0 ∧ T v = 0 := by
    have hpos : 0 < Module.finrank ℚ (LinearMap.ker T) := by
      have hrm := LinearMap.finrank_range_add_finrank_ker T
      have hrle : Module.finrank ℚ (LinearMap.range T) ≤
          Module.finrank ℚ ((Fin m → ℚ) × (Fin (m - 1) → ℚ)) :=
        Submodule.finrank_le _
      omega
    have hne_bot : LinearMap.ker T ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hpos
      omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    exact ⟨v, hv0, LinearMap.mem_ker.mp hv⟩
  obtain ⟨⟨a, b⟩, hab_ne, hTab⟩ := hker_nontriv
  have hP1_hi : ∀ n, 2 * m - 1 < n → (polyEq1 m (Qof a) (Rof b)).coeff n = 0 := by
    intro n hn
    rw [polyEq1_linear, coeff_add, finset_sum_coeff', finset_sum_coeff']
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro j _
      rw [coeff_C_mul, (polyEq1_rBasis_coeffs m j.val j.isLt).1 n hn, mul_zero]
    · intro j _
      rw [coeff_C_mul, (polyEq1_qBasis_coeffs m j.val j.isLt).1 n hn, mul_zero]
  have hP2_hi : ∀ n, 2 * m - 1 < n → (polyEq2 m (Qof a) (Rof b)).coeff n = 0 := by
    intro n hn
    rw [polyEq2_linear, coeff_add, finset_sum_coeff', finset_sum_coeff']
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro j _
      rw [coeff_C_mul, (polyEq2_rBasis_coeffs m j.val j.isLt).1 n hn, mul_zero]
    · intro j _
      rw [coeff_C_mul, (polyEq2_qBasis_coeffs m j.val j.isLt).1 n hn, mul_zero]
  have hP1_top : (polyEq1 m (Qof a) (Rof b)).coeff (2 * m - 1) =
      -4 * a ⟨m - 1, by omega⟩ + 4 * b ⟨m - 1, by omega⟩ := by
    rw [polyEq1_linear, coeff_add, finset_sum_coeff', finset_sum_coeff']
    have h1 : ∑ j : Fin m, (C (a j) * polyEq1 m (qBasis j.val) 0).coeff (2 * m - 1) =
        -4 * a ⟨m - 1, by omega⟩ := by
      have hterm : ∀ j : Fin m, (C (a j) * polyEq1 m (qBasis j.val) 0).coeff (2 * m - 1) =
          if j = ⟨m - 1, by omega⟩ then -4 * a j else 0 := by
        intro j
        rw [coeff_C_mul, (polyEq1_qBasis_coeffs m j.val j.isLt).2]
        by_cases hj : j.val + 1 = m
        · have heq : j = ⟨m - 1, by omega⟩ := Fin.ext (show j.val = m - 1 by omega)
          simp only [hj, ↓reduceIte]
          rw [heq]; simp only [↓reduceIte]; ring
        · have hne : j ≠ ⟨m - 1, by omega⟩ := fun h ↦
            hj (by have hval := congr_arg Fin.val h; dsimp only at hval; omega)
          simp only [hj, hne, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq']
      simp
    have h2 : ∑ j : Fin m, (C (b j) * polyEq1 m 0 (rBasis j.val)).coeff (2 * m - 1) =
        4 * b ⟨m - 1, by omega⟩ := by
      have hterm : ∀ j : Fin m, (C (b j) * polyEq1 m 0 (rBasis j.val)).coeff (2 * m - 1) =
          if j = ⟨m - 1, by omega⟩ then 4 * b j else 0 := by
        intro j
        rw [coeff_C_mul, (polyEq1_rBasis_coeffs m j.val j.isLt).2]
        by_cases hj : j.val + 1 = m
        · have heq : j = ⟨m - 1, by omega⟩ := Fin.ext (show j.val = m - 1 by omega)
          simp only [hj, ↓reduceIte]
          rw [heq]; simp only [↓reduceIte]; ring
        · have hne : j ≠ ⟨m - 1, by omega⟩ := fun h ↦
            hj (by have hval := congr_arg Fin.val h; dsimp only at hval; omega)
          simp only [hj, hne, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq']
      simp
    rw [h1, h2]
  have hP2_top : (polyEq2 m (Qof a) (Rof b)).coeff (2 * m - 1) =
      4 * a ⟨m - 1, by omega⟩ - 4 * b ⟨m - 1, by omega⟩ := by
    rw [polyEq2_linear, coeff_add, finset_sum_coeff', finset_sum_coeff']
    have h1 : ∑ j : Fin m, (C (a j) * polyEq2 m (qBasis j.val) 0).coeff (2 * m - 1) =
        4 * a ⟨m - 1, by omega⟩ := by
      have hterm : ∀ j : Fin m, (C (a j) * polyEq2 m (qBasis j.val) 0).coeff (2 * m - 1) =
          if j = ⟨m - 1, by omega⟩ then 4 * a j else 0 := by
        intro j
        rw [coeff_C_mul, (polyEq2_qBasis_coeffs m j.val j.isLt).2]
        by_cases hj : j.val + 1 = m
        · have heq : j = ⟨m - 1, by omega⟩ := Fin.ext (show j.val = m - 1 by omega)
          simp only [hj, ↓reduceIte]
          rw [heq]; simp only [↓reduceIte]; ring
        · have hne : j ≠ ⟨m - 1, by omega⟩ := fun h ↦
            hj (by have hval := congr_arg Fin.val h; dsimp only at hval; omega)
          simp only [hj, hne, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq']
      simp
    have h2 : ∑ j : Fin m, (C (b j) * polyEq2 m 0 (rBasis j.val)).coeff (2 * m - 1) =
        -4 * b ⟨m - 1, by omega⟩ := by
      have hterm : ∀ j : Fin m, (C (b j) * polyEq2 m 0 (rBasis j.val)).coeff (2 * m - 1) =
          if j = ⟨m - 1, by omega⟩ then -4 * b j else 0 := by
        intro j
        rw [coeff_C_mul, (polyEq2_rBasis_coeffs m j.val j.isLt).2]
        by_cases hj : j.val + 1 = m
        · have heq : j = ⟨m - 1, by omega⟩ := Fin.ext (show j.val = m - 1 by omega)
          simp only [hj, ↓reduceIte]
          rw [heq]; simp only [↓reduceIte]; ring
        · have hne : j ≠ ⟨m - 1, by omega⟩ := fun h ↦
            hj (by have hval := congr_arg Fin.val h; dsimp only at hval; omega)
          simp only [hj, hne, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq']
      simp
    rw [h1, h2]
    ring
  have hS1_shift := coeff_shift_of_deg_le (-(1 / 4 : ℚ)) hP1_hi
  have hS2_shift := coeff_shift_of_deg_le (-(3 / 4 : ℚ)) hP2_hi
  have hQ_sym : (Qof a).comp (-X + C (1 / 2 : ℚ)) = Qof a := by
    simp only [Qof, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, qBasis_symm]
  have hR_sym : (Rof b).comp (-X - C (1 / 2 : ℚ)) = Rof b := by
    simp only [Rof, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, rBasis_symm]
  have hS1_odd : (S1 (a, b)).comp (-X) = -S1 (a, b) := by
    dsimp only [S1]
    rw [Polynomial.comp_assoc]
    have hlin : (X + C (-(1 / 4 : ℚ))).comp (-X) =
        (-X - C (1 / 2 : ℚ)).comp (X + C (-(1 / 4 : ℚ))) := by
      refine poly_funext fun x ↦ ?_
      simp only [eval_comp, eval_add, eval_sub, eval_neg, eval_X, eval_C]
      ring
    rw [hlin, ← Polynomial.comp_assoc, polyEq1_antisymm m hQ_sym hR_sym, Polynomial.neg_comp]
  have hS2_odd : (S2 (a, b)).comp (-X) = -S2 (a, b) := by
    dsimp only [S2]
    rw [Polynomial.comp_assoc]
    have hlin : (X + C (-(3 / 4 : ℚ))).comp (-X) =
        (-X - C (3 / 2 : ℚ)).comp (X + C (-(3 / 4 : ℚ))) := by
      refine poly_funext fun x ↦ ?_
      simp only [eval_comp, eval_add, eval_sub, eval_neg, eval_X, eval_C]
      ring
    rw [hlin, ← Polynomial.comp_assoc, polyEq2_antisymm m hQ_sym hR_sym, Polynomial.neg_comp]
  have hT1 : ∀ j : Fin m, (S1 (a, b)).coeff (2 * j.val + 1) = 0 := fun j ↦ by
    have := congr_arg (fun p ↦ p.1 j) hTab
    exact this
  have hT2_lo : ∀ j : Fin (m - 1), (S2 (a, b)).coeff (2 * j.val + 1) = 0 := fun j ↦ by
    have := congr_arg (fun p ↦ p.2 j) hTab
    exact this
  have hS1_zero : S1 (a, b) = 0 :=
    odd_poly_eq_zero_of_odd_coeffs hS1_odd (fun n hn ↦ hS1_shift.1 n (by omega)) hT1
  have hS2_top_zero : (S2 (a, b)).coeff (2 * m - 1) = 0 := by
    have h1 : (S1 (a, b)).coeff (2 * m - 1) = 0 := by rw [hS1_zero, coeff_zero]
    rw [hS1_shift.2, hP1_top] at h1
    rw [hS2_shift.2, hP2_top]
    linarith
  have hT2 : ∀ j : Fin m, (S2 (a, b)).coeff (2 * j.val + 1) = 0 := by
    intro j
    by_cases hlt : j.val < m - 1
    · exact hT2_lo ⟨j.val, hlt⟩
    · have heq : 2 * j.val + 1 = 2 * m - 1 := by omega
      rw [heq]
      exact hS2_top_zero
  have hS2_zero : S2 (a, b) = 0 :=
    odd_poly_eq_zero_of_odd_coeffs hS2_odd (fun n hn ↦ hS2_shift.1 n (by omega)) hT2
  have hP1_zero : polyEq1 m (Qof a) (Rof b) = 0 := by
    have h := congr_arg (fun p : ℚ[X] ↦ p.comp (X + C (1 / 4 : ℚ))) hS1_zero
    dsimp only [S1] at h
    rw [Polynomial.comp_assoc, Polynomial.zero_comp] at h
    have hid : (X + C (-(1 / 4 : ℚ))).comp (X + C (1 / 4 : ℚ)) = X := by
      refine poly_funext fun x ↦ ?_
      simp only [eval_comp, eval_add, eval_X, eval_C]
      ring
    rw [hid, Polynomial.comp_X] at h
    exact h
  have hP2_zero : polyEq2 m (Qof a) (Rof b) = 0 := by
    have h := congr_arg (fun p : ℚ[X] ↦ p.comp (X + C (3 / 4 : ℚ))) hS2_zero
    dsimp only [S2] at h
    rw [Polynomial.comp_assoc, Polynomial.zero_comp] at h
    have hid : (X + C (-(3 / 4 : ℚ))).comp (X + C (3 / 4 : ℚ)) = X := by
      refine poly_funext fun x ↦ ?_
      simp only [eval_comp, eval_add, eval_X, eval_C]
      ring
    rw [hid, Polynomial.comp_X] at h
    exact h
  have hQ_deg : (Qof a).natDegree ≤ 2 * (m - 1) := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    calc (C (a j) * qBasis j.val).natDegree ≤ (qBasis j.val).natDegree := natDegree_C_mul_le _ _
      _ ≤ 2 * j.val := by
        by_contra hlt; push Not at hlt
        exact (leadingCoeff_ne_zero.mpr (by
            intro h0; unfold qBasis at hlt; rw [h0, natDegree_zero] at hlt; omega))
          ((quad_pow_coeffs (-(1 / 2 : ℚ)) 0 j.val).1 _ hlt)
      _ ≤ 2 * (m - 1) := by omega
  have hR_deg : (Rof b).natDegree ≤ 2 * (m - 1) := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    calc (C (b j) * rBasis j.val).natDegree ≤ (rBasis j.val).natDegree := natDegree_C_mul_le _ _
      _ ≤ 2 * j.val := by
        by_contra hlt; push Not at hlt
        exact (leadingCoeff_ne_zero.mpr (by
            intro h0; unfold rBasis at hlt; rw [h0, natDegree_zero] at hlt; omega))
          ((quad_pow_coeffs (1 / 2 : ℚ) 0 j.val).1 _ hlt)
      _ ≤ 2 * (m - 1) := by omega
  have hQR_ne : Qof a ≠ 0 ∨ Rof b ≠ 0 := by
    have hlin : ∀ (c d : ℚ) (f : Fin m → ℚ),
        (∑ j : Fin m, C (f j) * (X ^ 2 + C c * X + C d) ^ j.val) = 0 → f = 0 := by
      intro c d f hsum
      by_contra hne
      have hne' : (Finset.univ.filter fun j : Fin m ↦ f j ≠ 0).Nonempty := by
        rw [Finset.filter_nonempty_iff]
        by_contra hall
        push Not at hall
        exact hne (funext fun j ↦ hall j (Finset.mem_univ j))
      set jmax := (Finset.univ.filter fun j : Fin m ↦ f j ≠ 0).max' hne'
      have hjmax_ne : f jmax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hne')).2
      have hcoeff :
          (∑ j : Fin m, C (f j) * (X ^ 2 + C c * X + C d) ^ j.val).coeff (2 * jmax.val) = 0 := by
        rw [hsum, coeff_zero]
      rw [finset_sum_coeff'] at hcoeff
      have hterm : ∀ j : Fin m,
          (C (f j) * (X ^ 2 + C c * X + C d) ^ j.val).coeff (2 * jmax.val) =
            if j = jmax then f jmax else 0 := by
        intro j
        rw [coeff_C_mul]
        by_cases hj : j = jmax
        · subst hj
          simp only [↓reduceIte, (quad_pow_coeffs c d jmax.val).2.1, mul_one]
        · simp only [hj, ↓reduceIte]
          by_cases hfj : f j = 0
          · rw [hfj, zero_mul]
          · have hle : j ≤ jmax :=
              Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfj⟩)
            have hlt : j.val < jmax.val := lt_of_le_of_ne hle (fun h ↦ hj (Fin.ext h))
            rw [(quad_pow_coeffs c d j.val).1 (2 * jmax.val) (by omega), mul_zero]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq'] at hcoeff
      simp only [Finset.mem_univ, ↓reduceIte] at hcoeff
      exact hjmax_ne hcoeff
    by_contra hboth
    push Not at hboth
    exact hab_ne (Prod.ext (hlin (-(1 / 2 : ℚ)) 0 a hboth.1) (hlin (1 / 2 : ℚ) 0 b hboth.2))
  have hQ1_ne : (Qof a).eval 1 ≠ 0 := by
    intro hQ1
    have he1 : ∀ x : ℚ,
        (2 * x + 1) * (2 * x - ((2 * m : ℚ) - 1)) * (Qof a).eval (x + 1) +
        (4 * x + 1) * (Rof b).eval x =
        4 * x * (x + (m : ℚ)) * (Qof a).eval x := by
      intro x
      have h := congr_arg (eval x) hP1_zero
      unfold polyEq1 at h
      simp only [eval_sub, eval_add, eval_mul, eval_comp, eval_X, eval_C, eval_one,
        eval_ofNat, eval_zero] at h
      linarith
    have he2 : ∀ x : ℚ,
        4 * ((x + 1) ^ 2 - (m : ℚ) * (x + 1) + (m : ℚ) ^ 2) * (Rof b).eval (x + 1) +
        (4 * x + 3) * (Qof a).eval (x + 1) =
        ((2 * x + 1) ^ 2 + 2 * (m : ℚ) * (2 * x + 1) + 4 * (m : ℚ) ^ 2) * (Rof b).eval x := by
      intro x
      have h := congr_arg (eval x) hP2_zero
      unfold polyEq2 at h
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_comp, eval_X, eval_C, eval_one,
        eval_ofNat, eval_zero] at h
      linarith
    have hR0 : (Rof b).eval 0 = 0 := by
      have h := he1 0
      rw [zero_add, hQ1] at h
      linarith
    have hR1 : (Rof b).eval 1 = 0 := by
      have h := he2 0
      rw [zero_add, hQ1, hR0] at h
      have hpos : (0 : ℚ) < (1 : ℚ) ^ 2 - (m : ℚ) * 1 + (m : ℚ) ^ 2 := by
        have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
        nlinarith
      nlinarith
    have hvan : ∀ n : ℕ, (Qof a).eval ((n + 1 : ℕ) : ℚ) = 0 ∧
        (Rof b).eval ((n + 1 : ℕ) : ℚ) = 0 := by
      intro n
      induction n with
      | zero => simpa using And.intro hQ1 hR1
      | succ n ih =>
        have h1 := he1 ((n + 1 : ℕ) : ℚ)
        rw [ih.1, ih.2] at h1
        have hcast : ((n + 1 : ℕ) : ℚ) + 1 = ((n + 2 : ℕ) : ℚ) := by push_cast; ring
        rw [hcast] at h1
        have hne1 : (2 * ((n + 1 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
        have hne2 : (2 * ((n + 1 : ℕ) : ℚ) - ((2 * m : ℚ) - 1)) ≠ 0 := by
          intro hzero
          have hint : (2 * ((n + 1 : ℤ) - (m : ℤ)) + 1 : ℚ) = 0 := by
            push_cast at hzero ⊢; linarith
          have hint' : (2 * ((n + 1 : ℤ) - (m : ℤ)) + 1 : ℤ) = 0 := by exact_mod_cast hint
          omega
        have hQn : (Qof a).eval ((n + 2 : ℕ) : ℚ) = 0 := by
          have hprod : (2 * ((n + 1 : ℕ) : ℚ) + 1) *
              (2 * ((n + 1 : ℕ) : ℚ) - ((2 * m : ℚ) - 1)) *
              (Qof a).eval ((n + 2 : ℕ) : ℚ) = 0 := by linarith
          rcases mul_eq_zero.mp hprod with hpair | hq
          · rcases mul_eq_zero.mp hpair with h1' | h2'
            · exact (hne1 h1').elim
            · exact (hne2 h2').elim
          · exact hq
        have h2 := he2 ((n + 1 : ℕ) : ℚ)
        rw [ih.2, hcast, hQn] at h2
        have hpos : (0 : ℚ) < ((n + 2 : ℕ) : ℚ) ^ 2 - (m : ℚ) * ((n + 2 : ℕ) : ℚ) +
            (m : ℚ) ^ 2 := by
          have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
          nlinarith [sq_nonneg (((n + 2 : ℕ) : ℚ) - (m : ℚ) / 2)]
        have hRn : (Rof b).eval ((n + 2 : ℕ) : ℚ) = 0 := by nlinarith
        exact ⟨hQn, hRn⟩
    have hQ0 : Qof a = 0 := by
      by_contra hne
      have hcard : ((Finset.range ((Qof a).natDegree + 1)).image
          (fun n : ℕ ↦ ((n + 1 : ℕ) : ℚ))).card ≤ (Qof a).roots.toFinset.card := by
        refine Finset.card_le_card fun x hx ↦ ?_
        rw [Finset.mem_image] at hx
        obtain ⟨n, _, rfl⟩ := hx
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
        exact (hvan n).1
      have hcard_im : ((Finset.range ((Qof a).natDegree + 1)).image
          (fun n : ℕ ↦ ((n + 1 : ℕ) : ℚ))).card = (Qof a).natDegree + 1 := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_range _
        · intro i j hij
          dsimp only at hij
          have : (i + 1 : ℕ) = j + 1 := by exact_mod_cast hij
          omega
      have hle : (Qof a).roots.toFinset.card ≤ (Qof a).natDegree :=
        (Multiset.toFinset_card_le _).trans (card_roots' _)
      omega
    have hR0' : Rof b = 0 := by
      by_contra hne
      have hcard : ((Finset.range ((Rof b).natDegree + 1)).image
          (fun n : ℕ ↦ ((n + 1 : ℕ) : ℚ))).card ≤ (Rof b).roots.toFinset.card := by
        refine Finset.card_le_card fun x hx ↦ ?_
        rw [Finset.mem_image] at hx
        obtain ⟨n, _, rfl⟩ := hx
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
        exact (hvan n).2
      have hcard_im : ((Finset.range ((Rof b).natDegree + 1)).image
          (fun n : ℕ ↦ ((n + 1 : ℕ) : ℚ))).card = (Rof b).natDegree + 1 := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_range _
        · intro i j hij
          dsimp only at hij
          have : (i + 1 : ℕ) = j + 1 := by exact_mod_cast hij
          omega
      have hle : (Rof b).roots.toFinset.card ≤ (Rof b).natDegree :=
        (Multiset.toFinset_card_le _).trans (card_roots' _)
      omega
    exact hQR_ne.elim (fun h ↦ h hQ0) (fun h ↦ h hR0')
  exact ⟨Qof a, Rof b, hQ1_ne, hQ_deg, hR_deg, hP1_zero, hP2_zero⟩

private lemma poly_eval_rat_bound (p : ℚ[X]) {d : ℕ} (hd : p.natDegree ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 1 ≤ r → |(Rat.cast (p.eval (r : ℚ)) : ℝ)| ≤ C * (r : ℝ) ^ d := by
  refine ⟨∑ i ∈ Finset.range (d + 1), |(p.coeff i : ℝ)|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun r hr ↦ ?_⟩
  have hval : (Rat.cast (p.eval (r : ℚ)) : ℝ) =
      ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℝ) * (r : ℝ) ^ i := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
    push_cast
    rfl
  rw [hval, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [Finset.mem_range] at hi
  have hrr : |(r : ℝ)| = (r : ℝ) := abs_of_nonneg (Nat.cast_nonneg r)
  rw [abs_mul, abs_pow, hrr]
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega)) (abs_nonneg _)

private lemma cubicPartialProd_le_exp (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    cubicPartialProd n t ≤ Real.exp (2 * t) := by
  have hsum : ∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3 ≤ 2 := by
    rcases n with _ | n
    · norm_num
    · rw [Finset.sum_range_succ']
      have htail : ∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 + 1 : ℕ) : ℝ) ^ 3 ≤
          ∑ j ∈ Finset.range n,
            ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) - (1 : ℝ) / ((j + 2 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hj2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
        have hdiff : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) - (1 : ℝ) / ((j + 2 : ℕ) : ℝ) =
            1 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) := by
          field_simp
          push_cast
          ring
        rw [hdiff]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hle : ((j + 1 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : j + 1 ≤ j + 2)
        have h1 : (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 2)
        nlinarith [sq_nonneg ((j + 2 : ℕ) : ℝ)]
      have htele : ∀ k : ℕ, ∑ j ∈ Finset.range k,
          ((1 : ℝ) / ((j + 1 : ℕ) : ℝ) - (1 : ℝ) / ((j + 2 : ℕ) : ℝ)) =
          1 - 1 / ((k + 1 : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => norm_num
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          ring
      have hpos : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      calc (∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 + 1 : ℕ) : ℝ) ^ 3) +
              (1 : ℝ) / ((0 + 1 : ℕ) : ℝ) ^ 3
          ≤ (1 - 1 / ((n + 1 : ℕ) : ℝ)) + 1 := by linarith [htail, htele n]
        _ ≤ 2 := by linarith
  calc cubicPartialProd n t
      = ∏ j ∈ Finset.range n, (1 + t / ((j + 1 : ℕ) : ℝ) ^ 3) := cubicPartialProd_def n t
    _ ≤ ∏ j ∈ Finset.range n, Real.exp (t / ((j + 1 : ℕ) : ℝ) ^ 3) := by
        gcongr with j _
        linarith [Real.add_one_le_exp (t / ((j + 1 : ℕ) : ℝ) ^ 3)]
    _ = Real.exp (∑ j ∈ Finset.range n, t / ((j + 1 : ℕ) : ℝ) ^ 3) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (t * ∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 3) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr (by nlinarith)

private noncomputable def negCubeDenom (m r : ℕ) : ℝ :=
  ∏ j ∈ Finset.range m, (((r + j : ℕ) : ℝ) * (2 * (r : ℝ) - 1 - 2 * (j : ℝ)))

private lemma negCubeDenom_ne_zero (m r : ℕ) (hr : 1 ≤ r) : negCubeDenom m r ≠ 0 := by
  unfold negCubeDenom
  rw [Finset.prod_ne_zero_iff]
  intro j _
  refine mul_ne_zero (by positivity) ?_
  intro hzero
  have hint : ((2 * ((r : ℤ) - (j : ℤ)) - 1 : ℤ) : ℝ) = 0 := by
    push_cast
    linarith
  have hint' : (2 * ((r : ℤ) - (j : ℤ)) - 1 : ℤ) = 0 := by exact_mod_cast hint
  omega

private lemma negCubeDenom_step {m r : ℕ} (hm : 1 ≤ m) :
    (r : ℝ) * (2 * (r : ℝ) - 2 * (m : ℝ) + 1) * negCubeDenom m (r + 1) =
      ((r + m : ℕ) : ℝ) * (2 * (r : ℝ) + 1) * negCubeDenom m r := by
  unfold negCubeDenom
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have h1 : (r : ℝ) * (∏ j ∈ Finset.range m, ((r + 1 + j : ℕ) : ℝ)) =
      ((r + m : ℕ) : ℝ) * (∏ j ∈ Finset.range m, ((r + j : ℕ) : ℝ)) := by
    have hshift :
        (r : ℝ) * (∏ j ∈ Finset.range m, ((r + 1 + j : ℕ) : ℝ)) =
          ∏ j ∈ Finset.range (m + 1), ((r + j : ℕ) : ℝ) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.add_zero]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1
      omega
    rw [hshift, Finset.prod_range_succ, mul_comm]
  have h2 : (2 * (r : ℝ) - 2 * (m : ℝ) + 1) *
      (∏ j ∈ Finset.range m, (2 * ((r + 1 : ℕ) : ℝ) - 1 - 2 * (j : ℝ))) =
      (2 * (r : ℝ) + 1) *
      (∏ j ∈ Finset.range m, (2 * (r : ℝ) - 1 - 2 * (j : ℝ))) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
    rw [Finset.prod_range_succ', Finset.prod_range_succ]
    have hfac1 : (2 * ((r + 1 : ℕ) : ℝ) - 1 - 2 * ((0 : ℕ) : ℝ)) = 2 * (r : ℝ) + 1 := by
      push_cast; ring
    have hfac2 : (2 * (r : ℝ) - 1 - 2 * (k : ℝ)) = 2 * (r : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) + 1 := by
      push_cast; ring
    have hmid :
        ∏ j ∈ Finset.range k, (2 * ((r + 1 : ℕ) : ℝ) - 1 - 2 * ((j + 1 : ℕ) : ℝ)) =
        ∏ j ∈ Finset.range k, (2 * (r : ℝ) - 1 - 2 * (j : ℝ)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast; ring
    rw [hfac1, hfac2, hmid]
    ring
  calc (r : ℝ) * (2 * (r : ℝ) - 2 * (m : ℝ) + 1) *
          ((∏ j ∈ Finset.range m, ((r + 1 + j : ℕ) : ℝ)) *
            (∏ j ∈ Finset.range m, (2 * ((r + 1 : ℕ) : ℝ) - 1 - 2 * (j : ℝ))))
      = ((r : ℝ) * (∏ j ∈ Finset.range m, ((r + 1 + j : ℕ) : ℝ))) *
          ((2 * (r : ℝ) - 2 * (m : ℝ) + 1) *
            (∏ j ∈ Finset.range m, (2 * ((r + 1 : ℕ) : ℝ) - 1 - 2 * (j : ℝ)))) := by ring
    _ = (((r + m : ℕ) : ℝ) * (∏ j ∈ Finset.range m, ((r + j : ℕ) : ℝ))) *
          ((2 * (r : ℝ) + 1) *
            (∏ j ∈ Finset.range m, (2 * (r : ℝ) - 1 - 2 * (j : ℝ)))) := by rw [h1, h2]
    _ = ((r + m : ℕ) : ℝ) * (2 * (r : ℝ) + 1) *
          ((∏ j ∈ Finset.range m, ((r + j : ℕ) : ℝ)) *
            (∏ j ∈ Finset.range m, (2 * (r : ℝ) - 1 - 2 * (j : ℝ)))) := by ring

private lemma polyEq1_eval_real {m : ℕ} {Q R : ℚ[X]} (hP1 : polyEq1 m Q R = 0) (x : ℚ) :
    (2 * (x : ℝ) + 1) * (2 * (x : ℝ) - 2 * (m : ℝ) + 1) * (Rat.cast (Q.eval (x + 1)) : ℝ) +
    (4 * (x : ℝ) + 1) * (Rat.cast (R.eval x) : ℝ) =
    4 * (x : ℝ) * ((x : ℝ) + (m : ℝ)) * (Rat.cast (Q.eval x) : ℝ) := by
  have h := congr_arg (eval x) hP1
  unfold polyEq1 at h
  simp only [eval_sub, eval_add, eval_mul, eval_comp, eval_X, eval_C, eval_one,
    eval_ofNat, eval_zero] at h
  have h' : (2 * x + 1) * (2 * x - ((2 * m : ℚ) - 1)) * Q.eval (x + 1) +
      (4 * x + 1) * R.eval x = 4 * x * (x + (m : ℚ)) * Q.eval x := by linarith
  have hcast : (((2 * x + 1) * (2 * x - ((2 * m : ℚ) - 1)) * Q.eval (x + 1) +
      (4 * x + 1) * R.eval x : ℚ) : ℝ) =
      ((4 * x * (x + (m : ℚ)) * Q.eval x : ℚ) : ℝ) := by exact_mod_cast h'
  push_cast at hcast
  linarith

private lemma polyEq2_eval_real {m : ℕ} {Q R : ℚ[X]} (hP2 : polyEq2 m Q R = 0) (x : ℚ) :
    4 * (((x : ℝ) + 1) ^ 2 - (m : ℝ) * ((x : ℝ) + 1) + (m : ℝ) ^ 2) *
      (Rat.cast (R.eval (x + 1)) : ℝ) +
    (4 * (x : ℝ) + 3) * (Rat.cast (Q.eval (x + 1)) : ℝ) =
    ((2 * (x : ℝ) + 1) ^ 2 + 2 * (m : ℝ) * (2 * (x : ℝ) + 1) + 4 * (m : ℝ) ^ 2) *
      (Rat.cast (R.eval x) : ℝ) := by
  have h := congr_arg (eval x) hP2
  unfold polyEq2 at h
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_comp, eval_X, eval_C, eval_one,
    eval_ofNat, eval_zero] at h
  have h' : 4 * ((x + 1) ^ 2 - (m : ℚ) * (x + 1) + (m : ℚ) ^ 2) * R.eval (x + 1) +
      (4 * x + 3) * Q.eval (x + 1) =
      ((2 * x + 1) ^ 2 + 2 * (m : ℚ) * (2 * x + 1) + 4 * (m : ℚ) ^ 2) * R.eval x := by
    linarith
  have hcast : ((4 * ((x + 1) ^ 2 - (m : ℚ) * (x + 1) + (m : ℚ) ^ 2) * R.eval (x + 1) +
      (4 * x + 3) * Q.eval (x + 1) : ℚ) : ℝ) =
      (((2 * x + 1) ^ 2 + 2 * (m : ℚ) * (2 * x + 1) + 4 * (m : ℚ) ^ 2) * R.eval x : ℚ) := by
    exact_mod_cast h'
  push_cast at hcast
  linarith

private lemma altOneTwoPolyReal_neg_cube_closed_form {m : ℕ} (hm : 1 ≤ m) {Q R : ℚ[X]}
    (hQ1_ne : Q.eval 1 ≠ 0) (hP1 : polyEq1 m Q R = 0) (hP2 : polyEq2 m Q R = 0) :
    let c0 : ℝ := negCubeDenom m 1 / (Rat.cast (Q.eval 1) : ℝ)
    ∀ n : ℕ,
      altOneTwoPolyReal (2 * (n + 1) - 1) (-((m : ℝ) ^ 3)) =
        c0 * (cubicPartialProd n ((m : ℝ) ^ 3) / negCubeDenom m (n + 1)) *
          (Rat.cast (Q.eval ((n + 1 : ℕ) : ℚ)) : ℝ) ∧
      altOneTwoPolyReal (2 * (n + 1)) (-((m : ℝ) ^ 3)) =
        -c0 * (cubicPartialProd n ((m : ℝ) ^ 3) / negCubeDenom m (n + 1)) *
          ((((n + 1 : ℕ) : ℝ) ^ 2 - (m : ℝ) * ((n + 1 : ℕ) : ℝ) + (m : ℝ) ^ 2) /
            ((n + 1 : ℕ) : ℝ) ^ 2) *
          (Rat.cast (R.eval ((n + 1 : ℕ) : ℚ)) : ℝ) := by
  intro c0 n
  have hQ1_real : (Rat.cast (Q.eval 1) : ℝ) ≠ 0 := by exact_mod_cast hQ1_ne
  induction n with
  | zero =>
    have hD1 : negCubeDenom m 1 ≠ 0 := negCubeDenom_ne_zero m 1 le_rfl
    have hP0 : cubicPartialProd 0 ((m : ℝ) ^ 3) = 1 := cubicPartialProd_zero _
    have hR0 : (Rat.cast (R.eval 0) : ℝ) = (2 * (m : ℝ) - 1) * (Rat.cast (Q.eval 1) : ℝ) := by
      have h := polyEq1_eval_real hP1 0
      simp only [Rat.cast_zero, zero_add] at h
      linarith
    have hR1 : ((1 : ℝ) ^ 2 - (m : ℝ) * 1 + (m : ℝ) ^ 2) * (Rat.cast (R.eval 1) : ℝ) =
        (2 * (m : ℝ) ^ 3 - 1) * (Rat.cast (Q.eval 1) : ℝ) := by
      have h := polyEq2_eval_real hP2 0
      simp only [Rat.cast_zero, zero_add] at h
      rw [hR0] at h
      nlinarith
    refine ⟨?_, ?_⟩
    · rw [show 2 * (0 + 1) - 1 = 1 by omega, altOneTwoPolyReal_one, hP0]
      simp only [Nat.zero_add, Nat.cast_one]
      dsimp only [c0]
      field_simp [hD1, hQ1_real]
    · rw [show 2 * (0 + 1) = 2 by omega, altOneTwoPolyReal_two, hP0]
      simp only [Nat.zero_add, Nat.cast_one]
      dsimp only [c0]
      field_simp [hD1, hQ1_real]
      linear_combination hR1
  | succ n ih =>
    set r : ℕ := n + 1
    have hr : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le n)
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    have hDr : negCubeDenom m r ≠ 0 := negCubeDenom_ne_zero m r hr
    have hDr1 : negCubeDenom m (r + 1) ≠ 0 := negCubeDenom_ne_zero m (r + 1) (by omega)
    have hodd_ne : 2 * (r : ℝ) - 2 * (m : ℝ) + 1 ≠ 0 := by
      intro hz
      have hint : ((2 * ((r : ℤ) - (m : ℤ)) + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
      have hint' : (2 * ((r : ℤ) - (m : ℤ)) + 1 : ℤ) = 0 := by exact_mod_cast hint
      omega
    have hP_step : cubicPartialProd r ((m : ℝ) ^ 3) =
      cubicPartialProd n ((m : ℝ) ^ 3) *
        (((r : ℝ) + (m : ℝ)) * ((r : ℝ) ^ 2 - (m : ℝ) * (r : ℝ) + (m : ℝ) ^ 2) /
          (r : ℝ) ^ 3) := by
      rw [show r = n + 1 from rfl, cubicPartialProd_succ]
      field_simp [hr_ne]
      ring
    have hD_step : (r : ℝ) * (2 * (r : ℝ) - 2 * (m : ℝ) + 1) * negCubeDenom m (r + 1) =
        ((r : ℝ) + (m : ℝ)) * (2 * (r : ℝ) + 1) * negCubeDenom m r := by
      have h := negCubeDenom_step (r := r) hm
      push_cast at h ⊢
      exact h
    have h2r1_ne : 2 * (r : ℝ) + 1 ≠ 0 := by positivity
    have hPD : cubicPartialProd r ((m : ℝ) ^ 3) / negCubeDenom m (r + 1) =
        (cubicPartialProd n ((m : ℝ) ^ 3) / negCubeDenom m r) *
          (((r : ℝ) ^ 2 - (m : ℝ) * (r : ℝ) + (m : ℝ) ^ 2) * (2 * (r : ℝ) - 2 * (m : ℝ) + 1) /
            ((r : ℝ) ^ 2 * (2 * (r : ℝ) + 1))) := by
      rw [hP_step]
      field_simp [hr_ne, hDr, hDr1, h2r1_ne]
      linear_combination
        -(cubicPartialProd n ((m : ℝ) ^ 3) * ((r : ℝ) ^ 2 - (m : ℝ) * (r : ℝ) + (m : ℝ) ^ 2)) *
          hD_step
    have hA_next : altOneTwoPolyReal (2 * (r + 1) - 1) (-((m : ℝ) ^ 3)) =
        c0 * (cubicPartialProd r ((m : ℝ) ^ 3) / negCubeDenom m (r + 1)) *
          (Rat.cast (Q.eval ((r + 1 : ℕ) : ℚ)) : ℝ) := by
      have hrec := altOneTwoPolyReal_recurrence (2 * r - 1) (-((m : ℝ) ^ 3))
      have hcast1 : ((2 * r - 1 + 1 : ℕ) : ℝ) = 2 * (r : ℝ) := by
        rw [show 2 * r - 1 + 1 = 2 * r by omega]; push_cast; ring
      have hcast2 : ((2 * r - 1 + 2 : ℕ) : ℝ) = 2 * (r : ℝ) + 1 := by
        rw [show 2 * r - 1 + 2 = 2 * r + 1 by omega]; push_cast; ring
      have hcast3 : (2 * ((2 * r - 1 : ℕ) : ℝ) + 3) = 4 * (r : ℝ) + 1 := by
        rw [Nat.cast_sub (show 1 ≤ 2 * r by omega)]; push_cast; ring
      have hpow : (-1 : ℝ) ^ (2 * r - 1) = -1 := by
        rw [show 2 * r - 1 = 2 * n + 1 by omega, pow_succ, pow_mul]; norm_num
      rw [hcast1, hcast2, hcast3, hpow,
        show 2 * r - 1 + 2 = 2 * (r + 1) - 1 by omega,
        show 2 * r - 1 + 1 = 2 * r by omega, ih.1, ih.2] at hrec
      have hne_lhs : 2 * (r : ℝ) * (2 * (r : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      have h1 := polyEq1_eval_real hP1 (r : ℚ)
      simp only [Rat.cast_natCast] at h1
      have hcastQ : ((r + 1 : ℕ) : ℚ) = (r : ℚ) + 1 := by push_cast; ring
      have heq_alg :
          2 * (r : ℝ) * (2 * (r : ℝ) + 1) ^ 2 *
            (c0 * (cubicPartialProd r ((m : ℝ) ^ 3) / negCubeDenom m (r + 1)) *
              (Rat.cast (Q.eval ((r + 1 : ℕ) : ℚ)) : ℝ)) =
          2 * (r : ℝ) * (4 * (r : ℝ) + 1) *
            (-c0 * (cubicPartialProd n ((m : ℝ) ^ 3) / negCubeDenom m r) *
              (((r : ℝ) ^ 2 - (m : ℝ) * (r : ℝ) + (m : ℝ) ^ 2) / (r : ℝ) ^ 2) *
              (Rat.cast (R.eval (r : ℚ)) : ℝ)) +
          ((2 * (r : ℝ)) ^ 3 + -1 * (8 * -((m : ℝ) ^ 3))) *
            (c0 * (cubicPartialProd n ((m : ℝ) ^ 3) / negCubeDenom m r) *
              (Rat.cast (Q.eval (r : ℚ)) : ℝ)) := by
        rw [hPD, hcastQ]
        have hstep1 :
            2 * (r : ℝ) * (2 * (r : ℝ) + 1) ^ 2 *
              (c0 * ((cubicPartialProd n ((m : ℝ) ^ 3) / negCubeDenom m r) *
                (((r : ℝ) ^ 2 - (m : ℝ) * (r : ℝ) + (m : ℝ) ^ 2) *
                  (2 * (r : ℝ) - 2 * (m : ℝ) + 1) / ((r : ℝ) ^ 2 * (2 * (r : ℝ) + 1)))) *
                (Rat.cast (Q.eval ((r : ℚ) + 1)) : ℝ)) =
            (2 * c0 * (cubicPartialProd n ((m : ℝ) ^ 3) / negCubeDenom m r) *
              ((r : ℝ) ^ 2 - (m : ℝ) * (r : ℝ) + (m : ℝ) ^ 2) / (r : ℝ)) *
              ((2 * (r : ℝ) + 1) * (2 * (r : ℝ) - 2 * (m : ℝ) + 1) *
                (Rat.cast (Q.eval ((r : ℚ) + 1)) : ℝ)) := by
          field_simp [hr_ne, h2r1_ne]
        rw [hstep1]
        have h1' : (2 * (r : ℝ) + 1) * (2 * (r : ℝ) - 2 * (m : ℝ) + 1) *
              (Rat.cast (Q.eval ((r : ℚ) + 1)) : ℝ) =
            4 * (r : ℝ) * ((r : ℝ) + (m : ℝ)) * (Rat.cast (Q.eval (r : ℚ)) : ℝ) -
              (4 * (r : ℝ) + 1) * (Rat.cast (R.eval (r : ℚ)) : ℝ) := by linarith
        rw [h1']
        field_simp [hr_ne]
        ring
      exact mul_left_cancel₀ hne_lhs (hrec.trans heq_alg.symm)
    have hB_next : altOneTwoPolyReal (2 * (r + 1)) (-((m : ℝ) ^ 3)) =
        -c0 * (cubicPartialProd r ((m : ℝ) ^ 3) / negCubeDenom m (r + 1)) *
          ((((r + 1 : ℕ) : ℝ) ^ 2 - (m : ℝ) * ((r + 1 : ℕ) : ℝ) + (m : ℝ) ^ 2) /
            ((r + 1 : ℕ) : ℝ) ^ 2) *
          (Rat.cast (R.eval ((r + 1 : ℕ) : ℚ)) : ℝ) := by
      have hrec := altOneTwoPolyReal_recurrence (2 * r) (-((m : ℝ) ^ 3))
      have hcast1 : ((2 * r + 1 : ℕ) : ℝ) = 2 * (r : ℝ) + 1 := by push_cast; ring
      have hcast2 : ((2 * r + 2 : ℕ) : ℝ) = 2 * ((r : ℝ) + 1) := by push_cast; ring
      have hcast3 : (2 * ((2 * r : ℕ) : ℝ) + 3) = 4 * (r : ℝ) + 3 := by push_cast; ring
      have hpow : (-1 : ℝ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
      rw [hcast1, hcast2, hcast3, hpow,
        show 2 * r + 2 = 2 * (r + 1) by omega,
        show 2 * r + 1 = 2 * (r + 1) - 1 by omega, hA_next, ih.2] at hrec
      have hne_lhs : (2 * (r : ℝ) + 1) * (2 * ((r : ℝ) + 1)) ^ 2 ≠ 0 := by positivity
      have hPr_eq : (cubicPartialProd n ((m : ℝ) ^ 3) / negCubeDenom m r) *
          (((r : ℝ) ^ 2 - (m : ℝ) * (r : ℝ) + (m : ℝ) ^ 2) / (r : ℝ) ^ 2) *
          (2 * (r : ℝ) - 2 * (m : ℝ) + 1) =
          (cubicPartialProd r ((m : ℝ) ^ 3) / negCubeDenom m (r + 1)) * (2 * (r : ℝ) + 1) := by
        rw [hPD]
        field_simp [hr_ne, h2r1_ne]
      have h2 := polyEq2_eval_real hP2 (r : ℚ)
      simp only [Rat.cast_natCast] at h2
      have hcastQ : ((r + 1 : ℕ) : ℚ) = (r : ℚ) + 1 := by push_cast; ring
      have hcast_r1 : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
      have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
      have hfac : ((2 * (r : ℝ) + 1) ^ 3 + 1 * (8 * -((m : ℝ) ^ 3))) =
          (2 * (r : ℝ) - 2 * (m : ℝ) + 1) *
            ((2 * (r : ℝ) + 1) ^ 2 + 2 * (m : ℝ) * (2 * (r : ℝ) + 1) + 4 * (m : ℝ) ^ 2) := by
        ring
      have hBr : ((2 * (r : ℝ) + 1) ^ 3 + 1 * (8 * -((m : ℝ) ^ 3))) *
          (-c0 * (cubicPartialProd n ((m : ℝ) ^ 3) / negCubeDenom m r) *
            (((r : ℝ) ^ 2 - (m : ℝ) * (r : ℝ) + (m : ℝ) ^ 2) / (r : ℝ) ^ 2) *
            (Rat.cast (R.eval (r : ℚ)) : ℝ)) =
          -c0 * (cubicPartialProd r ((m : ℝ) ^ 3) / negCubeDenom m (r + 1)) * (2 * (r : ℝ) + 1) *
            (((2 * (r : ℝ) + 1) ^ 2 + 2 * (m : ℝ) * (2 * (r : ℝ) + 1) + 4 * (m : ℝ) ^ 2) *
              (Rat.cast (R.eval (r : ℚ)) : ℝ)) := by
        rw [hfac]
        linear_combination
          -c0 * ((2 * (r : ℝ) + 1) ^ 2 + 2 * (m : ℝ) * (2 * (r : ℝ) + 1) + 4 * (m : ℝ) ^ 2) *
            (Rat.cast (R.eval (r : ℚ)) : ℝ) * hPr_eq
      have heq_alg :
          (2 * (r : ℝ) + 1) * (2 * ((r : ℝ) + 1)) ^ 2 *
            (-c0 * (cubicPartialProd r ((m : ℝ) ^ 3) / negCubeDenom m (r + 1)) *
              ((((r + 1 : ℕ) : ℝ) ^ 2 - (m : ℝ) * ((r + 1 : ℕ) : ℝ) + (m : ℝ) ^ 2) /
                ((r + 1 : ℕ) : ℝ) ^ 2) *
              (Rat.cast (R.eval ((r + 1 : ℕ) : ℚ)) : ℝ)) =
          (2 * (r : ℝ) + 1) * (4 * (r : ℝ) + 3) *
            (c0 * (cubicPartialProd r ((m : ℝ) ^ 3) / negCubeDenom m (r + 1)) *
              (Rat.cast (Q.eval ((r + 1 : ℕ) : ℚ)) : ℝ)) +
          ((2 * (r : ℝ) + 1) ^ 3 + 1 * (8 * -((m : ℝ) ^ 3))) *
            (-c0 * (cubicPartialProd n ((m : ℝ) ^ 3) / negCubeDenom m r) *
              (((r : ℝ) ^ 2 - (m : ℝ) * (r : ℝ) + (m : ℝ) ^ 2) / (r : ℝ) ^ 2) *
              (Rat.cast (R.eval (r : ℚ)) : ℝ)) := by
        rw [hBr, hcastQ, hcast_r1]
        have hstepL :
            (2 * (r : ℝ) + 1) * (2 * ((r : ℝ) + 1)) ^ 2 *
              (-c0 * (cubicPartialProd r ((m : ℝ) ^ 3) / negCubeDenom m (r + 1)) *
                ((((r : ℝ) + 1) ^ 2 - (m : ℝ) * ((r : ℝ) + 1) + (m : ℝ) ^ 2) / ((r : ℝ) + 1) ^ 2) *
                (Rat.cast (R.eval ((r : ℚ) + 1)) : ℝ)) =
            -c0 * (cubicPartialProd r ((m : ℝ) ^ 3) / negCubeDenom m (r + 1)) * (2 * (r : ℝ) + 1) *
              (4 * (((r : ℝ) + 1) ^ 2 - (m : ℝ) * ((r : ℝ) + 1) + (m : ℝ) ^ 2) *
                (Rat.cast (R.eval ((r : ℚ) + 1)) : ℝ)) := by
          field_simp [hr1_ne]
          ring
        rw [hstepL]
        linear_combination
          -c0 * (cubicPartialProd r ((m : ℝ) ^ 3) / negCubeDenom m (r + 1)) * (2 * (r : ℝ) + 1) * h2
      exact mul_left_cancel₀ hne_lhs (hrec.trans heq_alg.symm)
    exact ⟨hA_next, hB_next⟩

/-- Vanishing of the real alternating $(1, \overline{2})$-block generating polynomials at every
negative cube $t = -m^3$ ($m \ge 1$): $\lim_{k \to \infty} S_k(-m^3) = 0$. -/
theorem tendsto_altOneTwoPolyReal_neg_cube {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun k ↦ altOneTwoPolyReal k (-((m : ℝ) ^ 3))) atTop (𝓝 0) := by
  obtain ⟨Q, R, hQ1_ne, hQ_deg, hR_deg, hP1, hP2⟩ := exists_poly_solution_neg_cube hm
  have hclosed := altOneTwoPolyReal_neg_cube_closed_form hm hQ1_ne hP1 hP2
  set c0 : ℝ := negCubeDenom m 1 / (Rat.cast (Q.eval 1) : ℝ)
  obtain ⟨CQ, _, hCQ⟩ := poly_eval_rat_bound Q hQ_deg
  obtain ⟨CR, _, hCR⟩ := poly_eval_rat_bound R hR_deg
  set C0 : ℝ := |c0| * Real.exp (2 * (m : ℝ) ^ 3) * max CQ CR
  have hC0_nn : 0 ≤ C0 := by positivity
  have hDr_lb : ∀ r : ℕ, 2 * m ≤ r → (r : ℝ) ^ (2 * m) ≤ |negCubeDenom m r| := by
    intro r hr
    unfold negCubeDenom
    rw [Finset.abs_prod]
    have hpow : (r : ℝ) ^ (2 * m) = ∏ _j ∈ Finset.range m, ((r : ℝ) * (r : ℝ)) := by
      rw [Finset.prod_const, Finset.card_range, ← sq, ← pow_mul, mul_comm]
    rw [hpow]
    gcongr with j hj
    rw [Finset.mem_range] at hj
    have h1 : (r : ℝ) ≤ ((r + j : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ r + j)
    have h2 : (r : ℝ) ≤ 2 * (r : ℝ) - 1 - 2 * (j : ℝ) := by
      have : r + 1 + 2 * j ≤ 2 * r := by omega
      have hcast : (r : ℝ) + 1 + 2 * (j : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast this
      linarith
    have hnn : 0 ≤ ((r + j : ℕ) : ℝ) * (2 * (r : ℝ) - 1 - 2 * (j : ℝ)) :=
      mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) r])
    rw [abs_of_nonneg hnn]
    exact mul_le_mul h1 h2 (Nat.cast_nonneg r) (by positivity)
  have hdecay : ∀ k : ℕ, 4 * m ≤ k →
      |altOneTwoPolyReal k (-((m : ℝ) ^ 3))| ≤ 4 * C0 / (k : ℝ) ^ 2 := by
    intro k hk
    set r : ℕ := (k + 1) / 2
    have hr_ge : 2 * m ≤ r := by omega
    have hr1 : 1 ≤ r := by omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hDr_pos : 0 < |negCubeDenom m r| := lt_of_lt_of_le (by positivity) (hDr_lb r hr_ge)
    have hP_le : |cubicPartialProd (r - 1) ((m : ℝ) ^ 3)| ≤ Real.exp (2 * (m : ℝ) ^ 3) := by
      rw [abs_of_pos (cubicPartialProd_pos (r - 1) (by positivity))]
      exact cubicPartialProd_le_exp (r - 1) (by positivity)
    have hpow_div : (r : ℝ) ^ (2 * (m - 1)) / |negCubeDenom m r| ≤ 1 / (r : ℝ) ^ 2 := by
      have hle := hDr_lb r hr_ge
      have hsplit : (r : ℝ) ^ (2 * m) = (r : ℝ) ^ (2 * (m - 1)) * (r : ℝ) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [div_le_div_iff₀ hDr_pos (by positivity), one_mul, ← hsplit]
      exact hle
    have hkr : (k : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * r)
    have hstep_r : |altOneTwoPolyReal k (-((m : ℝ) ^ 3))| ≤ C0 / (r : ℝ) ^ 2 := by
      have hpar : k = 2 * r - 1 ∨ k = 2 * r := by omega
      rcases hpar with hk1 | hk2
      · rw [hk1, show 2 * r - 1 = 2 * ((r - 1) + 1) - 1 by omega, (hclosed (r - 1)).1,
          show r - 1 + 1 = r by omega, abs_mul, abs_mul,
          abs_div (cubicPartialProd (r - 1) ((m : ℝ) ^ 3)) (negCubeDenom m r)]
        have hQle : |(Rat.cast (Q.eval (r : ℚ)) : ℝ)| ≤ max CQ CR * (r : ℝ) ^ (2 * (m - 1)) :=
          (hCQ r hr1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        calc |c0| * (|cubicPartialProd (r - 1) ((m : ℝ) ^ 3)| / |negCubeDenom m r|) *
                |(Rat.cast (Q.eval (r : ℚ)) : ℝ)|
            ≤ |c0| * (Real.exp (2 * (m : ℝ) ^ 3) / |negCubeDenom m r|) *
                (max CQ CR * (r : ℝ) ^ (2 * (m - 1))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hP_le (abs_nonneg _)) (abs_nonneg _))
                hQle (abs_nonneg _) (by positivity)
          _ = C0 * ((r : ℝ) ^ (2 * (m - 1)) / |negCubeDenom m r|) := by dsimp only [C0]; ring
          _ ≤ C0 * (1 / (r : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hpow_div hC0_nn
          _ = C0 / (r : ℝ) ^ 2 := by ring
      · rw [hk2, show 2 * r = 2 * ((r - 1) + 1) by omega, (hclosed (r - 1)).2,
          show r - 1 + 1 = r by omega, abs_mul, abs_mul, abs_mul, abs_neg,
          abs_div (cubicPartialProd (r - 1) ((m : ℝ) ^ 3)) (negCubeDenom m r),
          abs_div ((r : ℝ) ^ 2 - (m : ℝ) * (r : ℝ) + (m : ℝ) ^ 2) ((r : ℝ) ^ 2)]
        have hquad : |((r : ℝ) ^ 2 - (m : ℝ) * (r : ℝ) + (m : ℝ) ^ 2)| / |(r : ℝ) ^ 2| ≤ 1 := by
          have hmr : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : m ≤ r)
          rw [abs_of_nonneg (by nlinarith : 0 ≤ (r : ℝ) ^ 2 - (m : ℝ) * (r : ℝ) + (m : ℝ) ^ 2),
            abs_of_pos (by positivity : (0 : ℝ) < (r : ℝ) ^ 2)]
          exact (div_le_one (by positivity)).mpr (by nlinarith)
        have hRle : |(Rat.cast (R.eval (r : ℚ)) : ℝ)| ≤ max CQ CR * (r : ℝ) ^ (2 * (m - 1)) :=
          (hCR r hr1).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        calc |c0| * (|cubicPartialProd (r - 1) ((m : ℝ) ^ 3)| / |negCubeDenom m r|) *
                (|(r : ℝ) ^ 2 - (m : ℝ) * (r : ℝ) + (m : ℝ) ^ 2| / |(r : ℝ) ^ 2|) *
                |(Rat.cast (R.eval (r : ℚ)) : ℝ)|
            ≤ |c0| * (|cubicPartialProd (r - 1) ((m : ℝ) ^ 3)| / |negCubeDenom m r|) * 1 *
                |(Rat.cast (R.eval (r : ℚ)) : ℝ)| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquad (by positivity))
                (abs_nonneg _)
          _ ≤ |c0| * (Real.exp (2 * (m : ℝ) ^ 3) / |negCubeDenom m r|) *
                (max CQ CR * (r : ℝ) ^ (2 * (m - 1))) := by
              rw [mul_one]
              exact mul_le_mul (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hP_le (abs_nonneg _)) (abs_nonneg _))
                hRle (abs_nonneg _) (by positivity)
          _ = C0 * ((r : ℝ) ^ (2 * (m - 1)) / |negCubeDenom m r|) := by dsimp only [C0]; ring
          _ ≤ C0 * (1 / (r : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hpow_div hC0_nn
          _ = C0 / (r : ℝ) ^ 2 := by ring
    calc |altOneTwoPolyReal k (-((m : ℝ) ^ 3))|
        ≤ C0 / (r : ℝ) ^ 2 := hstep_r
      _ = 4 * C0 / (2 * (r : ℝ)) ^ 2 := by ring
      _ ≤ 4 * C0 / (k : ℝ) ^ 2 := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (sq_le_sq' (by linarith) hkr)
  have htend : Tendsto (fun k : ℕ ↦ 4 * C0 / (k : ℝ) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun k : ℕ ↦ 4 * C0 * ((1 : ℝ) / (k : ℝ) * ((1 : ℝ) / (k : ℝ))))
        atTop (𝓝 (4 * C0 * (0 * 0))) := (h1.mul h1).const_mul (4 * C0)
    simp only [mul_zero] at h2
    refine h2.congr fun k ↦ by ring
  refine squeeze_zero_norm' ?_ htend
  filter_upwards [eventually_ge_atTop (4 * m)] with k hk
  simpa [Real.norm_eq_abs] using hdecay k hk

/-- Vanishing of the complex alternating $(1, \overline{2})$-block generating polynomials at every
negative cube $t = -m^3$ ($m \ge 1$): $\lim_{k \to \infty} S_k(-m^3) = 0$. -/
theorem tendsto_altOneTwoPoly_neg_cube {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun k ↦ altOneTwoPoly k (-((m : ℂ) ^ 3))) atTop (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_altOneTwoPolyReal_neg_cube hm)
  simp only [Function.comp_def, ofReal_altOneTwoPolyReal, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_zero] at h
  exact h

end NegativeCubes

end MultipleZeta
