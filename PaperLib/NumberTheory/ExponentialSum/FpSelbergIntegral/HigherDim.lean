module

public import PaperLib.Combinatorics.Enumerative.MorrisIdentity.Morris
public import PaperLib.NumberTheory.ExponentialSum.FpSelbergIntegral.Basic
public import PaperLib.NumberTheory.ExponentialSum.FpSelbergIntegral.BetaIntegral

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Ring

/-!
# Higher-Dimensional $\mathbb{F}_p$-Selberg Integrals

This module defines the $n$-dimensional Selberg master polynomial
`PaperLib.MvPolynomial.selbergMasterPoly`,
the general $\mathbb{F}_p$-Selberg integral `PaperLib.MvPolynomial.fpSelbergIntegral` over cycles
$[l_1, \dots, l_n]_p$, and the fundamental integral `PaperLib.MvPolynomial.fpSelbergIntegral₁` over
$[1, \dots, 1]_p$.

Using the algebraic bridge from `selbergMasterPoly` to the shifted Morris Laurent polynomial
`PaperLib.MvLaurentPolynomial.morrisPolyShift`, Morris' constant term identity, and Wilson
factorial cancellation modulo a prime `p`, we prove the closed-form evaluation
`PaperLib.MvPolynomial.fpSelbergIntegral₁_eq` of the $n$-dimensional $\mathbb{F}_p$-Selberg
integral for all $a, b, c \in \mathbb{N}$ satisfying $p - 1 \le a + b + (n - 1)c$ and
$a + b + (2n - 2)c < 2p - 1$.

## Main declarations

* `PaperLib.MvPolynomial.selbergMasterPoly`, `PaperLib.MvPolynomial.selbergMasterPoly_def`: the
  $n$-variable master polynomial $\Phi_n(x_1, \dots, x_n; a, b, c)$.
* `PaperLib.MvPolynomial.map_selbergMasterPoly`,
  `PaperLib.MvPolynomial.renameEquiv_selbergMasterPoly`,
  `PaperLib.MvPolynomial.selbergMasterPoly_finTwo_swap`,
  `PaperLib.MvPolynomial.aeval_one_sub_selbergMasterPoly`:
  base-change, $S_n$-permutation symmetry, and $x_i \mapsto 1 - x_i$ reflection symmetry.
* `PaperLib.MvPolynomial.degreeOf_selbergMasterPoly_le`,
  `PaperLib.MvPolynomial.totalDegree_selbergMasterPoly_le`:
  degree bounds on $\Phi_n$.
* `PaperLib.MvPolynomial.fpSelbergIntegral`, `PaperLib.MvPolynomial.fpSelbergIntegral_def`,
  `PaperLib.MvPolynomial.fpSelbergIntegral₁`, `PaperLib.MvPolynomial.fpSelbergIntegral₁_def`:
  multivariate $\mathbb{F}_p$-Selberg integrals over $[l_1, \dots, l_n]_p$ and $[1, \dots, 1]_p$.
* `PaperLib.MvPolynomial.fpSelbergIntegral₁_eq_zero_of_add_lt`,
  `PaperLib.MvPolynomial.fpSelbergIntegral₁_eq_zero_of_prime_le`,
  `PaperLib.MvPolynomial.fpSelbergIntegral₁_symm`: vanishing and reflection symmetry for
  `fpSelbergIntegral₁`.
* `PaperLib.MvPolynomial.fpIntegral_one_selbergMasterPoly_int_eq`,
  `PaperLib.MvPolynomial.fpIntegral_one_selbergMasterPoly_int_eq_morris`: exact integer bridge
  connecting $\int_{[1, \dots, 1]_p} \Phi_n\,dx$ to `PaperLib.MvLaurentPolynomial.morrisPoly`.
* `PaperLib.MvPolynomial.fpSelbergIntegral₁_eq`, `PaperLib.MvPolynomial.fpSelbergIntegral₁_two_eq`:
  closed-form evaluation of the $n$-dimensional and $2$-dimensional $\mathbb{F}_p$-Selberg
  integrals over $[1, \dots, 1]_p$.

## References

* Alexander Varchenko, *Notes on $2D$ $\mathbb F_p$-Selberg integrals*, arXiv:2409.08442 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

open scoped Nat

noncomputable section

section MasterPoly

/-- The $n$-dimensional Selberg master polynomial over a commutative ring `R`:
$\Phi_n(x; a, b, c) = \prod_{i < j} (x_i - x_j)^{2c} \prod_{i} x_i^a (1 - x_i)^b$. -/
@[expose] def selbergMasterPoly {R : Type*} [CommRing R] (n a b c : ℕ) : MvPolynomial (Fin n) R :=
  (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (X i - X j) ^ (2 * c)) *
    ∏ i : Fin n, X i ^ a * (1 - X i) ^ b

/-- Definitional unfolding of `PaperLib.MvPolynomial.selbergMasterPoly`. -/
theorem selbergMasterPoly_def {R : Type*} [CommRing R] (n a b c : ℕ) :
    (selbergMasterPoly n a b c : MvPolynomial (Fin n) R) =
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), (X i - X j) ^ (2 * c)) *
        ∏ i : Fin n, X i ^ a * (1 - X i) ^ b :=
  rfl

@[simp]
theorem selbergMasterPoly_zero {R : Type*} [CommRing R] (a b c : ℕ) :
    (selbergMasterPoly 0 a b c : MvPolynomial (Fin 0) R) = 1 := by
  simp [selbergMasterPoly_def]

@[simp]
theorem selbergMasterPoly_one {R : Type*} [CommRing R] (a b c : ℕ) :
    (selbergMasterPoly 1 a b c : MvPolynomial (Fin 1) R) = X 0 ^ a * (1 - X 0) ^ b := by
  rw [selbergMasterPoly_def]
  have hempty : Finset.univ.filter (fun j : Fin 1 ↦ (0 : Fin 1) < j) = ∅ := by
    ext j
    simp [Subsingleton.elim j 0]
  rw [Fin.prod_univ_one, Fin.prod_univ_one, hempty, Finset.prod_empty, one_mul]

/-- Expanded 2-variable specialization of `selbergMasterPoly`. -/
theorem selbergMasterPoly_two {R : Type*} [CommRing R] (a b c : ℕ) :
    (selbergMasterPoly 2 a b c : MvPolynomial (Fin 2) R) =
      (X 0 - X 1) ^ (2 * c) * ((X 0 ^ a * (1 - X 0) ^ b) * (X 1 ^ a * (1 - X 1) ^ b)) := by
  rw [selbergMasterPoly_def, Fin.prod_univ_two, Fin.prod_univ_two]
  have hf0 : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} := by
    ext j
    fin_cases j <;> simp
  have hf1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ := by
    ext j
    fin_cases j <;> simp
  rw [hf0, hf1, Finset.prod_singleton, Finset.prod_empty, mul_one]

/-- Coefficient-ring base change preserves `selbergMasterPoly`. -/
theorem map_selbergMasterPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n a b c : ℕ) :
    map f (selbergMasterPoly n a b c : MvPolynomial (Fin n) R) = selbergMasterPoly n a b c := by
  simp [selbergMasterPoly_def]

private theorem sub_pow_two_mul_comm {A : Type*} [CommRing A] (x y : A) (c : ℕ) :
    (x - y) ^ (2 * c) = (y - x) ^ (2 * c) := by
  rw [pow_mul, pow_mul, ← neg_sub y x, neg_sq]

/-- Permutation invariance of `selbergMasterPoly` under any `e : Fin n ≃ Fin n`. -/
theorem renameEquiv_selbergMasterPoly {R : Type*} [CommRing R] {n : ℕ} (e : Fin n ≃ Fin n)
    (a b c : ℕ) :
    renameEquiv R e (selbergMasterPoly n a b c) = selbergMasterPoly n a b c := by
  rw [selbergMasterPoly_def, map_mul, map_prod, map_prod]
  congr 1
  · simp_rw [map_prod, map_pow, map_sub, renameEquiv_apply, rename_X]
    have hL := Finset.prod_sigma' Finset.univ (fun i : Fin n ↦ Finset.univ.filter (i < ·))
      (fun i j ↦ (X (e i) - X (e j) : MvPolynomial (Fin n) R) ^ (2 * c))
    have hR := Finset.prod_sigma' Finset.univ (fun i : Fin n ↦ Finset.univ.filter (i < ·))
      (fun i j ↦ (X i - X j : MvPolynomial (Fin n) R) ^ (2 * c))
    rw [hL, hR]
    refine Finset.prod_bij
      (fun p _ ↦ if e p.1 < e p.2 then ⟨e p.1, e p.2⟩ else ⟨e p.2, e p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
      by_cases h : e p.1 < e p.2
      · simp [h]
      · have hne : e p.1 ≠ e p.2 := e.injective.ne hp.ne
        have hgt : e p.2 < e p.1 := lt_of_le_of_ne (not_lt.mp h) hne.symm
        simp [h, hgt]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp₁ hp₂
      by_cases h₁ : e p₁.1 < e p₁.2 <;> by_cases h₂ : e p₂.1 < e p₂.2
      · simp only [h₁, h₂, ↓reduceIte, Sigma.mk.inj_iff, heq_eq_eq] at heq
        exact Sigma.ext (e.injective heq.1) (heq_of_eq (e.injective heq.2))
      · simp only [h₁, h₂, ↓reduceIte, Sigma.mk.inj_iff, heq_eq_eq] at heq
        exfalso
        have h12 : p₁.1 = p₂.2 := e.injective heq.1
        have h21 : p₁.2 = p₂.1 := e.injective heq.2
        omega
      · simp only [h₁, h₂, ↓reduceIte, Sigma.mk.inj_iff, heq_eq_eq] at heq
        exfalso
        have h12 : p₁.2 = p₂.1 := e.injective heq.1
        have h21 : p₁.1 = p₂.2 := e.injective heq.2
        omega
      · simp only [h₁, h₂, ↓reduceIte, Sigma.mk.inj_iff, heq_eq_eq] at heq
        exact Sigma.ext (e.injective heq.2) (heq_of_eq (e.injective heq.1))
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
      let i := e.symm q.1
      let j := e.symm q.2
      have hij : i ≠ j := e.symm.injective.ne hq.ne
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩, ?_⟩
        simp [i, j, hq]
      · refine ⟨⟨j, i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩, ?_⟩
        simp [i, j, not_lt.mpr hq.le]
    · intro p _
      by_cases h : e p.1 < e p.2
      · simp [h]
      · simp [h, sub_pow_two_mul_comm]
  · refine Finset.prod_equiv e (by simp) fun i _ ↦ ?_
    simp [renameEquiv_apply, rename_X]

/-- Variable-swap invariance for the 2-dimensional Selberg master polynomial. -/
theorem selbergMasterPoly_finTwo_swap {R : Type*} [CommRing R] (a b c : ℕ) :
    renameEquiv R (Equiv.swap 0 1) (selbergMasterPoly 2 a b c) = selbergMasterPoly 2 a b c :=
  renameEquiv_selbergMasterPoly (Equiv.swap 0 1) a b c

/-- Reflection $x_i \mapsto 1 - x_i$ swaps the parameters $a$ and $b$ in `selbergMasterPoly`. -/
theorem aeval_one_sub_selbergMasterPoly {R : Type*} [CommRing R] (n a b c : ℕ) :
    aeval (fun i : Fin n ↦ (1 - X i : MvPolynomial (Fin n) R))
        (selbergMasterPoly n a b c : MvPolynomial (Fin n) R) =
      selbergMasterPoly n b a c := by
  rw [selbergMasterPoly_def, selbergMasterPoly_def, map_mul, map_prod, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [map_pow, map_sub, aeval_X]
    have hdiff : (1 - X i : MvPolynomial (Fin n) R) - (1 - X j) = X j - X i := by ring
    rw [hdiff, sub_pow_two_mul_comm]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [map_mul, map_pow, map_sub, map_one, aeval_X, sub_sub_cancel, mul_comm]

end MasterPoly

section DegreeBounds

private theorem mem_support_mul_elim {σ R : Type*} [CommSemiring R] {P Q : MvPolynomial σ R}
    {m : σ →₀ ℕ} (hm : m ∈ (P * Q).support) :
    ∃ m₁ ∈ P.support, ∃ m₂ ∈ Q.support, m = m₁ + m₂ := by
  classical
  have hsub := _root_.MvPolynomial.support_mul P Q hm
  rw [Finset.mem_add] at hsub
  rcases hsub with ⟨m₁, hm₁, m₂, hm₂, heq⟩
  exact ⟨m₁, hm₁, m₂, hm₂, heq.symm⟩

private theorem forall_support_add_le {σ R : Type*} [CommSemiring R]
    (f : (σ →₀ ℕ) → ℕ) (hf : ∀ m₁ m₂, f (m₁ + m₂) = f m₁ + f m₂)
    {P Q : MvPolynomial σ R} {k₁ k₂ : ℕ}
    (hP : ∀ m ∈ P.support, f m ≤ k₁) (hQ : ∀ m ∈ Q.support, f m ≤ k₂) :
    ∀ m ∈ (P * Q).support, f m ≤ k₁ + k₂ := by
  intro m hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := mem_support_mul_elim hm
  rw [hf]
  exact Nat.add_le_add (hP m₁ hm₁) (hQ m₂ hm₂)

private theorem forall_support_le_add {σ R : Type*} [CommSemiring R]
    (f : (σ →₀ ℕ) → ℕ) (hf : ∀ m₁ m₂, f (m₁ + m₂) = f m₁ + f m₂)
    {P Q : MvPolynomial σ R} {k₁ k₂ : ℕ}
    (hP : ∀ m ∈ P.support, k₁ ≤ f m) (hQ : ∀ m ∈ Q.support, k₂ ≤ f m) :
    ∀ m ∈ (P * Q).support, k₁ + k₂ ≤ f m := by
  intro m hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := mem_support_mul_elim hm
  rw [hf]
  exact Nat.add_le_add (hP m₁ hm₁) (hQ m₂ hm₂)

private theorem mem_support_one_eq_zero {σ R : Type*} [CommSemiring R] {m : σ →₀ ℕ}
    (hm : m ∈ (1 : MvPolynomial σ R).support) : m = 0 := by
  classical
  rw [_root_.MvPolynomial.mem_support_iff, _root_.MvPolynomial.coeff_one] at hm
  by_contra hne
  exact hm (ite_eq_right hne)

private theorem forall_support_pow_le {σ R : Type*} [CommSemiring R]
    (f : (σ →₀ ℕ) → ℕ) (hf0 : f 0 = 0) (hf : ∀ m₁ m₂, f (m₁ + m₂) = f m₁ + f m₂)
    {P : MvPolynomial σ R} {k : ℕ} (hP : ∀ m ∈ P.support, f m ≤ k) (e : ℕ) :
    ∀ m ∈ (P ^ e).support, f m ≤ e * k := by
  induction e with
  | zero =>
    intro m hm
    rw [pow_zero] at hm
    rw [mem_support_one_eq_zero hm, hf0]
    exact Nat.zero_le _
  | succ e ih =>
    intro m hm
    rw [pow_succ'] at hm
    have hle := forall_support_add_le f hf hP ih m hm
    simpa [Nat.succ_mul, Nat.add_comm] using hle

private theorem forall_support_le_pow {σ R : Type*} [CommSemiring R]
    (f : (σ →₀ ℕ) → ℕ) (hf0 : f 0 = 0) (hf : ∀ m₁ m₂, f (m₁ + m₂) = f m₁ + f m₂)
    {P : MvPolynomial σ R} {k : ℕ} (hP : ∀ m ∈ P.support, k ≤ f m) (e : ℕ) :
    ∀ m ∈ (P ^ e).support, e * k ≤ f m := by
  induction e with
  | zero =>
    intro m hm
    rw [pow_zero] at hm
    rw [mem_support_one_eq_zero hm, hf0, Nat.zero_mul]
  | succ e ih =>
    intro m hm
    rw [pow_succ'] at hm
    have hle := forall_support_le_add f hf hP ih m hm
    simpa [Nat.succ_mul, Nat.add_comm] using hle

private theorem forall_support_prod_le {ι σ R : Type*} [CommSemiring R]
    (f : (σ →₀ ℕ) → ℕ) (hf0 : f 0 = 0) (hf : ∀ m₁ m₂, f (m₁ + m₂) = f m₁ + f m₂)
    (s : Finset ι) (P : ι → MvPolynomial σ R) (k : ι → ℕ)
    (hP : ∀ i ∈ s, ∀ m ∈ (P i).support, f m ≤ k i) :
    ∀ m ∈ (∏ i ∈ s, P i).support, f m ≤ ∑ i ∈ s, k i := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro m hm
    rw [Finset.prod_empty] at hm
    rw [mem_support_one_eq_zero hm, hf0, Finset.sum_empty]
  | @insert a s ha ih =>
    intro m hm
    rw [Finset.sum_insert ha]
    rw [Finset.prod_insert ha] at hm
    exact forall_support_add_le f hf (hP a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))) m hm

private theorem forall_support_le_prod {ι σ R : Type*} [CommSemiring R]
    (f : (σ →₀ ℕ) → ℕ) (hf0 : f 0 = 0) (hf : ∀ m₁ m₂, f (m₁ + m₂) = f m₁ + f m₂)
    (s : Finset ι) (P : ι → MvPolynomial σ R) (k : ι → ℕ)
    (hP : ∀ i ∈ s, ∀ m ∈ (P i).support, k i ≤ f m) :
    ∀ m ∈ (∏ i ∈ s, P i).support, ∑ i ∈ s, k i ≤ f m := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro m hm
    rw [Finset.prod_empty] at hm
    rw [mem_support_one_eq_zero hm, hf0, Finset.sum_empty]
  | @insert a s ha ih =>
    intro m hm
    rw [Finset.sum_insert ha]
    rw [Finset.prod_insert ha] at hm
    exact forall_support_le_add f hf (hP a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))) m hm

private theorem mem_support_X_le {σ R : Type*} [CommSemiring R] (i : σ) {m : σ →₀ ℕ}
    (hm : m ∈ (X i : MvPolynomial σ R).support) : m = Finsupp.single i 1 := by
  classical
  rw [_root_.MvPolynomial.mem_support_iff, _root_.MvPolynomial.coeff_X] at hm
  by_contra hne
  exact hm (ite_eq_right hne)

private theorem mem_support_one_sub_X {σ R : Type*} [CommRing R] (i : σ) {m : σ →₀ ℕ}
    (hm : m ∈ (1 - X i : MvPolynomial σ R).support) : m = 0 ∨ m = Finsupp.single i 1 := by
  classical
  rw [_root_.MvPolynomial.mem_support_iff] at hm
  change (((1 : MvPolynomial σ R) - X i : AddMonoidAlgebra R (σ →₀ ℕ))).coeff m ≠ 0 at hm
  rw [AddMonoidAlgebra.coeff_sub, sub_apply] at hm
  change (1 : MvPolynomial σ R).coeff m - (X i : MvPolynomial σ R).coeff m ≠ 0 at hm
  rw [_root_.MvPolynomial.coeff_one, _root_.MvPolynomial.coeff_X] at hm
  by_contra hnot
  rw [not_or] at hnot
  rw [ite_eq_right hnot.1, ite_eq_right hnot.2, sub_zero] at hm
  exact hm rfl

private theorem mem_support_X_sub_X {σ R : Type*} [CommRing R] (i j : σ) {m : σ →₀ ℕ}
    (hm : m ∈ (X i - X j : MvPolynomial σ R).support) :
    m = Finsupp.single i 1 ∨ m = Finsupp.single j 1 := by
  classical
  rw [_root_.MvPolynomial.mem_support_iff] at hm
  change (((X i : MvPolynomial σ R) - X j : AddMonoidAlgebra R (σ →₀ ℕ))).coeff m ≠ 0 at hm
  rw [AddMonoidAlgebra.coeff_sub, sub_apply] at hm
  change (X i : MvPolynomial σ R).coeff m - (X j : MvPolynomial σ R).coeff m ≠ 0 at hm
  rw [_root_.MvPolynomial.coeff_X, _root_.MvPolynomial.coeff_X] at hm
  by_contra hnot
  rw [not_or] at hnot
  rw [ite_eq_right hnot.1, ite_eq_right hnot.2, sub_zero] at hm
  exact hm rfl

private theorem sum_filter_lt_card_eq_choose_two (n : ℕ) :
    ∑ i : Fin n, (Finset.univ.filter (i < ·)).card = n.choose 2 := by
  have hcard : ∀ i : Fin n, (Finset.univ.filter (i < ·)).card = n - 1 - i.val := by
    intro i
    have hsub : (Finset.univ.filter (i < ·)).card = (Finset.Ioo i.val n).card := by
      refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact Finset.mem_Ioo.mpr ⟨hj.2, j.isLt⟩
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro k hk
        rw [Finset.mem_Ioo] at hk
        exact ⟨⟨k, hk.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1⟩, rfl⟩
    rw [hsub, Nat.card_Ioo]
    omega
  simp_rw [hcard]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ n - 1 - k), Finset.sum_range_reflect (fun k ↦ k) n,
    Finset.sum_range_id, Nat.choose_two_right]

private theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  rcases Nat.even_mul_pred_self n with ⟨k, hk⟩
  omega

/-- Lower bound on total exponent sum for every monomial in the support of
`selbergMasterPoly n a b c`: $\sum_i m_i \ge n (a + (n - 1)c)$. -/
theorem sum_le_of_mem_support_selbergMasterPoly {R : Type*} [CommRing R] (n a b c : ℕ)
    {m : Fin n →₀ ℕ} (hm : m ∈ (selbergMasterPoly n a b c : MvPolynomial (Fin n) R).support) :
    n * (a + (n - 1) * c) ≤ ∑ i : Fin n, m i := by
  let f : (Fin n →₀ ℕ) → ℕ := fun u ↦ ∑ k : Fin n, u k
  have hf0 : f 0 = 0 := by simp [f]
  have hf : ∀ u₁ u₂, f (u₁ + u₂) = f u₁ + f u₂ := by
    intro u₁ u₂
    simp [f, Finset.sum_add_distrib]
  have h1 : ∀ u ∈ (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
      (X i - X j : MvPolynomial (Fin n) R) ^ (2 * c)).support,
      n * (n - 1) * c ≤ f u := by
    have hsub := forall_support_le_prod f hf0 hf Finset.univ
      (fun i ↦ ∏ j ∈ Finset.univ.filter (i < ·),
        (X i - X j : MvPolynomial (Fin n) R) ^ (2 * c))
      (fun i ↦ ∑ _j ∈ Finset.univ.filter (i < ·), 2 * c)
      (fun i _ ↦ forall_support_le_prod f hf0 hf (Finset.univ.filter (i < ·))
        (fun j ↦ (X i - X j : MvPolynomial (Fin n) R) ^ (2 * c)) (fun _ ↦ 2 * c)
        (fun j _ u hu ↦ by
          simpa using forall_support_le_pow f hf0 hf (P := (X i - X j : MvPolynomial (Fin n) R))
            (k := 1) (fun v hv ↦ by
              rcases mem_support_X_sub_X (R := R) i j hv with rfl | rfl <;> simp [f])
            (2 * c) u hu))
    intro u hu
    refine le_trans ?_ (hsub u hu)
    simp only [Finset.sum_const, smul_eq_mul]
    rw [← Finset.sum_mul, sum_filter_lt_card_eq_choose_two, ← mul_assoc,
      mul_comm (n.choose 2) 2, two_mul_choose_two]
  have h2 : ∀ u ∈ (∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ a * (1 - X i) ^ b).support,
      n * a ≤ f u := by
    have hsub := forall_support_le_prod f hf0 hf Finset.univ
      (fun i ↦ (X i : MvPolynomial (Fin n) R) ^ a * (1 - X i) ^ b) (fun _ ↦ a)
      (fun i _ u hu ↦ by
        have hx := forall_support_le_pow f hf0 hf (P := (X i : MvPolynomial (Fin n) R)) (k := 1)
          (fun v hv ↦ by rw [mem_support_X_le i hv]; simp [f]) a
        have hadd := forall_support_le_add f hf hx
          (Q := ((1 - X i : MvPolynomial (Fin n) R) ^ b)) (k₂ := 0) (fun _ _ ↦ Nat.zero_le _)
        simpa using hadd u hu)
    intro u hu
    simpa [Finset.sum_const, smul_eq_mul] using hsub u hu
  rw [selbergMasterPoly_def] at hm
  have htot := forall_support_le_add f hf h1 h2 m hm
  refine le_trans ?_ htot
  rw [mul_add, ← mul_assoc, add_comm]

/-- Upper bound on total exponent sum for every monomial in `selbergMasterPoly n a b c`. -/
theorem sum_of_mem_support_selbergMasterPoly_le {R : Type*} [CommRing R] (n a b c : ℕ)
    {m : Fin n →₀ ℕ} (hm : m ∈ (selbergMasterPoly n a b c : MvPolynomial (Fin n) R).support) :
    ∑ i : Fin n, m i ≤ n * (a + b + (n - 1) * c) := by
  let f : (Fin n →₀ ℕ) → ℕ := fun u ↦ ∑ k : Fin n, u k
  have hf0 : f 0 = 0 := by simp [f]
  have hf : ∀ u₁ u₂, f (u₁ + u₂) = f u₁ + f u₂ := by
    intro u₁ u₂
    simp [f, Finset.sum_add_distrib]
  have h1 : ∀ u ∈ (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
      (X i - X j : MvPolynomial (Fin n) R) ^ (2 * c)).support,
      f u ≤ n * (n - 1) * c := by
    have hsub := forall_support_prod_le f hf0 hf Finset.univ
      (fun i ↦ ∏ j ∈ Finset.univ.filter (i < ·),
        (X i - X j : MvPolynomial (Fin n) R) ^ (2 * c))
      (fun i ↦ ∑ _j ∈ Finset.univ.filter (i < ·), 2 * c)
      (fun i _ ↦ forall_support_prod_le f hf0 hf (Finset.univ.filter (i < ·))
        (fun j ↦ (X i - X j : MvPolynomial (Fin n) R) ^ (2 * c)) (fun _ ↦ 2 * c)
        (fun j _ u hu ↦ by
          simpa using forall_support_pow_le f hf0 hf (P := (X i - X j : MvPolynomial (Fin n) R))
            (k := 1) (fun v hv ↦ by
              rcases mem_support_X_sub_X (R := R) i j hv with rfl | rfl <;> simp [f])
            (2 * c) u hu))
    intro u hu
    refine le_trans (hsub u hu) ?_
    simp only [Finset.sum_const, smul_eq_mul]
    rw [← Finset.sum_mul, sum_filter_lt_card_eq_choose_two, ← mul_assoc,
      mul_comm (n.choose 2) 2, two_mul_choose_two]
  have h2 : ∀ u ∈ (∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ a * (1 - X i) ^ b).support,
      f u ≤ n * (a + b) := by
    have hsub := forall_support_prod_le f hf0 hf Finset.univ
      (fun i ↦ (X i : MvPolynomial (Fin n) R) ^ a * (1 - X i) ^ b) (fun _ ↦ a + b)
      (fun i _ u hu ↦ by
        have hx := forall_support_pow_le f hf0 hf (P := (X i : MvPolynomial (Fin n) R)) (k := 1)
          (fun v hv ↦ by rw [mem_support_X_le i hv]; simp [f]) a
        have hy := forall_support_pow_le f hf0 hf (P := (1 - X i : MvPolynomial (Fin n) R)) (k := 1)
          (fun v hv ↦ by
            rcases mem_support_one_sub_X i hv with rfl | rfl <;> simp [f]) b
        simpa using forall_support_add_le f hf hx hy u hu)
    intro u hu
    simpa [Finset.sum_const, smul_eq_mul] using hsub u hu
  rw [selbergMasterPoly_def] at hm
  have htot := forall_support_add_le f hf h1 h2 m hm
  exact le_trans htot (le_of_eq (by ring))

/-- Total degree bound on `selbergMasterPoly n a b c`. -/
theorem totalDegree_selbergMasterPoly_le {R : Type*} [CommRing R] (n a b c : ℕ) :
    (selbergMasterPoly n a b c : MvPolynomial (Fin n) R).totalDegree ≤
      n * (a + b + (n - 1) * c) := by
  classical
  rw [_root_.MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  have hsum : (m.sum fun _ e ↦ e) = ∑ i : Fin n, m i := by
    rw [Finsupp.sum]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)
  rw [hsum]
  exact sum_of_mem_support_selbergMasterPoly_le n a b c hm

/-- Individual coordinate bound for every monomial in the support of `selbergMasterPoly`. -/
theorem coord_mem_support_selbergMasterPoly_le {R : Type*} [CommRing R] (n a b c : ℕ)
    (k : Fin n) {m : Fin n →₀ ℕ}
    (hm : m ∈ (selbergMasterPoly n a b c : MvPolynomial (Fin n) R).support) :
    m k ≤ a + b + (2 * n - 2) * c := by
  let f : (Fin n →₀ ℕ) → ℕ := fun u ↦ u k
  have hf0 : f 0 = 0 := rfl
  have hf : ∀ u₁ u₂, f (u₁ + u₂) = f u₁ + f u₂ := fun _ _ ↦ rfl
  have h1 : ∀ u ∈ (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
      (X i - X j : MvPolynomial (Fin n) R) ^ (2 * c)).support,
      f u ≤ (2 * n - 2) * c := by
    have hsub := forall_support_prod_le f hf0 hf Finset.univ
      (fun i ↦ ∏ j ∈ Finset.univ.filter (i < ·),
        (X i - X j : MvPolynomial (Fin n) R) ^ (2 * c))
      (fun i ↦ ∑ j ∈ Finset.univ.filter (i < ·), if i = k ∨ j = k then 2 * c else 0)
      (fun i _ ↦ forall_support_prod_le f hf0 hf (Finset.univ.filter (i < ·))
        (fun j ↦ (X i - X j : MvPolynomial (Fin n) R) ^ (2 * c))
        (fun j ↦ if i = k ∨ j = k then 2 * c else 0)
        (fun j _ ↦ by
          have hij : ∀ v ∈ (X i - X j : MvPolynomial (Fin n) R).support,
              f v ≤ if i = k ∨ j = k then 1 else 0 := by
            intro v hv
            rcases mem_support_X_sub_X i j hv with rfl | rfl
            · by_cases hik : i = k
              · simp [f, hik]
              · simp only [f, Finsupp.single_apply, Ne.symm hik, ite_false]
                exact Nat.zero_le _
            · by_cases hjk : j = k
              · simp [f, hjk]
              · simp only [f, Finsupp.single_apply, Ne.symm hjk, ite_false]
                exact Nat.zero_le _
          simpa [mul_ite] using forall_support_pow_le f hf0 hf hij (2 * c)))
    intro u hu
    refine le_trans (hsub u hu) ?_
    have hbound :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
          if i = k ∨ j = k then 2 * c else 0) ≤ (2 * n - 2) * c := by
      have hsplit : ∀ i : Fin n, ∀ j ∈ Finset.univ.filter (i < ·),
          (if i = k ∨ j = k then 2 * c else 0) =
            (if i = k then 2 * c else 0) + (if j = k then 2 * c else 0) := by
        intro i j hj
        rw [Finset.mem_filter] at hj
        by_cases hik : i = k <;> by_cases hjk : j = k
        · exfalso; exact hj.2.ne (hik.trans hjk.symm)
        · simp [hik, hjk]
        · simp [hik, hjk]
        · simp [hik, hjk]
      have hcongr :
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
            if i = k ∨ j = k then 2 * c else 0) =
          (∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (i < ·),
            if i = k then 2 * c else 0) +
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
            if j = k then 2 * c else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj ↦ hsplit i j hj
      rw [hcongr]
      have hleft :
          (∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (i < ·), if i = k then 2 * c else 0) ≤
            (n - 1 - k.val) * (2 * c) := by
        have hsingle :
            (∑ i : Fin n, ∑ _j ∈ Finset.univ.filter (i < ·), if i = k then 2 * c else 0) =
              ∑ _j ∈ Finset.univ.filter (k < ·), (2 * c) := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro i _ hik
            simp [hik]
          · intro h
            exact False.elim (h (Finset.mem_univ k))
        rw [hsingle, Finset.sum_const, smul_eq_mul]
        have hcard : (Finset.univ.filter (k < ·)).card ≤ n - 1 - k.val := by
          have hsub : (Finset.univ.filter (k < ·)).card = (Finset.Ioo k.val n).card := by
            refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_filter] at hj; exact Finset.mem_Ioo.mpr ⟨hj.2, j.isLt⟩
            · intro j₁ _ j₂ _ h; exact Fin.ext h
            · intro j hj; rw [Finset.mem_Ioo] at hj
              exact ⟨⟨j, hj.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩, rfl⟩
          rw [hsub, Nat.card_Ioo]
          omega
        exact Nat.mul_le_mul_right (2 * c) hcard
      have hright :
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), if j = k then 2 * c else 0) ≤
            k.val * (2 * c) := by
        have hcomm :
            (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), if j = k then 2 * c else 0) =
              ∑ i ∈ Finset.univ.filter (· < k), (2 * c) := by
          calc
            (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), if j = k then 2 * c else 0)
              = ∑ i : Fin n, if i < k then 2 * c else 0 := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  by_cases hik : i < k
                  · rw [ite_eq_left hik, Finset.sum_eq_single k]
                    · simp
                    · intro j _ hjk; simp [hjk]
                    · intro h; exact False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩))
                  · rw [ite_eq_right hik]
                    refine Finset.sum_eq_zero fun j hj ↦ ?_
                    rw [Finset.mem_filter] at hj
                    refine ite_eq_right fun hjk ↦ hik ?_
                    subst hjk; exact hj.2
            _ = ∑ i ∈ Finset.univ.filter (· < k), (2 * c) := by
                  rw [Finset.sum_filter]
        refine le_trans (le_of_eq hcomm) ?_
        rw [Finset.sum_const, smul_eq_mul]
        have hcard : (Finset.univ.filter (· < k)).card ≤ k.val := by
          have hsub : (Finset.univ.filter (· < k)).card = (Finset.range k.val).card := by
            refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
            · intro i hi; rw [Finset.mem_filter] at hi; exact Finset.mem_range.mpr hi.2
            · intro i₁ _ i₂ _ h; exact Fin.ext h
            · intro t ht; rw [Finset.mem_range] at ht
              exact ⟨⟨t, lt_trans ht k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
          rw [hsub, Finset.card_range]
        exact Nat.mul_le_mul_right (2 * c) hcard
      have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun hn0 ↦ by subst hn0; exact Fin.elim0 k)
      have hsum : n - 1 - k.val + k.val = n - 1 := by
        have := k.isLt
        omega
      calc
        _ ≤ (n - 1 - k.val) * (2 * c) + k.val * (2 * c) := Nat.add_le_add hleft hright
        _ = (n - 1 - k.val + k.val) * (2 * c) := by rw [Nat.add_mul]
        _ = (n - 1) * (2 * c) := by rw [hsum]
        _ = (2 * (n - 1)) * c := by ring
        _ = (2 * n - 2) * c := by
            have h2n : 2 * (n - 1) = 2 * n - 2 := by omega
            rw [h2n]
    exact hbound
  have h2 : ∀ u ∈ (∏ i : Fin n, (X i : MvPolynomial (Fin n) R) ^ a * (1 - X i) ^ b).support,
      f u ≤ a + b := by
    have hsub := forall_support_prod_le f hf0 hf Finset.univ
      (fun i ↦ (X i : MvPolynomial (Fin n) R) ^ a * (1 - X i) ^ b)
      (fun i ↦ if i = k then a + b else 0)
      (fun i _ u hu ↦ by
        have hx := forall_support_pow_le f hf0 hf (P := (X i : MvPolynomial (Fin n) R))
          (k := if i = k then 1 else 0) (fun v hv ↦ by
            rw [mem_support_X_le i hv]
            by_cases hik : i = k <;> simp [f, hik]) a
        have hy := forall_support_pow_le f hf0 hf (P := (1 - X i : MvPolynomial (Fin n) R))
          (k := if i = k then 1 else 0) (fun v hv ↦ by
            rcases mem_support_one_sub_X i hv with rfl | rfl
            · simp [f]
            · by_cases hik : i = k <;> simp [f, hik]) b
        have hadd := forall_support_add_le f hf hx hy u hu
        by_cases hik : i = k <;> simpa [hik] using hadd)
    intro u hu
    refine le_trans (hsub u hu) ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik]
    · intro h; exact False.elim (h (Finset.mem_univ k))
  rw [selbergMasterPoly_def] at hm
  exact le_trans (forall_support_add_le f hf h1 h2 m hm) (by rw [add_comm ((2 * n - 2) * c)])

/-- Variable-wise degree bound on `selbergMasterPoly n a b c`. -/
theorem degreeOf_selbergMasterPoly_le {R : Type*} [CommRing R] (n a b c : ℕ) (k : Fin n) :
    (selbergMasterPoly n a b c : MvPolynomial (Fin n) R).degreeOf k ≤ a + b + (2 * n - 2) * c := by
  classical
  rw [_root_.MvPolynomial.degreeOf_eq_sup]
  exact Finset.sup_le fun m hm ↦ coord_mem_support_selbergMasterPoly_le n a b c k hm

end DegreeBounds

section SelbergIntegral

/-- The $n$-dimensional $\mathbb{F}_p$-Selberg integral over a cycle $l = (l_0, \dots, l_{n-1})$:
$\int_{[l_0, \dots, l_{n-1}]_p} \Phi_n(x; a, b, c)\,dx_0 \cdots dx_{n-1} \in \mathrm{ZMod}\;p$. -/
@[expose] noncomputable def fpSelbergIntegral (p n a b c : ℕ) (l : Fin n → ℕ) : ZMod p :=
  fpIntegral p l (selbergMasterPoly n a b c)

/-- Definitional unfolding of `PaperLib.MvPolynomial.fpSelbergIntegral`. -/
theorem fpSelbergIntegral_def (p n a b c : ℕ) (l : Fin n → ℕ) :
    fpSelbergIntegral p n a b c l = fpIntegral p l (selbergMasterPoly n a b c) :=
  rfl

/-- The fundamental $n$-dimensional $\mathbb{F}_p$-Selberg integral over the unit cycle
$[1, \dots, 1]_p$. -/
@[expose] noncomputable def fpSelbergIntegral₁ (p n a b c : ℕ) : ZMod p :=
  fpSelbergIntegral p n a b c (fun _ ↦ 1)

/-- Definitional unfolding of `PaperLib.MvPolynomial.fpSelbergIntegral₁`. -/
theorem fpSelbergIntegral₁_def (p n a b c : ℕ) :
    fpSelbergIntegral₁ p n a b c = fpSelbergIntegral p n a b c (fun _ ↦ 1) :=
  rfl

/-- Permutation invariance of `fpSelbergIntegral` in the cycle indices `l`. -/
theorem fpSelbergIntegral_comp_equiv (p n a b c : ℕ) (e : Fin n ≃ Fin n) (l : Fin n → ℕ) :
    fpSelbergIntegral p n a b c (l ∘ e) = fpSelbergIntegral p n a b c l := by
  rw [fpSelbergIntegral_def, fpSelbergIntegral_def, ← fpIntegral_renameEquiv e,
    renameEquiv_selbergMasterPoly]

/-- Symmetry of the $2$-dimensional $\mathbb{F}_p$-Selberg integral in the cycle indices
`![l₁, l₂]`. -/
theorem fpSelbergIntegral_finTwo_swap (p a b c l₁ l₂ : ℕ) :
    fpSelbergIntegral p 2 a b c ![l₁, l₂] = fpSelbergIntegral p 2 a b c ![l₂, l₁] := by
  rw [fpSelbergIntegral_def, fpSelbergIntegral_def, ← fpIntegral_finTwo_swap,
    selbergMasterPoly_finTwo_swap]

@[simp]
theorem fpSelbergIntegral₁_zero (p a b c : ℕ) : fpSelbergIntegral₁ p 0 a b c = 1 := by
  rw [fpSelbergIntegral₁_def, fpSelbergIntegral_def, fpIntegral_def, selbergMasterPoly_zero]
  have hz : Finsupp.equivFunOnFinite.symm (fun _ : Fin 0 ↦ 1 * p - 1) = (0 : Fin 0 →₀ ℕ) :=
    Subsingleton.elim _ _
  rw [hz, _root_.MvPolynomial.coeff_one, ite_eq_left rfl]

/-- Evaluating a univariate polynomial in `X 0 : MvPolynomial (Fin 1) R` preserves `fpIntegral`. -/
theorem fpIntegral_finOne_aeval_X {R : Type*} [CommSemiring R] (p : ℕ) (l : Fin 1 → ℕ)
    (P : Polynomial R) :
    fpIntegral p l (Polynomial.aeval (X 0) P) = PaperLib.Polynomial.fpIntegral p (l 0) P := by
  classical
  rw [fpIntegral_def, PaperLib.Polynomial.fpIntegral_def]
  have hP : Polynomial.aeval (X 0 : MvPolynomial (Fin 1) R) P =
      ∑ i ∈ P.support, monomial (Finsupp.single 0 i) (P.coeff i) := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, algebraMap_eq, map_pow, Polynomial.aeval_X,
      C_mul_X_pow_eq_monomial]
  rw [hP, coeff_sum]
  simp_rw [coeff_monomial]
  have hm : ∀ i,
      (Finsupp.equivFunOnFinite.symm (fun k : Fin 1 ↦ l k * p - 1) =
        Finsupp.single (0 : Fin 1) i) ↔
        i = l 0 * p - 1 := by
    intro i
    constructor
    · intro h
      have h0 := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h.symm
      simpa using h0
    · rintro rfl
      exact Finsupp.ext fun k ↦ by rw [Subsingleton.elim k 0]; simp
  by_cases he : l 0 * p - 1 ∈ P.support
  · rw [Finset.sum_eq_single (l 0 * p - 1)]
    · rw [ite_eq_left ((hm _).mpr rfl)]
    · intro i _ hi
      exact ite_eq_right fun h ↦ hi ((hm i).mp h)
    · intro h
      exact False.elim (h he)
  · have hp0 : P.coeff (l 0 * p - 1) = 0 := Polynomial.notMem_support_iff.mp he
    rw [hp0]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    exact ite_eq_right fun h ↦ he (by rw [← (hm i).mp h]; exact hi)

/-- In dimension `1`, `fpSelbergIntegral₁ p 1 a b c` coincides with the univariate
$\mathbb{F}_p$-Beta integral `PaperLib.Polynomial.fpBetaIntegral p a b`. -/
theorem fpSelbergIntegral₁_one (p a b c : ℕ) :
    fpSelbergIntegral₁ p 1 a b c = PaperLib.Polynomial.fpBetaIntegral p a b := by
  rw [fpSelbergIntegral₁_def, fpSelbergIntegral_def, selbergMasterPoly_one,
    PaperLib.Polynomial.fpBetaIntegral_def]
  have haeval :
      Polynomial.aeval (X 0 : MvPolynomial (Fin 1) (ZMod p))
        ((Polynomial.X : Polynomial (ZMod p)) ^ a * (1 - Polynomial.X) ^ b) =
        X 0 ^ a * (1 - X 0) ^ b := by
    simp
  rw [← haeval, fpIntegral_finOne_aeval_X]

/-- Vanishing of `fpSelbergIntegral` when the total degree bound falls below
`∑ i, (l i * p - 1)`. -/
theorem fpSelbergIntegral_eq_zero_of_totalDegree_lt (p n a b c : ℕ) (l : Fin n → ℕ)
    (hdeg : n * (a + b + (n - 1) * c) < ∑ i : Fin n, (l i * p - 1)) :
    fpSelbergIntegral p n a b c l = 0 :=
  fpIntegral_eq_zero_of_totalDegree_lt p l
    (lt_of_le_of_lt (totalDegree_selbergMasterPoly_le n a b c) hdeg)

/-- Vanishing of `fpSelbergIntegral₁` when `1 ≤ n` and `a + b + (n - 1) * c < p - 1`. -/
theorem fpSelbergIntegral₁_eq_zero_of_add_lt (p n a b c : ℕ) (hn : 1 ≤ n)
    (hadd : a + b + (n - 1) * c < p - 1) :
    fpSelbergIntegral₁ p n a b c = 0 := by
  rw [fpSelbergIntegral₁_def]
  apply fpSelbergIntegral_eq_zero_of_totalDegree_lt
  simpa [Finset.sum_const, smul_eq_mul, one_mul] using Nat.mul_lt_mul_of_pos_left hadd hn

/-- Vanishing of `fpSelbergIntegral` when the degree in variable `k` falls below `l k * p - 1`. -/
theorem fpSelbergIntegral_eq_zero_of_degreeOf_lt (p n a b c : ℕ) (l : Fin n → ℕ) (k : Fin n)
    (hdeg : a + b + (2 * n - 2) * c < l k * p - 1) :
    fpSelbergIntegral p n a b c l = 0 :=
  fpIntegral_eq_zero_of_degreeOf_lt p l
    (lt_of_le_of_lt (degreeOf_selbergMasterPoly_le n a b c k) hdeg)

/-- Vanishing of `fpSelbergIntegral₁` when `1 ≤ n`, `1 ≤ p`, and `p ≤ a + (n - 1) * c`: every
monomial of the master polynomial has exponent sum at least `n * p > n * (p - 1)`. -/
theorem fpSelbergIntegral₁_eq_zero_of_prime_le (p n a b c : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hac : p ≤ a + (n - 1) * c) :
    fpSelbergIntegral₁ p n a b c = 0 := by
  rw [fpSelbergIntegral₁_def, fpSelbergIntegral_def, fpIntegral_def, ← notMem_support_iff]
  intro hm
  have hle := sum_le_of_mem_support_selbergMasterPoly (R := ZMod p) n a b c hm
  have hm_sum : (∑ i : Fin n, (Finsupp.equivFunOnFinite.symm (fun _ : Fin n ↦ 1 * p - 1)) i) =
      n * (p - 1) := by
    simp [Finset.sum_const]
  rw [hm_sum] at hle
  have hlt : n * (p - 1) < n * (a + (n - 1) * c) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hn
  omega

private theorem finsupp_sum_apply {ι σ M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → σ →₀ M) (k : σ) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private theorem prod_monomial_one {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (g : ι → (σ →₀ ℕ)) :
    (∏ i ∈ s, (monomial (g i) (1 : R))) = monomial (∑ i ∈ s, g i) (1 : R) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, one_mul]

private theorem coeff_aeval_X_single {σ R : Type*} [CommSemiring R] (a : σ) (P : Polynomial R)
    (k : ℕ) :
    (Polynomial.aeval (X a : MvPolynomial σ R) P).coeff (Finsupp.single a k) = P.coeff k := by
  classical
  have hP : Polynomial.aeval (X a : MvPolynomial σ R) P =
      ∑ d ∈ P.support, monomial (Finsupp.single a d) (P.coeff d) := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, algebraMap_eq, map_pow, Polynomial.aeval_X,
      C_mul_X_pow_eq_monomial]
  rw [hP, coeff_sum]
  simp_rw [coeff_monomial]
  by_cases hka : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro d _ hd
      exact ite_eq_right fun heq ↦ hd (by
        have h0 := congrArg (fun u : σ →₀ ℕ ↦ u a) heq.symm
        simpa using h0)
    · intro h
      exact False.elim (h hka)
  · rw [Polynomial.notMem_support_iff.mp hka]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    exact ite_eq_right fun heq ↦ hka (by
      have h0 := congrArg (fun u : σ →₀ ℕ ↦ u a) heq.symm
      have hdk : d = k := by simpa using h0
      exact hdk ▸ hd)

private theorem eq_single_of_mem_support_aeval_X {σ R : Type*} [CommSemiring R] (a : σ)
    (P : Polynomial R) {v : σ →₀ ℕ}
    (hv : v ∈ (Polynomial.aeval (X a : MvPolynomial σ R) P).support) :
    v = Finsupp.single a (v a) := by
  classical
  have hP : Polynomial.aeval (X a : MvPolynomial σ R) P =
      ∑ d ∈ P.support, monomial (Finsupp.single a d) (P.coeff d) := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, algebraMap_eq, map_pow, Polynomial.aeval_X,
      C_mul_X_pow_eq_monomial]
  rw [mem_support_iff, hP, coeff_sum] at hv
  simp_rw [coeff_monomial] at hv
  by_contra hne
  apply hv
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  exact ite_eq_right fun heq ↦ hne (by
    have h0 := congrArg (fun u : σ →₀ ℕ ↦ u a) heq
    have hd0 : v a = d := by simpa using h0
    rw [hd0]; exact heq)

private theorem mem_support_prod_aeval_X_of_notMem {σ R : Type*} [CommSemiring R]
    (s : Finset σ) (f : σ → Polynomial R) {u : σ →₀ ℕ}
    (hu : u ∈ (∏ i ∈ s, Polynomial.aeval (X i : MvPolynomial σ R) (f i)).support) :
    ∀ j, j ∉ s → u j = 0 := by
  classical
  induction s using Finset.induction generalizing u with
  | empty =>
    intro j _
    rw [Finset.prod_empty] at hu
    rw [mem_support_one_eq_zero hu, zero_apply]
  | @insert a s ha ih =>
    intro j hj
    rw [Finset.prod_insert ha] at hu
    obtain ⟨v, hv, w, hw, rfl⟩ := mem_support_mul_elim hu
    have hv' : v = Finsupp.single a (v a) := eq_single_of_mem_support_aeval_X a (f a) hv
    have hja : j ≠ a := fun h ↦ hj (h ▸ Finset.mem_insert_self a s)
    have hjs : j ∉ s := fun h ↦ hj (Finset.mem_insert_of_mem h)
    rw [add_apply, hv', Finsupp.single_apply, ite_eq_right hja, zero_add,
      ih hw j hjs]

private theorem coeff_prod_aeval_X_finset {σ R : Type*} [CommSemiring R]
    (s : Finset σ) (f : σ → Polynomial R) (m : σ →₀ ℕ) (hm : ∀ j, j ∉ s → m j = 0) :
    (∏ i ∈ s, Polynomial.aeval (X i : MvPolynomial σ R) (f i)).coeff m =
      ∏ i ∈ s, (f i).coeff (m i) := by
  classical
  induction s using Finset.induction generalizing m with
  | empty =>
    have hm0 : m = 0 := Finsupp.ext fun j ↦ hm j (Finset.notMem_empty j)
    simp [hm0]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    set P := Polynomial.aeval (X a : MvPolynomial σ R) (f a)
    set Q := ∏ i ∈ s, Polynomial.aeval (X i : MvPolynomial σ R) (f i)
    let m' : σ →₀ ℕ := m - Finsupp.single a (m a)
    have hm'_spec : ∀ j, j ≠ a → m' j = m j := fun j hj ↦ by
      simp [m', hj]
    have hm'a : m' a = 0 := by simp [m']
    have hsum : Finsupp.single a (m a) + m' = m := by
      ext j
      by_cases hja : j = a
      · subst hja; simp [m']
      · simp [m']
    have hm'_out : ∀ j, j ∉ s → m' j = 0 := fun j hj ↦ by
      by_cases hja : j = a
      · subst hja; exact hm'a
      · rw [hm'_spec j hja]
        exact hm j (fun hmem ↦ by
          rw [Finset.mem_insert] at hmem
          rcases hmem with rfl | hmem'
          · exact hja rfl
          · exact hj hmem')
    have huniq : ∀ v ∈ P.support, ∀ u ∈ Q.support,
        v + u = m → v = Finsupp.single a (m a) ∧ u = m' := by
      intro v hv u hu heq
      have hv_eq : v = Finsupp.single a (v a) := eq_single_of_mem_support_aeval_X a (f a) hv
      have hua : u a = 0 := mem_support_prod_aeval_X_of_notMem s f hu a ha
      have hva : v a = m a := by
        have h0 := congrArg (fun z : σ →₀ ℕ ↦ z a) heq
        simpa [add_apply, hua] using h0
      have hv_res : v = Finsupp.single a (m a) := by rw [hv_eq, hva]
      refine ⟨hv_res, ?_⟩
      rw [hv_res] at heq
      ext j
      have hj := congrArg (fun z : σ →₀ ℕ ↦ z j) (heq.trans hsum.symm)
      simp only [add_apply] at hj
      omega
    have hmul_coeff : (P * Q).coeff m = P.coeff (Finsupp.single a (m a)) * Q.coeff m' := by
      rw [AddMonoidAlgebra.coeff_mul]
      simp only [Finsupp.sum]
      by_cases hmem : Finsupp.single a (m a) ∈ P.support ∧ m' ∈ Q.support
      · rw [Finset.sum_eq_single (Finsupp.single a (m a))]
        · rw [Finset.sum_eq_single m']
          · rw [ite_eq_left hsum]
          · intro u hu hne
            exact ite_eq_right fun heq ↦ hne (huniq _ hmem.1 u hu heq).2
          · intro h
            exact False.elim (h hmem.2)
        · intro v hv hne
          refine Finset.sum_eq_zero fun u hu ↦ ?_
          exact ite_eq_right fun heq ↦ hne (huniq v hv u hu heq).1
        · intro h
          exact False.elim (h hmem.1)
      · have h0 : P.coeff (Finsupp.single a (m a)) * Q.coeff m' = 0 := by
          rw [not_and_or] at hmem
          rcases hmem with h1 | h2
          · rw [notMem_support_iff.mp h1, zero_mul]
          · rw [notMem_support_iff.mp h2, mul_zero]
        rw [h0]
        refine Finset.sum_eq_zero fun v hv ↦ Finset.sum_eq_zero fun u hu ↦ ?_
        exact ite_eq_right fun heq ↦ hmem ⟨(huniq v hv u hu heq).1 ▸ hv,
          (huniq v hv u hu heq).2 ▸ hu⟩
    rw [hmul_coeff, coeff_aeval_X_single, ih m' hm'_out]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
    rw [hm'_spec j hja]

private theorem coeff_prod_aeval_X {σ R : Type*} [Fintype σ] [CommSemiring R]
    (f : σ → Polynomial R) (m : σ →₀ ℕ) :
    (∏ i : σ, Polynomial.aeval (X i : MvPolynomial σ R) (f i)).coeff m =
      ∏ i : σ, (f i).coeff (m i) :=
  coeff_prod_aeval_X_finset Finset.univ f m (fun j hj ↦ False.elim (hj (Finset.mem_univ j)))

/-- Reflection invariance of `[1, ..., 1]_p`-integrals on polynomials whose individual degrees are
all `< 2 * p - 1`. -/
theorem fpIntegral_one_aeval_one_sub {p n : ℕ} [hp : Fact p.Prime]
    {P : MvPolynomial (Fin n) (ZMod p)}
    (hdeg : ∀ m ∈ P.support, ∀ i : Fin n, m i < 2 * p - 1) :
    fpIntegral p (fun _ ↦ 1) (aeval (fun i ↦ 1 - X i) P) = fpIntegral p (fun _ ↦ 1) P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, fpIntegral_sum, fpIntegral_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_sum : (∑ i : Fin n, Finsupp.single i (m i)) = m := by
    ext i
    rw [finsupp_sum_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact False.elim (h (Finset.mem_univ i))
  have hmon : monomial m (P.coeff m) = C (P.coeff m) * ∏ i : Fin n, X i ^ m i := by
    have hprod_X : (∏ i : Fin n, (X i : MvPolynomial (Fin n) (ZMod p)) ^ m i) =
        monomial (∑ i : Fin n, Finsupp.single i (m i)) (1 : ZMod p) := by
      simp_rw [X_pow_eq_monomial, prod_monomial_one]
    rw [hprod_X, hm_sum, C_mul_monomial, mul_one]
  rw [hmon, map_mul, aeval_C, algebraMap_eq, map_prod, fpIntegral_C_mul, fpIntegral_C_mul]
  congr 1
  simp_rw [map_pow, aeval_X]
  have haeval : (∏ i : Fin n, (1 - X i : MvPolynomial (Fin n) (ZMod p)) ^ m i) =
      ∏ i : Fin n, Polynomial.aeval (X i : MvPolynomial (Fin n) (ZMod p))
        ((1 - Polynomial.X : Polynomial (ZMod p)) ^ m i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  rw [haeval, fpIntegral_def, fpIntegral_def, coeff_prod_aeval_X]
  have hfactor : ∀ i : Fin n,
      ((1 - Polynomial.X : Polynomial (ZMod p)) ^ m i).coeff (1 * p - 1) =
        if m i = p - 1 then (1 : ZMod p) else 0 := by
    intro i
    have hlt := hdeg m hm i
    simpa [PaperLib.Polynomial.fpIntegral_def] using
      PaperLib.Polynomial.fpIntegral_one_one_sub_X_pow p (m i) hlt
  have hidx : ∀ i : Fin n,
      (Finsupp.equivFunOnFinite.symm (fun _ : Fin n ↦ 1 * p - 1)) i = 1 * p - 1 := fun _ ↦ rfl
  simp_rw [hidx, hfactor]
  have hprod_ite : (∏ i : Fin n, if m i = p - 1 then (1 : ZMod p) else 0) =
      if ∀ i : Fin n, m i = p - 1 then 1 else 0 := by
    by_cases hall : ∀ i : Fin n, m i = p - 1
    · rw [ite_eq_left hall]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [ite_eq_left (hall i)]
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [ite_eq_right hi]
  rw [hprod_ite]
  have hprod_X : (∏ i : Fin n, (X i : MvPolynomial (Fin n) (ZMod p)) ^ m i) =
      monomial m 1 := by
    simp_rw [X_pow_eq_monomial, prod_monomial_one, hm_sum]
  rw [hprod_X, coeff_monomial]
  have hm_iff : Finsupp.equivFunOnFinite.symm (fun _ : Fin n ↦ 1 * p - 1) = m ↔
      ∀ i : Fin n, m i = p - 1 := by
    constructor
    · intro h i
      have hv := congrArg (fun u : Fin n →₀ ℕ ↦ u i) h.symm
      simpa using hv
    · intro h
      ext i
      simpa using (h i).symm
  by_cases hall : ∀ i : Fin n, m i = p - 1
  · rw [ite_eq_left (hm_iff.mpr hall), ite_eq_left hall]
  · rw [ite_eq_right (fun h ↦ hall (hm_iff.mp h)), ite_eq_right hall]

/-- Reflection symmetry $a \leftrightarrow b$ of `fpSelbergIntegral₁` when
$a + b + (2n - 2)c < 2p - 1$. -/
theorem fpSelbergIntegral₁_symm (p n a b c : ℕ) [hp : Fact p.Prime]
    (hhi : a + b + (2 * n - 2) * c < 2 * p - 1) :
    fpSelbergIntegral₁ p n a b c = fpSelbergIntegral₁ p n b a c := by
  rw [fpSelbergIntegral₁_def, fpSelbergIntegral_def, fpSelbergIntegral₁_def, fpSelbergIntegral_def]
  rw [← aeval_one_sub_selbergMasterPoly]
  have hhi' : b + a + (2 * n - 2) * c < 2 * p - 1 := by omega
  exact fpIntegral_one_aeval_one_sub (p := p) (fun m hm i ↦
    lt_of_le_of_lt (coord_mem_support_selbergMasterPoly_le n b a c i hm) hhi')

end SelbergIntegral

section MorrisBridge

open MvLaurentPolynomial

private theorem prod_single_one {ι M R : Type*} [AddCommMonoid M] [CommSemiring R]
    (s : Finset ι) (g : ι → M) :
    (∏ i ∈ s, (AddMonoidAlgebra.single (g i) (1 : R))) =
      AddMonoidAlgebra.single (∑ i ∈ s, g i) (1 : R) := by
  classical
  induction s using Finset.induction with
  | empty => simp [AddMonoidAlgebra.one_def]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddMonoidAlgebra.single_mul_single,
      one_mul]

private theorem constantTerm_single_neg_mul {σ R : Type*} [CommSemiring R]
    (u : σ →₀ ℤ) (f : MvLaurentPolynomial σ R) :
    constantTerm (AddMonoidAlgebra.single (-u) (1 : R) * f) = f.coeff u := by
  classical
  induction f using MvLaurentPolynomial.induction_on' with
  | h_single v r =>
    rw [AddMonoidAlgebra.single_mul_single, one_mul, constantTerm_single (σ := σ),
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have heq : -u + v = 0 ↔ v = u := by
      rw [neg_add_eq_zero, eq_comm]
    simp only [heq, eq_comm]
  | h_add p q hp hq =>
    rw [mul_add, constantTerm_add, hp, hq, AddMonoidAlgebra.coeff_add, add_apply]

private theorem coeff_toLaurentAlg_mapRange {σ R : Type*} [CommSemiring R]
    (P : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (toLaurentAlg P).coeff (m.mapRange Int.ofNat rfl) = P.coeff m := by
  classical
  induction P using _root_.MvPolynomial.induction_on' with
  | monomial s r =>
    rw [toLaurentAlg_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      _root_.MvPolynomial.coeff_monomial]
    have hinj : m.mapRange Int.ofNat rfl = s.mapRange Int.ofNat rfl ↔ m = s :=
      (Finsupp.mapRange_injective Int.ofNat rfl Nat.cast_injective).eq_iff
    simp only [hinj]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq]
    change _ = ((p : AddMonoidAlgebra R (σ →₀ ℕ)) + q).coeff m
    rw [AddMonoidAlgebra.coeff_add, add_apply]

/-- Exact integer bridge connecting the `[1, ..., 1]_p`-integral of `selbergMasterPoly` over `ℤ`
to `PaperLib.MvLaurentPolynomial.morrisPolyShift`. -/
theorem fpIntegral_one_selbergMasterPoly_int_eq (p n a b c : ℕ)
    (hp : 1 ≤ p) (hac : a + (n - 1) * c ≤ p - 1) (hlo : p - 1 ≤ a + b + (n - 1) * c) :
    (-1 : ℤ) ^ (n.choose 2 * c + n * (p - 1 - a - (n - 1) * c)) *
        fpIntegral p (fun _ ↦ 1) (selbergMasterPoly (R := ℤ) n a b c) =
      (morrisPolyShift n (a + b + (n - 1) * c + 1 - p)
        (p - 1 - a - (n - 1) * c) c).constantTerm := by
  classical
  set α := a + b + (n - 1) * c + 1 - p
  set β := p - 1 - a - (n - 1) * c
  have hαβ : α + β = b := by omega
  have hβc : β + (n - 1) * c = p - 1 - a := by omega
  let m₀ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ : Fin n ↦ 1 * p - 1)
  have hprod_XPow :
      (∏ i : Fin n, (XPow i (-((p - 1 : ℕ) : ℤ)) : MvLaurentPolynomial (Fin n) ℤ)) =
        AddMonoidAlgebra.single (-(m₀.mapRange Int.ofNat rfl)) (1 : ℤ) := by
    have hsingle : ∀ i : Fin n,
        (XPow i (-((p - 1 : ℕ) : ℤ)) : MvLaurentPolynomial (Fin n) ℤ) =
          AddMonoidAlgebra.single (Finsupp.single i (-((p - 1 : ℕ) : ℤ))) 1 := fun i ↦ XPow_def i _
    simp_rw [hsingle, prod_single_one]
    congr 1
    ext i
    rw [neg_apply, Finsupp.mapRange_apply, finsupp_sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [m₀]
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact False.elim (h (Finset.mem_univ i))
  have hpoly :
      morrisPolyShift n α β c =
        (-1 : ℤ) ^ (n.choose 2 * c + n * β) •
          ((∏ i : Fin n, (XPow i (-((p - 1 : ℕ) : ℤ)) : MvLaurentPolynomial (Fin n) ℤ)) *
            toLaurentAlg (selbergMasterPoly (R := ℤ) n a b c)) := by
    rw [morrisPolyShift_def, selbergMasterPoly_def, map_mul, map_prod, map_prod]
    congr 1
    rw [hαβ, hβc]
    have hmul :
        (∏ i : Fin n, (XPow i (-((p - 1 : ℕ) : ℤ)) : MvLaurentPolynomial (Fin n) ℤ)) *
          ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
            (MvLaurentPolynomial.X i - MvLaurentPolynomial.X j :
              MvLaurentPolynomial (Fin n) ℤ) ^ (2 * c)) *
            ∏ i : Fin n, MvLaurentPolynomial.X i ^ a * (1 - MvLaurentPolynomial.X i) ^ b) =
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
            (MvLaurentPolynomial.X i - MvLaurentPolynomial.X j :
              MvLaurentPolynomial (Fin n) ℤ) ^ (2 * c)) *
          ∏ i : Fin n, XPow i (-((p - 1 - a : ℕ) : ℤ)) * (1 - MvLaurentPolynomial.X i) ^ b := by
      rw [mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, ← XPow_natCast, ← XPow_add]
      congr 2
      have hpa : -((p - 1 : ℕ) : ℤ) + (a : ℤ) = -((p - 1 - a : ℕ) : ℤ) := by omega
      rw [hpa]
    calc
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
            (MvLaurentPolynomial.X i - MvLaurentPolynomial.X j :
              MvLaurentPolynomial (Fin n) ℤ) ^ (2 * c)) *
          ∏ i : Fin n, XPow i (-((p - 1 - a : ℕ) : ℤ)) * (1 - MvLaurentPolynomial.X i) ^ b
        = (∏ i : Fin n, (XPow i (-((p - 1 : ℕ) : ℤ)) : MvLaurentPolynomial (Fin n) ℤ)) *
            ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
              (MvLaurentPolynomial.X i - MvLaurentPolynomial.X j :
                MvLaurentPolynomial (Fin n) ℤ) ^ (2 * c)) *
              ∏ i : Fin n, MvLaurentPolynomial.X i ^ a *
                (1 - MvLaurentPolynomial.X i) ^ b) := hmul.symm
      _ = (∏ i : Fin n, (XPow i (-((p - 1 : ℕ) : ℤ)) : MvLaurentPolynomial (Fin n) ℤ)) *
            ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
              ((MvLaurentPolynomial.X i - MvLaurentPolynomial.X j) ^ (2 * c))) *
              ∏ i : Fin n, MvLaurentPolynomial.X i ^ a *
                (1 - MvLaurentPolynomial.X i) ^ b) := rfl
      _ = _ := by
          congr 2
          · refine Finset.prod_congr rfl fun i _ ↦ ?_
            simp [map_pow, map_sub, toLaurentAlg_X]
          · refine Finset.prod_congr rfl fun i _ ↦ ?_
            simp [toLaurentAlg_X]
  rw [hpoly, constantTerm_smul, zsmul_eq_mul, Int.cast_id, hprod_XPow,
    constantTerm_single_neg_mul, coeff_toLaurentAlg_mapRange, fpIntegral_def]

/-- Bridge connecting the `[1, ..., 1]_p`-integral of `selbergMasterPoly` over `ℤ` directly to
`PaperLib.MvLaurentPolynomial.morrisPoly`. -/
theorem fpIntegral_one_selbergMasterPoly_int_eq_morris (p n a b c : ℕ)
    (hp : 1 ≤ p) (hac : a + (n - 1) * c ≤ p - 1) (hlo : p - 1 ≤ a + b + (n - 1) * c) :
    (-1 : ℤ) ^ (n.choose 2 * c + n * (p - 1 - a - (n - 1) * c)) *
        fpIntegral p (fun _ ↦ 1) (selbergMasterPoly (R := ℤ) n a b c) =
      (morrisPoly n (a + b + (n - 1) * c + 1 - p) (p - 1 - a - (n - 1) * c) c).constantTerm := by
  rw [fpIntegral_one_selbergMasterPoly_int_eq p n a b c hp hac hlo, morrisPoly_eq_morrisPolyShift]

private theorem constantTerm_morrisPoly_mul_factorial_cancel (n α β γ : ℕ) :
    (morrisPoly n α β γ).constantTerm *
        (∏ j ∈ Finset.range n, (((α + j * γ)! * (β + j * γ)! : ℕ) : ℤ)) =
      ∏ j ∈ Finset.range n, (((((j + 1) * γ)! / γ ! * (α + β + j * γ)! : ℕ) : ℤ)) := by
  have hmul := constantTerm_morrisPoly_mul_factorial n α β γ
  have hcancel : ∀ j ∈ Finset.range n,
      γ ! * (((j + 1) * γ)! / γ !) = ((j + 1) * γ)! := fun j _ ↦
    Nat.mul_div_cancel' (Nat.factorial_dvd_factorial (Nat.le_mul_of_pos_left γ (Nat.succ_pos j)))
  have hL :
      (∏ j ∈ Finset.range n, ((γ ! * (α + j * γ)! * (β + j * γ)! : ℕ) : ℤ)) =
        (∏ _j ∈ Finset.range n, (γ ! : ℤ)) *
          (∏ j ∈ Finset.range n, (((α + j * γ)! * (β + j * γ)! : ℕ) : ℤ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  have hR :
      (∏ j ∈ Finset.range n, ((((j + 1) * γ)! * (α + β + j * γ)! : ℕ) : ℤ)) =
        (∏ _j ∈ Finset.range n, (γ ! : ℤ)) *
          (∏ j ∈ Finset.range n, (((((j + 1) * γ)! / γ ! * (α + β + j * γ)! : ℕ) : ℤ))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjc := congrArg (fun m : ℕ ↦ (m : ℤ)) (hcancel j hj)
    push_cast at hjc ⊢
    rw [← mul_assoc, hjc]
  have hgam_ne : (∏ _j ∈ Finset.range n, (γ ! : ℤ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    exact Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero γ)
  apply mul_left_cancel₀ hgam_ne
  calc
    (∏ _j ∈ Finset.range n, (γ ! : ℤ)) *
        ((morrisPoly n α β γ).constantTerm *
          ∏ j ∈ Finset.range n, (((α + j * γ)! * (β + j * γ)! : ℕ) : ℤ))
      = (morrisPoly n α β γ).constantTerm *
          ((∏ _j ∈ Finset.range n, (γ ! : ℤ)) *
            ∏ j ∈ Finset.range n, (((α + j * γ)! * (β + j * γ)! : ℕ) : ℤ)) := by ring
    _ = (morrisPoly n α β γ).constantTerm *
          ∏ j ∈ Finset.range n, ((γ ! * (α + j * γ)! * (β + j * γ)! : ℕ) : ℤ) := by rw [← hL]
    _ = ∏ j ∈ Finset.range n, ((((j + 1) * γ)! * (α + β + j * γ)! : ℕ) : ℤ) := hmul
    _ = (∏ _j ∈ Finset.range n, (γ ! : ℤ)) *
          ∏ j ∈ Finset.range n, (((((j + 1) * γ)! / γ ! * (α + β + j * γ)! : ℕ) : ℤ)) := hR

private theorem zmod_neg_one_pow_mul_prime (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (-1 : ZMod p) ^ (n * p) = (-1 : ZMod p) ^ n := by
  have hp_pow : (-1 : ZMod p) ^ p = -1 := by
    rcases hp.out.eq_two_or_odd' with rfl | hodd
    · rw [neg_one_sq, eq_neg_iff_add_eq_zero, one_add_one_eq_two]
      exact ZMod.natCast_self 2
    · exact hodd.neg_one_pow
  rw [mul_comm, pow_mul, hp_pow]

/-- Closed-form evaluation of the $n$-dimensional $\mathbb{F}_p$-Selberg integral over
$[1, \dots, 1]_p$: for a prime `p` and `a, b, c : ℕ` satisfying
`p - 1 ≤ a + b + (n - 1) * c` and `a + b + (2 * n - 2) * c < 2 * p - 1`,
`fpSelbergIntegral₁ p n a b c` equals
`(-1)^n * ∏ j ∈ Icc 1 n, ((j*c)!/c!) * (a+(j-1)c)! (b+(j-1)c)! / (a+b+(n+j-2)c+1-p)!`
in `ZMod p`. -/
theorem fpSelbergIntegral₁_eq (p n a b c : ℕ) [hp : Fact p.Prime]
    (hlo : p - 1 ≤ a + b + (n - 1) * c)
    (hhi : a + b + (2 * n - 2) * c < 2 * p - 1) :
    fpSelbergIntegral₁ p n a b c =
      (-1 : ZMod p) ^ n *
        ∏ j ∈ Finset.Icc 1 n,
          ((((j * c)! / c ! : ℕ) : ZMod p) *
            (((a + (j - 1) * c)! : ZMod p) * ((b + (j - 1) * c)! : ZMod p) /
              (((a + b + (n + j - 2) * c + 1 - p)! : ZMod p)))) := by
  have hp1 : 1 ≤ p := hp.out.pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  by_cases hac : p ≤ a + (n - 1) * c
  · rw [fpSelbergIntegral₁_eq_zero_of_prime_le p n a b c hn hp1 hac]
    symm
    have hn_mem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
    have hfac0 : (((a + (n - 1) * c)! : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hp.out.dvd_factorial.mpr hac)
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hn_mem ?_)
    simp [hfac0]
  · have hac_le : a + (n - 1) * c ≤ p - 1 := by omega
    set α := a + b + (n - 1) * c + 1 - p
    set β := p - 1 - a - (n - 1) * c
    have hαβ : α + β = b := by omega
    let q : ℕ → ℕ := fun j ↦ ((j + 1) * c)! / (c !)
    have hbridge := fpIntegral_one_selbergMasterPoly_int_eq_morris p n a b c hp1 hac_le hlo
    have hmorris := constantTerm_morrisPoly_mul_factorial_cancel n α β c
    have hmul_int :
        (-1 : ℤ) ^ (n.choose 2 * c + n * β) *
            fpIntegral p (fun _ ↦ 1) (selbergMasterPoly (R := ℤ) n a b c) *
            (∏ j ∈ Finset.range n, (((α + j * c)! * (β + j * c)! : ℕ) : ℤ)) =
          ∏ j ∈ Finset.range n, ((q j * (b + j * c)! : ℕ) : ℤ) := by
      rw [hbridge]
      simpa only [hαβ, q] using hmorris
    have hcast_lhs :
        ((fpIntegral p (fun _ ↦ 1) (selbergMasterPoly (R := ℤ) n a b c) : ℤ) : ZMod p) =
          fpSelbergIntegral₁ p n a b c := by
      change (Int.castRingHom (ZMod p))
          (fpIntegral p (fun _ ↦ 1) (selbergMasterPoly (R := ℤ) n a b c)) = _
      rw [map_fpIntegral, map_selbergMasterPoly, fpSelbergIntegral₁_def, fpSelbergIntegral_def]
    have hmul_zmod := congrArg (fun z : ℤ ↦ (z : ZMod p)) hmul_int
    push_cast at hmul_zmod
    rw [hcast_lhs] at hmul_zmod
    have hα_lt : ∀ j ∈ Finset.range n, α + j * c < p := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      have hj1 : j ≤ n - 1 := by omega
      have hjc : (n - 1) * c + j * c ≤ (2 * n - 2) * c := by
        have hsum : n - 1 + j ≤ 2 * n - 2 := by omega
        calc
          (n - 1) * c + j * c = (n - 1 + j) * c := by rw [Nat.add_mul]
          _ ≤ (2 * n - 2) * c := Nat.mul_le_mul_right c hsum
      omega
    have hβ_cancel : ∀ j ∈ Finset.range n,
        (((β + j * c)! : ℕ) : ZMod p) * (((a + (n - 1 - j) * c)! : ℕ) : ZMod p) =
          (-1 : ZMod p) ^ (a + (n - 1 - j) * c + 1) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hsum_j : (n - 1 - j) * c + j * c = (n - 1) * c := by
        have hsum : n - 1 - j + j = n - 1 := by omega
        rw [← Nat.add_mul, hsum]
      have hsum_eq : (a + (n - 1 - j) * c) + (β + j * c) = p - 1 := by
        calc
          a + (n - 1 - j) * c + (β + j * c)
            = a + β + ((n - 1 - j) * c + j * c) := by ring
          _ = a + β + (n - 1) * c := by rw [hsum_j]
          _ = p - 1 := by omega
      rw [mul_comm]
      exact PaperLib.ZMod.factorial_mul_factorial_eq_neg_one_pow hsum_eq
    have hmul_a := congrArg (· * ∏ j ∈ Finset.range n, (((a + (n - 1 - j) * c)! : ℕ) : ZMod p))
      hmul_zmod
    have hL_simp :
        (-1 : ZMod p) ^ (n.choose 2 * c + n * β) * fpSelbergIntegral₁ p n a b c *
            (∏ j ∈ Finset.range n, ((((α + j * c)! : ℕ) : ZMod p) *
              (((β + j * c)! : ℕ) : ZMod p))) *
            (∏ j ∈ Finset.range n, (((a + (n - 1 - j) * c)! : ℕ) : ZMod p)) =
          (-1 : ZMod p) ^ n * fpSelbergIntegral₁ p n a b c *
            ∏ j ∈ Finset.range n, (((α + j * c)! : ℕ) : ZMod p) := by
      have hprod_cancel :
          (∏ j ∈ Finset.range n, ((((α + j * c)! : ℕ) : ZMod p) *
              (((β + j * c)! : ℕ) : ZMod p))) *
            (∏ j ∈ Finset.range n, (((a + (n - 1 - j) * c)! : ℕ) : ZMod p)) =
          (∏ j ∈ Finset.range n, (((α + j * c)! : ℕ) : ZMod p)) *
            (∏ j ∈ Finset.range n, (-1 : ZMod p) ^ (a + (n - 1 - j) * c + 1)) := by
        rw [Finset.prod_mul_distrib, mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ hβ_cancel j hj
      have hpow_sum :
          (∏ j ∈ Finset.range n, (-1 : ZMod p) ^ (a + (n - 1 - j) * c + 1)) =
            (-1 : ZMod p) ^ ∑ j ∈ Finset.range n, (a + (n - 1 - j) * c + 1) := by
        rw [Finset.prod_pow_eq_pow_sum]
      have hexp_eq :
          n.choose 2 * c + n * β + ∑ j ∈ Finset.range n, (a + (n - 1 - j) * c + 1) = n * p := by
        have hsum_j :
            ∑ j ∈ Finset.range n, (a + (n - 1 - j) * c + 1) =
              n * (a + 1) + n.choose 2 * c := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
            ← Finset.sum_mul]
          rw [Finset.sum_range_reflect (fun k ↦ k) n, Finset.sum_range_id,
            ← Nat.choose_two_right]
          ring
        have h2c : n.choose 2 * c + n.choose 2 * c = n * (n - 1) * c := by
          calc
            n.choose 2 * c + n.choose 2 * c = (2 * n.choose 2) * c := by ring
            _ = n * (n - 1) * c := by rw [two_mul_choose_two]
        calc
          n.choose 2 * c + n * β + ∑ j ∈ Finset.range n, (a + (n - 1 - j) * c + 1)
            = (n.choose 2 * c + n.choose 2 * c) + n * β + n * (a + 1) := by rw [hsum_j]; ring
          _ = n * ((n - 1) * c) + n * (β + (a + 1)) := by rw [h2c]; ring
          _ = n * ((n - 1) * c + (β + a + 1)) := by rw [← mul_add]; ring
          _ = n * p := by
              congr 1
              omega
      calc
        (-1 : ZMod p) ^ (n.choose 2 * c + n * β) * fpSelbergIntegral₁ p n a b c *
              (∏ j ∈ Finset.range n, ((((α + j * c)! : ℕ) : ZMod p) *
                (((β + j * c)! : ℕ) : ZMod p))) *
              (∏ j ∈ Finset.range n, (((a + (n - 1 - j) * c)! : ℕ) : ZMod p))
          = (-1 : ZMod p) ^ (n.choose 2 * c + n * β) * fpSelbergIntegral₁ p n a b c *
              ((∏ j ∈ Finset.range n, (((α + j * c)! : ℕ) : ZMod p)) *
                ∏ j ∈ Finset.range n, (-1 : ZMod p) ^ (a + (n - 1 - j) * c + 1)) := by
              rw [mul_assoc (_ * _), hprod_cancel]
        _ = ((-1 : ZMod p) ^ (n.choose 2 * c + n * β) *
                (-1 : ZMod p) ^ ∑ j ∈ Finset.range n, (a + (n - 1 - j) * c + 1)) *
              fpSelbergIntegral₁ p n a b c *
              ∏ j ∈ Finset.range n, (((α + j * c)! : ℕ) : ZMod p) := by
              rw [hpow_sum]; ring
        _ = (-1 : ZMod p) ^ n * fpSelbergIntegral₁ p n a b c *
              ∏ j ∈ Finset.range n, (((α + j * c)! : ℕ) : ZMod p) := by
              rw [← pow_add, hexp_eq, zmod_neg_one_pow_mul_prime]
    have hR_simp :
        (∏ j ∈ Finset.range n, ((q j : ZMod p) * (((b + j * c)! : ℕ) : ZMod p))) *
            (∏ j ∈ Finset.range n, (((a + (n - 1 - j) * c)! : ℕ) : ZMod p)) =
          ∏ j ∈ Finset.range n,
            ((q j : ZMod p) *
              ((((a + j * c)! : ℕ) : ZMod p) * (((b + j * c)! : ℕ) : ZMod p))) := by
      have href :
          (∏ j ∈ Finset.range n, (((a + (n - 1 - j) * c)! : ℕ) : ZMod p)) =
            ∏ j ∈ Finset.range n, (((a + j * c)! : ℕ) : ZMod p) :=
        Finset.prod_range_reflect (fun j ↦ (((a + j * c)! : ℕ) : ZMod p)) n
      rw [href, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ by ring
    rw [hL_simp, hR_simp] at hmul_a
    have hden_ne : (∏ j ∈ Finset.range n, (((α + j * c)! : ℕ) : ZMod p)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      exact PaperLib.ZMod.factorial_cast_ne_zero_of_lt (hα_lt j hj)
    have hdiv :
        (-1 : ZMod p) ^ n * fpSelbergIntegral₁ p n a b c =
          (∏ j ∈ Finset.range n,
            ((q j : ZMod p) *
              ((((a + j * c)! : ℕ) : ZMod p) * (((b + j * c)! : ℕ) : ZMod p)))) /
            (∏ j ∈ Finset.range n, (((α + j * c)! : ℕ) : ZMod p)) :=
      (eq_div_iff hden_ne).mpr hmul_a
    have hsign :
        fpSelbergIntegral₁ p n a b c =
          (-1 : ZMod p) ^ n *
            ((∏ j ∈ Finset.range n,
              ((q j : ZMod p) *
                ((((a + j * c)! : ℕ) : ZMod p) * (((b + j * c)! : ℕ) : ZMod p)))) /
              (∏ j ∈ Finset.range n, (((α + j * c)! : ℕ) : ZMod p))) := by
      calc
        fpSelbergIntegral₁ p n a b c
          = ((-1 : ZMod p) ^ n * (-1 : ZMod p) ^ n) * fpSelbergIntegral₁ p n a b c := by
              rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
        _ = (-1 : ZMod p) ^ n * ((-1 : ZMod p) ^ n * fpSelbergIntegral₁ p n a b c) := by ring
        _ = _ := by rw [hdiv]
    rw [hsign]
    congr 1
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      exact Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
    · intro k₁ _ k₂ _ heq
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      rw [Finset.mem_range] at hk
      have hα_eq : a + b + (n + (k + 1) - 2) * c + 1 - p = α + k * c := by
        have hk1 : n + (k + 1) - 2 = n - 1 + k := by omega
        rw [hk1, Nat.add_mul]
        dsimp only [α]
        omega
      simp only [Nat.add_sub_cancel, hα_eq, q]
      ring

/-- $2$-dimensional specialization of `PaperLib.MvPolynomial.fpSelbergIntegral₁_eq`: for a prime `p`
and
`p - 1 ≤ a + b + c`, `a + b + 2 * c < 2 * p - 1`,
`fpSelbergIntegral₁ p 2 a b c` equals
`((2c)! / c!) * a! (a + c)! b! (b + c)! / ((a + b + c + 1 - p)! (a + b + 2c + 1 - p)!)`
in `ZMod p`. -/
theorem fpSelbergIntegral₁_two_eq (p a b c : ℕ) [hp : Fact p.Prime]
    (hlo : p - 1 ≤ a + b + c) (hhi : a + b + 2 * c < 2 * p - 1) :
    fpSelbergIntegral₁ p 2 a b c =
      (((2 * c)! / c ! : ℕ) : ZMod p) *
        ((((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) *
            ((b ! : ℕ) : ZMod p) * (((b + c)! : ℕ) : ZMod p)) /
          ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
            (((a + b + 2 * c + 1 - p)! : ℕ) : ZMod p))) := by
  have hmain := fpSelbergIntegral₁_eq p 2 a b c (by simpa using hlo) (by simpa using hhi)
  have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  rw [hmain, hIcc, Finset.prod_pair (by decide)]
  have h1c : c ! / c ! = 1 := Nat.div_self (Nat.factorial_pos c)
  have h1 : 2 + 1 - 2 = 1 := rfl
  have h2 : 2 + 2 - 2 = 2 := rfl
  simp only [neg_one_sq, one_mul, Nat.sub_self, zero_mul, add_zero, h1, h2, h1c, Nat.cast_one]
  ring

end MorrisBridge

section Examples

example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    fpSelbergIntegral₁ 5 2 1 2 1 = 3 := by
  intro _
  rw [fpSelbergIntegral₁_two_eq 5 1 2 1 (by decide) (by decide)]
  norm_num [Nat.factorial]; decide

example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    fpSelbergIntegral₁ 5 2 1 3 2 = 0 := by
  intro _
  rw [fpSelbergIntegral₁_two_eq 5 1 3 2 (by decide) (by decide)]
  norm_num [Nat.factorial]; decide

example :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    fpSelbergIntegral₁ 7 3 0 0 3 = 0 := by
  intro _
  rw [fpSelbergIntegral₁_eq 7 3 0 0 3 (by decide) (by decide)]
  have hIcc : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  rw [hIcc, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  have h0 : (((3 * 3)! / 3 ! : ℕ) : ZMod 7) = 0 := by
    norm_num [Nat.factorial]; decide
  simp [h0]

example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    fpSelbergIntegral₁ 5 3 1 1 1 = 1 := by
  intro _
  rw [fpSelbergIntegral₁_eq 5 3 1 1 1 (by decide) (by decide)]
  have hIcc : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  rw [hIcc, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
  norm_num [Nat.factorial]
  rw [show (36 : ZMod 5) / 2 = 3 by rw [div_eq_iff (by decide)]; decide]
  decide

end Examples

end

end PaperLib.MvPolynomial
