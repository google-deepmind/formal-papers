module

public import PaperLib.Combinatorics.Enumerative.MorrisIdentity.Basic
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Order.Group.Int
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Dyson's Constant Term Identity via Good's Lagrange Interpolation Proof

This module defines the Dyson multivariate Laurent polynomial
`PaperLib.MvLaurentPolynomial.dysonPoly n a` and proves Dyson's constant term identity: the
constant term of
$$\prod_{j=0}^{n-1} \prod_{k \ne j} (1 - x_j x_k^{-1})^{a_j}$$
is the multinomial coefficient $\binom{\sum_j a_j}{a_0, \dots, a_{n-1}}$.

The proof follows Good's short proof: when some $a_i = 0$, the variable $x_i$ appears only with
nonpositive exponents, so `PaperLib.MvLaurentPolynomial.killVar i` collapses the constant term to
`n - 1` variables; when all $a_i \ge 1$, evaluating the Lagrange interpolation sum
`Lagrange.sum_basis` at $T = 0$ in `FractionRing (PaperLib.MvLaurentPolynomial (Fin n) ℤ)` yields
Good's identity and the recursion
`dysonPoly n a = ∑ i, dysonPoly n (Function.update a i (a i - 1))`.

## Main definitions

- `PaperLib.MvLaurentPolynomial.dysonPoly`: the Dyson multivariate Laurent polynomial in `n`
  variables with exponent tuple `a : Fin n → ℕ`.

## Main results

- `PaperLib.MvLaurentPolynomial.dysonPoly_def`, `PaperLib.MvLaurentPolynomial.dysonPoly_zero`,
  `PaperLib.MvLaurentPolynomial.dysonPoly_one`,
  `PaperLib.MvLaurentPolynomial.dysonPoly_fun_zero`: definition and base-case evaluations.
- `PaperLib.MvLaurentPolynomial.dysonPoly_totalDeg_zero`,
  `PaperLib.MvLaurentPolynomial.renameEquiv_dysonPoly`: total-degree homogeneity and permutation
  covariance.
- `PaperLib.MvLaurentPolynomial.dysonPoly_eq_sum_update`,
  `PaperLib.MvLaurentPolynomial.constantTerm_dysonPoly`: Good's recursive Laurent polynomial
  identity and Dyson's constant term theorem.

## References

- F. J. Dyson, *Statistical Theory of the Energy Levels of Complex Systems. I*,
  J. Math. Phys. 3 (1962), no. 1, 140–156. DOI: 10.1063/1.1703773.
- J. Gunson, *Proof of a Conjecture by Dyson in the Statistical Theory of Energy Levels*,
  J. Math. Phys. 3 (1962), no. 4, 752–753. DOI: 10.1063/1.1724277.
- K. G. Wilson, *Proof of a Conjecture by Dyson*,
  J. Math. Phys. 3 (1962), no. 5, 1040–1043. DOI: 10.1063/1.1724291.
- I. J. Good, *Short Proof of a Conjecture by Dyson*,
  J. Math. Phys. 11 (1970), no. 6, 1884. DOI: 10.1063/1.1665339.
- L. Comtet, *Advanced Combinatorics*,
  Springer, 1974. DOI: 10.1007/978-94-010-2196-8.
- G. Gasper and M. Rahman, *Basic Hypergeometric Series*,
  Cambridge University Press, 2004. DOI: 10.1017/cbo9780511526251.
* Alexander Varchenko, *Notes on $2D$ $\mathbb F_p$-Selberg integrals*, arXiv:2409.08442 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open AddMonoidAlgebra
open Finsupp hiding single mapDomain
open scoped Nat

noncomputable section

namespace PaperLib.MvLaurentPolynomial

/-- The Dyson multivariate Laurent polynomial in `n` variables with exponent tuple `a : Fin n → ℕ`:
`∏ j, ∏ k ≠ j, (1 - X j * XInv k) ^ a j`. -/
def dysonPoly (n : ℕ) (a : Fin n → ℕ) : MvLaurentPolynomial (Fin n) ℤ :=
  ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (· ≠ j), (1 - X j * XInv k) ^ a j

/-- Definitional unfolding of `dysonPoly`. -/
theorem dysonPoly_def (n : ℕ) (a : Fin n → ℕ) :
    dysonPoly n a =
      ∏ j : Fin n, ∏ k ∈ Finset.univ.filter (· ≠ j), (1 - X j * XInv k) ^ a j :=
  by rfl

@[simp]
theorem dysonPoly_zero (a : Fin 0 → ℕ) : dysonPoly 0 a = 1 := by
  rw [dysonPoly_def]
  rfl

@[simp]
theorem dysonPoly_one (a : Fin 1 → ℕ) : dysonPoly 1 a = 1 := by
  rw [dysonPoly_def]
  apply Finset.prod_eq_one
  intro j _
  have hempty : Finset.univ.filter (fun k : Fin 1 ↦ k ≠ j) = ∅ := by
    ext k
    simp [Subsingleton.elim k j]
  rw [hempty, Finset.prod_empty]

@[simp]
theorem dysonPoly_fun_zero (n : ℕ) : dysonPoly n 0 = 1 := by
  rw [dysonPoly_def]
  apply Finset.prod_eq_one
  intro j _
  apply Finset.prod_eq_one
  intro k _
  simp

private theorem X_mul_XInv_eq_single {σ R : Type*} [Semiring R] (j k : σ) :
    (X j : MvLaurentPolynomial σ R) * XInv k =
      single (Finsupp.single j 1 + Finsupp.single k (-1)) 1 := by
  rw [X_def, XInv_def, single_mul_single, one_mul]

private theorem mem_support_one_sub_X_mul_XInv {σ : Type*} (j k : σ) {u : σ →₀ ℤ}
    (hu : u ∈ (1 - X j * XInv k : MvLaurentPolynomial σ ℤ).coeff.support) :
    u = 0 ∨ u = Finsupp.single j 1 + Finsupp.single k (-1) := by
  classical
  rw [sub_eq_add_neg, coeff_add, coeff_neg] at hu
  rcases Finset.mem_union.mp (Finsupp.support_add hu) with h1 | h2
  · rw [one_def, coeff_single] at h1
    have h1' := Finsupp.support_single_subset h1
    rw [Finset.mem_singleton] at h1'
    exact Or.inl h1'
  · rw [Finsupp.support_neg, X_mul_XInv_eq_single, coeff_single] at h2
    have h2' := Finsupp.support_single_subset h2
    rw [Finset.mem_singleton] at h2'
    exact Or.inr h2'

/-- Every monomial in the support of `dysonPoly n a` has total degree `0`. -/
theorem dysonPoly_totalDeg_zero (n : ℕ) (a : Fin n → ℕ) {m : Fin n →₀ ℤ}
    (hm : m ∈ (dysonPoly n a).coeff.support) : totalDeg m = 0 := by
  rw [dysonPoly_def] at hm
  refine mem_support_prod_of_forall (fun u ↦ totalDeg u = 0) totalDeg_zero
    (fun x y hx hy ↦ by rw [totalDeg_add, hx, hy, zero_add]) Finset.univ _ (fun j _ u hu ↦ ?_) hm
  refine mem_support_prod_of_forall (fun u ↦ totalDeg u = 0) totalDeg_zero
    (fun x y hx hy ↦ by rw [totalDeg_add, hx, hy, zero_add]) _ _ (fun k _ v hv ↦ ?_) hu
  refine mem_support_pow_of_forall (fun u ↦ totalDeg u = 0) totalDeg_zero
    (fun x y hx hy ↦ by rw [totalDeg_add, hx, hy, zero_add]) (fun w hw ↦ ?_) (a j) hv
  rcases mem_support_one_sub_X_mul_XInv j k hw with rfl | rfl
  · exact totalDeg_zero
  · rw [totalDeg_add, totalDeg_single, totalDeg_single, add_neg_cancel]

/-- Variable permutation `e` transforms `dysonPoly n a` to `dysonPoly n (a ∘ e.symm)`. -/
theorem renameEquiv_dysonPoly {n : ℕ} (e : Fin n ≃ Fin n) (a : Fin n → ℕ) :
    renameEquiv e (dysonPoly n a) = dysonPoly n (a ∘ e.symm) := by
  rw [dysonPoly_def, dysonPoly_def, map_prod]
  refine Finset.prod_equiv e (by simp) fun j _ ↦ ?_
  simp only [map_prod, map_pow, map_sub, map_one, map_mul, renameEquiv_X, renameEquiv_XInv,
    Function.comp_apply, Equiv.symm_apply_apply]
  refine Finset.prod_equiv e (by simp) fun k _ ↦ rfl

private theorem mem_support_X_nonpos_of_ne {σ : Type*} (i : σ) {j : σ} (hji : j ≠ i)
    {w : σ →₀ ℤ} (hw : w ∈ (X j : MvLaurentPolynomial σ ℤ).coeff.support) : w i ≤ 0 := by
  classical
  rw [X_def, coeff_single] at hw
  have hw0 := Finsupp.support_single_subset hw
  rw [Finset.mem_singleton] at hw0
  subst hw0
  rw [Finsupp.single_apply, ite_eq_right hji.symm]

private theorem mem_support_XInv_nonpos {σ : Type*} (i k : σ)
    {w : σ →₀ ℤ} (hw : w ∈ (XInv k : MvLaurentPolynomial σ ℤ).coeff.support) : w i ≤ 0 := by
  classical
  rw [XInv_def, coeff_single] at hw
  have hw0 := Finsupp.support_single_subset hw
  rw [Finset.mem_singleton] at hw0
  subst hw0
  rw [Finsupp.single_apply]
  split_ifs <;> omega

private theorem one_sub_X_mul_XInv_nonpos_of_ne {σ : Type*} (i : σ) {j : σ} (hji : j ≠ i)
    (k : σ) {u : σ →₀ ℤ}
    (hu : u ∈ (1 - X j * XInv k : MvLaurentPolynomial σ ℤ).coeff.support) : u i ≤ 0 := by
  classical
  rcases mem_support_one_sub_X_mul_XInv j k hu with rfl | rfl
  · simp
  · rw [add_apply, Finsupp.single_apply, ite_eq_right hji.symm, zero_add,
      Finsupp.single_apply]
    split_ifs <;> omega

private theorem killVar_dysonPoly_of_eq_zero {m : ℕ} (i : Fin (m + 1)) (a : Fin (m + 1) → ℕ)
    (hi : a i = 0) :
    killVar i (dysonPoly (m + 1) a) = rename i.succAbove (dysonPoly m (a ∘ i.succAbove)) := by
  rw [dysonPoly_def, Fin.prod_univ_succAbove _ i]
  have hi_prod : (∏ k ∈ Finset.univ.filter (· ≠ i), (1 - X i * XInv k) ^ a i :
      MvLaurentPolynomial (Fin (m + 1)) ℤ) = 1 := by
    apply Finset.prod_eq_one
    intro k _
    rw [hi, pow_zero]
  rw [hi_prod, one_mul]
  have hnonpos : ∀ j : Fin m, ∀ u ∈ (∏ k ∈ Finset.univ.filter (· ≠ i.succAbove j),
      (1 - X (i.succAbove j) * XInv k) ^ a (i.succAbove j) :
        MvLaurentPolynomial (Fin (m + 1)) ℤ).coeff.support, u i ≤ 0 := by
    intro j u hu
    refine mem_support_prod_of_forall (fun v ↦ v i ≤ 0) (by simp)
      (fun x y hx hy ↦ by rw [add_apply]; omega) _ _ (fun k _ v hv ↦ ?_) hu
    exact mem_support_pow_of_forall (fun v ↦ v i ≤ 0) (by simp)
      (fun x y hx hy ↦ by rw [add_apply]; omega)
      (fun w hw ↦ one_sub_X_mul_XInv_nonpos_of_ne i (Fin.succAbove_ne i j) k hw)
      (a (i.succAbove j)) hv
  rw [killVar_prod_of_nonpos i Finset.univ _ (fun j _ ↦ hnonpos j),
    dysonPoly_def, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [killVar_prod_of_nonpos i _ _ (fun k _ u hu ↦
    mem_support_pow_of_forall (fun v ↦ v i ≤ 0) (by simp)
      (fun x y hx hy ↦ by rw [add_apply]; omega)
      (fun w hw ↦ one_sub_X_mul_XInv_nonpos_of_ne i (Fin.succAbove_ne i j) k hw)
      (a (i.succAbove j)) hu)]
  have hfilt : Finset.univ.filter (· ≠ i.succAbove j) =
      insert i ((Finset.univ.filter (· ≠ j)).map i.succAboveEmb) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
      Fin.coe_succAboveEmb]
    constructor
    · intro hne
      rcases eq_or_ne x i with rfl | hxi
      · exact Or.inl rfl
      · obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hxi
        exact Or.inr ⟨y, fun hy ↦ hne (congrArg i.succAbove hy), rfl⟩
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · exact (Fin.succAbove_ne x j).symm
      · exact fun h ↦ hy (Fin.succAbove_right_injective h)
  have hi_notMem : i ∉ (Finset.univ.filter (· ≠ j)).map i.succAboveEmb := by
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.coe_succAboveEmb, not_exists, not_and]
    intro y _ hy
    exact Fin.succAbove_ne i y hy
  rw [hfilt, Finset.prod_insert hi_notMem]
  have hkill_i : killVar i ((1 - X (i.succAbove j) * XInv i :
      MvLaurentPolynomial (Fin (m + 1)) ℤ) ^ a (i.succAbove j)) = 1 := by
    rw [killVar_pow_of_nonpos i (fun w hw ↦
      one_sub_X_mul_XInv_nonpos_of_ne i (Fin.succAbove_ne i j) i hw),
      map_sub, killVar_one, killVar_mul_of_nonpos i
        (fun w hw ↦ mem_support_X_nonpos_of_ne i (Fin.succAbove_ne i j) hw)
        (fun w hw ↦ mem_support_XInv_nonpos i i hw),
      killVar_XInv_self, mul_zero, sub_zero, one_pow]
  rw [hkill_i, one_mul, Finset.prod_map, map_prod]
  apply Finset.prod_congr rfl
  intro k _
  simp only [Fin.coe_succAboveEmb]
  have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
  rw [killVar_pow_of_nonpos i (fun w hw ↦
    one_sub_X_mul_XInv_nonpos_of_ne i (Fin.succAbove_ne i j) (i.succAbove k) hw),
    map_sub, killVar_one, killVar_mul_of_nonpos i
      (fun w hw ↦ mem_support_X_nonpos_of_ne i (Fin.succAbove_ne i j) hw)
      (fun w hw ↦ mem_support_XInv_nonpos i (i.succAbove k) hw),
    killVar_X_of_ne (Fin.succAbove_ne i j), killVar_XInv_of_ne hne,
    map_pow, map_sub, map_one, map_mul, rename_X, rename_XInv, Function.comp_apply]

private theorem constantTerm_dysonPoly_of_eq_zero {m : ℕ} (i : Fin (m + 1)) (a : Fin (m + 1) → ℕ)
    (hi : a i = 0) :
    (dysonPoly (m + 1) a).constantTerm = (dysonPoly m (a ∘ i.succAbove)).constantTerm := by
  rw [← constantTerm_killVar i, killVar_dysonPoly_of_eq_zero i a hi,
    constantTerm_rename_of_injective (Fin.succAbove_right_injective)]

private theorem multinomial_univ_succAbove_of_eq_zero {m : ℕ} (i : Fin (m + 1))
    (a : Fin (m + 1) → ℕ) (hi : a i = 0) :
    Nat.multinomial Finset.univ a = Nat.multinomial Finset.univ (a ∘ i.succAbove) := by
  simp only [Nat.multinomial]
  rw [Fin.sum_univ_succAbove a i, hi, zero_add,
    Fin.prod_univ_succAbove (fun j ↦ (a j)!) i, hi, Nat.factorial_zero, one_mul]
  rfl

private theorem one_sub_X_mul_XInv_ne_zero {n : ℕ} {i k : Fin n} (hki : k ≠ i) :
    (1 - X i * XInv k : MvLaurentPolynomial (Fin n) ℤ) ≠ 0 := by
  intro h0
  have hct : (1 - X i * XInv k : MvLaurentPolynomial (Fin n) ℤ).constantTerm = 0 := by
    rw [h0, constantTerm_zero]
  rw [constantTerm_sub, constantTerm_one, X_mul_XInv_eq_single] at hct
  change 1 - constantTerm (single (Finsupp.single i 1 + Finsupp.single k (-1)) (1 : ℤ) :
    MvLaurentPolynomial (Fin n) ℤ) = 0 at hct
  rw [constantTerm_single] at hct
  have hne0 : Finsupp.single i (1 : ℤ) + Finsupp.single k (-1) ≠ 0 := by
    intro heq
    have hval := DFunLike.congr_fun heq i
    rw [add_apply, Finsupp.single_eq_same, Finsupp.single_apply, ite_eq_right hki.symm,
      add_zero, zero_apply] at hval
    exact one_ne_zero hval
  rw [ite_eq_right hne0, sub_zero] at hct
  exact one_ne_zero hct

private theorem dysonPoly_eq_prod_erase_mul_update {n : ℕ} (a : Fin n → ℕ) (i : Fin n)
    (hi : 0 < a i) :
    (∏ k ∈ Finset.univ.erase i, (1 - X i * XInv k : MvLaurentPolynomial (Fin n) ℤ)) *
        dysonPoly n (Function.update a i (a i - 1)) = dysonPoly n a := by
  rw [dysonPoly_def, dysonPoly_def]
  have hsplit : ∀ f : Fin n → MvLaurentPolynomial (Fin n) ℤ,
      ∏ j : Fin n, f j = f i * ∏ j ∈ Finset.univ.erase i, f j := fun f ↦ by
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  rw [hsplit, hsplit]
  have hfilt : Finset.univ.filter (· ≠ i) = Finset.univ.erase i := by
    ext k
    simp [Finset.mem_erase, ne_comm]
  have h1 : (∏ k ∈ Finset.univ.erase i, (1 - X i * XInv k : MvLaurentPolynomial (Fin n) ℤ)) *
      (∏ k ∈ Finset.univ.filter (· ≠ i),
        (1 - X i * XInv k : MvLaurentPolynomial (Fin n) ℤ) ^ Function.update a i (a i - 1) i) =
      ∏ k ∈ Finset.univ.filter (· ≠ i),
        (1 - X i * XInv k : MvLaurentPolynomial (Fin n) ℤ) ^ a i := by
    rw [hfilt, Function.update_self, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    rw [← pow_succ', Nat.sub_add_cancel hi]
  have h2 : ∏ j ∈ Finset.univ.erase i, ∏ k ∈ Finset.univ.filter (· ≠ j),
        (1 - X j * XInv k : MvLaurentPolynomial (Fin n) ℤ) ^ Function.update a i (a i - 1) j =
      ∏ j ∈ Finset.univ.erase i, ∏ k ∈ Finset.univ.filter (· ≠ j),
        (1 - X j * XInv k : MvLaurentPolynomial (Fin n) ℤ) ^ a j := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← mul_assoc, h1, h2]

/-- Good's recursive Laurent polynomial identity: whenever `n > 0` and every exponent `a i` is
positive, `dysonPoly n a = ∑ i, dysonPoly n (Function.update a i (a i - 1))`. -/
theorem dysonPoly_eq_sum_update {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ) (ha : ∀ i, 0 < a i) :
    dysonPoly n a = ∑ i : Fin n, dysonPoly n (Function.update a i (a i - 1)) := by
  let F := FractionRing (MvLaurentPolynomial (Fin n) ℤ)
  let ι : MvLaurentPolynomial (Fin n) ℤ →+* F :=
    algebraMap (MvLaurentPolynomial (Fin n) ℤ) F
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  let v : Fin n → F := fun i ↦ ι (X i)
  have hvinj : Set.InjOn v (Finset.univ : Finset (Fin n)) := fun i _ j _ hij ↦
    X_injective (hinj hij)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hlag : ∑ i : Fin n, Lagrange.basis Finset.univ v i = 1 :=
    Lagrange.sum_basis hvinj hne
  have heval := congr_arg (Polynomial.eval (0 : F)) hlag
  rw [Polynomial.eval_finsetSum, Polynomial.eval_one] at heval
  have hbasis_eval : ∀ i : Fin n,
      (Lagrange.basis Finset.univ v i).eval 0 =
        ∏ k ∈ Finset.univ.erase i, (ι (1 - X i * XInv k))⁻¹ := by
    intro i
    rw [Lagrange.basis, Polynomial.eval_prod]
    apply Finset.prod_congr rfl
    intro k hk
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    rw [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    have hvk0 : v k ≠ 0 := by
      intro h0
      have hxk : (X k : MvLaurentPolynomial (Fin n) ℤ) = 0 := hinj (h0.trans (map_zero ι).symm)
      exact (isUnit_X k).ne_zero hxk
    have hvik : v i - v k ≠ 0 := sub_ne_zero.mpr fun h ↦ hki (hvinj (Finset.mem_univ _)
      (Finset.mem_univ _) h).symm
    have hinv : ι (XInv k) = (v k)⁻¹ := by
      apply mul_left_cancel₀ hvk0
      rw [← map_mul, X_mul_XInv, map_one, mul_inv_cancel₀ hvk0]
    rw [map_sub, map_one, map_mul, hinv]
    change (v i - v k)⁻¹ * -v k = (1 - v i * (v k)⁻¹)⁻¹
    symm
    apply inv_eq_of_mul_eq_one_right
    field_simp
    ring
  simp_rw [hbasis_eval] at heval
  apply hinj
  rw [map_sum]
  calc
    ι (dysonPoly n a) = 1 * ι (dysonPoly n a) := (one_mul _).symm
    _ = (∑ i : Fin n, ∏ k ∈ Finset.univ.erase i, (ι (1 - X i * XInv k))⁻¹) * ι (dysonPoly n a) := by
          rw [← heval]
    _ = ∑ i : Fin n,
          (∏ k ∈ Finset.univ.erase i, (ι (1 - X i * XInv k))⁻¹) * ι (dysonPoly n a) :=
          Finset.sum_mul _ _ _
    _ = ∑ i : Fin n, ι (dysonPoly n (Function.update a i (a i - 1))) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← dysonPoly_eq_prod_erase_mul_update a i (ha i), map_mul, map_prod, ← mul_assoc]
          have hcancel : (∏ k ∈ Finset.univ.erase i, (ι (1 - X i * XInv k))⁻¹) *
              (∏ k ∈ Finset.univ.erase i, ι (1 - X i * XInv k)) = 1 := by
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_eq_one
            intro k hk
            apply inv_mul_cancel₀
            intro h0
            exact one_sub_X_mul_XInv_ne_zero (Finset.ne_of_mem_erase hk)
              (hinj (h0.trans (map_zero ι).symm))
          rw [hcancel, one_mul]

private theorem multinomial_univ_eq_sum_update {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) :
    Nat.multinomial Finset.univ a =
      ∑ i : Fin n, Nat.multinomial Finset.univ (Function.update a i (a i - 1)) := by
  have hprod_pos : 0 < ∏ j : Fin n, (a j)! :=
    Finset.prod_pos fun j _ ↦ Nat.factorial_pos (a j)
  apply Nat.mul_left_cancel hprod_pos
  rw [Nat.multinomial_spec, Finset.mul_sum]
  have hsum_pos : 0 < ∑ j : Fin n, a j := by
    have h0 : Fin n := ⟨0, hn⟩
    exact Finset.sum_pos' (fun j _ ↦ Nat.zero_le _) ⟨h0, Finset.mem_univ _, ha h0⟩
  have hterm : ∀ i : Fin n,
      (∏ j : Fin n, (a j)!) * Nat.multinomial Finset.univ (Function.update a i (a i - 1)) =
        a i * (∑ j : Fin n, a j - 1)! := by
    intro i
    have hfac : ∏ j : Fin n, (a j)! =
        a i * ∏ j : Fin n, (Function.update a i (a i - 1) j)! := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (a j)!) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ (Function.update a i (a i - 1) j)!)
          (Finset.mem_univ i), Function.update_self]
      have hrest : ∏ j ∈ Finset.univ.erase i, (Function.update a i (a i - 1) j)! =
          ∏ j ∈ Finset.univ.erase i, (a j)! := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest, ← mul_assoc, ← Nat.mul_factorial_pred (ha i).ne']
    have hsum : ∑ j : Fin n, Function.update a i (a i - 1) j = (∑ j : Fin n, a j) - 1 := by
      rw [← Finset.add_sum_erase Finset.univ (Function.update a i (a i - 1)) (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ a (Finset.mem_univ i), Function.update_self]
      have hrest : ∑ j ∈ Finset.univ.erase i, Function.update a i (a i - 1) j =
          ∑ j ∈ Finset.univ.erase i, a j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest]
      have hi_le : 1 ≤ a i := ha i
      omega
    rw [hfac, mul_assoc, Nat.multinomial_spec, hsum]
  symm
  calc
    ∑ i : Fin n, (∏ j : Fin n, (a j)!) *
        Nat.multinomial Finset.univ (Function.update a i (a i - 1)) =
      ∑ i : Fin n, a i * (∑ j : Fin n, a j - 1)! := Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = (∑ i : Fin n, a i) * (∑ j : Fin n, a j - 1)! := (Finset.sum_mul _ _ _).symm
    _ = (∑ j : Fin n, a j)! := Nat.mul_factorial_pred hsum_pos.ne'

private theorem constantTerm_dysonPoly_aux :
    ∀ (n S : ℕ) (a : Fin n → ℕ),
      ∑ i : Fin n, a i = S → (dysonPoly n a).constantTerm = (Nat.multinomial Finset.univ a : ℤ)
  | 0, _, a, _ => by
    have hm : Nat.multinomial (Finset.univ : Finset (Fin 0)) a = 1 := by
      simp [Nat.multinomial]
    rw [dysonPoly_zero, constantTerm_one, hm, Nat.cast_one]
  | m + 1, S, a, hS => by
    induction S using Nat.strong_induction_on generalizing a with
    | ind S ih =>
      by_cases hpos : ∀ i, 0 < a i
      · have hSpos : 0 < S := by
          rw [← hS]
          exact Finset.sum_pos' (fun j _ ↦ Nat.zero_le _) ⟨0, Finset.mem_univ _, hpos 0⟩
        rw [dysonPoly_eq_sum_update (Nat.succ_pos m) a hpos, constantTerm_sum,
          multinomial_univ_eq_sum_update (Nat.succ_pos m) a hpos, Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hsum_upd : ∑ j : Fin (m + 1), Function.update a i (a i - 1) j = S - 1 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
          have hrest : ∑ j ∈ Finset.univ.erase i, Function.update a i (a i - 1) j =
              ∑ j ∈ Finset.univ.erase i, a j := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          have hS' : a i + ∑ j ∈ Finset.univ.erase i, a j = S := by
            rw [Finset.add_sum_erase Finset.univ a (Finset.mem_univ i), hS]
          rw [hrest, ← hS']
          have hi1 : 1 ≤ a i := hpos i
          omega
        exact ih (S - 1) (Nat.sub_lt hSpos Nat.one_pos) (Function.update a i (a i - 1)) hsum_upd
      · push Not at hpos
        obtain ⟨i, hi⟩ := hpos
        have hi0 : a i = 0 := Nat.eq_zero_of_le_zero hi
        rw [constantTerm_dysonPoly_of_eq_zero i a hi0,
          multinomial_univ_succAbove_of_eq_zero i a hi0]
        exact constantTerm_dysonPoly_aux m (∑ j : Fin m, a (i.succAbove j)) (a ∘ i.succAbove) rfl

/-- **Dyson's constant term theorem**: the constant term of
`∏ j, ∏ k ≠ j, (1 - x_j x_k⁻¹) ^ a j` equals the multinomial coefficient
`Nat.multinomial Finset.univ a`. -/
theorem constantTerm_dysonPoly (n : ℕ) (a : Fin n → ℕ) :
    (dysonPoly n a).constantTerm = (Nat.multinomial Finset.univ a : ℤ) :=
  constantTerm_dysonPoly_aux n (∑ i : Fin n, a i) a rfl

end PaperLib.MvLaurentPolynomial
