module

public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling

import PaperLib.Combinatorics.Enumerative.AssociatedStirling
import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Touchard Polynomials, Real-Rootedness, and Newton--Stirling Inequalities

This module develops Touchard (exponential/single-variable Bell) polynomials
$P_n(X) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} X^k$ over arbitrary semirings, proves
Harper's theorem that $P_n(X) \in \mathbb{R}[X]$ splits completely over $\mathbb{R}$ with $n$
simple nonpositive real roots, establishes Newton's ultra-log-concavity inequalities for
real-rooted polynomials in $\mathbb{R}[X]$ with nonnegative coefficients, and deduces
ultra-log-concavity, global row log-concavity, and Csikvári's adjacent-ratio inequality for
Stirling numbers of the second kind.

## Main declarations

- `Polynomial.touchardPoly`, `Polynomial.touchardPoly_def`, `Polynomial.touchardPoly_zero`,
  `Polynomial.touchardPoly_one`, `Polynomial.coeff_touchardPoly`,
  `Polynomial.touchardPoly_succ_eq_sum_Icc`, `Polynomial.degree_touchardPoly`,
  `Polynomial.natDegree_touchardPoly`, `Polynomial.monic_touchardPoly`,
  `Polynomial.eval_one_touchardPoly`, `Polynomial.eval_zero_touchardPoly_succ`,
  `Polynomial.map_touchardPoly`, `Polynomial.touchardPoly_succ`: algebraic API and differential
  recurrence $P_{n + 1}(X) = X(P_n(X) + P_n'(X))$ over arbitrary semirings.
- `Polynomial.exists_strictMono_roots_touchardPoly_succ`, `Polynomial.splits_touchardPoly`,
  `Polynomial.card_roots_touchardPoly`, `Polynomial.nodup_roots_touchardPoly`,
  `Polynomial.nonpos_of_mem_roots_touchardPoly`: Harper's real-rootedness theorem and root
  simplicity/sign properties for $P_n(X) \in \mathbb{R}[X]$.
- `Polynomial.nonpos_of_mem_roots_of_coeff_nonneg`,
  `Polynomial.hasUltraLogConcaveCoeffsAt_of_splits_nonneg`, `Polynomial.newton_inequality_div`,
  `Polynomial.newton_inequality_sum_Icc`, `Polynomial.newton_inequality_sum_Icc_of_zero`,
  `Polynomial.newton_inequality_counterexample_quadratic`: Newton's ultra-log-concavity
  inequalities for real-rooted nonnegative polynomials and quadratic sharpness counterexample.
- `Nat.hasUltraLogConcaveCoeffsAt_touchardPoly`, `Nat.stirlingSecond_newton_cleared`,
  `Nat.mul_stirlingSecond_le_mul_sq`, `Nat.isLogConcaveSeq_stirlingSecond`,
  `Nat.stirlingSecond_sub_one_mul_le`, `Nat.stirlingSecond_ratio_le`,
  `Nat.stirlingSecond_ratio_strict_four_two`: Stirling second-kind ultra-log-concavity, weighted
  and unweighted row log-concavity, and Csikvári's ratio monotonicity with strict witness.

## References

* Imre Péter Tóth, *Lonely passenger problem: the more buses there are, the more lonely
  passengers there will be*, arXiv:2501.05758 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset
open Polynomial

/-! ### 1. Touchard polynomials and their differential recurrence -/

namespace Polynomial

section Semiring

variable (R : Type*) [Semiring R]

/-- The $n$-th Touchard (exponential/Bell) polynomial
$P_n(X) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} X^k \in R[X]$ over a semiring $R$. -/
noncomputable def touchardPoly (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), C (Nat.stirlingSecond n k : R) * X ^ k

/-- Definitional unfolding of `Polynomial.touchardPoly`. -/
theorem touchardPoly_def (n : ℕ) :
    touchardPoly R n = ∑ k ∈ Finset.range (n + 1), C (Nat.stirlingSecond n k : R) * X ^ k :=
  rfl

/-- Base Touchard polynomial $P_0(X) = 1$. -/
@[simp, grind =]
theorem touchardPoly_zero : touchardPoly R 0 = 1 := by
  simp [touchardPoly_def]

/-- First Touchard polynomial $P_1(X) = X$. -/
@[simp, grind =]
theorem touchardPoly_one : touchardPoly R 1 = X := by
  simp [touchardPoly_def, Finset.sum_range_succ, Nat.stirlingSecond_self]

/-- For all $n, k \in \mathbb{N}$, the $k$-th coefficient of `touchardPoly R n` is
`(Nat.stirlingSecond n k : R)`. -/
@[simp, grind =]
theorem coeff_touchardPoly (n k : ℕ) :
    (touchardPoly R n).coeff k = (Nat.stirlingSecond n k : R) := by
  rw [touchardPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · symm
    simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : n < k)]

/-- Positive-index expansion $P_{n + 1}(X) = \sum_{k=1}^{n + 1}
\genfrac{\{}{\}}{0pt}{}{n + 1}{k} X^k$, dropping the vanishing constant term at $k = 0$. -/
theorem touchardPoly_succ_eq_sum_Icc (n : ℕ) :
    touchardPoly R (n + 1) =
      ∑ k ∈ Finset.Icc 1 (n + 1), C (Nat.stirlingSecond (n + 1) k : R) * X ^ k := by
  have hr : Finset.range (n + 2) = insert 0 (Finset.Icc 1 (n + 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [touchardPoly_def, hr, Finset.sum_insert (by simp)]
  simp

/-- Upper bound $\deg P_n(X) \le n$ over any semiring $R$. -/
theorem degree_touchardPoly_le (n : ℕ) : (touchardPoly R n).degree ≤ n := by
  rw [degree_le_iff_coeff_zero]
  intro m hm
  have hlt : n < m := WithBot.coe_lt_coe.mp hm
  rw [coeff_touchardPoly, Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero]

/-- Evaluating $P_n(X)$ at $1 \in R$ yields the $n$-th Bell number `(n.bell : R)`. -/
@[simp, grind =]
theorem eval_one_touchardPoly (n : ℕ) : (touchardPoly R n).eval 1 = (n.bell : R) := by
  rw [touchardPoly_def, eval_finsetSum, Nat.bell_eq_sum_stirlingSecond, Nat.cast_sum]
  simp

/-- Evaluating $P_{n + 1}(X)$ at $0 \in R$ gives $0$. -/
@[simp, grind =]
theorem eval_zero_touchardPoly_succ (n : ℕ) : (touchardPoly R (n + 1)).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_touchardPoly, Nat.stirlingSecond_succ_zero, Nat.cast_zero]

/-- Differential recurrence $P_{n + 1}(X) = X\bigl(P_n(X) + P_n'(X)\bigr)$ for Touchard
polynomials over any semiring $R$. -/
theorem touchardPoly_succ (n : ℕ) :
    touchardPoly R (n + 1) = X * (touchardPoly R n + Polynomial.derivative (touchardPoly R n)) := by
  ext k
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_touchardPoly, coeff_X_mul, coeff_add, coeff_touchardPoly, coeff_derivative,
      coeff_touchardPoly, Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, add_comm]
    congr 1
    rw [← Nat.cast_add_one, ← Nat.cast_mul, ← Nat.cast_mul, mul_comm]

end Semiring

/-- Semiring homomorphisms map `touchardPoly R n` to `touchardPoly S n`. -/
@[simp, grind =]
theorem map_touchardPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ) :
    (touchardPoly R n).map f = touchardPoly S n := by
  ext k
  simp

section NontrivialSemiring

variable (R : Type*) [Semiring R] [Nontrivial R]

/-- Over a nontrivial semiring $R$, the degree of `touchardPoly R n` is `n`. -/
@[simp, grind =]
theorem degree_touchardPoly (n : ℕ) : (touchardPoly R n).degree = n := by
  refine le_antisymm (degree_touchardPoly_le R n) (le_degree_of_ne_zero ?_)
  rw [coeff_touchardPoly, Nat.stirlingSecond_self, Nat.cast_one]
  exact one_ne_zero

/-- Over a nontrivial semiring $R$, the `natDegree` of `touchardPoly R n` is `n`. -/
@[simp, grind =]
theorem natDegree_touchardPoly (n : ℕ) : (touchardPoly R n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_touchardPoly R n)

end NontrivialSemiring

/-- Every Touchard polynomial `touchardPoly R n` is monic over any semiring $R$. -/
theorem monic_touchardPoly (R : Type*) [Semiring R] (n : ℕ) : (touchardPoly R n).Monic := by
  nontriviality R
  rw [Monic, leadingCoeff, natDegree_touchardPoly, coeff_touchardPoly, Nat.stirlingSecond_self,
    Nat.cast_one]

/-! ### 2. Harper's real-rootedness theorem for Touchard polynomials -/

private lemma roots_eq_map_of_monic_of_injective_isRoot {d : ℕ} {p : ℝ[X]} (hp : p.Monic)
    (hdeg : p.natDegree = d) {c : Fin d → ℝ} (hc : Function.Injective c)
    (hroot : ∀ i, p.IsRoot (c i)) :
    p.roots = Finset.univ.val.map c := by
  let M : Multiset ℝ := Finset.univ.val.map c
  have hM_nodup : M.Nodup := Finset.univ.nodup.map hc
  have hM_sub : M ⊆ p.roots := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    exact (mem_roots hp.ne_zero).mpr (hroot i)
  have hM_le : M ≤ p.roots := (Multiset.le_iff_subset hM_nodup).mpr hM_sub
  have hcard : p.roots.card ≤ M.card := by
    simpa [M, ← hdeg] using p.card_roots'
  exact (Multiset.eq_of_le_of_card_le hM_le hcard).symm

private lemma sign_eval_prod_add_derivative {m : ℕ} (r : Fin (m + 1) → ℝ) (x : ℝ) :
    (-1 : ℝ) ^ (m + 1) *
        ((∏ j : Fin (m + 1), (X - C (r j))) +
          Polynomial.derivative (∏ j : Fin (m + 1), (X - C (r j)))).eval x =
      (∏ j : Fin (m + 1), (r j - x)) -
        ∑ i : Fin (m + 1), ∏ j ∈ Finset.univ.erase i, (r j - x) := by
  rw [eval_add, mul_add, eval_prod]
  have h1 : (-1 : ℝ) ^ (m + 1) * ∏ j : Fin (m + 1), (X - C (r j)).eval x =
      ∏ j : Fin (m + 1), (r j - x) := by
    have hneg : (-1 : ℝ) ^ (m + 1) = ∏ _j : Fin (m + 1), (-1 : ℝ) := by simp
    rw [hneg, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [eval_sub, eval_X, eval_C]
    ring
  have h2 : (-1 : ℝ) ^ (m + 1) *
        (Polynomial.derivative (∏ j : Fin (m + 1), (X - C (r j)))).eval x =
      - ∑ i : Fin (m + 1), ∏ j ∈ Finset.univ.erase i, (r j - x) := by
    rw [derivative_prod_finset]
    simp_rw [derivative_X_sub_C, mul_one]
    rw [eval_finsetSum, show (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) by ring, neg_mul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eval_prod]
    have hcard : #(Finset.univ.erase i) = m := by simp
    have hneg : (-1 : ℝ) ^ m = ∏ _j ∈ Finset.univ.erase i, (-1 : ℝ) := by
      rw [Finset.prod_const, hcard]
    rw [hneg, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [eval_sub, eval_X, eval_C]
    ring
  rw [h1, h2, sub_eq_add_neg]

private lemma exists_left_root_prod_add_derivative {m : ℕ} {r : Fin (m + 1) → ℝ}
    (hr : StrictMono r) :
    ∃ u < r 0,
      ((∏ j : Fin (m + 1), (X - C (r j))) +
        Polynomial.derivative (∏ j : Fin (m + 1), (X - C (r j)))).eval u = 0 := by
  set P : ℝ[X] := ∏ j : Fin (m + 1), (X - C (r j))
  set Q : ℝ[X] := P + Polynomial.derivative P
  let g : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ (m + 1) * Q.eval x
  have hg_eq : ∀ x, g x =
      (∏ j : Fin (m + 1), (r j - x)) -
        ∑ i : Fin (m + 1), ∏ j ∈ Finset.univ.erase i, (r j - x) :=
    sign_eval_prod_add_derivative r
  have hg_r0 : g (r 0) < 0 := by
    rw [hg_eq, Finset.prod_eq_zero (Finset.mem_univ 0) (sub_self (r 0)), zero_sub, neg_lt_zero,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)),
        ∏ j ∈ Finset.univ.erase i, (r j - r 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi0.symm, Finset.mem_univ 0⟩)
        (sub_self (r 0))
    rw [hrest, add_zero]
    refine Finset.prod_pos fun j hj ↦ sub_pos.mpr (hr ?_)
    exact Fin.pos_iff_ne_zero.mpr (Finset.mem_erase.mp hj).1
  let x₀ : ℝ := r 0 - ((m : ℝ) + 2)
  have hx0_le : x₀ ≤ r 0 := by dsimp [x₀]; linarith
  have hy_ge : ∀ j : Fin (m + 1), (m : ℝ) + 2 ≤ r j - x₀ := fun j ↦ by
    have h0j : r 0 ≤ r j := hr.monotone (Fin.zero_le j)
    dsimp [x₀]; linarith
  have hy_pos : ∀ j : Fin (m + 1), 0 < r j - x₀ := fun j ↦
    lt_of_lt_of_le (by positivity) (hy_ge j)
  have hg_x0 : 0 < g x₀ := by
    rw [hg_eq, sub_pos]
    have hprod_pos : 0 < ∏ j : Fin (m + 1), (r j - x₀) :=
      Finset.prod_pos fun j _ ↦ hy_pos j
    have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
        ((m : ℝ) + 2) * ∏ j ∈ Finset.univ.erase i, (r j - x₀) ≤
          ∏ j : Fin (m + 1), (r j - x₀) := by
      intro i _
      have herase_nonneg : 0 ≤ ∏ j ∈ Finset.univ.erase i, (r j - x₀) :=
        Finset.prod_nonneg fun j _ ↦ (hy_pos j).le
      calc
        ((m : ℝ) + 2) * ∏ j ∈ Finset.univ.erase i, (r j - x₀)
            ≤ (r i - x₀) * ∏ j ∈ Finset.univ.erase i, (r j - x₀) :=
          mul_le_mul_of_nonneg_right (hy_ge i) herase_nonneg
        _ = ∏ j : Fin (m + 1), (r j - x₀) :=
          Finset.mul_prod_erase Finset.univ (fun j ↦ r j - x₀) (Finset.mem_univ i)
    have hsum_lt :
        ((m : ℝ) + 2) * ∑ i : Fin (m + 1), ∏ j ∈ Finset.univ.erase i, (r j - x₀) <
          ((m : ℝ) + 2) * ∏ j : Fin (m + 1), (r j - x₀) := by
      calc
        ((m : ℝ) + 2) * ∑ i : Fin (m + 1), ∏ j ∈ Finset.univ.erase i, (r j - x₀)
            = ∑ i : Fin (m + 1), ((m : ℝ) + 2) * ∏ j ∈ Finset.univ.erase i, (r j - x₀) :=
          Finset.mul_sum _ _ _
        _ ≤ ∑ _i : Fin (m + 1), ∏ j : Fin (m + 1), (r j - x₀) :=
          Finset.sum_le_sum hterm_le
        _ = ((m : ℝ) + 1) * ∏ j : Fin (m + 1), (r j - x₀) := by
          simp [Nat.cast_add, Nat.cast_one]
        _ < ((m : ℝ) + 2) * ∏ j : Fin (m + 1), (r j - x₀) := by
          nlinarith
    exact lt_of_mul_lt_mul_left hsum_lt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 2)
  have hg_cont : ContinuousOn g (Set.Icc x₀ (r 0)) :=
    fun x _ ↦ (continuousAt_const.mul (Q.hasDerivAt x).continuousAt).continuousWithinAt
  obtain ⟨u, hu_mem, hu_zero⟩ :=
    intermediate_value_Icc' hx0_le hg_cont ⟨hg_r0.le, hg_x0.le⟩
  have hu_lt : u < r 0 := lt_of_le_of_ne hu_mem.2 fun heq ↦ by
    rw [heq] at hu_zero
    exact hg_r0.ne hu_zero
  have hsign_ne : (-1 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact ⟨u, hu_lt, (mul_eq_zero.mp hu_zero).resolve_left hsign_ne⟩

/-- **Harper's Ordered-Roots Factorization of Touchard Polynomials**: for every $m \in \mathbb{N}$,
`touchardPoly ℝ (m + 1)` admits $m + 1$ strictly increasing real roots
$r_0 < r_1 < \dots < r_m = 0$ such that
$\mathrm{touchardPoly}\,\mathbb{R}\,(m + 1) = \prod_{j=0}^{m} (X - r_j)$. -/
theorem exists_strictMono_roots_touchardPoly_succ (m : ℕ) :
    ∃ r : Fin (m + 1) → ℝ, StrictMono r ∧ r (Fin.last m) = 0 ∧
      touchardPoly ℝ (m + 1) = ∏ j : Fin (m + 1), (X - C (r j)) := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ 0, fun _ _ h ↦ absurd h (by omega), rfl, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨r, hr_mono, hr_last, hP_fac⟩ := ih
    let P : ℝ[X] := touchardPoly ℝ (m + 1)
    let Q : ℝ[X] := P + Polynomial.derivative P
    have hP_eval_zero : ∀ k : Fin (m + 1), P.eval (r k) = 0 := fun k ↦ by
      dsimp only [P]
      rw [hP_fac, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    have hmid : ∀ j : Fin m, ∃ y : ℝ, r j.castSucc < y ∧ y < r j.succ ∧ Q.eval y = 0 := by
      intro j
      let f : ℝ → ℝ := fun x ↦ Real.exp x * P.eval x
      have hf_deriv : ∀ x : ℝ, HasDerivAt f (Real.exp x * Q.eval x) x := fun x ↦ by
        have hd := (Real.hasDerivAt_exp x).fun_mul (P.hasDerivAt x)
        simpa only [f, Q, eval_add, mul_add] using hd
      have hab : r j.castSucc < r j.succ := hr_mono Fin.castSucc_lt_succ
      have hf_cont : ContinuousOn f (Set.Icc (r j.castSucc) (r j.succ)) :=
        fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt
      have hf_eq : f (r j.castSucc) = f (r j.succ) := by
        simp [f, hP_eval_zero]
      obtain ⟨y, hy_mem, hy_zero⟩ :=
        exists_hasDerivAt_eq_zero hab hf_cont hf_eq (fun x _ ↦ hf_deriv x)
      exact ⟨y, hy_mem.1, hy_mem.2,
        (mul_eq_zero.mp hy_zero).resolve_left (Real.exp_pos y).ne'⟩
    choose u_mid hu_mid_gt hu_mid_lt hu_mid_root using hmid
    obtain ⟨u_left, hu_left_lt, hu_left_root⟩ := exists_left_root_prod_add_derivative hr_mono
    have hu_left_Q : Q.eval u_left = 0 := by
      dsimp only [Q, P]
      rwa [hP_fac]
    let c_pre : Fin (m + 1) → ℝ := Fin.cons u_left u_mid
    have hc_pre_lt_r : ∀ i : Fin (m + 1), c_pre i < r i := by
      refine Fin.cases hu_left_lt fun j ↦ ?_
      simpa only [c_pre, Fin.cons_succ] using hu_mid_lt j
    have hc_pre_root : ∀ i : Fin (m + 1), Q.eval (c_pre i) = 0 := by
      refine Fin.cases hu_left_Q fun j ↦ ?_
      simpa only [c_pre, Fin.cons_succ] using hu_mid_root j
    have hc_pre_mono : StrictMono c_pre := by
      refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
      calc
        c_pre j.castSucc < r j.castSucc := hc_pre_lt_r j.castSucc
        _ < u_mid j := hu_mid_gt j
        _ = c_pre j.succ := by simp [c_pre]
    have hc_pre_neg : ∀ i : Fin (m + 1), c_pre i < 0 := fun i ↦
      (hc_pre_lt_r i).trans_le (hr_last ▸ hr_mono.monotone (Fin.le_last i))
    let c : Fin (m + 2) → ℝ := Fin.snoc c_pre 0
    have hc_last : c (Fin.last (m + 1)) = 0 := Fin.snoc_last _ _
    have hc_mono : StrictMono c := by
      refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp only [c, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
        exact hc_pre_neg (Fin.last m)
      · simp only [c, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        exact hc_pre_mono Fin.castSucc_lt_succ
    have hc_root : ∀ k : Fin (m + 2), (touchardPoly ℝ (m + 2)).IsRoot (c k) := by
      intro k
      rw [IsRoot.def, touchardPoly_succ ℝ (m + 1), eval_mul, eval_X]
      change c k * Q.eval (c k) = 0
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp [c]
      · simp [c, hc_pre_root i]
    have hroots_eq : (touchardPoly ℝ (m + 2)).roots = Finset.univ.val.map c :=
      roots_eq_map_of_monic_of_injective_isRoot (monic_touchardPoly ℝ (m + 2))
        (natDegree_touchardPoly ℝ (m + 2)) hc_mono.injective hc_root
    have hcard_eq : (touchardPoly ℝ (m + 2)).roots.card = (touchardPoly ℝ (m + 2)).natDegree := by
      rw [hroots_eq, natDegree_touchardPoly]
      simp
    have hfac : touchardPoly ℝ (m + 2) = ∏ k : Fin (m + 2), (X - C (c k)) := by
      rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monic_touchardPoly ℝ (m + 2)) hcard_eq,
        hroots_eq, Multiset.map_map]
      rfl
    exact ⟨c, hc_mono, hc_last, hfac⟩

/-- Every real Touchard polynomial `touchardPoly ℝ n` splits completely over $\mathbb{R}$. -/
theorem splits_touchardPoly (n : ℕ) : (touchardPoly ℝ n).Splits := by
  cases n with
  | zero =>
    rw [touchardPoly_zero]
    exact Splits.one
  | succ m =>
    obtain ⟨r, -, -, hfac⟩ := exists_strictMono_roots_touchardPoly_succ m
    rw [hfac]
    exact Splits.prod fun j _ ↦ Splits.X_sub_C (r j)

/-- The multiset of real roots of `touchardPoly ℝ n` has cardinality `n`. -/
@[simp, grind =]
theorem card_roots_touchardPoly (n : ℕ) : (touchardPoly ℝ n).roots.card = n := by
  rw [← (splits_touchardPoly n).natDegree_eq_card_roots, natDegree_touchardPoly]

/-- Every real root of `touchardPoly ℝ n` is simple (`Nodup`). -/
theorem nodup_roots_touchardPoly (n : ℕ) : (touchardPoly ℝ n).roots.Nodup := by
  cases n with
  | zero => simp
  | succ m =>
    obtain ⟨r, hr_mono, -, hfac⟩ := exists_strictMono_roots_touchardPoly_succ m
    have hroot : ∀ i : Fin (m + 1), (touchardPoly ℝ (m + 1)).IsRoot (r i) := fun i ↦ by
      rw [IsRoot.def, hfac, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [roots_eq_map_of_monic_of_injective_isRoot (monic_touchardPoly ℝ (m + 1))
      (natDegree_touchardPoly ℝ (m + 1)) hr_mono.injective hroot]
    exact Finset.univ.nodup.map hr_mono.injective

/-- Every real root $r$ of `touchardPoly ℝ n` satisfies $r \le 0$. -/
theorem nonpos_of_mem_roots_touchardPoly {n : ℕ} {r : ℝ}
    (hr : r ∈ (touchardPoly ℝ n).roots) : r ≤ 0 := by
  cases n with
  | zero => simp at hr
  | succ m =>
    obtain ⟨c, hc_mono, hc_last, hfac⟩ := exists_strictMono_roots_touchardPoly_succ m
    have hroot : ∀ i : Fin (m + 1), (touchardPoly ℝ (m + 1)).IsRoot (c i) := fun i ↦ by
      rw [IsRoot.def, hfac, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [roots_eq_map_of_monic_of_injective_isRoot (monic_touchardPoly ℝ (m + 1))
      (natDegree_touchardPoly ℝ (m + 1)) hc_mono.injective hroot] at hr
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hr
    exact hc_last ▸ hc_mono.monotone (Fin.le_last i)

/-! ### 3. Newton's inequalities for real-rooted polynomials with nonnegative coefficients -/

/-- Any real root of a polynomial $p \in \mathbb{R}[X]$ with nonnegative coefficients is
nonpositive. -/
theorem nonpos_of_mem_roots_of_coeff_nonneg {p : ℝ[X]}
    (hnonneg : ∀ k ≤ p.natDegree, 0 ≤ p.coeff k) {r : ℝ} (hr : r ∈ p.roots) : r ≤ 0 := by
  have hp0 : p ≠ 0 := ne_zero_of_mem_roots hr
  have heval : p.eval r = 0 := isRoot_of_mem_roots hr
  by_contra! hr_pos
  have hlead_pos : 0 < p.leadingCoeff :=
    lt_of_le_of_ne (hnonneg p.natDegree le_rfl) (leadingCoeff_ne_zero.mpr hp0).symm
  have htop_pos : 0 < p.leadingCoeff * r ^ p.natDegree :=
    mul_pos hlead_pos (pow_pos hr_pos p.natDegree)
  have hlow_nonneg : 0 ≤ ∑ k ∈ Finset.range p.natDegree, p.coeff k * r ^ k :=
    Finset.sum_nonneg fun k hk ↦
      mul_nonneg (hnonneg k (Finset.mem_range.mp hk).le) (pow_nonneg hr_pos.le k)
  rw [eval_eq_sum_range, Finset.sum_range_succ, ← leadingCoeff] at heval
  linarith

private lemma hasUltraLogConcaveCoeffsAt_multiset_prod_X_sub_C :
    ∀ (M : Multiset ℝ), (∀ r ∈ M, r ≤ 0) →
      (M.map (X - C ·)).prod.HasUltraLogConcaveCoeffsAt M.card := by
  intro M
  refine Multiset.induction_on M ?_ ?_
  · intro _
    simp
  · intro r M' ih hM
    have hr : 0 ≤ -r := neg_nonneg.mpr (hM r (Multiset.mem_cons_self r M'))
    have hM' : ∀ s ∈ M', s ≤ 0 := fun s hs ↦ hM s (Multiset.mem_cons_of_mem hs)
    have hlin : X - C r = C (1 : ℝ) * X + C (-r) := by simp [sub_eq_add_neg]
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, hlin]
    exact (ih hM').mul_linear zero_le_one hr

private lemma hasUltraLogConcaveCoeffsAt_C_mul {d : ℕ} {q : ℝ[X]}
    (hq : q.HasUltraLogConcaveCoeffsAt d) {c : ℝ} (hc : 0 ≤ c) :
    (C c * q).HasUltraLogConcaveCoeffsAt d := by
  obtain ⟨hq_deg, hq0, hq_noz, hq_ulc⟩ := hasUltraLogConcaveCoeffsAt_iff.mp hq
  rw [hasUltraLogConcaveCoeffsAt_iff]
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · refine ⟨by simp, fun _ ↦ by simp, hasNoInternalZerosFin_iff.mpr fun _ _ _ _ _ h _ ↦ by
        simp at h,
      isUltraLogConcaveFin_iff.mpr fun _ _ ↦ by simp⟩
  · have hdeg_cmul : (C c * q).degree ≤ (d : WithBot ℕ) := by
      rw [degree_le_iff_coeff_zero]
      intro m hm
      rw [coeff_C_mul, coeff_eq_zero_of_degree_lt (hq_deg.trans_lt hm), mul_zero]
    refine ⟨hdeg_cmul, fun i ↦ ?_,
      hasNoInternalZerosFin_iff.mpr fun i j k hij hjk hai hak ↦ ?_,
      isUltraLogConcaveFin_iff.mpr fun k hk ↦ ?_⟩
    · rw [coeff_C_mul]
      exact mul_nonneg hc_pos.le (hq0 i)
    · simp only [coeff_C_mul] at hai hak ⊢
      have hai' : 0 < q.coeff i := pos_of_mul_pos_right hai hc_pos.le
      have hak' : 0 < q.coeff k := pos_of_mul_pos_right hak hc_pos.le
      exact mul_pos hc_pos (hasNoInternalZerosFin_iff.mp hq_noz hij hjk hai' hak')
    · simp only [coeff_C_mul]
      have hstep :=
        mul_le_mul_of_nonneg_left (isUltraLogConcaveFin_iff.mp hq_ulc k hk) (sq_nonneg c)
      linarith

private lemma hasUltraLogConcaveCoeffsAt_mono {d m : ℕ} {p : ℝ[X]}
    (hp : p.HasUltraLogConcaveCoeffsAt d) (hdm : d ≤ m) :
    p.HasUltraLogConcaveCoeffsAt m := by
  induction m, hdm using Nat.le_induction with
  | base => exact hp
  | succ k _ ih =>
    simpa using ih.mul_linear (u := (0 : ℝ)) (v := 1) le_rfl zero_le_one

/-- **Newton's Ultra-Log-Concavity Theorem** (Hardy--Littlewood--Pólya, Theorem 144): if
$p \in \mathbb{R}[X]$ has $\deg p \le m$, nonnegative coefficients up to degree $m$, and splits
over $\mathbb{R}$, then $p$ has nonnegative, internal-zero-free, ultra-log-concave coefficients of
order $m$. -/
theorem hasUltraLogConcaveCoeffsAt_of_splits_nonneg {m : ℕ} {p : ℝ[X]}
    (hdeg : p.degree ≤ m) (hnonneg : ∀ k ≤ m, 0 ≤ p.coeff k) (hsp : p.Splits) :
    p.HasUltraLogConcaveCoeffsAt m := by
  rcases eq_or_ne p 0 with rfl | hp0
  · have hzero : (0 : ℝ[X]).HasUltraLogConcaveCoeffsAt 0 := by
      have h1 := hasUltraLogConcaveCoeffsAt_C_mul
        (hasUltraLogConcaveCoeffsAt_zero_one : (1 : ℝ[X]).HasUltraLogConcaveCoeffsAt 0)
        (le_rfl : (0 : ℝ) ≤ 0)
      simpa only [map_zero, zero_mul] using h1
    exact hasUltraLogConcaveCoeffsAt_mono hzero (Nat.zero_le m)
  · set d : ℕ := p.natDegree
    have hd_le : d ≤ m := natDegree_le_of_degree_le hdeg
    have hroots_nonpos : ∀ r ∈ p.roots, r ≤ 0 := fun r hr ↦
      nonpos_of_mem_roots_of_coeff_nonneg (fun k hk ↦ hnonneg k (hk.trans hd_le)) hr
    have hmonic_ulc : (p.roots.map (X - C ·)).prod.HasUltraLogConcaveCoeffsAt d := by
      rw [show d = p.roots.card from hsp.natDegree_eq_card_roots]
      exact hasUltraLogConcaveCoeffsAt_multiset_prod_X_sub_C p.roots hroots_nonpos
    have hlead_nonneg : 0 ≤ p.leadingCoeff := hnonneg d hd_le
    have hp_ulc_d : p.HasUltraLogConcaveCoeffsAt d := by
      conv_rhs => rw [hsp.eq_prod_roots]
      exact hasUltraLogConcaveCoeffsAt_C_mul hmonic_ulc hlead_nonneg
    exact hasUltraLogConcaveCoeffsAt_mono hp_ulc_d hd_le

/-- **Fractional Newton Inequality**: if $p \in \mathbb{R}[X]$ has $\deg p \le m$, nonnegative
coefficients up to degree $m$, and splits over $\mathbb{R}$, then for all $1 \le k$ with
$k + 1 \le m$,
$\frac{p_{k - 1}}{\binom{m}{k - 1}} \frac{p_{k + 1}}{\binom{m}{k + 1}} \le
\bigl(\frac{p_k}{\binom{m}{k}}\bigr)^2$. -/
theorem newton_inequality_div {m k : ℕ} {p : ℝ[X]}
    (hdeg : p.degree ≤ m) (hnonneg : ∀ j ≤ m, 0 ≤ p.coeff j) (hsp : p.Splits)
    (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ m) :
    (p.coeff (k - 1) / (m.choose (k - 1) : ℝ)) * (p.coeff (k + 1) / (m.choose (k + 1) : ℝ)) ≤
      (p.coeff k / (m.choose k : ℝ)) ^ 2 := by
  have hulc :=
    (hasUltraLogConcaveCoeffsAt_iff.mp
      (hasUltraLogConcaveCoeffsAt_of_splits_nonneg hdeg hnonneg hsp)).2.2.2
  have hstep := isUltraLogConcaveFin_iff.mp hulc (k - 1) (by omega : k - 1 + 2 ≤ m)
  have hk_add1 : k - 1 + 1 = k := by omega
  have hk_add2 : k - 1 + 2 = k + 1 := by omega
  dsimp only at hstep
  rw [hk_add1, hk_add2] at hstep
  have hc_sub : (0 : ℝ) < (m.choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ m)
  have hc_cur : (0 : ℝ) < (m.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ m)
  have hc_add : (0 : ℝ) < (m.choose (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos hk2
  rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (mul_pos hc_sub hc_add) (pow_pos hc_cur 2)]
  linarith

private lemma coeff_sum_Icc_C_mul_X_pow (m : ℕ) (a : ℕ → ℝ) (j : ℕ) :
    (∑ i ∈ Finset.Icc 1 m, C (a i) * X ^ i).coeff j =
      if j ∈ Finset.Icc 1 m then a j else 0 := by
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

private lemma degree_sum_Icc_C_mul_X_pow_le (m : ℕ) (a : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 m, C (a i) * X ^ i).degree ≤ (m : WithBot ℕ) := by
  rw [degree_le_iff_coeff_zero]
  intro r hr
  have hlt : m < r := WithBot.coe_lt_coe.mp hr
  rw [coeff_sum_Icc_C_mul_X_pow, ite_eq_right_iff]
  intro hmem
  simp only [Finset.mem_Icc] at hmem
  omega

/-- Fractional Newton inequality for a real-rooted polynomial of the form
$\sum_{j=1}^{m} a_j X^j \in \mathbb{R}[X]$ with nonnegative coefficients $a_j \ge 0$
($1 \le j \le m$), valid for all $2 \le k$ with $k + 1 \le m$ (without assuming $a_0 = 0$). -/
theorem newton_inequality_sum_Icc {m k : ℕ} {a : ℕ → ℝ}
    (hnonneg : ∀ j ∈ Finset.Icc 1 m, 0 ≤ a j)
    (hsp : (∑ j ∈ Finset.Icc 1 m, C (a j) * X ^ j).Splits)
    (hk1 : 2 ≤ k) (hk2 : k + 1 ≤ m) :
    (a (k - 1) / (m.choose (k - 1) : ℝ)) * (a (k + 1) / (m.choose (k + 1) : ℝ)) ≤
      (a k / (m.choose k : ℝ)) ^ 2 := by
  let p : ℝ[X] := ∑ j ∈ Finset.Icc 1 m, C (a j) * X ^ j
  have hp_nonneg : ∀ j ≤ m, 0 ≤ p.coeff j := by
    intro j _
    rw [coeff_sum_Icc_C_mul_X_pow]
    split_ifs with hj
    · exact hnonneg j hj
    · exact le_rfl
  have h := newton_inequality_div (degree_sum_Icc_C_mul_X_pow_le m a) hp_nonneg hsp
    (by omega : 1 ≤ k) hk2
  have hm1 : k - 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hm2 : k ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hm3 : k + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, hk2⟩
  simpa only [p, coeff_sum_Icc_C_mul_X_pow, hm1, hm2, hm3, ↓reduceIte] using h

/-- Fractional Newton inequality for $\sum_{j=1}^{m} a_j X^j \in \mathbb{R}[X]$ when $a_0 = 0$,
valid across the full range $1 \le k$ and $k + 1 \le m$ (including $k = 1$). -/
theorem newton_inequality_sum_Icc_of_zero {m k : ℕ} {a : ℕ → ℝ}
    (ha0 : a 0 = 0) (hnonneg : ∀ j ∈ Finset.Icc 1 m, 0 ≤ a j)
    (hsp : (∑ j ∈ Finset.Icc 1 m, C (a j) * X ^ j).Splits)
    (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ m) :
    (a (k - 1) / (m.choose (k - 1) : ℝ)) * (a (k + 1) / (m.choose (k + 1) : ℝ)) ≤
      (a k / (m.choose k : ℝ)) ^ 2 := by
  rcases eq_or_lt_of_le hk1 with rfl | hk2'
  · simp [ha0, sq_nonneg]
  · exact newton_inequality_sum_Icc hnonneg hsp hk2' hk2

/-- **Sharpness of Real-Rootedness in Newton's Inequality**: the quadratic
$X^2 + X + 1 \in \mathbb{R}[X]$ has degree $\le 2$ and strictly positive coefficients $(1, 1, 1)$,
does not split over $\mathbb{R}$, and strictly violates Newton's inequality at $m = 2, k = 1$
($1 > 1 / 4$). -/
theorem newton_inequality_counterexample_quadratic :
    let p : ℝ[X] := X ^ 2 + X + 1
    p.degree ≤ (2 : ℕ) ∧
      (∀ j ≤ 2, 0 < p.coeff j) ∧
      ¬ p.Splits ∧
      (p.coeff 1 / ((2 : ℕ).choose 1 : ℝ)) ^ 2 <
        (p.coeff 0 / ((2 : ℕ).choose 0 : ℝ)) * (p.coeff 2 / ((2 : ℕ).choose 2 : ℝ)) := by
  dsimp only
  have hdeg : (X ^ 2 + X + 1 : ℝ[X]).degree ≤ (2 : ℕ) := by
    rw [degree_le_iff_coeff_zero]
    intro r hr
    have hlt : 2 < r := WithBot.coe_lt_coe.mp hr
    have hr0 : r ≠ 0 := by omega
    have hr1 : r ≠ 1 := by omega
    have hr2 : r ≠ 2 := by omega
    simp [coeff_one, coeff_X, hr0, hr1, hr2]
  have hpos : ∀ j ≤ 2, 0 < (X ^ 2 + X + 1 : ℝ[X]).coeff j := by
    rintro (_ | _ | _ | j) hj
    · norm_num [coeff_one, coeff_X]
    · norm_num [coeff_one, coeff_X]
    · norm_num [coeff_one, coeff_X]
    · omega
  have hviol :
      ((X ^ 2 + X + 1 : ℝ[X]).coeff 1 / ((2 : ℕ).choose 1 : ℝ)) ^ 2 <
        ((X ^ 2 + X + 1 : ℝ[X]).coeff 0 / ((2 : ℕ).choose 0 : ℝ)) *
          ((X ^ 2 + X + 1 : ℝ[X]).coeff 2 / ((2 : ℕ).choose 2 : ℝ)) := by
    norm_num [Nat.choose, coeff_one, coeff_X]
  refine ⟨hdeg, hpos, fun hsp ↦ hviol.not_ge ?_, hviol⟩
  exact newton_inequality_div hdeg (fun j hj ↦ (hpos j hj).le) hsp le_rfl le_rfl

end Polynomial

/-! ### 4. Ultra-log-concavity, row log-concavity, and ratio monotonicity of Stirling numbers -/

namespace Nat

/-- Every Touchard polynomial `touchardPoly ℝ n` has ultra-log-concave coefficients of order $n$. -/
theorem hasUltraLogConcaveCoeffsAt_touchardPoly (n : ℕ) :
    (touchardPoly ℝ n).HasUltraLogConcaveCoeffsAt n :=
  Polynomial.hasUltraLogConcaveCoeffsAt_of_splits_nonneg
    (Polynomial.degree_touchardPoly_le ℝ n)
    (fun k _ ↦ by rw [Polynomial.coeff_touchardPoly]; exact Nat.cast_nonneg _)
    (Polynomial.splits_touchardPoly n)

/-- Cleared-denominator Newton inequality for Stirling numbers of the second kind: for $1 \le k$
and $k \le n - 1$ (so $n \ge 2$),
$(k + 1)(n - k)\genfrac{\{}{\}}{0pt}{}{n - 1}{k - 1}\genfrac{\{}{\}}{0pt}{}{n - 1}{k + 1} \le
k(n - k - 1)\genfrac{\{}{\}}{0pt}{}{n - 1}{k}^2$. -/
theorem stirlingSecond_newton_cleared {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    (k + 1) * (n - k) * (n - 1).stirlingSecond (k - 1) * (n - 1).stirlingSecond (k + 1) ≤
      k * (n - k - 1) * (n - 1).stirlingSecond k ^ 2 := by
  rcases eq_or_lt_of_le hkn with hkeq | hklt
  · rw [stirlingSecond_eq_zero_of_lt (by omega : n - 1 < k + 1), mul_zero]
    exact Nat.zero_le _
  · have hulc :=
      (Polynomial.hasUltraLogConcaveCoeffsAt_iff.mp
        (hasUltraLogConcaveCoeffsAt_touchardPoly (n - 1))).2.2.2
    have hstep := isUltraLogConcaveFin_iff_cleared.mp hulc (k - 1) (by omega : k - 1 + 2 ≤ n - 1)
    dsimp only at hstep
    simp only [Polynomial.coeff_touchardPoly] at hstep
    have hc1 : ((k - 1 : ℕ) : ℝ) + 2 = ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (k - 1) + 2 = k + 1)
    have hc2 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      exact_mod_cast (by omega : (k - 1) + 1 = k)
    have hs1 : n - 1 - (k - 1) = n - k := by omega
    have hi1 : k - 1 + 2 = k + 1 := by omega
    have hi2 : k - 1 + 1 = k := by omega
    rw [hc1, hc2, hs1, hi1, hi2] at hstep
    have hreal :
        (((k + 1) * (n - k) * (n - 1).stirlingSecond (k - 1) *
            (n - 1).stirlingSecond (k + 1) : ℕ) : ℝ) ≤
          ((k * (n - k - 1) * (n - 1).stirlingSecond k ^ 2 : ℕ) : ℝ) := by
      push_cast at hstep ⊢
      linarith
    exact_mod_cast hreal

/-- Weighted strong log-concavity for Stirling numbers of the second kind: for all $1 \le n$ and
$1 \le k$,
$(k + 1)\genfrac{\{}{\}}{0pt}{}{n - 1}{k - 1}\genfrac{\{}{\}}{0pt}{}{n - 1}{k + 1} \le
k\genfrac{\{}{\}}{0pt}{}{n - 1}{k}^2$. -/
theorem mul_stirlingSecond_le_mul_sq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (k + 1) * (n - 1).stirlingSecond (k - 1) * (n - 1).stirlingSecond (k + 1) ≤
      k * (n - 1).stirlingSecond k ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  by_cases hkm : k ≤ m
  · have hpos : 0 < m + 1 - k := by omega
    have hcle := stirlingSecond_newton_cleared (n := m + 1) hk (by simpa using hkm)
    simp only [Nat.add_sub_cancel] at hcle
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc
      (m + 1 - k) * ((k + 1) * m.stirlingSecond (k - 1) * m.stirlingSecond (k + 1))
          = (k + 1) * (m + 1 - k) * m.stirlingSecond (k - 1) * m.stirlingSecond (k + 1) := by ring
      _ ≤ k * (m + 1 - k - 1) * m.stirlingSecond k ^ 2 := hcle
      _ ≤ k * (m + 1 - k) * m.stirlingSecond k ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k (by omega : m + 1 - k - 1 ≤ m + 1 - k))
      _ = (m + 1 - k) * (k * m.stirlingSecond k ^ 2) := by ring
  · rw [stirlingSecond_eq_zero_of_lt (by omega : m < k + 1), mul_zero]
    exact Nat.zero_le _

/-- Every row $k \mapsto \genfrac{\{}{\}}{0pt}{}{n}{k}$ of the Stirling numbers of the second kind
is globally log-concave on $\mathbb{N}$. -/
theorem isLogConcaveSeq_stirlingSecond (n : ℕ) : IsLogConcaveSeq (Nat.stirlingSecond n) := by
  rw [isLogConcaveSeq_iff_succ]
  intro m
  have hw := mul_stirlingSecond_le_mul_sq (n := n + 1) (k := m + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hw
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos m)
  calc
    (m + 1) * (n.stirlingSecond m * n.stirlingSecond (m + 2))
        ≤ (m + 2) * (n.stirlingSecond m * n.stirlingSecond (m + 2)) :=
      Nat.mul_le_mul_right _ (by omega : m + 1 ≤ m + 2)
    _ = (m + 1 + 1) * n.stirlingSecond m * n.stirlingSecond (m + 2) := by ring
    _ ≤ (m + 1) * n.stirlingSecond (m + 1) ^ 2 := hw

/-- Cross-row product inequality for Stirling numbers of the second kind: for all $1 \le n$ and
$1 \le k$,
$\genfrac{\{}{\}}{0pt}{}{n - 1}{k - 1} \genfrac{\{}{\}}{0pt}{}{n}{k + 1} \le
\genfrac{\{}{\}}{0pt}{}{n - 1}{k} \genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
theorem stirlingSecond_sub_one_mul_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (n - 1).stirlingSecond (k - 1) * n.stirlingSecond (k + 1) ≤
      (n - 1).stirlingSecond k * n.stirlingSecond k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hw := mul_stirlingSecond_le_mul_sq (n := m + 1) (k := j + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hw
  calc
    m.stirlingSecond j * (m + 1).stirlingSecond (j + 2)
        = m.stirlingSecond j * ((j + 2) * m.stirlingSecond (j + 2) + m.stirlingSecond (j + 1)) := by
          rw [stirlingSecond_succ_succ]
    _ = (j + 1 + 1) * m.stirlingSecond j * m.stirlingSecond (j + 2) +
          m.stirlingSecond j * m.stirlingSecond (j + 1) := by ring
    _ ≤ (j + 1) * m.stirlingSecond (j + 1) ^ 2 +
          m.stirlingSecond j * m.stirlingSecond (j + 1) := Nat.add_le_add_right hw _
    _ = m.stirlingSecond (j + 1) * ((j + 1) * m.stirlingSecond (j + 1) + m.stirlingSecond j) := by
          ring
    _ = m.stirlingSecond (j + 1) * (m + 1).stirlingSecond (j + 1) := by
          rw [stirlingSecond_succ_succ]

/-- **Csikvári's Stirling Ratio Inequality**: for all $1 \le k$ and $k + 1 \le n$,
$\frac{\genfrac{\{}{\}}{0pt}{}{n - 1}{k - 1}}{\genfrac{\{}{\}}{0pt}{}{n}{k}} \le
\frac{\genfrac{\{}{\}}{0pt}{}{n - 1}{k}}{\genfrac{\{}{\}}{0pt}{}{n}{k + 1}}$. -/
theorem stirlingSecond_ratio_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    ((n - 1).stirlingSecond (k - 1) : ℝ) / (n.stirlingSecond k : ℝ) ≤
      ((n - 1).stirlingSecond k : ℝ) / (n.stirlingSecond (k + 1) : ℝ) := by
  have hpos_k : (0 : ℝ) < (n.stirlingSecond k : ℝ) := by
    exact_mod_cast stirlingSecond_pos hk (by omega : k ≤ n)
  have hpos_k1 : (0 : ℝ) < (n.stirlingSecond (k + 1) : ℝ) := by
    exact_mod_cast stirlingSecond_pos (by omega : 1 ≤ k + 1) hkn
  rw [div_le_div_iff₀ hpos_k hpos_k1]
  exact_mod_cast stirlingSecond_sub_one_mul_le (by omega : 1 ≤ n) hk

/-- Non-vacuity and strictness witness at $n = 4, k = 2$:
$\frac{\genfrac{\{}{\}}{0pt}{}{3}{1}}{\genfrac{\{}{\}}{0pt}{}{4}{2}} = \frac{1}{7} < \frac{1}{2} =
\frac{\genfrac{\{}{\}}{0pt}{}{3}{2}}{\genfrac{\{}{\}}{0pt}{}{4}{3}}$, alongside strict row
log-concavity at $(4, 2)$. -/
theorem stirlingSecond_ratio_strict_four_two :
    (((4 - 1).stirlingSecond (2 - 1) : ℝ) / ((4).stirlingSecond 2 : ℝ) = 1 / 7) ∧
      (((4 - 1).stirlingSecond 2 : ℝ) / ((4).stirlingSecond (2 + 1) : ℝ) = 1 / 2) ∧
      (((4 - 1).stirlingSecond (2 - 1) : ℝ) / ((4).stirlingSecond 2 : ℝ) <
        ((4 - 1).stirlingSecond 2 : ℝ) / ((4).stirlingSecond (2 + 1) : ℝ)) ∧
      IsStrictLogConcaveAt (Nat.stirlingSecond 4) 2 := by
  refine ⟨?_, ?_, ?_, by rw [isStrictLogConcaveAt_iff]; decide⟩
  all_goals norm_num [stirlingSecond]

end Nat
