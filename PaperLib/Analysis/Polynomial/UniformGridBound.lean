module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Analysis.Polynomial.L1Norm

/-!
# Uniform-Grid Lagrange Interpolation and Coefficient Length Bounds

This module develops Sherstov's uniform-grid Lagrange interpolation bound on the coefficient
$\ell^1$-norm (`Polynomial.l1Norm`) of a real univariate polynomial. Given a polynomial
$p \in \mathbb{R}[X]$ of natural degree at most $n$ ($n \ge 1$) bounded in absolute value by $M$
at the $(n + 1)$ uniform grid nodes $x_{n, j} = j / n \in [0, 1]$ ($0 \le j \le n$), Lagrange
interpolation reconstructs $p$ with total coefficient length bounded by $\frac{1}{2}(4e)^n M \le
(4e)^n M$. Combining with the constant case $n = 0$ yields the degree-uniform unit-interval bound
$p.\mathrm{l1Norm} \le (4e)^n M$ for all $n \in \mathbb{N}$, together with affine rescaling bounds
on arbitrary nondegenerate compact intervals $[a, b]$ ($a < b$).

## Main declarations

- `Polynomial.uniformGridNode`, `Polynomial.uniformGridNode_def`,
  `Polynomial.uniformGridNode_apply`, `Polynomial.uniformGridNode_nonneg`,
  `Polynomial.uniformGridNode_le_one`, `Polynomial.uniformGridNode_mem_Icc`,
  `Polynomial.uniformGridNode_injective`: the $(n + 1)$-node uniform grid $j / n$ on $[0, 1]$.
- `Polynomial.prod_abs_sub_uniformGridNode`,
  `Polynomial.prod_abs_sub_uniformGridNode_eq_div_choose`: exact evaluation of the nodal
  denominator product $\prod_{i \ne j} |j / n - i / n| = j!\,(n - j)! / n^n =
  n! / \bigl(n^n \binom{n}{j}\bigr)$.
- `Polynomial.l1Norm_lagrange_basis_uniformGridNode_le`,
  `Polynomial.sum_l1Norm_lagrange_basis_uniformGridNode_le_half_pow`,
  `Polynomial.sum_l1Norm_lagrange_basis_uniformGridNode_le`: individual and summed coefficient
  $\ell^1$-norm bounds for the uniform-grid cardinal Lagrange basis polynomials.
- `Polynomial.l1Norm_le_half_pow_of_abs_eval_uniformGrid_le`,
  `Polynomial.l1Norm_le_of_abs_eval_uniformGrid_le`,
  `Polynomial.abs_coeff_le_of_abs_eval_uniformGrid_le`: Sherstov's discrete uniform-grid
  coefficient length and individual coefficient bounds for $n \ge 1$.
- `Polynomial.l1Norm_le_of_abs_eval_Icc_zero_one_le`,
  `Polynomial.abs_coeff_le_of_abs_eval_Icc_zero_one_le`: unit-interval $[0, 1]$ coefficient length
  and individual coefficient bounds valid for all $n \in \mathbb{N}$ (including $n = 0$).
- `Polynomial.l1Norm_comp_affine_le_of_abs_eval_Icc_le`,
  `Polynomial.l1Norm_le_of_abs_eval_Icc_le`,
  `Polynomial.abs_coeff_le_of_abs_eval_Icc_le`: compact-interval $[a, b]$ ($a < b$) coefficient
  length bounds via affine pullback and inverse composition.
- `Polynomial.l1Norm_C_eq_pow_zero_mul_abs`,
  `Polynomial.abs_eval_one_sub_two_X_le_one_and_l1Norm_eq_three`,
  `Polynomial.eval_X_mul_X_sub_one_uniformGrid_eq_zero_and_l1Norm_eq_two`,
  `Polynomial.eval_X_Icc_zero_zero_eq_zero_and_l1Norm_eq_one`: base-case exactness, degree-$1$
  length amplification, and hypothesis-sharpness witnesses.

## References

* Didier Henrion, Adrien Le Franc, Victor Magron, *Slow convergence of the moment-SOS hierarchy
  for an elementary polynomial optimization problem*, arXiv:2403.08329 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

section UniformGridNode

/-- The $j$-th node $(j : \mathbb{R}) / n$ of the $(n + 1)$-point uniform grid on $[0, 1]$. -/
noncomputable def uniformGridNode (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  (j.val : ℝ) / n

/-- Explicit function-level definition of `Polynomial.uniformGridNode`. -/
theorem uniformGridNode_def (n : ℕ) :
    uniformGridNode n = fun j : Fin (n + 1) ↦ (j.val : ℝ) / n :=
  rfl

@[simp, grind =]
theorem uniformGridNode_apply (n : ℕ) (j : Fin (n + 1)) :
    uniformGridNode n j = (j.val : ℝ) / n :=
  rfl

/-- Every uniform grid node is nonnegative. -/
theorem uniformGridNode_nonneg (n : ℕ) (j : Fin (n + 1)) :
    0 ≤ uniformGridNode n j := by
  rw [uniformGridNode_apply]
  positivity

/-- For $n \ge 1$, every uniform grid node $j / n$ ($j \in \mathrm{Fin}(n + 1)$) is at most $1$. -/
theorem uniformGridNode_le_one {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    uniformGridNode n j ≤ 1 := by
  rw [uniformGridNode_apply]
  have hn_pos : (0 : ℝ) < n := by positivity
  exact (div_le_one hn_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)

/-- For $n \ge 1$, every uniform grid node $j / n$ belongs to $[0, 1]$. -/
theorem uniformGridNode_mem_Icc {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    uniformGridNode n j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨uniformGridNode_nonneg n j, uniformGridNode_le_one hn j⟩

/-- For $n \ge 1$, the uniform grid node map $j \mapsto j / n$ on $\mathrm{Fin}(n + 1)$ is
injective. -/
theorem uniformGridNode_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (uniformGridNode n) := by
  intro i j hij
  simp only [uniformGridNode_apply] at hij
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hval : (i.val : ℝ) = (j.val : ℝ) := (div_left_inj₀ hn_ne).mp hij
  exact Fin.ext (Nat.cast_inj.mp hval)

end UniformGridNode

section LagrangeBasisBound

private lemma prod_range_add_one_eq_factorial (m : ℕ) :
    ∏ i ∈ Finset.range m, ((i : ℝ) + 1) = (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma prod_range_sub_eq_factorial (m : ℕ) :
    ∏ i ∈ Finset.range m, ((m : ℝ) - (i : ℝ)) = (m.factorial : ℝ) := by
  rcases m with _ | k
  · simp
  · calc
      ∏ i ∈ Finset.range (k + 1), (((k + 1 : ℕ) : ℝ) - (i : ℝ))
          = ∏ i ∈ Finset.range (k + 1), (((k + 1 - 1 - i : ℕ) : ℝ) + 1) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
            simp only [Nat.add_sub_cancel, Nat.cast_sub hik, Nat.cast_add, Nat.cast_one]
            ring
      _ = ∏ i ∈ Finset.range (k + 1), ((i : ℝ) + 1) :=
          Finset.prod_range_reflect (fun i ↦ ((i : ℝ) + 1)) (k + 1)
      _ = ((k + 1).factorial : ℝ) := prod_range_add_one_eq_factorial (k + 1)

private lemma prod_erase_range_abs_sub (n : ℕ) {j : ℕ} (hj : j ≤ n) :
    ∏ i ∈ (Finset.range (n + 1)).erase j, |(j : ℝ) - (i : ℝ)| =
      (j.factorial : ℝ) * ((n - j).factorial : ℝ) := by
  induction n with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    simp
  | succ n ih =>
    rw [Finset.range_add_one]
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [Finset.erase_insert Finset.notMem_range_self, Nat.sub_self, Nat.factorial_zero,
        Nat.cast_one, mul_one]
      have hcongr :
          ∏ i ∈ Finset.range (n + 1), |((n + 1 : ℕ) : ℝ) - (i : ℝ)| =
            ∏ i ∈ Finset.range (n + 1), (((n + 1 : ℕ) : ℝ) - (i : ℝ)) := by
        refine Finset.prod_congr rfl fun i hi ↦ abs_of_nonneg ?_
        have hi_le : (i : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast (Finset.mem_range.mp hi).le
        linarith
      rw [hcongr, prod_range_sub_eq_factorial]
    · have hj_le : j ≤ n := Nat.lt_succ_iff.mp hlt
      have hnotMem : n + 1 ∉ (Finset.range (n + 1)).erase j :=
        fun h ↦ Finset.notMem_range_self (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hlt.ne', Finset.prod_insert hnotMem, ih hj_le]
      have habs : |(j : ℝ) - ((n + 1 : ℕ) : ℝ)| = ((n - j : ℕ) : ℝ) + 1 := by
        have hj_cast : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj_le
        rw [← abs_neg, neg_sub, abs_of_nonneg (by push_cast; linarith), Nat.cast_sub hj_le]
        push_cast
        ring
      have hsub : n + 1 - j = n - j + 1 := Nat.succ_sub hj_le
      rw [habs, hsub, Nat.factorial_succ]
      push_cast
      ring

/-- **Uniform-grid nodal separation product (factorial form)**: for $n \ge 1$ and any node index
$j \in \mathrm{Fin}(n + 1)$, the product of distances from $j / n$ to the remaining $n$ uniform
grid nodes equals $j!\,(n - j)! / n^n$. -/
theorem prod_abs_sub_uniformGridNode {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    ∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j,
        |uniformGridNode n j - uniformGridNode n i| =
      ((j.val.factorial : ℝ) * ((n - j.val).factorial : ℝ)) / (n : ℝ) ^ n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hcard : ((Finset.univ : Finset (Fin (n + 1))).erase j).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  have hterm : ∀ i : Fin (n + 1),
      |uniformGridNode n j - uniformGridNode n i| = |(j.val : ℝ) - (i.val : ℝ)| / (n : ℝ) := by
    intro i
    rw [uniformGridNode_apply, uniformGridNode_apply, ← sub_div, abs_div, abs_of_pos hn_pos]
  calc
    ∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j,
        |uniformGridNode n j - uniformGridNode n i|
        = ∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j,
            (|(j.val : ℝ) - (i.val : ℝ)| / (n : ℝ)) := by
          refine Finset.prod_congr rfl fun i _ ↦ hterm i
    _ = (∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j, |(j.val : ℝ) - (i.val : ℝ)|) /
          (n : ℝ) ^ n := by
          rw [Finset.prod_div_distrib, Finset.prod_const, hcard]
    _ = (∏ i ∈ (Finset.range (n + 1)).erase j.val, |(j.val : ℝ) - (i : ℝ)|) / (n : ℝ) ^ n := by
          congr 1
          refine Finset.prod_bij (fun (i : Fin (n + 1)) _ ↦ i.val) ?_ ?_ ?_ ?_
          · intro i hi
            exact Finset.mem_erase.mpr
              ⟨Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1, Finset.mem_range.mpr i.isLt⟩
          · intro i₁ _ i₂ _ hval
            exact Fin.ext hval
          · intro k hk
            rcases Finset.mem_erase.mp hk with ⟨hkj, hkr⟩
            exact ⟨⟨k, Finset.mem_range.mp hkr⟩,
              Finset.mem_erase.mpr ⟨fun h ↦ hkj (congrArg Fin.val h), Finset.mem_univ _⟩, rfl⟩
          · intros
            rfl
    _ = ((j.val.factorial : ℝ) * ((n - j.val).factorial : ℝ)) / (n : ℝ) ^ n := by
          rw [prod_erase_range_abs_sub n (Nat.le_of_lt_succ j.isLt)]

/-- **Uniform-grid nodal separation product (binomial form)**: for $n \ge 1$ and
$j \in \mathrm{Fin}(n + 1)$, $\prod_{i \ne j} |j / n - i / n| = n! / \bigl(n^n \binom{n}{j}\bigr)$.
-/
theorem prod_abs_sub_uniformGridNode_eq_div_choose {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    ∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j,
        |uniformGridNode n j - uniformGridNode n i| =
      (n.factorial : ℝ) / ((n : ℝ) ^ n * (n.choose j.val : ℝ)) := by
  have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  have hchoose_pos : (0 : ℝ) < (n.choose j.val : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hfact : (n.choose j.val : ℝ) * ((j.val.factorial : ℝ) * ((n - j.val).factorial : ℝ)) =
      (n.factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hj
    exact_mod_cast (mul_assoc (n.choose j.val) j.val.factorial (n -
      j.val).factorial).symm.trans hnat
  rw [prod_abs_sub_uniformGridNode hn j, ← hfact]
  have hn_pow_ne : ((n : ℝ) ^ n) ≠ 0 := by positivity
  have hchoose_ne : (n.choose j.val : ℝ) ≠ 0 := hchoose_pos.ne'
  field_simp

private lemma l1Norm_prod_X_sub_C_le {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (hv : ∀ i ∈ s, |v i| ≤ 1) :
    (∏ i ∈ s, (X - C (v i))).l1Norm ≤ (2 : ℝ) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hva : |v a| ≤ 1 := hv a (Finset.mem_insert_self a s)
    have hlin : (X - C (v a)).l1Norm ≤ 2 := by
      calc
        (X - C (v a)).l1Norm ≤ (X : ℝ[X]).l1Norm + (C (v a)).l1Norm := l1Norm_sub_le _ _
        _ = 1 + |v a| := by rw [l1Norm_X, l1Norm_C, Real.norm_eq_abs]
        _ ≤ 2 := by linarith
    have hs : (∏ i ∈ s, (X - C (v i))).l1Norm ≤ (2 : ℝ) ^ s.card :=
      ih fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)
    exact (l1Norm_mul_le _ _).trans
      (mul_le_mul hlin hs (l1Norm_nonneg _) (by positivity))

private lemma pow_div_factorial_le_exp_pow_div_two {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp 1 ^ n / 2 := by
  rcases n with _ | k
  · omega
  · have hexp : ∑ i ∈ Finset.range (k + 2), (((k + 1 : ℕ) : ℝ) ^ i / (i.factorial : ℝ)) ≤
        Real.exp ((k + 1 : ℕ) : ℝ) :=
      Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (k + 1)) (k + 2)
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at hexp
    have hprefix :
        0 ≤ ∑ i ∈ Finset.range k, (((k + 1 : ℕ) : ℝ) ^ i / (i.factorial : ℝ)) :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    have htwo_terms :
        (((k + 1 : ℕ) : ℝ) ^ k) / (k.factorial : ℝ) =
          (((k + 1 : ℕ) : ℝ) ^ (k + 1)) / ((k + 1).factorial : ℝ) := by
      rw [pow_succ', Nat.factorial_succ, Nat.cast_mul,
        mul_div_mul_left _ _ (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)]
    have hexp_pow : Real.exp ((k + 1 : ℕ) : ℝ) = Real.exp 1 ^ (k + 1) := by
      simpa only [mul_one] using Real.exp_natCast_mul (k + 1) 1
    linarith

/-- **Cardinal Lagrange basis $\ell^1$-norm bound on the uniform grid**: for $n \ge 1$ and
$j \in \mathrm{Fin}(n + 1)$, the $j$-th Lagrange basis polynomial on the $(n + 1)$-point uniform
grid has coefficient $\ell^1$-norm at most $\binom{n}{j} \frac{n^n}{n!} 2^n$. -/
theorem l1Norm_lagrange_basis_uniformGridNode_le {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    (Lagrange.basis Finset.univ (uniformGridNode n) j).l1Norm ≤
      (n.choose j.val : ℝ) * ((n : ℝ) ^ n / (n.factorial : ℝ)) * 2 ^ n := by
  have hj_mem : j ∈ (Finset.univ : Finset (Fin (n + 1))) := Finset.mem_univ j
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hj_mem,
    ← Lagrange.nodal_erase_eq_nodal_div hj_mem, Lagrange.nodal_eq]
  have hw_abs :
      |Lagrange.nodalWeight Finset.univ (uniformGridNode n) j| =
        (n.choose j.val : ℝ) * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by
    rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal, abs_inv,
      Finset.abs_prod, prod_abs_sub_uniformGridNode_eq_div_choose hn j, inv_div]
    ring
  have hcard : ((Finset.univ : Finset (Fin (n + 1))).erase j).card = n := by
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  have hnum :
      (∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j,
          (X - C (uniformGridNode n i))).l1Norm ≤ (2 : ℝ) ^ n := by
    conv_rhs => rw [← hcard]
    refine l1Norm_prod_X_sub_C_le _ _ fun i _ ↦ ?_
    rcases uniformGridNode_mem_Icc hn i with ⟨hi0, hi1⟩
    exact abs_le.mpr ⟨by linarith, hi1⟩
  calc
    (C (Lagrange.nodalWeight Finset.univ (uniformGridNode n) j) *
        ∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j,
          (X - C (uniformGridNode n i))).l1Norm
        ≤ (C (Lagrange.nodalWeight Finset.univ (uniformGridNode n) j)).l1Norm *
            (∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j,
              (X - C (uniformGridNode n i))).l1Norm :=
          l1Norm_mul_le _ _
    _ = |Lagrange.nodalWeight Finset.univ (uniformGridNode n) j| *
          (∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j,
            (X - C (uniformGridNode n i))).l1Norm := by
          rw [l1Norm_C, Real.norm_eq_abs]
    _ ≤ ((n.choose j.val : ℝ) * ((n : ℝ) ^ n / (n.factorial : ℝ))) * 2 ^ n := by
          rw [hw_abs]
          exact mul_le_mul_of_nonneg_left hnum (by positivity)

/-- **Two-term exponential bound on the summed Lagrange basis lengths**: for $n \ge 1$, the sum of
coefficient $\ell^1$-norms of the $(n + 1)$ uniform-grid Lagrange basis polynomials is at most
$(4e)^n / 2$. -/
theorem sum_l1Norm_lagrange_basis_uniformGridNode_le_half_pow {n : ℕ} (hn : 1 ≤ n) :
    ∑ j : Fin (n + 1), (Lagrange.basis Finset.univ (uniformGridNode n) j).l1Norm ≤
      (4 * Real.exp 1) ^ n / 2 := by
  have hsum_choose : ∑ j : Fin (n + 1), (n.choose j.val : ℝ) = (2 : ℝ) ^ n := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (n.choose k : ℝ)) (n + 1)]
    exact_mod_cast Nat.sum_range_choose n
  calc
    ∑ j : Fin (n + 1), (Lagrange.basis Finset.univ (uniformGridNode n) j).l1Norm
        ≤ ∑ j : Fin (n + 1),
            (n.choose j.val : ℝ) * ((n : ℝ) ^ n / (n.factorial : ℝ)) * 2 ^ n :=
          Finset.sum_le_sum fun j _ ↦ l1Norm_lagrange_basis_uniformGridNode_le hn j
    _ = (∑ j : Fin (n + 1), (n.choose j.val : ℝ)) *
          (((n : ℝ) ^ n / (n.factorial : ℝ)) * 2 ^ n) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ((n : ℝ) ^ n / (n.factorial : ℝ)) * (4 : ℝ) ^ n := by
          rw [hsum_choose]
          have h24 : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by
            rw [← mul_pow]
            norm_num
          calc
            (2 : ℝ) ^ n * (((n : ℝ) ^ n / (n.factorial : ℝ)) * (2 : ℝ) ^ n)
                = ((n : ℝ) ^ n / (n.factorial : ℝ)) * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := by ring
            _ = ((n : ℝ) ^ n / (n.factorial : ℝ)) * (4 : ℝ) ^ n := by rw [h24]
    _ ≤ (Real.exp 1 ^ n / 2) * (4 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (pow_div_factorial_le_exp_pow_div_two hn) (by positivity)
    _ = (4 * Real.exp 1) ^ n / 2 := by
          rw [mul_pow]
          ring

/-- For $n \ge 1$, the sum of coefficient $\ell^1$-norms of the $(n + 1)$ uniform-grid Lagrange
basis polynomials is at most $(4e)^n$. -/
theorem sum_l1Norm_lagrange_basis_uniformGridNode_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ j : Fin (n + 1), (Lagrange.basis Finset.univ (uniformGridNode n) j).l1Norm ≤
      (4 * Real.exp 1) ^ n := by
  have hpos : 0 ≤ (4 * Real.exp 1) ^ n := by positivity
  linarith [sum_l1Norm_lagrange_basis_uniformGridNode_le_half_pow hn]

end LagrangeBasisBound

section UniformGridCoeffBound

/-- **Sherstov's uniform-grid coefficient length bound (sharpened half-factor form)**: if
$n \ge 1$ and $p \in \mathbb{R}[X]$ has natural degree at most $n$ and satisfies
$|p(j / n)| \le M$ for all $j \in \mathrm{Fin}(n + 1)$, then
$p.\mathrm{l1Norm} \le \frac{1}{2}(4e)^n M$. -/
theorem l1Norm_le_half_pow_of_abs_eval_uniformGrid_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]}
    (hp : p.natDegree ≤ n) {M : ℝ}
    (hM : ∀ j : Fin (n + 1), |p.eval ((j.val : ℝ) / n)| ≤ M) :
    p.l1Norm ≤ (4 * Real.exp 1) ^ n / 2 * M := by
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hinj : Set.InjOn (uniformGridNode n) (Finset.univ : Finset (Fin (n + 1))) :=
    (uniformGridNode_injective hn).injOn
  have hdeg : p.degree < ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  have hinterp : p = ∑ j : Fin (n + 1),
      C (p.eval (uniformGridNode n j)) * Lagrange.basis Finset.univ (uniformGridNode n) j := by
    simpa only [Lagrange.interpolate_apply] using Lagrange.eq_interpolate hinj hdeg
  calc
    p.l1Norm
        = (∑ j : Fin (n + 1),
            C (p.eval (uniformGridNode n j)) *
              Lagrange.basis Finset.univ (uniformGridNode n) j).l1Norm := by
          rw [← hinterp]
    _ ≤ ∑ j : Fin (n + 1),
          (C (p.eval (uniformGridNode n j)) *
            Lagrange.basis Finset.univ (uniformGridNode n) j).l1Norm :=
          l1Norm_sum_le _ _
    _ ≤ ∑ j : Fin (n + 1),
          |p.eval (uniformGridNode n j)| *
            (Lagrange.basis Finset.univ (uniformGridNode n) j).l1Norm := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simpa only [l1Norm_C, Real.norm_eq_abs] using
            l1Norm_mul_le (C (p.eval (uniformGridNode n j)))
              (Lagrange.basis Finset.univ (uniformGridNode n) j)
    _ ≤ ∑ j : Fin (n + 1),
          M * (Lagrange.basis Finset.univ (uniformGridNode n) j).l1Norm := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [uniformGridNode_apply]
          exact mul_le_mul_of_nonneg_right (hM j) (l1Norm_nonneg _)
    _ = (∑ j : Fin (n + 1), (Lagrange.basis Finset.univ (uniformGridNode n) j).l1Norm) * M := by
          rw [← Finset.mul_sum, mul_comm]
    _ ≤ (4 * Real.exp 1) ^ n / 2 * M :=
          mul_le_mul_of_nonneg_right
            (sum_l1Norm_lagrange_basis_uniformGridNode_le_half_pow hn) hM_nonneg

/-- **Sherstov's uniform-grid coefficient length bound**: if $n \ge 1$ and $p \in \mathbb{R}[X]$
has natural degree at most $n$ and satisfies $|p(j / n)| \le M$ for all
$j \in \mathrm{Fin}(n + 1)$, then $p.\mathrm{l1Norm} \le (4e)^n M$. -/
theorem l1Norm_le_of_abs_eval_uniformGrid_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]}
    (hp : p.natDegree ≤ n) {M : ℝ}
    (hM : ∀ j : Fin (n + 1), |p.eval ((j.val : ℝ) / n)| ≤ M) :
    p.l1Norm ≤ (4 * Real.exp 1) ^ n * M := by
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hpow_nonneg : 0 ≤ (4 * Real.exp 1) ^ n := by positivity
  have hhalf := l1Norm_le_half_pow_of_abs_eval_uniformGrid_le hn hp hM
  nlinarith

/-- **Uniform-grid individual coefficient bound**: if $n \ge 1$ and $p \in \mathbb{R}[X]$ has
natural degree at most $n$ and satisfies $|p(j / n)| \le M$ for all $j \in \mathrm{Fin}(n + 1)$,
then $|p_k| \le (4e)^n M$ for every $k \in \mathbb{N}$. -/
theorem abs_coeff_le_of_abs_eval_uniformGrid_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]}
    (hp : p.natDegree ≤ n) {M : ℝ}
    (hM : ∀ j : Fin (n + 1), |p.eval ((j.val : ℝ) / n)| ≤ M) (k : ℕ) :
    |p.coeff k| ≤ (4 * Real.exp 1) ^ n * M := by
  calc
    |p.coeff k| = ‖p.coeff k‖ := (Real.norm_eq_abs _).symm
    _ ≤ p.l1Norm := p.norm_coeff_le_l1Norm k
    _ ≤ (4 * Real.exp 1) ^ n * M := l1Norm_le_of_abs_eval_uniformGrid_le hn hp hM

/-- **Unit-interval $[0, 1]$ coefficient length bound**: for every $n \in \mathbb{N}$ (including
$n = 0$), if $p \in \mathbb{R}[X]$ has natural degree at most $n$ and satisfies $|p(x)| \le M$ for
all $x \in [0, 1]$, then $p.\mathrm{l1Norm} \le (4e)^n M$. -/
theorem l1Norm_le_of_abs_eval_Icc_zero_one_le {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) {M : ℝ}
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, |p.eval x| ≤ M) :
    p.l1Norm ≤ (4 * Real.exp 1) ^ n * M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hdeg0 : p.natDegree = 0 := Nat.le_zero.mp hp
    have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
    have h0 : |p.eval 0| ≤ M := hM 0 ⟨le_rfl, zero_le_one⟩
    have heval0 : p.eval 0 = p.coeff 0 := by
      conv_lhs => rw [hpC]
      exact eval_C
    rw [hpC, l1Norm_C, Real.norm_eq_abs, pow_zero, one_mul, ← heval0]
    exact h0
  · refine l1Norm_le_of_abs_eval_uniformGrid_le hn hp fun j ↦ ?_
    rw [← uniformGridNode_apply]
    exact hM (uniformGridNode n j) (uniformGridNode_mem_Icc hn j)

/-- **Unit-interval $[0, 1]$ individual coefficient bound**: for every $n \in \mathbb{N}$, if
$p \in \mathbb{R}[X]$ has natural degree at most $n$ and satisfies $|p(x)| \le M$ for all
$x \in [0, 1]$, then $|p_k| \le (4e)^n M$ for every $k \in \mathbb{N}$. -/
theorem abs_coeff_le_of_abs_eval_Icc_zero_one_le {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) {M : ℝ}
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, |p.eval x| ≤ M) (k : ℕ) :
    |p.coeff k| ≤ (4 * Real.exp 1) ^ n * M := by
  calc
    |p.coeff k| = ‖p.coeff k‖ := (Real.norm_eq_abs _).symm
    _ ≤ p.l1Norm := p.norm_coeff_le_l1Norm k
    _ ≤ (4 * Real.exp 1) ^ n * M := l1Norm_le_of_abs_eval_Icc_zero_one_le hp hM

end UniformGridCoeffBound

section IntervalRescaling

private lemma natDegree_C_add_C_mul_X_le (a c : ℝ) :
    (C a + C c * X).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact natDegree_mul_le.trans (by simp)

/-- **Affine pullback coefficient length bound on $[a, b]$**: for $a < b$, $n \in \mathbb{N}$, and
$p \in \mathbb{R}[X]$ of natural degree at most $n$ satisfying $|p(x)| \le M$ on $[a, b]$, the
rescaled polynomial $p(a + (b - a)X)$ on $[0, 1]$ has coefficient $\ell^1$-norm at most
$(4e)^n M$. -/
theorem l1Norm_comp_affine_le_of_abs_eval_Icc_le {n : ℕ} {a b : ℝ} (hab : a < b)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) {M : ℝ}
    (hM : ∀ x ∈ Set.Icc a b, |p.eval x| ≤ M) :
    (p.comp (C a + C (b - a) * X)).l1Norm ≤ (4 * Real.exp 1) ^ n * M := by
  have hsub_pos : 0 < b - a := sub_pos.mpr hab
  have hdeg : (p.comp (C a + C (b - a) * X)).natDegree ≤ n := by
    rw [natDegree_comp]
    exact (Nat.mul_le_mul_left _ (natDegree_C_add_C_mul_X_le a (b - a))).trans (by omega)
  refine l1Norm_le_of_abs_eval_Icc_zero_one_le hdeg fun t ht ↦ ?_
  rcases ht with ⟨ht0, ht1⟩
  have hx_mem : a + (b - a) * t ∈ Set.Icc a b :=
    ⟨by nlinarith, by nlinarith⟩
  simpa only [eval_comp, eval_add, eval_C, eval_mul, eval_X] using hM (a + (b - a) * t) hx_mem

/-- **Compact-interval $[a, b]$ coefficient length bound**: for $a < b$, $n \in \mathbb{N}$, and
$p \in \mathbb{R}[X]$ of natural degree at most $n$ satisfying $|p(x)| \le M$ for all
$x \in [a, b]$, we have
$p.\mathrm{l1Norm} \le \bigl(4e \max\bigl(1, (1 + |a|) / (b - a)\bigr)\bigr)^n M$. -/
theorem l1Norm_le_of_abs_eval_Icc_le {n : ℕ} {a b : ℝ} (hab : a < b)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) {M : ℝ}
    (hM : ∀ x ∈ Set.Icc a b, |p.eval x| ≤ M) :
    p.l1Norm ≤ (4 * Real.exp 1 * max 1 ((1 + |a|) / (b - a))) ^ n * M := by
  have hsub_pos : 0 < b - a := sub_pos.mpr hab
  have hsub_ne : b - a ≠ 0 := hsub_pos.ne'
  set q : ℝ[X] := p.comp (C a + C (b - a) * X)
  set r : ℝ[X] := C (1 / (b - a)) * X + C (-a / (b - a))
  have hqr : (C a + C (b - a) * X).comp r = X := by
    dsimp only [r]
    rw [add_comp, C_comp, mul_comp, C_comp, X_comp, mul_add, ← mul_assoc, ← C_mul, ← C_mul,
      add_comm (C ((b - a) * (1 / (b - a))) * X), ← add_assoc, ← C_add]
    have h1 : (b - a) * (1 / (b - a)) = 1 := mul_one_div_cancel hsub_ne
    have h0 : a + (b - a) * (-a / (b - a)) = 0 := by
      field_simp
      ring
    rw [h0, h1, C_0, zero_add, C_1, one_mul]
  have hp_eq : p = q.comp r := by
    dsimp only [q]
    rw [comp_assoc, hqr, comp_X]
  have hq_deg : q.natDegree ≤ n := by
    dsimp only [q]
    rw [natDegree_comp]
    exact (Nat.mul_le_mul_left _ (natDegree_C_add_C_mul_X_le a (b - a))).trans (by omega)
  have hr_len : r.l1Norm ≤ (1 + |a|) / (b - a) := by
    calc
      r.l1Norm ≤ ‖1 / (b - a)‖ + ‖-a / (b - a)‖ := l1Norm_C_mul_X_add_C_le _ _
      _ = (1 + |a|) / (b - a) := by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_one, abs_neg,
              abs_of_pos hsub_pos, add_div]
  have hmax_le : max 1 r.l1Norm ≤ max 1 ((1 + |a|) / (b - a)) :=
    max_le_max_left 1 hr_len
  have hpow_le :
      max 1 r.l1Norm ^ q.natDegree ≤ max 1 ((1 + |a|) / (b - a)) ^ n :=
    (pow_le_pow_left₀ (by positivity) hmax_le q.natDegree).trans
      (pow_le_pow_right₀ (le_max_left 1 _) hq_deg)
  have hq_len : q.l1Norm ≤ (4 * Real.exp 1) ^ n * M :=
    l1Norm_comp_affine_le_of_abs_eval_Icc_le hab hp hM
  calc
    p.l1Norm = (q.comp r).l1Norm := by rw [← hp_eq]
    _ ≤ q.l1Norm * max 1 r.l1Norm ^ q.natDegree := l1Norm_comp_le q r
    _ ≤ q.l1Norm * max 1 ((1 + |a|) / (b - a)) ^ n :=
          mul_le_mul_of_nonneg_left hpow_le q.l1Norm_nonneg
    _ ≤ ((4 * Real.exp 1) ^ n * M) * max 1 ((1 + |a|) / (b - a)) ^ n :=
          mul_le_mul_of_nonneg_right hq_len (pow_nonneg (by positivity) n)
    _ = (4 * Real.exp 1 * max 1 ((1 + |a|) / (b - a))) ^ n * M := by
          rw [mul_pow]
          ring

/-- **Compact-interval $[a, b]$ individual coefficient bound**: for $a < b$, $n \in \mathbb{N}$,
and $p \in \mathbb{R}[X]$ of natural degree at most $n$ satisfying $|p(x)| \le M$ for all
$x \in [a, b]$, every coefficient satisfies
$|p_k| \le \bigl(4e \max\bigl(1, (1 + |a|) / (b - a)\bigr)\bigr)^n M$. -/
theorem abs_coeff_le_of_abs_eval_Icc_le {n : ℕ} {a b : ℝ} (hab : a < b)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) {M : ℝ}
    (hM : ∀ x ∈ Set.Icc a b, |p.eval x| ≤ M) (k : ℕ) :
    |p.coeff k| ≤ (4 * Real.exp 1 * max 1 ((1 + |a|) / (b - a))) ^ n * M := by
  calc
    |p.coeff k| = ‖p.coeff k‖ := (Real.norm_eq_abs _).symm
    _ ≤ p.l1Norm := p.norm_coeff_le_l1Norm k
    _ ≤ (4 * Real.exp 1 * max 1 ((1 + |a|) / (b - a))) ^ n * M :=
          l1Norm_le_of_abs_eval_Icc_le hab hp hM

end IntervalRescaling

section SharpnessWitnesses

/-- **Degree-$0$ exactness witness**: for every constant polynomial $C(c) \in \mathbb{R}[X]$, the
bound `Polynomial.l1Norm_le_of_abs_eval_Icc_zero_one_le` at $n = 0$ and $M = |c|$ holds with exact
equality $(C c).\mathrm{l1Norm} = (4e)^0 |c|$. -/
theorem l1Norm_C_eq_pow_zero_mul_abs (c : ℝ) :
    (C c).l1Norm = (4 * Real.exp 1) ^ 0 * |c| := by
  rw [l1Norm_C, Real.norm_eq_abs, pow_zero, one_mul]

/-- **Degree-$1$ length amplification witness on $[0, 1]$**: the linear polynomial $p(X) = 1 - 2X$
has natural degree $1$ and satisfies $|p(x)| \le 1$ for all $x \in [0, 1]$, whereas
$p.\mathrm{l1Norm} = 3 > 1$. -/
theorem abs_eval_one_sub_two_X_le_one_and_l1Norm_eq_three :
    (1 - C (2 : ℝ) * X).natDegree = 1 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |(1 - C (2 : ℝ) * X).eval x| ≤ 1) ∧
      (1 - C (2 : ℝ) * X).l1Norm = 3 := by
  have hdeg : (1 - C (2 : ℝ) * X).natDegree = 1 := by
    have hle : (1 - C (2 : ℝ) * X).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact natDegree_mul_le.trans (by simp)
    have hge : 1 ≤ (1 - C (2 : ℝ) * X).natDegree := by
      refine le_natDegree_of_ne_zero ?_
      rw [coeff_sub, coeff_one, coeff_C_mul, coeff_X_one]
      norm_num
    omega
  refine ⟨hdeg, ?_, ?_⟩
  · rintro x ⟨hx0, hx1⟩
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [l1Norm_eq_sum_range, hdeg, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [coeff_sub, coeff_C_mul, coeff_X_zero, mul_zero, sub_zero, Nat.one_ne_zero,
      ↓reduceIte, coeff_one, coeff_X_one, mul_one, zero_sub, Real.norm_eq_abs]
    norm_num

/-- **Necessity of the degree hypothesis $p.\mathrm{natDegree} \le n$ on the uniform grid**: at
$n = 1$, the quadratic polynomial $p(X) = X(X - 1)$ has natural degree $2$, vanishes at both
uniform grid nodes $j / 1 \in \{0, 1\}$ ($M = 0$), and yet satisfies $p.\mathrm{l1Norm} = 2 > 0$. -/
theorem eval_X_mul_X_sub_one_uniformGrid_eq_zero_and_l1Norm_eq_two :
    (X * (X - 1) : ℝ[X]).natDegree = 2 ∧
      (∀ j : Fin (1 + 1), (X * (X - 1) : ℝ[X]).eval ((j.val : ℝ) / 1) = 0) ∧
      (X * (X - 1) : ℝ[X]).l1Norm = 2 := by
  have hexpand : (X * (X - 1) : ℝ[X]) = X ^ 2 - X := by ring
  have hdeg : (X * (X - 1) : ℝ[X]).natDegree = 2 := by
    rw [hexpand]
    have hlt : (X : ℝ[X]).natDegree < (X ^ 2 : ℝ[X]).natDegree := by simp
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  refine ⟨hdeg, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp
  · rw [l1Norm_eq_sum_range, hdeg, hexpand, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [coeff_sub, coeff_X_pow, coeff_X, Real.norm_eq_abs]
    norm_num

/-- **Necessity of strict interval nondegeneracy $a < b$**: on the degenerate singleton interval
$[0, 0]$, the monomial $X \in \mathbb{R}[X]$ has natural degree $1$ and satisfies $|X(x)| \le 0$
for all $x \in [0, 0]$, whereas $X.\mathrm{l1Norm} = 1 > 0$. -/
theorem eval_X_Icc_zero_zero_eq_zero_and_l1Norm_eq_one :
    (X : ℝ[X]).natDegree = 1 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 0, |(X : ℝ[X]).eval x| ≤ 0) ∧
      (X : ℝ[X]).l1Norm = 1 := by
  refine ⟨natDegree_X, ?_, l1Norm_X⟩
  rintro x ⟨hx0, hx1⟩
  obtain rfl : x = 0 := le_antisymm hx1 hx0
  simp

end SharpnessWitnesses

end Polynomial
