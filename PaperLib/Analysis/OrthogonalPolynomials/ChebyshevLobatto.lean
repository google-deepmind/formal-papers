module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Chebyshev--Gauss--Lobatto Nodes and Collocation Differentiation

Chebyshev--Gauss--Lobatto (CGL) nodes on `[-1, 1]`, their exact polynomial root characterization
via `(1 - X ^ 2) * T'_{N - 1}(X)`, and nodal Lagrange collocation differentiation matrices with
zero row-sums and submatrix left-inverse identities:

1. **Chebyshev--Gauss--Lobatto nodes (`Polynomial.Chebyshev.cglNode`)**: defined on `Fin N` by
   `0` for degenerate `N ≤ 1` and `-Real.cos (k / (N - 1) * Real.pi)` for `2 ≤ N`, with
   endpoint attainment (`-1` and `1`), reflection symmetry `cglNode N k.rev = -cglNode N k`,
   strict monotonicity on `Fin N`, containment in `[-1, 1]` and `(-1, 1)`, and Chebyshev
   extremum values `(T ℝ (N - 1)).eval (cglNode N k) = (-1) ^ (N - 1 - k)`.
2. **Exact polynomial root characterization**: for `2 ≤ N`,
   `(1 - X ^ 2) * (T ℝ (N - 1)).derivative` is nonzero of degree `N` whose real root multiset
   equals the image of `cglNode N`, yielding
   `Polynomial.Chebyshev.mem_roots_one_sub_X_sq_mul_derivative_T_iff` and
   `Polynomial.Chebyshev.isRoot_one_sub_X_sq_mul_derivative_T_iff`.
3. **Lagrange derivative calculus and collocation differentiation**
   (`Lagrange.collocationDiffMatrix`): vanishing of the sum of Lagrange basis derivatives
   (`Lagrange.sum_derivative_basis_eq_zero`), polynomial derivative reproduction
   (`Lagrange.eval_derivative_interpolate_eq_sum`,
   `Lagrange.collocationDiffMatrix_mulVec_eval_poly`), zero row-sum
   (`Lagrange.collocationDiffMatrix_mulVec_one`), and the initial-column elimination
   identities `L *ᵥ d₀ = -1` and `D₂⁻¹ *ᵥ d₀ = -1` for left-invertible and square-invertible
   remaining-column submatrices
   (`Lagrange.left_inv_mulVec_col_zero_eq_neg_one`,
   `Lagrange.submatrix_inv_mulVec_col_zero_eq_neg_one`).
4. **Non-vacuity and sharpness witnesses**: explicit `N = 3` CGL nodes `![-1, 0, 1]`,
   boundary-factor sharpness contrasting `(1 - X ^ 2) * T'_2` against `(1 - X) ^ 2 * T'_2` at
   `-1`, and collocation differentiation witnesses on the 2-node Legendre--Gauss--Radau grid and
   the 3-node CGL grid.

## Main declarations

* `Polynomial.Chebyshev.cglNode`, `Polynomial.Chebyshev.cglNode_def`,
  `Polynomial.Chebyshev.cglNode_apply`, `Polynomial.Chebyshev.cglNode_of_le_one`,
  `Polynomial.Chebyshev.cglNode_of_two_le`, `Polynomial.Chebyshev.cglNode_zero`,
  `Polynomial.Chebyshev.cglNode_last`, `Polynomial.Chebyshev.cglNode_rev`,
  `Polynomial.Chebyshev.strictMono_cglNode`, `Polynomial.Chebyshev.injective_cglNode`,
  `Polynomial.Chebyshev.cglNode_mem_Icc`, `Polynomial.Chebyshev.cglNode_interior_mem_Ioo`,
  `Polynomial.Chebyshev.eval_T_cglNode`.
* `Polynomial.Chebyshev.one_sub_X_sq_mul_derivative_T_ne_zero`,
  `Polynomial.Chebyshev.natDegree_one_sub_X_sq_mul_derivative_T`,
  `Polynomial.Chebyshev.roots_one_sub_X_sq_mul_derivative_T`,
  `Polynomial.Chebyshev.mem_roots_one_sub_X_sq_mul_derivative_T_iff`,
  `Polynomial.Chebyshev.isRoot_one_sub_X_sq_mul_derivative_T_iff`.
* `Lagrange.sum_derivative_basis_eq_zero`, `Lagrange.eval_derivative_interpolate_eq_sum`,
  `Lagrange.collocationDiffMatrix`, `Lagrange.collocationDiffMatrix_def`,
  `Lagrange.collocationDiffMatrix_apply`, `Lagrange.collocationDiffMatrix_mulVec_eval_poly`,
  `Lagrange.collocationDiffMatrix_mulVec_one`, `Lagrange.submatrix_mulVec_one_add_col_zero`,
  `Lagrange.left_inv_mulVec_col_zero_eq_neg_one`,
  `Lagrange.submatrix_inv_mulVec_col_zero_eq_neg_one`.
* `Polynomial.Chebyshev.cglNode_three_eq`,
  `Polynomial.Chebyshev.cglNode_three_root_sharpness_witness`,
  `Lagrange.radau_two_collocationDiffMatrix_witness`,
  `Lagrange.cgl_three_collocationDiffMatrix_witness`.

## References

* Danylo Malyuta, Yue Yu, Purnanand Elango, Behçet Açıkmeşe, *Advances in Trajectory
  Optimization for Space Vehicle Control*, arXiv:2108.02335 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Polynomial

/-! ### Section 1: Chebyshev--Gauss--Lobatto Nodes and Root Characterization -/

namespace Polynomial.Chebyshev

open Polynomial

/-- The `k`-th Chebyshev--Gauss--Lobatto (CGL) node on `[-1, 1]` for `N` points, ordered
strictly increasingly from `-1` to `1` via `-Real.cos ((k : ℝ) / ((N : ℝ) - 1) * Real.pi)` when
`2 ≤ N`, and totalized to `0` when `N ≤ 1`. -/
noncomputable def cglNode (N : ℕ) (k : Fin N) : ℝ :=
  if N ≤ 1 then 0 else -Real.cos ((k : ℝ) / ((N : ℝ) - 1) * Real.pi)

/-- Definitional unfolding of `Polynomial.Chebyshev.cglNode`. -/
theorem cglNode_def (N : ℕ) :
    cglNode N =
      fun (k : Fin N) ↦ if N ≤ 1 then 0 else -Real.cos ((k : ℝ) / ((N : ℝ) - 1) * Real.pi) :=
  rfl

/-- Pointwise evaluation of `Polynomial.Chebyshev.cglNode`. -/
@[simp, grind =]
theorem cglNode_apply (N : ℕ) (k : Fin N) :
    cglNode N k = if N ≤ 1 then 0 else -Real.cos ((k : ℝ) / ((N : ℝ) - 1) * Real.pi) :=
  rfl

/-- For degenerate node counts `N ≤ 1`, `Polynomial.Chebyshev.cglNode` evaluates to `0`. -/
theorem cglNode_of_le_one {N : ℕ} (hN : N ≤ 1) (k : Fin N) : cglNode N k = 0 := by
  simp [hN]

/-- For `2 ≤ N`, `cglNode N k = -Real.cos ((k : ℝ) / ((N : ℝ) - 1) * Real.pi)`. -/
theorem cglNode_of_two_le {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    cglNode N k = -Real.cos ((k : ℝ) / ((N : ℝ) - 1) * Real.pi) := by
  simp [show ¬ N ≤ 1 by omega]

/-- For `2 ≤ N`, the initial CGL node (`k = 0`) equals `-1`. -/
theorem cglNode_zero {N : ℕ} (hN : 2 ≤ N) : cglNode N ⟨0, by omega⟩ = -1 := by
  rw [cglNode_of_two_le hN]
  simp

/-- For `2 ≤ N`, the final CGL node (`k = N - 1`) equals `1`. -/
theorem cglNode_last {N : ℕ} (hN : 2 ≤ N) : cglNode N ⟨N - 1, by omega⟩ = 1 := by
  rw [cglNode_of_two_le hN]
  have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast, div_self hN1, one_mul, Real.cos_pi, neg_neg]

/-- Reflection symmetry of CGL nodes: `cglNode N k.rev = -cglNode N k` for all `N : ℕ` and
`k : Fin N`. -/
theorem cglNode_rev (N : ℕ) (k : Fin N) : cglNode N k.rev = -cglNode N k := by
  by_cases hN : N ≤ 1
  · simp [hN]
  · have hN2 : 2 ≤ N := by omega
    have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
    have hk_le : k.val ≤ N - 1 := Nat.le_pred_of_lt k.isLt
    have hrev : ((k.rev : ℕ) : ℝ) = (N : ℝ) - 1 - (k : ℝ) := by
      rw [Fin.val_rev, show N - (k.val + 1) = N - 1 - k.val by omega, Nat.cast_sub hk_le,
        Nat.cast_sub (by omega), Nat.cast_one]
    have hang : ((k.rev : ℕ) : ℝ) / ((N : ℝ) - 1) * Real.pi =
        Real.pi - (k : ℝ) / ((N : ℝ) - 1) * Real.pi := by
      rw [hrev]
      field_simp
    rw [cglNode_of_two_le hN2, cglNode_of_two_le hN2, hang, Real.cos_pi_sub, neg_neg]

/-- For `2 ≤ N`, the CGL nodes `cglNode N : Fin N → ℝ` are strictly increasing on `Fin N`. -/
theorem strictMono_cglNode {N : ℕ} (hN : 2 ≤ N) : StrictMono (cglNode N) := by
  intro i j hij
  have hden : (0 : ℝ) < (N : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
    linarith
  have hmem : ∀ r : Fin N, (r : ℝ) / ((N : ℝ) - 1) * Real.pi ∈ Set.Icc 0 Real.pi := fun r ↦ by
    have hr_le : (r : ℝ) ≤ (N : ℝ) - 1 := by
      have hr : r.val ≤ N - 1 := Nat.le_pred_of_lt r.isLt
      have hcast : (r.val : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hr
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
    exact ⟨by positivity, mul_le_of_le_one_left Real.pi_pos.le ((div_le_one hden).mpr hr_le)⟩
  have hθ : (i : ℝ) / ((N : ℝ) - 1) * Real.pi < (j : ℝ) / ((N : ℝ) - 1) * Real.pi := by
    have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    gcongr
  rw [cglNode_of_two_le hN i, cglNode_of_two_le hN j, neg_lt_neg_iff]
  exact Real.strictAntiOn_cos (hmem i) (hmem j) hθ

/-- For `2 ≤ N`, the CGL nodes `cglNode N : Fin N → ℝ` are pairwise distinct. -/
theorem injective_cglNode {N : ℕ} (hN : 2 ≤ N) : Function.Injective (cglNode N) :=
  (strictMono_cglNode hN).injective

/-- Every CGL node lies in the closed unit interval `[-1, 1]`. -/
theorem cglNode_mem_Icc (N : ℕ) (k : Fin N) : cglNode N k ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hN : N ≤ 1
  · rw [cglNode_of_le_one hN]
    exact ⟨by norm_num, by norm_num⟩
  · rw [cglNode_of_two_le (by omega)]
    exact ⟨neg_le_neg (Real.cos_le_one _), neg_le.mp (Real.neg_one_le_cos _)⟩

/-- Every interior CGL node (`0 < k.val` and `k.val < N - 1`, `2 ≤ N`) lies in the open unit
interval `(-1, 1)`. -/
theorem cglNode_interior_mem_Ioo {N : ℕ} (hN : 2 ≤ N) {k : Fin N}
    (hk0 : 0 < k.val) (hkN : k.val < N - 1) :
    cglNode N k ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨by rw [← cglNode_zero hN]; exact strictMono_cglNode hN hk0,
   by rw [← cglNode_last hN]; exact strictMono_cglNode hN hkN⟩

/-- Extremum identity for Chebyshev polynomials of the first kind at CGL nodes: for `2 ≤ N` and
every `k : Fin N`, `(T ℝ (N - 1)).eval (cglNode N k) = (-1 : ℝ) ^ (N - 1 - k.val)`. -/
theorem eval_T_cglNode {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    (T ℝ (N - 1)).eval (cglNode N k) = (-1 : ℝ) ^ (N - 1 - k.val) := by
  have hN1_ne : N - 1 ≠ 0 := by omega
  have hN1_sub : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
  have hk_le : k.val ≤ N - 1 := Nat.le_pred_of_lt k.isLt
  have hsub_cast : ((N - 1 - k.val : ℕ) : ℝ) = (N : ℝ) - 1 - (k : ℝ) := by
    rw [Nat.cast_sub hk_le, Nat.cast_sub (by omega), Nat.cast_one]
  have hden_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcos : cglNode N k =
      Real.cos (((N - 1 - k.val : ℕ) : ℝ) * Real.pi / ((N - 1 : ℕ) : ℝ)) := by
    rw [cglNode_of_two_le hN]
    have hang : ((N - 1 - k.val : ℕ) : ℝ) * Real.pi / ((N - 1 : ℕ) : ℝ) =
        Real.pi - (k : ℝ) / ((N : ℝ) - 1) * Real.pi := by
      rw [hsub_cast, hden_cast]
      field_simp [hN1_sub]
    rw [hang, Real.cos_pi_sub]
  have hz : (N : ℤ) - 1 = ((N - 1 : ℕ) : ℤ) := by omega
  rw [hcos, hz, eval_T_real_cos_int_mul_pi_div hN1_ne, Int.cast_negOnePow_natCast]

private lemma one_sub_X_sq_ne_zero_real : (1 - Polynomial.X ^ 2 : ℝ[X]) ≠ 0 := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  norm_num at h0

private lemma natDegree_one_sub_X_sq_real :
    (1 - Polynomial.X ^ 2 : ℝ[X]).natDegree = 2 := by
  rw [show (1 - Polynomial.X ^ 2 : ℝ[X]) = -(Polynomial.X ^ 2 - Polynomial.C (1 : ℝ)) by
    simp only [map_one]; ring, Polynomial.natDegree_neg]
  exact Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (1 : ℝ))

private lemma derivative_T_pred_eq {N : ℕ} (hN : 2 ≤ N) :
    (T ℝ (N - 1)).derivative =
      Polynomial.C ((N - 1 : ℕ) : ℝ) * U ℝ ((N : ℤ) - 2) := by
  have hderiv := T_derivative_eq_U (R := ℝ) ((N : ℤ) - 1)
  have hc : (((N : ℤ) - 1 : ℤ) : ℝ[X]) = Polynomial.C ((N - 1 : ℕ) : ℝ) := by
    rw [Polynomial.C_eq_natCast, Nat.cast_sub (by omega), Nat.cast_one]
    push_cast
    rfl
  rw [hderiv, hc, show (N : ℤ) - 1 - 1 = (N : ℤ) - 2 by ring]

/-- For `2 ≤ N`, the CGL boundary-derivative polynomial `(1 - X ^ 2) * T'_{N - 1}(X)` in `ℝ[X]` is
nonzero. -/
theorem one_sub_X_sq_mul_derivative_T_ne_zero {N : ℕ} (hN : 2 ≤ N) :
    (1 - Polynomial.X ^ 2) * (T ℝ (N - 1)).derivative ≠ 0 := by
  rw [derivative_T_pred_eq hN]
  have hc : Polynomial.C ((N - 1 : ℕ) : ℝ) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hU : U ℝ ((N : ℤ) - 2) ≠ 0 := U_ne_zero ℝ ((N : ℤ) - 2) (by omega)
  exact mul_ne_zero one_sub_X_sq_ne_zero_real (mul_ne_zero hc hU)

/-- For `2 ≤ N`, the CGL boundary-derivative polynomial `(1 - X ^ 2) * T'_{N - 1}(X)` has exact
natural degree `N`. -/
theorem natDegree_one_sub_X_sq_mul_derivative_T {N : ℕ} (hN : 2 ≤ N) :
    ((1 - Polynomial.X ^ 2) * (T ℝ (N - 1)).derivative).natDegree = N := by
  have hc_ne : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hU_ne : U ℝ ((N : ℤ) - 2) ≠ 0 := U_ne_zero ℝ ((N : ℤ) - 2) (by omega)
  have hd_ne : (T ℝ (N - 1)).derivative ≠ 0 := by
    rw [derivative_T_pred_eq hN]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) hU_ne
  rw [Polynomial.natDegree_mul one_sub_X_sq_ne_zero_real hd_ne,
    natDegree_one_sub_X_sq_real, derivative_T_pred_eq hN,
    Polynomial.natDegree_C_mul hc_ne, natDegree_U]
  have hnat : (N : ℤ) - 2 + 1 = ((N - 1 : ℕ) : ℤ) := by omega
  rw [hnat, Int.natAbs_natCast]
  omega

/-- For `2 ≤ N`, the root multiset of `(1 - X ^ 2) * T'_{N - 1}(X)` in `ℝ` equals the image
multiset of `cglNode N`. -/
theorem roots_one_sub_X_sq_mul_derivative_T {N : ℕ} (hN : 2 ≤ N) :
    ((1 - Polynomial.X ^ 2) * (T ℝ (N - 1)).derivative).roots =
      (Finset.univ.image (cglNode N)).val := by
  refine Polynomial.roots_eq_of_degree_eq_card (fun x hx ↦ ?_) ?_
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    by_cases hk0 : k.val = 0
    · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk, cglNode_zero hN]
      simp
    · by_cases hkN : k.val = N - 1
      · have hk : k = ⟨N - 1, by omega⟩ := Fin.ext hkN
        rw [hk, cglNode_last hN]
        simp
      · have hk_lt : k.val < N - 1 := lt_of_le_of_ne (Nat.le_pred_of_lt k.isLt) hkN
        let j : ℕ := N - 2 - k.val
        have hj_lt : j < N - 2 := by omega
        have hk_le : k.val ≤ N - 1 := Nat.le_pred_of_lt k.isLt
        have hnum : ((j + 1 : ℕ) : ℝ) = (N : ℝ) - 1 - (k : ℝ) := by
          have hj1 : j + 1 = N - 1 - k.val := by omega
          rw [hj1, Nat.cast_sub hk_le, Nat.cast_sub (by omega), Nat.cast_one]
        have hden : (((N - 2 : ℕ) + 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          have hsub : (N - 2 : ℕ) + 1 = N - 1 := by omega
          rw [hsub, Nat.cast_sub (by omega), Nat.cast_one]
        have hcos : cglNode N k =
            Real.cos ((j + 1 : ℝ) * Real.pi / ((N - 2 : ℕ) + 1 : ℝ)) := by
          rw [cglNode_of_two_le hN]
          have hang : (j + 1 : ℝ) * Real.pi / ((N - 2 : ℕ) + 1 : ℝ) =
              Real.pi - (k : ℝ) / ((N : ℝ) - 1) * Real.pi := by
            have hj_cast : (j + 1 : ℝ) = ((j + 1 : ℕ) : ℝ) := by push_cast; rfl
            have hden_cast : ((N - 2 : ℕ) + 1 : ℝ) = (((N - 2 : ℕ) + 1 : ℕ) : ℝ) := by
              push_cast; rfl
            have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr (by omega))
            rw [hj_cast, hden_cast, hnum, hden]
            field_simp [hN1]
          rw [hang, Real.cos_pi_sub]
        have hmem_U : cglNode N k ∈ (U ℝ (N - 2 : ℕ)).roots := by
          rw [roots_U_real (N - 2), Finset.mem_val, Finset.mem_image]
          exact ⟨j, Finset.mem_range.mpr hj_lt, hcos.symm⟩
        have hzU : ((N - 2 : ℕ) : ℤ) = (N : ℤ) - 2 := by omega
        have heval_U : (U ℝ ((N : ℤ) - 2)).eval (cglNode N k) = 0 := by
          rw [← hzU]
          exact (Polynomial.mem_roots (U_ne_zero ℝ (N - 2 : ℕ) (by omega))).mp hmem_U
        simp only [Polynomial.eval_mul, derivative_T_pred_eq hN, heval_U, mul_zero]
  · rw [Polynomial.degree_eq_natDegree (one_sub_X_sq_mul_derivative_T_ne_zero hN),
      natDegree_one_sub_X_sq_mul_derivative_T hN,
      Finset.card_image_of_injective _ (injective_cglNode hN), Finset.card_univ,
      Fintype.card_fin]

/-- Exact real root characterization of CGL nodes: for `2 ≤ N`, a real number `x` is a root in
`((1 - X ^ 2) * (T ℝ (N - 1)).derivative).roots` if and only if `x = cglNode N k` for some
`k : Fin N`. -/
theorem mem_roots_one_sub_X_sq_mul_derivative_T_iff {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    x ∈ ((1 - Polynomial.X ^ 2) * (T ℝ (N - 1)).derivative).roots ↔
      ∃ k : Fin N, cglNode N k = x := by
  rw [roots_one_sub_X_sq_mul_derivative_T hN, Finset.mem_val, Finset.mem_image]
  simp

/-- Pointwise root-vanishing characterization of CGL nodes: for `2 ≤ N`,
`((1 - X ^ 2) * (T ℝ (N - 1)).derivative).IsRoot x` if and only if `x = cglNode N k` for some
`k : Fin N`. -/
theorem isRoot_one_sub_X_sq_mul_derivative_T_iff {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    ((1 - Polynomial.X ^ 2) * (T ℝ (N - 1)).derivative).IsRoot x ↔
      ∃ k : Fin N, cglNode N k = x := by
  rw [← Polynomial.mem_roots (one_sub_X_sq_mul_derivative_T_ne_zero hN)]
  exact mem_roots_one_sub_X_sq_mul_derivative_T_iff hN x

end Polynomial.Chebyshev

/-! ### Section 2: Lagrange Basis Derivatives and Collocation Differentiation Matrices -/

namespace Lagrange

open scoped Matrix

section LagrangeDerivatives

variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]

/-- Over any field `F`, if `v : ι → F` is injective on a finite set `s : Finset ι`, the formal
derivatives of the Lagrange basis polynomials sum to `0` in `F[X]`. -/
theorem sum_derivative_basis_eq_zero {s : Finset ι} {v : ι → F} (hvs : Set.InjOn v s) :
    ∑ i ∈ s, (Lagrange.basis s v i).derivative = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [← map_sum, Lagrange.sum_basis hvs hs, Polynomial.derivative_one]

/-- Exact derivative reproduction for Lagrange interpolation: for injective nodes `v` on `s` and
any polynomial `p : F[X]` with `p.degree < s.card`,
`∑ i ∈ s, p.eval (v i) * (Lagrange.basis s v i).derivative.eval x = p.derivative.eval x`. -/
theorem eval_derivative_interpolate_eq_sum {s : Finset ι} {v : ι → F} (hvs : Set.InjOn v s)
    {p : F[X]} (hp : p.degree < s.card) (x : F) :
    ∑ i ∈ s, p.eval (v i) * (Lagrange.basis s v i).derivative.eval x = p.derivative.eval x := by
  have hinterp := congrArg Polynomial.derivative (Lagrange.eq_interpolate hvs hp)
  simp only [Lagrange.interpolate_apply, map_sum, Polynomial.derivative_C_mul] at hinterp
  have heval := congrArg (Polynomial.eval x) hinterp
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at heval
  exact heval.symm

end LagrangeDerivatives

section CollocationDiffMatrix

/-- Rectangular nodal Lagrange collocation differentiation matrix `D ∈ ℝ^{M × N}` interpolating
at `τ : Fin N → ℝ` and differentiating at collocation points `c : Fin M → ℝ`:
`D j i = (Lagrange.basis Finset.univ τ i).derivative.eval (c j)`. -/
noncomputable def collocationDiffMatrix {N M : ℕ} (τ : Fin N → ℝ) (c : Fin M → ℝ) :
    Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun j i ↦ (Lagrange.basis Finset.univ τ i).derivative.eval (c j)

/-- Definitional unfolding of `Lagrange.collocationDiffMatrix`. -/
theorem collocationDiffMatrix_def {N M : ℕ} (τ : Fin N → ℝ) (c : Fin M → ℝ) :
    collocationDiffMatrix τ c =
      Matrix.of fun j i ↦ (Lagrange.basis Finset.univ τ i).derivative.eval (c j) :=
  rfl

/-- Entrywise evaluation of `Lagrange.collocationDiffMatrix`. -/
@[simp, grind =]
theorem collocationDiffMatrix_apply {N M : ℕ} (τ : Fin N → ℝ) (c : Fin M → ℝ)
    (j : Fin M) (i : Fin N) :
    collocationDiffMatrix τ c j i =
      (Lagrange.basis Finset.univ τ i).derivative.eval (c j) :=
  rfl

/-- Exact polynomial differentiation for `Lagrange.collocationDiffMatrix`: for injective
interpolation nodes `τ : Fin N → ℝ` and any polynomial `p : ℝ[X]` with `p.degree < N`,
multiplying `collocationDiffMatrix τ c` by nodal values `i ↦ p.eval (τ i)` yields
`j ↦ p.derivative.eval (c j)`. -/
theorem collocationDiffMatrix_mulVec_eval_poly {N M : ℕ} {τ : Fin N → ℝ}
    (hτ : Function.Injective τ) (c : Fin M → ℝ) {p : ℝ[X]} (hp : p.degree < N) :
    collocationDiffMatrix τ c *ᵥ (fun i ↦ p.eval (τ i)) = fun j ↦ p.derivative.eval (c j) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, collocationDiffMatrix_apply]
  have hdeg : p.degree < (Finset.univ : Finset (Fin N)).card := by simpa using hp
  simpa [mul_comm] using eval_derivative_interpolate_eq_sum hτ.injOn hdeg (c j)

/-- Zero row-sum property of `Lagrange.collocationDiffMatrix`: for any injective interpolation
nodes `τ : Fin N → ℝ` and any collocation nodes `c : Fin M → ℝ`,
`collocationDiffMatrix τ c *ᵥ (fun _ ↦ 1) = 0`. -/
theorem collocationDiffMatrix_mulVec_one {N M : ℕ} {τ : Fin N → ℝ}
    (hτ : Function.Injective τ) (c : Fin M → ℝ) :
    collocationDiffMatrix τ c *ᵥ (fun _ ↦ 1) = 0 := by
  ext j
  simp only [Matrix.mulVec, dotProduct, collocationDiffMatrix_apply, mul_one, Pi.zero_apply]
  rw [← Polynomial.eval_finsetSum, sum_derivative_basis_eq_zero hτ.injOn, Polynomial.eval_zero]

/-- Initial-column split of the zero row-sum identity for `2 ≤ N`: letting `D₂` denote the
`M × (N - 1)` submatrix of `collocationDiffMatrix τ c` on columns `1, ..., N - 1` and `d₀` denote
column `0`, one has `D₂ *ᵥ (fun _ ↦ 1) + d₀ = 0`. -/
theorem submatrix_mulVec_one_add_col_zero {N M : ℕ} (hN : 2 ≤ N) {τ : Fin N → ℝ}
    (hτ : Function.Injective τ) (c : Fin M → ℝ) :
    (collocationDiffMatrix τ c).submatrix id (fun k : Fin (N - 1) ↦ (⟨k.val + 1, by omega⟩ : Fin N))
        *ᵥ (fun _ ↦ 1) +
      (fun j ↦ collocationDiffMatrix τ c j ⟨0, by omega⟩) = 0 := by
  have hrow := collocationDiffMatrix_mulVec_one hτ c
  ext j
  have hj := congrFun hrow j
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at hj
  let e : Fin ((N - 1) + 1) ≃ Fin N := finCongr (by omega)
  have he0 : e 0 = ⟨0, by omega⟩ := Fin.ext rfl
  have hesucc : ∀ k : Fin (N - 1), e k.succ = ⟨k.val + 1, by omega⟩ := fun k ↦ Fin.ext rfl
  have hsplit : ∑ i : Fin N, collocationDiffMatrix τ c j i =
      collocationDiffMatrix τ c j ⟨0, by omega⟩ +
        ∑ k : Fin (N - 1), collocationDiffMatrix τ c j ⟨k.val + 1, by omega⟩ := by
    rw [← Equiv.sum_comp e, Fin.sum_univ_succ, he0]
    simp_rw [hesucc]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, mul_one,
    Pi.zero_apply]
  linarith

/-- Left-inverse elimination identity for `Lagrange.collocationDiffMatrix`: for `2 ≤ N` and
injective `τ : Fin N → ℝ`, if `L : Matrix (Fin (N - 1)) (Fin M) ℝ` is a left inverse to the
remaining-columns submatrix `D₂`, then `L *ᵥ d₀ = fun _ ↦ -1`. -/
theorem left_inv_mulVec_col_zero_eq_neg_one {N M : ℕ} (hN : 2 ≤ N) {τ : Fin N → ℝ}
    (hτ : Function.Injective τ) (c : Fin M → ℝ) (L : Matrix (Fin (N - 1)) (Fin M) ℝ)
    (hL : L * (collocationDiffMatrix τ c).submatrix id
      (fun k : Fin (N - 1) ↦ (⟨k.val + 1, by omega⟩ : Fin N)) = 1) :
    L *ᵥ (fun j ↦ collocationDiffMatrix τ c j ⟨0, by omega⟩) = fun _ ↦ -1 := by
  have hsum := congrArg (L *ᵥ ·) (submatrix_mulVec_one_add_col_zero hN hτ c)
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec, Matrix.mulVec_zero] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

/-- Square-invertible elimination identity for `Lagrange.collocationDiffMatrix`: for `2 ≤ N`,
injective `τ : Fin N → ℝ`, and `M = N - 1` collocation nodes `c : Fin (N - 1) → ℝ`, if the
remaining-columns submatrix `D₂` is a unit (`IsUnit D₂`), then `D₂⁻¹ *ᵥ d₀ = fun _ ↦ -1`. -/
theorem submatrix_inv_mulVec_col_zero_eq_neg_one {N : ℕ} (hN : 2 ≤ N) {τ : Fin N → ℝ}
    (hτ : Function.Injective τ) (c : Fin (N - 1) → ℝ)
    (hUnit : IsUnit ((collocationDiffMatrix τ c).submatrix id
      (fun k : Fin (N - 1) ↦ (⟨k.val + 1, by omega⟩ : Fin N)))) :
    ((collocationDiffMatrix τ c).submatrix id
      (fun k : Fin (N - 1) ↦ (⟨k.val + 1, by omega⟩ : Fin N)))⁻¹ *ᵥ
      (fun j ↦ collocationDiffMatrix τ c j ⟨0, by omega⟩) = fun _ ↦ -1 :=
  left_inv_mulVec_col_zero_eq_neg_one hN hτ c _
    (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit))

end CollocationDiffMatrix

end Lagrange

/-! ### Section 3: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

namespace Polynomial.Chebyshev

open Polynomial

/-- Concrete `N = 3` CGL witness: `cglNode 3 = ![-1, 0, 1]`, and `T_2` attains the alternating
extrema `(1, -1, 1)` at these three nodes. -/
theorem cglNode_three_eq :
    cglNode 3 = ![-1, 0, 1] ∧
      (T ℝ 2).eval (cglNode 3 0) = 1 ∧
      (T ℝ 2).eval (cglNode 3 1) = -1 ∧
      (T ℝ 2).eval (cglNode 3 2) = 1 := by
  have hcgl : cglNode 3 = ![-1, 0, 1] := by
    funext k
    fin_cases k
    · rw [cglNode_of_two_le (by omega)]
      simp
    · dsimp
      rw [show ((1 : ℕ) : ℝ) / (3 - 1) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two,
        neg_zero]
    · rw [cglNode_of_two_le (by omega)]
      norm_num [show (2 : ℝ) / ((3 : ℝ) - 1) * Real.pi = Real.pi by ring]
  refine ⟨hcgl, ?_, ?_, ?_⟩
  · rw [show (2 : ℤ) = ((3 : ℕ) : ℤ) - 1 by rfl, eval_T_cglNode (N := 3) (by omega) 0]
    norm_num
  · rw [show (2 : ℤ) = ((3 : ℕ) : ℤ) - 1 by rfl, eval_T_cglNode (N := 3) (by omega) 1]
    norm_num
  · rw [show (2 : ℤ) = ((3 : ℕ) : ℤ) - 1 by rfl, eval_T_cglNode (N := 3) (by omega) 2]
    norm_num

/-- Sharpness witness for the boundary factor `1 - X ^ 2` at `N = 3`: `-1` is a root of
`(1 - X ^ 2) * T'_2(X)`, whereas `((1 - X) ^ 2 * T'_2(X))(-1) = -16 ≠ 0`, so `-1` is not a root
of `(1 - X) ^ 2 * T'_2(X)`. -/
theorem cglNode_three_root_sharpness_witness :
    (-1 : ℝ) ∈ ((1 - Polynomial.X ^ 2) * (T ℝ 2).derivative).roots ∧
      ((1 - Polynomial.X) ^ 2 * (T ℝ 2).derivative).eval (-1) = -16 ∧
      (-1 : ℝ) ∉ ((1 - Polynomial.X) ^ 2 * (T ℝ 2).derivative).roots := by
  have hmem : (-1 : ℝ) ∈ ((1 - Polynomial.X ^ 2) * (T ℝ 2).derivative).roots := by
    have hiff := mem_roots_one_sub_X_sq_mul_derivative_T_iff (N := 3) (by omega) (-1)
    rw [show ((3 : ℕ) : ℤ) - 1 = 2 by rfl] at hiff
    exact hiff.mpr ⟨0, by simp⟩
  have hT2_deriv_neg1 : (T ℝ 2).derivative.eval (-1) = -4 := by
    rw [show (2 : ℤ) = (2 : ℕ) by rfl, derivative_T_eval_neg_one (R := ℝ) 2]
    norm_num
  have heval : ((1 - Polynomial.X) ^ 2 * (T ℝ 2).derivative).eval (-1) = -16 := by
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, hT2_deriv_neg1]
    norm_num
  have hnot : (-1 : ℝ) ∉ ((1 - Polynomial.X) ^ 2 * (T ℝ 2).derivative).roots := by
    intro hroot
    have his : ((1 - Polynomial.X) ^ 2 * (T ℝ 2).derivative).IsRoot (-1) :=
      Polynomial.isRoot_of_mem_roots hroot
    rw [Polynomial.IsRoot, heval] at his
    norm_num at his
  exact ⟨hmem, heval, hnot⟩

end Polynomial.Chebyshev

namespace Lagrange

open scoped Matrix

private lemma injective_fin2_of_ne {a b : ℝ} (hab : a ≠ b) :
    Function.Injective (![a, b] : Fin 2 → ℝ) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all

/-- Concrete 2-node Legendre--Gauss--Radau differentiation witness (`τ = ![-1, 1 / 3]`,
collocated at `c = ![1 / 3]`): `D = (-3 / 4, 3 / 4)`, the `1 × 1` remaining-column submatrix
`D₂ = (3 / 4)` is invertible, and `D₂⁻¹ *ᵥ d₀ = fun _ ↦ -1`. -/
theorem radau_two_collocationDiffMatrix_witness :
    let τ : Fin 2 → ℝ := ![-1, 1 / 3]
    let c : Fin 1 → ℝ := ![1 / 3]
    let D2 : Matrix (Fin 1) (Fin 1) ℝ :=
      (collocationDiffMatrix τ c).submatrix id (fun k : Fin (2 - 1) ↦ (⟨k.val +
          1, by omega⟩ : Fin 2))
    collocationDiffMatrix τ c 0 0 = -3 / 4 ∧
      collocationDiffMatrix τ c 0 1 = 3 / 4 ∧
      IsUnit D2 ∧
      D2⁻¹ *ᵥ (fun j ↦ collocationDiffMatrix τ c j ⟨0, by omega⟩) = fun _ ↦ -1 := by
  intro τ c D2
  have hτ : Function.Injective τ := injective_fin2_of_ne (by norm_num)
  have her0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have her1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have h00 : collocationDiffMatrix τ c 0 0 = -3 / 4 := by
    simp only [collocationDiffMatrix_apply, Lagrange.basis, her0, Finset.prod_singleton,
      Lagrange.basisDivisor, Polynomial.derivative_C_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, Polynomial.eval_C]
    norm_num [τ]
  have h01 : collocationDiffMatrix τ c 0 1 = 3 / 4 := by
    simp only [collocationDiffMatrix_apply, Lagrange.basis, her1, Finset.prod_singleton,
      Lagrange.basisDivisor, Polynomial.derivative_C_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, Polynomial.eval_C]
    norm_num [τ]
  have hunit : IsUnit D2 := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
    change IsUnit (collocationDiffMatrix τ c 0 1)
    rw [h01]
    exact Ne.isUnit (by norm_num)
  exact ⟨h00, h01, hunit, submatrix_inv_mulVec_col_zero_eq_neg_one (N := 2) (by omega) hτ c hunit⟩

/-- Concrete 3-node CGL differentiation witness (`τ = Polynomial.Chebyshev.cglNode 3`,
collocated at the two non-initial nodes `c = ![0, 1]`): `D₂` is the `2 × 2` matrix with rows
`[0, 1 / 2]` and `[-2, 3 / 2]`, `det D₂ = 1`, `IsUnit D₂`, and `D₂⁻¹ *ᵥ d₀ = fun _ ↦ -1`. -/
theorem cgl_three_collocationDiffMatrix_witness :
    let τ : Fin 3 → ℝ := Polynomial.Chebyshev.cglNode 3
    let c : Fin 2 → ℝ := ![0, 1]
    let D2 : Matrix (Fin 2) (Fin 2) ℝ :=
      (collocationDiffMatrix τ c).submatrix id (fun k : Fin (3 - 1) ↦ (⟨k.val +
          1, by omega⟩ : Fin 3))
    D2 0 0 = 0 ∧ D2 0 1 = 1 / 2 ∧ D2 1 0 = -2 ∧ D2 1 1 = 3 / 2 ∧
      D2.det = 1 ∧ IsUnit D2 ∧
      D2⁻¹ *ᵥ (fun j ↦ collocationDiffMatrix τ c j ⟨0, by omega⟩) = fun _ ↦ -1 := by
  intro τ c D2
  have hτ : Function.Injective τ := Polynomial.Chebyshev.injective_cglNode (N := 3) (by omega)
  have hcgl := Polynomial.Chebyshev.cglNode_three_eq.1
  have her1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have her2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  have hd1 : ∀ x : ℝ, (Lagrange.basis Finset.univ τ 1).derivative.eval x = -2 * x := by
    intro x
    have hprod1 : Lagrange.basis Finset.univ τ 1 =
        Lagrange.basisDivisor (τ 1) (τ 0) * Lagrange.basisDivisor (τ 1) (τ 2) := by
      simp only [Lagrange.basis, her1]
      rw [Finset.prod_pair (by decide)]
    rw [hprod1]
    simp only [Lagrange.basisDivisor, τ, hcgl]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    norm_num
    ring
  have hd2 : ∀ x : ℝ, (Lagrange.basis Finset.univ τ 2).derivative.eval x = x + 1 / 2 := by
    intro x
    have hprod2 : Lagrange.basis Finset.univ τ 2 =
        Lagrange.basisDivisor (τ 2) (τ 0) * Lagrange.basisDivisor (τ 2) (τ 1) := by
      simp only [Lagrange.basis, her2]
      rw [Finset.prod_pair (by decide)]
    rw [hprod2]
    simp only [Lagrange.basisDivisor, τ, hcgl]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    norm_num
    ring
  have h00 : D2 0 0 = 0 := by
    change (Lagrange.basis Finset.univ τ 1).derivative.eval (c 0) = 0
    rw [hd1]
    norm_num [c]
  have h01 : D2 0 1 = 1 / 2 := by
    change (Lagrange.basis Finset.univ τ 2).derivative.eval (c 0) = 1 / 2
    rw [hd2]
    norm_num [c]
  have h10 : D2 1 0 = -2 := by
    change (Lagrange.basis Finset.univ τ 1).derivative.eval (c 1) = -2
    rw [hd1]
    norm_num [c]
  have h11 : D2 1 1 = 3 / 2 := by
    change (Lagrange.basis Finset.univ τ 2).derivative.eval (c 1) = 3 / 2
    rw [hd2]
    norm_num [c]
  have hdet : D2.det = 1 := by
    rw [Matrix.det_fin_two, h00, h01, h10, h11]
    norm_num
  have hunit : IsUnit D2 := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact isUnit_one
  exact ⟨h00, h01, h10, h11, hdet, hunit,
    submatrix_inv_mulVec_col_zero_eq_neg_one (N := 3) (by omega) hτ c hunit⟩

end Lagrange

end Witnesses
