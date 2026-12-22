module

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse

import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.LebesgueConstant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Barycentric Lagrange Interpolation and Chebyshev–Lobatto Weights

This module develops the first and second barycentric forms of univariate Lagrange interpolation
over a field, proves scale invariance of the second barycentric formula, and establishes Salzer's
closed-form barycentric weights for the Chebyshev–Lobatto (Clenshaw–Curtis) nodes
$s_i = \cos(i\pi / r)$ ($0 \le i \le r$, $r \ge 1$).

## Main declarations

* `Lagrange.nodalPoly`: the monic nodal polynomial $\ell(X) = \prod_{j \in s} (X - v_j)$.
* `Lagrange.barycentricWeight`: the true barycentric weight
  $w_i = \bigl(\prod_{j \in s \setminus \{i\}} (v_i - v_j)\bigr)^{-1}$.
* `Lagrange.barycentricBasis`: the piecewise second-form barycentric basis function
  $L_i^{\mathrm{bary}}(s, v, w, t)$.
* `Lagrange.barycentricInterpolate`: the barycentric interpolant
  $\sum_{i \in s} L_i^{\mathrm{bary}}(s, v, w, t)\, f_i$.
* `Lagrange.mul_eval_basis_eq_barycentricWeight_mul_nodalPoly`,
  `Lagrange.eval_basis_eq_nodalPoly_mul_barycentricWeight_div`: first barycentric formula.
* `Lagrange.sum_barycentricWeight_div_eq_inv_eval_nodalPoly`: denominator identity
  $\sum_{j \in s} w_j / (t - v_j) = \ell(t)^{-1}$.
* `Lagrange.barycentricBasis_eq_eval_basis`,
  `Lagrange.barycentricInterpolate_eq_eval_interpolate`: second barycentric formula.
* `Lagrange.barycentricBasis_const_mul`,
  `Lagrange.barycentricInterpolate_const_mul`: scale invariance of the second barycentric form.
* `Polynomial.Chebyshev.clenshawCurtisBarycentricWeight`: Salzer's scaled Chebyshev–Lobatto
  weights $(-1)^i \delta_i$ ($\delta_0 = \delta_r = 1/2$, $\delta_i = 1$ for $0 < i < r$).
* `Polynomial.Chebyshev.barycentricWeight_clenshawCurtisNode`: exact Salzer weight identity
  $w_i = (2^{r - 1} / r) (-1)^i \delta_i$ for $r \ge 1$.
* `Polynomial.Chebyshev.barycentricBasis_clenshawCurtisNode_eq_eval_basis`,
  `Polynomial.Chebyshev.barycentricInterpolate_clenshawCurtisNode_eq_eval_interpolate`:
  exactness of the second barycentric formula with Salzer weights on Chebyshev–Lobatto nodes.

## References

* Robert Hu, Siu Lun Chau, Dino Sejdinovic, Joan Alexis Glaunès, *Giga-scale Kernel Matrix
  Vector Multiplication on GPU*, arXiv:2202.01085 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace Lagrange

/-! ### Nodal polynomial -/

section NodalPoly

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The monic nodal polynomial $\ell(X) = \prod_{j \in s} (X - v_j)$ associated with a finite
index set `s` and node family `v`, factored directly onto Mathlib's `Lagrange.nodal`. -/
@[expose]
noncomputable def nodalPoly (s : Finset ι) (v : ι → R) : R[X] :=
  Lagrange.nodal s v

/-- Definitional unfolding of `Lagrange.nodalPoly`. -/
theorem nodalPoly_def (s : Finset ι) (v : ι → R) :
    nodalPoly s v = ∏ j ∈ s, (Polynomial.X - Polynomial.C (v j)) :=
  Lagrange.nodal_eq s v

/-- Evaluation of `Lagrange.nodalPoly s v` at `t` equals $\prod_{j \in s} (t - v_j)$. -/
@[simp, grind =]
theorem eval_nodalPoly (s : Finset ι) (v : ι → R) (t : R) :
    (nodalPoly s v).eval t = ∏ j ∈ s, (t - v j) :=
  Lagrange.eval_nodal

/-- The nodal polynomial `Lagrange.nodalPoly s v` is monic. -/
theorem monic_nodalPoly (s : Finset ι) (v : ι → R) : (nodalPoly s v).Monic :=
  Lagrange.nodal_monic

/-- Over a nontrivial commutative ring, `Lagrange.nodalPoly s v` has natural degree `s.card`. -/
@[simp, grind =]
theorem natDegree_nodalPoly [Nontrivial R] (s : Finset ι) (v : ι → R) :
    (nodalPoly s v).natDegree = s.card :=
  Lagrange.natDegree_nodal

/-- Over a nontrivial ring without zero divisors, `Lagrange.nodalPoly s v` does not vanish at
any point `t` distinct from all nodes `v j` (`j ∈ s`). -/
theorem eval_nodalPoly_ne_zero_of_forall_ne [Nontrivial R] [NoZeroDivisors R]
    {s : Finset ι} {v : ι → R} {t : R} (ht : ∀ j ∈ s, t ≠ v j) :
    (nodalPoly s v).eval t ≠ 0 :=
  Lagrange.eval_nodal_not_at_node ht

end NodalPoly

/-! ### Barycentric basis functions, interpolants, and scale invariance -/

section BarycentricForms

variable {F : Type*} [Field F] {ι : Type*}

/-- The piecewise second-form barycentric Lagrange basis function associated with nodes `v` on
`s` and arbitrary weights `w`: on any node `t = v k` ($k \in s$) it returns `1` if `t = v i` and
`0` otherwise, and off the nodes it returns `(w i / (t - v i)) / ∑ j ∈ s, (w j / (t - v j))`. -/
noncomputable def barycentricBasis (s : Finset ι) (v : ι → F) (w : ι → F) (i : ι) (t : F) : F := by
  classical
  exact if ∃ k ∈ s, t = v k then (if t = v i then 1 else 0)
    else (w i / (t - v i)) / ∑ j ∈ s, (w j / (t - v j))

/-- Definitional unfolding of `Lagrange.barycentricBasis`. -/
theorem barycentricBasis_def (s : Finset ι) (v : ι → F) (w : ι → F) (i : ι) (t : F) :
    barycentricBasis s v w i t =
      by classical
        exact if ∃ k ∈ s, t = v k then (if t = v i then 1 else 0)
          else (w i / (t - v i)) / ∑ j ∈ s, (w j / (t - v j)) := by
  rfl

/-- At any node `v k` ($k \in s$) of an injective node family `v`, `Lagrange.barycentricBasis`
satisfies the Kronecker-delta property $\delta_{i k}$ for every weight function `w`. -/
@[simp]
theorem barycentricBasis_node [DecidableEq ι] {s : Finset ι} {v : ι → F} (w : ι → F) {i k : ι}
    (hv : Set.InjOn v s) (hi : i ∈ s) (hk : k ∈ s) :
    barycentricBasis s v w i (v k) = if i = k then 1 else 0 := by
  classical
  rw [barycentricBasis_def]
  have hmem : ∃ m ∈ s, v k = v m := ⟨k, hk, rfl⟩
  rw [ite_eq_left hmem]
  by_cases hik : i = k
  · subst hik; simp
  · have hne : v k ≠ v i := fun h ↦ hik (hv hk hi h).symm
    simp [hik, hne]

/-- Away from all nodes `v j` ($j \in s$), `Lagrange.barycentricBasis` evaluates to the
second-form barycentric quotient `(w i / (t - v i)) / ∑ j ∈ s, (w j / (t - v j))`. -/
theorem barycentricBasis_of_forall_ne {s : Finset ι} {v : ι → F} (w : ι → F) (i : ι) {t : F}
    (ht : ∀ j ∈ s, t ≠ v j) :
    barycentricBasis s v w i t = (w i / (t - v i)) / ∑ j ∈ s, (w j / (t - v j)) := by
  classical
  rw [barycentricBasis_def]
  have hnot : ¬ ∃ k ∈ s, t = v k := by
    rintro ⟨k, hk, rfl⟩
    exact ht k hk rfl
  rw [ite_eq_right hnot]

/-- The second-form barycentric interpolant
`p_bary(s, v, w, f, t) = ∑ i ∈ s, barycentricBasis s v w i t * f i`. -/
noncomputable def barycentricInterpolate (s : Finset ι) (v : ι → F) (w : ι → F) (f : ι → F)
    (t : F) : F :=
  ∑ i ∈ s, barycentricBasis s v w i t * f i

/-- Definitional unfolding of `Lagrange.barycentricInterpolate`. -/
theorem barycentricInterpolate_def (s : Finset ι) (v : ι → F) (w : ι → F) (f : ι → F) (t : F) :
    barycentricInterpolate s v w f t = ∑ i ∈ s, barycentricBasis s v w i t * f i := by
  rfl

/-- Evaluation expansion of `Lagrange.barycentricInterpolate`. -/
@[simp, grind =]
theorem barycentricInterpolate_apply (s : Finset ι) (v : ι → F) (w : ι → F) (f : ι → F) (t : F) :
    barycentricInterpolate s v w f t = ∑ i ∈ s, barycentricBasis s v w i t * f i := by
  rfl

/-- **Scale invariance of the second barycentric basis**: multiplying all weights by a nonzero
scalar `c ≠ 0` leaves `Lagrange.barycentricBasis` unchanged everywhere. -/
theorem barycentricBasis_const_mul (s : Finset ι) (v : ι → F) (w : ι → F) {c : F} (hc : c ≠ 0)
    (i : ι) (t : F) :
    barycentricBasis s v (fun j ↦ c * w j) i t = barycentricBasis s v w i t := by
  by_cases hnode : ∃ k ∈ s, t = v k
  · classical
    rw [barycentricBasis_def, barycentricBasis_def, ite_eq_left hnode, ite_eq_left hnode]
  · have ht : ∀ j ∈ s, t ≠ v j := fun j hj htj ↦ hnode ⟨j, hj, htj⟩
    rw [barycentricBasis_of_forall_ne (fun j ↦ c * w j) i ht,
      barycentricBasis_of_forall_ne w i ht]
    have hnum : c * w i / (t - v i) = c * (w i / (t - v i)) := mul_div_assoc c (w i) (t - v i)
    have hden : ∑ j ∈ s, c * w j / (t - v j) = c * ∑ j ∈ s, w j / (t - v j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_div_assoc c (w j) (t - v j)
    rw [hnum, hden, mul_div_mul_left _ _ hc]

/-- **Scale invariance of the second barycentric interpolant**: multiplying all weights by a
nonzero scalar `c ≠ 0` leaves `Lagrange.barycentricInterpolate` unchanged everywhere. -/
theorem barycentricInterpolate_const_mul (s : Finset ι) (v : ι → F) (w : ι → F) (f : ι → F)
    {c : F} (hc : c ≠ 0) (t : F) :
    barycentricInterpolate s v (fun j ↦ c * w j) f t = barycentricInterpolate s v w f t := by
  rw [barycentricInterpolate_apply, barycentricInterpolate_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [barycentricBasis_const_mul s v w hc i t]

end BarycentricForms

/-! ### True barycentric weights and first/second barycentric formulas -/

section BarycentricWeights

variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]

/-- The true barycentric weight
$w_i = \bigl(\prod_{j \in s \setminus \{i\}} (v_i - v_j)\bigr)^{-1}$ at node index `i` for node
set `s` and node values `v`, factored directly onto Mathlib's `Lagrange.nodalWeight`. -/
@[expose]
noncomputable def barycentricWeight (s : Finset ι) (v : ι → F) (i : ι) : F :=
  Lagrange.nodalWeight s v i

/-- Definitional unfolding of `Lagrange.barycentricWeight`. -/
theorem barycentricWeight_def (s : Finset ι) (v : ι → F) (i : ι) :
    barycentricWeight s v i = (∏ j ∈ s.erase i, (v i - v j))⁻¹ := by
  rw [barycentricWeight, Lagrange.nodalWeight, Finset.prod_inv_distrib]

/-- If `v` is injective on `s` and `i ∈ s`, then `Lagrange.barycentricWeight s v i` is nonzero. -/
theorem barycentricWeight_ne_zero_of_injOn {s : Finset ι} {v : ι → F} {i : ι}
    (hv : Set.InjOn v s) (hi : i ∈ s) : barycentricWeight s v i ≠ 0 :=
  Lagrange.nodalWeight_ne_zero hv hi

/-- **First barycentric formula (polynomial form)**: for any node family `v` on `s` and `i ∈ s`,
`(t - v i) * (Lagrange.basis s v i).eval t = barycentricWeight s v i * (nodalPoly s v).eval t`
for every `t : F`. -/
theorem mul_eval_basis_eq_barycentricWeight_mul_nodalPoly {s : Finset ι} {v : ι → F} {i : ι}
    (hi : i ∈ s) (t : F) :
    (t - v i) * (Lagrange.basis s v i).eval t =
      barycentricWeight s v i * (nodalPoly s v).eval t := by
  rw [barycentricWeight, nodalPoly]
  by_cases hti : t = v i
  · subst hti
    rw [sub_self, zero_mul, Lagrange.eval_nodal_at_node hi, mul_zero]
  · rw [Lagrange.eval_basis_not_at_node hi hti]
    have hne : t - v i ≠ 0 := sub_ne_zero.mpr hti
    field_simp [hne]

/-- **First barycentric formula (rational form)**: for any node family `v` on `s`, `i ∈ s`, and
`t` distinct from all nodes `v j` ($j \in s$),
`(Lagrange.basis s v i).eval t = (nodalPoly s v).eval t * (barycentricWeight s v i / (t - v i))`. -/
theorem eval_basis_eq_nodalPoly_mul_barycentricWeight_div {s : Finset ι} {v : ι → F} {i : ι}
    (hi : i ∈ s) {t : F} (ht : ∀ j ∈ s, t ≠ v j) :
    (Lagrange.basis s v i).eval t =
      (nodalPoly s v).eval t * (barycentricWeight s v i / (t - v i)) := by
  have hne : t - v i ≠ 0 := sub_ne_zero.mpr (ht i hi)
  have hmul := mul_eval_basis_eq_barycentricWeight_mul_nodalPoly (v := v) hi t
  rw [mul_div_assoc', eq_div_iff hne]
  linear_combination hmul

/-- **Barycentric denominator identity**: for nonempty `s`, injective nodes `v` on `s`, and any
point `t` distinct from all nodes `v j` ($j \in s$),
`∑ j ∈ s, barycentricWeight s v j / (t - v j) = ((nodalPoly s v).eval t)⁻¹`. -/
theorem sum_barycentricWeight_div_eq_inv_eval_nodalPoly {s : Finset ι} {v : ι → F}
    (hs : s.Nonempty) (hv : Set.InjOn v s) {t : F} (ht : ∀ j ∈ s, t ≠ v j) :
    ∑ j ∈ s, barycentricWeight s v j / (t - v j) = ((nodalPoly s v).eval t)⁻¹ := by
  have hsum_one : ∑ j ∈ s, (Lagrange.basis s v j).eval t = 1 := by
    rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hv hs, Polynomial.eval_one]
  have hmul : (nodalPoly s v).eval t * ∑ j ∈ s, barycentricWeight s v j / (t - v j) = 1 := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ s, (nodalPoly s v).eval t * (barycentricWeight s v j / (t - v j))
        = ∑ j ∈ s, (Lagrange.basis s v j).eval t :=
          Finset.sum_congr rfl fun j hj ↦
            (eval_basis_eq_nodalPoly_mul_barycentricWeight_div hj ht).symm
      _ = 1 := hsum_one
  exact eq_inv_of_mul_eq_one_right hmul

/-- **Second barycentric formula for the Lagrange basis**: for nonempty `s`, injective nodes `v`
on `s`, and `i ∈ s`, `barycentricBasis s v (barycentricWeight s v) i t` equals
`(Lagrange.basis s v i).eval t` for every `t : F`. -/
theorem barycentricBasis_eq_eval_basis {s : Finset ι} {v : ι → F} {i : ι}
    (hs : s.Nonempty) (hv : Set.InjOn v s) (hi : i ∈ s) (t : F) :
    barycentricBasis s v (barycentricWeight s v) i t = (Lagrange.basis s v i).eval t := by
  by_cases hnode : ∃ k ∈ s, t = v k
  · rcases hnode with ⟨k, hk, rfl⟩
    rw [barycentricBasis_node (barycentricWeight s v) hv hi hk]
    split_ifs with hik
    · subst hik
      exact (Lagrange.eval_basis_self hv hi).symm
    · exact (Lagrange.eval_basis_of_ne hik hk).symm
  · have ht : ∀ j ∈ s, t ≠ v j := fun j hj htj ↦ hnode ⟨j, hj, htj⟩
    rw [barycentricBasis_of_forall_ne (barycentricWeight s v) i ht,
      sum_barycentricWeight_div_eq_inv_eval_nodalPoly hs hv ht,
      eval_basis_eq_nodalPoly_mul_barycentricWeight_div hi ht, div_inv_eq_mul, mul_comm]

/-- **Second barycentric formula for the Lagrange interpolant**: for nonempty `s` and injective
nodes `v` on `s`, `barycentricInterpolate s v (barycentricWeight s v) f t` equals
`(Lagrange.interpolate s v f).eval t` for every `f : ι → F` and `t : F`. -/
theorem barycentricInterpolate_eq_eval_interpolate {s : Finset ι} {v : ι → F}
    (hs : s.Nonempty) (hv : Set.InjOn v s) (f : ι → F) (t : F) :
    barycentricInterpolate s v (barycentricWeight s v) f t =
      (Lagrange.interpolate s v f).eval t := by
  rw [barycentricInterpolate_apply, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, barycentricBasis_eq_eval_basis hs hv hi t, mul_comm]

end BarycentricWeights

end Lagrange

/-! ### Salzer's Chebyshev–Lobatto barycentric weights -/

namespace Polynomial.Chebyshev

/-- Salzer's scaled barycentric weights for the `r + 1` Chebyshev–Lobatto (Clenshaw–Curtis) nodes
$s_i = \cos(i\pi / r)$ ($0 \le i \le r$): $\tilde{w}_i^{\mathrm{CC}} = (-1)^i \delta_i$, where
$\delta_0 = \delta_r = 1/2$ and $\delta_i = 1$ for $0 < i < r$. -/
noncomputable def clenshawCurtisBarycentricWeight (r : ℕ) (i : Fin (r + 1)) : ℝ :=
  (-1 : ℝ) ^ (i : ℕ) * (if (i : ℕ) = 0 ∨ (i : ℕ) = r then (1 / 2 : ℝ) else 1)

/-- Definitional unfolding of `Polynomial.Chebyshev.clenshawCurtisBarycentricWeight`. -/
theorem clenshawCurtisBarycentricWeight_def (r : ℕ) (i : Fin (r + 1)) :
    clenshawCurtisBarycentricWeight r i =
      (-1 : ℝ) ^ (i : ℕ) * (if (i : ℕ) = 0 ∨ (i : ℕ) = r then (1 / 2 : ℝ) else 1) := by
  rfl

private lemma one_sub_X_sq_mul_U_eq_nodal {r : ℕ} (hr : 1 ≤ r) :
    (1 - Polynomial.X ^ 2) * U ℝ ((r : ℤ) - 1) =
      Polynomial.C (-((2 : ℝ) ^ (r - 1))) *
        Lagrange.nodal Finset.univ (clenshawCurtisNode r) := by
  have hr0 : r ≠ 0 := Nat.pos_iff_ne_zero.mp hr
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
  have hcast : ((r : ℤ) - 1) = ((r - 1 : ℕ) : ℤ) := by omega
  have hdeg_lhs_fac : (1 - Polynomial.X ^ 2 : ℝ[X]).degree = (2 : WithBot ℕ) := by
    have hlt : (1 : ℝ[X]).degree < (Polynomial.X ^ 2 : ℝ[X]).degree := by simp
    rw [Polynomial.degree_sub_eq_right_of_degree_lt hlt]
    simp
  have hlc_lhs_fac : (1 - Polynomial.X ^ 2 : ℝ[X]).leadingCoeff = -1 := by
    have hlt : (1 : ℝ[X]).degree < (Polynomial.X ^ 2 : ℝ[X]).degree := by simp
    rw [Polynomial.leadingCoeff_sub_of_degree_lt' hlt]
    simp
  have hdeg_U : (U ℝ ((r : ℤ) - 1)).degree = ((r - 1 : ℕ) : WithBot ℕ) := by
    rw [hcast, degree_U_natCast]
  have hlc_U : (U ℝ ((r : ℤ) - 1)).leadingCoeff = (2 : ℝ) ^ (r - 1) := by
    rw [hcast, leadingCoeff_U_natCast]
  have hdeg_lhs :
      ((1 - Polynomial.X ^ 2) * U ℝ ((r : ℤ) - 1)).degree = ((r + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_mul, hdeg_lhs_fac, hdeg_U]
    norm_cast
    omega
  have hnodal_monic : (Lagrange.nodal Finset.univ (clenshawCurtisNode r)).Monic :=
    Lagrange.nodal_monic
  have hnodal_deg : (Lagrange.nodal Finset.univ (clenshawCurtisNode r)).degree =
      ((r + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hnodal_monic.ne_zero, Lagrange.natDegree_nodal,
      Finset.card_univ, Fintype.card_fin]
  have hc_ne : (-((2 : ℝ) ^ (r - 1))) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hdeg_rhs : (Polynomial.C (-((2 : ℝ) ^ (r - 1))) *
      Lagrange.nodal Finset.univ (clenshawCurtisNode r)).degree =
      ((r + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_C_mul hc_ne, hnodal_deg]
  have hlc_lhs : ((1 - Polynomial.X ^ 2) * U ℝ ((r : ℤ) - 1)).leadingCoeff =
      -((2 : ℝ) ^ (r - 1)) := by
    rw [Polynomial.leadingCoeff_mul, hlc_lhs_fac, hlc_U]
    ring
  have hlc_rhs : (Polynomial.C (-((2 : ℝ) ^ (r - 1))) *
      Lagrange.nodal Finset.univ (clenshawCurtisNode r)).leadingCoeff =
      -((2 : ℝ) ^ (r - 1)) := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hnodal_monic.leadingCoeff, mul_one]
  refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ
    (injective_clenshawCurtisNode r).injOn ?_ (hdeg_lhs.trans hdeg_rhs.symm)
    (hlc_lhs.trans hlc_rhs.symm) fun j _ ↦ ?_
  · rw [hdeg_lhs, Finset.card_univ, Fintype.card_fin]
  · have hnodal_zero : (Lagrange.nodal Finset.univ (clenshawCurtisNode r)).eval
        (clenshawCurtisNode r j) = 0 :=
      Lagrange.eval_nodal_at_node (Finset.mem_univ j)
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, hnodal_zero, mul_zero,
      clenshawCurtisNode_eq_cos]
    have hU := U_real_cos (θ := (j : ℝ) * Real.pi / (r : ℝ)) (n := (r : ℤ) - 1)
    rw [show (((r : ℤ) - 1 : ℤ) + 1 : ℝ) * ((j : ℝ) * Real.pi / (r : ℝ)) =
        ((j.val : ℤ) : ℝ) * Real.pi by push_cast; field_simp [hrR]; ring,
      Real.sin_int_mul_pi] at hU
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X,
      show 1 - Real.cos ((j : ℝ) * Real.pi / (r : ℝ)) ^ 2 =
        Real.sin ((j : ℝ) * Real.pi / (r : ℝ)) ^ 2 by
        linear_combination -(Real.sin_sq_add_cos_sq ((j : ℝ) * Real.pi / (r : ℝ)))]
    linear_combination Real.sin ((j : ℝ) * Real.pi / (r : ℝ)) * hU

/-- **Salzer's closed-form barycentric weights for Chebyshev–Lobatto nodes**: for every $r \ge 1$
and $i \in \{0, \dots, r\}$,
$w_i = \frac{2^{r - 1}}{r} (-1)^i \delta_i$, where $\delta_0 = \delta_r = 1/2$ and
$\delta_i = 1$ for $0 < i < r$. -/
theorem barycentricWeight_clenshawCurtisNode {r : ℕ} (hr : 1 ≤ r) (i : Fin (r + 1)) :
    Lagrange.barycentricWeight Finset.univ (clenshawCurtisNode r) i =
      ((2 : ℝ) ^ (r - 1) / (r : ℝ)) * clenshawCurtisBarycentricWeight r i := by
  have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hr)
  let θ : ℝ := Real.pi / (2 * (r : ℝ))
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt_pi : θ < Real.pi := by
    dsimp only [θ]
    rw [div_lt_iff₀ (by positivity)]
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    nlinarith [Real.pi_pos]
  have hsin_θ_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi).ne'
  have hsin_rθ : Real.sin ((r : ℝ) * θ) = 1 := by
    rw [show (r : ℝ) * θ = Real.pi / 2 by dsimp only [θ]; field_simp [hrR], Real.sin_pi_div_two]
  have hP_eval : ((1 - Polynomial.X ^ 2) * U ℝ ((r : ℤ) - 1)).eval (Real.cos θ) =
      Real.sin ((r : ℝ) * θ) * Real.sin θ := by
    have hU := U_real_cos (θ := θ) (n := (r : ℤ) - 1)
    rw [show (((r : ℤ) - 1 : ℤ) + 1 : ℝ) * θ = (r : ℝ) * θ by push_cast; ring] at hU
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X,
      show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by
        linear_combination -(Real.sin_sq_add_cos_sq θ)]
    linear_combination Real.sin θ * hU
  have hnodal_eval : -((2 : ℝ) ^ (r - 1)) *
      (Lagrange.nodal Finset.univ (clenshawCurtisNode r)).eval (Real.cos θ) =
      Real.sin θ := by
    have hpoly := congr_arg (Polynomial.eval (Real.cos θ)) (one_sub_X_sq_mul_U_eq_nodal hr)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, hP_eval, hsin_rθ, one_mul] at hpoly
    exact hpoly.symm
  have hnodal_ne :
      (Lagrange.nodal Finset.univ (clenshawCurtisNode r)).eval (Real.cos θ) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hnodal_eval
    exact hsin_θ_ne hnodal_eval.symm
  have h1 : (Real.cos θ - clenshawCurtisNode r i) *
        (Lagrange.basis Finset.univ (clenshawCurtisNode r) i).eval (Real.cos θ) =
      Lagrange.barycentricWeight Finset.univ (clenshawCurtisNode r) i *
        (Lagrange.nodal Finset.univ (clenshawCurtisNode r)).eval (Real.cos θ) := by
    simpa [Lagrange.nodalPoly] using
      Lagrange.mul_eval_basis_eq_barycentricWeight_mul_nodalPoly
        (v := clenshawCurtisNode r) (Finset.mem_univ i) (Real.cos θ)
  have h2 := mul_eval_basis_clenshawCurtisNode_cos hr i θ
  rw [hsin_rθ, mul_one] at h2
  have hcomb : Lagrange.barycentricWeight Finset.univ (clenshawCurtisNode r) i *
      (Lagrange.nodal Finset.univ (clenshawCurtisNode r)).eval (Real.cos θ) =
      (((2 : ℝ) ^ (r - 1) / (r : ℝ)) * clenshawCurtisBarycentricWeight r i) *
        (Lagrange.nodal Finset.univ (clenshawCurtisNode r)).eval (Real.cos θ) := by
    rw [← h1, h2, ← hnodal_eval, clenshawCurtisBarycentricWeight_def]
    ring
  exact mul_right_cancel₀ hnodal_ne hcomb

/-- **Exactness of the second barycentric basis with Salzer weights on Chebyshev–Lobatto nodes**:
for $r \ge 1$, $i \in \{0, \dots, r\}$, and every $t \in \mathbb{R}$,
`Lagrange.barycentricBasis` evaluated with `clenshawCurtisBarycentricWeight r` equals
`(Lagrange.basis Finset.univ (clenshawCurtisNode r) i).eval t`. -/
theorem barycentricBasis_clenshawCurtisNode_eq_eval_basis {r : ℕ} (hr : 1 ≤ r)
    (i : Fin (r + 1)) (t : ℝ) :
    Lagrange.barycentricBasis Finset.univ (clenshawCurtisNode r)
        (clenshawCurtisBarycentricWeight r) i t =
      (Lagrange.basis Finset.univ (clenshawCurtisNode r) i).eval t := by
  have hc : ((2 : ℝ) ^ (r - 1) / (r : ℝ)) ≠ 0 := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    positivity
  have hw : Lagrange.barycentricWeight Finset.univ (clenshawCurtisNode r) =
      fun j ↦ ((2 : ℝ) ^ (r - 1) / (r : ℝ)) * clenshawCurtisBarycentricWeight r j :=
    _root_.funext fun j ↦ barycentricWeight_clenshawCurtisNode hr j
  rw [← Lagrange.barycentricBasis_const_mul Finset.univ (clenshawCurtisNode r)
      (clenshawCurtisBarycentricWeight r) hc i t, ← hw]
  exact Lagrange.barycentricBasis_eq_eval_basis Finset.univ_nonempty
    (injective_clenshawCurtisNode r).injOn (Finset.mem_univ i) t

/-- **Exactness of the second barycentric interpolant with Salzer weights on Chebyshev–Lobatto
nodes**: for $r \ge 1$, every nodal value function `f : Fin (r + 1) → ℝ`, and every
$t \in \mathbb{R}$, `Lagrange.barycentricInterpolate` evaluated with
`clenshawCurtisBarycentricWeight r` equals
`(Lagrange.interpolate Finset.univ (clenshawCurtisNode r) f).eval t`. -/
theorem barycentricInterpolate_clenshawCurtisNode_eq_eval_interpolate {r : ℕ} (hr : 1 ≤ r)
    (f : Fin (r + 1) → ℝ) (t : ℝ) :
    Lagrange.barycentricInterpolate Finset.univ (clenshawCurtisNode r)
        (clenshawCurtisBarycentricWeight r) f t =
      (Lagrange.interpolate Finset.univ (clenshawCurtisNode r) f).eval t := by
  rw [Lagrange.barycentricInterpolate_apply, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C,
    barycentricBasis_clenshawCurtisNode_eq_eval_basis hr i t, mul_comm]

/-! ### Non-degenerate positive and negative witnesses -/

/-- Positive witness for $r = 2$ (nodes $1, 0, -1$): the scaling factor $2^{2 - 1} / 2$ equals $1$,
so the true barycentric weights coincide identically with Salzer's weights $(1/2, -1, 1/2)$. -/
theorem barycentricWeight_clenshawCurtisNode_two (i : Fin 3) :
    Lagrange.barycentricWeight Finset.univ (clenshawCurtisNode 2) i =
      clenshawCurtisBarycentricWeight 2 i := by
  have h := barycentricWeight_clenshawCurtisNode (r := 2) (by decide) i
  simpa using h

/-- Concrete evaluation of Salzer's weights for $r = 2$:
$w_0 = 1/2$, $w_1 = -1$, and $w_2 = 1/2$. -/
theorem clenshawCurtisBarycentricWeight_two_values :
    clenshawCurtisBarycentricWeight 2 0 = (1 / 2 : ℝ) ∧
      clenshawCurtisBarycentricWeight 2 1 = -1 ∧
      clenshawCurtisBarycentricWeight 2 2 = (1 / 2 : ℝ) := by
  simp [clenshawCurtisBarycentricWeight_def]

/-- Negative witness for scale invariance ($c = 0$) and non-proportional weights: on the
$r = 2$ Chebyshev–Lobatto nodes $(1, 0, -1)$ at the non-node point $t = 2$, neither the zero
weight vector ($c = 0$) nor the constant weight vector $w \equiv 1$ reproduces the Lagrange basis
polynomial $\ell_0(2) = 3$. -/
theorem not_barycentricBasis_eq_eval_basis_zero_and_const_one :
    Lagrange.barycentricBasis Finset.univ (clenshawCurtisNode 2) (fun _ ↦ (0 : ℝ)) 0 2 ≠
        (Lagrange.basis Finset.univ (clenshawCurtisNode 2) 0).eval 2 ∧
      Lagrange.barycentricBasis Finset.univ (clenshawCurtisNode 2) (fun _ ↦ (1 : ℝ)) 0 2 ≠
        (Lagrange.basis Finset.univ (clenshawCurtisNode 2) 0).eval 2 := by
  have hnodes : clenshawCurtisNode 2 0 = 1 ∧ clenshawCurtisNode 2 1 = 0 ∧
      clenshawCurtisNode 2 2 = -1 := by
    refine ⟨clenshawCurtisNode_zero 2, ?_, ?_⟩
    · rw [clenshawCurtisNode_eq_cos]
      norm_num
    · rw [clenshawCurtisNode_eq_cos]
      norm_num
  have ht : ∀ j : Fin 3, (2 : ℝ) ≠ clenshawCurtisNode 2 j := by
    intro j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hnodes] <;> norm_num
  have hbasis0 : (Lagrange.basis Finset.univ (clenshawCurtisNode 2) 0).eval 2 = 3 := by
    rw [← barycentricBasis_clenshawCurtisNode_eq_eval_basis (r := 2) (by decide) 0 2,
      Lagrange.barycentricBasis_of_forall_ne (clenshawCurtisBarycentricWeight 2) 0
        (fun j _ ↦ ht j),
      Fin.sum_univ_three, hnodes.1, hnodes.2.1, hnodes.2.2,
      clenshawCurtisBarycentricWeight_two_values.1,
      clenshawCurtisBarycentricWeight_two_values.2.1,
      clenshawCurtisBarycentricWeight_two_values.2.2]
    norm_num
  constructor
  · rw [Lagrange.barycentricBasis_of_forall_ne (fun _ ↦ (0 : ℝ)) 0 (fun j _ ↦ ht j), hbasis0]
    norm_num
  · rw [Lagrange.barycentricBasis_of_forall_ne (fun _ ↦ (1 : ℝ)) 0 (fun j _ ↦ ht j),
      Fin.sum_univ_three, hnodes.1, hnodes.2.1, hnodes.2.2, hbasis0]
    norm_num

end Polynomial.Chebyshev
