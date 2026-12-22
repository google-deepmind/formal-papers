module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Legendre–Gauss–Radau Quadrature and Integrated Legendre Modes

Develops classical Legendre–Gauss–Radau (`lgrNode`, `lgrWeight`, fixed left endpoint `-1`) and
flipped Legendre–Gauss–Radau (`flgrNode`, `flgrWeight`, fixed right endpoint `+1`) quadrature on
`[-1, 1]` together with integrated Legendre polynomials `integratedLegendre` on top of
`Polynomial.jacobiPoly`.

## Main declarations

* Radau factorizations: `Quadrature.jacobiPoly_zero_zero_sub_prev`,
  `Quadrature.jacobiPoly_zero_zero_add_prev`.
* Nodes, localization, roots, and reflection: `Quadrature.flgrNode`, `Quadrature.lgrNode`,
  `Quadrature.strictMono_flgrNode`, `Quadrature.strictMono_lgrNode`,
  `Quadrature.injective_flgrNode`, `Quadrature.injective_lgrNode`, `Quadrature.flgrNode_mem_Ioc`,
  `Quadrature.lgrNode_mem_Ico`, `Quadrature.eval_jacobiPoly_sub_prev_eq_zero_iff`,
  `Quadrature.eval_jacobiPoly_add_prev_eq_zero_iff`, `Quadrature.flgrNode_eq_neg_lgrNode_rev`,
  `Quadrature.lgrNode_eq_neg_flgrNode_rev`.
* Weights, reflection, degree-`(2M - 2)` exactness, closed forms, and positivity:
  `Quadrature.flgrWeight`, `Quadrature.lgrWeight`, `Quadrature.eval_lagrangeBasis_flgrNode_eq_rev`,
  `Quadrature.eval_lagrangeBasis_lgrNode_eq_rev`, `Quadrature.flgrWeight_eq_lgrWeight_rev`,
  `Quadrature.lgrWeight_eq_flgrWeight_rev`, `Quadrature.integral_poly_eq_sum_flgrWeight`,
  `Quadrature.integral_poly_eq_sum_lgrWeight`, `Quadrature.flgrWeight_castSucc_mul`,
  `Quadrature.lgrWeight_succ_mul`, `Quadrature.integral_jacobiPoly_one_zero_sq`,
  `Quadrature.integral_jacobiPoly_zero_one_sq`, `Quadrature.flgrWeight_last`,
  `Quadrature.lgrWeight_zero`, `Quadrature.flgrWeight_pos`, `Quadrature.lgrWeight_pos`,
  `Quadrature.sum_flgrWeight`, `Quadrature.sum_lgrWeight`.
* Cardinal Legendre expansions: `Quadrature.lagrangeBasis_flgrNode_eq_sum_jacobiPoly`,
  `Quadrature.lagrangeBasis_lgrNode_eq_sum_jacobiPoly`,
  `Quadrature.eval_lagrangeBasis_flgrNode_eq_sum_jacobiPoly`,
  `Quadrature.eval_lagrangeBasis_lgrNode_eq_sum_jacobiPoly`,
  `Quadrature.eval_lagrangeBasis_flgrNode_eq_sum_legendre`,
  `Quadrature.eval_lagrangeBasis_lgrNode_eq_sum_legendre`.
* Integrated Legendre polynomials: `Quadrature.integratedLegendre`,
  `Quadrature.derivative_integratedLegendre`, `Quadrature.eval_neg_one_integratedLegendre`,
  `Quadrature.eval_one_integratedLegendre`, `Quadrature.natDegree_integratedLegendre`,
  `Quadrature.integral_jacobiPoly_zero_zero_eq_integratedLegendre`.
* Concrete witnesses and degree-`(2M - 1)` sharpness: `Quadrature.flgrNode_one_zero`,
  `Quadrature.flgrWeight_one_zero`, `Quadrature.lgrNode_one_zero`, `Quadrature.lgrWeight_one_zero`,
  `Quadrature.flgrNode_two`, `Quadrature.flgrWeight_two`, `Quadrature.lgrNode_two`,
  `Quadrature.lgrWeight_two`, `Quadrature.integral_ne_sum_flgrWeight_sharp`,
  `Quadrature.integral_ne_sum_lgrWeight_sharp`, `Quadrature.integral_ne_sum_flgrWeight_one_X`,
  `Quadrature.integral_ne_sum_flgrWeight_two_cubic`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped Polynomial

namespace Quadrature

/-! ### 1. Radau Polynomial Factorizations -/

/-- Flipped Radau polynomial factorization:
`P_{m + 1}^{(0, 0)}(X) - P_m^{(0, 0)}(X) = (X - 1) * P_m^{(1, 0)}(X)`. -/
theorem jacobiPoly_zero_zero_sub_prev (m : ℕ) :
    Polynomial.jacobiPoly ℝ 0 0 (m + 1) - Polynomial.jacobiPoly ℝ 0 0 m =
      (Polynomial.X - 1) * Polynomial.jacobiPoly ℝ 1 0 m := by
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h1 := Polynomial.jacobiPoly_zero_sub_prev_eq_neg_one (K := ℝ) 0 m (by simpa using hm1)
  have h2 := Polynomial.jacobiPoly_neg_one_succ ℝ 0 m
  rw [h1, h2, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul]
  have hc : (2 * ((m : ℝ) + 1) + 0) / ((m : ℝ) + 1 + 0) *
      (((m : ℝ) + 1 + 0) / (2 * ((m : ℝ) + 1))) = 1 := by
    rw [add_zero, add_zero]; field_simp [hm1]
  rw [hc, map_one, one_mul]

/-- Standard Radau polynomial factorization:
`P_{m + 1}^{(0, 0)}(X) + P_m^{(0, 0)}(X) = (X + 1) * P_m^{(0, 1)}(X)`. -/
theorem jacobiPoly_zero_zero_add_prev (m : ℕ) :
    Polynomial.jacobiPoly ℝ 0 0 (m + 1) + Polynomial.jacobiPoly ℝ 0 0 m =
      (Polynomial.X + 1) * Polynomial.jacobiPoly ℝ 0 1 m := by
  have hcomp := congrArg (fun p : ℝ[X] ↦ p.comp (-Polynomial.X)) (jacobiPoly_zero_zero_sub_prev m)
  simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp, Polynomial.one_comp,
    Polynomial.jacobiPoly_comp_neg_X] at hcomp
  have hmul := congrArg (Polynomial.C ((-1 : ℝ) ^ (m + 1)) * ·) hcomp
  have hs1 : Polynomial.C ((-1 : ℝ) ^ (m + 1)) * Polynomial.C ((-1 : ℝ) ^ (m + 1)) = 1 := by
    rw [← map_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, map_one]
  have hs2 : Polynomial.C ((-1 : ℝ) ^ (m + 1)) * Polynomial.C ((-1 : ℝ) ^ m) = -1 := by
    rw [← map_mul, ← pow_add, show m + 1 + m = 2 * m + 1 by omega, pow_succ, pow_mul,
      neg_one_sq, one_pow, one_mul, map_neg, map_one]
  linear_combination hmul - (Polynomial.jacobiPoly ℝ 0 0 (m + 1)) * hs1 +
    (Polynomial.jacobiPoly ℝ 0 0 m - (Polynomial.X + 1) * Polynomial.jacobiPoly ℝ 0 1 m) * hs2

/-! ### 2. Flipped and Standard Legendre–Gauss–Radau Nodes -/

/-- The `M` flipped Legendre–Gauss–Radau (fLGR) nodes on `(-1, 1]`, consisting of the `m` interior
zeros `Polynomial.jacobiZero 1 0 m` followed by the fixed right endpoint `1` when `M = m + 1`. -/
noncomputable def flgrNode : ∀ M : ℕ, Fin M → ℝ
  | 0 => Fin.elim0
  | m + 1 => Fin.snoc (Polynomial.jacobiZero 1 0 m) 1

/-- Definitional equation for `flgrNode`. -/
theorem flgrNode_def (M : ℕ) :
    flgrNode M = match M with
      | 0 => Fin.elim0
      | m + 1 => Fin.snoc (Polynomial.jacobiZero 1 0 m) 1 := by cases M <;> rfl

/-- The `M` standard Legendre–Gauss–Radau (LGR) nodes on `[-1, 1)`, consisting of the fixed left
endpoint `-1` followed by the `m` interior zeros `Polynomial.jacobiZero 0 1 m` when `M = m + 1`. -/
noncomputable def lgrNode : ∀ M : ℕ, Fin M → ℝ
  | 0 => Fin.elim0
  | m + 1 => Fin.cons (-1) (Polynomial.jacobiZero 0 1 m)

/-- Definitional equation for `lgrNode`. -/
theorem lgrNode_def (M : ℕ) :
    lgrNode M = match M with
      | 0 => Fin.elim0
      | m + 1 => Fin.cons (-1) (Polynomial.jacobiZero 0 1 m) := by cases M <;> rfl

@[simp, grind =]
theorem flgrNode_castSucc (m : ℕ) (j : Fin m) :
    flgrNode (m + 1) j.castSucc = Polynomial.jacobiZero 1 0 m j := by simp [flgrNode]

@[simp, grind =]
theorem flgrNode_last (m : ℕ) : flgrNode (m + 1) (Fin.last m) = 1 := by simp [flgrNode]

@[simp, grind =]
theorem lgrNode_zero (m : ℕ) : lgrNode (m + 1) 0 = -1 := by simp [lgrNode]

@[simp, grind =]
theorem lgrNode_succ (m : ℕ) (j : Fin m) :
    lgrNode (m + 1) j.succ = Polynomial.jacobiZero 0 1 m j := by simp [lgrNode]

/-- Interior fLGR nodes `flgrNode (m + 1) j.castSucc` lie strictly inside `(-1, 1)`. -/
theorem flgrNode_castSucc_mem_Ioo (m : ℕ) (j : Fin m) :
    flgrNode (m + 1) j.castSucc ∈ Set.Ioo (-1 : ℝ) 1 :=
  flgrNode_castSucc m j ▸ Polynomial.jacobiZero_mem_Ioo (by norm_num) (by norm_num) m j

/-- Interior LGR nodes `lgrNode (m + 1) j.succ` lie strictly inside `(-1, 1)`. -/
theorem lgrNode_succ_mem_Ioo (m : ℕ) (j : Fin m) :
    lgrNode (m + 1) j.succ ∈ Set.Ioo (-1 : ℝ) 1 :=
  lgrNode_succ m j ▸ Polynomial.jacobiZero_mem_Ioo (by norm_num) (by norm_num) m j

/-- Every fLGR node `flgrNode M j` lies in the half-open interval `(-1, 1]`. -/
theorem flgrNode_mem_Ioc (M : ℕ) (j : Fin M) : flgrNode M j ∈ Set.Ioc (-1 : ℝ) 1 := by
  cases M with
  | zero => exact j.elim0
  | succ m =>
    exact Fin.lastCases (by rw [flgrNode_last]; exact ⟨by norm_num, le_rfl⟩)
      (fun i ↦ Set.Ioo_subset_Ioc_self (flgrNode_castSucc_mem_Ioo m i)) j

/-- Every fLGR node is strictly greater than `-1`, hence distinct from `-1`. -/
theorem flgrNode_ne_neg_one (M : ℕ) (j : Fin M) : flgrNode M j ≠ -1 :=
  (flgrNode_mem_Ioc M j).1.ne'

/-- Every LGR node `lgrNode M j` lies in the half-open interval `[-1, 1)`. -/
theorem lgrNode_mem_Ico (M : ℕ) (j : Fin M) : lgrNode M j ∈ Set.Ico (-1 : ℝ) 1 := by
  cases M with
  | zero => exact j.elim0
  | succ m =>
    exact Fin.cases (by rw [lgrNode_zero]; exact ⟨le_rfl, by norm_num⟩)
      (fun i ↦ Set.Ioo_subset_Ico_self (lgrNode_succ_mem_Ioo m i)) j

/-- Every LGR node is strictly less than `1`, hence distinct from `1`. -/
theorem lgrNode_ne_one (M : ℕ) (j : Fin M) : lgrNode M j ≠ 1 :=
  (lgrNode_mem_Ico M j).2.ne

/-- The fLGR nodes `flgrNode M` are strictly increasing. -/
theorem strictMono_flgrNode (M : ℕ) : StrictMono (flgrNode M) := by
  cases M with
  | zero => exact fun i ↦ i.elim0
  | succ m =>
    intro i j
    refine Fin.lastCases (fun hij ↦ absurd hij (not_lt_of_ge (Fin.le_last j))) (fun i' ↦ ?_) i
    refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij ↦ ?_) j
    · rw [flgrNode_last]; exact (flgrNode_castSucc_mem_Ioo m i').2
    · rw [flgrNode_castSucc, flgrNode_castSucc]
      exact Polynomial.strictMono_jacobiZero (by norm_num) (by norm_num) m
        (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- The fLGR nodes `flgrNode M` are pairwise distinct. -/
theorem injective_flgrNode (M : ℕ) : Function.Injective (flgrNode M) :=
  (strictMono_flgrNode M).injective

/-- The LGR nodes `lgrNode M` are strictly increasing. -/
theorem strictMono_lgrNode (M : ℕ) : StrictMono (lgrNode M) := by
  cases M with
  | zero => exact fun i ↦ i.elim0
  | succ m =>
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases (fun hij ↦ absurd hij (lt_irrefl 0)) (fun j' _ ↦ ?_) j
      rw [lgrNode_zero]; exact (lgrNode_succ_mem_Ioo m j').1
    · refine Fin.cases (fun hij ↦ absurd hij (not_lt_of_ge (Fin.zero_le _))) (fun j' hij ↦ ?_) j
      rw [lgrNode_succ, lgrNode_succ]
      exact Polynomial.strictMono_jacobiZero (by norm_num) (by norm_num) m
        (Fin.succ_lt_succ_iff.mp hij)

/-- The LGR nodes `lgrNode M` are pairwise distinct. -/
theorem injective_lgrNode (M : ℕ) : Function.Injective (lgrNode M) :=
  (strictMono_lgrNode M).injective

/-- Exact root characterization of the flipped Radau polynomial `P_{m+1} - P_m`: its real zeros are
precisely the `m + 1` nodes `flgrNode (m + 1) j`. -/
theorem eval_jacobiPoly_sub_prev_eq_zero_iff (m : ℕ) (x : ℝ) :
    (Polynomial.jacobiPoly ℝ 0 0 (m + 1) - Polynomial.jacobiPoly ℝ 0 0 m).eval x = 0 ↔
      ∃ j : Fin (m + 1), x = flgrNode (m + 1) j := by
  rw [jacobiPoly_zero_zero_sub_prev, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, mul_eq_zero, sub_eq_zero]
  refine ⟨?_, ?_⟩
  · rintro (rfl | hx)
    · exact ⟨Fin.last m, (flgrNode_last m).symm⟩
    · obtain ⟨k, rfl⟩ := (Polynomial.mem_roots_jacobiPoly_iff_exists_jacobiZero
        (by norm_num) (by norm_num)).mp ((Polynomial.mem_roots
          (Polynomial.jacobiPoly_ne_zero_of_gt_neg_one (by norm_num) 0 m)).mpr hx)
      exact ⟨k.castSucc, (flgrNode_castSucc m k).symm⟩
  · rintro ⟨j, rfl⟩
    refine Fin.lastCases (Or.inl (flgrNode_last m)) (fun k ↦ Or.inr ?_) j
    rw [flgrNode_castSucc]; exact Polynomial.eval_jacobiZero (by norm_num) (by norm_num) m k

/-- Exact root characterization of the standard Radau polynomial `P_{m+1} + P_m`: its real zeros are
precisely the `m + 1` nodes `lgrNode (m + 1) j`. -/
theorem eval_jacobiPoly_add_prev_eq_zero_iff (m : ℕ) (x : ℝ) :
    (Polynomial.jacobiPoly ℝ 0 0 (m + 1) + Polynomial.jacobiPoly ℝ 0 0 m).eval x = 0 ↔
      ∃ j : Fin (m + 1), x = lgrNode (m + 1) j := by
  rw [jacobiPoly_zero_zero_add_prev, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, mul_eq_zero, add_eq_zero_iff_eq_neg]
  refine ⟨?_, ?_⟩
  · rintro (rfl | hx)
    · exact ⟨0, (lgrNode_zero m).symm⟩
    · obtain ⟨k, rfl⟩ := (Polynomial.mem_roots_jacobiPoly_iff_exists_jacobiZero
        (by norm_num) (by norm_num)).mp ((Polynomial.mem_roots
          (Polynomial.jacobiPoly_ne_zero_of_gt_neg_one (by norm_num) 1 m)).mpr hx)
      exact ⟨k.succ, (lgrNode_succ m k).symm⟩
  · rintro ⟨j, rfl⟩
    refine Fin.cases (Or.inl (lgrNode_zero m)) (fun k ↦ Or.inr ?_) j
    rw [lgrNode_succ]; exact Polynomial.eval_jacobiZero (by norm_num) (by norm_num) m k

/-- Node reflection symmetry: `flgrNode M j = -lgrNode M j.rev`. -/
theorem flgrNode_eq_neg_lgrNode_rev (M : ℕ) (j : Fin M) : flgrNode M j = -lgrNode M j.rev := by
  cases M with
  | zero => exact j.elim0
  | succ m =>
    refine Fin.lastCases (by rw [flgrNode_last, Fin.rev_last, lgrNode_zero, neg_neg]) (fun k ↦ ?_) j
    rw [flgrNode_castSucc, Fin.rev_castSucc, lgrNode_succ,
      Polynomial.jacobiZero_eq_neg_jacobiZero_rev (by norm_num) (by norm_num) m k]

/-- Node reflection symmetry: `lgrNode M j = -flgrNode M j.rev`. -/
theorem lgrNode_eq_neg_flgrNode_rev (M : ℕ) (j : Fin M) : lgrNode M j = -flgrNode M j.rev := by
  rw [flgrNode_eq_neg_lgrNode_rev M j.rev, Fin.rev_rev, neg_neg]

/-! ### 3. Quadrature Weights, Reflection, Exactness, and Positivity -/

/-- The `j`-th flipped Legendre–Gauss–Radau quadrature weight on `M` nodes, defined as the integral
over `[-1, 1]` of the `j`-th cardinal Lagrange polynomial on `flgrNode M`. -/
noncomputable def flgrWeight (M : ℕ) (j : Fin M) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (Lagrange.basis Finset.univ (flgrNode M) j).eval x

/-- Definitional equation for `flgrWeight`. -/
theorem flgrWeight_def (M : ℕ) (j : Fin M) :
    flgrWeight M j = ∫ x in (-1 : ℝ)..1, (Lagrange.basis Finset.univ (flgrNode M) j).eval x := rfl

/-- The `j`-th standard Legendre–Gauss–Radau quadrature weight on `M` nodes, defined as the integral
over `[-1, 1]` of the `j`-th cardinal Lagrange polynomial on `lgrNode M`. -/
noncomputable def lgrWeight (M : ℕ) (j : Fin M) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (Lagrange.basis Finset.univ (lgrNode M) j).eval x

/-- Definitional equation for `lgrWeight`. -/
theorem lgrWeight_def (M : ℕ) (j : Fin M) :
    lgrWeight M j = ∫ x in (-1 : ℝ)..1, (Lagrange.basis Finset.univ (lgrNode M) j).eval x := rfl

/-- Reflection symmetry of cardinal Lagrange polynomials between fLGR and LGR grids:
`ℓ_j^{fLGR}(x) = ℓ_{j.rev}^{LGR}(-x)`. -/
theorem eval_lagrangeBasis_flgrNode_eq_rev (M : ℕ) (j : Fin M) (x : ℝ) :
    (Lagrange.basis Finset.univ (flgrNode M) j).eval x =
      (Lagrange.basis Finset.univ (lgrNode M) j.rev).eval (-x) := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  have heq : (Finset.univ.erase j).image Fin.rev = Finset.univ.erase j.rev := by
    ext k; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨i, hij, h⟩ ↦ h ▸ Fin.rev_injective.ne hij,
      fun hk ↦ ⟨k.rev, fun h ↦ hk (by rw [← h, Fin.rev_rev]), Fin.rev_rev k⟩⟩
  rw [← heq, Finset.prod_image fun a _ b _ hab ↦ Fin.rev_injective hab]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hden : -lgrNode M j.rev - -lgrNode M i.rev = -(lgrNode M j.rev - lgrNode M i.rev) := by ring
  have hnum : x - -lgrNode M i.rev = -(-x - lgrNode M i.rev) := by ring
  rw [flgrNode_eq_neg_lgrNode_rev M j, flgrNode_eq_neg_lgrNode_rev M i, hden, hnum,
    inv_neg, neg_mul_neg]

/-- Reflection symmetry of cardinal Lagrange polynomials from LGR to fLGR grids:
`ℓ_j^{LGR}(x) = ℓ_{j.rev}^{fLGR}(-x)`. -/
theorem eval_lagrangeBasis_lgrNode_eq_rev (M : ℕ) (j : Fin M) (x : ℝ) :
    (Lagrange.basis Finset.univ (lgrNode M) j).eval x =
      (Lagrange.basis Finset.univ (flgrNode M) j.rev).eval (-x) := by
  simpa [Fin.rev_rev] using (eval_lagrangeBasis_flgrNode_eq_rev M j.rev (-x)).symm

/-- Quadrature weight reflection symmetry: `flgrWeight M j = lgrWeight M j.rev`. -/
theorem flgrWeight_eq_lgrWeight_rev (M : ℕ) (j : Fin M) : flgrWeight M j = lgrWeight M j.rev := by
  rw [flgrWeight_def, lgrWeight_def, funext (eval_lagrangeBasis_flgrNode_eq_rev M j),
    intervalIntegral.integral_comp_neg
      (fun y ↦ (Lagrange.basis Finset.univ (lgrNode M) j.rev).eval y), neg_neg]

/-- Quadrature weight reflection symmetry: `lgrWeight M j = flgrWeight M j.rev`. -/
theorem lgrWeight_eq_flgrWeight_rev (M : ℕ) (j : Fin M) : lgrWeight M j = flgrWeight M j.rev := by
  rw [flgrWeight_eq_lgrWeight_rev M j.rev, Fin.rev_rev]

/-- **Flipped Legendre–Gauss–Radau quadrature exactness** (`degree` version): for every `m : ℕ` and
every polynomial `p : ℝ[X]` with `p.degree < (2 * m + 1 : ℕ)`, the integral of `p` on `[-1, 1]`
equals its `(m + 1)`-point fLGR quadrature sum. -/
theorem integral_poly_eq_sum_flgrWeight_of_degree_lt (m : ℕ) {p : ℝ[X]}
    (hp : p.degree < ((2 * m + 1 : ℕ) : WithBot ℕ)) :
    ∫ x in (-1 : ℝ)..1, p.eval x =
      ∑ j : Fin (m + 1), flgrWeight (m + 1) j * p.eval (flgrNode (m + 1) j) := by
  let P : ℝ[X] := Polynomial.jacobiPoly ℝ 1 0 m
  let R : ℝ[X] := (Polynomial.X - 1) * P
  have hPne : P ≠ 0 := Polynomial.jacobiPoly_ne_zero_of_gt_neg_one (by norm_num) 0 m
  have hX1ne : (Polynomial.X - 1 : ℝ[X]) ≠ 0 :=
    (Polynomial.C_1 (R := ℝ)) ▸ Polynomial.X_sub_C_ne_zero (1 : ℝ)
  have hRne : R ≠ 0 := mul_ne_zero hX1ne hPne
  have hRdeg : R.degree = ((m + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hRne, Polynomial.natDegree_mul hX1ne hPne,
      show (Polynomial.X - 1 : ℝ[X]).natDegree = 1 from
        (Polynomial.C_1 (R := ℝ)) ▸ Polynomial.natDegree_X_sub_C (1 : ℝ),
      Polynomial.natDegree_jacobiPoly_of_gt_neg_one (by norm_num) (by norm_num) m, add_comm]
  let q : ℝ[X] := p / R
  let r : ℝ[X] := p % R
  have hp_div : R * q + r = p := EuclideanDomain.div_add_mod p R
  have hr_deg : r.degree < ((m + 1 : ℕ) : WithBot ℕ) := by
    simpa [hRdeg] using Polynomial.degree_mod_lt p hRne
  have hq_deg : q.degree < (m : WithBot ℕ) := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hr2m : r.degree < ((2 * m + 1 : ℕ) : WithBot ℕ) :=
        lt_of_lt_of_le hr_deg (by exact_mod_cast (by omega : m + 1 ≤ 2 * m + 1))
      have hRq_lt : (R * q).degree < ((2 * m + 1 : ℕ) : WithBot ℕ) :=
        eq_sub_of_add_eq hp_div ▸ (Polynomial.degree_sub_le p r).trans_lt (max_lt hp hr2m)
      rw [Polynomial.degree_mul, hRdeg, Polynomial.degree_eq_natDegree hq0] at hRq_lt
      have hnat : (m + 1) + q.natDegree < 2 * m + 1 := by exact_mod_cast hRq_lt
      rw [Polynomial.degree_eq_natDegree hq0]; exact_mod_cast (by omega : q.natDegree < m)
  have hRq_int : ∫ x in (-1 : ℝ)..1, (R * q).eval x = 0 := by
    have hcongr : (fun x : ℝ ↦ (R * q).eval x) =
        fun x : ℝ ↦ -((1 - x) ^ (1 : ℝ) * (1 + x) ^ (0 : ℝ) * q.eval x * P.eval x) := by
      ext x; simp only [R, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one, Real.rpow_one, Real.rpow_zero]; ring
    rw [hcongr, intervalIntegral.integral_neg,
      Polynomial.integral_jacobiWeight_mul_poly_eq_zero (by norm_num) (by norm_num) m hq_deg,
      neg_zero]
  have hR_vanish : ∀ j : Fin (m + 1), R.eval (flgrNode (m + 1) j) = 0 := fun j ↦ by
    dsimp only [R, P]; rw [← jacobiPoly_zero_zero_sub_prev m]
    exact (eval_jacobiPoly_sub_prev_eq_zero_iff m _).mpr ⟨j, rfl⟩
  have hinj : Set.InjOn (flgrNode (m + 1)) (Finset.univ : Finset (Fin (m + 1))) :=
    (injective_flgrNode (m + 1)).injOn
  have hr_interp : r = ∑ j : Fin (m + 1), Polynomial.C (p.eval (flgrNode (m + 1) j)) *
      Lagrange.basis Finset.univ (flgrNode (m + 1)) j := by
    have hr_card : r.degree < #(Finset.univ : Finset (Fin (m + 1))) := by simpa using hr_deg
    rw [Lagrange.eq_interpolate_of_eval_eq (fun j ↦ p.eval (flgrNode (m + 1) j)) hinj hr_card]
    · rfl
    · intro j _; simpa [Polynomial.eval_add, Polynomial.eval_mul, hR_vanish j] using
        congrArg (Polynomial.eval (flgrNode (m + 1) j)) hp_div
  have hsplit : (fun x : ℝ ↦ p.eval x) = fun x : ℝ ↦ (R * q).eval x + r.eval x := by
    ext x; rw [← hp_div, Polynomial.eval_add]
  rw [hsplit, intervalIntegral.integral_add ((R * q).continuous.intervalIntegrable (-1) 1)
    (r.continuous.intervalIntegrable (-1) 1), hRq_int, zero_add]
  have hr_fun : (fun x : ℝ ↦ r.eval x) = fun x : ℝ ↦ ∑ j : Fin (m + 1),
      p.eval (flgrNode (m + 1) j) * (Lagrange.basis Finset.univ (flgrNode (m + 1)) j).eval x := by
    ext x; simp [hr_interp, Polynomial.eval_finsetSum, Polynomial.eval_mul]
  rw [hr_fun, intervalIntegral.integral_finsetSum fun j _ ↦
    ((Lagrange.basis Finset.univ (flgrNode (m + 1)) j).continuous.const_mul
      _).intervalIntegrable (-1) 1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, ← flgrWeight_def, mul_comm]

/-- **Flipped Legendre–Gauss–Radau quadrature exactness**: for every `m : ℕ` and every polynomial
`p : ℝ[X]` with `p.natDegree ≤ 2 * m`, the integral of `p` on `[-1, 1]` equals its `(m + 1)`-point
fLGR quadrature sum. -/
theorem integral_poly_eq_sum_flgrWeight (m : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * m) :
    ∫ x in (-1 : ℝ)..1, p.eval x =
      ∑ j : Fin (m + 1), flgrWeight (m + 1) j * p.eval (flgrNode (m + 1) j) :=
  integral_poly_eq_sum_flgrWeight_of_degree_lt m
    (lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp)))

/-- **Standard Legendre–Gauss–Radau quadrature exactness** (`degree` version): for every `m : ℕ` and
every polynomial `p : ℝ[X]` with `p.degree < (2 * m + 1 : ℕ)`, the integral of `p` on `[-1, 1]`
equals its `(m + 1)`-point LGR quadrature sum. -/
theorem integral_poly_eq_sum_lgrWeight_of_degree_lt (m : ℕ) {p : ℝ[X]}
    (hp : p.degree < ((2 * m + 1 : ℕ) : WithBot ℕ)) :
    ∫ x in (-1 : ℝ)..1, p.eval x =
      ∑ j : Fin (m + 1), lgrWeight (m + 1) j * p.eval (lgrNode (m + 1) j) := by
  let q : ℝ[X] := p.comp (-Polynomial.X)
  have hq_deg : q.degree < ((2 * m + 1 : ℕ) : WithBot ℕ) := by
    by_cases hp0 : p = 0
    · rw [show q = 0 by simp [q, hp0], Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hnd : q.natDegree ≤ p.natDegree := Polynomial.natDegree_comp_neg_X.le
      have hp_lt : p.natDegree < 2 * m + 1 := by
        rw [Polynomial.degree_eq_natDegree hp0] at hp; exact_mod_cast hp
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (WithBot.coe_lt_coe.mpr (lt_of_le_of_lt hnd hp_lt))
  have hint : ∫ x in (-1 : ℝ)..1, q.eval x = ∫ x in (-1 : ℝ)..1, p.eval x := by
    rw [show (fun x : ℝ ↦ q.eval x) = fun x : ℝ ↦ p.eval (-x) by ext x; simp [q],
      intervalIntegral.integral_comp_neg fun y ↦ p.eval y, neg_neg]
  rw [← hint, integral_poly_eq_sum_flgrWeight_of_degree_lt m hq_deg]
  let revEquiv : Fin (m + 1) ≃ Fin (m + 1) :=
    Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩
  rw [← revEquiv.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change flgrWeight (m + 1) j.rev * q.eval (flgrNode (m + 1) j.rev) = _
  rw [flgrWeight_eq_lgrWeight_rev, Fin.rev_rev, flgrNode_eq_neg_lgrNode_rev, Fin.rev_rev]
  simp [q, Polynomial.eval_comp]

/-- **Standard Legendre–Gauss–Radau quadrature exactness**: for every `m : ℕ` and every polynomial
`p : ℝ[X]` with `p.natDegree ≤ 2 * m`, the integral of `p` on `[-1, 1]` equals its `(m + 1)`-point
LGR quadrature sum. -/
theorem integral_poly_eq_sum_lgrWeight (m : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * m) :
    ∫ x in (-1 : ℝ)..1, p.eval x =
      ∑ j : Fin (m + 1), lgrWeight (m + 1) j * p.eval (lgrNode (m + 1) j) :=
  integral_poly_eq_sum_lgrWeight_of_degree_lt m
    (lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp)))

/-- Interior fLGR quadrature weights are related to the `(1, 0)` Gauss–Jacobi weights by
`flgrWeight (m + 1) i.castSucc * (1 - jacobiZero 1 0 m i) = gaussJacobiWeight 1 0 m i`. -/
theorem flgrWeight_castSucc_mul (m : ℕ) (i : Fin m) :
    flgrWeight (m + 1) i.castSucc * (1 - Polynomial.jacobiZero 1 0 m i) =
      Polynomial.gaussJacobiWeight 1 0 m i := by
  let L := Lagrange.basis Finset.univ (Polynomial.jacobiZero 1 0 m) i
  let p : ℝ[X] := (1 - Polynomial.X) * L
  have hm_pos : 0 < m := Fin.pos i
  have hinj : Set.InjOn (Polynomial.jacobiZero 1 0 m) (Finset.univ : Finset (Fin m)) :=
    (Polynomial.strictMono_jacobiZero (by norm_num) (by norm_num) m).injective.injOn
  have hLdeg : L.degree = ((m - 1 : ℕ) : WithBot ℕ) := by
    simpa [L] using Lagrange.degree_basis hinj (Finset.mem_univ i)
  have h1Xdeg : (1 - Polynomial.X : ℝ[X]).degree ≤ 1 :=
    (Polynomial.degree_sub_le 1 Polynomial.X).trans (max_le (by simp) (by simp))
  have hp_deg : p.degree < ((2 * m + 1 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_mul_le _ _).trans_lt ((add_le_add h1Xdeg hLdeg.le).trans_lt
      (by exact_mod_cast (by omega : 1 + (m - 1) < 2 * m + 1)))
  have hquad := integral_poly_eq_sum_flgrWeight_of_degree_lt m hp_deg
  have hint : ∫ x in (-1 : ℝ)..1, p.eval x = Polynomial.gaussJacobiWeight 1 0 m i := by
    rw [Polynomial.gaussJacobiWeight_def]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp [p, L, Polynomial.jacobiWeight_def]
  rw [hint, Finset.sum_eq_single i.castSucc] at hquad
  · rw [hquad]; simp [p, L, flgrNode_castSucc, Lagrange.eval_basis_self hinj (Finset.mem_univ i)]
  · intro j _ hji
    refine Fin.lastCases (fun _ ↦ by simp [p, flgrNode_last]) (fun k hk ↦ ?_) j hji
    have hki : k ≠ i := fun h ↦ hk (h ▸ rfl)
    simp [p, L, flgrNode_castSucc, Lagrange.eval_basis_of_ne hki.symm (Finset.mem_univ k)]
  · intro hi_abs; exact absurd (Finset.mem_univ _) hi_abs

/-- Interior LGR quadrature weights are related to the `(0, 1)` Gauss–Jacobi weights by
`lgrWeight (m + 1) i.succ * (1 + jacobiZero 0 1 m i) = gaussJacobiWeight 0 1 m i`. -/
theorem lgrWeight_succ_mul (m : ℕ) (i : Fin m) :
    lgrWeight (m + 1) i.succ * (1 + Polynomial.jacobiZero 0 1 m i) =
      Polynomial.gaussJacobiWeight 0 1 m i := by
  let L := Lagrange.basis Finset.univ (Polynomial.jacobiZero 0 1 m) i
  let p : ℝ[X] := (1 + Polynomial.X) * L
  have hm_pos : 0 < m := Fin.pos i
  have hinj : Set.InjOn (Polynomial.jacobiZero 0 1 m) (Finset.univ : Finset (Fin m)) :=
    (Polynomial.strictMono_jacobiZero (by norm_num) (by norm_num) m).injective.injOn
  have hLdeg : L.degree = ((m - 1 : ℕ) : WithBot ℕ) := by
    simpa [L] using Lagrange.degree_basis hinj (Finset.mem_univ i)
  have h1Xdeg : (1 + Polynomial.X : ℝ[X]).degree ≤ 1 :=
    (Polynomial.degree_add_le 1 Polynomial.X).trans (max_le (by simp) (by simp))
  have hp_deg : p.degree < ((2 * m + 1 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_mul_le _ _).trans_lt ((add_le_add h1Xdeg hLdeg.le).trans_lt
      (by exact_mod_cast (by omega : 1 + (m - 1) < 2 * m + 1)))
  have hquad := integral_poly_eq_sum_lgrWeight_of_degree_lt m hp_deg
  have hint : ∫ x in (-1 : ℝ)..1, p.eval x = Polynomial.gaussJacobiWeight 0 1 m i := by
    rw [Polynomial.gaussJacobiWeight_def]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp [p, L, Polynomial.jacobiWeight_def]
  rw [hint, Finset.sum_eq_single i.succ] at hquad
  · rw [hquad]; simp [p, L, lgrNode_succ, Lagrange.eval_basis_self hinj (Finset.mem_univ i)]
  · intro j _ hji
    refine Fin.cases (fun _ ↦ by simp [p, lgrNode_zero]) (fun k hk ↦ ?_) j hji
    have hki : k ≠ i := fun h ↦ hk (h ▸ rfl)
    simp [p, L, lgrNode_succ, Lagrange.eval_basis_of_ne hki.symm (Finset.mem_univ k)]
  · intro hi_abs; exact absurd (Finset.mem_univ _) hi_abs

/-- Unweighted `L²([-1, 1])` norm of `jacobiPoly ℝ 1 0 m`:
`∫ x in (-1 : ℝ)..1, (jacobiPoly ℝ 1 0 m).eval x ^ 2 = 2` for every `m : ℕ`. -/
theorem integral_jacobiPoly_one_zero_sq (m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (Polynomial.jacobiPoly ℝ 1 0 m).eval x ^ 2 = 2 := by
  induction m with
  | zero => simp only [Polynomial.jacobiPoly_zero, Polynomial.eval_one, one_pow]; norm_num
  | succ k ih =>
    let P0 := Polynomial.jacobiPoly ℝ 0 0 (k + 1)
    let P1 := Polynomial.jacobiPoly ℝ 1 0 k
    let P2 := Polynomial.jacobiPoly ℝ 1 0 (k + 1)
    have hstep : ∀ x : ℝ, ((k : ℝ) + 2) * P2.eval x =
        (2 * (k : ℝ) + 3) * P0.eval x + ((k : ℝ) + 1) * P1.eval x := fun x ↦ by
      have hev := congrArg (Polynomial.eval x)
        (Polynomial.jacobiPoly_param_shift_alpha_cleared ℝ 1 0 k)
      simp only [sub_self, add_zero, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_C] at hev
      linarith
    have hsq : (fun x : ℝ ↦ ((k : ℝ) + 2) ^ 2 * P2.eval x ^ 2) = fun x : ℝ ↦
        ((2 * (k : ℝ) + 3) ^ 2 * P0.eval x ^ 2 + ((k : ℝ) + 1) ^ 2 * P1.eval x ^ 2) +
          2 * (2 * (k : ℝ) + 3) * ((k : ℝ) + 1) *
            ((1 - x) ^ (0 : ℝ) * (1 + x) ^ (0 : ℝ) * P1.eval x * P0.eval x) := by
      ext x; rw [Real.rpow_zero, Real.rpow_zero]
      linear_combination (((k : ℝ) + 2) * P2.eval x + (2 * (k : ℝ) + 3) * P0.eval x +
        ((k : ℝ) + 1) * P1.eval x) * hstep x
    have hdeg_lt : P1.degree < ((k + 1 : ℕ) : WithBot ℕ) :=
      lt_of_le_of_lt (Polynomial.degree_jacobiPoly_le ℝ 1 0 k)
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k))
    have horth := Polynomial.integral_jacobiWeight_mul_poly_eq_zero
      (α := 0) (β := 0) (by norm_num) (by norm_num) (k + 1) hdeg_lt
    have hleg : ∫ x in (-1 : ℝ)..1, P0.eval x ^ 2 = 2 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
      rw [← Polynomial.jacobiNormSq_zero_zero (k + 1), Polynomial.jacobiNormSq_def]
      exact intervalIntegral.integral_congr fun x _ ↦ by simp [P0, Polynomial.jacobiWeight_def]
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ (2 * (k : ℝ) + 3) ^ 2 * P0.eval x ^ 2)
        volume (-1) 1 := ((P0.continuous.pow 2).const_mul _).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun x : ℝ ↦ ((k : ℝ) + 1) ^ 2 * P1.eval x ^ 2)
        volume (-1) 1 := ((P1.continuous.pow 2).const_mul _).intervalIntegrable _ _
    have hint3 : IntervalIntegrable (fun x : ℝ ↦ 2 * (2 * (k : ℝ) + 3) * ((k : ℝ) + 1) *
        ((1 - x) ^ (0 : ℝ) * (1 + x) ^ (0 : ℝ) * P1.eval x * P0.eval x)) volume (-1) 1 := by
      have hc : Continuous fun x : ℝ ↦
          (1 - x) ^ (0 : ℝ) * (1 + x) ^ (0 : ℝ) * P1.eval x * P0.eval x := by
        simp only [Real.rpow_zero, one_mul]; exact P1.continuous.mul P0.continuous
      exact (hc.const_mul _).intervalIntegrable _ _
    have hmul_int := congrArg (fun f : ℝ → ℝ ↦ ∫ x in (-1 : ℝ)..1, f x) hsq
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, horth, mul_zero,
      add_zero, hleg, ih] at hmul_int
    have hk2 : ((k : ℝ) + 2) ^ 2 ≠ 0 := by positivity
    have hk3 : 2 * ((k + 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 3 := by push_cast; ring
    have hk3_ne : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
    rw [hk3] at hmul_int
    apply mul_left_cancel₀ hk2; rw [hmul_int]; field_simp [hk3_ne]; ring

/-- Unweighted `L²([-1, 1])` norm of `jacobiPoly ℝ 0 1 m`:
`∫ x in (-1 : ℝ)..1, (jacobiPoly ℝ 0 1 m).eval x ^ 2 = 2` for every `m : ℕ`. -/
theorem integral_jacobiPoly_zero_one_sq (m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (Polynomial.jacobiPoly ℝ 0 1 m).eval x ^ 2 = 2 := by
  have hfun : (fun x : ℝ ↦ (Polynomial.jacobiPoly ℝ 0 1 m).eval x ^ 2) =
      fun x : ℝ ↦ (Polynomial.jacobiPoly ℝ 1 0 m).eval (-x) ^ 2 := by
    ext x
    rw [Polynomial.jacobiPoly_eval_neg, mul_pow, ← pow_mul, mul_comm m 2, pow_mul,
      neg_one_sq, one_pow, one_mul]
  rw [hfun,
    intervalIntegral.integral_comp_neg fun y ↦ (Polynomial.jacobiPoly ℝ 1 0 m).eval y ^ 2,
    neg_neg, integral_jacobiPoly_one_zero_sq]

/-- Closed-form right-endpoint weight of `(m + 1)`-point flipped Legendre–Gauss–Radau quadrature:
`flgrWeight (m + 1) (Fin.last m) = 2 / (m + 1) ^ 2`. -/
theorem flgrWeight_last (m : ℕ) :
    flgrWeight (m + 1) (Fin.last m) = 2 / ((m : ℝ) + 1) ^ 2 := by
  let P : ℝ[X] := Polynomial.jacobiPoly ℝ 1 0 m
  have hPdeg : (P ^ 2).natDegree ≤ 2 * m :=
    (Polynomial.natDegree_pow P 2).trans_le
      (Nat.mul_le_mul_left 2 (Polynomial.natDegree_jacobiPoly_le ℝ 1 0 m))
  have hquad := integral_poly_eq_sum_flgrWeight m hPdeg
  have hsum : ∑ j : Fin (m + 1), flgrWeight (m + 1) j * (P ^ 2).eval (flgrNode (m + 1) j) =
      flgrWeight (m + 1) (Fin.last m) * ((m : ℝ) + 1) ^ 2 := by
    rw [Finset.sum_eq_single (Fin.last m)]
    · have hev1 : P.eval 1 = (m : ℝ) + 1 := by
        rw [Polynomial.eval_one_jacobiPoly,
          show (1 : ℝ) + (m : ℝ) = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
          Ring.choose_natCast, Nat.choose_succ_self_right]
        push_cast; ring
      simp [Polynomial.eval_pow, flgrNode_last, hev1]
    · intro j _ hj
      refine Fin.lastCases (fun h ↦ absurd rfl h) (fun k _ ↦ ?_) j hj
      have hz := Polynomial.eval_jacobiZero (α := 1) (β := 0) (by norm_num) (by norm_num) m k
      simp [P, Polynomial.eval_pow, flgrNode_castSucc, hz]
    · intro hl; exact absurd (Finset.mem_univ _) hl
  have hint : ∫ x in (-1 : ℝ)..1, (P ^ 2).eval x = 2 := by
    simpa [P, Polynomial.eval_pow] using integral_jacobiPoly_one_zero_sq m
  rw [hint, hsum] at hquad
  exact eq_div_of_mul_eq (by positivity) hquad.symm

/-- Closed-form left-endpoint weight of `(m + 1)`-point standard Legendre–Gauss–Radau quadrature:
`lgrWeight (m + 1) 0 = 2 / (m + 1) ^ 2`. -/
theorem lgrWeight_zero (m : ℕ) :
    lgrWeight (m + 1) 0 = 2 / ((m : ℝ) + 1) ^ 2 := by
  rw [lgrWeight_eq_flgrWeight_rev, Fin.rev_zero, flgrWeight_last]

/-- Strict positivity of every flipped Legendre–Gauss–Radau quadrature weight. -/
theorem flgrWeight_pos (M : ℕ) (j : Fin M) : 0 < flgrWeight M j := by
  cases M with
  | zero => exact j.elim0
  | succ m =>
    refine Fin.lastCases (by rw [flgrWeight_last]; positivity) (fun i ↦ ?_) j
    have h1x : 0 < 1 - Polynomial.jacobiZero 1 0 m i :=
      sub_pos.mpr (Polynomial.jacobiZero_mem_Ioo (by norm_num) (by norm_num) m i).2
    exact pos_of_mul_pos_left ((flgrWeight_castSucc_mul m i).symm ▸
      Polynomial.gaussJacobiWeight_pos (by norm_num) (by norm_num) m i) h1x.le

/-- Strict positivity of every standard Legendre–Gauss–Radau quadrature weight. -/
theorem lgrWeight_pos (M : ℕ) (j : Fin M) : 0 < lgrWeight M j :=
  lgrWeight_eq_flgrWeight_rev M j ▸ flgrWeight_pos M j.rev

/-- The `(m + 1)` flipped Legendre–Gauss–Radau quadrature weights sum to `2`. -/
theorem sum_flgrWeight (m : ℕ) : ∑ j : Fin (m + 1), flgrWeight (m + 1) j = 2 := by
  have h := integral_poly_eq_sum_flgrWeight m (p := 1) (by simp)
  simp only [Polynomial.eval_one, mul_one] at h; norm_num at h; exact h.symm

/-- The `(m + 1)` standard Legendre–Gauss–Radau quadrature weights sum to `2`. -/
theorem sum_lgrWeight (m : ℕ) : ∑ j : Fin (m + 1), lgrWeight (m + 1) j = 2 := by
  have h := integral_poly_eq_sum_lgrWeight m (p := 1) (by simp)
  simp only [Polynomial.eval_one, mul_one] at h; norm_num at h; exact h.symm

/-! ### 4. Cardinal Legendre Expansion on fLGR and LGR Grids -/

private lemma lagrangeBasis_radau_eq_sum_jacobiPoly {m : ℕ} {ξ : Fin (m + 1) → ℝ}
    (hξ : Function.Injective ξ) {w : Fin (m + 1) → ℝ}
    (hquad : ∀ p : ℝ[X], p.degree < ((2 * m + 1 : ℕ) : WithBot ℕ) →
      ∫ x in (-1 : ℝ)..1, p.eval x = ∑ i : Fin (m + 1), w i * p.eval (ξ i))
    (j : Fin (m + 1)) :
    Lagrange.basis Finset.univ ξ j =
      ∑ k : Fin (m + 1),
        Polynomial.C (w j * ((Polynomial.jacobiPoly ℝ 0 0 k).eval (ξ j) /
          Polynomial.jacobiNormSq 0 0 k)) * Polynomial.jacobiPoly ℝ 0 0 k := by
  let L := Lagrange.basis Finset.univ ξ j
  have hLdeg : L.degree = (m : WithBot ℕ) := by
    simpa [L] using Lagrange.degree_basis hξ.injOn (Finset.mem_univ j)
  have hL_lt : L.degree < ((m + 1 : ℕ) : WithBot ℕ) :=
    hLdeg ▸ WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)
  change L = _
  rw [Polynomial.poly_eq_sum_jacobiPoly (α := 0) (β := 0) (by norm_num) (by norm_num) (m + 1) hL_lt]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod_deg : (L * Polynomial.jacobiPoly ℝ 0 0 k).degree < ((2 * m + 1 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_mul_le L _).trans_lt
      ((add_le_add hLdeg.le (Polynomial.degree_jacobiPoly_le ℝ 0 0 k)).trans_lt
        (by exact_mod_cast (by omega : m + k.val < 2 * m + 1)))
  have hint_eq : ∫ x in (-1 : ℝ)..1,
      Polynomial.jacobiWeight 0 0 x * L.eval x * (Polynomial.jacobiPoly ℝ 0 0 k).eval x =
      w j * (Polynomial.jacobiPoly ℝ 0 0 k).eval (ξ j) := by
    have hfun : (fun x : ℝ ↦
        Polynomial.jacobiWeight 0 0 x * L.eval x * (Polynomial.jacobiPoly ℝ 0 0 k).eval x) =
        fun x : ℝ ↦ (L * Polynomial.jacobiPoly ℝ 0 0 k).eval x := by
      ext x; simp [Polynomial.jacobiWeight_def, Polynomial.eval_mul]
    rw [hfun, hquad _ hprod_deg, Finset.sum_eq_single j]
    · simp [L, Polynomial.eval_mul, Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ j)]
    · intro i _ hij
      simp [L, Polynomial.eval_mul, Lagrange.eval_basis_of_ne hij.symm (Finset.mem_univ i)]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hint_eq]; congr 2; ring

/-- Exact cardinal Legendre polynomial expansion of the `j`-th Lagrange basis polynomial on the
`M`-point flipped Legendre–Gauss–Radau grid `flgrNode M`. -/
theorem lagrangeBasis_flgrNode_eq_sum_jacobiPoly (M : ℕ) (j : Fin M) :
    Lagrange.basis Finset.univ (flgrNode M) j =
      ∑ k : Fin M,
        Polynomial.C (flgrWeight M j *
          ((Polynomial.jacobiPoly ℝ 0 0 k).eval (flgrNode M j) / Polynomial.jacobiNormSq 0 0 k)) *
        Polynomial.jacobiPoly ℝ 0 0 k := by
  cases M with
  | zero => exact j.elim0
  | succ m =>
    exact lagrangeBasis_radau_eq_sum_jacobiPoly (injective_flgrNode (m + 1))
      (fun _ hp ↦ integral_poly_eq_sum_flgrWeight_of_degree_lt m hp) j

/-- Pointwise cardinal Legendre expansion of the `j`-th Lagrange basis polynomial on
`flgrNode M`. -/
theorem eval_lagrangeBasis_flgrNode_eq_sum_jacobiPoly (M : ℕ) (j : Fin M) (x : ℝ) :
    (Lagrange.basis Finset.univ (flgrNode M) j).eval x =
      flgrWeight M j * ∑ k : Fin M,
        (Polynomial.jacobiPoly ℝ 0 0 k).eval (flgrNode M j) *
          (Polynomial.jacobiPoly ℝ 0 0 k).eval x / Polynomial.jacobiNormSq 0 0 k := by
  rw [lagrangeBasis_flgrNode_eq_sum_jacobiPoly M j, Polynomial.eval_finsetSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring

/-- Pointwise cardinal Legendre expansion on `flgrNode M` with explicit Legendre normalization
`2 / (2k + 1)`. -/
theorem eval_lagrangeBasis_flgrNode_eq_sum_legendre (M : ℕ) (j : Fin M) (x : ℝ) :
    (Lagrange.basis Finset.univ (flgrNode M) j).eval x =
      flgrWeight M j * ∑ k : Fin M, (2 * (k : ℝ) + 1) / 2 *
        (Polynomial.jacobiPoly ℝ 0 0 k).eval (flgrNode M j) *
        (Polynomial.jacobiPoly ℝ 0 0 k).eval x := by
  rw [eval_lagrangeBasis_flgrNode_eq_sum_jacobiPoly M j x]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.jacobiNormSq_zero_zero]
  have hk : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk]

/-- Exact cardinal Legendre polynomial expansion of the `j`-th Lagrange basis polynomial on the
`M`-point standard Legendre–Gauss–Radau grid `lgrNode M`. -/
theorem lagrangeBasis_lgrNode_eq_sum_jacobiPoly (M : ℕ) (j : Fin M) :
    Lagrange.basis Finset.univ (lgrNode M) j =
      ∑ k : Fin M,
        Polynomial.C (lgrWeight M j *
          ((Polynomial.jacobiPoly ℝ 0 0 k).eval (lgrNode M j) / Polynomial.jacobiNormSq 0 0 k)) *
        Polynomial.jacobiPoly ℝ 0 0 k := by
  cases M with
  | zero => exact j.elim0
  | succ m =>
    exact lagrangeBasis_radau_eq_sum_jacobiPoly (injective_lgrNode (m + 1))
      (fun _ hp ↦ integral_poly_eq_sum_lgrWeight_of_degree_lt m hp) j

/-- Pointwise cardinal Legendre expansion of the `j`-th Lagrange basis polynomial on
`lgrNode M`. -/
theorem eval_lagrangeBasis_lgrNode_eq_sum_jacobiPoly (M : ℕ) (j : Fin M) (x : ℝ) :
    (Lagrange.basis Finset.univ (lgrNode M) j).eval x =
      lgrWeight M j * ∑ k : Fin M,
        (Polynomial.jacobiPoly ℝ 0 0 k).eval (lgrNode M j) *
          (Polynomial.jacobiPoly ℝ 0 0 k).eval x / Polynomial.jacobiNormSq 0 0 k := by
  rw [lagrangeBasis_lgrNode_eq_sum_jacobiPoly M j, Polynomial.eval_finsetSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring

/-- Pointwise cardinal Legendre expansion on `lgrNode M` with explicit Legendre normalization
`2 / (2k + 1)`. -/
theorem eval_lagrangeBasis_lgrNode_eq_sum_legendre (M : ℕ) (j : Fin M) (x : ℝ) :
    (Lagrange.basis Finset.univ (lgrNode M) j).eval x =
      lgrWeight M j * ∑ k : Fin M, (2 * (k : ℝ) + 1) / 2 *
        (Polynomial.jacobiPoly ℝ 0 0 k).eval (lgrNode M j) *
        (Polynomial.jacobiPoly ℝ 0 0 k).eval x := by
  rw [eval_lagrangeBasis_lgrNode_eq_sum_jacobiPoly M j x]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.jacobiNormSq_zero_zero]
  have hk : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk]

/-! ### 5. Integrated Legendre Polynomials -/

/-- The `k`-th integrated Legendre polynomial `ℐ_k(X) = ∫_{-1}^X P_k(s) ds`, given in closed form
by `1 + X` for `k = 0` and `(P_{m + 2}(X) - P_m(X)) / (2m + 3)` for `k = m + 1`. -/
noncomputable def integratedLegendre : ℕ → ℝ[X]
  | 0 => 1 + Polynomial.X
  | m + 1 => Polynomial.C (1 / (2 * (m : ℝ) + 3)) *
      (Polynomial.jacobiPoly ℝ 0 0 (m + 2) - Polynomial.jacobiPoly ℝ 0 0 m)

/-- Definitional equation for `integratedLegendre`. -/
theorem integratedLegendre_def (k : ℕ) :
    integratedLegendre k = match k with
      | 0 => 1 + Polynomial.X
      | m + 1 => Polynomial.C (1 / (2 * (m : ℝ) + 3)) *
          (Polynomial.jacobiPoly ℝ 0 0 (m + 2) - Polynomial.jacobiPoly ℝ 0 0 m) := by
  cases k <;> rfl

@[simp, grind =]
theorem integratedLegendre_zero : integratedLegendre 0 = 1 + Polynomial.X := rfl

@[simp, grind =]
theorem integratedLegendre_succ (m : ℕ) :
    integratedLegendre (m + 1) =
      Polynomial.C (1 / (2 * (m : ℝ) + 3)) *
        (Polynomial.jacobiPoly ℝ 0 0 (m + 2) - Polynomial.jacobiPoly ℝ 0 0 m) := rfl

/-- Formal derivative identity `(integratedLegendre k).derivative = jacobiPoly ℝ 0 0 k`. -/
@[simp]
theorem derivative_integratedLegendre (k : ℕ) :
    (integratedLegendre k).derivative = Polynomial.jacobiPoly ℝ 0 0 k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [integratedLegendre_succ, Polynomial.derivative_C_mul, Polynomial.derivative_sub,
      Polynomial.derivative_jacobiPoly_succ ℝ 0 0 (m + 1)]
    have h01 : (0 : ℝ) + 1 = 1 := zero_add 1
    have hc : (((m + 1 : ℕ) : ℝ) + 0 + 0 + 2) / 2 = ((m + 1 : ℕ) : ℝ) / 2 + 1 := by
      push_cast; ring
    rw [h01, hc]
    have hstep : Polynomial.C (2 * (m : ℝ) + 3) * Polynomial.jacobiPoly ℝ 0 0 (m + 1) =
        Polynomial.C (((m + 1 : ℕ) : ℝ) / 2 + 1) * Polynomial.jacobiPoly ℝ 1 1 (m + 1) -
          (Polynomial.jacobiPoly ℝ 0 0 m).derivative := by
      cases m with
      | zero =>
        rw [Polynomial.jacobiPoly_zero, Polynomial.derivative_one, sub_zero,
          Polynomial.jacobiPoly_one, Polynomial.jacobiPoly_one]
        simp only [Nat.cast_zero, zero_add, sub_self, zero_div, map_zero, mul_zero, add_zero,
          Nat.cast_one]
        rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]; congr 2; norm_num
      | succ n =>
        rw [Polynomial.derivative_jacobiPoly_succ ℝ 0 0 n, h01]
        have hA1 := Polynomial.jacobiPoly_param_shift_alpha_cleared ℝ 1 1 (n + 1)
        have hA0 := Polynomial.jacobiPoly_param_shift_alpha_cleared ℝ 1 1 n
        have hB := Polynomial.jacobiPoly_param_shift_beta_cleared ℝ 0 1 (n + 1)
        rw [sub_self] at hA1 hA0 hB
        have hcomb : Polynomial.C (2 * (2 * ((n + 1 : ℕ) : ℝ) + 3)) *
            Polynomial.jacobiPoly ℝ 0 0 (n + 1 + 1) =
            Polynomial.C (((n + 1 + 1 : ℕ) : ℝ) + 2) * Polynomial.jacobiPoly ℝ 1 1 (n + 1 + 1) -
              Polynomial.C ((n : ℝ) + 2) * Polynomial.jacobiPoly ℝ 1 1 n := by
          push_cast at hA1 hA0 hB ⊢
          simp only [map_add, map_mul, map_ofNat, map_one, map_zero] at hA1 hA0 hB ⊢
          linear_combination 2 * hB + hA1 + hA0
        have hhalf := congrArg (Polynomial.C (2 : ℝ)⁻¹ * ·) hcomb
        rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc,
          ← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_mul] at hhalf
        have hc1 : (2 : ℝ)⁻¹ * (2 * (2 * ((n + 1 : ℕ) : ℝ) + 3)) = 2 * ((n + 1 : ℕ) : ℝ) + 3 := by
          ring
        have hc2 : (2 : ℝ)⁻¹ * (((n + 1 + 1 : ℕ) : ℝ) + 2) =
            ((n + 1 + 1 : ℕ) : ℝ) / 2 + 1 := by ring
        have hc3 : (2 : ℝ)⁻¹ * ((n : ℝ) + 2) = ((n : ℝ) + 0 + 0 + 2) / 2 := by ring
        rwa [hc1, hc2, hc3] at hhalf
    rw [← hstep, ← mul_assoc, ← Polynomial.C_mul, one_div_mul_cancel (by positivity),
      map_one, one_mul]

/-- Left-endpoint vanishing `(integratedLegendre k).eval (-1) = 0` for all `k : ℕ`. -/
@[simp]
theorem eval_neg_one_integratedLegendre (k : ℕ) :
    (integratedLegendre k).eval (-1) = 0 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [integratedLegendre_succ, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_neg_one_jacobiPoly, Polynomial.eval_neg_one_jacobiPoly]
    simp only [zero_add, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one,
      show m + 2 = m + 1 + 1 by rfl, pow_succ]
    ring

/-- Right-endpoint evaluation `(integratedLegendre k).eval 1 = if k = 0 then 2 else 0`. -/
@[simp]
theorem eval_one_integratedLegendre (k : ℕ) :
    (integratedLegendre k).eval 1 = if k = 0 then 2 else 0 := by
  cases k with
  | zero => norm_num [integratedLegendre_zero]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, integratedLegendre_succ, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one_jacobiPoly, zero_add,
      Ring.choose_natCast, Nat.choose_self, Nat.cast_one, sub_self, mul_zero]

/-- Exact natural degree `(integratedLegendre k).natDegree = k + 1` for all `k : ℕ`. -/
@[simp]
theorem natDegree_integratedLegendre (k : ℕ) :
    (integratedLegendre k).natDegree = k + 1 := by
  have hd := derivative_integratedLegendre k
  have hPnd : (Polynomial.jacobiPoly ℝ 0 0 k).natDegree = k :=
    Polynomial.natDegree_jacobiPoly_of_gt_neg_one (by norm_num) (by norm_num) k
  have hd_ne : (integratedLegendre k).derivative ≠ 0 :=
    hd ▸ Polynomial.jacobiPoly_ne_zero_of_gt_neg_one (by norm_num) 0 k
  have hle : (integratedLegendre k).natDegree ≤ k + 1 := by
    cases k with
    | zero => rw [integratedLegendre_zero]; exact (Polynomial.natDegree_add_le _ _).trans (by simp)
    | succ m =>
      rw [integratedLegendre_succ]
      exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans
        (max_le (Polynomial.natDegree_jacobiPoly_le ℝ 0 0 (m + 2))
          ((Polynomial.natDegree_jacobiPoly_le ℝ 0 0 m).trans (by omega))))
  have h1 := Polynomial.natDegree_derivative_lt fun h0 ↦
    hd_ne (Polynomial.derivative_of_natDegree_zero h0)
  rw [hd, hPnd] at h1; omega

/-- Fundamental theorem of calculus for integrated Legendre polynomials:
`∫ s in (-1 : ℝ)..τ, (jacobiPoly ℝ 0 0 k).eval s = (integratedLegendre k).eval τ`
for all `τ : ℝ`. -/
theorem integral_jacobiPoly_zero_zero_eq_integratedLegendre (k : ℕ) (τ : ℝ) :
    ∫ s in (-1 : ℝ)..τ, (Polynomial.jacobiPoly ℝ 0 0 k).eval s =
      (integratedLegendre k).eval τ := by
  have hderiv : ∀ s ∈ Set.uIcc (-1 : ℝ) τ,
      HasDerivAt (fun x : ℝ ↦ (integratedLegendre k).eval x)
        ((Polynomial.jacobiPoly ℝ 0 0 k).eval s) s := fun s _ ↦ by
    simpa [derivative_integratedLegendre] using (integratedLegendre k).hasDerivAt s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Polynomial.jacobiPoly ℝ 0 0 k).continuous.intervalIntegrable (-1) τ),
    eval_neg_one_integratedLegendre, sub_zero]

/-! ### 6. Concrete `[Nontrivial]` Witnesses and Degree-`(2M - 1)` Sharpness -/

/-- Concrete `M = 1` fLGR node: `flgrNode 1 0 = 1`. -/
theorem flgrNode_one_zero : flgrNode 1 0 = 1 := flgrNode_last 0

/-- Concrete `M = 1` fLGR weight: `flgrWeight 1 0 = 2`. -/
theorem flgrWeight_one_zero : flgrWeight 1 0 = 2 := by simpa using flgrWeight_last 0

/-- Concrete `M = 1` LGR node: `lgrNode 1 0 = -1`. -/
theorem lgrNode_one_zero : lgrNode 1 0 = -1 := lgrNode_zero 0

/-- Concrete `M = 1` LGR weight: `lgrWeight 1 0 = 2`. -/
theorem lgrWeight_one_zero : lgrWeight 1 0 = 2 := by simpa using lgrWeight_zero 0

/-- Concrete `M = 2` fLGR nodes: `flgrNode 2 0 = -1 / 3` and `flgrNode 2 1 = 1`. -/
theorem flgrNode_two : flgrNode 2 0 = -1 / 3 ∧ flgrNode 2 1 = 1 := by
  refine ⟨?_, flgrNode_last 1⟩
  have h1 := Polynomial.jacobiSmallestZero_one (α := 1) (β := 0) (by norm_num) (by norm_num)
  rw [Polynomial.jacobiSmallestZero_def] at h1
  simp only [Nat.zero_lt_one, ↓reduceDIte] at h1
  exact (flgrNode_castSucc 1 ⟨0, Nat.zero_lt_one⟩).trans (by linarith)

/-- Concrete `M = 2` fLGR weights: `flgrWeight 2 0 = 3 / 2` and `flgrWeight 2 1 = 1 / 2`. -/
theorem flgrWeight_two : flgrWeight 2 0 = 3 / 2 ∧ flgrWeight 2 1 = 1 / 2 := by
  have hw1 : flgrWeight 2 1 = 1 / 2 := by have h := flgrWeight_last 1; norm_num at h; exact h
  have hsum := sum_flgrWeight 1
  rw [Fin.sum_univ_two, hw1] at hsum; exact ⟨by linarith, hw1⟩

/-- Concrete `M = 2` LGR nodes: `lgrNode 2 0 = -1` and `lgrNode 2 1 = 1 / 3`. -/
theorem lgrNode_two : lgrNode 2 0 = -1 ∧ lgrNode 2 1 = 1 / 3 :=
  ⟨lgrNode_zero 1, by
    rw [lgrNode_eq_neg_flgrNode_rev, show (1 : Fin 2).rev = 0 by rfl, flgrNode_two.1]; ring⟩

/-- Concrete `M = 2` LGR weights: `lgrWeight 2 0 = 1 / 2` and `lgrWeight 2 1 = 3 / 2`. -/
theorem lgrWeight_two : lgrWeight 2 0 = 1 / 2 ∧ lgrWeight 2 1 = 3 / 2 := by
  have hw0 : lgrWeight 2 0 = 1 / 2 := by have h := lgrWeight_zero 1; norm_num at h; exact h
  have hsum := sum_lgrWeight 1
  rw [Fin.sum_univ_two, hw0] at hsum; exact ⟨hw0, by linarith⟩

private lemma natDegree_X_add_C_mul_jacobiPoly_sq (c α β : ℝ) (hα : -1 < α) (hβ : -1 < β)
    (m : ℕ) :
    ((Polynomial.X + Polynomial.C c) * Polynomial.jacobiPoly ℝ α β m ^ 2).natDegree =
      2 * m + 1 := by
  have hPne := Polynomial.jacobiPoly_ne_zero_of_gt_neg_one hα β m
  rw [Polynomial.natDegree_mul (Polynomial.X_add_C_ne_zero c) (pow_ne_zero 2 hPne),
    Polynomial.natDegree_X_add_C c, Polynomial.natDegree_pow,
    Polynomial.natDegree_jacobiPoly_of_gt_neg_one hα hβ m]
  omega

/-- Degree-`(2m + 1)` sharpness of `(m + 1)`-point flipped Legendre–Gauss–Radau quadrature for
every `m : ℕ`: the degree-`(2m + 1)` polynomial `(X - 1) * P_m^{(1, 0)}(X)^2` vanishes at every
fLGR node while its integral on `[-1, 1]` is strictly negative (`-jacobiNormSq 1 0 m < 0`). -/
theorem integral_ne_sum_flgrWeight_sharp (m : ℕ) :
    let p : ℝ[X] := (Polynomial.X - 1) * Polynomial.jacobiPoly ℝ 1 0 m ^ 2
    p.natDegree = 2 * m + 1 ∧
      ∫ x in (-1 : ℝ)..1, p.eval x ≠
        ∑ j : Fin (m + 1), flgrWeight (m + 1) j * p.eval (flgrNode (m + 1) j) := by
  intro p
  have hp_eq : p = (Polynomial.X + Polynomial.C (-1 : ℝ)) * Polynomial.jacobiPoly ℝ 1 0 m ^ 2 := by
    simp [p, sub_eq_add_neg]
  refine ⟨hp_eq ▸ natDegree_X_add_C_mul_jacobiPoly_sq (-1) 1 0 (by norm_num) (by norm_num) m, ?_⟩
  have hsum0 : ∑ j : Fin (m + 1), flgrWeight (m + 1) j * p.eval (flgrNode (m + 1) j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      dsimp only [p]
      rw [sq, ← mul_assoc, ← jacobiPoly_zero_zero_sub_prev m, Polynomial.eval_mul,
        (eval_jacobiPoly_sub_prev_eq_zero_iff m _).mpr ⟨j, rfl⟩, zero_mul, mul_zero]
  have hint_neg : ∫ x in (-1 : ℝ)..1, p.eval x = -Polynomial.jacobiNormSq 1 0 m := by
    rw [Polynomial.jacobiNormSq_def, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      simp only [p, Polynomial.jacobiWeight_def, Real.rpow_one, Real.rpow_zero, mul_one,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_pow]; ring
  rw [hsum0, hint_neg]
  exact neg_ne_zero.mpr (Polynomial.jacobiNormSq_ne_zero (by norm_num) (by norm_num) m)

/-- Degree-`(2m + 1)` sharpness of `(m + 1)`-point standard Legendre–Gauss–Radau quadrature for
every `m : ℕ`: the degree-`(2m + 1)` polynomial `(X + 1) * P_m^{(0, 1)}(X)^2` vanishes at every
LGR node while its integral on `[-1, 1]` is strictly positive (`jacobiNormSq 0 1 m > 0`). -/
theorem integral_ne_sum_lgrWeight_sharp (m : ℕ) :
    let p : ℝ[X] := (Polynomial.X + 1) * Polynomial.jacobiPoly ℝ 0 1 m ^ 2
    p.natDegree = 2 * m + 1 ∧
      ∫ x in (-1 : ℝ)..1, p.eval x ≠
        ∑ j : Fin (m + 1), lgrWeight (m + 1) j * p.eval (lgrNode (m + 1) j) := by
  intro p
  have hp_eq : p = (Polynomial.X + Polynomial.C (1 : ℝ)) * Polynomial.jacobiPoly ℝ 0 1 m ^ 2 := by
    simp [p]
  refine ⟨hp_eq ▸ natDegree_X_add_C_mul_jacobiPoly_sq 1 0 1 (by norm_num) (by norm_num) m, ?_⟩
  have hsum0 : ∑ j : Fin (m + 1), lgrWeight (m + 1) j * p.eval (lgrNode (m + 1) j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      dsimp only [p]
      rw [sq, ← mul_assoc, ← jacobiPoly_zero_zero_add_prev m, Polynomial.eval_mul,
        (eval_jacobiPoly_add_prev_eq_zero_iff m _).mpr ⟨j, rfl⟩, zero_mul, mul_zero]
  have hint_pos : ∫ x in (-1 : ℝ)..1, p.eval x = Polynomial.jacobiNormSq 0 1 m := by
    rw [Polynomial.jacobiNormSq_def]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      simp only [p, Polynomial.jacobiWeight_def, Real.rpow_one, Real.rpow_zero, one_mul,
        Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_pow]; ring
  rw [hsum0, hint_pos]
  exact Polynomial.jacobiNormSq_ne_zero (by norm_num) (by norm_num) m

/-- Concrete `M = 1` degree-`1` sharpness witness: `p = X` is not integrated exactly by `1`-point
fLGR quadrature (`0 ≠ 2`). -/
theorem integral_ne_sum_flgrWeight_one_X :
    ∫ x in (-1 : ℝ)..1, (Polynomial.X : ℝ[X]).eval x ≠
      ∑ j : Fin 1, flgrWeight 1 j * (Polynomial.X : ℝ[X]).eval (flgrNode 1 j) := by
  rw [Fin.sum_univ_one, flgrWeight_one_zero, flgrNode_one_zero]
  have hint : ∫ x in (-1 : ℝ)..1, (Polynomial.X : ℝ[X]).eval x = 0 := by
    simp only [Polynomial.eval_X]; rw [integral_id]; norm_num
  rw [hint, Polynomial.eval_X]; norm_num

/-- Concrete `M = 2` degree-`3` sharpness witness: `p = (X - 1) * (3 * X + 1) ^ 2` vanishes at both
`2`-point fLGR nodes `-1/3` and `1` while `∫_{-1}^1 p(x) dx = -4 ≠ 0`. -/
theorem integral_ne_sum_flgrWeight_two_cubic :
    let p : ℝ[X] := (Polynomial.X - 1) * (3 * Polynomial.X + 1) ^ 2
    ∫ x in (-1 : ℝ)..1, p.eval x = -4 ∧
      ∑ j : Fin 2, flgrWeight 2 j * p.eval (flgrNode 2 j) = 0 := by
  intro p
  have hsum : ∑ j : Fin 2, flgrWeight 2 j * p.eval (flgrNode 2 j) = 0 := by
    rw [Fin.sum_univ_two, flgrNode_two.1, flgrNode_two.2]
    dsimp only [p]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    norm_num
  refine ⟨?_, hsum⟩
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ 9 / 4 * t ^ 4 - t ^ 3 - 5 / 2 * t ^ 2 - t) (p.eval x) x :=
    fun x _ ↦ by
      dsimp only [p]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
      exact (((((hasDerivAt_pow 4 x).const_mul (9 / 4 : ℝ)).sub (hasDerivAt_pow 3 x)).sub
        ((hasDerivAt_pow 2 x).const_mul (5 / 2 : ℝ))).sub (hasDerivAt_id x)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (p.continuous.intervalIntegrable (-1) 1)]
  norm_num

end Quadrature
