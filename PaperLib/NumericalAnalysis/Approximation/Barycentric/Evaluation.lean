module

public import PaperLib.LinearAlgebra.Matrix.CauchyMatrix.Basic
public import PaperLib.NumericalAnalysis.Approximation.Barycentric.Loewner
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Barycentric Evaluation, Affine Symmetries, Regularity, and Loewner Minimizers

This module extends
`PaperLib.NumericalAnalysis.Approximation.Barycentric.{Basic,Calculus,Loewner}` and
`PaperLib.LinearAlgebra.Matrix.CauchyMatrix.Basic` in `namespace PaperLib.NumericalAnalysis`
without redefining any canonical barycentric or Cauchy carriers:

1. **Node-guarded partial-fraction evaluation (`barycentricReval`)**: evaluates to `f j` at support
   nodes `z j` (`j ∈ s`) and `barycentricQuot s z w f x` elsewhere, coinciding everywhere with
   `barycentricPolyQuot s z w f` when `Set.InjOn z s` and `∀ j ∈ s, w j ≠ 0`.
2. **Degree, leading-coefficient, affine, and two-point opposite-weight identities**: strict degree
   and `natDegree ≤ #s - 1` bounds, `#s - 1` coefficient formulas, translation/scaling/affine
   invariance for `barycentricDen`, `barycentricNum`, `barycentricDenPoly`, `barycentricNumPoly`,
   and `barycentricPolyQuot`, and the exact two-point opposite-weight pole-free affine interpolant.
3. **General off-zero regularity and cobounded limit**: continuity, differentiability, and
   analyticity of `barycentricPolyQuot s z w f` at any `x` with `(barycentricDenPoly s z w).eval x ≠
   0`, plus the cobounded limit `(∑ j ∈ s, w j * f j) / ∑ j ∈ s, w j` when `∑ j ∈ s, w j ≠ 0`.
4. **Cauchy--Loewner splittings, singular-vector minimizer API, and rational recovery**: expresses
   `barycentricLoewnerMatrix` via `PaperLib.Matrix.cauchy`, establishes unit-sphere singular-value
   attainment (`minBarycentricLoewnerResidual`, `barycentricLoewnerMinimizer`, Hermitian normal
   equations) using `PaperLib.NumericalAnalysis.rightSingularVector`, proves exact Loewner
   kernel recovery for rational data `P / Q` (`natDegree < N`) via
   `barycentric_eq_of_natDegree_lt`, and verifies concrete pole, pole-free, and Loewner
   recovery/positive-residual witnesses.

## Main declarations

* `PaperLib.NumericalAnalysis.barycentricReval`,
  `PaperLib.NumericalAnalysis.barycentricReval_of_notMem`,
  `PaperLib.NumericalAnalysis.barycentricReval_of_forall_ne`,
  `PaperLib.NumericalAnalysis.barycentricReval_node`,
  `PaperLib.NumericalAnalysis.barycentricPolyQuot_eq_barycentricReval`
* `PaperLib.NumericalAnalysis.barycentricDenPoly_degree_lt`,
  `PaperLib.NumericalAnalysis.barycentricNumPoly_degree_lt`,
  `PaperLib.NumericalAnalysis.barycentricDenPoly_natDegree_le`,
  `PaperLib.NumericalAnalysis.barycentricNumPoly_natDegree_le`,
  `PaperLib.NumericalAnalysis.barycentricDenPoly_coeff_card_sub_one`,
  `PaperLib.NumericalAnalysis.barycentricNumPoly_coeff_card_sub_one`
* `PaperLib.NumericalAnalysis.barycentricDen_affine`,
  `PaperLib.NumericalAnalysis.barycentricNum_affine`,
  `PaperLib.NumericalAnalysis.barycentricDenPoly_eval_affine`,
  `PaperLib.NumericalAnalysis.barycentricNumPoly_eval_affine`,
  `PaperLib.NumericalAnalysis.barycentricPolyQuot_affine`,
  `PaperLib.NumericalAnalysis.barycentricPolyQuot_fin_two_one_neg_one`,
  `PaperLib.NumericalAnalysis.barycentricPolyQuot_fin_two_unit_interval`
* `PaperLib.NumericalAnalysis.continuousAt_barycentricPolyQuot`,
  `PaperLib.NumericalAnalysis.differentiableAt_barycentricPolyQuot`,
  `PaperLib.NumericalAnalysis.analyticAt_barycentricPolyQuot`,
  `PaperLib.NumericalAnalysis.tendsto_barycentricPolyQuot_cobounded`
* `PaperLib.NumericalAnalysis.barycentricLoewnerMatrix_eq_diagonal_mul_sub`,
  `PaperLib.NumericalAnalysis.diagonal_mul_barycentricLoewnerMatrix_sub`,
  `PaperLib.NumericalAnalysis.norm_toLp_barycentricLoewnerMatrix_mulVec_sq`,
  `PaperLib.NumericalAnalysis.minBarycentricLoewnerResidual`,
  `PaperLib.NumericalAnalysis.barycentricLoewnerMinimizer`,
  `PaperLib.NumericalAnalysis.conjTranspose_mul_barycentricLoewnerMatrix_mulVec_eq_iff`,
  `PaperLib.NumericalAnalysis.barycentricLoewnerMatrix_mulVec_polyWeights_zero`,
  `PaperLib.NumericalAnalysis.barycentric_loewner_rational_recovery`

## References

* Toby Driscoll, Yuji Nakatsukasa, Lloyd N. Trefethen, *AAA Rational Approximation on a
  Continuum*, arXiv:2305.03677 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Matrix Polynomial
open scoped Finset Matrix Topology

namespace PaperLib.NumericalAnalysis

/-! ### 1. Node-Guarded Barycentric Evaluation (`barycentricReval`) -/

section Reval

variable {ι 𝕜 : Type*} [Field 𝕜]

/-- Node-guarded barycentric evaluation: returns `f j` at support nodes `x = z j` (`j ∈ s`) and
the partial-fraction quotient `barycentricQuot s z w f x` off `z '' s`. -/
noncomputable def barycentricReval (s : Finset ι) (z w f : ι → 𝕜) (x : 𝕜) : 𝕜 :=
  @dite 𝕜 (∃ j ∈ s, x = z j) (Classical.propDecidable _)
    (fun h ↦ f h.choose)
    (fun _ ↦ barycentricQuot s z w f x)

/-- Definitional expansion of `PaperLib.NumericalAnalysis.barycentricReval`. -/
theorem barycentricReval_def (s : Finset ι) (z w f : ι → 𝕜) (x : 𝕜) :
    barycentricReval s z w f x =
      @dite 𝕜 (∃ j ∈ s, x = z j) (Classical.propDecidable _)
        (fun h ↦ f h.choose)
        (fun _ ↦ barycentricQuot s z w f x) := by rfl

/-- Off `z '' s`, `barycentricReval s z w f x` equals `barycentricQuot s z w f x`. -/
@[simp, grind =]
theorem barycentricReval_of_notMem {s : Finset ι} {z : ι → 𝕜} (w f : ι → 𝕜) {x : 𝕜}
    (hx : x ∉ z '' ↑s) : barycentricReval s z w f x = barycentricQuot s z w f x := by
  rw [barycentricReval_def]
  split_ifs with h
  · rcases h with ⟨j, hj, rfl⟩
    exact absurd ⟨j, hj, rfl⟩ hx
  · rfl

/-- Off `z '' s` (quantified over `j ∈ s`), `barycentricReval` agrees with `barycentricQuot`. -/
theorem barycentricReval_of_forall_ne {s : Finset ι} {z : ι → 𝕜} (w f : ι → 𝕜) {x : 𝕜}
    (hx : ∀ j ∈ s, x ≠ z j) : barycentricReval s z w f x = barycentricQuot s z w f x :=
  barycentricReval_of_notMem w f fun ⟨j, hj, heq⟩ ↦ hx j hj heq.symm

/-- When `Set.InjOn z s` and `j ∈ s`, `barycentricReval s z w f (z j) = f j`. -/
@[simp]
theorem barycentricReval_node {s : Finset ι} {z : ι → 𝕜} (hz : Set.InjOn z s) (w f : ι → 𝕜)
    {j : ι} (hj : j ∈ s) : barycentricReval s z w f (z j) = f j := by
  rw [barycentricReval_def]
  split_ifs with h
  · exact congrArg f (hz h.choose_spec.1 hj h.choose_spec.2.symm)
  · exact absurd ⟨j, hj, rfl⟩ h

/-- When `Set.InjOn z s` and every weight on `s` is nonzero, `barycentricPolyQuot` coincides
with `barycentricReval` everywhere on `𝕜`. -/
theorem barycentricPolyQuot_eq_barycentricReval [DecidableEq ι] {s : Finset ι} {z w : ι → 𝕜}
    (hz : Set.InjOn z s) (hw : ∀ j ∈ s, w j ≠ 0) (f : ι → 𝕜) (x : 𝕜) :
    barycentricPolyQuot s z w f x = barycentricReval s z w f x := by
  by_cases hx : x ∈ z '' ↑s
  · rcases hx with ⟨j, hj, rfl⟩
    rw [barycentricPolyQuot_eval_node hz f hj (hw j hj), barycentricReval_node hz w f hj]
  · rw [barycentricPolyQuot_eq_barycentricQuot w f hx, barycentricReval_of_notMem w f hx]

/-- Function-level equality `barycentricPolyQuot s z w f = barycentricReval s z w f` under
`Set.InjOn z s` and `∀ j ∈ s, w j ≠ 0`. -/
theorem barycentricPolyQuot_eq_barycentricReval_fun [DecidableEq ι] {s : Finset ι} {z w : ι → 𝕜}
    (hz : Set.InjOn z s) (hw : ∀ j ∈ s, w j ≠ 0) (f : ι → 𝕜) :
    barycentricPolyQuot s z w f = barycentricReval s z w f :=
  funext (barycentricPolyQuot_eq_barycentricReval hz hw f)

end Reval

/-! ### 2. Polynomial Degrees, Leading Coefficients, and Affine Symmetries -/

section DegreeAndSymmetries

variable {ι 𝕜 : Type*} [Field 𝕜]

private lemma prod_erase_degree_le [DecidableEq ι] (s : Finset ι) (z : ι → 𝕜) (j : ι) :
    (∏ k ∈ s.erase j, (Polynomial.X - Polynomial.C (z k))).degree ≤
      ((s.erase j).card : WithBot ℕ) :=
  le_of_eq (Lagrange.degree_nodal (s := s.erase j) (v := z))

private lemma prod_erase_coeff_card [DecidableEq ι] (s : Finset ι) (z : ι → 𝕜) (j : ι) :
    (∏ k ∈ s.erase j, (Polynomial.X - Polynomial.C (z k))).coeff (s.erase j).card = 1 := by
  have hm : (Lagrange.nodal (s.erase j) z).Monic := Lagrange.nodal_monic
  have hd : (Lagrange.nodal (s.erase j) z).natDegree = (s.erase j).card := Lagrange.natDegree_nodal
  have hlc : (Lagrange.nodal (s.erase j) z).coeff (Lagrange.nodal (s.erase j) z).natDegree = 1 :=
    hm.leadingCoeff
  rwa [hd] at hlc

/-- Strict `WithBot ℕ` degree bound `(barycentricDenPoly s z w).degree < #s`. -/
theorem barycentricDenPoly_degree_lt [DecidableEq ι] (s : Finset ι) (z w : ι → 𝕜) :
    (barycentricDenPoly s z w).degree < #s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [barycentricDenPoly_def]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le s _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe #s)).mpr fun j hj ↦ ?_
    calc
      (Polynomial.C (w j) * ∏ k ∈ s.erase j, (Polynomial.X - Polynomial.C (z k))).degree
        ≤ (Polynomial.C (w j)).degree +
            (∏ k ∈ s.erase j, (Polynomial.X - Polynomial.C (z k))).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + ((s.erase j).card : WithBot ℕ) :=
          add_le_add Polynomial.degree_C_le (prod_erase_degree_le s z j)
      _ = ((#s - 1 : ℕ) : WithBot ℕ) := by rw [zero_add, Finset.card_erase_of_mem hj]
      _ < #s := by exact_mod_cast Nat.sub_one_lt hs.card_pos.ne'

/-- Strict `WithBot ℕ` degree bound `(barycentricNumPoly s z w f).degree < #s`. -/
theorem barycentricNumPoly_degree_lt [DecidableEq ι] (s : Finset ι) (z w f : ι → 𝕜) :
    (barycentricNumPoly s z w f).degree < #s := by
  rw [barycentricNumPoly_eq_barycentricDenPoly_mul]
  exact barycentricDenPoly_degree_lt s z (fun j ↦ w j * f j)

/-- Natural degree bound `(barycentricDenPoly s z w).natDegree ≤ #s - 1` (valid for empty `s`). -/
theorem barycentricDenPoly_natDegree_le [DecidableEq ι] (s : Finset ι) (z w : ι → 𝕜) :
    (barycentricDenPoly s z w).natDegree ≤ #s - 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · exact Nat.le_sub_one_of_lt (barycentricDenPoly_natDegree_lt hs z w)

/-- Natural degree bound `(barycentricNumPoly s z w f).natDegree ≤ #s - 1` (valid for empty `s`). -/
theorem barycentricNumPoly_natDegree_le [DecidableEq ι] (s : Finset ι) (z w f : ι → 𝕜) :
    (barycentricNumPoly s z w f).natDegree ≤ #s - 1 := by
  rw [barycentricNumPoly_eq_barycentricDenPoly_mul]
  exact barycentricDenPoly_natDegree_le s z (fun j ↦ w j * f j)

/-- Coefficient of `X ^ (#s - 1)` in `barycentricDenPoly s z w` equals `∑ j ∈ s, w j`. -/
theorem barycentricDenPoly_coeff_card_sub_one [DecidableEq ι] (s : Finset ι) (z w : ι → 𝕜) :
    (barycentricDenPoly s z w).coeff (#s - 1) = ∑ j ∈ s, w j := by
  rw [barycentricDenPoly_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Polynomial.coeff_C_mul, ← Finset.card_erase_of_mem hj, prod_erase_coeff_card s z j, mul_one]

/-- Coefficient of `X ^ (#s - 1)` in `barycentricNumPoly s z w f` equals `∑ j ∈ s, w j * f j`. -/
theorem barycentricNumPoly_coeff_card_sub_one [DecidableEq ι] (s : Finset ι) (z w f : ι → 𝕜) :
    (barycentricNumPoly s z w f).coeff (#s - 1) = ∑ j ∈ s, w j * f j := by
  rw [barycentricNumPoly_eq_barycentricDenPoly_mul]
  exact barycentricDenPoly_coeff_card_sub_one s z (fun j ↦ w j * f j)

/-- Translation invariance of `barycentricDen`. -/
@[simp]
theorem barycentricDen_add_const (s : Finset ι) (z w : ι → 𝕜) (c x : 𝕜) :
    barycentricDen s (fun j ↦ z j + c) w (x + c) = barycentricDen s z w x := by
  simp [barycentricDen_def, add_sub_add_right_eq_sub]

/-- Translation invariance of `barycentricNum`. -/
@[simp]
theorem barycentricNum_add_const (s : Finset ι) (z w f : ι → 𝕜) (c x : 𝕜) :
    barycentricNum s (fun j ↦ z j + c) w f (x + c) = barycentricNum s z w f x := by
  simp [barycentricNum_def, add_sub_add_right_eq_sub]

/-- Multiplicative scaling of `barycentricDen`: scaling `z` and `x` by `a` scales by `a⁻¹`. -/
@[simp]
theorem barycentricDen_mul_left (s : Finset ι) (a : 𝕜) (z w : ι → 𝕜) (x : 𝕜) :
    barycentricDen s (fun j ↦ a * z j) w (a * x) = a⁻¹ * barycentricDen s z w x := by
  simp only [barycentricDen_def, ← mul_sub, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [div_mul_eq_div_div_swap, inv_mul_eq_div]

/-- Multiplicative scaling of `barycentricNum`: scaling `z` and `x` by `a` scales by `a⁻¹`. -/
@[simp]
theorem barycentricNum_mul_left (s : Finset ι) (a : 𝕜) (z w f : ι → 𝕜) (x : 𝕜) :
    barycentricNum s (fun j ↦ a * z j) w f (a * x) = a⁻¹ * barycentricNum s z w f x := by
  rw [barycentricNum_eq_barycentricDen_mul, barycentricNum_eq_barycentricDen_mul]
  exact barycentricDen_mul_left s a z (fun j ↦ w j * f j) x

/-- Affine transformation of `barycentricDen`. -/
theorem barycentricDen_affine (s : Finset ι) (a b : 𝕜) (z w : ι → 𝕜) (x : 𝕜) :
    barycentricDen s (fun j ↦ a * z j + b) w (a * x + b) = a⁻¹ * barycentricDen s z w x := by
  rw [barycentricDen_add_const, barycentricDen_mul_left]

/-- Affine transformation of `barycentricNum`. -/
theorem barycentricNum_affine (s : Finset ι) (a b : 𝕜) (z w f : ι → 𝕜) (x : 𝕜) :
    barycentricNum s (fun j ↦ a * z j + b) w f (a * x + b) = a⁻¹ * barycentricNum s z w f x := by
  rw [barycentricNum_add_const, barycentricNum_mul_left]

/-- Under an affine change of variables `x ↦ a * x + b`, `(barycentricDenPoly s z w).eval`
scales by `a ^ (#s - 1)`. -/
theorem barycentricDenPoly_eval_affine [DecidableEq ι] (s : Finset ι) (a b : 𝕜) (z w : ι → 𝕜)
    (x : 𝕜) :
    (barycentricDenPoly s (fun j ↦ a * z j + b) w).eval (a * x + b) =
      a ^ (#s - 1) * (barycentricDenPoly s z w).eval x := by
  rw [barycentricDenPoly_def, barycentricDenPoly_def, Polynomial.eval_finsetSum,
    Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X]
  have hcard : (s.erase j).card = #s - 1 := Finset.card_erase_of_mem hj
  have hprod : (∏ k ∈ s.erase j, (a * x + b - (a * z k + b))) =
      a ^ (#s - 1) * ∏ k ∈ s.erase j, (x - z k) := by
    have hterm : ∀ k, a * x + b - (a * z k + b) = a * (x - z k) := fun k ↦ by ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  rw [hprod, mul_left_comm]

/-- Under an affine change of variables `x ↦ a * x + b`, `(barycentricNumPoly s z w f).eval`
scales by `a ^ (#s - 1)`. -/
theorem barycentricNumPoly_eval_affine [DecidableEq ι] (s : Finset ι) (a b : 𝕜) (z w f : ι → 𝕜)
    (x : 𝕜) :
    (barycentricNumPoly s (fun j ↦ a * z j + b) w f).eval (a * x + b) =
      a ^ (#s - 1) * (barycentricNumPoly s z w f).eval x := by
  rw [barycentricNumPoly_eq_barycentricDenPoly_mul, barycentricNumPoly_eq_barycentricDenPoly_mul]
  exact barycentricDenPoly_eval_affine s a b z (fun j ↦ w j * f j) x

/-- Affine invariance of `barycentricPolyQuot` for `a ≠ 0`. -/
theorem barycentricPolyQuot_affine [DecidableEq ι] (s : Finset ι) {a : 𝕜} (ha : a ≠ 0) (b : 𝕜)
    (z w f : ι → 𝕜) (x : 𝕜) :
    barycentricPolyQuot s (fun j ↦ a * z j + b) w f (a * x + b) =
      barycentricPolyQuot s z w f x := by
  rw [barycentricPolyQuot_def, barycentricNumPoly_eval_affine, barycentricDenPoly_eval_affine,
    mul_div_mul_left _ _ (pow_ne_zero _ ha), ← barycentricPolyQuot_def]

/-- Translation invariance of `barycentricPolyQuot`. -/
@[simp]
theorem barycentricPolyQuot_add_const [DecidableEq ι] (s : Finset ι) (c : 𝕜) (z w f : ι → 𝕜)
    (x : 𝕜) :
    barycentricPolyQuot s (fun j ↦ z j + c) w f (x + c) = barycentricPolyQuot s z w f x := by
  simpa using barycentricPolyQuot_affine s one_ne_zero c z w f x

/-- Scaling invariance of `barycentricPolyQuot` for `a ≠ 0`. -/
theorem barycentricPolyQuot_mul_left [DecidableEq ι] (s : Finset ι) {a : 𝕜} (ha : a ≠ 0)
    (z w f : ι → 𝕜) (x : 𝕜) :
    barycentricPolyQuot s (fun j ↦ a * z j) w f (a * x) = barycentricPolyQuot s z w f x := by
  simpa using barycentricPolyQuot_affine s ha 0 z w f x

/-- For two nodes `![a, b]` with opposite weights `![1, -1]`, `barycentricDenPoly` equals
the constant polynomial `C (a - b)`. -/
@[simp, grind =]
theorem barycentricDenPoly_fin_two_one_neg_one (a b : 𝕜) :
    barycentricDenPoly Finset.univ ![a, b] ![1, -1] = Polynomial.C (a - b) := by
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [barycentricDenPoly_def, Fin.sum_univ_two, he0, he1]
  simp only [Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_neg,
    one_mul, neg_mul]
  rw [map_sub]; ring

/-- For two nodes `![a, b]` with opposite weights `![1, -1]`, `barycentricNumPoly` equals
`C (f 0) * (X - C b) - C (f 1) * (X - C a)`. -/
theorem barycentricNumPoly_fin_two_one_neg_one (a b : 𝕜) (f : Fin 2 → 𝕜) :
    barycentricNumPoly Finset.univ ![a, b] ![1, -1] f =
      Polynomial.C (f 0) * (Polynomial.X - Polynomial.C b) -
        Polynomial.C (f 1) * (Polynomial.X - Polynomial.C a) := by
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [barycentricNumPoly_def, Fin.sum_univ_two, he0, he1]
  simp only [Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, map_neg,
    neg_mul, sub_eq_add_neg]

/-- For distinct nodes `a ≠ b` and opposite weights `![1, -1]`, `barycentricDenPoly` evaluates to
`a - b ≠ 0` everywhere on `𝕜`. -/
theorem barycentricDenPoly_eval_fin_two_one_neg_one_ne_zero {a b : 𝕜} (hab : a ≠ b) (x : 𝕜) :
    (barycentricDenPoly Finset.univ ![a, b] ![1, -1]).eval x ≠ 0 := by
  rw [barycentricDenPoly_fin_two_one_neg_one, Polynomial.eval_C]
  exact sub_ne_zero_of_ne hab

/-- Exact two-point opposite-weight affine interpolant: for `a ≠ b`,
`barycentricPolyQuot Finset.univ ![a, b] ![1, -1] f x = (f 1 * (x - a) - f 0 * (x - b)) /
(b - a)`. -/
theorem barycentricPolyQuot_fin_two_one_neg_one {a b : 𝕜} (hab : a ≠ b) (f : Fin 2 → 𝕜) (x : 𝕜) :
    barycentricPolyQuot Finset.univ ![a, b] ![1, -1] f x =
      (f 1 * (x - a) - f 0 * (x - b)) / (b - a) := by
  have hba : b - a ≠ 0 := sub_ne_zero_of_ne hab.symm
  have hab' : a - b ≠ 0 := sub_ne_zero_of_ne hab
  rw [barycentricPolyQuot_def, barycentricNumPoly_fin_two_one_neg_one,
    barycentricDenPoly_fin_two_one_neg_one]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [div_eq_div_iff hab' hba]; ring

/-- Two-point opposite-weight affine interpolant on `![-1, 1]` over any field with
`NeZero (2 : 𝕜)`. -/
theorem barycentricPolyQuot_fin_two_unit_interval [NeZero (2 : 𝕜)] (f : Fin 2 → 𝕜) (x : 𝕜) :
    barycentricPolyQuot Finset.univ ![-1, 1] ![1, -1] f x =
      (f 1 * (x + 1) - f 0 * (x - 1)) / 2 := by
  have h2 : (2 : 𝕜) ≠ 0 := NeZero.ne (2 : 𝕜)
  have hne : (-1 : 𝕜) ≠ 1 := fun h ↦ h2 (by linear_combination -h)
  rw [barycentricPolyQuot_fin_two_one_neg_one hne f x]; ring_nf

end DegreeAndSymmetries

/-! ### 3. General Off-Zero Regularity and Cobounded Limit at Infinity -/

section RegularityAndCobounded

variable {ι 𝕜 : Type*}

/-- Over a `[NormedField 𝕜]`, `barycentricPolyQuot s z w f` is continuous at every `x` where
`(barycentricDenPoly s z w).eval x ≠ 0`. -/
theorem continuousAt_barycentricPolyQuot [DecidableEq ι] [NormedField 𝕜] {s : Finset ι}
    {z w : ι → 𝕜} (f : ι → 𝕜) {x : 𝕜} (hx : (barycentricDenPoly s z w).eval x ≠ 0) :
    ContinuousAt (barycentricPolyQuot s z w f) x := by
  have heq : barycentricPolyQuot s z w f =
      (fun y ↦ (barycentricNumPoly s z w f).eval y) /
        (fun y ↦ (barycentricDenPoly s z w).eval y) := funext (barycentricPolyQuot_def s z w f)
  rw [heq]
  exact (barycentricNumPoly s z w f).continuous.continuousAt.div
    (barycentricDenPoly s z w).continuous.continuousAt hx

/-- Over a `[NormedField 𝕜]`, `barycentricPolyQuot s z w f` is continuous at every active support
node `z j` (`j ∈ s`, `w j ≠ 0`) under `Set.InjOn z s`. -/
theorem continuousAt_barycentricPolyQuot_node [DecidableEq ι] [NormedField 𝕜] {s : Finset ι}
    {z w : ι → 𝕜} (f : ι → 𝕜) (hz : Set.InjOn z s) {j : ι} (hj : j ∈ s) (hw : w j ≠ 0) :
    ContinuousAt (barycentricPolyQuot s z w f) (z j) := by
  refine continuousAt_barycentricPolyQuot f ?_
  rw [barycentricDenPoly_eval_node z w hj]
  refine mul_ne_zero hw (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_)
  rcases Finset.mem_erase.mp hk with ⟨hkj, hks⟩
  exact sub_ne_zero.mpr fun h ↦ hkj (hz hks hj h.symm)

private lemma tendsto_mul_barycentricDen_cobounded [NormedField 𝕜] (s : Finset ι) (z w : ι → 𝕜) :
    Tendsto (fun x ↦ x * barycentricDen s z w x) (cobounded 𝕜) (𝓝 (∑ j ∈ s, w j)) := by
  have hterm : ∀ j ∈ s, Tendsto (fun x : 𝕜 ↦ w j * (1 - z j * x⁻¹)⁻¹) (cobounded 𝕜) (𝓝 (w j)) :=
    fun j _ ↦ by
      have hinv : Tendsto (fun x : 𝕜 ↦ 1 - z j * x⁻¹) (cobounded 𝕜) (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_inv₀_cobounded.const_mul (z j))
      simpa using tendsto_const_nhds.mul (hinv.inv₀ one_ne_zero)
  refine (tendsto_finsetSum s hterm).congr' ?_
  filter_upwards [isBounded_singleton (x := (0 : 𝕜))] with x hx
  have hx0 : x ≠ 0 := hx
  rw [barycentricDen_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hxj : x - z j = x * (1 - z j * x⁻¹) := by
    rw [mul_sub, mul_one, mul_left_comm, mul_inv_cancel₀ hx0, mul_one]
  rw [hxj, div_mul_eq_div_div_swap, mul_div_cancel₀ _ hx0, div_eq_mul_inv]

/-- Over a `[NormedField 𝕜]`, when `∑ j ∈ s, w j ≠ 0`, `barycentricPolyQuot s z w f` converges
along `Bornology.cobounded 𝕜` to `(∑ j ∈ s, w j * f j) / ∑ j ∈ s, w j`. -/
theorem tendsto_barycentricPolyQuot_cobounded [DecidableEq ι] [NormedField 𝕜] {s : Finset ι}
    {z w : ι → 𝕜} (f : ι → 𝕜) (hw : ∑ j ∈ s, w j ≠ 0) :
    Tendsto (barycentricPolyQuot s z w f) (cobounded 𝕜)
      (𝓝 ((∑ j ∈ s, w j * f j) / ∑ j ∈ s, w j)) := by
  have hnum := tendsto_mul_barycentricDen_cobounded s z (fun j ↦ w j * f j)
  have hden := tendsto_mul_barycentricDen_cobounded s z w
  have hquot : Tendsto (fun x ↦ (x * barycentricDen s z (fun j ↦ w j * f j) x) /
      (x * barycentricDen s z w x)) (cobounded 𝕜)
      (𝓝 ((∑ j ∈ s, w j * f j) / ∑ j ∈ s, w j)) := hnum.div hden hw
  refine hquot.congr' ?_
  have hbdd : IsBounded (insert (0 : 𝕜) (z '' ↑s)) :=
    ((s.finite_toSet.image z).insert 0).isBounded
  filter_upwards [hbdd] with x hx
  have hx0 : x ≠ 0 := fun h ↦ hx (Set.mem_insert_iff.mpr (Or.inl h))
  have hxs : x ∉ z '' ↑s := fun h ↦ hx (Set.mem_insert_of_mem 0 h)
  change (x * barycentricDen s z (fun j ↦ w j * f j) x) / (x * barycentricDen s z w x) =
    barycentricPolyQuot s z w f x
  rw [← barycentricNum_eq_barycentricDen_mul, mul_div_mul_left _ _ hx0, ← barycentricQuot_def,
    ← barycentricPolyQuot_eq_barycentricQuot w f hxs]

/-- Over a `[NontriviallyNormedField 𝕜]`, `barycentricPolyQuot s z w f` is `𝕜`-analytic at every
`x` where `(barycentricDenPoly s z w).eval x ≠ 0`. -/
theorem analyticAt_barycentricPolyQuot [DecidableEq ι] [NontriviallyNormedField 𝕜] {s : Finset ι}
    {z w : ι → 𝕜} (f : ι → 𝕜) {x : 𝕜} (hx : (barycentricDenPoly s z w).eval x ≠ 0) :
    AnalyticAt 𝕜 (barycentricPolyQuot s z w f) x := by
  have heq : barycentricPolyQuot s z w f =
      (fun y ↦ Polynomial.aeval y (barycentricNumPoly s z w f)) /
        (fun y ↦ Polynomial.aeval y (barycentricDenPoly s z w)) := by
    ext y
    simp [barycentricPolyQuot_def, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [heq]
  exact (analyticAt_id.aeval_polynomial (barycentricNumPoly s z w f)).div
    (analyticAt_id.aeval_polynomial (barycentricDenPoly s z w))
    (by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hx)

/-- Over a `[NontriviallyNormedField 𝕜]`, `barycentricPolyQuot s z w f` is `𝕜`-differentiable at
every `x` where `(barycentricDenPoly s z w).eval x ≠ 0`. -/
theorem differentiableAt_barycentricPolyQuot [DecidableEq ι] [NontriviallyNormedField 𝕜]
    {s : Finset ι} {z w : ι → 𝕜} (f : ι → 𝕜) {x : 𝕜}
    (hx : (barycentricDenPoly s z w).eval x ≠ 0) :
    DifferentiableAt 𝕜 (barycentricPolyQuot s z w f) x :=
  (analyticAt_barycentricPolyQuot f hx).differentiableAt

/-- Over a `[NontriviallyNormedField 𝕜]`, `barycentricPolyQuot s z w f` is `𝕜`-differentiable at
every active support node `z j` (`j ∈ s`, `w j ≠ 0`) under `Set.InjOn z s`. -/
theorem differentiableAt_barycentricPolyQuot_node [DecidableEq ι] [NontriviallyNormedField 𝕜]
    {s : Finset ι} {z w : ι → 𝕜} (f : ι → 𝕜) (hz : Set.InjOn z s) {j : ι} (hj : j ∈ s)
    (hw : w j ≠ 0) :
    DifferentiableAt 𝕜 (barycentricPolyQuot s z w f) (z j) :=
  (barycentricPolyQuot_analyticAt_node f hz hj hw).differentiableAt

end RegularityAndCobounded

/-! ### 4. Loewner--Cauchy Splittings, SVD Minimizers, and Exact Rational Recovery -/

section LoewnerAPI

/-- Diagonal splitting of `barycentricLoewnerMatrix` via `PaperLib.Matrix.cauchy Z (-z)`:
`barycentricLoewnerMatrix Z F z f = diagonal F * PaperLib.Matrix.cauchy Z (-z) -
PaperLib.Matrix.cauchy Z (-z) * diagonal f`. -/
theorem barycentricLoewnerMatrix_eq_diagonal_mul_sub {M N : ℕ} {𝕜 : Type*} [Field 𝕜]
    (Z F : Fin M → 𝕜) (z f : Fin N → 𝕜) :
    barycentricLoewnerMatrix Z F z f =
      Matrix.diagonal F * PaperLib.Matrix.cauchy Z (-z) -
        PaperLib.Matrix.cauchy Z (-z) * Matrix.diagonal f := by
  ext i j
  simp only [barycentricLoewnerMatrix_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    PaperLib.Matrix.cauchy_apply, Pi.neg_apply, ← sub_eq_add_neg, mul_ite, mul_zero,
    Finset.sum_ite_eq']
  ring

/-- Sylvester displacement equation satisfied by `barycentricLoewnerMatrix Z F z f` when
`∀ i j, Z i ≠ z j`. -/
theorem diagonal_mul_barycentricLoewnerMatrix_sub {M N : ℕ} {𝕜 : Type*} [Field 𝕜]
    {Z : Fin M → 𝕜} {z : Fin N → 𝕜} (hZz : ∀ i j, Z i ≠ z j) (F : Fin M → 𝕜) (f : Fin N → 𝕜) :
    Matrix.diagonal Z * barycentricLoewnerMatrix Z F z f -
        barycentricLoewnerMatrix Z F z f * Matrix.diagonal z =
      Matrix.of fun i j ↦ F i - f j := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, barycentricLoewnerMatrix_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Matrix.of_apply]
  have hne : Z i - z j ≠ 0 := sub_ne_zero_of_ne (hZz i j)
  calc
    Z i * ((F i - f j) / (Z i - z j)) - (F i - f j) / (Z i - z j) * z j
      = (Z i - z j) * ((F i - f j) / (Z i - z j)) := by ring
    _ = F i - f j := mul_div_cancel₀ _ hne

/-- Squared Euclidean `2`-norm of `barycentricLoewnerMatrix Z F z f *ᵥ w`. -/
theorem norm_toLp_barycentricLoewnerMatrix_mulVec_sq {M N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Z F : Fin M → 𝕜) (z f w : Fin N → 𝕜) :
    ‖WithLp.toLp 2 (barycentricLoewnerMatrix Z F z f *ᵥ w)‖ ^ 2 =
      ∑ i : Fin M,
        ‖F i * barycentricDen Finset.univ z w (Z i) -
          barycentricNum Finset.univ z w f (Z i)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WithLp.ofLp_toLp, barycentricLoewnerMatrix_mulVec_apply]

section Minimizer

variable {𝕜 : Type*} [RCLike 𝕜] {M n : ℕ}

/-- Minimum unit-sphere linearized Loewner residual `σ_n(barycentricLoewnerMatrix Z F z f)`. -/
noncomputable def minBarycentricLoewnerResidual (Z F : Fin M → 𝕜) (z f : Fin (n + 1) → 𝕜) : ℝ :=
  (barycentricLoewnerMatrix Z F z f).toEuclideanLin.singularValues n

/-- Unfolding lemma for `PaperLib.NumericalAnalysis.minBarycentricLoewnerResidual`. -/
theorem minBarycentricLoewnerResidual_def (Z F : Fin M → 𝕜) (z f : Fin (n + 1) → 𝕜) :
    minBarycentricLoewnerResidual Z F z f =
      (barycentricLoewnerMatrix Z F z f).toEuclideanLin.singularValues n := by rfl

/-- Canonical unit-sphere minimizer of the linearized Loewner residual: the final right singular
vector `rightSingularVector (barycentricLoewnerMatrix Z F z f) (Fin.last n)`. -/
noncomputable def barycentricLoewnerMinimizer (Z F : Fin M → 𝕜) (z f : Fin (n + 1) → 𝕜) :
    EuclideanSpace 𝕜 (Fin (n + 1)) :=
  rightSingularVector (barycentricLoewnerMatrix Z F z f) (Fin.last n)

/-- Unfolding lemma for `PaperLib.NumericalAnalysis.barycentricLoewnerMinimizer`. -/
theorem barycentricLoewnerMinimizer_def (Z F : Fin M → 𝕜) (z f : Fin (n + 1) → 𝕜) :
    barycentricLoewnerMinimizer Z F z f =
      rightSingularVector (barycentricLoewnerMatrix Z F z f) (Fin.last n) := by rfl

/-- `minBarycentricLoewnerResidual` is always nonnegative. -/
theorem minBarycentricLoewnerResidual_nonneg (Z F : Fin M → 𝕜) (z f : Fin (n + 1) → 𝕜) :
    0 ≤ minBarycentricLoewnerResidual Z F z f := by
  exact LinearMap.singularValues_nonneg _ n

/-- `barycentricLoewnerMinimizer` has unit Euclidean `2`-norm. -/
@[simp, grind =]
theorem norm_barycentricLoewnerMinimizer (Z F : Fin M → 𝕜) (z f : Fin (n + 1) → 𝕜) :
    ‖barycentricLoewnerMinimizer Z F z f‖ = 1 :=
  norm_rightSingularVector (barycentricLoewnerMatrix Z F z f) (Fin.last n)

/-- `barycentricLoewnerMinimizer` attains `minBarycentricLoewnerResidual` in `EuclideanSpace`. -/
@[simp, grind =]
theorem norm_toLp_barycentricLoewnerMatrix_mulVec_minimizer (Z F : Fin M → 𝕜)
    (z f : Fin (n + 1) → 𝕜) :
    ‖WithLp.toLp 2 (barycentricLoewnerMatrix Z F z f *ᵥ
        (barycentricLoewnerMinimizer Z F z f).ofLp)‖ =
      minBarycentricLoewnerResidual Z F z f := by
  change ‖(barycentricLoewnerMatrix Z F z f).toEuclideanLin
      (barycentricLoewnerMinimizer Z F z f)‖ = _
  exact norm_toEuclideanLin_rightSingularVector_last (barycentricLoewnerMatrix Z F z f)

/-- Every unit vector `w` in `EuclideanSpace 𝕜 (Fin (n + 1))` has Loewner residual at least
`minBarycentricLoewnerResidual`. -/
theorem minBarycentricLoewnerResidual_le_of_norm_eq_one (Z F : Fin M → 𝕜) (z f : Fin (n + 1) → 𝕜)
    {w : EuclideanSpace 𝕜 (Fin (n + 1))} (hw : ‖w‖ = 1) :
    minBarycentricLoewnerResidual Z F z f ≤
      ‖WithLp.toLp 2 (barycentricLoewnerMatrix Z F z f *ᵥ w.ofLp)‖ := by
  change (barycentricLoewnerMatrix Z F z f).toEuclideanLin.singularValues n ≤
      ‖(barycentricLoewnerMatrix Z F z f).toEuclideanLin w‖
  exact singularValues_last_le_norm_toEuclideanLin (barycentricLoewnerMatrix Z F z f) hw

/-- `barycentricLoewnerMinimizer` minimizes `‖A *ᵥ w‖₂` among all unit vectors. -/
theorem norm_barycentricLoewnerMinimizer_le_of_norm_eq_one (Z F : Fin M → 𝕜) (z f : Fin (n + 1) → 𝕜)
    {w : EuclideanSpace 𝕜 (Fin (n + 1))} (hw : ‖w‖ = 1) :
    ‖WithLp.toLp 2 (barycentricLoewnerMatrix Z F z f *ᵥ
        (barycentricLoewnerMinimizer Z F z f).ofLp)‖ ≤
      ‖WithLp.toLp 2 (barycentricLoewnerMatrix Z F z f *ᵥ w.ofLp)‖ := by
  rw [norm_toLp_barycentricLoewnerMatrix_mulVec_minimizer]
  exact minBarycentricLoewnerResidual_le_of_norm_eq_one Z F z f hw

/-- Homogeneous Rayleigh bound `σ_min * ‖w‖ ≤ ‖A *ᵥ w‖` for
`w : EuclideanSpace 𝕜 (Fin (n + 1))`. -/
theorem minBarycentricLoewnerResidual_mul_norm_le (Z F : Fin M → 𝕜) (z f : Fin (n + 1) → 𝕜)
    (w : EuclideanSpace 𝕜 (Fin (n + 1))) :
    minBarycentricLoewnerResidual Z F z f * ‖w‖ ≤
      ‖WithLp.toLp 2 (barycentricLoewnerMatrix Z F z f *ᵥ w.ofLp)‖ :=
  singularValues_last_mul_norm_le (barycentricLoewnerMatrix Z F z f) w

/-- Rayleigh quotient lower bound `σ_min ≤ ‖A *ᵥ w‖ / ‖w‖` for `w ≠ 0`. -/
theorem minBarycentricLoewnerResidual_le_div_norm (Z F : Fin M → 𝕜) (z f : Fin (n + 1) → 𝕜)
    {w : EuclideanSpace 𝕜 (Fin (n + 1))} (hw : w ≠ 0) :
    minBarycentricLoewnerResidual Z F z f ≤
      ‖WithLp.toLp 2 (barycentricLoewnerMatrix Z F z f *ᵥ w.ofLp)‖ / ‖w‖ :=
  (le_div_iff₀ (norm_pos_iff.mpr hw)).mpr (minBarycentricLoewnerResidual_mul_norm_le Z F z f w)

private lemma inner_conjTranspose_mul_mulVec {κ ι : Type*} [Fintype κ] [Fintype ι]
    (A : Matrix κ ι 𝕜) (u v : ι → 𝕜) :
    inner 𝕜 (WithLp.toLp 2 ((Aᴴ * A) *ᵥ u)) (WithLp.toLp 2 v) =
      inner 𝕜 (WithLp.toLp 2 (A *ᵥ u)) (WithLp.toLp 2 (A *ᵥ v)) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, mulVec, dotProduct, Matrix.mul_apply,
    Matrix.conjTranspose_apply, RCLike.star_def, map_sum, map_mul, RCLike.conj_conj]
  calc
    ∑ j : ι, v j * ∑ k : ι, (∑ i : κ, A i j * (starRingEnd 𝕜) (A i k)) * (starRingEnd 𝕜) (u k)
      = ∑ j : ι, ∑ k : ι, ∑ i : κ, v j * A i j * (starRingEnd 𝕜) (A i k) *
          (starRingEnd 𝕜) (u k) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ j : ι, ∑ i : κ, ∑ k : ι, v j * A i j * (starRingEnd 𝕜) (A i k) *
          (starRingEnd 𝕜) (u k) := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : κ, ∑ j : ι, ∑ k : ι, v j * A i j * (starRingEnd 𝕜) (A i k) *
          (starRingEnd 𝕜) (u k) := Finset.sum_comm
    _ = ∑ i : κ, (∑ j : ι, A i j * v j) *
          ∑ k : ι, (starRingEnd 𝕜) (A i k) * (starRingEnd 𝕜) (u k) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Hermitian normal-equation characterization of unit-sphere Loewner minimizers: for any
unit vector `w : EuclideanSpace 𝕜 (Fin (n + 1))`, `(Aᴴ * A) *ᵥ w = σ_min ^ 2 • w` iff
`‖A *ᵥ w‖₂ = σ_min`. -/
theorem conjTranspose_mul_barycentricLoewnerMatrix_mulVec_eq_iff (Z F : Fin M → 𝕜)
    (z f : Fin (n + 1) → 𝕜) {w : EuclideanSpace 𝕜 (Fin (n + 1))} (hw : ‖w‖ = 1) :
    ((barycentricLoewnerMatrix Z F z f)ᴴ * barycentricLoewnerMatrix Z F z f) *ᵥ w.ofLp =
        ((minBarycentricLoewnerResidual Z F z f ^ 2 : ℝ) : 𝕜) • w.ofLp ↔
      ‖WithLp.toLp 2 (barycentricLoewnerMatrix Z F z f *ᵥ w.ofLp)‖ =
        minBarycentricLoewnerResidual Z F z f := by
  let A := barycentricLoewnerMatrix Z F z f
  let σ := minBarycentricLoewnerResidual Z F z f
  have hσ_nonneg : 0 ≤ σ := minBarycentricLoewnerResidual_nonneg Z F z f
  constructor
  · intro heig
    have hinner := inner_conjTranspose_mul_mulVec A w.ofLp w.ofLp
    have hre : RCLike.re (inner 𝕜 (WithLp.toLp 2 ((Aᴴ * A) *ᵥ w.ofLp)) w) =
        ‖WithLp.toLp 2 (A *ᵥ w.ofLp)‖ ^ 2 := by
      rw [show w = WithLp.toLp 2 w.ofLp from rfl, hinner, inner_self_eq_norm_sq_to_K]
      simp
    have hre2 : RCLike.re (inner 𝕜 (WithLp.toLp 2 ((Aᴴ * A) *ᵥ w.ofLp)) w) = σ ^ 2 := by
      have htoLp : WithLp.toLp 2 ((Aᴴ * A) *ᵥ w.ofLp) = ((σ ^ 2 : ℝ) : 𝕜) • w := by
        ext j; exact congrFun heig j
      rw [htoLp, inner_smul_left, inner_self_eq_norm_sq_to_K, hw]; simp
    have hsq : ‖WithLp.toLp 2 (A *ᵥ w.ofLp)‖ ^ 2 = σ ^ 2 := hre.symm.trans hre2
    nlinarith [norm_nonneg (WithLp.toLp 2 (A *ᵥ w.ofLp))]
  · intro hmin
    let r : EuclideanSpace 𝕜 (Fin (n + 1)) :=
      WithLp.toLp 2 ((Aᴴ * A) *ᵥ w.ofLp) - ((σ ^ 2 : ℝ) : 𝕜) • w
    suffices hr : r = 0 by
      ext j; simpa [r, sub_eq_zero] using congrFun (congrArg WithLp.ofLp hr) j
    by_contra hr0
    have hr_pos : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr0)
    have hquad_nonneg : ∀ u : EuclideanSpace 𝕜 (Fin (n + 1)),
        0 ≤ ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ ^ 2 - σ ^ 2 * ‖u‖ ^ 2 := fun u ↦ by
      have h1 : (σ * ‖u‖) ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ u.ofLp)‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hσ_nonneg (norm_nonneg u))
          (minBarycentricLoewnerResidual_mul_norm_le Z F z f u) 2
      linarith
    have hexpand : ∀ t : ℝ,
        0 ≤ -2 * t * ‖r‖ ^ 2 +
          t ^ 2 * (‖WithLp.toLp 2 (A *ᵥ r.ofLp)‖ ^ 2 - σ ^ 2 * ‖r‖ ^ 2) := fun t ↦ by
      have hq := hquad_nonneg (w - (t : 𝕜) • r)
      have hAu : WithLp.toLp 2 (A *ᵥ (w - (t : 𝕜) • r).ofLp) =
          WithLp.toLp 2 (A *ᵥ w.ofLp) - (t : 𝕜) • WithLp.toLp 2 (A *ᵥ r.ofLp) := by
        ext i; simp [mulVec_sub, mulVec_smul]
      have hnormA : ‖WithLp.toLp 2 (A *ᵥ (w - (t : 𝕜) • r).ofLp)‖ ^ 2 =
          σ ^ 2 - 2 * t * RCLike.re (inner 𝕜 (WithLp.toLp 2 (A *ᵥ w.ofLp))
            (WithLp.toLp 2 (A *ᵥ r.ofLp))) +
          t ^ 2 * ‖WithLp.toLp 2 (A *ᵥ r.ofLp)‖ ^ 2 := by
        rw [hAu, @norm_sub_sq 𝕜, norm_smul, RCLike.norm_ofReal, inner_smul_right, hmin]
        simp only [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero, mul_pow,
          sq_abs]
        ring
      have hnormW : ‖w - (t : 𝕜) • r‖ ^ 2 =
          1 - 2 * t * RCLike.re (inner 𝕜 w r) + t ^ 2 * ‖r‖ ^ 2 := by
        rw [@norm_sub_sq 𝕜, norm_smul, RCLike.norm_ofReal, inner_smul_right, hw]
        simp only [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero, mul_pow,
          sq_abs]
        ring
      have hcross : RCLike.re (inner 𝕜 (WithLp.toLp 2 (A *ᵥ w.ofLp))
            (WithLp.toLp 2 (A *ᵥ r.ofLp))) - σ ^ 2 * RCLike.re (inner 𝕜 w r) = ‖r‖ ^ 2 := by
        have h1 := inner_conjTranspose_mul_mulVec A w.ofLp r.ofLp
        have h2 : inner 𝕜 r r =
            inner 𝕜 (WithLp.toLp 2 ((Aᴴ * A) *ᵥ w.ofLp)) r -
              inner 𝕜 (((σ ^ 2 : ℝ) : 𝕜) • w) r :=
          inner_sub_left (WithLp.toLp 2 ((Aᴴ * A) *ᵥ w.ofLp)) (((σ ^ 2 : ℝ) : 𝕜) • w) r
        have hrr : RCLike.re (inner 𝕜 r r) = ‖r‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K]; simp
        rw [← hrr, h2]
        simp only [map_sub, inner_smul_left, RCLike.conj_ofReal, RCLike.mul_re, RCLike.ofReal_re,
          RCLike.ofReal_im, zero_mul, sub_zero]
        rw [show r = WithLp.toLp 2 r.ofLp from rfl, h1]
      rw [hnormA, hnormW] at hq
      have htcross := congrArg (fun x ↦ 2 * t * x) hcross
      dsimp only at htcross
      linarith
    set c : ℝ := ‖WithLp.toLp 2 (A *ᵥ r.ofLp)‖ ^ 2 - σ ^ 2 * ‖r‖ ^ 2
    by_cases hc : c ≤ 0
    · have h1 := hexpand 1; nlinarith
    · push Not at hc
      have ht := hexpand (‖r‖ ^ 2 / c)
      have hcalc : -2 * (‖r‖ ^ 2 / c) * ‖r‖ ^ 2 + (‖r‖ ^ 2 / c) ^ 2 * c =
          -((‖r‖ ^ 2) ^ 2 / c) := by field_simp [hc.ne']; ring
      have hpos : 0 < (‖r‖ ^ 2) ^ 2 / c := div_pos (sq_pos_of_pos hr_pos) hc
      linarith

/-- In particular, `barycentricLoewnerMinimizer` satisfies the Hermitian normal equations
`(Aᴴ * A) *ᵥ w* = σ_min ^ 2 • w*`. -/
theorem conjTranspose_mul_barycentricLoewnerMatrix_mulVec_minimizer (Z F : Fin M → 𝕜)
    (z f : Fin (n + 1) → 𝕜) :
    ((barycentricLoewnerMatrix Z F z f)ᴴ * barycentricLoewnerMatrix Z F z f) *ᵥ
        (barycentricLoewnerMinimizer Z F z f).ofLp =
      ((minBarycentricLoewnerResidual Z F z f ^ 2 : ℝ) : 𝕜) •
        (barycentricLoewnerMinimizer Z F z f).ofLp :=
  (conjTranspose_mul_barycentricLoewnerMatrix_mulVec_eq_iff Z F z f
    (norm_barycentricLoewnerMinimizer Z F z f)).mpr
    (norm_toLp_barycentricLoewnerMatrix_mulVec_minimizer Z F z f)

end Minimizer

section RationalRecovery

variable {M N : ℕ} {𝕜 : Type*} [Field 𝕜]

/-- **Loewner kernel identity for rational data**: if `P, Q : Polynomial 𝕜` have `natDegree < N`
and sample `F i = P.eval (Z i) / Q.eval (Z i)` and `f j = P.eval (z j) / Q.eval (z j)` with
`z : Fin N → 𝕜` injective, `Z i ≠ z j`, and `Q` nonvanishing on `z` and `Z`, then
`w j := Q.eval (z j) * barycentricPolyWeights Finset.univ z j` annihilates
`barycentricLoewnerMatrix Z F z f`. -/
theorem barycentricLoewnerMatrix_mulVec_polyWeights_zero {Z F : Fin M → 𝕜} {z f : Fin N → 𝕜}
    (hz : Function.Injective z) (hZz : ∀ i j, Z i ≠ z j) {P Q : Polynomial 𝕜}
    (hP : P.natDegree < N) (hQ : Q.natDegree < N) (hQz : ∀ j, Q.eval (z j) ≠ 0)
    (hQZ : ∀ i, Q.eval (Z i) ≠ 0) (hF : ∀ i, F i = P.eval (Z i) / Q.eval (Z i))
    (hf : ∀ j, f j = P.eval (z j) / Q.eval (z j)) :
    let w : Fin N → 𝕜 := fun j ↦ Q.eval (z j) * barycentricPolyWeights Finset.univ z j
    barycentricLoewnerMatrix Z F z f *ᵥ w = 0 := by
  dsimp only
  have hrep := barycentric_eq_of_natDegree_lt (s := (Finset.univ : Finset (Fin N))) hz.injOn
    (p := P) (q := Q)
    (by simpa only [Finset.card_univ, Fintype.card_fin] using hP)
    (by simpa only [Finset.card_univ, Fintype.card_fin] using hQ)
    (fun j _ ↦ hQz j) (fun j _ ↦ hf j)
  rcases hrep with ⟨_, hnumP, hdenQ⟩
  let w : Fin N → 𝕜 := fun j ↦ Q.eval (z j) * barycentricPolyWeights Finset.univ z j
  ext i
  rw [Pi.zero_apply, barycentricLoewnerMatrix_mulVec_apply]
  have hZ_notMem : Z i ∉ z '' ↑(Finset.univ : Finset (Fin N)) := by
    rintro ⟨j, -, hj⟩; exact hZz i j hj.symm
  have hprod_ne : (barycentricNodeProd Finset.univ z).eval (Z i) ≠ 0 :=
    barycentricNodeProd_eval_ne_zero hZ_notMem
  refine mul_left_cancel₀ hprod_ne ?_
  rw [mul_zero, mul_sub, mul_left_comm, ← barycentricDenPoly_eval_eq_mul w hZ_notMem,
    ← barycentricNumPoly_eval_eq_mul w f hZ_notMem, hdenQ, hnumP, hF i,
    div_mul_cancel₀ _ (hQZ i), sub_self]

/-- **Full exact rational recovery theorem** over canonical `PaperLib.NumericalAnalysis` carriers
for `Z : Fin M → 𝕜` and `z : Fin (n + 1) → 𝕜`. -/
theorem barycentric_loewner_rational_recovery {n : ℕ} {Z F : Fin M → 𝕜} {z f : Fin (n + 1) → 𝕜}
    (hz : Function.Injective z) (hZz : ∀ i j, Z i ≠ z j) {P Q : Polynomial 𝕜}
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n) (hQz : ∀ j, Q.eval (z j) ≠ 0)
    (hQZ : ∀ i, Q.eval (Z i) ≠ 0) (hF : ∀ i, F i = P.eval (Z i) / Q.eval (Z i))
    (hf : ∀ j, f j = P.eval (z j) / Q.eval (z j)) :
    let w : Fin (n + 1) → 𝕜 := fun j ↦ Q.eval (z j) * barycentricPolyWeights Finset.univ z j
    barycentricDenPoly Finset.univ z w = Q ∧
      barycentricNumPoly Finset.univ z w f = P ∧
      w ≠ 0 ∧
      barycentricLoewnerMatrix Z F z f *ᵥ w = 0 ∧
      ∀ x : 𝕜, barycentricPolyQuot Finset.univ z w f x = P.eval x / Q.eval x := by
  dsimp only
  have hP' : P.natDegree < (Finset.univ : Finset (Fin (n + 1))).card := by simp; omega
  have hQ' : Q.natDegree < (Finset.univ : Finset (Fin (n + 1))).card := by simp; omega
  have hrep := barycentric_eq_of_natDegree_lt hz.injOn hP' hQ'
    (fun j _ ↦ hQz j) (fun j _ ↦ hf j)
  rcases hrep with ⟨hw_nz, hnumP, hdenQ⟩
  have hw0 : (fun j ↦ Q.eval (z j) * barycentricPolyWeights Finset.univ z j) ≠ 0 := fun h0 ↦
    hw_nz 0 (Finset.mem_univ 0) (congrFun h0 0)
  have hker := barycentricLoewnerMatrix_mulVec_polyWeights_zero hz hZz
    (by omega : P.natDegree < n + 1) (by omega : Q.natDegree < n + 1) hQz hQZ hF hf
  refine ⟨hdenQ, hnumP, hw0, hker, fun x ↦ ?_⟩
  rw [barycentricPolyQuot_def, hnumP, hdenQ]

end RationalRecovery

end LoewnerAPI

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete two-node equal-weight interior pole witness on `![-1, 1]` over `ℝ`: for
`w = ![1, 1]` (`w 0 + w 1 = 2 ≠ 0`) and `f = ![0, 1]`, `barycentricDenPoly = 2 * X` vanishes at
`x = 0 ∈ (-1, 1)` while `barycentricNumPoly` evaluates to `1 ≠ 0`. -/
private theorem barycentric_fin_two_equal_weights_pole_witness :
    barycentricDenPoly Finset.univ ![-1, (1 : ℝ)] ![1, 1] = 2 * Polynomial.X ∧
      (barycentricDenPoly Finset.univ ![-1, (1 : ℝ)] ![1, 1]).eval 0 = 0 ∧
      (barycentricNumPoly Finset.univ ![-1, (1 : ℝ)] ![1, 1] ![0, 1]).eval 0 = 1 := by
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [barycentricDenPoly_def, Fin.sum_univ_two, he0, he1]
    simp only [Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_neg,
      one_mul]
    ring
  · rw [barycentricDenPoly_def, Fin.sum_univ_two, he0, he1]
    norm_num
  · rw [barycentricNumPoly_def, Fin.sum_univ_two, he0, he1]
    norm_num

/-- Concrete two-node opposite-weight pole-free witness on `![-1, 1]` over `ℝ`: for `w = ![1, -1]`
and `f = ![0, 1]`, `barycentricDenPoly` has zero roots in `ℝ` and `barycentricPolyQuot` reproduces
`(x + 1) / 2` everywhere. -/
private theorem barycentric_fin_two_opposite_weights_pole_free_witness :
    (∀ x : ℝ, (barycentricDenPoly Finset.univ ![-1, (1 : ℝ)] ![1, -1]).eval x ≠ 0) ∧
      ∀ x : ℝ, barycentricPolyQuot Finset.univ ![-1, (1 : ℝ)] ![1, -1] ![0, 1] x =
        (x + 1) / 2 := by
  refine ⟨fun x ↦ barycentricDenPoly_eval_fin_two_one_neg_one_ne_zero (by norm_num) x, fun x ↦ ?_⟩
  rw [barycentricPolyQuot_fin_two_unit_interval]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Concrete zero-residual Loewner recovery witness for `1 / (z + 2)` on `z = ![-1, 1]` and
`Z = ![0]`. -/
private theorem barycentric_loewner_recovery_witness :
    let z : Fin 2 → ℝ := ![-1, 1]
    let Z : Fin 1 → ℝ := ![0]
    let Q : Polynomial ℝ := Polynomial.X + Polynomial.C 2
    let f : Fin 2 → ℝ := ![1, 1 / 3]
    let F : Fin 1 → ℝ := ![1 / 2]
    let w : Fin 2 → ℝ := fun j ↦ Q.eval (z j) * barycentricPolyWeights Finset.univ z j
    w = ![-1 / 2, 3 / 2] ∧
      barycentricLoewnerMatrix Z F z f *ᵥ w = 0 ∧
      minBarycentricLoewnerResidual Z F z f = 0 := by
  dsimp only
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hw : (fun j : Fin 2 ↦ (Polynomial.X + Polynomial.C (2 : ℝ)).eval ((![-1, 1] : Fin 2 → ℝ) j) *
      barycentricPolyWeights Finset.univ ![-1, 1] j) = ![-1 / 2, 3 / 2] := by
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, barycentricPolyWeights_def, he0, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, Finset.prod_singleton]
      norm_num
    · simp only [Fin.mk_one, barycentricPolyWeights_def, he1, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, Finset.prod_singleton]
      norm_num
  refine ⟨hw, ?_, ?_⟩
  · have hker' : barycentricLoewnerMatrix ![0] ![1 / (2 : ℝ)] ![-1, 1] ![1, 1 / 3] *ᵥ
        ![-1 / 2, 3 / 2] = 0 := by
      ext i; fin_cases i
      simp only [Fin.zero_eta, mulVec, dotProduct, Fin.sum_univ_two, barycentricLoewnerMatrix_apply]
      norm_num
    rw [hw, hker']
  · refine le_antisymm ?_ (minBarycentricLoewnerResidual_nonneg _ _ _ _)
    let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, 3 / 2]
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
      have hv := congrFun (congrArg WithLp.ofLp h0) 0
      norm_num [w₀] at hv
    have hray := minBarycentricLoewnerResidual_le_div_norm
      ![0] ![1 / (2 : ℝ)] ![-1, 1] ![1, 1 / 3] hw₀_ne
    have hAw₀ : WithLp.toLp 2 (barycentricLoewnerMatrix ![0] ![1 / (2 : ℝ)] ![-1, 1] ![1, 1 / 3] *ᵥ
        w₀.ofLp) = 0 := by
      ext i; fin_cases i
      simp only [Fin.zero_eta, mulVec, dotProduct, Fin.sum_univ_two, barycentricLoewnerMatrix_apply,
        w₀, WithLp.ofLp_zero, Pi.zero_apply]
      norm_num
    rw [hAw₀, norm_zero, zero_div] at hray
    exact hray

/-- Concrete strictly positive Loewner residual witness for quadratic data `z ↦ z ^ 2` on
`z = ![-1, 1]` and `Z = ![0, 2]`. -/
private theorem barycentric_loewner_positive_minResidual_witness :
    0 < minBarycentricLoewnerResidual ![0, (2 : ℝ)] ![0, 4] ![-1, 1] ![1, 1] := by
  let A := barycentricLoewnerMatrix ![0, (2 : ℝ)] ![0, 4] ![-1, 1] ![1, 1]
  let wStar := barycentricLoewnerMinimizer ![0, (2 : ℝ)] ![0, 4] ![-1, 1] ![1, 1]
  rw [← norm_toLp_barycentricLoewnerMatrix_mulVec_minimizer, norm_pos_iff]
  intro h0
  have hAw : A *ᵥ wStar.ofLp = 0 := by
    ext i; exact congrFun (congrArg WithLp.ofLp h0) i
  have h0_row : A 0 0 * wStar.ofLp 0 + A 0 1 * wStar.ofLp 1 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hAw 0
  have h1_row : A 1 0 * wStar.ofLp 0 + A 1 1 * wStar.ofLp 1 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun hAw 1
  have hA00 : A 0 0 = -1 := by norm_num [A, barycentricLoewnerMatrix_apply]
  have hA01 : A 0 1 = 1 := by norm_num [A, barycentricLoewnerMatrix_apply]
  have hA10 : A 1 0 = 1 := by norm_num [A, barycentricLoewnerMatrix_apply]
  have hA11 : A 1 1 = 3 := by norm_num [A, barycentricLoewnerMatrix_apply]
  rw [hA00, hA01] at h0_row
  rw [hA10, hA11] at h1_row
  have hw0 : wStar.ofLp 0 = 0 := by linarith
  have hw1 : wStar.ofLp 1 = 0 := by linarith
  have hwStar0 : wStar = 0 := by
    ext j; fin_cases j <;> [exact hw0; exact hw1]
  have hnorm : ‖wStar‖ = 1 := norm_barycentricLoewnerMinimizer _ _ _ _
  rw [hwStar0, norm_zero] at hnorm
  norm_num at hnorm

end Witnesses

end PaperLib.NumericalAnalysis
