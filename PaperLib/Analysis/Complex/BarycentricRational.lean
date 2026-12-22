/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.ContinuousOn

/-!
# Barycentric Rational Functions, Loewner Matrices, and Arrowhead Pencils

This module develops the foundational complex-analytic and algebraic theory of barycentric
rational functions, Loewner interpolation matrices, generalized arrowhead eigenvalue pencils, and
the Schneider--Werner derivative formulas:

1. **Barycentric rational representation and removable singularities**:
   `Complex.barycentricNum`, `Complex.barycentricDen`, and `Complex.barycentricEval`, together with
   exact interpolation at support points with nonzero weights, removable-singularity limits, and
   continuity at support points.
2. **Type $(n, n)$ polynomial quotient representation**:
   `Complex.barycentricNumPoly` and `Complex.barycentricDenPoly`, degree bounds $\le n$, and
   identification of `Complex.barycentricEval` with the polynomial quotient wherever
   `Complex.barycentricDenPoly` does not vanish.
3. **Loewner matrix and rational interpolation**:
   `Complex.loewnerMatrix`, the fundamental matrix-vector identity
   `Complex.loewnerMatrix_mulVec_eq`, interpolation off the support set from a Loewner nullvector,
   existence of unit-norm nullvectors when $m < k$, and an explicit 3-point unattainable-point
   sharpness witness.
4. **Generalized arrowhead eigenvalue pencil**:
   `Complex.arrowheadMatrix` and `Complex.arrowheadMassMatrix` of size $(n + 2) \times (n + 2)$,
   the determinant identity `Complex.det_arrowheadMatrix_sub_smul` matching
   `Complex.barycentricDenPoly`, and spectral characterizations of zeros of `Complex.barycentricDen`
   and `Complex.barycentricNum`.
5. **Schneider--Werner derivative formulas**:
   complex differentiability and exact derivative formulas both away from support nodes and at
   support nodes with nonzero weights.

## Main declarations

* `Complex.barycentricNum`, `Complex.barycentricDen`, `Complex.barycentricEval`,
  `Complex.barycentricEval_support`, `Complex.barycentricEval_of_forall_ne`: barycentric numerator,
  denominator, evaluation, and basic API.
* `Complex.tendsto_barycentricEval_support`, `Complex.continuousAt_barycentricEval_support`:
  removable-singularity limit and continuity at support nodes.
* `Complex.barycentricNumPoly`, `Complex.barycentricDenPoly`,
  `Complex.natDegree_barycentricNumPoly_le`, `Complex.natDegree_barycentricDenPoly_le`,
  `Complex.barycentricEval_eq_poly_div`, `Complex.barycentricNumPoly_div_denPoly_support`,
  `Complex.barycentricEval_eq_poly_div_of_denPoly_ne_zero`: polynomial quotient representation.
* `Complex.loewnerMatrix`, `Complex.loewnerMatrix_mulVec_eq`,
  `Complex.barycentricEval_eq_of_loewnerMatrix_mulVec_zero`,
  `Complex.exists_unit_loewnerMatrix_mulVec_zero`,
  `Complex.unattainable_loewner_nullvector_witness`: Loewner matrix, interpolation, rank-nullity,
  and unattainable-point counterexample.
* `Complex.arrowheadMatrix`, `Complex.arrowheadMassMatrix`,
  `Complex.det_arrowheadMatrix_sub_smul`, `Complex.det_arrowheadMatrix_sub_smul_eq_zero_iff`,
  `Complex.det_arrowheadMatrix_mul_sub_smul_eq_zero_iff`: generalized arrowhead eigenvalue pencil.
* `Complex.hasDerivAt_barycentricEval_of_ne`, `Complex.hasDerivAt_barycentricEval_support`:
  Schneider--Werner barycentric derivative formulas.

## References

* Yuji Nakatsukasa, Lloyd N. Trefethen, *Applications of AAA rational approximation*,
  arXiv:2510.16237 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix Polynomial Set Topology

namespace Complex

/-! ### Barycentric Representation and Removable Singularities -/

section Barycentric

/-- Barycentric numerator `N(z) = ∑ k, β k * f k / (z - t k)`. -/
noncomputable def barycentricNum {n : ℕ} (t f β : Fin (n + 1) → ℂ) (z : ℂ) : ℂ :=
  ∑ k, β k * f k / (z - t k)

/-- Definitional formula for `Complex.barycentricNum`. -/
theorem barycentricNum_def {n : ℕ} (t f β : Fin (n + 1) → ℂ) (z : ℂ) :
    barycentricNum t f β z = ∑ k, β k * f k / (z - t k) := rfl

/-- Barycentric denominator `D(z) = ∑ k, β k / (z - t k)`. -/
noncomputable def barycentricDen {n : ℕ} (t β : Fin (n + 1) → ℂ) (z : ℂ) : ℂ :=
  ∑ k, β k / (z - t k)

/-- Definitional formula for `Complex.barycentricDen`. -/
theorem barycentricDen_def {n : ℕ} (t β : Fin (n + 1) → ℂ) (z : ℂ) :
    barycentricDen t β z = ∑ k, β k / (z - t k) := rfl

/-- Evaluation of the barycentric rational function with support nodes `t`, node values `f`,
and weights `β`, returning `f k` at any support node `t k` with `β k ≠ 0` and
`barycentricNum t f β z / barycentricDen t β z` elsewhere. -/
noncomputable def barycentricEval {n : ℕ} (t f β : Fin (n + 1) → ℂ) (z : ℂ) : ℂ :=
  @dite ℂ (∃ k, z = t k ∧ β k ≠ 0) (Classical.propDecidable _)
    (fun h ↦ f (Classical.choose h))
    (fun _ ↦ barycentricNum t f β z / barycentricDen t β z)

/-- Definitional formula for `Complex.barycentricEval`. -/
theorem barycentricEval_def {n : ℕ} (t f β : Fin (n + 1) → ℂ) (z : ℂ) :
    barycentricEval t f β z =
      @dite ℂ (∃ k, z = t k ∧ β k ≠ 0) (Classical.propDecidable _)
        (fun h ↦ f (Classical.choose h))
        (fun _ ↦ barycentricNum t f β z / barycentricDen t β z) := rfl

/-- At a support point `t k` with `β k ≠ 0`, `barycentricEval` interpolates `f k` provided `t` is
injective. -/
@[simp]
theorem barycentricEval_support {n : ℕ} {t f β : Fin (n + 1) → ℂ}
    (ht : Function.Injective t) {k : Fin (n + 1)} (hβ : β k ≠ 0) :
    barycentricEval t f β (t k) = f k := by
  rw [barycentricEval_def]
  split_ifs with h
  · exact congrArg f (ht (Classical.choose_spec h).1).symm
  · exact absurd ⟨k, rfl, hβ⟩ h

/-- Away from all support points `t k`, `barycentricEval` equals the barycentric quotient
`barycentricNum t f β z / barycentricDen t β z`. -/
@[simp]
theorem barycentricEval_of_forall_ne {n : ℕ} {t f β : Fin (n + 1) → ℂ} {z : ℂ}
    (hz : ∀ k, z ≠ t k) :
    barycentricEval t f β z = barycentricNum t f β z / barycentricDen t β z := by
  rw [barycentricEval_def]
  split_ifs with h
  · obtain ⟨k, hk, _⟩ := h
    exact absurd hk (hz k)
  · rfl

private lemma eventually_forall_ne_nhdsNE {n : ℕ} {t : Fin (n + 1) → ℂ}
    (ht : Function.Injective t) (k : Fin (n + 1)) :
    ∀ᶠ z in 𝓝[≠] (t k), ∀ j, z ≠ t j := by
  have hmem : ∀ᶠ z in 𝓝 (t k), ∀ j : Fin (n + 1), j ≠ k → z ≠ t j := by
    refine eventually_all.mpr fun j ↦ ?_
    by_cases hjk : j = k
    · simp [hjk]
    · exact Eventually.mono (isOpen_ne.mem_nhds (ht.ne hjk).symm) fun _ hz _ ↦ hz
  filter_upwards [nhdsWithin_le_nhds hmem, eventually_mem_nhdsWithin] with z hze hzk j
  by_cases hjk : j = k
  · subst hjk; exact hzk
  · exact hze j hjk

private lemma sub_mul_sum_div_eq {n : ℕ} (t g : Fin (n + 1) → ℂ) (k : Fin (n + 1))
    {z : ℂ} (hz : z ≠ t k) :
    (z - t k) * (∑ j, g j / (z - t j)) =
      g k + (z - t k) * ∑ j ∈ Finset.univ.erase k, g j / (z - t j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), mul_add,
    mul_div_cancel₀ _ (sub_ne_zero.mpr hz)]

private lemma tendsto_sub_mul_sum_div_erase {n : ℕ} {t : Fin (n + 1) → ℂ}
    (ht : Function.Injective t) (g : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    Tendsto (fun z ↦ g k + (z - t k) * ∑ j ∈ Finset.univ.erase k, g j / (z - t j))
      (𝓝 (t k)) (𝓝 (g k)) := by
  have hsum : Tendsto (fun z ↦ ∑ j ∈ Finset.univ.erase k, g j / (z - t j))
      (𝓝 (t k)) (𝓝 (∑ j ∈ Finset.univ.erase k, g j / (t k - t j))) := by
    refine tendsto_finsetSum _ fun j hj ↦ ?_
    have hne : t k - t j ≠ 0 := sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase hj)).symm
    exact tendsto_const_nhds.div (tendsto_id.sub tendsto_const_nhds) hne
  have hsub : Tendsto (fun z : ℂ ↦ z - t k) (𝓝 (t k)) (𝓝 0) := by
    have h := (tendsto_id : Tendsto (fun z : ℂ ↦ z) (𝓝 (t k)) (𝓝 (t k))).sub
      (tendsto_const_nhds (x := t k))
    rwa [sub_self] at h
  have hmul : Tendsto (fun z ↦ (z - t k) * ∑ j ∈ Finset.univ.erase k, g j / (z - t j))
      (𝓝 (t k)) (𝓝 0) := by
    simpa only [zero_mul] using hsub.mul hsum
  simpa only [add_zero] using tendsto_const_nhds.add hmul

/-- Removable-singularity limit: if `t` is injective and `β k ≠ 0`, then the barycentric
quotient tends to `f k` along the punctured neighborhood `𝓝[≠] (t k)`. -/
theorem tendsto_barycentricEval_support {n : ℕ} {t f β : Fin (n + 1) → ℂ}
    (ht : Function.Injective t) {k : Fin (n + 1)} (hβ : β k ≠ 0) :
    Tendsto (fun z ↦ barycentricNum t f β z / barycentricDen t β z) (𝓝[≠] (t k)) (𝓝 (f k)) := by
  have hnum : Tendsto (fun z ↦ β k * f k +
      (z - t k) * ∑ j ∈ Finset.univ.erase k, β j * f j / (z - t j))
      (𝓝[≠] (t k)) (𝓝 (β k * f k)) :=
    (tendsto_sub_mul_sum_div_erase ht (fun j ↦ β j * f j) k).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun z ↦ β k +
      (z - t k) * ∑ j ∈ Finset.univ.erase k, β j / (z - t j))
      (𝓝[≠] (t k)) (𝓝 (β k)) :=
    (tendsto_sub_mul_sum_div_erase ht β k).mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun z ↦
      (β k * f k + (z - t k) * ∑ j ∈ Finset.univ.erase k, β j * f j / (z - t j)) /
      (β k + (z - t k) * ∑ j ∈ Finset.univ.erase k, β j / (z - t j)))
      (𝓝[≠] (t k)) (𝓝 ((β k * f k) / β k)) := hnum.div hden hβ
  rw [mul_div_cancel_left₀ _ hβ] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with z (hz : z ≠ t k)
  rw [← sub_mul_sum_div_eq t (fun j ↦ β j * f j) k hz,
    ← sub_mul_sum_div_eq t β k hz, barycentricNum_def, barycentricDen_def]
  exact mul_div_mul_left _ _ (sub_ne_zero.mpr hz)

/-- Continuity of `barycentricEval t f β` at any support point `t k` with `β k ≠ 0` when `t` is
injective. -/
theorem continuousAt_barycentricEval_support {n : ℕ} {t f β : Fin (n + 1) → ℂ}
    (ht : Function.Injective t) {k : Fin (n + 1)} (hβ : β k ≠ 0) :
    ContinuousAt (barycentricEval t f β) (t k) := by
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, barycentricEval_support ht hβ]
  refine (tendsto_barycentricEval_support ht hβ).congr' ?_
  filter_upwards [eventually_forall_ne_nhdsNE ht k] with z hz
  exact (barycentricEval_of_forall_ne hz).symm

end Barycentric

/-! ### Polynomial Quotient Representation -/

section PolynomialQuotient

/-- Clearing the nodal denominator `∏ j, (X - C (t j))` yields the numerator polynomial
`P(z) = ∑ k, β k * f k * ∏ j ≠ k, (z - t j)` of degree at most `n`. -/
noncomputable def barycentricNumPoly {n : ℕ} (t f β : Fin (n + 1) → ℂ) : ℂ[X] :=
  ∑ k, C (β k * f k) * ∏ j ∈ Finset.univ.erase k, (X - C (t j))

/-- Definitional formula for `Complex.barycentricNumPoly`. -/
theorem barycentricNumPoly_def {n : ℕ} (t f β : Fin (n + 1) → ℂ) :
    barycentricNumPoly t f β = ∑ k, C (β k * f k) * ∏ j ∈ Finset.univ.erase k, (X - C (t j)) :=
  rfl

/-- Clearing the nodal denominator `∏ j, (X - C (t j))` yields the denominator polynomial
`Q(z) = ∑ k, β k * ∏ j ≠ k, (z - t j)` of degree at most `n`. -/
noncomputable def barycentricDenPoly {n : ℕ} (t β : Fin (n + 1) → ℂ) : ℂ[X] :=
  ∑ k, C (β k) * ∏ j ∈ Finset.univ.erase k, (X - C (t j))

/-- Definitional formula for `Complex.barycentricDenPoly`. -/
theorem barycentricDenPoly_def {n : ℕ} (t β : Fin (n + 1) → ℂ) :
    barycentricDenPoly t β = ∑ k, C (β k) * ∏ j ∈ Finset.univ.erase k, (X - C (t j)) := rfl

private lemma natDegree_barycentricPoly_le {n : ℕ} (t g : Fin (n + 1) → ℂ) :
    (∑ k, C (g k) * ∏ j ∈ Finset.univ.erase k, (X - C (t j))).natDegree ≤ n := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    ∑ j ∈ Finset.univ.erase k, (X - C (t j)).natDegree
        ≤ ∑ _j ∈ Finset.univ.erase k, 1 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Polynomial.natDegree_X_sub_C]
    _ = (Finset.univ.erase k).card := by simp
    _ = n := by simp [Finset.card_erase_of_mem]

/-- The barycentric numerator polynomial has degree at most `n`. -/
theorem natDegree_barycentricNumPoly_le {n : ℕ} (t f β : Fin (n + 1) → ℂ) :
    (barycentricNumPoly t f β).natDegree ≤ n :=
  natDegree_barycentricPoly_le t (fun k ↦ β k * f k)

/-- The barycentric denominator polynomial has degree at most `n`. -/
theorem natDegree_barycentricDenPoly_le {n : ℕ} (t β : Fin (n + 1) → ℂ) :
    (barycentricDenPoly t β).natDegree ≤ n :=
  natDegree_barycentricPoly_le t β

private lemma eval_barycentricPoly_eq_nodal_mul {n : ℕ} (t g : Fin (n + 1) → ℂ) {z : ℂ}
    (hz : ∀ k, z ≠ t k) :
    (∑ k, C (g k) * ∏ j ∈ Finset.univ.erase k, (X - C (t j))).eval z =
      (∏ j, (z - t j)) * ∑ k, g k / (z - t k) := by
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp only [map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hne : z - t k ≠ 0 := sub_ne_zero.mpr (hz k)
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ z - t j) (Finset.mem_univ k)]
  field_simp [hne]

private lemma eval_barycentricPoly_support {n : ℕ} (t g : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    (∑ m, C (g m) * ∏ j ∈ Finset.univ.erase m, (X - C (t j))).eval (t k) =
      g k * ∏ j ∈ Finset.univ.erase k, (t k - t j) := by
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp only [map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.eval_X]
  refine Finset.sum_eq_single k (fun m _ hmk ↦ ?_) (fun hk ↦ (hk (Finset.mem_univ k)).elim)
  have hmem : k ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hmk.symm, Finset.mem_univ k⟩
  rw [Finset.prod_eq_zero hmem (sub_self (t k)), mul_zero]

/-- Evaluation of `barycentricNumPoly` away from `Set.range t` equals the nodal polynomial
times `barycentricNum`. -/
theorem eval_barycentricNumPoly_eq {n : ℕ} (t f β : Fin (n + 1) → ℂ) {z : ℂ}
    (hz : z ∉ Set.range t) :
    (barycentricNumPoly t f β).eval z = (∏ j, (z - t j)) * barycentricNum t f β z :=
  eval_barycentricPoly_eq_nodal_mul t (fun k ↦ β k * f k) fun k hk ↦ hz ⟨k, hk.symm⟩

/-- Evaluation of `barycentricDenPoly` away from `Set.range t` equals the nodal polynomial
times `barycentricDen`. -/
theorem eval_barycentricDenPoly_eq {n : ℕ} (t β : Fin (n + 1) → ℂ) {z : ℂ}
    (hz : z ∉ Set.range t) :
    (barycentricDenPoly t β).eval z = (∏ j, (z - t j)) * barycentricDen t β z :=
  eval_barycentricPoly_eq_nodal_mul t β fun k hk ↦ hz ⟨k, hk.symm⟩

/-- Off the support set `Set.range t`, `barycentricEval` agrees with the type `(n, n)` polynomial
quotient `barycentricNumPoly / barycentricDenPoly`. -/
theorem barycentricEval_eq_poly_div {n : ℕ} {t f β : Fin (n + 1) → ℂ} {z : ℂ}
    (hz : z ∉ Set.range t) :
    barycentricEval t f β z =
      (barycentricNumPoly t f β).eval z / (barycentricDenPoly t β).eval z := by
  have hz' : ∀ k, z ≠ t k := fun k hk ↦ hz ⟨k, hk.symm⟩
  have hnodal : ∏ j, (z - t j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hz' j)
  rw [barycentricEval_of_forall_ne hz', eval_barycentricNumPoly_eq t f β hz,
    eval_barycentricDenPoly_eq t β hz, mul_div_mul_left _ _ hnodal]

/-- At any support node `t k` with `β k ≠ 0` and `t` injective, the polynomial quotient
`barycentricNumPoly / barycentricDenPoly` evaluates to `f k`. -/
theorem barycentricNumPoly_div_denPoly_support {n : ℕ} {t f β : Fin (n + 1) → ℂ}
    (ht : Function.Injective t) {k : Fin (n + 1)} (hβ : β k ≠ 0) :
    (barycentricNumPoly t f β).eval (t k) / (barycentricDenPoly t β).eval (t k) = f k := by
  rw [barycentricNumPoly_def, barycentricDenPoly_def,
    eval_barycentricPoly_support t (fun m ↦ β m * f m) k, eval_barycentricPoly_support t β k]
  have hprod : ∏ j ∈ Finset.univ.erase k, (t k - t j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase hj)).symm
  field_simp [hβ, hprod]

/-- Everywhere `(barycentricDenPoly t β).eval z ≠ 0` (when `t` is injective), `barycentricEval`
coincides with the polynomial quotient `barycentricNumPoly / barycentricDenPoly`. -/
theorem barycentricEval_eq_poly_div_of_denPoly_ne_zero {n : ℕ} {t f β : Fin (n + 1) → ℂ}
    (ht : Function.Injective t) {z : ℂ} (hden : (barycentricDenPoly t β).eval z ≠ 0) :
    barycentricEval t f β z =
      (barycentricNumPoly t f β).eval z / (barycentricDenPoly t β).eval z := by
  by_cases hz : z ∈ Set.range t
  · obtain ⟨k, rfl⟩ := hz
    have hβ : β k ≠ 0 := by
      intro h0
      apply hden
      rw [barycentricDenPoly_def, eval_barycentricPoly_support t β k, h0, zero_mul]
    rw [barycentricEval_support ht hβ, barycentricNumPoly_div_denPoly_support ht hβ]
  · exact barycentricEval_eq_poly_div hz

end PolynomialQuotient

/-! ### Loewner Matrix and Rational Interpolation -/

section Loewner

/-- The `m × k` Loewner matrix `L i j = (F i - ft j) / (z i - t j)` associated with left nodes
`z`, left values `F`, right nodes `t`, and right values `ft`. -/
noncomputable def loewnerMatrix {m k : ℕ} (z F : Fin m → ℂ) (t ft : Fin k → ℂ) :
    Matrix (Fin m) (Fin k) ℂ :=
  Matrix.of fun i j ↦ (F i - ft j) / (z i - t j)

/-- Entrywise formula for `Complex.loewnerMatrix`. -/
@[simp]
theorem loewnerMatrix_apply {m k : ℕ} (z F : Fin m → ℂ) (t ft : Fin k → ℂ)
    (i : Fin m) (j : Fin k) :
    loewnerMatrix z F t ft i j = (F i - ft j) / (z i - t j) := rfl

/-- Fundamental Loewner matrix-vector identity: multiplying `loewnerMatrix z F t ft` by a weight
vector `β` evaluates to `F i * barycentricDen t β (z i) - barycentricNum t ft β (z i)`. -/
theorem loewnerMatrix_mulVec_eq {m n : ℕ} (z F : Fin m → ℂ) (t ft β : Fin (n + 1) → ℂ)
    (i : Fin m) :
    (loewnerMatrix z F t ft).mulVec β i =
      F i * barycentricDen t β (z i) - barycentricNum t ft β (z i) := by
  simp only [Matrix.mulVec, dotProduct, loewnerMatrix_apply, barycentricDen_def,
    barycentricNum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Any weight vector `β` in the nullspace of `loewnerMatrix z F t ft` produces a barycentric
rational function interpolating `F i` at every node `z i ∉ Set.range t` where
`barycentricDen t β (z i) ≠ 0`. -/
theorem barycentricEval_eq_of_loewnerMatrix_mulVec_zero {m n : ℕ} {z F : Fin m → ℂ}
    {t ft β : Fin (n + 1) → ℂ} (hker : (loewnerMatrix z F t ft).mulVec β = 0)
    {i : Fin m} (hz : z i ∉ Set.range t) (hden : barycentricDen t β (z i) ≠ 0) :
    barycentricEval t ft β (z i) = F i := by
  have h0 : (loewnerMatrix z F t ft).mulVec β i = 0 := congrFun hker i
  rw [loewnerMatrix_mulVec_eq, sub_eq_zero] at h0
  rw [barycentricEval_of_forall_ne (fun k hk ↦ hz ⟨k, hk.symm⟩), ← h0]
  exact mul_div_cancel_right₀ (F i) hden

/-- Whenever `m < k`, the `m × k` Loewner matrix admits a unit-norm nullvector `β`. -/
theorem exists_unit_loewnerMatrix_mulVec_zero {m k : ℕ} (hmk : m < k)
    (z F : Fin m → ℂ) (t ft : Fin k → ℂ) :
    ∃ β : Fin k → ℂ, (∑ j, ‖β j‖ ^ 2 = 1) ∧ (loewnerMatrix z F t ft).mulVec β = 0 := by
  let L : (Fin k → ℂ) →ₗ[ℂ] (Fin m → ℂ) := (loewnerMatrix z F t ft).mulVecLin
  have hrk : Module.finrank ℂ (LinearMap.range L) + Module.finrank ℂ (LinearMap.ker L) = k := by
    simpa using L.finrank_range_add_finrank_ker
  have hrng : Module.finrank ℂ (LinearMap.range L) ≤ m := by
    simpa using (LinearMap.range L).finrank_le
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker L) := by omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hv_ker : (loewnerMatrix z F t ft).mulVec v = 0 := LinearMap.mem_ker.mp hv_mem
  let s : ℝ := ∑ j, ‖v j‖ ^ 2
  have hs_pos : 0 < s := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, v j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_ne (funext h)
    have hterm : 0 < ‖v j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj₀)
    exact hterm.trans_le (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ j₀))
  let r : ℝ := Real.sqrt s
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
  refine ⟨(r⁻¹ : ℂ) • v, ?_, ?_⟩
  · have hnorm : ∀ j, ‖((r⁻¹ : ℂ) • v) j‖ ^ 2 = (r ^ 2)⁻¹ * ‖v j‖ ^ 2 := by
      intro j
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le, inv_pow]
    simp_rw [hnorm, ← Finset.mul_sum]
    change (r ^ 2)⁻¹ * s = 1
    rw [Real.sq_sqrt hs_pos.le, inv_mul_cancel₀ hs_pos.ne']
  · change L ((r⁻¹ : ℂ) • v) = 0
    rw [map_smul, show L v = 0 from hv_ker, smul_zero]

/-- Explicit 3-point unattainable-point counterexample: `loewnerMatrix *ᵥ β = 0` with nonzero
unit-norm weights `β`, yet `barycentricDen t β 0 = 0` and `barycentricNum t ft β 0 = 0`, while the
simplified rational function is identically `1` away from `{-1, 1, 0}` and fails to interpolate
`F 0 = 0`. -/
theorem unattainable_loewner_nullvector_witness :
    let t : Fin 2 → ℂ := ![-1, 1]
    let ft : Fin 2 → ℂ := ![1, 1]
    let z : Fin 1 → ℂ := ![0]
    let F : Fin 1 → ℂ := ![0]
    let β : Fin 2 → ℂ := ![((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ)]
    (loewnerMatrix z F t ft).mulVec β = 0 ∧
      (∀ k, β k ≠ 0) ∧
      (∑ k, ‖β k‖ ^ 2 = 1) ∧
      barycentricDen t β 0 = 0 ∧
      barycentricNum t ft β 0 = 0 ∧
      (∀ w : ℂ, w ≠ -1 → w ≠ 1 → w ≠ 0 → barycentricEval t ft β w = 1) := by
  intro t ft z F β
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hc_ne : ((Real.sqrt 2)⁻¹ : ℂ) ≠ 0 := inv_ne_zero hsqrt_ne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, loewnerMatrix_apply, t, ft, z, F, β]
  · intro k
    fin_cases k <;> simp [β]
  · simp only [Fin.sum_univ_two, β, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt 2)⁻¹),
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · rw [barycentricDen_def, Fin.sum_univ_two]
    simp only [t, β, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [barycentricNum_def, Fin.sum_univ_two]
    simp only [t, ft, β, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · intro w hw1 hw2 hw0
    have hne : ∀ k : Fin 2, w ≠ t k := by
      intro k
      fin_cases k
      · simpa [t] using hw1
      · simpa [t] using hw2
    have h1 : w + 1 ≠ 0 := fun h ↦ hw1 (eq_neg_of_add_eq_zero_left h)
    have h2 : w - 1 ≠ 0 := sub_ne_zero.mpr hw2
    have hden_eq : barycentricDen t β w =
        ((Real.sqrt 2)⁻¹ : ℂ) * (2 * w) / ((w + 1) * (w - 1)) := by
      rw [barycentricDen_def, Fin.sum_univ_two]
      simp only [t, β, Matrix.cons_val_zero, Matrix.cons_val_one, sub_neg_eq_add]
      field_simp [h1, h2]
      ring
    have hden_ne : barycentricDen t β w ≠ 0 := by
      rw [hden_eq]
      exact div_ne_zero (mul_ne_zero hc_ne (mul_ne_zero two_ne_zero hw0)) (mul_ne_zero h1 h2)
    have hnum_eq : barycentricNum t ft β w = barycentricDen t β w := by
      simp [barycentricNum_def, barycentricDen_def, Fin.sum_univ_two, ft]
    rw [barycentricEval_of_forall_ne hne, hnum_eq, div_self hden_ne]

end Loewner

/-! ### Generalized Arrowhead Eigenvalue Pencil -/

section Arrowhead

/-- The `(n + 2) × (n + 2)` arrowhead matrix with `0` at `(none, none)`, `β j` in row `none`,
`1` in column `none`, and `t i` on the `(some i, some i)` diagonal. -/
def arrowheadMatrix {n : ℕ} (t β : Fin (n + 1) → ℂ) :
    Matrix (Option (Fin (n + 1))) (Option (Fin (n + 1))) ℂ :=
  Matrix.of fun a b ↦ match a, b with
    | none, none => 0
    | none, some j => β j
    | some _, none => 1
    | some i, some j => if i = j then t i else 0

/-- The `(n + 2) × (n + 2)` degenerate mass matrix `diag(0, 1, ..., 1)` for the generalized
arrowhead eigenvalue problem. -/
def arrowheadMassMatrix (n : ℕ) :
    Matrix (Option (Fin (n + 1))) (Option (Fin (n + 1))) ℂ :=
  Matrix.of fun a b ↦ match a, b with
    | none, none => 0
    | none, some _ => 0
    | some _, none => 0
    | some i, some j => if i = j then 1 else 0

@[simp]
theorem arrowheadMatrix_none_none {n : ℕ} (t β : Fin (n + 1) → ℂ) :
    arrowheadMatrix t β none none = 0 := rfl

@[simp]
theorem arrowheadMatrix_none_some {n : ℕ} (t β : Fin (n + 1) → ℂ) (j : Fin (n + 1)) :
    arrowheadMatrix t β none (some j) = β j := rfl

@[simp]
theorem arrowheadMatrix_some_none {n : ℕ} (t β : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    arrowheadMatrix t β (some i) none = 1 := rfl

@[simp]
theorem arrowheadMatrix_some_some {n : ℕ} (t β : Fin (n + 1) → ℂ) (i j : Fin (n + 1)) :
    arrowheadMatrix t β (some i) (some j) = if i = j then t i else 0 := rfl

@[simp]
theorem arrowheadMassMatrix_none_none (n : ℕ) :
    arrowheadMassMatrix n none none = 0 := rfl

@[simp]
theorem arrowheadMassMatrix_none_some (n : ℕ) (j : Fin (n + 1)) :
    arrowheadMassMatrix n none (some j) = 0 := rfl

@[simp]
theorem arrowheadMassMatrix_some_none (n : ℕ) (i : Fin (n + 1)) :
    arrowheadMassMatrix n (some i) none = 0 := rfl

@[simp]
theorem arrowheadMassMatrix_some_some (n : ℕ) (i j : Fin (n + 1)) :
    arrowheadMassMatrix n (some i) (some j) = if i = j then 1 else 0 := rfl

private lemma det_submatrix_arrowhead_succ {n : ℕ} (t β : Fin (n + 1) → ℂ) (μ : ℂ)
    (j : Fin (n + 1)) :
    let e := (finSuccEquiv (n + 1)).symm
    let B := (arrowheadMatrix t β - μ • arrowheadMassMatrix n).reindex e e
    (B.submatrix Fin.succ j.succ.succAbove).det =
      (-1) ^ (j : ℕ) * ∏ r : Fin n, (t (j.succAbove r) - μ) := by
  intro e B
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := B.submatrix Fin.succ j.succ.succAbove
  change M.det = _
  rw [Matrix.det_succ_column_zero]
  have hcol0 : ∀ i : Fin (n + 1), M i 0 = 1 := by
    intro i
    change (arrowheadMatrix t β - μ • arrowheadMassMatrix n)
      (e.symm (Fin.succ i)) (e.symm (j.succ.succAbove 0)) = 1
    have h0 : j.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)
    rw [h0]
    simp [e]
  have hsub_ne : ∀ i : Fin (n + 1), i ≠ j →
      (M.submatrix i.succAbove Fin.succ).det = 0 := by
    intro i hij
    obtain ⟨r₀, hr₀⟩ := Fin.exists_succAbove_eq hij.symm
    refine Matrix.det_eq_zero_of_row_eq_zero r₀ fun c ↦ ?_
    have hsucc : j.succ.succAbove (Fin.succ c) = (j.succAbove c).succ :=
      Fin.succ_succAbove_succ j c
    have hne : i.succAbove r₀ ≠ j.succAbove c := by
      rw [hr₀]
      exact (j.succAbove_ne c).symm
    change (arrowheadMatrix t β - μ • arrowheadMassMatrix n)
      (e.symm (Fin.succ (i.succAbove r₀))) (e.symm (j.succ.succAbove (Fin.succ c))) = 0
    rw [hsucc]
    simp [e, hne]
  have hsub_eq : (M.submatrix j.succAbove Fin.succ).det =
      ∏ r : Fin n, (t (j.succAbove r) - μ) := by
    have hdiag : M.submatrix j.succAbove Fin.succ =
        Matrix.diagonal (fun r : Fin n ↦ t (j.succAbove r) - μ) := by
      ext r c
      have hsucc : j.succ.succAbove (Fin.succ c) = (j.succAbove c).succ :=
        Fin.succ_succAbove_succ j c
      change (arrowheadMatrix t β - μ • arrowheadMassMatrix n)
        (e.symm (Fin.succ (j.succAbove r))) (e.symm (j.succ.succAbove (Fin.succ c))) = _
      rw [hsucc]
      simp only [e, Equiv.symm_symm, finSuccEquiv_succ, Matrix.sub_apply, Matrix.smul_apply,
        arrowheadMatrix_some_some, arrowheadMassMatrix_some_some, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Matrix.diagonal_apply]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hne : j.succAbove r ≠ j.succAbove c :=
          fun h ↦ hrc (Fin.succAbove_right_injective h)
        simp [hne, hrc]
    rw [hdiag, Matrix.det_diagonal]
  rw [Finset.sum_eq_single j]
  · rw [hcol0 j, mul_one, hsub_eq]
  · intro i _ hij
    rw [hsub_ne i hij, mul_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- Exact determinant identity for the generalized arrowhead pencil:
`det (arrowheadMatrix t β - μ • arrowheadMassMatrix n) =
(-1)^(n + 1) * (barycentricDenPoly t β).eval μ`. -/
theorem det_arrowheadMatrix_sub_smul {n : ℕ} (t β : Fin (n + 1) → ℂ) (μ : ℂ) :
    (arrowheadMatrix t β - μ • arrowheadMassMatrix n).det =
      (-1) ^ (n + 1) * (barycentricDenPoly t β).eval μ := by
  let e := (finSuccEquiv (n + 1)).symm
  let B := (arrowheadMatrix t β - μ • arrowheadMassMatrix n).reindex e e
  have hdetB : (arrowheadMatrix t β - μ • arrowheadMassMatrix n).det = B.det :=
    (Matrix.det_reindex_self e _).symm
  rw [hdetB, Matrix.det_succ_row_zero]
  have hzero : B 0 0 = 0 := by
    change (arrowheadMatrix t β - μ • arrowheadMassMatrix n) (e.symm 0) (e.symm 0) = 0
    simp [e]
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, hzero, zero_mul, zero_add]
  have hrow0 : ∀ j : Fin (n + 1), B 0 j.succ = β j := by
    intro j
    change (arrowheadMatrix t β - μ • arrowheadMassMatrix n) (e.symm 0) (e.symm j.succ) = β j
    simp [e]
  have hterm : ∀ j : Fin (n + 1),
      (-1 : ℂ) ^ (j.succ : ℕ) * B 0 j.succ * (B.submatrix Fin.succ j.succ.succAbove).det =
        (-1) ^ (n + 1) * (β j * ∏ r ∈ Finset.univ.erase j, (μ - t r)) := by
    intro j
    rw [hrow0 j, det_submatrix_arrowhead_succ t β μ j, Fin.val_succ, pow_succ]
    have hsign : ((-1 : ℂ) ^ (j : ℕ) * -1) * β j * ((-1 : ℂ) ^ (j : ℕ) *
        ∏ r : Fin n, (t (j.succAbove r) - μ)) =
        -(β j * ∏ r : Fin n, (t (j.succAbove r) - μ)) := by
      have hsq : (-1 : ℂ) ^ (j : ℕ) * (-1 : ℂ) ^ (j : ℕ) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      linear_combination (β j * ∏ r : Fin n, (t (j.succAbove r) - μ)) * (-hsq)
    rw [hsign]
    have hprod_flip : ∏ r : Fin n, (t (j.succAbove r) - μ) =
        (-1) ^ n * ∏ r : Fin n, (μ - t (j.succAbove r)) := by
      have hneg : ∀ r : Fin n, t (j.succAbove r) - μ = (-1) * (μ - t (j.succAbove r)) := by
        intro r; ring
      simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have hprod_erase : ∏ r : Fin n, (μ - t (j.succAbove r)) =
        ∏ r ∈ Finset.univ.erase j, (μ - t r) := by
      have huniv := Fin.univ_succAbove n j
      have herase : Finset.univ.erase j = Finset.univ.map (Fin.succAboveEmb j) := by
        rw [huniv, Finset.erase_cons]
      rw [herase, Finset.prod_map]
      rfl
    rw [hprod_flip, hprod_erase, pow_succ]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [barycentricDenPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.eval_X]

/-- Spectral characterization of zeros of `barycentricDen`: for `μ ∉ Set.range t`,
`barycentricDen t β μ = 0` if and only if `μ` is a generalized eigenvalue of
`(arrowheadMatrix t β, arrowheadMassMatrix n)`. -/
theorem det_arrowheadMatrix_sub_smul_eq_zero_iff {n : ℕ} {t β : Fin (n + 1) → ℂ} {μ : ℂ}
    (hμ : μ ∉ Set.range t) :
    (arrowheadMatrix t β - μ • arrowheadMassMatrix n).det = 0 ↔ barycentricDen t β μ = 0 := by
  rw [det_arrowheadMatrix_sub_smul, eval_barycentricDenPoly_eq t β hμ]
  have hsign : (-1 : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hnodal : ∏ j, (μ - t j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr fun h ↦ hμ ⟨j, h.symm⟩
  simp [hsign, hnodal]

/-- Spectral characterization of zeros of `barycentricNum`: for `μ ∉ Set.range t`,
`barycentricNum t f β μ = 0` if and only if `μ` is a generalized eigenvalue of
`(arrowheadMatrix t (fun k ↦ f k * β k), arrowheadMassMatrix n)`. -/
theorem det_arrowheadMatrix_mul_sub_smul_eq_zero_iff {n : ℕ} {t f β : Fin (n + 1) → ℂ} {μ : ℂ}
    (hμ : μ ∉ Set.range t) :
    (arrowheadMatrix t (fun k ↦ f k * β k) - μ • arrowheadMassMatrix n).det = 0 ↔
      barycentricNum t f β μ = 0 := by
  rw [det_arrowheadMatrix_sub_smul_eq_zero_iff hμ]
  have heq : barycentricDen t (fun k ↦ f k * β k) μ = barycentricNum t f β μ := by
    simp only [barycentricDen_def, barycentricNum_def]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]

end Arrowhead

/-! ### Schneider--Werner Barycentric Derivative Formulas -/

section Derivative

private lemma hasDerivAt_barycentricSum {n : ℕ} (t g : Fin (n + 1) → ℂ) {z : ℂ}
    (hz : ∀ k, z ≠ t k) :
    HasDerivAt (fun w ↦ ∑ k, g k / (w - t k)) (-(∑ k, g k / (z - t k) ^ 2)) z := by
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
      HasDerivAt (fun w ↦ g k / (w - t k)) (-g k / (z - t k) ^ 2) z := by
    intro k _
    have hsub : HasDerivAt (fun w : ℂ ↦ w - t k) 1 z := by
      have h := (hasDerivAt_id z).sub_const (t k)
      simpa only [id_eq, sub_zero] using h
    have hdiv := (hasDerivAt_const z (g k)).div hsub (sub_ne_zero.mpr (hz k))
    convert hdiv using 1
    simp only [zero_mul, mul_one, zero_sub]
  simpa [Finset.sum_neg_distrib, neg_div] using HasDerivAt.fun_sum hterm

private lemma eventuallyEq_barycentricEval_nhds {n : ℕ} (t f β : Fin (n + 1) → ℂ) {z : ℂ}
    (hz : z ∉ Set.range t) :
    barycentricEval t f β =ᶠ[𝓝 z] fun w ↦ barycentricNum t f β w / barycentricDen t β w := by
  have hmem : ∀ᶠ w in 𝓝 z, ∀ k, w ≠ t k :=
    eventually_all.mpr fun k ↦ isOpen_ne.mem_nhds fun h ↦ hz ⟨k, h.symm⟩
  filter_upwards [hmem] with w hw
  exact barycentricEval_of_forall_ne hw

/-- Schneider--Werner derivative formula away from the support nodes: at any `z ∉ Set.range t`
where `barycentricDen t β z ≠ 0`, `barycentricEval t f β` is complex-differentiable with
derivative `(∑ k, β k * (barycentricEval t f β z - f k) / (z - t k) ^ 2) / barycentricDen t β z`. -/
theorem hasDerivAt_barycentricEval_of_ne {n : ℕ} {t f β : Fin (n + 1) → ℂ} {z : ℂ}
    (hz : z ∉ Set.range t) (hden : barycentricDen t β z ≠ 0) :
    HasDerivAt (barycentricEval t f β)
      ((∑ k, β k * (barycentricEval t f β z - f k) / (z - t k) ^ 2) / barycentricDen t β z) z := by
  have hz' : ∀ k, z ≠ t k := fun k hk ↦ hz ⟨k, hk.symm⟩
  have hN : HasDerivAt (barycentricNum t f β) (-(∑ k, β k * f k / (z - t k) ^ 2)) z :=
    hasDerivAt_barycentricSum t (fun k ↦ β k * f k) hz'
  have hD : HasDerivAt (barycentricDen t β) (-(∑ k, β k / (z - t k) ^ 2)) z :=
    hasDerivAt_barycentricSum t β hz'
  have hdiv : HasDerivAt (fun w ↦ barycentricNum t f β w / barycentricDen t β w)
      ((-(∑ k, β k * f k / (z - t k) ^ 2) * barycentricDen t β z -
        barycentricNum t f β z * -(∑ k, β k / (z - t k) ^ 2)) / barycentricDen t β z ^ 2) z :=
    hN.div hD hden
  have hval : barycentricEval t f β z = barycentricNum t f β z / barycentricDen t β z :=
    barycentricEval_of_forall_ne hz'
  have hderiv_eq :
      (-(∑ k, β k * f k / (z - t k) ^ 2) * barycentricDen t β z -
        barycentricNum t f β z * -(∑ k, β k / (z - t k) ^ 2)) / barycentricDen t β z ^ 2 =
      (∑ k, β k * (barycentricEval t f β z - f k) / (z - t k) ^ 2) / barycentricDen t β z := by
    rw [hval]
    have hsum :
        -(∑ k, β k * f k / (z - t k) ^ 2) +
          (barycentricNum t f β z / barycentricDen t β z) * (∑ k, β k / (z - t k) ^ 2) =
        ∑ k, β k * (barycentricNum t f β z / barycentricDen t β z - f k) / (z - t k) ^ 2 := by
      rw [Finset.mul_sum, add_comm, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    calc
      (-(∑ k, β k * f k / (z - t k) ^ 2) * barycentricDen t β z -
          barycentricNum t f β z * -(∑ k, β k / (z - t k) ^ 2)) / barycentricDen t β z ^ 2
          = (-(∑ k, β k * f k / (z - t k) ^ 2) +
              (barycentricNum t f β z / barycentricDen t β z) * (∑ k, β k / (z - t k) ^ 2)) /
              barycentricDen t β z := by
            field_simp [hden]
            ring
      _ = (∑ k, β k * (barycentricNum t f β z / barycentricDen t β z - f k) / (z - t k) ^ 2) /
            barycentricDen t β z := by rw [hsum]
  rw [hderiv_eq] at hdiv
  exact hdiv.congr_of_eventuallyEq (eventuallyEq_barycentricEval_nhds t f β hz)

/-- Schneider--Werner derivative formula at a support node: if `t` is injective and `β j ≠ 0`,
then `barycentricEval t f β` is complex-differentiable at `t j` with derivative
`-(∑ k ∈ Finset.univ.erase j, β k * (f j - f k) / (t j - t k)) / β j`. -/
theorem hasDerivAt_barycentricEval_support {n : ℕ} {t f β : Fin (n + 1) → ℂ}
    (ht : Function.Injective t) {j : Fin (n + 1)} (hβ : β j ≠ 0) :
    HasDerivAt (barycentricEval t f β)
      (-(∑ k ∈ Finset.univ.erase j, β k * (f j - f k) / (t j - t k)) / β j) (t j) := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hnum_tend : Tendsto (fun z ↦ ∑ k ∈ Finset.univ.erase j, β k * (f k - f j) / (z - t k))
      (𝓝[≠] (t j)) (𝓝 (∑ k ∈ Finset.univ.erase j, β k * (f k - f j) / (t j - t k))) := by
    refine Tendsto.mono_left (tendsto_finsetSum _ fun k hk ↦ ?_) nhdsWithin_le_nhds
    have hne : t j - t k ≠ 0 := sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase hk)).symm
    exact tendsto_const_nhds.div (tendsto_id.sub tendsto_const_nhds) hne
  have hden_tend : Tendsto (fun z ↦ β j +
      (z - t j) * ∑ k ∈ Finset.univ.erase j, β k / (z - t k))
      (𝓝[≠] (t j)) (𝓝 (β j)) :=
    (tendsto_sub_mul_sum_div_erase ht β j).mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun z ↦
      (∑ k ∈ Finset.univ.erase j, β k * (f k - f j) / (z - t k)) /
      (β j + (z - t j) * ∑ k ∈ Finset.univ.erase j, β k / (z - t k)))
      (𝓝[≠] (t j))
      (𝓝 ((∑ k ∈ Finset.univ.erase j, β k * (f k - f j) / (t j - t k)) / β j)) :=
    hnum_tend.div hden_tend hβ
  have hlim_eq :
      (∑ k ∈ Finset.univ.erase j, β k * (f k - f j) / (t j - t k)) / β j =
        -(∑ k ∈ Finset.univ.erase j, β k * (f j - f k) / (t j - t k)) / β j := by
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlim_eq] at hdiv
  have hden_ne : ∀ᶠ z in 𝓝[≠] (t j),
      β j + (z - t j) * ∑ k ∈ Finset.univ.erase j, β k / (z - t k) ≠ 0 :=
    hden_tend.eventually (isOpen_ne.mem_nhds hβ)
  refine hdiv.congr' ?_
  filter_upwards [eventually_forall_ne_nhdsNE ht j, eventually_mem_nhdsWithin, hden_ne]
    with z hz hzj hprod_ne
  have hsub_mul : (z - t j) * barycentricDen t β z =
      β j + (z - t j) * ∑ k ∈ Finset.univ.erase j, β k / (z - t k) :=
    sub_mul_sum_div_eq t β j hzj
  have hD_ne : barycentricDen t β z ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hsub_mul
    exact hprod_ne hsub_mul.symm
  have hN_sub : barycentricNum t f β z - f j * barycentricDen t β z =
      ∑ k ∈ Finset.univ.erase j, β k * (f k - f j) / (z - t k) := by
    rw [barycentricNum_def, barycentricDen_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hj0 : β j * f j / (z - t j) - f j * (β j / (z - t j)) = 0 := by ring
    rw [hj0, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [slope_def_field, barycentricEval_support ht hβ, barycentricEval_of_forall_ne hz, ← hsub_mul,
    ← hN_sub]
  field_simp [hD_ne, sub_ne_zero.mpr hzj]

end Derivative

end Complex
