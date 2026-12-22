module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Wishart.Inverse.Basic

import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.InverseGamma.Moments
import TauCeti.Probability.Distributions.Wishart.Bartlett
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Second-Order Moments of the Standard Inverse-Wishart Distribution

Under standard Lean axioms, this module establishes the exact second-order entry moments,
diagonal-entry variances and covariances, trace variance, and expected squared Frobenius norm
(expected trace of the square) of the standard real inverse-Wishart distribution
`TauCeti.Probability.inverseWishartMeasure n (1 : Matrix (Fin p) (Fin p) ℝ)` for real degrees of
freedom `n` satisfying `(p : ℝ) + 3 < n`, together with their transport to the inverse of a
standard nonsingular Wishart matrix `TauCeti.Probability.nonsingularWishartMeasure n 1`.

The diagonal second moment and variance follow directly from the inverse-gamma diagonal marginal
`TauCeti.Probability.map_coe_apply_inverseWishartMeasure_one`. For distinct indices `i ≠ j`,
orthogonal permutation congruence moves `(i, j)` to the last two indices of a `(q + 2) × (q + 2)`
matrix, where the inverse of the Bartlett lower-triangular Cholesky factor `L` reduces the
bottom-right `2 × 2` block of `(L * Lᵀ)⁻¹` to rational functions of three mutually independent
Bartlett coordinates.

## Main declarations

* `ProbabilityTheory.integrable_sq_diag_inverseWishartMeasure_one`,
  `ProbabilityTheory.integral_sq_diag_inverseWishartMeasure_one`,
  `ProbabilityTheory.variance_diag_inverseWishartMeasure_one`: square integrability, second moment
  `((n - p - 1) * (n - p - 3))⁻¹`, and variance `2 / ((n - p - 1) ^ 2 * (n - p - 3))` of each
  diagonal entry.
* `ProbabilityTheory.integrable_sq_offDiag_inverseWishartMeasure_one`,
  `ProbabilityTheory.integral_sq_offDiag_inverseWishartMeasure_one`: square integrability and
  second moment `((n - p) * (n - p - 1) * (n - p - 3))⁻¹` of each off-diagonal entry.
* `ProbabilityTheory.integrable_mul_diag_inverseWishartMeasure_one`,
  `ProbabilityTheory.integral_mul_diag_inverseWishartMeasure_one`,
  `ProbabilityTheory.covariance_diag_inverseWishartMeasure_one`: cross-diagonal product
  expectation `(n - p - 2) / ((n - p) * (n - p - 1) * (n - p - 3))` and covariance
  `2 / ((n - p) * (n - p - 1) ^ 2 * (n - p - 3))`.
* `ProbabilityTheory.memLp_two_trace_inverseWishartMeasure_one`,
  `ProbabilityTheory.variance_trace_inverseWishartMeasure_one`: `L²` membership and exact variance
  of the trace.
* `ProbabilityTheory.integrable_trace_sq_inverseWishartMeasure_one`,
  `ProbabilityTheory.integral_trace_sq_inverseWishartMeasure_one`: integrability and exact
  expectation `p * (n - 1) / ((n - p) * (n - p - 1) * (n - p - 3))` of `tr(B²)`.
* `ProbabilityTheory.memLp_two_trace_inv_nonsingularWishartMeasure_one`,
  `ProbabilityTheory.variance_trace_inv_nonsingularWishartMeasure_one`,
  `ProbabilityTheory.integrable_trace_inv_sq_nonsingularWishartMeasure_one`,
  `ProbabilityTheory.integral_trace_inv_sq_nonsingularWishartMeasure_one`: transported versions
  for `W ↦ W⁻¹` under `TauCeti.Probability.nonsingularWishartMeasure n 1`.
* `ProbabilityTheory.inverseWishartMeasure_one_two_six_second_moments`: concrete non-degenerate
  verification at `p = 2` and `n = 6`.

## References

* Christian E. Häggblom, *Gaussian Critical-Threshold Instability in Real Phase Retrieval*,
  arXiv:2609.28198 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory TauCeti TauCeti.Probability

open scoped ENNReal Matrix

namespace ProbabilityTheory

variable {p : ℕ} {n : ℝ}

/-! ### Diagonal entry second moments and variance -/

/-- Each diagonal entry of a standard inverse-Wishart matrix is square-integrable when
`(p : ℝ) + 3 < n`. -/
theorem integrable_sq_diag_inverseWishartMeasure_one (hn : (p : ℝ) + 3 < n) (i : Fin p) :
    Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ((B : Matrix (Fin p) (Fin p) ℝ) i i) ^ 2) (inverseWishartMeasure n 1) := by
  have hmap := map_coe_apply_inverseWishartMeasure_one (by linarith : (p : ℝ) - 1 < n) i
  have hint : Integrable (fun x : ℝ ↦ x ^ 2)
      (inverseGammaMeasure ((n - (p : ℝ) + 1) / 2) (1 / 2)) :=
    (integrable_pow_inverseGammaMeasure_iff (by linarith) (by norm_num) 2).2 (by
      norm_num
      linarith)
  rw [← hmap] at hint
  exact (integrable_map_measure (by fun_prop)
    (selfAdjoint.measurable_coe_apply i i).aemeasurable).1 hint

/-- Each diagonal entry of a standard inverse-Wishart matrix lies in `L²` when
`(p : ℝ) + 3 < n`. -/
private theorem memLp_two_diag_inverseWishartMeasure_one (hn : (p : ℝ) + 3 < n) (i : Fin p) :
    MemLp (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (B : Matrix (Fin p) (Fin p) ℝ) i i) 2 (inverseWishartMeasure n 1) :=
  (memLp_two_iff_integrable_sq (selfAdjoint.measurable_coe_apply i i).aestronglyMeasurable).2
    (integrable_sq_diag_inverseWishartMeasure_one hn i)

/-- The mean of a diagonal entry of a standard inverse-Wishart matrix is `(n - p - 1)⁻¹`. -/
private theorem integral_diag_inverseWishartMeasure_one (hn : (p : ℝ) + 1 < n) (i : Fin p) :
    ∫ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
      (B : Matrix (Fin p) (Fin p) ℝ) i i ∂inverseWishartMeasure n 1 =
      (n - (p : ℝ) - 1)⁻¹ := by
  have h := integral_map (μ := inverseWishartMeasure n (1 : Matrix (Fin p) (Fin p) ℝ))
    (φ := fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (B : Matrix (Fin p) (Fin p) ℝ) i i)
    (f := id) (selfAdjoint.measurable_coe_apply i i).aemeasurable aestronglyMeasurable_id
  rw [map_coe_apply_inverseWishartMeasure_one (by linarith : (p : ℝ) - 1 < n) i] at h
  simp only [id_eq] at h
  rw [← h, integral_id_inverseGammaMeasure (by norm_num) (by linarith)]
  have hne : n - (p : ℝ) - 1 ≠ 0 := by linarith
  have hshape : (n - (p : ℝ) + 1) / 2 - 1 = (n - (p : ℝ) - 1) / 2 := by ring
  rw [hshape]
  field_simp

/-- **Second raw moment of a diagonal entry of a standard inverse-Wishart matrix:**
for `(p : ℝ) + 3 < n`, `E[(B i i)²] = 1 / ((n - p - 1) * (n - p - 3))`. -/
theorem integral_sq_diag_inverseWishartMeasure_one (hn : (p : ℝ) + 3 < n) (i : Fin p) :
    ∫ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
      ((B : Matrix (Fin p) (Fin p) ℝ) i i) ^ 2 ∂inverseWishartMeasure n 1 =
      1 / ((n - (p : ℝ) - 1) * (n - (p : ℝ) - 3)) := by
  have h := integral_map (μ := inverseWishartMeasure n (1 : Matrix (Fin p) (Fin p) ℝ))
    (φ := fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (B : Matrix (Fin p) (Fin p) ℝ) i i)
    (f := fun x : ℝ ↦ x ^ 2) (selfAdjoint.measurable_coe_apply i i).aemeasurable (by fun_prop)
  rw [map_coe_apply_inverseWishartMeasure_one (by linarith : (p : ℝ) - 1 < n) i] at h
  rw [← h, integral_sq_inverseGammaMeasure (by norm_num) (by linarith)]
  have h1 : n - (p : ℝ) - 1 ≠ 0 := by linarith
  have h3 : n - (p : ℝ) - 3 ≠ 0 := by linarith
  have ha1 : (n - (p : ℝ) + 1) / 2 - 1 = (n - (p : ℝ) - 1) / 2 := by ring
  have ha2 : (n - (p : ℝ) + 1) / 2 - 2 = (n - (p : ℝ) - 3) / 2 := by ring
  rw [ha1, ha2]
  field_simp

/-- **Variance of a diagonal entry of a standard inverse-Wishart matrix:**
for `(p : ℝ) + 3 < n`, `Var[B i i] = 2 / ((n - p - 1)² * (n - p - 3))`. -/
theorem variance_diag_inverseWishartMeasure_one (hn : (p : ℝ) + 3 < n) (i : Fin p) :
    Var[fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (B : Matrix (Fin p) (Fin p) ℝ) i i; inverseWishartMeasure n 1] =
      2 / ((n - (p : ℝ) - 1) ^ 2 * (n - (p : ℝ) - 3)) := by
  have h := variance_map (μ := inverseWishartMeasure n (1 : Matrix (Fin p) (Fin p) ℝ))
    (Y := fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (B : Matrix (Fin p) (Fin p) ℝ) i i)
    (X := id) aemeasurable_id (selfAdjoint.measurable_coe_apply i i).aemeasurable
  rw [map_coe_apply_inverseWishartMeasure_one (by linarith : (p : ℝ) - 1 < n) i,
    variance_id_inverseGammaMeasure (by norm_num) (by linarith)] at h
  simp only [Function.id_comp] at h
  rw [← h]
  have h1 : n - (p : ℝ) - 1 ≠ 0 := by linarith
  have h3 : n - (p : ℝ) - 3 ≠ 0 := by linarith
  have ha1 : (n - (p : ℝ) + 1) / 2 - 1 = (n - (p : ℝ) - 1) / 2 := by ring
  have ha2 : (n - (p : ℝ) + 1) / 2 - 2 = (n - (p : ℝ) - 3) / 2 := by ring
  rw [ha1, ha2]
  field_simp

/-! ### Orthogonal congruence and bottom-right `2 × 2` Bartlett block -/

/-- Orthogonal congruence preserves the standard inverse-Wishart law. -/
private theorem map_symmetricCongruence_inverseWishartMeasure_one
    {C : Matrix.GeneralLinearGroup (Fin p) ℝ}
    (hC : (C : Matrix (Fin p) (Fin p) ℝ) * (C : Matrix (Fin p) (Fin p) ℝ)ᵀ = 1) :
    (inverseWishartMeasure n (1 : Matrix (Fin p) (Fin p) ℝ)).map
        (Matrix.GeneralLinearGroup.symmetricCongruence C) =
      inverseWishartMeasure n (1 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [map_symmetricCongruence_inverseWishartMeasure, Matrix.mul_one, hC]

/-- Swap congruence permutes both row and column indices of a symmetric matrix. -/
private theorem coe_symmetricCongruence_swap_apply (u v r s : Fin p)
    (B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    (Matrix.GeneralLinearGroup.symmetricCongruence (Matrix.GeneralLinearGroup.swap ℝ u v) B :
      Matrix (Fin p) (Fin p) ℝ) r s =
      (B : Matrix (Fin p) (Fin p) ℝ) (Equiv.swap u v r) (Equiv.swap u v s) := by
  rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply,
    Matrix.GeneralLinearGroup.val_swap, Matrix.transpose_swap, Matrix.swap,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp

/-- A swap matrix is orthogonal. -/
private theorem swap_mul_transpose (u v : Fin p) :
    (Matrix.GeneralLinearGroup.swap ℝ u v : Matrix (Fin p) (Fin p) ℝ) *
      (Matrix.GeneralLinearGroup.swap ℝ u v : Matrix (Fin p) (Fin p) ℝ)ᵀ = 1 := by
  rw [Matrix.GeneralLinearGroup.val_swap, Matrix.transpose_swap]
  exact Matrix.swap_mul_self u v

/-- A composite of two swap congruences mapping the penultimate and last indices `(a, b)` of
`Fin (q + 2)` to an arbitrary pair of distinct indices `(i, j)`. -/
private def pairSwapMap {q : ℕ} (i j : Fin (q + 2)) :
    selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) →
      selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) :=
  let a : Fin (q + 2) := Fin.castSucc (Fin.last q)
  let b : Fin (q + 2) := Fin.last (q + 1)
  Matrix.GeneralLinearGroup.symmetricCongruence (Matrix.GeneralLinearGroup.swap ℝ a i) ∘
    Matrix.GeneralLinearGroup.symmetricCongruence
      (Matrix.GeneralLinearGroup.swap ℝ (Equiv.swap a i b) j)

private theorem measurable_pairSwapMap {q : ℕ} (i j : Fin (q + 2)) :
    Measurable (pairSwapMap i j) := by
  unfold pairSwapMap
  exact (Matrix.GeneralLinearGroup.symmetricCongruence _).continuous.measurable.comp
    (Matrix.GeneralLinearGroup.symmetricCongruence _).continuous.measurable

private theorem map_pairSwapMap_inverseWishartMeasure_one {q : ℕ} (n : ℝ) (i j : Fin (q + 2)) :
    (inverseWishartMeasure n (1 : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ)).map
        (pairSwapMap i j) =
      inverseWishartMeasure n (1 : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) := by
  unfold pairSwapMap
  rw [← Measure.map_map
    (Matrix.GeneralLinearGroup.symmetricCongruence _).continuous.measurable
    (Matrix.GeneralLinearGroup.symmetricCongruence _).continuous.measurable,
    map_symmetricCongruence_inverseWishartMeasure_one (swap_mul_transpose _ _),
    map_symmetricCongruence_inverseWishartMeasure_one (swap_mul_transpose _ _)]

private theorem pairSwapMap_apply_penult_last {q : ℕ} {i j : Fin (q + 2)} (hij : i ≠ j)
    (B : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ)) :
    ((pairSwapMap i j B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ)
        (Fin.castSucc (Fin.last q)) (Fin.castSucc (Fin.last q)) =
        (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) i i) ∧
      ((pairSwapMap i j B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ)
        (Fin.last (q + 1)) (Fin.last (q + 1)) =
        (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) j j) ∧
      ((pairSwapMap i j B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ)
        (Fin.castSucc (Fin.last q)) (Fin.last (q + 1)) =
        (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) i j) := by
  set a : Fin (q + 2) := Fin.castSucc (Fin.last q)
  set b : Fin (q + 2) := Fin.last (q + 1)
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    simp [a, b] at hv
  have hbi : Equiv.swap a i b ≠ i := by
    intro h
    have h1 : Equiv.swap a i b = Equiv.swap a i a := by rw [h, Equiv.swap_apply_left]
    exact hab ((Equiv.swap a i).injective h1).symm
  have ha_eval : Equiv.swap (Equiv.swap a i b) j (Equiv.swap a i a) = i := by
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbi.symm hij]
  have hb_eval : Equiv.swap (Equiv.swap a i b) j (Equiv.swap a i b) = j :=
    Equiv.swap_apply_left _ _
  refine ⟨?_, ?_, ?_⟩
  · change (Matrix.GeneralLinearGroup.symmetricCongruence (Matrix.GeneralLinearGroup.swap ℝ a i)
      (Matrix.GeneralLinearGroup.symmetricCongruence
        (Matrix.GeneralLinearGroup.swap ℝ (Equiv.swap a i b) j) B) :
      Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) a a = _
    rw [coe_symmetricCongruence_swap_apply, coe_symmetricCongruence_swap_apply, ha_eval]
  · change (Matrix.GeneralLinearGroup.symmetricCongruence (Matrix.GeneralLinearGroup.swap ℝ a i)
      (Matrix.GeneralLinearGroup.symmetricCongruence
        (Matrix.GeneralLinearGroup.swap ℝ (Equiv.swap a i b) j) B) :
      Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) b b = _
    rw [coe_symmetricCongruence_swap_apply, coe_symmetricCongruence_swap_apply, hb_eval]
  · change (Matrix.GeneralLinearGroup.symmetricCongruence (Matrix.GeneralLinearGroup.swap ℝ a i)
      (Matrix.GeneralLinearGroup.symmetricCongruence
        (Matrix.GeneralLinearGroup.swap ℝ (Equiv.swap a i b) j) B) :
      Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) a b = _
    rw [coe_symmetricCongruence_swap_apply, coe_symmetricCongruence_swap_apply, ha_eval, hb_eval]

/-- Explicit formulas for the bottom-right `2 × 2` block of the inverse Gram matrix
`(L * Lᵀ)⁻¹` of a lower-triangular matrix `L` with positive diagonal. -/
private theorem inv_coe_lowerTriangleGram_bottomRight {q : ℕ} {x : lowerTriangle (q + 2) → ℝ}
    (hx : x ∈ posDiagLowerRegion (q + 2)) :
    let a : Fin (q + 2) := Fin.castSucc (Fin.last q)
    let b : Fin (q + 2) := Fin.last (q + 1)
    let ia : lowerTriangle (q + 2) := ⟨(a, a), le_rfl⟩
    let iba : lowerTriangle (q + 2) := ⟨(b, a), by change a.val ≤ b.val; simp [a, b]⟩
    let ib : lowerTriangle (q + 2) := ⟨(b, b), le_rfl⟩
    let G := (lowerTriangleGram (q + 2) x : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ)⁻¹
    (G a b) ^ 2 = x iba ^ 2 * (x ia ^ 2)⁻¹ * ((x ib ^ 2)⁻¹) ^ 2 ∧
      G a a * G b b =
        (x ia ^ 2)⁻¹ * (x ib ^ 2)⁻¹ + x iba ^ 2 * (x ia ^ 2)⁻¹ * ((x ib ^ 2)⁻¹) ^ 2 := by
  intro a b ia iba ib G
  set L := lowerTriangleMatrix (q + 2) x with hLdef
  have htri : L.IsLowerTriangular := isLowerTriangular_lowerTriangleMatrix x
  have hdiag : ∀ k : Fin (q + 2), L k k = x ⟨(k, k), le_rfl⟩ :=
    fun k ↦ lowerTriangleMatrix_apply_of_le x le_rfl
  have hLaa : L a a = x ia := hdiag a
  have hLbb : L b b = x ib := hdiag b
  have hba_le : a ≤ b := by
    change a.val ≤ b.val
    simp [a, b]
  have hLba : L b a = x iba := lowerTriangleMatrix_apply_of_le x hba_le
  have hpos : ∀ k : Fin (q + 2), 0 < L k k := fun k ↦ by
    rw [hdiag k]
    exact (mem_posDiagLowerRegion _).1 hx k
  have hdet : IsUnit L.det := by
    rw [Matrix.det_of_isLowerTriangular L htri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun k _ ↦ (hpos k).ne'
  have hinvtri : L⁻¹.IsLowerTriangular := by
    have : Invertible L := Matrix.invertibleOfIsUnitDet L hdet
    exact Matrix.blockTriangular_inv_of_blockTriangular htri
  have hinvdiag : ∀ k : Fin (q + 2), L⁻¹ k k = (L k k)⁻¹ := by
    intro k
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul L hdet) k) k
    rw [Matrix.mul_apply_diag_of_isLowerTriangular hinvtri htri, Matrix.one_apply_eq] at h
    have hne : L k k ≠ 0 := (hpos k).ne'
    field_simp
    exact h
  have hab_ne : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    simp [a, b] at hv
  have hba_ne : b ≠ a := hab_ne.symm
  have hmem_ab : ∀ k : Fin (q + 2), k ≠ a → k ≠ b → k < a := by
    intro k hka hkb
    change k.val < a.val
    have hka' : k.val ≠ q := fun hv ↦ hka (Fin.ext (by simpa [a] using hv))
    have hkb' : k.val ≠ q + 1 := fun hv ↦ hkb (Fin.ext (by simpa [b] using hv))
    have hklt : k.val < q + 2 := k.isLt
    simp only [a, Fin.val_castSucc, Fin.val_last]
    omega
  have ha0 : x ia ≠ 0 := by simpa [hLaa] using (hpos a).ne'
  have hb0 : x ib ≠ 0 := by simpa [hLbb] using (hpos b).ne'
  have hinvba : L⁻¹ b a = -L b a / (L a a * L b b) := by
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul L hdet) b) a
    rw [Matrix.mul_apply, Matrix.one_apply_ne hba_ne] at h
    have hsum : ∑ k : Fin (q + 2), L⁻¹ b k * L k a =
        L⁻¹ b a * L a a + L⁻¹ b b * L b a := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hba_ne, Finset.mem_univ b⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase a).erase b, L⁻¹ b k * L k a = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkb : k ≠ b := (Finset.mem_erase.1 hk).1
        have hka : k ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
        have hklt : k < a := hmem_ab k hka hkb
        rw [htri (by simpa using hklt), mul_zero]
      rw [hrest, add_zero]
    rw [hsum, hinvdiag b] at h
    have ha0' : L a a ≠ 0 := (hpos a).ne'
    have hb0' : L b b ≠ 0 := (hpos b).ne'
    field_simp [ha0', hb0'] at h ⊢
    linarith
  have hgram : G = L⁻¹ᵀ * L⁻¹ := by
    dsimp only [G]
    rw [coe_lowerTriangleGram, ← hLdef, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv]
  have hGbb : G b b = (x ib ^ 2)⁻¹ := by
    rw [hgram, Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [Matrix.transpose_apply, hinvdiag b, hLbb]
      ring
    · intro k _ hkb
      have hklt : k < b := lt_of_le_of_ne (Fin.le_last k) hkb
      rw [hinvtri (by simpa using hklt), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hGab : G a b = -x iba / (x ia * x ib ^ 2) := by
    rw [hgram, Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [Matrix.transpose_apply, hinvba, hinvdiag b, hLaa, hLbb, hLba]
      field_simp [ha0, hb0]
    · intro k _ hkb
      have hklt : k < b := lt_of_le_of_ne (Fin.le_last k) hkb
      rw [hinvtri (by simpa using hklt), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hGaa : G a a = (x ia ^ 2)⁻¹ + x iba ^ 2 / (x ia ^ 2 * x ib ^ 2) := by
    rw [hgram, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hba_ne, Finset.mem_univ b⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase a).erase b, L⁻¹ᵀ a k * L⁻¹ k a = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkb : k ≠ b := (Finset.mem_erase.1 hk).1
      have hka : k ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
      have hklt : k < a := hmem_ab k hka hkb
      rw [hinvtri (by simpa using hklt), mul_zero]
    rw [hrest, add_zero, Matrix.transpose_apply, Matrix.transpose_apply,
      hinvdiag a, hinvba, hLaa, hLbb, hLba]
    field_simp [ha0, hb0]
  constructor
  · rw [hGab]
    field_simp [ha0, hb0]
  · rw [hGaa, hGbb]
    field_simp [ha0, hb0]

/-! ### Product-measure integration for two and three distinct coordinates -/

/-- Integrability of a product of two univariate functions of distinct coordinates under a product
of probability measures. -/
private theorem integrable_pi_mul_two {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ k, IsProbabilityMeasure (μ k)]
    {i j : ι} (hij : i ≠ j) {f g : ℝ → ℝ}
    (hf : Integrable f (μ i)) (hg : Integrable g (μ j)) :
    Integrable (fun x : ι → ℝ ↦ f (x i) * g (x j)) (Measure.pi μ) := by
  classical
  let F : ι → ℝ → ℝ := fun k t ↦ if k = i then f t else if k = j then g t else 1
  have hF : ∀ k, Integrable (F k) (μ k) := by
    intro k
    dsimp only [F]
    split_ifs with h1 h2
    · subst h1; exact hf
    · subst h2; exact hg
    · exact integrable_const 1
  have hprod : (fun x : ι → ℝ ↦ ∏ k, F k (x k)) = fun x ↦ f (x i) * g (x j) := by
    funext x
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, F k (x k) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
      have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
      simp [F, hki, hkj]
    simp [F, hij.symm, hrest]
  rw [← hprod]
  exact Integrable.fintype_prod hF

/-- Integral of a product of two univariate functions of distinct coordinates under a product of
probability measures. -/
private theorem integral_pi_mul_two {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ k, IsProbabilityMeasure (μ k)]
    {i j : ι} (hij : i ≠ j) (f g : ℝ → ℝ) :
    ∫ x : ι → ℝ, f (x i) * g (x j) ∂Measure.pi μ =
      (∫ t, f t ∂μ i) * (∫ t, g t ∂μ j) := by
  classical
  let F : ι → ℝ → ℝ := fun k t ↦ if k = i then f t else if k = j then g t else 1
  have hprod : (fun x : ι → ℝ ↦ ∏ k, F k (x k)) = fun x ↦ f (x i) * g (x j) := by
    funext x
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, F k (x k) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
      have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
      simp [F, hki, hkj]
    simp [F, hij.symm, hrest]
  rw [← hprod, integral_fintype_prod_eq_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, ∫ t, F k t ∂μ k = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
    have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
    simp [F, hki, hkj]
  simp [F, hij.symm, hrest]

/-- Integrability of a product of three univariate functions of pairwise distinct coordinates under
a product of probability measures. -/
private theorem integrable_pi_mul_three {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ l, IsProbabilityMeasure (μ l)]
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {f g h : ℝ → ℝ}
    (hf : Integrable f (μ i)) (hg : Integrable g (μ j)) (hh : Integrable h (μ k)) :
    Integrable (fun x : ι → ℝ ↦ f (x i) * g (x j) * h (x k)) (Measure.pi μ) := by
  classical
  let F : ι → ℝ → ℝ := fun l t ↦
    if l = i then f t else if l = j then g t else if l = k then h t else 1
  have hF : ∀ l, Integrable (F l) (μ l) := by
    intro l
    dsimp only [F]
    split_ifs with h1 h2 h3
    · subst h1; exact hf
    · subst h2; exact hg
    · subst h3; exact hh
    · exact integrable_const 1
  have hprod : (fun x : ι → ℝ ↦ ∏ l, F l (x l)) = fun x ↦ f (x i) * g (x j) * h (x k) := by
    funext x
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2
        ⟨hjk.symm, Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ k⟩⟩)]
    have hrest : ∏ l ∈ ((Finset.univ.erase i).erase j).erase k, F l (x l) = 1 := by
      refine Finset.prod_eq_one fun l hl ↦ ?_
      have hlk : l ≠ k := (Finset.mem_erase.1 hl).1
      have hlj : l ≠ j := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
      have hli : l ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).2).1
      simp [F, hli, hlj, hlk]
    simp [F, hij.symm, hik.symm, hjk.symm, hrest, mul_assoc]
  rw [← hprod]
  exact Integrable.fintype_prod hF

/-- Integral of a product of three univariate functions of pairwise distinct coordinates under a
product of probability measures. -/
private theorem integral_pi_mul_three {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ l, IsProbabilityMeasure (μ l)]
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f g h : ℝ → ℝ) :
    ∫ x : ι → ℝ, f (x i) * g (x j) * h (x k) ∂Measure.pi μ =
      (∫ t, f t ∂μ i) * (∫ t, g t ∂μ j) * (∫ t, h t ∂μ k) := by
  classical
  let F : ι → ℝ → ℝ := fun l t ↦
    if l = i then f t else if l = j then g t else if l = k then h t else 1
  have hprod : (fun x : ι → ℝ ↦ ∏ l, F l (x l)) = fun x ↦ f (x i) * g (x j) * h (x k) := by
    funext x
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2
        ⟨hjk.symm, Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ k⟩⟩)]
    have hrest : ∏ l ∈ ((Finset.univ.erase i).erase j).erase k, F l (x l) = 1 := by
      refine Finset.prod_eq_one fun l hl ↦ ?_
      have hlk : l ≠ k := (Finset.mem_erase.1 hl).1
      have hlj : l ≠ j := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
      have hli : l ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).2).1
      simp [F, hli, hlj, hlk]
    simp [F, hij.symm, hik.symm, hjk.symm, hrest, mul_assoc]
  rw [← hprod, integral_fintype_prod_eq_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2
      ⟨hjk.symm, Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ k⟩⟩)]
  have hrest : ∏ l ∈ ((Finset.univ.erase i).erase j).erase k, ∫ t, F l t ∂μ l = 1 := by
    refine Finset.prod_eq_one fun l hl ↦ ?_
    have hlk : l ≠ k := (Finset.mem_erase.1 hl).1
    have hlj : l ≠ j := (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1
    have hli : l ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).2).1
    simp [F, hli, hlj, hlk]
  simp [F, hij.symm, hik.symm, hjk.symm, hrest, mul_assoc]

/-! ### Univariate Bartlett coordinate moments -/

/-- The pushforward of a diagonal Bartlett coordinate under `t ↦ (t ^ 2)⁻¹` is an inverse-gamma
law with shape `(n - r) / 2` and scale `1 / 2`. -/
private theorem map_inv_sq_bartlettCoordinateMeasure_diag {q : ℕ}
    (hn : (q : ℝ) - 1 < n) (r : Fin q) :
    (bartlettCoordinateMeasure n (⟨(r, r), le_rfl⟩ : lowerTriangle q)).map
        (fun t : ℝ ↦ (t ^ 2)⁻¹) =
      inverseGammaMeasure ((n - (r.val : ℝ)) / 2) (1 / 2) := by
  have hr : 0 < n - (r.val : ℝ) := by
    have hlt : ((r.val : ℕ) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt r.isLt
    linarith
  have hcomp : (fun t : ℝ ↦ (t ^ 2)⁻¹) = Inv.inv ∘ fun t : ℝ ↦ t ^ 2 := rfl
  rw [hcomp, ← Measure.map_map measurable_inv (by fun_prop),
    map_sq_bartlettCoordinateMeasure_of_eq hn rfl, chiSquaredMeasure_eq_gammaMeasure hr,
    inverseGammaMeasure_of_pos (by linarith) (by norm_num)]

private theorem integrable_inv_sq_bartlettCoordinateMeasure_diag {q : ℕ}
    (hn : (q : ℝ) - 1 < n) (r : Fin q) (hr : 2 < n - (r.val : ℝ)) :
    Integrable (fun t : ℝ ↦ (t ^ 2)⁻¹)
      (bartlettCoordinateMeasure n (⟨(r, r), le_rfl⟩ : lowerTriangle q)) := by
  have hmap := map_inv_sq_bartlettCoordinateMeasure_diag hn r
  have hint : Integrable id (inverseGammaMeasure ((n - (r.val : ℝ)) / 2) (1 / 2)) :=
    (integrable_id_inverseGammaMeasure_iff (by linarith) (by norm_num)).2 (by linarith)
  rw [← hmap] at hint
  simpa using (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).1 hint

private theorem integral_inv_sq_bartlettCoordinateMeasure_diag {q : ℕ}
    (hn : (q : ℝ) - 1 < n) (r : Fin q) (hr : 2 < n - (r.val : ℝ)) :
    ∫ t : ℝ, (t ^ 2)⁻¹ ∂bartlettCoordinateMeasure n (⟨(r, r), le_rfl⟩ : lowerTriangle q) =
      1 / (n - (r.val : ℝ) - 2) := by
  have h := integral_map (μ := bartlettCoordinateMeasure n (⟨(r, r), le_rfl⟩ : lowerTriangle q))
    (φ := fun t : ℝ ↦ (t ^ 2)⁻¹) (f := id) (by fun_prop) aestronglyMeasurable_id
  rw [map_inv_sq_bartlettCoordinateMeasure_diag hn r] at h
  simp only [id_eq] at h
  rw [← h, integral_id_inverseGammaMeasure (by norm_num) (by linarith)]
  have hne : n - (r.val : ℝ) - 2 ≠ 0 := by linarith
  have hshape : (n - (r.val : ℝ)) / 2 - 1 = (n - (r.val : ℝ) - 2) / 2 := by ring
  rw [hshape]
  field_simp

private theorem integrable_inv_sq_sq_bartlettCoordinateMeasure_diag {q : ℕ}
    (hn : (q : ℝ) - 1 < n) (r : Fin q) (hr : 4 < n - (r.val : ℝ)) :
    Integrable (fun t : ℝ ↦ ((t ^ 2)⁻¹) ^ 2)
      (bartlettCoordinateMeasure n (⟨(r, r), le_rfl⟩ : lowerTriangle q)) := by
  have hmap := map_inv_sq_bartlettCoordinateMeasure_diag hn r
  have hint : Integrable (fun x : ℝ ↦ x ^ 2)
      (inverseGammaMeasure ((n - (r.val : ℝ)) / 2) (1 / 2)) :=
    (integrable_pow_inverseGammaMeasure_iff (by linarith) (by norm_num) 2).2 (by
      norm_num
      linarith)
  rw [← hmap] at hint
  exact (integrable_map_measure (by fun_prop) (by fun_prop)).1 hint

private theorem integral_inv_sq_sq_bartlettCoordinateMeasure_diag {q : ℕ}
    (hn : (q : ℝ) - 1 < n) (r : Fin q) (hr : 4 < n - (r.val : ℝ)) :
    ∫ t : ℝ, ((t ^ 2)⁻¹) ^ 2 ∂bartlettCoordinateMeasure n (⟨(r, r), le_rfl⟩ : lowerTriangle q) =
      1 / ((n - (r.val : ℝ) - 2) * (n - (r.val : ℝ) - 4)) := by
  have h := integral_map (μ := bartlettCoordinateMeasure n (⟨(r, r), le_rfl⟩ : lowerTriangle q))
    (φ := fun t : ℝ ↦ (t ^ 2)⁻¹) (f := fun x : ℝ ↦ x ^ 2) (by fun_prop) (by fun_prop)
  rw [map_inv_sq_bartlettCoordinateMeasure_diag hn r] at h
  rw [← h, integral_sq_inverseGammaMeasure (by norm_num) (by linarith)]
  have h2 : n - (r.val : ℝ) - 2 ≠ 0 := by linarith
  have h4 : n - (r.val : ℝ) - 4 ≠ 0 := by linarith
  have ha1 : (n - (r.val : ℝ)) / 2 - 1 = (n - (r.val : ℝ) - 2) / 2 := by ring
  have ha2 : (n - (r.val : ℝ)) / 2 - 2 = (n - (r.val : ℝ) - 4) / 2 := by ring
  rw [ha1, ha2]
  field_simp

private theorem integrable_sq_gaussianReal_std :
    Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).1 (memLp_id_gaussianReal 2)

/-! ### Off-diagonal second moments and cross-diagonal covariance -/

/-- The pushforward of the Bartlett product measure to the standard inverse-Wishart law. -/
private theorem inverseWishartMeasure_one_eq_map_bartlett {q : ℕ} (hn : (q : ℝ) - 1 < n) :
    inverseWishartMeasure n (1 : Matrix (Fin q) (Fin q) ℝ) =
      (Measure.pi (bartlettCoordinateMeasure (p := q) n)).map
        (symmetricInv ∘ lowerTriangleGram q) := by
  rw [inverseWishartMeasure_def, inv_one,
    nonsingularWishartMeasure_one_eq_map_lowerTriangleGram hn,
    Measure.map_map measurable_symmetricInv (measurable_lowerTriangleGram q)]

/-- Integrability and exact expectation for the off-diagonal square and cross-diagonal product
at the penultimate and last indices `(a, b)` of `Fin (q + 2)`. -/
private theorem bottomRight_second_moments {q : ℕ} (hn : ((q + 2 : ℕ) : ℝ) + 3 < n) :
    let a : Fin (q + 2) := Fin.castSucc (Fin.last q)
    let b : Fin (q + 2) := Fin.last (q + 1)
    Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) ↦
        ((B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) a b) ^ 2) (inverseWishartMeasure n 1) ∧
      (∫ B : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ),
        ((B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) a b) ^ 2 ∂inverseWishartMeasure n 1) =
        1 / ((n - ((q + 2 : ℕ) : ℝ)) * (n - ((q + 2 : ℕ) : ℝ) - 1) *
          (n - ((q + 2 : ℕ) : ℝ) - 3)) ∧
      Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) ↦
        (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) a a *
          (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) b b) (inverseWishartMeasure n 1) ∧
      (∫ B : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ),
        (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) a a *
          (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) b b ∂inverseWishartMeasure n 1) =
        (n - ((q + 2 : ℕ) : ℝ) - 2) / ((n - ((q + 2 : ℕ) : ℝ)) *
          (n - ((q + 2 : ℕ) : ℝ) - 1) * (n - ((q + 2 : ℕ) : ℝ) - 3)) := by
  intro a b
  have hn' : ((q + 2 : ℕ) : ℝ) - 1 < n := by linarith
  have : ∀ ij : lowerTriangle (q + 2), IsProbabilityMeasure (bartlettCoordinateMeasure n ij) :=
    fun ij ↦ isProbabilityMeasure_bartlettCoordinateMeasure hn' ij
  set ia : lowerTriangle (q + 2) := ⟨(a, a), le_rfl⟩
  set iba : lowerTriangle (q + 2) := ⟨(b, a), by change a.val ≤ b.val; simp [a, b]⟩
  set ib : lowerTriangle (q + 2) := ⟨(b, b), le_rfl⟩
  have hab : a ≠ b := fun h ↦ by have hv := congrArg Fin.val h; simp [a, b] at hv
  have h1 : iba ≠ ia := fun h ↦ hab (congrArg (fun z : lowerTriangle (q + 2) ↦ z.val.1) h).symm
  have h2 : iba ≠ ib := fun h ↦ hab (congrArg (fun z : lowerTriangle (q + 2) ↦ z.val.2) h)
  have h3 : ia ≠ ib := fun h ↦ hab (congrArg (fun z : lowerTriangle (q + 2) ↦ z.val.1) h)
  have ha_deg : 2 < n - (a.val : ℝ) := by
    simp only [a, Fin.val_castSucc, Fin.val_last]
    push_cast at hn ⊢
    linarith
  have hb_deg2 : 2 < n - (b.val : ℝ) := by
    simp only [b, Fin.val_last]
    push_cast at hn ⊢
    linarith
  have hb_deg4 : 4 < n - (b.val : ℝ) := by
    simp only [b, Fin.val_last]
    push_cast at hn ⊢
    linarith
  have hint_iba : Integrable (fun t : ℝ ↦ t ^ 2) (bartlettCoordinateMeasure n iba) := by
    rw [bartlettCoordinateMeasure_of_ne n hab.symm]
    exact integrable_sq_gaussianReal_std
  have hint_t1 : Integrable (fun x : lowerTriangle (q + 2) → ℝ ↦
      (x ia ^ 2)⁻¹ * (x ib ^ 2)⁻¹)
      (Measure.pi (bartlettCoordinateMeasure (p := q + 2) n)) :=
    integrable_pi_mul_two h3
      (integrable_inv_sq_bartlettCoordinateMeasure_diag hn' a ha_deg)
      (integrable_inv_sq_bartlettCoordinateMeasure_diag hn' b hb_deg2)
  have hint_t2 : Integrable (fun x : lowerTriangle (q + 2) → ℝ ↦
      x iba ^ 2 * (x ia ^ 2)⁻¹ * ((x ib ^ 2)⁻¹) ^ 2)
      (Measure.pi (bartlettCoordinateMeasure (p := q + 2) n)) :=
    integrable_pi_mul_three h1 h2 h3 hint_iba
      (integrable_inv_sq_bartlettCoordinateMeasure_diag hn' a ha_deg)
      (integrable_inv_sq_sq_bartlettCoordinateMeasure_diag hn' b hb_deg4)
  have hmeas_ab : Measurable (fun B : selfAdjoint.submodule ℝ
      (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) ↦
        ((B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) a b) ^ 2) :=
    (selfAdjoint.measurable_coe_apply a b).pow_const 2
  have hmeas_prod : Measurable (fun B : selfAdjoint.submodule ℝ
      (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) ↦
        (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) a a *
          (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) b b) :=
    (selfAdjoint.measurable_coe_apply a a).mul (selfAdjoint.measurable_coe_apply b b)
  have hae_ab : (fun x : lowerTriangle (q + 2) → ℝ ↦
      (((symmetricInv ∘ lowerTriangleGram (q + 2)) x :
        Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) a b) ^ 2) =ᵐ[
      Measure.pi (bartlettCoordinateMeasure (p := q + 2) n)]
      fun x ↦ x iba ^ 2 * (x ia ^ 2)⁻¹ * ((x ib ^ 2)⁻¹) ^ 2 := by
    filter_upwards [ae_iff.2 (pi_bartlettCoordinateMeasure_compl_posDiagLowerRegion
      (p := q + 2) (n := n))] with x hx
    simp only [Function.comp_apply, coe_symmetricInv]
    exact (inv_coe_lowerTriangleGram_bottomRight hx).1
  have hae_prod : (fun x : lowerTriangle (q + 2) → ℝ ↦
      (((symmetricInv ∘ lowerTriangleGram (q + 2)) x :
        Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) a a) *
        (((symmetricInv ∘ lowerTriangleGram (q + 2)) x :
          Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) b b)) =ᵐ[
      Measure.pi (bartlettCoordinateMeasure (p := q + 2) n)]
      fun x ↦ (x ia ^ 2)⁻¹ * (x ib ^ 2)⁻¹ + x iba ^ 2 * (x ia ^ 2)⁻¹ * ((x ib ^ 2)⁻¹) ^ 2 := by
    filter_upwards [ae_iff.2 (pi_bartlettCoordinateMeasure_compl_posDiagLowerRegion
      (p := q + 2) (n := n))] with x hx
    simp only [Function.comp_apply, coe_symmetricInv]
    exact (inv_coe_lowerTriangleGram_bottomRight hx).2
  have h0 : n - ((q : ℝ) + 2) ≠ 0 := by push_cast at hn; linarith
  have h1' : n - ((q : ℝ) + 2) - 1 ≠ 0 := by push_cast at hn; linarith
  have h3' : n - ((q : ℝ) + 2) - 3 ≠ 0 := by push_cast at hn; linarith
  have ha_eq : n - (q : ℝ) - 2 = n - ((q : ℝ) + 2) := by ring
  have hb1_eq : n - ((q : ℝ) + 1) - 2 = n - ((q : ℝ) + 2) - 1 := by ring
  have hb3_eq : n - ((q : ℝ) + 1) - 4 = n - ((q : ℝ) + 2) - 3 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inverseWishartMeasure_one_eq_map_bartlett hn',
      integrable_map_measure hmeas_ab.aestronglyMeasurable
        (measurable_symmetricInv.comp (measurable_lowerTriangleGram _)).aemeasurable]
    exact hint_t2.congr hae_ab.symm
  · rw [inverseWishartMeasure_one_eq_map_bartlett hn',
      integral_map (measurable_symmetricInv.comp (measurable_lowerTriangleGram _)).aemeasurable
        hmeas_ab.aestronglyMeasurable,
      integral_congr_ae hae_ab,
      integral_pi_mul_three h1 h2 h3
        (fun t : ℝ ↦ t ^ 2) (fun t : ℝ ↦ (t ^ 2)⁻¹) (fun t : ℝ ↦ ((t ^ 2)⁻¹) ^ 2),
      bartlettCoordinateMeasure_of_ne n hab.symm, integral_sq_gaussianReal,
      integral_inv_sq_bartlettCoordinateMeasure_diag hn' a ha_deg,
      integral_inv_sq_sq_bartlettCoordinateMeasure_diag hn' b hb_deg4]
    simp only [a, b, Fin.val_castSucc, Fin.val_last, NNReal.coe_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, one_mul]
    push_cast
    rw [ha_eq, hb1_eq, hb3_eq]
    field_simp
  · rw [inverseWishartMeasure_one_eq_map_bartlett hn',
      integrable_map_measure hmeas_prod.aestronglyMeasurable
        (measurable_symmetricInv.comp (measurable_lowerTriangleGram _)).aemeasurable]
    exact (hint_t1.add hint_t2).congr hae_prod.symm
  · rw [inverseWishartMeasure_one_eq_map_bartlett hn',
      integral_map (measurable_symmetricInv.comp (measurable_lowerTriangleGram _)).aemeasurable
        hmeas_prod.aestronglyMeasurable,
      integral_congr_ae hae_prod, integral_add hint_t1 hint_t2,
      integral_pi_mul_two h3 (fun t : ℝ ↦ (t ^ 2)⁻¹) (fun t : ℝ ↦ (t ^ 2)⁻¹),
      integral_pi_mul_three h1 h2 h3
        (fun t : ℝ ↦ t ^ 2) (fun t : ℝ ↦ (t ^ 2)⁻¹) (fun t : ℝ ↦ ((t ^ 2)⁻¹) ^ 2),
      bartlettCoordinateMeasure_of_ne n (ij := iba) hab.symm, integral_sq_gaussianReal,
      integral_inv_sq_bartlettCoordinateMeasure_diag hn' a ha_deg,
      integral_inv_sq_bartlettCoordinateMeasure_diag hn' b hb_deg2,
      integral_inv_sq_sq_bartlettCoordinateMeasure_diag hn' b hb_deg4]
    simp only [a, b, Fin.val_castSucc, Fin.val_last, NNReal.coe_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, one_mul]
    push_cast
    rw [ha_eq, hb1_eq, hb3_eq]
    field_simp
    ring

/-- If `Fin p` contains two distinct elements then `p = q + 2` for some `q`. -/
private lemma exists_add_two_of_ne {i j : Fin p} (hij : i ≠ j) : ∃ q, p = q + 2 := by
  have hp2 : 2 ≤ p := by
    have hcard : 2 ≤ Fintype.card (Fin p) := Fintype.one_lt_card_iff.2 ⟨i, j, hij⟩
    simpa using hcard
  exact ⟨p - 2, by omega⟩

/-- Transport the bottom-right `2 × 2` block moments to an arbitrary distinct pair `(i, j)` in
`Fin (q + 2)` via the orthogonal swap congruence `pairSwapMap i j`. -/
private theorem pairSwap_second_moments {q : ℕ} (hn : ((q + 2 : ℕ) : ℝ) + 3 < n)
    {i j : Fin (q + 2)} (hij : i ≠ j) :
    Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) ↦
        ((B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) i j) ^ 2) (inverseWishartMeasure n 1) ∧
      (∫ B : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ),
        ((B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) i j) ^ 2 ∂inverseWishartMeasure n 1) =
        1 / ((n - ((q + 2 : ℕ) : ℝ)) * (n - ((q + 2 : ℕ) : ℝ) - 1) *
          (n - ((q + 2 : ℕ) : ℝ) - 3)) ∧
      Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) ↦
        (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) i i *
          (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) j j) (inverseWishartMeasure n 1) ∧
      (∫ B : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ),
        (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) i i *
          (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) j j ∂inverseWishartMeasure n 1) =
        (n - ((q + 2 : ℕ) : ℝ) - 2) / ((n - ((q + 2 : ℕ) : ℝ)) *
          (n - ((q + 2 : ℕ) : ℝ) - 1) * (n - ((q + 2 : ℕ) : ℝ) - 3)) := by
  have hbr := bottomRight_second_moments hn
  have hfun_ab : (fun B : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) ↦
      ((B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) i j) ^ 2) =
      (fun B : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) ↦
        ((B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ)
          (Fin.castSucc (Fin.last q)) (Fin.last (q + 1))) ^ 2) ∘ pairSwapMap i j := by
    funext B
    rw [Function.comp_apply, (pairSwapMap_apply_penult_last hij B).2.2]
  have hfun_prod : (fun B : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) ↦
      (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) i i *
        (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) j j) =
      (fun B : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) ↦
        (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ)
          (Fin.castSucc (Fin.last q)) (Fin.castSucc (Fin.last q)) *
          (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ)
            (Fin.last (q + 1)) (Fin.last (q + 1))) ∘ pairSwapMap i j := by
    funext B
    have h := pairSwapMap_apply_penult_last hij B
    rw [Function.comp_apply, h.1, h.2.1]
  have hmeas_ab : Measurable (fun B : selfAdjoint.submodule ℝ
      (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) ↦
        ((B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ)
          (Fin.castSucc (Fin.last q)) (Fin.last (q + 1))) ^ 2) :=
    (selfAdjoint.measurable_coe_apply _ _).pow_const 2
  have hmeas_prod : Measurable (fun B : selfAdjoint.submodule ℝ
      (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) ↦
        (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ)
          (Fin.castSucc (Fin.last q)) (Fin.castSucc (Fin.last q)) *
          (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ)
            (Fin.last (q + 1)) (Fin.last (q + 1))) :=
    (selfAdjoint.measurable_coe_apply _ _).mul (selfAdjoint.measurable_coe_apply _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfun_ab]
    refine (integrable_map_measure hmeas_ab.aestronglyMeasurable
      (measurable_pairSwapMap i j).aemeasurable).1 ?_
    rw [map_pairSwapMap_inverseWishartMeasure_one]
    exact hbr.1
  · have hswap := integral_map
      (μ := inverseWishartMeasure n (1 : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ))
      (φ := pairSwapMap i j)
      (f := fun B : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) ↦
        ((B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ)
          (Fin.castSucc (Fin.last q)) (Fin.last (q + 1))) ^ 2)
      (measurable_pairSwapMap i j).aemeasurable hmeas_ab.aestronglyMeasurable
    rw [map_pairSwapMap_inverseWishartMeasure_one] at hswap
    have hfun' : (fun B : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) ↦
        ((B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) i j) ^ 2) =
        fun B ↦ ((pairSwapMap i j B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ)
          (Fin.castSucc (Fin.last q)) (Fin.last (q + 1))) ^ 2 := by
      simpa only [Function.comp_def] using hfun_ab
    rw [hfun', ← hswap]
    exact hbr.2.1
  · rw [hfun_prod]
    refine (integrable_map_measure hmeas_prod.aestronglyMeasurable
      (measurable_pairSwapMap i j).aemeasurable).1 ?_
    rw [map_pairSwapMap_inverseWishartMeasure_one]
    exact hbr.2.2.1
  · have hswap := integral_map
      (μ := inverseWishartMeasure n (1 : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ))
      (φ := pairSwapMap i j)
      (f := fun B : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) ↦
        (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ)
          (Fin.castSucc (Fin.last q)) (Fin.castSucc (Fin.last q)) *
          (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ)
            (Fin.last (q + 1)) (Fin.last (q + 1)))
      (measurable_pairSwapMap i j).aemeasurable hmeas_prod.aestronglyMeasurable
    rw [map_pairSwapMap_inverseWishartMeasure_one] at hswap
    have hfun' : (fun B : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) ↦
        (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) i i *
          (B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) j j) =
        fun B ↦ (pairSwapMap i j B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ)
          (Fin.castSucc (Fin.last q)) (Fin.castSucc (Fin.last q)) *
          (pairSwapMap i j B : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ)
            (Fin.last (q + 1)) (Fin.last (q + 1)) := by
      simpa only [Function.comp_def] using hfun_prod
    rw [hfun', ← hswap]
    exact hbr.2.2.2

/-- **Square integrability of an off-diagonal entry of a standard inverse-Wishart matrix** for
`(p : ℝ) + 3 < n` and `i ≠ j`. -/
theorem integrable_sq_offDiag_inverseWishartMeasure_one (hn : (p : ℝ) + 3 < n)
    {i j : Fin p} (hij : i ≠ j) :
    Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ((B : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2) (inverseWishartMeasure n 1) := by
  obtain ⟨q, rfl⟩ := exists_add_two_of_ne hij
  exact (pairSwap_second_moments hn hij).1

/-- **Second moment of an off-diagonal entry of a standard inverse-Wishart matrix:**
for `(p : ℝ) + 3 < n` and `i ≠ j`, `E[(B i j)²] = 1 / ((n - p) * (n - p - 1) * (n - p - 3))`. -/
theorem integral_sq_offDiag_inverseWishartMeasure_one (hn : (p : ℝ) + 3 < n)
    {i j : Fin p} (hij : i ≠ j) :
    ∫ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
      ((B : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2 ∂inverseWishartMeasure n 1 =
      1 / ((n - (p : ℝ)) * (n - (p : ℝ) - 1) * (n - (p : ℝ) - 3)) := by
  obtain ⟨q, rfl⟩ := exists_add_two_of_ne hij
  exact (pairSwap_second_moments hn hij).2.1

/-- **Integrability of the product of two distinct diagonal entries** of a standard
inverse-Wishart matrix for `(p : ℝ) + 3 < n`. -/
theorem integrable_mul_diag_inverseWishartMeasure_one (hn : (p : ℝ) + 3 < n)
    {i j : Fin p} (hij : i ≠ j) :
    Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (B : Matrix (Fin p) (Fin p) ℝ) i i * (B : Matrix (Fin p) (Fin p) ℝ) j j)
      (inverseWishartMeasure n 1) := by
  obtain ⟨q, rfl⟩ := exists_add_two_of_ne hij
  exact (pairSwap_second_moments hn hij).2.2.1

/-- **Expected product of two distinct diagonal entries of a standard inverse-Wishart matrix:**
for `(p : ℝ) + 3 < n` and `i ≠ j`,
`E[B i i * B j j] = (n - p - 2) / ((n - p) * (n - p - 1) * (n - p - 3))`. -/
theorem integral_mul_diag_inverseWishartMeasure_one (hn : (p : ℝ) + 3 < n)
    {i j : Fin p} (hij : i ≠ j) :
    ∫ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
      (B : Matrix (Fin p) (Fin p) ℝ) i i * (B : Matrix (Fin p) (Fin p) ℝ) j j
        ∂inverseWishartMeasure n 1 =
      (n - (p : ℝ) - 2) / ((n - (p : ℝ)) * (n - (p : ℝ) - 1) * (n - (p : ℝ) - 3)) := by
  obtain ⟨q, rfl⟩ := exists_add_two_of_ne hij
  exact (pairSwap_second_moments hn hij).2.2.2

/-- **Covariance between two distinct diagonal entries of a standard inverse-Wishart matrix:**
for `(p : ℝ) + 3 < n` and `i ≠ j`,
`cov[B i i, B j j] = 2 / ((n - p) * (n - p - 1)² * (n - p - 3))`. -/
theorem covariance_diag_inverseWishartMeasure_one (hn : (p : ℝ) + 3 < n)
    {i j : Fin p} (hij : i ≠ j) :
    cov[fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (B : Matrix (Fin p) (Fin p) ℝ) i i,
      fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (B : Matrix (Fin p) (Fin p) ℝ) j j; inverseWishartMeasure n 1] =
      2 / ((n - (p : ℝ)) * (n - (p : ℝ) - 1) ^ 2 * (n - (p : ℝ) - 3)) := by
  let _ := isProbabilityMeasure_inverseWishartMeasure (p := p) (n := n) Matrix.PosDef.one
    (by linarith)
  rw [covariance_eq_sub (memLp_two_diag_inverseWishartMeasure_one hn i)
    (memLp_two_diag_inverseWishartMeasure_one hn j)]
  change (∫ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
      (B : Matrix (Fin p) (Fin p) ℝ) i i * (B : Matrix (Fin p) (Fin p) ℝ) j j
        ∂inverseWishartMeasure n 1) -
      (∫ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        (B : Matrix (Fin p) (Fin p) ℝ) i i ∂inverseWishartMeasure n 1) *
      (∫ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
        (B : Matrix (Fin p) (Fin p) ℝ) j j ∂inverseWishartMeasure n 1) = _
  rw [integral_mul_diag_inverseWishartMeasure_one hn hij,
    integral_diag_inverseWishartMeasure_one (by linarith) i,
    integral_diag_inverseWishartMeasure_one (by linarith) j]
  have h0 : n - (p : ℝ) ≠ 0 := by linarith
  have h1 : n - (p : ℝ) - 1 ≠ 0 := by linarith
  have h3 : n - (p : ℝ) - 3 ≠ 0 := by linarith
  field_simp
  ring

/-! ### Trace variance and expected trace of the square -/

/-- **Square integrability of the trace** of a standard inverse-Wishart matrix for
`(p : ℝ) + 3 < n`. -/
theorem memLp_two_trace_inverseWishartMeasure_one (hn : (p : ℝ) + 3 < n) :
    MemLp (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (B : Matrix (Fin p) (Fin p) ℝ).trace) 2 (inverseWishartMeasure n 1) := by
  have hsum : (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (B : Matrix (Fin p) (Fin p) ℝ).trace) =
      fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ∑ i : Fin p, (B : Matrix (Fin p) (Fin p) ℝ) i i := by
    funext B
    simp [Matrix.trace]
  rw [hsum]
  exact memLp_finsetSum Finset.univ fun i _ ↦ memLp_two_diag_inverseWishartMeasure_one hn i

/-- **Variance of the trace of a standard inverse-Wishart matrix:** for `(p : ℝ) + 3 < n`,
`Var[tr(B)] = 2 * p / ((n - p - 1)² * (n - p - 3))` plus
`2 * p * (p - 1) / ((n - p) * (n - p - 1)² * (n - p - 3))`. -/
theorem variance_trace_inverseWishartMeasure_one (hn : (p : ℝ) + 3 < n) :
    Var[fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (B : Matrix (Fin p) (Fin p) ℝ).trace; inverseWishartMeasure n 1] =
      2 * (p : ℝ) / ((n - (p : ℝ) - 1) ^ 2 * (n - (p : ℝ) - 3)) +
        2 * (p : ℝ) * ((p : ℝ) - 1) /
          ((n - (p : ℝ)) * (n - (p : ℝ) - 1) ^ 2 * (n - (p : ℝ) - 3)) := by
  let _ := isProbabilityMeasure_inverseWishartMeasure (p := p) (n := n) Matrix.PosDef.one
    (by linarith)
  have hsum : (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (B : Matrix (Fin p) (Fin p) ℝ).trace) =
      ∑ i : Fin p, fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        (B : Matrix (Fin p) (Fin p) ℝ) i i := by
    funext B
    simp [Matrix.trace]
  rw [hsum, variance_sum fun i ↦ memLp_two_diag_inverseWishartMeasure_one hn i]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  have hinner : ∀ i : Fin p,
      ∑ j : Fin p, cov[fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          (B : Matrix (Fin p) (Fin p) ℝ) i i,
        fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
          (B : Matrix (Fin p) (Fin p) ℝ) j j; inverseWishartMeasure n 1] =
        2 / ((n - (p : ℝ) - 1) ^ 2 * (n - (p : ℝ) - 3)) +
          ((p : ℝ) - 1) * (2 / ((n - (p : ℝ)) * (n - (p : ℝ) - 1) ^ 2 * (n - (p : ℝ) - 3))) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      covariance_self (selfAdjoint.measurable_coe_apply i i).aemeasurable,
      variance_diag_inverseWishartMeasure_one hn i]
    congr 1
    rw [Finset.sum_congr rfl fun j hj ↦
      covariance_diag_inverseWishartMeasure_one hn (Finset.mem_erase.1 hj).1.symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hp, Nat.cast_one]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- For a real symmetric matrix `B`, `tr(B * B) = ∑ i, ∑ j, (B i j)²`. -/
private theorem trace_mul_self_eq_sum_sq
    (B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
    ((B : Matrix (Fin p) (Fin p) ℝ) * (B : Matrix (Fin p) (Fin p) ℝ)).trace =
      ∑ i : Fin p, ∑ j : Fin p, ((B : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2 := by
  have hsym : ∀ i j : Fin p,
      (B : Matrix (Fin p) (Fin p) ℝ) j i = (B : Matrix (Fin p) (Fin p) ℝ) i j := by
    intro i j
    have hH : (B : Matrix (Fin p) (Fin p) ℝ).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.2 B.property
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsym i j]

/-- **Integrability of `tr(B²)`** under the standard inverse-Wishart law for `(p : ℝ) + 3 < n`. -/
theorem integrable_trace_sq_inverseWishartMeasure_one (hn : (p : ℝ) + 3 < n) :
    Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ((B : Matrix (Fin p) (Fin p) ℝ) * (B : Matrix (Fin p) (Fin p) ℝ)).trace)
      (inverseWishartMeasure n 1) := by
  simp_rw [trace_mul_self_eq_sum_sq]
  refine integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · exact integrable_sq_diag_inverseWishartMeasure_one hn i
  · exact integrable_sq_offDiag_inverseWishartMeasure_one hn hij

/-- **Expected trace of the square of a standard inverse-Wishart matrix:**
for `(p : ℝ) + 3 < n`, `E[tr(B²)] = p * (n - 1) / ((n - p) * (n - p - 1) * (n - p - 3))`. -/
private theorem integral_trace_sq_inverseWishartMeasure_one (hn : (p : ℝ) + 3 < n) :
    ∫ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
      ((B : Matrix (Fin p) (Fin p) ℝ) * (B : Matrix (Fin p) (Fin p) ℝ)).trace
        ∂inverseWishartMeasure n 1 =
      (p : ℝ) * (n - 1) / ((n - (p : ℝ)) * (n - (p : ℝ) - 1) * (n - (p : ℝ) - 3)) := by
  simp_rw [trace_mul_self_eq_sum_sq]
  have hint_ij : ∀ i j : Fin p,
      Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
        ((B : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2) (inverseWishartMeasure n 1) := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · exact integrable_sq_diag_inverseWishartMeasure_one hn i
    · exact integrable_sq_offDiag_inverseWishartMeasure_one hn hij
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij _ j]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  have hinner : ∀ i : Fin p,
      ∑ j : Fin p, ∫ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          ((B : Matrix (Fin p) (Fin p) ℝ) i j) ^ 2 ∂inverseWishartMeasure n 1 =
        1 / ((n - (p : ℝ) - 1) * (n - (p : ℝ) - 3)) +
          ((p : ℝ) - 1) * (1 / ((n - (p : ℝ)) * (n - (p : ℝ) - 1) * (n - (p : ℝ) - 3))) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      integral_sq_diag_inverseWishartMeasure_one hn i]
    congr 1
    rw [Finset.sum_congr rfl fun j hj ↦
      integral_sq_offDiag_inverseWishartMeasure_one hn (Finset.mem_erase.1 hj).1.symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hp, Nat.cast_one]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h0 : n - (p : ℝ) ≠ 0 := by linarith
  have h1 : n - (p : ℝ) - 1 ≠ 0 := by linarith
  have h3 : n - (p : ℝ) - 3 ≠ 0 := by linarith
  field_simp
  ring

/-! ### Transport to the inverse of a standard nonsingular Wishart matrix -/

private theorem measurable_trace_coe :
    Measurable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (B : Matrix (Fin p) (Fin p) ℝ).trace) :=
  (continuous_subtypeVal.matrix_trace).measurable

private theorem measurable_trace_mul_self_coe :
    Measurable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ((B : Matrix (Fin p) (Fin p) ℝ) * (B : Matrix (Fin p) (Fin p) ℝ)).trace) :=
  ((continuous_subtypeVal.mul continuous_subtypeVal).matrix_trace).measurable

private theorem inverseWishartMeasure_one_eq_map_nonsingularWishart :
    inverseWishartMeasure n (1 : Matrix (Fin p) (Fin p) ℝ) =
      (nonsingularWishartMeasure n (1 : Matrix (Fin p) (Fin p) ℝ)).map symmetricInv := by
  rw [inverseWishartMeasure_def, inv_one]

/-- **Square integrability of `tr(W⁻¹)`** under the standard nonsingular Wishart law for
`(p : ℝ) + 3 < n`. -/
theorem memLp_two_trace_inv_nonsingularWishartMeasure_one (hn : (p : ℝ) + 3 < n) :
    MemLp (fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (W : Matrix (Fin p) (Fin p) ℝ)⁻¹.trace) 2 (nonsingularWishartMeasure n 1) := by
  have h := memLp_two_trace_inverseWishartMeasure_one (p := p) hn
  rw [inverseWishartMeasure_one_eq_map_nonsingularWishart,
    memLp_map_measure_iff measurable_trace_coe.aestronglyMeasurable
      measurable_symmetricInv.aemeasurable] at h
  simpa only [Function.comp_def, coe_symmetricInv] using h

/-- **Variance of `tr(W⁻¹)`** under the standard nonsingular Wishart law for `(p : ℝ) + 3 < n`. -/
theorem variance_trace_inv_nonsingularWishartMeasure_one (hn : (p : ℝ) + 3 < n) :
    Var[fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (W : Matrix (Fin p) (Fin p) ℝ)⁻¹.trace; nonsingularWishartMeasure n 1] =
      2 * (p : ℝ) / ((n - (p : ℝ) - 1) ^ 2 * (n - (p : ℝ) - 3)) +
        2 * (p : ℝ) * ((p : ℝ) - 1) /
          ((n - (p : ℝ)) * (n - (p : ℝ) - 1) ^ 2 * (n - (p : ℝ) - 3)) := by
  have h := variance_map (μ := nonsingularWishartMeasure n (1 : Matrix (Fin p) (Fin p) ℝ))
    (Y := symmetricInv)
    (X := fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      (B : Matrix (Fin p) (Fin p) ℝ).trace)
    measurable_trace_coe.aemeasurable measurable_symmetricInv.aemeasurable
  rw [← inverseWishartMeasure_one_eq_map_nonsingularWishart,
    variance_trace_inverseWishartMeasure_one hn] at h
  simpa only [Function.comp_def, coe_symmetricInv] using h.symm

/-- **Integrability of `tr((W⁻¹)²)`** under the standard nonsingular Wishart law for
`(p : ℝ) + 3 < n`. -/
theorem integrable_trace_inv_sq_nonsingularWishartMeasure_one (hn : (p : ℝ) + 3 < n) :
    Integrable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ((W : Matrix (Fin p) (Fin p) ℝ)⁻¹ * (W : Matrix (Fin p) (Fin p) ℝ)⁻¹).trace)
      (nonsingularWishartMeasure n 1) := by
  have h := integrable_trace_sq_inverseWishartMeasure_one (p := p) hn
  rw [inverseWishartMeasure_one_eq_map_nonsingularWishart,
    integrable_map_measure measurable_trace_mul_self_coe.aestronglyMeasurable
      measurable_symmetricInv.aemeasurable] at h
  simpa only [Function.comp_def, coe_symmetricInv] using h

/-- **Expected trace of `(W⁻¹)²`** under the standard nonsingular Wishart law for
`(p : ℝ) + 3 < n`. -/
theorem integral_trace_inv_sq_nonsingularWishartMeasure_one (hn : (p : ℝ) + 3 < n) :
    ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
      ((W : Matrix (Fin p) (Fin p) ℝ)⁻¹ * (W : Matrix (Fin p) (Fin p) ℝ)⁻¹).trace
        ∂nonsingularWishartMeasure n 1 =
      (p : ℝ) * (n - 1) / ((n - (p : ℝ)) * (n - (p : ℝ) - 1) * (n - (p : ℝ) - 3)) := by
  have h := integral_map (μ := nonsingularWishartMeasure n (1 : Matrix (Fin p) (Fin p) ℝ))
    (φ := symmetricInv)
    (f := fun B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) ↦
      ((B : Matrix (Fin p) (Fin p) ℝ) * (B : Matrix (Fin p) (Fin p) ℝ)).trace)
    measurable_symmetricInv.aemeasurable measurable_trace_mul_self_coe.aestronglyMeasurable
  rw [← inverseWishartMeasure_one_eq_map_nonsingularWishart,
    integral_trace_sq_inverseWishartMeasure_one hn] at h
  simpa only [Function.comp_def, coe_symmetricInv] using h.symm

/-! ### Non-degenerate concrete evaluation at `p = 2, n = 6` -/

/-- Concrete evaluation of the second-order inverse-Wishart moment formulas at `p = 2, n = 6`
(`n - p = 4`), verifying joint satisfiability of the hypotheses and exact rational values:
diagonal variance `2 / 9`, off-diagonal second moment `1 / 12`, cross-diagonal covariance `1 / 18`,
trace variance `5 / 9`, and expected trace of the square `5 / 6`. -/
theorem inverseWishartMeasure_one_two_six_second_moments :
    Var[fun B : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ↦
        (B : Matrix (Fin 2) (Fin 2) ℝ) 0 0; inverseWishartMeasure 6 1] = 2 / 9 ∧
      (∫ B : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ),
        ((B : Matrix (Fin 2) (Fin 2) ℝ) 0 1) ^ 2 ∂inverseWishartMeasure 6 1) = 1 / 12 ∧
      cov[fun B : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ↦
          (B : Matrix (Fin 2) (Fin 2) ℝ) 0 0,
        fun B : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ↦
          (B : Matrix (Fin 2) (Fin 2) ℝ) 1 1; inverseWishartMeasure 6 1] = 1 / 18 ∧
      Var[fun B : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) ↦
        (B : Matrix (Fin 2) (Fin 2) ℝ).trace; inverseWishartMeasure 6 1] = 5 / 9 ∧
      (∫ B : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ),
        ((B : Matrix (Fin 2) (Fin 2) ℝ) * (B : Matrix (Fin 2) (Fin 2) ℝ)).trace
          ∂inverseWishartMeasure 6 1) = 5 / 6 := by
  have hn : ((2 : ℕ) : ℝ) + 3 < (6 : ℝ) := by norm_num
  have hne : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [variance_diag_inverseWishartMeasure_one hn 0]; norm_num
  · rw [integral_sq_offDiag_inverseWishartMeasure_one hn hne]; norm_num
  · rw [covariance_diag_inverseWishartMeasure_one hn hne]; norm_num
  · rw [variance_trace_inverseWishartMeasure_one hn]; norm_num
  · rw [integral_trace_sq_inverseWishartMeasure_one hn]; norm_num

end ProbabilityTheory
