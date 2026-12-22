/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import PaperLib.Geometry.RetractRational.NonsingularProps
public import PaperLib.Geometry.RetractRational.Rationality
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Affine Projector Matrix Model of Real Projective Space

For `M : ℕ`, this module constructs the affine rank-one orthogonal projector matrix model
`MvPolynomial.projMatrixModel M` of real projective `M`-space in
`(Fin (M + 1) × Fin (M + 1)) → ℝ` and its flattened coordinate model
`MvPolynomial.projMatrixModelFin M` in `Fin ((M + 1) * (M + 1)) → ℝ`, under standard Lean
axioms:

1. **Rank-one identities, algebraicity, and compactness** (`MvPolynomial.projMatrixModel`,
   `MvPolynomial.projMatrixModelFin`, `MvPolynomial.diag_mul_entry_eq`,
   `MvPolynomial.isCompact_projMatrixModel`): elementary sum-of-squares bounds (`0 ≤ A (k, k) ≤ 1`,
   `|A (i, j)| ≤ 1`) and rank-one minors `A (k, k) * A (i, j) = A (k, i) * A (k, j)` without
   invoking the spectral theorem.
2. **Veronese projection and affine charts** (`MvPolynomial.projMatrixMap`,
   `MvPolynomial.areBiregularlyIsomorphic_projMatrixChart`,
   `MvPolynomial.isZariskiOpenIn_projMatrixChart`): biregular isomorphisms between
   `univ : Set (Fin M → ℝ)` and `{A ∈ projMatrixModel M | A (k, k) ≠ 0}`.
3. **Analytification homeomorphism** (`MvPolynomial.projMatrixHomeomorphProjectiveSpace`):
   `(AlgebraicGeometry.projectiveSpace ℝ M).Analytification ℝ ≃ₜ projMatrixModel M` compatible
   with `AlgebraicGeometry.projectiveSpaceChartEmbedding`.
4. **Global variety properties (including `M = 0`)**: nonsingularity, Zariski irreducibility, and
   rationality of `projMatrixModel M` and `projMatrixModelFin M`.
5. **Homogeneous zero-locus bridge** (`MvPolynomial.evalRowPoly`, `MvPolynomial.projModelZeroLocus`,
   `MvPolynomial.mem_zeroLocus_dehomogenize_iff_projMatrixMap_mem_projModelZeroLocus`,
   `MvPolynomial.projModelZeroLocusFin`).

## References

* Juliusz Banecki, *Homotopy properties of regular mappings into real retract rational
  varieties*, arXiv:2505.11203 (2025) (source licensed under CC BY 4.0).
-/

public section

open AlgebraicGeometry Set

attribute [local instance] MvPolynomial.gradedAlgebra

namespace MvPolynomial

/-! ### 1. Matrix model, elementary rank-one identities, and compactness -/

section ModelAndIdentities

/-- The affine rank-one orthogonal projector matrix model of real projective `M`-space:
symmetric idempotent `(M + 1) × (M + 1)` real matrices of trace `1`. -/
def projMatrixModel (M : ℕ) : Set ((Fin (M + 1) × Fin (M + 1)) → ℝ) :=
  {A | (∀ i j, A (i, j) = A (j, i)) ∧
    (∀ i j, ∑ k : Fin (M + 1), A (i, k) * A (k, j) = A (i, j)) ∧
    ∑ i : Fin (M + 1), A (i, i) = 1}

/-- Definitional formula for `MvPolynomial.projMatrixModel`. -/
theorem projMatrixModel_def (M : ℕ) :
    projMatrixModel M =
      {A | (∀ i j, A (i, j) = A (j, i)) ∧
        (∀ i j, ∑ k : Fin (M + 1), A (i, k) * A (k, j) = A (i, j)) ∧
        ∑ i : Fin (M + 1), A (i, i) = 1} := by rfl

/-- Membership characterization for `MvPolynomial.projMatrixModel`. -/
theorem mem_projMatrixModel_iff {M : ℕ} {A : (Fin (M + 1) × Fin (M + 1)) → ℝ} :
    A ∈ projMatrixModel M ↔
      (∀ i j, A (i, j) = A (j, i)) ∧
      (∀ i j, ∑ k : Fin (M + 1), A (i, k) * A (k, j) = A (i, j)) ∧
      ∑ i : Fin (M + 1), A (i, i) = 1 := by rfl

/-- Flattened coordinate presentation of `MvPolynomial.projMatrixModel M` inside
`Fin ((M + 1) * (M + 1)) → ℝ`. -/
def projMatrixModelFin (M : ℕ) : Set (Fin ((M + 1) * (M + 1)) → ℝ) :=
  (fun x ↦ x ∘ finProdFinEquiv) ⁻¹' projMatrixModel M

/-- Definitional formula for `MvPolynomial.projMatrixModelFin`. -/
theorem projMatrixModelFin_def (M : ℕ) :
    projMatrixModelFin M = (fun x ↦ x ∘ finProdFinEquiv) ⁻¹' projMatrixModel M := by rfl

/-- Membership characterization for `MvPolynomial.projMatrixModelFin`. -/
theorem mem_projMatrixModelFin_iff {M : ℕ} {y : Fin ((M + 1) * (M + 1)) → ℝ} :
    y ∈ projMatrixModelFin M ↔ y ∘ finProdFinEquiv ∈ projMatrixModel M := by rfl

/-- `projMatrixModel M` and `projMatrixModelFin M` are biregularly isomorphic via
`finProdFinEquiv`. -/
theorem areBiregularlyIsomorphic_projMatrixModel_fin (M : ℕ) :
    AreBiregularlyIsomorphic (projMatrixModel M) (projMatrixModelFin M) :=
  AreBiregularlyIsomorphic.congr_equiv finProdFinEquiv fun x ↦ by
    rw [mem_projMatrixModelFin_iff]
    have hcomp : (x ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv = x :=
      funext fun p ↦ by rw [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply]
    rw [hcomp]

/-- For `A ∈ projMatrixModel M`, the squared Euclidean norm of row `k` equals `A (k, k)`. -/
theorem sum_sq_row_eq_diag {M : ℕ} {A : (Fin (M + 1) × Fin (M + 1)) → ℝ}
    (hA : A ∈ projMatrixModel M) (k : Fin (M + 1)) :
    ∑ i : Fin (M + 1), A (k, i) ^ 2 = A (k, k) := by
  rcases mem_projMatrixModel_iff.mp hA with ⟨hsymm, hidem, _⟩
  calc
    ∑ i : Fin (M + 1), A (k, i) ^ 2 = ∑ i : Fin (M + 1), A (k, i) * A (i, k) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [sq, hsymm k i]
    _ = A (k, k) := hidem k k

/-- Every diagonal entry of `A ∈ projMatrixModel M` is nonnegative. -/
theorem diag_nonneg {M : ℕ} {A : (Fin (M + 1) × Fin (M + 1)) → ℝ}
    (hA : A ∈ projMatrixModel M) (k : Fin (M + 1)) : 0 ≤ A (k, k) := by
  rw [← sum_sq_row_eq_diag hA k]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Every diagonal entry of `A ∈ projMatrixModel M` is at most `1`. -/
theorem diag_le_one {M : ℕ} {A : (Fin (M + 1) × Fin (M + 1)) → ℝ}
    (hA : A ∈ projMatrixModel M) (k : Fin (M + 1)) : A (k, k) ≤ 1 := by
  have htr : ∑ i : Fin (M + 1), A (i, i) = 1 := (mem_projMatrixModel_iff.mp hA).2.2
  rw [← htr]
  exact Finset.single_le_sum (fun i _ ↦ diag_nonneg hA i) (Finset.mem_univ k)

/-- Every entry of `A ∈ projMatrixModel M` has absolute value at most `1`. -/
theorem abs_entry_le_one {M : ℕ} {A : (Fin (M + 1) × Fin (M + 1)) → ℝ}
    (hA : A ∈ projMatrixModel M) (i j : Fin (M + 1)) : |A (i, j)| ≤ 1 := by
  have hsq : A (i, j) ^ 2 ≤ 1 := calc
    A (i, j) ^ 2 ≤ ∑ r : Fin (M + 1), A (i, r) ^ 2 :=
      Finset.single_le_sum (fun r _ ↦ sq_nonneg (A (i, r))) (Finset.mem_univ j)
    _ = A (i, i) := sum_sq_row_eq_diag hA i
    _ ≤ 1 := diag_le_one hA i
  exact abs_le.mpr
    ⟨by nlinarith [sq_nonneg (A (i, j) + 1)], by nlinarith [sq_nonneg (A (i, j) - 1)]⟩

/-- Elementary Frobenius sum-of-squares rank-one identity for `A ∈ projMatrixModel M`. -/
theorem sum_sq_diag_mul_entry_sub_eq_zero {M : ℕ} {A : (Fin (M + 1) × Fin (M + 1)) → ℝ}
    (hA : A ∈ projMatrixModel M) (k : Fin (M + 1)) :
    ∑ i : Fin (M + 1), ∑ j : Fin (M + 1), (A (k, k) * A (i, j) - A (k, i) * A (k, j)) ^ 2 =
      0 := by
  rcases mem_projMatrixModel_iff.mp hA with ⟨_, hidem, htr⟩
  have hexp : ∀ i j : Fin (M + 1),
      (A (k, k) * A (i, j) - A (k, i) * A (k, j)) ^ 2 =
        A (k, k) ^ 2 * A (i, j) ^ 2 - 2 * A (k, k) * (A (k, i) * A (i, j) * A (k, j)) +
          A (k, i) ^ 2 * A (k, j) ^ 2 := fun i j ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 :
      ∑ i : Fin (M + 1), ∑ j : Fin (M + 1), A (k, k) ^ 2 * A (i, j) ^ 2 = A (k, k) ^ 2 := by
    simp_rw [← Finset.mul_sum]
    simp only [sum_sq_row_eq_diag hA, htr, mul_one]
  have h2 :
      ∑ i : Fin (M + 1), ∑ j : Fin (M + 1),
          2 * A (k, k) * (A (k, i) * A (i, j) * A (k, j)) = 2 * A (k, k) ^ 2 := by
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner :
        ∑ j : Fin (M + 1), ∑ i : Fin (M + 1), A (k, i) * A (i, j) * A (k, j) = A (k, k) := calc
      ∑ j : Fin (M + 1), ∑ i : Fin (M + 1), A (k, i) * A (i, j) * A (k, j)
          = ∑ j : Fin (M + 1), (∑ i : Fin (M + 1), A (k, i) * A (i, j)) * A (k, j) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
      _ = ∑ j : Fin (M + 1), A (k, j) ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hidem k j, sq]
      _ = A (k, k) := sum_sq_row_eq_diag hA k
    rw [hinner]
    ring
  have h3 :
      ∑ i : Fin (M + 1), ∑ j : Fin (M + 1), A (k, i) ^ 2 * A (k, j) ^ 2 = A (k, k) ^ 2 := by
    simp_rw [← Finset.mul_sum, sum_sq_row_eq_diag hA]
    rw [← Finset.sum_mul, sum_sq_row_eq_diag hA, sq]
  rw [h1, h2, h3]
  ring

/-- Rank-one minor identity: for every `A ∈ projMatrixModel M` and `k, i, j`,
`A (k, k) * A (i, j) = A (k, i) * A (k, j)`. -/
theorem diag_mul_entry_eq {M : ℕ} {A : (Fin (M + 1) × Fin (M + 1)) → ℝ}
    (hA : A ∈ projMatrixModel M) (k i j : Fin (M + 1)) :
    A (k, k) * A (i, j) = A (k, i) * A (k, j) := by
  have houter := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp (sum_sq_diag_mul_entry_sub_eq_zero hA k) i
    (Finset.mem_univ i)
  have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp houter j
    (Finset.mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hinner)

/-- If the `k`-th diagonal entry of `A ∈ projMatrixModel M` vanishes, then the entire `k`-th row
vanishes. -/
theorem entry_eq_zero_of_diag_eq_zero {M : ℕ} {A : (Fin (M + 1) × Fin (M + 1)) → ℝ}
    (hA : A ∈ projMatrixModel M) {k : Fin (M + 1)} (hk : A (k, k) = 0) (i : Fin (M + 1)) :
    A (k, i) = 0 := by
  have hle : A (k, i) ^ 2 ≤ 0 := calc
    A (k, i) ^ 2 ≤ ∑ r : Fin (M + 1), A (k, r) ^ 2 :=
      Finset.single_le_sum (fun r _ ↦ sq_nonneg (A (k, r))) (Finset.mem_univ i)
    _ = A (k, k) := sum_sq_row_eq_diag hA k
    _ = 0 := hk
  exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))

/-- Every `A ∈ projMatrixModel M` has at least one nonzero diagonal entry. -/
theorem exists_diag_ne_zero_of_mem_projMatrixModel {M : ℕ}
    {A : (Fin (M + 1) × Fin (M + 1)) → ℝ} (hA : A ∈ projMatrixModel M) :
    ∃ k : Fin (M + 1), A (k, k) ≠ 0 := by
  have htr : ∑ i : Fin (M + 1), A (i, i) ≠ 0 := by
    rw [(mem_projMatrixModel_iff.mp hA).2.2]
    exact one_ne_zero
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero htr
  exact ⟨k, hk⟩

/-- `projMatrixModel M` is a real algebraic set. -/
theorem isAlgebraicSet_projMatrixModel (M : ℕ) : IsAlgebraicSet ℝ (projMatrixModel M) := by
  have heq :
      projMatrixModel M =
        (⋂ i : Fin (M + 1), ⋂ j : Fin (M + 1),
          {A | eval A (X (i, j) - X (j, i) : MvPolynomial (Fin (M + 1) × Fin (M + 1)) ℝ) = 0}) ∩
        (⋂ i : Fin (M + 1), ⋂ j : Fin (M + 1),
          {A | eval A ((∑ k : Fin (M + 1), X (i, k) * X (k, j)) - X (i, j) :
            MvPolynomial (Fin (M + 1) × Fin (M + 1)) ℝ) = 0}) ∩
        {A | eval A ((∑ i : Fin (M + 1), X (i, i)) - 1 :
          MvPolynomial (Fin (M + 1) × Fin (M + 1)) ℝ) = 0} := by
    ext A
    simp [mem_projMatrixModel_iff, sub_eq_zero, and_assoc]
  rw [heq]
  refine (IsAlgebraicSet.inter (IsAlgebraicSet.iInter fun i ↦ IsAlgebraicSet.iInter fun j ↦
    isAlgebraicSet_iff_exists_eval_eq_zero.mpr ⟨_, rfl⟩)
    (IsAlgebraicSet.iInter fun i ↦ IsAlgebraicSet.iInter fun j ↦
      isAlgebraicSet_iff_exists_eval_eq_zero.mpr ⟨_, rfl⟩)).inter
    (isAlgebraicSet_iff_exists_eval_eq_zero.mpr ⟨_, rfl⟩)

/-- `projMatrixModel M` is compact in `(Fin (M + 1) × Fin (M + 1)) → ℝ`. -/
theorem isCompact_projMatrixModel (M : ℕ) : IsCompact (projMatrixModel M) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Fin (M + 1) × Fin (M + 1) ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    (isAlgebraicSet_projMatrixModel M).isClosed fun A hA p _ ↦ ?_
  exact abs_le.mp (abs_entry_le_one hA p.1 p.2)

/-- Subtype `projMatrixModel M` is a compact topological space. -/
instance instCompactSpaceProjMatrixModel (M : ℕ) : CompactSpace (projMatrixModel M) :=
  isCompact_iff_compactSpace.mp (isCompact_projMatrixModel M)

/-- `projMatrixModelFin M` is a real algebraic set. -/
theorem isAlgebraicSet_projMatrixModelFin (M : ℕ) : IsAlgebraicSet ℝ (projMatrixModelFin M) :=
  (isAlgebraicSet_preimage_comp_equiv finProdFinEquiv).mpr (isAlgebraicSet_projMatrixModel M)

/-- `projMatrixModelFin M` is compact in `Fin ((M + 1) * (M + 1)) → ℝ`. -/
theorem isCompact_projMatrixModelFin (M : ℕ) : IsCompact (projMatrixModelFin M) := by
  have himg :
      (fun x : (Fin (M + 1) × Fin (M + 1)) → ℝ ↦ x ∘ finProdFinEquiv.symm) ''
        projMatrixModel M = projMatrixModelFin M := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨y ∘ finProdFinEquiv, hy, funext fun j ↦ ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      rw [mem_projMatrixModelFin_iff]
      have hcomp : (x ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv = x :=
        funext fun p ↦ by rw [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply]
      rwa [hcomp]
    · dsimp only
      rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply]
  rw [← himg]
  exact (isCompact_projMatrixModel M).image (continuous_pi fun _ ↦ continuous_apply _)

/-- Subtype `projMatrixModelFin M` is a compact topological space. -/
instance instCompactSpaceProjMatrixModelFin (M : ℕ) : CompactSpace (projMatrixModelFin M) :=
  isCompact_iff_compactSpace.mp (isCompact_projMatrixModelFin M)

end ModelAndIdentities

/-! ### 2. Veronese projection map and standard affine charts -/

section VeroneseAndCharts

private lemma sum_sq_pos_of_ne_zero {M : ℕ} {v : Fin (M + 1) → ℝ} (hv : v ≠ 0) :
    0 < ∑ k : Fin (M + 1), v k ^ 2 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  exact lt_of_lt_of_le (sq_pos_iff.mpr hk)
    (Finset.single_le_sum (fun r _ ↦ sq_nonneg (v r)) (Finset.mem_univ k))

private lemma insertNth_one_ne_zero {M : ℕ} (k : Fin (M + 1)) (w : Fin M → ℝ) :
    Fin.insertNth (α := fun _ ↦ ℝ) k 1 w ≠ 0 := fun h ↦ by
  have h0 := congrFun h k
  simp only [Fin.insertNth_apply_same, Pi.zero_apply] at h0
  exact one_ne_zero h0

private lemma sum_sq_insertNth_one_ne_zero {M : ℕ} (k : Fin (M + 1)) (w : Fin M → ℝ) :
    ∑ r : Fin (M + 1), Fin.insertNth (α := fun _ ↦ ℝ) k 1 w r ^ 2 ≠ 0 :=
  (sum_sq_pos_of_ne_zero (insertNth_one_ne_zero k w)).ne'

/-- Rank-one orthogonal projector map sending `v : Fin (M + 1) → ℝ` to the matrix
`(i, j) ↦ v i * v j / ∑ k, v k ^ 2`. -/
noncomputable def projMatrixMap (M : ℕ) (v : Fin (M + 1) → ℝ) :
    (Fin (M + 1) × Fin (M + 1)) → ℝ :=
  fun p ↦ v p.1 * v p.2 / ∑ k : Fin (M + 1), v k ^ 2

/-- Definitional formula for `MvPolynomial.projMatrixMap`. -/
theorem projMatrixMap_def (M : ℕ) (v : Fin (M + 1) → ℝ) :
    projMatrixMap M v = fun p ↦ v p.1 * v p.2 / ∑ k : Fin (M + 1), v k ^ 2 := by rfl

/-- Entrywise evaluation formula for `MvPolynomial.projMatrixMap`. -/
@[simp, grind =]
theorem projMatrixMap_apply (M : ℕ) (v : Fin (M + 1) → ℝ) (i j : Fin (M + 1)) :
    projMatrixMap M v (i, j) = v i * v j / ∑ k : Fin (M + 1), v k ^ 2 := by rfl

/-- For every nonzero vector `v`, `projMatrixMap M v` lies in `projMatrixModel M`. -/
theorem projMatrixMap_mem {M : ℕ} {v : Fin (M + 1) → ℝ} (hv : v ≠ 0) :
    projMatrixMap M v ∈ projMatrixModel M := by
  have hS : ∑ k : Fin (M + 1), v k ^ 2 ≠ 0 := (sum_sq_pos_of_ne_zero hv).ne'
  refine mem_projMatrixModel_iff.mpr ⟨fun i j ↦ ?_, fun i j ↦ ?_, ?_⟩
  · simp only [projMatrixMap_apply, mul_comm]
  · simp only [projMatrixMap_apply]
    calc
      ∑ k : Fin (M + 1), (v i * v k / ∑ r, v r ^ 2) * (v k * v j / ∑ r, v r ^ 2)
          = ∑ k : Fin (M + 1), (v i * v j / (∑ r, v r ^ 2) ^ 2) * v k ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (v i * v j / (∑ r, v r ^ 2) ^ 2) * ∑ k : Fin (M + 1), v k ^ 2 :=
            (Finset.mul_sum _ _ _).symm
      _ = v i * v j / ∑ r, v r ^ 2 := by field_simp [hS]
  · simp only [projMatrixMap_apply, ← Finset.sum_div]
    have hsq : ∑ i : Fin (M + 1), v i * v i = ∑ i : Fin (M + 1), v i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (sq (v i)).symm
    rw [hsq, div_self hS]

/-- Rescaling a vector by a nonzero scalar preserves `projMatrixMap`. -/
theorem projMatrixMap_smul {M : ℕ} {c : ℝ} (hc : c ≠ 0) (v : Fin (M + 1) → ℝ) :
    projMatrixMap M (c • v) = projMatrixMap M v := by
  by_cases hv : v = 0
  · subst hv
    simp [projMatrixMap_def]
  have hS : ∑ k : Fin (M + 1), v k ^ 2 ≠ 0 := (sum_sq_pos_of_ne_zero hv).ne'
  ext ⟨i, j⟩
  simp only [projMatrixMap_apply, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  field_simp [hc, hS]

/-- Two nonzero vectors have the same `projMatrixMap` image iff they differ by a nonzero scalar. -/
theorem projMatrixMap_eq_iff {M : ℕ} {v w : Fin (M + 1) → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) :
    projMatrixMap M v = projMatrixMap M w ↔ ∃ c : ℝ, c ≠ 0 ∧ v = c • w := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨k, hvk⟩ := Function.ne_iff.mp hv
    have hSv : ∑ r : Fin (M + 1), v r ^ 2 ≠ 0 := (sum_sq_pos_of_ne_zero hv).ne'
    have hSw_pos : 0 < ∑ r : Fin (M + 1), w r ^ 2 := sum_sq_pos_of_ne_zero hw
    have hSw : ∑ r : Fin (M + 1), w r ^ 2 ≠ 0 := hSw_pos.ne'
    have hkk : v k * v k / ∑ r, v r ^ 2 = w k * w k / ∑ r, w r ^ 2 := by
      simpa [projMatrixMap_apply] using congrFun h (k, k)
    have hwk : w k ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_div] at hkk
      have hpos : 0 < v k * v k / ∑ r, v r ^ 2 :=
        div_pos (mul_self_pos.mpr hvk) (sum_sq_pos_of_ne_zero hv)
      linarith
    refine ⟨v k / w k, div_ne_zero hvk hwk, funext fun i ↦ ?_⟩
    have hki : v k * v i / ∑ r, v r ^ 2 = w k * w i / ∑ r, w r ^ 2 := by
      simpa [projMatrixMap_apply] using congrFun h (k, i)
    have hki' : v k * v i * ∑ r, w r ^ 2 = w k * w i * ∑ r, v r ^ 2 :=
      (div_eq_div_iff hSv hSw).mp hki
    have hkk' : v k * v k * ∑ r, w r ^ 2 = w k * w k * ∑ r, v r ^ 2 :=
      (div_eq_div_iff hSv hSw).mp hkk
    have hprod : (v k * ∑ r, w r ^ 2) * (v i * w k - v k * w i) = 0 := calc
      (v k * ∑ r, w r ^ 2) * (v i * w k - v k * w i)
          = (v k * v i * ∑ r, w r ^ 2) * w k - (v k * v k * ∑ r, w r ^ 2) * w i := by ring
      _ = (w k * w i * ∑ r, v r ^ 2) * w k - (w k * w k * ∑ r, v r ^ 2) * w i := by
          rw [hki', hkk']
      _ = 0 := by ring
    have heq : v i * w k = v k * w i :=
      sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hvk hSw))
    calc
      v i = (v i * w k) / w k := (mul_div_cancel_right₀ _ hwk).symm
      _ = (v k * w i) / w k := by rw [heq]
      _ = (v k / w k) * w i := by ring
  · rintro ⟨c, hc, rfl⟩
    exact projMatrixMap_smul hc w

/-- Specialization of `projMatrixMap_eq_iff` to chart vectors `Fin.insertNth i 1 w`. -/
theorem projMatrixMap_insertNth_eq_iff {M : ℕ} {i k : Fin (M + 1)} {w u : Fin M → ℝ} :
    projMatrixMap M (i.insertNth 1 w) = projMatrixMap M (k.insertNth 1 u) ↔
      ∃ c : ℝ, c ≠ 0 ∧
        Fin.insertNth (α := fun _ ↦ ℝ) i 1 w = c • Fin.insertNth (α := fun _ ↦ ℝ) k 1 u :=
  projMatrixMap_eq_iff (insertNth_one_ne_zero i w) (insertNth_one_ne_zero k u)

/-- Forward `k`-th affine chart map `Fin M → ℝ` into `projMatrixModel M`. -/
noncomputable def projMatrixChartForward (M : ℕ) (k : Fin (M + 1)) (w : Fin M → ℝ) :
    (Fin (M + 1) × Fin (M + 1)) → ℝ :=
  projMatrixMap M (k.insertNth 1 w)

/-- Definitional formula for `MvPolynomial.projMatrixChartForward`. -/
theorem projMatrixChartForward_def (M : ℕ) (k : Fin (M + 1)) (w : Fin M → ℝ) :
    projMatrixChartForward M k w = projMatrixMap M (k.insertNth 1 w) := by rfl

/-- Entrywise evaluation formula for `MvPolynomial.projMatrixChartForward`. -/
theorem projMatrixChartForward_apply (M : ℕ) (k : Fin (M + 1)) (w : Fin M → ℝ)
    (i j : Fin (M + 1)) :
    projMatrixChartForward M k w (i, j) = projMatrixMap M (k.insertNth 1 w) (i, j) := by rfl

/-- Every point in the image of `projMatrixChartForward M k` lies in `projMatrixModel M` with
nonzero `(k, k)` entry. -/
theorem projMatrixChartForward_mem (M : ℕ) (k : Fin (M + 1)) (w : Fin M → ℝ) :
    projMatrixChartForward M k w ∈ {A ∈ projMatrixModel M | A (k, k) ≠ 0} := by
  refine ⟨projMatrixMap_mem (insertNth_one_ne_zero k w), ?_⟩
  rw [projMatrixChartForward_apply, projMatrixMap_apply, Fin.insertNth_apply_same, mul_one]
  exact div_ne_zero one_ne_zero (sum_sq_insertNth_one_ne_zero k w)

/-- Backward `k`-th affine chart map extracting `j ↦ A (k, k.succAbove j) / A (k, k)`. -/
noncomputable def projMatrixChartBackward (M : ℕ) (k : Fin (M + 1))
    (A : (Fin (M + 1) × Fin (M + 1)) → ℝ) : Fin M → ℝ :=
  fun j ↦ A (k, k.succAbove j) / A (k, k)

/-- Definitional formula for `MvPolynomial.projMatrixChartBackward`. -/
theorem projMatrixChartBackward_def (M : ℕ) (k : Fin (M + 1))
    (A : (Fin (M + 1) × Fin (M + 1)) → ℝ) :
    projMatrixChartBackward M k A = fun j ↦ A (k, k.succAbove j) / A (k, k) := by rfl

/-- Coordinate evaluation formula for `MvPolynomial.projMatrixChartBackward`. -/
@[simp, grind =]
theorem projMatrixChartBackward_apply (M : ℕ) (k : Fin (M + 1))
    (A : (Fin (M + 1) × Fin (M + 1)) → ℝ) (j : Fin M) :
    projMatrixChartBackward M k A j = A (k, k.succAbove j) / A (k, k) := by rfl

/-- Left inverse relation for the `k`-th affine chart on `projMatrixModel M`. -/
@[simp]
theorem projMatrixChartBackward_projMatrixChartForward (M : ℕ) (k : Fin (M + 1))
    (w : Fin M → ℝ) :
    projMatrixChartBackward M k (projMatrixChartForward M k w) = w := by
  have hS := sum_sq_insertNth_one_ne_zero k w
  ext j
  rw [projMatrixChartBackward_apply, projMatrixChartForward_apply, projMatrixMap_apply,
    projMatrixChartForward_apply, projMatrixMap_apply, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]
  field_simp [hS]

/-- Right inverse relation on `{A ∈ projMatrixModel M | A (k, k) ≠ 0}` via `diag_mul_entry_eq`. -/
theorem projMatrixChartForward_projMatrixChartBackward {M : ℕ} {k : Fin (M + 1)}
    {A : (Fin (M + 1) × Fin (M + 1)) → ℝ} (hA : A ∈ projMatrixModel M) (hk : A (k, k) ≠ 0) :
    projMatrixChartForward M k (projMatrixChartBackward M k A) = A := by
  let v : Fin (M + 1) → ℝ := k.insertNth 1 (projMatrixChartBackward M k A)
  have hv_eq : ∀ r : Fin (M + 1), v r = A (k, r) / A (k, k) := fun r ↦
    Fin.succAboveCases k (by simp [v, div_self hk])
      (fun j ↦ by simp [v, projMatrixChartBackward_apply]) r
  have hS : ∑ r : Fin (M + 1), v r ^ 2 = (A (k, k))⁻¹ := calc
    ∑ r : Fin (M + 1), v r ^ 2 = ∑ r : Fin (M + 1), A (k, r) ^ 2 / A (k, k) ^ 2 :=
      Finset.sum_congr rfl fun r _ ↦ by rw [hv_eq r, div_pow]
    _ = (∑ r : Fin (M + 1), A (k, r) ^ 2) / A (k, k) ^ 2 := (Finset.sum_div _ _ _).symm
    _ = A (k, k) / A (k, k) ^ 2 := by rw [sum_sq_row_eq_diag hA k]
    _ = (A (k, k))⁻¹ := by field_simp [hk]
  ext ⟨i, j⟩
  rw [projMatrixChartForward_apply, projMatrixMap_apply]
  change v i * v j / ∑ r : Fin (M + 1), v r ^ 2 = A (i, j)
  rw [hv_eq i, hv_eq j, hS]
  calc
    (A (k, i) / A (k, k)) * (A (k, j) / A (k, k)) / (A (k, k))⁻¹
        = (A (k, i) * A (k, j)) / A (k, k) := by field_simp [hk]
    _ = (A (k, k) * A (i, j)) / A (k, k) := by rw [diag_mul_entry_eq hA k i j]
    _ = A (i, j) := mul_div_cancel_left₀ _ hk

private noncomputable def chartCoordPoly (M : ℕ) (k r : Fin (M + 1)) : MvPolynomial (Fin M) ℝ :=
  k.insertNth (α := fun _ ↦ MvPolynomial (Fin M) ℝ) 1 X r

private theorem eval_chartCoordPoly (M : ℕ) (k r : Fin (M + 1)) (w : Fin M → ℝ) :
    eval w (chartCoordPoly M k r) = Fin.insertNth (α := fun _ ↦ ℝ) k 1 w r :=
  Fin.succAboveCases k (by simp [chartCoordPoly]) (fun j ↦ by simp [chartCoordPoly]) r

/-- Each standard open chart `{A ∈ projMatrixModel M | A (k, k) ≠ 0}` is biregularly isomorphic
to `univ : Set (Fin M → ℝ)`. -/
theorem areBiregularlyIsomorphic_projMatrixChart (M : ℕ) (k : Fin (M + 1)) :
    AreBiregularlyIsomorphic (univ : Set (Fin M → ℝ))
      {A ∈ projMatrixModel M | A (k, k) ≠ 0} := by
  let U : Set ((Fin (M + 1) × Fin (M + 1)) → ℝ) := {A ∈ projMatrixModel M | A (k, k) ≠ 0}
  let f : ↥(univ : Set (Fin M → ℝ)) → ↥U := fun w ↦
    ⟨projMatrixChartForward M k w.val, projMatrixChartForward_mem M k w.val⟩
  let g : ↥U → ↥(univ : Set (Fin M → ℝ)) := fun A ↦
    ⟨projMatrixChartBackward M k A.val, mem_univ _⟩
  let Q : MvPolynomial (Fin M) ℝ := ∑ r : Fin (M + 1), chartCoordPoly M k r ^ 2
  have hQ : ∀ w : ↥(univ : Set (Fin M → ℝ)), eval w.val Q ≠ 0 := fun w ↦ by
    simpa [Q, eval_chartCoordPoly] using sum_sq_insertNth_one_ne_zero k w.val
  have hf : IsRegularMap f := fun p ↦
    (IsRegularFunction.div_mvPolynomial (P := chartCoordPoly M k p.1 * chartCoordPoly M k p.2)
      hQ).congr fun w ↦ by
        simp [f, projMatrixChartForward_def, projMatrixMap_def, eval_chartCoordPoly, Q]
  have hg : IsRegularMap g := fun j ↦
    (IsRegularFunction.div_mvPolynomial (P := X (k, k.succAbove j)) (Q := X (k, k))
      fun A ↦ by simpa using A.property.2).congr fun A ↦ by
        simp [g, projMatrixChartBackward_apply]
  refine ⟨f, g, hf, hg, funext fun w ↦ Subtype.ext ?_, funext fun A ↦ Subtype.ext ?_⟩
  · exact projMatrixChartBackward_projMatrixChartForward M k w.val
  · exact projMatrixChartForward_projMatrixChartBackward A.property.1 A.property.2

/-- Each standard chart `{A ∈ projMatrixModel M | A (k, k) ≠ 0}` is Zariski-open in
`projMatrixModel M`. -/
theorem isZariskiOpenIn_projMatrixChart (M : ℕ) (k : Fin (M + 1)) :
    IsZariskiOpenIn {A ∈ projMatrixModel M | A (k, k) ≠ 0} (projMatrixModel M) :=
  ⟨{A | eval A (X (k, k) : MvPolynomial (Fin (M + 1) × Fin (M + 1)) ℝ) = 0},
    isAlgebraicSet_iff_exists_eval_eq_zero.mpr ⟨X (k, k), rfl⟩, by ext A; simp⟩

end VeroneseAndCharts

/-! ### 3. Homeomorphism to `(projectiveSpace ℝ M).Analytification ℝ` -/

section AnalytificationHomeomorph

private noncomputable def toProjMatrixModel (M : ℕ)
    (p : (projectiveSpace ℝ M).Analytification ℝ) : projMatrixModel M := by
  classical
  have hex : ∃ k : Fin (M + 1), p ∈ Set.range (projectiveSpaceChartEmbedding ℝ M k) := by
    have hmem : p ∈ ⋃ k : Fin (M + 1), Set.range (projectiveSpaceChartEmbedding ℝ M k) := by
      rw [iUnion_range_projectiveSpaceChartEmbedding]
      exact Set.mem_univ p
    exact Set.mem_iUnion.mp hmem
  exact ⟨projMatrixChartForward M hex.choose hex.choose_spec.choose,
    (projMatrixChartForward_mem M hex.choose hex.choose_spec.choose).1⟩

private theorem toProjMatrixModel_chart (M : ℕ) (k : Fin (M + 1)) (w : Fin M → ℝ) :
    (toProjMatrixModel M (projectiveSpaceChartEmbedding ℝ M k w) :
      (Fin (M + 1) × Fin (M + 1)) → ℝ) = projMatrixChartForward M k w := by
  classical
  set p := projectiveSpaceChartEmbedding ℝ M k w
  have hex : ∃ i : Fin (M + 1), p ∈ Set.range (projectiveSpaceChartEmbedding ℝ M i) :=
    ⟨k, w, rfl⟩
  have hrel := projectiveSpaceChartEmbedding_eq_iff.mp hex.choose_spec.choose_spec
  exact projMatrixMap_insertNth_eq_iff.mpr hrel

private noncomputable def ofProjMatrixModel (M : ℕ) (A : projMatrixModel M) :
    (projectiveSpace ℝ M).Analytification ℝ := by
  classical
  have h := exists_diag_ne_zero_of_mem_projMatrixModel A.property
  exact projectiveSpaceChartEmbedding ℝ M h.choose (projMatrixChartBackward M h.choose A.val)

private theorem ofProjMatrixModel_eq_of_diag_ne_zero {M : ℕ} {A : projMatrixModel M}
    {k : Fin (M + 1)} (hk : A.val (k, k) ≠ 0) :
    ofProjMatrixModel M A =
      projectiveSpaceChartEmbedding ℝ M k (projMatrixChartBackward M k A.val) := by
  classical
  set h := exists_diag_ne_zero_of_mem_projMatrixModel A.property
  refine projectiveSpaceChartEmbedding_eq_iff.mpr (projMatrixMap_insertNth_eq_iff.mp ?_)
  change projMatrixChartForward M h.choose (projMatrixChartBackward M h.choose A.val) =
    projMatrixChartForward M k (projMatrixChartBackward M k A.val)
  rw [projMatrixChartForward_projMatrixChartBackward A.property h.choose_spec,
    projMatrixChartForward_projMatrixChartBackward A.property hk]

private noncomputable def projMatrixEquivProjectiveSpace (M : ℕ) :
    (projectiveSpace ℝ M).Analytification ℝ ≃ projMatrixModel M where
  toFun := toProjMatrixModel M
  invFun := ofProjMatrixModel M
  left_inv p := by
    have hmem : p ∈ ⋃ k : Fin (M + 1), Set.range (projectiveSpaceChartEmbedding ℝ M k) := by
      rw [iUnion_range_projectiveSpaceChartEmbedding]
      exact Set.mem_univ p
    obtain ⟨k, w, rfl⟩ := Set.mem_iUnion.mp hmem
    have hval : (toProjMatrixModel M (projectiveSpaceChartEmbedding ℝ M k w) :
        (Fin (M + 1) × Fin (M + 1)) → ℝ) = projMatrixChartForward M k w :=
      toProjMatrixModel_chart M k w
    have hk : (toProjMatrixModel M (projectiveSpaceChartEmbedding ℝ M k w)).val (k, k) ≠ 0 := by
      rw [hval]
      exact (projMatrixChartForward_mem M k w).2
    rw [ofProjMatrixModel_eq_of_diag_ne_zero hk, hval,
      projMatrixChartBackward_projMatrixChartForward]
  right_inv A := by
    obtain ⟨k, hk⟩ := exists_diag_ne_zero_of_mem_projMatrixModel A.property
    rw [ofProjMatrixModel_eq_of_diag_ne_zero hk]
    exact Subtype.ext ((toProjMatrixModel_chart M k _).trans
      (projMatrixChartForward_projMatrixChartBackward A.property hk))

private theorem continuous_projMatrixChartForward_subtype (M : ℕ) (k : Fin (M + 1)) :
    Continuous fun w : Fin M → ℝ ↦
      (⟨projMatrixChartForward M k w, (projMatrixChartForward_mem M k w).1⟩ :
        projMatrixModel M) := by
  refine Continuous.subtype_mk (continuous_pi fun p ↦ ?_) _
  have hcoord : ∀ r : Fin (M + 1),
      Continuous fun w : Fin M → ℝ ↦ Fin.insertNth (α := fun _ ↦ ℝ) k 1 w r := fun r ↦
    Fin.succAboveCases k
      (by simpa using (continuous_const : Continuous fun _ : Fin M → ℝ ↦ (1 : ℝ)))
      (fun j ↦ by simpa using continuous_apply j) r
  refine Continuous.div ((hcoord p.1).mul (hcoord p.2))
    (continuous_finsetSum Finset.univ fun r _ ↦ (hcoord r).pow 2)
    (sum_sq_insertNth_one_ne_zero k)

/-- Canonical homeomorphism between the real analytification
`(AlgebraicGeometry.projectiveSpace ℝ M).Analytification ℝ` and `MvPolynomial.projMatrixModel M`. -/
noncomputable def projMatrixHomeomorphProjectiveSpace (M : ℕ) :
    (AlgebraicGeometry.projectiveSpace ℝ M).Analytification ℝ ≃ₜ projMatrixModel M := by
  refine Continuous.homeoOfEquivCompactToT2 (f := projMatrixEquivProjectiveSpace M) ?_
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  have hmem : p ∈ ⋃ k : Fin (M + 1), Set.range (projectiveSpaceChartEmbedding ℝ M k) := by
    rw [iUnion_range_projectiveSpaceChartEmbedding]
    exact Set.mem_univ p
  obtain ⟨k, hp⟩ := Set.mem_iUnion.mp hmem
  let e := isOpenEmbedding_projectiveSpaceChartEmbedding ℝ M k
  let φ : Set.range (projectiveSpaceChartEmbedding ℝ M k) → projMatrixModel M :=
    fun x ↦ ⟨projMatrixChartForward M k (e.toIsEmbedding.toHomeomorph.symm x),
      (projMatrixChartForward_mem M k _).1⟩
  have hφ : Continuous φ :=
    (continuous_projMatrixChartForward_subtype M k).comp
      e.toIsEmbedding.toHomeomorph.symm.continuous
  have hcongr : ContinuousOn (projMatrixEquivProjectiveSpace M)
      (Set.range (projectiveSpaceChartEmbedding ℝ M k)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hφ.congr fun x ↦ Subtype.ext ?_
    have hx : projectiveSpaceChartEmbedding ℝ M k (e.toIsEmbedding.toHomeomorph.symm x) = x.val :=
      congrArg Subtype.val (e.toIsEmbedding.toHomeomorph.apply_symm_apply x)
    change projMatrixChartForward M k (e.toIsEmbedding.toHomeomorph.symm x) =
      (toProjMatrixModel M x.val : (Fin (M + 1) × Fin (M + 1)) → ℝ)
    rw [← hx, toProjMatrixModel_chart]
  exact hcongr.continuousAt (e.isOpen_range.mem_nhds hp)

/-- Action of `projMatrixHomeomorphProjectiveSpace M` on the `k`-th standard affine chart. -/
@[simp, grind =]
theorem projMatrixHomeomorphProjectiveSpace_chart (M : ℕ) (k : Fin (M + 1)) (w : Fin M → ℝ) :
    projMatrixHomeomorphProjectiveSpace M (projectiveSpaceChartEmbedding ℝ M k w) =
      ⟨projMatrixChartForward M k w, (projMatrixChartForward_mem M k w).1⟩ :=
  Subtype.ext (toProjMatrixModel_chart M k w)

/-- Underlying matrix value of `projMatrixHomeomorphProjectiveSpace M` on the `k`-th chart. -/
theorem projMatrixHomeomorphProjectiveSpace_val_chart (M : ℕ) (k : Fin (M + 1)) (w : Fin M → ℝ) :
    (projMatrixHomeomorphProjectiveSpace M (projectiveSpaceChartEmbedding ℝ M k w) :
      (Fin (M + 1) × Fin (M + 1)) → ℝ) = projMatrixChartForward M k w :=
  toProjMatrixModel_chart M k w

/-- Action of `(projMatrixHomeomorphProjectiveSpace M).symm` on `projMatrixChartForward M k w`. -/
@[simp, grind =]
theorem projMatrixHomeomorphProjectiveSpace_symm_chart (M : ℕ) (k : Fin (M + 1))
    (w : Fin M → ℝ) :
    (projMatrixHomeomorphProjectiveSpace M).symm
        ⟨projMatrixChartForward M k w, (projMatrixChartForward_mem M k w).1⟩ =
      projectiveSpaceChartEmbedding ℝ M k w :=
  (projMatrixHomeomorphProjectiveSpace M).symm_apply_eq.mpr
    (projMatrixHomeomorphProjectiveSpace_chart M k w).symm

/-- Image of the `k`-th standard affine chart under `projMatrixHomeomorphProjectiveSpace M`. -/
@[simp]
theorem image_projMatrixHomeomorphProjectiveSpace_range_chart (M : ℕ) (k : Fin (M + 1)) :
    projMatrixHomeomorphProjectiveSpace M '' Set.range (projectiveSpaceChartEmbedding ℝ M k) =
      {A : projMatrixModel M | A.val (k, k) ≠ 0} := by
  ext A
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    change (projMatrixHomeomorphProjectiveSpace M (projectiveSpaceChartEmbedding ℝ M k w)).val
      (k, k) ≠ 0
    rw [projMatrixHomeomorphProjectiveSpace_val_chart]
    exact (projMatrixChartForward_mem M k w).2
  · intro hA
    refine ⟨projectiveSpaceChartEmbedding ℝ M k (projMatrixChartBackward M k A.val), ⟨_, rfl⟩, ?_⟩
    exact Subtype.ext ((projMatrixHomeomorphProjectiveSpace_val_chart M k _).trans
      (projMatrixChartForward_projMatrixChartBackward A.property hA))

/-- Ambient image of the `k`-th standard affine chart in `(Fin (M + 1) × Fin (M + 1)) → ℝ`. -/
theorem image_val_projMatrixHomeomorphProjectiveSpace_range_chart (M : ℕ) (k : Fin (M + 1)) :
    Subtype.val '' (projMatrixHomeomorphProjectiveSpace M ''
        Set.range (projectiveSpaceChartEmbedding ℝ M k)) =
      {A ∈ projMatrixModel M | A (k, k) ≠ 0} := by
  rw [image_projMatrixHomeomorphProjectiveSpace_range_chart]
  ext A
  refine ⟨?_, fun ⟨hAm, hAk⟩ ↦ ⟨⟨A, hAm⟩, hAk, rfl⟩⟩
  rintro ⟨B, hBk, rfl⟩
  exact ⟨B.property, hBk⟩

end AnalytificationHomeomorph

/-! ### 4. Global algebraic-variety properties (including `M = 0`) -/

section GlobalVarietyProperties

/-- `projMatrixModel M` is nonsingular at every point, for all `M : ℕ` (including `M = 0`). -/
theorem isNonsingular_projMatrixModel (M : ℕ) : IsNonsingular ℝ (projMatrixModel M) := by
  intro x
  obtain ⟨k, hk⟩ := exists_diag_ne_zero_of_mem_projMatrixModel x.property
  have hU : IsZariskiOpenIn {A ∈ projMatrixModel M | A (k, k) ≠ 0} (projMatrixModel M) :=
    isZariskiOpenIn_projMatrixChart M k
  obtain ⟨i, r, hi, hr, hri, hir⟩ := (areBiregularlyIsomorphic_projMatrixChart M k).symm
  exact (isNonsingularAt_iff_of_biregular_open hU (isZariskiOpenIn_self (univ : Set (Fin M → ℝ)))
    hi hr hri hir ⟨x.val, ⟨x.property, hk⟩⟩).mpr (isNonsingularAt_univ _)

/-- `projMatrixModel M` is Zariski-irreducible for all `M : ℕ` (including `M = 0`). -/
theorem isZariskiIrreducible_projMatrixModel (M : ℕ) :
    IsZariskiIrreducible (projMatrixModel M) := by
  classical
  let U : Fin (M + 1) → Set ((Fin (M + 1) × Fin (M + 1)) → ℝ) :=
    fun k ↦ {A ∈ projMatrixModel M | A (k, k) ≠ 0}
  have hUopen : ∀ k, IsZariskiOpenIn (U k) (projMatrixModel M) :=
    isZariskiOpenIn_projMatrixChart M
  have hUirr : ∀ k, IsZariskiIrreducible (U k) := fun k ↦
    (areBiregularlyIsomorphic_projMatrixChart M k).isZariskiIrreducible_iff.mp
      isZariskiIrreducible_univ
  have hfin : ∀ S : Finset (Fin (M + 1)), S.Nonempty →
      IsZariskiIrreducible (⋃ k ∈ S, U k) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro h; exact (Finset.not_nonempty_empty h).elim
    | insert i S hiS ih =>
      intro _
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · simpa using hUirr i
      · have ⟨j, hjS⟩ := hSne
        have hij : i ≠ j := fun h ↦ hiS (h ▸ hjS)
        let Y : Set ((Fin (M + 1) × Fin (M + 1)) → ℝ) := ⋃ k ∈ insert i S, U k
        have hYsub : Y ⊆ projMatrixModel M :=
          Set.iUnion₂_subset fun k _ ↦ (hUopen k).subset
        have h1sub : U i ⊆ Y := fun A hA ↦
          Set.mem_biUnion (Finset.mem_insert_self i S) hA
        have h2sub : (⋃ k ∈ S, U k) ⊆ Y := fun A hA ↦ by
          obtain ⟨k, hkS, hkA⟩ := Set.mem_iUnion₂.mp hA
          exact Set.mem_biUnion (Finset.mem_insert_of_mem hkS) hkA
        have h1open : IsZariskiOpenIn (U i) Y := by
          have h := (hUopen i).mono_inter hYsub
          rwa [Set.inter_eq_right.mpr h1sub] at h
        have h2open : IsZariskiOpenIn (⋃ k ∈ S, U k) Y := by
          have hSopen : IsZariskiOpenIn (⋃ k ∈ S, U k) (projMatrixModel M) :=
            IsZariskiOpenIn.biUnion (fun k _ ↦ hUopen k)
          have h := hSopen.mono_inter hYsub
          rwa [Set.inter_eq_right.mpr h2sub] at h
        have hinter : (U i ∩ ⋃ k ∈ S, U k).Nonempty := by
          let v : Fin (M + 1) → ℝ := Pi.single i 1 + Pi.single j 1
          have hvi : v i = 1 := by simp [v, hij]
          have hvj : v j = 1 := by simp [v, hij.symm]
          have hv0 : v ≠ 0 := fun h ↦ one_ne_zero (hvi ▸ congrFun h i)
          have hSpos : 0 < ∑ r : Fin (M + 1), v r ^ 2 := sum_sq_pos_of_ne_zero hv0
          refine ⟨projMatrixMap M v, ⟨projMatrixMap_mem hv0, ?_⟩,
            Set.mem_biUnion hjS ⟨projMatrixMap_mem hv0, ?_⟩⟩
          · rw [projMatrixMap_apply, hvi, mul_one]
            exact div_ne_zero one_ne_zero hSpos.ne'
          · rw [projMatrixMap_apply, hvj, mul_one]
            exact div_ne_zero one_ne_zero hSpos.ne'
        refine IsZariskiIrreducible.of_isZariskiOpenIn_union h1open h2open ?_ hinter (hUirr i)
          (ih hSne)
        intro A hA
        obtain ⟨k, hk, hAk⟩ := Set.mem_iUnion₂.mp hA
        rcases Finset.mem_insert.mp hk with rfl | hkS
        · exact Or.inl hAk
        · exact Or.inr (Set.mem_biUnion hkS hAk)
  have hcov : (⋃ k ∈ (Finset.univ : Finset (Fin (M + 1))), U k) = projMatrixModel M := by
    ext A
    refine ⟨fun h ↦ ?_, fun hA ↦ ?_⟩
    · obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.mp h
      exact hk.1
    · obtain ⟨k, hk⟩ := exists_diag_ne_zero_of_mem_projMatrixModel hA
      exact Set.mem_biUnion (Finset.mem_univ k) ⟨hA, hk⟩
  rw [← hcov]
  exact hfin Finset.univ Finset.univ_nonempty

/-- `projMatrixModel M` is a rational variety for all `M : ℕ` (including `M = 0`). -/
theorem isRationalVariety_projMatrixModel (M : ℕ) : IsRationalVariety (projMatrixModel M) := by
  refine isRationalVariety_iff.mpr ⟨isAlgebraicSet_projMatrixModel M,
    isZariskiIrreducible_projMatrixModel M, M, {A ∈ projMatrixModel M | A (0, 0) ≠ 0}, univ,
    isZariskiOpenIn_projMatrixChart M 0,
    ⟨projMatrixChartForward M 0 0, projMatrixChartForward_mem M 0 0⟩,
    isZariskiOpenIn_self univ, ⟨0, mem_univ _⟩,
    (areBiregularlyIsomorphic_projMatrixChart M 0).symm⟩

/-- `projMatrixModelFin M` is nonsingular for all `M : ℕ`. -/
theorem isNonsingular_projMatrixModelFin (M : ℕ) : IsNonsingular ℝ (projMatrixModelFin M) :=
  (isNonsingular_preimage_comp_equiv_iff finProdFinEquiv (projMatrixModel M)).mpr
    (isNonsingular_projMatrixModel M)

/-- `projMatrixModelFin M` is Zariski-irreducible for all `M : ℕ`. -/
theorem isZariskiIrreducible_projMatrixModelFin (M : ℕ) :
    IsZariskiIrreducible (projMatrixModelFin M) :=
  (areBiregularlyIsomorphic_projMatrixModel_fin M).isZariskiIrreducible_iff.mp
    (isZariskiIrreducible_projMatrixModel M)

/-- `projMatrixModelFin M` is a rational variety for all `M : ℕ`. -/
theorem isRationalVariety_projMatrixModelFin (M : ℕ) :
    IsRationalVariety (projMatrixModelFin M) :=
  (isRationalVariety_projMatrixModel M).of_areBiregularlyIsomorphic
    (isAlgebraicSet_projMatrixModelFin M) (areBiregularlyIsomorphic_projMatrixModel_fin M)

end GlobalVarietyProperties

/-! ### 5. Homogeneous polynomial and projective zero-locus bridge -/

section HomogeneousZeroLocus

/-- Algebra homomorphism embedding `ℝ[X₀, …, X_M]` into matrix polynomials by substituting
`X i ↦ X (k, i)` along row `k`. -/
noncomputable def evalRowPoly (M : ℕ) (k : Fin (M + 1)) :
    MvPolynomial (Fin (M + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin (M + 1) × Fin (M + 1)) ℝ :=
  rename fun i ↦ (k, i)

/-- Definitional formula for `MvPolynomial.evalRowPoly`. -/
theorem evalRowPoly_def (M : ℕ) (k : Fin (M + 1)) :
    evalRowPoly M k = rename fun i ↦ (k, i) := by rfl

/-- Action of `evalRowPoly M k` on coordinate variables `X i`. -/
@[simp]
theorem evalRowPoly_X (M : ℕ) (k i : Fin (M + 1)) :
    evalRowPoly M k (X i) = X (k, i) :=
  rename_X (fun j ↦ (k, j)) i

/-- Evaluating `evalRowPoly M k F` at a matrix `A` evaluates `F` along row `k` of `A`. -/
@[simp]
theorem eval_evalRowPoly (M : ℕ) (k : Fin (M + 1))
    (A : (Fin (M + 1) × Fin (M + 1)) → ℝ) (F : MvPolynomial (Fin (M + 1)) ℝ) :
    eval A (evalRowPoly M k F) = eval (fun i ↦ A (k, i)) F :=
  eval_rename (fun i ↦ (k, i)) A F

/-- Evaluation of `evalRowPoly M k F` at `projMatrixMap M v` for a homogeneous polynomial `F` of
degree `d`. -/
theorem eval_projMatrixMap_evalRowPoly (M : ℕ) (k : Fin (M + 1)) {d : ℕ}
    {F : MvPolynomial (Fin (M + 1)) ℝ} (hF : F ∈ homogeneousSubmodule (Fin (M + 1)) ℝ d)
    (v : Fin (M + 1) → ℝ) :
    eval (projMatrixMap M v) (evalRowPoly M k F) =
      (v k / ∑ r : Fin (M + 1), v r ^ 2) ^ d * eval v F := by
  rw [eval_evalRowPoly]
  have hrow : (fun i : Fin (M + 1) ↦ projMatrixMap M v (k, i)) =
      (v k / ∑ r : Fin (M + 1), v r ^ 2) • v := by
    ext i
    rw [projMatrixMap_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hrow, ((mem_homogeneousSubmodule d F).mp hF).eval_smul]

/-- If `F` is homogeneous of degree `d ≥ 1` and `A ∈ projMatrixModel M` has `A (k, k) = 0`, then
`eval A (evalRowPoly M k F) = 0`. -/
theorem eval_evalRowPoly_eq_zero_of_diag_eq_zero {M : ℕ} {k : Fin (M + 1)} {d : ℕ}
    (hd : 1 ≤ d) {F : MvPolynomial (Fin (M + 1)) ℝ}
    (hF : F ∈ homogeneousSubmodule (Fin (M + 1)) ℝ d)
    {A : (Fin (M + 1) × Fin (M + 1)) → ℝ} (hA : A ∈ projMatrixModel M)
    (hk : A (k, k) = 0) :
    eval A (evalRowPoly M k F) = 0 := by
  rw [eval_evalRowPoly]
  have hrow : (fun i : Fin (M + 1) ↦ A (k, i)) = 0 :=
    funext fun i ↦ entry_eq_zero_of_diag_eq_zero hA hk i
  rw [hrow]
  have h0 : (0 : Fin (M + 1) → ℝ) = (0 : ℝ) • (0 : Fin (M + 1) → ℝ) := (zero_smul ℝ _).symm
  conv_lhs => rw [h0]
  rw [((mem_homogeneousSubmodule d F).mp hF).eval_smul,
    zero_pow (Nat.one_le_iff_ne_zero.mp hd), zero_mul]

/-- Real projective zero locus of a homogeneous ideal `P` inside `projMatrixModel M`. -/
def projModelZeroLocus (M : ℕ)
    (P : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) ℝ)) :
    Set ((Fin (M + 1) × Fin (M + 1)) → ℝ) :=
  {A ∈ projMatrixModel M | ∀ (k : Fin (M + 1)) (F : MvPolynomial (Fin (M + 1)) ℝ),
    F ∈ P.toIdeal → (∃ d, F ∈ homogeneousSubmodule (Fin (M + 1)) ℝ d) →
      eval A (evalRowPoly M k F) = 0}

/-- Definitional formula for `MvPolynomial.projModelZeroLocus`. -/
theorem projModelZeroLocus_def (M : ℕ)
    (P : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) ℝ)) :
    projModelZeroLocus M P =
      {A ∈ projMatrixModel M | ∀ (k : Fin (M + 1)) (F : MvPolynomial (Fin (M + 1)) ℝ),
        F ∈ P.toIdeal → (∃ d, F ∈ homogeneousSubmodule (Fin (M + 1)) ℝ d) →
          eval A (evalRowPoly M k F) = 0} := by rfl

/-- Membership characterization for `MvPolynomial.projModelZeroLocus`. -/
theorem mem_projModelZeroLocus_iff {M : ℕ}
    {P : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) ℝ)}
    {A : (Fin (M + 1) × Fin (M + 1)) → ℝ} :
    A ∈ projModelZeroLocus M P ↔
      A ∈ projMatrixModel M ∧ ∀ (k : Fin (M + 1)) (F : MvPolynomial (Fin (M + 1)) ℝ),
        F ∈ P.toIdeal → (∃ d, F ∈ homogeneousSubmodule (Fin (M + 1)) ℝ d) →
          eval A (evalRowPoly M k F) = 0 := by rfl

/-- `projModelZeroLocus M P` is a real algebraic set. -/
theorem isAlgebraicSet_projModelZeroLocus (M : ℕ)
    (P : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) ℝ)) :
    IsAlgebraicSet ℝ (projModelZeroLocus M P) := by
  let H := {F : MvPolynomial (Fin (M + 1)) ℝ //
    F ∈ P.toIdeal ∧ ∃ d, F ∈ homogeneousSubmodule (Fin (M + 1)) ℝ d}
  have heq :
      projModelZeroLocus M P =
        projMatrixModel M ∩ ⋂ k : Fin (M + 1), ⋂ F : H,
          {A | eval A (evalRowPoly M k F.val) = 0} := by
    ext A
    simp [mem_projModelZeroLocus_iff, H]
  rw [heq]
  exact (isAlgebraicSet_projMatrixModel M).inter
    (IsAlgebraicSet.iInter fun k ↦ IsAlgebraicSet.iInter fun F ↦
      isAlgebraicSet_iff_exists_eval_eq_zero.mpr ⟨_, rfl⟩)

/-- Chart correspondence between affine dehomogenized zero loci and `projModelZeroLocus M P`. -/
theorem mem_zeroLocus_dehomogenize_iff_projMatrixMap_mem_projModelZeroLocus {M : ℕ}
    (w : Fin M → ℝ) (k : Fin (M + 1))
    (P : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) ℝ)) :
    w ∈ zeroLocus ℝ (P.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := ℝ) k))) ↔
      projMatrixMap M (k.insertNth 1 w) ∈ projModelZeroLocus M P := by
  let v : Fin (M + 1) → ℝ := k.insertNth 1 w
  constructor
  · intro hw
    refine mem_projModelZeroLocus_iff.mpr
      ⟨projMatrixMap_mem (insertNth_one_ne_zero k w), fun k' F hFP ⟨d, hFd⟩ ↦ ?_⟩
    rw [eval_projMatrixMap_evalRowPoly M k' hFd]
    have hev : eval v F = 0 := by
      have hmap : TauCeti.dehomogenize k F ∈
          P.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := ℝ) k)) :=
        Ideal.mem_map_of_mem _ hFP
      have h0 := mem_zeroLocus_iff.mp hw _ hmap
      rw [aeval_eq_eval, TauCeti.eval_dehomogenize] at h0
      exact h0
    rw [hev, mul_zero]
  · intro hA
    have hmem := (mem_projModelZeroLocus_iff.mp hA).2
    refine mem_zeroLocus_iff.mpr fun q hq ↦ ?_
    have hsub : P.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := ℝ) k)) ≤
        RingHom.ker (eval w) := by
      refine Ideal.map_le_iff_le_comap.mpr fun G hGP ↦ ?_
      change eval w (TauCeti.dehomogenize k G) = 0
      rw [TauCeti.eval_dehomogenize, ← G.sum_homogeneousComponent, map_sum]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      have hFd : homogeneousComponent d G ∈ homogeneousSubmodule (Fin (M + 1)) ℝ d :=
        homogeneousComponent_mem d G
      have hFP : homogeneousComponent d G ∈ P.toIdeal :=
        homogeneousComponent_mem_of_mem P.isHomogeneous hGP d
      have hrow0 := hmem k (homogeneousComponent d G) hFP ⟨d, hFd⟩
      rw [eval_projMatrixMap_evalRowPoly M k hFd] at hrow0
      have hfac : (v k / ∑ r : Fin (M + 1), v r ^ 2) ^ d ≠ 0 := by
        have hvk : v k = 1 := by simp [v]
        rw [hvk]
        exact pow_ne_zero d (div_ne_zero one_ne_zero (sum_sq_insertNth_one_ne_zero k w))
      exact (mul_eq_zero.mp hrow0).resolve_left hfac
    simpa [aeval_eq_eval] using hsub hq

/-- Direct chart correspondence for any `A ∈ projMatrixModel M` with `A (k, k) ≠ 0`. -/
theorem mem_projModelZeroLocus_iff_projMatrixChartBackward_mem {M : ℕ}
    {P : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) ℝ)}
    {k : Fin (M + 1)} {A : (Fin (M + 1) × Fin (M + 1)) → ℝ}
    (hA : A ∈ projMatrixModel M) (hk : A (k, k) ≠ 0) :
    A ∈ projModelZeroLocus M P ↔
      projMatrixChartBackward M k A ∈
        zeroLocus ℝ (P.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := ℝ) k))) := by
  rw [mem_zeroLocus_dehomogenize_iff_projMatrixMap_mem_projModelZeroLocus,
    ← projMatrixChartForward_def, projMatrixChartForward_projMatrixChartBackward hA hk]

/-- Flattened coordinate presentation of `MvPolynomial.projModelZeroLocus M P`. -/
def projModelZeroLocusFin (M : ℕ)
    (P : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) ℝ)) :
    Set (Fin ((M + 1) * (M + 1)) → ℝ) :=
  (fun x ↦ x ∘ finProdFinEquiv) ⁻¹' projModelZeroLocus M P

/-- Definitional formula for `MvPolynomial.projModelZeroLocusFin`. -/
theorem projModelZeroLocusFin_def (M : ℕ)
    (P : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) ℝ)) :
    projModelZeroLocusFin M P = (fun x ↦ x ∘ finProdFinEquiv) ⁻¹' projModelZeroLocus M P := by rfl

/-- Membership characterization for `MvPolynomial.projModelZeroLocusFin`. -/
theorem mem_projModelZeroLocusFin_iff {M : ℕ}
    {P : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) ℝ)}
    {y : Fin ((M + 1) * (M + 1)) → ℝ} :
    y ∈ projModelZeroLocusFin M P ↔ y ∘ finProdFinEquiv ∈ projModelZeroLocus M P := by rfl

/-- `projModelZeroLocusFin M P` is a real algebraic set. -/
theorem isAlgebraicSet_projModelZeroLocusFin (M : ℕ)
    (P : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) ℝ)) :
    IsAlgebraicSet ℝ (projModelZeroLocusFin M P) :=
  (isAlgebraicSet_preimage_comp_equiv finProdFinEquiv).mpr
    (isAlgebraicSet_projModelZeroLocus M P)

/-- `projModelZeroLocus M P` and `projModelZeroLocusFin M P` are biregularly isomorphic. -/
theorem areBiregularlyIsomorphic_projModelZeroLocus_fin (M : ℕ)
    (P : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) ℝ)) :
    AreBiregularlyIsomorphic (projModelZeroLocus M P) (projModelZeroLocusFin M P) :=
  AreBiregularlyIsomorphic.congr_equiv finProdFinEquiv fun x ↦ by
    rw [mem_projModelZeroLocusFin_iff]
    have hcomp : (x ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv = x :=
      funext fun p ↦ by rw [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply]
    rw [hcomp]

end HomogeneousZeroLocus

end MvPolynomial
