module

public import PaperLib.Analysis.Matrix.SchurMultiplier
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Discrete Schur Multipliers on $\ell^2$ Spaces

For arbitrary index types `ι κ : Type*`, this module develops the theory of bounded linear
operators $T \colon \ell^2(\kappa, \mathbb{C}) \to \ell^2(\iota, \mathbb{C})$ represented by
their matrix entries $a_T(i, j) = \langle e_i, T e_j \rangle$, the class of discrete (matrix)
Schur multipliers $\mathfrak{M}_{\rm d}(\iota \times \kappa)$, the closed-graph multiplier
operator $M_\Phi$, and the finite-submatrix equivalence connecting `discreteSchurNorm` directly to
`Matrix.schurMultiplierNorm`.

## Main declarations

- **Matrix entries, finite extensions, and compressions (`ContinuousLinearMap`)**:
  `ContinuousLinearMap.matrixEntry`, `ContinuousLinearMap.matrixEntry_def`,
  `ContinuousLinearMap.norm_matrixEntry_le`, `ContinuousLinearMap.ext_of_matrixEntry_eq`,
  `ContinuousLinearMap.ofFiniteMatrix`, `ContinuousLinearMap.norm_ofFiniteMatrix`,
  `ContinuousLinearMap.matrixEntry_ofFiniteMatrix`, `ContinuousLinearMap.ofFiniteMatrix_hadamard`,
  `ContinuousLinearMap.restrictFinset`, `ContinuousLinearMap.l2_opNorm_restrictFinset_le`.
- **Bounded-matrix kernels (`SchurMultiplier`)**:
  `SchurMultiplier.IsBoundedMatrix`, `SchurMultiplier.existsUnique_of_isBoundedMatrix`.
- **Discrete Schur multipliers and closed-graph multiplier operator (`SchurMultiplier`)**:
  `SchurMultiplier.IsDiscreteSchurMultiplier`, `SchurMultiplier.IsDiscreteSchurMultiplier.mulOp`,
  `SchurMultiplier.discreteSchurNorm`, `SchurMultiplier.discreteSchurNorm_eq_opNorm`,
  `SchurMultiplier.isDiscreteSchurMultiplier_and_discreteSchurNorm_le_iff`.

## References

* Aleksei Aleksandrov, Vladimir Peller, *Analytic Schur multipliers*, arXiv:2506.15173 (2025)
  (source licensed under CC0 1.0).
-/

public section

open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Matrix Entries, Finite-Matrix Extensions, and Finset Compressions -/

namespace ContinuousLinearMap

section MatrixEntry

variable {ι κ : Type*}

/-- The `(i, j)`-matrix entry `⟪lp.single 2 i (1 : ℂ), T (lp.single 2 j (1 : ℂ))⟫_ℂ` of a
bounded linear operator `T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2`. -/
noncomputable def matrixEntry
    (T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) (i : ι) (j : κ) : ℂ := by
  classical
  exact ⟪lp.single 2 i (1 : ℂ), T (lp.single 2 j (1 : ℂ))⟫_ℂ

/-- Definitional formula for `ContinuousLinearMap.matrixEntry`. -/
theorem matrixEntry_def [DecidableEq ι] [DecidableEq κ]
    (T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) (i : ι) (j : κ) :
    T.matrixEntry i j = ⟪lp.single 2 i (1 : ℂ), T (lp.single 2 j (1 : ℂ))⟫_ℂ := by
  dsimp [matrixEntry]
  congr 1
  · ext k; by_cases h : k = i <;> simp [lp.single_apply, h]
  · congr 1; ext k; by_cases h : k = j <;> simp [lp.single_apply, h]

/-- Coordinate evaluation formula `T.matrixEntry i j = (T (lp.single 2 j (1 : ℂ))) i`. -/
theorem matrixEntry_eq_apply [DecidableEq κ]
    (T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) (i : ι) (j : κ) :
    T.matrixEntry i j = T (lp.single 2 j (1 : ℂ)) i := by
  classical
  rw [matrixEntry_def, lp.inner_single_left]
  simp

@[simp] theorem matrixEntry_zero (i : ι) (j : κ) :
    (0 : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2).matrixEntry i j = 0 := by
  simp [matrixEntry]

@[simp] theorem matrixEntry_neg (T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (i : ι) (j : κ) : (-T).matrixEntry i j = -T.matrixEntry i j := by
  simp [matrixEntry]

@[simp] theorem matrixEntry_add (T S : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (i : ι) (j : κ) : (T + S).matrixEntry i j = T.matrixEntry i j + S.matrixEntry i j := by
  simp [matrixEntry, inner_add_right]

@[simp] theorem matrixEntry_sub (T S : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (i : ι) (j : κ) : (T - S).matrixEntry i j = T.matrixEntry i j - S.matrixEntry i j := by
  simp [matrixEntry, inner_sub_right]

@[simp] theorem matrixEntry_smul (c : ℂ) (T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (i : ι) (j : κ) : (c • T).matrixEntry i j = c * T.matrixEntry i j := by
  simp [matrixEntry, inner_smul_right]

/-- Every matrix entry of `T` is bounded in modulus by `‖T‖`. -/
theorem norm_matrixEntry_le (T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (i : ι) (j : κ) : ‖T.matrixEntry i j‖ ≤ ‖T‖ := by
  classical
  rw [matrixEntry_def]
  calc
    ‖⟪lp.single 2 i (1 : ℂ), T (lp.single 2 j (1 : ℂ))⟫_ℂ‖
      ≤ ‖lp.single (E := fun _ : ι ↦ ℂ) 2 i (1 : ℂ)‖ *
          ‖T (lp.single (E := fun _ : κ ↦ ℂ) 2 j (1 : ℂ))‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖T‖ * ‖lp.single (E := fun _ : κ ↦ ℂ) 2 j (1 : ℂ)‖) := by
        rw [lp.norm_single (by norm_num), norm_one]
        exact mul_le_mul_of_nonneg_left (T.le_opNorm _) zero_le_one
    _ = ‖T‖ := by rw [lp.norm_single (by norm_num), norm_one, mul_one, one_mul]

/-- Two bounded operators from `ℓ²(κ, ℂ)` to `ℓ²(ι, ℂ)` agree if all their matrix entries
coincide. -/
theorem ext_of_matrixEntry_eq {T S : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2}
    (h : ∀ i j, T.matrixEntry i j = S.matrixEntry i j) : T = S := by
  classical
  refine lp.ext_continuousLinearMap (ENNReal.ofNat_ne_top (n := 2)) fun j ↦ ?_
  refine ContinuousLinearMap.ext_ring ?_
  ext i
  simp only [comp_apply, lp.singleContinuousLinearMap_apply]
  rw [← matrixEntry_eq_apply T i j, ← matrixEntry_eq_apply S i j, h i j]

end MatrixEntry

section FiniteCompression

variable {ι κ : Type*}

private lemma memℓp_of_finite_support {α : Type*} (s : Finset α) (f : α → ℂ)
    (hf : ∀ i ∉ s, f i = 0) : Memℓp f 2 :=
  (memℓp_zero (s.finite_toSet.subset fun i hi ↦ by
    by_contra hns; exact hi (hf i hns))).of_exponent_ge zero_le

private lemma norm_sq_lp_of_finite_support {α : Type*} (s : Finset α)
    (x : lp (fun _ : α ↦ ℂ) 2) (hx : ∀ i ∉ s, x i = 0) :
    ‖x‖ ^ 2 = ∑ i : s, ‖x i.val‖ ^ 2 := by
  have hr := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hr
  rw [hr, tsum_eq_sum (s := s) (fun i hi ↦ by simp [hx i hi]),
    ← Finset.sum_coe_sort s (fun i ↦ ‖x i‖ ^ 2)]

private lemma norm_toLp_finset_le {α : Type*} (s : Finset α) (x : lp (fun _ : α ↦ ℂ) 2) :
    ‖(WithLp.toLp 2 fun i : s ↦ x i.val : EuclideanSpace ℂ s)‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ i : s, ‖x i.val‖ ^ 2 ≤ ‖x‖ ^ 2
  rw [Finset.sum_coe_sort s (fun i ↦ ‖x i‖ ^ 2)]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.sum_rpow_le_norm_rpow (by norm_num) x s

private lemma exists_lp_extension {α : Type*} (s : Finset α) (y : EuclideanSpace ℂ s) :
    ∃ yext : lp (fun _ : α ↦ ℂ) 2,
      ‖yext‖ = ‖y‖ ∧ (∀ {i : α} (hi : i ∈ s), yext i = y.ofLp ⟨i, hi⟩) ∧
        (∀ {i : α}, i ∉ s → yext i = 0) ∧
        (∀ [DecidableEq α], yext = ∑ i : s, y.ofLp i • lp.single 2 i.val (1 : ℂ)) := by
  classical
  let yext : lp (fun _ : α ↦ ℂ) 2 :=
    ⟨fun i ↦ if hi : i ∈ s then y.ofLp ⟨i, hi⟩ else 0,
      memℓp_of_finite_support s _ fun i hi ↦ by simp [hi]⟩
  have hy_mem {i : α} (hi : i ∈ s) : yext i = y.ofLp ⟨i, hi⟩ := by
    change (if h : i ∈ s then y.ofLp ⟨i, h⟩ else 0) = y.ofLp ⟨i, hi⟩
    simp [hi]
  have hy_nmem {i : α} (hi : i ∉ s) : yext i = 0 := by
    change (if h : i ∈ s then y.ofLp ⟨i, h⟩ else 0) = 0
    simp [hi]
  have hy_norm : ‖yext‖ = ‖y‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_lp_of_finite_support s yext fun i hi ↦ hy_nmem hi, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hy_mem i.property]
  refine ⟨yext, hy_norm, hy_mem, hy_nmem, fun [DecidableEq α] ↦ ?_⟩
  ext k
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
  by_cases hk : k ∈ s
  · rw [hy_mem hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hik; simp [show k ≠ i.val from fun h ↦ hik (Subtype.ext h.symm)]
    · intro hk'; exact absurd (Finset.mem_univ (⟨k, hk⟩ : s)) hk'
  · rw [hy_nmem hk]
    exact (Finset.sum_eq_zero fun i _ ↦ by simp [show k ≠
      i.val from fun h ↦ hk (h ▸ i.property)]).symm

/-- Extension of a finite matrix `B : Matrix s t ℂ` by zero outside `s × t` to a bounded linear
operator `lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2`. -/
noncomputable def ofFiniteMatrix {s : Finset ι} {t : Finset κ} (B : Matrix s t ℂ) :
    lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 := by
  classical
  refine LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨fun i ↦ if hi : i ∈ s then ∑ j : t, B ⟨i, hi⟩ j * x j.val else 0,
          memℓp_of_finite_support s _ fun i hi ↦ by simp [hi]⟩
      map_add' := fun x y ↦ by
        ext i
        change (if hi : i ∈ s then ∑ j : t, B ⟨i, hi⟩ j * (x j.val + y j.val) else 0) =
          (if hi : i ∈ s then ∑ j : t, B ⟨i, hi⟩ j * x j.val else 0) +
            (if hi : i ∈ s then ∑ j : t, B ⟨i, hi⟩ j * y j.val else 0)
        by_cases hi : i ∈ s <;> simp [hi, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext i
        change (if hi : i ∈ s then ∑ j : t, B ⟨i, hi⟩ j * (c * x j.val) else 0) =
          c * (if hi : i ∈ s then ∑ j : t, B ⟨i, hi⟩ j * x j.val else 0)
        by_cases hi : i ∈ s <;> simp [hi, mul_left_comm, Finset.mul_sum] }
    ‖B‖
    (fun x ↦ ?_)
  let v : lp (fun _ : ι ↦ ℂ) 2 :=
    ⟨fun i ↦ if hi : i ∈ s then ∑ j : t, B ⟨i, hi⟩ j * x j.val else 0,
      memℓp_of_finite_support s _ fun i hi ↦ by simp [hi]⟩
  let y : EuclideanSpace ℂ t := WithLp.toLp 2 fun j : t ↦ x j.val
  have hv_norm : ‖v‖ = ‖B.toEuclideanLin y‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [norm_sq_lp_of_finite_support s v fun i hi ↦ by simp [v, hi],
        EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ?_
      simp [v, y, i.property, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  change ‖v‖ ≤ ‖B‖ * ‖x‖
  rw [hv_norm]
  exact (B.l2_opNorm_mulVec y).trans
    (mul_le_mul_of_nonneg_left (norm_toLp_finset_le t x) (norm_nonneg B))

private lemma ofFiniteMatrix_apply_mem {s : Finset ι} {t : Finset κ} (B : Matrix s t ℂ)
    (x : lp (fun _ : κ ↦ ℂ) 2) {i : ι} (hi : i ∈ s) :
    (ofFiniteMatrix B x) i = ∑ j : t, B ⟨i, hi⟩ j * x j.val := by
  classical
  change (@dite ℂ (i ∈ s) _ _ _) = _
  simp [hi]

private lemma ofFiniteMatrix_apply_notMem {s : Finset ι} {t : Finset κ} (B : Matrix s t ℂ)
    (x : lp (fun _ : κ ↦ ℂ) 2) {i : ι} (hi : i ∉ s) :
    (ofFiniteMatrix B x) i = 0 := by
  classical
  change (@dite ℂ (i ∈ s) _ _ _) = 0
  simp [hi]

/-- Exact operator norm of `ContinuousLinearMap.ofFiniteMatrix B`: `‖ofFiniteMatrix B‖ = ‖B‖` in
`Matrix.Norms.L2Operator`. -/
theorem norm_ofFiniteMatrix [DecidableEq κ] {s : Finset ι} {t : Finset κ} (B : Matrix s t ℂ) :
    ‖ofFiniteMatrix B‖ = ‖B‖ := by
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg B) fun x ↦ ?_
    let y : EuclideanSpace ℂ t := WithLp.toLp 2 fun j : t ↦ x j.val
    have hv_norm : ‖ofFiniteMatrix B x‖ = ‖B.toEuclideanLin y‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [norm_sq_lp_of_finite_support s _ fun i hi ↦ ofFiniteMatrix_apply_notMem B x hi,
          EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ?_
        rw [ofFiniteMatrix_apply_mem B x i.property]
        simp [y, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hv_norm]
    exact (B.l2_opNorm_mulVec y).trans
      (mul_le_mul_of_nonneg_left (norm_toLp_finset_le t x) (norm_nonneg B))
  · rw [Matrix.l2_opNorm_def]
    refine opNorm_le_bound _ (norm_nonneg (ofFiniteMatrix B)) fun y ↦ ?_
    obtain ⟨yext, hy_norm, hy_mem, -, -⟩ := exists_lp_extension t y
    have hact : ‖B.toEuclideanLin y‖ = ‖ofFiniteMatrix B yext‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [norm_sq_lp_of_finite_support s _ fun i hi ↦ ofFiniteMatrix_apply_notMem B yext hi,
          EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ?_
        rw [ofFiniteMatrix_apply_mem B yext i.property]
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hy_mem j.property]
    change ‖B.toEuclideanLin y‖ ≤ ‖ofFiniteMatrix B‖ * ‖y‖
    rw [hact, ← hy_norm]
    exact (ofFiniteMatrix B).le_opNorm yext

/-- Matrix entry of `ofFiniteMatrix B` inside `s × t`. -/
theorem matrixEntry_ofFiniteMatrix_of_mem {s : Finset ι} {t : Finset κ} (B : Matrix s t ℂ)
    {i : ι} {j : κ} (hi : i ∈ s) (hj : j ∈ t) :
    (ofFiniteMatrix B).matrixEntry i j = B ⟨i, hi⟩ ⟨j, hj⟩ := by
  classical
  rw [matrixEntry_eq_apply, ofFiniteMatrix_apply_mem B _ hi, Finset.sum_eq_single ⟨j, hj⟩]
  · simp [lp.single_apply]
  · intro b _ hbj; simp [lp.single_apply, show b.val ≠ j from fun h ↦ hbj (Subtype.ext h)]
  · intro hj'; exact absurd (Finset.mem_univ (⟨j, hj⟩ : t)) hj'

/-- Matrix entry of `ofFiniteMatrix B` when the row index lies outside `s`. -/
theorem matrixEntry_ofFiniteMatrix_of_notMem_left {s : Finset ι} {t : Finset κ}
    (B : Matrix s t ℂ) {i : ι} (hi : i ∉ s) (j : κ) :
    (ofFiniteMatrix B).matrixEntry i j = 0 := by
  classical
  rw [matrixEntry_eq_apply, ofFiniteMatrix_apply_notMem B _ hi]

/-- Matrix entry of `ofFiniteMatrix B` when the column index lies outside `t`. -/
theorem matrixEntry_ofFiniteMatrix_of_notMem_right {s : Finset ι} {t : Finset κ}
    (B : Matrix s t ℂ) (i : ι) {j : κ} (hj : j ∉ t) :
    (ofFiniteMatrix B).matrixEntry i j = 0 := by
  classical
  by_cases hi : i ∈ s
  · rw [matrixEntry_eq_apply, ofFiniteMatrix_apply_mem B _ hi]
    exact Finset.sum_eq_zero fun b _ ↦ by
      simp [lp.single_apply, show b.val ≠ j from fun h ↦ hj (h ▸ b.property)]
  · exact matrixEntry_ofFiniteMatrix_of_notMem_left B hi j

/-- Complete entrywise formula for `ContinuousLinearMap.ofFiniteMatrix`. -/
theorem matrixEntry_ofFiniteMatrix [DecidableEq ι] [DecidableEq κ]
    {s : Finset ι} {t : Finset κ} (B : Matrix s t ℂ) (i : ι) (j : κ) :
    (ofFiniteMatrix B).matrixEntry i j =
      if hi : i ∈ s then if hj : j ∈ t then B ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := by
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ t
    · simp [hi, hj, matrixEntry_ofFiniteMatrix_of_mem B hi hj]
    · simp [hi, hj, matrixEntry_ofFiniteMatrix_of_notMem_right B i hj]
  · simp [hi, matrixEntry_ofFiniteMatrix_of_notMem_left B hi j]

/-- Hadamard product compatibility for `ContinuousLinearMap.ofFiniteMatrix` on matrix entries. -/
theorem ofFiniteMatrix_hadamard {s : Finset ι} {t : Finset κ} (A B : Matrix s t ℂ)
    (i : ι) (j : κ) :
    (ofFiniteMatrix (A ⊙ B)).matrixEntry i j =
      (ofFiniteMatrix A).matrixEntry i j * (ofFiniteMatrix B).matrixEntry i j := by
  classical
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ t
    · simp [matrixEntry_ofFiniteMatrix_of_mem _ hi hj]
    · simp [matrixEntry_ofFiniteMatrix_of_notMem_right _ i hj]
  · simp [matrixEntry_ofFiniteMatrix_of_notMem_left _ hi j]

/-- Finite-submatrix compression of an operator
`T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2` to `Matrix s t ℂ`. -/
noncomputable def restrictFinset (T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (s : Finset ι) (t : Finset κ) : Matrix s t ℂ :=
  Matrix.of fun i j ↦ T.matrixEntry i.val j.val

/-- Definitional expansion of `ContinuousLinearMap.restrictFinset`. -/
theorem restrictFinset_def (T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (s : Finset ι) (t : Finset κ) :
    T.restrictFinset s t = Matrix.of fun i j ↦ T.matrixEntry i.val j.val := by
  rfl

@[simp]
theorem restrictFinset_apply (T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2)
    (s : Finset ι) (t : Finset κ) (i : s) (j : t) :
    T.restrictFinset s t i j = T.matrixEntry i.val j.val := by
  rfl

@[simp]
theorem restrictFinset_ofFiniteMatrix {s : Finset ι} {t : Finset κ} (B : Matrix s t ℂ) :
    (ofFiniteMatrix B).restrictFinset s t = B := by
  ext i j
  rw [restrictFinset_apply, matrixEntry_ofFiniteMatrix_of_mem B i.property j.property]

/-- Compressing `T` to any finite row/column subsets `s` and `t` contracts the operator norm:
`‖T.restrictFinset s t‖ ≤ ‖T‖`. -/
theorem l2_opNorm_restrictFinset_le [DecidableEq κ]
    (T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) (s : Finset ι) (t : Finset κ) :
    ‖T.restrictFinset s t‖ ≤ ‖T‖ := by
  rw [Matrix.l2_opNorm_def]
  refine opNorm_le_bound _ (norm_nonneg T) fun y ↦ ?_
  obtain ⟨yext, hy_norm, -, -, hy_sum⟩ := exists_lp_extension t y
  have hcoord (i : s) :
      ((Matrix.toEuclideanLin (T.restrictFinset s t)) y).ofLp i = (T yext) i.val := by
    rw [hy_sum, map_sum, FunLike.coe_sum, Finset.sum_apply]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, restrictFinset_apply,
      WithLp.ofLp_toLp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, matrixEntry_eq_apply, mul_comm]
  have hle_sq : ‖(Matrix.toEuclideanLin (T.restrictFinset s t)) y‖ ^ 2 ≤ (‖T‖ * ‖y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : s, ‖((Matrix.toEuclideanLin (T.restrictFinset s t)) y).ofLp i‖ ^ 2
        = ∑ i : s, ‖(T yext) i.val‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i]
      _ = ∑ i ∈ s, ‖(T yext) i‖ ^ 2 := Finset.sum_coe_sort s (fun i ↦ ‖(T yext) i‖ ^ 2)
      _ ≤ ‖T yext‖ ^ 2 := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            lp.sum_rpow_le_norm_rpow (by norm_num) (T yext) s
      _ ≤ (‖T‖ * ‖yext‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm yext) 2
      _ = (‖T‖ * ‖y‖) ^ 2 := by rw [hy_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg y))).mp hle_sq

end FiniteCompression

end ContinuousLinearMap

/-! ### 2. Bounded-Matrix Kernels, Discrete Schur Multipliers, and Closed-Graph Operator -/

namespace SchurMultiplier

section BoundedMatrix

variable {ι κ : Type*}

/-- Predicate asserting that an infinite matrix kernel `A : ι → κ → ℂ` is the matrix
representation of a bounded linear operator `lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2`. -/
def IsBoundedMatrix (A : ι → κ → ℂ) : Prop :=
  ∃ T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2, ∀ i j, T.matrixEntry i j = A i j

/-- Definitional expansion of `SchurMultiplier.IsBoundedMatrix`. -/
theorem isBoundedMatrix_def (A : ι → κ → ℂ) :
    IsBoundedMatrix A ↔
      ∃ T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2, ∀ i j, T.matrixEntry i j = A i j :=
  Iff.rfl

/-- Every operator `T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2` induces a bounded
matrix `T.matrixEntry`. -/
theorem isBoundedMatrix_matrixEntry
    (T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) :
    IsBoundedMatrix T.matrixEntry :=
  ⟨T, fun _ _ ↦ rfl⟩

/-- Unique realization of a bounded matrix kernel as a continuous linear operator on `ℓ²`. -/
theorem existsUnique_of_isBoundedMatrix {A : ι → κ → ℂ} (hA : IsBoundedMatrix A) :
    ∃! T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2, ∀ i j, T.matrixEntry i j = A i j := by
  obtain ⟨T, hT⟩ := hA
  exact ⟨T, hT, fun S hS ↦ ContinuousLinearMap.ext_of_matrixEntry_eq fun i j ↦
    (hS i j).trans (hT i j).symm⟩

/-- Canonical bounded linear operator realizing a bounded matrix kernel `hA : IsBoundedMatrix A`. -/
noncomputable def IsBoundedMatrix.toOp {A : ι → κ → ℂ} (hA : IsBoundedMatrix A) :
    lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  Classical.choose hA

@[simp]
theorem IsBoundedMatrix.matrixEntry_toOp {A : ι → κ → ℂ} (hA : IsBoundedMatrix A)
    (i : ι) (j : κ) : hA.toOp.matrixEntry i j = A i j :=
  Classical.choose_spec hA i j

/-- Any operator whose matrix entries equal `A` coincides with `hA.toOp`. -/
theorem IsBoundedMatrix.toOp_eq_of_matrixEntry_eq {A : ι → κ → ℂ} (hA : IsBoundedMatrix A)
    {T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2}
    (hT : ∀ i j, T.matrixEntry i j = A i j) : hA.toOp = T :=
  ContinuousLinearMap.ext_of_matrixEntry_eq fun i j ↦
    (hA.matrixEntry_toOp i j).trans (hT i j).symm

/-- **Finite-submatrix criterion for bounded operators**: if every finite submatrix of
`A : ι → κ → ℂ` has Euclidean spectral operator norm at most `C ≥ 0`, then `A` is realized by a
bounded linear operator `T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2` with `‖T‖ ≤ C`. -/
theorem exists_op_norm_le_of_forall_finset_norm_le [DecidableEq κ]
    (A : ι → κ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hfin : ∀ (s : Finset ι) (t : Finset κ),
      ‖Matrix.of (fun (i : s) (j : t) ↦ A i.val j.val)‖ ≤ C) :
    ∃ T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2,
      (∀ i j, T.matrixEntry i j = A i j) ∧ ‖T‖ ≤ C := by
  classical
  have hrow_sum : ∀ (i : ι) (t : Finset κ), ∑ j ∈ t, ‖A i j‖ ^ 2 ≤ C ^ 2 := by
    intro i t
    let M : Matrix ({i} : Finset ι) t ℂ := Matrix.of fun a b ↦ A a.val b.val
    let v : EuclideanSpace ℂ t := WithLp.toLp 2 fun j : t ↦ star (A i j.val)
    have hv_sq : ‖v‖ ^ 2 = ∑ j ∈ t, ‖A i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_coe_sort t (fun j ↦ ‖A i j‖ ^ 2)]
      simp [v]
    have hMv_entry : (M.toEuclideanLin v).ofLp ⟨i, Finset.mem_singleton_self i⟩ =
        ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, M, v, Matrix.of_apply,
        WithLp.ofLp_toLp]
      rw [hv_sq, Complex.ofReal_sum, ← Finset.sum_coe_sort t (fun j ↦ ((‖A i j‖ ^ 2 : ℝ) : ℂ))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hv_sq_le : ‖v‖ ^ 2 ≤ C * ‖v‖ := by
      calc
        ‖v‖ ^ 2 = ‖((‖v‖ ^ 2 : ℝ) : ℂ)‖ := by simp
        _ = ‖(M.toEuclideanLin v).ofLp ⟨i, Finset.mem_singleton_self i⟩‖ := by rw [hMv_entry]
        _ ≤ ‖M.toEuclideanLin v‖ := PiLp.norm_apply_le _ _
        _ ≤ ‖M‖ * ‖v‖ := M.l2_opNorm_mulVec v
        _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right (hfin {i} t) (norm_nonneg v)
    have hv_le : ‖v‖ ≤ C := by
      by_cases hv0 : ‖v‖ = 0
      · simpa [hv0] using hC
      · exact le_of_mul_le_mul_right (by simpa [sq] using hv_sq_le)
          (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0))
    rw [← hv_sq]
    exact pow_le_pow_left₀ (norm_nonneg v) hv_le 2
  have hrow_mem (i : ι) : Memℓp (fun j : κ ↦ star (A i j)) 2 :=
    memℓp_gen' (C := C ^ 2) fun t ↦ by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_star] using hrow_sum i t
  let rowVec (i : ι) : lp (fun _ : κ ↦ ℂ) 2 := ⟨fun j ↦ star (A i j), hrow_mem i⟩
  have hsummable (i : ι) (x : lp (fun _ : κ ↦ ℂ) 2) : Summable fun j : κ ↦ A i j * x j := by
    simpa [rowVec, Complex.inner, mul_comm] using lp.summable_inner (𝕜 := ℂ) (rowVec i) x
  have hfin_bound (s : Finset ι) (x : lp (fun _ : κ ↦ ℂ) 2) :
      ∑ i ∈ s, ‖∑' j : κ, A i j * x j‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    let F : Finset κ → ℝ := fun t ↦ ∑ i ∈ s, ‖∑ j ∈ t, A i j * x j‖ ^ 2
    have hF_le (t : Finset κ) : F t ≤ (C * ‖x‖) ^ 2 := by
      let M : Matrix s t ℂ := Matrix.of fun a b ↦ A a.val b.val
      let xt : EuclideanSpace ℂ t := WithLp.toLp 2 fun j : t ↦ x j.val
      have hxt_le : ‖xt‖ ≤ ‖x‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_coe_sort t (fun j ↦ ‖x j‖ ^ 2)]
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          lp.sum_rpow_le_norm_rpow (by norm_num) x t
      have hMx : F t = ‖M.toEuclideanLin xt‖ ^ 2 := by
        dsimp [F]
        rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_coe_sort s (fun i ↦ ‖∑ j ∈ t, A i j * x j‖ ^ 2)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, M, xt, Matrix.of_apply,
          WithLp.ofLp_toLp]
        rw [Finset.sum_coe_sort t (fun j ↦ A i.val j * x j)]
      rw [hMx]
      calc
        ‖M.toEuclideanLin xt‖ ^ 2 ≤ (‖M‖ * ‖xt‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec xt) 2
        _ ≤ (C * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul (hfin s t) hxt_le (norm_nonneg xt) hC) 2
    exact le_of_tendsto (tendsto_finsetSum s fun i _ ↦ ((hsummable i x).hasSum).norm.pow 2)
      (Filter.Eventually.of_forall hF_le)
  have hx_mem (x : lp (fun _ : κ ↦ ℂ) 2) : Memℓp (fun i : ι ↦ ∑' j : κ, A i j * x j) 2 :=
    memℓp_gen' (C := (C * ‖x‖) ^ 2) fun s ↦ by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hfin_bound s x
  let Tlin : lp (fun _ : κ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
    { toFun := fun x ↦ ⟨fun i ↦ ∑' j : κ, A i j * x j, hx_mem x⟩
      map_add' := fun x y ↦ by
        ext i
        change (∑' j : κ, A i j * (x j + y j)) = (∑' j : κ, A i j * x j) + ∑' j : κ, A i j * y j
        simp_rw [mul_add]; exact (hsummable i x).tsum_add (hsummable i y)
      map_smul' := fun c x ↦ by
        ext i
        change (∑' j : κ, A i j * (c * x j)) = c * ∑' j : κ, A i j * x j
        simp_rw [mul_left_comm]; exact tsum_mul_left }
  let T := Tlin.mkContinuous C fun x ↦ by
    refine lp.norm_le_of_forall_sum_le (by norm_num) (mul_nonneg hC (norm_nonneg x)) fun s ↦ ?_
    change ∑ i ∈ s, ‖∑' j : κ, A i j * x j‖ ^ (2 : ℝ≥0∞).toReal ≤ (C * ‖x‖) ^ (2 : ℝ≥0∞).toReal
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hfin_bound s x
  refine ⟨T, fun i j ↦ ?_, LinearMap.mkContinuous_norm_le _ hC _⟩
  rw [ContinuousLinearMap.matrixEntry_eq_apply]
  change (∑' k : κ, A i k * (lp.single (E := fun _ : κ ↦ ℂ) 2 j (1 : ℂ)) k) = A i j
  rw [tsum_eq_single j]
  · simp [lp.single_apply]
  · intro k hk; simp [lp.single_apply, hk]

end BoundedMatrix

section MultiplierAndNorm

variable {ι κ : Type*}

/-- Predicate asserting that `Φ : ι → κ → ℂ` is a *discrete Schur multiplier*: for every bounded
operator `T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2`, the Hadamard-scaled kernel
`fun i j ↦ Φ i j * T.matrixEntry i j` is realized by a bounded linear operator. -/
def IsDiscreteSchurMultiplier (Φ : ι → κ → ℂ) : Prop :=
  ∀ T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2,
    IsBoundedMatrix (fun i j ↦ Φ i j * T.matrixEntry i j)

/-- Definitional expansion of `SchurMultiplier.IsDiscreteSchurMultiplier`. -/
theorem isDiscreteSchurMultiplier_def (Φ : ι → κ → ℂ) :
    IsDiscreteSchurMultiplier Φ ↔
      ∀ T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2,
        IsBoundedMatrix (fun i j ↦ Φ i j * T.matrixEntry i j) :=
  Iff.rfl

private lemma continuous_matrixEntry (i : ι) (j : κ) :
    Continuous (fun T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 ↦
      T.matrixEntry i j) := by
  refine continuous_iff_continuousAt.mpr fun T ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε, hε, fun {S} hST ↦ ?_⟩
  rw [dist_eq_norm] at hST ⊢
  rw [← ContinuousLinearMap.matrixEntry_sub]
  exact (ContinuousLinearMap.norm_matrixEntry_le (S - T) i j).trans_lt hST

/-- The bounded linear Schur-multiplier operator `M_Φ` on
`lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2`, whose continuity is established via the closed
graph theorem `LinearMap.continuous_of_isClosed_graph`. -/
noncomputable def IsDiscreteSchurMultiplier.mulOp {Φ : ι → κ → ℂ}
    (hΦ : IsDiscreteSchurMultiplier Φ) :
    (lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) →L[ℂ]
      (lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) :=
  let mulLin : (lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) →ₗ[ℂ]
      (lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) :=
    { toFun := fun T ↦ (hΦ T).toOp
      map_add' := fun T₁ T₂ ↦ ContinuousLinearMap.ext_of_matrixEntry_eq fun i j ↦ by simp [mul_add]
      map_smul' := fun c T ↦ ContinuousLinearMap.ext_of_matrixEntry_eq fun i j ↦ by
        simp [mul_left_comm] }
  have hclosed : IsClosed (mulLin.graph :
      Set ((lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) ×
        (lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2))) := by
    have hgraph_eq : (mulLin.graph :
        Set ((lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) ×
          (lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2))) =
        ⋂ (i : ι) (j : κ), { p | p.2.matrixEntry i j = Φ i j * p.1.matrixEntry i j } := by
      ext p
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun hp i j ↦ by rw [hp]; exact (hΦ p.1).matrixEntry_toOp i j,
        fun hp ↦ ContinuousLinearMap.ext_of_matrixEntry_eq fun i j ↦
          (hp i j).trans ((hΦ p.1).matrixEntry_toOp i j).symm⟩
    rw [hgraph_eq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq
      ((continuous_matrixEntry i j).comp continuous_snd)
      (continuous_const.mul ((continuous_matrixEntry i j).comp continuous_fst))
  { toLinearMap := mulLin, cont := mulLin.continuous_of_isClosed_graph hclosed }

@[simp]
theorem matrixEntry_mulOp {Φ : ι → κ → ℂ} (hΦ : IsDiscreteSchurMultiplier Φ)
    (T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) (i : ι) (j : κ) :
    (hΦ.mulOp T).matrixEntry i j = Φ i j * T.matrixEntry i j :=
  (hΦ T).matrixEntry_toOp i j

/-- Characterization of `hΦ.mulOp T` by its matrix entries. -/
theorem mulOp_eq_of_matrixEntry_eq {Φ : ι → κ → ℂ} (hΦ : IsDiscreteSchurMultiplier Φ)
    {T S : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2}
    (h : ∀ i j, S.matrixEntry i j = Φ i j * T.matrixEntry i j) :
    hΦ.mulOp T = S :=
  ContinuousLinearMap.ext_of_matrixEntry_eq fun i j ↦
    (matrixEntry_mulOp hΦ T i j).trans (h i j).symm

/-- Action of `hΦ.mulOp` on a finite-matrix operator `ContinuousLinearMap.ofFiniteMatrix B`. -/
theorem mulOp_ofFiniteMatrix {Φ : ι → κ → ℂ} (hΦ : IsDiscreteSchurMultiplier Φ)
    {s : Finset ι} {t : Finset κ} (B : Matrix s t ℂ) :
    hΦ.mulOp (ContinuousLinearMap.ofFiniteMatrix B) =
      ContinuousLinearMap.ofFiniteMatrix
        ((Matrix.of fun (i : s) (j : t) ↦ Φ i.val j.val) ⊙ B) := by
  classical
  refine ContinuousLinearMap.ext_of_matrixEntry_eq fun i j ↦ ?_
  rw [matrixEntry_mulOp]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ t
    · simp [ContinuousLinearMap.matrixEntry_ofFiniteMatrix_of_mem _ hi hj]
    · simp [ContinuousLinearMap.matrixEntry_ofFiniteMatrix_of_notMem_right _ i hj]
  · simp [ContinuousLinearMap.matrixEntry_ofFiniteMatrix_of_notMem_left _ hi j]

private noncomputable def discreteSchurSet (Φ : ι → κ → ℂ) : Set ℝ :=
  { r : ℝ | ∃ (T S : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2),
    ‖T‖ ≤ 1 ∧ (∀ i j, S.matrixEntry i j = Φ i j * T.matrixEntry i j) ∧ r = ‖S‖ }

private lemma discreteSchurSet_nonempty (Φ : ι → κ → ℂ) : (discreteSchurSet Φ).Nonempty :=
  ⟨0, 0, 0, by simp, fun _ _ ↦ by simp, by simp⟩

/-- The discrete Schur multiplier norm of `Φ : ι → κ → ℂ`, defined as the supremum of `‖S‖` over
pairs `(T, S)` of bounded operators on `ℓ²` with `‖T‖ ≤ 1` and
`S.matrixEntry i j = Φ i j * T.matrixEntry i j`. Defaults to `0` when the set is not bounded above
(i.e., when `Φ` is not a discrete Schur multiplier). -/
noncomputable def discreteSchurNorm (Φ : ι → κ → ℂ) : ℝ :=
  sSup { r : ℝ | ∃ (T S : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2),
    ‖T‖ ≤ 1 ∧ (∀ i j, S.matrixEntry i j = Φ i j * T.matrixEntry i j) ∧ r = ‖S‖ }

/-- Definitional expansion of `SchurMultiplier.discreteSchurNorm`. -/
theorem discreteSchurNorm_def (Φ : ι → κ → ℂ) :
    discreteSchurNorm Φ =
      sSup { r : ℝ | ∃ (T S : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2),
        ‖T‖ ≤ 1 ∧ (∀ i j, S.matrixEntry i j = Φ i j * T.matrixEntry i j) ∧ r = ‖S‖ } := by
  rfl

/-- `SchurMultiplier.discreteSchurNorm` is always nonnegative. -/
theorem discreteSchurNorm_nonneg (Φ : ι → κ → ℂ) : 0 ≤ discreteSchurNorm Φ := by
  by_cases hbdd : BddAbove (discreteSchurSet Φ)
  · exact le_csSup hbdd ⟨0, 0, by simp, fun _ _ ↦ by simp, by simp⟩
  · change 0 ≤ sSup (discreteSchurSet Φ)
    rw [Real.sSup_of_not_bddAbove hbdd]

private lemma bddAbove_discreteSchurSet_of_isDiscreteSchurMultiplier {Φ : ι → κ → ℂ}
    (hΦ : IsDiscreteSchurMultiplier Φ) : BddAbove (discreteSchurSet Φ) := by
  refine ⟨‖hΦ.mulOp‖, ?_⟩
  rintro _ ⟨T, S, hT, hS, rfl⟩
  rw [← mulOp_eq_of_matrixEntry_eq hΦ hS]
  exact ((hΦ.mulOp).le_opNorm T).trans (mul_le_of_le_one_right (norm_nonneg _) hT)

/-- On any discrete Schur multiplier `Φ`, `discreteSchurNorm Φ` coincides with the operator norm
`‖hΦ.mulOp‖` of the closed-graph multiplier operator `hΦ.mulOp`. -/
theorem discreteSchurNorm_eq_opNorm {Φ : ι → κ → ℂ} (hΦ : IsDiscreteSchurMultiplier Φ) :
    discreteSchurNorm Φ = ‖hΦ.mulOp‖ := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (discreteSchurSet_nonempty Φ) ?_
    rintro _ ⟨T, S, hT, hS, rfl⟩
    rw [← mulOp_eq_of_matrixEntry_eq hΦ hS]
    exact ((hΦ.mulOp).le_opNorm T).trans (mul_le_of_le_one_right (norm_nonneg _) hT)
  · refine ContinuousLinearMap.opNorm_le_bound _ (discreteSchurNorm_nonneg Φ) fun T ↦ ?_
    by_cases hT : T = 0
    · simp [hT]
    · have hT_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT
      let c : ℂ := ((‖T‖⁻¹ : ℝ) : ℂ)
      have hcT : ‖c • T‖ ≤ 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT_pos),
          inv_mul_cancel₀ hT_pos.ne']
      have hle : ‖hΦ.mulOp (c • T)‖ ≤ discreteSchurNorm Φ :=
        le_csSup (bddAbove_discreteSchurSet_of_isDiscreteSchurMultiplier hΦ)
          ⟨c • T, hΦ.mulOp (c • T), hcT, fun i j ↦ matrixEntry_mulOp hΦ _ i j, rfl⟩
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hT_pos)] at hle
      exact ((inv_mul_le_iff₀ hT_pos).mp hle).trans_eq (mul_comm _ _)

/-- Operator norm bound for `hΦ.mulOp T`: `‖hΦ.mulOp T‖ ≤ discreteSchurNorm Φ * ‖T‖`. -/
theorem norm_mulOp_apply_le_discreteSchurNorm {Φ : ι → κ → ℂ}
    (hΦ : IsDiscreteSchurMultiplier Φ)
    (T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) :
    ‖hΦ.mulOp T‖ ≤ discreteSchurNorm Φ * ‖T‖ := by
  rw [discreteSchurNorm_eq_opNorm hΦ]
  exact hΦ.mulOp.le_opNorm T

/-- Bounded-matrix form of the Schur multiplier bound: if `hΦ : IsDiscreteSchurMultiplier Φ` and
`S.matrixEntry i j = Φ i j * T.matrixEntry i j`, then `‖S‖ ≤ discreteSchurNorm Φ * ‖T‖`. -/
theorem norm_le_discreteSchurNorm_mul {Φ : ι → κ → ℂ} (hΦ : IsDiscreteSchurMultiplier Φ)
    {T S : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2}
    (hS : ∀ i j, S.matrixEntry i j = Φ i j * T.matrixEntry i j) :
    ‖S‖ ≤ discreteSchurNorm Φ * ‖T‖ := by
  rw [← mulOp_eq_of_matrixEntry_eq hΦ hS]
  exact norm_mulOp_apply_le_discreteSchurNorm hΦ T

/-- **Finite-submatrix equivalence**: for `0 ≤ C`, `Φ` is a discrete Schur multiplier with
`discreteSchurNorm Φ ≤ C` if and only if every finite submatrix `Φ|_{s × t}` has finite
`Matrix.schurMultiplierNorm` at most `C`. -/
theorem isDiscreteSchurMultiplier_and_discreteSchurNorm_le_iff [DecidableEq κ]
    (Φ : ι → κ → ℂ) {C : ℝ} (hC : 0 ≤ C) :
    (IsDiscreteSchurMultiplier Φ ∧ discreteSchurNorm Φ ≤ C) ↔
      ∀ (s : Finset ι) (t : Finset κ),
        (Matrix.of fun (i : s) (j : t) ↦ Φ i.val j.val).schurMultiplierNorm ≤ C := by
  constructor
  · rintro ⟨hΦ, hnorm⟩ s t
    refine (Matrix.schurMultiplierNorm_le_iff _).mpr fun B hB ↦ ?_
    let T := ContinuousLinearMap.ofFiniteMatrix B
    have hT : ‖T‖ ≤ 1 := by simpa only [T, ContinuousLinearMap.norm_ofFiniteMatrix] using hB
    calc
      ‖(Matrix.of fun (i : s) (j : t) ↦ Φ i.val j.val) ⊙ B‖
        = ‖ContinuousLinearMap.ofFiniteMatrix
            ((Matrix.of fun (i : s) (j : t) ↦ Φ i.val j.val) ⊙ B)‖ :=
          (ContinuousLinearMap.norm_ofFiniteMatrix _).symm
      _ = ‖hΦ.mulOp T‖ := by rw [mulOp_ofFiniteMatrix hΦ B]
      _ ≤ discreteSchurNorm Φ * ‖T‖ := norm_mulOp_apply_le_discreteSchurNorm hΦ T
      _ ≤ C * 1 := mul_le_mul hnorm hT (norm_nonneg T) hC
      _ = C := mul_one C
  · intro hfin
    have hmul (T : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2) :
        ∃ S : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2,
          (∀ i j, S.matrixEntry i j = Φ i j * T.matrixEntry i j) ∧ ‖S‖ ≤ C * ‖T‖ := by
      refine exists_op_norm_le_of_forall_finset_norm_le (fun i j ↦ Φ i j * T.matrixEntry i j)
        (mul_nonneg hC (norm_nonneg T)) fun s t ↦ ?_
      rw [show Matrix.of (fun (i : s) (j : t) ↦ Φ i.val j.val * T.matrixEntry i.val j.val) =
          (Matrix.of fun (i : s) (j : t) ↦ Φ i.val j.val) ⊙ (T.restrictFinset s t) from rfl]
      exact (Matrix.l2_opNorm_hadamard_le_schurMultiplierNorm_mul _ _).trans
        (mul_le_mul (hfin s t) (ContinuousLinearMap.l2_opNorm_restrictFinset_le T s t)
          (norm_nonneg _) hC)
    have hΦ : IsDiscreteSchurMultiplier Φ := fun T ↦ by
      obtain ⟨S, hS, -⟩ := hmul T; exact ⟨S, hS⟩
    refine ⟨hΦ, ?_⟩
    rw [discreteSchurNorm_eq_opNorm hΦ]
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun T ↦ ?_
    obtain ⟨S, hS, hS_norm⟩ := hmul T
    rwa [mulOp_eq_of_matrixEntry_eq hΦ hS]

/-- Characterization of `IsDiscreteSchurMultiplier Φ` as boundedness of the set of norms of
Schur-multiplied contractions. -/
theorem isDiscreteSchurMultiplier_iff_bddAbove (Φ : ι → κ → ℂ) :
    IsDiscreteSchurMultiplier Φ ↔
      BddAbove { r : ℝ | ∃ (T S : lp (fun _ : κ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2),
        ‖T‖ ≤ 1 ∧ (∀ i j, S.matrixEntry i j = Φ i j * T.matrixEntry i j) ∧ r = ‖S‖ } := by
  refine ⟨fun hΦ ↦ bddAbove_discreteSchurSet_of_isDiscreteSchurMultiplier hΦ, fun ⟨C₀, hC₀⟩ ↦ ?_⟩
  classical
  refine ((isDiscreteSchurMultiplier_and_discreteSchurNorm_le_iff Φ (le_max_left 0 C₀)).mpr
    fun s t ↦ ?_).1
  refine (Matrix.schurMultiplierNorm_le_iff _).mpr fun B hB ↦ ?_
  let T := ContinuousLinearMap.ofFiniteMatrix B
  let S := ContinuousLinearMap.ofFiniteMatrix
    ((Matrix.of fun (i : s) (j : t) ↦ Φ i.val j.val) ⊙ B)
  have hT : ‖T‖ ≤ 1 := by simpa only [T, ContinuousLinearMap.norm_ofFiniteMatrix] using hB
  have hS : ∀ i j, S.matrixEntry i j = Φ i j * T.matrixEntry i j := fun i j ↦ by
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ t
      · simp [S, T, ContinuousLinearMap.matrixEntry_ofFiniteMatrix_of_mem _ hi hj]
      · simp [S, T, ContinuousLinearMap.matrixEntry_ofFiniteMatrix_of_notMem_right _ i hj]
    · simp [S, T, ContinuousLinearMap.matrixEntry_ofFiniteMatrix_of_notMem_left _ hi j]
  exact ((ContinuousLinearMap.norm_ofFiniteMatrix _).symm.trans_le
    (hC₀ ⟨T, S, hT, hS, rfl⟩)).trans (le_max_right 0 C₀)

end MultiplierAndNorm

end SchurMultiplier
