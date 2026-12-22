module

public import PaperLib.LinearAlgebra.StructuredTensor.CompletelyPositive
public import PaperLib.LinearAlgebra.StructuredTensor.MaxEigenvalue
public import Mathlib.Analysis.Complex.Norm

import Mathlib.Analysis.Complex.Basic

/-!
# Symmetrization, Complex Eigenpairs, and Qi's Gershgorin Theorem

Reusable theory for real cubic tensors `CubicTensor m n ℝ` building on
`StructuredTensor.Basic`, `StructuredTensor.Positivity`, `StructuredTensor.Dominance`,
`StructuredTensor.Eigenvalue`, `StructuredTensor.CompletelyPositive`, and
`StructuredTensor.MaxEigenvalue`: Z/H-spectral criteria for positive (semi)definiteness, canonical
symmetrization and polarization uniqueness, maximal H-eigenvalues and H-spectral radius via
negation duality, complex eigenpairs, and Qi's (2005) tensor Gershgorin circle theorem.

## Main declarations

* Spectral characterizations of positive (semi)definiteness:
  `CubicTensor.isPosSemidef_iff_forall_homogForm_nonneg`, `CubicTensor.IsPosSemidef.add`,
  `CubicTensor.IsPosSemidef.smul`, `CubicTensor.isPosDef_iff_minHEigenvalue_pos`,
  `CubicTensor.isPosDef_iff_forall_isHEigenvalue_pos`,
  `CubicTensor.isPosSemidef_iff_forall_isHEigenvalue_nonneg`,
  `CubicTensor.isPosDef_iff_minZEigenvalue_pos`,
  `CubicTensor.isPosDef_iff_forall_isZEigenvalue_pos`,
  `CubicTensor.isPosSemidef_iff_forall_isZEigenvalue_nonneg`.
* Symmetrization and polarization uniqueness: `CubicTensor.symmetrize`,
  `CubicTensor.isSymmetric_symmetrize`, `CubicTensor.IsSymmetric.symmetrize_eq`,
  `CubicTensor.symmetrize_idem`, `CubicTensor.allModeMatrixProd_symmetrize`,
  `CubicTensor.homogForm_symmetrize`, `CubicTensor.isPosDef_symmetrize_iff`,
  `CubicTensor.isPosSemidef_symmetrize_iff`, `CubicTensor.symmetrize_two_toMatrix`,
  `CubicTensor.eq_zero_of_isSymmetric_of_forall_homogForm_zero`,
  `CubicTensor.eq_symmetrize_of_isSymmetric_of_forall_homogForm_eq`,
  `CubicTensor.existsUnique_isSymmetric_homogForm_eq`.
* Maximum H-eigenvalues, negation duality, and H-spectral radius: `CubicTensor.maxHEigenvalue`,
  `CubicTensor.hSpectralRadius`, `CubicTensor.minZEigenvalue_neg`, `CubicTensor.maxZEigenvalue_neg`,
  `CubicTensor.minHEigenvalue_neg`, `CubicTensor.maxHEigenvalue_neg`,
  `CubicTensor.maxZEigenvalue_mem_zEigenvalueSet`,
  `CubicTensor.maxHEigenvalue_mem_hEigenvalueSet`,
  `CubicTensor.homogForm_le_maxZEigenvalue_mul_dotProduct_pow`,
  `CubicTensor.homogForm_le_maxHEigenvalue_mul_sum_pow`, `CubicTensor.hSpectralRadius_eq_max`.
* Complex eigenpairs and Qi's Gershgorin theorem: `CubicTensor.toComplex_zero`,
  `CubicTensor.toComplex_add`, `CubicTensor.toComplex_neg`, `CubicTensor.toComplex_sub`,
  `CubicTensor.toComplex_smul`, `CubicTensor.IsSymmetric.toComplex`,
  `CubicTensor.vecContract_toComplex_ofReal`, `CubicTensor.homogForm_toComplex_ofReal`,
  `CubicTensor.IsComplexEigenpair`, `CubicTensor.IsComplexEigenvalue`,
  `CubicTensor.IsHEigenpair.isComplexEigenpair`, `CubicTensor.IsHEigenvalue.isComplexEigenvalue`,
  `CubicTensor.IsZEigenvalue.isEEigenvalue`, `CubicTensor.isEEigenpair_two_imp_isComplexEigenpair`,
  `CubicTensor.offDiagSliceSum`, `CubicTensor.exists_norm_sub_diag_le_offDiagSliceSum`,
  `CubicTensor.exists_abs_sub_diag_le_offDiagSliceSum`,
  `CubicTensor.abs_le_sum_abs_of_isHEigenvalue`, `CubicTensor.hSpectralRadius_le_sum_abs`.
* Diagonal H-spectrum and `Fin 2` witnesses: `CubicTensor.hEigenvalueSet_diagonal`,
  `CubicTensor.skewSymmWitness`, `CubicTensor.symmetrize_nonSymmWitness`,
  `CubicTensor.hSpectralRadius_diagonal_neg_three_two`,
  `CubicTensor.isComplexEigenpair_skewSymmWitness_I`.

## References

* Li Ye, Yisheng Song, *Positive Definiteness and Stability of Interval Tensors*,
  arXiv:2509.11540 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Pointwise

namespace CubicTensor

/-! ### Private combinatorial and analytic helpers -/

private def permIdxEquiv {m n : ℕ} (π : Equiv.Perm (Fin m)) :
    (Fin m → Fin n) ≃ (Fin m → Fin n) :=
  ⟨(· ∘ π), (· ∘ π.symm), fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩

private def liftSuccPerm {r : ℕ} (π : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r + 1)) where
  toFun := Fin.cases 0 (fun j ↦ (π j).succ)
  invFun := Fin.cases 0 (fun j ↦ (π.symm j).succ)
  left_inv k := Fin.cases rfl (fun j ↦ by simp) k
  right_inv k := Fin.cases rfl (fun j ↦ by simp) k

private lemma exists_coord_ne_zero {n : ℕ} {R : Type*} [Zero R] {x : Fin n → R} (hx : x ≠ 0) :
    ∃ i : Fin n, x i ≠ 0 := by
  by_contra hall; push Not at hall; exact hx (funext hall)

private lemma univ_perm_fin_two :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  decide

/-! ### Section 1: Spectral characterizations of positive (semi)definiteness -/

section PosSemidef
variable {m n : ℕ}

/-- For `0 < m`, `A` is positive semidefinite iff `0 ≤ A.homogForm x` for every `x : Fin n → ℝ`. -/
theorem isPosSemidef_iff_forall_homogForm_nonneg (_hm : 0 < m) (A : CubicTensor m n ℝ) :
    A.IsPosSemidef ↔ ∀ x : Fin n → ℝ, 0 ≤ A.homogForm x := Iff.rfl

/-- Sum of two positive semidefinite cubic tensors is positive semidefinite. -/
theorem IsPosSemidef.add {A B : CubicTensor m n ℝ} (hA : A.IsPosSemidef) (hB : B.IsPosSemidef) :
    (A + B).IsPosSemidef :=
  fun x ↦ by rw [homogForm_add]; exact add_nonneg (hA x) (hB x)

/-- Nonnegative scalar multiplication preserves positive semidefiniteness. -/
theorem IsPosSemidef.smul {c : ℝ} (hc : 0 ≤ c) {A : CubicTensor m n ℝ} (hA : A.IsPosSemidef) :
    (c • A).IsPosSemidef :=
  fun x ↦ by rw [homogForm_smul_left]; exact mul_nonneg hc (hA x)

/-- Even-order symmetric H-eigenvalue characterization of positive definiteness:
`A.IsPosDef ↔ 0 < A.minHEigenvalue`. -/
theorem isPosDef_iff_minHEigenvalue_pos (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    A.IsPosDef ↔ 0 < A.minHEigenvalue := by
  rw [isPosDef_iff]; exact forall_ne_zero_homogForm_pos_iff_minHEigenvalue_pos hm_even hm hn hA

/-- Even-order symmetric H-eigenvalue characterization of positive definiteness:
`A.IsPosDef ↔ ∀ lam, A.IsHEigenvalue lam → 0 < lam`. -/
theorem isPosDef_iff_forall_isHEigenvalue_pos (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    A.IsPosDef ↔ ∀ lam : ℝ, A.IsHEigenvalue lam → 0 < lam := by
  rw [isPosDef_iff_minHEigenvalue_pos hm_even hm hn hA]
  exact ⟨fun hpos lam hlam ↦
      lt_of_lt_of_le hpos (minHEigenvalue_le_of_isHEigenvalue hm_even (by omega) hlam),
    fun hall ↦ hall A.minHEigenvalue
      ((mem_hEigenvalueSet_iff A _).mp (minHEigenvalue_mem_hEigenvalueSet hm_even hm hn hA))⟩

/-- Even-order symmetric H-eigenvalue characterization of positive semidefiniteness:
`A.IsPosSemidef ↔ ∀ lam, A.IsHEigenvalue lam → 0 ≤ lam`. -/
theorem isPosSemidef_iff_forall_isHEigenvalue_nonneg (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    A.IsPosSemidef ↔ ∀ lam : ℝ, A.IsHEigenvalue lam → 0 ≤ lam := by
  rw [isPosSemidef_iff_minHEigenvalue_nonneg hm_even hm hn hA]
  exact ⟨fun hnn lam hlam ↦
      hnn.trans (minHEigenvalue_le_of_isHEigenvalue hm_even (by omega) hlam),
    fun hall ↦ hall A.minHEigenvalue
      ((mem_hEigenvalueSet_iff A _).mp (minHEigenvalue_mem_hEigenvalueSet hm_even hm hn hA))⟩

/-- Even-order symmetric Z-eigenvalue characterization of positive definiteness:
`A.IsPosDef ↔ 0 < A.minZEigenvalue`. -/
theorem isPosDef_iff_minZEigenvalue_pos (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    A.IsPosDef ↔ 0 < A.minZEigenvalue := by
  rw [isPosDef_iff]; exact forall_ne_zero_homogForm_pos_iff_minZEigenvalue_pos hm_even hm hn hA

/-- Even-order symmetric Z-eigenvalue characterization of positive definiteness:
`A.IsPosDef ↔ ∀ lam, A.IsZEigenvalue lam → 0 < lam`. -/
theorem isPosDef_iff_forall_isZEigenvalue_pos (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    A.IsPosDef ↔ ∀ lam : ℝ, A.IsZEigenvalue lam → 0 < lam := by
  rw [isPosDef_iff_minZEigenvalue_pos hm_even hm hn hA]
  exact ⟨fun hpos lam hlam ↦
      lt_of_lt_of_le hpos (minZEigenvalue_le_of_isZEigenvalue (by omega) hlam),
    fun hall ↦ hall A.minZEigenvalue
      ((mem_zEigenvalueSet_iff A _).mp (minZEigenvalue_mem_zEigenvalueSet hm_even hm hn hA))⟩

/-- Even-order symmetric Z-eigenvalue characterization of positive semidefiniteness:
`A.IsPosSemidef ↔ ∀ lam, A.IsZEigenvalue lam → 0 ≤ lam`. -/
theorem isPosSemidef_iff_forall_isZEigenvalue_nonneg (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    A.IsPosSemidef ↔ ∀ lam : ℝ, A.IsZEigenvalue lam → 0 ≤ lam := by
  rw [isPosSemidef_iff_minZEigenvalue_nonneg hm_even hm hn hA]
  exact ⟨fun hnn lam hlam ↦
      hnn.trans (minZEigenvalue_le_of_isZEigenvalue (by omega) hlam),
    fun hall ↦ hall A.minZEigenvalue
      ((mem_zEigenvalueSet_iff A _).mp (minZEigenvalue_mem_zEigenvalueSet hm_even hm hn hA))⟩

end PosSemidef

/-! ### Section 2: Symmetrization and polarization uniqueness -/

section Symmetrize
variable {m n : ℕ}

/-- Canonical symmetrization of a real cubic tensor by averaging over all `m!` mode
permutations. -/
noncomputable def symmetrize (A : CubicTensor m n ℝ) : CubicTensor m n ℝ :=
  fun idx ↦ ((m.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin m), A (idx ∘ σ)

theorem symmetrize_def (A : CubicTensor m n ℝ) :
    A.symmetrize = fun idx ↦ ((m.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin m), A (idx ∘ σ) := rfl

@[simp, grind =] theorem symmetrize_apply (A : CubicTensor m n ℝ) (idx : Fin m → Fin n) :
    A.symmetrize idx = ((m.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin m), A (idx ∘ σ) := rfl

/-- The symmetrization `A.symmetrize` is symmetric for every cubic tensor `A`. -/
theorem isSymmetric_symmetrize (A : CubicTensor m n ℝ) : A.symmetrize.IsSymmetric := by
  rw [isSymmetric_iff]; intro π idx; simp only [symmetrize_apply]; congr 1
  have hcomp (σ : Equiv.Perm (Fin m)) : (idx ∘ π) ∘ σ = idx ∘ (π * σ) := rfl
  simp_rw [hcomp]
  exact Equiv.sum_comp (Equiv.mulLeft π) (fun τ ↦ A (idx ∘ τ))

/-- Symmetrization fixes every already-symmetric cubic tensor. -/
theorem IsSymmetric.symmetrize_eq {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    A.symmetrize = A := by
  rw [isSymmetric_iff] at hA
  funext idx; rw [symmetrize_apply]
  simp_rw [hA _ idx, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]

/-- Symmetrization is an idempotent projection onto symmetric tensors. -/
@[simp] theorem symmetrize_idem (A : CubicTensor m n ℝ) :
    A.symmetrize.symmetrize = A.symmetrize := (isSymmetric_symmetrize A).symmetrize_eq

/-- Symmetrization maps the zero tensor to zero. -/
@[simp] theorem symmetrize_zero : (0 : CubicTensor m n ℝ).symmetrize = 0 :=
  isSymmetric_zero.symmetrize_eq

/-- Symmetrization is additive. -/
theorem symmetrize_add (A B : CubicTensor m n ℝ) :
    (A + B).symmetrize = A.symmetrize + B.symmetrize := by
  funext idx; simp only [symmetrize_apply, Pi.add_apply, Finset.sum_add_distrib, mul_add]

/-- Symmetrization commutes with scalar multiplication. -/
theorem symmetrize_smul (c : ℝ) (A : CubicTensor m n ℝ) :
    (c • A).symmetrize = c • A.symmetrize := by
  funext idx; simp only [symmetrize_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- Symmetrization commutes with negation. -/
theorem symmetrize_neg (A : CubicTensor m n ℝ) : (-A).symmetrize = -A.symmetrize := by
  simpa using symmetrize_smul (-1 : ℝ) A

/-- Symmetrization commutes with subtraction. -/
theorem symmetrize_sub (A B : CubicTensor m n ℝ) :
    (A - B).symmetrize = A.symmetrize - B.symmetrize := by
  rw [sub_eq_add_neg, symmetrize_add, symmetrize_neg, ← sub_eq_add_neg]

/-- Entrywise monotonicity of symmetrization. -/
theorem symmetrize_mono {A B : CubicTensor m n ℝ} (h : A ≤ B) :
    A.symmetrize ≤ B.symmetrize := fun idx ↦ by
  simp only [symmetrize_apply]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ h (idx ∘ σ))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Symmetrization commutes with simultaneous all-mode matrix multiplication. -/
theorem allModeMatrixProd_symmetrize (A : CubicTensor m n ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    (A.allModeMatrixProd B).symmetrize = A.symmetrize.allModeMatrixProd B := by
  funext idx; simp only [symmetrize_apply, allModeMatrixProd_apply, Function.comp_apply]
  have hperm (σ : Equiv.Perm (Fin m)) :
      (∑ jdx : Fin m → Fin n, A jdx * ∏ k : Fin m, B (idx (σ k)) (jdx k)) =
        ∑ jdx : Fin m → Fin n, A (jdx ∘ σ) * ∏ k : Fin m, B (idx k) (jdx k) := by
    rw [← Equiv.sum_comp (permIdxEquiv σ)]
    refine Finset.sum_congr rfl fun jdx _ ↦ ?_
    simp only [permIdxEquiv, Equiv.coe_fn_mk, Function.comp_apply]
    congr 1; exact Equiv.prod_comp σ (fun k ↦ B (idx k) (jdx k))
  simp_rw [hperm]; rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun jdx _ ↦ by rw [← Finset.sum_mul, mul_assoc]

/-- Symmetrization preserves the homogeneous polynomial `A.homogForm`. -/
@[simp] theorem homogForm_symmetrize (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    A.symmetrize.homogForm x = A.homogForm x := by
  simp only [homogForm_def, symmetrize_apply, mul_assoc, Finset.sum_mul]
  simp_rw [← Finset.mul_sum]; rw [Finset.sum_comm]
  have hperm (σ : Equiv.Perm (Fin m)) :
      (∑ idx : Fin m → Fin n, A (idx ∘ σ) * ∏ k : Fin m, x (idx k)) =
        ∑ idx : Fin m → Fin n, A idx * ∏ k : Fin m, x (idx k) := by
    conv_rhs => rw [← Equiv.sum_comp (permIdxEquiv σ)]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [permIdxEquiv, Equiv.coe_fn_mk, Function.comp_apply]
    congr 1; exact (Equiv.prod_comp σ (fun k ↦ x (idx k))).symm
  simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]

/-- A tensor is positive definite iff its symmetrization is positive definite. -/
theorem isPosDef_symmetrize_iff (A : CubicTensor m n ℝ) :
    A.symmetrize.IsPosDef ↔ A.IsPosDef := by
  simp only [isPosDef_iff, homogForm_symmetrize]

/-- A tensor is positive semidefinite iff its symmetrization is positive semidefinite. -/
theorem isPosSemidef_symmetrize_iff (A : CubicTensor m n ℝ) :
    A.symmetrize.IsPosSemidef ↔ A.IsPosSemidef := by
  simp only [isPosSemidef_iff, homogForm_symmetrize]

/-- For order `m = 2`, tensor symmetrization corresponds to `(1 / 2) • (M + Mᵀ)`. -/
theorem symmetrize_two_toMatrix (A : CubicTensor 2 n ℝ) :
    A.symmetrize.toMatrix = (2 : ℝ)⁻¹ • (A.toMatrix + A.toMatrixᵀ) := by
  ext i j
  rw [toMatrix_apply, symmetrize_apply, univ_perm_fin_two, Finset.sum_pair (by decide)]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, toMatrix_apply,
    smul_eq_mul, show (Nat.factorial 2 : ℝ) = 2 by norm_num]
  have h1 : (![i, j] : Fin 2 → Fin n) ∘ (1 : Equiv.Perm (Fin 2)) = ![i, j] := rfl
  have hswap : (![i, j] : Fin 2 → Fin n) ∘ Equiv.swap (0 : Fin 2) 1 = ![j, i] := by
    funext k; fin_cases k <;> rfl
  rw [h1, hswap]

private lemma vecContract_eq_homogForm_cons {r n : ℕ} (A : CubicTensor (r + 1) n ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    A.vecContract x i = homogForm (fun tail : Fin r → Fin n ↦ A (Fin.cons i tail)) x := by
  rw [vecContract_apply_of_pos (Nat.succ_pos r), homogForm_def]
  have hzero : (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) = 0 := rfl
  rw [hzero, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) ↦ Fin n)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.cons_zero]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]; refine Finset.sum_congr rfl fun tail _ ↦ ?_; congr 1
    have herase : (Finset.univ : Finset (Fin (r + 1))).erase 0 =
        Finset.univ.map ⟨Fin.succ, Fin.succ_injective r⟩ := by
      ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hk ↦ ⟨k.pred hk, Fin.succ_pred k hk⟩,
        by rintro ⟨j, rfl⟩; exact Fin.succ_ne_zero j⟩
    rw [herase, Finset.prod_map]; rfl
  · intro j _ hji; simp only [hji, ↓reduceIte, Finset.sum_const_zero]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

private lemma eq_zero_of_isSymmetric_aux {n : ℕ} :
    ∀ {m : ℕ} {A : CubicTensor m n ℝ},
      A.IsSymmetric → (∀ x : Fin n → ℝ, A.homogForm x = 0) → A = 0
  | 0, A, _, h0 => by
    funext idx; have hz := h0 0
    rw [homogForm_def, Finset.sum_eq_single idx] at hz
    · simpa using hz
    · intro jdx _ hne; exact absurd (Subsingleton.elim jdx idx) hne
    · exact fun h ↦ absurd (Finset.mem_univ idx) h
  | r + 1, A, hA, h0 => by
    have hvec (x : Fin n → ℝ) (i : Fin n) : A.vecContract x i = 0 := by
      have hf1 : HasFDerivAt A.homogForm (A.homogFormFDeriv x) x :=
        hA.hasFDerivAt_homogForm (Nat.succ_pos r) x
      have hf2 : HasFDerivAt A.homogForm (0 : (Fin n → ℝ) →L[ℝ] ℝ) x := by
        rw [show A.homogForm = fun _ ↦ (0 : ℝ) from funext h0]; exact hasFDerivAt_const 0 x
      have hcon := DFunLike.congr_fun (hf1.unique hf2) (Pi.single i 1)
      rw [homogFormFDeriv_apply, _root_.zero_apply, dotProduct_single, mul_one] at hcon
      exact (mul_eq_zero.mp hcon).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r))
    have hslice (i : Fin n) : (fun tail : Fin r → Fin n ↦ A (Fin.cons i tail)) = 0 := by
      refine eq_zero_of_isSymmetric_aux ?_ fun x ↦ ?_
      · rw [isSymmetric_iff]; intro π tail
        have hcons : Fin.cons i (tail ∘ π) = Fin.cons i tail ∘ liftSuccPerm π :=
          funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k
        change A (Fin.cons i (tail ∘ π)) = A (Fin.cons i tail)
        rw [hcons]; exact (isSymmetric_iff A).mp hA (liftSuccPerm π) _
      · rw [← vecContract_eq_homogForm_cons, hvec]
    funext idx; rw [← Fin.cons_self_tail idx]; exact congrFun (hslice (idx 0)) (Fin.tail idx)

/-- **Polarization uniqueness**: if a symmetric real cubic tensor has identically vanishing
homogeneous form, then it is the zero tensor. -/
theorem eq_zero_of_isSymmetric_of_forall_homogForm_zero {A : CubicTensor m n ℝ}
    (hA : A.IsSymmetric) (h0 : ∀ x : Fin n → ℝ, A.homogForm x = 0) : A = 0 :=
  eq_zero_of_isSymmetric_aux hA h0

/-- Any symmetric tensor sharing the homogeneous form of `A` equals `A.symmetrize`. -/
theorem eq_symmetrize_of_isSymmetric_of_forall_homogForm_eq {A B : CubicTensor m n ℝ}
    (hB : B.IsSymmetric) (h : ∀ x : Fin n → ℝ, B.homogForm x = A.homogForm x) :
    B = A.symmetrize := by
  refine sub_eq_zero.mp (eq_zero_of_isSymmetric_of_forall_homogForm_zero
    (isSymmetric_sub hB (isSymmetric_symmetrize A)) fun x ↦ ?_)
  rw [homogForm_sub, h x, homogForm_symmetrize, sub_self]

/-- Existence and uniqueness of the symmetric tensor representing `A.homogForm`. -/
theorem existsUnique_isSymmetric_homogForm_eq (A : CubicTensor m n ℝ) :
    ∃! B : CubicTensor m n ℝ, B.IsSymmetric ∧ ∀ x : Fin n → ℝ, B.homogForm x = A.homogForm x :=
  ⟨A.symmetrize, ⟨isSymmetric_symmetrize A, homogForm_symmetrize A⟩,
    fun _ ⟨hB, h⟩ ↦ eq_symmetrize_of_isSymmetric_of_forall_homogForm_eq hB h⟩

end Symmetrize

/-! ### Section 3: Maximum Z/H-eigenvalues and H-spectral radius -/

section MaxEigenvalue
variable {m n : ℕ}

/-- Negation in the tensor argument of `homogForm` over a commutative ring. -/
theorem homogForm_neg_left {R : Type*} [CommRing R] (A : CubicTensor m n R) (x : Fin n → R) :
    (-A).homogForm x = -A.homogForm x :=
  homogForm_neg A x

/-- Negation in the tensor argument of `vecContract` over a commutative ring. -/
theorem vecContract_neg_left {R : Type*} [CommRing R] (A : CubicTensor m n R) (x : Fin n → R) :
    (-A).vecContract x = -A.vecContract x :=
  vecContract_neg A x

/-- The supremum (maximum for even symmetric tensors) of the H-eigenvalue spectrum of `A`. -/
noncomputable def maxHEigenvalue (A : CubicTensor m n ℝ) : ℝ := sSup A.hEigenvalueSet

theorem maxHEigenvalue_def (A : CubicTensor m n ℝ) :
    A.maxHEigenvalue = sSup A.hEigenvalueSet := rfl

/-- The H-spectral radius `sSup ((|·|) '' A.hEigenvalueSet)` of a real cubic tensor `A`. -/
noncomputable def hSpectralRadius (A : CubicTensor m n ℝ) : ℝ :=
  sSup ((|·|) '' A.hEigenvalueSet)

theorem hSpectralRadius_def (A : CubicTensor m n ℝ) :
    A.hSpectralRadius = sSup ((|·|) '' A.hEigenvalueSet) := rfl

/-- Negating `A` negates the eigenvalue in every Z-eigenpair. -/
theorem isZEigenpair_neg_iff (A : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    (-A).IsZEigenpair lam x ↔ A.IsZEigenpair (-lam) x := by
  rw [isZEigenpair_iff, isZEigenpair_iff, vecContract_neg, neg_smul, neg_eq_iff_eq_neg]

/-- Negating `A` negates Z-eigenvalues. -/
theorem isZEigenvalue_neg_iff (A : CubicTensor m n ℝ) (lam : ℝ) :
    (-A).IsZEigenvalue lam ↔ A.IsZEigenvalue (-lam) := by
  simp only [isZEigenvalue_iff, isZEigenpair_neg_iff]

/-- The Z-eigenvalue set of `-A` is `-A.zEigenvalueSet`. -/
theorem zEigenvalueSet_neg (A : CubicTensor m n ℝ) :
    (-A).zEigenvalueSet = -A.zEigenvalueSet := by
  ext lam; simp only [mem_zEigenvalueSet_iff, Set.mem_neg, isZEigenvalue_neg_iff]

/-- Negating `A` negates the eigenvalue in every H-eigenpair. -/
theorem isHEigenpair_neg_iff (A : CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    (-A).IsHEigenpair lam x ↔ A.IsHEigenpair (-lam) x := by
  rw [isHEigenpair_iff, isHEigenpair_iff, vecContract_neg, neg_smul, neg_eq_iff_eq_neg]

/-- Negating `A` negates H-eigenvalues. -/
theorem isHEigenvalue_neg_iff (A : CubicTensor m n ℝ) (lam : ℝ) :
    (-A).IsHEigenvalue lam ↔ A.IsHEigenvalue (-lam) := by
  simp only [isHEigenvalue_iff, isHEigenpair_neg_iff]

/-- The H-eigenvalue set of `-A` is `-A.hEigenvalueSet`. -/
theorem hEigenvalueSet_neg (A : CubicTensor m n ℝ) :
    (-A).hEigenvalueSet = -A.hEigenvalueSet := by
  ext lam; simp only [mem_hEigenvalueSet_iff, Set.mem_neg, isHEigenvalue_neg_iff]

/-- Unconditional negation duality: `(-A).minZEigenvalue = -A.maxZEigenvalue`. -/
theorem minZEigenvalue_neg (A : CubicTensor m n ℝ) :
    (-A).minZEigenvalue = -A.maxZEigenvalue := by
  rw [minZEigenvalue_def, maxZEigenvalue_def, zEigenvalueSet_neg, Real.sInf_neg]

/-- Unconditional negation duality: `(-A).maxZEigenvalue = -A.minZEigenvalue`. -/
theorem maxZEigenvalue_neg (A : CubicTensor m n ℝ) :
    (-A).maxZEigenvalue = -A.minZEigenvalue := by
  rw [maxZEigenvalue_def, minZEigenvalue_def, zEigenvalueSet_neg, Real.sSup_neg]

/-- Unconditional negation duality: `(-A).minHEigenvalue = -A.maxHEigenvalue`. -/
theorem minHEigenvalue_neg (A : CubicTensor m n ℝ) :
    (-A).minHEigenvalue = -A.maxHEigenvalue := by
  rw [minHEigenvalue_def, maxHEigenvalue_def, hEigenvalueSet_neg, Real.sInf_neg]

/-- Unconditional negation duality: `(-A).maxHEigenvalue = -A.minHEigenvalue`. -/
theorem maxHEigenvalue_neg (A : CubicTensor m n ℝ) :
    (-A).maxHEigenvalue = -A.minHEigenvalue := by
  rw [maxHEigenvalue_def, minHEigenvalue_def, hEigenvalueSet_neg, Real.sSup_neg]

/-- `maxHEigenvalue` is an upper bound for all H-eigenvalues of `A` when `m > 0` is even. -/
theorem le_maxHEigenvalue_of_isHEigenvalue (hm_even : Even m) (hm : 0 < m)
    {A : CubicTensor m n ℝ} {lam : ℝ} (h : A.IsHEigenvalue lam) : lam ≤ A.maxHEigenvalue :=
  le_csSup (hEigenvalueSet_bddAbove hm_even hm A) ((mem_hEigenvalueSet_iff A lam).mpr h)

private lemma bddAbove_abs_image_hEigenvalueSet (hm_even : Even m) (hm : 0 < m)
    (A : CubicTensor m n ℝ) : BddAbove ((|·|) '' A.hEigenvalueSet) := by
  rcases hEigenvalueSet_bddBelow hm_even hm A with ⟨L, hL⟩
  rcases hEigenvalueSet_bddAbove hm_even hm A with ⟨U, hU⟩
  refine ⟨max |L| |U|, ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩
  exact abs_le.mpr ⟨by linarith [hL hlam, neg_abs_le L, le_max_left |L| |U|],
    by linarith [hU hlam, le_abs_self U, le_max_right |L| |U|]⟩

/-- Every H-eigenvalue satisfies `|lam| ≤ A.hSpectralRadius` when `m > 0` is even. -/
theorem abs_le_hSpectralRadius_of_isHEigenvalue (hm_even : Even m) (hm : 0 < m)
    {A : CubicTensor m n ℝ} {lam : ℝ} (h : A.IsHEigenvalue lam) :
    |lam| ≤ A.hSpectralRadius :=
  le_csSup (bddAbove_abs_image_hEigenvalueSet hm_even hm A)
    ⟨lam, (mem_hEigenvalueSet_iff A _).mpr h, rfl⟩

/-- The H-spectral radius of any cubic tensor is nonnegative. -/
theorem hSpectralRadius_nonneg (A : CubicTensor m n ℝ) : 0 ≤ A.hSpectralRadius := by
  rw [hSpectralRadius_def]; exact Real.sSup_nonneg (by rintro _ ⟨lam, _, rfl⟩; exact abs_nonneg lam)

/-- For symmetric `A` of even order `m ≥ 2` and dimension `n ≥ 1`, `maxZEigenvalue` is attained as
a Z-eigenvalue. -/
theorem maxZEigenvalue_mem_zEigenvalueSet (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) : A.maxZEigenvalue ∈ A.zEigenvalueSet := by
  have hmem := minZEigenvalue_mem_zEigenvalueSet hm_even hm hn (isSymmetric_neg hA)
  rwa [minZEigenvalue_neg, zEigenvalueSet_neg, Set.neg_mem_neg] at hmem

/-- For symmetric `A` of even order `m ≥ 2` and dimension `n ≥ 1`, `maxHEigenvalue` is attained as
an H-eigenvalue. -/
theorem maxHEigenvalue_mem_hEigenvalueSet (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) : A.maxHEigenvalue ∈ A.hEigenvalueSet := by
  have hmem := minHEigenvalue_mem_hEigenvalueSet hm_even hm hn (isSymmetric_neg hA)
  rwa [minHEigenvalue_neg, hEigenvalueSet_neg, Set.neg_mem_neg] at hmem

/-- Exact degree-`m` Z-eigenvalue upper bound on all of `Fin n → ℝ`. -/
theorem homogForm_le_maxZEigenvalue_mul_dotProduct_pow (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) (x : Fin n → ℝ) :
    A.homogForm x ≤ A.maxZEigenvalue * (x ⬝ᵥ x) ^ (m / 2) := by
  have hle := minZEigenvalue_mul_dotProduct_pow_le hm_even hm hn (isSymmetric_neg hA) x
  rw [minZEigenvalue_neg, homogForm_neg] at hle
  linarith

/-- Exact degree-`m` H-eigenvalue upper bound on all of `Fin n → ℝ`. -/
theorem homogForm_le_maxHEigenvalue_mul_sum_pow (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) (x : Fin n → ℝ) :
    A.homogForm x ≤ A.maxHEigenvalue * ∑ i : Fin n, x i ^ m := by
  have hle := minHEigenvalue_mul_sum_pow_le hm_even hm hn (isSymmetric_neg hA) x
  rw [minHEigenvalue_neg, homogForm_neg] at hle
  linarith

/-- For symmetric `A` of even order `m ≥ 2` and dimension `n ≥ 1`, the H-spectral radius equals
`max |A.minHEigenvalue| |A.maxHEigenvalue|`. -/
theorem hSpectralRadius_eq_max (hm_even : Even m) (hm : 2 ≤ m) (hn : 0 < n)
    {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    A.hSpectralRadius = max |A.minHEigenvalue| |A.maxHEigenvalue| := by
  have hm0 : 0 < m := by omega
  apply le_antisymm
  · rw [hSpectralRadius_def]
    refine Real.sSup_le ?_ (le_max_of_le_left (abs_nonneg _))
    rintro _ ⟨lam, hlam, rfl⟩
    have hlam' : A.IsHEigenvalue lam := (mem_hEigenvalueSet_iff A lam).mp hlam
    have hmin := minHEigenvalue_le_of_isHEigenvalue hm_even hm0 hlam'
    have hmax := le_maxHEigenvalue_of_isHEigenvalue hm_even hm0 hlam'
    exact abs_le.mpr
      ⟨by linarith [neg_abs_le A.minHEigenvalue, le_max_left |A.minHEigenvalue| |A.maxHEigenvalue|],
       by linarith [le_abs_self A.maxHEigenvalue,
         le_max_right |A.minHEigenvalue| |A.maxHEigenvalue|]⟩
  · exact max_le
      (abs_le_hSpectralRadius_of_isHEigenvalue hm_even hm0
        ((mem_hEigenvalueSet_iff A _).mp (minHEigenvalue_mem_hEigenvalueSet hm_even hm hn hA)))
      (abs_le_hSpectralRadius_of_isHEigenvalue hm_even hm0
        ((mem_hEigenvalueSet_iff A _).mp (maxHEigenvalue_mem_hEigenvalueSet hm_even hm hn hA)))

end MaxEigenvalue

/-! ### Section 4: Complex eigenpairs and Qi's Gershgorin theorem -/

section ComplexGershgorin
variable {m n : ℕ}

/-- `toComplex` preserves the zero tensor. -/
@[simp] theorem toComplex_zero : (0 : CubicTensor m n ℝ).toComplex = 0 := by
  funext idx; simp [toComplex_apply]

/-- `toComplex` commutes with addition. -/
theorem toComplex_add (A B : CubicTensor m n ℝ) :
    (A + B).toComplex = A.toComplex + B.toComplex := by
  funext idx; simp [toComplex_apply]

/-- `toComplex` commutes with negation. -/
theorem toComplex_neg (A : CubicTensor m n ℝ) : (-A).toComplex = -A.toComplex := by
  funext idx; simp [toComplex_apply]

/-- `toComplex` commutes with subtraction. -/
theorem toComplex_sub (A B : CubicTensor m n ℝ) :
    (A - B).toComplex = A.toComplex - B.toComplex := by
  funext idx; simp [toComplex_apply]

/-- `toComplex` commutes with real scalar multiplication. -/
theorem toComplex_smul (c : ℝ) (A : CubicTensor m n ℝ) :
    (c • A).toComplex = (c : ℂ) • A.toComplex := by
  funext idx; simp [toComplex_apply]

/-- `toComplex` preserves symmetry. -/
theorem IsSymmetric.toComplex {A : CubicTensor m n ℝ} (hA : A.IsSymmetric) :
    A.toComplex.IsSymmetric := by
  rw [isSymmetric_iff] at hA ⊢; intro π idx; simp only [toComplex_apply, hA π idx]

/-- Compatibility of `vecContract` under `toComplex` on real vectors. -/
theorem vecContract_toComplex_ofReal (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    A.toComplex.vecContract (fun i ↦ (x i : ℂ)) = fun i ↦ (A.vecContract x i : ℂ) := by
  funext i; by_cases hm : 0 < m
  · simp only [vecContract_apply_of_pos hm, toComplex_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    split_ifs <;> simp [Complex.ofReal_mul, Complex.ofReal_prod]
  · simp [vecContract_apply, hm]

/-- Compatibility of `homogForm` under `toComplex` on real vectors. -/
theorem homogForm_toComplex_ofReal (A : CubicTensor m n ℝ) (x : Fin n → ℝ) :
    A.toComplex.homogForm (fun i ↦ (x i : ℂ)) = (A.homogForm x : ℂ) := by
  simp only [homogForm_def, toComplex_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_prod]

/-- `(lam, x)` is a **complex eigenpair** (Qi's eigenvalue-eigenvector pair over `ℂ`) of a real
cubic tensor `A` if `x ≠ 0` and `A.toComplex.vecContract x = lam • powVec (m - 1) x`. -/
def IsComplexEigenpair (A : CubicTensor m n ℝ) (lam : ℂ) (x : Fin n → ℂ) : Prop :=
  x ≠ 0 ∧ A.toComplex.vecContract x = lam • powVec (m - 1) x

theorem isComplexEigenpair_def (A : CubicTensor m n ℝ) (lam : ℂ) (x : Fin n → ℂ) :
    A.IsComplexEigenpair lam x =
      (x ≠ 0 ∧ A.toComplex.vecContract x = lam • powVec (m - 1) x) := rfl

@[simp, grind =] theorem isComplexEigenpair_iff (A : CubicTensor m n ℝ) (lam : ℂ)
    (x : Fin n → ℂ) :
    A.IsComplexEigenpair lam x ↔
      x ≠ 0 ∧ A.toComplex.vecContract x = lam • powVec (m - 1) x := Iff.rfl

/-- `lam ∈ ℂ` is a **complex eigenvalue** of `A` if `A.IsComplexEigenpair lam x` for some `x`. -/
def IsComplexEigenvalue (A : CubicTensor m n ℝ) (lam : ℂ) : Prop :=
  ∃ x : Fin n → ℂ, A.IsComplexEigenpair lam x

theorem isComplexEigenvalue_def (A : CubicTensor m n ℝ) (lam : ℂ) :
    A.IsComplexEigenvalue lam = ∃ x : Fin n → ℂ, A.IsComplexEigenpair lam x := rfl

@[simp, grind =] theorem isComplexEigenvalue_iff (A : CubicTensor m n ℝ) (lam : ℂ) :
    A.IsComplexEigenvalue lam ↔ ∃ x : Fin n → ℂ, A.IsComplexEigenpair lam x := Iff.rfl

/-- Every real H-eigenpair embeds into `ℂ` as a complex eigenpair. -/
theorem IsHEigenpair.isComplexEigenpair {A : CubicTensor m n ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (h : A.IsHEigenpair lam x) :
    A.IsComplexEigenpair (lam : ℂ) (fun i ↦ (x i : ℂ)) := by
  refine ⟨fun h0 ↦ h.ne_zero (funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h0 i)), ?_⟩
  rw [vecContract_toComplex_ofReal, h.vecContract_eq]
  funext i; simp [powVec_apply]

/-- Every real H-eigenvalue embeds into `ℂ` as a complex eigenvalue. -/
theorem IsHEigenvalue.isComplexEigenvalue {A : CubicTensor m n ℝ} {lam : ℝ}
    (h : A.IsHEigenvalue lam) : A.IsComplexEigenvalue (lam : ℂ) := by
  rcases (isHEigenvalue_iff A lam).mp h with ⟨x, hx⟩
  exact ⟨_, hx.isComplexEigenpair⟩

/-- Every real Z-eigenvalue embeds into `ℂ` as an E-eigenvalue. -/
theorem IsZEigenvalue.isEEigenvalue {A : CubicTensor m n ℝ} {lam : ℝ}
    (h : A.IsZEigenvalue lam) : A.IsEEigenvalue (lam : ℂ) := by
  rcases (isZEigenvalue_iff A lam).mp h with ⟨x, hx⟩
  exact ⟨_, hx.isEEigenpair⟩

/-- At order `m = 2`, every complex E-eigenpair is a complex eigenpair. -/
theorem isEEigenpair_two_imp_isComplexEigenpair {A : CubicTensor 2 n ℝ} {lam : ℂ}
    {x : Fin n → ℂ} (h : A.IsEEigenpair lam x) : A.IsComplexEigenpair lam x :=
  ⟨h.ne_zero, by simpa [powVec_one_exp] using h.2⟩

/-- Off-diagonal mode-`0` slice `ℓ₁` radius `r_i(A) = ∑_{idx 0 = i, idx ≠ const i} |A idx|`
appearing in Qi's tensor Gershgorin circle theorem (zero if `m = 0`). -/
def offDiagSliceSum (A : CubicTensor m n ℝ) (i : Fin n) : ℝ :=
  if h : 0 < m then
    ∑ idx : Fin m → Fin n, if idx ⟨0, h⟩ = i ∧ idx ≠ (fun _ ↦ i) then |A idx| else 0
  else 0

theorem offDiagSliceSum_def (A : CubicTensor m n ℝ) (i : Fin n) :
    A.offDiagSliceSum i = if h : 0 < m then
      ∑ idx : Fin m → Fin n, if idx ⟨0, h⟩ = i ∧ idx ≠ (fun _ ↦ i) then |A idx| else 0
    else 0 := rfl

/-- The off-diagonal slice radius `A.offDiagSliceSum i` is always nonnegative. -/
theorem offDiagSliceSum_nonneg (A : CubicTensor m n ℝ) (i : Fin n) :
    0 ≤ A.offDiagSliceSum i := by
  rw [offDiagSliceSum_def]; split_ifs with h
  · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  · exact le_rfl

/-- Explicit sum formula for `offDiagSliceSum` when `0 < m`. -/
theorem offDiagSliceSum_of_pos (hm : 0 < m) (A : CubicTensor m n ℝ) (i : Fin n) :
    A.offDiagSliceSum i =
      ∑ idx : Fin m → Fin n, if idx ⟨0, hm⟩ = i ∧ idx ≠ (fun _ ↦ i) then |A idx| else 0 := by
  simp only [offDiagSliceSum_def, hm, ↓reduceDIte]

private lemma card_erase_zero_mode {m : ℕ} (hm : 0 < m) :
    ((Finset.univ : Finset (Fin m)).erase ⟨0, hm⟩).card = m - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- **Qi's Tensor Gershgorin Circle Theorem**: for `0 < m`, every complex eigenvalue `lam` of a
real cubic tensor `A` lies in at least one Gershgorin disk centered at `A (fun _ ↦ i)` with radius
`A.offDiagSliceSum i`. -/
theorem exists_norm_sub_diag_le_offDiagSliceSum (hm : 0 < m) {A : CubicTensor m n ℝ} {lam : ℂ}
    (hlam : A.IsComplexEigenvalue lam) :
    ∃ i : Fin n, ‖lam - (A (fun _ ↦ i) : ℂ)‖ ≤ A.offDiagSliceSum i := by
  rcases (isComplexEigenvalue_iff A lam).mp hlam with ⟨x, hx0, hvec⟩
  obtain ⟨j₀, hj₀⟩ := exists_coord_ne_zero hx0
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n ↦ ‖x j‖)
    ⟨j₀, Finset.mem_univ j₀⟩
  have hxi_pos : 0 < ‖x i‖ := lt_of_lt_of_le (norm_pos_iff.mpr hj₀) (hmax j₀ (Finset.mem_univ j₀))
  have hpow_pos : 0 < ‖x i‖ ^ (m - 1) := pow_pos hxi_pos (m - 1)
  have heq := congrFun hvec i
  rw [vecContract_apply_of_pos hm, Pi.smul_apply, smul_eq_mul, powVec_apply] at heq
  set idx₀ : Fin m → Fin n := fun _ ↦ i
  set s := (Finset.univ : Finset (Fin m)).erase ⟨0, hm⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx₀)] at heq
  have hdiag : (if idx₀ ⟨0, hm⟩ = i then A.toComplex idx₀ * ∏ k ∈ s, x (idx₀ k) else 0) =
      (A idx₀ : ℂ) * x i ^ (m - 1) := by
    simp only [idx₀, ↓reduceIte, toComplex_apply, Finset.prod_const]
    rw [show s.card = m - 1 from card_erase_zero_mode hm]
  rw [hdiag] at heq
  have hsub : (lam - (A idx₀ : ℂ)) * x i ^ (m - 1) =
      ∑ idx ∈ Finset.univ.erase idx₀,
        if idx ⟨0, hm⟩ = i then (A idx : ℂ) * ∏ k ∈ s, x (idx k) else 0 := by
    rw [sub_mul, ← heq]; simp only [toComplex_apply]; ring
  have hnorm : ‖lam - (A idx₀ : ℂ)‖ * ‖x i‖ ^ (m - 1) ≤
      A.offDiagSliceSum i * ‖x i‖ ^ (m - 1) := by
    calc ‖lam - (A idx₀ : ℂ)‖ * ‖x i‖ ^ (m - 1)
        = ‖(lam - (A idx₀ : ℂ)) * x i ^ (m - 1)‖ := by rw [norm_mul, norm_pow]
      _ ≤ ∑ idx ∈ Finset.univ.erase idx₀,
            ‖if idx ⟨0, hm⟩ = i then (A idx : ℂ) * ∏ k ∈ s, x (idx k) else 0‖ := by
          rw [hsub]; exact norm_sum_le _ _
      _ ≤ ∑ idx ∈ Finset.univ.erase idx₀,
            (if idx ⟨0, hm⟩ = i then |A idx| else 0) * ‖x i‖ ^ (m - 1) := by
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          split_ifs with hi
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc ∏ k ∈ s, ‖x (idx k)‖ ≤ ∏ _k ∈ s, ‖x i‖ := by
                  gcongr with k; exact hmax (idx k) (Finset.mem_univ _)
              _ = ‖x i‖ ^ (m - 1) := by
                  rw [Finset.prod_const, show s.card = m - 1 from card_erase_zero_mode hm]
          · simp
      _ = A.offDiagSliceSum i * ‖x i‖ ^ (m - 1) := by
          rw [← Finset.sum_mul, offDiagSliceSum_of_pos hm,
            ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ idx₀)]
          simp only [idx₀, ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
          congr 1; refine Finset.sum_congr rfl fun idx hidx ↦ ?_
          simp only [(Finset.mem_erase.mp hidx).1, not_false_eq_true, and_true]
  exact ⟨i, le_of_mul_le_mul_right hnorm hpow_pos⟩

private lemma abs_diag_add_offDiagSliceSum_le_sum_abs (hm : 0 < m) (A : CubicTensor m n ℝ)
    (i : Fin n) :
    |A (fun _ ↦ i)| + A.offDiagSliceSum i ≤ ∑ idx : Fin m → Fin n, |A idx| := by
  have hslice : |A (fun _ ↦ i)| + A.offDiagSliceSum i =
      ∑ idx : Fin m → Fin n, if idx ⟨0, hm⟩ = i then |A idx| else 0 := by
    rw [offDiagSliceSum_of_pos hm]
    conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin m ↦ i))]
    simp only [↓reduceIte]; congr 1
    rw [← Finset.add_sum_erase Finset.univ
      (fun idx : Fin m → Fin n ↦ if idx ⟨0, hm⟩ = i ∧ idx ≠ (fun _ ↦ i) then |A idx| else 0)
      (Finset.mem_univ (fun _ : Fin m ↦ i))]
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun idx hidx ↦ ?_
    simp only [(Finset.mem_erase.mp hidx).1, not_false_eq_true, and_true]
  rw [hslice]
  have htotal : (∑ idx : Fin m → Fin n, |A idx|) =
      ∑ j : Fin n, ∑ idx : Fin m → Fin n, if idx ⟨0, hm⟩ = j then |A idx| else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Finset.sum_ite_eq Finset.univ (idx ⟨0, hm⟩)]; simp
  rw [htotal]
  refine Finset.single_le_sum
    (f := fun j : Fin n ↦ ∑ idx : Fin m → Fin n, if idx ⟨0, hm⟩ = j then |A idx| else 0)
    (fun j _ ↦ Finset.sum_nonneg fun idx _ ↦ ?_) (Finset.mem_univ i)
  split_ifs <;> positivity

/-- Every complex eigenvalue `lam` of `A` (`0 < m`) satisfies `‖lam‖ ≤ ∑ idx, |A idx|`. -/
theorem norm_le_sum_abs_of_isComplexEigenvalue (hm : 0 < m) {A : CubicTensor m n ℝ} {lam : ℂ}
    (hlam : A.IsComplexEigenvalue lam) :
    ‖lam‖ ≤ ∑ idx : Fin m → Fin n, |A idx| := by
  obtain ⟨i, hi⟩ := exists_norm_sub_diag_le_offDiagSliceSum hm hlam
  calc ‖lam‖ = ‖(lam - (A (fun _ ↦ i) : ℂ)) + (A (fun _ ↦ i) : ℂ)‖ := by ring_nf
    _ ≤ ‖lam - (A (fun _ ↦ i) : ℂ)‖ + ‖(A (fun _ ↦ i) : ℂ)‖ := norm_add_le _ _
    _ = ‖lam - (A (fun _ ↦ i) : ℂ)‖ + |A (fun _ ↦ i)| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ A.offDiagSliceSum i + |A (fun _ ↦ i)| := by linarith
    _ = |A (fun _ ↦ i)| + A.offDiagSliceSum i := add_comm _ _
    _ ≤ ∑ idx : Fin m → Fin n, |A idx| := abs_diag_add_offDiagSliceSum_le_sum_abs hm A i

/-- Real Gershgorin corollary: for `0 < m`, every real H-eigenvalue `lam` of `A` satisfies
`|lam - A (fun _ ↦ i)| ≤ A.offDiagSliceSum i` for some `i : Fin n`. -/
theorem exists_abs_sub_diag_le_offDiagSliceSum (hm : 0 < m) {A : CubicTensor m n ℝ} {lam : ℝ}
    (hlam : A.IsHEigenvalue lam) :
    ∃ i : Fin n, |lam - A (fun _ ↦ i)| ≤ A.offDiagSliceSum i := by
  obtain ⟨i, hi⟩ := exists_norm_sub_diag_le_offDiagSliceSum hm hlam.isComplexEigenvalue
  exact ⟨i, by simpa [← Complex.ofReal_sub, Complex.norm_real] using hi⟩

/-- Every real H-eigenvalue `lam` of `A` (`0 < m`) satisfies `|lam| ≤ ∑ idx, |A idx|`. -/
theorem abs_le_sum_abs_of_isHEigenvalue (hm : 0 < m) {A : CubicTensor m n ℝ} {lam : ℝ}
    (hlam : A.IsHEigenvalue lam) :
    |lam| ≤ ∑ idx : Fin m → Fin n, |A idx| := by
  simpa [Complex.norm_real] using norm_le_sum_abs_of_isComplexEigenvalue hm hlam.isComplexEigenvalue

/-- Entrywise `ℓ₁` bound on the H-spectral radius for any real cubic tensor of order `0 < m`. -/
theorem hSpectralRadius_le_sum_abs (hm : 0 < m) (A : CubicTensor m n ℝ) :
    A.hSpectralRadius ≤ ∑ idx : Fin m → Fin n, |A idx| := by
  rw [hSpectralRadius_def]
  refine Real.sSup_le ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rintro _ ⟨lam, hlam, rfl⟩
  exact abs_le_sum_abs_of_isHEigenvalue hm ((mem_hEigenvalueSet_iff A lam).mp hlam)

end ComplexGershgorin

/-! ### Section 5: Diagonal H-spectrum and `Fin 2` witnesses -/

section Witnesses

/-- For `2 ≤ m`, the H-eigenvalue set of `diagonal d` is `Set.range d`. -/
theorem hEigenvalueSet_diagonal {m n : ℕ} (hm : 2 ≤ m) (d : Fin n → ℝ) :
    (diagonal (m := m) d).hEigenvalueSet = Set.range d := by
  have hm0 : 0 < m := by omega
  ext lam; simp only [mem_hEigenvalueSet_iff, isHEigenvalue_iff, isHEigenpair_iff, Set.mem_range]
  constructor
  · rintro ⟨x, hx0, hvec⟩
    obtain ⟨i, hi⟩ := exists_coord_ne_zero hx0
    have hcon := congrFun hvec i
    rw [vecContract_diagonal hm0, Pi.smul_apply, smul_eq_mul, powVec_apply] at hcon
    exact ⟨i, mul_right_cancel₀ (pow_ne_zero _ hi) hcon⟩
  · rintro ⟨i, rfl⟩
    refine ⟨Pi.single i 1, fun h ↦ by simpa using congrFun h i, funext fun j ↦ ?_⟩
    rw [vecContract_diagonal hm0, Pi.smul_apply, smul_eq_mul, powVec_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji, zero_pow (by omega : m - 1 ≠ 0)]

/-- Symmetrizing `nonSymmWitness` (`[[0, 1], [0, 0]]`) yields `(1 / 2) • symmNonDiagWitness`. -/
theorem symmetrize_nonSymmWitness :
    nonSymmWitness.symmetrize = (2 : ℝ)⁻¹ • symmNonDiagWitness := by
  rw [← ofMatrix_toMatrix nonSymmWitness.symmetrize,
    ← ofMatrix_toMatrix ((2 : ℝ)⁻¹ • symmNonDiagWitness)]
  congr 1
  rw [symmetrize_two_toMatrix, nonSymmWitness_def, toMatrix_ofMatrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp [symmNonDiagWitness_apply] <;> rfl

/-- `nonSymmWitness.symmetrize` differs from `nonSymmWitness` while preserving `homogForm`. -/
theorem symmetrize_nonSymmWitness_ne : nonSymmWitness.symmetrize ≠ nonSymmWitness :=
  fun h ↦ not_isSymmetric_nonSymmWitness (h ▸ isSymmetric_symmetrize nonSymmWitness)

/-- Minimum H-eigenvalue of `diagonal (m := 4) ![-3, 2]` equals `-3`. -/
theorem minHEigenvalue_diagonal_neg_three_two :
    (diagonal (m := 4) ![( -3 : ℝ), 2]).minHEigenvalue = -3 := by
  have hrange : Set.range ![( -3 : ℝ), 2] = {-3, 2} := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff,
      eq_comm]
  rw [minHEigenvalue_def, hEigenvalueSet_diagonal (by decide), hrange, sInf_pair]
  exact min_eq_left (by norm_num)

/-- Maximum H-eigenvalue of `diagonal (m := 4) ![-3, 2]` equals `2`. -/
theorem maxHEigenvalue_diagonal_neg_three_two :
    (diagonal (m := 4) ![( -3 : ℝ), 2]).maxHEigenvalue = 2 := by
  have hrange : Set.range ![( -3 : ℝ), 2] = {-3, 2} := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff,
      eq_comm]
  rw [maxHEigenvalue_def, hEigenvalueSet_diagonal (by decide), hrange, sSup_pair]
  exact max_eq_right (by norm_num)

/-- H-spectral radius of `diagonal (m := 4) ![-3, 2]` equals `3`. -/
theorem hSpectralRadius_diagonal_neg_three_two :
    (diagonal (m := 4) ![( -3 : ℝ), 2]).hSpectralRadius = 3 := by
  rw [hSpectralRadius_eq_max (by decide) (by decide) (by decide)
    (isDiagonal_diagonal _).isSymmetric, minHEigenvalue_diagonal_neg_three_two,
    maxHEigenvalue_diagonal_neg_three_two]
  norm_num

/-- Skew-symmetric order-2 real cubic tensor `[[0, -1], [1, 0]]`, having empty real H-spectrum yet
possessing complex eigenpair `(Complex.I, ![1, -Complex.I])` on the Gershgorin boundary. -/
def skewSymmWitness : CubicTensor 2 2 ℝ := ofMatrix (Matrix.of ![![0, -1], ![1, 0]])

theorem skewSymmWitness_def :
    skewSymmWitness = ofMatrix (Matrix.of ![![0, -1], ![1, 0]]) := rfl

@[simp, grind =] theorem skewSymmWitness_apply (idx : Fin 2 → Fin 2) :
    skewSymmWitness idx = (![![(0 : ℝ), -1], ![1, 0]]) (idx 0) (idx 1) := rfl

/-- `skewSymmWitness` has no real H-eigenvalues. -/
theorem hEigenvalueSet_skewSymmWitness_eq_empty :
    skewSymmWitness.hEigenvalueSet = ∅ := by
  ext lam; simp only [mem_hEigenvalueSet_iff, isHEigenvalue_iff, isHEigenpair_iff,
    Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro x hx0 hvec
  have h0 := congrFun hvec 0; have h1 := congrFun hvec 1
  simp only [vecContract_two_eq_mulVec, skewSymmWitness_def, toMatrix_ofMatrix, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, powVec_apply, Nat.reduceSub,
    pow_one] at h0 h1
  have hsq : (lam ^ 2 + 1) * x 0 = 0 := by linear_combination -lam * h0 + h1
  have hx0_zero : x 0 = 0 := (mul_eq_zero.mp hsq).resolve_left (by positivity)
  rw [hx0_zero] at h0
  have hx1_zero : x 1 = 0 := by linarith
  exact hx0 (funext fun i ↦ by fin_cases i <;> assumption)

/-- `(Complex.I, ![1, -Complex.I])` is a complex eigenpair of `skewSymmWitness`. -/
theorem isComplexEigenpair_skewSymmWitness_I :
    skewSymmWitness.IsComplexEigenpair Complex.I ![1, -Complex.I] := by
  refine ⟨fun h ↦ one_ne_zero (congrFun h 0), funext fun i ↦ ?_⟩
  rw [vecContract_two_eq_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, toComplex_apply, toMatrix_apply,
    skewSymmWitness_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.smul_apply, smul_eq_mul, powVec_apply, Nat.reduceSub, pow_one]
  fin_cases i <;> simp

/-- Off-diagonal Gershgorin slice radii of `skewSymmWitness` both equal `1`. -/
theorem offDiagSliceSum_skewSymmWitness (i : Fin 2) :
    skewSymmWitness.offDiagSliceSum i = 1 := by
  rw [offDiagSliceSum_of_pos (by decide), ← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm,
    Fintype.sum_prod_type]
  have h00 : (![(0 : Fin 2), 0] : Fin 2 → Fin 2) = fun _ ↦ 0 := by
    funext k; fin_cases k <;> rfl
  have h01 : (![(0 : Fin 2), 1] : Fin 2 → Fin 2) ≠ fun _ ↦ 0 := fun e ↦ by
    have := congrFun e 1; simp at this
  have h10 : (![(1 : Fin 2), 0] : Fin 2 → Fin 2) ≠ fun _ ↦ 1 := fun e ↦ by
    have := congrFun e 1; simp at this
  have h11 : (![(1 : Fin 2), 1] : Fin 2 → Fin 2) = fun _ ↦ 1 := by
    funext k; fin_cases k <;> rfl
  fin_cases i <;>
    simp [Fin.sum_univ_two, finTwoArrowEquiv, h00, h01, h10, h11, skewSymmWitness_apply]

/-- Sharp boundary attainment of Qi's Gershgorin inequality at `Complex.I` on `skewSymmWitness`. -/
theorem norm_I_sub_diag_eq_offDiagSliceSum_skewSymmWitness :
    ‖Complex.I - (skewSymmWitness (fun _ ↦ 0) : ℂ)‖ = skewSymmWitness.offDiagSliceSum 0 := by
  rw [offDiagSliceSum_skewSymmWitness]; simp [skewSymmWitness_apply]

/-- Separation witness: a real cubic tensor with empty real H-spectrum that nevertheless possesses a
complex eigenvalue lying on its Gershgorin circle. -/
theorem exists_isComplexEigenvalue_empty_hEigenvalueSet_two :
    ∃ (A : CubicTensor 2 2 ℝ) (lam : ℂ),
      A.hEigenvalueSet = ∅ ∧ A.IsComplexEigenvalue lam ∧
        ∃ i : Fin 2, ‖lam - (A (fun _ ↦ i) : ℂ)‖ ≤ A.offDiagSliceSum i :=
  ⟨skewSymmWitness, Complex.I, hEigenvalueSet_skewSymmWitness_eq_empty,
    ⟨_, isComplexEigenpair_skewSymmWitness_I⟩,
    exists_norm_sub_diag_le_offDiagSliceSum (by decide) ⟨_, isComplexEigenpair_skewSymmWitness_I⟩⟩

/-- Positive and negative witnesses for `IsEEigenvalue` on `Fin 2`. -/
theorem exists_isEEigenvalue_and_not_isEEigenvalue_two :
    (∃ (A : CubicTensor 4 2 ℝ) (lam : ℂ), A.IsEEigenvalue lam) ∧
      (∃ (A : CubicTensor 4 2 ℝ) (lam : ℂ), ¬ A.IsEEigenvalue lam) := by
  have hev : (diagonal (m := 4) ![(1 : ℝ), 2]).IsZEigenvalue 1 := ⟨_, isZEigenpair_diagonal_e0⟩
  refine ⟨⟨diagonal ![1, 2], 1, hev.isEEigenvalue⟩, ⟨0, 1, ?_⟩⟩
  rintro ⟨x, hx⟩
  have hval := hx.homogForm_eq (by decide)
  rw [toComplex_zero, homogForm_zero_left] at hval
  exact zero_ne_one hval

end Witnesses

end CubicTensor
