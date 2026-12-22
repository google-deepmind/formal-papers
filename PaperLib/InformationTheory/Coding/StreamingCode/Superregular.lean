/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Totally Nonsingular Matrices, Systematic MDS Parity Checks, and Extended Cauchy Constructions

This module develops **totally nonsingular** (superregular) matrices (`IsTotallyNonsingular`),
single-entry field-extension determinant perturbations and twisted column independence, systematic
`[I_a | C]` and twisted `(0, last) = α` Maximum Distance Separable (`IsMDS`) parity-check matrices,
Cauchy and extended Cauchy superregular constructions attaining the sharp alphabet threshold
`((r + m - 1 : ℕ) : ENat) ≤ ENat.card F` over arbitrary fields (and `r + m - 1 ≤ Nat.card F` over
finite fields), and concrete non-vacuity and sharpness witnesses over `ZMod 3` and
`GaloisField 2 2`.

## Main declarations

* `PaperLib.Matrix.IsTotallyNonsingular`, `PaperLib.Matrix.isTotallyNonsingular_def`,
  `PaperLib.Matrix.isTotallyNonsingular_iff`,
  `PaperLib.Matrix.IsTotallyNonsingular.isUnit_det_submatrix`,
  `PaperLib.Matrix.IsTotallyNonsingular.det_submatrix_ne_zero`,
  `PaperLib.Matrix.IsTotallyNonsingular.entry_ne_zero`
* `PaperLib.Matrix.IsTotallyNonsingular.transpose`,
  `PaperLib.Matrix.IsTotallyNonsingular.submatrix`,
  `PaperLib.Matrix.IsTotallyNonsingular.reindex`,
  `PaperLib.Matrix.IsTotallyNonsingular.scale_row_col`,
  `PaperLib.Matrix.IsTotallyNonsingular.map`,
  `PaperLib.Matrix.IsTotallyNonsingular.map_of_injective`,
  `PaperLib.Matrix.IsTotallyNonsingular.det_submatrix_fintype_ne_zero`,
  `PaperLib.Matrix.IsTotallyNonsingular.det_submatrix_finset_equiv_ne_zero`
* `PaperLib.Matrix.det_ne_zero_of_notMem_range_of_cofactor_ne_zero`,
  `PaperLib.Matrix.det_ne_zero_of_notMem_range_of_submatrix_ne_zero`,
  `PaperLib.Matrix.det_ne_zero_of_eq_add_mul_notMem_range`,
  `PaperLib.Matrix.linearIndependent_col_twisted_of_notMem_range`,
  `PaperLib.Matrix.col_zero_notMem_span_twisted_of_notMem_range`
* `PaperLib.Matrix.systematicParityCheck`,
  `PaperLib.Matrix.det_submatrix_systematicParityCheck_ne_zero`,
  `PaperLib.Matrix.isTotallyNonsingular_of_forall_det_submatrix_systematicParityCheck_ne_zero`,
  `PaperLib.Matrix.isTotallyNonsingular_iff_forall_det_submatrix_systematicParityCheck_ne_zero`,
  `PaperLib.Matrix.linearIndepOn_col_systematicParityCheck`,
  `PaperLib.Matrix.isTotallyNonsingular_iff_forall_linearIndepOn_col_systematicParityCheck`,
  `PaperLib.Matrix.isMDS_checkedBy_systematicParityCheck`,
  `PaperLib.Matrix.isMDS_checkedBy_systematicParityCheck_iff`,
  `PaperLib.Matrix.injective_restrict_compl_checkedBy_systematicParityCheck`
* `PaperLib.Matrix.twistedSystematicParityCheck`,
  `PaperLib.Matrix.det_submatrix_twistedSystematicParityCheck_ne_zero`,
  `PaperLib.Matrix.linearIndepOn_col_twistedSystematicParityCheck`,
  `PaperLib.Matrix.isMDS_checkedBy_twistedSystematicParityCheck`
* `PaperLib.Matrix.isTotallyNonsingular_cauchySubMatrix`,
  `PaperLib.Matrix.exists_cauchyMatrix_isTotallyNonsingular_of_le_enatCard`,
  `PaperLib.Matrix.exists_cauchyMatrix_isTotallyNonsingular_of_le_natCard`,
  `PaperLib.Matrix.extendedCauchyMatrix`, `PaperLib.Matrix.det_extendedCauchyMatrix`,
  `PaperLib.Matrix.isTotallyNonsingular_extendedCauchyMatrix`,
  `PaperLib.Matrix.explicitSuperregularMatrix`,
  `PaperLib.Matrix.exists_explicitSuperregularMatrix_of_le_enatCard`,
  `PaperLib.Matrix.exists_explicitSuperregularMatrix_of_le_natCard`,
  `PaperLib.Matrix.exists_isTotallyNonsingular_of_le_enatCard`,
  `PaperLib.Matrix.exists_isTotallyNonsingular_of_le_natCard`,
  `PaperLib.Matrix.exists_systematicParityCheck_isMDS_of_le_enatCard`,
  `PaperLib.Matrix.exists_systematicParityCheck_isMDS_of_le_natCard`
* `PaperLib.Matrix.zmodThreeExtendedCauchy2`,
  `PaperLib.Matrix.isTotallyNonsingular_zmodThreeExtendedCauchy2`,
  `PaperLib.Matrix.isMDS_checkedBy_systematicParityCheck_zmodThreeExtendedCauchy2`,
  `PaperLib.Matrix.not_exists_disjoint_injective_fin_two_zmod_three`,
  `PaperLib.Matrix.entry_ne_zero_and_not_isTotallyNonsingular_ones_fin_two_zmod_three`,
  `PaperLib.Matrix.exists_sharpness_single_entry_perturbation_gf4`

## References

* Myna Vajha, Vinayak Ramkumar, M. Nikhil Krishnan, P. Vijay Kumar, *Explicit Rate-Optimal
  Streaming Codes with Smaller Field Size*, arXiv:2105.04432 (2021) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

/-! ### 1. Totally nonsingular (superregular) matrices -/

section TotallyNonsingularRing

variable {R S ι κ ι' κ' : Type*} [CommRing R] [CommRing S]

/-- A matrix `M : Matrix ι κ R` over a commutative ring `R` is **totally nonsingular**
(superregular) if every square embedded submatrix of `M` has unit determinant. -/
def IsTotallyNonsingular (M : Matrix ι κ R) : Prop :=
  ∀ (m : ℕ) (f : Fin m ↪ ι) (g : Fin m ↪ κ), IsUnit ((M.submatrix f g).det)

/-- Definitional unfolding of `PaperLib.Matrix.IsTotallyNonsingular`. -/
theorem isTotallyNonsingular_def (M : Matrix ι κ R) :
    IsTotallyNonsingular M ↔
      ∀ (m : ℕ) (f : Fin m ↪ ι) (g : Fin m ↪ κ), IsUnit ((M.submatrix f g).det) := by rfl

/-- Every `m × m` embedded submatrix of a totally nonsingular matrix has unit determinant. -/
theorem IsTotallyNonsingular.isUnit_det_submatrix {M : Matrix ι κ R} (hM : IsTotallyNonsingular M)
    {m : ℕ} (f : Fin m ↪ ι) (g : Fin m ↪ κ) : IsUnit ((M.submatrix f g).det) := hM m f g

/-- Every entry of a totally nonsingular matrix over a commutative ring is a unit. -/
theorem IsTotallyNonsingular.isUnit_entry {M : Matrix ι κ R} (hM : IsTotallyNonsingular M)
    (i : ι) (j : κ) : IsUnit (M i j) := by
  have h := hM 1 ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
    ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩
  rwa [Matrix.det_fin_one] at h

/-- Transposition preserves total nonsingularity. -/
theorem IsTotallyNonsingular.transpose {M : Matrix ι κ R} (hM : IsTotallyNonsingular M) :
    IsTotallyNonsingular Mᵀ := fun m f g ↦ by
  rw [← Matrix.transpose_submatrix, Matrix.det_transpose]; exact hM m g f

@[simp]
theorem isTotallyNonsingular_transpose_iff (M : Matrix ι κ R) :
    IsTotallyNonsingular Mᵀ ↔ IsTotallyNonsingular M := ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

/-- Any embedded submatrix of a totally nonsingular matrix is totally nonsingular. -/
theorem IsTotallyNonsingular.submatrix {M : Matrix ι κ R} (hM : IsTotallyNonsingular M)
    (f' : ι' ↪ ι) (g' : κ' ↪ κ) : IsTotallyNonsingular (M.submatrix f' g') := fun m f g ↦ by
  rw [Matrix.submatrix_submatrix]; exact hM m (f.trans f') (g.trans g')

/-- Any injectively reindexed submatrix of a totally nonsingular matrix is totally nonsingular. -/
theorem IsTotallyNonsingular.submatrix_of_injective {M : Matrix ι κ R} (hM : IsTotallyNonsingular M)
    {f' : ι' → ι} {g' : κ' → κ} (hf' : Function.Injective f') (hg' : Function.Injective g') :
    IsTotallyNonsingular (M.submatrix f' g') := hM.submatrix ⟨f', hf'⟩ ⟨g', hg'⟩

@[simp]
theorem isTotallyNonsingular_submatrix_equiv_iff (M : Matrix ι κ R) (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) :
    IsTotallyNonsingular (M.submatrix e₁ e₂) ↔ IsTotallyNonsingular M :=
  ⟨fun h ↦ by simpa using h.submatrix e₁.symm.toEmbedding e₂.symm.toEmbedding,
    fun h ↦ h.submatrix e₁.toEmbedding e₂.toEmbedding⟩

/-- Reindexing rows and columns along equivalences preserves total nonsingularity. -/
theorem IsTotallyNonsingular.reindex {M : Matrix ι κ R} (hM : IsTotallyNonsingular M)
    (e₁ : ι ≃ ι') (e₂ : κ ≃ κ') : IsTotallyNonsingular (M.reindex e₁ e₂) := by
  rw [Matrix.reindex_apply]; exact hM.submatrix e₁.symm.toEmbedding e₂.symm.toEmbedding

/-- Equivalence version of `PaperLib.Matrix.IsTotallyNonsingular.reindex`. -/
theorem isTotallyNonsingular_reindex_iff (M : Matrix ι κ R) (e₁ : ι ≃ ι') (e₂ : κ ≃ κ') :
    IsTotallyNonsingular (M.reindex e₁ e₂) ↔ IsTotallyNonsingular M := by simp

/-- Entrywise scaling of rows and columns by units preserves total nonsingularity. -/
theorem IsTotallyNonsingular.scale_row_col {M : Matrix ι κ R} (hM : IsTotallyNonsingular M)
    {u : ι → R} {v : κ → R} (hu : ∀ i, IsUnit (u i)) (hv : ∀ j, IsUnit (v j)) :
    IsTotallyNonsingular (Matrix.of fun i j ↦ u i * M i j * v j) := fun m f g ↦ by
  have hsub : (Matrix.of fun i j ↦ u i * M i j * v j).submatrix f g =
      Matrix.of fun a b ↦ u (f a) *
        ((Matrix.of fun a b ↦ v (g b) * (M.submatrix f g) a b) a b) := by
    ext a b; simp [mul_assoc, mul_comm (M (f a) (g b))]
  rw [hsub, Matrix.det_mul_column, Matrix.det_mul_row]
  exact (IsUnit.prod_univ_iff.mpr fun a ↦ hu (f a)).mul
    ((IsUnit.prod_univ_iff.mpr fun b ↦ hv (g b)).mul (hM m f g))

/-- Applying a ring homomorphism entrywise via `Matrix.map` preserves total nonsingularity. -/
theorem IsTotallyNonsingular.map {M : Matrix ι κ R} (hM : IsTotallyNonsingular M) (φ : R →+* S) :
    IsTotallyNonsingular (M.map φ) := fun m f g ↦ by
  have hmap : (M.map φ).submatrix f g = φ.mapMatrix (M.submatrix f g) := rfl
  rw [hmap, ← RingHom.map_det]; exact (hM m f g).map φ

end TotallyNonsingularRing

section TotallyNonsingularField

variable {F L ι κ : Type*} [Field F] [Field L]

/-- Over a field, `M` is totally nonsingular iff every square embedded submatrix has `det ≠ 0`. -/
theorem isTotallyNonsingular_iff {M : Matrix ι κ F} :
    IsTotallyNonsingular M ↔
      ∀ (m : ℕ) (f : Fin m ↪ ι) (g : Fin m ↪ κ), (M.submatrix f g).det ≠ 0 := by
  simp [isTotallyNonsingular_def]

/-- Every `m × m` embedded submatrix of a totally nonsingular matrix over a field has `det ≠ 0`. -/
theorem IsTotallyNonsingular.det_submatrix_ne_zero {M : Matrix ι κ F} (hM : IsTotallyNonsingular M)
    {m : ℕ} (f : Fin m ↪ ι) (g : Fin m ↪ κ) : (M.submatrix f g).det ≠ 0 :=
  (hM.isUnit_det_submatrix f g).ne_zero

/-- Every entry of a totally nonsingular matrix over a field is nonzero. -/
theorem IsTotallyNonsingular.entry_ne_zero {M : Matrix ι κ F} (hM : IsTotallyNonsingular M)
    (i : ι) (j : κ) : M i j ≠ 0 := (hM.isUnit_entry i j).ne_zero

/-- Applying an injective ring homomorphism between fields preserves total nonsingularity. -/
theorem IsTotallyNonsingular.map_of_injective {M : Matrix ι κ F} (hM : IsTotallyNonsingular M)
    {φ : F →+* L} (hφ : Function.Injective φ) : IsTotallyNonsingular (M.map φ) := by
  rw [isTotallyNonsingular_iff]; intro m f g
  have hmap : (M.map φ).submatrix f g = φ.mapMatrix (M.submatrix f g) := rfl
  rw [hmap, ← RingHom.map_det]
  exact fun h ↦ hM.det_submatrix_ne_zero f g (hφ (by rwa [map_zero]))

@[simp]
theorem isTotallyNonsingular_map_iff {M : Matrix ι κ F} (φ : F →+* L) :
    IsTotallyNonsingular (M.map φ) ↔ IsTotallyNonsingular M := by
  simp only [isTotallyNonsingular_iff]; refine forall_congr' fun m ↦ forall₂_congr fun f g ↦ ?_
  have hmap : (M.map φ).submatrix f g = φ.mapMatrix (M.submatrix f g) := rfl
  rw [hmap, ← RingHom.map_det, map_ne_zero]

/-- Any square minor indexed by a finite type `α` along `f : α ↪ ι`, `g : α ↪ κ` is nonzero. -/
theorem IsTotallyNonsingular.det_submatrix_fintype_ne_zero {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix ι κ F} (hM : IsTotallyNonsingular M) (f : α ↪ ι) (g : α ↪ κ) :
    (M.submatrix f g).det ≠ 0 := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  rw [← Matrix.det_submatrix_equiv_self e]
  exact hM.det_submatrix_ne_zero (e.toEmbedding.trans f) (e.toEmbedding.trans g)

/-- Nonvanishing minor along `e : α ≃ β` and embeddings `f : α ↪ ι`, `g : β ↪ κ`. -/
theorem IsTotallyNonsingular.det_submatrix_equiv_ne_zero {α β : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix ι κ F} (hM : IsTotallyNonsingular M) (e : α ≃ β) (f : α ↪ ι) (g : β ↪ κ) :
    (M.submatrix f (e.toEmbedding.trans g)).det ≠ 0 :=
  hM.det_submatrix_fintype_ne_zero f (e.toEmbedding.trans g)

/-- `Finset` minor nonvanishing along `e : I ≃ J` for `I : Finset ι` and `J : Finset κ`. -/
theorem IsTotallyNonsingular.det_submatrix_finset_equiv_ne_zero [DecidableEq ι]
    {M : Matrix ι κ F} (hM : IsTotallyNonsingular M) {I : Finset ι} {J : Finset κ} (e : I ≃ J) :
    (M.submatrix Subtype.val (Subtype.val ∘ e)).det ≠ 0 :=
  hM.det_submatrix_fintype_ne_zero (Function.Embedding.subtype _)
    (e.toEmbedding.trans (Function.Embedding.subtype _))

/-- Ordered `Finset` minor nonvanishing via `Finset.orderEmbOfFin` for `I.card = m = J.card`. -/
theorem IsTotallyNonsingular.det_submatrix_orderEmbOfFin_ne_zero [LinearOrder ι] [LinearOrder κ]
    {M : Matrix ι κ F} (hM : IsTotallyNonsingular M) {m : ℕ}
    {I : Finset ι} {J : Finset κ} (hI : I.card = m) (hJ : J.card = m) :
    (M.submatrix (I.orderEmbOfFin hI).toEmbedding (J.orderEmbOfFin hJ).toEmbedding).det ≠ 0 :=
  hM.det_submatrix_ne_zero (I.orderEmbOfFin hI).toEmbedding (J.orderEmbOfFin hJ).toEmbedding

end TotallyNonsingularField

/-! ### 2. Single-entry field-extension determinant nonvanishing -/

section SingleEntryExtension

private lemma exists_det_eq_of_entries_mem_range {K L α : Type*} [Field K] [Field L]
    [Fintype α] [DecidableEq α] (φ : K →+* L) (A : Matrix α α L)
    (hA : ∀ i j, A i j ∈ Set.range φ) : ∃ c : K, φ c = A.det := by
  let B : Matrix α α K := Matrix.of fun i j ↦ Classical.choose (hA i j)
  have hB : φ.mapMatrix B = A := by ext i j; exact Classical.choose_spec (hA i j)
  exact ⟨B.det, by rw [RingHom.map_det, hB]⟩

private noncomputable def succAboveSubtypeEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (ef : Fin (r + 1) ≃ ι) (x₀ : ι) : Fin r ≃ {x : ι // x ≠ x₀} := by
  let fn : Fin r → {x : ι // x ≠ x₀} := fun p ↦
    ⟨ef ((ef.symm x₀).succAbove p), fun h ↦
      Fin.succAbove_ne _ p (ef.injective (h.trans (ef.apply_symm_apply x₀).symm))⟩
  refine Equiv.ofBijective fn ((Fintype.bijective_iff_injective_and_card fn).mpr ⟨?_, ?_⟩)
  · exact fun p q hpq ↦ Fin.succAbove_right_injective (ef.injective (congrArg Subtype.val hpq))
  · have hcard : Fintype.card ι = r + 1 := by simpa using (Fintype.card_congr ef).symm
    have hcompl := Fintype.card_subtype_compl (fun x : ι ↦ x = x₀)
    have hsing : Fintype.card {x : ι // x = x₀} = 1 := Fintype.card_unique
    change Fintype.card (Fin r) = Fintype.card {x : ι // ¬ x = x₀}
    rw [Fintype.card_fin, hcompl, hsing, hcard]; omega

/-- **Single-entry field-extension determinant nonvanishing**: if `M i₀ j₀` is outside
`Set.range (algebraMap K L)`, all other entries lie in `Set.range (algebraMap K L)`, and the
`(i₀, j₀)`-cofactor determinant is nonzero, then `M.det ≠ 0`. -/
theorem det_ne_zero_of_notMem_range_of_cofactor_ne_zero {K L : Type*} [Field K] [Field L]
    [Algebra K L] {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) L) (i₀ j₀ : Fin (r + 1))
    (hα : M i₀ j₀ ∉ Set.range (algebraMap K L))
    (hrest : ∀ i j, (i, j) ≠ (i₀, j₀) → M i j ∈ Set.range (algebraMap K L))
    (hminor : (M.submatrix i₀.succAbove j₀.succAbove).det ≠ 0) : M.det ≠ 0 := by
  let φ : K →+* L := algebraMap K L
  have hcof : ∀ j : Fin (r + 1), ∃ c : K, φ c = (M.submatrix i₀.succAbove j.succAbove).det :=
    fun j ↦ exists_det_eq_of_entries_mem_range φ _ fun p q ↦
      hrest (i₀.succAbove p) (j.succAbove q) fun h ↦ Fin.succAbove_ne i₀ p (congrArg Prod.fst h)
  choose c hc using hcof
  have hcj₀ : c j₀ ≠ 0 := fun h0 ↦ hminor (by rw [← hc j₀, h0, map_zero])
  have hrow : ∀ j : Fin (r + 1), j ≠ j₀ → ∃ b : K, φ b = M i₀ j := fun j hj ↦
    hrest i₀ j fun h ↦ hj (congrArg Prod.snd h)
  let b : Fin (r + 1) → K := fun j ↦ if hj : j = j₀ then 0 else Classical.choose (hrow j hj)
  have hb : ∀ j ≠ j₀, φ (b j) = M i₀ j := fun j hj ↦ by
    simp only [b, hj, ↓reduceDIte]; exact Classical.choose_spec (hrow j hj)
  intro hdet; rw [Matrix.det_succ_row M i₀, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hdet
  let s : K := ∑ j ∈ Finset.univ.erase j₀, (-1 : K) ^ ((i₀ : ℕ) + (j : ℕ)) * b j * c j
  have hsum : (∑ j ∈ Finset.univ.erase j₀,
      (-1 : L) ^ ((i₀ : ℕ) + (j : ℕ)) * M i₀ j * (M.submatrix i₀.succAbove j.succAbove).det) =
      φ s := by
    simp only [s, map_sum, map_mul, map_pow, map_neg, map_one]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hb j (Finset.ne_of_mem_erase hj), hc j]
  let u : K := (-1 : K) ^ ((i₀ : ℕ) + (j₀ : ℕ)) * c j₀
  have hφu_ne : φ u ≠ 0 := (map_ne_zero φ).mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) hcj₀)
  have hlin : φ u * M i₀ j₀ + φ s = 0 := by
    have hterm : (-1 : L) ^ ((i₀ : ℕ) + (j₀ : ℕ)) * M i₀ j₀ *
        (M.submatrix i₀.succAbove j₀.succAbove).det = φ u * M i₀ j₀ := by
      simp only [u, map_mul, map_pow, map_neg, map_one, hc j₀]; ring
    rwa [hterm, hsum] at hdet
  refine hα ⟨-u⁻¹ * s, ?_⟩; rw [map_mul, map_neg, map_inv₀]
  calc -(φ u)⁻¹ * φ s = (φ u)⁻¹ * (-φ s) := by ring
    _ = (φ u)⁻¹ * (φ u * M i₀ j₀) := by rw [eq_neg_of_add_eq_zero_left hlin]
    _ = M i₀ j₀ := inv_mul_cancel_left₀ hφu_ne (M i₀ j₀)

/-- Finite-type wrapper for
`PaperLib.Matrix.det_ne_zero_of_notMem_range_of_cofactor_ne_zero` along an equivalence
`e : {i : ι // i ≠ i₀} ≃ {j : ι // j ≠ j₀}`. -/
theorem det_ne_zero_of_notMem_range_of_submatrix_ne_zero {K L ι : Type*} [Field K] [Field L]
    [Algebra K L] [Fintype ι] [DecidableEq ι] (M : Matrix ι ι L) (i₀ j₀ : ι)
    (e : {i : ι // i ≠ i₀} ≃ {j : ι // j ≠ j₀}) (hα : M i₀ j₀ ∉ Set.range (algebraMap K L))
    (hrest : ∀ i j, (i, j) ≠ (i₀, j₀) → M i j ∈ Set.range (algebraMap K L))
    (hminor : (M.submatrix Subtype.val (Subtype.val ∘ e)).det ≠ 0) : M.det ≠ 0 := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨i₀⟩).ne'
  let ef : Fin (r + 1) ≃ ι := (Fintype.equivFinOfCardEq hr).symm
  rw [← Matrix.det_submatrix_equiv_self ef]
  refine det_ne_zero_of_notMem_range_of_cofactor_ne_zero (K := K) (L := L)
    (M.submatrix ef ef) (ef.symm i₀) (ef.symm j₀) (by simpa [Matrix.submatrix_apply] using hα)
    (fun i j hij ↦ hrest (ef i) (ef j) fun h ↦ hij <| Prod.ext
      (ef.injective (by simpa using congrArg Prod.fst h))
      (ef.injective (by simpa using congrArg Prod.snd h))) ?_
  let erow := succAboveSubtypeEquiv ef i₀; let ecol := succAboveSubtypeEquiv ef j₀
  let N' := (M.submatrix Subtype.val (Subtype.val ∘ e)).submatrix erow erow
  have hN' : N'.det ≠ 0 := by rwa [Matrix.det_submatrix_equiv_self erow]
  let π : Equiv.Perm (Fin r) := ecol.trans (e.symm.trans erow.symm)
  have hmat : ((M.submatrix ef ef).submatrix (ef.symm i₀).succAbove (ef.symm j₀).succAbove) =
      N'.submatrix id π := by
    ext p q
    have hrow_eq : (erow p).val = ef ((ef.symm i₀).succAbove p) := rfl
    have hcol_eq : (ecol q).val = ef ((ef.symm j₀).succAbove q) := rfl
    simp [N', π, hrow_eq, hcol_eq]
  rw [hmat, Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs, hN']

/-- **Affine single-entry field-extension determinant nonvanishing**: if
`α ∉ range (algebraMap K L)`, `v ≠ 0`, `M i₀ j₀ = algebraMap K L u + α * algebraMap K L v`, every
other entry lies in `range (algebraMap K L)`, and the `(i₀, j₀)`-cofactor determinant is nonzero,
then `M.det ≠ 0`. -/
theorem det_ne_zero_of_eq_add_mul_notMem_range {K L : Type*} [Field K] [Field L]
    [Algebra K L] {r : ℕ} {M : Matrix (Fin (r + 1)) (Fin (r + 1)) L} {i₀ j₀ : Fin (r + 1)}
    {u v : K} {α : L} (hα : α ∉ Set.range (algebraMap K L)) (hv : v ≠ 0)
    (hM : M i₀ j₀ = algebraMap K L u + α * algebraMap K L v)
    (hrest : ∀ i j, (i, j) ≠ (i₀, j₀) → M i j ∈ Set.range (algebraMap K L))
    (hminor : (M.submatrix i₀.succAbove j₀.succAbove).det ≠ 0) : M.det ≠ 0 := by
  refine det_ne_zero_of_notMem_range_of_cofactor_ne_zero M i₀ j₀ (fun ⟨w, hw⟩ ↦ hα ?_) hrest hminor
  have hφv : algebraMap K L v ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hv
  refine ⟨(w - u) * v⁻¹, ?_⟩
  rw [map_mul, map_sub, map_inv₀, hw, hM]
  calc (algebraMap K L u + α * algebraMap K L v - algebraMap K L u) * (algebraMap K L v)⁻¹
      = α * algebraMap K L v * (algebraMap K L v)⁻¹ := by ring
    _ = α := mul_inv_cancel_right₀ hφv α

/-- **Twisted column independence over a proper field extension**: if `α ∉ range (algebraMap K L)`,
`M 0 0 = α`, `M 0 s ∈ range (algebraMap K L)` for `s ≠ 0`, `M i.succ s = algebraMap K L (wBar s i)`,
and the `r` tail vectors `p ↦ wBar p.succ` are linearly independent over `K`, then the columns of
`M` are linearly independent over `L`. -/
theorem linearIndependent_col_twisted_of_notMem_range {K L : Type*} [Field K] [Field L]
    [Algebra K L] {r : ℕ} {α : L} {wBar : Fin (r + 1) → Fin r → K}
    {M : Matrix (Fin (r + 1)) (Fin (r + 1)) L}
    (hα : α ∉ Set.range (algebraMap K L)) (hM00 : M 0 0 = α)
    (hM0 : ∀ s ≠ 0, M 0 s ∈ Set.range (algebraMap K L))
    (hMsucc : ∀ (i : Fin r) (s : Fin (r + 1)), M i.succ s = algebraMap K L (wBar s i))
    (hw : LinearIndependent K (fun p : Fin r ↦ wBar p.succ)) :
    LinearIndependent L M.col := by
  refine Matrix.linearIndependent_cols_of_det_ne_zero
    (det_ne_zero_of_notMem_range_of_cofactor_ne_zero (K := K) (L := L) M 0 0
      (hM00 ▸ hα) (fun i s his ↦ ?_) ?_)
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨p, rfl⟩
    · exact hM0 s fun hs ↦ his (Prod.ext rfl hs)
    · rw [hMsucc p s]; exact ⟨wBar s p, rfl⟩
  · let W : Matrix (Fin r) (Fin r) K := Matrix.of fun p q ↦ wBar q.succ p
    have hW : W.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_col_iff_isUnit.mp hw)).ne_zero
    have hsub : M.submatrix (0 : Fin (r + 1)).succAbove (0 : Fin (r + 1)).succAbove =
        (algebraMap K L).mapMatrix W := by ext p q; simp [W, hMsucc]
    rw [hsub, ← RingHom.map_det]; exact (map_ne_zero (algebraMap K L)).mpr hW

/-- Under the hypotheses of `PaperLib.Matrix.linearIndependent_col_twisted_of_notMem_range`, the
twisted zeroth column `M.col 0` does not lie in the `L`-span of the remaining columns
`M.col p.succ`. -/
theorem col_zero_notMem_span_twisted_of_notMem_range {K L : Type*} [Field K] [Field L]
    [Algebra K L] {r : ℕ} {α : L} {wBar : Fin (r + 1) → Fin r → K}
    {M : Matrix (Fin (r + 1)) (Fin (r + 1)) L}
    (hα : α ∉ Set.range (algebraMap K L)) (hM00 : M 0 0 = α)
    (hM0 : ∀ s ≠ 0, M 0 s ∈ Set.range (algebraMap K L))
    (hMsucc : ∀ (i : Fin r) (s : Fin (r + 1)), M i.succ s = algebraMap K L (wBar s i))
    (hw : LinearIndependent K (fun p : Fin r ↦ wBar p.succ)) :
    M.col 0 ∉ Submodule.span L (Set.range fun p : Fin r ↦ M.col p.succ) := by
  have hli := linearIndependent_col_twisted_of_notMem_range hα hM00 hM0 hMsucc hw
  have himg : Set.range (fun p : Fin r ↦ M.col p.succ) = M.col '' {q : Fin (r + 1) | q ≠ 0} := by
    ext v; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.succ, Fin.succ_ne_zero p, hp⟩,
      fun ⟨q, hq, hv⟩ ↦ let ⟨p, hp⟩ := Fin.eq_succ_of_ne_zero hq; ⟨p, hp ▸ hv⟩⟩
  rw [himg]; exact hli.notMem_span_image (by simp)

end SingleEntryExtension

/-! ### 3. Systematic `[I_a | C]` parity-check matrices and the `(0, last) = α` twisted variant -/

section SystematicBasic

variable {R : Type*} [Zero R] [One R] {a m : ℕ}

/-- The `a × (a + m)` systematic parity-check matrix `[I_a | C]`. -/
def systematicParityCheck (C : Matrix (Fin a) (Fin m) R) : Matrix (Fin a) (Fin (a + m)) R :=
  Matrix.of fun i j ↦
    if h : j.val < a then (1 : Matrix (Fin a) (Fin a) R) i ⟨j.val, h⟩ else C i ⟨j.val - a, by omega⟩

/-- Definitional unfolding of `PaperLib.Matrix.systematicParityCheck`. -/
theorem systematicParityCheck_def (C : Matrix (Fin a) (Fin m) R) :
    systematicParityCheck C = Matrix.of fun i j ↦
      if h : j.val < a then (1 : Matrix (Fin a) (Fin a) R) i ⟨j.val, h⟩
      else C i ⟨j.val - a, by omega⟩ := by rfl

@[simp, grind =]
theorem systematicParityCheck_apply_lt (C : Matrix (Fin a) (Fin m) R) (i : Fin a)
    {j : Fin (a + m)} (h : j.val < a) :
    systematicParityCheck C i j = if i.val = j.val then 1 else 0 := by
  simp [systematicParityCheck, h, Matrix.one_apply, Fin.ext_iff]

@[simp, grind =]
theorem systematicParityCheck_apply_ge (C : Matrix (Fin a) (Fin m) R) (i : Fin a)
    {j : Fin (a + m)} (h : a ≤ j.val) :
    systematicParityCheck C i j = C i ⟨j.val - a, by omega⟩ := by
  simp [systematicParityCheck, show ¬ j.val < a by omega]

end SystematicBasic

@[simp]
theorem map_systematicParityCheck {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {a m : ℕ} (C : Matrix (Fin a) (Fin m) R) :
    (systematicParityCheck C).map φ = systematicParityCheck (C.map φ) := by
  ext i j; by_cases h : j.val < a
  · simp [h, apply_ite φ]
  · simp [show a ≤ j.val by omega]

section TwistedBasic

variable {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L] {a m : ℕ}

/-- The `a × (a + m)` parity-check matrix obtained from `systematicParityCheck C` by scalar
extension to `L` and replacing entry `(0, a + m - 1)` with `α : L`. -/
def twistedSystematicParityCheck (C : Matrix (Fin a) (Fin m) K) (α : L) :
    Matrix (Fin a) (Fin (a + m)) L :=
  Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val + 1 = a + m then α else algebraMap K L (systematicParityCheck C i j)

/-- Definitional unfolding of `PaperLib.Matrix.twistedSystematicParityCheck`. -/
theorem twistedSystematicParityCheck_def (C : Matrix (Fin a) (Fin m) K) (α : L) :
    twistedSystematicParityCheck C α = Matrix.of fun i j ↦
      if i.val = 0 ∧ j.val + 1 = a + m then α
      else algebraMap K L (systematicParityCheck C i j) := by rfl

/-- General entry formula for `PaperLib.Matrix.twistedSystematicParityCheck`. -/
theorem twistedSystematicParityCheck_apply (C : Matrix (Fin a) (Fin m) K) (α : L)
    (i : Fin a) (j : Fin (a + m)) :
    twistedSystematicParityCheck C α i j =
      if i.val = 0 ∧ j.val + 1 = a + m then α
      else algebraMap K L (systematicParityCheck C i j) := by rfl

@[simp, grind =]
theorem twistedSystematicParityCheck_apply_twisted (C : Matrix (Fin a) (Fin m) K) (α : L)
    {i : Fin a} {j : Fin (a + m)} (hi : i.val = 0) (hj : j.val + 1 = a + m) :
    twistedSystematicParityCheck C α i j = α := by simp [twistedSystematicParityCheck, hi, hj]

@[simp, grind =]
theorem twistedSystematicParityCheck_apply_of_row_ne_zero (C : Matrix (Fin a) (Fin m) K) (α : L)
    {i : Fin a} (hi : i.val ≠ 0) (j : Fin (a + m)) :
    twistedSystematicParityCheck C α i j = algebraMap K L (systematicParityCheck C i j) := by
  simp [twistedSystematicParityCheck, hi]

@[simp, grind =]
theorem twistedSystematicParityCheck_apply_of_col_lt (C : Matrix (Fin a) (Fin m) K) (α : L)
    (i : Fin a) {j : Fin (a + m)} (hj : j.val + 1 < a + m) :
    twistedSystematicParityCheck C α i j = algebraMap K L (systematicParityCheck C i j) := by
  simp [twistedSystematicParityCheck, show j.val + 1 ≠ a + m by omega]

end TwistedBasic

section SystematicHelpers

private lemma val_succAbove_eq {n : ℕ} (r₀ : Fin (n + 1)) (p : Fin n) :
    (r₀.succAbove p).val = if p.val < r₀.val then p.val else p.val + 1 := by
  by_cases h : p.castSucc < r₀
  · have hval : p.val < r₀.val := h; simp [Fin.succAbove_of_castSucc_lt r₀ p h, hval]
  · have hval : ¬ p.val < r₀.val :=
      h; simp [Fin.succAbove_of_le_castSucc r₀ p (le_of_not_gt h), hval]

private def systematicColLift {a m : ℕ} (r₀ : Fin (a + 1)) : Fin (a + m) ↪ Fin (a + 1 + m) :=
  ⟨fun j ↦ ⟨if j.val < r₀.val then j.val else j.val + 1, by have := j.isLt; split_ifs <;> omega⟩,
    fun j₁ j₂ h ↦ Fin.ext <| by
      have hv := congrArg (Fin.val (n := a + 1 + m)) h; dsimp only at hv
      split_ifs at hv <;> omega⟩

private lemma val_systematicColLift_ne {a m : ℕ} (r₀ : Fin (a + 1)) (j : Fin (a + m)) :
    (systematicColLift r₀ j).val ≠ r₀.val := by
  change (if j.val < r₀.val then j.val else j.val + 1) ≠ r₀.val; split_ifs <;> omega

private lemma systematicParityCheck_submatrix_succAbove {R : Type*} [Zero R] [One R] {a m : ℕ}
    (C : Matrix (Fin (a + 1)) (Fin m) R) (r₀ : Fin (a + 1)) :
    (systematicParityCheck C).submatrix r₀.succAbove (systematicColLift r₀) =
      systematicParityCheck (C.submatrix r₀.succAbove id) := by
  ext p j
  have hj : (systematicColLift r₀ j).val = if j.val < r₀.val then j.val else j.val + 1 := rfl
  by_cases hlt : j.val < a
  · have hlt' : (systematicColLift r₀ j).val < a + 1 := by rw [hj]; split_ifs <;> omega
    rw [Matrix.submatrix_apply, systematicParityCheck_apply_lt C _ hlt',
      systematicParityCheck_apply_lt _ p hlt]
    have heq : ((r₀.succAbove p).val = (systematicColLift r₀ j).val) ↔ p.val = j.val := by
      rw [val_succAbove_eq, hj]; split_ifs <;> omega
    simp only [heq]
  · have hge : a ≤ j.val := by omega
    have hge' : a + 1 ≤ (systematicColLift r₀ j).val := by
      have := r₀.isLt; rw [hj]; split_ifs <;> omega
    rw [Matrix.submatrix_apply, systematicParityCheck_apply_ge C _ hge',
      systematicParityCheck_apply_ge _ p hge, Matrix.submatrix_apply, id_eq]
    congr 1; apply Fin.ext
    change (systematicColLift r₀ j).val - (a + 1) = j.val - a
    have := r₀.isLt; rw [hj]; split_ifs <;> omega

private def systematicColDrop {a m k : ℕ} (r₀ : Fin (a + 1)) (f : Fin k ↪ Fin (a + 1 + m))
    (hne : ∀ q : Fin k, (f q).val ≠ r₀.val) : Fin k ↪ Fin (a + m) :=
  ⟨fun q ↦ ⟨if (f q).val < r₀.val then (f q).val else (f q).val - 1, by
      have := (f q).isLt; have := r₀.isLt; have := hne q; split_ifs <;> omega⟩,
    fun q₁ q₂ h ↦ f.injective <| Fin.ext <| by
      have hv := congrArg (Fin.val (n := a + m)) h; dsimp only at hv
      have := hne q₁; have := hne q₂; split_ifs at hv <;> omega⟩

private lemma systematicColLift_drop {a m k : ℕ} (r₀ : Fin (a + 1))
    (f : Fin k ↪ Fin (a + 1 + m)) (hne : ∀ q : Fin k, (f q).val ≠ r₀.val) (q : Fin k) :
    systematicColLift r₀ (systematicColDrop r₀ f hne q) = f q := by
  apply Fin.ext
  have hd : (systematicColDrop r₀ f hne q).val =
    if (f q).val < r₀.val then (f q).val else (f q).val - 1 := rfl
  have hl : ∀ j : Fin (a + m), (systematicColLift r₀ j).val =
    if j.val < r₀.val then j.val else j.val + 1 := fun _ ↦ rfl
  have := hne q; rw [hl, hd]; split_ifs <;> omega

private lemma linearIndepOn_col_of_forall_det_submatrix_ne_zero {F : Type*} [Field F] {a m : ℕ}
    {H : Matrix (Fin a) (Fin (a + m)) F}
    (hdet : ∀ f : Fin a ↪ Fin (a + m), (H.submatrix id f).det ≠ 0)
    {s : Set (Fin (a + m))} (hs : s.ncard ≤ a) : LinearIndepOn F H.col s := by
  classical
  have hu_le : s.toFinset.card ≤ a := by rwa [← Set.ncard_eq_toFinset_card']
  obtain ⟨t, htu, ht_card⟩ := Finset.exists_superset_card_eq hu_le (by simp)
  let f : Fin a ↪ Fin (a + m) := (t.orderEmbOfFin ht_card).toEmbedding
  refine ((linearIndepOn_range_iff f.injective H.col).mpr
    (Matrix.linearIndependent_cols_of_det_ne_zero (hdet f))).mono fun x hx ↦ ?_
  change x ∈ Set.range (t.orderEmbOfFin ht_card)
  rw [Finset.range_orderEmbOfFin]; exact htu (Set.mem_toFinset.mpr hx)

private lemma linearIndependent_row_of_submatrix_castAdd_eq_one {F : Type*} [Field F] {a m : ℕ}
    {H : Matrix (Fin a) (Fin (a + m)) F} (hone : H.submatrix id (Fin.castAdd m) = 1) :
    LinearIndependent F H.row := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have hval := congrFun hg (Fin.castAdd m i)
  have heq : (∑ r : Fin a, g r * H r (Fin.castAdd m i)) = g i := by
    rw [Finset.sum_eq_single i]
    · have hi : H i (Fin.castAdd m i) = 1 := by
        simpa [Matrix.submatrix_apply] using congrFun (congrFun hone i) i
      rw [hi, mul_one]
    · intro r _ hri
      have hr : H r (Fin.castAdd m i) = 0 := by
        simpa [Matrix.submatrix_apply, hri] using congrFun (congrFun hone r) i
      rw [hr, mul_zero]
    · simp
  simpa [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, heq]
    using hval

private lemma isMDS_checkedBy_of_finrank_and_linearIndepOn_col {F : Type*} [Field F] [DecidableEq F]
    {a m : ℕ} (hm : 0 < m) {H : Matrix (Fin a) (Fin (a + m)) F}
    (hfin : Module.finrank F H.checkedBy = m)
    (hcol : ∀ s : Set (Fin (a + m)), s.ncard ≤ a → LinearIndepOn F H.col s) :
    TauCeti.IsMDS H.checkedBy := by
  have hne : H.checkedBy ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfin; omega
  rw [TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isParityCheckMatrix hne
    (Matrix.isParityCheckMatrix_checkedBy H)]
  intro t ht; rw [Fintype.card_fin, hfin] at ht; exact hcol t (by omega)

end SystematicHelpers

section SystematicField

variable {F : Type*} [Field F] {a m : ℕ}

/-- **Systematic parity-check minor nonvanishing**: if `C : Matrix (Fin a) (Fin m) F` is totally
nonsingular, every `a × a` column submatrix of `systematicParityCheck C` has `det ≠ 0`. -/
theorem det_submatrix_systematicParityCheck_ne_zero {C : Matrix (Fin a) (Fin m) F}
    (hC : IsTotallyNonsingular C) (f : Fin a ↪ Fin (a + m)) :
    ((systematicParityCheck C).submatrix id f).det ≠ 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    let A : Matrix (Fin (a + 1)) (Fin (a + 1)) F := (systematicParityCheck C).submatrix id f
    by_cases hex : ∃ k₀ : Fin (a + 1), (f k₀).val < a + 1
    · obtain ⟨k₀, hk₀⟩ := hex
      let r₀ : Fin (a + 1) := ⟨(f k₀).val, hk₀⟩
      have hcol_k₀ : ∀ i : Fin (a + 1), A i k₀ = if i = r₀ then 1 else 0 := fun i ↦ by
        simp [A, hk₀, r₀, Fin.ext_iff]
      have hdet_A : A.det =
          (-1 : F) ^ ((r₀ : ℕ) + (k₀ : ℕ)) * (A.submatrix r₀.succAbove k₀.succAbove).det := by
        rw [Matrix.det_succ_column A k₀, Finset.sum_eq_single r₀]
        · simp [hcol_k₀]
        · intro i _ hi; simp [hcol_k₀ i, hi]
        · simp
      change A.det ≠ 0; rw [hdet_A]; refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
      have hne_fk₀ : ∀ q : Fin a, (f (k₀.succAbove q)).val ≠ r₀.val := fun q hval ↦
        Fin.succAbove_ne k₀ q (f.injective (Fin.ext hval))
      let g := systematicColDrop r₀ (k₀.succAboveEmb.trans f) hne_fk₀
      let C' : Matrix (Fin a) (Fin m) F := C.submatrix r₀.succAbove id
      have hC' : IsTotallyNonsingular C' :=
        hC.submatrix ⟨r₀.succAbove, Fin.succAbove_right_injective⟩ (Function.Embedding.refl _)
      have hsub_eq : A.submatrix r₀.succAbove k₀.succAbove =
          (systematicParityCheck C').submatrix id g := by
        rw [← systematicParityCheck_submatrix_succAbove]; ext p q
        simp [A, g, systematicColLift_drop r₀ (k₀.succAboveEmb.trans f) hne_fk₀ q]
      rw [hsub_eq]; exact ih hC' g
    · push Not at hex
      let g : Fin (a + 1) ↪ Fin m :=
        ⟨fun k ↦ ⟨(f k).val - (a + 1), by have := (f k).isLt; have := hex k; omega⟩,
          fun k₁ k₂ hk ↦ f.injective (Fin.ext (by
            have hval : (f k₁).val - (a + 1) = (f k₂).val - (a + 1) := congrArg Fin.val hk
            have := hex k₁; have := hex k₂; omega))⟩
      have hA_eq : A = C.submatrix (Function.Embedding.refl _) g := by
        ext i k; exact systematicParityCheck_apply_ge C i (hex k)
      change A.det ≠ 0; rw [hA_eq]; exact hC.det_submatrix_ne_zero (Function.Embedding.refl _) g

/-- Every subset of at most `a` columns of `systematicParityCheck C` is linearly independent when
`C` is totally nonsingular. -/
theorem linearIndepOn_col_systematicParityCheck {C : Matrix (Fin a) (Fin m) F}
    (hC : IsTotallyNonsingular C) {s : Set (Fin (a + m))} (hs : s.ncard ≤ a) :
    LinearIndepOn F (systematicParityCheck C).col s :=
  linearIndepOn_col_of_forall_det_submatrix_ne_zero
    (det_submatrix_systematicParityCheck_ne_zero hC) hs

/-- The rows of `systematicParityCheck C` are linearly independent over `F`. -/
theorem linearIndependent_row_systematicParityCheck (C : Matrix (Fin a) (Fin m) F) :
    LinearIndependent F (systematicParityCheck C).row := by
  refine linearIndependent_row_of_submatrix_castAdd_eq_one ?_
  ext i j; simp [Matrix.one_apply, Fin.ext_iff]

@[simp]
theorem rank_systematicParityCheck (C : Matrix (Fin a) (Fin m) F) :
    (systematicParityCheck C).rank = a := by
  simpa using (linearIndependent_row_systematicParityCheck C).rank_matrix

/-- The linear code checked by `systematicParityCheck C` has dimension `m` over `F`. -/
theorem finrank_checkedBy_systematicParityCheck (C : Matrix (Fin a) (Fin m) F) :
    Module.finrank F (systematicParityCheck C).checkedBy = m := by simp [Matrix.finrank_checkedBy]

/-- When `0 < m` and `C` is totally nonsingular, `(systematicParityCheck C).checkedBy` is MDS. -/
theorem isMDS_checkedBy_systematicParityCheck [DecidableEq F] (hm : 0 < m)
    {C : Matrix (Fin a) (Fin m) F} (hC : IsTotallyNonsingular C) :
    TauCeti.IsMDS (systematicParityCheck C).checkedBy :=
  isMDS_checkedBy_of_finrank_and_linearIndepOn_col hm (finrank_checkedBy_systematicParityCheck C)
    fun _ hs ↦ linearIndepOn_col_systematicParityCheck hC hs

/-- **Converse systematic parity-check minor criterion**: if every `a × a` column submatrix of
`systematicParityCheck C` has nonzero determinant, then `C` is totally nonsingular. -/
theorem isTotallyNonsingular_of_forall_det_submatrix_systematicParityCheck_ne_zero
    {C : Matrix (Fin a) (Fin m) F}
    (hdet : ∀ f : Fin a ↪ Fin (a + m), ((systematicParityCheck C).submatrix id f).det ≠ 0) :
    IsTotallyNonsingular C := by
  induction a with
  | zero =>
    rw [isTotallyNonsingular_iff]; rintro (_ | k) ρ _
    · simp
    · exact Fin.elim0 (ρ 0)
  | succ a ih =>
    rw [isTotallyNonsingular_iff]; intro k ρ κ
    by_cases hex : ∃ r₀ : Fin (a + 1), r₀ ∉ Set.range ρ
    · obtain ⟨r₀, hr₀⟩ := hex
      let C' : Matrix (Fin a) (Fin m) F := C.submatrix r₀.succAbove id
      have hC' : IsTotallyNonsingular C' := ih fun g ↦ by
        let fn : Fin (a + 1) → Fin (a + 1 + m) :=
          Fin.cases ⟨r₀.val, by have := r₀.isLt; omega⟩ fun q ↦ systematicColLift r₀ (g q)
        let f : Fin (a + 1) ↪ Fin (a + 1 + m) := ⟨fn, fun u₁ u₂ hu ↦ by
          rcases Fin.eq_zero_or_eq_succ u₁ with rfl | ⟨q₁, rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ u₂ with rfl | ⟨q₂, rfl⟩
          · rfl
          · exact False.elim (val_systematicColLift_ne r₀ (g q₂) (congrArg Fin.val hu).symm)
          · exact False.elim (val_systematicColLift_ne r₀ (g q₁) (congrArg Fin.val hu))
          · exact congrArg Fin.succ (g.injective ((systematicColLift r₀).injective hu))⟩
        let A := (systematicParityCheck C).submatrix id f
        have hcol0 : ∀ i : Fin (a + 1), A i 0 = if i = r₀ then 1 else 0 := fun i ↦ by
          have hf0 : (f 0).val = r₀.val := rfl
          have hf0_lt : (f 0).val < a + 1 := by rw [hf0]; exact r₀.isLt
          simp [A, systematicParityCheck_apply_lt C i hf0_lt, hf0, Fin.ext_iff]
        have hdet_A : A.det = (-1 : F) ^ (r₀ : ℕ) * (A.submatrix r₀.succAbove Fin.succ).det := by
          rw [Matrix.det_succ_column A 0, Finset.sum_eq_single r₀]
          · simp [hcol0, Fin.succAbove_zero]
          · intro i _ hi; simp [hcol0 i, hi]
          · simp
        have hsub : A.submatrix r₀.succAbove Fin.succ =
            (systematicParityCheck C').submatrix id g := by
          rw [← systematicParityCheck_submatrix_succAbove]; rfl
        intro h0; apply hdet f; change A.det = 0; rw [hdet_A, hsub, h0, mul_zero]
      have hne : ∀ u : Fin k, (ρ u).val ≠ r₀.val := fun u h ↦ hr₀ ⟨u, Fin.ext h⟩
      let ρ' : Fin k ↪ Fin a := systematicColDrop (m := 0) r₀ ρ hne
      have hρ' : ∀ u : Fin k, r₀.succAbove (ρ' u) = ρ u := fun u ↦ Fin.ext <| by
        rw [val_succAbove_eq]; exact congrArg Fin.val (systematicColLift_drop (m := 0) r₀ ρ hne u)
      have hmat : C.submatrix ρ κ = C'.submatrix ρ' κ := by ext u v; simp [C', hρ']
      rw [hmat]; exact hC'.det_submatrix_ne_zero ρ' κ
    · push Not at hex
      have hbij : Function.Bijective ρ := ⟨ρ.injective, hex⟩
      have hk : k = a + 1 := by simpa using Fintype.card_of_bijective hbij
      subst hk
      let π : Equiv.Perm (Fin (a + 1)) := Equiv.ofBijective ρ hbij
      let f : Fin (a + 1) ↪ Fin (a + 1 + m) :=
        ⟨fun u ↦ ⟨a + 1 + (κ u).val, by have := (κ u).isLt; omega⟩, fun u₁ u₂ hu ↦
          κ.injective (Fin.ext (by have := congrArg Fin.val hu; dsimp only at this; omega))⟩
      have hf_eq : (systematicParityCheck C).submatrix id f = C.submatrix id κ := by
        ext i u; rw [Matrix.submatrix_apply, id_eq,
          systematicParityCheck_apply_ge C i (j := f u) (Nat.le_add_right (a + 1) (κ u).val)]
        exact congrArg (C i) (Fin.ext (Nat.add_sub_cancel_left (a + 1) (κ u).val))
      have hdet_id : (C.submatrix id κ).det ≠ 0 := by rw [← hf_eq]; exact hdet f
      have hperm : C.submatrix ρ κ = (C.submatrix id κ).submatrix π id := rfl
      rw [hperm, Matrix.det_permute]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs, hdet_id]

/-- `C : Matrix (Fin a) (Fin m) F` is totally nonsingular if and only if every `a × a` column
submatrix of `systematicParityCheck C` has nonzero determinant. -/
theorem isTotallyNonsingular_iff_forall_det_submatrix_systematicParityCheck_ne_zero
    {C : Matrix (Fin a) (Fin m) F} :
    IsTotallyNonsingular C ↔
      ∀ f : Fin a ↪ Fin (a + m), ((systematicParityCheck C).submatrix id f).det ≠ 0 :=
  ⟨det_submatrix_systematicParityCheck_ne_zero,
    isTotallyNonsingular_of_forall_det_submatrix_systematicParityCheck_ne_zero⟩

private lemma det_submatrix_ne_zero_of_linearIndepOn_col
    {H : Matrix (Fin a) (Fin (a + m)) F} (f : Fin a ↪ Fin (a + m))
    (h : LinearIndepOn F H.col (Set.range f)) : (H.submatrix id f).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_col_iff_isUnit.mp
    ((linearIndepOn_range_iff f.injective H.col).mp h))).ne_zero

/-- **Systematic parity-check column-independence characterization**: `C : Matrix (Fin a) (Fin m) F`
is totally nonsingular if and only if every subset of at most `a` columns of
`systematicParityCheck C` is linearly independent over `F`. -/
theorem isTotallyNonsingular_iff_forall_linearIndepOn_col_systematicParityCheck
    {C : Matrix (Fin a) (Fin m) F} :
    IsTotallyNonsingular C ↔
      ∀ s : Set (Fin (a + m)), s.ncard ≤ a → LinearIndepOn F (systematicParityCheck C).col s :=
  ⟨fun hC _ hs ↦ linearIndepOn_col_systematicParityCheck hC hs, fun hcol ↦
    isTotallyNonsingular_of_forall_det_submatrix_systematicParityCheck_ne_zero fun f ↦
      det_submatrix_ne_zero_of_linearIndepOn_col f <| hcol _ <| by
        rw [Set.ncard_range_of_injective f.injective, Nat.card_eq_fintype_card, Fintype.card_fin]⟩

/-- **Systematic MDS parity-check characterization**: when `0 < m`, the linear code checked by
`systematicParityCheck C` is Maximum Distance Separable if and only if `C` is totally
nonsingular. -/
theorem isMDS_checkedBy_systematicParityCheck_iff [DecidableEq F] (hm : 0 < m)
    {C : Matrix (Fin a) (Fin m) F} :
    TauCeti.IsMDS (systematicParityCheck C).checkedBy ↔ IsTotallyNonsingular C := by
  refine ⟨fun hmds ↦ ?_, isMDS_checkedBy_systematicParityCheck hm⟩
  have hcol := (TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isParityCheckMatrix hmds.ne_bot
    (Matrix.isParityCheckMatrix_checkedBy _)).mp hmds
  refine isTotallyNonsingular_of_forall_det_submatrix_systematicParityCheck_ne_zero fun f ↦
    det_submatrix_ne_zero_of_linearIndepOn_col f (hcol _ ?_)
  rw [Set.ncard_range_of_injective f.injective, Nat.card_eq_fintype_card, Fintype.card_fin,
    Fintype.card_fin, finrank_checkedBy_systematicParityCheck]; omega

/-- For a totally nonsingular `C : Matrix (Fin a) (Fin m) F`, every codeword in
`(systematicParityCheck C).checkedBy` is uniquely determined on any subset `s` of at most `a`
coordinates by its restriction to the complement `sᶜ`. -/
theorem injective_restrict_compl_checkedBy_systematicParityCheck {C : Matrix (Fin a) (Fin m) F}
    (hC : IsTotallyNonsingular C) {s : Set (Fin (a + m))} (hs : s.ncard ≤ a) :
    Function.Injective
      (fun x : (systematicParityCheck C).checkedBy ↦ fun i : (sᶜ : Set (Fin (a +
          m))) ↦ x.val i) := by
  intro x y hxy; apply Subtype.ext; ext i
  by_cases his : i ∈ s
  · classical
    let z : Fin (a + m) → F := x.val - y.val
    have hz : systematicParityCheck C *ᵥ z = 0 :=
      Matrix.mem_checkedBy_iff.mp (Submodule.sub_mem _ x.property y.property)
    have hli := (linearIndepOn_iff'.mp (linearIndepOn_col_systematicParityCheck hC hs))
      s.toFinset z (by simp)
    have hsum : ∑ j ∈ s.toFinset, z j • (systematicParityCheck C).col j = 0 := by
      have hall : ∑ j, z j • (systematicParityCheck C).col j = 0 := by
        ext r; simpa [Matrix.mulVec_apply, dotProduct, Finset.sum_apply, mul_comm] using
          congrFun hz r
      rw [← hall]; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have hzj : z j = 0 := sub_eq_zero.mpr (congrFun hxy ⟨j, by simpa using hj⟩)
      simp [hzj]
    exact sub_eq_zero.mp (hli hsum i (Set.mem_toFinset.mpr his))
  · exact congrFun hxy ⟨i, his⟩

end SystematicField

section TwistedField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {a m : ℕ}

/-- **Twisted systematic parity-check minor nonvanishing**: when `0 < a`, `0 < m`, `C` is totally
nonsingular over `K`, and `α ∉ range (algebraMap K L)`, every `a × a` column submatrix of
`twistedSystematicParityCheck C α` has `det ≠ 0`. -/
theorem det_submatrix_twistedSystematicParityCheck_ne_zero (ha : 0 < a) (hm : 0 < m)
    {C : Matrix (Fin a) (Fin m) K} (hC : IsTotallyNonsingular C)
    {α : L} (hα : α ∉ Set.range (algebraMap K L)) (f : Fin a ↪ Fin (a + m)) :
    ((twistedSystematicParityCheck C α).submatrix id f).det ≠ 0 := by
  cases a with
  | zero => omega
  | succ r =>
    let H := twistedSystematicParityCheck C α
    let H₀ := (systematicParityCheck C).map (algebraMap K L)
    have hH₀_det : (H₀.submatrix id f).det ≠ 0 := by
      dsimp only [H₀]; rw [map_systematicParityCheck]
      exact det_submatrix_systematicParityCheck_ne_zero (hC.map (algebraMap K L)) f
    let j_last : Fin (r + 1 + m) := ⟨r + m, by omega⟩
    let j_zero : Fin (r + 1 + m) := ⟨0, by omega⟩
    by_cases hlast : j_last ∈ Set.range f
    · by_cases hzero : j_zero ∈ Set.range f
      · obtain ⟨k₀, hk₀⟩ := hzero
        have heq_det : (H.submatrix id f).det = (H₀.submatrix id f).det := by
          rw [Matrix.det_succ_column (H.submatrix id f) k₀,
            Matrix.det_succ_column (H₀.submatrix id f) k₀]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hfk₀_lt : (f k₀).val + 1 < r + 1 + m := by rw [hk₀]; dsimp only [j_zero]; omega
          have hentry : H i (f k₀) = H₀ i (f k₀) :=
            twistedSystematicParityCheck_apply_of_col_lt C α i hfk₀_lt
          by_cases hi0 : i = 0
          · subst hi0
            have hminor_eq : (H.submatrix id f).submatrix (0 : Fin (r + 1)).succAbove k₀.succAbove =
                (H₀.submatrix id f).submatrix (0 : Fin (r + 1)).succAbove k₀.succAbove := by
              ext p q; simp only [Matrix.submatrix_apply, id_eq, Fin.succAbove_zero]
              exact twistedSystematicParityCheck_apply_of_row_ne_zero C α (by simp) _
            simp only [Matrix.submatrix_apply, id_eq, hentry, hminor_eq]
          · have hzero_entry : H₀ i (f k₀) = 0 := by
              have hi_ne : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
              dsimp only [H₀, Matrix.map_apply]
              rw [hk₀, systematicParityCheck_apply_lt C i (by simp [j_zero])]; simp [j_zero, hi_ne]
            simp only [Matrix.submatrix_apply, id_eq, hentry, hzero_entry, mul_zero, zero_mul]
        change (H.submatrix id f).det ≠ 0; rwa [heq_det]
      · obtain ⟨k_last, hk_last⟩ := hlast
        refine det_ne_zero_of_notMem_range_of_cofactor_ne_zero (K := K) (L := L)
          (H.submatrix id f) 0 k_last ?_ ?_ ?_
        · have htw : H 0 (f k_last) = α := by
            rw [hk_last]
            exact twistedSystematicParityCheck_apply_twisted C α rfl (by dsimp only [j_last]; omega)
          simpa [Matrix.submatrix_apply, htw] using hα
        · intro i k hik
          simp only [Matrix.submatrix_apply, id_eq, H, twistedSystematicParityCheck_apply]
          have hnot : ¬ (i.val = 0 ∧ (f k).val + 1 = r + 1 + m) := fun ⟨hi0, _hfk⟩ ↦
            hik <| Prod.ext (Fin.ext hi0) <| f.injective <| by
              rw [hk_last]; exact Fin.ext (by dsimp only [j_last]; omega)
          simp only [hnot, ↓reduceIte]; exact ⟨systematicParityCheck C i (f k), rfl⟩
        · have hne0 : ∀ q : Fin r, (f (k_last.succAbove q)).val ≠ (0 : Fin (r + 1)).val := fun q h ↦
            hzero ⟨k_last.succAbove q, Fin.ext h⟩
          let g := systematicColDrop 0 (k_last.succAboveEmb.trans f) hne0
          let C' : Matrix (Fin r) (Fin m) K := C.submatrix Fin.succ id
          have hC' : IsTotallyNonsingular (C'.map (algebraMap K L)) :=
            (hC.submatrix (Fin.succEmb r) (Function.Embedding.refl _)).map (algebraMap K L)
          have hcof_eq : ((H.submatrix id f).submatrix (0 : Fin (r + 1)).succAbove
              k_last.succAbove) =
              (systematicParityCheck (C'.map (algebraMap K L))).submatrix id g := by
            have hC'_eq : C'.map (algebraMap K L) =
                (C.map (algebraMap K L)).submatrix (0 : Fin (r + 1)).succAbove id := rfl
            rw [hC'_eq, ← systematicParityCheck_submatrix_succAbove, ← map_systematicParityCheck]
            ext p q; simp only [Matrix.submatrix_apply, id_eq, Fin.succAbove_zero, H,
              Matrix.map_apply,
              twistedSystematicParityCheck_apply_of_row_ne_zero C α (i := p.succ) (by simp)]
            simp [g, systematicColLift_drop 0 (k_last.succAboveEmb.trans f) hne0 q]
          rw [hcof_eq]; exact det_submatrix_systematicParityCheck_ne_zero hC' g
    · have hsub_eq : H.submatrix id f = H₀.submatrix id f := by
        ext i k
        have hfk_ne : f k ≠ j_last := fun h ↦ hlast ⟨k, h⟩
        have hfk_lt : (f k).val + 1 < r + 1 + m := by
          have := (f k).isLt; have : (f k).val ≠ r + m := fun hv ↦ hfk_ne (Fin.ext hv); omega
        exact twistedSystematicParityCheck_apply_of_col_lt C α i hfk_lt
      change (H.submatrix id f).det ≠ 0; rwa [hsub_eq]

/-- Every subset of at most `a` columns of `twistedSystematicParityCheck C α` is linearly
independent over `L` under `0 < a`, `0 < m`, `hC`, and `α ∉ range (algebraMap K L)`. -/
theorem linearIndepOn_col_twistedSystematicParityCheck (ha : 0 < a) (hm : 0 < m)
    {C : Matrix (Fin a) (Fin m) K} (hC : IsTotallyNonsingular C)
    {α : L} (hα : α ∉ Set.range (algebraMap K L)) {s : Set (Fin (a + m))} (hs : s.ncard ≤ a) :
    LinearIndepOn L (twistedSystematicParityCheck C α).col s :=
  linearIndepOn_col_of_forall_det_submatrix_ne_zero
    (det_submatrix_twistedSystematicParityCheck_ne_zero ha hm hC hα) hs

/-- Whenever `0 < m`, the rows of `twistedSystematicParityCheck C α` are linearly independent. -/
theorem linearIndependent_row_twistedSystematicParityCheck (hm : 0 < m)
    (C : Matrix (Fin a) (Fin m) K) (α : L) :
    LinearIndependent L (twistedSystematicParityCheck C α).row := by
  refine linearIndependent_row_of_submatrix_castAdd_eq_one ?_; ext i j
  have hj_lt : (Fin.castAdd m j).val + 1 < a + m := by
      have := j.isLt; simp only [Fin.val_castAdd]; omega
  rw [Matrix.submatrix_apply, id_eq, twistedSystematicParityCheck_apply_of_col_lt C α i hj_lt]
  simp [Matrix.one_apply, apply_ite (algebraMap K L), Fin.ext_iff]

@[simp]
theorem rank_twistedSystematicParityCheck (hm : 0 < m) (C : Matrix (Fin a) (Fin m) K) (α : L) :
    (twistedSystematicParityCheck C α).rank = a := by
  simpa using (linearIndependent_row_twistedSystematicParityCheck hm C α).rank_matrix

/-- Whenever `0 < m`, `(twistedSystematicParityCheck C α).checkedBy` has dimension `m` over `L`. -/
theorem finrank_checkedBy_twistedSystematicParityCheck (hm : 0 < m)
    (C : Matrix (Fin a) (Fin m) K) (α : L) :
    Module.finrank L (twistedSystematicParityCheck C α).checkedBy = m := by
  simp [Matrix.finrank_checkedBy, rank_twistedSystematicParityCheck hm C α]

/-- **Twisted systematic MDS parity-check theorem**: when `0 < a`, `0 < m`, `C` is totally
nonsingular over `K`, and `α ∉ range (algebraMap K L)`, the code
`(twistedSystematicParityCheck C α).checkedBy` is Maximum Distance Separable over `L`. -/
theorem isMDS_checkedBy_twistedSystematicParityCheck [DecidableEq L] (ha : 0 < a) (hm : 0 < m)
    {C : Matrix (Fin a) (Fin m) K} (hC : IsTotallyNonsingular C)
    {α : L} (hα : α ∉ Set.range (algebraMap K L)) :
    TauCeti.IsMDS (twistedSystematicParityCheck C α).checkedBy :=
  isMDS_checkedBy_of_finrank_and_linearIndepOn_col hm
    (finrank_checkedBy_twistedSystematicParityCheck hm C α)
    fun _ hs ↦ linearIndepOn_col_twistedSystematicParityCheck ha hm hC hα hs

end TwistedField

/-! ### 4. Cauchy, extended Cauchy, and explicit superregular matrix constructions -/

section ExtendedCauchy

variable {F : Type*} [Field F]

/-- Any Cauchy matrix `(x i - y j)⁻¹` with injective disjoint-image nodes is totally nonsingular. -/
theorem isTotallyNonsingular_cauchySubMatrix {ι κ : Type*} {x : ι → F} {y : κ → F}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    IsTotallyNonsingular (Matrix.of fun i j ↦ (x i - y j)⁻¹) := by
  rw [isTotallyNonsingular_iff]; intro m f g
  have hsub : (Matrix.of fun i j ↦ (x i - y j)⁻¹).submatrix f g =
      Matrix.cauchySubMatrix (x ∘ f) (y ∘ g) := by ext a b; simp [Matrix.cauchySubMatrix_apply]
  rw [hsub]; exact Matrix.det_cauchySubMatrix_ne_zero
    (fun a b ↦ sub_ne_zero.mpr (hxy (f a) (g b))) (hx.comp f.injective) (hy.comp g.injective)

/-- Specialization of `PaperLib.Matrix.isTotallyNonsingular_cauchySubMatrix` to
`Matrix.cauchySubMatrix`. -/
theorem cauchySubMatrix_isTotallyNonsingular {n : ℕ} {x y : Fin n → F}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    IsTotallyNonsingular (Matrix.cauchySubMatrix x y) := by
  rw [Matrix.cauchySubMatrix_def]; exact isTotallyNonsingular_cauchySubMatrix hx hy hxy

private lemma exists_fin_embedding_of_le_enatCard {α : Type*} {n : ℕ}
    (h : (n : ENat) ≤ ENat.card α) : Nonempty (Fin n ↪ α) := by
  cases finite_or_infinite α with
  | inl _ =>
    let _ := Fintype.ofFinite α
    have hle : n ≤ Fintype.card α := by
      rw [ENat.card_eq_coe_fintype_card] at h
      exact Nat.cast_le.mp h
    exact ⟨(Fin.castLEEmb hle).trans (Fintype.equivFin α).symm.toEmbedding⟩
  | inr _ =>
    exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding α)⟩

/-- **Standard Cauchy existence of totally nonsingular matrices** (arbitrary field): over any field
`F` (finite or infinite) with `((r + c : ℕ) : ENat) ≤ ENat.card F`, there exists an `r × c` totally
nonsingular matrix over `F`. -/
theorem exists_cauchyMatrix_isTotallyNonsingular_of_le_enatCard {r c : ℕ}
    (hcard : ((r + c : ℕ) : ENat) ≤ ENat.card F) :
    ∃ C : Matrix (Fin r) (Fin c) F, IsTotallyNonsingular C := by
  obtain ⟨emb⟩ := exists_fin_embedding_of_le_enatCard hcard
  refine ⟨Matrix.of fun i j ↦ (emb (Fin.castAdd c i) - emb (Fin.natAdd r j))⁻¹,
    isTotallyNonsingular_cauchySubMatrix
      (emb.injective.comp (Fin.castAdd_injective r c))
      (emb.injective.comp (Fin.natAdd_injective c r)) fun i j h ↦ ?_⟩
  have hval := congrArg Fin.val (emb.injective h); have := i.isLt
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega

/-- **Standard Cauchy existence of totally nonsingular matrices** (finite field): over a finite
field `F` with `r + c ≤ Nat.card F`, there exists an `r × c` totally nonsingular matrix over `F`. -/
theorem exists_cauchyMatrix_isTotallyNonsingular_of_le_natCard [Finite F] {r c : ℕ}
    (hcard : r + c ≤ Nat.card F) :
    ∃ C : Matrix (Fin r) (Fin c) F, IsTotallyNonsingular C :=
  exists_cauchyMatrix_isTotallyNonsingular_of_le_enatCard
    (by rw [ENat.card_eq_coe_natCard]; exact_mod_cast hcard)

/-- The `r × (c + 1)` **extended Cauchy matrix** with `(x i - y j)⁻¹` in columns `< c` and `1` in
column `c`. -/
def extendedCauchyMatrix {r c : ℕ} (x : Fin r → F) (y : Fin c → F) :
    Matrix (Fin r) (Fin (c + 1)) F :=
  Matrix.of fun i j ↦ if h : j.val < c then (x i - y ⟨j.val, h⟩)⁻¹ else 1

/-- Definitional unfolding of `PaperLib.Matrix.extendedCauchyMatrix`. -/
theorem extendedCauchyMatrix_def {r c : ℕ} (x : Fin r → F) (y : Fin c → F) :
    extendedCauchyMatrix x y =
      Matrix.of fun i j ↦ if h : j.val < c then (x i - y ⟨j.val, h⟩)⁻¹ else 1 := by rfl

@[simp, grind =]
theorem extendedCauchyMatrix_apply_lt {r c : ℕ} (x : Fin r → F) (y : Fin c → F)
    (i : Fin r) {j : Fin (c + 1)} (h : j.val < c) :
    extendedCauchyMatrix x y i j = (x i - y ⟨j.val, h⟩)⁻¹ := by simp [extendedCauchyMatrix, h]

@[simp, grind =]
theorem extendedCauchyMatrix_apply_last {r c : ℕ} (x : Fin r → F) (y : Fin c → F) (i : Fin r) :
    extendedCauchyMatrix x y i (Fin.last c) = 1 := by simp [extendedCauchyMatrix]

/-- **Closed-form determinant of a square extended Cauchy matrix**: for `x : Fin (c + 1) → F` and
`y : Fin c → F` with `x i ≠ y j`, `(extendedCauchyMatrix x y).det` equals
`((∏ u, ∏ u' ∈ Ioi u, (x u' - x u)) * (∏ v, ∏ v' ∈ Ioi v, (y v - y v'))) /`
`(∏ u, ∏ v, (x u - y v))`. -/
theorem det_extendedCauchyMatrix {c : ℕ} {x : Fin (c + 1) → F} {y : Fin c → F}
    (hxy : ∀ i j, x i ≠ y j) :
    (extendedCauchyMatrix x y).det =
      ((∏ u : Fin (c + 1), ∏ u' ∈ Finset.Ioi u, (x u' - x u)) *
        (∏ v : Fin c, ∏ v' ∈ Finset.Ioi v, (y v - y v'))) /
        (∏ u : Fin (c + 1), ∏ v : Fin c, (x u - y v)) := by
  let M := extendedCauchyMatrix x y
  let U : Matrix (Fin (c + 1)) (Fin (c + 1)) F :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = Fin.last c then -1 else 0
  have hU_tri : U.IsUpperTriangular := fun i j (hij : j < i) ↦ by
    have h1 : i ≠ j := ne_of_gt hij
    have h2 : j ≠ Fin.last c := ne_of_lt (lt_of_lt_of_le hij (Fin.le_last i))
    simp [U, h1, h2]
  have hU_det : U.det = 1 := by rw [Matrix.det_of_isUpperTriangular hU_tri]; simp [U]
  let A := U * M
  have hA_det : A.det = M.det := by simp [A, Matrix.det_mul, hU_det]
  have hA_last : ∀ j : Fin (c + 1), A (Fin.last c) j = M (Fin.last c) j := fun j ↦ by
    dsimp only [A]; rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last c)
      (fun k _ hk ↦ by simp [U, hk, hk.symm]) (by simp)]; simp [U]
  have hA_cast : ∀ (u : Fin c) (j : Fin (c + 1)),
      A u.castSucc j = M u.castSucc j - M (Fin.last c) j := fun u j ↦ by
    dsimp only [A]; rw [Matrix.mul_apply, Fin.sum_univ_castSucc,
      Finset.sum_eq_single u (fun k _ hk ↦ by
        simp [U, Fin.castSucc_ne_last, (Fin.castSucc_inj.ne.mpr hk).symm]) (by simp)]
    simp only [U, Matrix.of_apply, Fin.castSucc_ne_last, ↓reduceIte]; ring
  have hdet_col : A.det = (A.submatrix Fin.castSucc Fin.castSucc).det := by
    rw [Matrix.det_succ_column A (Fin.last c), Finset.sum_eq_single (Fin.last c)]
    · simp [hA_last, M, Fin.succAbove_last]
    · intro r _ hr; obtain ⟨u, rfl⟩ := Fin.eq_castSucc_of_ne_last hr; simp [hA_cast, M]
    · simp
  have hsub : A.submatrix Fin.castSucc Fin.castSucc = Matrix.of fun u v : Fin c ↦
      (x (Fin.last c) - x u.castSucc) * ((Matrix.of fun u v : Fin c ↦
        (x (Fin.last c) - y v)⁻¹ * Matrix.cauchySubMatrix (x ∘ Fin.castSucc) y u v) u v) := by
    ext u v
    have hv : v.castSucc.val < c := v.isLt
    have hveq : (⟨v.castSucc.val, hv⟩ : Fin c) = v := Fin.ext rfl
    simp only [Matrix.submatrix_apply, hA_cast, M, extendedCauchyMatrix_apply_lt _ _ _ hv,
      hveq, Matrix.of_apply, Matrix.cauchySubMatrix_apply, Function.comp_apply]
    have h1 : x u.castSucc - y v ≠ 0 := sub_ne_zero.mpr (hxy _ _)
    have h2 : x (Fin.last c) - y v ≠ 0 := sub_ne_zero.mpr (hxy _ _)
    field_simp; ring
  have hIoi_cast : ∀ u : Fin c, Finset.Ioi u.castSucc =
      insert (Fin.last c) ((Finset.Ioi u).map Fin.castSuccEmb) := fun u ↦ by
    ext w; refine Fin.lastCases ?_ (fun q ↦ ?_) w
    · simp [Fin.castSucc_lt_last]
    · simp only [Finset.mem_Ioi, Finset.mem_insert, Fin.castSucc_ne_last, false_or,
        Finset.mem_map, Fin.coe_castSuccEmb, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj,
        exists_eq_right]
  have hnum_x : (∏ u : Fin (c + 1), ∏ u' ∈ Finset.Ioi u, (x u' - x u)) =
      (∏ u : Fin c, (x (Fin.last c) - x u.castSucc)) *
        (∏ u : Fin c, ∏ u' ∈ Finset.Ioi u, (x u'.castSucc - x u.castSucc)) := by
    rw [Fin.prod_univ_castSucc]
    have hlast_empty : Finset.Ioi (Fin.last c) = ∅ := by ext w; simp [Fin.le_last]
    rw [hlast_empty, Finset.prod_empty, mul_one, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [hIoi_cast u, Finset.prod_insert (by simp), Finset.prod_map]
    simp only [Fin.coe_castSuccEmb]
  have hden : (∏ u : Fin (c + 1), ∏ v : Fin c, (x u - y v)) =
      (∏ u : Fin c, ∏ v : Fin c, (x u.castSucc - y v)) *
        (∏ v : Fin c, (x (Fin.last c) - y v)) := Fin.prod_univ_castSucc _
  change M.det = _
  rw [← hA_det, hdet_col, hsub, Matrix.det_mul_column, Matrix.det_mul_row,
    Matrix.det_cauchySubMatrix (x := x ∘ Fin.castSucc)
      (fun u v ↦ sub_ne_zero.mpr (hxy u.castSucc v)),
    Finset.prod_inv_distrib, hnum_x, hden]
  have hprod_mul : (∏ i : Fin c, ∏ j ∈ Finset.Ioi i,
      (x j.castSucc - x i.castSucc) * (y i - y j)) =
      (∏ u : Fin c, ∏ u' ∈ Finset.Ioi u, (x u'.castSucc - x u.castSucc)) *
        (∏ v : Fin c, ∏ v' ∈ Finset.Ioi v, (y v - y v')) := by
    simp_rw [Finset.prod_mul_distrib]
  simp only [Function.comp_apply]
  rw [hprod_mul]
  have hd1 : (∏ u : Fin c, ∏ v : Fin c, (x u.castSucc - y v)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u _ ↦
      Finset.prod_ne_zero_iff.mpr fun v _ ↦ sub_ne_zero.mpr (hxy u.castSucc v)
  have hd2 : (∏ v : Fin c, (x (Fin.last c) - y v)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ sub_ne_zero.mpr (hxy (Fin.last c) v)
  field_simp

/-- **Total nonsingularity of extended Cauchy matrices**: for injective disjoint-image `x` and `y`,
`extendedCauchyMatrix x y` is totally nonsingular (using only `r + c` distinct field elements). -/
theorem isTotallyNonsingular_extendedCauchyMatrix {r c : ℕ} {x : Fin r → F} {y : Fin c → F}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    IsTotallyNonsingular (extendedCauchyMatrix x y) := by
  rw [isTotallyNonsingular_iff]; intro m f g
  by_cases hlast : Fin.last c ∈ Set.range g
  · obtain ⟨k₀, hk₀⟩ := hlast
    cases m with
    | zero => exact Fin.elim0 k₀
    | succ n =>
      let π : Equiv.Perm (Fin (n + 1)) := Equiv.swap k₀ (Fin.last n)
      have hne : ∀ s : Fin n, π s.castSucc ≠ k₀ := fun s h ↦ Fin.castSucc_ne_last s
        (π.injective (h.trans (Equiv.swap_apply_right k₀ (Fin.last n)).symm))
      have hg_lt : ∀ s : Fin n, (g (π s.castSucc)).val < c := fun s ↦
        Fin.val_lt_last fun h ↦ hne s (g.injective (h.trans hk₀.symm))
      let g' : Fin n ↪ Fin c := ⟨fun s ↦ ⟨(g (π s.castSucc)).val, hg_lt s⟩, fun s₁ s₂ hs ↦
        Fin.castSucc_inj.mp (π.injective (g.injective (Fin.ext (congrArg (Fin.val (n := c)) hs))))⟩
      have hg'_app : ∀ s : Fin n, g' s = ⟨(g (π s.castSucc)).val, hg_lt s⟩ := fun _ ↦ rfl
      have hperm_eq : ((extendedCauchyMatrix x y).submatrix f g).submatrix id π =
          extendedCauchyMatrix (x ∘ f) (y ∘ g') := by
        ext i j; refine Fin.lastCases ?_ (fun s ↦ ?_) j
        · simp [π, hk₀]
        · simp [extendedCauchyMatrix_apply_lt _ _ _ (hg_lt s), hg'_app]
      have hdet_ext : (extendedCauchyMatrix (x ∘ f) (y ∘ g')).det ≠ 0 := by
        rw [det_extendedCauchyMatrix (x := x ∘ f) (y := y ∘ g') (fun i s ↦ hxy (f i) (g' s))]
        refine div_ne_zero (mul_ne_zero ?_ ?_) ?_
        · exact Finset.prod_ne_zero_iff.mpr fun u _ ↦ Finset.prod_ne_zero_iff.mpr fun u' hu' ↦
            sub_ne_zero.mpr fun h ↦ (Finset.mem_Ioi.mp hu').ne' (f.injective (hx h))
        · exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ Finset.prod_ne_zero_iff.mpr fun v' hv' ↦
            sub_ne_zero.mpr fun h ↦ (Finset.mem_Ioi.mp hv').ne (g'.injective (hy h))
        · exact Finset.prod_ne_zero_iff.mpr fun u _ ↦ Finset.prod_ne_zero_iff.mpr fun v _ ↦
            sub_ne_zero.mpr (hxy (f u) (g' v))
      have hperm_det := Matrix.det_permute' π ((extendedCauchyMatrix x y).submatrix f g)
      rw [hperm_eq] at hperm_det
      intro h0; rw [h0, mul_zero] at hperm_det; exact hdet_ext hperm_det
  · have hg_lt : ∀ k : Fin m, (g k).val < c := fun k ↦ Fin.val_lt_last fun h ↦ hlast ⟨k, h⟩
    let g' : Fin m ↪ Fin c := ⟨fun k ↦ ⟨(g k).val, hg_lt k⟩, fun k₁ k₂ hk ↦
      g.injective (Fin.ext (congrArg (Fin.val (n := c)) hk))⟩
    have hg'_app : ∀ k : Fin m, g' k = ⟨(g k).val, hg_lt k⟩ := fun _ ↦ rfl
    have hsub : (extendedCauchyMatrix x y).submatrix f g =
        Matrix.cauchySubMatrix (x ∘ f) (y ∘ g') := by
      ext a b; simp [hg'_app, hg_lt b, Matrix.cauchySubMatrix_apply]
    rw [hsub]; exact Matrix.det_cauchySubMatrix_ne_zero
      (fun a b ↦ sub_ne_zero.mpr (hxy (f a) (g' b))) (hx.comp f.injective) (hy.comp g'.injective)

/-- Explicit `r × (c + 1)` totally nonsingular matrix from `emb : Fin (r + c) ↪ F`. -/
def explicitSuperregularMatrix {r c : ℕ} (emb : Fin (r + c) ↪ F) :
    Matrix (Fin r) (Fin (c + 1)) F :=
  extendedCauchyMatrix (fun i ↦ emb (Fin.castAdd c i)) (fun j ↦ emb (Fin.natAdd r j))

/-- Definitional unfolding of `PaperLib.Matrix.explicitSuperregularMatrix`. -/
theorem explicitSuperregularMatrix_def {r c : ℕ} (emb : Fin (r + c) ↪ F) :
    explicitSuperregularMatrix emb =
      extendedCauchyMatrix (fun i ↦ emb (Fin.castAdd c i)) (fun j ↦ emb (Fin.natAdd r j)) := by rfl

@[simp, grind =]
theorem explicitSuperregularMatrix_apply_lt {r c : ℕ} (emb : Fin (r + c) ↪ F)
    (i : Fin r) {j : Fin (c + 1)} (h : j.val < c) :
    explicitSuperregularMatrix emb i j =
        (emb (Fin.castAdd c i) - emb (Fin.natAdd r ⟨j.val, h⟩))⁻¹ :=
  extendedCauchyMatrix_apply_lt _ _ i h

@[simp, grind =]
theorem explicitSuperregularMatrix_apply_last {r c : ℕ} (emb : Fin (r + c) ↪ F) (i : Fin r) :
    explicitSuperregularMatrix emb i (Fin.last c) = 1 := extendedCauchyMatrix_apply_last _ _ i

/-- Every `explicitSuperregularMatrix emb` is totally nonsingular. -/
theorem isTotallyNonsingular_explicitSuperregularMatrix {r c : ℕ} (emb : Fin (r + c) ↪ F) :
    IsTotallyNonsingular (explicitSuperregularMatrix emb) := by
  rw [explicitSuperregularMatrix_def]
  refine isTotallyNonsingular_extendedCauchyMatrix
    (emb.injective.comp (Fin.castAdd_injective r c))
    (emb.injective.comp (Fin.natAdd_injective c r)) fun i j h ↦ ?_
  have hval := congrArg Fin.val (emb.injective h); have := i.isLt
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega

/-- Over any field `F` (finite or infinite) with `0 < m` and
`((r + m - 1 : ℕ) : ENat) ≤ ENat.card F`, there exists an embedding `emb : Fin (r + (m - 1)) ↪ F`
yielding an `r × m` totally nonsingular matrix. -/
theorem exists_explicitSuperregularMatrix_of_le_enatCard {r m : ℕ} (hm : 0 < m)
    (hcard : ((r + m - 1 : ℕ) : ENat) ≤ ENat.card F) :
    ∃ emb : Fin (r + (m - 1)) ↪ F,
      IsTotallyNonsingular ((explicitSuperregularMatrix emb).reindex (Equiv.refl (Fin r))
        (finCongr (Nat.sub_add_cancel hm))) := by
  have hcard' : ((r + (m - 1) : ℕ) : ENat) ≤ ENat.card F := by
    rwa [show r + (m - 1) = r + m - 1 by omega]
  obtain ⟨emb⟩ := exists_fin_embedding_of_le_enatCard hcard'
  exact ⟨emb, (isTotallyNonsingular_explicitSuperregularMatrix emb).reindex _ _⟩

/-- Over a finite field `F` with `0 < m` and `r + m - 1 ≤ Nat.card F`, there exists an embedding
`emb : Fin (r + (m - 1)) ↪ F` yielding an `r × m` totally nonsingular matrix. -/
theorem exists_explicitSuperregularMatrix_of_le_natCard [Finite F] {r m : ℕ} (hm : 0 < m)
    (hcard : r + m - 1 ≤ Nat.card F) :
    ∃ emb : Fin (r + (m - 1)) ↪ F,
      IsTotallyNonsingular ((explicitSuperregularMatrix emb).reindex (Equiv.refl (Fin r))
        (finCongr (Nat.sub_add_cancel hm))) :=
  exists_explicitSuperregularMatrix_of_le_enatCard hm
    (by rw [ENat.card_eq_coe_natCard]; exact_mod_cast hcard)

/-- **Sharp arbitrary-field existence of totally nonsingular matrices**: over any field `F` (finite
or infinite), whenever `0 < m` and `((r + m - 1 : ℕ) : ENat) ≤ ENat.card F`, there exists an
`r × m` totally nonsingular matrix over `F`. -/
theorem exists_isTotallyNonsingular_of_le_enatCard {r m : ℕ} (hm : 0 < m)
    (hcard : ((r + m - 1 : ℕ) : ENat) ≤ ENat.card F) :
    ∃ M : Matrix (Fin r) (Fin m) F, IsTotallyNonsingular M := by
  obtain ⟨_, hM⟩ := exists_explicitSuperregularMatrix_of_le_enatCard hm hcard; exact ⟨_, hM⟩

/-- **Sharp finite-field existence of totally nonsingular matrices**: whenever `0 < m` and
`r + m - 1 ≤ Nat.card F`, there exists an `r × m` totally nonsingular matrix over `F`. -/
theorem exists_isTotallyNonsingular_of_le_natCard [Finite F] {r m : ℕ} (hm : 0 < m)
    (hcard : r + m - 1 ≤ Nat.card F) :
    ∃ M : Matrix (Fin r) (Fin m) F, IsTotallyNonsingular M := by
  obtain ⟨_, hM⟩ := exists_explicitSuperregularMatrix_of_le_natCard hm hcard; exact ⟨_, hM⟩

/-- **Explicit systematic MDS parity-check matrices over arbitrary fields above threshold**: over
any field `F` (finite or infinite), whenever `0 < c` and
`((a + c - 1 : ℕ) : ENat) ≤ ENat.card F`, there exists a totally nonsingular
`C : Matrix (Fin a) (Fin c) F` such that `(systematicParityCheck C).checkedBy` is an MDS linear code
of dimension `c`, every subset of at most `a` columns of `systematicParityCheck C` is linearly
independent over `F`, and every codeword in `(systematicParityCheck C).checkedBy` is uniquely
determined on any subset `s` of at most `a` coordinates by its restriction to `sᶜ`. -/
theorem exists_systematicParityCheck_isMDS_of_le_enatCard [DecidableEq F] {a c : ℕ}
    (hc : 0 < c) (hcard : ((a + c - 1 : ℕ) : ENat) ≤ ENat.card F) :
    ∃ C : Matrix (Fin a) (Fin c) F,
      IsTotallyNonsingular C ∧
        TauCeti.IsMDS (systematicParityCheck C).checkedBy ∧
        Module.finrank F (systematicParityCheck C).checkedBy = c ∧
        (∀ s : Set (Fin (a + c)), s.ncard ≤ a → LinearIndepOn F (systematicParityCheck C).col s) ∧
        (∀ s : Set (Fin (a + c)), s.ncard ≤ a →
          Function.Injective (fun x : (systematicParityCheck C).checkedBy ↦
            fun i : (sᶜ : Set (Fin (a + c))) ↦ x.val i)) := by
  obtain ⟨C, hC⟩ := exists_isTotallyNonsingular_of_le_enatCard hc hcard
  exact ⟨C, hC, isMDS_checkedBy_systematicParityCheck hc hC,
    finrank_checkedBy_systematicParityCheck C,
    fun _ hs ↦ linearIndepOn_col_systematicParityCheck hC hs,
    fun _ hs ↦ injective_restrict_compl_checkedBy_systematicParityCheck hC hs⟩

/-- **Explicit systematic MDS parity-check matrices over small finite fields**: whenever `0 < c` and
`a + c - 1 ≤ Nat.card F`, there exists a totally nonsingular `C : Matrix (Fin a) (Fin c) F` such
that `(systematicParityCheck C).checkedBy` is an MDS linear code of dimension `c`, every subset of
at most `a` columns of `systematicParityCheck C` is linearly independent over `F`, and every
codeword in `(systematicParityCheck C).checkedBy` is uniquely determined on any subset `s` of at
most `a` coordinates by its restriction to `sᶜ`. -/
theorem exists_systematicParityCheck_isMDS_of_le_natCard [Finite F] [DecidableEq F] {a c : ℕ}
    (hc : 0 < c) (hcard : a + c - 1 ≤ Nat.card F) :
    ∃ C : Matrix (Fin a) (Fin c) F,
      IsTotallyNonsingular C ∧
        TauCeti.IsMDS (systematicParityCheck C).checkedBy ∧
        Module.finrank F (systematicParityCheck C).checkedBy = c ∧
        (∀ s : Set (Fin (a + c)), s.ncard ≤ a → LinearIndepOn F (systematicParityCheck C).col s) ∧
        (∀ s : Set (Fin (a + c)), s.ncard ≤ a →
          Function.Injective (fun x : (systematicParityCheck C).checkedBy ↦
            fun i : (sᶜ : Set (Fin (a + c))) ↦ x.val i)) :=
  exists_systematicParityCheck_isMDS_of_le_enatCard hc
    (by rw [ENat.card_eq_coe_natCard]; exact_mod_cast hcard)

end ExtendedCauchy

/-! ### 5. Concrete non-vacuity and sharpness witnesses over `ZMod 3` and `GaloisField 2 2` -/

section Witnesses

/-- Concrete `2 × 2` extended Cauchy matrix over `ZMod 3` (`r = 2`, `c = 1`, `r + c = 3`). -/
def zmodThreeExtendedCauchy2 : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  explicitSuperregularMatrix ⟨fun i : Fin (2 + 1) ↦ (i.val : ZMod 3), fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> revert hab <;> decide⟩

/-- Definitional unfolding of `PaperLib.Matrix.zmodThreeExtendedCauchy2`. -/
theorem zmodThreeExtendedCauchy2_def :
    zmodThreeExtendedCauchy2 = explicitSuperregularMatrix
      ⟨fun i : Fin (2 + 1) ↦ (i.val : ZMod 3), fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> revert hab <;> decide⟩ := by rfl

/-- Positive non-vacuity witness: `zmodThreeExtendedCauchy2` is totally nonsingular. -/
theorem isTotallyNonsingular_zmodThreeExtendedCauchy2 :
    IsTotallyNonsingular zmodThreeExtendedCauchy2 :=
  isTotallyNonsingular_explicitSuperregularMatrix _

/-- Joint MDS witness: `(systematicParityCheck zmodThreeExtendedCauchy2).checkedBy` is MDS. -/
theorem isMDS_checkedBy_systematicParityCheck_zmodThreeExtendedCauchy2 :
    TauCeti.IsMDS (systematicParityCheck zmodThreeExtendedCauchy2).checkedBy :=
  isMDS_checkedBy_systematicParityCheck (by omega) isTotallyNonsingular_zmodThreeExtendedCauchy2

/-- Sharpness of extended Cauchy vs. plain Cauchy over `ZMod 3`: no two injective disjoint-image
node vectors `x y : Fin 2 → ZMod 3` exist (`2 + 2 = 4 > 3 = Fintype.card (ZMod 3)`). -/
theorem not_exists_disjoint_injective_fin_two_zmod_three :
    ¬ ∃ x y : Fin 2 → ZMod 3,
      Function.Injective x ∧ Function.Injective y ∧ ∀ i j, x i ≠ y j := by
  rintro ⟨x, y, hx, hy, hxy⟩
  have hinj : Function.Injective (Sum.elim x y) := by
    rintro (i₁ | j₁) (i₂ | j₂) h
    · exact congrArg Sum.inl (hx h)
    · exact False.elim (hxy i₁ j₂ h)
    · exact False.elim (hxy i₂ j₁ h.symm)
    · exact congrArg Sum.inr (hy h)
  have hcard := Fintype.card_le_of_injective (Sum.elim x y) hinj
  have h4 : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by decide
  have h3 : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  omega

/-- Negative / sharpness witness over `ZMod 3`: `Matrix.of ![![1, 1], ![1, 1]]` has every entry
nonzero, yet is not totally nonsingular because its `2 × 2` determinant vanishes. -/
theorem entry_ne_zero_and_not_isTotallyNonsingular_ones_fin_two_zmod_three :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![1, 1], ![1, 1]]
    (∀ i j, M i j ≠ 0) ∧ ¬ IsTotallyNonsingular M := by
  dsimp only; refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide, fun hM ↦ ?_⟩
  apply hM.det_submatrix_ne_zero (Function.Embedding.refl _) (Function.Embedding.refl _)
  rw [Matrix.det_fin_two]; decide

/-- **Sharpness of `α ∉ range (algebraMap K L)` over `𝔽_2 ⊂ 𝔽_4`**: for
`M γ = ![![γ, 1], ![1, 1]]` over `GaloisField 2 2`, there exists
`α ∉ Set.range (algebraMap (ZMod 2) (GaloisField 2 2))` satisfying `α ^ 2 + α + 1 = 0` and
`(M α).det ≠ 0`, whereas for `γ = 1 ∈ Set.range (algebraMap (ZMod 2) (GaloisField 2 2))` every
off-`(0, 0)` entry lies in `Set.range (algebraMap (ZMod 2) (GaloisField 2 2))` and the `(0, 0)`
cofactor determinant is `1 ≠ 0`, yet `(M 1).det = 0`. -/
theorem exists_sharpness_single_entry_perturbation_gf4 :
    let M : GaloisField 2 2 → Matrix (Fin 2) (Fin 2) (GaloisField 2 2) :=
      fun γ ↦ Matrix.of ![![γ, 1], ![1, 1]]
    (∃ α : GaloisField 2 2,
      α ∉ Set.range (algebraMap (ZMod 2) (GaloisField 2 2)) ∧
        α ^ 2 + α + 1 = 0 ∧ (M α).det ≠ 0) ∧
      (1 : GaloisField 2 2) ∈ Set.range (algebraMap (ZMod 2) (GaloisField 2 2)) ∧
      (∀ i j : Fin 2, (i, j) ≠ (0, 0) →
        M 1 i j ∈ Set.range (algebraMap (ZMod 2) (GaloisField 2 2))) ∧
      ((M 1).submatrix (0 : Fin 2).succAbove (0 : Fin 2).succAbove).det = 1 ∧
      (1 : GaloisField 2 2) ≠ 0 ∧
      (M 1).det = 0 := by
  dsimp only
  have hex : ∃ α : GaloisField 2 2,
      α ∉ Set.range (algebraMap (ZMod 2) (GaloisField 2 2)) := by
    by_contra hsurj; push Not at hsurj
    have hle := Nat.card_le_card_of_surjective (algebraMap (ZMod 2) (GaloisField 2 2)) hsurj
    have h4 : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
    have h2 : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
    omega
  obtain ⟨α, hα⟩ := hex
  have hα0 : α ≠ 0 := fun h0 ↦ hα ⟨0, by simpa using h0.symm⟩
  have hα1 : α - 1 ≠ 0 := fun h1 ↦ hα ⟨1, by simpa using (sub_eq_zero.mp h1).symm⟩
  have hmin : α ^ 2 + α + 1 = 0 := by
    let _ := Fintype.ofFinite (GaloisField 2 2)
    have hcard : Fintype.card (GaloisField 2 2) = 4 := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 2 (by decide)
    have hpow : α ^ 4 - α = 0 := sub_eq_zero.mpr (hcard ▸ FiniteField.pow_card α)
    have hfac : α * (α - 1) * (α ^ 2 + α + 1) = 0 := by
      rw [show α * (α - 1) * (α ^ 2 + α + 1) = α ^ 4 - α by ring, hpow]
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hα0 hα1)
  refine ⟨⟨α, hα, hmin, ?_⟩, ⟨1, map_one _⟩, fun i j hij ↦ ?_, ?_, one_ne_zero, ?_⟩
  · rw [Matrix.det_fin_two]; simpa using hα1
  · fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact ⟨1, map_one _⟩
    · exact ⟨1, map_one _⟩
    · exact ⟨1, map_one _⟩
  · simp
  · simp [Matrix.det_fin_two]

end Witnesses

end PaperLib.Matrix
