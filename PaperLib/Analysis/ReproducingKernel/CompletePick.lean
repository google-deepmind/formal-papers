/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ReproducingKernel.Multipliers

import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Inertia
import TauCeti.LinearAlgebra.Matrix.SchurComplement.PosSemidef
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Quotient
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Rank

/-!
# Complete Pick Kernels, Shimorin's Condition, and Canonical Irreducible Splitting

Foundational theory of complete Nevanlinna–Pick kernels and complete Pick pairs over `ℂ`
(`namespace RKHS`), built on `PaperLib.Analysis.ReproducingKernel.Multipliers`:

1. **Definitions**: `RKHS.pickMatrix`, `RKHS.IsCompletePickPair`, `RKHS.IsCompletePickKernel`,
   and `RKHS.IsIrreducibleKernel`.
2. **Shimorin's necessary condition and finite zero-set factorization**:
   `RKHS.exists_posSemidef_mul_of_isCompletePickPair` proves that for any complete Pick pair
   `(k, ℓ)` with `∀ x, k x x ≠ 0`, there exists a positive-semidefinite kernel `g` satisfying
   `ℓ z w = k z w * g z w` everywhere via finite induction and Tychonoff compactness, and
   `RKHS.exists_posSemidef_mul_zeroKernel_of_isCompletePickKernel` establishes the classical
   Agler–McCarthy factorization `zeroKernel s _ Y = s * g` for any finite subset `Y : Set X`.
3. **Transitivity of nonvanishing and canonical irreducible block decomposition**:
   `RKHS.ne_zero_trans_of_isCompletePickKernel`,
   `RKHS.ne_zero_of_isIrreducible_isCompletePickKernel`, and
   `RKHS.existsUnique_partition_of_isCompletePickKernel`.

## Main declarations

* `RKHS.pickMatrix`, `RKHS.pickMatrix_def`, `RKHS.pickMatrix_apply`,
  `RKHS.pickMatrix_eq_submatrix_matrixMultiplierDefect`.
* `RKHS.IsCompletePickPair`, `RKHS.isCompletePickPair_iff`, `RKHS.isCompletePickPair_iff_pos`,
  `RKHS.IsCompletePickPair.posSemidef_left`, `RKHS.IsCompletePickPair.posSemidef_right`,
  `RKHS.IsCompletePickKernel`, `RKHS.isCompletePickKernel_def`, `RKHS.isCompletePickKernel_iff`,
  `RKHS.IsCompletePickKernel.posSemidef`, `RKHS.IsIrreducibleKernel`,
  `RKHS.isIrreducibleKernel_iff`, `RKHS.IsIrreducibleKernel.nonempty`.
* `RKHS.exists_posSemidef_mul_of_isCompletePickPair`,
  `RKHS.exists_posSemidef_mul_zeroKernel_of_isCompletePickKernel`.
* `RKHS.ne_zero_trans_of_isCompletePickKernel`,
  `RKHS.ne_zero_of_isIrreducible_isCompletePickKernel`,
  `RKHS.existsUnique_partition_of_isCompletePickKernel`.

## References

* Scott McCullough, Georgios Tsikalas, *The complete Pick property for pairs of kernels and
  Shimorin's factorization*, arXiv:2405.16319 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace RKHS

/-! ### 1. Pick Matrices, Complete Pick Pairs, and Irreducible Kernels -/

section Definitions

variable {X : Type*}

/-- The finite block Pick matrix associated with scalar kernels `k, ℓ : X → X → ℂ`, sample nodes
`z : Fin n → X`, and matrix targets `W : Fin n → Matrix (Fin N) (Fin N) ℂ`. -/
def pickMatrix (k ℓ : X → X → ℂ) {n N : ℕ} (z : Fin n → X)
    (W : Fin n → Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin n × Fin N) (Fin n × Fin N) ℂ :=
  Matrix.of fun i j ↦
    ℓ (z i.1) (z j.1) * (1 : Matrix (Fin N) (Fin N) ℂ) i.2 j.2 -
      k (z i.1) (z j.1) * (W i.1 * (W j.1)ᴴ) i.2 j.2

/-- Unfolding formula for `RKHS.pickMatrix`. -/
theorem pickMatrix_def (k ℓ : X → X → ℂ) {n N : ℕ} (z : Fin n → X)
    (W : Fin n → Matrix (Fin N) (Fin N) ℂ) :
    pickMatrix k ℓ z W =
      Matrix.of fun i j ↦
        ℓ (z i.1) (z j.1) * (1 : Matrix (Fin N) (Fin N) ℂ) i.2 j.2 -
          k (z i.1) (z j.1) * (W i.1 * (W j.1)ᴴ) i.2 j.2 := by rfl

/-- Entry formula for `RKHS.pickMatrix`. -/
@[simp, grind =]
theorem pickMatrix_apply (k ℓ : X → X → ℂ) {n N : ℕ} (z : Fin n → X)
    (W : Fin n → Matrix (Fin N) (Fin N) ℂ) (i j : Fin n) (a b : Fin N) :
    pickMatrix k ℓ z W (i, a) (j, b) =
      ℓ (z i) (z j) * (1 : Matrix (Fin N) (Fin N) ℂ) a b -
        k (z i) (z j) * (W i * (W j)ᴴ) a b := by rfl

/-- If `Φ` interpolates `W` at `z`, then `pickMatrix k ℓ z W` is the principal submatrix of
`matrixMultiplierDefect k ℓ Φ` along `Prod.map z id`. -/
theorem pickMatrix_eq_submatrix_matrixMultiplierDefect (k ℓ : X → X → ℂ) {n N : ℕ}
    (z : Fin n → X) (W : Fin n → Matrix (Fin N) (Fin N) ℂ)
    {Φ : X → Matrix (Fin N) (Fin N) ℂ} (hΦ : ∀ i, Φ (z i) = W i) :
    pickMatrix k ℓ z W =
      (matrixMultiplierDefect k ℓ Φ).submatrix (Prod.map z id) (Prod.map z id) := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [hΦ]

/-- A pair `(k, ℓ)` of scalar kernels on `X` is a *complete Pick pair* if `k` and `ℓ` are positive
semidefinite and every finite matrix-valued Pick interpolation problem with positive-semidefinite
Pick matrix admits a contractive multiplier solution `Φ : X → Matrix (Fin N) (Fin N) ℂ`. -/
def IsCompletePickPair (k ℓ : X → X → ℂ) : Prop :=
  Matrix.PosSemidef k ∧ Matrix.PosSemidef ℓ ∧
    ∀ (n N : ℕ) (z : Fin n → X) (W : Fin n → Matrix (Fin N) (Fin N) ℂ),
      (pickMatrix k ℓ z W).PosSemidef →
        ∃ Φ : X → Matrix (Fin N) (Fin N) ℂ,
          (matrixMultiplierDefect k ℓ Φ).PosSemidef ∧ ∀ i : Fin n, Φ (z i) = W i

/-- Definitional characterization of `RKHS.IsCompletePickPair`. -/
@[grind =]
theorem isCompletePickPair_iff {k ℓ : X → X → ℂ} :
    IsCompletePickPair k ℓ ↔
      Matrix.PosSemidef k ∧ Matrix.PosSemidef ℓ ∧
        ∀ (n N : ℕ) (z : Fin n → X) (W : Fin n → Matrix (Fin N) (Fin N) ℂ),
          (pickMatrix k ℓ z W).PosSemidef →
            ∃ Φ : X → Matrix (Fin N) (Fin N) ℂ,
              (matrixMultiplierDefect k ℓ Φ).PosSemidef ∧ ∀ i : Fin n, Φ (z i) = W i :=
  Iff.rfl

/-- `IsCompletePickPair k ℓ` is equivalent to the formulation restricted to positive sample count
`0 < n` and positive matrix size `0 < N`. -/
theorem isCompletePickPair_iff_pos {k ℓ : X → X → ℂ} :
    IsCompletePickPair k ℓ ↔
      Matrix.PosSemidef k ∧ Matrix.PosSemidef ℓ ∧
        ∀ (n N : ℕ), 0 < n → 0 < N → ∀ (z : Fin n → X) (W : Fin n → Matrix (Fin N) (Fin N) ℂ),
          (pickMatrix k ℓ z W).PosSemidef →
            ∃ Φ : X → Matrix (Fin N) (Fin N) ℂ,
              (matrixMultiplierDefect k ℓ Φ).PosSemidef ∧ ∀ i : Fin n, Φ (z i) = W i := by
  refine ⟨fun ⟨hk, hℓ, hcp⟩ ↦ ⟨hk, hℓ, fun n N _ _ ↦ hcp n N⟩, fun ⟨hk, hℓ, hcp⟩ ↦ ⟨hk, hℓ, ?_⟩⟩
  intro n N z W hP
  have hzero (M : ℕ) :
      (matrixMultiplierDefect k ℓ (fun _ : X ↦ (0 : Matrix (Fin M) (Fin M) ℂ))).PosSemidef := by
    rw [posSemidef_matrixMultiplierDefect_iff]
    have heq : multiplierDefectKernel k ℓ
        (fun _ ↦ ((0 : Matrix (Fin M) (Fin M) ℂ).toEuclideanLin.toContinuousLinearMap)) =
        scalarOpKernel ℓ (EuclideanSpace ℂ (Fin M)) := by ext z w v; simp
    exact heq ▸ posSemidef_scalarOpKernel hℓ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ ↦ 0, hzero N, fun i ↦ Fin.elim0 i⟩
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨fun _ ↦ 0, hzero 0, fun i ↦ by ext a b; exact Fin.elim0 a⟩
    · exact hcp n N hn hN z W hP

/-- The left kernel of a complete Pick pair is positive semidefinite. -/
theorem IsCompletePickPair.posSemidef_left {k ℓ : X → X → ℂ} (hcp : IsCompletePickPair k ℓ) :
    Matrix.PosSemidef k := hcp.1

/-- The right kernel of a complete Pick pair is positive semidefinite. -/
theorem IsCompletePickPair.posSemidef_right {k ℓ : X → X → ℂ} (hcp : IsCompletePickPair k ℓ) :
    Matrix.PosSemidef ℓ := hcp.2.1

/-- A scalar kernel `k : X → X → ℂ` is a *complete Pick kernel* if `(k, k)` is a complete Pick
pair. -/
def IsCompletePickKernel (k : X → X → ℂ) : Prop := IsCompletePickPair k k

/-- Unfolding formula for `RKHS.IsCompletePickKernel`. -/
theorem isCompletePickKernel_def (k : X → X → ℂ) :
    IsCompletePickKernel k = IsCompletePickPair k k := by rfl

/-- Characterization of `RKHS.IsCompletePickKernel`. -/
@[grind =]
theorem isCompletePickKernel_iff {k : X → X → ℂ} :
    IsCompletePickKernel k ↔ IsCompletePickPair k k := Iff.rfl

/-- The left and right kernel of a complete Pick kernel is positive semidefinite. -/
theorem IsCompletePickKernel.posSemidef {k : X → X → ℂ} (hk : IsCompletePickKernel k) :
    Matrix.PosSemidef k := (isCompletePickKernel_iff.mp hk).1

/-- A scalar kernel `k : X → X → ℂ` is *irreducible* if `X` is nonempty and cannot be partitioned
into two nonempty disjoint subsets on which `k` vanishes across blocks. -/
def IsIrreducibleKernel (k : X → X → ℂ) : Prop :=
  Nonempty X ∧
    ¬ ∃ (X₁ X₂ : Set X), X₁.Nonempty ∧ X₂.Nonempty ∧ Disjoint X₁ X₂ ∧
      X₁ ∪ X₂ = Set.univ ∧ ∀ z₁ ∈ X₁, ∀ z₂ ∈ X₂, k z₁ z₂ = 0

/-- Definitional characterization of `RKHS.IsIrreducibleKernel`. -/
@[grind =]
theorem isIrreducibleKernel_iff {k : X → X → ℂ} :
    IsIrreducibleKernel k ↔
      Nonempty X ∧
        ¬ ∃ (X₁ X₂ : Set X), X₁.Nonempty ∧ X₂.Nonempty ∧ Disjoint X₁ X₂ ∧
          X₁ ∪ X₂ = Set.univ ∧ ∀ z₁ ∈ X₁, ∀ z₂ ∈ X₂, k z₁ z₂ = 0 :=
  Iff.rfl

/-- An irreducible kernel lives on a nonempty index type. -/
theorem IsIrreducibleKernel.nonempty {k : X → X → ℂ} (hk : IsIrreducibleKernel k) : Nonempty X :=
  (isIrreducibleKernel_iff.mp hk).1

end Definitions

/-! ### 2. Private Matrix and Positivity Utilities -/

section PrivateHelpers

variable {X : Type*}

private lemma posSemidef_re_diag_nonneg {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (x : X) :
    0 ≤ (k x x).re := (RCLike.nonneg_iff.mp (hk.diag_nonneg (i := x))).1

private lemma posSemidef_im_diag_zero {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (x : X) :
    (k x x).im = 0 := (RCLike.nonneg_iff.mp (hk.diag_nonneg (i := x))).2

private lemma posSemidef_diag_eq_ofReal_re {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (x : X) :
    k x x = ((k x x).re : ℂ) := Complex.ext (by simp) (posSemidef_im_diag_zero hk x)

private lemma posSemidef_re_diag_pos {k : X → X → ℂ} (hk : Matrix.PosSemidef k) {x : X}
    (hx : k x x ≠ 0) : 0 < (k x x).re :=
  lt_of_le_of_ne (posSemidef_re_diag_nonneg hk x) fun h0 ↦
    hx (Complex.ext h0.symm (posSemidef_im_diag_zero hk x))

private lemma posSemidef_conj_apply {k : X → X → ℂ} (hk : Matrix.PosSemidef k) (z w : X) :
    conj (k z w) = k w z := by simpa [RCLike.star_def] using hk.isHermitian.apply w z

private lemma conj_matrix_one_apply {N : ℕ} (a b : Fin N) :
    conj ((1 : Matrix (Fin N) (Fin N) ℂ) b a) = (1 : Matrix (Fin N) (Fin N) ℂ) a b := by
  by_cases hab : a = b
  · subst hab; simp
  · simp [Matrix.one_apply_ne hab, Matrix.one_apply_ne (Ne.symm hab)]

private lemma eq_zero_of_mul_conjTranspose_diag_nonpos {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    {c : ℂ} (hc_pos : 0 < c.re) (hc_im : c.im = 0)
    (h : ∀ a : Fin N, 0 ≤ (-(c * (A * Aᴴ) a a)).re) : A = 0 := by
  ext a b; have ha := h a
  have hre : ((A * Aᴴ) a a).re = ∑ r : Fin N, ‖A a r‖ ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.re_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have him : ((A * Aᴴ) a a).im = 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.im_sum]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [Complex.mul_conj, Complex.ofReal_im]
  rw [Complex.neg_re, Complex.mul_re, hc_im, him, mul_zero, sub_zero, hre] at ha
  have hsum : ∑ r : Fin N, ‖A a r‖ ^ 2 ≤ 0 := by
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin N)))
      (f := fun r ↦ ‖A a r‖ ^ 2) (fun r _ ↦ sq_nonneg _)]
  have h0 : ‖A a b‖ ^ 2 = 0 :=
    le_antisymm ((Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖A a r‖)
      (Finset.mem_univ b)).trans hsum) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

private lemma posSemidef_matrix_of_fin_block_diag {n N : ℕ}
    {M : Matrix (Fin n × Fin N) (Fin n × Fin N) ℂ}
    (hdiag : ∀ i j a b, a ≠ b → M (i, a) (j, b) = 0)
    (hblock : ∀ a : Fin N, (Matrix.of fun i j : Fin n ↦ M (i, a) (j, a)).PosSemidef) :
    M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun x ↦ ?_⟩
  · ext ⟨i, a⟩ ⟨j, b⟩; rw [Matrix.conjTranspose_apply]
    by_cases hab : a = b
    · subst hab; simpa using (hblock a).isHermitian.apply i j
    · rw [hdiag j i b a (Ne.symm hab), hdiag i j a b hab, star_zero]
  · have hsum : star x ⬝ᵥ M *ᵥ x = ∑ a : Fin N, star (fun i ↦ x (i, a)) ⬝ᵥ
        (Matrix.of fun i j : Fin n ↦ M (i, a) (j, a)) *ᵥ (fun i ↦ x (i, a)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦
        congrArg (star (x (i, a)) * ·) <| Finset.sum_congr rfl fun j _ ↦ Finset.sum_eq_single a
          (fun b _ hba ↦ by rw [hdiag i j a b (Ne.symm hba), zero_mul])
          (fun ha ↦ absurd (Finset.mem_univ a) ha)
    exact hsum ▸ Finset.sum_nonneg fun a _ ↦ (hblock a).dotProduct_mulVec_nonneg _

private lemma zeroKernel_empty {k : X → X → ℂ} (hk : Matrix.PosSemidef k) :
    zeroKernel k hk ∅ = k := by
  let : Fact (TauCeti.positiveDefiniteKernelOperator k).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hk⟩
  let e : zeroSubmodule hk.KolmogorovSpace ∅ ≃ₗᵢ[ℂ] hk.KolmogorovSpace :=
    { toFun := fun f ↦ f.val,
      invFun := fun f ↦ ⟨f, mem_zeroSubmodule_iff.mpr fun _ h ↦ h.elim⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := fun _ ↦ rfl }
  have hker : kernel (zeroSubmodule hk.KolmogorovSpace ∅) = kernel hk.KolmogorovSpace :=
    (exists_linearIsometryEquiv_coe_eq_iff_kernel_eq
      (H₁ := zeroSubmodule hk.KolmogorovSpace ∅) (H₂ := hk.KolmogorovSpace)).mp
      ⟨e, fun _ _ ↦ rfl⟩
  ext a b; rw [zeroKernel_def]
  have hev : (kernel (zeroSubmodule hk.KolmogorovSpace ∅) a b) 1 =
      (kernel hk.KolmogorovSpace a b) 1 :=
    congrArg (fun M : Matrix X X (ℂ →L[ℂ] ℂ) ↦ M a b 1) hker
  rw [hev, OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply, mul_one]

end PrivateHelpers

/-! ### 3. Shimorin's Necessary Condition -/

section ShimorinNecessary

variable {X : Type*}

private lemma exists_fin_posSemidef_mul_of_isCompletePickPair {k ℓ : X → X → ℂ}
    (hcp : IsCompletePickPair k ℓ) (hk_diag : ∀ x, k x x ≠ 0) :
    ∀ (m : ℕ) (z : Fin m → X),
      ∃ g : Matrix (Fin m) (Fin m) ℂ,
        g.PosSemidef ∧ ∀ i j : Fin m, ℓ (z i) (z j) = k (z i) (z j) * g i j := by
  intro m; induction m with
  | zero => intro z; exact ⟨0, Matrix.PosSemidef.zero, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    intro z
    obtain ⟨gm, hgm_psd, hgm_eq⟩ := ih (z ∘ Fin.castSucc)
    obtain ⟨V, hV⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hgm_psd
    let W : Fin m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun i ↦ Matrix.of fun a r ↦
      if a = 0 then if h : r.val < m then star (V ⟨r.val, h⟩ i) else 0 else 0
    have hWW (i j : Fin m) (a b : Fin (m + 1)) :
        (W i * (W j)ᴴ) a b = if a = 0 ∧ b = 0 then gm i j else 0 := by
      by_cases hab : a = 0 ∧ b = 0
      · rcases hab with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply, W,
          Matrix.of_apply, ↓reduceIte, Fin.sum_univ_castSucc]
        have hlast :
            (if h : (Fin.last m).val < m then star (V ⟨(Fin.last m).val, h⟩ i) else 0) *
              star (if h : (Fin.last m).val < m then
                star (V ⟨(Fin.last m).val, h⟩ j) else 0) = 0 := by
          simp
        rw [hlast, add_zero, hV, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun r _ ↦ by
          simp [Fin.val_castSucc, r.isLt, Matrix.conjTranspose_apply]
      · simp only [hab, ↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply, W,
          Matrix.of_apply]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases ha : a = 0
        · have hb : b ≠ 0 := fun hb ↦ hab ⟨ha, hb⟩; simp [hb]
        · simp [ha]
    have hP_psd : (pickMatrix k ℓ (z ∘ Fin.castSucc) W).PosSemidef := by
      refine posSemidef_matrix_of_fin_block_diag (fun i j a b hab ↦ ?_) (fun a ↦ ?_)
      · have hnot : ¬ (a = 0 ∧ b = 0) := fun h ↦ hab (h.1.trans h.2.symm)
        simp [pickMatrix_apply, Matrix.one_apply_ne hab, hWW i j a b, hnot]
      · by_cases ha : a = 0
        · subst ha
          have hzero : (Matrix.of fun i j : Fin m ↦
              pickMatrix k ℓ (z ∘ Fin.castSucc) W (i, 0) (j, 0)) = 0 := by
            ext i j; have h := hgm_eq i j; simp only [Function.comp_apply] at h
            simp [pickMatrix_apply, hWW, h]
          exact hzero ▸ Matrix.PosSemidef.zero
        · have heq : (Matrix.of fun i j : Fin m ↦
              pickMatrix k ℓ (z ∘ Fin.castSucc) W (i, a) (j, a)) =
              Matrix.submatrix (Matrix.of ℓ) (z ∘ Fin.castSucc) (z ∘ Fin.castSucc) := by
            ext i j; simp [pickMatrix_apply, hWW, ha]
          exact heq ▸ hcp.2.1.submatrix (z ∘ Fin.castSucc)
    obtain ⟨Φ, hΦ_psd, hΦ_int⟩ := hcp.2.2 m (m + 1) (z ∘ Fin.castSucc) W hP_psd
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.of fun i j ↦ matrixMultiplierDefect k ℓ Φ (z i, 0) (z j, 0)
    have hM_psd : M.PosSemidef := by
      have heq : M = (matrixMultiplierDefect k ℓ Φ).submatrix (fun i : Fin (m + 1) ↦ (z i, 0))
          (fun i : Fin (m + 1) ↦ (z i, 0)) := by ext i j; rfl
      exact heq ▸ hΦ_psd.submatrix _
    have hM_diag_cast (i : Fin m) : M i.castSucc i.castSucc = 0 := by
      have hWWi : (W i * (W i)ᴴ) 0 0 = gm i i := by simp [hWW]
      have hΦi : Φ (z i.castSucc) = W i := hΦ_int i
      have hgm : ℓ (z i.castSucc) (z i.castSucc) = k (z i.castSucc) (z i.castSucc) * gm i i :=
        hgm_eq i i
      simp [M, hΦi, hWWi, hgm]
    have hM_zero (i j : Fin (m + 1)) (h : i ≠ Fin.last m ∨ j ≠ Fin.last m) : M i j = 0 := by
      rcases h with hi | hj
      · obtain ⟨i₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
        exact hM_psd.eq_zero_of_apply_self_eq_zero_left (hM_diag_cast i₀)
      · obtain ⟨j₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
        exact hM_psd.eq_zero_of_apply_self_eq_zero_right (hM_diag_cast j₀)
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun r j ↦ star (Φ (z j) 0 r)
    let c : ℂ := M (Fin.last m) (Fin.last m) / k (z (Fin.last m)) (z (Fin.last m))
    have hc_nonneg : 0 ≤ c := by
      have hc_eq : c = (((M (Fin.last m) (Fin.last m)).re /
          (k (z (Fin.last m)) (z (Fin.last m))).re : ℝ) : ℂ) := by
        dsimp only [c]
        rw [posSemidef_diag_eq_ofReal_re hM_psd, posSemidef_diag_eq_ofReal_re hcp.1]
        push_cast; rfl
      have hdiv :
          0 ≤ (M (Fin.last m) (Fin.last m)).re / (k (z (Fin.last m)) (z (Fin.last m))).re :=
        div_nonneg (posSemidef_re_diag_nonneg hM_psd (Fin.last m))
          (posSemidef_re_diag_pos hcp.1 (hk_diag (z (Fin.last m)))).le
      rw [hc_eq, RCLike.nonneg_iff]; exact ⟨by simpa using hdiv, by simp⟩
    let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.diagonal fun i ↦ if i = Fin.last m then c else 0
    have hD_psd : D.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by
      split_ifs; exacts [hc_nonneg, le_refl 0]
    refine ⟨Uᴴ * U + D, (Matrix.posSemidef_conjTranspose_mul_self U).add hD_psd, fun i j ↦ ?_⟩
    have hUU : (Uᴴ * U) i j = (Φ (z i) * (Φ (z j))ᴴ) 0 0 := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, U]
    have hM_def : M i j = ℓ (z i) (z j) - k (z i) (z j) * (Φ (z i) * (Φ (z j))ᴴ) 0 0 := by simp [M]
    by_cases hij : i = Fin.last m ∧ j = Fin.last m
    · rcases hij with ⟨rfl, rfl⟩
      simp only [Matrix.add_apply, hUU, D, Matrix.diagonal_apply_eq, ↓reduceIte, c, mul_add]
      rw [mul_div_cancel₀ _ (hk_diag (z (Fin.last m))), hM_def]; ring
    · have hD0 : D i j = 0 := by
        by_cases h : i = j
        · subst h; have hi : i ≠ Fin.last m := fun hi ↦ hij ⟨hi, hi⟩; simp [D, hi]
        · simp [D, Matrix.diagonal_apply_ne _ h]
      have hM0 : M i j = 0 := hM_zero i j (not_and_or.mp hij)
      simp only [Matrix.add_apply, hUU, hD0, add_zero]; rw [hM_def] at hM0; exact sub_eq_zero.mp hM0

/-- **Shimorin's necessary condition**: if `(k, ℓ)` is a complete Pick pair on `X` and `k x x ≠ 0`
for all `x : X`, then there exists a positive-semidefinite scalar kernel `g : X → X → ℂ` such that
`ℓ z w = k z w * g z w` for all `z, w : X`. -/
theorem exists_posSemidef_mul_of_isCompletePickPair {k ℓ : X → X → ℂ}
    (hcp : IsCompletePickPair k ℓ) (hk_diag : ∀ x, k x x ≠ 0) :
    ∃ g : X → X → ℂ, Matrix.PosSemidef g ∧ ∀ z w : X, ℓ z w = k z w * g z w := by
  classical
  have hfin (F : Finset X) :
      ∃ G : X × X → ℂ,
        (∀ x ∈ F, ∀ y ∈ F, ℓ x y = k x y * G (x, y)) ∧
        (Matrix.of fun i j : F ↦ G (i.val, j.val)).PosSemidef ∧
        (∀ p : X × X,
          ‖G p‖ ≤ √((ℓ p.1 p.1).re / (k p.1 p.1).re) * √((ℓ p.2 p.2).re / (k p.2 p.2).re)) := by
    let e : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
    obtain ⟨g, hg_psd, hg_eq⟩ :=
      exists_fin_posSemidef_mul_of_isCompletePickPair hcp hk_diag
        (Fintype.card F) (fun i ↦ (e i).val)
    let G : X × X → ℂ := fun p ↦
      if h : p.1 ∈ F ∧ p.2 ∈ F then g (e.symm ⟨p.1, h.1⟩) (e.symm ⟨p.2, h.2⟩) else 0
    have hG_eq (x : X) (hx : x ∈ F) (y : X) (hy : y ∈ F) : ℓ x y = k x y * G (x, y) := by
      have h := hg_eq (e.symm ⟨x, hx⟩) (e.symm ⟨y, hy⟩)
      simp only [Equiv.apply_symm_apply] at h; simpa only [G, hx, hy, and_self, ↓reduceDIte] using h
    have hG_psd : (Matrix.of fun i j : F ↦ G (i.val, j.val)).PosSemidef := by
      have heq : (Matrix.of fun i j : F ↦ G (i.val, j.val)) = g.submatrix e.symm e.symm := by
        ext i j; simp [G]
      exact heq ▸ hg_psd.submatrix e.symm
    have hG_diag (x : X) (hx : x ∈ F) : (G (x, x)).re = (ℓ x x).re / (k x x).re := by
      have hk_pos := posSemidef_re_diag_pos hcp.1 (hk_diag x)
      have hG_im : (G (x, x)).im = 0 := by simpa using posSemidef_im_diag_zero hG_psd ⟨x, hx⟩
      have hre := congrArg Complex.re (hG_eq x hx x hx)
      rw [Complex.mul_re, posSemidef_im_diag_zero hcp.1 x, hG_im, mul_zero, sub_zero] at hre
      exact (eq_div_iff hk_pos.ne').mpr (by linarith)
    refine ⟨G, hG_eq, hG_psd, fun ⟨x, y⟩ ↦ ?_⟩
    by_cases hxy : x ∈ F ∧ y ∈ F
    · rcases hxy with ⟨hx, hy⟩
      have hcs : ‖G (x, y)‖ ^ 2 ≤ (G (x, x)).re * (G (y, y)).re := by
        simpa [RCLike.normSq_eq_def'] using hG_psd.normSq_le ⟨x, hx⟩ ⟨y, hy⟩
      rw [hG_diag x hx, hG_diag y hy] at hcs
      have hrx : 0 ≤ (ℓ x x).re / (k x x).re :=
        div_nonneg (posSemidef_re_diag_nonneg hcp.2.1 x)
          (posSemidef_re_diag_pos hcp.1 (hk_diag x)).le
      have hry : 0 ≤ (ℓ y y).re / (k y y).re :=
        div_nonneg (posSemidef_re_diag_nonneg hcp.2.1 y)
          (posSemidef_re_diag_pos hcp.1 (hk_diag y)).le
      have hsq : ‖G (x, y)‖ ^ 2 ≤
          (√((ℓ x x).re / (k x x).re) * √((ℓ y y).re / (k y y).re)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hrx, Real.sq_sqrt hry]; exact hcs
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hsq
    · simp only [G, hxy, ↓reduceDIte, norm_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  choose G hG_eq hG_psd hG_bound using hfin
  let R : X × X → ℝ := fun p ↦
    √((ℓ p.1 p.1).re / (k p.1 p.1).re) * √((ℓ p.2 p.2).re / (k p.2 p.2).re)
  let Kset : Set (X × X → ℂ) := Set.univ.pi fun p ↦ Metric.closedBall (0 : ℂ) (R p)
  have hK_compact : IsCompact Kset := isCompact_univ_pi fun p ↦ isCompact_closedBall 0 (R p)
  have hmap_le : Filter.map G Filter.atTop ≤ Filter.principal Kset := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall fun F p _ ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right, R] using hG_bound F p
  obtain ⟨g0, _, hg0_clust⟩ := hK_compact.exists_clusterPt hmap_le
  let l : Filter (Finset X) := Filter.atTop ⊓ Filter.comap G (nhds g0)
  have : l.NeBot := Filter.neBot_inf_comap_iff_map.mpr (by rw [inf_comm]; exact hg0_clust)
  have hlim (z w : X) : Filter.Tendsto (fun F ↦ G F (z, w)) l (nhds (g0 (z, w))) :=
    (continuous_apply (z, w)).continuousAt.tendsto.comp
      (Filter.tendsto_comap.mono_left inf_le_right)
  refine ⟨fun z w ↦ g0 (z, w), ?_, fun z w ↦ ?_⟩
  · refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr ⟨fun a b ↦ ?_, fun {ι} _ v c ↦ ?_⟩
    · have hev : ∀ᶠ F in l, star (G F (a, b)) = G F (b, a) :=
        Filter.mem_inf_of_left <|
          (Filter.eventually_ge_atTop ({a, b} : Finset X)).mono fun F hF ↦ by
            simpa using (hG_psd F).isHermitian.apply ⟨b, hF (by simp)⟩ ⟨a, hF (by simp)⟩
      exact tendsto_nhds_unique (((hlim a b).star).congr' hev) (hlim b a)
    · have hsum_tendsto :
          Filter.Tendsto (fun F ↦ ∑ i : ι, ∑ j : ι, star (c i) * G F (v i, v j) * c j) l
            (nhds (∑ i : ι, ∑ j : ι, star (c i) * g0 (v i, v j) * c j)) := by
        have ht1 (i j : ι) : Filter.Tendsto (fun F ↦ star (c i) * G F (v i, v j) * c j) l
            (nhds (star (c i) * g0 (v i, v j) * c j)) :=
          (tendsto_const_nhds.mul (hlim (v i) (v j))).mul tendsto_const_nhds
        have ht2 (S : Finset (ι × ι)) :
            Filter.Tendsto
              (fun F ↦ ∑ p ∈ S, star (c p.1) * G F (v p.1, v p.2) * c p.2) l
              (nhds (∑ p ∈ S, star (c p.1) * g0 (v p.1, v p.2) * c p.2)) := by
          induction S using Finset.induction_on with
          | empty => simp
          | @insert p S hp ih =>
            simp only [Finset.sum_insert hp]
            exact (ht1 p.1 p.2).add ih
        simpa only [Fintype.sum_prod_type] using ht2 Finset.univ
      have hev_nonneg :
          ∀ᶠ F in l, 0 ≤ ∑ i : ι, ∑ j : ι, star (c i) * G F (v i, v j) * c j :=
        Filter.mem_inf_of_left <|
          (Filter.eventually_ge_atTop (Finset.univ.image v)).mono fun F hF ↦ by
            have hv (i : ι) : v i ∈ F := hF (Finset.mem_image_of_mem v (Finset.mem_univ i))
            simpa only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Matrix.of_apply,
              Pi.star_apply, Finset.mul_sum, mul_assoc] using
              ((hG_psd F).submatrix (fun i : ι ↦ (⟨v i, hv i⟩ : F))).dotProduct_mulVec_nonneg c
      have hre : 0 ≤ (∑ i : ι, ∑ j : ι, star (c i) * g0 (v i, v j) * c j).re :=
        ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hsum_tendsto)
          (hev_nonneg.mono fun _ h ↦ (RCLike.nonneg_iff.mp h).1)
      have him : (∑ i : ι, ∑ j : ι, star (c i) * g0 (v i, v j) * c j).im = 0 :=
        tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hsum_tendsto)
          (tendsto_const_nhds.congr' (hev_nonneg.mono fun _ h ↦ (RCLike.nonneg_iff.mp h).2.symm))
      exact RCLike.nonneg_iff.mpr ⟨hre, him⟩
  · have hev : ∀ᶠ F in l, k z w * G F (z, w) = ℓ z w :=
      Filter.mem_inf_of_left <| (Filter.eventually_ge_atTop ({z, w} : Finset X)).mono fun F hF ↦
        (hG_eq F z (hF (by simp)) w (hF (by simp))).symm
    exact (tendsto_nhds_unique (tendsto_const_nhds.mul (hlim z w))
      (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))).symm

end ShimorinNecessary

/-! ### 4. Schur-Complement Preservation -/

section SchurPreservation

variable {X : Type*}

private lemma posSemidef_schur_block_of_pickMatrix {k ℓ : X → X → ℂ}
    (hℓ : Matrix.PosSemidef ℓ) {w : X} (hw : ℓ w w ≠ 0)
    {n N : ℕ} {z : Fin n → X} {W : Fin n → Matrix (Fin N) (Fin N) ℂ}
    (hP : (pickMatrix k (schurKernel ℓ w) z W).PosSemidef) :
    (pickMatrix k ℓ (Fin.cons w z) (Fin.cons 0 W)).PosSemidef := by
  have hℓ_pos := posSemidef_re_diag_pos hℓ hw
  have hconj (a b : X) : conj (ℓ a b) = ℓ b a := posSemidef_conj_apply hℓ a b
  let equiv : (Fin (n + 1) × Fin N) ≃ (Fin N ⊕ (Fin n × Fin N)) :=
    { toFun := fun p ↦ Fin.cases (Sum.inl p.2) (fun i ↦ Sum.inr (i, p.2)) p.1
      invFun := Sum.elim (fun a ↦ (0, a)) (fun q ↦ (q.1.succ, q.2))
      left_inv := fun ⟨i, a⟩ ↦ by cases i using Fin.cases <;> rfl
      right_inv := fun s ↦ by rcases s with a | ⟨i, a⟩ <;> rfl }
  let D₀ : Matrix (Fin N) (Fin N) ℂ := ℓ w w • (1 : Matrix (Fin N) (Fin N) ℂ)
  let B : Matrix (Fin n × Fin N) (Fin N) ℂ :=
    Matrix.of fun p b ↦ (ℓ (z p.1) w / ℓ w w) * (1 : Matrix (Fin N) (Fin N) ℂ) p.2 b
  let S : Matrix (Fin n × Fin N) (Fin n × Fin N) ℂ := pickMatrix k (schurKernel ℓ w) z W
  let L : Matrix (Fin N ⊕ (Fin n × Fin N)) (Fin N ⊕ (Fin n × Fin N)) ℂ := Matrix.fromBlocks 1 0 B 1
  let M : Matrix (Fin N ⊕ (Fin n × Fin N)) (Fin N ⊕ (Fin n × Fin N)) ℂ :=
    Matrix.fromBlocks D₀ 0 0 S
  have hD₀_psd : D₀.PosSemidef := by
    have hnonneg : 0 ≤ ℓ w w := by
      rw [posSemidef_diag_eq_ofReal_re hℓ w, RCLike.nonneg_iff]
      exact ⟨by simpa using hℓ_pos.le, by simp⟩
    have heq : D₀ = Matrix.diagonal (fun _ : Fin N ↦ ℓ w w) := by
      ext a b; by_cases h : a = b <;> simp [D₀, h]
    exact heq ▸ Matrix.PosSemidef.diagonal fun _ ↦ hnonneg
  have hM_psd : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun x ↦ ?_⟩
    · ext (a | p) (b | q)
      · exact hD₀_psd.isHermitian.apply a b
      · simp [M]
      · simp [M]
      · exact hP.isHermitian.apply p q
    · have hsum : star x ⬝ᵥ M *ᵥ x =
          star (x ∘ Sum.inl) ⬝ᵥ D₀ *ᵥ (x ∘ Sum.inl) +
            star (x ∘ Sum.inr) ⬝ᵥ S *ᵥ (x ∘ Sum.inr) := by
        simp [dotProduct, Matrix.mulVec, M, Fintype.sum_sum_type]
      rw [hsum]
      exact add_nonneg (hD₀_psd.dotProduct_mulVec_nonneg _) (hP.dotProduct_mulVec_nonneg _)
  have hLML : (L * M * Lᴴ).submatrix equiv equiv =
      pickMatrix k ℓ (Fin.cons w z) (Fin.cons 0 W) := by
    have hmul : L * M * Lᴴ = Matrix.fromBlocks D₀ (D₀ * Bᴴ) (B * D₀) (B * D₀ * Bᴴ + S) := by
      simp only [L, M, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
        Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
    have hBD (p : Fin n × Fin N) (b : Fin N) :
        (B * D₀) p b = ℓ (z p.1) w * (1 : Matrix (Fin N) (Fin N) ℂ) p.2 b := by
      rw [Matrix.mul_apply, Finset.sum_eq_single p.2]
      · simp only [B, D₀, Matrix.of_apply, Matrix.one_apply_eq, mul_one, Matrix.smul_apply,
          smul_eq_mul]; rw [← mul_assoc, div_mul_cancel₀ _ hw]
      · intro x _ hx; simp [B, Matrix.one_apply_ne (Ne.symm hx)]
      · intro hp; exact absurd (Finset.mem_univ p.2) hp
    have hDB (a : Fin N) (q : Fin n × Fin N) :
        (D₀ * Bᴴ) a q = ℓ w (z q.1) * (1 : Matrix (Fin N) (Fin N) ℂ) a q.2 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · simp only [D₀, B, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_mul, map_div₀, hconj,
          conj_matrix_one_apply]
        calc ℓ w w * (ℓ w (z q.1) / ℓ w w * (1 : Matrix (Fin N) (Fin N) ℂ) a q.2)
            = (ℓ w w * (ℓ w (z q.1) / ℓ w w)) * (1 : Matrix (Fin N) (Fin N) ℂ) a q.2 := by ring
          _ = ℓ w (z q.1) * (1 : Matrix (Fin N) (Fin N) ℂ) a q.2 := by
              rw [mul_div_cancel₀ _ hw]
      · intro x _ hx; simp [D₀, Matrix.one_apply_ne (Ne.symm hx)]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hBDB (p q : Fin n × Fin N) :
        (B * D₀ * Bᴴ) p q =
          ℓ (z p.1) w * ℓ w (z q.1) / ℓ w w * (1 : Matrix (Fin N) (Fin N) ℂ) p.2 q.2 := by
      rw [Matrix.mul_apply]; simp_rw [hBD]
      rw [Finset.sum_eq_single p.2]
      · simp only [Matrix.one_apply_eq, mul_one, Matrix.conjTranspose_apply, B, Matrix.of_apply,
          RCLike.star_def, map_mul, map_div₀, hconj, conj_matrix_one_apply]; ring
      · intro x _ hx; simp [Matrix.one_apply_ne (Ne.symm hx)]
      · intro hp; exact absurd (Finset.mem_univ p.2) hp
    rw [hmul]; ext ⟨i, a⟩ ⟨j, b⟩
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [equiv, D₀]
    · simp [equiv, hDB]
    · simp [equiv, hBD]
    · simp only [Matrix.submatrix_apply, equiv, Equiv.coe_fn_mk, Fin.cases_succ,
        Matrix.fromBlocks_apply₂₂, Matrix.add_apply, hBDB, S, pickMatrix_apply, schurKernel_apply,
        Fin.cons_succ]
      ring
  exact hLML ▸ (hM_psd.mul_mul_conjTranspose_same L).submatrix equiv

private lemma posSemidef_matrixMultiplierDefect_schurKernel {k ℓ : X → X → ℂ} {N : ℕ}
    (hℓ : Matrix.PosSemidef ℓ) {w : X} (hw : ℓ w w ≠ 0)
    {Φ : X → Matrix (Fin N) (Fin N) ℂ}
    (hΦ : (matrixMultiplierDefect k ℓ Φ).PosSemidef) (hΦw : Φ w = 0) :
    (matrixMultiplierDefect k (schurKernel ℓ w) Φ).PosSemidef := by
  classical
  have hconj (a b : X) : conj (ℓ a b) = ℓ b a := posSemidef_conj_apply hℓ a b
  refine Matrix.posSemidef_iff_submatrix_finset.mpr fun s ↦ ?_
  let S : Finset X := s.image Prod.fst
  let n := Fintype.card S
  let e : Fin n ≃ S := (Fintype.equivFin S).symm
  let z : Fin n → X := fun i ↦ (e i).val
  let B : Matrix (Fin n × Fin N) (Fin N) ℂ :=
    Matrix.of fun p b ↦ ℓ (z p.1) w * (1 : Matrix (Fin N) (Fin N) ℂ) p.2 b
  let D : Matrix (Fin N) (Fin N) ℂ := ℓ w w • (1 : Matrix (Fin N) (Fin N) ℂ)
  let A : Matrix (Fin n × Fin N) (Fin n × Fin N) ℂ :=
    Matrix.of fun p q ↦ matrixMultiplierDefect k ℓ Φ (z p.1, p.2) (z q.1, q.2)
  have hblock :
      Matrix.fromBlocks A B Bᴴ D =
        (matrixMultiplierDefect k ℓ Φ).submatrix
          (Sum.elim (fun p : Fin n × Fin N ↦ (z p.1, p.2)) (fun b : Fin N ↦ (w, b)))
          (Sum.elim (fun p : Fin n × Fin N ↦ (z p.1, p.2)) (fun b : Fin N ↦ (w, b))) := by
    ext (⟨i, a⟩ | a) (⟨j, b⟩ | b)
    · simp [A]
    · simp [B, hΦw]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, B, Matrix.of_apply,
        Matrix.submatrix_apply, Sum.elim_inr, Sum.elim_inl, matrixMultiplierDefect_apply, hΦw,
        Matrix.zero_mul, Matrix.zero_apply, mul_zero, sub_zero, RCLike.star_def, map_mul, hconj,
        conj_matrix_one_apply]
    · simp [D, hΦw]
  let P : Matrix (Fin N) (Fin N) ℂ := (ℓ w w)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hP_herm : P.IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, P, Matrix.smul_apply, smul_eq_mul, RCLike.star_def,
      map_mul, map_inv₀, hconj, conj_matrix_one_apply]
  have hPDP : P * D * P = P := by
    ext a b
    simp only [P, D, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul]
  have hschur_psd : (A - B * P * Bᴴ).PosSemidef :=
    (hblock ▸ hΦ.submatrix _).schur_complement₂₂ hP_herm hPDP
  have hschur_eq :
      A - B * P * Bᴴ =
        Matrix.of fun p q : Fin n × Fin N ↦
          matrixMultiplierDefect k (schurKernel ℓ w) Φ (z p.1, p.2) (z q.1, q.2) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have hBPB : (B * P * Bᴴ) (i, a) (j, b) =
        ℓ (z i) w * ℓ w (z j) / ℓ w w * (1 : Matrix (Fin N) (Fin N) ℂ) a b := by
      have hBP (x : Fin N) : (B * P) (i, a) x =
          ℓ (z i) w * (ℓ w w)⁻¹ * (1 : Matrix (Fin N) (Fin N) ℂ) a x := by
        rw [Matrix.mul_apply, Finset.sum_eq_single a]
        · simp [B, P, mul_assoc]
        · intro y _ hya; simp [B, Matrix.one_apply_ne (Ne.symm hya)]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [Matrix.mul_apply]; simp_rw [hBP]
      rw [Finset.sum_eq_single a]
      · simp only [Matrix.one_apply_eq, mul_one, Matrix.conjTranspose_apply, B, Matrix.of_apply,
          RCLike.star_def, map_mul, hconj, conj_matrix_one_apply, div_eq_mul_inv]; ring
      · intro x _ hxa; simp [Matrix.one_apply_ne (Ne.symm hxa)]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [Matrix.sub_apply, hBPB]
    simp only [A, Matrix.of_apply, matrixMultiplierDefect_apply, schurKernel_apply]; ring
  rw [hschur_eq] at hschur_psd
  have hsub :
      (matrixMultiplierDefect k (schurKernel ℓ w) Φ).submatrix (↑) (↑) =
        (Matrix.of fun p q : Fin n × Fin N ↦
            matrixMultiplierDefect k (schurKernel ℓ w) Φ (z p.1, p.2) (z q.1, q.2)).submatrix
          (fun p : s ↦
            (e.symm ⟨p.val.1, Finset.mem_image.mpr ⟨p.val, p.property, rfl⟩⟩, p.val.2))
          (fun p : s ↦
            (e.symm ⟨p.val.1, Finset.mem_image.mpr ⟨p.val, p.property, rfl⟩⟩, p.val.2)) := by
    ext ⟨⟨x, a⟩, hx⟩ ⟨⟨y, b⟩, hy⟩; simp [z]
  exact hsub ▸ hschur_psd.submatrix _

private lemma isCompletePickPair_schurKernel {k ℓ : X → X → ℂ} (hcp : IsCompletePickPair k ℓ)
    (hk_diag : ∀ x, k x x ≠ 0) {w : X} (hw : ℓ w w ≠ 0) :
    IsCompletePickPair k (schurKernel ℓ w) := by
  classical
  refine ⟨hcp.1, posSemidef_schurKernel hcp.2.1 hw, fun n N z W hP ↦ ?_⟩
  have hWz_zero (i : Fin n) (hi : z i = w) : W i = 0 :=
    eq_zero_of_mul_conjTranspose_diag_nonpos (posSemidef_re_diag_pos hcp.1 (hk_diag w))
      (posSemidef_im_diag_zero hcp.1 w) fun a ↦ by
        have hdiag := posSemidef_re_diag_nonneg hP (i, a)
        have hschur0 : schurKernel ℓ w w w = 0 := by simp [schurKernel_apply]
        simpa only [pickMatrix_apply, hi, hschur0, zero_mul, zero_sub] using hdiag
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ z i ≠ w
  let m := Fintype.card I
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  let zI : Fin m → X := fun j ↦ z (e j).val
  let WI : Fin m → Matrix (Fin N) (Fin N) ℂ := fun j ↦ W (e j).val
  have hPI : (pickMatrix k (schurKernel ℓ w) zI WI).PosSemidef := by
    have heq :
        pickMatrix k (schurKernel ℓ w) zI WI =
          (pickMatrix k (schurKernel ℓ w) z W).submatrix
            (fun p : Fin m × Fin N ↦ ((e p.1).val, p.2))
            (fun p : Fin m × Fin N ↦ ((e p.1).val, p.2)) := by ext ⟨i, a⟩ ⟨j, b⟩; rfl
    exact heq ▸ hP.submatrix _
  obtain ⟨Φ, hΦ_psd, hΦ_int⟩ := hcp.2.2 (m + 1) N (Fin.cons w zI) (Fin.cons 0 WI)
    (posSemidef_schur_block_of_pickMatrix hcp.2.1 hw hPI)
  have hΦw : Φ w = 0 := by simpa using hΦ_int 0
  refine ⟨Φ, posSemidef_matrixMultiplierDefect_schurKernel hcp.2.1 hw hΦ_psd hΦw, fun i ↦ ?_⟩
  by_cases hi : z i = w
  · rw [hi, hΦw, hWz_zero i hi]
  · have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    simpa [zI, WI] using hΦ_int (e.symm ⟨i, hiI⟩).succ

private lemma isCompletePickPair_zeroKernel_singleton {k ℓ : X → X → ℂ}
    (hcp : IsCompletePickPair k ℓ) (hk_diag : ∀ x, k x x ≠ 0) (w : X) :
    IsCompletePickPair k (zeroKernel ℓ hcp.posSemidef_right {w}) := by
  by_cases hw : ℓ w w = 0
  · have hins := zeroKernel_insert_of_eq_zero hcp.posSemidef_right ∅ (z := w)
      (by rw [zeroKernel_empty]; exact hw)
    rw [zeroKernel_empty, ← Set.singleton_def w] at hins
    exact hins.symm ▸ hcp
  · rw [zeroKernel_singleton hcp.posSemidef_right hw]
    exact isCompletePickPair_schurKernel hcp hk_diag hw

private lemma isCompletePickPair_zeroKernel_of_finite {k ℓ : X → X → ℂ}
    (hcp : IsCompletePickPair k ℓ) (hk_diag : ∀ x, k x x ≠ 0) {Y : Set X} (hY : Y.Finite) :
    IsCompletePickPair k (zeroKernel ℓ hcp.posSemidef_right Y) := by
  classical
  obtain ⟨S, rfl⟩ := hY.exists_finset_coe
  have hS : ∀ T : Finset X, IsCompletePickPair k (zeroKernel ℓ hcp.posSemidef_right (T : Set X)) :=
    fun T ↦ by
      induction T using Finset.induction_on with
      | empty => simpa [Finset.coe_empty, zeroKernel_empty] using hcp
      | @insert w T _ ih =>
        rw [Finset.coe_insert, zeroKernel_insert]
        split_ifs with hw
        · exact ih
        · exact isCompletePickPair_schurKernel ih hk_diag hw
  exact hS S

private lemma exists_posSemidef_mul_zeroKernel_of_isCompletePickPair {k ℓ : X → X → ℂ}
    (hcp : IsCompletePickPair k ℓ) (hk_diag : ∀ x, k x x ≠ 0) {Y : Set X} (hY : Y.Finite) :
    ∃ g : X → X → ℂ, Matrix.PosSemidef g ∧
      ∀ z w : X, zeroKernel ℓ hcp.posSemidef_right Y z w = k z w * g z w :=
  exists_posSemidef_mul_of_isCompletePickPair
    (isCompletePickPair_zeroKernel_of_finite hcp hk_diag hY) hk_diag

/-- **Agler–McCarthy finite zero-set factorization**: if `s` is a complete Pick kernel on `X`
with `∀ x, s x x ≠ 0`, then for every finite subset `Y : Set X` there exists a
positive-semidefinite scalar kernel `g : X → X → ℂ` such that
`zeroKernel s hs.posSemidef Y z w = s z w * g z w` for all `z, w : X`. -/
theorem exists_posSemidef_mul_zeroKernel_of_isCompletePickKernel {s : X → X → ℂ}
    (hs : IsCompletePickKernel s) (hs_diag : ∀ x, s x x ≠ 0) {Y : Set X} (hY : Y.Finite) :
    ∃ g : X → X → ℂ, Matrix.PosSemidef g ∧
      ∀ z w : X, zeroKernel s hs.posSemidef Y z w = s z w * g z w :=
  exists_posSemidef_mul_zeroKernel_of_isCompletePickPair
    (isCompletePickKernel_iff.mp hs) hs_diag hY

end SchurPreservation

/-! ### 5. Transitivity of Nonvanishing and Irreducible Block Decomposition -/

section ZeroPatternAndSplitting

variable {X : Type*}

private lemma zero_restrictions_of_isCompletePickPair {k ℓ : X → X → ℂ}
    (hcp : IsCompletePickPair k ℓ) (hk_diag : ∀ x, k x x ≠ 0) (hℓ_diag : ∀ x, ℓ x x ≠ 0)
    {z w v : X} (hkzw : k z w = 0) :
    ℓ z w = 0 ∧ ((ℓ z v = 0 ∧ ℓ w v = 0) ∨ (k z v = 0 ∨ k w v = 0)) := by
  obtain ⟨g, _, hg_eq⟩ := exists_posSemidef_mul_of_isCompletePickPair hcp hk_diag
  have hℓzw : ℓ z w = 0 := by rw [hg_eq z w, hkzw, zero_mul]
  refine ⟨hℓzw, ?_⟩
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hℓ_ne, hkzv, hkwv⟩
  let α : ℂ := ((√((ℓ z z).re / (k z z).re) : ℝ) : ℂ)
  let β : ℂ := ((√((ℓ w w).re / (k w w).re) : ℝ) : ℂ)
  have hkz_pos := posSemidef_re_diag_pos hcp.1 (hk_diag z)
  have hkw_pos := posSemidef_re_diag_pos hcp.1 (hk_diag w)
  have hℓz_pos := posSemidef_re_diag_pos hcp.2.1 (hℓ_diag z)
  have hℓw_pos := posSemidef_re_diag_pos hcp.2.1 (hℓ_diag w)
  have hα_sq : k z z * (α * conj α) = ℓ z z := by
    rw [posSemidef_diag_eq_ofReal_re hcp.1 z, posSemidef_diag_eq_ofReal_re hcp.2.1 z]
    simp only [α, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [← sq, Real.sq_sqrt (div_nonneg hℓz_pos.le hkz_pos.le), mul_div_cancel₀ _ hkz_pos.ne']
  have hβ_sq : k w w * ((-β) * conj (-β)) = ℓ w w := by
    rw [posSemidef_diag_eq_ofReal_re hcp.1 w, posSemidef_diag_eq_ofReal_re hcp.2.1 w]
    simp only [β, map_neg, neg_mul, mul_neg, neg_neg, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [← sq, Real.sq_sqrt (div_nonneg hℓw_pos.le hkw_pos.le), mul_div_cancel₀ _ hkw_pos.ne']
  have hα_ne : α ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hℓz_pos hkz_pos)).ne'
  have hβ_ne : β ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hℓw_pos hkw_pos)).ne'
  have hsolve (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
      ∃ φ : X → ℂ, φ z = α ∧ φ w = ε * β ∧
        Matrix.PosSemidef fun x y ↦ ℓ x y - k x y * (φ x * conj (φ y)) := by
    let pts : Fin 2 → X := ![z, w]
    let W : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ :=
      ![Matrix.of fun _ _ ↦ α, Matrix.of fun _ _ ↦ ε * β]
    have hP0 : pickMatrix k ℓ pts W = 0 := by
      have hε_sq : ε * conj ε = 1 := by rcases hε with rfl | rfl <;> simp
      have hℓwz : ℓ w z = 0 := by rw [← posSemidef_conj_apply hcp.2.1, hℓzw, map_zero]
      have hkwz : k w z = 0 := by rw [← posSemidef_conj_apply hcp.1, hkzw, map_zero]
      ext ⟨i, a⟩ ⟨j, b⟩; fin_cases a; fin_cases b; fin_cases i <;> fin_cases j
      · simp [pts, W, Matrix.mul_apply, hα_sq]
      · simp [pts, W, hℓzw, hkzw]
      · simp [pts, W, hℓwz, hkwz]
      · simp only [pickMatrix_apply, pts, W, Matrix.one_apply_eq, mul_one, Matrix.mul_apply,
          Fin.sum_univ_one, Matrix.conjTranspose_apply, RCLike.star_def, Matrix.zero_apply]
        have hval : k w w * (ε * β * conj (ε * β)) = ℓ w w := by
          calc k w w * (ε * β * conj (ε * β))
              = (ε * conj ε) * (k w w * ((-β) * conj (-β))) := by simp; ring
            _ = ℓ w w := by rw [hε_sq, hβ_sq, one_mul]
        simpa using sub_eq_zero.mpr hval.symm
    obtain ⟨Φ, hΦ_psd, hΦ_int⟩ := hcp.2.2 2 1 pts W (hP0.symm ▸ Matrix.PosSemidef.zero)
    refine ⟨fun x ↦ Φ x 0 0, by simpa [pts, W] using congrFun₂ (hΦ_int 0) 0 0,
      by simpa [pts, W] using congrFun₂ (hΦ_int 1) 0 0, ?_⟩
    have heq :
        (fun x y ↦ ℓ x y - k x y * (Φ x 0 0 * conj (Φ y 0 0))) =
          (matrixMultiplierDefect k ℓ Φ).submatrix (fun x ↦ (x, (0 : Fin 1)))
            (fun x ↦ (x, (0 : Fin 1))) := by ext x y; simp [Matrix.mul_apply, RCLike.star_def]
    exact heq ▸ hΦ_psd.submatrix _
  obtain ⟨φ₁, hφ₁z, hφ₁w, hφ₁_psd⟩ := hsolve 1 (Or.inl rfl)
  obtain ⟨φ₂, hφ₂z, hφ₂w, hφ₂_psd⟩ := hsolve (-1) (Or.inr rfl)
  have h1z : ℓ z v = k z v * (α * conj (φ₁ v)) := sub_eq_zero.mp (by
    simpa [hφ₁z] using hφ₁_psd.eq_zero_of_apply_self_eq_zero_left (b := v)
      (show ℓ z z - k z z * (φ₁ z * conj (φ₁ z)) = 0 by rw [hφ₁z, hα_sq, sub_self]))
  have h1w : ℓ w v = k w v * (β * conj (φ₁ v)) := sub_eq_zero.mp (by
    simpa [hφ₁w, one_mul] using hφ₁_psd.eq_zero_of_apply_self_eq_zero_left (b := v)
      (show ℓ w w - k w w * (φ₁ w * conj (φ₁ w)) = 0 by
        rw [hφ₁w, one_mul]; exact sub_eq_zero.mpr (by simpa using hβ_sq.symm)))
  have h2z : ℓ z v = k z v * (α * conj (φ₂ v)) := sub_eq_zero.mp (by
    simpa [hφ₂z] using hφ₂_psd.eq_zero_of_apply_self_eq_zero_left (b := v)
      (show ℓ z z - k z z * (φ₂ z * conj (φ₂ z)) = 0 by rw [hφ₂z, hα_sq, sub_self]))
  have h2w : ℓ w v = k w v * ((-β) * conj (φ₂ v)) := sub_eq_zero.mp (by
    simpa [hφ₂w, neg_one_mul] using hφ₂_psd.eq_zero_of_apply_self_eq_zero_left (b := v)
      (show ℓ w w - k w w * (φ₂ w * conj (φ₂ w)) = 0 by
        rw [hφ₂w, neg_one_mul, hβ_sq, sub_self]))
  have hφ_eq : conj (φ₁ v) = conj (φ₂ v) := mul_left_cancel₀ (mul_ne_zero hkzv hα_ne) <| by
    calc (k z v * α) * conj (φ₁ v) = ℓ z v := by rw [mul_assoc, ← h1z]
      _ = (k z v * α) * conj (φ₂ v) := by rw [mul_assoc, ← h2z]
  have hφ_neg : conj (φ₁ v) = -conj (φ₂ v) := mul_left_cancel₀ (mul_ne_zero hkwv hβ_ne) <| by
    calc (k w v * β) * conj (φ₁ v) = ℓ w v := by rw [mul_assoc, ← h1w]
      _ = (k w v * β) * (-conj (φ₂ v)) := by rw [h2w]; ring
  have hφ0 : conj (φ₁ v) = 0 := by
    have h2 : (2 : ℂ) * conj (φ₁ v) = 0 := by linear_combination hφ_eq + hφ_neg
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  exact hℓ_ne (by rw [h1z, hφ0, mul_zero, mul_zero]) (by rw [h1w, hφ0, mul_zero, mul_zero])

/-- **Transitivity of nonvanishing for a complete Pick kernel**: if `s` is a complete Pick kernel
with `∀ x, s x x ≠ 0`, then `s z v ≠ 0` and `s v w ≠ 0` imply `s z w ≠ 0`. -/
theorem ne_zero_trans_of_isCompletePickKernel {s : X → X → ℂ} (hs : IsCompletePickKernel s)
    (hs_diag : ∀ x, s x x ≠ 0) {z v w : X} (hzv : s z v ≠ 0) (hvw : s v w ≠ 0) :
    s z w ≠ 0 := by
  intro hzw
  have hwv : s w v ≠ 0 := fun h ↦ hvw (by rw [← posSemidef_conj_apply hs.1, h, map_zero])
  rcases (zero_restrictions_of_isCompletePickPair hs hs_diag hs_diag (v := v) hzw).2 with
    ⟨h1, _⟩ | (h1 | h1)
  · exact hzv h1
  · exact hzv h1
  · exact hwv h1

/-- An irreducible complete Pick kernel with nonvanishing diagonal is everywhere nonvanishing. -/
theorem ne_zero_of_isIrreducible_isCompletePickKernel {s : X → X → ℂ}
    (hs : IsCompletePickKernel s) (hs_diag : ∀ x, s x x ≠ 0) (hirr : IsIrreducibleKernel s) :
    ∀ z w : X, s z w ≠ 0 := by
  intro z w hzw
  let X₁ : Set X := {x : X | s x z ≠ 0}
  let X₂ : Set X := {x : X | s x z = 0}
  refine hirr.2 ⟨X₁, X₂, ⟨z, hs_diag z⟩, ⟨w, by
    rw [Set.mem_ofPred_eq, ← posSemidef_conj_apply hs.1, hzw, map_zero]⟩,
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1 hx2, ?_, ?_⟩
  · ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, X₁, X₂]
    exact ne_or_eq (s x z) 0
  · intro x₁ hx₁ x₂ hx₂; by_contra h12
    have hzx₁ : s z x₁ ≠ 0 := fun h ↦ hx₁ (by rw [← posSemidef_conj_apply hs.1, h, map_zero])
    exact ne_zero_trans_of_isCompletePickKernel hs hs_diag hzx₁ h12
      (by rw [← posSemidef_conj_apply hs.1, hx₂, map_zero])

/-- **Canonical irreducible block decomposition of complete Pick kernels**: any complete Pick kernel
`s` with nonvanishing diagonal admits a unique partition `P : Set (Set X)` of `Set.univ` into
nonempty pairwise disjoint blocks on which `s` is nonvanishing within each block and vanishes across
distinct blocks. -/
theorem existsUnique_partition_of_isCompletePickKernel {s : X → X → ℂ}
    (hs : IsCompletePickKernel s) (hs_diag : ∀ x, s x x ≠ 0) :
    ∃! P : Set (Set X),
      (∀ B ∈ P, B.Nonempty) ∧
      P.PairwiseDisjoint id ∧
      ⋃₀ P = Set.univ ∧
      (∀ B ∈ P, ∀ z ∈ B, ∀ w ∈ B, s z w ≠ 0) ∧
      (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → ∀ z ∈ B₁, ∀ w ∈ B₂, s z w = 0) := by
  let block : X → Set X := fun x ↦ {y : X | s x y ≠ 0}
  have hsymm {a b : X} (h : s a b ≠ 0) : s b a ≠ 0 :=
    fun h0 ↦ h (by rw [← posSemidef_conj_apply hs.1, h0, map_zero])
  have hblock_eq {x y : X} (hxy : s x y ≠ 0) : block x = block y := Set.ext fun u ↦
    ⟨fun hxu ↦ ne_zero_trans_of_isCompletePickKernel hs hs_diag (hsymm hxy) hxu,
      fun hyu ↦ ne_zero_trans_of_isCompletePickKernel hs hs_diag hxy hyu⟩
  refine ⟨Set.range block, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨x, hs_diag x⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    exact Set.disjoint_left.mpr fun z hxz hyz ↦
      hne (hblock_eq (ne_zero_trans_of_isCompletePickKernel hs hs_diag hxz (hsymm hyz)))
  · ext x; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]; exact ⟨block x, ⟨x, rfl⟩, hs_diag x⟩
  · rintro _ ⟨x, rfl⟩ z hxz w hxw
    exact ne_zero_trans_of_isCompletePickKernel hs hs_diag (hsymm hxz) hxw
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne z hxz w hyw; by_contra hzw
    exact hne (hblock_eq (ne_zero_trans_of_isCompletePickKernel hs hs_diag
      (ne_zero_trans_of_isCompletePickKernel hs hs_diag hxz hzw) (hsymm hyw)))
  · rintro Q ⟨hQ_ne, _, hQ_cov, hQ_in, hQ_out⟩
    have hblock_of_mem {B : Set X} (hB : B ∈ Q) {x : X} (hx : x ∈ B) : B = block x := by
      ext y; refine ⟨fun hy ↦ hQ_in B hB x hx y hy, fun hxy ↦ ?_⟩
      obtain ⟨B', hB', hyB'⟩ := Set.mem_sUnion.mp (hQ_cov.symm ▸ Set.mem_univ y)
      by_cases hBB' : B = B'
      · exact hBB' ▸ hyB'
      · exact absurd (hQ_out B hB B' hB' hBB' x hx y hyB') hxy
    ext B; constructor
    · intro hB; obtain ⟨x, hx⟩ := hQ_ne B hB; exact ⟨x, (hblock_of_mem hB hx).symm⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨B', hB', hxB'⟩ := Set.mem_sUnion.mp (hQ_cov.symm ▸ Set.mem_univ x)
      exact (hblock_of_mem hB' hxB') ▸ hB'

end ZeroPatternAndSplitting

end RKHS
