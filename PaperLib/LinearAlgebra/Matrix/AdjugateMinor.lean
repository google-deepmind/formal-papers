/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.LinearAlgebra.Matrix.Adjugate
public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm

import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Principal-Minor Adjugate Sums, Symmetric Polynomial Ratios, and Regularized Push-Through

This module develops four reusable matrix and spectral tools inside `namespace Matrix`:

1. **Row-selection embedding matrices (`Matrix.rowSelect`)**: the `k × m` row-extraction matrix
   associated with an embedding `σ : Fin k ↪ Fin m`, its row-orthonormality
   `rowSelect σ * (rowSelect σ)ᵀ = 1`, submatrix factorization
   `A.submatrix σ τ = rowSelect σ * A * (rowSelect τ)ᵀ`, and embedded symmetric congruence
   entries `((rowSelect σ)ᵀ * B * rowSelect τ) i j`.
2. **Cauchy–Binet principal-minor adjugate sum identity**: the rank-one determinant update
   `(A + t • Matrix.single b a 1).det = A.det + t * A.adjugate a b` over any commutative ring,
   the polynomial cofactor expansion identifying `∑ |S| = k, I_Sᵀ * (A_{S,S}).adjugate * I_S`
   with the `(m - k)`-th coefficient of `(X • 1 + A.map Polynomial.C).adjugate`, and the spectral
   diagonalization identity for real symmetric matrices.
3. **Elementary symmetric polynomial ratio bounds**: upper and lower bounds
   `1 / (∑ j, q j) ≤ e_{k-1}(q_{-i}) / e_k(q) ≤ 1 / q i` for nonnegative spectra, together with
   Dereziński–Yang's combinatorial block-tail lower bound for positive spectra.
4. **Tikhonov-regularized Moore–Penrose push-through and simultaneous diagonalization**:
   `Aᵀ * (A * Aᵀ + λ • 1).pinv = (Aᵀ * A + λ • 1).pinv * Aᵀ` for all `0 ≤ λ`, Loewner
   contraction bounds `0 ≤ Aᵀ * (A * Aᵀ + λ • 1).pinv * A ≤ 1`, quadratic norm bound
   `‖(Aᵀ * (A * Aᵀ + λ • 1)⁻¹) *ᵥ y‖₂² ≤ (1 / λ) * ‖y‖₂²` for `0 < λ`, and simultaneous
   orthogonal diagonalization of commuting real symmetric matrices.

## Main declarations

* `Matrix.rowSelect`, `Matrix.rowSelect_def`, `Matrix.rowSelect_apply`,
  `Matrix.rowSelect_mul_transpose_self`, `Matrix.transpose_rowSelect_mul_rowSelect_apply`,
  `Matrix.rowSelect_mul_apply`, `Matrix.mul_transpose_rowSelect_apply`,
  `Matrix.submatrix_eq_rowSelect_mul_mul_transpose`,
  `Matrix.transpose_rowSelect_mul_mul_rowSelect_apply`, `Matrix.rowSelect_orderEmbOfFin_univ`.
* `Matrix.det_add_smul_single`, `Matrix.coeff_adjugate_X_smul_one_add_map_C`,
  `Matrix.sum_rowSelect_adjugate_submatrix_eq_orthogonal_spectral`,
  `Matrix.sum_rowSelect_adjugate_submatrix_eq_spectral`.
* `Matrix.esymm_erase_div_esymm_le_inv`, `Matrix.esymm_erase_div_esymm_ge_inv_sum`,
  `Matrix.esymm_min_div_esymm_ge_block_ratio`.
* `Matrix.transpose_mul_add_smul_pinv_eq_pinv_mul_transpose`,
  `Matrix.posSemidef_transpose_mul_add_smul_pinv_mul`,
  `Matrix.posSemidef_one_sub_transpose_mul_add_smul_pinv_mul`,
  `Matrix.dotProduct_mulVec_add_smul_inv_sq_le`,
  `Matrix.exists_orthogonal_diagonalize_commute`.
* `Matrix.sum_rowSelect_adjugate_fin_three_witness`,
  `Matrix.esymm_min_div_esymm_fin_three_witness`.

## References

* Gil Goldshlager, Jiang Hu, Lin Lin, *A Sketch-and-Project Analysis of Subsampled Natural
  Gradient Algorithms*, arXiv:2508.21022 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped BigOperators InnerProductSpace Matrix MatrixOrder

namespace Matrix

/-! ### 1. Row-Selection Embedding Matrices -/

section RowSelect

/-- The `k × m` row-selection embedding matrix associated with an injection `σ : Fin k ↪ Fin m`,
having entry `1` at `(r, σ r)` and `0` elsewhere. -/
def rowSelect {k m : ℕ} {R : Type*} [Zero R] [One R] (σ : Fin k ↪ Fin m) :
    Matrix (Fin k) (Fin m) R :=
  Matrix.of fun r j ↦ if σ r = j then 1 else 0

/-- Definitional expansion of `Matrix.rowSelect`. -/
theorem rowSelect_def {k m : ℕ} {R : Type*} [Zero R] [One R] (σ : Fin k ↪ Fin m) :
    rowSelect (R := R) σ = Matrix.of fun r j ↦ if σ r = j then 1 else 0 := rfl

@[simp, grind =]
theorem rowSelect_apply {k m : ℕ} {R : Type*} [Zero R] [One R] (σ : Fin k ↪ Fin m)
    (r : Fin k) (j : Fin m) :
    rowSelect (R := R) σ r j = if σ r = j then 1 else 0 := rfl

/-- Left multiplication by `rowSelect σ` extracts the rows indexed by `σ`. -/
@[simp, grind =]
theorem rowSelect_mul_apply {k m n : ℕ} {R : Type*} [NonAssocSemiring R]
    (σ : Fin k ↪ Fin m) (A : Matrix (Fin m) (Fin n) R) (r : Fin k) (j : Fin n) :
    (rowSelect (R := R) σ * A) r j = A (σ r) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ r)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- Right multiplication by `(rowSelect σ)ᵀ` extracts the columns indexed by `σ`. -/
@[simp, grind =]
theorem mul_transpose_rowSelect_apply {k m n : ℕ} {R : Type*} [NonAssocSemiring R]
    (A : Matrix (Fin m) (Fin n) R) (σ : Fin k ↪ Fin n) (i : Fin m) (c : Fin k) :
    (A * (rowSelect (R := R) σ)ᵀ) i c = A i (σ c) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ c)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- Submatrix restriction factored as `rowSelect σ * A * (rowSelect τ)ᵀ`. -/
theorem submatrix_eq_rowSelect_mul_mul_transpose {k l m n : ℕ} {R : Type*}
    [NonAssocSemiring R] (A : Matrix (Fin m) (Fin n) R) (σ : Fin k ↪ Fin m)
    (τ : Fin l ↪ Fin n) :
    A.submatrix σ τ = rowSelect (R := R) σ * A * (rowSelect (R := R) τ)ᵀ := by
  ext r c
  symm
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ c)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- Row-selection embedding matrices have orthonormal rows: `rowSelect σ * (rowSelect σ)ᵀ = 1`. -/
@[simp]
theorem rowSelect_mul_transpose_self {k m : ℕ} {R : Type*} [NonAssocSemiring R]
    (σ : Fin k ↪ Fin m) :
    rowSelect (R := R) σ * (rowSelect (R := R) σ)ᵀ = 1 := by
  ext r s
  rw [rowSelect_mul_apply, Matrix.transpose_apply, rowSelect_apply, Matrix.one_apply]
  by_cases hrs : r = s
  · subst hrs; simp
  · have hsr : s ≠ r := fun h ↦ hrs h.symm
    simp [hrs, hsr, σ.injective.eq_iff]

/-- Entry formula for the diagonal projector `(rowSelect σ)ᵀ * rowSelect σ`. -/
theorem transpose_rowSelect_mul_rowSelect_apply {k m : ℕ} {R : Type*} [NonAssocSemiring R]
    (σ : Fin k ↪ Fin m) (i j : Fin m) :
    ((rowSelect (R := R) σ)ᵀ * rowSelect (R := R) σ) i j =
      if ∃ r, σ r = i ∧ σ r = j then 1 else 0 := by
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hmem : ∃ r, σ r = i
    · obtain ⟨r, hr⟩ := hmem
      have hpos : (if ∃ r, σ r = i ∧ σ r = i then (1 : R) else 0) = 1 := by
        split_ifs with h
        · rfl
        · exact absurd ⟨r, hr, hr⟩ h
      rw [hpos, Finset.sum_eq_single r]
      · simp [hr]
      · intro s _ hs
        have hne : σ s ≠ i := fun h ↦ hs (σ.injective (h.trans hr.symm))
        simp [hne]
      · simp
    · have hneg : (if ∃ r, σ r = i ∧ σ r = i then (1 : R) else 0) = 0 := by
        split_ifs with h
        · exact absurd ⟨h.choose, h.choose_spec.1⟩ hmem
        · rfl
      rw [hneg]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : σ r ≠ i := fun h ↦ hmem ⟨r, h⟩
      simp [hne]
  · have hneg : (if ∃ r, σ r = i ∧ σ r = j then (1 : R) else 0) = 0 := by
      split_ifs with h
      · exact absurd (h.choose_spec.1.symm.trans h.choose_spec.2) hij
      · rfl
    rw [hneg]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp only [Matrix.transpose_apply, rowSelect_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hij
    · simp
    · simp
    · simp

/-- Entry formula for the embedded matrix `(rowSelect σ)ᵀ * B * rowSelect τ`. -/
theorem transpose_rowSelect_mul_mul_rowSelect_apply {k l m n : ℕ} {R : Type*} [Semiring R]
    (σ : Fin k ↪ Fin m) (B : Matrix (Fin k) (Fin l) R) (τ : Fin l ↪ Fin n)
    (i : Fin m) (j : Fin n) :
    ((rowSelect (R := R) σ)ᵀ * B * rowSelect (R := R) τ) i j =
      ∑ r : Fin k, ∑ c : Fin l,
        (if σ r = i then (1 : R) else 0) * B r c * (if τ c = j then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, rowSelect_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- When `i = σ r` and `j = τ c`, the embedded matrix evaluates to `B r c`. -/
@[simp]
theorem transpose_rowSelect_mul_mul_rowSelect_apply_emb {k l m n : ℕ} {R : Type*} [Semiring R]
    (σ : Fin k ↪ Fin m) (B : Matrix (Fin k) (Fin l) R) (τ : Fin l ↪ Fin n)
    (r : Fin k) (c : Fin l) :
    ((rowSelect (R := R) σ)ᵀ * B * rowSelect (R := R) τ) (σ r) (τ c) = B r c := by
  rw [transpose_rowSelect_mul_mul_rowSelect_apply, Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'
      simp [τ.injective.ne hc']
    · simp
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun c' _ ↦ ?_
    simp [σ.injective.ne hr']
  · simp

/-- When `i ∉ Set.range σ`, row `i` of `(rowSelect σ)ᵀ * B * rowSelect τ` vanishes. -/
theorem transpose_rowSelect_mul_mul_rowSelect_apply_eq_zero_left {k l m n : ℕ} {R : Type*}
    [Semiring R] (σ : Fin k ↪ Fin m) (B : Matrix (Fin k) (Fin l) R) (τ : Fin l ↪ Fin n)
    {i : Fin m} (hi : i ∉ Set.range σ) (j : Fin n) :
    ((rowSelect (R := R) σ)ᵀ * B * rowSelect (R := R) τ) i j = 0 := by
  rw [transpose_rowSelect_mul_mul_rowSelect_apply]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
  have hne : σ r ≠ i := fun h ↦ hi ⟨r, h⟩
  simp only [hne, ↓reduceIte, zero_mul]

/-- When `j ∉ Set.range τ`, column `j` of `(rowSelect σ)ᵀ * B * rowSelect τ` vanishes. -/
theorem transpose_rowSelect_mul_mul_rowSelect_apply_eq_zero_right {k l m n : ℕ} {R : Type*}
    [Semiring R] (σ : Fin k ↪ Fin m) (B : Matrix (Fin k) (Fin l) R) (τ : Fin l ↪ Fin n)
    (i : Fin m) {j : Fin n} (hj : j ∉ Set.range τ) :
    ((rowSelect (R := R) σ)ᵀ * B * rowSelect (R := R) τ) i j = 0 := by
  rw [transpose_rowSelect_mul_mul_rowSelect_apply]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
  have hne : τ c ≠ j := fun h ↦ hj ⟨c, h⟩
  simp only [hne, ↓reduceIte, mul_zero]

private lemma strictMono_fin_eq_id {m : ℕ} (f : Fin m → Fin m) (hf : StrictMono f) :
    ∀ r : Fin m, f r = r := by
  intro r
  refine le_antisymm ?_ (hf.id_le r)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, m - 1 - r.val = d := ⟨_, rfl⟩
  induction d generalizing r with
  | zero =>
    have hr : r.val = m - 1 := by omega
    have hlt := (f r).isLt
    exact Fin.mk_le_mk.mpr (by omega)
  | succ d ih =>
    have hr_lt : r.val + 1 < m := by omega
    let r' : Fin m := ⟨r.val + 1, hr_lt⟩
    have hrr' : r < r' := Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.val)
    have hsub : m - 1 - r'.val = d := by
      dsimp only [r']
      omega
    have hfr' : f r' ≤ r' := ih r' hsub
    have hlt : f r < r' := lt_of_lt_of_le (hf hrr') hfr'
    exact Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hlt)

/-- Full-set order embedding yields the identity row-selection matrix. -/
@[simp]
theorem rowSelect_orderEmbOfFin_univ {m : ℕ} {R : Type*} [Zero R] [One R]
    (h : (Finset.univ : Finset (Fin m)).card = m) :
    rowSelect (R := R) ((Finset.univ : Finset (Fin m)).orderEmbOfFin h).toEmbedding = 1 := by
  ext r j
  have heq : ((Finset.univ : Finset (Fin m)).orderEmbOfFin h) r = r :=
    strictMono_fin_eq_id _ ((Finset.univ : Finset (Fin m)).orderEmbOfFin h).strictMono r
  rw [rowSelect_apply, RelEmbedding.coe_toEmbedding, heq, Matrix.one_apply]

/-- Applying a ring homomorphism entrywise commutes with `Matrix.rowSelect`. -/
theorem rowSelect_map {k m : ℕ} {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) (σ : Fin k ↪ Fin m) :
    (rowSelect (R := R) σ).map f = rowSelect (R := S) σ := by
  ext r j
  rw [Matrix.map_apply, rowSelect_apply, rowSelect_apply]
  split_ifs <;> simp

end RowSelect

/-! ### 2. Cauchy–Binet Principal-Minor Adjugate Identity -/

section CauchyBinetAdjugate

/-- Rank-one determinant perturbation identity over any commutative ring:
`(A + t • Matrix.single b a 1).det = A.det + t * A.adjugate a b`. -/
theorem det_add_smul_single {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (a b : Fin m) (t : R) :
    (A + t • Matrix.single b a (1 : R)).det = A.det + t * A.adjugate a b := by
  have hupd : A + t • Matrix.single b a (1 : R) =
      A.updateRow b (A b + t • Pi.single a (1 : R)) := by
    ext i j
    rcases eq_or_ne i b with rfl | hi
    · simp [Matrix.single, Pi.single_apply, eq_comm]
    · simp [Matrix.single, hi, Ne.symm hi]
  rw [hupd, Matrix.det_updateRow_add]
  have hself : A.updateRow b (A b) = A := Function.update_eq_self b A
  have hsmul : (A.updateRow b (t • Pi.single a (1 : R))).det =
      t * (A.updateRow b (Pi.single a (1 : R))).det :=
    Matrix.det_updateRow_smul A b t (Pi.single a (1 : R))
  rw [hself, hsmul, ← Matrix.adjugate_apply]

private lemma map_C_mul {m n p : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) :
    (A * B).map Polynomial.C = A.map Polynomial.C * B.map Polynomial.C := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_C_transpose {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin n) R) :
    Aᵀ.map Polynomial.C = (A.map Polynomial.C)ᵀ := by
  ext i j
  rfl

private lemma map_C_diagonal {m : ℕ} {R : Type*} [CommRing R] (d : Fin m → R) :
    (diagonal d).map Polynomial.C = diagonal (fun i ↦ Polynomial.C (d i)) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

private lemma adjugate_diagonal_eq {m : ℕ} {R : Type*} [CommRing R] (d : Fin m → R) :
    (diagonal d).adjugate = diagonal (fun i ↦ ∏ j ∈ Finset.univ.erase i, d j) := by
  ext i j
  rw [Matrix.adjugate_apply]
  by_cases hij : i = j
  · subst hij
    have hdiag : (diagonal d).updateRow i (Pi.single i (1 : R)) =
        diagonal (Function.update d i 1) := by
      ext r c
      by_cases hri : r = i <;> by_cases hrc : r = c <;> simp_all
    rw [hdiag, Matrix.det_diagonal, diagonal_apply_eq,
      ← Finset.mul_prod_erase Finset.univ (Function.update d i 1) (Finset.mem_univ i)]
    simp only [Function.update_self, one_mul]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  · rw [diagonal_apply_ne _ hij]
    have hzero : ∀ r : Fin m,
        ((diagonal d).updateRow j (Pi.single i (1 : R))) r j = 0 := by
      intro r
      by_cases hrj : r = j
      · subst hrj
        simp [Ne.symm hij]
      · simp [hrj]
    exact Matrix.det_eq_zero_of_column_eq_zero j hzero

private lemma det_X_smul_one_add_eq_charpoly_neg {m : ℕ} {R : Type*} [CommRing R]
    (N : Matrix (Fin m) (Fin m) R) :
    ((Polynomial.X : R[X]) • (1 : Matrix (Fin m) (Fin m) R[X]) + N.map Polynomial.C).det =
      (-N).charpoly := by
  change _ = (-N).charmatrix.det
  congr 1
  ext i j
  rw [Matrix.charmatrix_apply]
  by_cases hij : i = j <;> simp [hij, sub_eq_add_neg]

private lemma coeff_det_X_smul_one_add {m k : ℕ} {R : Type*} [CommRing R]
    (N : Matrix (Fin m) (Fin m) R) (hk : k ≤ m) :
    ((Polynomial.X : R[X]) • (1 : Matrix (Fin m) (Fin m) R[X]) +
        N.map Polynomial.C).det.coeff (m - k) =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        (N.submatrix (Subtype.val : S → Fin m) (Subtype.val : S → Fin m)).det := by
  have hk' : k ≤ Fintype.card (Fin m) := by simpa using hk
  have hsub_card : Fintype.card (Fin m) - k = m - k := by simp
  rw [← hsub_card, det_X_smul_one_add_eq_charpoly_neg,
    Matrix.charpoly_coeff_eq_sum_minors (-N) k hk', Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hcard : Fintype.card S = k := Fintype.card_coe S ▸ (Finset.mem_powersetCard.mp hS).2
  have hsub : ((-N).submatrix (Subtype.val : S → Fin m) (Subtype.val : S → Fin m)) =
      -(N.submatrix (Subtype.val : S → Fin m) (Subtype.val : S → Fin m)) := rfl
  rw [hsub, Matrix.det_neg, hcard, ← mul_assoc, ← mul_pow, neg_mul, one_mul, neg_neg,
    one_pow, one_mul]

private lemma submatrix_val_eq_submatrix_orderEmbOfFin {m k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) {S : Finset (Fin m)} (hS : S.card = k) :
    (A.submatrix (Subtype.val : S → Fin m) (Subtype.val : S → Fin m)).det =
      (A.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS)).det := by
  let e : Fin k ≃ S := (S.orderIsoOfFin hS).toEquiv
  have hsub : (A.submatrix (Subtype.val : S → Fin m) (Subtype.val : S → Fin m)).submatrix e e =
      A.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS) := by
    ext r c
    rfl
  rw [← hsub, Matrix.det_submatrix_equiv_self e]

private lemma coeff_finset_sum {ι R : Type*} [Semiring R]
    (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- **Cauchy–Binet principal-minor adjugate expansion**: over any commutative ring `R`, for
`k ≤ m`, the `(m - k)`-th polynomial coefficient of `(X • 1 + A.map C).adjugate` equals the
sum over `k`-element subsets `S ⊆ Fin m` of `(rowSelect σ_S)ᵀ * (A_{S,S}).adjugate * rowSelect σ_S`.
-/
theorem coeff_adjugate_X_smul_one_add_map_C {m k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (hkm : k ≤ m) (a b : Fin m) :
    (((Polynomial.X : R[X]) • (1 : Matrix (Fin m) (Fin m) R[X]) +
        A.map Polynomial.C).adjugate a b).coeff (m - k) =
      ∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard k).attach,
        ((rowSelect (R := R)
            (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2).toEmbedding)ᵀ *
          (A.submatrix (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2)
            (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2)).adjugate *
          rowSelect (R := R)
            (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2).toEmbedding) a b := by
  let AY : Matrix (Fin m) (Fin m) R[X] :=
    A.map Polynomial.C + (Polynomial.X : R[X]) • Matrix.single b a (1 : R[X])
  have hdetY :
      ((Polynomial.X : (R[X])[X]) • (1 : Matrix (Fin m) (Fin m) (R[X])[X]) +
          AY.map Polynomial.C).det =
        ((Polynomial.X : R[X]) • (1 : Matrix (Fin m) (Fin m) R[X]) +
          A.map Polynomial.C).det.map Polynomial.C +
          (Polynomial.C (Polynomial.X : R[X]) : (R[X])[X]) *
            (((Polynomial.X : R[X]) • (1 : Matrix (Fin m) (Fin m) R[X]) +
              A.map Polynomial.C).adjugate a b).map Polynomial.C := by
    let P0 : Matrix (Fin m) (Fin m) (R[X])[X] :=
      (Polynomial.X : (R[X])[X]) • (1 : Matrix (Fin m) (Fin m) (R[X])[X]) +
        (A.map Polynomial.C).map Polynomial.C
    have hP0_eq : P0 = ((Polynomial.X : R[X]) • (1 : Matrix (Fin m) (Fin m) R[X]) +
        A.map Polynomial.C).map (Polynomial.mapRingHom Polynomial.C) := by
      ext i j : 1
      by_cases hij : i = j <;> simp [P0, hij]
    have hsingle : (Polynomial.X : (R[X])[X]) • (1 : Matrix (Fin m) (Fin m) (R[X])[X]) +
        AY.map Polynomial.C =
        P0 + (Polynomial.C (Polynomial.X : R[X]) : (R[X])[X]) •
          Matrix.single b a (1 : (R[X])[X]) := by
      ext i j : 1
      simp only [P0, AY, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
        Matrix.single_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        by_cases hba : b = i ∧ a = i <;> simp [hba, add_assoc]
      · by_cases hba : b = i ∧ a = j <;> simp [hij, hba]
    rw [hsingle, det_add_smul_single, hP0_eq]
    simp only [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_adjugate]
    rfl
  have hcoeffX := congrArg (fun p : (R[X])[X] ↦ p.coeff (m - k)) hdetY
  rw [coeff_det_X_smul_one_add AY hkm] at hcoeffX
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map] at hcoeffX
  have hcoeffY := congrArg (fun q : R[X] ↦ q.coeff 1) hcoeffX
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right one_ne_zero, zero_add,
    Polynomial.coeff_X_mul, ↓reduceIte] at hcoeffY
  rw [← hcoeffY, ← Finset.sum_attach ((Finset.univ : Finset (Fin m)).powersetCard k),
    coeff_finset_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hS : S.val.card = k := (Finset.mem_powersetCard.mp S.property).2
  let σ : Fin k ↪o Fin m := S.val.orderEmbOfFin hS
  rw [submatrix_val_eq_submatrix_orderEmbOfFin AY hS]
  have hsubAY : AY.submatrix σ σ =
      (A.submatrix σ σ).map Polynomial.C +
        (Polynomial.X : R[X]) • ((Matrix.single b a (1 : R[X])).submatrix σ σ) := by
    ext r c : 1
    simp [AY, Matrix.single_apply]
  rw [hsubAY]
  by_cases ha : ∃ r : Fin k, σ r = a
  · obtain ⟨r, rfl⟩ := ha
    by_cases hb : ∃ c : Fin k, σ c = b
    · obtain ⟨c, rfl⟩ := hb
      have hsingle_sub : ((Matrix.single (σ c) (σ r) (1 : R[X])).submatrix σ σ) =
          Matrix.single c r (1 : R[X]) := by
        ext u v : 1
        simp [Matrix.single_apply, σ.injective.eq_iff]
      rw [hsingle_sub, det_add_smul_single, Polynomial.coeff_add,
        ← RingHom.mapMatrix_apply, ← RingHom.map_det, Polynomial.coeff_C, ite_eq_right one_ne_zero,
        zero_add, ← RingHom.map_adjugate, RingHom.mapMatrix_apply, Matrix.map_apply,
        Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
      exact (transpose_rowSelect_mul_mul_rowSelect_apply_emb (R := R)
        σ.toEmbedding _ σ.toEmbedding r c).symm
    · have hb_nmem : b ∉ Set.range σ := by
        intro ⟨u, hu⟩
        exact hb ⟨u, hu⟩
      have hzero : ((Matrix.single b (σ r) (1 : R[X])).submatrix σ σ) = 0 := by
        ext u v : 1
        have hne : b ≠ σ u := fun h ↦ hb ⟨u, h.symm⟩
        simp [hne]
      rw [hzero, smul_zero, add_zero, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
        Polynomial.coeff_C, ite_eq_right one_ne_zero,
        transpose_rowSelect_mul_mul_rowSelect_apply_eq_zero_right (R := R) _ _ _ _ hb_nmem]
  · have ha_nmem : a ∉ Set.range σ := by
      intro ⟨r, hr⟩
      exact ha ⟨r, hr⟩
    have hzero : ((Matrix.single b a (1 : R[X])).submatrix σ σ) = 0 := by
      ext u v : 1
      have hne : a ≠ σ v := fun h ↦ ha ⟨v, h.symm⟩
      simp [hne]
    rw [hzero, smul_zero, add_zero, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      Polynomial.coeff_C, ite_eq_right one_ne_zero,
      transpose_rowSelect_mul_mul_rowSelect_apply_eq_zero_left (R := R) _ _ _ ha_nmem]

private lemma adjugate_orth_conj {m : ℕ} {R : Type*} [CommRing R]
    (U D : Matrix (Fin m) (Fin m) R) (hUTU : Uᵀ * U = 1) (hUUT : U * Uᵀ = 1) :
    (U * D * Uᵀ).adjugate = U * D.adjugate * Uᵀ := by
  have hU_adj : U.adjugate = U.det • Uᵀ := by
    calc U.adjugate
        = (Uᵀ * U) * U.adjugate := by rw [hUTU, Matrix.one_mul]
      _ = Uᵀ * (U * U.adjugate) := by simp only [Matrix.mul_assoc]
      _ = Uᵀ * (U.det • (1 : Matrix (Fin m) (Fin m) R)) := by rw [Matrix.mul_adjugate]
      _ = U.det • Uᵀ := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hUT_adj : (Uᵀ).adjugate = (Uᵀ).det • U := by
    calc (Uᵀ).adjugate
        = (U * Uᵀ) * (Uᵀ).adjugate := by rw [hUUT, Matrix.one_mul]
      _ = U * (Uᵀ * (Uᵀ).adjugate) := by simp only [Matrix.mul_assoc]
      _ = U * ((Uᵀ).det • (1 : Matrix (Fin m) (Fin m) R)) := by rw [Matrix.mul_adjugate]
      _ = (Uᵀ).det • U := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hdet : (Uᵀ).det * U.det = (1 : R) := by
    rw [← Matrix.det_mul, hUTU, Matrix.det_one]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hUT_adj, hU_adj,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, hdet, one_smul, Matrix.mul_assoc]

/-- **Spectral Cauchy–Binet adjugate identity** for any orthogonal diagonalization
`M = U * diagonal q * Uᵀ` (`Uᵀ * U = 1` and `U * Uᵀ = 1`) over `ℝ` and any `1 ≤ k ≤ m`:
`∑ |S| = k, (rowSelect σ_S)ᵀ * (M_{S,S}).adjugate * rowSelect σ_S` equals
`U * diagonal (fun i ↦ ((Finset.univ.erase i).val.map q).esymm (k - 1)) * Uᵀ`. -/
theorem sum_rowSelect_adjugate_submatrix_eq_orthogonal_spectral {m k : ℕ}
    (M U : Matrix (Fin m) (Fin m) ℝ) (q : Fin m → ℝ)
    (hUTU : Uᵀ * U = 1) (hUUT : U * Uᵀ = 1) (hM : M = U * diagonal q * Uᵀ)
    (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard k).attach,
      (rowSelect (R := ℝ)
          (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2).toEmbedding)ᵀ *
        (M.submatrix (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2)
          (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2)).adjugate *
        rowSelect (R := ℝ)
          (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2).toEmbedding) =
      U * diagonal (fun i ↦ ((Finset.univ.erase i).val.map q).esymm (k - 1)) * Uᵀ := by
  let UX : Matrix (Fin m) (Fin m) ℝ[X] := U.map Polynomial.C
  let dX : Fin m → ℝ[X] := fun i ↦ Polynomial.X + Polynomial.C (q i)
  have hUXT : UXᵀ * UX = 1 := by
    rw [← map_C_transpose, ← map_C_mul, hUTU, Matrix.map_one _ (map_zero _) (map_one _)]
  have hUUXT : UX * UXᵀ = 1 := by
    rw [← map_C_transpose, ← map_C_mul, hUUT, Matrix.map_one _ (map_zero _) (map_one _)]
  have hdecomp : (Polynomial.X : ℝ[X]) • (1 : Matrix (Fin m) (Fin m) ℝ[X]) +
      M.map Polynomial.C = UX * diagonal dX * UXᵀ := by
    rw [hM, map_C_mul, map_C_mul, map_C_transpose, map_C_diagonal]
    have h1X : (Polynomial.X : ℝ[X]) • (1 : Matrix (Fin m) (Fin m) ℝ[X]) =
        UX * diagonal (fun _ : Fin m ↦ Polynomial.X) * UXᵀ := by
      have hdiagX : diagonal (fun _ : Fin m ↦ (Polynomial.X : ℝ[X])) =
          (Polynomial.X : ℝ[X]) • (1 : Matrix (Fin m) (Fin m) ℝ[X]) := by
        ext i j : 1
        by_cases hij : i = j <;> simp [hij]
      rw [hdiagX, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUXT]
    rw [h1X]
    change UX * diagonal (fun _ : Fin m ↦ Polynomial.X) * UXᵀ +
        UX * diagonal (fun i ↦ Polynomial.C (q i)) * UXᵀ = UX * diagonal dX * UXᵀ
    rw [← Matrix.add_mul, ← Matrix.mul_add, ← diagonal_add]
  have hadjX : ((Polynomial.X : ℝ[X]) • (1 : Matrix (Fin m) (Fin m) ℝ[X]) +
      M.map Polynomial.C).adjugate =
      UX * diagonal (fun i ↦ ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (q j))) *
        UXᵀ := by
    rw [hdecomp, adjugate_orth_conj UX (diagonal dX) hUXT hUUXT, adjugate_diagonal_eq]
  ext a b
  rw [Matrix.sum_apply, ← coeff_adjugate_X_smul_one_add_map_C M hkm a b, hadjX]
  dsimp only [UX]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.map_apply,
    coeff_finset_sum, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hrc : c = r
  · subst hrc
    simp only [↓reduceIte]
    have hcard : ((Finset.univ.erase c).val.map q).card = m - 1 := by simp
    have hm_le : m - k ≤ ((Finset.univ.erase c).val.map q).card := by
      rw [hcard]; omega
    have hidx : ((Finset.univ.erase c).val.map q).card - (m - k) = k - 1 := by
      rw [hcard]; omega
    have hprod_eq : (∏ j ∈ Finset.univ.erase c, (Polynomial.X + Polynomial.C (q j))) =
        (((Finset.univ.erase c).val.map q).map fun t ↦ Polynomial.X + Polynomial.C t).prod := by
      rw [Finset.prod, Multiset.map_map]
      rfl
    rw [hprod_eq, Multiset.prod_X_add_C_coeff _ hm_le, hidx]
  · simp [hrc]

/-- **Spectral Cauchy–Binet adjugate identity** in terms of `IsHermitian.eigenvectorUnitary` and
`IsHermitian.eigenvalues`. -/
theorem sum_rowSelect_adjugate_submatrix_eq_spectral {m k : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard k).attach,
      (rowSelect (R := ℝ)
          (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2).toEmbedding)ᵀ *
        (M.submatrix (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2)
          (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2)).adjugate *
        rowSelect (R := ℝ)
          (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2).toEmbedding) =
      (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
        diagonal (fun i ↦ ((Finset.univ.erase i).val.map hM.eigenvalues).esymm (k - 1)) *
        (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
  let U : Matrix (Fin m) (Fin m) ℝ := hM.eigenvectorUnitary
  have hUTU : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.coe_star_mul_self hM.eigenvectorUnitary)
  have hUUT : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Unitary.coe_mul_star_self hM.eigenvectorUnitary)
  have hspec : M = U * diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  exact sum_rowSelect_adjugate_submatrix_eq_orthogonal_spectral M U hM.eigenvalues hUTU hUUT hspec
    hk1 hkm

end CauchyBinetAdjugate

/-! ### 3. Elementary Symmetric Polynomial Ratio Bounds -/

section EsymmRatios

private lemma esymm_eq_sum_powersetCard_fin {m : ℕ} (q : Fin m → ℝ) (k : ℕ) :
    (Finset.univ.val.map q).esymm k =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∏ j ∈ S, q j :=
  Finset.esymm_map_val q Finset.univ k

private lemma esymm_erase_eq_sum_powersetCard_fin {m : ℕ} (q : Fin m → ℝ) (i : Fin m)
    (k : ℕ) :
    ((Finset.univ.erase i).val.map q).esymm k =
      ∑ S ∈ (Finset.univ.erase i : Finset (Fin m)).powersetCard k, ∏ j ∈ S, q j :=
  Finset.esymm_map_val q (Finset.univ.erase i) k

private lemma esymm_nonneg_of_nonneg {m : ℕ} {q : Fin m → ℝ} (hq : ∀ j, 0 ≤ q j) (k : ℕ) :
    0 ≤ (Finset.univ.val.map q).esymm k := by
  rw [esymm_eq_sum_powersetCard_fin]
  exact Finset.sum_nonneg fun S _ ↦ Finset.prod_nonneg fun j _ ↦ hq j

private lemma esymm_erase_nonneg_of_nonneg {m : ℕ} {q : Fin m → ℝ} (hq : ∀ j, 0 ≤ q j)
    (i : Fin m) (k : ℕ) :
    0 ≤ ((Finset.univ.erase i).val.map q).esymm k := by
  rw [esymm_erase_eq_sum_powersetCard_fin]
  exact Finset.sum_nonneg fun S _ ↦ Finset.prod_nonneg fun j _ ↦ hq j

private lemma esymm_split_at {m : ℕ} (q : Fin m → ℝ) (i : Fin m) {k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.val.map q).esymm k =
      q i * ((Finset.univ.erase i).val.map q).esymm (k - 1) +
        ((Finset.univ.erase i).val.map q).esymm k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  change (Finset.univ.val.map q).esymm (r + 1) =
    q i * ((Finset.univ.erase i).val.map q).esymm ((r + 1) - 1) +
      ((Finset.univ.erase i).val.map q).esymm (r + 1)
  rw [Nat.add_sub_cancel, esymm_eq_sum_powersetCard_fin, esymm_erase_eq_sum_powersetCard_fin,
    esymm_erase_eq_sum_powersetCard_fin]
  have hpart : (Finset.univ : Finset (Fin m)).powersetCard (r + 1) =
      ((Finset.univ.erase i : Finset (Fin m)).powersetCard r).image (insert i) ∪
        (Finset.univ.erase i : Finset (Fin m)).powersetCard (r + 1) := by
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image,
      Finset.subset_univ, true_and]
    constructor
    · intro hS
      by_cases hi : i ∈ S
      · left
        refine ⟨S.erase i, ⟨Finset.erase_subset_erase i (Finset.subset_univ S),
          Finset.card_erase_of_mem hi ▸ by omega⟩, Finset.insert_erase hi⟩
      · right
        exact ⟨Finset.subset_erase.mpr ⟨Finset.subset_univ S, hi⟩, hS⟩
    · rintro (⟨T, ⟨hT, hcard⟩, rfl⟩ | ⟨_, hcard⟩)
      · have hiT : i ∉ T := fun h ↦ (Finset.mem_erase.mp (hT h)).1 rfl
        rw [Finset.card_insert_of_notMem hiT, hcard]
      · exact hcard
  have hdisj : Disjoint
      (((Finset.univ.erase i : Finset (Fin m)).powersetCard r).image (insert i))
      ((Finset.univ.erase i : Finset (Fin m)).powersetCard (r + 1)) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.mp hS1 with ⟨T, _, rfl⟩
    have hsub := (Finset.mem_powersetCard.mp hS2).1
    exact (Finset.mem_erase.mp (hsub (Finset.mem_insert_self i T))).1 rfl
  rw [hpart, Finset.sum_union hdisj, Finset.sum_image, Finset.mul_sum]
  · congr 1
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hiT : i ∉ T := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT).1 h)).1 rfl
    rw [Finset.prod_insert hiT]
  · intro T₁ hT₁ T₂ hT₂ heq
    have hi₁ : i ∉ T₁ := fun h ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₁).1 h)).1 rfl
    have hi₂ : i ∉ T₂ := fun h ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT₂).1 h)).1 rfl
    rw [← Finset.erase_insert hi₁, heq, Finset.erase_insert hi₂]

/-- Upper bound `e_{k-1}(q_{-i}) / e_k(q) ≤ 1 / q i` for nonnegative `q` and `0 < q i`. -/
theorem esymm_erase_div_esymm_le_inv {m : ℕ} {q : Fin m → ℝ} (hq : ∀ j, 0 ≤ q j)
    {k : ℕ} (hk : 1 ≤ k) {i : Fin m} (hqi : 0 < q i) :
    ((Finset.univ.erase i).val.map q).esymm (k - 1) / (Finset.univ.val.map q).esymm k ≤
      1 / q i := by
  by_cases hden : (Finset.univ.val.map q).esymm k = 0
  · rw [hden, div_zero]
    exact one_div_nonneg.mpr hqi.le
  · have hden_pos : 0 < (Finset.univ.val.map q).esymm k :=
      lt_of_le_of_ne (esymm_nonneg_of_nonneg hq k) (Ne.symm hden)
    rw [div_le_div_iff₀ hden_pos hqi, one_mul, esymm_split_at q i hk]
    linarith [esymm_erase_nonneg_of_nonneg hq i k]

private lemma esymm_add_one_le_sum_mul_esymm {m : ℕ} (s : Finset (Fin m)) {q : Fin m → ℝ}
    (hq : ∀ j, 0 ≤ q j) (r : ℕ) :
    (s.val.map q).esymm (r + 1) ≤ (∑ j ∈ s, q j) * (s.val.map q).esymm r := by
  by_cases hm : m = 0
  · subst hm
    have hs : s = ∅ := Finset.eq_empty_of_forall_notMem fun x ↦ Fin.elim0 x
    subst hs
    have hempty : Finset.powersetCard (r + 1) (∅ : Finset (Fin 0)) = ∅ := by
      ext t
      simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty, iff_false,
        not_and]
      rintro rfl
      simp
    rw [Finset.esymm_map_val, hempty, Finset.sum_empty, Finset.sum_empty, zero_mul]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  rw [Finset.esymm_map_val, Finset.esymm_map_val, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  let f : Finset (Fin m) → Fin m × Finset (Fin m) := fun S ↦
    if hS : S.Nonempty then (S.min' hS, S.erase (S.min' hS)) else (⟨0, hm_pos⟩, ∅)
  refine Finset.sum_le_sum_of_injOn f ?_ ?_ ?_ ?_
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hS₁ hS₂
    have hSne₁ : S₁.Nonempty := Finset.card_pos.mp (hS₁.2 ▸ Nat.succ_pos r)
    have hSne₂ : S₂.Nonempty := Finset.card_pos.mp (hS₂.2 ▸ Nat.succ_pos r)
    have hf₁ : f S₁ = (S₁.min' hSne₁, S₁.erase (S₁.min' hSne₁)) := dite_eq_left hSne₁
    have hf₂ : f S₂ = (S₂.min' hSne₂, S₂.erase (S₂.min' hSne₂)) := dite_eq_left hSne₂
    rw [hf₁, hf₂, Prod.mk.injEq] at heq
    rcases heq with ⟨h1, h2⟩
    have hmem2 : S₂.min' hSne₂ ∈ S₁ := h1 ▸ Finset.min'_mem S₁ hSne₁
    rw [h1] at h2
    rw [← Finset.insert_erase hmem2, h2, Finset.insert_erase (Finset.min'_mem S₂ hSne₂)]
  · intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨S, hS, rfl⟩ := hp
    rw [Finset.mem_powersetCard] at hS
    have hSne : S.Nonempty := Finset.card_pos.mp (hS.2 ▸ Nat.succ_pos r)
    have hmin_mem : S.min' hSne ∈ S := Finset.min'_mem S hSne
    have hf : f S = (S.min' hSne, S.erase (S.min' hSne)) := dite_eq_left hSne
    rw [hf, Finset.mem_product, Finset.mem_powersetCard]
    exact ⟨hS.1 hmin_mem, (Finset.erase_subset _ S).trans hS.1,
      Finset.card_erase_of_mem hmin_mem ▸ by omega⟩
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hSne : S.Nonempty := Finset.card_pos.mp (hS.2 ▸ Nat.succ_pos r)
    have hf : f S = (S.min' hSne, S.erase (S.min' hSne)) := dite_eq_left hSne
    rw [hf]
    exact (Finset.mul_prod_erase S q (Finset.min'_mem S hSne)).symm ▸ le_rfl
  · intro p _ _
    exact mul_nonneg (hq p.1) (Finset.prod_nonneg fun x _ ↦ hq x)

/-- Lower bound `1 / (∑ j, q j) ≤ e_{k-1}(q_{-i}) / e_k(q)` for nonnegative `q` with
`0 < e_k(q)` and `1 ≤ k`. -/
theorem esymm_erase_div_esymm_ge_inv_sum {m : ℕ} {q : Fin m → ℝ} (hq : ∀ j, 0 ≤ q j)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hpos : 0 < (Finset.univ.val.map q).esymm k) (i : Fin m) :
    1 / (∑ j : Fin m, q j) ≤
      ((Finset.univ.erase i).val.map q).esymm (k - 1) / (Finset.univ.val.map q).esymm k := by
  have hsum_pos : 0 < ∑ j : Fin m, q j := by
    by_contra hle
    push Not at hle
    have hzero : ∀ j : Fin m, q j = 0 := fun j ↦
      le_antisymm ((Finset.single_le_sum (fun x _ ↦ hq x) (Finset.mem_univ j)).trans hle) (hq j)
    rw [esymm_eq_sum_powersetCard_fin] at hpos
    have hzero_esymm :
        (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∏ j ∈ S, q j) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hcard : 0 < S.card := by rw [(Finset.mem_powersetCard.mp hS).2]; exact hk1
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard
      exact Finset.prod_eq_zero hj (hzero j)
    linarith
  rw [div_le_div_iff₀ hsum_pos hpos, one_mul]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk1)
  change (Finset.univ.val.map q).esymm (r + 1) ≤
    ((Finset.univ.erase i).val.map q).esymm ((r + 1) - 1) * ∑ j : Fin m, q j
  rw [Nat.add_sub_cancel]
  have hbound : ((Finset.univ.erase i).val.map q).esymm (r + 1) ≤
      (∑ j ∈ Finset.univ.erase i, q j) * ((Finset.univ.erase i).val.map q).esymm r :=
    esymm_add_one_le_sum_mul_esymm (Finset.univ.erase i) hq r
  have hsplit := esymm_split_at q i hk1
  change (Finset.univ.val.map q).esymm (r + 1) =
    q i * ((Finset.univ.erase i).val.map q).esymm ((r + 1) - 1) +
      ((Finset.univ.erase i).val.map q).esymm (r + 1) at hsplit
  rw [Nat.add_sub_cancel] at hsplit
  have hsum_split : q i + ∑ j ∈ Finset.univ.erase i, q j = ∑ j : Fin m, q j :=
    Finset.add_sum_erase Finset.univ q (Finset.mem_univ i)
  calc (Finset.univ.val.map q).esymm (r + 1)
      = q i * ((Finset.univ.erase i).val.map q).esymm r +
          ((Finset.univ.erase i).val.map q).esymm (r + 1) := hsplit
    _ ≤ q i * ((Finset.univ.erase i).val.map q).esymm r +
          (∑ j ∈ Finset.univ.erase i, q j) * ((Finset.univ.erase i).val.map q).esymm r := by
          linarith
    _ = (q i + ∑ j ∈ Finset.univ.erase i, q j) * ((Finset.univ.erase i).val.map q).esymm r := by
          ring
    _ = ((Finset.univ.erase i).val.map q).esymm r * ∑ j : Fin m, q j := by
          rw [hsum_split, mul_comm]

/-- **Dereziński–Yang combinatorial lower bound** on elementary symmetric polynomial ratios for
positive spectra: for `1 ≤ ℓ < k ≤ n` and `x : Fin n → ℝ` with `∀ i, 0 < x i`,
`((k - ℓ : ℕ) : ℝ) / ((k - ℓ - 1 : ℕ) + ∑ i : Fin n with ℓ ≤ i.1, x i / x ⟨n - 1, _⟩) ≤
  x ⟨n - 1, _⟩ * e_{k-1}(x_{-(n-1)}) / e_k(x)`. -/
theorem esymm_min_div_esymm_ge_block_ratio {n ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ < k) (hkn : k ≤ n)
    {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i) :
    ((k - ℓ : ℕ) : ℝ) /
        (((k - ℓ - 1 : ℕ) : ℝ) +
          ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ ℓ ≤ i.val),
            x i / x ⟨n - 1, by omega⟩) ≤
      x ⟨n - 1, by omega⟩ *
        ((Finset.univ.erase ⟨n - 1, by omega⟩).val.map x).esymm (k - 1) /
        (Finset.univ.val.map x).esymm k := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let B : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ ℓ ≤ i.val)
  let B' : Finset (Fin n) :=
    (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ ℓ ≤ i.val ∧ i ≠ last)
  have hℓn : ℓ ≤ n - 1 := by omega
  have hlast_B : last ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓn⟩
  have hlast_nB' : last ∉ B' := fun h ↦ (Finset.mem_filter.mp h).2.2 rfl
  have hB_eq : B = insert last B' := by
    ext i
    simp only [B, B', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun hi ↦ by by_cases hil : i = last <;> tauto,
      by rintro (rfl | ⟨hi, _⟩) <;> [exact hℓn; exact hi]⟩
  have hden1_pos : 0 < ((k - ℓ - 1 : ℕ) : ℝ) + ∑ i ∈ B, x i / x last := by
    have hsum_pos : 0 < ∑ i ∈ B, x i / x last :=
      Finset.sum_pos (fun i _ ↦ div_pos (hx_pos i) (hx_pos last)) ⟨last, hlast_B⟩
    linarith [Nat.cast_nonneg (α := ℝ) (k - ℓ - 1)]
  have hden2_pos : 0 < (Finset.univ.val.map x).esymm k := by
    rw [esymm_eq_sum_powersetCard_fin]
    have hcard_univ : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
    obtain ⟨S₀, _, hS₀⟩ := Finset.exists_subset_card_eq (hcard_univ ▸ hkn)
    exact Finset.sum_pos' (fun S _ ↦ Finset.prod_nonneg fun i _ ↦ (hx_pos i).le)
      ⟨S₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₀⟩,
        Finset.prod_pos fun i _ ↦ hx_pos i⟩
  rw [div_le_div_iff₀ hden1_pos hden2_pos]
  have hmul_last : (((k - ℓ - 1 : ℕ) : ℝ) + ∑ i ∈ B, x i / x last) * x last =
      ((k - ℓ : ℕ) : ℝ) * x last + ∑ i ∈ B', x i := by
    rw [add_mul, hB_eq, Finset.sum_insert hlast_nB', add_mul, Finset.sum_mul,
      div_mul_cancel₀ _ (hx_pos last).ne']
    have hsum_B' : ∑ i ∈ B', (x i / x last) * x last = ∑ i ∈ B', x i :=
      Finset.sum_congr rfl fun i _ ↦ div_mul_cancel₀ _ (hx_pos last).ne'
    have hcast_kl : ((k - ℓ - 1 : ℕ) : ℝ) + 1 = ((k - ℓ : ℕ) : ℝ) := by
      have h1 : k - ℓ - 1 + 1 = k - ℓ := by omega
      exact_mod_cast h1
    rw [hsum_B']
    linear_combination x last * hcast_kl
  have hdouble : ((k - ℓ : ℕ) : ℝ) * ((Finset.univ.erase last).val.map x).esymm k ≤
      (∑ i ∈ B', x i) * ((Finset.univ.erase last).val.map x).esymm (k - 1) := by
    rw [esymm_erase_eq_sum_powersetCard_fin, esymm_erase_eq_sum_powersetCard_fin,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    let dom := (B' ×ˢ (Finset.univ.erase last : Finset (Fin n)).powersetCard (k - 1)).filter
      (fun p : Fin n × Finset (Fin n) ↦ p.1 ∉ p.2)
    have hsub_le : ∑ p ∈ dom, x p.1 * ∏ t ∈ p.2, x t ≤
        ∑ p ∈ B' ×ˢ (Finset.univ.erase last : Finset (Fin n)).powersetCard (k - 1),
          x p.1 * ∏ t ∈ p.2, x t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun p _ _ ↦ mul_nonneg (hx_pos p.1).le (Finset.prod_nonneg fun t _ ↦ (hx_pos t).le)
    have hbij : ∑ p ∈ dom, x p.1 * ∏ t ∈ p.2, x t =
        ∑ S ∈ (Finset.univ.erase last : Finset (Fin n)).powersetCard k,
          ∑ j ∈ S ∩ B', ∏ s ∈ S, x s := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij' (fun p _ ↦ ⟨insert p.1 p.2, p.1⟩) (fun q _ ↦ (q.2, q.1.erase q.2))
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨j, T⟩ hp
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hp
        rcases hp with ⟨⟨hjB', hTsub, hTcard⟩, hjT⟩
        have hj_ne : j ≠ last := (Finset.mem_filter.mp hjB').2.2
        have hSsub : insert j T ⊆ Finset.univ.erase last :=
          Finset.insert_subset_iff.mpr ⟨Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ _⟩, hTsub⟩
        have hScard : (insert j T).card = k := by
          rw [Finset.card_insert_of_notMem hjT, hTcard]
          omega
        exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩,
          Finset.mem_inter.mpr ⟨Finset.mem_insert_self j T, hjB'⟩⟩
      · rintro ⟨S, j⟩ hq
        rw [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_inter] at hq
        rcases hq with ⟨⟨hSsub, hScard⟩, hjS, hjB'⟩
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
        exact ⟨⟨hjB', (Finset.erase_subset j S).trans hSsub,
          Finset.card_erase_of_mem hjS ▸ by omega⟩, Finset.notMem_erase j S⟩
      · rintro ⟨j, T⟩ hp
        rw [Finset.mem_filter] at hp
        exact Prod.ext rfl (Finset.erase_insert hp.2)
      · rintro ⟨S, j⟩ hq
        rw [Finset.mem_sigma, Finset.mem_inter] at hq
        exact Sigma.ext (Finset.insert_erase hq.2.1) (heq_of_eq rfl)
      · rintro ⟨j, T⟩ hp
        rw [Finset.mem_filter] at hp
        exact (Finset.prod_insert hp.2).symm
    refine le_trans (Finset.sum_le_sum fun S hS ↦ ?_) (hbij ▸ hsub_le)
    rw [Finset.mem_powersetCard] at hS
    rcases hS with ⟨hSsub, hScard⟩
    let A : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ i.val < ℓ)
    have hA_card : A.card ≤ ℓ := by
      let emb : Fin ℓ ↪ Fin n :=
        ⟨fun i ↦ ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
      have hsub : A ⊆ Finset.univ.map emb := by
        intro i hi
        rw [Finset.mem_filter] at hi
        exact Finset.mem_map.mpr ⟨⟨i.val, hi.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    have hS_part : S ⊆ (S ∩ A) ∪ (S ∩ B') := by
      intro i hiS
      have hi_ne : i ≠ last := (Finset.mem_erase.mp (hSsub hiS)).1
      by_cases hil : i.val < ℓ
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hiS,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hiS,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hil, hi_ne⟩⟩)
    have hcard_SB' : k - ℓ ≤ (S ∩ B').card := by
      have hle1 : k ≤ (S ∩ A).card + (S ∩ B').card :=
        hScard ▸ (Finset.card_le_card hS_part).trans (Finset.card_union_le _ _)
      have hle2 : (S ∩ A).card ≤ ℓ := (Finset.card_le_card Finset.inter_subset_right).trans hA_card
      omega
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_SB')
      (Finset.prod_nonneg fun s _ ↦ (hx_pos s).le)
  have hsplit := esymm_split_at x last (by omega : 1 ≤ k)
  calc ((k - ℓ : ℕ) : ℝ) * (Finset.univ.val.map x).esymm k
      = ((k - ℓ : ℕ) : ℝ) *
          (x last * ((Finset.univ.erase last).val.map x).esymm (k - 1) +
            ((Finset.univ.erase last).val.map x).esymm k) := by rw [hsplit]
    _ = ((k - ℓ : ℕ) : ℝ) * x last * ((Finset.univ.erase last).val.map x).esymm (k - 1) +
          ((k - ℓ : ℕ) : ℝ) * ((Finset.univ.erase last).val.map x).esymm k := by ring
    _ ≤ ((k - ℓ : ℕ) : ℝ) * x last * ((Finset.univ.erase last).val.map x).esymm (k - 1) +
          (∑ i ∈ B', x i) * ((Finset.univ.erase last).val.map x).esymm (k - 1) := by
          linarith [hdouble]
    _ = (((k - ℓ : ℕ) : ℝ) * x last + ∑ i ∈ B', x i) *
          ((Finset.univ.erase last).val.map x).esymm (k - 1) := by ring
    _ = ((((k - ℓ - 1 : ℕ) : ℝ) + ∑ i ∈ B, x i / x last) * x last) *
          ((Finset.univ.erase last).val.map x).esymm (k - 1) := by rw [hmul_last]
    _ = x last * ((Finset.univ.erase last).val.map x).esymm (k - 1) *
          (((k - ℓ - 1 : ℕ) : ℝ) + ∑ i ∈ B, x i / x last) := by ring

end EsymmRatios

/-! ### 4. Tikhonov Push-Through and Simultaneous Orthogonal Diagonalization -/

section PushThroughAndCommute

private lemma posDef_mul_transpose_add_smul {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    (A * Aᵀ + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef := by
  have h1 : (A * Aᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      Matrix.posSemidef_conjTranspose_mul_self Aᵀ
  exact (Matrix.PosDef.one.smul hlam).posSemidef_add h1

private lemma posDef_transpose_mul_add_smul {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    (Aᵀ * A + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  simpa only [Matrix.transpose_transpose] using posDef_mul_transpose_add_smul Aᵀ hlam

/-- **Tikhonov-regularized Moore–Penrose push-through identity** for all `0 ≤ lam`:
`Aᵀ * (A * Aᵀ + lam • 1).pinv = (Aᵀ * A + lam • 1).pinv * Aᵀ`. -/
theorem transpose_mul_add_smul_pinv_eq_pinv_mul_transpose {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Aᵀ * (A * Aᵀ + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).pinv =
      (Aᵀ * A + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).pinv * Aᵀ := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp only [zero_smul, add_zero]
    have hL : Aᵀ * (A * Aᵀ).pinv = A.pinv := by
      have hT : ((Aᵀ)ᵀ * Aᵀ).pinv * (Aᵀ)ᵀ = (Aᵀ).pinv :=
        Matrix.pinv_transpose_mul_self_mul_transpose Aᵀ
      rw [Matrix.transpose_transpose] at hT
      have hconj := congrArg Matrix.transpose hT
      rw [Matrix.transpose_mul] at hconj
      have hpinv1 : (A * Aᵀ).pinvᵀ = (A * Aᵀ).pinv := by
        simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
          Matrix.transpose_transpose] using (Matrix.pinv_conjTranspose (A * Aᵀ)).symm
      have hpinv2 : (Aᵀ).pinvᵀ = A.pinv := by
        simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
          congrArg Matrix.transpose (Matrix.pinv_conjTranspose A)
      rwa [hpinv1, hpinv2] at hconj
    rw [hL, Matrix.pinv_transpose_mul_self_mul_transpose A]
  · let M : Matrix (Fin k) (Fin k) ℝ := A * Aᵀ + lam • 1
    let N : Matrix (Fin n) (Fin n) ℝ := Aᵀ * A + lam • 1
    have hM_pd : M.PosDef := posDef_mul_transpose_add_smul A hpos
    have hN_pd : N.PosDef := posDef_transpose_mul_add_smul A hpos
    have hM_unit : IsUnit M := hM_pd.isUnit
    have hN_unit : IsUnit N := hN_pd.isUnit
    rw [Matrix.IsUnit.pinv_eq_inv hM_unit, Matrix.IsUnit.pinv_eq_inv hN_unit]
    have hinter : N * Aᵀ = Aᵀ * M := by
      simp only [M, N, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    have hMinv : M * M⁻¹ = 1 :=
      Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM_unit)
    have hNinv : N⁻¹ * N = 1 :=
      Matrix.nonsing_inv_mul N ((Matrix.isUnit_iff_isUnit_det N).mp hN_unit)
    calc Aᵀ * M⁻¹
        = (N⁻¹ * N) * (Aᵀ * M⁻¹) := by rw [hNinv, Matrix.one_mul]
      _ = N⁻¹ * (N * Aᵀ) * M⁻¹ := by simp only [Matrix.mul_assoc]
      _ = N⁻¹ * (Aᵀ * M) * M⁻¹ := by rw [hinter]
      _ = N⁻¹ * Aᵀ * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
      _ = N⁻¹ * Aᵀ := by rw [hMinv, Matrix.mul_one]

/-- Positive semidefiniteness of the Tikhonov-regularized row-space projector
`Aᵀ * (A * Aᵀ + lam • 1).pinv * A` for all `0 ≤ lam`. -/
theorem posSemidef_transpose_mul_add_smul_pinv_mul {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (Aᵀ * (A * Aᵀ + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).pinv * A).PosSemidef := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp only [zero_smul, add_zero]
    have hpush := transpose_mul_add_smul_pinv_eq_pinv_mul_transpose A le_rfl
    simp only [zero_smul, add_zero, Matrix.pinv_transpose_mul_self_mul_transpose] at hpush
    rw [hpush]
    have hsymm : (A.pinv * A)ᴴ = A.pinv * A := (Matrix.isHermitian_pinv_mul A).eq
    have hidem : (A.pinv * A)ᴴ * (A.pinv * A) = A.pinv * A := by
      rw [hsymm, Matrix.mul_assoc, ← Matrix.mul_assoc A A.pinv A, Matrix.mul_pinv_mul_self]
    rw [← hidem]
    exact Matrix.posSemidef_conjTranspose_mul_self (A.pinv * A)
  · let M : Matrix (Fin k) (Fin k) ℝ := A * Aᵀ + lam • 1
    have hM_pd : M.PosDef := posDef_mul_transpose_add_smul A hpos
    rw [Matrix.IsUnit.pinv_eq_inv hM_pd.isUnit]
    have hMinv_psd : (M⁻¹).PosSemidef := hM_pd.inv.posSemidef
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      hMinv_psd.mul_mul_conjTranspose_same Aᵀ

/-- Contraction bound `0 ≤ 1 - Aᵀ * (A * Aᵀ + lam • 1).pinv * A` in the Loewner order for all
`0 ≤ lam`. -/
theorem posSemidef_one_sub_transpose_mul_add_smul_pinv_mul {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (1 - Aᵀ * (A * Aᵀ + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).pinv * A).PosSemidef := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp only [zero_smul, add_zero]
    have hpush := transpose_mul_add_smul_pinv_eq_pinv_mul_transpose A le_rfl
    simp only [zero_smul, add_zero, Matrix.pinv_transpose_mul_self_mul_transpose] at hpush
    rw [hpush]
    have hsymm : (A.pinv * A)ᴴ = A.pinv * A := (Matrix.isHermitian_pinv_mul A).eq
    have hidem : (1 - A.pinv * A)ᴴ * (1 - A.pinv * A) = 1 - A.pinv * A := by
      rw [conjTranspose_sub, conjTranspose_one, hsymm, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
        ← Matrix.mul_assoc A A.pinv A, Matrix.mul_pinv_mul_self, Matrix.one_mul]
      abel_nf
    rw [← hidem]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - A.pinv * A)
  · let M : Matrix (Fin k) (Fin k) ℝ := A * Aᵀ + lam • 1
    let N : Matrix (Fin n) (Fin n) ℝ := Aᵀ * A + lam • 1
    have hM_pd : M.PosDef := posDef_mul_transpose_add_smul A hpos
    have hN_pd : N.PosDef := posDef_transpose_mul_add_smul A hpos
    rw [Matrix.IsUnit.pinv_eq_inv hM_pd.isUnit]
    have hMinv : M⁻¹ * M = 1 :=
      Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit)
    have hNinv : N * N⁻¹ = 1 :=
      Matrix.mul_nonsing_inv N ((Matrix.isUnit_iff_isUnit_det N).mp hN_pd.isUnit)
    have hinter : A * N = M * A := by
      simp only [M, N, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    have hid : 1 - Aᵀ * M⁻¹ * A = lam • N⁻¹ := by
      calc 1 - Aᵀ * M⁻¹ * A
          = (1 - Aᵀ * M⁻¹ * A) * (N * N⁻¹) := by rw [hNinv, Matrix.mul_one]
        _ = (1 * N - Aᵀ * M⁻¹ * A * N) * N⁻¹ := by
            rw [← Matrix.mul_assoc, Matrix.sub_mul]
        _ = (N - Aᵀ * (M⁻¹ * M) * A) * N⁻¹ := by
            rw [Matrix.one_mul, Matrix.mul_assoc (Aᵀ * M⁻¹) A N, hinter,
              ← Matrix.mul_assoc (Aᵀ * M⁻¹) M A, Matrix.mul_assoc Aᵀ M⁻¹ M]
        _ = (N - Aᵀ * A) * N⁻¹ := by rw [hMinv, Matrix.mul_one]
        _ = (lam • (1 : Matrix (Fin n) (Fin n) ℝ)) * N⁻¹ := by
            have hsub : N - Aᵀ * A = lam • 1 := by simp [N]
            rw [hsub]
        _ = lam • N⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [hid]
    exact (hN_pd.inv.smul hpos).posSemidef

/-- Quadratic norm bound `‖(Aᵀ * (A * Aᵀ + lam • 1)⁻¹) *ᵥ y‖₂² ≤ (1 / lam) * ‖y‖₂²`
for `0 < lam`. -/
theorem dotProduct_mulVec_add_smul_inv_sq_le {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) ℝ) {lam : ℝ} (hlam : 0 < lam) (y : Fin k → ℝ) :
    let z := (Aᵀ * (A * Aᵀ + lam • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹) *ᵥ y
    dotProduct z z ≤ (1 / lam) * dotProduct y y := by
  intro z
  let M : Matrix (Fin k) (Fin k) ℝ := A * Aᵀ + lam • 1
  let u : Fin k → ℝ := M⁻¹ *ᵥ y
  have hM_pd : M.PosDef := posDef_mul_transpose_add_smul A hlam
  have hMinv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit)
  have hz : z = Aᵀ *ᵥ u := by
    simp only [z, u, M, Matrix.mulVec_mulVec]
  have hy : y = A *ᵥ z + lam • u := by
    have hMu : M *ᵥ u = y := by
      rw [Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec]
    calc y
        = M *ᵥ u := hMu.symm
      _ = (A * Aᵀ) *ᵥ u + (lam • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ u := by
          simp only [M, Matrix.add_mulVec]
      _ = A *ᵥ z + lam • u := by
          rw [← Matrix.mulVec_mulVec, ← hz, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hadj : dotProduct (A *ᵥ z) u = dotProduct z z := by
    calc dotProduct (A *ᵥ z) u
        = dotProduct u (A *ᵥ z) := dotProduct_comm _ _
      _ = dotProduct (u ᵥ* A) z := Matrix.dotProduct_mulVec u A z
      _ = dotProduct (Aᵀ *ᵥ u) z := by rw [← Matrix.mulVec_transpose]
      _ = dotProduct z z := by rw [← hz]
  have hcu : dotProduct u (A *ᵥ z) = dotProduct z z := by
    rw [dotProduct_comm, hadj]
  have hy_norm : dotProduct y y =
      dotProduct (A *ᵥ z) (A *ᵥ z) + 2 * lam * dotProduct z z + lam ^ 2 * dotProduct u u := by
    calc dotProduct y y
        = dotProduct (A *ᵥ z + lam • u) (A *ᵥ z + lam • u) := by rw [hy]
      _ = dotProduct (A *ᵥ z) (A *ᵥ z) + lam * dotProduct (A *ᵥ z) u +
            lam * dotProduct u (A *ᵥ z) + lam * (lam * dotProduct u u) := by
          simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          ring
      _ = dotProduct (A *ᵥ z) (A *ᵥ z) + 2 * lam * dotProduct z z + lam ^ 2 * dotProduct u u := by
          rw [hadj, hcu]
          ring
  have h1 : 0 ≤ dotProduct (A *ᵥ z) (A *ᵥ z) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have h2 : 0 ≤ lam ^ 2 * dotProduct u u :=
    mul_nonneg (sq_nonneg lam) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
  have h3 : 0 ≤ lam * dotProduct z z :=
    mul_nonneg hlam.le (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
  have hlam_le : lam * dotProduct z z ≤ dotProduct y y := by linarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hlam, mul_comm]
  exact hlam_le

/-- **Simultaneous orthogonal diagonalization of commuting real symmetric matrices**: for any
`A, B : Matrix (Fin m) (Fin m) ℝ` with `Aᵀ = A`, `Bᵀ = B`, and `A * B = B * A`, there exist an
orthogonal matrix `U` (`Uᵀ * U = 1` and `U * Uᵀ = 1`) and eigenvalue tuples `qA, qB : Fin m → ℝ`
with `Antitone qA` such that `A = U * diagonal qA * Uᵀ` and `B = U * diagonal qB * Uᵀ`. -/
theorem exists_orthogonal_diagonalize_commute {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ = A) (hB : Bᵀ = B) (hAB : A * B = B * A) :
    ∃ (U : Matrix (Fin m) (Fin m) ℝ) (qA qB : Fin m → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Antitone qA ∧
        A = U * diagonal qA * Uᵀ ∧ B = U * diagonal qB * Uᵀ := by
  classical
  let E := EuclideanSpace ℝ (Fin m)
  let T : Bool → E →ₗ[ℝ] E := fun b ↦ cond b A.toEuclideanLin B.toEuclideanLin
  have hAherm : A.IsHermitian := by simpa [Matrix.IsHermitian] using hA
  have hBherm : B.IsHermitian := by simpa [Matrix.IsHermitian] using hB
  have hT : ∀ b : Bool, (T b).IsSymmetric := by
    rintro (_ | _)
    · dsimp only [T, Bool.cond_false]
      rw [LinearMap.isSymmetric_iff_isSelfAdjoint]
      change LinearMap.adjoint (B.toEuclideanLin) = B.toEuclideanLin
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hBherm.eq]
    · dsimp only [T, Bool.cond_true]
      rw [LinearMap.isSymmetric_iff_isSelfAdjoint]
      change LinearMap.adjoint (A.toEuclideanLin) = A.toEuclideanLin
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hAherm.eq]
  have hC : Pairwise (fun a b : Bool ↦ Commute (T a) (T b)) := by
    rintro (_ | _) (_ | _) h
    · exact absurd rfl h
    · simpa [T, commute_iff_eq, Module.End.mul_eq_comp, ← Matrix.toLpLin_mul_same] using
        congrArg Matrix.toEuclideanLin hAB.symm
    · simpa [T, commute_iff_eq, Module.End.mul_eq_comp, ← Matrix.toLpLin_mul_same] using
        congrArg Matrix.toEuclideanLin hAB
    · exact absurd rfl h
  let V : (Bool → ℝ) → Submodule ℝ E := fun χ ↦ ⨅ b : Bool, Module.End.eigenspace (T b) (χ b)
  have hV : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hT hC
  have hO := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT
  let J := {χ : Bool → ℝ // V χ ≠ ⊥}
  let _ : Fintype J := hV.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hVJ : DirectSum.IsInternal fun χ : J ↦ V χ := DirectSum.isInternal_ne_bot_iff.mpr hV
  have hOJ := hO.comp (Subtype.val_injective (p := fun χ : Bool → ℝ ↦ V χ ≠ ⊥))
  let b0 : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E :=
    hVJ.subordinateOrthonormalBasis rfl hOJ
  let e0 : Fin m ≃ Fin (Module.finrank ℝ E) := Fintype.equivFinOfCardEq (by simp [E])
  let b1 : OrthonormalBasis (Fin m) ℝ E := b0.reindex e0.symm
  let χ : Fin m → (Bool → ℝ) := fun j ↦
    (hVJ.subordinateOrthonormalBasisIndex rfl (e0 j) hOJ).val
  have hb1_eig : ∀ (c : Bool) (j : Fin m), T c (b1 j) = χ j c • b1 j := by
    intro c j
    have hmem := hVJ.subordinateOrthonormalBasis_subordinate rfl (e0 j) hOJ
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    exact Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hmem c)
  let σ : Equiv.Perm (Fin m) := Tuple.sort (fun j ↦ - χ j true)
  let b : OrthonormalBasis (Fin m) ℝ E := b1.reindex σ.symm
  let qA : Fin m → ℝ := fun j ↦ χ (σ j) true
  let qB : Fin m → ℝ := fun j ↦ χ (σ j) false
  have hanti : Antitone qA := by
    intro i j hij
    have hmono := Tuple.monotone_sort (fun r : Fin m ↦ - χ r true) hij
    dsimp only [Function.comp_apply] at hmono
    linarith
  let s := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let U : Matrix (Fin m) (Fin m) ℝ := s.toMatrix b.toBasis
  have hU_unit : U ∈ Matrix.unitaryGroup (Fin m) ℝ :=
    (EuclideanSpace.basisFun (Fin m) ℝ).toMatrix_orthonormalBasis_mem_unitary b
  have hUTU : Uᵀ * U = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff'.mp hU_unit)
  have hUUT : U * Uᵀ = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hU_unit)
  have hstar : Uᵀ = b.toBasis.toMatrix s := by
    rw [← Matrix.mul_one Uᵀ, ← s.toMatrix_mul_toMatrix_flip b.toBasis,
      ← Matrix.mul_assoc, hUTU, Matrix.one_mul]
  have hdiag : ∀ (c : Bool) (M : Matrix (Fin m) (Fin m) ℝ),
      M.toEuclideanLin = T c → M = U * diagonal (fun j ↦ χ (σ j) c) * Uᵀ := by
    intro c M hM
    have hM_mat : M = LinearMap.toMatrix s s M.toEuclideanLin := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
    have hconj : Uᵀ * M * U = diagonal (fun j ↦ χ (σ j) c) := by
      rw [hstar, hM_mat, hM, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
      ext i j
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.reindex_apply, Equiv.symm_symm, hb1_eig c (σ j), map_smul,
        smul_apply, smul_eq_mul]
      have hre : (b.toBasis.repr (b1 (σ j))) i = if i = j then 1 else 0 := by
        have hbj : (b.toBasis j : E) = b1 (σ j) := by
          simp [b]
        rw [← hbj, b.toBasis.repr_self, Finsupp.single_apply]
      rw [hre, Matrix.diagonal_apply]
      split_ifs with h <;> simp [h]
    calc M
        = (U * Uᵀ) * M * (U * Uᵀ) := by rw [hUUT, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᵀ * M * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun j ↦ χ (σ j) c) * Uᵀ := by rw [hconj]
  exact ⟨U, qA, qB, hUTU, hUUT, hanti, hdiag true A rfl, hdiag false B rfl⟩

end PushThroughAndCommute

/-! ### 5. Concrete `Fin 3` Witnesses -/

section Witnesses

/-- Concrete `3 × 3` witness for the spectral Cauchy–Binet adjugate sum identity at `k = 2`. -/
theorem sum_rowSelect_adjugate_fin_three_witness :
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
    (∑ S ∈ ((Finset.univ : Finset (Fin 3)).powersetCard 2).attach,
      (rowSelect (R := ℝ)
          (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2).toEmbedding)ᵀ *
        (M.submatrix (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2)
          (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2)).adjugate *
        rowSelect (R := ℝ)
          (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2).toEmbedding) =
      Matrix.diagonal ![5, 4, 3] := by
  intro M
  have hspec : M = (1 : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal ![1, 2, 3] *
      (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
    simp [M]
  rw [sum_rowSelect_adjugate_submatrix_eq_orthogonal_spectral M 1 ![1, 2, 3]
    (by simp) (by simp) hspec (by norm_num) (by norm_num)]
  simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Finset.esymm_map_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Finset.powersetCard_one, Fin.sum_univ_three] <;> norm_num

/-- Concrete `Fin 3` witness verifying the Dereziński–Yang elementary symmetric ratio bound
`1 / 3 ≤ 3 / 7` for `x = (4, 2, 1)`, `k = 2`, and `ℓ = 1`. -/
theorem esymm_min_div_esymm_fin_three_witness :
    let x : Fin 3 → ℝ := ![4, 2, 1]
    ((2 - 1 : ℕ) : ℝ) /
        (((2 - 1 - 1 : ℕ) : ℝ) +
          ∑ i ∈ (Finset.univ : Finset (Fin 3)).filter (fun i : Fin 3 ↦ 1 ≤ i.val),
            x i / x ⟨3 - 1, by norm_num⟩) ≤
      x ⟨3 - 1, by norm_num⟩ *
        ((Finset.univ.erase ⟨3 - 1, by norm_num⟩).val.map x).esymm (2 - 1) /
        (Finset.univ.val.map x).esymm 2 :=
  esymm_min_div_esymm_ge_block_ratio (n := 3) (ℓ := 1) (k := 2)
    (by norm_num) (by norm_num) (by norm_num) (fun i ↦ by fin_cases i <;> norm_num)

end Witnesses

end Matrix
