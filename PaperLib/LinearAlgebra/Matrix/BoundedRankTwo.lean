module

public import PaperLib.LinearAlgebra.Matrix.BoundedRankSubspace

import PaperLib.LinearAlgebra.Matrix.BlockCompletion.RankNormal
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Classification of Matrix Subspaces of Bounded Rank at Most Two

This module proves the Atkinson--Lloyd and Eisenbud--Harris structural classification of linear
subspaces of $n \times n$ matrices of bounded rank at most $2$ over any infinite field $K$,
using standard Lean axioms.

## Main declarations

* `Matrix.exists_areSubspaceEquiv_of_rank_le_two`: over any infinite field $K$, every linear
  subspace of $M_n(K)$ all of whose elements have rank at most $2$ is left-right
  $\mathrm{GL}_n \times \mathrm{GL}_n$-equivalent to a subspace of `compressionSubspace K n 2 0`,
  `compressionSubspace K n 0 2`, or `compressionSubspace K n 1 1`, or to `skewThreeSubspace K n`
  (with $3 \le n$).

## References

* Annika Holtrup, Jeroen Zuiddam, *Concise tensors with maximal symmetries*, arXiv:2609.17280
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open Module

private def skewThreeElem {R : Type*} [Ring R] (n : ℕ) (v : Fin 3 → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then v 0
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then -v 0
    else if (i : ℕ) = 0 ∧ (j : ℕ) = 2 then v 1
    else if (i : ℕ) = 2 ∧ (j : ℕ) = 0 then -v 1
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 2 then v 2
    else if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then -v 2
    else 0

private lemma skewThreeElem_mem {R : Type*} [Ring R] (n : ℕ) (v : Fin 3 → R) :
    skewThreeElem n v ∈ skewThreeSubspace R n := by
  have hsupp : ∀ i j : Fin n, (3 ≤ (i : ℕ) ∨ 3 ≤ (j : ℕ)) → skewThreeElem n v i j = 0 := by
    intro i j hij; simp only [skewThreeElem, of_apply]; split_ifs <;> first | rfl | omega
  rw [mem_skewThreeSubspace_iff]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, hsupp⟩
  · simp only [skewThreeElem, of_apply]; split_ifs <;> first | rfl | omega
  · by_cases h3 : 3 ≤ (i : ℕ) ∨ 3 ≤ (j : ℕ)
    · rw [hsupp i j h3, hsupp j i h3.symm, neg_zero]
    · push Not at h3
      have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 := by omega
      have hj : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 := by omega
      simp only [skewThreeElem, of_apply]
      rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;> simp [hi, hj]

private lemma poly_cubic_coeffs_eq_zero {K : Type*} [Field K] [Infinite K]
    {c₀ c₁ c₂ c₃ : K} (h : ∀ t : K, c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  let p : Polynomial K :=
    Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
      Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₃ * Polynomial.X ^ 3
  have hp : p = 0 := Polynomial.funext fun t ↦ by simpa [p] using h t
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [p] using congrArg (fun q ↦ q.coeff 0) hp
  · simpa [p] using congrArg (fun q ↦ q.coeff 1) hp
  · simpa [p] using congrArg (fun q ↦ q.coeff 2) hp
  · simpa [p] using congrArg (fun q ↦ q.coeff 3) hp

private lemma det_three_minor_eq_zero_of_rank_le_two {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A.rank ≤ 2)
    {i₀ i₁ i₂ j₀ j₁ j₂ : Fin n}
    (hi01 : i₀ ≠ i₁) (hi02 : i₀ ≠ i₂) (hi12 : i₁ ≠ i₂)
    (hj01 : j₀ ≠ j₁) (hj02 : j₀ ≠ j₂) (hj12 : j₁ ≠ j₂) :
    A i₀ j₀ * (A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁) -
      A i₀ j₁ * (A i₁ j₀ * A i₂ j₂ - A i₁ j₂ * A i₂ j₀) +
      A i₀ j₂ * (A i₁ j₀ * A i₂ j₁ - A i₁ j₁ * A i₂ j₀) = 0 := by
  let r : Fin 3 ↪ Fin n :=
    ⟨![i₀, i₁, i₂], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  let c : Fin 3 ↪ Fin n :=
    ⟨![j₀, j₁, j₂], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  have hdet := (Matrix.rank_le_iff_forall_det_submatrix_eq_zero (p := 2)).mp hA r c
  rw [Matrix.det_fin_three] at hdet
  change A i₀ j₀ * A i₁ j₁ * A i₂ j₂ - A i₀ j₀ * A i₁ j₂ * A i₂ j₁ -
    A i₀ j₁ * A i₁ j₀ * A i₂ j₂ + A i₀ j₁ * A i₁ j₂ * A i₂ j₀ +
    A i₀ j₂ * A i₁ j₀ * A i₂ j₁ - A i₀ j₂ * A i₁ j₁ * A i₂ j₀ = 0 at hdet
  linear_combination hdet

private lemma rankNormalForm_two_identities {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (hn : 3 ≤ n) (V : Submodule K (Matrix (Fin n) (Fin n) K))
    (hrank : ∀ M ∈ V, M.rank ≤ 2) (hE : Matrix.rankNormalForm K n n 2 ∈ V) :
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    (∀ A ∈ V, ∀ i j : Fin n, 2 ≤ (i : ℕ) → 2 ≤ (j : ℕ) → A i j = 0) ∧
    (∀ A ∈ V, ∀ i j : Fin n, 2 ≤ (i : ℕ) → 2 ≤ (j : ℕ) →
      A i0 j * A i i0 + A i1 j * A i i1 = 0) ∧
    (∀ A ∈ V, ∀ B ∈ V, ∀ i j : Fin n, 2 ≤ (i : ℕ) → 2 ≤ (j : ℕ) →
      A i0 j * B i i0 + A i1 j * B i i1 + B i0 j * A i i0 + B i1 j * A i i1 = 0) ∧
    (∀ A ∈ V, ∀ i j : Fin n, 2 ≤ (i : ℕ) → 2 ≤ (j : ℕ) →
      -(A i0 i0 * A i1 j * A i i1) + A i0 i1 * A i1 j * A i i0 +
        A i0 j * A i1 i0 * A i i1 - A i0 j * A i1 i1 * A i i0 = 0) := by
  intro i0 i1
  have h01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have hmain : ∀ A ∈ V, ∀ i j : Fin n, 2 ≤ (i : ℕ) → 2 ≤ (j : ℕ) →
      A i j = 0 ∧ A i0 j * A i i0 + A i1 j * A i i1 = 0 ∧
      -(A i0 i0 * A i1 j * A i i1) + A i0 i1 * A i1 j * A i i0 +
        A i0 j * A i1 i0 * A i i1 - A i0 j * A i1 i1 * A i i0 = 0 := by
    intro A hA i j hi hj
    have hi0 : i0 ≠ i := fun h ↦ by
      have := congrArg Fin.val h; dsimp [i0] at this; omega
    have hi1 : i1 ≠ i := fun h ↦ by
      have := congrArg Fin.val h; dsimp [i1] at this; omega
    have hj0 : i0 ≠ j := fun h ↦ by
      have := congrArg Fin.val h; dsimp [i0] at this; omega
    have hj1 : i1 ≠ j := fun h ↦ by
      have := congrArg Fin.val h; dsimp [i1] at this; omega
    let E := Matrix.rankNormalForm K n n 2
    have hpoly : ∀ t : K,
        0 + A i j * t +
          (A i j * (A i0 i0 + A i1 i1) - (A i0 j * A i i0 + A i1 j * A i i1)) * t ^ 2 +
          (A i0 i0 * (A i1 i1 * A i j - A i1 j * A i i1) -
            A i0 i1 * (A i1 i0 * A i j - A i1 j * A i i0) +
            A i0 j * (A i1 i0 * A i i1 - A i1 i1 * A i i0)) * t ^ 3 = 0 := by
      intro t
      have hdet := det_three_minor_eq_zero_of_rank_le_two
        (hrank _ (V.add_mem hE (V.smul_mem t hA))) h01 hi0 hi1 h01 hj0 hj1
      have e00 : (E + t • A) i0 i0 = 1 + t * A i0 i0 := by simp [E, i0]
      have e11 : (E + t • A) i1 i1 = 1 + t * A i1 i1 := by simp [E, i1]
      have e01 : (E + t • A) i0 i1 = t * A i0 i1 := by
        change E i0 i1 + t * A i0 i1 = _; simp [E, i0, i1]
      have e10 : (E + t • A) i1 i0 = t * A i1 i0 := by
        change E i1 i0 + t * A i1 i0 = _; simp [E, i0, i1]
      have e0j : (E + t • A) i0 j = t * A i0 j := by
        change E i0 j + t * A i0 j = _; simp [E, i0, show 0 ≠ (j : ℕ) by omega]
      have e1j : (E + t • A) i1 j = t * A i1 j := by
        change E i1 j + t * A i1 j = _; simp [E, i1, show 1 ≠ (j : ℕ) by omega]
      have ei0 : (E + t • A) i i0 = t * A i i0 := by
        change E i i0 + t * A i i0 = _; simp [E, i0, show (i : ℕ) ≠ 0 by omega]
      have ei1 : (E + t • A) i i1 = t * A i i1 := by
        change E i i1 + t * A i i1 = _; simp [E, i1, show (i : ℕ) ≠ 1 by omega]
      have eij : (E + t • A) i j = t * A i j := by
        change E i j + t * A i j = _; simp [E, show ¬ (i : ℕ) < 2 by omega]
      rw [e00, e11, e01, e10, e0j, e1j, ei0, ei1, eij] at hdet
      linear_combination hdet
    obtain ⟨_, hc1, hc2, hc3⟩ := poly_cubic_coeffs_eq_zero hpoly
    refine ⟨hc1, ?_, ?_⟩
    · rw [hc1] at hc2; linear_combination -hc2
    · rw [hc1] at hc3; linear_combination hc3
  refine ⟨fun A hA i j hi hj ↦ (hmain A hA i j hi hj).1,
    fun A hA i j hi hj ↦ (hmain A hA i j hi hj).2.1, fun A hA B hB i j hi hj ↦ ?_,
    fun A hA i j hi hj ↦ (hmain A hA i j hi hj).2.2⟩
  have hAB := (hmain (A + B) (V.add_mem hA hB) i j hi hj).2.1
  have hA2 := (hmain A hA i j hi hj).2.1
  have hB2 := (hmain B hB i j hi hj).2.1
  change (A i0 j + B i0 j) * (A i i0 + B i i0) +
    (A i1 j + B i1 j) * (A i i1 + B i i1) = 0 at hAB
  linear_combination hAB - hA2 - hB2

private def transposeEquivFin (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R ≃ₗ[R] Matrix (Fin n) (Fin n) R :=
  Matrix.transposeLinearEquiv (Fin n) (Fin n) R R

@[simp]
private lemma transposeEquivFin_apply {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : transposeEquivFin R n M = Mᵀ := rfl

private def glTranspose {R : Type*} [CommRing R] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) R) : Matrix.GeneralLinearGroup (Fin n) R where
  val := P.valᵀ
  inv := (P⁻¹).valᵀ
  val_inv := by
    rw [← Matrix.transpose_mul, show (P⁻¹).val * P.val = 1 from Units.inv_mul P,
      Matrix.transpose_one]
  inv_val := by
    rw [← Matrix.transpose_mul, show P.val * (P⁻¹).val = 1 from Units.mul_inv P,
      Matrix.transpose_one]

private lemma areSubspaceEquiv_transpose {R : Type*} [CommRing R] {n : ℕ}
    {V W : Submodule R (Matrix (Fin n) (Fin n) R)} (h : AreSubspaceEquiv V W) :
    AreSubspaceEquiv (V.map (transposeEquivFin R n).toLinearMap)
      (W.map (transposeEquivFin R n).toLinearMap) := by
  rcases areSubspaceEquiv_iff.mp h with ⟨P, Q, rfl⟩
  refine areSubspaceEquiv_iff.mpr ⟨glTranspose Q, glTranspose P, ?_⟩
  ext M
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, leftRightActionLinearEquiv_apply,
    transposeEquivFin_apply, glTranspose]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact ⟨Aᵀ, ⟨A, hA, rfl⟩, by simp [Matrix.transpose_mul, Matrix.mul_assoc]⟩
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact ⟨P.val * A * Q.val, ⟨A, hA, rfl⟩, by simp [Matrix.transpose_mul, Matrix.mul_assoc]⟩

private lemma map_transpose_compressionSubspace {R : Type*} [CommRing R] {n a b : ℕ} :
    (compressionSubspace R n a b).map (transposeEquivFin R n).toLinearMap =
      compressionSubspace R n b a := by
  ext M
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, transposeEquivFin_apply,
    mem_compressionSubspace_iff]
  constructor
  · rintro ⟨A, hA, rfl⟩ i j hi hj; exact hA j i hj hi
  · intro hM; exact ⟨Mᵀ, fun i j hi hj ↦ hM j i hj hi, Matrix.transpose_transpose M⟩

private lemma permGL_eq_one {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ.permMatrix R) * (σ⁻¹).permMatrix R = 1 ∧ (σ⁻¹).permMatrix R * σ.permMatrix R = 1 :=
  ⟨by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
   by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩

private def permGL {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix.GeneralLinearGroup (Fin n) R :=
  ⟨σ.permMatrix R, (σ⁻¹).permMatrix R, (permGL_eq_one σ).1, (permGL_eq_one σ).2⟩

private lemma sum_castLE_eq {R : Type*} [AddCommMonoid R] {m n : ℕ} (hm : m ≤ n)
    (f : Fin n → R) (hf : ∀ k : Fin n, m ≤ (k : ℕ) → f k = 0) :
    ∑ k : Fin n, f k = ∑ k : Fin m, f (Fin.castLE hm k) := by
  let s : Finset (Fin n) := Finset.univ.image (Fin.castLE hm)
  have hsub : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ∉ s → f k = 0 := by
    intro k _ hk; apply hf k; by_contra hlt; apply hk
    exact Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [← Finset.sum_subset (Finset.subset_univ s) hsub]
  dsimp only [s]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hm h)]

private def blockTopMat {R : Type*} [CommRing R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if hi : (i : ℕ) < m then
      if hj : (j : ℕ) < m then M ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if i = j then 1 else 0

private lemma blockTopMat_mul {R : Type*} [CommRing R] {m n : ℕ} (hm : m ≤ n)
    (A B : Matrix (Fin m) (Fin m) R) :
    blockTopMat (n := n) A * blockTopMat (n := n) B = blockTopMat (n := n) (A * B) := by
  ext i j; simp only [Matrix.mul_apply, blockTopMat, of_apply]
  by_cases hi : (i : ℕ) < m
  · by_cases hj : (j : ℕ) < m
    · simp only [hi, hj, ↓reduceDIte]
      rw [sum_castLE_eq hm _ (fun k hk ↦ by simp [show ¬ (k : ℕ) < m by omega])]
      simp [Fin.castLE]
    · simp only [hi, hj, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro k _; by_cases hk : (k : ℕ) < m <;> simp [hk]
  · simp only [hi, ↓reduceDIte]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro k _ hki; simp [Ne.symm hki]
    · intro habs; exact absurd (Finset.mem_univ _) habs

private def blockTopGL {R : Type*} [CommRing R] {m n : ℕ} (hm : m ≤ n)
    (M Minv : Matrix (Fin m) (Fin m) R) (h1 : M * Minv = 1) (h2 : Minv * M = 1) :
    Matrix.GeneralLinearGroup (Fin n) R where
  val := blockTopMat M
  inv := blockTopMat Minv
  val_inv := by
    rw [blockTopMat_mul hm, h1]
    ext i j; simp only [blockTopMat, of_apply, Matrix.one_apply]
    by_cases hi : (i : ℕ) < m
    · by_cases hj : (j : ℕ) < m
      · simp [hi, hj, Fin.ext_iff]
      · simp [hi, hj, show i ≠ j from fun h ↦ hj (h ▸ hi)]
    · simp [hi]
  inv_val := by
    rw [blockTopMat_mul hm, h2]
    ext i j; simp only [blockTopMat, of_apply, Matrix.one_apply]
    by_cases hi : (i : ℕ) < m
    · by_cases hj : (j : ℕ) < m
      · simp [hi, hj, Fin.ext_iff]
      · simp [hi, hj, show i ≠ j from fun h ↦ hj (h ▸ hi)]
    · simp [hi]

private lemma liftGLTopTwo_conj_rankNormalForm {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (P : Matrix.GeneralLinearGroup (Fin 2) R) :
    (blockTopGL hn (P⁻¹).val P.val (Units.inv_mul P) (Units.mul_inv P)).val *
      Matrix.rankNormalForm R n n 2 *
      (blockTopGL hn P.val (P⁻¹).val (Units.mul_inv P) (Units.inv_mul P)).val =
      Matrix.rankNormalForm R n n 2 := by
  let pad2 (X : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j ↦
      if hi : (i : ℕ) < 2 then if hj : (j : ℕ) < 2 then X ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  have hE : Matrix.rankNormalForm R n n 2 = pad2 1 := by
    ext i j; simp only [rankNormalForm_apply, pad2, of_apply, Matrix.one_apply, Fin.ext_iff]
    by_cases hi : (i : ℕ) < 2 <;> by_cases hj : (j : ℕ) < 2 <;> simp [hi, hj]; omega
  have hL : blockTopMat (n := n) (P⁻¹).val * pad2 1 = pad2 (P⁻¹).val := by
    ext i j; simp only [Matrix.mul_apply, blockTopMat, pad2, of_apply]
    by_cases hi : (i : ℕ) < 2
    · by_cases hj : (j : ℕ) < 2
      · simp only [hi, hj, ↓reduceDIte]
        rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro k _ hkj; have : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hkj (Fin.ext h)
          simp [this]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · simp only [hi, hj, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro k _; by_cases hk : (k : ℕ) < 2 <;> simp [hk]
    · simp only [hi, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro k _
      by_cases hk : i = k
      · subst hk; simp [hi]
      · simp [hk]
  have hR : pad2 (P⁻¹).val * blockTopMat (n := n) P.val = pad2 ((P⁻¹).val * P.val) := by
    ext i j; simp only [Matrix.mul_apply, blockTopMat, pad2, of_apply]
    by_cases hi : (i : ℕ) < 2
    · by_cases hj : (j : ℕ) < 2
      · simp only [hi, hj, ↓reduceDIte]
        rw [sum_castLE_eq hn _ (fun k hk ↦ by simp [show ¬ (k : ℕ) < 2 by omega])]
        simp [Fin.castLE]
      · simp only [hi, hj, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro k _; by_cases hk : (k : ℕ) < 2 <;> simp [hk]
    · simp [hi]
  change blockTopMat (n := n) (P⁻¹).val * Matrix.rankNormalForm R n n 2 *
    blockTopMat (n := n) P.val = _
  rw [hE, hL, hR, Units.inv_mul]

private lemma padThree_mul {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n)
    (P Q A : Matrix (Fin 3) (Fin 3) K) :
    let pad3 (X : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun i j ↦
        if hi : (i : ℕ) < 3 then if hj : (j : ℕ) < 3 then X ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
    blockTopMat P * pad3 A * blockTopMat Q = pad3 (P * A * Q) := by
  intro pad3
  have hL : ∀ X : Matrix (Fin 3) (Fin 3) K, blockTopMat P * pad3 X = pad3 (P * X) := by
    intro X; ext i j; simp only [Matrix.mul_apply, blockTopMat, pad3, of_apply]
    by_cases hi : (i : ℕ) < 3
    · by_cases hj : (j : ℕ) < 3
      · simp only [hi, hj, ↓reduceDIte]
        rw [sum_castLE_eq hn _ (fun k hk ↦ by simp [show ¬ (k : ℕ) < 3 by omega])]
        simp [Fin.castLE]
      · simp only [hi, hj, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro k _; by_cases hk : (k : ℕ) < 3 <;> simp [hk]
    · simp only [hi, ↓reduceDIte]; apply Finset.sum_eq_zero; intro k _
      by_cases hk : i = k
      · subst hk; simp [hi]
      · simp [hk]
  have hR : ∀ X : Matrix (Fin 3) (Fin 3) K, pad3 X * blockTopMat Q = pad3 (X * Q) := by
    intro X; ext i j; simp only [Matrix.mul_apply, blockTopMat, pad3, of_apply]
    by_cases hi : (i : ℕ) < 3
    · by_cases hj : (j : ℕ) < 3
      · simp only [hi, hj, ↓reduceDIte]
        rw [sum_castLE_eq hn _ (fun k hk ↦ by simp [show ¬ (k : ℕ) < 3 by omega])]
        simp [Fin.castLE]
      · simp only [hi, hj, ↓reduceDIte]
        apply Finset.sum_eq_zero; intro k _; by_cases hk : (k : ℕ) < 3 <;> simp [hk]
    · simp [hi]
  rw [hL A, hR (P * A)]

private def shearColGL {K : Type*} [Field K] {n : ℕ} (k₀ : Fin n) (α : Fin n → K)
    (hα : α k₀ = 0) : Matrix.GeneralLinearGroup (Fin n) K where
  val := 1 + Matrix.of fun i j ↦ if i = k₀ then α j else 0
  inv := 1 - Matrix.of fun i j ↦ if i = k₀ then α j else 0
  val_inv := by
    have hsq : (Matrix.of fun i j : Fin n ↦ if i = k₀ then α j else 0) *
        (Matrix.of fun i j : Fin n ↦ if i = k₀ then α j else 0) = 0 := by
      ext i j; simp only [Matrix.mul_apply, of_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero; intro k _
      by_cases hk : k = k₀
      · subst hk; simp [hα]
      · simp [hk]
    calc (1 + Matrix.of fun i j ↦ if i = k₀ then α j else 0) *
            (1 - Matrix.of fun i j ↦ if i = k₀ then α j else 0)
        = 1 - (Matrix.of fun i j ↦ if i = k₀ then α j else 0) *
            (Matrix.of fun i j ↦ if i = k₀ then α j else 0) := by noncomm_ring
      _ = 1 := by rw [hsq, sub_zero]
  inv_val := by
    have hsq : (Matrix.of fun i j : Fin n ↦ if i = k₀ then α j else 0) *
        (Matrix.of fun i j : Fin n ↦ if i = k₀ then α j else 0) = 0 := by
      ext i j; simp only [Matrix.mul_apply, of_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero; intro k _
      by_cases hk : k = k₀
      · subst hk; simp [hα]
      · simp [hk]
    calc (1 - Matrix.of fun i j ↦ if i = k₀ then α j else 0) *
            (1 + Matrix.of fun i j ↦ if i = k₀ then α j else 0)
        = 1 - (Matrix.of fun i j ↦ if i = k₀ then α j else 0) *
            (Matrix.of fun i j ↦ if i = k₀ then α j else 0) := by noncomm_ring
      _ = 1 := by rw [hsq, sub_zero]

private lemma mul_shearColGL_apply {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (k₀ : Fin n) (α : Fin n → K) (hα : α k₀ = 0) (i j : Fin n) :
    (A * (shearColGL k₀ α hα).val) i j = A i j + A i k₀ * α j := by
  change (A * (1 + Matrix.of fun r c ↦ if r = k₀ then α c else 0)) i j = _
  rw [Matrix.mul_add, Matrix.mul_one]
  change A i j + (A * Matrix.of fun r c ↦ if r = k₀ then α c else 0) i j = _
  congr 1; rw [Matrix.mul_apply, Finset.sum_eq_single k₀]
  · simp
  · intro k _ hk; simp [hk]
  · intro habs; exact absurd (Finset.mem_univ _) habs

private lemma rank_two_subcase_dep_upper_right {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (hn : 3 ≤ n) (V : Submodule K (Matrix (Fin n) (Fin n) K))
    (hrank : ∀ M ∈ V, M.rank ≤ 2) (hE : Matrix.rankNormalForm K n n 2 ∈ V)
    (hdep : ∃ c₀ c₁ : K, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
      ∀ A ∈ V, ∀ j : Fin n, 2 ≤ (j : ℕ) →
        c₀ * A ⟨0, by omega⟩ j + c₁ * A ⟨1, by omega⟩ j = 0) :
    ∃ W : Submodule K (Matrix (Fin n) (Fin n) K),
      AreSubspaceEquiv V W ∧
        (W ≤ compressionSubspace K n 2 0 ∨ W ≤ compressionSubspace K n 0 2 ∨
         W ≤ compressionSubspace K n 1 1) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hn2 : 2 ≤ n := by omega
  rcases hdep with ⟨c₀, c₁, hc_ne, hdep⟩
  have hexP2 : ∃ P₂ : Matrix.GeneralLinearGroup (Fin 2) K,
      (P₂⁻¹).val 1 0 = c₀ ∧ (P₂⁻¹).val 1 1 = c₁ := by
    by_cases hc1 : c₁ ≠ 0
    · let M : Matrix (Fin 2) (Fin 2) K := ![![1, 0], ![c₀, c₁]]
      refine ⟨(Matrix.GeneralLinearGroup.mkOfDetNeZero M
        (by rw [Matrix.det_fin_two]; simpa [M] using hc1))⁻¹, rfl, rfl⟩
    · have hc0 : c₀ ≠ 0 := hc_ne.resolve_right hc1
      have hc1' : c₁ = 0 := not_ne_iff.mp hc1
      let M : Matrix (Fin 2) (Fin 2) K := ![![0, 1], ![c₀, 0]]
      refine ⟨(Matrix.GeneralLinearGroup.mkOfDetNeZero M
        (by rw [Matrix.det_fin_two]; simpa [M] using hc0))⁻¹, rfl, by rw [hc1']; rfl⟩
  rcases hexP2 with ⟨P₂, hP2_0, hP2_1⟩
  let P_gl := blockTopGL hn2 (P₂⁻¹).val P₂.val (Units.inv_mul P₂) (Units.mul_inv P₂)
  let Q_gl := blockTopGL hn2 P₂.val (P₂⁻¹).val (Units.mul_inv P₂) (Units.inv_mul P₂)
  let V' := V.map (leftRightActionLinearEquiv P_gl Q_gl).toLinearMap
  have hEqV' : AreSubspaceEquiv V V' := areSubspaceEquiv_iff.mpr ⟨_, _, rfl⟩
  have hrank' : ∀ M ∈ V', M.rank ≤ 2 := hEqV'.forall_rank_le hrank
  have hE' : Matrix.rankNormalForm K n n 2 ∈ V' :=
    ⟨Matrix.rankNormalForm K n n 2, hE, by
      simp only [LinearEquiv.coe_toLinearMap, leftRightActionLinearEquiv_apply]
      exact liftGLTopTwo_conj_rankNormalForm hn2 P₂⟩
  have hrow1_zero : ∀ A' ∈ V', ∀ j : Fin n, 2 ≤ (j : ℕ) → A' i1 j = 0 := by
    rintro _ ⟨A, hA, rfl⟩ j hj
    simp only [LinearEquiv.coe_toLinearMap, leftRightActionLinearEquiv_apply]
    have hR : (P_gl.val * A * Q_gl.val) i1 j = (P_gl.val * A) i1 j := by
      simp only [Matrix.mul_apply, Q_gl, blockTopGL, blockTopMat, of_apply]
      rw [Finset.sum_eq_single j]
      · simp [show ¬ (j : ℕ) < 2 by omega]
      · intro k _ hkj; by_cases hk2 : (k : ℕ) < 2 <;>
          simp [hk2, hkj, show ¬ (j : ℕ) < 2 by omega]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    rw [hR]; simp only [Matrix.mul_apply, P_gl, blockTopGL, blockTopMat, of_apply, i1,
      show (1 : ℕ) < 2 by omega, ↓reduceDIte]
    rw [sum_castLE_eq hn2 _ (fun k hk ↦ by simp [show ¬ (k : ℕ) < 2 by omega]),
      Fin.sum_univ_two]
    simp only [Fin.castLE]
    change (P₂⁻¹).val 1 0 * A i0 j + (P₂⁻¹).val 1 1 * A i1 j = 0
    rw [hP2_0, hP2_1]; exact hdep A hA j hj
  obtain ⟨h22, ht2, hpol, ht3⟩ := rankNormalForm_two_identities hn V' hrank' hE'
  by_cases hrow0_all : ∀ A ∈ V', ∀ j : Fin n, 2 ≤ (j : ℕ) → A i0 j = 0
  · refine ⟨V', hEqV', Or.inr (Or.inl ?_)⟩
    intro A hA; rw [mem_compressionSubspace_iff]; intro i j _ hj
    by_cases hi : 2 ≤ (i : ℕ)
    · exact h22 A hA i j hi hj
    · rcases show i = i0 ∨ i = i1 by simp only [Fin.ext_iff, i0, i1]; omega with rfl | rfl
      · exact hrow0_all A hA j hj
      · exact hrow1_zero A hA j hj
  · push Not at hrow0_all
    rcases hrow0_all with ⟨B₀, hB₀, j₀, hj₀, hB₀_ne⟩
    let B := (B₀ i0 j₀)⁻¹ • B₀
    have hB : B ∈ V' := V'.smul_mem _ hB₀
    have hB_j0 : B i0 j₀ = 1 := inv_mul_cancel₀ hB₀_ne
    have hB_i0 : ∀ i : Fin n, 2 ≤ (i : ℕ) → B i i0 = 0 := fun i hi ↦ by
      have h := ht2 B hB i j₀ hi hj₀
      rw [hB_j0, one_mul, hrow1_zero B hB j₀ hj₀, zero_mul, add_zero] at h; exact h
    have hcol0_zero : ∀ A ∈ V', ∀ i : Fin n, 2 ≤ (i : ℕ) → A i i0 = 0 := fun A hA i hi ↦ by
      have h := hpol A hA B hB i j₀ hi hj₀
      rw [hB_i0 i hi, mul_zero, hrow1_zero A hA j₀ hj₀, zero_mul, hB_j0, one_mul,
        hrow1_zero B hB j₀ hj₀, zero_mul] at h
      simpa using h
    by_cases hcol1_all : ∀ A ∈ V', ∀ i : Fin n, 2 ≤ (i : ℕ) → A i i1 = 0
    · refine ⟨V', hEqV', Or.inl ?_⟩
      intro A hA; rw [mem_compressionSubspace_iff]; intro i j hi _
      by_cases hj : 2 ≤ (j : ℕ)
      · exact h22 A hA i j hi hj
      · rcases show j = i0 ∨ j = i1 by simp only [Fin.ext_iff, i0, i1]; omega with rfl | rfl
        · exact hcol0_zero A hA i hi
        · exact hcol1_all A hA i hi
    · push Not at hcol1_all
      rcases hcol1_all with ⟨C₀, hC₀, i₀_idx, hi₀_idx, hC₀_ne⟩
      let C := (C₀ i₀_idx i1)⁻¹ • C₀
      have hC : C ∈ V' := V'.smul_mem _ hC₀
      have hC_i1 : C i₀_idx i1 = 1 := inv_mul_cancel₀ hC₀_ne
      have ht3_prod : ∀ D ∈ V', D i0 j₀ * D i1 i0 * D i₀_idx i1 = 0 := fun D hD ↦ by
        have h := ht3 D hD i₀_idx j₀ hi₀_idx hj₀
        rw [hrow1_zero D hD j₀ hj₀, hcol0_zero D hD i₀_idx hi₀_idx] at h
        linear_combination h
      have hBC10 : B i1 i0 = 0 ∧ C i1 i0 = 0 := by
        have hpoly : ∀ y : K,
            B i1 i0 * B i₀_idx i1 +
              (B i1 i0 + B i1 i0 * C i0 j₀ * B i₀_idx i1 + C i1 i0 * B i₀_idx i1) * y +
              (B i1 i0 * C i0 j₀ + C i1 i0 + C i1 i0 * C i0 j₀ * B i₀_idx i1) * y ^ 2 +
              (C i1 i0 * C i0 j₀) * y ^ 3 = 0 := fun y ↦ by
          have hp := ht3_prod _ (V'.add_mem hB (V'.smul_mem y hC))
          change (B i0 j₀ + y * C i0 j₀) * (B i1 i0 + y * C i1 i0) *
            (B i₀_idx i1 + y * C i₀_idx i1) = 0 at hp
          rw [hB_j0, hC_i1] at hp; linear_combination hp
        obtain ⟨_, k1, k2, k3⟩ := poly_cubic_coeffs_eq_zero hpoly
        by_cases hCj : C i0 j₀ = 0
        · rw [hCj] at k1 k2
          have hC10 : C i1 i0 = 0 := by linear_combination k2
          rw [hC10] at k1; exact ⟨by linear_combination k1, hC10⟩
        · have hC10 : C i1 i0 = 0 := (mul_eq_zero.mp k3).resolve_right hCj
          rw [hC10] at k2
          exact ⟨(mul_eq_zero.mp (by linear_combination k2)).resolve_right hCj, hC10⟩
      have hA10_all : ∀ A ∈ V', A i1 i0 = 0 := by
        intro A hA; by_contra hA10_ne
        have hquad_x : ∀ y x : K,
            (A i0 j₀ + y * C i0 j₀ + x) * (A i₀_idx i1 + y + B i₀_idx i1 * x) = 0 := by
          intro y x
          have hp := ht3_prod _
            (V'.add_mem (V'.add_mem hA (V'.smul_mem x hB)) (V'.smul_mem y hC))
          change (A i0 j₀ + x * B i0 j₀ + y * C i0 j₀) *
            (A i1 i0 + x * B i1 i0 + y * C i1 i0) *
            (A i₀_idx i1 + x * B i₀_idx i1 + y * C i₀_idx i1) = 0 at hp
          rw [hB_j0, hC_i1, hBC10.1, hBC10.2] at hp
          have hp' : A i1 i0 * ((A i0 j₀ + y * C i0 j₀ + x) *
              (A i₀_idx i1 + y + B i₀_idx i1 * x)) = 0 := by linear_combination hp
          exact (mul_eq_zero.mp hp').resolve_left hA10_ne
        have hBi1_zero : B i₀_idx i1 = 0 := (poly_cubic_coeffs_eq_zero (K := K)
          (c₀ := A i0 j₀ * A i₀_idx i1) (c₁ := A i₀_idx i1 + A i0 j₀ * B i₀_idx i1)
          (c₂ := B i₀_idx i1) (c₃ := 0) fun x ↦ by linear_combination hquad_x 0 x).2.2.1
        have hcoeff_y : ∀ y : K, A i₀_idx i1 + y = 0 := fun y ↦
          (poly_cubic_coeffs_eq_zero (K := K)
            (c₀ := (A i0 j₀ + y * C i0 j₀) * (A i₀_idx i1 + y))
            (c₁ := A i₀_idx i1 + y) (c₂ := 0) (c₃ := 0) fun x ↦ by
              have hq := hquad_x y x; rw [hBi1_zero] at hq; linear_combination hq).2.1
        exact one_ne_zero (by linear_combination hcoeff_y 1 - hcoeff_y 0 : (1 : K) = 0)
      let σ : Equiv.Perm (Fin n) := Equiv.swap i0 i1
      let W := V'.map (leftRightActionLinearEquiv 1 (permGL σ)).toLinearMap
      refine ⟨W, hEqV'.trans (areSubspaceEquiv_iff.mpr ⟨1, permGL σ, rfl⟩), Or.inr (Or.inr ?_)⟩
      rintro _ ⟨A, hA, rfl⟩; rw [mem_compressionSubspace_iff]; intro i j hi hj
      simp only [LinearEquiv.coe_toLinearMap, leftRightActionLinearEquiv_apply, Units.val_one,
        Matrix.one_mul]
      change (A * σ.permMatrix K) i j = 0
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
      · have hperm : σ.permMatrix K (σ j) j = 1 := by simp [Equiv.Perm.permMatrix, σ]
        rw [hperm, mul_one]
        have hj_ne0 : j ≠ i0 := fun h ↦ by subst h; simp [i0] at hj
        have hσj_ne1 : σ j ≠ i1 := fun h ↦
          hj_ne0 (by have := congrArg σ h; simpa [σ] using this)
        by_cases hi2 : 2 ≤ (i : ℕ)
        · by_cases hσj2 : 2 ≤ (σ j : ℕ)
          · exact h22 A hA i (σ j) hi2 hσj2
          · have hσj0 : σ j = i0 := by
              rcases show (σ j : ℕ) = 0 ∨ (σ j : ℕ) = 1 by omega with h0 | h1
              · exact Fin.ext h0
              · exact absurd (Fin.ext h1) hσj_ne1
            rw [hσj0]; exact hcol0_zero A hA i hi2
        · obtain rfl : i = i1 := Fin.ext (by dsimp [i1]; omega)
          by_cases hσj2 : 2 ≤ (σ j : ℕ)
          · exact hrow1_zero A hA (σ j) hσj2
          · have hσj0 : σ j = i0 := by
              rcases show (σ j : ℕ) = 0 ∨ (σ j : ℕ) = 1 by omega with h0 | h1
              · exact Fin.ext h0
              · exact absurd (Fin.ext h1) hσj_ne1
            rw [hσj0]; exact hA10_all A hA
      · intro k _ hk
        have hne : σ k ≠ j := fun h ↦ hk (by rw [← h]; simp [σ])
        simp [Equiv.Perm.permMatrix, hne]
      · intro habs; exact absurd (Finset.mem_univ _) habs

private lemma upperRight_col_two_reduction {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (hn : 3 ≤ n) (V : Submodule K (Matrix (Fin n) (Fin n) K))
    (hrank : ∀ M ∈ V, M.rank ≤ 2) (hE : Matrix.rankNormalForm K n n 2 ∈ V)
    (h_ur_full : ¬ ∃ c₀ c₁ : K, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
      ∀ A ∈ V, ∀ j : Fin n, 2 ≤ (j : ℕ) →
        c₀ * A ⟨0, by omega⟩ j + c₁ * A ⟨1, by omega⟩ j = 0)
    (h_ll_ne : ∃ A ∈ V, ∃ i : Fin n, 2 ≤ (i : ℕ) ∧
      (A i ⟨0, by omega⟩ ≠ 0 ∨ A i ⟨1, by omega⟩ ≠ 0)) :
    ∃ Q : Matrix.GeneralLinearGroup (Fin n) K,
      Matrix.rankNormalForm K n n 2 * Q.val = Matrix.rankNormalForm K n n 2 ∧
      (∀ A ∈ V.map (leftRightActionLinearEquiv 1 Q).toLinearMap,
        ∀ r : Fin n, (r : ℕ) < 2 → ∀ j : Fin n, 3 ≤ (j : ℕ) → A r j = 0) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have hUR_det_of : ∀ W : Submodule K (Matrix (Fin n) (Fin n) K),
      (∀ M ∈ W, M.rank ≤ 2) → Matrix.rankNormalForm K n n 2 ∈ W →
      (∃ A ∈ W, ∃ i : Fin n, 2 ≤ (i : ℕ) ∧ (A i i0 ≠ 0 ∨ A i i1 ≠ 0)) →
      ∀ B ∈ W, ∀ k₀ k₁ : Fin n, 2 ≤ (k₀ : ℕ) → 2 ≤ (k₁ : ℕ) →
        B i0 k₀ * B i1 k₁ - B i0 k₁ * B i1 k₀ = 0 := by
    intro W hW hEW ⟨A, hA, i, hi, hAi⟩ B hB k₀ k₁ hk₀ hk₁
    obtain ⟨_, ht2W, hpolW, _⟩ := rankNormalForm_two_identities hn W hW hEW
    by_contra hdet2
    have hB_ll_zero : B i i0 = 0 ∧ B i i1 = 0 := by
      have eq0 := ht2W B hB i k₀ hi hk₀; have eq1 := ht2W B hB i k₁ hi hk₁
      have hx : (B i0 k₀ * B i1 k₁ - B i0 k₁ * B i1 k₀) * B i i0 = 0 := by
        linear_combination B i1 k₁ * eq0 - B i1 k₀ * eq1
      have hy : (B i0 k₀ * B i1 k₁ - B i0 k₁ * B i1 k₀) * B i i1 = 0 := by
        linear_combination -B i0 k₁ * eq0 + B i0 k₀ * eq1
      exact ⟨(mul_eq_zero.mp hx).resolve_left hdet2, (mul_eq_zero.mp hy).resolve_left hdet2⟩
    have eq0 := hpolW A hA B hB i k₀ hi hk₀; have eq1 := hpolW A hA B hB i k₁ hi hk₁
    rw [hB_ll_zero.1, hB_ll_zero.2] at eq0 eq1
    have hx : (B i0 k₀ * B i1 k₁ - B i0 k₁ * B i1 k₀) * A i i0 = 0 := by
      linear_combination B i1 k₁ * eq0 - B i1 k₀ * eq1
    have hy : (B i0 k₀ * B i1 k₁ - B i0 k₁ * B i1 k₀) * A i i1 = 0 := by
      linear_combination -B i0 k₁ * eq0 + B i0 k₀ * eq1
    rcases hAi with h0 | h1
    · exact h0 ((mul_eq_zero.mp hx).resolve_left hdet2)
    · exact h1 ((mul_eq_zero.mp hy).resolve_left hdet2)
  have hexB0 : ∃ B₀ ∈ V, ∃ j₀ : Fin n, 2 ≤ (j₀ : ℕ) ∧ B₀ i0 j₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact h_ur_full ⟨1, 0, Or.inl one_ne_zero, fun A hA j hj ↦ by rw [hall A hA j hj]; ring⟩
  rcases hexB0 with ⟨B₀, hB₀, j₀, hj₀, hB₀_ne⟩
  let σ := Equiv.swap j₀ i2
  let Q₁ := permGL (R := K) σ
  have hE_Q1 : Matrix.rankNormalForm K n n 2 * Q₁.val = Matrix.rankNormalForm K n n 2 := by
    ext i j; simp only [Matrix.mul_apply, Q₁, permGL]
    rw [Finset.sum_eq_single (σ j)]
    · have hperm : σ.permMatrix K (σ j) j = 1 := by simp [Equiv.Perm.permMatrix, σ]
      rw [hperm, mul_one, rankNormalForm_apply, rankNormalForm_apply]
      have hσ_fix : ∀ x : Fin n, (x : ℕ) < 2 → σ x = x := fun x hx ↦
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ by subst h; omega)
          (fun h ↦ by subst h; simp [i2] at hx)
      by_cases hi : (i : ℕ) < 2
      · by_cases hj : (j : ℕ) < 2
        · rw [hσ_fix j hj]
        · have hσj2 : ¬ (σ j : ℕ) < 2 := fun hlt ↦ by
            have := congrArg σ (hσ_fix (σ j) hlt)
            simp only [σ, Equiv.swap_apply_self] at this; rw [← this] at hj; exact hj hlt
          simp [show (i : ℕ) ≠ (σ j : ℕ) by omega, show (i : ℕ) ≠ (j : ℕ) by omega]
      · simp [hi]
    · intro k _ hk
      have hne : σ k ≠ j := fun h ↦ hk (by rw [← h]; simp [σ])
      simp [Equiv.Perm.permMatrix, hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  let V₁ := V.map (leftRightActionLinearEquiv 1 Q₁).toLinearMap
  have hE₁ : Matrix.rankNormalForm K n n 2 ∈ V₁ :=
    ⟨Matrix.rankNormalForm K n n 2, hE, by simp [leftRightActionLinearEquiv_apply, hE_Q1]⟩
  have h_ur_full₁ : ¬ ∃ c₀ c₁ : K, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
      ∀ A ∈ V₁, ∀ j : Fin n, 2 ≤ (j : ℕ) → c₀ * A i0 j + c₁ * A i1 j = 0 := by
    rintro ⟨c₀, c₁, hc, hall⟩; apply h_ur_full ⟨c₀, c₁, hc, fun A hA j hj ↦ ?_⟩
    have hj' : 2 ≤ (σ j : ℕ) := by
      by_cases h1 : j = j₀
      · subst h1; simp [σ, i2]
      · by_cases h2 : j = i2
        · subst h2; simpa [σ] using hj₀
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hj
    have h := hall _ ⟨A, hA, rfl⟩ (σ j) hj'
    simp only [LinearEquiv.coe_toLinearMap, leftRightActionLinearEquiv_apply, Units.val_one] at h
    have hmul : ∀ r : Fin n, ((1 : Matrix (Fin n) (Fin n) K) * A * Q₁.val) r (σ j) = A r j := by
      intro r; rw [Matrix.one_mul, Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [Q₁, permGL, Equiv.Perm.permMatrix, σ]
      · intro m _ hm; simp [Q₁, permGL, Equiv.Perm.permMatrix, σ.injective.ne hm]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    rwa [hmul i0, hmul i1] at h
  let B₁ : Matrix (Fin n) (Fin n) K :=
    (B₀ i0 j₀)⁻¹ • ((1 : Matrix (Fin n) (Fin n) K) * B₀ * Q₁.val)
  have hB₁_mem : B₁ ∈ V₁ :=
    V₁.smul_mem _ ⟨B₀, hB₀, by simp [leftRightActionLinearEquiv_apply]⟩
  have hB₁_02 : B₁ i0 i2 = 1 := by
    have hmul : ((1 : Matrix (Fin n) (Fin n) K) * B₀ * Q₁.val) i0 i2 = B₀ i0 j₀ := by
      rw [Matrix.one_mul, Matrix.mul_apply, Finset.sum_eq_single j₀]
      · simp [Q₁, permGL, Equiv.Perm.permMatrix, σ]
      · intro m _ hm
        have hne : σ m ≠ i2 := fun h ↦
          hm (by have := congrArg σ h; simpa [σ] using this)
        simp [Q₁, permGL, Equiv.Perm.permMatrix, hne]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    change (B₀ i0 j₀)⁻¹ * ((1 : Matrix (Fin n) (Fin n) K) * B₀ * Q₁.val) i0 i2 = 1
    rw [hmul, inv_mul_cancel₀ hB₀_ne]
  let α : Fin n → K := fun j ↦ if 3 ≤ (j : ℕ) then -B₁ i0 j else 0
  have hα2 : α i2 = 0 := by simp [α, i2]
  let Q₂ := shearColGL i2 α hα2
  have hE_Q2 : Matrix.rankNormalForm K n n 2 * Q₂.val = Matrix.rankNormalForm K n n 2 := by
    ext i j; rw [mul_shearColGL_apply]
    have : Matrix.rankNormalForm K n n 2 i i2 = 0 := by simp [rankNormalForm_apply, i2]; omega
    rw [this, zero_mul, add_zero]
  refine ⟨Q₁ * Q₂, ?_, ?_⟩
  · change Matrix.rankNormalForm K n n 2 * (Q₁.val * Q₂.val) = _
    rw [← Matrix.mul_assoc, hE_Q1, hE_Q2]
  · let V₂ := V₁.map (leftRightActionLinearEquiv 1 Q₂).toLinearMap
    have hV_eq : V.map (leftRightActionLinearEquiv 1 (Q₁ * Q₂)).toLinearMap = V₂ := by
      ext M; simp only [V₂, V₁, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
        leftRightActionLinearEquiv_apply, Units.val_one, Units.val_mul, Matrix.one_mul]
      exact ⟨fun ⟨A, hA, h⟩ ↦ ⟨A * Q₁.val, ⟨A, hA, rfl⟩, by simpa [Matrix.mul_assoc] using h⟩,
        fun ⟨_, ⟨A, hA, rfl⟩, h⟩ ↦ ⟨A, hA, by simpa [Matrix.mul_assoc] using h⟩⟩
    rw [hV_eq]
    have hEq₂ : AreSubspaceEquiv V V₂ := areSubspaceEquiv_iff.mpr ⟨1, Q₁ * Q₂, hV_eq.symm⟩
    have hrank₂ := hEq₂.forall_rank_le hrank
    have hE₂ : Matrix.rankNormalForm K n n 2 ∈ V₂ :=
      ⟨Matrix.rankNormalForm K n n 2, hE₁, by simp [leftRightActionLinearEquiv_apply, hE_Q2]⟩
    have h_ll_ne₂ : ∃ A ∈ V₂, ∃ i : Fin n, 2 ≤ (i : ℕ) ∧ (A i i0 ≠ 0 ∨ A i i1 ≠ 0) := by
      rcases h_ll_ne with ⟨A, hA, i, hi, hAi⟩
      refine ⟨A * (Q₁ * Q₂).val, ?_, i, hi, ?_⟩
      · rw [← hV_eq]; exact ⟨A, hA, by simp [leftRightActionLinearEquiv_apply]⟩
      · have hcol01 : ∀ c : Fin n, (c : ℕ) < 2 → (A * (Q₁ * Q₂).val) i c = A i c := by
          intro c hc
          have hmul_assoc : A * (Q₁ * Q₂).val = (A * Q₁.val) * Q₂.val := by
            change A * (Q₁.val * Q₂.val) = _; rw [Matrix.mul_assoc]
          rw [hmul_assoc, mul_shearColGL_apply, show α c = 0 by simp [α]; omega, mul_zero,
            add_zero, Matrix.mul_apply, Finset.sum_eq_single c]
          · have hσc : σ c = c := Equiv.swap_apply_of_ne_of_ne
              (fun h ↦ by subst h; omega) (fun h ↦ by subst h; simp [i2] at hc)
            simp [Q₁, permGL, Equiv.Perm.permMatrix, hσc]
          · intro m _ hm
            have hσc : σ c = c := Equiv.swap_apply_of_ne_of_ne
              (fun h ↦ by subst h; omega) (fun h ↦ by subst h; simp [i2] at hc)
            have hne : σ m ≠ c := fun h ↦ hm (σ.injective (h.trans hσc.symm))
            simp [Q₁, permGL, Equiv.Perm.permMatrix, hne]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        rw [hcol01 i0 (by simp [i0]), hcol01 i1 (by simp [i1])]; exact hAi
    have hUR_det₂ := hUR_det_of V₂ hrank₂ hE₂ h_ll_ne₂
    let B₂ := B₁ * Q₂.val
    have hB₂_mem : B₂ ∈ V₂ := ⟨B₁, hB₁_mem, by simp [B₂, leftRightActionLinearEquiv_apply]⟩
    have hB₂_02 : B₂ i0 i2 = 1 := by
      change (B₁ * Q₂.val) i0 i2 = 1
      rw [mul_shearColGL_apply, hα2, mul_zero, add_zero, hB₁_02]
    have hB₂_0j : ∀ j : Fin n, 3 ≤ (j : ℕ) → B₂ i0 j = 0 := fun j hj ↦ by
      change (B₁ * Q₂.val) i0 j = 0; rw [mul_shearColGL_apply, hB₁_02, one_mul]; simp [α, hj]
    have hB₂_1j : ∀ j : Fin n, 3 ≤ (j : ℕ) → B₂ i1 j = 0 := fun j hj ↦ by
      have hd := hUR_det₂ B₂ hB₂_mem i2 j (by simp [i2]) (by omega)
      rw [hB₂_02, one_mul, hB₂_0j j hj, zero_mul, sub_zero] at hd; exact hd
    have hexC₂ : ∃ C₂ ∈ V₂, ∃ j_c : Fin n, 2 ≤ (j_c : ℕ) ∧
        C₂ i1 j_c - B₂ i1 i2 * C₂ i0 j_c ≠ 0 := by
      by_contra hall; push Not at hall
      apply h_ur_full₁ ⟨-B₂ i1 i2, 1, Or.inr one_ne_zero, fun A₁ hA₁ j hj ↦ ?_⟩
      let A₂ := A₁ * Q₂.val
      have hA₂ : A₂ ∈ V₂ := ⟨A₁, hA₁, by simp [A₂, leftRightActionLinearEquiv_apply]⟩
      have hA₁_eq : ∀ r : Fin n, A₁ r j = A₂ r j - A₂ r i2 * α j := fun r ↦ by
        have h1 : A₂ r j = A₁ r j + A₁ r i2 * α j := mul_shearColGL_apply A₁ i2 α hα2 r j
        have hi2_eq : A₂ r i2 = A₁ r i2 := by
          change (A₁ * Q₂.val) r i2 = _; rw [mul_shearColGL_apply, hα2, mul_zero, add_zero]
        linear_combination -h1 + hi2_eq * α j
      rw [hA₁_eq i0, hA₁_eq i1]
      linear_combination hall A₂ hA₂ j hj - α j * hall A₂ hA₂ i2 (by simp [i2])
    rcases hexC₂ with ⟨C₂, hC₂_mem, j_c, hj_c, hC₂_indep⟩
    have hj_c_eq : j_c = i2 := by
      by_contra hj_c_ne
      have hj_c3 : 3 ≤ (j_c : ℕ) := by
        have : (j_c : ℕ) ≠ 2 := fun h ↦ hj_c_ne (Fin.ext h); omega
      have hdC := hUR_det₂ C₂ hC₂_mem i2 j_c (by simp [i2]) hj_c
      have hdBC :=
        hUR_det₂ (B₂ + C₂) (V₂.add_mem hB₂_mem hC₂_mem) i2 j_c (by simp [i2]) hj_c
      change (B₂ i0 i2 + C₂ i0 i2) * (B₂ i1 j_c + C₂ i1 j_c) -
        (B₂ i0 j_c + C₂ i0 j_c) * (B₂ i1 i2 + C₂ i1 i2) = 0 at hdBC
      rw [hB₂_02, hB₂_0j j_c hj_c3, hB₂_1j j_c hj_c3] at hdBC
      exact hC₂_indep (by linear_combination hdBC - hdC)
    subst hj_c_eq
    let C₂' := C₂ - C₂ i0 i2 • B₂
    have hC₂'_mem : C₂' ∈ V₂ := V₂.sub_mem hC₂_mem (V₂.smul_mem _ hB₂_mem)
    have hC₂'_02 : C₂' i0 i2 = 0 := by
      change C₂ i0 i2 - C₂ i0 i2 * B₂ i0 i2 = 0; rw [hB₂_02]; ring
    have hC₂'_12 : C₂' i1 i2 ≠ 0 := by
      change C₂ i1 i2 - C₂ i0 i2 * B₂ i1 i2 ≠ 0
      intro h; apply hC₂_indep; linear_combination h
    have hC₂'_0j : ∀ j : Fin n, 3 ≤ (j : ℕ) → C₂' i0 j = 0 := fun j hj ↦ by
      have hd := hUR_det₂ C₂' hC₂'_mem i2 j (by simp [i2]) (by omega)
      rw [hC₂'_02, zero_mul, zero_sub, neg_eq_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_right hC₂'_12
    have hC₂'_1j : ∀ j : Fin n, 3 ≤ (j : ℕ) → C₂' i1 j = 0 := fun j hj ↦ by
      have hd :=
        hUR_det₂ (B₂ + C₂') (V₂.add_mem hB₂_mem hC₂'_mem) i2 j (by simp [i2]) (by omega)
      change (B₂ i0 i2 + C₂' i0 i2) * (B₂ i1 j + C₂' i1 j) -
        (B₂ i0 j + C₂' i0 j) * (B₂ i1 i2 + C₂' i1 i2) = 0 at hd
      rw [hB₂_02, hC₂'_02, hB₂_0j j hj, hC₂'_0j j hj, hB₂_1j j hj] at hd
      linear_combination hd
    intro A hA r hr j hj
    have hdA := hUR_det₂ A hA i2 j (by simp [i2]) (by omega)
    have hdAB := hUR_det₂ (B₂ + A) (V₂.add_mem hB₂_mem hA) i2 j (by simp [i2]) (by omega)
    change (B₂ i0 i2 + A i0 i2) * (B₂ i1 j + A i1 j) -
      (B₂ i0 j + A i0 j) * (B₂ i1 i2 + A i1 i2) = 0 at hdAB
    rw [hB₂_02, hB₂_0j j hj, hB₂_1j j hj] at hdAB
    have hrelB : A i1 j - B₂ i1 i2 * A i0 j = 0 := by linear_combination hdAB - hdA
    have hdAC :=
      hUR_det₂ (C₂' + A) (V₂.add_mem hC₂'_mem hA) i2 j (by simp [i2]) (by omega)
    change (C₂' i0 i2 + A i0 i2) * (C₂' i1 j + A i1 j) -
      (C₂' i0 j + A i0 j) * (C₂' i1 i2 + A i1 i2) = 0 at hdAC
    rw [hC₂'_02, hC₂'_0j j hj, hC₂'_1j j hj] at hdAC
    have hA0j : A i0 j = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp (by linear_combination hdAC - hdA))).resolve_left hC₂'_12
    have hA1j : A i1 j = 0 := by rw [hA0j] at hrelB; linear_combination hrelB
    rcases show r = i0 ∨ r = i1 by simp only [Fin.ext_iff, i0, i1]; omega with rfl | rfl
    · exact hA0j
    · exact hA1j

private lemma topThree_skew_reduction {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (hn : 3 ≤ n) (V : Submodule K (Matrix (Fin n) (Fin n) K))
    (hrank : ∀ M ∈ V, M.rank ≤ 2) (hE : Matrix.rankNormalForm K n n 2 ∈ V)
    (hsupp : ∀ A ∈ V, ∀ i j : Fin n, (3 ≤ (i : ℕ) ∨ 3 ≤ (j : ℕ)) → A i j = 0)
    (h_ur_full : ¬ ∃ c₀ c₁ : K, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
      ∀ A ∈ V, c₀ * A ⟨0, by omega⟩ ⟨2, by omega⟩ + c₁ * A ⟨1, by omega⟩ ⟨2, by omega⟩ = 0)
    (h_ll_ne : ∃ A ∈ V, A ⟨2, by omega⟩ ⟨0, by omega⟩ ≠ 0 ∨
      A ⟨2, by omega⟩ ⟨1, by omega⟩ ≠ 0) :
    AreSubspaceEquiv V (skewThreeSubspace K n) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  obtain ⟨h22, ht2, hpol, _⟩ := rankNormalForm_two_identities hn V hrank hE
  have hex0 : ∃ B₀ ∈ V, B₀ i0 i2 ≠ 0 := by
    by_contra hall; push Not at hall
    exact h_ur_full ⟨1, 0, Or.inl one_ne_zero, fun A hA ↦ by rw [hall A hA]; ring⟩
  rcases hex0 with ⟨B_raw, hB_raw, hB_raw0⟩
  let B₁ := (B_raw i0 i2)⁻¹ • B_raw
  have hB₁ : B₁ ∈ V := V.smul_mem _ hB_raw
  have hB₁_02 : B₁ i0 i2 = 1 := inv_mul_cancel₀ hB_raw0
  have hex1 : ∃ C₀ ∈ V, C₀ i1 i2 - B₁ i1 i2 * C₀ i0 i2 ≠ 0 := by
    by_contra hall; push Not at hall
    exact h_ur_full ⟨-B₁ i1 i2, 1, Or.inr one_ne_zero, fun A hA ↦ by
      linear_combination hall A hA⟩
  rcases hex1 with ⟨C_raw, hC_raw, hC_raw1⟩
  let C_mid := C_raw - C_raw i0 i2 • B₁
  have hC_mid : C_mid ∈ V := V.sub_mem hC_raw (V.smul_mem _ hB₁)
  have hC_mid_02 : C_mid i0 i2 = 0 := by
    change C_raw i0 i2 - C_raw i0 i2 * B₁ i0 i2 = 0; rw [hB₁_02]; ring
  have hC_mid_12 : C_mid i1 i2 ≠ 0 := fun h ↦ hC_raw1 (by
    change C_raw i1 i2 - C_raw i0 i2 * B₁ i1 i2 = 0 at h; linear_combination h)
  let C := (C_mid i1 i2)⁻¹ • C_mid
  have hC : C ∈ V := V.smul_mem _ hC_mid
  have hC_02 : C i0 i2 = 0 := by
    change (C_mid i1 i2)⁻¹ * C_mid i0 i2 = 0; rw [hC_mid_02, mul_zero]
  have hC_12 : C i1 i2 = 1 := inv_mul_cancel₀ hC_mid_12
  let B := B₁ - B₁ i1 i2 • C
  have hB : B ∈ V := V.sub_mem hB₁ (V.smul_mem _ hC)
  have hB_02 : B i0 i2 = 1 := by
    change B₁ i0 i2 - B₁ i1 i2 * C i0 i2 = 1; rw [hB₁_02, hC_02]; ring
  have hB_12 : B i1 i2 = 0 := by
    change B₁ i1 i2 - B₁ i1 i2 * C i1 i2 = 0; rw [hC_12]; ring
  have hB_20 : B i2 i0 = 0 := by
    have h := ht2 B hB i2 i2 (by simp [i2]) (by simp [i2])
    rw [hB_02, hB_12] at h; linear_combination h
  have hC_21 : C i2 i1 = 0 := by
    have h := ht2 C hC i2 i2 (by simp [i2]) (by simp [i2])
    rw [hC_02, hC_12] at h; linear_combination h
  let β := B i2 i1
  have hC_20 : C i2 i0 = -β := by
    have h := hpol B hB C hC i2 i2 (by simp [i2]) (by simp [i2])
    rw [hB_02, hB_12, hC_02, hC_12, hB_20, hC_21] at h
    change 1 * C i2 i0 + 0 * 0 + 0 * 0 + 1 * β = 0 at h
    linear_combination h
  have hA_ll : ∀ A ∈ V, A i2 i0 = -β * A i1 i2 ∧ A i2 i1 = β * A i0 i2 := fun A hA ↦ by
    have h1 := hpol A hA B hB i2 i2 (by simp [i2]) (by simp [i2])
    have h2 := hpol A hA C hC i2 i2 (by simp [i2]) (by simp [i2])
    rw [hB_02, hB_12, hB_20] at h1; rw [hC_02, hC_12, hC_21, hC_20] at h2
    change A i0 i2 * 0 + A i1 i2 * β + 1 * A i2 i0 + 0 * A i2 i1 = 0 at h1
    change A i0 i2 * -β + A i1 i2 * 0 + 0 * A i2 i0 + 1 * A i2 i1 = 0 at h2
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  have hβ_ne : β ≠ 0 := fun hβ0 ↦ by
    rcases h_ll_ne with ⟨A, hA, hA0 | hA1⟩
    · exact hA0 (by rw [(hA_ll A hA).1, hβ0]; ring)
    · exact hA1 (by rw [(hA_ll A hA).2, hβ0]; ring)
  let E := Matrix.rankNormalForm K n n 2
  let B' := B - B i1 i1 • E
  let C' := C - C i0 i0 • E
  have hB' : B' ∈ V := V.sub_mem hB (V.smul_mem _ hE)
  have hC' : C' ∈ V := V.sub_mem hC (V.smul_mem _ hE)
  have hB'11 : B' i1 i1 = 0 := by change B i1 i1 - B i1 i1 * E i1 i1 = 0; simp [E, i1]
  have hC'00 : C' i0 i0 = 0 := by change C i0 i0 - C i0 i0 * E i0 i0 = 0; simp [E, i0]
  have hB'02 : B' i0 i2 = 1 := by
    change B i0 i2 - B i1 i1 * E i0 i2 = 1; simp [E, i0, i2, hB_02]
  have hB'12 : B' i1 i2 = 0 := by
    change B i1 i2 - B i1 i1 * E i1 i2 = 0; simp [E, i1, i2, hB_12]
  have hB'20 : B' i2 i0 = 0 := by
    change B i2 i0 - B i1 i1 * E i2 i0 = 0; simp [E, i0, i2, hB_20]
  have hB'21 : B' i2 i1 = β := by
    change B i2 i1 - B i1 i1 * E i2 i1 = β; simp [E, i1, i2]; rfl
  have hB'22 : B' i2 i2 = 0 := h22 B' hB' i2 i2 (by simp [i2]) (by simp [i2])
  have hC'02 : C' i0 i2 = 0 := by
    change C i0 i2 - C i0 i0 * E i0 i2 = 0; simp [E, i0, i2, hC_02]
  have hC'12 : C' i1 i2 = 1 := by
    change C i1 i2 - C i0 i0 * E i1 i2 = 1; simp [E, i1, i2, hC_12]
  have hC'20 : C' i2 i0 = -β := by
    change C i2 i0 - C i0 i0 * E i2 i0 = -β; simp [E, i0, i2, hC_20]
  have hC'21 : C' i2 i1 = 0 := by
    change C i2 i1 - C i0 i0 * E i2 i1 = 0; simp [E, i1, i2, hC_21]
  have hC'22 : C' i2 i2 = 0 := h22 C' hC' i2 i2 (by simp [i2]) (by simp [i2])
  have h01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have h02 : i0 ≠ i2 := by simp [Fin.ext_iff, i0, i2]
  have h12 : i1 ≠ i2 := by simp [Fin.ext_iff, i1, i2]
  have det_top3 : ∀ A ∈ V,
      A i0 i0 * (A i1 i1 * A i2 i2 - A i1 i2 * A i2 i1) -
        A i0 i1 * (A i1 i0 * A i2 i2 - A i1 i2 * A i2 i0) +
        A i0 i2 * (A i1 i0 * A i2 i1 - A i1 i1 * A i2 i0) = 0 :=
    fun A hA ↦ det_three_minor_eq_zero_of_rank_le_two (hrank A hA) h01 h02 h12 h01 h02 h12
  have hB'10 : B' i1 i0 = 0 := by
    have hd := det_top3 B' hB'
    rw [hB'11, hB'02, hB'12, hB'20, hB'21, hB'22] at hd
    exact (mul_eq_zero.mp (by linear_combination hd : β * B' i1 i0 = 0)).resolve_left hβ_ne
  have hC'01 : C' i0 i1 = 0 := by
    have hd := det_top3 C' hC'
    rw [hC'00, hC'02, hC'12, hC'20, hC'21, hC'22] at hd
    have h : β * C' i0 i1 = 0 := by linear_combination -hd
    exact (mul_eq_zero.mp h).resolve_left hβ_ne
  have hBC_rel : B' i0 i0 = C' i1 i0 ∧ C' i1 i1 = B' i0 i1 := by
    have hpoly : ∀ t : K,
        0 + (-β * (B' i0 i0 - C' i1 i0)) * t + (β * (C' i1 i1 - B' i0 i1)) * t ^ 2 +
          0 * t ^ 3 = 0 := fun t ↦ by
      have hd := det_top3 _ (V.add_mem hB' (V.smul_mem t hC'))
      change (B' i0 i0 + t * C' i0 i0) * ((B' i1 i1 + t * C' i1 i1) *
        (B' i2 i2 + t * C' i2 i2) - (B' i1 i2 + t * C' i1 i2) * (B' i2 i1 + t * C' i2 i1)) -
        (B' i0 i1 + t * C' i0 i1) * ((B' i1 i0 + t * C' i1 i0) * (B' i2 i2 + t * C' i2 i2) -
          (B' i1 i2 + t * C' i1 i2) * (B' i2 i0 + t * C' i2 i0)) +
        (B' i0 i2 + t * C' i0 i2) * ((B' i1 i0 + t * C' i1 i0) * (B' i2 i1 + t * C' i2 i1) -
          (B' i1 i1 + t * C' i1 i1) * (B' i2 i0 + t * C' i2 i0)) = 0 at hd
      rw [hC'00, hC'01, hB'02, hC'02, hB'10, hB'11, hB'12, hC'12, hB'20, hC'20, hB'21, hC'21,
        hB'22, hC'22] at hd
      linear_combination hd
    obtain ⟨_, c1, c2, _⟩ := poly_cubic_coeffs_eq_zero hpoly
    have h1 : β * (B' i0 i0 - C' i1 i0) = 0 := by linear_combination -c1
    have h2 : β * (C' i1 i1 - B' i0 i1) = 0 := by linear_combination c2
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hβ_ne),
      sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hβ_ne)⟩
  have hD_spanE : ∀ D ∈ V, D i0 i2 = 0 → D i1 i2 = 0 → D = D i0 i0 • E := by
    intro D hD hD02 hD12
    let D₀ := D - D i0 i0 • E
    have hD₀ : D₀ ∈ V := V.sub_mem hD (V.smul_mem _ hE)
    have hD₀00 : D₀ i0 i0 = 0 := by change D i0 i0 - D i0 i0 * E i0 i0 = 0; simp [E, i0]
    have hD₀02 : D₀ i0 i2 = 0 := by
      change D i0 i2 - D i0 i0 * E i0 i2 = 0; simp [E, i0, i2, hD02]
    have hD₀12 : D₀ i1 i2 = 0 := by
      change D i1 i2 - D i0 i0 * E i1 i2 = 0; simp [E, i1, i2, hD12]
    have hD₀20 : D₀ i2 i0 = 0 := by
      change D i2 i0 - D i0 i0 * E i2 i0 = 0
      simp [E, i0, i2, (hA_ll D hD).1, hD12]
    have hD₀21 : D₀ i2 i1 = 0 := by
      change D i2 i1 - D i0 i0 * E i2 i1 = 0
      simp [E, i1, i2, (hA_ll D hD).2, hD02]
    have hD₀22 : D₀ i2 i2 = 0 := h22 D₀ hD₀ i2 i2 (by simp [i2]) (by simp [i2])
    have hD₀10 : D₀ i1 i0 = 0 := by
      have hpoly : ∀ x : K, 0 + 0 * x + (β * D₀ i1 i0) * x ^ 2 + 0 * x ^ 3 = 0 := fun x ↦ by
        have hd := det_top3 _ (V.add_mem hD₀ (V.smul_mem x hB'))
        change (D₀ i0 i0 + x * B' i0 i0) * ((D₀ i1 i1 + x * B' i1 i1) *
          (D₀ i2 i2 + x * B' i2 i2) - (D₀ i1 i2 + x * B' i1 i2) * (D₀ i2 i1 + x * B' i2 i1)) -
          (D₀ i0 i1 + x * B' i0 i1) * ((D₀ i1 i0 + x * B' i1 i0) * (D₀ i2 i2 + x * B' i2 i2) -
            (D₀ i1 i2 + x * B' i1 i2) * (D₀ i2 i0 + x * B' i2 i0)) +
          (D₀ i0 i2 + x * B' i0 i2) * ((D₀ i1 i0 + x * B' i1 i0) * (D₀ i2 i1 + x * B' i2 i1) -
            (D₀ i1 i1 + x * B' i1 i1) * (D₀ i2 i0 + x * B' i2 i0)) = 0 at hd
        rw [hD₀00, hD₀02, hB'02, hB'10, hB'11, hD₀12, hB'12, hD₀20, hB'20, hD₀21, hB'21,
          hD₀22, hB'22] at hd
        linear_combination hd
      exact (mul_eq_zero.mp (poly_cubic_coeffs_eq_zero hpoly).2.2.1).resolve_left hβ_ne
    have hD₀01 : D₀ i0 i1 = 0 := by
      have hpoly : ∀ y : K, 0 + 0 * y + (-β * D₀ i0 i1) * y ^ 2 + 0 * y ^ 3 = 0 := fun y ↦ by
        have hd := det_top3 _ (V.add_mem hD₀ (V.smul_mem y hC'))
        change (D₀ i0 i0 + y * C' i0 i0) * ((D₀ i1 i1 + y * C' i1 i1) *
          (D₀ i2 i2 + y * C' i2 i2) - (D₀ i1 i2 + y * C' i1 i2) * (D₀ i2 i1 + y * C' i2 i1)) -
          (D₀ i0 i1 + y * C' i0 i1) * ((D₀ i1 i0 + y * C' i1 i0) * (D₀ i2 i2 + y * C' i2 i2) -
            (D₀ i1 i2 + y * C' i1 i2) * (D₀ i2 i0 + y * C' i2 i0)) +
          (D₀ i0 i2 + y * C' i0 i2) * ((D₀ i1 i0 + y * C' i1 i0) * (D₀ i2 i1 + y * C' i2 i1) -
            (D₀ i1 i1 + y * C' i1 i1) * (D₀ i2 i0 + y * C' i2 i0)) = 0 at hd
        rw [hD₀00, hC'00, hC'01, hD₀02, hC'02, hD₀10, hD₀12, hC'12, hD₀20, hC'20, hD₀21, hC'21,
          hD₀22, hC'22] at hd
        linear_combination hd
      have h := (poly_cubic_coeffs_eq_zero hpoly).2.2.1
      exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hβ_ne)
    have hD₀11 : D₀ i1 i1 = 0 := by
      have hpoly : ∀ x : K, 0 + 0 * x + (β * D₀ i1 i1) * x ^ 2 + 0 * x ^ 3 = 0 := fun x ↦ by
        have hd := det_top3 _ (V.add_mem hD₀ (V.smul_mem x (V.add_mem hB' hC')))
        change (D₀ i0 i0 + x * (B' i0 i0 + C' i0 i0)) *
          ((D₀ i1 i1 + x * (B' i1 i1 + C' i1 i1)) * (D₀ i2 i2 + x * (B' i2 i2 + C' i2 i2)) -
            (D₀ i1 i2 + x * (B' i1 i2 + C' i1 i2)) * (D₀ i2 i1 + x * (B' i2 i1 + C' i2 i1))) -
          (D₀ i0 i1 + x * (B' i0 i1 + C' i0 i1)) * ((D₀ i1 i0 + x * (B' i1 i0 + C' i1 i0)) *
            (D₀ i2 i2 + x * (B' i2 i2 + C' i2 i2)) - (D₀ i1 i2 + x * (B' i1 i2 + C' i1 i2)) *
              (D₀ i2 i0 + x * (B' i2 i0 + C' i2 i0))) +
          (D₀ i0 i2 + x * (B' i0 i2 + C' i0 i2)) * ((D₀ i1 i0 + x * (B' i1 i0 + C' i1 i0)) *
            (D₀ i2 i1 + x * (B' i2 i1 + C' i2 i1)) - (D₀ i1 i1 + x * (B' i1 i1 + C' i1 i1)) *
              (D₀ i2 i0 + x * (B' i2 i0 + C' i2 i0))) = 0 at hd
        rw [hD₀00, hC'00, hD₀01, hC'01, hD₀02, hB'02, hC'02, hD₀10, hB'10, hB'11, hD₀12, hB'12,
          hC'12, hD₀20, hB'20, hC'20, hD₀21, hB'21, hC'21, hD₀22, hB'22, hC'22,
          hBC_rel.1, hBC_rel.2] at hd
        linear_combination hd
      exact (mul_eq_zero.mp (poly_cubic_coeffs_eq_zero hpoly).2.2.1).resolve_left hβ_ne
    apply sub_eq_zero.mp; ext i j
    by_cases h3 : 3 ≤ (i : ℕ) ∨ 3 ≤ (j : ℕ)
    · exact hsupp D₀ hD₀ i j h3
    · push Not at h3
      have hi : i = i0 ∨ i = i1 ∨ i = i2 := by simp only [Fin.ext_iff, i0, i1, i2]; omega
      have hj : j = i0 ∨ j = i1 ∨ j = i2 := by simp only [Fin.ext_iff, i0, i1, i2]; omega
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> assumption
  let c10 := C' i1 i0; let b01 := B' i0 i1
  let P3 : Matrix (Fin 3) (Fin 3) K := ![![0, 1, 0], ![-1, 0, 0], ![0, 0, -β⁻¹]]
  let P3_inv : Matrix (Fin 3) (Fin 3) K := ![![0, -1, 0], ![1, 0, 0], ![0, 0, -β]]
  have hP3_1 : P3 * P3_inv = 1 := by
    ext a b; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;> simp [P3, P3_inv, inv_mul_cancel₀ hβ_ne]
  have hP3_2 : P3_inv * P3 = 1 := by
    ext a b; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;> simp [P3, P3_inv, mul_inv_cancel₀ hβ_ne]
  let Q3 : Matrix (Fin 3) (Fin 3) K := ![![1, 0, 0], ![0, 1, 0], ![-c10, -b01, -1]]
  have hQ3_1 : Q3 * Q3 = 1 := by
    ext a b; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;> simp [Q3]
  let P_gl := blockTopGL hn P3 P3_inv hP3_1 hP3_2
  let Q_gl := blockTopGL hn Q3 Q3 hQ3_1 hQ3_1
  refine areSubspaceEquiv_iff.mpr ⟨P_gl, Q_gl, ?_⟩
  let pad3 (X : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j ↦
      if hi : (i : ℕ) < 3 then if hj : (j : ℕ) < 3 then X ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  have hpad_eq : ∀ A ∈ V, pad3 (A.submatrix (Fin.castLE hn) (Fin.castLE hn)) = A := by
    intro A hA; ext i j; simp only [pad3, of_apply, submatrix_apply, Fin.castLE]
    by_cases hi : (i : ℕ) < 3
    · by_cases hj : (j : ℕ) < 3
      · simp [hi, hj]
      · simp [hi, hj, hsupp A hA i j (Or.inr (by omega))]
    · simp [hi, hsupp A hA i j (Or.inl (by omega))]
  have hpad_skew : ∀ X : Matrix (Fin 3) (Fin 3) K, ∀ v : Fin 3 → K,
      X = ![![0, v 0, v 1], ![-v 0, 0, v 2], ![-v 1, -v 2, 0]] →
      pad3 X = skewThreeElem n v := by
    intro X v hX; subst hX; ext i j; simp only [pad3, skewThreeElem, of_apply]
    by_cases hi : (i : ℕ) < 3
    · by_cases hj : (j : ℕ) < 3
      · simp only [hi, hj, ↓reduceDIte]
        rcases show (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 by omega with h1 | h1 | h1 <;>
          rcases show (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 by omega with h2 | h2 | h2 <;>
          simp [h1, h2]
      · simp only [hi, hj, ↓reduceDIte]; split_ifs <;> first | rfl | omega
    · simp only [hi, ↓reduceDIte]; split_ifs <;> first | rfl | omega
  let E3 : Matrix (Fin 3) (Fin 3) K := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]
  let B3 : Matrix (Fin 3) (Fin 3) K := ![![c10, b01, 1], ![0, 0, 0], ![0, β, 0]]
  let C3 : Matrix (Fin 3) (Fin 3) K := ![![0, 0, 0], ![c10, b01, 1], ![-β, 0, 0]]
  have hE3 : E.submatrix (Fin.castLE hn) (Fin.castLE hn) = E3 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [E3, E, Fin.castLE]
  have hB3 : B'.submatrix (Fin.castLE hn) (Fin.castLE hn) = B3 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [B3, Fin.castLE, hBC_rel.1, c10, b01,
      hB'02, hB'10, hB'11, hB'12, hB'20, hB'21, hB'22, i0, i1, i2]
  have hC3 : C'.submatrix (Fin.castLE hn) (Fin.castLE hn) = C3 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [C3, Fin.castLE, hBC_rel.2, c10, b01,
      hC'00, hC'01, hC'02, hC'12, hC'20, hC'21, hC'22, i0, i1, i2]
  have hPEQ : P_gl.val * E * Q_gl.val = skewThreeElem n ![1, 0, 0] := by
    change blockTopMat P3 * E * blockTopMat Q3 = _
    rw [← hpad_eq E hE, padThree_mul hn P3 Q3, hE3]
    refine hpad_skew _ _ (by
      ext a b; simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;> simp [P3, E3, Q3])
  have hPBQ : P_gl.val * B' * Q_gl.val = skewThreeElem n ![0, 0, 1] := by
    change blockTopMat P3 * B' * blockTopMat Q3 = _
    rw [← hpad_eq B' hB', padThree_mul hn P3 Q3, hB3]
    refine hpad_skew _ _ (by
      ext a b; simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;> simp [P3, B3, Q3, inv_mul_cancel₀ hβ_ne])
  have hPCQ : P_gl.val * C' * Q_gl.val = skewThreeElem n ![0, -1, 0] := by
    change blockTopMat P3 * C' * blockTopMat Q3 = _
    rw [← hpad_eq C' hC', padThree_mul hn P3 Q3, hC3]
    refine hpad_skew _ _ (by
      ext a b; simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;> simp [P3, C3, Q3, inv_mul_cancel₀ hβ_ne])
  apply le_antisymm
  · intro M hM
    let φ := leftRightActionLinearEquiv P_gl Q_gl
    have hE_img : skewThreeElem n ![1, 0, 0] ∈ V.map φ.toLinearMap :=
      ⟨E, hE, by simp [φ, leftRightActionLinearEquiv_apply, hPEQ]⟩
    have hB_img : skewThreeElem n ![0, 0, 1] ∈ V.map φ.toLinearMap :=
      ⟨B', hB', by simp [φ, leftRightActionLinearEquiv_apply, hPBQ]⟩
    have hC_img : skewThreeElem n ![0, -1, 0] ∈ V.map φ.toLinearMap :=
      ⟨C', hC', by simp [φ, leftRightActionLinearEquiv_apply, hPCQ]⟩
    have hM_eq : M = M i0 i1 • skewThreeElem n ![1, 0, 0] +
        (-M i0 i2) • skewThreeElem n ![0, -1, 0] + M i1 i2 • skewThreeElem n ![0, 0, 1] := by
      rcases mem_skewThreeSubspace_iff.mp hM with ⟨hdiag, hskew, hMs⟩
      ext i j
      change M i j = M i0 i1 * skewThreeElem n ![1, 0, 0] i j +
        (-M i0 i2) * skewThreeElem n ![0, -1, 0] i j +
        M i1 i2 * skewThreeElem n ![0, 0, 1] i j
      by_cases hij : 3 ≤ (i : ℕ) ∨ 3 ≤ (j : ℕ)
      · rw [hMs i j hij, (mem_skewThreeSubspace_iff.mp (skewThreeElem_mem n _)).2.2 i j hij,
          (mem_skewThreeSubspace_iff.mp (skewThreeElem_mem n _)).2.2 i j hij,
          (mem_skewThreeSubspace_iff.mp (skewThreeElem_mem n _)).2.2 i j hij]; ring
      · push Not at hij
        simp only [skewThreeElem, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        rcases show i = i0 ∨ i = i1 ∨ i = i2 by
            simp only [Fin.ext_iff, i0, i1, i2]; omega with rfl | rfl | rfl <;>
          rcases show j = i0 ∨ j = i1 ∨ j = i2 by
            simp only [Fin.ext_iff, i0, i1, i2]; omega with rfl | rfl | rfl <;>
          simp [i0, i1, i2, hdiag, hskew i0 i1, hskew i0 i2, hskew i1 i2]
    rw [hM_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ hE_img) (Submodule.smul_mem _ _ hC_img))
      (Submodule.smul_mem _ _ hB_img)
  · rintro _ ⟨A, hA, rfl⟩
    let D := A - A i0 i2 • B' - A i1 i2 • C'
    have hD : D ∈ V := V.sub_mem (V.sub_mem hA (V.smul_mem _ hB')) (V.smul_mem _ hC')
    have hD02 : D i0 i2 = 0 := by
      change A i0 i2 - A i0 i2 * B' i0 i2 - A i1 i2 * C' i0 i2 = 0; rw [hB'02, hC'02]; ring
    have hD12 : D i1 i2 = 0 := by
      change A i1 i2 - A i0 i2 * B' i1 i2 - A i1 i2 * C' i1 i2 = 0; rw [hB'12, hC'12]; ring
    have hA_decomp : A = D i0 i0 • E + A i0 i2 • B' + A i1 i2 • C' := by
      calc A = D + A i0 i2 • B' + A i1 i2 • C' := by dsimp [D]; abel
        _ = D i0 i0 • E + A i0 i2 • B' + A i1 i2 • C' := by rw [← hD_spanE D hD hD02 hD12]
    rw [hA_decomp, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [LinearEquiv.coe_toLinearMap, leftRightActionLinearEquiv_apply, hPEQ, hPBQ, hPCQ]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (skewThreeElem_mem n _))
      (Submodule.smul_mem _ _ (skewThreeElem_mem n _)))
      (Submodule.smul_mem _ _ (skewThreeElem_mem n _))

/-- Classification of linear subspaces of matrices of rank at most `2` (Atkinson–Lloyd;
Eisenbud–Harris): over an infinite field `K` (in particular any algebraically closed field or
characteristic-zero field), every subspace `V ≤ Matrix (Fin n) (Fin n) K` all of whose elements
have rank at most `2` is `GL_n × GL_n`-equivalent to a subspace satisfying
`W ≤ compressionSubspace K n 2 0`, `W ≤ compressionSubspace K n 0 2`,
`W ≤ compressionSubspace K n 1 1`, or `W = skewThreeSubspace K n` (with `3 ≤ n` in the last
case). -/
theorem exists_areSubspaceEquiv_of_rank_le_two
    {K : Type*} [Field K] [Infinite K] {n : ℕ} (V : Submodule K (Matrix (Fin n) (Fin n) K))
    (hrank : ∀ M ∈ V, M.rank ≤ 2) :
    ∃ W : Submodule K (Matrix (Fin n) (Fin n) K),
      AreSubspaceEquiv V W ∧
        (W ≤ compressionSubspace K n 2 0 ∨
         W ≤ compressionSubspace K n 0 2 ∨
         W ≤ compressionSubspace K n 1 1 ∨
         (3 ≤ n ∧ W = skewThreeSubspace K n)) := by
  by_cases hle1 : ∀ M ∈ V, M.rank ≤ 1
  · obtain ⟨W, hEq, hW⟩ :=
      exists_areSubspaceEquiv_le_compressionSubspace_of_rank_le_one V hle1
    rcases hW with h10 | h01
    · exact ⟨W, hEq, Or.inl (h10.trans (compressionSubspace_mono (by omega) (by omega)))⟩
    · exact ⟨W, hEq,
        Or.inr (Or.inl (h01.trans (compressionSubspace_mono (by omega) (by omega))))⟩
  · push Not at hle1
    rcases hle1 with ⟨M₀, hM₀, hM₀_gt1⟩
    have hM₀_rank : M₀.rank = 2 := by have := hrank M₀ hM₀; omega
    have hn2 : 2 ≤ n := by have := M₀.rank_le_height; omega
    by_cases hn3 : 3 ≤ n
    · obtain ⟨X, Y, hX, hY, hXY⟩ := Matrix.exists_isUnit_mul_mul_eq_rankNormalForm M₀
      rw [hM₀_rank] at hXY
      let V₁ := V.map (leftRightActionLinearEquiv hX.unit hY.unit).toLinearMap
      have hEq₁ : AreSubspaceEquiv V V₁ := areSubspaceEquiv_iff.mpr ⟨hX.unit, hY.unit, rfl⟩
      have hrank₁ := hEq₁.forall_rank_le hrank
      have hE₁ : Matrix.rankNormalForm K n n 2 ∈ V₁ :=
        ⟨M₀, hM₀, by simpa [leftRightActionLinearEquiv_apply] using hXY⟩
      let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
      let i2 : Fin n := ⟨2, by omega⟩
      have h01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
      by_cases hdep_ur : ∃ c₀ c₁ : K, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
          ∀ A ∈ V₁, ∀ j : Fin n, 2 ≤ (j : ℕ) → c₀ * A i0 j + c₁ * A i1 j = 0
      · obtain ⟨W, hEqW, hW⟩ := rank_two_subcase_dep_upper_right hn3 V₁ hrank₁ hE₁ hdep_ur
        exact ⟨W, hEq₁.trans hEqW, by
          rcases hW with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))⟩
      · by_cases hdep_ll : ∃ c₀ c₁ : K, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
            ∀ A ∈ V₁, ∀ i : Fin n, 2 ≤ (i : ℕ) → c₀ * A i i0 + c₁ * A i i1 = 0
        · let V₁T := V₁.map (transposeEquivFin K n).toLinearMap
          have hrank₁T : ∀ M ∈ V₁T, M.rank ≤ 2 := by
            rintro _ ⟨A, hA, rfl⟩; change Aᵀ.rank ≤ 2
            rw [Matrix.rank_transpose]; exact hrank₁ A hA
          have hE₁T : Matrix.rankNormalForm K n n 2 ∈ V₁T :=
            ⟨Matrix.rankNormalForm K n n 2, hE₁, Matrix.rankNormalForm_transpose K n n 2⟩
          have hdep_urT : ∃ c₀ c₁ : K, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
              ∀ A ∈ V₁T, ∀ j : Fin n, 2 ≤ (j : ℕ) → c₀ * A i0 j + c₁ * A i1 j = 0 := by
            rcases hdep_ll with ⟨c₀, c₁, hc, hall⟩
            exact ⟨c₀, c₁, hc, fun _ ⟨A, hA, h⟩ j hj ↦ h ▸ hall A hA j hj⟩
          obtain ⟨WT, hEqWT, hWT⟩ :=
            rank_two_subcase_dep_upper_right hn3 V₁T hrank₁T hE₁T hdep_urT
          let W := WT.map (transposeEquivFin K n).toLinearMap
          have hV₁_eq : V₁T.map (transposeEquivFin K n).toLinearMap = V₁ := by
            ext M; simp only [V₁T, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
              transposeEquivFin_apply]
            exact ⟨fun ⟨_, ⟨A, hA, h1⟩, h2⟩ ↦ by subst h1 h2; simpa using hA,
              fun hM ↦ ⟨Mᵀ, ⟨M, hM, rfl⟩, Matrix.transpose_transpose M⟩⟩
          have hEqW : AreSubspaceEquiv V₁ W := by
            have := areSubspaceEquiv_transpose hEqWT; rwa [hV₁_eq] at this
          refine ⟨W, hEq₁.trans hEqW, ?_⟩
          rcases hWT with h1 | h2 | h3
          · refine Or.inr (Or.inl ?_)
            rw [← map_transpose_compressionSubspace]; exact Submodule.map_mono h1
          · refine Or.inl ?_
            rw [← map_transpose_compressionSubspace]; exact Submodule.map_mono h2
          · refine Or.inr (Or.inr (Or.inl ?_))
            rw [← map_transpose_compressionSubspace]; exact Submodule.map_mono h3
        · have h_ll_ne : ∃ A ∈ V₁, ∃ i : Fin n, 2 ≤ (i : ℕ) ∧ (A i i0 ≠ 0 ∨ A i i1 ≠ 0) := by
            by_contra hall; push Not at hall
            exact hdep_ll ⟨1, 0, Or.inl one_ne_zero, fun A hA i hi ↦ by
              rw [(hall A hA i hi).1]; ring⟩
          obtain ⟨Q_ur, hE_Qur, hcol_ur⟩ :=
            upperRight_col_two_reduction hn3 V₁ hrank₁ hE₁ hdep_ur h_ll_ne
          let V₂ := V₁.map (leftRightActionLinearEquiv 1 Q_ur).toLinearMap
          have hEq₂ : AreSubspaceEquiv V₁ V₂ := areSubspaceEquiv_iff.mpr ⟨1, Q_ur, rfl⟩
          have hrank₂ := hEq₂.forall_rank_le hrank₁
          have hE₂ : Matrix.rankNormalForm K n n 2 ∈ V₂ :=
            ⟨Matrix.rankNormalForm K n n 2, hE₁, by
              simp [leftRightActionLinearEquiv_apply, hE_Qur]⟩
          let V₂T := V₂.map (transposeEquivFin K n).toLinearMap
          have hrank₂T : ∀ M ∈ V₂T, M.rank ≤ 2 := by
            rintro _ ⟨A, hA, rfl⟩; change Aᵀ.rank ≤ 2
            rw [Matrix.rank_transpose]; exact hrank₂ A hA
          have hE₂T : Matrix.rankNormalForm K n n 2 ∈ V₂T :=
            ⟨Matrix.rankNormalForm K n n 2, hE₂, Matrix.rankNormalForm_transpose K n n 2⟩
          have hE_entry : ∀ {X : Matrix (Fin n) (Fin n) K},
              Matrix.rankNormalForm K n n 2 * X = Matrix.rankNormalForm K n n 2 →
              ∀ m c : Fin n, (m : ℕ) < 2 → X m c = if m = c then 1 else 0 := by
            intro X hX m c hm
            have hmE := congrFun (congrArg (fun M ↦ M m) hX) c
            simp only [Matrix.mul_apply, rankNormalForm_apply] at hmE
            rw [Finset.sum_eq_single m] at hmE
            · simp only [hm, and_true, ↓reduceIte, one_mul] at hmE
              rw [hmE]; simp [Fin.ext_iff]
            · intro k _ hk; simp [show (m : ℕ) ≠ (k : ℕ) from fun h ↦ hk (Fin.ext h).symm]
            · intro habs; exact absurd (Finset.mem_univ _) habs
          have hE_entryL : ∀ {X : Matrix (Fin n) (Fin n) K},
              X * Matrix.rankNormalForm K n n 2 = Matrix.rankNormalForm K n n 2 →
              ∀ r m : Fin n, (m : ℕ) < 2 → X r m = if r = m then 1 else 0 := by
            intro X hX r m hm
            have hmE := congrFun (congrArg (fun M ↦ M r) hX) m
            simp only [Matrix.mul_apply, rankNormalForm_apply] at hmE
            rw [Finset.sum_eq_single m] at hmE
            · simp only [hm, and_true, ↓reduceIte, mul_one] at hmE
              rw [hmE]
              by_cases hrm : r = m
              · subst hrm; simp [hm]
              · simp [hrm, Fin.val_ne_of_ne hrm]
            · intro k _ hk; simp [show (k : ℕ) ≠ (m : ℕ) from fun h ↦ hk (Fin.ext h)]
            · intro habs; exact absurd (Finset.mem_univ _) habs
          have hdep_ur₂T : ¬ ∃ c₀ c₁ : K, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
              ∀ A ∈ V₂T, ∀ j : Fin n, 2 ≤ (j : ℕ) → c₀ * A i0 j + c₁ * A i1 j = 0 := by
            rintro ⟨c₀, c₁, hc, hall⟩
            apply hdep_ll ⟨c₀, c₁, hc, fun A hA i hi ↦ ?_⟩
            obtain ⟨h22_1, _, _, _⟩ := rankNormalForm_two_identities hn3 V₁ hrank₁ hE₁
            have hAQ_ic : ∀ c : Fin n, (c : ℕ) < 2 → (A * Q_ur.val) i c = A i c := fun c hc ↦ by
              rw [Matrix.mul_apply, sum_castLE_eq hn2 _ (fun k hk ↦ by
                rw [h22_1 A hA i k hi hk, zero_mul]), Fin.sum_univ_two]
              change A i i0 * Q_ur.val i0 c + A i i1 * Q_ur.val i1 c = A i c
              rw [hE_entry hE_Qur i0 c (by simp [i0]), hE_entry hE_Qur i1 c (by simp [i1])]
              rcases show c = i0 ∨ c = i1 by
                  simp only [Fin.ext_iff, i0, i1]; omega with rfl | rfl <;>
                simp [h01, h01.symm]
            have h := hall _
              ⟨A * Q_ur.val, ⟨A, hA, by simp [leftRightActionLinearEquiv_apply]⟩, rfl⟩ i hi
            change c₀ * (A * Q_ur.val) i i0 + c₁ * (A * Q_ur.val) i i1 = 0 at h
            rwa [hAQ_ic i0 (by simp [i0]), hAQ_ic i1 (by simp [i1])] at h
          have hdep_ur₂ : ¬ ∃ c₀ c₁ : K, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
              ∀ A ∈ V₂, ∀ j : Fin n, 2 ≤ (j : ℕ) → c₀ * A i0 j + c₁ * A i1 j = 0 := by
            rintro ⟨c₀, c₁, hc, hall⟩
            apply hdep_ur ⟨c₀, c₁, hc, fun A hA j hj ↦ ?_⟩
            have hE_Qinv : Matrix.rankNormalForm K n n 2 * (Q_ur⁻¹).val =
                Matrix.rankNormalForm K n n 2 := by
              calc Matrix.rankNormalForm K n n 2 * (Q_ur⁻¹).val
                  = (Matrix.rankNormalForm K n n 2 * Q_ur.val) * (Q_ur⁻¹).val := by rw [hE_Qur]
                _ = Matrix.rankNormalForm K n n 2 := by
                  rw [Matrix.mul_assoc,
                    show Q_ur.val * (Q_ur⁻¹).val = 1 from Units.mul_inv Q_ur, Matrix.mul_one]
            let A₂ := A * Q_ur.val
            have hA₂ : A₂ ∈ V₂ := ⟨A, hA, by simp [A₂, leftRightActionLinearEquiv_apply]⟩
            have hA_eq : A = A₂ * (Q_ur⁻¹).val := by
              dsimp [A₂]; rw [Matrix.mul_assoc,
                show Q_ur.val * (Q_ur⁻¹).val = 1 from Units.mul_inv Q_ur, Matrix.mul_one]
            rw [hA_eq, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            apply Finset.sum_eq_zero; intro k _
            by_cases hk2 : 2 ≤ (k : ℕ)
            · linear_combination (Q_ur⁻¹).val k j * hall A₂ hA₂ k hk2
            · simp [hE_entry hE_Qinv k j (by omega), show k ≠ j from fun h ↦ hk2 (h ▸ hj)]
          have h_ll_ne₂T : ∃ A ∈ V₂T, ∃ i : Fin n, 2 ≤ (i : ℕ) ∧ (A i i0 ≠ 0 ∨ A i i1 ≠ 0) := by
            by_contra hall; push Not at hall
            exact hdep_ur₂ ⟨1, 0, Or.inl one_ne_zero, fun A hA j hj ↦ by
              have h0 := (hall Aᵀ ⟨A, hA, rfl⟩ j hj).1
              rw [Matrix.transpose_apply] at h0; rw [h0]; ring⟩
          obtain ⟨Q_ll, hE_Qll, hcol_ll⟩ :=
            upperRight_col_two_reduction hn3 V₂T hrank₂T hE₂T hdep_ur₂T h_ll_ne₂T
          let P_ll := glTranspose Q_ll
          let V₃ := V₂.map (leftRightActionLinearEquiv P_ll 1).toLinearMap
          have hEq₃ : AreSubspaceEquiv V₂ V₃ := areSubspaceEquiv_iff.mpr ⟨P_ll, 1, rfl⟩
          have hV₃T_eq : V₂T.map (leftRightActionLinearEquiv 1 Q_ll).toLinearMap =
              V₃.map (transposeEquivFin K n).toLinearMap := by
            ext M; simp only [V₂T, V₃, P_ll, glTranspose, Submodule.mem_map,
                LinearEquiv.coe_toLinearMap,
              leftRightActionLinearEquiv_apply, transposeEquivFin_apply, Units.val_one,
              Matrix.one_mul, Matrix.mul_one]
            exact ⟨fun ⟨_, ⟨A, hA, h1⟩, h2⟩ ↦
                ⟨Q_ll.valᵀ * A, ⟨A, hA, rfl⟩, by subst h1 h2; simp [Matrix.transpose_mul]⟩,
              fun ⟨_, ⟨A, hA, h1⟩, h2⟩ ↦
                ⟨Aᵀ, ⟨A, hA, rfl⟩, by subst h1 h2; simp [Matrix.transpose_mul]⟩⟩
          have hrank₃ := hEq₃.forall_rank_le hrank₂
          have hE_Pll : P_ll.val * Matrix.rankNormalForm K n n 2 =
              Matrix.rankNormalForm K n n 2 := by
            have := congrArg Matrix.transpose hE_Qll
            simpa [P_ll, glTranspose, Matrix.transpose_mul,
              Matrix.rankNormalForm_transpose] using this
          have hE₃ : Matrix.rankNormalForm K n n 2 ∈ V₃ :=
            ⟨Matrix.rankNormalForm K n n 2, hE₂, by
              simp [leftRightActionLinearEquiv_apply, hE_Pll]⟩
          obtain ⟨h22_3, _, _, _⟩ := rankNormalForm_two_identities hn3 V₃ hrank₃ hE₃
          have hsupp₃ : ∀ A ∈ V₃, ∀ i j : Fin n, (3 ≤ (i : ℕ) ∨ 3 ≤ (j : ℕ)) → A i j = 0 := by
            intro A hA i j hij
            rcases hij with hi3 | hj3
            · by_cases hj2 : 2 ≤ (j : ℕ)
              · exact h22_3 A hA i j (by omega) hj2
              · have hAT : Aᵀ ∈ V₂T.map (leftRightActionLinearEquiv 1 Q_ll).toLinearMap := by
                  rw [hV₃T_eq]; exact ⟨A, hA, rfl⟩
                exact hcol_ll Aᵀ hAT j (by omega) i hi3
            · by_cases hi2 : 2 ≤ (i : ℕ)
              · exact h22_3 A hA i j hi2 (by omega)
              · rcases hA with ⟨A₂, hA₂, rfl⟩
                simp only [LinearEquiv.coe_toLinearMap, leftRightActionLinearEquiv_apply,
                    Units.val_one,
                  Matrix.mul_one]
                rw [Matrix.mul_apply]
                apply Finset.sum_eq_zero; intro k _
                by_cases hk2 : 2 ≤ (k : ℕ)
                · obtain ⟨h22_2, _, _, _⟩ := rankNormalForm_two_identities hn3 V₂ hrank₂ hE₂
                  rw [h22_2 A₂ hA₂ k j hk2 (by omega), mul_zero]
                · rw [hcol_ur A₂ hA₂ k (by omega) j hj3, mul_zero]
          have h_ur_full₃ : ¬ ∃ c₀ c₁ : K, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
              ∀ A ∈ V₃, c₀ * A i0 i2 + c₁ * A i1 i2 = 0 := by
            rintro ⟨c₀, c₁, hc, hall⟩
            apply hdep_ur₂ ⟨c₀, c₁, hc, fun A₂ hA₂ j hj ↦ ?_⟩
            by_cases hj3 : 3 ≤ (j : ℕ)
            · rw [hcol_ur A₂ hA₂ i0 (by simp [i0]) j hj3,
                hcol_ur A₂ hA₂ i1 (by simp [i1]) j hj3]; ring
            · obtain rfl : j = i2 := Fin.ext (by change (j : ℕ) = 2; omega)
              obtain ⟨h22_2, _, _, _⟩ := rankNormalForm_two_identities hn3 V₂ hrank₂ hE₂
              have hPA₂ : ∀ r : Fin n, (r : ℕ) < 2 → (P_ll.val * A₂) r i2 = A₂ r i2 :=
                fun r hr ↦ by
                  rw [Matrix.mul_apply, sum_castLE_eq hn2 _ (fun k hk ↦ by
                    rw [h22_2 A₂ hA₂ k i2 hk (by simp [i2]), mul_zero]), Fin.sum_univ_two]
                  change P_ll.val r i0 * A₂ i0 i2 + P_ll.val r i1 * A₂ i1 i2 = A₂ r i2
                  rw [hE_entryL hE_Pll r i0 (by simp [i0]), hE_entryL hE_Pll r i1 (by simp [i1])]
                  rcases show r = i0 ∨ r = i1 by
                      simp only [Fin.ext_iff, i0, i1]; omega with rfl | rfl <;>
                    simp [h01, h01.symm]
              have h := hall _ ⟨A₂, hA₂, rfl⟩
              simp only [LinearEquiv.coe_toLinearMap, leftRightActionLinearEquiv_apply,
                  Units.val_one,
                Matrix.mul_one] at h
              rwa [hPA₂ i0 (by simp [i0]), hPA₂ i1 (by simp [i1])] at h
          have h_ll_ne₃ : ∃ A ∈ V₃, A i2 i0 ≠ 0 ∨ A i2 i1 ≠ 0 := by
            by_contra hall; push Not at hall
            apply hdep_ur₂T ⟨1, 0, Or.inl one_ne_zero, fun A₂T ⟨A₂, hA₂, hAT⟩ i hi ↦ ?_⟩
            subst hAT
            have hE_Pinv : (P_ll⁻¹).val * Matrix.rankNormalForm K n n 2 =
                Matrix.rankNormalForm K n n 2 := by
              calc (P_ll⁻¹).val * Matrix.rankNormalForm K n n 2
                  = (P_ll⁻¹).val * (P_ll.val * Matrix.rankNormalForm K n n 2) := by rw [hE_Pll]
                _ = Matrix.rankNormalForm K n n 2 := by
                  rw [← Matrix.mul_assoc,
                    show (P_ll⁻¹).val * P_ll.val = 1 from Units.inv_mul P_ll, Matrix.one_mul]
            let A₃ := P_ll.val * A₂
            have hA₃ : A₃ ∈ V₃ := ⟨A₂, hA₂, by simp [A₃, leftRightActionLinearEquiv_apply]⟩
            have hA₂_eq : A₂ = (P_ll⁻¹).val * A₃ := by
              dsimp [A₃]; rw [← Matrix.mul_assoc,
                show (P_ll⁻¹).val * P_ll.val = 1 from Units.inv_mul P_ll, Matrix.one_mul]
            have hA₂_i0 : A₂ i i0 = 0 := by
              rw [hA₂_eq, Matrix.mul_apply]; apply Finset.sum_eq_zero; intro k _
              by_cases hk3 : 3 ≤ (k : ℕ)
              · rw [hsupp₃ A₃ hA₃ k i0 (Or.inl hk3), mul_zero]
              · by_cases hk2 : 2 ≤ (k : ℕ)
                · obtain rfl : k = i2 := Fin.ext (by change (k : ℕ) = 2; omega)
                  rw [(hall A₃ hA₃).1, mul_zero]
                · simp [hE_entryL hE_Pinv i k (by omega), show i ≠ k from fun h ↦ hk2 (h ▸ hi)]
            change 1 * A₂ i i0 + 0 * A₂ i i1 = 0; rw [hA₂_i0]; ring
          have hEqSkew := topThree_skew_reduction hn3 V₃ hrank₃ hE₃ hsupp₃ h_ur_full₃ h_ll_ne₃
          exact ⟨skewThreeSubspace K n, (hEq₁.trans (hEq₂.trans hEq₃)).trans hEqSkew,
            Or.inr (Or.inr (Or.inr ⟨hn3, rfl⟩))⟩
    · have hn_eq : n = 2 := by omega
      subst hn_eq
      exact ⟨V, AreSubspaceEquiv.refl V,
        Or.inl fun M _ ↦ mem_compressionSubspace_iff.mpr fun i _ hi _ ↦ by omega⟩

end Matrix
