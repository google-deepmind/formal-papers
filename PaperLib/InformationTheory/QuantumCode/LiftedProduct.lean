module

public import PaperLib.InformationTheory.QuantumCode.CSS
public import PaperLib.InformationTheory.QuantumCode.CirculantLifting
public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker

import Mathlib.Algebra.Ring.Prod

/-!
# Polynomial-Domain Lifted-Product QLDPC Check Matrices and CSS Orthogonality

This module constructs the polynomial-domain and lifted binary parity-check matrices of
asymmetric and symmetric lifted-product quantum low-density parity-check (QLDPC) codes over the
binary cyclic polynomial quotient ring `BinaryCyclicRing L = F_2[D] / (D^L + 1)`, proves CSS
orthogonality both conditionally for arbitrary conjugate-compatible lifting homomorphisms and
unconditionally for standard circulant lifting, and exhibits concrete asymmetric and
non-conjugate-compatible sharpness witnesses.

1. **Polynomial-domain lifted-product check matrices**: block-indexed matrices
   `TauCeti.lpBlockCheckX` (`[B₁ ⊗ I_{n₂} | I_{m₁} ⊗ B₂^*]`) and `TauCeti.lpBlockCheckZ`
   (`[I_{n₁} ⊗ B₂ | B₁^* ⊗ I_{m₂}]`), together with canonically `Fin`-reindexed matrices
   `TauCeti.lpCheckX` and `TauCeti.lpCheckZ` via `finProdFinEquiv` and `finSumFinEquiv`, entrywise
   evaluation lemmas, and `Matrix.fromCols` / `PaperLib.Matrix.kroneckerReindex` decompositions.
2. **Lifted binary check matrices**: block-lifted matrices `TauCeti.lpBinaryBlockCheckXWith`,
   `TauCeti.lpBinaryBlockCheckZWith`, `TauCeti.lpBinaryBlockCheckX`, `TauCeti.lpBinaryBlockCheckZ`
   and flattened `Fin`-indexed matrices `TauCeti.lpBinaryCheckXWith`, `TauCeti.lpBinaryCheckZWith`,
   `TauCeti.lpBinaryCheckX`, `TauCeti.lpBinaryCheckZ`.
3. **CSS orthogonality and code construction**: polynomial-domain identity
   `TauCeti.lpBlockCheckX_mul_matConjTranspose_lpBlockCheckZ` and
   `TauCeti.lpCheckX_mul_matConjTranspose_lpCheckZ` (`B_X B_Z^* = 0`), conditional orthogonality
   `TauCeti.lpBinaryCheckXWith_mul_transpose_eq_zero`, `TauCeti.isCSSPair_lpBinaryCheckWith`, and
   `TauCeti.lpCSSCodeWith` under `TauCeti.IsConjugateCompatible`, and unconditional orthogonality
   `TauCeti.lpBinaryCheckX_mul_transpose_eq_zero`, `TauCeti.isCSSPair_lpBinaryCheck`, and
   `TauCeti.lpCSSCode` under standard circulant lifting `TauCeti.circLift L`.
4. **Concrete witnesses**: asymmetric `[[12, 4, d]]` lifted-product CSS code
   `TauCeti.asymmetricLPWitnessCSSCode` over `BinaryCyclicRing 3` with `0 < logicalQubits`, and
   sharpness counterexample `TauCeti.exists_ringHom_lpBinaryCheck_mul_transpose_ne_zero` showing
   that dropping `TauCeti.IsConjugateCompatible` allows non-orthogonal lifted check matrices.

## Main declarations

* `TauCeti.lpBlockCheckX`, `TauCeti.lpBlockCheckZ`, `TauCeti.lpCheckX`, `TauCeti.lpCheckZ` and
  their `_def`, `_apply`, and `fromCols` + `PaperLib.Matrix.kroneckerReindex` decomposition lemmas.
* `TauCeti.lpBinaryBlockCheckXWith`, `TauCeti.lpBinaryBlockCheckZWith`,
  `TauCeti.lpBinaryBlockCheckX`, `TauCeti.lpBinaryBlockCheckZ`, `TauCeti.lpBinaryCheckXWith`,
  `TauCeti.lpBinaryCheckZWith`, `TauCeti.lpBinaryCheckX`, `TauCeti.lpBinaryCheckZ`.
* `TauCeti.lpBlockCheckX_mul_matConjTranspose_lpBlockCheckZ`,
  `TauCeti.lpCheckX_mul_matConjTranspose_lpCheckZ`,
  `TauCeti.lpBinaryCheckXWith_mul_transpose_eq_zero`, `TauCeti.isCSSPair_lpBinaryCheckWith`,
  `TauCeti.lpCSSCodeWith`, `TauCeti.lpBinaryCheckX_mul_transpose_eq_zero`,
  `TauCeti.isCSSPair_lpBinaryCheck`, `TauCeti.lpCSSCode`.
* `TauCeti.asymmetricLPWitnessB₁`, `TauCeti.asymmetricLPWitnessB₂`,
  `TauCeti.asymmetricLPWitnessCSSCode`, `TauCeti.asymmetricLPWitnessCSSCode_logicalQubits_pos`,
  `TauCeti.exists_ringHom_lpBinaryCheck_mul_transpose_ne_zero`.

## References

* Vahid Nourozi, Mohsen Moradi, Roxana Smarandache, David G. M. Mitchell, *Lifted-Product QLDPC
  Codes in the Polynomial Domain*, arXiv:2609.01305 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Kronecker Matrix

namespace TauCeti

/-! ### Polynomial-domain lifted-product check matrices -/

noncomputable section PolynomialCheckMatrices

/-- The polynomial-domain lifted-product X-type block check matrix
`[B₁ ⊗ I_{n₂} | I_{m₁} ⊗ B₂^*]` over `BinaryCyclicRing L`. -/
def lpBlockCheckX {L : ℕ} {m₁ n₁ m₂ n₂ : Type*} [DecidableEq m₁] [DecidableEq n₂]
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L)) :
    Matrix (m₁ × n₂) ((n₁ × n₂) ⊕ (m₁ × m₂)) (BinaryCyclicRing L) :=
  Matrix.fromCols
    (B₁ ⊗ₖ (1 : Matrix n₂ n₂ (BinaryCyclicRing L)))
    ((1 : Matrix m₁ m₁ (BinaryCyclicRing L)) ⊗ₖ matConjTranspose B₂)

/-- The polynomial-domain lifted-product Z-type block check matrix
`[I_{n₁} ⊗ B₂ | B₁^* ⊗ I_{m₂}]` over `BinaryCyclicRing L`. -/
def lpBlockCheckZ {L : ℕ} {m₁ n₁ m₂ n₂ : Type*} [DecidableEq n₁] [DecidableEq m₂]
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L)) :
    Matrix (n₁ × m₂) ((n₁ × n₂) ⊕ (m₁ × m₂)) (BinaryCyclicRing L) :=
  Matrix.fromCols
    ((1 : Matrix n₁ n₁ (BinaryCyclicRing L)) ⊗ₖ B₂)
    (matConjTranspose B₁ ⊗ₖ (1 : Matrix m₂ m₂ (BinaryCyclicRing L)))

/-- Defining equation for `lpBlockCheckX`. -/
theorem lpBlockCheckX_def {L : ℕ} {m₁ n₁ m₂ n₂ : Type*} [DecidableEq m₁] [DecidableEq n₂]
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L)) :
    lpBlockCheckX B₁ B₂ =
      Matrix.fromCols
        (B₁ ⊗ₖ (1 : Matrix n₂ n₂ (BinaryCyclicRing L)))
        ((1 : Matrix m₁ m₁ (BinaryCyclicRing L)) ⊗ₖ matConjTranspose B₂) := (rfl)

/-- Defining equation for `lpBlockCheckZ`. -/
theorem lpBlockCheckZ_def {L : ℕ} {m₁ n₁ m₂ n₂ : Type*} [DecidableEq n₁] [DecidableEq m₂]
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L)) :
    lpBlockCheckZ B₁ B₂ =
      Matrix.fromCols
        ((1 : Matrix n₁ n₁ (BinaryCyclicRing L)) ⊗ₖ B₂)
        (matConjTranspose B₁ ⊗ₖ (1 : Matrix m₂ m₂ (BinaryCyclicRing L))) := (rfl)

/-- Left-block entrywise evaluation of `lpBlockCheckX`. -/
@[simp, grind =]
theorem lpBlockCheckX_apply_inl {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq m₁] [DecidableEq n₂]
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L))
    (i : m₁ × n₂) (j : n₁ × n₂) :
    lpBlockCheckX B₁ B₂ i (Sum.inl j) =
      if i.2 = j.2 then B₁ i.1 j.1 else 0 := by
  simp [lpBlockCheckX, Matrix.one_apply]

/-- Right-block entrywise evaluation of `lpBlockCheckX`. -/
@[simp, grind =]
theorem lpBlockCheckX_apply_inr {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq m₁] [DecidableEq n₂]
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L))
    (i : m₁ × n₂) (j : m₁ × m₂) :
    lpBlockCheckX B₁ B₂ i (Sum.inr j) =
      if i.1 = j.1 then polyConj L (B₂ j.2 i.2) else 0 := by
  simp [lpBlockCheckX, Matrix.one_apply]

/-- General entrywise evaluation of `lpBlockCheckX`. -/
theorem lpBlockCheckX_apply {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq m₁] [DecidableEq n₂]
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L))
    (i : m₁ × n₂) (j : (n₁ × n₂) ⊕ (m₁ × m₂)) :
    lpBlockCheckX B₁ B₂ i j =
      Sum.elim
        (fun j₁ ↦ if i.2 = j₁.2 then B₁ i.1 j₁.1 else 0)
        (fun j₂ ↦ if i.1 = j₂.1 then polyConj L (B₂ j₂.2 i.2) else 0)
        j := by
  cases j <;> simp

/-- Left-block entrywise evaluation of `lpBlockCheckZ`. -/
@[simp, grind =]
theorem lpBlockCheckZ_apply_inl {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq n₁] [DecidableEq m₂]
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L))
    (i : n₁ × m₂) (j : n₁ × n₂) :
    lpBlockCheckZ B₁ B₂ i (Sum.inl j) =
      if i.1 = j.1 then B₂ i.2 j.2 else 0 := by
  simp [lpBlockCheckZ, Matrix.one_apply]

/-- Right-block entrywise evaluation of `lpBlockCheckZ`. -/
@[simp, grind =]
theorem lpBlockCheckZ_apply_inr {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq n₁] [DecidableEq m₂]
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L))
    (i : n₁ × m₂) (j : m₁ × m₂) :
    lpBlockCheckZ B₁ B₂ i (Sum.inr j) =
      if i.2 = j.2 then polyConj L (B₁ j.1 i.1) else 0 := by
  simp [lpBlockCheckZ, Matrix.one_apply]

/-- General entrywise evaluation of `lpBlockCheckZ`. -/
theorem lpBlockCheckZ_apply {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq n₁] [DecidableEq m₂]
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L))
    (i : n₁ × m₂) (j : (n₁ × n₂) ⊕ (m₁ × m₂)) :
    lpBlockCheckZ B₁ B₂ i j =
      Sum.elim
        (fun j₁ ↦ if i.1 = j₁.1 then B₂ i.2 j₁.2 else 0)
        (fun j₂ ↦ if i.2 = j₂.2 then polyConj L (B₁ j₂.1 i.1) else 0)
        j := by
  cases j <;> simp

/-- Canonically `Fin`-reindexed polynomial-domain lifted-product X-type check matrix over
`BinaryCyclicRing L`. -/
def lpCheckX {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    Matrix (Fin (m₁ * n₂)) (Fin (n₁ * n₂ + m₁ * m₂)) (BinaryCyclicRing L) :=
  Matrix.reindex finProdFinEquiv
    ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)
    (lpBlockCheckX B₁ B₂)

/-- Canonically `Fin`-reindexed polynomial-domain lifted-product Z-type check matrix over
`BinaryCyclicRing L`. -/
def lpCheckZ {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    Matrix (Fin (n₁ * m₂)) (Fin (n₁ * n₂ + m₁ * m₂)) (BinaryCyclicRing L) :=
  Matrix.reindex finProdFinEquiv
    ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)
    (lpBlockCheckZ B₁ B₂)

/-- Defining equation for `lpCheckX`. -/
theorem lpCheckX_def {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    lpCheckX B₁ B₂ =
      Matrix.reindex finProdFinEquiv
        ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)
        (lpBlockCheckX B₁ B₂) := (rfl)

/-- Defining equation for `lpCheckZ`. -/
theorem lpCheckZ_def {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    lpCheckZ B₁ B₂ =
      Matrix.reindex finProdFinEquiv
        ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)
        (lpBlockCheckZ B₁ B₂) := (rfl)

@[simp]
private lemma finProdFinEquiv_divNat {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).divNat = i := by
  have h := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, j))
  rwa [finProdFinEquiv_symm_apply] at h

@[simp]
private lemma finProdFinEquiv_modNat {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).modNat = j := by
  have h := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, j))
  rwa [finProdFinEquiv_symm_apply] at h

/-- Left-block entrywise evaluation of `lpCheckX` on `Fin.castAdd` indices. -/
@[simp, grind =]
theorem lpCheckX_apply_castAdd {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin m₁) (i₂ : Fin n₂) (j₁ : Fin n₁) (j₂ : Fin n₂) :
    lpCheckX B₁ B₂ (finProdFinEquiv (i₁, i₂))
        (Fin.castAdd (m₁ * m₂) (finProdFinEquiv (j₁, j₂))) =
      if i₂ = j₂ then B₁ i₁ j₁ else 0 := by
  rw [← finSumFinEquiv_apply_left, lpCheckX_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
  simp

/-- Left-block entrywise evaluation of `lpCheckX` on canonical product/sum indices. -/
theorem lpCheckX_apply_inl {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin m₁) (i₂ : Fin n₂) (j₁ : Fin n₁) (j₂ : Fin n₂) :
    lpCheckX B₁ B₂ (finProdFinEquiv (i₁, i₂))
        (finSumFinEquiv (Sum.inl (finProdFinEquiv (j₁, j₂)))) =
      if i₂ = j₂ then B₁ i₁ j₁ else 0 := by
  rw [finSumFinEquiv_apply_left, lpCheckX_apply_castAdd]

/-- Right-block entrywise evaluation of `lpCheckX` on `Fin.natAdd` indices. -/
@[simp, grind =]
theorem lpCheckX_apply_natAdd {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin m₁) (i₂ : Fin n₂) (j₁ : Fin m₁) (j₂ : Fin m₂) :
    lpCheckX B₁ B₂ (finProdFinEquiv (i₁, i₂))
        (Fin.natAdd (n₁ * n₂) (finProdFinEquiv (j₁, j₂))) =
      if i₁ = j₁ then polyConj L (B₂ j₂ i₂) else 0 := by
  rw [← finSumFinEquiv_apply_right, lpCheckX_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
  simp

/-- Right-block entrywise evaluation of `lpCheckX` on canonical product/sum indices. -/
theorem lpCheckX_apply_inr {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin m₁) (i₂ : Fin n₂) (j₁ : Fin m₁) (j₂ : Fin m₂) :
    lpCheckX B₁ B₂ (finProdFinEquiv (i₁, i₂))
        (finSumFinEquiv (Sum.inr (finProdFinEquiv (j₁, j₂)))) =
      if i₁ = j₁ then polyConj L (B₂ j₂ i₂) else 0 := by
  rw [finSumFinEquiv_apply_right, lpCheckX_apply_natAdd]

/-- General entrywise evaluation of `lpCheckX`. -/
theorem lpCheckX_apply {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (r : Fin (m₁ * n₂)) (c : Fin (n₁ * n₂ + m₁ * m₂)) :
    lpCheckX B₁ B₂ r c =
      Sum.elim
        (fun k : Fin (n₁ * n₂) ↦ if r.modNat = k.modNat then B₁ r.divNat k.divNat else 0)
        (fun k : Fin (m₁ * m₂) ↦
          if r.divNat = k.divNat then polyConj L (B₂ k.modNat r.modNat) else 0)
        (finSumFinEquiv.symm c) := by
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective c
  · obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp
  · obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp

/-- Left-block entrywise evaluation of `lpCheckZ` on `Fin.castAdd` indices. -/
@[simp, grind =]
theorem lpCheckZ_apply_castAdd {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin n₁) (i₂ : Fin m₂) (j₁ : Fin n₁) (j₂ : Fin n₂) :
    lpCheckZ B₁ B₂ (finProdFinEquiv (i₁, i₂))
        (Fin.castAdd (m₁ * m₂) (finProdFinEquiv (j₁, j₂))) =
      if i₁ = j₁ then B₂ i₂ j₂ else 0 := by
  rw [← finSumFinEquiv_apply_left, lpCheckZ_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
  simp

/-- Left-block entrywise evaluation of `lpCheckZ` on canonical product/sum indices. -/
theorem lpCheckZ_apply_inl {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin n₁) (i₂ : Fin m₂) (j₁ : Fin n₁) (j₂ : Fin n₂) :
    lpCheckZ B₁ B₂ (finProdFinEquiv (i₁, i₂))
        (finSumFinEquiv (Sum.inl (finProdFinEquiv (j₁, j₂)))) =
      if i₁ = j₁ then B₂ i₂ j₂ else 0 := by
  rw [finSumFinEquiv_apply_left, lpCheckZ_apply_castAdd]

/-- Right-block entrywise evaluation of `lpCheckZ` on `Fin.natAdd` indices. -/
@[simp, grind =]
theorem lpCheckZ_apply_natAdd {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin n₁) (i₂ : Fin m₂) (j₁ : Fin m₁) (j₂ : Fin m₂) :
    lpCheckZ B₁ B₂ (finProdFinEquiv (i₁, i₂))
        (Fin.natAdd (n₁ * n₂) (finProdFinEquiv (j₁, j₂))) =
      if i₂ = j₂ then polyConj L (B₁ j₁ i₁) else 0 := by
  rw [← finSumFinEquiv_apply_right, lpCheckZ_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
  simp

/-- Right-block entrywise evaluation of `lpCheckZ` on canonical product/sum indices. -/
theorem lpCheckZ_apply_inr {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin n₁) (i₂ : Fin m₂) (j₁ : Fin m₁) (j₂ : Fin m₂) :
    lpCheckZ B₁ B₂ (finProdFinEquiv (i₁, i₂))
        (finSumFinEquiv (Sum.inr (finProdFinEquiv (j₁, j₂)))) =
      if i₂ = j₂ then polyConj L (B₁ j₁ i₁) else 0 := by
  rw [finSumFinEquiv_apply_right, lpCheckZ_apply_natAdd]

/-- General entrywise evaluation of `lpCheckZ`. -/
theorem lpCheckZ_apply {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (r : Fin (n₁ * m₂)) (c : Fin (n₁ * n₂ + m₁ * m₂)) :
    lpCheckZ B₁ B₂ r c =
      Sum.elim
        (fun k : Fin (n₁ * n₂) ↦ if r.divNat = k.divNat then B₂ r.modNat k.modNat else 0)
        (fun k : Fin (m₁ * m₂) ↦
          if r.modNat = k.modNat then polyConj L (B₁ k.divNat r.divNat) else 0)
        (finSumFinEquiv.symm c) := by
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective c
  · obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp
  · obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp

/-- Decomposition of `lpCheckX` in terms of `Matrix.fromCols` and
`PaperLib.Matrix.kroneckerReindex`. -/
theorem lpCheckX_eq_fromCols_kroneckerReindex {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    lpCheckX B₁ B₂ =
      Matrix.reindex (Equiv.refl _) finSumFinEquiv
        (Matrix.fromCols
          (PaperLib.Matrix.kroneckerReindex B₁ (1 : Matrix (Fin n₂) (Fin n₂) (BinaryCyclicRing L)))
          (PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin m₁) (Fin m₁) (BinaryCyclicRing L))
            (matConjTranspose B₂))) := by
  ext r c
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective c
  · obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp [Matrix.reindex_apply, Matrix.one_apply]
  · obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp [Matrix.reindex_apply, Matrix.one_apply]

/-- Decomposition of `lpCheckZ` in terms of `Matrix.fromCols` and
`PaperLib.Matrix.kroneckerReindex`. -/
theorem lpCheckZ_eq_fromCols_kroneckerReindex {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    lpCheckZ B₁ B₂ =
      Matrix.reindex (Equiv.refl _) finSumFinEquiv
        (Matrix.fromCols
          (PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin n₁) (Fin n₁) (BinaryCyclicRing L)) B₂)
          (PaperLib.Matrix.kroneckerReindex (matConjTranspose B₁)
            (1 : Matrix (Fin m₂) (Fin m₂) (BinaryCyclicRing L)))) := by
  ext r c
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective c
  · obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp [Matrix.reindex_apply, Matrix.one_apply]
  · obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp [Matrix.reindex_apply, Matrix.one_apply]

end PolynomialCheckMatrices

/-! ### Lifted binary check matrices -/

noncomputable section BinaryCheckMatrices

/-- Block-lifted binary X-type check matrix `Φ(B_X)` along `Φ`. -/
def lpBinaryBlockCheckXWith {L : ℕ} {m₁ n₁ m₂ n₂ : Type*} [DecidableEq m₁] [DecidableEq n₂]
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L)) :
    Matrix ((m₁ × n₂) × Fin L) (((n₁ × n₂) ⊕ (m₁ × m₂)) × Fin L) (ZMod 2) :=
  liftBlockMatrixWith Φ (lpBlockCheckX B₁ B₂)

/-- Block-lifted binary Z-type check matrix `Φ(B_Z)` along `Φ`. -/
def lpBinaryBlockCheckZWith {L : ℕ} {m₁ n₁ m₂ n₂ : Type*} [DecidableEq n₁] [DecidableEq m₂]
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L)) :
    Matrix ((n₁ × m₂) × Fin L) (((n₁ × n₂) ⊕ (m₁ × m₂)) × Fin L) (ZMod 2) :=
  liftBlockMatrixWith Φ (lpBlockCheckZ B₁ B₂)

/-- Defining equation for `lpBinaryBlockCheckXWith`. -/
theorem lpBinaryBlockCheckXWith_def {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq m₁] [DecidableEq n₂]
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L)) :
    lpBinaryBlockCheckXWith Φ B₁ B₂ = liftBlockMatrixWith Φ (lpBlockCheckX B₁ B₂) := (rfl)

/-- Defining equation for `lpBinaryBlockCheckZWith`. -/
theorem lpBinaryBlockCheckZWith_def {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq n₁] [DecidableEq m₂]
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L)) :
    lpBinaryBlockCheckZWith Φ B₁ B₂ = liftBlockMatrixWith Φ (lpBlockCheckZ B₁ B₂) := (rfl)

/-- Left-block entrywise evaluation of `lpBinaryBlockCheckXWith`. -/
@[simp, grind =]
theorem lpBinaryBlockCheckXWith_apply_inl {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq m₁] [DecidableEq n₂]
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L))
    (i : m₁ × n₂) (u : Fin L) (j : n₁ × n₂) (v : Fin L) :
    lpBinaryBlockCheckXWith Φ B₁ B₂ (i, u) (Sum.inl j, v) =
      Φ (if i.2 = j.2 then B₁ i.1 j.1 else 0) u v := by
  simp [lpBinaryBlockCheckXWith]

/-- Right-block entrywise evaluation of `lpBinaryBlockCheckXWith`. -/
@[simp, grind =]
theorem lpBinaryBlockCheckXWith_apply_inr {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq m₁] [DecidableEq n₂]
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L))
    (i : m₁ × n₂) (u : Fin L) (j : m₁ × m₂) (v : Fin L) :
    lpBinaryBlockCheckXWith Φ B₁ B₂ (i, u) (Sum.inr j, v) =
      Φ (if i.1 = j.1 then polyConj L (B₂ j.2 i.2) else 0) u v := by
  simp [lpBinaryBlockCheckXWith]

/-- Left-block entrywise evaluation of `lpBinaryBlockCheckZWith`. -/
@[simp, grind =]
theorem lpBinaryBlockCheckZWith_apply_inl {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq n₁] [DecidableEq m₂]
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L))
    (i : n₁ × m₂) (u : Fin L) (j : n₁ × n₂) (v : Fin L) :
    lpBinaryBlockCheckZWith Φ B₁ B₂ (i, u) (Sum.inl j, v) =
      Φ (if i.1 = j.1 then B₂ i.2 j.2 else 0) u v := by
  simp [lpBinaryBlockCheckZWith]

/-- Right-block entrywise evaluation of `lpBinaryBlockCheckZWith`. -/
@[simp, grind =]
theorem lpBinaryBlockCheckZWith_apply_inr {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq n₁] [DecidableEq m₂]
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L))
    (i : n₁ × m₂) (u : Fin L) (j : m₁ × m₂) (v : Fin L) :
    lpBinaryBlockCheckZWith Φ B₁ B₂ (i, u) (Sum.inr j, v) =
      Φ (if i.2 = j.2 then polyConj L (B₁ j.1 i.1) else 0) u v := by
  simp [lpBinaryBlockCheckZWith]

/-- Standard block-circulant lifted X-type check matrix `ℒ_L(B_X)`. -/
def lpBinaryBlockCheckX {L : ℕ} {m₁ n₁ m₂ n₂ : Type*} [DecidableEq m₁] [DecidableEq n₂]
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L)) :
    Matrix ((m₁ × n₂) × Fin L) (((n₁ × n₂) ⊕ (m₁ × m₂)) × Fin L) (ZMod 2) :=
  circLiftBlockMatrix (lpBlockCheckX B₁ B₂)

/-- Standard block-circulant lifted Z-type check matrix `ℒ_L(B_Z)`. -/
def lpBinaryBlockCheckZ {L : ℕ} {m₁ n₁ m₂ n₂ : Type*} [DecidableEq n₁] [DecidableEq m₂]
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L)) :
    Matrix ((n₁ × m₂) × Fin L) (((n₁ × n₂) ⊕ (m₁ × m₂)) × Fin L) (ZMod 2) :=
  circLiftBlockMatrix (lpBlockCheckZ B₁ B₂)

/-- Defining equation for `lpBinaryBlockCheckX`. -/
theorem lpBinaryBlockCheckX_def {L : ℕ} {m₁ n₁ m₂ n₂ : Type*} [DecidableEq m₁] [DecidableEq n₂]
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L)) :
    lpBinaryBlockCheckX B₁ B₂ = circLiftBlockMatrix (lpBlockCheckX B₁ B₂) := (rfl)

/-- Defining equation for `lpBinaryBlockCheckZ`. -/
theorem lpBinaryBlockCheckZ_def {L : ℕ} {m₁ n₁ m₂ n₂ : Type*} [DecidableEq n₁] [DecidableEq m₂]
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L)) :
    lpBinaryBlockCheckZ B₁ B₂ = circLiftBlockMatrix (lpBlockCheckZ B₁ B₂) := (rfl)

/-- Left-block entrywise evaluation of `lpBinaryBlockCheckX`. -/
@[simp, grind =]
theorem lpBinaryBlockCheckX_apply_inl {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq m₁] [DecidableEq n₂]
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L))
    (i : m₁ × n₂) (u : Fin L) (j : n₁ × n₂) (v : Fin L) :
    lpBinaryBlockCheckX B₁ B₂ (i, u) (Sum.inl j, v) =
      if i.2 = j.2 then circLift L (B₁ i.1 j.1) u v else 0 := by
  simp only [lpBinaryBlockCheckX, circLiftBlockMatrix_apply, lpBlockCheckX_apply_inl]
  split_ifs <;> simp

/-- Right-block entrywise evaluation of `lpBinaryBlockCheckX`. -/
@[simp, grind =]
theorem lpBinaryBlockCheckX_apply_inr {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq m₁] [DecidableEq n₂]
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L))
    (i : m₁ × n₂) (u : Fin L) (j : m₁ × m₂) (v : Fin L) :
    lpBinaryBlockCheckX B₁ B₂ (i, u) (Sum.inr j, v) =
      if i.1 = j.1 then circLift L (polyConj L (B₂ j.2 i.2)) u v else 0 := by
  simp only [lpBinaryBlockCheckX, circLiftBlockMatrix_apply, lpBlockCheckX_apply_inr]
  split_ifs <;> simp

/-- Left-block entrywise evaluation of `lpBinaryBlockCheckZ`. -/
@[simp, grind =]
theorem lpBinaryBlockCheckZ_apply_inl {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq n₁] [DecidableEq m₂]
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L))
    (i : n₁ × m₂) (u : Fin L) (j : n₁ × n₂) (v : Fin L) :
    lpBinaryBlockCheckZ B₁ B₂ (i, u) (Sum.inl j, v) =
      if i.1 = j.1 then circLift L (B₂ i.2 j.2) u v else 0 := by
  simp only [lpBinaryBlockCheckZ, circLiftBlockMatrix_apply, lpBlockCheckZ_apply_inl]
  split_ifs <;> simp

/-- Right-block entrywise evaluation of `lpBinaryBlockCheckZ`. -/
@[simp, grind =]
theorem lpBinaryBlockCheckZ_apply_inr {L : ℕ} {m₁ n₁ m₂ n₂ : Type*}
    [DecidableEq n₁] [DecidableEq m₂]
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L))
    (i : n₁ × m₂) (u : Fin L) (j : m₁ × m₂) (v : Fin L) :
    lpBinaryBlockCheckZ B₁ B₂ (i, u) (Sum.inr j, v) =
      if i.2 = j.2 then circLift L (polyConj L (B₁ j.1 i.1)) u v else 0 := by
  simp only [lpBinaryBlockCheckZ, circLiftBlockMatrix_apply, lpBlockCheckZ_apply_inr]
  split_ifs <;> simp

/-- Flattened `Fin`-indexed binary X-type lifted-product check matrix `H_X^Φ` along `Φ`. -/
def lpBinaryCheckXWith {L m₁ n₁ m₂ n₂ : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    Matrix (Fin (m₁ * n₂ * L)) (Fin ((n₁ * n₂ + m₁ * m₂) * L)) (ZMod 2) :=
  liftMatrixWith Φ (lpCheckX B₁ B₂)

/-- Flattened `Fin`-indexed binary Z-type lifted-product check matrix `H_Z^Φ` along `Φ`. -/
def lpBinaryCheckZWith {L m₁ n₁ m₂ n₂ : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    Matrix (Fin (n₁ * m₂ * L)) (Fin ((n₁ * n₂ + m₁ * m₂) * L)) (ZMod 2) :=
  liftMatrixWith Φ (lpCheckZ B₁ B₂)

/-- Defining equation for `lpBinaryCheckXWith`. -/
theorem lpBinaryCheckXWith_def {L m₁ n₁ m₂ n₂ : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    lpBinaryCheckXWith Φ B₁ B₂ = liftMatrixWith Φ (lpCheckX B₁ B₂) := (rfl)

/-- Defining equation for `lpBinaryCheckZWith`. -/
theorem lpBinaryCheckZWith_def {L m₁ n₁ m₂ n₂ : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    lpBinaryCheckZWith Φ B₁ B₂ = liftMatrixWith Φ (lpCheckZ B₁ B₂) := (rfl)

/-- Left-block entrywise evaluation of `lpBinaryCheckXWith` on `Fin.castAdd` indices. -/
@[simp, grind =]
theorem lpBinaryCheckXWith_apply_castAdd {L m₁ n₁ m₂ n₂ : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin m₁) (i₂ : Fin n₂) (u : Fin L)
    (j₁ : Fin n₁) (j₂ : Fin n₂) (v : Fin L) :
    lpBinaryCheckXWith Φ B₁ B₂
        (finProdFinEquiv (finProdFinEquiv (i₁, i₂), u))
        (finProdFinEquiv (Fin.castAdd (m₁ * m₂) (finProdFinEquiv (j₁, j₂)), v)) =
      Φ (if i₂ = j₂ then B₁ i₁ j₁ else 0) u v := by
  simp [lpBinaryCheckXWith]

/-- Left-block entrywise evaluation of `lpBinaryCheckXWith` on canonical indices. -/
theorem lpBinaryCheckXWith_apply_inl {L m₁ n₁ m₂ n₂ : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin m₁) (i₂ : Fin n₂) (u : Fin L)
    (j₁ : Fin n₁) (j₂ : Fin n₂) (v : Fin L) :
    lpBinaryCheckXWith Φ B₁ B₂
        (finProdFinEquiv (finProdFinEquiv (i₁, i₂), u))
        (finProdFinEquiv (finSumFinEquiv (Sum.inl (finProdFinEquiv (j₁, j₂))), v)) =
      Φ (if i₂ = j₂ then B₁ i₁ j₁ else 0) u v := by
  simp [lpBinaryCheckXWith]

/-- Right-block entrywise evaluation of `lpBinaryCheckXWith` on `Fin.natAdd` indices. -/
@[simp, grind =]
theorem lpBinaryCheckXWith_apply_natAdd {L m₁ n₁ m₂ n₂ : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin m₁) (i₂ : Fin n₂) (u : Fin L)
    (j₁ : Fin m₁) (j₂ : Fin m₂) (v : Fin L) :
    lpBinaryCheckXWith Φ B₁ B₂
        (finProdFinEquiv (finProdFinEquiv (i₁, i₂), u))
        (finProdFinEquiv (Fin.natAdd (n₁ * n₂) (finProdFinEquiv (j₁, j₂)), v)) =
      Φ (if i₁ = j₁ then polyConj L (B₂ j₂ i₂) else 0) u v := by
  simp [lpBinaryCheckXWith]

/-- Right-block entrywise evaluation of `lpBinaryCheckXWith` on canonical indices. -/
theorem lpBinaryCheckXWith_apply_inr {L m₁ n₁ m₂ n₂ : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin m₁) (i₂ : Fin n₂) (u : Fin L)
    (j₁ : Fin m₁) (j₂ : Fin m₂) (v : Fin L) :
    lpBinaryCheckXWith Φ B₁ B₂
        (finProdFinEquiv (finProdFinEquiv (i₁, i₂), u))
        (finProdFinEquiv (finSumFinEquiv (Sum.inr (finProdFinEquiv (j₁, j₂))), v)) =
      Φ (if i₁ = j₁ then polyConj L (B₂ j₂ i₂) else 0) u v := by
  simp [lpBinaryCheckXWith]

/-- General entrywise evaluation of `lpBinaryCheckXWith`. -/
theorem lpBinaryCheckXWith_apply {L m₁ n₁ m₂ n₂ : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (r : Fin (m₁ * n₂ * L)) (c : Fin ((n₁ * n₂ + m₁ * m₂) * L)) :
    lpBinaryCheckXWith Φ B₁ B₂ r c =
      Φ (lpCheckX B₁ B₂ r.divNat c.divNat) r.modNat c.modNat := by
  obtain ⟨⟨r₀, u⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨c₀, v⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp [lpBinaryCheckXWith]

/-- Left-block entrywise evaluation of `lpBinaryCheckZWith` on `Fin.castAdd` indices. -/
@[simp, grind =]
theorem lpBinaryCheckZWith_apply_castAdd {L m₁ n₁ m₂ n₂ : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin n₁) (i₂ : Fin m₂) (u : Fin L)
    (j₁ : Fin n₁) (j₂ : Fin n₂) (v : Fin L) :
    lpBinaryCheckZWith Φ B₁ B₂
        (finProdFinEquiv (finProdFinEquiv (i₁, i₂), u))
        (finProdFinEquiv (Fin.castAdd (m₁ * m₂) (finProdFinEquiv (j₁, j₂)), v)) =
      Φ (if i₁ = j₁ then B₂ i₂ j₂ else 0) u v := by
  simp [lpBinaryCheckZWith]

/-- Left-block entrywise evaluation of `lpBinaryCheckZWith` on canonical indices. -/
theorem lpBinaryCheckZWith_apply_inl {L m₁ n₁ m₂ n₂ : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin n₁) (i₂ : Fin m₂) (u : Fin L)
    (j₁ : Fin n₁) (j₂ : Fin n₂) (v : Fin L) :
    lpBinaryCheckZWith Φ B₁ B₂
        (finProdFinEquiv (finProdFinEquiv (i₁, i₂), u))
        (finProdFinEquiv (finSumFinEquiv (Sum.inl (finProdFinEquiv (j₁, j₂))), v)) =
      Φ (if i₁ = j₁ then B₂ i₂ j₂ else 0) u v := by
  simp [lpBinaryCheckZWith]

/-- Right-block entrywise evaluation of `lpBinaryCheckZWith` on `Fin.natAdd` indices. -/
@[simp, grind =]
theorem lpBinaryCheckZWith_apply_natAdd {L m₁ n₁ m₂ n₂ : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin n₁) (i₂ : Fin m₂) (u : Fin L)
    (j₁ : Fin m₁) (j₂ : Fin m₂) (v : Fin L) :
    lpBinaryCheckZWith Φ B₁ B₂
        (finProdFinEquiv (finProdFinEquiv (i₁, i₂), u))
        (finProdFinEquiv (Fin.natAdd (n₁ * n₂) (finProdFinEquiv (j₁, j₂)), v)) =
      Φ (if i₂ = j₂ then polyConj L (B₁ j₁ i₁) else 0) u v := by
  simp [lpBinaryCheckZWith]

/-- Right-block entrywise evaluation of `lpBinaryCheckZWith` on canonical indices. -/
theorem lpBinaryCheckZWith_apply_inr {L m₁ n₁ m₂ n₂ : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin n₁) (i₂ : Fin m₂) (u : Fin L)
    (j₁ : Fin m₁) (j₂ : Fin m₂) (v : Fin L) :
    lpBinaryCheckZWith Φ B₁ B₂
        (finProdFinEquiv (finProdFinEquiv (i₁, i₂), u))
        (finProdFinEquiv (finSumFinEquiv (Sum.inr (finProdFinEquiv (j₁, j₂))), v)) =
      Φ (if i₂ = j₂ then polyConj L (B₁ j₁ i₁) else 0) u v := by
  simp [lpBinaryCheckZWith]

/-- General entrywise evaluation of `lpBinaryCheckZWith`. -/
theorem lpBinaryCheckZWith_apply {L m₁ n₁ m₂ n₂ : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (r : Fin (n₁ * m₂ * L)) (c : Fin ((n₁ * n₂ + m₁ * m₂) * L)) :
    lpBinaryCheckZWith Φ B₁ B₂ r c =
      Φ (lpCheckZ B₁ B₂ r.divNat c.divNat) r.modNat c.modNat := by
  obtain ⟨⟨r₀, u⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨c₀, v⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp [lpBinaryCheckZWith]

/-- Decomposition of `lpBinaryCheckXWith` in terms of `Matrix.fromCols` and
`PaperLib.Matrix.kroneckerReindex`. -/
theorem lpBinaryCheckXWith_eq_fromCols {L m₁ n₁ m₂ n₂ : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    lpBinaryCheckXWith Φ B₁ B₂ =
      Matrix.reindex (Equiv.refl _)
        (finSumFinEquiv.trans (finCongr (Nat.add_mul (n₁ * n₂) (m₁ * m₂) L).symm))
        (Matrix.fromCols
          (liftMatrixWith Φ
            (PaperLib.Matrix.kroneckerReindex B₁
              (1 : Matrix (Fin n₂) (Fin n₂) (BinaryCyclicRing L))))
          (liftMatrixWith Φ
            (PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin m₁) (Fin m₁) (BinaryCyclicRing L))
              (matConjTranspose B₂)))) := by
  rw [lpBinaryCheckXWith_def, lpCheckX_eq_fromCols_kroneckerReindex, liftMatrixWith_fromCols]

/-- Decomposition of `lpBinaryCheckZWith` in terms of `Matrix.fromCols` and
`PaperLib.Matrix.kroneckerReindex`. -/
theorem lpBinaryCheckZWith_eq_fromCols {L m₁ n₁ m₂ n₂ : ℕ}
    (Φ : BinaryCyclicRing L → Matrix (Fin L) (Fin L) (ZMod 2))
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    lpBinaryCheckZWith Φ B₁ B₂ =
      Matrix.reindex (Equiv.refl _)
        (finSumFinEquiv.trans (finCongr (Nat.add_mul (n₁ * n₂) (m₁ * m₂) L).symm))
        (Matrix.fromCols
          (liftMatrixWith Φ
            (PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin n₁) (Fin n₁) (BinaryCyclicRing L))
              B₂))
          (liftMatrixWith Φ
            (PaperLib.Matrix.kroneckerReindex (matConjTranspose B₁)
              (1 : Matrix (Fin m₂) (Fin m₂) (BinaryCyclicRing L))))) := by
  rw [lpBinaryCheckZWith_def, lpCheckZ_eq_fromCols_kroneckerReindex, liftMatrixWith_fromCols]

/-- Standard circulant lifted binary X-type parity-check matrix `H_X = ℒ_L(B_X)`. -/
def lpBinaryCheckX {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    Matrix (Fin (m₁ * n₂ * L)) (Fin ((n₁ * n₂ + m₁ * m₂) * L)) (ZMod 2) :=
  circLiftMatrix (lpCheckX B₁ B₂)

/-- Standard circulant lifted binary Z-type parity-check matrix `H_Z = ℒ_L(B_Z)`. -/
def lpBinaryCheckZ {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    Matrix (Fin (n₁ * m₂ * L)) (Fin ((n₁ * n₂ + m₁ * m₂) * L)) (ZMod 2) :=
  circLiftMatrix (lpCheckZ B₁ B₂)

/-- Defining equation for `lpBinaryCheckX`. -/
theorem lpBinaryCheckX_def {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    lpBinaryCheckX B₁ B₂ = circLiftMatrix (lpCheckX B₁ B₂) := (rfl)

/-- Defining equation for `lpBinaryCheckZ`. -/
theorem lpBinaryCheckZ_def {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    lpBinaryCheckZ B₁ B₂ = circLiftMatrix (lpCheckZ B₁ B₂) := (rfl)

/-- Left-block entrywise evaluation of `lpBinaryCheckX` on `Fin.castAdd` indices. -/
@[simp, grind =]
theorem lpBinaryCheckX_apply_castAdd {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin m₁) (i₂ : Fin n₂) (u : Fin L)
    (j₁ : Fin n₁) (j₂ : Fin n₂) (v : Fin L) :
    lpBinaryCheckX B₁ B₂
        (finProdFinEquiv (finProdFinEquiv (i₁, i₂), u))
        (finProdFinEquiv (Fin.castAdd (m₁ * m₂) (finProdFinEquiv (j₁, j₂)), v)) =
      if i₂ = j₂ then circLift L (B₁ i₁ j₁) u v else 0 := by
  simp only [lpBinaryCheckX, circLiftMatrix_apply, lpCheckX_apply_castAdd]
  split_ifs <;> simp

/-- Left-block entrywise evaluation of `lpBinaryCheckX` on canonical indices. -/
theorem lpBinaryCheckX_apply_inl {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin m₁) (i₂ : Fin n₂) (u : Fin L)
    (j₁ : Fin n₁) (j₂ : Fin n₂) (v : Fin L) :
    lpBinaryCheckX B₁ B₂
        (finProdFinEquiv (finProdFinEquiv (i₁, i₂), u))
        (finProdFinEquiv (finSumFinEquiv (Sum.inl (finProdFinEquiv (j₁, j₂))), v)) =
      if i₂ = j₂ then circLift L (B₁ i₁ j₁) u v else 0 := by
  rw [finSumFinEquiv_apply_left, lpBinaryCheckX_apply_castAdd]

/-- Right-block entrywise evaluation of `lpBinaryCheckX` on `Fin.natAdd` indices. -/
@[simp, grind =]
theorem lpBinaryCheckX_apply_natAdd {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin m₁) (i₂ : Fin n₂) (u : Fin L)
    (j₁ : Fin m₁) (j₂ : Fin m₂) (v : Fin L) :
    lpBinaryCheckX B₁ B₂
        (finProdFinEquiv (finProdFinEquiv (i₁, i₂), u))
        (finProdFinEquiv (Fin.natAdd (n₁ * n₂) (finProdFinEquiv (j₁, j₂)), v)) =
      if i₁ = j₁ then circLift L (polyConj L (B₂ j₂ i₂)) u v else 0 := by
  simp only [lpBinaryCheckX, circLiftMatrix_apply, lpCheckX_apply_natAdd]
  split_ifs <;> simp

/-- Right-block entrywise evaluation of `lpBinaryCheckX` on canonical indices. -/
theorem lpBinaryCheckX_apply_inr {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin m₁) (i₂ : Fin n₂) (u : Fin L)
    (j₁ : Fin m₁) (j₂ : Fin m₂) (v : Fin L) :
    lpBinaryCheckX B₁ B₂
        (finProdFinEquiv (finProdFinEquiv (i₁, i₂), u))
        (finProdFinEquiv (finSumFinEquiv (Sum.inr (finProdFinEquiv (j₁, j₂))), v)) =
      if i₁ = j₁ then circLift L (polyConj L (B₂ j₂ i₂)) u v else 0 := by
  rw [finSumFinEquiv_apply_right, lpBinaryCheckX_apply_natAdd]

/-- General entrywise evaluation of `lpBinaryCheckX`. -/
theorem lpBinaryCheckX_apply {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (r : Fin (m₁ * n₂ * L)) (c : Fin ((n₁ * n₂ + m₁ * m₂) * L)) :
    lpBinaryCheckX B₁ B₂ r c =
      circLift L (lpCheckX B₁ B₂ r.divNat c.divNat) r.modNat c.modNat :=
  lpBinaryCheckXWith_apply (circLift L) B₁ B₂ r c

/-- Left-block entrywise evaluation of `lpBinaryCheckZ` on `Fin.castAdd` indices. -/
@[simp, grind =]
theorem lpBinaryCheckZ_apply_castAdd {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin n₁) (i₂ : Fin m₂) (u : Fin L)
    (j₁ : Fin n₁) (j₂ : Fin n₂) (v : Fin L) :
    lpBinaryCheckZ B₁ B₂
        (finProdFinEquiv (finProdFinEquiv (i₁, i₂), u))
        (finProdFinEquiv (Fin.castAdd (m₁ * m₂) (finProdFinEquiv (j₁, j₂)), v)) =
      if i₁ = j₁ then circLift L (B₂ i₂ j₂) u v else 0 := by
  simp only [lpBinaryCheckZ, circLiftMatrix_apply, lpCheckZ_apply_castAdd]
  split_ifs <;> simp

/-- Left-block entrywise evaluation of `lpBinaryCheckZ` on canonical indices. -/
theorem lpBinaryCheckZ_apply_inl {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin n₁) (i₂ : Fin m₂) (u : Fin L)
    (j₁ : Fin n₁) (j₂ : Fin n₂) (v : Fin L) :
    lpBinaryCheckZ B₁ B₂
        (finProdFinEquiv (finProdFinEquiv (i₁, i₂), u))
        (finProdFinEquiv (finSumFinEquiv (Sum.inl (finProdFinEquiv (j₁, j₂))), v)) =
      if i₁ = j₁ then circLift L (B₂ i₂ j₂) u v else 0 := by
  rw [finSumFinEquiv_apply_left, lpBinaryCheckZ_apply_castAdd]

/-- Right-block entrywise evaluation of `lpBinaryCheckZ` on `Fin.natAdd` indices. -/
@[simp, grind =]
theorem lpBinaryCheckZ_apply_natAdd {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin n₁) (i₂ : Fin m₂) (u : Fin L)
    (j₁ : Fin m₁) (j₂ : Fin m₂) (v : Fin L) :
    lpBinaryCheckZ B₁ B₂
        (finProdFinEquiv (finProdFinEquiv (i₁, i₂), u))
        (finProdFinEquiv (Fin.natAdd (n₁ * n₂) (finProdFinEquiv (j₁, j₂)), v)) =
      if i₂ = j₂ then circLift L (polyConj L (B₁ j₁ i₁)) u v else 0 := by
  simp only [lpBinaryCheckZ, circLiftMatrix_apply, lpCheckZ_apply_natAdd]
  split_ifs <;> simp

/-- Right-block entrywise evaluation of `lpBinaryCheckZ` on canonical indices. -/
theorem lpBinaryCheckZ_apply_inr {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (i₁ : Fin n₁) (i₂ : Fin m₂) (u : Fin L)
    (j₁ : Fin m₁) (j₂ : Fin m₂) (v : Fin L) :
    lpBinaryCheckZ B₁ B₂
        (finProdFinEquiv (finProdFinEquiv (i₁, i₂), u))
        (finProdFinEquiv (finSumFinEquiv (Sum.inr (finProdFinEquiv (j₁, j₂))), v)) =
      if i₂ = j₂ then circLift L (polyConj L (B₁ j₁ i₁)) u v else 0 := by
  rw [finSumFinEquiv_apply_right, lpBinaryCheckZ_apply_natAdd]

/-- General entrywise evaluation of `lpBinaryCheckZ`. -/
theorem lpBinaryCheckZ_apply {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L))
    (r : Fin (n₁ * m₂ * L)) (c : Fin ((n₁ * n₂ + m₁ * m₂) * L)) :
    lpBinaryCheckZ B₁ B₂ r c =
      circLift L (lpCheckZ B₁ B₂ r.divNat c.divNat) r.modNat c.modNat :=
  lpBinaryCheckZWith_apply (circLift L) B₁ B₂ r c

/-- Decomposition of `lpBinaryCheckX` in terms of `Matrix.fromCols` and
`PaperLib.Matrix.kroneckerReindex`. -/
theorem lpBinaryCheckX_eq_fromCols {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    lpBinaryCheckX B₁ B₂ =
      Matrix.reindex (Equiv.refl _)
        (finSumFinEquiv.trans (finCongr (Nat.add_mul (n₁ * n₂) (m₁ * m₂) L).symm))
        (Matrix.fromCols
          (circLiftMatrix
            (PaperLib.Matrix.kroneckerReindex B₁
              (1 : Matrix (Fin n₂) (Fin n₂) (BinaryCyclicRing L))))
          (circLiftMatrix
            (PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin m₁) (Fin m₁) (BinaryCyclicRing L))
              (matConjTranspose B₂)))) :=
  lpBinaryCheckXWith_eq_fromCols (circLift L) B₁ B₂

/-- Decomposition of `lpBinaryCheckZ` in terms of `Matrix.fromCols` and
`PaperLib.Matrix.kroneckerReindex`. -/
theorem lpBinaryCheckZ_eq_fromCols {L m₁ n₁ m₂ n₂ : ℕ}
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    lpBinaryCheckZ B₁ B₂ =
      Matrix.reindex (Equiv.refl _)
        (finSumFinEquiv.trans (finCongr (Nat.add_mul (n₁ * n₂) (m₁ * m₂) L).symm))
        (Matrix.fromCols
          (circLiftMatrix
            (PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin n₁) (Fin n₁) (BinaryCyclicRing L))
              B₂))
          (circLiftMatrix
            (PaperLib.Matrix.kroneckerReindex (matConjTranspose B₁)
              (1 : Matrix (Fin m₂) (Fin m₂) (BinaryCyclicRing L))))) :=
  lpBinaryCheckZWith_eq_fromCols (circLift L) B₁ B₂

end BinaryCheckMatrices

/-! ### Lifted-product CSS orthogonality -/

noncomputable section Orthogonality

private lemma matConjTranspose_reindex {α β α' β' : Type*} {L : ℕ}
    (e₁ : α ≃ α') (e₂ : β ≃ β') (M : Matrix α β (BinaryCyclicRing L)) :
    matConjTranspose (Matrix.reindex e₁ e₂ M) = Matrix.reindex e₂ e₁ (matConjTranspose M) := by
  ext i j
  rfl

/-- Polynomial-domain lifted-product orthogonality `B_X B_Z^* = 0` on block-indexed matrices over
`BinaryCyclicRing L` (`L ≠ 0`). -/
theorem lpBlockCheckX_mul_matConjTranspose_lpBlockCheckZ
    {L : ℕ} [NeZero L] {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L)) :
    lpBlockCheckX B₁ B₂ * matConjTranspose (lpBlockCheckZ B₁ B₂) = 0 := by
  rw [lpBlockCheckX_def, lpBlockCheckZ_def, matConjTranspose_fromCols,
    matConjTranspose_kronecker, matConjTranspose_kronecker,
    matConjTranspose_one, matConjTranspose_one, matConjTranspose_involutive,
    Matrix.fromCols_mul_fromRows,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp

/-- Polynomial-domain lifted-product orthogonality `B_X B_Z^* = 0` on canonically `Fin`-reindexed
check matrices over `BinaryCyclicRing L` (`L ≠ 0`). -/
theorem lpCheckX_mul_matConjTranspose_lpCheckZ
    {L m₁ n₁ m₂ n₂ : ℕ} [NeZero L]
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    lpCheckX B₁ B₂ * matConjTranspose (lpCheckZ B₁ B₂) = 0 := by
  let eX : Fin m₁ × Fin n₂ ≃ Fin (m₁ * n₂) := finProdFinEquiv
  let eZ : Fin n₁ × Fin m₂ ≃ Fin (n₁ * m₂) := finProdFinEquiv
  let eC : (Fin n₁ × Fin n₂) ⊕ (Fin m₁ × Fin m₂) ≃ Fin (n₁ * n₂ + m₁ * m₂) :=
    (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  change Matrix.reindex eX eC (lpBlockCheckX B₁ B₂) *
      matConjTranspose (Matrix.reindex eZ eC (lpBlockCheckZ B₁ B₂)) = 0
  rw [matConjTranspose_reindex]
  simp only [Matrix.reindex_apply]
  trans ((lpBlockCheckX B₁ B₂ * matConjTranspose (lpBlockCheckZ B₁ B₂)).submatrix
    eX.symm eZ.symm)
  · exact Matrix.submatrix_mul_equiv (lpBlockCheckX B₁ B₂)
      (matConjTranspose (lpBlockCheckZ B₁ B₂)) eX.symm eC.symm eZ.symm
  · rw [lpBlockCheckX_mul_matConjTranspose_lpBlockCheckZ]
    ext i j
    simp

/-- Conditional CSS orthogonality for block-lifted check matrices along any conjugate-compatible
ring homomorphism `Φ`. -/
theorem lpBinaryBlockCheckXWith_mul_transpose_eq_zero
    {L : ℕ} [NeZero L] {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (Φ : BinaryCyclicRing L →+* Matrix (Fin L) (Fin L) (ZMod 2))
    (hΦ : IsConjugateCompatible Φ)
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L)) :
    lpBinaryBlockCheckXWith Φ B₁ B₂ * (lpBinaryBlockCheckZWith Φ B₁ B₂)ᵀ = 0 := by
  rw [lpBinaryBlockCheckXWith_def, lpBinaryBlockCheckZWith_def,
    ← liftBlockMatrixWith_matConjTranspose Φ hΦ (lpBlockCheckZ B₁ B₂),
    ← liftBlockMatrixWith_mul Φ, lpBlockCheckX_mul_matConjTranspose_lpBlockCheckZ,
    liftBlockMatrixWith_zero]

/-- Block-lifted check matrices along a conjugate-compatible ring homomorphism `Φ` form a CSS
pair. -/
theorem isCSSPair_lpBinaryBlockCheckWith
    {L : ℕ} [NeZero L] {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (Φ : BinaryCyclicRing L →+* Matrix (Fin L) (Fin L) (ZMod 2))
    (hΦ : IsConjugateCompatible Φ)
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L)) :
    IsCSSPair (lpBinaryBlockCheckXWith Φ B₁ B₂) (lpBinaryBlockCheckZWith Φ B₁ B₂) :=
  lpBinaryBlockCheckXWith_mul_transpose_eq_zero Φ hΦ B₁ B₂

/-- Unconditional CSS orthogonality for standard block-circulant lifted check matrices (`L ≠ 0`).
-/
theorem lpBinaryBlockCheckX_mul_transpose_eq_zero
    {L : ℕ} [NeZero L] {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L)) :
    lpBinaryBlockCheckX B₁ B₂ * (lpBinaryBlockCheckZ B₁ B₂)ᵀ = 0 :=
  lpBinaryBlockCheckXWith_mul_transpose_eq_zero (circLift L).toRingHom
    (isConjugateCompatible_circLift L) B₁ B₂

/-- Standard block-circulant lifted check matrices form a CSS pair (`L ≠ 0`). -/
theorem isCSSPair_lpBinaryBlockCheck
    {L : ℕ} [NeZero L] {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (B₁ : Matrix m₁ n₁ (BinaryCyclicRing L))
    (B₂ : Matrix m₂ n₂ (BinaryCyclicRing L)) :
    IsCSSPair (lpBinaryBlockCheckX B₁ B₂) (lpBinaryBlockCheckZ B₁ B₂) :=
  lpBinaryBlockCheckX_mul_transpose_eq_zero B₁ B₂

/-- Conditional CSS orthogonality `H_X^Φ (H_Z^Φ)^T = 0` for flattened lifted-product check
matrices along any conjugate-compatible ring homomorphism `Φ` (`L ≠ 0`). -/
theorem lpBinaryCheckXWith_mul_transpose_eq_zero
    {L m₁ n₁ m₂ n₂ : ℕ} [NeZero L]
    (Φ : BinaryCyclicRing L →+* Matrix (Fin L) (Fin L) (ZMod 2))
    (hΦ : IsConjugateCompatible Φ)
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    lpBinaryCheckXWith Φ B₁ B₂ * (lpBinaryCheckZWith Φ B₁ B₂)ᵀ = 0 := by
  rw [lpBinaryCheckXWith_def, lpBinaryCheckZWith_def,
    ← liftMatrixWith_matConjTranspose Φ hΦ (lpCheckZ B₁ B₂),
    ← liftMatrixWith_mul Φ, lpCheckX_mul_matConjTranspose_lpCheckZ,
    liftMatrixWith_zero]

/-- Flattened lifted-product check matrices along a conjugate-compatible ring homomorphism `Φ` form
a CSS pair (`L ≠ 0`). -/
theorem isCSSPair_lpBinaryCheckWith
    {L m₁ n₁ m₂ n₂ : ℕ} [NeZero L]
    (Φ : BinaryCyclicRing L →+* Matrix (Fin L) (Fin L) (ZMod 2))
    (hΦ : IsConjugateCompatible Φ)
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    IsCSSPair (lpBinaryCheckXWith Φ B₁ B₂) (lpBinaryCheckZWith Φ B₁ B₂) :=
  lpBinaryCheckXWith_mul_transpose_eq_zero Φ hΦ B₁ B₂

/-- Binary CSS quantum code constructed from `B₁` and `B₂` via a conjugate-compatible ring
homomorphism `Φ` (`L ≠ 0`). -/
def lpCSSCodeWith
    {L m₁ n₁ m₂ n₂ : ℕ} [NeZero L]
    (Φ : BinaryCyclicRing L →+* Matrix (Fin L) (Fin L) (ZMod 2))
    (hΦ : IsConjugateCompatible Φ)
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    CSSCode (ZMod 2) (Fin ((n₁ * n₂ + m₁ * m₂) * L))
      (Fin (m₁ * n₂ * L)) (Fin (n₁ * m₂ * L)) where
  checkX := lpBinaryCheckXWith Φ B₁ B₂
  checkZ := lpBinaryCheckZWith Φ B₁ B₂
  comm := lpBinaryCheckXWith_mul_transpose_eq_zero Φ hΦ B₁ B₂

/-- The X parity-check matrix of `lpCSSCodeWith Φ hΦ B₁ B₂` is `lpBinaryCheckXWith Φ B₁ B₂`. -/
@[simp]
theorem lpCSSCodeWith_checkX
    {L m₁ n₁ m₂ n₂ : ℕ} [NeZero L]
    (Φ : BinaryCyclicRing L →+* Matrix (Fin L) (Fin L) (ZMod 2))
    (hΦ : IsConjugateCompatible Φ)
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    (lpCSSCodeWith Φ hΦ B₁ B₂).checkX = lpBinaryCheckXWith Φ B₁ B₂ := (rfl)

/-- The Z parity-check matrix of `lpCSSCodeWith Φ hΦ B₁ B₂` is `lpBinaryCheckZWith Φ B₁ B₂`. -/
@[simp]
theorem lpCSSCodeWith_checkZ
    {L m₁ n₁ m₂ n₂ : ℕ} [NeZero L]
    (Φ : BinaryCyclicRing L →+* Matrix (Fin L) (Fin L) (ZMod 2))
    (hΦ : IsConjugateCompatible Φ)
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    (lpCSSCodeWith Φ hΦ B₁ B₂).checkZ = lpBinaryCheckZWith Φ B₁ B₂ := (rfl)

/-- Unconditional CSS orthogonality `H_X H_Z^T = 0` for flattened lifted-product check matrices
under standard circulant lifting (`L ≠ 0`). -/
theorem lpBinaryCheckX_mul_transpose_eq_zero
    {L m₁ n₁ m₂ n₂ : ℕ} [NeZero L]
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    lpBinaryCheckX B₁ B₂ * (lpBinaryCheckZ B₁ B₂)ᵀ = 0 :=
  lpBinaryCheckXWith_mul_transpose_eq_zero (circLift L).toRingHom
    (isConjugateCompatible_circLift L) B₁ B₂

/-- Flattened lifted-product check matrices under standard circulant lifting form a CSS pair
(`L ≠ 0`). -/
theorem isCSSPair_lpBinaryCheck
    {L m₁ n₁ m₂ n₂ : ℕ} [NeZero L]
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    IsCSSPair (lpBinaryCheckX B₁ B₂) (lpBinaryCheckZ B₁ B₂) :=
  lpBinaryCheckX_mul_transpose_eq_zero B₁ B₂

/-- Binary lifted-product CSS quantum code constructed from `B₁` and `B₂` under standard circulant
lifting (`L ≠ 0`). -/
def lpCSSCode
    {L m₁ n₁ m₂ n₂ : ℕ} [NeZero L]
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    CSSCode (ZMod 2) (Fin ((n₁ * n₂ + m₁ * m₂) * L))
      (Fin (m₁ * n₂ * L)) (Fin (n₁ * m₂ * L)) where
  checkX := lpBinaryCheckX B₁ B₂
  checkZ := lpBinaryCheckZ B₁ B₂
  comm := lpBinaryCheckX_mul_transpose_eq_zero B₁ B₂

/-- The X parity-check matrix of `lpCSSCode B₁ B₂` is `lpBinaryCheckX B₁ B₂`. -/
@[simp]
theorem lpCSSCode_checkX
    {L m₁ n₁ m₂ n₂ : ℕ} [NeZero L]
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    (lpCSSCode B₁ B₂).checkX = lpBinaryCheckX B₁ B₂ := (rfl)

/-- The Z parity-check matrix of `lpCSSCode B₁ B₂` is `lpBinaryCheckZ B₁ B₂`. -/
@[simp]
theorem lpCSSCode_checkZ
    {L m₁ n₁ m₂ n₂ : ℕ} [NeZero L]
    (B₁ : Matrix (Fin m₁) (Fin n₁) (BinaryCyclicRing L))
    (B₂ : Matrix (Fin m₂) (Fin n₂) (BinaryCyclicRing L)) :
    (lpCSSCode B₁ B₂).checkZ = lpBinaryCheckZ B₁ B₂ := (rfl)

end Orthogonality

/-! ### Concrete asymmetric witness and conjugate-compatibility sharpness -/

noncomputable section Witnesses

/-- Base parity-check matrix `[1 + D, 1 + D^2]` over `BinaryCyclicRing 3` for the concrete
asymmetric lifted-product CSS code witness. -/
def asymmetricLPWitnessB₁ : Matrix (Fin 1) (Fin 2) (BinaryCyclicRing 3) :=
  Matrix.of fun _ j ↦ if j = 0 then 1 + binaryCyclicGen 3 else 1 + binaryCyclicGen 3 ^ 2

/-- Base parity-check matrix `[1 + D; 1 + D^2]` over `BinaryCyclicRing 3` for the concrete
asymmetric lifted-product CSS code witness. -/
def asymmetricLPWitnessB₂ : Matrix (Fin 2) (Fin 1) (BinaryCyclicRing 3) :=
  Matrix.of fun i _ ↦ if i = 0 then 1 + binaryCyclicGen 3 else 1 + binaryCyclicGen 3 ^ 2

/-- Concrete asymmetric lifted-product binary CSS code on `(2 * 1 + 1 * 2) * 3 = 12` physical
qubits constructed from `1 × 2` and `2 × 1` base matrices over `BinaryCyclicRing 3`. -/
def asymmetricLPWitnessCSSCode :
    CSSCode (ZMod 2) (Fin ((2 * 1 + 1 * 2) * 3)) (Fin (1 * 1 * 3)) (Fin (2 * 2 * 3)) :=
  lpCSSCode asymmetricLPWitnessB₁ asymmetricLPWitnessB₂

private lemma sum_circPermMatrix_one_add_one (u : Fin 3) :
    (∑ v : Fin 3, ((1 + circPermMatrix 3 1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) u v)) = 0 := by
  fin_cases u <;> decide

private lemma sum_circPermMatrix_one_add_two (u : Fin 3) :
    (∑ v : Fin 3, ((1 + circPermMatrix 3 2 : Matrix (Fin 3) (Fin 3) (ZMod 2)) u v)) = 0 := by
  fin_cases u <;> decide

/-- The concrete asymmetric `12`-qubit lifted-product CSS code `asymmetricLPWitnessCSSCode`
encodes at least one logical qubit (`0 < logicalQubits`). -/
theorem asymmetricLPWitnessCSSCode_logicalQubits_pos :
    0 < asymmetricLPWitnessCSSCode.logicalQubits := by
  let x : Fin ((2 * 1 + 1 * 2) * 3) → ZMod 2 :=
    fun c ↦ if c.divNat = finSumFinEquiv (Sum.inl (finProdFinEquiv (0, 0))) then 1 else 0
  have hxCode : x ∈ asymmetricLPWitnessCSSCode.codeX := by
    rw [CSSCode.mem_codeX_iff]
    ext r
    obtain ⟨⟨r₀, u⟩, rfl⟩ := finProdFinEquiv.surjective r
    obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective r₀
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Pi.zero_apply,
      asymmetricLPWitnessCSSCode, lpCSSCode_checkZ]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single
      (finSumFinEquiv (Sum.inl (finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)))))]
    · simp only [finProdFinEquiv_divNat, ↓reduceIte, mul_one, x, finSumFinEquiv_apply_left,
        lpBinaryCheckZ_apply_castAdd]
      split_ifs with hi
      · subst hi
        fin_cases i₂
        · have hB : asymmetricLPWitnessB₂ 0 0 = 1 + binaryCyclicGen 3 := rfl
          change ∑ v : Fin 3, (circLift 3) (asymmetricLPWitnessB₂ 0 0) u v = 0
          rw [hB, map_add, map_one, circLift_gen]
          exact sum_circPermMatrix_one_add_one u
        · have hB : asymmetricLPWitnessB₂ 1 0 = 1 + binaryCyclicGen 3 ^ 2 := rfl
          change ∑ v : Fin 3, (circLift 3) (asymmetricLPWitnessB₂ 1 0) u v = 0
          rw [hB, map_add, map_one, circLift_gen_pow]
          exact sum_circPermMatrix_one_add_two u
      · simp
    · intro c₀ _ hc₀
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      simp only [finProdFinEquiv_divNat, hc₀, ↓reduceIte, mul_zero, x]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hxStab : x ∉ asymmetricLPWitnessCSSCode.stabX := by
    rw [CSSCode.mem_stabX_iff]
    rintro ⟨a, ha⟩
    let c₀ : Fin (2 * 1 + 1 * 2) := finSumFinEquiv (Sum.inl (finProdFinEquiv (0, 0)))
    have hsum_x : (∑ v : Fin 3, x (finProdFinEquiv (c₀, v))) = 1 := by
      simp only [finProdFinEquiv_divNat, x]
      decide
    have hsum_row : ∀ r : Fin (1 * 1 * 3),
        (∑ v : Fin 3, asymmetricLPWitnessCSSCode.checkX r (finProdFinEquiv (c₀, v))) = 0 := by
      intro r
      obtain ⟨⟨r₀, u⟩, rfl⟩ := finProdFinEquiv.surjective r
      obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective r₀
      rw [Fin.eq_zero i₁, Fin.eq_zero i₂]
      simp only [asymmetricLPWitnessCSSCode, lpCSSCode_checkX, c₀, finSumFinEquiv_apply_left,
        lpBinaryCheckX_apply_castAdd, ↓reduceIte]
      have hB : asymmetricLPWitnessB₁ 0 0 = 1 + binaryCyclicGen 3 := rfl
      rw [hB, map_add, map_one, circLift_gen]
      exact sum_circPermMatrix_one_add_one u
    have hsum_vec : (∑ v : Fin 3, (a ᵥ* asymmetricLPWitnessCSSCode.checkX)
        (finProdFinEquiv (c₀, v))) = 0 := by
      simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [← Finset.mul_sum, hsum_row r, mul_zero]
    rw [ha, hsum_x] at hsum_vec
    exact one_ne_zero hsum_vec
  have hne :
      asymmetricLPWitnessCSSCode.stabX.comap asymmetricLPWitnessCSSCode.codeX.subtype ≠ ⊤ := by
    intro htop
    have hmem : (⟨x, hxCode⟩ : asymmetricLPWitnessCSSCode.codeX) ∈
        asymmetricLPWitnessCSSCode.stabX.comap asymmetricLPWitnessCSSCode.codeX.subtype :=
      htop.symm ▸ Submodule.mem_top
    exact hxStab hmem
  have hnt : Nontrivial (asymmetricLPWitnessCSSCode.codeX ⧸
      asymmetricLPWitnessCSSCode.stabX.comap asymmetricLPWitnessCSSCode.codeX.subtype) :=
    Submodule.Quotient.nontrivial_iff.mpr hne
  rw [← asymmetricLPWitnessCSSCode.finrank_logicalX_quotient]
  exact Module.finrank_pos

/-- Sharpness counterexample for conjugate compatibility: dropping `IsConjugateCompatible` on
`Φ : BinaryCyclicRing 3 →+* Matrix (Fin 3) (Fin 3) (ZMod 2)` allows
`lpBinaryCheckXWith Φ B₁ B₂ * (lpBinaryCheckZWith Φ B₁ B₂)ᵀ ≠ 0`. -/
theorem exists_ringHom_lpBinaryCheck_mul_transpose_ne_zero :
    ∃ (Φ : BinaryCyclicRing 3 →+* Matrix (Fin 3) (Fin 3) (ZMod 2))
      (B₁ : Matrix (Fin 1) (Fin 1) (BinaryCyclicRing 3))
      (B₂ : Matrix (Fin 1) (Fin 1) (BinaryCyclicRing 3)),
      lpBinaryCheckXWith Φ B₁ B₂ * (lpBinaryCheckZWith Φ B₁ B₂)ᵀ ≠ 0 := by
  let A : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1)
    else if i = 1 then (if j = 2 then 1 else 0)
    else (if j = 2 then 0 else 1)
  have hA3 : A ^ 3 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  let Φ : BinaryCyclicRing 3 →+* Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    Ideal.Quotient.lift (Ideal.span ({Polynomial.X ^ 3 + 1} : Set (Polynomial (ZMod 2))))
      (Polynomial.aeval A :
        Polynomial (ZMod 2) →ₐ[ZMod 2] Matrix (Fin 3) (Fin 3) (ZMod 2)).toRingHom
      fun f hf ↦ by
        obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
        have hpow : A ^ 3 + 1 = 0 := by
          rw [hA3]
          ext i j
          fin_cases i <;> fin_cases j <;> decide
        simp [hpow]
  have hgenA : Φ (binaryCyclicGen 3) = A := by
    change Ideal.Quotient.lift _ _ _ (Ideal.Quotient.mk _ Polynomial.X) = A
    rw [Ideal.Quotient.lift_mk]
    simp
  let B₁ : Matrix (Fin 1) (Fin 1) (BinaryCyclicRing 3) := Matrix.of fun _ _ ↦ binaryCyclicGen 3
  let B₂ : Matrix (Fin 1) (Fin 1) (BinaryCyclicRing 3) := 1
  refine ⟨Φ, B₁, B₂, fun hzero ↦ ?_⟩
  have h00 := congrFun (congrFun hzero 0) 0
  have h0_eq : (0 : Fin (1 * 1 * 3)) = finProdFinEquiv (finProdFinEquiv (0, 0), 0) := rfl
  rw [Matrix.mul_apply, Matrix.zero_apply, h0_eq, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one] at h00
  simp only [Matrix.transpose_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    lpBinaryCheckXWith_apply_castAdd, lpBinaryCheckZWith_apply_castAdd,
    lpBinaryCheckXWith_apply_natAdd, lpBinaryCheckZWith_apply_natAdd, ↓reduceIte, B₁, B₂,
    Matrix.of_apply, Matrix.one_apply, map_one, polyConj_gen, map_pow, hgenA] at h00
  exact absurd h00 (by decide)

end Witnesses

end TauCeti
