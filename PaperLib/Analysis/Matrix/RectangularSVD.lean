module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Rectangular Unitary Singular Value Decomposition and Moore–Penrose Pseudoinverse

This module develops rectangular unitary (over `ℂ`) and orthogonal (over `ℝ`) singular value
decompositions (`Matrix.UnitarySVD`) for finite matrices `Matrix (Fin m) (Fin n) 𝕜` over an
arbitrary `[RCLike 𝕜]` scalar field, on top of `Mathlib` and `TauCeti`'s operator singular values:

1. **Structures and basic calculus**: `Matrix.UnitarySVD 𝕜 m n` storing left unitary candidate `U`,
   nonincreasing real singular-value vector `σ : Fin (min m n) → ℝ`, and right unitary candidate
   `V`, together with the rectangular diagonal matrix `sigmaMatrix`, the pseudoinverse diagonal
   `pinvSigmaMatrix`, reconstruction `eval`, conjugate-transpose duality `conjTranspose`, and the
   validity predicate `IsUnitarySVD`.
2. **Existence, spectral identification, and Moore–Penrose formula**: unconditional existence
   `Matrix.exists_unitarySVD` lifted from `LinearMap.exists_linearIsometryEquiv_eq_comp_toLin_comp`,
   canonical constructor `Matrix.canonicalUnitarySVD`, exact identification
   `IsUnitarySVD.singularValues_eq` with `(toEuclideanLin W).singularValues`, rank characterization
   `IsUnitarySVD.sigma_pos_iff_lt_rank`, singular-vector action and Gram diagonalizations, and the
   closed-form pseudoinverse formula `IsUnitarySVD.pinv_eq`: `W.pinv = D.V * D.pinvSigmaMatrix *
   D.Uᴴ`.
3. **Hermitian and positive-semidefinite specializations**: `IsHermitian` magnitude-antitone unitary
   diagonalization and `PosSemidef.exists_unitarySVD_eq_self` producing `D.IsUnitarySVD W` with
   `D.V = D.U`.
4. **Non-square complex and real witnesses**: positive non-square `2 × 3` SVD witness over `ℂ` and
   negative non-unitary sharpness witness.

## Main declarations

- `Matrix.UnitarySVD`, `Matrix.UnitarySVD.sigmaMatrix`, `Matrix.UnitarySVD.pinvSigmaMatrix`,
  `Matrix.UnitarySVD.eval`, `Matrix.UnitarySVD.conjTranspose`, `Matrix.UnitarySVD.IsUnitarySVD`.
- `Matrix.exists_unitarySVD`, `Matrix.canonicalUnitarySVD`,
  `Matrix.isUnitarySVD_canonicalUnitarySVD`.
- `Matrix.UnitarySVD.IsUnitarySVD.singularValues_eq`,
  `Matrix.UnitarySVD.IsUnitarySVD.singularValues_unique`,
  `Matrix.UnitarySVD.IsUnitarySVD.sigma_pos_iff_lt_rank`,
  `Matrix.UnitarySVD.IsUnitarySVD.card_pos_eq_rank`,
  `Matrix.UnitarySVD.IsUnitarySVD.mulVec_col_V`,
  `Matrix.UnitarySVD.IsUnitarySVD.conjTranspose_mulVec_col_U`,
  `Matrix.UnitarySVD.IsUnitarySVD.conjTranspose_mul_self_eq`,
  `Matrix.UnitarySVD.IsUnitarySVD.mul_conjTranspose_eq`,
  `Matrix.UnitarySVD.IsUnitarySVD.pinv_eq`.
- `Matrix.IsHermitian.exists_unitary_mul_diagonal_mul_conjTranspose_abs_antitone`,
  `Matrix.PosSemidef.exists_unitarySVD_eq_self`.
- `Matrix.exists_unitarySVD_complex_two_three_witness`,
  `Matrix.exists_not_isUnitarySVD_two_three_witness`.

## References

* Oskar Kędzierski, *The Reverse Order Law and the Riccati Equation*, arXiv:2409.09035 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Rectangular Unitary SVD Structure and Algebraic Calculus -/

section Structures

/-- A rectangular unitary singular value decomposition candidate for an `m × n` matrix over `𝕜`,
storing a left unitary matrix candidate `U : Matrix (Fin m) (Fin m) 𝕜`, real singular-value
vector `σ : Fin (min m n) → ℝ`, and right unitary candidate `V : Matrix (Fin n) (Fin n) 𝕜`. -/
@[ext]
structure UnitarySVD (𝕜 : Type*) (m n : ℕ) where
  /-- Left unitary factor candidate of size `m × m`. -/
  U : Matrix (Fin m) (Fin m) 𝕜
  /-- Vector of `min m n` real singular values. -/
  σ : Fin (min m n) → ℝ
  /-- Right unitary factor candidate of size `n × n`. -/
  V : Matrix (Fin n) (Fin n) 𝕜

section ConjTransposeBasic

variable {𝕜 : Type*} {m n : ℕ}

/-- Conjugate transpose of a `UnitarySVD`, swapping `U` and `V` and reindexing `σ` along
`min_comm n m`. -/
def UnitarySVD.conjTranspose (D : UnitarySVD 𝕜 m n) : UnitarySVD 𝕜 n m :=
  ⟨D.V, D.σ ∘ Fin.cast (min_comm n m), D.U⟩

/-- Definitional expansion of `Matrix.UnitarySVD.conjTranspose`. -/
theorem UnitarySVD.conjTranspose_def (D : UnitarySVD 𝕜 m n) :
    D.conjTranspose = ⟨D.V, D.σ ∘ Fin.cast (min_comm n m), D.U⟩ := rfl

/-- Left factor of `D.conjTranspose`. -/
@[simp, grind =]
theorem UnitarySVD.conjTranspose_U (D : UnitarySVD 𝕜 m n) : D.conjTranspose.U = D.V := rfl

/-- Singular-value vector of `D.conjTranspose`. -/
@[simp, grind =]
theorem UnitarySVD.conjTranspose_σ (D : UnitarySVD 𝕜 m n) :
    D.conjTranspose.σ = D.σ ∘ Fin.cast (min_comm n m) := rfl

/-- Right factor of `D.conjTranspose`. -/
@[simp, grind =]
theorem UnitarySVD.conjTranspose_V (D : UnitarySVD 𝕜 m n) : D.conjTranspose.V = D.U := rfl

/-- Involution law for `Matrix.UnitarySVD.conjTranspose`. -/
@[simp, grind =]
theorem UnitarySVD.conjTranspose_conjTranspose (D : UnitarySVD 𝕜 m n) :
    D.conjTranspose.conjTranspose = D := by
  ext i j <;> simp

end ConjTransposeBasic

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- The `m × n` rectangular diagonal matrix carrying the singular values `D.σ` on its main
diagonal and zeros elsewhere. -/
def UnitarySVD.sigmaMatrix (D : UnitarySVD 𝕜 m n) : Matrix (Fin m) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦
    if h : i.val = j.val then ((D.σ ⟨i.val, Nat.lt_min.2 ⟨i.isLt, h ▸ j.isLt⟩⟩ : ℝ) : 𝕜) else 0

/-- Definitional expansion of `Matrix.UnitarySVD.sigmaMatrix`. -/
theorem UnitarySVD.sigmaMatrix_def (D : UnitarySVD 𝕜 m n) :
    D.sigmaMatrix = Matrix.of fun i j ↦
      if h : i.val =
          j.val then ((D.σ ⟨i.val, Nat.lt_min.2 ⟨i.isLt, h ▸ j.isLt⟩⟩ : ℝ) : 𝕜) else 0 := rfl

/-- Entrywise formula for `Matrix.UnitarySVD.sigmaMatrix`. -/
@[simp, grind =]
theorem UnitarySVD.sigmaMatrix_apply (D : UnitarySVD 𝕜 m n) (i : Fin m) (j : Fin n) :
    D.sigmaMatrix i j =
      if h : i.val =
          j.val then ((D.σ ⟨i.val, Nat.lt_min.2 ⟨i.isLt, h ▸ j.isLt⟩⟩ : ℝ) : 𝕜) else 0 := rfl

/-- The `n × m` rectangular diagonal pseudoinverse matrix carrying `(D.σ k)⁻¹` on the main
diagonal (with `0⁻¹ = 0`) and zeros elsewhere. -/
noncomputable def UnitarySVD.pinvSigmaMatrix (D : UnitarySVD 𝕜 m n) : Matrix (Fin n) (Fin m) 𝕜 :=
  Matrix.of fun j i ↦
    if h : j.val = i.val then (((D.σ ⟨j.val, Nat.lt_min.2 ⟨h ▸ i.isLt, j.isLt⟩⟩)⁻¹ : ℝ) : 𝕜) else 0

/-- Definitional expansion of `Matrix.UnitarySVD.pinvSigmaMatrix`. -/
theorem UnitarySVD.pinvSigmaMatrix_def (D : UnitarySVD 𝕜 m n) :
    D.pinvSigmaMatrix = Matrix.of fun j i ↦
      if h : j.val =
          i.val then (((D.σ ⟨j.val, Nat.lt_min.2 ⟨h ▸ i.isLt, j.isLt⟩⟩)⁻¹ : ℝ) : 𝕜) else 0 := rfl

/-- Entrywise formula for `Matrix.UnitarySVD.pinvSigmaMatrix`. -/
@[simp, grind =]
theorem UnitarySVD.pinvSigmaMatrix_apply (D : UnitarySVD 𝕜 m n) (j : Fin n) (i : Fin m) :
    D.pinvSigmaMatrix j i =
      if h : j.val =
          i.val then (((D.σ ⟨j.val, Nat.lt_min.2 ⟨h ▸ i.isLt, j.isLt⟩⟩)⁻¹ : ℝ) : 𝕜) else 0 := rfl

/-- Reconstructed `m × n` matrix `D.U * D.sigmaMatrix * D.Vᴴ` of a `UnitarySVD`. -/
def UnitarySVD.eval (D : UnitarySVD 𝕜 m n) : Matrix (Fin m) (Fin n) 𝕜 :=
  D.U * D.sigmaMatrix * D.Vᴴ

/-- Definitional expansion of `Matrix.UnitarySVD.eval`. -/
theorem UnitarySVD.eval_def (D : UnitarySVD 𝕜 m n) :
    D.eval = D.U * D.sigmaMatrix * D.Vᴴ := rfl

/-- Entrywise expansion of `Matrix.UnitarySVD.eval`. -/
@[simp, grind =]
theorem UnitarySVD.eval_apply (D : UnitarySVD 𝕜 m n) (i : Fin m) (j : Fin n) :
    D.eval i j = ∑ k : Fin (min m n),
      D.U i (Fin.castLE (min_le_left m n) k) * (D.σ k : 𝕜) *
        star (D.V j (Fin.castLE (min_le_right m n) k)) := by
  rw [UnitarySVD.eval_def, Matrix.mul_apply]
  have hinner : ∀ b : Fin n,
      (D.U * D.sigmaMatrix) i b =
        if hb : b.val < m then
          D.U i ⟨b.val, hb⟩ * (D.σ ⟨b.val, Nat.lt_min.2 ⟨hb, b.isLt⟩⟩ : 𝕜)
        else 0 := by
    intro b
    rw [Matrix.mul_apply]
    split_ifs with hb
    · rw [Finset.sum_eq_single ⟨b.val, hb⟩]
      · simp [UnitarySVD.sigmaMatrix_apply]
      · intro a _ ha
        have hne : a.val ≠ b.val := fun h ↦ ha (Fin.ext h)
        simp [UnitarySVD.sigmaMatrix_apply, hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : a.val ≠ b.val := fun h ↦ hb (h ▸ a.isLt)
      simp [UnitarySVD.sigmaMatrix_apply, hne]
  have hterm :
      ∑ b : Fin n, (D.U * D.sigmaMatrix) i b * D.Vᴴ b j =
        ∑ b : Fin n,
          if hb : b.val < m then
            D.U i ⟨b.val, hb⟩ * (D.σ ⟨b.val, Nat.lt_min.2 ⟨hb, b.isLt⟩⟩ : 𝕜) * star (D.V j b)
          else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hinner b, Matrix.conjTranspose_apply]
    split_ifs <;> simp
  rw [hterm]
  symm
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun b : Fin n ↦ b.val < m)
    (Finset.subset_univ _)]
  · refine Finset.sum_bij'
      (fun k _ ↦ Fin.castLE (min_le_right m n) k)
      (fun b hb ↦ ⟨b.val, Nat.lt_min.2 ⟨(Finset.mem_filter.mp hb).2, b.isLt⟩⟩)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le k.isLt (min_le_left m n)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Fin.ext rfl)
      (fun _ _ ↦ Fin.ext rfl)
      (fun k _ ↦ ?_)
    have hkm : k.val < m := lt_of_lt_of_le k.isLt (min_le_left m n)
    have hkm' : (Fin.castLE (min_le_right m n) k).val < m := hkm
    rw [dite_eq_left hkm']
    exact congrArg (fun x ↦ D.U i (Fin.castLE (min_le_left m n) k) * (D.σ x : 𝕜) *
      star (D.V j (Fin.castLE (min_le_right m n) k))) (Fin.ext rfl)
  · intro b _ hb
    have hbm : ¬ b.val < m := by simpa using hb
    simp [hbm]

/-- Conjugate-transposing `D.sigmaMatrix` yields `D.conjTranspose.sigmaMatrix`. -/
@[simp, grind =]
theorem UnitarySVD.conjTranspose_sigmaMatrix (D : UnitarySVD 𝕜 m n) :
    D.conjTranspose.sigmaMatrix = D.sigmaMatrixᴴ := by
  ext j i
  simp only [UnitarySVD.sigmaMatrix_apply, UnitarySVD.conjTranspose_σ,
    Matrix.conjTranspose_apply, Function.comp_apply]
  by_cases h : j.val = i.val
  · rw [dite_eq_left h, dite_eq_left h.symm, RCLike.star_def, RCLike.conj_ofReal]
    exact congrArg (fun x ↦ ((D.σ x : ℝ) : 𝕜)) (Fin.ext h)
  · rw [dite_eq_right h, dite_eq_right (Ne.symm h), star_zero]

/-- Conjugate-transposing `D.pinvSigmaMatrix` yields `D.conjTranspose.pinvSigmaMatrix`. -/
@[simp, grind =]
theorem UnitarySVD.conjTranspose_pinvSigmaMatrix (D : UnitarySVD 𝕜 m n) :
    D.conjTranspose.pinvSigmaMatrix = D.pinvSigmaMatrixᴴ := by
  ext i j
  simp only [UnitarySVD.pinvSigmaMatrix_apply, UnitarySVD.conjTranspose_σ,
    Matrix.conjTranspose_apply, Function.comp_apply]
  by_cases h : i.val = j.val
  · rw [dite_eq_left h, dite_eq_left h.symm, RCLike.star_def, RCLike.conj_ofReal]
    exact congrArg (fun x ↦ (((D.σ x)⁻¹ : ℝ) : 𝕜)) (Fin.ext h)
  · rw [dite_eq_right h, dite_eq_right (Ne.symm h), star_zero]

/-- Conjugate-transposing `D.eval` yields `D.conjTranspose.eval`. -/
@[simp, grind =]
theorem UnitarySVD.conjTranspose_eval (D : UnitarySVD 𝕜 m n) :
    D.conjTranspose.eval = D.evalᴴ := by
  simp only [UnitarySVD.eval_def, UnitarySVD.conjTranspose_U, UnitarySVD.conjTranspose_V,
    UnitarySVD.conjTranspose_sigmaMatrix, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Predicate asserting that `D : UnitarySVD 𝕜 m n` is a full ordered unitary singular value
decomposition of `W : Matrix (Fin m) (Fin n) 𝕜`. -/
def UnitarySVD.IsUnitarySVD (D : UnitarySVD 𝕜 m n) (W : Matrix (Fin m) (Fin n) 𝕜) : Prop :=
  D.U ∈ unitaryGroup (Fin m) 𝕜 ∧ D.V ∈ unitaryGroup (Fin n) 𝕜 ∧
    (∀ i, 0 ≤ D.σ i) ∧ Antitone D.σ ∧ W = D.eval

/-- Definitional expansion of `Matrix.UnitarySVD.IsUnitarySVD`. -/
theorem UnitarySVD.isUnitarySVD_def (D : UnitarySVD 𝕜 m n) (W : Matrix (Fin m) (Fin n) 𝕜) :
    D.IsUnitarySVD W ↔
      D.U ∈ unitaryGroup (Fin m) 𝕜 ∧ D.V ∈ unitaryGroup (Fin n) 𝕜 ∧
        (∀ i, 0 ≤ D.σ i) ∧ Antitone D.σ ∧ W = D.eval := Iff.rfl

/-- Characterization of `Matrix.UnitarySVD.IsUnitarySVD`. -/
@[grind =]
theorem UnitarySVD.isUnitarySVD_iff {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜} :
    D.IsUnitarySVD W ↔
      D.U ∈ unitaryGroup (Fin m) 𝕜 ∧ D.V ∈ unitaryGroup (Fin n) 𝕜 ∧
        (∀ i, 0 ≤ D.σ i) ∧ Antitone D.σ ∧ W = D.eval := Iff.rfl

section IsUnitarySVDProps

variable {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜}

/-- The left unitary factor belongs to `unitaryGroup (Fin m) 𝕜`. -/
theorem UnitarySVD.IsUnitarySVD.mem_unitaryGroup_left (h : D.IsUnitarySVD W) :
    D.U ∈ unitaryGroup (Fin m) 𝕜 := h.1

/-- The right unitary factor belongs to `unitaryGroup (Fin n) 𝕜`. -/
theorem UnitarySVD.IsUnitarySVD.mem_unitaryGroup_right (h : D.IsUnitarySVD W) :
    D.V ∈ unitaryGroup (Fin n) 𝕜 := h.2.1

/-- Every singular value is nonnegative. -/
theorem UnitarySVD.IsUnitarySVD.nonneg (h : D.IsUnitarySVD W) (i : Fin (min m n)) :
    0 ≤ D.σ i := h.2.2.1 i

/-- Singular values are listed in nonincreasing order. -/
theorem UnitarySVD.IsUnitarySVD.antitone (h : D.IsUnitarySVD W) : Antitone D.σ := h.2.2.2.1

/-- Matrix reconstruction identity `W = D.U * D.sigmaMatrix * D.Vᴴ`. -/
theorem UnitarySVD.IsUnitarySVD.eq_eval (h : D.IsUnitarySVD W) : W = D.eval := h.2.2.2.2

/-- Left unitary identity `D.U * D.Uᴴ = 1`. -/
theorem UnitarySVD.IsUnitarySVD.mul_conjTranspose_left (h : D.IsUnitarySVD W) :
    D.U * D.Uᴴ = 1 :=
  (mem_unitaryGroup_iff).mp h.mem_unitaryGroup_left

/-- Left unitary identity `D.Uᴴ * D.U = 1`. -/
theorem UnitarySVD.IsUnitarySVD.conjTranspose_mul_left (h : D.IsUnitarySVD W) :
    D.Uᴴ * D.U = 1 :=
  (mem_unitaryGroup_iff').mp h.mem_unitaryGroup_left

/-- Right unitary identity `D.V * D.Vᴴ = 1`. -/
theorem UnitarySVD.IsUnitarySVD.mul_conjTranspose_right (h : D.IsUnitarySVD W) :
    D.V * D.Vᴴ = 1 :=
  (mem_unitaryGroup_iff).mp h.mem_unitaryGroup_right

/-- Right unitary identity `D.Vᴴ * D.V = 1`. -/
theorem UnitarySVD.IsUnitarySVD.conjTranspose_mul_right (h : D.IsUnitarySVD W) :
    D.Vᴴ * D.V = 1 :=
  (mem_unitaryGroup_iff').mp h.mem_unitaryGroup_right

/-- Conjugate-transpose duality for `UnitarySVD.IsUnitarySVD`. -/
theorem UnitarySVD.IsUnitarySVD.conjTranspose (h : D.IsUnitarySVD W) :
    D.conjTranspose.IsUnitarySVD Wᴴ := by
  refine ⟨h.mem_unitaryGroup_right, h.mem_unitaryGroup_left, fun i ↦ h.nonneg _, ?_, ?_⟩
  · intro i j hij
    exact h.antitone (show Fin.cast (min_comm n m) i ≤ Fin.cast (min_comm n m) j from hij)
  · rw [UnitarySVD.conjTranspose_eval, h.eq_eval]

end IsUnitarySVDProps

/-- Algebraic simplification of `D.sigmaMatrix * D.pinvSigmaMatrix`: diagonal projector onto
indices with nonzero singular value. -/
theorem UnitarySVD.sigmaMatrix_mul_pinvSigmaMatrix (D : UnitarySVD 𝕜 m n) :
    D.sigmaMatrix * D.pinvSigmaMatrix =
      diagonal fun i : Fin m ↦
        if hi : i.val < min m n then if D.σ ⟨i.val, hi⟩ ≠ 0 then (1 : 𝕜) else 0 else 0 := by
  ext i j
  rw [Matrix.mul_apply, diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val < min m n
    · have hin : i.val < n := lt_of_lt_of_le hi (min_le_right m n)
      rw [Finset.sum_eq_single ⟨i.val, hin⟩]
      · rw [UnitarySVD.sigmaMatrix_apply, UnitarySVD.pinvSigmaMatrix_apply,
          dite_eq_left (show i.val = i.val from rfl), dite_eq_left (show i.val = i.val from rfl),
          dite_eq_left hi, ite_eq_left rfl, ← RCLike.ofReal_mul]
        by_cases hs : D.σ ⟨i.val, hi⟩ = 0
        · simp [hs]
        · rw [mul_inv_cancel₀ hs, RCLike.ofReal_one, ite_eq_left hs]
      · intro k _ hk
        have hne : i.val ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
        simp [UnitarySVD.sigmaMatrix_apply, hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hi, ite_eq_left rfl]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : i.val ≠ k.val := fun h ↦ hi (Nat.lt_min.2 ⟨i.isLt, h ▸ k.isLt⟩)
      simp [UnitarySVD.sigmaMatrix_apply, hne]
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i.val = k.val
    · have hkj : k.val ≠ j.val := fun h ↦ hij (Fin.ext (hik.trans h))
      simp [UnitarySVD.pinvSigmaMatrix_apply, hkj]
    · simp [UnitarySVD.sigmaMatrix_apply, hik]

/-- Algebraic simplification of `D.pinvSigmaMatrix * D.sigmaMatrix`: diagonal projector onto
indices with nonzero singular value. -/
theorem UnitarySVD.pinvSigmaMatrix_mul_sigmaMatrix (D : UnitarySVD 𝕜 m n) :
    D.pinvSigmaMatrix * D.sigmaMatrix =
      diagonal fun j : Fin n ↦
        if hj : j.val < min m n then if D.σ ⟨j.val, hj⟩ ≠ 0 then (1 : 𝕜) else 0 else 0 := by
  have h := D.conjTranspose.sigmaMatrix_mul_pinvSigmaMatrix
  have hsym : D.conjTranspose.sigmaMatrix * D.conjTranspose.pinvSigmaMatrix =
      (D.pinvSigmaMatrix * D.sigmaMatrix)ᴴ := by
    rw [UnitarySVD.conjTranspose_sigmaMatrix, UnitarySVD.conjTranspose_pinvSigmaMatrix,
      ← conjTranspose_mul]
  rw [hsym] at h
  have hconj := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_conjTranspose, diagonal_conjTranspose] at hconj
  rw [hconj]
  congr 1
  funext j
  rw [Pi.star_apply]
  by_cases hj : j.val < min m n
  · have hj' : j.val < min n m := by rwa [min_comm]
    have hσ : D.conjTranspose.σ ⟨j.val, hj'⟩ = D.σ ⟨j.val, hj⟩ := by
      simp only [UnitarySVD.conjTranspose_σ, Function.comp_apply]
      exact congrArg D.σ (Fin.ext rfl)
    rw [dite_eq_left hj, dite_eq_left hj', hσ]
    split_ifs <;> simp
  · have hj' : ¬ j.val < min n m := by rwa [min_comm]
    rw [dite_eq_right hj, dite_eq_right hj', star_zero]

/-- Penrose equation `{1}` for the rectangular diagonal matrix:
`D.sigmaMatrix * D.pinvSigmaMatrix * D.sigmaMatrix = D.sigmaMatrix`. -/
theorem UnitarySVD.sigmaMatrix_mul_pinvSigmaMatrix_mul_sigmaMatrix (D : UnitarySVD 𝕜 m n) :
    D.sigmaMatrix * D.pinvSigmaMatrix * D.sigmaMatrix = D.sigmaMatrix := by
  rw [UnitarySVD.sigmaMatrix_mul_pinvSigmaMatrix]
  ext i j
  rw [diagonal_mul, UnitarySVD.sigmaMatrix_apply]
  by_cases hij : i.val = j.val
  · have hi : i.val < min m n := Nat.lt_min.2 ⟨i.isLt, hij ▸ j.isLt⟩
    rw [dite_eq_left hi, dite_eq_left hij]
    by_cases hs : D.σ ⟨i.val, hi⟩ = 0
    · simp [hs]
    · simp [hs]
  · rw [dite_eq_right hij, mul_zero]

/-- Penrose equation `{2}` for the rectangular diagonal matrix:
`D.pinvSigmaMatrix * D.sigmaMatrix * D.pinvSigmaMatrix = D.pinvSigmaMatrix`. -/
theorem UnitarySVD.pinvSigmaMatrix_mul_sigmaMatrix_mul_pinvSigmaMatrix (D : UnitarySVD 𝕜 m n) :
    D.pinvSigmaMatrix * D.sigmaMatrix * D.pinvSigmaMatrix = D.pinvSigmaMatrix := by
  rw [UnitarySVD.pinvSigmaMatrix_mul_sigmaMatrix]
  ext j i
  rw [diagonal_mul, UnitarySVD.pinvSigmaMatrix_apply]
  by_cases hji : j.val = i.val
  · have hj : j.val < min m n := Nat.lt_min.2 ⟨hji ▸ i.isLt, j.isLt⟩
    rw [dite_eq_left hj, dite_eq_left hji]
    by_cases hs : D.σ ⟨j.val, hj⟩ = 0
    · simp [hs]
    · simp [hs]
  · rw [dite_eq_right hji, mul_zero]

/-- `D.pinvSigmaMatrix` is the Moore–Penrose pseudoinverse of `D.sigmaMatrix`. -/
theorem UnitarySVD.isMoorePenroseInverse_sigmaMatrix_pinvSigmaMatrix (D : UnitarySVD 𝕜 m n) :
    IsMoorePenroseInverse D.sigmaMatrix D.pinvSigmaMatrix := by
  refine ⟨D.sigmaMatrix_mul_pinvSigmaMatrix_mul_sigmaMatrix,
    D.pinvSigmaMatrix_mul_sigmaMatrix_mul_pinvSigmaMatrix, ?_, ?_⟩
  · rw [UnitarySVD.sigmaMatrix_mul_pinvSigmaMatrix, isHermitian_diagonal_iff]
    intro i; split_ifs <;> simp
  · rw [UnitarySVD.pinvSigmaMatrix_mul_sigmaMatrix, isHermitian_diagonal_iff]
    intro j; split_ifs <;> simp

/-- `D.sigmaMatrix.pinv = D.pinvSigmaMatrix`. -/
@[simp, grind =]
theorem UnitarySVD.pinv_sigmaMatrix (D : UnitarySVD 𝕜 m n) :
    D.sigmaMatrix.pinv = D.pinvSigmaMatrix :=
  (D.isMoorePenroseInverse_sigmaMatrix_pinvSigmaMatrix.eq_pinv).symm

end Structures

/-! ### 2. Unconditional Existence, Spectral Identification, and Pseudoinverse Formula -/

section ExistenceAndSpectral

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Every `m × n` matrix over an `RCLike` scalar field admits a full ordered unitary singular
value decomposition. -/
theorem exists_unitarySVD (W : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ D : UnitarySVD 𝕜 m n, D.IsUnitarySVD W := by
  let e := EuclideanSpace.basisFun (Fin n) 𝕜
  let f := EuclideanSpace.basisFun (Fin m) 𝕜
  obtain ⟨U₀, V₀, hW⟩ := (toEuclideanLin W).exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let σ : Fin (min m n) → ℝ := fun k ↦ (toEuclideanLin W).singularValues k
  let Umat : Matrix (Fin m) (Fin m) 𝕜 := U₀.toMatrix f.toBasis f.toBasis
  let V₁ : Matrix (Fin n) (Fin n) 𝕜 := V₀.toMatrix e.toBasis e.toBasis
  let D : UnitarySVD 𝕜 m n := ⟨Umat, σ, V₁ᴴ⟩
  have hUmem : Umat ∈ unitaryGroup (Fin m) 𝕜 := U₀.toMatrix_mem_unitaryGroup f f
  have hV₁mem : V₁ ∈ unitaryGroup (Fin n) 𝕜 := V₀.toMatrix_mem_unitaryGroup e e
  have hVmem : V₁ᴴ ∈ unitaryGroup (Fin n) 𝕜 := by
    change star V₁ ∈ unitaryGroup (Fin n) 𝕜
    exact Unitary.star_mem hV₁mem
  have hsigma :
      Matrix.of (fun (i : Fin m) (j : Fin n) ↦
        if (i : ℕ) = j then ((toEuclideanLin W).singularValues j : 𝕜) else 0) =
        D.sigmaMatrix := by
    ext i j
    simp only [Matrix.of_apply, UnitarySVD.sigmaMatrix_apply, D, σ]
    split_ifs with h
    · exact congrArg (fun k ↦ ((toEuclideanLin W).singularValues k : 𝕜)) h.symm
    · rfl
  have hcU : (U₀ : EuclideanSpace 𝕜 (Fin m) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin m)) =
      U₀.toLinearEquiv.toLinearMap := by ext x; rfl
  have hcV : (V₀ : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) =
      V₀.toLinearEquiv.toLinearMap := by ext x; rfl
  rw [hsigma, hcU, hcV] at hW
  have hmat := congrArg (LinearMap.toMatrix e.toBasis f.toBasis) hW
  have hWe : W = D.eval := by
    have hVhh : D.Vᴴ = V₁ := Matrix.conjTranspose_conjTranspose V₁
    rw [UnitarySVD.eval_def, hVhh]
    simpa only [e, f, D, Umat, V₁, toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis,
      LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis,
      LinearMap.toMatrix_toLin, Matrix.mul_assoc] using hmat
  exact ⟨D, hUmem, hVmem, fun k ↦ (toEuclideanLin W).singularValues_nonneg k,
    fun _ _ h ↦ (toEuclideanLin W).singularValues_antitone h, hWe⟩

/-- Canonical choice of full ordered unitary SVD for `W : Matrix (Fin m) (Fin n) 𝕜`. -/
noncomputable def canonicalUnitarySVD (W : Matrix (Fin m) (Fin n) 𝕜) : UnitarySVD 𝕜 m n :=
  (exists_unitarySVD W).choose

/-- Definitional expansion of `Matrix.canonicalUnitarySVD`. -/
theorem canonicalUnitarySVD_def (W : Matrix (Fin m) (Fin n) 𝕜) :
    canonicalUnitarySVD W = (exists_unitarySVD W).choose := rfl

/-- `canonicalUnitarySVD W` is a full ordered unitary SVD of `W`. -/
theorem isUnitarySVD_canonicalUnitarySVD (W : Matrix (Fin m) (Fin n) 𝕜) :
    (canonicalUnitarySVD W).IsUnitarySVD W :=
  (exists_unitarySVD W).choose_spec

section SpectralProperties

variable {D : UnitarySVD 𝕜 m n} {W : Matrix (Fin m) (Fin n) 𝕜}

/-- Right singular vector action for the first `min m n` columns of `D.V`:
`W *ᵥ vₖ = σₖ • uₖ`. -/
theorem UnitarySVD.IsUnitarySVD.mulVec_col_V (h : D.IsUnitarySVD W) (k : Fin (min m n)) :
    W *ᵥ (fun j ↦ D.V j (Fin.castLE (min_le_right m n) k)) =
      (D.σ k : 𝕜) • (fun i ↦ D.U i (Fin.castLE (min_le_left m n) k)) := by
  let kV : Fin n := Fin.castLE (min_le_right m n) k
  let kU : Fin m := Fin.castLE (min_le_left m n) k
  have hVcol : D.Vᴴ *ᵥ (fun j ↦ D.V j kV) = Pi.single kV 1 := by
    ext l
    have hdot := congrFun (congrFun h.conjTranspose_mul_right l) kV
    simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hdot
  have hdiag : D.sigmaMatrix *ᵥ Pi.single kV (1 : 𝕜) = (D.σ k : 𝕜) • Pi.single kU 1 := by
    ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, UnitarySVD.sigmaMatrix_apply]
    by_cases hik : i = kU
    · subst hik
      rw [dite_eq_left (show kU.val = kV.val from rfl)]
      have hkeq : (⟨kU.val, Nat.lt_min.2 ⟨kU.isLt, (show kU.val = kV.val from rfl) ▸ kV.isLt⟩⟩ :
          Fin (min m n)) = k := Fin.ext rfl
      rw [hkeq]
      simp [kU]
    · have hne : i.val ≠ kV.val := fun heq ↦ hik (Fin.ext heq)
      rw [dite_eq_right hne]
      simp [Pi.single_eq_of_ne hik]
  rw [h.eq_eval, UnitarySVD.eval_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVcol,
    hdiag, Matrix.mulVec_smul, Matrix.mulVec_single_one]
  ext i
  simp [kU]

/-- Left singular vector conjugate-transpose action: `Wᴴ *ᵥ uₖ = σₖ • vₖ`. -/
theorem UnitarySVD.IsUnitarySVD.conjTranspose_mulVec_col_U (h : D.IsUnitarySVD W)
    (k : Fin (min m n)) :
    Wᴴ *ᵥ (fun i ↦ D.U i (Fin.castLE (min_le_left m n) k)) =
      (D.σ k : 𝕜) • (fun j ↦ D.V j (Fin.castLE (min_le_right m n) k)) := by
  have hk := h.conjTranspose.mulVec_col_V (Fin.cast (min_comm m n) k)
  have hc1 : Fin.castLE (min_le_right n m) (Fin.cast (min_comm m n) k) =
      Fin.castLE (min_le_left m n) k := Fin.ext rfl
  have hc2 : Fin.castLE (min_le_left n m) (Fin.cast (min_comm m n) k) =
      Fin.castLE (min_le_right m n) k := Fin.ext rfl
  have hc3 : Fin.cast (min_comm n m) (Fin.cast (min_comm m n) k) = k := Fin.ext rfl
  simpa only [UnitarySVD.conjTranspose_V, UnitarySVD.conjTranspose_U,
    UnitarySVD.conjTranspose_σ, Function.comp_apply, hc1, hc2, hc3] using hk

/-- Right Gram factorization `Wᴴ * W = D.V * (D.sigmaMatrixᴴ * D.sigmaMatrix) * D.Vᴴ`. -/
theorem UnitarySVD.IsUnitarySVD.conjTranspose_mul_self_eq (h : D.IsUnitarySVD W) :
    Wᴴ * W = D.V * (D.sigmaMatrixᴴ * D.sigmaMatrix) * D.Vᴴ := by
  calc Wᴴ * W
      = (D.V * D.sigmaMatrixᴴ * D.Uᴴ) * (D.U * D.sigmaMatrix * D.Vᴴ) := by
          rw [h.eq_eval, UnitarySVD.eval_def, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
    _ = D.V * (D.sigmaMatrixᴴ * (D.Uᴴ * D.U) * D.sigmaMatrix) * D.Vᴴ := by
          simp only [Matrix.mul_assoc]
    _ = D.V * (D.sigmaMatrixᴴ * D.sigmaMatrix) * D.Vᴴ := by
          rw [h.conjTranspose_mul_left, Matrix.mul_one, Matrix.mul_assoc]

/-- Left Gram factorization `W * Wᴴ = D.U * (D.sigmaMatrix * D.sigmaMatrixᴴ) * D.Uᴴ`. -/
theorem UnitarySVD.IsUnitarySVD.mul_conjTranspose_eq (h : D.IsUnitarySVD W) :
    W * Wᴴ = D.U * (D.sigmaMatrix * D.sigmaMatrixᴴ) * D.Uᴴ := by
  have hct := h.conjTranspose.conjTranspose_mul_self_eq
  simpa only [Matrix.conjTranspose_conjTranspose, UnitarySVD.conjTranspose_V,
    UnitarySVD.conjTranspose_sigmaMatrix] using hct

/-- Diagonal formula for `D.sigmaMatrixᴴ * D.sigmaMatrix`. -/
theorem UnitarySVD.sigmaMatrix_conjTranspose_mul_self (D : UnitarySVD 𝕜 m n) :
    D.sigmaMatrixᴴ * D.sigmaMatrix =
      diagonal fun j : Fin n ↦
        if hj : j.val < min m n then ((D.σ ⟨j.val, hj⟩ ^ 2 : ℝ) : 𝕜) else 0 := by
  ext a b
  rw [Matrix.mul_apply, diagonal_apply]
  by_cases hab : a = b
  · subst hab
    by_cases ha : a.val < min m n
    · have ham : a.val < m := lt_of_lt_of_le ha (min_le_left m n)
      rw [Finset.sum_eq_single ⟨a.val, ham⟩]
      · rw [Matrix.conjTranspose_apply, UnitarySVD.sigmaMatrix_apply,
          dite_eq_left (show a.val = a.val from rfl), dite_eq_left ha, ite_eq_left rfl,
          RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, sq]
      · intro k _ hk
        have hne : k.val ≠ a.val := fun h ↦ hk (Fin.ext h)
        simp [UnitarySVD.sigmaMatrix_apply, hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right ha, ite_eq_left rfl]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : k.val ≠ a.val := fun h ↦ ha (Nat.lt_min.2 ⟨h ▸ k.isLt, a.isLt⟩)
      simp [UnitarySVD.sigmaMatrix_apply, hne]
  · rw [ite_eq_right hab]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hak : k.val = a.val
    · have hkb : k.val ≠ b.val := fun h ↦ hab (Fin.ext (hak.symm.trans h))
      simp [UnitarySVD.sigmaMatrix_apply, hkb]
    · simp [Matrix.conjTranspose_apply, UnitarySVD.sigmaMatrix_apply, hak]

/-- Diagonal formula for `D.sigmaMatrix * D.sigmaMatrixᴴ`. -/
theorem UnitarySVD.sigmaMatrix_mul_conjTranspose_self (D : UnitarySVD 𝕜 m n) :
    D.sigmaMatrix * D.sigmaMatrixᴴ =
      diagonal fun i : Fin m ↦
        if hi : i.val < min m n then ((D.σ ⟨i.val, hi⟩ ^ 2 : ℝ) : 𝕜) else 0 := by
  have h := D.conjTranspose.sigmaMatrix_conjTranspose_mul_self
  rw [UnitarySVD.conjTranspose_sigmaMatrix, Matrix.conjTranspose_conjTranspose] at h
  rw [h]
  congr 1
  funext i
  by_cases hi : i.val < min m n
  · have hi' : i.val < min n m := by rwa [min_comm]
    simp [hi, hi']
  · have hi' : ¬ i.val < min n m := by rwa [min_comm]
    simp [hi, hi']

private lemma UnitarySVD.IsUnitarySVD.singularValues_eq_of_le (hnm : n ≤ m)
    (h : D.IsUnitarySVD W) (i : Fin (min m n)) :
    D.σ i = (toEuclideanLin W).singularValues i := by
  let _ : Nonempty (Fin n) := ⟨⟨i.val, lt_of_lt_of_le i.isLt (min_le_right m n)⟩⟩
  let e : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) 𝕜
  let v : Fin n → EuclideanSpace 𝕜 (Fin n) :=
    fun j ↦ WithLp.toLp 2 (fun k ↦ D.V k j)
  have hv_ortho : Orthonormal 𝕜 v := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    have hdot := congrFun (congrFun h.conjTranspose_mul_right j₁) j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      RCLike.star_def] at hdot
    simpa only [v, PiLp.inner_apply, RCLike.inner_apply'] using hdot
  have hcard : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = Fintype.card (Fin n) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  let b0 := basisOfOrthonormalOfCardEqFinrank hv_ortho hcard.symm
  have hb0 : ∀ k, b0 k = v k := fun k ↦ by simp [b0]
  let b : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    b0.toOrthonormalBasis (by rw [show (⇑b0) = v from funext hb0]; exact hv_ortho)
  have hb_apply : ∀ k, b k = v k := fun k ↦ by simp [b, hb0]
  have hmin : min m n = n := min_eq_right hnm
  let σn : Fin n → ℝ := fun k ↦ D.σ (Fin.cast hmin.symm k)
  have heig : ∀ k : Fin n,
      (LinearMap.adjoint (toEuclideanLin W) ∘ₗ toEuclideanLin W) (b k) =
        ((σn k ^ 2 : ℝ) : 𝕜) • b k := by
    intro k
    have hk_le : k.val < min m n := by rw [hmin]; exact k.isLt
    have hgram_eq : (Wᴴ * W) *ᵥ (fun l ↦ D.V l k) =
        ((σn k ^ 2 : ℝ) : 𝕜) • (fun l ↦ D.V l k) := by
      rw [h.conjTranspose_mul_self_eq, D.sigmaMatrix_conjTranspose_mul_self]
      have hVk : D.Vᴴ *ᵥ (fun l ↦ D.V l k) = Pi.single k 1 := by
        ext l
        have hdot := congrFun (congrFun h.conjTranspose_mul_right l) k
        simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
          eq_comm] using hdot
      have hσeq : D.σ ⟨k.val, hk_le⟩ = σn k := congrArg D.σ (Fin.ext rfl)
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVk, Matrix.diagonal_mulVec_single,
        mul_one, dite_eq_left hk_le, hσeq]
      ext l
      simp [Matrix.mulVec, dotProduct_single, mul_comm]
    rw [hb_apply, LinearMap.comp_apply, ← toEuclideanLin_conjTranspose_eq_adjoint]
    ext j
    have hj := congrFun hgram_eq j
    simpa only [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Pi.smul_apply, smul_eq_mul, WithLp.ofLp_smul, WithLp.ofLp_toLp] using hj
  have hanti_sq : Antitone (fun k : Fin n ↦ σn k ^ 2) := fun a b hab ↦
    pow_le_pow_left₀ (h.nonneg _) (h.antitone (show Fin.cast hmin.symm a ≤
      Fin.cast hmin.symm b from hab)) 2
  have hsq : (toEuclideanLin W).singularValues (Fin.cast hmin i) ^ 2 =
      σn (Fin.cast hmin i) ^ 2 :=
    (toEuclideanLin W).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hanti_sq heig
      (Fin.cast hmin i)
  have heq_sq : D.σ i ^ 2 = (toEuclideanLin W).singularValues i ^ 2 := by
    simpa [σn] using hsq.symm
  exact (sq_eq_sq₀ (h.nonneg i) ((toEuclideanLin W).singularValues_nonneg i)).mp heq_sq

/-- The singular values in any `UnitarySVD.IsUnitarySVD` of `W` coincide with `TauCeti`'s operator
singular values `(toEuclideanLin W).singularValues`. -/
theorem UnitarySVD.IsUnitarySVD.singularValues_eq (h : D.IsUnitarySVD W) (i : Fin (min m n)) :
    D.σ i = (toEuclideanLin W).singularValues i := by
  rcases le_total n m with hnm | hmn
  · exact h.singularValues_eq_of_le hnm i
  · have ht := h.conjTranspose.singularValues_eq_of_le hmn (Fin.cast (min_comm m n) i)
    have hadj : (toEuclideanLin Wᴴ).singularValues = (toEuclideanLin W).singularValues := by
      rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
    have hcast : Fin.cast (min_comm m n).symm (Fin.cast (min_comm m n) i) = i := Fin.ext rfl
    simpa only [UnitarySVD.conjTranspose_σ, Function.comp_apply, hcast, Fin.val_cast, hadj]
      using ht

/-- Uniqueness of the singular-value vector across all unitary SVDs of `W`. -/
theorem UnitarySVD.IsUnitarySVD.singularValues_unique {D₁ D₂ : UnitarySVD 𝕜 m n}
    (h₁ : D₁.IsUnitarySVD W) (h₂ : D₂.IsUnitarySVD W) : D₁.σ = D₂.σ := by
  funext i
  rw [h₁.singularValues_eq i, h₂.singularValues_eq i]

/-- Positivity of `D.σ i` characterizes `(i : ℕ) < W.rank`. -/
theorem UnitarySVD.IsUnitarySVD.sigma_pos_iff_lt_rank (h : D.IsUnitarySVD W)
    (i : Fin (min m n)) : 0 < D.σ i ↔ (i : ℕ) < W.rank := by
  rw [h.singularValues_eq i, LinearMap.singularValues_pos_iff_lt_finrank_range,
    ← W.rank_eq_finrank_range_toEuclideanLin]

/-- Zero singular values occur precisely at indices `W.rank ≤ i`. -/
theorem UnitarySVD.IsUnitarySVD.sigma_eq_zero_iff (h : D.IsUnitarySVD W)
    (i : Fin (min m n)) : D.σ i = 0 ↔ W.rank ≤ (i : ℕ) := by
  have hpos : 0 < D.σ i ↔ ¬ D.σ i = 0 :=
    ⟨fun hp h0 ↦ hp.ne' h0, fun hne ↦ lt_of_le_of_ne (h.nonneg i) (fun h0 ↦ hne h0.symm)⟩
  rw [← not_iff_not, not_le, ← hpos]
  exact h.sigma_pos_iff_lt_rank i

/-- The number of strictly positive singular values equals `W.rank`. -/
theorem UnitarySVD.IsUnitarySVD.card_pos_eq_rank (h : D.IsUnitarySVD W) :
    (Finset.univ.filter fun i : Fin (min m n) ↦ 0 < D.σ i).card = W.rank := by
  have hfilt : (Finset.univ.filter fun i : Fin (min m n) ↦ 0 < D.σ i) =
      Finset.univ.filter fun i : Fin (min m n) ↦ (i : ℕ) < W.rank := by
    ext i
    simp [h.sigma_pos_iff_lt_rank i]
  rw [hfilt, Fin.card_filter_val_lt]
  have hr_le : W.rank ≤ min m n :=
    le_min (by simpa only [Fintype.card_fin] using W.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using W.rank_le_card_width)
  exact min_eq_right hr_le

/-- `D.V * D.pinvSigmaMatrix * D.Uᴴ` satisfies the four Moore–Penrose equations for `W`. -/
theorem UnitarySVD.IsUnitarySVD.isMoorePenroseInverse_pinv (h : D.IsUnitarySVD W) :
    IsMoorePenroseInverse W (D.V * D.pinvSigmaMatrix * D.Uᴴ) := by
  have h2 := h.conjTranspose_mul_left
  have h4 := h.conjTranspose_mul_right
  have hmp := D.isMoorePenroseInverse_sigmaMatrix_pinvSigmaMatrix
  rw [h.eq_eval, UnitarySVD.eval_def]
  have hWG : (D.U * D.sigmaMatrix * D.Vᴴ) * (D.V * D.pinvSigmaMatrix * D.Uᴴ) =
      D.U * (D.sigmaMatrix * D.pinvSigmaMatrix) * D.Uᴴ := by
    calc (D.U * D.sigmaMatrix * D.Vᴴ) * (D.V * D.pinvSigmaMatrix * D.Uᴴ)
        = D.U * (D.sigmaMatrix * (D.Vᴴ * D.V) * D.pinvSigmaMatrix) * D.Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = D.U * (D.sigmaMatrix * D.pinvSigmaMatrix) * D.Uᴴ := by
            rw [h4, Matrix.mul_one, Matrix.mul_assoc]
  have hGW : (D.V * D.pinvSigmaMatrix * D.Uᴴ) * (D.U * D.sigmaMatrix * D.Vᴴ) =
      D.V * (D.pinvSigmaMatrix * D.sigmaMatrix) * D.Vᴴ := by
    calc (D.V * D.pinvSigmaMatrix * D.Uᴴ) * (D.U * D.sigmaMatrix * D.Vᴴ)
        = D.V * (D.pinvSigmaMatrix * (D.Uᴴ * D.U) * D.sigmaMatrix) * D.Vᴴ := by
            simp only [Matrix.mul_assoc]
      _ = D.V * (D.pinvSigmaMatrix * D.sigmaMatrix) * D.Vᴴ := by
            rw [h2, Matrix.mul_one, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (D.U * D.sigmaMatrix * D.Vᴴ) * (D.V * D.pinvSigmaMatrix * D.Uᴴ) *
          (D.U * D.sigmaMatrix * D.Vᴴ)
        = D.U * (D.sigmaMatrix * D.pinvSigmaMatrix) * (D.Uᴴ * D.U) * D.sigmaMatrix * D.Vᴴ := by
            rw [hWG]; simp only [Matrix.mul_assoc]
      _ = D.U * (D.sigmaMatrix * D.pinvSigmaMatrix * D.sigmaMatrix) * D.Vᴴ := by
            rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.U * D.sigmaMatrix * D.Vᴴ := by rw [hmp.1]
  · calc (D.V * D.pinvSigmaMatrix * D.Uᴴ) * (D.U * D.sigmaMatrix * D.Vᴴ) *
          (D.V * D.pinvSigmaMatrix * D.Uᴴ)
        = D.V * (D.pinvSigmaMatrix * D.sigmaMatrix) * (D.Vᴴ * D.V) *
            D.pinvSigmaMatrix * D.Uᴴ := by
            rw [hGW]; simp only [Matrix.mul_assoc]
      _ = D.V * (D.pinvSigmaMatrix * D.sigmaMatrix * D.pinvSigmaMatrix) * D.Uᴴ := by
            rw [h4, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.V * D.pinvSigmaMatrix * D.Uᴴ := by rw [hmp.2.1]
  · rw [hWG]
    exact isHermitian_mul_mul_conjTranspose D.U hmp.2.2.1
  · rw [hGW]
    exact isHermitian_mul_mul_conjTranspose D.V hmp.2.2.2

/-- **SVD closed form of the Moore–Penrose pseudoinverse** over `[RCLike 𝕜]`:
`W.pinv = D.V * D.pinvSigmaMatrix * D.Uᴴ`. -/
theorem UnitarySVD.IsUnitarySVD.pinv_eq (h : D.IsUnitarySVD W) :
    W.pinv = D.V * D.pinvSigmaMatrix * D.Uᴴ :=
  (h.isMoorePenroseInverse_pinv.eq_pinv).symm

/-- Factorization of `W * W.pinv` via `D.U` and the rank projection
`D.sigmaMatrix * D.pinvSigmaMatrix`. -/
theorem UnitarySVD.IsUnitarySVD.mul_pinv_eq (h : D.IsUnitarySVD W) :
    W * W.pinv = D.U * (D.sigmaMatrix * D.pinvSigmaMatrix) * D.Uᴴ := by
  calc W * W.pinv
      = (D.U * D.sigmaMatrix * D.Vᴴ) * (D.V * D.pinvSigmaMatrix * D.Uᴴ) := by
          rw [h.pinv_eq, h.eq_eval, UnitarySVD.eval_def]
    _ = D.U * (D.sigmaMatrix * (D.Vᴴ * D.V) * D.pinvSigmaMatrix) * D.Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = D.U * (D.sigmaMatrix * D.pinvSigmaMatrix) * D.Uᴴ := by
          rw [h.conjTranspose_mul_right, Matrix.mul_one, Matrix.mul_assoc]

/-- Factorization of `W.pinv * W` via `D.V` and `D.pinvSigmaMatrix * D.sigmaMatrix`. -/
theorem UnitarySVD.IsUnitarySVD.pinv_mul_eq (h : D.IsUnitarySVD W) :
    W.pinv * W = D.V * (D.pinvSigmaMatrix * D.sigmaMatrix) * D.Vᴴ := by
  have hct := congrArg Matrix.conjTranspose h.conjTranspose.mul_pinv_eq
  simpa only [Matrix.conjTranspose_mul, pinv_conjTranspose, Matrix.conjTranspose_conjTranspose,
    UnitarySVD.conjTranspose_U, UnitarySVD.conjTranspose_V, UnitarySVD.conjTranspose_sigmaMatrix,
    UnitarySVD.conjTranspose_pinvSigmaMatrix, Matrix.mul_assoc] using hct

end SpectralProperties

end ExistenceAndSpectral

/-! ### 3. Hermitian and Positive-Semidefinite Specializations -/

section HermitianAndPSD

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-- Every Hermitian matrix `W : Matrix (Fin m) (Fin m) 𝕜` admits a unitary diagonalization
`W = U * diagonal d * Uᴴ` with real eigenvalues `d : Fin m → ℝ` whose absolute values `|d i|`
are nonincreasing. -/
theorem IsHermitian.exists_unitary_mul_diagonal_mul_conjTranspose_abs_antitone
    {W : Matrix (Fin m) (Fin m) 𝕜} (hW : W.IsHermitian) :
    ∃ (U : unitaryGroup (Fin m) 𝕜) (d : Fin m → ℝ),
      Antitone (fun i ↦ |d i|) ∧
      W = (U : Matrix (Fin m) (Fin m) 𝕜) * diagonal (fun i ↦ (d i : 𝕜)) *
        (U : Matrix (Fin m) (Fin m) 𝕜)ᴴ := by
  have hspec := hW.spectral_theorem
  let ev : Fin m → ℝ := hW.eigenvalues
  let π : Equiv.Perm (Fin m) := Tuple.sort (fun i ↦ -|ev i|)
  let Umat : Matrix (Fin m) (Fin m) 𝕜 :=
    (hW.eigenvectorUnitary : Matrix (Fin m) (Fin m) 𝕜).submatrix id π
  have hUmem : Umat ∈ unitaryGroup (Fin m) 𝕜 := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j
    have hdot := congrFun (congrFun (mem_unitaryGroup_iff'.mp hW.eigenvectorUnitary.property)
        (π i)) (π j)
    rw [star_eq_conjTranspose] at hdot
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, π.injective.eq_iff] at hdot
    simpa only [Umat, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq,
      Matrix.one_apply] using hdot
  let d : Fin m → ℝ := fun i ↦ ev (π i)
  have hanti : Antitone (fun i ↦ |d i|) := by
    intro i j hij
    have hs := Tuple.monotone_sort (fun k : Fin m ↦ -|ev k|) hij
    simpa [d] using neg_le_neg_iff.mp hs
  refine ⟨⟨Umat, hUmem⟩, d, hanti, ?_⟩
  rw [hspec]
  simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
  ext i j
  simp only [Matrix.mul_apply, diagonal_apply, conjTranspose_apply, submatrix_apply, id_eq,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Umat, d]
  symm
  refine Equiv.sum_comp π (fun k ↦
    (hW.eigenvectorUnitary : Matrix (Fin m) (Fin m) 𝕜) i k * (ev k : 𝕜) *
      star ((hW.eigenvectorUnitary : Matrix (Fin m) (Fin m) 𝕜) j k))

/-- Every positive-semidefinite matrix `W : Matrix (Fin m) (Fin m) 𝕜` admits a unitary SVD
`D : UnitarySVD 𝕜 m m` with `D.V = D.U`. -/
theorem PosSemidef.exists_unitarySVD_eq_self {W : Matrix (Fin m) (Fin m) 𝕜} (hW : W.PosSemidef) :
    ∃ D : UnitarySVD 𝕜 m m, D.IsUnitarySVD W ∧ D.V = D.U := by
  obtain ⟨U, hU, hWeq⟩ := hW.isHermitian.exists_unitary_conj_diagonal_eigenvalues₀
  let d : Fin m → ℝ := fun i ↦ hW.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i)
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ hW.eigenvalues₀_nonneg _
  have hanti : Antitone d := fun _ _ hij ↦ hW.isHermitian.eigenvalues₀_antitone hij
  let D : UnitarySVD 𝕜 m m := ⟨U, fun i ↦ d (Fin.cast (min_self m) i), U⟩
  have hσ_eq : D.sigmaMatrix = diagonal (fun i ↦ (d i : 𝕜)) := by
    ext i j
    simp only [D, UnitarySVD.sigmaMatrix_apply, diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [dite_eq_left rfl, ite_eq_left rfl]
      rfl
    · have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      rw [dite_eq_right hval, ite_eq_right hij]
  refine ⟨D, ⟨hU, hU, fun i ↦ hd_nonneg _, fun _ _ hij ↦ hanti hij, ?_⟩, rfl⟩
  rw [UnitarySVD.eval_def, hσ_eq, ← star_eq_conjTranspose]
  exact hWeq

end HermitianAndPSD

/-! ### 4. Concrete Non-Square Complex and Sharpness Witnesses -/

section Witnesses

/-- Positive witness of `Matrix.UnitarySVD.IsUnitarySVD` on a rank-`1` complex `2 × 3` matrix,
verifying `W.rank = 1` and the closed-form pseudoinverse formula `IsUnitarySVD.pinv_eq`. -/
theorem exists_unitarySVD_complex_two_three_witness :
    let W : Matrix (Fin 2) (Fin 3) ℂ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 3 * Complex.I else 0
    ∃ D : UnitarySVD ℂ 2 3,
      D.IsUnitarySVD W ∧ W.rank = 1 ∧
      D.σ ⟨0, by decide⟩ = 3 ∧ D.σ ⟨1, by decide⟩ = 0 ∧
      W.pinv = D.V * D.pinvSigmaMatrix * D.Uᴴ := by
  intro W
  let U : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![Complex.I, 1]
  let σ : Fin (min 2 3) → ℝ := ![3, 0]
  let V : Matrix (Fin 3) (Fin 3) ℂ := 1
  let D : UnitarySVD ℂ 2 3 := ⟨U, σ, V⟩
  have hU : U ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hSVD : D.IsUnitarySVD W := by
    refine ⟨hU, Submonoid.one_mem _, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num [D, σ]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [Fin.le_def] at hij <;> norm_num [D, σ]
    · rw [UnitarySVD.eval_def]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [W, D, U, V, σ, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, mul_comm]
  have hrank : W.rank = 1 := by
    rw [← hSVD.card_pos_eq_rank]
    have hfilt : (Finset.univ.filter fun i : Fin (min 2 3) ↦ 0 < D.σ i) = {⟨0, by decide⟩} := by
      ext i
      fin_cases i <;> norm_num [D, σ]
    rw [hfilt, Finset.card_singleton]
  exact ⟨D, hSVD, hrank, rfl, rfl, hSVD.pinv_eq⟩

/-- Negative sharpness witness: scaling `U` by `2` destroys unitarity so `IsUnitarySVD` fails
despite matching the matrix product `W = D.eval`. -/
theorem exists_not_isUnitarySVD_two_three_witness :
    let W : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 0
    let D : UnitarySVD ℝ 2 3 := ⟨diagonal ![2, 1], ![1, 0], 1⟩
    W = D.eval ∧ ¬ D.IsUnitarySVD W := by
  intro W D
  refine ⟨?_, ?_⟩
  · rw [UnitarySVD.eval_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, D, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  · intro hSVD
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hSVD.mul_conjTranspose_left
    simp [D, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00

end Witnesses

end Matrix
