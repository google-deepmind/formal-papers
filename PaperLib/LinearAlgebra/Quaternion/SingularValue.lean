module

public import PaperLib.LinearAlgebra.Quaternion.SVD

/-!
# Quaternionic Gram Diagonalization and SVD Witnesses

This module builds on `PaperLib.LinearAlgebra.Quaternion.SVD` (re-exporting its quaternionic
Hermitian spectral theorem, real eigenpair existence, orthonormal frame extension, and quaternionic
singular value decomposition) and establishes nonnegative unitary diagonalization of quaternionic
Gram matrices $A^* A$ over arbitrary finite index sets, together with explicit `Fin 2` and
`Fin 2 × Fin 3` non-vacuity and sharpness witnesses.

## Main declarations

* `Matrix.diag_nonneg_of_conjTranspose_mul_self_quat`,
  `Matrix.exists_quatUnitary_conjTranspose_mul_self_eq_diagonal`: every diagonalization of a
  quaternionic Gram matrix $A^* A$ has nonnegative real diagonal entries, and every rectangular
  quaternionic matrix $A$ admits a nonnegative real unitary diagonalization of $A^* A$.
* `Matrix.exists_isHermitian_nondiag_quat_fin_two`, `Matrix.exists_not_isHermitian_quat_fin_two`,
  `Matrix.exists_nonzero_quatSVD_rect`: explicit non-vacuity and sharpness witnesses on `Fin 2`
  and `Fin 2 × Fin 3`.

## References

* F. Zhang, *Quaternions and matrices of quaternions*, Linear Algebra Appl. 251 (1997), 21–57.
* L. Rodman, *Topics in Quaternion Linear Algebra*, Princeton University Press, 2014.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013.
-/

public section

open scoped Quaternion Matrix

namespace Matrix

/-! ### Nonnegative unitary diagonalization of quaternionic Gram matrices -/

section GramDiagonalization

/-- Every unitary diagonalization $U^* (A^* A) U = \mathrm{diag}(d)$ of a quaternionic Gram matrix
$A^* A$ has nonnegative real diagonal entries $d_i \ge 0$. -/
theorem diag_nonneg_of_conjTranspose_mul_self_quat {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℍ[ℝ]) (U : unitary (Matrix n n ℍ[ℝ])) (d : n → ℝ)
    (hU : U.valᴴ * (Aᴴ * A) * U.val = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ]))) :
    ∀ i, 0 ≤ d i := by
  intro i
  let B : Matrix m n ℍ[ℝ] := A * U.val
  have hB : Bᴴ * B = Matrix.diagonal (fun j ↦ (d j : ℍ[ℝ])) := by
    calc
      Bᴴ * B = U.valᴴ * Aᴴ * (A * U.val) := by rw [Matrix.conjTranspose_mul]
      _ = U.valᴴ * (Aᴴ * A) * U.val := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j ↦ (d j : ℍ[ℝ])) := hU
  have hii : ((∑ k : m, Quaternion.normSq (B k i) : ℝ) : ℍ[ℝ]) = (d i : ℍ[ℝ]) := by
    have h := congr_fun₂ hB i i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq,
      Quaternion.star_mul_self] at h
    change (algebraMap ℝ ℍ[ℝ]) (∑ k : m, Quaternion.normSq (B k i)) = (d i : ℍ[ℝ])
    rw [map_sum]
    exact h
  rw [Quaternion.coe_inj] at hii
  rw [← hii]
  exact Finset.sum_nonneg fun _ _ ↦ Quaternion.normSq_nonneg

/-- **Nonnegative unitary diagonalization of a quaternionic Gram matrix**: for every rectangular
quaternionic matrix $A \in M_{m \times n}(\mathbb{H})$, there exist $V \in \mathrm{U}_n(\mathbb{H})$
and $d : n \to \mathbb{R}$ with $d_i \ge 0$ such that $V^* (A^* A) V = \mathrm{diag}(d)$. -/
theorem exists_quatUnitary_conjTranspose_mul_self_eq_diagonal {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℍ[ℝ]) :
    ∃ (V : unitary (Matrix n n ℍ[ℝ])) (d : n → ℝ),
      (∀ i, 0 ≤ d i) ∧ V.valᴴ * (Aᴴ * A) * V.val = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) := by
  obtain ⟨V, d, hV⟩ := (Matrix.isHermitian_conjTranspose_mul_self A)
    |>.exists_quatUnitary_conjTranspose_mul_mul_eq_diagonal
  exact ⟨V, d, diag_nonneg_of_conjTranspose_mul_self_quat A V d hV, hV⟩

end GramDiagonalization

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: there exists a non-diagonal $2 \times 2$ quaternionic
Hermitian matrix admitting a quaternionic unitary diagonalization. -/
theorem exists_isHermitian_nondiag_quat_fin_two :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
      (U : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])) (d : Fin 2 → ℝ),
      H.IsHermitian ∧ H 0 1 ≠ 0 ∧
      H = U.val * Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) * U.valᴴ := by
  let jQ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let H : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of fun a b ↦
    if a = b then (1 : ℍ[ℝ]) else if a = 0 then jQ else -jQ
  have hH : H.IsHermitian := by
    refine Matrix.ext fun a b ↦ ?_
    fin_cases a <;> fin_cases b <;> ext <;> simp [H, jQ, Matrix.conjTranspose_apply]
  obtain ⟨U, d, hfac⟩ := hH.exists_quatUnitary_mul_diagonal_mul_conjTranspose
  refine ⟨H, U, d, hH, ?_, hfac⟩
  intro h0
  have him := congrArg QuaternionAlgebra.imJ h0
  simp [H, jQ] at him

/-- Sharpness witness on `Fin 2`: there exists a non-Hermitian $2 \times 2$ quaternionic matrix
that is not unitarily similar to any real diagonal matrix. -/
theorem exists_not_isHermitian_quat_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      ¬ A.IsHermitian ∧
      ∀ (U : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])) (d : Fin 2 → ℝ),
        A ≠ U.val * Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) * U.valᴴ := by
  let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of fun a b ↦
    if a = 0 ∧ b = 1 then (1 : ℍ[ℝ]) else 0
  have hnotH : ¬ A.IsHermitian := by
    intro hH
    have h01 := congr_fun₂ hH.eq 0 1
    simp [A, Matrix.conjTranspose_apply] at h01
  refine ⟨A, hnotH, fun U d hEq ↦ hnotH ?_⟩
  rw [hEq]
  have hD : (Matrix.diagonal (fun i : Fin 2 ↦ (d i : ℍ[ℝ]))).IsHermitian := by
    refine Matrix.ext fun a b ↦ ?_
    by_cases hab : a = b
    · subst hab
      simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, hab, Ne.symm hab]
  exact isHermitian_mul_mul_conjTranspose U.val hD

/-- Non-vacuity witness on `Fin 2 × Fin 3`: there exists a nonzero rectangular $2 \times 3$
quaternionic matrix admitting a quaternionic singular value decomposition. -/
theorem exists_nonzero_quatSVD_rect :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℍ[ℝ])
      (U : unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]))
      (V : unitary (Matrix (Fin 3) (Fin 3) ℍ[ℝ]))
      (S : Matrix (Fin 2) (Fin 3) ℝ),
      A ≠ 0 ∧
      (∀ i j, i.val ≠ j.val → S i j = 0) ∧
      (∀ i j, 0 ≤ S i j) ∧
      A = U.val * S.map (↑) * V.valᴴ := by
  let kQ : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
  let A : Matrix (Fin 2) (Fin 3) ℍ[ℝ] := Matrix.of fun i j ↦
    if i = 0 ∧ j = 2 then kQ else 0
  obtain ⟨U, V, S, hdiag, hnonneg, hfac⟩ := exists_quatSVD A
  refine ⟨A, U, V, S, ?_, hdiag, hnonneg, hfac⟩
  intro h0
  have him := congrArg QuaternionAlgebra.imK (congr_fun₂ h0 0 2)
  simp [A, kQ] at him

end Witnesses

end Matrix

end
