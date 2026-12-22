module

public import PaperLib.LinearAlgebra.Quaternion.RightSpectrum
public import PaperLib.LinearAlgebra.Quaternion.SVD

/-!
# Brenner Unitary Triangularization and Polymorphic Jordan Blocks

This module establishes Brenner's unitary upper-triangularization theorem (Schur's lemma over
$\mathbb{H}$) and defines polymorphic upper Jordan blocks `Matrix.ringJordanBlock` and
block-diagonal Jordan matrices `Matrix.ringJordanMatrix`.

## Main declarations

* `Matrix.exists_quatUnitary_upperTriangular`, `Matrix.exists_quatUnitary_reindex_upperTriangular`:
  Brenner's quaternionic unitary upper-triangularization theorem.
* `Matrix.ringJordanBlock`, `Matrix.ringJordanBlock_def`, `Matrix.ringJordanBlock_apply`,
  `Matrix.ringJordanBlock_apply_diag`, `Matrix.ringJordanBlock_apply_superdiag`,
  `Matrix.ringJordanBlock_apply_of_ne`, `Matrix.ringJordanBlock_isUpperTriangular`:
  polymorphic upper Jordan blocks.
* `Matrix.ringJordanMatrix`, `Matrix.ringJordanMatrix_def`, `Matrix.ringJordanMatrix_apply`,
  `Matrix.ringJordanMatrix_apply_equiv`, `Matrix.ringJordanMatrix_apply_equiv_of_ne`,
  `Matrix.map_ringJordanMatrix`: block-diagonal Jordan matrices.

## References

* Cailing Yao, Bingzhe Hou, Xiaoqi Feng, *Some invariants of $U(1,1;\mathbb{H})$ and
  diagonalization*, arXiv:2306.12052 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Quaternion Matrix

namespace Matrix

/-! ### 1. Brenner's quaternionic unitary upper-triangularization -/

section BrennerSchur

private theorem conjTranspose_mul_self_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℍ[ℝ])) : U.valᴴ * U.val = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using U.property.1

private theorem mul_conjTranspose_self_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℍ[ℝ])) : U.val * U.valᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using U.property.2

private def liftFinSuccQuat {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ] :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases (1 : ℍ[ℝ]) (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases (0 : ℍ[ℝ]) (fun j' ↦ A i' j') j) i

private theorem liftFinSuccQuat_zero_zero {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    liftFinSuccQuat A 0 0 = 1 := rfl

private theorem liftFinSuccQuat_zero_succ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]) (j : Fin k) :
    liftFinSuccQuat A 0 j.succ = 0 := rfl

private theorem liftFinSuccQuat_succ_zero {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]) (i : Fin k) :
    liftFinSuccQuat A i.succ 0 = 0 := rfl

private theorem liftFinSuccQuat_succ_succ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]) (i j : Fin k) :
    liftFinSuccQuat A i.succ j.succ = A i j := rfl

private theorem liftFinSuccQuat_one {k : ℕ} :
    liftFinSuccQuat (1 : Matrix (Fin k) (Fin k) ℍ[ℝ]) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [liftFinSuccQuat_zero_zero]
  · simp [liftFinSuccQuat_zero_succ, (Fin.succ_ne_zero j').symm]
  · simp [liftFinSuccQuat_succ_zero]
  · simp [liftFinSuccQuat_succ_succ, Matrix.one_apply]

private theorem liftFinSuccQuat_conjTranspose {k : ℕ} (A : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    (liftFinSuccQuat A)ᴴ = liftFinSuccQuat Aᴴ := by
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [liftFinSuccQuat, Matrix.conjTranspose_apply]

private theorem liftFinSuccQuat_mul {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℍ[ℝ]) :
    liftFinSuccQuat A * liftFinSuccQuat B = liftFinSuccQuat (A * B) := by
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, liftFinSuccQuat_zero_zero,
      liftFinSuccQuat_zero_succ, liftFinSuccQuat_succ_zero, liftFinSuccQuat_succ_succ]

private theorem liftFinSuccQuat_mem_unitary {k : ℕ} {U : Matrix (Fin k) (Fin k) ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix (Fin k) (Fin k) ℍ[ℝ])) :
    liftFinSuccQuat U ∈ unitary (Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  rw [liftFinSuccQuat_conjTranspose, liftFinSuccQuat_mul, liftFinSuccQuat_mul, hU.1, hU.2,
    liftFinSuccQuat_one]
  exact ⟨rfl, rfl⟩

private theorem reindex_mem_unitary_quat {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) {U : Matrix m m ℍ[ℝ]}
    (hU : U ∈ unitary (Matrix m m ℍ[ℝ])) :
    Matrix.reindex e e U ∈ unitary (Matrix n n ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  constructor
  · rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv _ _ _ e.symm, hU.1, Matrix.submatrix_one_equiv]
  · rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv _ _ _ e.symm, hU.2, Matrix.submatrix_one_equiv]

/-- Right-multiplication by a quaternion scalar commutes with left matrix multiplication. -/
theorem mulVec_mul_right_quat {m n : Type*} [Fintype n]
    (A : Matrix m n ℍ[ℝ]) (v : n → ℍ[ℝ]) (q : ℍ[ℝ]) :
    A *ᵥ (fun j ↦ v j * q) = fun i ↦ (A *ᵥ v) i * q := by
  funext i; simp only [Matrix.mulVec, dotProduct, ← mul_assoc, Finset.sum_mul]

/-- **Brenner's quaternionic unitary upper-triangularization theorem (Schur's lemma over `ℍ[ℝ]`)**:
every square quaternionic matrix `A : Matrix (Fin n) (Fin n) ℍ[ℝ]` is unitarily similar via some
`U ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])` to an upper-triangular matrix `T` whose diagonal
entries all lie in the embedded closed upper half-plane
`{(z : ℍ[ℝ]) | z : ℂ, 0 ≤ z.im}`. -/
theorem exists_quatUnitary_upperTriangular :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]),
      ∃ (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (T : Matrix (Fin n) (Fin n) ℍ[ℝ]),
        T.BlockTriangular id ∧
        (∀ i : Fin n, ∃ z : ℂ, 0 ≤ z.im ∧ T i i = (z : ℍ[ℝ])) ∧
        U.valᴴ * A * U.val = T ∧ A = U.val * T * U.valᴴ
  | 0, A => by
    refine ⟨1, 0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_, ?_⟩
    · refine Matrix.ext fun i _ ↦ Fin.elim0 i
    · refine Matrix.ext fun i _ ↦ Fin.elim0 i
  | k + 1, A => by
    obtain ⟨z₀, hz₀, hz₀_eig⟩ := exists_coeComplex_mem_rightEigenvalues A
    obtain ⟨v, hv⟩ := (mem_rightEigenvalues_iff A _).mp hz₀_eig
    have hv0 : v ≠ 0 := ((isRightEigenpair_iff A v _).mp hv).1
    have hAv : A *ᵥ v = fun i ↦ v i * (z₀ : ℍ[ℝ]) := ((isRightEigenpair_iff A v _).mp hv).2
    have hnormsq_pos : 0 < ∑ i : Fin (k + 1), Quaternion.normSq (v i) := by
      have hv_ne : ∃ i₀ : Fin (k + 1), v i₀ ≠ 0 := by
        by_contra h; push Not at h; exact hv0 (funext h)
      obtain ⟨i₀, hi₀⟩ := hv_ne
      exact Finset.sum_pos' (fun _ _ ↦ Quaternion.normSq_nonneg)
        ⟨i₀, Finset.mem_univ i₀, by
          rw [Quaternion.normSq_eq_norm_mul_self]
          exact mul_pos (norm_pos_iff.mpr hi₀) (norm_pos_iff.mpr hi₀)⟩
    let r : ℝ := Real.sqrt (∑ i : Fin (k + 1), Quaternion.normSq (v i))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hnormsq_pos
    have hr_ne : r ≠ 0 := hr_pos.ne'
    let u₀ : Fin (k + 1) → ℍ[ℝ] := fun i ↦ (r⁻¹ : ℝ) • v i
    have hu₀_norm : star u₀ ⬝ᵥ u₀ = 1 := by
      have hdot : star u₀ ⬝ᵥ u₀ = ((∑ i : Fin (k + 1), Quaternion.normSq (u₀ i) : ℝ) : ℍ[ℝ]) := by
        simp only [dotProduct, Pi.star_apply, Quaternion.star_mul_self]
        change ∑ i : Fin (k + 1), (algebraMap ℝ ℍ[ℝ]) (Quaternion.normSq (u₀ i)) =
          (algebraMap ℝ ℍ[ℝ]) (∑ i : Fin (k + 1), Quaternion.normSq (u₀ i))
        exact (map_sum (algebraMap ℝ ℍ[ℝ]) _ _).symm
      rw [hdot, show (1 : ℍ[ℝ]) = ((1 : ℝ) : ℍ[ℝ]) from rfl, Quaternion.coe_inj]
      have hterm : ∀ i : Fin (k + 1), Quaternion.normSq (u₀ i) =
          (r⁻¹) ^ 2 * Quaternion.normSq (v i) := fun i ↦ by
        simp only [u₀, ← Quaternion.coe_mul_eq_smul, map_mul, Quaternion.normSq_coe, sq]
      simp_rw [hterm, ← Finset.mul_sum]
      have hr2 : r ^ 2 = ∑ i : Fin (k + 1), Quaternion.normSq (v i) :=
        Real.sq_sqrt hnormsq_pos.le
      rw [← hr2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr_ne)]
    have hu₀_eig : A *ᵥ u₀ = fun i ↦ u₀ i * (z₀ : ℍ[ℝ]) := by
      have h1 : A *ᵥ u₀ = (r⁻¹ : ℝ) • (A *ᵥ v) := by
        change A *ᵥ (r⁻¹ • v) = _; rw [Matrix.mulVec_smul]
      rw [h1, hAv]
      funext i
      simp only [u₀, Pi.smul_apply, ← Quaternion.coe_mul_eq_smul, mul_assoc]
    let uTuple : Fin 1 → Fin (k + 1) → ℍ[ℝ] := fun _ ↦ u₀
    have huTuple : ∀ a b : Fin 1, star (uTuple a) ⬝ᵥ uTuple b = if a = b then 1 else 0 := by
      intro a b; fin_cases a; fin_cases b; simpa [uTuple] using hu₀_norm
    obtain ⟨U₀, hU₀⟩ := exists_quatUnitary_ext_orthonormal (Nat.succ_le_succ (Nat.zero_le k))
      uTuple huTuple
    have hU₀0 : U₀.val *ᵥ Pi.single (0 : Fin (k + 1)) (1 : ℍ[ℝ]) = u₀ := by
      simpa [uTuple] using hU₀ 0
    let A₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ] := U₀.valᴴ * A * U₀.val
    have hA₁_col0 : ∀ i : Fin (k + 1), A₁ i 0 = if i = 0 then (z₀ : ℍ[ℝ]) else 0 := by
      let e0 : Fin (k + 1) → ℍ[ℝ] := Pi.single (0 : Fin (k + 1)) (1 : ℍ[ℝ])
      have hA₁0 : A₁ *ᵥ e0 = fun i ↦ e0 i * (z₀ : ℍ[ℝ]) := by
        calc
          A₁ *ᵥ e0 = U₀.valᴴ *ᵥ (A *ᵥ (U₀.val *ᵥ e0)) := by
            simp only [A₁, Matrix.mul_assoc, Matrix.mulVec_mulVec]
          _ = U₀.valᴴ *ᵥ (fun i ↦ u₀ i * (z₀ : ℍ[ℝ])) := by rw [hU₀0, hu₀_eig]
          _ = fun i ↦ (U₀.valᴴ *ᵥ u₀) i * (z₀ : ℍ[ℝ]) := mulVec_mul_right_quat U₀.valᴴ u₀ _
          _ = fun i ↦ ((U₀.valᴴ *ᵥ (U₀.val *ᵥ e0)) i) * (z₀ : ℍ[ℝ]) := by rw [hU₀0]
          _ = fun i ↦ e0 i * (z₀ : ℍ[ℝ]) := by
            have h1 : U₀.valᴴ *ᵥ (U₀.val *ᵥ e0) = e0 := by
              rw [Matrix.mulVec_mulVec, conjTranspose_mul_self_unitary U₀, Matrix.one_mulVec]
            rw [h1]
      intro i
      have hi := congr_fun hA₁0 i
      have hcol : (A₁ *ᵥ e0) i = A₁ i 0 := by
        simp only [Matrix.mulVec, dotProduct, e0]
        rw [Finset.sum_eq_single (0 : Fin (k + 1))]
        · simp
        · intro x _ hx; simp [hx]
        · simp
      rw [hcol] at hi
      by_cases hi0 : i = 0
      · subst hi0; simpa [e0] using hi
      · simpa [e0, hi0] using hi
    let B : Matrix (Fin k) (Fin k) ℍ[ℝ] := A₁.submatrix Fin.succ Fin.succ
    obtain ⟨U', T', hT'_tri, hT'_diag, hU'B, _⟩ := exists_quatUnitary_upperTriangular B
    let L : unitary (Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ]) :=
      ⟨liftFinSuccQuat U'.val, liftFinSuccQuat_mem_unitary U'.property⟩
    let T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ[ℝ] := L.valᴴ * A₁ * L.val
    have hT_col0 : ∀ i : Fin (k + 1), T i 0 = if i = 0 then (z₀ : ℍ[ℝ]) else 0 := fun i ↦ by
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;>
        simp [T, L, Matrix.mul_apply, Fin.sum_univ_succ, liftFinSuccQuat_conjTranspose,
          liftFinSuccQuat_zero_zero, liftFinSuccQuat_zero_succ, liftFinSuccQuat_succ_zero,
          hA₁_col0]
    have hT_succ : ∀ i' j' : Fin k, T i'.succ j'.succ = T' i' j' := fun i' j' ↦ by
      have hij := congr_fun₂ hU'B i' j'
      simpa [T, L, B, Matrix.mul_apply, Fin.sum_univ_succ, liftFinSuccQuat_conjTranspose,
        liftFinSuccQuat_zero_zero, liftFinSuccQuat_zero_succ, liftFinSuccQuat_succ_zero,
        liftFinSuccQuat_succ_succ] using hij
    have hT_tri : T.BlockTriangular id := by
      intro i j hij
      refine Fin.cases ?_ (fun i' ↦ ?_) i hij
      · intro hij0; exact (Nat.not_lt_zero _ hij0).elim
      · intro hij_succ
        refine Fin.cases ?_ (fun j' ↦ ?_) j hij_succ
        · intro _; simpa using hT_col0 i'.succ
        · intro hij'; rw [hT_succ i' j']
          exact hT'_tri (Nat.succ_lt_succ_iff.mp hij')
    have hT_diag : ∀ i : Fin (k + 1), ∃ z : ℂ, 0 ≤ z.im ∧ T i i = (z : ℍ[ℝ]) := by
      intro i
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · exact ⟨z₀, hz₀, by simpa using hT_col0 0⟩
      · rw [hT_succ i' i']; exact hT'_diag i'
    have hUconj : (U₀ * L).valᴴ * A * (U₀ * L).val = T := by
      simp only [T, A₁, Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hAeq : A = (U₀ * L).val * T * (U₀ * L).valᴴ := by
      calc
        A = ((U₀ * L).val * (U₀ * L).valᴴ) * A * ((U₀ * L).val * (U₀ * L).valᴴ) := by
          rw [mul_conjTranspose_self_unitary (U₀ * L), Matrix.one_mul, Matrix.mul_one]
        _ = (U₀ * L).val * ((U₀ * L).valᴴ * A * (U₀ * L).val) * (U₀ * L).valᴴ := by
          simp only [Matrix.mul_assoc]
        _ = (U₀ * L).val * T * (U₀ * L).valᴴ := by rw [hUconj]
    exact ⟨U₀ * L, T, hT_tri, hT_diag, hUconj, hAeq⟩

/-- Reindexed Brenner unitary upper-triangularization for an arbitrary finite index type `n`. -/
theorem exists_quatUnitary_reindex_upperTriangular {n : Type*} [Fintype n] [DecidableEq n]
    (e : Fin (Fintype.card n) ≃ n) (A : Matrix n n ℍ[ℝ]) :
    ∃ (U : unitary (Matrix n n ℍ[ℝ]))
      (T : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℍ[ℝ]),
      T.BlockTriangular id ∧
      (∀ i : Fin (Fintype.card n), ∃ z : ℂ, 0 ≤ z.im ∧ T i i = (z : ℍ[ℝ])) ∧
      U.valᴴ * A * U.val = Matrix.reindex e e T ∧
      A = U.val * Matrix.reindex e e T * U.valᴴ := by
  let Afin : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℍ[ℝ] :=
    Matrix.reindex e.symm e.symm A
  obtain ⟨Ufin, T, htri, hdiag, hconj, _⟩ := exists_quatUnitary_upperTriangular Afin
  let U : unitary (Matrix n n ℍ[ℝ]) :=
    ⟨Matrix.reindex e e Ufin.val, reindex_mem_unitary_quat e Ufin.property⟩
  have hre : U.valᴴ * A * U.val = Matrix.reindex e e T := by
    rw [← hconj]
    change (Matrix.reindex e e Ufin.val)ᴴ * A * Matrix.reindex e e Ufin.val =
      Matrix.reindex e e (Ufin.valᴴ * Afin * Ufin.val)
    rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.reindex_apply]
    have hA' : A = Afin.submatrix e.symm e.symm := Matrix.ext fun i j ↦ by simp [Afin]
    conv_lhs => rw [hA']
    change (Ufin.valᴴ.submatrix e.symm e.symm * Afin.submatrix e.symm e.symm) *
        Ufin.val.submatrix e.symm e.symm =
      (Ufin.valᴴ * Afin * Ufin.val).submatrix e.symm e.symm
    rw [Matrix.submatrix_mul_equiv _ _ _ e.symm, Matrix.submatrix_mul_equiv _ _ _ e.symm]
  refine ⟨U, T, htri, hdiag, hre, ?_⟩
  calc
    A = (U.val * U.valᴴ) * A * (U.val * U.valᴴ) := by
      rw [mul_conjTranspose_self_unitary U, Matrix.one_mul, Matrix.mul_one]
    _ = U.val * (U.valᴴ * A * U.val) * U.valᴴ := by simp only [Matrix.mul_assoc]
    _ = U.val * Matrix.reindex e e T * U.valᴴ := by rw [hre]

end BrennerSchur

/-! ### 2. Polymorphic Jordan blocks, Jordan matrices, and Wiegmann's Jordan normal form -/

section JordanMatrixDefs

variable {R : Type*} [Zero R] [One R]

/-- The `k × k` upper Jordan block over any type `R` with `0` and `1`: `μ` on the diagonal, `1` on
the first superdiagonal `i.1 + 1 = j.1`, and `0` elsewhere. -/
@[expose] def ringJordanBlock (μ : R) (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j ↦ if i = j then μ else if i.val + 1 = j.val then 1 else 0

/-- Definitional unfolding of `Matrix.ringJordanBlock`. -/
theorem ringJordanBlock_def (μ : R) (k : ℕ) :
    ringJordanBlock μ k =
      Matrix.of fun i j ↦ if i = j then μ else if i.val + 1 = j.val then 1 else 0 := rfl

/-- Entrywise evaluation of `Matrix.ringJordanBlock`. -/
@[simp, grind =]
theorem ringJordanBlock_apply (μ : R) (k : ℕ) (i j : Fin k) :
    ringJordanBlock μ k i j = if i = j then μ else if i.val + 1 = j.val then 1 else 0 := rfl

/-- Diagonal entries of `Matrix.ringJordanBlock` equal `μ`. -/
theorem ringJordanBlock_apply_diag (μ : R) (k : ℕ) (i : Fin k) :
    ringJordanBlock μ k i i = μ := by simp

/-- Superdiagonal entries of `Matrix.ringJordanBlock` equal `1`. -/
theorem ringJordanBlock_apply_superdiag (μ : R) (k : ℕ) {i j : Fin k} (h : i.val + 1 = j.val) :
    ringJordanBlock μ k i j = 1 := by
  simp [show i ≠ j from fun heq ↦ by subst heq; omega, h]

/-- Entries of `Matrix.ringJordanBlock` off the diagonal and superdiagonal equal `0`. -/
theorem ringJordanBlock_apply_of_ne (μ : R) (k : ℕ) {i j : Fin k}
    (h1 : i ≠ j) (h2 : i.val + 1 ≠ j.val) : ringJordanBlock μ k i j = 0 := by simp [h1, h2]

/-- Every `Matrix.ringJordanBlock` is upper triangular (`j < i` entries vanish). -/
theorem ringJordanBlock_isUpperTriangular (μ : R) (k : ℕ) :
    (ringJordanBlock μ k).BlockTriangular id := by
  intro i j hij
  have hlt : (j : ℕ) < (i : ℕ) := hij
  have hne : i ≠ j := fun h ↦ by subst h; omega
  have hsup : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
  simp [hne, hsup]

/-- Block-diagonal Jordan matrix with `r` blocks of sizes `s b` and eigenvalues `μ b`, reindexed
onto `Fin m` via `e : (Σ b : Fin r, Fin (s b)) ≃ Fin m`. -/
@[expose] def ringJordanMatrix {r m : ℕ} (μ : Fin r → R) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ if h : (e.symm i).1 = (e.symm j).1 then
    ringJordanBlock (μ (e.symm i).1) (s (e.symm i).1) (e.symm i).2
      (Fin.cast (congrArg s h.symm) (e.symm j).2) else 0

/-- Definitional unfolding of `Matrix.ringJordanMatrix`. -/
theorem ringJordanMatrix_def {r m : ℕ} (μ : Fin r → R) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) :
    ringJordanMatrix μ s e =
      Matrix.of fun i j ↦ if h : (e.symm i).1 = (e.symm j).1 then
        ringJordanBlock (μ (e.symm i).1) (s (e.symm i).1) (e.symm i).2
          (Fin.cast (congrArg s h.symm) (e.symm j).2) else 0 := rfl

/-- Entrywise evaluation of `Matrix.ringJordanMatrix`. -/
@[simp, grind =]
theorem ringJordanMatrix_apply {r m : ℕ} (μ : Fin r → R) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) (i j : Fin m) :
    ringJordanMatrix μ s e i j = if h : (e.symm i).1 = (e.symm j).1 then
      ringJordanBlock (μ (e.symm i).1) (s (e.symm i).1) (e.symm i).2
        (Fin.cast (congrArg s h.symm) (e.symm j).2) else 0 := rfl

/-- Evaluating `Matrix.ringJordanMatrix` inside block `b` recovers `ringJordanBlock (μ b) (s b)`. -/
theorem ringJordanMatrix_apply_equiv {r m : ℕ} (μ : Fin r → R) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) (b : Fin r) (p q : Fin (s b)) :
    ringJordanMatrix μ s e (e ⟨b, p⟩) (e ⟨b, q⟩) = ringJordanBlock (μ b) (s b) p q := by
  have hval (x : Fin (s b)) : (e.symm (e ⟨b, x⟩)).2.val = x.val :=
    congrArg (fun y : Σ b : Fin r, Fin (s b) ↦ y.2.val) (e.symm_apply_apply _)
  rw [ringJordanMatrix_apply]; split_ifs with h
  · simp only [ringJordanBlock_apply, Fin.ext_iff, Fin.val_cast, hval, e.symm_apply_apply]
  · simp [e.symm_apply_apply] at h

/-- Off-block entries of `Matrix.ringJordanMatrix` vanish. -/
theorem ringJordanMatrix_apply_equiv_of_ne {r m : ℕ} (μ : Fin r → R) (s : Fin r → ℕ)
    (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) {b₁ b₂ : Fin r} (h : b₁ ≠ b₂)
    (p : Fin (s b₁)) (q : Fin (s b₂)) :
    ringJordanMatrix μ s e (e ⟨b₁, p⟩) (e ⟨b₂, q⟩) = 0 := by
  simp [h]

/-- Mapping `Matrix.ringJordanMatrix` under any `(0, 1)`-preserving function distributes entrywise
to the parameters. -/
theorem map_ringJordanMatrix {S : Type*} [Zero S] [One S]
    {r m : ℕ} (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (μ : Fin r → R) (s : Fin r → ℕ) (e : (Σ b : Fin r, Fin (s b)) ≃ Fin m) :
    (ringJordanMatrix μ s e).map f = ringJordanMatrix (f ∘ μ) s e := by
  ext i j
  rw [Matrix.map_apply, ringJordanMatrix_apply, ringJordanMatrix_apply]
  split_ifs with h
  · simp only [ringJordanBlock_apply]; split_ifs <;> simp [hf0, hf1]
  · exact hf0

end JordanMatrixDefs

end Matrix
