module

public import PaperLib.Algebra.DualNumber.Order
public import PaperLib.LinearAlgebra.Quaternion.DualComplexAdjoint
public import PaperLib.LinearAlgebra.Quaternion.EckartYoung
public import PaperLib.LinearAlgebra.Quaternion.Pseudoinverse

import TauCeti.Analysis.Quaternion.UnitaryMatrix

/-!
# Dual Quaternionic Hermitian Spectral Theorem and Singular Value Decomposition

This module develops the spectral theory of Hermitian dual-quaternion matrices and the singular
value decomposition (DQSVD) and Moore–Penrose generalized invertibility criterion for rectangular
dual-quaternion matrices over `ℍ[ℝ[ε]]`, following Qi and Luo, *Eigenvalues and singular values of
dual quaternion matrices*, Pacific J. Optim. 19 (2023), 257–272.

## Main declarations

* `Matrix.isHermitian_quatDual_iff`, `Matrix.quatDualFst_diagonal`,
  `Matrix.quatDualSnd_diagonal`, `Matrix.isHermitian_diagonal_quatDual`,
  `Matrix.quatDualFst_rectDiagonal`, `Matrix.quatDualSnd_rectDiagonal`,
  `Matrix.rectDiagonal_quatDual_conjTranspose`,
  `Matrix.conjTranspose_rectDiagonal_quatDual_mul_self`,
  `Matrix.exists_quatDualUnitary_ext_orthonormal`.
* `Matrix.eq_of_unitary_diagonal_quaternion`,
  `Matrix.IsHermitian.exists_unitary_mul_diagonal_mul_conjTranspose_quatDual`,
  `Matrix.IsHermitian.exists_unitary_conjTranspose_mul_mul_eq_diagonal_quatDual`,
  `Matrix.eq_of_unitary_diagonal_quatDual`, `Matrix.IsHermitian.dualQuatEigenvalues`.
* `Matrix.exists_ordered_svd_quatDual`, `Matrix.eq_of_ordered_svd_quatDual`,
  `Matrix.dualQuatSingularValue`, `Matrix.fst_dualQuatSingularValue_eq_quatSingularValue`,
  `Matrix.exists_isMoorePenroseInverse_quatDual_iff`.
* `Matrix.exists_nondiag_hermitian_quatDual_fin_two`,
  `Matrix.exists_infinitesimal_singularValue_not_moorePenrose_fin_two`.

## References

* Chen Ling, Liqun Qi, Hong Yan, *Minimax principle for eigenvalues of dual quaternion Hermitian
  matrices and generalized inverses of dual quaternion matrices*, arXiv:2203.03161 (2022) (CC BY
  4.0). -/

public section
open DualNumber TrivSqZeroExt
open scoped Quaternion Matrix DualNumber.Order
namespace Matrix

private lemma unitary_conj_mul {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] [StarRing R]
    {U : Matrix n n R} (hU : U ∈ unitary (Matrix n n R)) : Uᴴ * U = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU

private lemma unitary_mul_conj {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] [StarRing R]
    {U : Matrix n n R} (hU : U ∈ unitary (Matrix n n R)) : U * Uᴴ = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU

private lemma conjTranspose_mem_unitary' {n R : Type*} [Fintype n] [DecidableEq n]
    [Ring R] [StarRing R] {U : Matrix n n R} (hU : U ∈ unitary (Matrix n n R)) :
    Uᴴ ∈ unitary (Matrix n n R) := by
  simpa [star_eq_conjTranspose] using Unitary.star_mem hU

private lemma coe_quat_comm {S : Type*} [CommRing S] (c : S) (q : ℍ[S]) :
    (c : ℍ[S]) * q = q * (c : ℍ[S]) := Algebra.commutes c q

private lemma fst_dualNumberEquiv_coe {R : Type*} [CommRing R] (z : R[ε]) :
    (Quaternion.dualNumberEquiv (z : ℍ[R[ε]])).fst = (z.fst : ℍ[R]) := by ext <;> simp

private lemma snd_dualNumberEquiv_coe {R : Type*} [CommRing R] (z : R[ε]) :
    (Quaternion.dualNumberEquiv (z : ℍ[R[ε]])).snd = (z.snd : ℍ[R]) := by ext <;> simp

private lemma quatDual_apply_eq_iff {R m₁ n₁ m₂ n₂ : Type*} [CommRing R]
    {A : Matrix m₁ n₁ ℍ[R[ε]]} {B : Matrix m₂ n₂ ℍ[R[ε]]}
    {i₁ : m₁} {j₁ : n₁} {i₂ : m₂} {j₂ : n₂} :
    A i₁ j₁ = B i₂ j₂ ↔ quatDualFst A i₁ j₁ = quatDualFst B i₂ j₂ ∧
      quatDualSnd A i₁ j₁ = quatDualSnd B i₂ j₂ := by
  refine ⟨fun h ↦ ⟨by rw [quatDualFst_apply, quatDualFst_apply, h],
    by rw [quatDualSnd_apply, quatDualSnd_apply, h]⟩, fun ⟨hf, hs⟩ ↦ ?_⟩
  apply Quaternion.dualNumberEquiv.injective
  rw [quatDualFst_apply, quatDualFst_apply] at hf; rw [quatDualSnd_apply, quatDualSnd_apply] at hs
  exact TrivSqZeroExt.ext hf hs

private lemma reindex_mul_reindex' {α₁ α₂ α₃ β₁ β₂ β₃ R : Type*} [Fintype α₂] [Fintype β₂]
    [NonUnitalNonAssocSemiring R] (e₁ : α₁ ≃ β₁) (e₂ : α₂ ≃ β₂) (e₃ : α₃ ≃ β₃)
    (A : Matrix α₁ α₂ R) (B : Matrix α₂ α₃ R) :
    reindex e₁ e₂ A * reindex e₂ e₃ B = reindex e₁ e₃ (A * B) := by simp [reindex_apply]

/-! ### 1. Dual-number diagonal/rectangular-diagonal bridges and orthonormal extension -/
section DualDiagonalAndOrthonormalExt
section CommRingBridges
variable {R : Type*} [CommRing R]
/-- A square dual-quaternion matrix is Hermitian iff both its primal and dual parts are. -/
theorem isHermitian_quatDual_iff {n : Type*} {A : Matrix n n ℍ[R[ε]]} :
    A.IsHermitian ↔ (quatDualFst A).IsHermitian ∧ (quatDualSnd A).IsHermitian :=
  ⟨fun h ↦ ⟨by rw [IsHermitian, ← quatDualFst_conjTranspose, h.eq],
    by rw [IsHermitian, ← quatDualSnd_conjTranspose, h.eq]⟩,
   fun ⟨hf, hs⟩ ↦ ext_quatDual (by simpa using hf.eq) (by simpa using hs.eq)⟩

/-- Primal quaternionic component of a `R[ε]`-scalar diagonal matrix. -/
@[simp] theorem quatDualFst_diagonal {n : Type*} [DecidableEq n] (d : n → R[ε]) :
    quatDualFst (diagonal fun i ↦ (d i : ℍ[R[ε]])) = diagonal fun i ↦ ((d i).fst : ℍ[R]) :=
  Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [h, fst_dualNumberEquiv_coe]

/-- Dual quaternionic component of a `R[ε]`-scalar diagonal matrix. -/
@[simp] theorem quatDualSnd_diagonal {n : Type*} [DecidableEq n] (d : n → R[ε]) :
    quatDualSnd (diagonal fun i ↦ (d i : ℍ[R[ε]])) = diagonal fun i ↦ ((d i).snd : ℍ[R]) :=
  Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [h, snd_dualNumberEquiv_coe]

/-- Assembling primal and dual scalar diagonal matrices yields a `R[ε]`-scalar diagonal matrix. -/
theorem quatDualMk_diagonal {n : Type*} [DecidableEq n] (a b : n → R) :
    quatDualMk (diagonal fun i ↦ (a i : ℍ[R])) (diagonal fun i ↦ (b i : ℍ[R])) =
      diagonal fun i ↦ ((inl (a i) + inr (b i) : R[ε]) : ℍ[R[ε]]) :=
  ext_quatDual (by rw [quatDualFst_quatDualMk, quatDualFst_diagonal]; congr 1; funext x; simp)
    (by rw [quatDualSnd_quatDualMk, quatDualSnd_diagonal]; congr 1; funext x; simp)

/-- Every `R[ε]`-scalar diagonal matrix in `Matrix n n ℍ[R[ε]]` is Hermitian. -/
theorem isHermitian_diagonal_quatDual {n : Type*} [DecidableEq n] (d : n → R[ε]) :
    (diagonal fun i ↦ (d i : ℍ[R[ε]])).IsHermitian := by
  rw [IsHermitian, diagonal_conjTranspose (fun i ↦ (d i : ℍ[R[ε]]))]
  exact congrArg diagonal (funext fun i ↦ Quaternion.star_coe (d i))

/-- Product of two `R[ε]`-scalar diagonal matrices in `Matrix n n ℍ[R[ε]]`. -/
theorem diagonal_quatDual_mul_diagonal_quatDual {n : Type*} [Fintype n] [DecidableEq n]
    (d₁ d₂ : n → R[ε]) :
    (diagonal fun i ↦ (d₁ i : ℍ[R[ε]])) * (diagonal fun i ↦ (d₂ i : ℍ[R[ε]])) =
      diagonal fun i ↦ ((d₁ i * d₂ i : R[ε]) : ℍ[R[ε]]) := by
  rw [diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i ↦ (Quaternion.coe_mul (d₁ i) (d₂ i)).symm)

/-- Primal quaternionic component of a `R[ε]`-scalar rectangular diagonal matrix. -/
@[simp] theorem quatDualFst_rectDiagonal {m n r : ℕ} (σ : Fin r → R[ε]) :
    quatDualFst (rectDiagonal m n fun i ↦ (σ i : ℍ[R[ε]])) =
      rectDiagonal m n fun i ↦ ((σ i).fst : ℍ[R]) :=
  Matrix.ext fun i j ↦ by
    simp only [quatDualFst_apply, rectDiagonal_def, of_apply]
    split_ifs <;> simp [fst_dualNumberEquiv_coe]

/-- Dual quaternionic component of a `R[ε]`-scalar rectangular diagonal matrix. -/
@[simp] theorem quatDualSnd_rectDiagonal {m n r : ℕ} (σ : Fin r → R[ε]) :
    quatDualSnd (rectDiagonal m n fun i ↦ (σ i : ℍ[R[ε]])) =
      rectDiagonal m n fun i ↦ ((σ i).snd : ℍ[R]) :=
  Matrix.ext fun i j ↦ by
    simp only [quatDualSnd_apply, rectDiagonal_def, of_apply]
    split_ifs <;> simp [snd_dualNumberEquiv_coe]

/-- Assembling primal and dual scalar rectangular diagonal matrices over `ℍ[R[ε]]`. -/
theorem quatDualMk_rectDiagonal {m n r : ℕ} (a b : Fin r → R) :
    quatDualMk (rectDiagonal m n fun i ↦ (a i : ℍ[R]))
        (rectDiagonal m n fun i ↦ (b i : ℍ[R])) =
      rectDiagonal m n fun i ↦ ((inl (a i) + inr (b i) : R[ε]) : ℍ[R[ε]]) :=
  ext_quatDual (by rw [quatDualFst_quatDualMk, quatDualFst_rectDiagonal]; congr 1; funext x; simp)
    (by rw [quatDualSnd_quatDualMk, quatDualSnd_rectDiagonal]; congr 1; funext x; simp)

/-- Conjugate transpose of a `R[ε]`-scalar rectangular diagonal matrix over `ℍ[R[ε]]`. -/
@[simp] theorem rectDiagonal_quatDual_conjTranspose {m n r : ℕ} (σ : Fin r → R[ε]) :
    (rectDiagonal m n fun i ↦ (σ i : ℍ[R[ε]]))ᴴ =
      rectDiagonal n m fun i ↦ (σ i : ℍ[R[ε]]) := by
  rw [rectDiagonal_conjTranspose (m := m) (n := n) (fun i ↦ (σ i : ℍ[R[ε]]))]
  exact congrArg (rectDiagonal n m) (funext fun i ↦ Quaternion.star_coe (σ i))

/-- Gram product `Dᴴ * D` of an `m × n` `R[ε]`-scalar rectangular diagonal matrix `D`. -/
theorem conjTranspose_rectDiagonal_quatDual_mul_self {m n : ℕ} (σ : Fin (min m n) → R[ε]) :
    (rectDiagonal m n fun i ↦ (σ i : ℍ[R[ε]]))ᴴ *
        rectDiagonal m n (fun i ↦ (σ i : ℍ[R[ε]])) =
      diagonal fun j : Fin n ↦
        if hj : (j : ℕ) < m then ((σ ⟨j, lt_min hj j.isLt⟩ ^ 2 : R[ε]) : ℍ[R[ε]]) else 0 := by
  rw [conjTranspose_rectDiagonal_mul_rectDiagonal]
  refine congrArg diagonal (funext fun j ↦ ?_)
  by_cases hj : (j : ℕ) < m
  · rw [dite_eq_left ⟨hj, lt_min hj j.isLt⟩, dite_eq_left hj, Quaternion.star_coe,
      ← Quaternion.coe_mul, sq]
  · rw [dite_eq_right (fun h ↦ hj h.1), dite_eq_right hj]
end CommRingBridges

/-- **Dual-quaternionic orthonormal column extension**: any `m × r` matrix `U₁` (`r ≤ m`) over
`ℍ[ℝ[ε]]` with orthonormal columns (`U₁ᴴ * U₁ = 1`) extends to the first `r` columns of a
dual-quaternionic unitary matrix `U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])`. -/
theorem exists_quatDualUnitary_ext_orthonormal {m r : ℕ} (hr : r ≤ m)
    {U₁ : Matrix (Fin m) (Fin r) ℍ[ℝ[ε]]} (hU₁ : U₁ᴴ * U₁ = 1) :
    ∃ U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]),
      ∀ (i : Fin m) (j : Fin r), U i ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ = U₁ i j := by
  have h₀ : (quatDualFst U₁)ᴴ * quatDualFst U₁ = 1 := by simpa using congrArg quatDualFst hU₁
  have h₁ : (quatDualFst U₁)ᴴ * quatDualSnd U₁ + (quatDualSnd U₁)ᴴ * quatDualFst U₁ = 0 := by
    simpa [add_comm] using congrArg quatDualSnd hU₁
  let v : Fin r → Fin m → ℍ[ℝ] := fun a i ↦ quatDualFst U₁ i a
  have hv (a b : Fin r) : star (v a) ⬝ᵥ v b = if a = b then 1 else 0 := by
    simpa [v, Matrix.mul_apply, dotProduct, conjTranspose_apply, Matrix.one_apply] using
      congr_fun₂ h₀ a b
  obtain ⟨U₀, hU₀_vec⟩ := exists_quatUnitary_ext_orthonormal hr v hv
  have hU₀_col (i : Fin m) (j : Fin r) :
      U₀.val i ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ = quatDualFst U₁ i j := by
    simpa [v, Matrix.mulVec_single_one, Fin.castLE] using congrFun (hU₀_vec j) i
  let C : Matrix (Fin m) (Fin r) ℍ[ℝ] := U₀.valᴴ * quatDualSnd U₁
  have hU₀C : U₀.val * C = quatDualSnd U₁ := by
    rw [← Matrix.mul_assoc, unitary_mul_conj U₀.property, Matrix.one_mul]
  have hC_top (a b : Fin r) :
      C ⟨a.val, lt_of_lt_of_le a.isLt hr⟩ b = ((quatDualFst U₁)ᴴ * quatDualSnd U₁) a b := by
    simp only [C, Matrix.mul_apply, conjTranspose_apply, hU₀_col]
  let S : Matrix (Fin m) (Fin m) ℍ[ℝ] := Matrix.of fun i j ↦
    if hj : (j : ℕ) < r then C i ⟨j.val, hj⟩
    else if hi : (i : ℕ) < r then -star (C j ⟨i.val, hi⟩) else 0
  have hS_skew : S ∈ skewAdjoint (Matrix (Fin m) (Fin m) ℍ[ℝ]) := by
    rw [skewAdjoint.mem_iff, star_eq_conjTranspose]
    refine Matrix.ext fun i j ↦ ?_
    simp only [S, conjTranspose_apply, of_apply, Matrix.neg_apply]
    by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r <;> simp only [hi, hj, ↓reduceDIte]
    · let ia : Fin r := ⟨i.val, hi⟩; let jb : Fin r := ⟨j.val, hj⟩
      have hst : star (((quatDualFst U₁)ᴴ * quatDualSnd U₁) jb ia) =
          ((quatDualSnd U₁)ᴴ * quatDualFst U₁) ia jb := by
        change ((quatDualFst U₁)ᴴ * quatDualSnd U₁)ᴴ ia jb = _
        rw [conjTranspose_mul, conjTranspose_conjTranspose]
      rw [hC_top jb ia, hC_top ia jb, hst]
      exact eq_neg_of_add_eq_zero_right (by simpa using congr_fun₂ h₁ ia jb)
    all_goals simp
  have hUS_skew : (U₀.val * S) * U₀.valᴴ ∈ skewAdjoint (Matrix (Fin m) (Fin m) ℍ[ℝ]) := by
    rw [skewAdjoint.mem_iff, star_eq_conjTranspose] at hS_skew ⊢
    simp [conjTranspose_mul, hS_skew, Matrix.mul_assoc]
  refine ⟨quatDualMk U₀.val (U₀.val * S), (mem_unitary_quatDual_iff' _).mpr
      ⟨by simp [quatDualFst_quatDualMk],
       by simpa [quatDualFst_quatDualMk, quatDualSnd_quatDualMk] using hUS_skew⟩,
    fun i j ↦ (quatDual_apply_eq_iff (A := quatDualMk U₀.val (U₀.val * S)) (B := U₁)).mpr
      ⟨by rw [quatDualFst_quatDualMk]; exact hU₀_col i j, ?_⟩⟩
  rw [quatDualSnd_quatDualMk]
  have hSj (k : Fin m) : S k ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ = C k j := by simp [S, j.isLt]
  calc (U₀.val * S) i ⟨j.val, lt_of_lt_of_le j.isLt hr⟩
      = ∑ k : Fin m, U₀.val i k * C k j := by simp [Matrix.mul_apply, hSj]
    _ = quatDualSnd U₁ i j := congr_fun₂ hU₀C i j

end DualDiagonalAndOrthonormalExt

/-! ### 2. Qi–Luo Dual Quaternionic Hermitian Spectral Theorem and Uniqueness -/

section DualHermitianSpectral

/-- **Uniqueness of antitone real quaternionic Hermitian eigenvalues**: if two quaternionic unitary
diagonalizations `U₁ * diagonal μ₁ * U₁ᴴ = U₂ * diagonal μ₂ * U₂ᴴ` have antitone real diagonals
`μ₁, μ₂ : Fin m → ℝ`, then `μ₁ = μ₂`. -/
theorem eq_of_unitary_diagonal_quaternion {m : ℕ}
    {U₁ U₂ : Matrix (Fin m) (Fin m) ℍ[ℝ]} {μ₁ μ₂ : Fin m → ℝ}
    (hU₁ : U₁ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]))
    (hU₂ : U₂ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]))
    (hμ₁ : Antitone μ₁) (hμ₂ : Antitone μ₂)
    (hEq : U₁ * diagonal (fun i ↦ (μ₁ i : ℍ[ℝ])) * U₁ᴴ =
      U₂ * diagonal (fun i ↦ (μ₂ i : ℍ[ℝ])) * U₂ᴴ) :
    μ₁ = μ₂ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact funext fun i ↦ i.elim0
  · let last : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    let M : ℝ := max 0 (max (-μ₁ last) (-μ₂ last))
    have hnn₁ (i : Fin m) : 0 ≤ μ₁ i + M := by
      linarith [hμ₁ (show i ≤ last from Nat.le_sub_one_of_lt i.isLt),
        (le_max_left (-μ₁ last) (-μ₂ last)).trans (le_max_right 0 _)]
    have hnn₂ (i : Fin m) : 0 ≤ μ₂ i + M := by
      linarith [hμ₂ (show i ≤ last from Nat.le_sub_one_of_lt i.isLt),
        (le_max_right (-μ₁ last) (-μ₂ last)).trans (le_max_right 0 _)]
    let σ₁ : Fin (min m m) → ℝ := fun i ↦ μ₁ (Fin.cast (min_self m) i) + M
    let σ₂ : Fin (min m m) → ℝ := fun i ↦ μ₂ (Fin.cast (min_self m) i) + M
    have hσ₁_anti : Antitone σ₁ := fun a b hab ↦ by
      have h := hμ₁ (show Fin.cast (min_self m) a ≤ Fin.cast (min_self m) b from hab)
      dsimp [σ₁]; linarith
    have hσ₂_anti : Antitone σ₂ := fun a b hab ↦ by
      have h := hμ₂ (show Fin.cast (min_self m) a ≤ Fin.cast (min_self m) b from hab)
      dsimp [σ₂]; linarith
    have hshift (U : Matrix (Fin m) (Fin m) ℍ[ℝ]) (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]))
        (μ : Fin m → ℝ) :
        U * rectDiagonal m m (fun i : Fin (min m m) ↦
            ((μ (Fin.cast (min_self m) i) + M : ℝ) : ℍ[ℝ])) * Uᴴ =
          U * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * Uᴴ + M • 1 := by
      have hrect : rectDiagonal m m (fun i : Fin (min m m) ↦
            ((μ (Fin.cast (min_self m) i) + M : ℝ) : ℍ[ℝ])) =
          diagonal (fun i ↦ (μ i : ℍ[ℝ])) + M • (1 : Matrix (Fin m) (Fin m) ℍ[ℝ]) :=
        Matrix.ext fun i j ↦ by
          by_cases hij : i = j
          · subst hij; rw [rectDiagonal_apply_same m m _ i i rfl (by simp)]
            simp [← Quaternion.coe_mul_eq_smul]
          · rw [rectDiagonal_apply_ne m m _ (Fin.val_ne_of_ne hij), Matrix.add_apply,
              diagonal_apply_ne _ hij, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero,
              add_zero]
      rw [hrect, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, unitary_mul_conj hU]
    let H := U₁ * diagonal (fun i ↦ (μ₁ i : ℍ[ℝ])) * U₁ᴴ + M • (1 : Matrix (Fin m) (Fin m) ℍ[ℝ])
    funext i
    let i' : Fin (min m m) := Fin.cast (min_self m).symm i
    have heq₁ := quatSingularValue_eq_of_ordered_svd (A := H) (σ := σ₁) hU₁ hU₁ hσ₁_anti
      (fun a ↦ hnn₁ (Fin.cast (min_self m) a)) (hshift U₁ hU₁ μ₁).symm i'
    have heq₂ := quatSingularValue_eq_of_ordered_svd (A := H) (σ := σ₂) hU₂ hU₂ hσ₂_anti
      (fun a ↦ hnn₂ (Fin.cast (min_self m) a)) (by rw [hshift U₂ hU₂ μ₂, ← hEq]) i'
    have hsum : σ₁ i' = σ₂ i' := heq₁.symm.trans heq₂
    dsimp [σ₁, σ₂, i'] at hsum; linarith

private lemma reindex_mem_unitary_any {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Ring R] [StarRing R] (e : m ≃ n)
    {U : Matrix m m R} (hU : U ∈ unitary (Matrix m m R)) :
    reindex e e U ∈ unitary (Matrix n n R) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose] at hU ⊢
  constructor <;> rw [reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv _ _ _ e.symm]
  · rw [hU.1, submatrix_one_equiv]
  · rw [hU.2, submatrix_one_equiv]

private lemma fromBlocks_mem_unitary {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Ring R] [StarRing R] {U₁ : Matrix m m R} {U₂ : Matrix n n R}
    (hU₁ : U₁ ∈ unitary (Matrix m m R)) (hU₂ : U₂ ∈ unitary (Matrix n n R)) :
    fromBlocks U₁ 0 0 U₂ ∈ unitary (Matrix (m ⊕ n) (m ⊕ n) R) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose] at hU₁ hU₂ ⊢
  simp [fromBlocks_conjTranspose, fromBlocks_multiply, hU₁.1, hU₁.2, hU₂.1, hU₂.2, fromBlocks_one]

private lemma submatrix_unitary_of_offDiag_zero {m k : ℕ}
    {W₀ : Matrix (Fin m) (Fin m) ℍ[ℝ]} (hW₀ : W₀ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]))
    (f : Fin k → Fin m) (hf : Function.Injective f)
    (h_col : ∀ (y : Fin m) (b : Fin k), y ∉ Set.range f → W₀ y (f b) = 0)
    (h_row : ∀ (a : Fin k) (y : Fin m), y ∉ Set.range f → W₀ (f a) y = 0) :
    W₀.submatrix f f ∈ unitary (Matrix (Fin k) (Fin k) ℍ[ℝ]) := by
  classical
  have hone (a b : Fin k) : (1 : Matrix (Fin k) (Fin k) ℍ[ℝ]) a b =
      (1 : Matrix (Fin m) (Fin m) ℍ[ℝ]) (f a) (f b) := by
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, hf.ne hab]
  rw [Unitary.mem_iff, star_eq_conjTranspose]; constructor <;> refine Matrix.ext fun a b ↦ ?_
  · rw [hone, ← unitary_conj_mul hW₀]
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply]
    exact Fintype.sum_of_injective f hf _ _
      (fun y hy ↦ by rw [h_col y b hy, mul_zero]) (fun _ ↦ rfl)
  · rw [hone, ← unitary_mul_conj hW₀]
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply]
    exact Fintype.sum_of_injective f hf _ _
      (fun y hy ↦ by rw [h_row a y hy, zero_mul]) (fun _ ↦ rfl)

/-- Strong-induction commuting block-diagonalization of a Hermitian matrix `C` over `ℍ[ℝ]` that
vanishes between distinct level sets of an antitone real tuple `μ`. -/
private lemma exists_commuting_quatUnitary_diagonal :
    ∀ (m : ℕ) (μ : Fin m → ℝ) (_hμ : Antitone μ) (C : Matrix (Fin m) (Fin m) ℍ[ℝ]),
      C.IsHermitian → (∀ i j : Fin m, μ i ≠ μ j → C i j = 0) →
      ∃ (Q : Matrix (Fin m) (Fin m) ℍ[ℝ]) (ν : Fin m → ℝ),
        Q ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]) ∧
        Antitone (fun i : Fin m ↦ (inl (μ i) + inr (ν i) : ℝ[ε])) ∧
        Q * diagonal (fun i ↦ (μ i : ℍ[ℝ])) * Qᴴ = diagonal (fun i ↦ (μ i : ℍ[ℝ])) ∧
        C = Q * diagonal (fun i ↦ (ν i : ℍ[ℝ])) * Qᴴ := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro μ hμ C hC hC_off
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨1, Fin.elim0, one_mem _, fun i ↦ i.elim0, Matrix.ext fun i ↦ i.elim0,
        Matrix.ext fun i ↦ i.elim0⟩
    · classical
      let c : ℝ := μ ⟨0, hm⟩
      have hμ_le_c (i : Fin m) : μ i ≤ c := hμ (Nat.zero_le i.val)
      let g : Fin m → ℝ := fun i ↦ if μ i = c then 1 else 0
      have hg_anti : Antitone g := fun i j hij ↦ by
        dsimp only [g]; split_ifs with hjc hic hic
        · exact le_rfl
        · exact (hic (le_antisymm (hμ_le_c i) (hjc ▸ hμ hij))).elim
        · exact zero_le_one
        · exact le_rfl
      let k : ℕ := (Finset.univ.filter fun i : Fin m ↦ 0 < g i).card
      have hk_le : k ≤ m := (Finset.card_filter_le _ _).trans (by simp)
      have h_eq_c_iff (i : Fin m) : μ i = c ↔ (i : ℕ) < k :=
        (by dsimp [g]; split_ifs with h <;> simp [h] : 0 < g i ↔ μ i = c).symm.trans
          (antitone_pos_iff_lt_card hg_anti i)
      have hk_pos : 0 < k := (h_eq_c_iff ⟨0, hm⟩).mp rfl
      let e : Fin k ⊕ Fin (m - k) ≃ Fin m :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk_le))
      have he_inl_val (a : Fin k) : (e (Sum.inl a) : ℕ) = a.val := by simp [e]
      have he_inr_val (b : Fin (m - k)) : (e (Sum.inr b) : ℕ) = k + b.val := by simp [e]
      have hμ_inl (a : Fin k) : μ (e (Sum.inl a)) = c :=
        (h_eq_c_iff _).mpr (by rw [he_inl_val]; exact a.isLt)
      have hμ_inr_lt (b : Fin (m - k)) : μ (e (Sum.inr b)) < c :=
        lt_of_le_of_ne (hμ_le_c _) fun h ↦ by
          have hlt := (h_eq_c_iff _).mp h; rw [he_inr_val] at hlt; omega
      let C₁₁ := C.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
      let C₂₂ := C.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
      obtain ⟨Q₁, ν₁, hQ₁, hν₁_anti, hC₁₁_eq⟩ :=
        (show C₁₁.IsHermitian by rw [IsHermitian, conjTranspose_submatrix, hC.eq])
          |>.exists_unitary_mul_diagonal_mul_conjTranspose_quaternion
      let μ₂ : Fin (m - k) → ℝ := fun b ↦ μ (e (Sum.inr b))
      have hμ₂_anti : Antitone μ₂ := fun b₁ b₂ hb ↦ hμ (by
        change (e (Sum.inr b₁) : ℕ) ≤ (e (Sum.inr b₂) : ℕ)
        rw [he_inr_val, he_inr_val]; omega)
      obtain ⟨Q₂, ν₂, hQ₂, hd₂_anti, hQ₂_μ₂, hC₂₂_eq⟩ := ih (m - k) (Nat.sub_lt hm hk_pos) μ₂
        hμ₂_anti C₂₂ (by rw [IsHermitian, conjTranspose_submatrix, hC.eq])
        (fun b₁ b₂ hne ↦ hC_off _ _ hne)
      let Q_sum := fromBlocks Q₁ 0 0 Q₂
      let Q := reindex e e Q_sum
      let ν : Fin m → ℝ := fun i ↦ Sum.elim ν₁ ν₂ (e.symm i)
      have hQ₁_c : Q₁ * diagonal (fun _ : Fin k ↦ (c : ℍ[ℝ])) * Q₁ᴴ =
          diagonal (fun _ : Fin k ↦ (c : ℍ[ℝ])) := by
        have hsmul : diagonal (fun _ : Fin k ↦ (c : ℍ[ℝ])) =
            c • (1 : Matrix (Fin k) (Fin k) ℍ[ℝ]) :=
          Matrix.ext fun a b ↦ by by_cases hab : a = b <;> simp [hab, ← Quaternion.coe_mul_eq_smul]
        rw [hsmul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_conj hQ₁]
      refine ⟨Q, ν, reindex_mem_unitary_any e (fromBlocks_mem_unitary hQ₁ hQ₂), ?_, ?_, ?_⟩
      · intro i j hij
        rcases hi : e.symm i with a₁ | b₁ <;> rcases hj : e.symm j with a₂ | b₂
        · have hi_eq : i = e (Sum.inl a₁) := by rw [← hi, e.apply_symm_apply]
          have hj_eq : j = e (Sum.inl a₂) := by rw [← hj, e.apply_symm_apply]
          have ha : a₁ ≤ a₂ := by
            have := hij; change (i : ℕ) ≤ (j : ℕ) at this
            rwa [hi_eq, hj_eq, he_inl_val, he_inl_val] at this
          exact DualNumber.le_def.mpr (Or.inr ⟨by simp [hi_eq, hj_eq, hμ_inl],
            by simp [ν, hi, hj, hν₁_anti ha]⟩)
        · have hi_eq : i = e (Sum.inl a₁) := by rw [← hi, e.apply_symm_apply]
          have hj_eq : j = e (Sum.inr b₂) := by rw [← hj, e.apply_symm_apply]
          exact (DualNumber.lt_of_fst_lt (by simp [hi_eq, hj_eq, hμ_inl, hμ_inr_lt])).le
        · have hi_eq : i = e (Sum.inr b₁) := by rw [← hi, e.apply_symm_apply]
          have hj_eq : j = e (Sum.inl a₂) := by rw [← hj, e.apply_symm_apply]
          have : (i : ℕ) ≤ (j : ℕ) := hij; rw [hi_eq, hj_eq, he_inr_val, he_inl_val] at this; omega
        · have hi_eq : i = e (Sum.inr b₁) := by rw [← hi, e.apply_symm_apply]
          have hj_eq : j = e (Sum.inr b₂) := by rw [← hj, e.apply_symm_apply]
          have hb : b₁ ≤ b₂ := by
            have : (i : ℕ) ≤ (j : ℕ) := hij; rw [hi_eq, hj_eq, he_inr_val, he_inr_val] at this
            exact Nat.le_of_add_le_add_left this
          simpa only [μ₂, ν, hi, hj, Sum.elim_inr, ← hi_eq, ← hj_eq] using hd₂_anti hb
      · apply (reindex e.symm e.symm).injective
        have hdiag_split : reindex e.symm e.symm (diagonal fun i ↦ (μ i : ℍ[ℝ])) =
            fromBlocks (diagonal fun _ : Fin k ↦ (c : ℍ[ℝ])) 0 0
              (diagonal fun b : Fin (m - k) ↦ (μ₂ b : ℍ[ℝ])) :=
          Matrix.ext fun r s ↦ by
            rcases r with a₁ | b₁ <;> rcases s with a₂ | b₂ <;>
              simp [reindex_apply, diagonal_apply, e.injective.eq_iff, hμ_inl, μ₂]
        have hQ_re : reindex e.symm e.symm Q = Q_sum := by simp [Q]
        have hQh_re : reindex e.symm e.symm Qᴴ = Q_sumᴴ := by rw [← conjTranspose_reindex, hQ_re]
        rw [← reindex_mul_reindex' e.symm e.symm e.symm,
          ← reindex_mul_reindex' e.symm e.symm e.symm, hQ_re, hQh_re, hdiag_split]
        dsimp only [Q_sum]; rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
        simp [hQ₁_c, hQ₂_μ₂]
      · apply (reindex e.symm e.symm).injective
        have hC_split : reindex e.symm e.symm C = fromBlocks C₁₁ 0 0 C₂₂ :=
          Matrix.ext fun r s ↦ by
            rcases r with a | b <;> rcases s with a' | b'
            · rfl
            · exact hC_off (e (Sum.inl a)) (e (Sum.inr b'))
                (by rw [hμ_inl]; exact (hμ_inr_lt b').ne')
            · exact hC_off (e (Sum.inr b)) (e (Sum.inl a'))
                (by rw [hμ_inl]; exact (hμ_inr_lt b).ne)
            · rfl
        have hν_split : reindex e.symm e.symm (diagonal fun i ↦ (ν i : ℍ[ℝ])) =
            fromBlocks (diagonal fun a ↦ (ν₁ a : ℍ[ℝ])) 0 0
              (diagonal fun b ↦ (ν₂ b : ℍ[ℝ])) :=
          Matrix.ext fun r s ↦ by
            rcases r with a₁ | b₁ <;> rcases s with a₂ | b₂ <;>
              simp [reindex_apply, diagonal_apply, e.injective.eq_iff, ν]
        have hQ_re : reindex e.symm e.symm Q = Q_sum := by simp [Q]
        have hQh_re : reindex e.symm e.symm Qᴴ = Q_sumᴴ := by rw [← conjTranspose_reindex, hQ_re]
        rw [hC_split, ← reindex_mul_reindex' e.symm e.symm e.symm,
          ← reindex_mul_reindex' e.symm e.symm e.symm, hQ_re, hQh_re, hν_split]
        dsimp only [Q_sum]; rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
        simp [hC₁₁_eq, hC₂₂_eq]

/-- **Qi–Luo Dual Quaternionic Hermitian Spectral Theorem**: every Hermitian dual-quaternion matrix
`A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]` factors as `A = U * diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) * Uᴴ`
with `U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])` and `Antitone d` (`d : Fin m → ℝ[ε]`). -/
theorem IsHermitian.exists_unitary_mul_diagonal_mul_conjTranspose_quatDual
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) :
    ∃ (U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) (d : Fin m → ℝ[ε]),
      U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) ∧ Antitone d ∧
        A = U * Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) * Uᴴ := by
  obtain ⟨hA₀, hA₁⟩ := isHermitian_quatDual_iff.mp hA
  obtain ⟨U₀, μ, hU₀, hμ_anti, hA₀_eq⟩ :=
    hA₀.exists_unitary_mul_diagonal_mul_conjTranspose_quaternion
  let W₀ : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]] := quatDualMk U₀ 0
  have hW₀ : W₀ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) :=
    (mem_unitary_quatDual_iff W₀).mpr ⟨by simpa [W₀] using hU₀, by simp [W₀]⟩
  let D₀ : Matrix (Fin m) (Fin m) ℍ[ℝ] := diagonal fun i ↦ (μ i : ℍ[ℝ])
  let B₁ : Matrix (Fin m) (Fin m) ℍ[ℝ] := U₀ᴴ * quatDualSnd A * U₀
  have hB₁ : B₁.IsHermitian := isHermitian_conjTranspose_mul_mul U₀ hA₁
  have hU₀A₀ : U₀ᴴ * quatDualFst A * U₀ = D₀ := by
    rw [hA₀_eq]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U₀ᴴ U₀, unitary_conj_mul hU₀,
      Matrix.one_mul, Matrix.mul_one, D₀]
  have hConj₀ : W₀ᴴ * A * W₀ = quatDualMk D₀ B₁ :=
    ext_quatDual (by simp [W₀, hU₀A₀]) (by simp [W₀, B₁])
  let S : Matrix (Fin m) (Fin m) ℍ[ℝ] := Matrix.of fun i j ↦
    if μ i = μ j then 0 else -((μ i - μ j)⁻¹ : ℝ) • B₁ i j
  have hS_skew : S ∈ skewAdjoint (Matrix (Fin m) (Fin m) ℍ[ℝ]) := by
    rw [skewAdjoint.mem_iff, star_eq_conjTranspose]
    refine Matrix.ext fun i j ↦ ?_
    change star (S j i) = -S i j; dsimp only [S, of_apply]
    by_cases hij : μ i = μ j
    · rw [ite_eq_left hij.symm, ite_eq_left hij, star_zero, neg_zero]
    · have hji : μ j ≠ μ i := Ne.symm hij
      have hBji : star (B₁ j i) = B₁ i j := by
        simpa [conjTranspose_apply] using congr_fun₂ hB₁.eq i j
      rw [ite_eq_right hji, ite_eq_right hij, ← Quaternion.coe_mul_eq_smul,
        ← Quaternion.coe_mul_eq_smul, star_mul, hBji, Quaternion.star_coe, ← coe_quat_comm,
        Quaternion.coe_neg, neg_mul, Quaternion.coe_neg, neg_mul, neg_neg,
        show (μ j - μ i)⁻¹ = -((μ i - μ j)⁻¹) by rw [← neg_sub, inv_neg], Quaternion.coe_neg,
        neg_mul, neg_neg]
  let W₁ : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]] := quatDualMk 1 S
  have hW₁ : W₁ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) :=
    (mem_unitary_quatDual_iff' W₁).mpr ⟨by simp [W₁], by simpa [W₁] using hS_skew⟩
  let C₁ : Matrix (Fin m) (Fin m) ℍ[ℝ] := B₁ + (D₀ * S - S * D₀)
  have hS_star : Sᴴ = -S := by simpa [star_eq_conjTranspose] using skewAdjoint.mem_iff.mp hS_skew
  have hConj₁ : W₁ᴴ * (W₀ᴴ * A * W₀) * W₁ = quatDualMk D₀ C₁ := by
    have hW₁_conj : W₁ᴴ = quatDualMk 1 (-S) := by
      dsimp only [W₁]; rw [quatDualMk_conjTranspose, conjTranspose_one, hS_star]
    rw [hConj₀, hW₁_conj, quatDualMk_mul, quatDualMk_mul]
    congr 1; · simp
    · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, C₁]; abel
  have hC₁_herm : C₁.IsHermitian := by
    have h1 : (quatDualMk D₀ C₁).IsHermitian := by
      rw [← hConj₁]
      exact isHermitian_conjTranspose_mul_mul W₁ (isHermitian_conjTranspose_mul_mul W₀ hA)
    simpa using (isHermitian_quatDual_iff.mp h1).2
  have hC₁_off (i j : Fin m) (hne : μ i ≠ μ j) : C₁ i j = 0 := by
    have hDS : (D₀ * S) i j = μ i • S i j := by rw [diagonal_mul, Quaternion.coe_mul_eq_smul]
    have hSD : (S * D₀) i j = μ j • S i j := by
      rw [mul_diagonal, ← coe_quat_comm, Quaternion.coe_mul_eq_smul]
    simp only [C₁, Matrix.add_apply, Matrix.sub_apply, hDS, hSD, ← sub_smul]
    simp [S, hne, smul_neg, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hne)]
  obtain ⟨Q, ν, hQ, hd_anti, hQ_D₀, hC₁_eq⟩ :=
    exists_commuting_quatUnitary_diagonal m μ hμ_anti C₁ hC₁_herm hC₁_off
  let W₂ : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]] := quatDualMk Q 0
  have hW₂ : W₂ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) :=
    (mem_unitary_quatDual_iff W₂).mpr ⟨by simpa [W₂] using hQ, by simp [W₂]⟩
  let d : Fin m → ℝ[ε] := fun i ↦ inl (μ i) + inr (ν i)
  have hD_mk : quatDualMk D₀ C₁ = W₂ * diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) * W₂ᴴ := by
    rw [show diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) =
        quatDualMk D₀ (diagonal fun i ↦ (ν i : ℍ[ℝ])) from (quatDualMk_diagonal μ ν).symm]
    dsimp only [W₂]
    rw [quatDualMk_conjTranspose, conjTranspose_zero, quatDualMk_mul, quatDualMk_mul]
    congr 1
    · exact hQ_D₀.symm
    · simpa using hC₁_eq
  refine ⟨W₀ * W₁ * W₂, d, mul_mem (mul_mem hW₀ hW₁) hW₂, hd_anti, ?_⟩
  have h01 : W₀ * W₁ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) := mul_mem hW₀ hW₁
  have hc : (W₀ * W₁)ᴴ * A * (W₀ * W₁) = quatDualMk D₀ C₁ := by
    simpa [conjTranspose_mul, Matrix.mul_assoc] using hConj₁
  have hW₀₁ : A = (W₀ * W₁) * quatDualMk D₀ C₁ * (W₀ * W₁)ᴴ := calc
    A = (W₀ * W₁) * (W₀ * W₁)ᴴ * A * ((W₀ * W₁) * (W₀ * W₁)ᴴ) := by
          rw [unitary_mul_conj h01, Matrix.one_mul, Matrix.mul_one]
    _ = (W₀ * W₁) * ((W₀ * W₁)ᴴ * A * (W₀ * W₁)) * (W₀ * W₁)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (W₀ * W₁) * quatDualMk D₀ C₁ * (W₀ * W₁)ᴴ := by rw [hc]
  rw [hW₀₁, hD_mk]; simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- Conjugation form of the Qi–Luo Dual Quaternionic Hermitian Spectral Theorem. -/
theorem IsHermitian.exists_unitary_conjTranspose_mul_mul_eq_diagonal_quatDual
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) :
    ∃ (U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) (d : Fin m → ℝ[ε]),
      U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) ∧ Antitone d ∧
        Uᴴ * A * U = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) := by
  obtain ⟨U, d, hU, hd, hAU⟩ := hA.exists_unitary_mul_diagonal_mul_conjTranspose_quatDual
  exact ⟨U, d, hU, hd, by
    rw [hAU]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, unitary_conj_mul hU,
      Matrix.one_mul, Matrix.mul_one]⟩

/-- **Uniqueness of antitone dual-quaternionic Hermitian eigenvalues**. -/
theorem eq_of_unitary_diagonal_quatDual {m : ℕ}
    {U₁ U₂ : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} {d₁ d₂ : Fin m → ℝ[ε]}
    (hU₁ : U₁ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]))
    (hU₂ : U₂ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]))
    (hd₁ : Antitone d₁) (hd₂ : Antitone d₂)
    (hEq : U₁ * Matrix.diagonal (fun i ↦ (d₁ i : ℍ[ℝ[ε]])) * U₁ᴴ =
      U₂ * Matrix.diagonal (fun i ↦ (d₂ i : ℍ[ℝ[ε]])) * U₂ᴴ) :
    d₁ = d₂ := by
  let W : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]] := U₁ᴴ * U₂
  have hW : W ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) :=
    mul_mem (conjTranspose_mem_unitary' hU₁) hU₂
  have hinter : diagonal (fun i ↦ (d₁ i : ℍ[ℝ[ε]])) * W =
      W * diagonal (fun i ↦ (d₂ i : ℍ[ℝ[ε]])) := by
    have h := congrArg (fun X ↦ U₁ᴴ * X * U₂) hEq
    simpa only [W, Matrix.mul_assoc, ← Matrix.mul_assoc U₁ᴴ U₁, unitary_conj_mul hU₁,
      Matrix.one_mul, unitary_conj_mul hU₂, Matrix.mul_one] using h
  let W₀ : Matrix (Fin m) (Fin m) ℍ[ℝ] := quatDualFst W
  let W₁ : Matrix (Fin m) (Fin m) ℍ[ℝ] := quatDualSnd W
  have hW₀ : W₀ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]) := (mem_unitary_quatDual_iff W).mp hW |>.1
  have hfst_inter : diagonal (fun i ↦ ((d₁ i).fst : ℍ[ℝ])) * W₀ =
      W₀ * diagonal (fun i ↦ ((d₂ i).fst : ℍ[ℝ])) := by simpa [W₀] using congrArg quatDualFst hinter
  have hfst_eq : (fun i ↦ (d₁ i).fst) = fun i ↦ (d₂ i).fst :=
    eq_of_unitary_diagonal_quaternion (one_mem _) hW₀
      (fun a b h ↦ DualNumber.fst_mono (hd₁ h)) (fun a b h ↦ DualNumber.fst_mono (hd₂ h)) <| by
      rw [Matrix.one_mul, conjTranspose_one, Matrix.mul_one, ← hfst_inter, Matrix.mul_assoc,
        unitary_mul_conj hW₀, Matrix.mul_one]
  let μ : Fin m → ℝ := fun i ↦ (d₁ i).fst
  have hd₂_fst (i : Fin m) : (d₂ i).fst = μ i := (congrFun hfst_eq i).symm
  have hW₀_off (i j : Fin m) (hne : μ i ≠ μ j) : W₀ i j = 0 := by
    have hij := congr_fun₂ hfst_inter i j
    rw [diagonal_mul, mul_diagonal, hd₂_fst j, ← coe_quat_comm, Quaternion.coe_mul_eq_smul,
      Quaternion.coe_mul_eq_smul] at hij
    exact (smul_eq_zero.mp (by rw [sub_smul, hij, sub_self] :
      (μ i - μ j) • W₀ i j = 0)).resolve_left (sub_ne_zero.mpr hne)
  have hsnd_same (i j : Fin m) (heq : μ i = μ j) :
      ((d₁ i).snd : ℍ[ℝ]) * W₀ i j = W₀ i j * ((d₂ j).snd : ℍ[ℝ]) := by
    have hij := congr_fun₂ (congrArg quatDualSnd hinter) i j
    simp only [quatDualSnd_mul, quatDualFst_diagonal, quatDualSnd_diagonal, Matrix.add_apply,
      diagonal_mul, mul_diagonal, hd₂_fst j] at hij
    change (μ i : ℍ[ℝ]) * W₁ i j + ((d₁ i).snd : ℍ[ℝ]) * W₀ i j =
        W₀ i j * ((d₂ j).snd : ℍ[ℝ]) + W₁ i j * (μ j : ℍ[ℝ]) at hij
    rw [show (μ i : ℍ[ℝ]) * W₁ i j = W₁ i j * (μ j : ℍ[ℝ]) by rw [heq, coe_quat_comm],
      add_comm (W₁ i j * (μ j : ℍ[ℝ]))] at hij
    exact add_right_cancel hij
  funext i₀; refine TrivSqZeroExt.ext (congrFun hfst_eq i₀) ?_
  classical
  let c : ℝ := μ i₀
  let Sc : Finset (Fin m) := Finset.univ.filter fun i ↦ μ i = c
  let e : Fin Sc.card ≃o Sc := Sc.orderIsoOfFin rfl
  let f : Fin Sc.card → Fin m := fun a ↦ (e a).val
  have hf_inj : Function.Injective f := Subtype.val_injective.comp e.injective
  have he_μ (a : Fin Sc.card) : μ (f a) = c := (Finset.mem_filter.mp (e a).property).2
  have hnot_range (y : Fin m) (hy : y ∉ Set.range f) : μ y ≠ c := fun hyc ↦
    hy ⟨e.symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyc⟩⟩,
      congrArg Subtype.val (e.apply_symm_apply _)⟩
  have hWc : W₀.submatrix f f ∈ unitary (Matrix (Fin Sc.card) (Fin Sc.card) ℍ[ℝ]) :=
    submatrix_unitary_of_offDiag_zero hW₀ f hf_inj
      (fun y b hy ↦ hW₀_off y (f b) (by rw [he_μ b]; exact hnot_range y hy))
      (fun a y hy ↦ hW₀_off (f a) y (by rw [he_μ a]; exact (hnot_range y hy).symm))
  let ν₁ : Fin Sc.card → ℝ := fun a ↦ (d₁ (f a)).snd
  let ν₂ : Fin Sc.card → ℝ := fun a ↦ (d₂ (f a)).snd
  have hν₁_anti : Antitone ν₁ := fun a b hab ↦
    (DualNumber.le_def.mp (hd₁ (show f a ≤ f b from e.monotone hab))).resolve_left
      (by rw [show (d₁ (f b)).fst = (d₁ (f a)).fst from (he_μ b).trans (he_μ a).symm]
          exact lt_irrefl _) |>.2
  have hν₂_anti : Antitone ν₂ := fun a b hab ↦
    (DualNumber.le_def.mp (hd₂ (show f a ≤ f b from e.monotone hab))).resolve_left
      (by rw [hd₂_fst, hd₂_fst, he_μ b, he_μ a]; exact lt_irrefl _) |>.2
  have hWc_inter : diagonal (fun a ↦ (ν₁ a : ℍ[ℝ])) * W₀.submatrix f f =
      W₀.submatrix f f * diagonal (fun a ↦ (ν₂ a : ℍ[ℝ])) :=
    Matrix.ext fun a b ↦ by
      rw [diagonal_mul, mul_diagonal]
      exact hsnd_same (f a) (f b) ((he_μ a).trans (he_μ b).symm)
  have hν_eq : ν₁ = ν₂ :=
    eq_of_unitary_diagonal_quaternion (one_mem _) hWc hν₁_anti hν₂_anti <| by
      rw [Matrix.one_mul, conjTranspose_one, Matrix.mul_one, ← hWc_inter, Matrix.mul_assoc,
        unitary_mul_conj hWc, Matrix.mul_one]
  let a₀ : Fin Sc.card := e.symm ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩
  have hea₀ : f a₀ = i₀ := congrArg Subtype.val (e.apply_symm_apply _)
  simpa [ν₁, ν₂, hea₀] using congrFun hν_eq a₀

/-- Canonical antitone `ℝ[ε]`-valued eigenvalue tuple of a Hermitian dual-quaternion matrix. -/
@[expose] noncomputable def IsHermitian.dualQuatEigenvalues {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) : Fin m → ℝ[ε] :=
  hA.exists_unitary_mul_diagonal_mul_conjTranspose_quatDual.choose_spec.choose

/-- Definitional formula for `Matrix.IsHermitian.dualQuatEigenvalues`. -/
theorem IsHermitian.dualQuatEigenvalues_def {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) :
    hA.dualQuatEigenvalues =
      hA.exists_unitary_mul_diagonal_mul_conjTranspose_quatDual.choose_spec.choose := rfl

/-- `Matrix.IsHermitian.dualQuatEigenvalues` is lexicographically antitone. -/
theorem IsHermitian.dualQuatEigenvalues_antitone {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) :
    Antitone hA.dualQuatEigenvalues :=
  hA.exists_unitary_mul_diagonal_mul_conjTranspose_quatDual.choose_spec.choose_spec.2.1

/-- Every Hermitian dual-quaternion matrix unitarily diagonalizes with `dualQuatEigenvalues`. -/
theorem IsHermitian.exists_unitary_eq_diagonal_dualQuatEigenvalues {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) :
    ∃ U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]),
      A = U * Matrix.diagonal (fun i ↦ (hA.dualQuatEigenvalues i : ℍ[ℝ[ε]])) * Uᴴ := by
  let h := hA.exists_unitary_mul_diagonal_mul_conjTranspose_quatDual
  exact ⟨h.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.2⟩

/-- Any antitone unitary diagonalization of `A` recovers `hA.dualQuatEigenvalues`. -/
theorem IsHermitian.dualQuatEigenvalues_eq_of_unitary_diagonal {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian)
    {U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} {d : Fin m → ℝ[ε]}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])) (hd : Antitone d)
    (hAU : A = U * Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ[ε]])) * Uᴴ) :
    hA.dualQuatEigenvalues = d := by
  obtain ⟨U₀, hU₀, hA₀⟩ := hA.exists_unitary_eq_diagonal_dualQuatEigenvalues
  exact eq_of_unitary_diagonal_quatDual hU₀ hU hA.dualQuatEigenvalues_antitone hd
    (hA₀.symm.trans hAU)

/-- Unitarily similar Hermitian dual-quaternion matrices share the same `dualQuatEigenvalues`. -/
theorem IsHermitian.dualQuatEigenvalues_unitary_conj {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : IsUnitarySimilar A B) :
    hA.dualQuatEigenvalues = hB.dualQuatEigenvalues := by
  obtain ⟨W, hW, hWA⟩ := isUnitarySimilar_def A B |>.mp hAB
  obtain ⟨U, hU, hAU⟩ := hA.exists_unitary_eq_diagonal_dualQuatEigenvalues
  refine (hB.dualQuatEigenvalues_eq_of_unitary_diagonal (mul_mem hW hU)
    hA.dualQuatEigenvalues_antitone ?_).symm
  rw [← hWA]; conv_lhs => rw [hAU]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- Conjugating a Hermitian dual-quaternion matrix by `U ∈ unitary` preserves eigenvalues. -/
@[simp] theorem IsHermitian.dualQuatEigenvalues_mul_mul_conjTranspose {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian)
    {U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]])) :
    (isHermitian_mul_mul_conjTranspose U hA).dualQuatEigenvalues = hA.dualQuatEigenvalues :=
  (hA.dualQuatEigenvalues_unitary_conj _ ((isUnitarySimilar_def _ _).mpr ⟨U, hU, rfl⟩)).symm

/-- Standard parts `(hA.dualQuatEigenvalues i).fst` unitarily diagonalize `A.quatDualFst`. -/
theorem IsHermitian.fst_dualQuatEigenvalues {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} (hA : A.IsHermitian) :
    Antitone (fun i ↦ (hA.dualQuatEigenvalues i).fst) ∧
      ∃ U₀ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ]),
        A.quatDualFst =
          U₀ * Matrix.diagonal (fun i ↦ ((hA.dualQuatEigenvalues i).fst : ℍ[ℝ])) * U₀ᴴ := by
  obtain ⟨U, hU, hAU⟩ := hA.exists_unitary_eq_diagonal_dualQuatEigenvalues
  refine ⟨fun a b hab ↦ DualNumber.fst_mono (hA.dualQuatEigenvalues_antitone hab),
    U.quatDualFst, (mem_unitary_quatDual_iff U).mp hU |>.1, ?_⟩
  simpa using congrArg quatDualFst hAU
end DualHermitianSpectral

/-! ### 3. Qi–Luo Dual Quaternionic Singular Value Decomposition, Uniqueness, and Pseudoinverse -/
section DualQuatSVD
private lemma col_quatDualFst_eq_zero_of_gram_diag {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) (j : Fin n) (h₀ : ((Bᴴ * B) j j).re.fst = 0) :
    ∀ i : Fin m, B.quatDualFst i j = 0 := by
  have hfst : ((B.quatDualFstᴴ * B.quatDualFst) j j).re = 0 := by
    have h1 := congrArg QuaternionAlgebra.re (congr_fun₂ (quatDualFst_mul Bᴴ B) j j)
    rw [quatDualFst_conjTranspose] at h1
    rw [← h1, quatDualFst_apply, Quaternion.re_fst_dualNumberEquiv, h₀]
  have hdot : ((B.quatDualFstᴴ * B.quatDualFst) j j).re =
      ∑ i : Fin m, Quaternion.normSq (B.quatDualFst i j) := by
    have h2 : (B.quatDualFstᴴ * B.quatDualFst) j j =
        star (B.quatDualFst.col j) ⬝ᵥ B.quatDualFst.col j := by
      simp [Matrix.mul_apply, dotProduct, conjTranspose_apply, Matrix.col_apply]
    rw [h2, TauCeti.star_dotProduct_self_quaternion, Quaternion.re_coe]; rfl
  exact fun i ↦ Quaternion.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Quaternion.normSq_nonneg).mp
      (hdot.symm.trans hfst) i (Finset.mem_univ i))

private lemma gram_diag_nonneg_and_zero {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) (d : Fin n → ℝ[ε])
    (hB : Bᴴ * B = diagonal fun j ↦ (d j : ℍ[ℝ[ε]])) (j : Fin n) :
    0 ≤ (d j).fst ∧ ((d j).fst = 0 → d j = 0) := by
  have hjj : (Bᴴ * B) j j = (d j : ℍ[ℝ[ε]]) := by rw [hB, diagonal_apply_eq]
  have hfst_eq : (d j).fst = ∑ i : Fin m, Quaternion.normSq (B.quatDualFst i j) := by
    have h1 := congr_fun₂ (congrArg quatDualFst hB) j j
    rw [quatDualFst_mul, quatDualFst_conjTranspose, quatDualFst_diagonal, diagonal_apply_eq] at h1
    have hdot : (B.quatDualFstᴴ * B.quatDualFst) j j =
        ((∑ i : Fin m, Quaternion.normSq (B.quatDualFst i j) : ℝ) : ℍ[ℝ]) := by
      rw [show (B.quatDualFstᴴ * B.quatDualFst) j j =
        star (B.quatDualFst.col j) ⬝ᵥ B.quatDualFst.col j by
        simp [Matrix.mul_apply, dotProduct, conjTranspose_apply, Matrix.col_apply],
        TauCeti.star_dotProduct_self_quaternion]; rfl
    exact Quaternion.coe_inj.mp (h1.symm.trans hdot)
  refine ⟨hfst_eq ▸ Finset.sum_nonneg fun _ _ ↦ Quaternion.normSq_nonneg, fun h0 ↦ ?_⟩
  have hcol0 := col_quatDualFst_eq_zero_of_gram_diag B j (by rw [hjj, Quaternion.re_coe, h0])
  have hsnd0 : (d j).snd = 0 := by
    have h2 := congr_fun₂ (congrArg quatDualSnd hB) j j
    rw [quatDualSnd_mul, quatDualFst_conjTranspose, quatDualSnd_conjTranspose,
      quatDualSnd_diagonal, diagonal_apply_eq, Matrix.add_apply, Matrix.mul_apply,
      Matrix.mul_apply] at h2
    have hsum1 : ∑ i : Fin m, B.quatDualFstᴴ j i * B.quatDualSnd i j = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [conjTranspose_apply, hcol0 i, star_zero, zero_mul]
    have hsum2 : ∑ i : Fin m, B.quatDualSndᴴ j i * B.quatDualFst i j = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hcol0 i, mul_zero]
    rw [hsum1, hsum2, add_zero] at h2
    exact Quaternion.coe_inj.mp h2.symm
  exact TrivSqZeroExt.ext h0 hsnd0

private lemma eq_zero_of_appreciable_mul_eq_zero {c : ℝ[ε]} {q : ℍ[ℝ[ε]]}
    (hc : DualNumber.IsAppreciable c) (hmul : (c : ℍ[ℝ[ε]]) * q = 0) : q = 0 := by
  have hinv := congrArg (((Ring.inverse c : ℝ[ε]) : ℍ[ℝ[ε]]) * ·) hmul
  rw [mul_zero, ← mul_assoc, ← Quaternion.coe_mul,
    DualNumber.ringInverse_mul_of_isAppreciable hc, Quaternion.coe_one, one_mul] at hinv
  exact hinv

private lemma unitary_block_corner_mem {p r : ℕ} (hr : r ≤ p)
    {P₀ : Matrix (Fin p) (Fin p) ℍ[ℝ]} (hP₀ : P₀ ∈ unitary (Matrix (Fin p) (Fin p) ℍ[ℝ]))
    (h_tr : ∀ (i j : Fin p), (i : ℕ) < r → r ≤ (j : ℕ) → P₀ i j = 0)
    (h_bl : ∀ (i j : Fin p), r ≤ (i : ℕ) → (j : ℕ) < r → P₀ i j = 0) :
    (P₀.submatrix
      (fun a : Fin (p - r) ↦ (⟨r + a.val, by omega⟩ : Fin p))
      (fun b : Fin (p - r) ↦ (⟨r + b.val, by omega⟩ : Fin p))) ∈
        unitary (Matrix (Fin (p - r)) (Fin (p - r)) ℍ[ℝ]) := by
  let f : Fin (p - r) → Fin p := fun a ↦ ⟨r + a.val, by omega⟩
  have hf_inj : Function.Injective f := fun a b h ↦
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  have hnot_range (y : Fin p) (hy : y ∉ Set.range f) : (y : ℕ) < r := by
    by_contra hge
    exact hy ⟨⟨y.val - r, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
  exact submatrix_unitary_of_offDiag_zero hP₀ f hf_inj
    (fun y b hy ↦ h_tr y (f b) (hnot_range y hy) (by dsimp [f]; omega))
    (fun a y hy ↦ h_bl (f a) y (by dsimp [f]; omega) (hnot_range y hy))

/-- First-stage DQSVD reduction: given `B = A * V₁` with `Bᴴ * B = diag(d)` and `r` positive
standard-part eigenvalues, extract unitary `U₁` rotating `B` into block upper form `M = U₁ᴴ * B`. -/
private lemma exists_svd_block_reduction_quatDual {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    ∃ (U₁ : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) (V₁ : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]])
      (d : Fin n → ℝ[ε]) (r : ℕ) (hr_n : r ≤ n) (hr_m : r ≤ m) (s : Fin r → ℝ[ε]),
      U₁ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) ∧
      V₁ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) ∧
      Antitone d ∧
      (∀ j : Fin n, r ≤ (j : ℕ) → d j = 0) ∧
      (∀ a : Fin r, 0 < (d ⟨a.val, lt_of_lt_of_le a.isLt hr_n⟩).fst) ∧
      (∀ a : Fin r, DualNumber.IsAppreciable (s a)) ∧
      (∀ a : Fin r, s a ^ 2 = d ⟨a.val, lt_of_lt_of_le a.isLt hr_n⟩) ∧
      (∀ a : Fin r, s a = DualNumber.dualSqrt (d ⟨a.val, lt_of_lt_of_le a.isLt hr_n⟩)) ∧
      (∀ (i : Fin m) (a : Fin r), (U₁ᴴ * A * V₁) i ⟨a.val, lt_of_lt_of_le a.isLt hr_n⟩ =
        if (i : ℕ) = a.val then (s a : ℍ[ℝ[ε]]) else 0) ∧
      (∀ (i : Fin m) (j : Fin n), r ≤ (j : ℕ) → (U₁ᴴ * A * V₁).quatDualFst i j = 0) ∧
      (∀ (a : Fin r) (j : Fin n), r ≤ (j : ℕ) →
        (U₁ᴴ * A * V₁) ⟨a.val, lt_of_lt_of_le a.isLt hr_m⟩ j = 0) := by
  obtain ⟨V₁, d, hV₁, hd_anti, hAV₁⟩ :=
    (isHermitian_conjTranspose_mul_self A).exists_unitary_mul_diagonal_mul_conjTranspose_quatDual
  let B : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]] := A * V₁
  have hB_gram : Bᴴ * B = diagonal fun j ↦ (d j : ℍ[ℝ[ε]]) := by
    dsimp only [B]; rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A, hAV₁]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc V₁ᴴ V₁, unitary_conj_mul hV₁,
      Matrix.one_mul, Matrix.mul_one]
  have hd_prop (j : Fin n) := gram_diag_nonneg_and_zero B d hB_gram j
  classical
  let r : ℕ := (Finset.univ.filter fun j : Fin n ↦ 0 < (d j).fst).card
  have hr_le_n : r ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  have hpos_iff (j : Fin n) : 0 < (d j).fst ↔ (j : ℕ) < r :=
    antitone_pos_iff_lt_card (fun a b hab ↦ DualNumber.fst_mono (hd_anti hab)) j
  have hd_zero_of_ge (j : Fin n) (hj : r ≤ (j : ℕ)) : d j = 0 :=
    (hd_prop j).2 (le_antisymm (not_lt.mp fun hp ↦ Nat.not_lt.mpr hj ((hpos_iff j).mp hp))
      (hd_prop j).1)
  let s : Fin r → ℝ[ε] := fun a ↦ DualNumber.dualSqrt (d ⟨a.val, lt_of_lt_of_le a.isLt hr_le_n⟩)
  have hs_pos_fst (a : Fin r) : 0 < (d ⟨a.val, lt_of_lt_of_le a.isLt hr_le_n⟩).fst :=
    (hpos_iff ⟨a.val, lt_of_lt_of_le a.isLt hr_le_n⟩).mpr a.isLt
  have hs_app (a : Fin r) : DualNumber.IsAppreciable (s a) :=
    DualNumber.isAppreciable_dualSqrt_of_fst_pos (hs_pos_fst a)
  have hs_sq (a : Fin r) : s a ^ 2 = d ⟨a.val, lt_of_lt_of_le a.isLt hr_le_n⟩ :=
    DualNumber.sq_dualSqrt (hs_pos_fst a)
  let U_cols : Matrix (Fin m) (Fin r) ℍ[ℝ[ε]] := Matrix.of fun i a ↦
    B i ⟨a.val, lt_of_lt_of_le a.isLt hr_le_n⟩ * ((Ring.inverse (s a) : ℝ[ε]) : ℍ[ℝ[ε]])
  have hU_cols_orth : U_colsᴴ * U_cols = 1 := by
    refine Matrix.ext fun a b ↦ ?_
    let a' : Fin n := ⟨a.val, lt_of_lt_of_le a.isLt hr_le_n⟩
    let b' : Fin n := ⟨b.val, lt_of_lt_of_le b.isLt hr_le_n⟩
    let ca : ℍ[ℝ[ε]] := ((Ring.inverse (s a) : ℝ[ε]) : ℍ[ℝ[ε]])
    let cb : ℍ[ℝ[ε]] := ((Ring.inverse (s b) : ℝ[ε]) : ℍ[ℝ[ε]])
    have hterm (i : Fin m) : U_colsᴴ a i * U_cols i b = ca * (Bᴴ a' i * B i b') * cb := by
      dsimp only [U_cols, conjTranspose_apply, of_apply, a', b', ca, cb]
      rw [star_mul (B i ⟨a.val, lt_of_lt_of_le a.isLt hr_le_n⟩)
        ((Ring.inverse (s a) : ℝ[ε]) : ℍ[ℝ[ε]]), Quaternion.star_coe, mul_assoc, mul_assoc,
        mul_assoc]
    calc (U_colsᴴ * U_cols) a b
        = ca * (Bᴴ * B) a' b' * cb := by
            rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = (1 : Matrix (Fin r) (Fin r) ℍ[ℝ[ε]]) a b := by
            rw [hB_gram]
            by_cases hab : a = b
            · subst hab; dsimp only [ca, cb]
              rw [diagonal_apply_eq, Matrix.one_apply_eq, ← hs_sq a, sq, Quaternion.coe_mul,
                ← mul_assoc, ← Quaternion.coe_mul,
                DualNumber.ringInverse_mul_of_isAppreciable (hs_app a), Quaternion.coe_one,
                one_mul, ← Quaternion.coe_mul,
                DualNumber.mul_ringInverse_of_isAppreciable (hs_app a), Quaternion.coe_one]
            · have hab' : a' ≠ b' := fun h ↦
                hab (Fin.ext (by simpa [a', b'] using congrArg Fin.val h))
              rw [diagonal_apply_ne _ hab', Matrix.one_apply_ne hab, mul_zero, zero_mul]
  have hr_le_m : r ≤ m := by
    have h₀ : (quatDualFst U_cols)ᴴ * quatDualFst U_cols = 1 := by
      simpa using congrArg quatDualFst hU_cols_orth
    have h1 : 2 * r = ((quatDualFst U_cols)ᴴ * quatDualFst U_cols).quatToComplex.rank := by
      rw [h₀, quatToComplex_one, rank_one, Fintype.card_sum, Fintype.card_fin, two_mul]
    have h2 : ((quatDualFst U_cols)ᴴ * quatDualFst U_cols).quatToComplex.rank ≤ 2 * m := by
      rw [quatToComplex_mul]
      have hht := rank_le_card_height (quatDualFst U_cols).quatToComplex
      simp only [Fintype.card_sum, Fintype.card_fin, ← two_mul] at hht
      exact (rank_mul_le_right _ _).trans hht
    omega
  obtain ⟨U₁, hU₁, hU₁_col⟩ := exists_quatDualUnitary_ext_orthonormal hr_le_m hU_cols_orth
  let M : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]] := U₁ᴴ * B
  have hM_eq_prod : U₁ᴴ * A * V₁ = M := by simp only [M, B, Matrix.mul_assoc]
  have hM_gram : Mᴴ * M = diagonal fun j ↦ (d j : ℍ[ℝ[ε]]) := by
    dsimp only [M]; rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U₁ U₁ᴴ, unitary_mul_conj hU₁, Matrix.one_mul, hB_gram]
  have hB_col_lt (i : Fin m) (a : Fin r) :
      B i ⟨a.val, lt_of_lt_of_le a.isLt hr_le_n⟩ =
        U₁ i ⟨a.val, lt_of_lt_of_le a.isLt hr_le_m⟩ * (s a : ℍ[ℝ[ε]]) := by
    rw [hU₁_col i a]; dsimp only [U_cols, of_apply]
    rw [mul_assoc, ← Quaternion.coe_mul,
      DualNumber.ringInverse_mul_of_isAppreciable (hs_app a), Quaternion.coe_one, mul_one]
  have hM_left (i : Fin m) (a : Fin r) :
      M i ⟨a.val, a.isLt.trans_le hr_le_n⟩ = if (i : ℕ) = a.val then (s a : ℍ[ℝ[ε]]) else 0 := by
    calc M i ⟨a.val, a.isLt.trans_le hr_le_n⟩
        = ∑ k : Fin m, U₁ᴴ i k * (U₁ k ⟨a.val, a.isLt.trans_le hr_le_m⟩ * (s a : ℍ[ℝ[ε]])) := by
            dsimp only [M]; rw [Matrix.mul_apply]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [hB_col_lt k a]
      _ = (U₁ᴴ * U₁) i ⟨a.val, a.isLt.trans_le hr_le_m⟩ * (s a : ℍ[ℝ[ε]]) := by
            rw [Matrix.mul_apply, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
      _ = if (i : ℕ) = a.val then (s a : ℍ[ℝ[ε]]) else 0 := by
            rw [unitary_conj_mul hU₁, Matrix.one_apply]
            by_cases hia : (i : ℕ) = a.val
            · rw [ite_eq_left (Fin.ext hia), ite_eq_left hia, one_mul]
            · rw [ite_eq_right (fun e ↦ hia (congrArg Fin.val e)), ite_eq_right hia, zero_mul]
  have hM_fst_right (i : Fin m) (j : Fin n) (hj : r ≤ (j : ℕ)) : M.quatDualFst i j = 0 :=
    col_quatDualFst_eq_zero_of_gram_diag M j
      (by rw [hM_gram, diagonal_apply_eq, hd_zero_of_ge j hj]; rfl) i
  have hM_top_right (a : Fin r) (j : Fin n) (hj : r ≤ (j : ℕ)) :
      M ⟨a.val, a.isLt.trans_le hr_le_m⟩ j = 0 := by
    let a_n : Fin n := ⟨a.val, a.isLt.trans_le hr_le_n⟩
    let a_m : Fin m := ⟨a.val, a.isLt.trans_le hr_le_m⟩
    have horth : (Mᴴ * M) a_n j = 0 := by
      rw [hM_gram, diagonal_apply_ne _ fun e ↦ by have : (a : ℕ) = j := congrArg Fin.val e; omega]
    rw [Matrix.mul_apply, Finset.sum_eq_single a_m
      (fun k _ hka ↦ by
        rw [conjTranspose_apply, hM_left k a, ite_eq_right (fun e ↦ hka (Fin.ext e))]
        simp)
      (fun hm ↦ (hm (Finset.mem_univ _)).elim),
      conjTranspose_apply, hM_left a_m a, ite_eq_left rfl, Quaternion.star_coe] at horth
    exact eq_zero_of_appreciable_mul_eq_zero (hs_app a) horth
  exact ⟨U₁, V₁, d, r, hr_le_n, hr_le_m, s, hU₁, hV₁, hd_anti, hd_zero_of_ge, hs_pos_fst,
    hs_app, hs_sq, fun _ ↦ rfl, fun i a ↦ hM_eq_prod ▸ hM_left i a,
    fun i j hj ↦ hM_eq_prod ▸ hM_fst_right i j hj,
    fun a j hj ↦ hM_eq_prod ▸ hM_top_right a j hj⟩

/-- **Qi–Luo Dual Quaternionic Singular Value Decomposition (DQSVD)**: every rectangular
dual-quaternion matrix `A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]` factors as
`A = U * rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ[ε]])) * Vᴴ` with dual-quaternionic unitary matrices
`U` and `V` and an antitone lexicographically nonnegative singular value tuple
`σ : Fin (min m n) → ℝ[ε]`. -/
theorem exists_ordered_svd_quatDual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    ∃ (U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) (V : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]])
      (σ : Fin (min m n) → ℝ[ε]),
      U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) ∧
        V ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) ∧
        Antitone σ ∧ (∀ i, 0 ≤ σ i) ∧
        A = U * Matrix.rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ[ε]])) * Vᴴ := by
  obtain ⟨U₁, V₁, d, r, hr_le_n, hr_le_m, s, hU₁, hV₁, hd_anti, _, hs_pos_fst, _, _, hs_def,
    hM_left, hM_fst_right, hM_top_right⟩ := exists_svd_block_reduction_quatDual A
  let M : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]] := U₁ᴴ * A * V₁
  let M₂₂ := M.quatDualSnd.submatrix (fun x : Fin (m - r) ↦ ⟨r + x.val, by omega⟩)
    (fun y : Fin (n - r) ↦ ⟨r + y.val, by omega⟩)
  obtain ⟨U₂_sub, V₂_sub, τ, hU₂_sub, hV₂_sub, hτ_anti, hτ_nn, hM₂₂_svd⟩ :=
    exists_ordered_svd_quaternion M₂₂
  let e_m : Fin r ⊕ Fin (m - r) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr_le_m))
  let e_n : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr_le_n))
  let U₂_blk : Matrix (Fin r ⊕ Fin (m - r)) (Fin r ⊕ Fin (m - r)) ℍ[ℝ[ε]] :=
    fromBlocks 1 0 0 (quatDualMk U₂_sub 0)
  let V₂_blk : Matrix (Fin r ⊕ Fin (n - r)) (Fin r ⊕ Fin (n - r)) ℍ[ℝ[ε]] :=
    fromBlocks 1 0 0 (quatDualMk V₂_sub 0)
  let U₂ := reindex e_m e_m U₂_blk
  let V₂ := reindex e_n e_n V₂_blk
  have hU₂ : U₂ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) :=
    reindex_mem_unitary_any e_m <| fromBlocks_mem_unitary (one_mem _) <|
      (mem_unitary_quatDual_iff _).mpr ⟨by simpa using hU₂_sub, by simp⟩
  have hV₂ : V₂ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) :=
    reindex_mem_unitary_any e_n <| fromBlocks_mem_unitary (one_mem _) <|
      (mem_unitary_quatDual_iff _).mpr ⟨by simpa using hV₂_sub, by simp⟩
  let σ : Fin (min m n) → ℝ[ε] := fun i ↦
    if hi : (i : ℕ) < r then s ⟨i.val, hi⟩
    else inr (τ ⟨(i : ℕ) - r, lt_min
      (by have := (Nat.lt_min.mp i.isLt).1; omega)
      (by have := (Nat.lt_min.mp i.isLt).2; omega)⟩)
  have hσ_anti : Antitone σ := fun i j hij ↦ by
    dsimp only [σ]
    by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r
    · rw [dite_eq_left hi, dite_eq_left hj, hs_def, hs_def]
      exact DualNumber.dualSqrt_mono (hs_pos_fst ⟨j.val, hj⟩) (hd_anti (by simpa using hij))
    · rw [dite_eq_left hi, dite_eq_right hj]
      have hpos : 0 < (s ⟨i.val, hi⟩).fst := by
        rw [hs_def, DualNumber.dualSqrt_of_fst_pos (hs_pos_fst ⟨i.val, hi⟩)]
        exact Real.sqrt_pos.mpr (hs_pos_fst ⟨i.val, hi⟩)
      exact (DualNumber.lt_of_fst_lt (by simpa using hpos)).le
    · omega
    · rw [dite_eq_right hi, dite_eq_right hj, DualNumber.inr_le_inr_iff]
      exact hτ_anti (by change (i : ℕ) - r ≤ (j : ℕ) - r; omega)
  have hσ_nn (i : Fin (min m n)) : 0 ≤ σ i := by
    dsimp only [σ]; split_ifs with hi
    · rw [hs_def]; exact DualNumber.dualSqrt_nonneg _
    · exact DualNumber.inr_le_inr_iff.mpr (hτ_nn _)
  have hM_eq : M = U₂ * rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ[ε]])) * V₂ᴴ := by
    apply (reindex e_m.symm e_n.symm).injective
    have hU₂_re : reindex e_m.symm e_m.symm U₂ = U₂_blk := by simp [U₂]
    have hV₂_re : reindex e_n.symm e_n.symm V₂ᴴ = V₂_blkᴴ := by
      rw [← conjTranspose_reindex]; simp [V₂]
    conv_rhs =>
      rw [← reindex_mul_reindex' e_m.symm e_n.symm e_n.symm,
        ← reindex_mul_reindex' e_m.symm e_m.symm e_n.symm, hU₂_re, hV₂_re]
    let D_top : Matrix (Fin r) (Fin r) ℍ[ℝ[ε]] := diagonal fun a ↦ (s a : ℍ[ℝ[ε]])
    let D_bot : Matrix (Fin (m - r)) (Fin (n - r)) ℍ[ℝ] :=
      rectDiagonal (m - r) (n - r) fun k ↦ (τ k : ℍ[ℝ])
    have hex_inl (a : Fin r) : (e_m.symm.symm (Sum.inl a) : ℕ) = a.val := by simp [e_m]
    have hey_inl (b : Fin r) : (e_n.symm.symm (Sum.inl b) : ℕ) = b.val := by simp [e_n]
    have hex_inr (a : Fin (m - r)) : (e_m.symm.symm (Sum.inr a) : ℕ) = r + a.val := by simp [e_m]
    have hey_inr (b : Fin (n - r)) : (e_n.symm.symm (Sum.inr b) : ℕ) = r + b.val := by simp [e_n]
    have hrect_re : reindex e_m.symm e_n.symm (rectDiagonal m n fun i ↦ (σ i : ℍ[ℝ[ε]])) =
        fromBlocks D_top 0 0 (quatDualMk 0 D_bot) := by
      refine Matrix.ext fun x y ↦ ?_
      rcases x with a | a <;> rcases y with b | b
      · simp only [reindex_apply, submatrix_apply, fromBlocks_apply₁₁, D_top]
        by_cases hab : a = b
        · subst hab
          have heq_idx : (e_m.symm.symm (Sum.inl a) : ℕ) = (e_n.symm.symm (Sum.inl a) : ℕ) :=
            (hex_inl a).trans (hey_inl a).symm
          have hlt_idx : (e_m.symm.symm (Sum.inl a) : ℕ) < min m n := by
            rw [hex_inl]; exact lt_min (a.isLt.trans_le hr_le_m) (a.isLt.trans_le hr_le_n)
          rw [diagonal_apply_eq, rectDiagonal_apply_same m n _ _ _ heq_idx hlt_idx]
          dsimp only [σ]
          rw [dite_eq_left (by rw [hex_inl]; exact a.isLt)]
          exact congrArg (fun t ↦ (s t : ℍ[ℝ[ε]])) (Fin.ext (hex_inl a))
        · rw [diagonal_apply_ne _ hab, rectDiagonal_apply_ne m n _
            (by rw [hex_inl, hey_inl]; exact Fin.val_ne_of_ne hab)]
      · simp only [reindex_apply, submatrix_apply, fromBlocks_apply₁₂, Matrix.zero_apply]
        exact rectDiagonal_apply_ne m n _ (by rw [hex_inl, hey_inr]; omega)
      · simp only [reindex_apply, submatrix_apply, fromBlocks_apply₂₁, Matrix.zero_apply]
        exact rectDiagonal_apply_ne m n _ (by rw [hex_inr, hey_inl]; omega)
      · simp only [reindex_apply, submatrix_apply, fromBlocks_apply₂₂]
        have hex := hex_inr a; have hey := hey_inr b
        by_cases hab : a.val = b.val
        · have hmin_sub : a.val < min (m - r) (n - r) := lt_min a.isLt (hab ▸ b.isLt)
          have hmin : r + a.val < min m n := lt_min (by omega) (by omega)
          have heq_idx : (e_m.symm.symm (Sum.inr a) : ℕ) = (e_n.symm.symm (Sum.inr b) : ℕ) := by
            rw [hex, hey, hab]
          have hlt_idx : (e_m.symm.symm (Sum.inr a) : ℕ) < min m n := by rw [hex]; exact hmin
          rw [rectDiagonal_apply_same m n _ _ _ heq_idx hlt_idx]
          have hσ_val :
              σ ⟨e_m.symm.symm (Sum.inr a), hlt_idx⟩ = inr (τ ⟨a.val, hmin_sub⟩) := by
            dsimp only [σ]
            rw [dite_eq_right (by rw [hex]; omega)]
            congr 2; ext; change (e_m.symm.symm (Sum.inr a) : ℕ) - r = a.val; rw [hex]; omega
          rw [hσ_val]
          apply Quaternion.dualNumberEquiv.injective
          refine TrivSqZeroExt.ext ?_ ?_
          · have h1 := congr_fun₂ (quatDualFst_quatDualMk
              (0 : Matrix (Fin (m - r)) (Fin (n - r)) ℍ[ℝ]) D_bot) a b
            rw [quatDualFst_apply, Matrix.zero_apply] at h1
            rw [fst_dualNumberEquiv_coe, fst_inr, Quaternion.coe_zero, ← h1]
          · have h2 := congr_fun₂ (quatDualSnd_quatDualMk
              (0 : Matrix (Fin (m - r)) (Fin (n - r)) ℍ[ℝ]) D_bot) a b
            rw [quatDualSnd_apply] at h2
            dsimp only [D_bot] at h2
            rw [snd_dualNumberEquiv_coe, snd_inr, h2,
              rectDiagonal_apply_same (m - r) (n - r) _ a b hab hmin_sub]
        · rw [rectDiagonal_apply_ne m n _ (by rw [hex, hey]; omega)]
          exact (quatDual_apply_eq_iff (A := (0 : Matrix (Fin 1) (Fin 1) ℍ[ℝ[ε]]))
            (B := quatDualMk 0 D_bot) (i₁ := 0) (j₁ := 0)).mpr
            ⟨by rw [quatDualFst_zero, Matrix.zero_apply, quatDualFst_quatDualMk,
                Matrix.zero_apply],
             by rw [quatDualSnd_zero, Matrix.zero_apply, quatDualSnd_quatDualMk]
                exact (rectDiagonal_apply_ne (m - r) (n - r) _ hab).symm⟩
    have hM_re : reindex e_m.symm e_n.symm M = fromBlocks D_top 0 0 (quatDualMk 0 M₂₂) := by
      refine Matrix.ext fun x y ↦ ?_
      rcases x with a | a <;> rcases y with b | b
      · have hex : e_m.symm.symm (Sum.inl a) = ⟨a.val, lt_of_lt_of_le a.isLt hr_le_m⟩ :=
          Fin.ext (hex_inl a)
        have hey : e_n.symm.symm (Sum.inl b) = ⟨b.val, lt_of_lt_of_le b.isLt hr_le_n⟩ :=
          Fin.ext (hey_inl b)
        simp only [reindex_apply, submatrix_apply, fromBlocks_apply₁₁, D_top]
        rw [hex, hey]; dsimp only [M]; rw [hM_left]
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab, Fin.val_ne_of_ne hab]
      · simp only [reindex_apply, submatrix_apply, fromBlocks_apply₁₂, Matrix.zero_apply]
        rw [show e_m.symm.symm (Sum.inl a) = ⟨a.val, lt_of_lt_of_le a.isLt hr_le_m⟩ from
          Fin.ext (hex_inl a)]
        exact hM_top_right a (e_n.symm.symm (Sum.inr b)) (by rw [hey_inr]; omega)
      · simp only [reindex_apply, submatrix_apply, fromBlocks_apply₂₁, Matrix.zero_apply]
        rw [show e_n.symm.symm (Sum.inl b) = ⟨b.val, lt_of_lt_of_le b.isLt hr_le_n⟩ from
            Fin.ext (hey_inl b)]
        dsimp only [M]; rw [hM_left _ b, ite_eq_right (by rw [hex_inr]; omega)]
      · have hex : e_m.symm.symm (Sum.inr a) = ⟨r + a.val, by omega⟩ := Fin.ext (hex_inr a)
        have hey : e_n.symm.symm (Sum.inr b) = ⟨r + b.val, by omega⟩ := Fin.ext (hey_inr b)
        simp only [reindex_apply, submatrix_apply, fromBlocks_apply₂₂]; rw [hex, hey]
        exact (quatDual_apply_eq_iff (A := M) (B := quatDualMk 0 M₂₂)).mpr
          ⟨by rw [quatDualFst_quatDualMk, Matrix.zero_apply, hM_fst_right _ _ (by dsimp; omega)],
           by rw [quatDualSnd_quatDualMk]; rfl⟩
    rw [hM_re, hrect_re]; dsimp only [U₂_blk, V₂_blk, D_bot]
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [quatDualMk_conjTranspose, conjTranspose_zero, conjTranspose_one, quatDualMk_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [hM₂₂_svd]
  refine ⟨U₁ * U₂, V₁ * V₂, σ, mul_mem hU₁ hU₂, mul_mem hV₁ hV₂, hσ_anti, hσ_nn, ?_⟩
  have hAM : A = U₁ * M * V₁ᴴ := by
    simp only [M, Matrix.mul_assoc, ← Matrix.mul_assoc U₁ U₁ᴴ, unitary_mul_conj hU₁,
      Matrix.one_mul, unitary_mul_conj hV₁, Matrix.mul_one]
  rw [hAM, hM_eq]; simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- **Uniqueness of dual-quaternionic singular values**. -/
theorem eq_of_ordered_svd_quatDual {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]}
    {U₁ U₂ : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} {V₁ V₂ : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]}
    {σ₁ σ₂ : Fin (min m n) → ℝ[ε]}
    (hU₁ : U₁ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]))
    (hU₂ : U₂ ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]))
    (hV₁ : V₁ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]))
    (hV₂ : V₂ ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]))
    (hσ₁_anti : Antitone σ₁) (hσ₂_anti : Antitone σ₂)
    (hσ₁_nn : ∀ i, 0 ≤ σ₁ i) (hσ₂_nn : ∀ i, 0 ≤ σ₂ i)
    (hA₁ : A = U₁ * Matrix.rectDiagonal m n (fun i ↦ (σ₁ i : ℍ[ℝ[ε]])) * V₁ᴴ)
    (hA₂ : A = U₂ * Matrix.rectDiagonal m n (fun i ↦ (σ₂ i : ℍ[ℝ[ε]])) * V₂ᴴ) :
    σ₁ = σ₂ := by
  let g₁ (j : Fin n) : ℝ[ε] := if hj : (j : ℕ) < m then σ₁ ⟨j, lt_min hj j.isLt⟩ ^ 2 else 0
  let g₂ (j : Fin n) : ℝ[ε] := if hj : (j : ℕ) < m then σ₂ ⟨j, lt_min hj j.isLt⟩ ^ 2 else 0
  have hg_anti {σ : Fin (min m n) → ℝ[ε]} (hanti : Antitone σ) (hnn : ∀ i, 0 ≤ σ i) :
      Antitone fun j : Fin n ↦ if hj : (j : ℕ) < m then σ ⟨j, lt_min hj j.isLt⟩ ^ 2 else 0 :=
    fun j₁ j₂ hj ↦ by
      dsimp only
      by_cases h₁ : (j₁ : ℕ) < m <;> by_cases h₂ : (j₂ : ℕ) < m
      · rw [dite_eq_left h₁, dite_eq_left h₂]
        exact DualNumber.sq_le_sq_of_nonneg (hnn _) (hanti (by simpa using hj))
      · rw [dite_eq_left h₁, dite_eq_right h₂]; exact DualNumber.sq_nonneg _
      · exact (h₁ (lt_of_le_of_lt hj h₂)).elim
      · rw [dite_eq_right h₁, dite_eq_right h₂]
  have hgram {U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} {V : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]}
      {σ : Fin (min m n) → ℝ[ε]} (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]))
      (hA : A = U * rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ[ε]])) * Vᴴ) :
      Aᴴ * A = V * diagonal (fun j : Fin n ↦
        ((if hj : (j : ℕ) < m then σ ⟨j, lt_min hj j.isLt⟩ ^ 2 else 0 : ℝ[ε]) : ℍ[ℝ[ε]])) *
        Vᴴ := by
    rw [hA, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, unitary_conj_mul hU, Matrix.one_mul,
      ← Matrix.mul_assoc (rectDiagonal m n _)ᴴ, conjTranspose_rectDiagonal_quatDual_mul_self]
    congr 2; refine congrArg diagonal (funext fun j ↦ ?_); split_ifs <;> simp
  have hg_eq : g₁ = g₂ :=
    eq_of_unitary_diagonal_quatDual hV₁ hV₂ (hg_anti hσ₁_anti hσ₁_nn) (hg_anti hσ₂_anti hσ₂_nn)
      ((hgram hU₁ hA₁).symm.trans (hgram hU₂ hA₂))
  have hsq_eq (i : Fin (min m n)) : σ₁ i ^ 2 = σ₂ i ^ 2 := by
    have hi_m : (i : ℕ) < m := (Nat.lt_min.mp i.isLt).1
    have hi_n : (i : ℕ) < n := (Nat.lt_min.mp i.isLt).2
    simpa [g₁, g₂, hi_m] using congrFun hg_eq ⟨i.val, hi_n⟩
  have hfst_nn₁ (i : Fin (min m n)) : 0 ≤ (σ₁ i).fst := by
    simpa using DualNumber.fst_mono (hσ₁_nn i)
  have hfst_nn₂ (i : Fin (min m n)) : 0 ≤ (σ₂ i).fst := by
    simpa using DualNumber.fst_mono (hσ₂_nn i)
  have hfst_eq (i : Fin (min m n)) : (σ₁ i).fst = (σ₂ i).fst := by
    have hsq : (σ₁ i).fst ^ 2 = (σ₂ i).fst ^ 2 := by
      simpa [sq] using congrArg TrivSqZeroExt.fst (hsq_eq i)
    nlinarith [hfst_nn₁ i, hfst_nn₂ i]
  have happ_eq (i : Fin (min m n)) (happ : DualNumber.IsAppreciable (σ₁ i)) : σ₁ i = σ₂ i := by
    have happ₂ : DualNumber.IsAppreciable (σ₂ i) := by
      rw [DualNumber.isAppreciable_iff, ← hfst_eq i]; exact happ.fst_ne_zero
    calc σ₁ i = DualNumber.dualAbs (σ₁ i) := (DualNumber.dualAbs_eq_self.mp (hσ₁_nn i)).symm
      _ = DualNumber.dualSqrt (σ₁ i ^ 2) := (DualNumber.dualSqrt_sq_eq_dualAbs happ).symm
      _ = DualNumber.dualSqrt (σ₂ i ^ 2) := by rw [hsq_eq i]
      _ = DualNumber.dualAbs (σ₂ i) := DualNumber.dualSqrt_sq_eq_dualAbs happ₂
      _ = σ₂ i := DualNumber.dualAbs_eq_self.mp (hσ₂_nn i)
  classical
  let r : ℕ := (Finset.univ.filter fun i : Fin (min m n) ↦ 0 < (σ₁ i).fst).card
  have hr_min : r ≤ min m n := (Finset.card_filter_le _ _).trans (by simp)
  have hr_m : r ≤ m := hr_min.trans (min_le_left m n)
  have hr_n : r ≤ n := hr_min.trans (min_le_right m n)
  have hpos_iff₁ (i : Fin (min m n)) : 0 < (σ₁ i).fst ↔ (i : ℕ) < r :=
    antitone_pos_iff_lt_card (fun a b hab ↦ DualNumber.fst_mono (hσ₁_anti hab)) i
  have hfst_zero₁ (i : Fin (min m n)) (hi : r ≤ (i : ℕ)) : (σ₁ i).fst = 0 :=
    le_antisymm (not_lt.mp fun hp ↦ Nat.not_lt.mpr hi ((hpos_iff₁ i).mp hp)) (hfst_nn₁ i)
  have hfst_zero₂ (i : Fin (min m n)) (hi : r ≤ (i : ℕ)) : (σ₂ i).fst = 0 := by
    rw [← hfst_eq i]; exact hfst_zero₁ i hi
  let P : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]] := U₁ᴴ * U₂
  let Q : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]] := V₁ᴴ * V₂
  have hP := mul_mem (conjTranspose_mem_unitary' hU₁) hU₂
  have hQ := mul_mem (conjTranspose_mem_unitary' hV₁) hV₂
  let D₁ := rectDiagonal m n fun i ↦ (σ₁ i : ℍ[ℝ[ε]])
  let D₂ := rectDiagonal m n fun i ↦ (σ₂ i : ℍ[ℝ[ε]])
  have hinter : D₁ * Q = P * D₂ := calc
    D₁ * Q = U₁ᴴ * (U₁ * D₁ * V₁ᴴ) * V₂ := by
          simp only [Q, Matrix.mul_assoc, ← Matrix.mul_assoc U₁ᴴ U₁, unitary_conj_mul hU₁,
            Matrix.one_mul]
    _ = U₁ᴴ * (U₂ * D₂ * V₂ᴴ) * V₂ := by rw [← hA₁, hA₂]
    _ = P * D₂ := by simp only [P, Matrix.mul_assoc, unitary_conj_mul hV₂, Matrix.mul_one]
  let P₀ := P.quatDualFst; let Q₀ := Q.quatDualFst
  have hP₀ := (mem_unitary_quatDual_iff P).mp hP |>.1
  have hQ₀ := (mem_unitary_quatDual_iff Q).mp hQ |>.1
  have hfst_inter : rectDiagonal m n (fun i ↦ ((σ₁ i).fst : ℍ[ℝ])) * Q₀ =
      P₀ * rectDiagonal m n (fun i ↦ ((σ₂ i).fst : ℍ[ℝ])) := by
    simpa [D₁, D₂, P₀, Q₀] using congrArg quatDualFst hinter
  have hfst_inter_adj : rectDiagonal n m (fun i ↦ ((σ₁ i).fst : ℍ[ℝ])) * P₀ =
      Q₀ * rectDiagonal n m (fun i ↦ ((σ₂ i).fst : ℍ[ℝ])) := by
    have hadj := congrArg conjTranspose hfst_inter
    rw [conjTranspose_mul, conjTranspose_mul, rectDiagonal_conjTranspose,
      rectDiagonal_conjTranspose,
      show star (fun i : Fin (min m n) ↦ ((σ₁ i).fst : ℍ[ℝ])) = fun i ↦ ((σ₁ i).fst : ℍ[ℝ]) from
        funext fun _ ↦ Quaternion.star_coe _,
      show star (fun i : Fin (min m n) ↦ ((σ₂ i).fst : ℍ[ℝ])) = fun i ↦ ((σ₂ i).fst : ℍ[ℝ]) from
        funext fun _ ↦ Quaternion.star_coe _] at hadj
    have hmul := congrArg (fun X ↦ Q₀ * X * P₀) hadj
    simp only [Matrix.mul_assoc] at hmul
    rw [← Matrix.mul_assoc Q₀ Q₀ᴴ, unitary_mul_conj hQ₀, Matrix.one_mul,
      unitary_conj_mul hP₀, Matrix.mul_one] at hmul
    exact hmul
  have hD₀_row_zero {p q : ℕ} (σf : Fin (min m n) → ℝ)
      (hz : ∀ i : Fin (min m n), r ≤ (i : ℕ) → σf i = 0)
      (Y : Matrix (Fin q) (Fin q) ℍ[ℝ]) (i : Fin p) (j : Fin q) (hi : r ≤ (i : ℕ)) :
      (rectDiagonal p q (fun k : Fin (min m n) ↦ (σf k : ℍ[ℝ])) * Y) i j = 0 := by
    rw [rectDiagonal_mul_apply]; split_ifs with h
    · rw [hz ⟨i.val, h.2⟩ hi, Quaternion.coe_zero, zero_mul]
    · rfl
  have hD₀_col_zero {p q : ℕ} (σf : Fin (min m n) → ℝ)
      (hz : ∀ i : Fin (min m n), r ≤ (i : ℕ) → σf i = 0)
      (X : Matrix (Fin p) (Fin p) ℍ[ℝ]) (i : Fin p) (j : Fin q) (hj : r ≤ (j : ℕ)) :
      (X * rectDiagonal p q (fun k : Fin (min m n) ↦ (σf k : ℍ[ℝ]))) i j = 0 := by
    rw [mul_rectDiagonal_apply]; split_ifs with h
    · rw [hz ⟨j.val, h.2⟩ hj, Quaternion.coe_zero, mul_zero]
    · rfl
  have hoff_tr {p q : ℕ} (hp : r ≤ p) {X : Matrix (Fin p) (Fin p) ℍ[ℝ]}
      {Y : Matrix (Fin q) (Fin q) ℍ[ℝ]}
      (hinter0 : rectDiagonal p q (fun i ↦ ((σ₁ i).fst : ℍ[ℝ])) * Y =
        X * rectDiagonal p q (fun i ↦ ((σ₂ i).fst : ℍ[ℝ])))
      (i j : Fin q) (hi : (i : ℕ) < r) (hj : r ≤ (j : ℕ)) : Y i j = 0 := by
    have hi_min : (i : ℕ) < min m n := lt_of_lt_of_le hi hr_min
    have hlhs := congr_fun₂ hinter0 ⟨i.val, lt_of_lt_of_le hi hp⟩ j
    rw [hD₀_col_zero _ hfst_zero₂ X _ j hj, rectDiagonal_mul_apply,
      dite_eq_left ⟨i.isLt, hi_min⟩, Quaternion.coe_mul_eq_smul] at hlhs
    exact (smul_eq_zero.mp hlhs).resolve_left ((hpos_iff₁ ⟨i.val, hi_min⟩).mpr hi).ne'
  have hoff_bl {p q : ℕ} (hq : r ≤ q) {X : Matrix (Fin p) (Fin p) ℍ[ℝ]}
      {Y : Matrix (Fin q) (Fin q) ℍ[ℝ]}
      (hinter0 : rectDiagonal p q (fun i ↦ ((σ₁ i).fst : ℍ[ℝ])) * Y =
        X * rectDiagonal p q (fun i ↦ ((σ₂ i).fst : ℍ[ℝ])))
      (i j : Fin p) (hi : r ≤ (i : ℕ)) (hj : (j : ℕ) < r) : X i j = 0 := by
    have hj_min : (j : ℕ) < min m n := lt_of_lt_of_le hj hr_min
    have hrhs := congr_fun₂ hinter0 i ⟨j.val, lt_of_lt_of_le hj hq⟩
    rw [hD₀_row_zero _ hfst_zero₁ Y i _ hi, mul_rectDiagonal_apply,
      dite_eq_left ⟨j.isLt, hj_min⟩, ← coe_quat_comm, Quaternion.coe_mul_eq_smul] at hrhs
    have hpos₂ : 0 < (σ₂ ⟨j.val, hj_min⟩).fst := by
      rw [← hfst_eq]; exact (hpos_iff₁ ⟨j.val, hj_min⟩).mpr hj
    exact (smul_eq_zero.mp hrhs.symm).resolve_left hpos₂.ne'
  let P₂₂ : Matrix (Fin (m - r)) (Fin (m - r)) ℍ[ℝ] :=
    P₀.submatrix (fun a ↦ ⟨r + a.val, by omega⟩) (fun b ↦ ⟨r + b.val, by omega⟩)
  let Q₂₂ : Matrix (Fin (n - r)) (Fin (n - r)) ℍ[ℝ] :=
    Q₀.submatrix (fun a ↦ ⟨r + a.val, by omega⟩) (fun b ↦ ⟨r + b.val, by omega⟩)
  have hP₂₂ : P₂₂ ∈ unitary (Matrix (Fin (m - r)) (Fin (m - r)) ℍ[ℝ]) :=
    unitary_block_corner_mem hr_m hP₀ (hoff_tr hr_n hfst_inter_adj) (hoff_bl hr_n hfst_inter)
  have hQ₂₂ : Q₂₂ ∈ unitary (Matrix (Fin (n - r)) (Fin (n - r)) ℍ[ℝ]) :=
    unitary_block_corner_mem hr_n hQ₀ (hoff_tr hr_m hfst_inter) (hoff_bl hr_m hfst_inter_adj)
  have hshift_idx (k : Fin (min (m - r) (n - r))) : r + k.val < min m n := by
    have := Nat.lt_min.mp k.isLt; exact lt_min (by omega) (by omega)
  let τ₁ : Fin (min (m - r) (n - r)) → ℝ := fun k ↦ (σ₁ ⟨r + k.val, hshift_idx k⟩).snd
  let τ₂ : Fin (min (m - r) (n - r)) → ℝ := fun k ↦ (σ₂ ⟨r + k.val, hshift_idx k⟩).snd
  have hτ_prop {σ : Fin (min m n) → ℝ[ε]} (hanti : Antitone σ) (hnn : ∀ i, 0 ≤ σ i)
      (hz : ∀ i : Fin (min m n), r ≤ (i : ℕ) → (σ i).fst = 0) :
      Antitone (fun k : Fin (min (m - r) (n - r)) ↦ (σ ⟨r + k.val, hshift_idx k⟩).snd) ∧
        ∀ k : Fin (min (m - r) (n - r)), 0 ≤ (σ ⟨r + k.val, hshift_idx k⟩).snd :=
    ⟨fun a b hab ↦ (DualNumber.le_def.mp (hanti (show (⟨r + a.val, _⟩ : Fin _) ≤ ⟨r + b.val, _⟩
      from Nat.add_le_add_left hab r))).resolve_left
        (by rw [hz _ (by dsimp; omega), hz _ (by dsimp; omega)]; exact lt_irrefl _) |>.2,
     fun k ↦ (DualNumber.nonneg_iff.mp (hnn ⟨r + k.val, hshift_idx k⟩)).resolve_left
        (by rw [hz _ (by dsimp; omega)]; exact lt_irrefl _) |>.2⟩
  have hsnd_bot : rectDiagonal (m - r) (n - r) (fun k ↦ (τ₁ k : ℍ[ℝ])) * Q₂₂ =
      P₂₂ * rectDiagonal (m - r) (n - r) (fun k ↦ (τ₂ k : ℍ[ℝ])) := by
    refine Matrix.ext fun a b ↦ ?_
    let ia : Fin m := ⟨r + a.val, by omega⟩
    let jb : Fin n := ⟨r + b.val, by omega⟩
    have hsnd := congr_fun₂ (congrArg quatDualSnd hinter) ia jb
    simp only [D₁, D₂, quatDualSnd_mul, quatDualFst_rectDiagonal, quatDualSnd_rectDiagonal,
      Matrix.add_apply] at hsnd
    rw [hD₀_row_zero _ hfst_zero₁ Q.quatDualSnd ia jb (by dsimp [ia]; omega), zero_add,
      hD₀_col_zero _ hfst_zero₂ P.quatDualSnd ia jb (by dsimp [jb]; omega), add_zero] at hsnd
    have hlhs : (rectDiagonal m n (fun i ↦ ((σ₁ i).snd : ℍ[ℝ])) * Q₀) ia jb =
        (rectDiagonal (m - r) (n - r) (fun k ↦ (τ₁ k : ℍ[ℝ])) * Q₂₂) a b := by
      rw [rectDiagonal_mul_apply, rectDiagonal_mul_apply]
      by_cases h : (a : ℕ) < n - r ∧ (a : ℕ) < min (m - r) (n - r)
      · rw [dite_eq_left (by dsimp [ia]; exact ⟨by omega, lt_min (by omega) (by omega)⟩),
          dite_eq_left h]; rfl
      · rw [dite_eq_right (fun ⟨h1, h2⟩ ↦ h ⟨by dsimp [ia] at h1; omega,
          lt_min a.isLt (by dsimp [ia] at h2; omega)⟩), dite_eq_right h]
    have hrhs : (P₀ * rectDiagonal m n (fun i ↦ ((σ₂ i).snd : ℍ[ℝ]))) ia jb =
        (P₂₂ * rectDiagonal (m - r) (n - r) (fun k ↦ (τ₂ k : ℍ[ℝ]))) a b := by
      rw [mul_rectDiagonal_apply, mul_rectDiagonal_apply]
      by_cases h : (b : ℕ) < m - r ∧ (b : ℕ) < min (m - r) (n - r)
      · rw [dite_eq_left (by dsimp [jb]; exact ⟨by omega, lt_min (by omega) (by omega)⟩),
          dite_eq_left h]; rfl
      · rw [dite_eq_right (fun ⟨h1, h2⟩ ↦ h ⟨by dsimp [jb] at h1; omega,
          lt_min (by dsimp [jb] at h2; omega) b.isLt⟩), dite_eq_right h]
    exact hlhs.symm.trans (hsnd.trans hrhs)
  have hτ_eq : τ₁ = τ₂ := by
    let H_bot := rectDiagonal (m - r) (n - r) (fun k ↦ (τ₁ k : ℍ[ℝ]))
    have hSVD₁ : H_bot =
        (1 : Matrix (Fin (m - r)) (Fin (m - r)) ℍ[ℝ]) * H_bot *
          (1 : Matrix (Fin (n - r)) (Fin (n - r)) ℍ[ℝ])ᴴ := by simp
    have hSVD₂ : H_bot = P₂₂ * rectDiagonal (m - r) (n - r) (fun k ↦ (τ₂ k : ℍ[ℝ])) * Q₂₂ᴴ := by
      calc H_bot = H_bot * (Q₂₂ * Q₂₂ᴴ) := by rw [unitary_mul_conj hQ₂₂, Matrix.mul_one]
        _ = P₂₂ * rectDiagonal (m - r) (n - r) (fun k ↦ (τ₂ k : ℍ[ℝ])) * Q₂₂ᴴ := by
              rw [← Matrix.mul_assoc, hsnd_bot]
    have hτ₁ := hτ_prop hσ₁_anti hσ₁_nn hfst_zero₁
    have hτ₂ := hτ_prop hσ₂_anti hσ₂_nn hfst_zero₂
    funext k
    exact (quatSingularValue_eq_of_ordered_svd (one_mem _) (one_mem _)
        hτ₁.1 hτ₁.2 hSVD₁ k).symm.trans
      (quatSingularValue_eq_of_ordered_svd hP₂₂ hQ₂₂ hτ₂.1 hτ₂.2 hSVD₂ k)
  funext i; by_cases hi : (i : ℕ) < r
  · exact happ_eq i (DualNumber.isAppreciable_iff.mpr ((hpos_iff₁ i).mpr hi).ne')
  · refine TrivSqZeroExt.ext (hfst_eq i) ?_
    let k : Fin (min (m - r) (n - r)) :=
      ⟨(i : ℕ) - r, by have := Nat.lt_min.mp i.isLt; exact lt_min (by omega) (by omega)⟩
    have hrk : (⟨r + k.val, hshift_idx k⟩ : Fin (min m n)) = i := by ext; dsimp [k]; omega
    simpa [τ₁, τ₂, hrk] using congrFun hτ_eq k

/-- Canonical antitone nonnegative `ℝ[ε]`-valued singular value tuple of `A`. -/
@[expose] noncomputable def dualQuatSingularValue {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) : Fin (min m n) → ℝ[ε] :=
  (exists_ordered_svd_quatDual A).choose_spec.choose_spec.choose

/-- Definitional formula for `Matrix.dualQuatSingularValue`. -/
theorem dualQuatSingularValue_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    A.dualQuatSingularValue =
      (exists_ordered_svd_quatDual A).choose_spec.choose_spec.choose := rfl

/-- `Matrix.dualQuatSingularValue A` is lexicographically antitone. -/
theorem dualQuatSingularValue_antitone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    Antitone A.dualQuatSingularValue :=
  (exists_ordered_svd_quatDual A).choose_spec.choose_spec.choose_spec.2.2.1

/-- Every dual-quaternionic singular value of `A` is lexicographically nonnegative. -/
theorem dualQuatSingularValue_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]])
    (i : Fin (min m n)) : 0 ≤ A.dualQuatSingularValue i :=
  (exists_ordered_svd_quatDual A).choose_spec.choose_spec.choose_spec.2.2.2.1 i

/-- Ordered DQSVD with canonical singular value tuple `dualQuatSingularValue`. -/
theorem exists_unitary_eq_rectDiagonal_dualQuatSingularValue {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    ∃ (U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) (V : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]),
      U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]) ∧
        V ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]) ∧
        A = U * Matrix.rectDiagonal m n (fun i ↦ (A.dualQuatSingularValue i : ℍ[ℝ[ε]])) * Vᴴ := by
  let h := exists_ordered_svd_quatDual A
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.choose_spec.2.2.2.2⟩

/-- Any ordered DQSVD of `A` has singular value tuple equal to `A.dualQuatSingularValue`. -/
theorem dualQuatSingularValue_eq_of_ordered_svd {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]}
    {U : Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]} {V : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]}
    {σ : Fin (min m n) → ℝ[ε]}
    (hU : U ∈ unitary (Matrix (Fin m) (Fin m) ℍ[ℝ[ε]]))
    (hV : V ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]))
    (hanti : Antitone σ) (hnn : ∀ i, 0 ≤ σ i)
    (hA : A = U * Matrix.rectDiagonal m n (fun i ↦ (σ i : ℍ[ℝ[ε]])) * Vᴴ) :
    A.dualQuatSingularValue = σ := by
  obtain ⟨U₀, V₀, hU₀, hV₀, hA₀⟩ := exists_unitary_eq_rectDiagonal_dualQuatSingularValue A
  exact eq_of_ordered_svd_quatDual hU₀ hU hV₀ hV A.dualQuatSingularValue_antitone hanti
    A.dualQuatSingularValue_nonneg hnn hA₀ hA

/-- Standard part `(A.dualQuatSingularValue i).fst` equals `A.quatDualFst.quatSingularValue i`. -/
theorem fst_dualQuatSingularValue_eq_quatSingularValue {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) (i : Fin (min m n)) :
    (A.dualQuatSingularValue i).fst = A.quatDualFst.quatSingularValue i.val := by
  obtain ⟨U, V, hU, hV, hA⟩ := exists_unitary_eq_rectDiagonal_dualQuatSingularValue A
  have hU₀ := (mem_unitary_quatDual_iff U).mp hU |>.1
  have hV₀ := (mem_unitary_quatDual_iff V).mp hV |>.1
  have hA₀ : A.quatDualFst = U.quatDualFst *
      rectDiagonal m n (fun j ↦ ((A.dualQuatSingularValue j).fst : ℍ[ℝ])) * V.quatDualFstᴴ := by
    simpa using congrArg quatDualFst hA
  exact (quatSingularValue_eq_of_ordered_svd hU₀ hV₀
    (fun a b hab ↦ DualNumber.fst_mono (A.dualQuatSingularValue_antitone hab))
    (fun a ↦ by simpa using DualNumber.fst_mono (A.dualQuatSingularValue_nonneg a))
    hA₀ i).symm

/-- Every dual-quaternionic singular value of `0` is `0`. -/
@[simp, grind =] theorem dualQuatSingularValue_zero {m n : ℕ} :
    (0 : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]).dualQuatSingularValue = 0 :=
  dualQuatSingularValue_eq_of_ordered_svd (one_mem _) (one_mem _)
    (fun _ _ _ ↦ le_rfl) (fun _ ↦ le_rfl) (Matrix.ext fun _ _ ↦ by simp [rectDiagonal_def])

/-- Every dual-quaternionic singular value of `1` is `1`. -/
@[simp, grind =] theorem dualQuatSingularValue_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) ℍ[ℝ[ε]]).dualQuatSingularValue = 1 := by
  refine dualQuatSingularValue_eq_of_ordered_svd (one_mem _) (one_mem _)
    (fun _ _ _ ↦ le_rfl) (fun _ ↦ (DualNumber.lt_of_fst_lt (by simp)).le) ?_
  rw [Matrix.one_mul, conjTranspose_one, Matrix.mul_one]; refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; rw [Matrix.one_apply_eq, rectDiagonal_apply_same n n _ i i rfl (by simp)]; rfl
  · rw [Matrix.one_apply_ne hij, rectDiagonal_apply_ne n n _ (Fin.val_ne_of_ne hij)]

/-- **Moore–Penrose existence criterion for dual-quaternion matrices (Qi–Luo)**: `A` admits a
Moore–Penrose `{1,2,3,4}`-inverse iff every nonzero singular value of `A` is appreciable. -/
theorem exists_isMoorePenroseInverse_quatDual_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    (∃ G : Matrix (Fin n) (Fin m) ℍ[ℝ[ε]], A.IsMoorePenroseInverse G) ↔
      ∀ i : Fin (min m n),
        A.dualQuatSingularValue i ≠ 0 →
          DualNumber.IsAppreciable (A.dualQuatSingularValue i) := by
  obtain ⟨U, V, hU, hV, hA⟩ := exists_unitary_eq_rectDiagonal_dualQuatSingularValue A
  let σ := A.dualQuatSingularValue
  let D : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]] := rectDiagonal m n fun i ↦ (σ i : ℍ[ℝ[ε]])
  have hMP_equiv : (∃ G, A.IsMoorePenroseInverse G) ↔ ∃ H, D.IsMoorePenroseInverse H := by
    constructor
    · rintro ⟨G, hG⟩; refine ⟨Vᴴ * G * U, ?_⟩
      have hcon := hG.unitary_mul_mul_conjTranspose (conjTranspose_mem_unitary' hU)
        (conjTranspose_mem_unitary' hV)
      have hD_eq : Uᴴ * A * V = D := by
        rw [hA]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, unitary_conj_mul hU,
          Matrix.one_mul, unitary_conj_mul hV, Matrix.mul_one, D, σ]
      rwa [conjTranspose_conjTranspose, hD_eq, conjTranspose_conjTranspose] at hcon
    · rintro ⟨H, hH⟩; exact ⟨V * H * Uᴴ, hA ▸ hH.unitary_mul_mul_conjTranspose hU hV⟩
  rw [hMP_equiv]; constructor
  · rintro ⟨H, hH⟩ i hσ_ne; by_contra hnot_app
    have hfst0 : (σ i).fst = 0 := by simpa [DualNumber.isAppreciable_iff] using hnot_app
    have hi_m : (i : ℕ) < m := (Nat.lt_min.mp i.isLt).1
    have hi_n : (i : ℕ) < n := (Nat.lt_min.mp i.isLt).2
    let im : Fin m := ⟨i.val, hi_m⟩; let jn : Fin n := ⟨i.val, hi_n⟩
    have h1 := congr_fun₂ hH.1 im jn
    have hDHD_ii : (D * H * D) im jn = (σ i : ℍ[ℝ[ε]]) * H jn im * (σ i : ℍ[ℝ[ε]]) := by
      dsimp only [D]; rw [Matrix.mul_assoc, rectDiagonal_mul_apply, dite_eq_left ⟨hi_n, i.isLt⟩,
        mul_rectDiagonal_apply, dite_eq_left ⟨hi_m, i.isLt⟩, ← mul_assoc]
    rw [hDHD_ii] at h1; dsimp only [D] at h1
    rw [rectDiagonal_apply_same m n _ im jn rfl i.isLt] at h1
    have hfst_σ : (Quaternion.dualNumberEquiv (σ i : ℍ[ℝ[ε]])).fst = 0 := by
      rw [fst_dualNumberEquiv_coe, hfst0, Quaternion.coe_zero]
    have hprod : Quaternion.dualNumberEquiv ((σ i : ℍ[ℝ[ε]]) * H jn im * (σ i : ℍ[ℝ[ε]])) = 0 := by
      rw [map_mul, map_mul]; ext1 <;> simp [hfst_σ]
    have hsnd_zero : (σ i).snd = 0 := by
      have := congrArg (fun d ↦ d.snd.re) hprod; rw [h1] at this; simpa using this
    exact hσ_ne (TrivSqZeroExt.ext hfst0 hsnd_zero)
  · intro happ
    let σ_inv : Fin (min m n) → ℝ[ε] := fun i ↦ Ring.inverse (σ i)
    let H : Matrix (Fin n) (Fin m) ℍ[ℝ[ε]] := rectDiagonal n m fun i ↦ (σ_inv i : ℍ[ℝ[ε]])
    refine ⟨H, ?_⟩
    have hmul_id (i : Fin (min m n)) : σ i * σ_inv i * σ i = σ i := by
      by_cases h0 : σ i = 0
      · simp [h0]
      · rw [DualNumber.mul_ringInverse_of_isAppreciable (happ i h0), one_mul]
    have hinv_id (i : Fin (min m n)) : σ_inv i * σ i * σ_inv i = σ_inv i := by
      by_cases h0 : σ i = 0
      · simp [σ_inv, h0]
      · rw [DualNumber.ringInverse_mul_of_isAppreciable (happ i h0), one_mul]
    have hprod_inner {p q : ℕ} (a b : Fin (min m n) → ℝ[ε]) (hid : ∀ i, a i * b i * a i = a i) :
        rectDiagonal p q (fun i ↦ (a i : ℍ[ℝ[ε]])) *
          rectDiagonal q p (fun i ↦ (b i : ℍ[ℝ[ε]])) *
            rectDiagonal p q (fun i ↦ (a i : ℍ[ℝ[ε]])) =
          rectDiagonal p q (fun i ↦ (a i : ℍ[ℝ[ε]])) ∧
          (rectDiagonal p q (fun i ↦ (a i : ℍ[ℝ[ε]])) *
            rectDiagonal q p (fun i ↦ (b i : ℍ[ℝ[ε]]))).IsHermitian := by
      have hdiag : rectDiagonal p q (fun i ↦ (a i : ℍ[ℝ[ε]])) *
          rectDiagonal q p (fun i ↦ (b i : ℍ[ℝ[ε]])) =
          diagonal fun r : Fin p ↦
            ((if hr : (r : ℕ) < q ∧ (r : ℕ) < min m n then a ⟨r, hr.2⟩ * b ⟨r, hr.2⟩ else 0 :
              ℝ[ε]) : ℍ[ℝ[ε]]) := Matrix.ext fun r c ↦ by
        rw [rectDiagonal_mul_apply]; by_cases hrc : r = c
        · subst hrc; rw [diagonal_apply_eq]; split_ifs with hr
          · rw [rectDiagonal_apply_same q p _ ⟨r, hr.1⟩ r rfl hr.2, ← Quaternion.coe_mul]
          · simp
        · rw [diagonal_apply_ne _ hrc]; split_ifs with hr
          · rw [rectDiagonal_apply_ne q p _ (Fin.val_ne_of_ne hrc), mul_zero]
          · rfl
      refine ⟨by
        rw [hdiag]; refine Matrix.ext fun r c ↦ ?_; rw [diagonal_mul]
        by_cases h : (r : ℕ) = (c : ℕ) ∧ (r : ℕ) < min m n
        · rw [dite_eq_left ⟨h.1 ▸ c.isLt, h.2⟩, rectDiagonal_apply_same p q _ r c h.1 h.2,
            ← Quaternion.coe_mul, hid]
        · rw [rectDiagonal_def, of_apply, dite_eq_right h, mul_zero],
        by rw [hdiag]; exact isHermitian_diagonal_quatDual _⟩
    have hDH := hprod_inner (p := m) (q := n) σ σ_inv hmul_id
    have hHD := hprod_inner (p := n) (q := m) σ_inv σ hinv_id
    exact isMoorePenroseInverse_iff.mpr ⟨hDH.1, hHD.1, hDH.2, hHD.2⟩
end DualQuatSVD

/-! ### 4. Concrete `2 × 2` witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: non-diagonal Hermitian matrix with noncommuting primal/dual
entries (`i`, `j`) unitarily diagonalizes with antitone `ℝ[ε]`-eigenvalues. -/
theorem exists_nondiag_hermitian_quatDual_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]])
      (U : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]]) (d : Fin 2 → ℝ[ε]),
      A.IsHermitian ∧ A 0 1 ≠ 0 ∧ A.quatDualSnd 0 1 ≠ 0 ∧
        U ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]]) ∧ Antitone d ∧
        A = U * Matrix.diagonal (fun r ↦ (d r : ℍ[ℝ[ε]])) * Uᴴ := by
  let iQ : ℍ[ℝ] := ⟨0, 1, 0, 0⟩; let jQ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let A₀ : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of fun a b ↦
    if a = b then 1 else if a = 0 then iQ else -iQ
  let A₁ : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of fun a b ↦
    if a = b then 0 else if a = 0 then jQ else -jQ
  let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]] := quatDualMk A₀ A₁
  have hA₀ : A₀.IsHermitian := Matrix.ext fun a b ↦ by
    fin_cases a <;> fin_cases b <;> (ext <;> simp [A₀, iQ, conjTranspose_apply])
  have hA₁ : A₁.IsHermitian := Matrix.ext fun a b ↦ by
    fin_cases a <;> fin_cases b <;> (ext <;> simp [A₁, jQ, conjTranspose_apply])
  have hA : A.IsHermitian :=
    isHermitian_quatDual_iff.mpr ⟨by simpa [A] using hA₀, by simpa [A] using hA₁⟩
  obtain ⟨U, d, hU, hd, hAU⟩ := hA.exists_unitary_mul_diagonal_mul_conjTranspose_quatDual
  refine ⟨A, U, d, hA, fun h0 ↦ ?_, fun h0 ↦ ?_, hU, hd, hAU⟩
  · have hf : A.quatDualFst 0 1 = 0 := by rw [quatDualFst_apply, h0]; simp
    rw [show A.quatDualFst = A₀ from quatDualFst_quatDualMk A₀ A₁] at hf
    simpa [A₀, iQ] using congrArg QuaternionAlgebra.imI hf
  · rw [show A.quatDualSnd = A₁ from quatDualSnd_quatDualMk A₀ A₁] at h0
    simpa [A₁, jQ] using congrArg QuaternionAlgebra.imJ h0

/-- Sharpness witness on `Fin 2`: `diag(1, ε)` has singular values `(1, ε)` (`0 < ε`
purely infinitesimal) and admits **no** Moore–Penrose `{1,2,3,4}`-inverse over `ℍ[ℝ[ε]]`. -/
theorem exists_infinitesimal_singularValue_not_moorePenrose_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]],
      A.dualQuatSingularValue ⟨0, by decide⟩ = 1 ∧
      A.dualQuatSingularValue ⟨1, by decide⟩ = (ε : ℝ[ε]) ∧
      0 < A.dualQuatSingularValue ⟨1, by decide⟩ ∧
      DualNumber.IsInfinitesimal (A.dualQuatSingularValue ⟨1, by decide⟩) ∧
      ¬ ∃ G : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]], A.IsMoorePenroseInverse G := by
  let i₀ : Fin (min 2 2) := ⟨0, by decide⟩; let i₁ : Fin (min 2 2) := ⟨1, by decide⟩
  let σ : Fin (min 2 2) → ℝ[ε] := fun i ↦ if i.val = 0 then 1 else ε
  let A : Matrix (Fin 2) (Fin 2) ℍ[ℝ[ε]] := rectDiagonal 2 2 fun i ↦ (σ i : ℍ[ℝ[ε]])
  have hσ_anti : Antitone σ := fun a b hab ↦ by
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · simp [σ, ha, hb]
    · simp only [σ, ha, hb, ↓reduceIte]; exact (DualNumber.lt_of_fst_lt (by simp)).le
    · have : a.val ≤ b.val := hab; omega
    · simp [σ, ha, hb]
  have hσ_nn (i : Fin (min 2 2)) : 0 ≤ σ i := by
    dsimp only [σ]; split_ifs
    · exact (DualNumber.lt_of_fst_lt (by simp)).le
    · exact (DualNumber.eps_pos (zero_lt_one : (0 : ℝ) < 1)).le
  have heq : A.dualQuatSingularValue = σ :=
    dualQuatSingularValue_eq_of_ordered_svd (one_mem _) (one_mem _) hσ_anti hσ_nn (by simp [A])
  have h0 : A.dualQuatSingularValue i₀ = 1 := by simpa [σ, i₀] using congrFun heq i₀
  have h1 : A.dualQuatSingularValue i₁ = (ε : ℝ[ε]) := by simpa [σ, i₁] using congrFun heq i₁
  refine ⟨A, h0, h1, h1 ▸ DualNumber.eps_pos (zero_lt_one : (0 : ℝ) < 1),
    h1 ▸ DualNumber.isInfinitesimal_iff.mpr DualNumber.fst_eps, ?_⟩
  rw [exists_isMoorePenroseInverse_quatDual_iff]; intro hall
  have happ := hall i₁ (by rw [h1]; exact (DualNumber.eps_pos (zero_lt_one : (0 : ℝ) < 1)).ne')
  exact (h1 ▸ happ).fst_ne_zero DualNumber.fst_eps
end Witnesses

end Matrix
