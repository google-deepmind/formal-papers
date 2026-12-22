/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SylvesterExponential
public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment
public import Mathlib.Analysis.Matrix.Spectrum

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Jacobi Matrices: Three-Term Recurrences, Simple Spectrum, and Endpoint Identity

Spectral theory of real Jacobi matrices (`Matrix.IsJacobiMatrix`), i.e., real symmetric
tridiagonal matrices with strictly positive off-diagonal entries:

1. **Jacobi matrices**: `Matrix.IsJacobiMatrix`, `Matrix.isJacobiMatrix_symTridiag_iff`,
   `Matrix.isJacobiMatrix_iff_exists_symTridiag`, positive affine invariance
   (`Matrix.IsJacobiMatrix.smul_add_smul_one`), and reversal invariance
   (`Matrix.IsJacobiMatrix.submatrix_rev`).
2. **Three-term recurrence polynomials**: `Matrix.jacobiRecPoly`, action on `Pi.single 0 1`,
   vanishing at `n`, and identification `Matrix.jacobiRecPoly_last_eq_charpoly`.
3. **Simple spectrum, ordered eigenbasis, and endpoint identities**: nonvanishing endpoints,
   one-dimensional eigenspaces, simple strictly increasing eigenvalues
   (`Matrix.IsJacobiMatrix.orderedEigenvalues`), orthonormal eigenbasis
   (`Matrix.IsJacobiMatrix.orderedEigenvector`), `Matrix.IsJacobiMatrix.eigenvector_endpoint_prod`,
   and `Matrix.IsJacobiMatrix.eigenvector_endpoint_sign`.
4. **Witnesses**: `Matrix.jacobiWitnessFin2`, `Matrix.jacobiWitnessFin3`, and
   `Matrix.not_isJacobiMatrix_zero_fin2`.

## References

* Mia Gabriella Escobar, Valentin Garcia, Anastasiia Minenkova, *Early State Exclusion in
  7-Qubit Spin Chains*, arXiv:2507.18767 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open PaperLib.Polynomial

open Polynomial
open scoped BigOperators InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Real Jacobi Matrices -/

section JacobiDefinition

/-- A real `n × n` matrix `J` is a *Jacobi matrix* if it is symmetric, tridiagonal, and has
strictly positive superdiagonal (hence subdiagonal) entries `J (i, i + 1) > 0`. -/
def IsJacobiMatrix {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  J.IsSymm ∧ J.IsTridiagonal ∧ ∀ i : Fin (n - 1), 0 < J ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

/-- Definitional characterization of `Matrix.IsJacobiMatrix`. -/
theorem isJacobiMatrix_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    J.IsJacobiMatrix =
      (J.IsSymm ∧ J.IsTridiagonal ∧
        ∀ i : Fin (n - 1), 0 < J ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) := rfl

/-- Pointwise equivalence characterization of `Matrix.IsJacobiMatrix`. -/
@[simp, grind =]
theorem isJacobiMatrix_iff {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} :
    J.IsJacobiMatrix ↔
      J.IsSymm ∧ J.IsTridiagonal ∧
        ∀ i : Fin (n - 1), 0 < J ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := Iff.rfl

theorem IsJacobiMatrix.isSymm {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsJacobiMatrix) :
    J.IsSymm := hJ.1

theorem IsJacobiMatrix.isHermitian {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsJacobiMatrix) :
    J.IsHermitian := hJ.1

theorem IsJacobiMatrix.isTridiagonal {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) : J.IsTridiagonal := hJ.2.1

theorem IsJacobiMatrix.superdiag_pos {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) (i : Fin (n - 1)) :
    0 < J ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := hJ.2.2 i

theorem IsJacobiMatrix.superdiag_ne_zero {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) (i : Fin (n - 1)) :
    J ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ ≠ 0 := (hJ.superdiag_pos i).ne'

theorem IsJacobiMatrix.subdiag_pos {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) (i : Fin (n - 1)) :
    0 < J ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ := by
  rw [hJ.isSymm.apply]; exact hJ.2.2 i

theorem IsJacobiMatrix.subdiag_ne_zero {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) (i : Fin (n - 1)) :
    J ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ ≠ 0 := (hJ.subdiag_pos i).ne'

/-- Every symmetric tridiagonal matrix `Matrix.symTridiag n a b` is tridiagonal. -/
theorem isTridiagonal_symTridiag (n : ℕ) (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) :
    (symTridiag n a b).IsTridiagonal := by
  rw [isTridiagonal_iff]
  exact fun i j hij ↦
    symTridiag_eq_zero_of_dist_gt_one a b (fun h ↦ by subst h; omega) (by omega) (by omega)

/-- `symTridiag n a b` is a Jacobi matrix iff every off-diagonal entry `b i` is positive. -/
theorem isJacobiMatrix_symTridiag_iff (n : ℕ) (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) :
    (symTridiag n a b).IsJacobiMatrix ↔ ∀ i : Fin (n - 1), 0 < b i := by
  rw [isJacobiMatrix_iff]
  refine ⟨fun h i ↦ ?_, fun hb ↦ ⟨isSymm_symTridiag n a b, isTridiagonal_symTridiag n a b,
    fun i ↦ by simpa only [symTridiag_succ] using hb i⟩⟩
  simpa only [symTridiag_succ] using h.2.2 i

/-- Every Jacobi matrix equals `symTridiag n (diag J) (fun i ↦ J i (i + 1))`. -/
theorem IsJacobiMatrix.eq_symTridiag {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) :
    J = symTridiag n (diag J) (fun i ↦ J ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [symTridiag_apply_self]
  · by_cases h1 : i.val + 1 = j.val
    · have hk := symTridiag_succ (diag J)
        (fun k : Fin (n - 1) ↦ J ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩) ⟨i.val, by omega⟩
      rw [show (⟨i.val, by omega⟩ : Fin n) = i from Fin.ext rfl,
        show (⟨i.val + 1, by omega⟩ : Fin n) = j from Fin.ext h1] at hk
      exact hk.symm
    · by_cases h2 : j.val + 1 = i.val
      · have hk := symTridiag_pred (diag J)
          (fun k : Fin (n - 1) ↦ J ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩) ⟨j.val, by omega⟩
        rw [show (⟨j.val + 1, by omega⟩ : Fin n) = i from Fin.ext h2,
          show (⟨j.val, by omega⟩ : Fin n) = j from Fin.ext rfl] at hk
        rw [hk, hJ.isSymm.apply]
      · rw [symTridiag_eq_zero_of_dist_gt_one _ _ hij h1 h2]
        exact hJ.isTridiagonal i j (by omega)

/-- Characterization of Jacobi matrices as `symTridiag n a b` with `∀ i, 0 < b i`. -/
theorem isJacobiMatrix_iff_exists_symTridiag {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} :
    J.IsJacobiMatrix ↔
      ∃ (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ), (∀ i, 0 < b i) ∧ J = symTridiag n a b :=
  ⟨fun hJ ↦ ⟨diag J, fun i ↦ J ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩, hJ.superdiag_pos,
      hJ.eq_symTridiag⟩,
    fun ⟨a, b, hb, hJ⟩ ↦ hJ ▸ (isJacobiMatrix_symTridiag_iff n a b).mpr hb⟩

/-- Positive affine transformations `c • J + μ • 1` (`0 < c`) preserve `IsJacobiMatrix`. -/
theorem IsJacobiMatrix.smul_add_smul_one {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) {c : ℝ} (hc : 0 < c) (μ : ℝ) :
    (c • J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsJacobiMatrix := by
  rw [isJacobiMatrix_iff]
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · rw [IsSymm, transpose_add, transpose_smul, transpose_smul, transpose_one, hJ.isSymm.eq]
  · rw [isTridiagonal_iff]
    intro i j hij
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hne,
      mul_zero, add_zero, hJ.isTridiagonal i j hij]
  · have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hne,
      mul_zero, add_zero]
    exact mul_pos hc (hJ.superdiag_pos i)

/-- Reversing both row and column indices via `Fin.rev` preserves `IsJacobiMatrix`. -/
theorem IsJacobiMatrix.submatrix_rev {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) : (J.submatrix Fin.rev Fin.rev).IsJacobiMatrix := by
  rw [isJacobiMatrix_iff]
  refine ⟨by rw [IsSymm, transpose_submatrix, hJ.isSymm.eq], ?_, fun i ↦ ?_⟩
  · rw [isTridiagonal_iff]
    intro i j hij; rw [submatrix_apply]
    exact hJ.isTridiagonal _ _ (by simp only [Fin.val_rev]; omega)
  · rw [submatrix_apply]
    let k : Fin (n - 1) := ⟨n - 2 - i.val, by omega⟩
    rw [show (Fin.rev ⟨i.val, by omega⟩ : Fin n) = ⟨k.val + 1, by omega⟩ from
        Fin.ext (by simp [k, Fin.val_rev]; omega),
      show (Fin.rev ⟨i.val + 1, by omega⟩ : Fin n) = ⟨k.val, by omega⟩ from
        Fin.ext (by simp [k, Fin.val_rev]; omega)]
    exact hJ.subdiag_pos k

end JacobiDefinition

/-! ### 2. Monic Three-Term Recurrence Polynomials and Characteristic Polynomial -/

section RecurrencePolynomials

/-- Monic three-term recurrence polynomials `p_k` attached to diagonal entries `a : Fin n → ℝ` and
off-diagonal weights `b : Fin (n - 1) → ℝ`, defined via `PaperLib.Polynomial.monicThreeTerm`. -/
noncomputable def jacobiRecPoly {n : ℕ} (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) : ℕ → ℝ[X] :=
  PaperLib.Polynomial.monicThreeTerm
    (fun k ↦ if hk : k < n then a ⟨k, hk⟩ else 0)
    (fun k ↦ if hk : 1 ≤ k ∧ k - 1 < n - 1 then (b ⟨k - 1, hk.2⟩) ^ 2 else 0)

/-- Definitional expansion of `Matrix.jacobiRecPoly` in terms of
`PaperLib.Polynomial.monicThreeTerm`. -/
theorem jacobiRecPoly_def {n : ℕ} (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) (k : ℕ) :
    jacobiRecPoly a b k = PaperLib.Polynomial.monicThreeTerm
      (fun m ↦ if hm : m < n then a ⟨m, hm⟩ else 0)
      (fun m ↦ if hm : 1 ≤ m ∧ m - 1 < n - 1 then (b ⟨m - 1, hm.2⟩) ^ 2 else 0) k := rfl

@[simp, grind =]
theorem jacobiRecPoly_zero {n : ℕ} (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) :
    jacobiRecPoly a b 0 = 1 := rfl

@[simp, grind =]
theorem jacobiRecPoly_one {n : ℕ} (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) :
    jacobiRecPoly a b 1 = X - C (if h : 0 < n then a ⟨0, h⟩ else 0) := rfl

@[simp, grind =]
theorem jacobiRecPoly_add_two {n : ℕ} (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) (k : ℕ) :
    jacobiRecPoly a b (k + 2) =
      (X - C (if hk : k + 1 < n then a ⟨k + 1, hk⟩ else 0)) * jacobiRecPoly a b (k + 1) -
        C (if hk : k < n - 1 then (b ⟨k, hk⟩) ^ 2 else 0) * jacobiRecPoly a b k := by
  rw [jacobiRecPoly_def, monicThreeTerm_add_two]
  by_cases hk : k < n - 1
  · have hk' : 1 ≤ k + 1 ∧ k + 1 - 1 < n - 1 := by omega
    simp [hk, hk', jacobiRecPoly_def]
  · have hk' : ¬ (1 ≤ k + 1 ∧ k + 1 - 1 < n - 1) := by omega
    simp [hk, jacobiRecPoly_def]

/-- Every recurrence polynomial `jacobiRecPoly a b k` is monic. -/
theorem monic_jacobiRecPoly {n : ℕ} (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) (k : ℕ) :
    (jacobiRecPoly a b k).Monic := monic_monicThreeTerm _ _ k

/-- Exact `natDegree` of `jacobiRecPoly a b k`. -/
@[simp, grind =]
theorem natDegree_jacobiRecPoly {n : ℕ} (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) (k : ℕ) :
    (jacobiRecPoly a b k).natDegree = k := natDegree_monicThreeTerm _ _ k

private lemma symTridiag_mulVec_single {n : ℕ} (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ)
    (k : ℕ) (hk : k < n) :
    symTridiag n a b *ᵥ Pi.single ⟨k, hk⟩ (1 : ℝ) =
      (if h0 : 0 < k then b ⟨k - 1, by omega⟩ • Pi.single ⟨k - 1, by omega⟩ 1 else 0) +
        a ⟨k, hk⟩ • Pi.single ⟨k, hk⟩ 1 +
        (if h1 : k + 1 < n then b ⟨k, by omega⟩ • Pi.single ⟨k + 1, h1⟩ 1 else 0) := by
  ext i
  rw [mulVec_single_one, col_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hL : (if h0 : 0 < k then b ⟨k - 1, by omega⟩ • Pi.single ⟨k - 1, by omega⟩ (1 : ℝ)
      else 0) i = if _ : i.val + 1 = k then b ⟨i.val, by omega⟩ else 0 := by
    split_ifs with h0 h0'
    · have hi : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega); simp [hi]
    · simp [Fin.ext_iff, show i.val ≠ k - 1 by omega]
    · omega
    · rfl
  have hR : (if h1 : k + 1 < n then b ⟨k, by omega⟩ • Pi.single ⟨k + 1, h1⟩ (1 : ℝ)
      else 0) i = if _ : k + 1 = i.val then b ⟨k, by omega⟩ else 0 := by
    split_ifs with h1 h1'
    · have hi : i = ⟨k + 1, h1⟩ := Fin.ext (by dsimp; omega); simp [hi]
    · simp [Fin.ext_iff, show i.val ≠ k + 1 by omega]
    · omega
    · rfl
  rw [hL, hR]
  by_cases hik : i = ⟨k, hk⟩
  · subst hik; rw [symTridiag_apply_self, Pi.single_eq_same, mul_one]
    have h1 : ¬ ((⟨k, hk⟩ : Fin n).val + 1 = k) := Nat.succ_ne_self k
    simp only [h1, ↓reduceDIte, zero_add, add_zero]
  · rw [Pi.single_eq_of_ne hik, mul_zero, add_zero]
    by_cases hprev : i.val + 1 = k
    · have hs := symTridiag_succ a b ⟨i.val, by omega⟩
      rw [show (⟨i.val, by omega⟩ : Fin n) = i from rfl,
        show (⟨i.val + 1, by omega⟩ : Fin n) = ⟨k, hk⟩ from Fin.ext (by dsimp; omega)] at hs
      rw [hs]; simp [hprev, show ¬ (k + 1 = i.val) by omega]
    · by_cases hnext : k + 1 = i.val
      · have hp := symTridiag_pred a b ⟨k, by omega⟩
        rw [show (⟨k + 1, by omega⟩ : Fin n) = i from Fin.ext (by dsimp; omega),
          show (⟨k, by omega⟩ : Fin n) = ⟨k, hk⟩ from rfl] at hp
        rw [hp]; simp [hprev, hnext]
      · rw [symTridiag_eq_zero_of_dist_gt_one a b hik hprev hnext]
        simp [hprev, hnext]

private lemma aeval_jacobiRecPoly_mulVec_single_zero_aux {n : ℕ} [NeZero n]
    (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) :
    ∀ k : ℕ, k ≤ n →
      (Polynomial.aeval (symTridiag n a b) (jacobiRecPoly a b k)) *ᵥ Pi.single 0 1 =
        if hlt : k < n then (∏ m : Fin k, b ⟨m.val, by omega⟩) • Pi.single ⟨k, hlt⟩ 1 else 0 := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
    intro _
    have hn : 0 < n := NeZero.pos n
    simp only [hn, ↓reduceDIte, jacobiRecPoly_zero, map_one, one_mulVec,
      Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    congr 1
  | one =>
    intro _
    have hn : 0 < n := NeZero.pos n
    rw [jacobiRecPoly_one,
      show (0 : Fin n) = ⟨0, hn⟩ from Fin.ext (Nat.zero_mod n)]
    simp only [hn, ↓reduceDIte, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      sub_mulVec, smul_mulVec, one_mulVec, symTridiag_mulVec_single a b 0 hn,
      lt_self_iff_false, zero_add, add_sub_cancel_left]
    split_ifs with h1 <;> simp
  | more m ih0 ih1 =>
    intro hk
    have hm1 : m + 1 < n := by omega
    have hm_lt : m < n := by omega
    have hm_lt' : m < n - 1 := by omega
    have ih_m := ih0 hm_lt.le
    have ih_m1 := ih1 hm1.le
    simp only [hm_lt, hm1, ↓reduceDIte] at ih_m ih_m1
    rw [jacobiRecPoly_add_two]
    simp only [hm1, hm_lt', ↓reduceDIte, map_sub, map_mul, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, sub_mulVec, ← mulVec_mulVec, ih_m1, ih_m,
      mulVec_smul, smul_mulVec, one_mulVec, symTridiag_mulVec_single a b (m + 1) hm1,
      Nat.succ_pos, Nat.add_sub_cancel]
    have hP1 : (∏ r : Fin (m + 1), b ⟨r.val, by omega⟩) =
        (∏ r : Fin m, b ⟨r.val, by omega⟩) * b ⟨m, by omega⟩ := by
      simp [Fin.prod_univ_castSucc]
    split_ifs with hm2
    · have hP2 : (∏ r : Fin (m + 2), b ⟨r.val, by omega⟩) =
          (∏ r : Fin m, b ⟨r.val, by omega⟩) * b ⟨m, by omega⟩ * b ⟨m + 1, by omega⟩ := by
        simp [Fin.prod_univ_castSucc]
      rw [hP1, hP2]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    · rw [hP1]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring

/-- Action of `jacobiRecPoly a b k` (`k < n`) on `Pi.single 0 1` under `symTridiag n a b`. -/
theorem aeval_jacobiRecPoly_mulVec_single_zero {n : ℕ} [NeZero n]
    (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) {k : ℕ} (hk : k < n) :
    (Polynomial.aeval (symTridiag n a b) (jacobiRecPoly a b k)) *ᵥ Pi.single 0 1 =
      (∏ m : Fin k, b ⟨m.val, by omega⟩) • Pi.single ⟨k, hk⟩ 1 := by
  have h := aeval_jacobiRecPoly_mulVec_single_zero_aux a b k hk.le
  simp only [hk, ↓reduceDIte] at h; exact h

/-- Annihilation of `Pi.single 0 1` by the terminal recurrence polynomial `jacobiRecPoly a b n`.
-/
theorem aeval_jacobiRecPoly_last_mulVec_single_zero {n : ℕ} [NeZero n]
    (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) :
    (Polynomial.aeval (symTridiag n a b) (jacobiRecPoly a b n)) *ᵥ Pi.single 0 1 = 0 := by
  have h := aeval_jacobiRecPoly_mulVec_single_zero_aux a b n le_rfl
  simp only [lt_irrefl, ↓reduceDIte] at h; exact h

private lemma isTridiagonal_pow_mulVec_single_zero_apply_eq_zero {n : ℕ} [NeZero n]
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsTridiagonal) (r : ℕ) :
    ∀ i : Fin n, r < i.val → ((T ^ r) *ᵥ Pi.single 0 1) i = 0 := by
  induction r with
  | zero =>
    intro i hi; simp only [pow_zero, one_mulVec]
    exact Pi.single_eq_of_ne (fun h ↦ by subst h; simp at hi) 1
  | succ r ih =>
    intro i hi; rw [_root_.pow_succ', ← mulVec_mulVec, mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : r < j.val
    · rw [ih j hj, mul_zero]
    · rw [hT i j (Or.inr (by omega)), zero_mul]

private lemma isTridiagonal_aeval_poly_mulVec_single_zero_apply_eq_zero {n : ℕ} [NeZero n]
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : T.IsTridiagonal) {k : Fin n} {q : ℝ[X]}
    (hq : q.degree < k.val) :
    ((Polynomial.aeval T q) *ᵥ Pi.single 0 1) k = 0 := by
  by_cases hq0 : q = 0
  · simp [hq0]
  · rw [as_sum_range_C_mul_X_pow' q ((natDegree_lt_iff_degree_lt hq0).mpr hq),
      map_sum, sum_mulVec, Finset.sum_apply]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [← smul_eq_C_mul, map_smul, smul_mulVec, Pi.smul_apply, smul_eq_mul, map_pow, aeval_X,
      isTridiagonal_pow_mulVec_single_zero_apply_eq_zero hT r k (Finset.mem_range.mp hr), mul_zero]

/-- For `q : ℝ[X]` of degree `< N`, `(aeval (symTridiag (N + 1) a b) q) *ᵥ Pi.single 0 1`
vanishes at `Fin.last N`. -/
theorem aeval_poly_mulVec_single_zero_apply_last_eq_zero_of_degree_lt {N : ℕ}
    (a : Fin (N + 1) → ℝ) (b : Fin N → ℝ) {q : ℝ[X]} (hq : q.degree < (N : WithBot ℕ)) :
    ((Polynomial.aeval (symTridiag (N + 1) a b) q) *ᵥ Pi.single 0 1) (Fin.last N) = 0 :=
  isTridiagonal_aeval_poly_mulVec_single_zero_apply_eq_zero (isTridiagonal_symTridiag _ a b)
    (by simpa using hq)

/-- For `q : ℝ[X]` with `q.natDegree < N`, `(aeval (symTridiag (N + 1) a b) q) *ᵥ Pi.single 0 1`
vanishes at `Fin.last N`. -/
theorem aeval_poly_mulVec_single_zero_apply_last_eq_zero {N : ℕ}
    (a : Fin (N + 1) → ℝ) (b : Fin N → ℝ) {q : ℝ[X]} (hq : q.natDegree < N) :
    ((Polynomial.aeval (symTridiag (N + 1) a b) q) *ᵥ Pi.single 0 1) (Fin.last N) = 0 :=
  aeval_poly_mulVec_single_zero_apply_last_eq_zero_of_degree_lt a b
    (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hq))

/-- When every off-diagonal weight `b i` is nonzero, `jacobiRecPoly a b n` equals
`(symTridiag n a b).charpoly`. -/
theorem jacobiRecPoly_last_eq_charpoly {n : ℕ} (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ)
    (hb : ∀ i : Fin (n - 1), b i ≠ 0) :
    jacobiRecPoly a b n = (symTridiag n a b).charpoly := by
  cases n with
  | zero => rw [jacobiRecPoly_zero, Matrix.charpoly, Matrix.det_isEmpty]
  | succ N =>
    set J := symTridiag (N + 1) a b
    set p := J.charpoly - jacobiRecPoly a b (N + 1)
    by_contra hp_ne
    have hdeg_J : J.charpoly.degree = ((N + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree J.charpoly_monic.ne_zero, charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hdeg_rec : (jacobiRecPoly a b (N + 1)).degree = ((N + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree (monic_jacobiRecPoly a b (N + 1)).ne_zero, natDegree_jacobiRecPoly]
    have hp_deg : p.degree < ((N + 1 : ℕ) : WithBot ℕ) := by
      rw [← hdeg_J]
      exact degree_sub_lt_left (hdeg_J.trans hdeg_rec.symm) J.charpoly_monic.ne_zero
        (by rw [J.charpoly_monic.leadingCoeff, (monic_jacobiRecPoly a b (N + 1)).leadingCoeff])
    have hp0 : p ≠ 0 := sub_ne_zero.mpr fun h ↦ hp_ne h.symm
    set d : ℕ := p.natDegree
    have hd : d < N + 1 := (natDegree_lt_iff_degree_lt hp0).mpr hp_deg
    set q : ℝ[X] := p - C (p.coeff d) * jacobiRecPoly a b d
    have hq_deg : q.degree < (d : WithBot ℕ) := by
      by_cases hq0 : q = 0
      · rw [hq0, degree_zero]; exact WithBot.bot_lt_coe d
      · have hcd : p.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hp0
        have hp_d : p.degree = (d : WithBot ℕ) := degree_eq_natDegree hp0
        have hm_d : (C (p.coeff d) * jacobiRecPoly a b d).degree = (d : WithBot ℕ) := by
          rw [degree_C_mul hcd, degree_eq_natDegree (monic_jacobiRecPoly a b d).ne_zero,
            natDegree_jacobiRecPoly]
        rw [← hp_d]
        exact degree_sub_lt_left (hp_d.trans hm_d.symm) hp0
          (by rw [leadingCoeff_mul, leadingCoeff_C, (monic_jacobiRecPoly a b d).leadingCoeff,
            mul_one, coeff_natDegree])
    have haeval_p : (Polynomial.aeval J p) *ᵥ Pi.single 0 1 = 0 := by
      rw [show p = J.charpoly - jacobiRecPoly a b (N + 1) from rfl, map_sub, sub_mulVec,
        Matrix.aeval_self_charpoly, zero_mulVec, zero_sub,
        aeval_jacobiRecPoly_last_mulVec_single_zero a b, neg_zero]
    have heval_d := congrFun haeval_p ⟨d, hd⟩
    rw [show p = C (p.coeff d) * jacobiRecPoly a b d + q from (add_sub_cancel _ _).symm,
      map_add, add_mulVec, Pi.add_apply, Pi.zero_apply,
      isTridiagonal_aeval_poly_mulVec_single_zero_apply_eq_zero (isTridiagonal_symTridiag _ a b)
        (q := q) hq_deg,
      add_zero, ← smul_eq_C_mul, map_smul, smul_mulVec, Pi.smul_apply, smul_eq_mul,
      aeval_jacobiRecPoly_mulVec_single_zero a b hd, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_same, mul_one] at heval_d
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp0)
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hb _) heval_d

end RecurrencePolynomials

/-! ### 3. Simple Spectrum, Ordered Eigenbasis, and Endpoint Product Formula -/

section SpectrumAndEndpoint

/-- Every nonzero eigenvector `v` of a Jacobi matrix `J` satisfies `v 0 ≠ 0`. -/
theorem IsJacobiMatrix.mulVec_eq_smul_single_zero_ne_zero {n : ℕ} [NeZero n]
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsJacobiMatrix) {μ : ℝ} {v : Fin n → ℝ}
    (hv : J *ᵥ v = μ • v) (hv0 : v ≠ 0) : v 0 ≠ 0 := by
  intro hz
  have hzero : ∀ k : ℕ, ∀ hk : k < n, v ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      cases k with
      | zero => simpa only [show (⟨0, hk⟩ : Fin n) = 0 from Fin.ext (Nat.zero_mod n).symm] using hz
      | succ m =>
        have hm : m < n := by omega
        have hrow := congrFun hv ⟨m, hm⟩
        rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ih m (Nat.lt_succ_self m) hm,
          mul_zero] at hrow
        have hsum : ∑ j : Fin n, J ⟨m, hm⟩ j * v j =
            J ⟨m, hm⟩ ⟨m + 1, hk⟩ * v ⟨m + 1, hk⟩ := by
          rw [Finset.sum_eq_single ⟨m + 1, hk⟩]
          · intro j _ hj_ne
            by_cases hlt : j.val ≤ m
            · rcases eq_or_lt_of_le hlt with h_eq | h_lt
              · rw [show j = ⟨m, hm⟩ from Fin.ext h_eq, ih m (Nat.lt_succ_self m) hm, mul_zero]
              · rw [ih j.val (lt_trans h_lt (Nat.lt_succ_self m)) (by omega), mul_zero]
            · have hgt : m + 1 < j.val := by
                have hjv : j.val ≠ m + 1 := fun h ↦ hj_ne (Fin.ext h); omega
              rw [hJ.isTridiagonal ⟨m, hm⟩ j (Or.inl hgt), zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsum] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left (hJ.superdiag_ne_zero ⟨m, by omega⟩)
  exact hv0 (funext fun i ↦ hzero i.val i.isLt)

/-- Every nonzero eigenvector `v` of a Jacobi matrix `J` satisfies `v (n - 1) ≠ 0`. -/
theorem IsJacobiMatrix.mulVec_eq_smul_single_last_ne_zero {n : ℕ} [NeZero n]
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsJacobiMatrix) {μ : ℝ} {v : Fin n → ℝ}
    (hv : J *ᵥ v = μ • v) (hv0 : v ≠ 0) :
    v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ≠ 0 := by
  let v' : Fin n → ℝ := v ∘ Fin.rev
  have hv' : J.submatrix Fin.rev Fin.rev *ᵥ v' = μ • v' := by
    ext i
    simp only [v', mulVec, dotProduct, submatrix_apply, Function.comp_apply, Pi.smul_apply,
      smul_eq_mul]
    change ∑ j : Fin n, J (Fin.rev i) (Fin.revPerm j) * v (Fin.revPerm j) = μ * v (Fin.rev i)
    rw [Equiv.sum_comp Fin.revPerm (fun j ↦ J (Fin.rev i) j * v j)]
    simpa [mulVec, dotProduct] using congrFun hv (Fin.rev i)
  have hv'0 : v' ≠ 0 := fun h ↦ hv0 (funext fun i ↦ by
    simpa [v'] using congrFun h (Fin.rev i))
  have hz := hJ.submatrix_rev.mulVec_eq_smul_single_zero_ne_zero hv' hv'0
  have hrev0 : Fin.rev (0 : Fin n) = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
    Fin.ext (by simp [Fin.val_rev])
  simpa [v', hrev0] using hz

/-- Any eigenvector of a Jacobi matrix `J` with the same eigenvalue as a nonzero eigenvector `w`
is a scalar multiple of `w`. -/
theorem IsJacobiMatrix.eq_smul_of_mulVec_eq {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) {μ : ℝ} {v w : Fin n → ℝ}
    (hv : J *ᵥ v = μ • v) (hw : J *ᵥ w = μ • w) (hw_ne : w ≠ 0) :
    ∃ c : ℝ, v = c • w := by
  cases n with
  | zero => exact ⟨0, funext fun i ↦ Fin.elim0 i⟩
  | succ N =>
    have hw0 : w 0 ≠ 0 := hJ.mulVec_eq_smul_single_zero_ne_zero hw hw_ne
    refine ⟨v 0 / w 0, ?_⟩
    have hz : J *ᵥ (v - (v 0 / w 0) • w) = μ • (v - (v 0 / w 0) • w) := by
      rw [mulVec_sub, mulVec_smul, hv, hw, smul_sub, smul_comm]
    have hz0 : (v - (v 0 / w 0) • w) 0 = 0 := by
      simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hw0]
    by_contra hne
    exact hJ.mulVec_eq_smul_single_zero_ne_zero hz (sub_ne_zero.mpr hne) hz0

/-- Every eigenspace of a Jacobi matrix has dimension at most `1`. -/
theorem IsJacobiMatrix.eigenspace_dim_le_one {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' J) μ) ≤ 1 := by
  rw [finrank_le_one_iff]
  by_cases hbot : Module.End.eigenspace (Matrix.toLin' J) μ = ⊥
  · refine ⟨0, fun w ↦ ⟨0, ?_⟩⟩
    have hw : w.val ∈ (⊥ : Submodule ℝ (Fin n → ℝ)) := hbot ▸ w.property
    rw [Submodule.mem_bot] at hw; rw [zero_smul]; exact Subtype.ext hw.symm
  · obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hbot
    refine ⟨⟨v, hv_mem⟩, fun w ↦ ?_⟩
    have hv_eq : J *ᵥ v = μ • v := by
      rw [Module.End.mem_eigenspace_iff] at hv_mem
      change J.mulVecLin v = μ • v at hv_mem
      rwa [Matrix.mulVecLin_apply] at hv_mem
    have hw_eq : J *ᵥ w.val = μ • w.val := by
      have hm := w.property
      rw [Module.End.mem_eigenspace_iff] at hm
      change J.mulVecLin w.val = μ • w.val at hm
      rwa [Matrix.mulVecLin_apply] at hm
    obtain ⟨c, hc⟩ := hJ.eq_smul_of_mulVec_eq hw_eq hv_eq hv_ne
    exact ⟨c, Subtype.ext hc.symm⟩

/-- All eigenvalues `hJ.isHermitian.eigenvalues` of a Jacobi matrix are pairwise distinct. -/
theorem IsJacobiMatrix.eigenvalues_injective {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) : Function.Injective hJ.isHermitian.eigenvalues := by
  set hH := hJ.isHermitian
  intro i j hij
  have hi := hH.mulVec_eigenvectorBasis i
  have hj := hH.mulVec_eigenvectorBasis j
  rw [hij] at hi
  have hne : (hH.eigenvectorBasis j).ofLp ≠ 0 := fun h0 ↦ by
    have h1 := hH.eigenvectorBasis.norm_eq_one j
    rw [show hH.eigenvectorBasis j = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨c, hc⟩ := hJ.eq_smul_of_mulVec_eq hi hj hne
  have hvec : hH.eigenvectorBasis i = c • hH.eigenvectorBasis j :=
    WithLp.ofLp_injective 2 hc
  by_contra hij_ne
  have h1 : ⟪hH.eigenvectorBasis i, hH.eigenvectorBasis i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hH.eigenvectorBasis.norm_eq_one i, one_pow]
  nth_rw 2 [hvec] at h1
  rw [real_inner_smul_right, hH.eigenvectorBasis.orthonormal.2 hij_ne, mul_zero] at h1
  exact zero_ne_one h1

/-- All decreasing eigenvalues `hJ.isHermitian.eigenvalues₀` of a Jacobi matrix are distinct. -/
theorem IsJacobiMatrix.eigenvalues₀_injective {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) : Function.Injective hJ.isHermitian.eigenvalues₀ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  intro i j hij
  have h1 : hJ.isHermitian.eigenvalues (e i) = hJ.isHermitian.eigenvalues (e j) := by
    simpa [e, IsHermitian.eigenvalues] using hij
  exact e.injective (hJ.eigenvalues_injective h1)

/-- Strictly increasing enumeration of the `n` distinct real eigenvalues of a Jacobi matrix `J`,
defined by reversing `hJ.isHermitian.eigenvalues₀`. -/
noncomputable def IsJacobiMatrix.orderedEigenvalues {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) : Fin n → ℝ :=
  fun i ↦ hJ.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i.rev)

/-- Definitional equation for `Matrix.IsJacobiMatrix.orderedEigenvalues`. -/
theorem IsJacobiMatrix.orderedEigenvalues_def {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) :
    hJ.orderedEigenvalues =
      fun i ↦ hJ.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i.rev) := rfl

/-- The ordered eigenvalues of a Jacobi matrix are strictly increasing (`λ_0 < ⋯ < λ_{n-1}`). -/
theorem IsJacobiMatrix.orderedEigenvalues_strictMono {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) : StrictMono hJ.orderedEigenvalues := by
  have hmono : Monotone hJ.orderedEigenvalues := fun i j hij ↦
    hJ.isHermitian.eigenvalues₀_antitone (Fin.le_def.mpr (Fin.rev_le_rev.mpr hij))
  exact hmono.strictMono_of_injective fun i j hij ↦
    Fin.rev_injective (Fin.cast_injective _ (hJ.eigenvalues₀_injective hij))

/-- The ordered eigenvalues of a Jacobi matrix are injective. -/
theorem IsJacobiMatrix.orderedEigenvalues_injective {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) : Function.Injective hJ.orderedEigenvalues :=
  hJ.orderedEigenvalues_strictMono.injective

/-- Factorization of the characteristic polynomial of a Jacobi matrix over `orderedEigenvalues`. -/
theorem IsJacobiMatrix.charpoly_eq_prod_orderedEigenvalues {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) :
    J.charpoly = ∏ i : Fin n, (X - C (hJ.orderedEigenvalues i)) := by
  rw [hJ.isHermitian.charpoly_eq]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have h1 : (∏ i : Fin n, (X - C (hJ.isHermitian.eigenvalues i))) =
      ∏ k : Fin (Fintype.card (Fin n)), (X - C (hJ.isHermitian.eigenvalues₀ k)) :=
    (Fintype.prod_equiv e _ _ fun k ↦ by
      simp [e, IsHermitian.eigenvalues]).symm
  rw [h1]
  let σ : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    Fin.revPerm.trans (finCongr (Fintype.card_fin n).symm)
  exact (Fintype.prod_equiv σ (fun i ↦ X - C (hJ.orderedEigenvalues i)) _ fun k ↦ by
    simp [σ, orderedEigenvalues_def]).symm

/-- Normalized eigenvector corresponding to `hJ.orderedEigenvalues k`. -/
noncomputable def IsJacobiMatrix.orderedEigenvector {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) (k : Fin n) : EuclideanSpace ℝ (Fin n) :=
  hJ.isHermitian.eigenvectorBasis
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
      (Fin.cast (Fintype.card_fin n).symm k.rev))

/-- Definitional equation for `Matrix.IsJacobiMatrix.orderedEigenvector`. -/
theorem IsJacobiMatrix.orderedEigenvector_def {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) (k : Fin n) :
    hJ.orderedEigenvector k =
      hJ.isHermitian.eigenvectorBasis
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
          (Fin.cast (Fintype.card_fin n).symm k.rev)) := rfl

/-- `orderedEigenvector k` is an eigenvector of `J` with eigenvalue `orderedEigenvalues k`. -/
theorem IsJacobiMatrix.orderedEigenvector_mulVec {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) (k : Fin n) :
    J *ᵥ ⇑(hJ.orderedEigenvector k) = hJ.orderedEigenvalues k • ⇑(hJ.orderedEigenvector k) := by
  rw [IsJacobiMatrix.orderedEigenvector_def, IsJacobiMatrix.orderedEigenvalues_def]
  have h := hJ.isHermitian.mulVec_eigenvectorBasis
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
      (Fin.cast (Fintype.card_fin n).symm k.rev))
  simpa [IsHermitian.eigenvalues] using h

/-- The ordered eigenvectors form an orthonormal family in `EuclideanSpace ℝ (Fin n)`. -/
theorem IsJacobiMatrix.orderedEigenvector_orthonormal {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) : Orthonormal ℝ hJ.orderedEigenvector := by
  let σ : Fin n ≃ Fin n :=
    (Fin.revPerm.trans (finCongr (Fintype.card_fin n).symm)).trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
  rw [show hJ.orderedEigenvector = hJ.isHermitian.eigenvectorBasis ∘ σ from
    funext fun k ↦ hJ.orderedEigenvector_def k]
  exact hJ.isHermitian.eigenvectorBasis.orthonormal.comp _ σ.injective

private lemma aeval_mulVec_eigenvector {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} {μ : ℝ} {v : m → ℝ}
    (hv : A *ᵥ v = μ • v) (p : ℝ[X]) : (Polynomial.aeval A p) *ᵥ v = p.eval μ • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval_add, add_mulVec, hp, hq, add_smul]
  | monomial k c =>
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_one_mul, smul_mulVec]
    have hpow : ∀ r : ℕ, (A ^ r) *ᵥ v = μ ^ r • v := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [_root_.pow_succ, ← mulVec_mulVec, hv, mulVec_smul, ih, smul_smul, pow_succ']
    rw [hpow k, smul_smul]

private lemma sylvesterProjector_hermitian_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hinj : Function.Injective hA.eigenvalues) (j p q : Fin n) :
    sylvesterProjector Finset.univ hA.eigenvalues A j p q =
      (hA.eigenvectorBasis j) p * (hA.eigenvectorBasis j) q := by
  let b := hA.eigenvectorBasis
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single q (1 : ℝ))
  have hx : Pi.single q (1 : ℝ) = ∑ m : Fin n, (b m q) • ⇑(b m) := by
    have hrepr := (b.sum_repr' x).symm
    have hcoeff : ∀ m : Fin n, ⟪b m, x⟫_ℝ = b m q := fun m ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      simp [x, Pi.single_apply]
    simp_rw [hcoeff] at hrepr
    simpa [x] using congrArg WithLp.ofLp hrepr
  have hS : (sylvesterProjector Finset.univ hA.eigenvalues A j) *ᵥ Pi.single q (1 : ℝ) =
      b j q • ⇑(b j) := by
    rw [hx, mulVec_sum]
    have hterm : ∀ m : Fin n,
        (sylvesterProjector Finset.univ hA.eigenvalues A j) *ᵥ (b m q • ⇑(b m)) =
          if m = j then b j q • ⇑(b j) else 0 := fun m ↦ by
      rw [mulVec_smul, sylvesterProjector_def,
        aeval_mulVec_eigenvector (hA.mulVec_eigenvectorBasis m)
          (Lagrange.basis Finset.univ hA.eigenvalues j)]
      by_cases hmj : m = j
      · subst hmj
        rw [Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ _), one_smul]; simp [b]
      · rw [Lagrange.eval_basis_of_ne (Ne.symm hmj) (Finset.mem_univ _), zero_smul, smul_zero]
        simp [hmj]
    rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_ite_eq']
    simp
  have hp := congrFun hS p
  rw [mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul, mul_comm] at hp
  exact hp

private lemma derivative_nodal_eval_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (j : ι) :
    (Lagrange.nodal Finset.univ v).derivative.eval (v j) =
      ∏ i ∈ Finset.univ.erase j, (v j - v i) := by
  have hw1 := Lagrange.nodalWeight_eq_eval_derivative_nodal (s := Finset.univ) (v := v)
    (Finset.mem_univ j)
  have hw2 := Lagrange.nodalWeight_eq_eval_nodal_erase_inv (s := Finset.univ) (v := v) (i := j)
  have hderiv := inv_injective (hw1.symm.trans hw2)
  rw [hderiv, Lagrange.nodal_eq, eval_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

/-- **Eigenvector endpoint product formula**: for an `(N + 1) × (N + 1)` Jacobi matrix `J` and
eigenindex `j`, `u j 0 * u j (Fin.last N)` equals
`(∏ i : Fin N, J i.castSucc i.succ) / J.charpoly.derivative.eval (λ j)`. -/
theorem IsJacobiMatrix.eigenvector_endpoint_prod {N : ℕ}
    {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hJ : J.IsJacobiMatrix) (j : Fin (N + 1)) :
    let u := hJ.isHermitian.eigenvectorBasis
    let lam := hJ.isHermitian.eigenvalues
    (u j 0) * (u j (Fin.last N)) =
      (∏ i : Fin N, J i.castSucc i.succ) / (J.charpoly.derivative.eval (lam j)) := by
  dsimp only
  set hH := hJ.isHermitian
  set u := hH.eigenvectorBasis
  set lam := hH.eigenvalues
  set a : Fin (N + 1) → ℝ := diag J
  set b : Fin N → ℝ := fun i ↦ J i.castSucc i.succ
  have hJ_eq : J = symTridiag (N + 1) a b := by rw [hJ.eq_symTridiag]; rfl
  have hS := sylvesterProjector_hermitian_apply hH hJ.eigenvalues_injective j (Fin.last N) 0
  rw [mul_comm (u j (Fin.last N)) (u j 0)] at hS
  rw [← hS]
  have hnodal : J.charpoly = Lagrange.nodal Finset.univ lam := by
    rw [hH.charpoly_eq, Lagrange.nodal_eq]; simp only [RCLike.ofReal_real_eq_id, id_eq, lam]
  have hderiv : J.charpoly.derivative.eval (lam j) =
      ∏ i ∈ Finset.univ.erase j, (lam j - lam i) := by
    rw [hnodal]; exact derivative_nodal_eval_eq_prod lam j
  have hderiv_ne : J.charpoly.derivative.eval (lam j) ≠ 0 := by
    rw [hderiv]
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦
      sub_ne_zero.mpr (hJ.eigenvalues_injective.ne (Finset.mem_erase.mp hi).1.symm)
  set c : ℝ := (J.charpoly.derivative.eval (lam j))⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero hderiv_ne
  have hlead_lag : (Lagrange.basis Finset.univ lam j).leadingCoeff = c := by
    rw [Lagrange.leadingCoeff_basis hJ.eigenvalues_injective.injOn (Finset.mem_univ j)]
    exact hderiv.symm ▸ rfl
  have hdeg_lag : (Lagrange.basis Finset.univ lam j).natDegree = N := by
    rw [Lagrange.natDegree_basis hJ.eigenvalues_injective.injOn (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  set q : ℝ[X] := Lagrange.basis Finset.univ lam j - C c * jacobiRecPoly a b N
  have hq_deg : q.degree < (N : WithBot ℕ) := by
    by_cases hq0 : q = 0
    · rw [hq0, degree_zero]; exact WithBot.bot_lt_coe N
    · have h1 : (Lagrange.basis Finset.univ lam j).degree = (N : WithBot ℕ) := by
        rw [degree_eq_natDegree (Lagrange.basis_ne_zero hJ.eigenvalues_injective.injOn
          (Finset.mem_univ j)), hdeg_lag]
      have h2 : (C c * jacobiRecPoly a b N).degree = (N : WithBot ℕ) := by
        rw [degree_C_mul hc_ne, degree_eq_natDegree (monic_jacobiRecPoly a b N).ne_zero,
          natDegree_jacobiRecPoly]
      rw [← h1]
      exact degree_sub_lt_left (h1.trans h2.symm)
        (Lagrange.basis_ne_zero hJ.eigenvalues_injective.injOn (Finset.mem_univ j))
        (by rw [hlead_lag, leadingCoeff_mul, leadingCoeff_C,
          (monic_jacobiRecPoly a b N).leadingCoeff, mul_one])
  have haeval : sylvesterProjector Finset.univ lam J j (Fin.last N) 0 =
      ((Polynomial.aeval J (Lagrange.basis Finset.univ lam j)) *ᵥ Pi.single 0 1) (Fin.last N) := by
    rw [sylvesterProjector_def, mulVec_single_one, col_apply]
  rw [haeval, show Lagrange.basis Finset.univ lam j = C c * jacobiRecPoly a b N + q from
      (add_sub_cancel _ _).symm,
    map_add, add_mulVec, Pi.add_apply, hJ_eq,
    aeval_poly_mulVec_single_zero_apply_last_eq_zero_of_degree_lt a b hq_deg, add_zero,
    ← smul_eq_C_mul, map_smul, smul_mulVec, Pi.smul_apply, smul_eq_mul,
    aeval_jacobiRecPoly_mulVec_single_zero a b (Nat.lt_succ_self N), Pi.smul_apply, smul_eq_mul,
    show (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N from rfl, Pi.single_eq_same,
    mul_one, div_eq_inv_mul, ← hJ_eq]
  simp [c]

/-- **Eigenvector endpoint sign formula**: for the `k`-th ordered eigenvector
`u := hJ.orderedEigenvector k` of an `(N + 1) × (N + 1)` Jacobi matrix `J`,
`u 0 * u (Fin.last N)` equals `(-1)^(N - k)` times
`(∏ i, J i (i + 1)) / ∏_{i ≠ k} |λ_k - λ_i|`. -/
theorem IsJacobiMatrix.eigenvector_endpoint_sign {N : ℕ}
    {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hJ : J.IsJacobiMatrix) (k : Fin (N + 1)) :
    let u := hJ.orderedEigenvector k
    u 0 * u (Fin.last N) =
      (-1 : ℝ) ^ (N - k.val) *
        ((∏ i : Fin N, J i.castSucc i.succ) /
          ∏ i ∈ Finset.univ.erase k, |hJ.orderedEigenvalues k - hJ.orderedEigenvalues i|) := by
  dsimp only
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (N + 1))))
  set j : Fin (N + 1) := e (Fin.cast (Fintype.card_fin (N + 1)).symm k.rev)
  have hu : hJ.orderedEigenvector k = hJ.isHermitian.eigenvectorBasis j :=
    hJ.orderedEigenvector_def k
  have hlam : hJ.isHermitian.eigenvalues j = hJ.orderedEigenvalues k := by
    simp [j, e, IsJacobiMatrix.orderedEigenvalues_def, IsHermitian.eigenvalues]
  rw [hu, hJ.eigenvector_endpoint_prod j, hlam]
  have hderiv : J.charpoly.derivative.eval (hJ.orderedEigenvalues k) =
      ∏ i ∈ Finset.univ.erase k, (hJ.orderedEigenvalues k - hJ.orderedEigenvalues i) := by
    rw [hJ.charpoly_eq_prod_orderedEigenvalues, ← Lagrange.nodal_eq]
    exact derivative_nodal_eval_eq_prod hJ.orderedEigenvalues k
  rw [hderiv]
  let S_lt := (Finset.univ : Finset (Fin (N + 1))).filter fun i ↦ i < k
  let S_gt := (Finset.univ : Finset (Fin (N + 1))).filter fun i ↦ k < i
  have hsplit : Finset.univ.erase k = S_lt ∪ S_gt := by
    ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and, S_lt, S_gt]; exact ne_iff_lt_or_gt
  have hdisj : Disjoint S_lt S_gt := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ h1.not_gt h2
  have hprod_split : (∏ i ∈ Finset.univ.erase k,
        (hJ.orderedEigenvalues k - hJ.orderedEigenvalues i)) =
      (-1 : ℝ) ^ (N - k.val) *
        ∏ i ∈ Finset.univ.erase k, |hJ.orderedEigenvalues k - hJ.orderedEigenvalues i| := by
    rw [hsplit, Finset.prod_union hdisj, Finset.prod_union hdisj]
    have hlt : ∏ i ∈ S_lt, (hJ.orderedEigenvalues k - hJ.orderedEigenvalues i) =
        ∏ i ∈ S_lt, |hJ.orderedEigenvalues k - hJ.orderedEigenvalues i| :=
      Finset.prod_congr rfl fun i hi ↦ (abs_of_pos (sub_pos.mpr
        (hJ.orderedEigenvalues_strictMono (Finset.mem_filter.mp hi).2))).symm
    have hgt : ∏ i ∈ S_gt, (hJ.orderedEigenvalues k - hJ.orderedEigenvalues i) =
        (-1 : ℝ) ^ S_gt.card *
          ∏ i ∈ S_gt, |hJ.orderedEigenvalues k - hJ.orderedEigenvalues i| := by
      have hterm : ∀ i ∈ S_gt, hJ.orderedEigenvalues k - hJ.orderedEigenvalues i =
          (-1 : ℝ) * |hJ.orderedEigenvalues k - hJ.orderedEigenvalues i| := fun i hi ↦ by
        rw [abs_of_neg (sub_neg.mpr (hJ.orderedEigenvalues_strictMono
          (Finset.mem_filter.mp hi).2))]; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
    have hcard : S_gt.card = N - k.val := by
      rw [← Finset.card_range (N - k.val)]
      refine Finset.card_bij (fun i _ ↦ i.val - k.val - 1) ?_ ?_ ?_
      · intro i hi; have := (Finset.mem_filter.mp hi).2; rw [Finset.mem_range]; omega
      · intro i₁ hi₁ i₂ hi₂ heq
        have := (Finset.mem_filter.mp hi₁).2; have := (Finset.mem_filter.mp hi₂).2
        exact Fin.ext (by omega)
      · intro m hm; rw [Finset.mem_range] at hm
        exact ⟨⟨k.val + 1 + m, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.lt_def.mpr (show k.val < k.val + 1 + m by omega)⟩,
          by dsimp; omega⟩
    rw [hlt, hgt, hcard]; ring
  have hsq : (-1 : ℝ) ^ (N - k.val) * (-1 : ℝ) ^ (N - k.val) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hprod_split, mul_comm ((-1 : ℝ) ^ (N - k.val)), ← div_div, div_eq_mul_inv,
    inv_eq_of_mul_eq_one_right hsq, mul_comm]

end SpectrumAndEndpoint

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive `Fin 2` Jacobi matrix witness `symTridiag 2 ![0, 3] ![2]`, eigenvalues `-1 < 4`. -/
def jacobiWitnessFin2 : Matrix (Fin 2) (Fin 2) ℝ := symTridiag 2 ![0, 3] ![2]

theorem jacobiWitnessFin2_def : jacobiWitnessFin2 = symTridiag 2 ![0, 3] ![2] := rfl

theorem isJacobiMatrix_jacobiWitnessFin2 : jacobiWitnessFin2.IsJacobiMatrix := by
  rw [jacobiWitnessFin2_def, isJacobiMatrix_symTridiag_iff]
  intro i; fin_cases i; norm_num

/-- Explicit verification of recurrence polynomial, charpoly, strict eigenvalue ordering, and
endpoint product formula on `jacobiWitnessFin2`. -/
theorem jacobiWitnessFin2_spectral_properties :
    let hJ := isJacobiMatrix_jacobiWitnessFin2
    jacobiRecPoly ![0, 3] ![2] 2 = X ^ 2 - 3 * X - 4 ∧
      jacobiWitnessFin2.charpoly = (X + 1) * (X - 4) ∧
      hJ.orderedEigenvalues 0 = -1 ∧ hJ.orderedEigenvalues 1 = 4 ∧
      hJ.orderedEigenvalues 0 < hJ.orderedEigenvalues 1 ∧
      ∀ j : Fin 2,
        hJ.isHermitian.eigenvectorBasis j 0 * hJ.isHermitian.eigenvectorBasis j 1 =
          2 / (2 * hJ.isHermitian.eigenvalues j - 3) := by
  dsimp only
  set hJ := isJacobiMatrix_jacobiWitnessFin2
  have hrec : jacobiRecPoly ![0, 3] ![2] 2 = X ^ 2 - 3 * X - 4 := by
    rw [jacobiRecPoly_add_two, jacobiRecPoly_one, jacobiRecPoly_zero]
    simp [map_ofNat]; norm_num; ring
  have hchar : jacobiWitnessFin2.charpoly = (X + 1) * (X - 4) := by
    rw [jacobiWitnessFin2_def, ← jacobiRecPoly_last_eq_charpoly ![0, 3] ![2] (fun i ↦ by
      fin_cases i; norm_num), hrec]
    ring
  have htr : jacobiWitnessFin2.trace = 3 := by
    simp [jacobiWitnessFin2_def, Matrix.trace, Fin.sum_univ_two]
  have h01 : jacobiWitnessFin2 0 1 = 2 := by
    rw [jacobiWitnessFin2_def]; exact symTridiag_succ ![0, 3] ![2] 0
  have h10 : jacobiWitnessFin2 1 0 = 2 := by
    rw [jacobiWitnessFin2_def]; exact symTridiag_pred ![0, 3] ![2] 0
  have hdet : jacobiWitnessFin2.det = -4 := by
    rw [Matrix.det_fin_two, h01, h10, jacobiWitnessFin2_def]
    simp [symTridiag_apply_self]; norm_num
  have h25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmax : hJ.isHermitian.eigenvalues₀ 0 = 4 := by
    have hm := maxEigenvalue_fin_two_of_isSymm (isSymm_symTridiag 2 ![0, 3] ![2])
    rw [IsHermitian.maxEigenvalue_def] at hm
    change hJ.isHermitian.eigenvalues₀ 0 = _ at hm
    rw [hm, ← jacobiWitnessFin2_def, htr, hdet]; norm_num [h25]
  have hmin : hJ.isHermitian.eigenvalues₀ 1 = -1 := by
    have hm := minEigenvalue_fin_two_of_isSymm (isSymm_symTridiag 2 ![0, 3] ![2])
    rw [IsHermitian.minEigenvalue_eq_eigenvalues₀_last] at hm
    change hJ.isHermitian.eigenvalues₀ 1 = _ at hm
    rw [hm, ← jacobiWitnessFin2_def, htr, hdet]; norm_num [h25]
  refine ⟨hrec, hchar, by rw [IsJacobiMatrix.orderedEigenvalues_def]; exact hmin,
    by rw [IsJacobiMatrix.orderedEigenvalues_def]; exact hmax,
    hJ.orderedEigenvalues_strictMono (by decide), fun j ↦ ?_⟩
  have hprod := hJ.eigenvector_endpoint_prod j
  have hderiv : jacobiWitnessFin2.charpoly.derivative = 2 * X - 3 := by
    rw [hchar]; simp [derivative_mul, derivative_add, derivative_sub]; ring
  rw [Fin.prod_univ_one] at hprod
  simpa [Fin.last, h01, hderiv, eval_sub, eval_mul, eval_X, eval_ofNat] using hprod

/-- Positive `Fin 3` Jacobi matrix witness `symTridiag 3 ![0, 0, 0] ![3, 4]`. -/
def jacobiWitnessFin3 : Matrix (Fin 3) (Fin 3) ℝ := symTridiag 3 ![0, 0, 0] ![3, 4]

theorem jacobiWitnessFin3_def : jacobiWitnessFin3 = symTridiag 3 ![0, 0, 0] ![3, 4] := rfl

theorem isJacobiMatrix_jacobiWitnessFin3 : jacobiWitnessFin3.IsJacobiMatrix := by
  rw [jacobiWitnessFin3_def, isJacobiMatrix_symTridiag_iff]
  intro i; fin_cases i <;> norm_num

/-- Explicit verification of recurrence polynomial, charpoly, strict ordering, and endpoint
product formula on `jacobiWitnessFin3`. -/
theorem jacobiWitnessFin3_spectral_properties :
    let hJ := isJacobiMatrix_jacobiWitnessFin3
    jacobiRecPoly ![0, 0, 0] ![3, 4] 3 = X ^ 3 - C 25 * X ∧
      jacobiWitnessFin3.charpoly = X * (X + 5) * (X - 5) ∧
      StrictMono hJ.orderedEigenvalues ∧
      ∀ j : Fin 3,
        hJ.isHermitian.eigenvectorBasis j 0 * hJ.isHermitian.eigenvectorBasis j 2 =
          12 / (3 * (hJ.isHermitian.eigenvalues j) ^ 2 - 25) := by
  dsimp only
  set hJ := isJacobiMatrix_jacobiWitnessFin3
  have hrec : jacobiRecPoly ![0, 0, 0] ![3, 4] 3 = X ^ 3 - C 25 * X := by
    rw [jacobiRecPoly_add_two, jacobiRecPoly_add_two, jacobiRecPoly_one, jacobiRecPoly_zero]
    simp [map_ofNat]; norm_num; ring
  have hchar : jacobiWitnessFin3.charpoly = X * (X + 5) * (X - 5) := by
    rw [jacobiWitnessFin3_def, ← jacobiRecPoly_last_eq_charpoly ![0, 0, 0] ![3, 4] (fun i ↦ by
      fin_cases i <;> norm_num), hrec]
    simp only [map_ofNat]; ring
  refine ⟨hrec, hchar, hJ.orderedEigenvalues_strictMono, fun j ↦ ?_⟩
  have hprod := hJ.eigenvector_endpoint_prod j
  have hderiv : jacobiWitnessFin3.charpoly.derivative = 3 * X ^ 2 - 25 := by
    rw [hchar]; simp [derivative_mul, derivative_add, derivative_sub]; ring
  have h01 : jacobiWitnessFin3 (Fin.castSucc 0) (Fin.succ 0) = 3 := by
    rw [jacobiWitnessFin3_def]; exact symTridiag_succ ![0, 0, 0] ![3, 4] 0
  have h12 : jacobiWitnessFin3 (Fin.castSucc 1) (Fin.succ 1) = 4 := by
    rw [jacobiWitnessFin3_def]; exact symTridiag_succ ![0, 0, 0] ![3, 4] 1
  rw [Fin.prod_univ_two, h01, h12, hderiv] at hprod
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at hprod
  simpa [Fin.last] using (by norm_num at hprod ⊢; exact hprod)

/-- Negative sharpness witness: `symTridiag 2 0 0` fails `IsJacobiMatrix` (zero subdiagonal) and
has non-injective `eigenvalues`. -/
theorem not_isJacobiMatrix_zero_fin2 :
    let J := symTridiag 2 (fun _ ↦ 0) (fun _ ↦ 0)
    ¬ J.IsJacobiMatrix ∧
      ¬ Function.Injective (isHermitian_symTridiag 2 (fun _ ↦ 0) (fun _ ↦ 0)).eigenvalues := by
  dsimp only
  refine ⟨fun h ↦ lt_irrefl 0 ((isJacobiMatrix_symTridiag_iff 2 _ _).mp h 0), fun hinj ↦ ?_⟩
  have heig := (isHermitian_symTridiag 2 (fun _ ↦ 0) (fun _ ↦ 0)).eigenvalues_eq_zero_iff.mpr
    (symTridiag_zero 2)
  exact absurd (hinj (a₁ := 0) (a₂ := 1) (by simp [heig])) (by decide)

end Witnesses

end Matrix
