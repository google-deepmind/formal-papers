/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SpectralSmoothness.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Jordan–Wielandt Dilation, Hyperoctahedral-to-Symmetric Extension, and Sharpness Counterexamples

Standard Lean axioms algebraic, combinatorial, and analytic reductions for singular-value smoothness
and hypothesis-sharpness counterexamples on `selfAdjoint (Matrix (Fin n) (Fin n) ℝ)` and
`Matrix (Fin n) (Fin m) ℝ` (entrywise supremum norm via `Matrix.Norms.Elementwise`), building on
`PaperLib.Analysis.Matrix.SpectralSmoothness.Basic`:

1. **Jordan–Wielandt symmetric block dilation and ordered spectrum ($m \le n$)**:
   `PaperLib.Matrix.jordanWielandtCLM`, `PaperLib.Matrix.jordanWielandtVecCLM`, and
   `PaperLib.Matrix.selfAdjointEigenvalues_jordanWielandtCLM`.
2. **Combinatorial hyperoctahedral-to-symmetric $C^p$ extension ($m \le n$)**:
   `PaperLib.Matrix.exists_perm_invariant_contDiff_comp_jordanWielandtVecCLM` and
   `PaperLib.Matrix.exists_perm_invariant_contDiff_comp_jordanWielandtCLM`.
3. **Hypothesis-sharpness counterexamples**:
   `PaperLib.Matrix.not_differentiableAt_selfAdjointEigenvalues_apply_zero` and
   `PaperLib.Matrix.contDiff_top_coord_zero_and_not_differentiableAt_selfAdjointEigenvalues`
   (necessity of $S_n$-invariance on $\mathcal{S}_2(\mathbb{R})$), together with
   `PaperLib.Matrix.sharpness_singularValueVec_fin_one_fin_two` (necessity of $m \le n$ on
   $\mathbb{R}^{1 \times 2}$).

## Main definitions

- `PaperLib.Matrix.jordanWielandtCLM`, `PaperLib.Matrix.jordanWielandtVecCLM`

## Main results

- `PaperLib.Matrix.selfAdjointEigenvalues_jordanWielandtCLM`
- `PaperLib.Matrix.exists_perm_invariant_contDiff_comp_jordanWielandtVecCLM`,
  `PaperLib.Matrix.exists_perm_invariant_contDiff_comp_jordanWielandtCLM`
- `PaperLib.Matrix.not_differentiableAt_selfAdjointEigenvalues_apply_zero`,
  `PaperLib.Matrix.contDiff_top_coord_zero_and_not_differentiableAt_selfAdjointEigenvalues`,
  `PaperLib.Matrix.sharpness_singularValueVec_fin_one_fin_two`

## References

- R. Bhatia, *Matrix Analysis*, Springer, 1997 (DOI: `10.1007/978-1-4612-0653-8`).
- R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991
  (DOI: `10.1017/cbo9780511840371`).
- G. Golub and W. Kahan, "Calculating the Singular Values and Pseudo-Inverse of a Matrix",
  *J. Soc. Ind. Appl. Math. Ser. B Numer. Anal.* 2(2) (1965), 205–224 (DOI: `10.1137/0702016`).
- A. S. Lewis and H. S. Sendov, "Nonsmooth Analysis of Singular Values. Part I: Theory",
  *Set-Valued Anal.* 13 (2005), 213–241 (DOI: `10.1007/s11228-004-7197-7`).
-/

public section

open Filter Function Matrix Metric Set Topology
open scoped ComplexOrder ContDiff Matrix.Norms.Elementwise

namespace PaperLib.Matrix

/-! ### Section 1: Jordan–Wielandt Dilation & Hyperoctahedral-to-Symmetric Extension -/

section JordanWielandtAndExtension

/-- The continuous $\mathbb{R}$-linear Jordan–Wielandt symmetric block dilation
$J : \mathbb{R}^{n \times m} \to \mathcal{S}_{n+m}(\mathbb{R})$. -/
noncomputable def jordanWielandtCLM (n m : ℕ) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] selfAdjoint (Matrix (Fin (n + m)) (Fin (n + m)) ℝ) where
  toFun X := ⟨(Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) X Xᵀ
      (0 : Matrix (Fin m) (Fin m) ℝ)).reindex finSumFinEquiv finSumFinEquiv,
    isSelfAdjoint_iff.mpr (by simp [star_eq_conjTranspose, Matrix.fromBlocks_transpose])⟩
  map_add' X Y := Subtype.ext <| by
    change (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) (X + Y) (X + Y)ᵀ 0).reindex
        finSumFinEquiv finSumFinEquiv =
      (Matrix.fromBlocks 0 X Xᵀ 0).reindex finSumFinEquiv finSumFinEquiv +
        (Matrix.fromBlocks 0 Y Yᵀ 0).reindex finSumFinEquiv finSumFinEquiv
    ext a b; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
    rcases finSumFinEquiv.symm a with i | j <;> rcases finSumFinEquiv.symm b with i' | j' <;> simp
  map_smul' r X := Subtype.ext <| by
    change (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) (r • X) (r • X)ᵀ 0).reindex
        finSumFinEquiv finSumFinEquiv =
      r • (Matrix.fromBlocks 0 X Xᵀ 0).reindex finSumFinEquiv finSumFinEquiv
    ext a b; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply]
    rcases finSumFinEquiv.symm a with i | j <;> rcases finSumFinEquiv.symm b with i' | j' <;> simp
  cont := Continuous.subtype_mk (continuous_pi fun a ↦ continuous_pi fun b ↦ by
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.transpose_apply] <;> fun_prop) _

theorem jordanWielandtCLM_def (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) :
    jordanWielandtCLM n m X = ⟨(Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) X Xᵀ
      (0 : Matrix (Fin m) (Fin m) ℝ)).reindex finSumFinEquiv finSumFinEquiv,
        isSelfAdjoint_iff.mpr (by simp [star_eq_conjTranspose, Matrix.fromBlocks_transpose])⟩ := by
  rfl

@[simp, grind =] theorem coe_jordanWielandtCLM {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    (jordanWielandtCLM n m X : Matrix (Fin (n + m)) (Fin (n + m)) ℝ) =
      (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) X Xᵀ
        (0 : Matrix (Fin m) (Fin m) ℝ)).reindex finSumFinEquiv finSumFinEquiv := by rfl

/-- When $m \le n$, the continuous $\mathbb{R}$-linear signed spectral embedding
$\iota_{n,m} : \mathbb{R}^m \to \mathbb{R}^{n+m}$ sending $(y_0, \dots, y_{m-1})$ to
$(y_0, \dots, y_{m-1}, 0_{n-m}, -y_{m-1}, \dots, -y_0)$. -/
noncomputable def jordanWielandtVecCLM {n m : ℕ} (hmn : m ≤ n) :
    (Fin m → ℝ) →L[ℝ] (Fin (n + m) → ℝ) where
  toFun y a := match finSumFinEquiv.symm a with
    | Sum.inl i => ∑ j : Fin m, rectDiagCLM hmn y i j | Sum.inr j => -y j.rev
  map_add' y₁ y₂ := by
    ext a; dsimp only [Pi.add_apply]; rcases finSumFinEquiv.symm a with i | j
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [map_add, Matrix.add_apply]
    · simp; ring
  map_smul' r y := by
    ext a; dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rcases finSumFinEquiv.symm a with i | j <;> simp [Finset.mul_sum]
  cont := continuous_pi fun a ↦ by rcases finSumFinEquiv.symm a with i | j <;> dsimp only <;>
    fun_prop

theorem jordanWielandtVecCLM_def {n m : ℕ} (hmn : m ≤ n) (y : Fin m → ℝ) :
    jordanWielandtVecCLM hmn y = fun a : Fin (n + m) ↦ match finSumFinEquiv.symm a with
      | Sum.inl i => ∑ j : Fin m, rectDiagCLM hmn y i j | Sum.inr j => -y j.rev := by rfl

@[simp, grind =] theorem jordanWielandtVecCLM_apply {n m : ℕ} (hmn : m ≤ n) (y : Fin m → ℝ)
    (a : Fin (n + m)) : jordanWielandtVecCLM hmn y a =
      if ha : (a : ℕ) < m then y ⟨a, ha⟩ else if han : (a : ℕ) < n then 0
      else -y ⟨n + m - 1 - a, by have := a.isLt; omega⟩ := by
  rw [jordanWielandtVecCLM_def]; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective a
  · simp only [Equiv.symm_apply_apply]
    have hin : (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin m) : ℕ) = i := by simp
    by_cases hi : (i : ℕ) < m
    · have him : (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin m) : ℕ) < m := hin ▸ hi
      rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin m)
        (fun k _ hk ↦ by simp [rectDiagCLM_apply, show i ≠ Fin.castLE hmn k from fun h ↦
          hk (Fin.ext (by simpa using congr_arg Fin.val h.symm))])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      have hcast : Fin.castLE hmn ⟨i, hi⟩ = i := Fin.ext rfl
      simp only [rectDiagCLM_apply, hcast, ↓reduceIte, him, ↓reduceDIte]; congr 1
    · have hnim : ¬ (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin m) : ℕ) < m := hin ▸ hi
      have hlt_n : (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin m) : ℕ) < n := hin ▸ i.isLt
      simp only [hnim, hlt_n, ↓reduceDIte]; exact Finset.sum_eq_zero fun k _ ↦ by
        simp [rectDiagCLM_apply, show i ≠ Fin.castLE hmn k from fun h ↦ hi (h ▸ k.isLt)]
  · have hge_m : ¬ (finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin m) : ℕ) < m := by
      simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]; omega
    have hge_n : ¬ (finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin m) : ℕ) < n := by
      simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]; omega
    simp only [Equiv.symm_apply_apply, hge_m, hge_n, ↓reduceDIte, neg_inj]; congr 1; apply Fin.ext
    simp only [Fin.val_rev, finSumFinEquiv_apply_right, Fin.val_natAdd]; omega

/-- If $y \in \mathbb{R}^m$ is nonincreasing and nonnegative and $m \le n$, then
`jordanWielandtVecCLM hmn y` is nonincreasing (`Antitone`). -/
theorem antitone_jordanWielandtVecCLM {n m : ℕ} (hmn : m ≤ n) {y : Fin m → ℝ}
    (hy_anti : Antitone y) (hy_nn : ∀ j, 0 ≤ y j) : Antitone (jordanWielandtVecCLM hmn y) := by
  intro a₁ a₂ hle
  have ha₁_lt := a₁.isLt; have ha₂_lt := a₂.isLt; have hle_nat : (a₁ : ℕ) ≤ a₂ := hle
  simp only [jordanWielandtVecCLM_apply]; by_cases h₁m : (a₁ : ℕ) < m
  · simp only [h₁m, ↓reduceDIte]; by_cases h₂m : (a₂ : ℕ) < m
    · simp only [h₂m, ↓reduceDIte]; exact hy_anti hle
    · simp only [h₂m, ↓reduceDIte]; split_ifs
      · exact hy_nn _
      · linarith [hy_nn ⟨a₁, h₁m⟩, hy_nn ⟨n + m - 1 - a₂, by omega⟩]
  · have h₂m : ¬ (a₂ : ℕ) < m := by omega
    simp only [h₁m, h₂m, ↓reduceDIte]; by_cases h₁n : (a₁ : ℕ) < n
    · simp only [h₁n, ↓reduceDIte]; split_ifs
      · exact le_rfl
      · linarith [hy_nn ⟨n + m - 1 - a₂, by omega⟩]
    · have h₂n : ¬ (a₂ : ℕ) < n := by omega
      simp only [h₁n, h₂n, ↓reduceDIte, neg_le_neg_iff]
      exact hy_anti (show (⟨n + m - 1 - a₂, by omega⟩ : Fin m) ≤ ⟨n + m - 1 - a₁, by omega⟩ by
        simp only [Fin.mk_le_mk]; omega)

/-- **Ordered eigenvalue spectrum of the Jordan–Wielandt dilation ($m \le n$)**. -/
@[simp, grind =] theorem selfAdjointEigenvalues_jordanWielandtCLM {n m : ℕ} (hmn : m ≤ n)
    (X : Matrix (Fin n) (Fin m) ℝ) : selfAdjointEigenvalues (jordanWielandtCLM n m X) =
      jordanWielandtVecCLM hmn (singularValueVec X) := by
  let s := singularValueVec X; let c : ℝ := (√2)⁻¹
  obtain ⟨U, V, _, hUtU, _, hVtV, hsvd⟩ := exists_orth_mul_rectDiagCLM_singularValueVec hmn X
  have hc_sq : c ^ 2 = (2 : ℝ)⁻¹ := by
    simp only [c, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < m then c else 1
  let B : Matrix (Fin n) (Fin m) ℝ := rectDiagCLM hmn fun _ ↦ c
  let C : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun _ : Fin m ↦ -c
  let Q₀ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := Matrix.fromBlocks A B Bᵀ C
  have hAB : A * B + B * C = 0 := by
    ext i j; simp only [Matrix.add_apply, Matrix.zero_apply, A, B, C, Matrix.diagonal_mul,
      Matrix.mul_diagonal, rectDiagCLM_apply]; by_cases hij : i = Fin.castLE hmn j
    · subst hij; simp only [Fin.val_castLE, j.isLt, ↓reduceIte]; ring
    · simp [hij]
  have hQ₀_mul : Q₀ * Q₀ = 1 := by
    rw [← Matrix.fromBlocks_one]; simp only [Q₀, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    refine ⟨?_, hAB, ?_, ?_⟩
    · rw [show A * A = Matrix.diagonal fun i : Fin n ↦ (if (i : ℕ) < m then c else 1) ^ 2 by
        dsimp only [A]; rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring,
        rectDiagCLM_mul_transpose, Matrix.diagonal_add, ← Matrix.diagonal_one]; congr 1; ext i
      by_cases hi : (i : ℕ) < m <;> simp [hi, ← sq, hc_sq]; norm_num
    · simpa [A, C, Matrix.transpose_add, Matrix.transpose_mul, Matrix.diagonal_transpose] using
        congr_arg Matrix.transpose hAB
    · rw [transpose_rectDiagCLM_mul, show C * C = Matrix.diagonal fun _ : Fin m ↦ c ^ 2 by
        dsimp only [C]; rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j; ring,
        Matrix.diagonal_add, ← Matrix.diagonal_one]; congr 1; ext j; simp [← sq, hc_sq]; norm_num
  let d₁ : Fin n → ℝ := fun i ↦ if hi : (i : ℕ) < m then s ⟨i, hi⟩ else 0
  let d₂ : Fin m → ℝ := fun j ↦ -s j; let d : Fin n ⊕ Fin m → ℝ := Sum.elim d₁ d₂
  let R : Matrix (Fin n) (Fin m) ℝ := rectDiagCLM hmn s
  let Dblock : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := Matrix.fromBlocks 0 R Rᵀ 0
  have hQD : Q₀ * Matrix.diagonal d = Dblock * Q₀ := by
    rw [show Matrix.diagonal d = Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) by
      ext a b; cases a <;> cases b <;> simp [d, Matrix.diagonal_apply]]
    simp only [Q₀, Dblock, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.fromBlocks_inj]; refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show A * Matrix.diagonal d₁ = Matrix.diagonal fun i : Fin n ↦
        (if (i : ℕ) < m then c else 1) * d₁ i by dsimp only [A]; rw [Matrix.diagonal_mul_diagonal],
        rectDiagCLM_mul_transpose]; congr 1; ext i
      by_cases hi : (i : ℕ) < m <;> simp [d₁, hi, mul_comm]
    · ext i j; simp only [B, R, C, d₂, Matrix.mul_diagonal, rectDiagCLM_apply]; split_ifs <;> ring
    · ext j i; simp only [B, R, A, d₁, Matrix.mul_diagonal, Matrix.transpose_apply,
        rectDiagCLM_apply]; by_cases hij : i = Fin.castLE hmn j
      · subst hij; simp only [Fin.val_castLE, j.isLt, ↓reduceDIte, ↓reduceIte, Fin.eta]; ring
      · simp [hij]
    · rw [show C * Matrix.diagonal d₂ = Matrix.diagonal fun j ↦ -c * d₂ j by
        simp [C, Matrix.diagonal_mul_diagonal], transpose_rectDiagCLM_mul]
      congr 1; ext j; simp [d₂]; ring
  have hQ₀_diag : Q₀ * Matrix.diagonal d * Q₀ = Dblock := by
    rw [hQD, Matrix.mul_assoc, hQ₀_mul, Matrix.mul_one]
  let W₀ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := Matrix.fromBlocks U 0 0 V
  have hW₀tW₀ : W₀ᵀ * W₀ = 1 := by simp [W₀, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, hUtU, hVtV, Matrix.fromBlocks_one]
  have hJW_blocks : Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) X Xᵀ
      (0 : Matrix (Fin m) (Fin m) ℝ) = W₀ * Dblock * W₀ᵀ := by
    rw [hsvd]; simp [W₀, Dblock, R, s, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.transpose_mul, Matrix.mul_assoc]
  let e : Fin (n + m) ≃ (Fin n ⊕ Fin m) :=
    finSumFinEquiv.symm.trans ((Equiv.refl (Fin n)).sumCongr Fin.revPerm)
  have hd_perm : d ∘ e = jordanWielandtVecCLM hmn s := by
    ext a; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective a
    · simp [e, d, d₁, jordanWielandtVecCLM_apply, i.isLt]
    · have hge_m : ¬ (finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin m) : ℕ) < m := by
        simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]; omega
      have hge_n : ¬ (finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin m) : ℕ) < n := by
        simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]; omega
      simp only [Function.comp_apply, e, Equiv.trans_apply, Equiv.symm_apply_apply,
        Equiv.sumCongr_apply, Sum.map_inr, d, Sum.elim_inr, d₂, jordanWielandtVecCLM_apply, hge_m,
        hge_n, ↓reduceDIte, neg_inj]; congr 1; apply Fin.ext; simp only [Fin.revPerm_apply,
          Fin.val_rev, finSumFinEquiv_apply_right, Fin.val_natAdd]; omega
  rw [← selfAdjointEigenvalues_diagSelfAdjointCLM_of_antitone
      (antitone_jordanWielandtVecCLM hmn (antitone_singularValueVec X) (singularValueVec_nonneg X)),
    selfAdjointEigenvalues_eq_iff_charpoly_eq, coe_jordanWielandtCLM, coe_diagSelfAdjointCLM,
    Matrix.charpoly_reindex, hJW_blocks, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hW₀tW₀,
    Matrix.one_mul, ← hQ₀_diag, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQ₀_mul,
    Matrix.one_mul, Matrix.charpoly_diagonal, Matrix.charpoly_diagonal, ← hd_perm]
  exact (Equiv.prod_comp e fun x ↦ Polynomial.X - Polynomial.C (d x)).symm

private abbrev ModelIdx (d r : ℕ) : Type := Fin d ⊕ (Fin r × ℤˣ)

private def modelEquiv {n m : ℕ} (hmn : m ≤ n) : ModelIdx (n - m) m ≃ Fin (n + m) where
  toFun
    | Sum.inl z => ⟨m + z, by omega⟩
    | Sum.inr (j, s) => if s = 1 then ⟨j, by omega⟩ else ⟨n + m - 1 - j, by omega⟩
  invFun a := if ha : (a : ℕ) < m then Sum.inr (⟨a, ha⟩, 1)
    else if han : (a : ℕ) < n then Sum.inl ⟨a - m, by omega⟩
    else Sum.inr (⟨n + m - 1 - a, by have := a.isLt; omega⟩, -1)
  left_inv x := by
    rcases x with z | ⟨j, s⟩
    · have h1 : ¬ m + (z : ℕ) < m := by omega
      have h2 : m + (z : ℕ) < n := by omega
      simp only [h1, h2, ↓reduceDIte, Sum.inl.injEq]; apply Fin.ext; simp
    · rcases Int.units_eq_one_or s with rfl | rfl
      · simp only [↓reduceIte, j.isLt, ↓reduceDIte, Fin.eta]
      · have hne : (-1 : ℤˣ) ≠ 1 := by decide
        have h1 : ¬ n + m - 1 - (j : ℕ) < m := by omega
        have h2 : ¬ n + m - 1 - (j : ℕ) < n := by omega
        simp only [hne, ↓reduceIte, h1, h2, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, and_true]
        apply Fin.ext; dsimp only; omega
  right_inv a := by
    have ha_lt := a.isLt; by_cases ha : (a : ℕ) < m
    · simp [ha]
    · by_cases han : (a : ℕ) < n
      · simp only [ha, han, ↓reduceDIte]; apply Fin.ext; dsimp only; omega
      · have hne : (-1 : ℤˣ) ≠ 1 := by decide
        simp only [ha, han, ↓reduceDIte, hne, ↓reduceIte]; apply Fin.ext; dsimp only; omega

private noncomputable def evalModelCLM (d r : ℕ) : (Fin r → ℝ) →L[ℝ] (ModelIdx d r → ℝ) where
  toFun u | Sum.inl _ => 0 | Sum.inr (l, s) => (s : ℝ) * u l
  map_add' _ _ := by ext x; rcases x with z | ⟨l, s⟩ <;> simp [mul_add]
  map_smul' _ _ := by ext x; rcases x with z | ⟨l, s⟩ <;> simp [mul_left_comm]
  cont := continuous_pi fun
    | Sum.inl _ => continuous_const
    | Sum.inr (l, _) => continuous_const.mul (continuous_apply l)

private lemma jordanWielandtVecCLM_comp_modelEquiv {n m : ℕ} (hmn : m ≤ n) (y : Fin m → ℝ) :
    jordanWielandtVecCLM hmn y ∘ modelEquiv hmn = evalModelCLM (n - m) m y := by
  ext x; rcases x with z | ⟨j, s⟩
  · have h1 : ¬ m + (z : ℕ) < m := by omega
    have h2 : m + (z : ℕ) < n := by omega
    simp [modelEquiv, evalModelCLM, jordanWielandtVecCLM_apply, h1, h2]
  · rcases Int.units_eq_one_or s with rfl | rfl
    · simp [modelEquiv, evalModelCLM, jordanWielandtVecCLM_apply, j.isLt]
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      have h1 : ¬ n + m - 1 - (j : ℕ) < m := by omega
      have h2 : ¬ n + m - 1 - (j : ℕ) < n := by omega
      simp only [Function.comp_apply, modelEquiv, Equiv.coe_fn_mk, hne, ↓reduceIte,
        jordanWielandtVecCLM_apply, h1, h2, ↓reduceDIte, evalModelCLM,
        ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one, neg_one_mul, neg_inj]; congr 1; apply Fin.ext; dsimp only; omega

private def pairOf {d r : ℕ} : ModelIdx d r → Option (Fin r)
  | Sum.inl _ => none | Sum.inr (j, _) => some j

private def activePairs {d r k : ℕ} (φ : Fin k ↪ ModelIdx d r) : Finset (Fin r) :=
  Finset.univ.filter fun j ↦ ∃ i : Fin k, pairOf (φ i) = some j

private lemma activePairs_eq_biUnion {d r k : ℕ} (φ : Fin k ↪ ModelIdx d r) :
    activePairs φ = Finset.univ.biUnion fun i : Fin k ↦
      match pairOf (φ i) with | none => ∅ | some j => {j} := by
  ext j; simp only [activePairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, by rw [hi]; simp⟩, fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩⟩
  cases h : pairOf (φ i) <;> simp [h] at hi; exact congr_arg some hi.symm

private lemma card_activePairs_le {d r k : ℕ} (φ : Fin k ↪ ModelIdx d r) :
    (activePairs φ).card ≤ k := by
  let g (i : Fin k) : Finset (Fin r) := match pairOf (φ i) with | none => ∅ | some j => {j}
  calc (activePairs φ).card = (Finset.univ.biUnion g).card := by rw [activePairs_eq_biUnion]
    _ ≤ ∑ i : Fin k, (g i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ ↦ by
        dsimp only [g]; cases pairOf (φ i) <;> simp
    _ = k := by simp

private def liftTop {d m k : ℕ} (p : (Fin k ↪ Fin m) × (Fin k → ℤˣ)) : Fin k ↪ ModelIdx d m :=
  ⟨fun i ↦ Sum.inr (p.1 i, p.2 i), fun _ _ h ↦ p.1.injective (Prod.mk.inj (Sum.inr.inj h)).1⟩

@[simp] private lemma liftTop_apply {d m k : ℕ} (p : (Fin k ↪ Fin m) × (Fin k → ℤˣ)) (i : Fin k) :
    liftTop (d := d) p i = Sum.inr (p.1 i, p.2 i) := rfl

private lemma activePairs_liftTop {d m k : ℕ} (p : (Fin k ↪ Fin m) × (Fin k → ℤˣ)) :
    activePairs (liftTop (d := d) p) = Finset.univ.image p.1 := by ext j; simp [activePairs, pairOf]

private lemma exists_liftTop_of_card_eq (d m k : ℕ) (φ : Fin k ↪ ModelIdx d m)
    (hφ : (activePairs φ).card = k) : ∃ p : (Fin k ↪ Fin m) × (Fin k → ℤˣ), liftTop p = φ := by
  let g (i : Fin k) : Finset (Fin m) := match pairOf (φ i) with | none => ∅ | some j => {j}
  have hcard_le (i : Fin k) : (g i).card ≤ 1 := by dsimp only [g]; cases pairOf (φ i) <;> simp
  have hinr (i : Fin k) : ∃ q : Fin m × ℤˣ, φ i = Sum.inr q := by
    rcases hφi : φ i with z | q
    · exfalso; have hlt : ∑ x : Fin k, (g x).card < ∑ _x : Fin k, 1 := Finset.sum_lt_sum
        (fun x _ ↦ hcard_le x) ⟨i, Finset.mem_univ i, by simp [g, hφi, pairOf]⟩
      have hle : k ≤ ∑ x : Fin k, (g x).card :=
        calc k = (activePairs φ).card := hφ.symm
          _ = (Finset.univ.biUnion g).card := by rw [activePairs_eq_biUnion]
          _ ≤ ∑ x : Fin k, (g x).card := Finset.card_biUnion_le
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt
      omega
    · exact ⟨q, rfl⟩
  choose q hq using hinr; let ψ₀ : Fin k → Fin m := fun i ↦ (q i).1
  have himg : Finset.univ.image ψ₀ = activePairs φ := by
    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, activePairs, Finset.mem_filter]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by rw [hq i, ← hi]; rfl⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, by rw [hq i] at hi; exact Option.some.inj hi⟩⟩
  have hinj : Function.Injective ψ₀ := by
    rw [← Set.injOn_univ, ← Finset.coe_univ]
    exact Finset.injOn_of_card_image_eq (by rw [himg, hφ, Finset.card_fin])
  exact ⟨(⟨ψ₀, hinj⟩, fun i ↦ (q i).2), Function.Embedding.ext fun i ↦ (hq i).symm⟩

private abbrev BSet (d k r : ℕ) : Type := {β : Fin k ↪ ModelIdx d r // activePairs β = Finset.univ}

private def liftPsi {d r m : ℕ} (ψ : Fin r ↪ Fin m) : ModelIdx d r ↪ ModelIdx d m where
  toFun | Sum.inl z => Sum.inl z | Sum.inr (l, s) => Sum.inr (ψ l, s)
  inj' x₁ x₂ h := by
    rcases x₁ with z₁ | ⟨l₁, s₁⟩ <;> rcases x₂ with z₂ | ⟨l₂, s₂⟩ <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h ⊢
    · exact h
    · exact ⟨ψ.injective h.1, h.2⟩

@[simp] private lemma liftPsi_inl {d r m : ℕ} (ψ : Fin r ↪ Fin m) (z : Fin d) :
    liftPsi ψ (Sum.inl z) = Sum.inl z := rfl

@[simp] private lemma liftPsi_inr {d r m : ℕ} (ψ : Fin r ↪ Fin m) (l : Fin r) (s : ℤˣ) :
    liftPsi (d := d) ψ (Sum.inr (l, s)) = Sum.inr (ψ l, s) := rfl

private lemma evalModel_comp_liftPsi {d r m : ℕ} (ψ : Fin r ↪ Fin m) (y : Fin m → ℝ) :
    evalModelCLM d m y ∘ liftPsi ψ = evalModelCLM d r (y ∘ ψ) := by
  ext x; rcases x with z | ⟨l, s⟩ <;> rfl

private lemma activePairs_trans_liftPsi {d k r m : ℕ} (ψ : Fin r ↪ Fin m) (β : BSet d k r) :
    activePairs (β.val.trans (liftPsi ψ)) = Finset.univ.image ψ := by
  ext j; simp only [activePairs, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.trans_apply, Finset.mem_image]; constructor
  · rintro ⟨i, hi⟩; rcases hβ : β.val i with z | ⟨l, s⟩
    · simp [hβ, pairOf] at hi
    · rw [hβ] at hi; exact ⟨l, Option.some.inj hi⟩
  · rintro ⟨l, rfl⟩; have hl : l ∈ activePairs β.val := by rw [β.property]; exact Finset.mem_univ l
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hl).2; rcases hβ : β.val i with z | ⟨l', s⟩
    · simp [hβ, pairOf] at hi
    · rw [hβ] at hi; cases Option.some.inj hi; exact ⟨i, by simp [hβ, pairOf]⟩

private def pullModel {d r m : ℕ} {S : Finset (Fin m)} (e : Fin r ≃ S) :
    ∀ x : ModelIdx d m, (∀ j s, x = Sum.inr (j, s) → j ∈ S) → ModelIdx d r
  | Sum.inl z, _ => Sum.inl z | Sum.inr (j, s), hx => Sum.inr (e.symm ⟨j, hx j s rfl⟩, s)

private lemma liftPsi_pullModel {d r m : ℕ} {S : Finset (Fin m)} (e₀ : Fin r ≃ S)
    (σ : Equiv.Perm (Fin r)) (ψ : Fin r ↪ Fin m) (hψ : ∀ l, ψ l = (e₀ (σ l)).val)
    (x : ModelIdx d m) (hx : ∀ j s, x = Sum.inr (j, s) → j ∈ S) :
    liftPsi ψ (pullModel (σ.trans e₀) x hx) = x := by
  rcases x with z | ⟨j, s⟩ <;> simp [pullModel, hψ]

private lemma card_fiber_liftPsi {d k r m : ℕ} (φ : Fin k ↪ ModelIdx d m)
    (hφ : (activePairs φ).card = r) :
    ((Finset.univ : Finset ((Fin r ↪ Fin m) × BSet d k r)).filter
      (fun p ↦ p.2.val.trans (liftPsi p.1) = φ)).card = Nat.factorial r := by
  classical
  let e₀ : Fin r ≃ activePairs φ :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hφ])
  have hmem (i : Fin k) : ∀ j s, φ i = Sum.inr (j, s) → j ∈ activePairs φ :=
    fun j _ hφi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, by rw [hφi]; rfl⟩
  let mkPair (σ : Equiv.Perm (Fin r)) : (Fin r ↪ Fin m) × BSet d k r := by
    let ψ : Fin r ↪ Fin m :=
      ⟨fun l ↦ (e₀ (σ l)).val, fun _ _ h ↦ σ.injective (e₀.injective (Subtype.ext h))⟩
    let βFun (i : Fin k) : ModelIdx d r := pullModel (σ.trans e₀) (φ i) (hmem i)
    have htrans (i : Fin k) : liftPsi ψ (βFun i) = φ i :=
      liftPsi_pullModel e₀ σ ψ (fun _ ↦ rfl) (φ i) (hmem i)
    let β : Fin k ↪ ModelIdx d r := ⟨βFun, fun _ _ h ↦ φ.injective (by rw [← htrans, ← htrans, h])⟩
    have hβ_act : activePairs β = Finset.univ := by
      ext l; simp only [activePairs, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp (e₀ (σ l)).property).2; refine ⟨i, ?_⟩
      have hlp : liftPsi ψ (β i) = φ i := htrans i; rcases hβi : β i with z | ⟨l', s⟩
      · rw [hβi, liftPsi_inl] at hlp; rw [← hlp] at hi; simp [pairOf] at hi
      · rw [hβi, liftPsi_inr] at hlp; rw [← hlp] at hi
        exact congr_arg some (σ.injective (e₀.injective (Subtype.ext (Option.some.inj hi))))
    exact (ψ, ⟨β, hβ_act⟩)
  have hmk_mem (σ : Equiv.Perm (Fin r)) : mkPair σ ∈
      (Finset.univ : Finset ((Fin r ↪ Fin m) × BSet d k r)).filter
        (fun p ↦ p.2.val.trans (liftPsi p.1) = φ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.Embedding.ext fun i ↦
      liftPsi_pullModel e₀ σ (mkPair σ).1 (fun _ ↦ rfl) (φ i) (hmem i)⟩
  have hmk_inj : Function.Injective mkPair := fun σ₁ σ₂ h ↦ by
    ext l; exact congr_arg Fin.val (e₀.injective (Subtype.ext (congr_arg (fun p ↦ p.1 l) h)))
  have hmk_surj : ∀ p ∈ (Finset.univ : Finset ((Fin r ↪ Fin m) × BSet d k r)).filter
      (fun p ↦ p.2.val.trans (liftPsi p.1) = φ), ∃ σ : Equiv.Perm (Fin r), mkPair σ = p := by
    rintro ⟨ψ, β⟩ hp; have htrans : β.val.trans (liftPsi ψ) = φ := (Finset.mem_filter.mp hp).2
    have hψ_mem (l : Fin r) : ψ l ∈ activePairs φ := by
      rw [← htrans, activePairs_trans_liftPsi]; exact Finset.mem_image_of_mem _ (Finset.mem_univ l)
    let σ : Equiv.Perm (Fin r) := Equiv.ofBijective (fun l ↦ e₀.symm ⟨ψ l, hψ_mem l⟩)
      (Finite.injective_iff_bijective.mp fun _ _ h ↦
        ψ.injective (congr_arg Subtype.val (e₀.symm.injective h)))
    have hψ_eq : (mkPair σ).1 = ψ := by
      ext l : 1; exact congr_arg Subtype.val (e₀.apply_symm_apply ⟨ψ l, hψ_mem l⟩)
    refine ⟨σ, Prod.ext hψ_eq (Subtype.ext (Function.Embedding.ext fun i ↦ ?_))⟩
    apply (liftPsi ψ).injective
    have h1 := Function.Embedding.ext_iff.mp (Finset.mem_filter.mp (hmk_mem σ)).2 i
    have h2 := Function.Embedding.ext_iff.mp htrans i
    simp only [Function.Embedding.trans_apply, hψ_eq] at h1 h2; exact h1.trans h2.symm
  have heq : (Finset.univ : Finset ((Fin r ↪ Fin m) × BSet d k r)).filter
      (fun p ↦ p.2.val.trans (liftPsi p.1) = φ) = Finset.univ.image mkPair := by
    ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨hmk_surj p, fun ⟨σ, hσ⟩ ↦ hσ ▸ hmk_mem σ⟩
  rw [heq, Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin]

private def modelPermEquiv (d r : ℕ) (ρ : Equiv.Perm (Fin r)) : ModelIdx d r ≃ ModelIdx d r :=
  (Equiv.refl (Fin d)).sumCongr (ρ.prodCongr (Equiv.refl ℤˣ))

private def modelSignEquiv (d r : ℕ) (δ : Fin r → ℤˣ) : ModelIdx d r ≃ ModelIdx d r where
  toFun | Sum.inl z => Sum.inl z | Sum.inr (l, s) => Sum.inr (l, s * δ l)
  invFun | Sum.inl z => Sum.inl z | Sum.inr (l, s) => Sum.inr (l, s * (δ l)⁻¹)
  left_inv x := by rcases x with z | ⟨l, s⟩ <;> simp [mul_assoc]
  right_inv x := by rcases x with z | ⟨l, s⟩ <;> simp [mul_assoc]

private def bsetEquivOfModelEquiv {d k r : ℕ} (e : ModelIdx d r ≃ ModelIdx d r)
    (π : Equiv.Perm (Fin r)) (hpair : ∀ x, pairOf (e x) = (pairOf x).map π) :
    BSet d k r ≃ BSet d k r where
  toFun β := ⟨β.val.trans e.toEmbedding, by
    ext j; simp only [activePairs, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      Function.Embedding.trans_apply, Equiv.toEmbedding_apply, hpair]
    have hj : π.symm j ∈ activePairs β.val := by rw [β.property]; exact Finset.mem_univ _
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2; exact ⟨i, by rw [hi]; simp⟩⟩
  invFun β := ⟨β.val.trans e.symm.toEmbedding, by
    ext j; simp only [activePairs, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
    have hj : π j ∈ activePairs β.val := by rw [β.property]; exact Finset.mem_univ _
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2; refine ⟨i, ?_⟩
    have hp := hpair (e.symm (β.val i)); rw [e.apply_symm_apply, hi] at hp
    cases h : pairOf (e.symm (β.val i)) <;> simp [h] at hp; exact congr_arg some hp.symm⟩
  left_inv _ := Subtype.ext <| Function.Embedding.ext fun _ ↦ by simp
  right_inv _ := Subtype.ext <| Function.Embedding.ext fun _ ↦ by simp

private lemma exists_perm_invariant_sum_emb {n m : ℕ} (hmn : m ≤ n) {p : WithTop ℕ∞} :
    ∀ k : ℕ, k ≤ m → ∀ f : (Fin k → ℝ) → ℝ,
      (∀ (σ : Equiv.Perm (Fin k)) (u : Fin k → ℝ), f (u ∘ σ) = f u) →
      (∀ (ε : Fin k → ℤˣ) (u : Fin k → ℝ), f (fun i ↦ (ε i : ℝ) * u i) = f u) → ContDiff ℝ p f →
      ∃ G : (Fin (n + m) → ℝ) → ℝ,
        (∀ (π : Equiv.Perm (Fin (n + m))) (z : Fin (n + m) → ℝ), G (z ∘ π) = G z) ∧
        ContDiff ℝ p G ∧
        ∀ y : Fin m → ℝ, G (jordanWielandtVecCLM hmn y) = ∑ ψ : Fin k ↪ Fin m, f (y ∘ ψ) := by
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hkm f _ hf_sign hf_diff; classical
    let d := n - m; let projEmb (φ : Fin k ↪ Fin (n + m)) : (Fin (n + m) → ℝ) →L[ℝ] (Fin k → ℝ) :=
      { toFun := fun z ↦ z ∘ φ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        cont := continuous_pi fun i ↦ continuous_apply (φ i) }
    let Φ : (Fin (n + m) → ℝ) → ℝ := fun z ↦ ∑ φ : Fin k ↪ Fin (n + m), f (projEmb φ z)
    have hΦ_perm (π : Equiv.Perm (Fin (n + m))) (z : Fin (n + m) → ℝ) : Φ (z ∘ π) = Φ z := by
      let eEmb : (Fin k ↪ Fin (n + m)) ≃ (Fin k ↪ Fin (n + m)) :=
        ⟨fun φ ↦ φ.trans π.toEmbedding, fun φ ↦ φ.trans π.symm.toEmbedding,
          fun _ ↦ Function.Embedding.ext fun _ ↦ by simp,
          fun _ ↦ Function.Embedding.ext fun _ ↦ by simp⟩
      exact Fintype.sum_equiv eEmb (fun φ ↦ f (projEmb φ (z ∘ π))) (fun φ ↦ f (projEmb φ z))
        fun _ ↦ rfl
    have hΦ_diff : ContDiff ℝ p Φ := ContDiff.sum fun φ _ ↦ hf_diff.comp (projEmb φ).contDiff
    let modelProj (r : ℕ) (β : Fin k ↪ ModelIdx d r) : (Fin r → ℝ) →L[ℝ] (Fin k → ℝ) :=
      { toFun := fun u ↦ evalModelCLM d r u ∘ β, map_add' := fun _ _ ↦ by rw [map_add]; rfl
        map_smul' := fun _ _ ↦ by rw [map_smul]; rfl
        cont := (continuous_pi fun i ↦ continuous_apply (β i)).comp (evalModelCLM d r).continuous }
    let hrFun (r : ℕ) (u : Fin r → ℝ) : ℝ :=
      (Nat.factorial r : ℝ)⁻¹ * ∑ β : BSet d k r, f (modelProj r β.val u)
    have hhr_perm (r : ℕ) (ρ : Equiv.Perm (Fin r)) (u : Fin r → ℝ) :
        hrFun r (u ∘ ρ) = hrFun r u := by
      let eB := bsetEquivOfModelEquiv (k := k) (modelPermEquiv d r ρ) ρ
        fun | Sum.inl _ => rfl | Sum.inr (_, _) => rfl
      dsimp only [hrFun]; congr 1; refine Fintype.sum_equiv eB _ _ fun β ↦ ?_; congr 1; ext i
      change evalModelCLM d r (u ∘ ρ) (β.val i) =
        evalModelCLM d r u ((β.val.trans (modelPermEquiv d r ρ).toEmbedding) i)
      rw [Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
      rcases β.val i with z | ⟨l, s⟩ <;> simp [modelPermEquiv, evalModelCLM]
    have hhr_sign (r : ℕ) (δ : Fin r → ℤˣ) (u : Fin r → ℝ) :
        hrFun r (fun l ↦ (δ l : ℝ) * u l) = hrFun r u := by
      let eB := bsetEquivOfModelEquiv (k := k) (modelSignEquiv d r δ) (Equiv.refl _)
        fun | Sum.inl _ => rfl | Sum.inr (_, _) => rfl
      dsimp only [hrFun]; congr 1; refine Fintype.sum_equiv eB _ _ fun β ↦ ?_; congr 1; ext i
      change evalModelCLM d r (fun l ↦ (δ l : ℝ) * u l) (β.val i) =
        evalModelCLM d r u ((β.val.trans (modelSignEquiv d r δ).toEmbedding) i)
      rw [Function.Embedding.trans_apply, Equiv.toEmbedding_apply]; rcases β.val i with z | ⟨l, s⟩
      · simp [modelSignEquiv, evalModelCLM]
      · simp only [modelSignEquiv, Equiv.coe_fn_mk, evalModelCLM, ContinuousLinearMap.coe_mk',
          LinearMap.coe_mk, AddHom.coe_mk]; push_cast [Units.val_mul]; ring
    have hhr_diff (r : ℕ) : ContDiff ℝ p (hrFun r) :=
      contDiff_const.mul (ContDiff.sum fun β _ ↦ hf_diff.comp (modelProj r β.val).contDiff)
    have hex_sub (r : Fin k) :=
      ih r r.isLt (le_trans r.isLt.le hkm) (hrFun r) (hhr_perm r) (hhr_sign r) (hhr_diff r)
    choose Gr hGr_perm hGr_diff hGr_eval using hex_sub
    let G : (Fin (n + m) → ℝ) → ℝ := fun z ↦ ((2 : ℝ) ^ k)⁻¹ * (Φ z - ∑ r : Fin k, Gr r z)
    refine ⟨G, fun π z ↦ ?_,
      contDiff_const.mul (hΦ_diff.sub (ContDiff.sum fun r _ ↦ hGr_diff r)), fun y ↦ ?_⟩
    · dsimp only [G]; rw [hΦ_perm π z, Finset.sum_congr rfl fun r _ ↦ hGr_perm r π z]
    · have hΦ_model : Φ (jordanWielandtVecCLM hmn y) =
          ∑ φ : Fin k ↪ ModelIdx d m, f (evalModelCLM d m y ∘ φ) := by
        dsimp only [Φ, projEmb, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
        let eM : (Fin k ↪ ModelIdx d m) ≃ (Fin k ↪ Fin (n + m)) :=
          ⟨fun φ ↦ φ.trans (modelEquiv hmn).toEmbedding,
            fun φ ↦ φ.trans (modelEquiv hmn).symm.toEmbedding,
            fun _ ↦ Function.Embedding.ext fun _ ↦ by simp,
            fun _ ↦ Function.Embedding.ext fun _ ↦ by simp⟩
        refine (Fintype.sum_equiv eM (fun φ ↦ f (evalModelCLM d m y ∘ φ))
          (fun φ ↦ f (jordanWielandtVecCLM hmn y ∘ φ)) fun φ ↦ ?_).symm; congr 1; ext i
        simpa [eM] using (congr_fun (jordanWielandtVecCLM_comp_modelEquiv hmn y) (φ i)).symm
      have hpart : ∑ φ : Fin k ↪ ModelIdx d m, f (evalModelCLM d m y ∘ φ) =
          ∑ r ∈ Finset.range (k + 1),
            ∑ φ ∈ Finset.univ.filter (fun φ : Fin k ↪ ModelIdx d m ↦ (activePairs φ).card = r),
              f (evalModelCLM d m y ∘ φ) := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun φ : Fin k ↪ ModelIdx d m ↦ (activePairs φ).card)
          (fun φ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (card_activePairs_le φ)))]
      have hstratum_lt (r : ℕ) :
          ∑ φ ∈ Finset.univ.filter (fun φ : Fin k ↪ ModelIdx d m ↦ (activePairs φ).card = r),
              f (evalModelCLM d m y ∘ φ) = ∑ ψ : Fin r ↪ Fin m, hrFun r (y ∘ ψ) := by
        have hrhs : ∑ ψ : Fin r ↪ Fin m, hrFun r (y ∘ ψ) =
            (Nat.factorial r : ℝ)⁻¹ * ∑ p : (Fin r ↪ Fin m) × BSet d k r,
              f (evalModelCLM d m y ∘ (p.2.val.trans (liftPsi p.1))) := by
          dsimp only [hrFun, modelProj, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
            AddHom.coe_mk]; rw [← Finset.mul_sum, Fintype.sum_prod_type]; congr 1
          refine Finset.sum_congr rfl fun ψ _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          congr 1; ext i; simpa using (congr_fun (evalModel_comp_liftPsi (d :=
              d) ψ y) (β.val i)).symm
        rw [hrhs]
        let T := Finset.univ.filter (fun φ : Fin k ↪ ModelIdx d m ↦ (activePairs φ).card = r)
        have hmaps : ∀ p ∈ (Finset.univ : Finset ((Fin r ↪ Fin m) × BSet d k r)),
            p.2.val.trans (liftPsi p.1) ∈ T :=
                fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [activePairs_trans_liftPsi, Finset.card_image_of_injective _ p.1.injective,
            Finset.card_fin]⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        have hfib : ∀ φ ∈ T, ∑ p ∈ Finset.univ.filter
              (fun p : (Fin r ↪ Fin m) × BSet d k r ↦ p.2.val.trans (liftPsi p.1) = φ),
            f (evalModelCLM d m y ∘ (p.2.val.trans (liftPsi p.1))) =
              (Nat.factorial r : ℝ) * f (evalModelCLM d m y ∘ φ) := fun φ hφ ↦ by
          rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]),
            Finset.sum_const, nsmul_eq_mul, card_fiber_liftPsi φ (Finset.mem_filter.mp hφ).2]
        rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum,
          inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))]
      have hstratum_top :
          ∑ φ ∈ Finset.univ.filter (fun φ : Fin k ↪ ModelIdx d m ↦ (activePairs φ).card = k),
              f (evalModelCLM d m y ∘ φ) = (2 : ℝ) ^ k * ∑ ψ : Fin k ↪ Fin m, f (y ∘ ψ) := by
        have hev_top : ∑ p ∈ (Finset.univ : Finset ((Fin k ↪ Fin m) × (Fin k → ℤˣ))),
              f (evalModelCLM d m y ∘ liftTop p) =
            ∑ φ ∈ Finset.univ.filter (fun φ : Fin k ↪ ModelIdx d m ↦ (activePairs φ).card = k),
              f (evalModelCLM d m y ∘ φ) :=
          Finset.sum_bij (fun p _ ↦ liftTop p) (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [activePairs_liftTop, Finset.card_image_of_injective _ p.1.injective,
              Finset.card_fin]⟩)
            (fun _ _ _ _ h ↦ Prod.ext
              (Function.Embedding.ext fun i ↦
                (Prod.mk.inj (Sum.inr.inj (Function.Embedding.ext_iff.mp h i))).1)
              (funext fun i ↦ (Prod.mk.inj (Sum.inr.inj (Function.Embedding.ext_iff.mp h i))).2))
            (fun φ hφ ↦ by
              obtain ⟨p, hp⟩ := exists_liftTop_of_card_eq d m k φ (Finset.mem_filter.mp hφ).2
              exact ⟨p, Finset.mem_univ p, hp⟩) (fun _ _ ↦ rfl)
        rw [← hev_top, Fintype.sum_prod_type]
        have hinner (ψ : Fin k ↪ Fin m) : ∑ ε : Fin k → ℤˣ,
            f (evalModelCLM d m y ∘ liftTop (ψ, ε)) = (2 : ℝ) ^ k * f (y ∘ ψ) := by
          have hcard_u : Fintype.card ℤˣ = 2 := by
            have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
              ext s; simp [Int.units_eq_one_or s]
            rw [← Finset.card_univ, huniv, Finset.card_pair (by decide)]
          simp_rw [show ∀ ε : Fin k → ℤˣ, f (evalModelCLM d m y ∘ liftTop (ψ, ε)) = f (y ∘ ψ) from
            fun ε ↦ hf_sign ε (y ∘ ψ), Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            hcard_u, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        simp_rw [hinner, ← Finset.mul_sum]
      have hrange_split : ∑ r ∈ Finset.range (k + 1),
            ∑ φ ∈ Finset.univ.filter (fun φ : Fin k ↪ ModelIdx d m ↦ (activePairs φ).card = r),
              f (evalModelCLM d m y ∘ φ) =
          (∑ r : Fin k, Gr r (jordanWielandtVecCLM hmn y)) +
            (2 : ℝ) ^ k * ∑ ψ : Fin k ↪ Fin m, f (y ∘ ψ) := by
        rw [Finset.sum_range_succ, hstratum_top, ← Fin.sum_univ_eq_sum_range (fun r ↦
          ∑ φ ∈ Finset.univ.filter (fun φ : Fin k ↪ ModelIdx d m ↦ (activePairs φ).card = r),
            f (evalModelCLM d m y ∘ φ)) k]
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [hstratum_lt r, ← hGr_eval r y]
      dsimp only [G]
      rw [hΦ_model, hpart, hrange_split, add_sub_cancel_left, inv_mul_cancel_left₀ (by positivity)]

/-- **Hyperoctahedral-to-symmetric $C^p$ extension along the Jordan–Wielandt vector embedding
($m \le n$)**. -/
theorem exists_perm_invariant_contDiff_comp_jordanWielandtVecCLM {n m : ℕ} (hmn : m ≤ n)
    {p : WithTop ℕ∞} {h : (Fin m → ℝ) → ℝ}
    (h_perm : ∀ (σ : Equiv.Perm (Fin m)) (y : Fin m → ℝ), h (y ∘ σ) = h y)
    (h_sign : ∀ (ε : Fin m → ℤˣ) (y : Fin m → ℝ), h (fun j ↦ (ε j : ℝ) * y j) = h y)
    (hh : ContDiff ℝ p h) : ∃ G : (Fin (n + m) → ℝ) → ℝ,
      (∀ (π : Equiv.Perm (Fin (n + m))) (z : Fin (n + m) → ℝ), G (z ∘ π) = G z) ∧
      ContDiff ℝ p G ∧ ∀ y : Fin m → ℝ, G (jordanWielandtVecCLM hmn y) = h y := by
  classical
  obtain ⟨G₀, hG₀_perm, hG₀_diff, hG₀_eval⟩ :=
    exists_perm_invariant_sum_emb hmn m le_rfl h h_perm h_sign hh
  refine ⟨fun z ↦ (Nat.factorial m : ℝ)⁻¹ * G₀ z,
    fun π z ↦ by dsimp only; rw [hG₀_perm π z], contDiff_const.mul hG₀_diff, fun y ↦ ?_⟩
  dsimp only; rw [hG₀_eval y]
  have hterm (ψ : Fin m ↪ Fin m) : h (y ∘ ψ) = h y :=
    h_perm (Equiv.ofBijective ψ (Finite.injective_iff_bijective.mp ψ.injective)) y
  have hfac : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Nat.descFactorial_self, nsmul_eq_mul, inv_mul_cancel_left₀ hfac]

/-- **Hyperoctahedral-to-symmetric $C^p$ extension for singular values ($m \le n$)**. -/
theorem exists_perm_invariant_contDiff_comp_jordanWielandtCLM {n m : ℕ} (hmn : m ≤ n)
    {p : WithTop ℕ∞} {h : (Fin m → ℝ) → ℝ}
    (h_perm : ∀ (σ : Equiv.Perm (Fin m)) (y : Fin m → ℝ), h (y ∘ σ) = h y)
    (h_sign : ∀ (ε : Fin m → ℤˣ) (y : Fin m → ℝ), h (fun j ↦ (ε j : ℝ) * y j) = h y)
    (hh : ContDiff ℝ p h) : ∃ G : (Fin (n + m) → ℝ) → ℝ,
      (∀ (π : Equiv.Perm (Fin (n + m))) (z : Fin (n + m) → ℝ), G (z ∘ π) = G z) ∧ ContDiff ℝ p G ∧
      ∀ X : Matrix (Fin n) (Fin m) ℝ,
        G (selfAdjointEigenvalues (jordanWielandtCLM n m X)) = h (singularValueVec X) := by
  obtain ⟨G, hG_perm, hG_diff, hG_eval⟩ :=
    exists_perm_invariant_contDiff_comp_jordanWielandtVecCLM hmn h_perm h_sign hh
  exact ⟨G, hG_perm, hG_diff, fun X ↦ by
    rw [selfAdjointEigenvalues_jordanWielandtCLM hmn X, hG_eval]⟩

end JordanWielandtAndExtension

/-! ### Section 2: Hypothesis-Sharpness Counterexamples -/

section SharpnessCounterexamples

private lemma abs_units_int_cast (s : ℤˣ) : |(s : ℝ)| = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num

private lemma not_differentiableAt_abs_zero : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  intro hd; have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hd.hasDerivAt
  have hpos_ev : (fun t : ℝ ↦ t⁻¹ • (|0 + t| - |0|)) =ᶠ[𝓝[>] 0] fun _ ↦ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [abs_of_pos ht, inv_mul_cancel₀ ht.ne']
  have hneg_ev : (fun t : ℝ ↦ t⁻¹ • (|0 + t| - |0|)) =ᶠ[𝓝[<] 0] fun _ ↦ (-1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    simp [abs_of_neg ht, mul_neg, inv_mul_cancel₀ ht.ne]
  have eq1 : (1 : ℝ) = deriv (abs : ℝ → ℝ) 0 := tendsto_nhds_unique tendsto_const_nhds
    ((hsl.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr' hpos_ev)
  have eq2 : (-1 : ℝ) = deriv (abs : ℝ → ℝ) 0 := tendsto_nhds_unique tendsto_const_nhds
    ((hsl.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)).congr' hneg_ev)
  linarith

/-- **Non-differentiability of the top eigenvalue at $0$ on $\mathcal{S}_2(\mathbb{R})$**. -/
theorem not_differentiableAt_selfAdjointEigenvalues_apply_zero : ¬ DifferentiableAt ℝ
    (fun A : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) ↦ selfAdjointEigenvalues A 0) 0 := by
  intro hdiff; let γ : ℝ →L[ℝ] selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) :=
    (diagSelfAdjointCLM 2).comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ![1, -1])
  have hγ0 : γ 0 = 0 := by simp [γ]
  have : ContinuousSMul ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ)) := IsBoundedSMul.continuousSMul
  have hcomp : DifferentiableAt ℝ
      ((fun A : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) ↦ selfAdjointEigenvalues A 0) ∘ γ) 0 :=
    DifferentiableAt.comp 0 (hγ0.symm ▸ hdiff) γ.differentiableAt
  have heq : ((fun A : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) ↦
      selfAdjointEigenvalues A 0) ∘ γ) = abs := by
    ext t; simp only [Function.comp_apply, γ, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
    rw [show t • (![1, -1] : Fin 2 → ℝ) = ![t, -t] by ext i; fin_cases i <;> simp]
    rcases le_or_gt 0 t with ht | ht
    · have hanti : Antitone (![t, -t] : Fin 2 → ℝ) := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢; linarith
      rw [selfAdjointEigenvalues_diagSelfAdjointCLM_of_antitone hanti, Matrix.cons_val_zero,
        abs_of_nonneg ht]
    · have hswap : (![t, -t] : Fin 2 → ℝ) ∘ Equiv.swap 0 1 = ![-t, t] := by
        ext i; fin_cases i <;> simp
      have hanti : Antitone (![-t, t] : Fin 2 → ℝ) := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢; linarith
      rw [← selfAdjointEigenvalues_diagSelfAdjointCLM_perm (Equiv.swap 0 1), hswap,
        selfAdjointEigenvalues_diagSelfAdjointCLM_of_antitone hanti, Matrix.cons_val_zero,
        abs_of_neg ht]
  exact not_differentiableAt_abs_zero (heq ▸ hcomp)

/-- For every smoothness order $p \ge 1$, `fun A ↦ selfAdjointEigenvalues A 0` on
$\mathcal{S}_2(\mathbb{R})$ fails to be $C^p$. -/
theorem not_contDiff_selfAdjointEigenvalues_apply_zero {p : WithTop ℕ∞} (hp : 1 ≤ p) :
    ¬ ContDiff ℝ p (fun A : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) ↦ selfAdjointEigenvalues A 0) :=
  fun hcd ↦ not_differentiableAt_selfAdjointEigenvalues_apply_zero
    ((hcd.differentiable fun h0 ↦ by simp [h0] at hp).differentiableAt)

/-- **Sharpness of $S_n$-invariance**: on $\mathbb{R}^2$, the smooth coordinate projection
$x \mapsto x_0$ is not permutation-invariant and its composition with `selfAdjointEigenvalues`
fails to be differentiable at $0$ (hence fails to be $C^p$ for every $p \ge 1$). -/
theorem contDiff_top_coord_zero_and_not_differentiableAt_selfAdjointEigenvalues :
    let g : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0; ContDiff ℝ (⊤ : WithTop ℕ∞) g ∧
      ¬ (∀ (σ : Equiv.Perm (Fin 2)) (x : Fin 2 → ℝ), g (x ∘ σ) = g x) ∧
      ¬ DifferentiableAt ℝ
        (fun A : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) ↦ g (selfAdjointEigenvalues A)) 0 ∧
      ∀ p : WithTop ℕ∞, 1 ≤ p → ¬ ContDiff ℝ p
        (fun A : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) ↦ g (selfAdjointEigenvalues A)) := by
  refine ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff, ?_,
    not_differentiableAt_selfAdjointEigenvalues_apply_zero,
    fun _ hp ↦ not_contDiff_selfAdjointEigenvalues_apply_zero hp⟩
  intro hsym; have h := hsym (Equiv.swap 0 1) ![0, 1]; norm_num at h

/-- On $1 \times 2$ real matrices (`n = 1 < 2 = m`), the product of the two singular values is
zero. -/
theorem singularValueVec_fin_one_fin_two_mul_eq_zero (X : Matrix (Fin 1) (Fin 2) ℝ) :
    singularValueVec X 0 * singularValueVec X 1 = 0 := by
  let G : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨Xᵀ * X, isSelfAdjoint_iff.mpr (by simp [star_eq_conjTranspose])⟩
  have hdet0 : (G : Matrix (Fin 2) (Fin 2) ℝ).det = 0 := by
    change (Xᵀ * X).det = 0; rw [Matrix.det_fin_two]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]; ring
  have hprod : selfAdjointEigenvalues G 0 * selfAdjointEigenvalues G 1 = 0 := by
    rw [← Fin.prod_univ_two, prod_selfAdjointEigenvalues, hdet0]
  exact sq_eq_zero_iff.mp (by rw [mul_pow, sq_singularValueVec, sq_singularValueVec, hprod])

/-- For $h(y_1, y_2) = |y_1 y_2|$, $h \circ \sigma$ on $1 \times 2$ real matrices is smooth. -/
theorem contDiff_top_abs_mul_comp_singularValueVec_fin_one_fin_two : ContDiff ℝ (⊤ : WithTop ℕ∞)
    ((fun y : Fin 2 → ℝ ↦ |y 0 * y 1|) ∘ singularValueVec (n := 1) (m := 2)) := by
  rw [show ((fun y : Fin 2 → ℝ ↦ |y 0 * y 1|) ∘ singularValueVec (n := 1) (m := 2)) =
    fun _ ↦ (0 : ℝ) from funext fun X ↦ by
      simp only [Function.comp_apply, singularValueVec_fin_one_fin_two_mul_eq_zero X, abs_zero]]
  exact contDiff_const

/-- For $X_0 = \begin{pmatrix} 1 & 0 \end{pmatrix} \in \mathbb{R}^{1 \times 2}$,
`singularValueVec X₀ = ![1, 0]`. -/
theorem singularValueVec_single_one_zero_fin_one_fin_two :
    singularValueVec (Matrix.of ![![(1 : ℝ), 0]] : Matrix (Fin 1) (Fin 2) ℝ) = ![1, 0] := by
  let X₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
  have hgram : X₀ᵀ * X₀ = Matrix.diagonal ![(1 : ℝ) ^ 2, 0 ^ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X₀, Matrix.mul_apply]
  have hanti : Antitone (![(1 : ℝ) ^ 2, 0 ^ 2] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  ext j; rw [singularValueVec_apply,
    show (⟨X₀ᵀ * X₀, isSelfAdjoint_iff.mpr (by simp [star_eq_conjTranspose])⟩ :
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ)) = diagSelfAdjointCLM 2 ![(1 : ℝ) ^ 2, 0 ^ 2] from
      Subtype.ext (hgram.trans (coe_diagSelfAdjointCLM _).symm),
    selfAdjointEigenvalues_diagSelfAdjointCLM_of_antitone hanti]; fin_cases j <;> simp

/-- For $X_0 = \begin{pmatrix} 1 & 0 \end{pmatrix} \in \mathbb{R}^{1 \times 2}$ and
$h(y_1, y_2) = |y_1 y_2|$, $h$ is not Fréchet differentiable at `singularValueVec X₀`. -/
theorem not_differentiableAt_abs_mul_singularValueVec_fin_one_fin_two :
    ¬ DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ |y 0 * y 1|)
      (singularValueVec (Matrix.of ![![(1 : ℝ), 0]] : Matrix (Fin 1) (Fin 2) ℝ)) := by
  rw [singularValueVec_single_one_zero_fin_one_fin_two]; intro hd
  let ℓ : ℝ → (Fin 2 → ℝ) := fun t ↦ ![1, 0] + t • ![0, 1]
  have hℓ0 : ℓ 0 = ![1, 0] := by simp [ℓ]
  have hcomp : DifferentiableAt ℝ ((fun y : Fin 2 → ℝ ↦ |y 0 * y 1|) ∘ ℓ) 0 :=
    DifferentiableAt.comp 0 (hℓ0.symm ▸ hd)
      ((differentiableAt_const _).add (differentiableAt_id.smul_const _))
  rw [show ((fun y : Fin 2 → ℝ ↦ |y 0 * y 1|) ∘ ℓ) = abs by ext t; simp [ℓ]] at hcomp
  exact not_differentiableAt_abs_zero hcomp

/-- **Sharpness of the dimension hypothesis $m \le n$**: for $n = 1 < 2 = m$, the globally
hyperoctahedrally invariant function $h(y_1, y_2) = |y_1 y_2|$ has smooth singular-value
composition $h \circ \sigma = 0$ on $\mathbb{R}^{1 \times 2}$ while failing to be differentiable at
$\sigma(X_0) = (1, 0)$. -/
theorem sharpness_singularValueVec_fin_one_fin_two :
    let h : (Fin 2 → ℝ) → ℝ := fun y ↦ |y 0 * y 1|
    let X₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    (∀ (σ : Equiv.Perm (Fin 2)) (y : Fin 2 → ℝ), h (y ∘ σ) = h y) ∧
      (∀ (ε : Fin 2 → ℤˣ) (y : Fin 2 → ℝ), h (fun j ↦ (ε j : ℝ) * y j) = h y) ∧
      ContDiff ℝ (⊤ : WithTop ℕ∞) (h ∘ singularValueVec (n := 1) (m := 2)) ∧
      singularValueVec X₀ = ![1, 0] ∧ ¬ DifferentiableAt ℝ h (singularValueVec X₀) := by
  refine ⟨fun σ y ↦ ?_, fun ε y ↦ ?_, contDiff_top_abs_mul_comp_singularValueVec_fin_one_fin_two,
    singularValueVec_single_one_zero_fin_one_fin_two,
    not_differentiableAt_abs_mul_singularValueVec_fin_one_fin_two⟩
  · simpa only [Fin.prod_univ_two, Function.comp_apply] using congr_arg abs (Equiv.prod_comp σ y)
  · dsimp only
    rw [show (ε 0 : ℝ) * y 0 * ((ε 1 : ℝ) * y 1) = (ε 0 : ℝ) * (ε 1 : ℝ) * (y 0 * y 1) by ring,
      abs_mul, abs_mul, abs_units_int_cast, abs_units_int_cast, one_mul, one_mul]

end SharpnessCounterexamples

end PaperLib.Matrix
