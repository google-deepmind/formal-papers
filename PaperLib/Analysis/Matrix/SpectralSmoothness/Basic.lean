/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Ordered Eigenvalues, Singular Values, and Invariant Bump Extensions

Standard Lean axioms analytic foundations of spectral and singular-value smoothness on
`selfAdjoint (Matrix (Fin n) (Fin n) ℝ)` and `Matrix (Fin n) (Fin m) ℝ` (entrywise supremum norm
via `Matrix.Norms.Elementwise`): ordered carriers and diagonal CLMs, characteristic-polynomial and
determinant identities, real singular value decomposition, $C^0$ and $n \le 1$ $C^p$ transfer,
reverse $C^p$ transfer under local stabilizer invariance, and finite isometric bump extensions
($S_n$ and $B_m$).

## Main definitions

- `PaperLib.Matrix.selfAdjointEigenvalues`, `PaperLib.Matrix.singularValueVec`,
  `PaperLib.Matrix.diagSelfAdjointCLM`, `PaperLib.Matrix.rectDiagCLM`

## Main results

- `PaperLib.Matrix.selfAdjointEigenvalues_eq_iff_charpoly_eq`,
  `PaperLib.Matrix.prod_selfAdjointEigenvalues`,
  `PaperLib.Matrix.exists_orth_mul_rectDiagCLM_singularValueVec`
- `PaperLib.Matrix.contDiffAt_zero_comp_selfAdjointEigenvalues`,
  `PaperLib.Matrix.contDiffAt_zero_comp_singularValueVec`,
  `PaperLib.Matrix.contDiff_comp_selfAdjointEigenvalues_of_le_one`,
  `PaperLib.Matrix.contDiffAt_comp_selfAdjointEigenvalues_iff_of_le_one`,
  `PaperLib.Matrix.contDiffAt_of_comp_selfAdjointEigenvalues`,
  `PaperLib.Matrix.contDiffAt_of_comp_singularValueVec`
- `PaperLib.Matrix.exists_isometric_invariant_contDiff_hasCompactSupport_eq_nhds`,
  `PaperLib.Matrix.exists_perm_invariant_contDiff_eq_nhds`,
  `PaperLib.Matrix.exists_signedPerm_invariant_contDiff_eq_nhds`

## References

- R. Bhatia, *Matrix Analysis*, Springer, 1997 (DOI: `10.1007/978-1-4612-0653-8`).
- A. S. Lewis and H. S. Sendov, "Twice Differentiable Spectral Functions", *SIAM J. Matrix Anal.
  Appl.* 23(2) (2001), 368–386 (DOI: `10.1137/s089547980036838x`).
- A. S. Lewis and H. S. Sendov, "Nonsmooth Analysis of Singular Values. Part I: Theory",
  *Set-Valued Anal.* 13 (2005), 213–241 (DOI: `10.1007/s11228-004-7197-7`).
- H. S. Sendov, "The higher-order derivatives of spectral functions", *Linear Algebra Appl.*
  424 (2007), 240–281 (DOI: `10.1016/j.laa.2006.12.013`).
-/

public section

open Filter Function Matrix Metric Set Topology
open scoped ComplexOrder ContDiff InnerProductSpace Matrix.Norms.Elementwise

namespace PaperLib.Matrix
/-! ### Section 1: Ordered Eigenvalue & Singular-Value Maps and Diagonal Embeddings -/
section CarriersAndDiagonalEmbeddings

/-- The nonincreasing ordered eigenvalue vector $\lambda(A) \in \mathbb{R}^n$ of $A \in
\mathcal{S}_n(\mathbb{R})$. -/
noncomputable def selfAdjointEigenvalues {n : ℕ}
    (A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) : Fin n → ℝ :=
  fun i ↦ (isHermitian_iff_isSelfAdjoint.mpr A.property).eigenvalues₀
    (Fin.cast (Fintype.card_fin n).symm i)

theorem selfAdjointEigenvalues_def {n : ℕ} (A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    selfAdjointEigenvalues A = fun i ↦ (isHermitian_iff_isSelfAdjoint.mpr A.property).eigenvalues₀
      (Fin.cast (Fintype.card_fin n).symm i) := by rfl

@[simp, grind =] theorem selfAdjointEigenvalues_apply {n : ℕ}
    (A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) (i : Fin n) :
    selfAdjointEigenvalues A i = (isHermitian_iff_isSelfAdjoint.mpr A.property).eigenvalues₀
      (Fin.cast (Fintype.card_fin n).symm i) := by rfl

/-- The ordered eigenvalue vector `selfAdjointEigenvalues A` is nonincreasing (`Antitone`). -/
theorem antitone_selfAdjointEigenvalues {n : ℕ} (A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    Antitone (selfAdjointEigenvalues A) :=
  fun _ _ hij ↦ (isHermitian_iff_isSelfAdjoint.mpr A.property).eigenvalues₀_antitone hij

@[simp, grind =] theorem selfAdjointEigenvalues_zero (n : ℕ) :
    selfAdjointEigenvalues (0 : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) = 0 := by
  ext i; have hZ : (0 : Matrix (Fin n) (Fin n) ℝ).IsHermitian := isHermitian_zero
  simpa only [selfAdjointEigenvalues_apply, IsHermitian.eigenvalues, Equiv.symm_apply_apply,
    Pi.zero_apply] using congr_fun (hZ.eigenvalues_eq_zero_iff.mpr rfl)
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
        (Fin.cast (Fintype.card_fin n).symm i))

/-- Continuity of `selfAdjointEigenvalues`, deduced from `Matrix.continuous_eigenvalues₀`. -/
@[fun_prop] theorem continuous_selfAdjointEigenvalues {n : ℕ} :
    Continuous (selfAdjointEigenvalues (n := n)) :=
  continuous_pi fun i ↦ ((continuous_apply (Fin.cast (Fintype.card_fin n).symm i)).comp
    (continuous_eigenvalues₀ (n := Fin n) (𝕜 := ℝ))).comp
    (Continuous.subtype_mk continuous_subtypeVal fun A ↦
      isHermitian_iff_isSelfAdjoint.mpr A.property)

/-- The continuous $\mathbb{R}$-linear diagonal embedding into $\mathcal{S}_n(\mathbb{R})$. -/
noncomputable def diagSelfAdjointCLM (n : ℕ) :
    (Fin n → ℝ) →L[ℝ] selfAdjoint (Matrix (Fin n) (Fin n) ℝ) where
  toFun x := ⟨Matrix.diagonal x, isSelfAdjoint_iff.mpr (by simp [star_eq_conjTranspose])⟩
  map_add' x y := Subtype.ext <| by
    change Matrix.diagonal (x + y) = Matrix.diagonal x + Matrix.diagonal y
    exact (Matrix.diagonal_add x y).symm
  map_smul' r x := Subtype.ext <| by
    change Matrix.diagonal (r • x) = r • Matrix.diagonal x; exact Matrix.diagonal_smul r x
  cont := Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ by
    by_cases hij : i = j <;> simp only [Matrix.diagonal_apply, hij, ↓reduceIte] <;> fun_prop) _

theorem diagSelfAdjointCLM_def (n : ℕ) (x : Fin n → ℝ) : diagSelfAdjointCLM n x =
    ⟨Matrix.diagonal x, isSelfAdjoint_iff.mpr (by simp [star_eq_conjTranspose])⟩ := by rfl

@[simp, grind =] theorem coe_diagSelfAdjointCLM {n : ℕ} (x : Fin n → ℝ) :
    (diagSelfAdjointCLM n x : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal x := by rfl

private noncomputable def eigIdxPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm.trans
    (finCongr (Fintype.card_fin n))

private lemma isHermitian_eigenvalues_eq_comp {n : ℕ}
    (A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    (isHermitian_iff_isSelfAdjoint.mpr A.property).eigenvalues =
      selfAdjointEigenvalues A ∘ eigIdxPerm n := by
  ext i; simp only [IsHermitian.eigenvalues, selfAdjointEigenvalues_apply, eigIdxPerm,
    Function.comp_apply, Equiv.trans_apply, finCongr_apply]; congr 1

/-- Two real symmetric matrices have equal ordered eigenvalue vectors if and only if they have the
same characteristic polynomial. -/
theorem selfAdjointEigenvalues_eq_iff_charpoly_eq {n : ℕ}
    (A B : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    selfAdjointEigenvalues A = selfAdjointEigenvalues B ↔
      (A : Matrix (Fin n) (Fin n) ℝ).charpoly = (B : Matrix (Fin n) (Fin n) ℝ).charpoly := by
  let hA := isHermitian_iff_isSelfAdjoint.mpr A.property; let hB :=
    isHermitian_iff_isSelfAdjoint.mpr B.property
  rw [← hA.eigenvalues_eq_eigenvalues_iff hB, isHermitian_eigenvalues_eq_comp A,
    isHermitian_eigenvalues_eq_comp B]
  exact ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      congr_fun h ((eigIdxPerm n).symm i)⟩

/-- The product of the ordered eigenvalues of $A \in \mathcal{S}_n(\mathbb{R})$ equals $\det A$. -/
theorem prod_selfAdjointEigenvalues {n : ℕ}
    (A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    ∏ i : Fin n, selfAdjointEigenvalues A i = (A : Matrix (Fin n) (Fin n) ℝ).det := by
  have hd := (isHermitian_iff_isSelfAdjoint.mpr A.property).det_eq_prod_eigenvalues
  simp only [isHermitian_eigenvalues_eq_comp A, Function.comp_apply, RCLike.ofReal_real_eq_id,
    id_eq] at hd
  rw [Equiv.prod_comp (eigIdxPerm n) (selfAdjointEigenvalues A)] at hd
  exact hd.symm

private lemma selfAdjointEigenvalues_orthConj {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ))
    (hUAU : U * (A : Matrix (Fin n) (Fin n) ℝ) * Uᵀ ∈ selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    selfAdjointEigenvalues ⟨U * (A : Matrix (Fin n) (Fin n) ℝ) * Uᵀ, hUAU⟩ =
      selfAdjointEigenvalues A := by
  rw [selfAdjointEigenvalues_eq_iff_charpoly_eq]
  change (U * (A : Matrix (Fin n) (Fin n) ℝ) * Uᵀ).charpoly = _
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- If $x \in \mathbb{R}^n$ is `Antitone`, the ordered eigenvalues of `diagSelfAdjointCLM n x`
coincide with $x$. -/
theorem selfAdjointEigenvalues_diagSelfAdjointCLM_of_antitone {n : ℕ} {x : Fin n → ℝ}
    (hx : Antitone x) : selfAdjointEigenvalues (diagSelfAdjointCLM n x) = x := by
  let D := diagSelfAdjointCLM n x
  have hD : (D : Matrix (Fin n) (Fin n) ℝ).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr D.property
  have hroots : (D : Matrix (Fin n) (Fin n) ℝ).charpoly.roots = Multiset.map x Finset.univ.val := by
    rw [coe_diagSelfAdjointCLM, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : ((D : Matrix (Fin n) (Fin n) ℝ).charpoly.roots.map RCLike.re).sort (· ≥ ·) =
      List.ofFn x := by
    simp_rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
      Function.comp_def, RCLike.re_to_real, Multiset.coe_sort]; apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hx.sortedGE_ofFn
  have hsort0 := hD.sort_roots_charpoly_eq_eigenvalues₀; rw [hsort] at hsort0; ext i
  have hget := congr_arg (fun l : List ℝ ↦ l[i.val]?) hsort0.symm
  have hi0 : i.val < Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact i.isLt
  have hh : hD.eigenvalues₀ ⟨i.val, hi0⟩ = x ⟨i.val, i.isLt⟩ :=
    Option.some.inj (by simpa only [List.getElem?_ofFn, hi0, i.isLt, ↓reduceDIte] using hget)
  exact hh

/-- Permuting $x \in \mathbb{R}^n$ preserves the ordered eigenvalues of `diagSelfAdjointCLM n x`. -/
@[simp, grind =] theorem selfAdjointEigenvalues_diagSelfAdjointCLM_perm {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    selfAdjointEigenvalues (diagSelfAdjointCLM n (x ∘ σ)) =
      selfAdjointEigenvalues (diagSelfAdjointCLM n x) := by
  rw [selfAdjointEigenvalues_eq_iff_charpoly_eq, coe_diagSelfAdjointCLM, coe_diagSelfAdjointCLM,
    Matrix.charpoly_diagonal, Matrix.charpoly_diagonal]
  exact Equiv.prod_comp σ fun i ↦ Polynomial.X - Polynomial.C (x i)

/-- The nonincreasing ordered singular-value vector $\sigma(X) \in \mathbb{R}^m$ of
$X \in \mathbb{R}^{n \times m}$, defined by $\sigma_j(X) = \sqrt{\lambda_j(X^\top X)}$. -/
noncomputable def singularValueVec {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) : Fin m → ℝ :=
  fun j ↦ √(selfAdjointEigenvalues
    ⟨Xᵀ * X, isSelfAdjoint_iff.mpr (by simp [star_eq_conjTranspose])⟩ j)

theorem singularValueVec_def {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    singularValueVec X = fun j ↦ √(selfAdjointEigenvalues
      ⟨Xᵀ * X, isSelfAdjoint_iff.mpr (by simp [star_eq_conjTranspose])⟩ j) := by rfl

@[simp, grind =] theorem singularValueVec_apply {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (j : Fin m) : singularValueVec X j = √(selfAdjointEigenvalues
      ⟨Xᵀ * X, isSelfAdjoint_iff.mpr (by simp [star_eq_conjTranspose])⟩ j) := by rfl

private lemma gram_selfAdjointEigenvalues_nonneg {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) : 0 ≤ selfAdjointEigenvalues
      ⟨Xᵀ * X, isSelfAdjoint_iff.mpr (by simp [star_eq_conjTranspose])⟩ j := by
  have hpsd : (Xᵀ * X).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  exact hpsd.eigenvalues₀_nonneg (Fin.cast (Fintype.card_fin m).symm j)

/-- Every coordinate of `singularValueVec X` is nonnegative. -/
theorem singularValueVec_nonneg {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    0 ≤ singularValueVec X j := Real.sqrt_nonneg _

/-- Squaring `singularValueVec X j` recovers the $j$-th ordered eigenvalue of $X^\top X$. -/
@[grind =] theorem sq_singularValueVec {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    singularValueVec X j ^ 2 = selfAdjointEigenvalues
      ⟨Xᵀ * X, isSelfAdjoint_iff.mpr (by simp [star_eq_conjTranspose])⟩ j :=
  Real.sq_sqrt (gram_selfAdjointEigenvalues_nonneg X j)

/-- The ordered singular-value vector `singularValueVec X` is nonincreasing (`Antitone`). -/
theorem antitone_singularValueVec {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) :
    Antitone (singularValueVec X) :=
  fun _ _ hij ↦ Real.sqrt_le_sqrt (antitone_selfAdjointEigenvalues _ hij)

@[simp, grind =] theorem singularValueVec_zero (n m : ℕ) :
    singularValueVec (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by
  ext j; have h0 : (⟨(0 : Matrix (Fin n) (Fin m) ℝ)ᵀ * (0 : Matrix (Fin n) (Fin m) ℝ),
      isSelfAdjoint_iff.mpr (by simp)⟩ : selfAdjoint (Matrix (Fin m) (Fin m) ℝ)) = 0 :=
    Subtype.ext (by simp)
  simp only [singularValueVec_apply, Pi.zero_apply, h0, selfAdjointEigenvalues_zero, Real.sqrt_zero]

/-- Continuity of `singularValueVec` on `Matrix (Fin n) (Fin m) ℝ`. -/
@[fun_prop] theorem continuous_singularValueVec {n m : ℕ} :
    Continuous (singularValueVec (n := n) (m := m)) :=
  continuous_pi fun j ↦ Real.continuous_sqrt.comp ((continuous_apply j).comp
    (continuous_selfAdjointEigenvalues.comp
      (Continuous.subtype_mk (continuous_id.matrix_transpose.matrix_mul continuous_id)
        fun X ↦ isSelfAdjoint_iff.mpr (by simp [star_eq_conjTranspose]))))

/-- When $m \le n$, the continuous $\mathbb{R}$-linear rectangular diagonal embedding
$\mathrm{Diag}_{n,m} : \mathbb{R}^m \to \mathbb{R}^{n \times m}$. -/
noncomputable def rectDiagCLM {n m : ℕ} (hmn : m ≤ n) :
    (Fin m → ℝ) →L[ℝ] Matrix (Fin n) (Fin m) ℝ where
  toFun y := Matrix.of fun i j ↦ if i = Fin.castLE hmn j then y j else 0
  map_add' y₁ y₂ := by
    ext i j; simp only [Matrix.add_apply, Matrix.of_apply, Pi.add_apply]; split_ifs <;> ring
  map_smul' r y := by ext i j; simp only [RingHom.id_apply, Matrix.smul_apply, Matrix.of_apply,
    Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  cont := continuous_pi fun i ↦ continuous_pi fun j ↦ by
    simp only [Matrix.of_apply]; split_ifs <;> fun_prop

theorem rectDiagCLM_def {n m : ℕ} (hmn : m ≤ n) (y : Fin m → ℝ) :
    rectDiagCLM hmn y = Matrix.of fun i j ↦ if i = Fin.castLE hmn j then y j else 0 := by rfl

@[simp, grind =] theorem rectDiagCLM_apply {n m : ℕ} (hmn : m ≤ n) (y : Fin m → ℝ)
    (i : Fin n) (j : Fin m) :
    rectDiagCLM hmn y i j = if i = Fin.castLE hmn j then y j else 0 := by rfl

/-- Inner Gram product of two rectangular diagonal matrices (`m ≤ n`). -/
theorem transpose_rectDiagCLM_mul {n m : ℕ} (hmn : m ≤ n) (u v : Fin m → ℝ) :
    (rectDiagCLM hmn u)ᵀ * rectDiagCLM hmn v = Matrix.diagonal (fun j ↦ u j * v j) := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rectDiagCLM_apply, Matrix.diagonal_apply]
  by_cases hjj : j₁ = j₂
  · subst hjj; rw [Finset.sum_eq_single (Fin.castLE hmn j₁)
      (fun i _ hi ↦ by simp [hi]) (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
  · simp only [hjj, ↓reduceIte]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = Fin.castLE hmn j₁
    · subst hi; simp [show Fin.castLE hmn j₁ ≠ Fin.castLE hmn j₂ from
        fun h ↦ hjj ((Fin.castLE_injective hmn) h)]
    · simp [hi]

/-- Outer Gram product of two rectangular diagonal matrices (`m ≤ n`). -/
theorem rectDiagCLM_mul_transpose {n m : ℕ} (hmn : m ≤ n) (u v : Fin m → ℝ) :
    rectDiagCLM hmn u * (rectDiagCLM hmn v)ᵀ =
      Matrix.diagonal fun i : Fin n ↦ if hi : (i : ℕ) < m then u ⟨i, hi⟩ * v ⟨i, hi⟩ else 0 := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rectDiagCLM_apply, Matrix.diagonal_apply]
  by_cases hi : (i₁ : ℕ) < m
  · rw [Finset.sum_eq_single (⟨i₁, hi⟩ : Fin m) (fun k _ hk ↦ by
      simp [show i₁ ≠ Fin.castLE hmn k from fun h ↦
        hk (Fin.ext (by simpa using congr_arg Fin.val h.symm))])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have hcast : Fin.castLE hmn ⟨i₁, hi⟩ = i₁ := Fin.ext rfl
    rcases eq_or_ne i₁ i₂ with rfl | hii
    · simp [hi, hcast]
    · simp [hii, hii.symm]
  · simp [hi, show ∀ k : Fin m, i₁ ≠ Fin.castLE hmn k from fun k h ↦ hi (h ▸ k.isLt)]

@[simp, grind =] theorem transpose_rectDiagCLM_mul_self {n m : ℕ} (hmn : m ≤ n) (y : Fin m → ℝ) :
    (rectDiagCLM hmn y)ᵀ * rectDiagCLM hmn y = Matrix.diagonal (fun j ↦ y j ^ 2) := by
  simpa only [sq] using transpose_rectDiagCLM_mul hmn y y

/-- If $y \in \mathbb{R}^m$ is nonincreasing and nonnegative and $m \le n$, then the singular-value
vector of `rectDiagCLM hmn y` equals $y$. -/
theorem singularValueVec_rectDiagCLM_of_antitone {n m : ℕ} (hmn : m ≤ n) {y : Fin m → ℝ}
    (hy_anti : Antitone y) (hy_nn : ∀ j, 0 ≤ y j) : singularValueVec (rectDiagCLM hmn y) = y := by
  have hgram : (⟨(rectDiagCLM hmn y)ᵀ * rectDiagCLM hmn y,
      isSelfAdjoint_iff.mpr (by simp [star_eq_conjTranspose])⟩ :
        selfAdjoint (Matrix (Fin m) (Fin m) ℝ)) = diagSelfAdjointCLM m (fun k ↦ y k ^ 2) :=
    Subtype.ext (transpose_rectDiagCLM_mul_self hmn y)
  ext j; rw [singularValueVec_apply, hgram, selfAdjointEigenvalues_diagSelfAdjointCLM_of_antitone
    (fun _ _ hij ↦ pow_le_pow_left₀ (hy_nn _) (hy_anti hij) 2), Real.sqrt_sq (hy_nn j)]

end CarriersAndDiagonalEmbeddings

/-! ### Section 2: Continuity, One-Dimensional Smoothness, and Reverse $C^p$ Transfer -/

section BaseCasesAndReverseTransfer

/-- **Continuity transfer ($p = 0$) for symmetric eigenvalues**. -/
theorem contDiffAt_zero_comp_selfAdjointEigenvalues {n : ℕ}
    {A₀ : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiffAt ℝ 0 g (selfAdjointEigenvalues A₀)) :
    ContDiffAt ℝ 0 (g ∘ selfAdjointEigenvalues) A₀ :=
  hg.comp A₀ (contDiff_zero.mpr continuous_selfAdjointEigenvalues).contDiffAt

/-- **Continuity transfer ($p = 0$) for singular values**. -/
theorem contDiffAt_zero_comp_singularValueVec {n m : ℕ} {X₀ : Matrix (Fin n) (Fin m) ℝ}
    {h : (Fin m → ℝ) → ℝ} (hh : ContDiffAt ℝ 0 h (singularValueVec X₀)) :
    ContDiffAt ℝ 0 (h ∘ singularValueVec) X₀ :=
  hh.comp X₀ (contDiff_zero.mpr continuous_singularValueVec).contDiffAt

private lemma selfAdjointEigenvalues_diagSelfAdjointCLM_of_le_one {n : ℕ} (hn : n ≤ 1)
    (x : Fin n → ℝ) : selfAdjointEigenvalues (diagSelfAdjointCLM n x) = x := by
  have : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
  exact selfAdjointEigenvalues_diagSelfAdjointCLM_of_antitone
    fun a b _ ↦ by rw [Subsingleton.elim a b]

/-- When $n \le 1$, every coordinate of `selfAdjointEigenvalues A` equals the diagonal entry. -/
theorem selfAdjointEigenvalues_eq_diag_of_le_one {n : ℕ} (hn : n ≤ 1)
    (A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) (i : Fin n) :
    selfAdjointEigenvalues A i = (A : Matrix (Fin n) (Fin n) ℝ) i i := by
  have : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
  have hA_eq : A = diagSelfAdjointCLM n (fun k ↦ (A : Matrix (Fin n) (Fin n) ℝ) k k) :=
    Subtype.ext <| Matrix.ext fun j k ↦ by
      rw [Subsingleton.elim j k, coe_diagSelfAdjointCLM, Matrix.diagonal_apply_eq]
  conv_lhs => rw [hA_eq]
  rw [selfAdjointEigenvalues_diagSelfAdjointCLM_of_le_one hn]

/-- When $n \le 1$, `selfAdjointEigenvalues` is $C^p$ for all $p \in \mathbb{N} \cup \{\infty,
\omega\}$. -/
theorem contDiff_selfAdjointEigenvalues_of_le_one {n : ℕ} (hn : n ≤ 1) {p : WithTop ℕ∞} :
    ContDiff ℝ p (selfAdjointEigenvalues (n := n)) := by
  let diagExtract : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) →L[ℝ] (Fin n → ℝ) :=
    { toFun := fun A i ↦ (A : Matrix (Fin n) (Fin n) ℝ) i i, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl, cont := continuous_pi fun i ↦
        (continuous_apply i).comp ((continuous_apply i).comp continuous_subtypeVal) }
  rw [show selfAdjointEigenvalues (n := n) = diagExtract from
    funext fun A ↦ funext (selfAdjointEigenvalues_eq_diag_of_le_one hn A)]
  exact diagExtract.contDiff

/-- **Unconditional $C^p$ spectral transfer in dimension $n \le 1$**. -/
theorem contDiff_comp_selfAdjointEigenvalues_of_le_one {n : ℕ} (hn : n ≤ 1)
    {p : WithTop ℕ∞} {g : (Fin n → ℝ) → ℝ} (hg : ContDiff ℝ p g) :
    ContDiff ℝ p (g ∘ selfAdjointEigenvalues (n := n)) :=
  hg.comp (contDiff_selfAdjointEigenvalues_of_le_one hn)

/-- **Global $C^p$ spectral equivalence in dimension $n \le 1$**. -/
theorem contDiff_comp_selfAdjointEigenvalues_iff_of_le_one {n : ℕ} (hn : n ≤ 1)
    {p : WithTop ℕ∞} {g : (Fin n → ℝ) → ℝ} :
    ContDiff ℝ p (g ∘ selfAdjointEigenvalues (n := n)) ↔ ContDiff ℝ p g :=
  ⟨fun hcomp ↦ (show (g ∘ selfAdjointEigenvalues) ∘ diagSelfAdjointCLM n = g from funext fun x ↦
    congr_arg g (selfAdjointEigenvalues_diagSelfAdjointCLM_of_le_one hn x)) ▸
      hcomp.comp (diagSelfAdjointCLM n).contDiff,
    contDiff_comp_selfAdjointEigenvalues_of_le_one hn⟩

/-- **Pointwise $C^p$ spectral equivalence in dimension $n \le 1$**. -/
theorem contDiffAt_comp_selfAdjointEigenvalues_iff_of_le_one {n : ℕ} (hn : n ≤ 1)
    {p : WithTop ℕ∞} {A₀ : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)} {g : (Fin n → ℝ) → ℝ} :
    ContDiffAt ℝ p (g ∘ selfAdjointEigenvalues) A₀ ↔
      ContDiffAt ℝ p g (selfAdjointEigenvalues A₀) := by
  refine ⟨fun hcomp ↦ ?_, fun hg ↦
    hg.comp A₀ (contDiff_selfAdjointEigenvalues_of_le_one hn).contDiffAt⟩
  have : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
  have hA₀ : diagSelfAdjointCLM n (selfAdjointEigenvalues A₀) = A₀ :=
    Subtype.ext <| Matrix.ext fun i j ↦ by
      rw [Subsingleton.elim i j, coe_diagSelfAdjointCLM, Matrix.diagonal_apply_eq,
        selfAdjointEigenvalues_eq_diag_of_le_one hn]
  exact (show (g ∘ selfAdjointEigenvalues) ∘ diagSelfAdjointCLM n = g from funext fun x ↦
    congr_arg g (selfAdjointEigenvalues_diagSelfAdjointCLM_of_le_one hn x)) ▸
      ContDiffAt.comp (selfAdjointEigenvalues A₀) (hA₀.symm ▸ hcomp)
        (diagSelfAdjointCLM n).contDiff.contDiffAt

private lemma exists_orth_diag_selfAdjointEigenvalues {n : ℕ}
    (A : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      (A : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (selfAdjointEigenvalues A) * Uᵀ := by
  let hA := isHermitian_iff_isSelfAdjoint.mpr A.property
  let W : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  have hWWt : W * Wᵀ = 1 := by
    simpa [W, star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hWtW : Wᵀ * W = 1 := by
    simpa [W, star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  let P : Matrix (Fin n) (Fin n) ℝ := (eigIdxPerm n).permMatrix ℝ
  have hPPt : P * Pᵀ = 1 := by dsimp only [P]; rw [Matrix.transpose_permMatrix,
    ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  have hPtP : Pᵀ * P = 1 := by dsimp only [P]; rw [Matrix.transpose_permMatrix,
    ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  have hPdiag : P * Matrix.diagonal (selfAdjointEigenvalues A) * Pᵀ =
      Matrix.diagonal hA.eigenvalues := by
    dsimp only [P]; rw [isHermitian_eigenvalues_eq_comp A, Matrix.transpose_permMatrix,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext i j; simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Equiv.Perm.inv_def]
    by_cases hij : i = j <;> simp [hij, eigIdxPerm]
  refine ⟨W * P, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P, hPPt, Matrix.one_mul, hWWt]
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ, hWtW, Matrix.one_mul, hPtP]
  · have hspec := hA.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hspec
    have hspecR : (A : Matrix (Fin n) (Fin n) ℝ) = W * Matrix.diagonal hA.eigenvalues * Wᵀ := by
      simpa [W, star_eq_conjTranspose, Function.comp_def, Matrix.mul_assoc] using hspec
    rw [hspecR, ← hPdiag, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

private lemma isClosed_antitone_pi (n : ℕ) : IsClosed {x : Fin n → ℝ | Antitone x} := by
  rw [show {x : Fin n → ℝ | Antitone x} =
    ⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {x : Fin n → ℝ | x j ≤ x i} by ext x; simp [Antitone]]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_apply j) (continuous_apply i)

private lemma eventually_antitone_comp_imp_stabilizer {n : ℕ} {x₀ : Fin n → ℝ} (hx₀ : Antitone x₀) :
    ∀ᶠ x in 𝓝 x₀, ∀ σ : Equiv.Perm (Fin n), Antitone (x ∘ σ) → x₀ ∘ σ = x₀ := by
  rw [Filter.eventually_all]; intro σ
  by_cases hσ : x₀ ∘ σ = x₀
  · exact Eventually.of_forall fun _ _ ↦ hσ
  · have hnot : x₀ ∘ σ ∉ {z : Fin n → ℝ | Antitone z} := fun hanti ↦
      hσ (Tuple.unique_antitone hanti (show Antitone (x₀ ∘ (1 : Equiv.Perm (Fin n))) from hx₀))
    exact Filter.Eventually.mono ((continuous_pi fun i ↦ continuous_apply (σ i)).tendsto x₀
      ((isClosed_antitone_pi n).isOpen_compl.mem_nhds hnot)) fun _ hx hanti ↦ (hx hanti).elim

private lemma orthConj_diagonal_mem_selfAdjoint {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    U * Matrix.diagonal x * Uᵀ ∈ selfAdjoint (Matrix (Fin n) (Fin n) ℝ) :=
  isSelfAdjoint_iff.mpr (by simp [star_eq_conjTranspose, Matrix.mul_assoc])

/-- **Reverse spectral $C^p$ transfer**: if $g : \mathbb{R}^n \to \mathbb{R}$ is locally invariant
under the permutation stabilizer of $\lambda(A_0)$ and $g \circ \lambda$ is $C^p$ at $A_0$, then
$g$ is $C^p$ at $\lambda(A_0)$. -/
theorem contDiffAt_of_comp_selfAdjointEigenvalues {n : ℕ} {p : WithTop ℕ∞}
    {A₀ : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hg_sym : ∀ᶠ x in 𝓝 (selfAdjointEigenvalues A₀), ∀ σ : Equiv.Perm (Fin n),
      selfAdjointEigenvalues A₀ ∘ σ = selfAdjointEigenvalues A₀ → g (x ∘ σ) = g x)
    (hg_comp : ContDiffAt ℝ p (g ∘ selfAdjointEigenvalues) A₀) :
    ContDiffAt ℝ p g (selfAdjointEigenvalues A₀) := by
  obtain ⟨U₀, _, hU₀tU₀, hA₀_eq⟩ := exists_orth_diag_selfAdjointEigenvalues A₀
  let L : (Fin n → ℝ) →L[ℝ] selfAdjoint (Matrix (Fin n) (Fin n) ℝ) :=
    { toFun := fun x ↦ ⟨U₀ * Matrix.diagonal x * U₀ᵀ, orthConj_diagonal_mem_selfAdjoint U₀ x⟩
      map_add' := fun x y ↦ Subtype.ext <| by
        change U₀ * Matrix.diagonal (x + y) * U₀ᵀ =
          U₀ * Matrix.diagonal x * U₀ᵀ + U₀ * Matrix.diagonal y * U₀ᵀ
        rw [Pi.add_def, ← Matrix.diagonal_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r x ↦ Subtype.ext <| by
        change U₀ * Matrix.diagonal (r • x) * U₀ᵀ = r • (U₀ * Matrix.diagonal x * U₀ᵀ)
        rw [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
      cont := Continuous.subtype_mk ((continuous_const.matrix_mul
        (continuous_subtypeVal.comp (diagSelfAdjointCLM n).continuous)).matrix_mul
        continuous_const) _ }
  have hLx₀ : L (selfAdjointEigenvalues A₀) = A₀ := Subtype.ext hA₀_eq.symm
  have hL_eig (x : Fin n → ℝ) :
      selfAdjointEigenvalues (L x) = x ∘ Tuple.sort (OrderDual.toDual ∘ x) := by
    let σx : Equiv.Perm (Fin n) := Tuple.sort (OrderDual.toDual ∘ x)
    calc selfAdjointEigenvalues (L x) = selfAdjointEigenvalues (diagSelfAdjointCLM n x) :=
          selfAdjointEigenvalues_orthConj hU₀tU₀ (diagSelfAdjointCLM n x) (L x).property
      _ = selfAdjointEigenvalues (diagSelfAdjointCLM n (x ∘ σx)) :=
          (selfAdjointEigenvalues_diagSelfAdjointCLM_perm σx x).symm
      _ = x ∘ σx := selfAdjointEigenvalues_diagSelfAdjointCLM_of_antitone
          (fun _ _ hij ↦ Tuple.monotone_sort (OrderDual.toDual ∘ x) hij)
  have hev : ((g ∘ selfAdjointEigenvalues) ∘ L) =ᶠ[𝓝 (selfAdjointEigenvalues A₀)] g := by
    filter_upwards [hg_sym,
      eventually_antitone_comp_imp_stabilizer (antitone_selfAdjointEigenvalues A₀)] with x hgx hst
    simp only [Function.comp_apply, hL_eig x]
    exact hgx _ (hst _ fun _ _ hij ↦ Tuple.monotone_sort (OrderDual.toDual ∘ x) hij)
  exact (ContDiffAt.comp (selfAdjointEigenvalues A₀) (hLx₀.symm ▸ hg_comp)
    L.contDiff.contDiffAt).congr_of_eventuallyEq hev.symm

private lemma units_int_cast_sq (s : ℤˣ) : (s : ℝ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num

private lemma abs_units_int_cast (s : ℤˣ) : |(s : ℝ)| = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num

/-- **Real singular value decomposition ($m \le n$)**: every $X \in \mathbb{R}^{n \times m}$
factors as $U (\mathrm{rectDiagCLM}\, h_{mn}\, \sigma(X)) V^T$ with orthogonal $U \in O(n)$ and
$V \in O(m)$. -/
theorem exists_orth_mul_rectDiagCLM_singularValueVec {n m : ℕ} (hmn : m ≤ n)
    (X : Matrix (Fin n) (Fin m) ℝ) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin m) (Fin m) ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      V * Vᵀ = 1 ∧ Vᵀ * V = 1 ∧ X = U * rectDiagCLM hmn (singularValueVec X) * Vᵀ := by
  let G : selfAdjoint (Matrix (Fin m) (Fin m) ℝ) :=
    ⟨Xᵀ * X, isSelfAdjoint_iff.mpr (by simp [star_eq_conjTranspose])⟩
  obtain ⟨V, hVVt, hVtV, hG_eq⟩ := exists_orth_diag_selfAdjointEigenvalues G
  let s := singularValueVec X; let M : Matrix (Fin n) (Fin m) ℝ := X * V
  have hMtM : Mᵀ * M = Matrix.diagonal (fun j ↦ s j ^ 2) := by
    have h1 : Vᵀ * (G : Matrix (Fin m) (Fin m) ℝ) * V =
        Matrix.diagonal (selfAdjointEigenvalues G) := by
      rw [hG_eq]
      calc Vᵀ * (V * Matrix.diagonal (selfAdjointEigenvalues G) * Vᵀ) * V
          = (Vᵀ * V) * Matrix.diagonal (selfAdjointEigenvalues G) * (Vᵀ * V) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (selfAdjointEigenvalues G) := by rw [hVtV, Matrix.one_mul, mul_one]
    rw [show (fun j ↦ s j ^ 2) = selfAdjointEigenvalues G from funext (sq_singularValueVec X), ← h1]
    simp only [M, G, Matrix.transpose_mul, Matrix.mul_assoc]
  have hcol_inner (j₁ j₂ : Fin m) :
      ∑ i : Fin n, M i j₁ * M i j₂ = if j₁ = j₂ then s j₁ ^ 2 else 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply] using
      congr_fun₂ hMtM j₁ j₂
  let S : Set (Fin n) := {k | ∃ hk : k.val < m, s ⟨k.val, hk⟩ ≠ 0}
  let col : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦
    if hk : k.val < m then WithLp.toLp 2 (fun i ↦ M i ⟨k.val, hk⟩ / s ⟨k.val, hk⟩) else 0
  have horth : Orthonormal ℝ (S.domRestrict col) := by
    rw [orthonormal_iff_ite]; rintro ⟨k₁, hm₁, hne₁⟩ ⟨k₂, hm₂, hne₂⟩; change ⟪col k₁, col k₂⟫_ℝ = _
    rw [PiLp.inner_apply, show ∑ i : Fin n, ⟪(col k₁).ofLp i, (col k₂).ofLp i⟫_ℝ =
        (∑ i : Fin n, M i ⟨k₁.val, hm₁⟩ * M i ⟨k₂.val, hm₂⟩) /
          (s ⟨k₁.val, hm₁⟩ * s ⟨k₂.val, hm₂⟩) by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [col, hm₁, hm₂, ↓reduceDIte, RCLike.inner_apply, conj_trivial]; ring,
      hcol_inner]
    by_cases hkk : (⟨k₁, hm₁, hne₁⟩ : S) = ⟨k₂, hm₂, hne₂⟩
    · have hfin : (⟨k₁.val, hm₁⟩ : Fin m) = ⟨k₂.val, hm₂⟩ :=
        Fin.ext (congr_arg (fun a : S ↦ a.val.val) hkk)
      simp only [hkk, hfin, ↓reduceIte, sq]; exact div_self (mul_ne_zero hne₂ hne₂)
    · simp [hkk, show (⟨k₁.val, hm₁⟩ : Fin m) ≠ ⟨k₂.val, hm₂⟩ from fun h ↦
        hkk (Subtype.ext (Fin.ext (congr_arg (Fin.val : Fin m → ℕ) h)))]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (ι := Fin n)
    (by simp) horth
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ (b k).ofLp i
  have hUtU : Uᵀ * U = 1 := by
    ext k₁ k₂; have h := (orthonormal_iff_ite.mp b.orthonormal) k₁ k₂
    rw [PiLp.inner_apply] at h; simpa [U, Matrix.mul_apply, Matrix.one_apply, mul_comm] using h
  have hUR : U * rectDiagCLM hmn s = M := by
    ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hmn j)
      (fun k _ hk ↦ by simp [rectDiagCLM_apply, hk]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [U, Matrix.of_apply, rectDiagCLM_apply, ↓reduceIte]; by_cases hsj : s j = 0
    · rw [hsj, mul_zero]
      have h0 : ∑ a : Fin n, M a j ^ 2 = 0 := by simpa [sq, hsj] using hcol_inner j j
      exact (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        fun _ _ ↦ sq_nonneg _).mp h0 i (Finset.mem_univ i))).symm
    · rw [hb (Fin.castLE hmn j) ⟨j.isLt, hsj⟩]
      simp only [col, Fin.val_castLE, j.isLt, ↓reduceDIte, Fin.eta]; exact div_mul_cancel₀ _ hsj
  refine ⟨U, V, mul_eq_one_comm.mp hUtU, hUtU, hVVt, hVtV, ?_⟩
  rw [hUR]; calc X = X * (V * Vᵀ) := by rw [hVVt, Matrix.mul_one]
    _ = M * Vᵀ := by simp only [M, Matrix.mul_assoc]

private lemma eventually_signedPerm_nonneg_antitone_imp_stabilizer {m : ℕ} {y₀ : Fin m → ℝ}
    (hy₀_anti : Antitone y₀) (hy₀_nn : ∀ j, 0 ≤ y₀ j) :
    ∀ᶠ y in 𝓝 y₀, ∀ (ε : Fin m → ℤˣ) (σ : Equiv.Perm (Fin m)),
      Antitone (fun j ↦ (ε j : ℝ) * y (σ j)) → (∀ j, 0 ≤ (ε j : ℝ) * y (σ j)) →
      (fun j ↦ (ε j : ℝ) * y₀ (σ j)) = y₀ := by
  have hclosed : IsClosed {y : Fin m → ℝ | Antitone y ∧ ∀ j, 0 ≤ y j} := by
    rw [show {y : Fin m → ℝ | Antitone y ∧ ∀ j, 0 ≤ y j} =
      {y : Fin m → ℝ | Antitone y} ∩ ⋂ j : Fin m, {y : Fin m → ℝ | (0 : ℝ) ≤ y j} by ext y; simp]
    exact (isClosed_antitone_pi m).inter
      (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j))
  have hev_pair : ∀ p : (Fin m → ℤˣ) × Equiv.Perm (Fin m), ∀ᶠ y in 𝓝 y₀,
      Antitone (fun j ↦ (p.1 j : ℝ) * y (p.2 j)) → (∀ j, 0 ≤ (p.1 j : ℝ) * y (p.2 j)) →
      (fun j ↦ (p.1 j : ℝ) * y₀ (p.2 j)) = y₀ := by
    rintro ⟨ε, σ⟩; by_cases hfix : (fun j ↦ (ε j : ℝ) * y₀ (σ j)) = y₀
    · exact Eventually.of_forall fun _ _ _ ↦ hfix
    · have hnot : (fun j ↦ (ε j : ℝ) * y₀ (σ j)) ∉
          {z : Fin m → ℝ | Antitone z ∧ ∀ j, 0 ≤ z j} := by
        rintro ⟨hanti, hnn⟩; have habs : (fun j ↦ (ε j : ℝ) * y₀ (σ j)) = y₀ ∘ σ := by
          ext j; have h1 := abs_of_nonneg (hnn j)
          rw [abs_mul, abs_units_int_cast, one_mul, abs_of_nonneg (hy₀_nn (σ j))] at h1
          exact h1.symm
        rw [habs] at hanti; exact hfix (habs.trans (Tuple.unique_antitone hanti
          (show Antitone (y₀ ∘ (1 : Equiv.Perm (Fin m))) from hy₀_anti)))
      exact Filter.Eventually.mono
        ((continuous_pi fun j ↦ continuous_const.mul (continuous_apply (σ j))).tendsto y₀
          (hclosed.isOpen_compl.mem_nhds hnot)) fun _ hy hanti hnn ↦ (hy ⟨hanti, hnn⟩).elim
  exact (Filter.eventually_all.mpr hev_pair).mono fun _ hy ε σ ↦ hy (ε, σ)

/-- **Reverse singular-value $C^p$ transfer ($m \le n$)**: if $h : \mathbb{R}^m \to \mathbb{R}$ is
locally invariant under the hyperoctahedral stabilizer of $\sigma(X_0)$ and $h \circ \sigma$ is
$C^p$ at $X_0$, then $h$ is $C^p$ at $\sigma(X_0)$. -/
theorem contDiffAt_of_comp_singularValueVec {n m : ℕ} (hmn : m ≤ n) {p : WithTop ℕ∞}
    {X₀ : Matrix (Fin n) (Fin m) ℝ} {h : (Fin m → ℝ) → ℝ}
    (hh_sym : ∀ᶠ y in 𝓝 (singularValueVec X₀), ∀ (ε : Fin m → ℤˣ) (σ : Equiv.Perm (Fin m)),
      (fun j ↦ (ε j : ℝ) * singularValueVec X₀ (σ j)) = singularValueVec X₀ →
      h (fun j ↦ (ε j : ℝ) * y (σ j)) = h y)
    (hh_comp : ContDiffAt ℝ p (h ∘ singularValueVec) X₀) :
    ContDiffAt ℝ p h (singularValueVec X₀) := by
  obtain ⟨U₀, V₀, _, hU₀tU₀, _, hV₀tV₀, hX₀_eq⟩ :=
    exists_orth_mul_rectDiagCLM_singularValueVec hmn X₀
  let L : (Fin m → ℝ) →L[ℝ] Matrix (Fin n) (Fin m) ℝ :=
    { toFun := fun y ↦ U₀ * rectDiagCLM hmn y * V₀ᵀ
      map_add' := fun y₁ y₂ ↦ by rw [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r y ↦ by simp only [RingHom.id_apply, map_smul, Matrix.mul_smul, smul_mul]
      cont := (continuous_const.matrix_mul (rectDiagCLM hmn).continuous).matrix_mul
        continuous_const }
  have hLy₀ : L (singularValueVec X₀) = X₀ := hX₀_eq.symm
  have hL_sv (y : Fin m → ℝ) : ∃ (εy : Fin m → ℤˣ) (σy : Equiv.Perm (Fin m)),
      singularValueVec (L y) = fun j ↦ (εy j : ℝ) * y (σy j) := by
    let σy : Equiv.Perm (Fin m) := Tuple.sort (OrderDual.toDual ∘ fun j ↦ |y j|)
    let εy : Fin m → ℤˣ := fun j ↦ if 0 ≤ y (σy j) then 1 else -1
    refine ⟨εy, σy, ?_⟩; let zy : Fin m → ℝ := fun j ↦ (εy j : ℝ) * y (σy j)
    have hzy_abs (j : Fin m) : zy j = |y (σy j)| := by
      dsimp only [zy, εy]; split_ifs with h0
      · simp [abs_of_nonneg h0]
      · simp [abs_of_neg (not_le.mp h0)]
    have hzy_anti : Antitone zy := fun i j hij ↦ by
      rw [hzy_abs, hzy_abs]; exact Tuple.monotone_sort (OrderDual.toDual ∘ fun k ↦ |y k|) hij
    have hzy_nn (j : Fin m) : 0 ≤ zy j := by rw [hzy_abs]; exact abs_nonneg _
    have hLy_gram : (L y)ᵀ * L y = V₀ * Matrix.diagonal (fun j ↦ y j ^ 2) * V₀ᵀ := by
      change (U₀ * rectDiagCLM hmn y * V₀ᵀ)ᵀ * (U₀ * rectDiagCLM hmn y * V₀ᵀ) = _
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc V₀ * ((rectDiagCLM hmn y)ᵀ * U₀ᵀ) * (U₀ * rectDiagCLM hmn y * V₀ᵀ)
          = V₀ * ((rectDiagCLM hmn y)ᵀ * (U₀ᵀ * U₀) * rectDiagCLM hmn y) * V₀ᵀ := by
            simp only [Matrix.mul_assoc]
        _ = V₀ * Matrix.diagonal (fun j ↦ y j ^ 2) * V₀ᵀ := by
            rw [hU₀tU₀, Matrix.mul_one, transpose_rectDiagCLM_mul_self]
    have hzy_sq : (fun j ↦ zy j ^ 2) = (fun j ↦ y j ^ 2) ∘ σy := by
      ext j; simp only [zy, Function.comp_apply, mul_pow, units_int_cast_sq, one_mul]
    have heig : selfAdjointEigenvalues
        ⟨(L y)ᵀ * L y, isSelfAdjoint_iff.mpr (by simp [star_eq_conjTranspose])⟩ =
        fun k ↦ zy k ^ 2 :=
      (congr_arg selfAdjointEigenvalues (Subtype.ext hLy_gram)).trans <|
        (selfAdjointEigenvalues_orthConj hV₀tV₀ (diagSelfAdjointCLM m (fun j ↦ y j ^ 2))
          (orthConj_diagonal_mem_selfAdjoint V₀ (fun j ↦ y j ^ 2))).trans <|
        (selfAdjointEigenvalues_diagSelfAdjointCLM_perm σy _).symm.trans <| by
          rw [← hzy_sq]; exact selfAdjointEigenvalues_diagSelfAdjointCLM_of_antitone
            (fun _ _ hij ↦ pow_le_pow_left₀ (hzy_nn _) (hzy_anti hij) 2)
    ext j; rw [singularValueVec_apply, heig, Real.sqrt_sq (hzy_nn j)]
  have hev : ((h ∘ singularValueVec) ∘ L) =ᶠ[𝓝 (singularValueVec X₀)] h := by
    filter_upwards [hh_sym, eventually_signedPerm_nonneg_antitone_imp_stabilizer
      (antitone_singularValueVec X₀) (singularValueVec_nonneg X₀)] with y hhy hst
    obtain ⟨εy, σy, hsv⟩ := hL_sv y
    have hanti : Antitone (fun j ↦ (εy j : ℝ) * y (σy j)) := hsv ▸ antitone_singularValueVec (L y)
    have hnn (j : Fin m) : 0 ≤ (εy j : ℝ) * y (σy j) :=
      congr_fun hsv j ▸ singularValueVec_nonneg (L y) j
    simp only [Function.comp_apply, hsv]; exact hhy εy σy (hst εy σy hanti hnn)
  exact (ContDiffAt.comp (singularValueVec X₀) (hLy₀.symm ▸ hh_comp)
    L.contDiff.contDiffAt).congr_of_eventuallyEq hev.symm
end BaseCasesAndReverseTransfer

/-! ### Section 3: Local-to-Global Invariant Smooth Bump Extensions -/

section InvariantBumpExtension

/-- **Local-to-global finite isometric-group invariant $C^p$ bump extension**. -/
theorem exists_isometric_invariant_contDiff_hasCompactSupport_eq_nhds
    {d : ℕ} {G : Type*} [Group G] [Finite G]
    (act : G → EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hact_one : ∀ x, act 1 x = x) (hact_mul : ∀ γ₁ γ₂ x, act (γ₁ * γ₂) x = act γ₁ (act γ₂ x))
    {x₀ : EuclideanSpace ℝ (Fin d)} {g : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℕ∞}
    (hg : ∃ U ∈ 𝓝 x₀, ContDiffOn ℝ p g U)
    (hsym : ∀ᶠ x in 𝓝 x₀, ∀ γ : G, act γ x₀ = x₀ → g (act γ x) = g x) :
    ∃ gExt : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ (γ : G) (x : EuclideanSpace ℝ (Fin d)), gExt (act γ x) = gExt x) ∧
      ContDiff ℝ p gExt ∧ HasCompactSupport gExt ∧ gExt =ᶠ[𝓝 x₀] g := by
  classical
  let _ : Fintype G := Fintype.ofFinite G; obtain ⟨U, hU_mem, hU_diff⟩ := hg
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff_ball.mp
    (hsym.and (Filter.eventually_mem_set.mpr hU_mem))
  let nonStab : Finset G := Finset.univ.filter fun γ : G ↦ act γ x₀ ≠ x₀
  have hex_r : ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ ∀ γ : G, act γ x₀ ≠ x₀ → 3 * r ≤ dist (act γ x₀) x₀ := by
    by_cases hne : nonStab.Nonempty
    · let distf (γ : G) : ℝ := dist (act γ x₀) x₀
      obtain ⟨γ₀, hγ₀, hδ_eq⟩ := Finset.exists_mem_eq_inf' hne distf
      have hδ_pos : 0 < nonStab.inf' hne distf :=
        hδ_eq ▸ dist_pos.mpr (Finset.mem_filter.mp hγ₀).2
      refine ⟨min r₀ (nonStab.inf' hne distf / 3), lt_min hr₀_pos (by positivity),
        min_le_left _ _, fun γ hγ ↦ ?_⟩
      have hmem : γ ∈ nonStab := Finset.mem_filter.mpr ⟨Finset.mem_univ γ, hγ⟩
      linarith [Finset.inf'_le distf hmem, min_le_right r₀ (nonStab.inf' hne distf / 3)]
    · exact ⟨r₀, hr₀_pos, le_rfl, fun γ hγ ↦
        (hne ⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ⟩⟩).elim⟩
  obtain ⟨r, hr_pos, hr_le, hsep⟩ := hex_r
  let b : ContDiffBump x₀ :=
    { rIn := r / 3, rOut := 2 * r / 3, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
  let g₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ b x * g x
  have hg₀_diff : ContDiff ℝ p g₀ := by
    rw [contDiff_iff_contDiffAt]; intro x; by_cases hx : x ∈ Metric.ball x₀ r
    · exact b.contDiff.contDiffAt.mul
        ((hU_diff.mono fun y hy ↦ (hr₀ y (Metric.ball_subset_ball hr_le hy)).2).contDiffAt
          (Metric.isOpen_ball.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hx_mem : x ∈ (Metric.closedBall x₀ (2 * r / 3))ᶜ := by
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le]
        simp only [Metric.mem_ball, not_lt] at hx; linarith
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx_mem] with y hy
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hy
      simp only [g₀, b.zero_of_le_dist hy.le, zero_mul]
  have hg₀_supp : HasCompactSupport g₀ := b.hasCompactSupport.mul_right
  let stab : Finset G := Finset.univ.filter fun γ : G ↦ act γ x₀ = x₀
  have hstab_pos : (0 : ℝ) < stab.card := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hact_one x₀⟩⟩)
  let gExt : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (stab.card : ℝ)⁻¹ * ∑ γ : G, g₀ (act γ⁻¹ x)
  refine ⟨gExt, ?_, contDiff_const.mul (ContDiff.sum fun γ _ ↦
    hg₀_diff.comp (act γ⁻¹).toContinuousLinearEquiv.contDiff), ?_, ?_⟩
  · intro τ x; simp only [gExt]; congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft τ⁻¹) _ _ fun γ ↦ ?_
    change g₀ (act γ⁻¹ (act τ x)) = g₀ (act (τ⁻¹ * γ)⁻¹ x)
    rw [_root_.mul_inv_rev, inv_inv, hact_mul]
  · convert (HasCompactSupport.finset_sum fun γ (_ : γ ∈ Finset.univ) ↦
      hg₀_supp.comp_homeomorph (act γ⁻¹).toHomeomorph).comp_left
        (g := ((stab.card : ℝ)⁻¹ * ·)) (mul_zero _) using 1
    ext x; simp [gExt]
  · filter_upwards [Metric.ball_mem_nhds x₀ (by linarith : 0 < r / 3)] with x hx
    simp only [Metric.mem_ball] at hx; simp only [gExt]
    have hterm (γ : G) : g₀ (act γ⁻¹ x) = if γ ∈ stab then g x else 0 := by
      by_cases hγ : γ ∈ stab
      · simp only [hγ, ↓reduceIte]
        have hfix_inv : act γ⁻¹ x₀ = x₀ := by
          conv_lhs => rw [← (Finset.mem_filter.mp hγ).2]
          rw [← hact_mul, inv_mul_cancel, hact_one]
        have hdist : dist (act γ⁻¹ x) x₀ = dist x x₀ := by
          conv_lhs => rw [← hfix_inv]
          exact (act γ⁻¹).isometry.dist_eq x x₀
        simp only [g₀, b.one_of_mem_closedBall (by rw [Metric.mem_closedBall, hdist]; exact hx.le),
          one_mul, (hr₀ x (Metric.mem_ball.mpr (by linarith))).1 γ⁻¹ hfix_inv]
      · simp only [hγ, ↓reduceIte]
        have h1 : dist (act γ⁻¹ x) x₀ = dist x (act γ x₀) := by
          rw [← (act γ).isometry.dist_eq, ← hact_mul, mul_inv_cancel, hact_one]
        have htri := dist_triangle (act γ x₀) x x₀; rw [dist_comm (act γ x₀) x] at htri
        have h3 := hsep γ (by simpa only [stab, Finset.mem_filter, Finset.mem_univ,
          true_and] using hγ)
        simp only [g₀, b.zero_of_le_dist (by linarith : 2 * r / 3 ≤ dist (act γ⁻¹ x) x₀), zero_mul]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      inv_mul_cancel_left₀ hstab_pos.ne']

private lemma exists_pi_invariant_contDiff_eq_nhds {d : ℕ} {G : Type*} [Group G] [Finite G]
    (act : G → EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hact_one : ∀ x, act 1 x = x) (hact_mul : ∀ γ₁ γ₂ x, act (γ₁ * γ₂) x = act γ₁ (act γ₂ x))
    {x₀ : Fin d → ℝ} {g : (Fin d → ℝ) → ℝ} {p : ℕ∞} (hg : ∃ U ∈ 𝓝 x₀, ContDiffOn ℝ p g U)
    (hsym : ∀ᶠ x in 𝓝 x₀, ∀ γ : G,
      EuclideanSpace.equiv (Fin d) ℝ (act γ ((EuclideanSpace.equiv (Fin d) ℝ).symm x₀)) = x₀ →
      g (EuclideanSpace.equiv (Fin d) ℝ (act γ ((EuclideanSpace.equiv (Fin d) ℝ).symm x))) = g x) :
    ∃ gExt : (Fin d → ℝ) → ℝ, (∀ (γ : G) (x : Fin d → ℝ),
      gExt (EuclideanSpace.equiv (Fin d) ℝ (act γ ((EuclideanSpace.equiv (Fin d) ℝ).symm x))) =
        gExt x) ∧ ContDiff ℝ p gExt ∧ gExt =ᶠ[𝓝 x₀] g := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  have he : Tendsto e (𝓝 (e.symm x₀)) (𝓝 x₀) := by
    simpa only [e.apply_symm_apply] using e.continuous.tendsto (e.symm x₀)
  obtain ⟨U, hU_mem, hU_diff⟩ := hg
  obtain ⟨gExt₀, hinv₀, hdiff₀, _, heq₀⟩ :=
    exists_isometric_invariant_contDiff_hasCompactSupport_eq_nhds act hact_one hact_mul
      ⟨e ⁻¹' U, he hU_mem, hU_diff.comp e.contDiff.contDiffOn (Set.mapsTo_preimage e U)⟩
      ((he.eventually hsym).mono fun x hx γ hfix ↦ by
        simpa only [e, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using
          hx γ (by simpa only [e, ContinuousLinearEquiv.apply_symm_apply] using congr_arg e hfix))
  exact ⟨gExt₀ ∘ e.symm, fun γ x ↦ by simpa [e] using hinv₀ γ (e.symm x),
    hdiff₀.comp e.symm.contDiff, Filter.Eventually.mono (e.symm.continuous.tendsto x₀ heq₀)
      fun _ hx ↦ by simpa [Function.comp_apply] using hx⟩

/-- **Local-to-global $S_n$-invariant $C^p$ bump extension on `Fin n → ℝ`**. -/
theorem exists_perm_invariant_contDiff_eq_nhds {n : ℕ} {p : ℕ∞}
    {x₀ : Fin n → ℝ} {g : (Fin n → ℝ) → ℝ} (hg : ∃ U ∈ 𝓝 x₀, ContDiffOn ℝ p g U)
    (hsym : ∀ᶠ x in 𝓝 x₀, ∀ σ : Equiv.Perm (Fin n), x₀ ∘ σ = x₀ → g (x ∘ σ) = g x) :
    ∃ gExt : (Fin n → ℝ) → ℝ, (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), gExt (x ∘ σ) = gExt x) ∧
      ContDiff ℝ p gExt ∧ gExt =ᶠ[𝓝 x₀] g := by
  obtain ⟨gExt, hinv, hdiff, heq⟩ := exists_pi_invariant_contDiff_eq_nhds
    (fun σ : Equiv.Perm (Fin n) ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ)
    (fun x ↦ by ext i; rfl) (fun _ _ x ↦ by ext i; rfl) hg
    (hsym.mono fun _ hx σ hfix ↦ hx σ.symm hfix)
  exact ⟨gExt, fun σ x ↦ hinv σ.symm x, hdiff, heq⟩

private structure SignedPermGrp (m : ℕ) where
  perm : Equiv.Perm (Fin m)
  sign : Fin m → ℤˣ

private instance {m : ℕ} : Finite (SignedPermGrp m) :=
  Finite.of_equiv (Equiv.Perm (Fin m) × (Fin m → ℤˣ))
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun γ ↦ (γ.perm, γ.sign), fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance {m : ℕ} : Group (SignedPermGrp m) where
  one := ⟨1, fun _ ↦ 1⟩
  mul γ₁ γ₂ := ⟨γ₁.perm * γ₂.perm, fun j ↦ γ₁.sign j * γ₂.sign (γ₁.perm.symm j)⟩
  inv γ := ⟨γ.perm⁻¹, fun j ↦ (γ.sign (γ.perm j))⁻¹⟩
  mul_assoc _ _ _ := congr_arg₂ SignedPermGrp.mk (_root_.mul_assoc _ _ _)
    (funext fun _ ↦ _root_.mul_assoc _ _ _)
  one_mul _ := congr_arg₂ SignedPermGrp.mk (_root_.one_mul _) (funext fun _ ↦ _root_.one_mul _)
  mul_one _ := congr_arg₂ SignedPermGrp.mk (_root_.mul_one _) (funext fun _ ↦ _root_.mul_one _)
  inv_mul_cancel a := congr_arg₂ SignedPermGrp.mk (_root_.inv_mul_cancel _)
    (funext fun j ↦ _root_.inv_mul_cancel (a.sign (a.perm j)))

private noncomputable def signedPermActEuc {m : ℕ} (γ : SignedPermGrp m) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun y := WithLp.toLp 2 fun j ↦ (γ.sign j : ℝ) * y.ofLp (γ.perm.symm j)
  invFun y := WithLp.toLp 2 fun j ↦ ((γ.sign (γ.perm j))⁻¹ : ℝ) * y.ofLp (γ.perm j)
  left_inv y := by ext j; rcases Int.units_eq_one_or (γ.sign (γ.perm j)) with hs | hs <;>
    simp [Equiv.symm_apply_apply, hs]
  right_inv y := by ext j; simp only [Equiv.apply_symm_apply]; rcases
    Int.units_eq_one_or (γ.sign j) with hs | hs <;> simp [hs]
  map_add' y₁ y₂ := by ext j; simp [mul_add]
  map_smul' r y := by ext j; simp [mul_left_comm]
  norm_map' y := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change ∑ j : Fin m, ‖(γ.sign j : ℝ) * y.ofLp (γ.perm.symm j)‖ ^ 2 = ∑ i : Fin m, ‖y.ofLp i‖ ^ 2
    rw [show ∑ j : Fin m, ‖(γ.sign j : ℝ) * y.ofLp (γ.perm.symm j)‖ ^ 2 =
        ∑ j : Fin m, ‖y.ofLp (γ.perm.symm j)‖ ^ 2 from Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_mul, Real.norm_eq_abs, abs_units_int_cast, one_mul]]
    exact Equiv.sum_comp γ.perm.symm fun j ↦ ‖y.ofLp j‖ ^ 2

/-- **Local-to-global hyperoctahedral $B_m$-invariant $C^p$ bump extension on `Fin m → ℝ`**. -/
theorem exists_signedPerm_invariant_contDiff_eq_nhds {m : ℕ} {p : ℕ∞}
    {y₀ : Fin m → ℝ} {h : (Fin m → ℝ) → ℝ} (hh : ∃ U ∈ 𝓝 y₀, ContDiffOn ℝ p h U)
    (hsym : ∀ᶠ y in 𝓝 y₀, ∀ (ε : Fin m → ℤˣ) (σ : Equiv.Perm (Fin m)),
      (fun j ↦ (ε j : ℝ) * y₀ (σ j)) = y₀ → h (fun j ↦ (ε j : ℝ) * y (σ j)) = h y) :
    ∃ hExt : (Fin m → ℝ) → ℝ, (∀ (σ : Equiv.Perm (Fin m)) (y : Fin m → ℝ), hExt (y ∘ σ) = hExt y) ∧
      (∀ (ε : Fin m → ℤˣ) (y : Fin m → ℝ), hExt (fun j ↦ (ε j : ℝ) * y j) = hExt y) ∧
      ContDiff ℝ p hExt ∧ hExt =ᶠ[𝓝 y₀] h := by
  have hact_one (y : EuclideanSpace ℝ (Fin m)) : signedPermActEuc 1 y = y := by
    ext j; change ((1 : ℤˣ) : ℝ) * y.ofLp j = y.ofLp j; simp
  have hact_mul (γ₁ γ₂ : SignedPermGrp m) (y : EuclideanSpace ℝ (Fin m)) :
      signedPermActEuc (γ₁ * γ₂) y = signedPermActEuc γ₁ (signedPermActEuc γ₂ y) := by
    ext j; change ((γ₁.sign j * γ₂.sign (γ₁.perm.symm j) : ℤˣ) : ℝ) *
        y.ofLp (γ₂.perm.symm (γ₁.perm.symm j)) =
      (γ₁.sign j : ℝ) * ((γ₂.sign (γ₁.perm.symm j) : ℝ) * y.ofLp (γ₂.perm.symm (γ₁.perm.symm j)))
    push_cast [Units.val_mul]; ring
  obtain ⟨hExt, hinv, hdiff, heq⟩ := exists_pi_invariant_contDiff_eq_nhds signedPermActEuc
    hact_one hact_mul hh (hsym.mono fun _ hy γ hfix ↦ hy γ.sign γ.perm.symm hfix)
  refine ⟨hExt, fun σ y ↦ ?_, fun ε y ↦ hinv ⟨1, ε⟩ y, hdiff, heq⟩
  convert hinv ⟨σ.symm, fun _ ↦ 1⟩ y using 2
  ext j; change y (σ j) = ((1 : ℤˣ) : ℝ) * y (σ j); simp
end InvariantBumpExtension

end PaperLib.Matrix
