/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Multilinear.Hyperdeterminant

import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Congruence Covariance and Nullstellensatz for Hyperdeterminants

This module establishes the transformation and vanishing laws of `Hypermatrix.hyperdet` from
`PaperLib.RingTheory.MvPolynomial.MacaulayResultant.Composition` and
`PaperLib.RingTheory.MvPolynomial.MacaulayResultant.ZeroLocus`, together with base-case
specializations and sharpness over `ℝ`:

1. **Mode-`k` congruence covariance (`Hypermatrix.hyperdet_congruenceTransform`)**:
   For `1 ≤ n`, `2 ≤ k`, `A : Hypermatrix k (Fin n) R`, and `Z : Matrix (Fin n) (Fin n) R`,
   `(A.congruenceTransform Z).hyperdet = Z.det ^ (k * (k - 1) ^ (n - 1)) * A.hyperdet`
   (Hu–Huang–Ling–Qi 2013, Prop. 4.4), proved via the Macaulay–Jouanolou composition formula
   `PaperLib.MvPolynomial.multivariateResultant_comp`.
2. **Coordinate-permutation invariance (`Hypermatrix.hyperdet_reindex`)**:
   For `1 ≤ n`, `2 ≤ k`, and any permutation `e : Fin n ≃ Fin n`,
   `(fun m : Fin k → Fin n ↦ A (e ∘ m)).hyperdet = A.hyperdet`.
3. **Algebraically closed non-trivial-kernel criterion (`Hypermatrix.hyperdet_eq_zero_iff`)**:
   Over an algebraically closed field `K`, for `1 ≤ n` and `2 ≤ k`, `A.hyperdet = 0` if and
   only if there exists `x ≠ 0` in `Fin n → K` such that `A.contract x = 0`, deduced from
   `PaperLib.MvPolynomial.multivariateResultant_eq_zero_iff`.
4. **Base-case congruences and sharpness over `ℝ`**:
   Specializations of congruence covariance for `k = 2`
   (`Hypermatrix.hyperdet_congruenceTransform_two`) and `n = 1`
   (`Hypermatrix.hyperdet_congruenceTransform_one_dim`), and an example over `ℝ` showing that
   algebraic closure cannot be dropped in `Hypermatrix.hyperdet_eq_zero_iff`.

## Main results

* `Hypermatrix.hyperdet_congruenceTransform`: mode-`k` congruence scaling by
  `Z.det ^ (k * (k - 1) ^ (n - 1))`.
* `Hypermatrix.hyperdet_reindex`: permutation invariance of `Hypermatrix.hyperdet`.
* `Hypermatrix.hyperdet_eq_zero_iff`: vanishing iff nontrivial contraction kernel over an
  algebraically closed field.
* `Hypermatrix.hyperdet_congruenceTransform_two`,
  `Hypermatrix.hyperdet_congruenceTransform_one_dim`: base-case specializations for `k = 2` and
  `n = 1`.
* `Hypermatrix.exists_real_hyperdet_zero_no_nontrivial_kernel`: sharpness over `ℝ` showing that
  algebraic closure cannot be omitted.

## References

* I. M. Gelfand, M. M. Kapranov, and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser Boston, 1994, DOI: 10.1007/978-0-8176-4771-1.
* S. Hu, Z.-H. Huang, C. Ling, and L. Qi, *On determinants and eigenvalue theory of tensors*,
  J. Symbolic Comput. 50 (2013), 508–531, DOI: 10.1016/j.jsc.2012.10.001.
* L. Qi, *Eigenvalues of a real supersymmetric tensor*, J. Symbolic Comput. 40 (2005), 1302–1324,
  DOI: 10.1016/j.jsc.2005.05.007.
* L. Qi and Z. Luo, *Tensor Analysis: Spectral Theory and Special Tensors*, SIAM, 2017.
* Joshua Cooper, Zhibin Du, *Determinants of Steiner Distance Hypermatrices*, arXiv:2505.10501
  (2025) (source licensed under CC BY 4.0).

## Tags

hyperdeterminant, hypermatrix, congruence covariance, Macaulay resultant, Nullstellensatz
-/

public section

open scoped Matrix

namespace Hypermatrix

/-! ### Section 1: Congruence Covariance, Reindexing, and Nullstellensatz -/

section CongruenceAndNullstellensatz

private lemma multivariateResultant_congr_deg {n : ℕ} (hn : 1 ≤ n) {d₁ d₂ : Fin n → ℕ}
    (hd : d₁ = d₂) (hd₁ : ∀ i, 1 ≤ d₁ i) (hd₂ : ∀ i, 1 ≤ d₂ i) {R : Type*} [CommRing R]
    (F : Fin n → MvPolynomial (Fin n) R) :
    PaperLib.MvPolynomial.multivariateResultant hn hd₁ F =
      PaperLib.MvPolynomial.multivariateResultant hn hd₂ F := by
  subst hd
  rfl

private lemma isHomogeneous_linearForm {n : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    (∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ (MvPolynomial.isHomogeneous_X R j).C_mul _

private lemma multivariateResultant_linearForms_eq_det {n : ℕ} (hn : 1 ≤ n) {R : Type*}
    [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    PaperLib.MvPolynomial.multivariateResultant hn (d := fun _ ↦ 1) (fun _ ↦ le_rfl)
        (fun i : Fin n ↦ ∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j) =
      M.det := by
  rw [PaperLib.MvPolynomial.multivariateResultant_one_eq_det hn (isHomogeneous_linearForm M)]
  congr 1
  ext i j
  rw [Matrix.of_apply, MvPolynomial.coeff_sum]
  refine (Fintype.sum_eq_single j fun c hne ↦ ?_).trans ?_
  · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      Finsupp.single_left_inj Nat.one_ne_zero, hne.symm]
  · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]

/-- **Mode-`k` congruence covariance of hyperdeterminants** (Hu–Huang–Ling–Qi 2013, *On
determinants and eigenvalue theory of tensors*, J. Symbolic Comput. 50, Prop. 4.4): over any
commutative ring `R`, for `1 ≤ n`, `2 ≤ k`, and `Z : Matrix (Fin n) (Fin n) R`,
`(A.congruenceTransform Z).hyperdet = Z.det ^ (k * (k - 1) ^ (n - 1)) * A.hyperdet`. -/
theorem hyperdet_congruenceTransform {R : Type*} [CommRing R] {k n : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (A : Hypermatrix k (Fin n) R) (Z : Matrix (Fin n) (Fin n) R) :
    (A.congruenceTransform Z).hyperdet = Z.det ^ (k * (k - 1) ^ (n - 1)) * A.hyperdet := by
  have hd : 1 ≤ k - 1 := by omega
  -- Step 1: Express the transformed contraction system as the two-fold composition `L ∘ (F ∘ G)`.
  let G : Fin n → MvPolynomial (Fin n) R :=
    fun b ↦ ∑ c : Fin n, MvPolynomial.C (Z b c) * MvPolynomial.X c
  let F : Fin n → MvPolynomial (Fin n) R := A.contractionPoly
  let H : Fin n → MvPolynomial (Fin n) R := fun j ↦ MvPolynomial.aeval G (F j)
  let L : Fin n → MvPolynomial (Fin n) R :=
    fun i ↦ ∑ j : Fin n, MvPolynomial.C (Zᵀ i j) * MvPolynomial.X j
  have hG_hom : ∀ b : Fin n, (G b).IsHomogeneous 1 := isHomogeneous_linearForm Z
  have hF_hom : ∀ j : Fin n, (F j).IsHomogeneous (k - 1) := isHomogeneous_contractionPoly A
  have hH_hom : ∀ j : Fin n, (H j).IsHomogeneous ((k - 1) * 1) :=
    fun j ↦ PaperLib.MvPolynomial.isHomogeneous_aeval_of_isHomogeneous (hF_hom j) hG_hom
  have hL_hom : ∀ i : Fin n, (L i).IsHomogeneous 1 := isHomogeneous_linearForm Zᵀ
  have hpoly : (A.congruenceTransform Z).contractionPoly = fun i ↦ MvPolynomial.aeval H (L i) := by
    funext i
    rw [contractionPoly_congruenceTransform (by omega : 1 ≤ k) A Z i]
    symm
    simp only [L, H, F, G, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X, Matrix.transpose_apply]
  -- Step 2: Apply the Macaulay–Jouanolou composition formula twice and evaluate linear resultants.
  rw [hyperdet_eq_multivariateResultant hn hk, hyperdet_eq_multivariateResultant hn hk, hpoly]
  have hhd1 : 1 ≤ (k - 1) * 1 := by omega
  have hhd2 : ∀ _ : Fin n, 1 ≤ 1 * ((k - 1) * 1) := fun _ ↦ by omega
  have hLH := PaperLib.MvPolynomial.multivariateResultant_comp hn le_rfl hhd1 hL_hom hH_hom
  have hFG := PaperLib.MvPolynomial.multivariateResultant_comp hn hd le_rfl hF_hom hG_hom
  rw [multivariateResultant_linearForms_eq_det hn Zᵀ, Matrix.det_transpose] at hLH
  rw [multivariateResultant_linearForms_eq_det hn Z] at hFG
  have hres_eq1 :
      PaperLib.MvPolynomial.multivariateResultant hn (d := fun _ ↦ k - 1) (fun _ ↦ hd)
          (fun i ↦ MvPolynomial.aeval H (L i)) =
        PaperLib.MvPolynomial.multivariateResultant hn (d := fun _ ↦ 1 * ((k - 1) * 1)) hhd2
          (fun i ↦ MvPolynomial.aeval H (L i)) :=
    multivariateResultant_congr_deg hn (funext fun _ ↦ by rw [one_mul, mul_one]) _ _ _
  -- Step 3: Combine the determinant exponents into `k * (k - 1) ^ (n - 1)`.
  rw [hres_eq1, hLH, hFG]
  have hexp : (k - 1) ^ (n - 1) + (k - 1) ^ n = k * (k - 1) ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, pow_succ]
    have hk1 : 1 + (k - 1) = k := by omega
    calc (k - 1) ^ m + (k - 1) ^ m * (k - 1) = (k - 1) ^ m * (1 + (k - 1)) := by ring
      _ = k * (k - 1) ^ m := by rw [hk1, mul_comm]
  dsimp only [F]
  simp only [one_pow, pow_one, mul_one]
  rw [← hexp, pow_add]
  ring

/-- Reindexing all `k` modes of `A : Hypermatrix k (Fin n) R` by the same permutation
`e : Fin n ≃ Fin n` (`1 ≤ n`, `2 ≤ k`) preserves `A.hyperdet`. -/
theorem hyperdet_reindex {R : Type*} [CommRing R] {k n : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (e : Fin n ≃ Fin n) (A : Hypermatrix k (Fin n) R) :
    hyperdet (fun m : Fin k → Fin n ↦ A (e ∘ m)) = A.hyperdet := by
  let Z : Matrix (Fin n) (Fin n) R := Equiv.Perm.permMatrix R e.symm
  have hZ : ∀ i j : Fin n, Z i j = if i = e j then 1 else 0 := by
    intro i j
    change e.symm.toPEquiv.toMatrix i j = _
    rw [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    have hiff : (j ∈ (some (e.symm i) : Option (Fin n))) ↔ (i = e j) := by
      rw [Option.mem_def, Option.some.injEq, Equiv.symm_apply_eq]
    simp [hiff]
  have hcongr :
      (fun m : Fin k → Fin n ↦ A (e ∘ m)) = A.congruenceTransform Z := by
    ext m
    rw [congruenceTransform_apply, Fintype.sum_eq_single (e ∘ m)]
    · have hprod : (∏ j : Fin k, Z (e (m j)) (m j)) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by rw [hZ, ite_eq_left rfl]
      simp [hprod]
    · intro l hne
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have hzero : Z (l j) (m j) = 0 := by rw [hZ]; exact ite_eq_right hj
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hzero, mul_zero]
  rw [hcongr, hyperdet_congruenceTransform hn hk, Matrix.det_permutation]
  have hpow : ((Equiv.Perm.sign e.symm : ℤ) : R) ^ (k * (k - 1) ^ (n - 1)) = 1 := by
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · have he1 : e = 1 := Subsingleton.elim e 1
      subst he1
      simp
    · have heven : Even (k * (k - 1) ^ (n - 1)) := by
        rcases Nat.even_or_odd k with hk_even | hk_odd
        · exact hk_even.mul_right _
        · exact ((hk_odd.tsub_odd odd_one).pow_of_ne_zero (by omega)).mul_left k
      obtain ⟨r, hr⟩ := heven
      have hsq : ((Equiv.Perm.sign e.symm : ℤ) : R) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign e.symm) with hs | hs <;> simp [hs]
      rw [hr, ← two_mul, pow_mul, hsq, one_pow]
  rw [hpow, one_mul]

/-- Over an algebraically closed field `K`, for `1 ≤ n` and `2 ≤ k`, `A.hyperdet = 0` if and only
if there exists a nonzero vector `x : Fin n → K` satisfying `A.contract x = 0`. -/
theorem hyperdet_eq_zero_iff {K : Type*} [Field K] [IsAlgClosed K] {k n : ℕ}
    (hn : 1 ≤ n) (hk : 2 ≤ k) (A : Hypermatrix k (Fin n) K) :
    A.hyperdet = 0 ↔ ∃ x : Fin n → K, x ≠ 0 ∧ A.contract x = 0 := by
  rw [hyperdet_eq_multivariateResultant hn hk,
    PaperLib.MvPolynomial.multivariateResultant_eq_zero_iff hn
      (fun _ ↦ by omega) (isHomogeneous_contractionPoly A)]
  simp only [eval_contractionPoly, funext_iff, Pi.zero_apply]

end CongruenceAndNullstellensatz

/-! ### Section 2: Base Cases and Sharpness over `ℝ` -/

section BaseCasesAndSharpness

/-- Congruence scaling for `k = 2` (`1 ≤ n`), specialized from
`Hypermatrix.hyperdet_congruenceTransform`. -/
theorem hyperdet_congruenceTransform_two {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (A : Hypermatrix 2 (Fin n) R) (Z : Matrix (Fin n) (Fin n) R) :
    (A.congruenceTransform Z).hyperdet = Z.det ^ (2 * (2 - 1) ^ (n - 1)) * A.hyperdet :=
  hyperdet_congruenceTransform hn le_rfl A Z

/-- Congruence scaling for `n = 1` (`2 ≤ k`), specialized from
`Hypermatrix.hyperdet_congruenceTransform`. -/
theorem hyperdet_congruenceTransform_one_dim {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    (A : Hypermatrix k (Fin 1) R) (Z : Matrix (Fin 1) (Fin 1) R) :
    (A.congruenceTransform Z).hyperdet = Z.det ^ (k * (k - 1) ^ (1 - 1)) * A.hyperdet :=
  hyperdet_congruenceTransform le_rfl hk A Z

/-- **Sharpness witness**: over `ℝ` (dropping `[IsAlgClosed K]`), the order-`3`, dimension-`2`
hypermatrix `A` with `A m = 1` when `m 1 = m 2` (and `0` otherwise) satisfies `A.hyperdet = 0`
while `A.contract x = 0` has no nonzero real solution `x : Fin 2 → ℝ`. -/
theorem exists_real_hyperdet_zero_no_nontrivial_kernel :
    ∃ A : Hypermatrix 3 (Fin 2) ℝ,
      A.hyperdet = 0 ∧ ¬ ∃ x : Fin 2 → ℝ, x ≠ 0 ∧ A.contract x = 0 := by
  let A : Hypermatrix 3 (Fin 2) ℝ := fun m ↦ if m 1 = m 2 then 1 else 0
  refine ⟨A, ?_, ?_⟩
  · rw [hyperdet_fin_two (by decide)]
    have h01 : A.contractionPoly 0 = A.contractionPoly 1 := by
      rw [contractionPoly_apply_succ (r := 2), contractionPoly_apply_succ (r := 2)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have h1 : ∀ i : Fin 2, consIdx i m 1 = m 0 := fun _ ↦ rfl
      have h2 : ∀ i : Fin 2, consIdx i m 2 = m 1 := fun _ ↦ rfl
      simp only [A, h1, h2]
    rw [h01, Polynomial.resultant]
    refine Matrix.det_zero_of_column_eq
      (i := Fin.castAdd 2 (0 : Fin 2)) (j := Fin.natAdd 2 (0 : Fin 2)) (by decide) fun k ↦ ?_
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
  · rintro ⟨x, hx0, hcon⟩
    have h0 := congrFun hcon 0
    simp only [contract_apply_succ, Pi.zero_apply] at h0
    have hsum :
        (∑ m : Fin 2 → Fin 2, A (Fin.cons 0 m) * ∏ j : Fin 2, x (m j)) =
          x 0 ^ 2 + x 1 ^ 2 := by
      rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm]
      simp [A, Fintype.sum_prod_type, Fin.prod_univ_two, sq]
    rw [hsum] at h0
    have hx_zero : x 0 = 0 ∧ x 1 = 0 := by
      constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx0 (funext fun j ↦ by fin_cases j <;> [exact hx_zero.1; exact hx_zero.2])

end BaseCasesAndSharpness

end Hypermatrix
