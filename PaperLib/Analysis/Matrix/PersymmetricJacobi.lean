/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.JacobiSpectrum
public import PaperLib.LinearAlgebra.Matrix.Centrosymmetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Persymmetric Jacobi Matrices: Hochstadt Uniqueness and Kay's Perfect State Transfer Criterion

Spectral reconstruction, symmetry properties, and unitary spin-chain transfer criteria for real
persymmetric (centrosymmetric) Jacobi matrices:

1. **Persymmetric Jacobi matrices and eigenvector parity**: `Matrix.IsPersymmetricJacobiMatrix`,
   `Matrix.isPersymmetricJacobiMatrix_symTridiag_iff`, positive affine closure
   (`Matrix.IsPersymmetricJacobiMatrix.smul_add_smul_one`), and alternating reflection parity
   `Matrix.IsPersymmetricJacobiMatrix.orderedEigenvector_rev`.
2. **Christoffel weights and de Boor--Golub reconstruction (Hochstadt uniqueness)**:
   `Matrix.jacobiWeight`, `Matrix.jacobiPolyInner`, `Matrix.jacobiPolyNormSq`, spectral weight
   identities `Matrix.IsPersymmetricJacobiMatrix.orderedEigenvector_sq_zero` and
   `Matrix.IsPersymmetricJacobiMatrix.prod_superdiag_eq_inv_sum_jacobiWeight`, recurrence
   orthogonality (`Matrix.jacobiRecPoly_jacobiPolyInner_eq_zero`,
   `Matrix.jacobiRecPoly_jacobiPolyNormSq_eq`), Stieltjes/de Boor--Golub reconstruction
   (`Matrix.deBoorGolubMatrix`, `Matrix.IsJacobiMatrix.eq_deBoorGolubMatrix_of_weights`,
   `Matrix.IsPersymmetricJacobiMatrix.eq_deBoorGolubMatrix`), Hochstadt's inverse spectral
   uniqueness (`Matrix.hochstadt_uniqueness`, `Matrix.hochstadt_uniqueness_of_charpoly`), and
   zero-diagonal characterization for symmetric spectra
   (`Matrix.IsPersymmetricJacobiMatrix.diag_eq_zero_of_isSymmetricSpectrum`).
3. **Unitary evolution, Kay's PST criterion, and affine invariance**:
   `Matrix.IsJacobiMatrix.exp_neg_I_smul_mulVec_single_zero_apply`,
   `Matrix.IsPersymmetricJacobiMatrix.exp_neg_I_smul_mulVec_single_zero_apply_last`,
   Kay's necessary and sufficient perfect state transfer characterization
   `Matrix.IsJacobiMatrix.realizesPST_iff_isPersymmetric_and_gaps`, and affine laws
   `Matrix.IsJacobiMatrix.orderedEigenvalues_smul_add_smul_one` and
   `Matrix.exp_neg_I_smul_smul_add_smul_one`.
4. **Witnesses**: `Matrix.persymmetricJacobiWitnessFin2` and
   `Matrix.not_isPersymmetricJacobiMatrix_jacobiWitnessFin3`.

## References

* Mia Gabriella Escobar, Valentin Garcia, Anastasiia Minenkova, *Early State Exclusion in
  7-Qubit Spin Chains*, arXiv:2507.18767 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped BigOperators InnerProductSpace Matrix

namespace Matrix

open PaperLib.Matrix (reversal reversal_mul_mul_reversal reversal_mul_self)

/-! ### 1. Persymmetric Jacobi Matrices and Eigenvector Parity -/

section PersymmetricDefinition

/-- A real `n × n` matrix `J` is a *persymmetric Jacobi matrix* if it is a Jacobi matrix and is
centrosymmetric (`J i j = J i.rev j.rev`). -/
def IsPersymmetricJacobiMatrix {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  J.IsJacobiMatrix ∧ J.IsCentrosymmetric

/-- Definitional characterization of `Matrix.IsPersymmetricJacobiMatrix`. -/
theorem isPersymmetricJacobiMatrix_def {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) :
    J.IsPersymmetricJacobiMatrix = (J.IsJacobiMatrix ∧ J.IsCentrosymmetric) := rfl

/-- Equivalence characterization of `Matrix.IsPersymmetricJacobiMatrix`. -/
@[simp, grind =]
theorem isPersymmetricJacobiMatrix_iff {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ} :
    J.IsPersymmetricJacobiMatrix ↔ J.IsJacobiMatrix ∧ J.IsCentrosymmetric := Iff.rfl

/-- Extract the underlying `Matrix.IsJacobiMatrix` hypothesis. -/
theorem IsPersymmetricJacobiMatrix.isJacobiMatrix {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsPersymmetricJacobiMatrix) : J.IsJacobiMatrix := hJ.1

/-- Extract the underlying `Matrix.IsCentrosymmetric` hypothesis. -/
theorem IsPersymmetricJacobiMatrix.isCentrosymmetric {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsPersymmetricJacobiMatrix) : J.IsCentrosymmetric := hJ.2

/-- Every persymmetric Jacobi matrix is symmetric. -/
theorem IsPersymmetricJacobiMatrix.isSymm {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsPersymmetricJacobiMatrix) : J.IsSymm := hJ.isJacobiMatrix.isSymm

/-- Every persymmetric Jacobi matrix is Hermitian over `ℝ`. -/
theorem IsPersymmetricJacobiMatrix.isHermitian {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsPersymmetricJacobiMatrix) : J.IsHermitian := hJ.isJacobiMatrix.isHermitian

/-- `symTridiag n a b` is a persymmetric Jacobi matrix iff all off-diagonal weights `b i` are
strictly positive and both `a` and `b` are palindromic (`a i = a i.rev` and
`b i = b (n - 2 - i)`). -/
theorem isPersymmetricJacobiMatrix_symTridiag_iff {n : ℕ} (a : Fin n → ℝ) (b : Fin (n - 1) → ℝ) :
    (symTridiag n a b).IsPersymmetricJacobiMatrix ↔
      (∀ i : Fin (n - 1), 0 < b i) ∧ (∀ i : Fin n, a i = a i.rev) ∧
        (∀ i : Fin (n - 1), b i = b ⟨n - 2 - i.val, by omega⟩) := by
  rw [isPersymmetricJacobiMatrix_iff, isJacobiMatrix_symTridiag_iff]
  constructor
  · rintro ⟨hb, hcent⟩
    refine ⟨hb, fun i ↦ ?_, fun i ↦ ?_⟩
    · simpa only [symTridiag_apply_self] using hcent.apply i i
    · let k : Fin (n - 1) := ⟨n - 2 - i.val, by omega⟩
      have h := hcent.apply ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
      have hi1 : Fin.rev (⟨i.val, by omega⟩ : Fin n) = ⟨k.val + 1, by omega⟩ :=
        Fin.ext (by simp [k]; omega)
      have hi2 : Fin.rev (⟨i.val + 1, by omega⟩ : Fin n) = ⟨k.val, by omega⟩ :=
        Fin.ext (by simp [k]; omega)
      rw [symTridiag_succ, hi1, hi2, symTridiag_pred] at h
      exact h
  · rintro ⟨hb, ha, hbrev⟩
    refine ⟨hb, fun i j ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; rw [symTridiag_apply_self, symTridiag_apply_self, ha i]
    · by_cases h1 : i.val + 1 = j.val
      · let k : Fin (n - 1) := ⟨i.val, by omega⟩
        let r : Fin (n - 1) := ⟨n - 2 - k.val, by omega⟩
        have hL : symTridiag n a b i j = b k := by
          simpa only [show i = ⟨k.val, by omega⟩ from rfl,
            show j = ⟨k.val + 1, by omega⟩ from Fin.ext h1.symm] using symTridiag_succ a b k
        have hR : symTridiag n a b i.rev j.rev = b r := by
          simpa only [show i.rev = ⟨r.val + 1, by omega⟩ from Fin.ext (by simp [r, k]; omega),
            show j.rev = ⟨r.val, by omega⟩ from Fin.ext (by simp [r, k]; omega)] using
            symTridiag_pred a b r
        rw [hL, hR]; exact hbrev k
      · by_cases h2 : j.val + 1 = i.val
        · let k : Fin (n - 1) := ⟨j.val, by omega⟩
          let r : Fin (n - 1) := ⟨n - 2 - k.val, by omega⟩
          have hL : symTridiag n a b i j = b k := by
            simpa only [show i = ⟨k.val + 1, by omega⟩ from Fin.ext h2.symm,
              show j = ⟨k.val, by omega⟩ from rfl] using symTridiag_pred a b k
          have hR : symTridiag n a b i.rev j.rev = b r := by
            simpa only [show i.rev = ⟨r.val, by omega⟩ from Fin.ext (by simp [r, k]; omega),
              show j.rev = ⟨r.val + 1, by omega⟩ from Fin.ext (by simp [r, k]; omega)] using
              symTridiag_succ a b r
          rw [hL, hR]; exact hbrev k
        · rw [symTridiag_eq_zero_of_dist_gt_one _ _ hij h1 h2,
            symTridiag_eq_zero_of_dist_gt_one _ _ (Fin.rev_injective.ne hij)
              (by simp; omega) (by simp; omega)]

/-- Positive affine transformations `c • J + μ • 1` (`0 < c`) preserve
`Matrix.IsPersymmetricJacobiMatrix`. -/
theorem IsPersymmetricJacobiMatrix.smul_add_smul_one {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsPersymmetricJacobiMatrix) {c : ℝ} (hc : 0 < c) (μ : ℝ) :
    (c • J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsPersymmetricJacobiMatrix :=
  ⟨hJ.isJacobiMatrix.smul_add_smul_one hc μ,
    (hJ.isCentrosymmetric.smul c).add (isCentrosymmetric_one.smul μ)⟩

private lemma mulVec_rev_of_isCentrosymmetric {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hcent : J.IsCentrosymmetric) {μ : ℝ} {u : Fin n → ℝ} (hu : J *ᵥ u = μ • u) :
    J *ᵥ (u ∘ Fin.rev) = μ • (u ∘ Fin.rev) := by
  ext i
  simp only [mulVec, dotProduct, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ j : Fin n, J i j * u j.rev = ∑ j : Fin n, J i.rev j.rev * u j.rev :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hcent.apply i j]
  rw [hsum]
  change ∑ j : Fin n, J i.rev (Fin.revPerm j) * u (Fin.revPerm j) = μ * u i.rev
  rw [Equiv.sum_comp Fin.revPerm (fun j ↦ J i.rev j * u j)]
  simpa [mulVec, dotProduct] using congrFun hu i.rev

private lemma sum_sq_orderedEigenvector_eq_one {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) (k : Fin n) :
    ∑ i : Fin n, (hJ.orderedEigenvector k i) ^ 2 = 1 := by
  have hinner : ⟪hJ.orderedEigenvector k, hJ.orderedEigenvector k⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hJ.orderedEigenvector_orthonormal.1 k, one_pow]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hinner
  simpa only [sq] using hinner

private lemma orderedEigenvector_ofLp_ne_zero {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) (k : Fin n) :
    (⇑(hJ.orderedEigenvector k) : Fin n → ℝ) ≠ 0 := fun h0 ↦ by
  have h1 := sum_sq_orderedEigenvector_eq_one hJ k
  simp [h0] at h1

private lemma neg_one_pow_eq_one_or_neg_one (m : ℕ) :
    (-1 : ℝ) ^ m = 1 ∨ (-1 : ℝ) ^ m = -1 := by
  rcases neg_one_pow_eq_or ℝ m with h | h <;> simp [h]

private lemma orderedEigenvector_endpoint_ratio_pos {N : ℕ}
    {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hJ : J.IsJacobiMatrix) (k : Fin (N + 1)) :
    0 < (∏ m : Fin N, J m.castSucc m.succ) /
      ∏ m ∈ Finset.univ.erase k, |hJ.orderedEigenvalues k - hJ.orderedEigenvalues m| :=
  div_pos (Finset.prod_pos fun m _ ↦ hJ.superdiag_pos m)
    (Finset.prod_pos fun _ hm ↦ abs_pos.mpr
      (sub_ne_zero.mpr (hJ.orderedEigenvalues_injective.ne (Finset.mem_erase.mp hm).1.symm)))

/-- **Eigenvector Reflection Parity**: for the `k`-th ordered eigenvector
`u := hJ.isJacobiMatrix.orderedEigenvector k` of an `(N + 1) × (N + 1)` persymmetric Jacobi
matrix `J`, reversing the entries multiplies `u` by `(-1) ^ (N - k)`:
`u (i.rev) = (-1) ^ (N - k) * u i`. -/
theorem IsPersymmetricJacobiMatrix.orderedEigenvector_rev {N : ℕ}
    {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hJ : J.IsPersymmetricJacobiMatrix)
    (k i : Fin (N + 1)) :
    hJ.isJacobiMatrix.orderedEigenvector k i.rev =
      (-1 : ℝ) ^ (N - k.val) * hJ.isJacobiMatrix.orderedEigenvector k i := by
  set hJac := hJ.isJacobiMatrix
  set u := hJac.orderedEigenvector k
  set v : Fin (N + 1) → ℝ := ⇑u ∘ Fin.rev
  have hv_eig : J *ᵥ v = hJac.orderedEigenvalues k • v :=
    mulVec_rev_of_isCentrosymmetric hJ.isCentrosymmetric (hJac.orderedEigenvector_mulVec k)
  have hu_ne : (⇑u : Fin (N + 1) → ℝ) ≠ 0 := orderedEigenvector_ofLp_ne_zero hJac k
  obtain ⟨c, hc⟩ := hJac.eq_smul_of_mulVec_eq hv_eig (hJac.orderedEigenvector_mulVec k) hu_ne
  have hsum_v : ∑ j : Fin (N + 1), (v j) ^ 2 = 1 := by
    change ∑ j : Fin (N + 1), (u (Fin.revPerm j)) ^ 2 = 1
    rw [Equiv.sum_comp Fin.revPerm (fun j ↦ (u j) ^ 2)]
    exact sum_sq_orderedEigenvector_eq_one hJac k
  have hc_sq : c ^ 2 = 1 := by
    have hsum_cu : ∑ j : Fin (N + 1), (v j) ^ 2 = c ^ 2 * ∑ j : Fin (N + 1), (u j) ^ 2 := by
      rw [hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Pi.smul_apply, smul_eq_mul]; ring
    rw [hsum_v, sum_sq_orderedEigenvector_eq_one hJac k, mul_one] at hsum_cu
    exact hsum_cu.symm
  have hc_pm : c = 1 ∨ c = -1 := sq_eq_one_iff.mp hc_sq
  have hrev0 : (0 : Fin (N + 1)).rev = Fin.last N := Fin.ext (by simp)
  have hv0 : u (Fin.last N) = c * u 0 := by
    have h0 := congrFun hc 0
    simpa [v, hrev0] using h0
  have hu0_pos : 0 < (u 0) ^ 2 :=
    sq_pos_of_ne_zero (hJac.mulVec_eq_smul_single_zero_ne_zero
      (hJac.orderedEigenvector_mulVec k) hu_ne)
  have hR_pos := orderedEigenvector_endpoint_ratio_pos hJac k
  have heq : c * (u 0) ^ 2 = (-1 : ℝ) ^ (N - k.val) *
      ((∏ m : Fin N, J m.castSucc m.succ) /
        ∏ m ∈ Finset.univ.erase k, |hJac.orderedEigenvalues k - hJac.orderedEigenvalues m|) := by
    rw [show c * (u 0) ^ 2 = u 0 * u (Fin.last N) by rw [hv0]; ring]
    exact hJac.eigenvector_endpoint_sign k
  have hcs : c = (-1 : ℝ) ^ (N - k.val) := by
    rcases hc_pm with rfl | rfl <;>
      rcases neg_one_pow_eq_one_or_neg_one (N - k.val) with hs | hs
    · exact hs.symm
    · rw [hs] at heq; linarith
    · rw [hs] at heq; linarith
    · exact hs.symm
  have hi := congrFun hc i
  simpa [v, hcs] using hi

end PersymmetricDefinition

/-! ### 2. Christoffel Weights, Discrete Inner Product, and de Boor--Golub Reconstruction -/

section WeightsAndInnerProduct

/-- Spectral Christoffel weight `(∏ i ≠ j, |lam j - lam i|)⁻¹` attached to eigenvalues `lam`. -/
noncomputable def jacobiWeight {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) : ℝ :=
  (∏ i ∈ Finset.univ.erase j, |lam j - lam i|)⁻¹

/-- Definitional expansion of `Matrix.jacobiWeight`. -/
theorem jacobiWeight_def {n : ℕ} (lam : Fin n → ℝ) (j : Fin n) :
    jacobiWeight lam j = (∏ i ∈ Finset.univ.erase j, |lam j - lam i|)⁻¹ := rfl

/-- When `lam` is injective, every weight `jacobiWeight lam j` is strictly positive. -/
theorem jacobiWeight_pos {n : ℕ} {lam : Fin n → ℝ} (hlam : Function.Injective lam) (j : Fin n) :
    0 < jacobiWeight lam j :=
  inv_pos.mpr (Finset.prod_pos fun _ hi ↦
    abs_pos.mpr (sub_ne_zero.mpr (hlam.ne (Finset.mem_erase.mp hi).1.symm)))

/-- Discrete weighted inner product `∑ j, f(lam j) * g(lam j) * w j` on `ℝ[X]`. -/
noncomputable def jacobiPolyInner {n : ℕ} (lam w : Fin n → ℝ) (f g : ℝ[X]) : ℝ :=
  ∑ j : Fin n, f.eval (lam j) * g.eval (lam j) * w j

/-- Discrete weighted squared norm `jacobiPolyInner lam w f f` on `ℝ[X]`. -/
noncomputable def jacobiPolyNormSq {n : ℕ} (lam w : Fin n → ℝ) (f : ℝ[X]) : ℝ :=
  jacobiPolyInner lam w f f

/-- Definitional expansion of `Matrix.jacobiPolyInner`. -/
theorem jacobiPolyInner_def {n : ℕ} (lam w : Fin n → ℝ) (f g : ℝ[X]) :
    jacobiPolyInner lam w f g = ∑ j : Fin n, f.eval (lam j) * g.eval (lam j) * w j := rfl

/-- Definitional expansion of `Matrix.jacobiPolyNormSq`. -/
theorem jacobiPolyNormSq_def {n : ℕ} (lam w : Fin n → ℝ) (f : ℝ[X]) :
    jacobiPolyNormSq lam w f = jacobiPolyInner lam w f f := rfl

/-- Positivity of `jacobiPolyNormSq`: if `lam` is injective, `w` is strictly positive, `f ≠ 0`,
and `f.natDegree < n`, then `0 < jacobiPolyNormSq lam w f`. -/
theorem jacobiPolyNormSq_pos {n : ℕ} {lam w : Fin n → ℝ} (hlam : Function.Injective lam)
    (hw : ∀ j : Fin n, 0 < w j) {f : ℝ[X]} (hf0 : f ≠ 0) (hfdeg : f.natDegree < n) :
    0 < jacobiPolyNormSq lam w f := by
  have hnonneg : ∀ j : Fin n, 0 ≤ f.eval (lam j) * f.eval (lam j) * w j := fun j ↦
    mul_nonneg (mul_self_nonneg _) (hw j).le
  have hsum_nonneg : 0 ≤ jacobiPolyNormSq lam w f := by
    rw [jacobiPolyNormSq_def, jacobiPolyInner_def]
    exact Finset.sum_nonneg fun j _ ↦ hnonneg j
  refine lt_of_le_of_ne hsum_nonneg fun hzero ↦ ?_
  rw [jacobiPolyNormSq_def, jacobiPolyInner_def] at hzero
  have hterm : ∀ j ∈ Finset.univ, f.eval (lam j) * f.eval (lam j) * w j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg j).mp hzero.symm
  have hsub : Finset.univ.image lam ⊆ f.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    have hj := hterm j (Finset.mem_univ j)
    have hfval : f.eval (lam j) = 0 := by
      rcases mul_eq_zero.mp hj with hsq | hw0
      · exact mul_self_eq_zero.mp hsq
      · exact absurd hw0 (hw j).ne'
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf0).mpr hfval)
  have hcard : n ≤ f.natDegree := by
    calc
      n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
      _ = (Finset.univ.image lam).card := (Finset.card_image_of_injective _ hlam).symm
      _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ f.roots.card := Multiset.toFinset_card_le f.roots
      _ ≤ f.natDegree := Polynomial.card_roots' f
  omega

private lemma jacobiPolyInner_add_left {n : ℕ} (lam w : Fin n → ℝ) (f₁ f₂ g : ℝ[X]) :
    jacobiPolyInner lam w (f₁ + f₂) g =
      jacobiPolyInner lam w f₁ g + jacobiPolyInner lam w f₂ g := by
  simp only [jacobiPolyInner_def, eval_add, add_mul, Finset.sum_add_distrib]

private lemma jacobiPolyInner_smul_left {n : ℕ} (lam w : Fin n → ℝ) (c : ℝ) (f g : ℝ[X]) :
    jacobiPolyInner lam w (C c * f) g = c * jacobiPolyInner lam w f g := by
  simp only [jacobiPolyInner_def, eval_mul, eval_C, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma jacobiPolyInner_smul_weights {n : ℕ} (lam : Fin n → ℝ) (c : ℝ) (w : Fin n → ℝ)
    (f g : ℝ[X]) :
    jacobiPolyInner lam (c • w) f g = c * jacobiPolyInner lam w f g := by
  simp only [jacobiPolyInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma jacobiPolyNormSq_smul_weights {n : ℕ} (lam : Fin n → ℝ) (c : ℝ) (w : Fin n → ℝ)
    (f : ℝ[X]) :
    jacobiPolyNormSq lam (c • w) f = c * jacobiPolyNormSq lam w f :=
  jacobiPolyInner_smul_weights lam c w f f

private lemma sum_orderedEigenvector_mul {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) (p q : Fin n) :
    ∑ k : Fin n, hJ.orderedEigenvector k p * hJ.orderedEigenvector k q =
      if p = q then 1 else 0 := by
  let σ : Fin n ≃ Fin n :=
    (Fin.revPerm.trans (finCongr (Fintype.card_fin n).symm)).trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
  have hcomp : ∀ k : Fin n,
      hJ.orderedEigenvector k p * hJ.orderedEigenvector k q =
        hJ.isHermitian.eigenvectorBasis (σ k) p * hJ.isHermitian.eigenvectorBasis (σ k) q :=
    fun k ↦ by rw [hJ.orderedEigenvector_def k]; rfl
  rw [Finset.sum_congr rfl fun k _ ↦ hcomp k,
    Equiv.sum_comp σ fun j ↦
      hJ.isHermitian.eigenvectorBasis j p * hJ.isHermitian.eigenvectorBasis j q]
  have hUU := congrFun (congrFun (Unitary.coe_mul_star_self hJ.isHermitian.eigenvectorUnitary) p) q
  rw [Unitary.coe_star] at hUU
  simpa only [Matrix.mul_apply, Matrix.star_apply, conjTranspose_apply, star_trivial,
    IsHermitian.eigenvectorUnitary_apply, Matrix.one_apply] using hUU

private lemma dotProduct_orderedEigenvector {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsJacobiMatrix) (k m : Fin n) :
    dotProduct ⇑(hJ.orderedEigenvector k) ⇑(hJ.orderedEigenvector m) = if k = m then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp hJ.orderedEigenvector_orthonormal) k m
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h

/-- Squared first-component formula for normalized eigenvectors of a persymmetric Jacobi matrix:
`(u_k 0)^2 = (∏ i, J i (i+1)) * jacobiWeight lam k`. -/
theorem IsPersymmetricJacobiMatrix.orderedEigenvector_sq_zero {N : ℕ}
    {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hJ : J.IsPersymmetricJacobiMatrix)
    (k : Fin (N + 1)) :
    (hJ.isJacobiMatrix.orderedEigenvector k 0) ^ 2 =
      (∏ i : Fin N, J i.castSucc i.succ) *
        jacobiWeight hJ.isJacobiMatrix.orderedEigenvalues k := by
  set hJac := hJ.isJacobiMatrix
  have hrev0 : (0 : Fin (N + 1)).rev = Fin.last N := Fin.ext (by simp)
  have hrev := hJ.orderedEigenvector_rev k 0
  rw [hrev0] at hrev
  have hsign := hJac.eigenvector_endpoint_sign k
  have hmul : (-1 : ℝ) ^ (N - k.val) * (hJac.orderedEigenvector k 0) ^ 2 =
      (-1 : ℝ) ^ (N - k.val) *
        ((∏ i : Fin N, J i.castSucc i.succ) * jacobiWeight hJac.orderedEigenvalues k) := by
    calc
      (-1 : ℝ) ^ (N - k.val) * (hJac.orderedEigenvector k 0) ^ 2
          = hJac.orderedEigenvector k 0 * hJac.orderedEigenvector k (Fin.last N) := by
            rw [hrev]; ring
      _ = (-1 : ℝ) ^ (N - k.val) *
            ((∏ i : Fin N, J i.castSucc i.succ) * jacobiWeight hJac.orderedEigenvalues k) := by
            simpa only [jacobiWeight_def, div_eq_mul_inv] using hsign
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hmul

/-- Normalization of the superdiagonal product of a persymmetric Jacobi matrix in terms of its
Christoffel weights: `∏ i, J i (i+1) = (∑ j, jacobiWeight lam j)⁻¹`. -/
theorem IsPersymmetricJacobiMatrix.prod_superdiag_eq_inv_sum_jacobiWeight {N : ℕ}
    {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hJ : J.IsPersymmetricJacobiMatrix) :
    ∏ i : Fin N, J i.castSucc i.succ =
      (∑ j : Fin (N + 1), jacobiWeight hJ.isJacobiMatrix.orderedEigenvalues j)⁻¹ := by
  set hJac := hJ.isJacobiMatrix
  have hsum_sq : ∑ k : Fin (N + 1), (hJac.orderedEigenvector k 0) ^ 2 = 1 := by
    simpa [sq] using sum_orderedEigenvector_mul hJac 0 0
  have hsum :
      (∏ i : Fin N, J i.castSucc i.succ) *
        ∑ k : Fin (N + 1), jacobiWeight hJac.orderedEigenvalues k = 1 := by
    rw [Finset.mul_sum]
    calc
      ∑ k : Fin (N + 1), (∏ i : Fin N, J i.castSucc i.succ) *
          jacobiWeight hJac.orderedEigenvalues k
          = ∑ k : Fin (N + 1), (hJac.orderedEigenvector k 0) ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ (hJ.orderedEigenvector_sq_zero k).symm
      _ = 1 := hsum_sq
  exact eq_inv_of_mul_eq_one_left hsum

/-- Normalized first-component eigenvector weight formula for persymmetric Jacobi matrices:
`(u_k 0)^2 = jacobiWeight lam k / ∑ j, jacobiWeight lam j`. -/
theorem IsPersymmetricJacobiMatrix.orderedEigenvector_sq_zero_eq_div {N : ℕ}
    {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hJ : J.IsPersymmetricJacobiMatrix)
    (k : Fin (N + 1)) :
    (hJ.isJacobiMatrix.orderedEigenvector k 0) ^ 2 =
      jacobiWeight hJ.isJacobiMatrix.orderedEigenvalues k /
        ∑ j : Fin (N + 1), jacobiWeight hJ.isJacobiMatrix.orderedEigenvalues j := by
  rw [hJ.orderedEigenvector_sq_zero k, hJ.prod_superdiag_eq_inv_sum_jacobiWeight,
    inv_mul_eq_div]

private lemma aeval_mulVec_of_mulVec {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K} {μ : K} {v : ι → K} (hv : A *ᵥ v = μ • v) (p : K[X]) :
    Polynomial.aeval A p *ᵥ v = p.eval μ • v := by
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

private lemma single_zero_eq_sum_orderedEigenvector {N : ℕ}
    {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hJ : J.IsJacobiMatrix) :
    Pi.single (0 : Fin (N + 1)) (1 : ℝ) =
      ∑ k : Fin (N + 1), (hJ.orderedEigenvector k 0) • ⇑(hJ.orderedEigenvector k) := by
  ext q
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [sum_orderedEigenvector_mul hJ 0 q]
  by_cases hq : q = 0 <;> simp [hq, eq_comm]

/-- For any `(N + 1) × (N + 1)` Jacobi matrix `J`, the Euclidean inner product of
`aeval J f *ᵥ e₀` and `aeval J g *ᵥ e₀` equals `jacobiPolyInner` at the ordered eigenvalues
with weights `(u_k 0)^2`. -/
theorem IsJacobiMatrix.dotProduct_aeval_single_zero {N : ℕ}
    {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hJ : J.IsJacobiMatrix) (f g : ℝ[X]) :
    dotProduct (Polynomial.aeval J f *ᵥ Pi.single 0 1)
        (Polynomial.aeval J g *ᵥ Pi.single 0 1) =
      jacobiPolyInner hJ.orderedEigenvalues (fun k ↦ (hJ.orderedEigenvector k 0) ^ 2) f g := by
  have hexp : ∀ p : ℝ[X], Polynomial.aeval J p *ᵥ Pi.single 0 1 =
      ∑ k : Fin (N + 1),
        (p.eval (hJ.orderedEigenvalues k) * hJ.orderedEigenvector k 0) •
          ⇑(hJ.orderedEigenvector k) := fun p ↦ by
    conv_lhs => rw [single_zero_eq_sum_orderedEigenvector hJ]
    rw [mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mulVec_smul, aeval_mulVec_of_mulVec (hJ.orderedEigenvector_mulVec k) p, smul_smul,
      mul_comm]
  rw [hexp f, hexp g, sum_dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dotProduct_sum, Finset.sum_eq_single k]
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_orderedEigenvector hJ k k, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      mul_one]
    dsimp only; ring
  · intro m _ hmk
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_orderedEigenvector hJ k m,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hmk.symm), mul_zero, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Orthogonality of the recurrence polynomials `jacobiRecPoly a b r` (`r ≤ N`) under any scalar
multiple `c • (fun k ↦ (u_k 0)^2)` of the spectral weights of `symTridiag (N + 1) a b`. -/
theorem jacobiRecPoly_jacobiPolyInner_eq_zero {N : ℕ} (a : Fin (N + 1) → ℝ) (b : Fin N → ℝ)
    (hJ : (symTridiag (N + 1) a b).IsJacobiMatrix) (c : ℝ) {r s : ℕ}
    (hr : r ≤ N) (hs : s ≤ N) (hrs : r ≠ s) :
    jacobiPolyInner hJ.orderedEigenvalues
      (c • fun k ↦ (hJ.orderedEigenvector k 0) ^ 2)
      (jacobiRecPoly a b r) (jacobiRecPoly a b s) = 0 := by
  rw [jacobiPolyInner_smul_weights, ← hJ.dotProduct_aeval_single_zero,
    aeval_jacobiRecPoly_mulVec_single_zero a b (by omega : r < N + 1),
    aeval_jacobiRecPoly_mulVec_single_zero a b (by omega : s < N + 1),
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, single_dotProduct, one_mul,
    Pi.single_eq_of_ne (fun h ↦ hrs (congrArg Fin.val h)), mul_zero, mul_zero, mul_zero]

/-- Squared norm of `jacobiRecPoly a b r` (`r ≤ N`) under `(fun k ↦ (u_k 0)^2)`: equals the
squared product of the first `r` off-diagonal weights `∏_{m < r} b_m`. -/
theorem jacobiRecPoly_jacobiPolyNormSq_eq {N : ℕ} (a : Fin (N + 1) → ℝ) (b : Fin N → ℝ)
    (hJ : (symTridiag (N + 1) a b).IsJacobiMatrix) {r : ℕ} (hr : r ≤ N) :
    jacobiPolyNormSq hJ.orderedEigenvalues
      (fun k ↦ (hJ.orderedEigenvector k 0) ^ 2) (jacobiRecPoly a b r) =
      (∏ m : Fin r, b ⟨m.val, by omega⟩) ^ 2 := by
  rw [jacobiPolyNormSq_def, ← hJ.dotProduct_aeval_single_zero,
    aeval_jacobiRecPoly_mulVec_single_zero a b (by omega : r < N + 1),
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, single_dotProduct, one_mul,
    Pi.single_eq_same, mul_one, sq]

private lemma jacobiRecPoly_last_jacobiPolyInner_eq_zero {N : ℕ} (a : Fin (N + 1) → ℝ)
    (b : Fin N → ℝ) (hJ : (symTridiag (N + 1) a b).IsJacobiMatrix) (c : ℝ) (g : ℝ[X]) :
    jacobiPolyInner hJ.orderedEigenvalues
      (c • fun k ↦ (hJ.orderedEigenvector k 0) ^ 2) (jacobiRecPoly a b (N + 1)) g = 0 := by
  rw [jacobiPolyInner_smul_weights, ← hJ.dotProduct_aeval_single_zero,
    aeval_jacobiRecPoly_last_mulVec_single_zero a b, zero_dotProduct, mul_zero]

end WeightsAndInnerProduct

/-! ### 3. Stieltjes / de Boor--Golub Reconstruction and Hochstadt Uniqueness -/

section DeBoorGolub

/-- Stieltjes / de Boor--Golub three-term orthogonal polynomial recurrence pair `(p_k, p_{k+1})`
generated from nodes `lam` and weights `w`. -/
noncomputable def deBoorGolubRec {n : ℕ} (lam w : Fin n → ℝ) : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, X - C (jacobiPolyInner lam w (X * 1) 1 / jacobiPolyNormSq lam w 1))
  | k + 1 =>
    let p := deBoorGolubRec lam w k
    let a1 := jacobiPolyInner lam w (X * p.2) p.2 / jacobiPolyNormSq lam w p.2
    let b2 := jacobiPolyNormSq lam w p.2 / jacobiPolyNormSq lam w p.1
    (p.2, (X - C a1) * p.2 - C b2 * p.1)

/-- Definitional recursion of `Matrix.deBoorGolubRec`. -/
theorem deBoorGolubRec_def {n : ℕ} (lam w : Fin n → ℝ) (k : ℕ) :
    deBoorGolubRec lam w k = match k with
      | 0 => (1, X - C (jacobiPolyInner lam w (X * 1) 1 / jacobiPolyNormSq lam w 1))
      | m + 1 =>
        let p := deBoorGolubRec lam w m
        let a1 := jacobiPolyInner lam w (X * p.2) p.2 / jacobiPolyNormSq lam w p.2
        let b2 := jacobiPolyNormSq lam w p.2 / jacobiPolyNormSq lam w p.1
        (p.2, (X - C a1) * p.2 - C b2 * p.1) :=
  match k with | 0 => rfl | _ + 1 => rfl

/-- Base case (`k = 0`) of `Matrix.deBoorGolubRec`. -/
@[simp, grind =]
theorem deBoorGolubRec_zero {n : ℕ} (lam w : Fin n → ℝ) :
    deBoorGolubRec lam w 0 =
      (1, X - C (jacobiPolyInner lam w (X * 1) 1 / jacobiPolyNormSq lam w 1)) := rfl

/-- Step case (`k + 1`) of `Matrix.deBoorGolubRec`. -/
@[simp, grind =]
theorem deBoorGolubRec_succ {n : ℕ} (lam w : Fin n → ℝ) (k : ℕ) :
    deBoorGolubRec lam w (k + 1) =
      let p := deBoorGolubRec lam w k
      let a1 := jacobiPolyInner lam w (X * p.2) p.2 / jacobiPolyNormSq lam w p.2
      let b2 := jacobiPolyNormSq lam w p.2 / jacobiPolyNormSq lam w p.1
      (p.2, (X - C a1) * p.2 - C b2 * p.1) := rfl

/-- The `k`-th monic orthogonal polynomial produced by `deBoorGolubRec`. -/
noncomputable def deBoorGolubPoly {n : ℕ} (lam w : Fin n → ℝ) (k : ℕ) : ℝ[X] :=
  (deBoorGolubRec lam w k).1

/-- Definitional expansion of `Matrix.deBoorGolubPoly`. -/
theorem deBoorGolubPoly_def {n : ℕ} (lam w : Fin n → ℝ) (k : ℕ) :
    deBoorGolubPoly lam w k = (deBoorGolubRec lam w k).1 := rfl

/-- Base case (`k = 0`) of `Matrix.deBoorGolubPoly`. -/
@[simp, grind =]
theorem deBoorGolubPoly_zero {n : ℕ} (lam w : Fin n → ℝ) : deBoorGolubPoly lam w 0 = 1 := rfl

/-- Step case (`k + 1`) of `Matrix.deBoorGolubPoly`. -/
@[simp, grind =]
theorem deBoorGolubPoly_succ {n : ℕ} (lam w : Fin n → ℝ) (k : ℕ) :
    deBoorGolubPoly lam w (k + 1) = (deBoorGolubRec lam w k).2 := rfl

/-- The `k`-th diagonal entry reconstructed by the Stieltjes / de Boor--Golub algorithm. -/
noncomputable def deBoorGolubDiag {n : ℕ} (lam w : Fin n → ℝ) (k : ℕ) : ℝ :=
  jacobiPolyInner lam w (X * deBoorGolubPoly lam w k) (deBoorGolubPoly lam w k) /
    jacobiPolyNormSq lam w (deBoorGolubPoly lam w k)

/-- Definitional expansion of `Matrix.deBoorGolubDiag`. -/
theorem deBoorGolubDiag_def {n : ℕ} (lam w : Fin n → ℝ) (k : ℕ) :
    deBoorGolubDiag lam w k =
      jacobiPolyInner lam w (X * deBoorGolubPoly lam w k) (deBoorGolubPoly lam w k) /
        jacobiPolyNormSq lam w (deBoorGolubPoly lam w k) := rfl

/-- The `k`-th off-diagonal entry reconstructed by the Stieltjes / de Boor--Golub algorithm. -/
noncomputable def deBoorGolubOffDiag {n : ℕ} (lam w : Fin n → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (jacobiPolyNormSq lam w (deBoorGolubPoly lam w (k + 1))) /
    Real.sqrt (jacobiPolyNormSq lam w (deBoorGolubPoly lam w k))

/-- Definitional expansion of `Matrix.deBoorGolubOffDiag`. -/
theorem deBoorGolubOffDiag_def {n : ℕ} (lam w : Fin n → ℝ) (k : ℕ) :
    deBoorGolubOffDiag lam w k =
      Real.sqrt (jacobiPolyNormSq lam w (deBoorGolubPoly lam w (k + 1))) /
        Real.sqrt (jacobiPolyNormSq lam w (deBoorGolubPoly lam w k)) := rfl

/-- The `n × n` symmetric tridiagonal matrix reconstructed from `(lam, w)` by the Stieltjes /
de Boor--Golub procedure. -/
noncomputable def deBoorGolubMatrix {n : ℕ} (lam w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  symTridiag n (fun i ↦ deBoorGolubDiag lam w i.val) (fun i ↦ deBoorGolubOffDiag lam w i.val)

/-- Definitional expansion of `Matrix.deBoorGolubMatrix`. -/
theorem deBoorGolubMatrix_def {n : ℕ} (lam w : Fin n → ℝ) :
    deBoorGolubMatrix lam w =
      symTridiag n (fun i ↦ deBoorGolubDiag lam w i.val)
        (fun i ↦ deBoorGolubOffDiag lam w i.val) := rfl

private lemma jacobiPolyInner_X_mul_jacobiRecPoly {N : ℕ} (a : Fin (N + 1) → ℝ) (b : Fin N → ℝ)
    (hJ : (symTridiag (N + 1) a b).IsJacobiMatrix) (c : ℝ) {k : ℕ} (hk : k ≤ N) :
    jacobiPolyInner hJ.orderedEigenvalues (c • fun m ↦ (hJ.orderedEigenvector m 0) ^ 2)
        (X * jacobiRecPoly a b k) (jacobiRecPoly a b k) =
      a ⟨k, by omega⟩ *
        jacobiPolyNormSq hJ.orderedEigenvalues (c • fun m ↦ (hJ.orderedEigenvector m 0) ^ 2)
          (jacobiRecPoly a b k) := by
  set lam := hJ.orderedEigenvalues
  set w := c • fun m ↦ (hJ.orderedEigenvector m 0) ^ 2
  have horth_next : jacobiPolyInner lam w (jacobiRecPoly a b (k + 1)) (jacobiRecPoly a b k) =
      0 := by
    by_cases hlt : k + 1 ≤ N
    · exact jacobiRecPoly_jacobiPolyInner_eq_zero a b hJ c hlt hk (by omega)
    · rw [show k + 1 = N + 1 by omega]
      exact jacobiRecPoly_last_jacobiPolyInner_eq_zero a b hJ c (jacobiRecPoly a b k)
  cases k with
  | zero =>
    have hX : X * jacobiRecPoly a b 0 =
        jacobiRecPoly a b 1 + C (a ⟨0, by omega⟩) * jacobiRecPoly a b 0 := by
      rw [jacobiRecPoly_one, jacobiRecPoly_zero]; simp
    rw [hX, jacobiPolyInner_add_left, horth_next, zero_add, jacobiPolyInner_smul_left,
      jacobiPolyNormSq_def]
  | succ m =>
    have hX : X * jacobiRecPoly a b (m + 1) =
        jacobiRecPoly a b (m + 2) + C (a ⟨m + 1, by omega⟩) * jacobiRecPoly a b (m + 1) +
          C ((b ⟨m, by omega⟩) ^ 2) * jacobiRecPoly a b m := by
      have hrec := jacobiRecPoly_add_two a b m
      have hm1 : m + 1 < N + 1 := by omega
      have hm2 : m < N := by omega
      simp only [hm1, hm2, Nat.add_sub_cancel, ↓reduceDIte] at hrec
      linear_combination -hrec
    have horth_prev :
        jacobiPolyInner lam w (jacobiRecPoly a b m) (jacobiRecPoly a b (m + 1)) = 0 :=
      jacobiRecPoly_jacobiPolyInner_eq_zero a b hJ c (by omega) hk (by omega)
    rw [hX, jacobiPolyInner_add_left, jacobiPolyInner_add_left, horth_next, zero_add,
      jacobiPolyInner_smul_left, jacobiPolyInner_smul_left, horth_prev, mul_zero, add_zero,
      jacobiPolyNormSq_def]

private lemma jacobiPolyNormSq_recPoly_pos {N : ℕ} (a : Fin (N + 1) → ℝ) (b : Fin N → ℝ)
    (hJ : (symTridiag (N + 1) a b).IsJacobiMatrix) {c : ℝ} (hc : 0 < c)
    {k : ℕ} (hk : k ≤ N) :
    0 < jacobiPolyNormSq hJ.orderedEigenvalues
      (c • fun m ↦ (hJ.orderedEigenvector m 0) ^ 2) (jacobiRecPoly a b k) := by
  rw [jacobiPolyNormSq_smul_weights, jacobiRecPoly_jacobiPolyNormSq_eq a b hJ hk]
  have hb := (isJacobiMatrix_symTridiag_iff (N + 1) a b).mp hJ
  exact mul_pos hc (sq_pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦
    (hb ⟨m.val, by omega⟩).ne'))

private lemma jacobiPolyNormSq_recPoly_succ_eq_mul {N : ℕ} (a : Fin (N + 1) → ℝ) (b : Fin N → ℝ)
    (hJ : (symTridiag (N + 1) a b).IsJacobiMatrix) (c : ℝ) {m : ℕ} (hm : m < N) :
    jacobiPolyNormSq hJ.orderedEigenvalues (c • fun r ↦ (hJ.orderedEigenvector r 0) ^ 2)
        (jacobiRecPoly a b (m + 1)) =
      (b ⟨m, hm⟩) ^ 2 *
        jacobiPolyNormSq hJ.orderedEigenvalues (c • fun r ↦ (hJ.orderedEigenvector r 0) ^ 2)
          (jacobiRecPoly a b m) := by
  rw [jacobiPolyNormSq_smul_weights, jacobiPolyNormSq_smul_weights,
    jacobiRecPoly_jacobiPolyNormSq_eq a b hJ hm,
    jacobiRecPoly_jacobiPolyNormSq_eq a b hJ hm.le]
  have hprod : (∏ r : Fin (m + 1), b ⟨r.val, by omega⟩) =
      (∏ r : Fin m, b ⟨r.val, by omega⟩) * b ⟨m, hm⟩ := by
    simp [Fin.prod_univ_castSucc]
  rw [hprod, mul_pow]; ring

private lemma deBoorGolubRec_eq_jacobiRecPoly {N : ℕ} (a : Fin (N + 1) → ℝ) (b : Fin N → ℝ)
    (hJ : (symTridiag (N + 1) a b).IsJacobiMatrix) {c : ℝ} (hc : 0 < c) :
    ∀ k : ℕ, k ≤ N →
      deBoorGolubRec hJ.orderedEigenvalues (c • fun m ↦ (hJ.orderedEigenvector m 0) ^ 2) k =
        (jacobiRecPoly a b k, jacobiRecPoly a b (k + 1)) := by
  set lam := hJ.orderedEigenvalues
  set w := c • fun m ↦ (hJ.orderedEigenvector m 0) ^ 2
  intro k hk
  induction k with
  | zero =>
    rw [deBoorGolubRec_zero, jacobiRecPoly_zero, jacobiRecPoly_one]
    have ha0 : jacobiPolyInner lam w (X * 1) 1 / jacobiPolyNormSq lam w 1 = a 0 := by
      have hX := jacobiPolyInner_X_mul_jacobiRecPoly a b hJ c (Nat.zero_le N)
      have hpos := jacobiPolyNormSq_recPoly_pos a b hJ hc (Nat.zero_le N)
      rw [jacobiRecPoly_zero] at hX hpos
      rw [hX, mul_div_cancel_right₀ _ hpos.ne']; rfl
    rw [ha0]; simp
  | succ m ih =>
    have hm : m < N := hk
    rw [deBoorGolubRec_succ, ih hm.le]
    dsimp only
    have ha1 : jacobiPolyInner lam w (X * jacobiRecPoly a b (m + 1)) (jacobiRecPoly a b (m + 1)) /
        jacobiPolyNormSq lam w (jacobiRecPoly a b (m + 1)) = a ⟨m + 1, by omega⟩ := by
      have hX := jacobiPolyInner_X_mul_jacobiRecPoly a b hJ c hk
      have hpos := jacobiPolyNormSq_recPoly_pos a b hJ hc hk
      rw [hX, mul_div_cancel_right₀ _ hpos.ne']
    have hb2 : jacobiPolyNormSq lam w (jacobiRecPoly a b (m + 1)) /
        jacobiPolyNormSq lam w (jacobiRecPoly a b m) = (b ⟨m, hm⟩) ^ 2 := by
      rw [jacobiPolyNormSq_recPoly_succ_eq_mul a b hJ c hm,
        mul_div_cancel_right₀ _ (jacobiPolyNormSq_recPoly_pos a b hJ hc hm.le).ne']
    rw [ha1, hb2, jacobiRecPoly_add_two]
    have hm1 : m + 1 < N + 1 := by omega
    have hm2 : m < N := by omega
    simp only [hm1, hm2, Nat.add_sub_cancel, ↓reduceDIte]

/-- **General Stieltjes / de Boor--Golub Reconstruction**: any `(N + 1) × (N + 1)` Jacobi matrix
`J` is reconstructed from its ordered eigenvalues `λ` and any positive multiple `w = c • (u_k 0)^2`
(`c > 0`) of its squared first-component eigenvector weights. -/
theorem IsJacobiMatrix.eq_deBoorGolubMatrix_of_weights {N : ℕ}
    {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hJ : J.IsJacobiMatrix) {w : Fin (N + 1) → ℝ}
    (hw : ∃ c : ℝ, 0 < c ∧ ∀ k : Fin (N + 1), w k = c * (hJ.orderedEigenvector k 0) ^ 2) :
    J = deBoorGolubMatrix hJ.orderedEigenvalues w := by
  obtain ⟨a, b, -, rfl⟩ := isJacobiMatrix_iff_exists_symTridiag.mp hJ
  obtain ⟨c, hc, hwc⟩ := hw
  have hw_eq : w = c • fun k ↦ (hJ.orderedEigenvector k 0) ^ 2 := _root_.funext hwc
  subst hw_eq
  set lam := hJ.orderedEigenvalues
  set w0 := c • fun k ↦ (hJ.orderedEigenvector k 0) ^ 2
  have hpoly : ∀ k : ℕ, k ≤ N → deBoorGolubPoly lam w0 k = jacobiRecPoly a b k := fun k hk ↦ by
    rw [deBoorGolubPoly_def, deBoorGolubRec_eq_jacobiRecPoly a b hJ hc k hk]
  have hdiag : (fun i : Fin (N + 1) ↦ deBoorGolubDiag lam w0 i.val) = a := by
    ext i
    rw [deBoorGolubDiag_def, hpoly i.val (Nat.le_of_lt_succ i.isLt),
      jacobiPolyInner_X_mul_jacobiRecPoly a b hJ c (Nat.le_of_lt_succ i.isLt),
      mul_div_cancel_right₀ _
        (jacobiPolyNormSq_recPoly_pos a b hJ hc (Nat.le_of_lt_succ i.isLt)).ne']
  have hoff : (fun i : Fin N ↦ deBoorGolubOffDiag lam w0 i.val) = b := by
    ext i
    have hpos_i := jacobiPolyNormSq_recPoly_pos a b hJ hc i.isLt.le
    rw [deBoorGolubOffDiag_def, hpoly i.val i.isLt.le, hpoly (i.val + 1) i.isLt,
      jacobiPolyNormSq_recPoly_succ_eq_mul a b hJ c i.isLt, Real.sqrt_mul (sq_nonneg (b i)),
      Real.sqrt_sq ((isJacobiMatrix_symTridiag_iff (N + 1) a b).mp hJ i).le,
      mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hpos_i).ne']
  rw [deBoorGolubMatrix_def, hdiag]
  change symTridiag (N + 1) a b =
    symTridiag (N + 1) a (fun i : Fin N ↦ deBoorGolubOffDiag lam w0 i.val)
  rw [hoff]

/-- **Persymmetric de Boor--Golub Reconstruction**: every persymmetric Jacobi matrix `J` is
reconstructed from its ordered eigenvalues alone using the Christoffel weights
`jacobiWeight hJ.isJacobiMatrix.orderedEigenvalues`. -/
theorem IsPersymmetricJacobiMatrix.eq_deBoorGolubMatrix {n : ℕ}
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsPersymmetricJacobiMatrix) :
    J = deBoorGolubMatrix hJ.isJacobiMatrix.orderedEigenvalues
      (jacobiWeight hJ.isJacobiMatrix.orderedEigenvalues) := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ N =>
    refine hJ.isJacobiMatrix.eq_deBoorGolubMatrix_of_weights ?_
    refine ⟨(∏ i : Fin N, J i.castSucc i.succ)⁻¹, inv_pos.mpr
      (Finset.prod_pos fun i _ ↦ hJ.isJacobiMatrix.superdiag_pos i), fun k ↦ ?_⟩
    rw [hJ.orderedEigenvector_sq_zero k]
    exact (inv_mul_cancel_left₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (hJ.isJacobiMatrix.superdiag_pos i).ne') _).symm

/-- **Hochstadt Uniqueness Theorem**: two persymmetric Jacobi matrices of the same size with the
same ordered eigenvalues are identical. -/
theorem hochstadt_uniqueness {n : ℕ} {J J' : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsPersymmetricJacobiMatrix) (hJ' : J'.IsPersymmetricJacobiMatrix)
    (heig : hJ.isJacobiMatrix.orderedEigenvalues = hJ'.isJacobiMatrix.orderedEigenvalues) :
    J = J' := by
  rw [hJ.eq_deBoorGolubMatrix, hJ'.eq_deBoorGolubMatrix, heig]

/-- **Hochstadt Uniqueness Theorem (Characteristic Polynomial Form)**: two persymmetric Jacobi
matrices of the same size with the same characteristic polynomial are identical. -/
theorem hochstadt_uniqueness_of_charpoly {n : ℕ} {J J' : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsPersymmetricJacobiMatrix) (hJ' : J'.IsPersymmetricJacobiMatrix)
    (hchar : J.charpoly = J'.charpoly) : J = J' := by
  have heig0 : hJ.isHermitian.eigenvalues₀ = hJ'.isHermitian.eigenvalues₀ := by
    rw [← List.ofFn_inj, ← hJ.isHermitian.sort_roots_charpoly_eq_eigenvalues₀,
      ← hJ'.isHermitian.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  have heig : hJ.isJacobiMatrix.orderedEigenvalues = hJ'.isJacobiMatrix.orderedEigenvalues := by
    ext k
    simp only [IsJacobiMatrix.orderedEigenvalues_def, heig0]
  exact hochstadt_uniqueness hJ hJ' heig

private lemma jacobiPolyInner_eq_zero_of_opposite_parity {n : ℕ} {lam w : Fin n → ℝ}
    (hlam : ∀ j : Fin n, lam j.rev = -lam j) (hw : ∀ j : Fin n, w j.rev = w j)
    {f g : ℝ[X]} {s₁ s₂ : ℝ} (hf : ∀ x : ℝ, f.eval (-x) = s₁ * f.eval x)
    (hg : ∀ x : ℝ, g.eval (-x) = s₂ * g.eval x) (hs : s₁ * s₂ = -1) :
    jacobiPolyInner lam w f g = 0 := by
  have hneg : jacobiPolyInner lam w f g = -jacobiPolyInner lam w f g := by
    calc
      jacobiPolyInner lam w f g
          = ∑ j : Fin n, f.eval (lam (Fin.revPerm j)) * g.eval (lam (Fin.revPerm j)) *
              w (Fin.revPerm j) := by
            rw [jacobiPolyInner_def,
              Equiv.sum_comp Fin.revPerm fun j ↦ f.eval (lam j) * g.eval (lam j) * w j]
      _ = ∑ j : Fin n, (s₁ * s₂) * (f.eval (lam j) * g.eval (lam j) * w j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Fin.revPerm_apply, hlam j, hw j, hf (lam j), hg (lam j)]; ring
      _ = (s₁ * s₂) * jacobiPolyInner lam w f g := by
            rw [← Finset.mul_sum, jacobiPolyInner_def]
      _ = -jacobiPolyInner lam w f g := by rw [hs, neg_one_mul]
  linarith

private lemma deBoorGolubRec_parity {n : ℕ} {lam w : Fin n → ℝ}
    (hlam : ∀ j : Fin n, lam j.rev = -lam j) (hw : ∀ j : Fin n, w j.rev = w j) :
    ∀ k : ℕ,
      (∀ x : ℝ, (deBoorGolubRec lam w k).1.eval (-x) =
        (-1 : ℝ) ^ k * (deBoorGolubRec lam w k).1.eval x) ∧
      (∀ x : ℝ, (deBoorGolubRec lam w k).2.eval (-x) =
        (-1 : ℝ) ^ (k + 1) * (deBoorGolubRec lam w k).2.eval x) := by
  intro k
  induction k with
  | zero =>
    have hX1 : jacobiPolyInner lam w (X * 1) 1 = 0 :=
      jacobiPolyInner_eq_zero_of_opposite_parity hlam hw (s₁ := -1) (s₂ := 1)
        (fun x ↦ by simp) (fun x ↦ by simp) (by norm_num)
    refine ⟨fun x ↦ by simp, fun x ↦ ?_⟩
    rw [deBoorGolubRec_zero, hX1, zero_div, C_0, sub_zero]; simp
  | succ m ih =>
    rcases ih with ⟨hp1, hp2⟩
    have hXp2 : ∀ x : ℝ, (X * (deBoorGolubRec lam w m).2).eval (-x) =
        (-((-1 : ℝ) ^ (m + 1))) * (X * (deBoorGolubRec lam w m).2).eval x := fun x ↦ by
      rw [eval_mul, eval_X, hp2 x, eval_mul, eval_X]; ring
    have hs : (-((-1 : ℝ) ^ (m + 1))) * ((-1 : ℝ) ^ (m + 1)) = -1 := by
      have hsq : ((-1 : ℝ) ^ (m + 1)) * ((-1 : ℝ) ^ (m + 1)) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      linarith
    have ha1 : jacobiPolyInner lam w (X * (deBoorGolubRec lam w m).2)
        (deBoorGolubRec lam w m).2 = 0 :=
      jacobiPolyInner_eq_zero_of_opposite_parity hlam hw hXp2 hp2 hs
    refine ⟨hp2, fun x ↦ ?_⟩
    rw [deBoorGolubRec_succ]
    dsimp only
    rw [ha1, zero_div, C_0, sub_zero]
    simp only [eval_sub, eval_mul, eval_X, eval_C, hp2 x, hp1 x]
    have hp1_eq : (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m := by rw [pow_add, neg_one_sq, mul_one]
    have hp2_eq : -((-1 : ℝ) ^ (m + 1)) = (-1 : ℝ) ^ (m + 2) := by rw [pow_succ]; ring
    calc
      -x * ((-1 : ℝ) ^ (m + 1) * (deBoorGolubRec lam w m).2.eval x) -
          jacobiPolyNormSq lam w (deBoorGolubRec lam w m).2 /
              jacobiPolyNormSq lam w (deBoorGolubRec lam w m).1 *
            ((-1 : ℝ) ^ m * (deBoorGolubRec lam w m).1.eval x)
          = -((-1 : ℝ) ^ (m + 1)) * (x * (deBoorGolubRec lam w m).2.eval x) -
              (-1 : ℝ) ^ m * (jacobiPolyNormSq lam w (deBoorGolubRec lam w m).2 /
                jacobiPolyNormSq lam w (deBoorGolubRec lam w m).1 *
                (deBoorGolubRec lam w m).1.eval x) := by ring
      _ = (-1 : ℝ) ^ (m + 1 + 1) *
            (x * (deBoorGolubRec lam w m).2.eval x -
              jacobiPolyNormSq lam w (deBoorGolubRec lam w m).2 /
                jacobiPolyNormSq lam w (deBoorGolubRec lam w m).1 *
                (deBoorGolubRec lam w m).1.eval x) := by
            rw [hp2_eq, ← hp1_eq]; ring

private lemma jacobiWeight_rev_of_neg {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ j : Fin n, lam j.rev = -lam j) (j : Fin n) :
    jacobiWeight lam j.rev = jacobiWeight lam j := by
  rw [jacobiWeight_def, jacobiWeight_def]
  congr 1
  refine Finset.prod_bij (fun i _ ↦ i.rev)
    (fun i hi ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.rev_eq_iff.mp h), Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun i hi ↦ ⟨i.rev, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.rev_injective h), Finset.mem_univ _⟩,
      Fin.rev_rev i⟩)
    fun i _ ↦ ?_
  rw [hlam j, hlam i, show -lam j - lam i = -(lam j - -lam i) by ring, abs_neg]

/-- **Zero-Diagonal Characterization for Symmetric Spectra**: if a persymmetric Jacobi matrix `J`
has a spectrum symmetric about `0` (`λ (k.rev) = -λ k`), then every diagonal entry of `J`
vanishes (`J i i = 0`). -/
theorem IsPersymmetricJacobiMatrix.diag_eq_zero_of_isSymmetricSpectrum {n : ℕ}
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsPersymmetricJacobiMatrix)
    (hsym : ∀ k : Fin n,
      hJ.isJacobiMatrix.orderedEigenvalues k.rev = -hJ.isJacobiMatrix.orderedEigenvalues k)
    (i : Fin n) : J i i = 0 := by
  set lam := hJ.isJacobiMatrix.orderedEigenvalues
  set w := jacobiWeight lam
  have hw_rev : ∀ j : Fin n, w j.rev = w j := jacobiWeight_rev_of_neg hsym
  have hp_par : ∀ x : ℝ, (deBoorGolubPoly lam w i.val).eval (-x) =
      (-1 : ℝ) ^ i.val * (deBoorGolubPoly lam w i.val).eval x :=
    fun x ↦ by rw [deBoorGolubPoly_def]; exact (deBoorGolubRec_parity hsym hw_rev i.val).1 x
  have hXp_par : ∀ x : ℝ, (X * deBoorGolubPoly lam w i.val).eval (-x) =
      (-((-1 : ℝ) ^ i.val)) * (X * deBoorGolubPoly lam w i.val).eval x := fun x ↦ by
    rw [eval_mul, eval_X, hp_par x, eval_mul, eval_X]; ring
  have hs : (-((-1 : ℝ) ^ i.val)) * ((-1 : ℝ) ^ i.val) = -1 := by
    have hsq : ((-1 : ℝ) ^ i.val) * ((-1 : ℝ) ^ i.val) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linarith
  have hnum : jacobiPolyInner lam w (X * deBoorGolubPoly lam w i.val)
      (deBoorGolubPoly lam w i.val) = 0 :=
    jacobiPolyInner_eq_zero_of_opposite_parity hsym hw_rev hXp_par hp_par hs
  rw [hJ.eq_deBoorGolubMatrix, deBoorGolubMatrix_def, symTridiag_apply_self, deBoorGolubDiag_def,
    hnum, zero_div]

end DeBoorGolub

/-! ### 4. Unitary Time Evolution, Kay's PST Criterion, and Affine Invariance -/

section TimeEvolutionAndKay

/-- **Spectral expansion of unitary time evolution**: for any `(N + 1) × (N + 1)` Jacobi matrix
`J`, time `t : ℝ`, and site `q`, `(exp (-i t J) e_0)_q` equals
`∑ k, u_k(0) u_k(q) exp(-i t λ_k)`. -/
theorem IsJacobiMatrix.exp_neg_I_smul_mulVec_single_zero_apply {N : ℕ}
    {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hJ : J.IsJacobiMatrix)
    (t : ℝ) (q : Fin (N + 1)) :
    (NormedSpace.exp ((-Complex.I * (t : ℂ)) • J.map Complex.ofReal) *ᵥ Pi.single 0 1) q =
      ∑ k : Fin (N + 1),
        ((hJ.orderedEigenvector k 0 * hJ.orderedEigenvector k q : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (t : ℂ) * (hJ.orderedEigenvalues k : ℂ)) := by
  set JC : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := J.map Complex.ofReal
  set v : Fin (N + 1) → ℂ := fun k ↦ (hJ.orderedEigenvalues k : ℂ)
  have hv_inj : Function.Injective v :=
    Complex.ofReal_injective.comp hJ.orderedEigenvalues_injective
  have hchar : JC.charpoly = ∏ k : Fin (N + 1), (X - C (v k)) := by
    have hmap : JC = J.map (Complex.ofRealHom : ℝ →+* ℂ) := rfl
    rw [hmap, Matrix.charpoly_map, hJ.charpoly_eq_prod_orderedEigenvalues, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [v, Complex.ofRealHom_eq_coe]
  let w : Fin (N + 1) → Fin (N + 1) → ℂ := fun m i ↦ (hJ.orderedEigenvector m i : ℂ)
  have hJCw : ∀ m : Fin (N + 1), JC *ᵥ w m = v m • w m := fun m ↦ by
    ext i
    simp only [JC, mulVec, dotProduct, Matrix.map_apply, w, Pi.smul_apply, smul_eq_mul, v]
    have hr := congrFun (hJ.orderedEigenvector_mulVec m) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hr
    calc
      ∑ j : Fin (N + 1), (J i j : ℂ) * (hJ.orderedEigenvector m j : ℂ)
          = ((∑ j : Fin (N + 1), J i j * hJ.orderedEigenvector m j : ℝ) : ℂ) := by push_cast; rfl
      _ = ((hJ.orderedEigenvalues m * hJ.orderedEigenvector m i : ℝ) : ℂ) := by rw [hr]
      _ = (hJ.orderedEigenvalues m : ℂ) * (hJ.orderedEigenvector m i : ℂ) := by push_cast; rfl
  have hsingle : (Pi.single (0 : Fin (N + 1)) (1 : ℂ) : Fin (N + 1) → ℂ) =
      ∑ m : Fin (N + 1), (hJ.orderedEigenvector m 0 : ℂ) • w m := by
    have h0 := single_zero_eq_sum_orderedEigenvector hJ
    ext i
    have hi := congrArg Complex.ofReal (congrFun h0 i)
    simp only [Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul] at hi ⊢
    by_cases hi0 : i = 0
    · simpa only [hi0, ↓reduceIte, Complex.ofReal_one] using hi
    · simpa only [hi0, ↓reduceIte, Complex.ofReal_zero] using hi
  have hproj : ∀ k : Fin (N + 1),
      sylvesterProjector Finset.univ v JC k q 0 =
        ((hJ.orderedEigenvector k 0 * hJ.orderedEigenvector k q : ℝ) : ℂ) := fun k ↦ by
    have hmul : sylvesterProjector Finset.univ v JC k *ᵥ
        (Pi.single (0 : Fin (N + 1)) (1 : ℂ) : Fin (N + 1) → ℂ) =
        (hJ.orderedEigenvector k 0 : ℂ) • w k := by
      rw [hsingle, mulVec_sum]
      have hterm : ∀ m : Fin (N + 1),
          sylvesterProjector Finset.univ v JC k *ᵥ ((hJ.orderedEigenvector m 0 : ℂ) • w m) =
            if m = k then (hJ.orderedEigenvector k 0 : ℂ) • w k else 0 := fun m ↦ by
        rw [mulVec_smul, sylvesterProjector_def, aeval_mulVec_of_mulVec (hJCw m)]
        by_cases hmk : m = k
        · subst hmk
          rw [Lagrange.eval_basis_self hv_inj.injOn (Finset.mem_univ _), one_smul,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · rw [Lagrange.eval_basis_of_ne (Ne.symm hmk) (Finset.mem_univ _), zero_smul, smul_zero,
            ite_eq_right_iff.mpr fun h ↦ absurd h hmk]
      rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_ite_eq']
      simp [Finset.mem_univ]
    have hq := congrFun hmul q
    rw [mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul] at hq
    simpa only [w, Complex.ofReal_mul] using hq
  rw [mulVec_single_one, col_apply,
    exp_smul_eq_sum_of_charpoly_eq_prod hv_inj hchar (-Complex.I * (t : ℂ)), Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ, hproj k, mul_comm]

/-- Endpoint transfer amplitude formula for a persymmetric Jacobi matrix:
`(exp (-i t J) e_0)_N = ∑ k, (-1)^(N - k) (u_k 0)^2 exp(-i t λ_k)`. -/
theorem IsPersymmetricJacobiMatrix.exp_neg_I_smul_mulVec_single_zero_apply_last {N : ℕ}
    {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hJ : J.IsPersymmetricJacobiMatrix) (t : ℝ) :
    (NormedSpace.exp ((-Complex.I * (t : ℂ)) • J.map Complex.ofReal) *ᵥ Pi.single 0 1)
        (Fin.last N) =
      ∑ k : Fin (N + 1),
        ((-1 : ℝ) ^ (N - k.val) * (hJ.isJacobiMatrix.orderedEigenvector k 0) ^ 2 : ℂ) *
          Complex.exp (-Complex.I * (t : ℂ) * (hJ.isJacobiMatrix.orderedEigenvalues k : ℂ)) := by
  rw [hJ.isJacobiMatrix.exp_neg_I_smul_mulVec_single_zero_apply t (Fin.last N)]
  have hrev0 : Fin.last N = (0 : Fin (N + 1)).rev := Fin.ext (by simp)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hrev0, hJ.orderedEigenvector_rev k 0, mul_comm ((-1 : ℝ) ^ (N - k.val)), ← mul_assoc, ← sq,
    mul_comm _ ((-1 : ℝ) ^ (N - k.val))]
  push_cast; rfl

private lemma complex_exp_odd_pi_mul_I (m : ℕ) :
    Complex.exp (Complex.I * (((2 * (m : ℝ) + 1) * Real.pi : ℝ) : ℂ)) = -1 := by
  have harg : Complex.I * (((2 * (m : ℝ) + 1) * Real.pi : ℝ) : ℂ) =
      Real.pi * Complex.I + (m : ℕ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_natCast_mul,
    Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma exp_neg_I_mul_orderedEigenvalues_of_gaps {N : ℕ}
    {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hJ : J.IsJacobiMatrix) {T : ℝ}
    (hgaps : ∀ j : Fin N, ∃ m : ℕ,
      hJ.orderedEigenvalues j.succ - hJ.orderedEigenvalues j.castSucc =
        (2 * (m : ℝ) + 1) * Real.pi / T)
    (hT : 0 < T) :
    ∀ d : ℕ, d ≤ N →
      Complex.exp (-Complex.I * (T : ℂ) *
          (hJ.orderedEigenvalues ⟨N - d, by omega⟩ : ℂ)) =
        ((-1 : ℝ) ^ d : ℂ) *
          Complex.exp (Complex.I * ((-T * hJ.orderedEigenvalues (Fin.last N) : ℝ) : ℂ)) := by
  intro d hd
  induction d with
  | zero =>
    have hlast : (⟨N - 0, by omega⟩ : Fin (N + 1)) = Fin.last N := Fin.ext (by simp)
    rw [hlast, pow_zero]
    simp only [one_mul]
    congr 1; push_cast; ring
  | succ d ih =>
    have hdN : d ≤ N := by omega
    let j : Fin N := ⟨N - (d + 1), by omega⟩
    obtain ⟨m, hm⟩ := hgaps j
    have hj_cast : j.castSucc = ⟨N - (d + 1), by omega⟩ := Fin.ext rfl
    have hj_succ : j.succ = ⟨N - d, by omega⟩ := Fin.ext (by dsimp [j]; omega)
    have hstep : -Complex.I * (T : ℂ) * (hJ.orderedEigenvalues ⟨N - (d + 1), by omega⟩ : ℂ) =
        -Complex.I * (T : ℂ) * (hJ.orderedEigenvalues ⟨N - d, by omega⟩ : ℂ) +
          Complex.I * (((2 * (m : ℝ) + 1) * Real.pi : ℝ) : ℂ) := by
      have hdiff : T * (hJ.orderedEigenvalues j.succ - hJ.orderedEigenvalues j.castSucc) =
          (2 * (m : ℝ) + 1) * Real.pi := by
        rw [hm, mul_div_cancel₀ _ hT.ne']
      rw [← hj_cast, ← hj_succ]
      have hC : (T : ℂ) * ((hJ.orderedEigenvalues j.succ : ℂ) -
          (hJ.orderedEigenvalues j.castSucc : ℂ)) =
          (((2 * (m : ℝ) + 1) * Real.pi : ℝ) : ℂ) := by
        exact_mod_cast hdiff
      linear_combination Complex.I * hC
    rw [hstep, Complex.exp_add, complex_exp_odd_pi_mul_I m, ih hdN, pow_succ]
    push_cast; ring

private lemma realizesPST_eigenvector_dot {N : ℕ} {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hJ : J.IsJacobiMatrix) {T φ : ℝ}
    (hPST : NormedSpace.exp ((-Complex.I * (T : ℂ)) • J.map Complex.ofReal) *ᵥ Pi.single 0 1 =
      Complex.exp (Complex.I * (φ : ℂ)) • Pi.single (Fin.last N) 1)
    (k : Fin (N + 1)) :
    (hJ.orderedEigenvector k 0 : ℂ) *
        Complex.exp (-Complex.I * (T : ℂ) * (hJ.orderedEigenvalues k : ℂ)) =
      (hJ.orderedEigenvector k (Fin.last N) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
  set u := hJ.orderedEigenvector
  set lam := hJ.orderedEigenvalues
  have hL : dotProduct (fun q ↦ (u k q : ℂ))
      (NormedSpace.exp ((-Complex.I * (T : ℂ)) • J.map Complex.ofReal) *ᵥ Pi.single 0 1) =
      (u k 0 : ℂ) * Complex.exp (-Complex.I * (T : ℂ) * (lam k : ℂ)) := by
    simp only [dotProduct, hJ.exp_neg_I_smul_mulVec_single_zero_apply T]
    rw [Finset.sum_congr rfl fun q _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm]
    have hterm : ∀ m : Fin (N + 1),
        (∑ q : Fin (N + 1), (u k q : ℂ) * (((u m 0 * u m q : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (T : ℂ) * (lam m : ℂ)))) =
          if m = k then (u k 0 : ℂ) * Complex.exp (-Complex.I * (T : ℂ) * (lam k : ℂ))
          else 0 := fun m ↦ by
      have hfact : (∑ q : Fin (N + 1), (u k q : ℂ) * (((u m 0 * u m q : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (T : ℂ) * (lam m : ℂ)))) =
          ((u m 0 : ℂ) * Complex.exp (-Complex.I * (T : ℂ) * (lam m : ℂ))) *
            ((dotProduct ⇑(u k) ⇑(u m) : ℝ) : ℂ) := by
        rw [dotProduct]; push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfact, dotProduct_orderedEigenvector hJ k m]
      by_cases hmk : m = k
      · subst hmk; simp
      · simp [hmk, Ne.symm hmk]
    rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_ite_eq']
    simp
  have hR : dotProduct (fun q ↦ (u k q : ℂ))
      (Complex.exp (Complex.I * (φ : ℂ)) • Pi.single (Fin.last N) (1 : ℂ)) =
      (u k (Fin.last N) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [dotProduct]
    simp [Pi.smul_apply, Pi.single_apply, mul_comm]
  rw [← hL, ← hR, hPST]

private lemma endpoint_eq_of_dot_eq {N : ℕ} {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hJ : J.IsJacobiMatrix) {T φ : ℝ}
    (hdot : ∀ k : Fin (N + 1),
      (hJ.orderedEigenvector k 0 : ℂ) *
          Complex.exp (-Complex.I * (T : ℂ) * (hJ.orderedEigenvalues k : ℂ)) =
        (hJ.orderedEigenvector k (Fin.last N) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))
    (k : Fin (N + 1)) :
    (hJ.orderedEigenvector k (Fin.last N)) ^ 2 = (hJ.orderedEigenvector k 0) ^ 2 ∧
      hJ.orderedEigenvector k (Fin.last N) =
        (-1 : ℝ) ^ (N - k.val) * hJ.orderedEigenvector k 0 := by
  set u := hJ.orderedEigenvector
  set lam := hJ.orderedEigenvalues
  have hsq : (u k (Fin.last N)) ^ 2 = (u k 0) ^ 2 := by
    have hnorm := congrArg norm (hdot k)
    have hn1 : ‖Complex.exp (-Complex.I * (T : ℂ) * (lam k : ℂ))‖ = 1 := by
      rw [show -Complex.I * (T : ℂ) * (lam k : ℂ) = ((-T * lam k : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hn2 : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
      rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, hn1, hn2, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
    rw [← sq_abs (u k (Fin.last N)), ← sq_abs (u k 0), hnorm]
  refine ⟨hsq, ?_⟩
  have hu0_pos : 0 < (u k 0) ^ 2 :=
    sq_pos_of_ne_zero (hJ.mulVec_eq_smul_single_zero_ne_zero
      (hJ.orderedEigenvector_mulVec k) (orderedEigenvector_ofLp_ne_zero hJ k))
  have hR_pos := orderedEigenvector_endpoint_ratio_pos hJ k
  have hsign := hJ.eigenvector_endpoint_sign k
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
  · have hprod : (u k 0) ^ 2 = (-1 : ℝ) ^ (N - k.val) *
        ((∏ m : Fin N, J m.castSucc m.succ) /
          ∏ m ∈ Finset.univ.erase k, |lam k - lam m|) := by
      calc
        (u k 0) ^ 2 = u k 0 * u k (Fin.last N) := by rw [heq, sq]
        _ = (-1 : ℝ) ^ (N - k.val) * ((∏ m : Fin N, J m.castSucc m.succ) /
              ∏ m ∈ Finset.univ.erase k, |lam k - lam m|) := hsign
    rcases neg_one_pow_eq_one_or_neg_one (N - k.val) with hs | hs
    · rw [hs, one_mul, heq]
    · rw [hs] at hprod; linarith
  · have hprod : -(u k 0) ^ 2 = (-1 : ℝ) ^ (N - k.val) *
        ((∏ m : Fin N, J m.castSucc m.succ) /
          ∏ m ∈ Finset.univ.erase k, |lam k - lam m|) := by
      rw [show -(u k 0) ^ 2 = u k 0 * u k (Fin.last N) by rw [heq]; ring]
      exact hsign
    rcases neg_one_pow_eq_one_or_neg_one (N - k.val) with hs | hs
    · rw [hs] at hprod; linarith
    · rw [hs, heq]; ring

private lemma isCentrosymmetric_of_sq_last_eq_sq_zero {N : ℕ}
    {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hJ : J.IsJacobiMatrix)
    (hsq_eq : ∀ k : Fin (N + 1),
      (hJ.orderedEigenvector k (Fin.last N)) ^ 2 = (hJ.orderedEigenvector k 0) ^ 2) :
    J.IsCentrosymmetric := by
  set u := hJ.orderedEigenvector
  set lam := hJ.orderedEigenvalues
  set J' := J.submatrix Fin.rev Fin.rev
  have hJ' : J'.IsJacobiMatrix := hJ.submatrix_rev
  have hchar' : J'.charpoly = J.charpoly := by
    rw [show J' = reversal (N + 1) ℝ * J * reversal (N + 1) ℝ from
        (reversal_mul_mul_reversal J).symm,
      Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, reversal_mul_self, Matrix.one_mul]
  have heig0' : hJ'.isHermitian.eigenvalues₀ = hJ.isHermitian.eigenvalues₀ := by
    rw [← List.ofFn_inj, ← hJ'.isHermitian.sort_roots_charpoly_eq_eigenvalues₀,
      ← hJ.isHermitian.sort_roots_charpoly_eq_eigenvalues₀, hchar']
  have heig' : hJ'.orderedEigenvalues = lam := by
    ext k; simp only [IsJacobiMatrix.orderedEigenvalues_def, heig0', lam]
  have hsq' : ∀ k : Fin (N + 1), (hJ'.orderedEigenvector k 0) ^ 2 = (u k 0) ^ 2 := fun k ↦ by
    set v : Fin (N + 1) → ℝ := ⇑(u k) ∘ Fin.rev
    have hv_eig : J' *ᵥ v = lam k • v := by
      ext i
      simp only [J', v, mulVec, dotProduct, submatrix_apply, Function.comp_apply,
        Pi.smul_apply, smul_eq_mul]
      change ∑ j : Fin (N + 1), J i.rev (Fin.revPerm j) * u k (Fin.revPerm j) =
        lam k * u k i.rev
      rw [Equiv.sum_comp Fin.revPerm fun j ↦ J i.rev j * u k j]
      simpa [mulVec, dotProduct] using congrFun (hJ.orderedEigenvector_mulVec k) i.rev
    have hsum_v : ∑ j : Fin (N + 1), (v j) ^ 2 = 1 := by
      change ∑ j : Fin (N + 1), (u k (Fin.revPerm j)) ^ 2 = 1
      rw [Equiv.sum_comp Fin.revPerm fun j ↦ (u k j) ^ 2]
      exact sum_sq_orderedEigenvector_eq_one hJ k
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hsum_v
    have hu'_eig : J' *ᵥ ⇑(hJ'.orderedEigenvector k) = lam k • ⇑(hJ'.orderedEigenvector k) := by
      simpa only [heig'] using hJ'.orderedEigenvector_mulVec k
    obtain ⟨c, hc⟩ := hJ'.eq_smul_of_mulVec_eq hu'_eig hv_eig hv_ne
    have hc_sq : c ^ 2 = 1 := by
      have hsum := sum_sq_orderedEigenvector_eq_one hJ' k
      rw [hc] at hsum
      have hsum2 : ∑ j : Fin (N + 1), (c * v j) ^ 2 = c ^ 2 * ∑ j : Fin (N + 1), (v j) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      simp only [Pi.smul_apply, smul_eq_mul] at hsum
      rw [hsum2, hsum_v, mul_one] at hsum
      exact hsum
    have h0 := congrFun hc 0
    have hrev0 : (0 : Fin (N + 1)).rev = Fin.last N := Fin.ext (by simp)
    simp only [Pi.smul_apply, smul_eq_mul, v, Function.comp_apply, hrev0] at h0
    rw [h0, mul_pow, hc_sq, one_mul, hsq_eq k]
  have hJ_rec := hJ.eq_deBoorGolubMatrix_of_weights
    (w := fun k ↦ (u k 0) ^ 2) ⟨1, one_pos, fun k ↦ (one_mul _).symm⟩
  have hJ'_rec := hJ'.eq_deBoorGolubMatrix_of_weights
    (w := fun k ↦ (u k 0) ^ 2) ⟨1, one_pos, fun k ↦ by rw [one_mul, hsq' k]⟩
  rw [heig'] at hJ'_rec
  exact (isCentrosymmetric_iff_submatrix_rev J).mpr (hJ'_rec.trans hJ_rec.symm)

/-- **Kay's Perfect State Transfer Criterion**: a `(N + 1) × (N + 1)` real Jacobi matrix `J`
realizes perfect state transfer from site `0` to site `N` at time `T > 0` iff `J` is
centrosymmetric (persymmetric) and every consecutive eigenvalue gap `λ_{k+1} - λ_k` is an odd
integer multiple of `π / T`. -/
theorem IsJacobiMatrix.realizesPST_iff_isPersymmetric_and_gaps {N : ℕ}
    {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hJ : J.IsJacobiMatrix) {T : ℝ} (hT : 0 < T) :
    (∃ φ : ℝ,
      NormedSpace.exp ((-Complex.I * (T : ℂ)) • J.map Complex.ofReal) *ᵥ Pi.single 0 1 =
        Complex.exp (Complex.I * (φ : ℂ)) • Pi.single (Fin.last N) 1) ↔
      J.IsCentrosymmetric ∧
        ∀ k : Fin N, ∃ m : ℕ,
          hJ.orderedEigenvalues k.succ - hJ.orderedEigenvalues k.castSucc =
            (2 * (m : ℝ) + 1) * Real.pi / T := by
  set u := hJ.orderedEigenvector
  set lam := hJ.orderedEigenvalues
  constructor
  · rintro ⟨φ, hPST⟩
    have hdot := realizesPST_eigenvector_dot hJ hPST
    have hend : ∀ k : Fin (N + 1),
        (u k (Fin.last N)) ^ 2 = (u k 0) ^ 2 ∧
          u k (Fin.last N) = (-1 : ℝ) ^ (N - k.val) * u k 0 :=
      fun k ↦ endpoint_eq_of_dot_eq hJ hdot k
    have hexp_k : ∀ k : Fin (N + 1),
        Complex.exp (-Complex.I * (T : ℂ) * (lam k : ℂ)) =
          ((-1 : ℝ) ^ (N - k.val) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := fun k ↦ by
      have hu0_ne : (u k 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (hJ.mulVec_eq_smul_single_zero_ne_zero (hJ.orderedEigenvector_mulVec k)
          (orderedEigenvector_ofLp_ne_zero hJ k))
      have h := hdot k
      rw [(hend k).2] at h
      dsimp only [u, lam] at h ⊢
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
        Complex.ofReal_one] at h
      refine mul_left_cancel₀ hu0_ne ?_
      push_cast
      linear_combination h
    refine ⟨isCentrosymmetric_of_sq_last_eq_sq_zero hJ fun k ↦ (hend k).1, fun k ↦ ?_⟩
    have hexp_diff :
        Complex.exp (((T * (lam k.succ - lam k.castSucc) : ℝ) : ℂ) * Complex.I) = -1 := by
      have harg : (((T * (lam k.succ - lam k.castSucc) : ℝ) : ℂ) * Complex.I) =
          (-Complex.I * (T : ℂ) * (lam k.castSucc : ℂ)) -
            (-Complex.I * (T : ℂ) * (lam k.succ : ℂ)) := by
        push_cast; ring
      rw [harg, Complex.exp_sub, hexp_k k.castSucc, hexp_k k.succ]
      have hpow_ne : ((-1 : ℝ) ^ (N - k.succ.val) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 :=
        mul_ne_zero (by push_cast; exact pow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)
      have hpow_eq : N - k.castSucc.val = (N - k.succ.val) + 1 := by
        simp only [Fin.val_castSucc, Fin.val_succ]; omega
      rw [hpow_eq, pow_succ, div_eq_iff hpow_ne]
      push_cast; ring
    have hcos : Real.cos (T * (lam k.succ - lam k.castSucc)) = -1 := by
      rw [← Complex.exp_ofReal_mul_I_re, hexp_diff]; rfl
    obtain ⟨z, hz⟩ := Real.cos_eq_neg_one_iff.mp hcos
    have hpos : 0 < T * (lam k.succ - lam k.castSucc) :=
      mul_pos hT (sub_pos.mpr (hJ.orderedEigenvalues_strictMono Fin.castSucc_lt_succ))
    have hz_nonneg : 0 ≤ z := by
      by_contra hlt
      have hle : (z : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hlt)
      have hle0 : Real.pi + (z : ℝ) * (2 * Real.pi) ≤ 0 := by nlinarith [Real.pi_pos]
      linarith
    refine ⟨z.toNat, ?_⟩
    have hz_eq : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz_nonneg
    rw [hz_eq, eq_div_iff hT.ne', mul_comm _ T, ← hz]; ring
  · rintro ⟨hcent, hgaps⟩
    set φ : ℝ := -T * lam (Fin.last N)
    refine ⟨φ, ?_⟩
    have hPJ : J.IsPersymmetricJacobiMatrix := ⟨hJ, hcent⟩
    have hexp_k : ∀ k : Fin (N + 1),
        Complex.exp (-Complex.I * (T : ℂ) * (lam k : ℂ)) =
          ((-1 : ℝ) ^ (N - k.val) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := fun k ↦ by
      have h := exp_neg_I_mul_orderedEigenvalues_of_gaps hJ hgaps hT (N - k.val)
        (Nat.sub_le N k.val)
      have hk : (⟨N - (N - k.val), by omega⟩ : Fin (N + 1)) = k := Fin.ext (by dsimp; omega)
      simpa only [hk] using h
    ext q
    rw [hJ.exp_neg_I_smul_mulVec_single_zero_apply T q]
    have hterm : ∀ k : Fin (N + 1),
        ((u k 0 * u k q : ℝ) : ℂ) * Complex.exp (-Complex.I * (T : ℂ) * (lam k : ℂ)) =
          Complex.exp (Complex.I * (φ : ℂ)) * ((u k (Fin.last N) * u k q : ℝ) : ℂ) := fun k ↦ by
      have hrev0 : Fin.last N = (0 : Fin (N + 1)).rev := Fin.ext (by simp)
      rw [hexp_k k, hrev0, hPJ.orderedEigenvector_rev k 0]
      push_cast; ring
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum]
    have hparseval : (∑ k : Fin (N + 1), ((u k (Fin.last N) * u k q : ℝ) : ℂ)) =
        Pi.single (M := fun _ ↦ ℂ) (Fin.last N) (1 : ℂ) q := by
      have hr := sum_orderedEigenvector_mul hJ (Fin.last N) q
      simp only [Pi.single_apply]
      by_cases hq : q = Fin.last N
      · subst hq; simp only [↓reduceIte] at hr ⊢; exact_mod_cast hr
      · simp only [hq, Ne.symm hq, ↓reduceIte] at hr ⊢; exact_mod_cast hr
    rw [hparseval, Pi.smul_apply, smul_eq_mul]

/-- **Affine Eigenvalue Law**: for `0 < c`, the ordered eigenvalues of `c • J + μ • 1` equal
`c * λ_k + μ`. -/
theorem IsJacobiMatrix.orderedEigenvalues_smul_add_smul_one {n : ℕ}
    {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.IsJacobiMatrix) {c : ℝ} (hc : 0 < c) (μ : ℝ)
    (k : Fin n) :
    (hJ.smul_add_smul_one hc μ).orderedEigenvalues k = c * hJ.orderedEigenvalues k + μ := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hJ.isHermitian
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have heig : ∀ m : Fin (Fintype.card (Fin n)),
      (c • J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin (b.toBasis m) =
        (c * hJ.isHermitian.eigenvalues₀ m + μ) • b.toBasis m := fun m ↦ by
    have hbm := hT.apply_eigenvectorBasis finrank_euclideanSpace m
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (b m) = b m := by
      simp [toEuclideanLin]
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply]
    change (c • J.toEuclideanLin (b m) + μ • (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (b m)) =
      (c * hJ.isHermitian.eigenvalues₀ m + μ) • b m
    rw [h1, show J.toEuclideanLin (b m) =
      hJ.isHermitian.eigenvalues₀ m • b m from hbm, smul_smul, ← add_smul]
  have hanti : Antitone (fun m : Fin (Fintype.card (Fin n)) ↦
      c * hJ.isHermitian.eigenvalues₀ m + μ) := fun m₁ m₂ hm ↦ by
    dsimp only; linarith [mul_le_mul_of_nonneg_left (hJ.isHermitian.eigenvalues₀_antitone hm) hc.le]
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr (hJ.smul_add_smul_one hc μ).isHermitian)
    finrank_euclideanSpace b.toBasis hanti heig
  rw [IsJacobiMatrix.orderedEigenvalues_def, IsJacobiMatrix.orderedEigenvalues_def]
  exact congrFun heq (Fin.cast (Fintype.card_fin n).symm k.rev)

/-- **Affine Time-Evolution Law**: rescaling `J ↦ c • J + μ • 1` rescales time `t ↦ c * t` and
contributes an overall scalar phase `exp(-i μ t)`. -/
theorem exp_neg_I_smul_smul_add_smul_one {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (c μ t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) •
        (c • J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).map Complex.ofReal) =
      Complex.exp (-Complex.I * (μ : ℂ) * (t : ℂ)) •
        NormedSpace.exp ((-Complex.I * ((c * t : ℝ) : ℂ)) • J.map Complex.ofReal) := by
  have hsplit : (-Complex.I * (t : ℂ)) •
      (c • J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).map Complex.ofReal =
      (-Complex.I * (μ : ℂ) * (t : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) +
        (-Complex.I * ((c * t : ℝ) : ℂ)) • J.map Complex.ofReal := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Matrix.one_apply]
    split_ifs <;> simp <;> ring
  have hcomm : Commute ((-Complex.I * (μ : ℂ) * (t : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ))
      ((-Complex.I * ((c * t : ℝ) : ℂ)) • J.map Complex.ofReal) := by
    rw [Commute, SemiconjBy, smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one]
  have hexp_scalar :
      NormedSpace.exp ((-Complex.I * (μ : ℂ) * (t : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
        Complex.exp (-Complex.I * (μ : ℂ) * (t : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [smul_one_eq_diagonal, Matrix.exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ,
      ← smul_one_eq_diagonal]
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, hexp_scalar, smul_mul_assoc, Matrix.one_mul]

end TimeEvolutionAndKay

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Minimal `2 × 2` persymmetric Jacobi matrix witness `symTridiag 2 ![0, 0] ![1]`. -/
def persymmetricJacobiWitnessFin2 : Matrix (Fin 2) (Fin 2) ℝ :=
  symTridiag 2 ![0, 0] ![1]

/-- Definitional expansion of `Matrix.persymmetricJacobiWitnessFin2`. -/
theorem persymmetricJacobiWitnessFin2_def :
    persymmetricJacobiWitnessFin2 = symTridiag 2 ![0, 0] ![1] := rfl

/-- Positive non-vacuity witness: `persymmetricJacobiWitnessFin2` is a persymmetric Jacobi
matrix. -/
theorem isPersymmetricJacobiMatrix_persymmetricJacobiWitnessFin2 :
    persymmetricJacobiWitnessFin2.IsPersymmetricJacobiMatrix := by
  rw [persymmetricJacobiWitnessFin2_def, isPersymmetricJacobiMatrix_symTridiag_iff]
  refine ⟨fun i ↦ by fin_cases i; norm_num, fun i ↦ by fin_cases i <;> rfl,
    fun i ↦ by fin_cases i; rfl⟩

/-- Explicit verification on `persymmetricJacobiWitnessFin2`: eigenvalues `-1` and `1`, exact
de Boor--Golub reconstruction, and perfect state transfer at `T = π / 2`. -/
theorem persymmetricJacobiWitnessFin2_properties :
    let hJ := isPersymmetricJacobiMatrix_persymmetricJacobiWitnessFin2
    hJ.isJacobiMatrix.orderedEigenvalues 0 = -1 ∧
      hJ.isJacobiMatrix.orderedEigenvalues 1 = 1 ∧
      persymmetricJacobiWitnessFin2 =
        deBoorGolubMatrix hJ.isJacobiMatrix.orderedEigenvalues
          (jacobiWeight hJ.isJacobiMatrix.orderedEigenvalues) ∧
      ∃ φ : ℝ,
        NormedSpace.exp ((-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) •
            persymmetricJacobiWitnessFin2.map Complex.ofReal) *ᵥ Pi.single 0 1 =
          Complex.exp (Complex.I * (φ : ℂ)) • Pi.single (Fin.last 1) 1 := by
  dsimp only
  set hJ := isPersymmetricJacobiMatrix_persymmetricJacobiWitnessFin2
  have hrec : jacobiRecPoly ![0, 0] ![1] 2 = X ^ 2 - 1 := by
    rw [jacobiRecPoly_add_two, jacobiRecPoly_one, jacobiRecPoly_zero]; simp; ring
  have hchar : persymmetricJacobiWitnessFin2.charpoly = (X - C (-1)) * (X - C 1) := by
    rw [persymmetricJacobiWitnessFin2_def,
      ← jacobiRecPoly_last_eq_charpoly ![0, 0] ![1] (fun i ↦ by fin_cases i; norm_num), hrec]
    simp; ring
  have hprod : (X - C (hJ.isJacobiMatrix.orderedEigenvalues 0)) *
      (X - C (hJ.isJacobiMatrix.orderedEigenvalues 1)) = (X - C (-1)) * (X - C 1) := by
    rw [← hchar, hJ.isJacobiMatrix.charpoly_eq_prod_orderedEigenvalues, Fin.prod_univ_two]
  have hm1 : hJ.isJacobiMatrix.orderedEigenvalues 0 = -1 ∨
      hJ.isJacobiMatrix.orderedEigenvalues 1 = -1 := by
    have hev := congrArg (Polynomial.eval (-1)) hprod
    simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, mul_eq_zero] at hev
    rcases hev with h0 | h1
    · left; linarith
    · right; linarith
  have hp1 : hJ.isJacobiMatrix.orderedEigenvalues 0 = 1 ∨
      hJ.isJacobiMatrix.orderedEigenvalues 1 = 1 := by
    have hev := congrArg (Polynomial.eval 1) hprod
    simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, mul_eq_zero] at hev
    rcases hev with h0 | h1
    · left; linarith
    · right; linarith
  have hlt : hJ.isJacobiMatrix.orderedEigenvalues 0 < hJ.isJacobiMatrix.orderedEigenvalues 1 :=
    hJ.isJacobiMatrix.orderedEigenvalues_strictMono (by decide)
  have hlam0 : hJ.isJacobiMatrix.orderedEigenvalues 0 = -1 := by
    rcases hm1 with h | h <;> rcases hp1 with h' | h' <;> linarith
  have hlam1 : hJ.isJacobiMatrix.orderedEigenvalues 1 = 1 := by
    rcases hm1 with h | h <;> rcases hp1 with h' | h' <;> linarith
  refine ⟨hlam0, hlam1, hJ.eq_deBoorGolubMatrix, ?_⟩
  rw [hJ.isJacobiMatrix.realizesPST_iff_isPersymmetric_and_gaps (by positivity)]
  refine ⟨hJ.isCentrosymmetric, fun k ↦ ?_⟩
  have hk : k = 0 := Fin.eq_zero k
  subst hk
  refine ⟨0, ?_⟩
  have h1 : (0 : Fin 1).succ = 1 := rfl
  have h0 : (0 : Fin 1).castSucc = 0 := rfl
  rw [h1, h0, hlam1, hlam0]
  field_simp [Real.pi_ne_zero]; norm_num

/-- Negative sharpness witness: `jacobiWitnessFin3` (`symTridiag 3 ![0, 0, 0] ![3, 4]`) is not
persymmetric and never realizes perfect state transfer for any `T > 0`. -/
theorem not_isPersymmetricJacobiMatrix_jacobiWitnessFin3 :
    ¬ jacobiWitnessFin3.IsPersymmetricJacobiMatrix ∧
      ∀ T : ℝ, 0 < T →
        ¬ ∃ φ : ℝ,
          NormedSpace.exp ((-Complex.I * (T : ℂ)) • jacobiWitnessFin3.map Complex.ofReal) *ᵥ
              Pi.single 0 1 =
            Complex.exp (Complex.I * (φ : ℂ)) • Pi.single (Fin.last 2) 1 := by
  have hnot_cent : ¬ jacobiWitnessFin3.IsCentrosymmetric := by
    intro hcent
    have h := hcent.apply 0 1
    have h01 : jacobiWitnessFin3 0 1 = 3 := by
      rw [jacobiWitnessFin3_def]; exact symTridiag_succ ![0, 0, 0] ![3, 4] 0
    have h21 : jacobiWitnessFin3 (0 : Fin 3).rev (1 : Fin 3).rev = 4 := by
      have hr0 : (0 : Fin 3).rev = 2 := by decide
      have hr1 : (1 : Fin 3).rev = 1 := by decide
      rw [hr0, hr1, jacobiWitnessFin3_def]; exact symTridiag_pred ![0, 0, 0] ![3, 4] 1
    linarith
  refine ⟨fun h ↦ hnot_cent h.isCentrosymmetric, fun T hT hPST ↦ ?_⟩
  exact hnot_cent
    ((isJacobiMatrix_jacobiWitnessFin3.realizesPST_iff_isPersymmetric_and_gaps hT).mp hPST).1

end Witnesses

end Matrix
