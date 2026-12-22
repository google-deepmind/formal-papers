module

public import PaperLib.NumericalAnalysis.SummationByParts.TensorSAT

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Spectral Theory of Multidimensional SAT-SBP Operators and Affine Block Extensions

Spectral characterization and positivity theorems for multidimensional tensor-product SAT
regularizations (`axisSatDiffLinear`) and augmented homogeneous-coordinate affine block
matrices (`satAffineBlockMatrix`, `axisSatAffineBlockMatrix`) inside
`namespace NumericalAnalysis.SummationByParts`:

1. **General upper-triangular affine block matrices**:
   `affineBlockMatrix`, entry and homomorphism laws (`affineBlockMatrix_map`), homogeneous action
   (`affineBlockMatrix_mulVec_snoc`), bridges `satAffineBlockMatrix_eq_affineBlockMatrix` and
   `axisSatAffineBlockMatrix_eq_affineBlockMatrix`, unconditional unit eigenvalue
   (`hasEigenvalue_affineBlockMatrix_one`), exact spectrum equivalence
   `hasEigenvalue_affineBlockMatrix_iff`, and determinant unit equivalence
   `isUnit_det_affineBlockMatrix_iff`.
2. **Multidimensional fiber-restriction and SAT positivity**
:
   exact eigenvalue equivalence `hasEigenvalue_axisDiffMatrix_iff` over any field `K` (plus
   complex and SAT specializations `hasEigenvalue_axisDiffMatrix_complex_iff`,
   `hasEigenvalue_axisSatDiffLinear_iff`, `hasEigenvalue_axisSatDiffLinear_real_iff`),
   multidimensional spectral non-negativity `axisSatDiffLinear_eigenvalue_re_nonneg`, strict
   multidimensional `SBP121` spectral positivity `axisSatDiffLinear_sbp121_eigenvalue_re_pos`,
   and invertibility `isUnit_det_axisSatDiffLinear_sbp121`, `isUnit_det_axisSatDiffLinear_sbp242`.
3. **1D and multidimensional SAT affine block spectra**:
   exact spectrum characterizations `hasEigenvalue_satAffineBlockMatrix_iff` and
   `hasEigenvalue_axisSatAffineBlockMatrix_iff`, unconditional real/complex unit eigenvalues, strict
   spectral positivity for `SBP121` (`satAffineBlockMatrix_sbp121_eigenvalue_re_pos`,
   `axisSatAffineBlockMatrix_sbp121_eigenvalue_re_pos`), and determinant invertibility for `SBP121`
   and `SBP242`.
4. **Non-vacuity and sharpness witnesses**:
   proofs that 2-node `SBP121` at `σ₀ = 1` (1D and `2 × 2`) has zero real eigenvalues while
   admitting the genuine complex eigenvalue `1 + Complex.I`, that `2 × 2` `SBP121`
   `axisSatAffineBlockMatrix` lifts zero modes and has eigenvalues `1` and `1 + Complex.I`, and
   that `σ₀ = 0` retains eigenvalue `0` in `axisSatAffineBlockMatrix`.

## Main declarations

- `NumericalAnalysis.SummationByParts`: `affineBlockMatrix`, `affineBlockMatrix_def`,
  `affineBlockMatrix_apply_castSucc_castSucc`, `affineBlockMatrix_apply_castSucc_last`,
  `affineBlockMatrix_apply_last_castSucc`, `affineBlockMatrix_apply_last_last`,
  `affineBlockMatrix_map`, `affineBlockMatrix_mulVec_snoc`,
  `satAffineBlockMatrix_eq_affineBlockMatrix`, `axisSatAffineBlockMatrix_eq_affineBlockMatrix`,
  `hasEigenvalue_affineBlockMatrix_one`, `hasEigenvalue_affineBlockMatrix_iff`,
  `isUnit_det_affineBlockMatrix_iff`, `hasEigenvalue_axisDiffMatrix_iff`,
  `hasEigenvalue_axisDiffMatrix_complex_iff`, `isUnit_det_axisDiffMatrix_iff`,
  `hasEigenvalue_axisSatDiffLinear_iff`, `hasEigenvalue_axisSatDiffLinear_real_iff`,
  `axisSatDiffLinear_eigenvalue_re_nonneg`, `axisSatDiffLinear_sbp121_eigenvalue_re_pos`,
  `isUnit_det_axisSatDiffLinear_sbp121`, `isUnit_det_axisSatDiffLinear_sbp242`,
  `hasEigenvalue_satAffineBlockMatrix_one_real`, `hasEigenvalue_satAffineBlockMatrix_one_complex`,
  `hasEigenvalue_satAffineBlockMatrix_iff`, `satAffineBlockMatrix_sbp121_eigenvalue_re_pos`,
  `isUnit_det_satAffineBlockMatrix_sbp121`, `isUnit_det_satAffineBlockMatrix_sbp242`,
  `hasEigenvalue_axisSatAffineBlockMatrix_one_real`,
  `hasEigenvalue_axisSatAffineBlockMatrix_one_complex`,
  `hasEigenvalue_axisSatAffineBlockMatrix_iff`,
  `axisSatAffineBlockMatrix_sbp121_eigenvalue_re_pos`,
  `isUnit_det_axisSatAffineBlockMatrix_sbp121`, `isUnit_det_axisSatAffineBlockMatrix_sbp242`,
  `sbp121_two_satDiffLinear_no_real_eigenvalues`, `sbp121_two_satDiffLinear_eigenvalue_one_add_I`,
  `sbp121_2x2_axisSatDiffLinear_no_real_eigenvalues`,
  `sbp121_2x2_axisSatAffineBlockMatrix_spectrum_witness`,
  `axisSatAffineBlockMatrix_sigma_zero_eigenvalue_zero_witness`.

## References

* A. Rothkopf, W. A. Horowitz, J. Nordström, *Exact symmetry conservation and automatic mesh
  refinement in discrete initial boundary value problems*, arXiv:2404.18676 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis.SummationByParts

open scoped Matrix

/-! ### 1. General Affine Block Matrices and Their Exact Spectrum -/

section AffineBlockSpectrum

/-- Upper-triangular `(n + 1) × (n + 1)` homogeneous-coordinate affine block matrix
`[[B, w], [0, 1]]` representing an affine operator `u ↦ B *ᵥ u + w`. -/
@[expose] def affineBlockMatrix {n : ℕ} {R : Type*} [Zero R] [One R]
    (B : Matrix (Fin n) (Fin n) R) (w : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases (w i') (fun j' ↦ B i' j') j) i

theorem affineBlockMatrix_def {n : ℕ} {R : Type*} [Zero R] [One R]
    (B : Matrix (Fin n) (Fin n) R) (w : Fin n → R) :
    affineBlockMatrix B w = Matrix.of fun i j ↦
      Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.lastCases (w i') (fun j' ↦ B i' j') j) i := rfl

@[simp, grind =]
theorem affineBlockMatrix_apply_castSucc_castSucc {n : ℕ} {R : Type*} [Zero R] [One R]
    (B : Matrix (Fin n) (Fin n) R) (w : Fin n → R) (i j : Fin n) :
    affineBlockMatrix B w i.castSucc j.castSucc = B i j := by
  rw [affineBlockMatrix_def, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_castSucc]

@[simp, grind =]
theorem affineBlockMatrix_apply_castSucc_last {n : ℕ} {R : Type*} [Zero R] [One R]
    (B : Matrix (Fin n) (Fin n) R) (w : Fin n → R) (i : Fin n) :
    affineBlockMatrix B w i.castSucc (Fin.last n) = w i := by
  rw [affineBlockMatrix_def, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]

@[simp, grind =]
theorem affineBlockMatrix_apply_last_castSucc {n : ℕ} {R : Type*} [Zero R] [One R]
    (B : Matrix (Fin n) (Fin n) R) (w : Fin n → R) (j : Fin n) :
    affineBlockMatrix B w (Fin.last n) j.castSucc = 0 := by
  rw [affineBlockMatrix_def, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]

@[simp, grind =]
theorem affineBlockMatrix_apply_last_last {n : ℕ} {R : Type*} [Zero R] [One R]
    (B : Matrix (Fin n) (Fin n) R) (w : Fin n → R) :
    affineBlockMatrix B w (Fin.last n) (Fin.last n) = 1 := by
  rw [affineBlockMatrix_def, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_last]

/-- Ring homomorphisms applied entrywise commute with `affineBlockMatrix`. -/
@[simp]
theorem affineBlockMatrix_map {n : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (B : Matrix (Fin n) (Fin n) R) (w : Fin n → R) :
    (affineBlockMatrix B w).map f = affineBlockMatrix (B.map f) (f ∘ w) := by
  ext i j
  refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j <;> simp

/-- Action of `affineBlockMatrix B w` on homogeneous vectors `Fin.snoc u c`. -/
theorem affineBlockMatrix_mulVec_snoc {n : ℕ} {R : Type*} [CommSemiring R]
    (B : Matrix (Fin n) (Fin n) R) (w u : Fin n → R) (c : R) :
    affineBlockMatrix B w *ᵥ Fin.snoc u c = Fin.snoc (B *ᵥ u + c • w) c := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_last]
    simp [affineBlockMatrix_apply_last_castSucc, affineBlockMatrix_apply_last_last]
  · intro i'
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc]
    simp only [affineBlockMatrix_apply_castSucc_castSucc, Fin.snoc_castSucc,
      affineBlockMatrix_apply_castSucc_last, Fin.snoc_last, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Matrix.mulVec, dotProduct, mul_comm (w i') c]

/-- Identification of 1D `satAffineBlockMatrix` as an `affineBlockMatrix`. -/
theorem satAffineBlockMatrix_eq_affineBlockMatrix {N : ℕ} (σ₀ : ℝ) (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (uBnd : Fin N → ℝ) :
    satAffineBlockMatrix σ₀ p D uBnd =
      affineBlockMatrix (satDiffLinear σ₀ p D) (-(satPenaltyMatrix σ₀ p *ᵥ uBnd)) := by
  rw [satAffineBlockMatrix_def, affineBlockMatrix_def]
  ext i j
  refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j <;> simp

/-- Identification of multidimensional `axisSatAffineBlockMatrix` as an `affineBlockMatrix`. -/
theorem axisSatAffineBlockMatrix_eq_affineBlockMatrix {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ)
    (p : ∀ a : Fin m, Fin (N a) → ℝ) (a : Fin m) (D : Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (fBnd : Fin (totVol N) → ℝ) :
    axisSatAffineBlockMatrix σ₀ p a D fBnd =
      affineBlockMatrix (axisSatDiffLinear σ₀ p a D) (-(axisSatPenalty σ₀ p a *ᵥ fBnd)) := by
  rw [axisSatAffineBlockMatrix_def, affineBlockMatrix_def]
  ext i j
  refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j <;> simp

private lemma hasEigenvalue_toLin'_iff {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) (μ : K) :
    Module.End.HasEigenvalue (Matrix.toLin' M) μ ↔ ∃ v : Fin n → K, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  constructor
  · intro hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    exact ⟨v, hv.2, Module.End.mem_eigenspace_iff.mp hv.1⟩
  · rintro ⟨v, hv_ne, hv_eq⟩
    rw [Module.End.hasEigenvalue_iff]
    intro hbot
    have hv_mem : v ∈ Module.End.eigenspace (Matrix.toLin' M) μ :=
      Module.End.mem_eigenspace_iff.mpr hv_eq
    rw [hbot, Submodule.mem_bot] at hv_mem
    exact hv_ne hv_mem

/-- Over any field `K`, `1` is always an eigenvalue of `affineBlockMatrix B w`. -/
theorem hasEigenvalue_affineBlockMatrix_one {n : ℕ} {K : Type*} [Field K]
    (B : Matrix (Fin n) (Fin n) K) (w : Fin n → K) :
    Module.End.HasEigenvalue (Matrix.toLin' (affineBlockMatrix B w)) 1 := by
  have hrow : ∀ j : Fin (n + 1),
      (affineBlockMatrix B w - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)) (Fin.last n) j =
        0 := fun j ↦ by
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro i
      simp [(Fin.castSucc_lt_last i).ne']
  have hdet : (affineBlockMatrix B w - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K)).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero (Fin.last n) hrow
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
  exact (hasEigenvalue_toLin'_iff _ _).mpr ⟨v, hv_ne, by simpa using hv_eq⟩

/-- **Exact affine-block spectral characterization**: over any field `K`, `μ` is an eigenvalue of
`affineBlockMatrix B w` if and only if `μ = 1` or `μ` is an eigenvalue of `B`. -/
theorem hasEigenvalue_affineBlockMatrix_iff {n : ℕ} {K : Type*} [Field K]
    (B : Matrix (Fin n) (Fin n) K) (w : Fin n → K) (μ : K) :
    Module.End.HasEigenvalue (Matrix.toLin' (affineBlockMatrix B w)) μ ↔
      μ = 1 ∨ Module.End.HasEigenvalue (Matrix.toLin' B) μ := by
  constructor
  · intro hμ
    obtain ⟨v, hv_ne, hv_eq⟩ := (hasEigenvalue_toLin'_iff _ _).mp hμ
    by_cases hlast : v (Fin.last n) = 0
    · right
      let u : Fin n → K := fun i ↦ v i.castSucc
      have hu_ne : u ≠ 0 := by
        intro hu0
        apply hv_ne
        ext k
        refine Fin.lastCases hlast (fun i ↦ congrFun hu0 i) k
      have hu_eq : B *ᵥ u = μ • u := by
        ext i
        have hi := congrFun hv_eq i.castSucc
        have hv_snoc : v = Fin.snoc u 0 := by
          ext k
          refine Fin.lastCases (by simp [hlast]) (fun j ↦ by simp [u]) k
        rw [hv_snoc, affineBlockMatrix_mulVec_snoc, zero_smul, add_zero, Fin.snoc_castSucc] at hi
        simpa [Pi.smul_apply, smul_eq_mul] using hi
      exact (hasEigenvalue_toLin'_iff _ _).mpr ⟨u, hu_ne, hu_eq⟩
    · left
      have hrow := congrFun hv_eq (Fin.last n)
      have hv_snoc : v = Fin.snoc (fun i ↦ v i.castSucc) (v (Fin.last n)) := by
        ext k
        refine Fin.lastCases (by simp) (fun j ↦ by simp) k
      conv_lhs at hrow => rw [hv_snoc, affineBlockMatrix_mulVec_snoc]
      simp only [Fin.snoc_last, Pi.smul_apply, smul_eq_mul] at hrow
      exact (mul_right_cancel₀ hlast ((one_mul _).trans hrow)).symm
  · rintro (rfl | hμ)
    · exact hasEigenvalue_affineBlockMatrix_one B w
    · obtain ⟨u, hu_ne, hu_eq⟩ := (hasEigenvalue_toLin'_iff _ _).mp hμ
      refine (hasEigenvalue_toLin'_iff _ _).mpr ⟨Fin.snoc u 0, ?_, ?_⟩
      · intro h0
        apply hu_ne
        ext i
        simpa using congrFun h0 i.castSucc
      · rw [affineBlockMatrix_mulVec_snoc, zero_smul, add_zero, hu_eq]
        ext k
        refine Fin.lastCases (by simp) (fun j ↦ by simp) k

private lemma isUnit_det_iff_not_hasEigenvalue_zero {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K) :
    IsUnit M.det ↔ ¬Module.End.HasEigenvalue (Matrix.toLin' M) 0 := by
  rw [isUnit_iff_ne_zero, not_iff_comm, not_not, Matrix.exists_mulVec_eq_zero_iff.symm,
    hasEigenvalue_toLin'_iff]
  simp only [zero_smul]

/-- Over any field `K`, `affineBlockMatrix B w` is invertible iff `B` is invertible. -/
theorem isUnit_det_affineBlockMatrix_iff {n : ℕ} {K : Type*} [Field K]
    (B : Matrix (Fin n) (Fin n) K) (w : Fin n → K) :
    IsUnit (affineBlockMatrix B w).det ↔ IsUnit B.det := by
  rw [isUnit_det_iff_not_hasEigenvalue_zero, isUnit_det_iff_not_hasEigenvalue_zero,
    hasEigenvalue_affineBlockMatrix_iff]
  simp [zero_ne_one]

end AffineBlockSpectrum

/-! ### 2. Multidimensional Fiber-Restriction and SAT Spectral Positivity -/

section MultidimensionalSatSpectrum

/-- **Exact fiber-restriction / tensor-lift spectral equivalence**: over any field `K` on a
non-degenerate grid (`∀ b, 0 < N b`), `μ` is an eigenvalue of `axisDiffMatrix N a A` if and only if
`μ` is an eigenvalue of the 1D factor `A`. -/
theorem hasEigenvalue_axisDiffMatrix_iff {m : ℕ} {N : Fin m → ℕ} (hN : ∀ b : Fin m, 0 < N b)
    (a : Fin m) {K : Type*} [Field K] (A : Matrix (Fin (N a)) (Fin (N a)) K) (μ : K) :
    Module.End.HasEigenvalue (Matrix.toLin' (axisDiffMatrix N a A)) μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
  rw [hasEigenvalue_toLin'_iff, hasEigenvalue_toLin'_iff]
  constructor
  · rintro ⟨w, hw_ne, hw_eq⟩
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (totVol N), w k₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hw_ne (funext h0)
    let idx₀ : ∀ b : Fin m, Fin (N b) := (Matrix.lexMultiIndexEquiv N).symm k₀
    let v : Fin (N a) → K := fun i ↦ w (Matrix.lexMultiIndexEquiv N (Function.update idx₀ a i))
    refine ⟨v, ?_, ?_⟩
    · intro hv0
      apply hk₀
      have hupd : Function.update idx₀ a (idx₀ a) = idx₀ := Function.update_eq_self a idx₀
      have hv_idx := congrFun hv0 (idx₀ a)
      dsimp only [v] at hv_idx
      rwa [hupd, Equiv.apply_symm_apply] at hv_idx
    · ext i
      have hrow := congrFun hw_eq (Matrix.lexMultiIndexEquiv N (Function.update idx₀ a i))
      rw [Matrix.mulVec, dotProduct, ← (Matrix.lexMultiIndexEquiv N).sum_comp] at hrow
      have hcol_eq : ∀ j : ∀ b : Fin m, Fin (N b),
          axisDiffMatrix N a A (Matrix.lexMultiIndexEquiv N (Function.update idx₀ a i))
              (Matrix.lexMultiIndexEquiv N j) * w (Matrix.lexMultiIndexEquiv N j) =
            if j = Function.update idx₀ a (j a) then A i (j a) * v (j a) else 0 := fun j ↦ by
        have hjeq : (∀ b : Fin m, b ≠ a → Function.update idx₀ a i b = j b) ↔
            j = Function.update idx₀ a (j a) := by
          constructor
          · intro htr
            funext b
            by_cases hba : b = a
            · subst hba; simp
            · rw [Function.update_of_ne hba, ← htr b hba, Function.update_of_ne hba]
          · intro hj b hba
            rw [hj, Function.update_of_ne hba, Function.update_of_ne hba]
        rw [axisDiffMatrix_lex, Function.update_self]
        split_ifs with htrans hj hj2
        · have hj' : j = Function.update idx₀ a (j a) := hjeq.mp htrans
          dsimp only [v]
          congr 2
          exact congrArg (Matrix.lexMultiIndexEquiv N) hj'
        · exact absurd (hjeq.mp htrans) hj
        · exact absurd (hjeq.mpr hj2) htrans
        · rw [zero_mul]
      simp_rw [hcol_eq] at hrow
      let fib : Fin (N a) → (∀ b : Fin m, Fin (N b)) := fun r ↦ Function.update idx₀ a r
      have hfib_inj : Function.Injective fib := fun r₁ r₂ hr ↦ by
        have h := congrFun hr a; simpa [fib] using h
      have hset : Finset.univ.filter (fun j : ∀ b : Fin m, Fin (N b) ↦
          j = Function.update idx₀ a (j a)) = Finset.univ.image fib := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, fib]
        exact ⟨fun hj ↦ ⟨j a, hj.symm⟩, fun ⟨r, hr⟩ ↦ by rw [← hr, Function.update_self]⟩
      have hsum_fib : (∑ j : ∀ b : Fin m, Fin (N b),
          if j = Function.update idx₀ a (j a) then A i (j a) * v (j a) else 0) =
          ∑ r : Fin (N a), A i r * v r := by
        rw [← Finset.sum_filter, hset, Finset.sum_image (fun r₁ _ r₂ _ h ↦ hfib_inj h)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [fib]
        rw [Function.update_self]
      rw [hsum_fib] at hrow
      exact hrow
  · rintro ⟨v, hv_ne, hv_eq⟩
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (N a), v i₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hv_ne (funext h0)
    let x : ∀ b : Fin m, Fin (N b) → K := fun _ _ ↦ 1
    let w : Fin (totVol N) → K := Matrix.iteratedSemiTensorVec (Function.update x a v)
    refine ⟨w, ?_, axisDiffMatrix_mulVec_lift a A v μ hv_eq x⟩
    intro hw0
    let idx₁ : ∀ b : Fin m, Fin (N b) := Function.update (fun b ↦ ⟨0, hN b⟩) a i₀
    have hw_entry := congrFun hw0 (Matrix.lexMultiIndexEquiv N idx₁)
    dsimp only [w] at hw_entry
    rw [Matrix.iteratedSemiTensorVec_lexMultiIndexEquiv, ← Finset.mul_prod_erase Finset.univ _
      (Finset.mem_univ a), Function.update_self] at hw_entry
    have hidx_a : idx₁ a = i₀ := by dsimp only [idx₁]; rw [Function.update_self]
    have hprod1 : (∏ b ∈ Finset.univ.erase a, Function.update x a v b (idx₁ b)) = 1 :=
      Finset.prod_eq_one fun b hb ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
    rw [hidx_a, hprod1, mul_one] at hw_entry
    exact hi₀ hw_entry

/-- Complex spectral equivalence for `axisDiffMatrix` on real factor matrices. -/
theorem hasEigenvalue_axisDiffMatrix_complex_iff {m : ℕ} {N : Fin m → ℕ}
    (hN : ∀ b : Fin m, 0 < N b) (a : Fin m) (A : Matrix (Fin (N a)) (Fin (N a)) ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' ((axisDiffMatrix N a A).map Complex.ofReal)) μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ := by
  have hmap : (axisDiffMatrix N a A).map Complex.ofReal =
      axisDiffMatrix N a (A.map Complex.ofReal) :=
    axisDiffMatrix_map N a Complex.ofRealHom A
  rw [hmap]
  exact hasEigenvalue_axisDiffMatrix_iff hN a (A.map Complex.ofReal) μ

/-- Over any field `K` on a non-degenerate grid, `axisDiffMatrix N a A` is invertible iff `A` is
invertible. -/
theorem isUnit_det_axisDiffMatrix_iff {m : ℕ} {N : Fin m → ℕ} (hN : ∀ b : Fin m, 0 < N b)
    (a : Fin m) {K : Type*} [Field K] (A : Matrix (Fin (N a)) (Fin (N a)) K) :
    IsUnit (axisDiffMatrix N a A).det ↔ IsUnit A.det := by
  rw [isUnit_det_iff_not_hasEigenvalue_zero, isUnit_det_iff_not_hasEigenvalue_zero,
    hasEigenvalue_axisDiffMatrix_iff hN a A 0]

/-- Exact complex spectral equivalence between multidimensional `axisSatDiffLinear σ₀ p a D`
and the 1D regularized operator `satDiffLinear σ₀ (p a) D`. -/
theorem hasEigenvalue_axisSatDiffLinear_iff {m : ℕ} {N : Fin m → ℕ} (hN : ∀ b : Fin m, 0 < N b)
    (σ₀ : ℝ) (p : ∀ b : Fin m, Fin (N b) → ℝ) (a : Fin m)
    (D : Matrix (Fin (N a)) (Fin (N a)) ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' ((axisSatDiffLinear σ₀ p a D).map Complex.ofReal)) μ ↔
      Module.End.HasEigenvalue
        (Matrix.toLin' ((satDiffLinear σ₀ (p a) D).map Complex.ofReal)) μ := by
  rw [axisSatDiffLinear_map_complex]
  exact hasEigenvalue_axisDiffMatrix_iff hN a ((satDiffLinear σ₀ (p a) D).map Complex.ofReal) μ

/-- Exact real spectral equivalence between `axisSatDiffLinear σ₀ p a D` and
`satDiffLinear σ₀ (p a) D`. -/
theorem hasEigenvalue_axisSatDiffLinear_real_iff {m : ℕ} {N : Fin m → ℕ}
    (hN : ∀ b : Fin m, 0 < N b) (σ₀ : ℝ) (p : ∀ b : Fin m, Fin (N b) → ℝ) (a : Fin m)
    (D : Matrix (Fin (N a)) (Fin (N a)) ℝ) (μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (axisSatDiffLinear σ₀ p a D)) μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' (satDiffLinear σ₀ (p a) D)) μ := by
  rw [axisSatDiffLinear_eq_axisDiffMatrix]
  exact hasEigenvalue_axisDiffMatrix_iff hN a (satDiffLinear σ₀ (p a) D) μ

/-- **Multidimensional spectral non-negativity for SAT-regularized SBP operators**: for any
non-degenerate grid (`∀ b, 0 < N b`), `2 ≤ N a`, `2⁻¹ ≤ σ₀`, positive 1D weights `p a`, and
1D SBP identity along axis `a`, every complex eigenvalue `μ` of `axisSatDiffLinear σ₀ p a D`
satisfies `0 ≤ μ.re`. -/
theorem axisSatDiffLinear_eigenvalue_re_nonneg {m : ℕ} {N : Fin m → ℕ}
    (hN : ∀ b : Fin m, 0 < N b) {a : Fin m} (hNa : 2 ≤ N a) {σ₀ : ℝ} (hσ : 2⁻¹ ≤ σ₀)
    {p : ∀ b : Fin m, Fin (N b) → ℝ} (hp : ∀ i, 0 < p a i)
    {D : Matrix (Fin (N a)) (Fin (N a)) ℝ}
    (hsbp : stiffnessMatrix (p a) D + (stiffnessMatrix (p a) D)ᵀ = sbpBoundaryOp (N a))
    {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((axisSatDiffLinear σ₀ p a D).map Complex.ofReal)) μ) :
    0 ≤ μ.re :=
  satDiffLinear_eigenvalue_re_nonneg hNa hσ hp hsbp
    ((hasEigenvalue_axisSatDiffLinear_iff hN σ₀ p a D μ).mp hμ)

/-- **Strict multidimensional spectral positivity for SAT-regularized `SBP121`**: on any
non-degenerate grid (`∀ b, 0 < N b`), for `0 < Δ`, `2⁻¹ ≤ σ₀`, `2 ≤ N a`, and
`p a = sbp121Weights Δ (N a)`, every complex eigenvalue `μ` of
`axisSatDiffLinear σ₀ p a (sbp121Diff Δ (N a))` satisfies `0 < μ.re` and `μ ≠ 0`. -/
theorem axisSatDiffLinear_sbp121_eigenvalue_re_pos {m : ℕ} {N : Fin m → ℕ}
    (hN : ∀ b : Fin m, 0 < N b) {Δ σ₀ : ℝ} (hΔ : 0 < Δ) (hσ : 2⁻¹ ≤ σ₀) (a : Fin m)
    (hNa : 2 ≤ N a) {p : ∀ b : Fin m, Fin (N b) → ℝ} (hp : p a = sbp121Weights Δ (N a))
    {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((axisSatDiffLinear σ₀ p a (sbp121Diff Δ (N a))).map Complex.ofReal)) μ) :
    0 < μ.re ∧ μ ≠ 0 := by
  have h1d : Module.End.HasEigenvalue (Matrix.toLin'
      ((satDiffLinear σ₀ (sbp121Weights Δ (N a)) (sbp121Diff Δ (N a))).map Complex.ofReal)) μ := by
    rw [← hp]
    exact (hasEigenvalue_axisSatDiffLinear_iff hN σ₀ p a (sbp121Diff Δ (N a)) μ).mp hμ
  have hpos := satDiffLinear_sbp121_eigenvalue_re_pos hΔ hσ hNa h1d
  exact ⟨hpos, fun h0 ↦ by rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos⟩

/-- Multidimensional invertibility (`IsUnit det`) of SAT-regularized `SBP121` along axis `a`. -/
theorem isUnit_det_axisSatDiffLinear_sbp121 {m : ℕ} {N : Fin m → ℕ}
    (hN : ∀ b : Fin m, 0 < N b) {Δ σ₀ : ℝ} (hΔ : Δ ≠ 0) (hσ : σ₀ ≠ 0) (a : Fin m)
    (hNa : 2 ≤ N a) {p : ∀ b : Fin m, Fin (N b) → ℝ} (hp : p a = sbp121Weights Δ (N a)) :
    IsUnit (axisSatDiffLinear σ₀ p a (sbp121Diff Δ (N a))).det := by
  rw [axisSatDiffLinear_eq_axisDiffMatrix, isUnit_det_axisDiffMatrix_iff hN a, hp]
  exact isUnit_det_satDiffLinear_sbp121 hΔ hσ hNa

/-- Multidimensional invertibility (`IsUnit det`) of SAT-regularized `SBP242` along axis `a`. -/
theorem isUnit_det_axisSatDiffLinear_sbp242 {m : ℕ} {N : Fin m → ℕ}
    (hN : ∀ b : Fin m, 0 < N b) {Δ σ₀ : ℝ} (hΔ : Δ ≠ 0) (hσ : σ₀ ≠ 0) (a : Fin m)
    (hNa : 8 ≤ N a) {p : ∀ b : Fin m, Fin (N b) → ℝ} (hp : p a = sbp242Weights Δ (N a)) :
    IsUnit (axisSatDiffLinear σ₀ p a (sbp242Diff Δ (N a))).det := by
  rw [axisSatDiffLinear_eq_axisDiffMatrix, isUnit_det_axisDiffMatrix_iff hN a, hp]
  exact isUnit_det_satDiffLinear_sbp242 hΔ hσ hNa

end MultidimensionalSatSpectrum

/-! ### 3. 1D and Multidimensional SAT Affine Block Spectra -/

section SatAffineSpectrum

/-- `1` is always a real eigenvalue of `satAffineBlockMatrix σ₀ p D uBnd`. -/
theorem hasEigenvalue_satAffineBlockMatrix_one_real {N : ℕ} (σ₀ : ℝ) (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (uBnd : Fin N → ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (satAffineBlockMatrix σ₀ p D uBnd)) 1 := by
  rw [satAffineBlockMatrix_eq_affineBlockMatrix]
  exact hasEigenvalue_affineBlockMatrix_one _ _

/-- `1` is always a complex eigenvalue of `satAffineBlockMatrix σ₀ p D uBnd`. -/
theorem hasEigenvalue_satAffineBlockMatrix_one_complex {N : ℕ} (σ₀ : ℝ) (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (uBnd : Fin N → ℝ) :
    Module.End.HasEigenvalue
      (Matrix.toLin' ((satAffineBlockMatrix σ₀ p D uBnd).map Complex.ofReal)) 1 := by
  rw [satAffineBlockMatrix_eq_affineBlockMatrix]
  change Module.End.HasEigenvalue
    (Matrix.toLin' ((affineBlockMatrix _ _).map Complex.ofRealHom)) 1
  rw [affineBlockMatrix_map]
  exact hasEigenvalue_affineBlockMatrix_one _ _

/-- **Exact 1D SAT affine-block spectrum**: a complex scalar `μ` is an eigenvalue of
`satAffineBlockMatrix σ₀ p D uBnd` iff `μ = 1` or `μ` is an eigenvalue of `satDiffLinear σ₀ p D`.
-/
theorem hasEigenvalue_satAffineBlockMatrix_iff {N : ℕ} (σ₀ : ℝ) (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (uBnd : Fin N → ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' ((satAffineBlockMatrix σ₀ p D uBnd).map Complex.ofReal)) μ ↔
      μ = 1 ∨
        Module.End.HasEigenvalue (Matrix.toLin' ((satDiffLinear σ₀ p D).map Complex.ofReal)) μ := by
  rw [satAffineBlockMatrix_eq_affineBlockMatrix]
  change Module.End.HasEigenvalue
      (Matrix.toLin' ((affineBlockMatrix _ _).map Complex.ofRealHom)) μ ↔ _
  rw [affineBlockMatrix_map]
  exact hasEigenvalue_affineBlockMatrix_iff _ _ μ

/-- **Strict spectral positivity for 1D `SBP121` affine block operators**: for `0 < Δ`,
`2⁻¹ ≤ σ₀`, `2 ≤ N`, every complex eigenvalue `μ` of
`satAffineBlockMatrix σ₀ (sbp121Weights Δ N) (sbp121Diff Δ N) uBnd` satisfies `0 < μ.re` and
`μ ≠ 0`. -/
theorem satAffineBlockMatrix_sbp121_eigenvalue_re_pos {Δ σ₀ : ℝ} (hΔ : 0 < Δ) (hσ : 2⁻¹ ≤ σ₀)
    {N : ℕ} (hN : 2 ≤ N) (uBnd : Fin N → ℝ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin'
      ((satAffineBlockMatrix σ₀ (sbp121Weights Δ N) (sbp121Diff Δ N) uBnd).map Complex.ofReal))
      μ) :
    0 < μ.re ∧ μ ≠ 0 := by
  rcases (hasEigenvalue_satAffineBlockMatrix_iff σ₀ (sbp121Weights Δ N) (sbp121Diff Δ N) uBnd
      μ).mp hμ with rfl | hlin
  · exact ⟨by simp, one_ne_zero⟩
  · have hpos := satDiffLinear_sbp121_eigenvalue_re_pos hΔ hσ hN hlin
    exact ⟨hpos, fun h0 ↦ by rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos⟩

/-- Invertibility (`IsUnit det`) of 1D `SBP121` `satAffineBlockMatrix`. -/
theorem isUnit_det_satAffineBlockMatrix_sbp121 {Δ σ₀ : ℝ} (hΔ : Δ ≠ 0) (hσ : σ₀ ≠ 0)
    {N : ℕ} (hN : 2 ≤ N) (uBnd : Fin N → ℝ) :
    IsUnit (satAffineBlockMatrix σ₀ (sbp121Weights Δ N) (sbp121Diff Δ N) uBnd).det := by
  rw [satAffineBlockMatrix_eq_affineBlockMatrix, isUnit_det_affineBlockMatrix_iff]
  exact isUnit_det_satDiffLinear_sbp121 hΔ hσ hN

/-- Invertibility (`IsUnit det`) of 1D `SBP242` `satAffineBlockMatrix`. -/
theorem isUnit_det_satAffineBlockMatrix_sbp242 {Δ σ₀ : ℝ} (hΔ : Δ ≠ 0) (hσ : σ₀ ≠ 0)
    {N : ℕ} (hN : 8 ≤ N) (uBnd : Fin N → ℝ) :
    IsUnit (satAffineBlockMatrix σ₀ (sbp242Weights Δ N) (sbp242Diff Δ N) uBnd).det := by
  rw [satAffineBlockMatrix_eq_affineBlockMatrix, isUnit_det_affineBlockMatrix_iff]
  exact isUnit_det_satDiffLinear_sbp242 hΔ hσ hN

/-- `1` is always a real eigenvalue of `axisSatAffineBlockMatrix σ₀ p a D fBnd`. -/
theorem hasEigenvalue_axisSatAffineBlockMatrix_one_real {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ)
    (p : ∀ b : Fin m, Fin (N b) → ℝ) (a : Fin m) (D : Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (fBnd : Fin (totVol N) → ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (axisSatAffineBlockMatrix σ₀ p a D fBnd)) 1 := by
  rw [axisSatAffineBlockMatrix_eq_affineBlockMatrix]
  exact hasEigenvalue_affineBlockMatrix_one _ _

/-- `1` is always a complex eigenvalue of `axisSatAffineBlockMatrix σ₀ p a D fBnd`. -/
theorem hasEigenvalue_axisSatAffineBlockMatrix_one_complex {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ)
    (p : ∀ b : Fin m, Fin (N b) → ℝ) (a : Fin m) (D : Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (fBnd : Fin (totVol N) → ℝ) :
    Module.End.HasEigenvalue
      (Matrix.toLin' ((axisSatAffineBlockMatrix σ₀ p a D fBnd).map Complex.ofReal)) 1 := by
  rw [axisSatAffineBlockMatrix_eq_affineBlockMatrix]
  change Module.End.HasEigenvalue
    (Matrix.toLin' ((affineBlockMatrix _ _).map Complex.ofRealHom)) 1
  rw [affineBlockMatrix_map]
  exact hasEigenvalue_affineBlockMatrix_one _ _

/-- **Exact multidimensional SAT affine-block spectrum**: on a non-degenerate grid
(`∀ b, 0 < N b`), a complex scalar `μ` is an eigenvalue of
`axisSatAffineBlockMatrix σ₀ p a D fBnd` iff `μ = 1` or `μ` is an eigenvalue of
`satDiffLinear σ₀ (p a) D`. -/
theorem hasEigenvalue_axisSatAffineBlockMatrix_iff {m : ℕ} {N : Fin m → ℕ}
    (hN : ∀ b : Fin m, 0 < N b) (σ₀ : ℝ) (p : ∀ b : Fin m, Fin (N b) → ℝ) (a : Fin m)
    (D : Matrix (Fin (N a)) (Fin (N a)) ℝ) (fBnd : Fin (totVol N) → ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue
        (Matrix.toLin' ((axisSatAffineBlockMatrix σ₀ p a D fBnd).map Complex.ofReal)) μ ↔
      μ = 1 ∨
        Module.End.HasEigenvalue (Matrix.toLin' ((satDiffLinear σ₀ (p a) D).map Complex.ofReal))
          μ := by
  rw [axisSatAffineBlockMatrix_eq_affineBlockMatrix]
  change Module.End.HasEigenvalue
      (Matrix.toLin' ((affineBlockMatrix _ _).map Complex.ofRealHom)) μ ↔ _
  rw [affineBlockMatrix_map, hasEigenvalue_affineBlockMatrix_iff]
  exact or_congr_right (hasEigenvalue_axisSatDiffLinear_iff hN σ₀ p a D μ)

/-- **Strict spectral positivity for multidimensional `SBP121` affine block operators**: on a
non-degenerate grid (`∀ b, 0 < N b`), for `0 < Δ`, `2⁻¹ ≤ σ₀`, `2 ≤ N a`, and
`p a = sbp121Weights Δ (N a)`, every complex eigenvalue `μ` of
`axisSatAffineBlockMatrix σ₀ p a (sbp121Diff Δ (N a)) fBnd` satisfies `0 < μ.re` and `μ ≠ 0`. -/
theorem axisSatAffineBlockMatrix_sbp121_eigenvalue_re_pos {m : ℕ} {N : Fin m → ℕ}
    (hN : ∀ b : Fin m, 0 < N b) {Δ σ₀ : ℝ} (hΔ : 0 < Δ) (hσ : 2⁻¹ ≤ σ₀) (a : Fin m)
    (hNa : 2 ≤ N a) {p : ∀ b : Fin m, Fin (N b) → ℝ} (hp : p a = sbp121Weights Δ (N a))
    (fBnd : Fin (totVol N) → ℝ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin'
      ((axisSatAffineBlockMatrix σ₀ p a (sbp121Diff Δ (N a)) fBnd).map Complex.ofReal)) μ) :
    0 < μ.re ∧ μ ≠ 0 := by
  rcases (hasEigenvalue_axisSatAffineBlockMatrix_iff hN σ₀ p a (sbp121Diff Δ (N a)) fBnd
      μ).mp hμ with rfl | hlin
  · exact ⟨by simp, one_ne_zero⟩
  · rw [hp] at hlin
    have hpos := satDiffLinear_sbp121_eigenvalue_re_pos hΔ hσ hNa hlin
    exact ⟨hpos, fun h0 ↦ by rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos⟩

/-- Multidimensional invertibility (`IsUnit det`) of `axisSatAffineBlockMatrix` for `SBP121`. -/
theorem isUnit_det_axisSatAffineBlockMatrix_sbp121 {m : ℕ} {N : Fin m → ℕ}
    (hN : ∀ b : Fin m, 0 < N b) {Δ σ₀ : ℝ} (hΔ : Δ ≠ 0) (hσ : σ₀ ≠ 0) (a : Fin m)
    (hNa : 2 ≤ N a) {p : ∀ b : Fin m, Fin (N b) → ℝ} (hp : p a = sbp121Weights Δ (N a))
    (fBnd : Fin (totVol N) → ℝ) :
    IsUnit (axisSatAffineBlockMatrix σ₀ p a (sbp121Diff Δ (N a)) fBnd).det := by
  rw [axisSatAffineBlockMatrix_eq_affineBlockMatrix, isUnit_det_affineBlockMatrix_iff]
  exact isUnit_det_axisSatDiffLinear_sbp121 hN hΔ hσ a hNa hp

/-- Multidimensional invertibility (`IsUnit det`) of `axisSatAffineBlockMatrix` for `SBP242`. -/
theorem isUnit_det_axisSatAffineBlockMatrix_sbp242 {m : ℕ} {N : Fin m → ℕ}
    (hN : ∀ b : Fin m, 0 < N b) {Δ σ₀ : ℝ} (hΔ : Δ ≠ 0) (hσ : σ₀ ≠ 0) (a : Fin m)
    (hNa : 8 ≤ N a) {p : ∀ b : Fin m, Fin (N b) → ℝ} (hp : p a = sbp242Weights Δ (N a))
    (fBnd : Fin (totVol N) → ℝ) :
    IsUnit (axisSatAffineBlockMatrix σ₀ p a (sbp242Diff Δ (N a)) fBnd).det := by
  rw [axisSatAffineBlockMatrix_eq_affineBlockMatrix, isUnit_det_affineBlockMatrix_iff]
  exact isUnit_det_axisSatDiffLinear_sbp242 hN hΔ hσ a hNa hp

end SatAffineSpectrum

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity justification for complexification**: on `N = 2` nodes (`Δ = 1, σ₀ = 1`),
`satDiffLinear 1 (sbp121Weights 1 2) (sbp121Diff 1 2)` has **no real eigenvalues** (its
characteristic polynomial `(μ - 1)^2 + 1` is strictly positive on `ℝ`). -/
theorem sbp121_two_satDiffLinear_no_real_eigenvalues (μ : ℝ) :
    ¬Module.End.HasEigenvalue
      (Matrix.toLin' (satDiffLinear 1 (sbp121Weights 1 2) (sbp121Diff 1 2))) μ := by
  rw [hasEigenvalue_toLin'_iff]
  rintro ⟨v, hv_ne, hv_eq⟩
  have h0 := congrFun hv_eq 0
  have h1 := congrFun hv_eq 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, satDiffLinear_apply, sbp121Diff_apply,
    satPenaltyMatrix_apply, sbp121Weights_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
  norm_num at h0 h1
  have hsq : ((μ - 1) ^ 2 + 1) * v 0 = 0 := by linear_combination -(μ - 1) * h0 - h1
  have hv0 : v 0 = 0 := (mul_eq_zero.mp hsq).resolve_left (by nlinarith [sq_nonneg (μ - 1)])
  have hv1 : v 1 = 0 := by simpa [hv0] using h0
  exact hv_ne (funext fun i ↦ by fin_cases i <;> assumption)

/-- Complex non-vacuity witness: on `N = 2` nodes (`Δ = 1, σ₀ = 1`), `1 + Complex.I` is a genuine
complex eigenvalue of `satDiffLinear` with eigenvector `![1, Complex.I]`. -/
theorem sbp121_two_satDiffLinear_eigenvalue_one_add_I :
    Module.End.HasEigenvalue (Matrix.toLin'
      ((satDiffLinear 1 (sbp121Weights 1 2) (sbp121Diff 1 2)).map Complex.ofReal))
      (1 + Complex.I) := by
  rw [hasEigenvalue_toLin'_iff]
  refine ⟨![1, Complex.I], fun h0 ↦ one_ne_zero (congrFun h0 0), ?_⟩
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, satDiffLinear_apply, sbp121Diff_apply,
      satPenaltyMatrix_apply, sbp121Weights_apply]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, satDiffLinear_apply, sbp121Diff_apply,
      satPenaltyMatrix_apply]
    linear_combination -Complex.I_sq

/-- **Multidimensional non-vacuity witness (no real eigenvalues)**: on a `2 × 2` `SBP121` grid
(`Δ = 1, σ₀ = 1`), `axisSatDiffLinear 1 p a (sbp121Diff 1 (N a))` has no real eigenvalues along
either axis `a : Fin 2`. -/
theorem sbp121_2x2_axisSatDiffLinear_no_real_eigenvalues (a : Fin 2) (μ : ℝ) :
    let N : Fin 2 → ℕ := ![2, 2]
    let p : ∀ b : Fin 2, Fin (N b) → ℝ := fun b ↦ sbp121Weights 1 (N b)
    ¬Module.End.HasEigenvalue
      (Matrix.toLin' (axisSatDiffLinear 1 p a (sbp121Diff 1 (N a)))) μ := by
  intro N p hμ
  have hN : ∀ b : Fin 2, 0 < N b := fun b ↦ by fin_cases b <;> decide
  have h1d := (hasEigenvalue_axisSatDiffLinear_real_iff hN 1 p a (sbp121Diff 1 (N a)) μ).mp hμ
  fin_cases a
  · exact sbp121_two_satDiffLinear_no_real_eigenvalues μ h1d
  · exact sbp121_two_satDiffLinear_no_real_eigenvalues μ h1d

/-- **Joint multidimensional affine-block spectral witness**: on a `2 × 2` `SBP121` grid
(`Δ = 1, σ₀ = 1`) with non-constant boundary data `fBnd := ![1, 2, 3, 4]`, for every axis
`a : Fin 2`:
1. `1` is a real and complex eigenvalue of `axisSatAffineBlockMatrix`.
2. `1 + Complex.I` is a genuine complex eigenvalue (with `(1 + Complex.I).re = 1 > 0`).
3. Every complex eigenvalue of `axisSatAffineBlockMatrix` has `0 < μ.re` and `μ ≠ 0`, and
   `axisSatAffineBlockMatrix` is invertible (`IsUnit det`). -/
theorem sbp121_2x2_axisSatAffineBlockMatrix_spectrum_witness (a : Fin 2) :
    let N : Fin 2 → ℕ := ![2, 2]
    let p : ∀ b : Fin 2, Fin (N b) → ℝ := fun b ↦ sbp121Weights 1 (N b)
    let fBnd : Fin (totVol N) → ℝ := ![1, 2, 3, 4]
    let M := axisSatAffineBlockMatrix 1 p a (sbp121Diff 1 (N a)) fBnd
    Module.End.HasEigenvalue (Matrix.toLin' M) 1 ∧
      Module.End.HasEigenvalue (Matrix.toLin' (M.map Complex.ofReal)) 1 ∧
      Module.End.HasEigenvalue (Matrix.toLin' (M.map Complex.ofReal)) (1 + Complex.I) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (M.map Complex.ofReal)) μ →
        0 < μ.re ∧ μ ≠ 0) ∧
      IsUnit M.det := by
  intro N p fBnd M
  have hN : ∀ b : Fin 2, 0 < N b := fun b ↦ by fin_cases b <;> decide
  have hNa : 2 ≤ N a := by fin_cases a <;> decide
  refine ⟨hasEigenvalue_axisSatAffineBlockMatrix_one_real 1 p a _ fBnd,
    hasEigenvalue_axisSatAffineBlockMatrix_one_complex 1 p a _ fBnd, ?_, ?_, ?_⟩
  · rw [hasEigenvalue_axisSatAffineBlockMatrix_iff hN 1 p a _ fBnd (1 + Complex.I)]
    right
    fin_cases a <;> exact sbp121_two_satDiffLinear_eigenvalue_one_add_I
  · intro μ hμ
    exact axisSatAffineBlockMatrix_sbp121_eigenvalue_re_pos hN one_pos (by norm_num) a hNa rfl
      fBnd hμ
  · exact isUnit_det_axisSatAffineBlockMatrix_sbp121 hN one_ne_zero one_ne_zero a hNa rfl fBnd

/-- **Sharpness witness for `σ₀ ≠ 0`**: when `σ₀ = 0`, `axisSatAffineBlockMatrix` on a `2 × 2`
`SBP121` grid still admits the zero eigenvalue `0` (`Fin.snoc 1 0` is annihilated). -/
theorem axisSatAffineBlockMatrix_sigma_zero_eigenvalue_zero_witness :
    let N : Fin 2 → ℕ := ![2, 2]
    let p : ∀ b : Fin 2, Fin (N b) → ℝ := fun b ↦ sbp121Weights 1 (N b)
    let fBnd : Fin (totVol N) → ℝ := ![1, 2, 3, 4]
    Module.End.HasEigenvalue
      (Matrix.toLin' (axisSatAffineBlockMatrix 0 p 0 (sbp121Diff 1 (N 0)) fBnd)) 0 := by
  intro N p fBnd
  have hN : ∀ b : Fin 2, 0 < N b := fun b ↦ by fin_cases b <;> decide
  rw [axisSatAffineBlockMatrix_eq_affineBlockMatrix, hasEigenvalue_affineBlockMatrix_iff]
  right
  rw [hasEigenvalue_axisSatDiffLinear_real_iff hN 0 p 0 (sbp121Diff 1 (N 0)) 0,
    hasEigenvalue_toLin'_iff]
  refine ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, hN 0⟩), ?_⟩
  have hpen0 : satPenaltyMatrix (0 : ℝ) (p 0) = 0 := by
    ext i j; simp [satPenaltyMatrix_apply]
  rw [satDiffLinear_def, hpen0, add_zero, zero_smul]
  exact sbp121Diff_mulVec_one 1 (show 2 ≤ N 0 from by decide)

end Witnesses

end NumericalAnalysis.SummationByParts
