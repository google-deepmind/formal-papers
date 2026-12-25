module

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Saddle-Point Spectral Convergence, Polynomial GMRES Termination, and Complex Rayleigh Quotients

This module develops reusable spectral and Krylov convergence primitives for real saddle-point
preconditioners and stationary iterations:

1. **Real-to-complex stationary splitting convergence bridge**: lifting `IsUnit`, matrix inverses,
   `Matrix.IsMatrixSplitting`, `Matrix.splittingIterMatrix`, and `Matrix.splittingStep` from `ℝ`
   to `ℂ` via `Complex.ofReal`, characterizing `spectralRadius ℂ T < 1` via complex eigenvalues,
   and establishing global convergence of real stationary splittings via the complexified spectral
   radius or generalized eigenvalues `N *ᵥ v = μ • (M *ᵥ v)`, together with
   `|1 - α⁻¹| < 1 ↔ 1 / 2 < α`.
2. **Polynomial-annihilation GMRES exact termination and unipotent minimal polynomials**: exact
   termination of `Matrix.gmresIterate` whenever a polynomial `p` with `p(0) ≠ 0` and
   `p.natDegree ≤ k` annihilates `A`, specialization to `minpoly`, sharp degree characterization
   `(minpoly K A).natDegree = 2` for non-identity unipotent matrices satisfying `(A - 1) ^ 2 = 0`,
   guaranteed `2`-step GMRES termination, and a `Fin 2` Jordan-block witness.
3. **Complex Hermitian quadratic forms and Rayleigh quotients for real symmetric matrices**:
   `Matrix.complexNormSq`, `Matrix.complexQuadForm`, and `Matrix.complexRayleighQuotient` with
   real/imaginary decompositions, `PosDef`/`PosSemidef` sign inheritance, two-sided spectral
   enclosures via `Matrix.IsSymm.minEigenvalue` and `Matrix.IsSymm.maxEigenvalue`, and a concrete
   `Fin 2` witness.

## Main declarations

- `PaperLib.NumericalAnalysis.SaddlePoint.isUnit_map_ofReal_iff`, `Matrix.inv_map_ofReal`,
  `Matrix.isMatrixSplitting_map_ofReal`,
  `Matrix.splittingIterMatrix_map_ofReal`, `Matrix.splittingStep_map_ofReal`,
  `Matrix.spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one`,
  `Matrix.forall_tendsto_splittingStep_iterate_real_iff_spectralRadius_lt_one`,
  `Matrix.forall_tendsto_splittingStep_iterate_real_iff_forall_genEigenvalue_norm_lt_one`,
  `Matrix.abs_one_sub_inv_lt_one_iff`.
- `Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_aeval_eq_zero`,
  `Matrix.gmresIterate_eq_inv_toEuclideanLin_of_aeval_eq_zero`,
  `Matrix.minpoly_eval_zero_ne_zero_of_isUnit`,
  `Matrix.gmresIterate_eq_inv_toEuclideanLin_of_minpoly_natDegree_le`,
  `Matrix.minpoly_natDegree_le_two_of_sub_one_sq_eq_zero`,
  `Matrix.minpoly_natDegree_eq_two_of_sub_one_sq_eq_zero_of_ne_one`,
  `Matrix.minpoly_natDegree_one`,
  `Matrix.gmresIterate_two_eq_inv_of_sub_one_sq_eq_zero`,
  `Matrix.exists_unipotent_gmres_two_step_fin_two`.
- `Matrix.complexNormSq`, `Matrix.complexQuadForm`, `Matrix.complexRayleighQuotient`,
  `Matrix.complexNormSq_nonneg`, `Matrix.complexNormSq_eq_zero_iff`,
  `Matrix.complexNormSq_pos_iff`, `Matrix.star_dotProduct_self_eq_ofReal_complexNormSq`,
  `Matrix.complexNormSq_eq_re_im_sum`, `Matrix.IsSymm.complexQuadForm_eq_re_im_sum`,
  `Matrix.IsSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal`,
  `Matrix.PosDef.complexQuadForm_pos`, `Matrix.PosSemidef.complexQuadForm_nonneg`,
  `Matrix.IsSymm.minEigenvalue_mul_complexNormSq_le_complexQuadForm`,
  `Matrix.IsSymm.complexQuadForm_le_maxEigenvalue_mul_complexNormSq`,
  `Matrix.IsSymm.complexRayleighQuotient_mem_Icc`,
  `Matrix.PosDef.complexRayleighQuotient_pos`,
  `Matrix.exists_complexRayleighQuotient_fin_two`.

## References

* Susanne Bradley, Chen Greif, *Classification of Double Saddle-Point Systems*, arXiv:2605.14157
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Polynomial
open scoped NNReal ENNReal Topology

namespace Matrix

/-! ### Real-to-complex stationary splitting convergence bridge -/

section RealComplexFintype
open scoped Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I]

private lemma map_ofReal_mulVec (A : Matrix I I ℝ) (x : I → ℝ) :
    (A.map Complex.ofReal) *ᵥ (Complex.ofReal ∘ x) = Complex.ofReal ∘ (A *ᵥ x) := by
  ext i; exact (Complex.ofRealHom.map_mulVec A x i).symm

/-- A complex square matrix `T : Matrix I I ℂ` has spectral radius strictly less than `1` if and
only if every complex eigenvalue `μ` of `T` satisfies `‖μ‖ < 1`. -/
theorem spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one {T : Matrix I I ℂ} :
    spectralRadius ℂ T < 1 ↔
      ∀ (μ : ℂ) (v : I → ℂ), v ≠ 0 → T *ᵥ v = μ • v → ‖μ‖ < 1 := by
  classical
  refine ⟨fun hrho μ v hv hTv ↦ ?_, fun heig ↦ ?_⟩
  · have hμ_mem : μ ∈ spectrum ℂ T :=
      mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hTv⟩
    have hle : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ T := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂
        (f := fun k (_ : k ∈ spectrum ℂ T) ↦ (‖k‖₊ : ℝ≥0∞)) μ hμ_mem
    exact_mod_cast hle.trans_lt hrho
  · rcases isEmpty_or_nonempty I with hEmpty | hNonempty
    · simp [spectralRadius_of_subsingleton]
    · have hdeg : T.charpoly.degree ≠ 0 := by
        rw [degree_eq_natDegree (charpoly_monic T).ne_zero, charpoly_natDegree_eq_dim]
        exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      obtain ⟨μ₁, hμ₁⟩ := (IsAlgClosed.splits T.charpoly).exists_eval_eq_zero hdeg
      have hne : (spectrum ℂ T).Nonempty :=
        ⟨μ₁, mem_spectrum_iff_isRoot_charpoly.mpr hμ₁⟩
      obtain ⟨μ₀, hμ₀_mem, hμ₀_eq⟩ :=
        exists_eNorm_spectrum_eq_spectralRadius_of_nonempty hne
      obtain ⟨v, hv, hTv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ₀_mem
      rw [← hμ₀_eq, eNorm_eq_nnNorm]
      exact_mod_cast heig μ₀ v hv hTv

end RealComplexFintype

section RealComplexSplitting
variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma map_ofReal_eq_mapMatrix (A : Matrix I I ℝ) :
    A.map Complex.ofReal = Complex.ofRealHom.mapMatrix A := rfl

/-- A real square matrix `A` is a unit if and only if its complexification `A.map Complex.ofReal`
is a unit. -/
theorem _root_.PaperLib.NumericalAnalysis.SaddlePoint.isUnit_map_ofReal_iff {A : Matrix I I ℝ} :
    IsUnit (A.map Complex.ofReal) ↔ IsUnit A := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, isUnit_iff_ne_zero,
    show (A.map Complex.ofReal).det = Complex.ofReal A.det from
      (Complex.ofRealHom.map_det A).symm]
  exact Complex.ofReal_ne_zero

/-- Matrix inversion commutes with complexification `Matrix.map · Complex.ofReal` on units. -/
theorem inv_map_ofReal {A : Matrix I I ℝ} (hA : IsUnit A) :
    (A.map Complex.ofReal)⁻¹ = A⁻¹.map Complex.ofReal := by
  refine Matrix.inv_eq_right_inv ?_
  rw [map_ofReal_eq_mapMatrix, map_ofReal_eq_mapMatrix, ← map_mul,
    mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), map_one]

/-- Complexifying a real nonsingular matrix splitting `A = M - N` yields a complex nonsingular
matrix splitting. -/
theorem isMatrixSplitting_map_ofReal {A M N : Matrix I I ℝ} (h : A.IsMatrixSplitting M N) :
    (A.map Complex.ofReal).IsMatrixSplitting (M.map Complex.ofReal) (N.map Complex.ofReal) := by
  refine isMatrixSplitting_iff.mpr ⟨PaperLib.NumericalAnalysis.SaddlePoint.isUnit_map_ofReal_iff.mpr
    h.isUnit, ?_⟩
  rw [h.eq_sub, map_ofReal_eq_mapMatrix, map_ofReal_eq_mapMatrix, map_ofReal_eq_mapMatrix, map_sub]

/-- For a unit real matrix `M`, the complexified splitting iteration matrix equals the iteration
matrix of the complexified splitting. -/
theorem splittingIterMatrix_map_ofReal {M N : Matrix I I ℝ} (hM : IsUnit M) :
    splittingIterMatrix (M.map Complex.ofReal) (N.map Complex.ofReal) =
      (splittingIterMatrix M N).map Complex.ofReal := by
  rw [splittingIterMatrix_def, splittingIterMatrix_def, inv_map_ofReal hM,
    map_ofReal_eq_mapMatrix, map_ofReal_eq_mapMatrix, map_ofReal_eq_mapMatrix, map_mul]

/-- One real stationary splitting step lifts equivariantly to `ℂ` under `Complex.ofReal`. -/
theorem splittingStep_map_ofReal {M N : Matrix I I ℝ} (hM : IsUnit M) (b x : I → ℝ) :
    Complex.ofReal ∘ splittingStep M N b x =
      splittingStep (M.map Complex.ofReal) (N.map Complex.ofReal)
        (Complex.ofReal ∘ b) (Complex.ofReal ∘ x) := by
  rw [splittingStep_def, splittingStep_def, inv_map_ofReal hM, map_ofReal_mulVec]
  have hadd :
      Complex.ofReal ∘ (N *ᵥ x + b) = Complex.ofReal ∘ (N *ᵥ x) + Complex.ofReal ∘ b := by
    ext i; simp
  rw [← map_ofReal_mulVec, ← hadd]

/-- **Real stationary splitting convergence criterion (spectral-radius form)**: for a nonsingular
real matrix splitting `A = M - N` of a unit matrix `A`, the real stationary iteration converges
to `A⁻¹ *ᵥ b` for every right-hand side `b` and initial guess `x₀` if and only if
`spectralRadius ℂ ((splittingIterMatrix M N).map Complex.ofReal) < 1`. -/
theorem forall_tendsto_splittingStep_iterate_real_iff_spectralRadius_lt_one
    {A M N : Matrix I I ℝ} (hsplit : A.IsMatrixSplitting M N) (hA : IsUnit A) :
    (∀ b x₀ : I → ℝ,
        Tendsto (fun k : ℕ ↦ (splittingStep M N b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b))) ↔
      spectralRadius ℂ ((splittingIterMatrix M N).map Complex.ofReal) < 1 := by
  set G : Matrix I I ℝ := splittingIterMatrix M N
  set GC : Matrix I I ℂ := G.map Complex.ofReal
  have hpow_map : ∀ k : ℕ, GC ^ k = (G ^ k).map Complex.ofReal := fun k ↦
    (Matrix.map_pow G Complex.ofRealHom k).symm
  have hreal_iff :
      (∀ b x₀ : I → ℝ,
        Tendsto (fun k : ℕ ↦ (splittingStep M N b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b))) ↔
      ∀ v : I → ℝ, Tendsto (fun k : ℕ ↦ (G ^ k) *ᵥ v) atTop (nhds 0) := by
    refine ⟨fun hconv v ↦ ?_, fun hpow b x₀ ↦ ?_⟩
    · have h0 := hconv 0 v; simp only [mulVec_zero] at h0
      have herr : ∀ k : ℕ, (splittingStep M N 0)^[k] v = (G ^ k) *ᵥ v := fun k ↦ by
        simpa [G] using splittingStep_iterate_sub_inv_mulVec hsplit hA 0 v k
      simpa [herr] using h0
    · rw [← tendsto_sub_nhds_zero_iff]
      simp_rw [splittingStep_iterate_sub_inv_mulVec hsplit hA b x₀]
      exact hpow (x₀ - A⁻¹ *ᵥ b)
  rw [hreal_iff, ← forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one GC]
  refine ⟨fun hreal w ↦ ?_, fun hcomplex v ↦ ?_⟩
  · let u : I → ℝ := fun i ↦ (w i).re; let v : I → ℝ := fun i ↦ (w i).im
    have hw : w = (Complex.ofReal ∘ u) + Complex.I • (Complex.ofReal ∘ v) := by
      funext i; apply Complex.ext <;> simp [u, v]
    have hlift : ∀ y : I → ℝ,
        Tendsto (fun k : ℕ ↦ Complex.ofReal ∘ ((G ^ k) *ᵥ y)) atTop (nhds 0) := fun y ↦ by
      rw [tendsto_pi_nhds]; intro i
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
        (((continuous_apply i).tendsto 0).comp (hreal y))
    have hfun : (fun k : ℕ ↦ (GC ^ k) *ᵥ w) = fun k ↦
        Complex.ofReal ∘ ((G ^ k) *ᵥ u) +
          Complex.I • (Complex.ofReal ∘ ((G ^ k) *ᵥ v)) := by
      ext k i
      rw [hw, mulVec_add, mulVec_smul, hpow_map k, map_ofReal_mulVec, map_ofReal_mulVec]
    rw [hfun]; simpa using (hlift u).add ((hlift v).const_smul Complex.I)
  · rw [tendsto_pi_nhds]; intro i
    have hre : Tendsto (fun k : ℕ ↦ (((GC ^ k) *ᵥ (Complex.ofReal ∘ v)) i).re)
        atTop (nhds 0) := by
      simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp
        (((continuous_apply i).tendsto 0).comp (hcomplex (Complex.ofReal ∘ v)))
    have hre_eq : (fun k : ℕ ↦ (((GC ^ k) *ᵥ (Complex.ofReal ∘ v)) i).re) =
        fun k ↦ ((G ^ k) *ᵥ v) i := funext fun k ↦ by rw [hpow_map k, map_ofReal_mulVec]; rfl
    rwa [hre_eq] at hre

/-- **Real stationary splitting convergence criterion (generalized-eigenvalue form)**: for a
nonsingular real splitting `A = M - N` of a unit matrix `A`, the real stationary iteration
converges to `A⁻¹ *ᵥ b` for all `b, x₀ : I → ℝ` if and only if every complex generalized
eigenvalue `μ` of `(N, M)` satisfies `‖μ‖ < 1`. -/
theorem forall_tendsto_splittingStep_iterate_real_iff_forall_genEigenvalue_norm_lt_one
    {A M N : Matrix I I ℝ} (hsplit : A.IsMatrixSplitting M N) (hA : IsUnit A) :
    (∀ b x₀ : I → ℝ,
        Tendsto (fun k : ℕ ↦ (splittingStep M N b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b))) ↔
      ∀ (μ : ℂ) (v : I → ℂ), v ≠ 0 →
        (N.map Complex.ofReal) *ᵥ v = μ • ((M.map Complex.ofReal) *ᵥ v) →
          ‖μ‖ < 1 := by
  rw [forall_tendsto_splittingStep_iterate_real_iff_spectralRadius_lt_one hsplit hA,
    ← splittingIterMatrix_map_ofReal hsplit.isUnit,
    spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
  have
    hMC
    : IsUnit
    (M.map Complex.ofReal) := PaperLib.NumericalAnalysis.SaddlePoint.isUnit_map_ofReal_iff.mpr
    hsplit.isUnit
  have hdet : IsUnit (M.map Complex.ofReal).det :=
    (M.map Complex.ofReal).isUnit_iff_isUnit_det.mp hMC
  refine forall₃_congr fun μ v _ ↦ imp_congr_left ?_
  rw [splittingIterMatrix_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := congr_arg ((M.map Complex.ofReal) *ᵥ ·) h
    rwa [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul,
      mulVec_smul] at hmul
  · have hmul := congr_arg ((M.map Complex.ofReal)⁻¹ *ᵥ ·) h
    rwa [mulVec_mulVec, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] at hmul

end RealComplexSplitting

/-- Scalar relaxation convergence criterion: for `α > 0`, `|1 - α⁻¹| < 1` if and only if
`1 / 2 < α`. -/
theorem abs_one_sub_inv_lt_one_iff {α : ℝ} (hα : 0 < α) :
    |1 - α⁻¹| < 1 ↔ (1 : ℝ) / 2 < α := by
  rw [abs_lt]
  refine ⟨fun ⟨hlo, _⟩ ↦ ?_, fun hhalf ↦ ?_⟩
  · have hmul := mul_lt_mul_of_pos_right (show α⁻¹ < 2 by linarith) hα
    rw [inv_mul_cancel₀ hα.ne'] at hmul
    linarith
  · have hinv_pos : 0 < α⁻¹ := inv_pos.mpr hα
    have hinv_lt : α⁻¹ < 2 := (inv_lt_iff_one_lt_mul₀ hα).mpr (by linarith)
    exact ⟨by linarith, by linarith⟩

/-! ### Polynomial-annihilation GMRES exact termination and unipotent minimal polynomials -/

section PolynomialGMRES

section RCLikeGMRES
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma inv_toEuclideanLin_left_cancel {A : Matrix I I 𝕜} (hA : IsUnit A)
    (v : EuclideanSpace 𝕜 I) : A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, nonsing_inv_mul A hdet,
    toLpLin_one, LinearMap.id_apply]

/-- **Polynomial-annihilation GMRES residual vanishing**: if `A` is invertible and a polynomial
`p` of degree at most `k` with `p(0) ≠ 0` satisfies `p(A) = 0`, then the `k`-th GMRES iterate has
zero residual for every right-hand side `b` and initial guess `x₀`. -/
theorem sub_toEuclideanLin_gmresIterate_eq_zero_of_aeval_eq_zero {A : Matrix I I 𝕜}
    (hA : IsUnit A) {p : 𝕜[X]} {k : ℕ} (hdeg : p.natDegree ≤ k) (hp0 : p.eval 0 ≠ 0)
    (hann : aeval A p = 0) (b x₀ : EuclideanSpace 𝕜 I) :
    b - A.toEuclideanLin (A.gmresIterate b x₀ k) = 0 := by
  let q : 𝕜[X] := C (p.eval 0)⁻¹ * p
  have hq_mem : q ∈ Polynomial.residualPolySet 𝕜 k :=
    Polynomial.mem_residualPolySet_iff.mpr
      ⟨Polynomial.mem_degreeLE.mpr
          (degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans hdeg)),
        by simp [q, inv_mul_cancel₀ hp0]⟩
  have hq_ann : aeval A q = 0 := by simp [q, hann]
  have hle : ‖b - A.toEuclideanLin (A.gmresIterate b x₀ k)‖ ≤
      ‖(aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) q)
        (b - A.toEuclideanLin x₀)‖ :=
    (isLeast_residualPolySet_norm_sub_gmresIterate hA b x₀ k).2 ⟨q, hq_mem, rfl⟩
  rw [aeval_toEuclideanLin_eq, hq_ann, map_zero, LinearMap.zero_apply, norm_zero] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- **Polynomial-annihilation GMRES exact solution theorem**: if `A` is invertible and `p(A) = 0`
with `p.natDegree ≤ k` and `p(0) ≠ 0`, then `A.gmresIterate b x₀ k` equals
`A⁻¹.toEuclideanLin b`. -/
theorem gmresIterate_eq_inv_toEuclideanLin_of_aeval_eq_zero {A : Matrix I I 𝕜} (hA : IsUnit A)
    {p : 𝕜[X]} {k : ℕ} (hdeg : p.natDegree ≤ k) (hp0 : p.eval 0 ≠ 0) (hann : aeval A p = 0)
    (b x₀ : EuclideanSpace 𝕜 I) :
    A.gmresIterate b x₀ k = A⁻¹.toEuclideanLin b := by
  have hres := sub_toEuclideanLin_gmresIterate_eq_zero_of_aeval_eq_zero hA hdeg hp0 hann b x₀
  have hAx : A.toEuclideanLin (A.gmresIterate b x₀ k) = b := (sub_eq_zero.mp hres).symm
  calc
    A.gmresIterate b x₀ k = A⁻¹.toEuclideanLin (A.toEuclideanLin (A.gmresIterate b x₀ k)) :=
      (inv_toEuclideanLin_left_cancel hA _).symm
    _ = A⁻¹.toEuclideanLin b := by rw [hAx]

end RCLikeGMRES

section FieldMinpoly
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

/-- For an invertible square matrix `A` over a field `K`, the minimal polynomial of `A` has
nonzero constant term `(minpoly K A).eval 0 ≠ 0`. -/
theorem minpoly_eval_zero_ne_zero_of_isUnit {A : Matrix I I K} (hA : IsUnit A) :
    (minpoly K A).eval 0 ≠ 0 := by
  have hint : IsIntegral K A := IsIntegral.of_finite K A
  intro h0
  obtain ⟨q, hq⟩ : X ∣ minpoly K A := by simpa using Polynomial.dvd_iff_isRoot.mpr h0
  have hq_ne : q ≠ 0 := fun hq0 ↦ minpoly.ne_zero hint (by rw [hq, hq0, mul_zero])
  have hAq : A * aeval A q = 0 := by
    have haeval : aeval A (minpoly K A) = 0 := minpoly.aeval K A
    rwa [hq, map_mul, aeval_X] at haeval
  have hq_ann : aeval A q = 0 := by
    have hmul := congr_arg (A⁻¹ * ·) hAq
    rwa [← Matrix.mul_assoc, nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA), Matrix.one_mul,
      Matrix.mul_zero] at hmul
  have hdeg_le : (minpoly K A).degree ≤ q.degree := minpoly.degree_le_of_ne_zero K A hq_ne hq_ann
  have hdeg_lt : q.degree < (minpoly K A).degree := by
    rw [hq, degree_mul, degree_X, degree_eq_natDegree hq_ne]
    exact_mod_cast Nat.lt_add_of_pos_left (n := q.natDegree) Nat.one_pos
  exact not_lt_of_ge hdeg_le hdeg_lt

/-- If a square matrix `A` over a field `K` satisfies `(A - 1) ^ 2 = 0`, then its minimal
polynomial has degree at most `2`. -/
theorem minpoly_natDegree_le_two_of_sub_one_sq_eq_zero {A : Matrix I I K}
    (h : (A - 1) ^ 2 = 0) : (minpoly K A).natDegree ≤ 2 := by
  have hdeg : (minpoly K A).degree ≤ ((X - 1 : K[X]) ^ 2).degree :=
    minpoly.degree_le_of_ne_zero K A (pow_ne_zero 2 (X_sub_C_ne_zero 1)) (by simpa using h)
  have hnat : ((X - 1 : K[X]) ^ 2).natDegree = 2 := by
    rw [natDegree_pow, show (X - 1 : K[X]) = X - C 1 by simp, natDegree_X_sub_C, mul_one]
  exact (natDegree_le_natDegree hdeg).trans_eq hnat

/-- If a square matrix `A ≠ 1` over a field `K` satisfies `(A - 1) ^ 2 = 0`, then its minimal
polynomial has degree exactly `2`. -/
theorem minpoly_natDegree_eq_two_of_sub_one_sq_eq_zero_of_ne_one {A : Matrix I I K}
    (h : (A - 1) ^ 2 = 0) (hne : A ≠ 1) : (minpoly K A).natDegree = 2 := by
  have hnt : Nontrivial (Matrix I I K) := ⟨⟨A, 1, hne⟩⟩
  refine le_antisymm (minpoly_natDegree_le_two_of_sub_one_sq_eq_zero h) ?_
  rw [minpoly.two_le_natDegree_iff (IsIntegral.of_finite K A)]
  rintro ⟨c, hc⟩
  have hAc : A = c • (1 : Matrix I I K) := by
    simpa [Algebra.algebraMap_eq_smul_one] using hc.symm
  have hsq : ((c - 1) ^ 2) • (1 : Matrix I I K) = 0 := by
    rwa [show A - 1 = (c - 1) • (1 : Matrix I I K) by rw [hAc, sub_smul, one_smul],
      smul_pow, one_pow] at h
  have hcoeff : (c - 1) ^ 2 = 0 := by
    by_contra hnz
    have hmul := congr_arg (((c - 1) ^ 2)⁻¹ • ·) hsq
    rw [smul_smul, inv_mul_cancel₀ hnz, one_smul, smul_zero] at hmul
    exact one_ne_zero hmul
  exact hne (by rw [hAc, sub_eq_zero.mp (sq_eq_zero_iff.mp hcoeff), one_smul])

/-- Over a field `K` and a nonempty finite index type `I`, the identity matrix has minimal
polynomial of degree `1`. -/
theorem minpoly_natDegree_one [Nonempty I] :
    (minpoly K (1 : Matrix I I K)).natDegree = 1 := by
  rw [minpoly.one, show (X - 1 : K[X]) = X - C 1 by simp, natDegree_X_sub_C]

end FieldMinpoly

section MinimalPolyGMRES
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- **Minimal-polynomial GMRES termination**: if `A` is invertible and
`(minpoly 𝕜 A).natDegree ≤ k`, then GMRES terminates at step `k` with zero residual and exact
solution `A⁻¹.toEuclideanLin b`. -/
theorem gmresIterate_eq_inv_toEuclideanLin_of_minpoly_natDegree_le {A : Matrix I I 𝕜}
    (hA : IsUnit A) {k : ℕ} (hk : (minpoly 𝕜 A).natDegree ≤ k)
    (b x₀ : EuclideanSpace 𝕜 I) :
    b - A.toEuclideanLin (A.gmresIterate b x₀ k) = 0 ∧
      A.gmresIterate b x₀ k = A⁻¹.toEuclideanLin b :=
  ⟨sub_toEuclideanLin_gmresIterate_eq_zero_of_aeval_eq_zero hA hk
      (minpoly_eval_zero_ne_zero_of_isUnit hA) (minpoly.aeval 𝕜 A) b x₀,
    gmresIterate_eq_inv_toEuclideanLin_of_aeval_eq_zero hA hk
      (minpoly_eval_zero_ne_zero_of_isUnit hA) (minpoly.aeval 𝕜 A) b x₀⟩

/-- **Unipotent `2`-step GMRES termination**: if `A` is invertible and `(A - 1) ^ 2 = 0`, then
GMRES converges to the exact solution `A⁻¹.toEuclideanLin b` in at most `2` iterations. -/
theorem gmresIterate_two_eq_inv_of_sub_one_sq_eq_zero {A : Matrix I I 𝕜} (hA : IsUnit A)
    (h : (A - 1) ^ 2 = 0) (b x₀ : EuclideanSpace 𝕜 I) :
    b - A.toEuclideanLin (A.gmresIterate b x₀ 2) = 0 ∧
      A.gmresIterate b x₀ 2 = A⁻¹.toEuclideanLin b :=
  gmresIterate_eq_inv_toEuclideanLin_of_minpoly_natDegree_le hA
    (minpoly_natDegree_le_two_of_sub_one_sq_eq_zero h) b x₀

/-- **Concrete `Fin 2` witness for exact `2`-step unipotent GMRES termination**: for the Jordan
block `A = Matrix.of ![![1, 1], ![0, 1]]` and `b = (0, 1)`, `(A - 1) ^ 2 = 0`, `A ≠ 1`,
`(minpoly ℝ A).natDegree = 2`, the `1`-step GMRES residual is strictly nonzero, and the `2`-nd
GMRES iterate attains the exact solution `A⁻¹ b`. -/
theorem exists_unipotent_gmres_two_step_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    IsUnit A ∧ (A - 1) ^ 2 = 0 ∧ A ≠ 1 ∧ (minpoly ℝ A).natDegree = 2 ∧
      b - A.toEuclideanLin (A.gmresIterate b 0 1) ≠ 0 ∧
      A.gmresIterate b 0 2 = A⁻¹.toEuclideanLin b := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  set b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hA : IsUnit A := A.isUnit_iff_isUnit_det.mpr (by
    rw [Matrix.det_fin_two]; simp [A])
  have hsq : (A - 1) ^ 2 = 0 := by
    rw [sq]; ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hne : A ≠ 1 := fun h1 ↦ by
    have h01 := congr_fun (congr_fun h1 0) 1; simp [A] at h01
  have hr1 : b - A.toEuclideanLin (A.gmresIterate b 0 1) ≠ 0 := by
    have hmem := gmresIterate_sub_mem_krylovSubspace hA b 0 1
    rw [sub_zero, map_zero, sub_zero, Module.End.krylovSubspace_one] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    intro hzero
    have hAx : A.toEuclideanLin (c • b) = b := by
      rw [hc]; exact (sub_eq_zero.mp hzero).symm
    have hcoord0 := congr_fun (congr_arg WithLp.ofLp hAx) 0
    have hcoord1 := congr_fun (congr_arg WithLp.ofLp hAx) 1
    simp [A, b, toLpLin_apply] at hcoord0 hcoord1
    linarith
  exact ⟨hA, hsq, hne, minpoly_natDegree_eq_two_of_sub_one_sq_eq_zero_of_ne_one hsq hne, hr1,
    (gmresIterate_two_eq_inv_of_sub_one_sq_eq_zero hA hsq b 0).2⟩
end MinimalPolyGMRES
end PolynomialGMRES

/-! ### Complex Hermitian quadratic forms and Rayleigh quotients for real symmetric matrices -/

section ComplexRayleigh
variable {I : Type*} [Fintype I]

/-- The squared Euclidean norm `∑ i, Complex.normSq (x i)` of a complex vector `x : I → ℂ`. -/
def complexNormSq (x : I → ℂ) : ℝ := ∑ i : I, Complex.normSq (x i)

/-- Definitional expansion of `Matrix.complexNormSq`. -/
theorem complexNormSq_def (x : I → ℂ) :
    complexNormSq x = ∑ i : I, Complex.normSq (x i) := by rfl

/-- The squared complex Euclidean norm of the zero vector is `0`. -/
@[simp, grind =] theorem complexNormSq_zero : complexNormSq (0 : I → ℂ) = 0 := by
  simp [complexNormSq_def]

/-- The squared complex Euclidean norm `Matrix.complexNormSq x` is nonnegative. -/
theorem complexNormSq_nonneg (x : I → ℂ) : 0 ≤ complexNormSq x :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- `Matrix.complexNormSq x = 0` if and only if `x = 0`. -/
theorem complexNormSq_eq_zero_iff {x : I → ℂ} : complexNormSq x = 0 ↔ x = 0 := by
  rw [complexNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)]
  simp [funext_iff]

/-- `0 < Matrix.complexNormSq x` if and only if `x ≠ 0`. -/
theorem complexNormSq_pos_iff {x : I → ℂ} : 0 < complexNormSq x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun ⟨_, hne⟩ hx ↦ hne (complexNormSq_eq_zero_iff.mpr hx).symm,
    fun hx ↦ ⟨complexNormSq_nonneg x, Ne.symm (mt complexNormSq_eq_zero_iff.mp hx)⟩⟩

/-- Complex Hermitian inner product of `x` with itself equals `(complexNormSq x : ℂ)`. -/
theorem star_dotProduct_self_eq_ofReal_complexNormSq (x : I → ℂ) :
    star x ⬝ᵥ x = (complexNormSq x : ℂ) := by
  rw [dotProduct, complexNormSq_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [Complex.star_def] using (Complex.normSq_eq_conj_mul_self (z := x i)).symm

/-- Decomposition of `Matrix.complexNormSq x` into the real and imaginary dot products. -/
theorem complexNormSq_eq_re_im_sum (x : I → ℂ) :
    complexNormSq x =
      (fun i ↦ (x i).re) ⬝ᵥ (fun i ↦ (x i).re) +
        (fun i ↦ (x i).im) ⬝ᵥ (fun i ↦ (x i).im) := by
  rw [complexNormSq_def, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Complex.normSq_apply (x i)

/-- The real part of `star x ⬝ᵥ ((M.map Complex.ofReal) *ᵥ x)` for a real matrix `M`. -/
def complexQuadForm (M : Matrix I I ℝ) (x : I → ℂ) : ℝ :=
  Complex.re (star x ⬝ᵥ ((M.map Complex.ofReal) *ᵥ x))

/-- Definitional expansion of `Matrix.complexQuadForm`. -/
theorem complexQuadForm_def (M : Matrix I I ℝ) (x : I → ℂ) :
    complexQuadForm M x = Complex.re (star x ⬝ᵥ ((M.map Complex.ofReal) *ᵥ x)) := by rfl

/-- Evaluating `Matrix.complexQuadForm` at the zero vector yields `0`. -/
@[simp, grind =] theorem complexQuadForm_zero_vec (M : Matrix I I ℝ) :
    complexQuadForm M 0 = 0 := by simp [complexQuadForm_def]

/-- Evaluating `Matrix.complexQuadForm` for the zero matrix yields `0`. -/
@[simp, grind =] theorem complexQuadForm_zero_matrix (x : I → ℂ) :
    complexQuadForm (0 : Matrix I I ℝ) x = 0 := by simp [complexQuadForm_def]

/-- Evaluating `Matrix.complexQuadForm` at the identity matrix yields `Matrix.complexNormSq x`. -/
@[simp, grind =] theorem complexQuadForm_one [DecidableEq I] (x : I → ℂ) :
    complexQuadForm (1 : Matrix I I ℝ) x = complexNormSq x := by
  rw [complexQuadForm_def, Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one,
    one_mulVec, star_dotProduct_self_eq_ofReal_complexNormSq, Complex.ofReal_re]

private lemma star_dotProduct_map_ofReal_mulVec_decomp (M : Matrix I I ℝ) (x : I → ℂ) :
    let u : I → ℝ := fun i ↦ (x i).re
    let w : I → ℝ := fun i ↦ (x i).im
    star x ⬝ᵥ ((M.map Complex.ofReal) *ᵥ x) =
      ((u ⬝ᵥ (M *ᵥ u) + w ⬝ᵥ (M *ᵥ w) : ℝ) : ℂ) +
        Complex.I * ((u ⬝ᵥ (M *ᵥ w) - w ⬝ᵥ (M *ᵥ u) : ℝ) : ℂ) := by
  intro u w
  have hx : x = (Complex.ofReal ∘ u) + Complex.I • (Complex.ofReal ∘ w) := by
    funext i; apply Complex.ext <;> simp [u, w]
  have hstar : star x = (Complex.ofReal ∘ u) - Complex.I • (Complex.ofReal ∘ w) := by
    funext i; apply Complex.ext <;> simp [u, w]
  have hdot : ∀ a b : I → ℝ,
      (Complex.ofReal ∘ a) ⬝ᵥ (Complex.ofReal ∘ b) = ((a ⬝ᵥ b : ℝ) : ℂ) :=
    fun a b ↦ (Complex.ofRealHom.map_dotProduct a b).symm
  rw [hstar, hx, mulVec_add, mulVec_smul, map_ofReal_mulVec M u, map_ofReal_mulVec M w,
    sub_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, hdot, hdot, hdot, hdot]
  simp only [smul_eq_mul]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  linear_combination -((w ⬝ᵥ (M *ᵥ w) : ℝ) : ℂ) * hI2

/-- For a real symmetric matrix `M`, `Matrix.complexQuadForm M x` splits into the sum of the real
quadratic forms of the real and imaginary parts of `x`. -/
theorem IsSymm.complexQuadForm_eq_re_im_sum {M : Matrix I I ℝ} (hM : M.IsSymm) (x : I → ℂ) :
    let u : I → ℝ := fun i ↦ (x i).re
    let w : I → ℝ := fun i ↦ (x i).im
    complexQuadForm M x = u ⬝ᵥ (M *ᵥ u) + w ⬝ᵥ (M *ᵥ w) := by
  intro u w
  have hcross : u ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (M *ᵥ u) := by
    rw [hM.dotProduct_mulVec_comm, dotProduct_comm]
  rw [complexQuadForm_def, star_dotProduct_map_ofReal_mulVec_decomp M x, hcross, sub_self]
  simp [u, w]

/-- For a real symmetric matrix `M`, the complex Hermitian quadratic form
`star x ⬝ᵥ ((M.map Complex.ofReal) *ᵥ x)` is purely real and equals
`(complexQuadForm M x : ℂ)`. -/
theorem IsSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal {M : Matrix I I ℝ} (hM : M.IsSymm)
    (x : I → ℂ) :
    star x ⬝ᵥ ((M.map Complex.ofReal) *ᵥ x) = (complexQuadForm M x : ℂ) := by
  have hcross :
      (fun i ↦ (x i).re) ⬝ᵥ (M *ᵥ fun i ↦ (x i).im) =
        (fun i ↦ (x i).im) ⬝ᵥ (M *ᵥ fun i ↦ (x i).re) := by
    rw [hM.dotProduct_mulVec_comm, dotProduct_comm]
  rw [hM.complexQuadForm_eq_re_im_sum x, star_dotProduct_map_ofReal_mulVec_decomp M x, hcross,
    sub_self]
  simp

/-- Positive semidefiniteness of a real symmetric matrix `M` implies nonnegativity of
`Matrix.complexQuadForm M x` for every complex vector `x`. -/
theorem PosSemidef.complexQuadForm_nonneg {M : Matrix I I ℝ} (hM : M.PosSemidef) (x : I → ℂ) :
    0 ≤ complexQuadForm M x := by
  rw [hM.isHermitian.isSymm.complexQuadForm_eq_re_im_sum x]
  have hu : 0 ≤ (fun i ↦ (x i).re) ⬝ᵥ (M *ᵥ fun i ↦ (x i).re) := by
    simpa [star_trivial] using hM.dotProduct_mulVec_nonneg (fun i ↦ (x i).re)
  have hw : 0 ≤ (fun i ↦ (x i).im) ⬝ᵥ (M *ᵥ fun i ↦ (x i).im) := by
    simpa [star_trivial] using hM.dotProduct_mulVec_nonneg (fun i ↦ (x i).im)
  exact add_nonneg hu hw

/-- Positive definiteness of a real symmetric matrix `M` implies strict positivity of
`Matrix.complexQuadForm M x` for every nonzero complex vector `x`. -/
theorem PosDef.complexQuadForm_pos {M : Matrix I I ℝ} (hM : M.PosDef) {x : I → ℂ}
    (hx : x ≠ 0) : 0 < complexQuadForm M x := by
  let u : I → ℝ := fun i ↦ (x i).re
  let w : I → ℝ := fun i ↦ (x i).im
  rw [hM.isHermitian.isSymm.complexQuadForm_eq_re_im_sum x]
  have hu_nn : 0 ≤ u ⬝ᵥ (M *ᵥ u) := by
    simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg u
  have hw_nn : 0 ≤ w ⬝ᵥ (M *ᵥ w) := by
    simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg w
  have huw : u ≠ 0 ∨ w ≠ 0 := by
    by_contra hboth; push Not at hboth
    exact hx (funext fun i ↦ Complex.ext (congr_fun hboth.1 i) (congr_fun hboth.2 i))
  rcases huw with hu_ne | hw_ne
  · exact add_pos_of_pos_of_nonneg
      (by simpa [star_trivial] using hM.dotProduct_mulVec_pos hu_ne) hw_nn
  · exact add_pos_of_nonneg_of_pos hu_nn
      (by simpa [star_trivial] using hM.dotProduct_mulVec_pos hw_ne)

/-- Complex Rayleigh lower bound for a real symmetric matrix `M`:
`hM.minEigenvalue * complexNormSq x ≤ complexQuadForm M x`. -/
theorem IsSymm.minEigenvalue_mul_complexNormSq_le_complexQuadForm {M : Matrix I I ℝ}
    (hM : M.IsSymm) (x : I → ℂ) :
    hM.minEigenvalue * complexNormSq x ≤ complexQuadForm M x := by
  rw [complexNormSq_eq_re_im_sum x, hM.complexQuadForm_eq_re_im_sum x, mul_add]
  exact add_le_add (hM.minEigenvalue_mul_dotProduct_le _) (hM.minEigenvalue_mul_dotProduct_le _)

/-- Complex Rayleigh upper bound for a real symmetric matrix `M`:
`complexQuadForm M x ≤ hM.maxEigenvalue * complexNormSq x`. -/
theorem IsSymm.complexQuadForm_le_maxEigenvalue_mul_complexNormSq {M : Matrix I I ℝ}
    (hM : M.IsSymm) (x : I → ℂ) :
    complexQuadForm M x ≤ hM.maxEigenvalue * complexNormSq x := by
  rw [complexNormSq_eq_re_im_sum x, hM.complexQuadForm_eq_re_im_sum x, mul_add]
  exact add_le_add (hM.dotProduct_mulVec_le_maxEigenvalue_mul _)
    (hM.dotProduct_mulVec_le_maxEigenvalue_mul _)

/-- The complex Rayleigh quotient `complexQuadForm M x / complexNormSq x` of a real matrix `M` at
a complex vector `x : I → ℂ`. -/
noncomputable def complexRayleighQuotient (M : Matrix I I ℝ) (x : I → ℂ) : ℝ :=
  complexQuadForm M x / complexNormSq x

/-- Definitional expansion of `Matrix.complexRayleighQuotient`. -/
theorem complexRayleighQuotient_def (M : Matrix I I ℝ) (x : I → ℂ) :
    complexRayleighQuotient M x = complexQuadForm M x / complexNormSq x := by rfl

/-- **Complex Rayleigh-quotient spectral enclosure**: for a real symmetric matrix `M` and any
nonzero complex vector `x`, `complexRayleighQuotient M x` lies in
`Set.Icc hM.minEigenvalue hM.maxEigenvalue`. -/
theorem IsSymm.complexRayleighQuotient_mem_Icc {M : Matrix I I ℝ} (hM : M.IsSymm) {x : I → ℂ}
    (hx : x ≠ 0) :
    complexRayleighQuotient M x ∈ Set.Icc hM.minEigenvalue hM.maxEigenvalue := by
  have hpos : 0 < complexNormSq x := complexNormSq_pos_iff.mpr hx
  rw [complexRayleighQuotient_def, Set.mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
  exact ⟨hM.minEigenvalue_mul_complexNormSq_le_complexQuadForm x,
    hM.complexQuadForm_le_maxEigenvalue_mul_complexNormSq x⟩

/-- For a real symmetric positive definite matrix `M` and any nonzero complex vector `x`,
`0 < complexRayleighQuotient M x`. -/
theorem PosDef.complexRayleighQuotient_pos {M : Matrix I I ℝ} (hM : M.PosDef) {x : I → ℂ}
    (hx : x ≠ 0) : 0 < complexRayleighQuotient M x :=
  div_pos (hM.complexQuadForm_pos hx) (complexNormSq_pos_iff.mpr hx)

/-- **Concrete `Fin 2` witness for `Matrix.complexRayleighQuotient`**: for `M = diagonal ![1, 4]`
and `x = ![1, Complex.I]`, `M` is symmetric positive definite with `complexNormSq x = 2`,
`complexQuadForm M x = 5`, `complexRayleighQuotient M x = 5 / 2`, and
`complexRayleighQuotient M x ∈ Set.Icc 1 4` (with `hM.minEigenvalue = 1` and
`hM.maxEigenvalue = 4`). -/
theorem exists_complexRayleighQuotient_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
    let x : Fin 2 → ℂ := ![1, Complex.I]
    ∃ (hM : M.IsSymm),
      M.PosDef ∧ x ≠ 0 ∧ complexNormSq x = 2 ∧ complexQuadForm M x = 5 ∧
        complexRayleighQuotient M x = 5 / 2 ∧
        hM.minEigenvalue = 1 ∧ hM.maxEigenvalue = 4 ∧
        complexRayleighQuotient M x ∈ Set.Icc (1 : ℝ) 4 := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
  set x : Fin 2 → ℂ := ![1, Complex.I]
  have hpd : M.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hM : M.IsSymm := hpd.isHermitian.isSymm
  have hx : x ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; simp [x] at h
  have hnorm : complexNormSq x = 2 := by
    rw [complexNormSq_def, Fin.sum_univ_two]; simp [x]; norm_num
  have hquad : complexQuadForm M x = 5 := by
    rw [hM.complexQuadForm_eq_re_im_sum x]
    simp [M, x, dotProduct, mulVec, Fin.sum_univ_two]; norm_num
  have hray : complexRayleighQuotient M x = 5 / 2 := by
    rw [complexRayleighQuotient_def, hquad, hnorm]
  have hquad_real : ∀ c : Fin 2 → ℝ,
      c ⬝ᵥ (M *ᵥ c) = c 0 ^ 2 + 4 * c 1 ^ 2 := fun c ↦ by
    simp [M, dotProduct, mulVec, Fin.sum_univ_two]; ring
  have hmin : hM.minEigenvalue = 1 := by
    refine le_antisymm ?_ (hM.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
      rw [hquad_real c]; simp only [dotProduct, Fin.sum_univ_two]; nlinarith [sq_nonneg (c 1)])
    have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by simpa using congr_fun h0 0
    have heig : M *ᵥ ![1, 0] = (1 : ℝ) • ![1, 0] := by
      ext i; fin_cases i <;> simp [M, mulVec, dotProduct, Fin.sum_univ_two]
    exact (hM.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1
  have hmax : hM.maxEigenvalue = 4 := by
    refine le_antisymm (hM.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
      rw [hquad_real c]; simp only [dotProduct, Fin.sum_univ_two]; nlinarith [sq_nonneg (c 0)]) ?_
    have hv : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by simpa using congr_fun h0 1
    have heig : M *ᵥ ![0, 1] = (4 : ℝ) • ![0, 1] := by
      ext i; fin_cases i <;> simp [M, mulVec, dotProduct, Fin.sum_univ_two]
    exact (hM.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).2
  exact ⟨hM, hpd, hx, hnorm, hquad, hray, hmin, hmax,
    by simpa [hmin, hmax] using hM.complexRayleighQuotient_mem_Icc hx⟩
end ComplexRayleigh
end Matrix
