module

public import PaperLib.Analysis.Matrix.Isotropic.Defs
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Star
import TauCeti.Analysis.Matrix.Exponential.Log

/-!
# Spectral Domains, Functional-Calculus Smoothness, and Gradient Equivariance

Spectral domain geometry, functional-calculus smoothness, and gradient equivariance for real
symmetric matrices in `Matrix.SymmFrobenius`:

1. **Spectral domains and `SymmFrobenius` lift**: `Matrix.spectralDomain`,
   `Matrix.spectralLiftSymm`, `Matrix.isOpen_spectralDomain`, `Matrix.convex_spectralDomain`,
   and `Matrix.IsSymm.conjOrthogonal`.
2. **Smoothness of symmetric matrix functional calculus**: `Matrix.contDiffOn_cfcLogSymm`,
   `Matrix.contDiffOn_sqrtSymm`, and `Matrix.contDiffOn_rpowSymm` on
   `Matrix.spectralDomain ι (Set.Ioi 0)`.
3. **Gradient equivariance for isotropic scalar energies**:
   `Matrix.gradient_conj_orthogonal_of_isOrthogonalInvariantOn`,
   `Matrix.gradient_conj_specialOrthogonal_of_isSpecialOrthogonalInvariantOn`, and
   `Matrix.gradient_eq_spectralLiftSymm_of_isSpecialOrthogonalInvariantOn`.

## Main declarations

- `Matrix.IsSymm.conjOrthogonal`
- `Matrix.spectralDomain`, `Matrix.spectralDomain_def`, `Matrix.mem_spectralDomain`,
  `Matrix.mem_spectralDomain_iff_eigenvalues`, `Matrix.mem_spectralDomain_Ioi_iff_posDef`,
  `Matrix.isOpen_spectralDomain`, `Matrix.convex_spectralDomain`
- `Matrix.spectralLiftSymm`, `Matrix.spectralLiftSymm_def`, `Matrix.toMatrix_spectralLiftSymm`,
  `Matrix.spectralLiftSymm_ofIsSymm`
- `Matrix.contDiffOn_cfcLogSymm`, `Matrix.contDiffOn_sqrtSymm`, `Matrix.contDiffOn_rpowSymm`
- `Matrix.gradient_conj_orthogonal_of_isOrthogonalInvariantOn`,
  `Matrix.gradient_conj_specialOrthogonal_of_isSpecialOrthogonalInvariantOn`,
  `Matrix.gradient_eq_spectralLiftSymm_of_isSpecialOrthogonalInvariantOn`

## References

* Marco Valerio d'Agostino, Sebastian Holthausen, Davide Bernardini, Adam Sky, Ionel-Dumitrel
  Ghiba, et al., *A constitutive condition for idealized isotropic Cauchy elasticity involving
  the logarithmic strain*, arXiv:2409.01811 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped ContDiff Matrix InnerProductSpace

namespace Matrix

section Helpers

/-- Orthogonal conjugation preserves symmetry of real matrices. -/
theorem IsSymm.conjOrthogonal {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (Q : Matrix ι ι ℝ) : (Q * A * Qᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

private lemma unitary_mul_transpose' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ unitaryGroup ι ℝ) : Q * Qᵀ = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff.mp hQ

private lemma unitary_transpose_mul' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ unitaryGroup ι ℝ) : Qᵀ * Q = 1 := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    mem_unitaryGroup_iff'.mp hQ

private lemma unitary_conj_transpose_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : U ∈ unitaryGroup ι ℝ) (D : Matrix ι ι ℝ) :
    U * (Uᵀ * D * U) * Uᵀ = D := by
  calc U * (Uᵀ * D * U) * Uᵀ = (U * Uᵀ) * D * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
    _ = D := by rw [unitary_mul_transpose' hU, Matrix.one_mul, Matrix.mul_one]

private lemma spectrum_conj_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q A : Matrix ι ι ℝ} (hQ : Q ∈ unitaryGroup ι ℝ) :
    spectrum ℝ (Q * A * Qᵀ) = spectrum ℝ A := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.spectrum_star_right_conjugate (R := ℝ) (U := ⟨Q, hQ⟩) (a := A)

private lemma spectral_decomp {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) : let hH := isHermitian_iff_isSymm.mpr hA
    A = (hH.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal hH.eigenvalues *
      (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
    (isHermitian_iff_isSymm.mpr hA).spectral_theorem

private lemma spectrum_diagonal_subset' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} {S : Set ℝ} (hd : ∀ i, d i ∈ S) : spectrum ℝ (diagonal d) ⊆ S := by
  intro x hx; rw [_root_.spectrum_diagonal] at hx; rcases hx with ⟨i, rfl⟩; exact hd i

end Helpers

/-! ### 1. Spectral Domains and `SymmFrobenius` Lift -/

section SpectralDomain

/-- Symmetric matrices in `Matrix.SymmFrobenius ι` whose spectrum lies in `S`. -/
def spectralDomain (ι : Type*) [Fintype ι] [DecidableEq ι] (S : Set ℝ) : Set (SymmFrobenius ι) :=
  {A | spectrum ℝ A.toMatrix ⊆ S}

theorem spectralDomain_def (ι : Type*) [Fintype ι] [DecidableEq ι] (S : Set ℝ) :
    spectralDomain ι S = {A | spectrum ℝ A.toMatrix ⊆ S} := rfl

@[simp, grind =] theorem mem_spectralDomain {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set ℝ}
    {A : SymmFrobenius ι} : A ∈ spectralDomain ι S ↔ spectrum ℝ A.toMatrix ⊆ S := Iff.rfl

theorem mem_spectralDomain_iff_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set ℝ} {A : SymmFrobenius ι} :
    A ∈ spectralDomain ι S ↔ ∀ i : ι, A.isHermitian_toMatrix.eigenvalues i ∈ S := by
  simp only [mem_spectralDomain, A.isHermitian_toMatrix.spectrum_real_eq_range_eigenvalues,
    Set.range_subset_iff]

theorem mem_spectralDomain_Ioi_iff_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : SymmFrobenius ι} : A ∈ spectralDomain ι (Set.Ioi 0) ↔ A.toMatrix.PosDef := by
  rw [mem_spectralDomain_iff_eigenvalues, A.isHermitian_toMatrix.posDef_iff_eigenvalues_pos]; rfl

/-- Spectral lift as an endomorphism of `Matrix.SymmFrobenius ι`. -/
noncomputable def spectralLiftSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (A : SymmFrobenius ι) : SymmFrobenius ι :=
  SymmFrobenius.ofIsSymm (spectralLift f A.toMatrix) (isSymm_spectralLift f A.toMatrix)

theorem spectralLiftSymm_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (A : SymmFrobenius ι) : spectralLiftSymm f A =
      SymmFrobenius.ofIsSymm (spectralLift f A.toMatrix) (isSymm_spectralLift f A.toMatrix) := rfl

@[simp, grind =] theorem toMatrix_spectralLiftSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (A : SymmFrobenius ι) :
    (spectralLiftSymm f A).toMatrix = spectralLift f A.toMatrix := rfl

@[simp] theorem spectralLiftSymm_ofIsSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (A : Matrix ι ι ℝ) (hA : A.IsSymm) :
    spectralLiftSymm f (SymmFrobenius.ofIsSymm A hA) =
      SymmFrobenius.ofIsSymm (spectralLift f A) (isSymm_spectralLift f A) := rfl

private lemma inner_eigenvector_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : SymmFrobenius ι) (i : ι) (v : EuclideanSpace ℝ ι) :
    ⟪A.isHermitian_toMatrix.eigenvectorBasis i, WithLp.toLp 2 (A.toMatrix *ᵥ v.ofLp)⟫_ℝ =
      A.isHermitian_toMatrix.eigenvalues i *
        ⟪A.isHermitian_toMatrix.eigenvectorBasis i, v⟫_ℝ := by
  let hA := A.isHermitian_toMatrix; let e := hA.eigenvectorBasis i
  change ∑ k, (A.toMatrix *ᵥ v.ofLp) k * e.ofLp k = hA.eigenvalues i * ∑ k, v.ofLp k * e.ofLp k
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hev := congrFun (hA.mulVec_eigenvectorBasis i) l
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hev
  calc ∑ k, A.toMatrix k l * v.ofLp l * e.ofLp k
      = v.ofLp l * ∑ k, A.toMatrix l k * e.ofLp k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [A.toMatrix_apply_comm k l]; ring
    _ = hA.eigenvalues i * (v.ofLp l * e.ofLp l) := by rw [hev]; ring

private lemma spectral_perturbation_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : SymmFrobenius ι) {μ : ℝ} (hμ : μ ∈ spectrum ℝ B.toMatrix) :
    ∃ i : ι, |μ - A.isHermitian_toMatrix.eigenvalues i| ≤ ‖B - A‖ := by
  let hA := A.isHermitian_toMatrix; let hB := B.isHermitian_toMatrix
  obtain ⟨j, rfl⟩ := hB.spectrum_real_eq_range_eigenvalues ▸ hμ
  let v := hB.eigenvectorBasis j
  have hv_norm : ‖v‖ = 1 := hB.eigenvectorBasis.orthonormal.norm_eq_one j
  let r : ι → ℝ := fun i ↦ ⟪hA.eigenvectorBasis i, v⟫_ℝ
  have hr_sum : ∑ i : ι, r i ^ 2 = 1 := by
    simpa only [r, Real.norm_eq_abs, sq_abs, hv_norm, one_pow] using
      hA.eigenvectorBasis.sum_sq_norm_inner_right v
  have hparseval : ∑ i : ι, ((hB.eigenvalues j - hA.eigenvalues i) * r i) ^ 2 =
      ‖WithLp.toLp 2 ((B - A).toMatrix *ᵥ v.ofLp)‖ ^ 2 := by
    rw [← hA.eigenvectorBasis.sum_sq_norm_inner_right
      (WithLp.toLp 2 ((B - A).toMatrix *ᵥ v.ofLp))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs]
    have htoLp : WithLp.toLp 2 ((B - A).toMatrix *ᵥ v.ofLp) =
        WithLp.toLp 2 (B.toMatrix *ᵥ v.ofLp) - WithLp.toLp 2 (A.toMatrix *ᵥ v.ofLp) := by
      ext k; simp [map_sub, sub_mulVec]
    rw [htoLp, inner_sub_right, inner_eigenvector_mulVec A i v,
      show B.toMatrix *ᵥ v.ofLp = hB.eigenvalues j • v.ofLp from hB.mulVec_eigenvectorBasis j,
      show WithLp.toLp 2 (hB.eigenvalues j • v.ofLp) = hB.eigenvalues j • v from rfl,
      inner_smul_right]; change _ = (hB.eigenvalues j * r i - hA.eigenvalues i * r i) ^ 2; ring
  have hcs : ‖WithLp.toLp 2 ((B - A).toMatrix *ᵥ v.ofLp)‖ ^ 2 ≤ ‖B - A‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, SymmFrobenius.norm_sq_eq_sum_sq]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
    have hv2 : ∑ l : ι, v.ofLp l ^ 2 = 1 := by
      simpa only [Real.norm_eq_abs, sq_abs, hv_norm, one_pow] using
        (EuclideanSpace.norm_sq_eq v).symm
    calc ∑ k, (∑ l, (B - A).toMatrix k l * v.ofLp l) ^ 2
        ≤ ∑ k, (∑ l, (B - A).toMatrix k l ^ 2) * (∑ l, v.ofLp l ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = ∑ k, ∑ l, (B - A).toMatrix k l ^ 2 := by simp [hv2]
  by_contra hnot; push Not at hnot
  have hsq : ∀ i, ‖B - A‖ ^ 2 < (hB.eigenvalues j - hA.eigenvalues i) ^ 2 := fun i ↦
    sq_lt_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using hnot i)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, 0 < r i₀ ^ 2 := by
    by_contra h0; push Not at h0
    have hs : ∑ i, r i ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (h0 i) (sq_nonneg _)
    linarith
  have hstrict : ‖B - A‖ ^ 2 < ∑ i, ((hB.eigenvalues j - hA.eigenvalues i) * r i) ^ 2 :=
    calc ‖B - A‖ ^ 2 = ∑ i, ‖B - A‖ ^ 2 * r i ^ 2 := by rw [← Finset.mul_sum, hr_sum, mul_one]
      _ < _ := Finset.sum_lt_sum (fun i _ ↦ by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right (hsq i).le (sq_nonneg _))
          ⟨i₀, Finset.mem_univ _, by rw [mul_pow]; exact mul_lt_mul_of_pos_right (hsq i₀) hi₀⟩
  linarith

/-- If `S ⊆ ℝ` is open, then `Matrix.spectralDomain ι S` is open in `Matrix.SymmFrobenius ι`. -/
theorem isOpen_spectralDomain {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set ℝ}
    (hS : IsOpen S) : IsOpen (spectralDomain ι S) := by
  rw [Metric.isOpen_iff]; intro A hA
  by_cases hne : Nonempty ι
  · have hball : ∀ i : ι, ∃ r > 0, Metric.ball (A.isHermitian_toMatrix.eigenvalues i) r ⊆ S :=
      fun i ↦ Metric.isOpen_iff.mp hS _ (mem_spectralDomain_iff_eigenvalues.mp hA i)
    choose r hr_pos hr_sub using hball
    refine ⟨Finset.univ.inf' Finset.univ_nonempty r, (Finset.lt_inf'_iff _).mpr fun i _ ↦
      hr_pos i, fun B hB μ hμ ↦ ?_⟩
    obtain ⟨i, hi⟩ := spectral_perturbation_bound A B hμ
    rw [Metric.mem_ball, dist_eq_norm] at hB
    exact hr_sub i (Metric.mem_ball.mpr (by
      rw [Real.dist_eq]; exact hi.trans_lt (hB.trans_le (Finset.inf'_le r (Finset.mem_univ i)))))
  · exact ⟨1, one_pos, fun B _ ↦ mem_spectralDomain_iff_eigenvalues.mpr
      fun i ↦ (not_nonempty_iff.mp hne).elim i⟩

/-- If `S ⊆ ℝ` is convex, then `Matrix.spectralDomain ι S` is convex. -/
theorem convex_spectralDomain {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set ℝ}
    (hS : Convex ℝ S) : Convex ℝ (spectralDomain ι S) := by
  intro A hA B hB a b ha hb hab; rw [mem_spectralDomain_iff_eigenvalues]; intro j
  let C := a • A + b • B; let hC := C.isHermitian_toMatrix; let v := hC.eigenvectorBasis j
  have hv_norm : ‖v‖ = 1 := hC.eigenvectorBasis.orthonormal.norm_eq_one j
  have hray : ∀ X ∈ spectralDomain ι S, v.ofLp ⬝ᵥ (X.toMatrix *ᵥ v.ofLp) ∈ S := fun X hX ↦ by
    let hX' := X.isHermitian_toMatrix; let e := hX'.eigenvectorBasis
    have hw1 : ∑ i : ι, ⟪e i, v⟫_ℝ ^ 2 = 1 := by
      simpa only [Real.norm_eq_abs, sq_abs, hv_norm, one_pow] using e.sum_sq_norm_inner_right v
    have hval : v.ofLp ⬝ᵥ (X.toMatrix *ᵥ v.ofLp) = ∑ i : ι, ⟪e i, v⟫_ℝ ^ 2 • hX'.eigenvalues i :=
      by
        rw [← SymmFrobenius.inner_outerSelf_left, SymmFrobenius.inner_outerSelf_eq_inner_toLp]
        conv_lhs => lhs; rw [(e.sum_repr' v).symm]
        rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_left, inner_eigenvector_mulVec X i v, smul_eq_mul]; ring
    rw [hval]; exact hS.sum_mem (fun _ _ ↦ sq_nonneg _) hw1
      (fun i _ ↦ mem_spectralDomain_iff_eigenvalues.mp hX i)
  have heig : hC.eigenvalues j = v.ofLp ⬝ᵥ (C.toMatrix *ᵥ v.ofLp) := by
    simpa only [star_trivial, RCLike.re_to_real, id_eq] using hC.eigenvalues_eq j
  have hlin : v.ofLp ⬝ᵥ (C.toMatrix *ᵥ v.ofLp) =
      a • (v.ofLp ⬝ᵥ (A.toMatrix *ᵥ v.ofLp)) + b • (v.ofLp ⬝ᵥ (B.toMatrix *ᵥ v.ofLp)) := by
    simp only [C, map_add, map_smul, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  rw [heig, hlin]; exact hS (hray A hA) (hray B hB) ha hb hab

end SpectralDomain

/-! ### 2. Smoothness of Matrix Functional Calculus on `SymmFrobenius` -/

section FunctionalCalculusSmoothness

private noncomputable def frobSymmToPi (ι : Type*) [Fintype ι] :
    SymmFrobenius ι →L[ℝ] (ι → ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A i j ↦ A.toMatrix i j
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private noncomputable def piToSymmFrob (ι : Type*) [Fintype ι] :
    (ι → ι → ℝ) →L[ℝ] SymmFrobenius ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ SymmFrobenius.ofIsSymm
        ((1 / 2 : ℝ) • (Matrix.of M + (Matrix.of M)ᵀ)) (by
          ext i j; simp [Function.swap]; ring)
      map_add' := fun M N ↦ by ext i j; simp [Function.swap]; ring
      map_smul' := fun r M ↦ by ext i j; simp [Function.swap]; ring }

private lemma piToSymmFrob_toMatrix {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (hA : A.IsSymm) :
    piToSymmFrob ι (fun i j ↦ A i j) = SymmFrobenius.ofIsSymm A hA := by
  ext i j
  change ((1 / 2 : ℝ) • (Matrix.of (fun i j ↦ A i j) +
    (Matrix.of (fun i j ↦ A i j))ᵀ)) i j = A i j
  simp [hA.apply j i]; ring

section L2OperatorBridge

open scoped Matrix.Norms.L2Operator MatrixOrder

private lemma contDiffOn_symm_of_l2 {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ∞ω}
    {Φ : Matrix ι ι ℝ → Matrix ι ι ℝ} (hΦ_symm : ∀ A, (Φ A).IsSymm)
    (hΦ : ContDiffOn ℝ k Φ {A | A.PosDef}) :
    ContDiffOn ℝ k (fun P : SymmFrobenius ι ↦
      SymmFrobenius.ofIsSymm (Φ P.toMatrix) (hΦ_symm P.toMatrix))
      (spectralDomain ι (Set.Ioi 0)) := by
  let e : Matrix ι ι ℝ ≃L[ℝ] (ι → ι → ℝ) := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun A i j ↦ A i j, invFun := Matrix.of
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hpi := (e.contDiff.comp_contDiffOn hΦ).comp e.symm.contDiff.contDiffOn fun _ hM ↦ hM
  exact ((piToSymmFrob ι).contDiff.comp_contDiffOn (hpi.comp (frobSymmToPi ι).contDiff.contDiffOn
    fun _ hP ↦ mem_spectralDomain_Ioi_iff_posDef.mp hP)).congr fun P _ ↦
      (piToSymmFrob_toMatrix (Φ P.toMatrix) (hΦ_symm P.toMatrix)).symm

/-- **Smoothness of the symmetric matrix logarithm** on `Matrix.spectralDomain ι (Set.Ioi 0)`. -/
theorem contDiffOn_cfcLogSymm {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ∞ω} :
    ContDiffOn ℝ k (fun P : SymmFrobenius ι ↦ SymmFrobenius.ofIsSymm (cfc Real.log P.toMatrix)
      (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log P.toMatrix)).isSymm)
      (spectralDomain ι (Set.Ioi 0)) :=
  contDiffOn_symm_of_l2 (fun _ ↦ (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)).isSymm)
    (Matrix.contDiffOn_cfc_log (n := ι) (𝕜 := ℝ) (k := k))

/-- **Smoothness of the symmetric matrix square root** on `Matrix.spectralDomain ι (Set.Ioi 0)`.
-/
theorem contDiffOn_sqrtSymm {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ∞ω} :
    ContDiffOn ℝ k (fun P : SymmFrobenius ι ↦ SymmFrobenius.ofIsSymm (CFC.sqrt P.toMatrix)
      (isHermitian_iff_isSelfAdjoint.mpr (CFC.sqrt_nonneg P.toMatrix).isSelfAdjoint).isSymm)
      (spectralDomain ι (Set.Ioi 0)) :=
  contDiffOn_symm_of_l2
    (fun _ ↦ (isHermitian_iff_isSelfAdjoint.mpr (CFC.sqrt_nonneg _).isSelfAdjoint).isSymm)
    (Matrix.contDiffOn_sqrt (n := ι) (𝕜 := ℝ) (k := k))

/-- **Smoothness of real matrix powers** on `Matrix.spectralDomain ι (Set.Ioi 0)`. -/
theorem contDiffOn_rpowSymm {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℝ) {k : ℕ∞ω} :
    ContDiffOn ℝ k (fun P : SymmFrobenius ι ↦ SymmFrobenius.ofIsSymm (P.toMatrix ^ s)
      (isHermitian_iff_isSelfAdjoint.mpr
        (CFC.rpow_nonneg (a := P.toMatrix) (y := s)).isSelfAdjoint).isSymm)
      (spectralDomain ι (Set.Ioi 0)) :=
  contDiffOn_symm_of_l2
    (fun _ ↦ (isHermitian_iff_isSelfAdjoint.mpr (CFC.rpow_nonneg (y := s)).isSelfAdjoint).isSymm)
    (Matrix.contDiffOn_rpow (n := ι) (𝕜 := ℝ) s (k := k))

end L2OperatorBridge

end FunctionalCalculusSmoothness

/-! ### 3. Gradient Equivariance for Isotropic Scalar Energies -/

section GradientEquivariance

private noncomputable def symPartSymm {ι : Type*} (M : Matrix ι ι ℝ) : SymmFrobenius ι :=
  SymmFrobenius.ofIsSymm ((1 / 2 : ℝ) • (M + Mᵀ))
    (by ext i j; simp [Matrix.add_apply, Matrix.transpose_apply]; ring)

private lemma symPartSymm_of_isSymm {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    symPartSymm M = SymmFrobenius.ofIsSymm M hM := by
  ext i j; simp [symPartSymm, hM.apply j i]; ring

private noncomputable def symmConjCLM {ι : Type*} [Fintype ι] (U : Matrix ι ι ℝ) :
    SymmFrobenius ι →L[ℝ] SymmFrobenius ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ SymmFrobenius.ofIsSymm (U * H.toMatrix * Uᵀ)
        (H.isSymm_toMatrix.conjOrthogonal U)
      map_add' := fun _ _ ↦ by ext i j; simp [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by ext i j; simp [map_smul, Matrix.mul_smul, Matrix.smul_mul] }

@[simp] private lemma toMatrix_symmConjCLM {ι : Type*} [Fintype ι] (U : Matrix ι ι ℝ)
    (H : SymmFrobenius ι) : (symmConjCLM U H).toMatrix = U * H.toMatrix * Uᵀ := rfl

private noncomputable def diagConjCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) :
    (ι → ℝ) →L[ℝ] SymmFrobenius ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ SymmFrobenius.ofIsSymm (Q * diagonal v * Qᵀ)
        ((isSymm_diagonal v).conjOrthogonal Q)
      map_add' := fun u v ↦ SymmFrobenius.toMatrix_injective (by
        simp only [SymmFrobenius.toMatrix_ofIsSymm, map_add]
        have hdiag : diagonal (u + v) = diagonal u + diagonal v := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hdiag, Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun r v ↦ SymmFrobenius.toMatrix_injective (by
        simp only [SymmFrobenius.toMatrix_ofIsSymm, map_smul, RingHom.id_apply]
        have hdiag : diagonal (r • v) = r • diagonal v := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]) }

@[simp] private lemma toMatrix_diagConjCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (v : ι → ℝ) : (diagConjCLM Q v).toMatrix = Q * diagonal v * Qᵀ := rfl

private lemma gradient_conj_unitary_of_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : SymmFrobenius ι → ℝ} {S : Set ℝ} (hS : IsOpen S)
    {G : Submonoid (Matrix ι ι ℝ)} (hG : G ≤ unitaryGroup ι ℝ)
    (hW_inv : ∀ Q ∈ G, ∀ A ∈ spectralDomain ι S,
      W (SymmFrobenius.ofIsSymm (Q * A.toMatrix * Qᵀ)
        (A.isSymm_toMatrix.conjOrthogonal Q)) = W A)
    (hW_diff : ∀ A ∈ spectralDomain ι S, DifferentiableAt ℝ W A)
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ G) {A : SymmFrobenius ι} (hA : A ∈ spectralDomain ι S) :
    (gradient W (SymmFrobenius.ofIsSymm (Q * A.toMatrix * Qᵀ)
      (A.isSymm_toMatrix.conjOrthogonal Q))).toMatrix = Q * (gradient W A).toMatrix * Qᵀ := by
  have hQu : Q ∈ unitaryGroup ι ℝ := hG hQ
  let T := symmConjCLM Q; let T' := symmConjCLM Qᵀ
  have hTA_mem : T A ∈ spectralDomain ι S := by
    rw [mem_spectralDomain, toMatrix_symmConjCLM, spectrum_conj_orthogonal hQu]
    exact mem_spectralDomain.mp hA
  have hWeq : (W ∘ T) =ᶠ[𝓝 A] W :=
    Filter.eventuallyEq_of_mem ((isOpen_spectralDomain hS).mem_nhds hA) fun X hX ↦
      hW_inv Q hQ X hX
  have hcomp : fderiv ℝ (W ∘ T) A = (fderiv ℝ W (T A)).comp T :=
    ((hW_diff (T A) hTA_mem).hasFDerivAt.comp A T.hasFDerivAt).fderiv
  have hgrad_eq : gradient W A = T' (gradient W (T A)) := ext_inner_right ℝ fun H ↦ by
    rw [inner_gradient_left, ← hWeq.fderiv_eq, hcomp, ContinuousLinearMap.comp_apply,
      ← inner_gradient_left]
    simp only [SymmFrobenius.inner_eq_trace_mul, T, T', toMatrix_symmConjCLM, transpose_transpose]
    rw [show (gradient W (symmConjCLM Q A)).toMatrix * (Q * H.toMatrix * Qᵀ) =
        ((gradient W (symmConjCLM Q A)).toMatrix * Q * H.toMatrix) * Qᵀ by
      simp only [Matrix.mul_assoc], trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hT_T' : T (T' (gradient W (T A))) = gradient W (T A) := by
    ext i j; exact congrFun (congrFun (unitary_conj_transpose_cancel hQu _) i) j
  exact congrArg SymmFrobenius.toMatrix (((congrArg T hgrad_eq).trans hT_T').symm)

/-- **Gradient equivariance under orthogonal invariance**. -/
theorem gradient_conj_orthogonal_of_isOrthogonalInvariantOn {ι : Type*} [Fintype ι]
    [DecidableEq ι] {W : SymmFrobenius ι → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hW_inv : ∀ Q ∈ Matrix.orthogonalGroup ι ℝ, ∀ A ∈ spectralDomain ι S,
      W (SymmFrobenius.ofIsSymm (Q * A.toMatrix * Qᵀ)
        (A.isSymm_toMatrix.conjOrthogonal Q)) = W A)
    (hW_diff : ∀ A ∈ spectralDomain ι S, DifferentiableAt ℝ W A)
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    {A : SymmFrobenius ι} (hA : A ∈ spectralDomain ι S) :
    (gradient W (SymmFrobenius.ofIsSymm (Q * A.toMatrix * Qᵀ)
      (A.isSymm_toMatrix.conjOrthogonal Q))).toMatrix = Q * (gradient W A).toMatrix * Qᵀ :=
  gradient_conj_unitary_of_invariant hS le_rfl hW_inv hW_diff hQ hA

/-- **Gradient equivariance under special-orthogonal invariance**. -/
theorem gradient_conj_specialOrthogonal_of_isSpecialOrthogonalInvariantOn {ι : Type*} [Fintype ι]
    [DecidableEq ι] {W : SymmFrobenius ι → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hW_inv : ∀ Q ∈ Matrix.specialOrthogonalGroup ι ℝ, ∀ A ∈ spectralDomain ι S,
      W (SymmFrobenius.ofIsSymm (Q * A.toMatrix * Qᵀ)
        (A.isSymm_toMatrix.conjOrthogonal Q)) = W A)
    (hW_diff : ∀ A ∈ spectralDomain ι S, DifferentiableAt ℝ W A)
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup ι ℝ)
    {A : SymmFrobenius ι} (hA : A ∈ spectralDomain ι S) :
    (gradient W (SymmFrobenius.ofIsSymm (Q * A.toMatrix * Qᵀ)
      (A.isSymm_toMatrix.conjOrthogonal Q))).toMatrix = Q * (gradient W A).toMatrix * Qᵀ :=
  gradient_conj_unitary_of_invariant hS Matrix.specialUnitaryGroup_le_unitaryGroup
    hW_inv hW_diff hQ hA

/-- **Spectral-lift representation of the gradient of an `SO(ι)`-invariant energy** for
`3 ≤ Fintype.card ι`. -/
theorem gradient_eq_spectralLiftSymm_of_isSpecialOrthogonalInvariantOn {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hcard : 3 ≤ Fintype.card ι) {W : SymmFrobenius ι → ℝ} {S : Set ℝ}
    (hS : IsOpen S)
    (hW_inv : ∀ Q ∈ Matrix.specialOrthogonalGroup ι ℝ, ∀ A ∈ spectralDomain ι S,
      W (SymmFrobenius.ofIsSymm (Q * A.toMatrix * Qᵀ)
        (A.isSymm_toMatrix.conjOrthogonal Q)) = W A)
    (hW_diff : ∀ A ∈ spectralDomain ι S, DifferentiableAt ℝ W A)
    {A : SymmFrobenius ι} (hA : A ∈ spectralDomain ι S) :
    (gradient W A).toMatrix = spectralLift (fun d i ↦
      fderiv ℝ (fun x ↦ W (SymmFrobenius.ofIsSymm (diagonal x) (isSymm_diagonal x))) d
        (Pi.single i 1)) A.toMatrix := by
  let Φ : Matrix ι ι ℝ → Matrix ι ι ℝ := fun M ↦ (gradient W (symPartSymm M)).toMatrix
  have hΦ_eq : IsSpecialOrthogonalEquivariantOn Φ S := fun Q hQ M hM hspec ↦ by
    have hconj := gradient_conj_specialOrthogonal_of_isSpecialOrthogonalInvariantOn
      hS hW_inv hW_diff hQ (show SymmFrobenius.ofIsSymm M hM ∈ spectralDomain ι S from hspec)
    simpa [Φ, symPartSymm_of_isSymm hM, symPartSymm_of_isSymm (hM.conjOrthogonal Q)] using hconj
  have hrep := eq_spectralLift_of_isSpecialOrthogonalEquivariantOn hcard hΦ_eq A.isSymm_toMatrix
    (mem_spectralDomain.mp hA)
  have hΦ_A : Φ A.toMatrix = (gradient W A).toMatrix := by
    simp [Φ, symPartSymm_of_isSymm A.isSymm_toMatrix]
  rw [← hΦ_A, hrep]
  let hA' := A.isHermitian_toMatrix
  have hd : ∀ i, hA'.eigenvalues i ∈ S := mem_spectralDomain_iff_eigenvalues.mp hA
  let diagCLM := diagConjCLM (1 : Matrix ι ι ℝ)
  have hD_eq : ∀ y : ι → ℝ, diagCLM y = SymmFrobenius.ofIsSymm (diagonal y) (isSymm_diagonal y) :=
    fun y ↦ SymmFrobenius.toMatrix_injective (by
      simp [diagCLM, toMatrix_diagConjCLM])
  let g : (ι → ℝ) → (ι → ℝ) := fun d i ↦
    fderiv ℝ (fun x ↦ W (SymmFrobenius.ofIsSymm (diagonal x) (isSymm_diagonal x))) d
      (Pi.single i 1)
  have heig : ∀ d : ι → ℝ, (∀ k, d k ∈ S) → eigDiag Φ d = g d := fun d hd_mem ↦ by
    ext i
    have hD_mem : diagCLM d ∈ spectralDomain ι S := by
      simpa [hD_eq] using spectrum_diagonal_subset' hd_mem
    have hfd := ((hW_diff (diagCLM d) hD_mem).hasFDerivAt.comp d diagCLM.hasFDerivAt).fderiv
    have hsingle : diagCLM (Pi.single i 1) = SymmFrobenius.symmSingle i i := by
      apply SymmFrobenius.toMatrix_injective
      rw [toMatrix_diagConjCLM, transpose_one, Matrix.one_mul, Matrix.mul_one,
        SymmFrobenius.toMatrix_symmSingle_self]
      ext r c
      simp only [diagonal_apply, Matrix.single_apply, Pi.single_apply]
      by_cases hri : r = i <;> by_cases hci : c = i
      · simp [hri, hci]
      · simp [hri, Ne.symm hci]
      · simp [hri, hci, Ne.symm hri]
      · simp [hri, Ne.symm hri]
    have hfun_eq : (W ∘ ⇑diagCLM) =
        fun x ↦ W (SymmFrobenius.ofIsSymm (diagonal x) (isSymm_diagonal x)) :=
      funext fun x ↦ congrArg W (hD_eq x)
    calc eigDiag Φ d i = Φ (diagonal d) i i := rfl
      _ = (gradient W (diagCLM d)).toMatrix i i := by
          simp [Φ, symPartSymm_of_isSymm (isSymm_diagonal d), hD_eq]
      _ = ⟪gradient W (diagCLM d), SymmFrobenius.symmSingle i i⟫_ℝ :=
          (SymmFrobenius.inner_symmSingle_self_right _ i).symm
      _ = fderiv ℝ W (diagCLM d) (diagCLM (Pi.single i 1)) := by rw [hsingle, inner_gradient_left]
      _ = g d i := by rw [← ContinuousLinearMap.comp_apply, ← hfd, hfun_eq]
  have hg_eq : IsPermEquivariantOn g S := fun σ d hd_mem ↦ by
    rw [← heig (d ∘ σ) fun k ↦ hd_mem (σ k), ← heig d hd_mem]
    exact isPermEquivariantOn_eigDiag_of_specialOrthogonal hΦ_eq σ d hd_mem
  rw [spectralLift_eq_orthogonal_conj (isPermEquivariantOn_eigDiag_of_specialOrthogonal hΦ_eq)
    hA'.eigenvectorUnitary.property (spectral_decomp A.isSymm_toMatrix) hd,
    heig hA'.eigenvalues hd, ← spectralLift_eq_orthogonal_conj hg_eq
      hA'.eigenvectorUnitary.property (spectral_decomp A.isSymm_toMatrix) hd]

end GradientEquivariance

end Matrix
