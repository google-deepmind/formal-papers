module

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import PaperLib.NumericalAnalysis.LinearAlgebra.CholeskyQR.Basic
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.RandomMatrix.HaarOrthogonalMinors
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import TauCeti.MeasureTheory.Function.SpecialFunctions.GramSchmidt

/-!
# Stewart QR Characterization and Subgroup Invariances of Haar Measure on `O(n)`

Under standard Lean axioms, this module identifies `ProbabilityTheory.haarOrthogonalMeasure n`
with `MeasureTheory.orthogonalHaarProbMeasure n`, establishes two-sided, permutation, and
sign-flip invariances, proves Diaconis–Shahshahani closure under independent multiplication,
proves Stewart's (1980) Gaussian `QR` characterization of Haar measure on `O(n)`, identifies
the marginal column distribution with normalized i.i.d. standard Gaussian vectors, proves
invariance of semi-orthogonal `k`-frame submatrices, evaluates exact column-entry second
moments, and provides `Fin 1` and `Fin 2` non-vacuity witnesses.

## References

* G. W. Stewart, *The Efficient Generation of Random Orthogonal Matrices with an Application to
  Condition Estimators*, SIAM J. Numer. Anal. 17(3) (1980), 403–409.
* P. Diaconis and M. Shahshahani, *The Subgroup Algorithm for Generating Uniform Random
  Variables*, Probab. Engrg. Inform. Sci. 1 (1987), 15–32.
* E. S. Meckes, *The Random Matrix Theory of the Classical Compact Groups*, Cambridge Tracts in
  Mathematics 218, Cambridge Univ. Press, 2019.
* Jan Willem van Beek, Victorita Dolean, Ben Moseley, *Local Feature Filtering for Scalable and
  Well-Conditioned Domain-Decomposed Random Feature Methods*, arXiv:2506.17626 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped BigOperators ENNReal Matrix

namespace ProbabilityTheory

/-! ### Section 1: Equivalence and two-sided / matrix-transformation invariances -/

section Invariances

/-- `haarOrthogonalMeasure n` agrees with `MeasureTheory.orthogonalHaarProbMeasure n` by
uniqueness of left-invariant Haar probability measure on `O(n)`. -/
theorem haarOrthogonalMeasure_eq_orthogonalHaarProbMeasure (n : ℕ) :
    haarOrthogonalMeasure n = MeasureTheory.orthogonalHaarProbMeasure n :=
  MeasureTheory.eq_orthogonalHaarProbMeasure_of_isMulLeftInvariant n (haarOrthogonalMeasure n)

/-- Any left-invariant probability measure on `Matrix.orthogonalGroup (Fin n) ℝ` equals
`haarOrthogonalMeasure n`. -/
theorem eq_haarOrthogonalMeasure_of_isMulLeftInvariant (n : ℕ)
    (ν : Measure (Matrix.orthogonalGroup (Fin n) ℝ))
    [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] :
    ν = haarOrthogonalMeasure n :=
  (MeasureTheory.eq_orthogonalHaarProbMeasure_of_isMulLeftInvariant n ν).trans
    (haarOrthogonalMeasure_eq_orthogonalHaarProbMeasure n).symm

/-- Left multiplication by `U ∈ O(n)` preserves `haarOrthogonalMeasure n`. -/
theorem measurePreserving_mul_left_haarOrthogonalMeasure {n : ℕ}
    (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (U * ·) (haarOrthogonalMeasure n) (haarOrthogonalMeasure n) :=
  ⟨measurable_const_mul U, MeasureTheory.map_mul_left_eq_self _ U⟩

/-- Right multiplication by `V ∈ O(n)` preserves `haarOrthogonalMeasure n`. -/
theorem measurePreserving_mul_right_haarOrthogonalMeasure {n : ℕ}
    (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (· * V) (haarOrthogonalMeasure n) (haarOrthogonalMeasure n) :=
  ⟨measurable_mul_const V, MeasureTheory.map_mul_right_eq_self _ V⟩

/-- Simultaneous left and right multiplication `Q ↦ U * Q * V` preserves
`haarOrthogonalMeasure n`. -/
theorem measurePreserving_mul_left_right_haarOrthogonalMeasure {n : ℕ}
    (U V : Matrix.orthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (fun Q ↦ U * Q * V) (haarOrthogonalMeasure n) (haarOrthogonalMeasure n) :=
  (measurePreserving_mul_right_haarOrthogonalMeasure V).comp
    (measurePreserving_mul_left_haarOrthogonalMeasure U)

/-- Two-sided invariance of `haarOrthogonalMeasure n` under `Q ↦ U * Q * V`. -/
theorem map_mul_left_right_haarOrthogonalMeasure {n : ℕ}
    (U V : Matrix.orthogonalGroup (Fin n) ℝ) :
    (haarOrthogonalMeasure n).map (fun Q ↦ U * Q * V) = haarOrthogonalMeasure n :=
  (measurePreserving_mul_left_right_haarOrthogonalMeasure U V).map_eq

/-- Right multiplication by a permutation matrix preserves `haarOrthogonalMeasure n`. -/
theorem measurePreserving_perm_right_haarOrthogonalMeasure {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving
      (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        Q * ⟨σ.permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ σ⟩)
      (haarOrthogonalMeasure n) (haarOrthogonalMeasure n) :=
  measurePreserving_mul_right_haarOrthogonalMeasure _

/-- Left multiplication by a permutation matrix preserves `haarOrthogonalMeasure n`. -/
theorem measurePreserving_perm_left_haarOrthogonalMeasure {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving
      (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        ⟨σ.permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ σ⟩ * Q)
      (haarOrthogonalMeasure n) (haarOrthogonalMeasure n) :=
  measurePreserving_mul_left_haarOrthogonalMeasure _

/-- A diagonal matrix whose diagonal entries belong to `{1, -1}` lies in `O(n)`. -/
theorem diagonal_mem_orthogonalGroup {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    Matrix.diagonal s ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1; funext i; rcases hs i with h | h <;> simp [h]

/-- Left multiplication by a diagonal sign-flip matrix preserves `haarOrthogonalMeasure n`. -/
theorem measurePreserving_diagSign_left_haarOrthogonalMeasure {n : ℕ} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    MeasurePreserving
      (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        ⟨Matrix.diagonal s, diagonal_mem_orthogonalGroup hs⟩ * Q)
      (haarOrthogonalMeasure n) (haarOrthogonalMeasure n) :=
  measurePreserving_mul_left_haarOrthogonalMeasure _

/-- Right multiplication by a diagonal sign-flip matrix preserves `haarOrthogonalMeasure n`. -/
theorem measurePreserving_diagSign_right_haarOrthogonalMeasure {n : ℕ} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    MeasurePreserving
      (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        Q * ⟨Matrix.diagonal s, diagonal_mem_orthogonalGroup hs⟩)
      (haarOrthogonalMeasure n) (haarOrthogonalMeasure n) :=
  measurePreserving_mul_right_haarOrthogonalMeasure _

end Invariances

/-! ### Section 2: Closure under independent multiplication -/

section ProductClosure

/-- **Diaconis–Shahshahani subgroup closure**: the product of two independent Haar-distributed
orthogonal matrices is again Haar-distributed on `O(n)`. -/
theorem map_mul_prod_haarOrthogonalMeasure (n : ℕ) :
    ((haarOrthogonalMeasure n).prod (haarOrthogonalMeasure n)).map (fun p ↦ p.1 * p.2) =
      haarOrthogonalMeasure n := by
  let μ := haarOrthogonalMeasure n
  let ν : Measure (Matrix.orthogonalGroup (Fin n) ℝ) := (μ.prod μ).map (fun p ↦ p.1 * p.2)
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_mul.aemeasurable).mpr inferInstance
  have : ν.IsMulLeftInvariant := by
    refine ⟨fun U ↦ ?_⟩
    rw [Measure.map_map (measurable_const_mul U) measurable_mul]
    have hcomp :
        ((U * ·) ∘ fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
            Matrix.orthogonalGroup (Fin n) ℝ ↦ p.1 * p.2) =
          (fun p ↦ p.1 * p.2) ∘ Prod.map (U * ·) id := by
      funext p; simp [mul_assoc]
    rw [hcomp, ← Measure.map_map measurable_mul ((measurable_const_mul U).prodMap measurable_id),
      ((measurePreserving_mul_left_haarOrthogonalMeasure U).prod (MeasurePreserving.id μ)).map_eq]
  exact eq_haarOrthogonalMeasure_of_isMulLeftInvariant n ν

/-- If `X` and `Y` are independent random orthogonal matrices on `(Ω, P)` each distributed
according to `haarOrthogonalMeasure n`, then `X * Y` also has law `haarOrthogonalMeasure n`. -/
theorem hasLaw_mul_of_indepFun_haarOrthogonalMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n : ℕ} {X Y : Ω → Matrix.orthogonalGroup (Fin n) ℝ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (haarOrthogonalMeasure n) P)
    (hY : HasLaw Y (haarOrthogonalMeasure n) P) :
    HasLaw (fun ω ↦ X ω * Y ω) (haarOrthogonalMeasure n) P := by
  simpa only [Measure.mconv, map_mul_prod_haarOrthogonalMeasure n] using hXY.hasLaw_fun_mul hX hY

end ProductClosure

/-! ### Section 3: Stewart (1980) QR characterization of Haar measure on `O(n)` -/

section StewartQR

/-- A standard `n × n` real Gaussian matrix is almost surely invertible (`IsUnit`). -/
theorem ae_isUnit_stdGaussianMatrix (n : ℕ) :
    ∀ᵐ X ∂TauCeti.Probability.stdGaussianMatrix n n, IsUnit X := by
  filter_upwards [TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix (k := n) (n := n)
    le_rfl] with X hX
  have hdet : IsUnit (X * Xᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit
  rw [Matrix.det_mul] at hdet
  exact (Matrix.isUnit_iff_isUnit_det X).mpr (isUnit_of_mul_isUnit_left hdet)

/-- Orthogonal `Q`-factor extracted from `PaperLib.Matrix.thinQR le_rfl X` when `IsUnit X`,
defaulting to `1` on the null set of singular matrices. -/
def qrOrthogonalFactor {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.orthogonalGroup (Fin n) ℝ := by
  classical
  exact if h : IsUnit X then
    ⟨(PaperLib.Matrix.thinQR le_rfl X).1, by
      rw [Matrix.mem_orthogonalGroup_iff', ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.isUnitaryCols_iff.mp (PaperLib.Matrix.thinQR_Q_isUnitaryCols le_rfl X)⟩
  else 1

/-- On invertible matrices, the matrix underlying `qrOrthogonalFactor X` equals
`(PaperLib.Matrix.thinQR le_rfl X).1`. -/
theorem coe_qrOrthogonalFactor_of_isUnit {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsUnit X) :
    (qrOrthogonalFactor X : Matrix (Fin n) (Fin n) ℝ) =
      (PaperLib.Matrix.thinQR le_rfl X).1 := by
  classical
  dsimp only [qrOrthogonalFactor]
  rw [dite_eq_left hX]

/-- On singular matrices, `qrOrthogonalFactor X` defaults to `1`. -/
theorem qrOrthogonalFactor_of_not_isUnit {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : ¬ IsUnit X) : qrOrthogonalFactor X = 1 := by
  classical
  dsimp only [qrOrthogonalFactor]
  rw [dite_eq_right hX]

private def gramSchmidtQ {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (InnerProductSpace.gramSchmidtNormed ℝ
      (fun k : Fin n ↦ (WithLp.toLp 2 (X.col k) : EuclideanSpace ℝ (Fin n))) j).ofLp i

private lemma measurable_gramSchmidtQ (n : ℕ) : Measurable (gramSchmidtQ (n := n)) := by
  rw [Matrix.measurable_iff]
  intro i j
  have hv : ∀ k : Fin n, Measurable fun X : Matrix (Fin n) (Fin n) ℝ ↦
      (WithLp.toLp 2 (X.col k) : EuclideanSpace ℝ (Fin n)) := fun k ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun r ↦ Matrix.measurable_apply)
  exact ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
    (Measurable.gramSchmidtNormed (𝕜 := ℝ) hv j)

private lemma coe_qrOrthogonalFactor_eq_gramSchmidtQ {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsUnit X) :
    (qrOrthogonalFactor X : Matrix (Fin n) (Fin n) ℝ) = gramSchmidtQ X := by
  let f : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 (X.col k)
  have hf_li : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : X *ᵥ c = 0 := by
      ext i
      simpa [f, Matrix.mulVec, dotProduct, mul_comm] using congrFun (congrArg WithLp.ofLp hc) i
    exact fun k ↦ congrFun
      (Matrix.mulVec_injective_of_isUnit hX (hmul.trans (Matrix.mulVec_zero X).symm)) k
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hdim f
  have hb_eq (j : Fin n) : b j = InnerProductSpace.gramSchmidtNormed ℝ f j := by
    apply InnerProductSpace.gramSchmidtOrthonormalBasis_apply
    intro h0
    have hnorm := InnerProductSpace.gramSchmidtNormed_unit_length (𝕜 := ℝ) j hf_li
    rw [h0, norm_zero] at hnorm; norm_num at hnorm
  let R : Matrix (Fin n) (Fin n) ℝ := b.toBasis.toMatrix f
  have hQ_unit : (gramSchmidtQ X).IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    have hij : ∑ r : Fin n, (b i).ofLp r * (b j).ofLp r = inner ℝ (b i) (b j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    have hcol (k r : Fin n) : gramSchmidtQ X r k = (b k).ofLp r := by
      simp [gramSchmidtQ, hb_eq k, f]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hcol]
    rw [hij, (orthonormal_iff_ite.mp b.orthonormal) i j, Matrix.one_apply]
  have hR_tri : R.IsUpperTriangular :=
    InnerProductSpace.gramSchmidtOrthonormalBasis_inv_isUpperTriangular hdim f
  have hR_pos (j : Fin n) : 0 < R j j := by
    change 0 < (b.toBasis.toMatrix f) j j
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, hb_eq j]
    let w := InnerProductSpace.gramSchmidt ℝ f j
    have hw_ne : w ≠ 0 := InnerProductSpace.gramSchmidt_ne_zero j hf_li
    rw [InnerProductSpace.gramSchmidtNormed, inner_smul_left, RCLike.conj_to_real]
    have hinner : inner ℝ w (f j) = ‖w‖ ^ 2 := by
      conv_lhs => rw [InnerProductSpace.gramSchmidt_def'' ℝ f j]
      rw [inner_add_right, real_inner_self_eq_norm_sq, inner_sum, Finset.sum_eq_zero]
      · simp
      · intro i hi
        rw [inner_smul_right,
          InnerProductSpace.gramSchmidt_orthogonal ℝ f (Finset.mem_Iio.mp hi).ne', mul_zero]
    change 0 < (‖w‖)⁻¹ * inner ℝ w (f j)
    rw [hinner, sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne), one_mul]
    exact norm_pos_iff.mpr hw_ne
  have hX_eq : X = gramSchmidtQ X * R := by
    ext r j
    have hrepr_r := congrFun (congrArg WithLp.ofLp (b.sum_repr' (f j))) r
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      at hrepr_r
    change _ = X r j at hrepr_r
    rw [Matrix.mul_apply, ← hrepr_r]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcol : gramSchmidtQ X r i = (b i).ofLp r := by simp [gramSchmidtQ, hb_eq i, f]
    have hRij : R i j = inner ℝ (b i) (f j) := by
      change (b.toBasis.toMatrix f) i j = _
      rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
    rw [hcol, hRij, mul_comm]
  rw [coe_qrOrthogonalFactor_of_isUnit hX,
    PaperLib.Matrix.thinQR_eq_of_factorization le_rfl hQ_unit hR_tri hR_pos hX_eq]

/-- Borel measurability of `qrOrthogonalFactor`. -/
@[fun_prop]
theorem measurable_qrOrthogonalFactor (n : ℕ) :
    Measurable (qrOrthogonalFactor (n := n)) := by
  classical
  let S : Set (Matrix (Fin n) (Fin n) ℝ) := {X | IsUnit X}
  have hS : MeasurableSet S := by
    have hSet : S = {X : Matrix (Fin n) (Fin n) ℝ | X.det ≠ 0} := by
      ext X; simp [S, Matrix.isUnit_iff_isUnit_det]
    rw [hSet]
    exact (isClosed_singleton.preimage continuous_id.matrix_det).measurableSet.compl
  have hval : (fun X : Matrix (Fin n) (Fin n) ℝ ↦
      (qrOrthogonalFactor X : Matrix (Fin n) (Fin n) ℝ)) =
      fun X ↦ if X ∈ S then gramSchmidtQ X else 1 := by
    funext X
    by_cases hX : X ∈ S
    · rw [ite_eq_left hX, coe_qrOrthogonalFactor_eq_gramSchmidtQ hX]
    · rw [ite_eq_right hX, qrOrthogonalFactor_of_not_isUnit hX, Submonoid.coe_one]
  exact Measurable.subtype_mk
    (hval ▸ Measurable.ite hS (measurable_gramSchmidtQ n) measurable_const)

/-- Left orthogonal equivariance of `qrOrthogonalFactor` on invertible matrices. -/
theorem qrOrthogonalFactor_mul_left {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsUnit X) :
    qrOrthogonalFactor ((U : Matrix (Fin n) (Fin n) ℝ) * X) = U * qrOrthogonalFactor X := by
  have hU_unit : IsUnit (U : Matrix (Fin n) (Fin n) ℝ) :=
    ⟨⟨(U : Matrix (Fin n) (Fin n) ℝ), ((U⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ),
      by rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one],
      by rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]⟩, rfl⟩
  have hUX : IsUnit ((U : Matrix (Fin n) (Fin n) ℝ) * X) := hU_unit.mul hX
  have hrank : X.rank = n := by
    have hdet : X.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det X).mp hX).ne_zero
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  let R := (PaperLib.Matrix.thinQR le_rfl X).2
  have hX_eq : X = (qrOrthogonalFactor X : Matrix (Fin n) (Fin n) ℝ) * R := by
    rw [coe_qrOrthogonalFactor_of_isUnit hX]; exact (PaperLib.Matrix.thinQR_mul le_rfl X).symm
  have hUX_eq : (U : Matrix (Fin n) (Fin n) ℝ) * X =
      ((U * qrOrthogonalFactor X : Matrix.orthogonalGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) * R := by
    rw [Submonoid.coe_mul, Matrix.mul_assoc, ← hX_eq]
  have hthin := PaperLib.Matrix.thinQR_eq_of_factorization le_rfl
    (Matrix.IsUnitaryCols.of_mem_unitaryGroup (U * qrOrthogonalFactor X).property)
    (PaperLib.Matrix.thinQR_R_isUpperTriangular le_rfl X)
    (PaperLib.Matrix.thinQR_R_diag_pos le_rfl X hrank) hUX_eq
  apply Subtype.ext
  rw [coe_qrOrthogonalFactor_of_isUnit hUX, hthin]

/-- **Stewart (1980) QR characterization**: the orthogonal `Q`-factor of a standard `n × n` real
Gaussian matrix is distributed according to the Haar probability measure
`haarOrthogonalMeasure n`. -/
theorem map_qrOrthogonalFactor_stdGaussianMatrix (n : ℕ) :
    (TauCeti.Probability.stdGaussianMatrix n n).map qrOrthogonalFactor =
      haarOrthogonalMeasure n := by
  let ν : Measure (Matrix.orthogonalGroup (Fin n) ℝ) :=
    (TauCeti.Probability.stdGaussianMatrix n n).map qrOrthogonalFactor
  have hmeas : Measurable (qrOrthogonalFactor (n := n)) := measurable_qrOrthogonalFactor n
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have : ν.IsMulLeftInvariant := by
    refine ⟨fun U ↦ ?_⟩
    rw [Measure.map_map (measurable_const_mul U) hmeas]
    have hae : ((U * ·) ∘ qrOrthogonalFactor) =ᵐ[TauCeti.Probability.stdGaussianMatrix n n]
        (fun X ↦ qrOrthogonalFactor ((U : Matrix (Fin n) (Fin n) ℝ) * X)) := by
      filter_upwards [ae_isUnit_stdGaussianMatrix n] with X hX
      exact (qrOrthogonalFactor_mul_left U hX).symm
    rw [Measure.map_congr hae]
    have hmp := TauCeti.Probability.measurePreserving_mul_left_stdGaussianMatrix (n := n)
      (Q := (U : Matrix (Fin n) (Fin n) ℝ))
      ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 U.property)
    change (TauCeti.Probability.stdGaussianMatrix n n).map
        (qrOrthogonalFactor ∘ fun X ↦ (U : Matrix (Fin n) (Fin n) ℝ) * X) = ν
    rw [← Measure.map_map hmeas hmp.measurable, hmp.map_eq]
  exact eq_haarOrthogonalMeasure_of_isMulLeftInvariant n ν

end StewartQR

/-! ### Section 4: Normalized Gaussian column law and semi-orthogonal `k`-frames -/

section ColumnAndFrames

/-- Euclidean normalization of a vector `v : Fin n → ℝ`, returning `(‖WithLp.toLp 2 v‖)⁻¹ • v`
(and `0` when `v = 0`). -/
def colNormalize {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ :=
  (‖WithLp.toLp 2 v‖)⁻¹ • v

/-- Definitional unfolding of `colNormalize`. -/
theorem colNormalize_def {n : ℕ} (v : Fin n → ℝ) :
    colNormalize v = (‖WithLp.toLp 2 v‖)⁻¹ • v := by rfl

/-- Coordinatewise formula for `colNormalize`. -/
@[simp, grind =]
theorem colNormalize_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    colNormalize v i = (‖WithLp.toLp 2 v‖)⁻¹ * v i := by rfl

/-- Measurability of `colNormalize`. -/
@[fun_prop]
theorem measurable_colNormalize (n : ℕ) : Measurable (colNormalize (n := n)) :=
  (measurable_inv.comp
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).norm.measurable).smul measurable_id

/-- Positive scaling invariance of `colNormalize`. -/
theorem colNormalize_smul_of_pos {n : ℕ} {c : ℝ} (hc : 0 < c) (v : Fin n → ℝ) :
    colNormalize (c • v) = colNormalize v := by
  rw [colNormalize_def, colNormalize_def, WithLp.toLp_smul, norm_smul,
    Real.norm_of_nonneg hc.le, mul_inv_rev, smul_smul]
  ext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hc.ne']

/-- For `1 ≤ n` and invertible `X`, the first column of `qrOrthogonalFactor X` equals
`colNormalize (X.col 0)`. -/
theorem qrOrthogonalFactor_col_zero {n : ℕ} (hn : 1 ≤ n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsUnit X) :
    (qrOrthogonalFactor X : Matrix (Fin n) (Fin n) ℝ).col ⟨0, hn⟩ =
      colNormalize (X.col ⟨0, hn⟩) := by
  let j₀ : Fin n := ⟨0, hn⟩
  let Q : Matrix (Fin n) (Fin n) ℝ := (qrOrthogonalFactor X : Matrix (Fin n) (Fin n) ℝ)
  let R : Matrix (Fin n) (Fin n) ℝ := (PaperLib.Matrix.thinQR le_rfl X).2
  have hrank : X.rank = n := by
    have hdet : X.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det X).mp hX).ne_zero
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  have hR_tri : R.IsUpperTriangular := PaperLib.Matrix.thinQR_R_isUpperTriangular le_rfl X
  have hR_pos : 0 < R j₀ j₀ := PaperLib.Matrix.thinQR_R_diag_pos le_rfl X hrank j₀
  have hQR : Q * R = X := by
    rw [show Q = (PaperLib.Matrix.thinQR le_rfl X).1 from coe_qrOrthogonalFactor_of_isUnit hX]
    exact PaperLib.Matrix.thinQR_mul le_rfl X
  have hcol : X.col j₀ = R j₀ j₀ • Q.col j₀ := by
    ext i
    rw [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Matrix.col_apply, ← hQR, Matrix.mul_apply,
      Finset.sum_eq_single j₀]
    · rw [mul_comm]
    · intro k _ hk
      have hlt : j₀ < k := Nat.pos_of_ne_zero fun hk0 ↦ hk (Fin.ext hk0)
      rw [hR_tri hlt, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  rw [hcol, colNormalize_smul_of_pos hR_pos, colNormalize_def]
  have hnorm_sq : ‖WithLp.toLp 2 (Q.col j₀)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hQQ : (Qᵀ * Q) j₀ j₀ = 1 := by
      have hmem := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (qrOrthogonalFactor X).property
      change ((Qᵀ * Q) j₀ j₀) = (1 : Matrix (Fin n) (Fin n) ℝ) j₀ j₀
      rw [hmem, Matrix.one_apply_eq]
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Real.norm_eq_abs, sq_abs, sq] using hQQ
  have hnorm : ‖WithLp.toLp 2 (Q.col j₀)‖ = 1 := by
    nlinarith [norm_nonneg (WithLp.toLp 2 (Q.col j₀))]
  rw [hnorm, inv_one, one_smul]

private lemma map_col_stdGaussianMatrix {m n : ℕ} (j : Fin n) :
    (TauCeti.Probability.stdGaussianMatrix m n).map
        (fun X : Matrix (Fin m) (Fin n) ℝ ↦ X.col j) =
      Measure.pi fun _ : Fin m ↦ gaussianReal 0 1 := by
  have hcol := TauCeti.Probability.map_col_matrixNormalMeasure
    (0 : Matrix (Fin m) (Fin n) ℝ) Matrix.PosSemidef.one Matrix.PosSemidef.one j
  have hjj : (1 : Matrix (Fin n) (Fin n) ℝ) j j • (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by simp
  rw [← TauCeti.Probability.stdGaussianMatrix_def, hjj,
    show (WithLp.toLp 2 fun i : Fin m ↦ (0 : Matrix (Fin m) (Fin n) ℝ) i j) = 0 by
      ext i; rfl,
    multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian] at hcol
  have hof := congrArg (Measure.map (WithLp.ofLp (p := 2) (V := Fin m → ℝ))) hcol
  have hm_to : Measurable (fun X : Matrix (Fin m) (Fin n) ℝ ↦ WithLp.toLp 2 (X.col j)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ Matrix.measurable_apply)
  change Measure.map WithLp.ofLp
      (Measure.map (fun X ↦ WithLp.toLp 2 (X.col j))
        (TauCeti.Probability.stdGaussianMatrix m n)) =
    Measure.map WithLp.ofLp (Measure.map (WithLp.toLp 2) (Measure.pi fun _ ↦ gaussianReal 0 1))
      at hof
  rw [Measure.map_map (PiLp.continuous_ofLp 2 _).measurable hm_to,
    Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
      (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable] at hof
  simpa [Function.comp_def] using hof

private lemma mul_permMatrix_col {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (σ : Equiv.Perm (Fin m)) (k : Fin m) :
    (M * σ.permMatrix ℝ).col k = M.col (σ⁻¹ k) := by
  ext i
  simp only [Matrix.col_apply]
  have h1 : (M * σ.permMatrix ℝ) i k = ((M * σ.permMatrix ℝ) *ᵥ Pi.single k 1) i := by simp
  have h2 : (M * σ.permMatrix ℝ) *ᵥ Pi.single k 1 = M *ᵥ Pi.single (σ⁻¹ k) 1 := by
    rw [← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
    congr 1; funext r; simp [Pi.single_apply, Equiv.eq_symm_apply]
  rw [h1, h2]; simp

/-- Every column of a Haar-distributed `O(n)` matrix has the law of a normalized standard i.i.d.
Gaussian vector in `ℝ^n`. -/
theorem map_col_haarOrthogonalMeasure_eq_map_colNormalize (n : ℕ) (hn : 1 ≤ n) (j : Fin n) :
    (haarOrthogonalMeasure n).map
        (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ (Q : Matrix (Fin n) (Fin n) ℝ).col j) =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map colNormalize := by
  let j₀ : Fin n := ⟨0, hn⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap j j₀
  have hmp := measurePreserving_perm_right_haarOrthogonalMeasure σ
  have hcol_meas (k : Fin n) : Measurable
      (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ (Q : Matrix (Fin n) (Fin n) ℝ).col k) :=
    measurable_pi_iff.mpr fun r ↦ (continuous_subtypeVal.matrix_elem r k).measurable
  have hperm_eq :
      (haarOrthogonalMeasure n).map
          (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ (Q : Matrix (Fin n) (Fin n) ℝ).col j) =
        (haarOrthogonalMeasure n).map
          (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ (Q : Matrix (Fin n) (Fin n) ℝ).col j₀) := by
    conv_rhs => rw [← hmp.map_eq]
    rw [Measure.map_map (hcol_meas j₀) hmp.measurable]
    congr 1; funext Q; dsimp only [Function.comp_def]
    rw [Submonoid.coe_mul, mul_permMatrix_col]; simp [σ]
  rw [hperm_eq, ← map_qrOrthogonalFactor_stdGaussianMatrix n,
    Measure.map_map (hcol_meas j₀) (measurable_qrOrthogonalFactor n)]
  have hae :
      ((fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ (Q : Matrix (Fin n) (Fin n) ℝ).col j₀) ∘
          qrOrthogonalFactor) =ᵐ[TauCeti.Probability.stdGaussianMatrix n n]
        (fun X : Matrix (Fin n) (Fin n) ℝ ↦ colNormalize (X.col j₀)) := by
    filter_upwards [ae_isUnit_stdGaussianMatrix n] with X hX
    exact qrOrthogonalFactor_col_zero hn hX
  have hXcol_meas : Measurable (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X.col j₀) :=
    measurable_pi_iff.mpr fun r ↦ Matrix.measurable_apply
  rw [Measure.map_congr hae,
    show (fun X : Matrix (Fin n) (Fin n) ℝ ↦ colNormalize (X.col j₀)) =
      colNormalize ∘ (fun X ↦ X.col j₀) from rfl,
    ← Measure.map_map (measurable_colNormalize n) hXcol_meas, map_col_stdGaussianMatrix j₀]

/-- Selecting `k` distinct columns of an orthogonal matrix `Q ∈ O(m)` yields a matrix with
orthonormal columns (`IsUnitaryCols`). -/
theorem isUnitaryCols_submatrix_cols_of_mem_orthogonalGroup {m k : ℕ}
    (Q : Matrix.orthogonalGroup (Fin m) ℝ) (e : Fin k ↪ Fin m) :
    ((Q : Matrix (Fin m) (Fin m) ℝ).submatrix id e).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  have hQQ := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).1 Q.property
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.one_apply,
    e.injective.eq_iff] using congrFun (congrFun hQQ (e i)) (e j)

/-- Selecting any `k` distinct columns from a Haar-distributed `O(m)` matrix gives the same
distribution on `Matrix (Fin m) (Fin k) ℝ`. -/
theorem map_submatrix_cols_haarOrthogonalMeasure_eq {m k : ℕ} (e₁ e₂ : Fin k ↪ Fin m) :
    (haarOrthogonalMeasure m).map
        (fun Q : Matrix.orthogonalGroup (Fin m) ℝ ↦
          (Q : Matrix (Fin m) (Fin m) ℝ).submatrix id e₁) =
      (haarOrthogonalMeasure m).map
        (fun Q : Matrix.orthogonalGroup (Fin m) ℝ ↦
          (Q : Matrix (Fin m) (Fin m) ℝ).submatrix id e₂) := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair e₂ e₁ e₂.injective e₁.injective
  have hmp := measurePreserving_perm_right_haarOrthogonalMeasure σ
  have hsub_meas (e : Fin k ↪ Fin m) : Measurable
      (fun Q : Matrix.orthogonalGroup (Fin m) ℝ ↦
        (Q : Matrix (Fin m) (Fin m) ℝ).submatrix id e) :=
    (continuous_subtypeVal.matrix_submatrix id e).measurable
  conv_lhs => rw [← hmp.map_eq]
  rw [Measure.map_map (hsub_meas e₁) hmp.measurable]
  congr 1; funext Q; ext i j
  dsimp only [Function.comp_def, Matrix.submatrix_apply, id_eq]
  rw [Submonoid.coe_mul]
  have hcol := congrFun (mul_permMatrix_col (Q : Matrix (Fin m) (Fin m) ℝ) σ (e₁ j)) i
  simpa [Matrix.col_apply, ← hσ j] using hcol

end ColumnAndFrames

/-! ### Section 5: Haar column entry second moments and non-vacuity witnesses -/

section SecondMomentsAndWitnesses

private lemma integrable_entry_mul_entry (n : ℕ) (r s i : Fin n) :
    Integrable
      (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
        (Q : Matrix (Fin n) (Fin n) ℝ) r i * (Q : Matrix (Fin n) (Fin n) ℝ) s i)
      (haarOrthogonalMeasure n) :=
  ((continuous_subtypeVal.matrix_elem r i).mul
    (continuous_subtypeVal.matrix_elem s i)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **Second moments of Haar orthogonal column entries**: for `1 ≤ n` and `r s i : Fin n`,
`∫ Q, Q r i * Q s i ∂haarOrthogonalMeasure n = if r = s then (n : ℝ)⁻¹ else 0`. -/
theorem integral_entry_mul_entry_haarOrthogonalMeasure {n : ℕ} (hn : 1 ≤ n) (r s i : Fin n) :
    ∫ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      (Q : Matrix (Fin n) (Fin n) ℝ) r i * (Q : Matrix (Fin n) (Fin n) ℝ) s i
        ∂haarOrthogonalMeasure n =
      if r = s then (n : ℝ)⁻¹ else 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hrs : r = s
  · subst hrs; rw [ite_eq_left rfl]
    let g (a : Fin n) (Q : Matrix.orthogonalGroup (Fin n) ℝ) : ℝ :=
      (Q : Matrix (Fin n) (Fin n) ℝ) a i * (Q : Matrix (Fin n) (Fin n) ℝ) a i
    have hswap (a b : Fin n) :
        ∫ Q, g a Q ∂haarOrthogonalMeasure n = ∫ Q, g b Q ∂haarOrthogonalMeasure n := by
      let P : Matrix.orthogonalGroup (Fin n) ℝ :=
        ⟨(Equiv.swap a b).permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ (Equiv.swap a b)⟩
      rw [← integral_mul_left_eq_self (g a) P]
      refine integral_congr_ae (Filter.Eventually.of_forall fun Q ↦ ?_)
      have hrow : ((P * Q : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) a i =
          (Q : Matrix (Fin n) (Fin n) ℝ) b i := by
        rw [Submonoid.coe_mul]
        have hcol : (((Equiv.swap a b).permMatrix ℝ * (Q : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
            Pi.single i 1) a =
            ((Equiv.swap a b).permMatrix ℝ *ᵥ
              ((Q : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i 1)) a := by
          rw [Matrix.mulVec_mulVec]
        simpa [P, Matrix.mulVec_single_one, Matrix.permMatrix_mulVec] using hcol
      dsimp only [g]; rw [hrow]
    have hsum : ∑ a : Fin n, ∫ Q, g a Q ∂haarOrthogonalMeasure n = 1 := by
      rw [← integral_finsetSum Finset.univ fun a _ ↦ integrable_entry_mul_entry n a a i]
      have hpoint (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
          ∑ a : Fin n, (Q : Matrix (Fin n) (Fin n) ℝ) a i *
            (Q : Matrix (Fin n) (Fin n) ℝ) a i = 1 := by
        have hQQ := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 Q.property
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
          congrFun (congrFun hQQ i) i
      simp_rw [hpoint]; simp
    have hmul : (n : ℝ) * ∫ Q, g r Q ∂haarOrthogonalMeasure n = 1 := by
      calc (n : ℝ) * ∫ Q, g r Q ∂haarOrthogonalMeasure n
          = ∑ _a : Fin n, ∫ Q, g r Q ∂haarOrthogonalMeasure n := by simp
        _ = ∑ a : Fin n, ∫ Q, g a Q ∂haarOrthogonalMeasure n :=
            Finset.sum_congr rfl fun a _ ↦ hswap r a
        _ = 1 := hsum
    exact eq_inv_of_mul_eq_one_right (by simpa [g, hn0] using hmul)
  · rw [ite_eq_right hrs]
    let d : Fin n → ℝ := Function.update 1 r (-1)
    have hd : ∀ k, d k = 1 ∨ d k = -1 := fun k ↦ by
      by_cases hk : k = r
      · subst hk; right; simp [d]
      · left; simp [d, hk]
    let D : Matrix.orthogonalGroup (Fin n) ℝ := ⟨Matrix.diagonal d, diagonal_mem_orthogonalGroup hd⟩
    have heq :
        ∫ Q : Matrix.orthogonalGroup (Fin n) ℝ,
          (Q : Matrix (Fin n) (Fin n) ℝ) r i * (Q : Matrix (Fin n) (Fin n) ℝ) s i
            ∂haarOrthogonalMeasure n =
          - ∫ Q : Matrix.orthogonalGroup (Fin n) ℝ,
            (Q : Matrix (Fin n) (Fin n) ℝ) r i * (Q : Matrix (Fin n) (Fin n) ℝ) s i
              ∂haarOrthogonalMeasure n := by
      rw [← integral_neg]
      conv_lhs =>
        rw [← integral_mul_left_eq_self
          (fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
            (Q : Matrix (Fin n) (Fin n) ℝ) r i * (Q : Matrix (Fin n) (Fin n) ℝ) s i) D]
      refine integral_congr_ae (Filter.Eventually.of_forall fun Q ↦ ?_)
      simp [D, Submonoid.coe_mul, Matrix.diagonal_mul, d, Ne.symm hrs]
    linarith

/-- Squared-entry Haar expectation corollary:
`∫ Q, (Q r i)^2 ∂haarOrthogonalMeasure n = n⁻¹`. -/
theorem integral_entry_sq_haarOrthogonalMeasure {n : ℕ} (hn : 1 ≤ n) (r i : Fin n) :
    ∫ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      (Q : Matrix (Fin n) (Fin n) ℝ) r i ^ 2 ∂haarOrthogonalMeasure n = (n : ℝ)⁻¹ := by
  simpa [sq] using integral_entry_mul_entry_haarOrthogonalMeasure hn r r i

/-- Non-vacuity `Fin 1` witness for `qrOrthogonalFactor`, `colNormalize`, `O(1)` non-triviality,
and the `O(1)` entry second moment. -/
theorem haarQR_fin_one_witness :
    IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧ IsUnit (-1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      qrOrthogonalFactor (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      (qrOrthogonalFactor (-1 : Matrix (Fin 1) (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) = -1 ∧
      qrOrthogonalFactor (-1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 1 ∧
      colNormalize (fun _ : Fin 1 ↦ (-3 : ℝ)) = (fun _ ↦ -1) ∧
      ∫ Q : Matrix.orthogonalGroup (Fin 1) ℝ, (Q : Matrix (Fin 1) (Fin 1) ℝ) 0 0 *
        (Q : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ∂haarOrthogonalMeasure 1 = 1 := by
  have h1_unit : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ) := isUnit_one
  have hm1_unit : IsUnit (-1 : Matrix (Fin 1) (Fin 1) ℝ) := isUnit_one.neg
  have htri : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsUpperTriangular := fun _ _ h ↦ absurd h (by omega)
  have h1_qr : qrOrthogonalFactor (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    apply Subtype.ext; rw [coe_qrOrthogonalFactor_of_isUnit h1_unit]
    exact congrArg Prod.fst <| PaperLib.Matrix.thinQR_eq_of_factorization le_rfl
      (Matrix.isUnitaryCols_one (m := Fin 1) (𝕜 := ℝ)) htri
      (fun _ ↦ by simp) (by simp : (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 * 1)
  have hm1_qr :
      (qrOrthogonalFactor (-1 : Matrix (Fin 1) (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) = -1 := by
    rw [coe_qrOrthogonalFactor_of_isUnit hm1_unit]
    have hU : (-1 : Matrix (Fin 1) (Fin 1) ℝ).IsUnitaryCols := by
      rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]; simp
    exact congrArg Prod.fst <| PaperLib.Matrix.thinQR_eq_of_factorization le_rfl hU htri
      (fun _ ↦ by simp) (by simp : (-1 : Matrix (Fin 1) (Fin 1) ℝ) = (-1) * 1)
  have hne : qrOrthogonalFactor (-1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 1 := by
    intro heq
    have h00 := congrFun (congrFun (congrArg Subtype.val heq) 0) 0
    rw [hm1_qr, Submonoid.coe_one] at h00; norm_num at h00
  have hcol : colNormalize (fun _ : Fin 1 ↦ (-3 : ℝ)) = (fun _ ↦ -1) := by
    ext i; rw [colNormalize_apply, EuclideanSpace.norm_eq]; simp
  have hmom : ∫ Q : Matrix.orthogonalGroup (Fin 1) ℝ, (Q : Matrix (Fin 1) (Fin 1) ℝ) 0 0 *
      (Q : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ∂haarOrthogonalMeasure 1 = 1 := by
    rw [integral_entry_mul_entry_haarOrthogonalMeasure le_rfl 0 0 0]; simp
  exact ⟨h1_unit, hm1_unit, h1_qr, hm1_qr, hne, hcol, hmom⟩

/-- Non-vacuity `Fin 2` witness on `A = !![3, 0; 4, 2]`: evaluates `qrOrthogonalFactor A`,
`colNormalize (A.col 0)`, column normalization agreement, and `O(2)` entry second moments. -/
theorem haarQR_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![3, 0; 4, 2]
    let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, -4 / 5; 4 / 5, 3 / 5]
    IsUnit A ∧ (qrOrthogonalFactor A : Matrix (Fin 2) (Fin 2) ℝ) = Q₀ ∧
      colNormalize (A.col 0) = ![3 / 5, 4 / 5] ∧
      (qrOrthogonalFactor A : Matrix (Fin 2) (Fin 2) ℝ).col 0 = colNormalize (A.col 0) ∧
      (∫ Q : Matrix.orthogonalGroup (Fin 2) ℝ, (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 *
        (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ∂haarOrthogonalMeasure 2 = 1 / 2) ∧
      (∫ Q : Matrix.orthogonalGroup (Fin 2) ℝ, (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 *
        (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ∂haarOrthogonalMeasure 2 = 0) := by
  intro A Q₀
  let R₀ : Matrix (Fin 2) (Fin 2) ℝ := !![5, 8 / 5; 0, 6 / 5]
  have hA_unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr (by
    rw [Matrix.det_fin_two]; norm_num [A]))
  have hQ₀_unit : Q₀.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hR₀_tri : R₀.IsUpperTriangular := by
    intro i j hij; change j < i at hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
  have hR₀_pos : ∀ j : Fin 2, 0 < R₀ j j := fun j ↦ by
    fin_cases j <;> dsimp [R₀] <;> norm_num
  have hAR : A = Q₀ * R₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Q₀, R₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hqr : (qrOrthogonalFactor A : Matrix (Fin 2) (Fin 2) ℝ) = Q₀ := by
    rw [coe_qrOrthogonalFactor_of_isUnit hA_unit]
    exact congrArg Prod.fst
      (PaperLib.Matrix.thinQR_eq_of_factorization le_rfl hQ₀_unit hR₀_tri hR₀_pos hAR)
  have hcol0 : colNormalize (A.col 0) = ![3 / 5, 4 / 5] := by
    have hnorm : ‖WithLp.toLp 2 (A.col 0)‖ = 5 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hsq : ‖(WithLp.toLp 2 (A.col 0)) 0‖ ^ 2 + ‖(WithLp.toLp 2 (A.col 0)) 1‖ ^ 2 = 25 := by
        simp [A]; norm_num
      rw [hsq, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ext i; rw [colNormalize_apply, hnorm]; fin_cases i <;> simp [A] <;> norm_num
  have hm00 : ∫ Q : Matrix.orthogonalGroup (Fin 2) ℝ, (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 *
      (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ∂haarOrthogonalMeasure 2 = 1 / 2 := by
    rw [integral_entry_mul_entry_haarOrthogonalMeasure (by decide) 0 0 0]; norm_num
  have hm01 : ∫ Q : Matrix.orthogonalGroup (Fin 2) ℝ, (Q : Matrix (Fin 2) (Fin 2) ℝ) 0 0 *
      (Q : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ∂haarOrthogonalMeasure 2 = 0 := by
    rw [integral_entry_mul_entry_haarOrthogonalMeasure (by decide) 0 1 0]; simp
  exact ⟨hA_unit, hqr, hcol0, qrOrthogonalFactor_col_zero (by decide) hA_unit, hm00, hm01⟩

end SecondMomentsAndWitnesses

end ProbabilityTheory

end
