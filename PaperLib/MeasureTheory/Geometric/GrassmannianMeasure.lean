module

public import PaperLib.MeasureTheory.Geometric.ProjectionGrassmannian
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TauCeti.Topology.Instances.Matrix

import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.MatrixNormal.PDF
import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# Invariant Haar Measure on the Projection Grassmannian and Gaussian Column-Span Pushforward

This module constructs the canonical $O(n)$-invariant Haar probability measure on
`MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k`, proves its uniqueness and
orthogonal-complement invariance, and establishes the Gaussian column-span pushforward theorem:

1. **Normalized Haar probability measure on $O(n)$**: `orthogonalHaarProbMeasure n`
   (`Measure.haarMeasure ⊤`) with Haar, probability, left/right/inversion invariance, uniqueness
   (`eq_orthogonalHaarProbMeasure_of_isMulLeftInvariant`), and `orthToLinearIsometryEquiv`.
2. **Canonical $O(n)$-action on `projectionGrassmannian`**: `orthConjProj Q P` (`U ∘L P ∘L U⁻¹`),
   joint continuity, measurability, group action laws, range formula `range_orthConjProj`,
   standard coordinate `k`-plane projection `stdCoordProj n k hk`, and transitivity
   (`exists_orthConjProj_eq`).
3. **Invariant Grassmannian probability measure**: `grassmannianMeasure n k hk`, probability mass,
   `measurePreserving_orthConjProj`, uniqueness (`eq_grassmannianMeasure_of_orthInvariant`), and
   orthogonal-complement invariance (`orthComplProjEquiv`, `measurePreserving_orthComplProj`).
4. **Gaussian column-span pushforward theorem**: `stdGaussianMatrixMeasure n k` (from `Measure.pi`
   of `ProbabilityTheory.gaussianReal 0 1`, bridged to
   `TauCeti.Probability.pi_gaussianReal_eq_withDensity`), left $O(n)$-invariance, almost-sure full
   column rank via `TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus` on the leading `k × k`
   minor, and `rangeProjOrStd n k hk` pushing forward `stdGaussianMatrixMeasure n k` to
   `grassmannianMeasure n k hk`.
5. **Planar witness (`n = 2, k = 1`)**: non-triviality, identification of `stdCoordProj 2 1` with
   `planarHorizontalProj`, horizontal/vertical swapping by `orthComplProjEquiv 2 1`, and unit mass
   of `grassmannianMeasure 2 1`.

## Main declarations

- `MeasureTheory.orthogonalHaarProbMeasure`,
  `MeasureTheory.eq_orthogonalHaarProbMeasure_of_isMulLeftInvariant`,
  `MeasureTheory.orthToLinearIsometryEquiv`, `MeasureTheory.orthConjProj`,
  `MeasureTheory.stdCoordProj`, `MeasureTheory.exists_orthConjProj_eq`
- `MeasureTheory.grassmannianMeasure`, `MeasureTheory.measurePreserving_orthConjProj`,
  `MeasureTheory.eq_grassmannianMeasure_of_orthInvariant`, `MeasureTheory.orthComplProjEquiv`,
  `MeasureTheory.measurePreserving_orthComplProj`
- `MeasureTheory.stdGaussianMatrixMeasure`,
  `MeasureTheory.stdGaussianMatrixMeasure_eq_withDensity`,
  `MeasureTheory.measurePreserving_mul_stdGaussianMatrixMeasure`,
  `MeasureTheory.ae_finrank_range_stdGaussianMatrixMeasure`, `MeasureTheory.rangeProjOrStd`,
  `MeasureTheory.measurable_rangeProjOrStd`,
  `MeasureTheory.map_rangeProjOrStd_stdGaussianMatrixMeasure_eq_grassmannianMeasure`
- `MeasureTheory.stdCoordProj_two_one_eq_planarHorizontalProj`,
  `MeasureTheory.orthComplProjEquiv_stdCoordProj_two_one`,
  `MeasureTheory.orthComplProjEquiv_planarVerticalProj`,
  `MeasureTheory.nontrivial_projectionGrassmannian_fin_two_one`,
  `MeasureTheory.grassmannianMeasure_two_one_univ`
-/

@[expose] public section

noncomputable section

open Set Module Topology
open scoped InnerProductSpace ENNReal Matrix

namespace MeasureTheory

/-! ### 1. Normalized Haar Probability Measure on $O(n)$ -/

section OrthogonalHaar

/-- `Matrix.orthogonalGroup (Fin n) ℝ` inherits second-countability from `Matrix`. -/
instance instSecondCountableTopologyOrthogonalGroup (n : ℕ) :
    SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) :=
  TopologicalSpace.secondCountableTopology_induced _ (Matrix (Fin n) (Fin n) ℝ) Subtype.val

/-- `Matrix.orthogonalGroup (Fin n) ℝ` carries the Borel `σ`-algebra of its subspace topology. -/
instance instBorelSpaceOrthogonalGroup (n : ℕ) :
    BorelSpace (Matrix.orthogonalGroup (Fin n) ℝ) :=
  Subtype.borelSpace _

/-- Multiplication on `Matrix.orthogonalGroup (Fin n) ℝ` is jointly Borel measurable. -/
instance instMeasurableMul₂OrthogonalGroup (n : ℕ) :
    MeasurableMul₂ (Matrix.orthogonalGroup (Fin n) ℝ) :=
  ContinuousMul.measurableMul₂

/-- Inversion on `Matrix.orthogonalGroup (Fin n) ℝ` is Borel measurable. -/
instance instMeasurableInvOrthogonalGroup (n : ℕ) :
    MeasurableInv (Matrix.orthogonalGroup (Fin n) ℝ) :=
  ⟨continuous_inv.measurable⟩

/-- The normalized Haar probability measure on the compact orthogonal group
`Matrix.orthogonalGroup (Fin n) ℝ`, defined as `Measure.haarMeasure ⊤`. -/
def orthogonalHaarProbMeasure (n : ℕ) : Measure (Matrix.orthogonalGroup (Fin n) ℝ) :=
  Measure.haarMeasure
    (⊤ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin n) ℝ))

/-- Definitional unfolding of `MeasureTheory.orthogonalHaarProbMeasure`. -/
theorem orthogonalHaarProbMeasure_def (n : ℕ) :
    orthogonalHaarProbMeasure n =
      Measure.haarMeasure
        (⊤ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin n) ℝ)) := rfl

/-- `orthogonalHaarProbMeasure n` is a Haar measure on `O(n)`. -/
instance instIsHaarMeasureOrthogonalHaarProbMeasure (n : ℕ) :
    (orthogonalHaarProbMeasure n).IsHaarMeasure := by
  rw [orthogonalHaarProbMeasure_def]; infer_instance

/-- `orthogonalHaarProbMeasure n` is a probability measure on `O(n)`. -/
instance instIsProbabilityMeasureOrthogonalHaarProbMeasure (n : ℕ) :
    IsProbabilityMeasure (orthogonalHaarProbMeasure n) where
  measure_univ := by
    rw [orthogonalHaarProbMeasure_def, ← TopologicalSpace.PositiveCompacts.coe_top
      (α := Matrix.orthogonalGroup (Fin n) ℝ)]
    exact Measure.haarMeasure_self

/-- `orthogonalHaarProbMeasure n` is left-translation invariant on `O(n)`. -/
instance instIsMulLeftInvariantOrthogonalHaarProbMeasure (n : ℕ) :
    (orthogonalHaarProbMeasure n).IsMulLeftInvariant := inferInstance

/-- `orthogonalHaarProbMeasure n` is right-translation invariant on `O(n)`. -/
instance instIsMulRightInvariantOrthogonalHaarProbMeasure (n : ℕ) :
    (orthogonalHaarProbMeasure n).IsMulRightInvariant :=
  Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (orthogonalHaarProbMeasure n)

/-- `orthogonalHaarProbMeasure n` is inversion-invariant on `O(n)`. -/
instance instIsInvInvariantOrthogonalHaarProbMeasure (n : ℕ) :
    (orthogonalHaarProbMeasure n).IsInvInvariant :=
  Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure (orthogonalHaarProbMeasure n)

/-- Any left-invariant probability measure on `Matrix.orthogonalGroup (Fin n) ℝ` coincides with
`orthogonalHaarProbMeasure n`. -/
theorem eq_orthogonalHaarProbMeasure_of_isMulLeftInvariant (n : ℕ)
    (ν : Measure (Matrix.orthogonalGroup (Fin n) ℝ))
    [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] :
    ν = orthogonalHaarProbMeasure n :=
  Measure.isMulLeftInvariant_eq_of_measure_univ_eq ν (orthogonalHaarProbMeasure n) (by simp)

/-- Canonical linear isometry equivalence of `EuclideanSpace ℝ (Fin n)` associated with an
orthogonal matrix `Q ∈ Matrix.orthogonalGroup (Fin n) ℝ`. -/
def orthToLinearIsometryEquiv {n : ℕ} :
    Matrix.orthogonalGroup (Fin n) ℝ →*
      (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv.toMonoidHom

/-- Definitional unfolding of `MeasureTheory.orthToLinearIsometryEquiv`. -/
theorem orthToLinearIsometryEquiv_def {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthToLinearIsometryEquiv Q = Matrix.UnitaryGroup.toLinearIsometryEquiv Q := rfl

/-- Evaluation of `orthToLinearIsometryEquiv Q` on a Euclidean vector `x`. -/
@[simp, grind =]
theorem orthToLinearIsometryEquiv_apply {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    orthToLinearIsometryEquiv Q x = WithLp.toLp 2 ((Q : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv_apply Q x

/-- Action of `orthToLinearIsometryEquiv Q` on a standard basis vector. -/
theorem orthToLinearIsometryEquiv_single {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (j : Fin n) :
    orthToLinearIsometryEquiv Q (EuclideanSpace.single j 1) =
      WithLp.toLp 2 ((Q : Matrix (Fin n) (Fin n) ℝ).col j) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv_single Q j

/-- Injectivity of `orthToLinearIsometryEquiv`. -/
theorem orthToLinearIsometryEquiv_injective (n : ℕ) :
    Function.Injective (orthToLinearIsometryEquiv (n := n)) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv.injective

/-- Every linear isometry equivalence of `EuclideanSpace ℝ (Fin n)` arises from an orthogonal
matrix. -/
theorem orthToLinearIsometryEquiv_surjective (n : ℕ) :
    Function.Surjective (orthToLinearIsometryEquiv (n := n)) :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv.surjective

/-- Operator-norm continuity of `Q ↦ (orthToLinearIsometryEquiv Q).toContinuousLinearMap`. -/
@[continuity, fun_prop]
theorem continuous_orthToLinearIsometryEquiv (n : ℕ) :
    Continuous fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦
      (orthToLinearIsometryEquiv Q).toContinuousLinearMap :=
  Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv.congr fun _ ↦
    ContinuousLinearMap.ext fun _ ↦ rfl

end OrthogonalHaar

/-! ### 2. Canonical $O(n)$-Action on the Projection Grassmannian -/

section OrthAction

private lemma starProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {W₁ W₂ : Submodule ℝ E} (h : W₁ = W₂) :
    W₁.starProjection = W₂.starProjection := by subst h; rfl

/-- Orthogonal conjugation preserves membership in `projectionGrassmannian`. -/
theorem orthConj_mem_projectionGrassmannian {n k : ℕ}
    (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    {P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hP : P ∈ projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    (orthToLinearIsometryEquiv Q).toContinuousLinearMap.comp
        (P.comp (orthToLinearIsometryEquiv Q).symm.toContinuousLinearMap) ∈
      projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k := by
  let U := orthToLinearIsometryEquiv Q
  refine ⟨?_, ?_, ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪U (P (U.symm x)), y⟫_ℝ = ⟪x, U (P (U.symm y))⟫_ℝ
    calc ⟪U (P (U.symm x)), y⟫_ℝ = ⟪P (U.symm x), U.symm y⟫_ℝ := U.inner_map_eq_flip _ _
      _ = ⟪U.symm x, P (U.symm y)⟫_ℝ :=
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP.1) (U.symm x) (U.symm y)
      _ = ⟪U (U.symm x), U (P (U.symm y))⟫_ℝ := (U.inner_map_map _ _).symm
      _ = ⟪x, U (P (U.symm y))⟫_ℝ := by rw [U.apply_symm_apply]
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    have hPP : P (P (U.symm x)) = P (U.symm x) := congr($(hP.2.1.eq) (U.symm x))
    change U (P (U.symm (U (P (U.symm x))))) = U (P (U.symm x))
    rw [U.symm_apply_apply, hPP]
  · rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm',
      ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_assoc]
    have hlin : U.symm.toContinuousLinearMap.toLinearMap.comp
        U.toContinuousLinearMap.toLinearMap = LinearMap.id := by ext x; simp
    rw [hlin, LinearMap.comp_id]; exact hP.2.2

/-- Canonical conjugation action of `Q ∈ Matrix.orthogonalGroup (Fin n) ℝ` on
`projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k`, sending `P` to `U ∘L P ∘L U⁻¹`. -/
def orthConjProj {n k : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k :=
  ⟨(orthToLinearIsometryEquiv Q).toContinuousLinearMap.comp
      (P.val.comp (orthToLinearIsometryEquiv Q).symm.toContinuousLinearMap),
    orthConj_mem_projectionGrassmannian Q P.property⟩

/-- Underlying continuous linear endomorphism of `orthConjProj Q P`. -/
theorem coe_orthConjProj {n k : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    (orthConjProj Q P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      (orthToLinearIsometryEquiv Q).toContinuousLinearMap.comp
        (P.val.comp (orthToLinearIsometryEquiv Q).symm.toContinuousLinearMap) := rfl

/-- Pointwise evaluation of `orthConjProj Q P`. -/
@[simp, grind =]
theorem orthConjProj_apply {n k : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    (x : EuclideanSpace ℝ (Fin n)) :
    (orthConjProj Q P).val x =
      orthToLinearIsometryEquiv Q (P.val ((orthToLinearIsometryEquiv Q).symm x)) := rfl

/-- The identity matrix acts trivially under `orthConjProj`. -/
@[simp, grind =]
theorem orthConjProj_one {n k : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    orthConjProj (1 : Matrix.orthogonalGroup (Fin n) ℝ) P = P := by
  apply Subtype.ext; refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [orthConjProj_apply, map_one]; rfl

/-- Multiplicativity of `orthConjProj`. -/
@[simp, grind =]
theorem orthConjProj_mul {n k : ℕ} (Q₁ Q₂ : Matrix.orthogonalGroup (Fin n) ℝ)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    orthConjProj (Q₁ * Q₂) P = orthConjProj Q₁ (orthConjProj Q₂ P) := by
  apply Subtype.ext; refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [orthConjProj_apply, orthConjProj_apply, orthConjProj_apply, map_mul]; rfl

/-- Left inverse cancellation for `orthConjProj`. -/
@[simp, grind =]
theorem orthConjProj_inv_orthConjProj {n k : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    orthConjProj Q⁻¹ (orthConjProj Q P) = P := by
  rw [← orthConjProj_mul, inv_mul_cancel, orthConjProj_one]

/-- Right inverse cancellation for `orthConjProj`. -/
@[simp, grind =]
theorem orthConjProj_orthConjProj_inv {n k : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    orthConjProj Q (orthConjProj Q⁻¹ P) = P := by
  rw [← orthConjProj_mul, mul_inv_cancel, orthConjProj_one]

/-- The `MulAction` of `Matrix.orthogonalGroup (Fin n) ℝ` on
`projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k` induced by `orthConjProj`. -/
instance instMulActionOrthogonalGroupProjectionGrassmannian (n k : ℕ) :
    MulAction (Matrix.orthogonalGroup (Fin n) ℝ)
      (projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) where
  smul := orthConjProj
  one_smul := orthConjProj_one
  mul_smul := orthConjProj_mul

/-- Range formula for `orthConjProj Q P`: its image is `(range P).map U.toLinearMap`. -/
theorem range_orthConjProj {n k : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    LinearMap.range (orthConjProj Q P).val.toLinearMap =
      (LinearMap.range P.val.toLinearMap).map (orthToLinearIsometryEquiv Q).toLinearMap := by
  ext v
  simp only [LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe,
    orthConjProj_apply]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨P.val ((orthToLinearIsometryEquiv Q).symm x),
      ⟨(orthToLinearIsometryEquiv Q).symm x, rfl⟩, hx⟩, ?_⟩
  rintro ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨orthToLinearIsometryEquiv Q x, by rw [LinearIsometryEquiv.symm_apply_apply]; rfl⟩

/-- Joint continuity of `(Q, P) ↦ orthConjProj Q P`. -/
@[continuity, fun_prop]
theorem continuous_orthConjProj (n k : ℕ) :
    Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
      projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k ↦ orthConjProj p.1 p.2 := by
  refine continuous_induced_rng.2 ?_
  have h1 := (continuous_orthToLinearIsometryEquiv n).comp
    (continuous_fst (X := Matrix.orthogonalGroup (Fin n) ℝ)
      (Y := projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k))
  have h2 := continuous_subtypeVal.comp
    (continuous_snd (X := Matrix.orthogonalGroup (Fin n) ℝ)
      (Y := projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k))
  have h3 := (continuous_orthToLinearIsometryEquiv n).comp
    (continuous_inv.comp (continuous_fst (X := Matrix.orthogonalGroup (Fin n) ℝ)
      (Y := projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)))
  refine (h1.mul (h2.mul h3)).congr fun p ↦ ContinuousLinearMap.ext fun x ↦ ?_
  change (orthToLinearIsometryEquiv p.1) (p.2.val ((orthToLinearIsometryEquiv p.1⁻¹) x)) =
    (orthToLinearIsometryEquiv p.1) (p.2.val ((orthToLinearIsometryEquiv p.1).symm x))
  rw [map_inv, LinearIsometryEquiv.coe_inv]

/-- Continuity of `P ↦ orthConjProj Q P` for fixed `Q ∈ O(n)`. -/
@[continuity, fun_prop]
theorem continuous_orthConjProj_right {n k : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    Continuous (orthConjProj (k := k) Q) :=
  (continuous_orthConjProj n k).comp (continuous_const.prodMk continuous_id)

/-- Continuity of `Q ↦ orthConjProj Q P` for fixed `P ∈ Gr_k(ℝ^n)`. -/
@[continuity, fun_prop]
theorem continuous_orthConjProj_left {n k : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    Continuous fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ orthConjProj Q P :=
  (continuous_orthConjProj n k).comp (continuous_id.prodMk continuous_const)

/-- Joint Borel measurability of `(Q, P) ↦ orthConjProj Q P`. -/
@[fun_prop]
theorem measurable_orthConjProj (n k : ℕ) :
    Measurable fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
      projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k ↦ orthConjProj p.1 p.2 :=
  (continuous_orthConjProj n k).measurable

/-- Borel measurability of `P ↦ orthConjProj Q P` for fixed `Q ∈ O(n)`. -/
@[fun_prop]
theorem measurable_orthConjProj_right {n k : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    Measurable (orthConjProj (k := k) Q) :=
  (continuous_orthConjProj_right Q).measurable

/-- Borel measurability of `Q ↦ orthConjProj Q P` for fixed `P ∈ Gr_k(ℝ^n)`. -/
@[fun_prop]
theorem measurable_orthConjProj_left {n k : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    Measurable fun Q : Matrix.orthogonalGroup (Fin n) ℝ ↦ orthConjProj Q P :=
  (continuous_orthConjProj_left P).measurable

/-- Standard coordinate `k`-plane in `EuclideanSpace ℝ (Fin n)`, spanned by the first `k`
standard basis vectors. -/
def stdCoordSubspace (n k : ℕ) (hk : k ≤ n) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range fun i : Fin k ↦ EuclideanSpace.single (Fin.castLE hk i) (1 : ℝ))

/-- The standard coordinate `k`-plane has dimension `k`. -/
theorem finrank_stdCoordSubspace (n k : ℕ) (hk : k ≤ n) :
    Module.finrank ℝ (stdCoordSubspace n k hk) = k := by
  have hli : LinearIndependent ℝ (fun i : Fin k ↦
      EuclideanSpace.single (Fin.castLE hk i) (1 : ℝ)) := by
    convert (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.comp
      (Fin.castLE hk) (Fin.castLE_injective hk) using 1
    funext i; simp [EuclideanSpace.basisFun_apply]
  rw [stdCoordSubspace, finrank_span_eq_card hli, Fintype.card_fin]

/-- Standard coordinate `k`-plane orthogonal projection in
`projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k`. -/
def stdCoordProj (n k : ℕ) (hk : k ≤ n) :
    projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k :=
  ⟨(stdCoordSubspace n k hk).starProjection,
    starProjection_mem_projectionGrassmannian_iff.mpr (finrank_stdCoordSubspace n k hk)⟩

/-- Definitional characterization of the underlying operator of `stdCoordProj n k hk`. -/
theorem coe_stdCoordProj (n k : ℕ) (hk : k ≤ n) :
    (stdCoordProj n k hk : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      (stdCoordSubspace n k hk).starProjection := rfl

/-- The range of `stdCoordProj n k hk` is `stdCoordSubspace n k hk`. -/
@[simp]
theorem range_stdCoordProj (n k : ℕ) (hk : k ≤ n) :
    LinearMap.range (stdCoordProj n k hk).val.toLinearMap = stdCoordSubspace n k hk :=
  Submodule.range_starProjection (stdCoordSubspace n k hk)

/-- Coordinatewise formula for `stdCoordProj n k hk`: keeps indices `i < k` and zeroes `k ≤ i`. -/
theorem stdCoordProj_apply_ofLp (n k : ℕ) (hk : k ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ((stdCoordProj n k hk).val x).ofLp i = if i.val < k then x.ofLp i else 0 := by
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j : Fin n ↦
    if j.val < k then x.ofLp j else 0
  have hy_mem : y ∈ stdCoordSubspace n k hk := by
    have hy_eq : y = ∑ j : Fin k, x.ofLp (Fin.castLE hk j) •
        EuclideanSpace.single (Fin.castLE hk j) (1 : ℝ) := by
      apply WithLp.ofLp_injective 2; funext j
      simp only [y, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
      by_cases hj : j.val < k
      · rw [ite_eq_left hj, Finset.sum_eq_single ⟨j.val, hj⟩]
        · simp
        · intro b _ hb
          have hne : j ≠ Fin.castLE hk b := fun h ↦
            hb (Fin.ext (by simpa [Fin.ext_iff] using h.symm))
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [ite_eq_right hj, Finset.sum_eq_zero]
        intro b _
        have hne : j ≠ Fin.castLE hk b := fun h ↦ hj (by simp [h])
        simp [hne]
    rw [hy_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hy_orth : ∀ u ∈ stdCoordSubspace n k hk, ⟪x - y, u⟫_ℝ = 0 := by
    intro u hu; rw [stdCoordSubspace] at hu
    induction hu using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨j, rfl⟩
      rw [EuclideanSpace.inner_single_right, one_mul]; simp [y, j.isLt]
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
  rw [coe_stdCoordProj, Submodule.eq_starProjection_of_mem_of_inner_eq_zero hy_mem hy_orth]

private lemma orthonormalBasis_split {n k : ℕ} (hk : k ≤ n)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hW : Module.finrank ℝ W = k) :
    ∃ B : OrthonormalBasis (Fin k ⊕ Fin (n - k)) ℝ (EuclideanSpace ℝ (Fin n)),
      ∀ i : Fin k, B (Sum.inl i) ∈ W := by
  have hW_orth : Module.finrank ℝ Wᗮ = n - k := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace_fin, hW] at hsum; omega
  let bW := (stdOrthonormalBasis ℝ W).reindex (finCongr hW)
  let bO := (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hW_orth)
  let v : Fin k ⊕ Fin (n - k) → EuclideanSpace ℝ (Fin n) :=
    Sum.elim (fun i ↦ (bW i : EuclideanSpace ℝ (Fin n)))
      (fun j ↦ (bO j : EuclideanSpace ℝ (Fin n)))
  have hv : Orthonormal ℝ v := by
    refine ⟨fun x ↦ ?_, fun x y hne ↦ ?_⟩
    · rcases x with i | j; exacts [bW.orthonormal.1 i, bO.orthonormal.1 j]
    · rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂
      · exact bW.orthonormal.2 fun h ↦ hne (congrArg Sum.inl h)
      · exact (Submodule.mem_orthogonal W _).mp (bO j₂).property (bW i₁) (bW i₁).property
      · rw [real_inner_comm]; exact (Submodule.mem_orthogonal W _).mp (bO j₁).property (bW i₂)
          (bW i₂).property
      · exact bO.orthonormal.2 fun h ↦ hne (congrArg Sum.inr h)
  have hspan_top : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, finrank_euclideanSpace_fin]; omega
  refine ⟨OrthonormalBasis.mk hv hspan_top, fun i ↦ ?_⟩
  rw [OrthonormalBasis.coe_mk]; exact (bW i).property

/-- **Transitivity of $O(n)$ on the projection Grassmannian**: for any two rank-`k` orthogonal
projections `P₁, P₂`, there exists `Q ∈ Matrix.orthogonalGroup (Fin n) ℝ` such that
`orthConjProj Q P₁ = P₂`. -/
theorem exists_orthConjProj_eq {n k : ℕ}
    (P₁ P₂ : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    ∃ Q : Matrix.orthogonalGroup (Fin n) ℝ, orthConjProj Q P₁ = P₂ := by
  have hk : k ≤ n := by
    simpa [finrank_euclideanSpace_fin] using le_finrank_of_mem_projectionGrassmannian P₁.property
  let W₁ := LinearMap.range P₁.val.toLinearMap
  let W₂ := LinearMap.range P₂.val.toLinearMap
  have hW₁ : Module.finrank ℝ W₁ = k := finrank_range_of_mem_projectionGrassmannian P₁.property
  have hW₂ : Module.finrank ℝ W₂ = k := finrank_range_of_mem_projectionGrassmannian P₂.property
  obtain ⟨B₁, hB₁⟩ := orthonormalBasis_split hk W₁ hW₁
  obtain ⟨B₂, hB₂⟩ := orthonormalBasis_split hk W₂ hW₂
  let U := B₁.equiv B₂ (Equiv.refl _)
  obtain ⟨Q, hQ⟩ := orthToLinearIsometryEquiv_surjective n U
  have hspan (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hW : Module.finrank ℝ W = k)
      (B : OrthonormalBasis (Fin k ⊕ Fin (n - k)) ℝ (EuclideanSpace ℝ (Fin n)))
      (hB : ∀ i : Fin k, B (Sum.inl i) ∈ W) :
      Submodule.span ℝ (Set.range fun i : Fin k ↦ B (Sum.inl i)) = W := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩; exact hB i
    · have hli : LinearIndependent ℝ (fun i : Fin k ↦ B (Sum.inl i)) :=
        B.toBasis.linearIndependent.comp Sum.inl Sum.inl_injective
      rw [finrank_span_eq_card hli, Fintype.card_fin, hW]
  have hmap : W₁.map U.toLinearMap = W₂ := by
    rw [← hspan W₁ hW₁ B₁ hB₁, ← hspan W₂ hW₂ B₂ hB₂, Submodule.map_span, ← Set.range_comp]
    rw [show (⇑U.toLinearMap ∘ fun i : Fin k ↦ B₁ (Sum.inl i)) =
      fun i : Fin k ↦ B₂ (Sum.inl i) from funext fun i ↦ by simp [U]]
  have hrange : LinearMap.range (orthConjProj Q P₁).val.toLinearMap = W₂ := by
    rw [range_orthConjProj, hQ]; exact hmap
  refine ⟨Q, Subtype.ext ?_⟩
  rw [← starProjection_range_eq_self_of_mem_projectionGrassmannian (orthConjProj Q P₁).property,
    starProjection_congr hrange, starProjection_range_eq_self_of_mem_projectionGrassmannian
        P₂.property]

end OrthAction

/-! ### 3. Canonical $O(n)$-Invariant Haar Probability Measure on `projectionGrassmannian` -/

section GrassmannianMeasure

/-- The canonical $O(n)$-invariant Haar probability measure on
`projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k`, defined as the pushforward of
`orthogonalHaarProbMeasure n` along `Q ↦ orthConjProj Q (stdCoordProj n k hk)`. -/
def grassmannianMeasure (n k : ℕ) (hk : k ≤ n) :
    Measure (projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :=
  (orthogonalHaarProbMeasure n).map (fun Q ↦ orthConjProj Q (stdCoordProj n k hk))

/-- Definitional unfolding of `MeasureTheory.grassmannianMeasure`. -/
theorem grassmannianMeasure_def (n k : ℕ) (hk : k ≤ n) :
    grassmannianMeasure n k hk =
      (orthogonalHaarProbMeasure n).map (fun Q ↦ orthConjProj Q (stdCoordProj n k hk)) := rfl

/-- `grassmannianMeasure n k hk` is a probability measure. -/
instance instIsProbabilityMeasureGrassmannianMeasure (n k : ℕ) (hk : k ≤ n) :
    IsProbabilityMeasure (grassmannianMeasure n k hk) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_orthConjProj_left (stdCoordProj n k hk)).aemeasurable).2 inferInstance

/-- For every `Q ∈ O(n)`, conjugation `orthConjProj Q` preserves `grassmannianMeasure n k hk`. -/
theorem measurePreserving_orthConjProj (n k : ℕ) (hk : k ≤ n)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (orthConjProj Q)
      (grassmannianMeasure n k hk) (grassmannianMeasure n k hk) where
  measurable := measurable_orthConjProj_right Q
  map_eq := by
    let P₀ := stdCoordProj n k hk
    rw [grassmannianMeasure_def, Measure.map_map (measurable_orthConjProj_right Q)
      (measurable_orthConjProj_left P₀)]
    have hcomp : orthConjProj Q ∘ (fun R ↦ orthConjProj R P₀) =
        (fun R ↦ orthConjProj R P₀) ∘ (Q * ·) := funext fun R ↦ by simp
    rw [hcomp, ← Measure.map_map (measurable_orthConjProj_left P₀) (measurable_const_mul Q),
      map_mul_left_eq_self]

/-- **Uniqueness of the $O(n)$-invariant probability measure on the Grassmannian**: any probability
measure `μ` on `projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k` invariant under
`orthConjProj Q` for every `Q ∈ O(n)` equals `grassmannianMeasure n k hk`. -/
theorem eq_grassmannianMeasure_of_orthInvariant (n k : ℕ) (hk : k ≤ n)
    (μ : Measure (projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k))
    [IsProbabilityMeasure μ]
    (hinv : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ, μ.map (orthConjProj Q) = μ) :
    μ = grassmannianMeasure n k hk := by
  let γ := orthogonalHaarProbMeasure n
  let P₀ := stdCoordProj n k hk
  ext s hs
  let g : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k → ℝ≥0∞ :=
    s.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hs
  let f : Matrix.orthogonalGroup (Fin n) ℝ ×
      projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k → ℝ≥0∞ :=
    fun p ↦ g (orthConjProj p.1 p.2)
  have hf : Measurable f := hg.comp (measurable_orthConjProj n k)
  have hLHS : ∫⁻ Q, ∫⁻ P, f (Q, P) ∂μ ∂γ = μ s := by
    have hinner : ∀ Q : Matrix.orthogonalGroup (Fin n) ℝ, ∫⁻ P, f (Q, P) ∂μ = μ s := fun Q ↦ by
      change ∫⁻ P, g (orthConjProj Q P) ∂μ = μ s
      rw [← lintegral_map hg (measurable_orthConjProj_right Q), hinv Q]
      exact lintegral_indicator_one hs
    simp_rw [hinner]; simp [γ]
  have hRHS : ∫⁻ P, ∫⁻ Q, f (Q, P) ∂γ ∂μ = grassmannianMeasure n k hk s := by
    have hinner : ∀ P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k,
        ∫⁻ Q, f (Q, P) ∂γ = grassmannianMeasure n k hk s := fun P ↦ by
      obtain ⟨R, rfl⟩ := exists_orthConjProj_eq P₀ P
      change ∫⁻ Q, g (orthConjProj Q (orthConjProj R P₀)) ∂γ = _
      simp_rw [← orthConjProj_mul]
      rw [lintegral_mul_right_eq_self (fun Q ↦ g (orthConjProj Q P₀)) R,
        ← lintegral_map hg (measurable_orthConjProj_left P₀)]
      exact lintegral_indicator_one hs
    simp_rw [hinner]; simp
  have hfub := (lintegral_prod (μ := γ) (ν := μ) f hf.aemeasurable).symm.trans
    (lintegral_prod_symm (μ := γ) (ν := μ) f hf.aemeasurable)
  rw [hLHS, hRHS] at hfub; exact hfub

/-- Orthogonal complementation homeomorphism between
`projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k` and
`projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (n - k)` sending `P ↦ P.orthCompl`. -/
def orthComplProjEquiv (n k : ℕ) (hk : k ≤ n) :
    projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k ≃ₜ
      projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (n - k) where
  toFun P := ⟨P.val.orthCompl, by
    simpa [finrank_euclideanSpace_fin] using orthCompl_mem_projectionGrassmannian P.property⟩
  invFun P := ⟨P.val.orthCompl, by
    simpa [finrank_euclideanSpace_fin, Nat.sub_sub_self hk] using
      orthCompl_mem_projectionGrassmannian P.property⟩
  left_inv P := Subtype.ext P.val.orthCompl_orthCompl
  right_inv P := Subtype.ext P.val.orthCompl_orthCompl
  continuous_toFun := continuous_induced_rng.2 (continuous_const.sub continuous_subtypeVal)
  continuous_invFun := continuous_induced_rng.2 (continuous_const.sub continuous_subtypeVal)

/-- Underlying operator of `orthComplProjEquiv n k hk P`. -/
@[simp, grind =]
theorem coe_orthComplProjEquiv (n k : ℕ) (hk : k ≤ n)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    (orthComplProjEquiv n k hk P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      P.val.orthCompl := rfl

/-- $O(n)$-equivariance of orthogonal complementation on the projection Grassmannian. -/
theorem orthComplProjEquiv_orthConjProj (n k : ℕ) (hk : k ≤ n)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    orthComplProjEquiv n k hk (orthConjProj Q P) =
      orthConjProj Q (orthComplProjEquiv n k hk P) := by
  apply Subtype.ext; refine ContinuousLinearMap.ext fun x ↦ ?_
  change x - orthToLinearIsometryEquiv Q (P.val ((orthToLinearIsometryEquiv Q).symm x)) =
    orthToLinearIsometryEquiv Q
      ((orthToLinearIsometryEquiv Q).symm x - P.val ((orthToLinearIsometryEquiv Q).symm x))
  rw [map_sub, LinearIsometryEquiv.apply_symm_apply]

/-- Orthogonal complementation `orthComplProjEquiv n k hk` preserves the canonical Grassmannian
Haar probability measure. -/
theorem measurePreserving_orthComplProj (n k : ℕ) (hk : k ≤ n) :
    MeasurePreserving (orthComplProjEquiv n k hk)
      (grassmannianMeasure n k hk)
      (grassmannianMeasure n (n - k) (Nat.sub_le n k)) where
  measurable := (orthComplProjEquiv n k hk).continuous.measurable
  map_eq := by
    have hmeas : Measurable (orthComplProjEquiv n k hk) :=
      (orthComplProjEquiv n k hk).continuous.measurable
    have : IsProbabilityMeasure
        ((grassmannianMeasure n k hk).map (orthComplProjEquiv n k hk)) :=
      (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
    refine eq_grassmannianMeasure_of_orthInvariant n (n - k) (Nat.sub_le n k) _ fun Q ↦ ?_
    rw [Measure.map_map (measurable_orthConjProj_right Q) hmeas]
    have hcomm : orthConjProj Q ∘ orthComplProjEquiv n k hk =
        orthComplProjEquiv n k hk ∘ orthConjProj Q :=
      funext fun P ↦ (orthComplProjEquiv_orthConjProj n k hk Q P).symm
    rw [hcomm, ← Measure.map_map hmeas (measurable_orthConjProj_right Q),
      (measurePreserving_orthConjProj n k hk Q).map_eq]

end GrassmannianMeasure

/-! ### 4. Gaussian Column-Span Pushforward Theorem -/

section GaussianPushforward

private def prodToMatrixEquiv (n k : ℕ) :
    (Fin n × Fin k → ℝ) ≃ᵐ Matrix (Fin n) (Fin k) ℝ where
  toFun f := Matrix.of fun i j ↦ f (i, j)
  invFun G := fun p ↦ G p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    rw [Matrix.measurable_iff]; intro i j; exact measurable_pi_apply (i, j)
  measurable_invFun :=
    Measurable.of_eval fun p ↦ Matrix.measurable_apply (i := p.1) (j := p.2)

private lemma volume_preserving_prodToMatrixEquiv (n k : ℕ) :
    MeasurePreserving (prodToMatrixEquiv n k)
      (Measure.pi fun _ : Fin n × Fin k ↦ (volume : Measure ℝ))
      (volume : Measure (Matrix (Fin n) (Fin k) ℝ)) := by
  let e : (Fin n × Fin k) ≃ (Σ _ : Fin n, Fin k) := (Equiv.sigmaEquivProd (Fin n) (Fin k)).symm
  have h1 := measurePreserving_piCongrLeft (fun _ : (Σ _ : Fin n, Fin k) ↦ (volume : Measure ℝ)) e
  have h2 := TauCeti.measurePreserving_piCurry
    (fun _ : Fin n ↦ fun _ : Fin k ↦ (volume : Measure ℝ))
  have h3 := Matrix.volume_preserving_ofMeasurableEquiv (Fin n) (Fin k) ℝ
  simp only [volume_pi] at h3
  refine ((h3.comp h2).comp h1).congr (prodToMatrixEquiv n k).measurable
    (Filter.Eventually.of_forall fun f ↦ ?_)
  ext i j
  simp only [Function.comp_apply, prodToMatrixEquiv, MeasurableEquiv.coe_mk, Matrix.of_apply,
    Matrix.ofMeasurableEquiv_apply, MeasurableEquiv.coe_piCurry, Sigma.curry, e]
  exact (MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : (Σ _ : Fin n, Fin k) ↦ ℝ)
    (Equiv.sigmaEquivProd (Fin n) (Fin k)).symm f ⟨i, j⟩).symm

/-- Standard Gaussian product probability measure on `Matrix (Fin n) (Fin k) ℝ`, whose entries are
i.i.d. `ProbabilityTheory.gaussianReal 0 1`. -/
def stdGaussianMatrixMeasure (n k : ℕ) : Measure (Matrix (Fin n) (Fin k) ℝ) :=
  (Measure.pi fun _ : Fin n × Fin k ↦ ProbabilityTheory.gaussianReal 0 1).map
    (fun f ↦ Matrix.of fun i j ↦ f (i, j))

/-- Definitional unfolding of `MeasureTheory.stdGaussianMatrixMeasure`. -/
theorem stdGaussianMatrixMeasure_def (n k : ℕ) :
    stdGaussianMatrixMeasure n k =
      (Measure.pi fun _ : Fin n × Fin k ↦ ProbabilityTheory.gaussianReal 0 1).map
        (fun f ↦ Matrix.of fun i j ↦ f (i, j)) := rfl

private lemma stdGaussianMatrixMeasure_eq_map_equiv (n k : ℕ) :
    stdGaussianMatrixMeasure n k =
      (Measure.pi fun _ : Fin n × Fin k ↦ ProbabilityTheory.gaussianReal 0 1).map
        (prodToMatrixEquiv n k) := rfl

/-- `stdGaussianMatrixMeasure n k` is a probability measure. -/
instance instIsProbabilityMeasureStdGaussianMatrixMeasure (n k : ℕ) :
    IsProbabilityMeasure (stdGaussianMatrixMeasure n k) := by
  rw [stdGaussianMatrixMeasure_eq_map_equiv]
  exact (Measure.isProbabilityMeasure_map_iff (prodToMatrixEquiv n k).measurable.aemeasurable).2
    inferInstance

/-- Explicit Lebesgue density formula for `stdGaussianMatrixMeasure n k`, bridged directly from
`TauCeti.Probability.pi_gaussianReal_eq_withDensity`. -/
theorem stdGaussianMatrixMeasure_eq_withDensity (n k : ℕ) :
    stdGaussianMatrixMeasure n k =
      (volume : Measure (Matrix (Fin n) (Fin k) ℝ)).withDensity fun G ↦
        ENNReal.ofReal
          ((2 * Real.pi) ^ (-((n * k : ℕ) : ℝ) / 2) *
            Real.exp (-(∑ i : Fin n, ∑ j : Fin k, (G i j) ^ 2) / 2)) := by
  rw [stdGaussianMatrixMeasure_eq_map_equiv,
    TauCeti.Probability.pi_gaussianReal_eq_withDensity (Fin n × Fin k),
    MeasurableEquiv.map_withDensity, (volume_preserving_prodToMatrixEquiv n k).map_eq]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
  change ENNReal.ofReal
      (∏ p : Fin n × Fin k, ProbabilityTheory.gaussianPDFReal 0 1 (G p.1 p.2)) =
    ENNReal.ofReal ((2 * Real.pi) ^ (-((n * k : ℕ) : ℝ) / 2) *
      Real.exp (-(∑ i : Fin n, ∑ j : Fin k, (G i j) ^ 2) / 2))
  rw [TauCeti.Probability.prod_gaussianPDFReal_zero_one (x := fun p : Fin n × Fin k ↦ G p.1 p.2)]
  congr 1; simp only [Fintype.card_prod, Fintype.card_fin, Fintype.sum_prod_type]

private lemma stdGaussianMatrixMeasure_eq_matrixNormalMeasure (n k : ℕ) :
    stdGaussianMatrixMeasure n k =
      TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin n) (Fin k) ℝ) 1 1 := by
  rw [stdGaussianMatrixMeasure_eq_withDensity,
    TauCeti.Probability.matrixNormalMeasure_eq_withDensity 0
      (Matrix.PosDef.one (n := Fin n)) (Matrix.PosDef.one (n := Fin k))]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
  rw [congrFun (TauCeti.Probability.matrixNormalPDF_eq_ofReal
      (0 : Matrix (Fin n) (Fin k) ℝ) 1 1) G]
  dsimp only
  rw [TauCeti.Probability.matrixNormalPDFReal_of_posDef 0 G
      (Matrix.PosDef.one (n := Fin n)) (Matrix.PosDef.one (n := Fin k))]
  have htr : ((1 : Matrix (Fin k) (Fin k) ℝ)⁻¹ * (G - 0)ᵀ *
      (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ * (G - 0)).trace =
      ∑ i : Fin n, ∑ j : Fin k, (G i j) ^ 2 := by
    simp only [inv_one, Matrix.one_mul, sub_zero, Matrix.mul_one, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    rw [Finset.sum_comm]
  rw [htr]; simp [Fintype.card_fin]

/-- Left multiplication by any orthogonal matrix `Q ∈ Matrix.orthogonalGroup (Fin n) ℝ` preserves
`stdGaussianMatrixMeasure n k`. -/
theorem measurePreserving_mul_stdGaussianMatrixMeasure (n k : ℕ)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (fun G : Matrix (Fin n) (Fin k) ℝ ↦ (Q : Matrix (Fin n) (Fin n) ℝ) * G)
      (stdGaussianMatrixMeasure n k) (stdGaussianMatrixMeasure n k) where
  measurable := (continuous_const.matrix_mul continuous_id).measurable
  map_eq := by
    rw [stdGaussianMatrixMeasure_eq_matrixNormalMeasure]
    have hmap := TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure
      (0 : Matrix (Fin n) (Fin k) ℝ) Matrix.PosSemidef.one Matrix.PosSemidef.one
      (Q : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin k) (Fin k) ℝ) 0
    have hQQ : (Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff _ _).1 Q.property
    simpa [hQQ] using hmap

/-- For `k ≤ n`, `stdGaussianMatrixMeasure n k`-almost every matrix `G` has nonzero leading
`k × k` minor, proved via `TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus`. -/
theorem ae_det_leadingMinor_ne_zero_stdGaussianMatrixMeasure (n k : ℕ) (hk : k ≤ n) :
    ∀ᵐ G ∂stdGaussianMatrixMeasure n k, (G.submatrix (Fin.castLE hk) id).det ≠ 0 := by
  have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  let r : Fin k ↪ Fin n := ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
  let e : Fin k × Fin k ↪ Fin n × Fin k := r.prodMap (Function.Embedding.refl (Fin k))
  let P : MvPolynomial (Fin n × Fin k) ℝ :=
    MvPolynomial.rename e (Matrix.mvPolynomialX (Fin k) (Fin k) ℝ).det
  have hP : P ≠ 0 := fun h0 ↦ Matrix.det_mvPolynomialX_ne_zero (Fin k) ℝ
    (MvPolynomial.rename_injective e e.injective (by simpa only [map_zero] using h0))
  have hae : ∀ᵐ x ∂(Measure.pi fun _ : Fin n × Fin k ↦ ProbabilityTheory.gaussianReal 0 1),
      MvPolynomial.eval x P ≠ 0 :=
    compl_mem_ae_iff.mpr (MvPolynomial.measure_pi_setOfPred_eval_eq_zero _ P hP)
  have hmeas_set : MeasurableSet {G : Matrix (Fin n) (Fin k) ℝ |
      (G.submatrix (Fin.castLE hk) id).det ≠ 0} :=
    (isClosed_singleton.preimage
      ((continuous_id.matrix_submatrix (Fin.castLE hk) id).matrix_det)).measurableSet.compl
  rw [stdGaussianMatrixMeasure_eq_map_equiv,
    ae_map_iff (prodToMatrixEquiv n k).measurable.aemeasurable hmeas_set]
  filter_upwards [hae] with x hx
  have heval : MvPolynomial.eval x P =
      ((prodToMatrixEquiv n k x).submatrix (Fin.castLE hk) id).det := by
    rw [MvPolynomial.eval_rename, Matrix.eval_det_mvPolynomialX]; congr 1
  exact fun hzero ↦ hx (heval.trans hzero)

private lemma finrank_range_mulVecLin_eq_rank {n k : ℕ} (G : Matrix (Fin n) (Fin k) ℝ) :
    Module.finrank ℝ
      (LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ G.mulVecLin)) =
      G.rank := by
  rw [LinearMap.range_comp, LinearEquiv.finrank_map_eq, Matrix.finrank_range_mulVecLin]

/-- For `k ≤ n`, `stdGaussianMatrixMeasure n k`-almost every matrix `G` has column-span dimension
equal to `k`. -/
theorem ae_finrank_range_stdGaussianMatrixMeasure (n k : ℕ) (hk : k ≤ n) :
    ∀ᵐ G ∂stdGaussianMatrixMeasure n k,
      Module.finrank ℝ
        (LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ G.mulVecLin)) =
        k := by
  filter_upwards [ae_det_leadingMinor_ne_zero_stdGaussianMatrixMeasure n k hk] with G hdet
  rw [finrank_range_mulVecLin_eq_rank]
  refine le_antisymm (by simpa [Fintype.card_fin] using G.rank_le_card_width) ?_
  have hsub := G.rank_submatrix_le (Fin.castLE hk) id
  rwa [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hsub

/-- Measurable map sending an `n × k` real matrix `G` to the orthogonal projection onto its column
span in `EuclideanSpace ℝ (Fin n)` whenever `G` has full column rank `k`, and to
`stdCoordProj n k hk` on the null set of rank-deficient matrices. -/
def rangeProjOrStd (n k : ℕ) (hk : k ≤ n) (G : Matrix (Fin n) (Fin k) ℝ) :
    projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k :=
  if h : Module.finrank ℝ
      (LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ G.mulVecLin)) = k then
    ⟨(LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ
        G.mulVecLin)).starProjection,
      starProjection_mem_projectionGrassmannian_iff.mpr h⟩
  else
    stdCoordProj n k hk

/-- On every matrix `G` of column-span dimension `k`, `rangeProjOrStd n k hk G` is the orthogonal
projection onto the column span of `G`. -/
theorem coe_rangeProjOrStd_of_finrank_eq {n k : ℕ} (hk : k ≤ n)
    {G : Matrix (Fin n) (Fin k) ℝ}
    (hG : Module.finrank ℝ
      (LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ G.mulVecLin)) = k) :
    (rangeProjOrStd n k hk G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      (LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ
        G.mulVecLin)).starProjection := by
  dsimp only [rangeProjOrStd]; rw [dite_eq_left hG]

/-- On rank-deficient matrices, `rangeProjOrStd n k hk G` falls back to `stdCoordProj n k hk`. -/
theorem rangeProjOrStd_of_finrank_ne {n k : ℕ} (hk : k ≤ n)
    {G : Matrix (Fin n) (Fin k) ℝ}
    (hG : Module.finrank ℝ
      (LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ G.mulVecLin)) ≠ k) :
    rangeProjOrStd n k hk G = stdCoordProj n k hk := by
  dsimp only [rangeProjOrStd]; rw [dite_eq_right hG]

private lemma rank_eq_iff_det_transpose_mul_ne_zero {n k : ℕ} (G : Matrix (Fin n) (Fin k) ℝ) :
    G.rank = k ↔ (Gᵀ * G).det ≠ 0 := by
  constructor
  · intro hrank
    have hinj : Function.Injective G.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
      have hrn := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
      have hcard : Module.finrank ℝ (Fin k → ℝ) = k := by simp
      have hrg : Module.finrank ℝ (LinearMap.range G.mulVecLin) = k :=
        (Matrix.finrank_range_mulVecLin G).trans hrank
      omega
    have hGtinj : Function.Injective (Gᵀ * G).mulVec := by
      change Function.Injective (Gᵀ * G).mulVecLin
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have hdot : (G *ᵥ v) ⬝ᵥ (G *ᵥ v) = 0 := by
        calc (G *ᵥ v) ⬝ᵥ (G *ᵥ v) = (v ᵥ* Gᵀ) ⬝ᵥ (G *ᵥ v) := by rw [Matrix.vecMul_transpose]
          _ = v ⬝ᵥ (Gᵀ *ᵥ (G *ᵥ v)) := (Matrix.dotProduct_mulVec v Gᵀ (G *ᵥ v)).symm
          _ = v ⬝ᵥ ((Gᵀ * G) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hv, dotProduct_zero]
      exact hinj (by simpa using dotProduct_self_eq_zero.mp hdot)
    exact isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det (Gᵀ * G)).mp (Matrix.mulVec_injective_iff_isUnit.mp hGtinj))
  · intro hdet
    refine le_antisymm (by simpa [Fintype.card_fin] using G.rank_le_card_width) ?_
    have hr : (Gᵀ * G).rank = k := by
      simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
    calc k = (Gᵀ * G).rank := hr.symm
      _ ≤ G.rank := Matrix.rank_mul_le_right Gᵀ G

private lemma starProjection_range_eq_toEuclideanCLM_gram {n k : ℕ}
    (G : Matrix (Fin n) (Fin k) ℝ) (hdet : (Gᵀ * G).det ≠ 0) :
    (LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ
        G.mulVecLin)).starProjection =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (G * (Gᵀ * G)⁻¹ * Gᵀ) := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ G.mulVecLin)
  refine ContinuousLinearMap.ext fun x ↦
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := K) ?_ ?_
  · refine ⟨(Gᵀ * G)⁻¹ *ᵥ (Gᵀ *ᵥ x.ofLp), ?_⟩
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.toEuclideanCLM_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]; rfl
  · rintro _ ⟨u, rfl⟩
    have hinv : (Gᵀ * G) * (Gᵀ * G)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (Gᵀ * G) (isUnit_iff_ne_zero.mpr hdet)
    change ⟪x - Matrix.toEuclideanCLM (𝕜 := ℝ) (G * (Gᵀ * G)⁻¹ * Gᵀ) x,
      WithLp.toLp 2 (G *ᵥ u)⟫_ℝ = 0
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, WithLp.ofLp_sub, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
    rw [dotProduct_sub]
    have hterm : (G *ᵥ u) ⬝ᵥ ((G * (Gᵀ * G)⁻¹ * Gᵀ) *ᵥ x.ofLp) = (G *ᵥ u) ⬝ᵥ x.ofLp := by
      calc (G *ᵥ u) ⬝ᵥ ((G * (Gᵀ * G)⁻¹ * Gᵀ) *ᵥ x.ofLp)
          = (u ᵥ* Gᵀ) ⬝ᵥ ((G * (Gᵀ * G)⁻¹ * Gᵀ) *ᵥ x.ofLp) := by rw [Matrix.vecMul_transpose]
        _ = u ⬝ᵥ (Gᵀ *ᵥ ((G * (Gᵀ * G)⁻¹ * Gᵀ) *ᵥ x.ofLp)) :=
            (Matrix.dotProduct_mulVec u Gᵀ _).symm
        _ = u ⬝ᵥ (((Gᵀ * G) * (Gᵀ * G)⁻¹ * Gᵀ) *ᵥ x.ofLp) := by
            rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
        _ = u ⬝ᵥ (Gᵀ *ᵥ x.ofLp) := by rw [hinv, Matrix.one_mul]
        _ = (G *ᵥ u) ⬝ᵥ x.ofLp := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hterm, sub_self]

/-- Borel measurability of `rangeProjOrStd n k hk`. -/
@[fun_prop]
theorem measurable_rangeProjOrStd (n k : ℕ) (hk : k ≤ n) :
    Measurable (rangeProjOrStd n k hk) := by
  classical
  let S : Set (Matrix (Fin n) (Fin k) ℝ) := {G | (Gᵀ * G).det ≠ 0}
  have hS : MeasurableSet S := by
    have hcont : Continuous fun G : Matrix (Fin n) (Fin k) ℝ ↦ (Gᵀ * G).det :=
      ((continuous_id.matrix_transpose).matrix_mul continuous_id).matrix_det
    exact (isClosed_singleton.preimage hcont).measurableSet.compl
  have hGt : Measurable (fun G : Matrix (Fin n) (Fin k) ℝ ↦ Gᵀ) :=
    continuous_id.matrix_transpose.measurable
  have hF : Measurable fun G : Matrix (Fin n) (Fin k) ℝ ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (G * (Gᵀ * G)⁻¹ * Gᵀ) := by
    have hInv := TauCeti.measurable_matrix_inv.comp
      (TauCeti.measurable_matrix_mul.comp (hGt.prodMk measurable_id))
    exact Matrix.continuous_toEuclideanCLM.measurable.comp
      (TauCeti.measurable_matrix_mul.comp
        ((TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk hInv)).prodMk hGt))
  have hval : (fun G ↦ (rangeProjOrStd n k hk G :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) =
      fun G ↦ if G ∈ S then Matrix.toEuclideanCLM (𝕜 := ℝ) (G * (Gᵀ * G)⁻¹ * Gᵀ)
        else (stdCoordProj n k hk).val := by
    funext G
    by_cases h : G ∈ S
    · have hrank : Module.finrank ℝ
          (LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ G.mulVecLin)) =
          k := by
        rw [finrank_range_mulVecLin_eq_rank, rank_eq_iff_det_transpose_mul_ne_zero]; exact h
      rw [ite_eq_left h, coe_rangeProjOrStd_of_finrank_eq hk hrank]
      exact starProjection_range_eq_toEuclideanCLM_gram G h
    · have hrank : Module.finrank ℝ
          (LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ G.mulVecLin)) ≠
          k := by
        rw [finrank_range_mulVecLin_eq_rank, ne_eq, rank_eq_iff_det_transpose_mul_ne_zero]; exact h
      rw [ite_eq_right h, rangeProjOrStd_of_finrank_ne hk hrank]
  exact (hval ▸ Measurable.ite hS hF measurable_const).subtype_mk

/-- Left-$O(n)$ equivariance of `rangeProjOrStd` on every full-column-rank matrix `G`. -/
theorem rangeProjOrStd_mul_of_finrank_eq {n k : ℕ} (hk : k ≤ n)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) {G : Matrix (Fin n) (Fin k) ℝ}
    (hG : Module.finrank ℝ
      (LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ G.mulVecLin)) = k) :
    rangeProjOrStd n k hk ((Q : Matrix (Fin n) (Fin n) ℝ) * G) =
      orthConjProj Q (rangeProjOrStd n k hk G) := by
  have hrange : LinearMap.range
      ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ
        ((Q : Matrix (Fin n) (Fin n) ℝ) * G).mulVecLin) =
      (LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ G.mulVecLin)).map
        (orthToLinearIsometryEquiv Q).toLinearMap := by
    ext v; simp only [LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply,
      Matrix.mulVecLin_apply]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm (G *ᵥ u), ⟨u, rfl⟩, ?_⟩, ?_⟩
    · rw [← hu]
      change orthToLinearIsometryEquiv Q (WithLp.toLp 2 (G *ᵥ u)) =
        WithLp.toLp 2 (((Q : Matrix (Fin n) (Fin n) ℝ) * G) *ᵥ u)
      rw [orthToLinearIsometryEquiv_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨u, ?_⟩
      change WithLp.toLp 2 (((Q : Matrix (Fin n) (Fin n) ℝ) * G) *ᵥ u) =
        orthToLinearIsometryEquiv Q (WithLp.toLp 2 (G *ᵥ u))
      rw [orthToLinearIsometryEquiv_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
  have hQG : Module.finrank ℝ
      (LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ
        ((Q : Matrix (Fin n) (Fin n) ℝ) * G).mulVecLin)) = k := by
    rw [hrange, LinearEquiv.finrank_map_eq, hG]
  have hrange2 : LinearMap.range (orthConjProj Q (rangeProjOrStd n k hk G)).val.toLinearMap =
      LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ
        ((Q : Matrix (Fin n) (Fin n) ℝ) * G).mulVecLin) := by
    rw [range_orthConjProj, coe_rangeProjOrStd_of_finrank_eq hk hG, Submodule.range_starProjection,
      hrange]
  apply Subtype.ext
  rw [coe_rangeProjOrStd_of_finrank_eq hk hQG,
    ← starProjection_range_eq_self_of_mem_projectionGrassmannian
      (orthConjProj Q (rangeProjOrStd n k hk G)).property,
    starProjection_congr hrange2]

/-- **Gaussian column-span pushforward theorem**: for `k ≤ n`, the orthogonal projection onto the
column space of a standard `n × k` Gaussian matrix pushes forward `stdGaussianMatrixMeasure n k`
to `grassmannianMeasure n k hk`. -/
theorem map_rangeProjOrStd_stdGaussianMatrixMeasure_eq_grassmannianMeasure (n k : ℕ) (hk : k ≤ n) :
    (stdGaussianMatrixMeasure n k).map (rangeProjOrStd n k hk) =
      grassmannianMeasure n k hk := by
  have hmeas : Measurable (rangeProjOrStd n k hk) := measurable_rangeProjOrStd n k hk
  have : IsProbabilityMeasure ((stdGaussianMatrixMeasure n k).map (rangeProjOrStd n k hk)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  refine eq_grassmannianMeasure_of_orthInvariant n k hk _ fun Q ↦ ?_
  rw [Measure.map_map (measurable_orthConjProj_right Q) hmeas]
  have hae : (orthConjProj Q ∘ rangeProjOrStd n k hk) =ᵐ[stdGaussianMatrixMeasure n k]
      (fun G : Matrix (Fin n) (Fin k) ℝ ↦
        rangeProjOrStd n k hk ((Q : Matrix (Fin n) (Fin n) ℝ) * G)) := by
    filter_upwards [ae_finrank_range_stdGaussianMatrixMeasure n k hk] with G hG
    exact (rangeProjOrStd_mul_of_finrank_eq hk Q hG).symm
  have hmul_meas : Measurable
      (fun G : Matrix (Fin n) (Fin k) ℝ ↦ (Q : Matrix (Fin n) (Fin n) ℝ) * G) :=
    (measurePreserving_mul_stdGaussianMatrixMeasure n k Q).measurable
  rw [Measure.map_congr hae,
    show (fun G : Matrix (Fin n) (Fin k) ℝ ↦
        rangeProjOrStd n k hk ((Q : Matrix (Fin n) (Fin n) ℝ) * G)) =
      rangeProjOrStd n k hk ∘ (fun G ↦ (Q : Matrix (Fin n) (Fin n) ℝ) * G) from rfl,
    ← Measure.map_map hmeas hmul_meas,
    (measurePreserving_mul_stdGaussianMatrixMeasure n k Q).map_eq]

end GaussianPushforward

/-! ### 5. Concrete Planar Witness (`n = 2, k = 1`) -/

section PlanarWitness

/-- On `EuclideanSpace ℝ (Fin 2)`, `stdCoordProj 2 1` is the horizontal axis projection
`planarHorizontalProj`. -/
theorem stdCoordProj_two_one_eq_planarHorizontalProj :
    (stdCoordProj 2 1 (by decide) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) = planarHorizontalProj := by
  change (stdCoordSubspace 2 1 (by decide)).starProjection =
    (ℝ ∙ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).starProjection
  refine starProjection_congr ?_
  rw [stdCoordSubspace]
  congr 1; ext v; simp [Set.mem_range, Fin.exists_fin_one, eq_comm]

/-- Orthogonal complementation on `projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1` sends the
standard horizontal line `stdCoordProj 2 1` to the vertical line `planarVerticalProj`. -/
theorem orthComplProjEquiv_stdCoordProj_two_one :
    (orthComplProjEquiv 2 1 (by decide) (stdCoordProj 2 1 (by decide)) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) = planarVerticalProj := by
  rw [coe_orthComplProjEquiv, stdCoordProj_two_one_eq_planarHorizontalProj]
  change (ℝ ∙ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).starProjection.orthCompl =
    (ℝ ∙ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).starProjection
  rw [ContinuousLinearMap.starProjection_orthCompl]
  refine starProjection_congr ?_
  ext v
  simp only [Submodule.mem_orthogonal_singleton_iff_inner_right, Submodule.mem_span_singleton]
  refine ⟨fun hv0 ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [EuclideanSpace.inner_single_left] at hv0
    have hv0' : v.ofLp 0 = 0 := by simpa using hv0
    refine ⟨v.ofLp 1, WithLp.ofLp_injective 2 (funext fun i ↦ ?_)⟩
    fin_cases i
    · simp [hv0']
    · simp
  · rw [← hc, EuclideanSpace.inner_single_left]; simp

/-- Orthogonal complementation on `projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1` sends the
vertical line `planarVerticalProj` back to the horizontal line `stdCoordProj 2 1`. -/
theorem orthComplProjEquiv_planarVerticalProj :
    orthComplProjEquiv 2 1 (by decide)
        ⟨planarVerticalProj, planarVerticalProj_mem_and_tilt_eq_two.1⟩ =
      stdCoordProj 2 1 (by decide) := by
  have hP : (⟨planarVerticalProj, planarVerticalProj_mem_and_tilt_eq_two.1⟩ :
      projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1) =
      orthComplProjEquiv 2 1 (by decide) (stdCoordProj 2 1 (by decide)) :=
    Subtype.ext orthComplProjEquiv_stdCoordProj_two_one.symm
  rw [hP]
  exact Subtype.ext (stdCoordProj 2 1 (by decide)).val.orthCompl_orthCompl

/-- Non-triviality witness: `projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1` contains two
distinct projections (horizontal and vertical lines). -/
theorem nontrivial_projectionGrassmannian_fin_two_one :
    Nontrivial (projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1) := by
  refine ⟨⟨stdCoordProj 2 1 (by decide),
    orthComplProjEquiv 2 1 (by decide) (stdCoordProj 2 1 (by decide)), ?_⟩⟩
  intro heq
  have hv := congrArg (fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1 ↦
    (P.val (EuclideanSpace.single 0 (1 : ℝ))).ofLp 0) heq
  rw [stdCoordProj_apply_ofLp] at hv
  have hvert : ((orthComplProjEquiv 2 1 (by decide) (stdCoordProj 2 1 (by decide))).val
      (EuclideanSpace.single 0 (1 : ℝ))).ofLp 0 = 0 := by
    rw [coe_orthComplProjEquiv, ContinuousLinearMap.orthCompl_apply, WithLp.ofLp_sub,
      Pi.sub_apply, stdCoordProj_apply_ofLp]; simp
  simp [hvert] at hv

/-- Probability-measure witness: `grassmannianMeasure 2 1` has total mass `1`. -/
theorem grassmannianMeasure_two_one_univ :
    grassmannianMeasure 2 1 (by decide) Set.univ = 1 :=
  measure_univ

end PlanarWitness

end MeasureTheory

end
