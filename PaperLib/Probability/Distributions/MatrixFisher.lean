module

public import PaperLib.Probability.Distributions.FisherBingham
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.Topology.Algebra.Quaternion.Unitary

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Matrix Fisher Distributions on SO(3) and Reduction to Four-Dimensional Bingham Constants

This module formalizes the normalizing constant of the matrix Fisher distribution on the special
orthogonal group `SO(3)` and proves its exact reduction to a centered four-dimensional Bingham
normalizing constant on the unit three-sphere `S³ ⊆ ℝ⁴`:

1. **Quaternion–sphere identification (`quatToEuclidean4`, `su2ToSphereHomeomorph`)**: isometric
   `ℝ`-linear identification `ℍ[ℝ] ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)` and the resulting canonical
   homeomorphism `TauCeti.SU2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1` via unit
   quaternions.
2. **Haar measure transport (`su2_haarMeasure_map_sphere`, `so3_haarMeasure_eq_map_toSO3`)**:
   pushing the normalized Haar probability measure on `SU(2)` forward to `S³` recovers
   `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))`, while pushing it forward
   along the double cover `TauCeti.SU2.toSO3` yields the normalized Haar probability measure on
   `SO(3)`.
3. **Matrix Fisher constant and Bingham reduction (`matrixFisherConst`,
   `trace_diagonal_mul_toSO3_quaternion`, `matrixFisherConst_diagonal_eq_binghamConst`)**:
   explicit computation of `tr (diag(φ) * R(q))` in unit-quaternion coordinates and exact equality
   relating `matrixFisherConst (Matrix.diagonal φ)` to `binghamConst` on `ℝ⁴`.
4. **Concrete witnesses (`matrixFisherConst_zero`, `matrixFisherConst_diagonal_zero_eq`)**:
   verification that `matrixFisherConst 0 = 1` and both sides of the diagonal reduction agree and
   equal `1` at `φ = 0`.

## Main declarations

* `ProbabilityTheory.quatToEuclidean4`, `ProbabilityTheory.su2ToSphereHomeomorph`
* `ProbabilityTheory.su2_haarMeasure_map_sphere`, `ProbabilityTheory.so3_haarMeasure_eq_map_toSO3`
* `ProbabilityTheory.matrixFisherConst`, `ProbabilityTheory.matrixFisherConst_pos`
* `ProbabilityTheory.trace_diagonal_mul_toSO3_quaternion`
* `ProbabilityTheory.matrixFisherConst_diagonal_eq_binghamConst`
* `ProbabilityTheory.matrixFisherConst_zero`, `ProbabilityTheory.matrixFisherConst_diagonal_zero_eq`

## References

* T. D. Downs, "Orientation statistics", *Biometrika* 59 (1972), 665–676.
* C. G. Khatri and K. V. Mardia, "The von Mises–Fisher matrix distribution in orientation
  statistics", *J. Roy. Statist. Soc. Ser. B* 39 (1977), 95–106.
* K. V. Mardia and P. E. Jupp, *Directional Statistics*, Wiley, 2000, Section 13.2.
* Alfred Kume, Tomonari Sei, Andrew T. A. Wood, *A branch cut approach to the probability
  density and distribution functions of a linear combination of central and non-central
  Chi-square random variables*, arXiv:2305.07434 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real Set
open scoped ENNReal InnerProductSpace Matrix Quaternion

namespace ProbabilityTheory

/-! ### 1. Quaternions, `SU(2)`, `S³`, and Haar Measure Transport -/

section HaarTransport

/-- Isometric `ℝ`-linear equivalence identifying `ℍ[ℝ]` with `EuclideanSpace ℝ (Fin 4)` via
`q ↦ WithLp.toLp 2 ![q.re, q.imI, q.imJ, q.imK]`. -/
def quatToEuclidean4 : ℍ[ℝ] ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Quaternion.linearIsometryEquivTuple

/-- Coordinate vector formula for `quatToEuclidean4`. -/
theorem quatToEuclidean4_apply (q : ℍ[ℝ]) :
    quatToEuclidean4 q = WithLp.toLp 2 ![q.re, q.imI, q.imJ, q.imK] := by
  rw [quatToEuclidean4, Quaternion.linearIsometryEquivTuple_apply]

/-- Zero-th coordinate of `quatToEuclidean4 q` is `q.re`. -/
@[simp]
theorem quatToEuclidean4_apply_zero (q : ℍ[ℝ]) : quatToEuclidean4 q 0 = q.re := by
  rw [quatToEuclidean4_apply]
  simp

/-- First coordinate of `quatToEuclidean4 q` is `q.imI`. -/
@[simp]
theorem quatToEuclidean4_apply_one (q : ℍ[ℝ]) : quatToEuclidean4 q 1 = q.imI := by
  rw [quatToEuclidean4_apply]
  simp

/-- Second coordinate of `quatToEuclidean4 q` is `q.imJ`. -/
@[simp]
theorem quatToEuclidean4_apply_two (q : ℍ[ℝ]) : quatToEuclidean4 q 2 = q.imJ := by
  rw [quatToEuclidean4_apply]
  simp

/-- Third coordinate of `quatToEuclidean4 q` is `q.imK`. -/
@[simp]
theorem quatToEuclidean4_apply_three (q : ℍ[ℝ]) : quatToEuclidean4 q 3 = q.imK := by
  rw [quatToEuclidean4_apply]
  simp

/-- Inverse map `quatToEuclidean4.symm` reconstructs a quaternion from its four coordinates. -/
@[simp]
theorem quatToEuclidean4_symm_apply (x : EuclideanSpace ℝ (Fin 4)) :
    quatToEuclidean4.symm x = ⟨x 0, x 1, x 2, x 3⟩ := by
  rw [quatToEuclidean4, Quaternion.linearIsometryEquivTuple_symm_apply]

private def sphereHomeomorphOfLinearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 where
  toFun x := ⟨e (x : E), by simp⟩
  invFun y := ⟨e.symm (y : F), by simp⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)
  continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- Canonical homeomorphism `TauCeti.SU2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1`
chaining unit-quaternion equivalence, the unit sphere in `ℍ[ℝ]`, and `quatToEuclidean4`. -/
def su2ToSphereHomeomorph : TauCeti.SU2 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  (Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm.toHomeomorph.trans
    Quaternion.unitaryHomeomorphSphere).trans
    (sphereHomeomorphOfLinearIsometryEquiv quatToEuclidean4)

/-- Underlying `EuclideanSpace ℝ (Fin 4)` vector of `su2ToSphereHomeomorph g`. -/
@[simp]
theorem coe_su2ToSphereHomeomorph_apply (g : TauCeti.SU2) :
    (su2ToSphereHomeomorph g : EuclideanSpace ℝ (Fin 4)) =
      quatToEuclidean4
        ((Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm g : unitary ℍ[ℝ]) :
          ℍ[ℝ]) := by
  change quatToEuclidean4
      (Quaternion.unitaryHomeomorphSphere
        (Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm g) : ℍ[ℝ]) = _
  rw [Quaternion.coe_unitaryHomeomorphSphere_apply]

/-- Evaluation of `su2ToSphereHomeomorph` on the `SU(2)` image of a unit quaternion `q`. -/
theorem su2ToSphereHomeomorph_apply_unitary (q : unitary ℍ[ℝ]) :
    (su2ToSphereHomeomorph (Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup q) :
        EuclideanSpace ℝ (Fin 4)) =
      quatToEuclidean4 (q : ℍ[ℝ]) := by
  simp

/-- Recovering the underlying quaternion from `su2ToSphereHomeomorph.symm x`. -/
theorem coe_unitary_su2ToSphereHomeomorph_symm
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ((Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm
        (su2ToSphereHomeomorph.symm x) : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      quatToEuclidean4.symm (x : EuclideanSpace ℝ (Fin 4)) := by
  have hx := coe_su2ToSphereHomeomorph_apply (su2ToSphereHomeomorph.symm x)
  rw [su2ToSphereHomeomorph.apply_symm_apply] at hx
  exact quatToEuclidean4.injective (by rw [← hx, quatToEuclidean4.apply_symm_apply])

/-- Explicit inverse formula for `su2ToSphereHomeomorph.symm`. -/
theorem su2ToSphereHomeomorph_symm_apply (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    su2ToSphereHomeomorph.symm x =
      Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup
        (Quaternion.unitaryHomeomorphSphere.symm
          ⟨quatToEuclidean4.symm (x : EuclideanSpace ℝ (Fin 4)),
            mem_sphere_zero_iff_norm.mpr (by
              rw [LinearIsometryEquiv.norm_map]
              exact mem_sphere_zero_iff_norm.mp x.property)⟩) := by
  rw [su2ToSphereHomeomorph]
  rfl

private def quatLeftMulLinearIsometryEquiv (u : unitary ℍ[ℝ]) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toFun q := (u : ℍ[ℝ]) * q
  invFun q := star (u : ℍ[ℝ]) * q
  map_add' _ _ := mul_add _ _ _
  map_smul' c q := Algebra.mul_smul_comm c (u : ℍ[ℝ]) q
  left_inv q := by
    dsimp only
    rw [← mul_assoc, Unitary.coe_star_mul_self, one_mul]
  right_inv q := by
    dsimp only
    rw [← mul_assoc, ← Unitary.coe_star, Unitary.coe_mul_star_self, one_mul]
  norm_map' q := by
    have hu : ‖(u : ℍ[ℝ])‖ = 1 :=
      mem_sphere_zero_iff_norm.mp
        ((Quaternion.mem_unitary_iff_mem_sphere_zero_one _).mp u.property)
    change ‖(u : ℍ[ℝ]) * q‖ = ‖q‖
    rw [norm_mul, hu, one_mul]

private lemma haarMeasure_top_univ (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Nonempty G] [MeasurableSpace G] [BorelSpace G] :
    Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G) Set.univ = 1 := by
  rw [← TopologicalSpace.PositiveCompacts.coe_top]
  exact Measure.haarMeasure_self

/-- Pushing the normalized Haar probability measure on `TauCeti.SU2` forward along
`su2ToSphereHomeomorph` yields
`TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))`. -/
theorem su2_haarMeasure_map_sphere :
    (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts TauCeti.SU2)).map
        su2ToSphereHomeomorph =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) := by
  let σ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))
  let μ' : Measure TauCeti.SU2 := σ.map su2ToSphereHomeomorph.symm
  have : Nontrivial (EuclideanSpace ℝ (Fin 4)) := inferInstance
  have hσ_prob : IsProbabilityMeasure σ := inferInstance
  have hμ'_prob : IsProbabilityMeasure μ' :=
    (Measure.isProbabilityMeasure_map_iff
      su2ToSphereHomeomorph.symm.continuous.measurable.aemeasurable).mpr hσ_prob
  have hμ'_fin : IsFiniteMeasureOnCompacts μ' := inferInstance
  have hμ'_left : Measure.IsMulLeftInvariant μ' := by
    constructor
    intro g
    let u : unitary ℍ[ℝ] := Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm g
    let T : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (quatToEuclidean4.symm.trans (quatLeftMulLinearIsometryEquiv u)).trans quatToEuclidean4
    let sT : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      Subtype.map T fun x hx ↦ by simpa using hx
    have hsT_meas : Measurable sT := T.continuous.measurable.subtype_map _
    have hcomm : (fun h : TauCeti.SU2 ↦ g * h) ∘ su2ToSphereHomeomorph.symm =
        su2ToSphereHomeomorph.symm ∘ sT := by
      funext x
      apply su2ToSphereHomeomorph.injective
      rw [Function.comp_apply, Function.comp_apply, su2ToSphereHomeomorph.apply_symm_apply]
      apply Subtype.ext
      have hmul : (Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm
          (g * su2ToSphereHomeomorph.symm x) : unitary ℍ[ℝ]) =
          u * Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm
            (su2ToSphereHomeomorph.symm x) :=
        map_mul Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm g _
      have hq : ((u * Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm
          (su2ToSphereHomeomorph.symm x) : unitary ℍ[ℝ]) : ℍ[ℝ]) =
          (u : ℍ[ℝ]) * quatToEuclidean4.symm (x : EuclideanSpace ℝ (Fin 4)) := by
        rw [Submonoid.coe_mul, coe_unitary_su2ToSphereHomeomorph_symm]
      rw [coe_su2ToSphereHomeomorph_apply, hmul, hq]
      rfl
    rw [Measure.map_map (continuous_const_mul g).measurable
        su2ToSphereHomeomorph.symm.continuous.measurable,
      hcomm,
      ← Measure.map_map su2ToSphereHomeomorph.symm.continuous.measurable hsT_meas,
      T.map_uniformSphereMeasure]
  have hμ'_open : Measure.IsOpenPosMeasure μ' :=
    MeasureTheory.isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ isCompact_univ
      (by simp)
  have hμ'_haar : Measure.IsHaarMeasure μ' := ⟨⟩
  have hSU2_prob : IsProbabilityMeasure
      (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts TauCeti.SU2)) :=
    ⟨haarMeasure_top_univ TauCeti.SU2⟩
  have hEq : μ' = Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts TauCeti.SU2) :=
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ' _
  rw [← hEq, Measure.map_map su2ToSphereHomeomorph.continuous.measurable
      su2ToSphereHomeomorph.symm.continuous.measurable]
  have hid : (su2ToSphereHomeomorph ∘ su2ToSphereHomeomorph.symm) = id := by
    funext x
    simp
  rw [hid, Measure.map_id]

/-- Pushing the normalized Haar probability measure on `TauCeti.SU2` forward along
`TauCeti.SU2.toSO3` yields the normalized Haar probability measure on `SO(3)`. -/
theorem so3_haarMeasure_eq_map_toSO3 :
    (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts TauCeti.SU2)).map
        TauCeti.SU2.toSO3 =
      Measure.haarMeasure
        (⊤ : TopologicalSpace.PositiveCompacts (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) := by
  have huniv :
      Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts TauCeti.SU2) Set.univ =
        Measure.haarMeasure
          (⊤ : TopologicalSpace.PositiveCompacts (Matrix.specialOrthogonalGroup (Fin 3) ℝ))
          Set.univ := by
    rw [haarMeasure_top_univ TauCeti.SU2,
      haarMeasure_top_univ (Matrix.specialOrthogonalGroup (Fin 3) ℝ)]
  exact (TauCeti.SU2.toSO3.measurePreserving TauCeti.SU2.continuous_toSO3
    TauCeti.SU2.toSO3_surjective huniv).map_eq

end HaarTransport

/-! ### 2. Matrix Fisher Normalizing Constant and Bingham Reduction -/

section MatrixFisher

/-- Normalizing constant of the matrix Fisher distribution on `SO(3)` with matrix parameter
`Φ : Matrix (Fin 3) (Fin 3) ℝ`, integrated against the normalized Haar probability measure on
`Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
def matrixFisherConst (Φ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∫ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    Real.exp (Matrix.trace (Φ * (R : Matrix (Fin 3) (Fin 3) ℝ)))
    ∂Measure.haarMeasure
      (⊤ : TopologicalSpace.PositiveCompacts (Matrix.specialOrthogonalGroup (Fin 3) ℝ))

/-- Unfolding formula for `matrixFisherConst`. -/
theorem matrixFisherConst_def (Φ : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixFisherConst Φ =
      ∫ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        Real.exp (Matrix.trace (Φ * (R : Matrix (Fin 3) (Fin 3) ℝ)))
        ∂Measure.haarMeasure
          (⊤ : TopologicalSpace.PositiveCompacts (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) := by
  rw [matrixFisherConst]

private lemma integrable_exp_trace_matrixFisher (Φ : Matrix (Fin 3) (Fin 3) ℝ) :
    Integrable (fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
        Real.exp (Matrix.trace (Φ * (R : Matrix (Fin 3) (Fin 3) ℝ))))
      (Measure.haarMeasure
        (⊤ : TopologicalSpace.PositiveCompacts (Matrix.specialOrthogonalGroup (Fin 3) ℝ))) := by
  have hcont : Continuous fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
      Real.exp (Matrix.trace (Φ * (R : Matrix (Fin 3) (Fin 3) ℝ))) := by
    fun_prop
  have : IsFiniteMeasure (Measure.haarMeasure
      (⊤ : TopologicalSpace.PositiveCompacts (Matrix.specialOrthogonalGroup (Fin 3) ℝ))) :=
    ⟨by
      rw [haarMeasure_top_univ (Matrix.specialOrthogonalGroup (Fin 3) ℝ)]
      exact ENNReal.one_lt_top⟩
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `matrixFisherConst` is always nonnegative. -/
theorem matrixFisherConst_nonneg (Φ : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ matrixFisherConst Φ := by
  rw [matrixFisherConst_def]
  exact integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- `matrixFisherConst Φ` is strictly positive for every `Φ : Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem matrixFisherConst_pos (Φ : Matrix (Fin 3) (Fin 3) ℝ) :
    0 < matrixFisherConst Φ := by
  rw [matrixFisherConst_def]
  have : IsProbabilityMeasure (Measure.haarMeasure
      (⊤ : TopologicalSpace.PositiveCompacts (Matrix.specialOrthogonalGroup (Fin 3) ℝ))) :=
    ⟨haarMeasure_top_univ _⟩
  exact MeasureTheory.integral_exp_pos (integrable_exp_trace_matrixFisher Φ)

/-- Explicit expression for `Matrix.trace (Matrix.diagonal φ * R(q))` in terms of the quaternion
coordinates `(q.re, q.imI, q.imJ, q.imK)` of a unit quaternion `q : unitary ℍ[ℝ]`. Because
`Quaternion.toComplexMatrix` sends `(i, j, k)` to `i (σ₃, σ₂, σ₁)`, the imaginary components
`imI, imJ, imK` stabilize the coordinate axes `2, 1, 0` respectively. -/
theorem trace_diagonal_mul_toSO3_quaternion (φ : Fin 3 → ℝ) (q : unitary ℍ[ℝ]) :
    Matrix.trace (Matrix.diagonal φ *
        (TauCeti.SU2.toSO3
          (Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup q) :
          Matrix (Fin 3) (Fin 3) ℝ)) =
      -(φ 0 + φ 1 + φ 2) +
        2 * ((φ 0 + φ 1 + φ 2) * (q : ℍ[ℝ]).re ^ 2 + φ 2 * (q : ℍ[ℝ]).imI ^ 2 +
          φ 1 * (q : ℍ[ℝ]).imJ ^ 2 + φ 0 * (q : ℍ[ℝ]).imK ^ 2) := by
  let g : TauCeti.SU2 := Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup q
  let R : Matrix (Fin 3) (Fin 3) ℝ := (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ)
  let U : Matrix.unitaryGroup (Fin 2) ℂ :=
    Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup g
  have hU : (U : Matrix (Fin 2) (Fin 2) ℂ) = Quaternion.toComplexMatrix (q : ℍ[ℝ]) := by
    simp [U, g, Submonoid.coe_inclusion]
  have hq : (q : ℍ[ℝ]).re ^ 2 + (q : ℍ[ℝ]).imI ^ 2 +
      (q : ℍ[ℝ]).imJ ^ 2 + (q : ℍ[ℝ]).imK ^ 2 = 1 := by
    have hns := Quaternion.normSq_coe_unitary_eq_one q
    rwa [Quaternion.normSq_def'] at hns
  have hR_entry : ∀ i : Fin 3, R i i =
      TauCeti.pauliCoord ((U : Matrix (Fin 2) (Fin 2) ℂ) * TauCeti.pauli (Pi.single i 1) *
        star (U : Matrix (Fin 2) (Fin 2) ℂ)) i := fun i ↦ by
    have hmul : R i i = (R *ᵥ Pi.single i 1) i :=
      congrFun (Matrix.mulVec_single_one R i).symm i
    have hpr : R *ᵥ Pi.single i 1 = TauCeti.pauliCoord
        ((U : Matrix (Fin 2) (Fin 2) ℂ) * TauCeti.pauli (Pi.single i 1) *
          star (U : Matrix (Fin 2) (Fin 2) ℂ)) := by
      dsimp only [R, U]
      rw [TauCeti.SU2.coe_toSO3, TauCeti.pauliRotation_mulVec]
    rw [hpr] at hmul
    exact hmul
  have hR0 : R 0 0 = -1 + 2 * (q : ℍ[ℝ]).re ^ 2 + 2 * (q : ℍ[ℝ]).imK ^ 2 := by
    rw [hR_entry 0, hU, TauCeti.pauliCoord_apply, Quaternion.toComplexMatrix_apply,
      TauCeti.pauli_apply]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -hq
  have hR1 : R 1 1 = -1 + 2 * (q : ℍ[ℝ]).re ^ 2 + 2 * (q : ℍ[ℝ]).imJ ^ 2 := by
    rw [hR_entry 1, hU, TauCeti.pauliCoord_apply, Quaternion.toComplexMatrix_apply,
      TauCeti.pauli_apply]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -hq
  have hR2 : R 2 2 = -1 + 2 * (q : ℍ[ℝ]).re ^ 2 + 2 * (q : ℍ[ℝ]).imI ^ 2 := by
    rw [hR_entry 2, hU, TauCeti.pauliCoord_apply, Quaternion.toComplexMatrix_apply,
      TauCeti.pauli_apply]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -hq
  change Matrix.trace (Matrix.diagonal φ * R) = _
  rw [Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul, hR0, hR1, hR2]
  ring

/-- **Diagonal matrix Fisher–Bingham reduction**: for any `φ : Fin 3 → ℝ`, the normalizing
constant `matrixFisherConst (Matrix.diagonal φ)` on `SO(3)` reduces to the centered
`4`-dimensional Bingham normalizing constant on `S³` with diagonal parameter
`![-2 * φ 0, -2 * φ 1, -2 * φ 2, -2 * (φ 0 + φ 1 + φ 2)]`. -/
theorem matrixFisherConst_diagonal_eq_binghamConst (φ : Fin 3 → ℝ) :
    matrixFisherConst (Matrix.diagonal φ) =
      (2 * Real.pi ^ 2)⁻¹ * Real.exp (-(φ 0 + φ 1 + φ 2)) *
        binghamConst
          (Matrix.diagonal ![-2 * φ 0, -2 * φ 1, -2 * φ 2, -2 * (φ 0 + φ 1 + φ 2)]) := by
  let θ' : Fin 4 → ℝ := ![-2 * (φ 0 + φ 1 + φ 2), -2 * φ 2, -2 * φ 1, -2 * φ 0]
  let θ : Fin 4 → ℝ := ![-2 * φ 0, -2 * φ 1, -2 * φ 2, -2 * (φ 0 + φ 1 + φ 2)]
  have hθ0 : θ' 0 = -2 * (φ 0 + φ 1 + φ 2) := rfl
  have hθ1 : θ' 1 = -2 * φ 2 := rfl
  have hθ2 : θ' 2 = -2 * φ 1 := rfl
  have hθ3 : θ' 3 = -2 * φ 0 := rfl
  have hSO3_cont : Continuous fun R : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
      Real.exp (Matrix.trace (Matrix.diagonal φ * (R : Matrix (Fin 3) (Fin 3) ℝ))) := by
    fun_prop
  rw [matrixFisherConst_def, ← so3_haarMeasure_eq_map_toSO3,
    integral_map TauCeti.SU2.continuous_toSO3.aemeasurable hSO3_cont.aestronglyMeasurable]
  have hSU2_eq : ∀ g : TauCeti.SU2,
      Real.exp (Matrix.trace (Matrix.diagonal φ *
          (TauCeti.SU2.toSO3 g : Matrix (Fin 3) (Fin 3) ℝ))) =
        Real.exp (-(φ 0 + φ 1 + φ 2)) *
          Real.exp (fisherBinghamWeight (Matrix.diagonal θ') 0
            (su2ToSphereHomeomorph g : EuclideanSpace ℝ (Fin 4))) := by
    intro g
    let q : unitary ℍ[ℝ] := Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm g
    have hg : g = Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup q :=
      (Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.apply_symm_apply g).symm
    have htr := hg ▸ trace_diagonal_mul_toSO3_quaternion φ q
    have hfb : fisherBinghamWeight (Matrix.diagonal θ') 0
        (su2ToSphereHomeomorph g : EuclideanSpace ℝ (Fin 4)) =
        2 * ((φ 0 + φ 1 + φ 2) * (q : ℍ[ℝ]).re ^ 2 + φ 2 * (q : ℍ[ℝ]).imI ^ 2 +
          φ 1 * (q : ℍ[ℝ]).imJ ^ 2 + φ 0 * (q : ℍ[ℝ]).imK ^ 2) := by
      have hre := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) θ'
        (su2ToSphereHomeomorph g : EuclideanSpace ℝ (Fin 4))
      simp only [RCLike.re_to_real] at hre
      change ⟪(Matrix.diagonal θ').toEuclideanLin
          (su2ToSphereHomeomorph g : EuclideanSpace ℝ (Fin 4)),
          (su2ToSphereHomeomorph g : EuclideanSpace ℝ (Fin 4))⟫_ℝ =
        ∑ i : Fin 4,
          ‖(su2ToSphereHomeomorph g : EuclideanSpace ℝ (Fin 4)) i‖ ^ 2 * θ' i at hre
      rw [fisherBinghamWeight_def, inner_zero_left, add_zero, real_inner_comm, hre,
        Fin.sum_univ_four]
      have hx0 : (su2ToSphereHomeomorph g : EuclideanSpace ℝ (Fin 4)) 0 = (q : ℍ[ℝ]).re := by
        simp [q]
      have hx1 : (su2ToSphereHomeomorph g : EuclideanSpace ℝ (Fin 4)) 1 = (q : ℍ[ℝ]).imI := by
        simp [q]
      have hx2 : (su2ToSphereHomeomorph g : EuclideanSpace ℝ (Fin 4)) 2 = (q : ℍ[ℝ]).imJ := by
        simp [q]
      have hx3 : (su2ToSphereHomeomorph g : EuclideanSpace ℝ (Fin 4)) 3 = (q : ℍ[ℝ]).imK := by
        simp [q]
      simp only [Real.norm_eq_abs, sq_abs, hx0, hx1, hx2, hx3]
      rw [hθ0, hθ1, hθ2, hθ3]
      ring
    rw [htr, hfb, Real.exp_add]
  simp_rw [hSU2_eq, integral_const_mul]
  have hS3_cont : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
      Real.exp (fisherBinghamWeight (Matrix.diagonal θ') 0 (x : EuclideanSpace ℝ (Fin 4))) :=
    Real.continuous_exp.comp
      ((continuous_fisherBinghamWeight (Matrix.diagonal θ') 0).comp continuous_subtypeVal)
  have hS3_map : (∫ g : TauCeti.SU2,
      Real.exp (fisherBinghamWeight (Matrix.diagonal θ') 0
        (su2ToSphereHomeomorph g : EuclideanSpace ℝ (Fin 4)))
      ∂Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts TauCeti.SU2)) =
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Real.exp (fisherBinghamWeight (Matrix.diagonal θ') 0 (x : EuclideanSpace ℝ (Fin 4)))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) := by
    rw [← su2_haarMeasure_map_sphere,
      integral_map su2ToSphereHomeomorph.continuous.aemeasurable hS3_cont.aestronglyMeasurable]
  rw [hS3_map]
  have hfb_unif := fisherBinghamConst_eq_surfaceArea_mul_uniform (Matrix.diagonal θ') 0
  have harea : ((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere Set.univ).toReal =
      2 * Real.pi ^ 2 := by
    rw [← binghamConst_zero, binghamConst_fin_four_zero]
  rw [← binghamConst_def, harea] at hfb_unif
  have hpi : (2 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  have hint_unif : (∫ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Real.exp (fisherBinghamWeight (Matrix.diagonal θ') 0 (x : EuclideanSpace ℝ (Fin 4)))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))) =
      (2 * Real.pi ^ 2)⁻¹ * binghamConst (Matrix.diagonal θ') := by
    rw [hfb_unif, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  rw [hint_unif]
  let e : Fin 4 ≃ Fin 4 := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have he : θ ∘ e = θ' := by
    ext i
    fin_cases i <;> rfl
  have heq_bingham : binghamConst (Matrix.diagonal θ') = binghamConst (Matrix.diagonal θ) := by
    have hperm := fisherBinghamConst_diagonal_equiv e θ 0
    have h0 : WithLp.toLp 2 ((0 : Fin 4 → ℝ) ∘ e) = (0 : EuclideanSpace ℝ (Fin 4)) := by
      ext i
      simp
    have h0' : WithLp.toLp 2 (0 : Fin 4 → ℝ) = (0 : EuclideanSpace ℝ (Fin 4)) := by
      ext i
      simp
    rw [he, h0, h0'] at hperm
    simpa [binghamConst_def] using hperm
  rw [heq_bingham]
  ring

end MatrixFisher

/-! ### 3. Concrete Witnesses -/

section Witnesses

/-- At `Φ = 0`, the matrix Fisher normalizing constant equals `1`. -/
@[simp]
theorem matrixFisherConst_zero :
    matrixFisherConst (0 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  rw [matrixFisherConst_def]
  have : IsProbabilityMeasure (Measure.haarMeasure
      (⊤ : TopologicalSpace.PositiveCompacts (Matrix.specialOrthogonalGroup (Fin 3) ℝ))) :=
    ⟨haarMeasure_top_univ _⟩
  simp

/-- Concrete `φ = 0` check on `matrixFisherConst_diagonal_eq_binghamConst`: both sides equal `1`.
-/
theorem matrixFisherConst_diagonal_zero_eq :
    matrixFisherConst (Matrix.diagonal (0 : Fin 3 → ℝ)) = 1 ∧
      (2 * Real.pi ^ 2)⁻¹ *
          Real.exp (-((0 : Fin 3 → ℝ) 0 + (0 : Fin 3 → ℝ) 1 + (0 : Fin 3 → ℝ) 2)) *
          binghamConst (Matrix.diagonal
            ![-2 * (0 : Fin 3 → ℝ) 0, -2 * (0 : Fin 3 → ℝ) 1, -2 * (0 : Fin 3 → ℝ) 2,
              -2 * ((0 : Fin 3 → ℝ) 0 + (0 : Fin 3 → ℝ) 1 + (0 : Fin 3 → ℝ) 2)]) = 1 := by
  have hdiag0 : Matrix.diagonal (0 : Fin 3 → ℝ) = (0 : Matrix (Fin 3) (Fin 3) ℝ) := by
    simp
  have hdiag4 : Matrix.diagonal ![-2 * (0 : ℝ), -2 * 0, -2 * 0, -2 * 0] =
      (0 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨by rw [hdiag0, matrixFisherConst_zero], ?_⟩
  simp only [Pi.zero_apply, add_zero, neg_zero, Real.exp_zero, mul_one]
  rw [hdiag4, binghamConst_fin_four_zero]
  have hpi : (2 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  exact inv_mul_cancel₀ hpi

end Witnesses

end ProbabilityTheory
