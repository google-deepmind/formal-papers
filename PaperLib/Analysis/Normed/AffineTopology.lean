module

public import PaperLib.Analysis.Normed.AffineCocycle
public import PaperLib.MeasureTheory.Group.SpecialOrthogonal
public import PaperLib.Topology.Algebra.SemidirectProduct
public import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Topology

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# Operator-Norm Topology, Borel Structure, and Rigid-Motion Embeddings of Affine Isometries

This module completes the scoped operator-norm topological and Borel structure on linear and
affine isometry equivalences (`LinearIsometryEquiv`, `AffineIsometryEquiv`) over normed fields and
connects it to the topological semidirect product decomposition
`E ≃ᵃⁱ[𝕜] E ≃ₜ* Multiplicative E ⋊ O(E)` and to Euclidean special orthogonal and rigid-motion
embeddings.

In scope `TauCeti.LinearIsometryEquivOperatorNorm`, we supply second-countability, closedness and
compactness of `E ≃ₗᵢ[𝕜] E` in finite dimensions over locally compact fields, Borel measurability
of multiplication, inversion, singletons, and evaluation, and joint continuity of
`LinearIsometryEquiv.multiplicativeAutHom`.

In scope `AffineIsometryEquiv.OperatorNorm`, we equip `E ≃ᵃⁱ[𝕜] F` with the operator-norm
topology induced by `(f 0, (f.linearIsometryEquiv : E →L[𝕜] F))`, establish the homeomorphism
`(E ≃ᵃⁱ[𝕜] F) ≃ₜ F × (E ≃ₗᵢ[𝕜] F)`, joint continuity of evaluation, Hausdorffness,
second-countability, local compactness in finite dimensions, the topological-group isomorphism
`AffineIsometryEquiv.semidirectProductContinuousMulEquiv`, and Borel group measurability
(`BorelSpace`, `MeasurableMul₂`, `MeasurableInv`, `MeasurableSingletonClass`). We then embed
`Matrix.specialOrthogonalGroup (Fin d) ℝ` and its orientation-preserving Euclidean group `SE(d)`
as closed subgroups of `EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)`, alongside
compactness/non-compactness and non-commutativity witnesses.

## Main declarations

* `LinearIsometryEquiv.secondCountableTopology_operatorNorm`,
  `LinearIsometryEquiv.isClosed_range_toContinuousLinearMap`,
  `LinearIsometryEquiv.isCompact_range_toContinuousLinearMap`,
  `LinearIsometryEquiv.compactSpace_operatorNorm`,
  `LinearIsometryEquiv.borelMeasurableSpace`, `LinearIsometryEquiv.borelSpace_operatorNorm`,
  `LinearIsometryEquiv.measurableMul₂_operatorNorm`,
  `LinearIsometryEquiv.measurableInv_operatorNorm`,
  `LinearIsometryEquiv.measurableSingletonClass_operatorNorm`,
  `LinearIsometryEquiv.measurable_eval`,
  `LinearIsometryEquiv.continuousAction_multiplicativeAutHom`: point-set, compactness, Borel, and
  semidirect-action completions for `E ≃ₗᵢ[𝕜] F`.
* `AffineIsometryEquiv.toProd`, `AffineIsometryEquiv.ofProd`, `AffineIsometryEquiv.toProdEquiv`,
  `AffineIsometryEquiv.operatorNormTopology`, `AffineIsometryEquiv.isEmbedding_toPair`,
  `AffineIsometryEquiv.toProdHomeomorph`, `AffineIsometryEquiv.continuous_operatorNorm_iff`,
  `AffineIsometryEquiv.continuousEval_operatorNorm`, `AffineIsometryEquiv.t2Space_operatorNorm`,
  `AffineIsometryEquiv.secondCountableTopology_operatorNorm`,
  `AffineIsometryEquiv.locallyCompactSpace_operatorNorm`,
  `AffineIsometryEquiv.semidirectProductContinuousMulEquiv`,
  `AffineIsometryEquiv.isTopologicalGroup_operatorNorm`,
  `AffineIsometryEquiv.isClosedEmbedding_constVAdd`,
  `AffineIsometryEquiv.isClosedEmbedding_toAffineIsometryEquiv`,
  `AffineIsometryEquiv.borelMeasurableSpace`, `AffineIsometryEquiv.borelSpace_operatorNorm`,
  `AffineIsometryEquiv.measurableMul₂_operatorNorm`,
  `AffineIsometryEquiv.measurableInv_operatorNorm`,
  `AffineIsometryEquiv.measurableSingletonClass_operatorNorm`,
  `AffineIsometryEquiv.toProdMeasurableEquiv`: operator-norm topology, topological-group
  semidirect splitting, and Borel measurable structure on `E ≃ᵃⁱ[𝕜] F`.
* `Matrix.SpecialOrthogonalGroup.continuous_toLinearIsometryEquiv`,
  `Matrix.SpecialOrthogonalGroup.isClosedEmbedding_toLinearIsometryEquiv`,
  `Matrix.SpecialOrthogonalGroup.toAffineIsometryEquiv`,
  `Matrix.SpecialOrthogonalGroup.continuous_toAffineIsometryEquiv`,
  `Matrix.SpecialOrthogonalGroup.isClosedEmbedding_toAffineIsometryEquiv`,
  `Matrix.SpecialOrthogonalGroup.specialEuclideanAction`,
  `Matrix.SpecialOrthogonalGroup.specialEuclideanHom`,
  `Matrix.SpecialOrthogonalGroup.isClosedEmbedding_specialEuclideanHom`: continuous, measurable,
  and closed embeddings of $SO(d)$ and $SE(d)$ into Euclidean affine isometries.
* `AffineIsometryEquiv.noncompactSpace_operatorNorm`,
  `AffineIsometryEquiv.exists_mul_ne_comm_euclidean_fin_three`,
  `Matrix.SpecialOrthogonalGroup.not_surjective_toAffineIsometryEquiv`: non-compactness,
  non-commutativity, and proper-subgroup witnesses.

## References

* Elliott Tammaro, Hunter Angle, Edmund Mbadu, *Considering a superposition of classical
  reference frames*, arXiv:2312.13540 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology

/-! ### 1. Operator-Norm Completions for `LinearIsometryEquiv` -/

namespace LinearIsometryEquiv

open scoped TauCeti.LinearIsometryEquivOperatorNorm

section GeneralSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- When `E →L[𝕜] F` is second-countable, `E ≃ₗᵢ[𝕜] F` is second-countable in the operator-norm
topology. -/
theorem secondCountableTopology_operatorNorm [SecondCountableTopology (E →L[𝕜] F)] :
    SecondCountableTopology (E ≃ₗᵢ[𝕜] F) :=
  isEmbedding_toContinuousLinearMap.secondCountableTopology

scoped[TauCeti.LinearIsometryEquivOperatorNorm] attribute [instance]
  LinearIsometryEquiv.secondCountableTopology_operatorNorm

/-- Borel measurable space on `E ≃ₗᵢ[𝕜] F` induced by the operator-norm topology. -/
@[expose, instance_reducible]
def borelMeasurableSpace : MeasurableSpace (E ≃ₗᵢ[𝕜] F) :=
  borel (E ≃ₗᵢ[𝕜] F)

scoped[TauCeti.LinearIsometryEquivOperatorNorm] attribute [instance]
  LinearIsometryEquiv.borelMeasurableSpace

/-- Under the operator-norm Borel `σ`-algebra, `E ≃ₗᵢ[𝕜] F` is a `BorelSpace`. -/
theorem borelSpace_operatorNorm : BorelSpace (E ≃ₗᵢ[𝕜] F) := ⟨rfl⟩

scoped[TauCeti.LinearIsometryEquivOperatorNorm] attribute [instance]
  LinearIsometryEquiv.borelSpace_operatorNorm

/-- Singletons in `E ≃ₗᵢ[𝕜] F` are Borel measurable in the operator-norm topology. -/
theorem measurableSingletonClass_operatorNorm : MeasurableSingletonClass (E ≃ₗᵢ[𝕜] F) :=
  inferInstance

/-- Joint evaluation `(e, x) ↦ e x` on `(E ≃ₗᵢ[𝕜] F) × E` is Borel measurable whenever either
factor is second-countable. -/
theorem measurable_eval [SecondCountableTopologyEither (E ≃ₗᵢ[𝕜] F) E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] :
    Measurable fun p : (E ≃ₗᵢ[𝕜] F) × E ↦ p.1 p.2 :=
  continuous_eval.measurable

end GeneralSpace

section Endomorphism

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- In finite dimension, the image of `E ≃ₗᵢ[𝕜] E` inside `E →L[𝕜] E` is closed. -/
theorem isClosed_range_toContinuousLinearMap [FiniteDimensional 𝕜 E] :
    IsClosed (Set.range fun e : E ≃ₗᵢ[𝕜] E ↦ (e.toContinuousLinearEquiv : E →L[𝕜] E)) := by
  have himg : (Set.range fun e : E ≃ₗᵢ[𝕜] E ↦ (e.toContinuousLinearEquiv : E →L[𝕜] E)) =
      ⋂ x : E, {T : E →L[𝕜] E | ‖T x‖ = ‖x‖} := by
    ext T
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨?_, fun hT ↦ ?_⟩
    · rintro ⟨e, rfl⟩ x; exact e.norm_map x
    · have hinj : Function.Injective T.toLinearMap := fun x y hxy ↦ by
        have hxy' : T x = T y := hxy
        have h0 : ‖T (x - y)‖ = 0 := by
          rw [ContinuousLinearMap.map_sub, sub_eq_zero.mpr hxy', norm_zero]
        rwa [hT (x - y), norm_eq_zero, sub_eq_zero] at h0
      have hbij : Function.Bijective T.toLinearMap :=
        ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      exact ⟨{ LinearEquiv.ofBijective T.toLinearMap hbij with norm_map' := hT },
        ContinuousLinearMap.ext fun _ ↦ rfl⟩
  rw [himg]
  exact isClosed_iInter fun x ↦
    isClosed_eq (ContinuousLinearMap.apply 𝕜 E x).continuous.norm continuous_const

/-- Over a locally compact field, the image of `E ≃ₗᵢ[𝕜] E` in `E →L[𝕜] E` is compact for any
finite-dimensional space `E`. -/
theorem isCompact_range_toContinuousLinearMap [LocallyCompactSpace 𝕜] [FiniteDimensional 𝕜 E] :
    IsCompact (Set.range fun e : E ≃ₗᵢ[𝕜] E ↦ (e.toContinuousLinearEquiv : E →L[𝕜] E)) := by
  have : ProperSpace 𝕜 := ProperSpace.of_locallyCompactSpace 𝕜
  have : ProperSpace (E →L[𝕜] E) := FiniteDimensional.proper 𝕜 (E →L[𝕜] E)
  refine (isCompact_closedBall (0 : E →L[𝕜] E) 1).of_isClosed_subset
    isClosed_range_toContinuousLinearMap ?_
  rintro _ ⟨e, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp

/-- Over a locally compact field, the linear isometry group `E ≃ₗᵢ[𝕜] E` of a finite-dimensional
normed space is compact in the operator-norm topology. -/
theorem compactSpace_operatorNorm [LocallyCompactSpace 𝕜] [FiniteDimensional 𝕜 E] :
    CompactSpace (E ≃ₗᵢ[𝕜] E) := by
  rw [← isCompact_univ_iff, isEmbedding_toContinuousLinearMap.isCompact_iff, Set.image_univ]
  exact isCompact_range_toContinuousLinearMap

scoped[TauCeti.LinearIsometryEquivOperatorNorm] attribute [instance]
  LinearIsometryEquiv.compactSpace_operatorNorm

/-- Multiplication on `E ≃ₗᵢ[𝕜] E` is jointly Borel measurable whenever `E ≃ₗᵢ[𝕜] E` is
second-countable in the operator-norm topology. -/
theorem measurableMul₂_operatorNorm [SecondCountableTopology (E ≃ₗᵢ[𝕜] E)] :
    MeasurableMul₂ (E ≃ₗᵢ[𝕜] E) :=
  ContinuousMul.measurableMul₂

scoped[TauCeti.LinearIsometryEquivOperatorNorm] attribute [instance]
  LinearIsometryEquiv.measurableMul₂_operatorNorm

/-- Inversion on `E ≃ₗᵢ[𝕜] E` is Borel measurable in the operator-norm topology. -/
theorem measurableInv_operatorNorm : MeasurableInv (E ≃ₗᵢ[𝕜] E) :=
  ⟨continuous_inv.measurable⟩

scoped[TauCeti.LinearIsometryEquivOperatorNorm] attribute [instance]
  LinearIsometryEquiv.measurableInv_operatorNorm

/-- Joint evaluation action `(L, v) ↦ L v` induces a jointly continuous twisting action
`LinearIsometryEquiv.multiplicativeAutHom : (E ≃ₗᵢ[𝕜] E) →* MulAut (Multiplicative E)`. -/
theorem continuousAction_multiplicativeAutHom :
    SemidirectProduct.ContinuousAction
      (LinearIsometryEquiv.multiplicativeAutHom (R := 𝕜) (E := E)) where
  continuous_apply := by
    have hcomp :
        (fun p : (E ≃ₗᵢ[𝕜] E) × Multiplicative E ↦
          LinearIsometryEquiv.multiplicativeAutHom p.1 p.2) =
          Multiplicative.ofAdd ∘ (fun p : (E ≃ₗᵢ[𝕜] E) × E ↦ p.1 p.2) ∘
            (Prod.map id Multiplicative.toAdd) := by
      ext p
      simp [LinearIsometryEquiv.multiplicativeAutHom_apply]
    rw [hcomp]
    exact continuous_ofAdd.comp
      (continuous_eval.comp (continuous_fst.prodMk (continuous_toAdd.comp continuous_snd)))

scoped[TauCeti.LinearIsometryEquivOperatorNorm] attribute [instance]
  LinearIsometryEquiv.continuousAction_multiplicativeAutHom

end Endomorphism

end LinearIsometryEquiv

/-! ### 2. Operator-Norm Topology and Borel Structure on `AffineIsometryEquiv` -/

namespace AffineIsometryEquiv

section AlgebraicProd

variable {𝕜 : Type*} [NormedField 𝕜]
  {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Underlying translation-linear decomposition `(f 0, f.linearIsometryEquiv)` of an affine
isometry equivalence `f : E ≃ᵃⁱ[𝕜] F`. -/
@[expose] def toProd (f : E ≃ᵃⁱ[𝕜] F) : F × (E ≃ₗᵢ[𝕜] F) :=
  (f 0, f.linearIsometryEquiv)

theorem toProd_def (f : E ≃ᵃⁱ[𝕜] F) : toProd f = (f 0, f.linearIsometryEquiv) := rfl

@[simp, grind =] theorem toProd_fst (f : E ≃ᵃⁱ[𝕜] F) : (toProd f).1 = f 0 := rfl

@[simp, grind =] theorem toProd_snd (f : E ≃ᵃⁱ[𝕜] F) :
    (toProd f).2 = f.linearIsometryEquiv := rfl

/-- Reassemble an affine isometry equivalence from a translation vector `v : F` and a linear
isometry equivalence `L : E ≃ₗᵢ[𝕜] F` via `x ↦ v + L x`. -/
@[expose] def ofProd (p : F × (E ≃ₗᵢ[𝕜] F)) : E ≃ᵃⁱ[𝕜] F :=
  p.2.toAffineIsometryEquiv.trans (constVAdd 𝕜 F p.1)

theorem ofProd_def (p : F × (E ≃ₗᵢ[𝕜] F)) :
    ofProd p = p.2.toAffineIsometryEquiv.trans (constVAdd 𝕜 F p.1) := rfl

@[simp, grind =] theorem ofProd_apply (p : F × (E ≃ₗᵢ[𝕜] F)) (x : E) :
    ofProd p x = p.1 + p.2 x := rfl

@[simp, grind =] theorem ofProd_toProd (f : E ≃ᵃⁱ[𝕜] F) : ofProd (toProd f) = f := by
  ext x
  simpa [add_comm] using (f.map_vadd (0 : E) x).symm

@[simp, grind =] theorem toProd_ofProd (p : F × (E ≃ₗᵢ[𝕜] F)) : toProd (ofProd p) = p := by
  refine Prod.ext ?_ ?_
  · simp
  · ext x
    have h := (ofProd p).map_vsub x 0
    simpa using h

/-- Canonical bijection `(E ≃ᵃⁱ[𝕜] F) ≃ F × (E ≃ₗᵢ[𝕜] F)` splitting an affine isometry equivalence
into its value at zero and its linear part. -/
@[expose] def toProdEquiv : (E ≃ᵃⁱ[𝕜] F) ≃ F × (E ≃ₗᵢ[𝕜] F) where
  toFun := toProd
  invFun := ofProd
  left_inv := ofProd_toProd
  right_inv := toProd_ofProd

theorem toProdEquiv_def :
    (toProdEquiv : (E ≃ᵃⁱ[𝕜] F) ≃ F × (E ≃ₗᵢ[𝕜] F)).toFun = toProd := rfl

@[simp, grind =] theorem toProdEquiv_apply (f : E ≃ᵃⁱ[𝕜] F) :
    toProdEquiv f = (f 0, f.linearIsometryEquiv) := rfl

@[simp, grind =] theorem toProdEquiv_symm_apply (p : F × (E ≃ₗᵢ[𝕜] F)) :
    (toProdEquiv (𝕜 := 𝕜) (E := E) (F := F)).symm p = ofProd p := rfl

end AlgebraicProd

section AffineTopologyDef

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The operator-norm topology on affine isometry equivalences `E ≃ᵃⁱ[𝕜] F`, induced by
`f ↦ (f 0, (f.linearIsometryEquiv.toContinuousLinearEquiv : E →L[𝕜] F))`. -/
@[expose, instance_reducible]
def operatorNormTopology : TopologicalSpace (E ≃ᵃⁱ[𝕜] F) :=
  .induced (fun f : E ≃ᵃⁱ[𝕜] F ↦
    (f 0, (f.linearIsometryEquiv.toContinuousLinearEquiv : E →L[𝕜] F))) inferInstance

scoped[AffineIsometryEquiv.OperatorNorm] attribute [instance]
  AffineIsometryEquiv.operatorNormTopology

open scoped AffineIsometryEquiv.OperatorNorm

/-- Embedding of `E ≃ᵃⁱ[𝕜] F` into `F × (E →L[𝕜] F)` via `(f 0, f.linearIsometryEquiv)`. -/
theorem isEmbedding_toPair :
    Topology.IsEmbedding (fun f : E ≃ᵃⁱ[𝕜] F ↦
      (f 0, (f.linearIsometryEquiv.toContinuousLinearEquiv : E →L[𝕜] F))) := by
  refine Function.Injective.isEmbedding_induced fun f g h ↦ ?_
  have h0 : f 0 = g 0 := congrArg Prod.fst h
  have hlin : f.linearIsometryEquiv = g.linearIsometryEquiv :=
    LinearIsometryEquiv.ext fun x ↦ DFunLike.congr_fun (congrArg Prod.snd h) x
  exact toProdEquiv.injective (Prod.ext h0 hlin)

/-- Continuity into `E ≃ᵃⁱ[𝕜] F` is equivalent to continuity of the translation value at `0` and
of the linear part in the operator-norm topology on `E →L[𝕜] F`. -/
theorem continuous_operatorNorm_iff {X : Type*} [TopologicalSpace X] {g : X → E ≃ᵃⁱ[𝕜] F} :
    Continuous g ↔
      Continuous (fun x ↦ g x 0) ∧
        Continuous (fun x ↦ ((g x).linearIsometryEquiv.toContinuousLinearEquiv : E →L[𝕜] F)) :=
  isEmbedding_toPair.continuous_iff.trans continuous_prodMk

/-- Joint evaluation `(f, x) ↦ f x` is continuous in the operator-norm topology on
`E ≃ᵃⁱ[𝕜] F`. -/
theorem continuousEval_operatorNorm : ContinuousEval (E ≃ᵃⁱ[𝕜] F) E F where
  continuous_eval := by
    have hsum : (fun p : (E ≃ᵃⁱ[𝕜] F) × E ↦ p.1 p.2) = fun p : (E ≃ᵃⁱ[𝕜] F) × E ↦
        p.1 0 + (p.1.linearIsometryEquiv.toContinuousLinearEquiv : E →L[𝕜] F) p.2 := by
      ext p
      simpa [add_comm] using p.1.map_vadd (0 : E) p.2
    rw [hsum]
    have h0 : Continuous fun p : (E ≃ᵃⁱ[𝕜] F) × E ↦ p.1 0 :=
      (continuous_fst.comp isEmbedding_toPair.continuous).comp continuous_fst
    have hlin : Continuous fun p : (E ≃ᵃⁱ[𝕜] F) × E ↦
        ((p.1.linearIsometryEquiv.toContinuousLinearEquiv : E →L[𝕜] F) p.2) :=
      (continuous_snd.comp (isEmbedding_toPair.continuous.comp continuous_fst)).clm_apply
        continuous_snd
    exact h0.add hlin

scoped[AffineIsometryEquiv.OperatorNorm] attribute [instance]
  AffineIsometryEquiv.continuousEval_operatorNorm

/-- `E ≃ᵃⁱ[𝕜] F` is Hausdorff under the operator-norm topology. -/
theorem t2Space_operatorNorm : T2Space (E ≃ᵃⁱ[𝕜] F) :=
  isEmbedding_toPair.t2Space

scoped[AffineIsometryEquiv.OperatorNorm] attribute [instance]
  AffineIsometryEquiv.t2Space_operatorNorm

/-- When `F` and `E →L[𝕜] F` are second-countable, `E ≃ᵃⁱ[𝕜] F` is second-countable. -/
theorem secondCountableTopology_operatorNorm
    [SecondCountableTopology F] [SecondCountableTopology (E →L[𝕜] F)] :
    SecondCountableTopology (E ≃ᵃⁱ[𝕜] F) :=
  isEmbedding_toPair.secondCountableTopology

scoped[AffineIsometryEquiv.OperatorNorm] attribute [instance]
  AffineIsometryEquiv.secondCountableTopology_operatorNorm

section WithLinearTopology

open scoped TauCeti.LinearIsometryEquivOperatorNorm

/-- `toProd : (E ≃ᵃⁱ[𝕜] F) → F × (E ≃ₗᵢ[𝕜] F)` induces the operator-norm topology. -/
theorem isInducing_toProd :
    Topology.IsInducing (toProd : (E ≃ᵃⁱ[𝕜] F) → F × (E ≃ₗᵢ[𝕜] F)) := by
  refine ⟨?_⟩
  have hind : Topology.IsInducing
      (Prod.map (id : F → F) fun L : E ≃ₗᵢ[𝕜] F ↦ (L.toContinuousLinearEquiv : E →L[𝕜] F)) :=
    Topology.IsInducing.id.prodMap LinearIsometryEquiv.isEmbedding_toContinuousLinearMap.isInducing
  change operatorNormTopology = TopologicalSpace.induced toProd inferInstance
  rw [operatorNormTopology, hind.eq_induced, induced_compose]
  rfl

/-- `toProd : (E ≃ᵃⁱ[𝕜] F) → F × (E ≃ₗᵢ[𝕜] F)` is a topological embedding. -/
theorem isEmbedding_toProd :
    Topology.IsEmbedding (toProd : (E ≃ᵃⁱ[𝕜] F) → F × (E ≃ₗᵢ[𝕜] F)) :=
  ⟨isInducing_toProd, toProdEquiv.injective⟩

/-- Canonical homeomorphism `(E ≃ᵃⁱ[𝕜] F) ≃ₜ F × (E ≃ₗᵢ[𝕜] F)`. -/
@[expose] def toProdHomeomorph : (E ≃ᵃⁱ[𝕜] F) ≃ₜ F × (E ≃ₗᵢ[𝕜] F) :=
  toProdEquiv.toHomeomorphOfIsInducing isInducing_toProd

theorem toProdHomeomorph_def :
    (toProdHomeomorph : (E ≃ᵃⁱ[𝕜] F) ≃ₜ F × (E ≃ₗᵢ[𝕜] F)).toEquiv = toProdEquiv := rfl

@[simp, grind =] theorem toProdHomeomorph_apply (f : E ≃ᵃⁱ[𝕜] F) :
    toProdHomeomorph f = (f 0, f.linearIsometryEquiv) := rfl

@[simp, grind =] theorem toProdHomeomorph_symm_apply (p : F × (E ≃ₗᵢ[𝕜] F)) :
    (toProdHomeomorph (𝕜 := 𝕜) (E := E) (F := F)).symm p = ofProd p := rfl

/-- Extracting the linear part of an affine isometry equivalence is continuous. -/
theorem continuous_linearIsometryEquiv :
    Continuous (fun f : E ≃ᵃⁱ[𝕜] F ↦ f.linearIsometryEquiv) :=
  continuous_snd.comp toProdHomeomorph.continuous

scoped[AffineIsometryEquiv.OperatorNorm] attribute [continuity, fun_prop]
  AffineIsometryEquiv.continuous_linearIsometryEquiv

/-- Viewing a linear isometry equivalence as an affine isometry equivalence is continuous. -/
theorem continuous_toAffineIsometryEquiv :
    Continuous (LinearIsometryEquiv.toAffineIsometryEquiv : (E ≃ₗᵢ[𝕜] F) → E ≃ᵃⁱ[𝕜] F) := by
  refine continuous_operatorNorm_iff.mpr ⟨?_, ?_⟩
  · have h0 : (fun L : E ≃ₗᵢ[𝕜] F ↦ L.toAffineIsometryEquiv 0) = fun _ ↦ (0 : F) := by
      ext L
      simp
    rw [h0]
    exact continuous_const
  · simpa using LinearIsometryEquiv.isEmbedding_toContinuousLinearMap.continuous

scoped[AffineIsometryEquiv.OperatorNorm] attribute [continuity, fun_prop]
  AffineIsometryEquiv.continuous_toAffineIsometryEquiv

/-- The inclusion `(E ≃ₗᵢ[𝕜] F) → (E ≃ᵃⁱ[𝕜] F)` is a closed topological embedding. -/
theorem isClosedEmbedding_toAffineIsometryEquiv :
    Topology.IsClosedEmbedding
      (LinearIsometryEquiv.toAffineIsometryEquiv : (E ≃ₗᵢ[𝕜] F) → E ≃ᵃⁱ[𝕜] F) :=
  Function.LeftInverse.isClosedEmbedding
    LinearIsometryEquiv.toAffineIsometryEquiv_linearIsometryEquiv
    continuous_linearIsometryEquiv continuous_toAffineIsometryEquiv

end WithLinearTopology

end AffineTopologyDef

section EndomorphismTopology

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

open scoped AffineIsometryEquiv.OperatorNorm

/-- Translation inclusion `constVAdd 𝕜 E : E → (E ≃ᵃⁱ[𝕜] E)` is continuous in the operator-norm
topology. -/
theorem continuous_constVAdd : Continuous (constVAdd 𝕜 E : E → E ≃ᵃⁱ[𝕜] E) := by
  refine continuous_operatorNorm_iff.mpr ⟨?_, ?_⟩
  · have h0 : (fun x : E ↦ constVAdd 𝕜 E x 0) = id := by
      ext x
      simp
    rw [h0]
    exact continuous_id
  · have hlin : (fun x : E ↦
        ((constVAdd 𝕜 E x).linearIsometryEquiv.toContinuousLinearEquiv : E →L[𝕜] E)) =
        fun _ ↦ ContinuousLinearMap.id 𝕜 E := by
      ext x v
      rfl
    rw [hlin]
    exact continuous_const

scoped[AffineIsometryEquiv.OperatorNorm] attribute [continuity, fun_prop]
  AffineIsometryEquiv.continuous_constVAdd

/-- Translation inclusion `constVAdd 𝕜 E : E → (E ≃ᵃⁱ[𝕜] E)` is a closed topological
embedding. -/
theorem isClosedEmbedding_constVAdd :
    Topology.IsClosedEmbedding (constVAdd 𝕜 E : E → E ≃ᵃⁱ[𝕜] E) :=
  Function.LeftInverse.isClosedEmbedding
    (fun v ↦ by simp) (continuous_fst.comp isEmbedding_toPair.continuous) continuous_constVAdd

/-- Continuous translation embedding `constVAddHom : Multiplicative E →* (E ≃ᵃⁱ[𝕜] E)`. -/
theorem continuous_constVAddHom : Continuous (constVAddHom (𝕜 := 𝕜) (E := E)) := by
  have heq : (⇑(constVAddHom (𝕜 := 𝕜) (E := E))) =
      (constVAdd 𝕜 E) ∘ Multiplicative.toAdd := by
    ext v x
    simp
  rw [heq]
  exact continuous_constVAdd.comp continuous_toAdd

scoped[AffineIsometryEquiv.OperatorNorm] attribute [continuity, fun_prop]
  AffineIsometryEquiv.continuous_constVAddHom

section WithLinearSemidirect

open scoped TauCeti.LinearIsometryEquivOperatorNorm

/-- Topological group isomorphism
`(E ≃ᵃⁱ[𝕜] E) ≃ₜ* Multiplicative E ⋊[LinearIsometryEquiv.multiplicativeAutHom] (E ≃ₗᵢ[𝕜] E)`. -/
@[expose] def semidirectProductContinuousMulEquiv :
    (E ≃ᵃⁱ[𝕜] E) ≃ₜ*
      Multiplicative E ⋊[LinearIsometryEquiv.multiplicativeAutHom] (E ≃ₗᵢ[𝕜] E) where
  toMulEquiv := semidirectProductMulEquiv
  continuous_toFun := by
    change Continuous ⇑(semidirectProductMulEquiv (𝕜 := 𝕜) (E := E))
    have hcomp :
        (⇑(semidirectProductMulEquiv (𝕜 := 𝕜) (E := E))) =
          SemidirectProduct.homeomorphProd.symm ∘
            (Prod.map Multiplicative.ofAdd id) ∘ toProdHomeomorph := by
      ext f
      · simp
      · simp
    rw [hcomp]
    exact SemidirectProduct.homeomorphProd.symm.continuous.comp <|
      (continuous_ofAdd.prodMap continuous_id).comp toProdHomeomorph.continuous
  continuous_invFun := by
    change Continuous ⇑(semidirectProductMulEquiv (𝕜 := 𝕜) (E := E)).symm
    have hcomp :
        (⇑(semidirectProductMulEquiv (𝕜 := 𝕜) (E := E)).symm) =
          (⇑(toProdHomeomorph (𝕜 := 𝕜) (E := E) (F := E)).symm) ∘
            (Prod.map Multiplicative.toAdd id) ∘ SemidirectProduct.homeomorphProd := by
      ext p x
      simp
    rw [hcomp]
    exact toProdHomeomorph.symm.continuous.comp <|
      (continuous_toAdd.prodMap continuous_id).comp SemidirectProduct.homeomorphProd.continuous

theorem semidirectProductContinuousMulEquiv_def (f : E ≃ᵃⁱ[𝕜] E) :
    semidirectProductContinuousMulEquiv f = semidirectProductMulEquiv f := rfl

@[simp, grind =] theorem semidirectProductContinuousMulEquiv_left (f : E ≃ᵃⁱ[𝕜] E) :
    (semidirectProductContinuousMulEquiv f).left = Multiplicative.ofAdd (f 0) :=
  semidirectProductMulEquiv_left f

@[simp, grind =] theorem semidirectProductContinuousMulEquiv_right (f : E ≃ᵃⁱ[𝕜] E) :
    (semidirectProductContinuousMulEquiv f).right = f.linearIsometryEquiv :=
  semidirectProductMulEquiv_right f

@[simp, grind =] theorem semidirectProductContinuousMulEquiv_symm_apply
    (p : Multiplicative E ⋊[LinearIsometryEquiv.multiplicativeAutHom] (E ≃ₗᵢ[𝕜] E)) (x : E) :
    semidirectProductContinuousMulEquiv.symm p x = p.left.toAdd + p.right x :=
  semidirectProductMulEquiv_symm_apply p x

/-- Extracting the linear part `linearPartHom : (E ≃ᵃⁱ[𝕜] E) →* (E ≃ₗᵢ[𝕜] E)` is continuous. -/
theorem continuous_linearPartHom : Continuous (linearPartHom (𝕜 := 𝕜) (E := E)) := by
  have heq : (⇑(linearPartHom (𝕜 := 𝕜) (E := E))) =
      SemidirectProduct.right ∘ semidirectProductContinuousMulEquiv := by
    ext f x
    simp [linearPartHom_apply]
  rw [heq]
  exact SemidirectProduct.continuous_right.comp semidirectProductContinuousMulEquiv.continuous

scoped[AffineIsometryEquiv.OperatorNorm] attribute [continuity, fun_prop]
  AffineIsometryEquiv.continuous_linearPartHom

/-- `E ≃ᵃⁱ[𝕜] E` is a topological group in the operator-norm topology. -/
theorem isTopologicalGroup_operatorNorm : IsTopologicalGroup (E ≃ᵃⁱ[𝕜] E) := by
  let e := semidirectProductContinuousMulEquiv (𝕜 := 𝕜) (E := E)
  refine
    { continuous_mul := (e.symm.continuous.comp <|
          (e.continuous.comp continuous_fst).mul (e.continuous.comp continuous_snd)).congr ?_
      continuous_inv := (e.symm.continuous.comp <| continuous_inv.comp e.continuous).congr ?_ }
  · intro p
    change e.toMulEquiv.symm (e.toMulEquiv p.1 * e.toMulEquiv p.2) = p.1 * p.2
    rw [← map_mul]
    exact e.toMulEquiv.symm_apply_apply (p.1 * p.2)
  · intro f
    change e.toMulEquiv.symm (e.toMulEquiv f)⁻¹ = f⁻¹
    rw [← map_inv]
    exact e.toMulEquiv.symm_apply_apply f⁻¹

scoped[AffineIsometryEquiv.OperatorNorm] attribute [instance]
  AffineIsometryEquiv.isTopologicalGroup_operatorNorm

/-- Over a locally compact field, the affine isometry group `E ≃ᵃⁱ[𝕜] E` of any
finite-dimensional normed space is locally compact in the operator-norm topology. -/
theorem locallyCompactSpace_operatorNorm [LocallyCompactSpace 𝕜] [FiniteDimensional 𝕜 E] :
    LocallyCompactSpace (E ≃ᵃⁱ[𝕜] E) :=
  let _ : ProperSpace E := FiniteDimensional.proper 𝕜 E
  (toProdHomeomorph (𝕜 := 𝕜) (E := E) (F := E)).locallyCompactSpace_iff.mpr inferInstance

scoped[AffineIsometryEquiv.OperatorNorm] attribute [instance]
  AffineIsometryEquiv.locallyCompactSpace_operatorNorm

end WithLinearSemidirect

end EndomorphismTopology

section AffineBorel

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

open scoped AffineIsometryEquiv.OperatorNorm

/-- Borel measurable space on `E ≃ᵃⁱ[𝕜] F` associated to the operator-norm topology. -/
@[expose, instance_reducible]
def borelMeasurableSpace : MeasurableSpace (E ≃ᵃⁱ[𝕜] F) :=
  borel (E ≃ᵃⁱ[𝕜] F)

scoped[AffineIsometryEquiv.OperatorNorm] attribute [instance]
  AffineIsometryEquiv.borelMeasurableSpace

/-- Under the operator-norm Borel `σ`-algebra, `E ≃ᵃⁱ[𝕜] F` is a `BorelSpace`. -/
theorem borelSpace_operatorNorm : BorelSpace (E ≃ᵃⁱ[𝕜] F) := ⟨rfl⟩

scoped[AffineIsometryEquiv.OperatorNorm] attribute [instance]
  AffineIsometryEquiv.borelSpace_operatorNorm

/-- Singletons in `E ≃ᵃⁱ[𝕜] F` are Borel measurable in the operator-norm topology. -/
theorem measurableSingletonClass_operatorNorm : MeasurableSingletonClass (E ≃ᵃⁱ[𝕜] F) :=
  inferInstance

/-- Multiplication on `E ≃ᵃⁱ[𝕜] E` is jointly Borel measurable whenever `E ≃ᵃⁱ[𝕜] E` is
second-countable. -/
theorem measurableMul₂_operatorNorm [SecondCountableTopology (E ≃ᵃⁱ[𝕜] E)] :
    MeasurableMul₂ (E ≃ᵃⁱ[𝕜] E) :=
  ContinuousMul.measurableMul₂

scoped[AffineIsometryEquiv.OperatorNorm] attribute [instance]
  AffineIsometryEquiv.measurableMul₂_operatorNorm

/-- Inversion on `E ≃ᵃⁱ[𝕜] E` is Borel measurable in the operator-norm topology. -/
theorem measurableInv_operatorNorm : MeasurableInv (E ≃ᵃⁱ[𝕜] E) :=
  ⟨continuous_inv.measurable⟩

scoped[AffineIsometryEquiv.OperatorNorm] attribute [instance]
  AffineIsometryEquiv.measurableInv_operatorNorm

/-- Joint evaluation `(f, x) ↦ f x` on `(E ≃ᵃⁱ[𝕜] F) × E` is Borel measurable whenever either
factor is second-countable. -/
theorem measurable_eval [SecondCountableTopologyEither (E ≃ᵃⁱ[𝕜] F) E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] :
    Measurable fun p : (E ≃ᵃⁱ[𝕜] F) × E ↦ p.1 p.2 :=
  continuous_eval.measurable

/-- Borel measurability of `constVAdd 𝕜 E : E → (E ≃ᵃⁱ[𝕜] E)`. -/
theorem measurable_constVAdd [MeasurableSpace E] [BorelSpace E] :
    Measurable (constVAdd 𝕜 E : E → E ≃ᵃⁱ[𝕜] E) :=
  continuous_constVAdd.measurable

scoped[AffineIsometryEquiv.OperatorNorm] attribute [fun_prop]
  AffineIsometryEquiv.measurable_constVAdd

section WithLinearBorel

open scoped TauCeti.LinearIsometryEquivOperatorNorm

/-- Measurable equivalence `(E ≃ᵃⁱ[𝕜] F) ≃ᵐ F × (E ≃ₗᵢ[𝕜] F)` when `F` or `E ≃ₗᵢ[𝕜] F` is
second-countable. -/
@[expose]
def toProdMeasurableEquiv [SecondCountableTopologyEither F (E ≃ₗᵢ[𝕜] F)]
    [MeasurableSpace F] [BorelSpace F] :
    (E ≃ᵃⁱ[𝕜] F) ≃ᵐ F × (E ≃ₗᵢ[𝕜] F) :=
  toProdHomeomorph.toMeasurableEquiv

@[simp] theorem coe_toProdMeasurableEquiv [SecondCountableTopologyEither F (E ≃ₗᵢ[𝕜] F)]
    [MeasurableSpace F] [BorelSpace F] :
    ⇑(toProdMeasurableEquiv (𝕜 := 𝕜) (E := E) (F := F)) = toProd := rfl

@[simp] theorem coe_toProdMeasurableEquiv_symm [SecondCountableTopologyEither F (E ≃ₗᵢ[𝕜] F)]
    [MeasurableSpace F] [BorelSpace F] :
    ⇑(toProdMeasurableEquiv (𝕜 := 𝕜) (E := E) (F := F)).symm = ofProd := rfl

/-- Borel measurability of the inclusion `(E ≃ₗᵢ[𝕜] F) → (E ≃ᵃⁱ[𝕜] F)`. -/
theorem measurable_toAffineIsometryEquiv :
    Measurable (LinearIsometryEquiv.toAffineIsometryEquiv : (E ≃ₗᵢ[𝕜] F) → E ≃ᵃⁱ[𝕜] F) :=
  continuous_toAffineIsometryEquiv.measurable

scoped[AffineIsometryEquiv.OperatorNorm] attribute [fun_prop]
  AffineIsometryEquiv.measurable_toAffineIsometryEquiv

end WithLinearBorel

end AffineBorel

end AffineIsometryEquiv

/-! ### 3. Euclidean $SO(d)$ and Rigid-Motion $SE(d)$ Closed Embeddings -/

namespace Matrix.SpecialOrthogonalGroup

open scoped TauCeti.LinearIsometryEquivOperatorNorm AffineIsometryEquiv.OperatorNorm

/-- The canonical action `SO(d) →* (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))`
is continuous for the matrix subspace topology and the operator-norm topology. -/
theorem continuous_toLinearIsometryEquiv {d : ℕ} :
    Continuous (toLinearIsometryEquiv (d := d)) := by
  rw [LinearIsometryEquiv.continuous_operatorNorm_iff]
  have hsub : Continuous (Submonoid.inclusion
      (Matrix.specialUnitaryGroup_le_unitaryGroup (n := Fin d) (α := ℝ))) :=
    continuous_subtypeVal.subtype_mk _
  exact (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv.comp hsub).congr fun g ↦ rfl

scoped[TauCeti.LinearIsometryEquivOperatorNorm] attribute [continuity, fun_prop]
  Matrix.SpecialOrthogonalGroup.continuous_toLinearIsometryEquiv

/-- `toLinearIsometryEquiv : SO(d) →* (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))`
is a closed topological embedding. -/
theorem isClosedEmbedding_toLinearIsometryEquiv {d : ℕ} :
    Topology.IsClosedEmbedding (toLinearIsometryEquiv (d := d)) :=
  continuous_toLinearIsometryEquiv.isClosedEmbedding (toLinearIsometryEquiv_injective d)

/-- `toLinearIsometryEquiv : SO(d) →* (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))`
is Borel measurable. -/
theorem measurable_toLinearIsometryEquiv {d : ℕ} :
    Measurable (toLinearIsometryEquiv (d := d)) :=
  continuous_toLinearIsometryEquiv.measurable

scoped[TauCeti.LinearIsometryEquivOperatorNorm] attribute [fun_prop]
  Matrix.SpecialOrthogonalGroup.measurable_toLinearIsometryEquiv

/-- Canonical embedding of `SO(d)` as affine isometries of `EuclideanSpace ℝ (Fin d)` fixing the
origin. -/
@[expose] def toAffineIsometryEquiv {d : ℕ} :
    Matrix.specialOrthogonalGroup (Fin d) ℝ →*
      (EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) where
  toFun g := (toLinearIsometryEquiv g).toAffineIsometryEquiv
  map_one' := by ext x; simp
  map_mul' g₁ g₂ := by ext x; simp

theorem toAffineIsometryEquiv_def {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    toAffineIsometryEquiv g = (toLinearIsometryEquiv g).toAffineIsometryEquiv := rfl

@[simp, grind =] theorem toAffineIsometryEquiv_apply {d : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    toAffineIsometryEquiv g x = WithLp.toLp 2 ((g : Matrix (Fin d) (Fin d) ℝ) *ᵥ x.ofLp) := by
  simp [toAffineIsometryEquiv_def]

@[grind =] theorem toAffineIsometryEquiv_apply_zero {d : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    toAffineIsometryEquiv g 0 = 0 := by
  simp [toAffineIsometryEquiv_def]

@[simp, grind =] theorem toAffineIsometryEquiv_linearIsometryEquiv {d : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    (toAffineIsometryEquiv g).linearIsometryEquiv = toLinearIsometryEquiv g := rfl

/-- Injectivity of `toAffineIsometryEquiv : SO(d) →* E(d)`. -/
theorem toAffineIsometryEquiv_injective (d : ℕ) :
    Function.Injective (toAffineIsometryEquiv (d := d)) := fun g₁ g₂ h ↦
  toLinearIsometryEquiv_injective d <| by
    simpa using congrArg AffineIsometryEquiv.linearIsometryEquiv h

/-- `toAffineIsometryEquiv : SO(d) →* E(d)` is continuous in the operator-norm topology. -/
theorem continuous_toAffineIsometryEquiv {d : ℕ} :
    Continuous (toAffineIsometryEquiv (d := d)) :=
  AffineIsometryEquiv.continuous_toAffineIsometryEquiv.comp continuous_toLinearIsometryEquiv

scoped[AffineIsometryEquiv.OperatorNorm] attribute [continuity, fun_prop]
  Matrix.SpecialOrthogonalGroup.continuous_toAffineIsometryEquiv

/-- `toAffineIsometryEquiv : SO(d) →* E(d)` is a closed topological embedding. -/
theorem isClosedEmbedding_toAffineIsometryEquiv {d : ℕ} :
    Topology.IsClosedEmbedding (toAffineIsometryEquiv (d := d)) :=
  continuous_toAffineIsometryEquiv.isClosedEmbedding (toAffineIsometryEquiv_injective d)

/-- `toAffineIsometryEquiv : SO(d) →* E(d)` is Borel measurable. -/
theorem measurable_toAffineIsometryEquiv {d : ℕ} :
    Measurable (toAffineIsometryEquiv (d := d)) :=
  continuous_toAffineIsometryEquiv.measurable

scoped[AffineIsometryEquiv.OperatorNorm] attribute [fun_prop]
  Matrix.SpecialOrthogonalGroup.measurable_toAffineIsometryEquiv

/-- Twisting action of `SO(d)` on the multiplicative translation group `EuclideanSpace ℝ (Fin d)`
defining the special Euclidean group `SE(d)`. -/
@[expose] def specialEuclideanAction (d : ℕ) :
    Matrix.specialOrthogonalGroup (Fin d) ℝ →*
      MulAut (Multiplicative (EuclideanSpace ℝ (Fin d))) :=
  LinearIsometryEquiv.multiplicativeAutHom.comp toLinearIsometryEquiv

@[simp, grind =] theorem specialEuclideanAction_apply {d : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (v : Multiplicative (EuclideanSpace ℝ (Fin d))) :
    specialEuclideanAction d g v = Multiplicative.ofAdd (toLinearIsometryEquiv g v.toAdd) := by
  simp [specialEuclideanAction, LinearIsometryEquiv.multiplicativeAutHom_apply]

/-- Joint continuity of the twisting action `specialEuclideanAction d` on `SO(d) × ℝ^d`. -/
instance instContinuousActionSpecialEuclideanAction (d : ℕ) :
    SemidirectProduct.ContinuousAction (specialEuclideanAction d) where
  continuous_apply :=
    LinearIsometryEquiv.continuousAction_multiplicativeAutHom.continuous_apply.comp
      (continuous_toLinearIsometryEquiv.prodMap continuous_id)

/-- Canonical homomorphism from the orientation-preserving Euclidean semidirect product
`SE(d) = ℝ^d ⋊ SO(d)` to the affine isometry group `EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] ...`,
sending `(v, R)` to `x ↦ v + R x`. -/
@[expose] def specialEuclideanHom (d : ℕ) :
    (Multiplicative (EuclideanSpace ℝ (Fin d)) ⋊[specialEuclideanAction d]
        Matrix.specialOrthogonalGroup (Fin d) ℝ) →*
      (EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) :=
  SemidirectProduct.lift AffineIsometryEquiv.constVAddHom toAffineIsometryEquiv fun g ↦ by
    apply MonoidHom.ext
    intro v
    apply AffineIsometryEquiv.ext
    intro x
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, specialEuclideanAction_apply,
      AffineIsometryEquiv.constVAddHom_apply, toAdd_ofAdd,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      AffineIsometryEquiv.coe_mul, AffineIsometryEquiv.coe_mul,
      Function.comp_apply, Function.comp_apply, ← map_inv, AffineIsometryEquiv.constVAddHom_apply]
    simp only [toAffineIsometryEquiv_def, LinearIsometryEquiv.coe_toAffineIsometryEquiv]
    change (toLinearIsometryEquiv g) v.toAdd +ᵥ x =
      (toLinearIsometryEquiv g) (v.toAdd +ᵥ (toLinearIsometryEquiv g⁻¹) x)
    simp only [vadd_eq_add, map_add]
    have hm : (toLinearIsometryEquiv g * toLinearIsometryEquiv g⁻¹) x = x := by
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    exact congrArg (toLinearIsometryEquiv g v.toAdd + ·) hm.symm

@[simp, grind =] theorem specialEuclideanHom_apply {d : ℕ}
    (p : Multiplicative (EuclideanSpace ℝ (Fin d)) ⋊[specialEuclideanAction d]
      Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    specialEuclideanHom d p x = p.left.toAdd + toLinearIsometryEquiv p.right x := by
  change (AffineIsometryEquiv.constVAddHom (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)) p.left *
    toAffineIsometryEquiv p.right) x = _
  simp [AffineIsometryEquiv.constVAddHom_apply, toAffineIsometryEquiv_def]

/-- Injectivity of `specialEuclideanHom d : SE(d) →* E(d)`. -/
theorem specialEuclideanHom_injective (d : ℕ) :
    Function.Injective (specialEuclideanHom d) := by
  intro p q hpq
  have h0 : p.left.toAdd = q.left.toAdd := by
    simpa using DFunLike.congr_fun hpq 0
  have hR : toLinearIsometryEquiv p.right = toLinearIsometryEquiv q.right := by
    refine LinearIsometryEquiv.ext fun x ↦ ?_
    have hx := DFunLike.congr_fun hpq x
    simp only [specialEuclideanHom_apply, h0, add_right_inj] at hx
    exact hx
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective h0)
    (toLinearIsometryEquiv_injective d hR)

/-- `specialEuclideanHom d : SE(d) →* E(d)` is continuous in the operator-norm topology. -/
theorem continuous_specialEuclideanHom {d : ℕ} :
    Continuous (specialEuclideanHom d) := by
  have heq : (⇑(specialEuclideanHom d)) = fun p ↦
      AffineIsometryEquiv.constVAddHom p.left * toAffineIsometryEquiv p.right := rfl
  rw [heq]
  exact (AffineIsometryEquiv.continuous_constVAddHom.comp SemidirectProduct.continuous_left).mul
    (continuous_toAffineIsometryEquiv.comp SemidirectProduct.continuous_right)

scoped[AffineIsometryEquiv.OperatorNorm] attribute [continuity, fun_prop]
  Matrix.SpecialOrthogonalGroup.continuous_specialEuclideanHom

/-- `specialEuclideanHom d : SE(d) →* E(d)` is a closed topological embedding. -/
theorem isClosedEmbedding_specialEuclideanHom {d : ℕ} :
    Topology.IsClosedEmbedding (specialEuclideanHom d) := by
  have heq : (⇑(specialEuclideanHom d)) =
      AffineIsometryEquiv.toProdHomeomorph.symm ∘
        (Prod.map Homeomorph.ofAdd.symm (toLinearIsometryEquiv (d := d))) ∘
          SemidirectProduct.homeomorphProd := by
    ext p x
    simp
  rw [heq]
  exact AffineIsometryEquiv.toProdHomeomorph.symm.isClosedEmbedding.comp <|
    (Homeomorph.ofAdd.symm.isClosedEmbedding.prodMap isClosedEmbedding_toLinearIsometryEquiv).comp
      SemidirectProduct.homeomorphProd.isClosedEmbedding

/-- `specialEuclideanHom d : SE(d) →* E(d)` is Borel measurable with respect to any
`OpensMeasurableSpace` structure on `SE(d)`. -/
theorem measurable_specialEuclideanHom (d : ℕ)
    [MeasurableSpace (Multiplicative (EuclideanSpace ℝ (Fin d)) ⋊[specialEuclideanAction d]
      Matrix.specialOrthogonalGroup (Fin d) ℝ)]
    [OpensMeasurableSpace (Multiplicative (EuclideanSpace ℝ (Fin d)) ⋊[specialEuclideanAction d]
      Matrix.specialOrthogonalGroup (Fin d) ℝ)] :
    Measurable (specialEuclideanHom d) :=
  continuous_specialEuclideanHom.measurable

scoped[AffineIsometryEquiv.OperatorNorm] attribute [fun_prop]
  Matrix.SpecialOrthogonalGroup.measurable_specialEuclideanHom

end Matrix.SpecialOrthogonalGroup

/-! ### 4. Non-Compactness, Non-Commutativity, and Proper-Subgroup Witnesses -/

section Witnesses

open scoped AffineIsometryEquiv.OperatorNorm

/-- Contrast with the compact linear isometry group: on any nontrivial normed space `E`, the
affine isometry group `E ≃ᵃⁱ[𝕜] E` is not compact in the operator-norm topology. -/
theorem AffineIsometryEquiv.noncompactSpace_operatorNorm
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Nontrivial E] :
    NoncompactSpace (E ≃ᵃⁱ[𝕜] E) := by
  refine ⟨fun hcomp ↦ ?_⟩
  have hcont : Continuous (fun f : E ≃ᵃⁱ[𝕜] E ↦ f 0) :=
    continuous_fst.comp AffineIsometryEquiv.isEmbedding_toPair.continuous
  have hsurj : Function.Surjective (fun f : E ≃ᵃⁱ[𝕜] E ↦ f 0) := fun v ↦
    ⟨AffineIsometryEquiv.constVAdd 𝕜 E v, by simp⟩
  have hE : IsCompact (Set.univ : Set E) := by
    rw [← hsurj.range_eq, ← Set.image_univ]
    exact hcomp.image hcont
  exact (NormedSpace.noncompactSpace (𝕜 := 𝕜) (E := E)).noncompact_univ hE

/-- The Euclidean affine isometry group of `ℝ³` is non-abelian. -/
theorem AffineIsometryEquiv.exists_mul_ne_comm_euclidean_fin_three :
    ∃ f g : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3), f * g ≠ g * f := by
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  refine ⟨AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) v,
    (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv, fun h ↦ ?_⟩
  have h0 := congrArg (fun k ↦ (k 0).ofLp 0) h
  simp [v] at h0
  norm_num at h0

/-- For `d ≥ 1`, `toAffineIsometryEquiv : SO(d) →* E(d)` is not surjective (nonzero translations
do not fix the origin). -/
theorem Matrix.SpecialOrthogonalGroup.not_surjective_toAffineIsometryEquiv
    {d : ℕ} (hd : 1 ≤ d) :
    ¬ Function.Surjective (Matrix.SpecialOrthogonalGroup.toAffineIsometryEquiv (d := d)) := by
  intro hsurj
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  obtain ⟨g, hg⟩ := hsurj (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) v)
  have h0 := congrArg (fun k ↦ (k 0).ofLp ⟨0, hd⟩) hg
  simp [v] at h0

end Witnesses
