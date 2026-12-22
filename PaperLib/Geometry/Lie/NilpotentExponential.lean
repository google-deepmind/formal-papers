module

public import PaperLib.Geometry.Lie.NilpotentBCH
public import PaperLib.Geometry.Lie.SecondTheorem

import PaperLib.Geometry.Lie.Exponential.Expansions
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Topology.Homotopy.Contractible

/-!
# Global Exponential Diffeomorphism and Lower Central Correspondence on Nilpotent Lie Groups

This module constructs the global Baker--Campbell--Hausdorff (BCH) Lie group model and establishes
the global exponential diffeomorphism, the lower central exponential correspondence, and the
continuous open lower central quotient homomorphisms for connected, simply connected nilpotent
smooth real Lie groups modeled on `EuclideanSpace ℝ (Fin d)` (`d ≥ 0`):

1. `PaperLib.LieGroup.exists_bchLieGroup`: global BCH Lie group model on `EuclideanSpace ℝ (Fin d)`
   associated with a finite-dimensional nilpotent real Lie algebra `L`, together with the canonical
   Lie algebra isomorphism `L ≃ₗ⁅ℝ⁆ LeftInvariantDerivation (𝓡 d) G` and exponential formula.
2. `PaperLib.LieGroup.nilpotent_exists_smooth_lieLog`: global smooth two-sided inverse `log` of
   `lieExp` on connected, simply connected nilpotent real Lie groups.
3. `PaperLib.LieGroup.nilpotent_lowerCentralFiltration_eq_image_lieExp` and
   `PaperLib.LieGroup.mem_lowerCentralFiltration_iff_log_mem`: the lower central exponential
   correspondence `γ_i(G) = exp(γ_i(𝔤))` for all `i ≥ 0`.
4. `PaperLib.LieGroup.lowerCentralFiltration_quotientMap`: closedness of `γ_i(G)` and continuous,
   open, surjective quotient homomorphisms `γ_i(G) → γ_i(𝔤) / γ_{i+1}(𝔤)` with kernel `γ_{i+1}(G)`.

## Main definitions

- `PaperLib.LieGroup.nilpotent_exists_smooth_lieLog`: global smooth inverse logarithm `log` of
  `lieExp`.

## Main results

- `PaperLib.LieGroup.exists_bchLieGroup`: global BCH Lie group realization of any
  finite-dimensional nilpotent real Lie algebra.
- `PaperLib.LieGroup.nilpotent_exists_smooth_lieLog`: global smooth inverse logarithm `log` of
  `lieExp`.
- `PaperLib.LieGroup.nilpotent_lowerCentralFiltration_eq_image_lieExp`: `γ_i(G) = exp(γ_i(𝔤))`.
- `PaperLib.LieGroup.mem_lowerCentralFiltration_iff_log_mem`: membership equivalence
  `g ∈ γ_i(G) ↔ log g ∈ γ_i(𝔤)`.
- `PaperLib.LieGroup.lowerCentralFiltration_quotientMap`: continuous, open, surjective quotient
  homomorphisms `γ_i(G) → γ_i(𝔤) / γ_{i+1}(𝔤)` with kernel `γ_{i+1}(G)`.

## References

- L. J. Corwin and F. P. Greenleaf, *Representations of Nilpotent Lie Groups and Their
  Applications*, Cambridge University Press, 1990, Theorem 1.2.1 and Corollary 1.2.2.
- V. S. Varadarajan, *Lie Groups, Lie Algebras, and Their Representations*, Graduate Texts in
  Mathematics **102**, Springer, 1984, Theorem 3.6.2.
* Charlotte Deconinck, Karel Dekimpe, *Nielsen numbers of affine n-valued maps on nilmanifolds*,
  arXiv:2304.04438 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Manifold Set TopologicalSpace Topology
open scoped ContDiff Manifold Pointwise commutatorElement

namespace PaperLib

namespace LieGroup

/-! ### 1. BCH Lie Group Model on a Nilpotent Lie Algebra -/

section BCHModel

/-- The global Baker--Campbell--Hausdorff Lie group model on `EuclideanSpace ℝ (Fin d)` associated
with a finite-dimensional nilpotent real Lie algebra `L` via a linear equivalence
`e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)`. -/
@[ext]
private structure BCHModel (d : ℕ) {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) where
  /-- Underlying Euclidean coordinate vector. -/
  val : EuclideanSpace ℝ (Fin d)

private instance instTopologicalSpaceBCHModel (d : ℕ) {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) : TopologicalSpace (BCHModel d e) :=
  TopologicalSpace.induced BCHModel.val inferInstance

private def bchModelHomeomorph (d : ℕ) {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    BCHModel d e ≃ₜ EuclideanSpace ℝ (Fin d) where
  toFun := BCHModel.val
  invFun := BCHModel.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private instance instT2SpaceBCHModel (d : ℕ) {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) : T2Space (BCHModel d e) :=
  (bchModelHomeomorph d e).symm.t2Space

private instance instSecondCountableBCHModel (d : ℕ) {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) : SecondCountableTopology (BCHModel d e) :=
  (bchModelHomeomorph d e).secondCountableTopology

private instance instConnectedSpaceBCHModel (d : ℕ) {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) : ConnectedSpace (BCHModel d e) :=
  (bchModelHomeomorph d e).symm.surjective.connectedSpace
    (bchModelHomeomorph d e).symm.continuous

private instance instSimplyConnectedSpaceBCHModel (d : ℕ) {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) : SimplyConnectedSpace (BCHModel d e) := by
  let _ : ContractibleSpace (BCHModel d e) :=
    ⟨⟨{ toFun := ContinuousMap.const _ ()
        invFun := ContinuousMap.const _ (⟨0⟩ : BCHModel d e)
        left_inv := ⟨{
          toFun := fun p ↦ ⟨(p.1 : ℝ) • p.2.val⟩
          continuous_toFun := continuous_induced_rng.mpr <|
            (continuous_subtypeVal.comp continuous_fst).smul
              (continuous_induced_dom.comp continuous_snd)
          map_zero_left := fun x ↦ by
            apply BCHModel.ext
            simp only [ContinuousMap.comp_apply, ContinuousMap.const_apply, Set.Icc.coe_zero,
              zero_smul]
          map_one_left := fun x ↦ by
            apply BCHModel.ext
            simp only [Set.Icc.coe_one, one_smul]
            rfl }⟩
        right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩
  infer_instance

private instance instChartedSpaceBCHModel (d : ℕ) {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ChartedSpace (EuclideanSpace ℝ (Fin d)) (BCHModel d e) :=
  let h : BCHModel d e ≃ₜ EuclideanSpace ℝ (Fin d) :=
    { toFun := BCHModel.val
      invFun := BCHModel.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr continuous_id }
  h.toOpenPartialHomeomorph.singletonChartedSpace h.toOpenPartialHomeomorph_source

private instance instHasGroupoidBCHModel (d : ℕ) {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    HasGroupoid (BCHModel d e) (contDiffGroupoid ∞ (𝓡 d)) :=
  let h : BCHModel d e ≃ₜ EuclideanSpace ℝ (Fin d) :=
    { toFun := BCHModel.val
      invFun := BCHModel.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr continuous_id }
  OpenPartialHomeomorph.singleton_hasGroupoid h.toOpenPartialHomeomorph
    h.toOpenPartialHomeomorph_source (contDiffGroupoid ∞ (𝓡 d))

private instance instIsManifoldBCHModel (d : ℕ) {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsManifold (𝓡 d) ∞ (BCHModel d e) := {}

private instance instBoundarylessManifoldBCHModel (d : ℕ) {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    BoundarylessManifold (𝓡 d) (BCHModel d e) where
  isInteriorPoint' _ := by
    simp [ModelWithCorners.IsInteriorPoint]

private lemma bchModel_extChartAt_apply (d : ℕ) {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (x y : BCHModel d e) :
    (extChartAt (𝓡 d) x) y = y.val := rfl

private lemma bchModel_extChartAt_symm_apply (d : ℕ) {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (x : BCHModel d e) (v : EuclideanSpace ℝ (Fin d)) :
    (extChartAt (𝓡 d) x).symm v = ⟨v⟩ := rfl

private instance instGroupBCHModel (d : ℕ) {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [LieModule.IsNilpotent L L] (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Group (BCHModel d e) where
  one := ⟨0⟩
  inv x := ⟨-x.val⟩
  mul x y := ⟨e (_root_.LieAlgebra.bch (e.symm x.val) (e.symm y.val))⟩
  mul_assoc x y z := by
    let _ : FiniteDimensional ℝ L := Module.Finite.equiv e.symm
    ext i
    change e (_root_.LieAlgebra.bch (e.symm (e (_root_.LieAlgebra.bch (e.symm x.val)
        (e.symm y.val)))) (e.symm z.val)) i =
      e (_root_.LieAlgebra.bch (e.symm x.val)
        (e.symm (e (_root_.LieAlgebra.bch (e.symm y.val) (e.symm z.val))))) i
    rw [e.symm_apply_apply, e.symm_apply_apply, LieAlgebra.bch_assoc_of_isNilpotent]
  one_mul x := by
    ext i
    change e (_root_.LieAlgebra.bch (e.symm 0) (e.symm x.val)) i = x.val i
    rw [map_zero, _root_.LieAlgebra.bch_zero_left, e.apply_symm_apply]
  mul_one x := by
    ext i
    change e (_root_.LieAlgebra.bch (e.symm x.val) (e.symm 0)) i = x.val i
    rw [map_zero, _root_.LieAlgebra.bch_zero_right, e.apply_symm_apply]
  inv_mul_cancel x := by
    ext i
    change e (_root_.LieAlgebra.bch (e.symm (-x.val)) (e.symm x.val)) i =
      (0 : EuclideanSpace ℝ (Fin d)) i
    rw [map_neg, _root_.LieAlgebra.bch_of_lie_eq_zero (by simp [neg_lie]), neg_add_cancel,
      map_zero]

private lemma bchModel_one_val {d : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [LieModule.IsNilpotent L L] (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (1 : BCHModel d e).val = 0 := rfl

private lemma bchModel_inv_val {d : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [LieModule.IsNilpotent L L] {e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)} (x : BCHModel d e) :
    x⁻¹.val = -x.val := rfl

private lemma bchModel_mul_val {d : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [LieModule.IsNilpotent L L] {e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)} (x y : BCHModel d e) :
    (x * y).val = e (_root_.LieAlgebra.bch (e.symm x.val) (e.symm y.val)) := rfl

private instance instContMDiffMulBCHModel (d : ℕ) {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [LieModule.IsNilpotent L L] (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ContMDiffMul (𝓡 d) ∞ (BCHModel d e) := by
  have hsm := LieAlgebra.contDiff_bch_of_isNilpotent e
  refine ⟨contMDiff_iff.mpr ⟨?_, fun x y ↦ ?_⟩⟩
  · refine continuous_induced_rng.mpr ?_
    have hm : (BCHModel.val ∘ fun p : BCHModel d e × BCHModel d e ↦ p.1 * p.2) =
        fun p : BCHModel d e × BCHModel d e ↦
          e (_root_.LieAlgebra.bch (e.symm p.1.val) (e.symm p.2.val)) := by
      funext p; exact bchModel_mul_val p.1 p.2
    rw [hm]
    exact hsm.continuous.comp
      (((continuous_induced_dom (f := @BCHModel.val d L _ _ e)).comp
          (continuous_fst : Continuous fun p : BCHModel d e × BCHModel d e ↦ p.1)).prodMk
        ((continuous_induced_dom (f := @BCHModel.val d L _ _ e)).comp
          (continuous_snd : Continuous fun p : BCHModel d e × BCHModel d e ↦ p.2)))
  · have heq : (extChartAt (𝓡 d) y ∘ (fun p : BCHModel d e × BCHModel d e ↦ p.1 * p.2) ∘
        (extChartAt ((𝓡 d).prod (𝓡 d)) x).symm) =
        fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          e (_root_.LieAlgebra.bch (e.symm z.1) (e.symm z.2)) := by
      funext z
      simp only [Function.comp_apply, bchModel_extChartAt_apply, bchModel_mul_val, extChartAt_prod]
      change e (_root_.LieAlgebra.bch
        (e.symm ((extChartAt (𝓡 d) x.1).symm z.1).val)
        (e.symm ((extChartAt (𝓡 d) x.2).symm z.2).val)) = _
      rw [bchModel_extChartAt_symm_apply, bchModel_extChartAt_symm_apply]
    rw [heq]
    exact hsm.contDiffOn

private instance instLieGroupBCHModel (d : ℕ) {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [LieModule.IsNilpotent L L] (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    LieGroup (𝓡 d) ∞ (BCHModel d e) where
  contMDiff_inv := by
    refine contMDiff_iff.mpr
      ⟨continuous_induced_rng.mpr (continuous_neg.comp continuous_induced_dom), fun x y ↦ ?_⟩
    have heq : (extChartAt (𝓡 d) y ∘ (fun a : BCHModel d e ↦ a⁻¹) ∘
        (extChartAt (𝓡 d) x).symm) = fun z : EuclideanSpace ℝ (Fin d) ↦ -z := by
      funext z
      simp only [Function.comp_apply, bchModel_extChartAt_apply, bchModel_inv_val,
        bchModel_extChartAt_symm_apply]
    rw [heq]
    exact contDiff_neg.contDiffOn

private def bchModelLinearEquiv (d : ℕ) {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [LieModule.IsNilpotent L L] (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    L ≃ₗ[ℝ] LeftInvariantDerivation (𝓡 d) (BCHModel d e) :=
  e.trans (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
    (I := 𝓡 d) (G := BCHModel d e)).symm.toLinearEquiv

private lemma lieExp_bchModel_linear (d : ℕ) {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [LieModule.IsNilpotent L L] (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (v : L) :
    lieExp (I := 𝓡 d) (G := BCHModel d e) (bchModelLinearEquiv d e v) = ⟨e v⟩ := by
  let γ : ContinuousMonoidHom (Multiplicative (EuclideanSpace ℝ (Fin 1))) (BCHModel d e) :=
    { toFun := fun g ↦ ⟨((Multiplicative.toAdd g).ofLp 0) • e v⟩
      map_one' := by
        apply BCHModel.ext
        rw [bchModel_one_val]
        simp
      map_mul' := fun g₁ g₂ ↦ by
        apply BCHModel.ext
        rw [bchModel_mul_val]
        have h1 : e.symm (((Multiplicative.toAdd g₁).ofLp 0) • e v) =
            ((Multiplicative.toAdd g₁).ofLp 0) • v := by
          rw [map_smul, e.symm_apply_apply]
        have h2 : e.symm (((Multiplicative.toAdd g₂).ofLp 0) • e v) =
            ((Multiplicative.toAdd g₂).ofLp 0) • v := by
          rw [map_smul, e.symm_apply_apply]
        rw [h1, h2, _root_.LieAlgebra.bch_of_lie_eq_zero (by simp [smul_lie, lie_smul, lie_self]),
          map_add, map_smul, map_smul, ← add_smul]
        rfl
      continuous_toFun := continuous_induced_rng.mpr <|
        ((continuous_apply (0 : Fin 1)).comp
          ((PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).comp continuous_toAdd)).smul
            continuous_const }
  let φ := ContinuousMonoidHom.toContMDiffMonoidMorphism (𝓡 1) (𝓡 d) γ
  let e₀ := leftInvariantDerivationLinearIsometryEquivModelVectorSpace
    (I := 𝓡 1) (G := Multiplicative (EuclideanSpace ℝ (Fin 1)))
  let e₁ := leftInvariantDerivationLinearIsometryEquivModelVectorSpace
    (I := 𝓡 d) (G := BCHModel d e)
  let X₀ : LeftInvariantDerivation (𝓡 1) (Multiplicative (EuclideanSpace ℝ (Fin 1))) :=
    e₀.symm (EuclideanSpace.single 0 1)
  have hlie : lieMap φ X₀ = bchModelLinearEquiv d e v := by
    apply e₁.injective
    have heq1 : e₁ (lieMap φ X₀) =
        (leftInvariantDerivationLieEquivGroupLieAlgebra
          (I := 𝓡 d) (G := BCHModel d e) BoundarylessManifold.isInteriorPoint) (lieMap φ X₀) :=
      (leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply _).trans
        (leftInvariantDerivationLieEquivGroupLieAlgebra_apply _ _).symm
    have heq0 : e₀ X₀ =
        (leftInvariantDerivationLieEquivGroupLieAlgebra
          (I := 𝓡 1) (G := Multiplicative (EuclideanSpace ℝ (Fin 1)))
          BoundarylessManifold.isInteriorPoint) X₀ :=
      (leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply _).trans
        (leftInvariantDerivationLieEquivGroupLieAlgebra_apply _ _).symm
    rw [heq1, leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap, ← heq0]
    have hX₀ : e₀ X₀ = EuclideanSpace.single 0 1 := e₀.apply_symm_apply _
    rw [hX₀]
    have hchart : (extChartAt (𝓡 d) (1 : BCHModel d e)) ∘ φ ∘
        (extChartAt (𝓡 1) (1 : Multiplicative (EuclideanSpace ℝ (Fin 1)))).symm =
        fun x : EuclideanSpace ℝ (Fin 1) ↦ (x.ofLp 0) • e v := by
      funext x
      simp only [Function.comp_apply, bchModel_extChartAt_apply]
      rw [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
      rfl
    let T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := fun x ↦ (x.ofLp 0) • e v
        map_add' := fun x y ↦ by simp [add_smul]
        map_smul' := fun c x ↦ by simp [smul_smul]
        cont := ((continuous_apply (0 : Fin 1)).comp
          (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ))).smul continuous_const }
    have hd : HasMFDerivAt (𝓡 1) (𝓡 d) φ 1 T := by
      refine ⟨φ.contMDiff_toFun.continuous.continuousAt, ?_⟩
      have hwr : writtenInExtChartAt (𝓡 1) (𝓡 d) 1 ⇑φ =
          fun x : EuclideanSpace ℝ (Fin 1) ↦ (x.ofLp 0) • e v := by
        change (extChartAt (𝓡 d) (φ 1)) ∘ φ ∘
          (extChartAt (𝓡 1) (1 : Multiplicative (EuclideanSpace ℝ (Fin 1)))).symm = _
        rw [map_one, hchart]
      rw [hwr, ModelWithCorners.range_eq_univ]
      convert T.hasFDerivAt.hasFDerivWithinAt
      ext z
      rfl
    rw [hd.mfderiv]
    dsimp only [T, bchModelLinearEquiv]
    rw [LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv]
    change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 • e v = e₁ (e₁.symm (e v))
    rw [e₁.apply_symm_apply, PiLp.ofLp_single, Pi.single_eq_same, one_smul]
  have h1 : lieExp (I := 𝓡 1) X₀ = Multiplicative.ofAdd (EuclideanSpace.single 0 1) :=
    QuotientGroup.lieExp_euclidean_eq (EuclideanSpace.single 0 1)
  have hmap := map_lieExp φ X₀
  dsimp only at hmap
  rw [hlie, h1] at hmap
  simpa [φ, γ] using hmap.symm

private def lieEquiv_bchModel (d : ℕ) {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [LieModule.IsNilpotent L L] (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    L ≃ₗ⁅ℝ⁆ LeftInvariantDerivation (𝓡 d) (BCHModel d e) :=
  { bchModelLinearEquiv d e with
    map_lie' := fun {u v} ↦ by
      let D := bchModelLinearEquiv d e
      let _ : FiniteDimensional ℝ L := Module.Finite.equiv e.symm
      obtain ⟨s, hs⟩ := (LieModule.isNilpotent_iff ℝ L L).mp inferInstance
      have hbot : (_root_.LieAlgebra.lowerCentralFiltration ℝ L (s + 1)).toSubmodule = ⊥ := by
        rw [_root_.LieAlgebra.lowerCentralFiltration_succ, hs]; rfl
      let c : ℝ → LeftInvariantDerivation (𝓡 d) (BCHModel d e) :=
        fun t ↦ D (_root_.LieAlgebra.bch (t • u) (t • v))
      have hc_eq : c = fun t : ℝ ↦ ∑ n ∈ Finset.range (s + 1),
          t ^ n • D (_root_.LieAlgebra.bchTerm n u v) := by
        funext t
        dsimp only [c]
        rw [LieAlgebra.bch_eq_sum_of_lowerCentral_eq_bot hbot, map_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [_root_.LieAlgebra.bchTerm_smul, map_smul]
      have hc_cont : Continuous c := by
        rw [hc_eq]
        have hsum_cont : ∀ S : Finset ℕ, Continuous (fun t : ℝ ↦
            ∑ n ∈ S, t ^ n • D (_root_.LieAlgebra.bchTerm n u v)) := fun S ↦ by
          induction S using Finset.induction with
          | empty => simp [continuous_const]
          | insert a S ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact ((continuous_id.pow a).smul continuous_const).add ih
        exact hsum_cont (Finset.range (s + 1))
      have hc_0 : Tendsto c (𝓝 0) (𝓝 0) := by
        have hc0 : c 0 = 0 := by simp [c]
        simpa [hc0] using hc_cont.tendsto 0
      have hev_log : ∀ᶠ t : ℝ in 𝓝 0, lieLog (I := 𝓡 d) (lieExp (I := 𝓡 d) (c t)) = c t :=
        hc_0.eventually (eventually_lieLog_lieExp (I := 𝓡 d) (G := BCHModel d e))
      have hexp_c : ∀ t : ℝ, lieExp (I := 𝓡 d) (c t) =
          lieExp (I := 𝓡 d) (t • D u) * lieExp (I := 𝓡 d) (t • D v) := fun t ↦ by
        rw [lieExp_bchModel_linear, ← map_smul, ← map_smul, lieExp_bchModel_linear,
          lieExp_bchModel_linear]
        apply BCHModel.ext
        rw [bchModel_mul_val, e.symm_apply_apply, e.symm_apply_apply]
      have hbig1 := LeftInvariantDerivation.isBigO_lieLog_lieExp_mul_lieExp_sub_bch
        (I := 𝓡 d) (G := BCHModel d e)
      have hp_0 : Tendsto (fun t : ℝ ↦ (t • D u, t • D v)) (𝓝 0) (𝓝 (0, 0)) := by
        have h1 : Tendsto (fun t : ℝ ↦ t • D u) (𝓝 0) (𝓝 0) := by
          have hc : Continuous fun t : ℝ ↦ t • D u := continuous_id.smul continuous_const
          simpa using hc.tendsto 0
        have h2 : Tendsto (fun t : ℝ ↦ t • D v) (𝓝 0) (𝓝 0) := by
          have hc : Continuous fun t : ℝ ↦ t • D v := continuous_id.smul continuous_const
          simpa using hc.tendsto 0
        simpa [nhds_prod_eq] using h1.prodMk h2
      have hbig1' : (fun t : ℝ ↦ c t - (t • D u + t • D v + (t ^ 2 * 2⁻¹) • ⁅D u, D v⁆)) =O[𝓝 0]
          fun t : ℝ ↦ |t| ^ 3 := by
        have hcomp := hbig1.comp_tendsto hp_0
        have hrhs : (fun t : ℝ ↦ ‖t • D u‖ * ‖t • D v‖ * (‖t • D u‖ + ‖t • D v‖)) =O[𝓝 0]
            fun t : ℝ ↦ |t| ^ 3 := by
          refine Asymptotics.isBigO_iff.mpr ⟨‖D u‖ * ‖D v‖ * (‖D u‖ + ‖D v‖),
            Eventually.of_forall fun t ↦ ?_⟩
          simp only [Real.norm_eq_abs, norm_smul, abs_pow, abs_abs]
          have hnonneg : 0 ≤ |t| * ‖D u‖ * (|t| * ‖D v‖) * (|t| * ‖D u‖ + |t| * ‖D v‖) := by
            positivity
          rw [abs_of_nonneg hnonneg]
          have heq : |t| * ‖D u‖ * (|t| * ‖D v‖) * (|t| * ‖D u‖ + |t| * ‖D v‖) =
              ‖D u‖ * ‖D v‖ * (‖D u‖ + ‖D v‖) * |t| ^ 3 := by ring
          rw [heq]
        refine (hcomp.trans hrhs).congr' ?_ EventuallyEq.rfl
        filter_upwards [hev_log] with t ht
        simp only [Function.comp_apply, ← hexp_c t, ht, smul_lie, lie_smul, smul_smul]
        ring_nf
      have hbig2' : (fun t : ℝ ↦ c t - (t • D u + t • D v + (t ^ 2 * 2⁻¹) • D ⁅u, v⁆)) =O[𝓝 0]
          fun t : ℝ ↦ |t| ^ 3 := by
        have hdiff : ∀ t : ℝ, c t - (t • D u + t • D v + (t ^ 2 * 2⁻¹) • D ⁅u, v⁆) =
            ∑ n ∈ Finset.Ico 3 (s + 1), t ^ n • D (_root_.LieAlgebra.bchTerm n u v) := fun t ↦ by
          rw [hc_eq]
          dsimp only
          have h03 : ∑ n ∈ Finset.range 3, t ^ n • D (_root_.LieAlgebra.bchTerm n u v) =
              t • D u + t • D v + (t ^ 2 * 2⁻¹) • D ⁅u, v⁆ := by
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
              _root_.LieAlgebra.bchTerm_zero, _root_.LieAlgebra.bchTerm_one,
              _root_.LieAlgebra.bchTerm_two, map_zero, smul_zero, pow_one, map_add, map_smul,
              smul_add, smul_smul]
          rcases le_or_gt (s + 1) 3 with hs3 | hs3
          · have hsum_eq : ∑ n ∈ Finset.range (s + 1), t ^ n • D (_root_.LieAlgebra.bchTerm n u v) =
                ∑ n ∈ Finset.range 3, t ^ n • D (_root_.LieAlgebra.bchTerm n u v) := by
              refine Finset.sum_subset (Finset.range_mono hs3) fun n _ hns ↦ ?_
              rw [Finset.mem_range, not_lt] at hns
              rw [LieAlgebra.bchTerm_eq_zero_of_lowerCentral_eq_bot hbot u v hns, map_zero,
                smul_zero]
            rw [hsum_eq, h03, Finset.Ico_eq_empty_of_le hs3, Finset.sum_empty, sub_self]
          · rw [← Finset.sum_range_add_sum_Ico _ (by omega : 3 ≤ s + 1), h03,
              add_sub_cancel_left]
        simp_rw [hdiff]
        have hsum_fn : (fun t : ℝ ↦ ∑ n ∈ Finset.Ico 3 (s + 1),
            t ^ n • D (_root_.LieAlgebra.bchTerm n u v)) =
            ∑ n ∈ Finset.Ico 3 (s + 1),
              fun t : ℝ ↦ t ^ n • D (_root_.LieAlgebra.bchTerm n u v) := by
          funext t; simp [Finset.sum_apply]
        rw [hsum_fn]
        refine Asymptotics.IsBigO.sum fun n hn ↦ ?_
        have hn3 : 3 ≤ n := (Finset.mem_Ico.mp hn).1
        refine Asymptotics.isBigO_iff.mpr ⟨‖D (_root_.LieAlgebra.bchTerm n u v)‖, ?_⟩
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
        rw [norm_smul, Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg t) ht.le hn3)
          (norm_nonneg _)
      have hquad : (fun t : ℝ ↦ (t ^ 2 * 2⁻¹) • (D ⁅u, v⁆ - ⁅D u, D v⁆)) =O[𝓝 0]
          fun t : ℝ ↦ |t| ^ 3 := by
        have hsub := hbig1'.sub hbig2'
        refine hsub.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
        simp [smul_sub]
      obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hquad
      rw [Metric.eventually_nhds_iff_ball] at hC
      obtain ⟨δ, hδ, hball⟩ := hC
      set w := D ⁅u, v⁆ - ⁅D u, D v⁆
      have hw0 : w = 0 := by
        rw [← norm_eq_zero]
        refine le_antisymm ?_ (norm_nonneg _)
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let t := min (δ / 2) (ε / (2 * (|C| + 1)))
        have ht_pos : 0 < t := lt_min (by linarith) (div_pos hε (by positivity))
        have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hb := hball t ht_ball
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_sq, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
          Real.norm_of_nonneg (by positivity)] at hb
        have hdiv : 2⁻¹ * ‖w‖ ≤ C * t := by
          have h1 : t ^ 2 * (2⁻¹ * ‖w‖) ≤ t ^ 2 * (C * t) := by
            calc t ^ 2 * (2⁻¹ * ‖w‖) = t ^ 2 * 2⁻¹ * ‖w‖ := by ring
              _ ≤ C * t ^ 3 := by simpa [abs_of_pos ht_pos] using hb
              _ = t ^ 2 * (C * t) := by ring
          exact le_of_mul_le_mul_left h1 (sq_pos_of_pos ht_pos)
        have hle : ‖w‖ ≤ 2 * (|C| + 1) * t := by
          have hC' : C * t ≤ (|C| + 1) * t :=
            mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) ht_pos.le
          linarith
        have hε' : 2 * (|C| + 1) * t ≤ ε := by
          calc 2 * (|C| + 1) * t ≤ 2 * (|C| + 1) * (ε / (2 * (|C| + 1))) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
            _ = ε := by field_simp [show (0 : ℝ) < |C| + 1 by positivity]
        linarith
      exact sub_eq_zero.mp hw0 }

private lemma lieExp_bchModel (d : ℕ) {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [LieModule.IsNilpotent L L] (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (v : L) :
    lieExp (I := 𝓡 d) (G := BCHModel d e) (lieEquiv_bchModel d e v) = ⟨e v⟩ :=
  lieExp_bchModel_linear d e v

/-- **Global BCH Lie Group Model on a Nilpotent Lie Algebra**: for any finite-dimensional
nilpotent Hausdorff topological real Lie algebra `L` identified with `EuclideanSpace ℝ (Fin d)`
via `e`, there exists a connected, simply connected, Hausdorff, second-countable smooth real Lie
group `G` modeled on `EuclideanSpace ℝ (Fin d)` realizing the global BCH multiplication on `L` and
whose Lie algebra is isomorphic to `L` with exponential map identifying `v` with `toFun v`. -/
theorem exists_bchLieGroup (d : ℕ) {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [LieModule.IsNilpotent L L] (e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : T2Space G)
      (_ : SecondCountableTopology G) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) G)
      (_ : LieGroup (𝓡 d) ∞ G) (_ : ConnectedSpace G) (_ : SimplyConnectedSpace G)
      (toFun : L → G) (invFun : G → L),
      Function.LeftInverse invFun toFun ∧ Function.RightInverse invFun toFun ∧
      Continuous toFun ∧ Continuous invFun ∧
      toFun 0 = 1 ∧ (∀ u v, toFun (_root_.LieAlgebra.bch u v) = toFun u * toFun v) ∧
      ∃ D : L ≃ₗ⁅ℝ⁆ LeftInvariantDerivation (𝓡 d) G,
        (∀ v, lieExp (I := 𝓡 d) (D v) = toFun v) ∧
        ContMDiff (𝓡 d) 𝓘(ℝ, LeftInvariantDerivation (𝓡 d) G) ∞ (fun g ↦ D (invFun g)) := by
  let _ : FiniteDimensional ℝ L := Module.Finite.equiv e.symm
  let M := BCHModel d e
  let toFun : L → M := fun v ↦ ⟨e v⟩
  let invFun : M → L := fun m ↦ e.symm m.val
  have hcont_to : Continuous toFun :=
    continuous_induced_rng.mpr e.toLinearMap.continuous_of_finiteDimensional
  have hcont_inv : Continuous invFun :=
    e.symm.toLinearMap.continuous_of_finiteDimensional.comp continuous_induced_dom
  have hval_sm : ContMDiff (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
      (BCHModel.val (d := d) (e := e)) :=
    contMDiff_iff.mpr ⟨continuous_induced_dom, fun x y ↦ by
      have heq : (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y ∘
          BCHModel.val (d := d) (e := e) ∘ (extChartAt (𝓡 d) x).symm) = id := by
        funext z; rfl
      rw [heq]; exact contDiff_id.contDiffOn⟩
  let D := lieEquiv_bchModel d e
  have hD_sm : ContMDiff (𝓡 d) 𝓘(ℝ, LeftInvariantDerivation (𝓡 d) M) ∞
      (fun g ↦ D (invFun g)) := by
    let eL : EuclideanSpace ℝ (Fin d) →L[ℝ] LeftInvariantDerivation (𝓡 d) M :=
      (e.symm.trans D.toLinearEquiv).toContinuousLinearMap
    exact eL.contDiff.contMDiff.comp hval_sm
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, toFun, invFun,
    fun v ↦ e.symm_apply_apply v, fun m ↦ BCHModel.ext (e.apply_symm_apply m.val),
    hcont_to, hcont_inv,
    BCHModel.ext (by dsimp [toFun]; rw [bchModel_one_val, map_zero]),
    fun u v ↦ BCHModel.ext (by
      dsimp [toFun]; rw [bchModel_mul_val, e.symm_apply_apply, e.symm_apply_apply]),
    D, fun v ↦ lieExp_bchModel d e v, hD_sm⟩

end BCHModel

/-! ### 2. Global Smooth Logarithm and Lower Central Correspondence -/

section GlobalLogAndLowerCentral

/-- **Global Smooth Exponential Inverse** (Corwin--Greenleaf 1990, Theorem 1.2.1;
Varadarajan 1984, Theorem 3.6.2): on any connected, simply connected, nilpotent, Hausdorff,
second-countable smooth real Lie group `G` modeled on `EuclideanSpace ℝ (Fin d)`, `lieExp` admits
a global smooth two-sided inverse `log`. -/
theorem nilpotent_exists_smooth_lieLog (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] [SimplyConnectedSpace G] [Group.IsNilpotent G] :
    ∃ log : G → LeftInvariantDerivation (𝓡 d) G,
      ContMDiff (𝓡 d) 𝓘(ℝ, LeftInvariantDerivation (𝓡 d) G) ∞ log ∧
        Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G)) ∧
        Function.RightInverse log (lieExp (I := 𝓡 d) (G := G)) := by
  let _ : LieModule.IsNilpotent (LeftInvariantDerivation (𝓡 d) G)
      (LeftInvariantDerivation (𝓡 d) G) := isLieNilpotent_of_isNilpotent (𝓡 d)
  let e := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓡 d) (G := G)
  let M := BCHModel d e.toLinearEquiv
  let D := lieEquiv_bchModel d e.toLinearEquiv
  obtain ⟨Φ, hΦ_lie, _⟩ :=
    LieIntegration.existsUnique_contMDiffMonoidMorphism_of_lieHom (I := 𝓡 d) (G := G)
      (I' := 𝓡 d) (G' := M) D.toLieHom
  obtain ⟨Ψ, hΨ_lie, _⟩ :=
    LieIntegration.existsUnique_contMDiffMonoidMorphism_of_lieHom (I := 𝓡 d) (G := M)
      (I' := 𝓡 d) (G' := G) D.symm.toLieHom
  have hΨΦ : Ψ.comp Φ = ContMDiffMonoidMorphism.id := by
    obtain ⟨u, _, hu⟩ := LieIntegration.existsUnique_contMDiffMonoidMorphism_of_lieHom
      (I := 𝓡 d) (G := G) (I' := 𝓡 d) (G' := G) LieHom.id
    have h1 : Ψ.comp Φ = u := hu (Ψ.comp Φ) (by
      dsimp only; rw [lieMap_comp, hΨ_lie, hΦ_lie]; ext x; simp)
    have h2 : ContMDiffMonoidMorphism.id = u := hu ContMDiffMonoidMorphism.id (by
      dsimp only; rw [lieMap_id]; rfl)
    exact h1.trans h2.symm
  have hΦ_inj : Function.Injective Φ := fun x y hxy ↦ by
    have h : (Ψ.comp Φ) x = (Ψ.comp Φ) y := by
      rw [ContMDiffMonoidMorphism.coe_comp, Function.comp_apply, Function.comp_apply, hxy]
    rw [hΨΦ, ContMDiffMonoidMorphism.coe_id] at h
    exact h
  let valMap : M → EuclideanSpace ℝ (Fin d) := BCHModel.val
  have hval_sm : ContMDiff (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ valMap :=
    contMDiff_iff.mpr ⟨continuous_induced_dom, fun x y ↦ by
      have heq : (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) y ∘ valMap ∘
          (extChartAt (𝓡 d) x).symm) = id := by
        funext z
        simp only [Function.comp_apply, id_eq, valMap]
        rfl
      rw [heq]
      exact contDiff_id.contDiffOn⟩
  let log : G → LeftInvariantDerivation (𝓡 d) G := fun g ↦ e.symm (Φ g).val
  refine ⟨log, (e.symm.toContinuousLinearEquiv.contDiff.contMDiff).comp
      (hval_sm.comp Φ.contMDiff_toFun), fun v ↦ ?_, fun g ↦ hΦ_inj ?_⟩
  · dsimp only [log]
    rw [map_lieExp, hΦ_lie]
    change e.symm (lieExp (I := 𝓡 d) (G := M) (D v)).val = v
    rw [lieExp_bchModel]
    exact e.symm_apply_apply v
  · rw [map_lieExp, hΦ_lie]
    change lieExp (I := 𝓡 d) (G := M) (D (e.symm (Φ g).val)) = Φ g
    rw [lieExp_bchModel]
    apply BCHModel.ext
    exact e.apply_symm_apply (Φ g).val

private lemma bchBracketCoeff_mem_lieIdeal {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (I : LieIdeal ℝ L) {H : ℕ → L} (k r : ℕ) (hk : 1 ≤ k)
    (hH : ∀ j, 1 ≤ j → j ≤ r → H j ∈ I) :
    _root_.LieAlgebra.bchBracketCoeff H k r ∈ I := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    rw [_root_.LieAlgebra.bchBracketCoeff_succ]
    refine sum_mem fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [_root_.LieAlgebra.bchBracketCoeff_zero]
      exact I.lie_mem (I.smul_mem _ (hH (r - j + 1) (by omega) (by omega)))
    · exact I.lie_mem (ih (r - j) hk_pos fun m hm1 hm2 ↦ hH m hm1 (by omega))

private lemma bchTerm_mem_lieIdeal {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (I : LieIdeal ℝ L) {u v : L} (hu : u ∈ I) (hv : v ∈ I) :
    ∀ n : ℕ, 1 ≤ n → _root_.LieAlgebra.bchTerm n u v ∈ I := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases n with _ | _ | m
    · omega
    · simpa [_root_.LieAlgebra.bchTerm_one] using add_mem hu hv
    · rw [_root_.LieAlgebra.bchTerm_succ_succ]
      refine I.smul_mem _ (sub_mem (I.smul_mem _ ?_) (sum_mem fun j hj ↦ I.smul_mem _ ?_))
      · have had_mem : ∀ k : ℕ, ((_root_.LieAlgebra.ad ℝ L v) ^ k) u ∈ I := fun k ↦ by
          induction k with
          | zero => simpa using hu
          | succ k ihk =>
            rw [pow_succ', mul_apply_eq_comp, _root_.LieAlgebra.ad_apply]
            exact I.lie_mem ihk
        exact had_mem (m + 1)
      · exact bchBracketCoeff_mem_lieIdeal I j (m + 1) (Finset.mem_Icc.mp hj).1
          fun k hk1 hk2 ↦ ih k (by omega) hk1

private lemma bchBracketCoeff_mem_comm_lieIdeal {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (I : LieIdeal ℝ L) {H : ℕ → L} (k r : ℕ) (hk : 1 ≤ k)
    (hH : ∀ j, 1 ≤ j → j ≤ r → H j ∈ I) :
    _root_.LieAlgebra.bchBracketCoeff H k r ∈ ⁅(⊤ : LieIdeal ℝ L), I⁆ := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    rw [_root_.LieAlgebra.bchBracketCoeff_succ]
    refine sum_mem fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [_root_.LieAlgebra.bchBracketCoeff_zero]
      exact LieSubmodule.lie_mem_lie trivial (I.smul_mem _ (hH (r - j + 1) (by omega) (by omega)))
    · exact (⁅(⊤ : LieIdeal ℝ L), I⁆).lie_mem
        (ih (r - j) hk_pos fun m hm1 hm2 ↦ hH m hm1 (by omega))

private lemma bchTerm_mem_comm_lieIdeal {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (I : LieIdeal ℝ L) {u v : L} (hu : u ∈ I) (hv : v ∈ I) :
    ∀ n : ℕ, 2 ≤ n → _root_.LieAlgebra.bchTerm n u v ∈ ⁅(⊤ : LieIdeal ℝ L), I⁆ := by
  have hle_I : ⁅(⊤ : LieIdeal ℝ L), I⁆ ≤ I := by
    rw [← LieSubmodule.toSubmodule_le_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span']
    exact Submodule.span_le.mpr fun _ ⟨_, _, _, hy, heq⟩ ↦ heq ▸ I.lie_mem hy
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases n with _ | _ | m
    · omega
    · omega
    · rw [_root_.LieAlgebra.bchTerm_succ_succ]
      refine ⁅(⊤ : LieIdeal ℝ L), I⁆.smul_mem _ (sub_mem (⁅(⊤ : LieIdeal ℝ L), I⁆.smul_mem _ ?_)
        (sum_mem fun j hj ↦ ⁅(⊤ : LieIdeal ℝ L), I⁆.smul_mem _ ?_))
      · have had_mem : ∀ k : ℕ, 1 ≤ k →
            ((_root_.LieAlgebra.ad ℝ L v) ^ k) u ∈ ⁅(⊤ : LieIdeal ℝ L), I⁆ := fun k hk ↦ by
          induction k with
          | zero => omega
          | succ k ihk =>
            rcases Nat.eq_zero_or_pos k with rfl | hk_pos
            · simpa [_root_.LieAlgebra.ad_apply] using LieSubmodule.lie_mem_lie trivial hu
            · rw [pow_succ', mul_apply_eq_comp, _root_.LieAlgebra.ad_apply]
              exact ⁅(⊤ : LieIdeal ℝ L), I⁆.lie_mem (ihk hk_pos)
        exact had_mem (m + 1) (by omega)
      · exact bchBracketCoeff_mem_comm_lieIdeal I j (m + 1) (Finset.mem_Icc.mp hj).1
          fun k hk1 hk2 ↦ by
            rcases eq_or_lt_of_le hk1 with rfl | hk2'
            · simpa [_root_.LieAlgebra.bchTerm_one] using add_mem hu hv
            · exact hle_I (ih k (by omega) hk2')

private lemma ad_pow_eq_zero_of_lowerCentral_eq_bot {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] {s : ℕ}
    (hbot : (_root_.LieAlgebra.lowerCentralFiltration ℝ
      (LeftInvariantDerivation (𝓡 d) G) (s + 1)).toSubmodule = ⊥)
    (u : LeftInvariantDerivation (𝓡 d) G) {k : ℕ} (hk : s + 1 ≤ k) :
    (LeftInvariantDerivation.adCLM (𝓡 d) G u) ^ k = 0 := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  have hpow : ∀ m : ℕ, ((_root_.LieAlgebra.ad ℝ (LeftInvariantDerivation (𝓡 d) G) u) ^ m) y ∈
      _root_.LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) (m + 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ', mul_apply_eq_comp, _root_.LieAlgebra.ad_apply,
        _root_.LieAlgebra.lowerCentralFiltration_succ_of_pos (by omega)]
      exact LieSubmodule.lie_mem_lie trivial ihm
  have hle : _root_.LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) (k + 1) ≤
      _root_.LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) (s + 1) :=
    _root_.LieAlgebra.antitone_lowerCentralFiltration ℝ _ (by omega)
  have heq : ∀ m : ℕ, ((LeftInvariantDerivation.adCLM (𝓡 d) G u) ^ m) y =
      ((_root_.LieAlgebra.ad ℝ (LeftInvariantDerivation (𝓡 d) G) u) ^ m) y := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ihm =>
      rw [pow_succ', mul_apply_eq_comp, LeftInvariantDerivation.adCLM_apply,
        ihm, pow_succ', mul_apply_eq_comp, _root_.LieAlgebra.ad_apply]
  rw [heq k, zero_apply]
  exact (Submodule.mem_bot ℝ).mp (hbot ▸ hle (hpow k))

private lemma lowerCentralFiltration_subset_image_lieExp (d : ℕ) (G : Type*) [Group G]
    [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [SimplyConnectedSpace G] [Group.IsNilpotent G] :
    ∀ i : ℕ, (Group.lowerCentralFiltration G i : Set G) ⊆
      lieExp (I := 𝓡 d) ''
        (LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) i : Set _) := by
  let _ : LieModule.IsNilpotent (LeftInvariantDerivation (𝓡 d) G)
      (LeftInvariantDerivation (𝓡 d) G) := isLieNilpotent_of_isNilpotent (𝓡 d)
  obtain ⟨log, -, -, hright⟩ := nilpotent_exists_smooth_lieLog d G
  obtain ⟨s, hs⟩ := (LieModule.isNilpotent_iff ℝ (LeftInvariantDerivation (𝓡 d) G)
    (LeftInvariantDerivation (𝓡 d) G)).mp inferInstance
  have hbot : (_root_.LieAlgebra.lowerCentralFiltration ℝ
      (LeftInvariantDerivation (𝓡 d) G) (s + 1)).toSubmodule = ⊥ := by
    rw [_root_.LieAlgebra.lowerCentralFiltration_succ, hs]; rfl
  intro i
  induction i with
  | zero =>
    intro g _; exact ⟨log g, trivial, hright g⟩
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · intro g _; exact ⟨log g, trivial, hright g⟩
    · let I := LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) (i + 1)
      let H : Subgroup G :=
        { carrier := lieExp (I := 𝓡 d) '' (I : Set _)
          one_mem' := ⟨0, I.zero_mem, lieExp_zero⟩
          mul_mem' := by
            rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
            refine ⟨_root_.LieAlgebra.bch u v, ?_,
              (LieAlgebra.bchConverges_of_isNilpotent u v).lieExp_mul_lieExp_eq_bch.symm⟩
            rw [LieAlgebra.bch_eq_sum_of_lowerCentral_eq_bot hbot]
            exact sum_mem fun n _ ↦ by
              rcases Nat.eq_zero_or_pos n with rfl | hn_pos
              · simp [I.zero_mem]
              · exact bchTerm_mem_lieIdeal I hu hv n hn_pos
          inv_mem' := by
            rintro _ ⟨u, hu, rfl⟩
            exact ⟨-u, I.neg_mem hu, lieExp_neg (I := 𝓡 d) u⟩ }
      change (Group.lowerCentralFiltration G (i + 1) : Set G) ⊆ (H : Set G)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
      rw [SetLike.coe_subset_coe, Group.lowerCentralFiltration_succ,
        Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm, Subgroup.commutator_le]
      intro g _ h hh
      have hh' : h ∈ (Group.lowerCentralFiltration G (j + 1) : Set G) := by
        simpa [Group.lowerCentralFiltration_succ] using hh
      obtain ⟨u, -, rfl⟩ : ∃ u, True ∧ lieExp (I := 𝓡 d) u = g := ⟨log g, trivial, hright g⟩
      obtain ⟨v, hv, rfl⟩ := ih hh'
      have hconj : lieExp (I := 𝓡 d) u * lieExp (I := 𝓡 d) v * (lieExp (I := 𝓡 d) u)⁻¹ =
          lieExp (I := 𝓡 d) (LeftInvariantDerivation.AdCLM (𝓡 d) (lieExp (I := 𝓡 d) u) v) := by
        let _ : ContinuousMul G := ⟨(contMDiff_mul (I := 𝓡 d) (n := ∞) (G := G)).continuous⟩
        have hcc : Continuous (fun x : G ↦ lieExp (I := 𝓡 d) u * x * (lieExp (I := 𝓡 d) u)⁻¹) :=
          (continuous_const.mul continuous_id).mul continuous_const
        have hd := LieGroup.differentialEnd_conj_eq_Ad (d := d) (G := G) (lieExp (I := 𝓡 d) u) hcc
        have he := LieGroup.lieExp_differentialEnd (MulAut.conj (lieExp (I := 𝓡 d) u)).toMonoidHom
          hcc v
        rw [hd] at he
        simp [MulAut.conj_apply] at he ⊢
      have hexp_ad : LeftInvariantDerivation.AdCLM (𝓡 d) (lieExp (I := 𝓡 d) u) =
          ∑ k ∈ Finset.range (s + 1), (k.factorial : ℝ)⁻¹ •
            (LeftInvariantDerivation.adCLM (𝓡 d) G u) ^ k := by
        rw [LeftInvariantDerivation.AdCLM_lieExp, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
        apply tsum_eq_sum
        intro k hk
        rw [Finset.mem_range, not_lt] at hk
        rw [ad_pow_eq_zero_of_lowerCentral_eq_bot hbot u hk, smul_zero]
      have hAd_eq : LeftInvariantDerivation.AdCLM (𝓡 d) (lieExp (I := 𝓡 d) u) v =
          v + ∑ k ∈ Finset.Ico 1 (s + 1), ((k.factorial : ℝ)⁻¹) •
            ((_root_.LieAlgebra.ad ℝ (LeftInvariantDerivation (𝓡 d) G) u) ^ k) v := by
        rw [hexp_ad, sum_apply]
        have hsplit : Finset.range (s + 1) = {0} ∪ Finset.Ico 1 (s + 1) := by
          ext k; simp; omega
        rw [hsplit, Finset.sum_union (by simp), Finset.sum_singleton, pow_zero, Nat.factorial_zero,
          Nat.cast_one, inv_one, one_smul, one_apply_eq_self]
        congr 1
        refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
        clear hk_mem
        rw [smul_apply]
        congr 1
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [pow_succ', mul_apply_eq_comp, LeftInvariantDerivation.adCLM_apply,
            ihk, pow_succ', mul_apply_eq_comp, _root_.LieAlgebra.ad_apply]
      let w := ∑ k ∈ Finset.Ico 1 (s + 1), ((k.factorial : ℝ)⁻¹) •
        ((_root_.LieAlgebra.ad ℝ (LeftInvariantDerivation (𝓡 d) G) u) ^ k) v
      have hw_mem : w ∈ I := by
        refine sum_mem fun k hk ↦ I.smul_mem _ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        clear hk
        induction k with
        | zero => omega
        | succ k ihk =>
          cases k with
          | zero =>
            simp only [Nat.zero_add, pow_one, _root_.LieAlgebra.ad_apply]
            change ⁅u, v⁆ ∈
              LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) (j + 2)
            rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos (by omega : 1 ≤ j + 1)]
            exact LieSubmodule.lie_mem_lie trivial hv
          | succ k =>
            rw [pow_succ', mul_apply_eq_comp, _root_.LieAlgebra.ad_apply]
            exact I.lie_mem (ihk (by omega))
      have hcomm : ⁅lieExp (I := 𝓡 d) u, lieExp (I := 𝓡 d) v⁆ =
          lieExp (I := 𝓡 d) (_root_.LieAlgebra.bch (v + w) (-v)) := by
        rw [commutatorElement_def, hconj, hAd_eq, ← lieExp_neg,
          (LieAlgebra.bchConverges_of_isNilpotent (v + w) (-v)).lieExp_mul_lieExp_eq_bch]
      change ⁅lieExp (I := 𝓡 d) u, lieExp (I := 𝓡 d) v⁆ ∈ H
      rw [hcomm]
      refine ⟨_root_.LieAlgebra.bch (v + w) (-v), ?_, rfl⟩
      rw [LieAlgebra.bch_eq_sum_of_lowerCentral_eq_bot hbot]
      refine sum_mem fun n _ ↦ ?_
      rcases n with _ | _ | m
      · simp [_root_.LieAlgebra.bchTerm_zero, I.zero_mem]
      · simpa [_root_.LieAlgebra.bchTerm_one] using hw_mem
      · have hw_i : w ∈ LieAlgebra.lowerCentralFiltration ℝ
            (LeftInvariantDerivation (𝓡 d) G) (j + 1) :=
          LieAlgebra.antitone_lowerCentralFiltration ℝ _ (Nat.le_succ (j + 1)) hw_mem
        change _root_.LieAlgebra.bchTerm (m + 2) (v + w) (-v) ∈
          LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) (j + 2)
        rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos (by omega : 1 ≤ j + 1)]
        exact bchTerm_mem_comm_lieIdeal _ (add_mem hv hw_i) (neg_mem hv) (m + 2) (by omega)

private lemma map_lowerCentralFiltration_eq_of_surjective {L L' : Type*}
    [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L']
    (f : L →ₗ⁅ℝ⁆ L') (hf : Function.Surjective f) (i : ℕ) :
    LieIdeal.map f (LieAlgebra.lowerCentralFiltration ℝ L i) =
      LieAlgebra.lowerCentralFiltration ℝ L' i := by
  induction i with
  | zero =>
    rw [_root_.LieAlgebra.lowerCentralFiltration_zero,
      _root_.LieAlgebra.lowerCentralFiltration_zero]
    exact eq_top_iff.mpr fun y _ ↦ let ⟨x, hx⟩ := hf y; hx ▸ LieIdeal.mem_map trivial
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [_root_.LieAlgebra.lowerCentralFiltration_one,
        _root_.LieAlgebra.lowerCentralFiltration_one]
      exact eq_top_iff.mpr fun y _ ↦ let ⟨x, hx⟩ := hf y; hx ▸ LieIdeal.mem_map trivial
    · rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos hi_pos,
        _root_.LieAlgebra.lowerCentralFiltration_succ_of_pos hi_pos,
        LieIdeal.map_bracket_eq f hf, ih]
      congr 1
      exact eq_top_iff.mpr fun y _ ↦ let ⟨x, hx⟩ := hf y; hx ▸ LieIdeal.mem_map trivial

private lemma subgroup_map_lowerCentralFiltration_eq_of_surjective {G G' : Type*}
    [Group G] [Group G'] (f : G →* G') (hf : Function.Surjective f) (i : ℕ) :
    Subgroup.map f (Group.lowerCentralFiltration G i) = Group.lowerCentralFiltration G' i := by
  rcases i with _ | k
  · simp [Subgroup.map_top_of_surjective f hf]
  · rw [Group.lowerCentralFiltration_succ, Group.lowerCentralFiltration_succ,
      Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective f hf]

private lemma image_lieExp_lowerCentralFiltration_subset_type0 :
    ∀ (s d : ℕ) (G : Type) [Group G] [TopologicalSpace G] [T2Space G]
      [SecondCountableTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
      [LieGroup (𝓡 d) ∞ G] [ConnectedSpace G] [SimplyConnectedSpace G],
      Group.lowerCentralFiltration G (s + 1) = ⊥ →
      ∀ i : ℕ, lieExp (I := 𝓡 d) ''
        (LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) i : Set _) ⊆
        (Group.lowerCentralFiltration G i : Set G) := by
  intro s
  induction s with
  | zero =>
    intro d G _ _ _ _ _ _ _ _ hs i
    have hbot := lowerCentralFiltration_lieAlgebra_eq_bot_of_isNilpotent (𝓡 d) hs
    have hi_bot : (LieAlgebra.lowerCentralFiltration ℝ
        (LeftInvariantDerivation (𝓡 d) G) i).toSubmodule = ⊥ := by
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · simpa using hbot
      · exact eq_bot_iff.mpr (hbot ▸ LieAlgebra.antitone_lowerCentralFiltration ℝ _ hi_pos)
    rintro _ ⟨v, hv, rfl⟩
    have hv0 : v = 0 := (Submodule.mem_bot ℝ).mp (hi_bot ▸ hv)
    subst hv0
    simp
  | succ s ih =>
    intro d G _ _ _ _ _ _ _ _ hs i
    have _ : Group.IsNilpotent G :=
      Subgroup.nilpotent_iff_lowerCentralSeries.mpr
        ⟨s + 1, by rwa [← Group.lowerCentralFiltration_succ]⟩
    let _ : LieModule.IsNilpotent (LeftInvariantDerivation (𝓡 d) G)
        (LeftInvariantDerivation (𝓡 d) G) := isLieNilpotent_of_isNilpotent (𝓡 d)
    have hbot := lowerCentralFiltration_lieAlgebra_eq_bot_of_isNilpotent (𝓡 d) hs
    obtain ⟨log, _hlog_sm, hleft, hright⟩ := nilpotent_exists_smooth_lieLog d G
    let 𝔤 := LeftInvariantDerivation (𝓡 d) G
    let _ : FiniteDimensional ℝ 𝔤 :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    let Is := LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s + 1)
    let Zs : Subgroup G :=
      { carrier := lieExp (I := 𝓡 d) '' (Is : Set 𝔤)
        one_mem' := ⟨0, Is.zero_mem, lieExp_zero⟩
        mul_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          have hxy : ⁅x, y⁆ = 0 := by
            have hm : ⁅x, y⁆ ∈ LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s + 2) := by
              rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos (by omega)]
              exact LieSubmodule.lie_mem_lie trivial hy
            exact (Submodule.mem_bot ℝ).mp (hbot ▸ hm)
          refine ⟨x + y, Is.add_mem hx hy, ?_⟩
          rw [(LieAlgebra.bchConverges_of_isNilpotent x y).lieExp_mul_lieExp_eq_bch,
            _root_.LieAlgebra.bch_of_lie_eq_zero hxy]
        inv_mem' := by
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨-x, Is.neg_mem hx, lieExp_neg (I := 𝓡 d) x⟩ }
    have hZs_central : ∀ z ∈ Zs, ∀ g : G, z * g = g * z := by
      rintro _ ⟨x, hx, rfl⟩ g
      let u := log g
      have hxu : ⁅x, u⁆ = 0 := by
        have hm : ⁅x, u⁆ ∈ LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s + 2) := by
          rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos (by omega), ← lie_skew]
          exact Submodule.neg_mem _ (LieSubmodule.lie_mem_lie trivial hx)
        exact (Submodule.mem_bot ℝ).mp (hbot ▸ hm)
      have hux : ⁅u, x⁆ = 0 := by rw [← lie_skew, hxu, neg_zero]
      rw [← hright g, (LieAlgebra.bchConverges_of_isNilpotent x u).lieExp_mul_lieExp_eq_bch,
        (LieAlgebra.bchConverges_of_isNilpotent u x).lieExp_mul_lieExp_eq_bch,
        _root_.LieAlgebra.bch_of_lie_eq_zero hxu, _root_.LieAlgebra.bch_of_lie_eq_zero hux,
        add_comm]
    let 𝔮 := 𝔤 ⧸ Is
    let q : 𝔤 →ₗ⁅ℝ⁆ 𝔮 :=
      { toFun := LieSubmodule.Quotient.mk
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_lie' := fun {_ _} ↦ rfl }
    have hq_surj : Function.Surjective q := LieSubmodule.Quotient.surjective_mk' Is
    have _ : FiniteDimensional ℝ 𝔮 := Module.Finite.of_surjective q.toLinearMap hq_surj
    let d' := Module.finrank ℝ 𝔮
    let e_q : 𝔮 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d') :=
      (Module.finBasis ℝ 𝔮).equivFun.trans
        (WithLp.linearEquiv 2 ℝ (Fin d' → ℝ)).symm
    let _ : TopologicalSpace 𝔮 := TopologicalSpace.induced e_q inferInstance
    let _ : IsTopologicalAddGroup 𝔮 :=
      { continuous_add := continuous_induced_rng.mpr (by
          change Continuous fun x : 𝔮 × 𝔮 ↦ e_q (x.1 + x.2)
          simp_rw [map_add]
          exact (continuous_induced_dom.comp continuous_fst).add
            (continuous_induced_dom.comp continuous_snd))
        continuous_neg := continuous_induced_rng.mpr (by
          change Continuous fun x : 𝔮 ↦ e_q (-x)
          simp_rw [map_neg]
          exact continuous_neg.comp continuous_induced_dom) }
    let _ : ContinuousSMul ℝ 𝔮 :=
      ⟨continuous_induced_rng.mpr (by
        change Continuous fun x : ℝ × 𝔮 ↦ e_q (x.1 • x.2)
        simp_rw [map_smul]
        exact continuous_fst.smul (continuous_induced_dom.comp continuous_snd))⟩
    let _ : T2Space 𝔮 :=
      (Homeomorph.mk
        { toFun := e_q
          invFun := e_q.symm
          left_inv := e_q.left_inv
          right_inv := e_q.right_inv }
        continuous_induced_dom
        (continuous_induced_rng.mpr (by
          change Continuous fun x : EuclideanSpace ℝ (Fin d') ↦ e_q (e_q.symm x)
          simp_rw [e_q.apply_symm_apply]
          exact continuous_id))).symm.t2Space
    have hq_nil : LieModule.IsNilpotent 𝔮 𝔮 := by
      rw [LieModule.isNilpotent_iff ℝ]
      refine ⟨s + 1, ?_⟩
      rw [← _root_.LieAlgebra.lowerCentralFiltration_succ,
        ← map_lowerCentralFiltration_eq_of_surjective q hq_surj]
      refine LieSubmodule.toSubmodule_injective (eq_bot_iff.mpr fun y hy ↦ ?_)
      have hle_s : LieIdeal.map q (LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s + 2)) ≤ ⊥ := by
        rw [LieIdeal.map_le_iff_le_comap, ← LieSubmodule.toSubmodule_le_toSubmodule]
        intro x hx
        have hx0 : x = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ hx)
        subst hx0; simp
      exact hle_s hy
    have hq_s : _root_.LieAlgebra.lowerCentralFiltration ℝ 𝔮 (s + 1) = ⊥ := by
      rw [← map_lowerCentralFiltration_eq_of_surjective q hq_surj (s + 1)]
      refine eq_bot_iff.mpr (LieIdeal.map_le_iff_le_comap.mpr fun x hx ↦ ?_)
      change q x = 0
      exact (LieSubmodule.Quotient.mk_eq_zero Is).mpr hx
    let Q := BCHModel d' e_q
    let D_q := lieEquiv_bchModel d' e_q
    let π : G →* Q :=
      { toFun := fun g ↦ ⟨e_q (q (log g))⟩
        map_one' := by
          apply BCHModel.ext
          rw [bchModel_one_val]
          have h0 : log 1 = 0 := hleft.injective (by simp [hright 1])
          simp [h0]
        map_mul' := fun g₁ g₂ ↦ by
          apply BCHModel.ext
          rw [bchModel_mul_val]
          have hlog_mul : log (g₁ * g₂) = _root_.LieAlgebra.bch (log g₁) (log g₂) :=
            hleft.injective (by
              conv_lhs => rw [hright]
              conv_rhs =>
                rw [← (LieAlgebra.bchConverges_of_isNilpotent (log g₁)
                  (log g₂)).lieExp_mul_lieExp_eq_bch, hright, hright])
          have hq_bch : q (_root_.LieAlgebra.bch (log g₁) (log g₂)) =
              _root_.LieAlgebra.bch (q (log g₁)) (q (log g₂)) :=
            q.map_bch_of_finiteDimensional (LieAlgebra.bchConverges_of_isNilpotent _ _)
          change e_q (q (log (g₁ * g₂))) =
            e_q (_root_.LieAlgebra.bch (e_q.symm (e_q (q (log g₁))))
              (e_q.symm (e_q (q (log g₂)))))
          rw [hlog_mul, hq_bch, e_q.symm_apply_apply, e_q.symm_apply_apply] }
    have hπ_surj : Function.Surjective π := fun ⟨y⟩ ↦ by
      obtain ⟨x, hx⟩ := hq_surj (e_q.symm y)
      refine ⟨lieExp (I := 𝓡 d) x, ?_⟩
      ext r; simp [π, hleft x, hx]
    have _ : Group.IsNilpotent Q := by
      refine Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨s + 1, ?_⟩
      rw [← Group.lowerCentralFiltration_succ,
        ← subgroup_map_lowerCentralFiltration_eq_of_surjective π hπ_surj, hs, Subgroup.map_bot]
    have hQ_bot_s : Group.lowerCentralFiltration Q (s + 1) = ⊥ := by
      have hsub := lowerCentralFiltration_subset_image_lieExp d' Q (s + 1)
      have hlie_bot : (_root_.LieAlgebra.lowerCentralFiltration ℝ
          (LeftInvariantDerivation (𝓡 d') Q) (s + 1)).toSubmodule = ⊥ := by
        have hbot_q : LieIdeal.map D_q.toLieHom (_root_.LieAlgebra.lowerCentralFiltration ℝ 𝔮
            (s + 1)) = ⊥ := by
          rw [hq_s]
          exact eq_bot_iff.mpr (LieIdeal.map_le_iff_le_comap.mpr bot_le)
        rw [← map_lowerCentralFiltration_eq_of_surjective D_q.toLieHom D_q.surjective (s + 1),
          hbot_q]
        rfl
      refine eq_bot_iff.mpr fun y hy ↦ Subgroup.mem_bot.mpr ?_
      obtain ⟨v, hv, rfl⟩ := hsub hy
      have hv0 : v = 0 := (Submodule.mem_bot ℝ).mp (hlie_bot ▸ hv)
      subst hv0; exact lieExp_zero
    have hker_π : ∀ g : G, π g = 1 ↔ g ∈ Zs := fun g ↦ by
      rw [BCHModel.ext_iff, bchModel_one_val]
      constructor
      · intro h1
        have hq0 : q (log g) = 0 := e_q.injective (by simpa [π] using h1)
        exact ⟨log g, (LieSubmodule.Quotient.mk_eq_zero Is).mp hq0, hright g⟩
      · rintro ⟨x, hx, rfl⟩
        have hq0 : q (log (lieExp (I := 𝓡 d) x)) = 0 := by
          rw [hleft]; exact (LieSubmodule.Quotient.mk_eq_zero Is).mpr hx
        change e_q (q (log (lieExp (I := 𝓡 d) x))) = 0
        simp [hq0]
    have hπ_exp : ∀ v : 𝔤, π (lieExp (I := 𝓡 d) v) =
        lieExp (I := 𝓡 d') (G := Q) (D_q (q v)) := fun v ↦ by
      rw [lieExp_bchModel]
      ext r; simp [π, hleft v]
    have hinc_mod : ∀ j : ℕ, lieExp (I := 𝓡 d) ''
        (LieAlgebra.lowerCentralFiltration ℝ 𝔤 j : Set _) ⊆
        (Group.lowerCentralFiltration G j : Set G) * (Zs : Set G) := fun j ↦ by
      rintro _ ⟨v, hv, rfl⟩
      have hvQ : D_q (q v) ∈
          LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d') Q) j := by
        rw [← map_lowerCentralFiltration_eq_of_surjective D_q.toLieHom D_q.surjective j,
          ← map_lowerCentralFiltration_eq_of_surjective q hq_surj j]
        exact LieIdeal.mem_map (LieIdeal.mem_map hv)
      have hmemQ : π (lieExp (I := 𝓡 d) v) ∈ Group.lowerCentralFiltration Q j := by
        rw [hπ_exp]
        exact ih d' Q hQ_bot_s j ⟨D_q (q v), hvQ, rfl⟩
      rw [← subgroup_map_lowerCentralFiltration_eq_of_surjective π hπ_surj j] at hmemQ
      obtain ⟨h, hh, hπh⟩ := hmemQ
      refine ⟨h, hh, h⁻¹ * lieExp (I := 𝓡 d) v, (hker_π _).mp ?_, by simp⟩
      rw [map_mul, map_inv, hπh, inv_mul_cancel]
    have hZs_sub : (Zs : Set G) ⊆ (Group.lowerCentralFiltration G (s + 1) : Set G) := by
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · intro z _; simp
      · have hgen : ∀ u : 𝔤, ∀ v ∈ LieAlgebra.lowerCentralFiltration ℝ 𝔤 s,
            lieExp (I := 𝓡 d) ⁅u, v⁆ ∈ Group.lowerCentralFiltration G (s + 1) := by
          intro u v hv
          obtain ⟨h, hh, z, hz, hv_eq⟩ := hinc_mod s ⟨v, hv, rfl⟩
          dsimp only at hv_eq
          have hcomm_mem : ⁅lieExp (I := 𝓡 d) u, lieExp (I := 𝓡 d) v⁆ ∈
              Group.lowerCentralFiltration G (s + 1) := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
            rw [← hv_eq, Group.lowerCentralFiltration_succ, Subgroup.lowerCentralSeries_succ,
              Subgroup.commutator_comm]
            have heq : ⁅lieExp (I := 𝓡 d) u, h * z⁆ = ⁅lieExp (I := 𝓡 d) u, h⁆ := by
              rw [commutatorElement_def, mul_inv_rev]
              calc lieExp (I := 𝓡 d) u * (h * z) * (lieExp (I := 𝓡 d) u)⁻¹ * (z⁻¹ * h⁻¹)
                _ = lieExp (I := 𝓡 d) u * h * (z * (lieExp (I := 𝓡 d) u)⁻¹) * (z⁻¹ * h⁻¹) := by
                    group
                _ = lieExp (I := 𝓡 d) u * h * ((lieExp (I := 𝓡 d) u)⁻¹ * z) * (z⁻¹ * h⁻¹) := by
                    rw [hZs_central z hz]
                _ = lieExp (I := 𝓡 d) u * h * (lieExp (I := 𝓡 d) u)⁻¹ * h⁻¹ := by group
            rw [heq]
            exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
              (by simpa [Group.lowerCentralFiltration_succ] using hh)
          let _ : ContinuousMul G := ⟨(contMDiff_mul (I := 𝓡 d) (n := ∞) (G := G)).continuous⟩
          have hcc : Continuous (fun x : G ↦ lieExp (I := 𝓡 d) u * x * (lieExp (I := 𝓡 d) u)⁻¹) :=
            (continuous_const.mul continuous_id).mul continuous_const
          have hconj : lieExp (I := 𝓡 d) u * lieExp (I := 𝓡 d) v * (lieExp (I := 𝓡 d) u)⁻¹ =
              lieExp (I := 𝓡 d) (v + ⁅u, v⁆) := by
            have hd := LieGroup.differentialEnd_conj_eq_Ad (d := d) (G := G)
              (lieExp (I := 𝓡 d) u) hcc
            have he := LieGroup.lieExp_differentialEnd
              (MulAut.conj (lieExp (I := 𝓡 d) u)).toMonoidHom hcc v
            rw [hd] at he
            have hAd_eq : LeftInvariantDerivation.AdCLM (𝓡 d) (lieExp (I := 𝓡 d) u) v =
                v + ⁅u, v⁆ := by
              have hexp : LeftInvariantDerivation.AdCLM (𝓡 d) (lieExp (I := 𝓡 d) u) =
                  ∑ k ∈ Finset.range (s + 2), (k.factorial : ℝ)⁻¹ •
                    (LeftInvariantDerivation.adCLM (𝓡 d) G u) ^ k := by
                rw [LeftInvariantDerivation.AdCLM_lieExp, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
                apply tsum_eq_sum
                intro k hk
                rw [Finset.mem_range, not_lt] at hk
                rw [ad_pow_eq_zero_of_lowerCentral_eq_bot hbot u hk, smul_zero]
              rw [hexp, sum_apply]
              have hsplit : Finset.range (s + 2) = Finset.range 2 ∪ Finset.Ico 2 (s + 2) := by
                ext k; simp; omega
              rw [hsplit, Finset.sum_union (by simp [Finset.disjoint_iff_ne]; omega)]
              have hrest : ∑ k ∈ Finset.Ico 2 (s + 2),
                  ((k.factorial : ℝ)⁻¹ • (LeftInvariantDerivation.adCLM (𝓡 d) G u) ^ k) v = 0 := by
                refine Finset.sum_eq_zero fun k hk ↦ ?_
                have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
                rw [smul_apply]
                have heq : ((LeftInvariantDerivation.adCLM (𝓡 d) G u) ^ k) v =
                    ((_root_.LieAlgebra.ad ℝ 𝔤 u) ^ k) v := by
                  clear hk hk2; induction k with
                  | zero => rfl
                  | succ k ihk =>
                    rw [pow_succ', mul_apply_eq_comp, LeftInvariantDerivation.adCLM_apply,
                      ihk, pow_succ', mul_apply_eq_comp, _root_.LieAlgebra.ad_apply]
                rw [heq]
                have hm : ∀ m : ℕ, ((_root_.LieAlgebra.ad ℝ 𝔤 u) ^ m) v ∈
                    LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s + m) := fun m ↦ by
                  induction m with
                  | zero => simpa using hv
                  | succ m ihm =>
                    rw [pow_succ', mul_apply_eq_comp, _root_.LieAlgebra.ad_apply,
                      show s + (m + 1) = (s + m) + 1 by omega,
                      _root_.LieAlgebra.lowerCentralFiltration_succ_of_pos (by omega)]
                    exact LieSubmodule.lie_mem_lie trivial ihm
                have hv0 : ((_root_.LieAlgebra.ad ℝ 𝔤 u) ^ k) v = 0 :=
                  (Submodule.mem_bot ℝ).mp (hbot ▸
                    LieAlgebra.antitone_lowerCentralFiltration ℝ 𝔤
                      (by omega : s + 2 ≤ s + k) (hm k))
                rw [hv0, smul_zero]
              rw [hrest, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
              simp [LeftInvariantDerivation.adCLM_apply]
            rw [← hAd_eq, LeftInvariantDerivation.AdCLM_apply]
            change ((MulAut.conj (lieExp (I := 𝓡 d) u)).toMonoidHom) (lieExp (I := 𝓡 d) v) = _
            rw [← he]
            rfl
          have hbr0 : ⁅v + ⁅u, v⁆, -v⁆ = 0 := by
            rw [add_lie, lie_neg, lie_self, neg_zero, zero_add, lie_neg]
            have hm : ⁅⁅u, v⁆, v⁆ ∈ LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s + 2) := by
              rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos (by omega), ← lie_skew]
              refine Submodule.neg_mem _ (LieSubmodule.lie_mem_lie trivial ?_)
              rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos hs_pos]
              exact LieSubmodule.lie_mem_lie trivial hv
            have hm0 : ⁅⁅u, v⁆, v⁆ = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ hm)
            rw [hm0, neg_zero]
          have hcomm_eq : ⁅lieExp (I := 𝓡 d) u, lieExp (I := 𝓡 d) v⁆ =
              lieExp (I := 𝓡 d) ⁅u, v⁆ := by
            rw [commutatorElement_def, hconj, ← lieExp_neg,
              (LieAlgebra.bchConverges_of_isNilpotent (v + ⁅u, v⁆) (-v)).lieExp_mul_lieExp_eq_bch,
              _root_.LieAlgebra.bch_of_lie_eq_zero hbr0, add_neg_cancel_comm]
          rwa [← hcomm_eq]
        rintro _ ⟨x, hx, rfl⟩
        have hstep : ∀ y ∈ LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s + 1),
            y ∈ LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s + 1) ∧
              ∀ c : ℝ, lieExp (I := 𝓡 d) (c • y) ∈ Group.lowerCentralFiltration G (s + 1) := by
          intro y hy
          rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos hs_pos,
            ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
          refine Submodule.span_induction (p := fun y _ ↦
              y ∈ LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s + 1) ∧
              ∀ c : ℝ, lieExp (I := 𝓡 d) (c • y) ∈ Group.lowerCentralFiltration G (s + 1))
            ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨u, -, v, hv, rfl⟩
            refine ⟨?_, fun c ↦ by rw [← smul_lie]; exact hgen (c • u) v hv⟩
            rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos hs_pos]
            exact LieSubmodule.lie_mem_lie trivial hv
          · exact ⟨Is.zero_mem, fun c ↦ by simp⟩
          · rintro a b _ _ ⟨ha_mem, ha⟩ ⟨hb_mem, hb⟩
            refine ⟨Is.add_mem ha_mem hb_mem, fun c ↦ ?_⟩
            have hcab : ⁅c • a, c • b⁆ = 0 := by
              have hm : ⁅c • a, c • b⁆ ∈ LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s + 2) := by
                rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos (by omega)]
                exact LieSubmodule.lie_mem_lie trivial (Is.smul_mem c hb_mem)
              exact (Submodule.mem_bot ℝ).mp (hbot ▸ hm)
            rw [smul_add, ← _root_.LieAlgebra.bch_of_lie_eq_zero hcab,
              ← (LieAlgebra.bchConverges_of_isNilpotent (c • a) (c • b)).lieExp_mul_lieExp_eq_bch]
            exact (Group.lowerCentralFiltration G (s + 1)).mul_mem (ha c) (hb c)
          · rintro r y _ ⟨hy_mem, hy⟩
            exact ⟨Is.smul_mem r hy_mem, fun c ↦ by rw [smul_smul]; exact hy (c * r)⟩
        simpa using (hstep x hx).2 1
    rcases le_or_gt i (s + 1) with hi_le | hi_gt
    · rintro g hg
      obtain ⟨h, hh, z, hz, rfl⟩ := hinc_mod i hg
      have hz_sub : z ∈ Group.lowerCentralFiltration G (s + 1) := hZs_sub hz
      have hle : Group.lowerCentralFiltration G (s + 1) ≤ Group.lowerCentralFiltration G i := by
        rcases Nat.eq_zero_or_pos i with rfl | _hi_pos
        · simp
        · exact Group.antitone_lowerCentralFiltration hi_le
      exact (Group.lowerCentralFiltration G i).mul_mem hh (hle hz_sub)
    · rintro _ ⟨v, hv, rfl⟩
      have hv_bot : v ∈ (⊥ : Submodule ℝ 𝔤) :=
        hbot ▸ LieAlgebra.antitone_lowerCentralFiltration ℝ 𝔤 (by omega : s + 2 ≤ i) hv
      rw [(Submodule.mem_bot ℝ).mp hv_bot, lieExp_zero]
      exact (Group.lowerCentralFiltration G i).one_mem

/-- **Exponential Image of Lower Central Series** (Corwin--Greenleaf 1990, Corollary 1.2.2;
Varadarajan 1984, Theorem 3.6.2): on any connected, simply connected, nilpotent, Hausdorff,
second-countable smooth real Lie group `G` modeled on `EuclideanSpace ℝ (Fin d)`,
`γ_i(G) = exp(γ_i(𝔤))` for every `i ≥ 0`. -/
theorem nilpotent_lowerCentralFiltration_eq_image_lieExp (d : ℕ) (G : Type*) [Group G]
    [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [SimplyConnectedSpace G] [Group.IsNilpotent G] (i : ℕ) :
    (Group.lowerCentralFiltration G i : Set G) =
      lieExp (I := 𝓡 d) ''
        (LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) i : Set _) := by
  refine Set.Subset.antisymm (lowerCentralFiltration_subset_image_lieExp d G i) ?_
  let _ : LieModule.IsNilpotent (LeftInvariantDerivation (𝓡 d) G)
      (LeftInvariantDerivation (𝓡 d) G) := isLieNilpotent_of_isNilpotent (𝓡 d)
  let e := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓡 d) (G := G)
  let M : Type := BCHModel d e.toLinearEquiv
  let D := lieEquiv_bchModel d e.toLinearEquiv
  obtain ⟨Φ, hΦ_lie, _⟩ :=
    LieIntegration.existsUnique_contMDiffMonoidMorphism_of_lieHom (I := 𝓡 d) (G := G)
      (I' := 𝓡 d) (G' := M) D.toLieHom
  obtain ⟨Ψ, hΨ_lie, _⟩ :=
    LieIntegration.existsUnique_contMDiffMonoidMorphism_of_lieHom (I := 𝓡 d) (G := M)
      (I' := 𝓡 d) (G' := G) D.symm.toLieHom
  have hΨΦ : Ψ.comp Φ = ContMDiffMonoidMorphism.id := by
    obtain ⟨u, _, hu⟩ := LieIntegration.existsUnique_contMDiffMonoidMorphism_of_lieHom
      (I := 𝓡 d) (G := G) (I' := 𝓡 d) (G' := G) LieHom.id
    exact (hu (Ψ.comp Φ) (by dsimp only; rw [lieMap_comp, hΨ_lie, hΦ_lie]; ext x; simp)).trans
      (hu ContMDiffMonoidMorphism.id (by dsimp only; rw [lieMap_id]; rfl)).symm
  have hΦΨ : Φ.comp Ψ = ContMDiffMonoidMorphism.id := by
    obtain ⟨u, _, hu⟩ := LieIntegration.existsUnique_contMDiffMonoidMorphism_of_lieHom
      (I := 𝓡 d) (G := M) (I' := 𝓡 d) (G' := M) LieHom.id
    exact (hu (Φ.comp Ψ) (by dsimp only; rw [lieMap_comp, hΦ_lie, hΨ_lie]; ext x; simp)).trans
      (hu ContMDiffMonoidMorphism.id (by dsimp only; rw [lieMap_id]; rfl)).symm
  have hΦ_bij : Function.Bijective Φ :=
    ⟨fun x y hxy ↦ by
      have h : (Ψ.comp Φ) x = (Ψ.comp Φ) y := by
        rw [ContMDiffMonoidMorphism.coe_comp, Function.comp_apply, Function.comp_apply, hxy]
      rw [hΨΦ, ContMDiffMonoidMorphism.coe_id] at h
      exact h,
    fun y ↦ ⟨Ψ y, by
      have h := DFunLike.congr_fun hΦΨ y
      rwa [ContMDiffMonoidMorphism.coe_comp, Function.comp_apply,
        ContMDiffMonoidMorphism.coe_id] at h⟩⟩
  obtain ⟨s, hs⟩ :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent G)
  have hM_bot : Group.lowerCentralFiltration M (s + 1) = ⊥ := by
    rw [← subgroup_map_lowerCentralFiltration_eq_of_surjective Φ.toMonoidHom hΦ_bij.2 (s + 1),
      Group.lowerCentralFiltration_succ, hs, Subgroup.map_bot]
  rintro _ ⟨v, hv, rfl⟩
  have hDv : D v ∈ LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) M) i := by
    rw [← map_lowerCentralFiltration_eq_of_surjective D.toLieHom D.surjective i]
    exact LieIdeal.mem_map hv
  have hM_mem : Φ (lieExp (I := 𝓡 d) v) ∈ Group.lowerCentralFiltration M i := by
    rw [map_lieExp, hΦ_lie]
    exact image_lieExp_lowerCentralFiltration_subset_type0 s d M hM_bot i ⟨D v, hDv, rfl⟩
  rw [← subgroup_map_lowerCentralFiltration_eq_of_surjective Φ.toMonoidHom hΦ_bij.2 i] at hM_mem
  obtain ⟨g, hg, hΦg⟩ := hM_mem
  rwa [← hΦ_bij.1 hΦg]

/-- Characterization of `γ_i(G)` via any global inverse logarithm `log` of `lieExp`. -/
theorem mem_lowerCentralFiltration_iff_log_mem {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
    {log : G → LeftInvariantDerivation (𝓡 d) G}
    (hleft : Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G)))
    (hright : Function.RightInverse log (lieExp (I := 𝓡 d) (G := G)))
    (i : ℕ) (g : G) :
    g ∈ Group.lowerCentralFiltration G i ↔
      log g ∈ LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) i := by
  rw [← SetLike.mem_coe, nilpotent_lowerCentralFiltration_eq_image_lieExp d G i]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rwa [hleft v]
  · intro hv
    exact ⟨log g, hv, hright g⟩

/-- For every `i : ℕ`, `γ_i(G)` is closed in `G` and the map
`π_i : γ_i(G) → γ_i(𝔤) ⧸ γ_{i+1}(𝔤)` defined by `g ↦ log(g) + γ_{i+1}(𝔤)` is a continuous, open,
surjective group homomorphism with kernel `γ_{i+1}(G)`. -/
theorem lowerCentralFiltration_quotientMap (d : ℕ) (G : Type*) [Group G]
    [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [SimplyConnectedSpace G] [Group.IsNilpotent G] (i : ℕ) :
    IsClosed (Group.lowerCentralFiltration G i : Set G) ∧
      ∃ π : Group.lowerCentralFiltration G i →
          ((LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) i).toSubmodule ⧸
            ((LieAlgebra.lowerCentralFiltration ℝ
              (LeftInvariantDerivation (𝓡 d) G) (i + 1)).toSubmodule.comap
              (LieAlgebra.lowerCentralFiltration ℝ
                (LeftInvariantDerivation (𝓡 d) G) i).toSubmodule.subtype)),
        (∀ x y, π (x * y) = π x + π y) ∧
        IsOpenQuotientMap π ∧
        ∀ x, π x = 0 ↔ x.val ∈ Group.lowerCentralFiltration G (i + 1) := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : LieModule.IsNilpotent (LeftInvariantDerivation (𝓡 d) G)
      (LeftInvariantDerivation (𝓡 d) G) := isLieNilpotent_of_isNilpotent (𝓡 d)
  obtain ⟨log, hlog_sm, hleft, hright⟩ := nilpotent_exists_smooth_lieLog d G
  obtain ⟨s, hs⟩ := (LieModule.isNilpotent_iff ℝ (LeftInvariantDerivation (𝓡 d) G)
    (LeftInvariantDerivation (𝓡 d) G)).mp inferInstance
  have hbot : (_root_.LieAlgebra.lowerCentralFiltration ℝ
      (LeftInvariantDerivation (𝓡 d) G) (s + 1)).toSubmodule = ⊥ := by
    rw [_root_.LieAlgebra.lowerCentralFiltration_succ, hs]; rfl
  let L_i :=
    (LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) i).toSubmodule
  let L_succ :=
    (LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) (i + 1)).toSubmodule
  have hclosed_L : IsClosed (L_i : Set (LeftInvariantDerivation (𝓡 d) G)) :=
    L_i.isClosed_of_finiteDimensional
  have hpre : (Group.lowerCentralFiltration G i : Set G) = log ⁻¹' (L_i : Set _) := by
    ext g
    exact mem_lowerCentralFiltration_iff_log_mem hleft hright i g
  refine ⟨hpre ▸ hclosed_L.preimage hlog_sm.continuous, ?_⟩
  let q_L : L_i → (L_i ⧸ L_succ.comap L_i.subtype) := Submodule.Quotient.mk
  let h_homeo : Group.lowerCentralFiltration G i ≃ₜ L_i :=
    { toFun := fun x ↦
        ⟨log x.val, (mem_lowerCentralFiltration_iff_log_mem hleft hright i x.val).mp x.property⟩
      invFun := fun u ↦
        ⟨lieExp (I := 𝓡 d) u.val,
          (mem_lowerCentralFiltration_iff_log_mem hleft hright i (lieExp (I := 𝓡 d) u.val)).mpr
            (by rw [hleft u.val]; exact u.property)⟩
      left_inv := fun x ↦ Subtype.ext (hright x.val)
      right_inv := fun u ↦ Subtype.ext (hleft u.val)
      continuous_toFun :=
        Continuous.subtype_mk (hlog_sm.continuous.comp continuous_subtypeVal) _
      continuous_invFun :=
        Continuous.subtype_mk
          ((contMDiff_lieExp (I := 𝓡 d) (G := G)).continuous.comp continuous_subtypeVal) _ }
  let π := q_L ∘ h_homeo
  refine ⟨π, fun x y ↦ ?_, ?_, fun x ↦ ?_⟩
  · dsimp only [π, Function.comp_apply, q_L, h_homeo]
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
    change (log (x.val * y.val) - (log x.val + log y.val)) ∈ L_succ
    have hlog_mul : log (x.val * y.val) = _root_.LieAlgebra.bch (log x.val) (log y.val) :=
      hleft.injective (by
        conv_lhs => rw [hright]
        conv_rhs =>
          rw [← (LieAlgebra.bchConverges_of_isNilpotent (log x.val)
            (log y.val)).lieExp_mul_lieExp_eq_bch, hright, hright])
    rw [hlog_mul]
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp [L_succ]
    · have hsum : _root_.LieAlgebra.bch (log x.val) (log y.val) - (log x.val + log y.val) =
          ∑ n ∈ Finset.Ico 2 (s + 1), _root_.LieAlgebra.bchTerm n (log x.val) (log y.val) := by
        rw [LieAlgebra.bch_eq_sum_of_lowerCentral_eq_bot hbot]
        rcases le_or_gt (s + 1) 2 with hs2 | hs2
        · have h02 : ∑ n ∈ Finset.range (s + 1),
              _root_.LieAlgebra.bchTerm n (log x.val) (log y.val) =
              ∑ n ∈ Finset.range 2, _root_.LieAlgebra.bchTerm n (log x.val) (log y.val) := by
            refine Finset.sum_subset (Finset.range_mono hs2) fun n _ hns ↦ ?_
            rw [Finset.mem_range, not_lt] at hns
            exact LieAlgebra.bchTerm_eq_zero_of_lowerCentral_eq_bot hbot _ _ hns
          rw [h02, Finset.sum_range_succ, Finset.sum_range_one, _root_.LieAlgebra.bchTerm_zero,
            _root_.LieAlgebra.bchTerm_one, zero_add, sub_self,
            Finset.Ico_eq_empty_of_le hs2, Finset.sum_empty]
        · have hsplit : Finset.range (s + 1) = Finset.range 2 ∪ Finset.Ico 2 (s + 1) := by
            ext n; simp; omega
          rw [hsplit, Finset.sum_union (by simp [Finset.disjoint_iff_ne]; omega),
            Finset.sum_range_succ, Finset.sum_range_one, _root_.LieAlgebra.bchTerm_zero,
            _root_.LieAlgebra.bchTerm_one, zero_add, add_sub_cancel_left]
      rw [hsum]
      refine sum_mem fun n hn ↦ ?_
      have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
      dsimp only [L_succ]
      rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos hi_pos]
      exact bchTerm_mem_comm_lieIdeal _
        ((mem_lowerCentralFiltration_iff_log_mem hleft hright i x.val).mp x.property)
        ((mem_lowerCentralFiltration_iff_log_mem hleft hright i y.val).mp y.property) n hn2
  · exact QuotientAddGroup.isOpenQuotientMap_mk.comp h_homeo.isOpenQuotientMap
  · simp only [π, Function.comp_apply, q_L, Submodule.Quotient.mk_eq_zero]
    exact (mem_lowerCentralFiltration_iff_log_mem hleft hright (i + 1) x.val).symm

end GlobalLogAndLowerCentral

end LieGroup

end PaperLib

