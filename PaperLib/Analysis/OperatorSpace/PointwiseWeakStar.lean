module

public import PaperLib.Analysis.OperatorSpace.CompletelyBounded
public import PaperLib.Topology.Algebra.RightTopologicalSemigroup
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Normed.Module.WeakDual
public import TauCeti.Analysis.InnerProductSpace.UltraweakTopology
public import TauCeti.Analysis.VonNeumannAlgebra.Basic

import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Pointwise-Weak* and Pointwise-Ultraweak Topologies on Operator Maps

1. `ContinuousLinearMapPointwiseWeakStar 𝕜 Y` copies `StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 Y` with
   pointwise weak* convergence; `dualContractions 𝕜 Y` is a compact convex right topological
   semigroup (Sinclair's Lemma 6).
2. `ContinuousLinearMapPointwiseUltraweak E H` copies `E →L[ℂ] (H →L[ℂ] H)` with pointwise
   ultraweak convergence; norm-closed balls and complete contractions (`completeContractionsSet`,
   `completeContractionsSubsemigroup`, `subspaceCompleteContractions`) are compact, and ultraweakly
   closed subspaces (`VonNeumannAlgebra H`), fixing sets, and completely positive maps are closed.

## Main declarations

`ContinuousLinearMapPointwiseWeakStar`, `dualContractions`, `isCompact_dualContractions`,
`dualContractions_witness`, `isCompact_ultraweak_closedBall`,
`ContinuousLinearMapPointwiseUltraweak`, `isCompact_closedBall_pointwiseUltraweak`,
`completeContractionsSet`, `isClosed_completeContractionsSet`, `isCompact_completeContractionsSet`,
`completeContractionsSubsemigroup`, `isClosed_range_le_of_isClosed_ultraweak`,
`subspaceCompleteContractions`, `isCompact_subspaceCompleteContractions`,
`isClosed_ultraweak_vonNeumannAlgebra`, `isClosed_fixingSet`, `isClosed_completelyPositive`.

## References

* Thomas Sinclair, *A short proof of the existence of the injective envelope of an operator
  space*, arXiv:2507.10931 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped ENNReal InnerProductSpace Matrix lp

/-! ### Part 1: Pointwise-Weak* Topology on Operators of a Dual Banach Space -/

/-- Type copy of `StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 Y` with pointwise-weak* topology. -/
@[ext] structure ContinuousLinearMapPointwiseWeakStar (𝕜 Y : Type*) [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] where
  /-- Regard `StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 Y` in the pointwise-weak* copy. -/
  ofCLM ::
  /-- Underlying bounded operator on `StrongDual 𝕜 Y`. -/
  toCLM : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 Y

namespace ContinuousLinearMapPointwiseWeakStar
section Algebra
variable {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
/-- Equivalence with `StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 Y`. -/
@[simps] def equiv : ContinuousLinearMapPointwiseWeakStar 𝕜 Y ≃
    (StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 Y) := ⟨toCLM, ofCLM, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem toCLM_injective : Function.Injective (toCLM : ContinuousLinearMapPointwiseWeakStar 𝕜 Y →
    StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 Y) := equiv.injective

/-- Additive commutative group copied from `StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 Y`. -/
instance instAddCommGroup : AddCommGroup (ContinuousLinearMapPointwiseWeakStar 𝕜 Y) :=
  equiv.addCommGroup

/-- Additive equivalence with `StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 Y`. -/
@[implicit_reducible, simps!] def addEquiv : ContinuousLinearMapPointwiseWeakStar 𝕜 Y ≃+
    (StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 Y) where __ := equiv; map_add' _ _ := rfl

/-- Scalar multiplication copied from `StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 Y`. -/
instance instSMul {S : Type*} [DistribSMul S (StrongDual 𝕜 Y)]
    [SMulCommClass 𝕜 S (StrongDual 𝕜 Y)] [ContinuousConstSMul S (StrongDual 𝕜 Y)] :
    SMul S (ContinuousLinearMapPointwiseWeakStar 𝕜 Y) := equiv.smul S

/-- Module structure copied from `StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 Y`. -/
instance instModule {S : Type*} [Semiring S] [Module S (StrongDual 𝕜 Y)]
    [SMulCommClass 𝕜 S (StrongDual 𝕜 Y)] [ContinuousConstSMul S (StrongDual 𝕜 Y)] :
    Module S (ContinuousLinearMapPointwiseWeakStar 𝕜 Y) := addEquiv.module S

/-- Scalar tower compatibility copied from `StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 Y`. -/
instance instIsScalarTower {S T : Type*} [DistribSMul S (StrongDual 𝕜 Y)]
    [SMulCommClass 𝕜 S (StrongDual 𝕜 Y)] [ContinuousConstSMul S (StrongDual 𝕜 Y)]
    [DistribSMul T (StrongDual 𝕜 Y)] [SMulCommClass 𝕜 T (StrongDual 𝕜 Y)]
    [ContinuousConstSMul T (StrongDual 𝕜 Y)] [SMul S T] [IsScalarTower S T (StrongDual 𝕜 Y)] :
    IsScalarTower S T (ContinuousLinearMapPointwiseWeakStar 𝕜 Y) := equiv.isScalarTower S T

/-- Ring structure with operator composition as multiplication and identity as `1`. -/
instance instRing : Ring (ContinuousLinearMapPointwiseWeakStar 𝕜 Y) := equiv.ring

@[simp] theorem toCLM_zero : (0 : ContinuousLinearMapPointwiseWeakStar 𝕜 Y).toCLM = 0 := rfl

@[simp] theorem toCLM_add (A B : ContinuousLinearMapPointwiseWeakStar 𝕜 Y) :
    (A + B).toCLM = A.toCLM + B.toCLM := rfl

@[simp] theorem toCLM_neg (A : ContinuousLinearMapPointwiseWeakStar 𝕜 Y) :
    (-A).toCLM = -A.toCLM := rfl

@[simp] theorem toCLM_sub (A B : ContinuousLinearMapPointwiseWeakStar 𝕜 Y) :
    (A - B).toCLM = A.toCLM - B.toCLM := rfl

@[simp] theorem toCLM_smul {S : Type*} [DistribSMul S (StrongDual 𝕜 Y)]
    [SMulCommClass 𝕜 S (StrongDual 𝕜 Y)] [ContinuousConstSMul S (StrongDual 𝕜 Y)] (c : S)
    (A : ContinuousLinearMapPointwiseWeakStar 𝕜 Y) : (c • A).toCLM = c • A.toCLM := rfl

@[simp] theorem toCLM_one : (1 : ContinuousLinearMapPointwiseWeakStar 𝕜 Y).toCLM = 1 := rfl

@[simp] theorem toCLM_mul (A B : ContinuousLinearMapPointwiseWeakStar 𝕜 Y) :
    (A * B).toCLM = A.toCLM * B.toCLM := rfl

/-- Linear equivalence with `StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 Y`. -/
@[simps!] def linearEquiv (S : Type*) [Semiring S] [Module S (StrongDual 𝕜 Y)]
    [SMulCommClass 𝕜 S (StrongDual 𝕜 Y)] [ContinuousConstSMul S (StrongDual 𝕜 Y)] :
    ContinuousLinearMapPointwiseWeakStar 𝕜 Y ≃ₗ[S] (StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 Y) :=
  (addEquiv (𝕜 := 𝕜) (Y := Y)).linearEquiv S
end Algebra
section Topology
variable {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable (𝕜 Y) in
/-- Linear map inducing the pointwise-weak* topology: `T ↦ (fun (x, y) ↦ T.toCLM x y)`. -/
def inducingFn : ContinuousLinearMapPointwiseWeakStar 𝕜 Y →ₗ[𝕜] (StrongDual 𝕜 Y × Y → 𝕜) where
  toFun T p := T.toCLM p.1 p.2
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem inducingFn_apply (T : ContinuousLinearMapPointwiseWeakStar 𝕜 Y)
    (x : StrongDual 𝕜 Y) (y : Y) : inducingFn 𝕜 Y T (x, y) = T.toCLM x y := rfl

/-- Pointwise-weak* topology on `ContinuousLinearMapPointwiseWeakStar 𝕜 Y`. -/
instance instTopologicalSpace : TopologicalSpace (ContinuousLinearMapPointwiseWeakStar 𝕜 Y) :=
  .induced (inducingFn 𝕜 Y) Pi.topologicalSpace

theorem isInducing_inducingFn : IsInducing (inducingFn 𝕜 Y) := ⟨rfl⟩

theorem isEmbedding_inducingFn : IsEmbedding (inducingFn 𝕜 Y) :=
  Function.Injective.isEmbedding_induced fun _ _ h ↦ by ext x y; exact congr_fun h (x, y)

/-- Pointwise evaluation `T ↦ T.toCLM x y` is continuous in the pointwise-weak* topology. -/
@[fun_prop] theorem continuous_apply_eval (x : StrongDual 𝕜 Y) (y : Y) :
    Continuous fun T : ContinuousLinearMapPointwiseWeakStar 𝕜 Y ↦ T.toCLM x y :=
  (continuous_apply (x, y)).comp (continuous_induced_dom (f := inducingFn 𝕜 Y))

/-- Continuity into `ContinuousLinearMapPointwiseWeakStar 𝕜 Y` via scalar evaluations. -/
theorem continuous_of_continuous_apply_eval {α : Type*} [TopologicalSpace α]
    {g : α → ContinuousLinearMapPointwiseWeakStar 𝕜 Y}
    (h : ∀ (x : StrongDual 𝕜 Y) (y : Y), Continuous fun a ↦ (g a).toCLM x y) :
    Continuous g := continuous_induced_rng.2 (continuous_pi fun p ↦ h p.1 p.2)

/-- Net convergence in the pointwise-weak* topology via scalar evaluations. -/
theorem tendsto_iff_forall_apply_tendsto {α : Type*} {l : Filter α}
    {f : α → ContinuousLinearMapPointwiseWeakStar 𝕜 Y}
    {T : ContinuousLinearMapPointwiseWeakStar 𝕜 Y} :
    Tendsto f l (𝓝 T) ↔ ∀ (x : StrongDual 𝕜 Y) (y : Y),
      Tendsto (fun a ↦ (f a).toCLM x y) l (𝓝 (T.toCLM x y)) := by
  simp only [isInducing_inducingFn.tendsto_nhds_iff, tendsto_pi_nhds, Prod.forall,
    Function.comp_apply, inducingFn_apply]

variable (𝕜 Y) in
/-- Map sending `T` to `x ↦ StrongDual.toWeakDual (T.toCLM x)`. -/
def toWeakDualPi (T : ContinuousLinearMapPointwiseWeakStar 𝕜 Y) :
    StrongDual 𝕜 Y → WeakDual 𝕜 Y := fun x ↦ StrongDual.toWeakDual (T.toCLM x)

@[simp] theorem toWeakDualPi_apply (T : ContinuousLinearMapPointwiseWeakStar 𝕜 Y)
    (x : StrongDual 𝕜 Y) : toWeakDualPi 𝕜 Y T x = StrongDual.toWeakDual (T.toCLM x) := rfl

/-- `toWeakDualPi 𝕜 Y` is inducing into `StrongDual 𝕜 Y → WeakDual 𝕜 Y`. -/
theorem isInducing_toWeakDualPi : IsInducing (toWeakDualPi 𝕜 Y) := by
  refine isInducing_iff_nhds.2 fun T ↦ ?_
  have hweak : IsInducing (fun w : WeakDual 𝕜 Y ↦ (w : Y → 𝕜)) := ⟨rfl⟩
  rw [isInducing_inducingFn.nhds_eq_comap]; refine le_antisymm ?_ ?_
  · rw [← tendsto_iff_comap, tendsto_pi_nhds]; intro x
    rw [hweak.tendsto_nhds_iff, tendsto_pi_nhds]; intro y
    exact ((continuous_apply (x, y)).tendsto (inducingFn 𝕜 Y T)).comp tendsto_comap
  · rw [← tendsto_iff_comap, tendsto_pi_nhds]; rintro ⟨x, y⟩
    have hc : Continuous fun F : StrongDual 𝕜 Y → WeakDual 𝕜 Y ↦ F x y :=
      WeakDual.continuous_eval (continuous_apply x) y
    exact (hc.tendsto (toWeakDualPi 𝕜 Y T)).comp tendsto_comap

/-- `toWeakDualPi 𝕜 Y` is an embedding into `StrongDual 𝕜 Y → WeakDual 𝕜 Y`. -/
theorem isEmbedding_toWeakDualPi : IsEmbedding (toWeakDualPi 𝕜 Y) :=
  ⟨isInducing_toWeakDualPi, fun _ _ h ↦ by
    ext x y; exact congrArg (fun F : StrongDual 𝕜 Y → WeakDual 𝕜 Y ↦ F x y) h⟩

/-- Net convergence in the pointwise-weak* topology via pointwise `WeakDual` convergence. -/
theorem tendsto_iff_forall_weakDual_tendsto {α : Type*} {l : Filter α}
    {f : α → ContinuousLinearMapPointwiseWeakStar 𝕜 Y}
    {T : ContinuousLinearMapPointwiseWeakStar 𝕜 Y} :
    Tendsto f l (𝓝 T) ↔ ∀ x : StrongDual 𝕜 Y,
      Tendsto (fun a ↦ StrongDual.toWeakDual ((f a).toCLM x)) l
        (𝓝 (StrongDual.toWeakDual (T.toCLM x))) := by
  simp only [isInducing_toWeakDualPi.tendsto_nhds_iff, tendsto_pi_nhds, Function.comp_apply,
    toWeakDualPi_apply]

/-- Evaluation `T ↦ StrongDual.toWeakDual (T.toCLM x)` is continuous into `WeakDual 𝕜 Y`. -/
@[fun_prop] theorem continuous_weakDual_apply (x : StrongDual 𝕜 Y) :
    Continuous fun T : ContinuousLinearMapPointwiseWeakStar 𝕜 Y ↦
      StrongDual.toWeakDual (T.toCLM x) :=
  (continuous_apply x).comp isInducing_toWeakDualPi.continuous

/-- The pointwise-weak* topology is `T3` (and in particular Hausdorff). -/
instance instT3Space : T3Space (ContinuousLinearMapPointwiseWeakStar 𝕜 Y) :=
  isEmbedding_inducingFn.t3Space

/-- Addition and negation are continuous in the pointwise-weak* topology. -/
instance instIsTopologicalAddGroup :
    IsTopologicalAddGroup (ContinuousLinearMapPointwiseWeakStar 𝕜 Y) where
  toContinuousAdd := .induced (inducingFn 𝕜 Y); toContinuousNeg := .induced (inducingFn 𝕜 Y)

/-- Scalar multiplication by `𝕜` is continuous in the pointwise-weak* topology. -/
instance instContinuousSMul : ContinuousSMul 𝕜 (ContinuousLinearMapPointwiseWeakStar 𝕜 Y) :=
  .induced (inducingFn 𝕜 Y)

/-- Scalar multiplication by `ℝ` is continuous in the pointwise-weak* topology. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (ContinuousLinearMapPointwiseWeakStar 𝕜 Y) :=
  .induced ((inducingFn 𝕜 Y).restrictScalars ℝ)

/-- Pointwise-weak* seminorm `T ↦ ‖T.toCLM x y‖`. -/
def seminorm (x : StrongDual 𝕜 Y) (y : Y) :
    Seminorm 𝕜 (ContinuousLinearMapPointwiseWeakStar 𝕜 Y) where
  toFun T := ‖T.toCLM x y‖
  map_zero' := by simp
  add_le' A B := by simpa using norm_add_le (A.toCLM x y) (B.toCLM x y)
  neg' _ := by simp
  smul' _ _ := by simp

@[simp] theorem seminorm_apply (x : StrongDual 𝕜 Y) (y : Y)
    (T : ContinuousLinearMapPointwiseWeakStar 𝕜 Y) : seminorm x y T = ‖T.toCLM x y‖ := rfl

variable (𝕜 Y) in
/-- Family of seminorms inducing the pointwise-weak* topology. -/
def seminormFamily :
    SeminormFamily 𝕜 (ContinuousLinearMapPointwiseWeakStar 𝕜 Y) (StrongDual 𝕜 Y × Y) :=
  fun p ↦ seminorm p.1 p.2

@[simp] theorem seminormFamily_apply (p : StrongDual 𝕜 Y × Y) :
    seminormFamily 𝕜 Y p = seminorm p.1 p.2 := rfl

/-- The pointwise-weak* topology is generated by `seminormFamily 𝕜 Y`. -/
theorem withSeminorms : WithSeminorms (seminormFamily 𝕜 Y) :=
  (isInducing_inducingFn.withSeminorms
    (withSeminorms_pi fun _ ↦ norm_withSeminorms 𝕜 𝕜)).congr_equiv (.symm <| .sigmaUnique _ _)

/-- The pointwise-weak* topology is locally convex over `ℝ`. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (ContinuousLinearMapPointwiseWeakStar 𝕜 Y) :=
  withSeminorms.toLocallyConvexSpace

/-- Composition makes `ContinuousLinearMapPointwiseWeakStar 𝕜 Y` a right topological semigroup. -/
instance instIsRightTopologicalSemigroup :
    IsRightTopologicalSemigroup (ContinuousLinearMapPointwiseWeakStar 𝕜 Y) where
  continuous_mul_right S := continuous_of_continuous_apply_eval fun x y ↦
    (continuous_apply_eval (S.toCLM x) y).congr fun _ ↦ rfl
end Topology
end ContinuousLinearMapPointwiseWeakStar
section DualContractions
variable (𝕜 Y : Type*) [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
/-- Subsemigroup of contractions on `StrongDual 𝕜 Y` in the pointwise-weak* topology. -/
def dualContractions : Subsemigroup (ContinuousLinearMapPointwiseWeakStar 𝕜 Y) where
  carrier := {T | ‖T.toCLM‖ ≤ 1}
  mul_mem' {S T} hS hT := (S.toCLM.opNorm_comp_le T.toCLM).trans <| by
    simpa only [one_mul] using mul_le_mul hS hT (norm_nonneg _) zero_le_one
variable {𝕜 Y}
theorem dualContractions_def : (dualContractions 𝕜 Y :
    Set (ContinuousLinearMapPointwiseWeakStar 𝕜 Y)) = {T | ‖T.toCLM‖ ≤ 1} := rfl

@[simp, grind =] theorem mem_dualContractions_iff {T : ContinuousLinearMapPointwiseWeakStar 𝕜 Y} :
    T ∈ dualContractions 𝕜 Y ↔ ‖T.toCLM‖ ≤ 1 := Iff.rfl

/-- The identity operator belongs to `dualContractions 𝕜 Y`. -/
theorem one_mem_dualContractions :
    (1 : ContinuousLinearMapPointwiseWeakStar 𝕜 Y) ∈ dualContractions 𝕜 Y := by
  rw [mem_dualContractions_iff, ContinuousLinearMapPointwiseWeakStar.toCLM_one]
  exact ContinuousLinearMap.norm_id_le

/-- The zero operator belongs to `dualContractions 𝕜 Y`. -/
theorem zero_mem_dualContractions :
    (0 : ContinuousLinearMapPointwiseWeakStar 𝕜 Y) ∈ dualContractions 𝕜 Y := by
  simp [mem_dualContractions_iff]

/-- `dualContractions 𝕜 Y` is nonempty. -/
theorem nonempty_dualContractions :
    (dualContractions 𝕜 Y : Set (ContinuousLinearMapPointwiseWeakStar 𝕜 Y)).Nonempty :=
  ⟨1, one_mem_dualContractions⟩

/-- `dualContractions 𝕜 Y` is convex over `ℝ`. -/
theorem convex_dualContractions :
    Convex ℝ (dualContractions 𝕜 Y : Set (ContinuousLinearMapPointwiseWeakStar 𝕜 Y)) := by
  intro S hS T hT a b ha hb hab; rw [SetLike.mem_coe, mem_dualContractions_iff] at hS hT ⊢
  rw [ContinuousLinearMapPointwiseWeakStar.toCLM_add,
    ContinuousLinearMapPointwiseWeakStar.toCLM_smul,
    ContinuousLinearMapPointwiseWeakStar.toCLM_smul]
  calc ‖a • S.toCLM + b • T.toCLM‖ ≤ ‖a • S.toCLM‖ + ‖b • T.toCLM‖ := norm_add_le _ _
    _ = a * ‖S.toCLM‖ + b * ‖T.toCLM‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith

/-- **Sinclair Lemma 6**: `dualContractions 𝕜 Y` is compact in the pointwise-weak* topology. -/
theorem isCompact_dualContractions :
    IsCompact (dualContractions 𝕜 Y : Set (ContinuousLinearMapPointwiseWeakStar 𝕜 Y)) := by
  let φ := ContinuousLinearMapPointwiseWeakStar.toWeakDualPi 𝕜 Y
  let B : Set (StrongDual 𝕜 Y → WeakDual 𝕜 Y) :=
    Set.pi Set.univ fun x ↦ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 ‖x‖
  have hB : IsCompact B := isCompact_univ_pi fun x ↦ WeakDual.isCompact_closedBall 0 ‖x‖
  let L : Set (StrongDual 𝕜 Y → WeakDual 𝕜 Y) :=
    (⋂ (x₁ : StrongDual 𝕜 Y) (x₂ : StrongDual 𝕜 Y) (y : Y),
      {F | F (x₁ + x₂) y = F x₁ y + F x₂ y}) ∩
    (⋂ (c : 𝕜) (x : StrongDual 𝕜 Y) (y : Y), {F | F (c • x) y = c * F x y})
  have heval : ∀ (x : StrongDual 𝕜 Y) (y : Y),
      Continuous fun F : StrongDual 𝕜 Y → WeakDual 𝕜 Y ↦ F x y := fun x y ↦
    WeakDual.continuous_eval (continuous_apply x) y
  have hL : IsClosed L := IsClosed.inter
    (isClosed_iInter fun x₁ ↦ isClosed_iInter fun x₂ ↦ isClosed_iInter fun y ↦
      isClosed_eq (heval (x₁ + x₂) y) ((heval x₁ y).add (heval x₂ y)))
    (isClosed_iInter fun c ↦ isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq (heval (c • x) y) (continuous_const.mul (heval x y)))
  have himg : φ '' (dualContractions 𝕜 Y : Set (ContinuousLinearMapPointwiseWeakStar 𝕜 Y)) =
      B ∩ L := by
    ext F; constructor
    · rintro ⟨T, hT, rfl⟩; rw [SetLike.mem_coe, mem_dualContractions_iff] at hT
      refine ⟨fun x _ ↦ ?_, ?_, ?_⟩
      · simpa [φ, Metric.mem_closedBall, dist_zero_right] using
          (T.toCLM.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hT)
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]; intro x₁ x₂ y; simp [φ]; rfl
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]; intro c x y; simp [φ]
    · rintro ⟨hFB, hFadd, hFsmul⟩; simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hFadd hFsmul
      let f : StrongDual 𝕜 Y →ₗ[𝕜] StrongDual 𝕜 Y :=
        { toFun := fun x ↦ WeakDual.toStrongDual (F x)
          map_add' := fun x₁ x₂ ↦ by ext y; exact hFadd x₁ x₂ y
          map_smul' := fun c x ↦ by ext y; exact hFsmul c x y }
      have hbd : ∀ x : StrongDual 𝕜 Y, ‖f x‖ ≤ 1 * ‖x‖ := fun x ↦ by
        change ‖WeakDual.toStrongDual (F x)‖ ≤ 1 * ‖x‖
        simpa [Metric.mem_closedBall, dist_zero_right] using hFB x (Set.mem_univ x)
      refine ⟨.ofCLM (f.mkContinuous 1 hbd), ?_, funext fun _ ↦ DFunLike.coe_injective rfl⟩
      rw [SetLike.mem_coe, mem_dualContractions_iff]
      exact LinearMap.mkContinuous_norm_le f zero_le_one hbd
  rw [ContinuousLinearMapPointwiseWeakStar.isEmbedding_toWeakDualPi.isCompact_iff, himg]
  exact hB.inter_right hL

/-- `dualContractions 𝕜 Y` is a compact topological space. -/
instance instCompactSpaceDualContractions : CompactSpace (dualContractions 𝕜 Y) :=
  isCompact_iff_compactSpace.1 isCompact_dualContractions
end DualContractions
/-- Positive and negative `[Nontrivial]` witnesses for `dualContractions 𝕜 𝕜`. -/
theorem dualContractions_witness (𝕜 : Type*) [RCLike 𝕜] :
    (1 : ContinuousLinearMapPointwiseWeakStar 𝕜 𝕜) ∈ dualContractions 𝕜 𝕜 ∧
      ((2 : 𝕜) • (1 : ContinuousLinearMapPointwiseWeakStar 𝕜 𝕜)) ∉ dualContractions 𝕜 𝕜 := by
  refine ⟨one_mem_dualContractions, fun h ↦ ?_⟩
  rw [mem_dualContractions_iff, ContinuousLinearMapPointwiseWeakStar.toCLM_smul,
    ContinuousLinearMapPointwiseWeakStar.toCLM_one, norm_smul, RCLike.norm_ofNat] at h
  have h1 : ‖(1 : StrongDual 𝕜 𝕜 →L[𝕜] StrongDual 𝕜 𝕜)‖ = 1 :=
    ContinuousLinearMap.norm_id (𝕜 := 𝕜) (E := StrongDual 𝕜 𝕜)
  rw [h1, mul_one] at h; linarith

/-! ### Part 2: Pointwise-Ultraweak Topology & Complete Contractions -/

/-- Closed norm balls are compact in `TauCeti.ContinuousLinearMapUltraweak ℂ H H`. -/
theorem isCompact_ultraweak_closedBall (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (r : ℝ) :
    IsCompact (TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
      Metric.closedBall (0 : H →L[ℂ] H) r) := by
  let U := TauCeti.ContinuousLinearMapUltraweak.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r
  let g : U → (H →WOT[ℂ] H) := U.domRestrict fun A ↦ ContinuousLinearMapWOT.ofCLM A.toCLM
  have hind : IsInducing g := TauCeti.ContinuousLinearMapUltraweak.isInducing_restrict_toWOT
    (C := r) (by rintro _ ⟨S, hS, rfl⟩; rwa [Metric.mem_closedBall, dist_zero_right] at hS)
  have hrange :
      Set.range g = ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r := by
    ext W; constructor
    · rintro ⟨⟨⟨S⟩, ⟨S', hS', hEq⟩⟩, rfl⟩
      have hSS : S' = S := congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM hEq
      exact ⟨S, hSS ▸ hS', rfl⟩
    · rintro ⟨S, hS, rfl⟩; exact ⟨⟨.ofCLM S, ⟨S, hS, rfl⟩⟩, rfl⟩
  have huniv : IsCompact (Set.univ : Set U) := by
    rw [hind.isCompact_iff, Set.image_univ, hrange]
    exact ContinuousLinearMapWOT.isCompact_image_ofCLM_closedBall 0 r
  simpa using huniv.image continuous_subtypeVal

/-- Type copy of `E →L[ℂ] (H →L[ℂ] H)` endowed with the pointwise-ultraweak topology. -/
@[ext] structure ContinuousLinearMapPointwiseUltraweak (E H : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- Regard `E →L[ℂ] (H →L[ℂ] H)` as an element of the pointwise-ultraweak copy. -/
  ofCLM ::
  /-- Underlying continuous linear map `E →L[ℂ] (H →L[ℂ] H)`. -/
  toCLM : E →L[ℂ] (H →L[ℂ] H)

namespace ContinuousLinearMapPointwiseUltraweak
section Algebra
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- Equivalence with `E →L[ℂ] (H →L[ℂ] H)`. -/
@[simps] def equiv : ContinuousLinearMapPointwiseUltraweak E H ≃ (E →L[ℂ] (H →L[ℂ] H)) :=
  ⟨toCLM, ofCLM, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem toCLM_injective : Function.Injective
    (toCLM : ContinuousLinearMapPointwiseUltraweak E H → E →L[ℂ] (H →L[ℂ] H)) := equiv.injective

/-- Additive commutative group structure copied from `E →L[ℂ] (H →L[ℂ] H)`. -/
instance instAddCommGroup : AddCommGroup (ContinuousLinearMapPointwiseUltraweak E H) :=
  equiv.addCommGroup

/-- Additive equivalence with `E →L[ℂ] (H →L[ℂ] H)`. -/
@[implicit_reducible, simps!] def addEquiv :
    ContinuousLinearMapPointwiseUltraweak E H ≃+ (E →L[ℂ] (H →L[ℂ] H)) where
  __ := equiv; map_add' _ _ := rfl

/-- Scalar multiplication copied from `E →L[ℂ] (H →L[ℂ] H)`. -/
instance instSMul {S : Type*} [DistribSMul S (H →L[ℂ] H)]
    [SMulCommClass ℂ S (H →L[ℂ] H)] [ContinuousConstSMul S (H →L[ℂ] H)] :
    SMul S (ContinuousLinearMapPointwiseUltraweak E H) := equiv.smul S

/-- Module structure copied from `E →L[ℂ] (H →L[ℂ] H)`. -/
instance instModule {S : Type*} [Semiring S] [Module S (H →L[ℂ] H)]
    [SMulCommClass ℂ S (H →L[ℂ] H)] [ContinuousConstSMul S (H →L[ℂ] H)] :
    Module S (ContinuousLinearMapPointwiseUltraweak E H) := addEquiv.module S

/-- Scalar tower compatibility copied from `E →L[ℂ] (H →L[ℂ] H)`. -/
instance instIsScalarTower {S T : Type*} [DistribSMul S (H →L[ℂ] H)]
    [SMulCommClass ℂ S (H →L[ℂ] H)] [ContinuousConstSMul S (H →L[ℂ] H)]
    [DistribSMul T (H →L[ℂ] H)] [SMulCommClass ℂ T (H →L[ℂ] H)]
    [ContinuousConstSMul T (H →L[ℂ] H)] [SMul S T] [IsScalarTower S T (H →L[ℂ] H)] :
    IsScalarTower S T (ContinuousLinearMapPointwiseUltraweak E H) := equiv.isScalarTower S T

/-- Ring structure on endomorphisms `E = H →L[ℂ] H` with composition as multiplication. -/
instance instRing : Ring (ContinuousLinearMapPointwiseUltraweak (H →L[ℂ] H) H) := equiv.ring

@[simp] theorem toCLM_zero : (0 : ContinuousLinearMapPointwiseUltraweak E H).toCLM = 0 := rfl

@[simp] theorem toCLM_add (Φ Ψ : ContinuousLinearMapPointwiseUltraweak E H) :
    (Φ + Ψ).toCLM = Φ.toCLM + Ψ.toCLM := rfl

@[simp] theorem toCLM_neg (Φ : ContinuousLinearMapPointwiseUltraweak E H) :
    (-Φ).toCLM = -Φ.toCLM := rfl

@[simp] theorem toCLM_sub (Φ Ψ : ContinuousLinearMapPointwiseUltraweak E H) :
    (Φ - Ψ).toCLM = Φ.toCLM - Ψ.toCLM := rfl

@[simp] theorem toCLM_smul {S : Type*} [DistribSMul S (H →L[ℂ] H)]
    [SMulCommClass ℂ S (H →L[ℂ] H)] [ContinuousConstSMul S (H →L[ℂ] H)] (c : S)
    (Φ : ContinuousLinearMapPointwiseUltraweak E H) : (c • Φ).toCLM = c • Φ.toCLM := rfl

@[simp] theorem toCLM_one :
    (1 : ContinuousLinearMapPointwiseUltraweak (H →L[ℂ] H) H).toCLM = 1 := rfl

@[simp] theorem toCLM_mul (Φ Ψ : ContinuousLinearMapPointwiseUltraweak (H →L[ℂ] H) H) :
    (Φ * Ψ).toCLM = Φ.toCLM * Ψ.toCLM := rfl

/-- Linear equivalence with `E →L[ℂ] (H →L[ℂ] H)`. -/
@[simps!] def linearEquiv (S : Type*) [Semiring S] [Module S (H →L[ℂ] H)]
    [SMulCommClass ℂ S (H →L[ℂ] H)] [ContinuousConstSMul S (H →L[ℂ] H)] :
    ContinuousLinearMapPointwiseUltraweak E H ≃ₗ[S] (E →L[ℂ] (H →L[ℂ] H)) :=
  (addEquiv (E := E) (H := H)).linearEquiv S
end Algebra
section Topology
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (E H) in
/-- `ℂ`-linear map inducing the pointwise-ultraweak topology. -/
def inducingFn : ContinuousLinearMapPointwiseUltraweak E H →ₗ[ℂ]
    (E → TauCeti.ContinuousLinearMapUltraweak ℂ H H) where
  toFun Φ x := TauCeti.ContinuousLinearMapUltraweak.ofCLM (Φ.toCLM x)
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

@[simp] theorem inducingFn_apply (Φ : ContinuousLinearMapPointwiseUltraweak E H) (x : E) :
    inducingFn E H Φ x = TauCeti.ContinuousLinearMapUltraweak.ofCLM (Φ.toCLM x) := rfl

/-- Pointwise-ultraweak topology on `ContinuousLinearMapPointwiseUltraweak E H`. -/
instance instTopologicalSpace : TopologicalSpace (ContinuousLinearMapPointwiseUltraweak E H) :=
  .induced (inducingFn E H) Pi.topologicalSpace

theorem isInducing_inducingFn : IsInducing (inducingFn E H) := ⟨rfl⟩

theorem isEmbedding_inducingFn : IsEmbedding (inducingFn E H) :=
  Function.Injective.isEmbedding_induced fun _ _ h ↦ by
    ext x v; exact congrArg (fun T : H →L[ℂ] H ↦ T v)
      (congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM (congr_fun h x))

/-- Ultraweak point evaluation `Φ ↦ ofCLM (Φ.toCLM x)` is continuous. -/
@[fun_prop] theorem continuous_eval_ultraweak (x : E) :
    Continuous fun Φ : ContinuousLinearMapPointwiseUltraweak E H ↦
      TauCeti.ContinuousLinearMapUltraweak.ofCLM (Φ.toCLM x) :=
  (continuous_apply x).comp (continuous_induced_dom (f := inducingFn E H))

/-- Continuity into `ContinuousLinearMapPointwiseUltraweak E H` via ultraweak evaluations. -/
theorem continuous_of_continuous_eval_ultraweak {α : Type*} [TopologicalSpace α]
    {g : α → ContinuousLinearMapPointwiseUltraweak E H}
    (h : ∀ x : E, Continuous fun a ↦
      TauCeti.ContinuousLinearMapUltraweak.ofCLM ((g a).toCLM x)) : Continuous g :=
  continuous_induced_rng.2 (continuous_pi h)

/-- A net converges pointwise-ultraweakly iff `Φᵢ(x) → Φ(x)` ultraweakly for every `x : E`. -/
theorem tendsto_iff_forall_ultraweak_tendsto {α : Type*} {l : Filter α}
    {f : α → ContinuousLinearMapPointwiseUltraweak E H}
    {Φ : ContinuousLinearMapPointwiseUltraweak E H} :
    Tendsto f l (𝓝 Φ) ↔ ∀ x : E,
      Tendsto (fun a ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM ((f a).toCLM x)) l
        (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM (Φ.toCLM x))) := by
  simp only [isInducing_inducingFn.tendsto_nhds_iff, tendsto_pi_nhds,
    Function.comp_apply, inducingFn_apply]

/-- Matrix coefficient `Φ ↦ ⟪η, Φ.toCLM x ξ⟫_ℂ` is pointwise-ultraweakly continuous. -/
@[fun_prop] theorem continuous_eval_inner (x : E) (ξ η : H) : Continuous
    fun Φ : ContinuousLinearMapPointwiseUltraweak E H ↦ ⟪η, Φ.toCLM x ξ⟫_ℂ := by
  classical
  have h1 := (TauCeti.ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply
    (𝕜 := ℂ) (lp.single 2 0 ξ) (lp.single 2 0 η)).comp (continuous_eval_ultraweak (E := E) x)
  exact h1.congr fun Φ ↦ by simp [lp.inner_single_left]

/-- The pointwise-ultraweak topology is `T3` (and in particular Hausdorff). -/
instance instT3Space : T3Space (ContinuousLinearMapPointwiseUltraweak E H) :=
  isEmbedding_inducingFn.t3Space

/-- Addition and negation are continuous in the pointwise-ultraweak topology. -/
instance instIsTopologicalAddGroup :
    IsTopologicalAddGroup (ContinuousLinearMapPointwiseUltraweak E H) where
  toContinuousAdd := .induced (inducingFn E H); toContinuousNeg := .induced (inducingFn E H)

/-- Scalar multiplication by `ℂ` is continuous in the pointwise-ultraweak topology. -/
instance instContinuousSMul : ContinuousSMul ℂ (ContinuousLinearMapPointwiseUltraweak E H) :=
  .induced (inducingFn E H)

/-- Scalar multiplication by `ℝ` is continuous in the pointwise-ultraweak topology. -/
instance instContinuousSMulReal :
    ContinuousSMul ℝ (ContinuousLinearMapPointwiseUltraweak E H) where
  continuous_smul := by
    have h : (fun p : ℝ × ContinuousLinearMapPointwiseUltraweak E H ↦ p.1 • p.2) =
        fun p ↦ (p.1 : ℂ) • p.2 := by ext p x v; simp
    rw [h]; exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

variable (E H) in
/-- Family of seminorms inducing the pointwise-ultraweak topology. -/
def seminormFamily : SeminormFamily ℂ
    (ContinuousLinearMapPointwiseUltraweak E H) (E × (ℓ²(ℕ, H) × ℓ²(ℕ, H))) :=
  fun p ↦ (TauCeti.ContinuousLinearMapUltraweak.seminormFamily ℂ H H p.2).comp
    ((LinearMap.proj p.1).comp (inducingFn E H))

@[simp] theorem seminormFamily_apply (p : E × (ℓ²(ℕ, H) × ℓ²(ℕ, H)))
    (Φ : ContinuousLinearMapPointwiseUltraweak E H) :
    seminormFamily E H p Φ = ‖⟪p.2.2, lp.ampliation ℕ 2 (Φ.toCLM p.1) p.2.1⟫_ℂ‖ := by
  change TauCeti.ContinuousLinearMapUltraweak.seminormFamily ℂ H H p.2
    (TauCeti.ContinuousLinearMapUltraweak.ofCLM (Φ.toCLM p.1)) = _; simp

/-- The pointwise-ultraweak topology is generated by `seminormFamily E H`. -/
theorem withSeminorms : WithSeminorms (seminormFamily E H) := by
  have hpi : WithSeminorms (fun p : Σ _ : E, ℓ²(ℕ, H) × ℓ²(ℕ, H) ↦
      (TauCeti.ContinuousLinearMapUltraweak.seminormFamily ℂ H H p.2).comp
        (LinearMap.proj p.1 : (E → TauCeti.ContinuousLinearMapUltraweak ℂ H H) →ₗ[ℂ]
          TauCeti.ContinuousLinearMapUltraweak ℂ H H)) :=
    withSeminorms_pi fun _ ↦ TauCeti.ContinuousLinearMapUltraweak.withSeminorms
  exact (isInducing_inducingFn.withSeminorms hpi).congr_equiv
    (Equiv.sigmaEquivProd E (ℓ²(ℕ, H) × ℓ²(ℕ, H))).symm

/-- The pointwise-ultraweak topology is locally convex over `ℝ`. -/
instance instLocallyConvexSpace :
    LocallyConvexSpace ℝ (ContinuousLinearMapPointwiseUltraweak E H) :=
  withSeminorms.toLocallyConvexSpace

/-- Composition makes `ContinuousLinearMapPointwiseUltraweak (H →L[ℂ] H) H` a right topological
semigroup. -/
instance instIsRightTopologicalSemigroup :
    IsRightTopologicalSemigroup (ContinuousLinearMapPointwiseUltraweak (H →L[ℂ] H) H) where
  continuous_mul_right Ψ := continuous_of_continuous_eval_ultraweak fun x ↦
    (continuous_eval_ultraweak (Ψ.toCLM x)).congr fun _ ↦ rfl
end Topology
end ContinuousLinearMapPointwiseUltraweak
section CompleteContractions
/-- Every norm-closed ball `{Φ | ‖Φ.toCLM‖ ≤ C}` is compact in the pointwise-ultraweak topology. -/
theorem isCompact_closedBall_pointwiseUltraweak (E H : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (C : ℝ) :
    IsCompact {Φ : ContinuousLinearMapPointwiseUltraweak E H | ‖Φ.toCLM‖ ≤ C} := by
  by_cases hC : 0 ≤ C
  · let φ := ContinuousLinearMapPointwiseUltraweak.inducingFn E H
    let B : Set (E → TauCeti.ContinuousLinearMapUltraweak ℂ H H) :=
      Set.pi Set.univ fun x : E ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
        Metric.closedBall (0 : H →L[ℂ] H) (C * ‖x‖)
    have hB : IsCompact B := isCompact_univ_pi fun x ↦ isCompact_ultraweak_closedBall H (C * ‖x‖)
    let L : Set (E → TauCeti.ContinuousLinearMapUltraweak ℂ H H) :=
      (⋂ (x₁ : E) (x₂ : E), {F | F (x₁ + x₂) = F x₁ + F x₂}) ∩
      (⋂ (c : ℂ) (x : E), {F | F (c • x) = c • F x})
    have hL : IsClosed L := IsClosed.inter
      (isClosed_iInter fun x₁ ↦ isClosed_iInter fun x₂ ↦ isClosed_eq
        (continuous_apply (x₁ + x₂)) ((continuous_apply x₁).add (continuous_apply x₂)))
      (isClosed_iInter fun c ↦ isClosed_iInter fun x ↦ isClosed_eq
        (continuous_apply (c • x)) ((continuous_const_smul c).comp (continuous_apply x)))
    have himg : φ '' {Φ : ContinuousLinearMapPointwiseUltraweak E H | ‖Φ.toCLM‖ ≤ C} = B ∩ L := by
      ext F; constructor
      · rintro ⟨Φ, hΦ, rfl⟩; refine ⟨fun x _ ↦ ⟨Φ.toCLM x, ?_, rfl⟩, ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right]; exact Φ.toCLM.le_of_opNorm_le hΦ x
        · simp only [Set.mem_iInter, Set.mem_ofPred_eq]; intro x₁ x₂
          exact congrArg TauCeti.ContinuousLinearMapUltraweak.ofCLM (Φ.toCLM.map_add x₁ x₂)
        · simp only [Set.mem_iInter, Set.mem_ofPred_eq]; intro c x
          exact congrArg TauCeti.ContinuousLinearMapUltraweak.ofCLM (Φ.toCLM.map_smul c x)
      · rintro ⟨hFB, hFadd, hFsmul⟩; simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hFadd hFsmul
        let f : E →ₗ[ℂ] (H →L[ℂ] H) :=
          { toFun := fun x ↦ (F x).toCLM
            map_add' := fun x₁ x₂ ↦
              congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM (hFadd x₁ x₂)
            map_smul' := fun c x ↦
              congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM (hFsmul c x) }
        have hbd : ∀ x : E, ‖f x‖ ≤ C * ‖x‖ := fun x ↦ by
          obtain ⟨T, hT, hTF⟩ := hFB x (Set.mem_univ x)
          rw [Metric.mem_closedBall, dist_zero_right] at hT
          have heq : (F x).toCLM = T :=
            congrArg TauCeti.ContinuousLinearMapUltraweak.toCLM hTF.symm
          change ‖(F x).toCLM‖ ≤ C * ‖x‖; rwa [heq]
        refine ⟨.ofCLM (f.mkContinuous C hbd), LinearMap.mkContinuous_norm_le f hC hbd,
          funext fun _ ↦ rfl⟩
    rw [ContinuousLinearMapPointwiseUltraweak.isEmbedding_inducingFn.isCompact_iff, himg]
    exact hB.inter_right hL
  · have hemp : {Φ : ContinuousLinearMapPointwiseUltraweak E H | ‖Φ.toCLM‖ ≤ C} = ∅ := by
      ext Φ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hC) (norm_nonneg _)
    rw [hemp]; exact isCompact_empty
section OperatorSpace
variable (E H : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- Set of complete contractions `E →L[ℂ] (H →L[ℂ] H)` in
`ContinuousLinearMapPointwiseUltraweak E H`. -/
def completeContractionsSet : Set (ContinuousLinearMapPointwiseUltraweak E H) :=
  {Φ | Φ.toCLM.IsCompleteContraction ℂ}
variable {E H}
theorem completeContractionsSet_def : completeContractionsSet E H =
    {Φ : ContinuousLinearMapPointwiseUltraweak E H | Φ.toCLM.IsCompleteContraction ℂ} := rfl

@[simp, grind =] theorem mem_completeContractionsSet_iff
    {Φ : ContinuousLinearMapPointwiseUltraweak E H} :
    Φ ∈ completeContractionsSet E H ↔ Φ.toCLM.IsCompleteContraction ℂ := Iff.rfl

private lemma norm_blockCLM_le_iff_forall_inner {m n : ℕ}
    (T : Matrix (Fin m) (Fin n) (H →L[ℂ] H)) {r : ℝ} (hr : 0 ≤ r) :
    ‖ContinuousLinearMap.blockCLM T‖ ≤ r ↔
      ∀ (ξ : PiLp 2 (fun _ : Fin n ↦ H)) (η : PiLp 2 (fun _ : Fin m ↦ H)),
        ‖⟪η, ContinuousLinearMap.blockCLM T ξ⟫_ℂ‖ ≤ r * ‖ξ‖ * ‖η‖ := by
  let B := ContinuousLinearMap.blockCLM T
  refine ⟨fun hB ξ η ↦ ?_, fun h ↦ B.opNorm_le_bound hr fun ξ ↦ ?_⟩
  · calc ‖⟪η, B ξ⟫_ℂ‖ ≤ ‖η‖ * ‖B ξ‖ := norm_inner_le_norm _ _
      _ ≤ ‖η‖ * (r * ‖ξ‖) := by gcongr; exact B.le_of_opNorm_le hB ξ
      _ = r * ‖ξ‖ * ‖η‖ := by ring
  · have hself := h ξ (B ξ)
    have hsq : ‖⟪B ξ, B ξ⟫_ℂ‖ = ‖B ξ‖ * ‖B ξ‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow]; simp [sq]
    rw [hsq] at hself
    rcases (norm_nonneg (B ξ)).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right hself hpos

private lemma inner_blockCLM_eq_sum {m n : ℕ} (T : Matrix (Fin m) (Fin n) (H →L[ℂ] H))
    (ξ : PiLp 2 (fun _ : Fin n ↦ H)) (η : PiLp 2 (fun _ : Fin m ↦ H)) :
    ⟪η, ContinuousLinearMap.blockCLM T ξ⟫_ℂ =
      ∑ i : Fin m, ∑ j : Fin n, ⟪η i, T i j (ξ j)⟫_ℂ := by
  simp only [PiLp.inner_apply, ContinuousLinearMap.blockCLM_apply, inner_sum]

/-- `completeContractionsSet E H` is closed in the pointwise-ultraweak topology. -/
theorem isClosed_completeContractionsSet : IsClosed (completeContractionsSet E H) := by
  have heq : completeContractionsSet E H =
      ⋂ (m : ℕ) (n : ℕ) (x : Matrix (Fin m) (Fin n) E)
        (ξ : PiLp 2 (fun _ : Fin n ↦ H)) (η : PiLp 2 (fun _ : Fin m ↦ H)),
        {Φ : ContinuousLinearMapPointwiseUltraweak E H |
          ‖⟪η, ContinuousLinearMap.blockCLM (x.map Φ.toCLM) ξ⟫_ℂ‖ ≤
            OperatorSpace.matrixNorm ℂ m n x * ‖ξ‖ * ‖η‖} := by
    ext Φ; simp only [mem_completeContractionsSet_iff,
      ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le,
      ContinuousLinearMap.matrixNorm_apply, Set.mem_iInter, Set.mem_ofPred_eq]
    exact forall₃_congr fun m n x ↦
      norm_blockCLM_le_iff_forall_inner _ (OperatorSpace.matrixNorm_nonneg x)
  rw [heq]
  refine isClosed_iInter fun m ↦ isClosed_iInter fun n ↦ isClosed_iInter fun x ↦
    isClosed_iInter fun ξ ↦ isClosed_iInter fun η ↦
      isClosed_le (Continuous.norm ?_) continuous_const
  simp_rw [inner_blockCLM_eq_sum]
  exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    ContinuousLinearMapPointwiseUltraweak.continuous_eval_inner (x i j) (ξ j) (η i)

/-- `completeContractionsSet E H` is convex over `ℝ`. -/
theorem convex_completeContractionsSet : Convex ℝ (completeContractionsSet E H) := by
  intro Φ hΦ Ψ hΨ a b ha hb hab
  rw [mem_completeContractionsSet_iff,
    ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le] at hΦ hΨ ⊢
  intro m n x
  have hmap : x.map (a • Φ + b • Ψ).toCLM =
      (a : ℂ) • (x.map Φ.toCLM) + (b : ℂ) • (x.map Ψ.toCLM) := by
    ext i j v; change (a • Φ.toCLM (x i j) + b • Ψ.toCLM (x i j)) v = _; simp [Complex.coe_smul]
  rw [hmap]
  calc OperatorSpace.matrixNorm ℂ m n ((a : ℂ) • x.map Φ.toCLM + (b : ℂ) • x.map Ψ.toCLM)
      ≤ OperatorSpace.matrixNorm ℂ m n ((a : ℂ) • x.map Φ.toCLM) +
          OperatorSpace.matrixNorm ℂ m n ((b : ℂ) • x.map Ψ.toCLM) :=
        OperatorSpace.matrixNorm_add_le _ _
    _ = a * OperatorSpace.matrixNorm ℂ m n (x.map Φ.toCLM) +
          b * OperatorSpace.matrixNorm ℂ m n (x.map Ψ.toCLM) := by
        rw [OperatorSpace.matrixNorm_smul, OperatorSpace.matrixNorm_smul,
          Complex.norm_of_nonneg ha, Complex.norm_of_nonneg hb]
    _ ≤ a * OperatorSpace.matrixNorm ℂ m n x + b * OperatorSpace.matrixNorm ℂ m n x :=
        add_le_add (mul_le_mul_of_nonneg_left (hΦ m n x) ha)
          (mul_le_mul_of_nonneg_left (hΨ m n x) hb)
    _ = OperatorSpace.matrixNorm ℂ m n x := by rw [← add_mul, hab, one_mul]

/-- Every complete contraction in `completeContractionsSet E H` has operator norm at most `1`. -/
theorem norm_le_one_of_mem_completeContractionsSet
    {Φ : ContinuousLinearMapPointwiseUltraweak E H} (hΦ : Φ ∈ completeContractionsSet E H) :
    ‖Φ.toCLM‖ ≤ 1 := by exact_mod_cast Φ.toCLM.nnnorm_le_ecbNorm.trans hΦ

/-- `completeContractionsSet E H` is compact in the pointwise-ultraweak topology. -/
theorem isCompact_completeContractionsSet [CompleteSpace H] :
    IsCompact (completeContractionsSet E H) :=
  (isCompact_closedBall_pointwiseUltraweak E H 1).of_isClosed_subset
    isClosed_completeContractionsSet fun _ hΦ ↦ norm_le_one_of_mem_completeContractionsSet hΦ
end OperatorSpace
section Endomorphisms
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- Subsemigroup of complete contractions `(H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)` in the
pointwise-ultraweak topology. -/
def completeContractionsSubsemigroup :
    Subsemigroup (ContinuousLinearMapPointwiseUltraweak (H →L[ℂ] H) H) where
  carrier := completeContractionsSet (H →L[ℂ] H) H
  mul_mem' {Φ Ψ} hΦ hΨ :=
    (ContinuousLinearMap.ecbNorm_comp_le Φ.toCLM Ψ.toCLM).trans (mul_le_one hΦ hΨ)
variable {H}
theorem completeContractionsSubsemigroup_def : (completeContractionsSubsemigroup H :
    Set (ContinuousLinearMapPointwiseUltraweak (H →L[ℂ] H) H)) =
    completeContractionsSet (H →L[ℂ] H) H := rfl

@[simp, grind =] theorem mem_completeContractionsSubsemigroup_iff
    {Φ : ContinuousLinearMapPointwiseUltraweak (H →L[ℂ] H) H} :
    Φ ∈ completeContractionsSubsemigroup H ↔ Φ.toCLM.IsCompleteContraction ℂ := Iff.rfl

/-- The identity map belongs to `completeContractionsSubsemigroup H`. -/
theorem one_mem_completeContractionsSubsemigroup :
    (1 : ContinuousLinearMapPointwiseUltraweak (H →L[ℂ] H) H) ∈
      completeContractionsSubsemigroup H := ContinuousLinearMap.ecbNorm_id_le

/-- The zero map belongs to `completeContractionsSubsemigroup H`. -/
theorem zero_mem_completeContractionsSubsemigroup :
    (0 : ContinuousLinearMapPointwiseUltraweak (H →L[ℂ] H) H) ∈
      completeContractionsSubsemigroup H := by
  rw [mem_completeContractionsSubsemigroup_iff,
    ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le]; intro m n M
  have h0 : ContinuousLinearMap.blockCLM
      (M.map (0 : ContinuousLinearMapPointwiseUltraweak (H →L[ℂ] H) H).toCLM) = 0 := by
    ext ξ i; simp
  rw [ContinuousLinearMap.matrixNorm_apply, h0, norm_zero]; exact OperatorSpace.matrixNorm_nonneg M

/-- `completeContractionsSubsemigroup H` is nonempty. -/
theorem nonempty_completeContractionsSubsemigroup : (completeContractionsSubsemigroup H :
    Set (ContinuousLinearMapPointwiseUltraweak (H →L[ℂ] H) H)).Nonempty :=
  ⟨1, one_mem_completeContractionsSubsemigroup⟩

/-- `completeContractionsSubsemigroup H` is convex over `ℝ`. -/
theorem convex_completeContractionsSubsemigroup : Convex ℝ (completeContractionsSubsemigroup H :
    Set (ContinuousLinearMapPointwiseUltraweak (H →L[ℂ] H) H)) := convex_completeContractionsSet

/-- `completeContractionsSubsemigroup H` is compact in the pointwise-ultraweak topology. -/
theorem isCompact_completeContractionsSubsemigroup [CompleteSpace H] :
    IsCompact (completeContractionsSubsemigroup H :
      Set (ContinuousLinearMapPointwiseUltraweak (H →L[ℂ] H) H)) :=
  isCompact_completeContractionsSet

/-- `completeContractionsSubsemigroup H` is a compact space in the subspace topology. -/
instance instCompactSpaceCompleteContractionsSubsemigroup [CompleteSpace H] :
    CompactSpace (completeContractionsSubsemigroup H) :=
  isCompact_iff_compactSpace.1 isCompact_completeContractionsSubsemigroup
end Endomorphisms
/-- Positive and negative `[Nontrivial]` witnesses for `completeContractionsSubsemigroup ℂ`. -/
theorem completeContractionsSubsemigroup_witness :
    (1 : ContinuousLinearMapPointwiseUltraweak (ℂ →L[ℂ] ℂ) ℂ) ∈
      completeContractionsSubsemigroup ℂ ∧
      ((2 : ℂ) • (1 : ContinuousLinearMapPointwiseUltraweak (ℂ →L[ℂ] ℂ) ℂ)) ∉
        completeContractionsSubsemigroup ℂ := by
  refine ⟨one_mem_completeContractionsSubsemigroup, fun h ↦ ?_⟩
  have hnorm := norm_le_one_of_mem_completeContractionsSet h
  rw [ContinuousLinearMapPointwiseUltraweak.toCLM_smul,
    ContinuousLinearMapPointwiseUltraweak.toCLM_one, norm_smul, Complex.norm_ofNat] at hnorm
  have h1 : ‖(1 : (ℂ →L[ℂ] ℂ) →L[ℂ] (ℂ →L[ℂ] ℂ))‖ = 1 :=
    ContinuousLinearMap.norm_id (𝕜 := ℂ) (E := ℂ →L[ℂ] ℂ)
  rw [h1, mul_one] at hnorm; linarith
section SubspaceAndConstraints
/-- If `X : Submodule ℂ (H →L[ℂ] H)` is ultraweakly closed, then the set of maps
`Φ : ContinuousLinearMapPointwiseUltraweak E H` taking values in `X` is closed. -/
theorem isClosed_range_le_of_isClosed_ultraweak {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {X : Submodule ℂ (H →L[ℂ] H)}
    (hX : IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM '' (X : Set (H →L[ℂ] H)))) :
    IsClosed {Φ : ContinuousLinearMapPointwiseUltraweak E H | ∀ x : E, Φ.toCLM x ∈ X} := by
  have heq : {Φ : ContinuousLinearMapPointwiseUltraweak E H | ∀ x : E, Φ.toCLM x ∈ X} =
      ⋂ x : E, (fun Φ : ContinuousLinearMapPointwiseUltraweak E H ↦
        TauCeti.ContinuousLinearMapUltraweak.ofCLM (Φ.toCLM x)) ⁻¹'
          (TauCeti.ContinuousLinearMapUltraweak.ofCLM '' (X : Set (H →L[ℂ] H))) := by
    ext Φ; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    exact forall_congr' fun _ ↦ (TauCeti.ContinuousLinearMapUltraweak.equiv
      (𝕜 := ℂ) (E := H) (F := H)).symm.injective.mem_set_image.symm
  rw [heq]; exact isClosed_iInter fun x ↦
    hX.preimage (ContinuousLinearMapPointwiseUltraweak.continuous_eval_ultraweak x)

/-- Set of completely contractive maps `X →L[ℂ] (H →L[ℂ] H)` taking values in `X`. -/
def subspaceCompleteContractions {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (X : Submodule ℂ (H →L[ℂ] H)) : Set (ContinuousLinearMapPointwiseUltraweak X H) :=
  {Φ | Φ.toCLM.IsCompleteContraction ℂ ∧ ∀ x : X, Φ.toCLM x ∈ X}
section SubspaceCC
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {X : Submodule ℂ (H →L[ℂ] H)}
theorem subspaceCompleteContractions_def (X : Submodule ℂ (H →L[ℂ] H)) :
    subspaceCompleteContractions X = {Φ : ContinuousLinearMapPointwiseUltraweak X H |
      Φ.toCLM.IsCompleteContraction ℂ ∧ ∀ x : X, Φ.toCLM x ∈ X} := rfl

@[simp, grind =] theorem mem_subspaceCompleteContractions_iff
    {Φ : ContinuousLinearMapPointwiseUltraweak X H} :
    Φ ∈ subspaceCompleteContractions X ↔
      Φ.toCLM.IsCompleteContraction ℂ ∧ ∀ x : X, Φ.toCLM x ∈ X := Iff.rfl

/-- `ofCLM X.subtypeL` belongs to `subspaceCompleteContractions X`. -/
theorem subtypeL_mem_subspaceCompleteContractions (X : Submodule ℂ (H →L[ℂ] H)) :
    ContinuousLinearMapPointwiseUltraweak.ofCLM X.subtypeL ∈ subspaceCompleteContractions X := by
  refine ⟨?_, fun x ↦ x.property⟩
  rw [ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le]
  intro m n M; rw [Submodule.matrixNorm_apply]; rfl

/-- `subspaceCompleteContractions X` is nonempty. -/
theorem nonempty_subspaceCompleteContractions (X : Submodule ℂ (H →L[ℂ] H)) :
    (subspaceCompleteContractions X).Nonempty :=
  ⟨.ofCLM X.subtypeL, subtypeL_mem_subspaceCompleteContractions X⟩

/-- `subspaceCompleteContractions X` is convex over `ℝ`. -/
theorem convex_subspaceCompleteContractions (X : Submodule ℂ (H →L[ℂ] H)) :
    Convex ℝ (subspaceCompleteContractions X) := fun _ hΦ _ hΨ _ _ ha hb hab ↦
  ⟨convex_completeContractionsSet hΦ.1 hΨ.1 ha hb hab,
    fun x ↦ X.add_mem (X.smul_mem (_ : ℂ) (hΦ.2 x)) (X.smul_mem (_ : ℂ) (hΨ.2 x))⟩

/-- When `X` is ultraweakly closed, `subspaceCompleteContractions X` is closed. -/
theorem isClosed_subspaceCompleteContractions
    (hX : IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM '' (X : Set (H →L[ℂ] H)))) :
    IsClosed (subspaceCompleteContractions X) :=
  isClosed_completeContractionsSet.inter (isClosed_range_le_of_isClosed_ultraweak hX)

/-- When `X` is ultraweakly closed and `H` is complete, `subspaceCompleteContractions X` is
compact in the pointwise-ultraweak topology. -/
theorem isCompact_subspaceCompleteContractions [CompleteSpace H]
    (hX : IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM '' (X : Set (H →L[ℂ] H)))) :
    IsCompact (subspaceCompleteContractions X) :=
  isCompact_completeContractionsSet.of_isClosed_subset
    (isClosed_subspaceCompleteContractions hX) (fun _ h ↦ h.1)

/-- `subspaceCompleteContractions X` forms a monoid under internal composition. -/
instance instMonoidSubspaceCompleteContractions (X : Submodule ℂ (H →L[ℂ] H)) :
    Monoid (subspaceCompleteContractions X) where
  mul Φ Ψ := ⟨.ofCLM (Φ.val.toCLM.comp (Ψ.val.toCLM.codRestrict X Ψ.property.2)), ⟨by
    have hΨ_cc : (Ψ.val.toCLM.codRestrict X Ψ.property.2).IsCompleteContraction ℂ := by
      rw [ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le]
      intro m n M; rw [Submodule.matrixNorm_apply]
      have hM : (M.map (Ψ.val.toCLM.codRestrict X Ψ.property.2)).map X.subtype =
          M.map Ψ.val.toCLM := by
        ext i j; rfl
      rw [hM]; exact (ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le _).1
        Ψ.property.1 m n M
    exact (ContinuousLinearMap.ecbNorm_comp_le _ _).trans (mul_le_one Φ.property.1 hΨ_cc),
    fun x ↦ Φ.property.2 ⟨Ψ.val.toCLM x, Ψ.property.2 x⟩⟩⟩
  mul_assoc _ _ _ := by ext x v; rfl
  one := ⟨.ofCLM X.subtypeL, subtypeL_mem_subspaceCompleteContractions X⟩
  one_mul _ := by ext x v; rfl
  mul_one _ := by ext x v; rfl

@[simp] theorem subspaceCompleteContractions_mul_apply
    {Φ Ψ : subspaceCompleteContractions X} (x : X) :
    (Φ * Ψ).val.toCLM x = Φ.val.toCLM ⟨Ψ.val.toCLM x, Ψ.property.2 x⟩ := rfl

@[simp] theorem subspaceCompleteContractions_one_apply (x : X) :
    ((1 : subspaceCompleteContractions X).val.toCLM x) = (x : H →L[ℂ] H) := rfl

/-- `subspaceCompleteContractions X` is a right topological semigroup. -/
instance instIsRightTopologicalSemigroupSubspaceCompleteContractions
    (X : Submodule ℂ (H →L[ℂ] H)) :
    IsRightTopologicalSemigroup (subspaceCompleteContractions X) where
  continuous_mul_right Ψ := Topology.IsInducing.subtypeVal.continuous_iff.2 <|
    ContinuousLinearMapPointwiseUltraweak.continuous_of_continuous_eval_ultraweak fun x ↦
      ((ContinuousLinearMapPointwiseUltraweak.continuous_eval_ultraweak (E := X)
        ⟨Ψ.val.toCLM x, Ψ.property.2 x⟩).comp continuous_subtypeVal).congr fun _ ↦ rfl

/-- Right multiplication on `subspaceCompleteContractions X` is affine in the left factor. -/
theorem subspaceCompleteContractions_mul_affine_left
    {Φ₁ Φ₂ Ψ : subspaceCompleteContractions X} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    (⟨a • Φ₁.val +
        b • Φ₂.val, convex_subspaceCompleteContractions X Φ₁.property Φ₂.property ha hb hab⟩ *
            Ψ).val =
      a • (Φ₁ * Ψ).val + b • (Φ₂ * Ψ).val := by ext x v; rfl

/-- Left multiplication on `subspaceCompleteContractions X` is affine in the right factor. -/
theorem subspaceCompleteContractions_mul_affine_right
    {Φ Ψ₁ Ψ₂ : subspaceCompleteContractions X} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    (Φ * ⟨a • Ψ₁.val +
        b • Ψ₂.val, convex_subspaceCompleteContractions X Ψ₁.property Ψ₂.property ha hb hab⟩).val =
      a • (Φ * Ψ₁).val + b • (Φ * Ψ₂).val := by
  ext x v; rw [subspaceCompleteContractions_mul_apply]
  have hx : (⟨(a • Ψ₁.val + b • Ψ₂.val).toCLM x,
      (convex_subspaceCompleteContractions X Ψ₁.property Ψ₂.property ha hb hab).2 x⟩ : X) =
      (a : ℂ) • ⟨Ψ₁.val.toCLM x, Ψ₁.property.2 x⟩ +
          (b : ℂ) • ⟨Ψ₂.val.toCLM x, Ψ₂.property.2 x⟩ := by
    ext w; change (a • Ψ₁.val.toCLM x + b • Ψ₂.val.toCLM x) w = _; simp [Complex.coe_smul]
  rw [hx, map_add, map_smul, map_smul]; rfl
end SubspaceCC
/-- Canonical concrete `OperatorSpace ℂ` structure on `M : VonNeumannAlgebra H` induced by its
inclusion into `H →L[ℂ] H`. -/
instance VonNeumannAlgebra.instOperatorSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) :
    OperatorSpace ℂ M :=
  let f : M →ₗ[ℂ] (H →L[ℂ] H) := ⟨⟨Subtype.val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  { matrixNorm m n x := OperatorSpace.matrixNorm ℂ m n (x.map f)
    matrixNorm_one_one v := by
      change OperatorSpace.matrixNorm ℂ 1 1 (Matrix.of fun _ _ ↦ (v : H →L[ℂ] H)) = ‖v‖
      rw [OperatorSpace.matrixNorm_one_one]; rfl
    matrixNorm_add_le x y := by
      rw [Matrix.map_add _ (map_add f)]; exact OperatorSpace.matrixNorm_add_le _ _
    matrixNorm_smul c x := by
      rw [Matrix.map_smul _ c (map_smul f c), OperatorSpace.matrixNorm_smul]
    ruan_bimodule_le α x β := by
      rw [Matrix.map_opBimodule]; exact OperatorSpace.ruan_bimodule_le α (x.map f) β
    ruan_blockDiag x y := by rw [Matrix.map_finBlockDiag, OperatorSpace.ruan_blockDiag] }

@[simp] theorem VonNeumannAlgebra.matrixNorm_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (m n : ℕ)
    (x : Matrix (Fin m) (Fin n) M) :
    OperatorSpace.matrixNorm ℂ m n x =
      OperatorSpace.matrixNorm ℂ m n (x.map (Subtype.val : M → H →L[ℂ] H)) := rfl

/-- Every concrete von Neumann algebra `M : VonNeumannAlgebra H` is ultraweakly closed. -/
theorem isClosed_ultraweak_vonNeumannAlgebra {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) :
    IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM '' (M : Set (H →L[ℂ] H))) := by
  convert M.isClosed_image_ofCLM.preimage
    TauCeti.ContinuousLinearMapUltraweak.continuous_toWOT using 1
  ext ⟨T⟩; simp [ContinuousLinearMapWOT.ofCLM_injective.mem_set_image]

/-- For any `S : Set E` and `g : E → (H →L[ℂ] H)`, `{Φ | ∀ x ∈ S, Φ.toCLM x = g x}` is closed. -/
theorem isClosed_fixingSet {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S : Set E) (g : E → (H →L[ℂ] H)) :
    IsClosed {Φ : ContinuousLinearMapPointwiseUltraweak E H | ∀ x ∈ S, Φ.toCLM x = g x} := by
  have heq : {Φ : ContinuousLinearMapPointwiseUltraweak E H | ∀ x ∈ S, Φ.toCLM x = g x} =
      ⋂ x ∈ S, (fun Φ : ContinuousLinearMapPointwiseUltraweak E H ↦
        TauCeti.ContinuousLinearMapUltraweak.ofCLM (Φ.toCLM x)) ⁻¹'
          {TauCeti.ContinuousLinearMapUltraweak.ofCLM (g x)} := by
    ext Φ; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    exact forall₂_congr fun _ _ ↦ ((TauCeti.ContinuousLinearMapUltraweak.equiv
      (𝕜 := ℂ) (E := H) (F := H)).symm.injective.eq_iff).symm
  rw [heq]; exact isClosed_biInter fun x _ ↦
    isClosed_singleton.preimage (ContinuousLinearMapPointwiseUltraweak.continuous_eval_ultraweak x)

private def blockRepIdStarAlgHom (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (k : ℕ) :
    CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H) →⋆ₙₐ[ℂ]
      (PiLp 2 (fun _ : Fin k ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin k ↦ H)) where
  toFun X := ContinuousLinearMap.blockCLM (CStarMatrix.ofMatrix.symm X)
  map_smul' c X := by
    have h : CStarMatrix.ofMatrix.symm (c • X) = c • CStarMatrix.ofMatrix.symm X := rfl
    rw [h, ContinuousLinearMap.blockCLM_smul]; rfl
  map_zero' := by ext ξ i; simp
  map_add' X Y := by
    have h : CStarMatrix.ofMatrix.symm (X + Y) =
        CStarMatrix.ofMatrix.symm X + CStarMatrix.ofMatrix.symm Y := rfl
    rw [h, ContinuousLinearMap.blockCLM_add]
  map_mul' X Y := by
    have h : CStarMatrix.ofMatrix.symm (X * Y) =
        CStarMatrix.ofMatrix.symm X * CStarMatrix.ofMatrix.symm Y := rfl
    rw [h]; ext ξ i; simp only [mul_apply_eq_comp, ContinuousLinearMap.blockCLM_apply,
      Matrix.mul_apply, map_sum, sum_apply]; exact Finset.sum_comm
  map_star' X := by
    have h : CStarMatrix.ofMatrix.symm (star X) = (CStarMatrix.ofMatrix.symm X)ᴴ := rfl
    rw [h, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]; intro η ξ
    simp only [PiLp.inner_apply, ContinuousLinearMap.blockCLM_apply, Matrix.conjTranspose_apply,
      inner_sum, sum_inner]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      ContinuousLinearMap.adjoint_inner_left _ (ξ.ofLp j) (η.ofLp i)

private lemma blockRepIdStarAlgHom_injective (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (k : ℕ) :
    Function.Injective (blockRepIdStarAlgHom H k) := by
  classical
  intro X Y h; ext i j v
  simpa [blockRepIdStarAlgHom, PiLp.single_apply, apply_ite] using
    congrArg (fun f ↦ f (PiLp.single 2 j v) i) h

/-- The cone of completely positive maps from a C⋆-algebra `A` to `H →L[ℂ] H` is closed in the
pointwise-ultraweak topology. -/
theorem isClosed_completelyPositive {A H : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    IsClosed {Φ : ContinuousLinearMapPointwiseUltraweak A H |
      ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A),
        0 ≤ M → 0 ≤ M.map Φ.toCLM.toLinearMap} := by
  have heq : {Φ : ContinuousLinearMapPointwiseUltraweak A H |
      ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A),
        0 ≤ M → 0 ≤ M.map Φ.toCLM.toLinearMap} =
      ⋂ (k : ℕ) (M : {M : CStarMatrix (Fin k) (Fin k) A // 0 ≤ M}) (ξ : PiLp 2 (fun _ : Fin k ↦ H)),
        {Φ : ContinuousLinearMapPointwiseUltraweak A H |
          (Complex.re ⟪ContinuousLinearMap.blockCLM
            ((CStarMatrix.ofMatrix.symm M.val).map Φ.toCLM) ξ, ξ⟫_ℂ : ℂ) =
              ⟪ContinuousLinearMap.blockCLM
                ((CStarMatrix.ofMatrix.symm M.val).map Φ.toCLM) ξ, ξ⟫_ℂ ∧
          0 ≤ Complex.re ⟪ContinuousLinearMap.blockCLM
            ((CStarMatrix.ofMatrix.symm M.val).map Φ.toCLM) ξ, ξ⟫_ℂ} := by
    ext Φ; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
    refine forall₃_congr fun k M _ ↦ ?_
    have hord : 0 ≤ M.map Φ.toCLM.toLinearMap ↔
        0 ≤ blockRepIdStarAlgHom H k (M.map Φ.toCLM.toLinearMap) := by
      simpa only [map_zero] using (NonUnitalStarAlgHom.map_le_map_iff (blockRepIdStarAlgHom H k)
        (blockRepIdStarAlgHom_injective H k) (x := 0) (y := M.map Φ.toCLM.toLinearMap)).symm
    rw [hord, ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    rfl
  rw [heq]; refine isClosed_iInter fun k ↦ isClosed_iInter fun M ↦ isClosed_iInter fun ξ ↦ ?_
  have hinner : Continuous fun Φ : ContinuousLinearMapPointwiseUltraweak A H ↦
      ⟪ContinuousLinearMap.blockCLM ((CStarMatrix.ofMatrix.symm M.val).map Φ.toCLM) ξ, ξ⟫_ℂ := by
    have hconj : Continuous fun Φ : ContinuousLinearMapPointwiseUltraweak A H ↦
        star ⟪ξ, ContinuousLinearMap.blockCLM
          ((CStarMatrix.ofMatrix.symm M.val).map Φ.toCLM) ξ⟫_ℂ := by
      refine continuous_star.comp ?_; simp_rw [inner_blockCLM_eq_sum]
      exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
        ContinuousLinearMapPointwiseUltraweak.continuous_eval_inner (M.val i j) (ξ j) (ξ i)
    exact hconj.congr fun Φ ↦ inner_conj_symm _ _
  have hre : Continuous fun Φ : ContinuousLinearMapPointwiseUltraweak A H ↦
      Complex.re ⟪ContinuousLinearMap.blockCLM
        ((CStarMatrix.ofMatrix.symm M.val).map Φ.toCLM) ξ, ξ⟫_ℂ := Complex.continuous_re.comp hinner
  exact (isClosed_eq (Complex.continuous_ofReal.comp hre) hinner).inter
    (isClosed_le continuous_const hre)
end SubspaceAndConstraints
