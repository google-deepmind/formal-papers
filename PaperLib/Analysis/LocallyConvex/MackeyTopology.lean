module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.LocallyConvex.ContinuousOfBounded
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.LocallyConvex.Bipolar

/-!
# Mackey Disks, Compatible Topologies, and the Mackey–Arens Theorem

For `E` and `F` over `𝕜` (`[RCLike 𝕜]`) paired by `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜`, we define Mackey disks,
Mackey seminorms, the Mackey topology `μ(E, F; B)`, `MackeySpace B`, and compatible locally convex
topologies, and prove hull closure, functoriality, invariance of convex closures, the Mackey–Arens
theorem, its Banach bidual-submodule specialization, and `EuclideanSpace ℝ (Fin 2)` witnesses.

## Main declarations

* `LinearMap.IsMackeyDisk`, `LinearMap.mackeySeminorm`, `mackeySeminormFamily`,
  `LinearMap.mackeyTopology`, `MackeySpace`, `toMackeySpace`, `mackeyEval`, `mackeyScalarDisk`,
  `LinearMap.isMackeyDisk_mackeyScalarDisk`, `LinearMap.mackeyTopology_le_weakBilin`,
  `MackeySpace.toWeakBilinCLM`, `LinearMap.IsMackeyDisk.smul`,
  `LinearMap.IsMackeyDisk.convexHull_union`, `LinearMap.IsMackeyDisk.image`, `MackeySpace.map`.
* `LinearMap.IsCompatibleTopology`, `LinearMap.closure_subset_closure_of_dual_le`,
  `LinearMap.IsCompatibleTopology.closure_eq_of_convex`,
  `LinearMap.IsCompatibleTopology.isClosed_iff_of_convex`.
* `LinearMap.IsMackeyDisk.exists_mem_forall_apply_eq`, `mackeyEval_surjective`,
  `LinearMap.isCompatibleTopology_mackeyTopology`, `LinearMap.mackeyDualEquiv`,
  `LinearMap.forall_continuous_iff_mackeyTopology_le_and_le_weakBilin`,
  `LinearMap.isCompatibleTopology_iff_mackeyTopology_le_and_le_weakBilin`.
* `bidualSubmodulePairing`, `bidualSubmodulePairing_norm_le_mackeyTopology`,
  `bidualSubmodulePairing_mackeyTopology_top`, `bidualSubmodulePairing_norm_lt_mackeyTopology`,
  `euclideanFinTwo_mackeyDisk_witnesses`, `euclideanFinTwo_bidual_mackeyTopology_witnesses`.

## References

* Akshay Kumar, Varun Jindal, *The finest locally convex topology of an extended locally convex
  space*, arXiv:2208.00389 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ComplexOrder NNReal Pointwise

private lemma smul_convexHull_real_subset {𝕜 M : Type*} [RCLike 𝕜] [AddCommMonoid M] [Module 𝕜 M]
    [Module ℝ M] [IsScalarTower ℝ 𝕜 M] {S T : Set M} {c : 𝕜} (hc : c • S ⊆ T) :
    c • convexHull ℝ S ⊆ convexHull ℝ T := by
  let Lc := (LinearMap.lsmul 𝕜 M c).restrictScalars ℝ
  have h1 : c • convexHull ℝ S = Lc '' convexHull ℝ S := image_smul.symm
  have h2 : Lc '' S = c • S := image_smul
  rw [h1, Lc.image_convexHull, h2]; exact convexHull_mono hc

section MackeyDisksAndSpace

namespace LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F] [Module ℝ F]

/-- A subset `K ⊆ F` is a Mackey disk for `B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜` if `0 ∈ K`, `K` is `𝕜`-balanced,
`K` is `ℝ`-convex, and `K` is compact in `(F, σ(F, E; B.flip))`. -/
def IsMackeyDisk (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (K : Set F) : Prop :=
  (0 : F) ∈ K ∧ Balanced 𝕜 K ∧ Convex ℝ K ∧
    IsCompact ((WeakBilin.linearEquiv B.flip 𝕜).symm '' K)

/-- Definitional unfolding of `LinearMap.IsMackeyDisk`. -/
theorem isMackeyDisk_def (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (K : Set F) :
    B.IsMackeyDisk K =
      ((0 : F) ∈ K ∧ Balanced 𝕜 K ∧ Convex ℝ K ∧
        IsCompact ((WeakBilin.linearEquiv B.flip 𝕜).symm '' K)) := rfl

/-- Characterization of `LinearMap.IsMackeyDisk`. -/
@[simp, grind =] theorem isMackeyDisk_iff {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {K : Set F} :
    B.IsMackeyDisk K ↔
      (0 : F) ∈ K ∧ Balanced 𝕜 K ∧ Convex ℝ K ∧
        IsCompact ((WeakBilin.linearEquiv B.flip 𝕜).symm '' K) := Iff.rfl

section Projections
variable {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {K : Set F}
/-- Every Mackey disk contains `0`. -/
theorem IsMackeyDisk.zero_mem (hK : B.IsMackeyDisk K) : (0 : F) ∈ K := hK.1

/-- Every Mackey disk is nonempty. -/
theorem IsMackeyDisk.nonempty (hK : B.IsMackeyDisk K) : K.Nonempty := ⟨0, hK.1⟩

/-- Every Mackey disk is balanced over `𝕜`. -/
theorem IsMackeyDisk.balanced (hK : B.IsMackeyDisk K) : Balanced 𝕜 K := hK.2.1

/-- Every Mackey disk is convex over `ℝ`. -/
theorem IsMackeyDisk.convex (hK : B.IsMackeyDisk K) : Convex ℝ K := hK.2.2.1

/-- Every Mackey disk is compact in the weak topology `σ(F, E; B.flip)`. -/
theorem IsMackeyDisk.isCompact (hK : B.IsMackeyDisk K) :
    IsCompact ((WeakBilin.linearEquiv B.flip 𝕜).symm '' K) := hK.2.2.2
end Projections

/-- The singleton `{0}` is a Mackey disk for every bilinear pairing. -/
theorem isMackeyDisk_singleton_zero (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : B.IsMackeyDisk ({0} : Set F) :=
  ⟨mem_singleton 0, fun c _ ↦ by rw [smul_set_singleton, smul_zero], convex_singleton 0,
    by rw [image_singleton]; exact isCompact_singleton⟩

/-- For every Mackey disk `K` and `x : E`, `{‖B x y‖ : y ∈ K}` is nonempty in `ℝ`. -/
theorem IsMackeyDisk.nonempty_image_norm {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {K : Set F}
    (hK : B.IsMackeyDisk K) (x : E) : ((fun y : F ↦ ‖B x y‖) '' K).Nonempty :=
  hK.nonempty.image _

/-- For every Mackey disk `K` and `x : E`, `{‖B x y‖ : y ∈ K}` is compact in `ℝ`. -/
theorem IsMackeyDisk.isCompact_image_norm {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {K : Set F}
    (hK : B.IsMackeyDisk K) (x : E) : IsCompact ((fun y : F ↦ ‖B x y‖) '' K) := by
  have h := hK.isCompact.image (LinearMap.IsWeak.continuous_eval (WeakBilin.pairing B.flip) x).norm
  rwa [image_image] at h

/-- For every Mackey disk `K` and `x : E`, `{‖B x y‖ : y ∈ K}` is bounded above in `ℝ`. -/
theorem IsMackeyDisk.bddAbove_image_norm {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {K : Set F}
    (hK : B.IsMackeyDisk K) (x : E) : BddAbove ((fun y : F ↦ ‖B x y‖) '' K) :=
  (hK.isCompact_image_norm x).bddAbove

/-- The Mackey seminorm `p_K(x) = sup_{y ∈ K} ‖B x y‖` associated with a Mackey disk `K ⊆ F`. -/
def mackeySeminorm (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (K : Set F) (hK : B.IsMackeyDisk K) : Seminorm 𝕜 E :=
  Seminorm.ofSMulLE (fun x ↦ sSup ((fun y : F ↦ ‖B x y‖) '' K)) (by simp [hK.nonempty])
    (fun x₁ x₂ ↦ csSup_le (hK.nonempty_image_norm _) <| by
      rintro _ ⟨y, hy, rfl⟩
      exact (by simp [norm_add_le] : ‖B (x₁ + x₂) y‖ ≤ ‖B x₁ y‖ + ‖B x₂ y‖).trans
        (add_le_add (le_csSup (hK.bddAbove_image_norm x₁) (mem_image_of_mem _ hy))
          (le_csSup (hK.bddAbove_image_norm x₂) (mem_image_of_mem _ hy))))
    (fun c x ↦ csSup_le (hK.nonempty_image_norm _) <| by
      rintro _ ⟨y, hy, rfl⟩; dsimp only; rw [map_smul, LinearMap.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (le_csSup (hK.bddAbove_image_norm x) (mem_image_of_mem _ hy))
        (norm_nonneg c))

/-- Pointwise evaluation of `B.mackeySeminorm K hK` as a supremum over `K`. -/
@[simp, grind =] theorem mackeySeminorm_apply (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (K : Set F)
    (hK : B.IsMackeyDisk K) (x : E) :
    B.mackeySeminorm K hK x = sSup ((fun y : F ↦ ‖B x y‖) '' K) := rfl

/-- Pointwise evaluation on a Mackey disk `K` is bounded by `B.mackeySeminorm K hK`. -/
theorem norm_apply_le_mackeySeminorm (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) {K : Set F} (hK : B.IsMackeyDisk K)
    (x : E) {y : F} (hy : y ∈ K) : ‖B x y‖ ≤ B.mackeySeminorm K hK x :=
  le_csSup (hK.bddAbove_image_norm x) (mem_image_of_mem _ hy)

/-- For any real threshold `M`, `p_K(x) ≤ M` holds if and only if `‖B x y‖ ≤ M` for all `y ∈ K`. -/
theorem mackeySeminorm_le_iff (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) {K : Set F} (hK : B.IsMackeyDisk K)
    {x : E} {M : ℝ} : B.mackeySeminorm K hK x ≤ M ↔ ∀ y ∈ K, ‖B x y‖ ≤ M := by
  rw [mackeySeminorm_apply, csSup_le_iff (hK.bddAbove_image_norm x) (hK.nonempty_image_norm x)]
  exact ⟨fun h y hy ↦ h _ (mem_image_of_mem _ hy), by rintro h _ ⟨y, hy, rfl⟩; exact h y hy⟩
end LinearMap

section MackeySpaceCarrier
variable {𝕜 E F : Type*} [CommSemiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F]

/-- Type synonym for `E` endowed with the Mackey topology `μ(E, F; B)`. -/
@[nolint unusedArguments] def MackeySpace (_ : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : Type _ := E

namespace MackeySpace
/-- Additive commutative monoid structure on `MackeySpace B`. -/
instance instAddCommMonoid (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : AddCommMonoid (MackeySpace B) :=
  inferInstanceAs (AddCommMonoid E)

/-- Scalar action on `MackeySpace B`. -/
instance instSMul {𝕝 : Type*} [SMul 𝕝 E] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : SMul 𝕝 (MackeySpace B) :=
  inferInstanceAs (SMul 𝕝 E)

/-- Module structure over an auxiliary semiring `𝕝` on `MackeySpace B`. -/
instance instModuleAux {𝕝 : Type*} [Semiring 𝕝] [Module 𝕝 E] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    Module 𝕝 (MackeySpace B) := inferInstanceAs (Module 𝕝 E)

/-- Module structure over `𝕜` on `MackeySpace B`. -/
instance instModule (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : Module 𝕜 (MackeySpace B) :=
  inferInstanceAs (Module 𝕜 E)

/-- Scalar tower compatibility on `MackeySpace B`. -/
instance instIsScalarTower {𝕝₁ 𝕝₂ : Type*} [SMul 𝕝₁ 𝕝₂] [SMul 𝕝₁ E] [SMul 𝕝₂ E]
    [IsScalarTower 𝕝₁ 𝕝₂ E] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : IsScalarTower 𝕝₁ 𝕝₂ (MackeySpace B) :=
  inferInstanceAs (IsScalarTower 𝕝₁ 𝕝₂ E)

/-- Nontriviality transfers from `E` to `MackeySpace B`. -/
instance instNontrivial [Nontrivial E] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : Nontrivial (MackeySpace B) :=
  inferInstanceAs (Nontrivial E)
end MackeySpace

/-- Canonical `𝕜`-linear equivalence identifying `E` with `MackeySpace B`. -/
def toMackeySpace (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : E ≃ₗ[𝕜] MackeySpace B := LinearEquiv.refl 𝕜 E

/-- Definitional unfolding of `toMackeySpace`. -/
theorem toMackeySpace_def (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : toMackeySpace B = LinearEquiv.refl 𝕜 E := rfl

/-- Left-inverse cancellation for `toMackeySpace`. -/
@[simp, grind =] theorem toMackeySpace_symm_apply (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (x : E) :
    (toMackeySpace B).symm (toMackeySpace B x) = x := rfl

/-- Right-inverse cancellation for `toMackeySpace`. -/
@[simp, grind =] theorem toMackeySpace_apply_symm (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (x : MackeySpace B) :
    toMackeySpace B ((toMackeySpace B).symm x) = x := rfl
end MackeySpaceCarrier

section MackeySpaceTopology
variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F] [Module ℝ F]

/-- Additive commutative group structure on `MackeySpace B`. -/
instance MackeySpace.instAddCommGroup (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : AddCommGroup (MackeySpace B) :=
  inferInstanceAs (AddCommGroup E)

/-- The family of Mackey seminorms indexed by all Mackey disks `K ⊆ F` for `B`. -/
def mackeySeminormFamily (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    SeminormFamily 𝕜 E {K : Set F // B.IsMackeyDisk K} := fun K ↦ B.mackeySeminorm K.val K.property

/-- Definitional unfolding of `mackeySeminormFamily`. -/
theorem mackeySeminormFamily_def (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    mackeySeminormFamily B = fun K ↦ B.mackeySeminorm K.val K.property := rfl

/-- Pointwise evaluation of `mackeySeminormFamily B`. -/
@[simp, grind =] theorem mackeySeminormFamily_apply (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    (K : {K : Set F // B.IsMackeyDisk K}) (x : E) :
    mackeySeminormFamily B K x = B.mackeySeminorm K.val K.property x := rfl

/-- The Mackey topology `μ(E, F; B)` on `E`, generated by uniform convergence on Mackey disks. -/
@[instance_reducible] def LinearMap.mackeyTopology (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : TopologicalSpace E :=
  (mackeySeminormFamily B).moduleFilterBasis.topology

/-- Definitional unfolding of `LinearMap.mackeyTopology`. -/
theorem LinearMap.mackeyTopology_def (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    B.mackeyTopology = (mackeySeminormFamily B).moduleFilterBasis.topology := rfl

namespace MackeySpace
/-- The Mackey topology `μ(E, F; B)` on `MackeySpace B`. -/
instance instTopologicalSpace (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : TopologicalSpace (MackeySpace B) :=
  B.mackeyTopology

/-- The family of Mackey seminorms viewed directly on `MackeySpace B`. -/
def seminormFamily (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    SeminormFamily 𝕜 (MackeySpace B) {K : Set F // B.IsMackeyDisk K} :=
  fun K ↦ (B.mackeySeminorm K.val K.property).comp (toMackeySpace B).symm.toLinearMap

/-- Pointwise evaluation of `MackeySpace.seminormFamily B`. -/
@[simp, grind =] theorem seminormFamily_apply (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    (K : {K : Set F // B.IsMackeyDisk K}) (x : MackeySpace B) :
    seminormFamily B K x = B.mackeySeminorm K.val K.property ((toMackeySpace B).symm x) := rfl

/-- `MackeySpace B` is a topological additive group. -/
instance instIsTopologicalAddGroup (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    IsTopologicalAddGroup (MackeySpace B) :=
  (seminormFamily B).addGroupFilterBasis.isTopologicalAddGroup

/-- Scalar multiplication by `𝕜` is continuous on `MackeySpace B`. -/
instance instContinuousSMul (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : ContinuousSMul 𝕜 (MackeySpace B) :=
  (seminormFamily B).moduleFilterBasis.continuousSMul

/-- Scalar multiplication by `ℝ` is continuous on `MackeySpace B`. -/
instance instContinuousSMulReal [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : ContinuousSMul ℝ (MackeySpace B) := IsScalarTower.continuousSMul 𝕜

/-- The topology of `MackeySpace B` is induced by `MackeySpace.seminormFamily B`. -/
theorem withSeminorms (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : WithSeminorms (seminormFamily B) := ⟨rfl⟩

/-- `MackeySpace B` is a locally convex topological vector space over `ℝ`. -/
instance instLocallyConvexSpace [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : LocallyConvexSpace ℝ (MackeySpace B) :=
  (withSeminorms B).toLocallyConvexSpace
end MackeySpace
end MackeySpaceTopology

section ScalarDiskAndProperties
/-- The balanced scalar unit disk `D_y = {c • y : c ∈ 𝕜, ‖c‖ ≤ 1}` generated by `y : F`. -/
def mackeyScalarDisk (𝕜 : Type*) {F : Type*} [NormedField 𝕜] [SMul 𝕜 F] (y : F) : Set F :=
  (· • y) '' Metric.closedBall (0 : 𝕜) 1

/-- Definitional unfolding of `mackeyScalarDisk`. -/
theorem mackeyScalarDisk_def (𝕜 : Type*) {F : Type*} [NormedField 𝕜] [SMul 𝕜 F] (y : F) :
    mackeyScalarDisk 𝕜 y = (· • y) '' Metric.closedBall (0 : 𝕜) 1 := rfl

/-- Membership characterization for `mackeyScalarDisk 𝕜 y`. -/
@[simp, grind =] theorem mem_mackeyScalarDisk_iff {𝕜 F : Type*} [NormedField 𝕜] [SMul 𝕜 F]
    {y z : F} : z ∈ mackeyScalarDisk 𝕜 y ↔ ∃ c : 𝕜, ‖c‖ ≤ 1 ∧ c • y = z := by
  simp [mackeyScalarDisk, Metric.mem_closedBall]

/-- Zero belongs to `mackeyScalarDisk 𝕜 y`. -/
theorem zero_mem_mackeyScalarDisk (𝕜 : Type*) {F : Type*} [NormedField 𝕜] [AddCommMonoid F]
    [Module 𝕜 F] (y : F) : (0 : F) ∈ mackeyScalarDisk 𝕜 y :=
  mem_mackeyScalarDisk_iff.mpr ⟨0, by simp, zero_smul 𝕜 y⟩

/-- The generator `y` belongs to `mackeyScalarDisk 𝕜 y`. -/
theorem self_mem_mackeyScalarDisk (𝕜 : Type*) {F : Type*} [NormedField 𝕜] [AddCommMonoid F]
    [Module 𝕜 F] (y : F) : y ∈ mackeyScalarDisk 𝕜 y :=
  mem_mackeyScalarDisk_iff.mpr ⟨1, by simp, one_smul 𝕜 y⟩

section MackeyDiskProperties
variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]

/-- Every balanced scalar disk `mackeyScalarDisk 𝕜 y` is a Mackey disk for `B`. -/
theorem LinearMap.isMackeyDisk_mackeyScalarDisk (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (y : F) :
    B.IsMackeyDisk (mackeyScalarDisk 𝕜 y) := by
  refine ⟨zero_mem_mackeyScalarDisk 𝕜 y, ?_,
    (convex_closedBall (0 : 𝕜) 1).linear_image
      { toFun := (· • y), map_add' := fun a b ↦ add_smul a b y,
        map_smul' := fun r a ↦ smul_assoc r a y }, ?_⟩
  · rintro c hc _ ⟨_, hz, rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_mackeyScalarDisk_iff.mp hz
    exact mem_mackeyScalarDisk_iff.mpr ⟨c * a,
      (norm_mul c a).trans_le ((mul_le_mul hc ha (norm_nonneg a) zero_le_one).trans_eq (one_mul 1)),
      mul_smul c a y⟩
  · rw [mackeyScalarDisk_def, image_image]
    exact (isCompact_closedBall (0 : 𝕜) 1).image <|
      WeakBilin.continuous_of_continuous_eval _ fun x ↦
        (funext fun c ↦ by change B x (c • y) = c * B x y; rw [map_smul, smul_eq_mul] :
          (fun c : 𝕜 ↦ WeakBilin.pairing B.flip
            ((WeakBilin.linearEquiv B.flip 𝕜).symm (c • y)) x) = fun c ↦ c * B x y) ▸
          continuous_id.mul continuous_const

/-- Pointwise evaluation `x ↦ B x y` is continuous on `MackeySpace B`. -/
theorem MackeySpace.eval_continuous (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (y : F) :
    Continuous fun x : MackeySpace B ↦ B ((toMackeySpace B).symm x) y :=
  WithSeminorms.continuous_normedSpace_rng 𝕜 (MackeySpace.withSeminorms B)
    ((B.flip y).comp (toMackeySpace B).symm.toLinearMap)
    ⟨{⟨mackeyScalarDisk 𝕜 y, B.isMackeyDisk_mackeyScalarDisk y⟩}, 1, fun x ↦ by
      simpa using B.norm_apply_le_mackeySeminorm (B.isMackeyDisk_mackeyScalarDisk y)
        ((toMackeySpace B).symm x) (self_mem_mackeyScalarDisk 𝕜 y)⟩

/-- Canonical evaluation map `Φ_B : F →ₗ[𝕜] StrongDual 𝕜 (MackeySpace B)` sending `y : F` to
`x ↦ B x y`. -/
def mackeyEval (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : F →ₗ[𝕜] StrongDual 𝕜 (MackeySpace B) where
  toFun y := { toLinearMap := LinearMap.comp (B.flip y) (toMackeySpace B).symm.toLinearMap
               cont := MackeySpace.eval_continuous B y }
  map_add' y₁ y₂ := by ext x; exact map_add (B ((toMackeySpace B).symm x)) y₁ y₂
  map_smul' c y := by ext x; exact map_smul (B ((toMackeySpace B).symm x)) c y

/-- Pointwise evaluation of `mackeyEval B y` on `MackeySpace B`. -/
@[simp, grind =] theorem mackeyEval_apply (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (y : F) (x : MackeySpace B) :
    mackeyEval B y x = B ((toMackeySpace B).symm x) y := rfl

/-- The identity map `MackeySpace B →L[𝕜] WeakBilin B` as a continuous linear map. -/
def MackeySpace.toWeakBilinCLM (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : MackeySpace B →L[𝕜] WeakBilin B where
  toLinearMap :=
    LinearMap.comp (WeakBilin.linearEquiv B 𝕜).symm.toLinearMap (toMackeySpace B).symm.toLinearMap
  cont := WeakBilin.continuous_of_continuous_eval B (MackeySpace.eval_continuous B)

/-- Pointwise evaluation of `MackeySpace.toWeakBilinCLM B`. -/
@[simp, grind =] theorem MackeySpace.toWeakBilinCLM_apply (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    (x : MackeySpace B) :
    MackeySpace.toWeakBilinCLM B x =
      (WeakBilin.linearEquiv B 𝕜).symm ((toMackeySpace B).symm x) := rfl

/-- The Mackey topology `μ(E, F; B)` is finer than the weak topology `σ(E, F; B)`. -/
theorem LinearMap.mackeyTopology_le_weakBilin (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    B.mackeyTopology ≤ (WeakBilin.instTopologicalSpace B : TopologicalSpace E) :=
  (@continuous_id_iff_le E B.mackeyTopology (WeakBilin.instTopologicalSpace B)).mp
    (MackeySpace.toWeakBilinCLM B).continuous

/-- The real convex hull of the union of two Mackey disks is a Mackey disk. -/
theorem LinearMap.IsMackeyDisk.convexHull_union {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {K₁ K₂ : Set F}
    (h₁ : B.IsMackeyDisk K₁) (h₂ : B.IsMackeyDisk K₂) :
    B.IsMackeyDisk (convexHull ℝ (K₁ ∪ K₂)) := by
  refine ⟨subset_convexHull ℝ _ (Or.inl h₁.zero_mem), fun c hc ↦ smul_convexHull_real_subset
    (by rw [smul_set_union]; exact union_subset_union (h₁.balanced c hc) (h₂.balanced c hc)),
    convex_convexHull ℝ _, ?_⟩
  have : ContinuousSMul ℝ (WeakBilin B.flip) := IsScalarTower.continuousSMul 𝕜
  let : AddCommGroup (WeakBilin B.flip) := Module.addCommMonoidToAddCommGroup ℝ
  let eR := (WeakBilin.linearEquiv B.flip ℝ).symm.toLinearMap
  have hcoe : ((WeakBilin.linearEquiv B.flip 𝕜).symm : F → WeakBilin B.flip) = eR := rfl
  have hjoin : convexHull ℝ (eR '' K₁ ∪ eR '' K₂) =
      (fun p : ℝ × WeakBilin B.flip × WeakBilin B.flip ↦ (1 - p.1) • p.2.1 + p.1 • p.2.2) ''
        (Icc (0 : ℝ) 1 ×ˢ (eR '' K₁) ×ˢ (eR '' K₂)) := by
    rw [(h₁.convex.linear_image eR).convexHull_union (h₂.convex.linear_image eR)
      (h₁.nonempty.image eR) (h₂.nonempty.image eR)]
    ext z
    simp only [mem_convexJoin, segment_eq_image, mem_image, mem_prod, Prod.exists]
    exact ⟨fun ⟨a, ha, b, hb, t, ht, h⟩ ↦ ⟨t, a, b, ⟨ht, ha, hb⟩, h⟩,
      fun ⟨t, a, b, ⟨ht, ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, t, ht, h⟩⟩
  rw [hcoe, eR.image_convexHull, image_union, hjoin]
  exact (isCompact_Icc.prod (h₁.isCompact.prod h₂.isCompact)).image (by fun_prop)

/-- Finite unions of Mackey disks are contained in a single Mackey disk via iterated convex
hulls. -/
theorem LinearMap.exists_isMackeyDisk_superset_finset (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    (s : Finset {K : Set F // B.IsMackeyDisk K}) :
    ∃ K₀ : Set F, B.IsMackeyDisk K₀ ∧ ∀ K ∈ s, K.val ⊆ K₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨{0}, B.isMackeyDisk_singleton_zero, by simp⟩
  | insert K s _ ih =>
    obtain ⟨K₀, hK₀, hsub⟩ := ih
    refine ⟨convexHull ℝ (K.val ∪ K₀), K.property.convexHull_union hK₀, fun J hJ ↦ ?_⟩
    rcases Finset.mem_insert.mp hJ with rfl | hJs
    · exact subset_union_left.trans (subset_convexHull ℝ _)
    · exact (hsub J hJs).trans (subset_union_right.trans (subset_convexHull ℝ _))
end MackeyDiskProperties

section Functoriality
variable {𝕜 E F E₁ F₁ : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F] [Module ℝ F]
  [AddCommGroup E₁] [Module 𝕜 E₁] [AddCommMonoid F₁] [Module 𝕜 F₁] [Module ℝ F₁]

/-- Adjoint pairs `(T, L)` between bilinear pairings push Mackey disks forward along `L`. -/
theorem LinearMap.IsMackeyDisk.image [LinearMap.CompatibleSMul F F₁ ℝ 𝕜]
    {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {B' : E₁ →ₗ[𝕜] F₁ →ₗ[𝕜] 𝕜} {T : E₁ →ₗ[𝕜] E} {L : F →ₗ[𝕜] F₁}
    (hadj : ∀ x₁ : E₁, ∀ y : F, B' x₁ (L y) = B (T x₁) y) {K : Set F} (hK : B.IsMackeyDisk K) :
    B'.IsMackeyDisk (L '' K) := by
  refine ⟨⟨0, hK.zero_mem, L.map_zero⟩, ?_, hK.convex.linear_image (L.restrictScalars ℝ), ?_⟩
  · rintro c hc _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨c • y, hK.balanced c hc (smul_mem_smul_set hy), L.map_smul c y⟩
  · let Lw : WeakBilin B.flip → WeakBilin B'.flip :=
      fun y ↦ (WeakBilin.linearEquiv B'.flip 𝕜).symm (L (WeakBilin.linearEquiv B.flip 𝕜 y))
    have h := hK.isCompact.image (f := Lw) <|
      WeakBilin.continuous_of_continuous_eval B'.flip fun x₁ ↦
        (funext fun y ↦ hadj x₁ (WeakBilin.linearEquiv B.flip 𝕜 y) :
          (fun y : WeakBilin B.flip ↦ WeakBilin.pairing B'.flip (Lw y) x₁) =
            fun y ↦ WeakBilin.pairing B.flip y (T x₁)) ▸
          LinearMap.IsWeak.continuous_eval (WeakBilin.pairing B.flip) (T x₁)
    rw [image_image]; rwa [image_image] at h

/-- Pushing a Mackey disk `K` forward along an adjoint partner `L` satisfies
`p_{L(K)}(x₁) = p_K(T x₁)`. -/
theorem LinearMap.mackeySeminorm_image [LinearMap.CompatibleSMul F F₁ ℝ 𝕜]
    {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {B' : E₁ →ₗ[𝕜] F₁ →ₗ[𝕜] 𝕜} {T : E₁ →ₗ[𝕜] E} {L : F →ₗ[𝕜] F₁}
    (hadj : ∀ x₁ : E₁, ∀ y : F, B' x₁ (L y) = B (T x₁) y) {K : Set F}
    (hK : B.IsMackeyDisk K) (x₁ : E₁) :
    B'.mackeySeminorm (L '' K) (hK.image hadj) x₁ = B.mackeySeminorm K hK (T x₁) := by
  rw [LinearMap.mackeySeminorm_apply, LinearMap.mackeySeminorm_apply, image_image]
  congr 2; ext y; exact congr_arg norm (hadj x₁ y)

/-- Functoriality of `MackeySpace`: if `B' x₁ (L y) = B (T x₁) y`, then `T` induces a continuous
linear map `MackeySpace B' →L[𝕜] MackeySpace B`. -/
def MackeySpace.map [LinearMap.CompatibleSMul F F₁ ℝ 𝕜]
    {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {B' : E₁ →ₗ[𝕜] F₁ →ₗ[𝕜] 𝕜} (T : E₁ →ₗ[𝕜] E) (L : F →ₗ[𝕜] F₁)
    (hadj : ∀ x₁ : E₁, ∀ y : F, B' x₁ (L y) = B (T x₁) y) : MackeySpace B' →L[𝕜] MackeySpace B :=
  let g := (toMackeySpace B).toLinearMap.comp (T.comp (toMackeySpace B').symm.toLinearMap)
  { toLinearMap := g
    cont := WithSeminorms.continuous_of_isBounded (MackeySpace.withSeminorms B')
      (MackeySpace.withSeminorms B) g fun K ↦
        ⟨{⟨L '' K.val, K.property.image hadj⟩}, 1, fun x₁ ↦ by
          simpa [g] using (LinearMap.mackeySeminorm_image hadj K.property
            ((toMackeySpace B').symm x₁)).ge⟩ }

/-- Pointwise evaluation of `MackeySpace.map T L hadj`. -/
@[simp, grind =] theorem MackeySpace.map_apply [LinearMap.CompatibleSMul F F₁ ℝ 𝕜]
    {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {B' : E₁ →ₗ[𝕜] F₁ →ₗ[𝕜] 𝕜} (T : E₁ →ₗ[𝕜] E) (L : F →ₗ[𝕜] F₁)
    (hadj : ∀ x₁ : E₁, ∀ y : F, B' x₁ (L y) = B (T x₁) y) (x₁ : MackeySpace B') :
    MackeySpace.map T L hadj x₁ = toMackeySpace B (T ((toMackeySpace B').symm x₁)) := rfl
end Functoriality

/-- Mackey disks are closed under scalar multiplication by `c : 𝕜`. -/
theorem LinearMap.IsMackeyDisk.smul {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [AddCommMonoid F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {K : Set F} (hK : B.IsMackeyDisk K) (c : 𝕜) : B.IsMackeyDisk (c • K) :=
  image_smul (a := c) (t := K) ▸
    hK.image (T := LinearMap.lsmul 𝕜 E c) (L := LinearMap.lsmul 𝕜 F c) fun x y ↦ by simp
end ScalarDiskAndProperties
end MackeyDisksAndSpace

section CompatibleTopologiesAndMackeyArens

private def WithTopSpace {E : Type*} (_ : TopologicalSpace E) : Type _ := E
section WithTopInstances
variable {R₁ R₂ R E : Type*} (τ : TopologicalSpace E)
private instance [AddGroup E] : AddGroup (WithTopSpace τ) := inferInstanceAs (AddGroup E)

private instance [AddCommGroup E] : AddCommGroup (WithTopSpace τ) :=
  inferInstanceAs (AddCommGroup E)

private instance [SMul R E] : SMul R (WithTopSpace τ) := inferInstanceAs (SMul R E)

private instance [Semiring R] [AddCommGroup E] [Module R E] : Module R (WithTopSpace τ) :=
  inferInstanceAs (Module R E)

private instance [SMul R₁ R₂] [SMul R₁ E] [SMul R₂ E] [IsScalarTower R₁ R₂ E] :
    IsScalarTower R₁ R₂ (WithTopSpace τ) := inferInstanceAs (IsScalarTower R₁ R₂ E)

private instance : TopologicalSpace (WithTopSpace τ) := τ
end WithTopInstances

private lemma topologicalSpace_le_of_nhds_zero {E : Type*} [AddGroup E]
    {t₁ t₂ : TopologicalSpace E} (h₁ : @IsTopologicalAddGroup E t₁ _)
    (h₂ : @IsTopologicalAddGroup E t₂ _) (h0 : @nhds E t₁ 0 ≤ @nhds E t₂ 0) : t₁ ≤ t₂ := by
  have : IsTopologicalAddGroup (WithTopSpace t₁) := h₁
  have : IsTopologicalAddGroup (WithTopSpace t₂) := h₂
  have : ContinuousAdd (WithTopSpace t₂) := h₂.toContinuousAdd
  let f : WithTopSpace t₁ →+ WithTopSpace t₂ := AddMonoidHom.id _
  exact (@continuous_id_iff_le E t₁ t₂).mp (continuous_of_continuousAt_zero f h0)

section CompatibleTopologyDefs
variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [AddCommMonoid F] [Module 𝕜 F]

/-- A topology `τ` on `E` is a locally convex vector topology compatible with `B` if `(E, τ)` is a
locally convex topological vector space over `𝕜` whose `τ`-continuous `𝕜`-linear functionals are
precisely the pairing evaluations `x ↦ B x y` (`y : F`). -/
def LinearMap.IsCompatibleTopology (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (τ : TopologicalSpace E) : Prop :=
  @IsTopologicalAddGroup E τ _ ∧ @ContinuousSMul 𝕜 E _ _ τ ∧ @LocallyConvexSpace ℝ E _ _ _ _ τ ∧
    ∀ φ : E →ₗ[𝕜] 𝕜, @Continuous E 𝕜 τ _ φ ↔ ∃ y : F, ∀ x : E, φ x = B x y

/-- Definitional unfolding of `LinearMap.IsCompatibleTopology`. -/
theorem LinearMap.isCompatibleTopology_def (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (τ : TopologicalSpace E) :
    B.IsCompatibleTopology τ = (@IsTopologicalAddGroup E τ _ ∧ @ContinuousSMul 𝕜 E _ _ τ ∧
      @LocallyConvexSpace ℝ E _ _ _ _ τ ∧
      ∀ φ : E →ₗ[𝕜] 𝕜, @Continuous E 𝕜 τ _ φ ↔ ∃ y : F, ∀ x : E, φ x = B x y) := rfl

/-- Characterization of `LinearMap.IsCompatibleTopology`. -/
@[simp, grind =] theorem LinearMap.isCompatibleTopology_iff {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜}
    {τ : TopologicalSpace E} :
    B.IsCompatibleTopology τ ↔ @IsTopologicalAddGroup E τ _ ∧ @ContinuousSMul 𝕜 E _ _ τ ∧
      @LocallyConvexSpace ℝ E _ _ _ _ τ ∧
      ∀ φ : E →ₗ[𝕜] 𝕜, @Continuous E 𝕜 τ _ φ ↔ ∃ y : F, ∀ x : E, φ x = B x y := Iff.rfl

section Projections
variable {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {τ : TopologicalSpace E}
/-- A compatible topology makes `E` a topological additive group. -/
theorem LinearMap.IsCompatibleTopology.isTopologicalAddGroup (hτ : B.IsCompatibleTopology τ) :
    @IsTopologicalAddGroup E τ _ := hτ.1

/-- A compatible topology makes scalar multiplication by `𝕜` continuous. -/
theorem LinearMap.IsCompatibleTopology.continuousSMul (hτ : B.IsCompatibleTopology τ) :
    @ContinuousSMul 𝕜 E _ _ τ := hτ.2.1

/-- A compatible topology makes `E` a locally convex space over `ℝ`. -/
theorem LinearMap.IsCompatibleTopology.locallyConvexSpace (hτ : B.IsCompatibleTopology τ) :
    @LocallyConvexSpace ℝ E _ _ _ _ τ := hτ.2.2.1

/-- A `𝕜`-linear functional is continuous for a compatible topology iff it is represented by `F`. -/
theorem LinearMap.IsCompatibleTopology.continuous_iff (hτ : B.IsCompatibleTopology τ)
    (φ : E →ₗ[𝕜] 𝕜) : @Continuous E 𝕜 τ _ φ ↔ ∃ y : F, ∀ x : E, φ x = B x y := hτ.2.2.2 φ
end Projections

/-- In any locally convex topology `τ` compatible with `B`, a `𝕜`-linear functional `φ : E →ₗ[𝕜] 𝕜`
is represented by an element of `F` if and only if `ker φ` is `τ`-closed. -/
theorem LinearMap.IsCompatibleTopology.isClosed_ker_iff {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜}
    {τ : TopologicalSpace E} (hτ : B.IsCompatibleTopology τ) (φ : E →ₗ[𝕜] 𝕜) :
    @IsClosed E τ (LinearMap.ker φ : Set E) ↔ ∃ y : F, ∀ x : E, φ x = B x y := by
  have : IsTopologicalAddGroup (WithTopSpace τ) := hτ.isTopologicalAddGroup
  have : ContinuousSMul 𝕜 (WithTopSpace τ) := hτ.continuousSMul
  let φ' : WithTopSpace τ →ₗ[𝕜] 𝕜 := φ
  exact φ'.continuous_iff_isClosed_ker.symm.trans (hτ.continuous_iff φ)
end CompatibleTopologyDefs

section ConvexClosures
/-- If `τ₂` is a locally convex vector topology on `E` over `𝕜` and every `τ₂`-continuous
`𝕜`-linear functional on `E` is `τ₁`-continuous, then `closure[τ₁] S ⊆ closure[τ₂] S` for every
`ℝ`-convex subset `S ⊆ E`. -/
theorem LinearMap.closure_subset_closure_of_dual_le (𝕜 : Type*) [RCLike 𝕜]
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {τ₁ τ₂ : TopologicalSpace E}
    (hadd₂ : @IsTopologicalAddGroup E τ₂ _) (hsmul₂ : @ContinuousSMul 𝕜 E _ _ τ₂)
    (hlc₂ : @LocallyConvexSpace ℝ E _ _ _ _ τ₂)
    (hdual : ∀ φ : E →ₗ[𝕜] 𝕜, @Continuous E 𝕜 τ₂ _ φ → @Continuous E 𝕜 τ₁ _ φ)
    {S : Set E} (hS : Convex ℝ S) : @closure E τ₁ S ⊆ @closure E τ₂ S := by
  have : IsTopologicalAddGroup (WithTopSpace τ₂) := hadd₂
  have : ContinuousSMul 𝕜 (WithTopSpace τ₂) := hsmul₂
  have : LocallyConvexSpace ℝ (WithTopSpace τ₂) := hlc₂
  have : ContinuousSMul ℝ (WithTopSpace τ₂) := IsScalarTower.continuousSMul 𝕜
  let S₁ : Set (WithTopSpace τ₁) := S
  let S₂ : Set (WithTopSpace τ₂) := S
  have hS₂ : Convex ℝ S₂ := hS
  intro x₀ hx₁
  by_contra hx₂
  have hx₂' : (x₀ : WithTopSpace τ₂) ∉ closure S₂ := hx₂
  obtain ⟨f, u, hfu, hux⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) hS₂.closure isClosed_closure hx₂'
  have hf₁ : Continuous (fun x : WithTopSpace τ₁ ↦ f.toLinearMap x) :=
    hdual f.toLinearMap f.continuous
  have hsub₁ : closure S₁ ⊆ {x : WithTopSpace τ₁ | RCLike.re (f.toLinearMap x) ≤ u} :=
    closure_minimal (fun a ha ↦ (hfu a (subset_closure (s := S₂) ha)).le)
      (isClosed_le (RCLike.continuous_re.comp hf₁) continuous_const)
  exact hux.not_ge (hsub₁ (hx₁ : x₀ ∈ closure S₁))

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [AddCommMonoid F] [Module 𝕜 F]

/-- Any two locally convex topologies compatible with `B` assign the exact same topological closure
to every `ℝ`-convex subset `S ⊆ E`. -/
theorem LinearMap.IsCompatibleTopology.closure_eq_of_convex {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜}
    {τ₁ τ₂ : TopologicalSpace E} (hτ₁ : B.IsCompatibleTopology τ₁)
    (hτ₂ : B.IsCompatibleTopology τ₂) {S : Set E} (hS : Convex ℝ S) :
    @closure E τ₁ S = @closure E τ₂ S :=
  Subset.antisymm
    (LinearMap.closure_subset_closure_of_dual_le 𝕜
      hτ₂.isTopologicalAddGroup hτ₂.continuousSMul hτ₂.locallyConvexSpace
      (fun φ hφ ↦ (hτ₁.continuous_iff φ).mpr ((hτ₂.continuous_iff φ).mp hφ)) hS)
    (LinearMap.closure_subset_closure_of_dual_le 𝕜
      hτ₁.isTopologicalAddGroup hτ₁.continuousSMul hτ₁.locallyConvexSpace
      (fun φ hφ ↦ (hτ₂.continuous_iff φ).mpr ((hτ₁.continuous_iff φ).mp hφ)) hS)

/-- Any two locally convex topologies compatible with `B` have the exact same closed `ℝ`-convex
subsets. -/
theorem LinearMap.IsCompatibleTopology.isClosed_iff_of_convex {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜}
    {τ₁ τ₂ : TopologicalSpace E} (hτ₁ : B.IsCompatibleTopology τ₁)
    (hτ₂ : B.IsCompatibleTopology τ₂) {S : Set E} (hS : Convex ℝ S) :
    @IsClosed E τ₁ S ↔ @IsClosed E τ₂ S := by
  rw [← @closure_eq_iff_isClosed E τ₁ S, ← @closure_eq_iff_isClosed E τ₂ S,
    hτ₁.closure_eq_of_convex hτ₂ hS]
end ConvexClosures

section MackeyArens

section BipolarAndDual
variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]

/-- **Algebraic Bipolar Representation on Mackey Disks**: if `K ⊆ F` is a Mackey disk for `B` and
`φ : E →ₗ[𝕜] 𝕜` satisfies `‖φ x‖ ≤ 1` whenever `B.mackeySeminorm K hK x ≤ 1`, then `φ` is
represented by an element `y ∈ K`. -/
theorem LinearMap.IsMackeyDisk.exists_mem_forall_apply_eq {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {K : Set F}
    (hK : B.IsMackeyDisk K) {φ : E →ₗ[𝕜] 𝕜}
    (hφ : ∀ x : E, B.mackeySeminorm K hK x ≤ 1 → ‖φ x‖ ≤ 1) : ∃ y ∈ K, ∀ x : E, φ x = B x y := by
  let P : (E →ₗ[𝕜] 𝕜) →ₗ[𝕜] E →ₗ[𝕜] 𝕜 := (LinearMap.applyₗ (R := 𝕜) (M := E) (M₂ := 𝕜)).flip
  have : T2Space (WeakBilin P) :=
    (LinearMap.IsWeak.isEmbedding (B := WeakBilin.pairing P) fun _ _ h ↦
      LinearMap.ext fun x ↦ congr($h x)).t2Space
  let J : WeakBilin B.flip →ₗ[𝕜] WeakBilin P :=
    LinearMap.comp (WeakBilin.linearEquiv P 𝕜).symm.toLinearMap
      (LinearMap.comp B.flip (WeakBilin.linearEquiv B.flip 𝕜).toLinearMap)
  have hJ_cont : Continuous J :=
    WeakBilin.continuous_of_continuous_eval P fun x ↦
      LinearMap.IsWeak.continuous_eval (WeakBilin.pairing B.flip) x
  let JK : Set (WeakBilin P) := J '' ((WeakBilin.linearEquiv B.flip 𝕜).symm '' K)
  have hJK_abs : AbsConvex 𝕜 JK :=
    ⟨by rintro c hc _ ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
        exact ⟨_, ⟨c • y, hK.balanced c hc (smul_mem_smul_set hy), rfl⟩, J.map_smul c _⟩,
      convex_RCLike_iff_convex_real.mpr <|
        (hK.convex.linear_image (WeakBilin.linearEquiv B.flip ℝ).symm.toLinearMap).linear_image
          (J.restrictScalars ℝ)⟩
  by_contra hnot
  have hmem : (WeakBilin.linearEquiv P 𝕜).symm φ ∉ closure JK := by
    rw [(hK.isCompact.image hJ_cont).isClosed.closure_eq]
    rintro ⟨_, ⟨y, hy, rfl⟩, hEq⟩
    exact hnot ⟨y, hy, fun x ↦
      (DFunLike.congr_fun
        (congr_arg (WeakBilin.linearEquiv P 𝕜) hEq : (B.flip y : E →ₗ[𝕜] 𝕜) = φ) x).symm⟩
  have hJK_ne : JK.Nonempty := (hK.nonempty.image _).image J
  obtain ⟨f, hf_pol, hf_gt⟩ := hJK_abs.exists_mem_polar_norm_apply_gt_one hJK_ne hmem
  obtain ⟨x₀, rfl⟩ := LinearMap.IsCompatibleDual.toStrongDual_surjective (WeakBilin.pairing P) f
  have hpK : B.mackeySeminorm K hK x₀ ≤ 1 := (B.mackeySeminorm_le_iff hK).mpr fun y hy ↦
    hf_pol _ (mem_image_of_mem J (mem_image_of_mem _ hy))
  exact hf_gt.not_ge (hφ x₀ hpK)

/-- **Topological Dual of the Mackey Space**: every continuous linear functional on `MackeySpace B`
is of the form `x ↦ B x y` for some `y : F`, so `mackeyEval B` is surjective. -/
theorem mackeyEval_surjective (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) : Function.Surjective (mackeyEval B) := by
  intro ψ
  obtain ⟨s, C, hC_ne, hle⟩ := Seminorm.bound_of_continuous (MackeySpace.withSeminorms B)
    ((normSeminorm 𝕜 𝕜).comp ψ.toLinearMap) ψ.continuous.norm
  have hC_pos : 0 < (C : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC_ne)
  obtain ⟨K₀, hK₀, hsub⟩ := B.exists_isMackeyDisk_superset_finset s
  have hK : B.IsMackeyDisk (((C : ℝ) : 𝕜) • K₀) := hK₀.smul ((C : ℝ) : 𝕜)
  let φ : E →ₗ[𝕜] 𝕜 := LinearMap.comp ψ.toLinearMap (toMackeySpace B).toLinearMap
  have hφ : ∀ x : E, B.mackeySeminorm _ hK x ≤ 1 → ‖φ x‖ ≤ 1 := fun x hx ↦ by
    have hsup_le : (Finset.sup s (MackeySpace.seminormFamily B)) (toMackeySpace B x) ≤
        B.mackeySeminorm K₀ hK₀ x :=
      (Finset.sup_le fun J hJ _ ↦ (B.mackeySeminorm_le_iff J.property).mpr fun y hy ↦
        B.norm_apply_le_mackeySeminorm hK₀ _ (hsub J hJ hy) :
        Finset.sup s (MackeySpace.seminormFamily B) ≤
          (B.mackeySeminorm K₀ hK₀).comp (toMackeySpace B).symm.toLinearMap) (toMackeySpace B x)
    have hmul : B.mackeySeminorm K₀ hK₀ x ≤ (C : ℝ)⁻¹ :=
      (B.mackeySeminorm_le_iff hK₀).mpr fun y hy ↦ by
        have hbd := (B.mackeySeminorm_le_iff hK).mp hx _ (smul_mem_smul_set hy)
        rw [map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hC_pos] at hbd
        exact (le_inv_mul_iff₀ hC_pos).mpr hbd |>.trans_eq (mul_one _)
    exact (hle (toMackeySpace B x)).trans <|
      (mul_le_mul_of_nonneg_left (hsup_le.trans hmul) hC_pos.le).trans_eq
        (mul_inv_cancel₀ hC_pos.ne')
  obtain ⟨y, _, hy⟩ := hK.exists_mem_forall_apply_eq hφ
  exact ⟨y, ContinuousLinearMap.ext fun z ↦ (hy ((toMackeySpace B).symm z)).symm⟩
end BipolarAndDual

section SeparatingRightDual
variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]

/-- When `B` is right-separating (`∀ y, (∀ x, B x y = 0) → y = 0`), `mackeyEval B` is injective. -/
theorem mackeyEval_injective_of_separatingRight {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜}
    (hsep : ∀ y : F, (∀ x : E, B x y = 0) → y = 0) : Function.Injective (mackeyEval B) :=
  (injective_iff_map_eq_zero _).mpr fun y hy ↦ hsep y fun x ↦
    DFunLike.congr_fun hy (toMackeySpace B x)

/-- When `B` is right-separating, `mackeyEval B` upgrades to a `𝕜`-linear isomorphism
`F ≃ₗ[𝕜] StrongDual 𝕜 (MackeySpace B)`. -/
def LinearMap.mackeyDualEquiv (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    (hsep : ∀ y : F, (∀ x : E, B x y = 0) → y = 0) : F ≃ₗ[𝕜] StrongDual 𝕜 (MackeySpace B) :=
  LinearEquiv.ofBijective (mackeyEval B)
    ⟨mackeyEval_injective_of_separatingRight hsep, mackeyEval_surjective B⟩

/-- Evaluation of `B.mackeyDualEquiv hsep` coincides with `mackeyEval B`. -/
@[simp, grind =] theorem LinearMap.mackeyDualEquiv_apply (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    (hsep : ∀ y : F, (∀ x : E, B x y = 0) → y = 0) (y : F) :
    B.mackeyDualEquiv hsep y = mackeyEval B y := rfl

/-- Applying `mackeyEval B` to the inverse `(B.mackeyDualEquiv hsep).symm ψ` recovers `ψ`. -/
@[simp, grind =] theorem LinearMap.mackeyEval_mackeyDualEquiv_symm (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    (hsep : ∀ y : F, (∀ x : E, B x y = 0) → y = 0) (ψ : StrongDual 𝕜 (MackeySpace B)) :
    mackeyEval B ((B.mackeyDualEquiv hsep).symm ψ) = ψ :=
  (B.mackeyDualEquiv hsep).apply_symm_apply ψ
end SeparatingRightDual

section MackeyArensCharacterization

private lemma isMackeyDisk_polar_of_compatible
    {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [AddCommMonoid F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    (hcompat : ∀ φ : E →ₗ[𝕜] 𝕜, Continuous φ ↔ ∃ y : F, ∀ x : E, φ x = B x y)
    {V : Set E} (hV : V ∈ 𝓝 (0 : E)) : B.IsMackeyDisk (B.polar V) := by
  refine ⟨B.zero_mem_polar V, (LinearMap.absConvex_polar V).1,
    (LinearMap.absConvex_polar V).2.lift ℝ, ?_⟩
  let g : WeakBilin B.flip → (E → 𝕜) := fun y x ↦ B.flip y x
  let S : Set (E → 𝕜) := range (DFunLike.coe : (E →ₗ[𝕜] 𝕜) → E → 𝕜) ∩
    ⋂ v ∈ V, {f : E → 𝕜 | ‖f v‖ ≤ 1}
  have hpre : g ⁻¹' S = (WeakBilin.linearEquiv B.flip 𝕜).symm '' B.polar V := by
    ext y; exact ⟨fun hy ↦ ⟨WeakBilin.linearEquiv B.flip 𝕜 y, mem_iInter₂.mp hy.2, rfl⟩,
      by rintro ⟨z, hz, rfl⟩; exact ⟨⟨B.flip z, rfl⟩, mem_iInter₂.mpr hz⟩⟩
  have hsub : S ⊆ range g := by
    rintro _ ⟨⟨φ, rfl⟩, hbd⟩
    obtain ⟨y, hy⟩ := (hcompat φ).mp
      (φ.clmOfExistsBoundedImage ⟨V, hV,
        (NormedSpace.image_isVonNBounded_iff 𝕜).mpr ⟨1, mem_iInter₂.mp hbd⟩⟩).continuous
    exact ⟨(WeakBilin.linearEquiv B.flip 𝕜).symm y, funext fun x ↦ (hy x).symm⟩
  have hclosed : IsClosed S := (LinearMap.isClosed_range_coe E 𝕜 (RingHom.id 𝕜)).inter
    (isClosed_biInter fun v _ ↦ isClosed_le (continuous_apply v).norm continuous_const)
  choose c hc_mem hc_ne using fun x : E ↦
    (((absorbent_nhds_zero (𝕜 := 𝕜) hV).eventually_nhdsNE_zero x).and self_mem_nhdsWithin).exists
  refine hpre ▸ (⟨rfl⟩ : IsInducing g).isCompact_preimage'
    ((isCompact_univ_pi fun x : E ↦ isCompact_closedBall (0 : 𝕜) ‖c x‖⁻¹).of_isClosed_subset
      hclosed ?_) hsub
  rintro _ ⟨⟨φ, rfl⟩, hb⟩ x _
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcx : ‖c x‖ * ‖φ x‖ ≤ 1 := by
    rw [← norm_smul, ← φ.map_smul]; exact mem_iInter₂.mp hb _ (hc_mem x)
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr (hc_ne x))).mpr hcx |>.trans_eq (mul_one _)

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]

/-- The Mackey topology `μ(E, F; B)` is compatible with the bilinear pairing `B`. -/
theorem LinearMap.isCompatibleTopology_mackeyTopology (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) :
    B.IsCompatibleTopology B.mackeyTopology := by
  refine ⟨MackeySpace.instIsTopologicalAddGroup B, MackeySpace.instContinuousSMul B,
    MackeySpace.instLocallyConvexSpace B, fun φ ↦ ⟨fun hφ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩⟩
  · obtain ⟨y, hy⟩ := mackeyEval_surjective B
      { toLinearMap := LinearMap.comp φ (toMackeySpace B).symm.toLinearMap, cont := hφ }
    exact ⟨y, fun x ↦ (DFunLike.congr_fun hy (toMackeySpace B x)).symm⟩
  · exact (funext hy : (φ : E → 𝕜) = fun x ↦ mackeyEval B y (toMackeySpace B x)) ▸
      (mackeyEval B y).continuous

/-- For any compatible locally convex topology `τ` and any `ℝ`-convex set `S ⊆ E`, the `τ`-closure
of `S` coincides with its closure in `MackeySpace B`. -/
theorem LinearMap.IsCompatibleTopology.closure_eq_mackeySpace_of_convex {B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜}
    {τ : TopologicalSpace E} (hτ : B.IsCompatibleTopology τ) {S : Set E} (hS : Convex ℝ S) :
    @closure E τ S = toMackeySpace B ⁻¹' closure (toMackeySpace B '' S) := by
  refine (hτ.closure_eq_of_convex B.isCompatibleTopology_mackeyTopology hS).trans ?_
  change @closure E B.mackeyTopology S = _root_.id ⁻¹' @closure E B.mackeyTopology (_root_.id '' S)
  rw [image_id, preimage_id]

/-- **The Mackey–Arens Theorem**: a locally convex vector topology `τ` on `E` over `𝕜` has
continuous dual `{x ↦ B x y : y ∈ F}` if and only if `μ(E, F; B)` is finer than `τ` and `τ` is
finer than `σ(E, F; B)`. -/
theorem LinearMap.forall_continuous_iff_mackeyTopology_le_and_le_weakBilin
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) {τ : TopologicalSpace E}
    (hadd : @IsTopologicalAddGroup E τ _) (hsmul : @ContinuousSMul 𝕜 E _ _ τ)
    (hlc : @LocallyConvexSpace ℝ E _ _ _ _ τ) :
    (∀ φ : E →ₗ[𝕜] 𝕜, @Continuous E 𝕜 τ _ φ ↔ ∃ y : F, ∀ x : E, φ x = B x y) ↔
      B.mackeyTopology ≤ τ ∧ τ ≤ (WeakBilin.instTopologicalSpace B : TopologicalSpace E) := by
  constructor
  · intro hcompat
    refine ⟨topologicalSpace_le_of_nhds_zero (MackeySpace.instIsTopologicalAddGroup B) hadd
      fun U hU ↦ ?_, ?_⟩
    · have : IsTopologicalAddGroup (WithTopSpace τ) := hadd
      have : ContinuousSMul 𝕜 (WithTopSpace τ) := hsmul
      have : LocallyConvexSpace ℝ (WithTopSpace τ) := hlc
      have : ContinuousSMul ℝ (WithTopSpace τ) := IsScalarTower.continuousSMul 𝕜
      have : LocallyConvexSpace 𝕜 (WithTopSpace τ) :=
        (locallyConvexSpace_iff_exists_convex_subset 𝕜 (WithTopSpace τ)).mpr fun x W hW ↦
          let ⟨S, hS, hSc, hSW⟩ :=
            (locallyConvexSpace_iff_exists_convex_subset ℝ (WithTopSpace τ)).mp hlc x W hW
          ⟨S, hS, convex_RCLike_iff_convex_real.mpr hSc, hSW⟩
      let Bτ : WithTopSpace τ →ₗ[𝕜] F →ₗ[𝕜] 𝕜 := B
      have hcompat' : ∀ φ : WithTopSpace τ →ₗ[𝕜] 𝕜,
          Continuous φ ↔ ∃ y : F, ∀ x : WithTopSpace τ, φ x = Bτ x y := hcompat
      obtain ⟨V, ⟨hV_nhds, hV_closed, hV_abs⟩, hV_sub⟩ :=
        (nhds_hasBasis_absConvex_closed 𝕜 (WithTopSpace τ)).mem_iff.mp hU
      have hK : B.IsMackeyDisk (Bτ.polar V) := isMackeyDisk_polar_of_compatible Bτ hcompat' hV_nhds
      refine Filter.mem_of_superset (Seminorm.ball_mem_nhds
        ((MackeySpace.withSeminorms B).continuous_seminorm ⟨Bτ.polar V, hK⟩) zero_lt_one)
        (Subset.trans (fun z hz ↦ ?_) hV_sub)
      rw [Seminorm.mem_ball_zero, MackeySpace.seminormFamily_apply] at hz
      by_contra hzV
      have hz_cl : ((toMackeySpace B).symm z : WithTopSpace τ) ∉ closure V :=
        hV_closed.closure_eq.symm ▸ hzV
      obtain ⟨f₀, hf₀_pol, hf₀_gt⟩ :=
        hV_abs.exists_mem_polar_norm_apply_gt_one ⟨0, mem_of_mem_nhds hV_nhds⟩ hz_cl
      obtain ⟨y₀, hy₀⟩ := (hcompat' f₀.toLinearMap).mp f₀.continuous
      have hy₀_mem : y₀ ∈ Bτ.polar V := fun v hv ↦ (hy₀ v) ▸ hf₀_pol v hv
      have hyz : f₀.toLinearMap ((toMackeySpace B).symm z) = B ((toMackeySpace B).symm z) y₀ :=
        hy₀ ((toMackeySpace B).symm z)
      exact ((hyz ▸ hf₀_gt).trans_le
        (B.norm_apply_le_mackeySeminorm hK ((toMackeySpace B).symm z) hy₀_mem)).not_gt hz
    · exact (@continuous_id_iff_le E τ (WeakBilin.instTopologicalSpace B)).mp
        (WeakBilin.continuous_of_continuous_eval B fun y ↦
          (hcompat (B.flip y)).mpr ⟨y, fun _ ↦ rfl⟩ :
          Continuous fun x : WithTopSpace τ ↦ (WeakBilin.linearEquiv B 𝕜).symm x)
  · rintro ⟨hμ_le, h_le_σ⟩ φ
    refine ⟨fun hφ ↦ (B.isCompatibleTopology_mackeyTopology.continuous_iff φ).mp ?_,
      fun ⟨y, hy⟩ ↦ ?_⟩
    · rw [continuous_def] at hφ ⊢; exact fun U hU ↦ hμ_le _ (hφ U hU)
    · have hφ_σ : Continuous (fun x : WeakBilin B ↦ φ (WeakBilin.linearEquiv B 𝕜 x)) :=
        (funext hy : (fun x : WeakBilin B ↦ φ (WeakBilin.linearEquiv B 𝕜 x)) = fun x ↦ B x y) ▸
          LinearMap.IsWeak.continuous_eval (WeakBilin.pairing B) y
      rw [continuous_def]; exact fun U hU ↦ h_le_σ _ (hφ_σ.isOpen_preimage U hU)

/-- Bundled compatibility reformulation of the Mackey–Arens theorem for `B.IsCompatibleTopology`. -/
theorem LinearMap.isCompatibleTopology_iff_mackeyTopology_le_and_le_weakBilin
    (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (τ : TopologicalSpace E) :
    B.IsCompatibleTopology τ ↔ @IsTopologicalAddGroup E τ _ ∧ @ContinuousSMul 𝕜 E _ _ τ ∧
      @LocallyConvexSpace ℝ E _ _ _ _ τ ∧
      B.mackeyTopology ≤ τ ∧ τ ≤ (WeakBilin.instTopologicalSpace B : TopologicalSpace E) := by
  rw [LinearMap.isCompatibleTopology_iff]
  exact and_congr_right fun hadd ↦ and_congr_right fun hsmul ↦ and_congr_right fun hlc ↦
    B.forall_continuous_iff_mackeyTopology_le_and_le_weakBilin hadd hsmul hlc
end MackeyArensCharacterization

section BanachDualSubmoduleAndWitnesses

section BidualSubmodule
variable {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Canonical bilinear pairing `B_G(x*, g) = g(x*)` between `StrongDual 𝕜 X` and a `𝕜`-submodule
`G ≤ StrongDual 𝕜 (StrongDual 𝕜 X)` of the strong bidual. -/
def bidualSubmodulePairing (G : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X))) :
    StrongDual 𝕜 X →ₗ[𝕜] G →ₗ[𝕜] 𝕜 where
  toFun φ := { toFun := fun g ↦ g.val φ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Evaluation of `bidualSubmodulePairing G` on `φ` and `g`. -/
@[simp, grind =] theorem bidualSubmodulePairing_apply
    (G : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X))) (φ : StrongDual 𝕜 X) (g : G) :
    bidualSubmodulePairing G φ g = g.val φ := rfl

private lemma exists_norm_bound_of_isMackeyDisk_bidual
    (G : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X))) {K : Set G}
    (hK : (bidualSubmodulePairing G).IsMackeyDisk K) :
    ∃ M : ℝ≥0, ∀ g ∈ K, ‖(g : StrongDual 𝕜 (StrongDual 𝕜 X))‖ ≤ M := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun g : K ↦ (g.val : StrongDual 𝕜 (StrongDual 𝕜 X)))
    fun φ ↦ ⟨(bidualSubmodulePairing G).mackeySeminorm K hK φ, fun g ↦
      (bidualSubmodulePairing G).norm_apply_le_mackeySeminorm hK φ g.property⟩
  exact ⟨⟨max C 0, le_max_right C 0⟩, fun g hg ↦ (hC ⟨g, hg⟩).trans (le_max_left C 0)⟩

/-- For every submodule `G` of `StrongDual 𝕜 (StrongDual 𝕜 X)`, the operator-norm topology on
`StrongDual 𝕜 X` is finer than `μ(X*, G; B_G)`. -/
theorem bidualSubmodulePairing_norm_le_mackeyTopology
    (G : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X))) :
    (inferInstance : TopologicalSpace (StrongDual 𝕜 X)) ≤
      (bidualSubmodulePairing G).mackeyTopology := by
  refine (@continuous_id_iff_le (StrongDual 𝕜 X) inferInstance
    (bidualSubmodulePairing G).mackeyTopology).mp <|
    WithSeminorms.continuous_normedSpace_dom (StrongDual 𝕜 X)
      (MackeySpace.withSeminorms (bidualSubmodulePairing G))
      (toMackeySpace (bidualSubmodulePairing G)).toLinearMap fun K ↦ ?_
  obtain ⟨M, hM⟩ := exists_norm_bound_of_isMackeyDisk_bidual G K.property
  exact ⟨M, fun φ ↦ ((bidualSubmodulePairing G).mackeySeminorm_le_iff K.property).mpr fun g hg ↦
    (g.val.le_opNorm φ).trans (mul_le_mul_of_nonneg_right (hM g hg) (norm_nonneg φ))⟩

/-- When `G = ⊤` is the full strong bidual `StrongDual 𝕜 (StrongDual 𝕜 X)`, the Mackey topology
`μ(X*, X**; B_⊤)` coincides with the operator-norm topology on `StrongDual 𝕜 X`. -/
theorem bidualSubmodulePairing_mackeyTopology_top :
    (bidualSubmodulePairing (⊤ : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)))).mackeyTopology =
      (inferInstance : TopologicalSpace (StrongDual 𝕜 X)) := by
  let G : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X)) := ⊤
  refine le_antisymm ?_ (bidualSubmodulePairing_norm_le_mackeyTopology G)
  let B₁ : Set G := (bidualSubmodulePairing G).polar (Metric.closedBall 0 1)
  have hB₁ : (bidualSubmodulePairing G).IsMackeyDisk B₁ := by
    refine ⟨(bidualSubmodulePairing G).zero_mem_polar _, (LinearMap.absConvex_polar _).1,
      (LinearMap.absConvex_polar _).2.lift ℝ, ?_⟩
    let j : WeakDual 𝕜 (StrongDual 𝕜 X) → WeakBilin (bidualSubmodulePairing G).flip :=
      fun Ψ ↦ (WeakBilin.linearEquiv _ 𝕜).symm ⟨WeakDual.toStrongDual Ψ, Submodule.mem_top⟩
    have himg : j '' WeakDual.polar 𝕜 (Metric.closedBall 0 1) =
        (WeakBilin.linearEquiv (bidualSubmodulePairing G).flip 𝕜).symm '' B₁ := by
      ext y; exact ⟨by rintro ⟨Ψ, hΨ, rfl⟩; exact ⟨⟨_, Submodule.mem_top⟩, hΨ, rfl⟩,
        by rintro ⟨⟨Φ, _⟩, hΦ, rfl⟩; exact ⟨StrongDual.toWeakDual Φ, hΦ, rfl⟩⟩
    exact himg ▸ (WeakDual.isCompact_polar 𝕜 (Metric.closedBall_mem_nhds 0 one_pos)).image
      (WeakBilin.continuous_of_continuous_eval _ fun φ ↦ WeakDual.continuous_eval continuous_id φ)
  refine (@continuous_id_iff_le (StrongDual 𝕜 X) (bidualSubmodulePairing G).mackeyTopology
    inferInstance).mp <|
    WithSeminorms.continuous_normedSpace_rng (StrongDual 𝕜 X)
      (MackeySpace.withSeminorms (bidualSubmodulePairing G))
      (toMackeySpace (bidualSubmodulePairing G)).symm.toLinearMap ⟨{⟨B₁, hB₁⟩}, 1, fun φ ↦ ?_⟩
  obtain ⟨Φ, hΦ_norm, hΦ_eq⟩ :=
    exists_dual_vector'' 𝕜 ((toMackeySpace (bidualSubmodulePairing G)).symm φ)
  have hΦ_mem : (⟨Φ, Submodule.mem_top⟩ : G) ∈ B₁ := fun ψ hψ ↦
    (Φ.le_opNorm ψ).trans ((mul_le_mul hΦ_norm (mem_closedBall_zero_iff.mp hψ)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hval : ‖Φ ((toMackeySpace (bidualSubmodulePairing G)).symm φ)‖ =
      ‖(toMackeySpace (bidualSubmodulePairing G)).symm φ‖ := by
    rw [hΦ_eq, RCLike.norm_ofReal, abs_norm]
  simpa [← hval] using (bidualSubmodulePairing G).norm_apply_le_mackeySeminorm hB₁ _ hΦ_mem

/-- Whenever `G ≠ ⊤` is a proper submodule of `StrongDual 𝕜 (StrongDual 𝕜 X)`, the Mackey topology
`μ(X*, G; B_G)` is strictly coarser than the operator-norm topology on `StrongDual 𝕜 X`. -/
theorem bidualSubmodulePairing_norm_lt_mackeyTopology
    {G : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X))} (hG : G ≠ ⊤) :
    (inferInstance : TopologicalSpace (StrongDual 𝕜 X)) <
      (bidualSubmodulePairing G).mackeyTopology := by
  refine lt_of_le_of_ne (bidualSubmodulePairing_norm_le_mackeyTopology G) fun hEq ↦ hG ?_
  rw [Submodule.eq_top_iff']; intro Φ
  have hker_mackey : @IsClosed (StrongDual 𝕜 X) (bidualSubmodulePairing G).mackeyTopology
      (LinearMap.ker Φ.toLinearMap : Set (StrongDual 𝕜 X)) :=
    hEq ▸ Φ.toLinearMap.continuous_iff_isClosed_ker.mp Φ.continuous
  obtain ⟨g, hg⟩ := ((bidualSubmodulePairing G).isCompatibleTopology_mackeyTopology.isClosed_ker_iff
    Φ.toLinearMap).mp hker_mackey
  exact (ContinuousLinearMap.ext hg : Φ = g.val) ▸ g.property
end BidualSubmodule

section EuclideanWitnesses
/-- Positive and negative `IsMackeyDisk` witnesses on `EuclideanSpace ℝ (Fin 2)` paired with its
strong dual: `mackeyScalarDisk ℝ e₀` is a nontrivial Mackey disk, whereas `{e₀}` and `Set.univ`
fail to be Mackey disks. -/
theorem euclideanFinTwo_mackeyDisk_witnesses :
    let F := EuclideanSpace ℝ (Fin 2)
    let B := topDualPairing ℝ F
    Nontrivial F ∧ (∃ K : Set F, K ≠ {0} ∧ B.IsMackeyDisk K) ∧
      (∃ K : Set F, K.Nonempty ∧ ¬ B.IsMackeyDisk K) ∧ ¬ B.IsMackeyDisk (Set.univ : Set F) := by
  intro F B
  let e₀ : F := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (he₀_norm.symm ▸ one_ne_zero)
  refine ⟨⟨e₀, 0, he₀_ne⟩, ⟨mackeyScalarDisk ℝ e₀, fun hEq ↦ he₀_ne
      (mem_singleton_iff.mp (hEq ▸ self_mem_mackeyScalarDisk ℝ e₀)),
      B.isMackeyDisk_mackeyScalarDisk e₀⟩,
    ⟨{e₀}, singleton_nonempty e₀, fun hK ↦ he₀_ne (mem_singleton_iff.mp hK.zero_mem).symm⟩,
    fun huniv ↦ ?_⟩
  obtain ⟨φ, _, hφ⟩ := exists_dual_vector ℝ e₀ (he₀_norm.symm ▸ one_ne_zero)
  obtain ⟨M, hM⟩ := huniv.bddAbove_image_norm φ
  have hy : ‖φ ((max M 0 + 1) • e₀)‖ ≤ M := hM (mem_image_of_mem _ (mem_univ _))
  rw [map_smul, show φ e₀ = 1 by simpa [he₀_norm] using hφ, smul_eq_mul, mul_one,
    Real.norm_of_nonneg (by positivity)] at hy
  linarith [le_max_left M 0]

/-- Separation witnesses on `StrongDual ℝ (EuclideanSpace ℝ (Fin 2))` for `bidualSubmodulePairing`:
the full bidual `⊤` recovers the operator-norm topology, whereas the zero submodule `⊥` yields a
strictly coarser Mackey topology. -/
theorem euclideanFinTwo_bidual_mackeyTopology_witnesses :
    let X := EuclideanSpace ℝ (Fin 2)
    Nontrivial (StrongDual ℝ X) ∧
      (bidualSubmodulePairing (⊤ : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X)))).mackeyTopology =
        (inferInstance : TopologicalSpace (StrongDual ℝ X)) ∧
      (inferInstance : TopologicalSpace (StrongDual ℝ X)) <
        (bidualSubmodulePairing
          (⊥ : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X)))).mackeyTopology := by
  intro X
  let e₀ : X := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  obtain ⟨φ, _, hφ⟩ := exists_dual_vector ℝ e₀ (he₀_norm.symm ▸ one_ne_zero)
  have hφ1 : φ e₀ = 1 := by simpa [he₀_norm] using hφ
  have hbot : (⊥ : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X))) ≠ ⊤ := fun h ↦
    one_ne_zero <| hφ1.symm.trans <| DFunLike.congr_fun
      ((Submodule.mem_bot _).mp (h ▸ Submodule.mem_top : ContinuousLinearMap.apply ℝ ℝ e₀ ∈ ⊥)) φ
  exact ⟨⟨φ, 0, fun h ↦ one_ne_zero (hφ1.symm.trans (by rw [h]; rfl))⟩,
    bidualSubmodulePairing_mackeyTopology_top, bidualSubmodulePairing_norm_lt_mackeyTopology hbot⟩

/-- Non-vacuity witness: `MackeySpace` for the canonical pairing on `EuclideanSpace ℝ (Fin 2)` is
nontrivial. -/
theorem nontrivial_mackeySpace_euclideanSpace_fin_two :
    Nontrivial (MackeySpace (topDualPairing ℝ (EuclideanSpace ℝ (Fin 2))).flip) :=
  inferInstance
end EuclideanWitnesses
end BanachDualSubmoduleAndWitnesses
end MackeyArens
end CompatibleTopologiesAndMackeyArens
end
