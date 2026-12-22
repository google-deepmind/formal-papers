module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Saks Spaces and Wiweger's Mixed Topology

For a Banach space `(X, ‖·‖)` over `𝕜` (`[RCLike 𝕜]`) equipped with a coarser Hausdorff locally
convex topology `τ`, we formalize norming seminorm systems, Cooper's Hahn–Banach criterion for Saks
spaces, `SaksSpace 𝕜 X`, Wiweger's mixed topology `γ[‖·‖, τ]`, its universal property, seminorm,
boundedness, sequential, idempotence, and strong-dual characterizations, and the `ℓ^∞` benchmark.
Under Mathlib's `TopologicalSpace X` order, `t₁ ≤ t₂` means `t₁` is **finer** than `t₂`, so
`(UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤ S.mixedTopology ≤ S.coarseTopology`. All
results are proved under standard Lean axioms.

## Main declarations

* `LocallyConvex.WithLinTop`, `LocallyConvex.toWithLinTop`, `LocallyConvex.IsHausdorffLCS`.
* `LocallyConvex.IsSeminormSystem`, `LocallyConvex.IsNormingSeminormSystem`,
  `LocallyConvex.isClosed_closedBall_iff_norm_eq_sSup_strongDual`,
  `LocallyConvex.exists_isNormingSeminormSystem_iff_isClosed_closedBall`,
  `LocallyConvex.SaksSpace`, `LocallyConvex.SaksSpace.canonicalSeminorms`.
* `LocallyConvex.wiwegerSet`, `LocallyConvex.mixedSeminorms`, `LocallyConvex.mixedTopology`,
  `LocallyConvex.hasBasis_nhds_zero_mixedTopology_wiwegerSet`.
* `LocallyConvex.SaksSpace.mixedTopology`, `LocallyConvex.SaksSpace.Mixed`,
  `LocallyConvex.SaksSpace.induced_mixedTopology_eq_coarse_of_isBounded`,
  `LocallyConvex.SaksSpace.mixedTopology_le_of_eq_on_bounded`,
  `LocallyConvex.SaksSpace.continuous_seminorm_mixedTopology_iff_continuousAt_zero_closedBall`,
  `LocallyConvex.SaksSpace.continuous_seminorm_mixedTopology_iff_forall_le`,
  `LocallyConvex.SaksSpace.isVonNBounded_mixed_iff_isBounded`,
  `LocallyConvex.SaksSpace.tendsto_mixedTopology_iff`, `LocallyConvex.SaksSpace.toMixedSaks`,
  `LocallyConvex.SaksSpace.mixedDualToNormDual`, `LocallyConvex.SaksSpace.coarseDualToNormDual`,
  `LocallyConvex.SaksSpace.isUniformEmbedding_mixedDualToNormDual`,
  `LocallyConvex.SaksSpace.range_mixedDualToNormDual_eq_closure`,
  `LocallyConvex.lpPointwiseSaks`, `LocallyConvex.lpPointwiseSaks_strict_sandwich`.

## References

* Karsten Kruse, Christian Seifert, *A note on the Lumer--Phillips theorem for bi-continuous
  semigroups*, arXiv:2206.00887 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Filter Set Topology
open scoped ComplexOrder ENNReal NNReal Pointwise Uniformity
namespace LocallyConvex
universe u v

/-! ### 1. Type synonym `WithLinTop` and Hausdorff locally convex topologies -/

section WithLinTop
/-- Type synonym endowing `X` with an explicit topology `υ : TopologicalSpace X`. -/
@[expose, nolint unusedArguments] def WithLinTop {X : Type v} (_ : TopologicalSpace X) : Type v := X
namespace WithLinTop
variable {X : Type v} (υ : TopologicalSpace X)
/-- Additive commutative monoid structure on `WithLinTop υ`. -/
instance instAddCommMonoid [AddCommMonoid X] : AddCommMonoid (WithLinTop υ) :=
  inferInstanceAs (AddCommMonoid X)

/-- Additive commutative group structure on `WithLinTop υ`. -/
instance instAddCommGroup [AddCommGroup X] : AddCommGroup (WithLinTop υ) :=
  inferInstanceAs (AddCommGroup X)

/-- Scalar action on `WithLinTop υ`. -/
instance instSMul {𝕝 : Type*} [SMul 𝕝 X] : SMul 𝕝 (WithLinTop υ) := inferInstanceAs (SMul 𝕝 X)

/-- Module structure on `WithLinTop υ`. -/
instance instModule {𝕝 : Type*} [Semiring 𝕝] [AddCommMonoid X] [Module 𝕝 X] :
    Module 𝕝 (WithLinTop υ) := inferInstanceAs (Module 𝕝 X)

instance instIsScalarTower {𝕝₁ 𝕝₂ : Type*} [SMul 𝕝₁ 𝕝₂] [SMul 𝕝₁ X] [SMul 𝕝₂ X]
    [IsScalarTower 𝕝₁ 𝕝₂ X] : IsScalarTower 𝕝₁ 𝕝₂ (WithLinTop υ) :=
  inferInstanceAs (IsScalarTower 𝕝₁ 𝕝₂ X)

instance instNontrivial [Nontrivial X] : Nontrivial (WithLinTop υ) := inferInstanceAs (Nontrivial X)

/-- Topology `υ` installed on `WithLinTop υ`. -/
instance instTopologicalSpace : TopologicalSpace (WithLinTop υ) := υ

/-- Canonical additive-group uniformity on `WithLinTop υ`, with topology definitionally `υ`. -/
instance instUniformSpace [AddCommGroup X] [h : IsTopologicalAddGroup (WithLinTop υ)] :
    UniformSpace (WithLinTop υ) := @IsTopologicalAddGroup.rightUniformSpace (WithLinTop υ) _ υ h

instance instIsUniformAddGroup [AddCommGroup X] [h : IsTopologicalAddGroup (WithLinTop υ)] :
    IsUniformAddGroup (WithLinTop υ) := @isUniformAddGroup_of_addCommGroup (WithLinTop υ) _ υ h

theorem toTopologicalSpace_uniformSpace [AddCommGroup X] [IsTopologicalAddGroup (WithLinTop υ)] :
    (inferInstance : UniformSpace (WithLinTop υ)).toTopologicalSpace =
      (inferInstance : TopologicalSpace (WithLinTop υ)) := rfl
end WithLinTop

section ToWithLinTop
variable (𝕜 : Type*) [Semiring 𝕜] {X : Type v} [AddCommMonoid X] [Module 𝕜 X]
  (υ : TopologicalSpace X)
/-- Canonical `𝕜`-linear equivalence identifying `X` with `WithLinTop υ`. -/
@[expose] def toWithLinTop : X ≃ₗ[𝕜] WithLinTop υ := LinearEquiv.refl 𝕜 X

theorem toWithLinTop_def : toWithLinTop 𝕜 υ = LinearEquiv.refl 𝕜 X := rfl

@[simp, grind =] theorem toWithLinTop_symm_apply (x : X) :
    (toWithLinTop 𝕜 υ).symm (toWithLinTop 𝕜 υ x) = x := rfl

@[simp, grind =] theorem toWithLinTop_apply_symm (x : WithLinTop υ) :
    toWithLinTop 𝕜 υ ((toWithLinTop 𝕜 υ).symm x) = x := rfl
end ToWithLinTop

/-- Property class stating that `(X, υ)` is a Hausdorff locally convex TVS over `𝕜`. -/
class IsHausdorffLCS (𝕜 : Type u) [RCLike 𝕜] {X : Type v} [AddCommGroup X] [Module 𝕜 X]
    (υ : TopologicalSpace X) : Prop where
  /-- `(X, υ)` is a topological additive group. -/
  toIsTopologicalAddGroup : @IsTopologicalAddGroup X υ _
  /-- Scalar multiplication by `𝕜` is continuous on `(X, υ)`. -/
  toContinuousSMul : @ContinuousSMul 𝕜 X _ _ υ
  /-- `(X, υ)` is generated by its continuous `𝕜`-seminorms. -/
  toPolynormableSpace : @PolynormableSpace 𝕜 X _ _ _ υ
  /-- `(X, υ)` is Hausdorff (`T2Space`). -/
  toT2Space : @T2Space X υ

private lemma lcs_of_real {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [LocallyConvexSpace ℝ E] :
    LocallyConvexSpace 𝕜 E :=
  LocallyConvexSpace.ofBases 𝕜 E _ _ (fun x ↦ LocallyConvexSpace.convex_basis (𝕜 := ℝ) x) fun _ _ ↦
    fun hs ↦ convex_of_nonneg_surjective_algebraMap _ (fun _ ↦ RCLike.nonneg_iff_exists_ofReal.mp)
      hs.2

namespace IsHausdorffLCS
instance instContinuousSMulWithLinTop {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [AddCommGroup X]
    [Module 𝕜 X] (υ : TopologicalSpace X) [h : IsHausdorffLCS 𝕜 υ] :
    ContinuousSMul 𝕜 (WithLinTop υ) := h.toContinuousSMul

instance instPolynormableSpaceWithLinTop {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [AddCommGroup X]
    [Module 𝕜 X] (υ : TopologicalSpace X) [h : IsHausdorffLCS 𝕜 υ] :
    PolynormableSpace 𝕜 (WithLinTop υ) := h.toPolynormableSpace

instance instIsTopologicalAddGroupReal {X : Type v} [AddCommGroup X] [Module ℝ X]
    (υ : TopologicalSpace X) [h : IsHausdorffLCS ℝ υ] :
    IsTopologicalAddGroup (WithLinTop υ) := h.toIsTopologicalAddGroup

instance instT2SpaceReal {X : Type v} [AddCommGroup X] [Module ℝ X] (υ : TopologicalSpace X)
    [h : IsHausdorffLCS ℝ υ] : T2Space (WithLinTop υ) := h.toT2Space

instance instLocallyConvexSpaceReal {X : Type v} [AddCommGroup X] [Module ℝ X]
    (υ : TopologicalSpace X) [IsHausdorffLCS ℝ υ] : LocallyConvexSpace ℝ (WithLinTop υ) :=
  (PolynormableSpace.withSeminorms ℝ (WithLinTop υ)).toLocallyConvexSpace

theorem toReal {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [AddCommGroup X] [Module 𝕜 X] [Module ℝ X]
    [IsScalarTower ℝ 𝕜 X] {υ : TopologicalSpace X} (h : IsHausdorffLCS 𝕜 υ) :
    IsHausdorffLCS ℝ υ := by
  have hadd : IsTopologicalAddGroup (WithLinTop υ) := h.toIsTopologicalAddGroup
  have hsmulR : ContinuousSMul ℝ (WithLinTop υ) := IsScalarTower.continuousSMul 𝕜
  have _ : LocallyConvexSpace ℝ (WithLinTop υ) :=
    (PolynormableSpace.withSeminorms 𝕜 (WithLinTop υ)).toLocallyConvexSpace
  exact ⟨hadd, hsmulR, LocallyConvexSpace.toPolynormableSpace (𝕜 := ℝ) (E := WithLinTop υ),
    h.toT2Space⟩

theorem of_locallyConvexSpace {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [AddCommGroup X] [Module 𝕜 X]
    [Module ℝ X] [IsScalarTower ℝ 𝕜 X] {υ : TopologicalSpace X}
    (hadd : @IsTopologicalAddGroup X υ _) (hsmul : @ContinuousSMul 𝕜 X _ _ υ)
    (hlcs : @LocallyConvexSpace ℝ X _ _ _ _ υ) (ht2 : @T2Space X υ) : IsHausdorffLCS 𝕜 υ := by
  have _ : IsTopologicalAddGroup (WithLinTop υ) := hadd
  have _ : ContinuousSMul 𝕜 (WithLinTop υ) := hsmul
  have _ : ContinuousSMul ℝ (WithLinTop υ) := IsScalarTower.continuousSMul 𝕜
  have _ : LocallyConvexSpace ℝ (WithLinTop υ) := hlcs
  have _ : LocallyConvexSpace 𝕜 (WithLinTop υ) := lcs_of_real
  exact ⟨hadd, hsmul, LocallyConvexSpace.toPolynormableSpace (𝕜 := 𝕜) (E := WithLinTop υ), ht2⟩
end IsHausdorffLCS

@[simp] theorem isHausdorffLCS_iff {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [AddCommGroup X]
    [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] {υ : TopologicalSpace X} :
    IsHausdorffLCS 𝕜 υ ↔ @IsTopologicalAddGroup X υ _ ∧ @ContinuousSMul 𝕜 X _ _ υ ∧
      @ContinuousSMul ℝ X _ _ υ ∧ @LocallyConvexSpace ℝ X _ _ _ _ υ ∧ @T2Space X υ := by
  refine ⟨fun h ↦ ?_, fun ⟨hadd, hsmul, _, hlcs, ht2⟩ ↦
    IsHausdorffLCS.of_locallyConvexSpace hadd hsmul hlcs ht2⟩
  have hR := h.toReal; have _ : IsTopologicalAddGroup (WithLinTop υ) := h.toIsTopologicalAddGroup
  exact ⟨h.toIsTopologicalAddGroup, h.toContinuousSMul, hR.toContinuousSMul,
    (PolynormableSpace.withSeminorms 𝕜 (WithLinTop υ)).toLocallyConvexSpace, h.toT2Space⟩
end WithLinTop

/-! ### 2. Seminorm systems, Cooper's Saks criterion, and `SaksSpace` -/

section SeminormSystems
/-- A nonempty directed set `Γ` of `𝕜`-seminorms on `X` that induces `υ`. -/
def IsSeminormSystem (𝕜 : Type u) [RCLike 𝕜] {X : Type v} [AddCommGroup X] [Module 𝕜 X]
    (υ : TopologicalSpace X) (Γ : Set (Seminorm 𝕜 X)) : Prop :=
  Γ.Nonempty ∧ DirectedOn (· ≤ ·) Γ ∧ @WithSeminorms 𝕜 X Γ _ _ _ (fun p : Γ ↦ p.val) υ

theorem isSeminormSystem_def (𝕜 : Type u) [RCLike 𝕜] {X : Type v} [AddCommGroup X] [Module 𝕜 X]
    (υ : TopologicalSpace X) (Γ : Set (Seminorm 𝕜 X)) : IsSeminormSystem 𝕜 υ Γ =
      (Γ.Nonempty ∧ DirectedOn (· ≤ ·) Γ ∧ @WithSeminorms 𝕜 X Γ _ _ _ (fun p : Γ ↦ p.val) υ) := by
  rfl

@[simp, grind =] theorem isSeminormSystem_iff {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [AddCommGroup X] [Module 𝕜 X] {υ : TopologicalSpace X} {Γ : Set (Seminorm 𝕜 X)} :
    IsSeminormSystem 𝕜 υ Γ ↔
      Γ.Nonempty ∧ DirectedOn (· ≤ ·) Γ ∧ @WithSeminorms 𝕜 X Γ _ _ _ (fun p : Γ ↦ p.val) υ := by rfl

private lemma exists_mem_ge_finset_sup {𝕜 : Type u} [NormedField 𝕜] {X : Type v} [AddCommGroup X]
    [Module 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (hne : Γ.Nonempty) (hdir : DirectedOn (· ≤ ·) Γ)
    (s : Finset Γ) : ∃ p ∈ Γ, s.sup Subtype.val ≤ p := by
  induction s using Finset.cons_induction with
  | empty => obtain ⟨p₀, hp₀⟩ := hne; exact ⟨p₀, hp₀, by simp⟩
  | cons a s _ ih =>
    obtain ⟨p₁, hp₁, hsp₁⟩ := ih; obtain ⟨p₂, hp₂, hap₂, hp₁p₂⟩ := hdir a.val a.property p₁ hp₁
    exact ⟨p₂, hp₂, by rw [Finset.sup_cons]; exact sup_le hap₂ (hsp₁.trans hp₁p₂)⟩

namespace IsSeminormSystem
variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [AddCommGroup X] [Module 𝕜 X]
  {υ : TopologicalSpace X} {Γ : Set (Seminorm 𝕜 X)}
theorem nonempty (hΓ : IsSeminormSystem 𝕜 υ Γ) : Γ.Nonempty := hΓ.1

theorem directedOn (hΓ : IsSeminormSystem 𝕜 υ Γ) : DirectedOn (· ≤ ·) Γ := hΓ.2.1

theorem withSeminorms (hΓ : IsSeminormSystem 𝕜 υ Γ) :
    WithSeminorms (fun p : Γ ↦ p.val.comp (toWithLinTop 𝕜 υ).symm.toLinearMap) := hΓ.2.2

theorem continuous_of_mem (hΓ : IsSeminormSystem 𝕜 υ Γ) {p : Seminorm 𝕜 X} (hp : p ∈ Γ) :
    @Continuous X ℝ υ _ p := hΓ.withSeminorms.continuous_seminorm ⟨p, hp⟩

theorem continuous_seminorm_iff (hΓ : IsSeminormSystem 𝕜 υ Γ) {q : Seminorm 𝕜 X} :
    @Continuous X ℝ υ _ q ↔ ∃ p ∈ Γ, ∃ C : ℝ≥0, q ≤ C • p := by
  have hws := hΓ.withSeminorms; have _ := hws.isTopologicalAddGroup
  let q' : Seminorm 𝕜 (WithLinTop υ) := q.comp (toWithLinTop 𝕜 υ).symm.toLinearMap
  change Continuous q' ↔ ∃ p ∈ Γ, ∃ C : ℝ≥0, q ≤ C • p
  refine ⟨fun hq ↦ ?_, fun ⟨p, hp, C, hle⟩ ↦
    Seminorm.continuous_of_le ((hws.continuous_seminorm ⟨p, hp⟩).const_smul C) hle⟩
  obtain ⟨s, C, _, hle⟩ := Seminorm.bound_of_continuous hws q' hq
  obtain ⟨p, hp, hsp⟩ := exists_mem_ge_finset_sup hΓ.nonempty hΓ.directedOn s
  exact ⟨p, hp, C, fun x ↦ (hle x).trans (mul_le_mul_of_nonneg_left (hsp x) C.coe_nonneg)⟩

theorem isHausdorffLCS_of_iInter_eq_singleton_zero (hΓ : IsSeminormSystem 𝕜 υ Γ)
    (hsep : (⋂ p ∈ Γ, {x : X | p x = 0}) = {0}) : IsHausdorffLCS 𝕜 υ := by
  have hws := hΓ.withSeminorms; have hadd := hws.isTopologicalAddGroup
  have _ : T1Space (WithLinTop υ) := hws.T1_of_separating fun x hx ↦ by
    have hx0 : ((toWithLinTop 𝕜 υ).symm x) ∉ (⋂ p ∈ Γ, {y : X | p y = 0}) := by
      rw [hsep, mem_singleton_iff]; exact hx
    rw [mem_iInter₂] at hx0; push Not at hx0; obtain ⟨p, hp, hpx⟩ := hx0; exact ⟨⟨p, hp⟩, hpx⟩
  exact ⟨hadd, hws.continuousSMul, hws.toPolynormableSpace,
    inferInstanceAs (T2Space (WithLinTop υ))⟩
end IsSeminormSystem

/-- A generating seminorm system `Γ` for `υ` bounded by `‖·‖` whose supremum recovers `‖·‖`. -/
def IsNormingSeminormSystem (𝕜 : Type u) [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (υ : TopologicalSpace X) (Γ : Set (Seminorm 𝕜 X)) : Prop :=
  IsSeminormSystem 𝕜 υ Γ ∧ (∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) ∧
    ∀ x : X, sSup ((fun p : Seminorm 𝕜 X ↦ p x) '' Γ) = ‖x‖

theorem isNormingSeminormSystem_def (𝕜 : Type u) [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (υ : TopologicalSpace X) (Γ : Set (Seminorm 𝕜 X)) :
    IsNormingSeminormSystem 𝕜 υ Γ = (IsSeminormSystem 𝕜 υ Γ ∧ (∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) ∧
      ∀ x : X, sSup ((fun p : Seminorm 𝕜 X ↦ p x) '' Γ) = ‖x‖) := by rfl

@[simp, grind =] theorem isNormingSeminormSystem_iff {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {υ : TopologicalSpace X} {Γ : Set (Seminorm 𝕜 X)} :
    IsNormingSeminormSystem 𝕜 υ Γ ↔ IsSeminormSystem 𝕜 υ Γ ∧ (∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) ∧
      ∀ x : X, sSup ((fun p : Seminorm 𝕜 X ↦ p x) '' Γ) = ‖x‖ := by rfl

namespace IsNormingSeminormSystem
variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {υ : TopologicalSpace X} {Γ : Set (Seminorm 𝕜 X)}
theorem isSeminormSystem (hΓ : IsNormingSeminormSystem 𝕜 υ Γ) : IsSeminormSystem 𝕜 υ Γ := hΓ.1

theorem le_norm_of_mem (hΓ : IsNormingSeminormSystem 𝕜 υ Γ) {p : Seminorm 𝕜 X} (hp : p ∈ Γ)
    (x : X) : p x ≤ ‖x‖ := hΓ.2.1 p hp x

theorem bddAbove_image_apply (hΓ : IsNormingSeminormSystem 𝕜 υ Γ) (x : X) :
    BddAbove ((fun p : Seminorm 𝕜 X ↦ p x) '' Γ) :=
  ⟨‖x‖, by rintro _ ⟨p, hp, rfl⟩; exact hΓ.le_norm_of_mem hp x⟩

theorem exists_lt_of_lt_norm (hΓ : IsNormingSeminormSystem 𝕜 υ Γ) {x : X} {r : ℝ}
    (hr : r < ‖x‖) : ∃ p ∈ Γ, r < p x := by
  rw [← hΓ.2.2 x] at hr
  obtain ⟨_, ⟨p, hp, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hΓ.isSeminormSystem.nonempty.image _) hr
  exact ⟨p, hp, hlt⟩

theorem norm_le (hΓ : IsNormingSeminormSystem 𝕜 υ Γ) :
    (UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤ υ :=
  (@continuous_id_iff_le X UniformSpace.toTopologicalSpace υ).mp <|
    hΓ.isSeminormSystem.withSeminorms.continuous_normedSpace_dom X
      (toWithLinTop 𝕜 υ).toLinearMap fun p ↦ ⟨1,
        fun x ↦ by simpa using hΓ.le_norm_of_mem p.property x⟩

theorem isHausdorffLCS (hΓ : IsNormingSeminormSystem 𝕜 υ Γ) : IsHausdorffLCS 𝕜 υ := by
  refine hΓ.isSeminormSystem.isHausdorffLCS_of_iInter_eq_singleton_zero (Subset.antisymm
    (fun x hx ↦ by_contra fun hx0 ↦ ?_) fun x hx ↦ by simp [mem_singleton_iff.mp hx])
  obtain ⟨p, hp, hpos⟩ := hΓ.exists_lt_of_lt_norm (norm_pos_iff.mpr hx0)
  exact hpos.ne' (by simpa using mem_iInter₂.mp hx p hp)

theorem isClosed_closedBall (hΓ : IsNormingSeminormSystem 𝕜 υ Γ) (r : ℝ) :
    @IsClosed X υ (Metric.closedBall (0 : X) r) := by
  change IsClosed ((toWithLinTop 𝕜 υ).symm ⁻¹' Metric.closedBall (0 : X) r)
  by_cases hr : r < 0
  · rw [Metric.closedBall_eq_empty.mpr hr, preimage_empty]; exact isClosed_empty
  · push Not at hr; rw [show ((toWithLinTop 𝕜 υ).symm ⁻¹' Metric.closedBall (0 : X) r) =
        ⋂ p ∈ Γ, (fun x : WithLinTop υ ↦ p ((toWithLinTop 𝕜 υ).symm x)) ⁻¹' Iic r by
      ext x; simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, mem_iInter, mem_Iic]
      rw [← hΓ.2.2 ((toWithLinTop 𝕜 υ).symm x),
        csSup_le_iff (hΓ.bddAbove_image_apply _) (hΓ.isSeminormSystem.nonempty.image _)]
      exact ⟨fun h p hp ↦ h _ (mem_image_of_mem _ hp), by rintro h _ ⟨p, hp, rfl⟩; exact h p hp⟩]
    exact isClosed_biInter fun p hp ↦
      isClosed_Iic.preimage (hΓ.isSeminormSystem.continuous_of_mem hp)
end IsNormingSeminormSystem

private lemma isSeminormSystem_canonicalSet {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {τ : TopologicalSpace X} [hτ : IsHausdorffLCS 𝕜 τ]
    (h_le : (UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤ τ) :
    IsSeminormSystem 𝕜 τ {p : Seminorm 𝕜 X | @Continuous X ℝ τ _ p ∧ ∀ x : X, p x ≤ ‖x‖} := by
  let Γ : Set (Seminorm 𝕜 X) := {p : Seminorm 𝕜 X | @Continuous X ℝ τ _ p ∧ ∀ x : X, p x ≤ ‖x‖}
  have _ : IsTopologicalAddGroup (WithLinTop τ) := hτ.toIsTopologicalAddGroup
  refine ⟨⟨0, @continuous_const X ℝ τ _ 0, fun x ↦ by simp [norm_nonneg]⟩, fun p₁ hp₁ p₂ hp₂ ↦
    ⟨p₁ ⊔ p₂, ⟨(show Continuous (p₁.comp (toWithLinTop 𝕜 τ).symm.toLinearMap) from hp₁.1).max
      hp₂.1, fun x ↦ max_le (hp₁.2 x) (hp₂.2 x)⟩, le_sup_left, le_sup_right⟩, ?_⟩
  change WithSeminorms (fun p : Γ ↦ p.val.comp (toWithLinTop 𝕜 τ).symm.toLinearMap)
  refine (PolynormableSpace.withSeminorms 𝕜 (WithLinTop τ)).congr
    (fun p ↦ ⟨{⟨p.val.comp (toWithLinTop 𝕜 τ).symm.toLinearMap, p.property.1⟩}, 1,
      by simp⟩) fun q ↦ ?_
  obtain ⟨C, hC_pos, hC⟩ := Seminorm.bound_of_continuous_normedSpace
    (q.val.comp (toWithLinTop 𝕜 τ).toLinearMap)
    (@Continuous.comp X (WithLinTop τ) ℝ UniformSpace.toTopologicalSpace τ _ _ _ q.property
      ((@continuous_id_iff_le X UniformSpace.toTopologicalSpace τ).mpr h_le))
  let p : Seminorm 𝕜 X := C⁻¹.toNNReal • q.val.comp (toWithLinTop 𝕜 τ).toLinearMap
  have hp_mem : p ∈ Γ :=
    ⟨(show Continuous q.val from q.property).const_smul C⁻¹.toNNReal, fun x ↦ by
    change C⁻¹.toNNReal * q.val (toWithLinTop 𝕜 τ x) ≤ ‖x‖
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hC_pos.le)]
    exact (inv_mul_le_iff₀ hC_pos).mpr (by simpa [mul_comm] using hC x)⟩
  refine ⟨{⟨p, hp_mem⟩}, C.toNNReal, ?_⟩; rw [Finset.sup_singleton]; intro x
  change q.val x ≤ C.toNNReal * (C⁻¹.toNNReal * q.val x)
  rw [Real.coe_toNNReal _ hC_pos.le, Real.coe_toNNReal _ (inv_nonneg.mpr hC_pos.le),
    mul_inv_cancel_left₀ hC_pos.ne']

/-- **Cooper's Saks Criterion (Dual Norm Recovery)**: for `IsHausdorffLCS 𝕜 τ`, the closed unit
ball is `τ`-closed iff `‖·‖` is the supremum of `τ`-continuous norm-contractive functionals. -/
theorem isClosed_closedBall_iff_norm_eq_sSup_strongDual {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {τ : TopologicalSpace X} [hτ : IsHausdorffLCS 𝕜 τ] :
    @IsClosed X τ (Metric.closedBall (0 : X) 1) ↔
      ∀ x : X, ‖x‖ = sSup {‖φ (toWithLinTop 𝕜 τ x)‖ |
        (φ : StrongDual 𝕜 (WithLinTop τ)) (_ : ∀ y : X, ‖φ (toWithLinTop 𝕜 τ y)‖ ≤ ‖y‖)} := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let _ : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X
  have _ : IsHausdorffLCS ℝ τ := hτ.toReal
  let Sset (x : X) : Set ℝ := {‖φ (toWithLinTop 𝕜 τ x)‖ |
    (φ : StrongDual 𝕜 (WithLinTop τ)) (_ : ∀ y : X, ‖φ (toWithLinTop 𝕜 τ y)‖ ≤ ‖y‖)}
  have h0_mem (x : X) : (0 : ℝ) ∈ Sset x := ⟨0, fun _ ↦ by simp, by simp⟩
  have hbdd (x : X) : BddAbove (Sset x) := ⟨‖x‖, by rintro _ ⟨φ, hφ, rfl⟩; exact hφ x⟩
  refine ⟨fun hclosed x ↦ le_antisymm (le_of_forall_lt fun r hr ↦ ?_)
    (csSup_le ⟨0, h0_mem x⟩ <| by rintro _ ⟨φ, hφ, rfl⟩; exact hφ x), fun hsup ↦ ?_⟩
  · by_cases hr0 : r < 0
    · exact hr0.trans_le (le_csSup (hbdd x) (h0_mem x))
    push Not at hr0; let t : ℝ := (r + ‖x‖) / 2
    have ht_pos : 0 < t := by dsimp [t]; linarith
    let z : WithLinTop τ := toWithLinTop 𝕜 τ ((t : 𝕜)⁻¹ • x)
    let B' : Set (WithLinTop τ) := (toWithLinTop 𝕜 τ).symm ⁻¹' Metric.closedBall (0 : X) 1
    have hz_notMem : z ∉ B' := by
      simp only [B', z, mem_preimage, toWithLinTop_symm_apply, Metric.mem_closedBall,
        dist_zero_right, not_le, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos ht_pos]
      exact (lt_inv_mul_iff₀ ht_pos).mpr (by dsimp [t]; linarith)
    obtain ⟨f, u, hfB, hufz⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
      ((convex_closedBall (0 : X) 1).linear_preimage
        ((toWithLinTop 𝕜 τ).symm.toLinearMap.restrictScalars ℝ)) hclosed hz_notMem
    have hu_pos : 0 < u := by simpa using hfB 0 (by simp)
    have hf_unit {w : X} (hw : ‖w‖ ≤ 1) : ‖f (toWithLinTop 𝕜 τ w)‖ ≤ u := by
      let c : 𝕜 := f (toWithLinTop 𝕜 τ w); let α : 𝕜 := (‖c‖ : 𝕜) / c
      have hα : ‖α‖ ≤ 1 := by by_cases hc : c = 0 <;> simp [α, hc, norm_div]
      have hαw : toWithLinTop 𝕜 τ (α • w) ∈ B' := by
        simpa [B', Metric.mem_closedBall, norm_smul] using
          (mul_le_mul_of_nonneg_right hα (norm_nonneg w)).trans (by linarith)
      have hre : RCLike.re (f (toWithLinTop 𝕜 τ (α • w))) = ‖c‖ := by
        by_cases hc : c = 0
        · simp [α, c, hc]
        · simp [α, c, map_smul, smul_eq_mul, div_mul_cancel₀ _ hc]
      exact (hre ▸ hfB _ hαw).le
    let φ : StrongDual 𝕜 (WithLinTop τ) := (u : 𝕜)⁻¹ • f
    have hφ_eval (y : X) : ‖φ (toWithLinTop 𝕜 τ y)‖ = u⁻¹ * ‖f (toWithLinTop 𝕜 τ y)‖ := by
      change ‖(u : 𝕜)⁻¹ • f (toWithLinTop 𝕜 τ y)‖ = _
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hu_pos]
    have hφ_le (y : X) : ‖φ (toWithLinTop 𝕜 τ y)‖ ≤ ‖y‖ := by
      by_cases hy : y = 0
      · simp [hy]
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        have hfy := hf_unit (w := (‖y‖ : 𝕜)⁻¹ • y) <| by
          rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hy_pos,
            inv_mul_cancel₀ hy_pos.ne']
        rw [map_smul, map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hy_pos,
          inv_mul_le_iff₀ hy_pos] at hfy
        exact (hφ_eval y).trans_le ((mul_le_mul_of_nonneg_left (by linarith)
          (inv_nonneg.mpr hu_pos.le)).trans_eq (inv_mul_cancel_left₀ hu_pos.ne' _))
    have h1 : u < t⁻¹ * ‖f (toWithLinTop 𝕜 τ x)‖ := by
      refine (hufz.trans_le (RCLike.re_le_norm (f z))).trans_eq ?_
      change ‖f (toWithLinTop 𝕜 τ ((t : 𝕜)⁻¹ • x))‖ = _
      rw [map_smul, map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos ht_pos]
    have ht_lt_φ : t < ‖φ (toWithLinTop 𝕜 τ x)‖ := by
      rw [lt_inv_mul_iff₀' ht_pos] at h1; rw [hφ_eval x]
      exact (lt_inv_mul_iff₀ hu_pos).mpr (by linarith)
    exact (show r < t by dsimp [t]; linarith).trans
      (ht_lt_φ.trans_le (le_csSup (hbdd x) ⟨φ, hφ_le, rfl⟩))
  · change IsClosed ((toWithLinTop 𝕜 τ).symm ⁻¹' Metric.closedBall (0 : X) 1)
    rw [show ((toWithLinTop 𝕜 τ).symm ⁻¹' Metric.closedBall (0 : X) 1) =
        ⋂ (φ : StrongDual 𝕜 (WithLinTop τ)) (_ : ∀ y : X, ‖φ (toWithLinTop 𝕜 τ y)‖ ≤ ‖y‖),
          (fun x : WithLinTop τ ↦ ‖φ x‖) ⁻¹' Iic 1 by
      ext x; simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, mem_iInter, mem_Iic]
      rw [hsup ((toWithLinTop 𝕜 τ).symm x), csSup_le_iff (hbdd _) ⟨0, h0_mem _⟩]
      exact ⟨fun h φ hφ ↦ by simpa using h _ ⟨φ, hφ, rfl⟩,
        by rintro h _ ⟨φ, hφ, rfl⟩; simpa using h φ hφ⟩]
    exact isClosed_iInter fun φ ↦ isClosed_iInter fun _ ↦ isClosed_Iic.preimage φ.continuous.norm

/-- **Cooper's Saks Criterion (Norming System Characterization)**: for `τ` coarser than the norm
topology, `τ` admits a norming seminorm system iff the closed unit ball of `X` is `τ`-closed. -/
theorem exists_isNormingSeminormSystem_iff_isClosed_closedBall {𝕜 : Type u} [RCLike 𝕜]
    {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {τ : TopologicalSpace X}
    [hτ : IsHausdorffLCS 𝕜 τ]
    (h_le : (UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤ τ) :
    (∃ Γ : Set (Seminorm 𝕜 X), IsNormingSeminormSystem 𝕜 τ Γ) ↔
      @IsClosed X τ (Metric.closedBall (0 : X) 1) := by
  refine ⟨fun ⟨Γ, hΓ⟩ ↦ hΓ.isClosed_closedBall 1, fun hclosed ↦ ?_⟩
  have hsup := (isClosed_closedBall_iff_norm_eq_sSup_strongDual (𝕜 := 𝕜) (τ := τ)).mp hclosed
  let Γ : Set (Seminorm 𝕜 X) := {p : Seminorm 𝕜 X | @Continuous X ℝ τ _ p ∧ ∀ x : X, p x ≤ ‖x‖}
  have hsys : IsSeminormSystem 𝕜 τ Γ := isSeminormSystem_canonicalSet (𝕜 := 𝕜) h_le
  refine ⟨Γ, hsys, fun p hp ↦ hp.2, fun x ↦ le_antisymm
    (csSup_le (hsys.nonempty.image _) <| by rintro _ ⟨p, hp, rfl⟩; exact hp.2 x) ?_⟩
  rw [hsup x]; refine csSup_le ⟨0, 0, fun _ ↦ by simp, by simp⟩ ?_
  rintro _ ⟨φ, hφ, rfl⟩
  let pφ : Seminorm 𝕜 X :=
    (normSeminorm 𝕜 𝕜).comp (φ.toLinearMap.comp (toWithLinTop 𝕜 τ).toLinearMap)
  exact le_csSup ⟨‖x‖, by rintro _ ⟨p, hp, rfl⟩; exact hp.2 x⟩
    (mem_image_of_mem _ (show pφ ∈ Γ from ⟨φ.continuous.norm, fun y ↦ by simpa [pφ] using hφ y⟩))

/-- A **Saks space** `(X, ‖·‖, τ)` over `𝕜` consists of a Banach space `(X, ‖·‖)` together with a
coarser Hausdorff locally convex topology `coarseTopology` admitting a norming seminorm system. -/
structure SaksSpace (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] where
  /-- The auxiliary coarse Hausdorff locally convex topology `τ` on `X`. -/
  coarseTopology : TopologicalSpace X
  /-- `(X, coarseTopology)` is a Hausdorff locally convex topological vector space over `𝕜`. -/
  isHausdorffLCS_coarse : IsHausdorffLCS 𝕜 coarseTopology
  /-- The Banach norm topology on `X` is finer than `coarseTopology`. -/
  norm_le_coarse : (UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤ coarseTopology
  /-- `coarseTopology` admits a norming seminorm system. -/
  exists_normingSystem : ∃ Γ : Set (Seminorm 𝕜 X), IsNormingSeminormSystem 𝕜 coarseTopology Γ
attribute [instance] SaksSpace.isHausdorffLCS_coarse

namespace SaksSpace
variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] (S : SaksSpace 𝕜 X)
/-- The underlying vector space `X` equipped with the coarse topology `S.coarseTopology`. -/
abbrev Coarse : Type v := WithLinTop S.coarseTopology

instance instIsTopologicalAddGroupCoarse : IsTopologicalAddGroup S.Coarse :=
  S.isHausdorffLCS_coarse.toIsTopologicalAddGroup

instance instT2SpaceCoarse : T2Space S.Coarse := S.isHausdorffLCS_coarse.toT2Space

instance instContinuousSMulRealCoarse [Module ℝ X] [IsScalarTower ℝ 𝕜 X] :
    ContinuousSMul ℝ S.Coarse := S.isHausdorffLCS_coarse.toReal.toContinuousSMul

instance instLocallyConvexSpaceRealCoarse [Module ℝ X] [IsScalarTower ℝ 𝕜 X] :
    LocallyConvexSpace ℝ S.Coarse :=
  (PolynormableSpace.withSeminorms 𝕜 S.Coarse).toLocallyConvexSpace

/-- The canonical maximal norming seminorm system on `S`. -/
def canonicalSeminorms : Set (Seminorm 𝕜 X) :=
  {p : Seminorm 𝕜 X | @Continuous X ℝ S.coarseTopology _ p ∧ ∀ x : X, p x ≤ ‖x‖}

theorem canonicalSeminorms_def : S.canonicalSeminorms =
    {p : Seminorm 𝕜 X | @Continuous X ℝ S.coarseTopology _ p ∧ ∀ x : X, p x ≤ ‖x‖} := by rfl

@[simp, grind =] theorem mem_canonicalSeminorms_iff {p : Seminorm 𝕜 X} :
    p ∈ S.canonicalSeminorms ↔ @Continuous X ℝ S.coarseTopology _ p ∧ ∀ x : X, p x ≤ ‖x‖ := by rfl

theorem isNormingSeminormSystem_canonicalSeminorms :
    IsNormingSeminormSystem 𝕜 S.coarseTopology S.canonicalSeminorms := by
  have hsys := isSeminormSystem_canonicalSet (𝕜 := 𝕜) S.norm_le_coarse
  obtain ⟨Γ, hΓ⟩ := S.exists_normingSystem
  refine ⟨hsys, fun p hp ↦ hp.2, fun x ↦ le_antisymm
    (csSup_le (hsys.nonempty.image _) <| by rintro _ ⟨p, hp, rfl⟩; exact hp.2 x) ?_⟩
  rw [← hΓ.2.2 x]
  exact csSup_le_csSup ⟨‖x‖, by rintro _ ⟨p, hp, rfl⟩; exact hp.2 x⟩
    (hΓ.isSeminormSystem.nonempty.image _)
    (image_mono fun p hp ↦ ⟨hΓ.isSeminormSystem.continuous_of_mem hp, hΓ.le_norm_of_mem hp⟩)

theorem isClosed_closedBall_coarse (r : ℝ) :
    @IsClosed X S.coarseTopology (Metric.closedBall (0 : X) r) :=
  S.isNormingSeminormSystem_canonicalSeminorms.isClosed_closedBall r
end SaksSpace
end SeminormSystems

/-! ### Wiweger's mixed topology and dyadic neighborhood basis -/

section MixedTopology

/-- Wiweger's dyadic neighborhood set `⋃ N, ∑ k < N, (U k ∩ closedBall 0 (2^k))`. -/
def wiwegerSet {X : Type v} [SeminormedAddCommGroup X] (U : ℕ → Set X) : Set X :=
  ⋃ N : ℕ, ∑ k ∈ Finset.range N, (U k ∩ Metric.closedBall (0 : X) ((2 : ℝ) ^ k))

theorem wiwegerSet_def {X : Type v} [SeminormedAddCommGroup X] (U : ℕ → Set X) : wiwegerSet U =
    ⋃ N : ℕ, ∑ k ∈ Finset.range N, (U k ∩ Metric.closedBall (0 : X) ((2 : ℝ) ^ k)) := by rfl

@[simp, grind =] theorem mem_wiwegerSet_iff {X : Type v} [SeminormedAddCommGroup X]
    {U : ℕ → Set X} {x : X} : x ∈ wiwegerSet U ↔
      ∃ N : ℕ, x ∈ ∑ k ∈ Finset.range N, (U k ∩ Metric.closedBall (0 : X) ((2 : ℝ) ^ k)) :=
  mem_iUnion

/-- The family of mixed seminorms `q` satisfying `∀ ε > 0, ∃ p` `τ`-continuous with
`q x ≤ p x + ε * ‖x‖`. -/
def mixedSeminorms (𝕜 : Type u) [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (τ : TopologicalSpace X) : Set (Seminorm 𝕜 X) :=
  {q : Seminorm 𝕜 X |
    ∀ ε : ℝ, 0 < ε → ∃ p : Seminorm 𝕜 X, @Continuous X ℝ τ _ p ∧ ∀ x : X, q x ≤ p x + ε * ‖x‖}

theorem mixedSeminorms_def (𝕜 : Type u) [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (τ : TopologicalSpace X) : mixedSeminorms 𝕜 τ = {q : Seminorm 𝕜 X |
      ∀ ε : ℝ, 0 < ε → ∃ p : Seminorm 𝕜 X, @Continuous X ℝ τ _ p ∧ ∀ x : X, q x ≤ p x + ε * ‖x‖} :=
  by rfl

@[simp, grind =] theorem mem_mixedSeminorms_iff {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {τ : TopologicalSpace X} {q : Seminorm 𝕜 X} :
    q ∈ mixedSeminorms 𝕜 τ ↔ ∀ ε : ℝ, 0 < ε →
      ∃ p : Seminorm 𝕜 X, @Continuous X ℝ τ _ p ∧ ∀ x : X, q x ≤ p x + ε * ‖x‖ := by rfl

@[instance_reducible]
private def topOfSeminormSet {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [AddCommGroup X] [Module 𝕜 X]
    (S : Set (Seminorm 𝕜 X)) : TopologicalSpace X :=
  (SeminormFamily.moduleFilterBasis (𝕜 := 𝕜) (Subtype.val : S → Seminorm 𝕜 X)).topology

/-- **Wiweger's Mixed Topology** `γ[‖·‖, τ]` on `(X, ‖·‖)` induced by `mixedSeminorms 𝕜 τ`. -/
@[instance_reducible]
def mixedTopology (𝕜 : Type u) [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (τ : TopologicalSpace X) : TopologicalSpace X := topOfSeminormSet (mixedSeminorms 𝕜 τ)

theorem mixedTopology_def (𝕜 : Type u) [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (τ : TopologicalSpace X) : mixedTopology 𝕜 τ =
      (SeminormFamily.moduleFilterBasis (𝕜 := 𝕜)
        (Subtype.val : mixedSeminorms 𝕜 τ → Seminorm 𝕜 X)).topology := by rfl

section MixedBasic
variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma withSeminorms_mixed (τ : TopologicalSpace X) :
    WithSeminorms (fun p : mixedSeminorms 𝕜 τ ↦
      p.val.comp (toWithLinTop 𝕜 (mixedTopology 𝕜 τ)).symm.toLinearMap) := WithSeminorms.mk rfl

/-- Topological additive group instance on `WithLinTop (mixedTopology 𝕜 τ)`. -/
instance instIsTopologicalAddGroupMixed (τ : TopologicalSpace X) :
    IsTopologicalAddGroup (WithLinTop (mixedTopology 𝕜 τ)) :=
  (withSeminorms_mixed (𝕜 := 𝕜) τ).isTopologicalAddGroup

/-- Continuous `𝕜`-scalar action on `WithLinTop (mixedTopology 𝕜 τ)`. -/
instance instContinuousSMulMixed (τ : TopologicalSpace X) :
    ContinuousSMul 𝕜 (WithLinTop (mixedTopology 𝕜 τ)) :=
  (withSeminorms_mixed (𝕜 := 𝕜) τ).continuousSMul

/-- Polynormability on `WithLinTop (mixedTopology 𝕜 τ)`. -/
instance instPolynormableSpaceMixed (τ : TopologicalSpace X) :
    PolynormableSpace 𝕜 (WithLinTop (mixedTopology 𝕜 τ)) :=
  (withSeminorms_mixed (𝕜 := 𝕜) τ).toPolynormableSpace

private lemma zero_mem_mixedSeminorms (τ : TopologicalSpace X) :
    (0 : Seminorm 𝕜 X) ∈ mixedSeminorms 𝕜 τ := fun _ hε ↦
  ⟨0, @continuous_const X ℝ τ _ 0, fun x ↦ by
    simp only [zero_apply, zero_add]; exact mul_nonneg hε.le (norm_nonneg x)⟩

private lemma sup_mem_mixedSeminorms {τ : TopologicalSpace X} {q₁ q₂ : Seminorm 𝕜 X}
    (hq₁ : q₁ ∈ mixedSeminorms 𝕜 τ) (hq₂ : q₂ ∈ mixedSeminorms 𝕜 τ) :
    q₁ ⊔ q₂ ∈ mixedSeminorms 𝕜 τ := fun ε hε ↦ by
  obtain ⟨p₁, hp₁, hle₁⟩ := hq₁ ε hε; obtain ⟨p₂, hp₂, hle₂⟩ := hq₂ ε hε
  exact ⟨p₁ ⊔ p₂, (show Continuous (p₁.comp (toWithLinTop 𝕜 τ).symm.toLinearMap) from hp₁).max hp₂,
    fun x ↦ max_le ((hle₁ x).trans (add_le_add_left (le_max_left _ _) _))
      ((hle₂ x).trans (add_le_add_left (le_max_right _ _) _))⟩

private lemma smul_mem_mixedSeminorms {τ : TopologicalSpace X} {q : Seminorm 𝕜 X}
    (hq : q ∈ mixedSeminorms 𝕜 τ) (C : ℝ≥0) : C • q ∈ mixedSeminorms 𝕜 τ := fun ε hε ↦ by
  by_cases hC : C = 0
  · subst hC; simpa using zero_mem_mixedSeminorms (𝕜 := 𝕜) τ ε hε
  · have hC_pos : 0 < (C : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC)
    obtain ⟨p, hp, hle⟩ := hq (ε / C) (div_pos hε hC_pos)
    refine ⟨C • p,
      (show Continuous (p.comp (toWithLinTop 𝕜 τ).symm.toLinearMap) from hp).const_smul C,
      fun x ↦ ?_⟩
    calc (C • q) x = (C : ℝ) * q x := rfl
      _ ≤ (C : ℝ) * (p x + (ε / C) * ‖x‖) := mul_le_mul_of_nonneg_left (hle x) C.coe_nonneg
      _ = (C • p) x + ε * ‖x‖ := by
        change _ = (C : ℝ) * p x + ε * ‖x‖; rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hC_pos.ne']

/-- Every `τ`-continuous seminorm belongs to `mixedSeminorms 𝕜 τ`. -/
theorem mem_mixedSeminorms_of_continuous {τ : TopologicalSpace X} {p : Seminorm 𝕜 X}
    (hp : @Continuous X ℝ τ _ p) : p ∈ mixedSeminorms 𝕜 τ :=
  fun _ hε ↦ ⟨p, hp, fun x ↦ le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg x))⟩

private lemma seminorm_le_of_mem_finset_sum (q : Seminorm 𝕜 X) {A : ℕ → Set X} {b : ℕ → ℝ}
    (hb : ∀ k, ∀ y ∈ A k, q y ≤ b k) :
    ∀ (N : ℕ) {x : X}, x ∈ ∑ k ∈ Finset.range N, A k → q x ≤ ∑ k ∈ Finset.range N, b k
  | 0, x, hx => by
    rw [Finset.range_zero, Finset.sum_empty] at hx ⊢; rcases mem_singleton_iff.mp hx with rfl; simp
  | N + 1, x, hx => by
    rw [Finset.sum_range_succ] at hx ⊢; rcases Set.mem_add.mp hx with ⟨u, hu, v, hv, rfl⟩
    exact (map_add_le_add q u v).trans
      (add_le_add (seminorm_le_of_mem_finset_sum q hb N hu) (hb N v hv))

private lemma sum_geometric_half (N : ℕ) :
    ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ (k + 1)) = 1 - (1 / 2 : ℝ) ^ N := by
  induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; ring

private lemma single_subset_wiwegerSet {U : ℕ → Set X} (h0 : ∀ j, (0 : X) ∈ U j) (k : ℕ) :
    U k ∩ Metric.closedBall (0 : X) ((2 : ℝ) ^ k) ⊆ wiwegerSet U := by
  have h0_sum (m : ℕ) : (0 : X) ∈ ∑ j ∈ Finset.range m,
      (U j ∩ Metric.closedBall (0 : X) ((2 : ℝ) ^ j)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      exact ⟨0, ih, 0, ⟨h0 m, Metric.mem_closedBall_self (by positivity)⟩, add_zero 0⟩
  intro y hy; refine mem_wiwegerSet_iff.mpr ⟨k + 1, ?_⟩
  rw [Finset.sum_range_succ]; exact ⟨0, h0_sum k, y, hy, zero_add y⟩

private lemma balanced_closedBall_zero (r : ℝ) : Balanced 𝕜 (Metric.closedBall (0 : X) r) :=
  fun c hc _ hx ↦ by
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · simp [Metric.closedBall_eq_empty.mpr hr] at hx
    · rcases hx with ⟨y, hy, rfl⟩; simp only [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      simp [norm_smul, le_antisymm hy (norm_nonneg y)]
    · rcases hx with ⟨y, hy, rfl⟩
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul] at hy ⊢
      exact (mul_le_mul hc hy (norm_nonneg y) zero_le_one).trans (by linarith)
end MixedBasic

/-- `mixedSeminorms 𝕜 τ` forms a generating seminorm system for `mixedTopology 𝕜 τ`. -/
theorem isSeminormSystem_mixedSeminorms (𝕜 : Type u) [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (τ : TopologicalSpace X) :
    IsSeminormSystem 𝕜 (mixedTopology 𝕜 τ) (mixedSeminorms 𝕜 τ) :=
  ⟨⟨0, zero_mem_mixedSeminorms τ⟩, fun _ hq₁ _ hq₂ ↦
    ⟨_, sup_mem_mixedSeminorms hq₁ hq₂, le_sup_left, le_sup_right⟩, withSeminorms_mixed τ⟩

/-- A seminorm is `mixedTopology 𝕜 τ`-continuous iff it belongs to `mixedSeminorms 𝕜 τ`. -/
@[simp] theorem continuous_seminorm_mixedTopology_iff {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {τ : TopologicalSpace X} {q : Seminorm 𝕜 X} :
    @Continuous X ℝ (mixedTopology 𝕜 τ) _ q ↔ q ∈ mixedSeminorms 𝕜 τ := by
  rw [(isSeminormSystem_mixedSeminorms 𝕜 τ).continuous_seminorm_iff]
  refine ⟨fun ⟨p, hp, C, hle⟩ ε hε ↦ ?_, fun hq ↦ ⟨q, hq, 1, by simp⟩⟩
  obtain ⟨p₀, hp₀, hCp⟩ := smul_mem_mixedSeminorms hp C ε hε
  exact ⟨p₀, hp₀, fun x ↦ (hle x).trans (hCp x)⟩

/-- Idempotence of Wiweger's mixed topology construction. -/
@[simp] theorem mixedTopology_idem (𝕜 : Type u) [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (τ : TopologicalSpace X) :
    mixedTopology 𝕜 (mixedTopology 𝕜 τ) = mixedTopology 𝕜 τ := by
  refine congr_arg topOfSeminormSet ?_
  ext q; simp only [mem_mixedSeminorms_iff, continuous_seminorm_mixedTopology_iff]
  refine ⟨fun hq ε hε ↦ ?_, fun hq ε hε ↦ ?_⟩
  · obtain ⟨p₁, hp₁, hle₁⟩ := hq (ε / 2) (half_pos hε)
    obtain ⟨p₀, hp₀, hle₀⟩ := hp₁ (ε / 2) (half_pos hε)
    exact ⟨p₀, hp₀, fun x ↦ by linarith [hle₁ x, hle₀ x]⟩
  · obtain ⟨p, hp, hle⟩ := hq ε hε; exact ⟨p, mem_mixedSeminorms_of_continuous hp, hle⟩

/-- **Wiweger's Dyadic Neighborhood Basis Theorem**: for `IsHausdorffLCS 𝕜 τ`, `wiwegerSet U`
forms a filter basis of `@nhds X (mixedTopology 𝕜 τ) 0`. -/
theorem hasBasis_nhds_zero_mixedTopology_wiwegerSet (𝕜 : Type u) [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (τ : TopologicalSpace X) [hτ : IsHausdorffLCS 𝕜 τ] :
    (@nhds X (mixedTopology 𝕜 τ) 0).HasBasis (fun U : ℕ → Set X ↦ ∀ k, U k ∈ @nhds X τ 0)
      wiwegerSet := by
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let _ : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X
  have _ : IsHausdorffLCS ℝ τ := hτ.toReal
  have _ : LocallyConvexSpace 𝕜 (WithLinTop τ) := lcs_of_real
  have hbasis_q : (@nhds X (mixedTopology 𝕜 τ) 0).HasBasis
      (fun q : Seminorm 𝕜 X ↦ q ∈ mixedSeminorms 𝕜 τ) (fun q ↦ q.ball 0 1) :=
    (PolynormableSpace.hasBasis_zero_ball 𝕜 (WithLinTop (mixedTopology 𝕜 τ))).to_hasBasis
      (fun q hq ↦ ⟨q.comp (toWithLinTop 𝕜 (mixedTopology 𝕜 τ)).toLinearMap,
        (continuous_seminorm_mixedTopology_iff (τ := τ)).mp hq, Subset.rfl⟩)
      fun q hq ↦ ⟨q.comp (toWithLinTop 𝕜 (mixedTopology 𝕜 τ)).symm.toLinearMap,
        (continuous_seminorm_mixedTopology_iff (τ := τ)).mpr hq, Subset.rfl⟩
  refine hbasis_q.to_hasBasis ?_ ?_
  · intro q hq
    let ε (k : ℕ) : ℝ := ((2 : ℝ) ^ k)⁻¹ * ((1 / 2 : ℝ) ^ (k + 2))
    have hε (k : ℕ) : 0 < ε k := by positivity
    choose p hp_cont hp_le using fun k ↦ hq (ε k) (hε k)
    let U (k : ℕ) : Set X := (p k).ball 0 ((1 / 2 : ℝ) ^ (k + 2))
    refine ⟨U, fun k ↦ Seminorm.ball_mem_nhds (hp_cont k) (by positivity), fun x hx ↦ ?_⟩
    rcases mem_wiwegerSet_iff.mp hx with ⟨N, hxN⟩
    have hbound : ∀ k, ∀ y ∈ U k ∩ Metric.closedBall (0 : X) ((2 : ℝ) ^ k),
        q y ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k y ⟨hyU, hyB⟩ ↦ by
      have hyp : p k y < (1 / 2 : ℝ) ^ (k + 2) := (Seminorm.mem_ball_zero (p k)).mp hyU
      have hy_norm : ‖y‖ ≤ (2 : ℝ) ^ k := by simpa [Metric.mem_closedBall] using hyB
      have hεy : ε k * ‖y‖ ≤ (1 / 2 : ℝ) ^ (k + 2) :=
        (mul_le_mul_of_nonneg_left hy_norm (hε k).le).trans_eq <| by
          dsimp [ε]; rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      linarith [hp_le k y, (show (1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 2) =
        (1 / 2 : ℝ) ^ (k + 1) by ring)]
    have hqN := seminorm_le_of_mem_finset_sum q hbound N hxN
    rw [sum_geometric_half] at hqN
    exact (Seminorm.mem_ball_zero q).mpr (hqN.trans_lt (sub_lt_self 1 (by positivity)))
  · intro U hU
    choose V' hV' hV'U using fun k ↦
      (nhds_hasBasis_absConvex_open 𝕜 (WithLinTop τ)).mem_iff.mp (hU k)
    let V (k : ℕ) : Set X := toWithLinTop 𝕜 τ ⁻¹' V' k
    have hV0 (k : ℕ) : (0 : X) ∈ V k := (hV' k).1
    have hV_bal (k : ℕ) : Balanced 𝕜 (V k) := fun c hc _ hx ↦ by
      rcases hx with ⟨y, hy, rfl⟩; exact (hV' k).2.2.1 c hc ⟨toWithLinTop 𝕜 τ y, hy, rfl⟩
    have hV_conv (k : ℕ) : Convex ℝ (V k) :=
      ((hV' k).2.2.2.lift ℝ).linear_preimage ((toWithLinTop 𝕜 τ).toLinearMap.restrictScalars ℝ)
    let A (k : ℕ) : Set X := V k ∩ Metric.closedBall (0 : X) ((2 : ℝ) ^ k)
    have h0A (k : ℕ) : (0 : X) ∈ A k := ⟨hV0 k, Metric.mem_closedBall_self (by positivity)⟩
    let Ssum (N : ℕ) : Set X := ∑ k ∈ Finset.range N, A k
    have hS_mono : Monotone Ssum := monotone_nat_of_le_succ fun N x hx ↦ by
      rw [show Ssum (N + 1) = Ssum N + A N from Finset.sum_range_succ _ _]
      exact ⟨x, hx, 0, h0A N, add_zero x⟩
    have hS_bal (N : ℕ) : Balanced 𝕜 (Ssum N) := by
      induction N with
      | zero => intro c _; change c • ({0} : Set X) ⊆ {0}; rw [smul_set_singleton, smul_zero]
      | succ N ih =>
        rw [show Ssum (N + 1) = Ssum N + A N from Finset.sum_range_succ _ _]
        exact ih.add ((hV_bal N).inter (balanced_closedBall_zero _))
    have hS_conv (N : ℕ) : Convex ℝ (Ssum N) := by
      induction N with
      | zero => exact convex_singleton 0
      | succ N ih =>
        rw [show Ssum (N + 1) = Ssum N + A N from Finset.sum_range_succ _ _]
        exact ih.add ((hV_conv N).inter (convex_closedBall 0 _))
    let W : Set X := wiwegerSet V
    have hW_sub : W ⊆ wiwegerSet U := iUnion_mono fun N ↦ by
      induction N with
      | zero => rfl
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        exact add_subset_add ih (inter_subset_inter_left _ (hV'U N))
    have hW_bal : Balanced 𝕜 W := balanced_iUnion hS_bal
    have hW_conv : Convex ℝ W := fun x hx y hy a b ha hb hab ↦ by
      rcases mem_iUnion.mp hx with ⟨N₁, hx₁⟩; rcases mem_iUnion.mp hy with ⟨N₂, hy₂⟩
      exact mem_iUnion.mpr ⟨max N₁ N₂, hS_conv _ (hS_mono (le_max_left _ _) hx₁)
        (hS_mono (le_max_right _ _) hy₂) ha hb hab⟩
    have hV0_abs : Absorbent ℝ (V 0) :=
      absorbent_nhds_zero (E := WithLinTop τ) ((hV' 0).2.1.mem_nhds (hV' 0).1)
    have hB0_abs : Absorbent ℝ (Metric.closedBall (0 : X) ((2 : ℝ) ^ 0)) :=
      @absorbent_nhds_zero ℝ X _ _ _ _ UniformSpace.toTopologicalSpace _
        (@Metric.closedBall_mem_nhds X _ 0 1 one_pos)
    have hW_abs : Absorbent ℝ W := fun x ↦
      ((hV0_abs (toWithLinTop 𝕜 τ x)).inter (hB0_abs x)).mono_left (single_subset_wiwegerSet hV0 0)
    let q : Seminorm 𝕜 X := gaugeSeminorm hW_bal hW_conv hW_abs
    have hq_mem : q ∈ mixedSeminorms 𝕜 τ := fun ε hε ↦ by
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
      have hk_inv : ((2 : ℝ) ^ k)⁻¹ ≤ ε := by simpa [one_div_pow] using hk.le
      let s_k : AbsConvexOpenSets 𝕜 (WithLinTop τ) := ⟨V' k, hV' k⟩
      let p_k : Seminorm 𝕜 X :=
        (gaugeSeminormFamily 𝕜 (WithLinTop τ) s_k).comp (toWithLinTop 𝕜 τ).toLinearMap
      refine ⟨p_k, (with_gaugeSeminormFamily (𝕜 := 𝕜) (E := WithLinTop τ)).continuous_seminorm s_k,
        fun x ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
      let r : ℝ := p_k x + ε * ‖x‖ + δ
      have hr_pos : 0 < r := add_pos_of_nonneg_of_pos
        (add_nonneg (apply_nonneg p_k x) (mul_nonneg hε.le (norm_nonneg x))) hδ
      let y : X := (r : 𝕜)⁻¹ • x
      have hyV : y ∈ V k := by
        change toWithLinTop 𝕜 τ y ∈ (s_k : Set (WithLinTop τ))
        rw [← gaugeSeminormFamily_ball (𝕜 := 𝕜) (E := WithLinTop τ) s_k,
          Seminorm.mem_ball_zero (gaugeSeminormFamily 𝕜 (WithLinTop τ) s_k)]
        change p_k ((r : 𝕜)⁻¹ • x) < 1
        rw [map_smul_eq_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hr_pos,
          inv_mul_lt_iff₀ hr_pos, mul_one]; dsimp [r]; linarith [mul_nonneg hε.le (norm_nonneg x)]
      have hyB : y ∈ Metric.closedBall (0 : X) ((2 : ℝ) ^ k) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : ((2 : ℝ) ^ k)⁻¹ * ‖y‖ < 1 := calc
          ((2 : ℝ) ^ k)⁻¹ * ‖y‖ ≤ ε * ‖y‖ := mul_le_mul_of_nonneg_right hk_inv (norm_nonneg y)
          _ = r⁻¹ * (ε * ‖x‖) := by
            dsimp [y]; rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hr_pos]; ring
          _ < r⁻¹ * r := mul_lt_mul_of_pos_left
            (by dsimp [r]; linarith [apply_nonneg p_k x]) (inv_pos.mpr hr_pos)
          _ = 1 := inv_mul_cancel₀ hr_pos.ne'
        exact ((inv_mul_lt_iff₀ (by positivity)).mp h1).le.trans (by simp)
      have hxr : (r : ℝ) • y = x := by
        dsimp [y]; rw [← algebraMap_smul 𝕜 r, RCLike.algebraMap_eq_ofReal,
          smul_inv_smul₀ (RCLike.ofReal_ne_zero.mpr hr_pos.ne') x]
      exact gauge_le_of_mem hr_pos.le ⟨y, single_subset_wiwegerSet hV0 k ⟨hyV, hyB⟩, hxr⟩
    refine ⟨q, hq_mem, fun x hx ↦ hW_sub (setOfPred_gauge_lt_one_subset_self hW_conv
      (single_subset_wiwegerSet hV0 0 (h0A 0)) hW_abs ((Seminorm.mem_ball_zero q).mp hx))⟩

end MixedTopology

/-! ### Wiweger's five-part theorem on Saks spaces -/

namespace SaksSpace
section WiwegerTheorems

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] (S : SaksSpace 𝕜 X)

/-- Wiweger's mixed topology `γ[‖·‖, S.coarseTopology]` on a Saks space `S`. -/
@[expose, instance_reducible]
def mixedTopology : TopologicalSpace X := LocallyConvex.mixedTopology 𝕜 S.coarseTopology

theorem mixedTopology_def : S.mixedTopology = LocallyConvex.mixedTopology 𝕜 S.coarseTopology := by
  rfl

/-- The underlying vector space `X` equipped with Wiweger's mixed topology `S.mixedTopology`. -/
abbrev Mixed : Type v := WithLinTop S.mixedTopology

/-- Topological additive group structure on `S.Mixed`. -/
instance instIsTopologicalAddGroupSaksMixed : IsTopologicalAddGroup S.Mixed :=
  instIsTopologicalAddGroupMixed S.coarseTopology

/-- Continuous `𝕜`-scalar action on `S.Mixed`. -/
instance instContinuousSMulSaksMixed : ContinuousSMul 𝕜 S.Mixed :=
  instContinuousSMulMixed S.coarseTopology

/-- Polynormability over `𝕜` on `S.Mixed`. -/
instance instPolynormableSpaceSaksMixed : PolynormableSpace 𝕜 S.Mixed :=
  instPolynormableSpaceMixed S.coarseTopology

/-- The Banach norm topology on `X` is finer than `S.mixedTopology`. -/
theorem norm_le_mixed : (UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤ S.mixedTopology :=
  (@continuous_id_iff_le X UniformSpace.toTopologicalSpace S.mixedTopology).mp <| by
    have hws := (isSeminormSystem_mixedSeminorms 𝕜 S.coarseTopology).withSeminorms
    refine hws.continuous_normedSpace_dom X (toWithLinTop 𝕜 S.mixedTopology).toLinearMap fun q ↦ ?_
    obtain ⟨p, hp, hle⟩ := q.property 1 one_pos
    have hcont_to := (@continuous_id_iff_le X UniformSpace.toTopologicalSpace
      S.coarseTopology).mpr S.norm_le_coarse
    obtain ⟨C, _, hC⟩ := Seminorm.bound_of_continuous_normedSpace p
      (@Continuous.comp X S.Coarse ℝ UniformSpace.toTopologicalSpace S.coarseTopology _ _ _
        hp hcont_to)
    refine ⟨(C + 1).toNNReal, fun x ↦ ?_⟩
    change q.val x ≤ (C + 1).toNNReal * ‖x‖; rw [Real.coe_toNNReal _ (by positivity)]
    linarith [hle x, hC x]

/-- `S.mixedTopology` is finer than `S.coarseTopology`. -/
theorem mixed_le_coarse : S.mixedTopology ≤ S.coarseTopology := by
  rw [mixedTopology_def]
  exact (@continuous_id_iff_le X (LocallyConvex.mixedTopology 𝕜 S.coarseTopology)
    S.coarseTopology).mp <|
    (isSeminormSystem_mixedSeminorms 𝕜 S.coarseTopology).withSeminorms.continuous_of_isBounded
      (PolynormableSpace.withSeminorms 𝕜 S.Coarse)
      ((toWithLinTop 𝕜 S.coarseTopology).toLinearMap.comp
        (toWithLinTop 𝕜 (LocallyConvex.mixedTopology 𝕜 S.coarseTopology)).symm.toLinearMap)
      fun p ↦ ⟨{⟨p.val.comp (toWithLinTop 𝕜 S.coarseTopology).toLinearMap,
        mem_mixedSeminorms_of_continuous p.property⟩}, 1, fun x ↦ by simp⟩

/-- `S.mixedTopology` makes `X` a Hausdorff locally convex TVS over `𝕜`. -/
instance isHausdorffLCS_mixed : IsHausdorffLCS 𝕜 S.mixedTopology :=
  ⟨S.instIsTopologicalAddGroupSaksMixed, S.instContinuousSMulSaksMixed,
    S.instPolynormableSpaceSaksMixed,
    t2Space_antitone S.mixed_le_coarse S.isHausdorffLCS_coarse.toT2Space⟩

/-- Hausdorff separation on `S.Mixed`. -/
instance instT2SpaceSaksMixed : T2Space S.Mixed := S.isHausdorffLCS_mixed.toT2Space

/-- Real scalar continuity on `S.Mixed` when `X` has a compatible `ℝ`-module structure. -/
instance instContinuousSMulRealSaksMixed [Module ℝ X] [IsScalarTower ℝ 𝕜 X] :
    ContinuousSMul ℝ S.Mixed := S.isHausdorffLCS_mixed.toReal.toContinuousSMul

/-- Real local convexity on `S.Mixed` when `X` has a compatible `ℝ`-module structure. -/
instance instLocallyConvexSpaceRealSaksMixed [Module ℝ X] [IsScalarTower ℝ 𝕜 X] :
    LocallyConvexSpace ℝ S.Mixed :=
  (PolynormableSpace.withSeminorms 𝕜 S.Mixed).toLocallyConvexSpace

/-- **Wiweger Theorem (a1)**: `S.mixedTopology` and `S.coarseTopology` agree on norm-bounded
sets. -/
theorem induced_mixedTopology_eq_coarse_of_isBounded {B : Set X} (hB : Bornology.IsBounded B) :
    TopologicalSpace.induced (Subtype.val : B → X) S.mixedTopology =
      TopologicalSpace.induced (Subtype.val : B → X) S.coarseTopology := by
  refine le_antisymm (induced_mono S.mixed_le_coarse) ((le_iff_nhds _ _).mpr fun x₀ ↦ ?_)
  rw [@nhds_induced X B S.coarseTopology Subtype.val x₀,
    @nhds_induced X B S.mixedTopology Subtype.val x₀]
  intro W hW; obtain ⟨V, hV_nhds, hVW⟩ := mem_comap.mp hW
  have hsys := isSeminormSystem_mixedSeminorms 𝕜 S.coarseTopology
  obtain ⟨s, r, hr_pos, hsrV⟩ :=
    (hsys.withSeminorms.mem_nhds_iff (toWithLinTop 𝕜 S.mixedTopology x₀.val) V).mp hV_nhds
  obtain ⟨q, hq_mem, hsq⟩ := exists_mem_ge_finset_sup hsys.nonempty hsys.directedOn s
  obtain ⟨C, hC⟩ := hB.exists_norm_le; let M : ℝ := max (2 * C + 1) 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨p, hp_cont, hp_le⟩ := hq_mem (r / (2 * M)) (div_pos hr_pos (by positivity))
  refine mem_comap.mpr ⟨p.ball x₀.val (r / 2), ?_,
    fun x hx ↦ hVW (hsrV ((Seminorm.mem_ball _).mpr ?_))⟩
  · let c₀ : S.Coarse := toWithLinTop 𝕜 S.coarseTopology x₀.val
    have hp_sub : Continuous (fun y : S.Coarse ↦
        p ((toWithLinTop 𝕜 S.coarseTopology).symm (y - c₀))) :=
      (show Continuous (p.comp (toWithLinTop 𝕜 S.coarseTopology).symm.toLinearMap) from
        hp_cont).comp (continuous_id.sub continuous_const)
    exact (isOpen_Iio.preimage hp_sub).mem_nhds (x := c₀) (by simp [c₀, half_pos hr_pos])
  · have hnorm_sub : ‖x.val - x₀.val‖ ≤ M := (norm_sub_le x.val x₀.val).trans
      ((by linarith [hC x.val x.property, hC x₀.val x₀.property] : ‖x.val‖ + ‖x₀.val‖ ≤
        2 * C + 1).trans
        (le_max_left _ _))
    have hpx : p (x.val - x₀.val) < r / 2 := (Seminorm.mem_ball p).mp hx
    have hεM : (r / (2 * M)) * ‖x.val - x₀.val‖ ≤ r / 2 :=
      (mul_le_mul_of_nonneg_left hnorm_sub (div_nonneg hr_pos.le (by positivity))).trans_eq
        (by field_simp [hM_pos.ne'])
    exact (hsq (x.val - x₀.val)).trans_lt
      ((hp_le (x.val - x₀.val)).trans_lt ((add_lt_add_of_lt_of_le hpx hεM).trans_eq (add_halves r)))

omit [NormedSpace 𝕜 X] [CompleteSpace X] in
private lemma sum_halving_subset {W : ℕ → Set X} (h0 : ∀ n, (0 : X) ∈ W n)
    (hadd : ∀ n, W (n + 1) + W (n + 1) ⊆ W n) :
    ∀ (N m : ℕ), ∑ k ∈ Finset.range N, W (m + k + 1) ⊆ W m
  | 0, m => by rw [Finset.range_zero, Finset.sum_empty]; exact singleton_subset_iff.mpr (h0 m)
  | N + 1, m => by
    rw [Finset.sum_range_succ']
    have hshift : (∑ k ∈ Finset.range N, W (m + (k + 1) + 1)) =
        ∑ k ∈ Finset.range N, W ((m + 1) + k + 1) :=
      Finset.sum_congr rfl fun k _ ↦ by ring_nf
    rw [hshift, add_comm]
    exact (add_subset_add Subset.rfl (sum_halving_subset h0 hadd N (m + 1))).trans (hadd m)

/-- **Wiweger Theorem (a2 — Universal Property)**: `S.mixedTopology` is the finest additive-group
topology `υ` coinciding with `S.coarseTopology` on norm-bounded sets. -/
theorem mixedTopology_le_of_eq_on_bounded {υ : TopologicalSpace X}
    (hυ : @IsTopologicalAddGroup X υ _)
    (heq : ∀ B : Set X, Bornology.IsBounded B →
      TopologicalSpace.induced (Subtype.val : B → X) υ =
        TopologicalSpace.induced (Subtype.val : B → X) S.coarseTopology) :
    S.mixedTopology ≤ υ := by
  have hυ_grp : IsTopologicalAddGroup (WithLinTop υ) := hυ
  have : ContinuousAdd (WithLinTop υ) := hυ_grp.toContinuousAdd
  have hnhds : @nhds X S.mixedTopology 0 ≤ @nhds X υ 0 := fun V hV ↦ by
    have hsplit (U : Set X) (hU : U ∈ @nhds X υ 0) :
        ∃ U' : Set X, U' ∈ @nhds X υ 0 ∧ U' + U' ⊆ U := by
      obtain ⟨U', hU'_open, hU'_zero, hU'_add⟩ :=
        exists_open_nhds_zero_add_subset (M := WithLinTop υ) (show U ∈ 𝓝 (0 : WithLinTop υ) from hU)
      exact ⟨U', hU'_open.mem_nhds hU'_zero, hU'_add⟩
    choose next hnext_nhds hnext_add using fun (U : {W : Set X // W ∈ @nhds X υ 0}) ↦
      hsplit U.val U.property
    let Wseq : ℕ → {W : Set X // W ∈ @nhds X υ 0} :=
      Nat.rec ⟨V, hV⟩ fun _ Wn ↦ ⟨next Wn, hnext_nhds Wn⟩
    have hW0 (n : ℕ) : (0 : X) ∈ (Wseq n).val := @mem_of_mem_nhds X υ 0 _ (Wseq n).property
    have hball_eq (k : ℕ) : ∃ U_k ∈ @nhds X S.coarseTopology 0,
        U_k ∩ Metric.closedBall (0 : X) ((2 : ℝ) ^ k) ⊆ (Wseq (k + 1)).val := by
      let B_k : Set X := Metric.closedBall (0 : X) ((2 : ℝ) ^ k)
      let z₀ : B_k := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
      have hWk_ind : Subtype.val ⁻¹' (Wseq (k + 1)).val ∈
          @nhds B_k (TopologicalSpace.induced Subtype.val υ) z₀ := by
        rw [@nhds_induced X B_k υ Subtype.val z₀]
        exact ⟨(Wseq (k + 1)).val, (Wseq (k + 1)).property, rfl.subset⟩
      rw [heq B_k Metric.isBounded_closedBall,
        @nhds_induced X B_k S.coarseTopology Subtype.val z₀] at hWk_ind
      obtain ⟨U_k, hUk_nhds, hUk_sub⟩ := mem_comap.mp hWk_ind
      exact ⟨U_k, hUk_nhds, fun x ⟨hxU, hxB⟩ ↦ hUk_sub (a := ⟨x, hxB⟩) hxU⟩
    choose U hU_nhds hU_sub using hball_eq
    have hsum_sub (N : ℕ) :
        (∑ k ∈ Finset.range N, (U k ∩ Metric.closedBall (0 : X) ((2 : ℝ) ^ k))) ⊆
          ∑ k ∈ Finset.range N, (Wseq (k + 1)).val := by
      induction N with
      | zero => rfl
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]; exact add_subset_add ih (hU_sub N)
    refine Filter.mem_of_superset
      ((hasBasis_nhds_zero_mixedTopology_wiwegerSet 𝕜 S.coarseTopology).mem_of_mem hU_nhds)
      fun x hx ↦ ?_
    rcases mem_wiwegerSet_iff.mp hx with ⟨N, hxN⟩
    have hV_sub := sum_halving_subset hW0 (fun n ↦ hnext_add (Wseq n)) N 0
    simp only [zero_add] at hV_sub; exact hV_sub (hsum_sub N hxN)
  let hom : S.Mixed →+ WithLinTop υ := AddMonoidHom.id X
  exact (@continuous_id_iff_le X S.mixedTopology υ).mp <|
    continuous_of_continuousAt_zero hom (show Tendsto hom (𝓝 0) (𝓝 (hom 0)) from hnhds)

/-- **Wiweger Theorem (b1)**: a seminorm `q` on `X` is `S.mixedTopology`-continuous iff its
restriction to `Metric.closedBall (0 : X) 1` is `S.coarseTopology`-continuous at `0`. -/
theorem continuous_seminorm_mixedTopology_iff_continuousAt_zero_closedBall {q : Seminorm 𝕜 X} :
    @Continuous X ℝ S.mixedTopology _ q ↔
      @ContinuousAt (Metric.closedBall (0 : X) 1) ℝ
        (TopologicalSpace.induced Subtype.val S.coarseTopology) _
        (fun x ↦ q x.val) ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := by
  let B₁ : Set X := Metric.closedBall (0 : X) 1
  let z₀ : B₁ := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  constructor
  · intro hq
    change Tendsto (fun x : B₁ ↦ q x.val)
      (@nhds B₁ (TopologicalSpace.induced Subtype.val S.coarseTopology) z₀) (𝓝 (q 0))
    rw [← S.induced_mixedTopology_eq_coarse_of_isBounded Metric.isBounded_closedBall,
      @nhds_induced X B₁ S.mixedTopology Subtype.val z₀]
    exact ((show Continuous (q.comp (toWithLinTop 𝕜 S.mixedTopology).symm.toLinearMap) from
      hq).tendsto (toWithLinTop 𝕜 S.mixedTopology 0)).comp tendsto_comap
  · intro hq_at
    rw [mixedTopology_def, continuous_seminorm_mixedTopology_iff, mem_mixedSeminorms_iff]
    have hq_norm_at : @ContinuousAt B₁ ℝ
        (TopologicalSpace.induced Subtype.val UniformSpace.toTopologicalSpace) _
        (fun x : B₁ ↦ q x.val) z₀ := hq_at.mono_left (nhds_mono (induced_mono S.norm_le_coarse))
    have hpre_norm := hq_norm_at (Iio_mem_nhds (show q z₀.val < 1 by simp [z₀]))
    rw [@nhds_induced X B₁ UniformSpace.toTopologicalSpace Subtype.val z₀] at hpre_norm
    obtain ⟨V₀, hV₀_nhds, hV₀_sub⟩ := mem_comap.mp hpre_norm
    obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.mem_nhds_iff.mp hV₀_nhds
    have hq_norm_cont : @Continuous X ℝ UniformSpace.toTopologicalSpace _ q :=
      Seminorm.continuous (r := 1) <| Filter.mem_of_superset
        (Metric.ball_mem_nhds 0 (lt_min hδ₀_pos one_pos)) fun y hy ↦
          (Seminorm.mem_ball_zero q).mpr <| hV₀_sub
            (a := ⟨y, Metric.mem_closedBall.mpr
              ((Metric.mem_ball.mp hy).le.trans (min_le_right _ _))⟩)
            (hδ₀_ball (Metric.mem_ball.mpr ((Metric.mem_ball.mp hy).trans_le (min_le_left _ _))))
    obtain ⟨M, hM_pos, hM⟩ := Seminorm.bound_of_continuous_normedSpace q hq_norm_cont
    intro ε hε
    have hpre_τ := hq_at (Iio_mem_nhds (show q z₀.val < ε by simpa [z₀] using hε))
    rw [@nhds_induced X B₁ S.coarseTopology Subtype.val z₀] at hpre_τ
    obtain ⟨U, hU_nhds, hU_sub⟩ := mem_comap.mp hpre_τ
    have hsys := S.isNormingSeminormSystem_canonicalSeminorms.isSeminormSystem
    obtain ⟨s, δ, hδ_pos, hsU⟩ := (hsys.withSeminorms.mem_nhds_iff 0 U).mp hU_nhds
    obtain ⟨p, hp_mem, hsp⟩ := exists_mem_ge_finset_sup hsys.nonempty hsys.directedOn s
    let C : ℝ≥0 := (M / δ).toNNReal
    refine ⟨C • p, (show Continuous (p.comp (toWithLinTop 𝕜 S.coarseTopology).symm.toLinearMap)
      from hp_mem.1).const_smul C, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : X := (‖x‖ : 𝕜)⁻¹ • x
      have hy_B₁ : y ∈ B₁ := by
        simp [B₁, y, Metric.mem_closedBall, norm_smul, inv_mul_cancel₀ hx_pos.ne']
      by_cases hpy : p y < δ
      · have hqy : q y < ε := hU_sub (a := ⟨y, hy_B₁⟩)
          (hsU ((Seminorm.mem_ball_zero _).mpr ((hsp y).trans_lt hpy)))
        have hqx : q x = ‖x‖ * q y := by
          have h1 : q y = ‖x‖⁻¹ * q x := by simp [y, map_smul_eq_mul]
          rw [h1, mul_inv_cancel_left₀ hx_pos.ne']
        exact (hqx ▸ mul_comm ‖x‖ (q y) ▸ mul_le_mul_of_nonneg_right hqy.le hx_pos.le).trans
          (le_add_of_nonneg_left (apply_nonneg (C • p) x))
      · push Not at hpy
        have hp_scale : δ * ‖x‖ ≤ p x :=
          (le_inv_mul_iff₀' hx_pos).mp (by simpa [y, map_smul_eq_mul] using hpy)
        have hle2 : q x ≤ (C • p) x := by
          change q x ≤ (M / δ).toNNReal * p x
          rw [Real.coe_toNNReal _ (div_nonneg hM_pos.le hδ_pos.le)]
          calc q x ≤ M * ‖x‖ := hM x
            _ = (M / δ) * (δ * ‖x‖) := by field_simp [hδ_pos.ne']
            _ ≤ (M / δ) * p x := mul_le_mul_of_nonneg_left hp_scale (div_nonneg hM_pos.le hδ_pos.le)
        exact hle2.trans (le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg x)))

/-- **Wiweger Theorem (b2)**: for any generating seminorm system `Γ` of `S.coarseTopology`, `q` is
`S.mixedTopology`-continuous iff `∀ ε > 0, ∃ p ∈ Γ, ∃ C : ℝ≥0, ∀ x, q x ≤ C * p x + ε * ‖x‖`. -/
theorem continuous_seminorm_mixedTopology_iff_forall_le {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsSeminormSystem 𝕜 S.coarseTopology Γ) {q : Seminorm 𝕜 X} :
    @Continuous X ℝ S.mixedTopology _ q ↔
      ∀ ε : ℝ, 0 < ε → ∃ p ∈ Γ, ∃ C : ℝ≥0, ∀ x : X, q x ≤ C * p x + ε * ‖x‖ := by
  rw [mixedTopology_def, continuous_seminorm_mixedTopology_iff, mem_mixedSeminorms_iff]
  refine ⟨fun hq ε hε ↦ ?_, fun hq ε hε ↦ ?_⟩
  · obtain ⟨p₀, hp₀, hle⟩ := hq ε hε; obtain ⟨p, hp, C, hp₀C⟩ := hΓ.continuous_seminorm_iff.mp hp₀
    exact ⟨p, hp, C, fun x ↦ by have h1 : p₀ x ≤ C * p x := hp₀C x; linarith [hle x]⟩
  · obtain ⟨p, hp, C, hle⟩ := hq ε hε
    exact ⟨C • p, (show Continuous (p.comp (toWithLinTop 𝕜 S.coarseTopology).symm.toLinearMap) from
      hΓ.continuous_of_mem hp).const_smul C, hle⟩

/-- **Wiweger Theorem (c1)**: `B ⊆ X` is von Neumann bounded in `S.Mixed` iff norm-bounded. -/
theorem isVonNBounded_mixed_iff_isBounded {B : Set X} :
    Bornology.IsVonNBounded 𝕜 (toWithLinTop 𝕜 S.mixedTopology '' B) ↔ Bornology.IsBounded B := by
  have hws := (isSeminormSystem_mixedSeminorms 𝕜 S.coarseTopology).withSeminorms
  constructor
  · rw [S.mixedTopology_def]; intro hvon; by_contra hnot_bdd
    have hunbdd (R : ℝ) : ∃ x ∈ B, R < ‖x‖ := by
      by_contra hR; push Not at hR
      exact hnot_bdd ((NormedSpace.isVonNBounded_iff 𝕜).mp
        ((NormedSpace.isVonNBounded_iff' 𝕜).mpr ⟨R, hR⟩))
    have hnorming := S.isNormingSeminormSystem_canonicalSeminorms
    choose x hxB hx_gt using fun n : ℕ ↦ hunbdd ((n + 1 : ℝ) ^ 2)
    choose p hp_mem hp_gt using fun n : ℕ ↦ hnorming.exists_lt_of_lt_norm (hx_gt n)
    have hterm_bdd (y : X) : BddAbove (Set.range fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * p n y) := ⟨‖y‖, by
      rintro _ ⟨n, rfl⟩
      have hn1 : (1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hn1) (apply_nonneg _ _)).trans
        (by simpa using (hp_mem n).2 y)⟩
    let q : Seminorm 𝕜 X := Seminorm.ofSMulLE (𝕜 := 𝕜)
      (fun y ↦ sSup (Set.range fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * p n y)) (by simp)
      (fun y₁ y₂ ↦ csSup_le (range_nonempty _) <| by
        rintro _ ⟨n, rfl⟩; dsimp only
        have hadd : ((n + 1 : ℝ))⁻¹ * p n (y₁ + y₂) ≤
            ((n + 1 : ℝ))⁻¹ * p n y₁ + ((n + 1 : ℝ))⁻¹ * p n y₂ := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (map_add_le_add _ _ _) (by positivity)
        exact hadd.trans (add_le_add (le_csSup (hterm_bdd y₁) (mem_range_self n))
          (le_csSup (hterm_bdd y₂) (mem_range_self n))))
      (fun c y ↦ csSup_le (range_nonempty _) <| by
        rintro _ ⟨n, rfl⟩; dsimp only; rw [map_smul_eq_mul, ← mul_assoc, mul_comm _ ‖c‖, mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_csSup (hterm_bdd y) (mem_range_self n)) (norm_nonneg c))
    have hq_mem : q ∈ mixedSeminorms 𝕜 S.coarseTopology := fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
      have hN_inv : ((N + 1 : ℝ))⁻¹ ≤ ε :=
        (inv_le_comm₀ hε (by positivity)).mp (hN.trans (lt_add_one _)).le
      have hP_cont (M : ℕ) : Continuous (((Finset.range M).sup p).comp
          (toWithLinTop 𝕜 S.coarseTopology).symm.toLinearMap) := by
        induction M with
        | zero =>
          change Continuous (fun _ : S.Coarse ↦ ((Finset.range 0).sup p) _)
          simp only [Finset.range_zero, Finset.sup_empty, Seminorm.bot_eq_zero]
          exact continuous_const
        | succ M ih =>
          change Continuous (fun y : S.Coarse ↦ ((Finset.range (M + 1)).sup p)
            ((toWithLinTop 𝕜 S.coarseTopology).symm y))
          simp only [Finset.range_add_one, Finset.sup_insert, Seminorm.sup_apply]
          exact (show Continuous ((p M).comp (toWithLinTop 𝕜 S.coarseTopology).symm.toLinearMap)
            from (hp_mem M).1).max ih
      refine ⟨(Finset.range N).sup p, hP_cont N, fun y ↦ csSup_le (range_nonempty _) ?_⟩
      rintro _ ⟨n, rfl⟩
      by_cases hn : n < N
      · have hn1 : (1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        have hleP : p n y ≤ ((Finset.range N).sup p) y :=
          (Finset.le_sup (f := p) (Finset.mem_range.mpr hn)) y
        exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hn1) (apply_nonneg _ _)).trans
          (by linarith [mul_nonneg hε.le (norm_nonneg y)])
      · push Not at hn
        have hn_inv : ((n + 1 : ℝ))⁻¹ ≤ ε :=
          (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN_inv
        exact (mul_le_mul hn_inv ((hp_mem n).2 y) (apply_nonneg _ _) hε.le).trans
          (le_add_of_nonneg_left (apply_nonneg ((Finset.range N).sup p) y))
    obtain ⟨r, _, hr_bdd⟩ := (hws.isVonNBounded_iff_finset_seminorm_bounded.mp hvon) {⟨q, hq_mem⟩}
    obtain ⟨n, hn⟩ := exists_nat_gt r; have hpos : (0 : ℝ) < n + 1 := by positivity
    have hqx : (n + 1 : ℝ) < q (x n) :=
      ((lt_inv_mul_iff₀ hpos).mpr ((sq (n + 1 : ℝ)).symm ▸ hp_gt n)).trans_le
        (le_csSup (hterm_bdd (x n)) (mem_range_self n))
    have hlt_r : q (x n) < r := by
      simpa [Finset.sup_singleton] using hr_bdd _ (mem_image_of_mem _ (hxB n))
    linarith
  · intro hB
    let L : X →L[𝕜] S.Mixed :=
      { toLinearMap := (toWithLinTop 𝕜 S.mixedTopology).toLinearMap
        cont := (@continuous_id_iff_le X UniformSpace.toTopologicalSpace S.mixedTopology).mpr
          S.norm_le_mixed }
    exact ((NormedSpace.isVonNBounded_iff 𝕜).mpr hB).image L

/-- **Wiweger Theorem (c2)**: `u : ℕ → X` converges to `x` in `S.mixedTopology` iff its range is
norm-bounded and `u` converges to `x` in `S.coarseTopology`. -/
theorem tendsto_mixedTopology_iff {u : ℕ → X} {x : X} :
    Tendsto u atTop (@nhds X S.mixedTopology x) ↔
      Bornology.IsBounded (Set.range u) ∧ Tendsto u atTop (@nhds X S.coarseTopology x) := by
  constructor
  · intro hu
    have hvon := (show Tendsto (toWithLinTop 𝕜 S.mixedTopology ∘ u) atTop
      (𝓝 (toWithLinTop 𝕜 S.mixedTopology x)) from hu).isVonNBounded_range 𝕜
    rw [Set.range_comp] at hvon
    exact ⟨S.isVonNBounded_mixed_iff_isBounded.mp hvon, hu.mono_right (nhds_mono S.mixed_le_coarse)⟩
  · rintro ⟨hbdd, hu_coarse⟩
    let B : Set X := insert x (Set.range u)
    let uB : ℕ → B := fun n ↦ ⟨u n, mem_insert_of_mem x (mem_range_self n)⟩
    let xB : B := ⟨x, mem_insert x _⟩
    have huB : Tendsto uB atTop
        (@nhds B (TopologicalSpace.induced Subtype.val S.coarseTopology) xB) := by
      rw [@nhds_induced X B S.coarseTopology Subtype.val xB, tendsto_comap_iff]; exact hu_coarse
    rw [← S.induced_mixedTopology_eq_coarse_of_isBounded (hbdd.insert x),
      @nhds_induced X B S.mixedTopology Subtype.val xB, tendsto_comap_iff] at huB
    exact huB

/-- **Wiweger Theorem (d1)**: idempotence `mixedTopology 𝕜 S.mixedTopology = S.mixedTopology`. -/
@[simp] theorem mixedTopology_mixedTopology :
    LocallyConvex.mixedTopology 𝕜 S.mixedTopology = S.mixedTopology :=
  mixedTopology_idem 𝕜 S.coarseTopology

/-- The canonical norming seminorm system of `S.mixedTopology`. -/
def mixedCanonicalSeminorms : Set (Seminorm 𝕜 X) :=
  {q : Seminorm 𝕜 X | @Continuous X ℝ S.mixedTopology _ q ∧ ∀ x : X, q x ≤ ‖x‖}

theorem mixedCanonicalSeminorms_def : S.mixedCanonicalSeminorms =
    {q : Seminorm 𝕜 X | @Continuous X ℝ S.mixedTopology _ q ∧ ∀ x : X, q x ≤ ‖x‖} := by rfl

@[simp, grind =] theorem mem_mixedCanonicalSeminorms_iff {q : Seminorm 𝕜 X} :
    q ∈ S.mixedCanonicalSeminorms ↔
      @Continuous X ℝ S.mixedTopology _ q ∧ ∀ x : X, q x ≤ ‖x‖ := by rfl

/-- **Wiweger Theorem (d2)**: `S.mixedCanonicalSeminorms` norms `S.mixedTopology`. -/
theorem isNormingSeminormSystem_mixedCanonicalSeminorms :
    IsNormingSeminormSystem 𝕜 S.mixedTopology S.mixedCanonicalSeminorms := by
  have hsys := isSeminormSystem_canonicalSet (𝕜 := 𝕜) S.norm_le_mixed
  have hcan := S.isNormingSeminormSystem_canonicalSeminorms
  have hsub : S.canonicalSeminorms ⊆ S.mixedCanonicalSeminorms := fun p hp ↦
    ⟨@Continuous.comp S.Mixed S.Coarse ℝ S.mixedTopology S.coarseTopology _ _ _ hp.1
      ((@continuous_id_iff_le X S.mixedTopology S.coarseTopology).mpr S.mixed_le_coarse), hp.2⟩
  refine ⟨hsys, fun q hq ↦ hq.2, fun x ↦ le_antisymm
    (csSup_le (hsys.nonempty.image _) <| by rintro _ ⟨q, hq, rfl⟩; exact hq.2 x) ?_⟩
  rw [← hcan.2.2 x]
  exact csSup_le_csSup ⟨‖x‖, by rintro _ ⟨q, hq, rfl⟩; exact hq.2 x⟩
    (hcan.isSeminormSystem.nonempty.image _) (image_mono hsub)

/-- **Wiweger Theorem (d3)**: `(X, ‖·‖, S.mixedTopology)` is itself a Saks space. -/
def toMixedSaks : SaksSpace 𝕜 X :=
  ⟨S.mixedTopology, S.isHausdorffLCS_mixed, S.norm_le_mixed,
    ⟨S.mixedCanonicalSeminorms, S.isNormingSeminormSystem_mixedCanonicalSeminorms⟩⟩

@[simp] theorem toMixedSaks_coarseTopology : S.toMixedSaks.coarseTopology = S.mixedTopology := by
  rfl

/-! ### Part (e): Strong dual of `S.Mixed` as the norm closure of `StrongDual 𝕜 S.Coarse` -/

/-- Canonical continuous linear identity map `(X, ‖·‖) →L[𝕜] S.Mixed`. -/
def toMixedCLM : X →L[𝕜] S.Mixed :=
  ⟨(toWithLinTop 𝕜 S.mixedTopology).toLinearMap,
    (@continuous_id_iff_le X UniformSpace.toTopologicalSpace S.mixedTopology).mpr S.norm_le_mixed⟩

theorem toMixedCLM_def :
    (S.toMixedCLM : X →ₗ[𝕜] S.Mixed) = (toWithLinTop 𝕜 S.mixedTopology).toLinearMap := by rfl

@[simp, grind =] theorem toMixedCLM_apply (x : X) :
    S.toMixedCLM x = toWithLinTop 𝕜 S.mixedTopology x := by rfl

/-- Canonical continuous linear identity map `(X, ‖·‖) →L[𝕜] S.Coarse`. -/
def toCoarseCLM : X →L[𝕜] S.Coarse :=
  ⟨(toWithLinTop 𝕜 S.coarseTopology).toLinearMap,
    (@continuous_id_iff_le X UniformSpace.toTopologicalSpace S.coarseTopology).mpr S.norm_le_coarse⟩

theorem toCoarseCLM_def :
    (S.toCoarseCLM : X →ₗ[𝕜] S.Coarse) = (toWithLinTop 𝕜 S.coarseTopology).toLinearMap := by rfl

@[simp, grind =] theorem toCoarseCLM_apply (x : X) :
    S.toCoarseCLM x = toWithLinTop 𝕜 S.coarseTopology x := by rfl

/-- Canonical continuous linear identity map `S.Mixed →L[𝕜] S.Coarse`. -/
def mixedToCoarseCLM : S.Mixed →L[𝕜] S.Coarse :=
  ⟨(toWithLinTop 𝕜 S.coarseTopology).toLinearMap.comp
      (toWithLinTop 𝕜 S.mixedTopology).symm.toLinearMap,
    (@continuous_id_iff_le X S.mixedTopology S.coarseTopology).mpr S.mixed_le_coarse⟩

theorem mixedToCoarseCLM_def : (S.mixedToCoarseCLM : S.Mixed →ₗ[𝕜] S.Coarse) =
    (toWithLinTop 𝕜 S.coarseTopology).toLinearMap.comp
      (toWithLinTop 𝕜 S.mixedTopology).symm.toLinearMap := by rfl

@[simp, grind =] theorem mixedToCoarseCLM_apply (x : S.Mixed) : S.mixedToCoarseCLM x =
    toWithLinTop 𝕜 S.coarseTopology ((toWithLinTop 𝕜 S.mixedTopology).symm x) := by rfl

/-- Pullback embedding `StrongDual 𝕜 S.Mixed →L[𝕜] StrongDual 𝕜 X` along `S.toMixedCLM`. -/
def mixedDualToNormDual : StrongDual 𝕜 S.Mixed →L[𝕜] StrongDual 𝕜 X :=
  ContinuousLinearMap.precomp 𝕜 S.toMixedCLM

theorem mixedDualToNormDual_def :
    S.mixedDualToNormDual = ContinuousLinearMap.precomp 𝕜 S.toMixedCLM := by rfl

@[simp, grind =] theorem mixedDualToNormDual_apply (φ : StrongDual 𝕜 S.Mixed) (x : X) :
    S.mixedDualToNormDual φ x = φ (toWithLinTop 𝕜 S.mixedTopology x) := by rfl

/-- Pullback embedding `StrongDual 𝕜 S.Coarse →L[𝕜] StrongDual 𝕜 X` along `S.toCoarseCLM`. -/
def coarseDualToNormDual : StrongDual 𝕜 S.Coarse →L[𝕜] StrongDual 𝕜 X :=
  ContinuousLinearMap.precomp 𝕜 S.toCoarseCLM

theorem coarseDualToNormDual_def :
    S.coarseDualToNormDual = ContinuousLinearMap.precomp 𝕜 S.toCoarseCLM := by rfl

@[simp, grind =] theorem coarseDualToNormDual_apply (ψ : StrongDual 𝕜 S.Coarse) (x : X) :
    S.coarseDualToNormDual ψ x = ψ (toWithLinTop 𝕜 S.coarseTopology x) := by rfl

theorem injective_mixedDualToNormDual : Function.Injective S.mixedDualToNormDual := fun _ _ h ↦ by
  ext x; simpa using ContinuousLinearMap.ext_iff.mp h ((toWithLinTop 𝕜 S.mixedTopology).symm x)

private lemma continuous_linear_of_continuous_norm {E : Type v} [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] (g : E →ₗ[𝕜] 𝕜)
    (hg : Continuous fun x : E ↦ ‖g x‖) : Continuous g :=
  continuous_of_continuousAt_zero g.toAddMonoidHom <| by
    change Tendsto g (𝓝 0) (𝓝 (g 0)); rw [map_zero]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa using (hg.continuousAt (x := 0)).tendsto)

private lemma norm_comp_mem_mixedSeminorms (φ : StrongDual 𝕜 S.Mixed) :
    (normSeminorm 𝕜 𝕜).comp (S.mixedDualToNormDual φ).toLinearMap ∈
      mixedSeminorms 𝕜 S.coarseTopology :=
  (continuous_seminorm_mixedTopology_iff (τ := S.coarseTopology)).mp
    (show @Continuous X ℝ (LocallyConvex.mixedTopology 𝕜 S.coarseTopology) _
      ((normSeminorm 𝕜 𝕜).comp (S.mixedDualToNormDual φ).toLinearMap) from φ.continuous.norm)

/-- **Wiweger Theorem (e1 — Strong Dual Uniformity)**: `S.mixedDualToNormDual` is a uniform
embedding of `StrongDual 𝕜 S.Mixed` into `StrongDual 𝕜 X`. -/
theorem isUniformEmbedding_mixedDualToNormDual : IsUniformEmbedding S.mixedDualToNormDual := by
  refine ⟨⟨le_antisymm ?_ S.mixedDualToNormDual.uniformContinuous.le_comap⟩,
    S.injective_mixedDualToNormDual⟩
  rw [uniformity_eq_comap_nhds_zero (StrongDual 𝕜 S.Mixed),
    uniformity_eq_comap_nhds_zero (StrongDual 𝕜 X), comap_comap]
  have hcomp : ((fun p : StrongDual 𝕜 X × StrongDual 𝕜 X ↦ p.2 - p.1) ∘
      fun p : StrongDual 𝕜 S.Mixed × StrongDual 𝕜 S.Mixed ↦
        (S.mixedDualToNormDual p.1, S.mixedDualToNormDual p.2)) =
      S.mixedDualToNormDual ∘ fun p : StrongDual 𝕜 S.Mixed × StrongDual 𝕜 S.Mixed ↦ p.2 - p.1 := by
    ext ⟨φ₁, φ₂⟩ x; simp
  rw [hcomp, ← comap_comap]; refine comap_mono (Filter.le_def.mpr fun U hU ↦ ?_)
  obtain ⟨⟨B, V⟩, ⟨hB_von, hV_nhds⟩, hBV_sub⟩ := (ContinuousLinearMap.hasBasis_nhds_zero
    (𝕜₁ := 𝕜) (E := S.Mixed) (F := 𝕜) (σ := RingHom.id 𝕜)).mem_iff.mp hU
  let B₀ : Set X := (toWithLinTop 𝕜 S.mixedTopology).symm '' B
  have hB₀_von : Bornology.IsVonNBounded 𝕜 B₀ := (NormedSpace.isVonNBounded_iff 𝕜).mpr <|
    S.isVonNBounded_mixed_iff_isBounded.mp (by simpa [B₀, image_image] using hB_von)
  refine Filter.mem_comap.mpr ⟨{f : StrongDual 𝕜 X | ∀ x ∈ B₀, f x ∈ V},
    (ContinuousLinearMap.hasBasis_nhds_zero (𝕜₁ := 𝕜) (E := X) (F := 𝕜)
      (σ := RingHom.id 𝕜)).mem_of_mem (i := (B₀, V)) ⟨hB₀_von, hV_nhds⟩,
    fun φ hφ ↦ hBV_sub fun y hy ↦ ?_⟩
  simpa [B₀] using hφ ((toWithLinTop 𝕜 S.mixedTopology).symm y) (mem_image_of_mem _ hy)

theorem isEmbedding_mixedDualToNormDual : IsEmbedding S.mixedDualToNormDual :=
  S.isUniformEmbedding_mixedDualToNormDual.isEmbedding

/-- **Wiweger Theorem (e2)**: `Set.range S.mixedDualToNormDual` is closed in `StrongDual 𝕜 X`. -/
theorem isClosed_range_mixedDualToNormDual : IsClosed (Set.range S.mixedDualToNormDual) := by
  rw [← closure_subset_iff_isClosed]; intro f hf
  have hqf_mem : (normSeminorm 𝕜 𝕜).comp f.toLinearMap ∈ mixedSeminorms 𝕜 S.coarseTopology :=
    fun ε hε ↦ by
      obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (half_pos hε)
      rw [dist_eq_norm] at hdist
      obtain ⟨p, hp_cont, hp_le⟩ := S.norm_comp_mem_mixedSeminorms φ (ε / 2) (half_pos hε)
      refine ⟨p, hp_cont, fun x ↦ ?_⟩
      have hsub : ‖f x - S.mixedDualToNormDual φ x‖ ≤ (ε / 2) * ‖x‖ :=
        ((f - S.mixedDualToNormDual φ).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right hdist.le (norm_nonneg x))
      have htri : ‖f x‖ ≤ ‖S.mixedDualToNormDual φ x‖ + ‖f x - S.mixedDualToNormDual φ x‖ := by
        simpa [add_sub_cancel] using
          norm_add_le (S.mixedDualToNormDual φ x) (f x - S.mixedDualToNormDual φ x)
      have hφx : ‖S.mixedDualToNormDual φ x‖ ≤ p x + (ε / 2) * ‖x‖ := hp_le x
      change ‖f x‖ ≤ p x + ε * ‖x‖; linarith
  let g : S.Mixed →ₗ[𝕜] 𝕜 := f.toLinearMap.comp (toWithLinTop 𝕜 S.mixedTopology).symm.toLinearMap
  have hcont_norm : Continuous (fun y : S.Mixed ↦ ‖g y‖) :=
    (continuous_seminorm_mixedTopology_iff (τ := S.coarseTopology)).mpr hqf_mem
  exact ⟨⟨g, continuous_linear_of_continuous_norm g hcont_norm⟩, by ext x; rfl⟩

/-- **Wiweger Theorem (e3 — Strong Dual Norm Closure)**: `Set.range S.mixedDualToNormDual` equals
the operator-norm closure of `Set.range S.coarseDualToNormDual` in `StrongDual 𝕜 X`. -/
theorem range_mixedDualToNormDual_eq_closure :
    Set.range S.mixedDualToNormDual = closure (Set.range S.coarseDualToNormDual) := by
  refine Subset.antisymm ?_ (closure_minimal ?_ S.isClosed_range_mixedDualToNormDual)
  · rintro _ ⟨φ, rfl⟩; refine Metric.mem_closure_iff.mpr fun r hr ↦ ?_
    let f : StrongDual 𝕜 X := S.mixedDualToNormDual φ; let ε : ℝ := r / 2
    have hε : 0 < ε := half_pos hr
    obtain ⟨p, hp_cont, hp_le⟩ := S.norm_comp_mem_mixedSeminorms φ ε hε
    let P : Seminorm 𝕜 (X × X) := p.comp (LinearMap.fst 𝕜 X X) +
      ε.toNNReal • (normSeminorm 𝕜 X).comp (LinearMap.snd 𝕜 X X)
    let Δ : Submodule 𝕜 (X × X) := LinearMap.ker (LinearMap.fst 𝕜 X X - LinearMap.snd 𝕜 X X)
    let g₀ : Module.Dual 𝕜 Δ := f.toLinearMap.comp ((LinearMap.fst 𝕜 X X).domRestrict Δ)
    have hg₀_le (z : Δ) : ‖g₀ z‖ ≤ P z.val := by
      have hz : z.val.1 = z.val.2 := sub_eq_zero.mp z.property
      change ‖f z.val.1‖ ≤ p z.val.1 + ε.toNNReal * ‖z.val.2‖
      rw [Real.coe_toNNReal _ hε.le, ← hz]; exact hp_le z.val.1
    obtain ⟨G, hG_ext, hG_le⟩ := Module.Dual.exists_extension_of_le_seminorm Δ g₀ hg₀_le
    let ψ_lin : S.Coarse →ₗ[𝕜] 𝕜 :=
      G.comp ((LinearMap.inl 𝕜 X X).comp (toWithLinTop 𝕜 S.coarseTopology).symm.toLinearMap)
    have hψ_le (y : S.Coarse) : ‖ψ_lin y‖ ≤ p ((toWithLinTop 𝕜 S.coarseTopology).symm y) := by
      simpa [ψ_lin, P] using hG_le ((toWithLinTop 𝕜 S.coarseTopology).symm y, 0)
    have hp_cont' : Continuous (p.comp (toWithLinTop 𝕜 S.coarseTopology).symm.toLinearMap) :=
      hp_cont
    have hψ_norm_cont : Continuous (fun y : S.Coarse ↦ ‖ψ_lin y‖) :=
      Seminorm.continuous_of_le (p := (normSeminorm 𝕜 𝕜).comp ψ_lin) hp_cont' hψ_le
    let ψ : StrongDual 𝕜 S.Coarse :=
      ⟨ψ_lin, continuous_linear_of_continuous_norm ψ_lin hψ_norm_cont⟩
    refine ⟨S.coarseDualToNormDual ψ, ⟨ψ, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    refine (ContinuousLinearMap.opNorm_le_bound _ hε.le fun x ↦ ?_).trans_lt (half_lt_self hr)
    have hdiag : G (x, x) = f x := hG_ext ⟨(x, x), sub_self x⟩
    have hdiff : f x - S.coarseDualToNormDual ψ x = G (0, x) := by
      change f x - G (x, 0) = G (0, x)
      rw [← hdiag, show (x, x) = (x, (0 : X)) + (0, x) by ext <;> simp, map_add,
        add_sub_cancel_left]
    rw [sub_apply, hdiff]
    simpa [P, NNReal.smul_def, Real.coe_toNNReal _ hε.le] using hG_le (0, x)
  · rintro _ ⟨ψ, rfl⟩; exact ⟨ψ.comp S.mixedToCoarseCLM, by ext x; rfl⟩

/-- Submodule form of Wiweger Theorem (e3): the linear range of `S.mixedDualToNormDual` equals
the topological closure of the linear range of `S.coarseDualToNormDual` in `StrongDual 𝕜 X`. -/
theorem range_mixedDualToNormDual_submodule_eq_topologicalClosure :
    LinearMap.range S.mixedDualToNormDual.toLinearMap =
      (LinearMap.range S.coarseDualToNormDual.toLinearMap).topologicalClosure :=
  SetLike.ext' S.range_mixedDualToNormDual_eq_closure

end WiwegerTheorems
end SaksSpace

/-! ### Non-degenerate `ℓ^∞` Saks space and strict topology sandwich benchmark -/

section LpBenchmark

private def lpCoordLinear (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) ∞ →ₗ[ℝ] ℝ :=
  { toFun := fun f ↦ (f : ℕ → ℝ) n, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp] private lemma lpCoordLinear_apply (n : ℕ) (f : lp (fun _ : ℕ ↦ ℝ) ∞) :
    lpCoordLinear n f = (f : ℕ → ℝ) n := rfl

private def lpCoordSeminorm (n : ℕ) : Seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) :=
  (normSeminorm ℝ ℝ).comp (lpCoordLinear n)

private def lpFinsetSeminorms : Set (Seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) :=
  Set.range fun s : Finset ℕ ↦ s.sup lpCoordSeminorm

@[instance_reducible]
private def lpPointwiseTop : TopologicalSpace (lp (fun _ : ℕ ↦ ℝ) ∞) :=
  (SeminormFamily.moduleFilterBasis (𝕜 := ℝ)
    (Subtype.val : lpFinsetSeminorms → Seminorm ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))).topology

private lemma isNormingSeminormSystem_lpFinsetSeminorms :
    IsNormingSeminormSystem ℝ lpPointwiseTop lpFinsetSeminorms := by
  have hws : WithSeminorms (fun p : lpFinsetSeminorms ↦
      p.val.comp (toWithLinTop ℝ lpPointwiseTop).symm.toLinearMap) := WithSeminorms.mk rfl
  have hsys : IsSeminormSystem ℝ lpPointwiseTop lpFinsetSeminorms :=
    ⟨⟨lpCoordSeminorm 0, {0}, by simp⟩, by
      rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩
      exact ⟨(s₁ ∪ s₂).sup lpCoordSeminorm, ⟨s₁ ∪ s₂, rfl⟩,
        Finset.sup_mono Finset.subset_union_left, Finset.sup_mono Finset.subset_union_right⟩, hws⟩
  have hle : ∀ p ∈ lpFinsetSeminorms, ∀ f : lp (fun _ : ℕ ↦ ℝ) ∞, p f ≤ ‖f‖ := by
    rintro _ ⟨s, rfl⟩ f
    exact Seminorm.finset_sup_apply_le (norm_nonneg f) fun n _ ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero f n
  refine ⟨hsys, hle, fun f ↦ le_antisymm
    (csSup_le (hsys.nonempty.image _) <| by rintro _ ⟨p, hp, rfl⟩; exact hle p hp f) ?_⟩
  rw [lp.norm_eq_ciSup]
  refine ciSup_le fun n ↦ le_csSup ⟨‖f‖, by rintro _ ⟨p, hp, rfl⟩; exact hle p hp f⟩ ?_
  exact ⟨({n} : Finset ℕ).sup lpCoordSeminorm, ⟨{n}, rfl⟩, by simp [lpCoordSeminorm]⟩

/-- The canonical Saks space on `ℓ^∞ = lp (fun _ : ℕ ↦ ℝ) ∞` with the `‖·‖_∞` norm and
coordinatewise convergence on `ℕ` (whose mixed topology is Buck's strict topology). -/
def lpPointwiseSaks : SaksSpace ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) :=
  ⟨lpPointwiseTop, isNormingSeminormSystem_lpFinsetSeminorms.isHausdorffLCS,
    isNormingSeminormSystem_lpFinsetSeminorms.norm_le,
    ⟨lpFinsetSeminorms, isNormingSeminormSystem_lpFinsetSeminorms⟩⟩

private lemma tendsto_lpPointwise_zero_of_eventually_coord_zero
    {v : ℕ → lp (fun _ : ℕ ↦ ℝ) ∞} (hv : ∀ n : ℕ, ∀ᶠ k in atTop, (v k : ℕ → ℝ) n = 0) :
    Tendsto v atTop (@nhds (lp (fun _ : ℕ ↦ ℝ) ∞) lpPointwiseSaks.coarseTopology 0) := by
  have hws := isNormingSeminormSystem_lpFinsetSeminorms.isSeminormSystem.withSeminorms
  change Tendsto (fun k ↦ toWithLinTop ℝ lpPointwiseTop (v k)) atTop
    (@nhds (WithLinTop lpPointwiseTop) (WithLinTop.instTopologicalSpace lpPointwiseTop) 0)
  rw [hws.tendsto_nhds _ 0]; rintro ⟨_, ⟨s, rfl⟩⟩ ε hε
  refine ((eventually_all_finset s).mpr fun n _ ↦ hv n).mono fun k hk ↦ ?_
  refine (Seminorm.finset_sup_apply_le le_rfl fun n hn ↦ ?_).trans_lt hε
  rw [sub_zero]; change |(v k : ℕ → ℝ) n| ≤ 0; simp [hk n hn]

/-- Non-vacuity and strict sandwich on `ℓ^∞`: `lp (fun _ : ℕ ↦ ℝ) ∞` is nontrivial, and the
`ℓ^∞`-norm topology is strictly finer than `lpPointwiseSaks.mixedTopology`, which in turn is
strictly finer than `lpPointwiseSaks.coarseTopology`. -/
theorem lpPointwiseSaks_strict_sandwich :
    Nontrivial (lp (fun _ : ℕ ↦ ℝ) ∞) ∧
      (UniformSpace.toTopologicalSpace : TopologicalSpace (lp (fun _ : ℕ ↦ ℝ) ∞)) <
        lpPointwiseSaks.mixedTopology ∧
      lpPointwiseSaks.mixedTopology < lpPointwiseSaks.coarseTopology := by
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℝ) ∞) := ⟨0, lp.single ∞ 0 1, fun h ↦ by
    have h0 := congr_arg (fun f : lp (fun _ : ℕ ↦ ℝ) ∞ ↦ ‖f‖) h
    simp [lp.norm_single ENNReal.zero_lt_top] at h0⟩
  refine ⟨hnt, lt_of_le_not_ge lpPointwiseSaks.norm_le_mixed ?_,
    lt_of_le_not_ge lpPointwiseSaks.mixed_le_coarse ?_⟩
  · intro h_le; let e : ℕ → lp (fun _ : ℕ ↦ ℝ) ∞ := fun k ↦ lp.single ∞ k (1 : ℝ)
    have he_coord (n : ℕ) : ∀ᶠ k in atTop, (e k : ℕ → ℝ) n = 0 :=
      Filter.eventually_atTop.mpr ⟨n + 1, fun k hk ↦ by
        simp [e, lp.single_apply, Pi.single_eq_of_ne (Nat.ne_of_gt hk).symm]⟩
    have he_bdd : Bornology.IsBounded (Set.range e) := isBounded_iff_forall_norm_le.mpr
      ⟨1, by rintro _ ⟨k, rfl⟩; simp [e, lp.norm_single ENNReal.zero_lt_top]⟩
    have he_mixed : Tendsto e atTop (@nhds _ lpPointwiseSaks.mixedTopology 0) :=
      lpPointwiseSaks.tendsto_mixedTopology_iff.mpr
        ⟨he_bdd, tendsto_lpPointwise_zero_of_eventually_coord_zero he_coord⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (he_mixed.mono_right (nhds_mono h_le))
      (1 / 2) (by norm_num)
    have h1 := hN N le_rfl; rw [dist_zero_right, lp.norm_single ENNReal.zero_lt_top] at h1
    norm_num at h1
  · intro h_le; let u : ℕ → lp (fun _ : ℕ ↦ ℝ) ∞ := fun k ↦ (k : ℝ) • lp.single ∞ k (1 : ℝ)
    have hu_coord (n : ℕ) : ∀ᶠ k in atTop, (u k : ℕ → ℝ) n = 0 :=
      Filter.eventually_atTop.mpr ⟨n + 1, fun k hk ↦ by
        change (k : ℝ) * (lp.single ∞ k (1 : ℝ) : ℕ → ℝ) n = 0
        simp [lp.single_apply, Pi.single_eq_of_ne (Nat.ne_of_gt hk).symm]⟩
    have hu_mixed : Tendsto u atTop (@nhds _ lpPointwiseSaks.mixedTopology 0) :=
      (tendsto_lpPointwise_zero_of_eventually_coord_zero hu_coord).mono_right (nhds_mono h_le)
    obtain ⟨hbdd, _⟩ := lpPointwiseSaks.tendsto_mixedTopology_iff.mp hu_mixed
    obtain ⟨C, hC⟩ := hbdd.exists_norm_le; obtain ⟨k, hk⟩ := exists_nat_gt C
    have hnorm_uk : ‖u k‖ = k := by simp [u, norm_smul, lp.norm_single ENNReal.zero_lt_top]
    linarith [hC (u k) (mem_range_self k), hnorm_uk]

end LpBenchmark

end LocallyConvex
