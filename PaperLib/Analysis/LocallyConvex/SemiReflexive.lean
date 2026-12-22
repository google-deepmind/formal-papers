module

public import PaperLib.Analysis.LocallyConvex.MackeyTopology
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.Sequences

import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.AbsConvex
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Lp.Schur

/-!
# Sequential Completeness, Semi-Reflexivity, C-Sequential Spaces, and Mazur Spaces

For uniform and locally convex spaces over `𝕜` (`[RCLike 𝕜]`), we develop sequential completeness
(`LocallyConvex.IsSeqCompleteSet`, `LocallyConvex.IsSeqComplete`), the strong dual `β(E', E)`
(`LocallyConvex.StrongDualB`), semi-reflexivity (`LocallyConvex.IsSemiReflexive`) and the
Bourbaki–Meise–Vogt theorem, C-sequential and Mazur spaces (`LocallyConvex.IsCSequential`,
`LocallyConvex.IsMazurSpace`), the Wilansky–Kalton theorem on `MackeySpace`, and concrete
separation witnesses under standard Lean axioms.

## Main declarations

* `LocallyConvex.IsSeqCompleteSet`, `LocallyConvex.IsSeqComplete`, `LocallyConvex.StrongDualB`,
  `LocallyConvex.boundedPolarSeminorm`, `LocallyConvex.IsSemiReflexive`,
  `LocallyConvex.isSemiReflexive_iff_weakCompact_bounded`, `LocallyConvex.strongDualBEquivNormed`.
* `LocallyConvex.IsSeqOpen`, `LocallyConvex.IsSeqContinuous`, `LocallyConvex.IsCSequential`,
  `LocallyConvex.isCSequential_iff_forall_seminorm`, `LocallyConvex.IsMazurSpace`,
  `LocallyConvex.MackeySpace.isCSequential_iff_isMazurSpace`, and separation witnesses.

## References

* Karsten Kruse, Christian Seifert, *A note on the Lumer--Phillips theorem for bi-continuous
  semigroups*, arXiv:2206.00887 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function Set Topology
open scoped ComplexOrder ENNReal NNReal Pointwise Uniformity

universe u v w

namespace LocallyConvex

/-! ### 1. Sequential Completeness -/

section SeqComplete
variable {E : Type v} [UniformSpace E]
/-- A subset `s ⊆ E` is sequentially complete if every Cauchy sequence in `s` converges in `s`. -/
def IsSeqCompleteSet (s : Set E) : Prop :=
  ∀ u : ℕ → E, (∀ n, u n ∈ s) → CauchySeq u → ∃ x ∈ s, Tendsto u atTop (𝓝 x)

/-- Definitional unfolding of `LocallyConvex.IsSeqCompleteSet`. -/
theorem isSeqCompleteSet_def (s : Set E) : IsSeqCompleteSet s =
    (∀ u : ℕ → E, (∀ n, u n ∈ s) → CauchySeq u → ∃ x ∈ s, Tendsto u atTop (𝓝 x)) := by rfl

/-- Characterization of `LocallyConvex.IsSeqCompleteSet`. -/
@[simp] theorem isSeqCompleteSet_iff {s : Set E} : IsSeqCompleteSet s ↔
    ∀ u : ℕ → E, (∀ n, u n ∈ s) → CauchySeq u → ∃ x ∈ s, Tendsto u atTop (𝓝 x) := by rfl

/-- Every uniform-complete subset `s` is sequentially complete. -/
theorem IsComplete.isSeqCompleteSet {s : Set E} (hs : _root_.IsComplete s) : IsSeqCompleteSet s :=
  fun u hu huc ↦ hs (map u atTop) huc (le_principal_iff.mpr (mem_map_iff_exists_image.mpr
    ⟨univ, univ_mem, image_subset_iff.mpr fun n _ ↦ hu n⟩))
end SeqComplete
/-- A uniform space `E` is sequentially complete if every Cauchy sequence in `E` converges. -/
class IsSeqComplete (E : Type v) [UniformSpace E] : Prop where
  /-- Every Cauchy sequence in `E` admits a limit in `E`. -/
  cauchySeq_tendsto : ∀ u : ℕ → E, CauchySeq u → ∃ x : E, Tendsto u atTop (𝓝 x)

/-- Characterization of `LocallyConvex.IsSeqComplete`. -/
theorem isSeqComplete_iff (E : Type v) [UniformSpace E] :
    IsSeqComplete E ↔ ∀ u : ℕ → E, CauchySeq u → ∃ x : E, Tendsto u atTop (𝓝 x) :=
  ⟨fun h ↦ h.cauchySeq_tendsto, fun h ↦ ⟨h⟩⟩
section SeqCompletePermanence
variable {E : Type v} [UniformSpace E]
/-- Every complete uniform space is sequentially complete. -/
instance CompleteSpace.instIsSeqComplete [CompleteSpace E] : IsSeqComplete E :=
  ⟨fun _ hu ↦ cauchySeq_tendsto_of_complete hu⟩

/-- Sequentially closed subsets of sequentially complete spaces are sequentially complete. -/
theorem IsSeqComplete.isSeqCompleteSet_of_isSeqClosed [IsSeqComplete E] {s : Set E}
    (hs : IsSeqClosed s) : IsSeqCompleteSet s := fun u hu huc ↦
  let ⟨x, hx⟩ := IsSeqComplete.cauchySeq_tendsto u huc; ⟨x, hs hu hx, hx⟩

/-- A sequentially complete subset is sequentially complete in its induced subtype uniformity. -/
theorem IsSeqCompleteSet.subtype {s : Set E} (hs : IsSeqCompleteSet s) : IsSeqComplete s := by
  refine ⟨fun u hu ↦ ?_⟩; obtain ⟨x, hxs, hx⟩ := hs (fun n ↦ (u n : E)) (fun n ↦ (u n).property)
    (uniformContinuous_subtypeVal.comp_cauchySeq hu)
  exact ⟨⟨x, hxs⟩, tendsto_subtype_rng.mpr hx⟩

/-- Closed subtypes of sequentially complete spaces are sequentially complete. -/
instance Subtype.instIsSeqComplete [IsSeqComplete E] (s : Set E) [hs : IsClosed s] :
    IsSeqComplete s := (IsSeqComplete.isSeqCompleteSet_of_isSeqClosed hs.isSeqClosed).subtype

/-- Closed submodules of sequentially complete spaces are sequentially complete. -/
instance Submodule.instIsSeqComplete {R : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    [IsSeqComplete E] (S : Submodule R E) [IsClosed (S : Set E)] : IsSeqComplete S :=
  Subtype.instIsSeqComplete (S : Set E)

/-- Binary products of sequentially complete uniform spaces are sequentially complete. -/
instance Prod.instIsSeqComplete {F : Type w} [UniformSpace F] [IsSeqComplete E]
    [IsSeqComplete F] : IsSeqComplete (E × F) := ⟨fun _ hu ↦
  let ⟨x, hx⟩ := IsSeqComplete.cauchySeq_tendsto _ (uniformContinuous_fst.comp_cauchySeq hu)
  let ⟨y, hy⟩ := IsSeqComplete.cauchySeq_tendsto _ (uniformContinuous_snd.comp_cauchySeq hu)
  ⟨(x, y), hx.prodMk_nhds hy⟩⟩
end SeqCompletePermanence
/-- Arbitrary products of sequentially complete uniform spaces are sequentially complete. -/
instance Pi.instIsSeqComplete {ι : Type*} {X : ι → Type*} [∀ i, UniformSpace (X i)]
    [∀ i, IsSeqComplete (X i)] : IsSeqComplete (∀ i, X i) := ⟨fun _ hu ↦ by
  have hc := uniformContinuous_pi.mp (uniformContinuous_id (α := ∀ j, X j))
  choose x hx using fun i ↦ IsSeqComplete.cauchySeq_tendsto _ ((hc i).comp_cauchySeq hu)
  exact ⟨x, tendsto_pi_nhds.mpr hx⟩⟩

/-! ### 2. Strong Dual Topology `β(E', E)` and Semi-Reflexivity -/

private lemma bddAbove_image_norm_insert_zero {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {B : Set E}
    (hB : Bornology.IsVonNBounded 𝕜 B) (φ : StrongDual 𝕜 E) :
    BddAbove ((fun x : E ↦ ‖φ x‖) '' insert 0 B) := by
  obtain ⟨r, hr⟩ := (NormedSpace.image_isVonNBounded_iff 𝕜).mp
    (hB.image (φ : E →SL[RingHom.id 𝕜] 𝕜))
  refine ⟨max r 0, forall_mem_image.mpr ?_⟩; rintro x (rfl | hx); · simp
  · exact (hr x hx).trans (le_max_left r 0)

/-- Polar seminorm `p_B(φ) = sup_{x ∈ {0} ∪ B} ‖φ x‖` on `StrongDual 𝕜 E` for bounded `B ⊆ E`. -/
def boundedPolarSeminorm (𝕜 : Type u) [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] {B : Set E} (hB : Bornology.IsVonNBounded 𝕜 B) :
    Seminorm 𝕜 (StrongDual 𝕜 E) :=
  Seminorm.ofSMulLE (fun φ ↦ sSup ((fun x : E ↦ ‖φ x‖) '' insert 0 B))
    (by simp [(insert_nonempty 0 B).image_const])
    (fun φ₁ φ₂ ↦ csSup_le ((insert_nonempty 0 B).image _) <|
      forall_mem_image.mpr fun x hx ↦ (norm_add_le (φ₁ x) (φ₂ x)).trans (add_le_add
        (le_csSup (bddAbove_image_norm_insert_zero hB φ₁) (mem_image_of_mem _ hx))
        (le_csSup (bddAbove_image_norm_insert_zero hB φ₂) (mem_image_of_mem _ hx))))
    (fun c φ ↦ csSup_le ((insert_nonempty 0 B).image _) <| forall_mem_image.mpr fun x hx ↦ by
      have h := le_csSup (bddAbove_image_norm_insert_zero hB φ) (mem_image_of_mem _ hx)
      rw [smul_apply, smul_eq_mul, norm_mul]; exact mul_le_mul_of_nonneg_left h (norm_nonneg c))
section BoundedPolarAPI
variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
/-- Pointwise evaluation of `LocallyConvex.boundedPolarSeminorm`. -/
@[simp] theorem boundedPolarSeminorm_apply {B : Set E} (hB : Bornology.IsVonNBounded 𝕜 B)
    (φ : StrongDual 𝕜 E) :
    boundedPolarSeminorm 𝕜 hB φ = sSup ((fun x : E ↦ ‖φ x‖) '' insert 0 B) := by rfl

/-- On the empty set, `boundedPolarSeminorm` vanishes identically. -/
theorem boundedPolarSeminorm_empty (φ : StrongDual 𝕜 E) :
    boundedPolarSeminorm 𝕜 (Bornology.isVonNBounded_empty (𝕜 := 𝕜) (E := E)) φ = 0 := by simp

/-- Pointwise evaluation of `φ` on `B` is bounded by `boundedPolarSeminorm 𝕜 hB φ`. -/
theorem norm_apply_le_boundedPolarSeminorm {B : Set E} (hB : Bornology.IsVonNBounded 𝕜 B)
    (φ : StrongDual 𝕜 E) {x : E} (hx : x ∈ B) : ‖φ x‖ ≤ boundedPolarSeminorm 𝕜 hB φ :=
  le_csSup (bddAbove_image_norm_insert_zero hB φ) (mem_image_of_mem _ (mem_insert_of_mem 0 hx))

/-- Threshold characterization of `boundedPolarSeminorm` for nonnegative `M`. -/
theorem boundedPolarSeminorm_le_iff {B : Set E} (hB : Bornology.IsVonNBounded 𝕜 B)
    {φ : StrongDual 𝕜 E} {M : ℝ} (hM : 0 ≤ M) :
    boundedPolarSeminorm 𝕜 hB φ ≤ M ↔ ∀ x ∈ B, ‖φ x‖ ≤ M := by
  rw [boundedPolarSeminorm_apply,
    csSup_le_iff (bddAbove_image_norm_insert_zero hB φ) ((insert_nonempty 0 B).image _)]
  refine ⟨fun h x hx ↦ h _ (mem_image_of_mem _ (mem_insert_of_mem 0 hx)), ?_⟩
  rintro h _ ⟨_, rfl | hx, rfl⟩; · simpa using hM
  · exact h _ hx

/-- On a nonempty bounded set `B`, `boundedPolarSeminorm` equals the supremum over `B`. -/
theorem boundedPolarSeminorm_apply_of_nonempty {B : Set E} (hB : Bornology.IsVonNBounded 𝕜 B)
    (hBne : B.Nonempty) (φ : StrongDual 𝕜 E) :
    boundedPolarSeminorm 𝕜 hB φ = sSup ((fun x : E ↦ ‖φ x‖) '' B) := by
  have hbdd := (bddAbove_image_norm_insert_zero hB φ).mono (image_mono (subset_insert 0 B))
  obtain ⟨x₀, hx₀⟩ := hBne
  have h0 := (norm_nonneg (φ x₀)).trans (le_csSup hbdd (mem_image_of_mem _ hx₀))
  exact le_antisymm ((boundedPolarSeminorm_le_iff hB h0).mpr fun _ hx ↦
    le_csSup hbdd (mem_image_of_mem _ hx)) (csSup_le ⟨‖φ x₀‖, mem_image_of_mem _ hx₀⟩ <|
      forall_mem_image.mpr fun _ hx ↦ norm_apply_le_boundedPolarSeminorm hB φ hx)

/-- Monotonicity of `boundedPolarSeminorm` in the bounded set `B`. -/
theorem boundedPolarSeminorm_mono {B₁ B₂ : Set E} (hB₁ : Bornology.IsVonNBounded 𝕜 B₁)
    (hB₂ : Bornology.IsVonNBounded 𝕜 B₂) (hsub : B₁ ⊆ B₂) :
    boundedPolarSeminorm 𝕜 hB₁ ≤ boundedPolarSeminorm 𝕜 hB₂ := fun φ ↦
  (boundedPolarSeminorm_le_iff hB₁ (apply_nonneg _ _)).mpr fun _ hx ↦
    norm_apply_le_boundedPolarSeminorm hB₂ φ (hsub hx)
end BoundedPolarAPI
/-- Type carrier for `StrongDual 𝕜 E` endowed with the strong topology `β(E', E)`. -/
def StrongDualB (𝕜 : Type u) [RCLike 𝕜] (E : Type v) [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Type (max u v) := StrongDual 𝕜 E
namespace StrongDualB
section AlgebraInstances
variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
/-- Additive commutative group structure on `StrongDualB 𝕜 E`. -/
instance instAddCommGroup : AddCommGroup (StrongDualB 𝕜 E) :=
  inferInstanceAs (AddCommGroup (StrongDual 𝕜 E))

/-- `𝕜`-module structure on `StrongDualB 𝕜 E`. -/
instance instModule : Module 𝕜 (StrongDualB 𝕜 E) := inferInstanceAs (Module 𝕜 (StrongDual 𝕜 E))

/-- `ℝ`-module structure on `StrongDualB 𝕜 E`. -/
instance instModuleReal : Module ℝ (StrongDualB 𝕜 E) :=
  inferInstanceAs (Module ℝ (StrongDual 𝕜 E))

/-- Scalar tower `ℝ → 𝕜 → StrongDualB 𝕜 E`. -/
instance instIsScalarTower : IsScalarTower ℝ 𝕜 (StrongDualB 𝕜 E) :=
  inferInstanceAs (IsScalarTower ℝ 𝕜 (StrongDual 𝕜 E))

/-- Nontriviality transfers from `StrongDual 𝕜 E` to `StrongDualB 𝕜 E`. -/
instance instNontrivial [Nontrivial (StrongDual 𝕜 E)] : Nontrivial (StrongDualB 𝕜 E) :=
  inferInstanceAs (Nontrivial (StrongDual 𝕜 E))
end AlgebraInstances
end StrongDualB
/-- Canonical `𝕜`-linear equivalence identifying `StrongDual 𝕜 E` with `StrongDualB 𝕜 E`. -/
def toStrongDualB (𝕜 : Type u) [RCLike 𝕜] (E : Type v) [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : StrongDual 𝕜 E ≃ₗ[𝕜] StrongDualB 𝕜 E :=
  LinearEquiv.refl 𝕜 (StrongDual 𝕜 E)

namespace StrongDualB
variable (𝕜 : Type u) [RCLike 𝕜] (E : Type v) [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
/-- Bounded-set polar seminorm family defining `β(E', E)` on `StrongDualB 𝕜 E`. -/
def seminormFamily :
    SeminormFamily 𝕜 (StrongDualB 𝕜 E) {B : Set E // Bornology.IsVonNBounded 𝕜 B} :=
  fun B ↦ (boundedPolarSeminorm 𝕜 B.property).comp (toStrongDualB 𝕜 E).symm.toLinearMap

/-- Definitional unfolding of `StrongDualB.seminormFamily`. -/
theorem seminormFamily_def : seminormFamily 𝕜 E =
    fun B ↦ (boundedPolarSeminorm 𝕜 B.property).comp (toStrongDualB 𝕜 E).symm.toLinearMap := by rfl

/-- Pointwise evaluation of `StrongDualB.seminormFamily`. -/
@[simp] theorem seminormFamily_apply (B : {B : Set E // Bornology.IsVonNBounded 𝕜 B})
    (φ : StrongDualB 𝕜 E) :
    seminormFamily 𝕜 E B φ = boundedPolarSeminorm 𝕜 B.property ((toStrongDualB 𝕜 E).symm φ) := by
        rfl

/-- Strong dual topology `β(E', E)` on `StrongDualB 𝕜 E`. -/
instance instTopologicalSpace : TopologicalSpace (StrongDualB 𝕜 E) :=
  (seminormFamily 𝕜 E).moduleFilterBasis.topology

/-- The topology of `StrongDualB 𝕜 E` is induced by `StrongDualB.seminormFamily 𝕜 E`. -/
theorem withSeminorms : WithSeminorms (seminormFamily 𝕜 E) := ⟨rfl⟩

/-- `StrongDualB 𝕜 E` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (StrongDualB 𝕜 E) :=
  (seminormFamily 𝕜 E).addGroupFilterBasis.isTopologicalAddGroup

/-- Scalar multiplication by `𝕜` is continuous on `StrongDualB 𝕜 E`. -/
instance instContinuousSMul : ContinuousSMul 𝕜 (StrongDualB 𝕜 E) :=
  (seminormFamily 𝕜 E).moduleFilterBasis.continuousSMul

/-- Scalar multiplication by `ℝ` is continuous on `StrongDualB 𝕜 E`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (StrongDualB 𝕜 E) :=
  IsScalarTower.continuousSMul 𝕜

/-- `StrongDualB 𝕜 E` is a locally convex topological vector space over `ℝ`. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (StrongDualB 𝕜 E) :=
  (withSeminorms 𝕜 E).toLocallyConvexSpace

/-- `StrongDualB 𝕜 E` is Hausdorff (`T2Space`) when `ContinuousSMul 𝕜 E` holds. -/
instance instT2Space [ContinuousSMul 𝕜 E] : T2Space (StrongDualB 𝕜 E) := by
  have : T1Space (StrongDualB 𝕜 E) := (withSeminorms 𝕜 E).T1_of_separating fun φ hφ ↦ by
    have hψ : (toStrongDualB 𝕜 E).symm φ ≠ 0 := (LinearEquiv.map_ne_zero_iff _).mpr hφ
    obtain ⟨x, hx⟩ : ∃ x : E, (toStrongDualB 𝕜 E).symm φ x ≠ 0 := by
      by_contra! hall; exact hψ (ContinuousLinearMap.ext hall)
    refine ⟨⟨{x}, Bornology.isVonNBounded_singleton x⟩, ne_of_gt ?_⟩
    exact (norm_pos_iff.mpr hx).trans_le (norm_apply_le_boundedPolarSeminorm
      (Bornology.isVonNBounded_singleton x) _ (mem_singleton x))
  infer_instance
end StrongDualB

/-- Pointwise evaluation at `x : E` is continuous on `StrongDualB 𝕜 E`. -/
theorem StrongDualB.eval_continuous (𝕜 : Type u) [RCLike 𝕜] {E : Type v} [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E] (x : E) :
    Continuous fun φ : StrongDualB 𝕜 E ↦ (toStrongDualB 𝕜 E).symm φ x :=
  let f : StrongDualB 𝕜 E →ₗ[𝕜] 𝕜 :=
    { toFun := fun φ ↦ (toStrongDualB 𝕜 E).symm φ x
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  (StrongDualB.withSeminorms 𝕜 E).continuous_normedSpace_rng 𝕜 f
    ⟨{⟨{x}, Bornology.isVonNBounded_singleton x⟩}, 1, fun _ ↦ by simp [f]⟩

/-- Canonical `𝕜`-linear evaluation `J_E : E →ₗ[𝕜] StrongDual 𝕜 (StrongDualB 𝕜 E)`. -/
def evalInStrongBidual (𝕜 : Type u) [RCLike 𝕜] (E : Type v) [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [ContinuousSMul 𝕜 E] : E →ₗ[𝕜] StrongDual 𝕜 (StrongDualB 𝕜 E) where
  toFun x := { toLinearMap := { toFun := fun φ ↦ (toStrongDualB 𝕜 E).symm φ x
                                map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
               cont := StrongDualB.eval_continuous 𝕜 x }
  map_add' x₁ x₂ := by ext φ; exact map_add ((toStrongDualB 𝕜 E).symm φ) x₁ x₂
  map_smul' c x := by ext φ; exact map_smul ((toStrongDualB 𝕜 E).symm φ) c x

section EvalAPI
variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [ContinuousSMul 𝕜 E]
/-- Pointwise evaluation of `evalInStrongBidual 𝕜 E x` on `StrongDualB 𝕜 E`. -/
@[simp] theorem evalInStrongBidual_apply (x : E) (φ : StrongDualB 𝕜 E) :
    evalInStrongBidual 𝕜 E x φ = (toStrongDualB 𝕜 E).symm φ x := by rfl

/-- Pointwise evaluation of `evalInStrongBidual 𝕜 E x` on `toStrongDualB 𝕜 E ψ`. -/
theorem evalInStrongBidual_apply_toStrongDualB (x : E) (ψ : StrongDual 𝕜 E) :
    evalInStrongBidual 𝕜 E x (toStrongDualB 𝕜 E ψ) = ψ x := by simp
end EvalAPI

private def strongDualEquivStrongDualB (𝕜 : Type u) [RCLike 𝕜] (E : Type v) [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] : StrongDual 𝕜 E ≃L[𝕜] StrongDualB 𝕜 E where
  toLinearEquiv := toStrongDualB 𝕜 E
  continuous_toFun := continuous_of_continuousAt_zero (toStrongDualB 𝕜 E).toLinearMap <| by
    rw [ContinuousAt, map_zero, (StrongDualB.withSeminorms 𝕜 E).tendsto_nhds _ 0]
    intro B ε hε
    have hmem := (ContinuousLinearMap.hasBasis_nhds_zero (𝕜₁ := 𝕜) (𝕜₂ := 𝕜)
      (σ := RingHom.id 𝕜) (E := E) (F := 𝕜)).mem_of_mem
      (i := (B.val, Metric.closedBall (0 : 𝕜) (ε / 2)))
      ⟨B.property, Metric.closedBall_mem_nhds (0 : 𝕜) (half_pos hε)⟩
    refine Filter.mem_of_superset hmem fun φ hφ ↦ ?_
    simp only [mem_ofPred_eq, sub_zero, StrongDualB.seminormFamily_apply,
        LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
    exact ((boundedPolarSeminorm_le_iff B.property (half_pos hε).le).mpr fun x hx ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hφ x hx).trans_lt (half_lt_self hε)
  continuous_invFun := continuous_of_continuousAt_zero (toStrongDualB 𝕜 E).symm.toLinearMap <| by
    rw [ContinuousAt, map_zero,
      (ContinuousLinearMap.hasBasis_nhds_zero (𝕜₁ := 𝕜) (𝕜₂ := 𝕜)
        (σ := RingHom.id 𝕜) (E := E) (F := 𝕜)).tendsto_right_iff]
    rintro ⟨B, U⟩ ⟨hB, hU⟩
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
    have hnhds : {φ : StrongDualB 𝕜 E | StrongDualB.seminormFamily 𝕜 E ⟨B, hB⟩ φ < ε} ∈
        𝓝 (0 : StrongDualB 𝕜 E) :=
      (isOpen_lt ((StrongDualB.withSeminorms 𝕜 E).continuous_seminorm ⟨B, hB⟩)
        continuous_const).mem_nhds (by rw [mem_ofPred_eq, map_zero]; exact hε)
    refine Filter.mem_of_superset hnhds fun φ hφ x hx ↦ hεU (Metric.mem_ball.mpr ?_)
    rw [dist_zero_right]
    rw [mem_ofPred_eq, StrongDualB.seminormFamily_apply] at hφ
    exact (norm_apply_le_boundedPolarSeminorm hB _ hx).trans_lt hφ

/-- A topological vector space `E` over a normed field `𝕜` is semi-reflexive if the canonical
evaluation map `E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)` is surjective. -/
class IsSemiReflexive (𝕜 : Type u) [NormedField 𝕜] (E : Type v) [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [ContinuousSMul 𝕜 E] : Prop where
  /-- Every strongly continuous linear functional on `StrongDual 𝕜 E` is point evaluation at
  some `x : E`. -/
  surjective_canonicalEval :
    Surjective (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) :
      E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))

/-- Characterization of `LocallyConvex.IsSemiReflexive` via `evalInStrongBidual`. -/
theorem isSemiReflexive_iff (𝕜 : Type u) [RCLike 𝕜] (E : Type v) [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [ContinuousSMul 𝕜 E] :
    IsSemiReflexive 𝕜 E ↔ Surjective (evalInStrongBidual 𝕜 E) := by
  let e := strongDualEquivStrongDualB 𝕜 E
  have he : ∀ ψ, e ψ = toStrongDualB 𝕜 E ψ := fun _ ↦ rfl
  have hes : ∀ φ, e.symm φ = (toStrongDualB 𝕜 E).symm φ := fun _ ↦ rfl
  refine ⟨fun h Φ ↦ ?_, fun h ↦ ⟨fun Φ ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := h.surjective_canonicalEval (Φ.comp e.toContinuousLinearMap)
    exact ⟨x, ContinuousLinearMap.ext fun φ ↦ by
      simpa [he, hes] using DFunLike.congr_fun hx (e.symm φ)⟩
  · obtain ⟨x, hx⟩ := h (Φ.comp e.symm.toContinuousLinearMap)
    exact ⟨x, ContinuousLinearMap.ext fun ψ ↦ by
      simpa [he, hes] using DFunLike.congr_fun hx (e ψ)⟩

/-- Every continuous linear functional on `StrongDualB 𝕜 E` is point evaluation at some `x : E`. -/
theorem IsSemiReflexive.surjective_evalInStrongBidual {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
    [h : IsSemiReflexive 𝕜 E] : Surjective (evalInStrongBidual 𝕜 E) :=
  (isSemiReflexive_iff 𝕜 E).mp h

private lemma isClosed_and_isCompact_linear_le (𝕜 : Type*) [RCLike 𝕜] {M : Type*}
    [AddCommMonoid M] [Module 𝕜 M] (r : M → ℝ) :
    let S := range (DFunLike.coe : (M →ₗ[𝕜] 𝕜) → (M → 𝕜)) ∩ ⋂ m : M, {f : M → 𝕜 | ‖f m‖ ≤ r m}
    IsClosed S ∧ IsCompact S := by
  intro S
  have hcl : IsClosed S := (LinearMap.isClosed_range_coe M 𝕜 (RingHom.id 𝕜)).inter
    (isClosed_iInter fun m ↦ isClosed_le (continuous_apply m).norm continuous_const)
  exact ⟨hcl, (isCompact_univ_pi fun m ↦ isCompact_closedBall (0 : 𝕜) (r m)).of_isClosed_subset
    hcl fun _ hf m _ ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact mem_iInter.mp hf.2 m⟩

/-- In a locally convex space `E`, `absConvexHull 𝕜 B` of a bounded set `B` is bounded. -/
theorem isVonNBounded_absConvexHull {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] {B : Set E} (hB : Bornology.IsVonNBounded 𝕜 B) :
    Bornology.IsVonNBounded 𝕜 (absConvexHull 𝕜 B) := by
  have : LocallyConvexSpace 𝕜 E := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
  rw [Bornology.isVonNBounded_iff] at hB ⊢; intro V hV
  obtain ⟨W, ⟨hW_nhds, hW_abs⟩, hWV⟩ := (nhds_hasBasis_absConvex 𝕜 E).mem_iff.mp hV
  obtain ⟨r, hr⟩ := absorbs_iff_norm.mp (hB W hW_nhds)
  refine absorbs_iff_norm.mpr ⟨r, fun c hc ↦ (absConvexHull_min (hr c hc) ⟨fun a ha ↦ ?_,
    image_smul (a := c) (t := W) ▸ hW_abs.2.linear_image (LinearMap.lsmul 𝕜 E c)⟩).trans
    (smul_set_mono hWV)⟩
  rw [smul_comm]; exact smul_set_mono (hW_abs.1 a ha)

section MeiseVogt
variable (𝕜 : Type u) [RCLike 𝕜] (E : Type v) [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [T2Space E]

/-- In a Hausdorff locally convex space `E`, `evalInStrongBidual 𝕜 E` is injective. -/
theorem evalInStrongBidual_injective : Injective (evalInStrongBidual 𝕜 E) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦
    SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun ψ ↦ ?_
  simpa using DFunLike.congr_fun hx (toStrongDualB 𝕜 E ψ)
end MeiseVogt

/-- In a semi-reflexive topological vector space `E` over `𝕜`, every von Neumann bounded subset
has compact closure in `WeakSpace 𝕜 E`. -/
theorem IsSemiReflexive.isCompact_closure_toWeakSpace {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]
    [hSR : IsSemiReflexive 𝕜 E] {B : Set E} (hB : Bornology.IsVonNBounded 𝕜 B) :
    IsCompact (closure (toWeakSpace 𝕜 E '' B)) := by
  let g : WeakSpace 𝕜 E → (StrongDual 𝕜 E → 𝕜) := fun x ψ ↦ (topDualPairing 𝕜 E).flip x ψ
  have hg : IsInducing g := ⟨rfl⟩
  obtain ⟨hS_closed, hS_cpt⟩ := isClosed_and_isCompact_linear_le 𝕜 (boundedPolarSeminorm 𝕜 hB)
  refine (hg.isCompact_preimage' hS_cpt ?_).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (hS_closed.preimage hg.continuous))
  · rintro _ ⟨⟨Λ, rfl⟩, hbd⟩
    let ΛB : StrongDualB 𝕜 E →ₗ[𝕜] 𝕜 := Λ.comp (toStrongDualB 𝕜 E).symm.toLinearMap
    obtain ⟨x, hx⟩ := hSR.surjective_evalInStrongBidual ⟨ΛB,
      (StrongDualB.withSeminorms 𝕜 E).continuous_normedSpace_rng 𝕜 ΛB ⟨{⟨B, hB⟩}, 1,
        fun φ ↦ by simpa [ΛB] using mem_iInter.mp hbd ((toStrongDualB 𝕜 E).symm φ)⟩⟩
    refine ⟨toWeakSpace 𝕜 E x, funext fun ψ ↦ ?_⟩
    have h := DFunLike.congr_fun hx (toStrongDualB 𝕜 E ψ)
    rw [evalInStrongBidual_apply_toStrongDualB] at h; exact h
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨(topDualPairing 𝕜 E).flip x, rfl⟩,
      mem_iInter.mpr fun ψ ↦ norm_apply_le_boundedPolarSeminorm hB ψ hx⟩

/-- **Bourbaki–Meise–Vogt Semi-Reflexivity Characterization**: a locally convex space `E` over `𝕜`
is semi-reflexive iff every bounded subset `B ⊆ E` has compact weak closure. -/
theorem isSemiReflexive_iff_weakCompact_bounded {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] :
    IsSemiReflexive 𝕜 E ↔
      ∀ B : Set E, Bornology.IsVonNBounded 𝕜 B → IsCompact (closure (toWeakSpace 𝕜 E '' B)) := by
  constructor
  · intro _ _ hB; exact IsSemiReflexive.isCompact_closure_toWeakSpace hB
  · intro hcomp; rw [isSemiReflexive_iff]; intro Φ
    obtain ⟨s, C, hC_ne, hle⟩ := Seminorm.bound_of_continuous (StrongDualB.withSeminorms 𝕜 E)
      ((normSeminorm 𝕜 𝕜).comp Φ.toLinearMap) Φ.continuous.norm
    have hC_pos : 0 < (C : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC_ne)
    let B₀ : Set E := insert 0 (⋃ B ∈ s, B.val)
    have hB₀ : Bornology.IsVonNBounded 𝕜 B₀ := (Bornology.isVonNBounded_insert 0).mpr
      ((Bornology.isVonNBounded_biUnion s.finite_toSet).mpr fun B _ ↦ B.property)
    let smulC : E →L[𝕜] E :=
      { toLinearMap := LinearMap.lsmul 𝕜 E ((C : ℝ) : 𝕜), cont := continuous_const_smul _ }
    let B₁ : Set E := ((C : ℝ) : 𝕜) • B₀
    have hB₁_eq : (smulC : E → E) '' B₀ = B₁ := image_smul
    have hB₁ : Bornology.IsVonNBounded 𝕜 B₁ := hB₁_eq ▸ hB₀.image (smulC : E →SL[RingHom.id 𝕜] E)
    let K₀ : Set E := absConvexHull 𝕜 B₁
    let W_cl : Set (WeakSpace 𝕜 E) := closure (toWeakSpace 𝕜 E '' K₀)
    have : ContinuousSMul ℝ (WeakSpace 𝕜 E) := IsScalarTower.continuousSMul 𝕜
    have hW_bal : Balanced 𝕜 W_cl := Balanced.closure fun a ha ↦ by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨a • x, balanced_absConvexHull (𝕜 := 𝕜) (s := B₁) a ha (smul_mem_smul_set hx),
        (toWeakSpace 𝕜 E).map_smul a x⟩
    have hW_conv : Convex ℝ W_cl :=
      ((convex_RCLike_iff_convex_real.mp (convex_absConvexHull (𝕜 := 𝕜) (s := B₁))).linear_image
        ((toWeakSpace 𝕜 E).restrictScalars ℝ).toLinearMap).closure
    let K : Set E := toWeakSpace 𝕜 E ⁻¹' W_cl
    have hK : (topDualPairing 𝕜 E).IsMackeyDisk K := by
      refine ⟨subset_closure (s := toWeakSpace 𝕜 E '' K₀) (mem_image_of_mem (toWeakSpace 𝕜 E)
        (subset_absConvexHull ⟨0, mem_insert 0 _, smul_zero _⟩)), fun a ha ↦ ?_,
        hW_conv.linear_preimage ((toWeakSpace 𝕜 E).restrictScalars ℝ).toLinearMap,
        Equiv.image_preimage (toWeakSpace 𝕜 E).toEquiv W_cl ▸
          hcomp K₀ (isVonNBounded_absConvexHull hB₁)⟩
      rintro _ ⟨x, hx, rfl⟩; change toWeakSpace 𝕜 E (a • x) ∈ W_cl
      rw [(toWeakSpace 𝕜 E).map_smul]; exact hW_bal a ha (smul_mem_smul_set hx)
    let φ₀ : StrongDual 𝕜 E →ₗ[𝕜] 𝕜 := Φ.toLinearMap.comp (toStrongDualB 𝕜 E).toLinearMap
    have hφ₀ : ∀ ψ, (topDualPairing 𝕜 E).mackeySeminorm K hK ψ ≤ 1 → ‖φ₀ ψ‖ ≤ 1 := fun ψ hψ ↦ by
      have hsup : (s.sup (StrongDualB.seminormFamily 𝕜 E)) (toStrongDualB 𝕜 E ψ) ≤
          boundedPolarSeminorm 𝕜 hB₀ ψ :=
        Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun B hBs ↦ by
          rw [StrongDualB.seminormFamily_apply, LinearEquiv.symm_apply_apply]
          exact boundedPolarSeminorm_mono B.property hB₀
            ((subset_biUnion_of_mem hBs).trans (subset_insert 0 _)) ψ
      have hpol : boundedPolarSeminorm 𝕜 hB₀ ψ ≤ (C : ℝ)⁻¹ :=
        (boundedPolarSeminorm_le_iff hB₀ (inv_nonneg.mpr hC_pos.le)).mpr fun x hx ↦ by
          have hxK : ((C : ℝ) : 𝕜) • x ∈ K := subset_closure (s := toWeakSpace 𝕜 E '' K₀)
            (mem_image_of_mem (toWeakSpace 𝕜 E) (subset_absConvexHull (smul_mem_smul_set hx)))
          have hbd : ‖ψ (((C : ℝ) : 𝕜) • x)‖ ≤ 1 :=
            ((topDualPairing 𝕜 E).mackeySeminorm_le_iff hK).mp hψ _ hxK
          rw [map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hC_pos] at hbd
          exact (le_inv_mul_iff₀ hC_pos).mpr hbd |>.trans_eq (mul_one _)
      exact (hle (toStrongDualB 𝕜 E ψ)).trans <|
        (mul_le_mul_of_nonneg_left (hsup.trans hpol) hC_pos.le).trans_eq
          (mul_inv_cancel₀ hC_pos.ne')
    obtain ⟨x, _, hx⟩ := hK.exists_mem_forall_apply_eq hφ₀
    exact ⟨x, ContinuousLinearMap.ext fun φ ↦ by
      simpa [φ₀] using (hx ((toStrongDualB 𝕜 E).symm φ)).symm⟩

/-- For any normed space `X`, `StrongDualB 𝕜 X` is topologically `𝕜`-linearly isomorphic to the
operator-norm dual `StrongDual 𝕜 X`. -/
def strongDualBEquivNormed (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : StrongDual 𝕜 X ≃L[𝕜] StrongDualB 𝕜 X :=
  { toStrongDualB 𝕜 X with
    continuous_toFun := WithSeminorms.continuous_of_isBounded
      (norm_withSeminorms 𝕜 (StrongDual 𝕜 X)) (StrongDualB.withSeminorms 𝕜 X)
      (toStrongDualB 𝕜 X).toLinearMap <| Seminorm.IsBounded.of_real fun B ↦ by
        obtain ⟨r, hr⟩ := (NormedSpace.isVonNBounded_iff' (𝕜 := 𝕜)).mp B.property
        refine ⟨{()}, max r 0, fun ψ ↦ ?_⟩
        simp only [Finset.sup_singleton, StrongDualB.seminormFamily_apply, coe_normSeminorm]
        exact (boundedPolarSeminorm_le_iff B.property (by positivity)).mpr fun x hx ↦
          (ψ.le_opNorm x).trans <| (mul_le_mul_of_nonneg_left ((hr x hx).trans (le_max_left r 0))
            (norm_nonneg ψ)).trans_eq (mul_comm _ _)
    continuous_invFun := WithSeminorms.continuous_of_isBounded
      (StrongDualB.withSeminorms 𝕜 X) (norm_withSeminorms 𝕜 (StrongDual 𝕜 X))
      (toStrongDualB 𝕜 X).symm.toLinearMap <| Seminorm.IsBounded.of_real fun _ ↦ by
        let hU := NormedSpace.isVonNBounded_closedBall 𝕜 X (1 : ℝ)
        refine ⟨{⟨Metric.closedBall (0 : X) 1, hU⟩}, 1, fun φ ↦ ?_⟩
        simp only [Finset.sup_singleton, StrongDualB.seminormFamily_apply, coe_normSeminorm,
          one_mul]
        exact ContinuousLinearMap.opNorm_le_of_unit_norm (apply_nonneg _ _) fun x hx ↦
          norm_apply_le_boundedPolarSeminorm hU _ (by simp [hx]) }

section NormedAPI
variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
/-- Forward application of `strongDualBEquivNormed` agrees with `toStrongDualB`. -/
@[simp] theorem strongDualBEquivNormed_apply (ψ : StrongDual 𝕜 X) :
    strongDualBEquivNormed 𝕜 X ψ = toStrongDualB 𝕜 X ψ := by rfl

/-- Inverse application of `strongDualBEquivNormed` agrees with `(toStrongDualB 𝕜 X).symm`. -/
@[simp] theorem strongDualBEquivNormed_symm_apply (φ : StrongDualB 𝕜 X) :
    (strongDualBEquivNormed 𝕜 X).symm φ = (toStrongDualB 𝕜 X).symm φ := by rfl
end NormedAPI

section NormedTheorems
variable (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
/-- A normed space `X` over `𝕜` is semi-reflexive iff `NormedSpace.inclusionInDoubleDual 𝕜 X` is
surjective. -/
theorem isSemiReflexive_iff_surjective_inclusionInDoubleDual :
    IsSemiReflexive 𝕜 X ↔ Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) := by
  rw [isSemiReflexive_iff]; let e := strongDualBEquivNormed 𝕜 X
  refine ⟨fun hsurj Λ ↦ ?_, fun hsurj Φ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hsurj (Λ.comp e.symm.toContinuousLinearMap)
    exact ⟨x, ContinuousLinearMap.ext fun ψ ↦ by
      simpa [NormedSpace.dual_def, e] using DFunLike.congr_fun hx (e ψ)⟩
  · obtain ⟨x, hx⟩ := hsurj (Φ.comp e.toContinuousLinearMap)
    exact ⟨x, ContinuousLinearMap.ext fun φ ↦ by
      simpa [NormedSpace.dual_def, e] using DFunLike.congr_fun hx (e.symm φ)⟩

/-- Every finite-dimensional normed space over `𝕜` is semi-reflexive. -/
instance FiniteDimensional.instIsSemiReflexive [FiniteDimensional 𝕜 X] : IsSemiReflexive 𝕜 X :=
  (isSemiReflexive_iff_surjective_inclusionInDoubleDual 𝕜 X).mpr
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional
end NormedTheorems

/-! ### 3. C-Sequential Spaces, Mazur Spaces, and the Wilansky–Kalton Theorem -/

section SeqOpenAndSeqContinuous
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
/-- `U ⊆ X` is sequentially open if sequences converging into `U` eventually lie in `U`. -/
def IsSeqOpen (U : Set X) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, x ∈ U → Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, u n ∈ U

/-- Definitional unfolding of `LocallyConvex.IsSeqOpen`. -/
theorem isSeqOpen_def (U : Set X) : IsSeqOpen U =
    (∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, x ∈ U → Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, u n ∈ U) := by rfl

/-- Characterization of `LocallyConvex.IsSeqOpen`. -/
@[simp] theorem isSeqOpen_iff {U : Set X} : IsSeqOpen U ↔
    ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, x ∈ U → Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, u n ∈ U := by rfl

/-- `U` is sequentially open if and only if `Uᶜ` is sequentially closed. -/
theorem isSeqOpen_iff_isSeqClosed_compl {U : Set X} : IsSeqOpen U ↔ IsSeqClosed Uᶜ := by
  rw [isSeqOpen_iff]; refine ⟨fun hU u x hu hx hxU ↦ ?_, fun hcompl u x hxU hx ↦ ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (hU hxU hx); exact hu N (hN N le_rfl)
  · by_contra hnot
    obtain ⟨φ, hφ_mono, hφ_mem⟩ := extraction_of_frequently_atTop
      (show ∃ᶠ n in atTop, u n ∈ Uᶜ by simpa [mem_compl_iff] using Filter.not_eventually.mp hnot)
    exact hcompl hφ_mem (hx.comp hφ_mono.tendsto_atTop) hxU

/-- Every open set is sequentially open. -/
theorem isSeqOpen_of_isOpen {U : Set X} (hU : IsOpen U) : IsSeqOpen U :=
  fun _ _ hx hu ↦ hu (hU.mem_nhds hx)

/-- A map `f : X → Y` is sequentially continuous if it preserves sequential limits. -/
def IsSeqContinuous (f : X → Y) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 (f x))

/-- Definitional unfolding of `LocallyConvex.IsSeqContinuous`. -/
theorem isSeqContinuous_def (f : X → Y) : IsSeqContinuous f =
    (∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 (f x))) := by rfl

/-- Bridge identifying `LocallyConvex.IsSeqContinuous` with Mathlib's `SeqContinuous`. -/
@[simp] theorem isSeqContinuous_iff_seqContinuous {f : X → Y} :
    IsSeqContinuous f ↔ SeqContinuous f := by rfl

/-- Every continuous map is sequentially continuous. -/
theorem isSeqContinuous_of_continuous {f : X → Y} (hf : Continuous f) : IsSeqContinuous f :=
  isSeqContinuous_iff_seqContinuous.mpr hf.seqContinuous

/-- On a sequential space, every sequentially continuous map is continuous. -/
theorem continuous_of_isSeqContinuous [SequentialSpace X] {f : X → Y} (hf : IsSeqContinuous f) :
    Continuous f := (isSeqContinuous_iff_seqContinuous.mp hf).continuous

/-- Preimages of sequentially open sets under sequentially continuous maps are `IsSeqOpen`. -/
theorem isSeqOpen_preimage {f : X → Y} {V : Set Y} (hV : IsSeqOpen V) (hf : IsSeqContinuous f) :
    IsSeqOpen (f ⁻¹' V) := fun _ _ hx hu ↦ hV hx (hf hu)
end SeqOpenAndSeqContinuous

section CSequentialBasic
variable (E : Type v) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
/-- A real TVS `E` is C-sequential if every sequentially open `ℝ`-convex set in `E` is open. -/
class IsCSequential : Prop where
  /-- Every convex sequentially open set in `E` is open. -/
  isOpen_of_convex_isSeqOpen : ∀ ⦃U : Set E⦄, Convex ℝ U → IsSeqOpen U → IsOpen U

/-- Characterization of `LocallyConvex.IsCSequential`. -/
theorem isCSequential_iff :
    IsCSequential E ↔ ∀ ⦃U : Set E⦄, Convex ℝ U → IsSeqOpen U → IsOpen U :=
  ⟨fun h ↦ h.isOpen_of_convex_isSeqOpen, fun h ↦ ⟨h⟩⟩

/-- Every sequential topological vector space is C-sequential. -/
instance SequentialSpace.instIsCSequential [SequentialSpace E] : IsCSequential E :=
  ⟨fun _ _ hU ↦ isClosed_compl_iff.mp (isSeqOpen_iff_isSeqClosed_compl.mp hU).isClosed⟩

/-- Every first-countable real topological vector space is C-sequential. -/
theorem FirstCountableTopology.isCSequential [FirstCountableTopology E] : IsCSequential E :=
  inferInstance
end CSequentialBasic

/-- Sequentially continuous `𝕜`-seminorms on a C-sequential TVS are continuous. -/
theorem IsCSequential.continuous_of_isSeqContinuous_seminorm {𝕜 : Type u} [RCLike 𝕜]
    {E : Type v} [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E] [IsCSequential E]
    {q : Seminorm 𝕜 E} (hq : IsSeqContinuous q) : Continuous q := by
  have hseq : IsSeqOpen (q.ball 0 1) := (show q.ball 0 1 = q ⁻¹' Iio (1 : ℝ) by ext; simp) ▸
    isSeqOpen_preimage (isSeqOpen_of_isOpen isOpen_Iio) hq
  have hopen := IsCSequential.isOpen_of_convex_isSeqOpen ((q.restrictScalars ℝ).convex_ball 0 1)
  exact q.continuous' (r := 1) <| Filter.mem_of_superset
    ((hopen hseq).mem_nhds (q.mem_ball_self zero_lt_one)) (Seminorm.ball_subset_closedBall _ _ _)

private lemma balancedCore_eq_iInter_sphere {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] {V : Set E} (h0 : (0 : E) ∈ V)
    (hV : Convex ℝ V) : balancedCore 𝕜 V = ⋂ θ ∈ Metric.sphere (0 : 𝕜) 1, θ • V := by
  rw [balancedCore_eq_iInter h0]
  refine Subset.antisymm (iInter₂_mono' fun θ hθ ↦ ⟨θ, by rw [mem_sphere_zero_iff_norm.mp hθ],
    Subset.rfl⟩) (iInter₂_mono' fun r hr ↦ ?_)
  have hr_pos : 0 < ‖r‖ := zero_lt_one.trans_le hr
  refine ⟨(‖r‖ : 𝕜)⁻¹ * r, by rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv,
    RCLike.norm_ofReal, abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne'], ?_⟩
  rintro _ ⟨y, hy, rfl⟩; dsimp only
  have hc := hV h0 hy (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr))
    (inv_nonneg.mpr hr_pos.le) (sub_add_cancel 1 _)
  refine ⟨‖r‖⁻¹ • y, by simpa using hc, ?_⟩
  dsimp only; rw [← algebraMap_smul 𝕜 (‖r‖⁻¹) y, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_inv,
    ← mul_smul, mul_comm]

/-- **Snipes's Seminorm Characterization**: `E` is C-sequential iff every sequentially continuous
`𝕜`-seminorm on `E` is continuous. -/
theorem isCSequential_iff_forall_seminorm (𝕜 : Type u) [RCLike 𝕜] (E : Type v)
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] :
    IsCSequential E ↔ ∀ q : Seminorm 𝕜 E, IsSeqContinuous q → Continuous q := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  refine ⟨fun _ _ hq ↦ IsCSequential.continuous_of_isSeqContinuous_seminorm hq, fun hsem ↦ ⟨?_⟩⟩
  intro U hU_conv hU_seq; rw [isOpen_iff_mem_nhds]; intro x₀ hx₀
  let V : Set E := (-x₀) +ᵥ U
  have hV_zero : (0 : E) ∈ V := ⟨x₀, hx₀, neg_add_cancel x₀⟩
  have hV_conv : Convex ℝ V := hU_conv.vadd (-x₀)
  have hV_seq : IsSeqOpen V := (show V = (x₀ + ·) ⁻¹' U by ext; simp [V,
    mem_vadd_set_iff_neg_vadd_mem]) ▸ isSeqOpen_preimage hU_seq
      (isSeqContinuous_of_continuous (by fun_prop))
  let W : Set E := balancedCore 𝕜 V
  have hW_zero : (0 : E) ∈ W := balancedCore_zero_mem hV_zero
  have hW_bal : Balanced 𝕜 W := balancedCore.balanced V
  have hW_balR : Balanced ℝ W := fun r hr ↦ by
    rintro _ ⟨y, hy, rfl⟩; dsimp only; rw [← algebraMap_smul 𝕜 r y, RCLike.algebraMap_eq_ofReal]
    exact hW_bal (r : 𝕜) (by simpa [RCLike.norm_ofReal, Real.norm_eq_abs] using hr)
      (smul_mem_smul_set hy)
  have hW_eq : W = ⋂ θ ∈ Metric.sphere (0 : 𝕜) 1, θ • V :=
    balancedCore_eq_iInter_sphere hV_zero hV_conv
  have hW_conv : Convex ℝ W := hW_eq ▸ convex_iInter₂ fun θ _ ↦ image_smul (a := θ) (t := V) ▸
    hV_conv.linear_image ((LinearMap.lsmul 𝕜 E θ).restrictScalars ℝ)
  have hW_seq : IsSeqOpen W := fun u x hxW hu ↦ by
    by_contra hnot
    obtain ⟨φ, hφ_mono, hφ_mem⟩ := extraction_of_frequently_atTop (Filter.not_eventually.mp hnot)
    choose θ hθ_mem hθ_not using fun k : ℕ ↦ (by
      have hk := hφ_mem k; rw [hW_eq, mem_iInter₂] at hk; push Not at hk; exact hk :
      ∃ θ ∈ Metric.sphere (0 : 𝕜) 1, u (φ k) ∉ θ • V)
    obtain ⟨θ₀, hθ₀_mem, ψ, hψ_mono, hψ_lim⟩ := (isCompact_sphere (0 : 𝕜) 1).tendsto_subseq hθ_mem
    have hθ₀_ne : θ₀ ≠ 0 := fun h0 ↦ by simpa [h0] using mem_sphere_zero_iff_norm.mp hθ₀_mem
    have hsmul_lim : Tendsto (fun m ↦ (θ (ψ m))⁻¹ • u (φ (ψ m))) atTop (𝓝 (θ₀⁻¹ • x)) :=
      (hψ_lim.inv₀ hθ₀_ne).smul (hu.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
    have hx_in : θ₀⁻¹ • x ∈ V := (mem_smul_set_iff_inv_smul_mem₀ hθ₀_ne V x).mp
      (mem_iInter₂.mp (hW_eq ▸ hxW) θ₀ hθ₀_mem)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hV_seq hx_in hsmul_lim)
    exact hθ_not (ψ M) ((mem_smul_set_iff_inv_smul_mem₀ (fun h0 ↦ by
      simpa [h0] using mem_sphere_zero_iff_norm.mp (hθ_mem (ψ M))) V _).mpr (hM M le_rfl))
  have hW_abs : Absorbent ℝ W := fun z ↦ by
    have hlim0 := (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).smul_const z
    rw [zero_smul] at hlim0; obtain ⟨N, hN⟩ := eventually_atTop.mp (hW_seq hW_zero hlim0)
    have hN_pos : 0 < (N : ℝ) + 1 := by positivity
    refine absorbs_iff_norm.mpr ⟨(N : ℝ) + 1, fun r hr ↦ singleton_subset_iff.mpr ?_⟩
    have hr_ne : r ≠ 0 := fun h0 ↦ by simp [h0] at hr; linarith
    rw [mem_smul_set_iff_inv_smul_mem₀ hr_ne, show r⁻¹ • z = (r⁻¹ * ((N : ℝ) + 1)) •
      ((((N : ℝ) + 1)⁻¹) • z) by rw [smul_smul, mul_assoc, mul_inv_cancel₀ hN_pos.ne', mul_one]]
    refine hW_balR _ ?_ (smul_mem_smul_set (hN N le_rfl))
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hN_pos]
    exact inv_mul_le_one_of_le₀ (by simpa [Real.norm_eq_abs] using hr) (abs_nonneg r)
  let q : Seminorm 𝕜 E := gaugeSeminorm hW_bal hW_conv hW_abs
  have hq_seq : IsSeqContinuous q := fun u x hu ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ by
    filter_upwards [hW_seq hW_zero (by simpa using (hu.sub_const x).const_smul (ε / 2)⁻¹ :
      Tendsto (fun n ↦ (ε / 2)⁻¹ • (u n - x)) atTop (𝓝 (0 : E)))] with n hn
    have hgle : q (u n - x) ≤ ε / 2 := gauge_le_of_mem (by positivity)
      ((mem_smul_set_iff_inv_smul_mem₀ (by positivity) W _).mpr hn)
    have hsub1 := sub_le_iff_le_add.mpr (by simpa using map_add_le_add q (u n - x) x)
    rw [Real.dist_eq]; refine (abs_sub_le_iff.mpr ⟨hsub1, sub_le_iff_le_add.mpr ?_⟩).trans_lt
      (hgle.trans_lt (half_lt_self hε))
    have h := map_add_le_add q (x - u n) (u n)
    rwa [sub_add_cancel, ← neg_sub (u n) x, map_neg_eq_map] at h
  have hV_nhds : V ∈ 𝓝 (0 : E) := Filter.mem_of_superset
    ((isOpen_lt (hsem q hq_seq) continuous_const).mem_nhds (by simp))
    ((setOfPred_gauge_lt_one_subset_self hW_conv hW_zero hW_abs).trans (balancedCore_subset V))
  exact (show (-x₀ + ·) ⁻¹' V = U by ext; simp [V, mem_vadd_set_iff_neg_vadd_mem]) ▸
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hV_nhds)

/-- `E` is a Mazur space if sequentially continuous `𝕜`-linear functionals are continuous. -/
class IsMazurSpace (𝕜 : Type u) [RCLike 𝕜] (E : Type v) [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Prop where
  /-- Every sequentially continuous `𝕜`-linear functional on `E` is continuous. -/
  continuous_of_seqContinuous_linear : ∀ f : E →ₗ[𝕜] 𝕜, IsSeqContinuous f → Continuous f

/-- Characterization of `LocallyConvex.IsMazurSpace`. -/
theorem isMazurSpace_iff (𝕜 : Type u) [RCLike 𝕜] (E : Type v) [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] :
    IsMazurSpace 𝕜 E ↔ ∀ f : E →ₗ[𝕜] 𝕜, IsSeqContinuous f → Continuous f :=
  ⟨fun h ↦ h.continuous_of_seqContinuous_linear, fun h ↦ ⟨h⟩⟩

/-- Every C-sequential topological vector space over `𝕜` is a Mazur space. -/
instance IsCSequential.instIsMazurSpace (𝕜 : Type u) [RCLike 𝕜] (E : Type v)
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [IsCSequential E] : IsMazurSpace 𝕜 E := by
  refine ⟨fun f hf ↦ continuous_of_continuousAt_zero f ?_⟩
  let q : Seminorm 𝕜 E := (normSeminorm 𝕜 𝕜).comp f
  have hq : Continuous q := IsCSequential.continuous_of_isSeqContinuous_seminorm
    (q := q) (fun _ _ hu ↦ continuous_norm.tendsto _ |>.comp (hf hu))
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [(isOpen_lt hq continuous_const).mem_nhds (by simpa [q] using hε)] with x hx
  simpa [q, dist_zero_right] using hx

/-- For any sequential topological vector space `E`, `WeakSpace 𝕜 E` is a Mazur space. -/
instance WeakSpace.instIsMazurSpace (𝕜 : Type u) [RCLike 𝕜] (E : Type v)
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [SequentialSpace E] :
    IsMazurSpace 𝕜 (WeakSpace 𝕜 E) := ⟨fun f hf ↦ by
  let G : StrongDual 𝕜 E := ⟨f.comp (toWeakSpace 𝕜 E).toLinearMap,
    continuous_of_isSeqContinuous fun _ x hu ↦
      hf ((toWeakSpaceCLM 𝕜 E).continuous.tendsto x |>.comp hu)⟩
  exact (show (f : WeakSpace 𝕜 E → 𝕜) = fun z ↦ WeakSpace.pairing 𝕜 E z G from rfl) ▸
    LinearMap.IsWeak.continuous_eval (WeakSpace.pairing 𝕜 E) G⟩

private lemma isSeqContinuous_linear_of_le_seminorm {𝕜 M : Type*} [RCLike 𝕜] [AddCommGroup M]
    [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M] {q : Seminorm 𝕜 M}
    (hq : IsSeqContinuous q) {Λ : M →ₗ[𝕜] 𝕜} (hΛ : ∀ z : M, ‖Λ z‖ ≤ q z) :
    IsSeqContinuous Λ := fun u z hu ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ by
  have hq0 : Tendsto (q ∘ fun n ↦ u n - z) atTop (𝓝 0) := by
    simpa using hq (by simpa using hu.sub_const z : Tendsto (fun n ↦ u n - z) atTop (𝓝 (0 : M)))
  filter_upwards [(tendsto_order.mp hq0).2 ε hε] with n hn
  rw [Function.comp_apply, dist_eq_norm, ← map_sub]; exact (hΛ (u n - z)).trans_lt hn

private lemma exists_linear_norm_eq_seminorm {𝕜 M : Type*} [RCLike 𝕜] [AddCommGroup M]
    [Module 𝕜 M] (q : Seminorm 𝕜 M) (x₀ : M) :
    ∃ Λ : M →ₗ[𝕜] 𝕜, (∀ z : M, ‖Λ z‖ ≤ q z) ∧ ‖Λ x₀‖ = q x₀ := by
  by_cases hx₀ : x₀ = 0; · exact ⟨0, fun _ ↦ by simp [apply_nonneg], by simp [hx₀]⟩
  · let S : Submodule 𝕜 M := Submodule.span 𝕜 {x₀}
    let coord : S →ₗ[𝕜] 𝕜 := (LinearEquiv.toSpanNonzeroSingleton 𝕜 M x₀ hx₀).symm.toLinearMap
    let f : S →ₗ[𝕜] 𝕜 := coord.smulRight ((q x₀ : ℝ) : 𝕜)
    have hcoord : coord ⟨x₀, Submodule.mem_span_singleton_self x₀⟩ = 1 :=
      LinearEquiv.coord_self 𝕜 M x₀ hx₀
    have hf_le : ∀ z : S, ‖f z‖ ≤ q (z : M) := fun z ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp z.property
      rw [show z = c • ⟨x₀, Submodule.mem_span_singleton_self x₀⟩ from Subtype.ext hc.symm,
        map_smul, LinearMap.smulRight_apply, hcoord, one_smul, smul_eq_mul, norm_mul,
        RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg q x₀), Submodule.coe_smul,
        map_smul_eq_mul]
    obtain ⟨Λ, hΛ_ext, hΛ_le⟩ := Module.Dual.exists_extension_of_le_seminorm S f hf_le
    refine ⟨Λ, hΛ_le, ?_⟩
    rw [show Λ x₀ = f ⟨x₀, Submodule.mem_span_singleton_self x₀⟩ from
      hΛ_ext ⟨x₀, Submodule.mem_span_singleton_self x₀⟩, LinearMap.smulRight_apply, hcoord,
      one_smul, RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg q x₀)]

/-- **Wilansky–Kalton Theorem on `MackeySpace` (Seminorm Form)**: if `MackeySpace B` is a Mazur
space, then every sequentially continuous `𝕜`-seminorm on `MackeySpace B` is continuous. -/
theorem MackeySpace.continuous_seminorm_of_isMazurSpace {𝕜 : Type u} [RCLike 𝕜]
    {E : Type v} {F : Type w} [AddCommGroup E] [Module 𝕜 E] [AddCommMonoid F] [Module 𝕜 F]
    [Module ℝ F] [IsScalarTower ℝ 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
    [IsMazurSpace 𝕜 (MackeySpace B)] {q : Seminorm 𝕜 (MackeySpace B)}
    (hq : IsSeqContinuous q) : Continuous q := by
  let Kq : Set F := {y : F | ∀ x : E, ‖B x y‖ ≤ q (toMackeySpace B x)}
  have hKq : B.IsMackeyDisk Kq := by
    refine ⟨fun x ↦ by simp [apply_nonneg], fun c hc ↦ ?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩ x; rw [map_smul, smul_eq_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans ((one_mul _).trans_le (hy x))
    · exact (show Kq = ⋂ x, ((B x).restrictScalars ℝ) ⁻¹' Metric.closedBall 0
          (q (toMackeySpace B x)) by ext; simp [Kq, Metric.mem_closedBall, dist_zero_right]) ▸
        convex_iInter fun x ↦ (convex_closedBall 0 _).linear_preimage ((B x).restrictScalars ℝ)
    · let g : WeakBilin B.flip → (E → 𝕜) := fun y x ↦ WeakBilin.pairing B.flip y x
      obtain ⟨_, hcpt⟩ := isClosed_and_isCompact_linear_le 𝕜 (fun x ↦ q (toMackeySpace B x))
      have hpre : g ⁻¹' (range (DFunLike.coe : (E →ₗ[𝕜] 𝕜) → (E → 𝕜)) ∩
          ⋂ x : E, {f : E → 𝕜 | ‖f x‖ ≤ q (toMackeySpace B x)}) =
          (WeakBilin.linearEquiv B.flip 𝕜).symm '' Kq := by
        ext y
        refine ⟨fun hy ↦ ⟨WeakBilin.linearEquiv B.flip 𝕜 y, fun x ↦ ?_, by simp⟩, ?_⟩
        · simpa [g, WeakBilin.pairing_apply] using mem_iInter.mp hy.2 x
        · rintro ⟨z, hz, rfl⟩
          exact ⟨⟨B.flip z, funext fun x ↦ by simp [g, WeakBilin.pairing_apply]⟩,
            mem_iInter.mpr fun x ↦ by simpa [g, WeakBilin.pairing_apply] using hz x⟩
      refine hpre ▸
        (LinearMap.IsWeak.isInducing (WeakBilin.pairing B.flip)).isCompact_preimage' hcpt ?_
      rintro _ ⟨⟨φ, rfl⟩, hbd⟩
      let Λ : MackeySpace B →ₗ[𝕜] 𝕜 := φ.comp (toMackeySpace B).symm.toLinearMap
      obtain ⟨y, hy⟩ := mackeyEval_surjective B ⟨Λ,
        IsMazurSpace.continuous_of_seqContinuous_linear Λ (isSeqContinuous_linear_of_le_seminorm
          hq fun z ↦ by simpa [Λ] using mem_iInter.mp hbd ((toMackeySpace B).symm z))⟩
      refine ⟨(WeakBilin.linearEquiv B.flip 𝕜).symm y, funext fun x ↦ ?_⟩
      have h := DFunLike.congr_fun hy (toMackeySpace B x)
      simp only [mackeyEval_apply, toMackeySpace_symm_apply, ContinuousLinearMap.coe_mk',
        LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, Λ] at h
      simpa [g, WeakBilin.pairing_apply] using h
  have hq_eq : q = MackeySpace.seminormFamily B ⟨Kq, hKq⟩ := by
    ext z; rw [MackeySpace.seminormFamily_apply]
    refine le_antisymm ?_ ((B.mackeySeminorm_le_iff hKq).mpr fun _ hy ↦ by
      simpa using hy ((toMackeySpace B).symm z))
    obtain ⟨Λ, hΛ_le, hΛ_eq⟩ := exists_linear_norm_eq_seminorm q z
    obtain ⟨y, hy⟩ := mackeyEval_surjective B ⟨Λ,
      IsMazurSpace.continuous_of_seqContinuous_linear Λ
        (isSeqContinuous_linear_of_le_seminorm hq hΛ_le)⟩
    rw [← (congr_arg norm (DFunLike.congr_fun hy z)).trans hΛ_eq]
    exact B.norm_apply_le_mackeySeminorm hKq _ fun x ↦
      (congr_arg norm (DFunLike.congr_fun hy (toMackeySpace B x))).trans_le
        (hΛ_le (toMackeySpace B x))
  exact hq_eq ▸ (MackeySpace.withSeminorms B).continuous_seminorm ⟨Kq, hKq⟩

section MackeyEquivalence
variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v} {F : Type w} [AddCommGroup E] [Module 𝕜 E]
  [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [AddCommMonoid F] [Module 𝕜 F] [Module ℝ F]
  [IsScalarTower ℝ 𝕜 F] (B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)
/-- **Wilansky–Kalton Theorem on `MackeySpace`**: if `MackeySpace B` is a Mazur space, then
`MackeySpace B` is C-sequential. -/
theorem MackeySpace.isCSequential_of_isMazurSpace [IsMazurSpace 𝕜 (MackeySpace B)] :
    IsCSequential (MackeySpace B) :=
  (isCSequential_iff_forall_seminorm 𝕜 (MackeySpace B)).mpr fun _ hq ↦
    MackeySpace.continuous_seminorm_of_isMazurSpace B hq

/-- On `MackeySpace B`, being C-sequential is equivalent to being a Mazur space. -/
theorem MackeySpace.isCSequential_iff_isMazurSpace :
    IsCSequential (MackeySpace B) ↔ IsMazurSpace 𝕜 (MackeySpace B) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ MackeySpace.isCSequential_of_isMazurSpace B⟩
end MackeyEquivalence

/-! ### 4. Concrete Positive and Negative Separation Witnesses -/

-- Positive witnesses on `EuclideanSpace ℝ (Fin 2)`: nontrivial, sequentially complete,
-- semi-reflexive, C-sequential, and Mazur.
example :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ IsSeqComplete (EuclideanSpace ℝ (Fin 2)) ∧
      IsSemiReflexive ℝ (EuclideanSpace ℝ (Fin 2)) ∧ IsCSequential (EuclideanSpace ℝ (Fin 2)) ∧
      IsMazurSpace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Infinite-dimensional semi-reflexive witness: `ℓ²(ℕ, 𝕜)` is semi-reflexive over `𝕜`. -/
theorem isSemiReflexive_lp_two (𝕜 : Type u) [RCLike 𝕜] :
    IsSemiReflexive 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  (isSemiReflexive_iff_surjective_inclusionInDoubleDual 𝕜 _).mpr
    (lp.surjective_inclusionInDoubleDual (by norm_num) (by simp))

/-- Negative witness: `ℓ¹(ℕ, 𝕜)` is not semi-reflexive. -/
theorem not_isSemiReflexive_lp_one (𝕜 : Type u) [RCLike 𝕜] :
    ¬ IsSemiReflexive 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) :=
  (isSemiReflexive_iff_surjective_inclusionInDoubleDual 𝕜 _).not.mpr
    lp.not_surjective_inclusionInDoubleDual_one

/-- Negative witness: `c₀ = ZeroAtInftyContinuousMap ℕ 𝕜` is not semi-reflexive. -/
theorem not_isSemiReflexive_zeroAtInfty_nat (𝕜 : Type u) [RCLike 𝕜] :
    ¬ IsSemiReflexive 𝕜 (ZeroAtInftyContinuousMap ℕ 𝕜) :=
  (isSemiReflexive_iff_surjective_inclusionInDoubleDual 𝕜 _).not.mpr
    ZeroAtInftyContinuousMap.not_surjective_inclusionInDoubleDual

/-- Sharpness witness: `WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1)` is Mazur and not C-sequential. -/
theorem isMazurSpace_and_not_isCSequential_weakSpace_lp_one :
    IsMazurSpace ℝ (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) ∧
      ¬ IsCSequential (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) := by
  refine ⟨inferInstance, fun hCS ↦ ?_⟩
  let X := lp (fun _ : ℕ ↦ ℝ) 1
  let q : Seminorm ℝ (WeakSpace ℝ X) := (normSeminorm ℝ X).comp (toWeakSpace ℝ X).symm.toLinearMap
  have hq_cont : Continuous q := @IsCSequential.continuous_of_isSeqContinuous_seminorm ℝ _
    (WeakSpace ℝ X) _ _ _ _ _ _ _ hCS q fun _ _ hu ↦
      continuous_norm.tendsto _ |>.comp (lp.tendsto_of_tendsto_toWeakSpace_one hu)
  obtain ⟨s, C, _, hle⟩ := Seminorm.bound_of_continuous
    (LinearMap.IsWeak.withSeminorms (WeakSpace.pairing ℝ X)) q hq_cont
  let F : X →ₗ[ℝ] (s → ℝ) := LinearMap.pi fun φ ↦ φ.val.toLinearMap
  let S : Submodule ℝ X := LinearMap.ker F
  have : FiniteDimensional ℝ (X ⧸ S) := LinearEquiv.finiteDimensional F.quotKerEquivRange.symm
  have hS_nontriv : S ≠ ⊥ := fun hbot ↦ by
    have : FiniteDimensional ℝ S := by rw [hbot]; infer_instance
    have : FiniteDimensional ℝ X := Module.Finite.of_submodule_quotient S
    exact not_isSemiReflexive_lp_one ℝ (FiniteDimensional.instIsSemiReflexive ℝ X)
  obtain ⟨x₀, hx₀S, hx₀_ne⟩ := S.ne_bot_iff.mp hS_nontriv
  have hsup := Seminorm.finset_sup_apply_le
    (p := (WeakSpace.pairing ℝ X).toSeminormFamily)
    (s := s) (x := toWeakSpace ℝ X x₀) le_rfl fun φ hφ ↦ by
      rw [LinearMap.toSeminormFamily_apply, WeakSpace.pairing_apply_toWeakSpace_apply]
      exact (norm_eq_zero.mpr (congr_fun hx₀S ⟨φ, hφ⟩)).le
  exact (norm_pos_iff.mpr hx₀_ne).not_ge <| (hle (toWeakSpace ℝ X x₀)).trans
    ((mul_le_mul_of_nonneg_left hsup C.coe_nonneg).trans_eq (mul_zero _))

end LocallyConvex
