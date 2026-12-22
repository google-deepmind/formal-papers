module

public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.Normed.Module.WeakDual

import PaperLib.Analysis.LocallyConvex.Bornological
import Mathlib.Analysis.LocallyConvex.ContinuousOfBounded
import TauCeti.Analysis.LocallyConvex.Bipolar
import TauCeti.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.LocallyConvex.WeakDual.Annihilator
public import TauCeti.Analysis.LocallyConvex.WeakDual.BanachAlaoglu

/-!
# Pták B-Completeness and the Pták Open Mapping Theorem

This module formalizes nearly open linear maps, almost weak-$*$ closed subsets of the continuous
dual, Pták (B-complete) topological vector spaces, the general topological vector space
Banach--Alaoglu compactness theorem for polars of $0$-neighborhoods, quotient permanence of Pták
spaces, and Pták's open mapping theorem (both in nearly open and barrelled-target forms).

## Main declarations

- `LinearMap.IsNearlyOpen`, `LinearMap.isNearlyOpen_iff_of_surjective`,
  `LinearMap.IsNearlyOpen.of_isOpenMap`: nearly open linear maps and characterizations.
- `StrongDual.IsAlmostWeakStarClosed`, `StrongDual.IsAlmostWeakStarClosed.of_isClosed`,
  `PtakSpace`, `ptakSpace_iff`: almost $\sigma(E', E)$-closed dual subsets and Pták B-complete
  spaces.
- `WeakDual.isCompact_polar_of_mem_nhds`: general topological vector space Banach--Alaoglu
  compactness of polars of $0$-neighborhoods.
- `LinearMap.isNearlyOpen_of_barrelledSpace`, `PtakSpace.quotient`: barrelled near-openness and
  quotient permanence of Pták spaces.
- `LinearMap.isOpenMap_of_isNearlyOpen`, `ContinuousLinearMap.isOpenMap_of_isNearlyOpen`,
  `LinearMap.isOpenMap_of_barrelledSpace`, `ContinuousLinearMap.isOpenMap_ptak`: Pták's open
  mapping theorem in nearly open and barrelled-target forms.
-/

@[expose] public section

open Bornology Filter Function Set Topology
open scoped ComplexOrder Pointwise

section InternalHelpers

private lemma locallyConvexSpace_quotient {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [LocallyConvexSpace ℝ E]
    (N : Submodule 𝕜 E) : LocallyConvexSpace ℝ (E ⧸ N) := by
  let qR : E →ₗ[ℝ] E ⧸ N := N.mkQ.restrictScalars ℝ
  refine LocallyConvexSpace.ofBasisZero ℝ (E ⧸ N) (qR '' ·) (fun s ↦ s ∈ 𝓝 0 ∧ Convex ℝ s)
    ⟨fun V ↦ ⟨fun hV ↦ ?_, fun ⟨U, ⟨hU, _⟩, hUV⟩ ↦
      mem_of_superset (by simpa [qR] using N.isOpenMap_mkQ.image_mem_nhds hU) hUV⟩⟩
    fun _ ⟨_, hsc⟩ ↦ hsc.linear_image qR
  obtain ⟨U, hU, hUV⟩ := (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp
    (N.continuous_mkQ.continuousAt.preimage_mem_nhds (by simpa using hV))
  exact ⟨U, hU, image_subset_iff.mpr hUV⟩

private lemma AbsConvex.linear_image {𝕜 E F : Type*} [SeminormedRing 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    {s : Set E} (hs : AbsConvex 𝕜 s) (f : E →ₗ[𝕜] F) : AbsConvex 𝕜 (f '' s) :=
  ⟨by rintro c hc _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨c • x, hs.1 c hc (smul_mem_smul_set hx), f.map_smul c x⟩,
   hs.2.linear_image f⟩

private lemma absorbent_image_of_surjective {𝕜 E F : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    {f : E →ₗ[𝕜] F} (hf : Surjective f) {s : Set E} (hs : Absorbent 𝕜 s) :
    Absorbent 𝕜 (f '' s) := fun y ↦ by
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨r, _, hr⟩ := (hs x).exists_pos
  refine Absorbs.of_norm ⟨r, fun c hc z hz ↦ ?_⟩
  rw [mem_singleton_iff.mp hz]
  obtain ⟨u, hu, hcu⟩ := hr c hc (mem_singleton x)
  exact ⟨f u, mem_image_of_mem f hu, (f.map_smul c u).symm.trans (congr_arg f hcu)⟩

end InternalHelpers

section Definitions

section NearlyOpen
variable {𝕜 E F : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]

/-- A $\mathbb{K}$-linear map $T \colon E \to F$ between topological modules is *nearly open* if
for every $0$-neighborhood $U \subseteq E$, the subspace trace of $\overline{T(U)}$ on $T(E)$ is a
neighborhood of $0$ in $T(E)$. -/
def LinearMap.IsNearlyOpen (T : E →ₗ[𝕜] F) : Prop :=
  ∀ U ∈ 𝓝 (0 : E), (LinearMap.range T).subtype ⁻¹' closure (T '' U) ∈ 𝓝 (0 : LinearMap.range T)

/-- Definitional unfolding of `LinearMap.IsNearlyOpen`. -/
lemma LinearMap.isNearlyOpen_def (T : E →ₗ[𝕜] F) :
    T.IsNearlyOpen = (∀ U ∈ 𝓝 (0 : E),
      (LinearMap.range T).subtype ⁻¹' closure (T '' U) ∈ 𝓝 (0 : LinearMap.range T)) := rfl

/-- Characterization of `LinearMap.IsNearlyOpen`. -/
@[simp, grind =] theorem LinearMap.isNearlyOpen_iff {T : E →ₗ[𝕜] F} :
    T.IsNearlyOpen ↔ ∀ U ∈ 𝓝 (0 : E),
      (LinearMap.range T).subtype ⁻¹' closure (T '' U) ∈ 𝓝 (0 : LinearMap.range T) := Iff.rfl

/-- For a surjective linear map $T \colon E \to F$, near openness is equivalent to
$\overline{T(U)} \in \mathcal{N}_0(F)$ for every $U \in \mathcal{N}_0(E)$. -/
theorem LinearMap.isNearlyOpen_iff_of_surjective {T : E →ₗ[𝕜] F} (hT : Surjective T) :
    T.IsNearlyOpen ↔ ∀ U ∈ 𝓝 (0 : E), closure (T '' U) ∈ 𝓝 (0 : F) := by
  have hopen : Topology.IsOpenEmbedding (LinearMap.range T).subtype :=
    { toIsEmbedding := Topology.IsEmbedding.subtypeVal
      isOpen_range := by
        have hr : Set.range (LinearMap.range T).subtype = univ :=
          eq_univ_of_forall fun y ↦ ⟨⟨y, hT y⟩, rfl⟩
        exact hr ▸ isOpen_univ }
  refine forall₂_congr fun U _ ↦ ⟨fun h ↦ mem_of_superset
    (by simpa using hopen.isOpenMap.image_mem_nhds h) (image_preimage_subset _ _),
    fun h ↦ continuous_subtypeVal.continuousAt.preimage_mem_nhds (by simpa using h)⟩

/-- Every open linear map between topological modules is nearly open. -/
theorem LinearMap.IsNearlyOpen.of_isOpenMap {T : E →ₗ[𝕜] F} (hT : IsOpenMap T) :
    T.IsNearlyOpen := by
  intro U hU
  have hmem : T '' U ∈ 𝓝 (0 : F) := by simpa using hT.image_mem_nhds hU
  exact continuous_subtypeVal.continuousAt.preimage_mem_nhds
    (mem_of_superset (by simpa using hmem) subset_closure)

end NearlyOpen

section AlmostWeakStarClosed
variable {𝕜 E : Type*} [NormedCommRing 𝕜] [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- A subset $Q \subseteq E'$ of the continuous dual is *almost $\sigma(E', E)$-closed* if
$Q \cap U^\circ$ is $\sigma(E', E)$-closed in `WeakDual 𝕜 E` for every $0$-neighborhood
$U \subseteq E$. -/
def StrongDual.IsAlmostWeakStarClosed (Q : Set (StrongDual 𝕜 E)) : Prop :=
  ∀ U ∈ 𝓝 (0 : E), IsClosed (StrongDual.toWeakDual '' (Q ∩ StrongDual.polar 𝕜 U))

/-- Definitional unfolding of `StrongDual.IsAlmostWeakStarClosed`. -/
lemma StrongDual.isAlmostWeakStarClosed_def (Q : Set (StrongDual 𝕜 E)) :
    StrongDual.IsAlmostWeakStarClosed Q =
      (∀ U ∈ 𝓝 (0 : E), IsClosed (StrongDual.toWeakDual '' (Q ∩ StrongDual.polar 𝕜 U))) := rfl

/-- Characterization of `StrongDual.IsAlmostWeakStarClosed`. -/
@[simp, grind =] theorem StrongDual.isAlmostWeakStarClosed_iff {Q : Set (StrongDual 𝕜 E)} :
    StrongDual.IsAlmostWeakStarClosed Q ↔
      ∀ U ∈ 𝓝 (0 : E), IsClosed (StrongDual.toWeakDual '' (Q ∩ StrongDual.polar 𝕜 U)) := Iff.rfl

end AlmostWeakStarClosed

/-- Every weak-$*$ closed subset of the continuous dual is almost weak-$*$ closed. -/
theorem StrongDual.IsAlmostWeakStarClosed.of_isClosed {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {Q : Set (StrongDual 𝕜 E)}
    (hQ : IsClosed (StrongDual.toWeakDual '' Q)) : StrongDual.IsAlmostWeakStarClosed Q := by
  intro U _
  rw [image_inter StrongDual.toWeakDual.injective]
  have hpol : StrongDual.toWeakDual '' StrongDual.polar 𝕜 U = WeakDual.polar 𝕜 U := by
    ext φ; exact ⟨fun ⟨ψ, hψ, h⟩ ↦ h ▸ hψ, fun hφ ↦ ⟨φ.toStrongDual, hφ, rfl⟩⟩
  rw [hpol]
  exact hQ.inter (WeakDual.isClosed_polar 𝕜 U)

/-- A topological module $E$ over $\mathbb{K}$ is a *Pták space* (or *B-complete*) if every almost
$\sigma(E', E)$-closed $\mathbb{K}$-linear subspace $Q \le E'$ is $\sigma(E', E)$-closed. -/
class PtakSpace (𝕜 E : Type*) [NormedCommRing 𝕜] [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] : Prop where
  /-- Every almost weak-$*$ closed submodule of the strong dual is weak-$*$ closed. -/
  isClosed_of_isAlmostWeakStarClosed :
    ∀ Q : Submodule 𝕜 (StrongDual 𝕜 E),
      StrongDual.IsAlmostWeakStarClosed (Q : Set (StrongDual 𝕜 E)) →
        IsClosed (StrongDual.toWeakDual '' (Q : Set (StrongDual 𝕜 E)))

/-- Characterization of `PtakSpace 𝕜 E` via weak-$*$ closedness of almost weak-$*$ closed dual
submodules. -/
theorem ptakSpace_iff (𝕜 E : Type*) [NormedCommRing 𝕜] [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    PtakSpace 𝕜 E ↔ ∀ Q : Submodule 𝕜 (StrongDual 𝕜 E),
      StrongDual.IsAlmostWeakStarClosed (Q : Set (StrongDual 𝕜 E)) →
        IsClosed (StrongDual.toWeakDual '' (Q : Set (StrongDual 𝕜 E))) :=
  ⟨fun h ↦ h.isClosed_of_isAlmostWeakStarClosed, fun h ↦ ⟨h⟩⟩

end Definitions

section PtakOpenMapping

/-- Every surjective $\mathbb{K}$-linear map from a locally convex space $E$ onto a barrelled space
$F$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is nearly open. -/
theorem LinearMap.isNearlyOpen_of_barrelledSpace {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [BarrelledSpace 𝕜 F]
    {T : E →ₗ[𝕜] F} (hT : Surjective T) : T.IsNearlyOpen := by
  have : LocallyConvexSpace 𝕜 E := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
  rw [LinearMap.isNearlyOpen_iff_of_surjective hT]
  intro U hU
  obtain ⟨V, ⟨hV_nhds, hV_abs⟩, hVU⟩ := (nhds_hasBasis_absConvex 𝕜 E).mem_iff.mp hU
  have hTV_abs : AbsConvex 𝕜 (T '' V) := hV_abs.linear_image T
  have hV_real : Absorbent ℝ V := by
    have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
    exact absorbent_nhds_zero hV_nhds
  have hTV_absorbent : Absorbent ℝ (closure (T '' V)) :=
    (absorbent_image_of_surjective (f := T.restrictScalars ℝ) hT hV_real).mono subset_closure
  have hbar : IsBarrel 𝕜 (closure (T '' V)) :=
    isBarrel_iff.mpr ⟨isClosed_closure, hTV_absorbent, hTV_abs.closure⟩
  exact mem_of_superset ((barrelledSpace_iff_forall_isBarrel_mem_nhds.mp inferInstance) _ hbar)
    (closure_mono (image_mono hVU))

private noncomputable def quotientStrongDualEmbed {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (N : Submodule 𝕜 E) :
    StrongDual 𝕜 (E ⧸ N) →ₗ[𝕜] StrongDual 𝕜 E :=
  { toFun ψ := ψ.comp ⟨N.mkQ, N.continuous_mkQ⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }

private noncomputable def quotientWeakDualEmbed {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (N : Submodule 𝕜 E) :
    WeakDual 𝕜 (E ⧸ N) →ₗ[𝕜] WeakDual 𝕜 E :=
  StrongDual.toWeakDual.toLinearMap.comp
    ((quotientStrongDualEmbed N).comp WeakDual.toStrongDual.toLinearMap)

private lemma isClosedEmbedding_quotientWeakDualEmbed {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (N : Submodule 𝕜 E) :
    Topology.IsClosedEmbedding (quotientWeakDualEmbed N) := by
  have he₁ : Topology.IsEmbedding ((↑) : WeakDual 𝕜 (E ⧸ N) → (E ⧸ N) → 𝕜) :=
    WeakDual.isWeak.isEmbedding ContinuousLinearMap.coe_injective
  have he₂ : Topology.IsEmbedding ((↑) : WeakDual 𝕜 E → E → 𝕜) :=
    WeakDual.isWeak.isEmbedding ContinuousLinearMap.coe_injective
  have hpi : Topology.IsInducing (fun g : (E ⧸ N) → 𝕜 ↦ g ∘ N.mkQ) := by
    rw [Topology.isInducing_iff, Pi.topologicalSpace, Pi.topologicalSpace, induced_iInf]
    refine le_antisymm (le_iInf fun x ↦ by rw [induced_compose]; exact iInf_le _ (N.mkQ x))
      (le_iInf fun q ↦ ?_)
    obtain ⟨x, rfl⟩ := N.mkQ_surjective q
    exact (iInf_le _ x).trans (by rw [induced_compose]; rfl)
  have hcomp : (fun g : (E ⧸ N) → 𝕜 ↦ g ∘ N.mkQ) ∘ ((↑) : WeakDual 𝕜 (E ⧸ N) → _) =
      ((↑) : WeakDual 𝕜 E → _) ∘ quotientWeakDualEmbed N := rfl
  have hrange : Set.range (quotientWeakDualEmbed N) =
      ((N.orthogonalBilin (topDualPairing 𝕜 E).flip).map
        StrongDual.toWeakDual.toLinearMap : Set (WeakDual 𝕜 E)) := by
    ext φ; simp only [mem_range, SetLike.mem_coe, Submodule.mem_map]
    refine ⟨?_, fun ⟨φ₀, hφ₀, h⟩ ↦ h ▸ ⟨StrongDual.toWeakDual
      ⟨N.liftQ φ₀.toLinearMap fun x hx ↦ Submodule.mem_orthogonalBilin.mp hφ₀ x hx,
       N.isQuotientMap_mkQ.continuous_iff.mpr φ₀.continuous⟩, DFunLike.coe_injective rfl⟩⟩
    rintro ⟨ψ, rfl⟩
    refine ⟨quotientStrongDualEmbed N ψ.toStrongDual,
      Submodule.mem_orthogonalBilin.mpr fun x hx ↦ ?_, rfl⟩
    change ψ.toStrongDual (Submodule.Quotient.mk x) = 0
    rw [(Submodule.Quotient.mk_eq_zero N).mpr hx, map_zero]
  refine
    { toIsInducing := he₂.isInducing.of_comp_iff.mp (hcomp ▸ hpi.comp he₁.isInducing)
      injective := fun _ _ h ↦ DFunLike.coe_injective <| funext fun q ↦
        let ⟨x, hx⟩ := N.mkQ_surjective q; hx ▸ DFunLike.congr_fun h x
      isClosed_range := hrange ▸ N.isClosed_map_orthogonalBilin_topDualPairing_flip }

/-- Quotient permanence of Pták B-completeness: if $E$ is Pták over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ and $N \le E$ is a $\mathbb{K}$-submodule, then $E / N$
is Pták over $\mathbb{K}$. -/
theorem PtakSpace.quotient {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [ContinuousAdd E] [PtakSpace 𝕜 E] (N : Submodule 𝕜 E) :
    PtakSpace 𝕜 (E ⧸ N) := by
  have hce := isClosedEmbedding_quotientWeakDualEmbed N
  refine ⟨fun Q hQ ↦ ?_⟩
  let Q' : Submodule 𝕜 (StrongDual 𝕜 E) := Q.map (quotientStrongDualEmbed N)
  have hQ'_closed := PtakSpace.isClosed_of_isAlmostWeakStarClosed Q' fun U hU ↦ by
    have himg : StrongDual.toWeakDual '' ((Q' : Set (StrongDual 𝕜 E)) ∩ StrongDual.polar 𝕜 U) =
        quotientWeakDualEmbed N '' (StrongDual.toWeakDual ''
          ((Q : Set (StrongDual 𝕜 (E ⧸ N))) ∩ StrongDual.polar 𝕜 (N.mkQ '' U))) := by
      ext φ; simp only [Q', SetLike.mem_coe, Submodule.mem_map, mem_image, mem_inter_iff]
      exact ⟨fun ⟨_, ⟨⟨ψ, hψQ, rfl⟩, hU'⟩, h⟩ ↦ h ▸ ⟨StrongDual.toWeakDual ψ,
          ⟨ψ, ⟨hψQ, fun _ ⟨x, hx, hx'⟩ ↦ hx' ▸ hU' x hx⟩, rfl⟩, rfl⟩,
        fun ⟨_, ⟨ψ, ⟨hψQ, hqU'⟩, rfl⟩, h⟩ ↦ h ▸ ⟨quotientStrongDualEmbed N ψ,
          ⟨⟨ψ, hψQ, rfl⟩, fun x hx ↦ hqU' (N.mkQ x) (mem_image_of_mem N.mkQ hx)⟩, rfl⟩⟩
    exact himg ▸ hce.isClosedMap _ (hQ _ (by simpa using N.isOpenMap_mkQ.image_mem_nhds hU))
  have hpre : StrongDual.toWeakDual '' (Q : Set (StrongDual 𝕜 (E ⧸ N))) =
      quotientWeakDualEmbed N ⁻¹' (StrongDual.toWeakDual '' (Q' : Set (StrongDual 𝕜 E))) := by
    ext ψ; simp only [Q', SetLike.mem_coe, Submodule.mem_map, mem_image, mem_preimage]
    exact ⟨fun ⟨ψ₀, hψ₀, h⟩ ↦ h ▸ ⟨quotientStrongDualEmbed N ψ₀, ⟨ψ₀, hψ₀, rfl⟩, rfl⟩,
      fun ⟨_, ⟨ψ₁, hψ₁, rfl⟩, h_eq⟩ ↦ ⟨ψ₁, hψ₁, hce.injective h_eq⟩⟩
  exact hpre ▸ hQ'_closed.preimage hce.continuous

section PtakOpenMapTheorems
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [PtakSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
  [LocallyConvexSpace ℝ F] [T2Space F]

private lemma isOpenMap_of_bijective_isNearlyOpen
    {T : E →ₗ[𝕜] F} (hT_cont : Continuous T) (hT_bij : Bijective T) (hT_near : T.IsNearlyOpen) :
    IsOpenMap T := by
  have : LocallyConvexSpace 𝕜 E := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
  have hnear' := (LinearMap.isNearlyOpen_iff_of_surjective hT_bij.2).mp hT_near
  let T_clm : E →L[𝕜] F := ⟨T, hT_cont⟩
  let transpose : StrongDual 𝕜 F →ₗ[𝕜] StrongDual 𝕜 E :=
    { toFun ψ := ψ.comp T_clm, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let transposeW : WeakDual 𝕜 F → WeakDual 𝕜 E := fun ψ ↦
    StrongDual.toWeakDual (transpose ψ.toStrongDual)
  have htransposeW_cont : Continuous transposeW :=
    WeakDual.continuous_of_continuous_eval fun x ↦ WeakDual.continuous_eval continuous_id (T x)
  let Q : Submodule 𝕜 (StrongDual 𝕜 E) := LinearMap.range transpose
  have hQ_closed : IsClosed (StrongDual.toWeakDual '' (Q : Set (StrongDual 𝕜 E))) :=
    PtakSpace.isClosed_of_isAlmostWeakStarClosed Q fun U hU ↦ by
      have heq : StrongDual.toWeakDual '' ((Q : Set (StrongDual 𝕜 E)) ∩ StrongDual.polar 𝕜 U) =
          transposeW '' WeakDual.polar 𝕜 (closure (T '' U)) := by
        ext φ; simp only [Q, LinearMap.mem_range, mem_image, mem_inter_iff, SetLike.mem_coe]
        refine ⟨?_, fun ⟨ψ, hψW, h⟩ ↦ h ▸ ⟨transpose ψ.toStrongDual,
          ⟨⟨ψ.toStrongDual, rfl⟩, fun x hx ↦ hψW (T x) (subset_closure (mem_image_of_mem T hx))⟩,
          rfl⟩⟩
        rintro ⟨_, ⟨⟨ψ, rfl⟩, hφU⟩, rfl⟩
        exact ⟨StrongDual.toWeakDual ψ, closure_minimal (s := T '' U) (t := {y : F | ‖ψ y‖ ≤ 1})
          (fun _ ⟨x, hx, hx'⟩ ↦ hx' ▸ hφU x hx)
          (isClosed_le ψ.continuous.norm continuous_const), rfl⟩
      exact heq ▸ ((WeakDual.isCompact_polar_of_mem_nhds (hnear' U hU)).image
        htransposeW_cont).isClosed
  have hQ_ortho : Q.orthogonalBilin (topDualPairing 𝕜 E) = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    rw [Submodule.mem_bot]; by_contra hx_ne
    have hTx_not : T x ∉ closure ({0} : Set F) := by
      rw [isClosed_singleton.closure_eq, mem_singleton_iff]
      exact fun h0 ↦ hx_ne (hT_bij.1 (h0.trans T.map_zero.symm))
    obtain ⟨ψ, -, hψ⟩ := AbsConvex.exists_mem_polar_norm_apply_gt_one
      (𝕜 := 𝕜) (s := ({0} : Set F)) ⟨balanced_zero, convex_singleton 0⟩
      (singleton_nonempty 0) hTx_not
    have hzero : (transpose ψ) x = 0 := Submodule.mem_orthogonalBilin.mp hx (transpose ψ) ⟨ψ, rfl⟩
    change 1 < ‖(transpose ψ) x‖ at hψ; simp [hzero] at hψ; linarith
  have hQ_top : Q = ⊤ := eq_top_iff.mpr fun φ _ ↦ by
    let Qmap := Q.map StrongDual.toWeakDual.toLinearMap
    have hcl_eq : Qmap.topologicalClosure = Qmap := SetLike.coe_injective hQ_closed.closure_eq
    have hdouble := Q.map_orthogonalBilin_flip_orthogonalBilin_eq_topologicalClosure
    rw [hQ_ortho, hcl_eq] at hdouble
    have hbot : φ ∈ (⊥ : Submodule 𝕜 E).orthogonalBilin (topDualPairing 𝕜 E).flip := by
      rw [Submodule.mem_orthogonalBilin]; rintro _ rfl; simp
    rcases hdouble ▸ Submodule.mem_map_of_mem hbot with ⟨φ', hφ', h_eq⟩
    exact StrongDual.toWeakDual.injective h_eq ▸ hφ'
  refine IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr fun V hV ↦ ?_
  obtain ⟨U, ⟨hU_nhds, hU_closed, hU_abs⟩, hUV⟩ :=
    (nhds_hasBasis_absConvex_closed 𝕜 E).mem_iff.mp hV
  refine mem_of_superset (hnear' U hU_nhds) fun y hy ↦ ?_
  obtain ⟨z, rfl⟩ := hT_bij.2 y
  refine hUV ?_
  by_contra hz_not
  have hz_cl : z ∉ closure U := by rwa [hU_closed.closure_eq]
  obtain ⟨φ, hφ_pol, hφz⟩ := hU_abs.exists_mem_polar_norm_apply_gt_one
    ⟨0, mem_of_mem_nhds hU_nhds⟩ hz_cl
  obtain ⟨ψ, rfl⟩ : φ ∈ Q := hQ_top.symm ▸ Submodule.mem_top
  have hTU_sub : T '' U ⊆ {w : F | ‖ψ w‖ ≤ 1} := fun _ ⟨u, hu, h⟩ ↦ h ▸ hφ_pol u hu
  exact hφz.not_ge (closure_minimal hTU_sub (isClosed_le ψ.continuous.norm continuous_const) hy)

/-- **Pták's Open Mapping Theorem** (nearly open linear map form): a continuous, nearly open,
surjective $\mathbb{K}$-linear map from a locally convex Pták space $E$ onto a Hausdorff locally
convex space $F$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is an open mapping. -/
theorem LinearMap.isOpenMap_of_isNearlyOpen
    {T : E →ₗ[𝕜] F} (hT_cont : Continuous T) (hT_surj : Surjective T) (hT_near : T.IsNearlyOpen) :
    IsOpenMap T := by
  let N : Submodule 𝕜 E := LinearMap.ker T
  have : PtakSpace 𝕜 (E ⧸ N) := PtakSpace.quotient N
  have : LocallyConvexSpace ℝ (E ⧸ N) := locallyConvexSpace_quotient N
  let Ttilde : (E ⧸ N) →ₗ[𝕜] F := N.liftQ T le_rfl
  have hTtilde_cont : Continuous Ttilde := N.isQuotientMap_mkQ.continuous_iff.mpr hT_cont
  have hTtilde_bij : Bijective Ttilde :=
    ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot N T le_rfl le_rfl),
     fun y ↦ let ⟨x, hx⟩ := hT_surj y; ⟨N.mkQ x, hx⟩⟩
  have hTtilde_near : Ttilde.IsNearlyOpen := by
    rw [LinearMap.isNearlyOpen_iff_of_surjective hTtilde_bij.2]
    have hnearE := (LinearMap.isNearlyOpen_iff_of_surjective hT_surj).mp hT_near
    intro V hV
    have hpre : N.mkQ ⁻¹' V ∈ 𝓝 (0 : E) :=
      N.continuous_mkQ.continuousAt.preimage_mem_nhds (by simpa using hV)
    have himg : Ttilde '' V = T '' (N.mkQ ⁻¹' V) := by
      ext y; refine ⟨?_, fun ⟨x, hx, h⟩ ↦ ⟨N.mkQ x, hx, h⟩⟩
      rintro ⟨q, hqV, rfl⟩; obtain ⟨x, rfl⟩ := N.mkQ_surjective q; exact ⟨x, hqV, rfl⟩
    exact himg ▸ hnearE _ hpre
  exact (isOpenMap_of_bijective_isNearlyOpen hTtilde_cont hTtilde_bij hTtilde_near).comp
    N.isOpenMap_mkQ

/-- Bundled `ContinuousLinearMap` form of `LinearMap.isOpenMap_of_isNearlyOpen`. -/
theorem ContinuousLinearMap.isOpenMap_of_isNearlyOpen
    (T : E →L[𝕜] F) (hT_surj : Surjective T) (hT_near : T.toLinearMap.IsNearlyOpen) :
    IsOpenMap T :=
  LinearMap.isOpenMap_of_isNearlyOpen T.continuous hT_surj hT_near

/-- **Pták's Open Mapping Theorem** (barrelled target form): every continuous $\mathbb{K}$-linear
surjection from a locally convex Pták space $E$ onto a Hausdorff barrelled locally convex space $F$
over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is an open mapping. -/
theorem LinearMap.isOpenMap_of_barrelledSpace [BarrelledSpace 𝕜 F]
    {T : E →ₗ[𝕜] F} (hT_cont : Continuous T) (hT_surj : Surjective T) :
    IsOpenMap T :=
  T.isOpenMap_of_isNearlyOpen hT_cont hT_surj (T.isNearlyOpen_of_barrelledSpace hT_surj)

/-- Bundled `ContinuousLinearMap` form of Pták's open mapping theorem onto a Hausdorff barrelled
locally convex space. -/
theorem ContinuousLinearMap.isOpenMap_ptak [BarrelledSpace 𝕜 F]
    (T : E →L[𝕜] F) (hT_surj : Surjective T) :
    IsOpenMap T :=
  T.toLinearMap.isOpenMap_of_barrelledSpace T.continuous hT_surj

end PtakOpenMapTheorems

end PtakOpenMapping
