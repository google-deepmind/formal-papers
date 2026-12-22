module

public import PaperLib.Topology.Cardinal.Tightness
public import PaperLib.Topology.Compactification.StoneCechChar
public import PaperLib.Topology.Homeomorph.Support
public import Mathlib.Topology.Sets.Compacts

/-!
# Topologies on Compactly Supported Homeomorphism Groups and CSHP

This module develops the canonical topologies and directed colimit theory for the group
`Homeomorph.compactSupportSubgroup X` of compactly supported self-homeomorphisms of a topological
space `X`:

1. **Sigma-domain exponential law**: the natural compact-open homeomorphism
   `Homeomorph.continuousMapSigma : C(Σ i, X i, Y) ≃ₜ (∀ i, C(X i, Y))` for arbitrary
   topological disjoint unions.
2. **Stone--Čech action and induced topology**: the action homomorphism
   `Homeomorph.stoneCechCongrHom : (X ≃ₜ X) →* (StoneCech X ≃ₜ StoneCech X)`, its restriction
   `Homeomorph.stoneCechCompactSupportHom :`
   `compactSupportSubgroup X →* (StoneCech X ≃ₜ StoneCech X)`
   (both injective when `X` is Tychonoff), the induced Stone--Čech topology
   `Homeomorph.compactSupportStoneCechTopology`, and the bundled topological group
   `Homeomorph.WithCompactSupportStoneCech`.
3. **Support rigidity and rigid-stabilizer embeddings**: exterior Stone--Čech rigidity
   `Homeomorph.stoneCechCongr_eq_self_of_mem_rigidStabilizer`, coincidence of the forward and
   bilateral compact-open subspace topologies on `Homeomorph.rigidStabilizer K` for compact `K` in
   a Hausdorff space (`Homeomorph.forwardCompactOpen_eq_bilateralCompactOpen_on_rigidStabilizer`),
   and the topological embedding
   `Homeomorph.isEmbedding_rigidStabilizer_to_compactSupportStoneCech` into
   `Homeomorph.WithCompactSupportStoneCech X` when `X` is Tychonoff.
4. **Colimit topology and CSHP**: `Homeomorph.compactSupportColimitTopology`, the comparison
   inequality `Homeomorph.compactSupportColimitTopology_le_stoneCech`, the predicate
   `TopologicalSpace.HasCSHP`, topological invariance `Homeomorph.hasCSHP_iff`, and compact
   Hausdorff collapse `CompactSpace.hasCSHP`.
5. **Directed colimit coincidence and concrete witnesses**: the Dahmen--Lukács directed colimit
   coincidence lemma `TopologicalSpace.iSup_coinduced_eq_of_isEmbedding_of_tightness`, the CSHP
   criterion `TopologicalSpace.hasCSHP_of_compacts_long_of_tightness`, positive witnesses on `Bool`
   and `Set.Icc (0 : ℝ) 1`, and sharpness counterexamples on `ℝ` without tightness, embedding,
   longness, or monotonicity.

## Main declarations

* `Homeomorph.continuousMapSigma`, `Homeomorph.continuousMapSigma_apply`,
  `Homeomorph.continuousMapSigma_symm_apply`.
* `Homeomorph.stoneCechCongrHom`, `Homeomorph.stoneCechCongrHom_injective`,
  `Homeomorph.stoneCechCompactSupportHom`, `Homeomorph.stoneCechCompactSupportHom_injective`,
  `Homeomorph.compactSupportStoneCechTopology`, `Homeomorph.WithCompactSupportStoneCech`.
* `Homeomorph.stoneCechCongr_eq_self_of_mem_rigidStabilizer`,
  `Homeomorph.forwardCompactOpen_eq_bilateralCompactOpen_on_rigidStabilizer`,
  `Homeomorph.isEmbedding_rigidStabilizer_to_compactSupportStoneCech`.
* `Homeomorph.compactSupportColimitTopology`,
  `Homeomorph.compactSupportColimitTopology_le_stoneCech`,
  `TopologicalSpace.HasCSHP`, `TopologicalSpace.hasCSHP_def`, `TopologicalSpace.hasCSHP_iff`,
  `Homeomorph.hasCSHP_iff`, `CompactSpace.hasCSHP`.
* `TopologicalSpace.iSup_coinduced_eq_of_isEmbedding_of_tightness`,
  `TopologicalSpace.hasCSHP_of_compacts_long_of_tightness`.
* `TopologicalSpace.hasCSHP_bool`, `TopologicalSpace.hasCSHP_Icc_zero_one`, and sharpness
  counterexamples on `ℝ`.

## References

* Rafael Dahmen, Gábor Lukács, *Long colimits of topological groups IV: Spaces with socks*,
  arXiv:2109.02092 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology TopologicalSpace
open scoped Cardinal

namespace Homeomorph

/-! ### 1. Sigma-domain exponential homeomorphism in the compact-open topology -/

section SigmaExponential

/-- Natural exponential homeomorphism `C(Σ i, X i, Y) ≃ₜ (∀ i, C(X i, Y))` equipping
continuous map spaces with the compact-open topology and `∀ i, C(X i, Y)` with the product
topology. -/
def continuousMapSigma {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y] :
    C(Σ i, X i, Y) ≃ₜ (∀ i, C(X i, Y)) where
  toFun f i := f.comp ⟨Sigma.mk i, continuous_sigmaMk⟩
  invFun g := ⟨fun p ↦ g p.1 p.2, continuous_sigma fun i ↦ (g i).continuous⟩
  left_inv f := by ext ⟨i, x⟩; rfl
  right_inv g := by ext i x; rfl
  continuous_toFun :=
    continuous_pi fun i ↦ ContinuousMap.continuous_precomp ⟨Sigma.mk i, continuous_sigmaMk⟩
  continuous_invFun := by
    rw [ContinuousMap.continuous_compactOpen]
    intro K hK U hU
    obtain ⟨s, t, hs, ht, hst⟩ := hK.sigma_exists_finite_sigma_eq
    have heq : {g : ∀ i, C(X i, Y) |
          MapsTo (fun p : Σ i, X i ↦ g p.1 p.2) K U} =
        ⋂ i ∈ s, (fun g : ∀ j, C(X j, Y) ↦ g i) ⁻¹' {f : C(X i, Y) | MapsTo f (t i) U} := by
      ext g
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage, MapsTo, ← hst, mem_sigma_iff]
      refine ⟨fun h i hi x hx ↦ h (x := ⟨i, x⟩) ⟨hi, hx⟩, ?_⟩
      rintro h ⟨i, x⟩ ⟨hi, hx⟩
      exact h i hi hx
    dsimp only [ContinuousMap.coe_mk]
    rw [heq]
    exact hs.isOpen_biInter fun i _ ↦
      (ContinuousMap.isOpen_setOfPred_mapsTo (ht i) hU).preimage (continuous_apply i)

/-- Pointwise forward evaluation of `Homeomorph.continuousMapSigma`. -/
@[simp, grind =] theorem continuousMapSigma_apply {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y] (f : C(Σ i, X i, Y)) (i : ι) (x : X i) :
    continuousMapSigma f i x = f ⟨i, x⟩ := rfl

/-- Pointwise inverse evaluation of `Homeomorph.continuousMapSigma`. -/
@[simp, grind =] theorem continuousMapSigma_symm_apply {ι : Type*} {X : ι → Type*} {Y : Type*}
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Y] (g : ∀ i, C(X i, Y)) (p : Σ i, X i) :
    continuousMapSigma.symm g p = g p.1 p.2 := rfl

end SigmaExponential

/-! ### 2. Stone--Čech action and induced Stone--Čech topology on compactly supported groups -/

section StoneCechAction

variable {X : Type*} [TopologicalSpace X]

/-- Group homomorphism `(X ≃ₜ X) →* (StoneCech X ≃ₜ StoneCech X)` sending `f` to
`TopologicalSpace.stoneCechCongr f`. -/
noncomputable def stoneCechCongrHom : (X ≃ₜ X) →* (StoneCech X ≃ₜ StoneCech X) where
  toFun := stoneCechCongr
  map_one' := stoneCechCongr_refl
  map_mul' f g := stoneCechCongr_trans g f

/-- Definitional evaluation of `Homeomorph.stoneCechCongrHom`. -/
@[simp, grind =] theorem stoneCechCongrHom_apply (f : X ≃ₜ X) :
    stoneCechCongrHom f = stoneCechCongr f := rfl

/-- Equivariance of `Homeomorph.stoneCechCongrHom` with respect to `stoneCechUnit`. -/
theorem stoneCechCongrHom_stoneCechUnit (f : X ≃ₜ X) (x : X) :
    stoneCechCongrHom f (stoneCechUnit x) = stoneCechUnit (f x) :=
  stoneCechCongr_stoneCechUnit f x

/-- On a Tychonoff space `X`, `Homeomorph.stoneCechCongrHom` is injective. -/
theorem stoneCechCongrHom_injective [T35Space X] :
    Function.Injective (stoneCechCongrHom : (X ≃ₜ X) →* (StoneCech X ≃ₜ StoneCech X)) := by
  intro f₁ f₂ hEq
  ext x
  have hunit : stoneCechUnit (f₁ x) = stoneCechUnit (f₂ x) := by
    rw [← stoneCechCongrHom_stoneCechUnit, ← stoneCechCongrHom_stoneCechUnit, hEq]
  exact isEmbedding_stoneCechUnit.injective hunit

/-- Restriction of `Homeomorph.stoneCechCongrHom` to `Homeomorph.compactSupportSubgroup X`. -/
noncomputable def stoneCechCompactSupportHom :
    compactSupportSubgroup X →* (StoneCech X ≃ₜ StoneCech X) :=
  stoneCechCongrHom.comp (compactSupportSubgroup X).subtype

/-- Definitional unfolding of `Homeomorph.stoneCechCompactSupportHom`. -/
theorem stoneCechCompactSupportHom_def :
    (stoneCechCompactSupportHom : compactSupportSubgroup X →* (StoneCech X ≃ₜ StoneCech X)) =
      stoneCechCongrHom.comp (compactSupportSubgroup X).subtype := rfl

/-- Evaluation of `Homeomorph.stoneCechCompactSupportHom`. -/
@[simp, grind =] theorem stoneCechCompactSupportHom_apply (f : compactSupportSubgroup X) :
    stoneCechCompactSupportHom f = stoneCechCongr f.val := rfl

/-- On a Tychonoff space `X`, `Homeomorph.stoneCechCompactSupportHom` is injective. -/
theorem stoneCechCompactSupportHom_injective [T35Space X] :
    Function.Injective
      (stoneCechCompactSupportHom : compactSupportSubgroup X →* (StoneCech X ≃ₜ StoneCech X)) :=
  stoneCechCongrHom_injective.comp Subtype.coe_injective

variable (X) in
/-- Topology on `Homeomorph.compactSupportSubgroup X` induced from `StoneCech X ≃ₜ StoneCech X`
along `Homeomorph.stoneCechCompactSupportHom`. -/
@[instance_reducible]
noncomputable def compactSupportStoneCechTopology :
    TopologicalSpace (compactSupportSubgroup X) :=
  TopologicalSpace.induced stoneCechCompactSupportHom inferInstance

/-- Definitional unfolding of `Homeomorph.compactSupportStoneCechTopology`. -/
theorem compactSupportStoneCechTopology_def :
    compactSupportStoneCechTopology X =
      TopologicalSpace.induced stoneCechCompactSupportHom inferInstance := rfl

/-- `Homeomorph.stoneCechCompactSupportHom` is topology-inducing for
`Homeomorph.compactSupportStoneCechTopology X`. -/
theorem isInducing_stoneCechCompactSupportHom :
    @IsInducing (compactSupportSubgroup X) (StoneCech X ≃ₜ StoneCech X)
      (compactSupportStoneCechTopology X) _ stoneCechCompactSupportHom := by
  let _ : TopologicalSpace (compactSupportSubgroup X) := compactSupportStoneCechTopology X
  exact ⟨rfl⟩

/-- On a Tychonoff space `X`, `Homeomorph.stoneCechCompactSupportHom` is a topological embedding
with respect to `Homeomorph.compactSupportStoneCechTopology X`. -/
theorem isEmbedding_stoneCechCompactSupportHom [T35Space X] :
    @IsEmbedding (compactSupportSubgroup X) (StoneCech X ≃ₜ StoneCech X)
      (compactSupportStoneCechTopology X) _ stoneCechCompactSupportHom := by
  let _ : TopologicalSpace (compactSupportSubgroup X) := compactSupportStoneCechTopology X
  exact ⟨isInducing_stoneCechCompactSupportHom, stoneCechCompactSupportHom_injective⟩

/-- On a Tychonoff space `X`, `Homeomorph.compactSupportStoneCechTopology X` is Hausdorff. -/
theorem t2Space_compactSupportStoneCechTopology [T35Space X] :
    @T2Space (compactSupportSubgroup X) (compactSupportStoneCechTopology X) := by
  let _ : TopologicalSpace (compactSupportSubgroup X) := compactSupportStoneCechTopology X
  exact isEmbedding_stoneCechCompactSupportHom.t2Space

/-- `Homeomorph.compactSupportStoneCechTopology X` makes `Homeomorph.compactSupportSubgroup X` a
topological group. -/
theorem isTopologicalGroup_compactSupportStoneCechTopology :
    @IsTopologicalGroup (compactSupportSubgroup X) (compactSupportStoneCechTopology X) _ :=
  isTopologicalGroup_induced (stoneCechCompactSupportHom (X := X))

variable (X) in
/-- Type synonym equipping `Homeomorph.compactSupportSubgroup X` with
`Homeomorph.compactSupportStoneCechTopology X` via `WithTopology`. -/
abbrev WithCompactSupportStoneCech :=
  WithTopology (compactSupportSubgroup X) (compactSupportStoneCechTopology X)

/-- Multiplicative group structure on `WithCompactSupportStoneCech X` transported from
`compactSupportSubgroup X`. -/
noncomputable instance instGroupWithCompactSupportStoneCech :
    Group (WithCompactSupportStoneCech X) where
  mul a b := WithTopology.toTopology _ (a.ofTopology * b.ofTopology)
  mul_assoc a b c := WithTopology.ext (mul_assoc a.ofTopology b.ofTopology c.ofTopology)
  one := WithTopology.toTopology _ 1
  one_mul a := WithTopology.ext (one_mul a.ofTopology)
  mul_one a := WithTopology.ext (mul_one a.ofTopology)
  inv a := WithTopology.toTopology _ a.ofTopology⁻¹
  inv_mul_cancel a := WithTopology.ext (inv_mul_cancel a.ofTopology)

@[simp] theorem ofTopology_one_withCompactSupportStoneCech :
    (1 : WithCompactSupportStoneCech X).ofTopology = 1 := rfl

@[simp] theorem ofTopology_mul_withCompactSupportStoneCech
    (a b : WithCompactSupportStoneCech X) :
    (a * b).ofTopology = a.ofTopology * b.ofTopology := rfl

@[simp] theorem ofTopology_inv_withCompactSupportStoneCech
    (a : WithCompactSupportStoneCech X) :
    (a⁻¹).ofTopology = a.ofTopology⁻¹ := rfl

/-- Canonical group isomorphism `WithCompactSupportStoneCech X ≃* compactSupportSubgroup X`. -/
noncomputable def withCompactSupportStoneCechMulEquiv :
    WithCompactSupportStoneCech X ≃* compactSupportSubgroup X where
  toFun := WithTopology.ofTopology
  invFun := WithTopology.toTopology _
  left_inv := WithTopology.toTopology_ofTopology _
  right_inv := WithTopology.ofTopology_toTopology _
  map_mul' _ _ := rfl

@[simp, grind =] theorem withCompactSupportStoneCechMulEquiv_apply
    (a : WithCompactSupportStoneCech X) :
    withCompactSupportStoneCechMulEquiv a = a.ofTopology := rfl

@[simp, grind =] theorem withCompactSupportStoneCechMulEquiv_symm_apply
    (f : compactSupportSubgroup X) :
    (withCompactSupportStoneCechMulEquiv (X := X)).symm f = WithTopology.toTopology _ f := rfl

private theorem isInducing_stoneCechWithCompactSupport :
    IsInducing ((stoneCechCompactSupportHom :
      compactSupportSubgroup X →* (StoneCech X ≃ₜ StoneCech X)).comp
        (withCompactSupportStoneCechMulEquiv (X := X)).toMonoidHom) := by
  let _ : TopologicalSpace (compactSupportSubgroup X) := compactSupportStoneCechTopology X
  have hof : IsInducing (WithTopology.ofTopology :
      WithCompactSupportStoneCech X → compactSupportSubgroup X) :=
    ⟨by
      rw [WithTopology.topology_eq_coinduced]
      exact congrFun (WithTopology.equiv _ _).coinduced_symm _⟩
  exact isInducing_stoneCechCompactSupportHom.comp hof

/-- On a Tychonoff space `X`, `WithCompactSupportStoneCech X` is Hausdorff. -/
instance instT2SpaceWithCompactSupportStoneCech [T35Space X] :
    T2Space (WithCompactSupportStoneCech X) := by
  have hemb : IsEmbedding ((stoneCechCompactSupportHom :
      compactSupportSubgroup X →* (StoneCech X ≃ₜ StoneCech X)).comp
        (withCompactSupportStoneCechMulEquiv (X := X)).toMonoidHom) :=
    ⟨isInducing_stoneCechWithCompactSupport,
      stoneCechCompactSupportHom_injective.comp (WithTopology.ofTopology_injective _)⟩
  exact hemb.t2Space

/-- `WithCompactSupportStoneCech X` is a topological group. -/
instance instIsTopologicalGroupWithCompactSupportStoneCech :
    IsTopologicalGroup (WithCompactSupportStoneCech X) :=
  Topology.IsInducing.isTopologicalGroup _ isInducing_stoneCechWithCompactSupport

end StoneCechAction

/-! ### 3. Exterior Stone--Čech rigidity and rigid-stabilizer embeddings -/

section RigidStabilizerTopology

variable {X : Type*} [TopologicalSpace X]

/-- Any self-homeomorphism `f ∈ rigidStabilizer K` with `K` compact acts as the identity on the
complement of `stoneCechUnit '' K` in `StoneCech X`. -/
theorem stoneCechCongr_eq_self_of_mem_rigidStabilizer {K : Set X} (hK : IsCompact K)
    {f : X ≃ₜ X} (hf : f ∈ rigidStabilizer K) {z : StoneCech X} (hz : z ∉ stoneCechUnit '' K) :
    stoneCechCongr f z = z := by
  have hKimg_closed : IsClosed (stoneCechUnit '' K) :=
    (hK.image continuous_stoneCechUnit).isClosed
  have hU_open : IsOpen (stoneCechUnit '' K)ᶜ := hKimg_closed.isOpen_compl
  have hsub_dense : (stoneCechUnit '' K)ᶜ ⊆
      closure ((stoneCechUnit '' K)ᶜ ∩ range (stoneCechUnit : X → StoneCech X)) :=
    denseRange_stoneCechUnit.open_subset_closure_inter hU_open
  have heq_closed : IsClosed {w : StoneCech X | stoneCechCongr f w = w} :=
    isClosed_eq (stoneCechCongr f).continuous continuous_id
  have hfix : (stoneCechUnit '' K)ᶜ ∩ range (stoneCechUnit : X → StoneCech X) ⊆
      {w : StoneCech X | stoneCechCongr f w = w} := by
    rintro _ ⟨hw, x, rfl⟩
    have hxK : x ∉ K := fun hx ↦ hw ⟨x, hx, rfl⟩
    change stoneCechCongr f (stoneCechUnit x) = stoneCechUnit x
    rw [stoneCechCongr_stoneCechUnit, mem_rigidStabilizer_iff.mp hf x hxK]
  exact closure_minimal hfix heq_closed (hsub_dense hz)

private theorem mapsTo_rigidStabilizer_iff_restrict {K : Set X}
    {C U : Set X} (hCK : C ⊆ K) (h : rigidStabilizer K) :
    MapsTo h.val C U ↔
      MapsTo (rigidStabilizerRestrictMonoidHom K h)
        ((Subtype.val : K → X) ⁻¹' C) ((Subtype.val : K → X) ⁻¹' U) := by
  simp only [MapsTo, mem_preimage, coe_rigidStabilizerRestrictMonoidHom_apply]
  exact ⟨fun hmap x hxC ↦ hmap hxC, fun hmap x hxC ↦ hmap (x := ⟨x, hCK hxC⟩) hxC⟩

private lemma continuous_iff_coinduced_le' {α β : Type*} (t₁ : TopologicalSpace α)
    (t₂ : TopologicalSpace β) (f : α → β) :
    Continuous[t₁, t₂] f ↔ t₁.coinduced f ≤ t₂ := by
  let _ := t₁; let _ := t₂; exact continuous_iff_coinduced_le

private lemma continuous_iff_le_induced' {α β : Type*} (t₁ : TopologicalSpace α)
    (t₂ : TopologicalSpace β) (f : α → β) :
    Continuous[t₁, t₂] f ↔ t₁ ≤ t₂.induced f := by
  let _ := t₁; let _ := t₂; exact continuous_iff_le_induced

private lemma continuous_induced_rng' {α β γ : Type*} (t₁ : TopologicalSpace α)
    (t₃ : TopologicalSpace γ) (g : β → γ) (f : α → β) :
    Continuous[t₁, t₃.induced g] f ↔ Continuous[t₁, t₃] (g ∘ f) := by
  let _ := t₁; let _ := t₃; exact continuous_induced_rng

private lemma isOpen_induced' {α β : Type*} (t₂ : TopologicalSpace β) (f : α → β)
    {u : Set β} (hu : IsOpen[t₂] u) : IsOpen[t₂.induced f] (f ⁻¹' u) := by
  let _ := t₂; exact isOpen_induced hu

private lemma induced_compose' {α β γ : Type*} (t : TopologicalSpace γ) (f : α → β) (g : β → γ) :
    (t.induced g).induced f = t.induced (g ∘ f) := by
  let _ := t; exact induced_compose

private lemma induced_id' {α : Type*} (t : TopologicalSpace α) :
    t.induced id = t := by
  let _ := t; exact induced_id

private lemma coinduced_compose' {α β γ : Type*} (t : TopologicalSpace α) (f : α → β)
    (g : β → γ) : (t.coinduced f).coinduced g = t.coinduced (g ∘ f) := by
  let _ := t; exact coinduced_compose

private lemma coinduced_id' {α : Type*} (t : TopologicalSpace α) :
    t.coinduced id = t := by
  let _ := t; exact coinduced_id

private lemma isInducing_comp' {α β γ : Type*} {t₁ : TopologicalSpace α}
    {t₂ : TopologicalSpace β} {t₃ : TopologicalSpace γ} {f : α → β} {g : β → γ}
    (hg : @IsInducing β γ t₂ t₃ g) (hf : @IsInducing α β t₁ t₂ f) :
    @IsInducing α γ t₁ t₃ (g ∘ f) := by
  let _ := t₁; let _ := t₂; let _ := t₃; exact hg.comp hf

private lemma isEmbedding_comp' {α β γ : Type*} {t₁ : TopologicalSpace α}
    {t₂ : TopologicalSpace β} {t₃ : TopologicalSpace γ} {f : α → β} {g : β → γ}
    (hg : @IsEmbedding β γ t₂ t₃ g) (hf : @IsEmbedding α β t₁ t₂ f) :
    @IsEmbedding α γ t₁ t₃ (g ∘ f) := by
  let _ := t₁; let _ := t₂; let _ := t₃; exact hg.comp hf

private lemma isInducing_continuous_iff' {α β γ : Type*} {t₁ : TopologicalSpace α}
    {t₂ : TopologicalSpace β} {t₃ : TopologicalSpace γ} {f : β → γ}
    (hf : @IsInducing β γ t₂ t₃ f) (g : α → β) :
    Continuous[t₁, t₂] g ↔ Continuous[t₁, t₃] (f ∘ g) := by
  let _ := t₁; let _ := t₂; let _ := t₃; exact hf.continuous_iff

private lemma isInducing_continuous' {α β : Type*} {t₁ : TopologicalSpace α}
    {t₂ : TopologicalSpace β} {f : α → β} (hf : @IsInducing α β t₁ t₂ f) :
    Continuous[t₁, t₂] f := by
  let _ := t₁; let _ := t₂; exact hf.continuous

private lemma isInducing_closure_preimage' {α β : Type*} {t₁ : TopologicalSpace α}
    {t₂ : TopologicalSpace β} {f : α → β} (hf : @IsInducing α β t₁ t₂ f) (s : Set α) :
    @closure α t₁ s = f ⁻¹' @closure β t₂ (f '' s) := by
  let _ := t₁; let _ := t₂; exact hf.closure_eq_preimage_closure_image s

private lemma isInducing_isOpen_iff' {α β : Type*} {t₁ : TopologicalSpace α}
    {t₂ : TopologicalSpace β} {f : α → β} (hf : @IsInducing α β t₁ t₂ f) {s : Set α} :
    IsOpen[t₁] s ↔ ∃ u, IsOpen[t₂] u ∧ f ⁻¹' u = s := by
  let _ := t₁; let _ := t₂; exact hf.isOpen_iff

private lemma isEmbedding_toIsInducing' {α β : Type*} {t₁ : TopologicalSpace α}
    {t₂ : TopologicalSpace β} {f : α → β} (hf : @IsEmbedding α β t₁ t₂ f) :
    @IsInducing α β t₁ t₂ f :=
  hf.toIsInducing

private lemma isInducing_eq_induced' {α β : Type*} {t₁ : TopologicalSpace α}
    {t₂ : TopologicalSpace β} {f : α → β} (hf : @IsInducing α β t₁ t₂ f) :
    t₁ = t₂.induced f :=
  hf.eq_induced

private lemma t2Space_of_injective_continuous' {α β : Type*} (t₁ : TopologicalSpace α)
    (t₂ : TopologicalSpace β) (h₂ : @T2Space β t₂) (f : α → β) (hinj : Injective f)
    (hc : Continuous[t₁, t₂] f) : @T2Space α t₁ := by
  let _ := t₁; let _ := t₂; exact T2Space.of_injective_continuous hinj hc

private lemma isTopologicalGroup_induced' {α β : Type*} [Group α] [Group β]
    (t₂ : TopologicalSpace β) (h₂ : @IsTopologicalGroup β t₂ _)
    {F : Type*} [FunLike F α β] [MonoidHomClass F α β] (f : F) :
    @IsTopologicalGroup α (t₂.induced f) _ := by
  let _ := t₂; exact isTopologicalGroup_induced f

/-- On a Hausdorff space `X`, for every compact subset `K : Set X`, the restriction homomorphism
`rigidStabilizerRestrictMonoidHom K : rigidStabilizer K →* (K ≃ₜ K)` is a topological embedding
from `(rigidStabilizer K, induced Subtype.val forwardCompactOpen)` into
`(K ≃ₜ K, forwardCompactOpen)`. -/
theorem isEmbedding_rigidStabilizerRestrictMonoidHom_forwardCompactOpen [T2Space X]
    {K : Set X} (hK : IsCompact K) :
    @IsEmbedding (rigidStabilizer K) (K ≃ₜ K)
      (TopologicalSpace.induced Subtype.val forwardCompactOpen) forwardCompactOpen
      (rigidStabilizerRestrictMonoidHom K) := by
  let τR : TopologicalSpace (rigidStabilizer K) :=
    TopologicalSpace.induced Subtype.val forwardCompactOpen
  have hind : @IsInducing (rigidStabilizer K) (K ≃ₜ K) τR forwardCompactOpen
      (rigidStabilizerRestrictMonoidHom K) := by
    refine @IsInducing.mk (rigidStabilizer K) (K ≃ₜ K) τR forwardCompactOpen
      (rigidStabilizerRestrictMonoidHom K) (le_antisymm ?_ ?_)
    · rw [← continuous_iff_le_induced' τR forwardCompactOpen, forwardCompactOpen_def (X := K),
        continuous_induced_rng' τR ContinuousMap.compactOpen]
      rw [@ContinuousMap.continuous_compactOpen (rigidStabilizer K) K K τR _ _]
      intro C hC U hU
      obtain ⟨U', hU'open, hU'eq⟩ := isOpen_induced_iff.mp hU
      have heq : {h : rigidStabilizer K |
            MapsTo (toContinuousMap (rigidStabilizerRestrictMonoidHom K h)) C U} =
          Subtype.val ⁻¹' {f : X ≃ₜ X | MapsTo f (Subtype.val '' C) U'} := by
        ext h
        simp only [mem_ofPred_eq, mem_preimage, MapsTo, mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, toContinuousMap_apply, ← hU'eq,
          coe_rigidStabilizerRestrictMonoidHom_apply]
      change IsOpen[τR]
        {h : rigidStabilizer K |
          MapsTo (toContinuousMap (rigidStabilizerRestrictMonoidHom K h)) C U}
      rw [heq]
      exact isOpen_induced' forwardCompactOpen Subtype.val
        (isOpen_forwardCompactOpen_setOf_mapsTo (hC.image continuous_subtypeVal) hU'open)
    · dsimp only [τR]
      rw [forwardCompactOpen_eq_generateFrom (X := X) (Y := X), induced_generateFrom_eq]
      refine le_generateFrom ?_
      rintro s ⟨t, ⟨C, hC, U, hU, rfl⟩, rfl⟩
      by_cases hfix : C \ K ⊆ U
      · have hCK_comp : IsCompact (C ∩ K) := hC.inter_right hK.isClosed
        have hCK_sub : IsCompact ((Subtype.val : K → X) ⁻¹' (C ∩ K)) :=
          IsEmbedding.subtypeVal.isCompact_preimage (by simpa using hK.isClosed) hCK_comp
        have hU_sub : IsOpen ((Subtype.val : K → X) ⁻¹' U) := hU.preimage continuous_subtypeVal
        have heq : (Subtype.val : rigidStabilizer K → X ≃ₜ X) ⁻¹'
              {f : X ≃ₜ X | MapsTo f C U} =
            rigidStabilizerRestrictMonoidHom K ⁻¹'
              {g : K ≃ₜ K | MapsTo g ((Subtype.val : K → X) ⁻¹' (C ∩ K))
                ((Subtype.val : K → X) ⁻¹' U)} := by
          ext h
          simp only [mem_preimage, mem_ofPred_eq]
          rw [← mapsTo_rigidStabilizer_iff_restrict inter_subset_right h]
          refine ⟨fun hmap x hx ↦ hmap hx.1, fun hmap x hxC ↦ ?_⟩
          by_cases hxK : x ∈ K
          · exact hmap ⟨hxC, hxK⟩
          · rw [mem_rigidStabilizer_iff.mp h.property x hxK]
            exact hfix ⟨hxC, hxK⟩
        rw [heq]
        exact isOpen_induced' forwardCompactOpen (rigidStabilizerRestrictMonoidHom K)
          (isOpen_forwardCompactOpen_setOf_mapsTo hCK_sub hU_sub)
      · have hempty : (Subtype.val : rigidStabilizer K → X ≃ₜ X) ⁻¹'
            {f : X ≃ₜ X | MapsTo f C U} = ∅ := by
          ext h
          simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro hmap
          apply hfix
          intro x ⟨hxC, hxK⟩
          simpa [mem_rigidStabilizer_iff.mp h.property x hxK] using hmap hxC
        rw [hempty]
        exact @isOpen_empty _ (TopologicalSpace.induced (rigidStabilizerRestrictMonoidHom K)
          forwardCompactOpen)
  exact @IsEmbedding.mk _ _ τR forwardCompactOpen _ hind
    (rigidStabilizerRestrictMonoidHom_injective K)

/-- On a Hausdorff space `X`, for every compact subset `K : Set X`, the subspace topologies on
`Homeomorph.rigidStabilizer K` induced from `forwardCompactOpen` and `bilateralCompactOpen`
coincide. -/
theorem forwardCompactOpen_eq_bilateralCompactOpen_on_rigidStabilizer [T2Space X]
    {K : Set X} (hK : IsCompact K) :
    TopologicalSpace.induced (Subtype.val : rigidStabilizer K → X ≃ₜ X) forwardCompactOpen =
      TopologicalSpace.induced (Subtype.val : rigidStabilizer K → X ≃ₜ X) bilateralCompactOpen := by
  refine le_antisymm ?_ (induced_mono bilateralCompactOpen_le_forwardCompactOpen)
  have hemb := isEmbedding_rigidStabilizerRestrictMonoidHom_forwardCompactOpen hK
  let τR : TopologicalSpace (rigidStabilizer K) :=
    TopologicalSpace.induced Subtype.val forwardCompactOpen
  have hind := isEmbedding_toIsInducing' hemb
  have hsymm_cont : Continuous[τR, τR] (Inv.inv : rigidStabilizer K → rigidStabilizer K) := by
    rw [isInducing_continuous_iff' hind]
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hcomp : Function.comp (rigidStabilizerRestrictMonoidHom K) (Inv.inv :
          rigidStabilizer K → rigidStabilizer K) =
        Homeomorph.symm ∘ (rigidStabilizerRestrictMonoidHom K) := by
      ext h x
      simp only [Function.comp_apply, coe_rigidStabilizerRestrictMonoidHom_apply,
        coe_rigidStabilizerRestrictMonoidHom_symm_apply, Subgroup.coe_inv]
      rfl
    rw [hcomp]
    exact @Continuous.comp _ _ _ τR forwardCompactOpen forwardCompactOpen _ _
      continuous_symm_forwardCompactOpen_of_compact_t2 (isInducing_continuous' hind)
  have hbi : TopologicalSpace.induced (Subtype.val : rigidStabilizer K → X ≃ₜ X)
      bilateralCompactOpen =
      τR ⊓ TopologicalSpace.induced Inv.inv τR := by
    rw [bilateralCompactOpen_eq_inf, induced_inf, induced_compose, induced_compose]
    rfl
  rw [hbi]
  exact le_inf le_rfl hsymm_cont.le_induced

/-- For a compact subset `K` of a Hausdorff space `X`, `Homeomorph.rigidStabilizer K` with the
forward compact-open subspace topology is Hausdorff. -/
theorem t2Space_rigidStabilizer_forwardCompactOpen [T2Space X] {K : Set X} (hK : IsCompact K) :
    @T2Space (rigidStabilizer K) (TopologicalSpace.induced Subtype.val forwardCompactOpen) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hemb := isEmbedding_rigidStabilizerRestrictMonoidHom_forwardCompactOpen hK
  have hcont := isInducing_continuous' (isEmbedding_toIsInducing' hemb)
  exact t2Space_of_injective_continuous'
    (TopologicalSpace.induced Subtype.val forwardCompactOpen) forwardCompactOpen
    t2Space_forwardCompactOpen (rigidStabilizerRestrictMonoidHom K)
    (rigidStabilizerRestrictMonoidHom_injective K) hcont

/-- For a compact subset `K` of a Hausdorff space `X`, `Homeomorph.rigidStabilizer K` with the
forward compact-open subspace topology is a topological group. -/
theorem isTopologicalGroup_rigidStabilizer_forwardCompactOpen [T2Space X]
    {K : Set X} (hK : IsCompact K) :
    @IsTopologicalGroup (rigidStabilizer K)
      (TopologicalSpace.induced Subtype.val forwardCompactOpen) _ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hemb := isEmbedding_rigidStabilizerRestrictMonoidHom_forwardCompactOpen hK
  rw [isInducing_eq_induced' (isEmbedding_toIsInducing' hemb)]
  exact isTopologicalGroup_induced' forwardCompactOpen
    (@isTopologicalGroup_forwardCompactOpen_of_compact_t2 K _ _ _)
    (rigidStabilizerRestrictMonoidHom K)

/-- In a Hausdorff space `X`, the rigid stabilizer of every compact subset `K : Set X` is contained
in `Homeomorph.compactSupportSubgroup X`. -/
theorem rigidStabilizer_le_compactSupportSubgroup [T2Space X] {K : Set X} (hK : IsCompact K) :
    rigidStabilizer K ≤ compactSupportSubgroup X := fun _ hh ↦
  mem_compactSupportSubgroup_iff_exists_isCompact_mem_rigidStabilizer.mpr ⟨K, hK, hh⟩

/-- Subgroup inclusion `rigidStabilizer K →* compactSupportSubgroup X` for a compact subset `K` of
a Hausdorff space `X`. -/
def rigidStabilizerInclusion [T2Space X] {K : Set X} (hK : IsCompact K) :
    rigidStabilizer K →* compactSupportSubgroup X :=
  Subgroup.inclusion (rigidStabilizer_le_compactSupportSubgroup hK)

/-- Evaluation of `Homeomorph.rigidStabilizerInclusion`. -/
@[simp, grind =] theorem coe_rigidStabilizerInclusion_apply [T2Space X] {K : Set X}
    (hK : IsCompact K) (h : rigidStabilizer K) :
    (rigidStabilizerInclusion hK h : X ≃ₜ X) = h.val := rfl

/-- `Homeomorph.rigidStabilizerInclusion` is injective. -/
theorem rigidStabilizerInclusion_injective [T2Space X] {K : Set X} (hK : IsCompact K) :
    Function.Injective (rigidStabilizerInclusion hK) :=
  Subgroup.inclusion_injective (rigidStabilizer_le_compactSupportSubgroup hK)

/-- Bundled inclusion `rigidStabilizer K →* WithCompactSupportStoneCech X` for a compact subset `K`
of a Hausdorff space `X`. -/
noncomputable def rigidStabilizerToWithCompactSupportStoneCech [T2Space X]
    {K : Set X} (hK : IsCompact K) :
    rigidStabilizer K →* WithCompactSupportStoneCech X :=
  withCompactSupportStoneCechMulEquiv.symm.toMonoidHom.comp (rigidStabilizerInclusion hK)

/-- Evaluation of `Homeomorph.rigidStabilizerToWithCompactSupportStoneCech`. -/
@[simp, grind =] theorem ofTopology_rigidStabilizerToWithCompactSupportStoneCech [T2Space X]
    {K : Set X} (hK : IsCompact K) (h : rigidStabilizer K) :
    (rigidStabilizerToWithCompactSupportStoneCech hK h).ofTopology =
      rigidStabilizerInclusion hK h := rfl

private theorem isInducing_stoneCechCongr_rigidStabilizer [T35Space X]
    {K : Set X} (hK : IsCompact K) :
    @IsInducing (rigidStabilizer K) C(StoneCech X, StoneCech X)
      (TopologicalSpace.induced Subtype.val forwardCompactOpen) _
      (fun h ↦ (stoneCechCongr h.val).toContinuousMap) := by
  let τR : TopologicalSpace (rigidStabilizer K) :=
    TopologicalSpace.induced Subtype.val forwardCompactOpen
  refine @IsInducing.mk (rigidStabilizer K) C(StoneCech X, StoneCech X) τR _
    (fun h ↦ (stoneCechCongr h.val).toContinuousMap) (le_antisymm ?_ ?_)
  · rw [← continuous_iff_le_induced' τR ContinuousMap.compactOpen]
    rw [@ContinuousMap.continuous_compactOpen (rigidStabilizer K) (StoneCech X) (StoneCech X)
      τR _ _]
    intro L hL W hW
    rw [@isOpen_iff_forall_mem_open (rigidStabilizer K) τR]
    intro h₀ hh₀
    have hL_inter : IsCompact (L ∩ stoneCechUnit '' K) :=
      hL.inter_right (hK.image continuous_stoneCechUnit).isClosed
    have himg_eq : stoneCechUnit '' (K ∩ stoneCechUnit ⁻¹' L) = L ∩ stoneCechUnit '' K := by
      ext z
      simp only [mem_image, mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨x, ⟨hxK, hxL⟩, hxz⟩ ↦ ⟨hxz ▸ hxL, x, hxK, hxz⟩,
        fun ⟨hzL, x, hxK, hxz⟩ ↦ ⟨x, ⟨hxK, hxz.symm ▸ hzL⟩, hxz⟩⟩
    have hC_comp : IsCompact (K ∩ stoneCechUnit ⁻¹' L) := by
      rw [isEmbedding_stoneCechUnit.isInducing.isCompact_iff, himg_eq]
      exact hL_inter
    let S : Set (rigidStabilizer K) :=
      Subtype.val ⁻¹' {f : X ≃ₜ X | MapsTo f (K ∩ stoneCechUnit ⁻¹' L) (stoneCechUnit ⁻¹' W)}
    refine ⟨S, fun h hh z hzL ↦ ?_,
      isOpen_induced' forwardCompactOpen Subtype.val
        (isOpen_forwardCompactOpen_setOf_mapsTo hC_comp (hW.preimage continuous_stoneCechUnit)),
      fun x hx ↦ ?_⟩
    · simp only [toContinuousMap_apply]
      by_cases hzK : z ∈ stoneCechUnit '' K
      · obtain ⟨x, hxK, rfl⟩ := hzK
        rw [stoneCechCongr_stoneCechUnit]
        exact hh ⟨hxK, hzL⟩
      · rw [stoneCechCongr_eq_self_of_mem_rigidStabilizer hK h.property hzK]
        rw [← stoneCechCongr_eq_self_of_mem_rigidStabilizer hK h₀.property hzK]
        rw [← toContinuousMap_apply (stoneCechCongr h₀.val) z]
        exact hh₀ hzL
    · have hxW := hh₀ hx.2
      simp only [toContinuousMap_apply, stoneCechCongr_stoneCechUnit] at hxW
      exact hxW
  · dsimp only [τR]
    rw [forwardCompactOpen_eq_generateFrom (X := X) (Y := X), induced_generateFrom_eq]
    refine le_generateFrom ?_
    rintro s ⟨t, ⟨C, hC, U, hU, rfl⟩, rfl⟩
    by_cases hfix : C \ K ⊆ U
    · have hCK_comp : IsCompact (C ∩ K) := hC.inter_right hK.isClosed
      obtain ⟨W, hW_open, hW_pre⟩ := isEmbedding_stoneCechUnit.isInducing.isOpen_iff.mp hU
      have heq : (Subtype.val : rigidStabilizer K → X ≃ₜ X) ⁻¹'
            {f : X ≃ₜ X | MapsTo f C U} =
          (fun h : rigidStabilizer K ↦ (stoneCechCongr h.val).toContinuousMap) ⁻¹'
            {g : C(StoneCech X, StoneCech X) | MapsTo g (stoneCechUnit '' (C ∩ K)) W} := by
        ext h
        simp only [mem_preimage, mem_ofPred_eq, MapsTo, mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, toContinuousMap_apply, stoneCechCongr_stoneCechUnit]
        refine ⟨fun hmap x hxCK ↦ ?_, fun hmap x hxC ↦ ?_⟩
        · rw [← hW_pre] at hmap
          exact hmap hxCK.1
        · by_cases hxK : x ∈ K
          · exact hW_pre ▸ hmap x ⟨hxC, hxK⟩
          · rw [mem_rigidStabilizer_iff.mp h.property x hxK]
            exact hfix ⟨hxC, hxK⟩
      rw [heq]
      exact isOpen_induced' ContinuousMap.compactOpen
        (fun h : rigidStabilizer K ↦ (stoneCechCongr h.val).toContinuousMap)
        (ContinuousMap.isOpen_setOfPred_mapsTo (hCK_comp.image continuous_stoneCechUnit) hW_open)
    · have hempty : (Subtype.val : rigidStabilizer K → X ≃ₜ X) ⁻¹'
          {f : X ≃ₜ X | MapsTo f C U} = ∅ := by
        ext h
        simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hmap
        apply hfix
        intro x ⟨hxC, hxK⟩
        simpa [mem_rigidStabilizer_iff.mp h.property x hxK] using hmap hxC
      rw [hempty]
      exact @isOpen_empty _ (TopologicalSpace.induced
        (fun h : rigidStabilizer K ↦ (stoneCechCongr h.val).toContinuousMap)
        ContinuousMap.compactOpen)

/-- On a Tychonoff space `X`, the inclusion
`Homeomorph.rigidStabilizerInclusion hK : rigidStabilizer K → compactSupportSubgroup X` is a
topological embedding from `(rigidStabilizer K, induced Subtype.val forwardCompactOpen)` into
`(compactSupportSubgroup X, compactSupportStoneCechTopology X)`. -/
theorem isEmbedding_rigidStabilizerInclusion_compactSupportStoneCech [T35Space X]
    {K : Set X} (hK : IsCompact K) :
    @IsEmbedding (rigidStabilizer K) (compactSupportSubgroup X)
      (TopologicalSpace.induced Subtype.val forwardCompactOpen)
      (compactSupportStoneCechTopology X)
      (rigidStabilizerInclusion hK) := by
  have hind_cm : IsInducing (toContinuousMap : (StoneCech X ≃ₜ StoneCech X) →
      C(StoneCech X, StoneCech X)) := by
    rw [show (instTopologicalSpace : TopologicalSpace (StoneCech X ≃ₜ StoneCech X)) =
      forwardCompactOpen from bilateralCompactOpen_eq_forwardCompactOpen_of_compact_t2]
    exact isInducing_toContinuousMap_forwardCompactOpen
  have hind_comp : @IsInducing (compactSupportSubgroup X) C(StoneCech X, StoneCech X)
      (compactSupportStoneCechTopology X) ContinuousMap.compactOpen
      ((toContinuousMap : (StoneCech X ≃ₜ StoneCech X) →
        C(StoneCech X, StoneCech X)) ∘ stoneCechCompactSupportHom) :=
    isInducing_comp' hind_cm isInducing_stoneCechCompactSupportHom
  have hcomp_ind := isInducing_stoneCechCongr_rigidStabilizer hK
  refine @IsEmbedding.mk (rigidStabilizer K) (compactSupportSubgroup X)
    (TopologicalSpace.induced Subtype.val forwardCompactOpen) (compactSupportStoneCechTopology X)
    (rigidStabilizerInclusion hK)
    (@IsInducing.mk (rigidStabilizer K) (compactSupportSubgroup X)
      (TopologicalSpace.induced Subtype.val forwardCompactOpen) (compactSupportStoneCechTopology X)
      (rigidStabilizerInclusion hK) ?_)
    (rigidStabilizerInclusion_injective hK)
  rw [isInducing_eq_induced' hcomp_ind, isInducing_eq_induced' hind_comp,
    induced_compose' ContinuousMap.compactOpen (rigidStabilizerInclusion hK)]
  rfl

/-- On a Tychonoff space `X`, the inclusion
`Homeomorph.rigidStabilizerToWithCompactSupportStoneCech hK` from
`rigidStabilizer K` (equipped with the `forwardCompactOpen` subspace topology) into
`WithCompactSupportStoneCech X` is a topological embedding. -/
theorem isEmbedding_rigidStabilizer_to_compactSupportStoneCech [T35Space X]
    {K : Set X} (hK : IsCompact K) :
    @IsEmbedding (rigidStabilizer K) (WithCompactSupportStoneCech X)
      (TopologicalSpace.induced Subtype.val forwardCompactOpen) _
      (rigidStabilizerToWithCompactSupportStoneCech hK) := by
  have hcoind_eq :
      (compactSupportStoneCechTopology X).coinduced
        (WithTopology.toTopology (compactSupportStoneCechTopology X)) =
        TopologicalSpace.induced WithTopology.ofTopology (compactSupportStoneCechTopology X) :=
    congrFun (WithTopology.equiv _ _).coinduced_symm _
  have hemb_to : @IsEmbedding (compactSupportSubgroup X) (WithCompactSupportStoneCech X)
      (compactSupportStoneCechTopology X) _
      (WithTopology.toTopology (compactSupportStoneCechTopology X)) :=
    @IsEmbedding.mk (compactSupportSubgroup X) (WithCompactSupportStoneCech X)
      (compactSupportStoneCechTopology X) _
      (WithTopology.toTopology (compactSupportStoneCechTopology X))
      (@IsInducing.mk (compactSupportSubgroup X) (WithCompactSupportStoneCech X)
        (compactSupportStoneCechTopology X) _
        (WithTopology.toTopology (compactSupportStoneCechTopology X))
        (by
          change compactSupportStoneCechTopology X =
            TopologicalSpace.induced (WithTopology.toTopology (compactSupportStoneCechTopology X))
              (WithTopology.instTopologicalSpace _ _)
          rw [WithTopology.topology_eq_coinduced, hcoind_eq,
            induced_compose' (compactSupportStoneCechTopology X),
            show WithTopology.ofTopology ∘
              WithTopology.toTopology (compactSupportStoneCechTopology X) = id from rfl,
            induced_id']))
      (WithTopology.toTopology_injective _)
  have hfun : ⇑(rigidStabilizerToWithCompactSupportStoneCech hK) =
      WithTopology.toTopology (compactSupportStoneCechTopology X) ∘
        ⇑(rigidStabilizerInclusion hK) := rfl
  rw [hfun]
  exact isEmbedding_comp' hemb_to (isEmbedding_rigidStabilizerInclusion_compactSupportStoneCech hK)

end RigidStabilizerTopology

/-! ### 4. Colimit topology and the Compactly Supported Homeomorphism Property (CSHP) -/

section ColimitTopology

variable (X : Type*) [TopologicalSpace X] [T2Space X]

/-- The colimit topology on `Homeomorph.compactSupportSubgroup X`, defined as the finest topology
making every inclusion `rigidStabilizer K → compactSupportSubgroup X` (`K : Compacts X`)
continuous with respect to the `forwardCompactOpen` subspace topology on `rigidStabilizer K`. -/
@[instance_reducible]
def compactSupportColimitTopology : TopologicalSpace (compactSupportSubgroup X) :=
  ⨆ K : TopologicalSpace.Compacts X,
    TopologicalSpace.coinduced (rigidStabilizerInclusion K.isCompact)
      (TopologicalSpace.induced Subtype.val forwardCompactOpen)

/-- Definitional unfolding of `Homeomorph.compactSupportColimitTopology`. -/
theorem compactSupportColimitTopology_def :
    compactSupportColimitTopology X =
      ⨆ K : TopologicalSpace.Compacts X,
        TopologicalSpace.coinduced (rigidStabilizerInclusion K.isCompact)
          (TopologicalSpace.induced Subtype.val forwardCompactOpen) := rfl

/-- Open-set characterization for `Homeomorph.compactSupportColimitTopology`. -/
theorem isOpen_compactSupportColimitTopology_iff {U : Set (compactSupportSubgroup X)} :
    IsOpen[compactSupportColimitTopology X] U ↔
      ∀ K : TopologicalSpace.Compacts X,
        IsOpen[TopologicalSpace.induced Subtype.val forwardCompactOpen]
          (rigidStabilizerInclusion K.isCompact ⁻¹' U) := by
  rw [compactSupportColimitTopology_def, isOpen_iSup_iff]
  simp only [isOpen_coinduced]

/-- Closed-set characterization for `Homeomorph.compactSupportColimitTopology`. -/
theorem isClosed_compactSupportColimitTopology_iff {F : Set (compactSupportSubgroup X)} :
    IsClosed[compactSupportColimitTopology X] F ↔
      ∀ K : TopologicalSpace.Compacts X,
        IsClosed[TopologicalSpace.induced Subtype.val forwardCompactOpen]
          (rigidStabilizerInclusion K.isCompact ⁻¹' F) := by
  rw [compactSupportColimitTopology_def, isClosed_iSup_iff]
  simp only [isClosed_coinduced]

end ColimitTopology

/-- On any Tychonoff space `X`, the colimit topology `compactSupportColimitTopology X` is finer
than `compactSupportStoneCechTopology X` (`≤` in Lean's `TopologicalSpace` lattice). -/
theorem compactSupportColimitTopology_le_stoneCech (X : Type*) [TopologicalSpace X] [T35Space X] :
    compactSupportColimitTopology X ≤ compactSupportStoneCechTopology X := by
  rw [compactSupportColimitTopology_def]
  refine iSup_le fun K ↦ ?_
  rw [← continuous_iff_coinduced_le'
    (TopologicalSpace.induced Subtype.val forwardCompactOpen)
    (compactSupportStoneCechTopology X)]
  exact isInducing_continuous' (isEmbedding_toIsInducing'
    (isEmbedding_rigidStabilizerInclusion_compactSupportStoneCech K.isCompact))

end Homeomorph

namespace TopologicalSpace

open Homeomorph

/-- A Hausdorff space `X` has the *Compactly Supported Homeomorphism Property* (`CSHP`) if the
compactly supported colimit topology and the Stone--Čech induced topology coincide on
`Homeomorph.compactSupportSubgroup X`. -/
def HasCSHP (X : Type*) [TopologicalSpace X] [T2Space X] : Prop :=
  compactSupportColimitTopology X = compactSupportStoneCechTopology X

/-- Definitional unfolding of `TopologicalSpace.HasCSHP`. -/
theorem hasCSHP_def (X : Type*) [TopologicalSpace X] [T2Space X] :
    HasCSHP X = (compactSupportColimitTopology X = compactSupportStoneCechTopology X) := rfl

/-- Characterization of `TopologicalSpace.HasCSHP`. -/
@[simp, grind =] theorem hasCSHP_iff (X : Type*) [TopologicalSpace X] [T2Space X] :
    HasCSHP X ↔ compactSupportColimitTopology X = compactSupportStoneCechTopology X := Iff.rfl

/-- On a Tychonoff space `X`, `HasCSHP X` is equivalent to the Stone--Čech topology being finer
than the colimit topology. -/
theorem hasCSHP_iff_stoneCech_le_colimit {X : Type*} [TopologicalSpace X] [T35Space X] :
    HasCSHP X ↔ compactSupportStoneCechTopology X ≤ compactSupportColimitTopology X :=
  ⟨fun h ↦ h.symm.le, fun h ↦ le_antisymm (compactSupportColimitTopology_le_stoneCech X) h⟩

end TopologicalSpace

namespace Homeomorph

private theorem stoneCechCongr_homeoCongr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : X ≃ₜ X) :
    stoneCechCongr (homeoCongr e h) = homeoCongr (stoneCechCongr e) (stoneCechCongr h) := by
  refine Homeomorph.ext <| congrFun <| stoneCech_hom_ext
    (stoneCechCongr (homeoCongr e h)).continuous
    (homeoCongr (stoneCechCongr e) (stoneCechCongr h)).continuous ?_
  funext y
  simp only [Function.comp_apply, stoneCechCongr_stoneCechUnit, homeoCongr_apply_apply,
    stoneCechCongr_symm_stoneCechUnit]

private theorem compactSupportStoneCechTopology_coinduced_compactSupportCongr
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    compactSupportStoneCechTopology Y =
      (compactSupportStoneCechTopology X).coinduced (compactSupportCongr e) := by
  let ψ : (StoneCech X ≃ₜ StoneCech X) ≃ₜ (StoneCech Y ≃ₜ StoneCech Y) :=
    (homeoCongrContinuousMulEquiv (stoneCechCongr e)).toHomeomorph
  have hcomm : (stoneCechCompactSupportHom :
      compactSupportSubgroup Y →* (StoneCech Y ≃ₜ StoneCech Y)) ∘ (compactSupportCongr e) =
      ψ ∘ (stoneCechCompactSupportHom :
        compactSupportSubgroup X →* (StoneCech X ≃ₜ StoneCech X)) := by
    ext h z
    simp only [Function.comp_apply, stoneCechCompactSupportHom_apply, coe_compactSupportCongr_apply]
    change stoneCechCongr (homeoCongr e h.val) z =
      homeoCongrContinuousMulEquiv (stoneCechCongr e) (stoneCechCongr h.val) z
    rw [homeoCongrContinuousMulEquiv_apply, stoneCechCongr_homeoCongr]
  have hind : @TopologicalSpace.induced (compactSupportSubgroup Y)
      (compactSupportSubgroup X) (compactSupportCongr e).symm
      (compactSupportStoneCechTopology X) =
      compactSupportStoneCechTopology Y := by
    rw [compactSupportStoneCechTopology_def, compactSupportStoneCechTopology_def]
    have hcomp : ((stoneCechCompactSupportHom :
        compactSupportSubgroup Y →* (StoneCech Y ≃ₜ StoneCech Y)) ∘
          (compactSupportCongr e)) ∘ (compactSupportCongr e).symm =
        (stoneCechCompactSupportHom :
          compactSupportSubgroup Y →* (StoneCech Y ≃ₜ StoneCech Y)) := by
      ext h z
      simp only [Function.comp_apply, MulEquiv.apply_symm_apply]
    have h1 : (stoneCechCompactSupportHom :
          compactSupportSubgroup Y →* (StoneCech Y ≃ₜ StoneCech Y)) ∘
            (compactSupportCongr e) ∘ (compactSupportCongr e).symm =
        ψ ∘ (stoneCechCompactSupportHom :
          compactSupportSubgroup X →* (StoneCech X ≃ₜ StoneCech X)) ∘
            (compactSupportCongr e).symm := by
      rw [← Function.comp_assoc, hcomm, Function.comp_assoc]
    calc TopologicalSpace.induced (compactSupportCongr e).symm
          (TopologicalSpace.induced stoneCechCompactSupportHom inferInstance)
        = TopologicalSpace.induced ((stoneCechCompactSupportHom :
            compactSupportSubgroup X →* (StoneCech X ≃ₜ StoneCech X)) ∘
              (compactSupportCongr e).symm) inferInstance := by
          rw [induced_compose]
      _ = TopologicalSpace.induced ((stoneCechCompactSupportHom :
            compactSupportSubgroup X →* (StoneCech X ≃ₜ StoneCech X)) ∘
              (compactSupportCongr e).symm) (TopologicalSpace.induced ψ inferInstance) := by
          rw [← ψ.isInducing.eq_induced]
      _ = TopologicalSpace.induced (ψ ∘ (stoneCechCompactSupportHom :
            compactSupportSubgroup X →* (StoneCech X ≃ₜ StoneCech X)) ∘
              (compactSupportCongr e).symm) inferInstance := by
          rw [induced_compose]
      _ = TopologicalSpace.induced ((stoneCechCompactSupportHom :
            compactSupportSubgroup Y →* (StoneCech Y ≃ₜ StoneCech Y)) ∘
              (compactSupportCongr e) ∘ (compactSupportCongr e).symm) inferInstance := by
          rw [← h1]
      _ = TopologicalSpace.induced stoneCechCompactSupportHom inferInstance := by
          rw [← Function.comp_assoc, hcomp]
  rw [← hind]
  exact (congrFun (compactSupportCongr e).symm.toEquiv.coinduced_symm _).symm

private theorem isInducing_homeoCongr_forwardCompactOpen
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    @IsInducing (X ≃ₜ X) (Y ≃ₜ Y) forwardCompactOpen forwardCompactOpen (homeoCongr e) := by
  have heq : (toContinuousMap : (Y ≃ₜ Y) → C(Y, Y)) ∘ (homeoCongr e) =
      e.arrowCongr e ∘ (toContinuousMap : (X ≃ₜ X) → C(X, X)) := by
    ext h y
    simp only [Function.comp_apply, toContinuousMap_apply, homeoCongr_apply_apply]
    change e (h (e.symm y)) = e (h.toContinuousMap (e.symm y))
    rw [toContinuousMap_apply]
  have hemb_arr : IsInducing (e.arrowCongr e : C(X, X) → C(Y, Y)) :=
    (e.arrowCongr e).isEmbedding.isInducing
  refine @IsInducing.mk (X ≃ₜ X) (Y ≃ₜ Y) forwardCompactOpen forwardCompactOpen (homeoCongr e) ?_
  rw [forwardCompactOpen_def, forwardCompactOpen_def,
    induced_compose' ContinuousMap.compactOpen (homeoCongr e) toContinuousMap, heq,
    ← induced_compose' ContinuousMap.compactOpen toContinuousMap (e.arrowCongr e),
    ← hemb_arr.eq_induced]

private def rigidStabilizerCongrEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (K : Set X) : rigidStabilizer K ≃ rigidStabilizer (e '' K) where
  toFun h := ⟨homeoCongr e h.val, by
    rw [← rigidStabilizer_map_homeoCongr e K]
    exact ⟨h.val, h.property, rfl⟩⟩
  invFun g := ⟨homeoCongr e.symm g.val, by
    have hmem : homeoCongr e.symm g.val ∈ rigidStabilizer (e.symm '' (e '' K)) := by
      rw [← rigidStabilizer_map_homeoCongr e.symm (e '' K)]
      exact ⟨g.val, g.property, rfl⟩
    simpa [e.symm_image_image] using hmem⟩
  left_inv h := Subtype.ext (by ext x; simp)
  right_inv g := Subtype.ext (by ext y; simp)

private theorem rigidStabilizer_forwardCompactOpen_coinduced_congr
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (K : Set X) :
    TopologicalSpace.induced (Subtype.val : rigidStabilizer (e '' K) → Y ≃ₜ Y)
        forwardCompactOpen =
      (TopologicalSpace.induced (Subtype.val : rigidStabilizer K → X ≃ₜ X)
        forwardCompactOpen).coinduced (rigidStabilizerCongrEquiv e K) := by
  let φ := rigidStabilizerCongrEquiv e K
  have hφ_coind :
      (TopologicalSpace.induced (Subtype.val : rigidStabilizer K → X ≃ₜ X)
        forwardCompactOpen).coinduced φ =
        (TopologicalSpace.induced (Subtype.val : rigidStabilizer K → X ≃ₜ X)
          forwardCompactOpen).induced φ.symm :=
    congrFun φ.symm.coinduced_symm
      (TopologicalSpace.induced (Subtype.val : rigidStabilizer K → X ≃ₜ X) forwardCompactOpen)
  rw [hφ_coind, induced_compose' forwardCompactOpen]
  have hcomp : (Subtype.val : rigidStabilizer K → X ≃ₜ X) ∘ φ.symm =
      homeoCongr e.symm ∘ (Subtype.val : rigidStabilizer (e '' K) → Y ≃ₜ Y) := by
    ext g y; rfl
  rw [hcomp, ← induced_compose' forwardCompactOpen,
    ← isInducing_eq_induced' (isInducing_homeoCongr_forwardCompactOpen e.symm)]

private theorem compactSupportColimitTopology_coinduced_compactSupportCongr
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    (e : X ≃ₜ Y) :
    compactSupportColimitTopology Y =
      (compactSupportColimitTopology X).coinduced (compactSupportCongr e) := by
  rw [compactSupportColimitTopology_def, compactSupportColimitTopology_def, coinduced_iSup]
  rw [← (Compacts.equiv e).iSup_comp]
  refine iSup_congr fun K ↦ ?_
  rw [coinduced_compose' (TopologicalSpace.induced Subtype.val forwardCompactOpen)]
  have hK : (Compacts.equiv e K : Set Y) = e '' (K : Set X) := rfl
  let φ : rigidStabilizer (K : Set X) → rigidStabilizer (Compacts.equiv e K : Set Y) :=
    fun h ↦ rigidStabilizerCongrEquiv e (K : Set X) h
  have hcomm : rigidStabilizerInclusion (Compacts.equiv e K).isCompact ∘ φ =
      (compactSupportCongr e) ∘ rigidStabilizerInclusion K.isCompact := by
    ext h y
    simp only [Function.comp_apply, coe_rigidStabilizerInclusion_apply,
      coe_compactSupportCongr_apply, φ]
    rfl
  have hind : TopologicalSpace.induced
      (Subtype.val : rigidStabilizer (Compacts.equiv e K : Set Y) → Y ≃ₜ Y) forwardCompactOpen =
      (TopologicalSpace.induced Subtype.val forwardCompactOpen).coinduced φ :=
    rigidStabilizer_forwardCompactOpen_coinduced_congr e (K : Set X)
  rw [hind, coinduced_compose' (TopologicalSpace.induced Subtype.val forwardCompactOpen), hcomm]

/-- `TopologicalSpace.HasCSHP` is invariant under homeomorphisms. -/
theorem hasCSHP_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (e : X ≃ₜ Y) :
    HasCSHP X ↔ HasCSHP Y := by
  rw [TopologicalSpace.hasCSHP_iff, TopologicalSpace.hasCSHP_iff,
    compactSupportColimitTopology_coinduced_compactSupportCongr e,
    compactSupportStoneCechTopology_coinduced_compactSupportCongr e]
  refine ⟨fun h ↦ congrArg (TopologicalSpace.coinduced (compactSupportCongr e)) h, fun h ↦ ?_⟩
  have h' := congrArg (TopologicalSpace.coinduced (compactSupportCongr e).symm) h
  have hid : (⇑(compactSupportCongr e).symm ∘ ⇑(compactSupportCongr e)) = id :=
    funext (compactSupportCongr e).symm_apply_apply
  rw [coinduced_compose' (compactSupportColimitTopology X),
    coinduced_compose' (compactSupportStoneCechTopology X), hid,
    coinduced_id' (compactSupportColimitTopology X),
    coinduced_id' (compactSupportStoneCechTopology X)] at h'
  exact h'

end Homeomorph

section CompactCSHP

/-- Every compact Tychonoff (equivalently, compact Hausdorff) space satisfies
`TopologicalSpace.HasCSHP`. -/
theorem CompactSpace.hasCSHP {X : Type*} [TopologicalSpace X] [T35Space X] [CompactSpace X] :
    TopologicalSpace.HasCSHP X := by
  rw [TopologicalSpace.hasCSHP_iff_stoneCech_le_colimit]
  let e : Homeomorph.rigidStabilizer ((⊤ : TopologicalSpace.Compacts X) : Set X) ≃
      Homeomorph.compactSupportSubgroup X :=
    Equiv.ofBijective
      (Homeomorph.rigidStabilizerInclusion (⊤ : TopologicalSpace.Compacts X).isCompact)
      ⟨Homeomorph.rigidStabilizerInclusion_injective _, fun h ↦
        ⟨⟨h.val, by simp⟩, Subtype.ext rfl⟩⟩
  have hemb := Homeomorph.isEmbedding_rigidStabilizerInclusion_compactSupportStoneCech
    (⊤ : TopologicalSpace.Compacts X).isCompact
  have htop : Homeomorph.compactSupportStoneCechTopology X =
      TopologicalSpace.coinduced e (TopologicalSpace.induced Subtype.val
        Homeomorph.forwardCompactOpen) := by
    rw [Homeomorph.isInducing_eq_induced' (Homeomorph.isEmbedding_toIsInducing' hemb)]
    change Homeomorph.compactSupportStoneCechTopology X =
      TopologicalSpace.coinduced e
        (TopologicalSpace.induced e (Homeomorph.compactSupportStoneCechTopology X))
    rw [← congrFun e.coinduced_symm (Homeomorph.compactSupportStoneCechTopology X),
      Homeomorph.coinduced_compose' (Homeomorph.compactSupportStoneCechTopology X),
      show e ∘ e.symm = id from funext e.apply_symm_apply,
      Homeomorph.coinduced_id']
  calc Homeomorph.compactSupportStoneCechTopology X
      = TopologicalSpace.coinduced e (TopologicalSpace.induced Subtype.val
          Homeomorph.forwardCompactOpen) := htop
    _ ≤ Homeomorph.compactSupportColimitTopology X :=
      le_iSup (fun K : TopologicalSpace.Compacts X ↦
        TopologicalSpace.coinduced (Homeomorph.rigidStabilizerInclusion K.isCompact)
          (TopologicalSpace.induced Subtype.val Homeomorph.forwardCompactOpen))
        (⊤ : TopologicalSpace.Compacts X)

end CompactCSHP

/-! ### 5. General Directed Colimit Coincidence Lemma and CSHP Criterion -/

namespace TopologicalSpace

universe u v w

/-- **Directed Colimit Coincidence Lemma**: let `G` carry topology `τ`, let `I` be a preorder
in which every subset of cardinality at most `κ` (with `ℵ₀ ≤ κ`) has an upper bound, and let
`S : I → Set G` be a monotone family covering `G` (`⋃ i, S i = Set.univ`), each equipped with a
topology `τS i` such that `Subtype.val : (S i, τS i) → (G, τ)` is a topological embedding. If the
tightness of `(G, τ)` is at most `κ`, then `τ` coincides with the directed colimit topology
`⨆ i : I, (τS i).coinduced Subtype.val`. -/
theorem iSup_coinduced_eq_of_isEmbedding_of_tightness
    {G : Type u} (τ : TopologicalSpace G)
    {I : Type v} [Preorder I]
    (S : I → Set G) (τS : ∀ i, TopologicalSpace (S i))
    (hmono : Monotone S)
    (hcov : ⋃ i, S i = Set.univ)
    (hemb : ∀ i, @IsEmbedding (S i) G (τS i) τ Subtype.val)
    {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 ≤ κ)
    (hlong : ∀ C : Set I, Cardinal.lift.{w} #C ≤ Cardinal.lift.{v} κ → BddAbove C)
    (htight : Cardinal.lift.{w} (@topologicalTightness G τ) ≤ Cardinal.lift.{u} κ) :
    ⨆ i : I, (τS i).coinduced Subtype.val = τ := by
  let _ : TopologicalSpace G := τ
  refine le_antisymm ?_ ?_
  · refine iSup_le fun i ↦ continuous_iff_coinduced_le.mp (hemb i).continuous
  · intro U hU
    have hU_cl : IsClosed[⨆ i : I, (τS i).coinduced Subtype.val] Uᶜ :=
      (@isClosed_compl_iff G (⨆ i : I, (τS i).coinduced Subtype.val) U).mpr hU
    rw [isClosed_iSup_iff] at hU_cl
    rw [← isClosed_compl_iff, ← closure_subset_iff_isClosed]
    intro x hx
    obtain ⟨B, hBF, hBcard, hxB⟩ :=
      (topologicalTightness_le_iff.mp (le_rfl : topologicalTightness G ≤ topologicalTightness G))
        hx
    have hcov_mem : ∀ y : G, ∃ i : I, y ∈ S i := fun y ↦
      mem_iUnion.mp (hcov.symm ▸ mem_univ y)
    choose idx hidx using hcov_mem
    let C : Set I := insert (idx x) (Set.range fun b : B ↦ idx b.val)
    have hC_card : Cardinal.lift.{w} #C ≤ Cardinal.lift.{v} κ := by
      let f : Option B → C := fun
        | none => ⟨idx x, mem_insert _ _⟩
        | some b => ⟨idx b.val, mem_insert_of_mem _ (mem_range_self b)⟩
      have hf_surj : Function.Surjective f := by
        rintro ⟨i, rfl | ⟨b, rfl⟩⟩
        · exact ⟨none, rfl⟩
        · exact ⟨some b, rfl⟩
      have hcard_opt : Cardinal.lift.{u} #C ≤ Cardinal.lift.{v} #(Option B) := by
        have hinj : Function.Injective (Function.surjInv hf_surj) :=
          Function.injective_surjInv hf_surj
        exact Cardinal.lift_mk_le_lift_mk_of_injective hinj
      have hopt_eq : #(Option B) = #B + 1 := Cardinal.mk_option
      have hB_lift : Cardinal.lift.{max v w} #B ≤ Cardinal.lift.{max u v} κ := by
        have h1 : Cardinal.lift.{w} #B ≤ Cardinal.lift.{u} κ :=
          (Cardinal.lift_le.mpr hBcard).trans htight
        have h2 := Cardinal.lift_le.{v}.mpr h1
        simpa only [Cardinal.lift_lift] using h2
      have hκ_lift : Cardinal.aleph0 ≤ Cardinal.lift.{max u v} κ := by
        simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{max u v}.mpr hκ
      have hadd_le : Cardinal.lift.{max v w} #B + 1 ≤ Cardinal.lift.{max u v} κ :=
        Cardinal.add_le_of_le hκ_lift hB_lift (Cardinal.one_le_aleph0.trans hκ_lift)
      have hC_lift : Cardinal.lift.{max u w} #C ≤ Cardinal.lift.{max u v} κ := by
        have h1 := Cardinal.lift_le.{w}.mpr hcard_opt
        simp only [Cardinal.lift_lift, hopt_eq, Cardinal.lift_add, Cardinal.lift_one] at h1
        exact h1.trans hadd_le
      have hC_lift' : Cardinal.lift.{u} (Cardinal.lift.{w} #C) ≤
          Cardinal.lift.{u} (Cardinal.lift.{v} κ) := by
        simpa only [Cardinal.lift_lift] using hC_lift
      exact Cardinal.lift_le.mp hC_lift'
    obtain ⟨i₀, hi₀⟩ := hlong C hC_card
    have hx₀ : x ∈ S i₀ := hmono (hi₀ (mem_insert _ _)) (hidx x)
    have hB₀ : B ⊆ S i₀ := fun b hb ↦
      hmono (hi₀ (mem_insert_of_mem _ (mem_range_self ⟨b, hb⟩))) (hidx b)
    have hcl_sub : (⟨x, hx₀⟩ : S i₀) ∈
        @closure (S i₀) (τS i₀) ((Subtype.val : S i₀ → G) ⁻¹' B) := by
      rw [Homeomorph.isInducing_closure_preimage' (hemb i₀).toIsInducing, mem_preimage]
      have himg : (Subtype.val : S i₀ → G) '' ((Subtype.val : S i₀ → G) ⁻¹' B) = B :=
        Subtype.coe_image_of_subset hB₀
      rwa [himg]
    have hF₀_closed : IsClosed[τS i₀] ((Subtype.val : S i₀ → G) ⁻¹' Uᶜ) := by
      simpa only [isClosed_coinduced] using hU_cl i₀
    have hmem_F₀ : (⟨x, hx₀⟩ : S i₀) ∈ (Subtype.val : S i₀ → G) ⁻¹' Uᶜ :=
      (@IsClosed.closure_subset_iff (S i₀) (τS i₀) _ _ hF₀_closed).mpr
        (preimage_mono hBF) hcl_sub
    exact hmem_F₀

open Homeomorph in
/-- **CSHP criterion via long compact exhaustion and Stone--Čech tightness**: if `X` is Tychonoff,
every family of at most `κ` compact subsets of `X` is bounded above by a compact subset (with
`ℵ₀ ≤ κ`), and `(compactSupportSubgroup X, compactSupportStoneCechTopology X)` has tightness at
most `κ`, then `X` satisfies `TopologicalSpace.HasCSHP`. -/
theorem hasCSHP_of_compacts_long_of_tightness {X : Type u} [TopologicalSpace X] [T35Space X]
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (hlong : ∀ C : Set (Compacts X), #C ≤ κ → BddAbove C)
    (htight : @topologicalTightness _ (compactSupportStoneCechTopology X) ≤ κ) :
    HasCSHP X := by
  rw [hasCSHP_iff, compactSupportColimitTopology_def]
  let S : Compacts X → Set (compactSupportSubgroup X) := fun K ↦
    range (rigidStabilizerInclusion K.isCompact)
  have hbij : ∀ K : Compacts X,
      ∃ e : rigidStabilizer (K : Set X) ≃ S K,
        Subtype.val ∘ e = rigidStabilizerInclusion K.isCompact := fun K ↦
    ⟨Equiv.ofInjective (rigidStabilizerInclusion K.isCompact)
      (rigidStabilizerInclusion_injective K.isCompact), rfl⟩
  choose e he using hbij
  let τS : ∀ K : Compacts X, TopologicalSpace (S K) := fun K ↦
    (TopologicalSpace.induced Subtype.val forwardCompactOpen).coinduced (e K)
  have hmono : Monotone S := by
    rintro K₁ K₂ hK₁₂ x ⟨h, rfl⟩
    exact ⟨⟨h.val, rigidStabilizer_mono hK₁₂ h.property⟩, Subtype.ext rfl⟩
  have hcov : ⋃ K : Compacts X, S K = univ := by
    refine eq_univ_iff_forall.mpr fun h ↦ ?_
    obtain ⟨K, hK, hhK⟩ :=
      mem_compactSupportSubgroup_iff_exists_isCompact_mem_rigidStabilizer.mp h.property
    exact mem_iUnion.mpr ⟨⟨K, hK⟩, ⟨h.val, hhK⟩, Subtype.ext rfl⟩
  have hemb : ∀ K : Compacts X,
      @IsEmbedding (S K) (compactSupportSubgroup X) (τS K)
        (compactSupportStoneCechTopology X) Subtype.val := fun K ↦ by
    have hcoind_eq :=
      congrFun (e K).symm.coinduced_symm
        (TopologicalSpace.induced (Subtype.val : rigidStabilizer (K : Set X) → X ≃ₜ X)
          forwardCompactOpen)
    change TopologicalSpace.coinduced (e K) _ = _ at hcoind_eq
    have he_homeo : @IsInducing (S K) (rigidStabilizer (K : Set X)) (τS K)
        (TopologicalSpace.induced Subtype.val forwardCompactOpen) (e K).symm :=
      @IsInducing.mk _ _ (τS K) (TopologicalSpace.induced Subtype.val forwardCompactOpen)
        (e K).symm hcoind_eq
    have hemb_K := isEmbedding_rigidStabilizerInclusion_compactSupportStoneCech K.isCompact
    have hcomp : (Subtype.val : S K → compactSupportSubgroup X) =
        rigidStabilizerInclusion K.isCompact ∘ (e K).symm := by
      funext y
      have h1 := congrFun (he K) ((e K).symm y)
      rw [Function.comp_apply, (e K).apply_symm_apply] at h1
      exact h1
    rw [hcomp]
    exact Homeomorph.isEmbedding_comp' hemb_K
      (@IsEmbedding.mk _ _ (τS K) (TopologicalSpace.induced Subtype.val forwardCompactOpen)
        (e K).symm he_homeo (e K).symm.injective)
  have hcoind :
      (⨆ K : Compacts X, (τS K).coinduced Subtype.val) =
        ⨆ K : Compacts X,
          (TopologicalSpace.induced Subtype.val forwardCompactOpen).coinduced
            (rigidStabilizerInclusion K.isCompact) := by
    refine iSup_congr fun K ↦ ?_
    rw [Homeomorph.coinduced_compose'
      (TopologicalSpace.induced (Subtype.val : rigidStabilizer (K : Set X) → X ≃ₜ X)
        forwardCompactOpen), he K]
  rw [← hcoind]
  exact iSup_coinduced_eq_of_isEmbedding_of_tightness (compactSupportStoneCechTopology X)
    S τS hmono hcov hemb hκ (fun C hC ↦ hlong C (Cardinal.lift_le.mp hC))
    (Cardinal.lift_le.mpr htight)

end TopologicalSpace

/-! ### 6. Concrete CSHP witnesses and sharpness counterexamples -/

section Witnesses

open Homeomorph

namespace TopologicalSpace

/-- `Bool` satisfies `TopologicalSpace.HasCSHP`. -/
theorem hasCSHP_bool : HasCSHP Bool := CompactSpace.hasCSHP

/-- `compactSupportSubgroup Bool` is nontrivial, witnessed by Boolean negation. -/
instance instNontrivialCompactSupportSubgroupBool :
    Nontrivial (compactSupportSubgroup Bool) := by
  let sw : Bool ≃ₜ Bool := (Equiv.swap false true).toHomeomorphOfDiscrete
  refine ⟨⟨sw, by simp⟩, 1, fun h ↦ ?_⟩
  have h0 : sw false = false := congrArg (fun f : compactSupportSubgroup Bool ↦ f.val false) h
  change Equiv.swap false true false = false at h0
  simp at h0

/-- The compact unit interval `[0, 1]` satisfies `TopologicalSpace.HasCSHP`. -/
theorem hasCSHP_Icc_zero_one : HasCSHP (Set.Icc (0 : ℝ) 1) := CompactSpace.hasCSHP

/-- Explicit reflection homeomorphism `x ↦ 1 - x` on `[0, 1]`. -/
def iccZeroOneFlipHomeomorph : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1 where
  toFun x := ⟨1 -
      x.val, by linarith [x.property.1, x.property.2], by linarith [x.property.1, x.property.2]⟩
  invFun x := ⟨1 -
      x.val, by linarith [x.property.1, x.property.2], by linarith [x.property.1, x.property.2]⟩
  left_inv x := Subtype.ext (by ring)
  right_inv x := Subtype.ext (by ring)
  continuous_toFun := (continuous_const.sub continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_const.sub continuous_subtypeVal).subtype_mk _

@[simp] theorem coe_iccZeroOneFlipHomeomorph (x : Set.Icc (0 : ℝ) 1) :
    (iccZeroOneFlipHomeomorph x : ℝ) = 1 - x.val := rfl

/-- `compactSupportSubgroup (Set.Icc (0 : ℝ) 1)` is nontrivial. -/
instance instNontrivialCompactSupportSubgroupIccZeroOne :
    Nontrivial (compactSupportSubgroup (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨⟨iccZeroOneFlipHomeomorph, by simp⟩, 1, fun h ↦ ?_⟩
  have h0 := congrArg (fun f : compactSupportSubgroup (Set.Icc (0 : ℝ) 1) ↦
    (f.val ⟨0, le_rfl, zero_le_one⟩ : ℝ)) h
  simp at h0

/-- `WithCompactSupportStoneCech ℝ` is nontrivial, witnessed by `Homeomorph.realBumpHomeomorph`. -/
instance instNontrivialWithCompactSupportStoneCechReal :
    Nontrivial (WithCompactSupportStoneCech ℝ) :=
  ⟨WithTopology.toTopology _ ⟨realBumpHomeomorph, realBumpHomeomorph_mem_compactSupportSubgroup⟩,
    1, fun h ↦ realBumpHomeomorph_ne_one (congrArg (fun x ↦ x.ofTopology.val) h)⟩

private theorem real_not_discreteTopology : ¬ DiscreteTopology ℝ := by
  intro h
  have hopen : IsOpen ({0} : Set ℝ) := isOpen_discrete _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 rfl
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have := Set.mem_singleton_iff.mp (hball hmem)
  linarith

private theorem cocountableTopology_real_ne_bot : cocountableTopology ℝ ≠ ⊥ := by
  intro hbot
  have hopen : @IsOpen ℝ (cocountableTopology ℝ) ({0} : Set ℝ) := by
    rw [hbot]; exact trivial
  rcases isOpen_cocountableTopology_iff.mp hopen with hemp | hcnt
  · exact (Set.singleton_nonempty 0).ne_empty hemp
  · have huniv : (Set.univ : Set ℝ) = {0} ∪ ({0} : Set ℝ)ᶜ := (Set.union_compl_self _).symm
    have hcount_univ : (Set.univ : Set ℝ).Countable := by
      rw [huniv]
      exact (Set.countable_singleton 0).union hcnt
    exact not_countable_univ hcount_univ

/-- **Sharpness without tightness**: on `ℝ` equipped with `cocountableTopology ℝ`, the directed
family of all countable subsets ordered by inclusion is `ℵ₀`-long, monotone, covers `ℝ`, and
consists of topological embeddings, yet fails countable tightness
(`not_isCountablyTightFor_cocountableTopology_real`), and its colimit topology is strictly discrete
(`⊥ ≠ cocountableTopology ℝ`). -/
theorem iSup_coinduced_cocountable_real_ne :
    let τ : TopologicalSpace ℝ := cocountableTopology ℝ
    let I := {C : Set ℝ // C.Countable}
    let S : I → Set ℝ := fun C ↦ C.val
    let τS : ∀ C : I, TopologicalSpace (S C) := fun _ ↦ τ.induced Subtype.val
    Monotone S ∧ (⋃ C : I, S C = Set.univ) ∧
      (∀ C : I, @IsEmbedding (S C) ℝ (τS C) τ Subtype.val) ∧
      (∀ ℱ : Set I, #ℱ ≤ Cardinal.aleph0 → BddAbove ℱ) ∧
      ¬ (@topologicalTightness ℝ τ ≤ Cardinal.aleph0) ∧
      (⨆ C : I, (τS C).coinduced Subtype.val ≠ τ) := by
  intro τ I S τS
  refine ⟨fun _ _ h ↦ h, ?_, fun C ↦ ?_, ?_, ?_, ?_⟩
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    exact Set.mem_iUnion.mpr ⟨⟨{x}, Set.countable_singleton x⟩, Set.mem_singleton x⟩
  · let _ : TopologicalSpace ℝ := τ
    let _ : TopologicalSpace (S C) := τS C
    exact ⟨⟨rfl⟩, Subtype.coe_injective⟩
  · intro ℱ hℱ
    have hcnt : ℱ.Countable := Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp hℱ)
    refine ⟨⟨⋃ C ∈ ℱ, (C : Set ℝ), hcnt.biUnion fun C _ ↦ C.property⟩,
      fun C hC ↦ Set.subset_biUnion_of_mem hC⟩
  · intro hle
    let _ : TopologicalSpace ℝ := τ
    exact not_isCountablyTightFor_cocountableTopology_real
      ((isCountablyTight_iff_topologicalTightness_le_aleph0 ℝ).mpr hle)
  · have hbot : ∀ C : I, (τS C).coinduced Subtype.val = ⊥ := fun C ↦ by
      refine eq_bot_of_singletons_open fun x ↦ ?_
      rw [isOpen_coinduced]
      by_cases hxC : x ∈ (C : Set ℝ)
      · refine ⟨(C.val \ {x})ᶜ, ?_, ?_⟩
        · rw [isOpen_cocountableTopology_iff, compl_compl]
          exact Or.inr (C.property.mono Set.sdiff_subset)
        · ext ⟨y, hyC⟩
          simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_sdiff,
            Set.mem_singleton_iff, not_and, not_not]
          exact ⟨fun h ↦ h hyC, fun h _ ↦ h⟩
      · refine ⟨∅, Or.inl rfl, ?_⟩
        ext ⟨y, hyC⟩
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, Set.mem_singleton_iff, false_iff]
        intro hyx
        exact hxC (hyx ▸ hyC)
    have hsup : (⨆ C : I, (τS C).coinduced Subtype.val) = ⊥ := by
      simp [hbot]
    rw [hsup]
    exact cocountableTopology_real_ne_bot.symm

/-- **Sharpness without embedding**: on Euclidean `ℝ`, replacing the subspace topology on
`Set.univ` by the discrete topology `⊥` preserves continuity, monotonicity, covering,
`ℵ₀`-longness, and countable tightness, yet breaks `IsEmbedding` and causes the colimit topology
to collapse to `⊥ ≠ inferInstance`. -/
theorem iSup_coinduced_nonEmbedding_real_ne :
    let τ : TopologicalSpace ℝ := inferInstance
    let S : Unit → Set ℝ := fun _ ↦ Set.univ
    let τS : ∀ i : Unit, TopologicalSpace (S i) := fun _ ↦ ⊥
    Monotone S ∧ (⋃ i : Unit, S i = Set.univ) ∧
      (∀ i : Unit, @Continuous (S i) ℝ (τS i) τ Subtype.val) ∧
      (∀ i : Unit, ¬ @IsEmbedding (S i) ℝ (τS i) τ Subtype.val) ∧
      (⨆ i : Unit, (τS i).coinduced Subtype.val ≠ τ) := by
  intro τ S τS
  refine ⟨fun _ _ _ ↦ Subset.rfl, Set.iUnion_const Set.univ, fun _ ↦ continuous_bot,
    fun i hemb ↦ ?_, ?_⟩
  · cases i
    obtain ⟨U, hUopen, hUpre⟩ :=
      (Homeomorph.isInducing_isOpen_iff' (Homeomorph.isEmbedding_toIsInducing' hemb)
        (s := ({⟨0, trivial⟩} : Set (S ())))).mp trivial
    have hUeq : U = {0} := by
      ext x
      have hx := Set.ext_iff.mp hUpre ⟨x, trivial⟩
      simpa [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff] using hx
    have hopen : IsOpen ({0} : Set ℝ) := hUeq ▸ hUopen
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 rfl
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have := Set.mem_singleton_iff.mp (hball hmem)
    linarith
  · have hbot : ∀ i : Unit, (τS i).coinduced Subtype.val = ⊥ := fun i ↦ by
      rw [eq_bot_iff]
      intro U _
      rw [isOpen_coinduced]
      exact trivial
    simp only [hbot, ciSup_const]
    intro heq
    exact real_not_discreteTopology ⟨heq.symm⟩

/-- **Sharpness without `κ`-longness**: on Euclidean `ℝ`, the directed family of finite subsets
`Finset ℝ` is monotone, covers `ℝ`, and consists of topological embeddings into a countably tight
space, yet fails `ℵ₀`-longness and yields the discrete colimit `⊥ ≠ inferInstance`. -/
theorem iSup_coinduced_finset_real_ne :
    let τ : TopologicalSpace ℝ := inferInstance
    let S : Finset ℝ → Set ℝ := fun F ↦ (F : Set ℝ)
    let τS : ∀ F : Finset ℝ, TopologicalSpace (S F) := fun _ ↦ τ.induced Subtype.val
    Monotone S ∧ (⋃ F : Finset ℝ, S F = Set.univ) ∧
      (∀ F : Finset ℝ, @IsEmbedding (S F) ℝ (τS F) τ Subtype.val) ∧
      ¬ (∀ ℱ : Set (Finset ℝ), #ℱ ≤ Cardinal.aleph0 → BddAbove ℱ) ∧
      (⨆ F : Finset ℝ, (τS F).coinduced Subtype.val ≠ τ) := by
  intro τ S τS
  refine ⟨fun F₁ F₂ hF ↦ Finset.coe_subset.mpr hF, ?_, fun F ↦ ⟨⟨rfl⟩, Subtype.coe_injective⟩,
    ?_, ?_⟩
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    exact Set.mem_iUnion.mpr ⟨{x}, Finset.mem_coe.mpr (Finset.mem_singleton_self x)⟩
  · intro hlong
    let ℱ : Set (Finset ℝ) := Set.range fun n : ℕ ↦ ({(n : ℝ)} : Finset ℝ)
    have hℱ_card : #ℱ ≤ Cardinal.aleph0 :=
      (Cardinal.mk_range_le).trans (by simp)
    obtain ⟨U, hU⟩ := hlong ℱ hℱ_card
    have hinj : Function.Injective (fun n : ℕ ↦ (n : ℝ)) := Nat.cast_injective
    have hsub : Set.range (fun n : ℕ ↦ (n : ℝ)) ⊆ (U : Set ℝ) := by
      rintro _ ⟨n, rfl⟩
      have hn : ({(n : ℝ)} : Finset ℝ) ≤ U := hU (Set.mem_range_self n)
      exact Finset.mem_coe.mpr (hn (Finset.mem_singleton_self _))
    exact Set.infinite_range_of_injective hinj (U.finite_toSet.subset hsub)
  · have hbot : ∀ F : Finset ℝ, (τS F).coinduced Subtype.val = ⊥ := fun F ↦ by
      let _ : TopologicalSpace (S F) := τS F
      have hdisc : τS F = ⊥ := DiscreteTopology.eq_bot
      rw [hdisc, eq_bot_iff]
      intro U _
      rw [isOpen_coinduced]
      exact trivial
    simp only [hbot, ciSup_const]
    intro heq
    exact real_not_discreteTopology ⟨heq.symm⟩

/-- **Sharpness without monotonicity**: on Euclidean `ℝ` indexed by `ℝ` with the indiscrete
preorder `∀ a b : ℝ, a ≤ b`, the singleton family `S x = {x}` covers `ℝ`, consists of embeddings,
and is `κ`-long for every cardinal, yet fails monotonicity and collapses the colimit to
`⊥ ≠ inferInstance`. -/
theorem iSup_coinduced_nonMonotone_real_ne :
    let τ : TopologicalSpace ℝ := inferInstance
    let pre : Preorder ℝ :=
      { le := fun _ _ ↦ True
        lt := fun _ _ ↦ False
        le_refl := fun _ ↦ trivial
        le_trans := fun _ _ _ _ _ ↦ trivial
        lt_iff_le_not_ge := fun _ _ ↦ by simp }
    let S : ℝ → Set ℝ := fun x ↦ {x}
    let τS : ∀ x : ℝ, TopologicalSpace (S x) := fun x ↦ τ.induced Subtype.val
    (⋃ x : ℝ, S x = Set.univ) ∧
      (∀ x : ℝ, @IsEmbedding (S x) ℝ (τS x) τ Subtype.val) ∧
      (∀ ℱ : Set ℝ, @BddAbove ℝ pre.toLE ℱ) ∧
      (⨆ x : ℝ, (τS x).coinduced Subtype.val ≠ τ) := by
  intro τ pre S τS
  refine ⟨?_, fun x ↦ ⟨⟨rfl⟩, Subtype.coe_injective⟩, fun _ ↦ ⟨0, fun _ _ ↦ trivial⟩, ?_⟩
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ⟨x, Set.mem_singleton x⟩
  · have hbot : ∀ x : ℝ, (τS x).coinduced Subtype.val = ⊥ := fun x ↦ by
      let _ : TopologicalSpace (S x) := τS x
      have hdisc : τS x = ⊥ := DiscreteTopology.eq_bot
      rw [hdisc, eq_bot_iff]
      intro U _
      rw [isOpen_coinduced]
      exact trivial
    simp only [hbot, ciSup_const]
    intro heq
    exact real_not_discreteTopology ⟨heq.symm⟩

end TopologicalSpace

end Witnesses
