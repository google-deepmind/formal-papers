module

public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.Topological.Expansivity
public import PaperLib.Dynamics.TopologicalEntropy.OpenCover
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Sets.VietorisTopology

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.UniformSpace.Closeds

/-!
# Hyperspace of Compact Invariant Subsystems, Total Transitivity, and Topological Weak Mixing

This module introduces the hyperspace `Dynamics.SubsystemSpace f` of nonempty compact
$f$-invariant subsets of a topological space $X$ under a self-homeomorphism $f : X \simeq_t X$,
equipped with the Vietoris / Hausdorff topology and metric, together with total transitivity,
topological weak mixing, transitivity bridges for homeomorphisms, and the canonical families of
dynamical subsystems:

1. **The subsystem hyperspace `Dynamics.SubsystemSpace f`**:
   compact nonempty subsets $Y \subseteq X$ satisfying $f(Y) = Y$, carrying `SetLike`,
   `PartialOrder`, `TopologicalSpace`, `UniformSpace`, `MetricSpace` (Hausdorff metric),
   `CompactSpace` (when $X$ is compact Hausdorff), and `CompleteSpace` (when $X$ is complete
   metric), together with restricted homeomorphisms `SubsystemSpace.restrictHomeomorph`, iterate
   inclusions `SubsystemSpace.iteratePow`, and functorial image/preimage maps `SubsystemSpace.map`
   and `SubsystemSpace.preimage` along continuous semiconjugacies.
2. **Total transitivity and topological weak mixing**:
   `Dynamics.IsTotallyTransitive` and `Dynamics.IsTopologicallyWeaklyMixing`, implications from
   topological mixing, and `[Nontrivial]` positive and negative witnesses on `ℕ → Bool` and `Bool`.
3. **Exact transitivity bridges for homeomorphisms**:
   strictly positive hitting-time equivalence on Hausdorff spaces
   (`Dynamics.isTopologicallyTransitive_iff_exists_pos`), Birkhoff point-transitivity equivalence
   (`Dynamics.isTopologicallyTransitive_iff_isPointTransitive`), and the dense $G_\delta$
   characterization of totally transitive points
   (`Dynamics.isTotallyTransitive_iff_exists_totallyTransitivePoint`).
4. **Canonical subsets of `SubsystemSpace f`**:
   transitive, infinite, non-isolated, infinite transitive, totally transitive, infinite totally
   transitive, minimal, uniquely ergodic, zero-entropy, totally disconnected, weakly-mixing
   uniquely-ergodic, and topologically weakly mixing subsystems, with complete membership APIs.

## Main declarations

- `Dynamics.SubsystemSpace`: hyperspace of nonempty compact $f$-invariant subsets of $X$.
- `Dynamics.SubsystemSpace.restrictHomeomorph`: restriction $Y \simeq_t Y$ of $f$ to a subsystem.
- `Dynamics.SubsystemSpace.top`: the full space as a subsystem of a nonempty compact space.
- `Dynamics.SubsystemSpace.map`, `Dynamics.SubsystemSpace.continuous_map`,
  `Dynamics.SubsystemSpace.preimage`, `Dynamics.SubsystemSpace.surjective_map_of_surjective`:
  factor map on subsystem spaces induced by a continuous semiconjugacy.
- `Dynamics.IsTotallyTransitive`, `Dynamics.IsTopologicallyWeaklyMixing`: total transitivity and
  topological weak mixing of discrete maps.
- `Dynamics.isTopologicallyTransitive_iff_exists_pos`,
  `Dynamics.isTopologicallyTransitive_iff_isPointTransitive`,
  `Dynamics.isTotallyTransitive_iff_exists_totallyTransitivePoint`: exact transitivity bridges.
- `Dynamics.transitiveSubsystems`, `Dynamics.infiniteSubsystems`, `Dynamics.nonIsolatedSubsystems`,
  `Dynamics.infiniteTransitiveSubsystems`, `Dynamics.totallyTransitiveSubsystems`,
  `Dynamics.infiniteTotallyTransitiveSubsystems`, `Dynamics.minimalSubsystems`,
  `Dynamics.uniquelyErgodicSubsystems`, `Dynamics.zeroEntropySubsystems`,
  `Dynamics.totallyDisconnectedSubsystems`, `Dynamics.weaklyMixingMeasureSubsystems`,
  `Dynamics.topologicallyWeaklyMixingSubsystems`: canonical dynamical loci in `SubsystemSpace f`.
-/

@[expose] public section

namespace Dynamics

open Set Function Filter TopologicalSpace
open scoped Topology

/-! ### 1. Hyperspace of compact invariant subsystems -/

section SubsystemSpaceDefs

variable {X : Type*} [TopologicalSpace X]

/-- The hyperspace of nonempty compact $f$-invariant subsets $Y \subseteq X$ (satisfying
$f(Y) = Y$) for a self-homeomorphism $f : X \simeq_t X$. -/
structure SubsystemSpace (f : X ≃ₜ X) extends NonemptyCompacts X where
  /-- Exact invariance of the underlying compact subset under `f`: `f '' carrier = carrier`. -/
  image_eq' : f '' carrier = carrier

namespace SubsystemSpace

variable {f : X ≃ₜ X}

/-- Subsystems are identified with their underlying subsets of `X`. -/
instance instSetLike : SetLike (SubsystemSpace f) X where
  coe Y := Y.carrier
  coe_injective Y₁ Y₂ h := by
    cases Y₁ with
    | mk K₁ h₁ =>
      cases Y₂ with
      | mk K₂ h₂ =>
        congr
        exact NonemptyCompacts.ext h

/-- Subsystems are partially ordered by set inclusion. -/
instance instPartialOrder : PartialOrder (SubsystemSpace f) :=
  .ofSetLike (SubsystemSpace f)

/-- Coercing `Y.toNonemptyCompacts` to `Set X` agrees with coercing `Y` to `Set X`. -/
@[simp]
lemma coe_toNonemptyCompacts (Y : SubsystemSpace f) :
    ((Y.toNonemptyCompacts : NonemptyCompacts X) : Set X) = (Y : Set X) :=
  rfl

/-- Two subsystems are equal if and only if they have the same underlying sets. -/
@[ext]
theorem ext {Y₁ Y₂ : SubsystemSpace f} (h : (Y₁ : Set X) = (Y₂ : Set X)) : Y₁ = Y₂ :=
  SetLike.ext' h

/-- The forgetful map `SubsystemSpace.toNonemptyCompacts` is injective. -/
theorem toNonemptyCompacts_injective :
    Function.Injective (toNonemptyCompacts (f := f)) := fun _ _ h ↦
  ext (congrArg (fun K : NonemptyCompacts X ↦ (K : Set X)) h)

/-- Every subsystem has a compact carrier. -/
protected theorem isCompact (Y : SubsystemSpace f) : IsCompact (Y : Set X) :=
  Y.toNonemptyCompacts.isCompact

/-- Every subsystem has a nonempty carrier. -/
protected theorem nonempty (Y : SubsystemSpace f) : (Y : Set X).Nonempty :=
  Y.toNonemptyCompacts.nonempty

/-- Every subsystem is nonempty as a subtype. -/
instance instNonempty (Y : SubsystemSpace f) : Nonempty Y :=
  Y.nonempty.to_subtype

/-- Every subsystem is compact as a subtype. -/
instance instCompactSpaceSubtype (Y : SubsystemSpace f) : CompactSpace Y :=
  isCompact_iff_compactSpace.mp Y.isCompact

/-- Every subsystem satisfies exact invariance `f '' Y = Y`. -/
theorem image_eq (Y : SubsystemSpace f) : f '' (Y : Set X) = (Y : Set X) :=
  Y.image_eq'

/-- Every subsystem is forward invariant under `f`. -/
theorem mapsTo (Y : SubsystemSpace f) : MapsTo f (Y : Set X) (Y : Set X) := fun _ hx ↦
  Y.image_eq ▸ mem_image_of_mem f hx

/-- Every subsystem is backward invariant under `f.symm`. -/
theorem mapsTo_symm (Y : SubsystemSpace f) : MapsTo f.symm (Y : Set X) (Y : Set X) := fun _ hx ↦ by
  have hx' : _ ∈ f '' (Y : Set X) := Y.image_eq.symm ▸ hx
  rcases hx' with ⟨y, hy, rfl⟩
  simpa only [Homeomorph.symm_apply_apply] using hy

/-- The preimage of a subsystem under `f` equals itself. -/
theorem preimage_eq (Y : SubsystemSpace f) : f ⁻¹' (Y : Set X) = (Y : Set X) := by
  ext x
  exact ⟨fun hx ↦ by simpa only [Homeomorph.symm_apply_apply] using Y.mapsTo_symm hx,
    fun hx ↦ Y.mapsTo hx⟩

/-- Every subsystem is invariant under `f.symm`: `f.symm '' Y = Y`. -/
theorem image_symm_eq (Y : SubsystemSpace f) : f.symm '' (Y : Set X) = (Y : Set X) := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨f x, Y.mapsTo hx, f.symm_apply_apply x⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact Y.mapsTo_symm hy

/-- Every integer power `f ^ n` maps a subsystem `Y` onto `Y`. -/
theorem image_zpow_eq (Y : SubsystemSpace f) (n : ℤ) : ⇑(f ^ n) '' (Y : Set X) = (Y : Set X) := by
  have hstep : ∀ (a b : ℤ), ⇑(f ^ a) '' (Y : Set X) = (Y : Set X) →
      ⇑(f ^ b) '' (Y : Set X) = (Y : Set X) → ⇑(f ^ (a + b)) '' (Y : Set X) = (Y : Set X) := by
    intro a b ha hb
    have hcomp : ⇑(f ^ (a + b)) = ⇑(f ^ a) ∘ ⇑(f ^ b) := funext fun x ↦
      homeomorph_zpow_add_apply f a b x
    rw [hcomp, Set.image_comp, hb, ha]
  cases n with
  | ofNat k =>
    induction k with
    | zero =>
      ext x
      simp
    | succ k ih =>
      have h1 : Int.ofNat (k + 1) = 1 + Int.ofNat k := by
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
      rw [h1]
      exact hstep 1 (Int.ofNat k) (by simpa only [zpow_one] using Y.image_eq) ih
  | negSucc k =>
    have hneg1 : ⇑(f ^ (-1 : ℤ)) '' (Y : Set X) = (Y : Set X) := by
      have heq : ⇑(f ^ (-1 : ℤ)) = ⇑f.symm := funext fun x ↦ by
        rw [zpow_neg_one]; rfl
      rw [heq]
      exact Y.image_symm_eq
    induction k with
    | zero => exact hneg1
    | succ k ih =>
      have hsplit : Int.negSucc (k + 1) = (-1 : ℤ) + Int.negSucc k := by omega
      rw [hsplit]
      exact hstep (-1) (Int.negSucc k) hneg1 ih

/-- Every integer power `f ^ n` maps a subsystem `Y` into `Y`. -/
theorem mapsTo_zpow (Y : SubsystemSpace f) (n : ℤ) : MapsTo ⇑(f ^ n) (Y : Set X) (Y : Set X) :=
  fun _ hx ↦ Y.image_zpow_eq n ▸ mem_image_of_mem _ hx

/-- Every forward iterate `(⇑f)^[n]` maps a subsystem `Y` onto `Y`. -/
theorem image_iterate_eq (Y : SubsystemSpace f) (n : ℕ) :
    (⇑f)^[n] '' (Y : Set X) = (Y : Set X) := by
  have hfun : (⇑f)^[n] = ⇑(f ^ (n : ℤ)) := funext fun x ↦
    (homeomorph_zpow_natCast_eq_iterate f n x).symm
  rw [hfun]
  exact Y.image_zpow_eq n

/-- A subsystem has a closed carrier whenever the ambient space is Hausdorff. -/
protected theorem isClosed [T2Space X] (Y : SubsystemSpace f) : IsClosed (Y : Set X) :=
  Y.isCompact.isClosed

/-- The Vietoris topology on `SubsystemSpace f`, induced from `NonemptyCompacts X`. -/
instance instTopologicalSpace : TopologicalSpace (SubsystemSpace f) :=
  TopologicalSpace.induced toNonemptyCompacts inferInstance

/-- The forgetful map `toNonemptyCompacts` is a topological embedding. -/
theorem isEmbedding_toNonemptyCompacts :
    Topology.IsEmbedding (toNonemptyCompacts (f := f)) where
  eq_induced := rfl
  injective := toNonemptyCompacts_injective

/-- The forgetful map `toNonemptyCompacts` is continuous. -/
@[fun_prop]
theorem continuous_toNonemptyCompacts : Continuous (toNonemptyCompacts (f := f)) :=
  isEmbedding_toNonemptyCompacts.continuous

/-- The image of `toNonemptyCompacts` is the fixed-point locus of `K ↦ K.map f f.continuous`. -/
theorem range_toNonemptyCompacts :
    Set.range (toNonemptyCompacts (f := f)) =
      {K : NonemptyCompacts X | K.map f f.continuous = K} := by
  ext K
  constructor
  · rintro ⟨Y, rfl⟩
    exact NonemptyCompacts.ext Y.image_eq
  · intro hK
    exact ⟨⟨K, congrArg (fun L : NonemptyCompacts X ↦ (L : Set X)) hK⟩, rfl⟩

/-- When `X` is Hausdorff, `toNonemptyCompacts` is a closed embedding. -/
theorem isClosedEmbedding_toNonemptyCompacts [T2Space X] :
    Topology.IsClosedEmbedding (toNonemptyCompacts (f := f)) where
  toIsEmbedding := isEmbedding_toNonemptyCompacts
  isClosed_range := by
    rw [range_toNonemptyCompacts]
    exact isClosed_eq f.continuous.nonemptyCompacts_map continuous_id

/-- `SubsystemSpace f` is Hausdorff whenever `X` is Hausdorff. -/
instance instT2Space [T2Space X] : T2Space (SubsystemSpace f) :=
  isEmbedding_toNonemptyCompacts.t2Space

/-- `SubsystemSpace f` is second-countable whenever `X` is second-countable. -/
instance instSecondCountableTopology [SecondCountableTopology X] :
    SecondCountableTopology (SubsystemSpace f) :=
  isEmbedding_toNonemptyCompacts.secondCountableTopology

/-- `SubsystemSpace f` is compact whenever `X` is compact Hausdorff. -/
instance instCompactSpace [CompactSpace X] [T2Space X] : CompactSpace (SubsystemSpace f) :=
  isClosedEmbedding_toNonemptyCompacts.compactSpace

/-- In the Vietoris topology on `SubsystemSpace f`, `{Y | Y ⊆ U}` is open for every open `U`. -/
theorem isOpen_subsets_of_isOpen {U : Set X} (hU : IsOpen U) :
    IsOpen {Y : SubsystemSpace f | (Y : Set X) ⊆ U} :=
  (NonemptyCompacts.isOpen_subsets_of_isOpen hU).preimage continuous_toNonemptyCompacts

/-- In the Vietoris topology on `SubsystemSpace f`, `{Y | (Y ∩ U).Nonempty}` is open for every
open `U`. -/
theorem isOpen_inter_nonempty_of_isOpen {U : Set X} (hU : IsOpen U) :
    IsOpen {Y : SubsystemSpace f | ((Y : Set X) ∩ U).Nonempty} :=
  (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hU).preimage continuous_toNonemptyCompacts

/-- The full ambient space `Set.univ` as an element of `SubsystemSpace f`. -/
def top [Nonempty X] [CompactSpace X] : SubsystemSpace f where
  toNonemptyCompacts := ⊤
  image_eq' := by simp [f.surjective.range_eq]

/-- Coercion of `SubsystemSpace.top` to `Set X` is `Set.univ`. -/
@[simp, norm_cast]
lemma coe_top [Nonempty X] [CompactSpace X] : ((top (f := f) : SubsystemSpace f) : Set X) = univ :=
  rfl

/-- `SubsystemSpace f` has a top element when `X` is nonempty and compact. -/
instance instTop [Nonempty X] [CompactSpace X] : Top (SubsystemSpace f) :=
  ⟨top⟩

/-- `SubsystemSpace f` is a bounded-above partial order when `X` is nonempty and compact. -/
instance instOrderTop [Nonempty X] [CompactSpace X] : OrderTop (SubsystemSpace f) where
  le_top _ := subset_univ _

/-- `SubsystemSpace f` is nonempty whenever `X` is nonempty and compact. -/
instance instNonemptySpace [Nonempty X] [CompactSpace X] : Nonempty (SubsystemSpace f) :=
  ⟨top⟩

/-- Restriction of `f : X ≃ₜ X` to an invariant subsystem `Y : SubsystemSpace f`, as a
self-homeomorphism `Y ≃ₜ Y`. -/
def restrictHomeomorph (Y : SubsystemSpace f) : Y ≃ₜ Y where
  toFun y := ⟨f y.val, Y.mapsTo y.property⟩
  invFun y := ⟨f.symm y.val, Y.mapsTo_symm y.property⟩
  left_inv y := Subtype.ext (f.symm_apply_apply y.val)
  right_inv y := Subtype.ext (f.apply_symm_apply y.val)
  continuous_toFun := (f.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (f.symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- Coercion of `Y.restrictHomeomorph y` to `X` equals `f y`. -/
@[simp, grind =]
lemma coe_restrictHomeomorph (Y : SubsystemSpace f) (y : Y) :
    ((Y.restrictHomeomorph y : Y) : X) = f y.val :=
  rfl

/-- Coercion of `Y.restrictHomeomorph.symm y` to `X` equals `f.symm y`. -/
@[simp, grind =]
lemma coe_restrictHomeomorph_symm (Y : SubsystemSpace f) (y : Y) :
    ((Y.restrictHomeomorph.symm y : Y) : X) = f.symm y.val :=
  rfl

/-- `Subtype.val` semiconjugates `Y.restrictHomeomorph` to `f`. -/
theorem semiconj_subtype_val_restrictHomeomorph (Y : SubsystemSpace f) :
    Semiconj (Subtype.val : Y → X) Y.restrictHomeomorph f :=
  fun _ ↦ rfl

/-- Coercion of the `n`-th forward iterate of `Y.restrictHomeomorph` equals `(⇑f)^[n]`. -/
@[simp]
theorem coe_restrictHomeomorph_iterate (Y : SubsystemSpace f) (n : ℕ) (y : Y) :
    (((⇑Y.restrictHomeomorph)^[n] y : Y) : X) = (⇑f)^[n] y.val :=
  (Y.semiconj_subtype_val_restrictHomeomorph.iterate_right n).eq y

/-- Coercion of the `n`-th integer power of `Y.restrictHomeomorph` equals `(f ^ n)`. -/
@[simp]
theorem coe_restrictHomeomorph_zpow (Y : SubsystemSpace f) (n : ℤ) (y : Y) :
    (((Y.restrictHomeomorph ^ n) y : Y) : X) = (f ^ n) y.val := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate,
      homeomorph_zpow_natCast_eq_iterate, coe_restrictHomeomorph_iterate]
  | negSucc k =>
    have hneg : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
    rw [hneg, ← homeomorph_symm_zpow_apply, ← homeomorph_symm_zpow_apply,
      homeomorph_zpow_natCast_eq_iterate, homeomorph_zpow_natCast_eq_iterate]
    have hsem : Semiconj (Subtype.val : Y → X) Y.restrictHomeomorph.symm f.symm := fun _ ↦ rfl
    exact (hsem.iterate_right (k + 1)).eq y

/-- Every `f`-invariant subsystem is also `(f ^ k)`-invariant for each `k : ℕ`. -/
def iteratePow (k : ℕ) (Y : SubsystemSpace f) : SubsystemSpace (f ^ k) where
  toNonemptyCompacts := Y.toNonemptyCompacts
  image_eq' := by
    have hfun : ⇑(f ^ k) = (⇑f)^[k] := funext (homeomorph_pow_eq_iterate f k)
    rw [hfun]
    exact Y.image_iterate_eq k

/-- Coercion of `Y.iteratePow k` to `Set X` equals `(Y : Set X)`. -/
@[simp]
lemma coe_iteratePow (k : ℕ) (Y : SubsystemSpace f) :
    ((Y.iteratePow k : SubsystemSpace (f ^ k)) : Set X) = (Y : Set X) :=
  rfl

/-- `SubsystemSpace.iteratePow k` is continuous. -/
@[fun_prop]
theorem continuous_iteratePow (k : ℕ) : Continuous (iteratePow (f := f) k) :=
  isEmbedding_toNonemptyCompacts.continuous_iff.mpr continuous_toNonemptyCompacts

end SubsystemSpace

end SubsystemSpaceDefs

section SubsystemSpaceMetric

variable {X : Type*}

/-- Uniform structure on `SubsystemSpace f` induced from `NonemptyCompacts X`. -/
instance SubsystemSpace.instUniformSpace [UniformSpace X] {f : X ≃ₜ X} :
    UniformSpace (SubsystemSpace f) :=
  UniformSpace.comap SubsystemSpace.toNonemptyCompacts inferInstance

/-- The Hausdorff metric on `SubsystemSpace f`, induced from `NonemptyCompacts X`. -/
noncomputable instance SubsystemSpace.instMetricSpace [MetricSpace X] {f : X ≃ₜ X} :
    MetricSpace (SubsystemSpace f) :=
  MetricSpace.induced SubsystemSpace.toNonemptyCompacts
    SubsystemSpace.toNonemptyCompacts_injective inferInstance

namespace SubsystemSpace

variable [MetricSpace X] {f : X ≃ₜ X}

/-- `toNonemptyCompacts : SubsystemSpace f → NonemptyCompacts X` is an isometry. -/
theorem isometry_toNonemptyCompacts : Isometry (toNonemptyCompacts (f := f)) :=
  fun _ _ ↦ rfl

/-- The distance between two subsystems is the Hausdorff distance between their carriers. -/
theorem dist_eq {Y₁ Y₂ : SubsystemSpace f} :
    dist Y₁ Y₂ = Metric.hausdorffDist (Y₁ : Set X) (Y₂ : Set X) :=
  rfl

/-- `SubsystemSpace f` is a complete metric space whenever `X` is complete. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (SubsystemSpace f) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (fun n ↦ (u n).toNonemptyCompacts) :=
    isometry_toNonemptyCompacts.uniformContinuous.comp_cauchySeq hu
  obtain ⟨K, hK⟩ := cauchySeq_tendsto_of_complete hu'
  have hK_mem : K ∈ Set.range (toNonemptyCompacts (f := f)) :=
    isClosedEmbedding_toNonemptyCompacts.isClosed_range.mem_of_tendsto hK
      (Eventually.of_forall fun n ↦ ⟨u n, rfl⟩)
  rcases hK_mem with ⟨Y, rfl⟩
  exact ⟨Y, isEmbedding_toNonemptyCompacts.tendsto_nhds_iff.mpr hK⟩

/-- `SubsystemSpace.iteratePow k` is an isometry for the Hausdorff metric. -/
theorem isometry_iteratePow (k : ℕ) : Isometry (iteratePow (f := f) k) :=
  fun _ _ ↦ rfl

end SubsystemSpace

end SubsystemSpaceMetric

section SubsystemSpaceFactor

namespace SubsystemSpace

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {f : X ≃ₜ X} {g : Z ≃ₜ Z}

/-- Pushforward of a subsystem `Y : SubsystemSpace f` along a continuous semiconjugacy `π : X → Z`
with `π ∘ f = g ∘ π`. -/
def map {π : X → Z} (hπ : Continuous π) (hsemi : Semiconj π f g) (Y : SubsystemSpace f) :
    SubsystemSpace g where
  toNonemptyCompacts := Y.toNonemptyCompacts.map π hπ
  image_eq' := by
    change g '' (π '' (Y : Set X)) = π '' (Y : Set X)
    rw [← Set.image_comp, ← hsemi.comp_eq, Set.image_comp, Y.image_eq]

/-- Definitional expansion of `SubsystemSpace.map`. -/
lemma map_def {π : X → Z} (hπ : Continuous π) (hsemi : Semiconj π f g) (Y : SubsystemSpace f) :
    (SubsystemSpace.map hπ hsemi Y : Set Z) = π '' (Y : Set X) :=
  rfl

/-- Coercion of `SubsystemSpace.map hπ hsemi Y` to `Set Z` is `π '' Y`. -/
@[simp, norm_cast]
lemma coe_map {π : X → Z} (hπ : Continuous π) (hsemi : Semiconj π f g) (Y : SubsystemSpace f) :
    ((SubsystemSpace.map hπ hsemi Y : SubsystemSpace g) : Set Z) = π '' (Y : Set X) :=
  rfl

/-- `SubsystemSpace.map` is continuous for the Vietoris / Hausdorff topology. -/
@[fun_prop]
theorem continuous_map {π : X → Z} (hπ : Continuous π) (hsemi : Semiconj π f g) :
    Continuous (SubsystemSpace.map hπ hsemi) :=
  isEmbedding_toNonemptyCompacts.continuous_iff.mpr <|
    hπ.nonemptyCompacts_map.comp continuous_toNonemptyCompacts

/-- Pullback of a subsystem `W : SubsystemSpace g` along a surjective continuous semiconjugacy
`π : X → Z` from a compact space `X` to a Hausdorff space `Z`. -/
def preimage [CompactSpace X] [T2Space Z] {π : X → Z} (hπ : Continuous π)
    (hπ_surj : Surjective π) (hsemi : Semiconj π f g) (W : SubsystemSpace g) :
    SubsystemSpace f where
  carrier := π ⁻¹' (W : Set Z)
  isCompact' := (W.isClosed.preimage hπ).isCompact
  nonempty' := by
    rcases W.nonempty with ⟨z, hz⟩
    rcases hπ_surj z with ⟨x, rfl⟩
    exact ⟨x, hz⟩
  image_eq' := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change π (f y) ∈ (W : Set Z)
      rw [hsemi.eq y]
      exact W.mapsTo hy
    · intro hx
      refine ⟨f.symm x, ?_, f.apply_symm_apply x⟩
      change π (f.symm x) ∈ (W : Set Z)
      have hgx : g (π (f.symm x)) ∈ (W : Set Z) := by
        rw [← hsemi.eq (f.symm x), f.apply_symm_apply]
        exact hx
      have hgx' : g (π (f.symm x)) ∈ g '' (W : Set Z) := W.image_eq.symm ▸ hgx
      rcases hgx' with ⟨w, hw, hgw⟩
      exact g.injective hgw ▸ hw

/-- Coercion of `SubsystemSpace.preimage` to `Set X` is `π ⁻¹' W`. -/
@[simp, norm_cast]
lemma coe_preimage [CompactSpace X] [T2Space Z] {π : X → Z} (hπ : Continuous π)
    (hπ_surj : Surjective π) (hsemi : Semiconj π f g) (W : SubsystemSpace g) :
    ((SubsystemSpace.preimage hπ hπ_surj hsemi W : SubsystemSpace f) : Set X) =
      π ⁻¹' (W : Set Z) :=
  rfl

/-- Applying `SubsystemSpace.map` to `SubsystemSpace.preimage` recovers the original subsystem. -/
@[simp]
theorem map_preimage [CompactSpace X] [T2Space Z] {π : X → Z} (hπ : Continuous π)
    (hπ_surj : Surjective π) (hsemi : Semiconj π f g) (W : SubsystemSpace g) :
    SubsystemSpace.map hπ hsemi (SubsystemSpace.preimage hπ hπ_surj hsemi W) = W :=
  ext (Set.image_preimage_eq (W : Set Z) hπ_surj)

/-- A surjective continuous semiconjugacy `π : X → Z` between compact Hausdorff dynamical systems
induces a surjective map `SubsystemSpace f → SubsystemSpace g`. -/
theorem surjective_map_of_surjective [CompactSpace X] [T2Space Z] {π : X → Z} (hπ : Continuous π)
    (hπ_surj : Surjective π) (hsemi : Semiconj π f g) :
    Surjective (SubsystemSpace.map hπ hsemi) := fun W ↦
  ⟨SubsystemSpace.preimage hπ hπ_surj hsemi W, map_preimage hπ hπ_surj hsemi W⟩

end SubsystemSpace

end SubsystemSpaceFactor

/-! ### 2. Total transitivity and topological weak mixing -/

section TotalTransitivityAndWeakMixing

variable {X : Type*} [TopologicalSpace X]

/-- A discrete dynamical system `f : X → X` is totally transitive if every positive iterate `f^[n]`
(`0 < n`) is topologically transitive. -/
def IsTotallyTransitive (f : X → X) : Prop :=
  ∀ n : ℕ, 0 < n → IsTopologicallyTransitive (f^[n])

/-- Definitional unfolding of `Dynamics.IsTotallyTransitive`. -/
lemma isTotallyTransitive_def (f : X → X) :
    IsTotallyTransitive f = (∀ n : ℕ, 0 < n → IsTopologicallyTransitive (f^[n])) :=
  rfl

/-- Logical characterization of `Dynamics.IsTotallyTransitive`. -/
@[simp, grind =]
lemma isTotallyTransitive_iff {f : X → X} :
    IsTotallyTransitive f ↔ ∀ n : ℕ, 0 < n → IsTopologicallyTransitive (f^[n]) :=
  Iff.rfl

/-- Every totally transitive map is topologically transitive. -/
theorem IsTotallyTransitive.isTopologicallyTransitive {f : X → X} (hf : IsTotallyTransitive f) :
    IsTopologicallyTransitive f := by
  simpa only [Function.iterate_one] using hf 1 Nat.zero_lt_one

/-- A discrete dynamical system `f : X → X` is topologically weakly mixing if its Cartesian square
`Prod.map f f : X × X → X × X` is topologically transitive. -/
def IsTopologicallyWeaklyMixing (f : X → X) : Prop :=
  IsTopologicallyTransitive (Prod.map f f)

/-- Definitional unfolding of `Dynamics.IsTopologicallyWeaklyMixing`. -/
lemma isTopologicallyWeaklyMixing_def (f : X → X) :
    IsTopologicallyWeaklyMixing f = IsTopologicallyTransitive (Prod.map f f) :=
  rfl

/-- Logical characterization of `Dynamics.IsTopologicallyWeaklyMixing`. -/
@[simp, grind =]
lemma isTopologicallyWeaklyMixing_iff {f : X → X} :
    IsTopologicallyWeaklyMixing f ↔ IsTopologicallyTransitive (Prod.map f f) :=
  Iff.rfl

omit [TopologicalSpace X] in
private lemma prodMap_iterate_self (f : X → X) (n : ℕ) :
    (Prod.map f f)^[n] = Prod.map (f^[n]) (f^[n]) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ', ih, iterate_succ', Prod.map_comp_map]

/-- Every topologically weakly mixing map is topologically transitive. -/
theorem IsTopologicallyWeaklyMixing.isTopologicallyTransitive {f : X → X}
    (hf : IsTopologicallyWeaklyMixing f) : IsTopologicallyTransitive f := by
  intro U V hU hUne hV hVne
  obtain ⟨n, ⟨⟨x, y⟩, ⟨⟨a, b⟩, ⟨ha, _⟩, hab⟩, hxV, _⟩⟩ :=
    hf (U ×ˢ U) (V ×ˢ V) (hU.prod hU) (hUne.prod hUne) (hV.prod hV) (hVne.prod hVne)
  rw [prodMap_iterate_self, Prod.map_apply, Prod.mk.injEq] at hab
  exact ⟨n, x, ⟨a, ha, hab.1⟩, hxV⟩

/-- Every topologically mixing map is totally transitive. -/
theorem IsTopologicallyMixing.isTotallyTransitive {f : X → X} (hf : IsTopologicallyMixing f) :
    IsTotallyTransitive f := by
  intro k hk U V hU hUne hV hVne
  obtain ⟨N, hN⟩ := hf U V hU hUne hV hVne
  refine ⟨N, ?_⟩
  rw [← Function.iterate_mul]
  exact hN (k * N) (Nat.le_mul_of_pos_left N hk)

/-- Every topologically mixing map is topologically weakly mixing. -/
theorem IsTopologicallyMixing.isTopologicallyWeaklyMixing {f : X → X}
    (hf : IsTopologicallyMixing f) : IsTopologicallyWeaklyMixing f := by
  intro W₁ W₂ hW₁ hW₁ne hW₂ hW₂ne
  rcases hW₁ne with ⟨⟨x₁, y₁⟩, hxy₁⟩
  rcases hW₂ne with ⟨⟨x₂, y₂⟩, hxy₂⟩
  obtain ⟨U₁, V₁, hU₁, hV₁, hx₁, hy₁, hsub₁⟩ := isOpen_prod_iff.mp hW₁ x₁ y₁ hxy₁
  obtain ⟨U₂, V₂, hU₂, hV₂, hx₂, hy₂, hsub₂⟩ := isOpen_prod_iff.mp hW₂ x₂ y₂ hxy₂
  obtain ⟨N₁, hN₁⟩ := hf U₁ U₂ hU₁ ⟨x₁, hx₁⟩ hU₂ ⟨x₂, hx₂⟩
  obtain ⟨N₂, hN₂⟩ := hf V₁ V₂ hV₁ ⟨y₁, hy₁⟩ hV₂ ⟨y₂, hy₂⟩
  let N := max N₁ N₂
  obtain ⟨a₂, ⟨a₁, ha₁, ha_eq⟩, ha₂⟩ := hN₁ N (le_max_left _ _)
  obtain ⟨b₂, ⟨b₁, hb₁, hb_eq⟩, hb₂⟩ := hN₂ N (le_max_right _ _)
  refine ⟨N, (a₂, b₂), ?_, hsub₂ ⟨ha₂, hb₂⟩⟩
  refine ⟨(a₁, b₁), hsub₁ ⟨ha₁, hb₁⟩, ?_⟩
  rw [prodMap_iterate_self, Prod.map_apply, ha_eq, hb_eq]

private lemma isTopologicallyMixing_oneSidedShift_bool :
    IsTopologicallyMixing (oneSidedShift (A := Bool)) := by
  intro U V hU ⟨u, hu⟩ hV ⟨v, hv⟩
  obtain ⟨sU, tU, htU, hsubU⟩ := isOpen_pi_iff.mp hU u hu
  obtain ⟨sV, tV, htV, hsubV⟩ := isOpen_pi_iff.mp hV v hv
  let N := sU.sup id + 1
  refine ⟨N, fun n hn ↦ ?_⟩
  let w : ℕ → Bool := fun k ↦ if k < n then u k else v (k - n)
  have hwU : w ∈ U := hsubU fun i hi ↦ by
    have hin : i < n := lt_of_le_of_lt (Finset.le_sup (f := id) hi)
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hn)
    have hwi : w i = u i := by simp [w, hin]
    rw [hwi]
    exact (htU i hi).2
  have hwV : (oneSidedShift (A := Bool))^[n] w ∈ V := hsubV fun j hj ↦ by
    have hiter : ∀ (m k : ℕ) (x : ℕ → Bool), (oneSidedShift (A := Bool))^[m] x k = x (k + m) := by
      intro m
      induction m with
      | zero => intro k x; simp
      | succ m ih =>
        intro k x
        rw [Function.iterate_succ_apply', oneSidedShift_apply, ih, add_assoc, add_comm 1 m]
    have hval : (oneSidedShift (A := Bool))^[n] w j = v j := by
      rw [hiter]
      have hnot : ¬ j + n < n := by omega
      simp [w, hnot]
    rw [hval]
    exact (htV j hj).2
  exact ⟨(oneSidedShift (A := Bool))^[n] w, ⟨w, hwU, rfl⟩, hwV⟩

/-- Nontrivial positive witness for `Dynamics.IsTotallyTransitive` and
`Dynamics.IsTopologicallyWeaklyMixing`: the one-sided full shift on `ℕ → Bool`. -/
theorem exists_nontrivial_isTotallyTransitive_and_isTopologicallyWeaklyMixing :
    Nontrivial (ℕ → Bool) ∧ IsTotallyTransitive (oneSidedShift (A := Bool)) ∧
      IsTopologicallyWeaklyMixing (oneSidedShift (A := Bool)) :=
  ⟨inferInstance, isTopologicallyMixing_oneSidedShift_bool.isTotallyTransitive,
    isTopologicallyMixing_oneSidedShift_bool.isTopologicallyWeaklyMixing⟩

/-- Nontrivial separation witness: `Bool.not` on `Bool` is topologically transitive, yet fails both
`Dynamics.IsTotallyTransitive` and `Dynamics.IsTopologicallyWeaklyMixing`. -/
theorem exists_nontrivial_isTopologicallyTransitive_and_not_isTotallyTransitive :
    Nontrivial Bool ∧ IsTopologicallyTransitive Bool.not ∧
      ¬ IsTotallyTransitive Bool.not ∧ ¬ IsTopologicallyWeaklyMixing Bool.not := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro U V _ ⟨u, hu⟩ _ ⟨v, hv⟩
    by_cases huv : u = v
    · exact ⟨0, v, ⟨u, hu, huv⟩, hv⟩
    · refine ⟨1, v, ⟨u, hu, ?_⟩, hv⟩
      cases u <;> cases v <;> simp_all
  · intro htot
    have h2 : IsTopologicallyTransitive (Bool.not^[2]) := htot 2 (by omega)
    obtain ⟨n, _, ⟨a, ha, h_eq⟩, hb⟩ :=
      h2 {true} {false} (isOpen_discrete _) ⟨true, rfl⟩ (isOpen_discrete _) ⟨false, rfl⟩
    have hiter2 : Bool.not^[2] = id := funext fun b ↦ by cases b <;> rfl
    rw [hiter2, Function.iterate_id] at h_eq
    simp only [mem_singleton_iff, id_eq] at ha hb h_eq
    subst ha
    exact Bool.noConfusion (h_eq.trans hb)
  · intro hwm
    obtain ⟨n, ⟨x, y⟩, ⟨⟨a, b⟩, hab, heq⟩, hxy⟩ :=
      hwm {(true, true)} {(true, false)} (isOpen_discrete _) ⟨(true, true), rfl⟩
        (isOpen_discrete _) ⟨(true, false), rfl⟩
    rw [prodMap_iterate_self, Prod.map_apply] at heq
    simp only [mem_singleton_iff, Prod.mk.injEq] at hab hxy heq
    rw [hab.1, hab.2] at heq
    exact Bool.noConfusion (hxy.1.symm.trans (heq.1.symm.trans (heq.2.trans hxy.2)))

end TotalTransitivityAndWeakMixing

/-! ### 3. Exact transitivity bridges for homeomorphisms -/

section TransitivityBridges

/-- For any self-homeomorphism `f : Y ≃ₜ Y` of a Hausdorff space `Y`, topological transitivity is
equivalent to hitting every nonempty open target set from every nonempty open source set at a
strictly positive iterate `n > 0`. -/
theorem isTopologicallyTransitive_iff_exists_pos {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f : Y ≃ₜ Y} :
    IsTopologicallyTransitive f ↔
      ∀ U V : Set Y, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, 0 < n ∧ ((⇑f)^[n] '' U ∩ V).Nonempty := by
  refine ⟨fun htr U V hU hUne hV hVne ↦ ?_,
    fun h U V hU hUne hV hVne ↦ let ⟨n, _, hn⟩ := h U V hU hUne hV hVne; ⟨n, hn⟩⟩
  by_cases hsub : Subsingleton Y
  · rcases hUne with ⟨u, hu⟩
    rcases hVne with ⟨v, hv⟩
    exact ⟨1, Nat.zero_lt_one, v, ⟨u, hu, Subsingleton.elim _ _⟩, hv⟩
  · rw [not_subsingleton_iff_nontrivial] at hsub
    rcases hUne with ⟨u, hu⟩
    rcases hVne with ⟨v, hv⟩
    by_cases huv : u = v
    · subst huv
      obtain ⟨w, hwu⟩ := exists_ne u
      obtain ⟨W₁', W₂, hW₁', hW₂, huW₁', hwW₂, hdisj⟩ := t2_separation hwu.symm
      let W₁ : Set Y := U ∩ V ∩ W₁'
      have hW₁_open : IsOpen W₁ := (hU.inter hV).inter hW₁'
      have hW₁_ne : W₁.Nonempty := ⟨u, ⟨hu, hv⟩, huW₁'⟩
      have hdisj₁₂ : Disjoint W₁ W₂ := hdisj.mono_left inter_subset_right
      obtain ⟨m, z, ⟨y, hyW₁, hfy⟩, hzW₂⟩ := htr W₁ W₂ hW₁_open hW₁_ne hW₂ ⟨w, hwW₂⟩
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
        subst hm_eq
        exact hdisj₁₂.le_bot ⟨hfy ▸ hyW₁, hzW₂⟩
      let W₃ : Set Y := (⇑f)^[m] '' W₁ ∩ W₂
      have hfm_open : IsOpen ((⇑f)^[m] '' W₁) := by
        have hfun : (⇑f)^[m] = ⇑(f ^ m) := funext fun x ↦ (homeomorph_pow_eq_iterate f m x).symm
        rw [hfun]
        exact (f ^ m).isOpenMap W₁ hW₁_open
      obtain ⟨k, q, ⟨p, ⟨⟨a, haW₁, hfa⟩, _⟩, hfp⟩, hqW₁⟩ :=
        htr W₃ W₁ (hfm_open.inter hW₂) ⟨z, ⟨y, hyW₁, hfy⟩, hzW₂⟩ hW₁_open hW₁_ne
      refine ⟨k + m, Nat.add_pos_right k hm_pos, q, ⟨a, haW₁.1.1, ?_⟩, hqW₁.1.2⟩
      rw [Function.iterate_add_apply, hfa, hfp]
    · obtain ⟨U₁, V₁, hU₁, hV₁, huU₁, hvV₁, hdisj⟩ := t2_separation huv
      let U' := U ∩ U₁
      let V' := V ∩ V₁
      have hdisj' : Disjoint U' V' := hdisj.mono inter_subset_right inter_subset_right
      obtain ⟨n, y, ⟨x, hxU', hfx⟩, hyV'⟩ :=
        htr U' V' (hU.inter hU₁) ⟨u, hu, huU₁⟩ (hV.inter hV₁) ⟨v, hv, hvV₁⟩
      have hn_pos : 0 < n := by
        by_contra hn0
        have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
        subst hn_eq
        exact hdisj'.le_bot ⟨hfx ▸ hxU', hyV'⟩
      exact ⟨n, hn_pos, y, ⟨x, hxU'.1, hfx⟩, hyV'.1⟩

private lemma exists_ge_iterate_mem_of_isTransitivePoint {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] {f : Y ≃ₜ Y} {x₀ : Y} (hx₀ : IsTransitivePoint (⇑f) x₀)
    {V : Set Y} (hV : IsOpen V) (hVne : V.Nonempty) (N : ℕ) :
    ∃ n ≥ N, (⇑f)^[n] x₀ ∈ V := by
  let S : Set Y := (fun k : ℕ ↦ (⇑f)^[k] x₀) '' {k : ℕ | k < N}
  have hS_fin : S.Finite := (Set.finite_lt_nat N).image _
  have hS_cl : IsClosed S := hS_fin.isClosed
  by_cases hdiff : (V \ S).Nonempty
  · obtain ⟨_, ⟨hnV, hnS⟩, ⟨n, rfl⟩⟩ := hx₀.inter_open_nonempty (V \ S) (hV.sdiff hS_cl) hdiff
    refine ⟨n, ?_, hnV⟩
    by_contra hlt
    exact hnS ⟨n, Nat.lt_of_not_ge hlt, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hdiff
    have hV_fin : V.Finite := hS_fin.subset hdiff
    rcases hVne with ⟨v, hv⟩
    have hv_open : IsOpen ({v} : Set Y) := by
      have hcl : IsClosed (V \ {v}) := (hV_fin.subset sdiff_subset).isClosed
      have heq : ({v} : Set Y) = V \ (V \ {v}) := by
        ext z
        simp only [mem_singleton_iff, Set.mem_sdiff, not_and, not_not]
        exact ⟨fun h ↦ h.symm ▸ ⟨hv, fun _ ↦ rfl⟩, fun h ↦ h.2 h.1⟩
      rw [heq]
      exact hV.sdiff hcl
    obtain ⟨_, hmv, ⟨m, rfl⟩⟩ := hx₀.inter_open_nonempty {v} hv_open ⟨v, rfl⟩
    rw [mem_singleton_iff] at hmv
    dsimp only at hmv
    have hpre_open : IsOpen (⇑(f ^ (m + 1 : ℤ)) ⁻¹' {v}) :=
      hv_open.preimage (f ^ (m + 1 : ℤ)).continuous
    have hsymm_mem : f.symm x₀ ∈ ⇑(f ^ (m + 1 : ℤ)) ⁻¹' {v} := by
      rw [mem_preimage, mem_singleton_iff, zpow_add, zpow_one, Homeomorph.mul_apply,
        f.apply_symm_apply, homeomorph_zpow_natCast_eq_iterate, hmv]
    obtain ⟨_, hk_mem, ⟨k, rfl⟩⟩ :=
      hx₀.inter_open_nonempty _ hpre_open ⟨f.symm x₀, hsymm_mem⟩
    rw [mem_preimage, mem_singleton_iff] at hk_mem
    dsimp only at hk_mem
    have hfk_eq : (⇑f)^[k] x₀ = f.symm x₀ :=
      (f ^ (m + 1 : ℤ)).injective (hk_mem.trans hsymm_mem.symm)
    have hper : (⇑f)^[k + 1] x₀ = x₀ := by
      rw [Function.iterate_succ_apply', hfk_eq, f.apply_symm_apply]
    have hmul : ∀ j : ℕ, (⇑f)^[j * (k + 1)] x₀ = x₀ := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hper]
    refine ⟨m + N * (k + 1), by nlinarith, ?_⟩
    rw [Function.iterate_add_apply, hmul N, hmv]
    exact hv

/-- For a homeomorphism `f : Y ≃ₜ Y` on a `T1Space Y`, point transitivity implies topological
transitivity. -/
theorem IsPointTransitive.isTopologicallyTransitive_of_homeomorph {Y : Type*}
    [TopologicalSpace Y] [T1Space Y] {f : Y ≃ₜ Y} (hpt : IsPointTransitive (⇑f)) :
    IsTopologicallyTransitive (⇑f) := by
  rcases hpt with ⟨x₀, hx₀⟩
  intro U V hU hUne hV hVne
  obtain ⟨_, hn₁, ⟨n₁, rfl⟩⟩ := hx₀.inter_open_nonempty U hU hUne
  obtain ⟨n₂, hn₂_ge, hn₂⟩ := exists_ge_iterate_mem_of_isTransitivePoint hx₀ hV hVne n₁
  refine ⟨n₂ - n₁, (⇑f)^[n₂] x₀, ⟨(⇑f)^[n₁] x₀, hn₁, ?_⟩, hn₂⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hn₂_ge]

private lemma dense_setOf_isTransitivePoint_of_isTopologicallyTransitive {Y : Type*}
    [TopologicalSpace Y] [SecondCountableTopology Y] [BaireSpace Y]
    {g : Y → Y} (hg_cont : Continuous g) (hg_tr : IsTopologicallyTransitive g) :
    IsGδ {x : Y | IsTransitivePoint g x} ∧ Dense {x : Y | IsTransitivePoint g x} := by
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis Y
  let B' : Set (Set Y) := {U ∈ B | U.Nonempty}
  have hB'_count : B'.Countable := hB_count.mono fun _ h ↦ h.1
  have heq : {x : Y | IsTransitivePoint g x} = ⋂ U ∈ B', ⋃ n : ℕ, g^[n] ⁻¹' U := by
    ext x
    simp only [Set.mem_ofPred_eq, isTransitivePoint_iff, mem_iInter, mem_iUnion, mem_preimage, B']
    constructor
    · intro hdense U ⟨hUB, hUne⟩
      obtain ⟨_, hnU, ⟨n, rfl⟩⟩ := hdense.inter_open_nonempty U (hB_basis.isOpen hUB) hUne
      exact ⟨n, hnU⟩
    · intro h
      refine dense_iff_inter_open.mpr fun W hW ⟨w, hw⟩ ↦ ?_
      obtain ⟨U, hUB, hwU, hUW⟩ := hB_basis.isOpen_iff.mp hW w hw
      obtain ⟨n, hnU⟩ := h U ⟨hUB, w, hwU⟩
      exact ⟨g^[n] x, hUW hnU, n, rfl⟩
  have hopen : ∀ U ∈ B', IsOpen (⋃ n : ℕ, g^[n] ⁻¹' U) := fun U hU ↦
    isOpen_iUnion fun n ↦ (hB_basis.isOpen hU.1).preimage (hg_cont.iterate n)
  have hdense : ∀ U ∈ B', Dense (⋃ n : ℕ, g^[n] ⁻¹' U) := fun U hU ↦ by
    refine dense_iff_inter_open.mpr fun V hV hVne ↦ ?_
    obtain ⟨n, y, ⟨x, hxV, hgx⟩, hyU⟩ := hg_tr V U hV hVne (hB_basis.isOpen hU.1) hU.2
    exact ⟨x, hxV, mem_iUnion.mpr ⟨n, by rwa [mem_preimage, hgx]⟩⟩
  rw [heq]
  exact ⟨.biInter hB'_count fun U hU ↦ (hopen U hU).isGδ,
    dense_biInter_of_isOpen hopen hB'_count hdense⟩

/-- **Birkhoff transitivity theorem**: for a homeomorphism `f : Y ≃ₜ Y` of a nonempty
second-countable Baire `T1Space` (in particular, any nonempty compact metric space), topological
transitivity is equivalent to point transitivity. -/
theorem isTopologicallyTransitive_iff_isPointTransitive {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] [SecondCountableTopology Y] [BaireSpace Y] [Nonempty Y] {f : Y ≃ₜ Y} :
    IsTopologicallyTransitive (⇑f) ↔ IsPointTransitive (⇑f) := by
  refine ⟨fun htr ↦ ?_, IsPointTransitive.isTopologicallyTransitive_of_homeomorph⟩
  have hdense := (dense_setOf_isTransitivePoint_of_isTopologicallyTransitive f.continuous htr).2
  exact hdense.nonempty

/-- For a totally transitive continuous map `f : Y → Y` on a second-countable Baire space `Y`, the
set of points that are transitive for every positive iterate `f^[n]` (`0 < n`) is a dense $G_\delta$
set. -/
theorem isGδ_and_dense_setOf_forall_pos_isTransitivePoint {Y : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] [BaireSpace Y] {f : Y → Y} (hf_cont : Continuous f)
    (hf_tot : IsTotallyTransitive f) :
    IsGδ {x : Y | ∀ n : ℕ, 0 < n → IsTransitivePoint (f^[n]) x} ∧
      Dense {x : Y | ∀ n : ℕ, 0 < n → IsTransitivePoint (f^[n]) x} := by
  have heq : {x : Y | ∀ n : ℕ, 0 < n → IsTransitivePoint (f^[n]) x} =
      ⋂ k : ℕ, {x : Y | IsTransitivePoint (f^[k + 1]) x} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_iInter]
    exact ⟨fun h k ↦ h (k + 1) (Nat.succ_pos k),
      fun h n hn ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; exact h k⟩
  have hstep : ∀ k : ℕ,
      IsGδ {x : Y | IsTransitivePoint (f^[k + 1]) x} ∧
        Dense {x : Y | IsTransitivePoint (f^[k + 1]) x} := fun k ↦
    dense_setOf_isTransitivePoint_of_isTopologicallyTransitive
      (hf_cont.iterate (k + 1)) (hf_tot (k + 1) (Nat.succ_pos k))
  rw [heq]
  exact ⟨.iInter fun k ↦ (hstep k).1,
    dense_iInter_of_Gδ (fun k ↦ (hstep k).1) (fun k ↦ (hstep k).2)⟩

/-- On a nonempty second-countable Baire `T1Space` (in particular, any nonempty compact metric
space), a homeomorphism `f : Y ≃ₜ Y` is totally transitive if and only if there exists a point
whose forward orbit under every positive iterate `f^[n]` (`0 < n`) is dense in `Y`. -/
theorem isTotallyTransitive_iff_exists_totallyTransitivePoint {Y : Type*} [TopologicalSpace Y]
    [T1Space Y] [SecondCountableTopology Y] [BaireSpace Y] [Nonempty Y] {f : Y ≃ₜ Y} :
    IsTotallyTransitive (⇑f) ↔ ∃ x : Y, ∀ n : ℕ, 0 < n → IsTransitivePoint ((⇑f)^[n]) x := by
  constructor
  · intro htot
    exact (isGδ_and_dense_setOf_forall_pos_isTransitivePoint f.continuous htot).2.nonempty
  · rintro ⟨x, hx⟩ n hn
    have hfun : (⇑f)^[n] = ⇑(f ^ n) := funext fun y ↦ (homeomorph_pow_eq_iterate f n y).symm
    rw [hfun]
    exact IsPointTransitive.isTopologicallyTransitive_of_homeomorph
      ⟨x, by simpa only [hfun] using hx n hn⟩

end TransitivityBridges

/-! ### 4. Canonical dynamical loci in `SubsystemSpace f` -/

section CanonicalSubsystems

variable {X : Type*} [TopologicalSpace X]

/-- The set `T(X, f)` of topologically transitive subsystems of `(X, f)`. -/
def transitiveSubsystems (f : X ≃ₜ X) : Set (SubsystemSpace f) :=
  {Y : SubsystemSpace f | IsTopologicallyTransitive (⇑Y.restrictHomeomorph)}

/-- Definitional unfolding of `Dynamics.transitiveSubsystems`. -/
lemma transitiveSubsystems_def (f : X ≃ₜ X) :
    transitiveSubsystems f =
      {Y : SubsystemSpace f | IsTopologicallyTransitive (⇑Y.restrictHomeomorph)} :=
  rfl

/-- Membership characterization for `Dynamics.transitiveSubsystems`. -/
@[simp, grind =]
lemma mem_transitiveSubsystems_iff {f : X ≃ₜ X} {Y : SubsystemSpace f} :
    Y ∈ transitiveSubsystems f ↔ IsTopologicallyTransitive (⇑Y.restrictHomeomorph) :=
  Iff.rfl

/-- The set of subsystems of `(X, f)` with infinite underlying set. -/
def infiniteSubsystems (f : X ≃ₜ X) : Set (SubsystemSpace f) :=
  {Y : SubsystemSpace f | (Y : Set X).Infinite}

/-- Definitional unfolding of `Dynamics.infiniteSubsystems`. -/
lemma infiniteSubsystems_def (f : X ≃ₜ X) :
    infiniteSubsystems f = {Y : SubsystemSpace f | (Y : Set X).Infinite} :=
  rfl

/-- Membership characterization for `Dynamics.infiniteSubsystems`. -/
@[simp, grind =]
lemma mem_infiniteSubsystems_iff {f : X ≃ₜ X} {Y : SubsystemSpace f} :
    Y ∈ infiniteSubsystems f ↔ (Y : Set X).Infinite :=
  Iff.rfl

/-- The set `S'(X, f)` of non-isolated points of `SubsystemSpace f`. -/
def nonIsolatedSubsystems (f : X ≃ₜ X) : Set (SubsystemSpace f) :=
  {Y : SubsystemSpace f | ¬ IsOpen ({Y} : Set (SubsystemSpace f))}

/-- Definitional unfolding of `Dynamics.nonIsolatedSubsystems`. -/
lemma nonIsolatedSubsystems_def (f : X ≃ₜ X) :
    nonIsolatedSubsystems f = {Y : SubsystemSpace f | ¬ IsOpen ({Y} : Set (SubsystemSpace f))} :=
  rfl

/-- Membership characterization for `Dynamics.nonIsolatedSubsystems`. -/
@[simp, grind =]
lemma mem_nonIsolatedSubsystems_iff {f : X ≃ₜ X} {Y : SubsystemSpace f} :
    Y ∈ nonIsolatedSubsystems f ↔ ¬ IsOpen ({Y} : Set (SubsystemSpace f)) :=
  Iff.rfl

/-- The set `T'(X, f)` of infinite topologically transitive subsystems of `(X, f)`. -/
def infiniteTransitiveSubsystems (f : X ≃ₜ X) : Set (SubsystemSpace f) :=
  transitiveSubsystems f ∩ infiniteSubsystems f

/-- Definitional unfolding of `Dynamics.infiniteTransitiveSubsystems`. -/
lemma infiniteTransitiveSubsystems_def (f : X ≃ₜ X) :
    infiniteTransitiveSubsystems f = transitiveSubsystems f ∩ infiniteSubsystems f :=
  rfl

/-- Membership characterization for `Dynamics.infiniteTransitiveSubsystems`. -/
@[simp, grind =]
lemma mem_infiniteTransitiveSubsystems_iff {f : X ≃ₜ X} {Y : SubsystemSpace f} :
    Y ∈ infiniteTransitiveSubsystems f ↔
      IsTopologicallyTransitive (⇑Y.restrictHomeomorph) ∧ (Y : Set X).Infinite :=
  Iff.rfl

/-- The set `TT(X, f)` of totally transitive subsystems of `(X, f)`. -/
def totallyTransitiveSubsystems (f : X ≃ₜ X) : Set (SubsystemSpace f) :=
  {Y : SubsystemSpace f | IsTotallyTransitive (⇑Y.restrictHomeomorph)}

/-- Definitional unfolding of `Dynamics.totallyTransitiveSubsystems`. -/
lemma totallyTransitiveSubsystems_def (f : X ≃ₜ X) :
    totallyTransitiveSubsystems f =
      {Y : SubsystemSpace f | IsTotallyTransitive (⇑Y.restrictHomeomorph)} :=
  rfl

/-- Membership characterization for `Dynamics.totallyTransitiveSubsystems`. -/
@[simp, grind =]
lemma mem_totallyTransitiveSubsystems_iff {f : X ≃ₜ X} {Y : SubsystemSpace f} :
    Y ∈ totallyTransitiveSubsystems f ↔ IsTotallyTransitive (⇑Y.restrictHomeomorph) :=
  Iff.rfl

/-- The set `TT'(X, f)` of infinite totally transitive subsystems of `(X, f)`. -/
def infiniteTotallyTransitiveSubsystems (f : X ≃ₜ X) : Set (SubsystemSpace f) :=
  totallyTransitiveSubsystems f ∩ infiniteSubsystems f

/-- Definitional unfolding of `Dynamics.infiniteTotallyTransitiveSubsystems`. -/
lemma infiniteTotallyTransitiveSubsystems_def (f : X ≃ₜ X) :
    infiniteTotallyTransitiveSubsystems f = totallyTransitiveSubsystems f ∩ infiniteSubsystems f :=
  rfl

/-- Membership characterization for `Dynamics.infiniteTotallyTransitiveSubsystems`. -/
@[simp, grind =]
lemma mem_infiniteTotallyTransitiveSubsystems_iff {f : X ≃ₜ X} {Y : SubsystemSpace f} :
    Y ∈ infiniteTotallyTransitiveSubsystems f ↔
      IsTotallyTransitive (⇑Y.restrictHomeomorph) ∧ (Y : Set X).Infinite :=
  Iff.rfl

/-- The set `M(X, f)` of minimal subsystems of `(X, f)`. -/
def minimalSubsystems (f : X ≃ₜ X) : Set (SubsystemSpace f) :=
  {Y : SubsystemSpace f | IsMinimalSubset (⇑f) (Y : Set X)}

/-- Definitional unfolding of `Dynamics.minimalSubsystems`. -/
lemma minimalSubsystems_def (f : X ≃ₜ X) :
    minimalSubsystems f = {Y : SubsystemSpace f | IsMinimalSubset (⇑f) (Y : Set X)} :=
  rfl

/-- Membership characterization for `Dynamics.minimalSubsystems`. -/
@[simp, grind =]
lemma mem_minimalSubsystems_iff {f : X ≃ₜ X} {Y : SubsystemSpace f} :
    Y ∈ minimalSubsystems f ↔ IsMinimalSubset (⇑f) (Y : Set X) :=
  Iff.rfl

/-- For a subsystem `Y` of a Hausdorff space `X`, `IsMinimalSubset f Y` holds if and only if
`IsMinimalSubset Y.restrictHomeomorph Set.univ` holds on the subtype `Y`. -/
theorem mem_minimalSubsystems_iff_isMinimalSubset_univ [T2Space X] {f : X ≃ₜ X}
    {Y : SubsystemSpace f} :
    Y ∈ minimalSubsystems f ↔ IsMinimalSubset (⇑Y.restrictHomeomorph) (Set.univ : Set Y) := by
  rw [mem_minimalSubsystems_iff, isMinimalSubset_iff, isMinimalSubset_iff]
  refine ⟨fun ⟨_, _, _, hmin⟩ ↦ ⟨univ_nonempty, isClosed_univ, mapsTo_univ _ _,
      fun K _ hKne hKcl hKinv ↦ ?_⟩,
    fun ⟨_, _, _, hmin⟩ ↦ ⟨Y.nonempty, Y.isClosed, Y.mapsTo, fun K hKY hKne hKcl hKinv ↦ ?_⟩⟩
  · have himg_sub : Subtype.val '' K ⊆ (Y : Set X) := Subtype.coe_image_subset (Y : Set X) K
    have himg_cl : IsClosed (Subtype.val '' K) :=
      Y.isClosed.isClosedEmbedding_subtypeVal.isClosedMap K hKcl
    have himg_inv : MapsTo (⇑f) (Subtype.val '' K) (Subtype.val '' K) := by
      rintro _ ⟨y, hyK, rfl⟩
      exact ⟨Y.restrictHomeomorph y, hKinv hyK, rfl⟩
    have heq := hmin (Subtype.val '' K) himg_sub (hKne.image _) himg_cl himg_inv
    ext y
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hy : y.val ∈ Subtype.val '' K := heq.symm ▸ y.property
    rcases hy with ⟨z, hzK, hzy⟩
    exact Subtype.ext hzy ▸ hzK
  · let K' : Set Y := Subtype.val ⁻¹' K
    have hK'ne : K'.Nonempty := by
      rcases hKne with ⟨x, hxK⟩
      exact ⟨⟨x, hKY hxK⟩, hxK⟩
    have hK'cl : IsClosed K' := hKcl.preimage continuous_subtypeVal
    have hK'inv : MapsTo (⇑Y.restrictHomeomorph) K' K' := fun y hy ↦ hKinv hy
    have heq := hmin K' (subset_univ K') hK'ne hK'cl hK'inv
    refine Subset.antisymm hKY fun x hxY ↦ ?_
    have hmem : (⟨x, hxY⟩ : Y) ∈ K' := heq.symm ▸ trivial
    exact hmem

/-- The set of totally disconnected subsystems of `(X, f)`. -/
def totallyDisconnectedSubsystems (f : X ≃ₜ X) : Set (SubsystemSpace f) :=
  {Y : SubsystemSpace f | IsTotallyDisconnected (Y : Set X)}

/-- Definitional unfolding of `Dynamics.totallyDisconnectedSubsystems`. -/
lemma totallyDisconnectedSubsystems_def (f : X ≃ₜ X) :
    totallyDisconnectedSubsystems f =
      {Y : SubsystemSpace f | IsTotallyDisconnected (Y : Set X)} :=
  rfl

/-- Membership characterization for `Dynamics.totallyDisconnectedSubsystems`. -/
@[simp, grind =]
lemma mem_totallyDisconnectedSubsystems_iff {f : X ≃ₜ X} {Y : SubsystemSpace f} :
    Y ∈ totallyDisconnectedSubsystems f ↔ IsTotallyDisconnected (Y : Set X) :=
  Iff.rfl

/-- A subsystem `Y` lies in `totallyDisconnectedSubsystems f` if and only if `Y` is a
`TotallyDisconnectedSpace`. -/
theorem mem_totallyDisconnectedSubsystems_iff_totallyDisconnectedSpace {f : X ≃ₜ X}
    {Y : SubsystemSpace f} :
    Y ∈ totallyDisconnectedSubsystems f ↔ TotallyDisconnectedSpace Y := by
  rw [mem_totallyDisconnectedSubsystems_iff]
  constructor
  · intro h
    refine ⟨fun t _ ht ↦ ?_⟩
    have hsub := h (Subtype.val '' t) (Subtype.coe_image_subset (Y : Set X) t)
      (ht.image Subtype.val continuous_subtypeVal.continuousOn)
    intro x hx y hy
    exact Subtype.ext (hsub (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))
  · intro h t htY ht
    let t' : Set Y := Subtype.val ⁻¹' t
    have himg : Subtype.val '' t' = t :=
      Set.ext fun x ↦ ⟨fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨⟨x, htY hx⟩, hx, rfl⟩⟩
    have ht'_pre : IsPreconnected t' :=
      Topology.IsInducing.subtypeVal.isPreconnected_image.mp (himg.symm ▸ ht)
    have ht'_sub : t'.Subsingleton := h.isTotallyDisconnected_univ t' (subset_univ _) ht'_pre
    intro x hx y hy
    exact congrArg Subtype.val (ht'_sub (x := ⟨x, htY hx⟩) hx (y := ⟨y, htY hy⟩) hy)

/-- The set of topologically weakly mixing subsystems of `(X, f)`. -/
def topologicallyWeaklyMixingSubsystems (f : X ≃ₜ X) : Set (SubsystemSpace f) :=
  {Y : SubsystemSpace f | IsTopologicallyWeaklyMixing (⇑Y.restrictHomeomorph)}

/-- Definitional unfolding of `Dynamics.topologicallyWeaklyMixingSubsystems`. -/
lemma topologicallyWeaklyMixingSubsystems_def (f : X ≃ₜ X) :
    topologicallyWeaklyMixingSubsystems f =
      {Y : SubsystemSpace f | IsTopologicallyWeaklyMixing (⇑Y.restrictHomeomorph)} :=
  rfl

/-- Membership characterization for `Dynamics.topologicallyWeaklyMixingSubsystems`. -/
@[simp, grind =]
lemma mem_topologicallyWeaklyMixingSubsystems_iff {f : X ≃ₜ X} {Y : SubsystemSpace f} :
    Y ∈ topologicallyWeaklyMixingSubsystems f ↔
      IsTopologicallyWeaklyMixing (⇑Y.restrictHomeomorph) :=
  Iff.rfl

end CanonicalSubsystems

section MeasureAndEntropySubsystems

/-- The set `UE(X, f)` of uniquely ergodic subsystems of `(X, f)` (for the subspace measurable
structure on each subsystem). -/
def uniquelyErgodicSubsystems {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (f : X ≃ₜ X) : Set (SubsystemSpace f) :=
  {Y : SubsystemSpace f | MeasureTheory.IsUniquelyErgodic (⇑Y.restrictHomeomorph)}

/-- Definitional unfolding of `Dynamics.uniquelyErgodicSubsystems`. -/
lemma uniquelyErgodicSubsystems_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (f : X ≃ₜ X) :
    uniquelyErgodicSubsystems f =
      {Y : SubsystemSpace f | MeasureTheory.IsUniquelyErgodic (⇑Y.restrictHomeomorph)} :=
  rfl

/-- Membership characterization for `Dynamics.uniquelyErgodicSubsystems`. -/
@[simp, grind =]
lemma mem_uniquelyErgodicSubsystems_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {f : X ≃ₜ X} {Y : SubsystemSpace f} :
    Y ∈ uniquelyErgodicSubsystems f ↔ MeasureTheory.IsUniquelyErgodic (⇑Y.restrictHomeomorph) :=
  Iff.rfl

/-- The set `WM(X, f)` of uniquely ergodic subsystems whose unique invariant probability measure is
weakly mixing. -/
def weaklyMixingMeasureSubsystems {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (f : X ≃ₜ X) : Set (SubsystemSpace f) :=
  {Y : SubsystemSpace f | ∃ hY : MeasureTheory.IsUniquelyErgodic (⇑Y.restrictHomeomorph),
    MeasureTheory.IsWeaklyMixing (⇑Y.restrictHomeomorph) hY.uniqueErgodicMeasure}

/-- Definitional unfolding of `Dynamics.weaklyMixingMeasureSubsystems`. -/
lemma weaklyMixingMeasureSubsystems_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (f : X ≃ₜ X) :
    weaklyMixingMeasureSubsystems f =
      {Y : SubsystemSpace f | ∃ hY : MeasureTheory.IsUniquelyErgodic (⇑Y.restrictHomeomorph),
        MeasureTheory.IsWeaklyMixing (⇑Y.restrictHomeomorph) hY.uniqueErgodicMeasure} :=
  rfl

/-- Membership characterization for `Dynamics.weaklyMixingMeasureSubsystems`. -/
@[simp, grind =]
lemma mem_weaklyMixingMeasureSubsystems_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {f : X ≃ₜ X} {Y : SubsystemSpace f} :
    Y ∈ weaklyMixingMeasureSubsystems f ↔
      ∃ hY : MeasureTheory.IsUniquelyErgodic (⇑Y.restrictHomeomorph),
        MeasureTheory.IsWeaklyMixing (⇑Y.restrictHomeomorph) hY.uniqueErgodicMeasure :=
  Iff.rfl

/-- Every subsystem in `weaklyMixingMeasureSubsystems f` is uniquely ergodic. -/
theorem weaklyMixingMeasureSubsystems_subset_uniquelyErgodicSubsystems {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] (f : X ≃ₜ X) :
    weaklyMixingMeasureSubsystems f ⊆ uniquelyErgodicSubsystems f :=
  fun _ ⟨hY, _⟩ ↦ hY

/-- The set `ZE(X, f)` of zero-entropy subsystems of `(X, f)`. -/
def zeroEntropySubsystems {X : Type*} [UniformSpace X] (f : X ≃ₜ X) : Set (SubsystemSpace f) :=
  {Y : SubsystemSpace f | coverEntropy (⇑f) (Y : Set X) = 0}

/-- Definitional unfolding of `Dynamics.zeroEntropySubsystems`. -/
lemma zeroEntropySubsystems_def {X : Type*} [UniformSpace X] (f : X ≃ₜ X) :
    zeroEntropySubsystems f = {Y : SubsystemSpace f | coverEntropy (⇑f) (Y : Set X) = 0} :=
  rfl

/-- Membership characterization for `Dynamics.zeroEntropySubsystems`. -/
@[simp, grind =]
lemma mem_zeroEntropySubsystems_iff {X : Type*} [UniformSpace X] {f : X ≃ₜ X}
    {Y : SubsystemSpace f} :
    Y ∈ zeroEntropySubsystems f ↔ coverEntropy (⇑f) (Y : Set X) = 0 :=
  Iff.rfl

/-- Nontrivial witness for `Dynamics.SubsystemSpace`: the identity homeomorphism on `Bool` admits
two distinct subsystems (`{true}` and `Set.univ`). -/
theorem exists_nontrivial_subsystemSpace :
    Nontrivial (SubsystemSpace (Homeomorph.refl Bool)) := by
  let Y₁ : SubsystemSpace (Homeomorph.refl Bool) :=
    ⟨⟨⟨{true}, isCompact_singleton⟩, singleton_nonempty true⟩, by simp⟩
  let Y₂ : SubsystemSpace (Homeomorph.refl Bool) := SubsystemSpace.top
  refine ⟨⟨Y₁, Y₂, fun h ↦ ?_⟩⟩
  have hmem : false ∈ (Y₁ : Set Bool) := h ▸ mem_univ false
  exact Bool.noConfusion hmem

end MeasureAndEntropySubsystems

end Dynamics
