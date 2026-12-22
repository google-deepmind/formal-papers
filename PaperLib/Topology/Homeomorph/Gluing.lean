module

public import Mathlib.Topology.Compactness.CompactlyCoherentSpace
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings
import TauCeti.Topology.Homeomorph.Extend

/-!
# Global Gluing and Piecewise Assembly of Homeomorphisms

This module develops global gluing and piecewise assembly constructions for homeomorphisms across
open covers, finite closed covers, pairs of closed embeddings, open embeddings outside closed
supports, and compact closed cores paired with exterior maps that tend to the cocompact filter at
infinity, bridging and extending `TauCeti.Topology.Homeomorph.Extend`,
`TauCeti.Topology.Homeomorph.Piecewise`, and
`TauCeti.Topology.ContinuousMap.GlueClosedEmbeddings`.

## Main declarations

* `Homeomorph.IsCompatibleCoverFamily`, `Homeomorph.isCompatibleCoverFamily_of_forward_of_mem_iff`:
  pairwise forward-and-backward cover compatibility and its exact-preimage criterion.
* `Homeomorph.IsSeamCompatible`, `Homeomorph.IsSeamCompatible.refl`,
  `Homeomorph.IsSeamCompatible.symm`, `Homeomorph.IsSeamCompatible.trans`: seam compatibility along
  covering closed embeddings.
* `Homeomorph.IsCompatibleCoverFamily.glueOpen`,
  `Homeomorph.IsCompatibleCoverFamily.eq_glueOpen_of_forall_apply_eq`,
  `Homeomorph.IsCompatibleCoverFamily.existsUnique_glueOpen`: open-cover gluing and uniqueness.
* `Homeomorph.IsCompatibleCoverFamily.glueClosed`,
  `Homeomorph.IsCompatibleCoverFamily.eq_glueClosed_of_forall_apply_eq`,
  `Homeomorph.IsCompatibleCoverFamily.existsUnique_glueClosed`,
  `Homeomorph.glueClosedUnion`: finite and binary closed-cover gluing and uniqueness.
* `Homeomorph.IsSeamCompatible.glue`, `Homeomorph.IsSeamCompatible.eq_glue_of_comp_eq`,
  `Homeomorph.IsSeamCompatible.existsUnique_glue`, `Homeomorph.IsSeamCompatible.glue_refl`,
  `Homeomorph.IsSeamCompatible.glue_symm`, `Homeomorph.IsSeamCompatible.glue_trans`: paired
  closed-embedding gluing, uniqueness, and functoriality.
* `Topology.IsOpenEmbedding.extendHomeomorph`,
  `Topology.IsOpenEmbedding.eq_extendHomeomorph_of_forall`,
  `Topology.IsOpenEmbedding.existsUnique_extendHomeomorph`,
  `Topology.IsOpenEmbedding.extendHomeomorph_refl`,
  `Topology.IsOpenEmbedding.extendHomeomorph_trans`,
  `Topology.IsOpenEmbedding.extendHomeomorph_symm`: canonical bundled open-embedding extension.
* `Homeomorph.ofBijOnCompactCompl`,
  `Homeomorph.exists_homeomorph_of_bijOn_isCompact_isClosed_compl`: cocompact proper piecewise
  homeomorphism gluing into compactly coherent Hausdorff targets.
* `Homeomorph.harmonicToNatSingletonHomeomorph`,
  `Homeomorph.isEmpty_harmonicToNatSingleton_homeomorph`,
  `Homeomorph.exists_not_isCompatibleCoverFamily_real`,
  `Homeomorph.doubleRealClosedGluingWitness`: countable closed-cover finiteness sharpness
  counterexample and nontrivial positive witness on `ℝ`.
-/

public section

noncomputable section

open Filter Function Set Topology

namespace Homeomorph

/-! ### 1. Compatible Homeomorphism Covers and Seam Compatibility -/

section CoverCompatibility

variable {ι : Sort*} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {A : ι → Set X} {B : ι → Set Y}

/-- An indexed family of subspace homeomorphisms `e : ∀ i, A i ≃ₜ B i` is pairwise
forward-and-backward compatible if forward evaluations agree in `Y` on every domain overlap
`A i ∩ A j` and inverse evaluations agree in `X` on every codomain overlap `B i ∩ B j`. -/
def IsCompatibleCoverFamily (e : ∀ i, A i ≃ₜ B i) : Prop :=
  (∀ i j (x : X) (hxi : x ∈ A i) (hxj : x ∈ A j),
    (e i ⟨x, hxi⟩ : Y) = (e j ⟨x, hxj⟩ : Y)) ∧
  (∀ i j (y : Y) (hyi : y ∈ B i) (hyj : y ∈ B j),
    ((e i).symm ⟨y, hyi⟩ : X) = ((e j).symm ⟨y, hyj⟩ : X))

/-- Equivalence unfolding `Homeomorph.IsCompatibleCoverFamily` into forward and inverse overlap
conditions. -/
@[grind =] theorem isCompatibleCoverFamily_iff {e : ∀ i, A i ≃ₜ B i} :
    IsCompatibleCoverFamily e ↔
      (∀ i j (x : X) (hxi : x ∈ A i) (hxj : x ∈ A j),
        (e i ⟨x, hxi⟩ : Y) = (e j ⟨x, hxj⟩ : Y)) ∧
      (∀ i j (y : Y) (hyi : y ∈ B i) (hyj : y ∈ B j),
        ((e i).symm ⟨y, hyi⟩ : X) = ((e j).symm ⟨y, hyj⟩ : X)) :=
  Iff.rfl

/-- Forward overlap agreement of a compatible family of subspace homeomorphisms. -/
theorem IsCompatibleCoverFamily.apply_eq {e : ∀ i, A i ≃ₜ B i}
    (he : IsCompatibleCoverFamily e) {i j : ι} {x : X} (hxi : x ∈ A i) (hxj : x ∈ A j) :
    (e i ⟨x, hxi⟩ : Y) = (e j ⟨x, hxj⟩ : Y) :=
  he.1 i j x hxi hxj

/-- Backward overlap agreement of a compatible family of subspace homeomorphisms. -/
theorem IsCompatibleCoverFamily.symm_apply_eq {e : ∀ i, A i ≃ₜ B i}
    (he : IsCompatibleCoverFamily e) {i j : ι} {y : Y} (hyi : y ∈ B i) (hyj : y ∈ B j) :
    ((e i).symm ⟨y, hyi⟩ : X) = ((e j).symm ⟨y, hyj⟩ : X) :=
  he.2 i j y hyi hyj

/-- Pointwise inversion preserves pairwise cover compatibility. -/
protected theorem IsCompatibleCoverFamily.symm {e : ∀ i, A i ≃ₜ B i}
    (he : IsCompatibleCoverFamily e) :
    IsCompatibleCoverFamily (fun i ↦ (e i).symm) :=
  ⟨he.2, he.1⟩

/-- If a family `e : ∀ i, A i ≃ₜ B i` satisfies forward overlap compatibility together with the
exact preimage condition `(x : X) ∈ A j ↔ (e i x : Y) ∈ B j` for all `i, j` and `x : A i`, then
backward overlap compatibility follows automatically. -/
theorem isCompatibleCoverFamily_of_forward_of_mem_iff {e : ∀ i, A i ≃ₜ B i}
    (h_fwd : ∀ i j (x : X) (hxi : x ∈ A i) (hxj : x ∈ A j),
      (e i ⟨x, hxi⟩ : Y) = (e j ⟨x, hxj⟩ : Y))
    (h_mem : ∀ i j (x : A i), (x : X) ∈ A j ↔ (e i x : Y) ∈ B j) :
    IsCompatibleCoverFamily e := by
  refine ⟨h_fwd, fun i j y hyi hyj ↦ ?_⟩
  let x : A i := (e i).symm ⟨y, hyi⟩
  have hxy : e i x = ⟨y, hyi⟩ := (e i).apply_symm_apply ⟨y, hyi⟩
  have hxj : (x : X) ∈ A j := (h_mem i j x).mpr (by simpa [hxy] using hyj)
  have hej : e j ⟨x, hxj⟩ = ⟨y, hyj⟩ :=
    Subtype.ext <| (h_fwd j i x hxj x.property).trans (congrArg Subtype.val hxy)
  exact (congrArg Subtype.val (((e j).symm_apply_eq).mpr hej.symm)).symm

/-- A family of subspace homeomorphisms with pairwise disjoint domains and pairwise disjoint
codomains is automatically forward-and-backward compatible. -/
theorem isCompatibleCoverFamily_of_pairwise_disjoint (e : ∀ i, A i ≃ₜ B i)
    (hA : ∀ ⦃i j⦄, i ≠ j → Disjoint (A i) (A j))
    (hB : ∀ ⦃i j⦄, i ≠ j → Disjoint (B i) (B j)) :
    IsCompatibleCoverFamily e := by
  refine ⟨fun i j x hxi hxj ↦ ?_, fun i j y hyi hyj ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; rfl
    · exact False.elim ((hA hij).le_bot ⟨hxi, hxj⟩)
  · by_cases hij : i = j
    · subst hij; rfl
    · exact False.elim ((hB hij).le_bot ⟨hyi, hyj⟩)

end CoverCompatibility

section SeamCompatibility

variable {X₁ X₂ X Y₁ Y₂ Y Z₁ Z₂ Z : Type*}
  [TopologicalSpace X₁] [TopologicalSpace X₂]
  [TopologicalSpace Y₁] [TopologicalSpace Y₂]
  [TopologicalSpace Z₁] [TopologicalSpace Z₂]

/-- Two homeomorphisms `e₁ : X₁ ≃ₜ Y₁` and `e₂ : X₂ ≃ₜ Y₂` are seam-compatible along ambient maps
`(iX, jX)` into `X` and `(iY, jY)` into `Y` if `iX x₁ = jX x₂ ↔ iY (e₁ x₁) = jY (e₂ x₂)` for all
`x₁ : X₁` and `x₂ : X₂`. -/
def IsSeamCompatible (iX : X₁ → X) (jX : X₂ → X) (iY : Y₁ → Y) (jY : Y₂ → Y)
    (e₁ : X₁ ≃ₜ Y₁) (e₂ : X₂ ≃ₜ Y₂) : Prop :=
  ∀ x₁ x₂, iX x₁ = jX x₂ ↔ iY (e₁ x₁) = jY (e₂ x₂)

/-- Logical characterization of `Homeomorph.IsSeamCompatible`. -/
@[grind =]
theorem isSeamCompatible_iff {iX : X₁ → X} {jX : X₂ → X} {iY : Y₁ → Y} {jY : Y₂ → Y}
    {e₁ : X₁ ≃ₜ Y₁} {e₂ : X₂ ≃ₜ Y₂} :
    IsSeamCompatible iX jX iY jY e₁ e₂ ↔
      ∀ x₁ x₂, iX x₁ = jX x₂ ↔ iY (e₁ x₁) = jY (e₂ x₂) :=
  Iff.rfl

/-- Identity homeomorphisms are seam-compatible along any pair of maps `(iX, jX)`. -/
protected theorem IsSeamCompatible.refl (iX : X₁ → X) (jX : X₂ → X) :
    IsSeamCompatible iX jX iX jX (Homeomorph.refl X₁) (Homeomorph.refl X₂) :=
  fun _ _ ↦ Iff.rfl

/-- Seam compatibility is symmetric under inverting both piece homeomorphisms. -/
protected theorem IsSeamCompatible.symm {iX : X₁ → X} {jX : X₂ → X} {iY : Y₁ → Y} {jY : Y₂ → Y}
    {e₁ : X₁ ≃ₜ Y₁} {e₂ : X₂ ≃ₜ Y₂} (h : IsSeamCompatible iX jX iY jY e₁ e₂) :
    IsSeamCompatible iY jY iX jX e₁.symm e₂.symm :=
  fun y₁ y₂ ↦ by simpa using (h (e₁.symm y₁) (e₂.symm y₂)).symm

/-- Seam compatibility is transitive under composing piece homeomorphisms. -/
protected theorem IsSeamCompatible.trans {iX : X₁ → X} {jX : X₂ → X} {iY : Y₁ → Y} {jY : Y₂ → Y}
    {iZ : Z₁ → Z} {jZ : Z₂ → Z} {e₁ : X₁ ≃ₜ Y₁} {e₂ : X₂ ≃ₜ Y₂}
    {f₁ : Y₁ ≃ₜ Z₁} {f₂ : Y₂ ≃ₜ Z₂}
    (he : IsSeamCompatible iX jX iY jY e₁ e₂)
    (hf : IsSeamCompatible iY jY iZ jZ f₁ f₂) :
    IsSeamCompatible iX jX iZ jZ (e₁.trans f₁) (e₂.trans f₂) :=
  fun x₁ x₂ ↦ (he x₁ x₂).trans (hf (e₁ x₁) (e₂ x₂))

end SeamCompatibility

/-! ### 2. Open-Cover and Finite Closed-Cover Gluing -/

section CoverGluing

variable {ι : Sort*} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {A : ι → Set X} {B : ι → Set Y} {e : ∀ i, A i ≃ₜ B i}

private def liftCoverFun (he : IsCompatibleCoverFamily e) (hAX : ⋃ i, A i = univ) : X → Y :=
  Set.liftCover A (fun i x ↦ (e i x : Y)) he.1 hAX

private lemma liftCoverFun_apply_of_mem (he : IsCompatibleCoverFamily e)
    (hAX : ⋃ i, A i = univ) {i : ι} {x : X} (hx : x ∈ A i) :
    liftCoverFun he hAX x = e i ⟨x, hx⟩ :=
  Set.liftCover_of_mem hx

private lemma liftCoverFun_left_inv (he : IsCompatibleCoverFamily e)
    (hAX : ⋃ i, A i = univ) (hBY : ⋃ i, B i = univ) :
    LeftInverse (liftCoverFun he.symm hBY) (liftCoverFun he hAX) := fun x ↦ by
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hAX.symm ▸ mem_univ x)
  rw [liftCoverFun_apply_of_mem he hAX hxi,
    liftCoverFun_apply_of_mem he.symm hBY (e i ⟨x, hxi⟩).property]
  exact congrArg Subtype.val ((e i).symm_apply_apply ⟨x, hxi⟩)

private lemma continuousOn_liftCoverFun (he : IsCompatibleCoverFamily e)
    (hAX : ⋃ i, A i = univ) (i : ι) :
    ContinuousOn (liftCoverFun he hAX) (A i) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h_eq : (A i).domRestrict (liftCoverFun he hAX) = Subtype.val ∘ e i :=
    funext fun x ↦ liftCoverFun_apply_of_mem he hAX x.property
  exact h_eq ▸ continuous_subtypeVal.comp (e i).continuous

private lemma continuous_liftCoverFun_of_isOpen (he : IsCompatibleCoverFamily e)
    (hA : ∀ i, IsOpen (A i)) (hAX : ⋃ i, A i = univ) :
    Continuous (liftCoverFun he hAX) :=
  continuous_of_cover_nhds
    (fun x ↦ let ⟨i, hi⟩ := mem_iUnion.mp (hAX.symm ▸ mem_univ x); ⟨i, (hA i).mem_nhds hi⟩)
    (continuousOn_liftCoverFun he hAX)

private def IsCompatibleCoverFamily.glueOfContinuous (he : IsCompatibleCoverFamily e)
    (hAX : ⋃ i, A i = univ) (hBY : ⋃ i, B i = univ)
    (hcont : Continuous (liftCoverFun he hAX))
    (hcont_inv : Continuous (liftCoverFun he.symm hBY)) : X ≃ₜ Y where
  toFun := liftCoverFun he hAX
  invFun := liftCoverFun he.symm hBY
  left_inv := liftCoverFun_left_inv he hAX hBY
  right_inv := liftCoverFun_left_inv he.symm hBY hAX
  continuous_toFun := hcont
  continuous_invFun := hcont_inv

private lemma IsCompatibleCoverFamily.eq_glueOfContinuous_of_forall_apply_eq
    (he : IsCompatibleCoverFamily e) (hAX : ⋃ i, A i = univ) (hBY : ⋃ i, B i = univ)
    (hcont : Continuous (liftCoverFun he hAX))
    (hcont_inv : Continuous (liftCoverFun he.symm hBY))
    {E : X ≃ₜ Y} (hE : ∀ i (x : A i), E x = e i x) :
    E = he.glueOfContinuous hAX hBY hcont hcont_inv := by
  ext x
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hAX.symm ▸ mem_univ x)
  exact (hE i ⟨x, hxi⟩).trans (liftCoverFun_apply_of_mem he hAX hxi).symm

/-- **Open-cover gluing of homeomorphisms**: given open covers `U` of `X` and `V` of `Y` and a
pairwise forward-and-backward compatible family of subspace homeomorphisms `e : ∀ i, U i ≃ₜ V i`,
the pieces glue to a global homeomorphism `X ≃ₜ Y`. -/
def IsCompatibleCoverFamily.glueOpen {U : ι → Set X} {V : ι → Set Y}
    {e : ∀ i, U i ≃ₜ V i} (he : IsCompatibleCoverFamily e)
    (hU : ∀ i, IsOpen (U i)) (hUX : ⋃ i, U i = univ)
    (hV : ∀ i, IsOpen (V i)) (hVY : ⋃ i, V i = univ) : X ≃ₜ Y :=
  he.glueOfContinuous hUX hVY
    (continuous_liftCoverFun_of_isOpen he hU hUX)
    (continuous_liftCoverFun_of_isOpen he.symm hV hVY)

/-- On each open piece `U i`, `he.glueOpen hU hUX hV hVY` agrees pointwise with `e i`. -/
theorem IsCompatibleCoverFamily.glueOpen_apply_of_mem {U : ι → Set X} {V : ι → Set Y}
    {e : ∀ i, U i ≃ₜ V i} (he : IsCompatibleCoverFamily e)
    (hU : ∀ i, IsOpen (U i)) (hUX : ⋃ i, U i = univ)
    (hV : ∀ i, IsOpen (V i)) (hVY : ⋃ i, V i = univ) {i : ι} {x : X} (hx : x ∈ U i) :
    he.glueOpen hU hUX hV hVY x = e i ⟨x, hx⟩ :=
  liftCoverFun_apply_of_mem he hUX hx

/-- Coercion-indexed evaluation of `IsCompatibleCoverFamily.glueOpen` on each open piece. -/
@[simp] theorem IsCompatibleCoverFamily.glueOpen_coe {U : ι → Set X} {V : ι → Set Y}
    {e : ∀ i, U i ≃ₜ V i} (he : IsCompatibleCoverFamily e)
    (hU : ∀ i, IsOpen (U i)) (hUX : ⋃ i, U i = univ)
    (hV : ∀ i, IsOpen (V i)) (hVY : ⋃ i, V i = univ) (i : ι) (x : U i) :
    he.glueOpen hU hUX hV hVY x = e i x :=
  he.glueOpen_apply_of_mem hU hUX hV hVY x.property

/-- On each open piece `V i`, `(he.glueOpen hU hUX hV hVY).symm` agrees pointwise with
`(e i).symm`. -/
theorem IsCompatibleCoverFamily.glueOpen_symm_apply_of_mem {U : ι → Set X} {V : ι → Set Y}
    {e : ∀ i, U i ≃ₜ V i} (he : IsCompatibleCoverFamily e)
    (hU : ∀ i, IsOpen (U i)) (hUX : ⋃ i, U i = univ)
    (hV : ∀ i, IsOpen (V i)) (hVY : ⋃ i, V i = univ) {i : ι} {y : Y} (hy : y ∈ V i) :
    (he.glueOpen hU hUX hV hVY).symm y = (e i).symm ⟨y, hy⟩ :=
  liftCoverFun_apply_of_mem he.symm hVY hy

/-- Inversion commutes with open-cover gluing of compatible homeomorphisms. -/
@[simp] theorem IsCompatibleCoverFamily.glueOpen_symm {U : ι → Set X} {V : ι → Set Y}
    {e : ∀ i, U i ≃ₜ V i} (he : IsCompatibleCoverFamily e)
    (hU : ∀ i, IsOpen (U i)) (hUX : ⋃ i, U i = univ)
    (hV : ∀ i, IsOpen (V i)) (hVY : ⋃ i, V i = univ) :
    (he.glueOpen hU hUX hV hVY).symm = he.symm.glueOpen hV hVY hU hUX :=
  Homeomorph.ext fun _ ↦ rfl

/-- Uniqueness of the open-cover glued homeomorphism: any homeomorphism `E : X ≃ₜ Y` agreeing with
`e i` on each piece `U i` is equal to `he.glueOpen hU hUX hV hVY`. -/
theorem IsCompatibleCoverFamily.eq_glueOpen_of_forall_apply_eq {U : ι → Set X} {V : ι → Set Y}
    {e : ∀ i, U i ≃ₜ V i} (he : IsCompatibleCoverFamily e)
    (hU : ∀ i, IsOpen (U i)) (hUX : ⋃ i, U i = univ)
    (hV : ∀ i, IsOpen (V i)) (hVY : ⋃ i, V i = univ)
    {E : X ≃ₜ Y} (hE : ∀ i (x : U i), E x = e i x) :
    E = he.glueOpen hU hUX hV hVY :=
  he.eq_glueOfContinuous_of_forall_apply_eq hUX hVY _ _ hE

/-- Existence and uniqueness of a global homeomorphism extending a compatible open-cover family. -/
theorem IsCompatibleCoverFamily.existsUnique_glueOpen {U : ι → Set X} {V : ι → Set Y}
    {e : ∀ i, U i ≃ₜ V i} (he : IsCompatibleCoverFamily e)
    (hU : ∀ i, IsOpen (U i)) (hUX : ⋃ i, U i = univ)
    (hV : ∀ i, IsOpen (V i)) (hVY : ⋃ i, V i = univ) :
    ∃! E : X ≃ₜ Y, ∀ i (x : U i), E x = e i x :=
  ⟨he.glueOpen hU hUX hV hVY, fun _ x ↦ he.glueOpen_apply_of_mem hU hUX hV hVY x.property,
    fun _ hE ↦ he.eq_glueOpen_of_forall_apply_eq hU hUX hV hVY hE⟩

/-- **Finite closed-cover gluing of homeomorphisms**: given a finite index type `ι`, closed covers
`F` of `X` and `G` of `Y`, and a pairwise forward-and-backward compatible family of subspace
homeomorphisms `e : ∀ i, F i ≃ₜ G i`, the pieces glue to a global homeomorphism `X ≃ₜ Y`. -/
def IsCompatibleCoverFamily.glueClosed {ι : Type*} [Finite ι]
    {F : ι → Set X} {G : ι → Set Y} {e : ∀ i, F i ≃ₜ G i}
    (he : IsCompatibleCoverFamily e)
    (hF : ∀ i, IsClosed (F i)) (hFX : ⋃ i, F i = univ)
    (hG : ∀ i, IsClosed (G i)) (hGY : ⋃ i, G i = univ) : X ≃ₜ Y :=
  he.glueOfContinuous hFX hGY
    ((locallyFinite_of_finite F).continuous hFX hF (continuousOn_liftCoverFun he hFX))
    ((locallyFinite_of_finite G).continuous hGY hG (continuousOn_liftCoverFun he.symm hGY))

/-- On each closed piece `F i`, `he.glueClosed hF hFX hG hGY` agrees pointwise with `e i`. -/
theorem IsCompatibleCoverFamily.glueClosed_apply_of_mem {ι : Type*} [Finite ι]
    {F : ι → Set X} {G : ι → Set Y} {e : ∀ i, F i ≃ₜ G i}
    (he : IsCompatibleCoverFamily e)
    (hF : ∀ i, IsClosed (F i)) (hFX : ⋃ i, F i = univ)
    (hG : ∀ i, IsClosed (G i)) (hGY : ⋃ i, G i = univ) {i : ι} {x : X} (hx : x ∈ F i) :
    he.glueClosed hF hFX hG hGY x = e i ⟨x, hx⟩ :=
  liftCoverFun_apply_of_mem he hFX hx

/-- Coercion-indexed evaluation of `IsCompatibleCoverFamily.glueClosed` on each closed piece. -/
@[simp] theorem IsCompatibleCoverFamily.glueClosed_coe {ι : Type*} [Finite ι]
    {F : ι → Set X} {G : ι → Set Y} {e : ∀ i, F i ≃ₜ G i}
    (he : IsCompatibleCoverFamily e)
    (hF : ∀ i, IsClosed (F i)) (hFX : ⋃ i, F i = univ)
    (hG : ∀ i, IsClosed (G i)) (hGY : ⋃ i, G i = univ) (i : ι) (x : F i) :
    he.glueClosed hF hFX hG hGY x = e i x :=
  he.glueClosed_apply_of_mem hF hFX hG hGY x.property

/-- On each closed piece `G i`, `(he.glueClosed hF hFX hG hGY).symm` agrees pointwise with
`(e i).symm`. -/
theorem IsCompatibleCoverFamily.glueClosed_symm_apply_of_mem {ι : Type*} [Finite ι]
    {F : ι → Set X} {G : ι → Set Y} {e : ∀ i, F i ≃ₜ G i}
    (he : IsCompatibleCoverFamily e)
    (hF : ∀ i, IsClosed (F i)) (hFX : ⋃ i, F i = univ)
    (hG : ∀ i, IsClosed (G i)) (hGY : ⋃ i, G i = univ) {i : ι} {y : Y} (hy : y ∈ G i) :
    (he.glueClosed hF hFX hG hGY).symm y = (e i).symm ⟨y, hy⟩ :=
  liftCoverFun_apply_of_mem he.symm hGY hy

/-- Inversion commutes with finite closed-cover gluing of compatible homeomorphisms. -/
@[simp] theorem IsCompatibleCoverFamily.glueClosed_symm {ι : Type*} [Finite ι]
    {F : ι → Set X} {G : ι → Set Y} {e : ∀ i, F i ≃ₜ G i}
    (he : IsCompatibleCoverFamily e)
    (hF : ∀ i, IsClosed (F i)) (hFX : ⋃ i, F i = univ)
    (hG : ∀ i, IsClosed (G i)) (hGY : ⋃ i, G i = univ) :
    (he.glueClosed hF hFX hG hGY).symm = he.symm.glueClosed hG hGY hF hFX :=
  Homeomorph.ext fun _ ↦ rfl

/-- Uniqueness of the finite closed-cover glued homeomorphism: any homeomorphism `E : X ≃ₜ Y`
agreeing with `e i` on each closed piece `F i` is equal to `he.glueClosed hF hFX hG hGY`. -/
theorem IsCompatibleCoverFamily.eq_glueClosed_of_forall_apply_eq {ι : Type*} [Finite ι]
    {F : ι → Set X} {G : ι → Set Y} {e : ∀ i, F i ≃ₜ G i}
    (he : IsCompatibleCoverFamily e)
    (hF : ∀ i, IsClosed (F i)) (hFX : ⋃ i, F i = univ)
    (hG : ∀ i, IsClosed (G i)) (hGY : ⋃ i, G i = univ)
    {E : X ≃ₜ Y} (hE : ∀ i (x : F i), E x = e i x) :
    E = he.glueClosed hF hFX hG hGY :=
  he.eq_glueOfContinuous_of_forall_apply_eq hFX hGY _ _ hE

/-- Existence and uniqueness of a global homeomorphism extending a compatible finite closed-cover
family. -/
theorem IsCompatibleCoverFamily.existsUnique_glueClosed {ι : Type*} [Finite ι]
    {F : ι → Set X} {G : ι → Set Y} {e : ∀ i, F i ≃ₜ G i}
    (he : IsCompatibleCoverFamily e)
    (hF : ∀ i, IsClosed (F i)) (hFX : ⋃ i, F i = univ)
    (hG : ∀ i, IsClosed (G i)) (hGY : ⋃ i, G i = univ) :
    ∃! E : X ≃ₜ Y, ∀ i (x : F i), E x = e i x :=
  ⟨he.glueClosed hF hFX hG hGY, fun _ x ↦ he.glueClosed_apply_of_mem hF hFX hG hGY x.property,
    fun _ hE ↦ he.eq_glueClosed_of_forall_apply_eq hF hFX hG hGY hE⟩

private lemma isCompatibleCoverFamily_bool {F₁ F₂ : Set X} {G₁ G₂ : Set Y}
    (e₁ : F₁ ≃ₜ G₁) (e₂ : F₂ ≃ₜ G₂)
    (h_fwd : ∀ (x : X) (hx₁ : x ∈ F₁) (hx₂ : x ∈ F₂), (e₁ ⟨x, hx₁⟩ : Y) = (e₂ ⟨x, hx₂⟩ : Y))
    (h_bwd : ∀ (y : Y) (hy₁ : y ∈ G₁) (hy₂ : y ∈ G₂),
      (e₁.symm ⟨y, hy₁⟩ : X) = (e₂.symm ⟨y, hy₂⟩ : X)) :
    IsCompatibleCoverFamily (A := fun b : Bool ↦ cond b F₁ F₂)
      (B := fun b : Bool ↦ cond b G₁ G₂)
      (fun b ↦ match b with | true => e₁ | false => e₂) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | _) (_ | _) x hxi hxj
    exacts [rfl, (h_fwd x hxj hxi).symm, h_fwd x hxi hxj, rfl]
  · rintro (_ | _) (_ | _) y hyi hyj
    exacts [rfl, (h_bwd y hyj hyi).symm, h_bwd y hyi hyj, rfl]

/-- **Binary closed-cover gluing of homeomorphisms**: for closed covers `F₁ ∪ F₂ = univ` of `X` and
`G₁ ∪ G₂ = univ` of `Y`, two subspace homeomorphisms `e₁ : F₁ ≃ₜ G₁` and `e₂ : F₂ ≃ₜ G₂` agreeing
forward on `F₁ ∩ F₂` and backward on `G₁ ∩ G₂` glue to a global homeomorphism `X ≃ₜ Y`. -/
def glueClosedUnion {F₁ F₂ : Set X} {G₁ G₂ : Set Y}
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hFX : F₁ ∪ F₂ = univ)
    (hG₁ : IsClosed G₁) (hG₂ : IsClosed G₂) (hGY : G₁ ∪ G₂ = univ)
    (e₁ : F₁ ≃ₜ G₁) (e₂ : F₂ ≃ₜ G₂)
    (h_fwd : ∀ (x : X) (hx₁ : x ∈ F₁) (hx₂ : x ∈ F₂), (e₁ ⟨x, hx₁⟩ : Y) = (e₂ ⟨x, hx₂⟩ : Y))
    (h_bwd : ∀ (y : Y) (hy₁ : y ∈ G₁) (hy₂ : y ∈ G₂),
      (e₁.symm ⟨y, hy₁⟩ : X) = (e₂.symm ⟨y, hy₂⟩ : X)) : X ≃ₜ Y :=
  (isCompatibleCoverFamily_bool e₁ e₂ h_fwd h_bwd).glueClosed
    (fun b ↦ by cases b <;> assumption) (union_eq_iUnion.symm.trans hFX)
    (fun b ↦ by cases b <;> assumption) (union_eq_iUnion.symm.trans hGY)

/-- On `F₁`, `glueClosedUnion` evaluates to `e₁`. -/
@[simp] theorem glueClosedUnion_apply_left {F₁ F₂ : Set X} {G₁ G₂ : Set Y}
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hFX : F₁ ∪ F₂ = univ)
    (hG₁ : IsClosed G₁) (hG₂ : IsClosed G₂) (hGY : G₁ ∪ G₂ = univ)
    (e₁ : F₁ ≃ₜ G₁) (e₂ : F₂ ≃ₜ G₂)
    (h_fwd : ∀ (x : X) (hx₁ : x ∈ F₁) (hx₂ : x ∈ F₂), (e₁ ⟨x, hx₁⟩ : Y) = (e₂ ⟨x, hx₂⟩ : Y))
    (h_bwd : ∀ (y : Y) (hy₁ : y ∈ G₁) (hy₂ : y ∈ G₂),
      (e₁.symm ⟨y, hy₁⟩ : X) = (e₂.symm ⟨y, hy₂⟩ : X))
    {x : X} (hx : x ∈ F₁) :
    glueClosedUnion hF₁ hF₂ hFX hG₁ hG₂ hGY e₁ e₂ h_fwd h_bwd x = e₁ ⟨x, hx⟩ :=
  IsCompatibleCoverFamily.glueClosed_apply_of_mem _ _ _ _ _ (i := true) hx

/-- On `F₂`, `glueClosedUnion` evaluates to `e₂`. -/
@[simp] theorem glueClosedUnion_apply_right {F₁ F₂ : Set X} {G₁ G₂ : Set Y}
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hFX : F₁ ∪ F₂ = univ)
    (hG₁ : IsClosed G₁) (hG₂ : IsClosed G₂) (hGY : G₁ ∪ G₂ = univ)
    (e₁ : F₁ ≃ₜ G₁) (e₂ : F₂ ≃ₜ G₂)
    (h_fwd : ∀ (x : X) (hx₁ : x ∈ F₁) (hx₂ : x ∈ F₂), (e₁ ⟨x, hx₁⟩ : Y) = (e₂ ⟨x, hx₂⟩ : Y))
    (h_bwd : ∀ (y : Y) (hy₁ : y ∈ G₁) (hy₂ : y ∈ G₂),
      (e₁.symm ⟨y, hy₁⟩ : X) = (e₂.symm ⟨y, hy₂⟩ : X))
    {x : X} (hx : x ∈ F₂) :
    glueClosedUnion hF₁ hF₂ hFX hG₁ hG₂ hGY e₁ e₂ h_fwd h_bwd x = e₂ ⟨x, hx⟩ :=
  IsCompatibleCoverFamily.glueClosed_apply_of_mem _ _ _ _ _ (i := false) hx

/-- On `G₁`, the inverse of `glueClosedUnion` evaluates to `e₁.symm`. -/
@[simp] theorem glueClosedUnion_symm_apply_left {F₁ F₂ : Set X} {G₁ G₂ : Set Y}
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hFX : F₁ ∪ F₂ = univ)
    (hG₁ : IsClosed G₁) (hG₂ : IsClosed G₂) (hGY : G₁ ∪ G₂ = univ)
    (e₁ : F₁ ≃ₜ G₁) (e₂ : F₂ ≃ₜ G₂)
    (h_fwd : ∀ (x : X) (hx₁ : x ∈ F₁) (hx₂ : x ∈ F₂), (e₁ ⟨x, hx₁⟩ : Y) = (e₂ ⟨x, hx₂⟩ : Y))
    (h_bwd : ∀ (y : Y) (hy₁ : y ∈ G₁) (hy₂ : y ∈ G₂),
      (e₁.symm ⟨y, hy₁⟩ : X) = (e₂.symm ⟨y, hy₂⟩ : X))
    {y : Y} (hy : y ∈ G₁) :
    (glueClosedUnion hF₁ hF₂ hFX hG₁ hG₂ hGY e₁ e₂ h_fwd h_bwd).symm y = e₁.symm ⟨y, hy⟩ :=
  IsCompatibleCoverFamily.glueClosed_symm_apply_of_mem _ _ _ _ _ (i := true) hy

/-- On `G₂`, the inverse of `glueClosedUnion` evaluates to `e₂.symm`. -/
@[simp] theorem glueClosedUnion_symm_apply_right {F₁ F₂ : Set X} {G₁ G₂ : Set Y}
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hFX : F₁ ∪ F₂ = univ)
    (hG₁ : IsClosed G₁) (hG₂ : IsClosed G₂) (hGY : G₁ ∪ G₂ = univ)
    (e₁ : F₁ ≃ₜ G₁) (e₂ : F₂ ≃ₜ G₂)
    (h_fwd : ∀ (x : X) (hx₁ : x ∈ F₁) (hx₂ : x ∈ F₂), (e₁ ⟨x, hx₁⟩ : Y) = (e₂ ⟨x, hx₂⟩ : Y))
    (h_bwd : ∀ (y : Y) (hy₁ : y ∈ G₁) (hy₂ : y ∈ G₂),
      (e₁.symm ⟨y, hy₁⟩ : X) = (e₂.symm ⟨y, hy₂⟩ : X))
    {y : Y} (hy : y ∈ G₂) :
    (glueClosedUnion hF₁ hF₂ hFX hG₁ hG₂ hGY e₁ e₂ h_fwd h_bwd).symm y = e₂.symm ⟨y, hy⟩ :=
  IsCompatibleCoverFamily.glueClosed_symm_apply_of_mem _ _ _ _ _ (i := false) hy

/-- Uniqueness of binary closed-cover gluing. -/
theorem eq_glueClosedUnion_of_apply_eq {F₁ F₂ : Set X} {G₁ G₂ : Set Y}
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hFX : F₁ ∪ F₂ = univ)
    (hG₁ : IsClosed G₁) (hG₂ : IsClosed G₂) (hGY : G₁ ∪ G₂ = univ)
    (e₁ : F₁ ≃ₜ G₁) (e₂ : F₂ ≃ₜ G₂)
    (h_fwd : ∀ (x : X) (hx₁ : x ∈ F₁) (hx₂ : x ∈ F₂), (e₁ ⟨x, hx₁⟩ : Y) = (e₂ ⟨x, hx₂⟩ : Y))
    (h_bwd : ∀ (y : Y) (hy₁ : y ∈ G₁) (hy₂ : y ∈ G₂),
      (e₁.symm ⟨y, hy₁⟩ : X) = (e₂.symm ⟨y, hy₂⟩ : X))
    {E : X ≃ₜ Y} (hE₁ : ∀ x : F₁, E x = e₁ x) (hE₂ : ∀ x : F₂, E x = e₂ x) :
    E = glueClosedUnion hF₁ hF₂ hFX hG₁ hG₂ hGY e₁ e₂ h_fwd h_bwd := by
  refine IsCompatibleCoverFamily.eq_glueClosed_of_forall_apply_eq _ _ _ _ _ ?_
  rintro (_ | _) x
  exacts [hE₂ x, hE₁ x]

end CoverGluing

/-! ### 3. Paired Closed-Embedding Gluing -/

section SeamGluing

variable {X₁ X₂ X Y₁ Y₂ Y Z₁ Z₂ Z : Type*}
  [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace X]
  [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace Y]
  [TopologicalSpace Z₁] [TopologicalSpace Z₂] [TopologicalSpace Z]
  {iX : X₁ → X} {jX : X₂ → X} {iY : Y₁ → Y} {jY : Y₂ → Y}
  {iZ : Z₁ → Z} {jZ : Z₂ → Z}
  {e₁ : X₁ ≃ₜ Y₁} {e₂ : X₂ ≃ₜ Y₂}
  {f₁ : Y₁ ≃ₜ Z₁} {f₂ : Y₂ ≃ₜ Z₂}

private def IsSeamCompatible.glueContinuousMap (hiX : IsClosedEmbedding iX)
    (hjX : IsClosedEmbedding jX) (hX : range iX ∪ range jX = univ)
    (hiY : Continuous iY) (hjY : Continuous jY)
    (hseam : IsSeamCompatible iX jX iY jY e₁ e₂) : C(X, Y) :=
  ContinuousMap.glueClosedEmbeddings
    ⟨iY ∘ e₁, hiY.comp e₁.continuous⟩
    ⟨jY ∘ e₂, hjY.comp e₂.continuous⟩
    hiX hjX hX fun x₁ x₂ h ↦ (hseam x₁ x₂).mp h

/-- **Paired closed-embedding gluing of homeomorphisms**: given closed embeddings `iX : X₁ → X` and
`jX : X₂ → X` covering `X`, closed embeddings `iY : Y₁ → Y` and `jY : Y₂ → Y` covering `Y`, and
seam-compatible homeomorphisms `e₁ : X₁ ≃ₜ Y₁` and `e₂ : X₂ ≃ₜ Y₂`, there is a unique glued
homeomorphism `X ≃ₜ Y` intertwining `(iX, iY)` with `e₁` and `(jX, jY)` with `e₂`. -/
def IsSeamCompatible.glue (hiX : IsClosedEmbedding iX) (hjX : IsClosedEmbedding jX)
    (hX : range iX ∪ range jX = univ)
    (hiY : IsClosedEmbedding iY) (hjY : IsClosedEmbedding jY)
    (hY : range iY ∪ range jY = univ)
    (hseam : IsSeamCompatible iX jX iY jY e₁ e₂) : X ≃ₜ Y where
  toFun := hseam.glueContinuousMap hiX hjX hX hiY.continuous hjY.continuous
  invFun := hseam.symm.glueContinuousMap hiY hjY hY hiX.continuous hjX.continuous
  left_inv x := by
    obtain ⟨x₁, rfl⟩ | ⟨x₂, rfl⟩ := hX.symm ▸ mem_univ x <;>
      simp [IsSeamCompatible.glueContinuousMap]
  right_inv y := by
    obtain ⟨y₁, rfl⟩ | ⟨y₂, rfl⟩ := hY.symm ▸ mem_univ y <;>
      simp [IsSeamCompatible.glueContinuousMap]
  continuous_toFun :=
    (hseam.glueContinuousMap hiX hjX hX hiY.continuous hjY.continuous).continuous
  continuous_invFun :=
    (hseam.symm.glueContinuousMap hiY hjY hY hiX.continuous hjX.continuous).continuous

/-- Left piece evaluation `hseam.glue ... (iX x₁) = iY (e₁ x₁)`. -/
@[simp]
theorem IsSeamCompatible.glue_apply_left (hiX : IsClosedEmbedding iX) (hjX : IsClosedEmbedding jX)
    (hX : range iX ∪ range jX = univ)
    (hiY : IsClosedEmbedding iY) (hjY : IsClosedEmbedding jY)
    (hY : range iY ∪ range jY = univ)
    (hseam : IsSeamCompatible iX jX iY jY e₁ e₂) (x₁ : X₁) :
    hseam.glue hiX hjX hX hiY hjY hY (iX x₁) = iY (e₁ x₁) :=
  ContinuousMap.glueClosedEmbeddings_apply_left _ _ hiX hjX hX _ x₁

/-- Right piece evaluation `hseam.glue ... (jX x₂) = jY (e₂ x₂)`. -/
@[simp]
theorem IsSeamCompatible.glue_apply_right (hiX : IsClosedEmbedding iX) (hjX : IsClosedEmbedding jX)
    (hX : range iX ∪ range jX = univ)
    (hiY : IsClosedEmbedding iY) (hjY : IsClosedEmbedding jY)
    (hY : range iY ∪ range jY = univ)
    (hseam : IsSeamCompatible iX jX iY jY e₁ e₂) (x₂ : X₂) :
    hseam.glue hiX hjX hX hiY hjY hY (jX x₂) = jY (e₂ x₂) :=
  ContinuousMap.glueClosedEmbeddings_apply_right _ _ hiX hjX hX _ x₂

/-- Left piece composition `(hseam.glue ...) ∘ iX = iY ∘ e₁`. -/
@[simp]
theorem IsSeamCompatible.glue_comp_left (hiX : IsClosedEmbedding iX) (hjX : IsClosedEmbedding jX)
    (hX : range iX ∪ range jX = univ)
    (hiY : IsClosedEmbedding iY) (hjY : IsClosedEmbedding jY)
    (hY : range iY ∪ range jY = univ)
    (hseam : IsSeamCompatible iX jX iY jY e₁ e₂) :
    (hseam.glue hiX hjX hX hiY hjY hY) ∘ iX = iY ∘ e₁ :=
  funext (hseam.glue_apply_left hiX hjX hX hiY hjY hY)

/-- Right piece composition `(hseam.glue ...) ∘ jX = jY ∘ e₂`. -/
@[simp]
theorem IsSeamCompatible.glue_comp_right (hiX : IsClosedEmbedding iX) (hjX : IsClosedEmbedding jX)
    (hX : range iX ∪ range jX = univ)
    (hiY : IsClosedEmbedding iY) (hjY : IsClosedEmbedding jY)
    (hY : range iY ∪ range jY = univ)
    (hseam : IsSeamCompatible iX jX iY jY e₁ e₂) :
    (hseam.glue hiX hjX hX hiY hjY hY) ∘ jX = jY ∘ e₂ :=
  funext (hseam.glue_apply_right hiX hjX hX hiY hjY hY)

/-- Uniqueness of paired closed-embedding gluing: any homeomorphism `E : X ≃ₜ Y` satisfying
`E ∘ iX = iY ∘ e₁` and `E ∘ jX = jY ∘ e₂` is equal to `hseam.glue hiX hjX hX hiY hjY hY`. -/
theorem IsSeamCompatible.eq_glue_of_comp_eq (hiX : IsClosedEmbedding iX)
    (hjX : IsClosedEmbedding jX) (hX : range iX ∪ range jX = univ)
    (hiY : IsClosedEmbedding iY) (hjY : IsClosedEmbedding jY)
    (hY : range iY ∪ range jY = univ)
    (hseam : IsSeamCompatible iX jX iY jY e₁ e₂)
    {E : X ≃ₜ Y} (hEi : E ∘ iX = iY ∘ e₁) (hEj : E ∘ jX = jY ∘ e₂) :
    E = hseam.glue hiX hjX hX hiY hjY hY := by
  ext x
  obtain ⟨x₁, rfl⟩ | ⟨x₂, rfl⟩ := hX.symm ▸ mem_univ x
  · exact (congrFun hEi x₁).trans (hseam.glue_apply_left hiX hjX hX hiY hjY hY x₁).symm
  · exact (congrFun hEj x₂).trans (hseam.glue_apply_right hiX hjX hX hiY hjY hY x₂).symm

/-- Existence and uniqueness of the glued homeomorphism along paired closed embeddings. -/
theorem IsSeamCompatible.existsUnique_glue (hiX : IsClosedEmbedding iX)
    (hjX : IsClosedEmbedding jX) (hX : range iX ∪ range jX = univ)
    (hiY : IsClosedEmbedding iY) (hjY : IsClosedEmbedding jY)
    (hY : range iY ∪ range jY = univ)
    (hseam : IsSeamCompatible iX jX iY jY e₁ e₂) :
    ∃! E : X ≃ₜ Y, E ∘ iX = iY ∘ e₁ ∧ E ∘ jX = jY ∘ e₂ :=
  ⟨hseam.glue hiX hjX hX hiY hjY hY,
    ⟨hseam.glue_comp_left hiX hjX hX hiY hjY hY, hseam.glue_comp_right hiX hjX hX hiY hjY hY⟩,
    fun _ ⟨hEi, hEj⟩ ↦ hseam.eq_glue_of_comp_eq hiX hjX hX hiY hjY hY hEi hEj⟩

/-- Gluing the identity homeomorphisms along `(iX, jX)` yields `Homeomorph.refl X`. -/
@[simp] theorem IsSeamCompatible.glue_refl (hiX : IsClosedEmbedding iX) (hjX : IsClosedEmbedding jX)
    (hX : range iX ∪ range jX = univ) :
    (IsSeamCompatible.refl iX jX).glue hiX hjX hX hiX hjX hX = Homeomorph.refl X :=
  ((IsSeamCompatible.refl iX jX).eq_glue_of_comp_eq hiX hjX hX hiX hjX hX rfl rfl).symm

/-- Inverting a seam-glued homeomorphism coincides with gluing the inverse piece homeomorphisms. -/
@[simp] theorem IsSeamCompatible.glue_symm (hiX : IsClosedEmbedding iX) (hjX : IsClosedEmbedding jX)
    (hX : range iX ∪ range jX = univ)
    (hiY : IsClosedEmbedding iY) (hjY : IsClosedEmbedding jY)
    (hY : range iY ∪ range jY = univ)
    (hseam : IsSeamCompatible iX jX iY jY e₁ e₂) :
    (hseam.glue hiX hjX hX hiY hjY hY).symm =
      hseam.symm.glue hiY hjY hY hiX hjX hX := by
  refine hseam.symm.eq_glue_of_comp_eq hiY hjY hY hiX hjX hX ?_ ?_ <;> ext <;>
    apply (hseam.glue hiX hjX hX hiY hjY hY).injective <;> simp

/-- Composing two seam-glued homeomorphisms coincides with gluing the composite piece
homeomorphisms. -/
@[simp]
theorem IsSeamCompatible.glue_trans (hiX : IsClosedEmbedding iX) (hjX : IsClosedEmbedding jX)
    (hX : range iX ∪ range jX = univ)
    (hiY : IsClosedEmbedding iY) (hjY : IsClosedEmbedding jY)
    (hY : range iY ∪ range jY = univ)
    (hiZ : IsClosedEmbedding iZ) (hjZ : IsClosedEmbedding jZ)
    (hZ : range iZ ∪ range jZ = univ)
    (he : IsSeamCompatible iX jX iY jY e₁ e₂)
    (hf : IsSeamCompatible iY jY iZ jZ f₁ f₂) :
    (he.glue hiX hjX hX hiY hjY hY).trans (hf.glue hiY hjY hY hiZ hjZ hZ) =
      (he.trans hf).glue hiX hjX hX hiZ hjZ hZ := by
  refine (he.trans hf).eq_glue_of_comp_eq hiX hjX hX hiZ hjZ hZ ?_ ?_ <;> ext <;> simp

end SeamGluing

end Homeomorph

/-! ### 4. Canonical Open-Embedding Extension and Cocompact Proper Gluing -/

namespace Topology.IsOpenEmbedding

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {χ : Z → Y} {C : Set Y}

/-- **Canonical open-embedding extension of a supported homeomorphism**: given an open embedding
`χ : Z → Y`, a closed subset `C ⊆ range χ`, and a homeomorphism `Λ : Z ≃ₜ Z` fixing every `z` with
`χ z ∉ C`, `hχ.extendHomeomorph Λ hC hCχ hΛ` is the canonical global homeomorphism `Y ≃ₜ Y`
satisfying `H (χ z) = χ (Λ z)` for all `z : Z` and `H y = y` for all `y ∉ C`. This upgrades
`Topology.IsOpenEmbedding.exists_homeomorph_extend` from `TauCeti.Topology.Homeomorph.Extend` to a
bundled definition with uniqueness and functoriality laws. -/
def extendHomeomorph (hχ : IsOpenEmbedding χ) (Λ : Z ≃ₜ Z) (hC : IsClosed C)
    (hCχ : C ⊆ range χ) (hΛ : ∀ z, χ z ∉ C → Λ z = z) : Y ≃ₜ Y :=
  (hχ.exists_homeomorph_extend Λ hC hCχ hΛ).choose

/-- On `range χ`, `extendHomeomorph` intertwines `χ` with `Λ`. -/
@[simp] theorem extendHomeomorph_apply_image (hχ : IsOpenEmbedding χ) (Λ : Z ≃ₜ Z) (hC : IsClosed C)
    (hCχ : C ⊆ range χ) (hΛ : ∀ z, χ z ∉ C → Λ z = z) (z : Z) :
    hχ.extendHomeomorph Λ hC hCχ hΛ (χ z) = χ (Λ z) :=
  (hχ.exists_homeomorph_extend Λ hC hCχ hΛ).choose_spec.1 z

/-- Outside `C`, `extendHomeomorph` fixes every point. -/
@[simp, grind =]
theorem extendHomeomorph_apply_of_notMem (hχ : IsOpenEmbedding χ) (Λ : Z ≃ₜ Z) (hC : IsClosed C)
    (hCχ : C ⊆ range χ) (hΛ : ∀ z, χ z ∉ C → Λ z = z) {y : Y} (hy : y ∉ C) :
    hχ.extendHomeomorph Λ hC hCχ hΛ y = y :=
  (hχ.exists_homeomorph_extend Λ hC hCχ hΛ).choose_spec.2 y hy

/-- Uniqueness of the open-embedding extension: any homeomorphism `H : Y ≃ₜ Y` agreeing with
`χ ∘ Λ` on `range χ` and fixing `Cᶜ` is equal to `hχ.extendHomeomorph Λ hC hCχ hΛ`. -/
theorem eq_extendHomeomorph_of_forall (hχ : IsOpenEmbedding χ) (Λ : Z ≃ₜ Z) (hC : IsClosed C)
    (hCχ : C ⊆ range χ) (hΛ : ∀ z, χ z ∉ C → Λ z = z)
    {H : Y ≃ₜ Y} (hHχ : ∀ z, H (χ z) = χ (Λ z)) (hHC : ∀ y ∉ C, H y = y) :
    H = hχ.extendHomeomorph Λ hC hCχ hΛ := by
  ext y
  by_cases hyχ : y ∈ range χ
  · obtain ⟨z, rfl⟩ := hyχ
    exact (hHχ z).trans (hχ.extendHomeomorph_apply_image Λ hC hCχ hΛ z).symm
  · have hyC : y ∉ C := fun h ↦ hyχ (hCχ h)
    exact (hHC y hyC).trans (hχ.extendHomeomorph_apply_of_notMem Λ hC hCχ hΛ hyC).symm

/-- Existence and uniqueness of the homeomorphism of `Y` extending `Λ` along `χ` by the identity
off `C`. -/
theorem existsUnique_extendHomeomorph (hχ : IsOpenEmbedding χ) (Λ : Z ≃ₜ Z) (hC : IsClosed C)
    (hCχ : C ⊆ range χ) (hΛ : ∀ z, χ z ∉ C → Λ z = z) :
    ∃! H : Y ≃ₜ Y, (∀ z, H (χ z) = χ (Λ z)) ∧ ∀ y ∉ C, H y = y :=
  ⟨hχ.extendHomeomorph Λ hC hCχ hΛ,
    ⟨hχ.extendHomeomorph_apply_image Λ hC hCχ hΛ,
      fun _ hy ↦ hχ.extendHomeomorph_apply_of_notMem Λ hC hCχ hΛ hy⟩,
    fun _ ⟨hHχ, hHC⟩ ↦ hχ.eq_extendHomeomorph_of_forall Λ hC hCχ hΛ hHχ hHC⟩

/-- Extending `Homeomorph.refl Z` along `χ` yields `Homeomorph.refl Y`. -/
@[simp]
theorem extendHomeomorph_refl (hχ : IsOpenEmbedding χ) (hC : IsClosed C) (hCχ : C ⊆ range χ) :
    hχ.extendHomeomorph (Homeomorph.refl Z) hC hCχ (fun _ _ ↦ rfl) = Homeomorph.refl Y :=
  (hχ.eq_extendHomeomorph_of_forall (Homeomorph.refl Z) hC hCχ (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl)).symm

/-- Extending a composite `Λ₁.trans Λ₂` along `χ` yields the composite of the extensions. -/
@[simp] theorem extendHomeomorph_trans (hχ : IsOpenEmbedding χ) (Λ₁ Λ₂ : Z ≃ₜ Z) (hC : IsClosed C)
    (hCχ : C ⊆ range χ) (hΛ₁ : ∀ z, χ z ∉ C → Λ₁ z = z) (hΛ₂ : ∀ z, χ z ∉ C → Λ₂ z = z) :
    hχ.extendHomeomorph (Λ₁.trans Λ₂) hC hCχ
      (fun z hz ↦ by simp [hΛ₁ z hz, hΛ₂ z hz]) =
      (hχ.extendHomeomorph Λ₁ hC hCχ hΛ₁).trans (hχ.extendHomeomorph Λ₂ hC hCχ hΛ₂) :=
  (hχ.eq_extendHomeomorph_of_forall (Λ₁.trans Λ₂) hC hCχ _
    (fun _ ↦ by simp) (fun _ hy ↦ by simp [hy])).symm

/-- Extending the inverse `Λ.symm` along `χ` yields the inverse of the extension. -/
@[simp] theorem extendHomeomorph_symm (hχ : IsOpenEmbedding χ) (Λ : Z ≃ₜ Z) (hC : IsClosed C)
    (hCχ : C ⊆ range χ) (hΛ : ∀ z, χ z ∉ C → Λ z = z) :
    (hχ.extendHomeomorph Λ hC hCχ hΛ).symm =
      hχ.extendHomeomorph Λ.symm hC hCχ (fun z hz ↦ by rw [Λ.symm_apply_eq, hΛ z hz]) := by
  refine hχ.eq_extendHomeomorph_of_forall Λ.symm hC hCχ _ (fun _ ↦ ?_) (fun _ hy ↦ ?_) <;>
    apply (hχ.extendHomeomorph Λ hC hCχ hΛ).injective
  · simp
  · simp [hy]

end Topology.IsOpenEmbedding

namespace Homeomorph

section CocompactPiecewise

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  [CompactlyCoherentSpace Y]

private lemma isHomeomorph_piecewise_of_bijOn_compactCompl {g h : X → Y} {K : Set X} {S : Set Y}
    [DecidablePred (· ∈ K)]
    (hK_comp : IsCompact K) (hK_closed : IsClosed K)
    (hgc : ContinuousOn g K) (hg : BijOn g K S)
    (hhc : ContinuousOn h (closure Kᶜ)) (hh : BijOn h Kᶜ Sᶜ)
    (hgh : EqOn g h (K ∩ closure Kᶜ))
    (hht : Tendsto h (cocompact X) (cocompact Y)) :
    IsHomeomorph (K.piecewise g h) := by
  let H : X → Y := K.piecewise g h
  have hHg : EqOn H g K := K.piecewise_eqOn g h
  have hHh : EqOn H h Kᶜ := K.piecewise_eqOn_compl g h
  have hH_cl : EqOn H h (closure Kᶜ) := fun x hx ↦ by
    by_cases hxK : x ∈ K
    · exact (K.piecewise_eq_of_mem g h hxK).trans (hgh ⟨hxK, hx⟩)
    · exact K.piecewise_eq_of_notMem g h hxK
  have hHc : Continuous H := by
    have hcov : K ∪ closure Kᶜ = univ :=
      univ_subset_iff.mp ((union_compl_self K).symm.subset.trans
        (union_subset_union_right K subset_closure))
    rw [← continuousOn_univ, ← hcov]
    exact (hgc.congr hHg).union_of_isClosed (hhc.congr hH_cl) hK_closed isClosed_closure
  have hbij : Bijective H := by
    have h₁ : BijOn H K S := hg.congr hHg.symm
    have h₂ : BijOn H Kᶜ Sᶜ := hh.congr hHh.symm
    have hinj : InjOn H (K ∪ Kᶜ) := by
      rw [injOn_union disjoint_compl_right]
      exact ⟨h₁.injOn, h₂.injOn, fun x hx y hy hxy ↦ h₂.mapsTo hy (hxy ▸ h₁.mapsTo hx)⟩
    have h_union := h₁.union h₂ hinj
    rw [union_compl_self, union_compl_self] at h_union
    exact bijOn_univ.mp h_union
  have hHt : Tendsto H (cocompact X) (cocompact Y) := by
    refine hht.congr' ?_
    filter_upwards [hK_comp.compl_mem_cocompact] with x hx using (hHh hx).symm
  exact isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨hHc, (isProperMap_iff_tendsto_cocompact.mpr ⟨hHc, hHt⟩).isClosedMap, hbij⟩

/-- **Cocompact proper piecewise homeomorphism**: let `K ⊆ X` be compact and closed, and let `Y`
be a compactly coherent (e.g. compactly generated) Hausdorff space. If `g : X → Y` is continuous on
`K` and maps `K` bijectively onto `S ⊆ Y`, `h : X → Y` is continuous on `closure Kᶜ`, maps `Kᶜ`
bijectively onto `Sᶜ`, agrees with `g` on `K ∩ closure Kᶜ`, and tends to `cocompact Y` along
`cocompact X`, then the piecewise map equal to `g` on `K` and `h` on `Kᶜ` is a homeomorphism
`X ≃ₜ Y`. -/
def ofBijOnCompactCompl {g h : X → Y} {K : Set X} {S : Set Y}
    (hK_comp : IsCompact K) (hK_closed : IsClosed K)
    (hgc : ContinuousOn g K) (hg : BijOn g K S)
    (hhc : ContinuousOn h (closure Kᶜ)) (hh : BijOn h Kᶜ Sᶜ)
    (hgh : EqOn g h (K ∩ closure Kᶜ))
    (hht : Tendsto h (cocompact X) (cocompact Y)) : X ≃ₜ Y :=
  let : DecidablePred (· ∈ K) := Classical.decPred _
  (isHomeomorph_piecewise_of_bijOn_compactCompl
    hK_comp hK_closed hgc hg hhc hh hgh hht).homeomorph (K.piecewise g h)

/-- On the compact core `K`, `ofBijOnCompactCompl` evaluates to `g`. -/
@[simp, grind =] theorem ofBijOnCompactCompl_apply_of_mem {g h : X → Y} {K : Set X} {S : Set Y}
    (hK_comp : IsCompact K) (hK_closed : IsClosed K)
    (hgc : ContinuousOn g K) (hg : BijOn g K S)
    (hhc : ContinuousOn h (closure Kᶜ)) (hh : BijOn h Kᶜ Sᶜ)
    (hgh : EqOn g h (K ∩ closure Kᶜ))
    (hht : Tendsto h (cocompact X) (cocompact Y)) {x : X} (hx : x ∈ K) :
    ofBijOnCompactCompl hK_comp hK_closed hgc hg hhc hh hgh hht x = g x := by
  simp [ofBijOnCompactCompl, hx]

/-- Outside `K`, `ofBijOnCompactCompl` evaluates to `h`. -/
@[simp, grind =] theorem ofBijOnCompactCompl_apply_of_notMem {g h : X → Y} {K : Set X} {S : Set Y}
    (hK_comp : IsCompact K) (hK_closed : IsClosed K)
    (hgc : ContinuousOn g K) (hg : BijOn g K S)
    (hhc : ContinuousOn h (closure Kᶜ)) (hh : BijOn h Kᶜ Sᶜ)
    (hgh : EqOn g h (K ∩ closure Kᶜ))
    (hht : Tendsto h (cocompact X) (cocompact Y)) {x : X} (hx : x ∉ K) :
    ofBijOnCompactCompl hK_comp hK_closed hgc hg hhc hh hgh hht x = h x := by
  simp [ofBijOnCompactCompl, hx]

/-- Existential form of cocompact proper piecewise homeomorphism gluing, directly generalizing
`TauCeti.exists_homeomorph_of_bijOn_closedBall_compl` from closed balls in proper metric spaces to
arbitrary compact closed cores `K ⊆ X` and compactly coherent Hausdorff targets `Y`. -/
theorem exists_homeomorph_of_bijOn_isCompact_isClosed_compl {g h : X → Y} {K : Set X} {S : Set Y}
    (hK_comp : IsCompact K) (hK_closed : IsClosed K)
    (hgc : ContinuousOn g K) (hg : BijOn g K S)
    (hhc : ContinuousOn h (closure Kᶜ)) (hh : BijOn h Kᶜ Sᶜ)
    (hgh : EqOn g h (K ∩ closure Kᶜ))
    (hht : Tendsto h (cocompact X) (cocompact Y)) :
    ∃ e : X ≃ₜ Y, EqOn e g K ∧ EqOn e h Kᶜ :=
  ⟨ofBijOnCompactCompl hK_comp hK_closed hgc hg hhc hh hgh hht,
    fun _ ↦ ofBijOnCompactCompl_apply_of_mem hK_comp hK_closed hgc hg hhc hh hgh hht,
    fun _ ↦ ofBijOnCompactCompl_apply_of_notMem hK_comp hK_closed hgc hg hhc hh hgh hht⟩

end CocompactPiecewise

/-! ### 5. Finiteness Sharpness Counterexample and Nontrivial Witnesses on `ℝ` -/

section SharpnessAndWitnesses

/-- The harmonic sequence with limit `0` in `ℝ`: `{0} ∪ {1 / (n + 1) | n : ℕ}`. -/
def harmonicSingletonCoverSet : Set ℝ :=
  insert (0 : ℝ) (range fun n : ℕ ↦ 1 / ((n : ℝ) + 1))

/-- The noncompact integer-ray set in `ℝ`: `{0} ∪ {n + 1 | n : ℕ}`. -/
def natSingletonCoverSet : Set ℝ :=
  insert (0 : ℝ) (range fun n : ℕ ↦ (n : ℝ) + 1)

/-- The `k`-th point of `harmonicSingletonCoverSet`: `0` at `0` and `1 / (n + 1)` at `n + 1`. -/
def harmonicSingletonPoint : ℕ → harmonicSingletonCoverSet
  | 0 => ⟨0, mem_insert 0 _⟩
  | n + 1 => ⟨1 / ((n : ℝ) + 1), mem_insert_of_mem _ ⟨n, rfl⟩⟩

/-- The `k`-th point of `natSingletonCoverSet`: `0` at `0` and `n + 1` at `n + 1`. -/
def natSingletonPoint : ℕ → natSingletonCoverSet
  | 0 => ⟨0, mem_insert 0 _⟩
  | n + 1 => ⟨(n : ℝ) + 1, mem_insert_of_mem _ ⟨n, rfl⟩⟩

/-- The `k`-th singleton piece `{harmonicSingletonPoint k}` of `harmonicSingletonCoverSet`. -/
def harmonicSingletonPiece (k : ℕ) : Set harmonicSingletonCoverSet := {harmonicSingletonPoint k}

/-- The `k`-th singleton piece `{natSingletonPoint k}` of `natSingletonCoverSet`. -/
def natSingletonPiece (k : ℕ) : Set natSingletonCoverSet := {natSingletonPoint k}

/-- Every piece `harmonicSingletonPiece k` is closed in `harmonicSingletonCoverSet`. -/
theorem isClosed_harmonicSingletonPiece (k : ℕ) : IsClosed (harmonicSingletonPiece k) :=
  isClosed_singleton

/-- Every piece `natSingletonPiece k` is closed in `natSingletonCoverSet`. -/
theorem isClosed_natSingletonPiece (k : ℕ) : IsClosed (natSingletonPiece k) :=
  isClosed_singleton

/-- The countable family `harmonicSingletonPiece` covers `harmonicSingletonCoverSet`. -/
theorem iUnion_harmonicSingletonPiece : ⋃ k, harmonicSingletonPiece k = univ := by
  ext ⟨x, hx⟩
  simp only [mem_iUnion, mem_univ, iff_true]
  rcases hx with rfl | ⟨n, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨n + 1, rfl⟩

/-- The countable family `natSingletonPiece` covers `natSingletonCoverSet`. -/
theorem iUnion_natSingletonPiece : ⋃ k, natSingletonPiece k = univ := by
  ext ⟨y, hy⟩
  simp only [mem_iUnion, mem_univ, iff_true]
  rcases hy with rfl | ⟨n, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨n + 1, rfl⟩

/-- The map `harmonicSingletonPoint` is injective. -/
theorem harmonicSingletonPoint_injective : Injective harmonicSingletonPoint := by
  intro i j hij
  have hval : (harmonicSingletonPoint i : ℝ) = (harmonicSingletonPoint j : ℝ) :=
    congrArg Subtype.val hij
  rcases i with _ | n <;> rcases j with _ | m
  · rfl
  · change (0 : ℝ) = 1 / ((m : ℝ) + 1) at hval
    linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
  · change 1 / ((n : ℝ) + 1) = (0 : ℝ) at hval
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  · change 1 / ((n : ℝ) + 1) = 1 / ((m : ℝ) + 1) at hval
    rw [one_div, one_div] at hval
    exact congrArg (· + 1) (Nat.cast_injective (add_right_cancel (inv_injective hval)))

/-- The map `natSingletonPoint` is injective. -/
theorem natSingletonPoint_injective : Injective natSingletonPoint := by
  intro i j hij
  have hval : (natSingletonPoint i : ℝ) = (natSingletonPoint j : ℝ) :=
    congrArg Subtype.val hij
  rcases i with _ | n <;> rcases j with _ | m
  · rfl
  · change (0 : ℝ) = (m : ℝ) + 1 at hval
    linarith [show (0 : ℝ) < (m : ℝ) + 1 by positivity]
  · change (n : ℝ) + 1 = (0 : ℝ) at hval
    linarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity]
  · change (n : ℝ) + 1 = (m : ℝ) + 1 at hval
    exact congrArg (· + 1) (Nat.cast_injective (add_right_cancel hval))

/-- The singleton homeomorphism `harmonicSingletonPiece k ≃ₜ natSingletonPiece k`. -/
def harmonicToNatSingletonHomeomorph (k : ℕ) :
    harmonicSingletonPiece k ≃ₜ natSingletonPiece k :=
  let : Unique (harmonicSingletonPiece k) := Set.uniqueSingleton _
  let : Unique (natSingletonPiece k) := Set.uniqueSingleton _
  Homeomorph.homeomorphOfUnique _ _

/-- The countable singleton homeomorphism family `harmonicToNatSingletonHomeomorph` is pairwise
forward-and-backward compatible. -/
theorem isCompatibleCoverFamily_harmonicToNatSingletonHomeomorph :
    IsCompatibleCoverFamily harmonicToNatSingletonHomeomorph :=
  isCompatibleCoverFamily_of_pairwise_disjoint harmonicToNatSingletonHomeomorph
    (fun _ _ hij ↦ disjoint_singleton.mpr (harmonicSingletonPoint_injective.ne hij))
    (fun _ _ hij ↦ disjoint_singleton.mpr (natSingletonPoint_injective.ne hij))

/-- The harmonic singleton cover space `harmonicSingletonCoverSet` is compact. -/
theorem compactSpace_harmonicSingletonCoverSet : CompactSpace harmonicSingletonCoverSet :=
  isCompact_iff_compactSpace.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range

/-- The natural-number singleton cover space `natSingletonCoverSet` is not compact. -/
theorem not_compactSpace_natSingletonCoverSet : ¬ CompactSpace natSingletonCoverSet := by
  rw [← isCompact_iff_compactSpace]
  intro hcomp
  obtain ⟨C, hC⟩ := hcomp.isBounded.subset_ball 0
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hlt : dist ((n : ℝ) + 1) 0 < C := Metric.mem_ball.mp (hC (mem_insert_of_mem _ ⟨n, rfl⟩))
  rw [Real.dist_0_eq_abs, abs_of_pos (by positivity)] at hlt
  linarith

/-- **Finiteness sharpness for closed-cover gluing**: although `harmonicSingletonCoverSet` and
`natSingletonCoverSet` are covered by countable closed singleton families with pairwise compatible
homeomorphisms `harmonicToNatSingletonHomeomorph`, no homeomorphism exists between them. -/
theorem isEmpty_harmonicToNatSingleton_homeomorph :
    IsEmpty (harmonicSingletonCoverSet ≃ₜ natSingletonCoverSet) := by
  refine ⟨fun e ↦ not_compactSpace_natSingletonCoverSet ?_⟩
  have := compactSpace_harmonicSingletonCoverSet
  exact e.compactSpace

/-- Nontrivial positive witness on `ℝ`: gluing the scaling homeomorphism `x ↦ 2 * x` on `Iic 0`
and the identity `x ↦ x` on `Ici 0` via `glueClosedUnion` produces a global homeomorphism
`ℝ ≃ₜ ℝ`. -/
def doubleRealClosedGluingWitness : ℝ ≃ₜ ℝ :=
  glueClosedUnion (F₁ := Iic (0 : ℝ)) (F₂ := Ici (0 : ℝ))
    (G₁ := Iic (0 : ℝ)) (G₂ := Ici (0 : ℝ))
    isClosed_Iic isClosed_Ici Iic_union_Ici
    isClosed_Iic isClosed_Ici Iic_union_Ici
    { toFun := fun x ↦ ⟨x.val + x.val, add_nonpos x.property x.property⟩
      invFun := fun y ↦ ⟨(1 / 2 : ℝ) * y.val,
        mul_nonpos_of_nonneg_of_nonpos (by positivity) y.property⟩
      left_inv := fun x ↦ Subtype.ext (by ring)
      right_inv := fun y ↦ Subtype.ext (by ring)
      continuous_toFun := (continuous_subtypeVal.add continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_const.mul continuous_subtypeVal).subtype_mk _ }
    (Homeomorph.refl (Ici (0 : ℝ)))
    (fun x hx₁ hx₂ ↦ by simp [le_antisymm hx₁ hx₂])
    (fun y hy₁ hy₂ ↦ by simp [le_antisymm hy₁ hy₂])

/-- `doubleRealClosedGluingWitness` maps `-1` to `-2`. -/
@[simp] theorem doubleRealClosedGluingWitness_apply_neg :
    doubleRealClosedGluingWitness (-1 : ℝ) = -2 := by
  have hmem : (-1 : ℝ) ∈ Iic (0 : ℝ) := by norm_num
  rw [doubleRealClosedGluingWitness, glueClosedUnion_apply_left _ _ _ _ _ _ _ _ _ _ hmem]
  norm_num

/-- `doubleRealClosedGluingWitness` maps `1` to `1`. -/
@[simp] theorem doubleRealClosedGluingWitness_apply_pos :
    doubleRealClosedGluingWitness (1 : ℝ) = 1 := by
  have hmem : (1 : ℝ) ∈ Ici (0 : ℝ) := by norm_num
  rw [doubleRealClosedGluingWitness, glueClosedUnion_apply_right _ _ _ _ _ _ _ _ _ _ hmem]
  rfl

/-- Positive witness for `IsSeamCompatible` on `ℝ` along the inclusions of `Iic 0` and `Ici 0`. -/
theorem exists_isSeamCompatible_real :
    ∃ (e₁ : Iic (0 : ℝ) ≃ₜ Iic (0 : ℝ)) (e₂ : Ici (0 : ℝ) ≃ₜ Ici (0 : ℝ)),
      IsSeamCompatible Subtype.val Subtype.val Subtype.val Subtype.val e₁ e₂ :=
  ⟨Homeomorph.refl _, Homeomorph.refl _, IsSeamCompatible.refl _ _⟩

/-- Negative witness for `IsSeamCompatible` on `ℝ`: shifting `Iic 0` to `Iic 1` breaks seam
compatibility at `0` against the identity on `Ici 0`. -/
theorem exists_not_isSeamCompatible_real :
    ∃ (e₁ : Iic (0 : ℝ) ≃ₜ Iic (1 : ℝ)) (e₂ : Ici (0 : ℝ) ≃ₜ Ici (0 : ℝ)),
      ¬ IsSeamCompatible Subtype.val Subtype.val Subtype.val Subtype.val e₁ e₂ := by
  refine ⟨{ toFun := fun x ↦ ⟨x.val + 1, add_le_add_left x.property 1 |>.trans (by norm_num)⟩
            invFun := fun y ↦ ⟨y.val - 1, sub_nonpos.mpr y.property⟩
            left_inv := fun x ↦ Subtype.ext (by ring)
            right_inv := fun y ↦ Subtype.ext (by ring)
            continuous_toFun := (continuous_subtypeVal.add continuous_const).subtype_mk _
            continuous_invFun := (continuous_subtypeVal.sub continuous_const).subtype_mk _ },
    Homeomorph.refl _, fun h ↦ ?_⟩
  have h0 := (h ⟨0, le_rfl⟩ ⟨0, le_rfl⟩).mp rfl
  norm_num at h0

/-- Negative non-tautology witness for `Homeomorph.IsCompatibleCoverFamily` on `ℝ`: the `Bool`
family of `Set.univ` covers carrying `Homeomorph.refl ℝ` and `Homeomorph.addRight (1 : ℝ)` fails
overlap compatibility at `0`. -/
theorem exists_not_isCompatibleCoverFamily_real :
    ∃ (e : Bool → ((univ : Set ℝ) ≃ₜ (univ : Set ℝ))), ¬ IsCompatibleCoverFamily e := by
  let u := Homeomorph.Set.univ ℝ
  refine ⟨fun b ↦ cond b (.refl _) (u.trans ((Homeomorph.addRight (1 : ℝ)).trans u.symm)), ?_⟩
  intro h; have h0 := h.1 true false 0 trivial trivial; simp [u] at h0

end SharpnessAndWitnesses

end Homeomorph
