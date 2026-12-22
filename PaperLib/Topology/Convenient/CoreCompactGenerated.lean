module

public import PaperLib.Order.Domain.ChainComplete
public import PaperLib.Topology.Convenient.CartesianClosed
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Core-Compactly Generated Spaces, Products, and Directed-Complete Scott Spaces

This module develops core-compactly generated topological spaces (`Topology.CoreCompactCat`,
`TopologicalSpace.coreCompactlyGenerated`, `Topology.UCoreCompactlyGeneratedSpace`, and
`Topology.CoreCompactlyGeneratedSpace`) following Escardó--Lawson--Simpson:

1. Core-compact probe generation: characterization of open/closed sets and continuity out of
   `TopologicalSpace.coreCompactlyGenerated.{u} X`, quotient-map permanence, inclusion of
   core-compact, compactly generated, and sequential spaces into core-compactly generated spaces;
2. Products of core-compact spaces (`Topology.CoreCompactSpace.prod`) and the
   Escardó--Lawson--Simpson product theorem
   (`Topology.uCoreCompactlyGeneratedSpace_prod_of_coreCompactSpace_left` and `_right`);
3. Specialization-order invariance under `coreCompactlyGenerated`, $T_0$ preservation, and
   upper-set invariance of core-compactly generated open sets;
4. Well-ordered-chain characterization of Scott openness on directed-complete partial orders
   (`Topology.IsScott.isOpen_of_wellOrderedChain`) via transfinite cardinality induction,
   Escardó--Lawson--Simpson Lemma 4.6 (`Topology.WithScott.instUCoreCompactlyGeneratedSpace`)
   showing every directed-complete partial order equipped with the Scott topology is core-compactly
   generated, and the Goubault-Larrecq evaluation characterization of core-compactness
   (`Topology.coreCompactSpace_iff_isOpen_eval_withScott_opens`).

## Main declarations

- `Topology.CoreCompactCat`, `TopologicalSpace.coreCompactlyGenerated`,
  `Topology.UCoreCompactlyGeneratedSpace`, `Topology.CoreCompactlyGeneratedSpace`: core-compact
  probe spaces and the core-compactly generated topology.
- `Topology.CoreCompactSpace.prod`,
  `Topology.uCoreCompactlyGeneratedSpace_prod_of_coreCompactSpace_left`,
  `Topology.uCoreCompactlyGeneratedSpace_prod_of_coreCompactSpace_right`: core-compactness of binary
  products and Escardó--Lawson--Simpson Theorem 5.4.
- `Topology.specializes_coreCompactlyGenerated_iff`, `Topology.t0Space_coreCompactlyGenerated`,
  `Topology.stableUnderGeneralization_of_isOpen_coreCompactlyGenerated`: specialization order
  preservation and saturation of core-compactly generated open sets.
- `Topology.IsScott.isOpen_of_wellOrderedChain`,
  `Topology.WithScott.locallyCompactSpace_of_completeLinearOrder`,
  `Topology.WithScott.instUCoreCompactlyGeneratedSpace`,
  `Topology.coreCompactSpace_iff_isOpen_eval_withScott_opens`: well-ordered-chain Scott openness,
  core-compact generation of Scott spaces of dcpos, and evaluation characterization of
  core-compactness.
- `Topology.coreCompactlyGeneratedSpace_prop`, `Topology.coreCompactlyGeneratedSpace_real`,
  `Topology.coreCompactSpace_prod_real_prop`, `Topology.coreCompactlyGeneratedSpace_rat`,
  `Topology.not_isOpen_eval_withScott_opens_rat`: `[Nontrivial]` positive and separating witnesses.

## References

* Qingguo Li, Hualin Miao, *The core compactly generated topology*, arXiv:2305.00372 (2023)
  (source licensed under CC0 1.0).
-/

public section

open Filter Set TopologicalSpace Topology
open scoped Cardinal

universe u v w

namespace Topology

/-! ### 1. Core-Compact Probe Category and Core-Compactly Generated Topology -/

/-- Bundled core-compact topological spaces in universe `u` used as probe spaces. -/
structure CoreCompactCat : Type (u + 1) where
  /-- The underlying type of a core-compact probe space. -/
  carrier : Type u
  /-- The topological space structure on `carrier`. -/
  str : TopologicalSpace carrier
  /-- Witness that `(carrier, str)` is core-compact. -/
  isCoreCompact : PaperLib.CoreCompactSpace carrier

namespace CoreCompactCat

/-- Coercion of a bundled core-compact probe space to its underlying carrier type. -/
instance instCoeSort : CoeSort CoreCompactCat.{u} (Type u) := ⟨CoreCompactCat.carrier⟩

/-- Topological space instance on the carrier of a bundled core-compact probe space. -/
instance instTopologicalSpace (C : CoreCompactCat.{u}) : TopologicalSpace C := C.str

/-- Core-compactness instance on the carrier of a bundled core-compact probe space. -/
instance instCoreCompactSpace (C : CoreCompactCat.{u}) : PaperLib.CoreCompactSpace C :=
  C.isCoreCompact

/-- Construct an object of `Topology.CoreCompactCat.{u}` from a typeclass-equipped space. -/
@[expose]
def of (X : Type u) [TopologicalSpace X] [PaperLib.CoreCompactSpace X] : CoreCompactCat.{u} :=
  ⟨X, inferInstance, inferInstance⟩

@[simp] theorem coe_of (X : Type u) [TopologicalSpace X] [PaperLib.CoreCompactSpace X] :
    (of X : Type u) = X := rfl

/-- Default inhabited witness `ULift.{u} PUnit` in `Topology.CoreCompactCat.{u}`. -/
instance instInhabited : Inhabited CoreCompactCat.{u} := ⟨of (ULift.{u} PUnit)⟩

end CoreCompactCat

end Topology

namespace TopologicalSpace

/-- The core-compactly generated topology on a topological space `X`, coinduced by all
continuous maps from core-compact spaces in universe `u` into `X`. -/
@[instance_reducible]
def coreCompactlyGenerated (X : Type w) [TopologicalSpace X] : TopologicalSpace X :=
  generatedBy (fun C : CoreCompactCat.{u} ↦ C) (Y := X)

theorem coreCompactlyGenerated_def (X : Type w) [TopologicalSpace X] :
    coreCompactlyGenerated.{u} X = generatedBy (fun C : CoreCompactCat.{u} ↦ C) (Y := X) := by
  rfl

/-- The core-compactly generated topology is finer than (`≤`) the original topology. -/
theorem coreCompactlyGenerated_le (X : Type w) [tX : TopologicalSpace X] :
    coreCompactlyGenerated.{u} X ≤ tX :=
  generatedBy_le

/-- `coreCompactlyGenerated` is monotone with respect to refinement of topologies. -/
theorem coreCompactlyGenerated_mono {X : Type w} {t₁ t₂ : TopologicalSpace X} (h : t₁ ≤ t₂) :
    @coreCompactlyGenerated.{u} X t₁ ≤ @coreCompactlyGenerated.{u} X t₂ :=
  generatedBy_mono h

/-- Every compact Hausdorff space is core-compact, so the compactly generated topology is
finer than (`≤`) the core-compactly generated topology. -/
theorem compactlyGenerated_le_coreCompactlyGenerated (X : Type w) [TopologicalSpace X] :
    compactlyGenerated.{u} X ≤ coreCompactlyGenerated.{u} X := by
  rw [← generatedBy_compHaus]
  refine iSup₂_le fun K f ↦ ?_
  have : PaperLib.CoreCompactSpace K := inferInstance
  exact le_iSup₂_of_le (CoreCompactCat.of K) f le_rfl

end TopologicalSpace

namespace Topology

/-- A topological space `X` is `u`-core-compactly generated if its topology coincides with (i.e., is
finer than) the topology coinduced by all continuous maps from core-compact spaces in `Type u`. -/
@[univ_out_params]
class UCoreCompactlyGeneratedSpace (X : Type v) [t : TopologicalSpace X] : Prop where
  /-- The topology of `X` is finer than `TopologicalSpace.coreCompactlyGenerated.{u} X`. -/
  le_coreCompactlyGenerated : t ≤ TopologicalSpace.coreCompactlyGenerated.{u} X

/-- Same-universe specialization of `Topology.UCoreCompactlyGeneratedSpace` for `X : Type u`. -/
abbrev CoreCompactlyGeneratedSpace (X : Type u) [TopologicalSpace X] : Prop :=
  UCoreCompactlyGeneratedSpace.{u} X

/-- Equivalence between `Topology.IsGeneratedBy` for `CoreCompactCat.{u}` probes and
`Topology.UCoreCompactlyGeneratedSpace.{u}`. -/
theorem isGeneratedBy_coreCompactCat_iff (X : Type v) [TopologicalSpace X] :
    IsGeneratedBy (fun C : CoreCompactCat.{u} ↦ C) X ↔ UCoreCompactlyGeneratedSpace.{u} X := by
  rw [IsGeneratedBy.iff_le_generatedBy, ← TopologicalSpace.coreCompactlyGenerated_def]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.le_coreCompactlyGenerated⟩

/-- The `coreCompactlyGenerated` topology is idempotent: taking it again yields the same
topology. -/
theorem coreCompactlyGenerated_coreCompactlyGenerated (X : Type v) [TopologicalSpace X] :
    @TopologicalSpace.coreCompactlyGenerated.{u} X
        (TopologicalSpace.coreCompactlyGenerated.{u} X) =
      TopologicalSpace.coreCompactlyGenerated.{u} X :=
  @generatedBy_generatedBy CoreCompactCat.{u} (fun C ↦ C) _ X _

section CoreCompactGeneratedBasic

variable {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

instance instIsGeneratedByCoreCompactCat [UCoreCompactlyGeneratedSpace.{u} X] :
    IsGeneratedBy (fun C : CoreCompactCat.{u} ↦ C) X :=
  (isGeneratedBy_coreCompactCat_iff X).mpr inferInstance

/-- If `X` is `u`-core-compactly generated, its topology equals `coreCompactlyGenerated.{u} X`. -/
theorem eq_coreCompactlyGenerated [UCoreCompactlyGeneratedSpace.{u} X] :
    ‹TopologicalSpace X› = TopologicalSpace.coreCompactlyGenerated.{u} X :=
  le_antisymm UCoreCompactlyGeneratedSpace.le_coreCompactlyGenerated
    (TopologicalSpace.coreCompactlyGenerated_le X)

/-- Open sets in `TopologicalSpace.coreCompactlyGenerated.{u} X` are precisely subsets whose
preimage under every continuous map from a `Type u` core-compact space is open. -/
theorem isOpen_coreCompactlyGenerated_iff {U : Set X} :
    IsOpen[TopologicalSpace.coreCompactlyGenerated.{u} X] U ↔
      ∀ (C : Type u) [TopologicalSpace C] [PaperLib.CoreCompactSpace C] (f : C → X),
        Continuous f → IsOpen (f ⁻¹' U) := by
  have h1 : IsOpen[TopologicalSpace.coreCompactlyGenerated.{u} X] U ↔
      IsOpen (WithGeneratedByTopology.equiv
        (X := fun C : CoreCompactCat.{u} ↦ C) (Y := X) ⁻¹' U) := Iff.rfl
  rw [h1, WithGeneratedByTopology.isOpen_iff]
  refine ⟨fun h C _ _ f hf ↦ h (i := CoreCompactCat.of C) ⟨f, hf⟩, fun h C f ↦ ?_⟩
  exact h C f f.continuous

/-- Closed sets in `TopologicalSpace.coreCompactlyGenerated.{u} X` are precisely subsets whose
preimage under every continuous map from a `Type u` core-compact space is closed. -/
theorem isClosed_coreCompactlyGenerated_iff {F : Set X} :
    IsClosed[TopologicalSpace.coreCompactlyGenerated.{u} X] F ↔
      ∀ (C : Type u) [TopologicalSpace C] [PaperLib.CoreCompactSpace C] (f : C → X),
        Continuous f → IsClosed (f ⁻¹' F) := by
  rw [← @isOpen_compl_iff _ F (TopologicalSpace.coreCompactlyGenerated.{u} X),
    isOpen_coreCompactlyGenerated_iff]
  simp only [preimage_compl, isOpen_compl_iff]

/-- Continuity out of `(X, coreCompactlyGenerated.{u} X)` reduces to continuity of compositions
with continuous maps from `Type u` core-compact spaces. -/
theorem continuous_from_coreCompactlyGenerated_iff {f : X → Y} :
    Continuous[TopologicalSpace.coreCompactlyGenerated.{u} X, ‹TopologicalSpace Y›] f ↔
      ∀ (C : Type u) [TopologicalSpace C] [PaperLib.CoreCompactSpace C] (g : C → X),
        Continuous g → Continuous (f ∘ g) := by
  simp only [continuous_def, isOpen_coreCompactlyGenerated_iff, preimage_comp]
  exact ⟨fun h C _ _ g hg U hU ↦ h U hU C g hg, fun h U hU C _ _ g hg ↦ h C g hg U hU⟩

/-- Open-set characterization of `Topology.UCoreCompactlyGeneratedSpace`. -/
theorem uCoreCompactlyGeneratedSpace_iff_isOpen :
    UCoreCompactlyGeneratedSpace.{u} X ↔
      ∀ U : Set X,
        (∀ (C : CoreCompactCat.{u}) (f : C(C, X)), IsOpen (f ⁻¹' U)) → IsOpen U := by
  refine ⟨fun h U hU ↦ ?_, fun h ↦ ⟨fun U hU ↦ h U fun C f ↦ ?_⟩⟩
  · exact h.le_coreCompactlyGenerated U
      (isOpen_coreCompactlyGenerated_iff.mpr fun C _ _ f hf ↦ hU (CoreCompactCat.of C) ⟨f, hf⟩)
  · exact isOpen_coreCompactlyGenerated_iff.mp hU C f f.continuous

/-- Same-universe open-set characterization of `Topology.CoreCompactlyGeneratedSpace`. -/
theorem coreCompactlyGeneratedSpace_iff_isOpen {Z : Type u} [TopologicalSpace Z] :
    CoreCompactlyGeneratedSpace Z ↔
      ∀ U : Set Z,
        (∀ (C : CoreCompactCat.{u}) (f : C(C, Z)), IsOpen (f ⁻¹' U)) → IsOpen U :=
  uCoreCompactlyGeneratedSpace_iff_isOpen

/-- Same-universe continuous-map characterization of `Topology.CoreCompactlyGeneratedSpace`. -/
theorem coreCompactlyGeneratedSpace_iff_continuous {Z : Type u} [tZ : TopologicalSpace Z] :
    CoreCompactlyGeneratedSpace Z ↔
      ∀ (W : Type u) [TopologicalSpace W] (f : Z → W),
        (∀ (C : CoreCompactCat.{u}) (g : C(C, Z)), Continuous (f ∘ g)) → Continuous f := by
  refine ⟨fun h W _ f hf ↦ ?_, fun h ↦ ⟨?_,⟩⟩
  · rw [eq_coreCompactlyGenerated (X := Z)]
    exact continuous_from_coreCompactlyGenerated_iff.mpr fun C _ _ g hg ↦
      hf (CoreCompactCat.of C) ⟨g, hg⟩
  · refine continuous_id_iff_le.mp (@h Z (@TopologicalSpace.coreCompactlyGenerated.{u} Z tZ) id
      fun C g ↦ ?_)
    rw [continuous_def]
    intro U hU
    exact isOpen_coreCompactlyGenerated_iff.mp hU C g g.continuous

/-- Construct `UCoreCompactlyGeneratedSpace` from the bundled core-compact open-set test. -/
theorem uCoreCompactlyGeneratedSpace_of_isOpen
    (h : ∀ U : Set X,
      (∀ (C : CoreCompactCat.{u}) (f : C(C, X)), IsOpen (f ⁻¹' U)) → IsOpen U) :
    UCoreCompactlyGeneratedSpace.{u} X :=
  uCoreCompactlyGeneratedSpace_iff_isOpen.mpr h

/-- Construct `UCoreCompactlyGeneratedSpace` from the bundled core-compact closed-set test. -/
theorem uCoreCompactlyGeneratedSpace_of_isClosed
    (h : ∀ F : Set X,
      (∀ (C : CoreCompactCat.{u}) (f : C(C, X)), IsClosed (f ⁻¹' F)) → IsClosed F) :
    UCoreCompactlyGeneratedSpace.{u} X :=
  uCoreCompactlyGeneratedSpace_of_isOpen fun U hU ↦
    isClosed_compl_iff.mp <| h Uᶜ fun C f ↦ (hU C f).isClosed_compl

/-- In a `u`-core-compactly generated space, `U` is open once every `f ⁻¹' U` is open for
continuous maps from `CoreCompactCat.{u}` probes. -/
theorem UCoreCompactlyGeneratedSpace.isOpen [UCoreCompactlyGeneratedSpace.{u} X] {U : Set X}
    (hU : ∀ (C : CoreCompactCat.{u}) (f : C(C, X)), IsOpen (f ⁻¹' U)) :
    IsOpen U :=
  uCoreCompactlyGeneratedSpace_iff_isOpen.mp inferInstance U hU

/-- In a `u`-core-compactly generated space, `F` is closed once every `f ⁻¹' F` is closed for
continuous maps from `CoreCompactCat.{u}` probes. -/
theorem UCoreCompactlyGeneratedSpace.isClosed [UCoreCompactlyGeneratedSpace.{u} X] {F : Set X}
    (hF : ∀ (C : CoreCompactCat.{u}) (f : C(C, X)), IsClosed (f ⁻¹' F)) :
    IsClosed F := by
  rw [← isOpen_compl_iff]
  exact UCoreCompactlyGeneratedSpace.isOpen fun C f ↦ by
    simpa only [preimage_compl] using (hF C f).isOpen_compl

/-- If `X` is `u`-core-compactly generated and `f : X → Y` is continuous out of every continuous
composition with a `CoreCompactCat.{u}` probe, then `f` is continuous. -/
theorem continuous_from_uCoreCompactlyGeneratedSpace [UCoreCompactlyGeneratedSpace.{u} X]
    (f : X → Y)
    (hf : ∀ (C : CoreCompactCat.{u}) (g : C(C, X)), Continuous (f ∘ g)) :
    Continuous f :=
  continuous_le_dom UCoreCompactlyGeneratedSpace.le_coreCompactlyGenerated
    (continuous_from_coreCompactlyGenerated_iff.mpr fun C _ _ g hg ↦
      hf (CoreCompactCat.of C) ⟨g, hg⟩)

/-- `WithGeneratedByTopology (fun C : CoreCompactCat.{u} ↦ C) X` is `u`-core-compactly
generated. -/
instance instUCoreCompactlyGeneratedSpaceWithCoreCompactGen :
    UCoreCompactlyGeneratedSpace.{u}
      (WithGeneratedByTopology (fun C : CoreCompactCat.{u} ↦ C) X) :=
  (isGeneratedBy_coreCompactCat_iff _).mp inferInstance

/-- Every quotient map preserves `UCoreCompactlyGeneratedSpace`. -/
theorem uCoreCompactlyGeneratedSpace_of_isQuotientMap [UCoreCompactlyGeneratedSpace.{u} X]
    {q : X → Y} (hq : IsQuotientMap q) :
    UCoreCompactlyGeneratedSpace.{u} Y :=
  (isGeneratedBy_coreCompactCat_iff Y).mp (hq.isGeneratedBy (X := fun C : CoreCompactCat.{u} ↦ C))

/-- Homeomorphisms preserve `UCoreCompactlyGeneratedSpace`. -/
theorem uCoreCompactlyGeneratedSpace_congr (e : X ≃ₜ Y) :
    UCoreCompactlyGeneratedSpace.{u} X ↔ UCoreCompactlyGeneratedSpace.{u} Y :=
  ⟨fun _ ↦ uCoreCompactlyGeneratedSpace_of_isQuotientMap e.isQuotientMap,
   fun _ ↦ uCoreCompactlyGeneratedSpace_of_isQuotientMap e.symm.isQuotientMap⟩

/-- Every `u`-compactly generated space is `u`-core-compactly generated. -/
theorem uCoreCompactlyGeneratedSpace_of_uCompactlyGeneratedSpace [UCompactlyGeneratedSpace.{u} X] :
    UCoreCompactlyGeneratedSpace.{u} X where
  le_coreCompactlyGenerated :=
    UCompactlyGeneratedSpace.le_compactlyGenerated.trans
      (TopologicalSpace.compactlyGenerated_le_coreCompactlyGenerated X)

/-- Every core-compact space in `Type u` is core-compactly generated. -/
instance instCoreCompactlyGeneratedSpaceOfCoreCompactSpace (Z : Type u) [TopologicalSpace Z]
    [PaperLib.CoreCompactSpace Z] : CoreCompactlyGeneratedSpace Z :=
  (isGeneratedBy_coreCompactCat_iff Z).mp
    (inferInstanceAs (IsGeneratedBy (fun C : CoreCompactCat.{u} ↦ C) (CoreCompactCat.of Z)))

/-- Every sequential space is `u`-core-compactly generated for every universe `u`. -/
instance (priority := 100) instUCoreCompactlyGeneratedSpaceOfSequentialSpace [SequentialSpace X] :
    UCoreCompactlyGeneratedSpace.{u} X :=
  uCoreCompactlyGeneratedSpace_of_uCompactlyGeneratedSpace

/-- Every discrete space is `u`-core-compactly generated. -/
instance instUCoreCompactlyGeneratedSpaceOfDiscreteTopology [DiscreteTopology X] :
    UCoreCompactlyGeneratedSpace.{u} X :=
  uCoreCompactlyGeneratedSpace_of_uCompactlyGeneratedSpace

/-- A quotient of a `u`-core-compactly generated space is `u`-core-compactly generated. -/
instance instUCoreCompactlyGeneratedSpaceQuotient {S : Setoid X}
    [UCoreCompactlyGeneratedSpace.{u} X] :
    UCoreCompactlyGeneratedSpace.{u} (Quotient S) :=
  uCoreCompactlyGeneratedSpace_of_isQuotientMap isQuotientMap_quotient_mk'

/-- A disjoint sum of `u`-core-compactly generated spaces is `u`-core-compactly generated. -/
instance instUCoreCompactlyGeneratedSpaceSum [UCoreCompactlyGeneratedSpace.{u} X]
    [UCoreCompactlyGeneratedSpace.{u} Y] :
    UCoreCompactlyGeneratedSpace.{u} (X ⊕ Y) :=
  (isGeneratedBy_coreCompactCat_iff (X ⊕ Y)).mp inferInstance

/-- An indexed sigma sum of `u`-core-compactly generated spaces is `u`-core-compactly generated. -/
instance instUCoreCompactlyGeneratedSpaceSigma {ι : Type w} {Z : ι → Type v}
    [∀ i, TopologicalSpace (Z i)] [∀ i, UCoreCompactlyGeneratedSpace.{u} (Z i)] :
    UCoreCompactlyGeneratedSpace.{u} (Σ i, Z i) :=
  (isGeneratedBy_coreCompactCat_iff (Σ i, Z i)).mp inferInstance

end CoreCompactGeneratedBasic

/-! ### 2. Products of Core-Compact and Core-Compactly Generated Spaces -/

section Products

/-- The binary product of two core-compact spaces is core-compact. -/
theorem CoreCompactSpace.prod {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PaperLib.CoreCompactSpace X] [PaperLib.CoreCompactSpace Y] :
    PaperLib.CoreCompactSpace (X × Y) := by
  rw [PaperLib.coreCompactSpace_iff_forall_eq_sSup_wayBelow]
  intro W
  refine le_antisymm (fun p hpW ↦ ?_) (sSup_le fun _ hV ↦ hV.le)
  obtain ⟨U₀, V₀, hU₀o, hV₀o, hxU₀, hyV₀, hUV⟩ := isOpen_prod_iff.mp W.isOpen p.1 p.2 hpW
  obtain ⟨U₁, hxU₁, hU₁₀⟩ :=
    PaperLib.CoreCompactSpace.exists_wayBelow_mem (U := ⟨U₀, hU₀o⟩) hxU₀
  obtain ⟨V₁, hyV₁, hV₁₀⟩ :=
    PaperLib.CoreCompactSpace.exists_wayBelow_mem (U := ⟨V₀, hV₀o⟩) hyV₀
  let P₁ : Opens (X × Y) := ⟨(U₁ : Set X) ×ˢ (V₁ : Set Y), U₁.isOpen.prod V₁.isOpen⟩
  have hPW : Order.WayBelow P₁ W := by
    rw [PaperLib.TopologicalSpace.Opens.wayBelow_iff_ultrafilter]
    intro 𝒰 hP₁𝒰
    have hU₁𝒰 : (U₁ : Set X) ∈ 𝒰.map Prod.fst :=
      Filter.mem_map.mpr (mem_of_superset hP₁𝒰 fun q (hq : q.1 ∈ U₁ ∧ q.2 ∈ V₁) ↦ hq.1)
    have hV₁𝒰 : (V₁ : Set Y) ∈ 𝒰.map Prod.snd :=
      Filter.mem_map.mpr (mem_of_superset hP₁𝒰 fun q (hq : q.1 ∈ U₁ ∧ q.2 ∈ V₁) ↦ hq.2)
    obtain ⟨x', hx'U₀, hx'lim⟩ :=
      PaperLib.TopologicalSpace.Opens.wayBelow_iff_ultrafilter.mp hU₁₀ (𝒰.map Prod.fst) hU₁𝒰
    obtain ⟨y', hy'V₀, hy'lim⟩ :=
      PaperLib.TopologicalSpace.Opens.wayBelow_iff_ultrafilter.mp hV₁₀ (𝒰.map Prod.snd) hV₁𝒰
    refine ⟨(x', y'), hUV ⟨hx'U₀, hy'V₀⟩, ?_⟩
    rw [nhds_prod_eq, Filter.prod_eq_inf]
    exact le_inf (map_le_iff_le_comap.mp hx'lim) (map_le_iff_le_comap.mp hy'lim)
  exact Opens.mem_sSup.mpr ⟨P₁, hPW, ⟨hxU₁, hyV₁⟩⟩

private theorem isQuotientMap_sigmaEvalCoreCompact (A : Type v) [TopologicalSpace A]
    [UCoreCompactlyGeneratedSpace.{u} A] :
    IsQuotientMap (fun (x : (f : (C : CoreCompactCat.{u}) × C(C, A)) × f.1) ↦ x.1.2 x.2) := by
  rw [isQuotientMap_iff]
  refine ⟨⟨?_⟩, fun a ↦ ⟨⟨⟨CoreCompactCat.of PUnit.{u + 1}, ContinuousMap.const _ a⟩,
    PUnit.unit⟩, rfl⟩⟩
  have h := IsGeneratedBy.generatedBy_eq (X := fun C : CoreCompactCat.{u} ↦ C) (Y := A)
  rw [TopologicalSpace.generatedBy_eq_coinduced] at h
  exact h.symm

/-- Probe product step: `A × K` is `u`-core-compactly generated whenever `A` is
`u`-core-compactly generated and `K : Type u` is core-compact. -/
theorem uCoreCompactlyGeneratedSpace_prod_coreCompact_right {A : Type v} (K : Type u)
    [TopologicalSpace A] [TopologicalSpace K] [UCoreCompactlyGeneratedSpace.{u} A]
    [PaperLib.CoreCompactSpace K] :
    UCoreCompactlyGeneratedSpace.{u} (A × K) := by
  have hq := PaperLib.Topology.IsQuotientMap.prodMap_id_of_coreCompactSpace (X := K)
    (isQuotientMap_sigmaEvalCoreCompact.{u, v} A)
  have hq' := hq.comp (Homeomorph.sigmaProdDistrib).symm.isQuotientMap
  have hgen : ∀ f : (C : CoreCompactCat.{u}) × C(C, A),
      UCoreCompactlyGeneratedSpace.{u} (f.1 × K) := fun f ↦ by
    have : PaperLib.CoreCompactSpace (f.1 × K) := CoreCompactSpace.prod
    exact instCoreCompactlyGeneratedSpaceOfCoreCompactSpace (f.1 × K)
  exact uCoreCompactlyGeneratedSpace_of_isQuotientMap hq'

/-- Probe product step: `K × A` is `u`-core-compactly generated whenever `K : Type u` is
core-compact and `A` is `u`-core-compactly generated. -/
theorem uCoreCompactlyGeneratedSpace_prod_coreCompact_left (K : Type u) {A : Type v}
    [TopologicalSpace K] [TopologicalSpace A] [PaperLib.CoreCompactSpace K]
    [UCoreCompactlyGeneratedSpace.{u} A] :
    UCoreCompactlyGeneratedSpace.{u} (K × A) := by
  have : UCoreCompactlyGeneratedSpace.{u} (A × K) :=
    uCoreCompactlyGeneratedSpace_prod_coreCompact_right K
  exact (uCoreCompactlyGeneratedSpace_congr (Homeomorph.prodComm A K)).mp this

/-- **Escardó--Lawson--Simpson Theorem 5.4 (left core-compact factor)**: if `A` is core-compact
and `u`-core-compactly generated, and `B` is `u`-core-compactly generated, then `A × B` is
`u`-core-compactly generated. -/
theorem uCoreCompactlyGeneratedSpace_prod_of_coreCompactSpace_left {A : Type v} {B : Type w}
    [TopologicalSpace A] [TopologicalSpace B]
    [PaperLib.CoreCompactSpace A] [UCoreCompactlyGeneratedSpace.{u} A]
    [UCoreCompactlyGeneratedSpace.{u} B] :
    UCoreCompactlyGeneratedSpace.{u} (A × B) := by
  have hqB := PaperLib.Topology.IsQuotientMap.prodMap_id_of_coreCompactSpace (X := A)
    (isQuotientMap_sigmaEvalCoreCompact.{u, w} B)
  have hqBA := hqB.comp (Homeomorph.sigmaProdDistrib).symm.isQuotientMap
  have hgen : ∀ f : (C : CoreCompactCat.{u}) × C(C, B),
      UCoreCompactlyGeneratedSpace.{u} (f.1 × A) :=
    fun f ↦ uCoreCompactlyGeneratedSpace_prod_coreCompact_left f.1
  have hBA : UCoreCompactlyGeneratedSpace.{u} (B × A) :=
    uCoreCompactlyGeneratedSpace_of_isQuotientMap hqBA
  exact (uCoreCompactlyGeneratedSpace_congr (Homeomorph.prodComm B A)).mp hBA

/-- **Escardó--Lawson--Simpson Theorem 5.4 (right core-compact factor)**: if `A` is
`u`-core-compactly generated and `B` is core-compact and `u`-core-compactly generated, then
`A × B` is `u`-core-compactly generated. -/
theorem uCoreCompactlyGeneratedSpace_prod_of_coreCompactSpace_right {A : Type v} {B : Type w}
    [TopologicalSpace A] [TopologicalSpace B]
    [UCoreCompactlyGeneratedSpace.{u} A] [PaperLib.CoreCompactSpace B]
    [UCoreCompactlyGeneratedSpace.{u} B] :
    UCoreCompactlyGeneratedSpace.{u} (A × B) := by
  have hBA : UCoreCompactlyGeneratedSpace.{u} (B × A) :=
    uCoreCompactlyGeneratedSpace_prod_of_coreCompactSpace_left
  exact (uCoreCompactlyGeneratedSpace_congr (Homeomorph.prodComm B A)).mp hBA

end Products

/-! ### 3. Specialization Order and Upper-Set Preservation -/

section Specialization

private lemma finite_locallyCompactSpace {C : Type*} [TopologicalSpace C] [Finite C] :
    LocallyCompactSpace C := by
  refine ⟨fun x N hN ↦ ?_⟩
  obtain ⟨U, hUN, hUo, hxU⟩ := mem_nhds_iff.mp hN
  exact ⟨U, hUo.mem_nhds hxU, hUN, Set.toFinite U |>.isCompact⟩

/-- `ULift.{u} Prop` (lifted Sierpiński space) is core-compact. -/
theorem coreCompactSpace_ulift_prop : PaperLib.CoreCompactSpace (ULift.{u} Prop) := by
  let _ : LocallyCompactSpace (ULift.{u} Prop) := finite_locallyCompactSpace
  exact inferInstance

private lemma isOpen_ulift_singleton_true :
    IsOpen ({ULift.up True} : Set (ULift.{u} Prop)) := by
  have heq : ({ULift.up True} : Set (ULift.{u} Prop)) = ULift.down ⁻¹' ({True} : Set Prop) := by
    ext ⟨p⟩; simp
  rw [heq]
  exact isOpen_singleton_true.preimage continuous_uliftDown

/-- Taking `TopologicalSpace.coreCompactlyGenerated.{u}` preserves the specialization preorder on
any topological space `X`. -/
theorem specializes_coreCompactlyGenerated_iff {X : Type v} [tX : TopologicalSpace X] {x y : X} :
    @Specializes X (TopologicalSpace.coreCompactlyGenerated.{u} X) x y ↔ x ⤳ y := by
  classical
  constructor
  · intro h
    rw [specializes_iff_forall_open]
    intro U hU hy
    exact @Specializes.mem_open X (TopologicalSpace.coreCompactlyGenerated.{u} X) x y U h
      (TopologicalSpace.coreCompactlyGenerated_le X U hU) hy
  · intro hxy
    let C := ULift.{u} Prop
    have hCc : PaperLib.CoreCompactSpace C := coreCompactSpace_ulift_prop.{u}
    let f : C → X := fun p ↦ if p.down then x else y
    have hf : Continuous f := by
      rw [continuous_def]
      intro U hU
      by_cases hy : y ∈ U
      · have hx : x ∈ U := hxy.mem_open hU hy
        have hpre : f ⁻¹' U = Set.univ := by
          ext ⟨p⟩
          by_cases hp : p <;> simp [f, hp, hx, hy]
        rw [hpre]; exact isOpen_univ
      · by_cases hx : x ∈ U
        · have hpre : f ⁻¹' U = {ULift.up True} := by
            ext ⟨p⟩
            by_cases hp : p
            · simp [f, hp, hx]
            · simp only [f, hp, ite_false, mem_singleton_iff, mem_preimage, hy, false_iff]
              intro heq
              have hFT : False = True := congrArg ULift.down heq
              exact False.elim (hFT ▸ trivial)
          rw [hpre]; exact isOpen_ulift_singleton_true
        · have hpre : f ⁻¹' U = ∅ := by
            ext ⟨p⟩
            by_cases hp : p <;> simp [f, hp, hx, hy]
          rw [hpre]; exact isOpen_empty
    have hsp : (ULift.up True : C) ⤳ ULift.up False := by
      rw [specializes_iff_forall_open]
      intro V hV hF
      have himg : IsOpen (ULift.up ⁻¹' V : Set Prop) := hV.preimage continuous_uliftUp
      have hFu : False ∈ (ULift.up ⁻¹' V : Set Prop) := hF
      have hTu : True ∈ (ULift.up ⁻¹' V : Set Prop) :=
        (Filter.mem_top.mp (nhds_false ▸ himg.mem_nhds hFu)) ▸ mem_univ True
      exact hTu
    rw [@specializes_iff_forall_open X (TopologicalSpace.coreCompactlyGenerated.{u} X)]
    intro U hU hyU
    have hfU : IsOpen (f ⁻¹' U) :=
      isOpen_coreCompactlyGenerated_iff.mp hU C f hf
    have hFalseMem : (ULift.up False : C) ∈ f ⁻¹' U := by simpa [f] using hyU
    have hTrueMem : (ULift.up True : C) ∈ f ⁻¹' U := hsp.mem_open hfU hFalseMem
    simpa [f] using hTrueMem

/-- The core-compactly generated refinement of any $T_0$ space is again $T_0$. -/
theorem t0Space_coreCompactlyGenerated {X : Type v} [tX : TopologicalSpace X] [hT0 : T0Space X] :
    @T0Space X (TopologicalSpace.coreCompactlyGenerated.{u} X) := by
  refine @T0Space.mk X (TopologicalSpace.coreCompactlyGenerated.{u} X) fun x y h ↦ ?_
  have h' : Inseparable x y := by
    rw [inseparable_iff_specializes_and]
    rw [@inseparable_iff_specializes_and X (TopologicalSpace.coreCompactlyGenerated.{u} X)] at h
    exact ⟨specializes_coreCompactlyGenerated_iff.mp h.1,
      specializes_coreCompactlyGenerated_iff.mp h.2⟩
  exact hT0.t0 h'

/-- Every open set of `TopologicalSpace.coreCompactlyGenerated.{u} X` is saturated
(`StableUnderGeneralization`) in the original topology `X`. -/
theorem stableUnderGeneralization_of_isOpen_coreCompactlyGenerated {X : Type v}
    [tX : TopologicalSpace X] {U : Set X}
    (hU : IsOpen[TopologicalSpace.coreCompactlyGenerated.{u} X] U) :
    StableUnderGeneralization U := by
  intro x y hyx hxU
  have hsp : @Specializes X (TopologicalSpace.coreCompactlyGenerated.{u} X) y x :=
    specializes_coreCompactlyGenerated_iff.mpr hyx
  exact @Specializes.mem_open X (TopologicalSpace.coreCompactlyGenerated.{u} X) y x U hsp hU hxU

end Specialization

/-! ### 4. Well-Ordered Chain Scott Openness, Escardó Lemma 4.6, and Evaluation -/

section WellOrderedAndScott

private lemma exists_directedOn_closure_card_le_aux {P : Type u} [Preorder P] {D S : Set P}
    (hSD : S ⊆ D) (hSne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    ∃ T : Set P, S ⊆ T ∧ T ⊆ D ∧ T.Nonempty ∧ DirectedOn (· ≤ ·) T ∧ #T ≤ max ℵ₀ #S := by
  classical
  have hpair : ∀ x y : D, ∃ z : D, (x : P) ≤ z ∧ (y : P) ≤ z := fun x y ↦ by
    obtain ⟨z, hzD, hxz, hyz⟩ := hdir x.val x.property y.val y.property
    exact ⟨⟨z, hzD⟩, hxz, hyz⟩
  choose ub hub₁ hub₂ using hpair
  let step : Set D → Set D := fun A ↦ A ∪ (fun p : A × A ↦ ub p.1.val p.2.val) '' Set.univ
  let A₀ : Set D := (↑) ⁻¹' S
  let F : ℕ → Set D := fun n ↦ Nat.rec A₀ (fun _ prev ↦ step prev) n
  have hF_mono : ∀ n, F n ⊆ F (n + 1) := fun n _ hx ↦ Or.inl hx
  have hF_le : ∀ {m n}, m ≤ n → F m ⊆ F n := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (hF_mono _)
  let U : Set D := ⋃ n, F n
  let T : Set P := (↑) '' U
  have hST : S ⊆ T := fun x hxS ↦ ⟨⟨x, hSD hxS⟩, Set.mem_iUnion.mpr ⟨0, hxS⟩, rfl⟩
  have hTD : T ⊆ D := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hTne : T.Nonempty := hSne.mono hST
  have hTdir : DirectedOn (· ≤ ·) T := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    let k := max m n
    have hxk : x ∈ F k := hF_le (le_max_left m n) hm
    have hyk : y ∈ F k := hF_le (le_max_right m n) hn
    refine ⟨(ub x y : P), ⟨ub x y, Set.mem_iUnion.mpr ⟨k + 1, Or.inr ?_⟩, rfl⟩,
      hub₁ x y, hub₂ x y⟩
    exact ⟨(⟨x, hxk⟩, ⟨y, hyk⟩), Set.mem_univ _, rfl⟩
  let μ : Cardinal.{u} := max ℵ₀ #S
  have hμ_inf : ℵ₀ ≤ μ := le_max_left _ _
  have hF_card : ∀ n, #↥(F n) ≤ μ := by
    intro n
    induction n with
    | zero =>
      have hA₀ : #↥(F 0) = #S := Cardinal.mk_congr
        { toFun := fun x ↦ ⟨x.val.val, x.property⟩
          invFun := fun x ↦ ⟨⟨x.val, hSD x.property⟩, x.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact hA₀.le.trans (le_max_right _ _)
    | succ n ihn =>
      have hstep : #↥(step (F n)) ≤ #↥(F n) + #↥(F n) * #↥(F n) := by
        refine (Cardinal.mk_union_le (F n) _).trans (add_le_add le_rfl ?_)
        let g : ↥(F n) × ↥(F n) → D := fun p ↦ ub p.1.val p.2.val
        calc #↥(g '' Set.univ)
            ≤ #(↥(F n) × ↥(F n)) := by
              simpa using Cardinal.mk_image_le (f := g) (s := Set.univ)
          _ = #↥(F n) * #↥(F n) := by simp [Cardinal.mk_prod]
      calc #↥(step (F n))
          ≤ #↥(F n) + #↥(F n) * #↥(F n) := hstep
        _ ≤ μ + μ * μ := add_le_add ihn (mul_le_mul' ihn ihn)
        _ = μ := by rw [Cardinal.mul_eq_self hμ_inf, Cardinal.add_eq_self hμ_inf]
  have hU_card : #U ≤ μ := by
    have hsum : #U ≤ Cardinal.sum (fun n : ℕ ↦ #↥(F n)) := by
      simpa using Cardinal.mk_iUnion_le_sum_mk_lift (f := F)
    calc #U ≤ Cardinal.sum (fun n : ℕ ↦ #↥(F n)) := hsum
      _ ≤ Cardinal.sum (fun _ : ℕ ↦ μ) := Cardinal.sum_le_sum _ _ hF_card
      _ = Cardinal.lift.{u, 0} #ℕ * Cardinal.lift.{0, u} μ := Cardinal.sum_const ℕ μ
      _ = ℵ₀ * μ := by simp
      _ = μ := Cardinal.mul_eq_right hμ_inf hμ_inf Cardinal.aleph0_ne_zero
  exact ⟨T, hST, hTD, hTne, hTdir,
    (Cardinal.mk_image_le (f := (Subtype.val : D → P)) (s := U)).trans hU_card⟩

private lemma wellFoundedOn_lt_range_of_monotone {ι P : Type*} [LinearOrder ι] [WellFoundedLT ι]
    [Preorder P] {f : ι → P} (hf : Monotone f) :
    (Set.range f).WellFoundedOn (· < ·) := by
  classical
  let idx : Set.range f → ι := fun x ↦ wellFounded_lt.min {i : ι | f i = x.val} x.property
  have hidx_eq : ∀ x : Set.range f, f (idx x) = x.val :=
    fun x ↦ wellFounded_lt.min_mem {i : ι | f i = x.val} x.property
  have hsub : ∀ a b : Set.range f, Subrel (· < ·) (· ∈ Set.range f) a b →
      InvImage (· < ·) idx a b := by
    intro x y hxy
    change (x : P) < y at hxy
    change idx x < idx y
    by_contra! hle
    have hle' : f (idx y) ≤ f (idx x) := hf hle
    rw [hidx_eq y, hidx_eq x] at hle'
    exact hxy.not_ge hle'
  exact (InvImage.wf idx wellFounded_lt).mono hsub

private lemma dirSupInacc_of_wellOrderedChain_aux :
    ∀ (κ : Cardinal.{u}) {P : Type u} [PartialOrder P] [Order.IsDirectedComplete P]
      {U : Set P},
      (∀ ⦃C : Set P⦄, C.Nonempty → IsChain (· ≤ ·) C → C.WellFoundedOn (· < ·) →
        ∀ ⦃u : P⦄, IsLUB C u → u ∈ U → (C ∩ U).Nonempty) →
      ∀ ⦃D : Set P⦄, #D = κ → D.Nonempty → DirectedOn (· ≤ ·) D →
        ∀ ⦃u : P⦄, IsLUB D u → u ∈ U → (D ∩ U).Nonempty := by
  intro κ
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro P _ _ U hwo D hcard hne hdir u hlub huU
    classical
    by_cases hcnt : D.Countable
    · obtain ⟨c, hmono, hcD, hcof⟩ :=
        Order.exists_monotone_cofinal_of_countable_directedOn hne hdir hcnt
      have hCne : (Set.range c).Nonempty := ⟨c 0, 0, rfl⟩
      have hCchain : IsChain (· ≤ ·) (Set.range c) := hmono.isChain_range
      have hCwf : (Set.range c).WellFoundedOn (· < ·) := wellFoundedOn_lt_range_of_monotone hmono
      have hClub : IsLUB (Set.range c) u := by
        refine ⟨?_, fun b hb ↦ hlub.2 fun d hdD ↦ ?_⟩
        · rintro _ ⟨n, rfl⟩; exact hlub.1 (hcD n)
        · obtain ⟨n, hdn⟩ := hcof d hdD
          exact hdn.trans (hb ⟨n, rfl⟩)
      obtain ⟨x, hxC, hxU⟩ := hwo hCne hCchain hCwf hClub huU
      obtain ⟨n, rfl⟩ := hxC
      exact ⟨c n, hcD n, hxU⟩
    · have hκ_gt : ℵ₀ < κ := by
        rw [← hcard]
        exact Cardinal.aleph0_lt_mk_iff.mpr
          (not_countable_iff.mp fun hc ↦ hcnt (Set.countable_coe_iff.mp hc))
      have hcard_ord : #κ.ord.ToType = #D := by
        rw [Cardinal.mk_toType, Cardinal.card_ord, hcard]
      obtain ⟨e⟩ := Cardinal.eq.mp hcard_ord
      have hIic_lt : ∀ α : κ.ord.ToType, #(Set.Iic α) < κ := by
        intro α
        have hIio : #(Set.Iio α) < κ := Cardinal.card_Iio_ord_toType_lt α
        have hsub : Set.Iic α = insert α (Set.Iio α) := by ext β; simp [le_iff_eq_or_lt]
        rw [hsub]
        calc #(insert α (Set.Iio α) : Set κ.ord.ToType)
            ≤ #(Set.Iio α) + 1 := Cardinal.mk_insert_le
          _ < κ := Cardinal.add_lt_of_lt hκ_gt.le hIio (Cardinal.one_lt_aleph0.trans hκ_gt)
      let Good (α : κ.ord.ToType) (A : Set P) : Prop :=
        A ⊆ D ∧ A.Nonempty ∧ DirectedOn (· ≤ ·) A ∧ (e α : P) ∈ A ∧
          #A ≤ max ℵ₀ #(Set.Iic α)
      have hrec_step :
          ∀ (α : κ.ord.ToType) (f : ∀ β < α, {A : Set P // Good β A}),
            {A : Set P // Good α A ∧ ∀ β (h : β < α), (f β h).val ⊆ A} := by
        intro α f
        let S : Set P := {(e α : P)} ∪ ⋃ (β : {β // β < α}), (f β.val β.property).val
        have hSD : S ⊆ D := by
          intro x hx
          rcases hx with hx1 | hx2
          · rw [Set.mem_singleton_iff.mp hx1]; exact (e α).property
          · rw [Set.mem_iUnion] at hx2; obtain ⟨β, hxβ⟩ :=
              hx2; exact (f β.val β.property).property.1 hxβ
        have hSne : S.Nonempty := ⟨(e α : P), Or.inl rfl⟩
        let μ : Cardinal.{u} := max ℵ₀ #(Set.Iic α)
        have hμ_inf : ℵ₀ ≤ μ := le_max_left _ _
        have hS_le : #S ≤ μ := by
          refine (Cardinal.mk_union_le _ _).trans ?_
          have hsing : #({(e α : P)} : Set P) ≤ μ := by
            simpa using (Cardinal.one_le_aleph0.trans hμ_inf)
          have hU_le : #(⋃ (β : {β // β < α}), (f β.val β.property).val) ≤ μ := by
            have hbound : ∀ β : {β // β < α}, #((f β.val β.property).val) ≤ μ := fun β ↦
              (f β.val β.property).property.2.2.2.2.trans
                (max_le_max_left _ (Cardinal.mk_le_mk_of_subset
                    (Set.Iic_subset_Iic.mpr β.property.le)))
            have hidx : #{β : κ.ord.ToType // β < α} ≤ μ :=
              (Cardinal.mk_le_mk_of_subset (s := Set.Iio α) (t := Set.Iic α)
                Set.Iio_subset_Iic_self).trans (le_max_right _ _)
            calc #(⋃ (β : {β // β < α}), (f β.val β.property).val)
                ≤ Cardinal.sum (fun β : {β // β < α} ↦ #((f β.val β.property).val)) :=
                  Cardinal.mk_iUnion_le_sum_mk
              _ ≤ Cardinal.sum (fun _ : {β // β < α} ↦ μ) :=
                  Cardinal.sum_le_sum _ _ hbound
              _ = #{β : κ.ord.ToType // β < α} * μ := by simp [Cardinal.sum_const]
              _ ≤ μ * μ := mul_le_mul' hidx le_rfl
              _ = μ := Cardinal.mul_eq_self hμ_inf
          calc #({(e α : P)} : Set P) + #(⋃ (β : {β // β < α}), (f β.val β.property).val)
              ≤ μ + μ := add_le_add hsing hU_le
            _ = μ := Cardinal.add_eq_self hμ_inf
        have hcl := exists_directedOn_closure_card_le_aux hSD hSne hdir
        let T := hcl.choose
        have hT := hcl.choose_spec
        refine ⟨T, ⟨hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.1 (Or.inl rfl), ?_⟩, fun β hβα x hx ↦ ?_⟩
        · exact hT.2.2.2.2.trans (max_le hμ_inf hS_le)
        · exact hT.1 (Or.inr (Set.mem_iUnion.mpr ⟨⟨β, hβα⟩, hx⟩))
      let B : κ.ord.ToType → Set P :=
        WellFounded.fix wellFounded_lt fun α f ↦
          if h : ∀ (β : κ.ord.ToType) (hβ : β < α), Good β (f β hβ) then
            (hrec_step α fun β hβ ↦ ⟨f β hβ, h β hβ⟩).val
          else D
      have hB_good : ∀ α, Good α (B α) ∧ ∀ β < α, B β ⊆ B α := by
        intro α
        induction α using WellFoundedLT.induction with
        | ind α ihα =>
          have hprev : ∀ (β : κ.ord.ToType) (hβ : β < α), Good β (B β) :=
            fun β hβ ↦ (ihα β hβ).1
          have hBeq : B α = (hrec_step α fun β hβ ↦ ⟨B β, hprev β hβ⟩).val := by
            have hfix : B α =
                (if h : ∀ (β : κ.ord.ToType) (hβ : β < α), Good β (B β) then
                  (hrec_step α fun β hβ ↦ ⟨B β, h β hβ⟩).val
                else D) := WellFounded.fix_eq _ _ α
            rw [hfix]
            split_ifs
            rfl
          rw [hBeq]
          exact (hrec_step α fun β hβ ↦ ⟨B β, hprev β hβ⟩).property
      have hB_mono : Monotone B := fun α β hαβ ↦ by
        rcases hαβ.eq_or_lt with rfl | hlt
        · exact Subset.rfl
        · exact (hB_good β).2 α hlt
      have hB_lub : ∀ α : κ.ord.ToType, ∃ v : P, IsLUB (B α) v := fun α ↦
        Order.IsDirectedComplete.exists_isLUB (hB_good α).1.2.1 (hB_good α).1.2.2.1
      choose v hv using hB_lub
      have hv_mono : Monotone v := fun α β hαβ ↦
        (hv α).2 fun x hx ↦ (hv β).1 (hB_mono hαβ hx)
      have hκ_ne : Nonempty κ.ord.ToType := by
        obtain ⟨d, hd⟩ := hne
        exact ⟨e.symm ⟨d, hd⟩⟩
      have hCne : (Set.range v).Nonempty := Set.range_nonempty v
      have hCchain : IsChain (· ≤ ·) (Set.range v) := hv_mono.isChain_range
      have hCwf : (Set.range v).WellFoundedOn (· < ·) := wellFoundedOn_lt_range_of_monotone hv_mono
      have hClub : IsLUB (Set.range v) u := by
        refine ⟨?_, fun b hb ↦ hlub.2 fun d hdD ↦ ?_⟩
        · rintro _ ⟨α, rfl⟩
          exact (hv α).2 fun x hx ↦ hlub.1 ((hB_good α).1.1 hx)
        · let α := e.symm ⟨d, hdD⟩
          have hdB : d ∈ B α := by simpa [α] using (hB_good α).1.2.2.2.1
          exact ((hv α).1 hdB).trans (hb ⟨α, rfl⟩)
      obtain ⟨_, ⟨α, rfl⟩, hvαU⟩ := hwo hCne hCchain hCwf hClub huU
      have hcard_lt : #(B α) < κ :=
        (hB_good α).1.2.2.2.2.trans_lt (max_lt hκ_gt (hIic_lt α))
      obtain ⟨x, hxB, hxU⟩ := ih #(B α) hcard_lt hwo rfl
        (hB_good α).1.2.1 (hB_good α).1.2.2.1 (hv α) hvαU
      exact ⟨x, (hB_good α).1.1 hxB, hxU⟩

/-- On any directed-complete partial order `P`, an upper set `U` is Scott-open if and only if
every nonempty well-ordered chain whose least upper bound lies in `U` meets `U`. -/
theorem IsScott.isOpen_of_wellOrderedChain {P : Type u} [PartialOrder P]
    [Order.IsDirectedComplete P] {U : Set P} (hup : IsUpperSet U)
    (hwo : ∀ ⦃C : Set P⦄, C.Nonempty → IsChain (· ≤ ·) C → C.WellFoundedOn (· < ·) →
      ∀ ⦃u : P⦄, IsLUB C u → u ∈ U → (C ∩ U).Nonempty) :
    IsOpen[Topology.scott P Set.univ] U := by
  let : TopologicalSpace P := Topology.scott P Set.univ
  have : IsScott P Set.univ := ⟨rfl⟩
  rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ), dirSupInaccOn_univ]
  refine ⟨hup, fun D hDne hDdir u hDlub huU ↦ ?_⟩
  exact dirSupInacc_of_wellOrderedChain_aux (#D) hwo rfl hDne hDdir hDlub huU

private lemma withScott_locallyCompactSpace_of_linearOrder_sup
    {L : Type*} [LinearOrder L] [OrderBot L]
    (hsup : ∀ S : Set L, S.Nonempty → ∃ u : L, IsLUB S u) :
    LocallyCompactSpace (WithScott L) := by
  let tL : TopologicalSpace L := Topology.scott L Set.univ
  have : @IsScott L Set.univ _ tL := ⟨rfl⟩
  have hopen_iff : ∀ U : Set (WithScott L),
      IsOpen U ↔
        (WithScott.toScott ⁻¹' U = Set.univ ∨ ∃ a : L, (Set.Iic a)ᶜ = WithScott.toScott ⁻¹' U) := by
    intro U
    constructor
    · intro hUo
      let U₀ : Set L := WithScott.toScott ⁻¹' U
      have hU₀ : IsOpen[tL] U₀ := hUo
      have hsc := (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp hU₀
      by_cases hemp : U₀ᶜ = ∅
      · exact Or.inl (Set.compl_empty_iff.mp hemp)
      · right
        have hne : U₀ᶜ.Nonempty := Set.ne_empty_iff_nonempty.mp hemp
        obtain ⟨a, ha⟩ := hsup U₀ᶜ hne
        have ha_not : a ∉ U₀ := by
          intro haU
          have hdir : DirectedOn (· ≤ ·) U₀ᶜ :=
            IsChain.directedOn (fun x _ y _ _ ↦ le_total x y)
          obtain ⟨y, hyUc, hyU⟩ := (dirSupInaccOn_univ.mp hsc.2) hne hdir ha haU
          exact hyUc hyU
        refine ⟨a, Subset.antisymm
          (fun x hx ↦ by_contra fun hxU ↦ hx (ha.1 hxU))
          (fun x hxU hxa ↦ ha_not (hsc.1 hxa hxU))⟩
    · rintro (heq | ⟨a, heq⟩)
      · change IsOpen[tL] (WithScott.toScott ⁻¹' U)
        rw [heq]; exact isOpen_univ
      · change IsOpen[tL] (WithScott.toScott ⁻¹' U)
        rw [← heq]
        refine (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mpr
          ⟨fun x y hxy hx hya ↦ hx (hxy.trans hya), ?_⟩
        rw [dirSupInaccOn_univ]
        intro D _ _ u hDlub hu
        by_contra hdisj
        have hall : ∀ d ∈ D, d ≤ a := by
          intro d hd
          by_contra hda
          exact hdisj ⟨d, hd, hda⟩
        exact hu (hDlub.2 hall)
  have hcomp_univ : IsCompact (Set.univ : Set (WithScott L)) := by
    refine isCompact_of_finite_subcover fun W hWo hcov ↦ ?_
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ (WithScott.toScott (⊥ : L))))
    refine ⟨{i₀}, fun y _ ↦ Set.mem_biUnion (Finset.mem_singleton_self i₀) ?_⟩
    rcases (hopen_iff (W i₀)).mp (hWo i₀) with heq | ⟨b, heq⟩
    · change y.ofScott ∈ WithScott.toScott ⁻¹' W i₀
      rw [heq]; exact Set.mem_univ _
    · change y.ofScott ∈ WithScott.toScott ⁻¹' W i₀
      have hi₀' : (⊥ : L) ∈ WithScott.toScott ⁻¹' W i₀ := hi₀
      rw [← heq] at hi₀' ⊢
      exact fun hy ↦ hi₀' (bot_le.trans hy)
  have hIci_comp : ∀ z : L, IsCompact (WithScott.ofScott ⁻¹' Set.Ici z) := fun z ↦ by
    refine isCompact_of_finite_subcover fun W hWo hcov ↦ ?_
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov (Set.self_mem_Ici : z ≤ z))
    refine ⟨{i₀}, fun y hy ↦ Set.mem_biUnion (Finset.mem_singleton_self i₀) ?_⟩
    rcases (hopen_iff (W i₀)).mp (hWo i₀) with heq | ⟨b, heq⟩
    · change y.ofScott ∈ WithScott.toScott ⁻¹' W i₀
      rw [heq]; exact Set.mem_univ _
    · change y.ofScott ∈ WithScott.toScott ⁻¹' W i₀
      have hi₀' : z ∈ WithScott.toScott ⁻¹' W i₀ := hi₀
      rw [← heq] at hi₀' ⊢
      exact fun hyb ↦ hi₀' (hy.trans hyb)
  refine ⟨fun x N hN ↦ ?_⟩
  obtain ⟨U, hUN, hUo, hxU⟩ := mem_nhds_iff.mp hN
  rcases (hopen_iff U).mp hUo with heq | ⟨a, heq⟩
  · refine ⟨Set.univ, Filter.univ_mem, fun y _ ↦ hUN ?_, hcomp_univ⟩
    change y.ofScott ∈ WithScott.toScott ⁻¹' U
    rw [heq]; exact Set.mem_univ _
  · have hxU' : x.ofScott ∈ WithScott.toScott ⁻¹' U := hxU
    rw [← heq] at hxU'
    have hax : a < x.ofScott := not_le.mp hxU'
    by_cases hmid : ∃ b : L, a < b ∧ b < x.ofScott
    · obtain ⟨b, hab, hbx⟩ := hmid
      have hVo : IsOpen (WithScott.ofScott ⁻¹' (Set.Iic b)ᶜ) :=
        (hopen_iff _).mpr (Or.inr ⟨b, rfl⟩)
      have hVnhds : WithScott.ofScott ⁻¹' Set.Ici b ∈ 𝓝 x :=
        mem_of_superset (hVo.mem_nhds (not_le.mpr hbx)) fun y hy ↦ (not_le.mp hy).le
      refine ⟨WithScott.ofScott ⁻¹' Set.Ici b, hVnhds, fun y hy ↦ hUN ?_, hIci_comp b⟩
      change y.ofScott ∈ WithScott.toScott ⁻¹' U
      rw [← heq]
      exact fun hya ↦ hab.not_ge (hy.trans hya)
    · have hsub : WithScott.ofScott ⁻¹' Set.Ici x.ofScott ⊆ U := fun y hy ↦ by
        change y.ofScott ∈ WithScott.toScott ⁻¹' U
        rw [← heq]
        exact fun hya ↦ hax.not_ge (hy.trans hya)
      have hrev : U ⊆ WithScott.ofScott ⁻¹' Set.Ici x.ofScott := fun y hy ↦ by
        change y.ofScott ∈ WithScott.toScott ⁻¹' U at hy
        rw [← heq] at hy
        by_contra hyx
        exact hmid ⟨y.ofScott, not_le.mp hy, not_le.mp hyx⟩
      have hEq : WithScott.ofScott ⁻¹' Set.Ici x.ofScott = U := Subset.antisymm hsub hrev
      exact ⟨WithScott.ofScott ⁻¹' Set.Ici x.ofScott, hEq ▸ hUo.mem_nhds hxU,
        hsub.trans hUN, hIci_comp x.ofScott⟩

/-- Every complete linear order equipped with `Topology.WithScott` is locally compact. -/
theorem WithScott.locallyCompactSpace_of_completeLinearOrder {L : Type*} [CompleteLinearOrder L] :
    LocallyCompactSpace (WithScott L) :=
  withScott_locallyCompactSpace_of_linearOrder_sup fun S _ ↦ ⟨sSup S, isLUB_sSup S⟩

private lemma subChain_isLUB {P : Type u} [PartialOrder P] [Order.IsDirectedComplete P]
    {C : Set P} (hCchain : IsChain (· ≤ ·) C)
    (S : Set {w : P | ∃ E : Set P, E ⊆ C ∧ E.Nonempty ∧ IsLUB E w}) (hSne : S.Nonempty) :
    ∃ v : {w : P | ∃ E : Set P, E ⊆ C ∧ E.Nonempty ∧ IsLUB E w},
      IsLUB S v ∧ IsLUB (Subtype.val '' S) v.val := by
  classical
  let C' := {w : P | ∃ E : Set P, E ⊆ C ∧ E.Nonempty ∧ IsLUB E w}
  have hex : ∀ w : C', ∃ E : Set P, E ⊆ C ∧ E.Nonempty ∧ IsLUB E w.val := fun w ↦ w.property
  choose E hEC hEne hElub using hex
  let U : Set P := ⋃ w ∈ S, E w
  have hUC : U ⊆ C := Set.iUnion₂_subset fun w _ ↦ hEC w
  have hUne : U.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hSne
    obtain ⟨x₀, hx₀⟩ := hEne w₀
    exact ⟨x₀, Set.mem_biUnion hw₀ hx₀⟩
  have hUdir : DirectedOn (· ≤ ·) U := (hCchain.mono hUC).directedOn
  obtain ⟨v, hv⟩ := Order.IsDirectedComplete.exists_isLUB hUne hUdir
  refine ⟨⟨v, U, hUC, hUne, hv⟩, ⟨fun w hwS ↦ ?_, fun b hb ↦ ?_⟩, ⟨?_, fun b hb ↦ hv.2 ?_⟩⟩
  · change w.val ≤ v
    exact (hElub w).2 fun x hx ↦ hv.1 (Set.mem_biUnion hwS hx)
  · refine hv.2 ?_
    rintro x hxU
    obtain ⟨w, hwS, hxw⟩ := Set.mem_iUnion₂.mp hxU
    exact ((hElub w).1 hxw).trans (hb hwS)
  · rintro _ ⟨w, hwS, rfl⟩
    exact (hElub w).2 fun x hx ↦ hv.1 (Set.mem_biUnion hwS hx)
  · rintro x hxU
    obtain ⟨w, hwS, hxw⟩ := Set.mem_iUnion₂.mp hxU
    exact ((hElub w).1 hxw).trans (hb ⟨w, hwS, rfl⟩)

private lemma withScott_locallyCompactSpace_of_orderIso {α β : Type*} [Preorder α] [Preorder β]
    [LocallyCompactSpace (WithScott α)] (e : α ≃o β) :
    LocallyCompactSpace (WithScott β) := by
  have he_cont :
      Continuous (fun x : WithScott α ↦ WithScott.toScott (e (WithScott.ofScott x))) := by
    rw [← IsScott.upperScottContinuousOn_iff_continuous (D := Set.univ) (fun _ _ _ ↦ trivial)]
    intro D _ _ _ a hDlub
    exact e.isLUB_image'.mpr hDlub
  have he_symm_cont :
      Continuous (fun y : WithScott β ↦ WithScott.toScott (e.symm (WithScott.ofScott y))) := by
    rw [← IsScott.upperScottContinuousOn_iff_continuous (D := Set.univ) (fun _ _ _ ↦ trivial)]
    intro D _ _ _ b hDlub
    exact e.symm.isLUB_image'.mpr hDlub
  let h : WithScott α ≃ₜ WithScott β :=
    { toFun := fun x ↦ WithScott.toScott (e (WithScott.ofScott x))
      invFun := fun y ↦ WithScott.toScott (e.symm (WithScott.ofScott y))
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      continuous_toFun := he_cont
      continuous_invFun := he_symm_cont }
  refine ⟨fun y N hN ↦ ?_⟩
  have hNhds : h ⁻¹' N ∈ 𝓝 (h.symm y) :=
    h.continuous_toFun.continuousAt.preimage_mem_nhds (by simpa [h.apply_symm_apply] using hN)
  obtain ⟨K, hKnhds, hKN, hKcomp⟩ := local_compact_nhds hNhds
  refine ⟨h '' K, ?_, Set.image_subset_iff.mpr hKN, hKcomp.image h.continuous_toFun⟩
  have hpre : h.symm ⁻¹' K = h '' K := by
    ext z
    exact ⟨fun hz ↦ ⟨h.symm z, hz, h.apply_symm_apply z⟩,
      by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
  rw [← hpre]
  exact h.continuous_invFun.continuousAt.preimage_mem_nhds hKnhds

/-- **Escardó--Lawson--Simpson Lemma 4.6**: every directed-complete partial order equipped with
the Scott topology (`Topology.WithScott P`) is `v`-core-compactly generated whenever `P : Type u`
and `UnivLE.{u, v}` holds (in particular, `CoreCompactlyGeneratedSpace (WithScott P)`). -/
instance WithScott.instUCoreCompactlyGeneratedSpace {P : Type u} [PartialOrder P]
    [Order.IsDirectedComplete P] [UnivLE.{u, v}] :
    UCoreCompactlyGeneratedSpace.{v} (WithScott P) := by
  refine uCoreCompactlyGeneratedSpace_of_isOpen fun U hU ↦ ?_
  have hU_core : IsOpen[TopologicalSpace.coreCompactlyGenerated.{v} (WithScott P)] U :=
    isOpen_coreCompactlyGenerated_iff.mpr fun C _ _ f hf ↦ hU (CoreCompactCat.of C) ⟨f, hf⟩
  have hU_up : IsUpperSet U := by
    have hgen := stableUnderGeneralization_of_isOpen_coreCompactlyGenerated hU_core
    intro x y hxy hx
    exact hgen (specializes_iff_mem_closure.mpr (by rwa [IsScott.closure_singleton])) hx
  let U₀ : Set P := WithScott.toScott ⁻¹' U
  suffices hScott : IsOpen[Topology.scott P Set.univ] U₀ from hScott
  refine IsScott.isOpen_of_wellOrderedChain (P := P) hU_up fun C hCne hCchain hCwf u hClub huU ↦ ?_
  classical
  let C' := {w : P | ∃ E : Set P, E ⊆ C ∧ E.Nonempty ∧ IsLUB E w}
  have hc₀_ex : ∃ c : C, ∀ y : C, ¬ (y : P) < c := by
    obtain ⟨c, _, hcmin⟩ := hCwf.has_min Set.univ ⟨⟨hCne.some, hCne.some_mem⟩, trivial⟩
    exact ⟨c, fun y hy ↦ hcmin y trivial hy⟩
  let c₀ : P := hc₀_ex.choose.val
  have hc₀_mem : c₀ ∈ C := hc₀_ex.choose.property
  have hc₀_min : ∀ y ∈ C, ¬ y < c₀ := fun y hy ↦ hc₀_ex.choose_spec ⟨y, hy⟩
  have hbot_mem : c₀ ∈ C' :=
    ⟨{c₀}, Set.singleton_subset_iff.mpr hc₀_mem, Set.singleton_nonempty c₀, isLUB_singleton⟩
  let botC' : C' := ⟨c₀, hbot_mem⟩
  have hbot_le : ∀ w : C', botC' ≤ w := fun w ↦ by
    obtain ⟨E, hEC, ⟨x, hxE⟩, hlub⟩ := w.property
    have hcx : c₀ ≤ x := by
      rcases hCchain.total hc₀_mem (hEC hxE) with h | h
      · exact h
      · rcases h.lt_or_eq with hlt | heq
        · exact (hc₀_min x (hEC hxE) hlt).elim
        · exact le_of_eq heq.symm
    exact hcx.trans (hlub.1 hxE)
  let le_total_C' : ∀ w₁ w₂ : C', w₁ ≤ w₂ ∨ w₂ ≤ w₁ := fun w₁ w₂ ↦ by
    obtain ⟨E₁, hE₁C, _, hE₁lub⟩ := w₁.property
    obtain ⟨E₂, hE₂C, _, hE₂lub⟩ := w₂.property
    by_cases h : w₁ ≤ w₂
    · exact Or.inl h
    · right
      have hex : ∃ x ∈ E₁, ¬ x ≤ w₂.val := by
        by_contra! hall
        exact h (hE₁lub.2 hall)
      obtain ⟨x, hxE₁, hnot⟩ := hex
      have hE₂ub : w₂.val ≤ x := hE₂lub.2 fun y hyE₂ ↦ by
        rcases hCchain.total (hE₁C hxE₁) (hE₂C hyE₂) with hxy | hyx
        · exact False.elim (hnot (hxy.trans (hE₂lub.1 hyE₂)))
        · exact hyx
      exact hE₂ub.trans (hE₁lub.1 hxE₁)
  let linC' : LinearOrder C' :=
    { toPartialOrder := inferInstance
      le_total := le_total_C'
      toDecidableLE := Classical.decRel _ }
  let _ : LinearOrder C' := linC'
  let _ : OrderBot C' := { toBot := ⟨botC'⟩, bot_le := hbot_le }
  let L := Shrink.{v} C'
  let eqL : C' ≃ L := equivShrink.{v} C'
  let _ : Preorder L := Preorder.lift eqL.symm
  let e : C' ≃o L :=
    { toEquiv := eqL
      map_rel_iff' := by
        intro a b
        change eqL.symm (eqL a) ≤ eqL.symm (eqL b) ↔ a ≤ b
        simp }
  have hLC_C' : LocallyCompactSpace (WithScott C') :=
    withScott_locallyCompactSpace_of_linearOrder_sup fun S hSne ↦
      ⟨(subChain_isLUB hCchain S hSne).choose, (subChain_isLUB hCchain S hSne).choose_spec.1⟩
  have hLC_L : LocallyCompactSpace (WithScott L) :=
    withScott_locallyCompactSpace_of_orderIso e
  have hCC_L : PaperLib.CoreCompactSpace (WithScott L) :=
    @PaperLib.instCoreCompactSpaceOfLocallyCompactSpace (WithScott L) _ hLC_L
  let f : WithScott L → WithScott P :=
      fun x ↦ WithScott.toScott (eqL.symm (WithScott.ofScott x)).val
  have hf_scott : UpperScottContinuous f := by
    intro D hDne _ b hDlub
    let S : Set C' := eqL.symm '' (WithScott.ofScott '' D)
    have hSne : S.Nonempty := (hDne.image _).image _
    have hLub_pre : IsLUB S (eqL.symm b.ofScott) := by
      refine ⟨by rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact hDlub.1 hx, fun w hw ↦ ?_⟩
      rw [← eqL.symm_apply_apply w]
      have h2 := hDlub.2
      exact h2 fun x hx ↦ by
        have hxw : eqL.symm x.ofScott ≤ w := hw ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        rwa [← eqL.symm_apply_apply w] at hxw
    have himg_eq : f '' D = Subtype.val '' S := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [himg_eq]
    have hsub := subChain_isLUB hCchain S hSne
    have hveq : hsub.choose = eqL.symm b.ofScott := hsub.choose_spec.1.unique hLub_pre
    have hsub2 : IsLUB (Subtype.val '' S) (eqL.symm b.ofScott).val := by
      rw [← hveq]
      exact hsub.choose_spec.2
    exact hsub2
  have hf_cont : Continuous f :=
    (IsScott.upperScottContinuousOn_iff_continuous (D := Set.univ) (fun _ _ _ ↦ trivial)).mp
      (upperScottContinuousOn_univ.mpr hf_scott)
  have hpre_open : IsOpen (f ⁻¹' U) :=
    hU (CoreCompactCat.of (WithScott L)) ⟨f, hf_cont⟩
  let C_L : Set (WithScott L) :=
    {x | ∃ c ∈ C, (eqL.symm x.ofScott).val = c}
  have hCL_ne : C_L.Nonempty := by
    obtain ⟨c, hc⟩ := hCne
    let c' : C' :=
      ⟨c, {c}, Set.singleton_subset_iff.mpr hc, Set.singleton_nonempty c, isLUB_singleton⟩
    refine ⟨WithScott.toScott (eqL c'), c, hc, ?_⟩
    dsimp only [c']
    simp only [WithScott.ofScott_toScott, Equiv.symm_apply_apply]
  have hCL_dir : DirectedOn (· ≤ ·) C_L := by
    rintro x ⟨cx, hcx, hx⟩ y ⟨cy, hcy, hy⟩
    rcases hCchain.total hcx hcy with hxy | hyx
    · refine ⟨y, ⟨cy, hcy, hy⟩, ?_, le_rfl⟩
      change (eqL.symm x.ofScott).val ≤ (eqL.symm y.ofScott).val
      rw [hx, hy]; exact hxy
    · refine ⟨x, ⟨cx, hcx, hx⟩, le_rfl, ?_⟩
      change (eqL.symm y.ofScott).val ≤ (eqL.symm x.ofScott).val
      rw [hx, hy]; exact hyx
  let u' : C' := ⟨u, C, Subset.rfl, hCne, hClub⟩
  let uL : WithScott L := WithScott.toScott (eqL u')
  have hCL_lub : IsLUB C_L uL := by
    refine ⟨?_, fun q hq ↦ ?_⟩
    · rintro x ⟨c, hc, hx⟩
      change (eqL.symm x.ofScott).val ≤ (eqL.symm (eqL u')).val
      simp only [Equiv.symm_apply_apply, hx]
      exact hClub.1 hc
    · change (eqL.symm (eqL u')).val ≤ (eqL.symm q.ofScott).val
      simp only [Equiv.symm_apply_apply]
      refine hClub.2 fun c hc ↦ ?_
      let c' : C' := ⟨c, {c}, Set.singleton_subset_iff.mpr hc, Set.singleton_nonempty c,
        isLUB_singleton⟩
      have hxq := hq (show WithScott.toScott (eqL c') ∈ C_L from ⟨c, hc, by
        dsimp only [c']; simp only [WithScott.ofScott_toScott, Equiv.symm_apply_apply]⟩)
      change (eqL.symm (WithScott.ofScott (WithScott.toScott (eqL c')))).val ≤
          (eqL.symm q.ofScott).val
        at hxq
      dsimp only [c'] at hxq
      simp only [WithScott.ofScott_toScott, Equiv.symm_apply_apply] at hxq
      exact hxq
  have huL : uL ∈ f ⁻¹' U := by
    change (eqL.symm (eqL u')).val ∈ U₀
    dsimp only [u']
    rw [Equiv.symm_apply_apply]
    exact huU
  have hinacc := (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp hpre_open
  obtain ⟨x, ⟨c, hcC, hxc⟩, hxpre⟩ := (dirSupInaccOn_univ.mp hinacc.2) hCL_ne hCL_dir hCL_lub huL
  exact ⟨c, hcC, by simpa [U₀, f, hxc] using hxpre⟩

/-- **Goubault-Larrecq evaluation characterization (Exercise 5.2.7)**: a topological space `X` is
core-compact if and only if the evaluation membership set `{(x, U) | x ∈ U}` is open in
`X × WithScott (Opens X)`. -/
theorem coreCompactSpace_iff_isOpen_eval_withScott_opens {X : Type*} [TopologicalSpace X] :
    PaperLib.CoreCompactSpace X ↔
      IsOpen {p : X × WithScott (Opens X) | p.1 ∈ WithScott.ofScott p.2} := by
  let G : Set (X × WithScott (Opens X)) := {p | p.1 ∈ WithScott.ofScott p.2}
  constructor
  · intro _
    rw [isOpen_prod_iff]
    rintro x U hxU
    obtain ⟨V, hxV, hVU⟩ :=
      PaperLib.CoreCompactSpace.exists_wayBelow_mem (U := WithScott.ofScott U) hxU
    refine ⟨(V : Set X), WithScott.ofScott ⁻¹' Order.wayBelowIoi V, V.isOpen, ?_, hxV, hVU, ?_⟩
    · exact PaperLib.TopologicalSpace.Opens.isOpen_scott_wayBelowIoi V
    · rintro ⟨x', U'⟩ ⟨hx'V, hVU'⟩
      exact hVU'.le hx'V
  · intro hG
    rw [PaperLib.coreCompactSpace_iff_forall_eq_sSup_wayBelow]
    intro U
    refine le_antisymm (fun x hxU ↦ ?_) (sSup_le fun _ hV ↦ hV.le)
    obtain ⟨V₀, H₀, hV₀o, hH₀o, hxV₀, hUH₀, hsub⟩ :=
      isOpen_prod_iff.mp hG x (WithScott.toScott U) hxU
    let V : Opens X := ⟨V₀, hV₀o⟩
    have hVU : Order.WayBelow V U := by
      rw [Order.wayBelow_iff_sSup]
      intro D hDne hDdir hUD
      have hH₀_scott :=
        (IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp hH₀o
      have hH_up : IsUpperSet (WithScott.toScott ⁻¹' H₀) := hH₀_scott.1
      have hsSup_mem : WithScott.toScott (sSup D) ∈ H₀ := hH_up hUD hUH₀
      obtain ⟨W, hWD, hWH⟩ := (dirSupInaccOn_univ.mp hH₀_scott.2) hDne hDdir (isLUB_sSup D)
        hsSup_mem
      refine ⟨W, hWD, fun y hyV ↦ ?_⟩
      exact hsub (Set.mk_mem_prod hyV hWH)
    exact Opens.mem_sSup.mpr ⟨V, hVU, hxV₀⟩

end WellOrderedAndScott

/-! ### 5. `[Nontrivial]` Positive and Separating Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: Sierpiński space `Prop` is core-compactly generated. -/
theorem coreCompactlyGeneratedSpace_prop : CoreCompactlyGeneratedSpace Prop :=
  inferInstance

/-- Positive `[Nontrivial]` witness: `ℝ` with the Euclidean topology is core-compactly
generated. -/
theorem coreCompactlyGeneratedSpace_real : CoreCompactlyGeneratedSpace ℝ :=
  inferInstance

/-- Positive `[Nontrivial]` witness: the product `ℝ × Prop` is core-compact. -/
theorem coreCompactSpace_prod_real_prop : PaperLib.CoreCompactSpace (ℝ × Prop) :=
  CoreCompactSpace.prod

/-- Positive `[Nontrivial]` witness: `ℚ` is core-compactly generated (because it is sequential). -/
theorem coreCompactlyGeneratedSpace_rat : CoreCompactlyGeneratedSpace ℚ :=
  inferInstance

/-- Negative `[Nontrivial]` witness: on `ℚ`, the membership set `{(x, U) | x ∈ U}` is not open
in `ℚ × WithScott (Opens ℚ)` (because `ℚ` is not core-compact). -/
theorem not_isOpen_eval_withScott_opens_rat :
    ¬ IsOpen {p : ℚ × WithScott (Opens ℚ) | p.1 ∈ WithScott.ofScott p.2} := by
  rw [← coreCompactSpace_iff_isOpen_eval_withScott_opens]
  exact PaperLib.Rat.not_coreCompactSpace

end Witnesses

end Topology
