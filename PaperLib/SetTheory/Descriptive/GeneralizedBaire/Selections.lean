module

public import PaperLib.SetTheory.Descriptive.GeneralizedBaire.Topology
public import PaperLib.Topology.Cardinal.Tightness

import Mathlib.Topology.Clopen
import Mathlib.Topology.Order

/-!
# $\kappa$-Compactness, Weakly Compact Cardinals, and $\kappa$-Selection Principles

This module develops (under standard Lean axioms) the theory of $\kappa$-covering compactness
properties, topological weakly compact cardinals, and generalized $\kappa$-indexed selection
principles at a cardinal $\kappa : \mathrm{Cardinal}.\{u\}$:

- **$\kappa$-compactness, $K_\kappa$-spaces, and $\kappa$-Lindelöf spaces**:
  `Topology.IsKappaCompact`, `Topology.IsKKappaSpace`, and `Topology.IsKappaLindelof`, with
  ambient-subspace characterizations, closed-subset and continuous-image/homeomorphism invariance,
  boundedness of continuous maps into $\mathrm{ord}(\kappa)$ with the order topology, $< \kappa$
  unions, $\aleph_0$-compactness $\iff$ compactness, and $\kappa$-Lindelöf, zero-dimensional,
  $P_\kappa$, and $T_{3.5}$ corollaries for subspaces of `Topology.KappaPowerset`.
- **Topological weakly compact cardinals**: `Cardinal.IsWeaklyCompactCardinal` (uncountable
  cardinals $\kappa$ for which $2^\kappa$ is $\kappa$-compact),
  `Cardinal.IsWeaklyCompactCardinal.isKappaCompact_kappaPowerset`, and
  `Cardinal.IsWeaklyCompactCardinal.isInaccessible`, together with negative witnesses for
  $\aleph_0$ and successor cardinals.
- **Generalized covers & $\kappa$-selection principles**: `Topology.openCoversOfCard` (built on
  `Set.IsOpenCover`), `Topology.IsKappaCover`, `Topology.omegaKappaCoversAll`,
  `Topology.omegaKappaCovers`, `Topology.IsGammaKappaCover`, `Topology.gammaKappaCovers`,
  `Topology.HasKappaSingleSelection`, `Topology.HasKappaSmallSelection`,
  `Topology.HasKappaUnionSmallSelection`, `Topology.IsKappaHurewicz`, `Topology.IsKappaMenger`,
  `Topology.IsGammaKappaSpace`, `Topology.IsLambdaConcentratedOn`, and `Topology.nonKappaProp`,
  together with `Topology.IsKappaCover.card_containing_ge`, the $K_\kappa \Rightarrow$
  $\kappa$-Hurewicz $\Rightarrow$ $\kappa$-Menger $\Rightarrow$ $\kappa$-Lindelöf hierarchy,
  continuous-surjective preservation, and cardinality-restricted equivalences on $\kappa$-Lindelöf
  spaces.

## Main declarations

- `Topology.IsKappaCompact`, `Topology.IsKKappaSpace`, `Topology.IsKappaLindelof`,
  `Homeomorph.isKappaCompact_iff`, `Homeomorph.isKKappaSpace_iff`,
  `Homeomorph.isKappaLindelof_iff`.
- `Cardinal.IsWeaklyCompactCardinal`,
  `Cardinal.IsWeaklyCompactCardinal.isKappaCompact_kappaPowerset`,
  `Cardinal.IsWeaklyCompactCardinal.isInaccessible`,
  `Cardinal.not_isWeaklyCompactCardinal_aleph0`,
  `Cardinal.not_isWeaklyCompactCardinal_succ`.
- `Topology.openCoversOfCard`, `Topology.IsKappaCover`,
  `Topology.omegaKappaCoversAll`, `Topology.omegaKappaCovers`, `Topology.IsGammaKappaCover`,
  `Topology.gammaKappaCovers`, `Topology.HasKappaSingleSelection`,
  `Topology.HasKappaSmallSelection`, `Topology.HasKappaUnionSmallSelection`,
  `Topology.IsKappaHurewicz`, `Topology.IsKappaMenger`, `Topology.IsGammaKappaSpace`,
  `Topology.IsLambdaConcentratedOn`, `Topology.nonKappaProp`.

## References

* Ayelet Amsalem, Adi Jarden, Michał Pawlikowski, Piotr Szewczak, Boaz Tsaban, et al.,
  *Combinatorial covering properties in an uncountable setting: canonical examples*,
  arXiv:2606.16937 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Cardinal Function Order Ordinal Set
open scoped Topology

universe u

namespace Topology

/-! ### $\kappa$-Compactness, $K_\kappa$-Spaces, and $\kappa$-Lindelöf Spaces -/

section KappaCompactAndLindelof

private lemma cardBound_subtype_iff {P : Cardinal.{u} → Prop}
    (hmono : ∀ ⦃a b : Cardinal.{u}⦄, a ≤ b → P b → P a) {X : Type u} [TopologicalSpace X]
    {s : Set X} :
    (∀ 𝒰 : Set (Set s), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
      ∃ 𝒱 ⊆ 𝒰, P #𝒱 ∧ ⋃₀ 𝒱 = Set.univ) ↔
    (∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → s ⊆ ⋃₀ 𝒰 →
      ∃ 𝒱 ⊆ 𝒰, P #𝒱 ∧ s ⊆ ⋃₀ 𝒱) := by
  classical
  refine ⟨fun hs 𝒰 hUo hcov ↦ ?_, fun hs 𝒰' h𝒰'o h𝒰'cov ↦ ?_⟩
  · obtain ⟨𝒱', h𝒱'sub, h𝒱'card, h𝒱'cov⟩ := hs ((fun U ↦ Subtype.val ⁻¹' U) '' 𝒰)
      (fun _ ⟨U, hU, hEq⟩ ↦ hEq ▸ (hUo U hU).preimage continuous_subtypeVal)
      (Set.eq_univ_iff_forall.mpr fun x ↦ let ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (hcov x.property)
        Set.mem_sUnion.mpr ⟨Subtype.val ⁻¹' U, ⟨U, hU, rfl⟩, hxU⟩)
    choose f hfU hfeq using fun V : 𝒱' ↦ h𝒱'sub V.property
    refine ⟨Set.range f, Set.range_subset_iff.mpr hfU, hmono Cardinal.mk_range_le h𝒱'card,
      fun x hx ↦ ?_⟩
    obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp (h𝒱'cov.symm ▸ Set.mem_univ (⟨x, hx⟩ : s))
    have hsub : Subtype.val ⁻¹' f ⟨V, hV⟩ = V := hfeq ⟨V, hV⟩
    exact Set.mem_sUnion.mpr ⟨f ⟨V, hV⟩, ⟨⟨V, hV⟩, rfl⟩,
      Set.mem_preimage.mp (Eq.mp (congrArg (Membership.mem · (⟨x, hx⟩ : s)) hsub.symm) hxV)⟩
  · choose U hUo hUeq using fun V : 𝒰' ↦ isOpen_induced_iff.mp (h𝒰'o V.val V.property)
    have hscov : s ⊆ ⋃₀ Set.range U := fun x hx ↦ by
      obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp (h𝒰'cov.symm ▸ Set.mem_univ (⟨x, hx⟩ : s))
      have hsub : Subtype.val ⁻¹' U ⟨V, hV⟩ = V := hUeq ⟨V, hV⟩
      exact Set.mem_sUnion.mpr ⟨U ⟨V, hV⟩, ⟨⟨V, hV⟩, rfl⟩,
        Set.mem_preimage.mp (Eq.mp (congrArg (Membership.mem · (⟨x, hx⟩ : s)) hsub.symm) hxV)⟩
    obtain ⟨𝒱, h𝒱sub, h𝒱card, h𝒱cov⟩ := hs (Set.range U) (Set.forall_mem_range.mpr hUo) hscov
    choose g hg using fun W : 𝒱 ↦ h𝒱sub W.property
    refine ⟨Set.range (fun W : 𝒱 ↦ (g W).val), Set.range_subset_iff.mpr fun W ↦ (g W).property,
      hmono Cardinal.mk_range_le h𝒱card, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp (h𝒱cov x.property)
    exact Set.mem_sUnion.mpr ⟨(g ⟨W, hW⟩).val, ⟨⟨W, hW⟩, rfl⟩,
      by rw [← hUeq (g ⟨W, hW⟩), Set.mem_preimage, hg ⟨W, hW⟩]; exact hxW⟩

private lemma cardBound_of_continuous_surjective {P : Cardinal.{u} → Prop}
    (hmono : ∀ ⦃a b : Cardinal.{u}⦄, a ≤ b → P b → P a) {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) (hsurj : Function.Surjective f)
    (hX : ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
      ∃ 𝒱 ⊆ 𝒰, P #𝒱 ∧ ⋃₀ 𝒱 = Set.univ) :
    ∀ 𝒰 : Set (Set Y), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
      ∃ 𝒱 ⊆ 𝒰, P #𝒱 ∧ ⋃₀ 𝒱 = Set.univ := by
  classical
  intro 𝒰 hUo hcov
  obtain ⟨𝒱', h𝒱'sub, h𝒱'card, h𝒱'cov⟩ := hX ((fun U ↦ f ⁻¹' U) '' 𝒰)
    (fun _ ⟨U, hU, hEq⟩ ↦ hEq ▸ (hUo U hU).preimage hf)
    (Set.eq_univ_iff_forall.mpr fun x ↦
      let ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (hcov.symm ▸ Set.mem_univ (f x))
      Set.mem_sUnion.mpr ⟨f ⁻¹' U, ⟨U, hU, rfl⟩, hxU⟩)
  choose g hgU hgeq using fun V : 𝒱' ↦ h𝒱'sub V.property
  refine ⟨Set.range g, Set.range_subset_iff.mpr hgU, hmono Cardinal.mk_range_le h𝒱'card,
    Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp (h𝒱'cov.symm ▸ Set.mem_univ x)
  have hsub : f ⁻¹' g ⟨V, hV⟩ = V := hgeq ⟨V, hV⟩
  exact Set.mem_sUnion.mpr ⟨g ⟨V, hV⟩, ⟨⟨V, hV⟩, rfl⟩,
    Set.mem_preimage.mp (Eq.mp (congrArg (Membership.mem · x) hsub.symm) hxV)⟩

/-- A space `X : Type u` is *$\kappa$-compact* if every open cover has a subcover of size `< κ`. -/
def IsKappaCompact (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ → ∃ 𝒱 ⊆ 𝒰, #𝒱 < κ ∧ ⋃₀ 𝒱 = Set.univ

lemma isKappaCompact_def (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] :
    IsKappaCompact κ X = (∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
      ∃ 𝒱 ⊆ 𝒰, #𝒱 < κ ∧ ⋃₀ 𝒱 = Set.univ) := rfl

@[simp, grind =] theorem isKappaCompact_iff {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X] :
    IsKappaCompact κ X ↔ ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
      ∃ 𝒱 ⊆ 𝒰, #𝒱 < κ ∧ ⋃₀ 𝒱 = Set.univ := Iff.rfl

/-- Intrinsic ambient-cover characterization of `IsKappaCompact κ s` on a subspace `s : Set X`. -/
theorem isKappaCompact_subtype_iff {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    {s : Set X} : IsKappaCompact κ s ↔ ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → s ⊆ ⋃₀ 𝒰 →
      ∃ 𝒱 ⊆ 𝒰, #𝒱 < κ ∧ s ⊆ ⋃₀ 𝒱 := cardBound_subtype_iff fun _ _ hab hb ↦ hab.trans_lt hb

/-- Every closed subset of a $\kappa$-compact space is $\kappa$-compact. -/
theorem IsKappaCompact.isClosed_subset {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    (hX : IsKappaCompact κ X) {F : Set X} (hF : IsClosed F) : IsKappaCompact κ F := by
  classical
  rw [isKappaCompact_subtype_iff]; intro 𝒰 hUo hcov
  have hopen : ∀ U ∈ insert Fᶜ 𝒰, IsOpen U := by
    rintro U (rfl | hU)
    · exact hF.isOpen_compl
    · exact hUo U hU
  obtain ⟨𝒱, h𝒱sub, h𝒱card, h𝒱cov⟩ := hX (insert Fᶜ 𝒰) hopen
    (Set.eq_univ_iff_forall.mpr fun x ↦ if hx : x ∈ F then
      let ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (hcov hx)
      Set.mem_sUnion.mpr ⟨U, Set.mem_insert_of_mem _ hU, hxU⟩
      else Set.mem_sUnion.mpr ⟨Fᶜ, Set.mem_insert _ _, hx⟩)
  refine ⟨𝒱 \ {Fᶜ}, fun U hU ↦ (Set.mem_insert_iff.mp (h𝒱sub hU.1)).resolve_left hU.2,
    (Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans_lt h𝒱card, fun x hx ↦ ?_⟩
  obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (h𝒱cov.symm ▸ Set.mem_univ x)
  exact Set.mem_sUnion.mpr ⟨U, ⟨hU, fun hne ↦ (hne ▸ hxU) hx⟩, hxU⟩

/-- Continuous surjective images of $\kappa$-compact spaces are $\kappa$-compact. -/
theorem IsKappaCompact.of_continuous_surjective {κ : Cardinal.{u}} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : IsKappaCompact κ X) {f : X → Y}
    (hf : Continuous f) (hsurj : Function.Surjective f) : IsKappaCompact κ Y :=
  cardBound_of_continuous_surjective (fun _ _ hab hb ↦ hab.trans_lt hb) hf hsurj hX

/-- Continuous images of $\kappa$-compact spaces are $\kappa$-compact. -/
theorem IsKappaCompact.image {κ : Cardinal.{u}} {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsKappaCompact κ X) {f : X → Y} (hf : Continuous f) :
    IsKappaCompact κ (Set.range f) :=
  hX.of_continuous_surjective (hf.subtype_mk Set.mem_range_self) Set.rangeFactorization_surjective

end KappaCompactAndLindelof

end Topology

namespace Homeomorph

/-- Homeomorphism invariance of `Topology.IsKappaCompact`. -/
theorem isKappaCompact_iff {κ : Cardinal.{u}} {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Topology.IsKappaCompact κ X ↔ Topology.IsKappaCompact κ Y :=
  ⟨fun h ↦ h.of_continuous_surjective e.continuous e.surjective,
    fun h ↦ h.of_continuous_surjective e.symm.continuous e.symm.surjective⟩

end Homeomorph

namespace Topology

section KappaCompactProperties

/-- Every continuous map from a $\kappa$-compact space into `κ.ord.ToType` (with order topology)
is strictly bounded above when `κ.IsRegular`. -/
theorem IsKappaCompact.exists_forall_lt_of_continuous {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {X : Type u} [TopologicalSpace X] (hX : IsKappaCompact κ X) {f : X → κ.ord.ToType}
    (hf : @Continuous X κ.ord.ToType _ (Preorder.topology κ.ord.ToType) f) :
    ∃ α : κ.ord.ToType, ∀ x : X, f x < α := by
  classical
  let : TopologicalSpace κ.ord.ToType := Preorder.topology κ.ord.ToType
  have : OrderTopology κ.ord.ToType := ⟨rfl⟩
  have hnoMax : NoMaxOrder κ.ord.ToType := Ordinal.isSuccPrelimit_type_lt_iff.mp
    (by rw [Ordinal.type_toType]; exact (isSuccLimit_ord hκ.aleph0_le).isSuccPrelimit)
  obtain ⟨𝒱, h𝒱sub, h𝒱card, h𝒱cov⟩ := hX (Set.range (fun α : κ.ord.ToType ↦ f ⁻¹' Set.Iio α))
    (fun _ ⟨α, hEq⟩ ↦ hEq ▸ isOpen_Iio.preimage hf) (Set.eq_univ_iff_forall.mpr fun x ↦
      let ⟨α, hα⟩ := exists_gt (f x); Set.mem_sUnion.mpr ⟨f ⁻¹' Set.Iio α, ⟨α, rfl⟩, hα⟩)
  choose g hg using fun V : 𝒱 ↦ h𝒱sub V.property
  have hScof : #(Set.range g) < Order.cof κ.ord.ToType := by
    rw [Ordinal.cof_toType, hκ.cof_ord]; exact Cardinal.mk_range_le.trans_lt h𝒱card
  obtain ⟨α₀, hα₀⟩ := not_isCofinal_iff.mp fun hcof ↦ (Order.cof_le hcof).not_gt hScof
  refine ⟨α₀, fun x ↦ ?_⟩
  obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp (h𝒱cov.symm ▸ Set.mem_univ x)
  have hsub : f ⁻¹' Set.Iio (g ⟨V, hV⟩) = V := hg ⟨V, hV⟩
  have hfx : f x < g ⟨V, hV⟩ :=
    Set.mem_Iio.mp (Set.mem_preimage.mp (Eq.mp (congrArg (Membership.mem · x) hsub.symm) hxV))
  exact hfx.trans (hα₀ _ ⟨⟨V, hV⟩, rfl⟩)

/-- For regular `κ`, a `< κ`-union of $\kappa$-compact subspaces is $\kappa$-compact. -/
theorem IsKappaCompact.iUnion_of_card_lt {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {X : Type u} [TopologicalSpace X] {ι : Type u} (hι : #ι < κ) {K : ι → Set X}
    (hK : ∀ i, IsKappaCompact κ (K i)) : IsKappaCompact κ (⋃ i, K i) := by
  classical
  rw [isKappaCompact_subtype_iff]; intro 𝒰 hUo hcov
  choose 𝒱 h𝒱sub h𝒱card h𝒱cov using fun i : ι ↦
    isKappaCompact_subtype_iff.mp (hK i) 𝒰 hUo ((Set.subset_iUnion K i).trans hcov)
  refine ⟨⋃ i, 𝒱 i, Set.iUnion_subset h𝒱sub,
    (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hκ hι).mpr h𝒱card, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx; obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (h𝒱cov i hi)
  exact Set.mem_sUnion.mpr ⟨U, Set.mem_iUnion.mpr ⟨i, hU⟩, hxU⟩

/-- A space `X : Type u` is $\aleph_0$-compact iff it is compact. -/
theorem isKappaCompact_aleph0_iff_compactSpace {X : Type u} [TopologicalSpace X] :
    IsKappaCompact (ℵ₀ : Cardinal.{u}) X ↔ CompactSpace X := by
  classical
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  refine ⟨fun hX ι U hUo hcov ↦ ?_, fun hcomp 𝒰 hUo hcov ↦ ?_⟩
  · obtain ⟨𝒱, h𝒱sub, h𝒱card, h𝒱cov⟩ := hX (Set.range U) (Set.forall_mem_range.mpr hUo)
      (Set.eq_univ_iff_forall.mpr fun x ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ x))
        Set.mem_sUnion.mpr ⟨U i, ⟨i, rfl⟩, hi⟩)
    have h𝒱fin : 𝒱.Finite := Cardinal.mk_lt_aleph0_iff.mp h𝒱card
    choose idx hidx using fun V : 𝒱 ↦ h𝒱sub V.property
    refine ⟨h𝒱fin.toFinset.attach.image fun V ↦ idx ⟨V.val, h𝒱fin.mem_toFinset.mp V.property⟩,
      fun x _ ↦ ?_⟩
    obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp (h𝒱cov.symm ▸ Set.mem_univ x)
    have hmem : V ∈ h𝒱fin.toFinset := h𝒱fin.mem_toFinset.mpr hV
    exact Set.mem_iUnion₂.mpr ⟨idx ⟨V, hV⟩, Finset.mem_image.mpr
      ⟨⟨V, hmem⟩, Finset.mem_attach _ _, rfl⟩, by rw [hidx ⟨V, hV⟩]; exact hxV⟩
  · obtain ⟨t, ht⟩ := hcomp (fun U : 𝒰 ↦ U.val) (fun U ↦ hUo U.val U.property)
      (fun x _ ↦ let ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (hcov.symm ▸ Set.mem_univ x)
        Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩)
    refine ⟨Subtype.val '' (t : Set 𝒰), fun _ ⟨U, _, hEq⟩ ↦ hEq ▸ U.property,
      Cardinal.mk_lt_aleph0_iff.mpr (t.finite_toSet.image _),
      Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    obtain ⟨U, hUt, hxU⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact Set.mem_sUnion.mpr ⟨U.val, ⟨U, hUt, rfl⟩, hxU⟩

/-- A space `X : Type u` is a *$K_\kappa$-space* if it is a union of `≤ κ` $\kappa$-compact
subspaces. -/
def IsKKappaSpace (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (ι : Type u) (K : ι → Set X), #ι ≤ κ ∧ (∀ i, IsKappaCompact κ (K i)) ∧ ⋃ i, K i = Set.univ

lemma isKKappaSpace_def (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] : IsKKappaSpace κ X =
    (∃ (ι : Type u) (K : ι → Set X),
      #ι ≤ κ ∧ (∀ i, IsKappaCompact κ (K i)) ∧ ⋃ i, K i = Set.univ) := rfl

@[simp, grind =] theorem isKKappaSpace_iff {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X] :
    IsKKappaSpace κ X ↔ ∃ (ι : Type u) (K : ι → Set X),
      #ι ≤ κ ∧ (∀ i, IsKappaCompact κ (K i)) ∧ ⋃ i, K i = Set.univ := Iff.rfl

/-- Every $\kappa$-compact space is a $K_\kappa$-space. -/
theorem IsKappaCompact.isKKappaSpace {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    (hX : IsKappaCompact κ X) : IsKKappaSpace κ X := by
  have h1κ : 1 ≤ κ := by
    by_contra! hlt; rw [Cardinal.lt_one_iff] at hlt; subst hlt
    obtain ⟨𝒱, _, h𝒱, _⟩ := hX {Set.univ} (fun _ h ↦ h ▸ isOpen_univ) (by simp)
    exact not_lt_zero h𝒱
  exact ⟨PUnit.{u + 1}, fun _ ↦ Set.univ, by simpa using h1κ,
    fun _ ↦ (Homeomorph.Set.univ X).isKappaCompact_iff.mpr hX, Set.iUnion_const Set.univ⟩

end KappaCompactProperties

end Topology

namespace Homeomorph

/-- Homeomorphism invariance of `Topology.IsKKappaSpace`. -/
theorem isKKappaSpace_iff {κ : Cardinal.{u}} {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Topology.IsKKappaSpace κ X ↔ Topology.IsKKappaSpace κ Y := by
  have himp : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (φ : A ≃ₜ B),
      Topology.IsKKappaSpace κ A → Topology.IsKKappaSpace κ B :=
    fun {A B} _ _ φ ⟨ι, K, hι, hK, hcov⟩ ↦
      ⟨ι, fun i ↦ φ '' K i, hι, fun i ↦
        ({ toFun := fun a ↦ ⟨φ a.val, a.val, a.property, rfl⟩,
           invFun := fun b ↦ ⟨φ.symm b.val, let ⟨_, ha, hab⟩ :=
               b.property; hab ▸ φ.symm_apply_apply _ ▸ ha⟩,
           left_inv := fun a ↦ Subtype.ext (φ.symm_apply_apply a.val),
           right_inv := fun b ↦ Subtype.ext (φ.apply_symm_apply b.val),
           continuous_toFun := (φ.continuous.comp continuous_subtypeVal).subtype_mk _,
           continuous_invFun := (φ.symm.continuous.comp continuous_subtypeVal).subtype_mk _ } :
          K i ≃ₜ (φ '' K i : Set B)).isKappaCompact_iff.mp (hK i),
        by rw [← Set.image_iUnion, hcov, Set.image_univ, φ.surjective.range_eq]⟩
  exact ⟨himp e, himp e.symm⟩

end Homeomorph

namespace Topology

section KappaLindelof

/-- A space `X : Type u` is *$\kappa$-Lindelöf* if every open cover has a subcover of size `≤ κ`. -/
def IsKappaLindelof (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ → ∃ 𝒱 ⊆ 𝒰, #𝒱 ≤ κ ∧ ⋃₀ 𝒱 = Set.univ

lemma isKappaLindelof_def (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] :
    IsKappaLindelof κ X = (∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
      ∃ 𝒱 ⊆ 𝒰, #𝒱 ≤ κ ∧ ⋃₀ 𝒱 = Set.univ) := rfl

@[simp, grind =] theorem isKappaLindelof_iff {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X] :
    IsKappaLindelof κ X ↔ ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
      ∃ 𝒱 ⊆ 𝒰, #𝒱 ≤ κ ∧ ⋃₀ 𝒱 = Set.univ := Iff.rfl

/-- Intrinsic ambient-cover characterization of `IsKappaLindelof κ s` on a subspace `s : Set X`. -/
theorem isKappaLindelof_subtype_iff {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    {s : Set X} : IsKappaLindelof κ s ↔ ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → s ⊆ ⋃₀ 𝒰 →
      ∃ 𝒱 ⊆ 𝒰, #𝒱 ≤ κ ∧ s ⊆ ⋃₀ 𝒱 := cardBound_subtype_iff fun _ _ hab hb ↦ hab.trans hb

/-- Continuous surjective images of $\kappa$-Lindelöf spaces are $\kappa$-Lindelöf. -/
theorem IsKappaLindelof.of_continuous_surjective {κ : Cardinal.{u}} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : IsKappaLindelof κ X) {f : X → Y}
    (hf : Continuous f) (hsurj : Function.Surjective f) : IsKappaLindelof κ Y :=
  cardBound_of_continuous_surjective (fun _ _ hab hb ↦ hab.trans hb) hf hsurj hX

/-- Continuous images of $\kappa$-Lindelöf spaces are $\kappa$-Lindelöf. -/
theorem IsKappaLindelof.image {κ : Cardinal.{u}} {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsKappaLindelof κ X) {f : X → Y} (hf : Continuous f) :
    IsKappaLindelof κ (Set.range f) :=
  hX.of_continuous_surjective (hf.subtype_mk Set.mem_range_self) Set.rangeFactorization_surjective

end KappaLindelof

end Topology

namespace Homeomorph

/-- Homeomorphism invariance of `Topology.IsKappaLindelof`. -/
theorem isKappaLindelof_iff {κ : Cardinal.{u}} {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Topology.IsKappaLindelof κ X ↔ Topology.IsKappaLindelof κ Y :=
  ⟨fun h ↦ h.of_continuous_surjective e.continuous e.surjective,
    fun h ↦ h.of_continuous_surjective e.symm.continuous e.symm.surjective⟩

end Homeomorph

namespace Topology

section BasisLindelofAndPowersetSubspaces

/-- Every space with a basis of cardinality `≤ κ` is $\kappa$-Lindelöf. -/
theorem isKappaLindelof_of_isTopologicalBasis_card_le {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] {ℬ : Set (Set X)} (hℬ : TopologicalSpace.IsTopologicalBasis ℬ)
    (hcard : #ℬ ≤ κ) : IsKappaLindelof κ X := by
  classical
  intro 𝒰 hUo hcov
  let ℬ' : Set (Set X) := {B ∈ ℬ | ∃ U ∈ 𝒰, B ⊆ U}
  choose f hfU hfB using fun B : ℬ' ↦ B.property.2
  refine ⟨Set.range f, Set.range_subset_iff.mpr hfU,
    Cardinal.mk_range_le.trans ((Cardinal.mk_le_mk_of_subset (Set.sep_subset _ _)).trans hcard),
    Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (hcov.symm ▸ Set.mem_univ x)
  obtain ⟨B, hB, hxB, hBU⟩ := hℬ.exists_subset_of_mem_open hxU (hUo U hU)
  exact Set.mem_sUnion.mpr ⟨f ⟨B, hB, U, hU, hBU⟩, ⟨⟨B, hB, U, hU, hBU⟩, rfl⟩,
    hfB ⟨B, hB, U, hU, hBU⟩ hxB⟩

/-- Every subspace of a space with a basis of cardinality `≤ κ` is $\kappa$-Lindelöf. -/
theorem isKappaLindelof_subtype_of_isTopologicalBasis_card_le {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] {ℬ : Set (Set X)} (hℬ : TopologicalSpace.IsTopologicalBasis ℬ)
    (hcard : #ℬ ≤ κ) (S : Set X) : IsKappaLindelof κ S :=
  isKappaLindelof_of_isTopologicalBasis_card_le
    (isTopologicalBasis_subtype hℬ (· ∈ S)) (Cardinal.mk_image_le.trans hcard)

/-- For strongly inaccessible `κ`, every subspace of `KappaPowerset κ` is $\kappa$-Lindelöf. -/
theorem KappaPowerset.subtype_isKappaLindelof {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    (S : Set (KappaPowerset κ)) : IsKappaLindelof κ S :=
  isKappaLindelof_subtype_of_isTopologicalBasis_card_le
    (isTopologicalBasis_powersetCyl hκ.isRegular) (mk_powersetCylBasis_le hκ) S

/-- For regular `κ`, every subspace of `KappaPowerset κ` is zero-dimensional. -/
theorem KappaPowerset.subtype_zeroDimensionalSpace {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (S : Set (KappaPowerset κ)) : ZeroDimensionalSpace S := by
  have := KappaPowerset.zeroDimensionalSpace hκ
  exact ZeroDimensionalSpace.of_isTopologicalBasis
    (by rintro _ ⟨B, hB, rfl⟩; exact hB.preimage continuous_subtypeVal)
    (isTopologicalBasis_subtype isTopologicalBasis_isClopen (· ∈ S))

/-- For regular `κ`, every subspace of `KappaPowerset κ` is a $P_\kappa$-space. -/
theorem KappaPowerset.subtype_isPKappaSpace {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (S : Set (KappaPowerset κ)) : TopologicalSpace.IsPKappaSpace κ S := by
  have := KappaPowerset.isPKappaSpace hκ; infer_instance

/-- For regular `κ`, every subspace of `KappaPowerset κ` is a $T_{3.5}$ space. -/
theorem KappaPowerset.subtype_t35Space {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (S : Set (KappaPowerset κ)) : T35Space S := by
  have := KappaPowerset.t35Space hκ; infer_instance

end BasisLindelofAndPowersetSubspaces

end Topology

/-! ### Weakly Compact Cardinals -/

namespace Cardinal

/-- A cardinal `κ : Cardinal.{u}` is a *weakly compact cardinal* (in the topological sense of
Comfort--Negrepontis) if `ℵ₀ < κ` and `Topology.KappaCantor κ` is $\kappa$-compact. -/
def IsWeaklyCompactCardinal (κ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ Topology.IsKappaCompact κ (Topology.KappaCantor κ)

lemma isWeaklyCompactCardinal_def (κ : Cardinal.{u}) :
    IsWeaklyCompactCardinal κ =
      (ℵ₀ < κ ∧ Topology.IsKappaCompact κ (Topology.KappaCantor κ)) := rfl

@[simp, grind =] theorem isWeaklyCompactCardinal_iff {κ : Cardinal.{u}} :
    IsWeaklyCompactCardinal κ ↔
      ℵ₀ < κ ∧ Topology.IsKappaCompact κ (Topology.KappaCantor κ) := Iff.rfl

/-- Every weakly compact cardinal is uncountable. -/
theorem IsWeaklyCompactCardinal.aleph0_lt {κ : Cardinal.{u}}
    (hκ : κ.IsWeaklyCompactCardinal) : ℵ₀ < κ := hκ.1

/-- For every weakly compact cardinal `κ`, `Topology.KappaCantor κ` is $\kappa$-compact. -/
theorem IsWeaklyCompactCardinal.isKappaCompact {κ : Cardinal.{u}}
    (hκ : κ.IsWeaklyCompactCardinal) :
    Topology.IsKappaCompact κ (Topology.KappaCantor κ) := hκ.2

/-- For every weakly compact cardinal `κ`, `Topology.KappaPowerset κ` is $\kappa$-compact. -/
theorem IsWeaklyCompactCardinal.isKappaCompact_kappaPowerset {κ : Cardinal.{u}}
    (hκ : κ.IsWeaklyCompactCardinal) :
    Topology.IsKappaCompact κ (Topology.KappaPowerset κ) :=
  (Topology.kappaPowersetHomeomorphKappaCantor κ).isKappaCompact_iff.mpr hκ.isKappaCompact

private lemma isStrongPrelimit_of_isWeaklyCompactCardinal {κ : Cardinal.{u}}
    (hκ : κ.IsWeaklyCompactCardinal) : IsStrongPrelimit κ := by
  classical
  intro μ hμ; by_contra! hle
  obtain ⟨ι⟩ := (Cardinal.le_def _ _).mp
    (by simpa only [Cardinal.mk_ord_toType] using hμ.le : #(μ.ord.ToType) ≤ #(κ.ord.ToType))
  let F : (μ.ord.ToType → ULift.{u} Bool) → Set (Topology.KappaCantor κ) :=
    fun g ↦ {f | ∀ i : μ.ord.ToType, f (ι i) = (g i).down}
  have hF_open : ∀ g, IsOpen (F g) := fun g ↦ by
    let U : κ.ord.ToType → Set Bool :=
      fun j ↦ {b : Bool | ∀ i : μ.ord.ToType, ι i = j → b = (g i).down}
    have hFeq : F g = {f | ∀ j ∈ Set.range ι, f j ∈ U j} := by
      ext f; simp only [F, Set.mem_ofPred_eq, Set.mem_range, U]
      refine ⟨fun hf j ⟨i, hi⟩ i' hi' ↦ ?_, fun hf i ↦ hf (ι i) ⟨i, rfl⟩ i rfl⟩
      obtain rfl := hi; obtain rfl := ι.injective hi'; exact hf i'
    exact hFeq ▸ Topology.KappaCantor.isOpen_box
      (Cardinal.mk_range_le.trans_lt (by simpa using hμ))
  have hF_ne : ∀ g, (F g).Nonempty := fun g ↦
    ⟨Topology.KappaCantor.ofFun fun j ↦ if h : ∃ i, ι i = j then (g h.choose).down else false,
      fun i ↦ by
        have hex : ∃ i', ι i' = ι i := ⟨i, rfl⟩
        change (if h : ∃ i', ι i' = ι i then (g h.choose).down else false) = (g i).down
        simp only [hex, ↓reduceDIte]; rw [ι.injective hex.choose_spec]⟩
  have hF_disj : Pairwise (Disjoint on F) := fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne (funext fun i ↦ congrArg ULift.up ((h₁ i).symm.trans (h₂ i)))
  have hF_inj : Function.Injective F := fun g₁ g₂ heq ↦ by_contra fun hne ↦
    let ⟨_, hf⟩ := hF_ne g₁; Set.disjoint_left.mp (hF_disj hne) hf (heq ▸ hf)
  obtain ⟨𝒱, h𝒱sub, h𝒱card, h𝒱cov⟩ := hκ.isKappaCompact (Set.range F)
    (Set.forall_mem_range.mpr hF_open) (Set.eq_univ_iff_forall.mpr fun f ↦
      Set.mem_sUnion.mpr ⟨F (fun i ↦ ⟨f (ι i)⟩), ⟨_, rfl⟩, fun _ ↦ rfl⟩)
  have hsub_all : Set.range F ⊆ 𝒱 := by
    rintro _ ⟨g, rfl⟩; obtain ⟨f, hfg⟩ := hF_ne g
    obtain ⟨V, hV, hfV⟩ := Set.mem_sUnion.mp (h𝒱cov.symm ▸ Set.mem_univ f)
    obtain ⟨g', rfl⟩ := h𝒱sub hV
    by_cases hgg : g = g'; · rwa [hgg]
    · exact False.elim (Set.disjoint_left.mp (hF_disj hgg) hfg hfV)
  have hpow_lt : (2 : Cardinal.{u}) ^ μ < κ := by
    calc (2 : Cardinal.{u}) ^ μ = #(μ.ord.ToType → ULift.{u} Bool) := by
          rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift,
            Cardinal.mk_ord_toType]; simp
      _ = #(Set.range F) := (Cardinal.mk_range_eq F hF_inj).symm
      _ ≤ #𝒱 := Cardinal.mk_le_mk_of_subset hsub_all
      _ < κ := h𝒱card
  exact hle.not_gt hpow_lt

private lemma le_cof_ord_of_isWeaklyCompactCardinal {κ : Cardinal.{u}}
    (hκ : κ.IsWeaklyCompactCardinal) (hstrong : IsStrongPrelimit κ) : κ ≤ κ.ord.cof := by
  classical
  by_contra! hcof
  let lam : Cardinal.{u} := κ.ord.cof
  obtain ⟨C, hC_cof, hC_card⟩ := Order.exists_cof_eq κ.ord.ToType
  rw [Ordinal.cof_toType] at hC_card
  obtain ⟨e⟩ := Cardinal.eq.mp (by rw [Cardinal.mk_ord_toType]; exact hC_card.symm :
    #lam.ord.ToType = #C)
  let γ : lam.ord.ToType → κ.ord.ToType := fun ξ ↦ (e ξ).val
  have hγ_inj : Function.Injective γ := Subtype.val_injective.comp e.injective
  have hγ_cof : IsCofinal (Set.range γ) := fun α ↦
    let ⟨c, hc, hac⟩ := hC_cof α; ⟨c, ⟨e.symm ⟨c, hc⟩, by simp [γ]⟩, hac⟩
  let B : lam.ord.ToType → Set κ.ord.ToType := fun ξ ↦ Set.Iio (γ ξ) \ Set.range γ
  have hB_lt : ∀ ξ, #(B ξ) < κ := fun ξ ↦
    (Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans_lt ((Cardinal.mk_Iio_lt (γ ξ)
      (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq (Cardinal.mk_ord_toType κ))
  have hB_cof : ∀ θ < κ, ∃ ξ : lam.ord.ToType, θ ≤ #(B ξ) := fun θ hθ ↦ by
    let ν : Cardinal.{u} := max θ (max ℵ₀ (Order.succ lam))
    have hstr_lim : IsStrongLimit κ := ⟨(aleph0_pos.trans hκ.aleph0_lt).ne', hstrong⟩
    obtain ⟨α, hα⟩ := Ordinal.typein_surj (· < · : κ.ord.ToType → κ.ord.ToType → Prop)
      (by rw [Ordinal.type_toType, Cardinal.ord_lt_ord]
          exact max_lt hθ (max_lt hκ.aleph0_lt (hstr_lim.isSuccLimit.succ_lt hcof)))
    obtain ⟨_, ⟨ξ, rfl⟩, hαξ⟩ := hγ_cof α
    refine ⟨ξ, (le_max_left θ (max ℵ₀ (Order.succ lam))).trans ?_⟩
    by_contra! hB_lt_ν
    have hle_sum : ν ≤ #(B ξ) + lam := calc
      ν = #(Set.Iio α) := by rw [← Cardinal.card_ord ν, ← hα, Ordinal.card_typein]; rfl
      _ ≤ #(B ξ ∪ Set.range γ : Set κ.ord.ToType) := Cardinal.mk_le_mk_of_subset fun δ hδ ↦
          if h : δ ∈ Set.range γ then Or.inr h else Or.inl ⟨hδ.trans_le hαξ, h⟩
      _ ≤ #(B ξ) + #(Set.range γ) := Cardinal.mk_union_le _ _
      _ ≤ #(B ξ) + lam :=
          add_le_add le_rfl (Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType lam))
    exact (Cardinal.add_lt_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hB_lt_ν
      ((Order.lt_succ lam).trans_le ((le_max_right _ _).trans (le_max_right _ _)))).not_ge hle_sum
  let Z₀ : Set (Topology.KappaCantor κ) := {f | ∀ ξ : lam.ord.ToType, f (γ ξ) = false}
  let W : (Σ ξ : lam.ord.ToType, B ξ → ULift.{u} Bool) → Set (Topology.KappaCantor κ) :=
    fun p ↦ {f | (∀ η < p.1, f (γ η) = false) ∧ f (γ p.1) = true ∧
      ∀ b : B p.1, f b.val = (p.2 b).down}
  have hZ₀_open : IsOpen Z₀ :=
    (show Z₀ = {f | ∀ a ∈ Set.range γ, f a ∈ ({false} : Set Bool)} by
      ext f; exact ⟨fun h _ ⟨ξ, hξ⟩ ↦ hξ ▸ h ξ, fun h ξ ↦ h (γ ξ) ⟨ξ, rfl⟩⟩) ▸
      Topology.KappaCantor.isOpen_box
        (Cardinal.mk_range_le.trans_lt (by rw [Cardinal.mk_ord_toType]; exact hcof))
  have hW_open : ∀ p, IsOpen (W p) := fun ⟨ξ, g⟩ ↦ by
    let S : Set κ.ord.ToType := (γ '' Set.Iic ξ) ∪ B ξ
    let U : κ.ord.ToType → Set Bool := fun a ↦
      {b : Bool | (∀ η ≤ ξ, γ η = a → b = (if η = ξ then true else false)) ∧
        (∀ h : a ∈ B ξ, b = (g ⟨a, h⟩).down)}
    have hS_lt : #S < κ := (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt hκ.aleph0_lt.le (Cardinal.mk_image_le.trans_lt
        ((Cardinal.mk_le_mk_of_subset (Set.subset_univ _)).trans_lt
          (by simpa [Cardinal.mk_ord_toType] using hcof))) (hB_lt ξ))
    have hWeq : W ⟨ξ, g⟩ = {f | ∀ a ∈ S, f a ∈ U a} := by
      ext f; simp only [W, S, Set.mem_union, Set.mem_image, Set.mem_Iic, Set.mem_ofPred_eq, U]
      refine ⟨?_, fun h ↦ ⟨fun η hη ↦ ?_, ?_, fun b ↦ (h b.val (Or.inr b.property)).2 b.property⟩⟩
      · rintro ⟨h1, h2, h3⟩ a (⟨η, hη, rfl⟩ | haB)
        · refine ⟨fun η' hη' hEq ↦ ?_, fun haB ↦ False.elim (haB.2 ⟨η, rfl⟩)⟩
          obtain rfl := hγ_inj hEq; rcases lt_or_eq_of_le hη' with hlt | rfl
          · have hne : η' ≠ ξ := hlt.ne; simp [hne, h1 η' hlt]
          · simp [h2]
        · exact ⟨fun η' _ hEq ↦ False.elim (haB.2 ⟨η', hEq⟩), fun h' ↦ h3 ⟨a, h'⟩⟩
      · have hm := (h (γ η) (Or.inl ⟨η, hη.le, rfl⟩)).1 η hη.le rfl; simpa [hη.ne] using hm
      · have hm := (h (γ ξ) (Or.inl ⟨ξ, le_rfl, rfl⟩)).1 ξ le_rfl rfl; simpa using hm
    exact hWeq ▸ Topology.KappaCantor.isOpen_box hS_lt
  have hW_ne : ∀ p, (W p).Nonempty := fun ⟨ξ, g⟩ ↦
    ⟨Topology.KappaCantor.ofFun fun a ↦
        if a = γ ξ then true else if h : a ∈ B ξ then (g ⟨a, h⟩).down else false,
      fun η hη ↦ by
        have hne : γ η ≠ γ ξ := fun heq ↦ hη.ne (hγ_inj heq)
        have hnot : γ η ∉ B ξ := fun hb ↦ hb.2 ⟨η, rfl⟩
        change (if γ η = γ ξ then true else if h : γ η ∈ B ξ then (g ⟨γ η, h⟩).down else false) =
          false
        simp only [hne, ↓reduceIte, hnot, ↓reduceDIte],
      by
        change (if γ ξ = γ ξ then true else if h : γ ξ ∈ B ξ then (g ⟨γ ξ, h⟩).down else false) =
          true
        simp,
      fun b ↦ by
        have hne : b.val ≠ γ ξ := fun heq ↦ b.property.2 ⟨ξ, heq.symm⟩
        change (if b.val =
            γ ξ then true else if h : b.val ∈ B ξ then (g ⟨b.val, h⟩).down else false) =
          (g b).down
        simp only [hne, ↓reduceIte, b.property, ↓reduceDIte]⟩
  have hW_disj : Pairwise (Disjoint on W) := fun ⟨ξ₁, g₁⟩ ⟨ξ₂, g₂⟩ hne ↦
    Set.disjoint_left.mpr fun _ hf₁ hf₂ ↦ by
      rcases lt_trichotomy ξ₁ ξ₂ with hlt | rfl | hgt
      · exact Bool.false_ne_true ((hf₂.1 ξ₁ hlt).symm.trans hf₁.2.1)
      · exact hne (by
          congr 1
          exact funext fun b ↦ congrArg ULift.up ((hf₁.2.2 b).symm.trans (hf₂.2.2 b)))
      · exact Bool.false_ne_true ((hf₁.1 ξ₂ hgt).symm.trans hf₂.2.1)
  have hZW_disj : ∀ p, Disjoint Z₀ (W p) := fun ⟨ξ, _⟩ ↦ Set.disjoint_left.mpr fun _ hfZ hfW ↦
    Bool.false_ne_true ((hfZ ξ).symm.trans hfW.2.1)
  have hW_inj : Function.Injective W := fun p₁ p₂ heq ↦ by_contra fun hne ↦
    let ⟨_, hf⟩ := hW_ne p₁; Set.disjoint_left.mp (hW_disj hne) hf (heq ▸ hf)
  have h𝒰_open : ∀ U ∈ insert Z₀ (Set.range W), IsOpen U := by
    rintro U (rfl | ⟨p, rfl⟩)
    · exact hZ₀_open
    · exact hW_open p
  obtain ⟨𝒱, h𝒱sub, h𝒱card, h𝒱cov⟩ := hκ.isKappaCompact (insert Z₀ (Set.range W)) h𝒰_open
    (Set.eq_univ_iff_forall.mpr fun f ↦ by
      by_cases hzero : ∀ ξ, f (γ ξ) = false
      · exact Set.mem_sUnion.mpr ⟨Z₀, Set.mem_insert _ _, hzero⟩
      · push Not at hzero
        let Strue : Set lam.ord.ToType := {ξ | f (γ ξ) = true}
        have hSne : Strue.Nonempty := let ⟨ξ, hξ⟩ := hzero; ⟨ξ, Bool.eq_true_of_not_eq_false hξ⟩
        let ξ₀ := WellFounded.min wellFounded_lt Strue hSne
        exact Set.mem_sUnion.mpr ⟨W ⟨ξ₀, fun b ↦ ⟨f b.val⟩⟩, Set.mem_insert_of_mem _ ⟨_, rfl⟩,
          fun η hη ↦ by_contra fun hne ↦
            WellFounded.not_lt_min wellFounded_lt Strue
              (show η ∈ Strue from Bool.eq_true_of_not_eq_false hne) hη,
          WellFounded.min_mem wellFounded_lt Strue hSne, fun _ ↦ rfl⟩)
  have hsub_W : Set.range W ⊆ 𝒱 := by
    rintro _ ⟨p, rfl⟩; obtain ⟨f, hfW⟩ := hW_ne p
    obtain ⟨V, hV, hfV⟩ := Set.mem_sUnion.mp (h𝒱cov.symm ▸ Set.mem_univ f)
    rcases Set.mem_insert_iff.mp (h𝒱sub hV) with rfl | ⟨q, rfl⟩
    · exact False.elim (Set.disjoint_left.mp (hZW_disj p) hfV hfW)
    · by_cases hpq : p = q; · rwa [hpq]
      · exact False.elim (Set.disjoint_left.mp (hW_disj hpq) hfW hfV)
  have hκ_le : κ ≤ #(Set.range W) := by
    rw [Cardinal.mk_range_eq W hW_inj, Cardinal.mk_sigma]
    refine le_of_forall_lt fun θ hθ ↦ ?_; obtain ⟨ξ, hξ⟩ := hB_cof θ hθ
    have hlt : θ < #(B ξ → ULift.{u} Bool) := by
      rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift,
        Cardinal.mk_bool, Cardinal.lift_two]
      exact hξ.trans_lt (Cardinal.cantor #(B ξ))
    exact hlt.trans_le (Cardinal.le_sum (fun ξ ↦ #(B ξ → ULift.{u} Bool)) ξ)
  exact hκ_le.not_gt ((Cardinal.mk_le_mk_of_subset hsub_W).trans_lt h𝒱card)

/-- Every weakly compact cardinal is strongly inaccessible. -/
theorem IsWeaklyCompactCardinal.isInaccessible {κ : Cardinal.{u}}
    (hκ : κ.IsWeaklyCompactCardinal) : κ.IsInaccessible :=
  have hstrong := isStrongPrelimit_of_isWeaklyCompactCardinal hκ
  ⟨hκ.aleph0_lt, le_cof_ord_of_isWeaklyCompactCardinal hκ hstrong, hstrong⟩

/-- Negative witness: `ℵ₀` is not a weakly compact cardinal. -/
theorem not_isWeaklyCompactCardinal_aleph0 : ¬ IsWeaklyCompactCardinal (ℵ₀ : Cardinal.{u}) :=
  fun h ↦ h.aleph0_lt.false

/-- Negative witness: no successor cardinal is weakly compact. -/
theorem not_isWeaklyCompactCardinal_succ (μ : Cardinal.{u}) :
    ¬ IsWeaklyCompactCardinal (Order.succ μ) :=
  fun h ↦ Order.not_isSuccLimit_succ μ h.isInaccessible.isSuccLimit

end Cardinal

/-! ### Generalized Cover Classes, $\kappa$-Selection Principles, and $\mathrm{non}(P)$ -/

namespace Topology

section GeneralizedCovers

/-- The collection $\mathcal{O}_\kappa(X)$ of all open covers of `X` of cardinality `κ`. -/
def openCoversOfCard (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] : Set (Set (Set X)) :=
  {𝒰 : Set (Set X) | 𝒰.IsOpenCover ∧ #𝒰 = κ}

lemma openCoversOfCard_def (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] :
    openCoversOfCard κ X = {𝒰 : Set (Set X) | 𝒰.IsOpenCover ∧ #𝒰 = κ} := rfl

@[simp, grind =] theorem mem_openCoversOfCard_iff {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] {𝒰 : Set (Set X)} :
    𝒰 ∈ openCoversOfCard κ X ↔ 𝒰.IsOpenCover ∧ #𝒰 = κ := Iff.rfl

/-- A family `𝒰` is a *$\kappa$-cover* if `Set.univ ∉ 𝒰` and every `< κ`-subset lies in some
`U ∈ 𝒰`. -/
def IsKappaCover (κ : Cardinal.{u}) {X : Type u} (𝒰 : Set (Set X)) : Prop :=
  Set.univ ∉ 𝒰 ∧ ∀ F : Set X, #F < κ → ∃ U ∈ 𝒰, F ⊆ U

lemma isKappaCover_def (κ : Cardinal.{u}) {X : Type u} (𝒰 : Set (Set X)) :
    IsKappaCover κ 𝒰 = (Set.univ ∉ 𝒰 ∧ ∀ F : Set X, #F < κ → ∃ U ∈ 𝒰, F ⊆ U) := rfl

@[simp, grind =] theorem isKappaCover_iff {κ : Cardinal.{u}} {X : Type u} {𝒰 : Set (Set X)} :
    IsKappaCover κ 𝒰 ↔ Set.univ ∉ 𝒰 ∧ ∀ F : Set X, #F < κ → ∃ U ∈ 𝒰, F ⊆ U := Iff.rfl

/-- The collection of all open $\kappa$-covers of `X`. -/
def omegaKappaCoversAll (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] : Set (Set (Set X)) :=
  {𝒰 | (∀ U ∈ 𝒰, IsOpen U) ∧ IsKappaCover κ 𝒰}

lemma omegaKappaCoversAll_def (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] :
    omegaKappaCoversAll κ X = {𝒰 | (∀ U ∈ 𝒰, IsOpen U) ∧ IsKappaCover κ 𝒰} := rfl

@[simp, grind =] theorem mem_omegaKappaCoversAll_iff {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] {𝒰 : Set (Set X)} :
    𝒰 ∈ omegaKappaCoversAll κ X ↔ (∀ U ∈ 𝒰, IsOpen U) ∧ IsKappaCover κ 𝒰 := Iff.rfl

/-- The collection $\Omega_\kappa(X)$ of all open $\kappa$-covers of `X` of cardinality `κ`. -/
def omegaKappaCovers (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] : Set (Set (Set X)) :=
  {𝒰 ∈ omegaKappaCoversAll κ X | #𝒰 = κ}

lemma omegaKappaCovers_def (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] :
    omegaKappaCovers κ X = {𝒰 ∈ omegaKappaCoversAll κ X | #𝒰 = κ} := rfl

@[simp, grind =] theorem mem_omegaKappaCovers_iff {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] {𝒰 : Set (Set X)} :
    𝒰 ∈ omegaKappaCovers κ X ↔ 𝒰 ∈ omegaKappaCoversAll κ X ∧ #𝒰 = κ := Iff.rfl

/-- A family `𝒰` is a *$\gamma_\kappa$-cover* if `#𝒰 = κ` and `#{U ∈ 𝒰 | x ∉ U} < κ` for all
`x : X`. -/
def IsGammaKappaCover (κ : Cardinal.{u}) {X : Type u} (𝒰 : Set (Set X)) : Prop :=
  #𝒰 = κ ∧ ∀ x : X, #{U ∈ 𝒰 | x ∉ U} < κ

lemma isGammaKappaCover_def (κ : Cardinal.{u}) {X : Type u} (𝒰 : Set (Set X)) :
    IsGammaKappaCover κ 𝒰 = (#𝒰 = κ ∧ ∀ x : X, #{U ∈ 𝒰 | x ∉ U} < κ) := rfl

@[simp, grind =] theorem isGammaKappaCover_iff {κ : Cardinal.{u}} {X : Type u} {𝒰 : Set (Set X)} :
    IsGammaKappaCover κ 𝒰 ↔ #𝒰 = κ ∧ ∀ x : X, #{U ∈ 𝒰 | x ∉ U} < κ := Iff.rfl

/-- The collection $\Gamma_\kappa(X)$ of all open $\gamma_\kappa$-covers of `X`. -/
def gammaKappaCovers (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] : Set (Set (Set X)) :=
  {𝒰 | (∀ U ∈ 𝒰, IsOpen U) ∧ IsGammaKappaCover κ 𝒰}

lemma gammaKappaCovers_def (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] :
    gammaKappaCovers κ X = {𝒰 | (∀ U ∈ 𝒰, IsOpen U) ∧ IsGammaKappaCover κ 𝒰} := rfl

@[simp, grind =] theorem mem_gammaKappaCovers_iff {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] {𝒰 : Set (Set X)} :
    𝒰 ∈ gammaKappaCovers κ X ↔ (∀ U ∈ 𝒰, IsOpen U) ∧ IsGammaKappaCover κ 𝒰 := Iff.rfl

/-- If `IsKappaCover κ 𝒰` and `κ` is regular, then every subset `A : Set X` with `#A < κ` is
contained in at least `κ` members of `𝒰`. -/
theorem IsKappaCover.card_containing_ge {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {X : Type u} {𝒰 : Set (Set X)} (h𝒰 : IsKappaCover κ 𝒰) {A : Set X} (hA : #A < κ) :
    κ ≤ #{U ∈ 𝒰 | A ⊆ U} := by
  classical
  by_contra! hlt
  let ℱ : Set (Set X) := {U ∈ 𝒰 | A ⊆ U}
  have huniv : ∀ U : ℱ, ∃ x : X, x ∉ U.val := fun U ↦ by
    by_contra! hall; exact h𝒰.1 (Set.eq_univ_iff_forall.mpr hall ▸ U.property.1)
  choose x hx using huniv
  have hF : #((A ∪ Set.range x : Set X)) < κ := (Cardinal.mk_union_le _ _).trans_lt
    (Cardinal.add_lt_of_lt hκ.aleph0_le hA (Cardinal.mk_range_le.trans_lt hlt))
  obtain ⟨U₀, hU₀, hFU₀⟩ := h𝒰.2 (A ∪ Set.range x) hF
  exact hx ⟨U₀, hU₀, Set.subset_union_left.trans hFU₀⟩
    (hFU₀ (Set.subset_union_right ⟨⟨U₀, hU₀, Set.subset_union_left.trans hFU₀⟩, rfl⟩))

end GeneralizedCovers

section SelectionPrinciples

/-- Generalized $\kappa$-indexed single selection
$\mathsf{S}_1^\kappa(\mathcal{F}, \mathcal{G})$. -/
def HasKappaSingleSelection (κ : Cardinal.{u}) {Y : Type u} (ℱ 𝒢 : Set (Set Y)) : Prop :=
  ∀ 𝒰 : κ.ord.ToType → Set Y, (∀ α, 𝒰 α ∈ ℱ) →
    ∃ u : κ.ord.ToType → Y, (∀ α, u α ∈ 𝒰 α) ∧ Set.range u ∈ 𝒢

lemma hasKappaSingleSelection_def (κ : Cardinal.{u}) {Y : Type u} (ℱ 𝒢 : Set (Set Y)) :
    HasKappaSingleSelection κ ℱ 𝒢 = (∀ 𝒰 : κ.ord.ToType → Set Y, (∀ α, 𝒰 α ∈ ℱ) →
      ∃ u : κ.ord.ToType → Y, (∀ α, u α ∈ 𝒰 α) ∧ Set.range u ∈ 𝒢) := rfl

@[simp, grind =] theorem hasKappaSingleSelection_iff {κ : Cardinal.{u}} {Y : Type u}
    {ℱ 𝒢 : Set (Set Y)} : HasKappaSingleSelection κ ℱ 𝒢 ↔
      ∀ 𝒰 : κ.ord.ToType → Set Y, (∀ α, 𝒰 α ∈ ℱ) →
        ∃ u : κ.ord.ToType → Y, (∀ α, u α ∈ 𝒰 α) ∧ Set.range u ∈ 𝒢 := Iff.rfl

/-- Monotonicity of `HasKappaSingleSelection` in the source and target families. -/
theorem HasKappaSingleSelection.mono {κ : Cardinal.{u}} {Y : Type u} {ℱ ℱ' 𝒢 𝒢' : Set (Set Y)}
    (h : HasKappaSingleSelection κ ℱ 𝒢) (hℱ : ℱ' ⊆ ℱ) (h𝒢 : 𝒢 ⊆ 𝒢') :
    HasKappaSingleSelection κ ℱ' 𝒢' := fun 𝒰 h𝒰 ↦
  let ⟨u, hu, hr⟩ := h 𝒰 fun α ↦ hℱ (h𝒰 α); ⟨u, hu, h𝒢 hr⟩

/-- Generalized $\kappa$-indexed small selection $\mathsf{S}_{<\kappa}^\kappa(\mathcal{F},
\mathcal{G})$. -/
def HasKappaSmallSelection (κ : Cardinal.{u}) {Y : Type u} (ℱ 𝒢 : Set (Set Y)) : Prop :=
  ∀ 𝒰 : κ.ord.ToType → Set Y, (∀ α, 𝒰 α ∈ ℱ) →
    ∃ 𝒱 : κ.ord.ToType → Set Y, (∀ α, 𝒱 α ⊆ 𝒰 α ∧ #(𝒱 α) < κ) ∧ (⋃ α, 𝒱 α) ∈ 𝒢

lemma hasKappaSmallSelection_def (κ : Cardinal.{u}) {Y : Type u} (ℱ 𝒢 : Set (Set Y)) :
    HasKappaSmallSelection κ ℱ 𝒢 = (∀ 𝒰 : κ.ord.ToType → Set Y, (∀ α, 𝒰 α ∈ ℱ) →
      ∃ 𝒱 : κ.ord.ToType → Set Y, (∀ α, 𝒱 α ⊆ 𝒰 α ∧ #(𝒱 α) < κ) ∧ (⋃ α, 𝒱 α) ∈ 𝒢) := rfl

@[simp, grind =] theorem hasKappaSmallSelection_iff {κ : Cardinal.{u}} {Y : Type u}
    {ℱ 𝒢 : Set (Set Y)} : HasKappaSmallSelection κ ℱ 𝒢 ↔
      ∀ 𝒰 : κ.ord.ToType → Set Y, (∀ α, 𝒰 α ∈ ℱ) →
        ∃ 𝒱 : κ.ord.ToType → Set Y, (∀ α, 𝒱 α ⊆ 𝒰 α ∧ #(𝒱 α) < κ) ∧ (⋃ α, 𝒱 α) ∈ 𝒢 := Iff.rfl

/-- Monotonicity of `HasKappaSmallSelection` in the source and target families. -/
theorem HasKappaSmallSelection.mono {κ : Cardinal.{u}} {Y : Type u} {ℱ ℱ' 𝒢 𝒢' : Set (Set Y)}
    (h : HasKappaSmallSelection κ ℱ 𝒢) (hℱ : ℱ' ⊆ ℱ) (h𝒢 : 𝒢 ⊆ 𝒢') :
    HasKappaSmallSelection κ ℱ' 𝒢' := fun 𝒰 h𝒰 ↦
  let ⟨𝒱, h𝒱, hr⟩ := h 𝒰 fun α ↦ hℱ (h𝒰 α); ⟨𝒱, h𝒱, h𝒢 hr⟩

/-- Generalized $\kappa$-indexed union-small selection $\mathsf{U}_{<\kappa}^\kappa(\mathcal{F},
\mathcal{G})$. -/
def HasKappaUnionSmallSelection (κ : Cardinal.{u}) {X : Type u} (ℱ 𝒢 : Set (Set (Set X))) : Prop :=
  ∀ 𝒰 : κ.ord.ToType → Set (Set X), (∀ α, 𝒰 α ∈ ℱ) →
    ∃ 𝒱 : κ.ord.ToType → Set (Set X), (∀ α, 𝒱 α ⊆ 𝒰 α ∧ #(𝒱 α) < κ) ∧
      (Set.range (fun α ↦ ⋃₀ (𝒱 α)) ∈ 𝒢 ∨ ∃ α, ⋃₀ (𝒱 α) = Set.univ)

lemma hasKappaUnionSmallSelection_def (κ : Cardinal.{u}) {X : Type u} (ℱ 𝒢 : Set (Set (Set X))) :
    HasKappaUnionSmallSelection κ ℱ 𝒢 = (∀ 𝒰 : κ.ord.ToType → Set (Set X), (∀ α, 𝒰 α ∈ ℱ) →
      ∃ 𝒱 : κ.ord.ToType → Set (Set X), (∀ α, 𝒱 α ⊆ 𝒰 α ∧ #(𝒱 α) < κ) ∧
        (Set.range (fun α ↦ ⋃₀ (𝒱 α)) ∈ 𝒢 ∨ ∃ α, ⋃₀ (𝒱 α) = Set.univ)) := rfl

@[simp, grind =] theorem hasKappaUnionSmallSelection_iff {κ : Cardinal.{u}} {X : Type u}
    {ℱ 𝒢 : Set (Set (Set X))} : HasKappaUnionSmallSelection κ ℱ 𝒢 ↔
      ∀ 𝒰 : κ.ord.ToType → Set (Set X), (∀ α, 𝒰 α ∈ ℱ) →
        ∃ 𝒱 : κ.ord.ToType → Set (Set X), (∀ α, 𝒱 α ⊆ 𝒰 α ∧ #(𝒱 α) < κ) ∧
          (Set.range (fun α ↦ ⋃₀ (𝒱 α)) ∈ 𝒢 ∨ ∃ α, ⋃₀ (𝒱 α) = Set.univ) := Iff.rfl

/-- Monotonicity of `HasKappaUnionSmallSelection` in the source and target families. -/
theorem HasKappaUnionSmallSelection.mono {κ : Cardinal.{u}} {X : Type u}
    {ℱ ℱ' 𝒢 𝒢' : Set (Set (Set X))} (h : HasKappaUnionSmallSelection κ ℱ 𝒢)
    (hℱ : ℱ' ⊆ ℱ) (h𝒢 : 𝒢 ⊆ 𝒢') : HasKappaUnionSmallSelection κ ℱ' 𝒢' := fun 𝒰 h𝒰 ↦
  let ⟨𝒱, h𝒱, hr⟩ := h 𝒰 fun α ↦ hℱ (h𝒰 α); ⟨𝒱, h𝒱, hr.imp_left fun hm ↦ h𝒢 hm⟩

/-- A space `X` is *$\kappa$-Hurewicz* if it satisfies
`HasKappaUnionSmallSelection κ {𝒰 : Set (Set X) | 𝒰.IsOpenCover} (gammaKappaCovers κ X)`. -/
def IsKappaHurewicz (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] : Prop :=
  HasKappaUnionSmallSelection κ {𝒰 : Set (Set X) | 𝒰.IsOpenCover} (gammaKappaCovers κ X)

lemma isKappaHurewicz_def (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] :
    IsKappaHurewicz κ X =
      HasKappaUnionSmallSelection κ {𝒰 : Set (Set X) | 𝒰.IsOpenCover} (gammaKappaCovers κ X) := rfl

@[simp, grind =] theorem isKappaHurewicz_iff {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X] :
    IsKappaHurewicz κ X ↔
      HasKappaUnionSmallSelection κ {𝒰 : Set (Set X) | 𝒰.IsOpenCover} (gammaKappaCovers κ X) :=
  Iff.rfl

/-- A space `X` is *$\kappa$-Menger* if it satisfies
`HasKappaSmallSelection κ {𝒰 : Set (Set X) | 𝒰.IsOpenCover} {𝒰 : Set (Set X) | 𝒰.IsOpenCover}`. -/
def IsKappaMenger (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] : Prop :=
  HasKappaSmallSelection κ {𝒰 : Set (Set X) | 𝒰.IsOpenCover} {𝒰 : Set (Set X) | 𝒰.IsOpenCover}

lemma isKappaMenger_def (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] :
    IsKappaMenger κ X =
      HasKappaSmallSelection κ {𝒰 : Set (Set X) | 𝒰.IsOpenCover}
        {𝒰 : Set (Set X) | 𝒰.IsOpenCover} := rfl

@[simp, grind =] theorem isKappaMenger_iff {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X] :
    IsKappaMenger κ X ↔
      HasKappaSmallSelection κ {𝒰 : Set (Set X) | 𝒰.IsOpenCover}
        {𝒰 : Set (Set X) | 𝒰.IsOpenCover} := Iff.rfl

/-- A space `X` is a *$\gamma_\kappa$-space* if every open $\kappa$-cover has an open
$\gamma_\kappa$-subcover. -/
def IsGammaKappaSpace (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 ∈ omegaKappaCoversAll κ X, ∃ 𝒱 ⊆ 𝒰, 𝒱 ∈ gammaKappaCovers κ X

lemma isGammaKappaSpace_def (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] :
    IsGammaKappaSpace κ X =
      (∀ 𝒰 ∈ omegaKappaCoversAll κ X, ∃ 𝒱 ⊆ 𝒰, 𝒱 ∈ gammaKappaCovers κ X) := rfl

@[simp, grind =] theorem isGammaKappaSpace_iff {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] : IsGammaKappaSpace κ X ↔
      ∀ 𝒰 ∈ omegaKappaCoversAll κ X, ∃ 𝒱 ⊆ 𝒰, 𝒱 ∈ gammaKappaCovers κ X := Iff.rfl

/-- `Y ⊆ X` is *$\lambda$-concentrated on `Q ⊆ Y`* if every open `U ⊇ Q` has `#(Y \ U) < lam`. -/
def IsLambdaConcentratedOn (lam : Cardinal.{u}) {X : Type u} [TopologicalSpace X]
    (Y Q : Set X) : Prop :=
  Q ⊆ Y ∧ ∀ U : Set X, IsOpen U → Q ⊆ U → #(Y \ U : Set X) < lam

lemma isLambdaConcentratedOn_def (lam : Cardinal.{u}) {X : Type u} [TopologicalSpace X]
    (Y Q : Set X) : IsLambdaConcentratedOn lam Y Q =
      (Q ⊆ Y ∧ ∀ U : Set X, IsOpen U → Q ⊆ U → #(Y \ U : Set X) < lam) := rfl

@[simp, grind =] theorem isLambdaConcentratedOn_iff {lam : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] {Y Q : Set X} : IsLambdaConcentratedOn lam Y Q ↔
      Q ⊆ Y ∧ ∀ U : Set X, IsOpen U → Q ⊆ U → #(Y \ U : Set X) < lam := Iff.rfl

/-- Upward cardinal monotonicity of `IsLambdaConcentratedOn`. -/
theorem IsLambdaConcentratedOn.mono_card {lam lam' : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] {Y Q : Set X} (h : IsLambdaConcentratedOn lam Y Q) (hle : lam ≤ lam') :
    IsLambdaConcentratedOn lam' Y Q := ⟨h.1, fun U hU hQU ↦ (h.2 U hU hQU).trans_le hle⟩

/-- Subset monotonicity of `IsLambdaConcentratedOn` for `Q ⊆ Y ⊆ Y'`. -/
theorem IsLambdaConcentratedOn.of_subset {lam : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    {Y Y' Q : Set X} (h : IsLambdaConcentratedOn lam Y' Q) (hQY : Q ⊆ Y) (hYY' : Y ⊆ Y') :
    IsLambdaConcentratedOn lam Y Q := ⟨hQY, fun U hU hQU ↦
  (Cardinal.mk_le_mk_of_subset (Set.sdiff_subset_sdiff_left hYY')).trans_lt (h.2 U hU hQU)⟩

/-- `non(P)`: the least cardinality of a subspace `S : Set (KappaPowerset κ)` failing `P`. -/
noncomputable def nonKappaProp (κ : Cardinal.{u})
    (P : Set (KappaPowerset κ) → Prop) : Cardinal.{u} :=
  sInf {μ : Cardinal.{u} | ∃ S : Set (KappaPowerset κ), #S = μ ∧ ¬ P S}

lemma nonKappaProp_def (κ : Cardinal.{u}) (P : Set (KappaPowerset κ) → Prop) :
    nonKappaProp κ P = sInf {μ : Cardinal.{u} | ∃ S : Set (KappaPowerset κ), #S = μ ∧ ¬ P S} := rfl

/-- Every subspace `S : Set (KappaPowerset κ)` failing `P` has cardinality `≥ nonKappaProp κ P`. -/
theorem nonKappaProp_le_of_not {κ : Cardinal.{u}}
    (P : Set (KappaPowerset κ) → Prop) {S : Set (KappaPowerset κ)} (hS : ¬ P S) :
    nonKappaProp κ P ≤ #S := csInf_le' ⟨S, rfl, hS⟩

/-- Every subspace `S : Set (KappaPowerset κ)` of cardinality `< nonKappaProp κ P` satisfies `P`. -/
theorem forall_of_mk_lt_nonKappaProp {κ : Cardinal.{u}}
    (P : Set (KappaPowerset κ) → Prop) {S : Set (KappaPowerset κ)}
    (hS : #S < nonKappaProp κ P) : P S := by
  by_contra hnot; exact hS.not_ge (nonKappaProp_le_of_not P hnot)

/-- Whenever some subspace of `KappaPowerset κ` fails `P`, there exists a witnessing subspace of
cardinality equal to `nonKappaProp κ P`. -/
theorem exists_mk_eq_nonKappaProp_of_exists_not {κ : Cardinal.{u}}
    (P : Set (KappaPowerset κ) → Prop) (hex : ∃ S : Set (KappaPowerset κ), ¬ P S) :
    ∃ S : Set (KappaPowerset κ), #S = nonKappaProp κ P ∧ ¬ P S :=
  let ⟨S₀, hS₀⟩ := hex
  csInf_mem (s := {μ : Cardinal.{u} | ∃ S : Set (KappaPowerset κ), #S = μ ∧ ¬ P S})
    ⟨#S₀, S₀, rfl, hS₀⟩

end SelectionPrinciples

section HierarchyAndPreservation

/-- For regular `κ`, every $K_\kappa$-space is $\kappa$-Hurewicz. -/
theorem IsKKappaSpace.isKappaHurewicz {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {X : Type u} [TopologicalSpace X] (hX : IsKKappaSpace κ X) : IsKappaHurewicz κ X := by
  classical
  rcases hX with ⟨ι, K, hι, hK, hcov⟩; intro 𝒰 h𝒰
  rcases isEmpty_or_nonempty ι with hιe | ⟨_⟩
  · have hXe : IsEmpty X := ⟨fun x ↦
      let ⟨i, _⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x); hιe.false i⟩
    have hα : Nonempty κ.ord.ToType :=
      Cardinal.mk_ne_zero_iff.mp (by rw [Cardinal.mk_ord_toType]; exact hκ.ne_zero)
    exact ⟨fun _ ↦ ∅, fun _ ↦ ⟨Set.empty_subset _, by simpa using hκ.pos⟩,
      Or.inr ⟨hα.some, by ext x; exact hXe.elim x⟩⟩
  · obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (by rwa [Cardinal.mk_ord_toType] : #ι ≤ #κ.ord.ToType)
    let φ : κ.ord.ToType → ι := Function.invFun e
    have hφ_surj : Function.Surjective φ :=
      fun i ↦ ⟨e i, Function.leftInverse_invFun e.injective i⟩
    let L : κ.ord.ToType → Set X := fun α ↦ ⋃ β ≤ α, K (φ β)
    have hL_comp : ∀ α : κ.ord.ToType, IsKappaCompact κ (L α) := fun α ↦ by
      have hIic : #(Set.Iic α) < κ := by
        rw [show Set.Iic α = insert α (Set.Iio α) by ext β; simp [le_iff_lt_or_eq, or_comm]]
        exact Cardinal.mk_insert_le.trans_lt (Cardinal.add_lt_of_lt hκ.aleph0_le
          ((Cardinal.mk_Iio_lt α (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
            (Cardinal.mk_ord_toType κ)) (Cardinal.one_lt_aleph0.trans_le hκ.aleph0_le))
      rw [show L α = ⋃ β : Set.Iic α, K (φ β.val) by ext x; simp [L]]
      exact IsKappaCompact.iUnion_of_card_lt hκ hIic fun β ↦ hK (φ β.val)
    choose 𝒱 h𝒱sub h𝒱card h𝒱cov using fun α : κ.ord.ToType ↦
      isKappaCompact_subtype_iff.mp (hL_comp α) (𝒰 α) (h𝒰 α).1
        ((h𝒰 α).2.symm ▸ Set.subset_univ _)
    let g : κ.ord.ToType → Set X := fun α ↦ ⋃₀ 𝒱 α
    have hx_ge : ∀ x : X, ∃ α₀ : κ.ord.ToType, ∀ α, α₀ ≤ α → x ∈ g α := fun x ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
      obtain ⟨α₀, hα₀⟩ := hφ_surj i
      refine ⟨α₀, fun α hα ↦ h𝒱cov α (Set.mem_iUnion₂.mpr ⟨α₀, hα, ?_⟩)⟩
      rw [hα₀]; exact hi
    refine ⟨𝒱, fun α ↦ ⟨h𝒱sub α, h𝒱card α⟩, ?_⟩
    by_cases hcard : #(Set.range g) = κ
    · refine Or.inl ⟨fun _ ⟨α, hα⟩ ↦ hα ▸ isOpen_sUnion fun U hU ↦ (h𝒰 α).1 U (h𝒱sub α hU),
        hcard, fun x ↦ ?_⟩
      obtain ⟨α₀, hα₀⟩ := hx_ge x
      refine (Cardinal.mk_le_mk_of_subset (t := g '' Set.Iio α₀) ?_).trans_lt
        (Cardinal.mk_image_le.trans_lt ((Cardinal.mk_Iio_lt α₀
          (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
            (Cardinal.mk_ord_toType κ)))
      rintro U ⟨⟨α, rfl⟩, hxU⟩
      refine ⟨α, ?_, rfl⟩
      by_contra hle
      exact hxU (hα₀ α (not_lt.mp hle))
    · refine Or.inr ?_
      have hW_cof : #(Set.range g) < Order.cof κ.ord.ToType := by
        rw [Ordinal.cof_toType, hκ.cof_ord]
        have hle : #(Set.range g) ≤ κ :=
          Cardinal.mk_range_le.trans_eq (Cardinal.mk_ord_toType κ)
        exact lt_of_le_of_ne hle hcard
      obtain ⟨W₀, hW₀⟩ :=
        isCofinal_of_isCofinal_iUnion (s := fun W : Set.range g ↦ {α | g α = W.val})
          (by rw [show (⋃ W : Set.range g, {α | g α = W.val}) = Set.univ by
                ext α; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
                exact ⟨⟨g α, α, rfl⟩, rfl⟩]
              exact IsCofinal.univ) hW_cof
      obtain ⟨α, hα⟩ := W₀.property; refine ⟨α, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
      obtain ⟨α₀, hα₀⟩ := hx_ge x; obtain ⟨β, hβg, hα₀β⟩ := hW₀ α₀
      have hmem := hα₀ β hα₀β; rwa [hβg, ← hα] at hmem

/-- For regular `κ`, every $\kappa$-compact space is $\kappa$-Hurewicz. -/
theorem IsKappaCompact.isKappaHurewicz {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {X : Type u} [TopologicalSpace X] (hX : IsKappaCompact κ X) : IsKappaHurewicz κ X :=
  hX.isKKappaSpace.isKappaHurewicz hκ

/-- Every $\kappa$-Hurewicz space is $\kappa$-Menger. -/
theorem IsKappaHurewicz.isKappaMenger {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    (hX : IsKappaHurewicz κ X) : IsKappaMenger κ X := by
  intro 𝒰 h𝒰; obtain ⟨𝒱, h𝒱, hres⟩ := hX 𝒰 h𝒰
  refine ⟨𝒱, h𝒱, fun W hW ↦ let ⟨α, hα⟩ := Set.mem_iUnion.mp hW; (h𝒰 α).1 W ((h𝒱 α).1 hα),
    Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  rcases hres with hgam | ⟨α, hα⟩
  · have hne : {U ∈ Set.range (fun α ↦ ⋃₀ 𝒱 α) | x ∈ U}.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have heq : {U ∈ Set.range (fun α ↦ ⋃₀ 𝒱 α) | x ∉ U} = Set.range (fun α ↦ ⋃₀ 𝒱 α) := by
        ext U; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
        exact fun hU hm ↦ Set.eq_empty_iff_forall_notMem.mp hempty U ⟨hU, hm⟩
      have hlt := hgam.2.2 x; rw [heq, hgam.2.1] at hlt; exact hlt.false
    obtain ⟨_, ⟨α, rfl⟩, hxU⟩ := hne; obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp hxU
    exact Set.mem_sUnion.mpr ⟨W, Set.mem_iUnion.mpr ⟨α, hW⟩, hxW⟩
  · obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp (hα.symm ▸ Set.mem_univ x)
    exact Set.mem_sUnion.mpr ⟨W, Set.mem_iUnion.mpr ⟨α, hW⟩, hxW⟩

/-- For regular `κ`, every $\kappa$-Menger space is $\kappa$-Lindelöf. -/
theorem IsKappaMenger.isKappaLindelof {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {X : Type u} [TopologicalSpace X] (hX : IsKappaMenger κ X) : IsKappaLindelof κ X := by
  intro 𝒰 hUo hcov; obtain ⟨𝒱, h𝒱, hUcov⟩ := hX (fun _ ↦ 𝒰) fun _ ↦ ⟨hUo, hcov⟩
  refine ⟨⋃ α, 𝒱 α, Set.iUnion_subset fun α ↦ (h𝒱 α).1, ?_, hUcov.2⟩
  calc #(⋃ α, 𝒱 α) ≤ Cardinal.sum (fun α ↦ #(𝒱 α)) := Cardinal.mk_iUnion_le_sum_mk
    _ ≤ #κ.ord.ToType * ⨆ α, #(𝒱 α) := Cardinal.sum_le_mk_mul_iSup _
    _ ≤ κ * κ := by
        rw [Cardinal.mk_ord_toType]; exact mul_le_mul' le_rfl (ciSup_le' fun α ↦ (h𝒱 α).2.le)
    _ = κ := Cardinal.mul_eq_self hκ.aleph0_le

private lemma mk_sep_notMem_preimage_eq {X Y : Type u} {f : X → Y}
    (hinj : Function.Injective (fun U : Set Y ↦ f ⁻¹' U)) (𝒜 : Set (Set Y)) (x : X) :
    #{U ∈ 𝒜 | f x ∉ U} = #{V ∈ (fun U ↦ f ⁻¹' U) '' 𝒜 | x ∉ V} := by
  have heq : {V ∈ (fun U ↦ f ⁻¹' U) '' 𝒜 | x ∉ V} = (fun U ↦ f ⁻¹' U) '' {U ∈ 𝒜 | f x ∉ U} := by
    ext V; simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun ⟨⟨U, hU, hEq⟩, hxV⟩ ↦ ⟨U, ⟨hU, fun h ↦ hxV (hEq ▸ h)⟩, hEq⟩, ?_⟩
    rintro ⟨U, ⟨hU, hxU⟩, rfl⟩
    exact ⟨⟨U, hU, rfl⟩, hxU⟩
  rw [heq, Cardinal.mk_image_eq_of_injOn _ _ hinj.injOn]

private lemma preimage_mem_gammaKappaCovers {κ : Cardinal.{u}} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    (hsurj : Function.Surjective f) {𝒰 : Set (Set Y)} (h𝒰 : 𝒰 ∈ gammaKappaCovers κ Y) :
    ((fun U ↦ f ⁻¹' U) '' 𝒰) ∈ gammaKappaCovers κ X := by
  have hinj := hsurj.preimage_injective
  refine ⟨fun _ ⟨U, hU, hEq⟩ ↦ hEq ▸ (h𝒰.1 U hU).preimage hf,
    by rw [Cardinal.mk_image_eq_of_injOn _ _ hinj.injOn, h𝒰.2.1], fun x ↦ ?_⟩
  rw [← mk_sep_notMem_preimage_eq hinj]; exact h𝒰.2.2 (f x)

private lemma choose_preimage_small {κ : Cardinal.{u}} {X Y : Type u} {f : X → Y}
    {𝒰 : κ.ord.ToType → Set (Set Y)} {𝒱' : κ.ord.ToType → Set (Set X)}
    (h𝒱' : ∀ α, 𝒱' α ⊆ (fun U ↦ f ⁻¹' U) '' 𝒰 α ∧ #(𝒱' α) < κ) :
    ∃ 𝒱 : κ.ord.ToType → Set (Set Y),
      (∀ α, 𝒱 α ⊆ 𝒰 α ∧ #(𝒱 α) < κ) ∧ (∀ α, f ⁻¹' (⋃₀ 𝒱 α) = ⋃₀ 𝒱' α) := by
  classical
  choose g hgU hgeq using fun α (V : 𝒱' α) ↦ (h𝒱' α).1 V.property
  refine ⟨fun α ↦ Set.range (g α),
    fun α ↦ ⟨Set.range_subset_iff.mpr (hgU α), Cardinal.mk_range_le.trans_lt (h𝒱' α).2⟩,
    fun α ↦ ?_⟩
  ext x; simp only [Set.mem_preimage, Set.mem_sUnion, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨V, rfl⟩, hx⟩
    have hsub : f ⁻¹' g α V = V.val := hgeq α V
    exact ⟨V.val, V.property, hsub ▸ hx⟩
  · rintro ⟨V, hV, hxV⟩
    have hsub : f ⁻¹' g α ⟨V, hV⟩ = V := hgeq α ⟨V, hV⟩
    exact ⟨g α ⟨V, hV⟩, ⟨⟨V, hV⟩, rfl⟩,
      Set.mem_preimage.mp (Eq.mp (congrArg (Membership.mem · x) hsub.symm) hxV)⟩

/-- Continuous surjective images of $\kappa$-Menger spaces are $\kappa$-Menger. -/
theorem IsKappaMenger.of_continuous_surjective {κ : Cardinal.{u}} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : IsKappaMenger κ X) {f : X → Y}
    (hf : Continuous f) (hsurj : Function.Surjective f) : IsKappaMenger κ Y := by
  intro 𝒰 h𝒰
  obtain ⟨𝒱', h𝒱', hcov'⟩ := hX (fun α ↦ (fun U ↦ f ⁻¹' U) '' 𝒰 α)
    fun α ↦ (h𝒰 α).preimage hf
  obtain ⟨𝒱, h𝒱, hpre⟩ := choose_preimage_small h𝒱'
  refine ⟨𝒱, h𝒱, fun W hW ↦ let ⟨α, hWα⟩ := Set.mem_iUnion.mp hW; (h𝒰 α).1 W ((h𝒱 α).1 hWα),
    Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp (hcov'.2.symm ▸ Set.mem_univ x)
  obtain ⟨α, hVα⟩ := Set.mem_iUnion.mp hV
  have hmem : x ∈ ⋃₀ 𝒱' α := Set.mem_sUnion.mpr ⟨V, hVα, hxV⟩
  rw [← hpre α] at hmem
  obtain ⟨W, hW, hfxW⟩ := Set.mem_sUnion.mp hmem
  exact Set.mem_sUnion.mpr ⟨W, Set.mem_iUnion.mpr ⟨α, hW⟩, hfxW⟩

/-- Continuous images of $\kappa$-Menger spaces are $\kappa$-Menger. -/
theorem IsKappaMenger.image {κ : Cardinal.{u}} {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsKappaMenger κ X) {f : X → Y} (hf : Continuous f) :
    IsKappaMenger κ (Set.range f) :=
  hX.of_continuous_surjective (hf.subtype_mk Set.mem_range_self) Set.rangeFactorization_surjective

/-- Continuous surjective images of $\kappa$-Hurewicz spaces are $\kappa$-Hurewicz. -/
theorem IsKappaHurewicz.of_continuous_surjective {κ : Cardinal.{u}} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : IsKappaHurewicz κ X) {f : X → Y}
    (hf : Continuous f) (hsurj : Function.Surjective f) : IsKappaHurewicz κ Y := by
  intro 𝒰 h𝒰
  obtain ⟨𝒱', h𝒱', hres⟩ := hX (fun α ↦ (fun U ↦ f ⁻¹' U) '' 𝒰 α)
    fun α ↦ (h𝒰 α).preimage hf
  obtain ⟨𝒱, h𝒱, hpre⟩ := choose_preimage_small h𝒱'
  refine ⟨𝒱, h𝒱, ?_⟩
  rcases hres with hgam | ⟨α, hα⟩
  · left; have hinj := hsurj.preimage_injective
    have himg : (fun U ↦ f ⁻¹' U) '' Set.range (fun α ↦ ⋃₀ 𝒱 α) =
        Set.range (fun α ↦ ⋃₀ 𝒱' α) := by
      ext V; simp only [Set.mem_image, Set.mem_range]
      exact ⟨fun ⟨_, ⟨α, rfl⟩, hEq⟩ ↦ ⟨α, hEq ▸ (hpre α).symm⟩,
        fun ⟨α, hEq⟩ ↦ ⟨⋃₀ 𝒱 α, ⟨α, rfl⟩, hEq ▸ hpre α⟩⟩
    refine ⟨fun _ ⟨α, hEq⟩ ↦ hEq ▸ isOpen_sUnion fun W hW ↦ (h𝒰 α).1 W ((h𝒱 α).1 hW),
      by rw [← Cardinal.mk_image_eq_of_injOn _ _ hinj.injOn, himg]; exact hgam.2.1, fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hsurj y; rw [mk_sep_notMem_preimage_eq hinj, himg]; exact hgam.2.2 x
  · exact Or.inr ⟨α, Set.eq_univ_iff_forall.mpr fun y ↦
      let ⟨x, hx⟩ := hsurj y; hx ▸ (show x ∈ f ⁻¹' ⋃₀ 𝒱 α by rw [hpre α, hα]; trivial)⟩

/-- Continuous images of $\kappa$-Hurewicz spaces are $\kappa$-Hurewicz. -/
theorem IsKappaHurewicz.image {κ : Cardinal.{u}} {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsKappaHurewicz κ X) {f : X → Y} (hf : Continuous f) :
    IsKappaHurewicz κ (Set.range f) :=
  hX.of_continuous_surjective (hf.subtype_mk Set.mem_range_self) Set.rangeFactorization_surjective

/-- Continuous surjective images of $\gamma_\kappa$-spaces are $\gamma_\kappa$-spaces. -/
theorem IsGammaKappaSpace.of_continuous_surjective {κ : Cardinal.{u}} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : IsGammaKappaSpace κ X) {f : X → Y}
    (hf : Continuous f) (hsurj : Function.Surjective f) : IsGammaKappaSpace κ Y := by
  intro 𝒰 h𝒰; have hinj := hsurj.preimage_injective
  obtain ⟨𝒱', h𝒱'sub, h𝒱'gam⟩ := hX ((fun U ↦ f ⁻¹' U) '' 𝒰)
    ⟨fun _ ⟨U, hU, hEq⟩ ↦ hEq ▸ (h𝒰.1 U hU).preimage hf,
      fun ⟨U, hU, heq⟩ ↦ h𝒰.2.1 (hinj (heq.trans Set.preimage_univ.symm) ▸ hU),
      fun F hF ↦ let ⟨U, hU, hsub⟩ := h𝒰.2.2 (f '' F) (Cardinal.mk_image_le.trans_lt hF)
        ⟨f ⁻¹' U, ⟨U, hU, rfl⟩, Set.image_subset_iff.mp hsub⟩⟩
  let 𝒱 : Set (Set Y) := {U ∈ 𝒰 | f ⁻¹' U ∈ 𝒱'}
  have h𝒱_img : (fun U ↦ f ⁻¹' U) '' 𝒱 = 𝒱' := by
    ext V; refine ⟨fun ⟨_, hU, hEq⟩ ↦ hEq ▸ hU.2, fun hV ↦ ?_⟩
    rcases h𝒱'sub hV with ⟨U, hU, rfl⟩
    exact ⟨U, ⟨hU, hV⟩, rfl⟩
  refine ⟨𝒱, Set.sep_subset _ _, fun U hU ↦ h𝒰.1 U hU.1,
    by rw [← Cardinal.mk_image_eq_of_injOn _ _ hinj.injOn, h𝒱_img]; exact h𝒱'gam.2.1, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y; rw [mk_sep_notMem_preimage_eq hinj, h𝒱_img]; exact h𝒱'gam.2.2 x

/-- Continuous images of $\gamma_\kappa$-spaces are $\gamma_\kappa$-spaces. -/
theorem IsGammaKappaSpace.image {κ : Cardinal.{u}} {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsGammaKappaSpace κ X) {f : X → Y} (hf : Continuous f) :
    IsGammaKappaSpace κ (Set.range f) :=
  hX.of_continuous_surjective (hf.subtype_mk Set.mem_range_self) Set.rangeFactorization_surjective

/-- Continuous surjective images preserve `HasKappaSingleSelection κ (gammaKappaCovers κ _) _`. -/
theorem HasKappaSingleSelection.gammaKappaCovers_of_continuous_surjective {κ : Cardinal.{u}}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : HasKappaSingleSelection κ (gammaKappaCovers κ X) (gammaKappaCovers κ X))
    {f : X → Y} (hf : Continuous f) (hsurj : Function.Surjective f) :
    HasKappaSingleSelection κ (gammaKappaCovers κ Y) (gammaKappaCovers κ Y) := by
  classical
  have hinj := hsurj.preimage_injective; intro 𝒰 h𝒰
  obtain ⟨u', hu'mem, hu'gam⟩ := hX (fun α ↦ (fun U ↦ f ⁻¹' U) '' 𝒰 α)
    fun α ↦ preimage_mem_gammaKappaCovers hf hsurj (h𝒰 α)
  choose u hu_mem hu_eq using fun α ↦ hu'mem α
  have himg : (fun U ↦ f ⁻¹' U) '' Set.range u = Set.range u' := by
    ext V; simp only [Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨_, ⟨α, rfl⟩, hEq⟩ ↦ ⟨α, hEq ▸ (hu_eq α).symm⟩,
      fun ⟨α, hEq⟩ ↦ ⟨u α, ⟨α, rfl⟩, hEq ▸ hu_eq α⟩⟩
  refine ⟨u, hu_mem, fun _ ⟨α, hEq⟩ ↦ hEq ▸ (h𝒰 α).1 _ (hu_mem α),
    by rw [← Cardinal.mk_image_eq_of_injOn _ _ hinj.injOn, himg]; exact hu'gam.2.1, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y; rw [mk_sep_notMem_preimage_eq hinj, himg]; exact hu'gam.2.2 x

end HierarchyAndPreservation

end Topology

namespace Homeomorph

/-- Homeomorphism invariance of `Topology.IsKappaMenger`. -/
theorem isKappaMenger_iff {κ : Cardinal.{u}} {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Topology.IsKappaMenger κ X ↔ Topology.IsKappaMenger κ Y :=
  ⟨fun h ↦ h.of_continuous_surjective e.continuous e.surjective,
    fun h ↦ h.of_continuous_surjective e.symm.continuous e.symm.surjective⟩

/-- Homeomorphism invariance of `Topology.IsKappaHurewicz`. -/
theorem isKappaHurewicz_iff {κ : Cardinal.{u}} {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Topology.IsKappaHurewicz κ X ↔ Topology.IsKappaHurewicz κ Y :=
  ⟨fun h ↦ h.of_continuous_surjective e.continuous e.surjective,
    fun h ↦ h.of_continuous_surjective e.symm.continuous e.symm.surjective⟩

/-- Homeomorphism invariance of `Topology.IsGammaKappaSpace`. -/
theorem isGammaKappaSpace_iff {κ : Cardinal.{u}} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Topology.IsGammaKappaSpace κ X ↔ Topology.IsGammaKappaSpace κ Y :=
  ⟨fun h ↦ h.of_continuous_surjective e.continuous e.surjective,
    fun h ↦ h.of_continuous_surjective e.symm.continuous e.symm.surjective⟩

/-- Homeomorphism invariance of
`Topology.HasKappaSingleSelection κ (Topology.gammaKappaCovers κ _) _`. -/
theorem hasKappaSingleSelection_gammaKappaCovers_iff {κ : Cardinal.{u}}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Topology.HasKappaSingleSelection κ (Topology.gammaKappaCovers κ X)
        (Topology.gammaKappaCovers κ X) ↔
      Topology.HasKappaSingleSelection κ (Topology.gammaKappaCovers κ Y)
        (Topology.gammaKappaCovers κ Y) :=
  ⟨fun h ↦ h.gammaKappaCovers_of_continuous_surjective e.continuous e.surjective,
    fun h ↦ h.gammaKappaCovers_of_continuous_surjective e.symm.continuous e.symm.surjective⟩

end Homeomorph

namespace Topology

section LindelofRestrictedEquivalences

private lemma exists_subcover_ofCard_of_no_small {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] (hL : IsKappaLindelof κ X) {𝒰 : κ.ord.ToType → Set (Set X)}
    (h𝒰 : ∀ α, (𝒰 α).IsOpenCover) (hno : ∀ α, ¬ ∃ 𝒱₀ ⊆ 𝒰 α, #𝒱₀ < κ ∧ ⋃₀ 𝒱₀ = Set.univ) :
    ∃ 𝒰' : κ.ord.ToType → Set (Set X), ∀ α, 𝒰' α ⊆ 𝒰 α ∧ 𝒰' α ∈ openCoversOfCard κ X := by
  classical
  choose 𝒰' h𝒰'sub h𝒰'le h𝒰'cov using fun α ↦ hL (𝒰 α) (h𝒰 α).1 (h𝒰 α).2
  refine ⟨𝒰', fun α ↦ ⟨h𝒰'sub α, ⟨fun U hU ↦ (h𝒰 α).1 U (h𝒰'sub α hU), h𝒰'cov α⟩,
    le_antisymm (h𝒰'le α) ?_⟩⟩
  by_contra! hlt; exact hno α ⟨𝒰' α, h𝒰'sub α, hlt, h𝒰'cov α⟩

/-- In a $\kappa$-Lindelöf space `X`, `IsKappaHurewicz κ X` is equivalent to
`HasKappaUnionSmallSelection κ (openCoversOfCard κ X) (gammaKappaCovers κ X)`. -/
theorem IsKappaLindelof.isKappaHurewicz_iff {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    (hL : IsKappaLindelof κ X) : IsKappaHurewicz κ X ↔
      HasKappaUnionSmallSelection κ (openCoversOfCard κ X) (gammaKappaCovers κ X) := by
  classical
  refine ⟨fun h ↦ h.mono (fun _ hU ↦ hU.1) Set.Subset.rfl, fun h 𝒰 h𝒰 ↦ ?_⟩
  by_cases hex : ∃ α₀ : κ.ord.ToType, ∃ 𝒱₀ ⊆ 𝒰 α₀, #𝒱₀ < κ ∧ ⋃₀ 𝒱₀ = Set.univ
  · obtain ⟨α₀, 𝒱₀, h𝒱₀sub, h𝒱₀card, h𝒱₀cov⟩ := hex
    have hpos : 0 < κ := bot_le.trans_lt h𝒱₀card
    refine ⟨fun α ↦ if α = α₀ then 𝒱₀ else ∅, fun α ↦ ?_, Or.inr ⟨α₀, by simp [h𝒱₀cov]⟩⟩
    dsimp only; split_ifs with hα; · subst hα; exact ⟨h𝒱₀sub, h𝒱₀card⟩
    · exact ⟨Set.empty_subset _, by simpa⟩
  · obtain ⟨𝒰', h𝒰'⟩ := exists_subcover_ofCard_of_no_small hL h𝒰 fun α hα ↦ hex ⟨α, hα⟩
    obtain ⟨𝒱, h𝒱, hres⟩ := h 𝒰' fun α ↦ (h𝒰' α).2
    exact ⟨𝒱, fun α ↦ ⟨(h𝒱 α).1.trans (h𝒰' α).1, (h𝒱 α).2⟩, hres⟩

/-- In a $\kappa$-Lindelöf space `X`, `IsKappaMenger κ X` is equivalent to
`HasKappaSmallSelection κ (openCoversOfCard κ X) {𝒰 : Set (Set X) | 𝒰.IsOpenCover}`. -/
theorem IsKappaLindelof.isKappaMenger_iff {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    (hL : IsKappaLindelof κ X) :
    IsKappaMenger κ X ↔
      HasKappaSmallSelection κ (openCoversOfCard κ X) {𝒰 : Set (Set X) | 𝒰.IsOpenCover} := by
  classical
  refine ⟨fun h ↦ h.mono (fun _ hU ↦ hU.1) Set.Subset.rfl, fun h 𝒰 h𝒰 ↦ ?_⟩
  by_cases hex : ∃ α₀ : κ.ord.ToType, ∃ 𝒱₀ ⊆ 𝒰 α₀, #𝒱₀ < κ ∧ ⋃₀ 𝒱₀ = Set.univ
  · obtain ⟨α₀, 𝒱₀, h𝒱₀sub, h𝒱₀card, h𝒱₀cov⟩ := hex
    have hpos : 0 < κ := bot_le.trans_lt h𝒱₀card
    refine ⟨fun α ↦ if α = α₀ then 𝒱₀ else ∅, fun α ↦ ?_, fun U hU ↦ ?_,
      Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · dsimp only; split_ifs with hα; · subst hα; exact ⟨h𝒱₀sub, h𝒱₀card⟩
      · exact ⟨Set.empty_subset _, by simpa⟩
    · obtain ⟨α, hα⟩ := Set.mem_iUnion.mp hU
      by_cases h_eq : α = α₀
      · subst h_eq; simp only [↓reduceIte] at hα; exact (h𝒰 α).1 U (h𝒱₀sub hα)
      · simp only [h_eq, ↓reduceIte, Set.mem_empty_iff_false] at hα
    · obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp (h𝒱₀cov.symm ▸ Set.mem_univ x)
      exact Set.mem_sUnion.mpr ⟨U, Set.mem_iUnion.mpr ⟨α₀, by simpa using hU⟩, hxU⟩
  · obtain ⟨𝒰', h𝒰'⟩ := exists_subcover_ofCard_of_no_small hL h𝒰 fun α hα ↦ hex ⟨α, hα⟩
    obtain ⟨𝒱, h𝒱, hcov⟩ := h 𝒰' fun α ↦ (h𝒰' α).2
    exact ⟨𝒱, fun α ↦ ⟨(h𝒱 α).1.trans (h𝒰' α).1, (h𝒱 α).2⟩, hcov⟩

end LindelofRestrictedEquivalences

end Topology
