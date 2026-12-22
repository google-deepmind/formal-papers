module

public import Mathlib.Order.Concept
public import Mathlib.Order.PrimeIdeal

/-!
# Canonical Extensions: Carrier, Lattice Structure, and Canonical Embedding

This module defines the canonical extension `Order.CanonicalExtension A` of an arbitrary
preordered set `A` as the Galois concept lattice of the filter–ideal polarity
`Order.canonicalPolarity A`, equips it with its `CompleteLattice` structure, develops the
canonical filter-generated closed elements (`closedOfFilter`), ideal-generated open elements
(`openOfIdeal`), and canonical embedding (`toCE`, `emb`, `boundedLatticeHom`), and proves the
basic representation formulas (`closedOfFilter_eq_iInf`, `openOfIdeal_eq_iSup`,
`eq_sSup_closedOfFilter`, `eq_sInf_openOfIdeal`).

## Main declarations

- `Order.canonicalPolarity`, `Order.canonicalPolarity_def`, `Order.canonicalPolarity_iff`,
  `Order.canonicalPolarity_iff_exists_le`: the filter–ideal intersection polarity on a preorder `A`.
- `Order.CanonicalExtension`, `Order.CanonicalExtension.instCompleteLattice`,
  `Order.CanonicalExtension.extent`, `Order.CanonicalExtension.intent`,
  `Order.CanonicalExtension.orderIsoConcept`: the concept-lattice realization of `A^δ` and its
  complete lattice API.
- `Order.CanonicalExtension.closedOfFilter`, `Order.CanonicalExtension.openOfIdeal`,
  `Order.CanonicalExtension.toCE`, `Order.CanonicalExtension.emb`,
  `Order.CanonicalExtension.boundedLatticeHom`: canonical closed filter elements, open ideal
  elements, order embedding of a partial order, and bounded lattice homomorphism laws.

## References

* Andrea De Domenico, Ali Farjami, Krishna Manoorkar, Alessandra Palmigiano, Mattia Panettiere,
  et al., *Obligations and permissions, algebraically*, arXiv:2403.03148 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

universe u

open Set

namespace Order

/-! ### Polarity and concept-lattice carrier -/

section Polarity

/-- The filter–ideal polarity `(F ∩ I).Nonempty` between filters `F` and ideals `I` of a
preorder `A`. -/
def canonicalPolarity (A : Type u) [Preorder A] (F : Order.PFilter A) (I : Order.Ideal A) : Prop :=
  ((F : Set A) ∩ (I : Set A)).Nonempty

/-- Definitional unfolding of `Order.canonicalPolarity`. -/
theorem canonicalPolarity_def (A : Type u) [Preorder A] (F : Order.PFilter A) (I : Order.Ideal A) :
    canonicalPolarity A F I = ((F : Set A) ∩ (I : Set A)).Nonempty := rfl

@[simp, grind =]
theorem canonicalPolarity_iff (A : Type u) [Preorder A] {F : Order.PFilter A} {I : Order.Ideal A} :
    canonicalPolarity A F I ↔ ((F : Set A) ∩ (I : Set A)).Nonempty := Iff.rfl

/-- `Order.canonicalPolarity A F I` holds iff some element of `F` lies below some element of `I`.
-/
theorem canonicalPolarity_iff_exists_le {A : Type u} [Preorder A] {F : Order.PFilter A}
    {I : Order.Ideal A} :
    canonicalPolarity A F I ↔ ∃ a ∈ F, ∃ b ∈ I, a ≤ b :=
  ⟨fun ⟨c, hcF, hcI⟩ ↦ ⟨c, hcF, c, hcI, le_rfl⟩,
    fun ⟨_, haF, b, hbI, hab⟩ ↦ ⟨b, F.mem_of_le hab haF, hbI⟩⟩

end Polarity

/-- The canonical extension of a preorder (in particular, a partial order or lattice) `A`,
realized as the formal concept lattice of filters and ideals of `A`. -/
structure CanonicalExtension (A : Type u) [Preorder A] where
  /-- Underlying formal concept in the filter–ideal polarity context. -/
  toConcept : Concept (Order.PFilter A) (Order.Ideal A) (canonicalPolarity A)

namespace CanonicalExtension

section CompleteLatticeInst

/-- Extensionality for `Order.CanonicalExtension A`. -/
@[ext]
theorem ext {A : Type u} [Preorder A] {x y : CanonicalExtension A}
    (h : x.toConcept = y.toConcept) : x = y := by
  cases x; cases y; subst h; rfl

/-- Injectivity of `Order.CanonicalExtension.toConcept`. -/
theorem toConcept_injective {A : Type u} [Preorder A] :
    Function.Injective (toConcept : CanonicalExtension A → _) :=
  fun _ _ h ↦ ext h

instance instCompleteLattice (A : Type u) [Preorder A] :
    CompleteLattice (CanonicalExtension A) where
  le x y := x.toConcept ≤ y.toConcept
  lt x y := x.toConcept < y.toConcept
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := ext (le_antisymm h₁ h₂)
  sup x y := ⟨x.toConcept ⊔ y.toConcept⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf x y := ⟨x.toConcept ⊓ y.toConcept⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  sSup s := ⟨sSup (toConcept '' s)⟩
  isLUB_sSup s :=
    ⟨fun _ hx ↦ show _ ≤ sSup (toConcept '' s) from
       le_sSup (Set.mem_image_of_mem toConcept hx),
     fun _ hx ↦ show sSup (toConcept '' s) ≤ _ from
       sSup_le <| by rintro _ ⟨y, hy, rfl⟩; exact hx hy⟩
  sInf s := ⟨sInf (toConcept '' s)⟩
  isGLB_sInf s :=
    ⟨fun _ hx ↦ show sInf (toConcept '' s) ≤ _ from
       sInf_le (Set.mem_image_of_mem toConcept hx),
     fun _ hx ↦ show _ ≤ sInf (toConcept '' s) from
       le_sInf <| by rintro _ ⟨y, hy, rfl⟩; exact hx hy⟩
  top := ⟨⊤⟩
  le_top _ := le_top
  bot := ⟨⊥⟩
  bot_le _ := bot_le

end CompleteLatticeInst

section PreorderAPI

variable {A : Type u} [Preorder A]

/-- Extent (set of filters below `x`) of an element `x : Order.CanonicalExtension A`. -/
def extent (x : CanonicalExtension A) : Set (Order.PFilter A) := x.toConcept.extent

/-- Intent (set of ideals above `x`) of an element `x : Order.CanonicalExtension A`. -/
def intent (x : CanonicalExtension A) : Set (Order.Ideal A) := x.toConcept.intent

/-- Definitional unfolding of `Order.CanonicalExtension.extent`. -/
theorem extent_def (x : CanonicalExtension A) : x.extent = x.toConcept.extent := rfl

/-- Definitional unfolding of `Order.CanonicalExtension.intent`. -/
theorem intent_def (x : CanonicalExtension A) : x.intent = x.toConcept.intent := rfl

@[simp]
theorem lowerPolar_intent (x : CanonicalExtension A) :
    lowerPolar (canonicalPolarity A) x.intent = x.extent :=
  x.toConcept.lowerPolar_intent

@[simp]
theorem upperPolar_extent (x : CanonicalExtension A) :
    upperPolar (canonicalPolarity A) x.extent = x.intent :=
  x.toConcept.upperPolar_extent

/-- Extensionality by extent for `Order.CanonicalExtension A`. -/
theorem ext_extent {x y : CanonicalExtension A} (h : x.extent = y.extent) : x = y :=
  ext (Concept.ext h)

/-- Extensionality by intent for `Order.CanonicalExtension A`. -/
theorem ext_intent {x y : CanonicalExtension A} (h : x.intent = y.intent) : x = y :=
  ext (Concept.ext' h)

@[simp, grind =]
theorem toConcept_le_iff {x y : CanonicalExtension A} :
    x.toConcept ≤ y.toConcept ↔ x ≤ y := Iff.rfl

@[simp, grind =]
theorem extent_subset_iff {x y : CanonicalExtension A} :
    x.extent ⊆ y.extent ↔ x ≤ y := Iff.rfl

@[simp, grind =]
theorem intent_subset_iff {x y : CanonicalExtension A} :
    x.intent ⊆ y.intent ↔ y ≤ x :=
  Concept.intent_subset_intent_iff

@[simp, grind =]
theorem toConcept_inf (x y : CanonicalExtension A) :
    (x ⊓ y).toConcept = x.toConcept ⊓ y.toConcept := rfl

@[simp, grind =]
theorem toConcept_sup (x y : CanonicalExtension A) :
    (x ⊔ y).toConcept = x.toConcept ⊔ y.toConcept := rfl

@[simp, grind =]
theorem toConcept_top : (⊤ : CanonicalExtension A).toConcept = ⊤ := rfl

@[simp, grind =]
theorem toConcept_bot : (⊥ : CanonicalExtension A).toConcept = ⊥ := rfl

@[simp]
theorem toConcept_sSup (s : Set (CanonicalExtension A)) :
    (sSup s).toConcept = sSup (toConcept '' s) := rfl

@[simp]
theorem toConcept_sInf (s : Set (CanonicalExtension A)) :
    (sInf s).toConcept = sInf (toConcept '' s) := rfl

@[simp]
theorem toConcept_iSup {ι : Sort*} (f : ι → CanonicalExtension A) :
    (⨆ i, f i).toConcept = ⨆ i, (f i).toConcept := by
  rw [iSup, iSup, toConcept_sSup, ← Set.range_comp]; rfl

@[simp]
theorem toConcept_iInf {ι : Sort*} (f : ι → CanonicalExtension A) :
    (⨅ i, f i).toConcept = ⨅ i, (f i).toConcept := by
  rw [iInf, iInf, toConcept_sInf, ← Set.range_comp]; rfl

@[simp]
theorem extent_inf (x y : CanonicalExtension A) : (x ⊓ y).extent = x.extent ∩ y.extent := rfl

@[simp]
theorem intent_sup (x y : CanonicalExtension A) : (x ⊔ y).intent = x.intent ∩ y.intent := rfl

@[simp]
theorem extent_sInf (s : Set (CanonicalExtension A)) :
    (sInf s).extent = ⋂ x ∈ s, x.extent := by
  rw [extent_def, toConcept_sInf, Concept.extent_sInf]
  simp only [Set.mem_image, Set.iInter_exists, Set.biInter_and', Set.iInter_iInter_eq_right]
  rfl

@[simp]
theorem intent_sSup (s : Set (CanonicalExtension A)) :
    (sSup s).intent = ⋂ x ∈ s, x.intent := by
  rw [intent_def, toConcept_sSup, Concept.intent_sSup]
  simp only [Set.mem_image, Set.iInter_exists, Set.biInter_and', Set.iInter_iInter_eq_right]
  rfl

@[simp]
theorem extent_iInf {ι : Sort*} (f : ι → CanonicalExtension A) :
    (⨅ i, f i).extent = ⋂ i, (f i).extent := by
  rw [extent_def, toConcept_iInf, Concept.extent_iInf]; rfl

@[simp]
theorem intent_iSup {ι : Sort*} (f : ι → CanonicalExtension A) :
    (⨆ i, f i).intent = ⋂ i, (f i).intent := by
  rw [intent_def, toConcept_iSup, Concept.intent_iSup]; rfl

/-- Canonical order isomorphism between `Order.CanonicalExtension A` and its underlying
`Concept`. -/
def orderIsoConcept :
    CanonicalExtension A ≃o Concept (Order.PFilter A) (Order.Ideal A) (canonicalPolarity A) where
  toFun := toConcept
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Definitional unfolding of `Order.CanonicalExtension.orderIsoConcept`. -/
theorem orderIsoConcept_def (x : CanonicalExtension A) :
    orderIsoConcept x = x.toConcept := rfl

@[simp, grind =]
theorem orderIsoConcept_apply (x : CanonicalExtension A) :
    orderIsoConcept x = x.toConcept := rfl

@[simp, grind =]
theorem orderIsoConcept_symm_apply
    (c : Concept (Order.PFilter A) (Order.Ideal A) (canonicalPolarity A)) :
    orderIsoConcept.symm c = ⟨c⟩ := rfl

/-! ### Closed filter elements, open ideal elements, and canonical embedding -/

/-- Closed element `k_F = ⋀ F` of `Order.CanonicalExtension A` associated with a filter `F`. -/
def closedOfFilter (F : Order.PFilter A) : CanonicalExtension A :=
  ⟨Concept.ofObject (canonicalPolarity A) F⟩

/-- Definitional unfolding of `Order.CanonicalExtension.closedOfFilter`. -/
theorem closedOfFilter_def (F : Order.PFilter A) :
    closedOfFilter F = ⟨Concept.ofObject (canonicalPolarity A) F⟩ := rfl

/-- Open element `o_I = ⋁ I` of `Order.CanonicalExtension A` associated with an ideal `I`. -/
def openOfIdeal (I : Order.Ideal A) : CanonicalExtension A :=
  ⟨Concept.ofAttribute (canonicalPolarity A) I⟩

/-- Definitional unfolding of `Order.CanonicalExtension.openOfIdeal`. -/
theorem openOfIdeal_def (I : Order.Ideal A) :
    openOfIdeal I = ⟨Concept.ofAttribute (canonicalPolarity A) I⟩ := rfl

@[grind =]
theorem closedOfFilter_le_iff {F : Order.PFilter A} {x : CanonicalExtension A} :
    closedOfFilter F ≤ x ↔ F ∈ x.extent := by
  rw [← toConcept_le_iff, closedOfFilter_def, Concept.ofObjects_le_iff,
    Set.singleton_subset_iff, extent_def]

@[grind =]
theorem le_openOfIdeal_iff {x : CanonicalExtension A} {I : Order.Ideal A} :
    x ≤ openOfIdeal I ↔ I ∈ x.intent := by
  rw [← toConcept_le_iff, openOfIdeal_def, Concept.le_ofAttributes_iff,
    Set.singleton_subset_iff, intent_def]

@[simp, grind =]
theorem closedOfFilter_le_openOfIdeal_iff {F : Order.PFilter A} {I : Order.Ideal A} :
    closedOfFilter F ≤ openOfIdeal I ↔ canonicalPolarity A F I :=
  Concept.ofObject_le_ofAttribute_iff

/-- Compactness for filter/ideal pairs: `closedOfFilter F ≤ openOfIdeal I` iff
`∃ a ∈ F, ∃ b ∈ I, a ≤ b`. -/
theorem closedOfFilter_le_openOfIdeal_iff_exists {F : Order.PFilter A} {I : Order.Ideal A} :
    closedOfFilter F ≤ openOfIdeal I ↔ ∃ a ∈ F, ∃ b ∈ I, a ≤ b := by
  rw [closedOfFilter_le_openOfIdeal_iff, canonicalPolarity_iff_exists_le]

@[simp]
theorem extent_closedOfFilter (F : Order.PFilter A) :
    (closedOfFilter F).extent = {G : Order.PFilter A | F ≤ G} := by
  ext G
  rw [← closedOfFilter_le_iff, ← toConcept_le_iff, closedOfFilter_def, closedOfFilter_def,
    ← Concept.intent_subset_intent_iff, Set.mem_ofPred_eq]
  change upperPolar (canonicalPolarity A) {F} ⊆ upperPolar (canonicalPolarity A) {G} ↔ F ≤ G
  refine ⟨fun hsub a haF ↦ ?_, fun hFG I hFI ↦ ?_⟩
  · have hmem : Order.Ideal.principal a ∈ upperPolar (canonicalPolarity A) {F} := by
      rw [mem_upperPolar_singleton, canonicalPolarity_iff]
      exact ⟨a, haF, le_rfl⟩
    have hmemG := hsub hmem
    rw [mem_upperPolar_singleton, canonicalPolarity_iff] at hmemG
    obtain ⟨x, hxG, hxI⟩ := hmemG
    exact G.mem_of_le (Order.Ideal.mem_principal.mp hxI) hxG
  · rw [mem_upperPolar_singleton, canonicalPolarity_iff] at hFI ⊢
    obtain ⟨x, hxF, hxI⟩ := hFI
    exact ⟨x, hFG hxF, hxI⟩

@[simp]
theorem intent_openOfIdeal (I : Order.Ideal A) :
    (openOfIdeal I).intent = {J : Order.Ideal A | I ≤ J} := by
  ext J
  rw [← le_openOfIdeal_iff, ← toConcept_le_iff, openOfIdeal_def, openOfIdeal_def,
    ← Concept.extent_subset_extent_iff, Set.mem_ofPred_eq]
  change lowerPolar (canonicalPolarity A) {I} ⊆ lowerPolar (canonicalPolarity A) {J} ↔ I ≤ J
  refine ⟨fun hsub a haI ↦ ?_, fun hIJ F hFI ↦ ?_⟩
  · have hmem : Order.PFilter.principal a ∈ lowerPolar (canonicalPolarity A) {I} := by
      rw [mem_lowerPolar_singleton, canonicalPolarity_iff]
      exact ⟨a, le_rfl, haI⟩
    have hmemJ := hsub hmem
    rw [mem_lowerPolar_singleton, canonicalPolarity_iff] at hmemJ
    obtain ⟨x, hxF, hxJ⟩ := hmemJ
    exact J.lower (Order.PFilter.mem_principal.mp hxF) hxJ
  · rw [mem_lowerPolar_singleton, canonicalPolarity_iff] at hFI ⊢
    obtain ⟨x, hxF, hxI⟩ := hFI
    exact ⟨x, hxF, hIJ hxI⟩

/-- `Order.CanonicalExtension.closedOfFilter` is antitone in the filter ordering. -/
theorem closedOfFilter_anti : Antitone (closedOfFilter : Order.PFilter A → CanonicalExtension A) :=
  fun _ _ hFG ↦ closedOfFilter_le_iff.mpr (by rw [extent_closedOfFilter]; exact hFG)

@[simp, grind =]
theorem closedOfFilter_le_closedOfFilter_iff {F G : Order.PFilter A} :
    closedOfFilter F ≤ closedOfFilter G ↔ G ≤ F := by
  rw [closedOfFilter_le_iff, extent_closedOfFilter]; rfl

/-- `Order.CanonicalExtension.openOfIdeal` is monotone in the ideal ordering. -/
theorem openOfIdeal_mono : Monotone (openOfIdeal : Order.Ideal A → CanonicalExtension A) :=
  fun _ _ hIJ ↦ le_openOfIdeal_iff.mpr (by rw [intent_openOfIdeal]; exact hIJ)

@[simp, grind =]
theorem openOfIdeal_le_openOfIdeal_iff {I J : Order.Ideal A} :
    openOfIdeal I ≤ openOfIdeal J ↔ I ≤ J := by
  rw [le_openOfIdeal_iff, intent_openOfIdeal]; rfl

/-- Canonical map `A → Order.CanonicalExtension A` sending `a` to the principal concept `(↑a, ↓a)`.
-/
def toCE (a : A) : CanonicalExtension A :=
  closedOfFilter (Order.PFilter.principal a)

/-- Definitional unfolding of `Order.CanonicalExtension.toCE`. -/
theorem toCE_def (a : A) : toCE a = closedOfFilter (Order.PFilter.principal a) := rfl

/-- `Order.CanonicalExtension.toCE a` also equals `openOfIdeal (Order.Ideal.principal a)`. -/
theorem toCE_eq_openOfIdeal (a : A) : toCE a = openOfIdeal (Order.Ideal.principal a) := by
  refine ext_extent ?_
  ext F
  rw [toCE_def, extent_closedOfFilter, Set.mem_ofPred_eq, Order.PFilter.principal_le_iff,
    extent_def, openOfIdeal_def]
  change a ∈ F ↔ F ∈ lowerPolar (canonicalPolarity A) {Order.Ideal.principal a}
  rw [mem_lowerPolar_singleton, canonicalPolarity_iff]
  refine ⟨fun ha ↦ ⟨a, ha, le_rfl⟩, fun ⟨_, hxF, hxI⟩ ↦ F.mem_of_le ?_ hxF⟩
  exact Order.Ideal.mem_principal.mp hxI

@[simp, grind =]
theorem toCE_le_toCE_iff {a b : A} : toCE a ≤ toCE b ↔ a ≤ b := by
  rw [toCE_def, toCE_eq_openOfIdeal, closedOfFilter_le_openOfIdeal_iff]
  refine ⟨fun ⟨_, hx₁, hx₂⟩ ↦ ?_, fun hab ↦ ⟨b, hab, le_rfl⟩⟩
  exact le_trans (Order.PFilter.mem_principal.mp hx₁) (Order.Ideal.mem_principal.mp hx₂)

/-- `Order.CanonicalExtension.toCE` is monotone on any preorder `A`. -/
theorem toCE_mono : Monotone (toCE : A → CanonicalExtension A) :=
  fun _ _ h ↦ toCE_le_toCE_iff.mpr h

@[simp, grind =]
theorem closedOfFilter_le_toCE_iff {F : Order.PFilter A} {a : A} :
    closedOfFilter F ≤ toCE a ↔ a ∈ F := by
  rw [toCE_def, closedOfFilter_le_closedOfFilter_iff, Order.PFilter.principal_le_iff]

@[simp, grind =]
theorem toCE_le_openOfIdeal_iff {a : A} {I : Order.Ideal A} :
    toCE a ≤ openOfIdeal I ↔ a ∈ I := by
  rw [toCE_eq_openOfIdeal, openOfIdeal_le_openOfIdeal_iff, Order.Ideal.principal_le_iff]

/-- Every `closedOfFilter F` equals `⨅ a ∈ F, toCE a`. -/
theorem closedOfFilter_eq_iInf (F : Order.PFilter A) :
    closedOfFilter F = ⨅ a ∈ (F : Set A), toCE a := by
  refine le_antisymm (le_iInf₂ fun _ ha ↦ closedOfFilter_le_toCE_iff.mpr ha) ?_
  rw [← extent_subset_iff, extent_closedOfFilter]
  intro G hG a haF
  have hmem : G ∈ (⨅ x ∈ (F : Set A), toCE x).extent := hG
  simp only [extent_iInf, Set.mem_iInter] at hmem
  have hGa : G ∈ (toCE a).extent := hmem a haF
  rwa [← closedOfFilter_le_iff, closedOfFilter_le_toCE_iff] at hGa

/-- Every `openOfIdeal I` equals `⨆ a ∈ I, toCE a`. -/
theorem openOfIdeal_eq_iSup (I : Order.Ideal A) :
    openOfIdeal I = ⨆ a ∈ (I : Set A), toCE a := by
  refine le_antisymm ?_ (iSup₂_le fun _ ha ↦ toCE_le_openOfIdeal_iff.mpr ha)
  rw [← intent_subset_iff, intent_openOfIdeal]
  intro J hJ a haI
  have hmem : J ∈ (⨆ x ∈ (I : Set A), toCE x).intent := hJ
  simp only [intent_iSup, Set.mem_iInter] at hmem
  have hJa : J ∈ (toCE a).intent := hmem a haI
  rwa [← le_openOfIdeal_iff, toCE_le_openOfIdeal_iff] at hJa

/-- Every element `x : Order.CanonicalExtension A` equals `sSup (closedOfFilter '' x.extent)`. -/
theorem eq_sSup_closedOfFilter (x : CanonicalExtension A) :
    x = sSup (closedOfFilter '' x.extent) := by
  refine le_antisymm ?_ (sSup_le ?_)
  · rw [← extent_subset_iff]
    intro F hF
    exact closedOfFilter_le_iff.mp (le_sSup (Set.mem_image_of_mem closedOfFilter hF))
  · rintro _ ⟨F, hF, rfl⟩
    exact closedOfFilter_le_iff.mpr hF

/-- Every element `x : Order.CanonicalExtension A` equals `sInf (openOfIdeal '' x.intent)`. -/
theorem eq_sInf_openOfIdeal (x : CanonicalExtension A) :
    x = sInf (openOfIdeal '' x.intent) := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨I, hI, rfl⟩
    exact le_openOfIdeal_iff.mpr hI
  · rw [← intent_subset_iff]
    intro I hI
    exact le_openOfIdeal_iff.mp (sInf_le (Set.mem_image_of_mem openOfIdeal hI))

end PreorderAPI

section BoundsAPI

/-- When `A` has a bottom element, `toCE ⊥ = ⊥`. -/
@[simp, grind =]
theorem toCE_bot {A : Type u} [Preorder A] [OrderBot A] :
    toCE (⊥ : A) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [← intent_subset_iff]
  intro I _
  rw [← le_openOfIdeal_iff, toCE_le_openOfIdeal_iff]
  exact Order.Ideal.bot_mem I

/-- When `A` has a top element, `toCE ⊤ = ⊤`. -/
@[simp, grind =]
theorem toCE_top {A : Type u} [Preorder A] [OrderTop A] :
    toCE (⊤ : A) = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← extent_subset_iff]
  intro F _
  rw [← closedOfFilter_le_iff, closedOfFilter_le_toCE_iff]
  exact Order.PFilter.top_mem

end BoundsAPI

section PartialOrderAPI

variable {A : Type u} [PartialOrder A]

/-- Canonical order embedding of a partial order `A` into `Order.CanonicalExtension A`. -/
def emb : A ↪o CanonicalExtension A where
  toFun := toCE
  inj' _ _ hab := le_antisymm (toCE_le_toCE_iff.mp hab.le) (toCE_le_toCE_iff.mp hab.ge)
  map_rel_iff' := toCE_le_toCE_iff

/-- Definitional unfolding of `Order.CanonicalExtension.emb`. -/
theorem emb_def (a : A) : emb a = toCE a := rfl

@[simp, grind =]
theorem emb_apply (a : A) : emb a = toCE a := rfl

end PartialOrderAPI

section SemilatticeAPI

/-- When `A` is a meet-semilattice, `toCE` preserves binary meets. -/
@[simp, grind =]
theorem toCE_inf {A : Type u} [SemilatticeInf A] (a b : A) :
    toCE (a ⊓ b) = toCE a ⊓ toCE b := by
  refine le_antisymm (le_inf (toCE_mono inf_le_left) (toCE_mono inf_le_right)) ?_
  rw [← extent_subset_iff, extent_inf]
  intro F ⟨hFa, hFb⟩
  have ha : a ∈ F := closedOfFilter_le_toCE_iff.mp (closedOfFilter_le_iff.mpr hFa)
  have hb : b ∈ F := closedOfFilter_le_toCE_iff.mp (closedOfFilter_le_iff.mpr hFb)
  exact closedOfFilter_le_iff.mp (closedOfFilter_le_toCE_iff.mpr (Order.PFilter.inf_mem ha hb))

/-- When `A` is a join-semilattice, `toCE` preserves binary joins. -/
@[simp, grind =]
theorem toCE_sup {A : Type u} [SemilatticeSup A] (a b : A) :
    toCE (a ⊔ b) = toCE a ⊔ toCE b := by
  refine le_antisymm ?_ (sup_le (toCE_mono le_sup_left) (toCE_mono le_sup_right))
  rw [← intent_subset_iff, intent_sup]
  intro I ⟨hIa, hIb⟩
  have ha : a ∈ I := toCE_le_openOfIdeal_iff.mp (le_openOfIdeal_iff.mpr hIa)
  have hb : b ∈ I := toCE_le_openOfIdeal_iff.mp (le_openOfIdeal_iff.mpr hIb)
  exact le_openOfIdeal_iff.mp (toCE_le_openOfIdeal_iff.mpr (Order.Ideal.sup_mem ha hb))

/-- Canonical bounded lattice homomorphism `A → Order.CanonicalExtension A`. -/
def boundedLatticeHom (A : Type u) [Lattice A] [BoundedOrder A] :
    BoundedLatticeHom A (CanonicalExtension A) where
  toFun := toCE
  map_sup' := toCE_sup
  map_inf' := toCE_inf
  map_top' := toCE_top
  map_bot' := toCE_bot

@[simp, grind =]
theorem boundedLatticeHom_apply (A : Type u) [Lattice A] [BoundedOrder A] (a : A) :
    boundedLatticeHom A a = toCE a := rfl

end SemilatticeAPI

end CanonicalExtension

end Order
