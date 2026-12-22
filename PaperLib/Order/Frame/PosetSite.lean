module

public import PaperLib.Order.Frame.Point
public import PaperLib.Order.Frame.Regular
public import Mathlib.Order.PrimeIdeal
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Topology.Spectral.Basic

/-!
# Grothendieck Topologies on Inf-Semilattices, `j`-Ideal Frames, and Spectral Spaces

Develops the sheaf theory of posets (inf-semilattices with top) equipped with a Grothendieck
topology `Order.InfSiteTopology H`, the frame `Order.JIdeal j` of `j`-ideals, the universal
property of `Order.JIdeal.principal`, the topological space `Order.JPrimeFilter j` of `j`-prime
filters homeomorphic to `Locale.PT (Order.JIdeal j)`, coherence, Zorn enough-points spatiality,
and `SpectralSpace` structure for finite-cover sites, functoriality along site morphisms, and the
subcanonical finite-sup topology `Order.finiteSupTopology D` on bounded distributive lattices.

## Main declarations

- `Order.InfSiteTopology`, `Order.InfSiteTopology.IsSubcanonical`,
  `Order.InfSiteTopology.IsFiniteCover`, `Order.InfSiteTopology.trivial`: Grothendieck topologies
  on an inf-semilattice with top, subcanonical/finite-cover predicates, and the minimal topology.
- `Order.IsJIdeal`, `Order.JIdeal`, `Order.JIdeal.instFrame`, `Order.JIdeal.closure`,
  `Order.JIdeal.oneStepCover`, `Order.JIdeal.oneStepCover_eq_closure`,
  `Order.JIdeal.principal`, `Order.JIdeal.liftFrameHom`: `j`-ideals, their `Order.Frame`
  structure, closure, one-step cover stabilization on lower sets, representables, and universal
  frame extension.
- `Order.IsJPrimeFilter`, `Order.JPrimeFilter`, `Order.JPrimeFilter.basicOpen`,
  `Order.JPrimeFilter.openOfJIdeal`, `Order.JPrimeFilter.homeomorphPT`: `j`-prime filters, their
  topology, and the canonical homeomorphism `JPrimeFilter j ≃ₜ Locale.PT (JIdeal j)`.
- `Order.JIdeal.isCompactElement_principal`, `Order.JIdeal.isCoherentFrame_of_isFiniteCover`,
  `Order.JIdeal.isSpatial_of_isFiniteCover`, `Order.JIdeal.orderIsoOpensOfFiniteCover`,
  `Order.JPrimeFilter.isCompact_basicOpen`, `Order.JPrimeFilter.spectralSpace_of_isFiniteCover`:
  compactness, coherence, Zorn spatiality, open-set isomorphism, and `SpectralSpace` structure.
- `Order.InfSiteHom`, `Order.InfSiteHom.mapJIdeal`, `Order.InfSiteHom.comapJPrimeFilter`,
  `Order.InfSiteHom.isSpectralMap_comapJPrimeFilter`: site morphisms, frame functoriality, and
  continuous spectral pullbacks.
- `Order.finiteSupTopology`, `Order.isSubcanonical_finiteSupTopology`,
  `Order.isFiniteCover_finiteSupTopology`, `Order.JIdeal.orderIsoIdealFiniteSup`,
  `Order.JPrimeFilter.equivPrimePFilterFiniteSup`, `Order.not_isJIdeal_oneStepCover_erratum`:
  finite-sup topology on bounded distributive lattices and nontrivial witnesses/counterexample.
-/

@[expose] public section

namespace Order

/-! ### Grothendieck topologies on inf-semilattices with top -/

/-- A Grothendieck topology on an inf-semilattice with top `H`: assigns to each `a : H` a family
`covers a` of subsets `C ⊆ Set.Iic a` containing `{a}` and closed under composition and meets. -/
@[ext]
structure InfSiteTopology (H : Type*) [SemilatticeInf H] [OrderTop H] where
  /-- The family of covering subsets of an element `a : H`. -/
  covers : H → Set (Set H)
  /-- Every element of a cover of `a` lies below `a`. -/
  le_of_mem_cover : ∀ ⦃a : H⦄ ⦃C : Set H⦄, C ∈ covers a → ∀ ⦃c : H⦄, c ∈ C → c ≤ a
  /-- Every element is covered by its singleton `{a}`. -/
  singleton_mem_covers : ∀ a : H, ({a} : Set H) ∈ covers a
  /-- Covers are closed under refinement/composition. -/
  biUnion_mem_covers : ∀ ⦃a : H⦄ ⦃C : Set H⦄ ⦃D : H → Set H⦄,
    C ∈ covers a → (∀ c ∈ C, D c ∈ covers c) → (⋃ c ∈ C, D c) ∈ covers a
  /-- Covers are stable under meet-pullback with any element `b : H`. -/
  image_inf_mem_covers : ∀ ⦃a b : H⦄ ⦃C : Set H⦄,
    C ∈ covers a → (fun c ↦ c ⊓ b) '' C ∈ covers (a ⊓ b)

namespace InfSiteTopology
section Basic
variable {H : Type*} [SemilatticeInf H] [OrderTop H]

/-- A Grothendieck topology `j` is *subcanonical* if every cover `C ∈ j.covers a` satisfies
`IsLUB C a`. -/
def IsSubcanonical (j : InfSiteTopology H) : Prop :=
  ∀ ⦃a : H⦄ ⦃C : Set H⦄, C ∈ j.covers a → IsLUB C a

/-- Unfolding equation for `Order.InfSiteTopology.IsSubcanonical`. -/
lemma isSubcanonical_def (j : InfSiteTopology H) :
    j.IsSubcanonical = (∀ ⦃a : H⦄ ⦃C : Set H⦄, C ∈ j.covers a → IsLUB C a) := rfl

@[simp, grind =] lemma isSubcanonical_iff {j : InfSiteTopology H} :
    j.IsSubcanonical ↔ ∀ ⦃a : H⦄ ⦃C : Set H⦄, C ∈ j.covers a → IsLUB C a := Iff.rfl

/-- A Grothendieck topology `j` is a *finite-cover* topology if every cover `C ∈ j.covers a` is
finite. -/
def IsFiniteCover (j : InfSiteTopology H) : Prop :=
  ∀ ⦃a : H⦄ ⦃C : Set H⦄, C ∈ j.covers a → C.Finite

/-- Unfolding equation for `Order.InfSiteTopology.IsFiniteCover`. -/
lemma isFiniteCover_def (j : InfSiteTopology H) :
    j.IsFiniteCover = (∀ ⦃a : H⦄ ⦃C : Set H⦄, C ∈ j.covers a → C.Finite) := rfl

@[simp, grind =] lemma isFiniteCover_iff {j : InfSiteTopology H} :
    j.IsFiniteCover ↔ ∀ ⦃a : H⦄ ⦃C : Set H⦄, C ∈ j.covers a → C.Finite := Iff.rfl

/-- Left-hand meet pullback stability of covers. -/
lemma image_inf_left_mem_covers (j : InfSiteTopology H) {a b : H} {C : Set H}
    (hC : C ∈ j.covers a) : (fun c ↦ b ⊓ c) '' C ∈ j.covers (b ⊓ a) := by
  simpa only [inf_comm] using j.image_inf_mem_covers (b := b) hC

variable (H) in
/-- The minimal (trivial) Grothendieck topology on `H`, whose only covers are singletons `{a}`. -/
def trivial : InfSiteTopology H where
  covers a := {{a}}
  le_of_mem_cover := by rintro _ _ rfl _ rfl; exact le_rfl
  singleton_mem_covers _ := Set.mem_singleton _
  biUnion_mem_covers := by
    rintro a _ D rfl hD
    have ha : D a = {a} := Set.mem_singleton_iff.mp (hD a (Set.mem_singleton a))
    simp [ha]
  image_inf_mem_covers := by rintro _ _ _ rfl; simp

/-- Unfolding equation for `Order.InfSiteTopology.trivial`. -/
lemma trivial_covers_def (a : H) : (trivial H).covers a = {{a}} := rfl

@[simp, grind =] lemma mem_trivial_covers {a : H} {C : Set H} :
    C ∈ (trivial H).covers a ↔ C = {a} := Set.mem_singleton_iff

/-- The trivial Grothendieck topology is subcanonical. -/
theorem isSubcanonical_trivial : (trivial H).IsSubcanonical := by
  rintro _ _ hC; rw [mem_trivial_covers.mp hC]; exact isLUB_singleton

/-- The trivial Grothendieck topology is a finite-cover topology. -/
theorem isFiniteCover_trivial : (trivial H).IsFiniteCover := by
  rintro _ _ hC; rw [mem_trivial_covers.mp hC]; exact Set.finite_singleton _
end Basic
end InfSiteTopology

/-! ### `j`-ideals, associated sheaf closure, and the frame `Order.JIdeal j` -/

section JIdealPred
variable {H : Type*} [SemilatticeInf H] [OrderTop H]

/-- A subset `U ⊆ H` is a *`j`-ideal* (2-valued sheaf on `(H, j)`) if `U` is a lower set and
satisfies the sheaf axiom: whenever a cover `C ∈ j.covers a` lies in `U`, we have `a ∈ U`. -/
def IsJIdeal (j : InfSiteTopology H) (U : Set H) : Prop :=
  IsLowerSet U ∧ ∀ ⦃a : H⦄ ⦃C : Set H⦄, C ∈ j.covers a → C ⊆ U → a ∈ U

/-- Unfolding equation for `Order.IsJIdeal`. -/
lemma isJIdeal_def (j : InfSiteTopology H) (U : Set H) :
    IsJIdeal j U = (IsLowerSet U ∧ ∀ ⦃a : H⦄ ⦃C : Set H⦄, C ∈ j.covers a → C ⊆ U → a ∈ U) := rfl

@[simp, grind =] lemma isJIdeal_iff {j : InfSiteTopology H} {U : Set H} :
    IsJIdeal j U ↔ IsLowerSet U ∧ ∀ ⦃a : H⦄ ⦃C : Set H⦄, C ∈ j.covers a → C ⊆ U → a ∈ U := Iff.rfl

/-- Every `j`-ideal is a lower set. -/
lemma IsJIdeal.isLowerSet {j : InfSiteTopology H} {U : Set H} (hU : IsJIdeal j U) :
    IsLowerSet U := hU.1

/-- Sheaf-gluing property of a `j`-ideal. -/
lemma IsJIdeal.mem_of_cover {j : InfSiteTopology H} {U : Set H} (hU : IsJIdeal j U)
    {a : H} {C : Set H} (hC : C ∈ j.covers a) (hCU : C ⊆ U) : a ∈ U := hU.2 hC hCU

/-- If `∅ ∈ j.covers a`, then `a` belongs to every `j`-ideal. -/
lemma IsJIdeal.mem_of_empty_cover {j : InfSiteTopology H} {U : Set H} (hU : IsJIdeal j U)
    {a : H} (hC : ∅ ∈ j.covers a) : a ∈ U := hU.2 hC (Set.empty_subset U)

/-- `Set.univ` is a `j`-ideal for every topology `j`. -/
lemma isJIdeal_univ (j : InfSiteTopology H) : IsJIdeal j Set.univ :=
  ⟨isLowerSet_univ, fun _ _ _ _ ↦ Set.mem_univ _⟩

/-- Arbitrary intersections of `j`-ideals are `j`-ideals. -/
lemma isJIdeal_sInter {j : InfSiteTopology H} {𝒮 : Set (Set H)}
    (h𝒮 : ∀ U ∈ 𝒮, IsJIdeal j U) : IsJIdeal j (⋂₀ 𝒮) :=
  ⟨isLowerSet_sInter fun U hU ↦ (h𝒮 U hU).isLowerSet,
    fun _ _ hC hsub U hU ↦ (h𝒮 U hU).mem_of_cover hC (hsub.trans (Set.sInter_subset_of_mem hU))⟩

/-- Binary intersections of `j`-ideals are `j`-ideals. -/
lemma IsJIdeal.inter {j : InfSiteTopology H} {U V : Set H}
    (hU : IsJIdeal j U) (hV : IsJIdeal j V) : IsJIdeal j (U ∩ V) :=
  ⟨hU.isLowerSet.inter hV.isLowerSet,
    fun _ _ hC hsub ↦ ⟨hU.mem_of_cover hC (hsub.trans Set.inter_subset_left),
      hV.mem_of_cover hC (hsub.trans Set.inter_subset_right)⟩⟩

/-- Every `j`-ideal is closed under residuation `{x | x ⊓ b ∈ U}` by any `b : H`. -/
lemma IsJIdeal.residual {j : InfSiteTopology H} {U : Set H} (hU : IsJIdeal j U) (b : H) :
    IsJIdeal j {x : H | x ⊓ b ∈ U} := by
  refine ⟨fun _ _ hyx hx ↦ hU.isLowerSet (inf_le_inf_right b hyx) hx, fun _ _ hC hsub ↦ ?_⟩
  refine hU.mem_of_cover (j.image_inf_mem_covers (b := b) hC) ?_
  rintro _ ⟨c, hcC, rfl⟩; exact hsub hcC
end JIdealPred

/-- Bundled `j`-ideal (sheaf of truth values) on a poset site `(H, j)`. -/
structure JIdeal {H : Type*} [SemilatticeInf H] [OrderTop H] (j : InfSiteTopology H) where
  /-- Underlying subset of `H`. -/
  carrier : Set H
  /-- Proof that `carrier` is a `j`-ideal. -/
  isJIdeal' : IsJIdeal j carrier

namespace JIdeal
section LatticeAndFrame
variable {H : Type*} [SemilatticeInf H] [OrderTop H] {j : InfSiteTopology H}

/-- `SetLike` instance identifying a bundled `JIdeal j` with its carrier subset. -/
instance instSetLike : SetLike (JIdeal j) H where
  coe U := U.carrier
  coe_injective U V h := by cases U; cases V; congr

@[ext] lemma ext {U V : JIdeal j} (h : ∀ a, a ∈ U ↔ a ∈ V) : U = V := SetLike.ext h

/-- Every bundled `JIdeal j` satisfies `Order.IsJIdeal j`. -/
lemma isJIdeal (U : JIdeal j) : IsJIdeal j (U : Set H) := U.isJIdeal'

/-- Bundled `j`-ideals are downward closed. -/
lemma lower (U : JIdeal j) {a b : H} (hab : a ≤ b) (hb : b ∈ U) : a ∈ U := U.isJIdeal.1 hab hb

/-- Bundled `j`-ideals satisfy the sheaf-gluing axiom. -/
lemma mem_of_cover (U : JIdeal j) {a : H} {C : Set H} (hC : C ∈ j.covers a)
    (hCU : C ⊆ (U : Set H)) : a ∈ U := U.isJIdeal.2 hC hCU

/-- Construct a bundled `JIdeal j` from a subset and an `Order.IsJIdeal` proof. -/
def ofSet (U : Set H) (hU : IsJIdeal j U) : JIdeal j := ⟨U, hU⟩

/-- Unfolding equation for `Order.JIdeal.ofSet`. -/
lemma ofSet_def (U : Set H) (hU : IsJIdeal j U) : ofSet U hU = ⟨U, hU⟩ := rfl

@[simp, norm_cast] lemma coe_ofSet (U : Set H) (hU : IsJIdeal j U) : (ofSet U hU : Set H) = U := rfl

@[simp, grind =] lemma mem_ofSet {U : Set H} (hU : IsJIdeal j U) {a : H} :
    a ∈ ofSet U hU ↔ a ∈ U := Iff.rfl

variable (j) in
/-- The `j`-ideal generated by `S ⊆ H`, defined as the intersection of all `j`-ideals containing
`S`. -/
def closure (S : Set H) : JIdeal j :=
  ⟨⋂₀ {U : Set H | IsJIdeal j U ∧ S ⊆ U}, isJIdeal_sInter fun _ hU ↦ hU.1⟩

/-- Unfolding equation for `Order.JIdeal.closure`. -/
lemma closure_def (j : InfSiteTopology H) (S : Set H) :
    (closure j S : Set H) = ⋂₀ {U : Set H | IsJIdeal j U ∧ S ⊆ U} := rfl

/-- Any subset `S` is contained in `closure j S`. -/
lemma subset_closure (S : Set H) : S ⊆ (closure j S : Set H) := fun _ hx _ hU ↦ hU.2 hx

/-- Complete lattice structure on `JIdeal j`: infima are intersections and suprema are `j`-ideal
closures of unions. -/
instance instCompleteLattice : CompleteLattice (JIdeal j) where
  le U V := (U : Set H) ⊆ (V : Set H)
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁ h₂ := SetLike.coe_injective (Set.Subset.antisymm h₁ h₂)
  top := ⟨Set.univ, isJIdeal_univ j⟩
  le_top _ _ _ := Set.mem_univ _
  bot := closure j ∅
  bot_le U _ hx := hx (U : Set H) ⟨U.isJIdeal, Set.empty_subset _⟩
  inf U V := ⟨(U : Set H) ∩ (V : Set H), U.isJIdeal.inter V.isJIdeal⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  sup U V := closure j ((U : Set H) ∪ (V : Set H))
  le_sup_left U V := Set.subset_union_left.trans (subset_closure ((U : Set H) ∪ (V : Set H)))
  le_sup_right U V := Set.subset_union_right.trans (subset_closure ((U : Set H) ∪ (V : Set H)))
  sup_le U V W h₁ h₂ _ hx := hx (W : Set H) ⟨W.isJIdeal, Set.union_subset h₁ h₂⟩
  sInf 𝒮 := ⟨⋂ U ∈ 𝒮, (U : Set H), by
    rw [← Set.sInter_image]; exact isJIdeal_sInter fun _ ⟨U, _, hU⟩ ↦ hU ▸ U.isJIdeal⟩
  isGLB_sInf 𝒮 := ⟨fun U hU _ hx ↦ Set.mem_iInter₂.mp hx U hU,
    fun U hU _ hx ↦ Set.mem_iInter₂.mpr fun V hV ↦ hU hV hx⟩
  sSup 𝒮 := closure j (⋃ U ∈ 𝒮, (U : Set H))
  isLUB_sSup 𝒮 := ⟨fun U hU ↦ (Set.subset_biUnion_of_mem hU).trans (subset_closure _),
    fun U hU _ hx ↦ hx (U : Set H) ⟨U.isJIdeal, Set.iUnion₂_subset fun V hV ↦ hU hV⟩⟩

@[simp, norm_cast] lemma coe_le_coe {U V : JIdeal j} : (U : Set H) ⊆ (V : Set H) ↔ U ≤ V := Iff.rfl

@[simp, norm_cast] lemma coe_top : ((⊤ : JIdeal j) : Set H) = Set.univ := rfl

@[simp] lemma mem_top (a : H) : a ∈ (⊤ : JIdeal j) := Set.mem_univ a

@[simp, norm_cast] lemma coe_inf (U V : JIdeal j) :
    ((U ⊓ V : JIdeal j) : Set H) = (U : Set H) ∩ (V : Set H) := rfl

@[simp, grind =] lemma mem_inf {U V : JIdeal j} {a : H} : a ∈ U ⊓ V ↔ a ∈ U ∧ a ∈ V := Iff.rfl

@[simp] lemma bot_eq_closure_empty : (⊥ : JIdeal j) = closure j ∅ := rfl

@[simp] lemma sup_eq_closure_union (U V : JIdeal j) :
    U ⊔ V = closure j ((U : Set H) ∪ (V : Set H)) := rfl

@[simp] lemma sSup_eq_closure_biUnion (𝒮 : Set (JIdeal j)) :
    sSup 𝒮 = closure j (⋃ U ∈ 𝒮, (U : Set H)) := rfl

@[simp, norm_cast] lemma coe_sInf (𝒮 : Set (JIdeal j)) :
    ((sInf 𝒮 : JIdeal j) : Set H) = ⋂ U ∈ 𝒮, (U : Set H) := rfl

@[simp, grind =] lemma mem_sInf {𝒮 : Set (JIdeal j)} {a : H} :
    a ∈ sInf 𝒮 ↔ ∀ U ∈ 𝒮, a ∈ U := Set.mem_iInter₂

@[simp, grind =] lemma closure_le_iff {S : Set H} {U : JIdeal j} :
    closure j S ≤ U ↔ S ⊆ (U : Set H) :=
  ⟨fun h ↦ (subset_closure S).trans h, fun h _ hx ↦ hx (U : Set H) ⟨U.isJIdeal, h⟩⟩

lemma closure_mono {S T : Set H} (hST : S ⊆ T) : closure j S ≤ closure j T :=
  closure_le_iff.mpr (hST.trans (subset_closure T))

@[simp] lemma closure_coe (U : JIdeal j) : closure j (U : Set H) = U :=
  le_antisymm (closure_le_iff.mpr Set.Subset.rfl) (subset_closure (U : Set H))

@[simp] lemma closure_lowerClosure (S : Set H) :
    closure j (lowerClosure S : Set H) = closure j S :=
  le_antisymm (closure_le_iff.mpr (lowerClosure_min (subset_closure S) (closure j S).isJIdeal.1))
    (closure_mono subset_lowerClosure)

/-- A `j`-ideal equals `⊤` if and only if `⊤ ∈ U`. -/
lemma eq_top_iff_top_mem {U : JIdeal j} : U = ⊤ ↔ (⊤ : H) ∈ U :=
  ⟨fun h ↦ h ▸ Set.mem_univ ⊤,
    fun htop ↦ SetLike.coe_injective (Set.eq_univ_iff_forall.mpr fun _ ↦ U.lower le_top htop)⟩

/-- Key distributivity step: for any `j`-ideal `U` and lower set `S`,
`U ⊓ closure j S ≤ closure j (U ∩ S)`. -/
lemma inf_closure_le_closure_inter (U : JIdeal j) {S : Set H} (hS : IsLowerSet S) :
    U ⊓ closure j S ≤ closure j ((U : Set H) ∩ S) := by
  rintro x ⟨hxU, hxS⟩
  have hres : IsJIdeal j {y : H | y ⊓ x ∈ closure j ((U : Set H) ∩ S)} :=
    (closure j ((U : Set H) ∩ S)).isJIdeal.residual x
  have hsub : S ⊆ {y : H | y ⊓ x ∈ closure j ((U : Set H) ∩ S)} := fun _ hyS ↦
    subset_closure _ ⟨U.lower inf_le_right hxU, hS inf_le_left hyS⟩
  have hxmem : x ⊓ x ∈ closure j ((U : Set H) ∩ S) := hxS _ ⟨hres, hsub⟩
  rwa [inf_idem] at hxmem

/-- The complete lattice `Order.JIdeal j` of `j`-ideals is a frame (`Order.Frame`). -/
instance instFrame : Order.Frame (JIdeal j) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun U 𝒮 ↦ by
        rw [sSup_eq_closure_biUnion]
        refine (inf_closure_le_closure_inter U
          (isLowerSet_iUnion₂ fun V _ ↦ V.isJIdeal.1)).trans (closure_le_iff.mpr ?_)
        rintro _ ⟨hxU, hxV⟩
        rcases Set.mem_iUnion₂.mp hxV with ⟨V, hV𝒮, hxV'⟩
        exact le_biSup (fun W ↦ U ⊓ W) hV𝒮 ⟨hxU, hxV'⟩ }

/-- `JIdeal.closure j` preserves binary intersections of lower sets. -/
theorem closure_inter_of_isLowerSet {S T : Set H} (hS : IsLowerSet S) (hT : IsLowerSet T) :
    closure j (S ∩ T) = closure j S ⊓ closure j T := by
  refine le_antisymm (le_inf (closure_mono Set.inter_subset_left)
    (closure_mono Set.inter_subset_right))
    ((inf_closure_le_closure_inter (closure j S) hT).trans (closure_le_iff.mpr ?_))
  rintro x ⟨hxS, hxT⟩
  have hres : IsJIdeal j {y : H | y ⊓ x ∈ closure j (S ∩ T)} :=
    (closure j (S ∩ T)).isJIdeal.residual x
  have hsub : S ⊆ {y : H | y ⊓ x ∈ closure j (S ∩ T)} := fun _ hyS ↦
    subset_closure _ ⟨hS inf_le_left hyS, hT inf_le_right hxT⟩
  have hxmem : x ⊓ x ∈ closure j (S ∩ T) := hxS _ ⟨hres, hsub⟩
  rwa [inf_idem] at hxmem

/-- Associated-sheaf frame homomorphism `LowerSet H → JIdeal j` (left adjoint to inclusion). -/
def ofLowerSetHom (j : InfSiteTopology H) : FrameHom (LowerSet H) (JIdeal j) where
  toFun S := closure j (S : Set H)
  map_inf' S T := closure_inter_of_isLowerSet S.lower' T.lower'
  map_top' := eq_top_iff.mpr (subset_closure Set.univ)
  map_sSup' 𝒮 := le_antisymm
    (closure_le_iff.mpr fun x (hx : x ∈ sSup 𝒮) ↦ by
      obtain ⟨S, hS, hxS⟩ := LowerSet.mem_sSup_iff.mp hx
      exact le_sSup (s := (fun T : LowerSet H ↦ closure j (T : Set H)) '' 𝒮)
        ⟨S, hS, rfl⟩ (subset_closure _ hxS))
    (sSup_le fun _ ⟨S, hS, hEq⟩ ↦ hEq ▸ closure_mono fun _ hx ↦
      LowerSet.mem_sSup_iff.mpr ⟨S, hS, hx⟩)

/-- Unfolding equation for `Order.JIdeal.ofLowerSetHom`. -/
lemma ofLowerSetHom_def (j : InfSiteTopology H) :
    ⇑(ofLowerSetHom j) = fun S : LowerSet H ↦ closure j (S : Set H) := rfl

@[simp, grind =] lemma ofLowerSetHom_apply (j : InfSiteTopology H) (S : LowerSet H) :
    ofLowerSetHom j S = closure j (S : Set H) := rfl

/-! ### One-step cover saturation and representable `j`-ideals -/

variable (j) in
/-- One-step `j`-cover saturation: `{x | ∃ a, ∃ C ∈ j.covers a, C ⊆ S ∧ x ≤ a}`. -/
def oneStepCover (S : Set H) : Set H :=
  {x : H | ∃ a : H, ∃ C ∈ j.covers a, C ⊆ S ∧ x ≤ a}

/-- Unfolding equation for `Order.JIdeal.oneStepCover`. -/
lemma oneStepCover_def (j : InfSiteTopology H) (S : Set H) :
    oneStepCover j S = {x : H | ∃ a : H, ∃ C ∈ j.covers a, C ⊆ S ∧ x ≤ a} := rfl

@[simp, grind =] lemma mem_oneStepCover {S : Set H} {x : H} :
    x ∈ oneStepCover j S ↔ ∃ a : H, ∃ C ∈ j.covers a, C ⊆ S ∧ x ≤ a := Iff.rfl

lemma subset_oneStepCover (S : Set H) : S ⊆ oneStepCover j S :=
  fun x hx ↦ ⟨x, {x}, j.singleton_mem_covers x, Set.singleton_subset_iff.mpr hx, le_rfl⟩

lemma isLowerSet_oneStepCover (S : Set H) : IsLowerSet (oneStepCover j S) :=
  fun _ _ hyx ⟨a, C, hC, hCS, hxa⟩ ↦ ⟨a, C, hC, hCS, hyx.trans hxa⟩

lemma oneStepCover_subset_closure (S : Set H) : oneStepCover j S ⊆ (closure j S : Set H) := by
  rintro _ ⟨_, _, hC, hCS, hxa⟩
  exact (closure j S).lower hxa ((closure j S).mem_of_cover hC (hCS.trans (subset_closure S)))

/-- On a lower set `S`, `x ∈ oneStepCover j S` simplifies to `∃ C ∈ j.covers x, C ⊆ S`. -/
lemma mem_oneStepCover_iff_exists_cover_of_isLowerSet {S : Set H} (hS : IsLowerSet S) {x : H} :
    x ∈ oneStepCover j S ↔ ∃ C ∈ j.covers x, C ⊆ S := by
  refine ⟨fun ⟨_, C, hC, hCS, hxa⟩ ↦ ⟨(fun c ↦ c ⊓ x) '' C, ?_, ?_⟩,
    fun ⟨C, hC, hCS⟩ ↦ ⟨x, C, hC, hCS, le_rfl⟩⟩
  · have h := j.image_inf_mem_covers (b := x) hC; rwa [inf_eq_right.mpr hxa] at h
  · rintro _ ⟨_, hcC, rfl⟩; exact hS inf_le_left (hCS hcC)

/-- For any lower set `S`, `oneStepCover j S` is already a `j`-ideal. -/
theorem isJIdeal_oneStepCover_of_isLowerSet {S : Set H} (hS : IsLowerSet S) :
    IsJIdeal j (oneStepCover j S) := by
  refine ⟨isLowerSet_oneStepCover S, fun a C hC hsub ↦ ?_⟩
  have hcov : ∀ c ∈ C, ∃ D ∈ j.covers c, D ⊆ S :=
    fun c hc ↦ (mem_oneStepCover_iff_exists_cover_of_isLowerSet hS).mp (hsub hc)
  classical
  let D : H → Set H := fun c ↦ if hc : c ∈ C then (hcov c hc).choose else {c}
  have hD_cov : ∀ c ∈ C, D c ∈ j.covers c := fun c hc ↦ by
    dsimp only [D]; rw [dite_eq_left_of_eq_true (eq_true hc)]; exact (hcov c hc).choose_spec.1
  have hD_sub : (⋃ c ∈ C, D c) ⊆ S := by
    rintro _ hy; rcases Set.mem_iUnion₂.mp hy with ⟨c, hc, hyD⟩
    dsimp only [D] at hyD; rw [dite_eq_left_of_eq_true (eq_true hc)] at hyD
    exact (hcov c hc).choose_spec.2 hyD
  exact ⟨a, ⋃ c ∈ C, D c, j.biUnion_mem_covers hC hD_cov, hD_sub, le_rfl⟩

/-- On any lower set `S`, `oneStepCover j S` equals `(closure j S : Set H)`. -/
theorem oneStepCover_eq_closure {S : Set H} (hS : IsLowerSet S) :
    oneStepCover j S = (closure j S : Set H) :=
  Set.Subset.antisymm (oneStepCover_subset_closure S)
    (coe_le_coe.mpr
      (closure_le_iff (U := ofSet (oneStepCover j S) (isJIdeal_oneStepCover_of_isLowerSet hS)).mpr
        (subset_oneStepCover S)))

/-- For any `S ⊆ H`, `oneStepCover j (lowerClosure S)` is a `j`-ideal equal to `closure j S`. -/
theorem oneStepCover_lowerClosure_eq_closure (S : Set H) :
    oneStepCover j (lowerClosure S : Set H) = (closure j S : Set H) := by
  rw [oneStepCover_eq_closure (S := (lowerClosure S : Set H)) (lowerClosure S).lower',
    closure_lowerClosure]

/-- Characterization of the bottom `j`-ideal: `a ∈ (⊥ : JIdeal j) ↔ ∅ ∈ j.covers a`. -/
theorem mem_bot_iff {a : H} : a ∈ (⊥ : JIdeal j) ↔ ∅ ∈ j.covers a := by
  change a ∈ (closure j ∅ : Set H) ↔ _
  rw [← oneStepCover_eq_closure isLowerSet_empty,
    mem_oneStepCover_iff_exists_cover_of_isLowerSet isLowerSet_empty]
  exact ⟨fun ⟨_, hC, hsub⟩ ↦ Set.subset_empty_iff.mp hsub ▸ hC, fun h ↦ ⟨∅, h, Set.Subset.rfl⟩⟩

variable (j) in
/-- The representable (principal) `j`-ideal `principal j a := closure j (Set.Iic a)`. -/
def principal (a : H) : JIdeal j := closure j (Set.Iic a)

/-- Unfolding equation for `Order.JIdeal.principal`. -/
lemma principal_def (j : InfSiteTopology H) (a : H) : principal j a = closure j (Set.Iic a) := rfl

@[simp, grind =] lemma principal_le_iff {a : H} {U : JIdeal j} : principal j a ≤ U ↔ a ∈ U := by
  rw [principal_def, closure_le_iff]
  exact ⟨fun h ↦ h le_rfl, fun ha _ hxa ↦ U.lower hxa ha⟩

lemma mem_principal_self (a : H) : a ∈ principal j a := principal_le_iff.mp le_rfl

/-- Explicit membership characterization of `principal j a`. -/
lemma mem_principal_iff {a x : H} : x ∈ principal j a ↔ ∃ C ∈ j.covers x, ∀ c ∈ C, c ≤ a := by
  change x ∈ (closure j (Set.Iic a) : Set H) ↔ _
  rw [← oneStepCover_eq_closure (IsLowerSet.Iic a),
    mem_oneStepCover_iff_exists_cover_of_isLowerSet (IsLowerSet.Iic a)]
  rfl

lemma principal_mono {a b : H} (hab : a ≤ b) : principal j a ≤ principal j b :=
  principal_le_iff.mpr ((principal j b).lower hab (mem_principal_self b))

@[simp] lemma principal_top : principal j (⊤ : H) = ⊤ :=
  eq_top_iff_top_mem.mpr (mem_principal_self ⊤)

@[simp] lemma principal_inf (a b : H) : principal j (a ⊓ b) = principal j a ⊓ principal j b := by
  rw [principal_def, principal_def, principal_def,
    ← closure_inter_of_isLowerSet (IsLowerSet.Iic a) (IsLowerSet.Iic b), Set.Iic_inter_Iic]

/-- `JIdeal.principal j` sends every cover `C ∈ j.covers a` to a supremum in `JIdeal j`. -/
theorem sSup_principal_cover {a : H} {C : Set H} (hC : C ∈ j.covers a) :
    ⨆ c ∈ C, principal j c = principal j a := by
  refine le_antisymm (iSup₂_le fun _ hc ↦ principal_mono (j.le_of_mem_cover hC hc)) ?_
  rw [principal_le_iff]
  exact (⨆ c ∈ C, principal j c).mem_of_cover hC fun _ hc ↦
    le_biSup (fun x ↦ principal j x) hc (mem_principal_self _)

/-- Every `j`-ideal `U` is the join of the representables `principal j a` for `a ∈ U`. -/
theorem sSup_principal_eq (U : JIdeal j) : ⨆ a ∈ U, principal j a = U :=
  le_antisymm (iSup₂_le fun _ ha ↦ principal_le_iff.mpr ha) fun _ ha ↦
    le_biSup (fun x ↦ principal j x) ha (mem_principal_self _)

/-- `j` is subcanonical if and only if `(principal j a : Set H) = Set.Iic a` for all `a`. -/
theorem _root_.Order.InfSiteTopology.isSubcanonical_iff_principal_eq_Iic :
    j.IsSubcanonical ↔ ∀ a : H, (principal j a : Set H) = Set.Iic a := by
  refine ⟨fun hsub a ↦ Set.Subset.antisymm (fun _ hx ↦ ?_) (subset_closure _),
    fun h a _ hC ↦ ⟨fun _ hc ↦ j.le_of_mem_cover hC hc, fun b hb ↦ ?_⟩⟩
  · obtain ⟨_, hC, hCa⟩ := mem_principal_iff.mp hx; exact (hsub hC).2 hCa
  · have ha : a ∈ principal j b := (principal j b).mem_of_cover hC fun _ hc ↦
      subset_closure (Set.Iic b) (hb hc)
    exact (h b ▸ ha : a ∈ Set.Iic b)

/-- `j` is subcanonical if and only if `JIdeal.principal j` is order-reflecting (full). -/
theorem _root_.Order.InfSiteTopology.isSubcanonical_iff_principal_le_iff :
    j.IsSubcanonical ↔ ∀ a b : H, principal j a ≤ principal j b ↔ a ≤ b := by
  rw [InfSiteTopology.isSubcanonical_iff_principal_eq_Iic]
  refine ⟨fun h a b ↦ ?_, fun h a ↦ Set.Subset.antisymm (fun x hx ↦ ?_) (subset_closure _)⟩
  · rw [principal_le_iff]; change a ∈ (principal j b : Set H) ↔ a ≤ b; rw [h b, Set.mem_Iic]
  · exact (h x a).mp (principal_le_iff.mpr hx)

/-- Universal property of `JIdeal j`: any top- and meet-preserving map `f : H → L` into a frame
`L` sending `j`-covers to suprema extends uniquely to `liftFrameHom : FrameHom (JIdeal j) L`. -/
def liftFrameHom {L : Type*} [Order.Frame L] (f : H → L)
    (htop : f ⊤ = ⊤) (hinf : ∀ a b : H, f (a ⊓ b) = f a ⊓ f b)
    (hcov : ∀ ⦃a : H⦄ ⦃C : Set H⦄, C ∈ j.covers a → f a = ⨆ c ∈ C, f c) :
    FrameHom (JIdeal j) L where
  toFun U := ⨆ a ∈ U, f a
  map_inf' U V := by
    refine le_antisymm (iSup₂_le fun _ ha ↦ le_inf (le_biSup f ha.1) (le_biSup f ha.2)) ?_
    rw [iSup₂_inf_eq]; refine iSup₂_le fun a haU ↦ ?_
    rw [inf_iSup₂_eq]; refine iSup₂_le fun b hbV ↦ ?_
    rw [← hinf a b]; exact le_biSup f ⟨U.lower inf_le_left haU, V.lower inf_le_right hbV⟩
  map_top' := eq_top_iff.mpr (htop ▸ le_biSup f (mem_top ⊤))
  map_sSup' 𝒮 := by
    have h_ideal : ∀ {S : Set H}, IsLowerSet S →
        ⨆ a ∈ closure j S, f a ≤ ⨆ a ∈ S, f a := fun {S} hS ↦ by
      refine iSup₂_le fun a ha ↦ ?_
      change a ∈ (closure j S : Set H) at ha
      rw [← oneStepCover_eq_closure hS,
        mem_oneStepCover_iff_exists_cover_of_isLowerSet hS] at ha
      obtain ⟨_, hC, hCS⟩ := ha
      rw [hcov hC]; exact iSup₂_le fun _ hc ↦ le_biSup f (hCS hc)
    refine le_antisymm ?_ (sSup_le fun _ ⟨U, hU, hEq⟩ ↦ hEq ▸
      iSup₂_le fun _ ha ↦ le_biSup f (le_sSup hU ha))
    rw [sSup_eq_closure_biUnion]
    refine (h_ideal (isLowerSet_iUnion₂ fun U _ ↦ U.isJIdeal.1)).trans (iSup₂_le fun _ ha ↦ ?_)
    rcases Set.mem_iUnion₂.mp ha with ⟨U, hU, haU⟩
    exact le_sSup_of_le ⟨U, hU, rfl⟩ (le_biSup f haU)

/-- Unfolding equation for `Order.JIdeal.liftFrameHom`. -/
lemma liftFrameHom_def {L : Type*} [Order.Frame L] (f : H → L)
    (htop : f ⊤ = ⊤) (hinf : ∀ a b : H, f (a ⊓ b) = f a ⊓ f b)
    (hcov : ∀ ⦃a : H⦄ ⦃C : Set H⦄, C ∈ j.covers a → f a = ⨆ c ∈ C, f c) :
    ⇑(liftFrameHom (j := j) f htop hinf hcov) = fun U ↦ ⨆ a ∈ U, f a := rfl

@[simp, grind =] lemma liftFrameHom_apply {L : Type*} [Order.Frame L] (f : H → L)
    (htop : f ⊤ = ⊤) (hinf : ∀ a b : H, f (a ⊓ b) = f a ⊓ f b)
    (hcov : ∀ ⦃a : H⦄ ⦃C : Set H⦄, C ∈ j.covers a → f a = ⨆ c ∈ C, f c) (U : JIdeal j) :
    liftFrameHom (j := j) f htop hinf hcov U = ⨆ a ∈ U, f a := rfl

theorem liftFrameHom_principal {L : Type*} [Order.Frame L] (f : H → L)
    (htop : f ⊤ = ⊤) (hinf : ∀ a b : H, f (a ⊓ b) = f a ⊓ f b)
    (hcov : ∀ ⦃a : H⦄ ⦃C : Set H⦄, C ∈ j.covers a → f a = ⨆ c ∈ C, f c) (a : H) :
    liftFrameHom (j := j) f htop hinf hcov (principal j a) = f a := by
  have hmono : Monotone f := fun x y hxy ↦ by
    have := hinf x y; rw [inf_eq_left.mpr hxy] at this; exact this ▸ inf_le_right
  refine le_antisymm (iSup₂_le fun _ hx ↦ ?_) (le_biSup f (mem_principal_self a))
  obtain ⟨_, hC, hCa⟩ := mem_principal_iff.mp hx
  rw [hcov hC]; exact iSup₂_le fun c hc ↦ hmono (hCa c hc)

/-- Uniqueness of the universal frame extension `JIdeal.liftFrameHom`. -/
theorem liftFrameHom_unique {L : Type*} [Order.Frame L] {f : H → L}
    {htop : f ⊤ = ⊤} {hinf : ∀ a b : H, f (a ⊓ b) = f a ⊓ f b}
    {hcov : ∀ ⦃a : H⦄ ⦃C : Set H⦄, C ∈ j.covers a → f a = ⨆ c ∈ C, f c}
    {φ : FrameHom (JIdeal j) L} (hφ : ∀ a : H, φ (principal j a) = f a) :
    φ = liftFrameHom (j := j) f htop hinf hcov := by
  ext U; conv_lhs => rw [← sSup_principal_eq U]
  simp only [map_iSup, hφ, liftFrameHom_apply]
end LatticeAndFrame
end JIdeal

/-! ### `j`-prime filters and the homeomorphism `JPrimeFilter j ≃ₜ Locale.PT (JIdeal j)` -/

section JPrimeFilterPred
variable {H : Type*} [SemilatticeInf H] [OrderTop H]

/-- A subset `P ⊆ H` is a *`j`-prime filter* if `⊤ ∈ P`, `P` is an upper set closed under binary
meets, and every cover `C ∈ j.covers a` of `a ∈ P` meets `P`. -/
def IsJPrimeFilter (j : InfSiteTopology H) (P : Set H) : Prop :=
  ⊤ ∈ P ∧ IsUpperSet P ∧ (∀ ⦃a b : H⦄, a ∈ P → b ∈ P → a ⊓ b ∈ P) ∧
    (∀ ⦃a : H⦄ ⦃C : Set H⦄, C ∈ j.covers a → a ∈ P → ∃ c ∈ C, c ∈ P)

/-- Unfolding equation for `Order.IsJPrimeFilter`. -/
lemma isJPrimeFilter_def (j : InfSiteTopology H) (P : Set H) :
    IsJPrimeFilter j P =
      (⊤ ∈ P ∧ IsUpperSet P ∧ (∀ ⦃a b : H⦄, a ∈ P → b ∈ P → a ⊓ b ∈ P) ∧
        (∀ ⦃a : H⦄ ⦃C : Set H⦄, C ∈ j.covers a → a ∈ P → ∃ c ∈ C, c ∈ P)) := rfl

@[simp, grind =] lemma isJPrimeFilter_iff {j : InfSiteTopology H} {P : Set H} :
    IsJPrimeFilter j P ↔
      ⊤ ∈ P ∧ IsUpperSet P ∧ (∀ ⦃a b : H⦄, a ∈ P → b ∈ P → a ⊓ b ∈ P) ∧
        (∀ ⦃a : H⦄ ⦃C : Set H⦄, C ∈ j.covers a → a ∈ P → ∃ c ∈ C, c ∈ P) := Iff.rfl

/-- If `∅ ∈ j.covers a`, then `a ∉ P` for every `j`-prime filter `P`. -/
lemma IsJPrimeFilter.notMem_of_empty_cover {j : InfSiteTopology H} {P : Set H}
    (hP : IsJPrimeFilter j P) {a : H} (hC : ∅ ∈ j.covers a) : a ∉ P := fun ha ↦ by
  obtain ⟨_, hc, _⟩ := hP.2.2.2 hC ha; exact Set.notMem_empty _ hc
end JPrimeFilterPred

/-- Bundled `j`-prime filter (point) of a poset site `(H, j)`. -/
structure JPrimeFilter {H : Type*} [SemilatticeInf H] [OrderTop H] (j : InfSiteTopology H) where
  /-- Underlying subset of `H`. -/
  carrier : Set H
  /-- Proof that `carrier` is a `j`-prime filter. -/
  isJPrimeFilter' : IsJPrimeFilter j carrier

namespace JPrimeFilter
section APIAndTopology
variable {H : Type*} [SemilatticeInf H] [OrderTop H] {j : InfSiteTopology H}

/-- `SetLike` instance identifying a bundled `JPrimeFilter j` with its carrier subset. -/
instance instSetLike : SetLike (JPrimeFilter j) H where
  coe P := P.carrier
  coe_injective P Q h := by cases P; cases Q; congr

@[ext] lemma ext {P Q : JPrimeFilter j} (h : ∀ a, a ∈ P ↔ a ∈ Q) : P = Q := SetLike.ext h

lemma isJPrimeFilter (P : JPrimeFilter j) : IsJPrimeFilter j (P : Set H) := P.isJPrimeFilter'

@[simp] lemma top_mem (P : JPrimeFilter j) : (⊤ : H) ∈ P := P.isJPrimeFilter.1

lemma mem_of_le (P : JPrimeFilter j) {a b : H} (ha : a ∈ P) (hab : a ≤ b) : b ∈ P :=
  P.isJPrimeFilter.2.1 hab ha

lemma inf_mem (P : JPrimeFilter j) {a b : H} (ha : a ∈ P) (hb : b ∈ P) : a ⊓ b ∈ P :=
  P.isJPrimeFilter.2.2.1 ha hb

@[simp] lemma inf_mem_iff (P : JPrimeFilter j) {a b : H} : a ⊓ b ∈ P ↔ a ∈ P ∧ b ∈ P :=
  ⟨fun h ↦ ⟨P.mem_of_le h inf_le_left, P.mem_of_le h inf_le_right⟩,
    fun ⟨ha, hb⟩ ↦ P.inf_mem ha hb⟩

lemma exists_mem_of_cover (P : JPrimeFilter j) {a : H} {C : Set H}
    (hC : C ∈ j.covers a) (ha : a ∈ P) : ∃ c ∈ C, c ∈ P := P.isJPrimeFilter.2.2.2 hC ha

/-- Basic open subset `W_a = {P | a ∈ P}` associated to `a : H`. -/
def basicOpen (j : InfSiteTopology H) (a : H) : Set (JPrimeFilter j) := {P | a ∈ P}

/-- Open subset `W_U = {P | ∃ a ∈ U, a ∈ P}` associated to a `j`-ideal `U : JIdeal j`. -/
def openOfJIdeal (U : JIdeal j) : Set (JPrimeFilter j) := {P | ∃ a ∈ U, a ∈ P}

/-- Unfolding equation for `Order.JPrimeFilter.basicOpen`. -/
lemma basicOpen_def (j : InfSiteTopology H) (a : H) : basicOpen j a = {P | a ∈ P} := rfl

/-- Unfolding equation for `Order.JPrimeFilter.openOfJIdeal`. -/
lemma openOfJIdeal_def (U : JIdeal j) : openOfJIdeal U = {P | ∃ a ∈ U, a ∈ P} := rfl

@[simp, grind =] lemma mem_basicOpen {a : H} {P : JPrimeFilter j} : P ∈ basicOpen j a ↔ a ∈ P :=
  Iff.rfl

@[simp, grind =] lemma mem_openOfJIdeal {U : JIdeal j} {P : JPrimeFilter j} :
    P ∈ openOfJIdeal U ↔ ∃ a ∈ U, a ∈ P := Iff.rfl

@[simp] lemma basicOpen_top : basicOpen j (⊤ : H) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun P ↦ P.top_mem

@[simp] lemma basicOpen_inf (a b : H) : basicOpen j (a ⊓ b) = basicOpen j a ∩ basicOpen j b :=
  Set.ext fun P ↦ P.inf_mem_iff

@[simp] lemma openOfJIdeal_top : openOfJIdeal (⊤ : JIdeal j) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun P ↦ ⟨⊤, JIdeal.mem_top ⊤, P.top_mem⟩

@[simp] lemma openOfJIdeal_inf (U V : JIdeal j) :
    openOfJIdeal (U ⊓ V) = openOfJIdeal U ∩ openOfJIdeal V := by
  ext P
  exact ⟨fun ⟨a, ⟨haU, haV⟩, haP⟩ ↦ ⟨⟨a, haU, haP⟩, ⟨a, haV, haP⟩⟩,
    fun ⟨⟨a, haU, haP⟩, ⟨b, hbV, hbP⟩⟩ ↦
      ⟨a ⊓ b, ⟨U.lower inf_le_left haU, V.lower inf_le_right hbV⟩, P.inf_mem haP hbP⟩⟩

@[simp] lemma openOfJIdeal_principal (a : H) :
    openOfJIdeal (JIdeal.principal j a) = basicOpen j a := by
  ext P
  refine ⟨fun ⟨_, hx, hxP⟩ ↦ ?_, fun haP ↦ ⟨a, JIdeal.mem_principal_self a, haP⟩⟩
  obtain ⟨_, hC, hCa⟩ := JIdeal.mem_principal_iff.mp hx
  obtain ⟨c, hcC, hcP⟩ := P.exists_mem_of_cover hC hxP
  exact P.mem_of_le hcP (hCa c hcC)

/-- `openOfJIdeal` sends arbitrary suprema in `JIdeal j` to unions. -/
lemma openOfJIdeal_sSup (𝒮 : Set (JIdeal j)) :
    openOfJIdeal (sSup 𝒮) = ⋃ U ∈ 𝒮, openOfJIdeal U := by
  ext P; simp only [mem_openOfJIdeal, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨x, hx, hxP⟩ ↦ ?_, fun ⟨U, hU, a, haU, haP⟩ ↦ ⟨a, le_sSup hU haU, haP⟩⟩
  rw [JIdeal.sSup_eq_closure_biUnion] at hx
  have hlow : IsLowerSet (⋃ U ∈ 𝒮, (U : Set H)) := isLowerSet_iUnion₂ fun U _ ↦ U.isJIdeal.1
  change x ∈ (JIdeal.closure j (⋃ U ∈ 𝒮, (U : Set H)) : Set H) at hx
  rw [← JIdeal.oneStepCover_eq_closure hlow,
    JIdeal.mem_oneStepCover_iff_exists_cover_of_isLowerSet hlow] at hx
  obtain ⟨_, hC, hCsub⟩ := hx
  obtain ⟨c, hcC, hcP⟩ := P.exists_mem_of_cover hC hxP
  rcases Set.mem_iUnion₂.mp (hCsub hcC) with ⟨U, hU, hcU⟩
  exact ⟨U, hU, c, hcU, hcP⟩

/-- Canonical topology on `JPrimeFilter j`, whose open sets are `{openOfJIdeal U | U : JIdeal j}`.
-/
instance instTopologicalSpace : TopologicalSpace (JPrimeFilter j) where
  IsOpen s := ∃ U : JIdeal j, openOfJIdeal U = s
  isOpen_univ := ⟨⊤, openOfJIdeal_top⟩
  isOpen_inter := by rintro _ _ ⟨U, rfl⟩ ⟨V, rfl⟩; exact ⟨U ⊓ V, openOfJIdeal_inf U V⟩
  isOpen_sUnion S hS := by
    choose f hf using hS
    refine ⟨sSup {U : JIdeal j | ∃ s, ∃ hs : s ∈ S, f s hs = U}, ?_⟩
    rw [openOfJIdeal_sSup]; ext P
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_sUnion, exists_prop]
    exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, hP⟩ ↦ ⟨s, hs, hf s hs ▸ hP⟩,
      fun ⟨s, hs, hP⟩ ↦ ⟨f s hs, ⟨s, hs, rfl⟩, (hf s hs).symm ▸ hP⟩⟩

lemma isOpen_iff {s : Set (JPrimeFilter j)} : IsOpen s ↔ ∃ U : JIdeal j, openOfJIdeal U = s :=
  Iff.rfl

lemma isOpen_openOfJIdeal (U : JIdeal j) : IsOpen (openOfJIdeal U) := ⟨U, rfl⟩

lemma isOpen_basicOpen (a : H) : IsOpen (basicOpen j a) :=
  ⟨JIdeal.principal j a, openOfJIdeal_principal a⟩

/-- The basic opens `{basicOpen j a | a : H}` form a topological basis for `JPrimeFilter j`. -/
theorem isTopologicalBasis_basicOpen :
    TopologicalSpace.IsTopologicalBasis (Set.range (basicOpen j)) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨a, rfl⟩; exact isOpen_basicOpen a) ?_
  rintro P _ hPs ⟨U, rfl⟩; obtain ⟨a, haU, haP⟩ := hPs
  exact ⟨basicOpen j a, ⟨a, rfl⟩, haP, fun _ hQa ↦ ⟨a, haU, hQa⟩⟩

/-- Convert a `j`-prime filter `P` to a localic point `Locale.PT (JIdeal j)`. -/
def toPT (P : JPrimeFilter j) : Locale.PT (JIdeal j) :=
  JIdeal.liftFrameHom (fun a ↦ a ∈ P) (eq_true P.top_mem) (fun _ _ ↦ propext P.inf_mem_iff)
    (fun _ _ hC ↦ propext <| by
      simp only [iSup_Prop_eq, exists_prop]
      exact ⟨fun haP ↦ P.exists_mem_of_cover hC haP,
        fun ⟨_, hcC, hcP⟩ ↦ P.mem_of_le hcP (j.le_of_mem_cover hC hcC)⟩)

/-- Unfolding equation for `Order.JPrimeFilter.toPT`. -/
lemma toPT_def (P : JPrimeFilter j) : ⇑(toPT P) = fun U : JIdeal j ↦ ⨆ a ∈ U, (a ∈ P) := rfl

@[simp, grind =] lemma toPT_apply_iff (P : JPrimeFilter j) (U : JIdeal j) :
    toPT P U ↔ ∃ a ∈ U, a ∈ P := by
  change (⨆ a ∈ U, (a ∈ P)) ↔ _; simp only [iSup_Prop_eq, exists_prop]

/-- Convert a localic point `ξ : Locale.PT (JIdeal j)` to a `j`-prime filter. -/
def ofPT (ξ : Locale.PT (JIdeal j)) : JPrimeFilter j where
  carrier := {a : H | ξ (JIdeal.principal j a)}
  isJPrimeFilter' := by
    refine ⟨by rw [Set.mem_ofPred_eq, JIdeal.principal_top, map_top]; trivial,
      fun _ _ hab ha ↦ (OrderHomClass.mono ξ (JIdeal.principal_mono hab)) ha,
      fun _ _ ha hb ↦ by rw [Set.mem_ofPred_eq, JIdeal.principal_inf, map_inf]; exact ⟨ha, hb⟩,
      fun _ C hC ha ↦ ?_⟩
    have hsup : ξ (⨆ c ∈ C, JIdeal.principal j c) := by rwa [JIdeal.sSup_principal_cover hC]
    simp only [map_iSup, iSup_Prop_eq, exists_prop] at hsup
    exact hsup

/-- Unfolding equation for `Order.JPrimeFilter.ofPT`. -/
lemma ofPT_def (ξ : Locale.PT (JIdeal j)) : (ofPT ξ : Set H) = {a | ξ (JIdeal.principal j a)} := rfl

@[simp, grind =] lemma mem_ofPT_iff (ξ : Locale.PT (JIdeal j)) (a : H) :
    a ∈ ofPT ξ ↔ ξ (JIdeal.principal j a) := Iff.rfl

@[simp] lemma ofPT_toPT (P : JPrimeFilter j) : ofPT (toPT P) = P := by
  ext a; rw [mem_ofPT_iff, toPT_apply_iff]; exact Set.ext_iff.mp (openOfJIdeal_principal a) P

@[simp] lemma toPT_ofPT (ξ : Locale.PT (JIdeal j)) : toPT (ofPT ξ) = ξ := by
  ext U; rw [toPT_apply_iff]; conv_rhs => rw [← JIdeal.sSup_principal_eq U]
  simp only [map_iSup, iSup_Prop_eq, exists_prop, mem_ofPT_iff]

variable (j) in
/-- Canonical homeomorphism `JPrimeFilter j ≃ₜ Locale.PT (JIdeal j)`. -/
def homeomorphPT : JPrimeFilter j ≃ₜ Locale.PT (JIdeal j) where
  toFun := toPT
  invFun := ofPT
  left_inv := ofPT_toPT
  right_inv := toPT_ofPT
  continuous_toFun := continuous_def.mpr fun s hs ↦ by
    obtain ⟨U, rfl⟩ := (Locale.PT.isOpen_iff _ s).mp hs
    exact ⟨U, Set.ext fun P ↦ (toPT_apply_iff P U).symm⟩
  continuous_invFun := continuous_def.mpr fun s hs ↦ by
    obtain ⟨U, rfl⟩ := isOpen_iff.mp hs
    refine (Locale.PT.isOpen_iff _ _).mpr ⟨U, Set.ext fun ξ ↦ ?_⟩
    change ξ U ↔ ∃ a ∈ U, ξ (JIdeal.principal j a)
    conv_lhs => rw [← JIdeal.sSup_principal_eq U]
    simp only [map_iSup, iSup_Prop_eq, exists_prop]

/-- Unfolding equation for `Order.JPrimeFilter.homeomorphPT`. -/
lemma homeomorphPT_def (j : InfSiteTopology H) : ⇑(homeomorphPT j) = toPT := rfl

@[simp, grind =] lemma homeomorphPT_apply (P : JPrimeFilter j) : homeomorphPT j P = toPT P := rfl

@[simp, grind =] lemma homeomorphPT_symm_apply (ξ : Locale.PT (JIdeal j)) :
    (homeomorphPT j).symm ξ = ofPT ξ := rfl

/-- Evaluation formula: `homeomorphPT j P U ↔ ∃ a ∈ U, a ∈ P`. -/
theorem homeomorphPT_apply_iff (P : JPrimeFilter j) (U : JIdeal j) :
    homeomorphPT j P U ↔ ∃ a ∈ U, a ∈ P := toPT_apply_iff P U

/-- The space `JPrimeFilter j` is always `T₀`. -/
instance instT0Space : T0Space (JPrimeFilter j) := (homeomorphPT j).isEmbedding.t0Space

/-- The space `JPrimeFilter j` is always quasi-sober (hence sober). -/
instance instQuasiSober : QuasiSober (JPrimeFilter j) :=
  (homeomorphPT j).isClosedEmbedding.quasiSober
end APIAndTopology
end JPrimeFilter

/-! ### Finite-cover sites: compactness, coherence, enough points, and spectral spaces -/

namespace JIdeal
section FiniteCover
variable {H : Type*} [SemilatticeInf H] [OrderTop H] {j : InfSiteTopology H}

/-- For a finite-cover topology `j`, every `principal j a` is compact in `JIdeal j`. -/
theorem isCompactElement_principal (hj : j.IsFiniteCover) (a : H) :
    IsCompactElement (principal j a) := by
  rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]
  intro 𝒮 hle
  have ha : a ∈ sSup 𝒮 := principal_le_iff.mp hle
  rw [sSup_eq_closure_biUnion] at ha
  have hlow : IsLowerSet (⋃ U ∈ 𝒮, (U : Set H)) := isLowerSet_iUnion₂ fun U _ ↦ U.isJIdeal.1
  change a ∈ (closure j (⋃ U ∈ 𝒮, (U : Set H)) : Set H) at ha
  rw [← oneStepCover_eq_closure hlow,
    mem_oneStepCover_iff_exists_cover_of_isLowerSet hlow] at ha
  obtain ⟨C, hC, hCsub⟩ := ha
  have hCfin : C.Finite := hj hC
  classical
  have hchoice : ∀ c ∈ C, ∃ U ∈ 𝒮, c ∈ U := fun c hc ↦ by
    rcases Set.mem_iUnion₂.mp (hCsub hc) with ⟨U, hU, hcU⟩; exact ⟨U, hU, hcU⟩
  let pick : C → JIdeal j := fun c ↦ (hchoice c.val c.property).choose
  let t : Finset (JIdeal j) := hCfin.toFinset.attach.image fun c ↦
    pick ⟨c.val, hCfin.mem_toFinset.mp c.property⟩
  refine ⟨t, fun U hU ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hU with ⟨c, _, rfl⟩
    exact (hchoice c.val (hCfin.mem_toFinset.mp c.property)).choose_spec.1
  · rw [principal_le_iff]
    refine (t.sup id).mem_of_cover hC fun c hc ↦ ?_
    have hmem_t : pick ⟨c, hc⟩ ∈ t :=
      Finset.mem_image.mpr ⟨⟨c, hCfin.mem_toFinset.mpr hc⟩, Finset.mem_attach _ _, rfl⟩
    exact (Finset.le_sup (f := id) hmem_t) (hchoice c hc).choose_spec.2

/-- For a finite-cover topology `j`, `JIdeal j` is a coherent frame. -/
theorem isCoherentFrame_of_isFiniteCover (hj : j.IsFiniteCover) :
    IsCoherentFrame (JIdeal j) where
  exists_isLUB U :=
    ⟨{principal j a | a ∈ U}, by rintro _ ⟨a, _, rfl⟩; exact isCompactElement_principal hj a,
      ⟨by rintro _ ⟨_, ha, rfl⟩; exact principal_le_iff.mpr ha,
        fun _ hV a ha ↦ hV ⟨a, ha, rfl⟩ (mem_principal_self a)⟩⟩
  isCompactElement_top := principal_top (j := j) ▸ isCompactElement_principal hj ⊤
  isCompactElement_inf := by
    intro U V hU hV
    have hfin : ∀ W : JIdeal j, IsCompactElement W →
        ∃ s : Finset H, W = s.sup (principal j) := fun W hW ↦ by
      have hsup : W ≤ sSup {principal j a | a ∈ W} := fun a ha ↦
        le_sSup (s := {principal j x | x ∈ W}) ⟨a, ha, rfl⟩ (mem_principal_self a)
      obtain ⟨F, hFsub, hWF⟩ := (isCompactElement_iff_exists_le_sSup_of_le_sSup W).mp hW _ hsup
      classical
      have hch : ∀ K ∈ F, ∃ a ∈ W, principal j a = K := fun K hK ↦ hFsub hK
      let s : Finset H := F.attach.image fun K ↦ (hch K.val K.property).choose
      refine ⟨s, le_antisymm (hWF.trans (Finset.sup_le fun K hK ↦ ?_))
        (Finset.sup_le fun a ha ↦ ?_)⟩
      · have ha_mem : (hch K hK).choose ∈ s :=
          Finset.mem_image.mpr ⟨⟨K, hK⟩, Finset.mem_attach _ _, rfl⟩
        rw [id_eq, ← (hch K hK).choose_spec.2]; exact Finset.le_sup (f := principal j) ha_mem
      · rcases Finset.mem_image.mp ha with ⟨K, _, rfl⟩
        exact principal_le_iff.mpr (hch K.val K.property).choose_spec.1
    obtain ⟨s, rfl⟩ := hfin U hU; obtain ⟨t, rfl⟩ := hfin V hV; classical
    have hdist : s.sup (principal j) ⊓ t.sup (principal j) =
        s.sup fun a ↦ t.sup fun b ↦ principal j (a ⊓ b) := by
      rw [Finset.sup_inf_distrib_right]
      refine Finset.sup_congr rfl fun a _ ↦ ?_
      rw [Finset.sup_inf_distrib_left]
      exact Finset.sup_congr rfl fun b _ ↦ (principal_inf a b).symm
    rw [hdist]
    refine Finset.sup_induction IsCompactElement.bot
      (fun _ hx _ hy ↦ IsCompactElement.sup hx hy) fun a _ ↦ ?_
    exact Finset.sup_induction IsCompactElement.bot
      (fun _ hx _ hy ↦ IsCompactElement.sup hx hy) fun b _ ↦
      isCompactElement_principal hj (a ⊓ b)

/-- Separation lemma via Zorn's lemma: in a finite-cover site `(H, j)`, if `a ∉ U`, then there
exists a `j`-prime filter `P` with `a ∈ P` and `Disjoint (U : Set H) P`. -/
theorem exists_jPrimeFilter_mem_and_disjoint_of_notMem (hj : j.IsFiniteCover)
    {U : JIdeal j} {a : H} (ha : a ∉ U) :
    ∃ P : JPrimeFilter j, a ∈ P ∧ Disjoint (U : Set H) (P : Set H) := by
  let ℱ : Set (Set H) :=
    {F | a ∈ F ∧ IsUpperSet F ∧ (∀ ⦃x y : H⦄, x ∈ F → y ∈ F → x ⊓ y ∈ F) ∧ Disjoint (U : Set H) F}
  have hIci : Set.Ici a ∈ ℱ := ⟨le_rfl, IsUpperSet.Ici a, fun _ _ hx hy ↦ le_inf hx hy,
    Set.disjoint_left.mpr fun _ hxU hxa ↦ ha (U.lower hxa hxU)⟩
  have hchain : ∀ c ⊆ ℱ, IsChain (· ⊆ ·) c → ∃ ub ∈ ℱ, ∀ s ∈ c, s ⊆ ub := fun c hc hch ↦ by
    rcases c.eq_empty_or_nonempty with rfl | ⟨F₀, hF₀⟩
    · exact ⟨Set.Ici a, hIci, fun _ h ↦ False.elim h⟩
    · refine ⟨⋃₀ c, ⟨Set.mem_sUnion.mpr ⟨F₀, hF₀, (hc hF₀).1⟩,
        isUpperSet_sUnion fun F hF ↦ (hc hF).2.1, ?_, ?_⟩, fun _ hF ↦ Set.subset_sUnion_of_mem hF⟩
      · rintro _ _ ⟨F₁, hF₁, hx⟩ ⟨F₂, hF₂, hy⟩
        rcases hch.total hF₁ hF₂ with h12 | h21
        · exact Set.mem_sUnion.mpr ⟨F₂, hF₂, (hc hF₂).2.2.1 (h12 hx) hy⟩
        · exact Set.mem_sUnion.mpr ⟨F₁, hF₁, (hc hF₁).2.2.1 hx (h21 hy)⟩
      · exact Set.disjoint_sUnion_right.mpr fun F hF ↦ (hc hF).2.2.2
  obtain ⟨P, hP_mem, hP_max⟩ := zorn_subset ℱ hchain
  have htop : (⊤ : H) ∈ P := hP_mem.2.1 le_top hP_mem.1
  have hP_prime : IsJPrimeFilter j P := by
    refine ⟨htop, hP_mem.2.1, hP_mem.2.2.1, fun x C hC hxP ↦ ?_⟩
    by_contra! hnot
    have hdisj_of : ∀ c ∈ C, ∃ b ∈ P, b ⊓ c ∈ U := fun c hc ↦ by
      let G : Set H := {y : H | ∃ b ∈ P, b ⊓ c ≤ y}
      have hPG : P ⊆ G := fun b hb ↦ ⟨b, hb, inf_le_left⟩
      have hG_not : G ∉ ℱ := fun hG ↦ hnot c hc (hP_max hG hPG ⟨⊤, htop, by simp⟩)
      have hnot_d : ¬ Disjoint (U : Set H) G := fun hd ↦ hG_not ⟨hPG hP_mem.1,
        fun _ _ hyz ⟨b, hb, hby⟩ ↦ ⟨b, hb, hby.trans hyz⟩,
        fun _ _ ⟨b₁, hb₁, hy⟩ ⟨b₂, hb₂, hz⟩ ↦ ⟨b₁ ⊓ b₂, hP_mem.2.2.1 hb₁ hb₂,
          le_inf ((inf_le_inf_right c inf_le_left).trans hy)
            ((inf_le_inf_right c inf_le_right).trans hz)⟩, hd⟩
      obtain ⟨_, hyU, b, hbP, hbc⟩ := Set.not_disjoint_iff.mp hnot_d
      exact ⟨b, hbP, U.lower hbc hyU⟩
    classical
    let s : Finset H := (hj hC).toFinset
    have hs_mem : ∀ c ∈ s, ∃ b ∈ P, b ⊓ c ∈ U := fun c hc ↦ hdisj_of c ((hj hC).mem_toFinset.mp hc)
    let pick : H → H := fun c ↦ if hc : c ∈ s then (hs_mem c hc).choose else ⊤
    have hex_inf : ∀ t : Finset H, (∀ c ∈ t, pick c ∈ P) → ∃ b₀ ∈ P, ∀ c ∈ t, b₀ ≤ pick c := by
      intro t; induction t using Finset.induction_on with
      | empty => intro _; exact ⟨⊤, htop, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
      | insert c r _ ih =>
        intro ht
        obtain ⟨b₁, hb₁P, hb₁r⟩ := ih fun d hd ↦ ht d (Finset.mem_insert_of_mem hd)
        refine ⟨pick c ⊓ b₁, hP_mem.2.2.1 (ht c (Finset.mem_insert_self c r)) hb₁P, fun d hd ↦ ?_⟩
        rcases Finset.mem_insert.mp hd with rfl | hdr
        · exact inf_le_left
        · exact inf_le_right.trans (hb₁r d hdr)
    obtain ⟨b₀, hb₀_P, hb₀_le⟩ := hex_inf s fun c hc ↦ by
      dsimp only [pick]; rw [dite_eq_left_of_eq_true (eq_true hc)]
      exact (hs_mem c hc).choose_spec.1
    have hcov_U : (fun c ↦ b₀ ⊓ c) '' C ⊆ (U : Set H) := by
      rintro _ ⟨c, hcC, rfl⟩
      have hcs : c ∈ s := (hj hC).mem_toFinset.mpr hcC
      have hmemU : pick c ⊓ c ∈ U := by
        dsimp only [pick]; rw [dite_eq_left_of_eq_true (eq_true hcs)]
        exact (hs_mem c hcs).choose_spec.2
      exact U.lower (inf_le_inf_right c (hb₀_le c hcs)) hmemU
    exact Set.disjoint_left.mp hP_mem.2.2.2
      (U.mem_of_cover (j.image_inf_left_mem_covers hC) hcov_U) (hP_mem.2.2.1 hb₀_P hxP)
  exact ⟨⟨P, hP_prime⟩, hP_mem.1, hP_mem.2.2.2⟩

/-- **Enough points (spatiality)**: for every finite-cover topology `j`, `JIdeal j` is spatial. -/
theorem isSpatial_of_isFiniteCover (hj : j.IsFiniteCover) : Order.IsSpatial (JIdeal j) where
  exists_pt_of_not_le {U V} hUV := by
    obtain ⟨a, haU, haV⟩ := Set.not_subset.mp hUV
    obtain ⟨P, haP, hdisj⟩ := exists_jPrimeFilter_mem_and_disjoint_of_notMem hj haV
    refine ⟨JPrimeFilter.toPT P, (JPrimeFilter.toPT_apply_iff P U).mpr ⟨a, haU, haP⟩, ?_⟩
    rw [JPrimeFilter.toPT_apply_iff]
    rintro ⟨_, hbV, hbP⟩; exact Set.disjoint_left.mp hdisj hbV hbP

/-- For a finite-cover topology `j`, `JIdeal j ≃o TopologicalSpace.Opens (JPrimeFilter j)`. -/
noncomputable def orderIsoOpens (hj : j.IsFiniteCover) :
    JIdeal j ≃o TopologicalSpace.Opens (JPrimeFilter j) :=
  let _ : Order.IsSpatial (JIdeal j) := isSpatial_of_isFiniteCover hj
  (Locale.spatialOpenOrderIso (JIdeal j)).trans
    { toFun := fun O ↦ ⟨(JPrimeFilter.homeomorphPT j) ⁻¹' (O : Set _),
        O.isOpen.preimage (JPrimeFilter.homeomorphPT j).continuous⟩
      invFun := fun O ↦ ⟨(JPrimeFilter.homeomorphPT j).symm ⁻¹' (O : Set _),
        O.isOpen.preimage (JPrimeFilter.homeomorphPT j).continuous_symm⟩
      left_inv := fun O ↦ by ext ξ; simp
      right_inv := fun O ↦ by ext P; simp
      map_rel_iff' := fun {O₁ O₂} ↦ by
        change ((JPrimeFilter.homeomorphPT j) ⁻¹' (O₁ : Set _)) ⊆
            (JPrimeFilter.homeomorphPT j) ⁻¹' (O₂ : Set _) ↔ O₁ ≤ O₂
        exact ⟨fun h ξ hξ ↦ by
          have := @h ((JPrimeFilter.homeomorphPT j).symm ξ) (by simpa using hξ)
          simpa using this, fun h _ hP ↦ h hP⟩ }

@[simp] lemma coe_orderIsoOpens_apply (hj : j.IsFiniteCover) (U : JIdeal j) :
    ((orderIsoOpens hj U : TopologicalSpace.Opens (JPrimeFilter j)) :
      Set (JPrimeFilter j)) = JPrimeFilter.openOfJIdeal U := by
  ext P; change (JPrimeFilter.homeomorphPT j P) U ↔ _; exact JPrimeFilter.homeomorphPT_apply_iff P U
end FiniteCover
end JIdeal

namespace JPrimeFilter
section Spectral
variable {H : Type*} [SemilatticeInf H] [OrderTop H] {j : InfSiteTopology H}

/-- For a finite-cover topology `j`, every basic open `basicOpen j a` is compact. -/
theorem isCompact_basicOpen (hj : j.IsFiniteCover) (a : H) : IsCompact (basicOpen j a) := by
  rw [isCompact_iff_finite_subcover]
  intro ι U hUo hUcov
  have hUideal : ∀ i : ι, ∃ V : JIdeal j, openOfJIdeal V = U i := fun i ↦ isOpen_iff.mp (hUo i)
  classical
  let V : ι → JIdeal j := fun i ↦ (hUideal i).choose
  have hVeq : ∀ i, openOfJIdeal (V i) = U i := fun i ↦ (hUideal i).choose_spec
  have hle : JIdeal.principal j a ≤ ⨆ i : ι, V i := by
    have _ : Order.IsSpatial (JIdeal j) := JIdeal.isSpatial_of_isFiniteCover hj
    refine Order.IsSpatial.le_of_forall_pt fun ξ hξ ↦ ?_
    have haP : ofPT ξ ∈ basicOpen j a := (mem_ofPT_iff ξ a).mpr hξ
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hUcov haP)
    rw [← hVeq i, mem_openOfJIdeal] at hi
    obtain ⟨b, hbVi, hbP⟩ := hi
    have hξVi : ξ (V i) := by rw [← toPT_ofPT ξ, toPT_apply_iff]; exact ⟨b, hbVi, hbP⟩
    exact OrderHomClass.mono ξ (le_iSup V i) hξVi
  obtain ⟨F, hFsub, hFle⟩ := (isCompactElement_iff_exists_le_sSup_of_le_sSup
    (JIdeal.principal j a)).mp (JIdeal.isCompactElement_principal hj a) (Set.range V)
    (by rwa [sSup_range])
  have hFpick : ∀ W ∈ F, ∃ i : ι, V i = W := fun W hW ↦ hFsub hW
  let t : Finset ι := F.attach.image fun W ↦ (hFpick W.val W.property).choose
  refine ⟨t, fun P haP ↦ ?_⟩
  have hP_sup : toPT P (F.sup id) := OrderHomClass.mono (toPT P) hFle
    ((toPT_apply_iff P _).mpr ⟨a, JIdeal.mem_principal_self a, haP⟩)
  rw [Finset.sup_id_eq_sSup, map_sSup, sSup_Prop_eq] at hP_sup
  obtain ⟨_, ⟨W, hWF, rfl⟩, hPW⟩ := hP_sup
  refine Set.mem_iUnion₂.mpr ⟨(hFpick W hWF).choose,
    Finset.mem_image.mpr ⟨⟨W, hWF⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
  rw [← hVeq _, (hFpick W hWF).choose_spec, mem_openOfJIdeal]
  exact (toPT_apply_iff P W).mp hPW

/-- **Spectral Space Theorem**: for every finite-cover topology `j`, `JPrimeFilter j` is a
`SpectralSpace`. -/
theorem spectralSpace_of_isFiniteCover (hj : j.IsFiniteCover) :
    SpectralSpace (JPrimeFilter j) where
  toT0Space := instT0Space
  toQuasiSober := instQuasiSober
  toCompactSpace := ⟨basicOpen_top (j := j) ▸ isCompact_basicOpen hj ⊤⟩
  toPrespectralSpace :=
    PrespectralSpace.of_isTopologicalBasis' isTopologicalBasis_basicOpen (isCompact_basicOpen hj)
  toQuasiSeparatedSpace :=
    QuasiSeparatedSpace.of_isTopologicalBasis isTopologicalBasis_basicOpen fun a b ↦ by
      rw [← basicOpen_inf]; exact isCompact_basicOpen hj (a ⊓ b)
end Spectral
end JPrimeFilter

/-! ### Functoriality along site morphisms -/

/-- A morphism of poset sites `f : (H₁, j₁) → (H₂, j₂)` preserves `⊤`, `⊓`, and covers. -/
structure InfSiteHom {H₁ H₂ : Type*} [SemilatticeInf H₁] [OrderTop H₁]
    [SemilatticeInf H₂] [OrderTop H₂]
    (j₁ : InfSiteTopology H₁) (j₂ : InfSiteTopology H₂) where
  /-- Underlying function `H₁ → H₂`. -/
  toFun : H₁ → H₂
  /-- Preservation of the top element. -/
  map_top' : toFun ⊤ = ⊤
  /-- Preservation of binary meets. -/
  map_inf' : ∀ a b : H₁, toFun (a ⊓ b) = toFun a ⊓ toFun b
  /-- Preservation of covers. -/
  map_cover' : ∀ ⦃a : H₁⦄ ⦃C : Set H₁⦄, C ∈ j₁.covers a → toFun '' C ∈ j₂.covers (toFun a)

namespace InfSiteHom
section API
variable {H₁ H₂ : Type*} [SemilatticeInf H₁] [OrderTop H₁] [SemilatticeInf H₂] [OrderTop H₂]
  {j₁ : InfSiteTopology H₁} {j₂ : InfSiteTopology H₂}

/-- `FunLike` instance for `Order.InfSiteHom`. -/
instance instFunLike : FunLike (InfSiteHom j₁ j₂) H₁ H₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] lemma ext {f g : InfSiteHom j₁ j₂} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

@[simp] lemma map_top (f : InfSiteHom j₁ j₂) : f ⊤ = ⊤ := f.map_top'

@[simp] lemma map_inf (f : InfSiteHom j₁ j₂) (a b : H₁) : f (a ⊓ b) = f a ⊓ f b := f.map_inf' a b

lemma monotone (f : InfSiteHom j₁ j₂) : Monotone f := fun a b hab ↦ by
  have := f.map_inf a b; rw [inf_eq_left.mpr hab] at this; exact this ▸ inf_le_right

lemma map_cover (f : InfSiteHom j₁ j₂) {a : H₁} {C : Set H₁} (hC : C ∈ j₁.covers a) :
    f '' C ∈ j₂.covers (f a) := f.map_cover' hC

/-- The frame homomorphism `JIdeal j₁ → JIdeal j₂` induced by a site morphism `f`. -/
def mapJIdeal (f : InfSiteHom j₁ j₂) : FrameHom (JIdeal j₁) (JIdeal j₂) :=
  JIdeal.liftFrameHom (fun a ↦ JIdeal.principal j₂ (f a))
    (by rw [f.map_top, JIdeal.principal_top]) (fun a b ↦ by rw [f.map_inf, JIdeal.principal_inf])
    (fun _ _ hC ↦ by
      rw [← JIdeal.sSup_principal_cover (f.map_cover hC)]
      exact le_antisymm
        (iSup₂_le fun _ ⟨c, hc, hEq⟩ ↦ hEq ▸ le_biSup (fun x ↦ JIdeal.principal j₂ (f x)) hc)
        (iSup₂_le fun c hc ↦ le_biSup (fun y ↦ JIdeal.principal j₂ y) ⟨c, hc, rfl⟩))

/-- Unfolding equation for `Order.InfSiteHom.mapJIdeal`. -/
lemma mapJIdeal_def (f : InfSiteHom j₁ j₂) :
    ⇑(f.mapJIdeal) = fun U : JIdeal j₁ ↦ ⨆ a ∈ U, JIdeal.principal j₂ (f a) := rfl

@[simp] lemma mapJIdeal_principal (f : InfSiteHom j₁ j₂) (a : H₁) :
    f.mapJIdeal (JIdeal.principal j₁ a) = JIdeal.principal j₂ (f a) :=
  JIdeal.liftFrameHom_principal _ _ _ _ a

/-- The contravariant pullback map `JPrimeFilter j₂ → JPrimeFilter j₁` induced by `f`. -/
def comapJPrimeFilter (f : InfSiteHom j₁ j₂) (P : JPrimeFilter j₂) : JPrimeFilter j₁ where
  carrier := f ⁻¹' (P : Set H₂)
  isJPrimeFilter' := by
    refine ⟨by rw [Set.mem_preimage, f.map_top]; exact P.top_mem,
      fun _ _ hab ha ↦ P.mem_of_le ha (f.monotone hab),
      fun _ _ ha hb ↦ by rw [Set.mem_preimage, f.map_inf]; exact P.inf_mem ha hb,
      fun _ _ hC ha ↦ ?_⟩
    obtain ⟨_, ⟨c, hcC, rfl⟩, hcP⟩ := P.exists_mem_of_cover (f.map_cover hC) ha
    exact ⟨c, hcC, hcP⟩

/-- Unfolding equation for `Order.InfSiteHom.comapJPrimeFilter`. -/
lemma comapJPrimeFilter_def (f : InfSiteHom j₁ j₂) (P : JPrimeFilter j₂) :
    (f.comapJPrimeFilter P : Set H₁) = f ⁻¹' (P : Set H₂) := rfl

@[simp, grind =] lemma mem_comapJPrimeFilter (f : InfSiteHom j₁ j₂) (P : JPrimeFilter j₂)
    (a : H₁) : a ∈ f.comapJPrimeFilter P ↔ f a ∈ P := Iff.rfl

@[simp] lemma preimage_basicOpen_comapJPrimeFilter (f : InfSiteHom j₁ j₂) (a : H₁) :
    f.comapJPrimeFilter ⁻¹' JPrimeFilter.basicOpen j₁ a = JPrimeFilter.basicOpen j₂ (f a) := rfl

/-- The pullback map `f.comapJPrimeFilter` is continuous. -/
theorem continuous_comapJPrimeFilter (f : InfSiteHom j₁ j₂) : Continuous f.comapJPrimeFilter := by
  refine continuous_def.mpr fun s hs ↦ ?_
  rw [JPrimeFilter.isTopologicalBasis_basicOpen.isOpen_iff] at hs
  rw [isOpen_iff_forall_mem_open]
  intro P hP
  obtain ⟨_, ⟨a, rfl⟩, haP, has⟩ := hs (f.comapJPrimeFilter P) hP
  exact ⟨JPrimeFilter.basicOpen j₂ (f a), fun _ hQ ↦ has hQ,
    JPrimeFilter.isOpen_basicOpen (f a), haP⟩

/-- For finite-cover sites `j₁` and `j₂`, `f.comapJPrimeFilter` is a spectral map. -/
theorem isSpectralMap_comapJPrimeFilter (f : InfSiteHom j₁ j₂)
    (hj₁ : j₁.IsFiniteCover) (hj₂ : j₂.IsFiniteCover) :
    IsSpectralMap f.comapJPrimeFilter := by
  refine ⟨f.continuous_comapJPrimeFilter, fun s hs_open hs_comp ↦ ?_⟩
  obtain ⟨t, ht_fin, rfl⟩ := (isCompact_open_iff_eq_finite_iUnion_of_isTopologicalBasis
    (JPrimeFilter.basicOpen j₁) JPrimeFilter.isTopologicalBasis_basicOpen
    (JPrimeFilter.isCompact_basicOpen hj₁) s).mp ⟨hs_comp, hs_open⟩
  rw [Set.preimage_iUnion₂]
  exact ht_fin.isCompact_biUnion fun a _ ↦ JPrimeFilter.isCompact_basicOpen hj₂ (f a)
end API
end InfSiteHom

/-! ### Finite-sup topology on bounded distributive lattices -/

section FiniteSupTopology
variable (D : Type*) [DistribLattice D] [BoundedOrder D]

/-- The *finite-sup* Grothendieck topology `j_f` on a bounded distributive lattice `D`: a subset
`C ⊆ D` covers `a` if and only if `C` is finite and `IsLUB C a`. -/
def finiteSupTopology : InfSiteTopology D where
  covers a := {C : Set D | C.Finite ∧ IsLUB C a}
  le_of_mem_cover := fun _ _ hC _ hc ↦ hC.2.1 hc
  singleton_mem_covers a := ⟨Set.finite_singleton a, isLUB_singleton⟩
  biUnion_mem_covers := by
    intro _ _ _ hC hD'
    refine ⟨hC.1.biUnion fun c hc ↦ (hD' c hc).1, fun _ hy ↦ ?_, fun _ hu ↦ ?_⟩
    · rcases Set.mem_iUnion₂.mp hy with ⟨c, hcC, hyD⟩
      exact ((hD' c hcC).2.1 hyD).trans (hC.2.1 hcC)
    · exact hC.2.2 fun c hcC ↦ (hD' c hcC).2.2 fun _ hyD ↦ hu (Set.mem_iUnion₂.mpr ⟨c, hcC, hyD⟩)
  image_inf_mem_covers := by
    intro a b C hC
    refine ⟨hC.1.image _,
      fun _ ⟨_, hcC, hEq⟩ ↦ hEq ▸ inf_le_inf_right b (hC.2.1 hcC), fun u hu ↦ ?_⟩
    classical
    let s : Finset D := hC.1.toFinset
    have hs_lub : s.sup id = a :=
      le_antisymm (Finset.sup_le fun _ hc ↦ hC.2.1 (hC.1.mem_toFinset.mp hc))
        (hC.2.2 fun _ hc ↦ Finset.le_sup (f := id) (hC.1.mem_toFinset.mpr hc))
    rw [← hs_lub, Finset.sup_inf_distrib_right]
    exact Finset.sup_le fun c hc ↦ hu ⟨c, hC.1.mem_toFinset.mp hc, rfl⟩

/-- Unfolding equation for `Order.finiteSupTopology`. -/
lemma finiteSupTopology_covers_def (a : D) :
    (finiteSupTopology D).covers a = {C : Set D | C.Finite ∧ IsLUB C a} := rfl

variable {D}
@[simp, grind =] lemma mem_finiteSupTopology_covers {a : D} {C : Set D} :
    C ∈ (finiteSupTopology D).covers a ↔ C.Finite ∧ IsLUB C a := Iff.rfl

lemma empty_mem_finiteSupTopology_covers_bot :
    (∅ : Set D) ∈ (finiteSupTopology D).covers ⊥ := ⟨Set.finite_empty, isLUB_empty⟩

/-- The finite-sup topology on a bounded distributive lattice is subcanonical. -/
theorem isSubcanonical_finiteSupTopology : (finiteSupTopology D).IsSubcanonical :=
  fun _ _ hC ↦ hC.2

/-- The finite-sup topology on a bounded distributive lattice is a finite-cover topology. -/
theorem isFiniteCover_finiteSupTopology : (finiteSupTopology D).IsFiniteCover :=
  fun _ _ hC ↦ hC.1

/-- `U ⊆ D` is a `finiteSupTopology D`-ideal if and only if `Order.IsIdeal U`. -/
theorem isJIdeal_finiteSupTopology_iff {U : Set D} :
    IsJIdeal (finiteSupTopology D) U ↔ Order.IsIdeal U := by
  refine ⟨fun hU ↦ ⟨hU.1, ⟨⊥, hU.mem_of_empty_cover empty_mem_finiteSupTopology_covers_bot⟩,
    fun x hx y hy ↦ ⟨x ⊔ y, hU.mem_of_cover ⟨Set.toFinite _, isLUB_pair⟩ (Set.pair_subset hx hy),
      le_sup_left, le_sup_right⟩⟩, fun hU ↦ ⟨hU.IsLowerSet, fun a C hC hCU ↦ ?_⟩⟩
  classical
  let s : Finset D := hC.1.toFinset
  have hs_lub : s.sup id = a :=
    le_antisymm (Finset.sup_le fun _ hc ↦ hC.2.1 (hC.1.mem_toFinset.mp hc))
      (hC.2.2 fun _ hc ↦ Finset.le_sup (f := id) (hC.1.mem_toFinset.mpr hc))
  rw [← hs_lub]
  have hbot : (⊥ : D) ∈ U := let ⟨_, hu⟩ := hU.Nonempty; hU.IsLowerSet bot_le hu
  have hsup : ∀ x ∈ U, ∀ y ∈ U, x ⊔ y ∈ U := fun x hx y hy ↦
    let ⟨_, hz, hxz, hyz⟩ := hU.Directed x hx y hy; hU.IsLowerSet (sup_le hxz hyz) hz
  have hfin : ∀ t : Finset D, (∀ c ∈ t, c ∈ U) → t.sup id ∈ U := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simpa using hbot
    | insert c r _ ih =>
      intro ht; rw [Finset.sup_insert, id_eq]
      exact hsup c (ht c (Finset.mem_insert_self c r)) _
        (ih fun d hd ↦ ht d (Finset.mem_insert_of_mem hd))
  exact hfin s fun c hc ↦ hCU (hC.1.mem_toFinset.mp hc)

variable (D) in
/-- Order isomorphism between `JIdeal (finiteSupTopology D)` and `Order.Ideal D`. -/
def JIdeal.orderIsoIdealFiniteSup : JIdeal (finiteSupTopology D) ≃o Order.Ideal D where
  toFun U := (isJIdeal_finiteSupTopology_iff.mp U.isJIdeal).toIdeal
  invFun I := ⟨I, isJIdeal_finiteSupTopology_iff.mpr I.isIdeal⟩
  left_inv _ := JIdeal.ext fun _ ↦ Iff.rfl
  right_inv _ := Order.Ideal.ext rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =] lemma JIdeal.mem_orderIsoIdealFiniteSup_iff
    (U : JIdeal (finiteSupTopology D)) (a : D) :
    a ∈ JIdeal.orderIsoIdealFiniteSup D U ↔ a ∈ U := Iff.rfl

@[simp, grind =] lemma JIdeal.mem_orderIsoIdealFiniteSup_symm_iff
    (I : Order.Ideal D) (a : D) :
    a ∈ (JIdeal.orderIsoIdealFiniteSup D).symm I ↔ a ∈ I := Iff.rfl

/-- `P ⊆ D` is a `finiteSupTopology D`-prime filter iff it is a prime filter of `D`. -/
theorem isJPrimeFilter_finiteSupTopology_iff {P : Set D} :
    IsJPrimeFilter (finiteSupTopology D) P ↔
      ∃ (F : Order.PFilter D), (F : Set D) = P ∧ F.IsPrime := by
  refine ⟨fun hP ↦ ?_, fun ⟨F, hFP, hFprime⟩ ↦ ?_⟩
  · have hfilt : Order.IsPFilter P := Order.IsPFilter.of_def ⟨⊤, hP.1⟩
      (fun x hx y hy ↦ ⟨x ⊓ y, hP.2.2.1 hx hy, inf_le_left, inf_le_right⟩)
      (fun hxy hx ↦ hP.2.1 hxy hx)
    refine ⟨hfilt.toPFilter, rfl, ⟨isJIdeal_finiteSupTopology_iff.mp ⟨hP.2.1.compl,
      fun _ _ hC hCsub haP ↦ let ⟨_, hcC, hcP⟩ := hP.2.2.2 hC haP; hCsub hcC hcP⟩⟩⟩
  · subst hFP
    have hcompl := isJIdeal_finiteSupTopology_iff.mpr hFprime.compl_ideal
    refine ⟨F.top_mem, fun _ _ hxy hx ↦ F.mem_of_le hxy hx,
      fun _ _ ha hb ↦ F.inf_mem ha hb, fun _ _ hC ha ↦ ?_⟩
    by_contra! hnot; exact hcompl.mem_of_cover hC (fun _ hc ↦ hnot _ hc) ha

variable (D) in
/-- Equivalence between `JPrimeFilter (finiteSupTopology D)` and prime filters of `D`. -/
def JPrimeFilter.equivPrimePFilterFiniteSup :
    JPrimeFilter (finiteSupTopology D) ≃ {F : Order.PFilter D // F.IsPrime} where
  toFun P :=
    ⟨Order.IsPFilter.toPFilter (Order.IsPFilter.of_def ⟨⊤, P.top_mem⟩
      (fun x hx y hy ↦ ⟨x ⊓ y, P.inf_mem hx hy, inf_le_left, inf_le_right⟩)
      (fun hxy hx ↦ P.mem_of_le hx hxy)),
      ⟨isJIdeal_finiteSupTopology_iff.mp ⟨P.isJPrimeFilter.2.1.compl, fun _ _ hC hsub ha ↦
        let ⟨_, hcC, hcP⟩ := P.exists_mem_of_cover hC ha; hsub hcC hcP⟩⟩⟩
  invFun F := ⟨F.val, isJPrimeFilter_finiteSupTopology_iff.mpr ⟨F.val, rfl, F.property⟩⟩
  left_inv _ := JPrimeFilter.ext fun _ ↦ Iff.rfl
  right_inv _ := Subtype.ext (SetLike.coe_injective rfl)

@[simp, grind =] lemma JPrimeFilter.mem_equivPrimePFilterFiniteSup_iff
    (P : JPrimeFilter (finiteSupTopology D)) (a : D) :
    a ∈ (JPrimeFilter.equivPrimePFilterFiniteSup D P).val ↔ a ∈ P := Iff.rfl

@[simp, grind =] lemma JPrimeFilter.mem_equivPrimePFilterFiniteSup_symm_iff
    (F : {F : Order.PFilter D // F.IsPrime}) (a : D) :
    a ∈ (JPrimeFilter.equivPrimePFilterFiniteSup D).symm F ↔ a ∈ F.val := Iff.rfl

/-- `JPrimeFilter (finiteSupTopology D)` is a `SpectralSpace`. -/
instance JPrimeFilter.instSpectralSpaceFiniteSup :
    SpectralSpace (JPrimeFilter (finiteSupTopology D)) :=
  JPrimeFilter.spectralSpace_of_isFiniteCover isFiniteCover_finiteSupTopology
end FiniteSupTopology

/-! ### Non-vacuity, non-tautology, and source-erratum witnesses -/

section Witnesses

/-- Positive witness: `Bool` carries `finiteSupTopology Bool` with prime filter `{true}`. -/
theorem exists_jPrimeFilter_finiteSupTopology_bool :
    ∃ P : JPrimeFilter (finiteSupTopology Bool), (true : Bool) ∈ P ∧ (false : Bool) ∉ P := by
  have hP : IsJPrimeFilter (finiteSupTopology Bool) ({true} : Set Bool) := by
    refine ⟨Set.mem_singleton true, fun _ y hxy hx ↦ ?_,
      fun _ _ hx hy ↦ ?_, fun _ _ hC ha ↦ ?_⟩
    · rcases Set.mem_singleton_iff.mp hx with rfl
      cases y with | false => exact absurd hxy (by decide) | true => exact Set.mem_singleton true
    · rcases Set.mem_singleton_iff.mp hx with rfl
      rcases Set.mem_singleton_iff.mp hy with rfl; exact Set.mem_singleton true
    · rcases Set.mem_singleton_iff.mp ha with rfl; by_contra! hnot
      exact absurd (hC.2.2 fun c hc ↦ by cases c with
        | false => exact le_rfl
        | true => exact False.elim (hnot true hc (Set.mem_singleton true)) : (true : Bool) ≤ false)
        (by decide)
  exact ⟨⟨{true}, hP⟩, Set.mem_singleton true,
    fun h ↦ absurd (Set.mem_singleton_iff.mp h) (by decide)⟩

/-- Negative witness for `IsJIdeal` on `Bool`: `{true}` is not a `finiteSupTopology Bool`-ideal. -/
theorem not_isJIdeal_singleton_true_bool :
    ¬ IsJIdeal (finiteSupTopology Bool) ({true} : Set Bool) :=
  fun h ↦ (by decide : (false : Bool) ≠ true) (h.1 (by decide) (Set.mem_singleton true))

/-- Negative witness for `IsJPrimeFilter` on `Bool`: `Set.univ` is not a prime filter. -/
theorem not_isJPrimeFilter_univ_bool :
    ¬ IsJPrimeFilter (finiteSupTopology Bool) (Set.univ : Set Bool) :=
  fun h ↦ h.notMem_of_empty_cover (a := false) empty_mem_finiteSupTopology_covers_bot
    (Set.mem_univ false)

/-- Chaotic Grothendieck topology on `H`, where every subset of `Set.Iic a` covers `a`. -/
def chaoticTopology (H : Type*) [SemilatticeInf H] [OrderTop H] : InfSiteTopology H where
  covers a := {C : Set H | ∀ c ∈ C, c ≤ a}
  le_of_mem_cover := fun _ _ hC _ hc ↦ hC _ hc
  singleton_mem_covers := fun _ _ hc ↦ (Set.mem_singleton_iff.mp hc).le
  biUnion_mem_covers := fun _ _ _ hC hD _ hy ↦ by
    rcases Set.mem_iUnion₂.mp hy with ⟨c, hc, hyD⟩; exact (hD c hc _ hyD).trans (hC c hc)
  image_inf_mem_covers := fun _ _ _ hC _ ⟨c, hc, hEq⟩ ↦ hEq ▸ inf_le_inf_right _ (hC c hc)

/-- Negative witness for `IsSubcanonical`: `chaoticTopology Bool` is not subcanonical. -/
theorem not_isSubcanonical_chaoticTopology_bool : ¬ (chaoticTopology Bool).IsSubcanonical := by
  intro h
  have hcov : (∅ : Set Bool) ∈ (chaoticTopology Bool).covers true := fun _ hx ↦ False.elim hx
  exact absurd ((h hcov).2 fun _ hx ↦ False.elim hx : (true : Bool) ≤ false) (by decide)

/-- Negative witness for `IsFiniteCover`: `chaoticTopology (WithTop ℕ)` fails `IsFiniteCover`. -/
theorem not_isFiniteCover_chaoticTopology_withTopNat :
    ¬ (chaoticTopology (WithTop ℕ)).IsFiniteCover := fun h ↦
  (Set.infinite_range_of_injective WithTop.coe_injective)
    (h (a := (⊤ : WithTop ℕ)) fun _ _ ↦ le_top)

/-- A finite-cover Grothendieck topology on `Bool × Bool` whose covers are singletons together with
`{(false, false)}` covering `(false, true)`. -/
def erratumTopologyBoolProd : InfSiteTopology (Bool × Bool) where
  covers a := if a = (false, true) then {{(false, true)}, {(false, false)}} else {{a}}
  le_of_mem_cover := by
    intro a C hC c hc; by_cases ha : a = (false, true)
    · subst ha; simp only [↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hC
      rcases hC with rfl | rfl
      · exact (Set.mem_singleton_iff.mp hc).le
      · rw [Set.mem_singleton_iff.mp hc]; decide
    · simp only [ha, ↓reduceIte, Set.mem_singleton_iff] at hC; subst hC
      exact (Set.mem_singleton_iff.mp hc).le
  singleton_mem_covers a := by by_cases ha : a = (false, true) <;> simp [ha]
  biUnion_mem_covers := by
    intro a C D hC hD; by_cases ha : a = (false, true)
    · subst ha; simp only [↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hC ⊢
      rcases hC with rfl | rfl
      · simpa using hD (false, true) (Set.mem_singleton _)
      · have h0 := hD (false, false) (Set.mem_singleton _)
        have hne : ((false, false) : Bool × Bool) ≠ (false, true) := by decide
        simp only [hne, ↓reduceIte, Set.mem_singleton_iff] at h0; simp [h0]
    · simp only [ha, ↓reduceIte, Set.mem_singleton_iff] at hC ⊢; subst hC
      have ha' := hD a (Set.mem_singleton a)
      simp only [ha, ↓reduceIte, Set.mem_singleton_iff] at ha'; simp [ha']
  image_inf_mem_covers := by
    intro a b C hC; by_cases ha : a = (false, true)
    · subst ha; simp only [↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hC
      rcases hC with rfl | rfl
      · simp only [Set.image_singleton]
        by_cases hb : ((false, true) ⊓ b : Bool × Bool) = (false, true) <;> simp [hb]
      · simp only [Set.image_singleton]; rcases b with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp
    · simp only [ha, ↓reduceIte, Set.mem_singleton_iff] at hC; subst hC
      simp only [Set.image_singleton]
      by_cases hab : a ⊓ b = (false, true) <;> simp [hab]

/-- `Order.erratumTopologyBoolProd` is a finite-cover Grothendieck topology. -/
theorem isFiniteCover_erratumTopologyBoolProd : erratumTopologyBoolProd.IsFiniteCover := by
  intro a C hC; by_cases ha : a = (false, true)
  · subst ha; simp only [erratumTopologyBoolProd, ↓reduceIte, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hC
    rcases hC with rfl | rfl <;> exact Set.finite_singleton _
  · simp only [erratumTopologyBoolProd, ha, ↓reduceIte, Set.mem_singleton_iff] at hC
    rw [hC]; exact Set.finite_singleton _

/-- **Source erratum counterexample**: on `Bool × Bool` with
the finite-cover topology `erratumTopologyBoolProd`, `S = {(true, false)}` has `oneStepCover`
failing the sheaf axiom. -/
theorem not_isJIdeal_oneStepCover_erratum :
    ¬ IsJIdeal erratumTopologyBoolProd
      (JIdeal.oneStepCover erratumTopologyBoolProd ({(true, false)} : Set (Bool × Bool))) := by
  intro hJ
  have h0_mem : ((false, false) : Bool × Bool) ∈
      JIdeal.oneStepCover erratumTopologyBoolProd {(true, false)} :=
    ⟨(true, false), {(true, false)}, erratumTopologyBoolProd.singleton_mem_covers _,
      Set.Subset.rfl, by decide⟩
  have hcov : ({(false, false)} : Set (Bool × Bool)) ∈
      erratumTopologyBoolProd.covers (false, true) := by simp [erratumTopologyBoolProd]
  rcases hJ.mem_of_cover hcov (Set.singleton_subset_iff.mpr h0_mem) with ⟨u, C, hCu, hCsub, hle⟩
  by_cases hu : u = (false, true)
  · subst hu; simp only [erratumTopologyBoolProd, ↓reduceIte, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hCu
    rcases hCu with rfl | rfl <;> exact absurd (Set.singleton_subset_iff.mp hCsub) (by decide)
  · simp only [erratumTopologyBoolProd, hu, ↓reduceIte, Set.mem_singleton_iff] at hCu; subst hCu
    have hu_eq : u = (true, false) := Set.mem_singleton_iff.mp (hCsub (Set.mem_singleton u))
    subst hu_eq; exact absurd hle (by decide)
end Witnesses

end Order
