module

public import PaperLib.Order.Frame.Nucleus
public import Mathlib.Topology.Sets.Opens

/-!
# Induced Spatial Sublocales and $T_D$ Spaces

This module formalizes the nucleus and sublocale of `TopologicalSpace.Opens X` induced by an
arbitrary subset `A : Set X` of a topological space `X`, together with the $T_D$ separation axiom
(`TopologicalSpace.IsTDSpace`) and the Banaschewski–Pultr characterization showing that `X` is a
$T_D$ space if and only if `A ↦ Opens.inducedSublocale A` embeds `Set X` order-theoretically into
`Sublocale (Opens X)`.

## Main declarations

- `TopologicalSpace.Opens.inducedNucleus`, `TopologicalSpace.Opens.inducedSublocale`: the nucleus
  `U ↦ Opens.interior (Aᶜ ∪ U)` and induced sublocale `S_A : Sublocale (Opens X)` associated to a
  subset `A : Set X`.
- `TopologicalSpace.Opens.inducedSublocale_sUnion`,
  `TopologicalSpace.Opens.inducedSublocale_iUnion`,
  `TopologicalSpace.Opens.inducedSublocale_of_isClosed`,
  `TopologicalSpace.Opens.closedSublocale_eq_inducedSublocale_compl`,
  `TopologicalSpace.Opens.inducedSublocale_coe`,
  `TopologicalSpace.Opens.isDense_inducedSublocale_iff`: preservation of arbitrary unions, exact
  identification of closed and open subspaces with closed and open sublocales, and density.
- `TopologicalSpace.IsTDSpace`, `TopologicalSpace.isTDSpace_iff`,
  `TopologicalSpace.isTDSpace_iff_forall_isClosed_closure_diff_singleton`,
  `TopologicalSpace.IsTDSpace.toT0Space`, `TopologicalSpace.instIsTDSpaceOfT1Space`,
  `TopologicalSpace.r0Space_iff_t1Space_of_isTDSpace`: the $T_D$ separation axiom (every singleton
  is locally closed, equivalently every derived singleton `closure {x} \ {x}` is closed) and its
  position strictly between $T_0$ and $T_1$.
- `TopologicalSpace.isTDSpace_tfae`, `TopologicalSpace.isTDSpace_iff_injective_inducedSublocale`,
  `TopologicalSpace.isTDSpace_iff_inducedSublocale_le_iff`,
  `TopologicalSpace.Opens.inducedSublocaleOrderEmbedding`: equivalence between $T_D$ and order
  embedding / injectivity of `Opens.inducedSublocale`.
- `TopologicalSpace.instIsTDSpaceProp`, `TopologicalSpace.not_t1Space_prop`,
  `TopologicalSpace.not_isTDSpace_top_bool`: positive and negative `[Nontrivial]` witnesses on
  Sierpiński space `Prop` and indiscrete `Bool`.

## References

* Igor Arrieta, *Joins of closed sublocales are not always a coframe*, arXiv:2510.00987 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace TopologicalSpace.Opens

section InducedSublocale

variable {X : Type*} [TopologicalSpace X]

/-- The nucleus `U ↦ Opens.interior (Aᶜ ∪ U)` on `TopologicalSpace.Opens X` induced by a subset
`A : Set X`. -/
def inducedNucleus (A : Set X) : Nucleus (Opens X) where
  toFun U := Opens.interior (Aᶜ ∪ (U : Set X))
  map_inf' U V := by
    apply Opens.ext
    change interior (Aᶜ ∪ ((U : Set X) ∩ (V : Set X))) =
      interior (Aᶜ ∪ (U : Set X)) ∩ interior (Aᶜ ∪ (V : Set X))
    rw [Set.union_inter_distrib_left, interior_inter]
  idempotent' U := by
    change Opens.interior (Aᶜ ∪ (Opens.interior (Aᶜ ∪ (U : Set X)) : Set X)) ≤
      Opens.interior (Aᶜ ∪ (U : Set X))
    refine SetLike.coe_subset_coe.mp (interior_mono ?_)
    exact Set.union_subset Set.subset_union_left interior_subset
  le_apply' U :=
    SetLike.coe_subset_coe.mp (interior_maximal Set.subset_union_right U.isOpen)

/-- Definitional formula for `TopologicalSpace.Opens.inducedNucleus`. -/
theorem inducedNucleus_def (A : Set X) :
    ⇑(inducedNucleus A) = fun U : Opens X ↦ Opens.interior (Aᶜ ∪ (U : Set X)) := by rfl

@[simp, grind =]
theorem inducedNucleus_apply (A : Set X) (U : Opens X) :
    inducedNucleus A U = Opens.interior (Aᶜ ∪ (U : Set X)) := by rfl

/-- Underlying set of `inducedNucleus A U` equals `interior (Aᶜ ∪ U)`. -/
@[norm_cast, grind =]
theorem coe_inducedNucleus_apply (A : Set X) (U : Opens X) :
    ((inducedNucleus A U : Opens X) : Set X) = interior (Aᶜ ∪ (U : Set X)) := by rfl

/-- The sublocale of `TopologicalSpace.Opens X` induced by a subset `A : Set X`. -/
def inducedSublocale (A : Set X) : Sublocale (Opens X) :=
  (inducedNucleus A).toSublocale

/-- Definitional formula for `TopologicalSpace.Opens.inducedSublocale`. -/
theorem inducedSublocale_def (A : Set X) :
    inducedSublocale A = (inducedNucleus A).toSublocale := by rfl

@[simp, grind =]
theorem toNucleus_inducedSublocale (A : Set X) :
    (inducedSublocale A).toNucleus = inducedNucleus A :=
  Nucleus.toNucleus_toSublocale (inducedNucleus A)

/-- Membership characterization for `TopologicalSpace.Opens.inducedSublocale`: an open set `U` lies
in `inducedSublocale A` if and only if `interior (Aᶜ ∪ U) = U`. -/
@[simp, grind =]
theorem mem_inducedSublocale_iff {A : Set X} {U : Opens X} :
    U ∈ inducedSublocale A ↔ interior (Aᶜ ∪ (U : Set X)) = (U : Set X) := by
  change U ∈ Set.range (inducedNucleus A) ↔ _
  rw [Nucleus.mem_range, ← Opens.coe_inj, coe_inducedNucleus_apply]

/-- The empty subset induces the least sublocale `⊥`. -/
@[simp, grind =]
theorem inducedSublocale_empty : inducedSublocale (∅ : Set X) = ⊥ := by
  ext U
  simp [Sublocale.mem_bot_iff, ← Opens.coe_eq_univ, eq_comm]

/-- The whole space `Set.univ` induces the greatest sublocale `⊤`. -/
@[simp, grind =]
theorem inducedSublocale_univ : inducedSublocale (Set.univ : Set X) = ⊤ := by
  ext U
  simp [U.isOpen.interior_eq]

/-- `inducedSublocale` is monotone with respect to subset inclusion. -/
theorem inducedSublocale_mono : Monotone (inducedSublocale (X := X)) := by
  intro A B hAB
  rw [← Sublocale.toNucleus_le_toNucleus, toNucleus_inducedSublocale, toNucleus_inducedSublocale]
  intro U
  exact SetLike.coe_subset_coe.mp
    (interior_mono (Set.union_subset_union_left _ (Set.compl_subset_compl.mpr hAB)))

private lemma toNucleus_sSup_eq {L : Type*} [Order.Frame L] (𝒮 : Set (Sublocale L)) :
    (sSup 𝒮).toNucleus = sInf (Sublocale.toNucleus '' 𝒮) := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨S, hS, rfl⟩
    exact Sublocale.toNucleus_le_toNucleus.mpr (le_sSup hS)
  · rw [← Nucleus.toNucleus_toSublocale (sInf (Sublocale.toNucleus '' 𝒮)),
      Sublocale.toNucleus_le_toNucleus]
    refine sSup_le fun S hS ↦ ?_
    rw [← Sublocale.toNucleus_le_toNucleus, Nucleus.toNucleus_toSublocale]
    exact sInf_le ⟨S, hS, rfl⟩

/-- `inducedSublocale` preserves arbitrary set-theoretic unions (`⋃₀ 𝒜 ↦ sSup`). -/
theorem inducedSublocale_sUnion (𝒜 : Set (Set X)) :
    inducedSublocale (⋃₀ 𝒜) = sSup (inducedSublocale '' 𝒜) := by
  rw [le_antisymm_iff, ← Sublocale.toNucleus_le_toNucleus, ← Sublocale.toNucleus_le_toNucleus,
    toNucleus_inducedSublocale, toNucleus_sSup_eq]
  have himg : Sublocale.toNucleus '' (inducedSublocale '' 𝒜) = inducedNucleus '' 𝒜 := by
    rw [← Set.image_comp]
    exact Set.image_congr fun A _ ↦ toNucleus_inducedSublocale A
  rw [himg]
  refine ⟨fun U ↦ ?_, fun U ↦ ?_⟩
  · refine SetLike.coe_subset_coe.mp ?_
    change ((sInf (inducedNucleus '' 𝒜) U : Opens X) : Set X) ⊆
      interior ((⋃₀ 𝒜)ᶜ ∪ (U : Set X))
    have hle : ∀ A ∈ 𝒜, ((sInf (inducedNucleus '' 𝒜) U : Opens X) : Set X) ⊆ Aᶜ ∪ (U : Set X) := by
      intro A hA
      have h1 : sInf (inducedNucleus '' 𝒜) U ≤ inducedNucleus A U :=
        Nucleus.sInf_apply (inducedNucleus '' 𝒜) U ▸
          iInf₂_le (inducedNucleus A) ⟨A, hA, rfl⟩
      exact (SetLike.coe_subset_coe.mpr h1).trans interior_subset
    refine interior_maximal ?_ (sInf (inducedNucleus '' 𝒜) U).isOpen
    intro x hx
    by_cases hxU : x ∈ (U : Set X)
    · exact Or.inr hxU
    · refine Or.inl fun hxUnion ↦ ?_
      rcases Set.mem_sUnion.mp hxUnion with ⟨A, hA, hxA⟩
      exact (hle A hA hx).elim (fun hxAc ↦ hxAc hxA) hxU
  · rw [Nucleus.sInf_apply]
    refine le_iInf₂ ?_
    rintro _ ⟨A, hA, rfl⟩
    exact SetLike.coe_subset_coe.mp <| interior_mono <|
      Set.union_subset_union_left _ (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hA))

/-- `inducedSublocale` preserves indexed unions (`⋃ i, f i ↦ ⨆ i`). -/
theorem inducedSublocale_iUnion {ι : Sort*} (f : ι → Set X) :
    inducedSublocale (⋃ i, f i) = ⨆ i, inducedSublocale (f i) := by
  rw [← Set.sUnion_range, inducedSublocale_sUnion, ← Set.range_comp, iSup]
  rfl

/-- `inducedSublocale` preserves binary unions. -/
@[simp, grind =]
theorem inducedSublocale_union (A B : Set X) :
    inducedSublocale (A ∪ B) = inducedSublocale A ⊔ inducedSublocale B := by
  rw [← Set.sUnion_pair, inducedSublocale_sUnion, Set.image_pair, sSup_pair]

/-- Every closed subset `F : Set X` induces the closed sublocale `Sublocale.closedSublocale` of its
open complement `⟨Fᶜ, hF.isOpen_compl⟩`. -/
theorem inducedSublocale_of_isClosed {F : Set X} (hF : IsClosed F) :
    inducedSublocale F = Sublocale.closedSublocale ⟨Fᶜ, hF.isOpen_compl⟩ := by
  rw [le_antisymm_iff, ← Sublocale.toNucleus_le_toNucleus, ← Sublocale.toNucleus_le_toNucleus,
    toNucleus_inducedSublocale, Sublocale.toNucleus_closedSublocale]
  have heq : ∀ U : Opens X,
      inducedNucleus F U = Nucleus.closedNucleus ⟨Fᶜ, hF.isOpen_compl⟩ U := by
    intro U
    apply Opens.ext
    rw [coe_inducedNucleus_apply, Nucleus.closedNucleus_apply, Opens.coe_sup]
    exact (hF.isOpen_compl.union U.isOpen).interior_eq
  exact ⟨fun U ↦ (heq U).ge, fun U ↦ (heq U).le⟩

/-- Conversely, for every `U : Opens X`, `Sublocale.closedSublocale U` equals
`inducedSublocale (U : Set X)ᶜ`. -/
theorem closedSublocale_eq_inducedSublocale_compl (U : Opens X) :
    Sublocale.closedSublocale U = inducedSublocale (U : Set X)ᶜ := by
  rw [inducedSublocale_of_isClosed U.isOpen.isClosed_compl]
  congr 1
  exact Opens.ext (compl_compl (U : Set X)).symm

/-- Every open set `V : Opens X` induces the open sublocale `Sublocale.openSublocale V`. -/
@[simp, grind =]
theorem inducedSublocale_coe (V : Opens X) :
    inducedSublocale (V : Set X) = Sublocale.openSublocale V := by
  rw [le_antisymm_iff, ← Sublocale.toNucleus_le_toNucleus, ← Sublocale.toNucleus_le_toNucleus,
    toNucleus_inducedSublocale, Sublocale.toNucleus_openSublocale]
  have heq : ∀ U : Opens X, inducedNucleus (V : Set X) U = Nucleus.openNucleus V U := by
    intro U
    refine le_antisymm ?_ ?_
    · rw [Nucleus.openNucleus_apply, le_himp_iff]
      refine SetLike.coe_subset_coe.mp ?_
      intro x ⟨hx_int, hxV⟩
      exact (interior_subset hx_int).resolve_left (fun hxVc ↦ hxVc hxV)
    · refine SetLike.coe_subset_coe.mp (interior_maximal ?_ (Nucleus.openNucleus V U).isOpen)
      intro x hx
      by_cases hxV : x ∈ (V : Set X)
      · have hle : (V ⇨ U) ⊓ V ≤ U := himp_inf_le
        exact Or.inr (SetLike.coe_subset_coe.mpr hle ⟨hx, hxV⟩)
      · exact Or.inl hxV
  exact ⟨fun U ↦ (heq U).ge, fun U ↦ (heq U).le⟩

/-- `inducedSublocale A` is dense in `Sublocale (Opens X)` if and only if `A` is dense in `X`. -/
@[grind =]
theorem isDense_inducedSublocale_iff {A : Set X} :
    (inducedSublocale A).IsDense ↔ Dense A := by
  rw [Sublocale.isDense_iff, mem_inducedSublocale_iff, Opens.coe_bot, Set.union_empty,
    _root_.interior_compl, Set.compl_empty_iff, dense_iff_closure_eq]

end InducedSublocale

end TopologicalSpace.Opens

namespace TopologicalSpace

section TDSpace

/-- A topological space `X` is a *$T_D$ space* if every singleton `{x}` is locally closed in `X`
(equivalently, every derived set `closure {x} \ {x}` is closed). -/
class IsTDSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every singleton `{x}` in `X` is locally closed. -/
  forall_isLocallyClosed_singleton : ∀ x : X, IsLocallyClosed ({x} : Set X)

variable {X : Type*} [TopologicalSpace X]

/-- Unfolding characterization of `TopologicalSpace.IsTDSpace`. -/
@[grind =]
theorem isTDSpace_iff :
    IsTDSpace X ↔ ∀ x : X, IsLocallyClosed ({x} : Set X) :=
  ⟨fun h ↦ h.forall_isLocallyClosed_singleton, fun h ↦ ⟨h⟩⟩

/-- In a $T_D$ space, every singleton `{x}` is locally closed. -/
theorem IsTDSpace.isLocallyClosed_singleton [IsTDSpace X] (x : X) :
    IsLocallyClosed ({x} : Set X) :=
  IsTDSpace.forall_isLocallyClosed_singleton x

/-- `X` is a $T_D$ space if and only if `closure {x} \ {x}` is closed for every `x : X`. -/
theorem isTDSpace_iff_forall_isClosed_closure_diff_singleton :
    IsTDSpace X ↔ ∀ x : X, IsClosed (closure ({x} : Set X) \ {x}) := by
  rw [isTDSpace_iff]
  refine forall_congr' fun x ↦ ⟨fun ⟨G, F, hG, hF, hGF⟩ ↦ ?_, fun hcl ↦ ?_⟩
  · have hxGF : x ∈ G ∧ x ∈ F := by
      have hx : x ∈ ({x} : Set X) := rfl
      rwa [hGF, Set.mem_inter_iff] at hx
    have hcl_sub : closure ({x} : Set X) ⊆ F :=
      closure_minimal (Set.singleton_subset_iff.mpr hxGF.2) hF
    have heq : closure ({x} : Set X) \ {x} = closure ({x} : Set X) ∩ Gᶜ := by
      ext y
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff]
      refine ⟨fun ⟨hycl, hyne⟩ ↦ ⟨hycl, fun hyG ↦ hyne ?_⟩,
        fun ⟨hycl, hyGc⟩ ↦ ⟨hycl, fun hyeq ↦ hyGc (hyeq ▸ hxGF.1)⟩⟩
      have hy : y ∈ G ∩ F := ⟨hyG, hcl_sub hycl⟩
      rwa [← hGF, Set.mem_singleton_iff] at hy
    rw [heq]
    exact isClosed_closure.inter hG.isClosed_compl
  · refine ⟨(closure ({x} : Set X) \ {x})ᶜ, closure ({x} : Set X), hcl.isOpen_compl,
      isClosed_closure, ?_⟩
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
    exact ⟨fun hy ↦ hy ▸ ⟨fun ⟨_, hne⟩ ↦ hne rfl, subset_closure rfl⟩,
      fun ⟨hnot, hycl⟩ ↦ by_contra fun hne ↦ hnot ⟨hycl, hne⟩⟩

/-- Every $T_D$ space is a $T_0$ space. -/
instance IsTDSpace.toT0Space [IsTDSpace X] : T0Space X := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨G, F, hG, hF, hGF⟩ := IsTDSpace.isLocallyClosed_singleton x
  have hx : x ∈ G ∩ F := hGF ▸ rfl
  have hyG : y ∈ G := (hxy.mem_open_iff hG).mp hx.1
  have hyF : y ∈ F := (hxy.mem_closed_iff hF).mp hx.2
  have hy : y ∈ ({x} : Set X) := hGF ▸ ⟨hyG, hyF⟩
  exact hy.symm

/-- Every $T_1$ space is a $T_D$ space. -/
instance instIsTDSpaceOfT1Space [T1Space X] : IsTDSpace X where
  forall_isLocallyClosed_singleton _ := isClosed_singleton.isLocallyClosed

/-- In a $T_D$ space, symmetry (`R0Space`) is equivalent to `T1Space`. -/
theorem r0Space_iff_t1Space_of_isTDSpace [IsTDSpace X] : R0Space X ↔ T1Space X := by
  rw [t1Space_iff_t0Space_and_r0Space]
  exact ⟨fun hr ↦ ⟨inferInstance, hr⟩, And.right⟩

variable (X) in
/-- Four-way equivalence characterizing $T_D$ spaces via locally closed singletons, closed derived
singletons, injectivity of `Opens.inducedSublocale`, and order-embedding of
`Opens.inducedSublocale`. -/
theorem isTDSpace_tfae :
    List.TFAE
      [IsTDSpace X,
       ∀ x : X, IsClosed (closure ({x} : Set X) \ {x}),
       Function.Injective (Opens.inducedSublocale (X := X)),
       ∀ A B : Set X, Opens.inducedSublocale A ≤ Opens.inducedSublocale B ↔ A ⊆ B] := by
  tfae_have 1 ↔ 2 := isTDSpace_iff_forall_isClosed_closure_diff_singleton
  tfae_have 2 → 4 := by
    intro hcl A B
    refine ⟨fun hle x hxA ↦ ?_, fun hAB ↦ Opens.inducedSublocale_mono hAB⟩
    by_contra hxB
    let Ux : Opens X := ⟨(closure ({x} : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
    let G : Set X := (closure ({x} : Set X) \ {x})ᶜ
    have hG_open : IsOpen G := (hcl x).isOpen_compl
    have hxG : x ∈ G := fun ⟨_, hne⟩ ↦ hne rfl
    have hG_sub : G ⊆ Bᶜ ∪ (Ux : Set X) := by
      intro y hyG
      by_cases hycl : y ∈ closure ({x} : Set X)
      · have hyx : y = x := by_contra fun hne ↦ hyG ⟨hycl, hne⟩
        exact Or.inl (hyx ▸ hxB)
      · exact Or.inr hycl
    have hx_intB : x ∈ ((Opens.inducedNucleus B Ux : Opens X) : Set X) :=
      interior_maximal hG_sub hG_open hxG
    have hnucl : Opens.inducedNucleus B ≤ Opens.inducedNucleus A := by
      rw [← Opens.toNucleus_inducedSublocale A, ← Opens.toNucleus_inducedSublocale B,
        Sublocale.toNucleus_le_toNucleus]
      exact hle
    have hx_intA : x ∈ interior (Aᶜ ∪ (Ux : Set X)) :=
      SetLike.coe_subset_coe.mpr (hnucl Ux) hx_intB
    rcases interior_subset hx_intA with hxAc | hxUx
    · exact hxAc hxA
    · exact hxUx (subset_closure rfl)
  tfae_have 4 → 3 := fun hord A B heq ↦
    Set.Subset.antisymm ((hord A B).mp heq.le) ((hord B A).mp heq.ge)
  tfae_have 3 → 1 := by
    intro hinj
    rw [isTDSpace_iff]
    intro x
    let A : Set X := closure ({x} : Set X)
    let B : Set X := closure ({x} : Set X) \ {x}
    have hAB_ne : A ≠ B := fun heq ↦ by
      have hxA : x ∈ A := subset_closure rfl
      rw [heq] at hxA
      exact hxA.2 rfl
    have hsub_ne : Opens.inducedSublocale A ≠ Opens.inducedSublocale B := fun h ↦ hAB_ne (hinj h)
    have hnot_all : ¬ ∀ U : Opens X, Opens.inducedNucleus B U ≤ Opens.inducedNucleus A U := by
      intro hall
      apply hsub_ne
      refine le_antisymm ?_ (Opens.inducedSublocale_mono Set.sdiff_subset)
      rw [← Sublocale.toNucleus_le_toNucleus, Opens.toNucleus_inducedSublocale,
        Opens.toNucleus_inducedSublocale]
      exact hall
    push Not at hnot_all
    obtain ⟨U, hU⟩ := hnot_all
    have hnot_sub : ¬ (((Opens.inducedNucleus B U : Opens X) : Set X) ⊆
        ((Opens.inducedNucleus A U : Opens X) : Set X)) :=
      mt SetLike.coe_subset_coe.mp hU
    rw [Set.not_subset] at hnot_sub
    obtain ⟨y, hyB, hynotA⟩ := hnot_sub
    let G : Set X := interior (Bᶜ ∪ (U : Set X))
    have hBc : Bᶜ = Aᶜ ∪ {x} := by
      ext z
      simp only [B, A, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union]
      tauto
    have hx_not_U : x ∉ (U : Set X) := by
      intro hxU
      have hunion : Bᶜ ∪ (U : Set X) = Aᶜ ∪ (U : Set X) := by
        rw [hBc, Set.union_assoc,
          Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hxU)]
      rw [Opens.coe_inducedNucleus_apply, ← hunion] at hynotA
      exact hynotA hyB
    have hxG : x ∈ G := by
      by_contra hxnotG
      have hG_sub : G ⊆ Aᶜ ∪ (U : Set X) := by
        intro z hzG
        have hzBU : z ∈ Bᶜ ∪ (U : Set X) := interior_subset hzG
        rw [hBc] at hzBU
        rcases hzBU with (hzAc | rfl) | hzU
        · exact Or.inl hzAc
        · exact absurd hzG hxnotG
        · exact Or.inr hzU
      exact hynotA (interior_maximal hG_sub isOpen_interior hyB)
    refine ⟨G, A, isOpen_interior, isClosed_closure, ?_⟩
    ext z
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff]
    refine ⟨fun hzx ↦ hzx ▸ ⟨hxG, subset_closure rfl⟩, fun ⟨hzG, hzA⟩ ↦ ?_⟩
    have hzBU : z ∈ Bᶜ ∪ (U : Set X) := interior_subset hzG
    rw [hBc] at hzBU
    rcases hzBU with (hzAc | rfl) | hzU
    · exact absurd hzA hzAc
    · rfl
    · have hxz : x ⤳ z := specializes_iff_mem_closure.mpr hzA
      exact absurd (hxz.mem_open U.isOpen hzU) hx_not_U
  tfae_finish

/-- `X` is a $T_D$ space if and only if `Opens.inducedSublocale` is injective. -/
theorem isTDSpace_iff_injective_inducedSublocale :
    IsTDSpace X ↔ Function.Injective (Opens.inducedSublocale (X := X)) :=
  (isTDSpace_tfae X).out 1 3

/-- `X` is a $T_D$ space if and only if `Opens.inducedSublocale` reflects and preserves subset
inclusion. -/
theorem isTDSpace_iff_inducedSublocale_le_iff :
    IsTDSpace X ↔ ∀ A B : Set X, Opens.inducedSublocale A ≤ Opens.inducedSublocale B ↔ A ⊆ B :=
  (isTDSpace_tfae X).out 1 4

end TDSpace

namespace Opens

/-- When `X` is a $T_D$ space, `Opens.inducedSublocale` embeds `Set X` order-theoretically into
`Sublocale (Opens X)`. -/
def inducedSublocaleOrderEmbedding {X : Type*} [TopologicalSpace X] [IsTDSpace X] :
    Set X ↪o Sublocale (Opens X) :=
  OrderEmbedding.ofMapLEIff inducedSublocale
    (isTDSpace_iff_inducedSublocale_le_iff.mp inferInstance)

@[simp, grind =]
theorem inducedSublocaleOrderEmbedding_apply {X : Type*} [TopologicalSpace X] [IsTDSpace X]
    (A : Set X) :
    inducedSublocaleOrderEmbedding A = inducedSublocale A := by rfl

end Opens

section Witnesses

/-- Positive `[Nontrivial]` witness: Sierpiński space `Prop` is a $T_D$ space. -/
instance instIsTDSpaceProp : IsTDSpace Prop where
  forall_isLocallyClosed_singleton p := by
    by_cases hp : p
    · have heq : ({p} : Set Prop) = {True} := by ext q; simp [hp]
      rw [heq]
      exact isOpen_singleton_true.isLocallyClosed
    · have heq : ({p} : Set Prop) = ({True} : Set Prop)ᶜ := by
        ext q
        simp [hp]
      rw [heq]
      exact isOpen_singleton_true.isClosed_compl.isLocallyClosed

private lemma true_specializes_false_prop : (True : Prop) ⤳ False := by
  rw [specializes_iff_forall_open]
  intro U hU hFalse
  induction hU with
  | basic s hs =>
    have hs_eq : s = {True} := Set.mem_singleton_iff.mp hs
    rw [hs_eq] at hFalse
    simp at hFalse
  | univ => trivial
  | inter s t _ _ ihs iht => exact ⟨ihs hFalse.1, iht hFalse.2⟩
  | sUnion S _ ih =>
    rcases hFalse with ⟨s, hsS, hfs⟩
    exact ⟨s, hsS, ih s hsS hfs⟩

/-- Sierpiński space `Prop` is not a $T_1$ space (showing `IsTDSpace` is strictly weaker than
`T1Space`). -/
theorem not_t1Space_prop : ¬ T1Space Prop := by
  intro h
  have heq : (True : Prop) = False := @Specializes.eq Prop _ h _ _ true_specializes_false_prop
  simp at heq

/-- Negative `[Nontrivial]` witness: `Bool` equipped with the indiscrete topology `⊤` is not a
$T_D$ space. -/
theorem not_isTDSpace_top_bool : ¬ @IsTDSpace Bool ⊤ := by
  intro h
  have h0 : @T0Space Bool ⊤ := @IsTDSpace.toT0Space Bool ⊤ h
  have hinsep : @Inseparable Bool ⊤ true false := by
    rw [@inseparable_iff_forall_isOpen Bool ⊤]
    intro u hu
    rw [TopologicalSpace.isOpen_top_iff] at hu
    rcases hu with rfl | rfl <;> simp
  have heq : true = false := @Inseparable.eq Bool ⊤ h0 _ _ hinsep
  exact Bool.noConfusion heq

end Witnesses

end TopologicalSpace
