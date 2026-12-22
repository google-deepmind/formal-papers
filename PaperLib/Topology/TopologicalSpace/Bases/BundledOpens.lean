module

public import TauCeti.Topology.Sets.Opens

/-!
# Bundled Open Bases, Cartesian Products, and Functoriality

This module develops the theory of topological bases of bundled open sets
(`TopologicalSpace.Opens.IsBasis`) on top of `TauCeti.Topology.Sets.Opens`. We establish the
two-way characterization between unbundled topological bases (`TopologicalSpace.IsTopologicalBasis`)
and bundled open bases, deduce second-countability transfers and countable basis extraction for
`Opens.IsBasis`, equip `TopologicalSpace.Opens` with the heterogeneous Cartesian product `U ×ˢ V`
(`SProd`), and prove functoriality under homeomorphisms (`Homeomorph.opensCongr`), inducing
continuous pullbacks (`Opens.comap`), and binary products, together with concrete positive and
negative witnesses on `ℤ`.

## Main declarations

* `PaperLib.TopologicalSpace.isTopologicalBasis_iff_isBasis_opens`: a family of sets is a
  topological basis if and only if every member is open and the corresponding bundled opens form an
  `Opens.IsBasis`.
* `PaperLib.TopologicalSpace.Opens.isBasis_setOf_mem_iff_of_isOpen`: for a family of open sets,
  bundled open basis membership is equivalent to `IsTopologicalBasis`.
* `PaperLib.TopologicalSpace.Opens.IsBasis.secondCountableTopology`: a countable bundled open basis
  implies `SecondCountableTopology`.
* `PaperLib.TopologicalSpace.Opens.IsBasis.exists_countable`: every bundled open basis on a
  second-countable space admits a countable sub-basis.
* `PaperLib.TopologicalSpace.Opens.exists_countable_isBasis`: every second-countable space admits a
  countable bundled open basis excluding `⊥`.
* `PaperLib.TopologicalSpace.Opens.instSProd`: Cartesian product `U ×ˢ V : Opens (X × Y)` of
  bundled opens, with `PaperLib.TopologicalSpace.Opens.sprod_def`,
  `PaperLib.TopologicalSpace.Opens.coe_prod`, `PaperLib.TopologicalSpace.Opens.mem_prod`,
  `PaperLib.TopologicalSpace.Opens.top_prod_top`, `PaperLib.TopologicalSpace.Opens.bot_prod`,
  `PaperLib.TopologicalSpace.Opens.prod_bot`, `PaperLib.TopologicalSpace.Opens.prod_inf_prod`, and
  `PaperLib.TopologicalSpace.Opens.prod_mono`.
* `PaperLib.Homeomorph.isBasis_opensCongr_image` and
  `PaperLib.Homeomorph.isBasis_opensCongr_image_iff`: invariance of `Opens.IsBasis` under
  `Homeomorph.opensCongr`.
* `PaperLib.TopologicalSpace.Opens.IsBasis.comap_image_of_isInducing`: pullback of a bundled open
  basis along an inducing continuous map via `Opens.comap`.
* `PaperLib.TopologicalSpace.Opens.IsBasis.prod`: binary Cartesian product of bundled open bases.
* `PaperLib.TopologicalSpace.Opens.isBasis_singletons_int`,
  `PaperLib.TopologicalSpace.Opens.singletons_int_ne_univ`,
  `PaperLib.TopologicalSpace.Opens.exists_nontrivial_isBasis`,
  `PaperLib.TopologicalSpace.Opens.not_isBasis_pair_bot_top_int`, and
  `PaperLib.TopologicalSpace.Opens.exists_nontrivial_not_isBasis`: concrete non-vacuity and
  non-tautology witnesses on `ℤ`.

## References

* Michael Björklund, Tobias Hartnick, *Dynamics on spaces of quasimorphisms and applications to
  approximate lattice theory*, arXiv:2312.14100 (2023) (source licensed under CC BY 4.0).
-/

public section

open TopologicalSpace

namespace PaperLib.TopologicalSpace

section Characterization

variable {X : Type*} [TopologicalSpace X]

/-- A family `S` of subsets of a topological space `X` is a topological basis if and only if every
member of `S` is open and the bundled open sets with underlying set in `S` form an
`Opens.IsBasis`. -/
theorem isTopologicalBasis_iff_isBasis_opens {S : Set (Set X)} :
    IsTopologicalBasis S ↔
      (∀ s ∈ S, IsOpen s) ∧ Opens.IsBasis {U : Opens X | (U : Set X) ∈ S} := by
  refine ⟨fun h ↦ ⟨fun _ hs ↦ h.isOpen hs, h.isBasis_opens⟩, fun ⟨hopen, hB⟩ ↦ ?_⟩
  have himg : ((↑) : Opens X → Set X) '' {U : Opens X | (U : Set X) ∈ S} = S := by
    ext s
    exact ⟨by rintro ⟨U, hU, rfl⟩; exact hU, fun hs ↦ ⟨⟨s, hopen s hs⟩, hs, rfl⟩⟩
  rw [← himg]
  exact hB

end Characterization

namespace Opens

open _root_.TopologicalSpace.Opens

section Countability

variable {X : Type*} [TopologicalSpace X]

/-- For a family `S` of open subsets of `X`, the bundled open sets whose carrier lies in `S` form a
basis of `Opens X` if and only if `S` is a topological basis of `X`. -/
theorem isBasis_setOf_mem_iff_of_isOpen {S : Set (Set X)} (hS : ∀ s ∈ S, IsOpen s) :
    IsBasis {U : Opens X | (U : Set X) ∈ S} ↔ IsTopologicalBasis S := by
  rw [isTopologicalBasis_iff_isBasis_opens, and_iff_right hS]

/-- If `X` admits a countable basis of bundled open sets, then `X` is second-countable. -/
theorem IsBasis.secondCountableTopology {B : Set (Opens X)} (hB : IsBasis B) (hc : B.Countable) :
    SecondCountableTopology X :=
  IsTopologicalBasis.secondCountableTopology hB (hc.image _)

/-- In a second-countable topological space, every basis of bundled open sets contains a countable
subset that is also a basis of bundled open sets. -/
theorem IsBasis.exists_countable [SecondCountableTopology X] {B : Set (Opens X)} (hB : IsBasis B) :
    ∃ B' ⊆ B, B'.Countable ∧ IsBasis B' := by
  obtain ⟨S, hSB, hSc, hS⟩ := IsTopologicalBasis.exists_countable hB
  refine ⟨B ∩ (↑) ⁻¹' S, Set.inter_subset_left, ?_, ?_⟩
  · exact (hSc.preimage SetLike.coe_injective).mono Set.inter_subset_right
  · have himg : ((↑) : Opens X → Set X) '' (B ∩ (↑) ⁻¹' S) = S := by
      ext s
      constructor
      · rintro ⟨U, ⟨_, hUS⟩, rfl⟩
        exact hUS
      · intro hs
        obtain ⟨U, hUB, rfl⟩ := hSB hs
        exact ⟨U, ⟨hUB, hs⟩, rfl⟩
    rw [← himg] at hS
    exact hS

variable (X) in
/-- Every second-countable topological space admits a countable basis of nonempty bundled open
sets. -/
theorem exists_countable_isBasis [SecondCountableTopology X] :
    ∃ B : Set (Opens X), B.Countable ∧ ⊥ ∉ B ∧ IsBasis B := by
  obtain ⟨S, hSc, hemp, hS⟩ := TopologicalSpace.exists_countable_basis X
  refine ⟨{U : Opens X | (U : Set X) ∈ S}, hSc.preimage SetLike.coe_injective, ?_, hS.isBasis_opens⟩
  simpa using hemp

end Countability

section SProd

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The Cartesian product `U ×ˢ V` of bundled open sets in `X` and `Y` as a bundled open set in
`X × Y`. -/
instance instSProd : SProd (Opens X) (Opens Y) (Opens (X × Y)) where
  sprod U V := ⟨(U : Set X) ×ˢ (V : Set Y), U.isOpen.prod V.isOpen⟩

/-- Explicit constructor formula for the Cartesian product `U ×ˢ V` of bundled open sets. -/
theorem sprod_def (U : Opens X) (V : Opens Y) :
    U ×ˢ V = ⟨(U : Set X) ×ˢ (V : Set Y), U.isOpen.prod V.isOpen⟩ :=
  rfl

/-- Underlying carrier set of the Cartesian product of two bundled open sets. -/
@[simp, norm_cast, grind =]
theorem coe_prod (U : Opens X) (V : Opens Y) :
    ((U ×ˢ V : Opens (X × Y)) : Set (X × Y)) = (U : Set X) ×ˢ (V : Set Y) :=
  rfl

/-- Point membership in the Cartesian product of two bundled open sets. -/
@[simp, grind =]
theorem mem_prod {U : Opens X} {V : Opens Y} {p : X × Y} :
    p ∈ U ×ˢ V ↔ p.1 ∈ U ∧ p.2 ∈ V :=
  Iff.rfl

/-- The Cartesian product of the top open sets in `X` and `Y` is the top open set in `X × Y`. -/
@[simp]
theorem top_prod_top : (⊤ : Opens X) ×ˢ (⊤ : Opens Y) = (⊤ : Opens (X × Y)) :=
  ext Set.univ_prod_univ

/-- The Cartesian product of the empty open set in `X` with any open set in `Y` is empty. -/
@[simp]
theorem bot_prod (V : Opens Y) : (⊥ : Opens X) ×ˢ V = (⊥ : Opens (X × Y)) :=
  ext Set.empty_prod

/-- The Cartesian product of any open set in `X` with the empty open set in `Y` is empty. -/
@[simp]
theorem prod_bot (U : Opens X) : U ×ˢ (⊥ : Opens Y) = (⊥ : Opens (X × Y)) :=
  ext Set.prod_empty

/-- Binary infima commute with Cartesian products of bundled open sets. -/
theorem prod_inf_prod (U₁ U₂ : Opens X) (V₁ V₂ : Opens Y) :
    (U₁ ×ˢ V₁) ⊓ (U₂ ×ˢ V₂) = (U₁ ⊓ U₂) ×ˢ (V₁ ⊓ V₂) :=
  ext Set.prod_inter_prod

/-- Cartesian product of bundled open sets is monotone in both arguments. -/
@[gcongr]
theorem prod_mono {U₁ U₂ : Opens X} {V₁ V₂ : Opens Y} (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) :
    U₁ ×ˢ V₁ ≤ U₂ ×ˢ V₂ :=
  Set.prod_mono hU hV

end SProd

section Functoriality

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pulling back a basis of bundled open sets along an inducing continuous map yields a basis of
bundled open sets on the domain. -/
theorem IsBasis.comap_image_of_isInducing {B : Set (Opens Y)} (hB : IsBasis B) (f : C(X, Y))
    (hf : Topology.IsInducing f) : IsBasis (Opens.comap f '' B) := by
  have heq : Opens.comap f '' B = {⟨f ⁻¹' U, U.is_open'.preimage hf.continuous⟩ | U ∈ B} := by
    ext U
    exact ⟨fun ⟨V, hV, hVU⟩ ↦ ⟨V, hV, hVU⟩, fun ⟨V, hV, hVU⟩ ↦ ⟨V, hV, hVU⟩⟩
  exact heq ▸ hB.of_isInducing hf

/-- Given bases `B₁` and `B₂` of bundled open sets on `X` and `Y`, their pairwise Cartesian
products `U ×ˢ V` form a basis of bundled open sets on `X × Y`. -/
protected theorem IsBasis.prod {B₁ : Set (Opens X)} {B₂ : Set (Opens Y)} (h₁ : IsBasis B₁)
    (h₂ : IsBasis B₂) : IsBasis (Set.image2 (· ×ˢ ·) B₁ B₂) := by
  have himg : ((↑) : Opens (X × Y) → Set (X × Y)) '' Set.image2 (· ×ˢ ·) B₁ B₂ =
      Set.image2 (· ×ˢ ·) (((↑) : Opens X → Set X) '' B₁) (((↑) : Opens Y → Set Y) '' B₂) := by
    ext s
    constructor
    · rintro ⟨_, ⟨U, hU, V, hV, rfl⟩, rfl⟩
      exact ⟨U, ⟨U, hU, rfl⟩, V, ⟨V, hV, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨U, hU, rfl⟩, _, ⟨V, hV, rfl⟩, rfl⟩
      exact ⟨U ×ˢ V, ⟨U, hU, V, hV, rfl⟩, rfl⟩
  have hprod := IsTopologicalBasis.prod h₁ h₂
  rw [← himg] at hprod
  exact hprod

end Functoriality

section Witnesses

/-- Singletons in `ℤ` (equipped with its discrete topology) form a basis of bundled open sets. -/
theorem isBasis_singletons_int :
    IsBasis (Set.range fun n : ℤ ↦ (⟨{n}, isOpen_discrete {n}⟩ : Opens ℤ)) := by
  rw [isBasis_iff_nbhd]
  intro U n hn
  exact ⟨⟨{n}, isOpen_discrete {n}⟩, ⟨n, rfl⟩, Set.mem_singleton n,
    Set.singleton_subset_iff.mpr hn⟩

/-- The family of singleton bundled open sets in `ℤ` is a proper subset of `Set.univ`. -/
theorem singletons_int_ne_univ :
    (Set.range fun n : ℤ ↦ (⟨{n}, isOpen_discrete {n}⟩ : Opens ℤ)) ≠ Set.univ := by
  intro h
  have hbot : (⊥ : Opens ℤ) ∈ Set.range fun n : ℤ ↦ (⟨{n}, isOpen_discrete {n}⟩ : Opens ℤ) :=
    h ▸ Set.mem_univ ⊥
  obtain ⟨n, hn⟩ := hbot
  have hmem : n ∈ (⊥ : Opens ℤ) := hn ▸ Set.mem_singleton n
  exact mem_bot.mp hmem

/-- Non-vacuity witness: there exists a nontrivial topological space admitting a proper family of
bundled open sets that forms an `Opens.IsBasis`. -/
theorem exists_nontrivial_isBasis :
    ∃ (X : Type) (t : TopologicalSpace X)
      (B : {S : Set (@Opens X t) // S ≠ Set.univ}), Nontrivial X ∧ @IsBasis X t B.val :=
  ⟨ℤ, inferInstance, ⟨_, singletons_int_ne_univ⟩, ⟨⟨0, 1, by decide⟩⟩, isBasis_singletons_int⟩

/-- On discrete `ℤ`, the two-element family `{⊥, ⊤}` is not a basis of bundled open sets. -/
theorem not_isBasis_pair_bot_top_int : ¬ IsBasis ({⊥, ⊤} : Set (Opens ℤ)) := by
  rw [isBasis_iff_nbhd]
  intro h
  have h0 : (0 : ℤ) ∈ (⟨{0}, isOpen_discrete {0}⟩ : Opens ℤ) := Set.mem_singleton 0
  obtain ⟨V, hV, h0V, hVU⟩ := h h0
  rcases Set.mem_insert_iff.mp hV with rfl | htop
  · exact mem_bot.mp h0V
  · rcases Set.mem_singleton_iff.mp htop with rfl
    have h1 : (1 : ℤ) ∈ (⟨{0}, isOpen_discrete {0}⟩ : Opens ℤ) := hVU (mem_top 1)
    have h10 : (1 : ℤ) = 0 := Set.mem_singleton_iff.mp h1
    omega

/-- Non-tautology witness: there exists a nontrivial topological space and a family of bundled open
sets containing both `⊥` and `⊤` that fails to be an `Opens.IsBasis`. -/
theorem exists_nontrivial_not_isBasis :
    ∃ (X : Type) (t : TopologicalSpace X)
      (B : {S : Set (@Opens X t) // (⊥ : @Opens X t) ∈ S ∧ (⊤ : @Opens X t) ∈ S}),
      Nontrivial X ∧ ¬ @IsBasis X t B.val :=
  ⟨ℤ, inferInstance,
    ⟨{⊥, ⊤}, Set.mem_insert ⊥ {⊤}, Set.mem_insert_of_mem ⊥ (Set.mem_singleton ⊤)⟩,
    ⟨⟨0, 1, by decide⟩⟩,
    not_isBasis_pair_bot_top_int⟩

end Witnesses

end Opens

end PaperLib.TopologicalSpace

namespace PaperLib.Homeomorph

open _root_.TopologicalSpace.Opens

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism transports a basis of bundled open sets to a basis of bundled open sets via
`Homeomorph.opensCongr`. -/
theorem isBasis_opensCongr_image (e : X ≃ₜ Y) {B : Set (Opens X)} (hB : IsBasis B) :
    IsBasis (e.opensCongr '' B) := by
  rw [_root_.Homeomorph.opensCongr_apply]
  exact PaperLib.TopologicalSpace.Opens.IsBasis.comap_image_of_isInducing hB e.symm.toContinuousMap
    e.symm.isInducing

/-- Transporting a family of bundled open sets along `Homeomorph.opensCongr` preserves and reflects
the `Opens.IsBasis` property. -/
theorem isBasis_opensCongr_image_iff (e : X ≃ₜ Y) {B : Set (Opens X)} :
    IsBasis (e.opensCongr '' B) ↔ IsBasis B := by
  refine ⟨fun h ↦ ?_, isBasis_opensCongr_image e⟩
  have himg : e.symm.opensCongr '' (e.opensCongr '' B) = B := by
    rw [← e.opensCongr_symm, ← Set.image_comp]
    have hcomp : (⇑e.opensCongr.symm ∘ ⇑e.opensCongr) = id :=
      funext e.opensCongr.symm_apply_apply
    rw [hcomp]
    exact Set.image_id B
  exact himg ▸ isBasis_opensCongr_image e.symm h

end PaperLib.Homeomorph
