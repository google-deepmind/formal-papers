/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.UniformSpace.AdherenceDuality
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Topology.Connected.Clopen

/-!
# Subspaces, Open Sets, Connectedness, and Iterated Adherence in Convergence Spaces

This module develops initial (`comap`) and subspace (`subspace`) filter convergence structures,
open and clopen subsets, $T_1$ and Hausdorff separation for filter limit operators, the induced
topology `topologicalModificationTopology`, connectedness of convergence spaces and subspaces
(`IsConnected`, `IsConnectedSubset`), invariance of connectedness under pretopological
modification, Dolecki–Mynard's adherence-sandwich connectedness theorem, closure connectedness,
connectedness of unions with nonempty intersection, and transfinite iterated adherence
`iteratedAdherence`. All results in this module are proved under standard Lean axioms.

## Main definitions

- `FilterConvergence.comap`, `FilterConvergence.subspace`: initial (pullback) and subspace filter
  convergence structures.
- `FilterConvergence.IsOpen`, `FilterConvergence.IsClopen`, `FilterConvergence.IsT1`,
  `FilterConvergence.IsHausdorff`, `FilterConvergence.topologicalModificationTopology`: open and
  clopen subsets, separation axioms, and the induced topology of a Kent convergence space.
- `FilterConvergence.IsConnected`, `FilterConvergence.IsConnectedSubset`: connectedness of
  convergence spaces and subspaces.
- `FilterConvergence.iteratedAdherence`: transfinite iterated adherence operator indexed by
  ordinals.

## Main results

- `FilterConvergence.topologicalModification_subspace_le`,
  `FilterConvergence.pretopologicalModification_subspace`: subspace comparison for topological
  modification and commutation of pretopological modification with subspaces.
- `FilterConvergence.isConnected_iff_isConnected_topologicalModification`,
  `FilterConvergence.isConnected_iff_preconnectedSpace`,
  `FilterConvergence.isConnectedSubset_pretopologicalModification_iff`: topological and
  pretopological invariance of connectedness.
- `FilterConvergence.IsConnectedSubset.of_subset_adherence`,
  `FilterConvergence.IsConnectedSubset.closure`, `FilterConvergence.isConnectedSubset_iUnion`:
  Dolecki–Mynard adherence-sandwich connectedness, closure connectedness, and union connectedness.
- `FilterConvergence.exists_iteratedAdherence_eq_closure`,
  `FilterConvergence.IsConnectedSubset.iteratedAdherence`: transfinite stabilization of iterated
  adherence at the induced closure and preservation of connectedness.

## References

- Ronald Beattie and Heinz-Peter Butzmann, *Convergence Structures and Applications to Functional
  Analysis*, Springer, 2002, doi:10.1007/978-94-015-9942-9.
- Szymon Dolecki and Frédéric Mynard, *Convergence Foundations of Topology*, World Scientific,
  2013, doi:10.1142/9012.
* Bryan Castro Herrejón, Frédéric Mynard, *On connected subsets of a convergence space*,
  arXiv:2506.10939 (2025) (source licensed under CC BY 4.0).

## Tags

convergence space, Kent space, subspace convergence, connectedness, iterated adherence
-/

public section

namespace FilterConvergence

open Filter Topology

section InitialAndSubspace

variable {X Y Z : Type*}

/-- Initial (pullback) filter limit operator `f⁻ L` on `X` along a map `f : X → Y`: a filter `F`
on `X` converges to `x` iff `Filter.map f F` converges to `f x` in `L`. -/
@[expose] def comap (L : Filter Y → Set Y) (f : X → Y) (F : Filter X) : Set X :=
  {x : X | f x ∈ L (Filter.map f F)}

/-- Definitional unfolding of `FilterConvergence.comap`. -/
lemma comap_def (L : Filter Y → Set Y) (f : X → Y) (F : Filter X) :
    comap L f F = {x : X | f x ∈ L (Filter.map f F)} := rfl

/-- Membership characterization for `FilterConvergence.comap`. -/
@[simp, grind =]
lemma mem_comap_iff {L : Filter Y → Set Y} {f : X → Y} {F : Filter X} {x : X} :
    x ∈ comap L f F ↔ f x ∈ L (Filter.map f F) := Iff.rfl

/-- Subspace filter limit operator `L|ₐ` on a subset `A : Set X`, defined as the initial
convergence along the subtype coercion `Subtype.val : A → X`. -/
@[expose] def subspace (L : Filter X → Set X) (A : Set X) : Filter A → Set A :=
  comap L Subtype.val

/-- Definitional unfolding of `FilterConvergence.subspace`. -/
lemma subspace_def (L : Filter X → Set X) (A : Set X) :
    subspace L A = comap L Subtype.val := rfl

/-- Membership characterization for `FilterConvergence.subspace`. -/
@[simp, grind =]
lemma mem_subspace_iff {L : Filter X → Set X} {A : Set X} {F : Filter A} {a : A} :
    a ∈ subspace L A F ↔ (a : X) ∈ L (Filter.map Subtype.val F) := Iff.rfl

/-- Pullback of a preconvergence is a preconvergence. -/
lemma IsPreconvergence.comap {L : Filter Y → Set Y} (hL : IsPreconvergence L) (f : X → Y) :
    IsPreconvergence (comap L f) :=
  fun _ _ hFG _ hx ↦ hL (Filter.map_mono hFG) hx

/-- Pullback of a centered filter limit operator is centered. -/
lemma IsCentered.comap {L : Filter Y → Set Y} (hL : IsCentered L) (f : X → Y) :
    IsCentered (comap L f) :=
  fun x ↦ by simpa only [mem_comap_iff, Filter.map_pure] using hL (f x)

/-- Pullback of a Kent convergence space is a Kent convergence space. -/
lemma IsKentSpace.comap {L : Filter Y → Set Y} (hL : IsKentSpace L) (f : X → Y) :
    IsKentSpace (comap L f) :=
  ⟨hL.1.comap f, hL.2.comap f⟩

/-- Subspace of a Kent convergence space is a Kent convergence space. -/
lemma IsKentSpace.subspace {L : Filter X → Set X} (hL : IsKentSpace L) (A : Set X) :
    IsKentSpace (subspace L A) :=
  hL.comap Subtype.val

/-- Pullback of a limit space is a limit space. -/
lemma IsLimitSpace.comap {L : Filter Y → Set Y} (hL : IsLimitSpace L) (f : X → Y) :
    IsLimitSpace (comap L f) := by
  refine ⟨hL.1.comap f, fun F G x ⟨hxF, hxG⟩ ↦ ?_⟩
  simp only [mem_comap_iff, Filter.map_sup]
  exact hL.2 _ _ ⟨hxF, hxG⟩

/-- Subspace of a limit space is a limit space. -/
lemma IsLimitSpace.subspace {L : Filter X → Set X} (hL : IsLimitSpace L) (A : Set X) :
    IsLimitSpace (subspace L A) :=
  hL.comap Subtype.val

/-- Pullback of a pretopological space is a pretopological space. -/
lemma IsPretopologicalSpace.comap {L : Filter Y → Set Y} (hL : IsPretopologicalSpace L)
    (f : X → Y) : IsPretopologicalSpace (comap L f) := by
  refine ⟨hL.1.comap f, fun Φ x hx ↦ ?_⟩
  have hmap : Filter.map f (sSup Φ) = sSup (Filter.map f '' Φ) := by
    refine le_antisymm ?_ (sSup_le ?_)
    · rw [Filter.map_le_iff_le_comap]
      refine sSup_le fun F hF ↦ ?_
      rw [← Filter.map_le_iff_le_comap]
      exact le_sSup ⟨F, hF, rfl⟩
    · rintro _ ⟨F, hF, rfl⟩
      exact Filter.map_mono (le_sSup hF)
  rw [mem_comap_iff, hmap]
  refine hL.2 _ (Set.mem_iInter₂.mpr ?_)
  rintro _ ⟨F, hF, rfl⟩
  exact Set.mem_iInter₂.mp hx F hF

/-- Subspace of a pretopological space is a pretopological space. -/
lemma IsPretopologicalSpace.subspace {L : Filter X → Set X} (hL : IsPretopologicalSpace L)
    (A : Set X) : IsPretopologicalSpace (subspace L A) :=
  hL.comap Subtype.val

/-- Pullback preserves the fineness order on filter limit operators. -/
lemma isFiner_comap {L₁ L₂ : Filter Y → Set Y} (h : IsFiner L₁ L₂) (f : X → Y) :
    IsFiner (comap L₁ f) (comap L₂ f) :=
  fun F _ hx ↦ h (Filter.map f F) hx

/-- Subspace restriction preserves the fineness order on filter limit operators. -/
lemma isFiner_subspace {L₁ L₂ : Filter X → Set X} (h : IsFiner L₁ L₂) (A : Set X) :
    IsFiner (subspace L₁ A) (subspace L₂ A) :=
  isFiner_comap h Subtype.val

/-- Pullback along the identity map is the identity on filter limit operators. -/
@[simp]
lemma comap_id (L : Filter X → Set X) : comap L id = L := by
  ext F x
  simp [comap]

/-- Pullback is contravariantly functorial under composition. -/
lemma comap_comp (L : Filter Z → Set Z) (g : Y → Z) (f : X → Y) :
    comap L (g ∘ f) = comap (comap L g) f := by
  ext F x
  simp [comap, Filter.map_map]

/-- A subset `B : Set A` belongs to the grill of `F : Filter A` if and only if its image
`Subtype.val '' B` belongs to the grill of `Filter.map Subtype.val F`. -/
lemma image_val_mem_grill_map_iff {A : Set X} {F : Filter A} {B : Set A} :
    (Subtype.val '' B) ∈ (Filter.map Subtype.val F).grill ↔ B ∈ F.grill := by
  simp only [Filter.mem_grill_iff, Filter.mem_map]
  refine ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
  · obtain ⟨_, ⟨c, hcS, rfl⟩, b, hbB, hcb⟩ := h (Subtype.val '' S) (by
      simpa only [Subtype.val_injective.preimage_image] using hS)
    exact ⟨b, Subtype.val_injective hcb ▸ hcS, hbB⟩
  · obtain ⟨b, hbS, hbB⟩ := h (Subtype.val ⁻¹' S) hS
    exact ⟨b.val, hbS, ⟨b, hbB, rfl⟩⟩

/-- Adherence in a subspace `subspace L A` equals the preimage of the ambient adherence of the
embedded set when `L` is a preconvergence. -/
lemma adherence_subspace {L : Filter X → Set X} (hL : IsPreconvergence L) (A : Set X)
    (B : Set A) :
    adherence (subspace L A) B = Subtype.val ⁻¹' adherence L (Subtype.val '' B) := by
  ext a
  simp only [mem_adherence_iff, mem_subspace_iff, Set.mem_preimage]
  refine ⟨fun ⟨F, hBF, ha⟩ ↦ ⟨Filter.map Subtype.val F,
      image_val_mem_grill_map_iff.mpr hBF, ha⟩, fun ⟨G, hBG, ha⟩ ↦ ?_⟩
  let F : Filter A := Filter.comap Subtype.val G
  have hmap : Filter.map Subtype.val F = G ⊓ 𝓟 A := by
    rw [Filter.map_comap, Subtype.range_val]
  refine ⟨F, ?_, ?_⟩
  · rw [← image_val_mem_grill_map_iff, hmap, Filter.mem_grill_iff_inf_principal_neBot,
      inf_assoc, inf_of_le_right (Filter.principal_mono.mpr
        (by rintro _ ⟨b, _, rfl⟩; exact b.property))]
    exact Filter.mem_grill_iff_inf_principal_neBot.mp hBG
  · rw [hmap]
    exact hL inf_le_left ha

/-- Every closed set in a preconvergence `L` restricts to a closed set in `subspace L A`. -/
lemma IsClosed.subspace {L : Filter X → Set X} (hL : IsPreconvergence L) {C : Set X}
    (hC : IsClosed L C) (A : Set X) :
    IsClosed (subspace L A) (Subtype.val ⁻¹' C) := by
  rw [isClosed_iff_adherence_subset, adherence_subspace hL]
  intro a ha
  exact (isClosed_iff_adherence_subset.mp hC)
    ((isAdherenceOp_adherence L).monotone (Set.image_preimage_subset Subtype.val C) ha)

private lemma preimage_val_mem_grill_of_mem_grill_map {A : Set X} {F : Filter A} {S : Set X}
    (hS : S ∈ (Filter.map Subtype.val F).grill) :
    (Subtype.val ⁻¹' S : Set A) ∈ F.grill := by
  rw [← image_val_mem_grill_map_iff, Set.image_preimage_eq_inter_range, Subtype.range_val]
  intro T hT
  have hTA : T ∩ A ∈ Filter.map Subtype.val F :=
    Filter.inter_mem hT (Filter.mem_map.mpr (Filter.univ_mem' fun b ↦ b.property))
  obtain ⟨x, ⟨hxT, hxA⟩, hxS⟩ := hS (T ∩ A) hTA
  exact ⟨x, hxT, hxS, hxA⟩

/-- For any preconvergence `L` and subset `A : Set X`, the topological modification of the
subspace `subspace L A` is finer than the subspace of the topological modification of `L`. -/
lemma topologicalModification_subspace_le {L : Filter X → Set X} (hL : IsPreconvergence L)
    (A : Set X) :
    IsFiner (topologicalModification (subspace L A)) (subspace (topologicalModification L) A) :=
  fun _ _ ha C hCF hC ↦
    ha (Subtype.val ⁻¹' C) (preimage_val_mem_grill_of_mem_grill_map hCF) (hC.subspace hL A)

private lemma pretopologicalModification_eq_adherenceLimit_adherence {Z : Type*}
    (M : Filter Z → Set Z) :
    pretopologicalModification M = adherenceLimit (adherence M) := by
  ext G z
  simp only [mem_pretopologicalModification_iff, mem_adherenceLimit_iff, mem_adherence_iff,
    Filter.le_def, mem_nhds_iff]
  refine ⟨fun h S hS ↦ ?_, fun h B hB ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    have hSc : Sᶜ ∈ G := h Sᶜ fun H hzH ↦ by_contra fun hScH ↦
      hnot H (Filter.mem_grill_iff_compl_notMem.mpr (by simpa using hScH)) hzH
    exact Filter.mem_grill_iff_compl_notMem.mp hS hSc
  · by_contra hnot
    obtain ⟨H, hBcH, hzH⟩ := h Bᶜ (Filter.mem_grill_iff_compl_notMem.mpr (by simpa using hnot))
    exact Filter.mem_grill_iff_compl_notMem.mp hBcH (by simpa using hB H hzH)

/-- The pretopological modification commutes with subspaces for any preconvergence `L`:
`S₀(L|ₐ) = (S₀ L)|ₐ`. -/
theorem pretopologicalModification_subspace {L : Filter X → Set X} (hL : IsPreconvergence L)
    (A : Set X) :
    pretopologicalModification (subspace L A) = subspace (pretopologicalModification L) A := by
  ext F a
  rw [pretopologicalModification_eq_adherenceLimit_adherence,
    pretopologicalModification_eq_adherenceLimit_adherence]
  simp only [mem_subspace_iff, mem_adherenceLimit_iff, adherence_subspace hL, Set.mem_preimage]
  refine ⟨fun h S hS ↦ ?_, fun h B hB ↦ h (Subtype.val '' B) (image_val_mem_grill_map_iff.mpr hB)⟩
  exact (isAdherenceOp_adherence L).monotone (Set.image_preimage_subset Subtype.val S)
    (h (Subtype.val ⁻¹' S) (preimage_val_mem_grill_of_mem_grill_map hS))

end InitialAndSubspace

section OpenClopenAndSeparation

variable {X : Type*}

/-- A subset `U : Set X` is *open* in a filter limit operator `L` if whenever `L F` meets `U`,
the set `U` belongs to `F`. -/
@[expose] def IsOpen (L : Filter X → Set X) (U : Set X) : Prop :=
  ∀ ⦃F : Filter X⦄, (L F ∩ U).Nonempty → U ∈ F

/-- Definitional unfolding of `FilterConvergence.IsOpen`. -/
lemma isOpen_def (L : Filter X → Set X) (U : Set X) :
    IsOpen L U = ∀ ⦃F : Filter X⦄, (L F ∩ U).Nonempty → U ∈ F := rfl

/-- Membership/unfolding iff characterization of `FilterConvergence.IsOpen`. -/
lemma isOpen_iff {L : Filter X → Set X} {U : Set X} :
    IsOpen L U ↔ ∀ ⦃F : Filter X⦄, (L F ∩ U).Nonempty → U ∈ F := Iff.rfl

/-- A subset `U : Set X` is `L`-open if and only if its complement `Uᶜ` is `L`-closed. -/
lemma isOpen_iff_isClosed_compl {L : Filter X → Set X} {U : Set X} :
    IsOpen L U ↔ IsClosed L Uᶜ := by
  simp only [isOpen_iff, isClosed_iff, Filter.mem_grill_iff_compl_notMem,
    Set.nonempty_def, Set.mem_inter_iff]
  refine ⟨fun h F hUF x hxF ↦ by_contra fun hxU ↦
      hUF (by simpa using h ⟨x, hxF, Set.notMem_compl_iff.mp hxU⟩),
    fun h F ⟨x, hxF, hxU⟩ ↦ by_contra fun hUF ↦ h (by simpa using hUF) hxF hxU⟩

/-- A subset `A : Set X` is `L`-closed if and only if its complement `Aᶜ` is `L`-open. -/
lemma isClosed_iff_isOpen_compl {L : Filter X → Set X} {A : Set X} :
    IsClosed L A ↔ IsOpen L Aᶜ := by
  rw [isOpen_iff_isClosed_compl, compl_compl]

/-- A subset `U : Set X` is *clopen* in `L` if it is both `L`-closed and `L`-open. -/
@[expose] def IsClopen (L : Filter X → Set X) (U : Set X) : Prop :=
  IsClosed L U ∧ IsOpen L U

/-- Definitional unfolding of `FilterConvergence.IsClopen`. -/
lemma isClopen_def (L : Filter X → Set X) (U : Set X) :
    IsClopen L U = (IsClosed L U ∧ IsOpen L U) := rfl

/-- Unfolding iff characterization of `FilterConvergence.IsClopen`. -/
@[grind =]
lemma isClopen_iff {L : Filter X → Set X} {U : Set X} :
    IsClopen L U ↔ IsClosed L U ∧ IsOpen L U := Iff.rfl

/-- Complement invariance of `FilterConvergence.IsClopen`. -/
lemma isClopen_compl_iff {L : Filter X → Set X} {U : Set X} :
    IsClopen L Uᶜ ↔ IsClopen L U := by
  rw [isClopen_iff, isClopen_iff, ← isOpen_iff_isClosed_compl, ← isClosed_iff_isOpen_compl,
    and_comm]

/-- A filter limit operator `L` satisfies the *$T_1$ separation axiom* if every singleton `{x}`
is `L`-closed. -/
@[expose] def IsT1 (L : Filter X → Set X) : Prop :=
  ∀ x : X, IsClosed L {x}

/-- Unfolding iff characterization of `FilterConvergence.IsT1`. -/
lemma isT1_iff {L : Filter X → Set X} : IsT1 L ↔ ∀ x : X, IsClosed L {x} := Iff.rfl

/-- For a preconvergence `L`, `IsT1 L` holds if and only if `y ∈ L (pure x)` implies `y = x`. -/
lemma isT1_iff_pure_eq {L : Filter X → Set X} (hL : IsPreconvergence L) :
    IsT1 L ↔ ∀ x y : X, y ∈ L (pure x) → y = x := by
  refine ⟨fun h x y hy ↦ h x (fun S hS ↦ ⟨x, hS, rfl⟩) hy, fun h x F hF y hy ↦ ?_⟩
  have hle : pure x ≤ F := fun S hS ↦ by
    obtain ⟨z, hzS, hzx⟩ := hF S hS
    exact Set.mem_singleton_iff.mp hzx ▸ hzS
  exact h x y (hL hle hy)

/-- A filter limit operator `L` is *Hausdorff* ($T_2$) if every proper filter `F` (`F.NeBot`) has
at most one limit point in `L F`. -/
@[expose] def IsHausdorff (L : Filter X → Set X) : Prop :=
  ∀ ⦃F : Filter X⦄, F.NeBot → ∀ ⦃x y : X⦄, x ∈ L F → y ∈ L F → x = y

/-- Unfolding iff characterization of `FilterConvergence.IsHausdorff`. -/
lemma isHausdorff_iff {L : Filter X → Set X} :
    IsHausdorff L ↔ ∀ ⦃F : Filter X⦄, F.NeBot → ∀ ⦃x y : X⦄, x ∈ L F → y ∈ L F → x = y := Iff.rfl

/-- Every Hausdorff Kent convergence space is $T_1$. -/
lemma IsHausdorff.isT1 {L : Filter X → Set X} (hL : IsKentSpace L) (hH : IsHausdorff L) :
    IsT1 L := by
  rw [isT1_iff_pure_eq hL.1]
  exact fun x y hy ↦ hH Filter.pure_neBot hy (hL.2 x)

/-- The canonical topology on `X` induced by a Kent convergence structure `L`, formed by the
`L`-open sets (equivalently, the Čech closure topology of `adherence L`). -/
@[expose, instance_reducible]
def topologicalModificationTopology {L : Filter X → Set X} (hL : IsKentSpace L) :
    TopologicalSpace X :=
  TopologicalSpace.cechClosureTopology (adherence L) (isCechClosureOp_adherence hL)

/-- Closed sets of `topologicalModificationTopology hL` coincide with
`FilterConvergence.IsClosed L`. -/
lemma isClosed_topologicalModificationTopology_iff {L : Filter X → Set X} (hL : IsKentSpace L)
    {A : Set X} : @_root_.IsClosed X (topologicalModificationTopology hL) A ↔ IsClosed L A :=
  isClosed_cechClosureTopology_adherence_iff hL

/-- Open sets of `topologicalModificationTopology hL` coincide with `FilterConvergence.IsOpen L`. -/
lemma isOpen_topologicalModificationTopology_iff {L : Filter X → Set X} (hL : IsKentSpace L)
    {U : Set X} : @_root_.IsOpen X (topologicalModificationTopology hL) U ↔ IsOpen L U := by
  let _ : TopologicalSpace X := topologicalModificationTopology hL
  rw [← isClosed_compl_iff, isClosed_topologicalModificationTopology_iff hL,
    ← isOpen_iff_isClosed_compl]

/-- Topological closure in `topologicalModificationTopology hL` coincides with
`FilterConvergence.closure L`. -/
lemma closure_topologicalModificationTopology_eq {L : Filter X → Set X} (hL : IsKentSpace L)
    (A : Set X) :
    @_root_.closure X (topologicalModificationTopology hL) A = FilterConvergence.closure L A := by
  let _ : TopologicalSpace X := topologicalModificationTopology hL
  ext x
  rw [_root_.mem_closure_iff, mem_closure_iff]
  refine ⟨fun h B hB hAB ↦ by_contra fun hxB ↦ ?_, fun h U hU hxU ↦ by_contra fun hdisj ↦ ?_⟩
  · have hopen : _root_.IsOpen Bᶜ :=
      isOpen_compl_iff.mpr ((isClosed_topologicalModificationTopology_iff hL).mpr hB)
    obtain ⟨y, hyBc, hyA⟩ := h Bᶜ hopen hxB
    exact hyBc (hAB hyA)
  · have hclosed : IsClosed L Uᶜ :=
      (isClosed_topologicalModificationTopology_iff hL).mp hU.isClosed_compl
    have hsub : A ⊆ Uᶜ := fun y hyA hyU ↦ hdisj ⟨y, hyU, hyA⟩
    exact h Uᶜ hclosed hsub hxU

/-- The topological limit operator of `topologicalModificationTopology hL` equals
`FilterConvergence.topologicalModification L`. -/
lemma topologicalLimit_topologicalModificationTopology {L : Filter X → Set X} (hL : IsKentSpace L) :
    @topologicalLimit X (topologicalModificationTopology hL) = topologicalModification L :=
  topologicalLimit_cechClosureTopology_adherence hL

end OpenClopenAndSeparation

section Connectedness

variable {X : Type*}

/-- A filter limit operator `L` on `X` is *connected* if the only `L`-clopen subsets of `X` are
`∅` and `Set.univ`. -/
@[expose] def IsConnected (L : Filter X → Set X) : Prop :=
  ∀ U : Set X, IsClopen L U → U = ∅ ∨ U = Set.univ

/-- Definitional unfolding of `FilterConvergence.IsConnected`. -/
lemma isConnected_def (L : Filter X → Set X) :
    IsConnected L = ∀ U : Set X, IsClopen L U → U = ∅ ∨ U = Set.univ := rfl

/-- Unfolding iff characterization of `FilterConvergence.IsConnected`. -/
lemma isConnected_iff {L : Filter X → Set X} :
    IsConnected L ↔ ∀ U : Set X, IsClopen L U → U = ∅ ∨ U = Set.univ := Iff.rfl

/-- A filter limit operator `L` is connected if and only if its topological modification
`topologicalModification L` is connected. -/
theorem isConnected_iff_isConnected_topologicalModification (L : Filter X → Set X) :
    IsConnected L ↔ IsConnected (topologicalModification L) := by
  have hclopen : ∀ U : Set X, IsClopen (topologicalModification L) U ↔ IsClopen L U := fun U ↦ by
    simp only [isClopen_iff, isOpen_iff_isClosed_compl, isClosed_topologicalModification_iff]
  simp only [isConnected_iff, hclopen]

/-- A Kent convergence space `(X, L)` is connected if and only if its induced topology
`topologicalModificationTopology hL` is preconnected (`PreconnectedSpace`). -/
theorem isConnected_iff_preconnectedSpace {L : Filter X → Set X} (hL : IsKentSpace L) :
    IsConnected L ↔ @PreconnectedSpace X (topologicalModificationTopology hL) := by
  let _ : TopologicalSpace X := topologicalModificationTopology hL
  rw [isConnected_iff, preconnectedSpace_iff_clopen]
  refine ⟨fun h U hU ↦ h U ⟨(isClosed_topologicalModificationTopology_iff hL).mp hU.1,
      (isOpen_topologicalModificationTopology_iff hL).mp hU.2⟩,
    fun h U hU ↦ h U ⟨(isClosed_topologicalModificationTopology_iff hL).mpr hU.1,
      (isOpen_topologicalModificationTopology_iff hL).mpr hU.2⟩⟩

/-- Connectedness is preserved when passing to a coarser filter limit operator. -/
lemma IsConnected.of_isFiner {L₁ L₂ : Filter X → Set X} (h : IsFiner L₁ L₂)
    (hconn : IsConnected L₁) : IsConnected L₂ := by
  intro U ⟨hclosed, hopen⟩
  refine hconn U ⟨fun F hUF _ hx ↦ hclosed hUF (h F hx), fun F ⟨x, hx, hxU⟩ ↦ ?_⟩
  exact hopen ⟨x, h F hx, hxU⟩

/-- A subset `A : Set X` is *connected* in `L` if the subspace `(A, subspace L A)` is
connected. -/
@[expose] def IsConnectedSubset (L : Filter X → Set X) (A : Set X) : Prop :=
  IsConnected (subspace L A)

/-- Definitional unfolding of `FilterConvergence.IsConnectedSubset`. -/
lemma isConnectedSubset_def (L : Filter X → Set X) (A : Set X) :
    IsConnectedSubset L A = IsConnected (subspace L A) := rfl

/-- Unfolding iff characterization of `FilterConvergence.IsConnectedSubset`. -/
@[grind =]
lemma isConnectedSubset_iff {L : Filter X → Set X} {A : Set X} :
    IsConnectedSubset L A ↔ IsConnected (subspace L A) := Iff.rfl

/-- `Set.univ` is a connected subset if and only if the ambient space is connected. -/
lemma isConnectedSubset_univ (L : Filter X → Set X) :
    IsConnectedSubset L Set.univ ↔ IsConnected L := by
  let e : Set.univ ≃ X := Equiv.Set.univ X
  have hmap_comap (F : Filter X) :
      Filter.map Subtype.val (Filter.comap (Subtype.val : Set.univ → X) F) = F := by
    rw [Filter.map_comap, Subtype.range_val,
      inf_of_le_left (Filter.le_principal_iff.mpr Filter.univ_mem)]
  have himg : ∀ U : Set Set.univ, IsClopen (subspace L Set.univ) U ↔ IsClopen L (e '' U) := by
    intro U
    simp only [isClopen_iff, isClosed_iff, isOpen_iff]
    refine ⟨fun ⟨hcl, hop⟩ ↦ ⟨fun F hF x hx ↦ ?_, fun F ⟨x, hx, hxU⟩ ↦ ?_⟩,
      fun ⟨hcl, hop⟩ ↦ ⟨fun F hF a ha ↦ ?_, fun F ⟨a, ha, haU⟩ ↦ ?_⟩⟩
    · have hFu : U ∈ (Filter.comap Subtype.val F).grill := by
        rw [← image_val_mem_grill_map_iff, hmap_comap]
        simpa [e] using hF
      have ha : (⟨x, trivial⟩ : Set.univ) ∈ U := hcl hFu (by
        rw [mem_subspace_iff, hmap_comap]
        exact hx)
      exact ⟨⟨x, trivial⟩, ha, rfl⟩
    · obtain ⟨a, haU, rfl⟩ := hxU
      have hmem : U ∈ Filter.comap Subtype.val F := hop ⟨a, by
        rw [mem_subspace_iff, hmap_comap]
        exact hx, haU⟩
      obtain ⟨S, hSF, hSU⟩ := Filter.mem_comap.mp hmem
      exact Filter.mem_of_superset hSF fun y hyS ↦ ⟨⟨y, trivial⟩, hSU hyS, rfl⟩
    · have hF' : (e '' U) ∈ (Filter.map Subtype.val F).grill := by
        simpa [e] using image_val_mem_grill_map_iff.mpr hF
      obtain ⟨b, hbU, hba⟩ := hcl hF' ha
      exact Subtype.ext hba.symm ▸ hbU
    · have hmem : (e '' U) ∈ Filter.map Subtype.val F :=
        hop ⟨a.val, ha, ⟨a, haU, rfl⟩⟩
      exact Filter.mem_of_superset (Filter.mem_map.mp hmem) fun b ⟨c, hcU, hcb⟩ ↦
        Subtype.ext hcb.symm ▸ hcU
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · have hpre : IsClopen (subspace L Set.univ) (e ⁻¹' U) :=
      (himg (e ⁻¹' U)).mpr (by simpa [Equiv.image_preimage] using hU)
    rcases h (e ⁻¹' U) hpre with h0 | h1
    · left; simpa [Equiv.image_preimage] using congrArg (e '' ·) h0
    · right; simpa [Equiv.image_preimage] using congrArg (e '' ·) h1
  · rcases h (e '' U) ((himg U).mp hU) with h0 | h1
    · left; simpa using congrArg (e ⁻¹' ·) h0
    · right; simpa using congrArg (e ⁻¹' ·) h1

/-- The empty set is connected in every filter limit operator. -/
lemma isConnectedSubset_empty (L : Filter X → Set X) : IsConnectedSubset L ∅ := by
  intro U _
  left
  ext ⟨_, h⟩
  exact False.elim h

/-- Every singleton `{x}` is connected in a filter limit operator. -/
lemma isConnectedSubset_singleton (L : Filter X → Set X) (x : X) :
    IsConnectedSubset L {x} := by
  intro U _
  by_cases hx : (⟨x, rfl⟩ : ({x} : Set X)) ∈ U
  · right
    ext ⟨y, hy⟩
    subst hy
    simpa using hx
  · left
    ext ⟨y, hy⟩
    subst hy
    simpa using hx

/-- Subspace connectedness is preserved when passing to a coarser filter limit operator. -/
lemma IsConnectedSubset.mono {L₁ L₂ : Filter X → Set X} {A : Set X} (h : IsFiner L₁ L₂)
    (hA : IsConnectedSubset L₁ A) : IsConnectedSubset L₂ A :=
  hA.of_isFiner (isFiner_subspace h A)

private lemma isClosed_pretopologicalModification_iff {Z : Type*} {M : Filter Z → Set Z}
    (hM : IsKentSpace M) {C : Set Z} :
    IsClosed (pretopologicalModification M) C ↔ IsClosed M C := by
  rw [isClosed_iff_adherence_subset, isClosed_iff_adherence_subset,
    pretopologicalModification_eq_adherenceLimit_adherence,
    adherence_adherenceLimit (isCechClosureOp_adherence hM)]

/-- A subset `A : Set X` of a Kent convergence space is connected in `L` if and only if it is
connected in the pretopological modification `pretopologicalModification L`. -/
theorem isConnectedSubset_pretopologicalModification_iff {L : Filter X → Set X}
    (hL : IsKentSpace L) (A : Set X) :
    IsConnectedSubset L A ↔ IsConnectedSubset (pretopologicalModification L) A := by
  refine ⟨fun h ↦ h.mono (isFiner_pretopologicalModification L), fun h ↦ ?_⟩
  rw [isConnectedSubset_iff, isConnected_iff_isConnected_topologicalModification]
  have hsub :
      IsConnected (topologicalModification (pretopologicalModification (subspace L A))) := by
    rw [← isConnected_iff_isConnected_topologicalModification,
      pretopologicalModification_subspace hL.1 A]
    exact h
  refine hsub.of_isFiner ?_
  intro F a ha C hCF hC
  exact ha C hCF ((isClosed_pretopologicalModification_iff (hL.subspace A)).mpr hC)

private lemma isClopen_comap {Y : Type*} {L : Filter Y → Set Y} {f : X → Y} {U : Set Y}
    (hU : IsClopen L U) : IsClopen (comap L f) (f ⁻¹' U) := by
  refine ⟨fun F hF x hx ↦ ?_, fun F ⟨x, hx, hxU⟩ ↦ Filter.mem_map.mp (hU.2 ⟨f x, hx, hxU⟩)⟩
  have hFi : U ∈ (Filter.map f F).grill := by
    simp only [Filter.mem_grill_iff, Filter.mem_map] at hF ⊢
    intro S hS
    obtain ⟨a, haS, haU⟩ := hF (f ⁻¹' S) hS
    exact ⟨f a, haS, haU⟩
  exact hU.1 hFi hx

private lemma isClopen_subspace_preimage_inclusion {L : Filter X → Set X} {A B : Set X}
    (hAB : A ⊆ B) {U : Set B} (hU : IsClopen (subspace L B) U) :
    IsClopen (subspace L A) (Set.inclusion hAB ⁻¹' U) := by
  have heq : subspace L A = comap (subspace L B) (Set.inclusion hAB) := by
    ext F a
    simp only [subspace, mem_comap_iff, Filter.map_map]
    rfl
  rw [heq]
  exact isClopen_comap hU

private lemma isClosed_image_val_of_isClosed {L : Filter X → Set X} (hL : IsPreconvergence L)
    {C : Set X} (hC : IsClosed L C) {V : Set C} (hV : IsClosed (subspace L C) V) :
    IsClosed L (Subtype.val '' V) := by
  rw [isClosed_iff_adherence_subset]
  intro x hx
  have hxC : x ∈ C := isClosed_iff_adherence_subset.mp hC <|
    (isAdherenceOp_adherence L).monotone (by rintro _ ⟨b, _, rfl⟩; exact b.property) hx
  have hadh : (⟨x, hxC⟩ : C) ∈ adherence (subspace L C) V := by
    rw [adherence_subspace hL]
    exact hx
  exact ⟨⟨x, hxC⟩, isClosed_iff_adherence_subset.mp hV hadh, rfl⟩

/-- Dolecki–Mynard adherence-sandwich connectedness (Proposition XII.1.25): if `A` is connected in
`L` and `A ⊆ B ⊆ adherence L A`, then `B` is also connected in `L`. -/
theorem IsConnectedSubset.of_subset_adherence {L : Filter X → Set X} (hL : IsKentSpace L)
    {A B : Set X} (hA : IsConnectedSubset L A) (hAB : A ⊆ B) (hBadh : B ⊆ adherence L A) :
    IsConnectedSubset L B := by
  intro U hU
  have hmem_of_closed {V : Set B} (hV : IsClosed (subspace L B) V)
      (hAV : A ⊆ Subtype.val '' V) : ∀ b : B, b ∈ V := fun b ↦
    isClosed_iff_adherence_subset.mp hV <| by
      rw [adherence_subspace hL.1]
      exact (isAdherenceOp_adherence L).monotone hAV (hBadh b.property)
  rcases hA (Set.inclusion hAB ⁻¹' U) (isClopen_subspace_preimage_inclusion hAB hU) with
    hEmpty | hUniv
  · left
    ext b
    simp only [Set.mem_empty_iff_false, iff_false]
    refine hmem_of_closed (isOpen_iff_isClosed_compl.mp hU.2) (fun x hxA ↦ ?_) b
    refine ⟨⟨x, hAB hxA⟩, fun hxU ↦ ?_, rfl⟩
    have ha' : (⟨x, hxA⟩ : A) ∈ Set.inclusion hAB ⁻¹' U := hxU
    rw [hEmpty] at ha'
    exact ha'
  · right
    ext b
    simp only [Set.mem_univ, iff_true]
    refine hmem_of_closed hU.1 (fun x hxA ↦ ?_) b
    have ha' : (⟨x, hxA⟩ : A) ∈ (Set.univ : Set A) := trivial
    rw [← hUniv] at ha'
    exact ⟨⟨x, hAB hxA⟩, ha', rfl⟩

/-- If `S : Set X` is connected in a Kent convergence space `L`, then its induced closure
`FilterConvergence.closure L S` is also connected in `L`. -/
theorem IsConnectedSubset.closure {L : Filter X → Set X} (hL : IsKentSpace L) {S : Set X}
    (hS : IsConnectedSubset L S) : IsConnectedSubset L (FilterConvergence.closure L S) := by
  let _ : TopologicalSpace X := topologicalModificationTopology hL
  -- Step 1: `S` is preconnected in the induced topological modification topology.
  have hS_pre : IsPreconnected S := by
    rw [isPreconnected_iff_preconnectedSpace]
    have hS_top : IsConnectedSubset (topologicalModification L) S :=
      hS.mono (isFiner_topologicalModification L)
    rw [← topologicalLimit_topologicalModificationTopology hL, isConnectedSubset_iff] at hS_top
    have hind : subspace (@topologicalLimit X (topologicalModificationTopology hL)) S =
        @topologicalLimit S (inferInstance : TopologicalSpace S) := by
      ext F a
      rw [mem_subspace_iff, mem_topologicalLimit_iff, mem_topologicalLimit_iff,
        nhds_induced, Filter.map_le_iff_le_comap]
    rw [hind] at hS_top
    have hkent_S : IsKentSpace (@topologicalLimit S (inferInstance : TopologicalSpace S)) :=
      isKentSpace_topologicalLimit
    have htop_eq : topologicalModificationTopology hkent_S =
        (inferInstance : TopologicalSpace S) := by
      ext U
      rw [isOpen_topologicalModificationTopology_iff, isOpen_iff_isClosed_compl,
        isClosed_iff_adherence_subset, ← isClosed_compl_iff]
      refine ⟨fun h ↦ ?_, fun h a ha ↦ ?_⟩
      · rw [← closure_eq_iff_isClosed]
        refine Set.Subset.antisymm (fun x hx ↦ h ?_) _root_.subset_closure
        rw [mem_closure_iff_nhds] at hx
        exact ⟨𝓝 x, fun T hT ↦ hx T hT, mem_topologicalLimit_iff.mpr le_rfl⟩
      · by_contra haU
        have hnhds : U ∈ 𝓝 a := compl_compl U ▸ h.isOpen_compl.mem_nhds haU
        rcases ha with ⟨F, hF, haF⟩
        obtain ⟨y, hyU, hyUc⟩ := hF U (mem_topologicalLimit_iff.mp haF hnhds)
        exact hyUc hyU
    have htop_pre : @PreconnectedSpace S (topologicalModificationTopology hkent_S) =
        @PreconnectedSpace S (inferInstance : TopologicalSpace S) :=
      congrArg (@PreconnectedSpace S) htop_eq
    exact htop_pre ▸ (isConnected_iff_preconnectedSpace hkent_S).mp hS_top
  -- Step 2: Transfer preconnectedness of the closure back to clopen subsets of `closure L S`.
  have hcl_pre : IsPreconnected (FilterConvergence.closure L S) :=
    closure_topologicalModificationTopology_eq hL S ▸ hS_pre.closure
  intro U hU
  have htop_clU : _root_.IsClosed (Subtype.val '' U) :=
    (isClosed_topologicalModificationTopology_iff hL).mpr
      (isClosed_image_val_of_isClosed hL.1 (isClosed_closure L S) hU.1)
  have htop_clUc : _root_.IsClosed (Subtype.val '' Uᶜ) :=
    (isClosed_topologicalModificationTopology_iff hL).mpr
      (isClosed_image_val_of_isClosed hL.1 (isClosed_closure L S)
        (isOpen_iff_isClosed_compl.mp hU.2))
  have hcov_open :
      FilterConvergence.closure L S ⊆ (Subtype.val '' Uᶜ)ᶜ ∪ (Subtype.val '' U)ᶜ := by
    intro x hx
    by_cases hmem : (⟨x, hx⟩ : FilterConvergence.closure L S) ∈ U
    · left
      rintro ⟨b, hbUc, hba⟩
      exact hbUc ((Subtype.ext hba : b = ⟨x, hx⟩) ▸ hmem)
    · right
      rintro ⟨b, hbU, hba⟩
      exact hmem ((Subtype.ext hba : b = ⟨x, hx⟩) ▸ hbU)
  by_cases h1 : (FilterConvergence.closure L S ∩ (Subtype.val '' Uᶜ)ᶜ).Nonempty
  · by_cases h2 : (FilterConvergence.closure L S ∩ (Subtype.val '' U)ᶜ).Nonempty
    · exfalso
      obtain ⟨x, hxS, h1x, h2x⟩ := hcl_pre (Subtype.val '' Uᶜ)ᶜ (Subtype.val '' U)ᶜ
        htop_clUc.isOpen_compl htop_clU.isOpen_compl hcov_open h1 h2
      by_cases hmem : (⟨x, hxS⟩ : FilterConvergence.closure L S) ∈ U
      · exact h2x ⟨⟨x, hxS⟩, hmem, rfl⟩
      · exact h1x ⟨⟨x, hxS⟩, hmem, rfl⟩
    · right
      rw [Set.not_nonempty_iff_eq_empty] at h2
      ext a
      simp only [Set.mem_univ, iff_true]
      by_contra haU
      exact Set.eq_empty_iff_forall_notMem.mp h2 a.val
        ⟨a.property, fun ⟨b, hbU, hba⟩ ↦ haU (Subtype.ext hba ▸ hbU)⟩
  · left
    rw [Set.not_nonempty_iff_eq_empty] at h1
    ext a
    simp only [Set.mem_empty_iff_false, iff_false]
    intro haU
    exact Set.eq_empty_iff_forall_notMem.mp h1 a.val
      ⟨a.property, fun ⟨b, hbUc, hba⟩ ↦ hbUc (Subtype.ext hba ▸ haU)⟩

/-- If `{A i : i : ι}` is a family of connected subsets of `(X, L)` with nonempty intersection,
then `⋃ i, A i` is also connected in `L`. -/
theorem isConnectedSubset_iUnion {ι : Sort*} {L : Filter X → Set X} {A : ι → Set X}
    (hA : ∀ i : ι, IsConnectedSubset L (A i)) (hne : (⋂ i : ι, A i).Nonempty) :
    IsConnectedSubset L (⋃ i : ι, A i) := by
  intro U hU
  obtain ⟨x₀, hx₀⟩ := hne
  have hmem_of_clopen {V : Set (⋃ j, A j)} (hV : IsClopen (subspace L (⋃ j, A j)) V)
      (i : ι) (hx₀i : x₀ ∈ A i)
      (hx₀V : (⟨x₀, Set.mem_iUnion.mpr ⟨i, hx₀i⟩⟩ : (⋃ j, A j)) ∈ V) :
      ∀ a : A i, (⟨a.val, Set.mem_iUnion.mpr ⟨i, a.property⟩⟩ : (⋃ j, A j)) ∈ V := by
    have hsub : A i ⊆ ⋃ j, A j := Set.subset_iUnion A i
    rcases hA i (Set.inclusion hsub ⁻¹' V) (isClopen_subspace_preimage_inclusion hsub hV) with
      hEmpty | hUniv
    · have h0 : (⟨x₀, hx₀i⟩ : A i) ∈ Set.inclusion hsub ⁻¹' V := hx₀V
      rw [hEmpty] at h0
      exact False.elim h0
    · intro a
      have ha' : a ∈ (Set.univ : Set (A i)) := trivial
      rw [← hUniv] at ha'
      exact ha'
  rcases isEmpty_or_nonempty ι with hempty | ⟨⟨i₀⟩⟩
  · left
    ext ⟨x, hx⟩
    obtain ⟨i, _⟩ := Set.mem_iUnion.mp hx
    exact False.elim (IsEmpty.false i)
  · have hx₀i₀ : x₀ ∈ A i₀ := Set.mem_iInter.mp hx₀ i₀
    by_cases hx₀U : (⟨x₀, Set.mem_iUnion.mpr ⟨i₀, hx₀i₀⟩⟩ : (⋃ j, A j)) ∈ U
    · right
      ext ⟨x, hx⟩
      simp only [Set.mem_univ, iff_true]
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
      exact hmem_of_clopen hU i (Set.mem_iInter.mp hx₀ i) hx₀U ⟨x, hxi⟩
    · left
      ext ⟨x, hx⟩
      simp only [Set.mem_empty_iff_false, iff_false]
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
      exact hmem_of_clopen (isClopen_compl_iff.mpr hU) i (Set.mem_iInter.mp hx₀ i) hx₀U ⟨x, hxi⟩

end Connectedness

section IteratedAdherence

universe u

variable {X : Type u}

/-- Transfinite iterated adherence `adh_L^α(A)` indexed by ordinals `α : Ordinal.{u}`:
`adh_L^0(A) = A` and `adh_L^α(A) = adherence L (⋃_{β < α} adh_L^β(A))` for `α > 0`. -/
@[expose] noncomputable def iteratedAdherence (L : Filter X → Set X) (α : Ordinal.{u}) (A : Set X) :
    Set X :=
  WellFounded.fix wellFounded_lt
    (fun (o : Ordinal.{u}) (rec : ∀ β : Ordinal.{u}, β < o → Set X) ↦
      if o = 0 then A else adherence L (⋃ (β : Ordinal.{u}) (hβ : β < o), rec β hβ))
    α

/-- At ordinal `0`, `iteratedAdherence L 0 A` equals `A`. -/
@[simp, grind =]
lemma iteratedAdherence_zero (L : Filter X → Set X) (A : Set X) :
    iteratedAdherence L 0 A = A := by
  rw [iteratedAdherence, WellFounded.fix_eq]
  simp

/-- At any positive ordinal `0 < α`, `iteratedAdherence L α A` is the adherence of the union of
all strictly earlier iterates. -/
lemma iteratedAdherence_pos (L : Filter X → Set X) {α : Ordinal.{u}} (hα : 0 < α) (A : Set X) :
    iteratedAdherence L α A =
      adherence L (⋃ (β : Ordinal.{u}) (_ : β < α), iteratedAdherence L β A) := by
  rw [iteratedAdherence, WellFounded.fix_eq]
  simp [ne_of_gt hα, iteratedAdherence]

/-- For a centered filter limit operator `L`, `iteratedAdherence L α A` is monotone in the
ordinal `α`. -/
lemma iteratedAdherence_mono_ordinal {L : Filter X → Set X} (hL : IsCentered L)
    {α β : Ordinal.{u}} (hαβ : α ≤ β) (A : Set X) :
    iteratedAdherence L α A ⊆ iteratedAdherence L β A := by
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · exact Set.Subset.rfl
  · have hpos : 0 < β := lt_of_le_of_lt (bot_le : (0 : Ordinal.{u}) ≤ α) hlt
    rw [iteratedAdherence_pos L hpos A]
    refine (Set.subset_iUnion₂ (s := fun (γ : Ordinal.{u}) (_ : γ < β) ↦
      iteratedAdherence L γ A) α hlt).trans ?_
    exact fun y hy ↦ ⟨pure y, fun S hS ↦ ⟨y, hS, hy⟩, hL y⟩

/-- At a successor ordinal `α + 1`, `iteratedAdherence L (α + 1) A` equals
`adherence L (iteratedAdherence L α A)` when `L` is centered. -/
@[simp]
lemma iteratedAdherence_succ {L : Filter X → Set X} (hL : IsCentered L) (α : Ordinal.{u})
    (A : Set X) :
    iteratedAdherence L (α + 1) A = adherence L (iteratedAdherence L α A) := by
  rw [← Order.succ_eq_add_one]
  have hpos : (0 : Ordinal.{u}) < Order.succ α :=
    lt_of_le_of_lt (bot_le : (0 : Ordinal.{u}) ≤ α) (Order.lt_succ α)
  rw [iteratedAdherence_pos L hpos A]
  congr 1
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun β hβ ↦
    iteratedAdherence_mono_ordinal hL (Order.lt_succ_iff.mp hβ) A) ?_
  exact Set.subset_iUnion₂ (s := fun (γ : Ordinal.{u}) (_ : γ < Order.succ α) ↦
    iteratedAdherence L γ A) α (Order.lt_succ α)

/-- Every ordinal iterate `iteratedAdherence L α A` is contained in
`FilterConvergence.closure L A`. -/
lemma iteratedAdherence_subset_closure (L : Filter X → Set X) (α : Ordinal.{u}) (A : Set X) :
    iteratedAdherence L α A ⊆ FilterConvergence.closure L A := by
  refine wellFounded_lt.induction (C := fun o ↦ iteratedAdherence L o A ⊆
    FilterConvergence.closure L A) α fun α ih ↦ ?_
  rcases eq_or_lt_of_le (bot_le : (0 : Ordinal.{u}) ≤ α) with h0 | hpos
  · rw [Ordinal.bot_eq_zero] at h0
    subst h0
    rw [iteratedAdherence_zero]
    exact subset_closure L A
  · rw [Ordinal.bot_eq_zero] at hpos
    rw [iteratedAdherence_pos L hpos A]
    have hunion : (⋃ (β : Ordinal.{u}) (_ : β < α), iteratedAdherence L β A) ⊆
        FilterConvergence.closure L A :=
      Set.iUnion₂_subset fun β hβ ↦ ih β hβ
    exact ((isAdherenceOp_adherence L).monotone hunion).trans
      (isClosed_iff_adherence_subset.mp (isClosed_closure L A))

/-- Transfinite stabilization: in any Kent convergence space `(X, L)`, there exists an ordinal
`α : Ordinal.{u}` such that `iteratedAdherence L α A = FilterConvergence.closure L A`. -/
theorem exists_iteratedAdherence_eq_closure {L : Filter X → Set X} (hL : IsKentSpace L)
    (A : Set X) :
    ∃ α : Ordinal.{u}, iteratedAdherence L α A = FilterConvergence.closure L A := by
  by_contra hno
  push Not at hno
  have hstrict : ∀ α : Ordinal.{u},
      iteratedAdherence L α A ≠ iteratedAdherence L (α + 1) A := by
    intro α heq
    apply hno α
    refine Set.Subset.antisymm (iteratedAdherence_subset_closure L α A)
      (closure_minimal ?_ ?_)
    · rw [isClosed_iff_adherence_subset, ← iteratedAdherence_succ hL.2 α A, ← heq]
    · have h0 : iteratedAdherence L 0 A ⊆ iteratedAdherence L α A :=
        iteratedAdherence_mono_ordinal hL.2 (bot_le : (0 : Ordinal.{u}) ≤ α) A
      rwa [iteratedAdherence_zero] at h0
  let o : Ordinal.{u} := (Order.succ (Cardinal.mk (Set X))).ord
  let emb := Ordinal.typein (· < · : o.ToType → o.ToType → Prop)
  let f : o.ToType → Set X := fun i ↦ iteratedAdherence L (emb i) A
  have hne_of_lt {i j : o.ToType} (hlt : i < j) : f i ≠ f j := fun hij ↦ by
    have hsub : iteratedAdherence L (Order.succ (emb i)) A ⊆
        iteratedAdherence L (emb j) A :=
      iteratedAdherence_mono_ordinal hL.2 (Order.succ_le_of_lt (emb.strictMono hlt)) A
    have hsub' : iteratedAdherence L (Order.succ (emb i)) A ⊆
        iteratedAdherence L (emb i) A := by
      have hfj : iteratedAdherence L (emb j) A = iteratedAdherence L (emb i) A := hij.symm
      rwa [hfj] at hsub
    exact hstrict (emb i)
      (Set.Subset.antisymm (iteratedAdherence_mono_ordinal hL.2 (Order.le_succ _) A) hsub')
  have hinj : Function.Injective f := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (hne_of_lt hlt)
    · rfl
    · exact absurd hij.symm (hne_of_lt hgt)
  have hcard : Cardinal.mk o.ToType ≤ Cardinal.mk (Set X) :=
    Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_toType, Cardinal.card_ord] at hcard
  exact not_le_of_gt (Order.lt_succ (Cardinal.mk (Set X))) hcard

/-- If `A : Set X` is connected in a Kent convergence space `(X, L)`, then `iteratedAdherence L α A`
is connected in `L` for every ordinal `α : Ordinal.{u}`. -/
theorem IsConnectedSubset.iteratedAdherence {L : Filter X → Set X} (hL : IsKentSpace L)
    {A : Set X} (hA : IsConnectedSubset L A) (α : Ordinal.{u}) :
    IsConnectedSubset L (FilterConvergence.iteratedAdherence L α A) := by
  rcases Set.eq_empty_or_nonempty A with rfl | hneA
  · have hcl0 : FilterConvergence.closure L ∅ = ∅ :=
      Set.subset_empty_iff.mp (closure_minimal
        (isClosed_iff_adherence_subset.mpr (by rw [(isAdherenceOp_adherence L).1]))
        (Set.empty_subset _))
    have hempty : FilterConvergence.iteratedAdherence L α ∅ = ∅ :=
      Set.subset_empty_iff.mp ((iteratedAdherence_subset_closure L α ∅).trans hcl0.subset)
    rw [hempty]
    exact isConnectedSubset_empty L
  · refine wellFounded_lt.induction
        (C := fun o ↦ IsConnectedSubset L (FilterConvergence.iteratedAdherence L o A))
        α fun α ih ↦ ?_
    rcases eq_or_lt_of_le (bot_le : (0 : Ordinal.{u}) ≤ α) with h0 | hpos
    · rw [Ordinal.bot_eq_zero] at h0
      subst h0
      rw [iteratedAdherence_zero]
      exact hA
    · rw [Ordinal.bot_eq_zero] at hpos
      rw [iteratedAdherence_pos L hpos A]
      let ι := {β : Ordinal.{u} // β < α}
      let B : ι → Set X := fun β ↦ FilterConvergence.iteratedAdherence L β.val A
      have hBconn : ∀ β : ι, IsConnectedSubset L (B β) := fun β ↦ ih β.val β.property
      have hBne : (⋂ β : ι, B β).Nonempty := by
        obtain ⟨x₀, hx₀⟩ := hneA
        refine ⟨x₀, Set.mem_iInter.mpr fun β ↦ ?_⟩
        have h0 : x₀ ∈ FilterConvergence.iteratedAdherence L 0 A := by simpa using hx₀
        exact iteratedAdherence_mono_ordinal hL.2 (bot_le : (0 : Ordinal.{u}) ≤ β.val) A h0
      have hunion_eq : (⋃ (β : Ordinal.{u}) (_ : β < α),
          FilterConvergence.iteratedAdherence L β A) = ⋃ β : ι, B β := by
        ext x
        simp [ι, B]
      rw [hunion_eq]
      exact @IsConnectedSubset.of_subset_adherence X L hL (⋃ β : ι, B β)
        (adherence L (⋃ β : ι, B β)) (isConnectedSubset_iUnion hBconn hBne)
        (fun y hy ↦ ⟨pure y, fun S hS ↦ ⟨y, hS, hy⟩, hL.2 y⟩) Set.Subset.rfl

end IteratedAdherence

section Examples

/-- The three-point directed-step pretopological space `FilterConvergence.directedStepLimit` on
`Fin 3` is connected. -/
theorem isConnected_directedStepLimit : IsConnected directedStepLimit := by
  have hclosed_univ {V : Set (Fin 3)} (hV : IsClosed directedStepLimit V) (h0 : (0 : Fin 3) ∈ V) :
      V = Set.univ := by
    have h1 : (1 : Fin 3) ∈ V := isClosed_iff_adherence_subset.mp hV <| by
      rw [adherence_directedStepLimit, mem_directedStepAdherence_iff]
      exact Or.inr (Or.inl ⟨h0, rfl⟩)
    have h2 : (2 : Fin 3) ∈ V := isClosed_iff_adherence_subset.mp hV <| by
      rw [adherence_directedStepLimit, mem_directedStepAdherence_iff]
      exact Or.inr (Or.inr ⟨h1, rfl⟩)
    ext x
    simp only [Set.mem_univ, iff_true]
    rcases x with ⟨_ | _ | _ | n, hn⟩
    · exact h0
    · exact h1
    · exact h2
    · omega
  intro U ⟨hcl, hop⟩
  by_cases h0 : (0 : Fin 3) ∈ U
  · exact Or.inr (hclosed_univ hcl h0)
  · left
    have hcompl : Uᶜ = Set.univ := hclosed_univ (isOpen_iff_isClosed_compl.mp hop) h0
    simpa using congrArg compl hcompl

/-- The singleton `{0}` is connected in `FilterConvergence.directedStepLimit`. -/
theorem isConnectedSubset_singleton_zero_directedStepLimit :
    IsConnectedSubset directedStepLimit ({0} : Set (Fin 3)) :=
  isConnectedSubset_singleton directedStepLimit 0

/-- The second iterated adherence of `{0}` in `FilterConvergence.directedStepLimit` reaches all of
`Fin 3`. -/
theorem iteratedAdherence_two_singleton_zero_directedStepLimit :
    iteratedAdherence directedStepLimit 2 ({0} : Set (Fin 3)) = Set.univ := by
  have h2 : (2 : Ordinal.{0}) = (0 : Ordinal.{0}) + 1 + 1 := by
    rw [zero_add]
    exact one_add_one_eq_two.symm
  rw [h2, iteratedAdherence_succ isPretopologicalSpace_directedStepLimit.1.2,
    iteratedAdherence_succ isPretopologicalSpace_directedStepLimit.1.2,
    iteratedAdherence_zero, adherence_adherence_singleton_zero_directedStepLimit]

end Examples

end FilterConvergence
