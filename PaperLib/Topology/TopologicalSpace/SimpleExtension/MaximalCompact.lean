module

public import PaperLib.Topology.TopologicalSpace.SimpleExtension.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.UnitInterval

import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.NoetherianSpace

/-!
# Maximal Compact Topologies

This module develops the general theory of maximal compact topological spaces via simple
extensions (`PaperLib.TopologicalSpace.simpleExtension`), establishes their characterizations in
terms of compact-versus-closed subsets and continuous bijections, proves that every maximal
compact space is $T_1$ and every compact Hausdorff space is maximal compact, and supplies
nontrivial infinite positive and negative witnesses.

Given a compact topology `t` on `X` and a subset `A : Set X`, the simple extension
`simpleExtension t A` remains compact if and only if `Aᶜ` is `t`-compact. Consequently, in any
maximal compact space `X`, a subset is compact if and only if it is closed, every maximal compact
space is `T1Space`, and every continuous bijection from a compact space onto a maximal compact
space is an open map (hence a homeomorphism). Conversely, for a `CompactSpace Y`, each of these
properties characterizes `IsMaximalCompact Y` (`isMaximalCompact_tfae`), whereas `[CompactSpace Y]`
is sharp: discrete `ℕ` fails compactness yet satisfies the continuous-bijection property vacuously.
Every compact Hausdorff space is maximal compact, illustrated by the unit interval `[0, 1]`,
`OnePoint ℕ`, and the Alexandroff topology `alexandroffTopology a` on any type `α` at a
distinguished point `a : α`, while `CofiniteTopology (OnePoint ℕ)` and
`(ℕ, TopologicalSpace.cofinite)` show that compact `T1Space` spaces need not be maximal compact.

## Main declarations

- `PaperLib.TopologicalSpace.simpleExtension_compactSpace_iff`: compactness of
  `simpleExtension t A` is equivalent to compactness of `Aᶜ` when `t` is compact.
- `PaperLib.TopologicalSpace.IsMaximalCompact.isClosed_of_isCompact`,
  `PaperLib.TopologicalSpace.IsMaximalCompact.isCompact_iff_isClosed`,
  `PaperLib.TopologicalSpace.isMaximalCompact_iff_isCompact_iff_isClosed`: maximal compact
  topologies coincide with compact spaces in which every compact subset is closed (equivalently,
  spaces in which compact sets and closed sets coincide).
- `PaperLib.TopologicalSpace.IsMaximalCompact.t1Space`: every maximal compact space is `T1Space`.
- `PaperLib.TopologicalSpace.IsMaximalCompact.isClosedMap_of_continuous`,
  `PaperLib.TopologicalSpace.IsMaximalCompact.isOpenMap_of_continuous_bijective`,
  `PaperLib.TopologicalSpace.Continuous.isOpenMap_of_bijective_of_compactSpace_of_isMaximalCompact`,
  `PaperLib.TopologicalSpace.IsMaximalCompact.isHomeomorph_of_continuous_bijective`,
  `PaperLib.TopologicalSpace.homeomorphOfContinuousBijective`,
  `PaperLib.TopologicalSpace.Continuous.homeoOfEquivCompactToMaximalCompact`: continuous maps from
  compact spaces to maximal compact spaces are closed, and continuous bijections are open maps and
  homeomorphisms.
- `PaperLib.TopologicalSpace.isMaximalCompact_iff_continuous_bijective_isOpenMap`,
  `PaperLib.TopologicalSpace.isMaximalCompact_iff_continuous_bijective_isHomeomorph`,
  `PaperLib.TopologicalSpace.isMaximalCompact_iff_continuous_equiv_symm`,
  `PaperLib.TopologicalSpace.isMaximalCompact_tfae`: equivalence between maximal compactness,
  equality of compact and closed families, and the continuous-bijection homeomorphism property for
  compact spaces.
- `PaperLib.TopologicalSpace.isMaximalCompact_of_compactSpace_t2Space`: every compact Hausdorff
  space is maximal compact.
- `PaperLib.TopologicalSpace.alexandroffTopology`,
  `PaperLib.TopologicalSpace.alexandroffTopology_def`,
  `PaperLib.TopologicalSpace.isOpen_alexandroffTopology_iff`,
  `PaperLib.TopologicalSpace.isClosed_alexandroffTopology_iff`,
  `PaperLib.TopologicalSpace.compactSpace_alexandroffTopology`,
  `PaperLib.TopologicalSpace.t2Space_alexandroffTopology`,
  `PaperLib.TopologicalSpace.t1Space_alexandroffTopology`,
  `PaperLib.TopologicalSpace.isMaximalCompact_alexandroffTopology`,
  `PaperLib.TopologicalSpace.isMaximalCompact_alexandroffTopology_nat`,
  `PaperLib.TopologicalSpace.t1Space_alexandroffTopology_nat`,
  `PaperLib.TopologicalSpace.t2Space_alexandroffTopology_nat`,
  `PaperLib.TopologicalSpace.isMaximalCompact_unitInterval`,
  `PaperLib.TopologicalSpace.isMaximalCompact_onePoint_nat`,
  `PaperLib.TopologicalSpace.not_isMaximalCompact_nat_discrete`,
  `PaperLib.TopologicalSpace.vacuous_continuous_bijective_nat_discrete`,
  `PaperLib.TopologicalSpace.not_isMaximalCompact_nat_cofinite`,
  `PaperLib.TopologicalSpace.not_isMaximalCompact_cofiniteTopology_onePoint_nat`: Alexandroff
  compact Hausdorff topologies and infinite positive/negative sharpness witnesses on
  `Set.Icc (0 : ℝ) 1`, `ℕ`, and `OnePoint ℕ`.

## References

* Samer Al Ghour, Zanyar A. Ameen, *Soft Maximal Topologies*, arXiv:2208.07691 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Set TopologicalSpace
open scoped Topology

universe u

namespace PaperLib.TopologicalSpace

private lemma isCompact_of_le {X : Type*} {t₁ t₂ : TopologicalSpace X} (h : t₁ ≤ t₂)
    {K : Set X} (hK : @IsCompact X t₁ K) : @IsCompact X t₂ K := by
  let _ := t₁
  have hid : @Continuous X X t₁ t₂ id := @continuous_id_of_le X t₁ t₂ h
  simpa only [Set.image_id] using @IsCompact.image X X t₁ t₂ K id hK hid

/-! ### Compactness of simple extensions -/

section SimpleExtensionCompact

/-- Extending a compact topology `t` on `X` by a subset `A : Set X` preserves compactness if and
only if the complement `Aᶜ` is `t`-compact. -/
theorem simpleExtension_compactSpace_iff {X : Type*} [t : TopologicalSpace X]
    (hc : CompactSpace X) (A : Set X) :
    @CompactSpace X (simpleExtension t A) ↔ IsCompact Aᶜ := by
  constructor
  · intro hcs
    have hcA : @IsCompact X (simpleExtension t A) Aᶜ :=
      @IsClosed.isCompact X (simpleExtension t A) Aᶜ hcs isClosed_simpleExtension_compl_self
    exact isCompact_of_le simpleExtension_le hcA
  · intro hAc
    refine @isCompact_univ_iff X (simpleExtension t A) |>.mp ?_
    refine @isCompact_of_finite_subcover X (simpleExtension t A) Set.univ fun {ι} W hWo hcov ↦ ?_
    classical
    choose U V hUo hVo hW using fun i ↦ isOpen_simpleExtension_iff.mp (hWo i)
    have hcovU : Aᶜ ⊆ ⋃ i, U i := by
      intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ x))
      rw [hW i] at hi
      rcases hi with hxU | ⟨-, hxA⟩
      · exact Set.mem_iUnion.mpr ⟨i, hxU⟩
      · exact False.elim (hx hxA)
    obtain ⟨s₁, hs₁⟩ := hAc.elim_finite_subcover U hUo hcovU
    have hcovUV : (Set.univ : Set X) ⊆ ⋃ i, U i ∪ V i := by
      intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
      rw [hW i] at hi
      rcases hi with hxU | ⟨hxV, -⟩
      · exact Set.mem_iUnion.mpr ⟨i, Or.inl hxU⟩
      · exact Set.mem_iUnion.mpr ⟨i, Or.inr hxV⟩
    obtain ⟨s₂, hs₂⟩ := hc.isCompact_univ.elim_finite_subcover (fun i ↦ U i ∪ V i)
      (fun i ↦ (hUo i).union (hVo i)) hcovUV
    refine ⟨s₁ ∪ s₂, fun x _ ↦ ?_⟩
    by_cases hxA : x ∈ A
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs₂ (Set.mem_univ x))
      simp only [Set.mem_iUnion, exists_prop] at hi ⊢
      rcases hi with ⟨his, hxU | hxV⟩
      · refine ⟨i, Finset.mem_union_right s₁ his, ?_⟩
        rw [hW i]
        exact Or.inl hxU
      · refine ⟨i, Finset.mem_union_right s₁ his, ?_⟩
        rw [hW i]
        exact Or.inr ⟨hxV, hxA⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs₁ hxA)
      simp only [Set.mem_iUnion, exists_prop] at hi ⊢
      rcases hi with ⟨his, hxU⟩
      refine ⟨i, Finset.mem_union_left s₂ his, ?_⟩
      rw [hW i]
      exact Or.inl hxU

end SimpleExtensionCompact

/-! ### Characterizations and separation properties of maximal compact spaces -/

section MaximalCompact

/-- In a maximal compact topological space, every compact subset is closed. -/
theorem IsMaximalCompact.isClosed_of_isCompact {X : Type*} [t : TopologicalSpace X]
    (h : IsMaximalCompact X) {K : Set X} (hK : IsCompact K) : IsClosed K := by
  by_contra hnot
  have hnotopen : ¬ IsOpen Kᶜ := fun ho ↦ hnot (isOpen_compl_iff.mp ho)
  have hlt : simpleExtension t Kᶜ < t := simpleExtension_lt_of_not_isOpen hnotopen
  have hc : @CompactSpace X (simpleExtension t Kᶜ) :=
    (simpleExtension_compactSpace_iff h.compactSpace Kᶜ).mpr (by simpa only [compl_compl] using hK)
  exact h.not_compactSpace_of_lt hlt hc

/-- In a maximal compact space, a subset is compact if and only if it is closed. -/
theorem IsMaximalCompact.isCompact_iff_isClosed {X : Type*} [TopologicalSpace X]
    (h : IsMaximalCompact X) {K : Set X} : IsCompact K ↔ IsClosed K :=
  have := h.compactSpace
  ⟨h.isClosed_of_isCompact, IsClosed.isCompact⟩

/-- A topological space `X` is maximal compact if and only if its compact subsets are precisely
its closed subsets. -/
theorem isMaximalCompact_iff_isCompact_iff_isClosed {X : Type*} [t : TopologicalSpace X] :
    IsMaximalCompact X ↔ ∀ K : Set X, IsCompact K ↔ IsClosed K := by
  constructor
  · intro h K
    exact h.isCompact_iff_isClosed
  · intro hK
    have hc : CompactSpace X := ⟨(hK Set.univ).mpr isClosed_univ⟩
    rw [isMaximalCompact_iff]
    refine ⟨hc, fun t' hlt hct' ↦ ?_⟩
    have hnotle : ¬ t ≤ t' := hlt.not_ge
    obtain ⟨W, hW_t', hW_not⟩ : ∃ W, IsOpen[t'] W ∧ ¬ IsOpen[t] W := by
      by_contra! hsub
      exact hnotle hsub
    have hWc_t' : @IsCompact X t' Wᶜ :=
      @IsClosed.isCompact X t' Wᶜ hct' (@IsOpen.isClosed_compl X t' W hW_t')
    have hWc_t : @IsCompact X t Wᶜ := isCompact_of_le hlt.le hWc_t'
    exact hW_not ((@isClosed_compl_iff X t W).mp ((hK Wᶜ).mp hWc_t))

/-- Every maximal compact space is `T1Space`. -/
theorem IsMaximalCompact.t1Space {X : Type*} [TopologicalSpace X]
    (h : IsMaximalCompact X) : T1Space X :=
  ⟨fun _ ↦ h.isClosed_of_isCompact isCompact_singleton⟩

/-- Every continuous map from a compact space into a maximal compact space is a closed map. -/
theorem IsMaximalCompact.isClosedMap_of_continuous {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hY : IsMaximalCompact Y) [CompactSpace X]
    {f : X → Y} (hcont : Continuous f) : IsClosedMap f :=
  fun _ hC ↦ hY.isClosed_of_isCompact (hC.isCompact.image hcont)

/-- Every continuous bijection from a compact space onto a maximal compact space is an open
map. -/
theorem IsMaximalCompact.isOpenMap_of_continuous_bijective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hY : IsMaximalCompact Y) [CompactSpace X]
    {f : X → Y} (hcont : Continuous f) (hbij : Function.Bijective f) : IsOpenMap f := by
  intro U hU
  have hclosed : IsClosed (f '' Uᶜ) := hY.isClosedMap_of_continuous hcont Uᶜ hU.isClosed_compl
  rw [Set.image_compl_eq hbij, isClosed_compl_iff] at hclosed
  exact hclosed

/-- Dot-notation variant of
`PaperLib.TopologicalSpace.IsMaximalCompact.isOpenMap_of_continuous_bijective` on `Continuous f`. -/
theorem Continuous.isOpenMap_of_bijective_of_compactSpace_of_isMaximalCompact {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] {f : X → Y}
    (hcont : Continuous f) (hbij : Function.Bijective f) (hY : IsMaximalCompact Y) :
    IsOpenMap f :=
  hY.isOpenMap_of_continuous_bijective hcont hbij

/-- Every continuous bijection from a compact space onto a maximal compact space satisfies
`IsHomeomorph`. -/
theorem IsMaximalCompact.isHomeomorph_of_continuous_bijective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hY : IsMaximalCompact Y) [CompactSpace X]
    {f : X → Y} (hcont : Continuous f) (hbij : Function.Bijective f) : IsHomeomorph f :=
  ⟨hcont, hY.isOpenMap_of_continuous_bijective hcont hbij, hbij⟩

/-- Bundled homeomorphism induced by a continuous bijection from a compact space onto a maximal
compact space. -/
@[expose]
noncomputable def homeomorphOfContinuousBijective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hY : IsMaximalCompact Y) [CompactSpace X]
    {f : X → Y} (hcont : Continuous f) (hbij : Function.Bijective f) : X ≃ₜ Y :=
  (Equiv.ofBijective f hbij).toHomeomorphOfContinuousOpen hcont
    (hY.isOpenMap_of_continuous_bijective hcont hbij)

/-- Evaluation of `PaperLib.TopologicalSpace.homeomorphOfContinuousBijective`. -/
@[simp, grind =]
theorem homeomorphOfContinuousBijective_apply {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hY : IsMaximalCompact Y) [CompactSpace X]
    {f : X → Y} (hcont : Continuous f) (hbij : Function.Bijective f) (x : X) :
    homeomorphOfContinuousBijective hY hcont hbij x = f x :=
  rfl

/-- Left inverse simplification for
`PaperLib.TopologicalSpace.homeomorphOfContinuousBijective`. -/
@[simp]
theorem homeomorphOfContinuousBijective_symm_apply_apply {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hY : IsMaximalCompact Y) [CompactSpace X]
    {f : X → Y} (hcont : Continuous f) (hbij : Function.Bijective f) (x : X) :
    (homeomorphOfContinuousBijective hY hcont hbij).symm (f x) = x :=
  (homeomorphOfContinuousBijective hY hcont hbij).symm_apply_apply x

/-- Right inverse identity for `PaperLib.TopologicalSpace.homeomorphOfContinuousBijective`. -/
theorem apply_homeomorphOfContinuousBijective_symm {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hY : IsMaximalCompact Y) [CompactSpace X]
    {f : X → Y} (hcont : Continuous f) (hbij : Function.Bijective f) (y : Y) :
    f ((homeomorphOfContinuousBijective hY hcont hbij).symm y) = y :=
  (homeomorphOfContinuousBijective hY hcont hbij).apply_symm_apply y

/-- A continuous equivalence from a compact space onto a maximal compact space is a
homeomorphism. -/
@[expose]
def Continuous.homeoOfEquivCompactToMaximalCompact {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] (hY : IsMaximalCompact Y)
    {f : X ≃ Y} (hf : Continuous f) : X ≃ₜ Y :=
  f.toHomeomorphOfContinuousOpen hf (hY.isOpenMap_of_continuous_bijective hf f.bijective)

/-- Evaluation of `PaperLib.TopologicalSpace.Continuous.homeoOfEquivCompactToMaximalCompact`. -/
@[simp, grind =]
theorem Continuous.homeoOfEquivCompactToMaximalCompact_apply {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] (hY : IsMaximalCompact Y)
    {f : X ≃ Y} (hf : Continuous f) (x : X) :
    Continuous.homeoOfEquivCompactToMaximalCompact hY hf x = f x :=
  rfl

/-- Inverse evaluation of
`PaperLib.TopologicalSpace.Continuous.homeoOfEquivCompactToMaximalCompact`. -/
@[simp, grind =]
theorem Continuous.homeoOfEquivCompactToMaximalCompact_symm_apply {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] (hY : IsMaximalCompact Y)
    {f : X ≃ Y} (hf : Continuous f) (y : Y) :
    (Continuous.homeoOfEquivCompactToMaximalCompact hY hf).symm y = f.symm y :=
  rfl

/-- A compact topological space `Y` (in universe `u`) is maximal compact if and only if every
continuous bijection onto `Y` from any compact space `X` (in universe `u`) is an open map.
The `[CompactSpace Y]` hypothesis is sharp: see
`PaperLib.TopologicalSpace.vacuous_continuous_bijective_nat_discrete`. -/
theorem isMaximalCompact_iff_continuous_bijective_isOpenMap {Y : Type u}
    [tY : TopologicalSpace Y] [CompactSpace Y] :
    IsMaximalCompact Y ↔
      ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] (f : X → Y),
        Continuous f → Function.Bijective f → IsOpenMap f := by
  constructor
  · intro hY X _ _ f hcont hbij
    exact hY.isOpenMap_of_continuous_bijective hcont hbij
  · intro hopen
    rw [isMaximalCompact_iff]
    refine ⟨inferInstance, fun t' hlt ht' ↦ ?_⟩
    have hid_cont : @Continuous Y Y t' tY id := @continuous_id_of_le Y t' tY hlt.le
    have hid_open : @IsOpenMap Y Y t' tY id :=
      @hopen Y t' ht' id hid_cont Function.bijective_id
    have hnotle : ¬ tY ≤ t' := hlt.not_ge
    obtain ⟨U, hU_t', hU_not⟩ : ∃ U, IsOpen[t'] U ∧ ¬ IsOpen[tY] U := by
      by_contra! hsub
      exact hnotle hsub
    exact hU_not (by simpa only [Set.image_id] using hid_open U hU_t')

/-- A compact space `Y` (in universe `u`) is maximal compact if and only if every continuous
bijection from a compact space `X` (in universe `u`) onto `Y` satisfies `IsHomeomorph`. -/
theorem isMaximalCompact_iff_continuous_bijective_isHomeomorph {Y : Type u}
    [TopologicalSpace Y] [CompactSpace Y] :
    IsMaximalCompact Y ↔
      ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] (f : X → Y),
        Continuous f → Function.Bijective f → IsHomeomorph f := by
  rw [isMaximalCompact_iff_continuous_bijective_isOpenMap]
  exact ⟨fun h X _ _ f hcont hbij ↦ ⟨hcont, h f hcont hbij, hbij⟩,
    fun h X _ _ f hcont hbij ↦ (h f hcont hbij).isOpenMap⟩

/-- A compact space `Y` (in universe `u`) is maximal compact if and only if every continuous
equivalence from a compact space `X` (in universe `u`) onto `Y` has continuous inverse. -/
theorem isMaximalCompact_iff_continuous_equiv_symm {Y : Type u}
    [TopologicalSpace Y] [CompactSpace Y] :
    IsMaximalCompact Y ↔
      ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] (e : X ≃ Y),
        Continuous e → Continuous e.symm := by
  rw [isMaximalCompact_iff_continuous_bijective_isOpenMap]
  constructor
  · intro h X _ _ e hcont
    exact e.continuous_symm_iff.mpr (h e hcont e.bijective)
  · intro h X _ _ f hcont hbij
    exact (Equiv.ofBijective f hbij).continuous_symm_iff.mp
      (h (Equiv.ofBijective f hbij) hcont)

/-- Three-way `List.TFAE` equivalence for a compact space `Y` (in universe `u`): maximal
compactness, equality of compact and closed subsets, and openness of every continuous bijection
from a compact space `X` (in universe `u`) onto `Y`. -/
theorem isMaximalCompact_tfae {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] :
    List.TFAE
      [IsMaximalCompact Y,
        ∀ K : Set Y, IsCompact K ↔ IsClosed K,
        ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] (f : X → Y),
          Continuous f → Function.Bijective f → IsOpenMap f] := by
  refine List.tfae_of_forall (b := IsMaximalCompact Y) fun P hP ↦ ?_
  rcases List.mem_cons.mp hP with rfl | hP
  · exact Iff.rfl
  rcases List.mem_cons.mp hP with rfl | hP
  · exact isMaximalCompact_iff_isCompact_iff_isClosed.symm
  rcases List.mem_singleton.mp hP with rfl
  exact isMaximalCompact_iff_continuous_bijective_isOpenMap.symm

/-- Every compact Hausdorff space is maximal compact. -/
theorem isMaximalCompact_of_compactSpace_t2Space {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : IsMaximalCompact X := by
  rw [isMaximalCompact_iff_isCompact_iff_isClosed]
  exact fun _ ↦ ⟨IsCompact.isClosed, IsClosed.isCompact⟩

end MaximalCompact

/-! ### Alexandroff compactifications and infinite sharpness witnesses -/

section Witnesses

/-- The Alexandroff one-point compactification topology on a type `α` with accumulation point
`a : α`: a set `U : Set α` is open if and only if `a ∉ U` or `Uᶜ` is finite. -/
@[expose, instance_reducible]
def alexandroffTopology {α : Type*} (a : α) : TopologicalSpace α where
  IsOpen s := a ∈ s → sᶜ.Finite
  isOpen_univ := by simp
  isOpen_inter s t := by
    rintro hs ht ⟨has, hat⟩
    rw [compl_inter]
    exact (hs has).union (ht hat)
  isOpen_sUnion S h := by
    rintro ⟨t, htS, hat⟩
    rw [compl_sUnion]
    exact Set.Finite.sInter (Set.mem_image_of_mem _ htS) (h t htS hat)

/-- Definitional equality for `PaperLib.TopologicalSpace.alexandroffTopology`. -/
theorem alexandroffTopology_def {α : Type*} (a : α) :
    IsOpen[alexandroffTopology a] = fun s : Set α ↦ a ∈ s → sᶜ.Finite :=
  rfl

/-- A set `s : Set α` is open in `alexandroffTopology a` if and only if `a ∉ s` or `sᶜ` is
finite. -/
theorem isOpen_alexandroffTopology_iff {α : Type*} (a : α) (s : Set α) :
    IsOpen[alexandroffTopology a] s ↔ a ∉ s ∨ sᶜ.Finite :=
  imp_iff_not_or

/-- A set `s : Set α` is closed in `alexandroffTopology a` if and only if `a ∈ s` or `s` is
finite. -/
theorem isClosed_alexandroffTopology_iff {α : Type*} (a : α) (s : Set α) :
    IsClosed[alexandroffTopology a] s ↔ a ∈ s ∨ s.Finite := by
  rw [← @isOpen_compl_iff α s (alexandroffTopology a), isOpen_alexandroffTopology_iff]
  simp only [Set.mem_compl_iff, not_not, compl_compl]

/-- For every type `α` and `a : α`, `alexandroffTopology a` is compact. -/
theorem compactSpace_alexandroffTopology {α : Type*} (a : α) :
    @CompactSpace α (alexandroffTopology a) := by
  refine @isCompact_univ_iff α (alexandroffTopology a) |>.mp ?_
  refine @isCompact_of_finite_subcover α (alexandroffTopology a) Set.univ
    fun {ι} U hUo hcov ↦ ?_
  classical
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ a))
  have hfin : (U i₀)ᶜ.Finite := by
    rcases (isOpen_alexandroffTopology_iff a (U i₀)).mp (hUo i₀) with hnot | hfin
    · exact False.elim (hnot hi₀)
    · exact hfin
  choose g hg using fun (x : ↑(U i₀)ᶜ) ↦ Set.mem_iUnion.mp (hcov (Set.mem_univ x.val))
  refine ⟨insert i₀ (hfin.toFinset.attach.image
    (fun x ↦ g ⟨x.val, hfin.mem_toFinset.mp x.property⟩)), ?_⟩
  intro x _
  by_cases hx : x ∈ U i₀
  · exact Set.mem_iUnion.mpr ⟨i₀, Set.mem_iUnion.mpr ⟨Finset.mem_insert_self _ _, hx⟩⟩
  · have hx' : x ∈ hfin.toFinset := hfin.mem_toFinset.mpr hx
    refine Set.mem_iUnion.mpr ⟨g ⟨x, hx⟩, Set.mem_iUnion.mpr ⟨Finset.mem_insert_of_mem ?_, hg _⟩⟩
    exact Finset.mem_image.mpr ⟨⟨x, hx'⟩, Finset.mem_attach _ _, rfl⟩

/-- For every type `α` and `a : α`, `alexandroffTopology a` is Hausdorff (`T2Space`). -/
theorem t2Space_alexandroffTopology {α : Type*} (a : α) :
    @T2Space α (alexandroffTopology a) := by
  refine @T2Space.mk α (alexandroffTopology a) fun x y hxy ↦ ?_
  by_cases hx : x = a
  · subst hx
    refine ⟨{y}ᶜ, {y}, ?_, ?_, fun h ↦ hxy (Set.mem_singleton_iff.mp h), rfl,
      _root_.disjoint_compl_left⟩
    · exact (isOpen_alexandroffTopology_iff x {y}ᶜ).mpr (Or.inr (by simp))
    · exact (isOpen_alexandroffTopology_iff x {y}).mpr
        (Or.inl fun h ↦ hxy (Set.mem_singleton_iff.mp h))
  · by_cases hy : y = a
    · subst hy
      refine ⟨{x}, {x}ᶜ, ?_, ?_, rfl, fun h ↦ hx (Set.mem_singleton_iff.mp h).symm,
        _root_.disjoint_compl_right⟩
      · exact (isOpen_alexandroffTopology_iff y {x}).mpr
          (Or.inl fun h ↦ hx (Set.mem_singleton_iff.mp h).symm)
      · exact (isOpen_alexandroffTopology_iff y {x}ᶜ).mpr (Or.inr (by simp))
    · refine ⟨{x}, {y}, ?_, ?_, rfl, rfl, Set.disjoint_singleton.mpr hxy⟩
      · exact (isOpen_alexandroffTopology_iff a {x}).mpr
          (Or.inl fun h ↦ hx (Set.mem_singleton_iff.mp h).symm)
      · exact (isOpen_alexandroffTopology_iff a {y}).mpr
          (Or.inl fun h ↦ hy (Set.mem_singleton_iff.mp h).symm)

/-- For every type `α` and `a : α`, `alexandroffTopology a` is `T1Space`. -/
theorem t1Space_alexandroffTopology {α : Type*} (a : α) :
    @T1Space α (alexandroffTopology a) :=
  let _ := alexandroffTopology a
  let _ := t2Space_alexandroffTopology a
  inferInstance

/-- For every type `α` and `a : α`, `alexandroffTopology a` is maximal compact. -/
theorem isMaximalCompact_alexandroffTopology {α : Type*} (a : α) :
    @IsMaximalCompact α (alexandroffTopology a) :=
  let _ := alexandroffTopology a
  let _ := compactSpace_alexandroffTopology a
  let _ := t2Space_alexandroffTopology a
  isMaximalCompact_of_compactSpace_t2Space

/-- The unit interval `Set.Icc (0 : ℝ) 1` is maximal compact. -/
theorem isMaximalCompact_unitInterval : IsMaximalCompact (Set.Icc (0 : ℝ) 1) :=
  isMaximalCompact_of_compactSpace_t2Space

/-- `ℕ` with the discrete topology `⊥` is not maximal compact (since it is infinite and discrete,
hence not compact). -/
theorem not_isMaximalCompact_nat_discrete : ¬ @IsMaximalCompact ℕ ⊥ := by
  intro h
  have hc : @CompactSpace ℕ ⊥ := @IsMaximalCompact.compactSpace ℕ ⊥ h
  have hfin : (Set.univ : Set ℕ).Finite :=
    let _ : TopologicalSpace ℕ := ⊥
    let _ : DiscreteTopology ℕ := discreteTopology_bot ℕ
    hc.isCompact_univ.finite_of_discrete
  exact Set.infinite_univ hfin

/-- The continuous-bijection open-map property holds vacuously on `(ℕ, ⊥)`, demonstrating that
`[CompactSpace Y]` is sharp in `isMaximalCompact_iff_continuous_bijective_isOpenMap` and
`isMaximalCompact_tfae`. -/
theorem vacuous_continuous_bijective_nat_discrete :
    ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X] (f : X → ℕ),
      @Continuous X ℕ _ ⊥ f → Function.Bijective f → @IsOpenMap X ℕ _ ⊥ f := by
  intro X _ _ f hcont hbij
  exfalso
  have hcomp : @IsCompact ℕ ⊥ Set.univ := by
    rw [← hbij.surjective.range_eq, ← Set.image_univ]
    exact @IsCompact.image X ℕ _ ⊥ Set.univ f isCompact_univ hcont
  have hfin : (Set.univ : Set ℕ).Finite :=
    let _ : TopologicalSpace ℕ := ⊥
    let _ : DiscreteTopology ℕ := discreteTopology_bot ℕ
    hcomp.finite_of_discrete
  exact Set.infinite_univ hfin

/-- `ℕ` equipped with the Alexandroff topology at `0` (`0 ∉ U ∨ Uᶜ.Finite`) is maximal
compact. -/
theorem isMaximalCompact_alexandroffTopology_nat :
    @IsMaximalCompact ℕ (alexandroffTopology 0) :=
  isMaximalCompact_alexandroffTopology 0

/-- `ℕ` equipped with the Alexandroff topology at `0` is `T1Space`. -/
theorem t1Space_alexandroffTopology_nat : @T1Space ℕ (alexandroffTopology 0) :=
  t1Space_alexandroffTopology 0

/-- `ℕ` equipped with the Alexandroff topology at `0` is `T2Space`. -/
theorem t2Space_alexandroffTopology_nat : @T2Space ℕ (alexandroffTopology 0) :=
  t2Space_alexandroffTopology 0

/-- Mathlib's one-point compactification `OnePoint ℕ` of discrete `ℕ` is maximal compact. -/
theorem isMaximalCompact_onePoint_nat : IsMaximalCompact (OnePoint ℕ) :=
  isMaximalCompact_of_compactSpace_t2Space

/-- `ℕ` with the cofinite topology `TopologicalSpace.cofinite` is compact and `T1Space`, yet fails
to be maximal compact because `alexandroffTopology (0 : ℕ)` is a strictly finer compact
topology. -/
theorem not_isMaximalCompact_nat_cofinite :
    ¬ @IsMaximalCompact ℕ _root_.TopologicalSpace.cofinite := by
  intro hmax
  have hle : alexandroffTopology (0 : ℕ) ≤ _root_.TopologicalSpace.cofinite := by
    intro s hs
    rw [isOpen_alexandroffTopology_iff]
    by_cases h0 : (0 : ℕ) ∈ s
    · exact Or.inr (hs ⟨0, h0⟩)
    · exact Or.inl h0
  have hnotle : ¬ _root_.TopologicalSpace.cofinite ≤ alexandroffTopology (0 : ℕ) := by
    intro hle'
    have h1_open : IsOpen[_root_.TopologicalSpace.cofinite] ({1} : Set ℕ) :=
      hle' {1} ((isOpen_alexandroffTopology_iff 0 {1}).mpr (Or.inl (by simp)))
    have h1_fin : ({1} : Set ℕ)ᶜ.Finite := h1_open ⟨1, rfl⟩
    exact (Set.infinite_univ.sdiff (Set.finite_singleton 1))
      (by simpa only [Set.compl_eq_univ_sdiff] using h1_fin)
  have hlt : alexandroffTopology (0 : ℕ) < _root_.TopologicalSpace.cofinite :=
    lt_of_le_not_ge hle hnotle
  exact (@IsMaximalCompact.not_compactSpace_of_lt ℕ _root_.TopologicalSpace.cofinite hmax)
    hlt (compactSpace_alexandroffTopology 0)

/-- `CofiniteTopology (OnePoint ℕ)` is compact and `T1Space`, yet not maximal compact:
`CofiniteTopology.of : OnePoint ℕ → CofiniteTopology (OnePoint ℕ)` is a continuous bijection from
a compact space whose inverse is not continuous. -/
theorem not_isMaximalCompact_cofiniteTopology_onePoint_nat :
    ¬ IsMaximalCompact (CofiniteTopology (OnePoint ℕ)) := by
  intro hmax
  have hopen : IsOpenMap (@CofiniteTopology.of (OnePoint ℕ)) :=
    hmax.isOpenMap_of_continuous_bijective CofiniteTopology.continuous_of
      CofiniteTopology.of.bijective
  exact OnePoint.not_continuous_cofiniteTopology_of_symm
    (CofiniteTopology.of.continuous_symm_iff.mpr hopen)

end Witnesses

end PaperLib.TopologicalSpace
