/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Cardinal.IrreducibleMap
public import PaperLib.Topology.Cardinal.Tightness
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Instances.CantorSet

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.IsClosedRestrict

/-!
# Subset $\pi$-Bases and Subset $\pi$-Character

This module develops subset $\pi$-bases (`TopologicalSpace.IsSetPiBase`) and the subset
$\pi$-character $\pi\chi(F, X)$ (`TopologicalSpace.setPiCharacter`) of a subset $F \subseteq X$
in a topological space $X$ under standard Lean axioms, proves monotonicity under subset inclusion,
invariance under homeomorphisms, and bounds along continuous closed surjections and irreducible
continuous surjections, establishes the compact-Hausdorff $G_\lambda$-avoidance implication and
Mednikov's $G_\lambda$-avoidance characterization on Cartesian products of first-countable
compact Hausdorff spaces, and provides sharpness and evaluation witnesses on Alexandroff
one-point compactifications, Cantor cubes $A \to \mathrm{Bool}$, and the middle-thirds Cantor
set.

## Main declarations

- `TopologicalSpace.IsSetPiBase`, `TopologicalSpace.isSetPiBase_def`,
  `TopologicalSpace.isSetPiBase_iff`, `TopologicalSpace.IsSetPiBase.isOpen`,
  `TopologicalSpace.IsSetPiBase.nonempty`, `TopologicalSpace.IsSetPiBase.exists_subset`,
  `TopologicalSpace.IsSetPiBase.mono_set`, `TopologicalSpace.not_isSetPiBase_empty`,
  `TopologicalSpace.isSetPiBase_image_homeomorph`,
  `TopologicalSpace.isSetPiBase_image_homeomorph_iff`: subset $\pi$-bases and their basic API.
- `TopologicalSpace.setPiCharacter`, `TopologicalSpace.setPiCharacter_def`,
  `TopologicalSpace.bddBelow_setPiCharacter_set`,
  `TopologicalSpace.nonempty_setPiCharacter_set`, `TopologicalSpace.setPiCharacter_empty`,
  `TopologicalSpace.setPiCharacter_le_of_isSetPiBase`,
  `TopologicalSpace.exists_isSetPiBase_card_eq_setPiCharacter`,
  `TopologicalSpace.le_setPiCharacter_iff`, `TopologicalSpace.setPiCharacter_lt_iff`,
  `TopologicalSpace.setPiCharacter_le_of_subset`,
  `TopologicalSpace.setPiCharacter_image_homeomorph`: subset $\pi$-character, order
  characterizations, and homeomorphism invariance.
- `TopologicalSpace.setPiCharacter_singleton_le_pointCharacter`,
  `TopologicalSpace.setPiCharacter_preimage_singleton_le_pointCharacter`,
  `TopologicalSpace.setPiCharacter_image_le_of_isIrreducibleMap`: bounds by point character and
  behavior under closed surjections and irreducible maps.
- `TopologicalSpace.aleph0_le_setPiCharacter_iff_interior_eq_empty`,
  `TopologicalSpace.aleph0_le_setPiCharacter_iff`,
  `TopologicalSpace.not_sInter_subset_of_le_setPiCharacter`,
  `TopologicalSpace.le_setPiCharacter_pi_iff`: $G_\lambda$-avoidance for general $T_1$ spaces at
  $\aleph_0$, general compact Hausdorff spaces at arbitrary infinite cardinals, and Mednikov's
  characterization on products of first-countable compact Hausdorff spaces.
- `TopologicalSpace.setPiCharacter_infty_onePoint`,
  `TopologicalSpace.not_sInter_subset_infty_onePoint`,
  `TopologicalSpace.setPiCharacter_singleton_cantorCube`,
  `TopologicalSpace.setPiCharacter_singleton_cantorSet`: concrete evaluations and sharpness
  witnesses on Alexandroff one-point compactifications, Cantor cubes, and the Cantor set.

## References

* E. Shchepin, V. Valov, *On homogeneity of Cantor cubes*, arXiv:2109.07214 (2021) (source
  licensed under CC0 1.0).
-/

public section

open Set Cardinal

namespace TopologicalSpace

universe u

section BasicAPI

/-- A family $\mathcal{U}$ of subsets of a topological space $X$ is a *subset $\pi$-base at $F$*
if every $U \in \mathcal{U}$ is open and nonempty, and every open neighborhood $W \supseteq F$
contains some $U \in \mathcal{U}$. -/
def IsSetPiBase {X : Type*} [TopologicalSpace X] (F : Set X) (𝒰 : Set (Set X)) : Prop :=
  (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) ∧ ∀ W : Set X, IsOpen W → F ⊆ W → ∃ U ∈ 𝒰, U ⊆ W

/-- Definitional unfolding of `TopologicalSpace.IsSetPiBase`. -/
theorem isSetPiBase_def {X : Type*} [TopologicalSpace X] (F : Set X) (𝒰 : Set (Set X)) :
    IsSetPiBase F 𝒰 =
      ((∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) ∧
        ∀ W : Set X, IsOpen W → F ⊆ W → ∃ U ∈ 𝒰, U ⊆ W) :=
  propext Iff.rfl

/-- Equivalence characterization of `TopologicalSpace.IsSetPiBase`. -/
theorem isSetPiBase_iff {X : Type*} [TopologicalSpace X] {F : Set X} {𝒰 : Set (Set X)} :
    IsSetPiBase F 𝒰 ↔
      (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) ∧
        ∀ W : Set X, IsOpen W → F ⊆ W → ∃ U ∈ 𝒰, U ⊆ W :=
  iff_of_eq (isSetPiBase_def F 𝒰)

/-- Every member of a subset $\pi$-base is open. -/
theorem IsSetPiBase.isOpen {X : Type*} [TopologicalSpace X] {F : Set X} {𝒰 : Set (Set X)}
    (h𝒰 : IsSetPiBase F 𝒰) {U : Set X} (hU : U ∈ 𝒰) : IsOpen U :=
  (h𝒰.1 U hU).1

/-- Every member of a subset $\pi$-base is nonempty. -/
theorem IsSetPiBase.nonempty {X : Type*} [TopologicalSpace X] {F : Set X} {𝒰 : Set (Set X)}
    (h𝒰 : IsSetPiBase F 𝒰) {U : Set X} (hU : U ∈ 𝒰) : U.Nonempty :=
  (h𝒰.1 U hU).2

/-- Every open neighborhood of $F$ contains a member of any subset $\pi$-base at $F$. -/
theorem IsSetPiBase.exists_subset {X : Type*} [TopologicalSpace X] {F : Set X}
    {𝒰 : Set (Set X)} (h𝒰 : IsSetPiBase F 𝒰) {W : Set X} (hW : IsOpen W) (hFW : F ⊆ W) :
    ∃ U ∈ 𝒰, U ⊆ W :=
  h𝒰.2 W hW hFW

/-- If $F_1 \subseteq F_2$, every subset $\pi$-base at $F_1$ is also a subset $\pi$-base at
$F_2$. -/
theorem IsSetPiBase.mono_set {X : Type*} [TopologicalSpace X] {F₁ F₂ : Set X}
    {𝒰 : Set (Set X)} (h𝒰 : IsSetPiBase F₁ 𝒰) (hsub : F₁ ⊆ F₂) : IsSetPiBase F₂ 𝒰 :=
  ⟨h𝒰.1, fun W hW hFW ↦ h𝒰.2 W hW (hsub.trans hFW)⟩

/-- The empty subset $\emptyset \subseteq X$ admits no subset $\pi$-base. -/
theorem not_isSetPiBase_empty {X : Type*} [TopologicalSpace X] (𝒰 : Set (Set X)) :
    ¬ IsSetPiBase (∅ : Set X) 𝒰 := by
  intro h𝒰
  obtain ⟨U, hU, hUempty⟩ := h𝒰.exists_subset isOpen_empty (empty_subset ∅)
  exact (h𝒰.nonempty hU).ne_empty (subset_empty_iff.mp hUempty)

/-- Homeomorphisms transport subset $\pi$-bases via direct image. -/
theorem isSetPiBase_image_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {F : Set X} {𝒰 : Set (Set X)} (h𝒰 : IsSetPiBase F 𝒰) :
    IsSetPiBase (e '' F) ((Set.image e) '' 𝒰) := by
  refine ⟨?_, fun W hWo hFW ↦ ?_⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact ⟨e.isOpenMap U (h𝒰.isOpen hU), (h𝒰.nonempty hU).image e⟩
  · obtain ⟨U, hU, hUW⟩ := h𝒰.exists_subset (hWo.preimage e.continuous) (image_subset_iff.mp hFW)
    exact ⟨e '' U, mem_image_of_mem _ hU, image_subset_iff.mpr hUW⟩

/-- Direct-image equivalence for subset $\pi$-bases under a homeomorphism. -/
theorem isSetPiBase_image_homeomorph_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {F : Set X} {𝒰 : Set (Set X)} :
    IsSetPiBase (e '' F) ((Set.image e) '' 𝒰) ↔ IsSetPiBase F 𝒰 := by
  refine ⟨fun h ↦ ?_, isSetPiBase_image_homeomorph e⟩
  have himg := isSetPiBase_image_homeomorph e.symm h
  have hF : e.symm '' (e '' F) = F := by ext x; simp
  have hU : (Set.image e.symm) '' ((Set.image e) '' 𝒰) = 𝒰 := by
    ext U
    simp only [mem_image, exists_exists_and_eq_and]
    refine ⟨fun ⟨V, hV, heq⟩ ↦ ?_, fun hU ↦ ⟨U, hU, by ext x; simp⟩⟩
    have hVU : V = U := by
      ext x
      have hx := Set.ext_iff.mp heq x
      simpa using hx
    exact hVU ▸ hV
  rwa [hF, hU] at himg

/-- The *subset $\pi$-character* $\pi\chi(F, X)$ of a subset $F \subseteq X$ is the smallest
cardinality of a subset $\pi$-base at $F$ in $X$. -/
noncomputable def setPiCharacter {X : Type u} [TopologicalSpace X] (F : Set X) : Cardinal.{u} :=
  sInf {#𝒰 | (𝒰 : Set (Set X)) (_ : IsSetPiBase F 𝒰)}

/-- Definitional unfolding of `TopologicalSpace.setPiCharacter`. -/
theorem setPiCharacter_def {X : Type u} [TopologicalSpace X] (F : Set X) :
    setPiCharacter F = sInf {#𝒰 | (𝒰 : Set (Set X)) (_ : IsSetPiBase F 𝒰)} := by
  rfl

/-- The set of cardinalities of subset $\pi$-bases at $F$ is bounded below. -/
theorem bddBelow_setPiCharacter_set {X : Type u} [TopologicalSpace X] (F : Set X) :
    BddBelow {#𝒰 | (𝒰 : Set (Set X)) (_ : IsSetPiBase F 𝒰)} :=
  OrderBot.bddBelow _

/-- For any nonempty subset $F \subseteq X$, the set of cardinalities of subset $\pi$-bases at
$F$ is nonempty. -/
theorem nonempty_setPiCharacter_set {X : Type u} [TopologicalSpace X] {F : Set X}
    (hF : F.Nonempty) : {#𝒰 | (𝒰 : Set (Set X)) (_ : IsSetPiBase F 𝒰)}.Nonempty :=
  ⟨#{U : Set X | IsOpen U ∧ U.Nonempty}, {U : Set X | IsOpen U ∧ U.Nonempty},
    ⟨fun _ hU ↦ hU, fun W hW hFW ↦ ⟨W, ⟨hW, hF.mono hFW⟩, Subset.rfl⟩⟩, rfl⟩

/-- The subset $\pi$-character of the empty set is $0$. -/
@[simp]
theorem setPiCharacter_empty (X : Type u) [TopologicalSpace X] :
    setPiCharacter (∅ : Set X) = 0 := by
  rw [setPiCharacter_def]
  have hempty : {#𝒰 | (𝒰 : Set (Set X)) (_ : IsSetPiBase (∅ : Set X) 𝒰)} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ ⟨𝒰, h𝒰, _⟩ ↦ not_isSetPiBase_empty 𝒰 h𝒰
  rw [hempty, Cardinal.sInf_empty]

/-- Every subset $\pi$-base $\mathcal{U}$ at $F$ bounds `TopologicalSpace.setPiCharacter` from
above by $\#\mathcal{U}$. -/
theorem setPiCharacter_le_of_isSetPiBase {X : Type u} [TopologicalSpace X] {F : Set X}
    {𝒰 : Set (Set X)} (h𝒰 : IsSetPiBase F 𝒰) : setPiCharacter F ≤ #𝒰 :=
  csInf_le (bddBelow_setPiCharacter_set F) ⟨𝒰, h𝒰, rfl⟩

/-- Every nonempty subset $F \subseteq X$ admits a subset $\pi$-base of cardinality equal to
`TopologicalSpace.setPiCharacter`. -/
theorem exists_isSetPiBase_card_eq_setPiCharacter {X : Type u} [TopologicalSpace X] {F : Set X}
    (hF : F.Nonempty) : ∃ 𝒰 : Set (Set X), IsSetPiBase F 𝒰 ∧ #𝒰 = setPiCharacter F :=
  let ⟨𝒰, h𝒰, hcard⟩ := csInf_mem (nonempty_setPiCharacter_set hF)
  ⟨𝒰, h𝒰, hcard⟩

/-- Lower-bound characterization of `TopologicalSpace.setPiCharacter` for nonempty subsets. -/
theorem le_setPiCharacter_iff {X : Type u} [TopologicalSpace X] {F : Set X} (hF : F.Nonempty)
    {κ : Cardinal.{u}} :
    κ ≤ setPiCharacter F ↔ ∀ 𝒰 : Set (Set X), IsSetPiBase F 𝒰 → κ ≤ #𝒰 := by
  rw [setPiCharacter_def,
    le_csInf_iff (bddBelow_setPiCharacter_set F) (nonempty_setPiCharacter_set hF)]
  exact ⟨fun h 𝒰 h𝒰 ↦ h #𝒰 ⟨𝒰, h𝒰, rfl⟩, fun h _ ⟨𝒰, h𝒰, hcard⟩ ↦ hcard ▸ h 𝒰 h𝒰⟩

/-- Strict upper-bound characterization of `TopologicalSpace.setPiCharacter` for nonempty
subsets. -/
theorem setPiCharacter_lt_iff {X : Type u} [TopologicalSpace X] {F : Set X} (hF : F.Nonempty)
    {κ : Cardinal.{u}} :
    setPiCharacter F < κ ↔ ∃ 𝒰 : Set (Set X), IsSetPiBase F 𝒰 ∧ #𝒰 < κ := by
  rw [setPiCharacter_def,
    csInf_lt_iff (bddBelow_setPiCharacter_set F) (nonempty_setPiCharacter_set hF)]
  exact ⟨fun ⟨_, ⟨𝒰, h𝒰, hcard⟩, hlt⟩ ↦ ⟨𝒰, h𝒰, hcard ▸ hlt⟩,
    fun ⟨𝒰, h𝒰, hlt⟩ ↦ ⟨#𝒰, ⟨𝒰, h𝒰, rfl⟩, hlt⟩⟩

/-- Antitonicity of `TopologicalSpace.setPiCharacter` on nonempty subsets: if $\emptyset \neq F_1
\subseteq F_2$, then $\pi\chi(F_2, X) \le \pi\chi(F_1, X)$. -/
theorem setPiCharacter_le_of_subset {X : Type u} [TopologicalSpace X] {F₁ F₂ : Set X}
    (hsub : F₁ ⊆ F₂) (hF₁ : F₁.Nonempty) : setPiCharacter F₂ ≤ setPiCharacter F₁ := by
  obtain ⟨𝒰, h𝒰, hcard⟩ := exists_isSetPiBase_card_eq_setPiCharacter hF₁
  exact (setPiCharacter_le_of_isSetPiBase (h𝒰.mono_set hsub)).trans_eq hcard

/-- Homeomorphism invariance of `TopologicalSpace.setPiCharacter`. -/
theorem setPiCharacter_image_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (F : Set X) :
    setPiCharacter (e '' F) = setPiCharacter F := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  · have hFe : (e '' F).Nonempty := hF.image e
    refine le_antisymm ?_ ?_
    · obtain ⟨𝒰, h𝒰, hcard⟩ := exists_isSetPiBase_card_eq_setPiCharacter hF
      exact (setPiCharacter_le_of_isSetPiBase (isSetPiBase_image_homeomorph e h𝒰)).trans
        (Cardinal.mk_image_le.trans_eq hcard)
    · obtain ⟨𝒱, h𝒱, hcard⟩ := exists_isSetPiBase_card_eq_setPiCharacter hFe
      have hF_back : e.symm '' (e '' F) = F := by ext x; simp
      have hpi := isSetPiBase_image_homeomorph e.symm h𝒱
      rw [hF_back] at hpi
      exact (setPiCharacter_le_of_isSetPiBase hpi).trans (Cardinal.mk_image_le.trans_eq hcard)

end BasicAPI

section MapBounds

/-- If $p : P \to Z$ is a continuous closed surjection and $z \in Z$, then
$\pi\chi(p^{-1}(\{z\}), P) \le \chi(z, Z)$. -/
theorem setPiCharacter_preimage_singleton_le_pointCharacter {P Z : Type u} [TopologicalSpace P]
    [TopologicalSpace Z] {p : P → Z} (hp_cont : Continuous p) (hp_closed : IsClosedMap p)
    (hp_surj : Function.Surjective p) (z : Z) :
    setPiCharacter (p ⁻¹' {z}) ≤ pointCharacter z := by
  obtain ⟨ℬ, ⟨hℬsub, hℬbase⟩, hcard⟩ := exists_eq_pointCharacter z
  have hpi : IsSetPiBase (p ⁻¹' {z}) ((Set.preimage p) '' ℬ) := by
    refine ⟨?_, fun W hWo hsubW ↦ ?_⟩
    · rintro _ ⟨B, hB, rfl⟩
      obtain ⟨x, rfl⟩ := hp_surj z
      exact ⟨(hℬsub hB).1.preimage hp_cont, ⟨x, (hℬsub hB).2⟩⟩
    · obtain ⟨B, hB, hBW⟩ := hℬbase (smallImage p W)
        ⟨hp_closed.isOpen_smallImage hWo, mem_smallImage_iff.mpr fun _ hx ↦ hsubW hx⟩
      exact ⟨p ⁻¹' B, mem_image_of_mem _ hB,
        (preimage_mono hBW).trans (preimage_smallImage_subset p W)⟩
  exact (setPiCharacter_le_of_isSetPiBase hpi).trans (Cardinal.mk_image_le.trans_eq hcard)

/-- For every point $x$ in a topological space $X$, the subset $\pi$-character of $\{x\}$ is at
most the point character $\chi(x, X)$. -/
theorem setPiCharacter_singleton_le_pointCharacter {X : Type u} [TopologicalSpace X] (x : X) :
    setPiCharacter ({x} : Set X) ≤ pointCharacter x :=
  setPiCharacter_preimage_singleton_le_pointCharacter continuous_id IsClosedMap.id
    Function.surjective_id x

/-- If $f : K \to X$ is an irreducible continuous surjection from a compact space $K$ onto a
Hausdorff space $X$ and $S \subseteq K$ is nonempty, then
$\pi\chi(f(S), X) \le \pi\chi(S, K)$. -/
theorem setPiCharacter_image_le_of_isIrreducibleMap {K X : Type u} [TopologicalSpace K]
    [TopologicalSpace X] [CompactSpace K] [T2Space X] {f : K → X} (hf : IsIrreducibleMap f)
    {S : Set K} (hS : S.Nonempty) : setPiCharacter (f '' S) ≤ setPiCharacter S := by
  obtain ⟨𝒰, h𝒰, hcard⟩ := exists_isSetPiBase_card_eq_setPiCharacter hS
  have hpi : IsSetPiBase (f '' S) ((smallImage f) '' 𝒰) := by
    refine ⟨?_, fun W hWo hSW ↦ ?_⟩
    · rintro _ ⟨U, hU, rfl⟩
      exact ⟨hf.isOpen_smallImage (h𝒰.isOpen hU),
        hf.nonempty_smallImage (h𝒰.isOpen hU) (h𝒰.nonempty hU)⟩
    · obtain ⟨U, hU, hUW⟩ :=
        h𝒰.exists_subset (hWo.preimage hf.continuous) (image_subset_iff.mp hSW)
      refine ⟨smallImage f U, mem_image_of_mem _ hU, fun x hx ↦ ?_⟩
      obtain ⟨k, rfl⟩ := hf.surjective x
      exact hUW (mem_smallImage_iff.mp hx k rfl)
  exact (setPiCharacter_le_of_isSetPiBase hpi).trans (Cardinal.mk_image_le.trans_eq hcard)

end MapBounds

section AvoidanceAndMednikov

private lemma mk_finset_le_max_aleph0 (α : Type*) : #(Finset α) ≤ max Cardinal.aleph0 #α := by
  classical
  exact (Cardinal.mk_le_of_surjective fun s : Finset α ↦
    ⟨s.toList, Finset.toList_toFinset s⟩).trans (Cardinal.mk_list_le_max α)

private lemma mk_iUnion_finset_le {ι A : Type u} {lam : Cardinal.{u}}
    (hlam : Cardinal.aleph0 ≤ lam) (hι : #ι ≤ lam) (I : ι → Finset A) :
    #(⋃ i : ι, (I i : Set A)) ≤ lam := calc
  #(⋃ i : ι, (I i : Set A)) ≤ Cardinal.sum (fun i : ι ↦ #(I i : Set A)) :=
    Cardinal.mk_iUnion_le_sum_mk
  _ ≤ Cardinal.sum (fun _ : ι ↦ Cardinal.aleph0.{u}) := Cardinal.sum_le_sum _ _ fun i ↦
    Cardinal.le_aleph0_iff_set_countable.mpr (I i).finite_toSet.countable
  _ = #ι * Cardinal.aleph0 := Cardinal.sum_const' _ _
  _ ≤ lam * Cardinal.aleph0 := mul_le_mul' hι le_rfl
  _ = lam := Cardinal.mul_eq_left hlam hlam Cardinal.aleph0_pos.ne'

private lemma mk_iUnion_finset_lt {ι A : Type u} {tau : Cardinal.{u}}
    (htau : Cardinal.aleph0 ≤ tau) (hι : #ι < tau) (I : ι → Finset A) :
    #(⋃ i : ι, (I i : Set A)) < tau := by
  by_cases hfin : #ι < Cardinal.aleph0
  · have : Finite ι := mk_lt_aleph0_iff.mp hfin
    exact (mk_set_lt_aleph0_iff.mpr
      (Set.finite_iUnion fun i ↦ (I i).finite_toSet)).trans_le htau
  · exact (mk_iUnion_finset_le (le_of_not_gt hfin) le_rfl I).trans_lt hι

private lemma exists_finset_open_pi_subset {ι : Type*} {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] {U : Set (∀ i, Y i)} (hU : IsOpen U) {x : ∀ i, Y i}
    (hx : x ∈ U) : ∃ (I : Finset ι) (V : ∀ i, Set (Y i)),
      (∀ i, IsOpen (V i) ∧ x i ∈ V i) ∧ Set.pi (↑I) V ⊆ U := by
  classical
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU x hx
  refine ⟨I, fun i ↦ if i ∈ I then u i else Set.univ, fun i ↦ ?_,
    fun y hy ↦ hsub fun i hi ↦ ?_⟩
  · dsimp only
    split_ifs with hi
    · exact hu i hi
    · exact ⟨isOpen_univ, trivial⟩
  · have hyi := hy i hi
    simp only [Finset.mem_coe.mp hi, ↓reduceIte] at hyi
    exact hyi

private lemma exists_open_sInter_eq_preimage_domRestrict_singleton
    {A : Type u} {F : A → Type u} [∀ a, TopologicalSpace (F a)] [∀ a, T1Space (F a)]
    [∀ a, FirstCountableTopology (F a)] (D : Set A) (z : ∀ d : D, F d) :
    ∃ 𝒱 : Set (Set (∀ a, F a)),
      (∀ v ∈ 𝒱, IsOpen v) ∧ #𝒱 ≤ #D * Cardinal.aleph0 ∧ ⋂₀ 𝒱 = D.domRestrict ⁻¹' {z} := by
  have hgdelta : ∀ d : ↥D, ∃ V : ℕ → Set (F d), (∀ n, IsOpen (V n)) ∧ {z d} = ⋂ n, V n :=
    fun d ↦ isGδ_iff_eq_iInter_nat.mp (Set.finite_singleton (z d)).isGδ
  choose V hVo hVeq using hgdelta
  let g : ↥D × ℕ → Set (∀ a, F a) := fun p ↦
    (fun y : ∀ a, F a ↦ y p.1.val) ⁻¹' V p.1 p.2
  refine ⟨Set.range g, ?_, Cardinal.mk_range_le.trans_eq (by
      rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]), ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact (hVo p.1 p.2).preimage (continuous_apply p.1.val)
  · ext y
    simp only [Set.mem_sInter, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
      Set.mem_preimage, Set.mem_singleton_iff, g]
    refine ⟨fun hy ↦ funext fun d ↦ ?_, fun hy ⟨d, n⟩ ↦ ?_⟩
    · have hmem : y d.val ∈ ⋂ n, V d n := Set.mem_iInter.mpr fun n ↦ hy (d, n)
      rwa [← hVeq d, Set.mem_singleton_iff] at hmem
    · have hyd : y d.val = z d := congr_fun hy d
      have hmem : y d.val ∈ ({z d} : Set (F d)) := Set.mem_singleton_iff.mpr hyd
      rw [hVeq d] at hmem
      exact Set.mem_iInter.mp hmem n

private lemma exists_domRestrict_singleton_subset_of_isSetPiBase
    {A : Type u} {F : A → Type u} [∀ a, TopologicalSpace (F a)] [∀ a, CompactSpace (F a)]
    [∀ a, T2Space (F a)] {P : Set (∀ a, F a)} (hP_closed : IsClosed P)
    {𝒰 : Set (Set (∀ a, F a))} (h𝒰 : IsSetPiBase P 𝒰) (h𝒰_inf : Cardinal.aleph0 ≤ #𝒰) :
    ∃ (S : Set A) (z : ∀ s : S, F s), #S ≤ #𝒰 ∧ S.domRestrict ⁻¹' {z} ⊆ P := by
  classical
  let X := ∀ a, F a
  have hcyl : ∀ U : ↥𝒰, ∃ (I : Finset A) (V : ∀ a, Set (F a)),
      (Set.pi (↑I) V).Nonempty ∧ Set.pi (↑I) V ⊆ U.val := fun U ↦ by
    obtain ⟨x, hxU⟩ := h𝒰.nonempty U.property
    obtain ⟨I, V, hV, hVsub⟩ := exists_finset_open_pi_subset (h𝒰.isOpen U.property) hxU
    exact ⟨I, V, ⟨x, fun b _ ↦ (hV b).2⟩, hVsub⟩
  choose I V hVne hVsub using hcyl
  let S : Set A := ⋃ U : ↥𝒰, (I U : Set A)
  have hS_le : #S ≤ #↥𝒰 := mk_iUnion_finset_le h𝒰_inf le_rfl I
  have hz : ∃ z : ∀ s : S, F s, S.domRestrict ⁻¹' {z} ⊆ P := by
    by_contra! hno
    have hno' : ∀ z : ∀ s : S, F s, ∃ y : X, S.domRestrict y = z ∧ y ∉ P := fun z ↦ by
      have hz' := hno z
      rw [Set.not_subset] at hz'
      obtain ⟨y, hyz, hyP⟩ := hz'
      exact ⟨y, hyz, hyP⟩
    choose y hy_res hy_notP using hno'
    let X_S := ∀ s : S, F s
    let X_Sc := ∀ t : ↥(Sᶜ : Set A), F t
    let e : X ≃ₜ X_S × X_Sc := Homeomorph.piEquivPiSubtypeProd (· ∈ S) F
    have hrect : ∀ z : X_S, ∃ (G : Set X_S) (H : Set X_Sc),
        IsOpen G ∧ IsOpen H ∧ z ∈ G ∧ (Sᶜ).domRestrict (y z) ∈ H ∧ G ×ˢ H ⊆ (e '' P)ᶜ := by
      intro z
      have he_mem : e (y z) ∈ (e '' P)ᶜ := fun h ↦ hy_notP z (e.injective.mem_set_image.mp h)
      have he_eq : e (y z) = (z, (Sᶜ).domRestrict (y z)) := Prod.ext (hy_res z) rfl
      rw [he_eq] at he_mem
      exact isOpen_prod_iff.mp (((Homeomorph.isClosed_image e).mpr hP_closed).isOpen_compl)
        z ((Sᶜ).domRestrict (y z)) he_mem
    choose G H hGo _ hzG hyH hGH using hrect
    have hreg : ∀ z : X_S, ∃ G' : Set X_S, IsOpen G' ∧ z ∈ G' ∧ closure G' ⊆ G z := fun z ↦ by
      obtain ⟨G', ⟨hzG', hG'o⟩, hG'cl⟩ :=
        (hasBasis_opens_closure z).mem_iff.mp ((hGo z).mem_nhds (hzG z))
      exact ⟨G', hG'o, hzG', hG'cl⟩
    choose G' hG'o hzG' hG'cl using hreg
    obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover G' hG'o
      fun z _ ↦ Set.mem_iUnion.mpr ⟨z, hzG' z⟩
    let E' : Set (X_S × X_Sc) :=
      ⋃ z ∈ J, closure (G' z) ×ˢ ({(Sᶜ).domRestrict (y z)} : Set X_Sc)
    have hE_closed : IsClosed (e ⁻¹' E') :=
      (J.finite_toSet.isClosed_biUnion fun _ _ ↦
        isClosed_closure.prod isClosed_singleton).preimage e.continuous
    have hPE : P ⊆ (e ⁻¹' E')ᶜ := fun p hp hpE ↦ by
      obtain ⟨z, _, hzmem⟩ := Set.mem_iUnion₂.mp hpE
      exact hGH z ⟨hG'cl z hzmem.1, (mem_singleton_iff.mp hzmem.2) ▸ hyH z⟩
        (mem_image_of_mem e hp)
    obtain ⟨U, hU, hUE⟩ := h𝒰.exists_subset hE_closed.isOpen_compl hPE
    obtain ⟨x₀, hx₀⟩ := hVne ⟨U, hU⟩
    obtain ⟨z, hzJ, hz₀G'⟩ := Set.mem_iUnion₂.mp (hJ (Set.mem_univ (S.domRestrict x₀)))
    let x₁ : X := e.symm (S.domRestrict x₀, (Sᶜ).domRestrict (y z))
    have hx₁_res : S.domRestrict x₁ = S.domRestrict x₀ := by
      change (e x₁).1 = _
      simp [x₁]
    have hx₁_B : x₁ ∈ Set.pi (↑(I ⟨U, hU⟩)) (V ⟨U, hU⟩) := fun a ha ↦ by
      have haS : a ∈ S := Set.mem_iUnion.mpr ⟨⟨U, hU⟩, Finset.mem_coe.mp ha⟩
      have hx₁_a : x₁ a = x₀ a := congr_fun hx₁_res ⟨a, haS⟩
      rw [hx₁_a]
      exact hx₀ a ha
    have hx₁_E : x₁ ∈ e ⁻¹' E' := by
      change e x₁ ∈ E'
      simp only [x₁, Homeomorph.apply_symm_apply]
      exact Set.mem_iUnion₂.mpr ⟨z, hzJ, ⟨subset_closure hz₀G', rfl⟩⟩
    exact hUE (hVsub ⟨U, hU⟩ hx₁_B) hx₁_E
  obtain ⟨z, hzP⟩ := hz
  exact ⟨S, z, hS_le, hzP⟩

/-- In any $T_1$ space $X$, a nonempty subset $P \subseteq X$ satisfies
$\aleph_0 \le \pi\chi(P, X)$ if and only if $\mathrm{int}(P) = \emptyset$. -/
theorem aleph0_le_setPiCharacter_iff_interior_eq_empty {X : Type u} [TopologicalSpace X]
    [T1Space X] {P : Set X} (hP : P.Nonempty) :
    Cardinal.aleph0 ≤ setPiCharacter P ↔ interior P = ∅ := by
  refine ⟨fun hle ↦ ?_, fun hInt ↦ ?_⟩
  · by_contra hne
    obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hne
    have hpi : IsSetPiBase P {interior P} :=
      ⟨fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ ⟨isOpen_interior, ⟨x, hx⟩⟩,
        fun _ _ hPW ↦ ⟨interior P, rfl, interior_subset.trans hPW⟩⟩
    have hle1 : setPiCharacter P ≤ 1 := by
      simpa using setPiCharacter_le_of_isSetPiBase hpi
    exact not_lt_of_ge (hle.trans hle1) Cardinal.one_lt_aleph0
  · by_contra! hlt
    obtain ⟨𝒰, h𝒰, hfin⟩ := (setPiCharacter_lt_iff hP).mp hlt
    have hpick : ∀ U : ↥𝒰, ∃ x : X, x ∈ U.val ∧ x ∉ P := fun U ↦ by
      by_contra hsub
      push Not at hsub
      exact (hInt ▸ interior_maximal hsub (h𝒰.isOpen U.property)) (h𝒰.nonempty U.property).some_mem
    choose f hfU hfnP using hpick
    have : Finite ↥𝒰 := mk_lt_aleph0_iff.mp hfin
    obtain ⟨U, hU, hUK⟩ := h𝒰.exists_subset (Set.finite_range f).isClosed.isOpen_compl
      (fun p hp ⟨U, hUp⟩ ↦ hfnP U (hUp ▸ hp))
    exact hUK (hfU ⟨U, hU⟩) (Set.mem_range_self (⟨U, hU⟩ : ↥𝒰))

/-- In any $T_1$ space $X$, a nonempty subset $P \subseteq X$ satisfies
$\aleph_0 \le \pi\chi(P, X)$ if and only if no nonempty intersection of finitely many open subsets
of $X$ is contained in $P$. -/
theorem aleph0_le_setPiCharacter_iff {X : Type u} [TopologicalSpace X] [T1Space X] {P : Set X}
    (hP : P.Nonempty) :
    Cardinal.aleph0 ≤ setPiCharacter P ↔
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → #𝒰 < Cardinal.aleph0 →
        (⋂₀ 𝒰).Nonempty → ¬ (⋂₀ 𝒰 ⊆ P) := by
  rw [aleph0_le_setPiCharacter_iff_interior_eq_empty hP]
  refine ⟨fun hInt 𝒰 h𝒰o h𝒰fin ⟨x, hx⟩ hsub ↦ ?_, fun h ↦ ?_⟩
  · have hopen : IsOpen (⋂₀ 𝒰) :=
      (mk_set_lt_aleph0_iff.mp h𝒰fin).isOpen_sInter h𝒰o
    have hxint : x ∈ interior P := interior_maximal hsub hopen hx
    rw [hInt] at hxint
    exact hxint
  · by_contra hne
    obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hne
    exact h {interior P} (fun _ hu ↦ (Set.mem_singleton_iff.mp hu) ▸ isOpen_interior)
      (by simp) ⟨x, by simpa using hx⟩
      (by simpa using interior_subset)

/-- **Compact-Hausdorff $G_\lambda$-avoidance**: in any compact Hausdorff space $X$, if
$\aleph_0 \le \tau \le \pi\chi(P, X)$, then for every family $\mathcal{U}$ of open subsets of $X$
with $\#\mathcal{U} < \tau$ and $\bigcap \mathcal{U} \neq \emptyset$, one has
$\bigcap \mathcal{U} \not\subseteq P$. -/
theorem not_sInter_subset_of_le_setPiCharacter {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {P : Set X} {τ : Cardinal.{u}}
    (hτ : Cardinal.aleph0 ≤ τ) (hle : τ ≤ setPiCharacter P)
    {𝒰 : Set (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U) (h𝒰card : #𝒰 < τ)
    (hne : (⋂₀ 𝒰).Nonempty) : ¬ (⋂₀ 𝒰 ⊆ P) := by
  classical
  intro hsub
  obtain ⟨x₀, hx₀⟩ := hne
  have hshrink : ∀ u : ↥𝒰, ∃ V : Set X, IsOpen V ∧ x₀ ∈ V ∧ closure V ⊆ u.val := fun u ↦ by
    obtain ⟨V, ⟨hxV, hVo⟩, hcl⟩ :=
      (hasBasis_opens_closure x₀).mem_iff.mp ((h𝒰o u.val u.property).mem_nhds
          (hx₀ u.val u.property))
    exact ⟨V, hVo, hxV, hcl⟩
  choose V hVo hxV hVcl using hshrink
  let ℬ : Set (Set X) := Set.range fun F : Finset ↥𝒰 ↦ ⋂ u ∈ F, V u
  have hpi : IsSetPiBase P ℬ := by
    refine ⟨?_, fun G hGo hPG ↦ ?_⟩
    · rintro _ ⟨F, rfl⟩
      exact ⟨isOpen_biInter_finset fun u _ ↦ hVo u, ⟨x₀, Set.mem_iInter₂.mpr fun u _ ↦ hxV u⟩⟩
    · have hdisj : Disjoint Gᶜ (⋂ u : ↥𝒰, closure (V u)) := by
        refine Set.disjoint_left.mpr fun y hyG hycl ↦ hyG (hPG (hsub ?_))
        exact Set.mem_sInter.mpr fun u hu ↦ hVcl ⟨u, hu⟩ (Set.mem_iInter.mp hycl ⟨u, hu⟩)
      obtain ⟨F, hF⟩ := hGo.isClosed_compl.isCompact.elim_finite_subfamily_closed
        (fun u : ↥𝒰 ↦ closure (V u)) (fun _ ↦ isClosed_closure) hdisj
      refine ⟨⋂ u ∈ F, V u, ⟨F, rfl⟩, fun y hy ↦ ?_⟩
      by_contra hyG
      exact Set.disjoint_left.mp hF hyG
        (Set.mem_iInter₂.mpr fun u hu ↦ subset_closure (Set.mem_iInter₂.mp hy u hu))
  have hℬ_lt : #ℬ < τ := by
    by_cases hfin : #↥𝒰 < Cardinal.aleph0
    · have : Finite ↥𝒰 := mk_lt_aleph0_iff.mp hfin
      let := Fintype.ofFinite ↥𝒰
      exact Cardinal.mk_range_le.trans_lt ((mk_lt_aleph0 _).trans_le hτ)
    · have hinf : Cardinal.aleph0 ≤ #↥𝒰 := le_of_not_gt hfin
      exact (Cardinal.mk_range_le.trans ((mk_finset_le_max_aleph0 _).trans_eq
        (max_eq_right hinf))).trans_lt h𝒰card
  exact not_lt_of_ge hle ((setPiCharacter_le_of_isSetPiBase hpi).trans_lt hℬ_lt)

/-- **Mednikov's $G_\lambda$-avoidance characterization**: for a nonempty closed subset $P$ of a
product $X = \prod_{a \in A} F_a$ of first-countable compact Hausdorff spaces (in particular,
compact metric spaces) and an infinite cardinal $\tau \ge \aleph_0$, one has
$\tau \le \pi\chi(P, X)$ if and only if for every family $\mathcal{U}$ of open subsets of $X$
with $\#\mathcal{U} < \tau$ and $\bigcap \mathcal{U} \neq \emptyset$, $\bigcap \mathcal{U}
\not\subseteq P$. -/
theorem le_setPiCharacter_pi_iff {A : Type u} {F : A → Type u}
    [∀ a, TopologicalSpace (F a)] [∀ a, CompactSpace (F a)] [∀ a, T2Space (F a)]
    [∀ a, FirstCountableTopology (F a)]
    {P : Set (∀ a, F a)} (hP_closed : IsClosed P) (hP_ne : P.Nonempty)
    {τ : Cardinal.{u}} (hτ : Cardinal.aleph0 ≤ τ) :
    τ ≤ setPiCharacter P ↔
      ∀ 𝒰 : Set (Set (∀ a, F a)), (∀ U ∈ 𝒰, IsOpen U) → #𝒰 < τ →
        (⋂₀ 𝒰).Nonempty → ¬ (⋂₀ 𝒰 ⊆ P) := by
  classical
  refine ⟨fun hle 𝒰 h𝒰o h𝒰card hne ↦
    not_sInter_subset_of_le_setPiCharacter hτ hle h𝒰o h𝒰card hne, fun havoid ↦ ?_⟩
  by_contra! hlt
  obtain ⟨𝒰, h𝒰, hcard⟩ := exists_isSetPiBase_card_eq_setPiCharacter hP_ne
  by_cases hfin : #↥𝒰 < Cardinal.aleph0
  · have haleph : Cardinal.aleph0 ≤ setPiCharacter P :=
      (aleph0_le_setPiCharacter_iff hP_ne).mpr fun 𝒱 h𝒱o h𝒱fin h𝒱ne ↦
        havoid 𝒱 h𝒱o (h𝒱fin.trans_le hτ) h𝒱ne
    exact not_lt_of_ge haleph (hcard ▸ hfin)
  · have hinf : Cardinal.aleph0 ≤ #↥𝒰 := le_of_not_gt hfin
    obtain ⟨S, z, hS_le, hzP⟩ :=
      exists_domRestrict_singleton_subset_of_isSetPiBase hP_closed h𝒰 hinf
    obtain ⟨𝒱, h𝒱o, h𝒱card, h𝒱eq⟩ := exists_open_sInter_eq_preimage_domRestrict_singleton S z
    obtain ⟨p₀, _⟩ := hP_ne
    let x₀ : ∀ a, F a := fun a ↦ if ha : a ∈ S then z ⟨a, ha⟩ else p₀ a
    have hx₀_mem : x₀ ∈ S.domRestrict ⁻¹' {z} := by
      ext ⟨a, ha⟩
      exact dite_eq_left ha
    have h𝒱_lt : #𝒱 < τ := calc
      #𝒱 ≤ #S * Cardinal.aleph0 := h𝒱card
      _ ≤ #↥𝒰 * Cardinal.aleph0 := mul_le_mul' hS_le le_rfl
      _ = #↥𝒰 := Cardinal.mul_eq_left hinf hinf Cardinal.aleph0_pos.ne'
      _ = setPiCharacter P := hcard
      _ < τ := hlt
    exact havoid 𝒱 h𝒱o h𝒱_lt ⟨x₀, h𝒱eq ▸ hx₀_mem⟩ (h𝒱eq.symm ▸ hzP)

end AvoidanceAndMednikov

section Witnesses

open scoped OnePoint

private lemma finite_of_isCompact_discrete {D : Type*} [TopologicalSpace D] [DiscreteTopology D]
    {K : Set D} (hK : IsCompact K) : K.Finite := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : D ↦ ({x} : Set D))
    (fun _ ↦ isOpen_discrete _) fun x _ ↦ Set.mem_iUnion.mpr ⟨x, rfl⟩
  exact (t.finite_toSet.biUnion fun _ _ ↦ Set.finite_singleton _).subset ht

/-- In the Alexandroff one-point compactification `OnePoint D` of an infinite discrete space $D$,
the subset $\pi$-character of the point at infinity $\{\infty\}$ equals $\aleph_0$. -/
theorem setPiCharacter_infty_onePoint {D : Type u} [TopologicalSpace D] [DiscreteTopology D]
    [Infinite D] :
    setPiCharacter ({(∞ : OnePoint D)} : Set (OnePoint D)) = Cardinal.aleph0 := by
  refine le_antisymm ?_ ?_
  · let e : ℕ ↪ D := Infinite.natEmbedding D
    let 𝒰 : Set (Set (OnePoint D)) :=
      Set.range fun n : ℕ ↦ ({((e n : D) : OnePoint D)} : Set (OnePoint D))
    have hpi : IsSetPiBase ({(∞ : OnePoint D)} : Set (OnePoint D)) 𝒰 := by
      refine ⟨?_, fun W hWo hW ↦ ?_⟩
      · rintro _ ⟨n, rfl⟩
        have hnot : (∞ : OnePoint D) ∉ ({((e n : D) : OnePoint D)} : Set (OnePoint D)) := by
          simp
        exact ⟨(OnePoint.isOpen_iff_of_notMem hnot).mpr (isOpen_discrete _), ⟨↑(e n), rfl⟩⟩
      · have hinfW : (∞ : OnePoint D) ∈ W := hW rfl
        have hKcomp : IsCompact (((↑) : D → OnePoint D) ⁻¹' W)ᶜ :=
          ((OnePoint.isOpen_iff_of_mem hinfW).mp hWo).2
        have hKfin : (((↑) : D → OnePoint D) ⁻¹' W)ᶜ.Finite :=
          finite_of_isCompact_discrete hKcomp
        have hpre_fin : (e ⁻¹' (((↑) : D → OnePoint D) ⁻¹' W)ᶜ).Finite :=
          hKfin.preimage e.injective.injOn
        have hne_univ : e ⁻¹' (((↑) : D → OnePoint D) ⁻¹' W)ᶜ ≠ Set.univ := fun huniv ↦
          Set.infinite_univ (huniv ▸ hpre_fin)
        obtain ⟨n, hn⟩ := Set.nonempty_compl.mpr hne_univ
        have hnW : ((e n : D) : OnePoint D) ∈ W := by
          simpa using hn
        exact ⟨{((e n : D) : OnePoint D)}, ⟨n, rfl⟩, Set.singleton_subset_iff.mpr hnW⟩
    exact (setPiCharacter_le_of_isSetPiBase hpi).trans
      (Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range _))
  · rw [aleph0_le_setPiCharacter_iff_interior_eq_empty ⟨∞, rfl⟩]
    by_contra hne
    obtain ⟨y, hy⟩ := Set.ne_empty_iff_nonempty.mp hne
    have hy_eq : y = ∞ := interior_subset hy
    have hInt_eq : interior ({(∞ : OnePoint D)} : Set (OnePoint D)) = {∞} :=
      Subset.antisymm interior_subset (Set.singleton_subset_iff.mpr (hy_eq ▸ hy))
    have hopen : IsOpen ({(∞ : OnePoint D)} : Set (OnePoint D)) := hInt_eq ▸ isOpen_interior
    have hcomp : IsCompact (((↑) : D → OnePoint D) ⁻¹' ({∞} : Set (OnePoint D)))ᶜ :=
      ((OnePoint.isOpen_iff_of_mem (rfl : ∞ ∈ ({∞} : Set (OnePoint D)))).mp hopen).2
    have hpre_eq : (((↑) : D → OnePoint D) ⁻¹' ({∞} : Set (OnePoint D)))ᶜ = Set.univ := by
      ext d
      simp
    rw [hpre_eq] at hcomp
    exact Set.infinite_univ (finite_of_isCompact_discrete hcomp)

/-- Sharpness of Mednikov's product hypothesis on general compact Hausdorff spaces: in the
compact Hausdorff space `OnePoint D` over an uncountable discrete space $D$ ($\aleph_0 < \#D$),
$\pi\chi(\{\infty\}, \mathrm{OnePoint}\,D) = \aleph_0 < \#D$, yet no nonempty intersection of
fewer than $\#D$ open sets is contained in $\{\infty\}$. -/
theorem not_sInter_subset_infty_onePoint {D : Type u} [TopologicalSpace D] [DiscreteTopology D]
    (hD : Cardinal.aleph0 < #D) {𝒰 : Set (Set (OnePoint D))} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰card : #𝒰 < #D) (hne : (⋂₀ 𝒰).Nonempty) :
    ¬ (⋂₀ 𝒰 ⊆ ({(∞ : OnePoint D)} : Set (OnePoint D))) := by
  classical
  intro hsub
  obtain ⟨y₀, hy₀⟩ := hne
  have hy₀_eq : y₀ = ∞ := hsub hy₀
  have hfin : ∀ u : ↥𝒰, (((↑) : D → OnePoint D) ⁻¹' u.val)ᶜ.Finite := fun u ↦ by
    have hinf_mem : (∞ : OnePoint D) ∈ u.val := hy₀_eq ▸ hy₀ u.val u.property
    exact finite_of_isCompact_discrete
      (((OnePoint.isOpen_iff_of_mem hinf_mem).mp (h𝒰o u.val u.property)).2)
  let I : ↥𝒰 → Finset D := fun u ↦ (hfin u).toFinset
  have hlt : #(⋃ u : ↥𝒰, (I u : Set D)) < #D := mk_iUnion_finset_lt hD.le h𝒰card I
  have hne_univ : (⋃ u : ↥𝒰, (I u : Set D)) ≠ Set.univ := fun huniv ↦ by
    rw [huniv, Cardinal.mk_univ] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨d, hd⟩ := Set.nonempty_compl.mpr hne_univ
  have hd_mem : ((d : D) : OnePoint D) ∈ ⋂₀ 𝒰 := Set.mem_sInter.mpr fun u hu ↦ by
    have hnot : d ∉ (I ⟨u, hu⟩ : Set D) := fun h ↦ hd (Set.mem_iUnion.mpr ⟨⟨u, hu⟩, h⟩)
    rw [Set.Finite.coe_toFinset] at hnot
    exact not_not.mp hnot
  exact OnePoint.coe_ne_infty d (hsub hd_mem)

/-- For every point $x$ in an infinite Cantor cube $A \to \mathrm{Bool}$, the subset
$\pi$-character of $\{x\}$ equals $\#A$. -/
theorem setPiCharacter_singleton_cantorCube {A : Type u} [Infinite A] (x : A → Bool) :
    setPiCharacter ({x} : Set (A → Bool)) = #A := by
  classical
  have hAinf : Cardinal.aleph0 ≤ #A := Cardinal.aleph0_le_mk (α := A)
  refine le_antisymm ?_ ?_
  · let cyl : Finset A → Set (A → Bool) := fun I ↦ {y : A → Bool | ∀ a ∈ I, y a = x a}
    have hpi : IsSetPiBase ({x} : Set (A → Bool)) (Set.range cyl) := by
      refine ⟨?_, fun W hWo hxW ↦ ?_⟩
      · rintro _ ⟨I, rfl⟩
        have heq : cyl I = ⋂ a ∈ I, (fun y : A → Bool ↦ y a) ⁻¹' {x a} := by
          ext y; simp [cyl]
        rw [heq]
        exact ⟨isOpen_biInter_finset fun a _ ↦
            (isOpen_discrete _).preimage (continuous_apply a),
          ⟨x, by simp⟩⟩
      · obtain ⟨I, V, hV, hVsub⟩ := exists_finset_open_pi_subset hWo (hxW rfl)
        refine ⟨cyl I, ⟨I, rfl⟩, fun y hy ↦ hVsub fun a ha ↦ ?_⟩
        rw [hy a (Finset.mem_coe.mp ha)]
        exact (hV a).2
    exact (setPiCharacter_le_of_isSetPiBase hpi).trans
      ((Cardinal.mk_range_le.trans (mk_finset_le_max_aleph0 A)).trans_eq (max_eq_right hAinf))
  · rw [le_setPiCharacter_iff ⟨x, rfl⟩]
    intro 𝒰 h𝒰
    by_contra! hlt
    have hcyl : ∀ u : ↥𝒰, ∃ (I : Finset A) (V : ∀ a, Set Bool),
        (Set.pi (↑I) V).Nonempty ∧ Set.pi (↑I) V ⊆ u.val := fun u ↦ by
      obtain ⟨z, hz⟩ := h𝒰.nonempty u.property
      obtain ⟨I, V, hV, hVsub⟩ := exists_finset_open_pi_subset (h𝒰.isOpen u.property) hz
      exact ⟨I, V, ⟨z, fun b _ ↦ (hV b).2⟩, hVsub⟩
    choose I V hVne hVsub using hcyl
    let S : Set A := ⋃ u : ↥𝒰, (I u : Set A)
    have hS_lt : #S < #A := mk_iUnion_finset_lt hAinf hlt I
    have hne_univ : S ≠ Set.univ := fun huniv ↦ by
      rw [huniv, Cardinal.mk_univ] at hS_lt
      exact lt_irrefl _ hS_lt
    obtain ⟨a₀, ha₀⟩ := Set.nonempty_compl.mpr hne_univ
    obtain ⟨U, hU, hUW⟩ := h𝒰.exists_subset
      ((isOpen_discrete ({x a₀} : Set Bool)).preimage (continuous_apply a₀))
      (Set.singleton_subset_iff.mpr (Set.mem_preimage.mpr rfl))
    obtain ⟨z, hz⟩ := hVne ⟨U, hU⟩
    let z' : A → Bool := Function.update z a₀ (!x a₀)
    have hz'_mem : z' ∈ Set.pi (↑(I ⟨U, hU⟩)) (V ⟨U, hU⟩) := fun b hb ↦ by
      have hba : b ≠ a₀ := fun h ↦ ha₀ (h ▸ Set.mem_iUnion.mpr ⟨⟨U, hU⟩, Finset.mem_coe.mp hb⟩)
      simpa [z', hba] using hz b hb
    have heq : z' a₀ = x a₀ := hUW (hVsub ⟨U, hU⟩ hz'_mem)
    simp [z'] at heq

/-- For every point $x$ in the middle-thirds Cantor set `cantorSet`, the subset $\pi$-character of
$\{x\}$ equals $\aleph_0$. -/
theorem setPiCharacter_singleton_cantorSet (x : ↥cantorSet) :
    setPiCharacter ({x} : Set ↥cantorSet) = Cardinal.aleph0 := by
  have himg := (setPiCharacter_image_homeomorph cantorSetHomeomorphNatToBool
    ({x} : Set ↥cantorSet)).symm
  rw [Set.image_singleton] at himg
  rw [himg, setPiCharacter_singleton_cantorCube, Cardinal.mk_nat]

end Witnesses

end TopologicalSpace
