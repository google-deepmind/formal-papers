/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Set.Card
public import PaperLib.Topology.Connected.Continuum

import PaperLib.Topology.Connected.SierpinskiContinuum
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Frontier

/-!
# Finite Component-Count Calculus and the Boundary Bumping Theorem

This module develops two general point-set and continuum-theory toolkits inside
`TopologicalSpace`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Finite component-count calculus (`ENat.card (ConnectedComponents ·)`)**: using `ℕ∞`-valued
   component counts (avoiding the `Nat.card = 0` ambiguity on infinite component spaces), we relate
   `ENat.card (ConnectedComponents X)` to finite pairwise-disjoint clopen and open covers,
   establish monotonicity under dense supersets (`s ⊆ t ⊆ closure s`), continuous images, and
   preimages under closed monotone surjections, bound the component count of unions of connected
   sets meeting a finite transversal, prove relative clopenness and openness of components when
   `Finite (ConnectedComponents s)`, characterize connectedness (`= 1`) and preconnectedness
   (`≤ 1`), and deduce unique-intersection (`ncard = 1`) for minimal transversals.
2. **Boundary bumping and component enlargement**: on compact Hausdorff connected spaces, we derive
   Nadler's boundary bumping theorem (`exists_mem_connectedComponentIn_inter_frontier`) from the
   Šura-Bura clopen separation theorem (`exists_isClopen_bipartition_of_saturated_isClosed` in
   `PaperLib.Topology.Connected.Continuum`), establish boundary bumping enlargement into open
   neighborhoods (`exists_isContinuum_ssubset_of_isClosed_of_isOpen`), deduce component-count
   monotonicity and frontier reach for complements of disjoint open sets
   (`enatCard_connectedComponents_compl_le_of_disjoint_isOpen`), and prove clopen-induced open
   separation of saturated closed subsets from exterior components in compact Hausdorff spaces
   (`exists_disjoint_isOpen_of_isClosed_component`).
3. **Domain-authentic witnesses**: positive and negative witnesses on `unitInterval` and `ℝ`.

## Main results

* `TopologicalSpace.le_enatCard_connectedComponents_of_pairwiseDisjoint_isOpen`,
  `TopologicalSpace.exists_pairwiseDisjoint_isClopen_of_lt_enatCard_connectedComponents`,
  `TopologicalSpace.exists_pairwiseDisjoint_isOpen_of_lt_enatCard_connectedComponents`,
  `TopologicalSpace.exists_pairwiseDisjoint_isOpen_cover_of_lt_enatCard_connectedComponents`:
  extended-natural component-count bounds and finite clopen/open partitions.
* `TopologicalSpace.enatCard_connectedComponents_le_of_subset_closure`,
  `TopologicalSpace.enatCard_connectedComponents_image_le`,
  `TopologicalSpace.enatCard_connectedComponents_preimage_eq_of_isClosedMonotoneSurjection`,
  `TopologicalSpace.enatCard_connectedComponents_preimage_le_of_isClosedMonotoneSurjection`,
  `TopologicalSpace.enatCard_connectedComponents_preimage_le_of_isMonotoneSurjection_of_compact_t2`:
  component-count monotonicity under dense supersets, continuous images, and preimages along
  closed monotone surjections.
* `TopologicalSpace.enatCard_connectedComponents_sUnion_le`,
  `TopologicalSpace.enatCard_connectedComponents_biUnion_le`,
  `TopologicalSpace.enatCard_connectedComponents_biUnion_le_of_finite`,
  `TopologicalSpace.enatCard_connectedComponents_biUnion_finset_le`:
  component-count bounds for unions of connected sets meeting a finite transversal.
* `TopologicalSpace.isClopen_preimage_connectedComponentIn_of_finite`,
  `TopologicalSpace.isOpen_connectedComponentIn_of_isOpen_of_finite`,
  `TopologicalSpace.mem_interior_connectedComponentIn_of_mem_interior_of_finite`,
  `TopologicalSpace.enatCard_connectedComponents_le_one_iff_isPreconnected`,
  `TopologicalSpace.enatCard_connectedComponents_eq_one_iff_isConnected`,
  `TopologicalSpace.ncard_inter_connectedComponentIn_eq_one_of_enatCard_eq`,
  `TopologicalSpace.existsUnique_mem_connectedComponentIn_of_enatCard_eq`:
  relative clopenness/openness of components when `ConnectedComponents` is finite, connectedness
  criteria, and unique-intersection properties for minimal transversals.
* `TopologicalSpace.exists_mem_connectedComponentIn_inter_frontier`,
  `TopologicalSpace.exists_isContinuum_ssubset_of_isClosed_of_isOpen`,
  `TopologicalSpace.exists_isContinuum_ssubset_of_isClosed_of_mem_isOpen_of_disjoint_frontier`,
  `TopologicalSpace.nonempty_connectedComponentIn_compl_inter_compl_union`,
  `TopologicalSpace.enatCard_connectedComponents_compl_le_of_disjoint_isOpen`,
  `TopologicalSpace.exists_disjoint_isOpen_of_isClosed_component`:
  Nadler's boundary bumping theorem, component enlargement into open neighborhoods, and open
  separation of saturated closed subsets in compact Hausdorff spaces.
* `TopologicalSpace.exists_mem_connectedComponentIn_inter_frontier_unitInterval`,
  `TopologicalSpace.enatCard_connectedComponents_Iio_union_Ioi_real`,
  `TopologicalSpace.not_nonempty_connectedComponentIn_inter_frontier_univ_unitInterval`,
  `TopologicalSpace.exists_not_connectedSpace_boundary_bumping_real`:
  concrete positive and sharpness witnesses on `unitInterval` and `ℝ`.

## References

* S. B. Nadler, *Continuum Theory: An Introduction*, Marcel Dekker, 1992.
* R. Engelking, *General topology*, Sigma Series in Pure Mathematics, vol. 6,
  Heldermann Verlag, Berlin, 1989, ISBN `3885380064`, `MR1039321`.
* Mauricio Chacón-Tirado, César Piceno, *Connectivity degrees of complements of closed sets in
  continua*, arXiv:2403.15595 (2024) (source licensed under CC BY 4.0).

## Tags

connected components, boundary bumping, continuum, compact Hausdorff, monotone surjection
-/

public section

namespace TopologicalSpace

section ComponentCountCalculus

open Set Function

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma enatCard_le_card_of_surjective {α β : Type*} {f : α → β}
    (hf : Function.Surjective f) : ENat.card β ≤ ENat.card α :=
  ENat.card_le_card_of_injective (Function.injective_surjInv hf)

/-- If a space `X` is covered by a family `U : ι → Set X` of nonempty pairwise disjoint open sets,
then `ENat.card ι ≤ ENat.card (ConnectedComponents X)`. -/
theorem le_enatCard_connectedComponents_of_pairwiseDisjoint_isOpen {ι : Type*} {U : ι → Set X}
    (hU_open : ∀ i, IsOpen (U i)) (hU_ne : ∀ i, (U i).Nonempty)
    (hU_disj : Pairwise (Disjoint on U)) (hU_union : ⋃ i, U i = univ) :
    ENat.card ι ≤ ENat.card (ConnectedComponents X) := by
  classical
  let pick : ι → X := fun i ↦ (hU_ne i).some
  have hpick_mem : ∀ i, pick i ∈ U i := fun i ↦ (hU_ne i).some_mem
  have hinj : Injective (fun i ↦ (pick i : ConnectedComponents X)) := by
    intro i j hij
    rw [ConnectedComponents.coe_eq_coe'] at hij
    have hcomp_sub : connectedComponent (pick j) ⊆ U j := by
      refine isPreconnected_connectedComponent.subset_left_of_subset_union (hU_open j)
        (isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ hU_open k)
        (disjoint_iUnion₂_right.mpr fun k (hkj : k ≠ j) ↦ hU_disj hkj.symm)
        (fun x _ ↦ ?_) ⟨pick j, mem_connectedComponent, hpick_mem j⟩
      obtain ⟨k, hxk⟩ := mem_iUnion.mp (hU_union.symm ▸ mem_univ x)
      by_cases hkj : k = j
      · exact Or.inl (hkj ▸ hxk)
      · exact Or.inr (mem_iUnion₂.mpr ⟨k, hkj, hxk⟩)
    exact hU_disj.eq (not_disjoint_iff.mpr ⟨pick i, hpick_mem i, hcomp_sub hij⟩)
  exact ENat.card_le_card_of_injective hinj

/-- If `(n : ℕ∞) < ENat.card (ConnectedComponents X)`, then `X` admits a partition into `n + 1`
nonempty pairwise disjoint clopen sets. -/
theorem exists_pairwiseDisjoint_isClopen_of_lt_enatCard_connectedComponents {n : ℕ}
    (hn : (n : ℕ∞) < ENat.card (ConnectedComponents X)) :
    ∃ U : Fin (n + 1) → Set X,
      (∀ i, IsClopen (U i)) ∧ (∀ i, (U i).Nonempty) ∧
        Pairwise (Disjoint on U) ∧ ⋃ i, U i = univ := by
  rcases finite_or_infinite (ConnectedComponents X) with hfin | hinf
  · classical
    let : Fintype (ConnectedComponents X) := Fintype.ofFinite _
    have : DiscreteTopology (ConnectedComponents X) := Finite.instDiscreteTopology
    have hcard_lt : n < Fintype.card (ConnectedComponents X) := by
      simpa only [ENat.card_eq_coe_fintype_card, Nat.cast_lt] using hn
    let e := Fintype.equivFin (ConnectedComponents X)
    let φ : Fin (Fintype.card (ConnectedComponents X)) → Fin (n + 1) :=
      fun k ↦ ⟨min k.val n, Nat.lt_succ_of_le (min_le_right _ _)⟩
    have hφ_surj : Surjective φ := fun i ↦
      ⟨⟨i.val, (Nat.le_of_lt_succ i.isLt).trans_lt hcard_lt⟩,
        Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))⟩
    let f : X → Fin (n + 1) := fun x ↦ φ (e (ConnectedComponents.mk x))
    have hf_surj : Surjective f :=
      hφ_surj.comp (e.surjective.comp ConnectedComponents.surjective_coe)
    refine ⟨fun i ↦ f ⁻¹' {i}, fun i ↦ ?_, fun i ↦ (singleton_nonempty i).preimage hf_surj,
      fun i j hij ↦ Disjoint.preimage f (disjoint_singleton.mpr hij), ?_⟩
    · change IsClopen (ConnectedComponents.mk ⁻¹' (e ⁻¹' (φ ⁻¹' {i})))
      exact (isClopen_discrete _).preimage ConnectedComponents.continuous_coe
    · rw [← preimage_iUnion, iUnion_of_singleton, preimage_univ]
  · exact ConnectedComponents.exists_fun_isClopen_of_infinite X (n + 1) (Nat.succ_pos n)

/-- If `(n : ℕ∞) < ENat.card (ConnectedComponents X)`, then `X` admits a partition into `n + 1`
nonempty pairwise disjoint open sets. -/
theorem exists_pairwiseDisjoint_isOpen_of_lt_enatCard_connectedComponents {n : ℕ}
    (hn : (n : ℕ∞) < ENat.card (ConnectedComponents X)) :
    ∃ U : Fin (n + 1) → Set X,
      (∀ i, IsOpen (U i)) ∧ (∀ i, (U i).Nonempty) ∧
        Pairwise (Disjoint on U) ∧ ⋃ i, U i = univ := by
  obtain ⟨U, hclopen, hne, hdisj, hunion⟩ :=
    exists_pairwiseDisjoint_isClopen_of_lt_enatCard_connectedComponents hn
  exact ⟨U, fun i ↦ (hclopen i).isOpen, hne, hdisj, hunion⟩

/-- If `s : Set X` is open and `(n : ℕ∞) < ENat.card (ConnectedComponents s)`, then `s` is the
union of `n + 1` nonempty pairwise disjoint subsets open in `X`. -/
theorem exists_pairwiseDisjoint_isOpen_cover_of_lt_enatCard_connectedComponents {s : Set X}
    (hs : IsOpen s) {n : ℕ} (hn : (n : ℕ∞) < ENat.card (ConnectedComponents s)) :
    ∃ U : Fin (n + 1) → Set X,
      (∀ i, IsOpen (U i)) ∧ (∀ i, (U i).Nonempty) ∧
        Pairwise (Disjoint on U) ∧ ⋃ i, U i = s := by
  obtain ⟨V, hV_open, hV_ne, hV_disj, hV_union⟩ :=
    exists_pairwiseDisjoint_isOpen_of_lt_enatCard_connectedComponents hn
  refine ⟨fun i ↦ Subtype.val '' V i, fun i ↦ hs.isOpenMap_subtypeVal _ (hV_open i),
    fun i ↦ (hV_ne i).image _, fun i j hij ↦ disjoint_image_of_injective Subtype.val_injective
      (hV_disj hij), ?_⟩
  rw [← image_iUnion, hV_union, image_univ, Subtype.range_coe]

/-- Inserting limit points into `s` cannot increase the number of connected components: if
`s ⊆ t` and `t ⊆ closure s`, then `ENat.card (ConnectedComponents t) ≤
ENat.card (ConnectedComponents s)`. -/
theorem enatCard_connectedComponents_le_of_subset_closure {s t : Set X}
    (hst : s ⊆ t) (htcl : t ⊆ closure s) :
    ENat.card (ConnectedComponents t) ≤ ENat.card (ConnectedComponents s) := by
  by_contra! hlt
  have hs_ne_top : ENat.card (ConnectedComponents s) ≠ ⊤ := hlt.ne_top
  let n : ℕ := (ENat.card (ConnectedComponents s)).toNat
  have hn_eq : (n : ℕ∞) = ENat.card (ConnectedComponents s) := ENat.natCast_toNat hs_ne_top
  have hn_lt : (n : ℕ∞) < ENat.card (ConnectedComponents t) := hn_eq ▸ hlt
  obtain ⟨U, hU_open, hU_ne, hU_disj, hU_union⟩ :=
    exists_pairwiseDisjoint_isOpen_of_lt_enatCard_connectedComponents hn_lt
  let ι : s → t := Set.inclusion hst
  let V : Fin (n + 1) → Set s := fun i ↦ ι ⁻¹' U i
  have hV_open : ∀ i, IsOpen (V i) := fun i ↦ (hU_open i).preimage (continuous_inclusion hst)
  have hV_ne : ∀ i, (V i).Nonempty := by
    intro i
    obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp (hU_open i)
    obtain ⟨y, hyU⟩ := hU_ne i
    have hyO : y.val ∈ O := (Set.ext_iff.mp hO_eq y).mpr hyU
    obtain ⟨z, hzO, hzs⟩ := mem_closure_iff.mp (htcl y.property) O hO_open hyO
    refine ⟨⟨z, hzs⟩, (Set.ext_iff.mp hO_eq ⟨z, hst hzs⟩).mp hzO⟩
  have hV_disj : Pairwise (Disjoint on V) := fun i j hij ↦ (hU_disj hij).preimage ι
  have hV_union : ⋃ i, V i = univ := by
    rw [← preimage_iUnion, hU_union, preimage_univ]
  have hle : ENat.card (Fin (n + 1)) ≤ ENat.card (ConnectedComponents s) :=
    le_enatCard_connectedComponents_of_pairwiseDisjoint_isOpen hV_open hV_ne hV_disj hV_union
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin, ← hn_eq, Nat.cast_le] at hle
  omega

/-- A continuous map on `s` cannot increase the number of connected components:
`ENat.card (ConnectedComponents (f '' s)) ≤ ENat.card (ConnectedComponents s)`. -/
theorem enatCard_connectedComponents_image_le {f : X → Y} {s : Set X} (hf : ContinuousOn f s) :
    ENat.card (ConnectedComponents (f '' s)) ≤ ENat.card (ConnectedComponents s) := by
  let g : s → f '' s := MapsTo.restrict f s (f '' s) (mapsTo_image f s)
  have hg_cont : Continuous g := (continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk _
  have hg_surj : Surjective g := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  refine enatCard_le_card_of_surjective (f := hg_cont.connectedComponentsMap) fun c ↦ ?_
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨x, rfl⟩ := hg_surj y
  exact ⟨ConnectedComponents.mk x, rfl⟩

/-- A closed monotone surjection `f : X → Y` induces an equality on component counts for every
subset `s ⊆ Y`: `ENat.card (ConnectedComponents (f ⁻¹' s)) = ENat.card (ConnectedComponents s)`. -/
theorem enatCard_connectedComponents_preimage_eq_of_isClosedMonotoneSurjection {f : X → Y}
    (hf : IsClosedMonotoneSurjection f) (s : Set Y) :
    ENat.card (ConnectedComponents (f ⁻¹' s)) = ENat.card (ConnectedComponents s) := by
  let g : f ⁻¹' s → s := fun x ↦ ⟨f x.val, x.property⟩
  have hg_cont : Continuous g :=
    (hf.isMonotoneSurjection.continuous.comp continuous_subtypeVal).subtype_mk _
  have hg_surj : Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hf.isMonotoneSurjection.surjective y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hbij : Bijective hg_cont.connectedComponentsMap := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨x₁, rfl⟩ := ConnectedComponents.surjective_coe c₁
      obtain ⟨x₂, rfl⟩ := ConnectedComponents.surjective_coe c₂
      change ConnectedComponents.mk (g x₁) = ConnectedComponents.mk (g x₂) at h
      rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq] at h
      have hconn_C : IsConnected (connectedComponentIn s (f x₁.val)) :=
        isConnected_connectedComponentIn_iff.mpr x₁.property
      have hpre_conn : IsConnected (f ⁻¹' connectedComponentIn s (f x₁.val)) :=
        isConnected_preimage_of_isMonotoneSurjection hf.isMonotoneSurjection hf.isClosedMap hconn_C
      have hx₁_mem : x₁.val ∈ f ⁻¹' connectedComponentIn s (f x₁.val) :=
        mem_connectedComponentIn x₁.property
      have hx₂_mem : x₂.val ∈ f ⁻¹' connectedComponentIn s (f x₁.val) := by
        rw [mem_preimage, h]
        exact mem_connectedComponentIn x₂.property
      have hsub : f ⁻¹' connectedComponentIn s (f x₁.val) ⊆ f ⁻¹' s :=
        preimage_mono (connectedComponentIn_subset s (f x₁.val))
      have hmem_comp : x₂.val ∈ connectedComponentIn (f ⁻¹' s) x₁.val :=
        hpre_conn.isPreconnected.subset_connectedComponentIn hx₁_mem hsub hx₂_mem
      exact (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
        x₁.property x₂.property).mpr (connectedComponentIn_eq hmem_comp)
    · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨x, rfl⟩ := hg_surj y
      exact ⟨ConnectedComponents.mk x, rfl⟩
  exact ENat.card_congr (Equiv.ofBijective hg_cont.connectedComponentsMap hbij)

/-- A closed monotone surjection `f : X → Y` satisfies
`ENat.card (ConnectedComponents (f ⁻¹' s)) ≤ ENat.card (ConnectedComponents s)` for every
`s : Set Y`. -/
theorem enatCard_connectedComponents_preimage_le_of_isClosedMonotoneSurjection {f : X → Y}
    (hf : IsClosedMonotoneSurjection f) (s : Set Y) :
    ENat.card (ConnectedComponents (f ⁻¹' s)) ≤ ENat.card (ConnectedComponents s) :=
  (enatCard_connectedComponents_preimage_eq_of_isClosedMonotoneSurjection hf s).le

/-- Compact-Hausdorff specialization: if `X` is compact and `Y` is Hausdorff, any monotone
surjection `f : X → Y` satisfies
`ENat.card (ConnectedComponents (f ⁻¹' s)) ≤ ENat.card (ConnectedComponents s)`. -/
theorem enatCard_connectedComponents_preimage_le_of_isMonotoneSurjection_of_compact_t2
    [CompactSpace X] [T2Space Y] {f : X → Y} (hf : IsMonotoneSurjection f) (s : Set Y) :
    ENat.card (ConnectedComponents (f ⁻¹' s)) ≤ ENat.card (ConnectedComponents s) :=
  enatCard_connectedComponents_preimage_le_of_isClosedMonotoneSurjection
    hf.isClosedMonotoneSurjection_of_compact_t2 s

/-- If every member of `ℱ : Set (Set X)` is connected and meets a finite transversal `B` with
`B.ncard ≤ n`, then `⋃₀ ℱ` has at most `n` connected components. -/
theorem enatCard_connectedComponents_sUnion_le {B : Set X} (hB : B.Finite) {n : ℕ}
    (hBn : B.ncard ≤ n) {ℱ : Set (Set X)} (hℱ : ∀ K ∈ ℱ, IsConnected K ∧ (K ∩ B).Nonempty) :
    ENat.card (ConnectedComponents (⋃₀ ℱ)) ≤ n := by
  let g : ↥(B ∩ ⋃₀ ℱ) → ConnectedComponents (⋃₀ ℱ) :=
    fun b ↦ ConnectedComponents.mk ⟨b.val, b.property.2⟩
  have hg_surj : Surjective g := by
    intro c
    obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨K, hKℱ, hxK⟩ := mem_sUnion.mp hx
    obtain ⟨hK_conn, ⟨b, hbK, hbB⟩⟩ := hℱ K hKℱ
    have hbU : b ∈ ⋃₀ ℱ := subset_sUnion_of_mem hKℱ hbK
    refine ⟨⟨b, hbB, hbU⟩, ?_⟩
    rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hbU hx]
    exact connectedComponentIn_eq
      (hK_conn.isPreconnected.subset_connectedComponentIn hbK (subset_sUnion_of_mem hKℱ) hxK)
  calc
    ENat.card (ConnectedComponents (⋃₀ ℱ))
        ≤ ENat.card ↥(B ∩ ⋃₀ ℱ) := enatCard_le_card_of_surjective hg_surj
    _ = (B ∩ ⋃₀ ℱ).encard := ENat.card_coe_set_eq _
    _ ≤ B.encard := encard_le_encard inter_subset_left
    _ = (B.ncard : ℕ∞) := hB.cast_ncard_eq.symm
    _ ≤ n := Nat.cast_le.mpr hBn

/-- Indexed union version of `enatCard_connectedComponents_sUnion_le`: if each `D i` (`i ∈ I`) is
connected and meets a finite set `B` with `B.ncard ≤ n`, then `⋃ i ∈ I, D i` has at most `n`
connected components. -/
theorem enatCard_connectedComponents_biUnion_le {ι : Type*} {I : Set ι} {D : ι → Set X}
    {B : Set X} (hB : B.Finite) {n : ℕ} (hBn : B.ncard ≤ n)
    (hD : ∀ i ∈ I, IsConnected (D i) ∧ (D i ∩ B).Nonempty) :
    ENat.card (ConnectedComponents (⋃ i ∈ I, D i)) ≤ n := by
  rw [← sUnion_image]
  refine enatCard_connectedComponents_sUnion_le hB hBn ?_
  rintro _ ⟨i, hi, rfl⟩
  exact hD i hi

/-- A finite union of at most `n` connected sets has at most `n` connected components. -/
theorem enatCard_connectedComponents_biUnion_le_of_finite {ι : Type*} {I : Set ι} (hI : I.Finite)
    {D : ι → Set X} {n : ℕ} (hIn : I.ncard ≤ n) (hD : ∀ i ∈ I, IsConnected (D i)) :
    ENat.card (ConnectedComponents (⋃ i ∈ I, D i)) ≤ n := by
  classical
  let pick : I → X := fun i ↦ (hD i.val i.property).nonempty.some
  have hpick_mem : ∀ i : I, pick i ∈ D i.val := fun i ↦ (hD i.val i.property).nonempty.some_mem
  let B : Set X := range pick
  have : Finite I := hI.to_subtype
  have hB_fin : B.Finite := finite_range pick
  have hB_ncard : B.ncard ≤ n := by
    calc
      B.ncard = (pick '' univ).ncard := by dsimp only [B]; rw [image_univ]
      _ ≤ (univ : Set I).ncard := ncard_image_le (toFinite univ)
      _ = I.ncard := ncard_univ I
      _ ≤ n := hIn
  refine enatCard_connectedComponents_biUnion_le hB_fin hB_ncard fun i hi ↦ ?_
  exact ⟨hD i hi, ⟨pick ⟨i, hi⟩, hpick_mem ⟨i, hi⟩, mem_range_self (⟨i, hi⟩ : I)⟩⟩

/-- `Finset`-indexed union bound: a union of `#I ≤ n` connected sets has at most `n` connected
components. -/
theorem enatCard_connectedComponents_biUnion_finset_le {ι : Type*} (I : Finset ι) {D : ι → Set X}
    {n : ℕ} (hIn : I.card ≤ n) (hD : ∀ i ∈ I, IsConnected (D i)) :
    ENat.card (ConnectedComponents (⋃ i ∈ I, D i)) ≤ n :=
  enatCard_connectedComponents_biUnion_le_of_finite I.finite_toSet
    (by simpa only [ncard_coe_finset] using hIn) hD

/-- If `s : Set X` has finitely many connected components, then the preimage of
`connectedComponentIn s x` in the subtype `s` is clopen in `s`. -/
theorem isClopen_preimage_connectedComponentIn_of_finite {s : Set X}
    [Finite (ConnectedComponents s)] (x : X) :
    IsClopen ((Subtype.val : s → X) ⁻¹' connectedComponentIn s x) := by
  by_cases hx : x ∈ s
  · have : DiscreteTopology (ConnectedComponents s) := Finite.instDiscreteTopology
    have heq : (Subtype.val : s → X) ⁻¹' connectedComponentIn s x =
        ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (⟨x, hx⟩ : s)} := by
      rw [connectedComponentIn_eq_image hx, Subtype.val_injective.preimage_image,
        connectedComponents_preimage_singleton]
    rw [heq]
    exact (isClopen_discrete _).preimage ConnectedComponents.continuous_coe
  · rw [connectedComponentIn_eq_empty hx, preimage_empty]
    exact isClopen_empty

/-- If `s : Set X` is open and has finitely many connected components, then every connected
component `connectedComponentIn s x` is open in `X`. -/
theorem isOpen_connectedComponentIn_of_isOpen_of_finite {s : Set X}
    [Finite (ConnectedComponents s)] (hs : IsOpen s) (x : X) :
    IsOpen (connectedComponentIn s x) := by
  have hsub := (isClopen_preimage_connectedComponentIn_of_finite (s := s) x).isOpen
  have himg := hs.isOpenMap_subtypeVal _ hsub
  rwa [Subtype.image_preimage_coe, inter_eq_right.mpr (connectedComponentIn_subset s x)] at himg

/-- If `s : Set X` has finitely many connected components and `x ∈ interior s`, then
`x ∈ interior (connectedComponentIn s x)`. -/
theorem mem_interior_connectedComponentIn_of_mem_interior_of_finite {s : Set X}
    [Finite (ConnectedComponents s)] {x : X} (hx : x ∈ interior s) :
    x ∈ interior (connectedComponentIn s x) := by
  obtain ⟨U, hU_open, hU_eq⟩ :=
    isOpen_induced_iff.mp (isClopen_preimage_connectedComponentIn_of_finite (s := s) x).isOpen
  have hx_mem : x ∈ U ∩ interior s := by
    refine ⟨(Set.ext_iff.mp hU_eq ⟨x, interior_subset hx⟩).mpr ?_, hx⟩
    exact mem_connectedComponentIn (interior_subset hx)
  refine mem_interior.mpr ⟨U ∩ interior s, fun y hy ↦ ?_, hU_open.inter isOpen_interior, hx_mem⟩
  exact (Set.ext_iff.mp hU_eq ⟨y, interior_subset hy.2⟩).mp hy.1

/-- A subset `s : Set X` is preconnected if and only if `ENat.card (ConnectedComponents s) ≤ 1`. -/
theorem enatCard_connectedComponents_le_one_iff_isPreconnected {s : Set X} :
    ENat.card (ConnectedComponents s) ≤ 1 ↔ IsPreconnected s := by
  rw [ENat.card_le_one_iff_subsingleton, isPreconnected_iff_preconnectedSpace]
  refine ⟨fun hsub ↦ preconnectedSpace_iff_connectedComponent.mpr fun x ↦ ?_, fun _ ↦ inferInstance⟩
  exact eq_univ_iff_forall.mpr fun y ↦
    ConnectedComponents.coe_eq_coe'.mp (Subsingleton.elim _ _)

/-- A subset `s : Set X` is connected if and only if `ENat.card (ConnectedComponents s) = 1`. -/
theorem enatCard_connectedComponents_eq_one_iff_isConnected {s : Set X} :
    ENat.card (ConnectedComponents s) = 1 ↔ IsConnected s := by
  rw [le_antisymm_iff, ENat.one_le_card_iff_nonempty, ConnectedComponents.nonempty_iff_nonempty,
    nonempty_coe_sort, enatCard_connectedComponents_le_one_iff_isPreconnected, and_comm,
    IsConnected]

/-- If `s` has `n` connected components and `B ⊆ s` is a finite set of cardinality at most `n`
meeting every connected component of `s`, then every connected component of `s` meets `B` in a
unique point (`ncard = 1`). -/
theorem ncard_inter_connectedComponentIn_eq_one_of_enatCard_eq {s B : Set X} {n : ℕ}
    (hcard : ENat.card (ConnectedComponents s) = n) (hBs : B ⊆ s) (hBfin : B.Finite)
    (hBncard : B.ncard ≤ n) (hmeet : ∀ x ∈ s, (connectedComponentIn s x ∩ B).Nonempty)
    {x : X} (hx : x ∈ s) :
    (connectedComponentIn s x ∩ B).ncard = 1 := by
  let φ : B → ConnectedComponents s := fun b ↦ ConnectedComponents.mk ⟨b.val, hBs b.property⟩
  have hφ_surj : Surjective φ := by
    intro c
    obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨b, hby, hbB⟩ := hmeet y hy
    refine ⟨⟨b, hbB⟩, ?_⟩
    rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (hBs hbB) hy]
    exact (connectedComponentIn_eq hby).symm
  have : Finite B := hBfin.to_subtype
  have hnat_eq : Nat.card (ConnectedComponents s) = n := by
    rw [← ENat.toNat_card, hcard, ENat.toNat_natCast]
  have hle_card : Nat.card B ≤ Nat.card (ConnectedComponents s) := by
    rw [Nat.card_coe_set_eq, hnat_eq]
    exact hBncard
  have hφ_inj : Injective φ := (hφ_surj.bijective_of_nat_card_le hle_card).injective
  obtain ⟨b₀, hb₀C, hb₀B⟩ := hmeet x hx
  have heq_singleton : connectedComponentIn s x ∩ B = {b₀} := by
    refine Subset.antisymm (fun b ⟨hbC, hbB⟩ ↦ ?_) (singleton_subset_iff.mpr ⟨hb₀C, hb₀B⟩)
    have hcomp_eq : connectedComponentIn s b = connectedComponentIn s b₀ :=
      (connectedComponentIn_eq hbC).symm.trans (connectedComponentIn_eq hb₀C)
    have hφ_eq : φ ⟨b, hbB⟩ = φ ⟨b₀, hb₀B⟩ :=
      (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (hBs hbB) (hBs hb₀B)).mpr
        hcomp_eq
    exact mem_singleton_iff.mpr (congrArg Subtype.val (hφ_inj hφ_eq))
  rw [heq_singleton, ncard_singleton]

/-- Existence-uniqueness form of `ncard_inter_connectedComponentIn_eq_one_of_enatCard_eq`. -/
theorem existsUnique_mem_connectedComponentIn_of_enatCard_eq {s B : Set X} {n : ℕ}
    (hcard : ENat.card (ConnectedComponents s) = n) (hBs : B ⊆ s) (hBfin : B.Finite)
    (hBncard : B.ncard ≤ n) (hmeet : ∀ x ∈ s, (connectedComponentIn s x ∩ B).Nonempty)
    {x : X} (hx : x ∈ s) :
    ∃! b, b ∈ connectedComponentIn s x ∧ b ∈ B := by
  have hncard := ncard_inter_connectedComponentIn_eq_one_of_enatCard_eq hcard hBs hBfin hBncard
    hmeet hx
  obtain ⟨b₀, hb₀⟩ := ncard_eq_one.mp hncard
  refine ⟨b₀, (Set.ext_iff.mp hb₀ b₀).mpr rfl, fun b hb ↦ ?_⟩
  exact (Set.ext_iff.mp hb₀ b).mp hb

end ComponentCountCalculus

section BoundaryBumping

open Set

variable {X : Type*} [TopologicalSpace X]

/-- **Boundary Bumping Theorem**: in a compact, connected, Hausdorff space `X`, if `E ⊆ X` is a
proper closed subset and `x ∈ E`, then the connected component of `x` in `E` meets `frontier E`. -/
theorem exists_mem_connectedComponentIn_inter_frontier [CompactSpace X] [ConnectedSpace X]
    [T2Space X] {E : Set X} (hE : IsClosed E) (hE_ne : E ≠ univ) {x : X} (hx : x ∈ E) :
    (connectedComponentIn E x ∩ frontier E).Nonempty := by
  by_cases hx_int : x ∈ interior E
  · have hU_ne : interior E ≠ univ := fun h ↦
      hE_ne (eq_univ_of_univ_subset (h ▸ interior_subset))
    obtain ⟨z, hz_comp, hz_fr⟩ :=
      boundary_bumping_connectedComponentIn isOpen_interior hU_ne hx_int
    have hcl_sub : closure (interior E) ⊆ E := hE.closure_subset_iff.mpr interior_subset
    have hz_frE : z ∈ frontier E := by
      rw [isOpen_interior.frontier_eq] at hz_fr
      rw [hE.frontier_eq]
      exact ⟨hcl_sub hz_fr.1, hz_fr.2⟩
    exact ⟨z, connectedComponentIn_mono x hcl_sub hz_comp, hz_frE⟩
  · exact ⟨x, mem_connectedComponentIn hx, hE.frontier_eq.symm ▸ ⟨hx, hx_int⟩⟩

/-- **Boundary Bumping Enlargement**: in a compact, connected, Hausdorff space `X`, if `A ⊆ X` is
closed, `x ∈ A`, and `V ⊂ X` is a proper open set containing `connectedComponentIn A x`, then there
exists a continuum `G ⊆ V` strictly containing `connectedComponentIn A x` and meeting `Aᶜ`. -/
theorem exists_isContinuum_ssubset_of_isClosed_of_isOpen [CompactSpace X] [ConnectedSpace X]
    [T2Space X] {A V : Set X} {x : X} (hA : IsClosed A) (hx : x ∈ A) (hV : IsOpen V)
    (hCV : connectedComponentIn A x ⊆ V) (hV_ne : V ≠ univ) :
    ∃ G : Set X, IsContinuum G ∧ connectedComponentIn A x ⊂ G ∧ G ⊆ V ∧ (G \ A).Nonempty := by
  let C : Set X := connectedComponentIn A x
  have hC_closed : IsClosed C := hA.connectedComponentIn
  obtain ⟨W, U', hW_open, hU'_open, hCW, hVU', hWU'_disj⟩ :=
    normal_separation hC_closed hV.isClosed_compl (disjoint_compl_right.mono_left hCV)
  have hWcl_sub : closure W ⊆ V := by
    have hWU'_compl : closure W ⊆ U'ᶜ :=
      closure_minimal hWU'_disj.subset_compl_right hU'_open.isClosed_compl
    exact hWU'_compl.trans (compl_subset_comm.mp hVU')
  let E : Set X := closure W
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hxE : x ∈ E := subset_closure (hCW hxC)
  have hE_ne : E ≠ univ := fun hE_u ↦ hV_ne (eq_univ_of_univ_subset (hE_u ▸ hWcl_sub))
  let G : Set X := connectedComponentIn E x
  obtain ⟨y, hyG, hy_fr⟩ :=
    exists_mem_connectedComponentIn_inter_frontier isClosed_closure hE_ne hxE
  have hG_cont : IsContinuum G :=
    isContinuum_iff.mpr ⟨⟨x, mem_connectedComponentIn hxE⟩,
      isClosed_closure.connectedComponentIn.isCompact, isConnected_connectedComponentIn_iff.mpr hxE⟩
  have hG_V : G ⊆ V := (connectedComponentIn_subset E x).trans hWcl_sub
  have hCG : C ⊆ G :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC (hCW.trans subset_closure)
  have hG_sdiff : (G \ A).Nonempty := by
    by_contra h_not
    have hGA : G ⊆ A := fun z hzG ↦ by_contra fun hzA ↦ h_not ⟨z, hzG, hzA⟩
    have hGC : G ⊆ C :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hxE)
        hGA
    have hy_int : y ∈ interior E := interior_maximal subset_closure hW_open (hCW (hGC hyG))
    exact hy_fr.2 hy_int
  obtain ⟨z, hzG, hzA⟩ := hG_sdiff
  exact ⟨G, hG_cont, ⟨hCG, fun hGC ↦ hzA (connectedComponentIn_subset A x (hGC hzG))⟩, hG_V,
    ⟨z, hzG, hzA⟩⟩

/-- Variant of `exists_isContinuum_ssubset_of_isClosed_of_isOpen` assuming `x ∈ V` and
`Disjoint (frontier V) A` instead of `connectedComponentIn A x ⊆ V`. -/
theorem exists_isContinuum_ssubset_of_isClosed_of_mem_isOpen_of_disjoint_frontier
    [CompactSpace X] [ConnectedSpace X] [T2Space X] {A V : Set X} {x : X}
    (hA : IsClosed A) (hx : x ∈ A) (hV : IsOpen V) (hxV : x ∈ V) (hV_ne : V ≠ univ)
    (hdisj : Disjoint (frontier V) A) :
    ∃ G : Set X, IsContinuum G ∧ connectedComponentIn A x ⊂ G ∧ G ⊆ V ∧ (G \ A).Nonempty := by
  have hCV : connectedComponentIn A x ⊆ V := by
    have hC_disj : Disjoint (connectedComponentIn A x) (frontier V) :=
      hdisj.symm.mono_left (connectedComponentIn_subset A x)
    rcases isPreconnected_connectedComponentIn.subset_interior_or_subset_compl_closure hC_disj with
      hsub | hsub
    · exact hsub.trans interior_subset
    · exact (hsub (mem_connectedComponentIn hx) (subset_closure hxV)).elim
  exact exists_isContinuum_ssubset_of_isClosed_of_isOpen hA hx hV hCV hV_ne

/-- In a compact, connected, Hausdorff space `X`, if `U, V : Set X` are disjoint open sets with
`U.Nonempty`, then every connected component of `Uᶜ` meets `(U ∪ V)ᶜ`. -/
theorem nonempty_connectedComponentIn_compl_inter_compl_union [CompactSpace X] [ConnectedSpace X]
    [T2Space X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hU_ne : U.Nonempty) {x : X} (hx : x ∈ Uᶜ) :
    (connectedComponentIn Uᶜ x ∩ (U ∪ V)ᶜ).Nonempty := by
  have hUc_ne : Uᶜ ≠ univ := by
    obtain ⟨u, hu⟩ := hU_ne
    intro hu_u
    exact (Set.ext_iff.mp hu_u u).mpr (mem_univ u) hu
  obtain ⟨y, hyC, hy_fr⟩ :=
    exists_mem_connectedComponentIn_inter_frontier hU.isClosed_compl hUc_ne hx
  have hy_Uc : y ∈ Uᶜ := connectedComponentIn_subset Uᶜ x hyC
  rw [frontier_compl] at hy_fr
  have hy_clU : y ∈ closure U := frontier_subset_closure hy_fr
  have hy_Vc : y ∈ Vᶜ := (hUV.closure_left hV).notMem_of_mem_left hy_clU
  exact ⟨y, hyC, fun hyUV ↦ hyUV.elim hy_Uc hy_Vc⟩

/-- In a compact, connected, Hausdorff space `X`, if `U, V : Set X` are disjoint open sets with
`U.Nonempty`, then `ENat.card (ConnectedComponents (Uᶜ : Set X)) ≤
ENat.card (ConnectedComponents ((U ∪ V)ᶜ : Set X))`. -/
theorem enatCard_connectedComponents_compl_le_of_disjoint_isOpen [CompactSpace X] [ConnectedSpace X]
    [T2Space X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hU_ne : U.Nonempty) :
    ENat.card (ConnectedComponents (Uᶜ : Set X)) ≤
      ENat.card (ConnectedComponents ((U ∪ V)ᶜ : Set X)) := by
  have hsub : (U ∪ V)ᶜ ⊆ Uᶜ := compl_subset_compl.mpr subset_union_left
  refine enatCard_le_card_of_surjective (f := (continuous_inclusion hsub).connectedComponentsMap)
    fun c ↦ ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, hyC, hyUVc⟩ :=
    nonempty_connectedComponentIn_compl_inter_compl_union hU hV hUV hU_ne hx
  refine ⟨ConnectedComponents.mk (⟨y, hyUVc⟩ : ↥((U ∪ V)ᶜ)), ?_⟩
  change ConnectedComponents.mk (⟨y, hsub hyUVc⟩ : ↥(Uᶜ)) =
    ConnectedComponents.mk (⟨x, hx⟩ : ↥(Uᶜ))
  rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (hsub hyUVc) hx]
  exact (connectedComponentIn_eq hyC).symm

/-- In a compact Hausdorff space `X`, if `C ⊆ A` are closed sets such that `C` is saturated with
respect to connected components of `A`, and `x ∈ A \ C`, then there exist disjoint open sets
`U, V : Set X` separating `C` and `connectedComponentIn A x` with `A ⊆ U ∪ V`. -/
theorem exists_disjoint_isOpen_of_isClosed_component [CompactSpace X] [T2Space X]
    {A C : Set X} {x : X} (hA : IsClosed A) (hC : IsClosed C) (hCA : C ⊆ A)
    (hsat : ∀ y ∈ C, connectedComponentIn A y ⊆ C) (hx : x ∈ A \ C) :
    ∃ U V : Set X,
      IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ C ⊆ U ∧ connectedComponentIn A x ⊆ V ∧
        A ⊆ U ∪ V := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  let C_sub : Set A := (Subtype.val : A → X) ⁻¹' C
  let D_sub : Set A := (Subtype.val : A → X) ⁻¹' connectedComponentIn A x
  have hC_sub : IsClosed C_sub := hC.preimage continuous_subtypeVal
  have hD_sub : IsClosed D_sub := hA.connectedComponentIn.preimage continuous_subtypeVal
  have hCD_disj : Disjoint C_sub D_sub := by
    refine disjoint_left.mpr fun z hzC hzD ↦ hx.2 ?_
    exact hsat z.val hzC (connectedComponentIn_eq hzD ▸ mem_connectedComponentIn hx.1)
  have hsat_sub : ∀ y ∈ C_sub, connectedComponent y ⊆ C_sub := fun y hy z hz ↦ by
    apply hsat y.val hy
    rw [connectedComponentIn_eq_image y.property]
    exact ⟨z, hz, rfl⟩
  obtain ⟨K_A, K_B, hK_A, hK_B, hK_disj, hK_union, hCK_A, hDK_B⟩ :=
    exists_isClopen_bipartition_of_saturated_isClosed hC_sub hD_sub hCD_disj hsat_sub
  let A₀ : Set X := Subtype.val '' K_A
  let B₀ : Set X := Subtype.val '' K_B
  have hA₀_closed : IsClosed A₀ := hA.isClosedEmbedding_subtypeVal.isClosedMap _ hK_A.isClosed
  have hB₀_closed : IsClosed B₀ := hA.isClosedEmbedding_subtypeVal.isClosedMap _ hK_B.isClosed
  have hAB₀_disj : Disjoint A₀ B₀ := disjoint_image_of_injective Subtype.val_injective hK_disj
  obtain ⟨U, V, hU_open, hV_open, hA₀U, hB₀V, hUV_disj⟩ :=
    normal_separation hA₀_closed hB₀_closed hAB₀_disj
  refine ⟨U, V, hU_open, hV_open, hUV_disj, ?_, ?_, ?_⟩
  · intro y hyC
    exact hA₀U ⟨⟨y, hCA hyC⟩, hCK_A hyC, rfl⟩
  · intro y hyD
    exact hB₀V ⟨⟨y, connectedComponentIn_subset A x hyD⟩, hDK_B hyD, rfl⟩
  · intro y hyA
    rcases (Set.ext_iff.mp hK_union ⟨y, hyA⟩).mpr (mem_univ _) with hyK_A | hyK_B
    · exact Or.inl (hA₀U ⟨⟨y, hyA⟩, hyK_A, rfl⟩)
    · exact Or.inr (hB₀V ⟨⟨y, hyA⟩, hyK_B, rfl⟩)

end BoundaryBumping

section Witnesses

open Set Function

/-- Positive `[Nontrivial unitInterval]` witness for boundary bumping on
`[0, 1/2] ⊆ unitInterval`. -/
theorem exists_mem_connectedComponentIn_inter_frontier_unitInterval :
    let E : Set unitInterval := {t : unitInterval | (t : ℝ) ≤ 1 / 2}
    IsClosed E ∧ E ≠ univ ∧ (0 : unitInterval) ∈ E ∧
      (connectedComponentIn E 0 ∩ frontier E).Nonempty := by
  intro E
  have hE_closed : IsClosed E := isClosed_le continuous_subtypeVal continuous_const
  have hE_ne : E ≠ univ := fun h ↦ by
    have hmem : (1 : unitInterval) ∈ E := h ▸ mem_univ 1
    change ((1 : unitInterval) : ℝ) ≤ 1 / 2 at hmem
    norm_num at hmem
  have h0E : (0 : unitInterval) ∈ E := by
    change ((0 : unitInterval) : ℝ) ≤ 1 / 2
    norm_num
  exact ⟨hE_closed, hE_ne, h0E, exists_mem_connectedComponentIn_inter_frontier hE_closed hE_ne h0E⟩

/-- Concrete `[Nontrivial ℝ]` witness: the component count of `Iio (0 : ℝ) ∪ Ioi 0` equals `2`. -/
theorem enatCard_connectedComponents_Iio_union_Ioi_real :
    ENat.card (ConnectedComponents ↥(Iio (0 : ℝ) ∪ Ioi 0)) = 2 := by
  let s : Set ℝ := Iio 0 ∪ Ioi 0
  let U : Fin 2 → Set s := ![Subtype.val ⁻¹' Iio 0, Subtype.val ⁻¹' Ioi 0]
  have hU_open : ∀ i, IsOpen (U i) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact isOpen_Iio.preimage continuous_subtypeVal
    · exact isOpen_Ioi.preimage continuous_subtypeVal
  have hU_disj : Pairwise (Disjoint on U) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [onFun, U]
    · exact (hij rfl).elim
    · exact disjoint_left.mpr fun x hx₀ hx₁ ↦ lt_asymm hx₀ hx₁
    · exact disjoint_left.mpr fun x hx₁ hx₀ ↦ lt_asymm hx₀ hx₁
    · exact (hij rfl).elim
  have hU_union : ⋃ i, U i = univ := by
    ext ⟨x, hx⟩
    simp only [mem_iUnion, mem_univ, iff_true]
    rcases hx with hlt | hgt
    · exact ⟨0, hlt⟩
    · exact ⟨1, hgt⟩
  have hcompl : (U 0)ᶜ = U 1 := by
    ext ⟨x, hx⟩
    simp only [mem_compl_iff, mem_preimage, mem_Iio, mem_Ioi, not_lt, U, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rcases hx with hlt | hgt
    · exact ⟨fun h ↦ (not_le_of_gt hlt h).elim, fun h ↦ (lt_asymm hlt h).elim⟩
    · exact ⟨fun _ ↦ hgt, fun _ ↦ hgt.le⟩
  have hU_clopen : ∀ i, IsClopen (U i) := by
    refine Fin.forall_fin_two.mpr ⟨⟨?_, hU_open 0⟩, ⟨?_, hU_open 1⟩⟩
    · rw [← isOpen_compl_iff, hcompl]
      exact hU_open 1
    · rw [← isOpen_compl_iff, ← hcompl, compl_compl]
      exact hU_open 0
  have hU_conn : ∀ i, IsConnected (U i) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · refine ⟨⟨⟨-1, Or.inl (by norm_num)⟩, by dsimp [U]; norm_num⟩, ?_⟩
      dsimp [U]
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.mpr subset_union_left]
      exact isPreconnected_Iio
    · refine ⟨⟨⟨1, Or.inr zero_lt_one⟩, by dsimp [U]; exact zero_lt_one⟩, ?_⟩
      dsimp [U]
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.mpr subset_union_right]
      exact isPreconnected_Ioi
  rw [ENat.card_congr (ConnectedComponents.equivOfIsClopenOfIsConnected hU_clopen hU_disj hU_union
    hU_conn)]
  simp

/-- Necessity of `E ≠ Set.univ` in the boundary bumping theorem on `unitInterval`. -/
theorem not_nonempty_connectedComponentIn_inter_frontier_univ_unitInterval :
    ¬ (connectedComponentIn (univ : Set unitInterval) 0 ∩
        frontier (univ : Set unitInterval)).Nonempty := by
  simp

/-- Necessity of `ConnectedSpace` in the boundary bumping theorem, witnessed on the compact
Hausdorff `[Nontrivial]` subspace `Icc (0 : ℝ) 1 ∪ Icc 2 3` of `ℝ`. -/
theorem exists_not_connectedSpace_boundary_bumping_real :
    let K : Set ℝ := Icc 0 1 ∪ Icc 2 3
    CompactSpace K ∧ T2Space K ∧ Nontrivial K ∧ ¬ ConnectedSpace K ∧
      ∃ (E : Set K) (x : K), IsClosed E ∧ E ≠ univ ∧ x ∈ E ∧
        ¬ (connectedComponentIn E x ∩ frontier E).Nonempty := by
  intro K
  have hK_comp : CompactSpace K :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.union isCompact_Icc)
  have hK_nt : Nontrivial K :=
    ⟨⟨⟨0, Or.inl ⟨le_rfl, zero_le_one⟩⟩, ⟨2, Or.inr ⟨le_rfl, by norm_num⟩⟩,
      fun h ↦ by have := congrArg Subtype.val h; norm_num at this⟩⟩
  let E : Set K := Subtype.val ⁻¹' Icc 0 1
  have hE_closed : IsClosed E := isClosed_Icc.preimage continuous_subtypeVal
  have hE_compl_closed : IsClosed Eᶜ := by
    have heq : Eᶜ = Subtype.val ⁻¹' Icc 2 3 := by
      ext ⟨y, hy⟩
      simp only [mem_compl_iff, mem_preimage, mem_Icc, not_and_or, not_le, E]
      rcases hy with h01 | h23
      · refine ⟨fun h ↦ (h.elim (not_lt_of_ge h01.1) (not_lt_of_ge h01.2)).elim, fun h ↦ ?_⟩
        linarith [h01.2, h.1]
      · refine ⟨fun _ ↦ h23, fun _ ↦ Or.inr (by linarith [h23.1])⟩
    exact heq ▸ isClosed_Icc.preimage continuous_subtypeVal
  have hE_clopen : IsClopen E := ⟨hE_closed, isClosed_compl_iff.mp hE_compl_closed⟩
  have hE_ne_empty : E ≠ ∅ := by
    intro h
    have h0 : (⟨0, Or.inl ⟨le_rfl, zero_le_one⟩⟩ : K) ∈ E := ⟨le_rfl, zero_le_one⟩
    rw [h] at h0
    exact h0
  have hE_ne_univ : E ≠ univ := by
    intro h
    have h2 : (⟨2, Or.inr ⟨le_rfl, by norm_num⟩⟩ : K) ∈ E := h ▸ mem_univ _
    norm_num [E] at h2
  have hK_not_conn : ¬ ConnectedSpace K := fun hconn ↦ by
    rcases isClopen_iff.mp hE_clopen with h | h
    · exact hE_ne_empty h
    · exact hE_ne_univ h
  refine ⟨hK_comp, inferInstance, hK_nt, hK_not_conn,
    E, ⟨0, Or.inl ⟨le_rfl, zero_le_one⟩⟩, hE_closed, hE_ne_univ, ⟨le_rfl, zero_le_one⟩, ?_⟩
  rw [hE_clopen.frontier_eq, inter_empty]
  exact not_nonempty_empty

end Witnesses

end TopologicalSpace
