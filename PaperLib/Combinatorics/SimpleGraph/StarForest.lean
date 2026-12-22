/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.IntersectingFamily
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Star Forests, $k$-Star-Forest Decompositions, Root Hypergraphs, and the PSS Conjecture

This module develops (under standard Lean axioms) the theory of star forests
(`SimpleGraph.IsStarForest`, defined in
`PaperLib.Combinatorics.ExtremalGraphTheory.IntersectingFamily`) and $k$-star-forests
(`SimpleGraph.IsKStarForest`), center-map star forests (`SimpleGraph.starForestOfMap`),
edge-decomposition numbers (`SimpleGraph.starForestNumber`, `SimpleGraph.kStarForestNumber`,
`SimpleGraph.completeStarForestNumber`, `SimpleGraph.completeKStarForestNumber`),
cover-to-partition thinning, canonical root hypergraphs (`SimpleGraph.starForestRootHypergraph`),
the open Pach–Saghafian–Schnider conjecture (`SimpleGraph.PachSaghafianSchniderConjecture`), and
concrete positive and negative witnesses.

## Main declarations

- `SimpleGraph.isStarForest_iff_forall_induce_isStar`,
  `SimpleGraph.isStarForest_iff_exists_centers`, `SimpleGraph.IsStarForest.anti`,
  `SimpleGraph.IsStarForest.isAcyclic`, `SimpleGraph.IsStarForest.of_isStar`,
  `SimpleGraph.IsStarForest.induce`
- `SimpleGraph.nontrivialComponents`, `SimpleGraph.nontrivialComponents_def`,
  `SimpleGraph.mem_nontrivialComponents_iff`, `SimpleGraph.mem_nontrivialComponents_iff_exists_adj`
- `SimpleGraph.IsKStarForest`, `SimpleGraph.isKStarForest_def`, `SimpleGraph.isKStarForest_iff`,
  `SimpleGraph.isKStarForest_iff_exists_finset_centers`, `SimpleGraph.IsKStarForest.anti`,
  `SimpleGraph.IsKStarForest.mono`, `SimpleGraph.isKStarForest_bot`,
  `SimpleGraph.isKStarForest_zero_iff`, `SimpleGraph.IsKStarForest.of_isStar`,
  `SimpleGraph.Iso.isKStarForest_iff`, `SimpleGraph.IsKStarForest.induce`,
  `SimpleGraph.IsStarForest.ncard_edgeSet_add_ncard_nontrivialComponents_le_card`,
  `SimpleGraph.IsStarForest.ncard_edgeSet_le_card_sub_ncard_nontrivialComponents`
- `SimpleGraph.starForestOfMap`, `SimpleGraph.starForestOfMap_def`,
  `SimpleGraph.starForestOfMap_adj`, `SimpleGraph.isKStarForest_starForestOfMap`,
  `SimpleGraph.isKStarForest_starForestOfMap_of_le`
- `SimpleGraph.starForestNumber`, `SimpleGraph.starForestNumber_def`,
  `SimpleGraph.starForestNumber_le_iff`, `SimpleGraph.le_starForestNumber_iff`,
  `SimpleGraph.exists_starForest_edgePartition_of_cover`,
  `SimpleGraph.starForestNumber_le_of_cover`,
  `SimpleGraph.starForestNumber_mono`, `SimpleGraph.Iso.starForestNumber_eq`,
  `SimpleGraph.kStarForestNumber`, `SimpleGraph.kStarForestNumber_def`,
  `SimpleGraph.kStarForestNumber_le_iff`, `SimpleGraph.le_kStarForestNumber_iff`,
  `SimpleGraph.exists_kStarForest_edgePartition_of_cover`,
  `SimpleGraph.kStarForestNumber_le_of_cover`, `SimpleGraph.kStarForestNumber_anti_k`,
  `SimpleGraph.starForestNumber_le_kStarForestNumber`, `SimpleGraph.kStarForestNumber_mono`,
  `SimpleGraph.Iso.kStarForestNumber_eq`
- `SimpleGraph.completeStarForestNumber`, `SimpleGraph.completeKStarForestNumber`,
  `SimpleGraph.completeStarForestNumber_mono`, `SimpleGraph.completeKStarForestNumber_mono_n`,
  `SimpleGraph.completeKStarForestNumber_anti_k`, `SimpleGraph.PachSaghafianSchniderConjecture`,
  `SimpleGraph.pachSaghafianSchniderConjecture_def`
- `SimpleGraph.starForestCenters`, `SimpleGraph.starForestCenters_def`,
  `SimpleGraph.starForestCenters_card`, `SimpleGraph.starForestCenters_card_le`,
  `SimpleGraph.starForestCenters_not_reachable`, `SimpleGraph.starForestCenters_adj_mem`,
  `SimpleGraph.starForestCenters_unique_adj_of_notMem`,
  `SimpleGraph.starForestRootHypergraph`, `SimpleGraph.starForestRootHypergraph_def`,
  `SimpleGraph.starForestRootHypergraph_verts`, `SimpleGraph.starForestRootHypergraph_edges`,
  `SimpleGraph.starForestRootHypergraph_inc`, `SimpleGraph.starForestRootHypergraph_card_inc`,
  `SimpleGraph.starForestRootHypergraph_card_inc_le`,
  `SimpleGraph.starForestRootHypergraph_not_reachable`,
  `SimpleGraph.starForestRootHypergraph_adj_mem`,
  `SimpleGraph.starForestRootHypergraph_unique_adj_of_notMem`
- Concrete witnesses: `SimpleGraph.isStarForest_starGraph_fin_four`,
  `SimpleGraph.isKStarForest_starGraph`, `SimpleGraph.not_isStarForest_completeGraph_three`,
  `SimpleGraph.twoEdgeMatching`, `SimpleGraph.twoEdgeMatching_def`,
  `SimpleGraph.twoEdgeMatching_adj`, `SimpleGraph.isKStarForest_twoEdgeMatching_two`,
  `SimpleGraph.not_isKStarForest_twoEdgeMatching_one`.

## References

* Jiaxi Nie, Yibo Ren, Hehui Wu, *Decomposition of Cliques into $k$-Star-Forests*,
  arXiv:2509.18567 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Star Forests and $k$-Star-Forests -/

section StarForestDefs

variable {V W : Type*}

/-- Characterization of `SimpleGraph.IsStarForest` in terms of `SimpleGraph.IsStar` on each
connected component. -/
theorem isStarForest_iff_forall_induce_isStar {H : SimpleGraph V} :
    H.IsStarForest ↔ ∀ C : H.ConnectedComponent, (H.induce C.supp).IsStar := by
  rw [isStarForest_iff]
  constructor
  · intro h C
    obtain ⟨r, hr⟩ := h C
    refine isStar_iff_exists_center_adj_iff.mpr ⟨r, fun u v ↦ ?_⟩
    change C.toSimpleGraph.Adj u v ↔ _
    rw [hr, starGraph_adj]
  · intro h C
    obtain ⟨r, hr⟩ := isStar_iff_exists_center_adj_iff.mp (h C)
    refine ⟨r, ?_⟩
    ext u v
    change (H.induce C.supp).Adj u v ↔ _
    rw [hr u v, starGraph_adj]

/-- The set of connected components of `H` that contain at least one edge (i.e., are not isolated
vertices). -/
def nontrivialComponents (H : SimpleGraph V) : Set H.ConnectedComponent :=
  {C : H.ConnectedComponent | (H.induce C.supp).edgeSet.Nonempty}

/-- Definitional expansion of `SimpleGraph.nontrivialComponents`. -/
lemma nontrivialComponents_def (H : SimpleGraph V) :
    H.nontrivialComponents = {C : H.ConnectedComponent | (H.induce C.supp).edgeSet.Nonempty} := by
  rfl

/-- Membership characterization of `SimpleGraph.nontrivialComponents`. -/
@[simp, grind =]
lemma mem_nontrivialComponents_iff {H : SimpleGraph V} {C : H.ConnectedComponent} :
    C ∈ H.nontrivialComponents ↔ (H.induce C.supp).edgeSet.Nonempty := by exact Iff.rfl

/-- A connected component `C` is nontrivial iff it contains two adjacent vertices `u` and `v`. -/
lemma mem_nontrivialComponents_iff_exists_adj {H : SimpleGraph V} {C : H.ConnectedComponent} :
    C ∈ H.nontrivialComponents ↔ ∃ u v : V, H.Adj u v ∧ H.connectedComponentMk u = C := by
  constructor
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      exact ⟨u.val, v.val, he, u.property⟩
  · rintro ⟨u, v, huv, rfl⟩
    refine ⟨s(⟨u, rfl⟩, ⟨v, (ConnectedComponent.sound huv.reachable).symm⟩), huv⟩

/-- A simple graph `H` is a *`k`-star-forest* if it is a star forest with at most `k` nontrivial
(edge-bearing) connected components. Isolated vertices do not count toward `k`. -/
def IsKStarForest (H : SimpleGraph V) (k : ℕ) : Prop :=
  H.IsStarForest ∧ H.nontrivialComponents.encard ≤ k

/-- Definitional expansion of `SimpleGraph.IsKStarForest`. -/
lemma isKStarForest_def (H : SimpleGraph V) (k : ℕ) :
    H.IsKStarForest k = (H.IsStarForest ∧ H.nontrivialComponents.encard ≤ k) := by rfl

/-- Characterization of `SimpleGraph.IsKStarForest`. -/
@[grind =]
lemma isKStarForest_iff (H : SimpleGraph V) (k : ℕ) :
    H.IsKStarForest k ↔ H.IsStarForest ∧ H.nontrivialComponents.encard ≤ k := by exact Iff.rfl

/-- A `k`-star-forest is a star forest. -/
theorem IsKStarForest.isStarForest {H : SimpleGraph V} {k : ℕ} (h : H.IsKStarForest k) :
    H.IsStarForest := h.1

/-- A `k`-star-forest has at most `k` nontrivial connected components. -/
theorem IsKStarForest.encard_nontrivialComponents_le {H : SimpleGraph V} {k : ℕ}
    (h : H.IsKStarForest k) : H.nontrivialComponents.encard ≤ k := h.2

private lemma isStar_induce_singleton {H : SimpleGraph V} (v : V)
    (hiso : ∀ w : V, ¬ H.Adj v w) :
    (H.induce (H.connectedComponentMk v).supp).IsStar := by
  rw [isStar_iff_exists_center_adj_iff]
  refine ⟨⟨v, rfl⟩, fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  have hcomp : ∀ x : V, x ∈ (H.connectedComponentMk v).supp → x = v := by
    intro x hx
    obtain ⟨p⟩ := ConnectedComponent.exact hx.symm
    cases p with
    | nil => rfl
    | cons hadj _ => exact (hiso _ hadj).elim
  have ha' : a = v := hcomp a ha
  have hb' : b = v := hcomp b hb
  constructor
  · intro hadj
    exact (hiso b (ha' ▸ hadj)).elim
  · rintro ⟨hne, _⟩
    exact (hne (Subtype.ext (ha'.trans hb'.symm))).elim

private lemma isStarForest_of_exists_centers_prop {H : SimpleGraph V} (R : Set V)
    (hR : ∀ u v : V, H.Adj u v →
      (u ∈ R ∧ ∀ w : V, H.Adj v w → w = u) ∨ (v ∈ R ∧ ∀ w : V, H.Adj u w → w = v)) :
    H.IsStarForest := by
  refine isStarForest_iff_forall_induce_isStar.mpr fun C ↦ ?_
  by_cases hne : (H.induce C.supp).edgeSet.Nonempty
  · obtain ⟨u₀, v₀, huv₀, rfl⟩ := mem_nontrivialComponents_iff_exists_adj.mp hne
    have hwlog : ∀ a b : V, H.Adj a b → H.connectedComponentMk a = H.connectedComponentMk u₀ →
        a ∈ R → (∀ w : V, H.Adj b w → w = a) →
        (H.induce (H.connectedComponentMk u₀).supp).IsStar := by
      intro a b hab hcomp _ hb_uniq
      have ha_mem : a ∈ (H.connectedComponentMk u₀).supp := hcomp
      have hnb_deg : ∀ w : V, H.Adj a w → ∀ z : V, H.Adj w z → z = a := by
        intro w haw z hwz
        rcases hR a w haw with ⟨_, hw_uniq⟩ | ⟨_, ha_uniq⟩
        · exact hw_uniq z hwz
        · by_cases hbw : b = w
          · subst hbw
            exact hb_uniq z hwz
          · exfalso
            exact hbw ((ha_uniq b hab).trans (ha_uniq w haw).symm)
      have hwalk_len : ∀ (n : ℕ) {s t : V} (q : H.Walk s t),
          q.length ≤ n → s = a → t ≠ a → H.Adj a t := by
        intro n
        induction n with
        | zero =>
          intro s t q hlen hs ht
          cases q with
          | nil => exact (ht hs).elim
          | cons _ _ => simp at hlen
        | succ n ih =>
          intro s t q hlen hs ht
          cases q with
          | nil => exact (ht hs).elim
          | cons hxy q' =>
            rw [hs] at hxy
            cases q' with
            | nil => exact hxy
            | cons hyw q'' =>
              have hwx : _ = a := hnb_deg _ hxy _ hyw
              have hlen'' : q''.length ≤ n := by
                simp only [Walk.length_cons] at hlen
                omega
              exact ih q'' hlen'' hwx ht
      have hstep : ∀ z : V, z ∈ (H.connectedComponentMk u₀).supp → z = a ∨ H.Adj a z := by
        intro z hz
        by_cases hza : z = a
        · exact Or.inl hza
        · obtain ⟨q⟩ := ConnectedComponent.exact (hcomp.trans hz.symm)
          exact Or.inr (hwalk_len q.length q le_rfl rfl hza)
      rw [isStar_iff_exists_center_adj_iff]
      refine ⟨⟨a, ha_mem⟩, fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
      change H.Adj x y ↔ _
      constructor
      · intro hxy
        refine ⟨fun heq ↦ hxy.ne (congrArg Subtype.val heq), ?_⟩
        rcases hstep x hx with rfl | hax <;> rcases hstep y hy with rfl | hay
        · exact absurd rfl hxy.ne
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rcases hR x y hxy with ⟨_, hyx⟩ | ⟨_, hxy'⟩
          · exact Or.inl (Subtype.ext (hyx a hay.symm).symm)
          · exact Or.inr (Subtype.ext (hxy' a hax.symm).symm)
      · rintro ⟨hne, hxa | hya⟩
        · have hx' : x = a := congrArg Subtype.val hxa
          subst hx'
          exact (hstep y hy).resolve_left fun heq ↦ hne (Subtype.ext heq.symm)
        · have hy' : y = a := congrArg Subtype.val hya
          subst hy'
          exact ((hstep x hx).resolve_left fun heq ↦ hne (Subtype.ext heq)).symm
    rcases hR u₀ v₀ huv₀ with ⟨huR, hv_uniq⟩ | ⟨hvR, hu_uniq⟩
    · exact hwlog u₀ v₀ huv₀ rfl huR hv_uniq
    · exact hwlog v₀ u₀ huv₀.symm (ConnectedComponent.sound huv₀.reachable).symm hvR hu_uniq
  · obtain ⟨w, rfl⟩ := C.exists_rep
    refine isStar_induce_singleton w fun z hwz ↦ hne ?_
    exact mem_nontrivialComponents_iff_exists_adj.mpr ⟨w, z, hwz, rfl⟩

private lemma exists_center_map_of_isStarForest {H : SimpleGraph V} (hH : H.IsStarForest) :
    ∃ centerOf : H.ConnectedComponent → V,
      (∀ C : H.ConnectedComponent, H.connectedComponentMk (centerOf C) = C) ∧
      (∀ (C : H.ConnectedComponent) (u v : V),
        H.connectedComponentMk u = C → H.connectedComponentMk v = C →
        (H.Adj u v ↔ u ≠ v ∧ (u = centerOf C ∨ v = centerOf C))) := by
  classical
  have hHstar : ∀ C : H.ConnectedComponent, (H.induce C.supp).IsStar :=
    isStarForest_iff_forall_induce_isStar.mp hH
  let centerOf : H.ConnectedComponent → V := fun C ↦
    ((isStar_iff_exists_center_adj_iff.mp (hHstar C)).choose : V)
  refine ⟨centerOf, fun C ↦ ((isStar_iff_exists_center_adj_iff.mp
      (hHstar C)).choose : C.supp).property,
    ?_⟩
  intro C u v hu hv
  have hsp := (isStar_iff_exists_center_adj_iff.mp (hHstar C)).choose_spec
  change (H.induce C.supp).Adj ⟨u, hu⟩ ⟨v, hv⟩ ↔ _
  rw [hsp ⟨u, hu⟩ ⟨v, hv⟩]
  simp only [ne_eq]
  constructor
  · rintro ⟨hne, h1 | h2⟩
    · exact ⟨fun heq ↦ hne (Subtype.ext heq), Or.inl (congrArg Subtype.val h1)⟩
    · exact ⟨fun heq ↦ hne (Subtype.ext heq), Or.inr (congrArg Subtype.val h2)⟩
  · rintro ⟨hne, h1 | h2⟩
    · exact ⟨fun heq ↦ hne (congrArg Subtype.val heq), Or.inl (Subtype.ext h1)⟩
    · exact ⟨fun heq ↦ hne (congrArg Subtype.val heq), Or.inr (Subtype.ext h2)⟩

/-- A simple graph `H` is a star forest iff there exists a set `R` of centers such that every edge
of `H` has one endpoint in `R` and the other endpoint has degree `1` in `H`. -/
theorem isStarForest_iff_exists_centers {H : SimpleGraph V} :
    H.IsStarForest ↔
      ∃ R : Set V, ∀ u v : V, H.Adj u v →
        (u ∈ R ∧ ∀ w : V, H.Adj v w → w = u) ∨ (v ∈ R ∧ ∀ w : V, H.Adj u w → w = v) := by
  constructor
  · intro hH
    obtain ⟨centerOf, _, hcenter_prop⟩ := exists_center_map_of_isStarForest hH
    refine ⟨Set.range centerOf, fun u v huv ↦ ?_⟩
    let C := H.connectedComponentMk u
    have huC : H.connectedComponentMk u = C := rfl
    have hvC : H.connectedComponentMk v = C := (ConnectedComponent.sound huv.reachable).symm
    obtain ⟨hne, huc | hvc⟩ := (hcenter_prop C u v huC hvC).mp huv
    · left
      refine ⟨⟨C, huc.symm⟩, fun w hvw ↦ ?_⟩
      have hwC : H.connectedComponentMk w = C :=
        (ConnectedComponent.sound hvw.reachable).symm.trans hvC
      obtain ⟨_, hvwc⟩ := (hcenter_prop C v w hvC hwC).mp hvw
      rcases hvwc with hvc | hwc
      · exact (hne (huc.trans hvc.symm)).elim
      · exact hwc.trans huc.symm
    · right
      refine ⟨⟨C, hvc.symm⟩, fun w huw ↦ ?_⟩
      have hwC : H.connectedComponentMk w = C :=
        (ConnectedComponent.sound huw.reachable).symm.trans huC
      obtain ⟨_, huwc⟩ := (hcenter_prop C u w huC hwC).mp huw
      rcases huwc with huc | hwc
      · exact (hne (huc.trans hvc.symm)).elim
      · exact hwc.trans hvc.symm
  · rintro ⟨R, hR⟩
    exact isStarForest_of_exists_centers_prop R hR

/-- A simple graph `H` is a `k`-star-forest iff there exists a finset `R : Finset V` of cardinality
at most `k` such that every edge of `H` has one endpoint in `R` whose neighbor has degree `1` in
`H`. -/
theorem isKStarForest_iff_exists_finset_centers {H : SimpleGraph V} {k : ℕ} :
    H.IsKStarForest k ↔
      ∃ R : Finset V, R.card ≤ k ∧ ∀ u v : V, H.Adj u v →
        (u ∈ R ∧ ∀ w : V, H.Adj v w → w = u) ∨ (v ∈ R ∧ ∀ w : V, H.Adj u w → w = v) := by
  classical
  constructor
  · rintro ⟨hH, hcard⟩
    have hfin : H.nontrivialComponents.Finite :=
      Set.finite_of_encard_le_coe hcard
    let S : Finset H.ConnectedComponent := hfin.toFinset
    have hScard : S.card ≤ k := by
      have h1 : (S.card : ℕ∞) = H.nontrivialComponents.encard := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset hfin, hfin.cast_ncard_eq]
      exact Nat.cast_le.mp (h1.symm ▸ hcard)
    obtain ⟨centerOf, _, hcenter_prop⟩ := exists_center_map_of_isStarForest hH
    refine ⟨S.image centerOf, Finset.card_image_le.trans hScard, fun u v huv ↦ ?_⟩
    let C := H.connectedComponentMk u
    have hCS : C ∈ S := by
      rw [Set.Finite.mem_toFinset]
      exact mem_nontrivialComponents_iff_exists_adj.mpr ⟨u, v, huv, rfl⟩
    have huC : H.connectedComponentMk u = C := rfl
    have hvC : H.connectedComponentMk v = C := (ConnectedComponent.sound huv.reachable).symm
    obtain ⟨hne, huc | hvc⟩ := (hcenter_prop C u v huC hvC).mp huv
    · left
      refine ⟨Finset.mem_image.mpr ⟨C, hCS, huc.symm⟩, fun w hvw ↦ ?_⟩
      have hwC : H.connectedComponentMk w = C :=
        (ConnectedComponent.sound hvw.reachable).symm.trans hvC
      obtain ⟨_, hvwc⟩ := (hcenter_prop C v w hvC hwC).mp hvw
      rcases hvwc with hvc | hwc
      · exact (hne (huc.trans hvc.symm)).elim
      · exact hwc.trans huc.symm
    · right
      refine ⟨Finset.mem_image.mpr ⟨C, hCS, hvc.symm⟩, fun w huw ↦ ?_⟩
      have hwC : H.connectedComponentMk w = C :=
        (ConnectedComponent.sound huw.reachable).symm.trans huC
      obtain ⟨_, huwc⟩ := (hcenter_prop C u w huC hwC).mp huw
      rcases huwc with huc | hwc
      · exact (hne (huc.trans hvc.symm)).elim
      · exact hwc.trans hvc.symm
  · rintro ⟨R, hRcard, hR⟩
    refine ⟨isStarForest_of_exists_centers_prop (R : Set V) hR, ?_⟩
    have hinj : ∀ C ∈ H.nontrivialComponents, ∃ r ∈ (R : Set V), H.connectedComponentMk r = C := by
      intro C hC
      obtain ⟨u, v, huv, rfl⟩ := mem_nontrivialComponents_iff_exists_adj.mp hC
      rcases hR u v huv with ⟨huR, _⟩ | ⟨hvR, _⟩
      · exact ⟨u, huR, rfl⟩
      · exact ⟨v, hvR, (ConnectedComponent.sound huv.reachable).symm⟩
    let f : H.nontrivialComponents → R := fun C ↦
      ⟨(hinj C.val C.property).choose, (hinj C.val C.property).choose_spec.1⟩
    have hf_inj : Function.Injective f := by
      intro C₁ C₂ hfeq
      have hr : (hinj C₁.val C₁.property).choose = (hinj C₂.val C₂.property).choose :=
        congrArg Subtype.val hfeq
      have h1 := (hinj C₁.val C₁.property).choose_spec.2
      have h2 := (hinj C₂.val C₂.property).choose_spec.2
      exact Subtype.ext (h1.symm.trans (hr ▸ h2))
    have hle : H.nontrivialComponents.encard ≤ (R : Set V).encard :=
      ENat.card_le_card_of_injective hf_inj
    have hRenc : (R : Set V).encard = (R.card : ℕ∞) := by simp
    exact hle.trans (hRenc ▸ (Nat.cast_le.mpr hRcard))

/-- Every spanning subgraph of a star forest is a star forest. -/
theorem IsStarForest.anti {H₁ H₂ : SimpleGraph V} (h : H₁ ≤ H₂) (h₂ : H₂.IsStarForest) :
    H₁.IsStarForest := by
  obtain ⟨R, hR⟩ := isStarForest_iff_exists_centers.mp h₂
  refine isStarForest_iff_exists_centers.mpr ⟨R, fun u v huv ↦ ?_⟩
  rcases hR u v (h huv) with ⟨hu, hw⟩ | ⟨hv, hw⟩
  · exact Or.inl ⟨hu, fun w hvw ↦ hw w (h hvw)⟩
  · exact Or.inr ⟨hv, fun w huw ↦ hw w (h huw)⟩

/-- Every spanning subgraph of a `k`-star-forest is a `k`-star-forest. -/
theorem IsKStarForest.anti {H₁ H₂ : SimpleGraph V} {k : ℕ} (h : H₁ ≤ H₂)
    (h₂ : H₂.IsKStarForest k) : H₁.IsKStarForest k := by
  obtain ⟨R, hRc, hR⟩ := isKStarForest_iff_exists_finset_centers.mp h₂
  refine isKStarForest_iff_exists_finset_centers.mpr ⟨R, hRc, fun u v huv ↦ ?_⟩
  rcases hR u v (h huv) with ⟨hu, hw⟩ | ⟨hv, hw⟩
  · exact Or.inl ⟨hu, fun w hvw ↦ hw w (h hvw)⟩
  · exact Or.inr ⟨hv, fun w huw ↦ hw w (h huw)⟩

/-- Every `k₁`-star-forest is a `k₂`-star-forest when `k₁ ≤ k₂`. -/
theorem IsKStarForest.mono {H : SimpleGraph V} {k₁ k₂ : ℕ} (h : H.IsKStarForest k₁)
    (hle : k₁ ≤ k₂) : H.IsKStarForest k₂ :=
  ⟨h.1, h.2.trans (Nat.cast_le.mpr hle)⟩

/-- Every star forest is acyclic. -/
theorem IsStarForest.isAcyclic {H : SimpleGraph V} (h : H.IsStarForest) : H.IsAcyclic := by
  classical
  intro v c hc
  let C := H.connectedComponentMk v
  have hmem : ∀ w ∈ c.support, w ∈ C.supp := fun w hw ↦
    (ConnectedComponent.sound (Walk.reachable (c.takeUntil w hw))).symm
  let c' : (H.induce C.supp).Walk ⟨v, rfl⟩ ⟨v, rfl⟩ := Walk.induce C.supp c hmem
  have hc' : c'.IsCycle :=
    (Walk.isCycle_map_iff_of_injective (Embedding.induce (G := H) C.supp).injective).mp
      ((Walk.map_induce c hmem).symm ▸ hc)
  exact (isStarForest_iff_forall_induce_isStar.mp h C).isTree.isAcyclic c' hc'

/-- The empty graph `⊥` is a `k`-star-forest for every `k`. -/
@[simp]
theorem isKStarForest_bot (k : ℕ) : (⊥ : SimpleGraph V).IsKStarForest k :=
  isKStarForest_iff_exists_finset_centers.mpr ⟨∅, Nat.zero_le k, fun _ _ h ↦ False.elim h⟩

/-- A graph is a `0`-star-forest iff it is the empty graph `⊥`. -/
@[simp]
theorem isKStarForest_zero_iff {H : SimpleGraph V} : H.IsKStarForest 0 ↔ H = ⊥ := by
  constructor
  · intro h
    obtain ⟨R, hRc, hR⟩ := isKStarForest_iff_exists_finset_centers.mp h
    have hRe : R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hRc)
    subst hRe
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    rcases hR u v huv with ⟨hu, _⟩ | ⟨hv, _⟩ <;> exact Finset.notMem_empty _ (by assumption)
  · rintro rfl
    exact isKStarForest_bot 0

/-- Every star graph is a star forest. -/
theorem IsStarForest.of_isStar {H : SimpleGraph V} (h : H.IsStar) : H.IsStarForest := by
  obtain ⟨c, hc⟩ := isStar_iff_exists_center_adj_iff.mp h
  refine isStarForest_iff_exists_centers.mpr ⟨{c}, fun u v huv ↦ ?_⟩
  obtain ⟨hne, rfl | rfl⟩ := (hc u v).mp huv
  · left
    refine ⟨Set.mem_singleton u, fun w hvw ↦ ?_⟩
    obtain ⟨_, hvc | hwc⟩ := (hc v w).mp hvw
    · exact (hne hvc.symm).elim
    · exact hwc
  · right
    refine ⟨Set.mem_singleton v, fun w huw ↦ ?_⟩
    obtain ⟨_, huc | hwc⟩ := (hc u w).mp huw
    · exact (hne huc).elim
    · exact hwc

/-- Every star graph is a `k`-star-forest for `1 ≤ k`. -/
theorem IsKStarForest.of_isStar {H : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) (h : H.IsStar) :
    H.IsKStarForest k := by
  obtain ⟨c, hc⟩ := isStar_iff_exists_center_adj_iff.mp h
  refine isKStarForest_iff_exists_finset_centers.mpr ⟨{c}, by simpa using hk, fun u v huv ↦ ?_⟩
  obtain ⟨hne, rfl | rfl⟩ := (hc u v).mp huv
  · left
    refine ⟨Finset.mem_singleton_self u, fun w hvw ↦ ?_⟩
    obtain ⟨_, hvc | hwc⟩ := (hc v w).mp hvw
    · exact (hne hvc.symm).elim
    · exact hwc
  · right
    refine ⟨Finset.mem_singleton_self v, fun w huw ↦ ?_⟩
    obtain ⟨_, huc | hwc⟩ := (hc u w).mp huw
    · exact (hne huc).elim
    · exact hwc

/-- Graph isomorphisms preserve `SimpleGraph.IsKStarForest`. -/
theorem Iso.isKStarForest_iff {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (e : H₁ ≃g H₂) (k : ℕ) :
    H₁.IsKStarForest k ↔ H₂.IsKStarForest k := by
  classical
  constructor
  · intro h₁
    obtain ⟨R, hRc, hR⟩ := isKStarForest_iff_exists_finset_centers.mp h₁
    refine isKStarForest_iff_exists_finset_centers.mpr
      ⟨R.image e, Finset.card_image_le.trans hRc, fun u v huv ↦ ?_⟩
    have h' : H₁.Adj (e.symm u) (e.symm v) := e.symm.map_rel_iff.mpr huv
    rcases hR (e.symm u) (e.symm v) h' with ⟨hu, hw⟩ | ⟨hv, hw⟩
    · left
      refine ⟨Finset.mem_image.mpr ⟨e.symm u, hu, e.apply_symm_apply u⟩, fun w hvw ↦ ?_⟩
      exact e.symm.injective (hw (e.symm w) (e.symm.map_rel_iff.mpr hvw))
    · right
      refine ⟨Finset.mem_image.mpr ⟨e.symm v, hv, e.apply_symm_apply v⟩, fun w huw ↦ ?_⟩
      exact e.symm.injective (hw (e.symm w) (e.symm.map_rel_iff.mpr huw))
  · intro h₂
    obtain ⟨R, hRc, hR⟩ := isKStarForest_iff_exists_finset_centers.mp h₂
    refine isKStarForest_iff_exists_finset_centers.mpr
      ⟨R.image e.symm, Finset.card_image_le.trans hRc, fun u v huv ↦ ?_⟩
    have h' : H₂.Adj (e u) (e v) := e.map_rel_iff.mpr huv
    rcases hR (e u) (e v) h' with ⟨hu, hw⟩ | ⟨hv, hw⟩
    · left
      refine ⟨Finset.mem_image.mpr ⟨e u, hu, e.symm_apply_apply u⟩, fun w hvw ↦ ?_⟩
      exact e.injective (hw (e w) (e.map_rel_iff.mpr hvw))
    · right
      refine ⟨Finset.mem_image.mpr ⟨e v, hv, e.symm_apply_apply v⟩, fun w huw ↦ ?_⟩
      exact e.injective (hw (e w) (e.map_rel_iff.mpr huw))

/-- Every induced subgraph of a star forest is a star forest. -/
theorem IsStarForest.induce {H : SimpleGraph V} (h : H.IsStarForest) (s : Set V) :
    (H.induce s).IsStarForest := by
  obtain ⟨R, hR⟩ := isStarForest_iff_exists_centers.mp h
  refine isStarForest_iff_exists_centers.mpr ⟨Subtype.val ⁻¹' R, fun u v huv ↦ ?_⟩
  rcases hR u.val v.val huv with ⟨hu, hw⟩ | ⟨hv, hw⟩
  · exact Or.inl ⟨hu, fun w hvw ↦ Subtype.ext (hw w.val hvw)⟩
  · exact Or.inr ⟨hv, fun w huw ↦ Subtype.ext (hw w.val huw)⟩

/-- Every induced subgraph of a `k`-star-forest is a `k`-star-forest. -/
theorem IsKStarForest.induce {H : SimpleGraph V} {k : ℕ} (h : H.IsKStarForest k) (s : Set V) :
    (H.induce s).IsKStarForest k := by
  classical
  obtain ⟨R, hRc, hR⟩ := isKStarForest_iff_exists_finset_centers.mp h
  have hfin : (s ∩ (R : Set V)).Finite := R.finite_toSet.inter_of_right s
  let R' : Finset s := (hfin.preimage Subtype.val_injective.injOn).toFinset
  have hR'card : R'.card ≤ R.card := by
    have hinj : ∀ x ∈ R', (x : V) ∈ R := fun x hx ↦
      ((Set.Finite.mem_toFinset _).mp hx).2
    simpa [Finset.card_image_of_injective _ Subtype.val_injective] using
      Finset.card_le_card (Finset.image_subset_iff.mpr hinj)
  refine isKStarForest_iff_exists_finset_centers.mpr ⟨R', hR'card.trans hRc, fun u v huv ↦ ?_⟩
  rcases hR u.val v.val huv with ⟨hu, hw⟩ | ⟨hv, hw⟩
  · exact Or.inl ⟨(Set.Finite.mem_toFinset _).mpr ⟨u.property, hu⟩, fun w hvw ↦ Subtype.ext
      (hw w.val hvw)⟩
  · exact Or.inr ⟨(Set.Finite.mem_toFinset _).mpr ⟨v.property, hv⟩, fun w huw ↦ Subtype.ext
      (hw w.val huw)⟩

/-- **Edge bound for finite star forests**: for any finite star forest `H`, the number of edges
plus the number of nontrivial star components is at most `Nat.card V`. -/
theorem IsStarForest.ncard_edgeSet_add_ncard_nontrivialComponents_le_card [Finite V]
    {H : SimpleGraph V} (h : H.IsStarForest) :
    H.edgeSet.ncard + H.nontrivialComponents.ncard ≤ Nat.card V := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let S : Finset H.ConnectedComponent := H.nontrivialComponents.toFinite.toFinset
  obtain ⟨centerOf, hcenter_mem, hcenter_spec⟩ := exists_center_map_of_isStarForest h
  have hcenter_inj : Set.InjOn centerOf S := by
    intro C₁ _ C₂ _ hEq
    exact (hcenter_mem C₁).symm.trans (hEq ▸ hcenter_mem C₂)
  let R : Finset V := S.image centerOf
  have hRcard : R.card = H.nontrivialComponents.ncard := by
    rw [Finset.card_image_of_injOn hcenter_inj, ← Set.ncard_coe_finset,
      Set.Finite.coe_toFinset]
  have hedge_R : ∀ u v : V, H.Adj u v →
      (u ∈ R ∧ v ∉ R ∧ ∀ w, H.Adj v w → w = u) ∨
      (v ∈ R ∧ u ∉ R ∧ ∀ w, H.Adj u w → w = v) := by
    intro u v huv
    let C := H.connectedComponentMk u
    have hCS : C ∈ S := by
      rw [Set.Finite.mem_toFinset]
      exact mem_nontrivialComponents_iff_exists_adj.mpr ⟨u, v, huv, rfl⟩
    have huC : H.connectedComponentMk u = C := rfl
    have hvC : H.connectedComponentMk v = C := (ConnectedComponent.sound huv.reachable).symm
    obtain ⟨hne, huc | hvc⟩ := (hcenter_spec C u v huC hvC).mp huv
    · left
      refine ⟨Finset.mem_image.mpr ⟨C, hCS, huc.symm⟩, fun hvR ↦ ?_, fun w hvw ↦ ?_⟩
      · obtain ⟨C', _, hC'⟩ := Finset.mem_image.mp hvR
        have hCC' : C = C' := hvC.symm.trans (hC' ▸ hcenter_mem C')
        exact hne (huc.trans ((congrArg centerOf hCC').trans hC'))
      · have hwC : H.connectedComponentMk w = C :=
          (ConnectedComponent.sound hvw.reachable).symm.trans hvC
        obtain ⟨_, hvc | hwc⟩ := (hcenter_spec C v w hvC hwC).mp hvw
        · exact absurd (huc.trans hvc.symm) hne
        · exact hwc.trans huc.symm
    · right
      refine ⟨Finset.mem_image.mpr ⟨C, hCS, hvc.symm⟩, fun huR ↦ ?_, fun w huw ↦ ?_⟩
      · obtain ⟨C', _, hC'⟩ := Finset.mem_image.mp huR
        have hCC' : C = C' := huC.symm.trans (hC' ▸ hcenter_mem C')
        exact hne.symm (hvc.trans ((congrArg centerOf hCC').trans hC'))
      · have hwC : H.connectedComponentMk w = C :=
          (ConnectedComponent.sound huw.reachable).symm.trans huC
        obtain ⟨_, huc | hwc⟩ := (hcenter_spec C u w huC hwC).mp huw
        · exact absurd (huc.trans hvc.symm) hne
        · exact hwc.trans hvc.symm
  let leafVert : Sym2 V → V := fun e ↦
    if e.out.2 ∉ R then e.out.2 else e.out.1
  have hleafVert_prop : ∀ e ∈ H.edgeFinset, ∃ c ∈ R,
      H.Adj c (leafVert e) ∧ (∀ w, H.Adj (leafVert e) w → w = c) ∧
        e = s(c, leafVert e) ∧ leafVert e ∉ R := by
    intro e he
    let p := e.out
    have he_eq : s(p.1, p.2) = e := e.out_eq
    have hadj : H.Adj p.1 p.2 := by
      have hm := mem_edgeFinset.mp he
      rwa [← he_eq, mem_edgeSet] at hm
    rcases hedge_R p.1 p.2 hadj with ⟨h1R, h2nR, h2u⟩ | ⟨h2R, h1nR, h1u⟩
    · have hl : leafVert e = p.2 := by simp [leafVert, p, h2nR]
      rw [hl]
      exact ⟨p.1, h1R, hadj, h2u, he_eq.symm, h2nR⟩
    · have hl : leafVert e = p.1 := by
        change (if p.2 ∉ R then p.2 else p.1) = p.1
        rw [ite_eq_right_iff]
        exact fun h ↦ absurd h2R h
      rw [hl]
      exact ⟨p.2, h2R, hadj.symm, h1u, he_eq.symm.trans Sym2.eq_swap, h1nR⟩
  have hleaf_notMem : ∀ e ∈ H.edgeFinset, leafVert e ∉ R := fun e he ↦ by
    obtain ⟨_, _, _, _, _, hnR⟩ := hleafVert_prop e he
    exact hnR
  let leafMap : H.edgeFinset → (Finset.univ \ R : Finset V) := fun e ↦
    ⟨leafVert e.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hleaf_notMem e.val e.property⟩⟩
  have hleaf_inj : Function.Injective leafMap := by
    intro e₁ e₂ hEq
    obtain ⟨c₁, _, _, h₁u, h₁e, _⟩ := hleafVert_prop e₁.val e₁.property
    obtain ⟨c₂, _, h₂adj, _, h₂e, _⟩ := hleafVert_prop e₂.val e₂.property
    have hvEq : leafVert e₁.val = leafVert e₂.val := congrArg Subtype.val hEq
    have hcEq : c₁ = c₂ := (h₁u c₂ (hvEq ▸ h₂adj.symm)).symm
    exact Subtype.ext (h₁e.trans (by rw [hvEq, hcEq, ← h₂e]))
  have hle_card : H.edgeFinset.card ≤ (Finset.univ \ R : Finset V).card := by
    have hc := Fintype.card_le_of_injective leafMap hleaf_inj
    rwa [Fintype.card_coe, Fintype.card_coe] at hc
  have hsub_card : (Finset.univ \ R : Finset V).card = Fintype.card V - R.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hR_le : R.card ≤ Fintype.card V := Finset.card_le_univ R
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card, ← hRcard]
  omega

/-- For any finite `k`-star-forest `H` with `r` nontrivial components,
`H.edgeSet.ncard ≤ Nat.card V - r`. -/
theorem IsStarForest.ncard_edgeSet_le_card_sub_ncard_nontrivialComponents [Finite V]
    {H : SimpleGraph V} (h : H.IsStarForest) :
    H.edgeSet.ncard ≤ Nat.card V - H.nontrivialComponents.ncard :=
  Nat.le_sub_of_add_le h.ncard_edgeSet_add_ncard_nontrivialComponents_le_card

end StarForestDefs

/-! ### 2. Star Forests Constructed from Center-Assignment Maps -/

section StarForestOfMap

variable {V : Type*}

/-- The star forest on `V` with center set `R : Finset V` and parent map `π : V → V`: two vertices
`u ≠ v` are adjacent iff one lies in `R`, the other lies outside `R`, and `π` maps the non-center
vertex to the center. This always defines an `R.card`-star-forest without requiring disjointness
proofs. -/
def starForestOfMap (R : Finset V) (π : V → V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u ∈ R ∧ v ∉ R ∧ π v = u) ∨ (v ∈ R ∧ u ∉ R ∧ π u = v))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `SimpleGraph.starForestOfMap`. -/
lemma starForestOfMap_def (R : Finset V) (π : V → V) :
    starForestOfMap R π =
      { Adj := fun u v ↦ u ≠ v ∧ ((u ∈ R ∧ v ∉ R ∧ π v = u) ∨ (v ∈ R ∧ u ∉ R ∧ π u = v))
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by rfl

/-- Adjacency characterization of `SimpleGraph.starForestOfMap`. -/
@[simp, grind =]
lemma starForestOfMap_adj (R : Finset V) (π : V → V) (u v : V) :
    (starForestOfMap R π).Adj u v ↔
      u ≠ v ∧ ((u ∈ R ∧ v ∉ R ∧ π v = u) ∨ (v ∈ R ∧ u ∉ R ∧ π u = v)) := by exact Iff.rfl

/-- Convenience constructor for adjacency in `SimpleGraph.starForestOfMap R π`. -/
lemma starForestOfMap_adj_of_mem {R : Finset V} {π : V → V} {c u : V}
    (hc : c ∈ R) (hu : u ∉ R) (hπ : π u = c) : (starForestOfMap R π).Adj c u :=
  ⟨fun h ↦ hu (h ▸ hc), Or.inl ⟨hc, hu, hπ⟩⟩

/-- `SimpleGraph.starForestOfMap R π` is always an `R.card`-star-forest. -/
theorem isKStarForest_starForestOfMap (R : Finset V) (π : V → V) :
    (starForestOfMap R π).IsKStarForest R.card := by
  refine isKStarForest_iff_exists_finset_centers.mpr ⟨R, le_rfl, fun u v huv ↦ ?_⟩
  rcases huv.2 with ⟨huR, hvR, hπ⟩ | ⟨hvR, huR, hπ⟩
  · left
    refine ⟨huR, fun w hvw ↦ ?_⟩
    rcases hvw.2 with ⟨hvR', _, _⟩ | ⟨_, _, hπ'⟩
    · exact (hvR hvR').elim
    · exact hπ'.symm.trans hπ
  · right
    refine ⟨hvR, fun w huw ↦ ?_⟩
    rcases huw.2 with ⟨huR', _, _⟩ | ⟨_, _, hπ'⟩
    · exact (huR huR').elim
    · exact hπ'.symm.trans hπ

/-- `SimpleGraph.starForestOfMap R π` is a `k`-star-forest whenever `R.card ≤ k`. -/
theorem isKStarForest_starForestOfMap_of_le (R : Finset V) (π : V → V) {k : ℕ}
    (hR : R.card ≤ k) : (starForestOfMap R π).IsKStarForest k :=
  (isKStarForest_starForestOfMap R π).mono hR

end StarForestOfMap

/-! ### 3. Star-Forest and $k$-Star-Forest Decomposition Numbers -/

section DecompositionNumbers

variable {V W : Type*}

/-- The *star-forest number* (star arboricity) of a finite simple graph `G`, defined as the
minimum number `m : ℕ` of pairwise edge-disjoint star forests partitioning `E(G)`. -/
@[nolint unusedArguments]
noncomputable def starForestNumber [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | ∃ F : Fin m → SimpleGraph V,
    (∀ i, (F i).IsStarForest) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
      Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)}

/-- Definitional expansion of `SimpleGraph.starForestNumber`. -/
theorem starForestNumber_def [Finite V] (G : SimpleGraph V) :
    G.starForestNumber =
      sInf {m : ℕ | ∃ F : Fin m → SimpleGraph V,
        (∀ i, (F i).IsStarForest) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
          Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)} := by rfl

/-- The *`k`-star-forest number* of a finite simple graph `G`, defined as the minimum number
`m : ℕ` of pairwise edge-disjoint `k`-star-forests partitioning `E(G)` (meaningful for `k ≥ 1` or
edgeless `G`). -/
@[nolint unusedArguments]
noncomputable def kStarForestNumber [Finite V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ F : Fin m → SimpleGraph V,
    (∀ i, (F i).IsKStarForest k) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
      Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)}

/-- Definitional expansion of `SimpleGraph.kStarForestNumber`. -/
theorem kStarForestNumber_def [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.kStarForestNumber k =
      sInf {m : ℕ | ∃ F : Fin m → SimpleGraph V,
        (∀ i, (F i).IsKStarForest k) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
          Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)} := by rfl

private lemma exists_oneStarForest_edgePartition_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    ∃ F : Fin #G.edgeFinset → SimpleGraph V,
      (∀ i, (F i).IsKStarForest k) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
        Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) := by
  classical
  let eqv : Fin #G.edgeFinset ≃ G.edgeFinset :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe G.edgeFinset)).symm
  let F : Fin #G.edgeFinset → SimpleGraph V := fun i ↦ fromEdgeSet {(eqv i).val}
  have hedge : ∀ i, (F i).edgeSet = {(eqv i).val} := fun i ↦
    edgeSet_fromEdgeSet_of_subset (Set.singleton_subset_iff.mpr (mem_edgeFinset.mp
        (eqv i).property))
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro i
    have hsf : (F i).IsKStarForest 1 := by
      let p := (eqv i).val.out
      have huv_eq : (eqv i).val = s(p.1, p.2) := (eqv i).val.out_eq.symm
      refine isKStarForest_iff_exists_finset_centers.mpr ⟨{p.1}, le_rfl, fun x y hxy ↦ ?_⟩
      have hmem : s(x, y) ∈ (F i).edgeSet := hxy
      rw [hedge i, Set.mem_singleton_iff, huv_eq, Sym2.eq_iff] at hmem
      rcases hmem with ⟨hx1, hy2⟩ | ⟨hx2, hy1⟩
      · left
        refine ⟨hx1 ▸ Finset.mem_singleton_self _, fun w hyw ↦ ?_⟩
        have hmem' : s(y, w) ∈ (F i).edgeSet := hyw
        rw [hedge i, Set.mem_singleton_iff, huv_eq, Sym2.eq_iff] at hmem'
        rcases hmem' with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd (hy2.symm.trans h1) (fun h ↦ hxy.ne (hx1.trans (h.symm.trans hy2.symm)))
        · exact h2.trans hx1.symm
      · right
        refine ⟨hy1 ▸ Finset.mem_singleton_self _, fun w hxw ↦ ?_⟩
        have hmem' : s(x, w) ∈ (F i).edgeSet := hxw
        rw [hedge i, Set.mem_singleton_iff, huv_eq, Sym2.eq_iff] at hmem'
        rcases hmem' with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd (hx2.symm.trans h1) (fun h ↦ hxy.ne (hx2.trans (h.trans hy1.symm)))
        · exact h2.trans hy1.symm
    exact hsf.mono hk
  · intro i u v huv
    have he : s(u, v) ∈ (F i).edgeSet := huv
    rw [hedge i, Set.mem_singleton_iff] at he
    exact G.mem_edgeSet.mp (he ▸ mem_edgeFinset.mp (eqv i).property)
  · ext u v
    rw [iSup_adj]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun huv ↦ ?_⟩
    · have he : s(u, v) ∈ (F i).edgeSet := hi
      rw [hedge i, Set.mem_singleton_iff] at he
      exact G.mem_edgeSet.mp (he ▸ mem_edgeFinset.mp (eqv i).property)
    · let e : G.edgeFinset := ⟨s(u, v), mem_edgeFinset.mpr huv⟩
      refine ⟨eqv.symm e, ?_⟩
      rw [← mem_edgeSet, hedge, eqv.apply_symm_apply]
      exact Set.mem_singleton _
  · intro i j hij
    rw [hedge i, hedge j, Set.disjoint_singleton]
    exact fun h ↦ hij (eqv.injective (Subtype.ext h))

private lemma exists_edgePartition_pad {P : SimpleGraph V → Prop} (hbot : P ⊥)
    {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m)
    (F : Fin k → SimpleGraph V) (hP : ∀ i, P (F i)) (hLe : ∀ i, F i ≤ G)
    (hSup : ⨆ i, F i = G) (hDisj : Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)) :
    ∃ F' : Fin m → SimpleGraph V,
      (∀ i, P (F' i)) ∧ (∀ i, F' i ≤ G) ∧ (⨆ i, F' i = G) ∧
        Pairwise (fun i j ↦ Disjoint (F' i).edgeSet (F' j).edgeSet) := by
  classical
  let F' : Fin m → SimpleGraph V := fun i ↦ if h : i.val < k then F ⟨i.val, h⟩ else ⊥
  refine ⟨F', fun i ↦ ?_, fun i ↦ ?_, ?_, fun i j hij ↦ ?_⟩
  · dsimp only [F']; split_ifs; exacts [hP _, hbot]
  · dsimp only [F']; split_ifs; exacts [hLe _, bot_le]
  · ext u v; rw [iSup_adj]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun huv ↦ ?_⟩
    · dsimp only [F'] at hi; split_ifs at hi
      · exact hLe _ hi
      · simp only [bot_adj] at hi
    · rw [← hSup, iSup_adj] at huv
      obtain ⟨i, hi⟩ := huv
      refine ⟨⟨i.val, i.isLt.trans_le hkm⟩, ?_⟩
      dsimp only [F']; simp only [dite_eq_left i.isLt]; exact hi
  · dsimp only [F']
    split_ifs with hi hj hj
    · exact hDisj (fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h)))
    · rw [edgeSet_bot]; exact disjoint_bot_right
    · rw [edgeSet_bot]; exact disjoint_bot_left
    · rw [edgeSet_bot]; exact disjoint_bot_left

private lemma starForestNumber_mem [Finite V] (G : SimpleGraph V) :
    ∃ F : Fin G.starForestNumber → SimpleGraph V,
      (∀ i, (F i).IsStarForest) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
        Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨F, hK, hLe, hSup, hDisj⟩ :=
    exists_oneStarForest_edgePartition_card_edgeFinset G (k := 1) le_rfl
  exact Nat.sInf_mem
    (s := {m : ℕ | ∃ F : Fin m → SimpleGraph V,
      (∀ i, (F i).IsStarForest) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
        Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)})
    ⟨#G.edgeFinset, F, fun i ↦ (hK i).isStarForest, hLe, hSup, hDisj⟩

private lemma kStarForestNumber_mem [Finite V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    ∃ F : Fin (G.kStarForestNumber k) → SimpleGraph V,
      (∀ i, (F i).IsKStarForest k) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
        Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  exact Nat.sInf_mem
    (s := {m : ℕ | ∃ F : Fin m → SimpleGraph V,
      (∀ i, (F i).IsKStarForest k) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
        Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)})
    ⟨#G.edgeFinset, exists_oneStarForest_edgePartition_card_edgeFinset G hk⟩

/-- `G.starForestNumber ≤ m` iff `G` admits an edge partition into `m` star forests. -/
theorem starForestNumber_le_iff [Finite V] {G : SimpleGraph V} {m : ℕ} :
    G.starForestNumber ≤ m ↔
      ∃ F : Fin m → SimpleGraph V,
        (∀ i, (F i).IsStarForest) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
          Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) := by
  refine ⟨fun hm ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  obtain ⟨F, hSF, hLe, hSup, hDisj⟩ := starForestNumber_mem G
  exact exists_edgePartition_pad isStarForest_bot hm F hSF hLe hSup hDisj

/-- `m ≤ G.starForestNumber` iff every star-forest edge partition of `G` uses at least `m`
forests. -/
theorem le_starForestNumber_iff [Finite V] {G : SimpleGraph V} {m : ℕ} :
    m ≤ G.starForestNumber ↔
      ∀ t, (∃ F : Fin t → SimpleGraph V,
        (∀ i, (F i).IsStarForest) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
          Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)) → m ≤ t :=
  ⟨fun hm _ ht ↦ hm.trans (starForestNumber_le_iff.mpr ht),
    fun h ↦ h G.starForestNumber (starForestNumber_le_iff.mp le_rfl)⟩

/-- For `1 ≤ k`, `G.kStarForestNumber k ≤ m` iff `G` admits an edge partition into `m`
`k`-star-forests. -/
theorem kStarForestNumber_le_iff [Finite V] {G : SimpleGraph V} {k m : ℕ} (hk : 1 ≤ k) :
    G.kStarForestNumber k ≤ m ↔
      ∃ F : Fin m → SimpleGraph V,
        (∀ i, (F i).IsKStarForest k) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
          Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) := by
  refine ⟨fun hm ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  obtain ⟨F, hSF, hLe, hSup, hDisj⟩ := kStarForestNumber_mem G hk
  exact exists_edgePartition_pad (P := fun H ↦ H.IsKStarForest k)
    (isKStarForest_bot k) hm F hSF hLe hSup hDisj

/-- For `1 ≤ k`, `m ≤ G.kStarForestNumber k` iff every `k`-star-forest edge partition of `G` uses
at least `m` forests. -/
theorem le_kStarForestNumber_iff [Finite V] {G : SimpleGraph V} {k m : ℕ} (hk : 1 ≤ k) :
    m ≤ G.kStarForestNumber k ↔
      ∀ t, (∃ F : Fin t → SimpleGraph V,
        (∀ i, (F i).IsKStarForest k) ∧ (∀ i, F i ≤ G) ∧ (⨆ i, F i = G) ∧
          Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)) → m ≤ t :=
  ⟨fun hm _ ht ↦ hm.trans ((kStarForestNumber_le_iff hk).mpr ht),
    fun h ↦ h (G.kStarForestNumber k) ((kStarForestNumber_le_iff hk).mp le_rfl)⟩

private lemma exists_edgePartition_of_cover {P : SimpleGraph V → Prop}
    (hanti : ∀ ⦃A B⦄, A ≤ B → P B → P A) {G : SimpleGraph V} {m : ℕ}
    (F : Fin m → SimpleGraph V) (hP : ∀ i, P (F i)) (hLe : ∀ i, F i ≤ G)
    (hSup : ⨆ i, F i = G) :
    ∃ F' : Fin m → SimpleGraph V,
      (∀ i, P (F' i)) ∧ (∀ i, F' i ≤ G) ∧ (⨆ i, F' i = G) ∧
        Pairwise (fun i j ↦ Disjoint (F' i).edgeSet (F' j).edgeSet) := by
  classical
  let F' : Fin m → SimpleGraph V := fun i ↦
    { Adj := fun u v ↦ (F i).Adj u v ∧ ∀ j : Fin m, j < i → ¬(F j).Adj u v
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun j hj hadj ↦ h.2 j hj hadj.symm⟩⟩
      loopless := ⟨fun x h ↦ (F i).loopless.irrefl x h.1⟩ }
  have hF'le : ∀ i, F' i ≤ F i := fun _ _ _ h ↦ h.1
  refine ⟨F', fun i ↦ hanti (hF'le i) (hP i), fun i ↦ (hF'le i).trans (hLe i), ?_, ?_⟩
  · ext u v
    rw [iSup_adj]
    refine ⟨fun ⟨i, hi⟩ ↦ (hF'le i).trans (hLe i) hi, fun huv ↦ ?_⟩
    rw [← hSup, iSup_adj] at huv
    let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (F i).Adj u v
    obtain ⟨i₀, hi₀⟩ := huv
    have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    let minI := S.min' hSne
    refine ⟨minI, (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2, fun j hj hadj ↦ ?_⟩
    exact (not_le_of_gt hj) (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩))
  · intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    induction e using Sym2.ind with
    | _ u v =>
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact hej.2 i hlt hei.1
      · exact hei.2 j hlt hej.1

/-- **Cover-to-partition thinning for star forests**: any cover of `G` by `m` star forests can be
thinned into a pairwise edge-disjoint star-forest partition of `G`. -/
theorem exists_starForest_edgePartition_of_cover {G : SimpleGraph V} {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest) (hLe : ∀ i, F i ≤ G)
    (hSup : ⨆ i, F i = G) :
    ∃ F' : Fin m → SimpleGraph V,
      (∀ i, (F' i).IsStarForest) ∧ (∀ i, F' i ≤ G) ∧ (⨆ i, F' i = G) ∧
        Pairwise (fun i j ↦ Disjoint (F' i).edgeSet (F' j).edgeSet) :=
  exists_edgePartition_of_cover (fun _ _ h hB ↦ hB.anti h) F hSF hLe hSup

/-- **Cover-to-partition thinning for `k`-star-forests**: any cover of `G` by `m` `k`-star-forests
can be thinned into a pairwise edge-disjoint `k`-star-forest partition of `G`. -/
theorem exists_kStarForest_edgePartition_of_cover {G : SimpleGraph V} {k m : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsKStarForest k) (hLe : ∀ i, F i ≤ G)
    (hSup : ⨆ i, F i = G) :
    ∃ F' : Fin m → SimpleGraph V,
      (∀ i, (F' i).IsKStarForest k) ∧ (∀ i, F' i ≤ G) ∧ (⨆ i, F' i = G) ∧
        Pairwise (fun i j ↦ Disjoint (F' i).edgeSet (F' j).edgeSet) :=
  exists_edgePartition_of_cover (P := fun H ↦ H.IsKStarForest k)
    (fun _ _ h hB ↦ hB.anti h) F hSF hLe hSup

/-- A finite simple graph covered by `m` star forests has `G.starForestNumber ≤ m`. -/
theorem starForestNumber_le_of_cover [Finite V] {G : SimpleGraph V} {m : ℕ}
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsStarForest) (hLe : ∀ i, F i ≤ G)
    (hSup : ⨆ i, F i = G) : G.starForestNumber ≤ m :=
  starForestNumber_le_iff.mpr (exists_starForest_edgePartition_of_cover F hSF hLe hSup)

/-- A finite simple graph covered by `m` `k`-star-forests (`1 ≤ k`) has
`G.kStarForestNumber k ≤ m`. -/
theorem kStarForestNumber_le_of_cover [Finite V] {G : SimpleGraph V} {k m : ℕ} (hk : 1 ≤ k)
    (F : Fin m → SimpleGraph V) (hSF : ∀ i, (F i).IsKStarForest k) (hLe : ∀ i, F i ≤ G)
    (hSup : ⨆ i, F i = G) : G.kStarForestNumber k ≤ m :=
  (kStarForestNumber_le_iff hk).mpr (exists_kStarForest_edgePartition_of_cover F hSF hLe hSup)

/-- `G.kStarForestNumber` is antitone in `k` for `1 ≤ k₁ ≤ k₂`. -/
theorem kStarForestNumber_anti_k [Finite V] (G : SimpleGraph V) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) :
    G.kStarForestNumber k₂ ≤ G.kStarForestNumber k₁ := by
  obtain ⟨F, hSF, hLe, hSup, hDisj⟩ := (kStarForestNumber_le_iff (G := G) hk₁).mp le_rfl
  exact (kStarForestNumber_le_iff (hk₁.trans hle)).mpr
    ⟨F, fun i ↦ (hSF i).mono hle, hLe, hSup, hDisj⟩

/-- The star-forest number never exceeds the `k`-star-forest number (`1 ≤ k`). -/
theorem starForestNumber_le_kStarForestNumber [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) : G.starForestNumber ≤ G.kStarForestNumber k := by
  obtain ⟨F, hSF, hLe, hSup, hDisj⟩ := (kStarForestNumber_le_iff (G := G) hk).mp le_rfl
  exact starForestNumber_le_iff.mpr ⟨F, fun i ↦ (hSF i).isStarForest, hLe, hSup, hDisj⟩

/-- Spanning-subgraph monotonicity of `SimpleGraph.starForestNumber`. -/
theorem starForestNumber_mono [Finite V] {H G : SimpleGraph V} (hHG : H ≤ G) :
    H.starForestNumber ≤ G.starForestNumber := by
  obtain ⟨F, hSF, _, hSup, _⟩ := starForestNumber_mem G
  let F' : Fin G.starForestNumber → SimpleGraph V := fun i ↦ F i ⊓ H
  refine starForestNumber_le_of_cover F' (fun i ↦ (hSF i).anti inf_le_left)
    (fun _ ↦ inf_le_right) ?_
  ext u v
  rw [iSup_adj]
  constructor
  · rintro ⟨i, hi⟩
    exact hi.2
  · intro huv
    have huvG : G.Adj u v := hHG huv
    rw [← hSup, iSup_adj] at huvG
    obtain ⟨i, hi⟩ := huvG
    exact ⟨i, hi, huv⟩

/-- Spanning-subgraph monotonicity of `SimpleGraph.kStarForestNumber` (`1 ≤ k`). -/
theorem kStarForestNumber_mono [Finite V] {H G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hHG : H ≤ G) : H.kStarForestNumber k ≤ G.kStarForestNumber k := by
  obtain ⟨F, hSF, _, hSup, _⟩ := kStarForestNumber_mem G hk
  let F' : Fin (G.kStarForestNumber k) → SimpleGraph V := fun i ↦ F i ⊓ H
  refine kStarForestNumber_le_of_cover hk F' (fun i ↦ (hSF i).anti inf_le_left)
    (fun _ ↦ inf_le_right) ?_
  ext u v
  rw [iSup_adj]
  constructor
  · rintro ⟨i, hi⟩
    exact hi.2
  · intro huv
    have huvG : G.Adj u v := hHG huv
    rw [← hSup, iSup_adj] at huvG
    obtain ⟨i, hi⟩ := huvG
    exact ⟨i, hi, huv⟩

private lemma starForestNumber_le_of_iso [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.starForestNumber ≤ H.starForestNumber := by
  obtain ⟨F, hSF, hLe, hSup, _⟩ := starForestNumber_mem H
  let F' : Fin H.starForestNumber → SimpleGraph V := fun i ↦
    { Adj := fun u v ↦ (F i).Adj (e u) (e v)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ (F i).loopless.irrefl _ h⟩ }
  refine starForestNumber_le_of_cover F' (fun i ↦ ?_) (fun i u v huv ↦ ?_) ?_
  · have hiso : F' i ≃g F i := ⟨e.toEquiv, Iff.rfl⟩
    exact (hiso.isStarForest_iff).mpr (hSF i)
  · exact e.map_rel_iff.mp (hLe i huv)
  · ext u v
    rw [iSup_adj]
    constructor
    · rintro ⟨i, hi⟩
      exact e.map_rel_iff.mp (hLe i hi)
    · intro huv
      have heuv : H.Adj (e u) (e v) := e.map_rel_iff.mpr huv
      have heuv' : (⨆ i, F i).Adj (e u) (e v) := by rwa [hSup]
      rw [iSup_adj] at heuv'
      obtain ⟨i, hi⟩ := heuv'
      exact ⟨i, hi⟩

/-- Graph isomorphisms preserve `SimpleGraph.starForestNumber`. -/
theorem Iso.starForestNumber_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.starForestNumber = H.starForestNumber :=
  le_antisymm (starForestNumber_le_of_iso e) (starForestNumber_le_of_iso e.symm)

private lemma kStarForestNumber_le_of_iso [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} (hk : 1 ≤ k) :
    G.kStarForestNumber k ≤ H.kStarForestNumber k := by
  obtain ⟨F, hSF, hLe, hSup, _⟩ := kStarForestNumber_mem H hk
  let F' : Fin (H.kStarForestNumber k) → SimpleGraph V := fun i ↦
    { Adj := fun u v ↦ (F i).Adj (e u) (e v)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ (F i).loopless.irrefl _ h⟩ }
  refine kStarForestNumber_le_of_cover hk F' (fun i ↦ ?_) (fun i u v huv ↦ ?_) ?_
  · have hiso : F' i ≃g F i := ⟨e.toEquiv, Iff.rfl⟩
    exact (hiso.isKStarForest_iff k).mpr (hSF i)
  · exact e.map_rel_iff.mp (hLe i huv)
  · ext u v
    rw [iSup_adj]
    constructor
    · rintro ⟨i, hi⟩
      exact e.map_rel_iff.mp (hLe i hi)
    · intro huv
      have heuv : H.Adj (e u) (e v) := e.map_rel_iff.mpr huv
      have heuv' : (⨆ i, F i).Adj (e u) (e v) := by rwa [hSup]
      rw [iSup_adj] at heuv'
      obtain ⟨i, hi⟩ := heuv'
      exact ⟨i, hi⟩

/-- Graph isomorphisms preserve `SimpleGraph.kStarForestNumber` (`1 ≤ k`). -/
theorem Iso.kStarForestNumber_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} (hk : 1 ≤ k) : G.kStarForestNumber k = H.kStarForestNumber k :=
  le_antisymm (kStarForestNumber_le_of_iso e hk) (kStarForestNumber_le_of_iso e.symm hk)

/-- The star-forest number of the complete graph `K_n`. -/
noncomputable def completeStarForestNumber (n : ℕ) : ℕ :=
  (⊤ : SimpleGraph (Fin n)).starForestNumber

/-- Definitional expansion of `SimpleGraph.completeStarForestNumber`. -/
lemma completeStarForestNumber_def (n : ℕ) :
    completeStarForestNumber n = (⊤ : SimpleGraph (Fin n)).starForestNumber := by rfl

/-- The `k`-star-forest number `F_k(n)` of the complete graph `K_n`: the minimum number of
`k`-star-forests partitioning `E(K_n)`. -/
noncomputable def completeKStarForestNumber (k n : ℕ) : ℕ :=
  (⊤ : SimpleGraph (Fin n)).kStarForestNumber k

/-- Definitional expansion of `SimpleGraph.completeKStarForestNumber`. -/
lemma completeKStarForestNumber_def (k n : ℕ) :
    completeKStarForestNumber k n = (⊤ : SimpleGraph (Fin n)).kStarForestNumber k := by rfl

/-- Monotonicity of `SimpleGraph.completeStarForestNumber` in `n`. -/
theorem completeStarForestNumber_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    completeStarForestNumber n₁ ≤ completeStarForestNumber n₂ := by
  obtain ⟨F, hSF, _, hSup, _⟩ := starForestNumber_mem (⊤ : SimpleGraph (Fin n₂))
  let ι : Fin n₁ → Fin n₂ := Fin.castLE h
  let F' : Fin (completeStarForestNumber n₂) → SimpleGraph (Fin n₁) := fun i ↦
    { Adj := fun u v ↦ (F i).Adj (ι u) (ι v)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ (F i).loopless.irrefl _ h⟩ }
  refine starForestNumber_le_of_cover F' (fun i ↦ ?_) ?_ ?_
  · have hsub : F' i ≃g (F i).induce (Set.range ι) :=
      { toEquiv := Equiv.ofBijective (fun u ↦ ⟨ι u, u, rfl⟩)
          ⟨fun _ _ hu ↦ Fin.castLE_injective h (congrArg Subtype.val hu),
           fun ⟨_, u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩⟩
        map_rel_iff' := Iff.rfl }
    exact (hsub.isStarForest_iff).mpr ((hSF i).induce _)
  · intro i u v hadj
    exact fun heq ↦ (F i).ne_of_adj hadj (congrArg ι heq)
  · ext u v
    rw [iSup_adj]
    constructor
    · rintro ⟨i, hi⟩
      exact fun heq ↦ (F i).ne_of_adj hi (congrArg ι heq)
    · intro huv
      have huv2 : (⊤ : SimpleGraph (Fin n₂)).Adj (ι u) (ι v) :=
        (Fin.castLE_injective h).ne huv
      have huv2' : (⨆ i, F i).Adj (ι u) (ι v) := by rwa [hSup]
      rw [iSup_adj] at huv2'
      obtain ⟨i, hi⟩ := huv2'
      exact ⟨i, hi⟩

/-- Monotonicity of `SimpleGraph.completeKStarForestNumber` in `n` for `1 ≤ k`. -/
theorem completeKStarForestNumber_mono_n {k n₁ n₂ : ℕ} (hk : 1 ≤ k) (h : n₁ ≤ n₂) :
    completeKStarForestNumber k n₁ ≤ completeKStarForestNumber k n₂ := by
  obtain ⟨F, hSF, _, hSup, _⟩ := kStarForestNumber_mem (⊤ : SimpleGraph (Fin n₂)) hk
  let ι : Fin n₁ → Fin n₂ := Fin.castLE h
  let F' : Fin (completeKStarForestNumber k n₂) → SimpleGraph (Fin n₁) := fun i ↦
    { Adj := fun u v ↦ (F i).Adj (ι u) (ι v)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ (F i).loopless.irrefl _ h⟩ }
  refine kStarForestNumber_le_of_cover hk F' (fun i ↦ ?_) ?_ ?_
  · have hsub : F' i ≃g (F i).induce (Set.range ι) :=
      { toEquiv := Equiv.ofBijective (fun u ↦ ⟨ι u, u, rfl⟩)
          ⟨fun _ _ hu ↦ Fin.castLE_injective h (congrArg Subtype.val hu),
           fun ⟨_, u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩⟩
        map_rel_iff' := Iff.rfl }
    exact (hsub.isKStarForest_iff k).mpr ((hSF i).induce _)
  · intro i u v hadj
    exact fun heq ↦ (F i).ne_of_adj hadj (congrArg ι heq)
  · ext u v
    rw [iSup_adj]
    constructor
    · rintro ⟨i, hi⟩
      exact fun heq ↦ (F i).ne_of_adj hi (congrArg ι heq)
    · intro huv
      have huv2 : (⊤ : SimpleGraph (Fin n₂)).Adj (ι u) (ι v) :=
        (Fin.castLE_injective h).ne huv
      have huv2' : (⨆ i, F i).Adj (ι u) (ι v) := by rwa [hSup]
      rw [iSup_adj] at huv2'
      obtain ⟨i, hi⟩ := huv2'
      exact ⟨i, hi⟩

/-- Antitonicity of `SimpleGraph.completeKStarForestNumber` in `k` for `1 ≤ k₁ ≤ k₂`. -/
theorem completeKStarForestNumber_anti_k {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) (n : ℕ) :
    completeKStarForestNumber k₂ n ≤ completeKStarForestNumber k₁ n :=
  (⊤ : SimpleGraph (Fin n)).kStarForestNumber_anti_k hk₁ hle

/-- **Pach–Saghafian–Schnider Conjecture** (Pach, Saghafian, and Schnider, *Decomposition of
geometric graphs into star-forests*, 2023): for all integers `k ≥ 2` and `n ≥ k`, decomposing
`K_n` into `k`-star-forests requires at least `⌈(k + 1) * n / (2 * k)⌉₊` forests. (Disproved for
`k = 3, n = 27` and `k ≥ 4, n = 12m + 4 > 2k`.) -/
def PachSaghafianSchniderConjecture : Prop :=
  ∀ k n : ℕ, 2 ≤ k → k ≤ n →
    Nat.ceil ((((k + 1 : ℕ) : ℝ) * (n : ℝ)) / (2 * (k : ℝ))) ≤ completeKStarForestNumber k n

/-- Definitional expansion of `SimpleGraph.PachSaghafianSchniderConjecture`. -/
lemma pachSaghafianSchniderConjecture_def :
    PachSaghafianSchniderConjecture =
      (∀ k n : ℕ, 2 ≤ k → k ≤ n →
        Nat.ceil ((((k + 1 : ℕ) : ℝ) * (n : ℝ)) / (2 * (k : ℝ))) ≤
          completeKStarForestNumber k n) := by rfl

end DecompositionNumbers

/-! ### 4. Root Hypergraphs of Star-Forest Collections -/

section RootHypergraph

variable {V : Type*}

/-- The chosen star-center finset of a finite star forest `H`, picking one center per nontrivial
connected component. -/
noncomputable def starForestCenters [Fintype V] (H : SimpleGraph V) (hH : H.IsStarForest) :
    Finset V :=
  let _ := Classical.decEq V
  (H.nontrivialComponents.toFinite.toFinset).image fun C ↦
    ((isStar_iff_exists_center_adj_iff.mp
      (isStarForest_iff_forall_induce_isStar.mp hH C)).choose : V)

/-- Definitional expansion of `SimpleGraph.starForestCenters`. -/
lemma starForestCenters_def [Fintype V] (H : SimpleGraph V) (hH : H.IsStarForest) :
    starForestCenters H hH =
      let _ := Classical.decEq V
      (H.nontrivialComponents.toFinite.toFinset).image fun C ↦
        ((isStar_iff_exists_center_adj_iff.mp
          (isStarForest_iff_forall_induce_isStar.mp hH C)).choose : V) := by rfl

/-- The cardinality of `SimpleGraph.starForestCenters H hH` equals the number of nontrivial
components of `H`. -/
theorem starForestCenters_card [Fintype V] (H : SimpleGraph V) (hH : H.IsStarForest) :
    #(starForestCenters H hH) = H.nontrivialComponents.ncard := by
  classical
  have hHstar : ∀ C : H.ConnectedComponent, (H.induce C.supp).IsStar :=
    isStarForest_iff_forall_induce_isStar.mp hH
  let centerOf : H.ConnectedComponent → V := fun C ↦
    ((isStar_iff_exists_center_adj_iff.mp (hHstar C)).choose : V)
  have hmem : ∀ C, H.connectedComponentMk (centerOf C) = C := fun C ↦
    ((isStar_iff_exists_center_adj_iff.mp (hHstar C)).choose : C.supp).property
  have hinj : Set.InjOn centerOf (H.nontrivialComponents.toFinite.toFinset) := by
    intro C₁ _ C₂ _ hEq
    exact (hmem C₁).symm.trans (hEq ▸ hmem C₂)
  rw [starForestCenters_def]
  change #((H.nontrivialComponents.toFinite.toFinset).image centerOf) = _
  rw [Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

/-- If `H.IsKStarForest k`, then `SimpleGraph.starForestCenters H hH.isStarForest` has cardinality
at most `k`. -/
theorem starForestCenters_card_le [Fintype V] {k : ℕ} (H : SimpleGraph V)
    (hH : H.IsKStarForest k) : #(starForestCenters H hH.isStarForest) ≤ k := by
  rw [starForestCenters_card]
  have hle := hH.encard_nontrivialComponents_le
  have hfin := Set.finite_of_encard_le_coe hle
  rw [← hfin.cast_ncard_eq] at hle
  exact Nat.cast_le.mp hle

/-- Distinct vertices in `SimpleGraph.starForestCenters H hH` lie in different connected components
of `H`. -/
theorem starForestCenters_not_reachable [Fintype V] (H : SimpleGraph V) (hH : H.IsStarForest)
    {u v : V} (hu : u ∈ starForestCenters H hH) (hv : v ∈ starForestCenters H hH)
    (hne : u ≠ v) : ¬ H.Reachable u v := by
  classical
  rw [starForestCenters_def] at hu hv
  let S := H.nontrivialComponents.toFinite.toFinset
  have hHstar : ∀ C : H.ConnectedComponent, (H.induce C.supp).IsStar :=
    isStarForest_iff_forall_induce_isStar.mp hH
  let centerOf : H.ConnectedComponent → V := fun C ↦
    ((isStar_iff_exists_center_adj_iff.mp (hHstar C)).choose : V)
  have hu' : u ∈ S.image centerOf := hu
  have hv' : v ∈ S.image centerOf := hv
  obtain ⟨C₁, _, hC₁⟩ := Finset.mem_image.mp hu'
  obtain ⟨C₂, _, hC₂⟩ := Finset.mem_image.mp hv'
  intro hreach
  have hm₁ : H.connectedComponentMk u = C₁ :=
    hC₁ ▸ ((isStar_iff_exists_center_adj_iff.mp (hHstar C₁)).choose : C₁.supp).property
  have hm₂ : H.connectedComponentMk v = C₂ :=
    hC₂ ▸ ((isStar_iff_exists_center_adj_iff.mp (hHstar C₂)).choose : C₂.supp).property
  have hCeq : C₁ = C₂ := hm₁.symm.trans ((ConnectedComponent.sound hreach).trans hm₂)
  subst hCeq
  exact hne (hC₁.symm.trans hC₂)

/-- Every edge of a finite star forest `H` has one endpoint in `SimpleGraph.starForestCenters H hH`
whose opposite endpoint has that center as its unique neighbor in `H`. -/
theorem starForestCenters_adj_mem [Fintype V] (H : SimpleGraph V) (hH : H.IsStarForest)
    {u v : V} (huv : H.Adj u v) :
    (u ∈ starForestCenters H hH ∧ ∀ w, H.Adj v w → w = u) ∨
    (v ∈ starForestCenters H hH ∧ ∀ w, H.Adj u w → w = v) := by
  classical
  let C := H.connectedComponentMk u
  have hCS : C ∈ H.nontrivialComponents.toFinite.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact mem_nontrivialComponents_iff_exists_adj.mpr ⟨u, v, huv, rfl⟩
  have hHstar : ∀ D : H.ConnectedComponent, (H.induce D.supp).IsStar :=
    isStarForest_iff_forall_induce_isStar.mp hH
  let centerOf : H.ConnectedComponent → V := fun D ↦
    ((isStar_iff_exists_center_adj_iff.mp (hHstar D)).choose : V)
  have hsp := (isStar_iff_exists_center_adj_iff.mp (hHstar C)).choose_spec
  have huC : H.connectedComponentMk u = C := rfl
  have hvC : H.connectedComponentMk v = C := (ConnectedComponent.sound huv.reachable).symm
  have hcent : H.Adj u v → u = centerOf C ∨ v = centerOf C := fun hadj ↦ by
    obtain ⟨_, h⟩ := (hsp ⟨u, huC⟩ ⟨v, hvC⟩).mp hadj
    exact h.imp (congrArg Subtype.val) (congrArg Subtype.val)
  rcases hcent huv with huc | hvc
  · left
    refine ⟨?_, fun w hvw ↦ ?_⟩
    · rw [starForestCenters_def]
      exact Finset.mem_image.mpr ⟨C, hCS, huc.symm⟩
    · have hwC : H.connectedComponentMk w = C :=
        (ConnectedComponent.sound hvw.reachable).symm.trans hvC
      obtain ⟨_, h⟩ := (hsp ⟨v, hvC⟩ ⟨w, hwC⟩).mp hvw
      rcases h.imp (congrArg Subtype.val) (congrArg Subtype.val) with hvc' | hwc'
      · exact absurd (huc.trans hvc'.symm) huv.ne
      · exact hwc'.trans huc.symm
  · right
    refine ⟨?_, fun w huw ↦ ?_⟩
    · rw [starForestCenters_def]
      exact Finset.mem_image.mpr ⟨C, hCS, hvc.symm⟩
    · have hwC : H.connectedComponentMk w = C :=
        (ConnectedComponent.sound huw.reachable).symm.trans huC
      obtain ⟨_, h⟩ := (hsp ⟨u, huC⟩ ⟨w, hwC⟩).mp huw
      rcases h.imp (congrArg Subtype.val) (congrArg Subtype.val) with huc' | hwc'
      · exact absurd (huc'.trans hvc.symm) huv.ne
      · exact hwc'.trans hvc.symm

/-- Every vertex outside `SimpleGraph.starForestCenters H hH` has at most one neighbor in `H`. -/
theorem starForestCenters_unique_adj_of_notMem [Fintype V] (H : SimpleGraph V) (hH : H.IsStarForest)
    {v u w : V} (hv : v ∉ starForestCenters H hH) (hvu : H.Adj v u) (hvw : H.Adj v w) :
    u = w := by
  rcases starForestCenters_adj_mem H hH hvu with ⟨hv', _⟩ | ⟨_, huniq⟩
  · exact (hv hv').elim
  · exact (huniq w hvw).symm

/-- The *root-hypergraph* `starForestRootHypergraph F hF` of a finite family of star forests
`F : Fin m → SimpleGraph V`: a `MultiHypergraph V (Fin m)` whose `i`-th hyperedge selects one
center vertex per nontrivial star component of `F i`. -/
noncomputable def starForestRootHypergraph [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hF : ∀ i, (F i).IsStarForest) : MultiHypergraph V (Fin m) where
  verts := Finset.univ
  edges := Finset.univ
  inc i := starForestCenters (F i) (hF i)
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- Definitional expansion of `SimpleGraph.starForestRootHypergraph`. -/
lemma starForestRootHypergraph_def [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hF : ∀ i, (F i).IsStarForest) :
    starForestRootHypergraph F hF =
      { verts := Finset.univ
        edges := Finset.univ
        inc := fun i ↦ starForestCenters (F i) (hF i)
        inc_subset_verts := fun _ _ ↦ Finset.subset_univ _
        inc_eq_empty_of_notMem := fun _ h ↦ False.elim (h (Finset.mem_univ _)) } := by rfl

/-- The vertex finset of `SimpleGraph.starForestRootHypergraph F hF` is `Finset.univ`. -/
@[simp, grind =]
lemma starForestRootHypergraph_verts [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hF : ∀ i, (F i).IsStarForest) :
    (starForestRootHypergraph F hF).verts = Finset.univ := by rfl

/-- The hyperedge index finset of `SimpleGraph.starForestRootHypergraph F hF` is `Finset.univ`. -/
@[simp, grind =]
lemma starForestRootHypergraph_edges [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hF : ∀ i, (F i).IsStarForest) :
    (starForestRootHypergraph F hF).edges = Finset.univ := by rfl

/-- Definitional expansion of the incidence sets of `SimpleGraph.starForestRootHypergraph`. -/
lemma starForestRootHypergraph_inc [Fintype V] {m : ℕ} (F : Fin m → SimpleGraph V)
    (hF : ∀ i, (F i).IsStarForest) (i : Fin m) :
    (starForestRootHypergraph F hF).inc i = starForestCenters (F i) (hF i) := by rfl

/-- The cardinality of the `i`-th hyperedge of `starForestRootHypergraph F hF` equals the number of
nontrivial components of `F i`. -/
theorem starForestRootHypergraph_card_inc [Fintype V] {m : ℕ} (F : Fin m → SimpleGraph V)
    (hF : ∀ i, (F i).IsStarForest) (i : Fin m) :
    #((starForestRootHypergraph F hF).inc i) = (F i).nontrivialComponents.ncard := by
  rw [starForestRootHypergraph_inc, starForestCenters_card]

/-- If `(F i).IsKStarForest k`, then the `i`-th hyperedge of `starForestRootHypergraph F hF` has
cardinality at most `k`. -/
theorem starForestRootHypergraph_card_inc_le [Fintype V] {m k : ℕ}
    (F : Fin m → SimpleGraph V) (hF : ∀ i, (F i).IsKStarForest k) (i : Fin m) :
    #((starForestRootHypergraph F (fun j ↦ (hF j).isStarForest)).inc i) ≤ k := by
  rw [starForestRootHypergraph_inc]
  exact starForestCenters_card_le (F i) (hF i)

/-- Distinct vertices in the same hyperedge `(starForestRootHypergraph F hF).inc i` belong to
different connected components of `F i` (hence are non-reachable and non-adjacent in `F i`). -/
theorem starForestRootHypergraph_not_reachable [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hF : ∀ i, (F i).IsStarForest) {i : Fin m} {u v : V}
    (hu : u ∈ (starForestRootHypergraph F hF).inc i)
    (hv : v ∈ (starForestRootHypergraph F hF).inc i) (hne : u ≠ v) :
    ¬ (F i).Reachable u v := by
  rw [starForestRootHypergraph_inc] at hu hv
  exact starForestCenters_not_reachable (F i) (hF i) hu hv hne

/-- Every edge of `F i` has an endpoint in `(starForestRootHypergraph F hF).inc i` whose other
endpoint has unique neighbor that endpoint in `F i`. -/
theorem starForestRootHypergraph_adj_mem [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hF : ∀ i, (F i).IsStarForest) {i : Fin m} {u v : V}
    (huv : (F i).Adj u v) :
    (u ∈ (starForestRootHypergraph F hF).inc i ∧ ∀ w, (F i).Adj v w → w = u) ∨
    (v ∈ (starForestRootHypergraph F hF).inc i ∧ ∀ w, (F i).Adj u w → w = v) := by
  simpa only [starForestRootHypergraph_inc] using starForestCenters_adj_mem (F i) (hF i) huv

/-- If `v` does not lie in the `i`-th hyperedge of `starForestRootHypergraph F hF`, then `v` has
at most one neighbor in `F i`. -/
theorem starForestRootHypergraph_unique_adj_of_notMem [Fintype V] {m : ℕ}
    (F : Fin m → SimpleGraph V) (hF : ∀ i, (F i).IsStarForest) {i : Fin m} {v u w : V}
    (hv : v ∉ (starForestRootHypergraph F hF).inc i)
    (hvu : (F i).Adj v u) (hvw : (F i).Adj v w) : u = w := by
  rw [starForestRootHypergraph_inc] at hv
  exact starForestCenters_unique_adj_of_notMem (F i) (hF i) hv hvu hvw

end RootHypergraph

/-! ### 5. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `starGraph (0 : Fin 4)` is a star forest. -/
theorem isStarForest_starGraph_fin_four : (starGraph (0 : Fin 4)).IsStarForest :=
  isStarForest_starGraph (0 : Fin 4)

/-- Positive witness: `starGraph (0 : Fin 4)` is a `1`-star-forest. -/
theorem isKStarForest_starGraph : (starGraph (0 : Fin 4)).IsKStarForest 1 :=
  IsKStarForest.of_isStar le_rfl
    (isStar_iff_exists_center_adj_iff.mpr ⟨0, fun _ _ ↦ starGraph_adj⟩)

/-- Negative witness: the triangle `⊤ : SimpleGraph (Fin 3)` is not a star forest. -/
theorem not_isStarForest_completeGraph_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsStarForest := by
  intro h
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  have h20 : (⊤ : SimpleGraph (Fin 3)).Adj 2 0 := by decide
  let h012 : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))
  have hc : h012.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.isTrail_def]
      simp [h012]
    · simp [h012]
    · simp only [h012, Walk.support_cons, Walk.support_nil, List.tail_cons]
      decide
  exact h.isAcyclic h012 hc

/-- A matching of two disjoint edges on `Fin 4` (`0—1` and `2—3`). -/
def twoEdgeMatching : SimpleGraph (Fin 4) :=
  starForestOfMap {0, 2} (fun x ↦ if x = 1 then 0 else if x = 3 then 2 else x)

/-- Definitional expansion of `SimpleGraph.twoEdgeMatching`. -/
lemma twoEdgeMatching_def :
    twoEdgeMatching =
      starForestOfMap {0, 2} (fun x ↦ if x = 1 then 0 else if x = 3 then 2 else x) := by rfl

/-- Adjacency characterization of `SimpleGraph.twoEdgeMatching`. -/
@[simp, grind =]
lemma twoEdgeMatching_adj (u v : Fin 4) :
    twoEdgeMatching.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
  rw [twoEdgeMatching_def, starForestOfMap_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- Positive witness: `twoEdgeMatching` is a `2`-star-forest. -/
theorem isKStarForest_twoEdgeMatching_two : twoEdgeMatching.IsKStarForest 2 :=
  isKStarForest_starForestOfMap_of_le {0, 2} _ (by decide)

/-- Negative witness: `twoEdgeMatching` is not a `1`-star-forest. -/
theorem not_isKStarForest_twoEdgeMatching_one : ¬ twoEdgeMatching.IsKStarForest 1 := by
  intro h
  obtain ⟨R, hRc, hR⟩ := isKStarForest_iff_exists_finset_centers.mp h
  have h01 : twoEdgeMatching.Adj 0 1 := (twoEdgeMatching_adj 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
  have h23 : twoEdgeMatching.Adj 2 3 :=
    (twoEdgeMatching_adj 2 3).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  rcases hR 0 1 h01 with ⟨h0R, _⟩ | ⟨h1R, _⟩ <;>
    rcases hR 2 3 h23 with ⟨h2R, _⟩ | ⟨h3R, _⟩
  · have := Finset.card_le_card (show ({0, 2} : Finset (Fin 4)) ⊆ R by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
    rw [Finset.card_pair (by decide)] at this; omega
  · have := Finset.card_le_card (show ({0, 3} : Finset (Fin 4)) ⊆ R by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
    rw [Finset.card_pair (by decide)] at this; omega
  · have := Finset.card_le_card (show ({1, 2} : Finset (Fin 4)) ⊆ R by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
    rw [Finset.card_pair (by decide)] at this; omega
  · have := Finset.card_le_card (show ({1, 3} : Finset (Fin 4)) ⊆ R by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
    rw [Finset.card_pair (by decide)] at this; omega

end Witnesses

end SimpleGraph
