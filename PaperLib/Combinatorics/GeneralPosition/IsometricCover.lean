/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GeneralPosition.Basic
public import PaperLib.Combinatorics.SimpleGraph.IntervalIndex.Basic
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# General Position Sets, Isometric Covers, Block Graphs, and Trees

Foundational API extending `SimpleGraph.IsGeneralPositionSet` and
`SimpleGraph.generalPositionNumber` (`PaperLib.Combinatorics.GeneralPosition.Basic`) in simple
graphs `G : SimpleGraph V` (Manuel–Klavžar 2018), reusing
`PaperLib.SimpleGraph.Subgraph.IsConvex` and `PaperLib.SimpleGraph.IsBlockGraph`
(`PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic`) and
`PaperLib.SimpleGraph.IsGeodesicBetween` / `PaperLib.SimpleGraph.IsCollinearTriple`
(`PaperLib.Combinatorics.SimpleGraph.IntervalIndex.Basic`).

## Main declarations

- **Walk, betweenness, and clique characterizations**:
  `SimpleGraph.isGeneralPositionSet_iff_encard_le_two`,
  `SimpleGraph.isGeneralPositionSet_iff_forall_not_isGeodesicBetween`,
  `SimpleGraph.isGeneralPositionSet_iff_forall_not_isCollinearTriple`,
  `SimpleGraph.IsGeneralPositionSet.of_encard_le_two`,
  `SimpleGraph.IsClique.isGeneralPositionSet`, `SimpleGraph.isGeneralPositionSet_top`,
  `SimpleGraph.Iso.isGeneralPositionSet_preimage_iff`,
  `SimpleGraph.exists_finset_isGeneralPositionSet_card_eq`,
  `SimpleGraph.one_le_generalPositionNumber`, `SimpleGraph.two_le_generalPositionNumber`,
  `SimpleGraph.generalPositionNumber_top`.
- **Isometric cover lemma and subgraph transport**:
  `SimpleGraph.Subgraph.IsIsometricCover`, `SimpleGraph.Subgraph.isIsometricCover_def`,
  `SimpleGraph.Subgraph.isIsometricCover_iff`,
  `SimpleGraph.Subgraph.isGeneralPositionSet_image_iff_of_edist_eq`,
  `SimpleGraph.Subgraph.isGeneralPositionSet_preimage_of_edist_eq`,
  `SimpleGraph.Subgraph.IsConvex.isGeneralPositionSet_image`,
  `SimpleGraph.Subgraph.IsConvex.isGeneralPositionSet_preimage`,
  `SimpleGraph.Subgraph.IsConvex.generalPositionNumber_coe_le`,
  `SimpleGraph.Subgraph.IsIsometricCover.generalPositionNumber_le_sum`.
- **Simplicial bridges for block graphs and trees**:
  `SimpleGraph.IsSimplicial.not_isGeodesicBetween`,
  `SimpleGraph.isGeneralPositionSet_isSimplicial`,
  `SimpleGraph.IsBlockGraph.generalPositionNumber_eq_ncard_isSimplicial`,
  `SimpleGraph.IsBlockGraph.generalPositionNumber_eq_card_isSimplicial`,
  `SimpleGraph.IsTree.isSimplicial_iff_degree_le_one`,
  `SimpleGraph.IsTree.generalPositionNumber_eq_card_leaves`,
  `SimpleGraph.generalPositionNumber_pathGraph`.

## References

* Jing Tian, Sandi Klavžar, *General position sets, colinear sets, and Sierpiński product
  graphs*, arXiv:2404.05481 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. General Position Sets and Finite Bounds -/

section GeneralPositionSets

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma mem_takeUntil_of_notMem_takeUntil {u v b c : V} [DecidableEq V] :
    ∀ (p : G.Walk u v) (hb : b ∈ p.support) (hc : c ∈ p.support),
      b ∉ (p.takeUntil c hc).support → c ∈ (p.takeUntil b hb).support
  | .nil, hb, hc, hnot => by
    rw [Walk.mem_support_nil_iff] at hb hc; subst hb; subst hc
    exact absurd (Walk.start_mem_support _) hnot
  | .cons hadj r, hb, hc, hnot => by
    by_cases huc : u = c
    · exact huc ▸ Walk.start_mem_support _
    · have hub : u ≠ b := fun h ↦ hnot (h ▸ Walk.start_mem_support _)
      rw [Walk.support_cons, List.mem_cons] at hb hc
      have hb' := hb.resolve_left (Ne.symm hub); have hc' := hc.resolve_left (Ne.symm huc)
      have hnot' : b ∉ (r.takeUntil c hc').support := fun hm ↦
        hnot (by
          rw [Walk.takeUntil_cons hc' huc hadj]
          exact Walk.support_subset_support_cons _ _ hm)
      rw [Walk.takeUntil_cons hb' hub hadj]
      exact Walk.support_subset_support_cons _ _ (mem_takeUntil_of_notMem_takeUntil r hb' hc' hnot')

private lemma exists_subwalk_start_of_mem_support {u v : V} (p : G.Walk u v) {b c : V}
    (hb : b ∈ p.support) (hc : c ∈ p.support) :
    ∃ y z : V, ((y = b ∧ z = c) ∨ (y = c ∧ z = b)) ∧
      ∃ q : G.Walk u z, q.IsSubwalk p ∧ y ∈ q.support := by
  classical
  by_cases hbc : b ∈ (p.takeUntil c hc).support
  · exact ⟨b, c, Or.inl ⟨rfl, rfl⟩, p.takeUntil c hc, p.isSubwalk_takeUntil hc, hbc⟩
  · exact ⟨c, b, Or.inr ⟨rfl, rfl⟩, p.takeUntil b hb, p.isSubwalk_takeUntil hb,
      mem_takeUntil_of_notMem_takeUntil p hb hc hbc⟩

private lemma exists_subwalk_ordered_of_mem_support :
    ∀ {u v : V} (p : G.Walk u v) {a b c : V},
      a ∈ p.support → b ∈ p.support → c ∈ p.support → a ≠ b → b ≠ c → a ≠ c →
      ∃ x y z : V, (x ∈ ({a, b, c} : Set V) ∧ y ∈ ({a, b, c} : Set V) ∧
          z ∈ ({a, b, c} : Set V)) ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
        ∃ q : G.Walk x z, q.IsSubwalk p ∧ y ∈ q.support
  | _, _, .nil, _, _, _, ha, hb, _, hab, _, _ => by
    rw [Walk.mem_support_nil_iff] at ha hb; exact (hab (ha.trans hb.symm)).elim
  | u, _, .cons hadj r, a, b, c, ha, hb, hc, hab, hbc, hac => by
    let p : G.Walk u _ := Walk.cons hadj r
    by_cases hua : u = a
    · subst hua; obtain ⟨y, z, hyz, q, hsub, hyq⟩ := exists_subwalk_start_of_mem_support p hb hc
      rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨u, y, z, ⟨by simp, by simp, by simp⟩, hab, hbc, hac, q, hsub, hyq⟩
      · exact ⟨u, y, z, ⟨by simp, by simp, by simp⟩, hac, hbc.symm, hab, q, hsub, hyq⟩
    · by_cases hub : u = b
      · subst hub; obtain ⟨y, z, hyz, q, hsub, hyq⟩ := exists_subwalk_start_of_mem_support p ha hc
        rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨u, y, z, ⟨by simp, by simp, by simp⟩, hab.symm, hac, hbc, q, hsub, hyq⟩
        · exact ⟨u, y, z, ⟨by simp, by simp, by simp⟩, hbc, hac.symm, hab.symm, q, hsub, hyq⟩
      · by_cases huc : u = c
        · subst huc
          obtain ⟨y, z, hyz, q, hsub, hyq⟩ := exists_subwalk_start_of_mem_support p ha hb
          rcases hyz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨u, y, z, ⟨by simp, by simp, by simp⟩, hac.symm, hab, hbc.symm, q, hsub, hyq⟩
          · exact ⟨u, y, z, ⟨by simp, by simp, by simp⟩, hbc.symm, hab.symm, hac.symm, q, hsub, hyq⟩
        · rw [Walk.support_cons, List.mem_cons] at ha hb hc
          obtain ⟨x, y, z, hmem, hxy, hyz, hxz, q, hsub, hyq⟩ :=
            exists_subwalk_ordered_of_mem_support r (ha.resolve_left (Ne.symm hua))
              (hb.resolve_left (Ne.symm hub)) (hc.resolve_left (Ne.symm huc)) hab hbc hac
          exact ⟨x, y, z, hmem, hxy, hyz, hxz, q, hsub.cons hadj, hyq⟩

private lemma exists_mem_diff_of_one_lt_encard {T : Set V} {k : ℕ∞} (hk : k + 1 < T.encard)
    {a : V} (ha : a ∈ T) : k < (T \ {a}).encard := by
  have hEq : T.encard = (T \ {a}).encard + 1 := by
    rw [← Set.encard_insert_of_notMem (a := a) (s := T \ {a}) (by simp),
      Set.insert_sdiff_singleton, Set.insert_eq_of_mem ha]
  by_contra hle; rw [not_lt] at hle
  exact not_lt_of_ge (hEq ▸ add_le_add hle le_rfl) hk

private lemma exists_three_of_two_lt_encard {T : Set V} (hT : 2 < T.encard) :
    ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  obtain ⟨a, ha⟩ := Set.encard_pos.mp (lt_of_le_of_lt (by simp) hT)
  have h1 : (1 : ℕ∞) < (T \ {a}).encard := exists_mem_diff_of_one_lt_encard hT ha
  obtain ⟨b, hbT, hba⟩ := Set.encard_pos.mp (lt_of_le_of_lt (by simp) h1)
  have h0 : (0 : ℕ∞) < ((T \ {a}) \ {b}).encard :=
    exists_mem_diff_of_one_lt_encard (k := 0) (by simpa using h1) ⟨hbT, hba⟩
  obtain ⟨c, ⟨hcT, hca⟩, hcb⟩ := Set.encard_pos.mp h0
  exact ⟨a, ha, b, hbT, c, hcT, Ne.symm hba, fun h ↦ hcb h.symm, fun h ↦ hca h.symm⟩

/-- A vertex subset `S ⊆ V` is a general position set in `G` if and only if every shortest walk
in `G` meets `S` in at most `2` vertices. -/
theorem isGeneralPositionSet_iff_encard_le_two {S : Set V} :
    G.IsGeneralPositionSet S ↔
      ∀ ⦃u v : V⦄ (p : G.Walk u v),
        (p.length : ℕ∞) = G.edist u v → {x : V | x ∈ p.support ∧ x ∈ S}.encard ≤ 2 := by
  classical
  constructor
  · intro hS u v p hp_len
    by_contra hlt; rw [not_le] at hlt
    obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac⟩ := exists_three_of_two_lt_encard hlt
    obtain ⟨x, y, z, ⟨hx, hy, hz⟩, hxy, hyz, hxz, q, hsub, hyq⟩ :=
      exists_subwalk_ordered_of_mem_support p ha.1 hb.1 hc.1 hab hbc hac
    have hxS : x ∈ S := by rcases hx with rfl | rfl | rfl <;> [exact ha.2; exact hb.2; exact hc.2]
    have hyS : y ∈ S := by rcases hy with rfl | rfl | rfl <;> [exact ha.2; exact hb.2; exact hc.2]
    have hzS : z ∈ S := by rcases hz with rfl | rfl | rfl <;> [exact ha.2; exact hb.2; exact hc.2]
    have hp_dist : p.length = G.dist u v :=
      Nat.cast_injective (hp_len.trans p.reachable.coe_dist_eq_edist.symm)
    have hq_dist : q.length = G.dist x z := length_eq_dist_of_subwalk hp_dist hsub
    have hq_edist : (q.length : ℕ∞) = G.edist x z := by
      rw [hq_dist, q.reachable.coe_dist_eq_edist]
    rcases (isPositionable_iff_walk.mp (hS hxS hzS)) q hq_edist y hyq hyS with rfl | rfl
    · exact hxy rfl
    · exact hyz rfl
  · intro h u v hu hv
    rw [isPositionable_iff_walk]
    intro p hp_len x hxp hxS
    by_contra hne; push Not at hne
    have huv : u ≠ v := by
      intro heq; subst heq
      have hp0 : p.length = 0 := by
        simpa using hp_len
      cases p with
      | nil =>
        rw [Walk.mem_support_nil_iff] at hxp
        exact hne.1 hxp
      | cons _ _ => simp at hp0
    have hsub : ({u, x, v} : Set V) ⊆ {w : V | w ∈ p.support ∧ w ∈ S} := by
      rintro w (rfl | rfl | rfl)
      exacts [⟨p.start_mem_support, hu⟩, ⟨hxp, hxS⟩, ⟨p.end_mem_support, hv⟩]
    have h3 : (3 : ℕ∞) ≤ {w : V | w ∈ p.support ∧ w ∈ S}.encard := by
      rw [← Set.encard_eq_three.mpr ⟨u, x, v, hne.1.symm, huv, hne.2, rfl⟩]
      exact Set.encard_le_encard hsub
    exact absurd (h3.trans (h p hp_len)) (by decide)

/-- A set `S` is a general position set in `G` if and only if no vertex of `S` lies strictly
geodesically between two other vertices of `S`. -/
theorem isGeneralPositionSet_iff_forall_not_isGeodesicBetween {S : Set V} :
    G.IsGeneralPositionSet S ↔
      ∀ ⦃x y z : V⦄, x ∈ S → y ∈ S → z ∈ S → ¬ IsGeodesicBetween G x y z := by
  rw [isGeneralPositionSet_iff_encard_le_two]
  constructor
  · intro hS x y z hx hy hz hbet
    obtain ⟨hxz, hyI⟩ := isGeodesicBetween_iff_mem_geodesicInterval.mp hbet
    obtain ⟨p, hp_len, hyp⟩ := mem_geodesicInterval_iff_exists_walk_length_eq_dist.mp hyI.1
    have hle := hS p (by rw [hp_len, p.reachable.coe_dist_eq_edist])
    have hsub : ({x, y, z} : Set V) ⊆ {w : V | w ∈ p.support ∧ w ∈ S} := by
      rintro w (rfl | rfl | rfl)
      exacts [⟨p.start_mem_support, hx⟩, ⟨hyp, hy⟩, ⟨p.end_mem_support, hz⟩]
    have h3 : (3 : ℕ∞) ≤ {w : V | w ∈ p.support ∧ w ∈ S}.encard := by
      rw [← Set.encard_eq_three.mpr ⟨x, y, z, hbet.1, hbet.2.2.1, hbet.2.1, rfl⟩]
      exact Set.encard_le_encard hsub
    exact absurd (h3.trans hle) (by decide)
  · intro h u v p hp
    by_contra hlt; rw [not_le] at hlt
    obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac⟩ := exists_three_of_two_lt_encard hlt
    obtain ⟨x, y, z, ⟨hx, hy, hz⟩, hxy, hyz, hxz, q, hsub, hyq⟩ :=
      exists_subwalk_ordered_of_mem_support p ha.1 hb.1 hc.1 hab hbc hac
    have hxS : x ∈ S := by rcases hx with rfl | rfl | rfl <;> [exact ha.2; exact hb.2; exact hc.2]
    have hyS : y ∈ S := by rcases hy with rfl | rfl | rfl <;> [exact ha.2; exact hb.2; exact hc.2]
    have hzS : z ∈ S := by rcases hz with rfl | rfl | rfl <;> [exact ha.2; exact hb.2; exact hc.2]
    have hp_dist : p.length = G.dist u v :=
      Nat.cast_injective (hp.trans p.reachable.coe_dist_eq_edist.symm)
    have hyI : y ∈ geodesicInterval G x z :=
      mem_geodesicInterval_iff_exists_walk_length_eq_dist.mpr
        ⟨q, length_eq_dist_of_subwalk hp_dist hsub, hyq⟩
    exact h hxS hyS hzS
      (isGeodesicBetween_iff_mem_geodesicInterval.mpr ⟨hxz, hyI, by simp [hxy.symm, hyz]⟩)

/-- A set `S` is a general position set in `G` if and only if it contains no collinear triple. -/
theorem isGeneralPositionSet_iff_forall_not_isCollinearTriple {S : Set V} :
    G.IsGeneralPositionSet S ↔ ∀ ⦃s : Set V⦄, s ⊆ S → ¬ IsCollinearTriple G s := by
  rw [isGeneralPositionSet_iff_forall_not_isGeodesicBetween]
  refine ⟨fun h s hs hcol ↦ ?_, fun h x y z hx hy hz hbet ↦ ?_⟩
  · obtain ⟨x, y, z, rfl, hbet⟩ := (isCollinearTriple_def G s).mp hcol
    exact h (hs (by simp)) (hs (by simp)) (hs (by simp)) hbet
  · refine h (s := {x, y, z}) ?_ ((isCollinearTriple_def G {x, y, z}).mpr ⟨x, y, z, rfl, hbet⟩)
    rintro w (rfl | rfl | rfl) <;> assumption

/-- Any vertex set of extended cardinality at most `2` is a general position set. -/
theorem IsGeneralPositionSet.of_encard_le_two {S : Set V} (hS : S.encard ≤ 2) :
    G.IsGeneralPositionSet S :=
  isGeneralPositionSet_iff_encard_le_two.mpr fun _ _ _ _ ↦
    (Set.encard_le_encard fun _ hx ↦ (Set.mem_ofPred_eq.mp hx).2).trans hS

/-- Every clique of `G` is a general position set. -/
theorem IsClique.isGeneralPositionSet {S : Set V} (hS : G.IsClique S) :
    G.IsGeneralPositionSet S :=
  isGeneralPositionSet_iff_forall_not_isCollinearTriple.mpr fun _ hs hcol ↦
    hcol.not_isClique_three (hS.subset hs)

-- `@[simp]` omitted because `isGeneralPositionSet_iff` is `@[simp]`.
/-- Every subset of `V` is a general position set in the complete graph `⊤ : SimpleGraph V`. -/
theorem isGeneralPositionSet_top (S : Set V) : (⊤ : SimpleGraph V).IsGeneralPositionSet S :=
  (IsClique.top S).isGeneralPositionSet

/-- Graph isomorphisms preserve and reflect general position sets under preimage. -/
theorem Iso.isGeneralPositionSet_preimage_iff (e : G ≃g H) {T : Set W} :
    G.IsGeneralPositionSet (e ⁻¹' T) ↔ H.IsGeneralPositionSet T := by
  simpa [Set.image_preimage_eq T e.surjective] using
    (e.isGeneralPositionSet_image_iff (X := e ⁻¹' T)).symm

private lemma generalPositionNumber_set_bddAbove [Finite V] (G : SimpleGraph V) :
    BddAbove {n : ℕ | ∃ S : Finset V, S.card = n ∧ G.IsGeneralPositionSet (S : Set V)} := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ ⟨S, hc, _⟩ ↦ hc ▸ Finset.card_le_univ S⟩

/-- Every finite graph possesses a general position finset achieving
`G.generalPositionNumber`. -/
theorem exists_finset_isGeneralPositionSet_card_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsGeneralPositionSet (S : Set V) ∧ S.card = G.generalPositionNumber := by
  rw [generalPositionNumber_def]
  have hmem := Nat.sSup_mem
    (s := {n : ℕ | ∃ S : Finset V, S.card = n ∧ G.IsGeneralPositionSet (S : Set V)})
    ⟨0, ∅, rfl, by simp⟩
    (generalPositionNumber_set_bddAbove G)
  obtain ⟨S, hc, hS⟩ := hmem
  exact ⟨S, hS, hc⟩

/-- Every nonempty finite graph has general position number at least `1`. -/
theorem one_le_generalPositionNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.generalPositionNumber := by
  obtain ⟨v⟩ := ‹Nonempty V›
  simpa using (G.isGeneralPositionSet_singleton v).ncard_le_generalPositionNumber

/-- Every finite graph on at least two vertices has general position number at least `2`. -/
theorem two_le_generalPositionNumber [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    2 ≤ G.generalPositionNumber := by
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  simpa [Set.ncard_pair huv] using
    (G.isGeneralPositionSet_pair u v).ncard_le_generalPositionNumber

/-- The complete graph `⊤ : SimpleGraph V` on a finite type has general position number
`Fintype.card V`. -/
@[simp] theorem generalPositionNumber_top [Fintype V] :
    (⊤ : SimpleGraph V).generalPositionNumber = Fintype.card V := by
  refine le_antisymm ?_ ?_
  · have hle := (⊤ : SimpleGraph V).generalPositionNumber_le_card
    rwa [← Fintype.card_eq_nat_card] at hle
  · have hS : (⊤ : SimpleGraph V).IsGeneralPositionSet ((Finset.univ : Finset V) : Set V) :=
      isGeneralPositionSet_top _
    simpa only [Finset.card_univ] using hS.card_le_generalPositionNumber

end GeneralPositionSets

/-! ### 2. Isometric Covers and Subgraph Transport -/

section IsometricCover

variable {V : Type*} {G : SimpleGraph V}

/-- An indexed family `H : ι → G.Subgraph` is an *isometric cover* of `G` if each `(H i).coe`
preserves extended distances from `G` and `(⋃ i, (H i).verts) = Set.univ`. -/
@[expose] def Subgraph.IsIsometricCover (G : SimpleGraph V) {ι : Type*}
    (H : ι → G.Subgraph) : Prop :=
  (∀ i (u v : (H i).verts), (H i).coe.edist u v = G.edist u.val v.val) ∧
    (⋃ i, (H i).verts) = Set.univ

theorem Subgraph.isIsometricCover_def (G : SimpleGraph V) {ι : Type*} (H : ι → G.Subgraph) :
    Subgraph.IsIsometricCover G H =
      ((∀ i (u v : (H i).verts), (H i).coe.edist u v = G.edist u.val v.val) ∧
        (⋃ i, (H i).verts) = Set.univ) := rfl

@[simp, grind =]
theorem Subgraph.isIsometricCover_iff (G : SimpleGraph V) {ι : Type*} (H : ι → G.Subgraph) :
    Subgraph.IsIsometricCover G H ↔
      (∀ i (u v : (H i).verts), (H i).coe.edist u v = G.edist u.val v.val) ∧
        (⋃ i, (H i).verts) = Set.univ := Iff.rfl

private lemma Subgraph.isGeodesicBetween_iff_of_edist_eq {H : G.Subgraph}
    (hedist : ∀ u v : H.verts, H.coe.edist u v = G.edist u.val v.val) (x y z : H.verts) :
    IsGeodesicBetween H.coe x y z ↔ IsGeodesicBetween G x.val y.val z.val := by
  have hreach : H.coe.Reachable x z ↔ G.Reachable x.val z.val := by
    rw [← edist_ne_top_iff_reachable, ← edist_ne_top_iff_reachable, hedist x z]
  simp only [isGeodesicBetween_def, Subtype.val_injective.ne_iff, hreach,
    hedist x y, hedist y z, hedist x z]

/-- General position sets in a distance-preserving subgraph correspond precisely to general
position sets in `G` via image. -/
theorem Subgraph.isGeneralPositionSet_image_iff_of_edist_eq {H : G.Subgraph}
    (hedist : ∀ u v : H.verts, H.coe.edist u v = G.edist u.val v.val) {T : Set H.verts} :
    G.IsGeneralPositionSet (Subtype.val '' T) ↔ H.coe.IsGeneralPositionSet T := by
  simp only [isGeneralPositionSet_iff_forall_not_isGeodesicBetween]
  constructor
  · intro h x y z hx hy hz hbet
    exact h (Set.mem_image_of_mem Subtype.val hx) (Set.mem_image_of_mem Subtype.val hy)
      (Set.mem_image_of_mem Subtype.val hz)
      ((Subgraph.isGeodesicBetween_iff_of_edist_eq hedist x y z).mp hbet)
  · rintro h _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩ hbet
    exact h hx hy hz ((Subgraph.isGeodesicBetween_iff_of_edist_eq hedist x y z).mpr hbet)

/-- Pulling back a general position set of `G` along a distance-preserving subgraph yields a
general position set in `H.coe`. -/
theorem Subgraph.isGeneralPositionSet_preimage_of_edist_eq {H : G.Subgraph}
    (hedist : ∀ u v : H.verts, H.coe.edist u v = G.edist u.val v.val) {S : Set V}
    (hS : G.IsGeneralPositionSet S) :
    H.coe.IsGeneralPositionSet (Subtype.val ⁻¹' S) :=
  (Subgraph.isGeneralPositionSet_image_iff_of_edist_eq hedist).mp
    (hS.subset (Set.image_preimage_subset _ _))

/-- Pushing forward a general position set along a convex subgraph yields a general position set
in the ambient graph `G`. -/
theorem Subgraph.IsConvex.isGeneralPositionSet_image {H : G.Subgraph} (hH : Subgraph.IsConvex H)
    {T : Set H.verts} (hT : H.coe.IsGeneralPositionSet T) :
    G.IsGeneralPositionSet (Subtype.val '' T) :=
  (Subgraph.isGeneralPositionSet_image_iff_of_edist_eq hH.edist_coe).mpr hT

/-- Pulling back a general position set of `G` along a convex subgraph yields a general position
set in `H.coe`. -/
theorem Subgraph.IsConvex.isGeneralPositionSet_preimage {H : G.Subgraph} (hH : Subgraph.IsConvex H)
    {S : Set V} (hS : G.IsGeneralPositionSet S) :
    H.coe.IsGeneralPositionSet (Subtype.val ⁻¹' S) :=
  Subgraph.isGeneralPositionSet_preimage_of_edist_eq hH.edist_coe hS

/-- The general position number of a convex subgraph is at most that of the ambient graph. -/
theorem Subgraph.IsConvex.generalPositionNumber_coe_le [Finite V] {H : G.Subgraph}
    (hH : Subgraph.IsConvex H) : H.coe.generalPositionNumber ≤ G.generalPositionNumber := by
  obtain ⟨S, hS, hcard⟩ := H.coe.exists_finset_isGeneralPositionSet_card_eq
  let S' : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS' : G.IsGeneralPositionSet (S' : Set V) := by
    simpa [S', Finset.coe_map] using Subgraph.IsConvex.isGeneralPositionSet_image hH hS
  simpa [S', hcard] using hS'.card_le_generalPositionNumber

/-- **Isometric Cover Lemma.** If a finite indexed family of distance-preserving subgraphs covers
the vertex set of a finite graph `G`, then `G.generalPositionNumber` is at most the sum of their
general position numbers. -/
theorem Subgraph.IsIsometricCover.generalPositionNumber_le_sum [Finite V] {ι : Type*} [Fintype ι]
    {H : ι → G.Subgraph} (hcov : Subgraph.IsIsometricCover G H) :
    G.generalPositionNumber ≤ ∑ i : ι, (H i).coe.generalPositionNumber := by
  classical
  obtain ⟨S, hS, hcard⟩ := G.exists_finset_isGeneralPositionSet_card_eq
  let T : ι → Finset V := fun i ↦ S.filter (· ∈ (H i).verts)
  have hsub : S ⊆ Finset.univ.biUnion T := fun v hv ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.2 ▸ Set.mem_univ v)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hv, hi⟩⟩
  have hterm : ∀ i : ι, (T i).card ≤ (H i).coe.generalPositionNumber := fun i ↦ by
    have hpre := Subgraph.isGeneralPositionSet_preimage_of_edist_eq (hcov.1 i) hS
    have himg : (Subtype.val : (H i).verts → V) ''
        ((Subtype.val : (H i).verts → V) ⁻¹' (S : Set V)) = (T i : Set V) := by
      ext v; simp [T, and_comm]
    have hEq : (T i).card = ((Subtype.val : (H i).verts → V) ⁻¹' (S : Set V)).ncard := by
      rw [← Set.ncard_coe_finset, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hEq ▸ hpre.ncard_le_generalPositionNumber
  calc G.generalPositionNumber = S.card := hcard.symm
    _ ≤ (Finset.univ.biUnion T).card := Finset.card_le_card hsub
    _ ≤ ∑ i : ι, (T i).card := Finset.card_biUnion_le
    _ ≤ ∑ i : ι, (H i).coe.generalPositionNumber := Finset.sum_le_sum fun i _ ↦ hterm i

end IsometricCover

/-! ### 3. Block Graphs, Trees, and Simplicial Vertices -/

section BlockGraphsAndTrees

variable {V : Type*} {G : SimpleGraph V}

/-- No simplicial vertex can lie strictly geodesically between two vertices. -/
theorem IsSimplicial.not_isGeodesicBetween {y : V} (hy : G.IsSimplicial y) (x z : V) :
    ¬ IsGeodesicBetween G x y z := by
  intro hbet
  obtain ⟨-, hyI⟩ := isGeodesicBetween_iff_mem_geodesicInterval.mp hbet
  obtain ⟨p, hp_len, hyp⟩ := mem_geodesicInterval_iff_exists_walk_length_eq_dist.mp hyI.1
  obtain ⟨p₁, p₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hyp
  cases p₁ using Walk.concatRec with
  | Hnil => exact absurd rfl hbet.1
  | @Hconcat _ a _ q₁ h₁ =>
    cases p₂ with
    | nil => exact absurd rfl hbet.2.1
    | @cons _ b _ h₂ q₂ =>
      have hab_ne : a ≠ b := by
        rintro rfl
        have hle := dist_le (q₁.append q₂)
        simp only [Walk.length_append, Walk.length_concat, Walk.length_cons] at hle hp_len; omega
      have hle := dist_le (q₁.append (Walk.cons ((isSimplicial_iff.mp hy) h₁.symm h₂ hab_ne) q₂))
      simp only [Walk.length_append, Walk.length_concat, Walk.length_cons] at hle hp_len; omega

/-- The set of all simplicial vertices of any graph is a general position set. -/
theorem isGeneralPositionSet_isSimplicial (G : SimpleGraph V) :
    G.IsGeneralPositionSet {v : V | G.IsSimplicial v} := by
  rw [← simplicialVerts_def]
  exact ((isTotalGeneralPositionSet_iff_subset_simplicialVerts (G := G)).mpr
    Set.Subset.rfl).isGeneralPositionSet

/-- **Manuel–Klavžar formula** (`ncard` form): in a finite connected block graph,
`G.generalPositionNumber` equals the number of simplicial vertices. -/
theorem IsBlockGraph.generalPositionNumber_eq_ncard_isSimplicial [Finite V]
    (hconn : G.Connected) (hblock : IsBlockGraph G) :
    G.generalPositionNumber = {v : V | G.IsSimplicial v}.ncard := by
  rw [IsBlockGraph.generalPositionNumber_eq_simplicialNumber hconn hblock, simplicialNumber_def,
    simplicialVerts_def]

/-- **Manuel–Klavžar formula** (`Finset.card` form): in a finite connected block graph,
`G.generalPositionNumber` equals `(Finset.univ.filter G.IsSimplicial).card`. -/
theorem IsBlockGraph.generalPositionNumber_eq_card_isSimplicial [Fintype V]
    (hconn : G.Connected) (hblock : IsBlockGraph G) [DecidablePred G.IsSimplicial] :
    G.generalPositionNumber = (Finset.univ.filter G.IsSimplicial).card := by
  rw [IsBlockGraph.generalPositionNumber_eq_ncard_isSimplicial hconn hblock,
    ← Set.ncard_coe_finset]
  congr 1; ext v; simp

/-- In a finite tree, a vertex is simplicial if and only if its degree is at most `1`. -/
theorem IsTree.isSimplicial_iff_degree_le_one {T : SimpleGraph V} [Fintype V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v : V} : T.IsSimplicial v ↔ T.degree v ≤ 1 := by
  classical
  constructor
  · intro hv; by_contra hlt; rw [not_le] at hlt
    have hcard : 1 < (T.neighborFinset v).card := by simpa [card_neighborFinset_eq_degree] using hlt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
    rw [mem_neighborFinset] at hx hy
    have hadj := (isSimplicial_iff.mp hv) hx hy hxy
    refine hT.isAcyclic.cliqueFree_three {v, x, y} ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact (hab rfl).elim | exact hx | exact hy | exact hx.symm |
          exact hadj | exact hy.symm | exact hadj.symm
    · rw [Finset.card_insert_of_notMem (by simp [hx.ne, hy.ne]), Finset.card_pair hxy]
  · intro hdeg; rw [isSimplicial_iff]; intro x hx y hy hxy
    have hcard : (T.neighborFinset v).card ≤ 1 := by
      simpa [card_neighborFinset_eq_degree] using hdeg
    exact (hxy (Finset.card_le_one.mp hcard x ((mem_neighborFinset T v x).mpr hx)
      y ((mem_neighborFinset T v y).mpr hy))).elim

/-- In a finite tree on at least two vertices, `T.generalPositionNumber` equals
`T.leaves.card`. -/
theorem IsTree.generalPositionNumber_eq_card_leaves {T : SimpleGraph V} [Fintype V]
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    T.generalPositionNumber = T.leaves.card := by
  rw [IsBlockGraph.generalPositionNumber_eq_ncard_isSimplicial hT.connected
      (IsTree.isBlockGraph hT), ← Set.ncard_coe_finset]
  congr 1; ext v
  simp only [Set.mem_ofPred_eq, hT.isSimplicial_iff_degree_le_one, Finset.mem_coe, mem_leaves_iff]
  have h1 := hT.one_le_degree hcard v; omega

/-- Every path graph `pathGraph n` with `2 ≤ n` has general position number `2`. -/
theorem generalPositionNumber_pathGraph (n : ℕ) (hn : 2 ≤ n) :
    (pathGraph n).generalPositionNumber = 2 := by
  have hT : (pathGraph n).IsTree := isTree_pathGraph.mpr (by omega)
  rw [hT.generalPositionNumber_eq_card_leaves (by simpa using hn)]
  let v₀ : Fin n := ⟨0, by omega⟩; let vₙ : Fin n := ⟨n - 1, by omega⟩
  have hv_ne : v₀ ≠ vₙ := fun h ↦ by have := congrArg Fin.val h; simp [v₀, vₙ] at this; omega
  have hdeg0 : (pathGraph n).degree v₀ = 1 := by
    have hnf : (pathGraph n).neighborFinset v₀ = {⟨1, by omega⟩} := by
      ext w; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff, v₀]
      omega
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
  have hdegn : (pathGraph n).degree vₙ = 1 := by
    have hnf : (pathGraph n).neighborFinset vₙ = {⟨n - 2, by omega⟩} := by
      ext w; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff, vₙ]
      omega
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
  have hleaves : (pathGraph n).leaves = {v₀, vₙ} := by
    ext v; simp only [mem_leaves_iff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v₀, vₙ]
    refine ⟨fun hdeg ↦ ?_, fun h ↦ h.elim (fun hv ↦ (show v = v₀ from Fin.ext hv) ▸ hdeg0)
      (fun hv ↦ (show v = vₙ from Fin.ext hv) ▸ hdegn)⟩
    by_contra hmid; push Not at hmid
    have hvlt : v.val < n := v.isLt; have hv0 : v.val ≠ 0 := hmid.1
    have hvn : v.val ≠ n - 1 := hmid.2
    have h1 : (pathGraph n).Adj v ⟨v.val - 1, by omega⟩ := by
      rw [pathGraph_adj]; right; dsimp only; omega
    have h2 : (pathGraph n).Adj v ⟨v.val + 1, by omega⟩ := by rw [pathGraph_adj]; left; rfl
    have hne12 : (⟨v.val - 1, by omega⟩ : Fin n) ≠ ⟨v.val + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have h2le : 2 ≤ (pathGraph n).degree v := by
      rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hne12]
      refine Finset.card_le_card fun z hz ↦ ?_
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (mem_neighborFinset _ _ _).mpr h1
      · exact Finset.mem_singleton.mp hz ▸ (mem_neighborFinset _ _ _).mpr h2
    omega
  rw [hleaves, Finset.card_pair hv_ne]

end BlockGraphsAndTrees

/-! ### 4. Concrete Witnesses and Sharpness -/

section Witnesses

/-- Positive witness on `pathGraph 3`: the two leaves `{0, 2}` form a general position set. -/
theorem isGeneralPositionSet_pathGraph_three_endpoints :
    (pathGraph 3).IsGeneralPositionSet ({0, 2} : Set (Fin 3)) :=
  (pathGraph 3).isGeneralPositionSet_pair 0 2

/-- Negative witness on `pathGraph 3`: `Set.univ` is not a general position set. -/
theorem not_isGeneralPositionSet_pathGraph_three_univ :
    ¬ (pathGraph 3).IsGeneralPositionSet Set.univ := fun h ↦
  isGeneralPositionSet_iff_forall_not_isGeodesicBetween.mp h
    (Set.mem_univ 0) (Set.mem_univ 1) (Set.mem_univ 2) isGeodesicBetween_pathGraph_three

/-- The general position number of `pathGraph 3` is `2`. -/
theorem generalPositionNumber_pathGraph_three : (pathGraph 3).generalPositionNumber = 2 :=
  generalPositionNumber_pathGraph 3 (by decide)

private lemma isGeodesicBetween_of_adj_adj {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hnac : ¬ G.Adj a c) (hac : a ≠ c) :
    IsGeodesicBetween G a b c := by
  rw [isGeodesicBetween_iff_dist]
  have hd_le : G.dist a c ≤ 2 := dist_le (Walk.cons hab hbc.toWalk)
  have hd_gt : 1 < G.dist a c :=
    (hab.reachable.trans hbc.reachable).one_lt_dist_of_ne_of_not_adj hac hnac
  refine ⟨hab.ne, hbc.ne, hac, hab.reachable, hbc.reachable, ?_⟩
  rw [dist_eq_one_iff_adj.mpr hab, dist_eq_one_iff_adj.mpr hbc]; omega

/-- The general position number of `cycleGraph 4` is `2` (while it has `0` simplicial
vertices). -/
theorem generalPositionNumber_cycleGraph_four : (cycleGraph 4).generalPositionNumber = 2 := by
  refine le_antisymm ?_ (two_le_generalPositionNumber (cycleGraph 4))
  obtain ⟨S, hS, hcard⟩ := (cycleGraph 4).exists_finset_isGeneralPositionSet_card_eq
  rw [← hcard]; by_contra hlt; rw [not_le] at hlt
  have hnot := isGeneralPositionSet_iff_forall_not_isGeodesicBetween.mp hS
  have hc (a b c : Fin 4) (hab : (cycleGraph 4).Adj a b) (hbc : (cycleGraph 4).Adj b c)
      (hnac : ¬ (cycleGraph 4).Adj a c) (hac : a ≠ c) : ¬ (a ∈ S ∧ b ∈ S ∧ c ∈ S) :=
    fun ⟨ha, hb, hc'⟩ ↦ hnot ha hb hc' (isGeodesicBetween_of_adj_adj hab hbc hnac hac)
  have hmem : ∀ a : Fin 4, a ∉ S → ∀ b : Fin 4, b ≠ a → b ∈ S := by
    intro a ha b hba; by_contra hb
    have hsub : S ⊆ (Finset.univ.erase a).erase b := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hb (h ▸ hx),
        Finset.mem_erase.mpr ⟨fun h ↦ ha (h ▸ hx), Finset.mem_univ x⟩⟩
    have hc_a : (Finset.univ.erase a).card = 3 := by simp
    have hc_b : ((Finset.univ.erase a).erase b).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩), hc_a]
    have hle := Finset.card_le_card hsub; omega
  by_cases h0 : (0 : Fin 4) ∈ S
  · by_cases h1 : (1 : Fin 4) ∈ S
    · by_cases h2 : (2 : Fin 4) ∈ S
      · exact hc 0 1 2 (by decide) (by decide) (by decide) (by decide) ⟨h0, h1, h2⟩
      · exact hc 1 0 3 (by decide) (by decide) (by decide) (by decide)
          ⟨h1, h0, hmem 2 h2 3 (by decide)⟩
    · exact hc 0 3 2 (by decide) (by decide) (by decide) (by decide)
        ⟨h0, hmem 1 h1 3 (by decide), hmem 1 h1 2 (by decide)⟩
  · exact hc 1 2 3 (by decide) (by decide) (by decide) (by decide)
      ⟨hmem 0 h0 1 (by decide), hmem 0 h0 2 (by decide), hmem 0 h0 3 (by decide)⟩

/-- Sharpness witness for the block-graph general position formula: `cycleGraph 4` is not a block
graph and has `0` simplicial vertices, yet `(cycleGraph 4).generalPositionNumber = 2 ≠ 0`. -/
theorem generalPositionNumber_cycleGraph_four_ne_ncard_isSimplicial :
    ¬ IsBlockGraph (cycleGraph 4) ∧
      (cycleGraph 4).generalPositionNumber ≠ {v : Fin 4 | (cycleGraph 4).IsSimplicial v}.ncard := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hcl : (cycleGraph 4).IsClique Set.univ :=
      h.isClique_of_isBlock (isBlock_cycleGraph_four_iff.mpr rfl)
    exact (by decide : ¬ (cycleGraph 4).Adj 0 2)
      (hcl (Set.mem_univ 0) (Set.mem_univ 2) (by decide))
  · have hempty : {v : Fin 4 | (cycleGraph 4).IsSimplicial v} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hv
      fin_cases v
      · exact (by decide : ¬ (cycleGraph 4).Adj 1 3)
          ((isSimplicial_iff.mp hv) (by decide) (by decide) (by decide))
      · exact (by decide : ¬ (cycleGraph 4).Adj 0 2)
          ((isSimplicial_iff.mp hv) (by decide) (by decide) (by decide))
      · exact (by decide : ¬ (cycleGraph 4).Adj 1 3)
          ((isSimplicial_iff.mp hv) (by decide) (by decide) (by decide))
      · exact (by decide : ¬ (cycleGraph 4).Adj 0 2)
          ((isSimplicial_iff.mp hv) (by decide) (by decide) (by decide))
    rw [generalPositionNumber_cycleGraph_four, hempty, Set.ncard_empty]; decide

/-- Positive witness for block graphs: `⊤ : SimpleGraph (Fin 4)` is a block graph. -/
theorem isBlockGraph_top_fin_four : IsBlockGraph (⊤ : SimpleGraph (Fin 4)) := isBlockGraph_top

/-- Negative witness for trees: `⊤ : SimpleGraph (Fin 4)` is not a tree. -/
theorem not_isTree_top_fin_four : ¬ (⊤ : SimpleGraph (Fin 4)).IsTree := fun hT ↦
  hT.isAcyclic.cliqueFree_three {0, 1, 2} ⟨IsClique.top _, by decide⟩

/-- The complete graph `⊤ : SimpleGraph (Fin 4)` has general position number `4`. -/
theorem generalPositionNumber_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).generalPositionNumber = 4 := by simp

end Witnesses

end SimpleGraph
