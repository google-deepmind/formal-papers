/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal
public import PaperLib.Combinatorics.VertexSpan.PerfectBinaryTree

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Geodesics in Cartesian Box Products and Trees

This module characterizes geodesics and maximal geodesics in Cartesian box products
(`SimpleGraph.boxProd`), general trees (`SimpleGraph.IsTree`), and perfect binary trees
(`SimpleGraph.perfectBinaryTree`). All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.PerfectBinaryTreeVertex.leftChild`,
  `PaperLib.SimpleGraph.PerfectBinaryTreeVertex.rightChild`: explicit child navigation in the
  perfect binary tree $BT_h$ (fixing height-`0` vertices and leaves).

## Main results

* `PaperLib.SimpleGraph.boxProd_dist`: shortest-path distance in a box product `G □ H` of
  connected graphs equals the sum of the component distances.
* `PaperLib.SimpleGraph.Walk.isGeodesic_boxProd_iff`: a walk in `G □ H` is a geodesic if and only
  if both factor projections are geodesics.
* `PaperLib.SimpleGraph.isMaximalGeodesic_boxProd_iff_forall_adj`,
  `PaperLib.SimpleGraph.isMaximalGeodesic_boxProd_iff`: endpoint-extension and factor-projection
  characterizations of maximal geodesics in `G □ H`.
* `PaperLib.SimpleGraph.isMaximalGeodesic_boxProd_pathGraph_iff`: maximal geodesics in the finite
  grid `pathGraph r □ pathGraph s` (`2 ≤ r`, `2 ≤ s`) are precisely geodesics joining diagonally
  opposite corners.
* `PaperLib.SimpleGraph.IsTree.isGeodesic_iff_isPath`,
  `PaperLib.SimpleGraph.IsTree.exists_adj_dist_eq_add_one_of_two_le_degree`,
  `PaperLib.SimpleGraph.IsTree.isMaximalGeodesic_iff`: geodesics in trees coincide with simple
  paths, vertices of degree at least `2` admit distance-increasing neighbors, and maximal geodesics
  in nontrivial trees are simple paths between distinct leaves.
* `PaperLib.SimpleGraph.card_filter_depth_eq_perfectBinaryTreeVertex`,
  `PaperLib.SimpleGraph.isMaximalGeodesic_perfectBinaryTree_iff`: exact level cardinality `2 ^ d`
  and leaf-to-leaf characterization of maximal geodesics in `perfectBinaryTree r` (`1 ≤ r`).

## References

* R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, 2nd ed., CRC Press, 2011,
  ISBN 978-1-4398-1304-1.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics **173**, Springer, 2017,
  ISBN 978-3-662-53621-6.
* Paul Manuel, Boštjan Brešar, Sandi Klavžar, *The geodesic transversal problem on some
  networks*, arXiv:2109.09372 (2021) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Geodesics and Maximal Geodesics in Cartesian Box Products -/

section BoxProd

private lemma boxProd_dist_of_reachable {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    {a₁ a₂ : α} {b₁ b₂ : β} (hreach : (G □ H).Reachable (a₁, b₁) (a₂, b₂))
    (hL : G.Reachable a₁ a₂) (hR : H.Reachable b₁ b₂) :
    (G □ H).dist (a₁, b₁) (a₂, b₂) = G.dist a₁ a₂ + H.dist b₁ b₂ := by
  rw [← Nat.cast_inj (R := ℕ∞), hreach.coe_dist_eq_edist, edist_boxProd, Nat.cast_add,
    hL.coe_dist_eq_edist, hR.coe_dist_eq_edist]

/-- Shortest-path distance in a box product `G □ H` of connected graphs equals the sum of the
component distances. -/
theorem boxProd_dist {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (hG : G.Connected) (hH : H.Connected) (x y : α × β) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 :=
  boxProd_dist_of_reachable ((hG.boxProd hH) x y) (hG x.1 y.1) (hH x.2 y.2)

/-- A walk in a box product `G □ H` is a geodesic if and only if both of its factor projections
`ofBoxProdLeft` and `ofBoxProdRight` are geodesics. -/
theorem Walk.isGeodesic_boxProd_iff {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    [DecidableEq α] [DecidableEq β] [DecidableRel G.Adj] [DecidableRel H.Adj]
    {x y : α × β} (p : (G □ H).Walk x y) :
    p.IsGeodesic ↔ p.ofBoxProdLeft.IsGeodesic ∧ p.ofBoxProdRight.IsGeodesic := by
  rcases x with ⟨a₁, b₁⟩
  rcases y with ⟨a₂, b₂⟩
  have hdist : (G □ H).dist (a₁, b₁) (a₂, b₂) = G.dist a₁ a₂ + H.dist b₁ b₂ :=
    boxProd_dist_of_reachable ⟨p⟩ ⟨p.ofBoxProdLeft⟩ ⟨p.ofBoxProdRight⟩
  have hlen : p.length = p.ofBoxProdLeft.length + p.ofBoxProdRight.length :=
    Walk.length_boxProd p
  have hleL : G.dist a₁ a₂ ≤ p.ofBoxProdLeft.length := dist_le p.ofBoxProdLeft
  have hleR : H.dist b₁ b₂ ≤ p.ofBoxProdRight.length := dist_le p.ofBoxProdRight
  rw [Walk.isGeodesic_iff, Walk.isGeodesic_iff, Walk.isGeodesic_iff, hlen, hdist]
  dsimp only
  omega

/-- Endpoint-extension characterization of maximal geodesics in a box product `G □ H` of
connected graphs without decidability assumptions. -/
theorem isMaximalGeodesic_boxProd_iff_forall_adj {α β : Type*}
    {G : SimpleGraph α} {H : SimpleGraph β}
    (hG : G.Connected) (hH : H.Connected) {x y : α × β} (p : (G □ H).Walk x y) :
    p.IsMaximalGeodesic ↔
      p.IsGeodesic ∧
        (∀ a, G.Adj a x.1 → G.dist a y.1 ≤ G.dist x.1 y.1) ∧
        (∀ a, G.Adj y.1 a → G.dist x.1 a ≤ G.dist x.1 y.1) ∧
        (∀ b, H.Adj b x.2 → H.dist b y.2 ≤ H.dist x.2 y.2) ∧
        (∀ b, H.Adj y.2 b → H.dist x.2 b ≤ H.dist x.2 y.2) := by
  rw [Walk.isMaximalGeodesic_iff_forall_adj]
  constructor
  · rintro ⟨hp, hleft, hright⟩
    refine ⟨hp, fun a ha ↦ ?_, fun a ha ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · have hle := hleft (a, x.2) (boxProd_adj.mpr (.inl ⟨ha, rfl⟩))
      simp only [boxProd_dist hG hH] at hle; omega
    · have hle := hright (a, y.2) (boxProd_adj.mpr (.inl ⟨ha, rfl⟩))
      simp only [boxProd_dist hG hH] at hle; omega
    · have hle := hleft (x.1, b) (boxProd_adj.mpr (.inr ⟨hb, rfl⟩))
      simp only [boxProd_dist hG hH] at hle; omega
    · have hle := hright (y.1, b) (boxProd_adj.mpr (.inr ⟨hb, rfl⟩))
      simp only [boxProd_dist hG hH] at hle; omega
  · rintro ⟨hp, hLa, hLb, hRa, hRb⟩
    refine ⟨hp, fun ⟨a, b⟩ hab ↦ ?_, fun ⟨a, b⟩ hab ↦ ?_⟩
    · rcases boxProd_adj.mp hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
      · have hle := hLa a ha; simp only [boxProd_dist hG hH]; omega
      · have hle := hRa b hb; simp only [boxProd_dist hG hH]; omega
    · rcases boxProd_adj.mp hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
      · have hle := hLb a ha; simp only [boxProd_dist hG hH]; omega
      · have hle := hRb b hb; simp only [boxProd_dist hG hH]; omega

/-- A walk in a box product `G □ H` of connected graphs is a maximal geodesic if and only if
both of its factor projections `ofBoxProdLeft` and `ofBoxProdRight` are maximal geodesics. -/
theorem isMaximalGeodesic_boxProd_iff {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    [DecidableEq α] [DecidableEq β] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.Connected) (hH : H.Connected) {x y : α × β} (p : (G □ H).Walk x y) :
    p.IsMaximalGeodesic ↔
      p.ofBoxProdLeft.IsMaximalGeodesic ∧ p.ofBoxProdRight.IsMaximalGeodesic := by
  rw [isMaximalGeodesic_boxProd_iff_forall_adj hG hH, Walk.isGeodesic_boxProd_iff,
    Walk.isMaximalGeodesic_iff_forall_adj, Walk.isMaximalGeodesic_iff_forall_adj]
  tauto

private lemma pathGraph_endpoint_ext_iff {n : ℕ} (hn : 2 ≤ n) (u v : Fin n) :
    ((∀ u', (pathGraph n).Adj u' u → (pathGraph n).dist u' v ≤ (pathGraph n).dist u v) ∧
      (∀ v', (pathGraph n).Adj v v' → (pathGraph n).dist u v' ≤ (pathGraph n).dist u v)) ↔
      ((u.val = 0 ∧ v.val = n - 1) ∨ (u.val = n - 1 ∧ v.val = 0)) := by
  have hstepL : ∀ (k : ℕ), k < n → k + 1 = u.val ∨ u.val + 1 = k →
      (∀ u', (pathGraph n).Adj u' u → (pathGraph n).dist u' v ≤ (pathGraph n).dist u v) →
      Int.natAbs ((k : ℤ) - v.val) ≤ Int.natAbs ((u.val : ℤ) - v.val) := by
    intro k hk hsum hleft
    have hle := hleft ⟨k, hk⟩ (pathGraph_adj.mpr hsum)
    simpa [dist_pathGraph] using hle
  have hstepR : ∀ (k : ℕ), k < n → v.val + 1 = k ∨ k + 1 = v.val →
      (∀ v', (pathGraph n).Adj v v' → (pathGraph n).dist u v' ≤ (pathGraph n).dist u v) →
      Int.natAbs ((u.val : ℤ) - k) ≤ Int.natAbs ((u.val : ℤ) - v.val) := by
    intro k hk hsum hright
    have hle := hright ⟨k, hk⟩ (pathGraph_adj.mpr hsum)
    simpa [dist_pathGraph] using hle
  constructor
  · rintro ⟨hleft, hright⟩
    rcases lt_trichotomy u.val v.val with huv | huv | hvu
    · left; refine ⟨?_, ?_⟩
      · by_contra hu0; have := hstepL (u.val - 1) (by omega) (.inl (by omega)) hleft; omega
      · by_contra hvn; have := hstepR (v.val + 1) (by omega) (.inl rfl) hright; omega
    · exfalso
      by_cases hu0 : u.val = 0
      · have := hstepR 1 (by omega) (.inl (by omega)) hright; omega
      · have := hstepL (u.val - 1) (by omega) (.inl (by omega)) hleft; omega
    · right; refine ⟨?_, ?_⟩
      · by_contra hun; have := hstepL (u.val + 1) (by omega) (.inr rfl) hleft; omega
      · by_contra hv0; have := hstepR (v.val - 1) (by omega) (.inr (by omega)) hright; omega
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩) <;> refine ⟨fun u' _ ↦ ?_, fun v' _ ↦ ?_⟩ <;>
      simp only [dist_pathGraph] <;> omega

/-- For `2 ≤ r` and `2 ≤ s`, a walk in `pathGraph r □ pathGraph s` is a maximal geodesic if and
only if it is a geodesic connecting a pair of diagonally opposite corner vertices. -/
theorem isMaximalGeodesic_boxProd_pathGraph_iff {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    {x y : Fin r × Fin s} (p : (pathGraph r □ pathGraph s).Walk x y) :
    p.IsMaximalGeodesic ↔
      p.IsGeodesic ∧
        ((x = (⟨0, by omega⟩, ⟨0, by omega⟩) ∧
            y = (⟨r - 1, by omega⟩, ⟨s - 1, by omega⟩)) ∨
          (x = (⟨r - 1, by omega⟩, ⟨s - 1, by omega⟩) ∧
            y = (⟨0, by omega⟩, ⟨0, by omega⟩)) ∨
          (x = (⟨0, by omega⟩, ⟨s - 1, by omega⟩) ∧
            y = (⟨r - 1, by omega⟩, ⟨0, by omega⟩)) ∨
          (x = (⟨r - 1, by omega⟩, ⟨0, by omega⟩) ∧
            y = (⟨0, by omega⟩, ⟨s - 1, by omega⟩))) := by
  have hcr : (pathGraph r).Connected := connected_pathGraph.mpr (by omega)
  have hcs : (pathGraph s).Connected := connected_pathGraph.mpr (by omega)
  rw [isMaximalGeodesic_boxProd_iff_forall_adj hcr hcs]
  have hL := pathGraph_endpoint_ext_iff hr x.1 y.1
  have hR := pathGraph_endpoint_ext_iff hs x.2 y.2
  constructor
  · rintro ⟨hp, ha1, ha2, hb1, hb2⟩
    refine ⟨hp, ?_⟩
    have h1 := hL.mp ⟨ha1, ha2⟩
    have h2 := hR.mp ⟨hb1, hb2⟩
    rcases h1 with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;> rcases h2 with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
    · exact Or.inl ⟨Prod.ext (Fin.ext hx1) (Fin.ext hx2),
        Prod.ext (Fin.ext hy1) (Fin.ext hy2)⟩
    · exact Or.inr (Or.inr (Or.inl ⟨Prod.ext (Fin.ext hx1) (Fin.ext hx2),
        Prod.ext (Fin.ext hy1) (Fin.ext hy2)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨Prod.ext (Fin.ext hx1) (Fin.ext hx2),
        Prod.ext (Fin.ext hy1) (Fin.ext hy2)⟩))
    · exact Or.inr (Or.inl ⟨Prod.ext (Fin.ext hx1) (Fin.ext hx2),
        Prod.ext (Fin.ext hy1) (Fin.ext hy2)⟩)
  · rintro ⟨hp, hc⟩
    have h12 :
        ((x.1.val = 0 ∧ y.1.val = r - 1) ∨ (x.1.val = r - 1 ∧ y.1.val = 0)) ∧
          ((x.2.val = 0 ∧ y.2.val = s - 1) ∨ (x.2.val = s - 1 ∧ y.2.val = 0)) := by
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    obtain ⟨ha1, ha2⟩ := hL.mpr h12.1
    obtain ⟨hb1, hb2⟩ := hR.mpr h12.2
    exact ⟨hp, ha1, ha2, hb1, hb2⟩

end BoxProd

/-! ### 2. Geodesics and Child Navigation in Trees and Perfect Binary Trees -/

section TreeAndPerfectBinaryTree

/-- In any tree, a walk is a geodesic if and only if it is a simple path. -/
theorem IsTree.isGeodesic_iff_isPath {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} (p : G.Walk u v) : p.IsGeodesic ↔ p.IsPath := by
  refine ⟨Walk.IsGeodesic.isPath, fun hp ↦ ?_⟩
  obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist u v
  have hpq : p = q := Subtype.mk.inj (hT.isAcyclic.subsingleton_path u v |>.elim ⟨p, hp⟩ ⟨q, hq⟩)
  rw [Walk.isGeodesic_iff, hpq, hqlen]

/-- In a tree `G`, any vertex `u` of degree at least `2` admits an adjacent neighbor `w` strictly
farther from any given vertex `v` (`G.dist w v = G.dist u v + 1`). -/
theorem IsTree.exists_adj_dist_eq_add_one_of_two_le_degree {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) {u : V} [Fintype (G.neighborSet u)] (hdeg : 2 ≤ G.degree u) (v : V) :
    ∃ w : V, G.Adj u w ∧ G.dist w v = G.dist u v + 1 := by
  classical
  by_cases huv : u = v
  · subst huv
    have hpos : 0 < G.degree u := by omega
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj u).mp hpos
    exact ⟨w, hw, by simp [dist_eq_one_iff_adj.mpr hw.symm]⟩
  · obtain ⟨p, hp, -⟩ := hT.connected.exists_path_of_dist u v
    have hnil : ¬ p.Nil := Walk.not_nil_of_ne huv
    have hadj0 : G.Adj u p.snd := p.adj_snd hnil
    have hmem0 : p.snd ∈ G.neighborFinset u := (G.mem_neighborFinset u p.snd).mpr hadj0
    have hcard : 0 < ((G.neighborFinset u).erase p.snd).card := by
      rw [Finset.card_erase_of_mem hmem0, card_neighborFinset_eq_degree]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
    rw [Finset.mem_erase, mem_neighborFinset] at hw
    obtain ⟨hwne, hadjw⟩ := hw
    refine ⟨w, hadjw, ?_⟩
    rcases hT.dist_eq_dist_add_one_of_adj v hadjw with hdu | hdw
    · exfalso
      obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist w v
      have huq : u ∉ q.support := by
        intro hu
        have hle := dist_le (q.dropUntil u hu)
        have hdrop := q.length_dropUntil_le_length hu
        rw [hqlen] at hdrop
        have hdc1 : G.dist v w = G.dist w v := dist_comm
        have hdc2 : G.dist v u = G.dist u v := dist_comm
        omega
      have hcons_path : (Walk.cons hadjw q).IsPath := (Walk.cons_isPath_iff hadjw q).mpr ⟨hq, huq⟩
      have heq : Walk.cons hadjw q = p :=
        Subtype.mk.inj (hT.isAcyclic.subsingleton_path u v |>.elim ⟨_, hcons_path⟩ ⟨p, hp⟩)
      have hsnd := congrArg Walk.snd heq
      simp only [Walk.snd_cons] at hsnd
      exact hwne hsnd
    · simpa [dist_comm] using hdw

private lemma IsTree.dist_le_of_degree_eq_one {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} [Fintype (G.neighborSet u)] {p : G.Walk u v} (hp : p.IsPath) (huv : u ≠ v)
    (hu : G.degree u = 1) {u' : V} (hu' : G.Adj u' u) : G.dist u' v ≤ G.dist u v := by
  have hnil : ¬ p.Nil := Walk.not_nil_of_ne huv
  obtain ⟨_, _, hwuniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
  have hu'eq : u' = p.snd := (hwuniq u' hu'.symm).trans (hwuniq p.snd (p.adj_snd hnil)).symm
  subst hu'eq
  have hgeo : p.IsGeodesic := (IsTree.isGeodesic_iff_isPath hT p).mpr hp
  have htail_geo : p.tail.IsGeodesic := (IsTree.isGeodesic_iff_isPath hT p.tail).mpr hp.tail
  rw [Walk.isGeodesic_iff] at hgeo htail_geo
  have hlen := Walk.length_tail_add_one hnil
  omega

/-- In a nontrivial tree `G`, a walk `p : G.Walk u v` is a maximal geodesic if and only if it is
a path between distinct degree-`1` leaves (`u ≠ v`, `G.degree u = 1`, `G.degree v = 1`). -/
theorem IsTree.isMaximalGeodesic_iff {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    [Nontrivial V] {u v : V} [Fintype (G.neighborSet u)] [Fintype (G.neighborSet v)]
    (p : G.Walk u v) :
    p.IsMaximalGeodesic ↔ p.IsPath ∧ u ≠ v ∧ G.degree u = 1 ∧ G.degree v = 1 := by
  constructor
  · intro hp
    have hp_path : p.IsPath := hp.isPath
    have hfa := (Walk.isMaximalGeodesic_iff_forall_adj p).mp hp
    have huv : u ≠ v := by
      rintro rfl
      obtain ⟨z, hzu⟩ := exists_ne u
      obtain ⟨q, -, -⟩ := hT.connected.exists_path_of_dist u z
      have hadj : G.Adj q.snd u := (q.adj_snd (Walk.not_nil_of_ne hzu.symm)).symm
      have hle := hfa.2.1 q.snd hadj
      rw [dist_eq_one_iff_adj.mpr hadj, dist_self] at hle
      omega
    have hpos_u : 0 < G.degree u :=
      (G.degree_pos_iff_exists_adj u).mpr ⟨p.snd, p.adj_snd (Walk.not_nil_of_ne huv)⟩
    have hpos_v : 0 < G.degree v :=
      (G.degree_pos_iff_exists_adj v).mpr
        ⟨p.reverse.snd, p.reverse.adj_snd (Walk.not_nil_of_ne huv.symm)⟩
    have hdeg_u : G.degree u = 1 := by
      by_contra hne
      obtain ⟨w, hw, hdw⟩ :=
        IsTree.exists_adj_dist_eq_add_one_of_two_le_degree hT (by omega : 2 ≤ G.degree u) v
      have hle := hfa.2.1 w hw.symm
      omega
    have hdeg_v : G.degree v = 1 := by
      by_contra hne
      obtain ⟨w, hw, hdw⟩ :=
        IsTree.exists_adj_dist_eq_add_one_of_two_le_degree hT (by omega : 2 ≤ G.degree v) u
      have hle := hfa.2.2 w hw
      rw [dist_comm (u := w), dist_comm (u := v)] at hdw
      omega
    exact ⟨hp_path, huv, hdeg_u, hdeg_v⟩
  · rintro ⟨hp, huv, hu, hv⟩
    refine (Walk.isMaximalGeodesic_iff_forall_adj p).mpr
      ⟨(IsTree.isGeodesic_iff_isPath hT p).mpr hp, fun u' hu' ↦ ?_, fun v' hv' ↦ ?_⟩
    · exact IsTree.dist_le_of_degree_eq_one hT hp huv hu hu'
    · rw [dist_comm (u := u), dist_comm (u := u)]
      exact IsTree.dist_le_of_degree_eq_one hT hp.reverse huv.symm hv hv'.symm

namespace PerfectBinaryTreeVertex

open _root_.SimpleGraph.PerfectBinaryTreeVertex

/-- Left child of a vertex in $BT_h$ (fixing `v` at height `0` or leaves). -/
@[expose] def leftChild : {h : ℕ} → PerfectBinaryTreeVertex h → PerfectBinaryTreeVertex h
  | 0, v => v
  | _ + 1, .root => .left .root
  | _ + 1, .left u => .left (leftChild u)
  | _ + 1, .right u => .right (leftChild u)

/-- Right child of a vertex in $BT_h$ (fixing `v` at height `0` or leaves). -/
@[expose] def rightChild : {h : ℕ} → PerfectBinaryTreeVertex h → PerfectBinaryTreeVertex h
  | 0, v => v
  | _ + 1, .root => .right .root
  | _ + 1, .left u => .left (rightChild u)
  | _ + 1, .right u => .right (rightChild u)

@[simp] theorem leftChild_zero (v : PerfectBinaryTreeVertex 0) : leftChild v = v := by
  cases v; rfl

@[simp] theorem leftChild_root {h : ℕ} :
    leftChild (.root : PerfectBinaryTreeVertex (h + 1)) = .left .root := rfl

@[simp] theorem leftChild_left {h : ℕ} (u : PerfectBinaryTreeVertex h) :
    leftChild (PerfectBinaryTreeVertex.left u) = .left (leftChild u) := rfl

@[simp] theorem leftChild_right {h : ℕ} (u : PerfectBinaryTreeVertex h) :
    leftChild (PerfectBinaryTreeVertex.right u) = .right (leftChild u) := rfl

@[simp] theorem rightChild_zero (v : PerfectBinaryTreeVertex 0) : rightChild v = v := by
  cases v; rfl

@[simp] theorem rightChild_root {h : ℕ} :
    rightChild (.root : PerfectBinaryTreeVertex (h + 1)) = .right .root := rfl

@[simp] theorem rightChild_left {h : ℕ} (u : PerfectBinaryTreeVertex h) :
    rightChild (PerfectBinaryTreeVertex.left u) = .left (rightChild u) := rfl

@[simp] theorem rightChild_right {h : ℕ} (u : PerfectBinaryTreeVertex h) :
    rightChild (PerfectBinaryTreeVertex.right u) = .right (rightChild u) := rfl

private lemma depth_lt_rec {P : ∀ {h : ℕ}, PerfectBinaryTreeVertex h → Prop}
    (hroot : ∀ {h : ℕ}, P (.root : PerfectBinaryTreeVertex (h + 1)))
    (hleft : ∀ {h : ℕ} (u : PerfectBinaryTreeVertex h), u.depth < h → P u → P (.left u))
    (hright : ∀ {h : ℕ} (u : PerfectBinaryTreeVertex h), u.depth < h → P u → P (.right u))
    {h : ℕ} {v : PerfectBinaryTreeVertex h} (hv : v.depth < h) : P v := by
  induction h with
  | zero => simp at hv
  | succ h ih =>
    cases v with
    | root => exact hroot
    | left u =>
      have hu : u.depth < h := by simpa using hv
      exact hleft u hu (ih hu)
    | right u =>
      have hu : u.depth < h := by simpa using hv
      exact hright u hu (ih hu)

/-- Taking the left child of an interior vertex (`v.depth < h`) increases depth by `1`. -/
@[simp] theorem depth_leftChild {h : ℕ} {v : PerfectBinaryTreeVertex h} (hv : v.depth < h) :
    (leftChild v).depth = v.depth + 1 :=
  depth_lt_rec (P := fun v ↦ (leftChild v).depth = v.depth + 1)
    (by simp) (fun u _ ih ↦ by simp [ih]) (fun u _ ih ↦ by simp [ih]) hv

/-- Taking the right child of an interior vertex (`v.depth < h`) increases depth by `1`. -/
@[simp] theorem depth_rightChild {h : ℕ} {v : PerfectBinaryTreeVertex h} (hv : v.depth < h) :
    (rightChild v).depth = v.depth + 1 :=
  depth_lt_rec (P := fun v ↦ (rightChild v).depth = v.depth + 1)
    (by simp) (fun u _ ih ↦ by simp [ih]) (fun u _ ih ↦ by simp [ih]) hv

/-- Taking `leftChild` of a depth-`(h - 1)` vertex in $BT_h$ produces a leaf of depth `h`. -/
theorem depth_leftChild_of_eq_sub_one {h : ℕ} {v : PerfectBinaryTreeVertex h}
    (hv : v.depth = h - 1) : (leftChild v).depth = h := by
  cases h with
  | zero =>
    have hv0 : v = .root := depth_eq_zero_iff.mp (by omega)
    subst hv0; simp
  | succ k =>
    have hlt : v.depth < k + 1 := by omega
    rw [depth_leftChild hlt]; omega

/-- Taking `rightChild` of a depth-`(h - 1)` vertex in $BT_h$ produces a leaf of depth `h`. -/
theorem depth_rightChild_of_eq_sub_one {h : ℕ} {v : PerfectBinaryTreeVertex h}
    (hv : v.depth = h - 1) : (rightChild v).depth = h := by
  cases h with
  | zero =>
    have hv0 : v = .root := depth_eq_zero_iff.mp (by omega)
    subst hv0; simp
  | succ k =>
    have hlt : v.depth < k + 1 := by omega
    rw [depth_rightChild hlt]; omega

private lemma leftChild_ne_root {h : ℕ} {v : PerfectBinaryTreeVertex h} (hv : v.depth < h) :
    leftChild v ≠ .root := fun hr ↦ by
  have hd := depth_leftChild hv; rw [hr] at hd; simp at hd

private lemma rightChild_ne_root {h : ℕ} {v : PerfectBinaryTreeVertex h} (hv : v.depth < h) :
    rightChild v ≠ .root := fun hr ↦ by
  have hd := depth_rightChild hv; rw [hr] at hd; simp at hd

/-- The parent of the left child of an interior vertex (`v.depth < h`) is `v`. -/
@[simp] theorem parent_leftChild {h : ℕ} {v : PerfectBinaryTreeVertex h} (hv : v.depth < h) :
    (leftChild v).parent = v :=
  depth_lt_rec (P := fun v ↦ (leftChild v).parent = v) (by simp)
    (fun u hu ih ↦ by rw [leftChild_left, parent_left_of_ne_root (leftChild_ne_root hu), ih])
    (fun u hu ih ↦ by rw [leftChild_right, parent_right_of_ne_root (leftChild_ne_root hu), ih])
    hv

/-- The parent of the right child of an interior vertex (`v.depth < h`) is `v`. -/
@[simp] theorem parent_rightChild {h : ℕ} {v : PerfectBinaryTreeVertex h} (hv : v.depth < h) :
    (rightChild v).parent = v :=
  depth_lt_rec (P := fun v ↦ (rightChild v).parent = v) (by simp)
    (fun u hu ih ↦ by rw [rightChild_left, parent_left_of_ne_root (rightChild_ne_root hu), ih])
    (fun u hu ih ↦ by rw [rightChild_right, parent_right_of_ne_root (rightChild_ne_root hu), ih])
    hv

/-- Every interior vertex (`v.depth < h`) is adjacent to its left child in `perfectBinaryTree h`. -/
@[simp] theorem adj_leftChild {h : ℕ} {v : PerfectBinaryTreeVertex h} (hv : v.depth < h) :
    (perfectBinaryTree h).Adj v (leftChild v) :=
  depth_lt_rec (P := fun v ↦ (perfectBinaryTree _).Adj v (leftChild v)) (by simp)
    (fun u _ ih ↦ by simpa using ih) (fun u _ ih ↦ by simpa using ih) hv

/-- Every interior vertex (`v.depth < h`) is adjacent to its right child in `perfectBinaryTree h`.
-/
@[simp] theorem adj_rightChild {h : ℕ} {v : PerfectBinaryTreeVertex h} (hv : v.depth < h) :
    (perfectBinaryTree h).Adj v (rightChild v) :=
  depth_lt_rec (P := fun v ↦ (perfectBinaryTree _).Adj v (rightChild v)) (by simp)
    (fun u _ ih ↦ by simpa using ih) (fun u _ ih ↦ by simpa using ih) hv

/-- The left and right children of an interior vertex (`v.depth < h`) are distinct. -/
@[simp] theorem leftChild_ne_rightChild {h : ℕ} {v : PerfectBinaryTreeVertex h}
    (hv : v.depth < h) : leftChild v ≠ rightChild v :=
  depth_lt_rec (P := fun v ↦ leftChild v ≠ rightChild v) (by simp)
    (fun u _ ih ↦ by simp [ih]) (fun u _ ih ↦ by simp [ih]) hv

/-- The right and left children of an interior vertex (`v.depth < h`) are distinct. -/
@[simp] theorem rightChild_ne_leftChild {h : ℕ} {v : PerfectBinaryTreeVertex h}
    (hv : v.depth < h) : rightChild v ≠ leftChild v :=
  (leftChild_ne_rightChild hv).symm

/-- The left child of an interior vertex (`v.depth < h`) is distinct from `v`. -/
@[simp] theorem leftChild_ne_self {h : ℕ} {v : PerfectBinaryTreeVertex h} (hv : v.depth < h) :
    leftChild v ≠ v :=
  (adj_leftChild hv).ne.symm

/-- The right child of an interior vertex (`v.depth < h`) is distinct from `v`. -/
@[simp] theorem rightChild_ne_self {h : ℕ} {v : PerfectBinaryTreeVertex h} (hv : v.depth < h) :
    rightChild v ≠ v :=
  (adj_rightChild hv).ne.symm

/-- No left child of an interior vertex equals the right child of any interior vertex. -/
theorem leftChild_ne_rightChild_of_lt {h : ℕ} {u v : PerfectBinaryTreeVertex h}
    (hu : u.depth < h) (hv : v.depth < h) : leftChild u ≠ rightChild v := by
  intro heq
  have hp : u = v := by simpa [hu, hv] using congrArg parent heq
  subst hp
  exact leftChild_ne_rightChild hu heq

/-- Every non-root vertex in $BT_h$ is the left or right child of its parent. -/
theorem eq_leftChild_or_rightChild_of_ne_root {h : ℕ} {x : PerfectBinaryTreeVertex h}
    (hx : x ≠ .root) : x = leftChild x.parent ∨ x = rightChild x.parent := by
  induction h with
  | zero => cases x; exact (hx rfl).elim
  | succ h ih =>
    cases x with
    | root => exact (hx rfl).elim
    | left u =>
      by_cases hu : u = .root
      · subst hu; simp
      · rw [parent_left_of_ne_root hu]
        rcases ih hu with hL | hR
        · exact Or.inl (by simp [← hL])
        · exact Or.inr (by simp [← hR])
    | right u =>
      by_cases hu : u = .root
      · subst hu; simp
      · rw [parent_right_of_ne_root hu]
        rcases ih hu with hL | hR
        · exact Or.inl (by simp [← hL])
        · exact Or.inr (by simp [← hR])

end PerfectBinaryTreeVertex

/-- For every `d ≤ r`, there are exactly `2 ^ d` vertices of depth `d` in $BT_r$. -/
theorem card_filter_depth_eq_perfectBinaryTreeVertex {r d : ℕ} (hd : d ≤ r) :
    (Finset.univ.filter fun v : PerfectBinaryTreeVertex r ↦ v.depth = d).card = 2 ^ d := by
  induction r generalizing d with
  | zero =>
    have hd0 : d = 0 := by omega
    subst hd0
    have huniv :
        (Finset.univ.filter fun v : PerfectBinaryTreeVertex 0 ↦ v.depth = 0) = Finset.univ := by
      ext v; cases v; simp
    rw [huniv, Finset.card_univ, card_perfectBinaryTreeVertex]
    rfl
  | succ r ih =>
    cases d with
    | zero =>
      have hroot : (Finset.univ.filter fun v : PerfectBinaryTreeVertex (r + 1) ↦ v.depth = 0) =
          {.root} := by
        ext v; simp
      rw [hroot, Finset.card_singleton, pow_zero]
    | succ d =>
      let L : Finset (PerfectBinaryTreeVertex (r + 1)) :=
        (Finset.univ.filter fun u : PerfectBinaryTreeVertex r ↦ u.depth = d).map
          (perfectBinaryTreeLeftEmb r).toEmbedding
      let R : Finset (PerfectBinaryTreeVertex (r + 1)) :=
        (Finset.univ.filter fun u : PerfectBinaryTreeVertex r ↦ u.depth = d).map
          (perfectBinaryTreeRightEmb r).toEmbedding
      have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun z hzL hzR ↦ by
        rw [Finset.mem_map] at hzL hzR
        obtain ⟨u, -, rfl⟩ := hzL
        obtain ⟨w, -, hw⟩ := hzR
        simp at hw
      have heq :
          (Finset.univ.filter fun v : PerfectBinaryTreeVertex (r + 1) ↦ v.depth = d + 1) =
            L.disjUnion R hdisj := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_disjUnion,
          Finset.mem_map, RelEmbedding.coe_toEmbedding, perfectBinaryTreeLeftEmb_apply,
          perfectBinaryTreeRightEmb_apply, L, R]
        cases v with
        | root => simp
        | left u =>
          constructor
          · intro hu; exact Or.inl ⟨u, by simpa using hu, rfl⟩
          · rintro (⟨w, hw, hw'⟩ | ⟨w, _, hw'⟩)
            · cases hw'; simpa using hw
            · cases hw'
        | right u =>
          constructor
          · intro hu; exact Or.inr ⟨u, by simpa using hu, rfl⟩
          · rintro (⟨w, _, hw'⟩ | ⟨w, hw, hw'⟩)
            · cases hw'
            · cases hw'; simpa using hw
      rw [heq, Finset.card_disjUnion, Finset.card_map, Finset.card_map, ih (by omega),
        pow_succ, mul_two]

/-- For `1 ≤ r`, a walk in `perfectBinaryTree r` is a maximal geodesic if and only if it is a
simple path between two distinct leaves of depth `r`. -/
theorem isMaximalGeodesic_perfectBinaryTree_iff {r : ℕ} (hr : 1 ≤ r)
    {u v : PerfectBinaryTreeVertex r} (p : (perfectBinaryTree r).Walk u v) :
    p.IsMaximalGeodesic ↔ p.IsPath ∧ u ≠ v ∧ u.depth = r ∧ v.depth = r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [IsTree.isMaximalGeodesic_iff (isTree_perfectBinaryTree (k + 1)) p,
    degree_perfectBinaryTree_eq_one_iff hr, degree_perfectBinaryTree_eq_one_iff hr]

end TreeAndPerfectBinaryTree

end PaperLib.SimpleGraph
