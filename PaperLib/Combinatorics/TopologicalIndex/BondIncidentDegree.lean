/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.DegreePair
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount
import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.TopologicalIndex.Operations
import PaperLib.Combinatorics.TopologicalIndex.Parametric

/-!
# Bond-Incident-Degree Indices, Single-Edge Insertion, and Extremal Trees

Theory (under standard Lean axioms) of degree-based bond-incident-degree (BID) indices on finite
simple graphs `G : SimpleGraph V`:
1. Single-edge insertion degree and `edgeDegreeSum` variation (`edgeDegreeSum_sup_edge_sub`).
2. Linear BID decomposition and path/cycle bounds (`bidLinearPhi`, Ali et al.).
3. Star characterizations and Deng et al. upper bound (`edgeDegreeSum_le_star_of_deng_condition`).
4. Concrete `Fin 4` witnesses on `pathGraph 4`, `cycleGraph 4`, and `starGraph (0 : Fin 4)`.

## Main declarations

- **Single-edge insertion**: `SimpleGraph.degree_sup_edge_left`,
  `SimpleGraph.degree_sup_edge_right`, `SimpleGraph.degree_sup_edge_of_ne`,
  `SimpleGraph.edgeDegreeSum_sup_edge_sub`.
- **Linear BID inequality**: `SimpleGraph.bidLinearPhi` (`_def`, `_one_two`, `_two_two`),
  `SimpleGraph.Connected.not_adj_degree_one_of_three_le_card`,
  `SimpleGraph.Connected.edgeDegreePairCount_one_one_eq_zero`,
  `SimpleGraph.Connected.edgeDegreeSum_eq_bidLinear_add_sum`, and
  `SimpleGraph.Connected.edgeDegreeSum_{ge,eq}_of_bidLinearPhi_pos`, `..._neg`.
- **Star & Deng et al.**:
  `SimpleGraph.Connected.nonempty_iso_starGraph_of_forall_adj_degree_one_max`,
  `SimpleGraph.nonempty_iso_starGraph_of_forall_adj_degree_one_card_sub_one`,
  `SimpleGraph.edgeDegreeSum_le_star_of_deng_condition`,
  `SimpleGraph.edgeDegreeSum_eq_star_of_deng_condition_iff`.

## References

* Abeer M. Albalahi, Shibsankar Das, Akbar Ali, Jayjit Barman, Amjad E. Hamza, *On the
  Hyperbolic Sombor Index and Its Counterpart*, arXiv:2510.24809 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Single-Edge Insertion -/

section EdgeInsertion

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Adjoining a non-edge `{u, v}` (`u ≠ v`) increases the degree of `u` by `1`. -/
theorem degree_sup_edge_left [DecidableEq V] {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (G ⊔ edge u v).degree u = G.degree u + 1 := by
  have hnb : (G ⊔ edge u v).neighborFinset u = insert v (G.neighborFinset u) := by
    ext x; rw [Finset.mem_insert, mem_neighborFinset, mem_neighborFinset, sup_adj, edge_adj]
    refine ⟨?_, ?_⟩
    · rintro (h | ⟨⟨⟨_, rfl⟩ | ⟨huv, _⟩, _⟩⟩); exacts [Or.inr h, Or.inl rfl, absurd huv hne]
    · rintro (rfl | h); exacts [Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩, Or.inl h]
  have hv : v ∉ G.neighborFinset u := by simpa [mem_neighborFinset] using hnadj
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem hv,
    card_neighborFinset_eq_degree]

/-- Adjoining a non-edge `{u, v}` (`u ≠ v`) increases the degree of `v` by `1`. -/
theorem degree_sup_edge_right [DecidableEq V] {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (G ⊔ edge u v).degree v = G.degree v + 1 := by
  have hnb : (G ⊔ edge u v).neighborFinset v = (G ⊔ edge v u).neighborFinset v := by
    ext y; simp only [mem_neighborFinset, sup_adj, edge_adj]; tauto
  rw [← card_neighborFinset_eq_degree, hnb, card_neighborFinset_eq_degree]
  exact G.degree_sup_edge_left hne.symm (fun h ↦ hnadj h.symm)

/-- Adjoining `edge u v` leaves the degree of every vertex `x ∉ {u, v}` unchanged. -/
theorem degree_sup_edge_of_ne [DecidableEq V] {u v x : V} (hxu : x ≠ u) (hxv : x ≠ v) :
    (G ⊔ edge u v).degree x = G.degree x := by
  have hnb : (G ⊔ edge u v).neighborFinset x = G.neighborFinset x := by
    ext y; rw [mem_neighborFinset, mem_neighborFinset, sup_adj, edge_adj]
    exact ⟨fun h ↦ h.elim id fun ⟨hxy, _⟩ ↦
      hxy.elim (fun ⟨hx, _⟩ ↦ absurd hx hxu) (fun ⟨hx, _⟩ ↦ absurd hx hxv), Or.inl⟩
  rw [← card_neighborFinset_eq_degree, hnb, card_neighborFinset_eq_degree]

private lemma sum_incidenceFinset_sub_graph {H : SimpleGraph V} [DecidableRel H.Adj]
    {u v : V} (hnadj : ¬ G.Adj u v) (hdu : H.degree u = G.degree u + 1)
    (hdne : ∀ x, x ≠ u → x ≠ v → H.degree x = G.degree x)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (∑ e ∈ G.incidenceFinset u,
      (Sym2.lift ⟨fun x y ↦ w (G.degree x) (G.degree y), fun _ _ ↦ hw _ _⟩ e -
        Sym2.lift ⟨fun x y ↦ w (H.degree x) (H.degree y), fun _ _ ↦ hw _ _⟩ e)) =
      ∑ u' ∈ G.neighborFinset u,
        (w (G.degree u) (G.degree u') - w (G.degree u + 1) (G.degree u')) := by
  refine (Finset.sum_bij (fun u' _ ↦ s(u, u')) ?_ ?_ ?_ ?_).symm
  · intro u' hu'; rw [mem_incidenceFinset]
    exact ⟨(G.mem_neighborFinset u u').mp hu', Sym2.mem_mk_left u u'⟩
  · intro a ha _ _ hab
    have hau : a ≠ u := (G.ne_of_adj ((G.mem_neighborFinset u a).mp ha)).symm
    rcases Sym2.eq_iff.mp hab with ⟨_, rfl⟩ | ⟨_, ha_eq⟩; exacts [rfl, absurd ha_eq hau]
  · intro e he; rw [mem_incidenceFinset] at he
    induction e using Sym2.ind with | _ x y =>
      rcases Sym2.mem_iff.mp he.2 with rfl | rfl
      · exact ⟨y, (G.mem_neighborFinset u y).mpr he.1, rfl⟩
      · exact ⟨x, (G.mem_neighborFinset u x).mpr he.1.symm, Sym2.eq_swap⟩
  · intro u' hu'; have hmem := (G.mem_neighborFinset u u').mp hu'
    simp only [Sym2.lift_mk]; rw [hdu, hdne u' (G.ne_of_adj hmem).symm fun h ↦ hnadj (h ▸ hmem)]

/-- Exact change in `SimpleGraph.edgeDegreeSum` upon inserting a non-edge `{u, v}` (`u ≠ v`). -/
theorem edgeDegreeSum_sup_edge_sub [DecidableEq V] {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeSum w hw - (G ⊔ edge u v).edgeDegreeSum w hw =
      (∑ u' ∈ G.neighborFinset u,
          (w (G.degree u) (G.degree u') - w (G.degree u + 1) (G.degree u'))) +
        (∑ v' ∈ G.neighborFinset v,
          (w (G.degree v) (G.degree v') - w (G.degree v + 1) (G.degree v'))) -
        w (G.degree u + 1) (G.degree v + 1) := by
  let f : Sym2 V → ℝ := Sym2.lift ⟨fun x y ↦ w (G.degree x) (G.degree y), fun _ _ ↦ hw _ _⟩
  let g : Sym2 V → ℝ :=
    Sym2.lift ⟨fun x y ↦ w ((G ⊔ edge u v).degree x) ((G ⊔ edge u v).degree y), fun _ _ ↦ hw _ _⟩
  have hmem : s(u, v) ∉ G.edgeFinset := by simpa [mem_edgeFinset] using hnadj
  have hedges : ∀ (inst : Fintype ↑(G ⊔ edge u v).edgeSet),
      @edgeFinset V (G ⊔ edge u v) inst = G.edgeFinset.cons s(u, v) hmem := by
    intro inst; ext e; induction e using Sym2.ind with | _ x y =>
      simp only [Finset.mem_cons, mem_edgeFinset, mem_edgeSet, sup_adj, adj_edge]
      refine ⟨fun h ↦ h.elim Or.inr (fun ⟨heq, _⟩ ↦ Or.inl heq.symm),
        fun h ↦ h.elim (fun heq ↦ Or.inr ⟨heq.symm, fun hxy ↦ hne ?_⟩) Or.inl⟩
      subst hxy; rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hsub_all : G.edgeDegreeSum w hw - (G ⊔ edge u v).edgeDegreeSum w hw =
      (∑ e ∈ G.edgeFinset, (f e - g e)) - g s(u, v) := by
    rw [edgeDegreeSum_def, edgeWeightSum_def, edgeDegreeSum_def, edgeWeightSum_def,
      hedges _, Finset.sum_cons]
    change (∑ e ∈ G.edgeFinset, f e) - (g s(u, v) + ∑ e ∈ G.edgeFinset, g e) = _
    rw [Finset.sum_sub_distrib]; ring
  have hdisj : Disjoint (G.incidenceFinset u) (G.incidenceFinset v) :=
    Finset.disjoint_left.mpr fun e hu hv ↦ by
      induction e using Sym2.ind with | _ x y =>
        rw [mem_incidenceFinset] at hu hv
        rcases Sym2.mem_iff.mp hu.2 with rfl | rfl <;> rcases Sym2.mem_iff.mp hv.2 with h1 | h2
        exacts [hne h1.symm, hnadj (h2 ▸ hu.1), hnadj (h1 ▸ hu.1.symm), hne h2.symm]
  have hzero : ∀ e ∈ G.edgeFinset, e ∉ G.incidenceFinset u ∪ G.incidenceFinset v →
      f e - g e = 0 := fun e he hnot ↦ by
    rw [Finset.mem_union, mem_incidenceFinset, mem_incidenceFinset, not_or] at hnot
    induction e using Sym2.ind with | _ x y =>
      have hadj : G.Adj x y := G.mem_edgeFinset.mp he
      have hxu : x ≠ u := fun h ↦ hnot.1 ⟨hadj, h ▸ Sym2.mem_mk_left x y⟩
      have hyu : y ≠ u := fun h ↦ hnot.1 ⟨hadj, h ▸ Sym2.mem_mk_right x y⟩
      have hxv : x ≠ v := fun h ↦ hnot.2 ⟨hadj, h ▸ Sym2.mem_mk_left x y⟩
      have hyv : y ≠ v := fun h ↦ hnot.2 ⟨hadj, h ▸ Sym2.mem_mk_right x y⟩
      simp only [f, g, Sym2.lift_mk]
      rw [G.degree_sup_edge_of_ne hxu hxv, G.degree_sup_edge_of_ne hyu hyv, sub_self]
  have hsplit : ∑ e ∈ G.edgeFinset, (f e - g e) =
      (∑ e ∈ G.incidenceFinset u, (f e - g e)) + ∑ e ∈ G.incidenceFinset v, (f e - g e) := by
    rw [← Finset.sum_subset (Finset.union_subset (G.incidenceFinset_subset u)
      (G.incidenceFinset_subset v)) hzero, Finset.sum_union hdisj]
  have hu_sum := G.sum_incidenceFinset_sub_graph hnadj (G.degree_sup_edge_left hne hnadj)
    (fun _ hx₁ hx₂ ↦ G.degree_sup_edge_of_ne hx₁ hx₂) w hw
  have hv_sum := G.sum_incidenceFinset_sub_graph (fun h ↦ hnadj h.symm)
    (G.degree_sup_edge_right hne hnadj) (fun _ hx₁ hx₂ ↦ G.degree_sup_edge_of_ne hx₂ hx₁) w hw
  have hg_uv : g s(u, v) = w (G.degree u + 1) (G.degree v + 1) := by
    simp only [g, Sym2.lift_mk]
    rw [G.degree_sup_edge_left hne hnadj, G.degree_sup_edge_right hne hnadj]
  rw [hsub_all, hsplit]; change (∑ e ∈ G.incidenceFinset u, (f e - g e)) +
    (∑ e ∈ G.incidenceFinset v, (f e - g e)) - g s(u, v) = _
  rw [hu_sum, hv_sum, hg_uv]

end EdgeInsertion

/-! ### 2. Ali et al. Linear BID Inequality -/

section LinearBID

private lemma eq_of_adj_of_degree_one {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {a b : V} (hab : G.Adj a b) (ha : G.degree a = 1) {c : V} (hac : G.Adj a c) : c = b := by
  classical
  have hsub : ({b} : Finset V) ⊆ G.neighborFinset a := fun x hx ↦ by
    rw [Finset.mem_singleton.mp hx, mem_neighborFinset]; exact hab
  have heq : ({b} : Finset V) = G.neighborFinset a :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, ha]; simp)
  exact Finset.mem_singleton.mp (heq ▸ (G.mem_neighborFinset a c).mpr hac)

/-- Residual degree-pair function `Φ(i, j)` of Ali et al. for linear BID inequalities:
`Φ(i, j) = w(i, j) + 2 w(1, 2) (ij - i - j) / (ij) + w(2, 2) (2i + 2j - 3ij) / (ij)`. -/
noncomputable def bidLinearPhi (w : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  w i j + 2 * w 1 2 * ((i * j : ℝ) - i - j) / ((i : ℝ) * j) +
    w 2 2 * (2 * i + 2 * j - 3 * (i * j : ℝ)) / ((i : ℝ) * j)

/-- Definitional unfolding of `SimpleGraph.bidLinearPhi`. -/
theorem bidLinearPhi_def (w : ℕ → ℕ → ℝ) (i j : ℕ) :
    bidLinearPhi w i j =
      w i j + 2 * w 1 2 * ((i * j : ℝ) - i - j) / ((i : ℝ) * j) +
        w 2 2 * (2 * i + 2 * j - 3 * (i * j : ℝ)) / ((i : ℝ) * j) := by
  unfold bidLinearPhi; rfl

/-- The linear residual weight `bidLinearPhi w` vanishes on `(1, 2)`. -/
@[simp]
theorem bidLinearPhi_one_two (w : ℕ → ℕ → ℝ) : bidLinearPhi w 1 2 = 0 := by
  rw [bidLinearPhi_def]; norm_num; ring

/-- The linear residual weight `bidLinearPhi w` vanishes on `(2, 2)`. -/
@[simp]
theorem bidLinearPhi_two_two (w : ℕ → ℕ → ℝ) : bidLinearPhi w 2 2 = 0 := by
  rw [bidLinearPhi_def]; norm_num; ring

/-- In a connected finite graph on at least three vertices, no two degree-`1` vertices can be
adjacent. -/
theorem Connected.not_adj_degree_one_of_three_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    {u v : V} (hadj : G.Adj u v) (hu : G.degree u = 1) : G.degree v ≠ 1 := by
  classical
  intro hv
  have hlt : #({u, v} : Finset V) < #(Finset.univ : Finset V) := by
    have := Finset.card_le_two (a := u) (b := v); rw [Finset.card_univ]; omega
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ ({u, v} : Set V) → b ∈ ({u, v} : Set V) := by
    intro a b p ha; induction p with
    | nil => exact ha
    | @cons a c b hac _ ih =>
      refine ih ?_; rcases ha with rfl | rfl
      · exact Or.inr (eq_of_adj_of_degree_one hadj hu hac)
      · exact Or.inl (eq_of_adj_of_degree_one hadj.symm hv hac)
  exact hw (by simpa using hwalk (hconn.preconnected u w).some (Or.inl rfl))

/-- A connected finite graph on at least three vertices has no `(1, 1)` edges:
`G.edgeDegreePairCount 1 1 = 0`. -/
theorem Connected.edgeDegreePairCount_one_one_eq_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 3 ≤ Fintype.card V) : G.edgeDegreePairCount 1 1 = 0 :=
  (G.edgeDegreePairCount_eq_zero_iff 1 1).mpr fun _ _ hadj ⟨hu, hv⟩ ↦
    hconn.not_adj_degree_one_of_three_le_card hn hadj hu hv

/-- Exact linear BID decomposition of `SimpleGraph.edgeDegreeSum` for a connected graph on at
least three vertices. -/
theorem Connected.edgeDegreeSum_eq_bidLinear_add_sum {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeSum w hw =
      2 * (w 1 2 - w 2 2) * (Fintype.card V : ℝ) +
        (3 * w 2 2 - 2 * w 1 2) * (#G.edgeFinset : ℝ) +
        ∑ i ∈ Finset.Icc 1 (Fintype.card V - 1),
          ∑ j ∈ Finset.Icc i (Fintype.card V - 1),
            (if (i, j) = (1, 1) ∨ (i, j) = (1, 2) ∨ (i, j) = (2, 2) then 0
            else (G.edgeDegreePairCount i j : ℝ) * bidLinearPhi w i j) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let B := Fintype.card V - 1
  have hB : G.maxDegree ≤ B :=
    G.maxDegree_le_of_forall_degree_le B fun v ↦ Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
  have hm11 := hconn.edgeDegreePairCount_one_one_eq_zero hn
  have hdrop : (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
      (if (i, j) = (1, 1) ∨ (i, j) = (1, 2) ∨ (i, j) = (2, 2) then 0
      else (G.edgeDegreePairCount i j : ℝ) * bidLinearPhi w i j)) =
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        (G.edgeDegreePairCount i j : ℝ) * bidLinearPhi w i j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      split_ifs with hij
      · rcases hij with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> simp [hm11]
      · rfl
  have hexpand : (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        (G.edgeDegreePairCount i j : ℝ) * bidLinearPhi w i j) =
      (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, (G.edgeDegreePairCount i j : ℝ) * w i j) -
      2 * (w 1 2 - w 2 2) * (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) * (G.edgeDegreePairCount i j : ℝ)) -
      (3 * w 2 2 - 2 * w 1 2) *
        (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B, (G.edgeDegreePairCount i j : ℝ)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hi).1; omega)
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by
      have := (Finset.mem_Icc.mp hi).1; have := (Finset.mem_Icc.mp hj).1; omega)
    rw [bidLinearPhi_def]; field_simp [hi0, hj0]; ring
  rw [hdrop, hexpand, ← G.edgeDegreeSum_eq_sum_edgeDegreePairCount hB w hw,
    G.sum_inv_add_inv_mul_edgeDegreePairCount_eq_card hconn hB]
  simp_rw [← Nat.cast_sum]
  rw [G.sum_edgeDegreePairCount_eq_card_edgeFinset hB]; ring

private lemma edgeDegreeCount_min_max_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    0 < PaperLib.SimpleGraph.edgeDegreeCount G (min (G.degree u) (G.degree v))
      (max (G.degree u) (G.degree v)) := by
  rw [PaperLib.SimpleGraph.edgeDegreeCount_pos_iff_exists_adj]
  rcases le_total (G.degree u) (G.degree v) with h | h
  exacts [⟨u, v, huv, by simp [h], by simp [h]⟩, ⟨v, u, huv.symm, by simp [h], by simp [h]⟩]

private lemma degree_pathGraph_le_two (n : ℕ) (i : Fin n) : (pathGraph n).degree i ≤ 2 := by
  rcases le_or_gt n 1 with hn | hn
  · rw [degree_pathGraph_of_le_one hn i]; omega
  · by_cases hi0 : i.val = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, degree_pathGraph_zero hn]; omega
    · by_cases hin : i.val + 1 = n
      · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega), degree_pathGraph_last hn]
        omega
      · rw [degree_pathGraph_of_interior (by omega) (by omega)]

private lemma degree_cycleGraph_le_two (n : ℕ) (v : Fin n) : (cycleGraph n).degree v ≤ 2 := by
  rcases le_or_gt n 2 with hn | hn
  · have hlt := (cycleGraph n).degree_lt_card_verts v; simp only [Fintype.card_fin] at hlt; omega
  · obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    subst hm; rw [cycleGraph_degree_three_le]

private lemma connected_edgeDegreeCount_eq_zero_iff_path_or_cycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    (∀ i ∈ Finset.Icc 1 (Fintype.card V - 1), ∀ j ∈ Finset.Icc i (Fintype.card V - 1),
      ¬ ((i, j) = (1, 1) ∨ (i, j) = (1, 2) ∨ (i, j) = (2, 2)) →
      PaperLib.SimpleGraph.edgeDegreeCount G i j = 0) ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) ∨
        Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  have hof_deg : ∀ {H : SimpleGraph (Fin (Fintype.card V))} [DecidableRel H.Adj],
      (∀ x, H.degree x ≤ 2) → Nonempty (G ≃g H) →
      ∀ i ∈ Finset.Icc 1 (Fintype.card V - 1), ∀ j ∈ Finset.Icc i (Fintype.card V - 1),
        ¬ ((i, j) = (1, 1) ∨ (i, j) = (1, 2) ∨ (i, j) = (2, 2)) →
        PaperLib.SimpleGraph.edgeDegreeCount G i j = 0 := by
    intro H _ hH ⟨e⟩ i hi j hj hnot
    have hmax : G.maxDegree ≤ 2 :=
      G.maxDegree_le_of_forall_degree_le 2 fun v ↦ (e.degree_eq v) ▸ hH (e v)
    have hi1 := (Finset.mem_Icc.mp hi).1; have hij := (Finset.mem_Icc.mp hj).1
    have hj3 : 3 ≤ j := by
      by_contra! hj2; apply hnot
      have : i = 1 ∧ j = 1 ∨ i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 2 := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    exact PaperLib.SimpleGraph.edgeDegreeCount_eq_zero_of_maxDegree_lt_right G i (by omega)
  refine ⟨fun hzero ↦ ?_, fun h ↦ h.elim (hof_deg (degree_pathGraph_le_two _))
    (hof_deg (degree_cycleGraph_le_two _))⟩
  have hdeg : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
    by_contra! hgt
    obtain ⟨u, hu⟩ := (G.degree_pos_iff_exists_adj v).mp (by omega)
    have hu1 := (G.degree_pos_iff_exists_adj u).mpr ⟨v, hu.symm⟩
    have := G.degree_lt_card_verts u; have := G.degree_lt_card_verts v
    have hmpos := edgeDegreeCount_min_max_pos hu.symm
    have hmnz := hzero (min (G.degree u) (G.degree v)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (max (G.degree u) (G.degree v)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (by rintro (h | h | h) <;> obtain ⟨_, hj⟩ := Prod.mk.inj h <;> omega)
    omega
  rcases hconn.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg with hp | ⟨_, hc⟩
  exacts [Or.inl hp, Or.inr hc]

private lemma sum_bidLinear_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℕ → ℕ → ℝ)
    (hpos : ∀ i j, 1 ≤ i → i ≤ j → j ≤ Fintype.card V - 1 →
      (i, j) ≠ (1, 1) → (i, j) ≠ (1, 2) → (i, j) ≠ (2, 2) → 0 < c i j) :
    ∀ i ∈ Finset.Icc 1 (Fintype.card V - 1), ∀ j ∈ Finset.Icc i (Fintype.card V - 1),
      0 ≤ (if (i, j) = (1, 1) ∨ (i, j) = (1, 2) ∨ (i, j) = (2, 2) then 0
        else (PaperLib.SimpleGraph.edgeDegreeCount G i j : ℝ) * c i j) := fun i hi j hj ↦ by
  split_ifs with hij
  · exact le_rfl
  · push Not at hij
    exact mul_nonneg (Nat.cast_nonneg _) (hpos i j (Finset.mem_Icc.mp hi).1
      (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 hij.1 hij.2.1 hij.2.2).le

private lemma sum_bidLinear_eq_zero_iff_of_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (c : ℕ → ℕ → ℝ)
    (hpos : ∀ i j, 1 ≤ i → i ≤ j → j ≤ Fintype.card V - 1 →
      (i, j) ≠ (1, 1) → (i, j) ≠ (1, 2) → (i, j) ≠ (2, 2) → 0 < c i j) :
    (∑ i ∈ Finset.Icc 1 (Fintype.card V - 1), ∑ j ∈ Finset.Icc i (Fintype.card V - 1),
        (if (i, j) = (1, 1) ∨ (i, j) = (1, 2) ∨ (i, j) = (2, 2) then 0
        else (PaperLib.SimpleGraph.edgeDegreeCount G i j : ℝ) * c i j)) = 0 ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) ∨
        Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  have hnn := sum_bidLinear_nonneg G c hpos
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ Finset.sum_nonneg (hnn i hi),
    ← connected_edgeDegreeCount_eq_zero_iff_path_or_cycle hconn]
  refine ⟨fun hsum i hi j hj hnot ↦ ?_, fun hzero i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_⟩
  · have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (hnn i hi)).mp (hsum i hi) j hj
    simp only [hnot, ↓reduceIte, mul_eq_zero, Nat.cast_eq_zero] at hj0; push Not at hnot
    exact hj0.resolve_right (hpos i j (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1
      (Finset.mem_Icc.mp hj).2 hnot.1 hnot.2.1 hnot.2.2).ne'
  · split_ifs with hij; exacts [rfl, by rw [hzero i hi j hj hij, Nat.cast_zero, zero_mul]]

/-- Ali et al. linear BID lower bound when `0 < bidLinearPhi w i j` off
`{(1, 1), (1, 2), (2, 2)}`. -/
theorem Connected.edgeDegreeSum_ge_of_bidLinearPhi_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x)
    (hpos : ∀ i j, 1 ≤ i → i ≤ j → j ≤ Fintype.card V - 1 →
      (i, j) ≠ (1, 1) → (i, j) ≠ (1, 2) → (i, j) ≠ (2, 2) → 0 < bidLinearPhi w i j) :
    2 * (w 1 2 - w 2 2) * (Fintype.card V : ℝ) +
        (3 * w 2 2 - 2 * w 1 2) * (#G.edgeFinset : ℝ) ≤ G.edgeDegreeSum w hw := by
  rw [hconn.edgeDegreeSum_eq_bidLinear_add_sum hn w hw]
  simp_rw [G.edgeDegreePairCount_eq_edgeDegreeCount]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i hi ↦
    Finset.sum_nonneg fun j hj ↦ sum_bidLinear_nonneg G (bidLinearPhi w) hpos i hi j hj)

/-- Path-or-cycle equality characterization for
`Connected.edgeDegreeSum_ge_of_bidLinearPhi_pos`. -/
theorem Connected.edgeDegreeSum_eq_of_bidLinearPhi_pos_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x)
    (hpos : ∀ i j, 1 ≤ i → i ≤ j → j ≤ Fintype.card V - 1 →
      (i, j) ≠ (1, 1) → (i, j) ≠ (1, 2) → (i, j) ≠ (2, 2) → 0 < bidLinearPhi w i j) :
    G.edgeDegreeSum w hw =
        2 * (w 1 2 - w 2 2) * (Fintype.card V : ℝ) +
          (3 * w 2 2 - 2 * w 1 2) * (#G.edgeFinset : ℝ) ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) ∨
        Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  rw [hconn.edgeDegreeSum_eq_bidLinear_add_sum hn w hw, add_eq_left]
  simp_rw [G.edgeDegreePairCount_eq_edgeDegreeCount]
  exact sum_bidLinear_eq_zero_iff_of_pos hconn (bidLinearPhi w) hpos

private lemma bidLinearPhi_neg_weight (w : ℕ → ℕ → ℝ) (i j : ℕ) :
    bidLinearPhi (fun a b ↦ -w a b) i j = -bidLinearPhi w i j := by
  rw [bidLinearPhi_def, bidLinearPhi_def]; ring

private lemma edgeDegreeSum_neg_weight {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeSum (fun a b ↦ -w a b) (fun a b ↦ congrArg Neg.neg (hw a b)) =
      -G.edgeDegreeSum w hw := by
  simp only [edgeDegreeSum_def, edgeWeightSum_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind; simp

/-- Ali et al. linear BID upper bound when `bidLinearPhi w i j < 0` off
`{(1, 1), (1, 2), (2, 2)}`. -/
theorem Connected.edgeDegreeSum_le_of_bidLinearPhi_neg {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x)
    (hneg : ∀ i j, 1 ≤ i → i ≤ j → j ≤ Fintype.card V - 1 →
      (i, j) ≠ (1, 1) → (i, j) ≠ (1, 2) → (i, j) ≠ (2, 2) → bidLinearPhi w i j < 0) :
    G.edgeDegreeSum w hw ≤
      2 * (w 1 2 - w 2 2) * (Fintype.card V : ℝ) +
        (3 * w 2 2 - 2 * w 1 2) * (#G.edgeFinset : ℝ) := by
  have hpos := hconn.edgeDegreeSum_ge_of_bidLinearPhi_pos hn (fun a b ↦ -w a b)
    (fun a b ↦ congrArg Neg.neg (hw a b)) fun i j hi hij hj h11 h12 h22 ↦ by
      rw [bidLinearPhi_neg_weight]; exact neg_pos.mpr (hneg i j hi hij hj h11 h12 h22)
  rw [edgeDegreeSum_neg_weight G w hw] at hpos; linarith

/-- Path-or-cycle equality characterization for
`Connected.edgeDegreeSum_le_of_bidLinearPhi_neg`. -/
theorem Connected.edgeDegreeSum_eq_of_bidLinearPhi_neg_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x)
    (hneg : ∀ i j, 1 ≤ i → i ≤ j → j ≤ Fintype.card V - 1 →
      (i, j) ≠ (1, 1) → (i, j) ≠ (1, 2) → (i, j) ≠ (2, 2) → bidLinearPhi w i j < 0) :
    G.edgeDegreeSum w hw =
        2 * (w 1 2 - w 2 2) * (Fintype.card V : ℝ) +
          (3 * w 2 2 - 2 * w 1 2) * (#G.edgeFinset : ℝ) ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) ∨
        Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  have hiff := hconn.edgeDegreeSum_eq_of_bidLinearPhi_pos_iff hn (fun a b ↦ -w a b)
    (fun a b ↦ congrArg Neg.neg (hw a b)) fun i j hi hij hj h11 h12 h22 ↦ by
      rw [bidLinearPhi_neg_weight]; exact neg_pos.mpr (hneg i j hi hij hj h11 h12 h22)
  rw [edgeDegreeSum_neg_weight G w hw] at hiff
  exact ⟨fun h ↦ hiff.mp (by linarith), fun h ↦ by linarith [hiff.mpr h]⟩

end LinearBID

/-! ### 3. Star Characterization and Deng et al. Theorem -/

section StarAndDeng

private lemma starGraph_iso_fin_zero {V : Type*} [Fintype V] (r : V) {n : ℕ}
    (hn : 0 < n) (hcard : Fintype.card V = n) :
    Nonempty (starGraph r ≃g starGraph (⟨0, hn⟩ : Fin n)) := by
  let e0 : V ≃ Fin n := (Fintype.equivFin V).trans (Fin.castOrderIso hcard).toEquiv
  let e : V ≃ Fin n := e0.trans (Equiv.swap ⟨0, hn⟩ (e0 r))
  have her : e r = ⟨0, hn⟩ := Equiv.swap_apply_right _ _
  refine ⟨{ toEquiv := e, map_rel_iff' := @fun a b ↦ ?_ }⟩
  simp only [starGraph_adj, ne_eq, e.apply_eq_iff_eq]
  rw [← her, e.apply_eq_iff_eq, e.apply_eq_iff_eq]

private lemma eq_starGraph_of_forall_ne_adj_degree_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (r : V) (h : ∀ w : V, w ≠ r → G.Adj r w ∧ G.degree w = 1) :
    G = starGraph r := by
  ext a b; rw [starGraph_adj]
  refine ⟨fun hab ↦ ⟨G.ne_of_adj hab, ?_⟩, fun ⟨hne, hor⟩ ↦ ?_⟩
  · by_cases har : a = r
    exacts [Or.inl har, Or.inr (eq_of_adj_of_degree_one (h a har).1.symm (h a har).2 hab)]
  · rcases hor with rfl | rfl; exacts [(h b hne.symm).1, (h a hne).1.symm]

/-- A connected finite graph with at least one edge in which every edge joins a leaf (degree `1`)
to a vertex of maximum degree `G.maxDegree` is isomorphic to a star graph
`starGraph (0 : Fin (#G.edgeFinset + 1))`. -/
theorem Connected.nonempty_iso_starGraph_of_forall_adj_degree_one_max {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty)
    (hadj : ∀ u v, G.Adj u v → (G.degree u = 1 ∧ G.degree v = G.maxDegree) ∨
      (G.degree u = G.maxDegree ∧ G.degree v = 1)) :
    Nonempty (G ≃g starGraph (0 : Fin (#G.edgeFinset + 1))) := by
  classical
  have hneV : Nonempty V := by
    obtain ⟨e, _⟩ := hne; induction e using Sym2.ind with | _ u _ => exact ⟨u⟩
  obtain ⟨r, _⟩ := G.exists_maximal_degree_vertex
  have hmax_pos : 1 ≤ G.maxDegree := by
    obtain ⟨e, he⟩ := hne; induction e using Sym2.ind with | _ u v =>
      exact lt_of_lt_of_le ((G.degree_pos_iff_exists_adj u).mpr ⟨v, G.mem_edgeFinset.mp he⟩)
        (G.degree_le_maxDegree u)
  have hadj_deg1 : ∀ {x : V}, G.Adj r x → G.degree x = 1 := fun {x} hrx ↦ by
    rcases eq_or_lt_of_le hmax_pos with h1 | h2
    · exact le_antisymm ((G.degree_le_maxDegree x).trans_eq h1.symm)
        ((G.degree_pos_iff_exists_adj x).mpr ⟨r, hrx.symm⟩)
    · rcases hadj r x hrx with ⟨h1, _⟩ | ⟨_, h1⟩ <;> [omega; exact h1]
  have hall : ∀ w : V, w ≠ r → G.Adj r w ∧ G.degree w = 1 := fun w hwr ↦ by
    have hreach : w ∈ insert r (G.neighborSet r) := by
      obtain ⟨p⟩ := hconn.preconnected r w
      suffices ∀ {x y : V} (q : G.Walk x y), x ∈ insert r (G.neighborSet r) →
          y ∈ insert r (G.neighborSet r) from this p (Or.inl rfl)
      intro x y q hx; induction q with
      | nil => exact hx
      | @cons x z y hxz _ ih =>
        refine ih (hx.elim (fun h ↦ Or.inr (h ▸ hxz))
          (fun hx ↦ Or.inl (eq_of_adj_of_degree_one hx.symm (hadj_deg1 hx) hxz)))
    exact ⟨hreach.resolve_left hwr, hadj_deg1 (hreach.resolve_left hwr)⟩
  have hGstar := eq_starGraph_of_forall_ne_adj_degree_one r hall
  have hcardE : #G.edgeFinset = Fintype.card V - 1 := by
    have hE : G.edgeFinset = (starGraph r).edgeFinset := by ext e; simp [mem_edgeFinset, hGstar]
    rw [congrArg Finset.card hE, card_edgeFinset_starGraph r]
  have hcardV : Fintype.card V = #G.edgeFinset + 1 := by
    have := Finset.card_pos.mpr hne; omega
  have h0 : (⟨0, Nat.succ_pos _⟩ : Fin (#G.edgeFinset + 1)) = 0 := Fin.ext rfl
  have hiso : G ≃g starGraph r :=
    { toEquiv := Equiv.refl V, map_rel_iff' := @fun a b ↦ by rw [hGstar]; rfl }
  obtain ⟨e⟩ := starGraph_iso_fin_zero r (Nat.succ_pos #G.edgeFinset) hcardV
  exact ⟨hiso.trans (h0 ▸ e)⟩

/-- Any graph on `n ≥ 3` vertices without isolated vertices whose every edge joins a leaf
(degree `1`) to a universal vertex (degree `n - 1`) is isomorphic to `starGraph ⟨0, _⟩`. -/
theorem nonempty_iso_starGraph_of_forall_adj_degree_one_card_sub_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hdeg : ∀ v, 1 ≤ G.degree v)
    (hadj : ∀ u v, G.Adj u v → (G.degree u = 1 ∧ G.degree v = Fintype.card V - 1) ∨
      (G.degree u = Fintype.card V - 1 ∧ G.degree v = 1)) :
    Nonempty (G ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))) := by
  classical
  obtain ⟨u₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  obtain ⟨v₀, huv₀⟩ := (G.degree_pos_iff_exists_adj u₀).mp (hdeg u₀)
  obtain ⟨r, hr⟩ : ∃ r : V, G.degree r = Fintype.card V - 1 := by
    rcases hadj u₀ v₀ huv₀ with ⟨_, hv⟩ | ⟨hu, _⟩ <;> [exact ⟨v₀, hv⟩; exact ⟨u₀, hu⟩]
  have hnb : G.neighborFinset r = Finset.univ.erase r := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_erase.mpr
      ⟨(G.ne_of_adj ((G.mem_neighborFinset r x).mp hx)).symm, Finset.mem_univ x⟩) ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
      card_neighborFinset_eq_degree, hr]
  have hall : ∀ w : V, w ≠ r → G.Adj r w ∧ G.degree w = 1 := fun w hwr ↦ by
    have hw_adj : G.Adj r w :=
      (G.mem_neighborFinset r w).mp (hnb ▸ Finset.mem_erase.mpr ⟨hwr, Finset.mem_univ w⟩)
    refine ⟨hw_adj, ?_⟩; rcases hadj r w hw_adj with ⟨h1, _⟩ | ⟨_, h1⟩ <;> [omega; exact h1]
  have hGstar := eq_starGraph_of_forall_ne_adj_degree_one r hall
  have hiso : G ≃g starGraph r :=
    { toEquiv := Equiv.refl V, map_rel_iff' := @fun a b ↦ by rw [hGstar]; rfl }
  obtain ⟨e⟩ := starGraph_iso_fin_zero r (by omega) rfl
  exact ⟨hiso.trans e⟩

private lemma sum_deng_bound_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) (hdeg : ∀ v, 1 ≤ G.degree v) (c : ℝ) :
    (∑ i ∈ Finset.Icc 1 (Fintype.card V - 1), ∑ j ∈ Finset.Icc i (Fintype.card V - 1),
      (PaperLib.SimpleGraph.edgeDegreeCount G i j : ℝ) *
        (((Fintype.card V - 1 : ℝ) / (Fintype.card V : ℝ)) *
          ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) * c)) =
      ((Fintype.card V - 1 : ℕ) : ℝ) * c := by
  let B := Fintype.card V - 1
  have hB : G.maxDegree ≤ B :=
    G.maxDegree_le_of_forall_degree_le B fun v ↦ Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
  have hdeg0 : G.degreeCount 0 = 0 := by
    rw [degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ h; have := hdeg v; omega
  have hrange : Finset.range (B + 1) = insert 0 (Finset.Icc 1 B) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hsum := G.sum_degreeCount_eq_card hB
  rw [hrange, Finset.sum_insert (by simp), hdeg0, zero_add] at hsum
  have hrecip : ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
      ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) *
        (PaperLib.SimpleGraph.edgeDegreeCount G i j : ℝ) =
      (Fintype.card V : ℝ) := by
    rw [G.sum_reciprocal_edgeDegreeCount_eq_sum_degreeCount hB, ← Nat.cast_sum, hsum]
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcastB : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  have hpull : (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
      (PaperLib.SimpleGraph.edgeDegreeCount G i j : ℝ) *
        (((Fintype.card V - 1 : ℝ) / (Fintype.card V : ℝ)) *
          ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) * c)) =
      (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) * c) *
        (∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
          ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) *
            (PaperLib.SimpleGraph.edgeDegreeCount G i j : ℝ)) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl
      fun _ _ ↦ by ring
  rw [hpull, hrecip, ← hcastB]; field_simp [hn0]

private lemma deng_weight_le_bound {n : ℕ} (hn : 3 ≤ n) (w : ℕ → ℕ → ℝ)
    (hdeng : ∀ i j, 1 ≤ i → i ≤ j → j ≤ n - 1 → ¬ (i = 1 ∧ j = n - 1) →
      w i j < ((n - 1 : ℝ) / (n : ℝ)) * ((1 : ℝ) / i + (1 : ℝ) / j) * w 1 (n - 1))
    {i j : ℕ} (hi : i ∈ Finset.Icc 1 (n - 1)) (hj : j ∈ Finset.Icc i (n - 1)) :
    w i j ≤ ((n - 1 : ℝ) / (n : ℝ)) * ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) * w 1 (n - 1) := by
  by_cases hij : i = 1 ∧ j = n - 1
  · rcases hij with ⟨rfl, rfl⟩
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have h1 : (n : ℝ) - 1 ≠ 0 := hcast ▸ Nat.cast_ne_zero.mpr (by omega : n - 1 ≠ 0)
    rw [Nat.cast_one, hcast]; field_simp [hn0, h1]; exact le_of_eq (by ring)
  · exact (hdeng i j (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1
      (Finset.mem_Icc.mp hj).2 hij).le

/-- **Deng et al. (2015) star upper bound**: on any finite simple graph on `n ≥ 3` vertices
without isolated vertices, if `w` satisfies
`w i j < ((n - 1) / n) * (1 / i + 1 / j) * w 1 (n - 1)` for every `1 ≤ i ≤ j ≤ n - 1` other than
`(1, n - 1)`, then `G.edgeDegreeSum w hw ≤ (n - 1) * w 1 (n - 1)`. -/
theorem edgeDegreeSum_le_star_of_deng_condition {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) (hdeg : ∀ v, 1 ≤ G.degree v)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x)
    (hdeng : ∀ i j, 1 ≤ i → i ≤ j → j ≤ Fintype.card V - 1 → ¬ (i = 1 ∧ j = Fintype.card V - 1) →
      w i j < ((Fintype.card V - 1 : ℝ) / (Fintype.card V : ℝ)) *
        ((1 : ℝ) / i + (1 : ℝ) / j) * w 1 (Fintype.card V - 1)) :
    G.edgeDegreeSum w hw ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * w 1 (Fintype.card V - 1) := by
  have hB : G.maxDegree ≤ Fintype.card V - 1 :=
    G.maxDegree_le_of_forall_degree_le _ fun v ↦ Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
  rw [PaperLib.SimpleGraph.edgeDegreeSum_eq_sum_Icc_edgeDegreeCount G hB w hw,
    ← sum_deng_bound_eq hn hdeg (w 1 (Fintype.card V - 1))]
  exact Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
    mul_le_mul_of_nonneg_left (deng_weight_le_bound hn w hdeng hi hj) (Nat.cast_nonneg _)

/-- Star equality characterization in Deng et al.'s theorem: under `hdeng`, equality holds if
and only if `G` is isomorphic to `starGraph (⟨0, _⟩ : Fin (Fintype.card V))`. -/
theorem edgeDegreeSum_eq_star_of_deng_condition_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) (hdeg : ∀ v, 1 ≤ G.degree v)
    (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x)
    (hdeng : ∀ i j, 1 ≤ i → i ≤ j → j ≤ Fintype.card V - 1 → ¬ (i = 1 ∧ j = Fintype.card V - 1) →
      w i j < ((Fintype.card V - 1 : ℝ) / (Fintype.card V : ℝ)) *
        ((1 : ℝ) / i + (1 : ℝ) / j) * w 1 (Fintype.card V - 1)) :
    G.edgeDegreeSum w hw = ((Fintype.card V - 1 : ℕ) : ℝ) * w 1 (Fintype.card V - 1) ↔
      Nonempty (G ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have hB : G.maxDegree ≤ Fintype.card V - 1 :=
      G.maxDegree_le_of_forall_degree_le _ fun v ↦ Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
    let f : ℕ → ℕ → ℝ := fun i j ↦ ((Fintype.card V - 1 : ℝ) / (Fintype.card V : ℝ)) *
      ((1 : ℝ) / (i : ℝ) + (1 : ℝ) / (j : ℝ)) * w 1 (Fintype.card V - 1)
    have hdiff : (∑ i ∈ Finset.Icc 1 (Fintype.card V - 1),
        ∑ j ∈ Finset.Icc i (Fintype.card V - 1),
          (PaperLib.SimpleGraph.edgeDegreeCount G i j : ℝ) * (f i j - w i j)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [sum_deng_bound_eq hn hdeg (w 1 (Fintype.card V - 1)),
        ← PaperLib.SimpleGraph.edgeDegreeSum_eq_sum_Icc_edgeDegreeCount G hB w hw, heq, sub_self]
    have hnn : ∀ i ∈ Finset.Icc 1 (Fintype.card V - 1), ∀ j ∈ Finset.Icc i (Fintype.card V - 1),
        0 ≤ (PaperLib.SimpleGraph.edgeDegreeCount G i j : ℝ) * (f i j - w i j) :=
      fun i hi j hj ↦
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (deng_weight_le_bound hn w hdeng hi hj))
    have hzero : ∀ i ∈ Finset.Icc 1 (Fintype.card V - 1), ∀ j ∈ Finset.Icc i (Fintype.card V - 1),
        (PaperLib.SimpleGraph.edgeDegreeCount G i j : ℝ) * (f i j - w i j) = 0 :=
      fun i hi j hj ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j' hj' ↦ hnn i hi j' hj').mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun i' hi' ↦
            Finset.sum_nonneg fun j' hj' ↦ hnn i' hi' j' hj').mp hdiff i hi) j hj
    refine nonempty_iso_starGraph_of_forall_adj_degree_one_card_sub_one hn hdeg fun u v huv ↦ ?_
    have hu1 := hdeg u; have hv1 := hdeg v
    have huB := Nat.le_sub_one_of_lt (G.degree_lt_card_verts u)
    have hvB := Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
    let i := min (G.degree u) (G.degree v); let j := max (G.degree u) (G.degree v)
    have hmpos : 0 < PaperLib.SimpleGraph.edgeDegreeCount G i j := edgeDegreeCount_min_max_pos huv
    have hij_eq : i = 1 ∧ j = Fintype.card V - 1 := by
      by_contra hnot
      have hz := hzero i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hpos_diff := sub_pos.mpr (hdeng i j (by omega) (by omega) (by omega) hnot)
      simp only [mul_eq_zero, Nat.cast_eq_zero] at hz
      rcases hz with hm0 | hdiff0 <;> [omega; exact hpos_diff.ne' hdiff0]
    rcases le_total (G.degree u) (G.degree v) with h | h
    · exact Or.inl ⟨(min_eq_left h).symm.trans hij_eq.1, (max_eq_right h).symm.trans hij_eq.2⟩
    · exact Or.inr ⟨(max_eq_left h).symm.trans hij_eq.2, (min_eq_right h).symm.trans hij_eq.1⟩
  · rw [e.edgeDegreeSum_eq w hw, edgeDegreeSum_starGraph, Fintype.card_fin, hw]

end StarAndDeng

/-! ### 4. Concrete `Fin 4` Witnesses -/

section Witnesses

private lemma edgeDegreeSum_cycleGraph_four (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    (cycleGraph 4).edgeDegreeSum w hw = 4 * w 2 2 := by
  have hc : (cycleGraph 4).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le (n := 1)
  rw [hc.edgeDegreeSum_eq, card_edgeFinset_cycleGraph (by decide)]; norm_num

/-- Single-edge insertion witness on `pathGraph 4`: adjoining `{0, 3}` changes the first Zagreb
weight sum by `-6` (from `10` on `P₄` to `16` on `C₄`). -/
theorem edgeDegreeSum_pathGraph_four_sup_edge_zero_three :
    let w : ℕ → ℕ → ℝ := fun x y ↦ (x : ℝ) + (y : ℝ)
    let hw : ∀ x y, w x y = w y x := fun _ _ ↦ add_comm _ _
    (pathGraph 4).edgeDegreeSum w hw -
        ((pathGraph 4) ⊔ edge (0 : Fin 4) 3).edgeDegreeSum w hw = -6 ∧
      (pathGraph 4).edgeDegreeSum w hw = 10 := by
  dsimp only
  have hsub := (pathGraph 4).edgeDegreeSum_sup_edge_sub (u := (0 : Fin 4)) (v := 3)
    (by decide) (by decide) (fun x y ↦ (x : ℝ) + (y : ℝ)) (fun _ _ ↦ add_comm _ _)
  have hnb0 : (pathGraph 4).neighborFinset 0 = {1} := by decide
  have hnb3 : (pathGraph 4).neighborFinset 3 = {2} := by decide
  have hdeg : (pathGraph 4).degree 0 = 1 ∧ (pathGraph 4).degree 1 = 2 ∧
      (pathGraph 4).degree 2 = 2 ∧ (pathGraph 4).degree 3 = 1 := by decide
  rw [hnb0, hnb3] at hsub
  simp only [Finset.sum_singleton, hdeg.1, hdeg.2.1, hdeg.2.2.1, hdeg.2.2.2] at hsub
  norm_num at hsub
  exact ⟨hsub, by rw [edgeDegreeSum_pathGraph_of_three_le (by decide)]; norm_num⟩

/-- Concrete Ali et al. lower-bound witness on `Fin 4` for `w(i, j) = ij`:
`pathGraph 4` (`8`) and `cycleGraph 4` (`16`) attain equality, whereas `starGraph 0` gives `9`. -/
theorem bidLinearPhi_pos_witness_fin_four :
    let w : ℕ → ℕ → ℝ := fun x y ↦ (x : ℝ) * (y : ℝ)
    let hw : ∀ x y, w x y = w y x := fun _ _ ↦ mul_comm _ _
    (∀ i j, 1 ≤ i → i ≤ j → j ≤ 3 →
      (i, j) ≠ (1, 1) → (i, j) ≠ (1, 2) → (i, j) ≠ (2, 2) → 0 < bidLinearPhi w i j) ∧
      (pathGraph 4).edgeDegreeSum w hw = 8 ∧ (cycleGraph 4).edgeDegreeSum w hw = 16 ∧
      8 < (starGraph (0 : Fin 4)).edgeDegreeSum w hw := by
  dsimp only; refine ⟨fun i j hi hij hj h11 h12 h22 ↦ ?_, ?_, ?_, ?_⟩
  · have hi3 : i ≤ 3 := hij.trans hj
    interval_cases i <;> interval_cases j <;> simp_all [bidLinearPhi_def] <;> norm_num
  · rw [edgeDegreeSum_pathGraph_of_three_le (by decide)]; norm_num
  · rw [edgeDegreeSum_cycleGraph_four]; norm_num
  · rw [edgeDegreeSum_starGraph]; norm_num

/-- Concrete Ali et al. upper-bound witness on `Fin 4` for `w(i, j) = (i + j)⁻¹`:
`pathGraph 4` (`11 / 12`) and `cycleGraph 4` (`1`) attain equality, whereas `starGraph 0` gives
`3 / 4 < 11 / 12`. -/
theorem bidLinearPhi_neg_witness_fin_four :
    let w : ℕ → ℕ → ℝ := fun x y ↦ ((x : ℝ) + (y : ℝ))⁻¹
    let hw : ∀ x y, w x y = w y x := fun x y ↦ congrArg Inv.inv (add_comm (x : ℝ) y)
    (∀ i j, 1 ≤ i → i ≤ j → j ≤ 3 →
      (i, j) ≠ (1, 1) → (i, j) ≠ (1, 2) → (i, j) ≠ (2, 2) → bidLinearPhi w i j < 0) ∧
      (pathGraph 4).edgeDegreeSum w hw = 11 / 12 ∧ (cycleGraph 4).edgeDegreeSum w hw = 1 ∧
      (starGraph (0 : Fin 4)).edgeDegreeSum w hw < 11 / 12 := by
  dsimp only; refine ⟨fun i j hi hij hj h11 h12 h22 ↦ ?_, ?_, ?_, ?_⟩
  · have hi3 : i ≤ 3 := hij.trans hj
    interval_cases i <;> interval_cases j <;> simp_all [bidLinearPhi_def] <;> norm_num
  · rw [edgeDegreeSum_pathGraph_of_three_le (by decide)]; norm_num
  · rw [edgeDegreeSum_cycleGraph_four]; norm_num
  · rw [edgeDegreeSum_starGraph]; norm_num

/-- Concrete Deng et al. witness on `Fin 4` for `w(i, j) = (i - j)^2 + 1`:
`starGraph (0 : Fin 4)` attains `15`, whereas `pathGraph 4` (`5`) and `cycleGraph 4` (`4`) are
strictly smaller. -/
theorem deng_star_witness_fin_four :
    let w : ℕ → ℕ → ℝ := fun x y ↦ ((x : ℝ) - (y : ℝ)) ^ 2 + 1
    let hw : ∀ x y, w x y = w y x := fun _ _ ↦ by ring
    (∀ i j, 1 ≤ i → i ≤ j → j ≤ 3 → ¬ (i = 1 ∧ j = 3) →
      w i j < ((4 - 1 : ℝ) / (4 : ℝ)) * ((1 : ℝ) / i + (1 : ℝ) / j) * w 1 3) ∧
      (starGraph (0 : Fin 4)).edgeDegreeSum w hw = 15 ∧
      (pathGraph 4).edgeDegreeSum w hw < 15 ∧ (cycleGraph 4).edgeDegreeSum w hw < 15 := by
  dsimp only; refine ⟨fun i j hi hij hj hnot ↦ ?_, ?_, ?_, ?_⟩
  · have hi3 : i ≤ 3 := hij.trans hj
    interval_cases i <;> interval_cases j <;> simp_all <;> norm_num
  · rw [edgeDegreeSum_starGraph]; norm_num
  · rw [edgeDegreeSum_pathGraph_of_three_le (by decide)]; norm_num
  · rw [edgeDegreeSum_cycleGraph_four]; norm_num

end Witnesses

end SimpleGraph
