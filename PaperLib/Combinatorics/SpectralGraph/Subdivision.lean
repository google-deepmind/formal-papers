/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
public import PaperLib.Combinatorics.SpectralGraph.MainEigenvalue
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Combinatorics.SpectralGraph.CaoHong

/-!
# Edge Subdivisions, Double-Fork Trees, and the Hoffman–Smith Theorem

This module develops the structural and spectral theory of elementary and twice edge subdivisions of
finite simple graphs, introduces the canonical double-fork spine trees `SimpleGraph.wGraph`
($W_{m+6}$) with spectral radius `2`, and proves the Hoffman–Smith theorem (1975) showing that
subdividing an edge on an internal path or internal cycle of a connected graph not isomorphic to
$W_{m+6}$ strictly decreases the adjacency spectral radius.

## Main declarations

- **Elementary & twice edge subdivisions**:
  `SimpleGraph.instDecidableRelSubdivideEdgeAdj`, `SimpleGraph.Connected.subdivideEdge`,
  `SimpleGraph.IsTree.subdivideEdge`, `SimpleGraph.Iso.subdivideEdge`,
  `SimpleGraph.Iso.subdivideEdge_apply_inl`, `SimpleGraph.Iso.subdivideEdge_apply_inr`,
  `SimpleGraph.Iso.subdivideEdge_symm_apply_inl`, `SimpleGraph.Iso.subdivideEdge_symm_apply_inr`,
  `SimpleGraph.twiceSubdivideEdge`, `SimpleGraph.twiceSubdivideEdge_def`,
  `SimpleGraph.twiceSubdivideEdge_adj`, `SimpleGraph.instDecidableRelTwiceSubdivideEdgeAdj`,
  `SimpleGraph.Connected.twiceSubdivideEdge`, `SimpleGraph.IsTree.twiceSubdivideEdge`,
  `SimpleGraph.iso_subdivideEdge_of_mem_edges_isInternalPath`,
  `SimpleGraph.iso_subdivideEdge_of_mem_edges_isInternalCycle`.
- **Double-fork spine trees and spectral lower bound `2 < ρ(G)`**:
  `SimpleGraph.wGraph`, `SimpleGraph.wGraph_def`, `SimpleGraph.wGraph_adj`,
  `SimpleGraph.instDecidableRelWGraphAdj`, `SimpleGraph.subdivideEdgeWGraphIso`,
  `SimpleGraph.subdivideEdge_wGraph_iso`, `SimpleGraph.isTree_wGraph`,
  `SimpleGraph.adjSpectralRadius_wGraph`, `SimpleGraph.IsWGraph`, `SimpleGraph.isWGraph_def`,
  `SimpleGraph.isWGraph_iff`, `SimpleGraph.Iso.isWGraph_iff`,
  `SimpleGraph.Connected.two_lt_adjSpectralRadius_of_isInternalPath`,
  `SimpleGraph.Connected.two_lt_adjSpectralRadius_of_isInternalCycle`.
- **Hoffman–Smith theorem (1975)**:
  `SimpleGraph.Connected.adjSpectralRadius_subdivideEdge_lt_of_isInternalPath`,
  `SimpleGraph.Connected.adjSpectralRadius_subdivideEdge_lt_of_isInternalCycle`,
  `SimpleGraph.Connected.adjSpectralRadius_subdivideEdge_lt`,
  `SimpleGraph.Connected.adjSpectralRadius_twiceSubdivideEdge_lt`.
- **Concrete and sharpness witnesses**:
  `SimpleGraph.k3LeafGraph`,
  `SimpleGraph.k3LeafGraph_adj`, `SimpleGraph.instDecidableRelK3LeafGraphAdj`,
  `SimpleGraph.adjSpectralRadius_subdivideEdge_k3LeafGraph_lt`,
  `SimpleGraph.adjSpectralRadius_subdivideEdge_wGraph_zero_eq`,
  `SimpleGraph.exists_not_isWGraph_internalPath_subdivideEdge_adjSpectralRadius_eq`.

## References

* Chang Liu, Jianping Li, *The minimum spectral radius of graphs with a given domination
  number*, arXiv:2212.01017 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Elementary and Twice Edge Subdivision Structural API -/

section SubdivideEdgeAPI

/-- Decidability of adjacency in the elementary edge subdivision `G.subdivideEdge e`. -/
instance instDecidableRelSubdivideEdgeAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : Sym2 V) : DecidableRel (G.subdivideEdge e).Adj :=
  fun a b ↦ match a, b with
  | .inl x, .inl y => decidable_of_iff (G.Adj x y ∧ s(x, y) ≠ e)
      (subdivideEdge_adj_inl_inl G e x y).symm
  | .inl x, .inr p => decidable_of_iff (x ∈ e) (subdivideEdge_adj_inl_inr G e x p).symm
  | .inr p, .inl y => decidable_of_iff (y ∈ e) (subdivideEdge_adj_inr_inl G e p y).symm
  | .inr p, .inr q => isFalse (subdivideEdge_adj_inr_inr G e p q)

/-- Subdividing an edge `e ∈ G.edgeSet` of a connected simple graph preserves connectedness. -/
theorem Connected.subdivideEdge {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : (G.subdivideEdge e).Connected := by
  classical
  induction e using Sym2.ind with | _ u v =>
  have : Nonempty (V ⊕ Unit) := ⟨.inr ()⟩; refine ⟨fun a b ↦ ?_⟩
  have hreach : ∀ x y : V, (G.subdivideEdge s(u, v)).Reachable (.inl x) (.inl y) := fun x y ↦ by
    obtain ⟨w⟩ := hG x y; induction w with
    | nil => exact .refl _
    | @cons a b c hab _ ih =>
      refine Reachable.trans ?_ ih
      by_cases heq : s(a, b) = s(u, v)
      · exact ((subdivideEdge_adj_inl_inr G s(u, v) a ()).mpr
            (heq ▸ Sym2.mem_mk_left a b)).reachable.trans
          ((subdivideEdge_adj_inr_inl G s(u, v) () b).mpr (heq ▸ Sym2.mem_mk_right a b)).reachable
      · exact ((subdivideEdge_adj_inl_inl G s(u, v) a b).mpr ⟨hab, heq⟩).reachable
  have hu : (G.subdivideEdge s(u, v)).Reachable (.inl u) (.inr ()) :=
    ((subdivideEdge_adj_inl_inr G s(u, v) u ()).mpr (Sym2.mem_mk_left u v)).reachable
  rcases a with x | ⟨⟩ <;> rcases b with y | ⟨⟩
  · exact hreach x y
  · exact (hreach x u).trans hu
  · exact hu.symm.trans (hreach u y)
  · exact .refl _

private lemma exists_unliftWalkSubdivideEdge {V : Type*} {G : SimpleGraph V} {e : Sym2 V}
    {a b : V ⊕ Unit} (p : (G.subdivideEdge e).Walk a b) (hnot : Sum.inr () ∉ p.support)
    {x y : V} (hx : a = .inl x) (hy : b = .inl y) :
    ∃ q : G.Walk x y, q.support.map Sum.inl = p.support ∧
      q.edges.map (Sym2.map Sum.inl) = p.edges ∧ e ∉ q.edges := by
  induction p generalizing x y with
  | nil => cases hx; cases hy; exact ⟨.nil, rfl, rfl, by simp⟩
  | @cons a' b' c' hadj r ih => cases hx; cases b' with
    | inl z =>
      obtain ⟨q, hsupp, hedges, hmem⟩ := ih (fun h ↦ hnot (by simp [h])) rfl hy
      have hadj' := (subdivideEdge_adj_inl_inl G e x z).mp hadj
      exact ⟨.cons hadj'.1 q, by simp [hsupp], by simp [hedges], by simp [hadj'.2.symm, hmem]⟩
    | inr p => cases p; exact False.elim (hnot (by simp))

private lemma penultimate_tail_eq {V : Type*} {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (h3 : 3 ≤ c.length) : c.tail.penultimate = c.penultimate := by
  cases c with
  | nil => simp at h3
  | cons h1 t1 =>
    have ht1 : ¬ t1.Nil := by rw [Walk.length_cons] at h3; rw [← Walk.length_eq_zero_iff]; omega
    simp [Walk.penultimate_cons_of_not_nil h1 t1 ht1]

/-- Subdividing an edge `e ∈ G.edgeSet` of a tree produces a tree. -/
theorem IsTree.subdivideEdge {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : (G.subdivideEdge e).IsTree := by
  classical
  refine ⟨hG.connected.subdivideEdge he, ?_⟩
  induction e using Sym2.ind with | _ u v =>
  have hadj : G.Adj u v := he; intro w c hc
  by_cases hmem : Sum.inr () ∈ c.support
  · let c' := c.rotate (.inr ()) hmem; have hc' : c'.IsCycle := hc.rotate hmem
    have hmem_of_adj : ∀ z : V ⊕ Unit, (G.subdivideEdge s(u, v)).Adj (.inr ()) z →
        ∃ x : V, z = .inl x ∧ (x = u ∨ x = v) := fun z hz ↦ by cases z with
      | inl x => exact ⟨x, rfl, by
          simpa [Sym2.mem_iff] using (subdivideEdge_adj_inr_inl G s(u, v) () x).mp hz⟩
      | inr q => exact False.elim (subdivideEdge_adj_inr_inr G s(u, v) () q hz)
    obtain ⟨x, hx_eq, hx_uv⟩ := hmem_of_adj c'.snd (c'.adj_snd hc'.not_nil)
    obtain ⟨y, hy_eq, hy_uv⟩ := hmem_of_adj c'.penultimate (c'.adj_penultimate hc'.not_nil).symm
    have hxy_ne : x ≠ y := fun hxy ↦ hc'.snd_ne_penultimate (by rw [hx_eq, hy_eq, hxy])
    have hq_not_nil : ¬ c'.tail.Nil := by
      intro hnil; have h3 := hc'.three_le_length; have hlen := c'.length_tail_add_one hc'.not_nil
      rw [Walk.length_eq_zero_iff.mpr hnil] at hlen; omega
    have hp_not_mem : Sum.inr () ∉ c'.tail.dropLast.support := fun hinr ↦ by
      have hnodup := hc'.isPath_tail.support_nodup
      rw [← Walk.support_dropLast_concat hq_not_nil, List.nodup_append'] at hnodup
      exact hnodup.2.2 hinr (List.mem_singleton.mpr rfl)
    obtain ⟨pG, hpG_supp, _, hpG_not_mem⟩ := exists_unliftWalkSubdivideEdge c'.tail.dropLast
      hp_not_mem hx_eq ((penultimate_tail_eq c' hc'.three_le_length).trans hy_eq)
    have hpG_path : pG.IsPath := by
      rw [Walk.isPath_def]; exact (hpG_supp ▸ hc'.isPath_tail.dropLast.support_nodup).of_map
    have hsub : Subsingleton (G.Path u v) := hG.isAcyclic.subsingleton_path u v
    rcases hx_uv with rfl | rfl <;> rcases hy_uv with rfl | rfl
    · exact hxy_ne rfl
    · have heq : pG = (Path.singleton hadj : G.Walk x y) :=
        congrArg Subtype.val (hsub.elim ⟨pG, hpG_path⟩ (Path.singleton hadj))
      rw [heq] at hpG_not_mem; exact hpG_not_mem (Path.mk'_mem_edges_singleton hadj)
    · have heq : pG.reverse = (Path.singleton hadj : G.Walk y x) :=
        congrArg Subtype.val (hsub.elim ⟨pG.reverse, hpG_path.reverse⟩ (Path.singleton hadj))
      have he_mem : s(y, x) ∈ pG.reverse.edges := by
        rw [heq]; exact Path.mk'_mem_edges_singleton hadj
      rw [Walk.edges_reverse, List.mem_reverse] at he_mem; exact hpG_not_mem he_mem
    · exact hxy_ne rfl
  · obtain ⟨x, rfl⟩ : ∃ x : V, w = .inl x := by cases w with
      | inl x => exact ⟨x, rfl⟩ | inr p => cases p; exact False.elim (hmem c.start_mem_support)
    obtain ⟨q, hsupp, hedges, _⟩ := exists_unliftWalkSubdivideEdge c hmem rfl rfl
    have hlen : q.length = c.length := by
      have h1 := congrArg List.length hsupp; simp only [List.length_map, Walk.length_support] at h1
      omega
    have htail_nodup : q.support.tail.Nodup := by
      have hmap : q.support.tail.map Sum.inl = c.support.tail := by rw [List.map_tail, hsupp]
      exact (hmap ▸ hc.support_nodup).of_map
    have hq_ne_nil : q ≠ .nil := fun hnil ↦ by
      have := hc.three_le_length; simp [hnil] at hlen; omega
    exact hG.isAcyclic _ ⟨⟨⟨(hedges ▸ hc.isTrail.edges_nodup).of_map⟩, hq_ne_nil⟩, htail_nodup⟩

/-- A graph isomorphism `eG : G ≃g H` induces an isomorphism
`G.subdivideEdge e ≃g H.subdivideEdge (Sym2.map eG e)`. -/
def Iso.subdivideEdge {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (eG : G ≃g H) (e : Sym2 V) : G.subdivideEdge e ≃g H.subdivideEdge (Sym2.map eG e) where
  toEquiv := Equiv.sumCongr eG.toEquiv (Equiv.refl Unit)
  map_rel_iff' {a b} := by
    cases a with
    | inl x => cases b with
      | inl y =>
        simp only [Equiv.sumCongr_apply, Sum.map_inl, subdivideEdge_adj_inl_inl,
          RelIso.coe_fn_toEquiv, eG.map_rel_iff]
        have hmap : s(eG x, eG y) = Sym2.map eG s(x, y) := rfl
        rw [hmap, (Sym2.map.injective eG.injective).ne_iff]
      | inr p =>
        simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
          subdivideEdge_adj_inl_inr, Sym2.mem_map, RelIso.coe_fn_toEquiv]
        exact ⟨fun ⟨z, hz, hzx⟩ ↦ eG.injective hzx ▸ hz, fun hx ↦ ⟨x, hx, rfl⟩⟩
    | inr p => cases b with
      | inl y =>
        simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, Equiv.refl_apply,
          subdivideEdge_adj_inr_inl, Sym2.mem_map, RelIso.coe_fn_toEquiv]
        exact ⟨fun ⟨z, hz, hzy⟩ ↦ eG.injective hzy ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
      | inr q =>
        simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]
        exact ⟨fun h ↦ subdivideEdge_adj_inr_inr H _ p q h,
          fun h ↦ subdivideEdge_adj_inr_inr G _ p q h⟩

@[simp, grind =]
theorem Iso.subdivideEdge_apply_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (eG : G ≃g H) (e : Sym2 V) (x : V) : eG.subdivideEdge e (.inl x) = .inl (eG x) := rfl

@[simp, grind =]
theorem Iso.subdivideEdge_apply_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (eG : G ≃g H) (e : Sym2 V) (p : Unit) : eG.subdivideEdge e (.inr p) = .inr p := rfl

@[simp, grind =]
theorem Iso.subdivideEdge_symm_apply_inl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (eG : G ≃g H) (e : Sym2 V) (y : W) :
    (eG.subdivideEdge e).symm (.inl y) = .inl (eG.symm y) := rfl

@[simp, grind =]
theorem Iso.subdivideEdge_symm_apply_inr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (eG : G ≃g H) (e : Sym2 V) (p : Unit) : (eG.subdivideEdge e).symm (.inr p) = .inr p := rfl

/-- The twice edge subdivision of `G` along `(u, v)`, subdividing `s(u, v)` and then subdividing
the half-edge `s(.inl u, .inr ())`. -/
def twiceSubdivideEdge {V : Type*} (G : SimpleGraph V) (u v : V) :
    SimpleGraph ((V ⊕ Unit) ⊕ Unit) := (G.subdivideEdge s(u, v)).subdivideEdge s(.inl u, .inr ())

/-- Definitional expansion of `SimpleGraph.twiceSubdivideEdge`. -/
theorem twiceSubdivideEdge_def {V : Type*} (G : SimpleGraph V) (u v : V) :
    G.twiceSubdivideEdge u v = (G.subdivideEdge s(u, v)).subdivideEdge s(.inl u, .inr ()) := rfl

/-- Adjacency characterization for `SimpleGraph.twiceSubdivideEdge`. -/
@[simp, grind =]
theorem twiceSubdivideEdge_adj {V : Type*} (G : SimpleGraph V) (u v : V) (a b : (V ⊕ Unit) ⊕ Unit) :
    (G.twiceSubdivideEdge u v).Adj a b ↔
      ((G.subdivideEdge s(u, v)).subdivideEdge s(.inl u, .inr ())).Adj a b := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.twiceSubdivideEdge`. -/
instance instDecidableRelTwiceSubdivideEdgeAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : DecidableRel (G.twiceSubdivideEdge u v).Adj :=
  inferInstanceAs (DecidableRel ((G.subdivideEdge s(u, v)).subdivideEdge s(.inl u, .inr ())).Adj)

/-- Subdividing an edge `u ~_G v` twice in a connected simple graph preserves connectedness. -/
theorem Connected.twiceSubdivideEdge {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {u v : V} (hadj : G.Adj u v) : (G.twiceSubdivideEdge u v).Connected := by
  rw [twiceSubdivideEdge_def]
  exact (hG.subdivideEdge hadj).subdivideEdge
    ((subdivideEdge_adj_inl_inr G s(u, v) u ()).mpr (Sym2.mem_mk_left u v))

/-- Subdividing an edge `u ~_G v` twice in a tree produces a tree. -/
theorem IsTree.twiceSubdivideEdge {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {u v : V} (hadj : G.Adj u v) : (G.twiceSubdivideEdge u v).IsTree := by
  rw [twiceSubdivideEdge_def]
  exact (hG.subdivideEdge hadj).subdivideEdge
    ((subdivideEdge_adj_inl_inr G s(u, v) u ()).mpr (Sym2.mem_mk_left u v))

private def swapSubdivideEquiv {V : Type*} [DecidableEq V] (w : V) : V ⊕ Unit ≃ V ⊕ Unit where
  toFun | .inl z => if z = w then .inr () else .inl z | .inr () => .inl w
  invFun | .inl z => if z = w then .inr () else .inl z | .inr () => .inl w
  left_inv a := by cases a with
    | inl z => by_cases h : z = w <;> simp [h] | inr p => cases p; simp
  right_inv a := by cases a with
    | inl z => by_cases h : z = w <;> simp [h] | inr p => cases p; simp

private lemma adj_eq_or_eq_of_degree_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x w y z : V} (hxw : G.Adj x w) (hwy : G.Adj w y) (hxy : x ≠ y)
    (hdeg : G.degree w = 2) (hzw : G.Adj z w) : z = x ∨ z = y := by
  classical
  have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset w := fun a ha ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [mem_neighborFinset]; rcases ha with rfl | rfl <;> [exact hxw.symm; exact hwy]
  have hcard : (G.neighborFinset w).card ≤ ({x, y} : Finset V).card := by
    rw [Finset.card_pair hxy, G.card_neighborFinset_eq_degree, hdeg]
  have hz : z ∈ G.neighborFinset w := (mem_neighborFinset G w z).mpr hzw.symm
  rw [← Finset.eq_of_subset_of_card_le hsub hcard, Finset.mem_insert, Finset.mem_singleton] at hz
  exact hz

private noncomputable def subdivideEdgeSwapIso {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x w y : V} (hxw : G.Adj x w) (hwy : G.Adj w y) (hxy : x ≠ y)
    (hdeg : G.degree w = 2) : G.subdivideEdge s(x, w) ≃g G.subdivideEdge s(w, y) := by
  classical
  refine ⟨swapSubdivideEquiv w, fun {a b} ↦ ?_⟩
  have hxw_ne := hxw.ne; have hwy_ne := hwy.ne
  have h1 : ∀ {u : V}, u ≠ w → ((G.subdivideEdge s(w, y)).Adj (.inr ()) (.inl u) ↔
      (G.subdivideEdge s(x, w)).Adj (.inl w) (.inl u)) := fun {u} hu ↦ by
    simp only [subdivideEdge_adj_inr_inl, subdivideEdge_adj_inl_inl, Sym2.mem_iff, hu, false_or]
    constructor
    · rintro rfl; refine ⟨hwy, fun heq ↦ ?_⟩
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
    · intro ⟨hG, hne⟩
      exact (adj_eq_or_eq_of_degree_two hxw hwy hxy hdeg hG.symm).resolve_left
        (fun h ↦ hne (by rw [h, Sym2.eq_swap]))
  have h2 : ∀ {u : V}, u ≠ w → ((G.subdivideEdge s(w, y)).Adj (.inl u) (.inl w) ↔
      (G.subdivideEdge s(x, w)).Adj (.inl u) (.inr ())) := fun {u} hu ↦ by
    simp only [subdivideEdge_adj_inl_inr, subdivideEdge_adj_inl_inl, Sym2.mem_iff, hu, or_false]
    constructor
    · intro ⟨hG, hne⟩
      exact (adj_eq_or_eq_of_degree_two hxw hwy hxy hdeg hG).resolve_right
        (fun h ↦ hne (by rw [h, Sym2.eq_swap]))
    · rintro rfl; refine ⟨hxw, fun heq ↦ ?_⟩
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
  cases a with
  | inl u => cases b with
    | inl v =>
      by_cases hu : u = w <;> by_cases hv : v = w
      · subst hu hv; simp [swapSubdivideEquiv]
      · subst hu; simpa [swapSubdivideEquiv, hv] using h1 hv
      · subst hv; simpa [swapSubdivideEquiv, hu, adj_comm] using h1 hu
      · simp only [swapSubdivideEquiv, hu, hv, ↓reduceIte, Equiv.coe_fn_mk,
          subdivideEdge_adj_inl_inl]
        have hne1 : s(u, v) ≠ s(x, w) := fun heq ↦ by
          rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> contradiction
        have hne2 : s(u, v) ≠ s(w, y) := fun heq ↦ by
          rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
        simp [hne1, hne2]
    | inr q =>
      cases q; by_cases hu : u = w
      · subst hu; simp [swapSubdivideEquiv, subdivideEdge_adj_inr_inl, subdivideEdge_adj_inl_inr]
      · simpa [swapSubdivideEquiv, hu] using h2 hu
  | inr p =>
    cases p; cases b with
    | inl v =>
      by_cases hv : v = w
      · subst hv; simp [swapSubdivideEquiv, subdivideEdge_adj_inr_inl, subdivideEdge_adj_inl_inr]
      · simpa [swapSubdivideEquiv, hv, adj_comm] using h2 hv
    | inr q => cases q; simp [swapSubdivideEquiv]

private lemma nonempty_iso_subdivideEdge_of_walk {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} (p : G.Walk a b)
    (hint : ∀ i : ℕ, 0 < i → i < p.length → G.degree (p.getVert i) = 2)
    (hne : ∀ i : ℕ, 0 < i → i < p.length → p.getVert (i - 1) ≠ p.getVert (i + 1)) :
    ∀ i j : ℕ, i < p.length → j < p.length →
      Nonempty (G.subdivideEdge s(p.getVert i, p.getVert (i + 1)) ≃g
        G.subdivideEdge s(p.getVert j, p.getVert (j + 1))) := by
  have step : ∀ k : ℕ, k + 1 < p.length →
      Nonempty (G.subdivideEdge s(p.getVert k, p.getVert (k + 1)) ≃g
        G.subdivideEdge s(p.getVert (k + 1), p.getVert (k + 2))) := fun k hk ↦
    ⟨subdivideEdgeSwapIso (p.adj_getVert_succ (by omega)) (p.adj_getVert_succ hk)
      (hne (k + 1) (by omega) hk) (hint (k + 1) (by omega) hk)⟩
  have mono : ∀ d i : ℕ, i + d < p.length →
      Nonempty (G.subdivideEdge s(p.getVert i, p.getVert (i + 1)) ≃g
        G.subdivideEdge s(p.getVert (i + d), p.getVert (i + d + 1))) := by
    intro d; induction d with
    | zero => exact fun _ _ ↦ ⟨Iso.refl⟩
    | succ d ih =>
      intro i hid; obtain ⟨e1⟩ := ih i (by omega); obtain ⟨e2⟩ := step (i + d) (by omega)
      exact ⟨e1.trans e2⟩
  intro i j hi hj; rcases le_or_gt i j with hij | hij
  · obtain ⟨e⟩ := mono (j - i) i (by omega)
    exact ⟨by simpa only [show i + (j - i) = j by omega] using e⟩
  · obtain ⟨e⟩ := mono (i - j) j (by omega)
    exact ⟨(by simpa only [show j + (i - j) = i by omega] using e :
      G.subdivideEdge s(p.getVert j, p.getVert (j + 1)) ≃g
        G.subdivideEdge s(p.getVert i, p.getVert (i + 1))).symm⟩

private lemma exists_idx_getVert_edge_eq {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {e : Sym2 V} (he : e ∈ p.edges) :
    ∃ i : ℕ, i < p.length ∧ e = s(p.getVert i, p.getVert (i + 1)) := by
  induction p with
  | nil => simp at he
  | @cons x y z hadj q ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hq
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, hi, rfl⟩ := ih hq; exact ⟨i + 1, by simp; omega, by simp⟩

/-- Subdividing any two edges of an internal path produces isomorphic graphs. -/
theorem iso_subdivideEdge_of_mem_edges_isInternalPath {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {p : G.Walk u v}
    (hp : p.IsInternalPath) {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ p.edges) (he₂ : e₂ ∈ p.edges) :
    Nonempty (G.subdivideEdge e₁ ≃g G.subdivideEdge e₂) := by
  obtain ⟨hpath, _, _, _, hint⟩ := (Walk.isInternalPath_def G p).mp hp
  obtain ⟨i, hi, rfl⟩ := exists_idx_getVert_edge_eq p he₁
  obtain ⟨j, hj, rfl⟩ := exists_idx_getVert_edge_eq p he₂
  refine nonempty_iso_subdivideEdge_of_walk p hint (fun k hk0 hkl heq ↦ ?_) i j hi hj
  have := hpath.getVert_injOn (show k - 1 ∈ {m | m ≤ p.length} by simp; omega)
    (show k + 1 ∈ {m | m ≤ p.length} by simp; omega) heq; omega

/-- Subdividing any two edges of an internal cycle produces isomorphic graphs. -/
theorem iso_subdivideEdge_of_mem_edges_isInternalCycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {p : G.Walk u u}
    (hp : p.IsInternalCycle) {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ p.edges) (he₂ : e₂ ∈ p.edges) :
    Nonempty (G.subdivideEdge e₁ ≃g G.subdivideEdge e₂) := by
  obtain ⟨hcyc, _, hint⟩ := (Walk.isInternalCycle_def G p).mp hp
  obtain ⟨i, hi, rfl⟩ := exists_idx_getVert_edge_eq p he₁
  obtain ⟨j, hj, rfl⟩ := exists_idx_getVert_edge_eq p he₂
  exact nonempty_iso_subdivideEdge_of_walk p hint
    (fun k _ hkl ↦ hcyc.getVert_sub_one_ne_getVert_add_one hkl.le) i j hi hj

end SubdivideEdgeAPI

/-! ### 2. Canonical Double-Fork Spine Trees `wGraph` and `IsWGraph` -/

section WGraphSection

/-- The canonical double-fork spine tree `wGraph m` ($W_{m+6}$) on `Fin (m + 6)`: vertices
`0, ..., m + 1` form a path, vertices `m + 2, m + 3` are leaves adjacent to `0`, and vertices
`m + 4, m + 5` are leaves adjacent to `m + 1`. -/
def wGraph (m : ℕ) : SimpleGraph (Fin (m + 6)) where
  Adj a b :=
    (a.val + 1 = b.val ∧ b.val ≤ m + 1) ∨ (b.val + 1 = a.val ∧ a.val ≤ m + 1) ∨
    (a.val = 0 ∧ (b.val = m + 2 ∨ b.val = m + 3)) ∨
    (b.val = 0 ∧ (a.val = m + 2 ∨ a.val = m + 3)) ∨
    (a.val = m + 1 ∧ (b.val = m + 4 ∨ b.val = m + 5)) ∨
    (b.val = m + 1 ∧ (a.val = m + 4 ∨ a.val = m + 5))
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by rcases h with h | h | h | h | h | h <;> omega⟩

/-- Definitional expansion of `SimpleGraph.wGraph`. -/
theorem wGraph_def (m : ℕ) (a b : Fin (m + 6)) : (wGraph m).Adj a b ↔
    (a.val + 1 = b.val ∧ b.val ≤ m + 1) ∨ (b.val + 1 = a.val ∧ a.val ≤ m + 1) ∨
    (a.val = 0 ∧ (b.val = m + 2 ∨ b.val = m + 3)) ∨
    (b.val = 0 ∧ (a.val = m + 2 ∨ a.val = m + 3)) ∨
    (a.val = m + 1 ∧ (b.val = m + 4 ∨ b.val = m + 5)) ∨
    (b.val = m + 1 ∧ (a.val = m + 4 ∨ a.val = m + 5)) := Iff.rfl

/-- Adjacency characterization for `SimpleGraph.wGraph`. -/
@[simp, grind =]
theorem wGraph_adj (m : ℕ) (a b : Fin (m + 6)) : (wGraph m).Adj a b ↔
    (a.val + 1 = b.val ∧ b.val ≤ m + 1) ∨ (b.val + 1 = a.val ∧ a.val ≤ m + 1) ∨
    (a.val = 0 ∧ (b.val = m + 2 ∨ b.val = m + 3)) ∨
    (b.val = 0 ∧ (a.val = m + 2 ∨ a.val = m + 3)) ∨
    (a.val = m + 1 ∧ (b.val = m + 4 ∨ b.val = m + 5)) ∨
    (b.val = m + 1 ∧ (a.val = m + 4 ∨ a.val = m + 5)) := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.wGraph`. -/
instance instDecidableRelWGraphAdj (m : ℕ) : DecidableRel (wGraph m).Adj :=
  fun a b ↦ decidable_of_iff _ (wGraph_adj m a b).symm

/-- Subdividing a spine edge `s(i, i + 1)` (`i < m + 1`) of `wGraph m` produces a graph isomorphic
to `wGraph (m + 1)`. -/
def subdivideEdgeWGraphIso (m i : ℕ) (hi : i < m + 1) :
    (wGraph m).subdivideEdge s(⟨i, by omega⟩, ⟨i + 1, by omega⟩) ≃g wGraph (m + 1) where
  toEquiv :=
    { toFun := fun
        | .inl j => if j.val ≤ i then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
        | .inr () => ⟨i + 1, by omega⟩
      invFun := fun k ↦
        have hk : k.val < m + 7 := k.isLt
        if h1 : k.val ≤ i then .inl ⟨k.val, by omega⟩
        else if h2 : k.val = i + 1 then .inr () else .inl ⟨k.val - 1, by omega⟩
      left_inv := fun a ↦ by
        cases a with
        | inl j =>
          dsimp only; by_cases h : j.val ≤ i
          · simp [h]
          · simp [h, show ¬ j.val < i by omega, show ¬ j.val = i by omega]
        | inr p => cases p; dsimp only; simp [show ¬ i + 1 ≤ i by omega]
      right_inv := fun k ↦ by
        dsimp only; by_cases h1 : k.val ≤ i
        · simp [h1]
        · by_cases h2 : k.val = i + 1
          · simp [h2, Fin.ext_iff]
          · simp [h1, h2, show ¬ k.val - 1 ≤ i by omega, Fin.ext_iff]; omega }
  map_rel_iff' {a b} := by
    let e : Sym2 (Fin (m + 6)) := s(⟨i, by omega⟩, ⟨i + 1, by omega⟩)
    cases a with
    | inl x => cases b with
      | inl y =>
        dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]; rw [subdivideEdge_adj_inl_inl, wGraph_adj]
        have hne : s(x, y) ≠ e ↔ ¬ ((x.val = i ∧ y.val = i + 1) ∨
            (x.val = i + 1 ∧ y.val = i)) := by rw [not_iff_not, Sym2.eq_iff]; simp [Fin.ext_iff]
        rw [hne, wGraph_adj]; by_cases hx : x.val ≤ i <;> by_cases hy : y.val ≤ i <;>
          simp only [hx, hy, ↓reduceIte, Fin.val_mk] <;> omega
      | inr p =>
        cases p; dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
        rw [subdivideEdge_adj_inl_inr, wGraph_adj, Sym2.mem_iff]; simp only [Fin.ext_iff]
        by_cases hx : x.val ≤ i <;> simp only [hx, ↓reduceIte, Fin.val_mk] <;> omega
    | inr p => cases p; cases b with
      | inl y =>
        dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
        rw [subdivideEdge_adj_inr_inl, wGraph_adj, Sym2.mem_iff]; simp only [Fin.ext_iff]
        by_cases hy : y.val ≤ i <;> simp only [hy, ↓reduceIte, Fin.val_mk] <;> omega
      | inr q => cases q; simp

/-- Subdividing any spine edge `s(i, i + 1)` (`i < m + 1`) of `wGraph m` yields a graph
isomorphic to `wGraph (m + 1)`. -/
theorem subdivideEdge_wGraph_iso (m i : ℕ) (hi : i < m + 1) :
    Nonempty ((wGraph m).subdivideEdge s(⟨i, by omega⟩, ⟨i + 1, by omega⟩) ≃g wGraph (m + 1)) :=
  ⟨subdivideEdgeWGraphIso m i hi⟩

private lemma isTree_wGraph_zero : (wGraph 0).IsTree := by
  rw [isTree_iff_connected_and_card]; refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
  · have hreach0 : ∀ v : Fin 6, (wGraph 0).Reachable 0 v := fun v ↦ by
      fin_cases v <;> [exact .refl _; exact Adj.reachable (by rw [wGraph_adj]; decide);
        exact Adj.reachable (by rw [wGraph_adj]; decide);
        exact Adj.reachable (by rw [wGraph_adj]; decide);
        exact (Adj.reachable (by rw [wGraph_adj]; decide : (wGraph 0).Adj 0 1)).trans
          (Adj.reachable (by rw [wGraph_adj]; decide));
        exact (Adj.reachable (by rw [wGraph_adj]; decide : (wGraph 0).Adj 0 1)).trans
          (Adj.reachable (by rw [wGraph_adj]; decide))]
    exact (hreach0 a).symm.trans (hreach0 b)
  · rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    have : (wGraph 0).edgeFinset.card = 5 := by decide
    omega

/-- Every double-fork spine graph `wGraph m` ($W_{m+6}$) is a tree. -/
theorem isTree_wGraph (m : ℕ) : (wGraph m).IsTree := by
  induction m with
  | zero => exact isTree_wGraph_zero
  | succ m ih =>
    have he : s(⟨0, by omega⟩, ⟨1, by omega⟩) ∈ (wGraph m).edgeSet := by simp [wGraph_adj]
    exact (subdivideEdgeWGraphIso m 0 (by omega)).isTree_iff.mp (ih.subdivideEdge he)

private lemma wGraph_neighborFinset (m : ℕ) (i : Fin (m + 6)) :
    (wGraph m).neighborFinset i =
      if h0 : i.val = 0 then {⟨1, by omega⟩, ⟨m + 2, by omega⟩, ⟨m + 3, by omega⟩}
      else if hm : i.val ≤ m then {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩}
      else if hm1 : i.val = m + 1 then {⟨m, by omega⟩, ⟨m + 4, by omega⟩, ⟨m + 5, by omega⟩}
      else if hl : i.val = m + 2 ∨ i.val = m + 3 then {⟨0, by omega⟩}
      else {⟨m + 1, by omega⟩} := by
  ext j; rw [mem_neighborFinset, wGraph_adj]
  split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] <;> omega

/-- The adjacency spectral radius of every double-fork spine tree `wGraph m` ($W_{m+6}$) equals
`2`. -/
theorem adjSpectralRadius_wGraph (m : ℕ) : (wGraph m).adjSpectralRadius = 2 := by
  let v : Fin (m + 6) → ℝ := fun i ↦ if i.val ≤ m + 1 then 2 else 1
  have heig : (wGraph m).adjMatrix ℝ *ᵥ v = (2 : ℝ) • v := by
    ext i; rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, wGraph_neighborFinset]
    split_ifs with h0 hm hm1 hl
    · rw [Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]; simp [v, h0]; norm_num
    · rw [Finset.sum_pair (by simp [Fin.ext_iff])]
      simp [v, show i.val - 1 ≤ m + 1 by omega, show i.val + 1 ≤ m + 1 by omega,
        show i.val ≤ m + 1 by omega]; norm_num
    · rw [Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]; simp [v, hm1]; norm_num
    · rw [Finset.sum_singleton]; simp [v, show ¬ i.val ≤ m + 1 by omega]
    · rw [Finset.sum_singleton]; simp [v, show ¬ i.val ≤ m + 1 by omega]
  exact ((isTree_wGraph m).connected.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
    (fun i ↦ by dsimp [v]; split_ifs <;> norm_num)
    (fun h0 ↦ by have := congrFun h0 0; simp [v] at this) heig).symm

/-- Predicate asserting that a simple graph `G` is isomorphic to a double-fork spine tree
`wGraph m` ($W_{m+6}$) for some `m : ℕ`. -/
def IsWGraph {V : Type*} (G : SimpleGraph V) : Prop := ∃ m : ℕ, Nonempty (G ≃g wGraph m)

/-- Definitional expansion of `SimpleGraph.IsWGraph`. -/
theorem isWGraph_def {V : Type*} (G : SimpleGraph V) :
    G.IsWGraph = ∃ m : ℕ, Nonempty (G ≃g wGraph m) := rfl

/-- Unfolding characterization of `SimpleGraph.IsWGraph`. -/
@[simp, grind =]
theorem isWGraph_iff {V : Type*} (G : SimpleGraph V) :
    G.IsWGraph ↔ ∃ m : ℕ, Nonempty (G ≃g wGraph m) := Iff.rfl

/-- Graph isomorphisms preserve `SimpleGraph.IsWGraph`. -/
theorem Iso.isWGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsWGraph ↔ H.IsWGraph :=
  ⟨fun ⟨m, ⟨eG⟩⟩ ↦ ⟨m, ⟨e.symm.trans eG⟩⟩, fun ⟨m, ⟨eH⟩⟩ ↦ ⟨m, ⟨e.trans eH⟩⟩⟩

private lemma wGraph_degree_eq_two_iff (m : ℕ) (v : Fin (m + 6)) :
    (wGraph m).degree v = 2 ↔ 1 ≤ v.val ∧ v.val ≤ m := by
  rw [← card_neighborFinset_eq_degree, wGraph_neighborFinset]; split_ifs with h0 hm hm1 hl
  · rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_pair (by simp [Fin.ext_iff])]; omega
  · rw [Finset.card_pair (by simp [Fin.ext_iff])]; omega
  · rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_pair (by simp [Fin.ext_iff])]; omega
  all_goals simp; omega

private lemma iso_of_iso_subdivideEdge_of_map_inr {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {u v : V} {a b : W} (huv : G.Adj u v) (hab : H.Adj a b)
    (θ : G.subdivideEdge s(u, v) ≃g H.subdivideEdge s(a, b)) (hinr : θ (.inr ()) = .inr ()) :
    Nonempty (G ≃g H) := by
  classical
  have hmap_inl : ∀ x : V, ∃ y : W, θ (.inl x) = .inl y := fun x ↦ by
    cases h : θ (.inl x) with
    | inl y => exact ⟨y, rfl⟩
    | inr p => cases p; exact absurd (θ.injective (h.trans hinr.symm)) (by simp)
  have hsymm_inl : ∀ y : W, ∃ x : V, θ.symm (.inl y) = .inl x := fun y ↦ by
    have hinr' : θ.symm (.inr ()) = .inr () := θ.symm_apply_eq.mpr hinr.symm
    cases h : θ.symm (.inl y) with
    | inl x => exact ⟨x, rfl⟩
    | inr p => cases p; exact absurd (θ.symm.injective (h.trans hinr'.symm)) (by simp)
  choose f hf using hmap_inl; choose g hg using hsymm_inl
  let eVW : V ≃ W := ⟨f, g,
    fun x ↦ Sum.inl.inj ((hg (f x)).symm.trans (by rw [← hf x, θ.symm_apply_apply])),
    fun y ↦ Sum.inl.inj ((hf (g y)).symm.trans (by rw [← hg y, θ.apply_symm_apply]))⟩
  have hpair : s(f u, f v) = s(a, b) := by
    have hu : (H.subdivideEdge s(a, b)).Adj (.inl (f u)) (.inr ()) := by
      rw [← hf u, ← hinr, θ.map_rel_iff, subdivideEdge_adj_inl_inr]; exact Sym2.mem_mk_left u v
    have hv : (H.subdivideEdge s(a, b)).Adj (.inl (f v)) (.inr ()) := by
      rw [← hf v, ← hinr, θ.map_rel_iff, subdivideEdge_adj_inl_inr]; exact Sym2.mem_mk_right u v
    rw [subdivideEdge_adj_inl_inr, Sym2.mem_iff] at hu hv
    have hne : f u ≠ f v := fun h ↦ huv.ne (eVW.injective h)
    rcases hu with h1 | h1 <;> rcases hv with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
    · exact absurd (h1.trans h2.symm) hne
  refine ⟨⟨eVW, fun {x y} ↦ ?_⟩⟩
  change H.Adj (f x) (f y) ↔ G.Adj x y
  by_cases hxy : s(x, y) = s(u, v)
  · have hxy' : s(f x, f y) = s(a, b) := by
      have h1 : s(f x, f y) = Sym2.map f s(x, y) := rfl; rw [h1, hxy, ← hpair]; rfl
    have hG : G.Adj x y := by
      rw [Sym2.eq_iff] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact huv; exact huv.symm]
    have hH : H.Adj (f x) (f y) := by
      rw [Sym2.eq_iff] at hxy'
      rcases hxy' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> [exact hab; exact hab.symm]
    exact ⟨fun _ ↦ hG, fun _ ↦ hH⟩
  · have hxy' : s(f x, f y) ≠ s(a, b) := fun h ↦
      hxy (Sym2.map.injective eVW.injective (by rw [← hpair] at h; exact h))
    have hsub := θ.map_rel_iff (a := .inl x) (b := .inl y)
    rw [hf x, hf y, subdivideEdge_adj_inl_inl, subdivideEdge_adj_inl_inl] at hsub
    exact ⟨fun hH ↦ (hsub.mp ⟨hH, hxy'⟩).1, fun hG ↦ (hsub.mpr ⟨hG, hxy⟩).1⟩

private def wGraphCastIso {m n : ℕ} (h : m = n) : wGraph m ≃g wGraph n := by subst h; exact Iso.refl

private lemma wGraphCastIso_val {m n : ℕ} (h : m = n) (x : Fin (m + 6)) :
    (wGraphCastIso h x).val = x.val := by subst h; rfl

private lemma isWGraph_of_subdivideEdge_isWGraph {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) (hW : (G.subdivideEdge s(u, v)).IsWGraph) : G.IsWGraph := by
  classical
  rcases hW with ⟨m, ⟨φ⟩⟩
  have hfin_sum : Finite (V ⊕ Unit) := Finite.of_equiv (Fin (m + 6)) φ.toEquiv.symm
  have hfin_v : Finite V := Finite.of_injective (Sum.inl : V → V ⊕ Unit) Sum.inl_injective
  let _ : Fintype V := Fintype.ofFinite V
  have hdeg_inr : (G.subdivideEdge s(u, v)).degree (.inr ()) = 2 := by
    have hnbr : (G.subdivideEdge s(u, v)).neighborFinset (.inr ()) = {.inl u, .inl v} := by
      ext a; cases a with
      | inl x => simp [mem_neighborFinset, Sym2.mem_iff]
      | inr p => cases p; simp [mem_neighborFinset]
    rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_pair (by simp [hadj.ne])]
  obtain ⟨h1, hm⟩ := (wGraph_degree_eq_two_iff m (φ (.inr ()))).mp
    (by simpa [φ.degree_eq (.inr ())] using hdeg_inr)
  let k : ℕ := (φ (.inr ())).val - 1
  let ψ' : (wGraph (m - 1)).subdivideEdge s(⟨k, by omega⟩, ⟨k + 1, by omega⟩) ≃g wGraph m :=
    (subdivideEdgeWGraphIso (m - 1) k (by omega)).trans (wGraphCastIso (by omega))
  have hψ' : ψ' (.inr ()) = φ (.inr ()) := Fin.ext <| by
    have hv : (ψ' (.inr ())).val = k + 1 := by
      change (wGraphCastIso (by omega)
        ((subdivideEdgeWGraphIso (m - 1) k (by omega)) (.inr ()))).val = k + 1
      rw [wGraphCastIso_val]; rfl
    rw [hv]; omega
  exact ⟨m - 1, iso_of_iso_subdivideEdge_of_map_inr hadj
    (by simp [wGraph_adj]; omega : (wGraph (m - 1)).Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩)
    (φ.trans ψ'.symm) (ψ'.symm_apply_eq.mpr hψ'.symm)⟩

private lemma adjSpectralRadius_cycleGraph (n : ℕ) (hn : 3 ≤ n) :
    (cycleGraph n).adjSpectralRadius = 2 := by
  match n with
  | m + 3 =>
    let v : Fin (m + 3) → ℝ := Function.const (Fin (m + 3)) 1
    have heig : (cycleGraph (m + 3)).adjMatrix ℝ *ᵥ v = (2 : ℝ) • v := by
      ext i; rw [adjMatrix_mulVec_const_apply, cycleGraph_degree_three_le]; simp [v]
    exact ((connected_cycleGraph_add_one (n := m + 2)).eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
      (fun _ ↦ zero_le_one) (fun h0 ↦ by have := congrFun h0 0; norm_num [v] at this) heig).symm

private lemma two_lt_adjSpectralRadius_of_cycle_with_high_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {n : ℕ} (hn : 3 ≤ n)
    (f : cycleGraph n →g G) (hf : Function.Injective f) {u : V} (hdu : 2 < G.degree u) :
    2 < G.adjSpectralRadius := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hnot_iso : ¬ (Function.Bijective f ∧
      ∀ a b : Fin n, (cycleGraph n).Adj a b ↔ G.Adj (f a) (f b)) := by
    rintro ⟨hbij, hadj⟩
    let iso : cycleGraph n ≃g G := ⟨Equiv.ofBijective f hbij, fun {a b} ↦ (hadj a b).symm⟩
    obtain ⟨i, hi⟩ := hbij.2 u
    have hdeg_eq : G.degree (iso i) = (cycleGraph n).degree i := iso.degree_eq i
    have hdeg_cyc : (cycleGraph n).degree i = 2 := by
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩; exact cycleGraph_degree_three_le
    rw [show iso i = u from hi, hdeg_cyc] at hdeg_eq; omega
  rw [← adjSpectralRadius_cycleGraph n hn]
  exact hG.adjSpectralRadius_lt_of_hom_injective_of_not_iso f hf hnot_iso

/-- If a connected finite simple graph `G` contains an internal cycle, then
`2 < G.adjSpectralRadius`. -/
theorem Connected.two_lt_adjSpectralRadius_of_isInternalCycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {u : V} {p : G.Walk u u}
    (hp : p.IsInternalCycle) : 2 < G.adjSpectralRadius := by
  obtain ⟨hcyc, hdu, _⟩ := (Walk.isInternalCycle_def G p).mp hp
  obtain ⟨f⟩ := (cycleGraph_isContained_iff hcyc.three_le_length).mpr ⟨u, p, hcyc, rfl⟩
  exact two_lt_adjSpectralRadius_of_cycle_with_high_degree hG hcyc.three_le_length f.toHom
    f.injective hdu

private def cycleGraphHomOfAdjChain {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (g : ℕ → V) (hadj_step : ∀ i : ℕ, i + 1 < n → G.Adj (g i) (g (i + 1)))
    (hadj_wrap : G.Adj (g (n - 1)) (g 0)) : cycleGraph n →g G where
  toFun i := g i.val
  map_rel' {a b} hab := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
    have step : ∀ u v : Fin (m + 3), u - v = 1 → G.Adj (g v.val) (g u.val) := fun u v huv ↦ by
      have hu : u = v + 1 := sub_eq_iff_eq_add'.mp huv
      by_cases hw : v.val + 1 = m + 3
      · rw [show u.val = 0 by rw [hu, Fin.val_add]; simp [show v.val = m + 2 by omega],
          show v.val = m + 2 by omega]; exact hadj_wrap
      · rw [show u.val = v.val + 1 by
          rw [hu, Fin.val_add]; simp only [Fin.val_one]; exact Nat.mod_eq_of_lt (by omega)]
        exact hadj_step v.val (by omega)
    rw [cycleGraph_adj] at hab
    rcases hab with h | h <;> [exact (step a b h).symm; exact step b a h]

/-- If a connected finite simple graph `G` is not isomorphic to any `wGraph m` ($W_{m+6}$) and
contains an internal path, then `2 < G.adjSpectralRadius`. -/
theorem Connected.two_lt_adjSpectralRadius_of_isInternalPath {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hW : ¬ G.IsWGraph)
    {u v : V} {p : G.Walk u v} (hp : p.IsInternalPath) : 2 < G.adjSpectralRadius := by
  classical
  obtain ⟨hpath, hlen, hdu, hdv, _⟩ := (Walk.isInternalPath_def G p).mp hp; set k : ℕ := p.length
  have hv1 : G.Adj u (p.getVert 1) := by
    simpa [Walk.getVert_zero] using p.adj_getVert_succ (i := 0) hlen
  have hvk1 : G.Adj (p.getVert (k - 1)) v := by
    have h := p.adj_getVert_succ (i := k - 1) (by omega)
    rwa [show k - 1 + 1 = k by omega, Walk.getVert_length] at h
  have hAu : 1 < ((G.neighborFinset u).erase (p.getVert 1)).card := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G u _).mpr hv1),
      G.card_neighborFinset_eq_degree]; omega
  have hBv : 1 < ((G.neighborFinset v).erase (p.getVert (k - 1))).card := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G v _).mpr hvk1.symm),
      G.card_neighborFinset_eq_degree]; omega
  obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ := Finset.one_lt_card.mp hAu
  obtain ⟨b₁, hb₁, b₂, hb₂, hb₁₂⟩ := Finset.one_lt_card.mp hBv
  rw [Finset.mem_erase, mem_neighborFinset] at ha₁ ha₂ hb₁ hb₂
  obtain ⟨ha₁_ne, ha₁_adj⟩ := ha₁; obtain ⟨ha₂_ne, ha₂_adj⟩ := ha₂
  obtain ⟨hb₁_ne, hb₁_adj⟩ := hb₁; obtain ⟨hb₂_ne, hb₂_adj⟩ := hb₂
  have hcycle_chord : ∀ (i j : ℕ), i + 2 ≤ j → j ≤ k →
      G.Adj (p.getVert j) (p.getVert i) → 2 < G.adjSpectralRadius := fun i j hij hjk hadj_ji ↦ by
    let f : cycleGraph (j - i + 1) →g G := cycleGraphHomOfAdjChain (n := j - i + 1) (by omega)
      (fun t ↦ p.getVert (i + t)) (fun t ht ↦ p.adj_getVert_succ (by omega))
      (by rw [show i + (j - i + 1 - 1) = j by omega, Nat.add_zero]; exact hadj_ji)
    have hinj : Function.Injective f := fun x y hxy ↦ Fin.ext <| by
      have := hpath.getVert_injOn (show i + x.val ∈ {m | m ≤ k} by simp; omega)
        (show i + y.val ∈ {m | m ≤ k} by simp; omega) hxy; omega
    exact two_lt_adjSpectralRadius_of_cycle_with_high_degree hG (by omega) f hinj hdu
  have hcycle_a : ∀ a : V, G.Adj u a → a ≠ p.getVert 1 → a ∈ p.support →
      2 < G.adjSpectralRadius := fun a hua hne ha_supp ↦ by
    obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha_supp
    have : j ≠ 0 := by rintro rfl; exact hua.ne (by simpa using hj_eq)
    have : j ≠ 1 := by rintro rfl; exact hne hj_eq.symm
    exact hcycle_chord 0 j (by omega) hj_le (by simpa [hj_eq, Walk.getVert_zero] using hua.symm)
  have hcycle_b : ∀ b : V, G.Adj v b → b ≠ p.getVert (k - 1) → b ∈ p.support →
      2 < G.adjSpectralRadius := fun b hvb hne hb_supp ↦ by
    obtain ⟨j, hj_eq, _⟩ := Walk.mem_support_iff_exists_getVert.mp hb_supp
    have : j ≠ k := by rintro rfl; exact hvb.ne (by simpa [k, Walk.getVert_length] using hj_eq)
    have : j ≠ k - 1 := by rintro rfl; exact hne hj_eq.symm
    exact hcycle_chord j k (by omega) le_rfl (by simpa [k, hj_eq, Walk.getVert_length] using hvb)
  by_cases ha₁_supp : a₁ ∈ p.support; · exact hcycle_a a₁ ha₁_adj ha₁_ne ha₁_supp
  by_cases ha₂_supp : a₂ ∈ p.support; · exact hcycle_a a₂ ha₂_adj ha₂_ne ha₂_supp
  by_cases hb₁_supp : b₁ ∈ p.support; · exact hcycle_b b₁ hb₁_adj hb₁_ne hb₁_supp
  by_cases hb₂_supp : b₂ ∈ p.support; · exact hcycle_b b₂ hb₂_adj hb₂_ne hb₂_supp
  have hcycle_shared : ∀ z : V, G.Adj u z → G.Adj v z → z ∉ p.support →
      2 < G.adjSpectralRadius := fun z huz hvz hz_not ↦ by
    let g : ℕ → V := fun i ↦ if i ≤ k then p.getVert i else z
    let f : cycleGraph (k + 2) →g G := cycleGraphHomOfAdjChain (n := k + 2) (by omega) g
      (fun i hi ↦ by
        dsimp only [g]; by_cases h1 : i + 1 ≤ k
        · rw [ite_eq_left (by omega : i ≤ k), ite_eq_left h1]; exact p.adj_getVert_succ (by omega)
        · have hik : i = k := by omega
          rw [ite_eq_left (by omega : i ≤ k), ite_eq_right h1, hik, Walk.getVert_length]; exact hvz)
      (by
        dsimp only [g]
        rw [ite_eq_right (by omega : ¬ k + 2 - 1 ≤ k), ite_eq_left (Nat.zero_le k),
          Walk.getVert_zero]; exact huz.symm)
    have hinj : Function.Injective f := fun x y hxy ↦ Fin.ext <| by
      change g x.val = g y.val at hxy; dsimp only [g] at hxy; split_ifs at hxy
      · exact hpath.getVert_injOn (by simp; omega) (by simp; omega) hxy
      · exact absurd (hxy ▸ p.getVert_mem_support _) hz_not
      · exact absurd (hxy.symm ▸ p.getVert_mem_support _) hz_not
      · omega
    exact two_lt_adjSpectralRadius_of_cycle_with_high_degree hG (by omega) f hinj hdu
  by_cases h11 : a₁ = b₁; · exact hcycle_shared a₁ ha₁_adj (h11 ▸ hb₁_adj) ha₁_supp
  by_cases h12 : a₁ = b₂; · exact hcycle_shared a₁ ha₁_adj (h12 ▸ hb₂_adj) ha₁_supp
  by_cases h21 : a₂ = b₁; · exact hcycle_shared a₂ ha₂_adj (h21 ▸ hb₁_adj) ha₂_supp
  by_cases h22 : a₂ = b₂; · exact hcycle_shared a₂ ha₂_adj (h22 ▸ hb₂_adj) ha₂_supp
  let m : ℕ := k - 1; have hm_eq : m + 1 = k := by omega
  let fFun : Fin (m + 6) → V := fun i ↦
    if i.val ≤ m + 1 then p.getVert i.val else if i.val = m + 2 then a₁
    else if i.val = m + 3 then a₂ else if i.val = m + 4 then b₁ else b₂
  have hf_inj : Function.Injective fFun := fun i j hij ↦ Fin.ext <| by
    have hi := i.isLt; have hj := j.isLt
    have hmi := p.getVert_mem_support i.val; have hmj := p.getVert_mem_support j.val
    dsimp only [fFun] at hij
    split_ifs at hij <;> first
      | exact hpath.getVert_injOn (by simp; omega) (by simp; omega) hij
      | (simp_all; done) | omega
  let f : wGraph m →g G :=
    { toFun := fFun
      map_rel' := fun {x y} hxy ↦ by
        rw [wGraph_adj] at hxy
        have hsp : ∀ q : Fin (m + 6), q.val ≤ m + 1 → fFun q = p.getVert q.val :=
          fun _ h ↦ ite_eq_left h
        have hm2 : ∀ q : Fin (m + 6), q.val = m + 2 → fFun q = a₁ := fun _ h ↦ by
          dsimp only [fFun]; rw [ite_eq_right (by omega), ite_eq_left h]
        have hm3 : ∀ q : Fin (m + 6), q.val = m + 3 → fFun q = a₂ := fun _ h ↦ by
          dsimp only [fFun]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
        have hm4 : ∀ q : Fin (m + 6), q.val = m + 4 → fFun q = b₁ := fun _ h ↦ by
          dsimp only [fFun]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left h]
        have hm5 : ∀ q : Fin (m + 6), q.val = m + 5 → fFun q = b₂ := fun _ _ ↦ by
          dsimp only [fFun]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hx0, hy⟩ | ⟨hy0, hx⟩ | ⟨hxm, hy⟩ | ⟨hym, hx⟩
        · rw [hsp x (by omega), hsp y h2, ← h1]; exact p.adj_getVert_succ (by omega)
        · rw [hsp x h2, hsp y (by omega), ← h1]; exact (p.adj_getVert_succ (by omega)).symm
        · rw [hsp x (by omega), hx0, Walk.getVert_zero]
          rcases hy with hy | hy <;> [rw [hm2 y hy]; rw [hm3 y hy]] <;> assumption
        · rw [hsp y (by omega), hy0, Walk.getVert_zero]
          rcases hx with hx | hx <;> [rw [hm2 x hx]; rw [hm3 x hx]] <;>
            [exact ha₁_adj.symm; exact ha₂_adj.symm]
        · rw [hsp x (by omega), hxm, hm_eq, Walk.getVert_length]
          rcases hy with hy | hy <;> [rw [hm4 y hy]; rw [hm5 y hy]] <;> assumption
        · rw [hsp y (by omega), hym, hm_eq, Walk.getVert_length]
          rcases hx with hx | hx <;> [rw [hm4 x hx]; rw [hm5 x hx]] <;>
            [exact hb₁_adj.symm; exact hb₂_adj.symm] }
  have hnot_iso : ¬ (Function.Bijective f ∧
      ∀ a b : Fin (m + 6), (wGraph m).Adj a b ↔ G.Adj (f a) (f b)) := by
    rintro ⟨hbij, hadj⟩; apply hW
    let iso : wGraph m ≃g G :=
      { toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := fun {a b} ↦ (hadj a b).symm }
    exact ⟨m, ⟨iso.symm⟩⟩
  rw [← adjSpectralRadius_wGraph m]
  exact hG.adjSpectralRadius_lt_of_hom_injective_of_not_iso f hf_inj hnot_iso

end WGraphSection

/-! ### 3. The Hoffman–Smith Theorem (1975) -/

section HoffmanSmith

private lemma adjSpectralRadius_lt_of_mulVec_le_and_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {w : V → ℝ}
    (hw_pos : ∀ z, 0 < w z) {ρ : ℝ} (hle : ∀ z, (G.adjMatrix ℝ *ᵥ w) z ≤ ρ * w z)
    (hlt : ∃ z₀, (G.adjMatrix ℝ *ᵥ w) z₀ < ρ * w z₀) : G.adjSpectralRadius < ρ := by
  have : Nonempty V := hG.nonempty
  obtain ⟨y, hy_pos, -, hy_eig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
  have hyw_pos : 0 < y ⬝ᵥ w := by
    obtain ⟨z₀⟩ := hG.nonempty; exact lt_of_lt_of_le (mul_pos (hy_pos z₀) (hw_pos z₀))
      (Finset.single_le_sum (fun z _ ↦ mul_nonneg (hy_pos z).le (hw_pos z).le) (Finset.mem_univ z₀))
  obtain ⟨z₀, hz₀⟩ := hlt
  have hsum_lt : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) < y ⬝ᵥ (ρ • w) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_lt_sum (fun z _ ↦ mul_le_mul_of_nonneg_left (hle z) (hy_pos z).le)
      ⟨z₀, Finset.mem_univ z₀, mul_lt_mul_of_pos_left (by linarith) (hy_pos z₀)⟩
  rw [(G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm, hy_eig, dotProduct_smul,
    smul_eq_mul, dotProduct_comm, show y ⬝ᵥ (ρ • w) = ρ * (y ⬝ᵥ w) by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ ↦ by ring] at hsum_lt
  exact lt_of_mul_lt_mul_right hsum_lt hyw_pos.le

private lemma subdivideEdge_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b)
    [DecidableRel (G.subdivideEdge s(a, b)).Adj] (w : V ⊕ Unit → ℝ) :
    ((G.subdivideEdge s(a, b)).adjMatrix ℝ *ᵥ w) (.inr ()) = w (.inl a) + w (.inl b) ∧
      ((G.subdivideEdge s(a, b)).adjMatrix ℝ *ᵥ w) (.inl a) =
        (∑ z ∈ (G.neighborFinset a).erase b, w (.inl z)) + w (.inr ()) ∧
      ((G.subdivideEdge s(a, b)).adjMatrix ℝ *ᵥ w) (.inl b) =
        (∑ z ∈ (G.neighborFinset b).erase a, w (.inl z)) + w (.inr ()) ∧
      (∀ u : V, u ≠ a → u ≠ b →
        ((G.subdivideEdge s(a, b)).adjMatrix ℝ *ᵥ w) (.inl u) =
          ∑ z ∈ G.neighborFinset u, w (.inl z)) := by
  have sum_inl_eq : ∀ u : V, ∀ s : Finset V,
      (∀ z : V, (G.Adj u z ∧ s(u, z) ≠ s(a, b)) ↔ z ∈ s) →
      (∑ z : V, if (G.subdivideEdge s(a, b)).Adj (.inl u) (.inl z) then w (.inl z) else 0) =
        ∑ z ∈ s, w (.inl z) := fun u s hs ↦ by
    rw [← Finset.sum_filter]; exact Finset.sum_bij (fun z _ ↦ z)
      (fun z hz ↦ (hs z).mp ((subdivideEdge_adj_inl_inl ..).mp (Finset.mem_filter.mp hz).2))
      (fun _ _ _ _ h ↦ h) (fun z hz ↦ ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z,
        (subdivideEdge_adj_inl_inl ..).mpr ((hs z).mpr hz)⟩, rfl⟩) (fun _ _ ↦ rfl)
  have hmem_ep : ∀ {x y : V}, G.Adj x y → s(x, y) = s(a, b) → ∀ z : V,
      (G.Adj x z ∧ s(x, z) ≠ s(a, b)) ↔ z ∈ (G.neighborFinset x).erase y := fun hxy he z ↦ by
    rw [Finset.mem_erase, mem_neighborFinset]
    refine ⟨fun ⟨h, hne⟩ ↦ ⟨fun hz ↦ hne (he ▸ hz ▸ rfl), h⟩, fun ⟨hne, h⟩ ↦ ⟨h, fun heq ↦ ?_⟩⟩
    rw [← he, Sym2.eq_iff] at heq; rcases heq with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
  have hmem_u : ∀ u : V, u ≠ a → u ≠ b → ∀ z : V,
      (G.Adj u z ∧ s(u, z) ≠ s(a, b)) ↔ z ∈ G.neighborFinset u := fun u hua hub z ↦ by
    rw [mem_neighborFinset]; refine ⟨fun h ↦ h.1, fun huz ↦ ⟨huz, fun heq ↦ ?_⟩⟩
    rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hua h1; exact hub h1]
  refine ⟨?_, ?_, ?_, fun u hua hub ↦ ?_⟩
  · simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, ite_mul, one_mul, zero_mul,
      Fintype.sum_sum_type, Fintype.sum_unique, subdivideEdge_adj_inr_inl,
      subdivideEdge_adj_inr_inr, Sym2.mem_iff, ↓reduceIte, add_zero]
    rw [show (∑ z : V, if z = a ∨ z = b then w (.inl z) else 0) =
        ∑ z ∈ ({a, b} : Finset V), w (.inl z) by
      rw [← Finset.sum_filter]; exact Finset.sum_bij (fun z _ ↦ z) (fun z hz ↦ by simpa using hz)
        (fun _ _ _ _ h ↦ h) (fun z hz ↦ ⟨z, by simpa using hz, rfl⟩) (fun _ _ ↦ rfl),
      Finset.sum_pair hab.ne]
  · simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, ite_mul, one_mul, zero_mul,
      Fintype.sum_sum_type, Fintype.sum_unique]
    rw [sum_inl_eq a _ (hmem_ep hab rfl),
      ite_eq_left ((subdivideEdge_adj_inl_inr ..).mpr (Sym2.mem_mk_left a b))]
  · simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, ite_mul, one_mul, zero_mul,
      Fintype.sum_sum_type, Fintype.sum_unique]
    rw [sum_inl_eq b _ (hmem_ep hab.symm Sym2.eq_swap),
      ite_eq_left ((subdivideEdge_adj_inl_inr ..).mpr (Sym2.mem_mk_right a b))]
  · simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, ite_mul, one_mul, zero_mul,
      Fintype.sum_sum_type, Fintype.sum_unique]
    rw [sum_inl_eq u _ (hmem_u u hua hub),
      ite_eq_right (mt (subdivideEdge_adj_inl_inr ..).mp (by simp [Sym2.mem_iff, hua, hub])),
      add_zero]

private lemma adjSpectralRadius_subdivideEdge_lt_endpoint {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (h2 : 2 < G.adjSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ z, 0 < x z)
    (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) {a b : V} (hab : G.Adj a b)
    (hda : 2 < G.degree a) (hxle : x a ≤ x b) [DecidableRel (G.subdivideEdge s(a, b)).Adj] :
    (G.subdivideEdge s(a, b)).adjSpectralRadius < G.adjSpectralRadius := by
  classical
  set ρ := G.adjSpectralRadius; let G' := G.subdivideEdge s(a, b)
  let s : Finset V := (G.neighborFinset a).erase b; let S : ℝ := ∑ l ∈ s, x l
  have hb_mem : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hab
  have hs_card : 2 ≤ s.card := by
    rw [Finset.card_erase_of_mem hb_mem, G.card_neighborFinset_eq_degree]; omega
  have hrow : ∀ z, ∑ l ∈ G.neighborFinset z, x l = ρ * x z := fun z ↦ by
    simpa [adjMatrix_mulVec_apply] using congrFun heig z
  have hS_add : S + x b = ρ * x a := by
    simpa [S, s, hrow a] using Finset.sum_erase_add (G.neighborFinset a) x hb_mem
  have h2xa_le : 2 * x a ≤ ρ * S := by
    have hterm : ∀ l ∈ s, x a ≤ ρ * x l := fun l hl ↦ by
      have hla : a ∈ G.neighborFinset l := (mem_neighborFinset G l a).mpr
        ((mem_neighborFinset G a l).mp (Finset.mem_of_mem_erase hl)).symm
      rw [← hrow l]; exact Finset.single_le_sum (fun r _ ↦ (hx_pos r).le) hla
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs_card) (hx_pos a).le) hsum
  have hS_pos : 0 < S := by nlinarith [hx_pos a]
  let w : V ⊕ Unit → ℝ := fun | .inl z => if z = a then min (x a) S else x z | .inr () => x a
  have hw_pos : ∀ z, 0 < w z := by
    rintro (z | ⟨⟩)
    · dsimp only [w]; split_ifs; exacts [lt_min (hx_pos a) hS_pos, hx_pos z]
    · exact hx_pos a
  have hw_ne : ∀ z, z ≠ a → w (.inl z) = x z := fun z hz ↦ by dsimp only [w]; rw [ite_eq_right hz]
  obtain ⟨hmul_inr_raw, hmul_a_raw, hmul_b_raw, hmul_u_raw⟩ := subdivideEdge_mulVec_apply hab w
  have hmul_a : (G'.adjMatrix ℝ *ᵥ w) (.inl a) = S + x a := by
    rw [hmul_a_raw]; congr 1
    exact Finset.sum_congr rfl fun l hl ↦ hw_ne l fun heq ↦
      G.loopless.irrefl a (heq ▸ (mem_neighborFinset G a l).mp (Finset.mem_of_mem_erase hl))
  have hmul_b : (G'.adjMatrix ℝ *ᵥ w) (.inl b) = ρ * x b := by
    rw [hmul_b_raw, show w (.inr ()) = x a from rfl,
      Finset.sum_congr rfl (fun l hl ↦ hw_ne l (Finset.ne_of_mem_erase hl)),
      Finset.sum_erase_add (G.neighborFinset b) x ((mem_neighborFinset G b a).mpr hab.symm), hrow b]
  have hmul_inr : (G'.adjMatrix ℝ *ᵥ w) (.inr ()) = min (x a) S + x b := by
    rw [hmul_inr_raw, hw_ne b hab.ne.symm]; simp [w]
  have hxa_add_S_lt : x a + S < ρ * S := by
    have : 0 < ρ * (ρ * S - (x a + S)) := by nlinarith [hx_pos a]
    nlinarith
  have hle : ∀ z, (G'.adjMatrix ℝ *ᵥ w) z ≤ ρ * w z := by
    rintro (u | ⟨⟩)
    · by_cases hua : u = a
      · subst hua; rw [hmul_a]; dsimp only [w]
        rw [ite_eq_left rfl, mul_min_of_nonneg _ _ (by linarith)]
        exact le_min (by linarith) (by linarith)
      · by_cases hub : u = b
        · subst hub; rw [hmul_b, hw_ne u hua]
        · rw [hmul_u_raw u hua hub, hw_ne u hua, ← hrow u]
          refine Finset.sum_le_sum fun l _ ↦ ?_
          dsimp only [w]; split_ifs with hl; exacts [hl ▸ min_le_left (x a) S, le_rfl]
    · rw [hmul_inr]; change min (x a) S + x b ≤ ρ * x a; linarith [min_le_right (x a) S]
  have hlt : ∃ z₀, (G'.adjMatrix ℝ *ᵥ w) z₀ < ρ * w z₀ := by
    rcases lt_trichotomy (x a) S with hlt | heq | hgt
    · refine ⟨.inr (), ?_⟩; rw [hmul_inr]; change min (x a) S + x b < ρ * x a
      rw [min_eq_left hlt.le]; linarith
    · refine ⟨.inl a, ?_⟩; rw [hmul_a]; dsimp only [w]
      rw [ite_eq_left rfl, min_eq_left heq.le]; nlinarith [hx_pos a]
    · refine ⟨.inl a, ?_⟩; rw [hmul_a]; dsimp only [w]
      rw [ite_eq_left rfl, min_eq_right hgt.le]; linarith
  exact adjSpectralRadius_lt_of_mulVec_le_and_lt (hG.subdivideEdge hab) hw_pos hle hlt

private lemma adjSpectralRadius_subdivideEdge_lt_interior {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (h2 : 2 < G.adjSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ z, 0 < x z)
    (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) {c a b : V}
    (hca : G.Adj c a) (hab : G.Adj a b) (hcb : c ≠ b) (hda : G.degree a = 2)
    (hxac : x a ≤ x c) (hxab : x a ≤ x b) [DecidableRel (G.subdivideEdge s(a, b)).Adj] :
    (G.subdivideEdge s(a, b)).adjSpectralRadius < G.adjSpectralRadius := by
  classical
  set ρ := G.adjSpectralRadius; let G' := G.subdivideEdge s(a, b)
  have hrow : ∀ z, ∑ l ∈ G.neighborFinset z, x l = ρ * x z := fun z ↦ by
    simpa [adjMatrix_mulVec_apply] using congrFun heig z
  have hnbr_a : G.neighborFinset a = {c, b} := by
    ext l; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hal ↦ adj_eq_or_eq_of_degree_two hca hab hcb hda hal.symm,
      fun h ↦ by rcases h with rfl | rfl; exacts [hca.symm, hab]⟩
  have hxa_eq : x c + x b = ρ * x a := by simpa [hnbr_a, Finset.sum_pair hcb] using hrow a
  have herase_a : (G.neighborFinset a).erase b = {c} := by
    rw [hnbr_a, Finset.pair_comm, Finset.erase_insert (by simp [hcb.symm])]
  let w : V ⊕ Unit → ℝ := fun | .inl z => x z | .inr () => x a
  have hw_pos : ∀ z, 0 < w z := by rintro (z | ⟨⟩) <;> exact hx_pos _
  obtain ⟨hmul_inr_raw, hmul_a_raw, hmul_b_raw, hmul_u_raw⟩ := subdivideEdge_mulVec_apply hab w
  have hmul_a : (G'.adjMatrix ℝ *ᵥ w) (.inl a) = x c + x a := by
    rw [hmul_a_raw, herase_a, Finset.sum_singleton]
  have hmul_b : (G'.adjMatrix ℝ *ᵥ w) (.inl b) = ρ * x b := by
    rw [hmul_b_raw, show w (.inr ()) = x a from rfl,
      show ∑ z ∈ (G.neighborFinset b).erase a, w (.inl z) =
        ∑ z ∈ (G.neighborFinset b).erase a, x z from rfl,
      Finset.sum_erase_add (G.neighborFinset b) x ((mem_neighborFinset G b a).mpr hab.symm), hrow b]
  have hle : ∀ z, (G'.adjMatrix ℝ *ᵥ w) z ≤ ρ * w z := by
    rintro (u | ⟨⟩)
    · by_cases hua : u = a
      · subst hua; rw [hmul_a]; change x c + x u ≤ ρ * x u; linarith
      · by_cases hub : u = b
        · subst hub; rw [hmul_b]
        · rw [hmul_u_raw u hua hub]; change ∑ l ∈ G.neighborFinset u, x l ≤ ρ * x u; rw [hrow u]
    · rw [hmul_inr_raw]; change x a + x b ≤ ρ * x a; linarith
  have hlt : ∃ z₀, (G'.adjMatrix ℝ *ᵥ w) z₀ < ρ * w z₀ := by
    rcases lt_or_eq_of_le hxac with hlt | heq
    · refine ⟨.inr (), ?_⟩; rw [hmul_inr_raw]; change x a + x b < ρ * x a; linarith
    · refine ⟨.inl a, ?_⟩; rw [hmul_a]; change x c + x a < ρ * x a; nlinarith [hx_pos a]
  exact adjSpectralRadius_lt_of_mulVec_le_and_lt (hG.subdivideEdge hab) hw_pos hle hlt

private lemma getVert_edge_mem_edges {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) (i : ℕ), i < p.length → s(p.getVert i, p.getVert (i + 1)) ∈ p.edges
  | _, _, .cons _ _, 0, _ => by simp
  | _, _, .cons _ q, i + 1, hi => by
    simp only [Walk.getVert_cons_succ, Walk.edges_cons, List.mem_cons]
    exact Or.inr (getVert_edge_mem_edges q i (by simpa using hi))

private lemma adjSpectralRadius_subdivideEdge_lt_of_walk {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (h2 : 2 < G.adjSpectralRadius)
    {u v : V} (p : G.Walk u v) (hlen : 1 ≤ p.length)
    (hdu : 2 < G.degree (p.getVert 0)) (hdv : 2 < G.degree (p.getVert p.length))
    (hint : ∀ i : ℕ, 0 < i → i < p.length → G.degree (p.getVert i) = 2)
    (hne : ∀ i : ℕ, 0 < i → i < p.length → p.getVert (i - 1) ≠ p.getVert (i + 1))
    (hiso : ∀ e₁ ∈ p.edges, ∀ e₂ ∈ p.edges, Nonempty (G.subdivideEdge e₁ ≃g G.subdivideEdge e₂))
    {e : Sym2 V} (he : e ∈ p.edges) [DecidableRel (G.subdivideEdge e).Adj] :
    (G.subdivideEdge e).adjSpectralRadius < G.adjSpectralRadius := by
  classical
  obtain ⟨x, hx_pos, -, heig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
  obtain ⟨m, -, hm_min⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin (p.length + 1) ↦ x (p.getVert i.val)) Finset.univ_nonempty
  have hm_le : ∀ j : ℕ, j ≤ p.length → x (p.getVert m.val) ≤ x (p.getVert j) :=
    fun j hj ↦ hm_min ⟨j, by omega⟩ (Finset.mem_univ _)
  by_cases hm0 : m.val = 0
  · obtain ⟨φ⟩ := hiso e he s(p.getVert 0, p.getVert 1) (getVert_edge_mem_edges p 0 hlen)
    have h01 : x (p.getVert 0) ≤ x (p.getVert 1) := by rw [← hm0]; exact hm_le 1 hlen
    simpa [φ.adjSpectralRadius_eq] using adjSpectralRadius_subdivideEdge_lt_endpoint hG h2
      hx_pos heig (p.adj_getVert_succ (i := 0) hlen) hdu h01
  · by_cases hml : m.val = p.length
    · have he' : s(p.getVert p.length, p.getVert (p.length - 1)) ∈ p.edges := by
        rw [Sym2.eq_swap]; simpa [show p.length - 1 + 1 = p.length by omega] using
          getVert_edge_mem_edges p (p.length - 1) (by omega)
      obtain ⟨φ⟩ := hiso e he _ he'
      have hadj : G.Adj (p.getVert p.length) (p.getVert (p.length - 1)) := by
        have h := p.adj_getVert_succ (i := p.length - 1) (by omega)
        rw [show p.length - 1 + 1 = p.length by omega] at h; exact h.symm
      simpa [φ.adjSpectralRadius_eq] using adjSpectralRadius_subdivideEdge_lt_endpoint hG h2
        hx_pos heig hadj hdv (by nth_rw 1 [← hml]; exact hm_le (p.length - 1) (by omega))
    · have hm_lt : m.val < p.length := by omega
      obtain ⟨φ⟩ := hiso e he s(p.getVert m.val, p.getVert (m.val + 1))
        (getVert_edge_mem_edges p m.val hm_lt)
      have hca : G.Adj (p.getVert (m.val - 1)) (p.getVert m.val) := by
        have h := p.adj_getVert_succ (i := m.val - 1) (by omega)
        rwa [show m.val - 1 + 1 = m.val by omega] at h
      simpa [φ.adjSpectralRadius_eq] using adjSpectralRadius_subdivideEdge_lt_interior hG h2
        hx_pos heig hca (p.adj_getVert_succ hm_lt) (hne m.val (by omega) hm_lt)
        (hint m.val (by omega) hm_lt) (hm_le (m.val - 1) (by omega)) (hm_le (m.val + 1) (by omega))

/-- **Hoffman–Smith Theorem (1975), internal-path case**: if `G` is a connected finite simple
graph not isomorphic to any `wGraph m` ($W_{m+6}$) and `e` is an edge on an internal path `p` of
`G`, then subdividing `e` strictly decreases the adjacency spectral radius:
`(G.subdivideEdge e).adjSpectralRadius < G.adjSpectralRadius`. -/
theorem Connected.adjSpectralRadius_subdivideEdge_lt_of_isInternalPath {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hW : ¬ G.IsWGraph)
    {u v : V} {p : G.Walk u v} (hp : p.IsInternalPath) {e : Sym2 V} (he : e ∈ p.edges)
    [DecidableRel (G.subdivideEdge e).Adj] :
    (G.subdivideEdge e).adjSpectralRadius < G.adjSpectralRadius := by
  have h2 := hG.two_lt_adjSpectralRadius_of_isInternalPath hW hp
  obtain ⟨hpath, hlen, hdu, hdv, hint⟩ := (Walk.isInternalPath_def G p).mp hp
  refine adjSpectralRadius_subdivideEdge_lt_of_walk hG h2 p hlen (by rwa [Walk.getVert_zero])
    (by rwa [Walk.getVert_length]) hint (fun k hk0 hkl heq ↦ ?_)
    (fun _ he₁ _ he₂ ↦ iso_subdivideEdge_of_mem_edges_isInternalPath hp he₁ he₂) he
  have := hpath.getVert_injOn (show k - 1 ∈ {m | m ≤ p.length} by simp; omega)
    (show k + 1 ∈ {m | m ≤ p.length} by simp; omega) heq; omega

/-- **Hoffman–Smith Theorem (1975), internal-cycle case**: if `G` is a connected finite simple
graph and `e` is an edge on an internal cycle `p` of `G`, then subdividing `e` strictly decreases
the adjacency spectral radius: `(G.subdivideEdge e).adjSpectralRadius < G.adjSpectralRadius`. -/
theorem Connected.adjSpectralRadius_subdivideEdge_lt_of_isInternalCycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {u : V} {p : G.Walk u u} (hp : p.IsInternalCycle) {e : Sym2 V} (he : e ∈ p.edges)
    [DecidableRel (G.subdivideEdge e).Adj] :
    (G.subdivideEdge e).adjSpectralRadius < G.adjSpectralRadius := by
  have h2 := hG.two_lt_adjSpectralRadius_of_isInternalCycle hp
  obtain ⟨hcyc, hdu, hint⟩ := (Walk.isInternalCycle_def G p).mp hp
  exact adjSpectralRadius_subdivideEdge_lt_of_walk hG h2 p (by have := hcyc.three_le_length; omega)
    (by rwa [Walk.getVert_zero]) (by rwa [Walk.getVert_length]) hint
    (fun k _ hkl ↦ hcyc.getVert_sub_one_ne_getVert_add_one hkl.le)
    (fun _ he₁ _ he₂ ↦ iso_subdivideEdge_of_mem_edges_isInternalCycle hp he₁ he₂) he

/-- **Hoffman–Smith Theorem (1975)**: if `G` is a connected finite simple graph not isomorphic to
any `wGraph m` ($W_{m+6}$) and `e` lies on an internal path or internal cycle of `G`, then
`(G.subdivideEdge e).adjSpectralRadius < G.adjSpectralRadius`. -/
theorem Connected.adjSpectralRadius_subdivideEdge_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hW : ¬ G.IsWGraph) {e : Sym2 V}
    (he : (∃ (u v : V) (p : G.Walk u v), p.IsInternalPath ∧ e ∈ p.edges) ∨
      (∃ (u : V) (p : G.Walk u u), p.IsInternalCycle ∧ e ∈ p.edges))
    [DecidableRel (G.subdivideEdge e).Adj] :
    (G.subdivideEdge e).adjSpectralRadius < G.adjSpectralRadius := by
  rcases he with ⟨u, v, p, hp, hmem⟩ | ⟨u, p, hp, hmem⟩
  · exact hG.adjSpectralRadius_subdivideEdge_lt_of_isInternalPath hW hp hmem
  · exact hG.adjSpectralRadius_subdivideEdge_lt_of_isInternalCycle hp hmem

private lemma adj_of_mem_edges {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b) {u v : V}, s(u, v) ∈ p.edges → G.Adj u v
  | _, _, .cons hadj q, u, v, hmem => by
    simp only [Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at hmem
    rcases hmem with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hq <;>
      [exact hadj; exact hadj.symm; exact adj_of_mem_edges q hq]

private lemma degree_subdivideEdge_inl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) (z : V) :
    (G.subdivideEdge s(u, v)).degree (.inl z) = G.degree z := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun a _ ↦ match a with | .inl w => w | .inr _ => if z = u then v else u) ?_ ?_ ?_
  · rintro (w | ⟨⟩) hw
    · rw [mem_neighborFinset, subdivideEdge_adj_inl_inl] at hw
      exact (mem_neighborFinset G z w).mpr hw.1
    · rw [mem_neighborFinset, subdivideEdge_adj_inl_inr, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · simp [mem_neighborFinset, huv]
      · by_cases hzu : z = u
        · exact False.elim (huv.ne hzu.symm)
        · simp [mem_neighborFinset, hzu, huv.symm]
  · rintro (x | ⟨⟩) hx (y | ⟨⟩) hy hxy
    · simpa using hxy
    · rw [mem_neighborFinset, subdivideEdge_adj_inl_inl] at hx
      rw [mem_neighborFinset, subdivideEdge_adj_inl_inr, Sym2.mem_iff] at hy
      dsimp only at hxy; rcases hy with rfl | rfl <;> simp_all [Sym2.eq_swap]
    · rw [mem_neighborFinset, subdivideEdge_adj_inl_inr, Sym2.mem_iff] at hx
      rw [mem_neighborFinset, subdivideEdge_adj_inl_inl] at hy
      dsimp only at hxy; rcases hx with rfl | rfl <;> simp_all [Sym2.eq_swap]
    · rfl
  · intro w hw; rw [mem_neighborFinset] at hw; by_cases heq : s(z, w) = s(u, v)
    · rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨.inr (), (mem_neighborFinset _ _ _).mpr (by simp [Sym2.mem_iff]), by simp⟩
      · exact ⟨.inr (), (mem_neighborFinset _ _ _).mpr (by simp [Sym2.mem_iff]),
          by simp [huv.ne.symm]⟩
    · exact ⟨.inl w, (mem_neighborFinset _ _ _).mpr ((subdivideEdge_adj_inl_inl ..).mpr ⟨hw, heq⟩),
        rfl⟩

private lemma degree_subdivideEdge_inr {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.subdivideEdge s(u, v)).degree (.inr ()) = 2 := by
  have hnbr : (G.subdivideEdge s(u, v)).neighborFinset (.inr ()) = {.inl u, .inl v} := by
    ext a; cases a with | inl w => simp [mem_neighborFinset, Sym2.mem_iff] | inr p => cases p; simp
  rw [← card_neighborFinset_eq_degree, hnbr, Finset.card_pair (by simp [huv.ne])]

private def liftWalkSubdivideEdge {V : Type*} [DecidableEq V] {G : SimpleGraph V} (u v : V) :
    ∀ {a b : V}, G.Walk a b → (G.subdivideEdge s(u, v)).Walk (.inl a) (.inl b)
  | _, _, .nil => .nil
  | x, _, .cons (v := y) hadj q => if h : s(x, y) = s(u, v) then
        Walk.cons ((subdivideEdge_adj_inl_inr G s(u, v) x ()).mpr (h ▸ Sym2.mem_mk_left x y))
          (Walk.cons ((subdivideEdge_adj_inr_inl G s(u, v) () y).mpr (h ▸ Sym2.mem_mk_right x y))
            (liftWalkSubdivideEdge u v q))
      else Walk.cons ((subdivideEdge_adj_inl_inl G s(u, v) x y).mpr ⟨hadj, h⟩)
          (liftWalkSubdivideEdge u v q)

private lemma liftWalkSubdivideEdge_props {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (u v : V) : ∀ {a b : V} (p : G.Walk a b),
      (∀ w : V, Sum.inl w ∈ (liftWalkSubdivideEdge u v p).support → w ∈ p.support) ∧
      (s(u, v) ∉ p.edges →
        (liftWalkSubdivideEdge u v p).support = p.support.map Sum.inl ∧
        (liftWalkSubdivideEdge u v p).edges = p.edges.map (Sym2.map Sum.inl)) ∧
      (s(u, v) ∈ p.edges → s(.inl u, .inr ()) ∈ (liftWalkSubdivideEdge u v p).edges) ∧
      (p.length ≤ (liftWalkSubdivideEdge u v p).length) := by
  intro a b p; induction p with
  | nil => simp [liftWalkSubdivideEdge]
  | @cons x y z hadj q ih =>
    rcases ih with ⟨ih_supp, ih_not, ih_mem, ih_len⟩; unfold liftWalkSubdivideEdge; split_ifs with h
    · have hnotin : s(u, v) ∈ (Walk.cons hadj q).edges := by simp [h.symm]
      refine ⟨fun w hw ↦ ?_, fun hn ↦ absurd hnotin hn, fun _ ↦ ?_, by simp; omega⟩
      · simp only [Walk.support_cons, List.mem_cons, Sum.inl.injEq] at hw
        rcases hw with rfl | hq
        · simp
        · exact List.mem_cons_of_mem _ (ih_supp w (by simpa using hq))
      · simp only [Walk.edges_cons, List.mem_cons]; simp only [Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          [exact Or.inl rfl; exact Or.inr (Or.inl Sym2.eq_swap)]
    · refine ⟨fun w hw ↦ ?_, fun hn ↦ ?_, fun hm ↦ ?_, by simp; omega⟩
      · simp only [Walk.support_cons, List.mem_cons, Sum.inl.injEq] at hw
        rcases hw with rfl | hq <;> [simp; exact List.mem_cons_of_mem _ (ih_supp w hq)]
      · obtain ⟨hs, he⟩ := ih_not (fun hm ↦ hn (by simp [hm])); simp [hs, he]
      · simp only [Walk.edges_cons, List.mem_cons] at hm ⊢
        exact Or.inr (ih_mem (hm.resolve_left (fun heq ↦ h heq.symm)))

private lemma liftWalkSubdivideEdge_not_mem_map {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (u v : V) : ∀ {a b : V} (p : G.Walk a b) {e : Sym2 V},
      e ∉ p.edges → Sym2.map Sum.inl e ∉ (liftWalkSubdivideEdge u v p).edges := by
  intro a b p e he hmem; induction p with
  | nil => simp [liftWalkSubdivideEdge] at hmem
  | @cons x y z hadj q ih =>
    unfold liftWalkSubdivideEdge at hmem; split_ifs at hmem with h
    · simp only [Walk.edges_cons, List.mem_cons] at hmem; rcases hmem with h1 | h1 | hq
      · have h' : Sum.inr () ∈ Sym2.map Sum.inl e := h1 ▸ Sym2.mem_mk_right _ _; simp at h'
      · have h' : Sum.inr () ∈ Sym2.map Sum.inl e := h1 ▸ Sym2.mem_mk_left _ _; simp at h'
      · exact ih (fun hm ↦ he (by simp [hm])) hq
    · simp only [Walk.edges_cons, List.mem_cons] at hmem; rcases hmem with h1 | hq
      · have h1' : Sym2.map Sum.inl e = Sym2.map Sum.inl s(x, y) := h1
        rw [Sym2.map.injective Sum.inl_injective h1'] at he; exact he (by simp)
      · exact ih (fun hm ↦ he (by simp [hm])) hq

private lemma liftWalkSubdivideEdge_isPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (u v : V) : ∀ {a b : V} {p : G.Walk a b}, p.IsPath → (liftWalkSubdivideEdge u v p).IsPath := by
  intro a b p hp; induction p with
  | nil => simp [liftWalkSubdivideEdge]
  | @cons x y z hadj q ih =>
    have hq_path : q.IsPath := hp.of_cons
    have hx_not : x ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
    unfold liftWalkSubdivideEdge; split_ifs with h
    · obtain ⟨hs, _⟩ := (liftWalkSubdivideEdge_props u v q).2.1
        (h ▸ (List.nodup_cons.mp hp.isTrail.edges_nodup).1)
      rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, hs]
      exact List.nodup_cons.mpr ⟨by simp [hx_not],
        List.nodup_cons.mpr ⟨by simp, hq_path.support_nodup.map Sum.inl_injective⟩⟩
    · rw [Walk.isPath_def, Walk.support_cons]
      exact List.nodup_cons.mpr ⟨fun hinl ↦ hx_not ((liftWalkSubdivideEdge_props u v q).1 x hinl),
        (ih hq_path).support_nodup⟩

private lemma liftWalkSubdivideEdge_isCycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (u v : V) {a : V} {p : G.Walk a a} (hp : p.IsCycle) :
    (liftWalkSubdivideEdge u v p).IsCycle := by
  cases p with
  | nil => exact absurd Walk.Nil.nil hp.not_nil
  | @cons _ y _ hadj q =>
    have hq_path : q.IsPath := by simpa using hp.isPath_tail
    have hnd_e : (s(a, y) :: q.edges).Nodup := hp.isTrail.edges_nodup
    have hadj_not : s(a, y) ∉ q.edges := (List.nodup_cons.mp hnd_e).1
    unfold liftWalkSubdivideEdge; split_ifs with h
    · obtain ⟨hs, he⟩ := (liftWalkSubdivideEdge_props u v q).2.1 (h ▸ hadj_not)
      have hne_s : s(Sum.inl a, Sum.inr ()) ≠ s(Sum.inr (), Sum.inl y) := fun heq ↦ by
        rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all [hadj.ne]
      have hnot_inr : ∀ {w : V},
          s(.inl w, .inr ()) ∉ List.map (Sym2.map Sum.inl) q.edges := fun {w} hm ↦ by
        rcases List.mem_map.mp hm with ⟨e', _, he'⟩
        have : Sum.inr () ∈ Sym2.map Sum.inl e' := he' ▸ Sym2.mem_mk_right _ _; simp at this
      have hedges_nd : (Walk.cons ((subdivideEdge_adj_inl_inr G s(u, v) a ()).mpr
          (h ▸ Sym2.mem_mk_left a y)) (Walk.cons ((subdivideEdge_adj_inr_inl G s(u, v) () y).mpr
          (h ▸ Sym2.mem_mk_right a y)) (liftWalkSubdivideEdge u v q))).edges.Nodup := by
        simp only [Walk.edges_cons, he, List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨hne_s, hnot_inr⟩, ⟨fun hm ↦ by rw [Sym2.eq_swap] at hm; exact hnot_inr hm,
          (List.nodup_cons.mp hnd_e).2.map (Sym2.map.injective Sum.inl_injective)⟩⟩
      refine ⟨⟨⟨hedges_nd⟩, by simp⟩, ?_⟩
      simp only [Walk.support_cons, List.tail_cons, hs, List.nodup_cons, List.mem_map,
        not_exists, not_and]
      exact ⟨fun x _ hx ↦ Sum.inl_ne_inr hx, hq_path.support_nodup.map Sum.inl_injective⟩
    · have hq_lift := liftWalkSubdivideEdge_isPath u v hq_path
      have hedges_nd : (Walk.cons ((subdivideEdge_adj_inl_inl G s(u, v) a y).mpr ⟨hadj, h⟩)
          (liftWalkSubdivideEdge u v q)).edges.Nodup := by
        simp only [Walk.edges_cons, List.nodup_cons]
        exact ⟨liftWalkSubdivideEdge_not_mem_map u v q hadj_not, hq_lift.isTrail.edges_nodup⟩
      exact ⟨⟨⟨hedges_nd⟩, by simp⟩, by simpa using hq_lift.support_nodup⟩

private lemma liftWalkSubdivideEdge_interior_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v a b : V} (hadj : G.Adj u v) (p : G.Walk a b)
    (hint : ∀ j : ℕ, 0 < j → j < p.length → G.degree (p.getVert j) = 2)
    (hstart : ∀ i : ℕ, 0 < i → i < (liftWalkSubdivideEdge u v p).length →
      (liftWalkSubdivideEdge u v p).getVert i ≠ .inl a)
    (hend : ∀ i : ℕ, 0 < i → i < (liftWalkSubdivideEdge u v p).length →
      (liftWalkSubdivideEdge u v p).getVert i ≠ .inl b) :
    ∀ i : ℕ, 0 < i → i < (liftWalkSubdivideEdge u v p).length →
      (G.subdivideEdge s(u, v)).degree ((liftWalkSubdivideEdge u v p).getVert i) = 2 := by
  intro i hi0 hil; rcases hzi : (liftWalkSubdivideEdge u v p).getVert i with z | ⟨⟩
  · obtain ⟨j, hj_eq, _⟩ := Walk.mem_support_iff_exists_getVert.mp
      ((liftWalkSubdivideEdge_props u v p).1 z (hzi ▸ Walk.getVert_mem_support _ i))
    have hj0 : 0 < j := by
      by_contra h0; have hjz : j = 0 := by omega
      exact hstart i hi0 hil (by rw [hzi, ← hj_eq, hjz, Walk.getVert_zero])
    have hjl : j < p.length := by
      by_contra hlt; have hjz : j = p.length := by omega
      exact hend i hi0 hil (by rw [hzi, ← hj_eq, hjz, Walk.getVert_length])
    rw [degree_subdivideEdge_inl hadj, ← hj_eq]; exact hint j hj0 hjl
  · exact degree_subdivideEdge_inr hadj

/-- **Hoffman–Smith Theorem (1975), twice-subdivision corollary**: if `G` is a connected finite
simple graph not isomorphic to any `wGraph m` ($W_{m+6}$) and `s(u, v)` lies on an internal path
or internal cycle of `G`, then subdividing `s(u, v)` twice strictly decreases the adjacency
spectral radius: `(G.twiceSubdivideEdge u v).adjSpectralRadius < G.adjSpectralRadius`. -/
theorem Connected.adjSpectralRadius_twiceSubdivideEdge_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hW : ¬ G.IsWGraph) {u v : V}
    (he : (∃ (a b : V) (p : G.Walk a b), p.IsInternalPath ∧ s(u, v) ∈ p.edges) ∨
      (∃ (a : V) (p : G.Walk a a), p.IsInternalCycle ∧ s(u, v) ∈ p.edges))
    [DecidableRel (G.twiceSubdivideEdge u v).Adj] :
    (G.twiceSubdivideEdge u v).adjSpectralRadius < G.adjSpectralRadius := by
  classical
  have hadj : G.Adj u v := by
    rcases he with ⟨_, _, p, _, hmem⟩ | ⟨_, p, _, hmem⟩ <;> exact adj_of_mem_edges p hmem
  let G₁ := G.subdivideEdge s(u, v)
  have h1 : G₁.adjSpectralRadius < G.adjSpectralRadius :=
    hG.adjSpectralRadius_subdivideEdge_lt hW he
  have hG₁ : G₁.Connected := hG.subdivideEdge hadj
  have hW₁ : ¬ G₁.IsWGraph := mt (isWGraph_of_subdivideEdge_isWGraph hadj) hW
  rw [show (G.twiceSubdivideEdge u v).adjSpectralRadius =
    (G₁.subdivideEdge s(.inl u, .inr ())).adjSpectralRadius from adjSpectralRadius_congr _ _]
  refine lt_trans (hG₁.adjSpectralRadius_subdivideEdge_lt hW₁ ?_) h1
  rcases he with ⟨a, b, p, hp, hmem⟩ | ⟨a, p, hp, hmem⟩
  · left; obtain ⟨hpath, hlen, hda, hdb, hint⟩ := (Walk.isInternalPath_def G p).mp hp
    let p₁ := liftWalkSubdivideEdge u v p; have hp₁ := liftWalkSubdivideEdge_isPath u v hpath
    have hlen₁ : 1 ≤ p₁.length := le_trans hlen (liftWalkSubdivideEdge_props u v p).2.2.2
    refine ⟨.inl a, .inl b, p₁, (Walk.isInternalPath_def G₁ p₁).mpr ⟨hp₁, hlen₁,
      by rwa [degree_subdivideEdge_inl hadj], by rwa [degree_subdivideEdge_inl hadj], ?_⟩,
      (liftWalkSubdivideEdge_props u v p).2.2.1 hmem⟩
    refine liftWalkSubdivideEdge_interior_degree hadj p hint (fun i hi0 hil heq ↦ ?_)
      (fun i hi0 hil heq ↦ ?_)
    · have := hp₁.getVert_injOn (show i ≤ _ by omega) (Nat.zero_le _)
        (heq.trans (Walk.getVert_zero _).symm); omega
    · have := hp₁.getVert_injOn (show i ≤ _ by omega)
        (le_rfl : (liftWalkSubdivideEdge u v p).length ≤ _)
        (heq.trans (Walk.getVert_length _).symm); omega
  · right; obtain ⟨hcyc, hda, hint⟩ := (Walk.isInternalCycle_def G p).mp hp
    let p₁ := liftWalkSubdivideEdge u v p; have hp₁ := liftWalkSubdivideEdge_isCycle u v hcyc
    refine ⟨.inl a, p₁, (Walk.isInternalCycle_def G₁ p₁).mpr
      ⟨hp₁, by rwa [degree_subdivideEdge_inl hadj], ?_⟩,
      (liftWalkSubdivideEdge_props u v p).2.2.1 hmem⟩
    have hns : ∀ i : ℕ, 0 < i → i < p₁.length → p₁.getVert i ≠ .inl a := fun i hi0 hil heq ↦ by
      have := hp₁.getVert_injOn' hil (show 0 < p₁.length by omega)
        (heq.trans (Walk.getVert_zero _).symm); omega
    exact liftWalkSubdivideEdge_interior_degree hadj p hint hns hns

end HoffmanSmith

/-! ### 4. Disjoint Sums and Concrete / Sharpness Witnesses -/

section Witnesses

private instance instDecidableRelSumAdjLocal {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G ⊕g H).Adj :=
  fun a b ↦ match a, b with
  | .inl x, .inl y => inferInstanceAs (Decidable (G.Adj x y))
  | .inr x, .inr y => inferInstanceAs (Decidable (H.Adj x y))
  | .inl _, .inr _ | .inr _, .inl _ => isFalse (by simp)

/-- The paw graph ($K_3$ with one pendant leaf attached at `0`) on `Fin 4`. -/
def k3LeafGraph : SimpleGraph (Fin 4) where
  Adj a b := (a.val < 3 ∧ b.val < 3 ∧ a ≠ b) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      [exact Or.inl ⟨h2, h1, h3.symm⟩; exact Or.inr (Or.inr ⟨h2, h1⟩);
        exact Or.inr (Or.inl ⟨h2, h1⟩)]⟩
  loopless := ⟨fun a h ↦ by
    rcases h with ⟨_, _, h⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> [exact h rfl; omega; omega]⟩

/-- Adjacency characterization for `SimpleGraph.k3LeafGraph`. -/
@[simp, grind =]
theorem k3LeafGraph_adj (a b : Fin 4) : k3LeafGraph.Adj a b ↔
    (a.val < 3 ∧ b.val < 3 ∧ a ≠ b) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) :=
  Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.k3LeafGraph`. -/
instance instDecidableRelK3LeafGraphAdj : DecidableRel k3LeafGraph.Adj := fun a b ↦
  decidable_of_iff _ (k3LeafGraph_adj a b).symm

/-- Strict decrease witness: subdividing an edge of the triangle in `k3LeafGraph`
($K_3 + \text{leaf}$) strictly decreases its adjacency spectral radius. -/
theorem adjSpectralRadius_subdivideEdge_k3LeafGraph_lt :
    (k3LeafGraph.subdivideEdge s((0 : Fin 4), 1)).adjSpectralRadius <
      k3LeafGraph.adjSpectralRadius := by
  have hconn : k3LeafGraph.Connected := ⟨fun a b ↦ by
    have h0 : ∀ v : Fin 4, k3LeafGraph.Reachable 0 v := fun v ↦ by
      fin_cases v <;> [exact .refl _; exact Adj.reachable (by decide);
        exact Adj.reachable (by decide); exact Adj.reachable (by decide)]
    exact (h0 a).symm.trans (h0 b)⟩
  let p : k3LeafGraph.Walk (0 : Fin 4) 0 := Walk.cons (by decide : k3LeafGraph.Adj 0 1)
    (Walk.cons (by decide : k3LeafGraph.Adj 1 2) (Walk.cons (by decide : k3LeafGraph.Adj 2 0) .nil))
  have hdeg1 : k3LeafGraph.degree 1 = 2 := by
    rw [← card_neighborFinset_eq_degree, show k3LeafGraph.neighborFinset 1 = {0, 2} by
      ext j; fin_cases j <;> simp only [mem_neighborFinset, k3LeafGraph_adj, Finset.mem_insert,
        Finset.mem_singleton] <;> decide]; decide
  have hdeg2 : k3LeafGraph.degree 2 = 2 := by
    rw [← card_neighborFinset_eq_degree, show k3LeafGraph.neighborFinset 2 = {0, 1} by
      ext j; fin_cases j <;> simp only [mem_neighborFinset, k3LeafGraph_adj, Finset.mem_insert,
        Finset.mem_singleton] <;> decide]; decide
  have hp_int : p.IsInternalCycle := (Walk.isInternalCycle_def k3LeafGraph p).mpr
    ⟨⟨⟨⟨by decide⟩, by decide⟩, by decide⟩, by decide, fun i hi0 hil ↦ by
      dsimp only [p] at hil; simp only [Walk.length_cons, Walk.length_nil] at hil
      interval_cases i <;> [exact hdeg1; exact hdeg2]⟩
  exact hconn.adjSpectralRadius_subdivideEdge_lt_of_isInternalCycle hp_int (by simp [p])

/-- Sharpness witness for `¬ G.IsWGraph`: subdividing the internal edge `s(0, 1)` of `wGraph 0`
preserves `adjSpectralRadius = 2`. -/
theorem adjSpectralRadius_subdivideEdge_wGraph_zero_eq :
    ((wGraph 0).subdivideEdge s((0 : Fin 6), 1)).adjSpectralRadius =
      (wGraph 0).adjSpectralRadius := by
  have heq : s((0 : Fin 6), 1) = s(⟨0, by omega⟩, ⟨0 + 1, by omega⟩) := rfl
  rw [heq, (subdivideEdgeWGraphIso 0 0 (by omega)).adjSpectralRadius_eq,
    adjSpectralRadius_wGraph 1, adjSpectralRadius_wGraph 0]

/-- Sharpness witness for `G.Connected`: the disconnected graph `wGraph 0 ⊕g completeGraph (Fin 4)`
is not a `wGraph` and has an internal path edge `s(.inl 0, .inl 1)`, yet subdividing it preserves
`adjSpectralRadius = 3`. -/
theorem exists_not_isWGraph_internalPath_subdivideEdge_adjSpectralRadius_eq :
    ∃ (G : SimpleGraph (Fin 6 ⊕ Fin 4)) (_ : DecidableRel G.Adj)
      (u v : Fin 6 ⊕ Fin 4) (p : G.Walk u v),
      ¬ G.IsWGraph ∧ p.IsInternalPath ∧ s(u, v) ∈ p.edges ∧
        (G.subdivideEdge s(u, v)).adjSpectralRadius = G.adjSpectralRadius := by
  let G : SimpleGraph (Fin 6 ⊕ Fin 4) := wGraph 0 ⊕g completeGraph (Fin 4)
  refine ⟨G, inferInstance, .inl 0, .inl 1, Walk.cons (by simp [G, wGraph_adj]) .nil,
    ?_, ?_, by simp, ?_⟩
  · rintro ⟨m, ⟨e⟩⟩
    exact absurd (e.symm.connected_iff.mp (isTree_wGraph m).connected (.inl 0) (.inr 0))
      fun ⟨w⟩ ↦ by
        have hcomp : ∀ {a b} (q : G.Walk a b), (∃ x, a = .inl x) → ∃ y, b = .inl y := by
          intro a b q ha; induction q with
          | nil => exact ha
          | @cons x y z hadj _ ih =>
            rcases x with x | x <;> rcases y with y | y
            · exact ih ⟨y, rfl⟩
            · simp [G] at hadj
            · simp [G] at hadj
            · rcases ha with ⟨_, h⟩; cases h
        obtain ⟨y, hy⟩ := hcomp w ⟨0, rfl⟩; cases hy
  · have hdeg_ge : ∀ z : Fin 6, (wGraph 0).degree z = 3 → ∀ h : Fintype (G.neighborSet (.inl z)),
        2 < @degree _ G (.inl z) h := fun z h3 h ↦ by
      have hc := Finset.card_le_card (show ((wGraph 0).neighborFinset z).map
          ⟨Sum.inl, Sum.inl_injective⟩ ⊆ G.neighborFinset (.inl z) from fun a ha ↦ by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_neighborFinset] at ha ⊢
        rcases ha with ⟨x, hx, rfl⟩; exact hx)
      rw [Finset.card_map] at hc
      rw [← card_neighborFinset_eq_degree] at h3; rw [← card_neighborFinset_eq_degree]; omega
    exact (Walk.isInternalPath_def G _).mpr ⟨by rw [Walk.isPath_def]; simp, by simp,
      hdeg_ge 0 (by decide) _, hdeg_ge 1 (by decide) _, fun i hi0 hil ↦ by simp at hil; omega⟩
  · have e1 : G.subdivideEdge s(.inl 0, .inl 1) ≃g
        ((wGraph 0).subdivideEdge s((0 : Fin 6), 1)) ⊕g completeGraph (Fin 4) :=
      { toEquiv := (Equiv.sumAssoc (Fin 6) (Fin 4) Unit).trans
          (((Equiv.refl (Fin 6)).sumCongr (Equiv.sumComm (Fin 4) Unit)).trans
            (Equiv.sumAssoc (Fin 6) Unit (Fin 4)).symm)
        map_rel_iff' {a b} := by rcases a with (x | y) | ⟨⟩ <;> rcases b with (x' | y') | ⟨⟩ <;>
          simp [G, subdivideEdge_adj_inl_inl, subdivideEdge_adj_inl_inr,
            subdivideEdge_adj_inr_inl, Sym2.mem_iff] }
    have heq : s((0 : Fin 6), 1) = s(⟨0, by omega⟩, ⟨0 + 1, by omega⟩) := rfl
    rw [e1.adjSpectralRadius_eq, adjSpectralRadius_sum, adjSpectralRadius_sum, heq,
      (subdivideEdgeWGraphIso 0 0 (by omega)).adjSpectralRadius_eq,
      adjSpectralRadius_wGraph 1, adjSpectralRadius_wGraph 0]

end Witnesses

end SimpleGraph
