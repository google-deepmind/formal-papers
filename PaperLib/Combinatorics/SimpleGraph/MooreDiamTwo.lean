/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.SimpleGraph.MooreBound
public import PaperLib.Combinatorics.SimpleGraph.WienerIndex
public import PaperLib.Combinatorics.TopologicalIndex.Degree

import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Moore Graphs of Diameter 2 and Yamaguchi's First Zagreb Bound

This module formalizes **Moore graphs of diameter $2$** (Hoffman and Singleton 1960; Singleton
1968) and **Yamaguchi's sharp first Zagreb upper bound** with complete equality characterization
(Yamaguchi 2008) on `{C_3, C_4}`-free connected finite simple graphs under standard Lean axioms:

1. **Moore graphs of diameter $2$** (`SimpleGraph.IsMooreGraphDiamTwo`):
   finite simple graphs of diameter $2$ and girth $5$, their connectedness, extended diameter and
   extended girth evaluations, `{C_3, C_4}`-freeness, $2$-self-centeredness, radius $2$,
   isomorphism invariance, equivalent characterizations via $2$-self-centered `{C_3, C_4}`-free
   graphs (Hoffman--Singleton regularity theorem) and $d$-regular graphs of order
   $d^2 + 1 = M_{\mathrm{odd}}(d, 2)$, and canonical witnesses `cycleGraph 5` and
   `petersenGraph`.
2. **Yamaguchi's first Zagreb inequality and equality characterization**
   (`SimpleGraph.Connected.firstZagrebIndex_le_card_mul_card_add_one_sub_radius` and
   `SimpleGraph.Connected.firstZagrebIndex_eq_card_mul_card_add_one_sub_radius_iff`):
   for every connected `{C_3, C_4}`-free finite simple graph $G$ on $n = |V|$ vertices of radius
   $r$, $M_1(G) \le n(n + 1 - r)$, with equality if and only if $G$ is a Moore graph of diameter
   $2$ or $G \simeq C_6$.

## Main declarations

- `SimpleGraph.IsMooreGraphDiamTwo`, `SimpleGraph.isMooreGraphDiamTwo_def`,
  `SimpleGraph.isMooreGraphDiamTwo_iff`
- `SimpleGraph.IsMooreGraphDiamTwo.finite`, `SimpleGraph.IsMooreGraphDiamTwo.diam_eq`,
  `SimpleGraph.IsMooreGraphDiamTwo.girth_eq`, `SimpleGraph.IsMooreGraphDiamTwo.connected`,
  `SimpleGraph.IsMooreGraphDiamTwo.ediam_eq_two`,
  `SimpleGraph.IsMooreGraphDiamTwo.egirth_eq_five`,
  `SimpleGraph.IsMooreGraphDiamTwo.cliqueFree_three`,
  `SimpleGraph.IsMooreGraphDiamTwo.free_cycleGraph_four`,
  `SimpleGraph.IsMooreGraphDiamTwo.isSelfCentered_two`,
  `SimpleGraph.IsMooreGraphDiamTwo.radius_eq_two`,
  `SimpleGraph.IsMooreGraphDiamTwo.toNat_radius_eq_two`,
  `SimpleGraph.Iso.isMooreGraphDiamTwo_iff`
- `SimpleGraph.isMooreGraphDiamTwo_iff_isSelfCentered_two`,
  `SimpleGraph.isMooreGraphDiamTwo_iff_exists_isRegularOfDegree`,
  `SimpleGraph.isMooreGraphDiamTwo_iff_mooreBoundOdd`
- `SimpleGraph.isMooreGraphDiamTwo_cycleGraph_five`,
  `SimpleGraph.isMooreGraphDiamTwo_petersenGraph`
- `SimpleGraph.Connected.firstZagrebIndex_le_card_mul_card_add_one_sub_radius`,
  `SimpleGraph.Connected.firstZagrebIndex_eq_card_mul_card_add_one_sub_radius_iff`

## References

* Sanju Vaidya, Cheng Chang, *Vulnerability Measures and Zagreb Indices of Graphs*,
  arXiv:2505.24707 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Finset

namespace SimpleGraph

/-! ### 1. Moore Graphs of Diameter 2 -/

section MooreDiamTwo

/-- A simple graph `G` is a **Moore graph of diameter $2$** (Hoffman--Singleton 1960) if its
vertex type is finite, its diameter is $2$, and its girth is $5$. -/
def IsMooreGraphDiamTwo {V : Type*} (G : SimpleGraph V) : Prop :=
  Finite V ∧ G.diam = 2 ∧ G.girth = 5

/-- Definitional expansion of `SimpleGraph.IsMooreGraphDiamTwo`. -/
theorem isMooreGraphDiamTwo_def {V : Type*} (G : SimpleGraph V) :
    G.IsMooreGraphDiamTwo = (Finite V ∧ G.diam = 2 ∧ G.girth = 5) := by rfl

@[simp, grind =]
theorem isMooreGraphDiamTwo_iff {V : Type*} {G : SimpleGraph V} :
    G.IsMooreGraphDiamTwo ↔ Finite V ∧ G.diam = 2 ∧ G.girth = 5 := by rfl

/-- The vertex type of a Moore graph of diameter $2$ is finite. -/
theorem IsMooreGraphDiamTwo.finite {V : Type*} {G : SimpleGraph V}
    (h : G.IsMooreGraphDiamTwo) : Finite V := h.1

/-- Every Moore graph of diameter $2$ has diameter $2$. -/
theorem IsMooreGraphDiamTwo.diam_eq {V : Type*} {G : SimpleGraph V}
    (h : G.IsMooreGraphDiamTwo) : G.diam = 2 := h.2.1

/-- Every Moore graph of diameter $2$ has girth $5$. -/
theorem IsMooreGraphDiamTwo.girth_eq {V : Type*} {G : SimpleGraph V}
    (h : G.IsMooreGraphDiamTwo) : G.girth = 5 := h.2.2

private lemma IsMooreGraphDiamTwo.not_isAcyclic {V : Type*} {G : SimpleGraph V}
    (h : G.IsMooreGraphDiamTwo) : ¬ G.IsAcyclic := by
  rw [← girth_eq_zero, h.girth_eq]; omega

private lemma IsMooreGraphDiamTwo.nonempty {V : Type*} {G : SimpleGraph V}
    (h : G.IsMooreGraphDiamTwo) : Nonempty V := by
  obtain ⟨a, _, _, _⟩ := exists_egirth_eq_length.mpr h.not_isAcyclic
  exact ⟨a⟩

/-- Every Moore graph of diameter $2$ has extended diameter $2$. -/
theorem IsMooreGraphDiamTwo.ediam_eq_two {V : Type*} {G : SimpleGraph V}
    (h : G.IsMooreGraphDiamTwo) : G.ediam = 2 := by
  have hne : G.ediam ≠ ⊤ := fun htop ↦ by
    have hd : G.diam = 0 := by simp [diam, htop]
    have hd2 := h.diam_eq; omega
  rw [← natCast_diam_eq_ediam_iff.mpr hne, h.diam_eq]; rfl

/-- Every Moore graph of diameter $2$ is connected. -/
theorem IsMooreGraphDiamTwo.connected {V : Type*} {G : SimpleGraph V}
    (h : G.IsMooreGraphDiamTwo) : G.Connected := by
  have : Nonempty V := h.nonempty
  exact G.connected_of_ediam_ne_top (by rw [h.ediam_eq_two]; exact ENat.natCast_ne_top 2)

/-- Every Moore graph of diameter $2$ has extended girth $5$. -/
theorem IsMooreGraphDiamTwo.egirth_eq_five {V : Type*} {G : SimpleGraph V}
    (h : G.IsMooreGraphDiamTwo) : G.egirth = 5 := by
  rw [egirth_eq_coe_girth_of_not_isAcyclic h.not_isAcyclic, h.girth_eq]; rfl

private lemma not_adj_of_cliqueFree_three {V : Type*} {G : SimpleGraph V} (htri : G.CliqueFree 3)
    {u x y : V} (hux : G.Adj u x) (huy : G.Adj u y) : ¬ G.Adj x y :=
  fun hxy ↦ by classical exact htri {u, x, y} (G.is3Clique_triple_iff.mpr ⟨hux, huy, hxy⟩)

/-- Every Moore graph of diameter $2$ is triangle-free. -/
theorem IsMooreGraphDiamTwo.cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (h : G.IsMooreGraphDiamTwo) : G.CliqueFree 3 :=
  cliqueFree_of_lt_egirth (by omega) (by rw [h.egirth_eq_five]; decide)

/-- Every Moore graph of diameter $2$ is $C_4$-free. -/
theorem IsMooreGraphDiamTwo.free_cycleGraph_four {V : Type*} {G : SimpleGraph V}
    (h : G.IsMooreGraphDiamTwo) : (cycleGraph 4).Free G := by
  have hg : ((5 : ℕ) : ℕ∞) ≤ G.egirth := by rw [h.egirth_eq_five]; rfl
  exact le_egirth_iff_forall_free_cycleGraph.mp hg 4 (by omega) (by omega)

private lemma not_eccent_le_one_of_cliqueFree_three_of_not_isAcyclic {V : Type*}
    {G : SimpleGraph V} (htri : G.CliqueFree 3) (hcyc : ¬ G.IsAcyclic) (u : V) :
    ¬ G.eccent u ≤ 1 := fun hecc ↦ by
  have hu : G.IsUniversal u := fun w huw ↦ by
    rcases Order.le_one_iff.mp (G.edist_le_eccent.trans hecc) with h0 | h1
    · exact False.elim (huw (G.edist_eq_zero_iff.mp h0))
    · exact G.edist_eq_one_iff_adj.mp h1
  exact hcyc (hu.isAcyclic_iff_cliqueFree_three.mpr htri)

/-- Every Moore graph of diameter $2$ is $2$-self-centered. -/
theorem IsMooreGraphDiamTwo.isSelfCentered_two {V : Type*} {G : SimpleGraph V}
    (h : G.IsMooreGraphDiamTwo) : G.IsSelfCentered 2 := by
  rw [isSelfCentered_iff]
  intro u
  have hle : G.eccent u ≤ 2 := G.eccent_le_ediam.trans_eq h.ediam_eq_two
  have hnle : ¬ G.eccent u ≤ 1 :=
    not_eccent_le_one_of_cliqueFree_three_of_not_isAcyclic h.cliqueFree_three h.not_isAcyclic u
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hle)
  rw [← hk] at hle hnle ⊢
  norm_cast at hle hnle ⊢; omega

/-- Every Moore graph of diameter $2$ has radius $2$. -/
theorem IsMooreGraphDiamTwo.radius_eq_two {V : Type*} {G : SimpleGraph V}
    (h : G.IsMooreGraphDiamTwo) : G.radius = 2 := by
  have : Nonempty V := h.nonempty
  exact h.isSelfCentered_two.radius_eq

/-- Every Moore graph of diameter $2$ has natural-valued radius $2$. -/
theorem IsMooreGraphDiamTwo.toNat_radius_eq_two {V : Type*} {G : SimpleGraph V}
    (h : G.IsMooreGraphDiamTwo) : G.radius.toNat = 2 := by
  rw [h.radius_eq_two]; rfl

/-- Graph isomorphisms preserve `SimpleGraph.IsMooreGraphDiamTwo`. -/
theorem Iso.isMooreGraphDiamTwo_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsMooreGraphDiamTwo ↔ H.IsMooreGraphDiamTwo := by
  have hgirth : G.girth = H.girth := by simp only [girth, e.egirth_eq]
  rw [SimpleGraph.isMooreGraphDiamTwo_iff, SimpleGraph.isMooreGraphDiamTwo_iff, e.diam_eq, hgirth]
  exact ⟨fun ⟨hf, hd, hg⟩ ↦ ⟨by have := hf; exact Finite.of_equiv V e.toEquiv, hd, hg⟩,
    fun ⟨hf, hd, hg⟩ ↦ ⟨by have := hf; exact Finite.of_equiv W e.toEquiv.symm, hd, hg⟩⟩

private lemma free_cycleGraph_three_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (htri : G.CliqueFree 3) : (cycleGraph 3).Free G := by
  rintro ⟨f⟩
  have hc20 : (cycleGraph 3).Adj 2 0 := TauCeti.cycleGraph_adj_add_one (by omega) 2
  exact not_adj_of_cliqueFree_three htri
    (f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) 0))
    (f.toHom.map_adj hc20).symm
    (f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) 1))

private lemma exists_unique_common_of_dist_eq_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hquad : (cycleGraph 4).Free G) {u w : V} (hd : G.dist u w = 2) :
    ∃! x : V, G.Adj u x ∧ G.Adj w x := by
  cases nonempty_fintype V
  classical
  have huv : u ≠ w := by rintro rfl; simp at hd
  obtain ⟨p, hp⟩ := G.exists_walk_of_dist_ne_zero (u := u) (v := w) (by omega)
  rw [hd] at hp
  match p with
  | .nil => simp at hp
  | .cons _ .nil => simp at hp
  | .cons (v := x₀) hux₀ (.cons hxw .nil) =>
    refine ⟨x₀, ⟨hux₀, hxw.symm⟩, fun x ⟨hux, hwx⟩ ↦ ?_⟩
    exact Finset.card_le_one_iff.mp
      (free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp hquad huv)
      (by simp [hux, hwx]) (by simp [hux₀, hxw.symm])

private lemma card_neighborFinset_sdiff_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (h : G.Adj v u) :
    (G.neighborFinset v \ {u}).card + 1 = G.degree v := by
  have hsub : ({u} : Finset V) ⊆ G.neighborFinset v :=
    Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset v u).mpr h)
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  rwa [Finset.card_singleton, G.card_neighborFinset_eq_degree] at hc

private lemma degree_le_degree_of_not_adj_of_isSelfCentered_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (htri : G.CliqueFree 3)
    (hquad : (cycleGraph 4).Free G) (hsc : G.IsSelfCentered 2) {u w : V} (huw : u ≠ w)
    (hnadj : ¬ G.Adj u w) : G.degree u ≤ G.degree w := by
  classical
  have hd2_of : ∀ {a b : V}, a ≠ b → ¬ G.Adj a b → G.dist a b = 2 := fun {a b} hab hna ↦ by
    have hpos : 0 < G.dist a b := (hG a b).pos_dist_of_ne hab
    have hne1 : G.dist a b ≠ 1 := fun h1 ↦ hna (G.dist_eq_one_iff_adj.mp h1)
    have hle2 : G.dist a b ≤ 2 := by
      have hle := hG.dist_le_toNat_eccent a b; rw [hsc.eccent_eq a] at hle; exact hle
    omega
  obtain ⟨x₀, ⟨hux₀, hwx₀⟩, hx₀_uniq⟩ :=
    exists_unique_common_of_dist_eq_two hquad (hd2_of huw hnadj)
  let S_u : Finset V := G.neighborFinset u \ {x₀}
  let S_w : Finset V := G.neighborFinset w \ {x₀}
  have hsub : ∀ x ∈ S_u, ∃ y, G.Adj x y ∧ G.Adj w y := fun x hx ↦ by
    have hxu : G.Adj u x := (G.mem_neighborFinset u x).mp (Finset.mem_sdiff.mp hx).1
    have hxx₀ : x ≠ x₀ := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx).2
    obtain ⟨y, hy, -⟩ := exists_unique_common_of_dist_eq_two hquad
      (hd2_of (fun h : x = w ↦ hnadj (h ▸ hxu)) (fun hxw ↦ hxx₀ (hx₀_uniq x ⟨hxu, hxw.symm⟩)))
    exact ⟨y, hy⟩
  let f : V → V := fun x ↦ if hx : x ∈ S_u then Classical.choose (hsub x hx) else x₀
  have hf_spec : ∀ {x : V} (hx : x ∈ S_u), G.Adj x (f x) ∧ G.Adj w (f x) := fun {x} hx ↦ by
    have hfeq : f x = Classical.choose (hsub x hx) := by simp only [f, hx, ↓reduceDIte]
    rw [hfeq]; exact Classical.choose_spec (hsub x hx)
  have hf_maps : Set.MapsTo f (S_u : Set V) (S_w : Set V) := fun x hx ↦ by
    obtain ⟨hxfx, hwfx⟩ := hf_spec hx
    have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (Finset.mem_sdiff.mp hx).1
    exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset w (f x)).mpr hwfx,
      Finset.notMem_singleton.mpr fun heq ↦
        not_adj_of_cliqueFree_three htri hux hux₀ (heq ▸ hxfx)⟩
  have hf_inj : Set.InjOn f (S_u : Set V) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    obtain ⟨hx₁f, hwf₁⟩ := hf_spec hx₁
    obtain ⟨hx₂f, _⟩ := hf_spec hx₂
    have huy_ne : u ≠ f x₁ := fun h ↦ hnadj (h ▸ hwf₁.symm)
    have hux₁ : G.Adj u x₁ := (G.mem_neighborFinset u x₁).mp (Finset.mem_sdiff.mp hx₁).1
    have hux₂ : G.Adj u x₂ := (G.mem_neighborFinset u x₂).mp (Finset.mem_sdiff.mp hx₂).1
    have hx₂f₁ : G.Adj x₂ (f x₁) := heq ▸ hx₂f
    exact Finset.card_le_one_iff.mp
      (free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp hquad huy_ne)
      (by simp [hux₁, hx₁f.symm]) (by simp [hux₂, hx₂f₁.symm])
  have hcard_le : S_u.card ≤ S_w.card := Finset.card_le_card_of_injOn f hf_maps hf_inj
  have hcu := card_neighborFinset_sdiff_singleton hux₀
  have hcw := card_neighborFinset_sdiff_singleton hwx₀
  change S_u.card + 1 = G.degree u at hcu
  change S_w.card + 1 = G.degree w at hcw
  omega

private lemma exists_isRegularOfDegree_of_isSelfCentered_two {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htri : G.CliqueFree 3)
    (hquad : (cycleGraph 4).Free G) (hsc : G.IsSelfCentered 2) :
    ∃ d : ℕ, 2 ≤ d ∧ G.IsRegularOfDegree d := by
  classical
  have hG : G.Connected := hsc.connected
  have hdeg_nadj : ∀ {u w : V}, u ≠ w → ¬ G.Adj u w → G.degree u = G.degree w :=
    fun huw hnadj ↦ le_antisymm
      (degree_le_degree_of_not_adj_of_isSelfCentered_two hG htri hquad hsc huw hnadj)
      (degree_le_degree_of_not_adj_of_isSelfCentered_two hG htri hquad hsc huw.symm
        (fun h ↦ hnadj h.symm))
  have hdeg_all : ∀ u v : V, G.degree u = G.degree v := by
    intro u v
    by_cases huv : u = v
    · subst huv; rfl
    · by_cases hadj : G.Adj u v
      · obtain ⟨w₁, hw₁⟩ := hG.exists_dist_eq_toNat_eccent u
        rw [hsc.eccent_eq u] at hw₁
        have hw₁' : G.dist u w₁ = 2 := hw₁
        have huw₁_ne : u ≠ w₁ := by rintro rfl; simp at hw₁'
        have huw₁_nadj : ¬ G.Adj u w₁ := fun h ↦ by
          rw [G.dist_eq_one_iff_adj.mpr h] at hw₁'; omega
        obtain ⟨w₂, hw₂⟩ := hG.exists_dist_eq_toNat_eccent v
        rw [hsc.eccent_eq v] at hw₂
        have hw₂' : G.dist v w₂ = 2 := hw₂
        have hvw₂_ne : v ≠ w₂ := by rintro rfl; simp at hw₂'
        have hvw₂_nadj : ¬ G.Adj v w₂ := fun h ↦ by
          rw [G.dist_eq_one_iff_adj.mpr h] at hw₂'; omega
        by_cases hvw₁ : G.Adj v w₁
        · by_cases huw₂ : G.Adj u w₂
          · have hw₁w₂_ne : w₁ ≠ w₂ := fun h ↦ huw₁_nadj (h ▸ huw₂)
            have hw₁w₂_nadj : ¬ G.Adj w₁ w₂ := fun hw₁w₂ ↦ hvw₂_ne
              (Finset.card_le_one_iff.mp
                (free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp hquad huw₁_ne)
                (by simp [hadj, hvw₁.symm]) (by simp [huw₂, hw₁w₂]))
            exact (hdeg_nadj huw₁_ne huw₁_nadj).trans
              ((hdeg_nadj hw₁w₂_ne hw₁w₂_nadj).trans (hdeg_nadj hvw₂_ne hvw₂_nadj).symm)
          · have huw₂_ne : u ≠ w₂ := by rintro rfl; exact hvw₂_nadj hadj.symm
            exact (hdeg_nadj huw₂_ne huw₂).trans (hdeg_nadj hvw₂_ne hvw₂_nadj).symm
        · have hvw₁_ne : v ≠ w₁ := by rintro rfl; exact huw₁_nadj hadj
          exact (hdeg_nadj huw₁_ne huw₁_nadj).trans (hdeg_nadj hvw₁_ne hvw₁).symm
      · exact hdeg_nadj huv hadj
  obtain ⟨u₀⟩ := ‹Nonempty V›
  obtain ⟨w, hw⟩ := hG.exists_dist_eq_toNat_eccent u₀
  rw [hsc.eccent_eq u₀] at hw
  have hw' : G.dist u₀ w = 2 := hw
  obtain ⟨x, ⟨hux, hwx⟩, -⟩ := exists_unique_common_of_dist_eq_two hquad hw'
  have hwu₀ : w ≠ u₀ := by rintro rfl; simp at hw'
  have hdeg_x : 2 ≤ G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.one_lt_card.mpr ⟨u₀, (G.mem_neighborFinset x u₀).mpr hux.symm,
      w, (G.mem_neighborFinset x w).mpr hwx.symm, hwu₀.symm⟩
  exact ⟨G.degree u₀, by rwa [hdeg_all u₀ x], fun v ↦ hdeg_all v u₀⟩

private lemma girth_eq_five_of_diam_two_of_free {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hediam_ne_top : G.ediam ≠ ⊤) (hdiam : G.diam = 2)
    (htri : G.CliqueFree 3) (hquad : (cycleGraph 4).Free G) {d : ℕ} (hd2 : 2 ≤ d)
    (hreg : G.IsRegularOfDegree d) : G.girth = 5 := by
  have hnacyc : ¬ G.IsAcyclic := fun hacyc ↦ by
    obtain ⟨v, hv⟩ := hacyc.exists_degree_le_one; rw [hreg v] at hv; omega
  have heg5 : ((5 : ℕ) : ℕ∞) ≤ G.egirth := by
    rw [le_egirth_iff_forall_free_cycleGraph]
    intro m hm3 hm5; interval_cases m
    · exact free_cycleGraph_three_of_cliqueFree_three htri
    · exact hquad
  have hg_ge : 5 ≤ G.girth := by
    rw [egirth_eq_coe_girth_of_not_isAcyclic hnacyc] at heg5; exact_mod_cast heg5
  have hg_le : G.girth ≤ 5 := by
    have hle := G.girth_le_two_mul_diam_add_one hediam_ne_top; rw [hdiam] at hle; omega
  exact le_antisymm hg_le hg_ge

/-- **Hoffman--Singleton characterization of Moore graphs of diameter $2$** (1960): on a finite
nonempty vertex type, `G` is a Moore graph of diameter $2$ if and only if `G` is triangle-free,
$C_4$-free, and $2$-self-centered. -/
theorem isMooreGraphDiamTwo_iff_isSelfCentered_two {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} :
    G.IsMooreGraphDiamTwo ↔ G.CliqueFree 3 ∧ (cycleGraph 4).Free G ∧ G.IsSelfCentered 2 := by
  refine ⟨fun h ↦ ⟨h.cliqueFree_three, h.free_cycleGraph_four, h.isSelfCentered_two⟩, ?_⟩
  rintro ⟨htri, hquad, hsc⟩
  cases nonempty_fintype V
  classical
  obtain ⟨d, hd2, hreg⟩ := exists_isRegularOfDegree_of_isSelfCentered_two htri hquad hsc
  exact ⟨inferInstance, hsc.diam_eq, girth_eq_five_of_diam_two_of_free
    (by rw [hsc.ediam_eq]; exact ENat.natCast_ne_top 2) hsc.diam_eq htri hquad hd2 hreg⟩

private lemma mooreBoundOdd_two_right (d : ℕ) : mooreBoundOdd d 2 = d ^ 2 + 1 := by
  rw [mooreBoundOdd_succ, mooreBoundOdd_one_right]
  cases d with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel, pow_one]; ring

private lemma sum_neighborFinset_degree_eq_degree_add_card_dist_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (htri : G.CliqueFree 3)
    (hquad : (cycleGraph 4).Free G) (u : V) :
    ∑ v ∈ G.neighborFinset u, G.degree v =
      G.degree u + (Finset.univ.filter fun w : V ↦ G.dist u w = 2).card := by
  classical
  let S : V → Finset V := fun v ↦ G.neighborFinset v \ {u}
  have hdeg_split : ∀ v ∈ G.neighborFinset u, G.degree v = 1 + (S v).card := fun v hv ↦ by
    have hc := card_neighborFinset_sdiff_singleton ((G.mem_neighborFinset u v).mp hv).symm
    change (S v).card + 1 = G.degree v at hc; omega
  have hsum : ∑ v ∈ G.neighborFinset u, G.degree v =
      G.degree u + ∑ v ∈ G.neighborFinset u, (S v).card := by
    rw [Finset.sum_congr rfl hdeg_split, Finset.sum_add_distrib]
    simp [G.card_neighborFinset_eq_degree]
  have hdisj : (G.neighborFinset u : Set V).PairwiseDisjoint S := by
    intro v₁ hv₁ v₂ hv₂ hv₁₂
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    have hwu : w ≠ u := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hw₁).2
    have hux₁ : G.Adj u v₁ := (G.mem_neighborFinset u v₁).mp hv₁
    have hux₂ : G.Adj u v₂ := (G.mem_neighborFinset u v₂).mp hv₂
    have hv₁w : G.Adj v₁ w := (G.mem_neighborFinset v₁ w).mp (Finset.mem_sdiff.mp hw₁).1
    have hv₂w : G.Adj v₂ w := (G.mem_neighborFinset v₂ w).mp (Finset.mem_sdiff.mp hw₂).1
    exact hv₁₂ (Finset.card_le_one_iff.mp
      (free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp hquad hwu.symm)
      (by simp [hux₁, hv₁w.symm]) (by simp [hux₂, hv₂w.symm]))
  have hbiUnion : (G.neighborFinset u).biUnion S =
      Finset.univ.filter (fun w : V ↦ G.dist u w = 2) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, S,
      Finset.mem_sdiff, Finset.mem_singleton, G.mem_neighborFinset]
    refine ⟨?_, fun hd ↦ ?_⟩
    · rintro ⟨v, huv, hvw, hwu⟩
      have hnadj : ¬ G.Adj u w := fun huw ↦ not_adj_of_cliqueFree_three htri huv huw hvw
      have hle : G.dist u w ≤ 2 := G.dist_le (Walk.cons huv (Walk.cons hvw Walk.nil))
      have hpos : 0 < G.dist u w :=
        (Walk.cons huv (Walk.cons hvw Walk.nil)).reachable.pos_dist_of_ne (Ne.symm hwu)
      have hne1 : G.dist u w ≠ 1 := fun h1 ↦ hnadj (G.dist_eq_one_iff_adj.mp h1)
      omega
    · obtain ⟨x, ⟨hux, hwx⟩, -⟩ := exists_unique_common_of_dist_eq_two hquad hd
      exact ⟨x, hux, hwx.symm, by rintro rfl; simp at hd⟩
  rw [hsum, ← Finset.card_biUnion hdisj, hbiUnion]

private lemma card_univ_eq_one_add_degree_add_dist_two_add_dist_ge_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (u : V) :
    Fintype.card V = 1 + G.degree u +
      (Finset.univ.filter fun w : V ↦ G.dist u w = 2).card +
      (Finset.univ.filter fun w : V ↦ 3 ≤ G.dist u w).card := by
  classical
  let L₂ := Finset.univ.filter (fun w : V ↦ G.dist u w = 2)
  let L₃ := Finset.univ.filter (fun w : V ↦ 3 ≤ G.dist u w)
  have huniv : (Finset.univ : Finset V) = (({u} ∪ G.neighborFinset u) ∪ L₂) ∪ L₃ := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
      G.mem_neighborFinset, Finset.mem_filter, true_and, true_iff, L₂, L₃]
    by_cases hwu : w = u
    · exact Or.inl (Or.inl (Or.inl hwu))
    · by_cases hadj : G.Adj u w
      · exact Or.inl (Or.inl (Or.inr hadj))
      · have hpos : 0 < G.dist u w := (hG u w).pos_dist_of_ne (Ne.symm hwu)
        have hne1 : G.dist u w ≠ 1 := fun h1 ↦ hadj (G.dist_eq_one_iff_adj.mp h1)
        by_cases hd2 : G.dist u w = 2
        · exact Or.inl (Or.inr hd2)
        · exact Or.inr (by omega)
  have hd1 : Disjoint ({u} : Finset V) (G.neighborFinset u) := by
    simp [G.notMem_neighborFinset_self]
  have hd2 : Disjoint ({u} ∪ G.neighborFinset u) L₂ := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    have hd : G.dist u w = 2 := (Finset.mem_filter.mp hw2).2
    rcases Finset.mem_union.mp hw1 with hwu | hadj
    · rw [Finset.mem_singleton.mp hwu] at hd; simp at hd
    · rw [G.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset u w).mp hadj)] at hd; omega
  have hd3 : Disjoint (({u} ∪ G.neighborFinset u) ∪ L₂) L₃ := by
    rw [Finset.disjoint_left]; intro w hw1 hw3
    have hd : 3 ≤ G.dist u w := (Finset.mem_filter.mp hw3).2
    rcases Finset.mem_union.mp hw1 with hw01 | hd2'
    · rcases Finset.mem_union.mp hw01 with hwu | hadj
      · rw [Finset.mem_singleton.mp hwu] at hd; simp at hd
      · rw [G.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset u w).mp hadj)] at hd; omega
    · have := (Finset.mem_filter.mp hd2').2; omega
  calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ = ((({u} ∪ G.neighborFinset u) ∪ L₂) ∪ L₃).card := congrArg Finset.card huniv
    _ = 1 + G.degree u + L₂.card + L₃.card := by
        rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
          Finset.card_union_of_disjoint hd1, Finset.card_singleton,
          G.card_neighborFinset_eq_degree, add_assoc]

/-- Regularity and order characterization of Moore graphs of diameter $2$: on a finite vertex
type, `G` is a Moore graph of diameter $2$ if and only if `G` has diameter $2$ and is $d$-regular
of order $d^2 + 1$ for some $d \in \mathbb{N}$. -/
theorem isMooreGraphDiamTwo_iff_exists_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsMooreGraphDiamTwo ↔
      G.diam = 2 ∧ ∃ d : ℕ, G.IsRegularOfDegree d ∧ Fintype.card V = d ^ 2 + 1 := by
  classical
  refine ⟨fun h ↦ ?_, ?_⟩
  · have : Nonempty V := h.nonempty
    obtain ⟨u₀⟩ := ‹Nonempty V›
    obtain ⟨d, _, hreg⟩ := exists_isRegularOfDegree_of_isSelfCentered_two
      h.cliqueFree_three h.free_cycleGraph_four h.isSelfCentered_two
    have hsum := sum_neighborFinset_degree_eq_degree_add_card_dist_two
      h.cliqueFree_three h.free_cycleGraph_four u₀
    have hsum_eval : ∑ v ∈ G.neighborFinset u₀, G.degree v = d ^ 2 := by
      calc ∑ v ∈ G.neighborFinset u₀, G.degree v
          = ∑ _v ∈ G.neighborFinset u₀, d := Finset.sum_congr rfl fun v _ ↦ hreg v
        _ = d ^ 2 := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hreg u₀, smul_eq_mul, sq]
    have hpart := card_univ_eq_one_add_degree_add_dist_two_add_dist_ge_three h.connected u₀
    have hd3_zero : (Finset.univ.filter fun w : V ↦ 3 ≤ G.dist u₀ w).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro w _
      have hle := h.connected.dist_le_toNat_eccent u₀ w
      rw [h.isSelfCentered_two.eccent_eq u₀] at hle
      have hle' : G.dist u₀ w ≤ 2 := hle; omega
    refine ⟨h.diam_eq, d, hreg, ?_⟩
    rw [hreg u₀] at hsum hpart; omega
  · rintro ⟨hdiam, d, hreg, hcard⟩
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hediam_ne_top : G.ediam ≠ ⊤ := fun htop ↦ by
      have : G.diam = 0 := by simp [diam, htop]
      omega
    have hediam : G.ediam = 2 := by rw [← natCast_diam_eq_ediam_iff.mpr hediam_ne_top, hdiam]; rfl
    have hG : G.Connected := G.connected_of_ediam_ne_top hediam_ne_top
    have hd_ge_two : 2 ≤ d := by
      rcases d with _ | _ | _
      · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have hle0 : G.ediam ≤ 0 := ediam_le_of_edist_le fun u v ↦ by
          rw [Subsingleton.elim u v]; simp
        rw [hediam] at hle0; norm_cast at hle0
      · have hle1 : G.ediam ≤ 1 := ediam_le_of_edist_le fun u v ↦ by
          by_cases huv : u = v
          · subst huv; simp
          · obtain ⟨w, hw⟩ : (G.neighborFinset u).Nonempty := by
              rw [← Finset.card_pos, G.card_neighborFinset_eq_degree, hreg u]; omega
            have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
            have hv_mem : v ∈ ({u, w} : Finset V) := by
              have hc : ({u, w} : Finset V).card = 2 := Finset.card_pair huw.ne
              have heq : ({u, w} : Finset V) = Finset.univ :=
                Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
                  (by rw [Finset.card_univ, hc]; omega)
              exact heq ▸ Finset.mem_univ v
            rcases Finset.mem_insert.mp hv_mem with rfl | hv'
            · exact False.elim (huv rfl)
            · rw [Finset.mem_singleton.mp hv']; exact G.edist_le (Walk.cons huw Walk.nil)
        rw [hediam] at hle1; norm_cast at hle1
      · omega
    have hdist_part : ∀ u : V,
        (G.neighborFinset u).biUnion (fun x ↦ G.neighborFinset x \ {u}) =
          Finset.univ.filter (fun w : V ↦ G.dist u w = 2) ∧
        (G.neighborFinset u : Set V).PairwiseDisjoint (fun x ↦ G.neighborFinset x \ {u}) := by
      intro u
      let L₂ := Finset.univ.filter (fun w : V ↦ G.dist u w = 2)
      let S : V → Finset V := fun x ↦ G.neighborFinset x \ {u}
      have hd3_zero : (Finset.univ.filter fun w : V ↦ 3 ≤ G.dist u w).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro w _
        have hle2 : G.dist u w ≤ 2 := hdiam ▸ G.dist_le_diam hediam_ne_top; omega
      have hpart := card_univ_eq_one_add_degree_add_dist_two_add_dist_ge_three hG u
      rw [hreg u, hd3_zero, add_zero] at hpart
      have hcard_L₂ : L₂.card = d * (d - 1) := by
        have hsq : d ^ 2 + 1 = 1 + d + d * (d - 1) := by
          cases d with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
        change (Finset.univ.filter fun w : V ↦ G.dist u w = 2).card = d * (d - 1); omega
      have hsub_L₂ : L₂ ⊆ (G.neighborFinset u).biUnion S := fun w hw ↦ by
        have hd : G.dist u w = 2 := (Finset.mem_filter.mp hw).2
        obtain ⟨p, hp⟩ := G.exists_walk_of_dist_ne_zero (u := u) (v := w) (by omega)
        rw [hd] at hp
        match p with
        | .nil => simp at hp
        | .cons _ .nil => simp at hp
        | .cons hux (.cons hxw .nil) =>
          exact Finset.mem_biUnion.mpr ⟨_, (G.mem_neighborFinset _ _).mpr hux,
            Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hxw,
              Finset.notMem_singleton.mpr (by rintro rfl; simp at hd)⟩⟩
      have hsum_S : ∑ x ∈ G.neighborFinset u, (S x).card = d * (d - 1) := by
        have hcard_S : ∀ x ∈ G.neighborFinset u, (S x).card = d - 1 := fun x hx ↦ by
          have hc := card_neighborFinset_sdiff_singleton ((G.mem_neighborFinset u x).mp hx).symm
          change (S x).card + 1 = G.degree x at hc; rw [hreg x] at hc; omega
        rw [Finset.sum_congr rfl hcard_S, Finset.sum_const, G.card_neighborFinset_eq_degree,
          hreg u, smul_eq_mul]
      have hle_chain : L₂.card ≤ ((G.neighborFinset u).biUnion S).card :=
        Finset.card_le_card hsub_L₂
      have hbi_le :
          ((G.neighborFinset u).biUnion S).card ≤ ∑ x ∈ G.neighborFinset u, (S x).card :=
        Finset.card_biUnion_le
      have hbi_eq_L₂ : (G.neighborFinset u).biUnion S = L₂ :=
        (Finset.eq_of_subset_of_card_le hsub_L₂ (by omega)).symm
      have hdisj : (G.neighborFinset u : Set V).PairwiseDisjoint S := by
        intro x₁ hx₁ x₂ hx₂ hx₁₂
        by_contra hnd
        obtain ⟨w, hw₁, hw₂⟩ := Finset.not_disjoint_iff.mp hnd
        let R := ((G.neighborFinset u).erase x₁).erase x₂
        have hbi_sub : (G.neighborFinset u).biUnion S ⊆ (S x₁ ∪ S x₂) ∪ R.biUnion S := by
          intro z hz
          obtain ⟨x, hx, hzx⟩ := Finset.mem_biUnion.mp hz
          by_cases hxx₁ : x = x₁
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (hxx₁ ▸ hzx))))
          · by_cases hxx₂ : x = x₂
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (hxx₂ ▸ hzx))))
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
                ⟨x, Finset.mem_erase.mpr ⟨hxx₂, Finset.mem_erase.mpr ⟨hxx₁, hx⟩⟩, hzx⟩))
        have hlt_union : (S x₁ ∪ S x₂).card < (S x₁).card + (S x₂).card := by
          have hi : 0 < (S x₁ ∩ S x₂).card :=
            Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hw₁, hw₂⟩⟩
          have hu := Finset.card_union_add_card_inter (S x₁) (S x₂); omega
        have hsum_split : ∑ x ∈ G.neighborFinset u, (S x).card =
            (S x₁).card + (S x₂).card + ∑ x ∈ R, (S x).card := by
          rw [← Finset.add_sum_erase _ _ (show x₁ ∈ G.neighborFinset u from hx₁),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hx₁₂.symm, hx₂⟩), add_assoc]
        have hbi_lt : ((G.neighborFinset u).biUnion S).card <
            ∑ x ∈ G.neighborFinset u, (S x).card :=
          calc ((G.neighborFinset u).biUnion S).card
              ≤ ((S x₁ ∪ S x₂) ∪ R.biUnion S).card := Finset.card_le_card hbi_sub
            _ ≤ (S x₁ ∪ S x₂).card + ∑ x ∈ R, (S x).card :=
                (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
            _ < ∑ x ∈ G.neighborFinset u, (S x).card := by omega
        omega
      exact ⟨hbi_eq_L₂, hdisj⟩
    have htri : G.CliqueFree 3 := by
      intro t ⟨hclq, hcard3⟩
      obtain ⟨u, x, y, hux_ne, huy_ne, hxy_ne, rfl⟩ := Finset.card_eq_three.mp hcard3
      have hy_mem : y ∈ (G.neighborFinset u).biUnion (fun z ↦ G.neighborFinset z \ {u}) :=
        Finset.mem_biUnion.mpr ⟨x,
          (G.mem_neighborFinset u x).mpr (hclq (by simp) (by simp) hux_ne),
          Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x y).mpr (hclq (by simp) (by simp) hxy_ne),
            Finset.notMem_singleton.mpr huy_ne.symm⟩⟩
      rw [(hdist_part u).1] at hy_mem
      have hd2 : G.dist u y = 2 := (Finset.mem_filter.mp hy_mem).2
      rw [G.dist_eq_one_iff_adj.mpr (hclq (by simp) (by simp) huy_ne)] at hd2; omega
    have hquad : (cycleGraph 4).Free G := by
      rw [free_cycleGraph_four_iff_card_commonNeighbors_le_one]
      intro u w huw
      rw [Finset.card_le_one_iff]
      intro x₁ x₂ hx₁ hx₂
      by_contra hx₁₂
      exact Finset.disjoint_left.mp
        ((hdist_part u).2 (Finset.mem_inter.mp hx₁).1 (Finset.mem_inter.mp hx₂).1 hx₁₂)
        (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x₁ w).mpr
          ((G.mem_neighborFinset w x₁).mp (Finset.mem_inter.mp hx₁).2).symm,
          Finset.notMem_singleton.mpr huw.symm⟩)
        (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset x₂ w).mpr
          ((G.mem_neighborFinset w x₂).mp (Finset.mem_inter.mp hx₂).2).symm,
          Finset.notMem_singleton.mpr huw.symm⟩)
    exact ⟨inferInstance, hdiam,
      girth_eq_five_of_diam_two_of_free hediam_ne_top hdiam htri hquad hd_ge_two hreg⟩

/-- Odd-Moore-bound characterization of Moore graphs of diameter $2$: on a finite vertex type, `G`
is a Moore graph of diameter $2$ if and only if `G` has diameter $2$ and is $d$-regular of order
`mooreBoundOdd d 2` for some $d \in \mathbb{N}$. -/
theorem isMooreGraphDiamTwo_iff_mooreBoundOdd {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.IsMooreGraphDiamTwo ↔
      G.diam = 2 ∧ ∃ d : ℕ, G.IsRegularOfDegree d ∧ Fintype.card V = mooreBoundOdd d 2 := by
  simp_rw [mooreBoundOdd_two_right]
  exact isMooreGraphDiamTwo_iff_exists_isRegularOfDegree

/-- The $5$-cycle `cycleGraph 5` is a Moore graph of diameter $2$. -/
theorem isMooreGraphDiamTwo_cycleGraph_five : (cycleGraph 5).IsMooreGraphDiamTwo :=
  ⟨inferInstance, (isSelfCentered_cycleGraph 5).diam_eq, girth_cycleGraph_of_three_le (by omega)⟩

private lemma petersenGraph_adj_or_common :
    ∀ u v : Fin 5 × Bool, u = v ∨ petersenGraph.Adj u v ∨
      ∃ w : Fin 5 × Bool, petersenGraph.Adj u w ∧ petersenGraph.Adj w v := by decide

/-- The Petersen graph `petersenGraph` is a Moore graph of diameter $2$. -/
theorem isMooreGraphDiamTwo_petersenGraph : petersenGraph.IsMooreGraphDiamTwo := by
  rw [isMooreGraphDiamTwo_iff_exists_isRegularOfDegree]
  have hediam_le : petersenGraph.ediam ≤ 2 := ediam_le_of_edist_le fun u v ↦ by
    rcases petersenGraph_adj_or_common u v with rfl | hadj | ⟨w, huw, hwv⟩
    · simp
    · exact (petersenGraph.edist_le (Walk.cons hadj Walk.nil)).trans (by norm_num)
    · exact petersenGraph.edist_le (Walk.cons huw (Walk.cons hwv Walk.nil))
  have hediam_ge : (2 : ℕ∞) ≤ petersenGraph.ediam := by
    let u : Fin 5 × Bool := (0, false)
    let v : Fin 5 × Bool := (2, false)
    have hed : petersenGraph.edist u v ≤ 2 := edist_le_ediam.trans hediam_le
    have hne0 : petersenGraph.edist u v ≠ 0 := by simp [show u ≠ v by decide]
    have hne1 : petersenGraph.edist u v ≠ 1 :=
      fun h1 ↦ (show ¬ petersenGraph.Adj u v by decide) (petersenGraph.edist_eq_one_iff_adj.mp h1)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hed)
    have hk2 : (2 : ℕ∞) ≤ petersenGraph.edist u v := by
      rw [← hk] at hed hne0 hne1 ⊢; norm_cast at hed hne0 hne1 ⊢; omega
    exact hk2.trans edist_le_ediam
  have hdiam : petersenGraph.diam = 2 := by simp [diam, le_antisymm hediam_le hediam_ge]
  exact ⟨hdiam, 3, isRegularOfDegree_petersenGraph, by decide⟩

end MooreDiamTwo

/-! ### 2. Yamaguchi's First Zagreb Upper Bound and Equality Characterization -/

section YamaguchiFirstZagreb

private lemma sum_sum_neighborFinset_degree_eq_sum_degree_sq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v = ∑ u : V, G.degree u ^ 2 := by
  classical
  have hflt : ∀ u : V, Finset.univ.filter (fun v : V ↦ G.Adj u v) = G.neighborFinset u :=
    fun u ↦ by ext v; simp [G.mem_neighborFinset]
  calc ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v
      = ∑ u : V, ∑ v : V, if G.Adj u v then G.degree v else 0 :=
          Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.sum_filter, hflt u]
    _ = ∑ v : V, ∑ u : V, if G.Adj v u then G.degree v else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by simp [adj_comm]
    _ = ∑ v : V, G.degree v ^ 2 := Finset.sum_congr rfl fun v _ ↦ by
          rw [← Finset.sum_filter, hflt v, Finset.sum_const, G.card_neighborFinset_eq_degree,
            smul_eq_mul, sq]

private lemma sum_neighborFinset_degree_add_one_add_card_dist_ge_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (htri : G.CliqueFree 3)
    (hquad : (cycleGraph 4).Free G) (u : V) :
    (∑ v ∈ G.neighborFinset u, G.degree v) + 1 +
      (Finset.univ.filter fun w : V ↦ 3 ≤ G.dist u w).card = Fintype.card V := by
  have hsum := sum_neighborFinset_degree_eq_degree_add_card_dist_two htri hquad u
  have hpart := card_univ_eq_one_add_degree_add_dist_two_add_dist_ge_three hG u
  omega

private lemma exists_dist_eq_of_le_dist {V : Type*} {G : SimpleGraph V} {u : V} :
    ∀ {d : ℕ} {z : V}, G.dist u z = d → ∀ m ≤ d, ∃ x : V, G.dist u x = m
  | 0, _, _, m, hm => ⟨u, by simp [Nat.le_zero.mp hm]⟩
  | k + 1, z, hd, m, hm => by
    by_cases hmk : m = k + 1
    · exact ⟨z, hmk ▸ hd⟩
    · obtain ⟨p, hp⟩ := G.exists_walk_of_dist_ne_zero (u := u) (v := z) (by omega)
      have hpr_len : p.reverse.length = k + 1 := by rw [Walk.length_reverse, hp, hd]
      match p.reverse, hpr_len with
      | .nil, h => simp at h
      | .cons (v := z') hzz' q, h =>
        have hq_len : q.length = k := by simpa using h
        have hle_k : G.dist u z' ≤ k := by
          have hqr : q.reverse.length = k := by rw [Walk.length_reverse, hq_len]
          exact hqr ▸ G.dist_le q.reverse
        have hge_k : k ≤ G.dist u z' := by
          obtain ⟨p₀, hp₀⟩ := q.reverse.reachable.exists_walk_length_eq_dist
          have hle_uz : G.dist u z ≤ p₀.length + 1 := by
            have hc_len : (p₀.concat hzz'.symm).length = p₀.length + 1 := by simp
            exact hc_len ▸ G.dist_le (p₀.concat hzz'.symm)
          omega
        exact exists_dist_eq_of_le_dist (le_antisymm hle_k hge_k) m (by omega)

private lemma image_dist_filter_ge_three_eq_Icc {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    ((Finset.univ.filter fun w : V ↦ 3 ≤ G.dist u w).image (G.dist u)) =
      Finset.Icc 3 (G.eccent u).toNat := by
  classical
  ext m
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
  refine ⟨fun ⟨w, hw3, hm⟩ ↦ ⟨hm ▸ hw3, hm ▸ hG.dist_le_toNat_eccent u w⟩, fun ⟨hm3, hme⟩ ↦ ?_⟩
  obtain ⟨z, hz⟩ := hG.exists_dist_eq_toNat_eccent u
  obtain ⟨x, hx⟩ := exists_dist_eq_of_le_dist hz m hme
  exact ⟨x, hx ▸ hm3, hx⟩

private lemma toNat_eccent_sub_two_le_card_dist_ge_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    (G.eccent u).toNat - 2 ≤ (Finset.univ.filter fun w : V ↦ 3 ≤ G.dist u w).card := by
  classical
  have hle : (Finset.Icc 3 (G.eccent u).toNat).card ≤
      (Finset.univ.filter fun w : V ↦ 3 ≤ G.dist u w).card := by
    rw [← image_dist_filter_ge_three_eq_Icc hG u]; exact Finset.card_image_le
  rw [Nat.card_Icc] at hle; omega

/-- **Yamaguchi's first Zagreb upper bound** (2008): for every connected triangle-free and
$C_4$-free finite simple graph `G`,
$M_1(G) \le |V|(|V| + 1 - r(G))$. -/
theorem Connected.firstZagrebIndex_le_card_mul_card_add_one_sub_radius {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (htri : G.CliqueFree 3)
    (hquad : (cycleGraph 4).Free G) :
    G.firstZagrebIndex ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) + 1 - (G.radius.toNat : ℝ)) := by
  classical
  have : Nonempty V := hG.nonempty
  set n := Fintype.card V
  set r := G.radius.toNat
  have hr_le : r ≤ n + 1 := by
    obtain ⟨u₀⟩ := ‹Nonempty V›
    have h1 := hG.toNat_radius_le_toNat_eccent u₀
    have h2 := toNat_eccent_sub_two_le_card_dist_ge_three hG u₀
    have h3 := sum_neighborFinset_degree_add_one_add_card_dist_ge_three hG htri hquad u₀
    omega
  have hnat_bound : ∑ u : V, G.degree u ^ 2 ≤ n * (n + 1 - r) := by
    rw [← sum_sum_neighborFinset_degree_eq_sum_degree_sq]
    have hv_le : ∀ u : V, ∑ v ∈ G.neighborFinset u, G.degree v ≤ n + 1 - r := fun u ↦ by
      have hpart := sum_neighborFinset_degree_add_one_add_card_dist_ge_three hG htri hquad u
      have h1 := hG.toNat_radius_le_toNat_eccent u
      have h2 := toNat_eccent_sub_two_le_card_dist_ge_three hG u
      omega
    exact (Finset.sum_le_sum fun u _ ↦ hv_le u).trans_eq (by simp [n])
  rw [G.firstZagrebIndex_eq_sum_degree_sq]
  have hcast : ((∑ u : V, G.degree u ^ 2 : ℕ) : ℝ) ≤ ((n * (n + 1 - r) : ℕ) : ℝ) := by
    exact_mod_cast hnat_bound
  have hrhs : ((n * (n + 1 - r) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1 - (r : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_sub hr_le, Nat.cast_add, Nat.cast_one]
  simpa [hrhs] using hcast

private lemma exists_unique_dist_of_card_dist_ge_three_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {u : V} {r : ℕ} (he : (G.eccent u).toNat = r)
    (hcard : (Finset.univ.filter fun w : V ↦ 3 ≤ G.dist u w).card = r - 2)
    {m : ℕ} (hm3 : 3 ≤ m) (hmr : m ≤ r) : ∃! x : V, G.dist u x = m := by
  classical
  let D₃ := Finset.univ.filter (fun w : V ↦ 3 ≤ G.dist u w)
  have himg := image_dist_filter_ge_three_eq_Icc hG u
  have himg_card : (D₃.image (G.dist u)).card = D₃.card := by
    change ((Finset.univ.filter fun w : V ↦ 3 ≤ G.dist u w).image (G.dist u)).card = D₃.card
    rw [himg, he, Nat.card_Icc]
    change r + 1 - 3 = (Finset.univ.filter fun w : V ↦ 3 ≤ G.dist u w).card; omega
  have hinj : (D₃ : Set V).InjOn (G.dist u) := Finset.card_image_iff.mp himg_card
  have hm_mem : m ∈ D₃.image (G.dist u) := by
    change m ∈ (Finset.univ.filter fun w : V ↦ 3 ≤ G.dist u w).image (G.dist u)
    rw [himg, he]; exact Finset.mem_Icc.mpr ⟨hm3, hmr⟩
  obtain ⟨x, hxD, hxm⟩ := Finset.mem_image.mp hm_mem
  exact ⟨x, hxm, fun y hy ↦ hinj (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy ▸ hm3⟩)
    hxD (hy.trans hxm.symm)⟩

private lemma not_four_le_radius_of_yamaguchi_eq {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {r : ℕ} (hr4 : 4 ≤ r) (he : ∀ u : V, (G.eccent u).toNat = r)
    (huniq : ∀ (u : V) {m : ℕ}, 3 ≤ m → m ≤ r → ∃! x : V, G.dist u x = m) : False := by
  cases nonempty_fintype V
  obtain ⟨u₀⟩ := hG.nonempty
  obtain ⟨xr, hxr_dist, hxr_uniq⟩ := huniq u₀ (m := r) (by omega) (le_refl r)
  obtain ⟨xrm1, hxrm1_dist, hxrm1_uniq⟩ := huniq u₀ (m := r - 1) (by omega) (by omega)
  have hxr_nbr : ∀ w : V, G.Adj xr w → w = xrm1 := fun w hxw ↦ by
    have hle_r : G.dist u₀ w ≤ r := he u₀ ▸ hG.dist_le_toNat_eccent u₀ w
    obtain ⟨p₀, hp₀⟩ := (hG u₀ w).exists_walk_length_eq_dist
    have hc_len : (p₀.concat hxw.symm).length = p₀.length + 1 := by simp
    have hle_uxr : G.dist u₀ xr ≤ p₀.length + 1 := hc_len ▸ G.dist_le (p₀.concat hxw.symm)
    have hne_r : G.dist u₀ w ≠ r := fun hwr ↦ hxw.ne (hxr_uniq w hwr).symm
    exact hxrm1_uniq w (by omega)
  obtain ⟨z, hz⟩ := hG.exists_dist_eq_toNat_eccent xrm1
  rw [he xrm1] at hz
  have hz_ne_xr : z ≠ xr := fun hzx ↦ by
    obtain ⟨p, hp⟩ := (hG u₀ xr).exists_walk_length_eq_dist
    have hpr : p.reverse.length = r := by rw [Walk.length_reverse, hp, hxr_dist]
    match p.reverse, hpr with
    | .nil, h => simp at h; omega
    | .cons (v := w₀) h_adj _, _ =>
      have hw_eq : w₀ = xrm1 := hxr_nbr w₀ h_adj
      have hd1 : G.dist xrm1 xr = 1 := G.dist_eq_one_iff_adj.mpr (hw_eq ▸ h_adj.symm)
      rw [hzx] at hz; omega
  obtain ⟨q, hq⟩ := (hG xr z).exists_walk_length_eq_dist
  have hq_pos : 0 < q.length := hq ▸ (hG xr z).pos_dist_of_ne hz_ne_xr.symm
  match q, hq, hq_pos with
  | .nil, _, hpos => simp at hpos
  | .cons (v := w₁) h_adj q', hq_len, _ =>
    have hw_eq : w₁ = xrm1 := hxr_nbr w₁ h_adj
    have hq'_ge : r ≤ q'.length := hz ▸ hw_eq ▸ G.dist_le q'
    have hxr_le : G.dist xr z ≤ r := he xr ▸ hG.dist_le_toNat_eccent xr z
    simp only [Walk.length_cons] at hq_len; omega

private lemma exists_sq_of_mul_sq_eq_sq {x y z : ℕ} (hz : z ≠ 0) (h : x ^ 2 * y = z ^ 2) :
    ∃ a : ℕ, y = a ^ 2 := by
  have hx : x ≠ 0 := by rintro rfl; exact pow_ne_zero 2 hz (by simpa using h.symm)
  obtain ⟨a, rfl⟩ := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp ⟨y, h.symm⟩
  exact ⟨a, Nat.eq_of_mul_eq_mul_left (by positivity : 0 < x ^ 2) (by linear_combination h)⟩

private lemma exists_int_mul_sqrt_eq_trace_of_isHermitian_cube {V : Type*} [Fintype V]
    {T : Matrix V V ℝ} (hT : T.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hcube : T * (T * T) = c • T) :
    ∃ m : ℤ, (m : ℝ) * Real.sqrt c = T.trace := by
  classical
  have heig : ∀ i : V, ∃ z : ℤ, hT.eigenvalues i = (z : ℝ) * Real.sqrt c := fun i ↦ by
    let v : V → ℝ := ⇑(hT.eigenvectorBasis i)
    set μ : ℝ := hT.eigenvalues i
    have hv_ne : v ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hT.eigenvectorBasis.orthonormal.ne_zero i)
    have hTv : T.mulVec v = μ • v := hT.mulVec_eigenvectorBasis i
    have hT2v : (T * T).mulVec v = (μ * μ) • v := by
      rw [← Matrix.mulVec_mulVec, hTv, Matrix.mulVec_smul, hTv, smul_smul]
    have hT3v : (T * (T * T)).mulVec v = (μ * μ * μ) • v := by
      rw [← Matrix.mulVec_mulVec, hT2v, Matrix.mulVec_smul, hTv, smul_smul, mul_assoc]
    have hcTv : (T * (T * T)).mulVec v = (c * μ) • v := by
      rw [hcube, Matrix.smul_mulVec, hTv, smul_smul]
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hv_ne
    have hval := congrFun (hT3v.symm.trans hcTv) x
    simp only [Pi.smul_apply, smul_eq_mul] at hval
    have hpoly : μ * (μ - Real.sqrt c) * (μ + Real.sqrt c) = 0 := by
      have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc
      have hsub : (μ * μ * μ - c * μ) * v x = 0 := by linarith
      have h0 : μ * μ * μ - c * μ = 0 := (mul_eq_zero.mp hsub).resolve_right hx
      have hid : μ * (μ - Real.sqrt c) * (μ + Real.sqrt c) =
          μ * μ * μ - (Real.sqrt c * Real.sqrt c) * μ := by ring
      rw [hid, hsq]; exact h0
    rcases mul_eq_zero.mp hpoly with h1 | hplus
    · rcases mul_eq_zero.mp h1 with h0 | hminus
      · exact ⟨0, by simp [h0]⟩
      · exact ⟨1, by simp; linarith⟩
    · exact ⟨-1, by simp; linarith⟩
  choose z hz using heig
  refine ⟨∑ i : V, z i, ?_⟩
  rw [hT.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ (hz i).symm

private lemma exists_nat_sq_of_isHermitian_cube_half_trace {V : Type*} [Fintype V]
    {T : Matrix V V ℝ} (hT : T.IsHermitian) {c d : ℕ} (hd : d ≠ 0)
    (hcube : T * (T * T) = (c : ℝ) • T) (htr : T.trace = (d : ℝ) / 2) :
    ∃ a : ℕ, c = a ^ 2 := by
  obtain ⟨m, hm⟩ := exists_int_mul_sqrt_eq_trace_of_isHermitian_cube hT (Nat.cast_nonneg c) hcube
  have hm_sq : (m.natAbs : ℝ) ^ 2 = (m : ℝ) ^ 2 := by
    have h2 := congrArg (Int.cast (R := ℝ)) (Int.natAbs_pow_two m)
    rwa [Int.cast_pow, Int.cast_pow, Int.cast_natCast] at h2
  have hsq_real : ((2 * m.natAbs : ℕ) : ℝ) ^ 2 * (c : ℝ) = (d : ℝ) ^ 2 := by
    have hsq_sqrt : Real.sqrt (c : ℝ) ^ 2 = (c : ℝ) := Real.sq_sqrt (Nat.cast_nonneg c)
    push_cast
    calc (2 * (m.natAbs : ℝ)) ^ 2 * (c : ℝ)
        = 4 * ((m.natAbs : ℝ) ^ 2 * Real.sqrt (c : ℝ) ^ 2) := by rw [hsq_sqrt]; ring
      _ = 4 * ((m : ℝ) * Real.sqrt (c : ℝ)) ^ 2 := by rw [hm_sq]; ring
      _ = 4 * T.trace ^ 2 := by rw [hm]
      _ = (d : ℝ) ^ 2 := by rw [htr]; ring
  exact exists_sq_of_mul_sq_eq_sq hd (by exact_mod_cast hsq_real)

private lemma deg_eq_two_of_antipodal_regular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (htri : G.CliqueFree 3)
    (hquad : (cycleGraph 4).Free G) {k : ℕ} (hk2 : 2 ≤ k) (hreg : G.IsRegularOfDegree k)
    (hcard : Fintype.card V = k ^ 2 + 2) {σ : V → V} (hσ_inv : Function.Involutive σ)
    (hσ_dist : ∀ u v : V, G.dist u v = 3 ↔ v = σ u) (hσ_le3 : ∀ u v : V, G.dist u v ≤ 3)
    (hσ_aut : ∀ u v : V, G.Adj (σ u) (σ v) ↔ G.Adj u v) : k = 2 := by
  classical
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  let P : Matrix V V ℝ := Matrix.of fun u v ↦ if v = σ u then 1 else 0
  let J : Matrix V V ℝ := Matrix.of fun _ _ ↦ 1
  have hσ_ne : ∀ u : V, σ u ≠ u := fun u heq ↦ by
    have hd3 := (hσ_dist u (σ u)).mpr rfl; rw [heq, dist_self] at hd3; omega
  have hσ_nadj : ∀ u : V, ¬ G.Adj u (σ u) := fun u hadj ↦ by
    have hd3 := (hσ_dist u (σ u)).mpr rfl; rw [G.dist_eq_one_iff_adj.mpr hadj] at hd3; omega
  have hswap : ∀ u v : V, (u = σ v) ↔ (v = σ u) :=
    fun u v ↦ ⟨fun h ↦ by rw [h, hσ_inv v], fun h ↦ by rw [h, hσ_inv u]⟩
  have hA_symm : A.IsSymm := by
    ext u v; simp [A, Matrix.transpose_apply, adjMatrix_apply, adj_comm]
  have hP_symm : P.IsSymm := by ext u v; simp [P, Matrix.transpose_apply, hswap u v]
  have hJ_symm : J.IsSymm := by ext u v; simp [J]
  have hPP : P * P = 1 := by
    ext u v
    simp only [P, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hσ_inv u, Matrix.one_apply]
    by_cases huv : u = v <;> simp [huv, eq_comm]
  have hPA : P * A = A * P := by
    ext u v
    have h1 : (P * A) u v = A (σ u) v := by simp [P, Matrix.mul_apply]
    have h2 : (A * P) u v = A u (σ v) := by simp [P, Matrix.mul_apply, hswap v]
    have hadj_iff : G.Adj (σ u) v ↔ G.Adj u (σ v) := by rw [← hσ_aut (σ u) v, hσ_inv u]
    rw [h1, h2]; simp [A, adjMatrix_apply, hadj_iff]
  have hPJ : P * J = J := by ext u v; simp [P, J, Matrix.mul_apply]
  have hJP : J * P = J := by ext u v; simp [P, J, Matrix.mul_apply, hswap v]
  have hAJ : A * J = (k : ℝ) • J := by
    ext u v
    simp only [A, J, Matrix.mul_apply, Matrix.of_apply, mul_one, adjMatrix_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfeq : Finset.univ.filter (fun w : V ↦ G.Adj u w) = G.neighborFinset u := by
      ext w; simp [G.mem_neighborFinset]
    rw [hfeq, G.card_neighborFinset_eq_degree, hreg u]
  have hJA : J * A = (k : ℝ) • J := by
    rw [← hJ_symm.eq, ← hA_symm.eq, ← Matrix.transpose_mul, hAJ, Matrix.transpose_smul,
      hJ_symm.eq]
  have hJJ : J * J = (n : ℝ) • J := by ext u v; simp [J, Matrix.mul_apply, n]
  have hAA : A * A = ((k : ℝ) - 1) • (1 : Matrix V V ℝ) + J - A - P := by
    ext u v
    have hlhs : (A * A) u v = ((G.neighborFinset u ∩ G.neighborFinset v).card : ℝ) := by
      simp only [A, Matrix.mul_apply, adjMatrix_apply, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext w; simp [G.mem_neighborFinset, adj_comm, and_comm]
    rw [hlhs]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      A, J, P, Matrix.of_apply, adjMatrix_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv; simp [G.card_neighborFinset_eq_degree, hreg u, (hσ_ne u).symm]
    · by_cases hadj : G.Adj u v
      · have hemp : G.neighborFinset u ∩ G.neighborFinset v = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
          exact not_adj_of_cliqueFree_three htri hadj
            ((G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw).1)
            ((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).2)
        simp [hemp, huv, hadj, show v ≠ σ u from fun h ↦ hσ_nadj u (h ▸ hadj)]
      · by_cases hvσ : v = σ u
        · subst hvσ
          have hemp : G.neighborFinset u ∩ G.neighborFinset (σ u) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
            have huw := (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw).1
            have hσw := (G.mem_neighborFinset (σ u) w).mp (Finset.mem_inter.mp hw).2
            have hdle : G.dist u (σ u) ≤ 2 :=
              G.dist_le (Walk.cons huw (Walk.cons hσw.symm Walk.nil))
            have hd3 := (hσ_dist u (σ u)).mpr rfl; omega
          simp [hemp, huv, hadj]
        · have hd2 : G.dist u v = 2 := by
            have hle3 := hσ_le3 u v
            have hne3 : G.dist u v ≠ 3 := fun h3 ↦ hvσ ((hσ_dist u v).mp h3)
            have hne1 : G.dist u v ≠ 1 := fun h1 ↦ hadj (G.dist_eq_one_iff_adj.mp h1)
            have hpos : 0 < G.dist u v := (hG u v).pos_dist_of_ne huv
            omega
          obtain ⟨x₀, ⟨hux₀, hvx₀⟩, _⟩ := exists_unique_common_of_dist_eq_two hquad hd2
          have hc1 : (G.neighborFinset u ∩ G.neighborFinset v).card = 1 := by
            have hle1 := free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp hquad huv
            have hpos1 : 0 < (G.neighborFinset u ∩ G.neighborFinset v).card :=
              Finset.card_pos.mpr ⟨x₀, Finset.mem_inter.mpr
                ⟨(G.mem_neighborFinset u x₀).mpr hux₀, (G.mem_neighborFinset v x₀).mpr hvx₀⟩⟩
            omega
          simp [hc1, huv, hadj, hvσ]
  let S : Matrix V V ℝ := (2 : ℝ) • A + 1
  have hS_symm : S.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hA_symm.eq,
      Matrix.transpose_one]
  have hSS : S * S = (4 : ℝ) • J + (4 * (k : ℝ) - 3) • (1 : Matrix V V ℝ) - (4 : ℝ) • P := by
    have hexp : S * S = (4 : ℝ) • (A * A) + (4 : ℝ) • A + 1 := by
      simp only [S, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul]
      ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hexp, hAA]
    ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have htr1 : (1 : Matrix V V ℝ).trace = (n : ℝ) := by simp [Matrix.trace, n]
  have htrJ : J.trace = (n : ℝ) := by simp [Matrix.trace, J, n]
  have htrA : A.trace = 0 := by simp [Matrix.trace, A]
  have htrP : P.trace = 0 := by simp [Matrix.trace, P, (hσ_ne _).symm]
  have htrAP : (A * P).trace = 0 := by
    have hdiag : ∀ u : V, (A * P) u u = 0 := fun u ↦ by
      simp [A, P, Matrix.mul_apply, hswap u, adjMatrix_apply, hσ_nadj u]
    simp [Matrix.trace, Matrix.diag, hdiag]
  have hn_eq : (n : ℝ) = (k : ℝ) ^ 2 + 2 := by exact_mod_cast hcard
  have hPS_comm : P * S = S * P := by
    simp only [S, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, hPA]
  have hprod_cube : ∀ {E : Matrix V V ℝ} {c : ℝ}, E.IsSymm → E * S = S * E → E * E = E →
      (S * S) * E = c • E →
      (S * E).IsHermitian ∧ (S * E) * ((S * E) * (S * E)) = c • (S * E) := by
    intro E c hEs hES hEE hSSE
    refine ⟨by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul, hEs.eq,
      hS_symm.eq, hES], ?_⟩
    have h2 : (S * E) * (S * E) = c • E := by
      calc (S * E) * (S * E) = S * (E * S) * E := by simp [Matrix.mul_assoc]
        _ = (S * S) * (E * E) := by rw [hES]; simp [Matrix.mul_assoc]
        _ = c • E := by rw [hEE, hSSE]
    rw [h2, Matrix.mul_smul, Matrix.mul_assoc, hEE]
  let Em : Matrix V V ℝ := (1 / 2 : ℝ) • (1 - P)
  let Tm : Matrix V V ℝ := S * Em
  have hEm_symm : Em.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one,
      hP_symm.eq]
  have hSEm_comm : Em * S = S * Em := by
    simp only [Em, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, one_mul, mul_one, hPS_comm]
  have hEmEm : Em * Em = Em := by
    simp only [Em, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, one_mul, mul_one, hPP]
    ext u v; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hPEm : P * Em = -Em := by
    simp only [Em, Matrix.mul_smul, mul_sub, mul_one, hPP]
    ext u v; simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hSSEm : (S * S) * Em = ((4 * k + 1 : ℕ) : ℝ) • Em := by
    rw [hSS, sub_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul,
      show J * Em = 0 by simp [Em, mul_sub, hJP], hPEm]
    push_cast; ext u v
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      Matrix.neg_apply, smul_eq_mul]; ring
  obtain ⟨hTm_herm, hTm3⟩ := hprod_cube hEm_symm hSEm_comm hEmEm hSSEm
  have hTm_tr : Tm.trace = ((k ^ 2 + 2 : ℕ) : ℝ) / 2 := by
    have hexp : Tm = A - A * P + (1 / 2 : ℝ) • (1 : Matrix V V ℝ) - (1 / 2 : ℝ) • P := by
      simp only [Tm, S, Em, Matrix.mul_smul, add_mul, mul_sub, mul_one, one_mul, Matrix.smul_mul]
      ext u v
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hexp, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, htrA, htrAP, htr1, htrP, hn_eq]
    push_cast; simp only [smul_eq_mul]; ring
  obtain ⟨a, ha⟩ := exists_nat_sq_of_isHermitian_cube_half_trace hTm_herm
    (by positivity : k ^ 2 + 2 ≠ 0) hTm3 hTm_tr
  by_cases hk2_eq : k = 2
  · exact hk2_eq
  · exfalso
    have hk_ne3 : k ≠ 3 := by rintro rfl; rcases le_or_gt a 3 with _ | _ <;> nlinarith
    have hk_ne4 : k ≠ 4 := by rintro rfl; rcases le_or_gt a 4 with _ | _ <;> nlinarith
    have hk5 : 5 ≤ k := by omega
    let Ep : Matrix V V ℝ := (1 / 2 : ℝ) • (1 + P) - (1 / (n : ℝ)) • J
    let Tp : Matrix V V ℝ := S * Ep
    have hEp_symm : Ep.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
        Matrix.transpose_one, hP_symm.eq, Matrix.transpose_smul, hJ_symm.eq]
    have hJS_comm : J * S = S * J := by
      simp only [S, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
        hJA, hAJ]
    have hSEp_comm : Ep * S = S * Ep := by
      simp only [Ep, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
        one_mul, mul_one, hPS_comm, hJS_comm]
    have hJEp : J * Ep = 0 := by
      simp only [Ep, mul_sub, Matrix.mul_smul, mul_add, mul_one, hJP, hJJ, smul_smul]
      ext u v
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply,
        smul_eq_mul]; field_simp [hn_ne]; ring
    have hPEp : P * Ep = Ep := by
      simp only [Ep, mul_sub, Matrix.mul_smul, mul_add, mul_one, hPP, hPJ]
      ext u v
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    have hEpEp : Ep * Ep = Ep := by
      calc Ep * Ep = (1 / 2 : ℝ) • (Ep + P * Ep) - (1 / (n : ℝ)) • (J * Ep) := by
              simp [Ep, sub_mul, add_mul]
        _ = (1 / 2 : ℝ) • (Ep + Ep) - 0 := by rw [hPEp, hJEp, smul_zero]
        _ = Ep := by
              ext u v
              simp only [sub_zero, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    have hSSEp : (S * S) * Ep = ((4 * k - 7 : ℕ) : ℝ) • Ep := by
      rw [hSS, sub_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul,
        hJEp, hPEp, Nat.cast_sub (by omega)]; push_cast
      ext u v
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul]; ring
    obtain ⟨hTp_herm, hTp3⟩ := hprod_cube hEp_symm hSEp_comm hEpEp hSSEp
    have hSJ : S * J = (2 * (k : ℝ) + 1) • J := by
      simp only [S, add_mul, Matrix.smul_mul, one_mul, hAJ, smul_smul]
      ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hTp_tr : Tp.trace = ((k ^ 2 - 4 * k : ℕ) : ℝ) / 2 := by
      have hexp : Tp = A + A * P + (1 / 2 : ℝ) • (1 : Matrix V V ℝ) + (1 / 2 : ℝ) • P -
          ((1 / (n : ℝ)) * (2 * (k : ℝ) + 1)) • J := by
        have h1 : Tp = S * ((1 / 2 : ℝ) • (1 + P)) - (1 / (n : ℝ)) • (S * J) := by
          simp only [Tp, Ep, mul_sub, Matrix.mul_smul]
        rw [h1, hSJ, smul_smul]
        simp only [S, Matrix.mul_smul, add_mul, mul_add, Matrix.smul_mul, mul_one, one_mul]
        ext u v; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hexp, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, htrA, htrAP, htr1, htrP, htrJ]
      simp only [smul_eq_mul]
      have hmul_n : (1 / (n : ℝ)) * (2 * (k : ℝ) + 1) * (n : ℝ) = 2 * (k : ℝ) + 1 := by
        field_simp [hn_ne]
      have hle4k : 4 * k ≤ k ^ 2 := by nlinarith
      rw [hmul_n, hn_eq, Nat.cast_sub hle4k]; push_cast; ring
    have hnz2 : k ^ 2 - 4 * k ≠ 0 := by
      have : 4 * k < k ^ 2 := by nlinarith
      omega
    obtain ⟨b, hb⟩ := exists_nat_sq_of_isHermitian_cube_half_trace hTp_herm hnz2 hTp3 hTp_tr
    have hdiff : b ^ 2 + 8 = a ^ 2 := by omega
    rcases le_or_gt a b with hab | hba
    · nlinarith [Nat.pow_le_pow_left hab 2]
    · nlinarith [Nat.pow_le_pow_left (show b + 1 ≤ a by omega) 2]

private lemma iso_cycleGraph_six_of_cycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 6) (hreg : G.IsRegularOfDegree 2)
    {v₀ v₁ v₂ v₃ v₄ v₅ : V} (hnodup : [v₀, v₁, v₂, v₃, v₄, v₅].Nodup)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h45 : G.Adj v₄ v₅) (h50 : G.Adj v₅ v₀) :
    Nonempty (G ≃g cycleGraph 6) := by
  classical
  let L : List V := [v₀, v₁, v₂, v₃, v₄, v₅]
  let f : Fin 6 → V := L.get
  have hinj : Function.Injective f := List.nodup_iff_injective_get.mp hnodup
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard]⟩
  have hadj_iff : ∀ {v a b : V}, G.Adj v a → G.Adj v b → a ≠ b →
      ∀ w, G.Adj v w ↔ w = a ∨ w = b := fun {v a b} hva hvb hab w ↦ by
    have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with hza | hz'
      · exact hza ▸ (G.mem_neighborFinset v a).mpr hva
      · exact (Finset.mem_singleton.mp hz') ▸ (G.mem_neighborFinset v b).mpr hvb
    have heq := (Finset.eq_of_subset_of_card_le hsub
      (by rw [G.card_neighborFinset_eq_degree, hreg v, Finset.card_pair hab])).symm
    rw [← G.mem_neighborFinset, heq, Finset.mem_insert, Finset.mem_singleton]
  have hf_prev : ∀ i : Fin 6, G.Adj (f i) (f (i - 1)) := fun i ↦ by
    fin_cases i
    · exact h50.symm
    · exact h01.symm
    · exact h12.symm
    · exact h23.symm
    · exact h34.symm
    · exact h45.symm
  have hf_next : ∀ i : Fin 6, G.Adj (f i) (f (i + 1)) := fun i ↦ by
    fin_cases i
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h45
    · exact h50
  have hc6 : ∀ i j : Fin 6, (cycleGraph 6).Adj i j ↔ j = i - 1 ∨ j = i + 1 := by decide
  have hne_pn : ∀ i : Fin 6, i - 1 ≠ i + 1 := by decide
  let eV : Fin 6 ≃ V := Equiv.ofBijective f hbij
  have hadj_map : ∀ i j : Fin 6, G.Adj (eV i) (eV j) ↔ (cycleGraph 6).Adj i j := fun i j ↦ by
    simp only [eV, Equiv.ofBijective_apply]
    rw [hadj_iff (hf_prev i) (hf_next i) (hinj.ne (hne_pn i)) (f j),
      hinj.eq_iff, hinj.eq_iff, hc6 i j]
  exact ⟨({ toEquiv := eV, map_rel_iff' := @hadj_map } : cycleGraph 6 ≃g G).symm⟩

private lemma iso_cycleGraph_six_of_radius_three_yamaguchi {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (htri : G.CliqueFree 3)
    (hquad : (cycleGraph 4).Free G) (he : ∀ u : V, (G.eccent u).toNat = 3)
    (huniq : ∀ u : V, ∃! y : V, G.dist u y = 3) :
    Nonempty (G ≃g cycleGraph 6) := by
  cases nonempty_fintype V
  classical
  let σ : V → V := fun u ↦ Classical.choose (huniq u).exists
  have hσ_spec : ∀ u : V, G.dist u (σ u) = 3 ∧ ∀ y : V, G.dist u y = 3 → y = σ u := fun u ↦ by
    have hc := Classical.choose_spec (huniq u).exists
    exact ⟨hc, fun y hy ↦ (huniq u).unique hy hc⟩
  have hσ_dist : ∀ u v : V, G.dist u v = 3 ↔ v = σ u :=
    fun u v ↦ ⟨(hσ_spec u).2 v, fun hv ↦ hv ▸ (hσ_spec u).1⟩
  have hσ_inv : Function.Involutive σ := fun u ↦
    ((hσ_dist (σ u) u).mp (by rw [dist_comm, (hσ_spec u).1])).symm
  have hσ_inj : Function.Injective σ := hσ_inv.injective
  have hσ_le3 : ∀ u v : V, G.dist u v ≤ 3 := fun u v ↦ he u ▸ hG.dist_le_toNat_eccent u v
  have hdeg_ge2 : ∀ v : V, 2 ≤ G.degree v := fun v ↦ by
    by_contra! hlt2
    have hpos_v : 0 < G.degree v := by
      have hex : ∀ {u' : V}, v ≠ u' → G.Walk v u' → 0 < G.degree v := by
        rintro u' hne (_ | ⟨hvw, _⟩)
        · exact False.elim (hne rfl)
        · rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset v _).mpr hvw⟩
      exact hex (fun h ↦ by have hd := (hσ_spec v).1; rw [← h, dist_self] at hd; omega)
        (hG v (σ v)).some
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp
      ((G.card_neighborFinset_eq_degree v).trans (by omega : G.degree v = 1))
    have hvw : G.Adj v w :=
      (G.mem_neighborFinset v w).mp (by rw [hw_eq]; exact Finset.mem_singleton_self w)
    let z := σ w
    have hdz : G.dist w z = 3 := (hσ_spec w).1
    have hzv : z ≠ v := fun hzv_eq ↦ by
      rw [hzv_eq, G.dist_eq_one_iff_adj.mpr hvw.symm] at hdz; omega
    obtain ⟨q, hq⟩ := (hG v z).exists_walk_length_eq_dist
    have hq_pos : 0 < q.length := hq ▸ (hG v z).pos_dist_of_ne hzv.symm
    have hvz_le : G.dist v z ≤ 3 := hσ_le3 v z
    have h_step : ∀ {b : V} (p : G.Walk v b), p.length = G.dist v b → 0 < p.length →
        G.dist v b ≤ 3 → G.dist w b = 3 → False := by
      intro b p hp_eq hp_pos hvb_le hwb3
      cases p with
      | nil => simp at hp_pos
      | @cons _ w' _ hvw' q' =>
        have hw'_eq : w' = w :=
          Finset.mem_singleton.mp (hw_eq ▸ (G.mem_neighborFinset v w').mpr hvw')
        have hq'_ge : 3 ≤ q'.length := hwb3 ▸ hw'_eq ▸ G.dist_le q'
        simp only [Walk.length_cons] at hp_eq; omega
    exact h_step q hq hq_pos hvz_le hdz
  have hdist_nbr_σ : ∀ (u z : V), G.Adj (σ u) z → G.dist u z = 2 := fun u z hσz ↦ by
    have hle3 := hσ_le3 u z
    have hne3 : G.dist u z ≠ 3 := fun h3 ↦ hσz.ne ((hσ_dist u z).mp h3).symm
    obtain ⟨p₀, hp₀⟩ := (hG u z).exists_walk_length_eq_dist
    have hc_len : (p₀.concat hσz.symm).length = p₀.length + 1 := by simp
    have h3 : 3 ≤ p₀.length + 1 := (hσ_spec u).1 ▸ hc_len ▸ G.dist_le (p₀.concat hσz.symm)
    omega
  have hdeg_σ_le : ∀ u : V, G.degree (σ u) ≤ G.degree u := fun u ↦ by
    have hex : ∀ z ∈ G.neighborFinset (σ u), ∃ x, G.Adj u x ∧ G.Adj z x := fun z hz ↦ by
      obtain ⟨x, hx, -⟩ := exists_unique_common_of_dist_eq_two hquad
        (hdist_nbr_σ u z ((G.mem_neighborFinset (σ u) z).mp hz))
      exact ⟨x, hx⟩
    let g : V → V := fun z ↦
      if hz : z ∈ G.neighborFinset (σ u) then Classical.choose (hex z hz) else u
    have hg_spec : ∀ {z : V} (hz : z ∈ G.neighborFinset (σ u)),
        G.Adj u (g z) ∧ G.Adj z (g z) := fun {z} hz ↦ by
      have hgeq : g z = Classical.choose (hex z hz) := by simp only [g, hz, ↓reduceDIte]
      rw [hgeq]; exact Classical.choose_spec (hex z hz)
    have hg_maps : Set.MapsTo g (G.neighborFinset (σ u) : Set V)
        (G.neighborFinset u : Set V) :=
      fun z hz ↦ (G.mem_neighborFinset u (g z)).mpr (hg_spec hz).1
    have hg_inj : Set.InjOn g (G.neighborFinset (σ u) : Set V) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
      obtain ⟨hug₁, hz₁g₁⟩ := hg_spec hz₁
      obtain ⟨_, hz₂g₂⟩ := hg_spec hz₂
      have hg₁_ne_σ : g z₁ ≠ σ u := fun h ↦ by
        have hd3 := (hσ_spec u).1; rw [← h, G.dist_eq_one_iff_adj.mpr hug₁] at hd3; omega
      have hz₂g₁ : G.Adj z₂ (g z₁) := heq ▸ hz₂g₂
      have hσz₁ : G.Adj (σ u) z₁ := (G.mem_neighborFinset (σ u) z₁).mp hz₁
      have hσz₂ : G.Adj (σ u) z₂ := (G.mem_neighborFinset (σ u) z₂).mp hz₂
      exact Finset.card_le_one_iff.mp
        (free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp hquad hg₁_ne_σ)
        (by simp [hz₁g₁.symm, hσz₁]) (by simp [hz₂g₁.symm, hσz₂])
    simpa [G.card_neighborFinset_eq_degree] using Finset.card_le_card_of_injOn g hg_maps hg_inj
  have hdeg_σ_eq : ∀ u : V, G.degree (σ u) = G.degree u := fun u ↦ by
    have h2 := hdeg_σ_le (σ u); rw [hσ_inv u] at h2; exact le_antisymm (hdeg_σ_le u) h2
  set k := G.maxDegree
  have : Nonempty V := hG.nonempty
  obtain ⟨u_max, hu_max_eq⟩ := G.exists_maximal_degree_vertex
  have hu_max : G.degree u_max = k := hu_max_eq.symm
  have hk2 : 2 ≤ k := hu_max ▸ hdeg_ge2 u_max
  have hstep_max : ∀ {u : V}, G.degree u = k →
      ∀ x : V, G.Adj u x → G.degree x = k ∧ G.Adj (σ u) (σ x) := by
    intro u hu_deg
    let y := σ u
    have hy_deg : G.degree y = k := (hdeg_σ_eq u).trans hu_deg
    have hz_prop : ∀ z ∈ G.neighborFinset y, G.degree z = k ∧ σ z ∈ G.neighborFinset u := by
      intro z hz
      have hyz : G.Adj y z := (G.mem_neighborFinset y z).mp hz
      have hduz : G.dist u z = 2 := hdist_nbr_σ u z hyz
      obtain ⟨gz, ⟨hugz, hzgz⟩, hgz_uniq⟩ := exists_unique_common_of_dist_eq_two hquad hduz
      have hy_ne_gz : y ≠ gz := fun h ↦ by
        have hd3 : G.dist u y = 3 := (hσ_spec u).1
        rw [h, G.dist_eq_one_iff_adj.mpr hugz] at hd3; omega
      let Mz : Finset V := (G.neighborFinset z \ {y}) \ {gz}
      have hMz_card : Mz.card + 2 = G.degree z := by
        have hc1 := card_neighborFinset_sdiff_singleton hyz.symm
        have hgz_in : ({gz} : Finset V) ⊆ G.neighborFinset z \ {y} :=
          Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr
            ⟨(G.mem_neighborFinset z gz).mpr hzgz, Finset.notMem_singleton.mpr hy_ne_gz.symm⟩)
        have hc2 := Finset.card_sdiff_add_card_eq_card hgz_in
        rw [Finset.card_singleton] at hc2
        change Mz.card + 1 = (G.neighborFinset z \ {y}).card at hc2; omega
      have hMz_dist2 : ∀ w ∈ Mz, G.dist u w = 2 := fun w hw ↦ by
        have hw1 := Finset.mem_sdiff.mp hw
        have hw2 := Finset.mem_sdiff.mp hw1.1
        have hzw : G.Adj z w := (G.mem_neighborFinset z w).mp hw2.1
        have hle3 : G.dist u w ≤ 3 := hσ_le3 u w
        have hne3 : G.dist u w ≠ 3 :=
          fun h3 ↦ Finset.notMem_singleton.mp hw2.2 ((hσ_dist u w).mp h3)
        have hne1 : G.dist u w ≠ 1 := fun h1 ↦
          Finset.notMem_singleton.mp hw1.2 (hgz_uniq w ⟨G.dist_eq_one_iff_adj.mp h1, hzw⟩)
        have hne0 : G.dist u w ≠ 0 := fun h0 ↦ by
          have hwu : w = u := ((hG u w).dist_eq_zero_iff.mp h0).symm
          have hd1 := G.dist_eq_one_iff_adj.mpr (hwu ▸ hzw).symm; omega
        omega
      have hMz_ex : ∀ w ∈ Mz, ∃ x', G.Adj u x' ∧ G.Adj w x' := fun w hw ↦ by
        obtain ⟨x', hx', -⟩ := exists_unique_common_of_dist_eq_two hquad (hMz_dist2 w hw)
        exact ⟨x', hx'⟩
      let hmap : V → V := fun w ↦ if hw : w ∈ Mz then Classical.choose (hMz_ex w hw) else gz
      have hh_spec : ∀ {w : V} (hw : w ∈ Mz), G.Adj u (hmap w) ∧ G.Adj w (hmap w) :=
        fun {w} hw ↦ by
          have hheq : hmap w = Classical.choose (hMz_ex w hw) := by
            simp only [hmap, hw, ↓reduceDIte]
          rw [hheq]; exact Classical.choose_spec (hMz_ex w hw)
      let Au : Finset V := G.neighborFinset u \ {gz}
      have hAu_card : Au.card + 1 = k := by
        have hc := card_neighborFinset_sdiff_singleton hugz
        change Au.card + 1 = G.degree u at hc; omega
      have hmiss_sub : Au \ Mz.image hmap ⊆ {σ z} := fun x' hx' ↦ by
        obtain ⟨hx'Au, hx'nimg⟩ := Finset.mem_sdiff.mp hx'
        have hux' : G.Adj u x' := (G.mem_neighborFinset u x').mp (Finset.mem_sdiff.mp hx'Au).1
        have hx'_ne_gz : x' ≠ gz := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx'Au).2
        have hzx'_ne : z ≠ x' := fun h ↦ by rw [h, G.dist_eq_one_iff_adj.mpr hux'] at hduz; omega
        have hzx'_nadj : ¬ G.Adj z x' := fun hzx' ↦ hx'_ne_gz (hgz_uniq x' ⟨hux', hzx'⟩)
        have hzx'_nd2 : G.dist z x' ≠ 2 := fun hdzx2 ↦ by
          obtain ⟨w, ⟨hzw, hx'w⟩, -⟩ := exists_unique_common_of_dist_eq_two hquad hdzx2
          have hw_ne_y : w ≠ y := fun h ↦ by
            have hdle : G.dist u y ≤ 2 :=
              G.dist_le (Walk.cons hux' (Walk.cons (h ▸ hx'w) Walk.nil))
            rw [(hσ_spec u).1] at hdle; omega
          have hw_ne_gz : w ≠ gz := fun h ↦
            not_adj_of_cliqueFree_three htri hugz hux' (h ▸ hx'w).symm
          have hwMz : w ∈ Mz := Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset z w).mpr hzw,
              Finset.notMem_singleton.mpr hw_ne_y⟩, Finset.notMem_singleton.mpr hw_ne_gz⟩
          obtain ⟨h_uhw, h_whw⟩ := hh_spec hwMz
          obtain ⟨_, _, huniq_uw⟩ := exists_unique_common_of_dist_eq_two hquad (hMz_dist2 w hwMz)
          exact hx'nimg (Finset.mem_image.mpr ⟨w, hwMz,
            (huniq_uw (hmap w) ⟨h_uhw, h_whw⟩).trans (huniq_uw x' ⟨hux', hx'w.symm⟩).symm⟩)
        have hdzx3 : G.dist z x' = 3 := by
          have hpos := (hG z x').pos_dist_of_ne hzx'_ne
          have hne1 : G.dist z x' ≠ 1 := fun h1 ↦ hzx'_nadj (G.dist_eq_one_iff_adj.mp h1)
          have hle3 := hσ_le3 z x'; omega
        exact Finset.mem_singleton.mpr ((hσ_dist z x').mp hdzx3)
      have hmiss_le1 : (Au \ Mz.image hmap).card ≤ 1 :=
        (Finset.card_le_card hmiss_sub).trans (by simp)
      have himg_le : (Mz.image hmap).card ≤ Mz.card := Finset.card_image_le
      have hAu_le : Au.card ≤ (Au \ Mz.image hmap).card + (Mz.image hmap).card := by
        have hu : Au ⊆ (Au \ Mz.image hmap) ∪ Mz.image hmap := fun a ha ↦ by
          by_cases hm : a ∈ Mz.image hmap
          · exact Finset.mem_union.mpr (Or.inr hm)
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨ha, hm⟩))
        exact (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
      have hz_le_k : G.degree z ≤ k := G.degree_le_maxDegree z
      have hz_eq_k : G.degree z = k := by omega
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < (Au \ Mz.image hmap).card)
      have hσz_Au : σ z ∈ Au :=
        (Finset.mem_singleton.mp (hmiss_sub hx₀)) ▸ (Finset.mem_sdiff.mp hx₀).1
      exact ⟨hz_eq_k, (Finset.mem_sdiff.mp hσz_Au).1⟩
    have himg_sub : (G.neighborFinset y).image σ ⊆ G.neighborFinset u := fun x hx ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx; exact (hz_prop z hz).2
    have himg_eq : (G.neighborFinset y).image σ = G.neighborFinset u := by
      refine Finset.eq_of_subset_of_card_le himg_sub ?_
      rw [Finset.card_image_of_injective _ hσ_inj, G.card_neighborFinset_eq_degree,
        G.card_neighborFinset_eq_degree, hy_deg, hu_deg]
    intro x hux
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp (himg_eq ▸ (G.mem_neighborFinset u x).mpr hux)
    have hσx : σ x = z := by rw [← hzx, hσ_inv z]
    exact ⟨by rw [← hdeg_σ_eq x, hσx]; exact (hz_prop z hz).1,
      by rw [hσx]; exact (G.mem_neighborFinset y z).mp hz⟩
  have hreg : G.IsRegularOfDegree k := by
    have hwalk : ∀ {a b : V}, G.Walk a b → G.degree a = k → G.degree b = k := by
      intro a b p
      induction p with
      | nil => exact id
      | cons hadj _ ih => exact fun ha ↦ ih (hstep_max ha _ hadj).1
    exact fun v ↦ hwalk (hG u_max v).some hu_max
  have hσ_aut : ∀ u v : V, G.Adj (σ u) (σ v) ↔ G.Adj u v := by
    refine fun u v ↦ ⟨fun h ↦ ?_, fun h ↦ (hstep_max (hreg u) v h).2⟩
    simpa [hσ_inv u, hσ_inv v] using (hstep_max (hreg (σ u)) (σ v) h).2
  have hcard : Fintype.card V = k ^ 2 + 2 := by
    have hpart := sum_neighborFinset_degree_add_one_add_card_dist_ge_three hG htri hquad u_max
    have hsum_k : ∑ v ∈ G.neighborFinset u_max, G.degree v = k ^ 2 := by
      calc ∑ v ∈ G.neighborFinset u_max, G.degree v
          = ∑ _v ∈ G.neighborFinset u_max, k := Finset.sum_congr rfl fun v _ ↦ hreg v
        _ = k ^ 2 := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hreg u_max, smul_eq_mul, sq]
    have hd3_one : (Finset.univ.filter fun w : V ↦ 3 ≤ G.dist u_max w).card = 1 := by
      have heq_s : Finset.univ.filter (fun w : V ↦ 3 ≤ G.dist u_max w) = {σ u_max} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h3 ↦ (hσ_dist u_max w).mp (le_antisymm (hσ_le3 u_max w) h3),
          fun hw ↦ hw ▸ (by rw [(hσ_spec u_max).1])⟩
      rw [heq_s, Finset.card_singleton]
    omega
  have hk_eq_two : k = 2 :=
    deg_eq_two_of_antipodal_regular hG htri hquad hk2 hreg hcard hσ_inv hσ_dist hσ_le3 hσ_aut
  have hreg2 : G.IsRegularOfDegree 2 := hk_eq_two ▸ hreg
  have hcard6 : Fintype.card V = 6 := by rw [hcard, hk_eq_two]; norm_num
  have hdeg2 : ∀ v : V, (G.neighborFinset v).card = 2 :=
    fun v ↦ (G.card_neighborFinset_eq_degree v).trans (hreg2 v)
  obtain ⟨x₁, x₂, hx₁₂, hNu⟩ := Finset.card_eq_two.mp (hdeg2 u_max)
  have hux₁ : G.Adj u_max x₁ := (G.mem_neighborFinset u_max x₁).mp (by rw [hNu]; simp)
  have hux₂ : G.Adj u_max x₂ := (G.mem_neighborFinset u_max x₂).mp (by rw [hNu]; simp)
  have hy_σx₁ : G.Adj (σ u_max) (σ x₁) := (hσ_aut u_max x₁).mpr hux₁
  have hy_σx₂ : G.Adj (σ u_max) (σ x₂) := (hσ_aut u_max x₂).mpr hux₂
  have hσx₁₂ : σ x₁ ≠ σ x₂ := fun h ↦ hx₁₂ (hσ_inj h)
  have hx₁_σx₂ : G.Adj x₁ (σ x₂) := by
    obtain ⟨w, ⟨huw, hσx₂w⟩, -⟩ :=
      exists_unique_common_of_dist_eq_two hquad (hdist_nbr_σ u_max (σ x₂) hy_σx₂)
    have hw_mem : w ∈ G.neighborFinset u_max := (G.mem_neighborFinset u_max w).mpr huw
    rw [hNu, Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with hw1 | hw2
    · exact hw1 ▸ hσx₂w.symm
    · have hd3 := (hσ_spec x₂).1
      rw [G.dist_eq_one_iff_adj.mpr (hw2 ▸ hσx₂w).symm] at hd3; omega
  have hx₂_σx₁ : G.Adj x₂ (σ x₁) := by
    simpa [hσ_inv x₂] using ((hσ_aut x₁ (σ x₂)).mpr hx₁_σx₂).symm
  have hd0 : G.dist u_max u_max = 0 := G.dist_self
  have hd1 : G.dist u_max x₁ = 1 := G.dist_eq_one_iff_adj.mpr hux₁
  have hd2 : G.dist u_max (σ x₂) = 2 := hdist_nbr_σ u_max (σ x₂) hy_σx₂
  have hd3 : G.dist u_max (σ u_max) = 3 := (hσ_spec u_max).1
  have hd4 : G.dist u_max (σ x₁) = 2 := hdist_nbr_σ u_max (σ x₁) hy_σx₁
  have hd5 : G.dist u_max x₂ = 1 := G.dist_eq_one_iff_adj.mpr hux₂
  have hnodup : [u_max, x₁, σ x₂, σ u_max, σ x₁, x₂].Nodup := by
    have hne_d : ∀ {a b : V}, G.dist u_max a ≠ G.dist u_max b → a ≠ b :=
      fun h heq ↦ h (heq ▸ rfl)
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨hne_d (by omega), hne_d (by omega), hne_d (by omega), hne_d (by omega),
        hne_d (by omega), by simp⟩,
      ⟨hne_d (by omega), hne_d (by omega), hne_d (by omega), hx₁₂, by simp⟩,
      ⟨hne_d (by omega), hσx₁₂.symm, hne_d (by omega), by simp⟩,
      ⟨hne_d (by omega), hne_d (by omega), by simp⟩,
      ⟨hne_d (by omega), by simp⟩,
      by simp⟩
  exact iso_cycleGraph_six_of_cycle hcard6 hreg2 hnodup
    hux₁ hx₁_σx₂ hy_σx₂.symm hy_σx₁ hx₂_σx₁.symm hux₂.symm

/-- **Yamaguchi's first Zagreb equality characterization** (2008): for a connected triangle-free
and $C_4$-free finite simple graph `G`, equality
$M_1(G) = |V|(|V| + 1 - r(G))$ holds if and only if `G` is a Moore graph of diameter $2$ or
`G` is isomorphic to `cycleGraph 6`. -/
theorem Connected.firstZagrebIndex_eq_card_mul_card_add_one_sub_radius_iff {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (htri : G.CliqueFree 3) (hquad : (cycleGraph 4).Free G) :
    G.firstZagrebIndex =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) + 1 - (G.radius.toNat : ℝ)) ↔
      G.IsMooreGraphDiamTwo ∨ Nonempty (G ≃g cycleGraph 6) := by
  classical
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have : Nonempty V := hG.nonempty
    set n := Fintype.card V
    set r := G.radius.toNat
    have hr_le : r ≤ n + 1 := by
      obtain ⟨u₀⟩ := ‹Nonempty V›
      have h1 := hG.toNat_radius_le_toNat_eccent u₀
      have h2 := toNat_eccent_sub_two_le_card_dist_ge_three hG u₀
      have h3 := sum_neighborFinset_degree_add_one_add_card_dist_ge_three hG htri hquad u₀
      omega
    have hnat_eq : ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v = n * (n + 1 - r) := by
      rw [sum_sum_neighborFinset_degree_eq_sum_degree_sq]
      rw [G.firstZagrebIndex_eq_sum_degree_sq] at heq
      have hrhs : ((n * (n + 1 - r) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1 - (r : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_sub hr_le, Nat.cast_add, Nat.cast_one]
      have hcast : ((∑ u : V, G.degree u ^ 2 : ℕ) : ℝ) = ((n * (n + 1 - r) : ℕ) : ℝ) := by
        simpa [hrhs] using heq
      exact_mod_cast hcast
    have hr2 : 2 ≤ r := by
      by_contra! hlt2
      have hv_lt : ∀ u : V, ∑ v ∈ G.neighborFinset u, G.degree v < n + 1 - r := fun u ↦ by
        have hpart := sum_neighborFinset_degree_add_one_add_card_dist_ge_three hG htri hquad u
        omega
      have hsum_lt : ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v < n * (n + 1 - r) :=
        (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ ↦ hv_lt u).trans_eq
          (by simp [n])
      omega
    have hv_le : ∀ u : V, ∑ v ∈ G.neighborFinset u, G.degree v ≤ n + 1 - r := fun u ↦ by
      have hpart := sum_neighborFinset_degree_add_one_add_card_dist_ge_three hG htri hquad u
      have h1 := hG.toNat_radius_le_toNat_eccent u
      have h2 := toNat_eccent_sub_two_le_card_dist_ge_three hG u
      omega
    have hv_eq : ∀ u : V, ∑ v ∈ G.neighborFinset u, G.degree v = n + 1 - r := by
      have hsum_const : ∑ _u : V, (n + 1 - r) = n * (n + 1 - r) := by simp [n]
      have hfeq := (Finset.sum_eq_sum_iff_of_le fun u _ ↦ hv_le u).mp
        (hnat_eq.trans hsum_const.symm)
      exact fun u ↦ hfeq u (Finset.mem_univ u)
    have he_and_card : ∀ u : V, (G.eccent u).toNat = r ∧
        (Finset.univ.filter fun w : V ↦ 3 ≤ G.dist u w).card = r - 2 := fun u ↦ by
      have hvu := hv_eq u
      have hpart := sum_neighborFinset_degree_add_one_add_card_dist_ge_three hG htri hquad u
      have h1 := hG.toNat_radius_le_toNat_eccent u
      have h2 := toNat_eccent_sub_two_le_card_dist_ge_three hG u
      omega
    by_cases hr_eq2 : r = 2
    · left
      rw [isMooreGraphDiamTwo_iff_isSelfCentered_two]
      refine ⟨htri, hquad, ?_⟩
      rw [isSelfCentered_iff]; intro u
      rw [← hG.coe_toNat_eccent u, (he_and_card u).1, hr_eq2]
    · by_cases hr_eq3 : r = 3
      · right
        have he3 : ∀ u : V, (G.eccent u).toNat = 3 := fun u ↦ (he_and_card u).1.trans hr_eq3
        have huniq3 : ∀ u : V, ∃! y : V, G.dist u y = 3 := fun u ↦
          exists_unique_dist_of_card_dist_ge_three_eq hG (he3 u)
            ((he_and_card u).2.trans (by rw [hr_eq3])) (le_refl 3) (le_refl 3)
        exact iso_cycleGraph_six_of_radius_three_yamaguchi hG htri hquad he3 huniq3
      · exfalso
        exact not_four_le_radius_of_yamaguchi_eq hG (by omega) (fun u ↦ (he_and_card u).1)
          (fun u {m} hm3 hmr ↦ exists_unique_dist_of_card_dist_ge_three_eq hG
            (he_and_card u).1 (he_and_card u).2 hm3 hmr)
  · rintro (hmoore | hiso)
    · obtain ⟨_, d, hreg, hcard⟩ :=
        isMooreGraphDiamTwo_iff_exists_isRegularOfDegree.mp hmoore
      rw [G.firstZagrebIndex_eq_sum_degree_sq, hmoore.toNat_radius_eq_two]
      have hsum : ∑ u : V, (G.degree u : ℝ) ^ 2 = (Fintype.card V : ℝ) * (d : ℝ) ^ 2 := by
        calc ∑ u : V, (G.degree u : ℝ) ^ 2
            = ∑ _u : V, (d : ℝ) ^ 2 := Finset.sum_congr rfl fun u _ ↦ by rw [hreg u]
          _ = (Fintype.card V : ℝ) * (d : ℝ) ^ 2 := by simp
      rw [hsum, hcard]; push_cast; ring
    · obtain ⟨e⟩ := hiso
      rw [e.firstZagrebIndex_eq, Fintype.card_congr e.toEquiv, ← e.toNat_radius_eq,
        toNat_radius_cycleGraph (by omega), (cycleGraph 6).firstZagrebIndex_eq_sum_degree_sq]
      have hdeg_c6 : ∀ u : Fin 6, (cycleGraph 6).degree u = 2 := by decide
      simp [hdeg_c6]; norm_num

end YamaguchiFirstZagreb

end SimpleGraph
