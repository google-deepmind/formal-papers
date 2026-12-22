/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.RadiusTwoCore

/-!
# Radius-$r$ Ball Chromatic Bound for Subdivided-Star-Free Graphs

This module develops a self-contained, universe-polymorphic proof under standard Lean axioms that
for every $d, \ell, c, r \in \mathbb{N}$ with $\ell \ge 2$, in any finite graph $G$ containing no
induced subdivided star with $d$ legs of length $\ell$ and satisfying
$\chi(G[N_G(u)]) \le c$ for every vertex $u$, every radius-$r$ metric ball
$\{x \in V(G) \mid d_G(v_0, x) \le r\}$ has chromatic number bounded by an explicit function of
$(d, \ell, c, r)$.

This local-to-ball chromatic lifting mechanism is a fundamental ingredient in Scott's theory of
$\chi$-boundedness for graphs without induced subdivisions of trees and subdivided stars (Gyárfás
1987, Scott 1997, Scott–Seymour 2020).

## Main definitions

- `PaperLib.SimpleGraph.HasInducedSubdividedStar`: existence of an induced subdivided star with
  $d$ legs of order $\ell$ in a simple graph `G`.
- `PaperLib.SimpleGraph.indepDomBound`: recursive chromatic bound for graphs dominated by an
  independent set without producing $N$ pairwise anticomplete induced paths of order $\ell$.
- `PaperLib.SimpleGraph.subdividedStarBallBound`: explicit radius-$r$ ball chromatic bound for
  subdivided-star-free graphs with $c$-colorable open neighborhoods.

## Main results

- `PaperLib.SimpleGraph.exists_rooted_pathGraph_embedding_of_not_colorable`: Gyárfás rooted-path
  extraction from a connected subgraph of chromatic number greater than $r c$ whose neighbor sets
  are $c$-colorable.
- `PaperLib.SimpleGraph.exists_anticomplete_pathGraph_embeddings_of_indep_dominator`: in a
  subdivided-star-free graph with $c$-colorable neighborhoods, a subgraph dominated by an
  independent set $I$ with chromatic number greater than `indepDomBound l c (N + d)` yields $N$
  pairwise anticomplete induced paths of order $\ell$ rooted in $I$ with interior in $Y$.
- `PaperLib.SimpleGraph.colorable_ball_of_not_hasInducedSubdividedStar`: every radius-$r$ ball in
  a finite subdivided-star-free graph with $c$-colorable neighborhoods is
  `subdividedStarBallBound d l c r`-colorable.

## References

- A. Gyárfás, *Problems from the world surrounding perfect graphs*, Zastos. Mat. **19** (1987),
  413–441, doi:10.4064/am-19-3-4-413-441.
- A. D. Scott, *Induced trees in graphs of large chromatic number*, J. Graph Theory **24** (1997),
  297–311, doi:10.1002/(sici)1097-0118(199704)24:4<297::aid-jgt2>3.0.co;2-j.
- A. Scott and P. Seymour, *A survey of $\chi$-boundedness*, J. Graph Theory **95** (2020),
  473–504, doi:10.1002/jgt.22601.
- R. Diestel, *Graph Theory*, 6th ed., Graduate Texts in Mathematics, vol. 173, Springer, 2025,
  doi:10.1007/978-3-662-70107-2.

## Tags

simple graph, chi-boundedness, subdivided star, radius ball, induced path, chromatic number
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section Definitions

/-- A simple graph `G` contains an **induced subdivided star** with `d` legs of order `l` if there
exists a center vertex `r` and `d` induced embeddings of `pathGraph l` into `G`, all disjoint from
`r`, pairwise vertex-disjoint and pairwise anticomplete, such that `r` is adjacent to a leg vertex
if and only if it is the initial vertex (index `0`) of that leg. -/
@[expose] def HasInducedSubdividedStar {V : Type*} (G : _root_.SimpleGraph V) (d l : ℕ) : Prop :=
  ∃ (r : V) (L : Fin d → _root_.SimpleGraph.pathGraph l ↪g G),
    (∀ i j, L i j ≠ r) ∧
    (∀ i (j : Fin l), G.Adj r (L i j) ↔ j.val = 0) ∧
    (∀ i₁ i₂, i₁ ≠ i₂ → ∀ j₁ j₂ : Fin l,
      L i₁ j₁ ≠ L i₂ j₂ ∧ ¬ G.Adj (L i₁ j₁) (L i₂ j₂))

/-- Recursive chromatic-number threshold guaranteeing either an induced subdivided star or
pairwise anticomplete induced paths of order `l` from an independent dominating set. -/
def indepDomBound (l c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * indepDomBound l c k + (l + 1) * (c + 1) + l * c

@[simp]
theorem indepDomBound_zero (l c : ℕ) : indepDomBound l c 0 = 0 := by
  rfl

@[simp]
theorem indepDomBound_succ (l c k : ℕ) :
    indepDomBound l c (k + 1) = 2 * indepDomBound l c k + (l + 1) * (c + 1) + l * c := by
  rfl

/-- Auxiliary downward stepping count needed at distance layer `s + 1` for layer bounds `cs`. -/
private def levelStepNeed (d : ℕ) (cs : ℕ → ℕ) : ℕ → ℕ
  | 0 => d
  | s + 1 => max (cs (s + 1)) 1 * (2 * d + 1) * levelStepNeed d cs s

/-- Auxiliary chromatic bound for the `r`-th BFS distance layer from a root vertex. -/
private def levelColorBound (d l c : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => max c 1
  | r + 2 =>
    let cs : ℕ → ℕ := fun k ↦ if k < r + 2 then levelColorBound d l c k else 0
    levelColorBound d l c (r + 1) * indepDomBound l c (levelStepNeed d cs r + d)

/-- Explicit chromatic bound for a radius-`r` metric ball in a finite graph with no induced
subdivided star having `d` legs of order `l` and with `c`-colorable open neighborhoods. -/
def subdividedStarBallBound (d l c : ℕ) (r : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (r + 1), levelColorBound d l c s

/-- At radius `0`, the ball bound equals `1`. -/
@[simp]
theorem subdividedStarBallBound_zero (d l c : ℕ) :
    subdividedStarBallBound d l c 0 = 1 := by
  simp [subdividedStarBallBound, levelColorBound]

end Definitions

section PathHelpers

/-- Reindex a `pathGraph` embedding along an equality of path lengths. -/
private def castPathGraphEmbedding {V : Type*} {G : SimpleGraph V} {n m : ℕ} (h : n = m)
    (p : pathGraph n ↪g G) : pathGraph m ↪g G :=
  { toFun := fun j ↦ p (j.cast h.symm)
    inj' := fun a b hab ↦ Fin.cast_injective h.symm (p.injective hab)
    map_rel_iff' := fun {a b} ↦ by
      change G.Adj (p (a.cast h.symm)) (p (b.cast h.symm)) ↔ (pathGraph m).Adj a b
      simp only [p.map_adj_iff, pathGraph_adj, Fin.val_cast] }

/-- Extend an induced embedding of `pathGraph m` (`1 ≤ m`) by appending a new vertex `w` adjacent
only to the last vertex `p ⟨m - 1, _⟩`. -/
private def extendPathGraphEmbedding {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 1 ≤ m)
    (p : pathGraph m ↪g G) {w : V} (hw_not : ∀ j : Fin m, p j ≠ w)
    (hw_nonadj : ∀ j : Fin m, j.val + 1 < m → ¬ G.Adj (p j) w)
    (hw_adj : G.Adj (p ⟨m - 1, by omega⟩) w) :
    pathGraph (m + 1) ↪g G :=
  let f : Fin (m + 1) → V := fun j ↦
    if hj : j.val < m then p ⟨j.val, hj⟩ else w
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : a.val < m <;> by_cases hb : b.val < m
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (Fin.val_eq_of_eq (by simpa [Fin.ext_iff] using p.injective hab))
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      exact (hw_not ⟨a.val, ha⟩ hab).elim
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      exact (hw_not ⟨b.val, hb⟩ hab.symm).elim
    · exact Fin.ext (by omega)
  have hf_rel : ∀ {a b : Fin (m + 1)}, G.Adj (f a) (f b) ↔ (pathGraph (m + 1)).Adj a b := by
    intro a b
    by_cases ha : a.val < m <;> by_cases hb : b.val < m
    · simp only [f, ha, hb, ↓reduceDIte, p.map_adj_iff, pathGraph_adj]
    · simp only [f, ha, hb, ↓reduceDIte, pathGraph_adj]
      constructor
      · intro hadj
        by_contra hne
        have hlt : a.val + 1 < m := by omega
        exact hw_nonadj ⟨a.val, ha⟩ hlt hadj
      · rintro (h | h)
        · have ha_eq : (⟨a.val, ha⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [ha_eq]
          exact hw_adj
        · omega
    · simp only [f, ha, hb, ↓reduceDIte, pathGraph_adj]
      constructor
      · intro hadj
        by_contra hne
        have hlt : b.val + 1 < m := by omega
        exact hw_nonadj ⟨b.val, hb⟩ hlt hadj.symm
      · rintro (h | h)
        · omega
        · have hb_eq : (⟨b.val, hb⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hb_eq]
          exact hw_adj.symm
    · have ham : a.val = m := by omega
      have hbm : b.val = m := by omega
      have hfa : f a = w := by simp only [f, ha, ↓reduceDIte]
      have hfb : f b = w := by simp only [f, hb, ↓reduceDIte]
      rw [hfa, hfb, pathGraph_adj, ham, hbm]
      exact ⟨fun hadj ↦ (G.loopless.irrefl w hadj).elim, fun h ↦ by omega⟩
  ⟨⟨f, hf_inj⟩, hf_rel⟩

private lemma extendPathGraphEmbedding_apply_lt {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hm : 1 ≤ m) (p : pathGraph m ↪g G) {w : V} (hw_not : ∀ j : Fin m, p j ≠ w)
    (hw_nonadj : ∀ j : Fin m, j.val + 1 < m → ¬ G.Adj (p j) w)
    (hw_adj : G.Adj (p ⟨m - 1, by omega⟩) w) {j : Fin (m + 1)} (hj : j.val < m) :
    extendPathGraphEmbedding hm p hw_not hw_nonadj hw_adj j = p ⟨j.val, hj⟩ := by
  change (if hj' : j.val < m then p ⟨j.val, hj'⟩ else w) = p ⟨j.val, hj⟩
  simp only [hj, ↓reduceDIte]

private lemma extendPathGraphEmbedding_apply_last {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hm : 1 ≤ m) (p : pathGraph m ↪g G) {w : V} (hw_not : ∀ j : Fin m, p j ≠ w)
    (hw_nonadj : ∀ j : Fin m, j.val + 1 < m → ¬ G.Adj (p j) w)
    (hw_adj : G.Adj (p ⟨m - 1, by omega⟩) w) :
    extendPathGraphEmbedding hm p hw_not hw_nonadj hw_adj ⟨m, Nat.lt_succ_self m⟩ = w := by
  change (if hj' : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).val < m then p ⟨_, hj'⟩ else w) = w
  simp only [Nat.lt_irrefl, ↓reduceDIte]

/-- Prepend a vertex `x` to an induced path `p : pathGraph l ↪g G` (`2 ≤ l`), dropping the final
vertex `p ⟨l - 1, _⟩`, given that `x` is disjoint from `p 0, ..., p (l - 2)` and adjacent only to
`p 0`. -/
private def prependTruncPathGraphEmbedding {V : Type*} {G : SimpleGraph V} {l : ℕ} (hl : 2 ≤ l)
    (p : pathGraph l ↪g G) {x : V}
    (hx_not : ∀ j : Fin l, j.val + 1 < l → x ≠ p j)
    (hx_adj0 : G.Adj x (p ⟨0, by omega⟩))
    (hx_nonadj : ∀ j : Fin l, 0 < j.val → j.val + 1 < l → ¬ G.Adj x (p j)) :
    pathGraph l ↪g G :=
  let f : Fin l → V := fun j ↦
    if _ : j.val = 0 then x else p ⟨j.val - 1, by omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (ha.trans hb.symm)
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      exact (hx_not ⟨b.val - 1, by omega⟩ (by dsimp; omega) hab).elim
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      exact (hx_not ⟨a.val - 1, by omega⟩ (by dsimp; omega) hab.symm).elim
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      have hpeq := p.injective hab
      have hval : a.val - 1 = b.val - 1 := congrArg Fin.val hpeq
      exact Fin.ext (by omega)
  have hf_rel : ∀ {a b : Fin l}, G.Adj (f a) (f b) ↔ (pathGraph l).Adj a b := by
    intro a b
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · have hfa : f a = x := by simp only [f, ha, ↓reduceDIte]
      have hfb : f b = x := by simp only [f, hb, ↓reduceDIte]
      rw [hfa, hfb, pathGraph_adj, ha, hb]
      exact ⟨fun hadj ↦ (G.loopless.irrefl x hadj).elim, fun h ↦ by omega⟩
    · simp only [f, ha, hb, ↓reduceDIte, pathGraph_adj]
      constructor
      · intro hadj
        by_contra hne
        have hpos : 0 < b.val - 1 := by omega
        exact hx_nonadj ⟨b.val - 1, by omega⟩ hpos (by dsimp; omega) hadj
      · rintro (h | h)
        · have hb1 : (⟨b.val - 1, by omega⟩ : Fin l) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hb1]
          exact hx_adj0
        · omega
    · simp only [f, ha, hb, ↓reduceDIte, pathGraph_adj]
      constructor
      · intro hadj
        by_contra hne
        have hpos : 0 < a.val - 1 := by omega
        exact hx_nonadj ⟨a.val - 1, by omega⟩ hpos (by dsimp; omega) hadj.symm
      · rintro (h | h)
        · omega
        · have ha1 : (⟨a.val - 1, by omega⟩ : Fin l) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [ha1]
          exact hx_adj0.symm
    · simp only [f, ha, hb, ↓reduceDIte, p.map_adj_iff, pathGraph_adj]
      omega
  ⟨⟨f, hf_inj⟩, hf_rel⟩

private lemma prependTruncPathGraphEmbedding_apply_zero {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (hl : 2 ≤ l) (p : pathGraph l ↪g G) {x : V}
    (hx_not : ∀ j : Fin l, j.val + 1 < l → x ≠ p j)
    (hx_adj0 : G.Adj x (p ⟨0, by omega⟩))
    (hx_nonadj : ∀ j : Fin l, 0 < j.val → j.val + 1 < l → ¬ G.Adj x (p j)) :
    prependTruncPathGraphEmbedding hl p hx_not hx_adj0 hx_nonadj ⟨0, by omega⟩ = x := by
  change (if _ : (0 : ℕ) = 0 then x else p ⟨0 - 1, by omega⟩) = x
  simp

private lemma prependTruncPathGraphEmbedding_apply_pos {V : Type*} {G : SimpleGraph V} {l : ℕ}
    (hl : 2 ≤ l) (p : pathGraph l ↪g G) {x : V}
    (hx_not : ∀ j : Fin l, j.val + 1 < l → x ≠ p j)
    (hx_adj0 : G.Adj x (p ⟨0, by omega⟩))
    (hx_nonadj : ∀ j : Fin l, 0 < j.val → j.val + 1 < l → ¬ G.Adj x (p j))
    {j : Fin l} (hj : 0 < j.val) :
    prependTruncPathGraphEmbedding hl p hx_not hx_adj0 hx_nonadj j = p ⟨j.val - 1, by omega⟩ := by
  have hj0 : j.val ≠ 0 := by omega
  change (if _ : j.val = 0 then x else p ⟨j.val - 1, by omega⟩) = p ⟨j.val - 1, by omega⟩
  simp only [hj0, ↓reduceDIte]

private noncomputable def connectedComponentIsoInduceSupp {V : Type*} {G : SimpleGraph V}
    {B : Set V} (D : (G.induce B).ConnectedComponent) :
    D.toSimpleGraph ≃g G.induce (Subtype.val '' D.supp) where
  toFun x := ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
  invFun y := ⟨y.property.choose, y.property.choose_spec.1⟩
  left_inv x := by
    ext1
    exact Subtype.ext (Classical.choose_spec
        (⟨x.val, x.property, rfl⟩ : x.val.val ∈ Subtype.val '' D.supp)).2
  right_inv y := by
    ext1
    exact (Classical.choose_spec y.property).2
  map_rel_iff' {x₁ x₂} := Iff.rfl

private lemma exists_connected_subset_not_colorable {V : Type*} {G : SimpleGraph V} {B : Set V}
    {k : ℕ} (hnot : ¬ (G.induce B).Colorable k) :
    ∃ D : Set V, D ⊆ B ∧ (G.induce D).Connected ∧ ¬ (G.induce D).Colorable k ∧
      ∀ x ∈ D, ∀ y ∈ B, G.Adj x y → y ∈ D := by
  by_contra hall
  push Not at hall
  apply hnot
  rw [colorable_iff_forall_connectedComponent]
  intro K
  let D : Set V := Subtype.val '' K.supp
  let isoK : K.toSimpleGraph ≃g G.induce D := connectedComponentIsoInduceSupp K
  have hDB : D ⊆ B := by
    rintro _ ⟨⟨y, hyB⟩, -, rfl⟩
    exact hyB
  have hD_conn : (G.induce D).Connected := isoK.connected_iff.mp K.connected_toSimpleGraph
  have hD_closed : ∀ x ∈ D, ∀ y ∈ B, G.Adj x y → y ∈ D := by
    intro x hx y hyB hxy
    obtain ⟨⟨x', hx'B⟩, hx'K, rfl⟩ := hx
    have hadj : (G.induce B).Adj ⟨x', hx'B⟩ ⟨y, hyB⟩ := hxy
    have hcomp : (G.induce B).connectedComponentMk ⟨y, hyB⟩ = K :=
      (ConnectedComponent.sound hadj.reachable).symm.trans hx'K
    exact ⟨⟨y, hyB⟩, hcomp, rfl⟩
  have hcolD : (G.induce D).Colorable k := by
    by_contra hDnot
    obtain ⟨x, hx, y, hy, hxy, hyD⟩ := hall D hDB hD_conn hDnot
    exact hyD (hD_closed x hx y hy hxy)
  exact hcolD.of_hom isoK.toHom

end PathHelpers

section RootedPath

private lemma exists_pathGraph_extension_of_not_colorable {V : Type*} {G : SimpleGraph V} {c : ℕ}
    (hc : ∀ u : V, (G.induce (G.neighborSet u)).Colorable c) :
    ∀ (r m : ℕ) (hm : 1 ≤ m) (C : Set V),
      (G.induce C).Connected →
      ∀ (p : pathGraph m ↪g G),
        (∀ j : Fin m, p j ∉ C) →
        (∀ j : Fin m, j.val + 1 < m → ∀ x ∈ C, ¬ G.Adj (p j) x) →
        (∃ w ∈ C, G.Adj (p ⟨m - 1, by omega⟩) w) →
        ¬ (G.induce C).Colorable (r * c) →
        ∃ q : pathGraph (m + r) ↪g G,
          (∀ j : Fin m, q ⟨j.val, by omega⟩ = p j) ∧
          (∀ j : Fin (m + r), m ≤ j.val → q j ∈ C) := by
  intro r
  induction r with
  | zero =>
    intro m hm C _ p _ _ _ _
    refine ⟨p, fun j ↦ rfl, fun j hj ↦ ?_⟩
    omega
  | succ r ih =>
    intro m hm C hC p hp_out hp_nonadj ⟨w₀, hw₀C, hw₀u⟩ hcol
    let u := p ⟨m - 1, by omega⟩
    let A' : Set V := C ∩ G.neighborSet u
    let B' : Set V := C \ A'
    have hcolA : (G.induce A').Colorable c :=
      (hc u).induce_mono Set.inter_subset_right
    have hB_not : ¬ (G.induce B').Colorable (r * c) := by
      intro hcolB
      apply hcol
      have hcolC : (G.induce C).Colorable (c + r * c) :=
        colorable_induce_of_subset_union
          (fun x hxC ↦ by by_cases hxA : x ∈ A' <;> [exact Or.inl hxA; exact Or.inr ⟨hxC, hxA⟩])
          hcolA hcolB
      simpa [Nat.succ_mul, Nat.add_comm] using hcolC
    obtain ⟨D, hDB, hD_conn, hD_not, hD_closed⟩ := exists_connected_subset_not_colorable hB_not
    have hDC : D ⊆ C := fun y hy ↦ (hDB hy).1
    obtain ⟨⟨z₀, hz₀D⟩⟩ := hD_conn.nonempty
    obtain ⟨walk⟩ := hC.preconnected ⟨z₀, hDC hz₀D⟩ ⟨w₀, hw₀C⟩
    let S : Set C := {y : C | y.val ∈ D}
    have hw₀_notS : (⟨w₀, hw₀C⟩ : C) ∉ S := fun hwS ↦ (hDB hwS).2 ⟨hw₀C, hw₀u⟩
    obtain ⟨d, -, hd_fst, hd_snd⟩ := walk.exists_boundary_dart S hz₀D hw₀_notS
    have hd_snd_notB : d.snd.val ∉ B' := fun hB ↦
      hd_snd (hD_closed d.fst.val hd_fst d.snd.val hB d.adj)
    have hd_snd_A : d.snd.val ∈ A' := by
      refine ⟨d.snd.property, ?_⟩
      by_contra hnadj
      exact hd_snd_notB ⟨d.snd.property, fun hA ↦ hnadj hA.2⟩
    let v_new := d.snd.val
    let p' : pathGraph (m + 1) ↪g G := extendPathGraphEmbedding hm p
      (fun j hj ↦ hp_out j (hj ▸ d.snd.property))
      (fun j hj ↦ hp_nonadj j hj v_new d.snd.property)
      hd_snd_A.2
    have hp'_lt : ∀ {j : Fin (m + 1)} (hj : j.val < m), p' j = p ⟨j.val, hj⟩ := fun hj ↦
      extendPathGraphEmbedding_apply_lt hm p _ _ _ hj
    have hp'_last : p' ⟨m, Nat.lt_succ_self m⟩ = v_new :=
      extendPathGraphEmbedding_apply_last hm p _ _ _
    have hp'_out : ∀ j : Fin (m + 1), p' j ∉ D := by
      intro j hmem
      by_cases hj : j.val < m
      · rw [hp'_lt hj] at hmem
        exact hp_out ⟨j.val, hj⟩ (hDC hmem)
      · have hj_last : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
        rw [hj_last, hp'_last] at hmem
        exact (hDB hmem).2 hd_snd_A
    have hp'_nonadj : ∀ j : Fin (m + 1), j.val + 1 < m + 1 → ∀ x ∈ D, ¬ G.Adj (p' j) x := by
      intro j hj x hx
      have hj_lt : j.val < m := by omega
      rw [hp'_lt hj_lt]
      by_cases hj' : j.val + 1 < m
      · exact hp_nonadj ⟨j.val, hj_lt⟩ hj' x (hDC hx)
      · have hjeq : (⟨j.val, hj_lt⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hjeq]
        intro hadj
        exact (hDB hx).2 ⟨hDC hx, hadj⟩
    have hw_ex : ∃ w ∈ D, G.Adj (p' ⟨m, by omega⟩) w := by
      refine ⟨d.fst.val, hd_fst, ?_⟩
      change G.Adj (p' ⟨m, Nat.lt_succ_self m⟩) d.fst.val
      rw [hp'_last]
      exact d.adj.symm
    obtain ⟨q₀, hq₀_pref, hq₀_tail⟩ := ih (m + 1) (by omega) D hD_conn p' hp'_out hp'_nonadj
      hw_ex hD_not
    let eq_len : m + 1 + r = m + (r + 1) := by omega
    let q : pathGraph (m + (r + 1)) ↪g G := castPathGraphEmbedding eq_len q₀
    refine ⟨q, ?_, ?_⟩
    · intro j
      change q₀ ⟨j.val, by omega⟩ = p j
      have h1 := hq₀_pref ⟨j.val, by omega⟩
      exact h1.trans (hp'_lt j.isLt)
    · intro j hj
      change q₀ ⟨j.val, by omega⟩ ∈ C
      by_cases hjm : j.val = m
      · have h1 := hq₀_pref ⟨m, Nat.lt_succ_self m⟩
        have hidx : (⟨j.val, by omega⟩ : Fin (m + 1 + r)) =
            ⟨(⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).val, by omega⟩ := Fin.ext hjm
        rw [hidx, h1, hp'_last]
        exact d.snd.property
      · exact hDC (hq₀_tail ⟨j.val, by omega⟩ (by dsimp; omega))

/-- **Gyárfás rooted-path extraction**: if every open neighborhood in `G` is `c`-colorable and `C`
induces a connected subgraph not `(r * c)`-colorable with an external neighbor `y ∉ C`, then `G`
contains an induced path of order `r + 1` starting at `y` with all remaining vertices in `C`. -/
theorem exists_rooted_pathGraph_embedding_of_not_colorable {V : Type*}
    {G : _root_.SimpleGraph V} {c r : ℕ}
    (hc : ∀ u : V, (G.induce (G.neighborSet u)).Colorable c)
    {C : Set V} (hC : (G.induce C).Connected)
    {y : V} (hy : y ∉ C) (hyC : ∃ w ∈ C, G.Adj y w)
    (hcol : ¬ (G.induce C).Colorable (r * c)) :
    ∃ p : _root_.SimpleGraph.pathGraph (r + 1) ↪g G,
      p 0 = y ∧ ∀ j : Fin (r + 1), 0 < j.val → p j ∈ C := by
  let p₁ : pathGraph 1 ↪g G :=
    { toFun := fun _ ↦ y
      inj' := fun a b _ ↦ Subsingleton.elim a b
      map_rel_iff' := fun {a b} ↦ by
        simp only [pathGraph_adj]
        exact ⟨fun h ↦ (G.loopless.irrefl y h).elim, fun h ↦ by omega⟩ }
  obtain ⟨q, hq0, hqtail⟩ := exists_pathGraph_extension_of_not_colorable hc r 1 le_rfl C hC p₁
    (fun _ ↦ hy) (fun j hj ↦ by omega) hyC hcol
  let eq_len : 1 + r = r + 1 := Nat.add_comm 1 r
  let p : pathGraph (r + 1) ↪g G := castPathGraphEmbedding eq_len q
  refine ⟨p, ?_, ?_⟩
  · change q ⟨0, by omega⟩ = y
    exact hq0 0
  · intro j hj
    change q ⟨j.val, by omega⟩ ∈ C
    exact hqtail ⟨j.val, by omega⟩ (by dsimp; omega)

end RootedPath

section IndepDominator

/-- Open neighborhood of a set `I` in `G`. -/
private def setNeighborhood {V : Type*} (G : SimpleGraph V) (I : Set V) : Set V :=
  {v : V | ∃ x ∈ I, G.Adj x v}

/-- Closed neighborhood of a vertex `u` in `G`. -/
private def closedNbr {V : Type*} (G : SimpleGraph V) (u : V) : Set V :=
  insert u (G.neighborSet u)

private lemma colorable_induce_closedNbr {V : Type*} {G : SimpleGraph V} {c : ℕ}
    (hc : ∀ u : V, (G.induce (G.neighborSet u)).Colorable c) (u : V) :
    (G.induce (closedNbr G u)).Colorable (c + 1) := by
  have h1 : (G.induce ({u} : Set V)).Colorable 1 := colorable_induce_of_natCard_le (by simp)
  have h2 : (G.induce (G.neighborSet u)).Colorable c := hc u
  exact colorable_induce_of_subset_union (s := closedNbr G u)
    (t₁ := G.neighborSet u) (t₂ := {u})
    (fun x hx ↦ by
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact Or.inr rfl
      · exact Or.inl hx') h2 h1

private lemma colorable_induce_biUnion_closedNbr {V : Type*} {G : SimpleGraph V} {c : ℕ}
    (hc : ∀ u : V, (G.induce (G.neighborSet u)).Colorable c) (S : Finset V) :
    (G.induce (⋃ u ∈ S, closedNbr G u)).Colorable (S.card * (c + 1)) := by
  have h := colorable_induce_of_subset_biUnion (A := S) (t := fun u ↦ closedNbr G u)
    (c := fun _ ↦ c + 1) Set.Subset.rfl (fun u _ ↦ colorable_induce_closedNbr hc u)
  simpa using h

private lemma colorable_induce_empty {V : Type*} {G : SimpleGraph V} {S : Set V} {n : ℕ}
    (hS : S = ∅) : (G.induce S).Colorable n := by
  have : IsEmpty S := by
    rw [hS]
    infer_instance
  exact Colorable.of_isEmpty _

/-- Inductive core for `exists_anticomplete_pathGraph_embeddings_of_indep_dominator`:
maintains `a` already-built `L`-legs and `b` already-built `R`-legs while descending on
`k = a_rem + b_rem`. -/
private lemma exists_anticomplete_pathGraph_embeddings_aux {V : Type*} [Finite V]
    {G : SimpleGraph V} {d l c : ℕ} (hl : 2 ≤ l)
    (hfree : ¬ HasInducedSubdividedStar G d l)
    (hc : ∀ u : V, (G.induce (G.neighborSet u)).Colorable c)
    {I₀ Y₀ : Set V} (hI₀_indep : G.IsIndepSet I₀) (hdisj₀ : Disjoint I₀ Y₀) :
    ∀ (k a b a_rem b_rem : ℕ), k = a_rem + b_rem → b + b_rem = d →
      ∀ (I Y : Set V), I ⊆ I₀ → Y ⊆ Y₀ →
      (∀ y ∈ Y, ∃ x ∈ I, G.Adj x y) →
      ¬ (G.induce Y).Colorable (indepDomBound l c k) →
      ∀ (L : Fin a → pathGraph l ↪g G),
        (∀ i, L i ⟨0, by omega⟩ ∈ I₀) →
        (∀ i (j : Fin l), 0 < j.val → L i j ∈ Y₀) →
        (∀ i₁ i₂, i₁ ≠ i₂ → ∀ j₁ j₂ : Fin l, L i₁ j₁ ≠ L i₂ j₂ ∧ ¬ G.Adj (L i₁ j₁) (L i₂ j₂)) →
        (∀ i (j : Fin l), ∀ v ∈ I ∪ Y, L i j ≠ v ∧ ¬ G.Adj (L i j) v) →
      ∀ (R : Fin b → pathGraph l ↪g G),
        (∀ i₁ i₂, i₁ ≠ i₂ → ∀ j₁ j₂ : Fin l, R i₁ j₁ ≠ R i₂ j₂ ∧ ¬ G.Adj (R i₁ j₁) (R i₂ j₂)) →
        (∀ i (j : Fin l), ∀ y ∈ Y, R i j ≠ y ∧ ¬ G.Adj (R i j) y) →
        (∀ x ∈ I, ∀ i (j : Fin l), R i j ≠ x ∧ (G.Adj x (R i j) ↔ j.val = 0)) →
      ∃ L' : Fin (a + a_rem) → pathGraph l ↪g G,
        (∀ i, L' i ⟨0, by omega⟩ ∈ I₀) ∧
        (∀ i (j : Fin l), 0 < j.val → L' i j ∈ Y₀) ∧
        (∀ i₁ i₂, i₁ ≠ i₂ → ∀ j₁ j₂ : Fin l,
          L' i₁ j₁ ≠ L' i₂ j₂ ∧ ¬ G.Adj (L' i₁ j₁) (L' i₂ j₂)) := by
  intro k
  induction k with
  | zero =>
    intro a b a_rem b_rem hk hb I Y _ _ _ _ L hL0 hLpos hLanti _ _ _ _ _
    have ha0 : a_rem = 0 := by omega
    have hb0 : b_rem = 0 := by omega
    subst ha0 hb0
    exact ⟨L, hL0, hLpos, hLanti⟩
  | succ k ih =>
    intro a b a_rem b_rem hk hb I Y hII₀ hYY₀ hdom hYnot L hL0 hLpos hLanti hLsep
      R hRanti hRsepY hRx
    cases b_rem with
    | zero =>
      exfalso
      have hYne : Y.Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        exact hYnot (colorable_induce_empty hne)
      obtain ⟨y, hy⟩ := hYne
      obtain ⟨x, hxI, -⟩ := hdom y hy
      have hbd : b = d := by omega
      subst hbd
      exact hfree ⟨x, R, fun i j ↦ (hRx x hxI i j).1, fun i j ↦ (hRx x hxI i j).2, hRanti⟩
    | succ b' =>
      cases a_rem with
      | zero =>
        exact ⟨L, hL0, hLpos, hLanti⟩
      | succ a' =>
        classical
        set M_next := indepDomBound l c k
        set M_1 := 2 * M_next + (l + 1) * (c + 1)
        have hY_bound : indepDomBound l c (k + 1) = M_1 + l * c := rfl
        rw [hY_bound] at hYnot
        obtain ⟨Yc, hYcY, hYc_conn, hYc_not, _⟩ := exists_connected_subset_not_colorable hYnot
        have hI_fin : I.Finite := Set.toFinite I
        let Ifin : Finset V := hI_fin.toFinset
        have hIfin_sub : (Ifin : Set V) ⊆ I := fun x hx ↦ hI_fin.mem_toFinset.mp hx
        have hIfin_dom : Yc ∩ setNeighborhood G (Ifin : Set V) = Yc := by
          ext y
          simp only [Set.mem_inter_iff, setNeighborhood, Set.mem_ofPred_eq, and_iff_left_iff_imp]
          intro hy
          obtain ⟨x, hxI, hxy⟩ := hdom y (hYcY hy)
          exact ⟨x, hI_fin.mem_toFinset.mpr hxI, hxy⟩
        have hIfin_not : ¬ (G.induce (Yc ∩ setNeighborhood G (Ifin : Set V))).Colorable M_1 := by
          rw [hIfin_dom]
          intro hcol
          exact hYc_not (hcol.mono (Nat.le_add_right M_1 (l * c)))
        let P_min : Finset V → Prop := fun J ↦
          (J : Set V) ⊆ I ∧ ¬ (G.induce (Yc ∩ setNeighborhood G (J : Set V))).Colorable M_1
        have hP_ex : ∃ n, ∃ J : Finset V, J.card = n ∧ P_min J :=
          ⟨Ifin.card, Ifin, rfl, hIfin_sub, hIfin_not⟩
        obtain ⟨J, hJcard, hJI, hJnot⟩ := Nat.find_spec hP_ex
        have hJmin : ∀ J' : Finset V, J'.card < J.card → (J' : Set V) ⊆ I →
            (G.induce (Yc ∩ setNeighborhood G (J' : Set V))).Colorable M_1 := by
          intro J' hlt hJ'I
          by_contra hJ'not
          have hle := Nat.find_min' hP_ex ⟨J', rfl, hJ'I, hJ'not⟩
          omega
        have hJne : J.Nonempty := by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          subst hne
          apply hJnot
          exact colorable_induce_empty (by ext y; simp [setNeighborhood])
        obtain ⟨x_rem, hx_rem⟩ := hJne
        have hJ_col : (G.induce (Yc ∩ setNeighborhood G (J : Set V))).Colorable (M_1 + c) := by
          have hJ'_col := hJmin (J.erase x_rem) (Finset.card_erase_lt_of_mem hx_rem)
            (fun u hu ↦ hJI (Finset.erase_subset _ _ hu))
          have hsub : Yc ∩ setNeighborhood G (J : Set V) ⊆
              (Yc ∩ setNeighborhood G ((J.erase x_rem : Finset V) : Set V)) ∪
                G.neighborSet x_rem := by
            intro y ⟨hyYc, x, hxJ, hxy⟩
            by_cases hxeq : x = x_rem
            · subst hxeq
              exact Or.inr hxy
            · exact Or.inl ⟨hyYc, x, Finset.mem_erase.mpr ⟨hxeq, hxJ⟩, hxy⟩
          exact colorable_induce_of_subset_union hsub hJ'_col (hc x_rem)
        have hDiff_not :
            ¬ (G.induce (Yc \ setNeighborhood G (J : Set V))).Colorable ((l - 1) * c) := by
          intro hcolD
          apply hYc_not
          have hsub : Yc ⊆
              (Yc ∩ setNeighborhood G (J : Set V)) ∪ (Yc \ setNeighborhood G (J : Set V)) := by
            intro y hy
            by_cases hyn : y ∈ setNeighborhood G (J : Set V)
            · exact Or.inl ⟨hy, hyn⟩
            · exact Or.inr ⟨hy, hyn⟩
          have hcol := colorable_induce_of_subset_union hsub hJ_col hcolD
          have harith : M_1 + c + (l - 1) * c = M_1 + l * c := by
            calc M_1 + c + (l - 1) * c = M_1 + (1 * c + (l - 1) * c) := by ring
              _ = M_1 + (1 + (l - 1)) * c := by rw [← Nat.add_mul]
              _ = M_1 + l * c := by rw [show 1 + (l - 1) = l by omega]
          exact harith ▸ hcol
        obtain ⟨D, hDsub, hD_conn, hD_not, hD_closed⟩ :=
          exists_connected_subset_not_colorable hDiff_not
        have hDYc : D ⊆ Yc := fun y hy ↦ (hDsub hy).1
        have hJ_set_ne : (Yc ∩ setNeighborhood G (J : Set V)).Nonempty := by
          by_contra hne
          rw [Set.not_nonempty_iff_eq_empty] at hne
          exact hJnot (colorable_induce_empty hne)
        obtain ⟨y_init, hy_init⟩ := hJ_set_ne
        obtain ⟨⟨z₀, hz₀D⟩⟩ := hD_conn.nonempty
        obtain ⟨walk⟩ := hYc_conn.preconnected ⟨z₀, hDYc hz₀D⟩ ⟨y_init, hy_init.1⟩
        let S_cut : Set Yc := {v : Yc | v.val ∈ D}
        have hy_init_notS : (⟨y_init, hy_init.1⟩ : Yc) ∉ S_cut := fun hmem ↦
          (hDsub hmem).2 hy_init.2
        obtain ⟨dart, -, hdart_fst, hdart_snd⟩ := walk.exists_boundary_dart S_cut hz₀D hy_init_notS
        let y := dart.snd.val
        have hy_Yc : y ∈ Yc := dart.snd.property
        have hy_NJ : y ∈ setNeighborhood G (J : Set V) := by
          by_contra hy_notN
          exact hdart_snd (hD_closed dart.fst.val hdart_fst y ⟨hy_Yc, hy_notN⟩ dart.adj)
        have hy_notD : y ∉ D := fun hmem ↦ (hDsub hmem).2 hy_NJ
        have hy_adjD : ∃ w ∈ D, G.Adj y w := ⟨dart.fst.val, hdart_fst, dart.adj.symm⟩
        obtain ⟨P₀, hP₀_0, hP₀_pos⟩ :=
          exists_rooted_pathGraph_embedding_of_not_colorable hc hD_conn hy_notD hy_adjD hD_not
        have hlen : l - 1 + 1 = l := by omega
        let P : pathGraph l ↪g G := castPathGraphEmbedding hlen P₀
        have hP0 : P ⟨0, by omega⟩ = y := by
          change P₀ ⟨0, by omega⟩ = y
          exact hP₀_0
        have hPpos : ∀ j : Fin l, 0 < j.val → P j ∈ D := fun j hj ↦
          hP₀_pos (j.cast hlen.symm) (by simpa using hj)
        have hPYc : ∀ j : Fin l, P j ∈ Yc := by
          intro j
          by_cases hj : 0 < j.val
          · exact hDYc (hPpos j hj)
          · have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hj0, hP0]
            exact hy_Yc
        obtain ⟨x, hxJ, hxy⟩ := hy_NJ
        have hxI : x ∈ I := hJI hxJ
        -- Forbidden set around x and P
        let S_forb : Finset V := insert x (Finset.univ.image P)
        have hS_forb_card : S_forb.card ≤ l + 1 := by
          calc S_forb.card ≤ (Finset.univ.image P).card + 1 := Finset.card_insert_le _ _
            _ ≤ (Finset.univ : Finset (Fin l)).card + 1 :=
                Nat.add_le_add_right Finset.card_image_le 1
            _ = l + 1 := by simp
        let U_forb : Set V := ⋃ u ∈ S_forb, closedNbr G u
        have hU_forb_col : (G.induce U_forb).Colorable ((l + 1) * (c + 1)) :=
          (colorable_induce_biUnion_closedNbr hc S_forb).mono
            (Nat.mul_le_mul_right (c + 1) hS_forb_card)
        let Y_new : Set V := (Yc ∩ setNeighborhood G (J : Set V)) \ U_forb
        have hY_new_not : ¬ (G.induce Y_new).Colorable (2 * M_next) := by
          intro hcolY
          apply hJnot
          have hsub : Yc ∩ setNeighborhood G (J : Set V) ⊆ Y_new ∪ U_forb := by
            intro v hv
            by_cases hvU : v ∈ U_forb
            · exact Or.inr hvU
            · exact Or.inl ⟨hv, hvU⟩
          exact colorable_induce_of_subset_union hsub hcolY hU_forb_col
        let J₀ : Set V := {u ∈ (J : Set V) | ¬ G.Adj u y}
        let J₁ : Set V := {u ∈ (J : Set V) | G.Adj u y}
        have hY_new_split :
            Y_new ⊆ (Y_new ∩ setNeighborhood G J₀) ∪ (Y_new ∩ setNeighborhood G J₁) := by
          intro v hv
          rcases hv.1.2 with ⟨u, huJ, huv⟩
          by_cases huy : G.Adj u y
          · exact Or.inr ⟨hv, u, ⟨huJ, huy⟩, huv⟩
          · exact Or.inl ⟨hv, u, ⟨huJ, huy⟩, huv⟩
        have hsplit_not :
            ¬ (G.induce (Y_new ∩ setNeighborhood G J₀)).Colorable M_next ∨
            ¬ (G.induce (Y_new ∩ setNeighborhood G J₁)).Colorable M_next := by
          by_contra hboth
          push Not at hboth
          apply hY_new_not
          have hcol := colorable_induce_of_subset_union hY_new_split hboth.1 hboth.2
          simpa [Nat.two_mul] using hcol
        have hY_new_Y : Y_new ⊆ Y := fun v hv ↦ hYcY hv.1.1
        have hY_new_forb : ∀ v ∈ Y_new, ∀ u ∈ S_forb, v ≠ u ∧ ¬ G.Adj u v := by
          intro v hv u hu
          have hvnot : v ∉ closedNbr G u := fun hmem ↦ hv.2 (Set.mem_biUnion hu hmem)
          refine ⟨fun hvu ↦ hvnot ?_, fun hadj ↦ hvnot (Set.mem_insert_of_mem u hadj)⟩
          rw [hvu]
          exact Set.mem_insert u _
        have hP_nonadj_J : ∀ u ∈ (J : Set V), ∀ j : Fin l, 0 < j.val → ¬ G.Adj u (P j) := by
          intro u huJ j hj hadj
          exact (hDsub (hPpos j hj)).2 ⟨u, huJ, hadj⟩
        have hP_ne_I : ∀ u ∈ I, ∀ j : Fin l, u ≠ P j := fun u huI j hEq ↦
          Set.disjoint_left.mp hdisj₀ (hII₀ huI) (hEq ▸ hYY₀ (hYcY (hPYc j)))
        rcases hsplit_not with hcase0 | hcase1
        · -- Branch 0: prepend x to P (dropping last vertex) as a new L-leg
          let L_new_leg : pathGraph l ↪g G := prependTruncPathGraphEmbedding hl P
            (fun j _ ↦ hP_ne_I x hxI j)
            (by rw [hP0]; exact hxy)
            (fun j hj _ ↦ hP_nonadj_J x hxJ j hj)
          have hL_new_0 : L_new_leg ⟨0, by omega⟩ = x :=
            prependTruncPathGraphEmbedding_apply_zero hl P _ _ _
          have hL_new_pos : ∀ {j : Fin l} (hj : 0 < j.val),
              L_new_leg j = P ⟨j.val - 1, by omega⟩ := fun hj ↦
            prependTruncPathGraphEmbedding_apply_pos hl P _ _ _ hj
          let L' : Fin (a + 1) → pathGraph l ↪g G := Fin.snoc L L_new_leg
          have hL'_0 : ∀ i : Fin (a + 1), L' i ⟨0, by omega⟩ ∈ I₀ := by
            intro i
            refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
            · simp only [L', Fin.snoc_last, hL_new_0]
              exact hII₀ hxI
            · simpa [L'] using hL0 i₀
          have hL'_pos : ∀ i : Fin (a + 1), ∀ j : Fin l, 0 < j.val → L' i j ∈ Y₀ := by
            intro i j hj
            refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
            · simp only [L', Fin.snoc_last, hL_new_pos hj]
              exact hYY₀ (hYcY (hPYc _))
            · simpa [L'] using hLpos i₀ j hj
          have hL_new_mem_forb : ∀ j : Fin l, L_new_leg j ∈ S_forb := by
            intro j
            by_cases hj : 0 < j.val
            · rw [hL_new_pos hj]
              exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
            · have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hj0, hL_new_0]
              exact Finset.mem_insert_self _ _
          have hL_new_in_IY : ∀ j : Fin l, L_new_leg j ∈ I ∪ Y := by
            intro j
            by_cases hj : 0 < j.val
            · rw [hL_new_pos hj]
              exact Or.inr (hYcY (hPYc _))
            · have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hj0, hL_new_0]
              exact Or.inl hxI
          have hL'_anti : ∀ i₁ i₂ : Fin (a + 1), i₁ ≠ i₂ → ∀ j₁ j₂ : Fin l,
              L' i₁ j₁ ≠ L' i₂ j₂ ∧ ¬ G.Adj (L' i₁ j₁) (L' i₂ j₂) := by
            intro i₁ i₂
            refine Fin.lastCases ?_ (fun i₁' ↦ ?_) i₁
            · refine Fin.lastCases ?_ (fun i₂' ↦ ?_) i₂
              · intro hne _ _; exact (hne rfl).elim
              · intro _ j₁ j₂
                simp only [L', Fin.snoc_last, Fin.snoc_castSucc]
                have hsep := hLsep i₂' j₂ (L_new_leg j₁) (hL_new_in_IY j₁)
                exact ⟨hsep.1.symm, fun hadj ↦ hsep.2 hadj.symm⟩
            · refine Fin.lastCases ?_ (fun i₂' ↦ ?_) i₂
              · intro _ j₁ j₂
                simp only [L', Fin.snoc_last, Fin.snoc_castSucc]
                exact hLsep i₁' j₁ (L_new_leg j₂) (hL_new_in_IY j₂)
              · intro hne j₁ j₂
                simp only [L', Fin.snoc_castSucc]
                exact hLanti i₁' i₂' (fun h ↦ hne (congrArg Fin.castSucc h)) j₁ j₂
          have hJ₀_I : J₀ ⊆ I := fun u hu ↦ hJI hu.1
          have hY₀_Y : Y_new ∩ setNeighborhood G J₀ ⊆ Y := fun v hv ↦ hY_new_Y hv.1
          have hL'_sep : ∀ i : Fin (a + 1), ∀ j : Fin l,
              ∀ v ∈ J₀ ∪ (Y_new ∩ setNeighborhood G J₀), L' i j ≠ v ∧ ¬ G.Adj (L' i j) v := by
            intro i j v hv
            refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
            · simp only [L', Fin.snoc_last]
              rcases hv with hvJ₀ | hvY₀
              · by_cases hj : 0 < j.val
                · rw [hL_new_pos hj]
                  refine ⟨(hP_ne_I v (hJ₀_I hvJ₀) _).symm, ?_⟩
                  by_cases hj1 : j.val - 1 = 0
                  · have hidx : (⟨j.val - 1, by omega⟩ : Fin l) = ⟨0, by omega⟩ := Fin.ext hj1
                    rw [hidx, hP0]
                    exact fun hadj ↦ hvJ₀.2 hadj.symm
                  · exact fun hadj ↦ hP_nonadj_J v hvJ₀.1 ⟨j.val - 1, by omega⟩
                      (by dsimp; omega) hadj.symm
                · have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hj0, hL_new_0]
                  refine ⟨?_, ?_⟩
                  · intro hxv
                    subst hxv
                    exact hvJ₀.2 hxy
                  · intro hadj
                    exact hI₀_indep (hII₀ hxI) (hII₀ (hJ₀_I hvJ₀)) hadj.ne hadj
              · have hf := hY_new_forb v hvY₀.1 (L_new_leg j) (hL_new_mem_forb j)
                exact ⟨hf.1.symm, hf.2⟩
            · simp only [L', Fin.snoc_castSucc]
              have hvIY : v ∈ I ∪ Y :=
                hv.elim (fun h ↦ Or.inl (hJ₀_I h)) (fun h ↦ Or.inr (hY₀_Y h))
              exact hLsep i₀ j v hvIY
          have hdom₀ : ∀ v ∈ Y_new ∩ setNeighborhood G J₀, ∃ u ∈ J₀, G.Adj u v := fun _ hv ↦ hv.2
          have hRsepY₀ : ∀ i (j : Fin l), ∀ v ∈ Y_new ∩ setNeighborhood G J₀,
              R i j ≠ v ∧ ¬ G.Adj (R i j) v := fun i j v hv ↦ hRsepY i j v (hY₀_Y hv)
          have hRx₀ : ∀ u ∈ J₀, ∀ i (j : Fin l), R i j ≠ u ∧ (G.Adj u (R i j) ↔ j.val = 0) :=
            fun u hu ↦ hRx u (hJ₀_I hu)
          obtain ⟨L_out, hOut0, hOutPos, hOutAnti⟩ :=
            ih (a + 1) b a' (b' + 1) (by omega) (by omega)
              J₀ (Y_new ∩ setNeighborhood G J₀) (hJ₀_I.trans hII₀) (hY₀_Y.trans hYY₀)
              hdom₀ hcase0 L' hL'_0 hL'_pos hL'_anti hL'_sep R hRanti hRsepY₀ hRx₀
          have heq : a + (a' + 1) = a + 1 + a' := by omega
          refine ⟨fun i ↦ L_out (i.cast heq), ?_, ?_, ?_⟩
          · intro i
            exact hOut0 (i.cast heq)
          · intro i j hj
            exact hOutPos (i.cast heq) j hj
          · intro i₁ i₂ hne j₁ j₂
            exact hOutAnti (i₁.cast heq) (i₂.cast heq)
              (fun h ↦ hne (Fin.cast_injective heq h)) j₁ j₂
        · -- Branch 1: add P as a new R-leg
          let R' : Fin (b + 1) → pathGraph l ↪g G := Fin.snoc R P
          have hJ₁_I : J₁ ⊆ I := fun u hu ↦ hJI hu.1
          have hY₁_Y : Y_new ∩ setNeighborhood G J₁ ⊆ Y := fun v hv ↦ hY_new_Y hv.1
          have hP_in_forb : ∀ j : Fin l, P j ∈ S_forb := fun j ↦
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
          have hR'_anti : ∀ i₁ i₂ : Fin (b + 1), i₁ ≠ i₂ → ∀ j₁ j₂ : Fin l,
              R' i₁ j₁ ≠ R' i₂ j₂ ∧ ¬ G.Adj (R' i₁ j₁) (R' i₂ j₂) := by
            intro i₁ i₂
            refine Fin.lastCases ?_ (fun i₁' ↦ ?_) i₁
            · refine Fin.lastCases ?_ (fun i₂' ↦ ?_) i₂
              · intro hne _ _; exact (hne rfl).elim
              · intro _ j₁ j₂
                simp only [R', Fin.snoc_last, Fin.snoc_castSucc]
                have hsep := hRsepY i₂' j₂ (P j₁) (hYcY (hPYc j₁))
                exact ⟨hsep.1.symm, fun hadj ↦ hsep.2 hadj.symm⟩
            · refine Fin.lastCases ?_ (fun i₂' ↦ ?_) i₂
              · intro _ j₁ j₂
                simp only [R', Fin.snoc_last, Fin.snoc_castSucc]
                exact hRsepY i₁' j₁ (P j₂) (hYcY (hPYc j₂))
              · intro hne j₁ j₂
                simp only [R', Fin.snoc_castSucc]
                exact hRanti i₁' i₂' (fun h ↦ hne (congrArg Fin.castSucc h)) j₁ j₂
          have hR'_sepY : ∀ i : Fin (b + 1), ∀ j : Fin l, ∀ v ∈ Y_new ∩ setNeighborhood G J₁,
              R' i j ≠ v ∧ ¬ G.Adj (R' i j) v := by
            intro i j v hv
            refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
            · simp only [R', Fin.snoc_last]
              have hf := hY_new_forb v hv.1 (P j) (hP_in_forb j)
              exact ⟨hf.1.symm, hf.2⟩
            · simp only [R', Fin.snoc_castSucc]
              exact hRsepY i₀ j v (hY₁_Y hv)
          have hR'_x : ∀ u ∈ J₁, ∀ i : Fin (b + 1), ∀ j : Fin l,
              R' i j ≠ u ∧ (G.Adj u (R' i j) ↔ j.val = 0) := by
            intro u hu i j
            refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
            · simp only [R', Fin.snoc_last]
              refine ⟨(hP_ne_I u (hJ₁_I hu) j).symm, ?_⟩
              constructor
              · intro hadj
                by_contra hj0
                exact hP_nonadj_J u hu.1 j (by omega) hadj
              · intro hj0
                have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
                rw [hjeq, hP0]
                exact hu.2
            · simp only [R', Fin.snoc_castSucc]
              exact hRx u (hJ₁_I hu) i₀ j
          have hL_sep₁ : ∀ i (j : Fin l), ∀ v ∈ J₁ ∪ (Y_new ∩ setNeighborhood G J₁),
              L i j ≠ v ∧ ¬ G.Adj (L i j) v := fun i j v hv ↦
            hLsep i j v (hv.elim (fun h ↦ Or.inl (hJ₁_I h)) (fun h ↦ Or.inr (hY₁_Y h)))
          have hdom₁ : ∀ v ∈ Y_new ∩ setNeighborhood G J₁, ∃ u ∈ J₁, G.Adj u v := fun _ hv ↦ hv.2
          exact ih a (b + 1) (a' + 1) b' (by omega) (by omega)
            J₁ (Y_new ∩ setNeighborhood G J₁) (hJ₁_I.trans hII₀) (hY₁_Y.trans hYY₀)
            hdom₁ hcase1 L hL0 hLpos hLanti hL_sep₁ R' hR'_anti hR'_sepY hR'_x

/-- In a finite graph `G` with no induced subdivided star having `d` legs of order `l` (`2 ≤ l`)
and with `c`-colorable open neighborhoods, if an independent set `I` dominates a disjoint set `Y`
whose induced subgraph is not `indepDomBound l c (N + d)`-colorable, then there exist `N` pairwise
anticomplete induced paths of order `l`, each starting in `I` with all remaining vertices in `Y`. -/
theorem exists_anticomplete_pathGraph_embeddings_of_indep_dominator {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} {d l c N : ℕ} (hl : 2 ≤ l)
    (hfree : ¬ HasInducedSubdividedStar G d l)
    (hc : ∀ u : V, (G.induce (G.neighborSet u)).Colorable c)
    {I Y : Set V} (hI : G.IsIndepSet I) (hdisj : Disjoint I Y)
    (hdom : ∀ y ∈ Y, ∃ x ∈ I, G.Adj x y)
    (hcol : ¬ (G.induce Y).Colorable (indepDomBound l c (N + d))) :
    ∃ L : Fin N → _root_.SimpleGraph.pathGraph l ↪g G,
      (∀ i, L i ⟨0, by omega⟩ ∈ I) ∧
      (∀ i (j : Fin l), 0 < j.val → L i j ∈ Y) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → ∀ j₁ j₂ : Fin l,
        L i₁ j₁ ≠ L i₂ j₂ ∧ ¬ G.Adj (L i₁ j₁) (L i₂ j₂)) := by
  obtain ⟨L, hL0, hLpos, hLanti⟩ :=
    exists_anticomplete_pathGraph_embeddings_aux hl hfree hc hI hdisj
      (N + d) 0 0 N d rfl (Nat.zero_add d) I Y Set.Subset.rfl Set.Subset.rfl hdom hcol
      Fin.elim0 (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
      (fun i ↦ Fin.elim0 i) Fin.elim0 (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
      (fun _ _ i ↦ Fin.elim0 i)
  have heq : N = 0 + N := (Nat.zero_add N).symm
  refine ⟨fun i ↦ L (i.cast heq), fun i ↦ hL0 (i.cast heq), fun i j hj ↦ hLpos (i.cast heq) j hj,
    fun i₁ i₂ hne j₁ j₂ ↦
      hLanti (i₁.cast heq) (i₂.cast heq) (fun h ↦ hne (Fin.cast_injective heq h)) j₁ j₂⟩

end IndepDominator

section BallBound

/-- Distance layer at exact extended distance `k` from `v₀`. -/
private def distLayer {V : Type*} (G : SimpleGraph V) (v₀ : V) (k : ℕ) : Set V :=
  {x : V | G.edist v₀ x = (k : ℕ∞)}

private lemma exists_adj_prev_layer {V : Type*} {G : SimpleGraph V} {v₀ x : V} {k : ℕ}
    (hx : G.edist v₀ x = ((k + 1 : ℕ) : ℕ∞)) :
    ∃ w : V, G.edist v₀ w = (k : ℕ∞) ∧ G.Adj w x := by
  have hne_top : G.edist v₀ x ≠ ⊤ := by rw [hx]; exact ENat.natCast_ne_top _
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne_top
  have hlen : p.length = k + 1 := by
    have hcast : (p.length : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) := hp.trans hx
    exact Nat.cast_injective hcast
  let p_rev := p.reverse
  have hrev_notnil : ¬ p_rev.Nil := fun hnil ↦ by
    have hlen_rev : p_rev.length = 0 := Walk.length_eq_zero_iff.mpr hnil
    rw [Walk.length_reverse] at hlen_rev
    omega
  cases hp_rev : p_rev with
  | nil => exact (hrev_notnil (by rw [hp_rev]; exact Walk.Nil.nil)).elim
  | @cons _ w _ hadj q =>
    refine ⟨w, ?_, hadj.symm⟩
    have hq_len : q.length = k := by
      have h1 : p_rev.length = k + 1 := by rw [Walk.length_reverse]; exact hlen
      rw [hp_rev, Walk.length_cons] at h1
      omega
    have hle : G.edist v₀ w ≤ (k : ℕ∞) := by
      calc G.edist v₀ w ≤ (q.reverse.length : ℕ∞) := G.edist_le q.reverse
        _ = (k : ℕ∞) := by rw [Walk.length_reverse, hq_len]
    have hge : ((k + 1 : ℕ) : ℕ∞) ≤ G.edist v₀ w + 1 := by
      calc ((k + 1 : ℕ) : ℕ∞) = G.edist v₀ x := hx.symm
        _ ≤ G.edist v₀ w + G.edist w x := G.edist_triangle
        _ ≤ G.edist v₀ w + 1 := by
          gcongr
          exact G.edist_le (Walk.cons hadj.symm Walk.nil)
    have hge' : (k : ℕ∞) ≤ G.edist v₀ w := by
      cases hdw : G.edist v₀ w with
      | top => simp
      | coe m =>
        rw [hdw] at hge
        norm_cast at hge ⊢
        omega
    exact le_antisymm hle hge'

private lemma not_adj_of_edist_lt_pred {V : Type*} {G : SimpleGraph V} {v₀ u v : V} {k : ℕ}
    (hu : G.edist v₀ u = (k : ℕ∞)) (hv : ((k + 1 : ℕ) : ℕ∞) < G.edist v₀ v) :
    ¬ G.Adj u v := by
  intro hadj
  have hle : G.edist v₀ v ≤ ((k + 1 : ℕ) : ℕ∞) := by
    calc G.edist v₀ v ≤ G.edist v₀ u + G.edist u v := G.edist_triangle
      _ ≤ (k : ℕ∞) + 1 := by
        rw [hu]
        gcongr
        exact G.edist_le (Walk.cons hadj Walk.nil)
      _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  exact not_lt_of_ge hle hv

/-- Downward stepping contradiction: if layers `0 .. s` are `cs k`-colorable, then layer `s + 1`
cannot anchor `levelStepNeed d cs s` pairwise anticomplete induced paths of order `l` whose
remaining vertices lie strictly beyond layer `s + 1`. -/
private lemma not_exists_anticomplete_paths_at_layer {V : Type*} {G : SimpleGraph V}
    {d l : ℕ} (hl : 2 ≤ l) (hfree : ¬ HasInducedSubdividedStar G d l)
    (v₀ : V) (cs : ℕ → ℕ) :
    ∀ s : ℕ,
      (∀ k ≤ s, (G.induce (distLayer G v₀ k)).Colorable (cs k)) →
      ¬ ∃ P : Fin (levelStepNeed d cs s) → pathGraph l ↪g G,
        (∀ i, G.edist v₀ (P i ⟨0, by omega⟩) = ((s + 1 : ℕ) : ℕ∞)) ∧
        (∀ i (j : Fin l), 0 < j.val → ((s + 1 : ℕ) : ℕ∞) < G.edist v₀ (P i j)) ∧
        (∀ i₁ i₂, i₁ ≠ i₂ → ∀ j₁ j₂ : Fin l,
          P i₁ j₁ ≠ P i₂ j₂ ∧ ¬ G.Adj (P i₁ j₁) (P i₂ j₂)) := by
  intro s
  induction s with
  | zero =>
    rintro _ ⟨P, hP0, hPpos, hPanti⟩
    apply hfree
    refine ⟨v₀, P, ?_, ?_, hPanti⟩
    · intro i j hEq
      by_cases hj : j.val = 0
      · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
        have h0 := hP0 i
        rw [← hj0, hEq, G.edist_self] at h0
        norm_cast at h0
      · have hpos := hPpos i j (by omega)
        rw [hEq, G.edist_self] at hpos
        norm_cast at hpos
    · intro i j
      constructor
      · intro hadj
        by_contra hj0
        have hle : G.edist v₀ (P i j) ≤ 1 := G.edist_le (Walk.cons hadj Walk.nil)
        have hgt := hPpos i j (by omega)
        exact not_lt_of_ge hle hgt
      · intro hj0
        have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hjeq]
        have h1 : G.edist v₀ (P i ⟨0, by omega⟩) = 1 := by simpa using hP0 i
        exact G.edist_eq_one_iff_adj.mp h1
  | succ s ih =>
    classical
    rintro hcol ⟨P, hP0, hPpos, hPanti⟩
    let N := levelStepNeed d cs (s + 1)
    let N_prev := levelStepNeed d cs s
    have hN_eq : N = max (cs (s + 1)) 1 * (2 * d + 1) * N_prev := rfl
    -- Choose a predecessor w i in layer s + 1 adjacent to P i 0
    have hex_w : ∀ i : Fin N, ∃ w : V, G.edist v₀ w = ((s + 1 : ℕ) : ℕ∞) ∧
        G.Adj w (P i ⟨0, by omega⟩) := fun i ↦ exists_adj_prev_layer (hP0 i)
    let w : Fin N → V := fun i ↦ (hex_w i).choose
    have hw_dist : ∀ i : Fin N, G.edist v₀ (w i) = ((s + 1 : ℕ) : ℕ∞) := fun i ↦
      (hex_w i).choose_spec.1
    have hw_adj : ∀ i : Fin N, G.Adj (w i) (P i ⟨0, by omega⟩) := fun i ↦
      (hex_w i).choose_spec.2
    -- Color layer s + 1 with m := max (cs (s + 1)) 1 colors
    let m := max (cs (s + 1)) 1
    have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    obtain ⟨col⟩ := (hcol (s + 1) le_rfl).mono (le_max_left (cs (s + 1)) 1)
    let cls : Fin m → Finset (Fin N) := fun q ↦
      Finset.univ.filter fun i ↦ col ⟨w i, hw_dist i⟩ = q
    have hsum_cls : N ≤ ∑ q : Fin m, (cls q).card := by
      have hcov : (Finset.univ : Finset (Fin N)) ⊆ Finset.univ.biUnion cls := fun i _ ↦
        Finset.mem_biUnion.mpr ⟨col ⟨w i, hw_dist i⟩, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      calc N = (Finset.univ : Finset (Fin N)).card := by simp
        _ ≤ (Finset.univ.biUnion cls).card := Finset.card_le_card hcov
        _ ≤ ∑ q : Fin m, (cls q).card := Finset.card_biUnion_le
    have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    obtain ⟨q₀, -, hq₀_max⟩ := Finset.exists_max_image Finset.univ (fun q ↦ (cls q).card) hm_ne
    let S₀ : Finset (Fin N) := cls q₀
    have hS₀_card : N ≤ m * S₀.card := by
      calc N ≤ ∑ q : Fin m, (cls q).card := hsum_cls
        _ ≤ ∑ _q : Fin m, S₀.card := Finset.sum_le_sum fun q _ ↦ hq₀_max q (Finset.mem_univ _)
        _ = m * S₀.card := by simp
    have hS₀_nonadj : ∀ i ∈ S₀, ∀ j ∈ S₀, ¬ G.Adj (w i) (w j) := by
      intro i hi j hj hadj
      have hci : col ⟨w i, hw_dist i⟩ = q₀ := (Finset.mem_filter.mp hi).2
      have hcj : col ⟨w j, hw_dist j⟩ = q₀ := (Finset.mem_filter.mp hj).2
      have hadj' : (G.induce (distLayer G v₀ (s + 1))).Adj ⟨w i, hw_dist i⟩ ⟨w j, hw_dist j⟩ :=
        hadj
      exact col.valid hadj' (hci.trans hcj.symm)
    -- Non-adjacency of w i to interior vertices of any P j
    have hw_nonadj_pos : ∀ i j : Fin N, ∀ t : Fin l, 0 < t.val → ¬ G.Adj (w i) (P j t) := by
      intro i j t ht
      have hgt : (((s + 1) + 1 : ℕ) : ℕ∞) < G.edist v₀ (P j t) := hPpos j t ht
      exact not_adj_of_edist_lt_pred (hw_dist i) hgt
    have hw_ne_P : ∀ i j : Fin N, ∀ t : Fin l, w i ≠ P j t := by
      intro i j t hEq
      have hdw := hw_dist i
      rw [hEq] at hdw
      by_cases ht : t.val = 0
      · have ht0 : t = ⟨0, by omega⟩ := Fin.ext ht
        rw [ht0, hP0 j] at hdw
        norm_cast at hdw
        omega
      · have hgt := hPpos j t (by omega)
        rw [hdw] at hgt
        norm_cast at hgt
        omega
    -- Define relation R i j : G.Adj (w i) (P j 0)
    let R : Fin N → Fin N → Prop := fun i j ↦ G.Adj (w i) (P j ⟨0, by omega⟩)
    -- Every i ∈ S₀ has out-degree ≤ d (otherwise w i yields a subdivided star)
    have hdeg : ∀ i ∈ S₀, {j ∈ (S₀ : Set (Fin N)) | j ≠ i ∧ R i j}.ncard ≤ d := by
      intro i _
      by_contra hgt
      push Not at hgt
      let T : Finset (Fin N) := S₀.filter fun j ↦ j ≠ i ∧ R i j
      have hT_card : d ≤ T.card := by
        have hset : ({j ∈ (S₀ : Set (Fin N)) | j ≠ i ∧ R i j} : Set (Fin N)) =
            (T : Set (Fin N)) := by
          ext j; simp [T]
        rw [hset, Set.ncard_coe_finset] at hgt
        omega
      have hEmb : Nonempty (Fin d ↪ T) :=
        Function.Embedding.nonempty_of_card_le (by simpa using hT_card)
      obtain ⟨emb⟩ := hEmb
      apply hfree
      refine ⟨w i, fun k ↦ P (emb k).val, ?_, ?_, ?_⟩
      · intro k t
        exact (hw_ne_P i (emb k).val t).symm
      · intro k t
        constructor
        · intro hadj
          by_contra ht0
          exact hw_nonadj_pos i (emb k).val t (by omega) hadj
        · intro ht0
          have hteq : t = ⟨0, by omega⟩ := Fin.ext ht0
          rw [hteq]
          exact (Finset.mem_filter.mp (emb k).property).2.2
      · intro k₁ k₂ hne
        exact hPanti (emb k₁).val (emb k₂).val (fun h ↦ hne (emb.injective (Subtype.ext h)))
    obtain ⟨S₁, hS₁_sub, hS₁_card, hS₁_ind⟩ :=
      exists_finset_indep_of_rel_outDegree_le S₀ R hdeg
    have hS₁_ge : N_prev ≤ S₁.card := by
      have h1 : m * (2 * d + 1) * N_prev ≤ m * ((2 * d + 1) * S₁.card) := by
        calc m * (2 * d + 1) * N_prev = N := hN_eq.symm
          _ ≤ m * S₀.card := hS₀_card
          _ ≤ m * ((2 * d + 1) * S₁.card) := Nat.mul_le_mul_left m hS₁_card
      have hpos : 0 < m * (2 * d + 1) := Nat.mul_pos hm_pos (by omega)
      exact Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_assoc] using h1) hpos
    have hEmb₁ : Nonempty (Fin N_prev ↪ S₁) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hS₁_ge)
    obtain ⟨e⟩ := hEmb₁
    -- For each k : Fin N_prev, prepend w (e k) to P (e k)
    let Q : Fin N_prev → pathGraph l ↪g G := fun k ↦
      prependTruncPathGraphEmbedding hl (P (e k).val)
        (fun t _ ↦ hw_ne_P (e k).val (e k).val t)
        (hw_adj (e k).val)
        (fun t ht _ ↦ hw_nonadj_pos (e k).val (e k).val t ht)
    have hQ_0 : ∀ k, Q k ⟨0, by omega⟩ = w (e k).val := fun k ↦
      prependTruncPathGraphEmbedding_apply_zero hl (P (e k).val) _ _ _
    have hQ_pos : ∀ k {t : Fin l} (ht : 0 < t.val), Q k t = P (e k).val ⟨t.val - 1, by omega⟩ :=
      fun k {_} ht ↦ prependTruncPathGraphEmbedding_apply_pos hl (P (e k).val) _ _ _ ht
    have hQ0 : ∀ k, G.edist v₀ (Q k ⟨0, by omega⟩) = ((s + 1 : ℕ) : ℕ∞) := fun k ↦ by
      rw [hQ_0]
      exact hw_dist (e k).val
    have hQpos : ∀ k (t : Fin l), 0 < t.val → ((s + 1 : ℕ) : ℕ∞) < G.edist v₀ (Q k t) := by
      intro k t ht
      rw [hQ_pos k ht]
      by_cases ht1 : t.val - 1 = 0
      · have hidx : (⟨t.val - 1, by omega⟩ : Fin l) = ⟨0, by omega⟩ := Fin.ext ht1
        rw [hidx, hP0 (e k).val]
        norm_cast
        omega
      · have hgt := hPpos (e k).val ⟨t.val - 1, by omega⟩ (by dsimp; omega)
        have hlt : ((s + 1 : ℕ) : ℕ∞) < (((s + 1) + 1 : ℕ) : ℕ∞) := by norm_cast; omega
        exact hlt.trans hgt
    have hQanti : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ t₁ t₂ : Fin l,
        Q k₁ t₁ ≠ Q k₂ t₂ ∧ ¬ G.Adj (Q k₁ t₁) (Q k₂ t₂) := by
      intro k₁ k₂ hne t₁ t₂
      have he_ne : (e k₁).val ≠ (e k₂).val := fun h ↦ hne (e.injective (Subtype.ext h))
      have h1S₀ : (e k₁).val ∈ S₀ := hS₁_sub (e k₁).property
      have h2S₀ : (e k₂).val ∈ S₀ := hS₁_sub (e k₂).property
      by_cases ht₁ : 0 < t₁.val <;> by_cases ht₂ : 0 < t₂.val
      · rw [hQ_pos k₁ ht₁, hQ_pos k₂ ht₂]
        exact hPanti (e k₁).val (e k₂).val he_ne _ _
      · have ht₂0 : t₂ = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [ht₂0, hQ_pos k₁ ht₁, hQ_0 k₂]
        refine ⟨(hw_ne_P (e k₂).val (e k₁).val _).symm, ?_⟩
        by_cases ht1' : t₁.val - 1 = 0
        · have hidx : (⟨t₁.val - 1, by omega⟩ : Fin l) = ⟨0, by omega⟩ := Fin.ext ht1'
          rw [hidx]
          exact fun hadj ↦ hS₁_ind (e k₂).val (e k₂).property (e k₁).val
              (e k₁).property he_ne.symm hadj.symm
        · exact fun hadj ↦ hw_nonadj_pos (e k₂).val (e k₁).val ⟨t₁.val - 1, by omega⟩
            (by dsimp; omega) hadj.symm
      · have ht₁0 : t₁ = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [ht₁0, hQ_0 k₁, hQ_pos k₂ ht₂]
        refine ⟨hw_ne_P (e k₁).val (e k₂).val _, ?_⟩
        by_cases ht2' : t₂.val - 1 = 0
        · have hidx : (⟨t₂.val - 1, by omega⟩ : Fin l) = ⟨0, by omega⟩ := Fin.ext ht2'
          rw [hidx]
          exact hS₁_ind (e k₁).val (e k₁).property (e k₂).val (e k₂).property he_ne
        · exact hw_nonadj_pos (e k₁).val (e k₂).val ⟨t₂.val - 1, by omega⟩ (by dsimp; omega)
      · have ht₁0 : t₁ = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        have ht₂0 : t₂ = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [ht₁0, ht₂0, hQ_0 k₁, hQ_0 k₂]
        refine ⟨?_, hS₀_nonadj (e k₁).val h1S₀ (e k₂).val h2S₀⟩
        intro heqw
        have hadj : G.Adj (w (e k₁).val) (P (e k₂).val ⟨0, by omega⟩) := heqw ▸ hw_adj (e k₂).val
        exact hS₁_ind (e k₁).val (e k₁).property (e k₂).val (e k₂).property he_ne hadj
    exact ih (fun k hk ↦ hcol k (Nat.le_succ_of_le hk)) ⟨Q, hQ0, hQpos, hQanti⟩

private lemma colorable_distLayer_of_not_hasInducedSubdividedStar {V : Type*} [Finite V]
    {G : SimpleGraph V} {d l c : ℕ} (hl : 2 ≤ l)
    (hfree : ¬ HasInducedSubdividedStar G d l)
    (hc : ∀ u : V, (G.induce (G.neighborSet u)).Colorable c) (v₀ : V) :
    ∀ r : ℕ, (G.induce (distLayer G v₀ r)).Colorable (levelColorBound d l c r) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    match r with
    | 0 =>
      have hsub : distLayer G v₀ 0 ⊆ {v₀} := by
        intro x hx
        exact (G.edist_eq_zero_iff.mp hx).symm
      rw [levelColorBound]
      exact (colorable_induce_of_natCard_le (s := {v₀}) (n := 1) (by simp)).induce_mono hsub
    | 1 =>
      have hsub : distLayer G v₀ 1 ⊆ G.neighborSet v₀ := by
        intro x hx
        exact G.edist_eq_one_iff_adj.mp (by simpa [distLayer] using hx)
      rw [levelColorBound]
      exact ((hc v₀).induce_mono hsub).mono (le_max_left c 1)
    | r + 2 =>
      classical
      let cs : ℕ → ℕ := fun k ↦ if k < r + 2 then levelColorBound d l c k else 0
      have hcs_eq : ∀ k ≤ r + 1, cs k = levelColorBound d l c k := fun k hk ↦ by
        simp [cs, Nat.lt_succ_of_le hk]
      have hcol_prev :
          (G.induce (distLayer G v₀ (r + 1))).Colorable (levelColorBound d l c (r + 1)) :=
        ih (r + 1) (by omega)
      obtain ⟨col⟩ := hcol_prev
      let I_cls : Fin (levelColorBound d l c (r + 1)) → Set V := fun q ↦
        {x : V | ∃ hx : x ∈ distLayer G v₀ (r + 1), col ⟨x, hx⟩ = q}
      let Y_cls : Fin (levelColorBound d l c (r + 1)) → Set V := fun q ↦
        distLayer G v₀ (r + 2) ∩ setNeighborhood G (I_cls q)
      have hcov : distLayer G v₀ (r + 2) ⊆
          ⋃ q ∈ (Finset.univ : Finset (Fin (levelColorBound d l c (r + 1)))), Y_cls q := by
        intro x hx
        obtain ⟨w, hw, hwx⟩ := exists_adj_prev_layer hx
        refine Set.mem_biUnion (Finset.mem_univ (col ⟨w, hw⟩)) ?_
        exact ⟨hx, w, ⟨hw, rfl⟩, hwx⟩
      have hpiece : ∀ q : Fin (levelColorBound d l c (r + 1)),
          (G.induce (Y_cls q)).Colorable (indepDomBound l c (levelStepNeed d cs r + d)) := by
        intro q
        by_contra hnot
        have hIq_indep : G.IsIndepSet (I_cls q) := by
          intro a ⟨ha, hca⟩ b ⟨hb, hcb⟩ _ hadj
          have hadj' : (G.induce (distLayer G v₀ (r + 1))).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hadj
          exact col.valid hadj' (hca.trans hcb.symm)
        have hdisj : Disjoint (I_cls q) (Y_cls q) := by
          rw [Set.disjoint_left]
          intro x ⟨hx1, _⟩ ⟨hx2, _⟩
          have h1 : G.edist v₀ x = ((r + 1 : ℕ) : ℕ∞) := hx1
          have h2 : G.edist v₀ x = ((r + 2 : ℕ) : ℕ∞) := hx2
          rw [h1] at h2
          norm_cast at h2
          omega
        have hdom : ∀ y ∈ Y_cls q, ∃ x ∈ I_cls q, G.Adj x y := fun _ hy ↦ hy.2
        obtain ⟨L, hL0, hLpos, hLanti⟩ :=
          exists_anticomplete_pathGraph_embeddings_of_indep_dominator hl hfree hc
            hIq_indep hdisj hdom hnot
        have hcol_le : ∀ k ≤ r, (G.induce (distLayer G v₀ k)).Colorable (cs k) := by
          intro k hk
          rw [hcs_eq k (Nat.le_succ_of_le hk)]
          exact ih k (by omega)
        apply not_exists_anticomplete_paths_at_layer hl hfree v₀ cs r hcol_le
        refine ⟨L, ?_, ?_, hLanti⟩
        · intro i
          exact (hL0 i).1
        · intro i j hj
          have hy : L i j ∈ distLayer G v₀ (r + 2) := (hLpos i j hj).1
          rw [show G.edist v₀ (L i j) = ((r + 2 : ℕ) : ℕ∞) from hy]
          norm_cast
          omega
      have hsum := colorable_induce_of_subset_biUnion hcov (fun q _ ↦ hpiece q)
      simpa [levelColorBound, cs] using hsum

/-- **Radius-`r` ball chromatic bound for subdivided-star-free graphs**: in any finite graph `G`
containing no induced subdivided star with `d` legs of order `l` (`2 ≤ l`) and having `c`-colorable
open neighborhoods, every radius-`r` metric ball around `v₀` is
`subdividedStarBallBound d l c r`-colorable. -/
theorem colorable_ball_of_not_hasInducedSubdividedStar {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} {d l c : ℕ} (hl : 2 ≤ l)
    (hfree : ¬ HasInducedSubdividedStar G d l)
    (hc : ∀ u : V, (G.induce (G.neighborSet u)).Colorable c)
    (v₀ : V) (r : ℕ) :
    (G.induce {x : V | G.edist v₀ x ≤ r}).Colorable (subdividedStarBallBound d l c r) := by
  have hcov : {x : V | G.edist v₀ x ≤ r} ⊆
      ⋃ s ∈ Finset.range (r + 1), distLayer G v₀ s := by
    intro x hx
    have hx' : G.edist v₀ x ≤ r := hx
    cases hdx : G.edist v₀ x with
    | top =>
      rw [hdx] at hx'
      simp at hx'
    | coe s =>
      rw [hdx] at hx'
      have hs : s ≤ r := Nat.cast_le.mp hx'
      exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)) hdx
  exact colorable_induce_of_subset_biUnion hcov
    (fun s _ ↦ colorable_distLayer_of_not_hasInducedSubdividedStar hl hfree hc v₀ s)

end BallBound

section Examples

example : HasInducedSubdividedStar (pathGraph 5) 2 2 := by
  let L0 : pathGraph 2 ↪g pathGraph 5 :=
    { toFun := ![⟨1, by omega⟩, ⟨0, by omega⟩]
      inj' := by decide
      map_rel_iff' := by decide }
  let L1 : pathGraph 2 ↪g pathGraph 5 :=
    { toFun := ![⟨3, by omega⟩, ⟨4, by omega⟩]
      inj' := by decide
      map_rel_iff' := by decide }
  refine ⟨⟨2, by omega⟩, ![L0, L1], ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro i₁ i₂ hne j₁ j₂; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      first | exact (hne rfl).elim | decide

example : ¬ HasInducedSubdividedStar (pathGraph 4) 3 2 := by
  rintro ⟨r, L, -, hr_adj, hanti⟩
  have h0 : (pathGraph 4).Adj r (L 0 0) := (hr_adj 0 0).mpr rfl
  have h1 : (pathGraph 4).Adj r (L 1 0) := (hr_adj 1 0).mpr rfl
  have h2 : (pathGraph 4).Adj r (L 2 0) := (hr_adj 2 0).mpr rfl
  rw [pathGraph_adj] at h0 h1 h2
  have h01 : L 0 0 ≠ L 1 0 := (hanti 0 1 (by decide) 0 0).1
  have h02 : L 0 0 ≠ L 2 0 := (hanti 0 2 (by decide) 0 0).1
  have h12 : L 1 0 ≠ L 2 0 := (hanti 1 2 (by decide) 0 0).1
  have hv01 : (L 0 0).val ≠ (L 1 0).val := fun h ↦ h01 (Fin.ext h)
  have hv02 : (L 0 0).val ≠ (L 2 0).val := fun h ↦ h02 (Fin.ext h)
  have hv12 : (L 1 0).val ≠ (L 2 0).val := fun h ↦ h12 (Fin.ext h)
  omega

end Examples

end PaperLib.SimpleGraph
