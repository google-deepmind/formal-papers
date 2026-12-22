/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HereditaryGraph.P5Kite
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

/-!
# Complement Obstructions and Separation Lemmas Near Induced `C_4` in `(P_5, kite)`-Free Graphs

This module establishes the complement-graph forbidden-configuration lemmas (`house` and `chair`
in `Gᶜ` yielding `P_5` and `kite` in `G`), modular separation along paths in induced subgraphs,
and the homogeneous-attachment mixed edge/non-edge obstruction lemma used for prime
`(P_5, kite)`-free graphs containing an induced `2K_2`.

## Main results

- `PaperLib.SimpleGraph.not_house_compl_of_pathGraphFive`: an induced house in `Gᶜ` yields an
  induced `P_5` in `G`.
- `PaperLib.SimpleGraph.not_chair_compl_of_kiteGraphP4`: an induced chair in `Gᶜ` yields an
  induced `kite` in `G`.
- `PaperLib.SimpleGraph.exists_adj_compl_of_not_neighborSet_subset`: non-domination witness in
  the complement graph.
- `PaperLib.SimpleGraph.c4_not_two_adj_compl`: no vertex attaches in `Gᶜ` to two adjacent
  vertices of an induced `C_4` while avoiding the other two.
- `PaperLib.SimpleGraph.c4_classify_attach_compl`: no vertex attaches in `Gᶜ` to exactly two
  adjacent vertices of an induced `C_4`.
- `PaperLib.SimpleGraph.exists_sep_compl_of_isPrimeGraph` and
  `PaperLib.SimpleGraph.exists_walk_sep_compl_of_isPrimeGraph`: modular separation lemmas for
  co-prime graphs.
- `PaperLib.SimpleGraph.connected_induce_connectedComponentMk`: induced connectivity on
  connected components.
- `PaperLib.SimpleGraph.c4_no_T_edge_and_nonedge_compl`: impossibility of a homogeneous
  attachment set containing both an edge and a non-edge across an asymmetric vertex.

## References

- C. Brause and M. Geißer, *On graphs without an induced path on 5 vertices and without an
  induced dart or kite*, Extended Abstracts of EUROCOMB 2021, *Trends in Mathematics* **14**,
  Birkhäuser (2021), 311–317, doi:10.1007/978-3-030-83823-2_49.
- J. L. Fouquet, *A strengthening of Ben Rebea's lemma*, J. Combin. Theory Ser. B **59** (1993),
  35–40, doi:10.1006/jctb.1993.1051.
* Shenwei Huang, Yiao Ju, T. Karthick, *Coloring ($P_5$, kite)-free graphs*, arXiv:2204.08631
  (2022) (source licensed under CC BY 4.0).

## Tags

simple graph, hereditary graph class, P5-free, kite-free, modular decomposition
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section Obstructions

/-- An induced house in `Gᶜ` contradicts `G.IsInducedSubgraphFree (pathGraph 5)`. -/
theorem not_house_compl_of_pathGraphFive {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    {v0 v1 v2 v3 v4 : V}
    (hn01 : ¬ Gᶜ.Adj v0 v1) (hn12 : ¬ Gᶜ.Adj v1 v2)
    (hn23 : ¬ Gᶜ.Adj v2 v3) (hn34 : ¬ Gᶜ.Adj v3 v4)
    (h02 : Gᶜ.Adj v0 v2) (h03 : Gᶜ.Adj v0 v3) (h04 : Gᶜ.Adj v0 v4)
    (h13 : Gᶜ.Adj v1 v3) (h14 : Gᶜ.Adj v1 v4) (h24 : Gᶜ.Adj v2 v4) : False := by
  have hne01 : v0 ≠ v1 := fun h ↦ hn12 (h ▸ h02)
  have hne12 : v1 ≠ v2 := fun h ↦ hn01 (h ▸ h02)
  have hne23 : v2 ≠ v3 := fun h ↦ hn12 (h ▸ h13)
  have hne34 : v3 ≠ v4 := fun h ↦ hn23 (h ▸ h24)
  have g01 : G.Adj v0 v1 := by by_contra h; exact hn01 ⟨hne01, h⟩
  have g12 : G.Adj v1 v2 := by by_contra h; exact hn12 ⟨hne12, h⟩
  have g23 : G.Adj v2 v3 := by by_contra h; exact hn23 ⟨hne23, h⟩
  have g34 : G.Adj v3 v4 := by by_contra h; exact hn34 ⟨hne34, h⟩
  let g : Fin 5 → V
    | 0 => v0
    | 1 => v1
    | 2 => v2
    | 3 => v3
    | 4 => v4
  have hinj : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact absurd hab (by
          dsimp only [g]
          first
          | exact hne01 | exact hne01.symm | exact hne12 | exact hne12.symm
          | exact hne23 | exact hne23.symm | exact hne34 | exact hne34.symm
          | exact Gᶜ.ne_of_adj h02 | exact (Gᶜ.ne_of_adj h02).symm
          | exact Gᶜ.ne_of_adj h03 | exact (Gᶜ.ne_of_adj h03).symm
          | exact Gᶜ.ne_of_adj h04 | exact (Gᶜ.ne_of_adj h04).symm
          | exact Gᶜ.ne_of_adj h13 | exact (Gᶜ.ne_of_adj h13).symm
          | exact Gᶜ.ne_of_adj h14 | exact (Gᶜ.ne_of_adj h14).symm
          | exact Gᶜ.ne_of_adj h24 | exact (Gᶜ.ne_of_adj h24).symm)
  let e : pathGraph 5 ↪g G :=
    { toFun := g
      inj' := hinj
      map_rel_iff' := fun {a b} ↦ by
        fin_cases a <;> fin_cases b <;> simp only [pathGraph_adj, g]
        all_goals
          first
          | exact iff_of_false (G.loopless.irrefl _) (by decide)
          | exact iff_of_false (fun h ↦ h02.2 h) (by decide)
          | exact iff_of_false (fun h ↦ h02.2 h.symm) (by decide)
          | exact iff_of_false (fun h ↦ h03.2 h) (by decide)
          | exact iff_of_false (fun h ↦ h03.2 h.symm) (by decide)
          | exact iff_of_false (fun h ↦ h04.2 h) (by decide)
          | exact iff_of_false (fun h ↦ h04.2 h.symm) (by decide)
          | exact iff_of_false (fun h ↦ h13.2 h) (by decide)
          | exact iff_of_false (fun h ↦ h13.2 h.symm) (by decide)
          | exact iff_of_false (fun h ↦ h14.2 h) (by decide)
          | exact iff_of_false (fun h ↦ h14.2 h.symm) (by decide)
          | exact iff_of_false (fun h ↦ h24.2 h) (by decide)
          | exact iff_of_false (fun h ↦ h24.2 h.symm) (by decide)
          | exact iff_of_true (by
              first
              | exact g01 | exact g01.symm | exact g12 | exact g12.symm
              | exact g23 | exact g23.symm | exact g34 | exact g34.symm) (by decide) }
  exact ((isInducedSubgraphFree_iff G (pathGraph 5)).mp hP5).false e

/-- An induced chair in `Gᶜ` contradicts `G.IsInducedSubgraphFree kiteGraphP4`. -/
theorem not_chair_compl_of_kiteGraphP4 {V : Type*} {G : _root_.SimpleGraph V}
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    {v0 v1 v2 v3 v4 : V} (hne14 : v1 ≠ v4)
    (hn01 : ¬ Gᶜ.Adj v0 v1) (hn12 : ¬ Gᶜ.Adj v1 v2) (hn23 : ¬ Gᶜ.Adj v2 v3)
    (hn04 : ¬ Gᶜ.Adj v0 v4) (hn14 : ¬ Gᶜ.Adj v1 v4) (hn24 : ¬ Gᶜ.Adj v2 v4)
    (h02 : Gᶜ.Adj v0 v2) (h03 : Gᶜ.Adj v0 v3)
    (h13 : Gᶜ.Adj v1 v3) (h34 : Gᶜ.Adj v3 v4) : False := by
  have hne01 : v0 ≠ v1 := fun h ↦ hn12 (h ▸ h02)
  have hne12 : v1 ≠ v2 := fun h ↦ hn01 (h ▸ h02)
  have hne23 : v2 ≠ v3 := fun h ↦ hn12 (h ▸ h13)
  have hne04 : v0 ≠ v4 := fun h ↦ hn24 (h ▸ h02.symm)
  have g01 : G.Adj v0 v1 := by by_contra h; exact hn01 ⟨hne01, h⟩
  have g12 : G.Adj v1 v2 := by by_contra h; exact hn12 ⟨hne12, h⟩
  have g23 : G.Adj v2 v3 := by by_contra h; exact hn23 ⟨hne23, h⟩
  have g04 : G.Adj v0 v4 := by by_contra h; exact hn04 ⟨hne04, h⟩
  have g14 : G.Adj v1 v4 := by by_contra h; exact hn14 ⟨hne14, h⟩
  have g24 : G.Adj v2 v4 := by
    by_contra h
    exact hn24 ⟨fun h' ↦ hn23 (h' ▸ h34.symm), h⟩
  exact ((isInducedSubgraphFree_iff G kiteGraphP4).mp hKite).false
    (kiteGraphP4Embedding g01 g12 g23 g04 g14 g24 h02.2 h03.2 h13.2 (fun h ↦ h34.2 h))

private lemma not_house_of_mat {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    {k : ℕ} (v : Fin k → V)
    (adj : Fin k → Fin k → Bool) (hadj : ∀ i j, adj i j = true ↔ Gᶜ.Adj (v i) (v j))
    {a b c d e : Fin k}
    (hab : adj a b = false) (hbc : adj b c = false)
    (hcd : adj c d = false) (hde : adj d e = false)
    (hac : adj a c = true) (had : adj a d = true) (hae : adj a e = true)
    (hbd : adj b d = true) (hbe : adj b e = true) (hce : adj c e = true) : False :=
  not_house_compl_of_pathGraphFive hP5
    (fun h ↦ Bool.false_ne_true (hab.symm.trans ((hadj a b).mpr h)))
    (fun h ↦ Bool.false_ne_true (hbc.symm.trans ((hadj b c).mpr h)))
    (fun h ↦ Bool.false_ne_true (hcd.symm.trans ((hadj c d).mpr h)))
    (fun h ↦ Bool.false_ne_true (hde.symm.trans ((hadj d e).mpr h)))
    ((hadj a c).mp hac) ((hadj a d).mp had) ((hadj a e).mp hae)
    ((hadj b d).mp hbd) ((hadj b e).mp hbe) ((hadj c e).mp hce)

private lemma not_chair_of_mat {V : Type*} {G : _root_.SimpleGraph V}
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    {k : ℕ} (v : Fin k → V) (hinj : Function.Injective v)
    (adj : Fin k → Fin k → Bool) (hadj : ∀ i j, adj i j = true ↔ Gᶜ.Adj (v i) (v j))
    {a b c d e : Fin k} (hne : b ≠ e)
    (hab : adj a b = false) (hbc : adj b c = false) (hcd : adj c d = false)
    (hae : adj a e = false) (hbe : adj b e = false) (hce : adj c e = false)
    (hac : adj a c = true) (had : adj a d = true)
    (hbd : adj b d = true) (hde : adj d e = true) : False :=
  not_chair_compl_of_kiteGraphP4 hKite (hinj.ne hne)
    (fun h ↦ Bool.false_ne_true (hab.symm.trans ((hadj a b).mpr h)))
    (fun h ↦ Bool.false_ne_true (hbc.symm.trans ((hadj b c).mpr h)))
    (fun h ↦ Bool.false_ne_true (hcd.symm.trans ((hadj c d).mpr h)))
    (fun h ↦ Bool.false_ne_true (hae.symm.trans ((hadj a e).mpr h)))
    (fun h ↦ Bool.false_ne_true (hbe.symm.trans ((hadj b e).mpr h)))
    (fun h ↦ Bool.false_ne_true (hce.symm.trans ((hadj c e).mpr h)))
    ((hadj a c).mp hac) ((hadj a d).mp had) ((hadj b d).mp hbd) ((hadj d e).mp hde)

private def isHouse5 {k : ℕ} (adj : Fin k → Fin k → Bool) (a b c d e : Fin k) : Bool :=
  !adj a b && !adj b c && !adj c d && !adj d e &&
  adj a c && adj a d && adj a e && adj b d && adj b e && adj c e

private def isChair5 {k : ℕ} (adj : Fin k → Fin k → Bool) (a b c d e : Fin k) : Bool :=
  decide (b ≠ e) && !adj a b && !adj b c && !adj c d && !adj a e && !adj b e && !adj c e &&
  adj a c && adj a d && adj b d && adj d e

private def hasObs {k : ℕ} (adj : Fin k → Fin k → Bool) :
    List (Bool × Fin k × Fin k × Fin k × Fin k × Fin k) → Bool
  | [] => false
  | (isH, a, b, c, d, e) :: rest =>
    (if isH then isHouse5 adj a b c d e else isChair5 adj a b c d e) || hasObs adj rest

private lemma false_of_hasObs {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    {k : ℕ} (v : Fin k → V) (hinj : Function.Injective v)
    (adj : Fin k → Fin k → Bool) (hadj : ∀ i j, adj i j = true ↔ Gᶜ.Adj (v i) (v j))
    (l : List (Bool × Fin k × Fin k × Fin k × Fin k × Fin k)) (hl : hasObs adj l = true) :
    False := by
  induction l with
  | nil => simp [hasObs] at hl
  | cons hd tl ih =>
    rcases hd with ⟨isH, a, b, c, d, e⟩
    simp only [hasObs, Bool.or_eq_true] at hl
    rcases hl with hnow | hrest
    · cases isH
      · change isChair5 adj a b c d e = true at hnow
        simp only [isChair5, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hnow
        rcases hnow with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, hab⟩, hbc⟩, hcd⟩, hae⟩, hbe⟩, hce⟩, hac⟩, had⟩, hbd⟩, hde⟩
        exact not_chair_of_mat hKite v hinj adj hadj hne hab hbc hcd hae hbe hce hac had hbd hde
      · change isHouse5 adj a b c d e = true at hnow
        simp only [isHouse5, Bool.and_eq_true, Bool.not_eq_true'] at hnow
        rcases hnow with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, hac⟩, had⟩, hae⟩, hbd⟩, hbe⟩, hce⟩
        exact not_house_of_mat hP5 v adj hadj hab hbc hcd hde hac had hae hbd hbe hce
    · exact ih hrest

/-- Non-domination in `G` yields, for any edge `u v` in `Gᶜ`, a neighbor of `u` in `Gᶜ`
non-adjacent to `v` in `Gᶜ`. -/
theorem exists_adj_compl_of_not_neighborSet_subset {V : Type*} {G : _root_.SimpleGraph V}
    (hndom : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ¬ (G.neighborSet u ⊆ G.neighborSet v))
    {u v : V} (huv : Gᶜ.Adj u v) : ∃ w : V, w ≠ v ∧ Gᶜ.Adj u w ∧ ¬ Gᶜ.Adj v w := by
  have hsub := hndom v u huv.1.symm (fun h ↦ huv.2 h.symm)
  rw [Set.not_subset] at hsub
  obtain ⟨w, hvw, hnuw⟩ := hsub
  have hvw' : G.Adj v w := hvw
  have hnuw' : ¬ G.Adj u w := hnuw
  have huv2 : ¬ G.Adj v u := fun h ↦ huv.2 h.symm
  have hne_uw : u ≠ w := fun h ↦ huv2 (h ▸ hvw')
  exact ⟨w, fun h ↦ G.loopless.irrefl v (h ▸ hvw'), ⟨hne_uw, hnuw'⟩, fun h ↦ h.2 hvw'⟩

/-- In a `P_5`-free graph, no vertex attaches in `Gᶜ` to exactly two adjacent vertices of an
induced `C_4`. -/
theorem c4_not_two_adj_compl {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    {v0 v1 v2 v3 : V}
    (h01 : Gᶜ.Adj v0 v1) (h12 : Gᶜ.Adj v1 v2)
    (h23 : Gᶜ.Adj v2 v3) (h30 : Gᶜ.Adj v3 v0)
    (hn02 : ¬ Gᶜ.Adj v0 v2) (hn13 : ¬ Gᶜ.Adj v1 v3)
    {x : V} :
    ¬ (Gᶜ.Adj x v0 ∧ Gᶜ.Adj x v1 ∧ ¬ Gᶜ.Adj x v2 ∧ ¬ Gᶜ.Adj x v3) := by
  rintro ⟨hx0, hx1, hnx2, hnx3⟩
  exact not_house_compl_of_pathGraphFive hP5
    hn02 (fun h ↦ hnx2 h.symm) hnx3 (fun h ↦ hn13 h.symm)
    hx0.symm h30.symm h01 h23 h12.symm hx1

/-- In a `P_5`-free graph, no vertex attaches in `Gᶜ` to exactly two adjacent vertices of an
induced `C_4`. -/
theorem c4_classify_attach_compl {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    {f : Fin 4 → V}
    (h01 : Gᶜ.Adj (f 0) (f 1)) (h12 : Gᶜ.Adj (f 1) (f 2))
    (h23 : Gᶜ.Adj (f 2) (f 3)) (h30 : Gᶜ.Adj (f 3) (f 0))
    (hn02 : ¬ Gᶜ.Adj (f 0) (f 2)) (hn13 : ¬ Gᶜ.Adj (f 1) (f 3)) (x : V) :
    ¬ (Gᶜ.Adj x (f 0) ∧ Gᶜ.Adj x (f 1) ∧ ¬ Gᶜ.Adj x (f 2) ∧ ¬ Gᶜ.Adj x (f 3)) ∧
    ¬ (Gᶜ.Adj x (f 1) ∧ Gᶜ.Adj x (f 2) ∧ ¬ Gᶜ.Adj x (f 3) ∧ ¬ Gᶜ.Adj x (f 0)) ∧
    ¬ (Gᶜ.Adj x (f 2) ∧ Gᶜ.Adj x (f 3) ∧ ¬ Gᶜ.Adj x (f 0) ∧ ¬ Gᶜ.Adj x (f 1)) ∧
    ¬ (Gᶜ.Adj x (f 3) ∧ Gᶜ.Adj x (f 0) ∧ ¬ Gᶜ.Adj x (f 1) ∧ ¬ Gᶜ.Adj x (f 2)) :=
  ⟨c4_not_two_adj_compl hP5 h01 h12 h23 h30 hn02 hn13,
    c4_not_two_adj_compl hP5 h12 h23 h30 h01 hn13 (fun h ↦ hn02 h.symm),
    c4_not_two_adj_compl hP5 h23 h30 h01 h12 (fun h ↦ hn02 h.symm) (fun h ↦ hn13 h.symm),
    c4_not_two_adj_compl hP5 h30 h01 h12 h23 (fun h ↦ hn13 h.symm) hn02⟩

/-- In a co-prime graph, any nontrivial proper subset admits an exterior separating vertex. -/
theorem exists_sep_compl_of_isPrimeGraph {V : Type*} {G : _root_.SimpleGraph V}
    (hP : Gᶜ.IsPrimeGraph)
    {M : Set V} (hMn : M.Nontrivial) (hMu : M ≠ Set.univ) :
    ∃ x ∉ M, ∃ a ∈ M, ∃ b ∈ M, ¬ (Gᶜ.Adj x a ↔ Gᶜ.Adj x b) := by
  by_contra! hall
  rcases isTrivialModule_iff.mp (hP fun x hx u v hu hv ↦ hall x hx u hu v hv) with hu | hs
  · exact hMu hu
  · exact hMn.not_subsingleton hs

/-- In a co-prime graph, any connected nontrivial proper induced subgraph admits an exterior
vertex splitting an edge. -/
theorem exists_walk_sep_compl_of_isPrimeGraph {V : Type*} {G : _root_.SimpleGraph V}
    (hP : Gᶜ.IsPrimeGraph) {S : Set V}
    (hSn : S.Nontrivial) (hSu : S ≠ Set.univ)
    {Hsub : _root_.SimpleGraph V} (hConn : (Hsub.induce S).Connected) :
    ∃ x ∉ S, ∃ a ∈ S, ∃ b ∈ S, Hsub.Adj a b ∧ Gᶜ.Adj x a ∧ ¬ Gᶜ.Adj x b := by
  obtain ⟨x, hxS, u, huS, v, hvS, hsep⟩ := exists_sep_compl_of_isPrimeGraph hP hSn hSu
  obtain ⟨w⟩ := hConn ⟨u, huS⟩ ⟨v, hvS⟩
  have walk_sep : ∀ {s t : ↥S}, (Hsub.induce S).Walk s t →
      ¬ (Gᶜ.Adj x s.val ↔ Gᶜ.Adj x t.val) →
      ∃ a b : ↥S, (Hsub.induce S).Adj a b ∧ ¬ (Gᶜ.Adj x a.val ↔ Gᶜ.Adj x b.val) := by
    intro s t wk hst
    induction wk with
    | nil => exact (hst Iff.rfl).elim
    | @cons y z _ hyz _rest ih =>
      by_cases hyz_sep : Gᶜ.Adj x y.val ↔ Gᶜ.Adj x z.val
      · exact ih fun h ↦ hst (hyz_sep.trans h)
      · exact ⟨y, z, hyz, hyz_sep⟩
  obtain ⟨a, b, hab, hnot⟩ := walk_sep w hsep
  by_cases ha : Gᶜ.Adj x a.val <;> by_cases hb : Gᶜ.Adj x b.val
  · exact (hnot ⟨fun _ ↦ hb, fun _ ↦ ha⟩).elim
  · exact ⟨x, hxS, a.val, a.property, b.val, b.property, hab, ha, hb⟩
  · exact ⟨x, hxS, b.val, b.property, a.val, a.property, hab.symm, hb, ha⟩
  · exact (hnot ⟨fun h ↦ (ha h).elim, fun h ↦ (hb h).elim⟩).elim

/-- The connected component of `m0` in `Hsub.induce M` induces a connected subgraph. -/
theorem connected_induce_connectedComponentMk {V : Type*} (Hsub : _root_.SimpleGraph V)
    {M : Set V} {m0 : V} (hm0 : m0 ∈ M) :
    let c₀ := (Hsub.induce M).connectedComponentMk ⟨m0, hm0⟩
    let C : Set V := {v : V | ∃ hv : v ∈ M, (Hsub.induce M).connectedComponentMk ⟨v, hv⟩ = c₀}
    (Hsub.induce C).Connected := by
  intro c₀ C
  have : Nonempty ↥C := ⟨⟨m0, hm0, rfl⟩⟩
  refine Connected.mk fun ⟨a, haM, haC⟩ ⟨b, hbM, hbC⟩ ↦ ?_
  obtain ⟨wk⟩ := ConnectedComponent.exact (haC.trans hbC.symm)
  have hlift : ∀ {s t : ↥M} (w : (Hsub.induce M).Walk s t)
      (hs : (Hsub.induce M).connectedComponentMk s = c₀),
      (Hsub.induce C).Reachable ⟨s.val, s.property, hs⟩
        ⟨t.val, t.property, ((ConnectedComponent.eq.mpr w.reachable).symm.trans hs)⟩ := by
    intro s t w hs
    induction w with
    | nil => exact Reachable.refl _
    | @cons p q _ hpq rest ih =>
      have hq : (Hsub.induce M).connectedComponentMk q = c₀ :=
        (ConnectedComponent.eq.mpr hpq.reachable).symm.trans hs
      exact (show (Hsub.induce C).Adj ⟨p.val, p.property, hs⟩ ⟨q.val, q.property, hq⟩ from
          hpq).reachable.trans
        (ih hq)
  exact hlift wk haC

private def symMat {k : ℕ} (m : Fin k → Fin k → Bool) : Fin k → Fin k → Bool :=
  fun i j ↦ if i == j then false else m i j || m j i

private lemma symMat_eq_iff {V : Type*} {G : _root_.SimpleGraph V}
    {k : ℕ} (v : Fin k → V) (m : Fin k → Fin k → Bool)
    (hm : ∀ i j : Fin k, m i j = true → Gᶜ.Adj (v i) (v j))
    (hrev : ∀ i j : Fin k, i ≠ j → Gᶜ.Adj (v i) (v j) → m i j = true ∨ m j i = true) :
    ∀ i j : Fin k, symMat m i j = true ↔ Gᶜ.Adj (v i) (v j) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    simp [symMat]
  · simp only [symMat, beq_iff_eq, hij, ↓reduceIte, Bool.or_eq_true]
    constructor
    · rintro (h | h)
      · exact hm i j h
      · exact (hm j i h).symm
    · exact hrev i j hij

end Obstructions

section Separation

private lemma bool_T_sep_nonedge (yu yv yx : Bool)
    (hy_notT : !((yu == true) && (yv == true) && (yx == false)) = true) :
    hasObs (symMat fun i j : Fin 6 ↦ match i, j with
      | 0, 2 | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 3 => true
      | 5, 0 => yu | 5, 1 => yv | 5, 2 => yx
      | _, _ => false)
      [(false, 3, 4, 5, 0, 2), (true, 0, 1, 5, 4, 3),
       (true, 3, 2, 1, 0, 5), (true, 0, 1, 2, 4, 5)] = true ∨
    (yu = false ∧ yv = false ∧ yx = true) := by
  revert yu yv yx hy_notT; decide

private lemma bool_T_sep_edge (yu yv yx : Bool)
    (hy_notT : !((yu == true) && (yv == true) && (yx == false)) = true) :
    hasObs (symMat fun i j : Fin 6 ↦ match i, j with
      | 0, 2 | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 3, 4 | 5, 3 => true
      | 5, 0 => yu | 5, 1 => yv | 5, 2 => yx
      | _, _ => false)
      [(true, 0, 5, 4, 2, 3), (false, 0, 1, 2, 3, 5),
       (false, 4, 2, 1, 0, 5), (true, 0, 1, 2, 4, 5)] = true ∨
    (yu = false ∧ yv = true ∧ yx = false) ∨
    (yu = true ∧ yv = false ∧ yx = true) := by
  revert yu yv yx hy_notT; decide

private lemma bool_T_Hcomp_w (yu yv yx yw : Bool)
    (hy : (yu == false && yv == true && yx == false) ||
      (yu == true && yv == false && yx == true) = true) :
    hasObs (symMat fun i j : Fin 7 ↦ match i, j with
      | 0, 2 | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 | 3, 4 | 6, 3 => true
      | 6, 0 => yu | 6, 1 => yv | 6, 2 => yx | 6, 5 => yw
      | _, _ => false)
      [(true, 1, 0, 6, 5, 3), (true, 0, 1, 6, 5, 3),
       (true, 0, 6, 4, 5, 3), (true, 0, 1, 6, 4, 5)] = true := by
  revert yu yv yx yw hy; decide

private lemma bool_T_Hccomp_w (yw : Bool) :
    hasObs (symMat fun i j : Fin 7 ↦ match i, j with
      | 0, 2 | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 | 3, 5 | 4, 5 | 6, 3 | 6, 2 => true
      | 6, 5 => yw
      | _, _ => false)
      [(true, 0, 6, 5, 2, 3), (true, 0, 6, 4, 2, 5)] = true := by
  revert yw; decide

private lemma c4_T_sep_nonedge {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    {u v x t1 t2 y : V}
    (huv_ne : u ≠ v) (hx_ne_v : x ≠ v) (ht12_ne : t1 ≠ t2)
    (hyu_ne : y ≠ u) (hyv_ne : y ≠ v) (hyx_ne : y ≠ x)
    (hyt1_ne : y ≠ t1) (hyt2_ne : y ≠ t2)
    (hnuv : ¬ Gᶜ.Adj u v) (hxnu : Gᶜ.Adj x u) (hxnv : ¬ Gᶜ.Adj x v)
    (ht1u : Gᶜ.Adj t1 u) (ht1v : Gᶜ.Adj t1 v) (hnt1x : ¬ Gᶜ.Adj t1 x)
    (ht2u : Gᶜ.Adj t2 u) (ht2v : Gᶜ.Adj t2 v) (hnt2x : ¬ Gᶜ.Adj t2 x)
    (hnt12 : ¬ Gᶜ.Adj t1 t2) (hyt1 : Gᶜ.Adj y t1) (hnyt2 : ¬ Gᶜ.Adj y t2)
    (hy_notT : ¬ (Gᶜ.Adj y u ∧ Gᶜ.Adj y v ∧ ¬ Gᶜ.Adj y x)) :
    ¬ Gᶜ.Adj y u ∧ ¬ Gᶜ.Adj y v ∧ Gᶜ.Adj y x := by
  classical
  have ht1_ne_u : t1 ≠ u := (Gᶜ.ne_of_adj ht1u)
  have ht1_ne_v : t1 ≠ v := (Gᶜ.ne_of_adj ht1v)
  have ht1_ne_x : t1 ≠ x := fun h ↦ hxnv (h ▸ ht1v)
  have ht2_ne_u : t2 ≠ u := (Gᶜ.ne_of_adj ht2u)
  have ht2_ne_v : t2 ≠ v := (Gᶜ.ne_of_adj ht2v)
  have ht2_ne_x : t2 ≠ x := fun h ↦ hxnv (h ▸ ht2v)
  let v6 : Fin 6 → V := ![u, v, x, t1, t2, y]
  have hv6_inj : Function.Injective v6 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | dsimp [v6] at hij
        first
          | exact absurd hij huv_ne | exact absurd hij huv_ne.symm
          | exact absurd hij (Gᶜ.ne_of_adj hxnu).symm | exact absurd hij (Gᶜ.ne_of_adj hxnu)
          | exact absurd hij hx_ne_v.symm | exact absurd hij hx_ne_v
          | exact absurd hij ht1_ne_u.symm | exact absurd hij ht1_ne_u
          | exact absurd hij ht1_ne_v.symm | exact absurd hij ht1_ne_v
          | exact absurd hij ht1_ne_x.symm | exact absurd hij ht1_ne_x
          | exact absurd hij ht2_ne_u.symm | exact absurd hij ht2_ne_u
          | exact absurd hij ht2_ne_v.symm | exact absurd hij ht2_ne_v
          | exact absurd hij ht2_ne_x.symm | exact absurd hij ht2_ne_x
          | exact absurd hij ht12_ne | exact absurd hij ht12_ne.symm
          | exact absurd hij hyu_ne.symm | exact absurd hij hyu_ne
          | exact absurd hij hyv_ne.symm | exact absurd hij hyv_ne
          | exact absurd hij hyx_ne.symm | exact absurd hij hyx_ne
          | exact absurd hij hyt1_ne.symm | exact absurd hij hyt1_ne
          | exact absurd hij hyt2_ne.symm | exact absurd hij hyt2_ne
  let yu := decide (Gᶜ.Adj y u)
  let yv := decide (Gᶜ.Adj y v)
  let yx := decide (Gᶜ.Adj y x)
  have hy_notT' : !((yu == true) && (yv == true) && (yx == false)) = true := by
    by_cases h0 : Gᶜ.Adj y u <;> by_cases h1 : Gᶜ.Adj y v <;> by_cases h2 : Gᶜ.Adj y x
    · simp [yu, yv, yx, h0, h1, h2]
    · exact (hy_notT ⟨h0, h1, h2⟩).elim
    all_goals simp [yu, yv, yx, h0, h1, h2]
  let m6 : Fin 6 → Fin 6 → Bool := fun a b ↦ match a, b with
    | 0, 2 | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 3 => true
    | 5, 0 => yu | 5, 1 => yv | 5, 2 => yx
    | _, _ => false
  have hmat : ∀ i j : Fin 6, symMat m6 i j = true ↔ Gᶜ.Adj (v6 i) (v6 j) := by
    refine symMat_eq_iff v6 m6 (fun i j h ↦ ?_) (fun i j hij hadj ↦ ?_)
    · fin_cases i <;> fin_cases j <;> dsimp only [m6] at h
      all_goals first
        | exact False.elim (Bool.false_ne_true h)
        | exact hxnu.symm | exact ht1u | exact ht1v | exact ht2u | exact ht2v | exact hyt1
        | exact of_decide_eq_true h
    · by_cases h1 : m6 i j = true
      · exact Or.inl h1
      · by_cases h2 : m6 j i = true
        · exact Or.inr h2
        · exfalso
          fin_cases i <;> fin_cases j <;> dsimp only [m6] at h1 h2 <;>
            dsimp only [v6] at hadj hij
          all_goals first
            | exact absurd rfl hij | exact h1 rfl | exact h2 rfl
            | exact hnuv hadj | exact hnuv hadj.symm
            | exact hxnv hadj | exact hxnv hadj.symm
            | exact hnt1x hadj | exact hnt1x hadj.symm
            | exact hnt2x hadj | exact hnt2x hadj.symm
            | exact hnt12 hadj | exact hnt12 hadj.symm
            | exact hnyt2 hadj | exact hnyt2 hadj.symm
            | exact h1 (decide_eq_true hadj)
            | exact h2 (decide_eq_true hadj.symm)
  rcases bool_T_sep_nonedge yu yv yx hy_notT' with hobs | ⟨hyu, hyv, hyx⟩
  · exact (false_of_hasObs hP5 hKite v6 hv6_inj _ hmat _ hobs).elim
  · exact ⟨of_decide_eq_false hyu, of_decide_eq_false hyv, of_decide_eq_true hyx⟩

private lemma c4_T_sep_edge {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    {u v x t1 t2 y : V}
    (huv_ne : u ≠ v) (hx_ne_v : x ≠ v)
    (hyu_ne : y ≠ u) (hyv_ne : y ≠ v) (hyx_ne : y ≠ x)
    (hyt1_ne : y ≠ t1) (hyt2_ne : y ≠ t2)
    (hnuv : ¬ Gᶜ.Adj u v) (hxnu : Gᶜ.Adj x u) (hxnv : ¬ Gᶜ.Adj x v)
    (ht1u : Gᶜ.Adj t1 u) (ht1v : Gᶜ.Adj t1 v) (hnt1x : ¬ Gᶜ.Adj t1 x)
    (ht2u : Gᶜ.Adj t2 u) (ht2v : Gᶜ.Adj t2 v) (hnt2x : ¬ Gᶜ.Adj t2 x)
    (ht12 : Gᶜ.Adj t1 t2) (hyt1 : Gᶜ.Adj y t1) (hnyt2 : ¬ Gᶜ.Adj y t2)
    (hy_notT : ¬ (Gᶜ.Adj y u ∧ Gᶜ.Adj y v ∧ ¬ Gᶜ.Adj y x)) :
    (¬ Gᶜ.Adj y u ∧ Gᶜ.Adj y v ∧ ¬ Gᶜ.Adj y x) ∨
    (Gᶜ.Adj y u ∧ ¬ Gᶜ.Adj y v ∧ Gᶜ.Adj y x) := by
  classical
  have ht1_ne_u : t1 ≠ u := (Gᶜ.ne_of_adj ht1u)
  have ht1_ne_v : t1 ≠ v := (Gᶜ.ne_of_adj ht1v)
  have ht1_ne_x : t1 ≠ x := fun h ↦ hxnv (h ▸ ht1v)
  have ht2_ne_u : t2 ≠ u := (Gᶜ.ne_of_adj ht2u)
  have ht2_ne_v : t2 ≠ v := (Gᶜ.ne_of_adj ht2v)
  have ht2_ne_x : t2 ≠ x := fun h ↦ hxnv (h ▸ ht2v)
  let v6 : Fin 6 → V := ![u, v, x, t1, t2, y]
  have hv6_inj : Function.Injective v6 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | dsimp [v6] at hij
        first
          | exact absurd hij huv_ne | exact absurd hij huv_ne.symm
          | exact absurd hij (Gᶜ.ne_of_adj hxnu).symm | exact absurd hij (Gᶜ.ne_of_adj hxnu)
          | exact absurd hij hx_ne_v.symm | exact absurd hij hx_ne_v
          | exact absurd hij ht1_ne_u.symm | exact absurd hij ht1_ne_u
          | exact absurd hij ht1_ne_v.symm | exact absurd hij ht1_ne_v
          | exact absurd hij ht1_ne_x.symm | exact absurd hij ht1_ne_x
          | exact absurd hij ht2_ne_u.symm | exact absurd hij ht2_ne_u
          | exact absurd hij ht2_ne_v.symm | exact absurd hij ht2_ne_v
          | exact absurd hij ht2_ne_x.symm | exact absurd hij ht2_ne_x
          | exact absurd hij (Gᶜ.ne_of_adj ht12) | exact absurd hij (Gᶜ.ne_of_adj ht12).symm
          | exact absurd hij hyu_ne.symm | exact absurd hij hyu_ne
          | exact absurd hij hyv_ne.symm | exact absurd hij hyv_ne
          | exact absurd hij hyx_ne.symm | exact absurd hij hyx_ne
          | exact absurd hij hyt1_ne.symm | exact absurd hij hyt1_ne
          | exact absurd hij hyt2_ne.symm | exact absurd hij hyt2_ne
  let yu := decide (Gᶜ.Adj y u)
  let yv := decide (Gᶜ.Adj y v)
  let yx := decide (Gᶜ.Adj y x)
  have hy_notT' : !((yu == true) && (yv == true) && (yx == false)) = true := by
    by_cases h0 : Gᶜ.Adj y u <;> by_cases h1 : Gᶜ.Adj y v <;> by_cases h2 : Gᶜ.Adj y x
    · simp [yu, yv, yx, h0, h1, h2]
    · exact (hy_notT ⟨h0, h1, h2⟩).elim
    all_goals simp [yu, yv, yx, h0, h1, h2]
  let m6 : Fin 6 → Fin 6 → Bool := fun a b ↦ match a, b with
    | 0, 2 | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 3, 4 | 5, 3 => true
    | 5, 0 => yu | 5, 1 => yv | 5, 2 => yx
    | _, _ => false
  have hmat : ∀ i j : Fin 6, symMat m6 i j = true ↔ Gᶜ.Adj (v6 i) (v6 j) := by
    refine symMat_eq_iff v6 m6 (fun i j h ↦ ?_) (fun i j hij hadj ↦ ?_)
    · fin_cases i <;> fin_cases j <;> dsimp only [m6] at h
      all_goals first
        | exact False.elim (Bool.false_ne_true h)
        | exact hxnu.symm | exact ht1u | exact ht1v | exact ht2u
        | exact ht2v | exact ht12 | exact hyt1
        | exact of_decide_eq_true h
    · by_cases h1 : m6 i j = true
      · exact Or.inl h1
      · by_cases h2 : m6 j i = true
        · exact Or.inr h2
        · exfalso
          fin_cases i <;> fin_cases j <;> dsimp only [m6] at h1 h2 <;>
            dsimp only [v6] at hadj hij
          all_goals first
            | exact absurd rfl hij | exact h1 rfl | exact h2 rfl
            | exact hnuv hadj | exact hnuv hadj.symm
            | exact hxnv hadj | exact hxnv hadj.symm
            | exact hnt1x hadj | exact hnt1x hadj.symm
            | exact hnt2x hadj | exact hnt2x hadj.symm
            | exact hnyt2 hadj | exact hnyt2 hadj.symm
            | exact h1 (decide_eq_true hadj)
            | exact h2 (decide_eq_true hadj.symm)
  rcases bool_T_sep_edge yu yv yx hy_notT' with hobs | ⟨hyu, hyv, hyx⟩ | ⟨hyu, hyv, hyx⟩
  · exact (false_of_hasObs hP5 hKite v6 hv6_inj _ hmat _ hobs).elim
  · exact Or.inl ⟨of_decide_eq_false hyu, of_decide_eq_true hyv, of_decide_eq_false hyx⟩
  · exact Or.inr ⟨of_decide_eq_true hyu, of_decide_eq_false hyv, of_decide_eq_true hyx⟩

/-- In a co-prime `(P_5, kite)`-free graph complement, a homogeneous `C_4`-attachment set cannot
contain both an edge and a non-edge across an asymmetric vertex. -/
theorem c4_no_T_edge_and_nonedge_compl {V : Type*} {G : _root_.SimpleGraph V}
    (hP5 : G.IsInducedSubgraphFree (pathGraph 5))
    (hKite : G.IsInducedSubgraphFree kiteGraphP4)
    (hP : Gᶜ.IsPrimeGraph)
    {u v x p1 p2 q1 q2 : V}
    (huv_ne : u ≠ v) (hnuv : ¬ Gᶜ.Adj u v) (hxu : Gᶜ.Adj x u) (hxnv : ¬ Gᶜ.Adj x v)
    (hp1 : Gᶜ.Adj p1 u ∧ Gᶜ.Adj p1 v ∧ ¬ Gᶜ.Adj p1 x)
    (hp2 : Gᶜ.Adj p2 u ∧ Gᶜ.Adj p2 v ∧ ¬ Gᶜ.Adj p2 x) (hp12 : Gᶜ.Adj p1 p2)
    (hq1 : Gᶜ.Adj q1 u ∧ Gᶜ.Adj q1 v ∧ ¬ Gᶜ.Adj q1 x)
    (hq2 : Gᶜ.Adj q2 u ∧ Gᶜ.Adj q2 v ∧ ¬ Gᶜ.Adj q2 x)
    (hq12_ne : q1 ≠ q2) (hnq12 : ¬ Gᶜ.Adj q1 q2) : False := by
  classical
  let T : Set V := {t : V | Gᶜ.Adj t u ∧ Gᶜ.Adj t v ∧ ¬ Gᶜ.Adj t x}
  have hp1T : p1 ∈ T := hp1
  have hp2T : p2 ∈ T := hp2
  have hq1T : q1 ∈ T := hq1
  have hq2T : q2 ∈ T := hq2
  have : Nonempty ↥T := ⟨⟨p1, hp1T⟩⟩
  have hx_ne_v : x ≠ v := fun h ↦ hnuv (h ▸ hxu.symm)
  have hT_uvx : ∀ t ∈ T, t ≠ u ∧ t ≠ v ∧ t ≠ x := fun t ht ↦
    ⟨Gᶜ.ne_of_adj ht.1, Gᶜ.ne_of_adj ht.2.1, fun h ↦ hxnv (h ▸ ht.2.1)⟩
  have hTu : T ≠ Set.univ := fun hu ↦ (hT_uvx u (hu ▸ Set.mem_univ u)).1 rfl
  have hT_Hconn : (Gᶜ.induce T).Connected := by
    by_contra hnc
    let d1 : (Gᶜ.induce T).ConnectedComponent := (Gᶜ.induce T).connectedComponentMk ⟨p1, hp1T⟩
    let C1 : Set V := {t : V | ∃ ht : t ∈ T, (Gᶜ.induce T).connectedComponentMk ⟨t, ht⟩ = d1}
    have hp1C1 : p1 ∈ C1 := ⟨hp1T, rfl⟩
    have hp2C1 : p2 ∈ C1 := ⟨hp2T, ConnectedComponent.eq.mpr
      (SimpleGraph.Adj.reachable (show (Gᶜ.induce T).Adj ⟨p2, hp2T⟩ ⟨p1, hp1T⟩ from hp12.symm))⟩
    have hC1_sub_T : C1 ⊆ T := fun _ h ↦ h.1
    have hC1n : C1.Nontrivial := ⟨p1, hp1C1, p2, hp2C1, Gᶜ.ne_of_adj hp12⟩
    have hC1u : C1 ≠ Set.univ := fun hu ↦ hTu (Set.eq_univ_iff_forall.mpr fun a ↦
      hC1_sub_T (hu ▸ Set.mem_univ a))
    have hC1_conn : (Gᶜ.induce C1).Connected := connected_induce_connectedComponentMk Gᶜ hp1T
    obtain ⟨w, hwT, hwC1⟩ : ∃ w ∈ T, w ∉ C1 := by
      by_contra! hall
      exact hnc (Connected.mk fun a b ↦ by
        have ha : a.val ∈ C1 := hall a.val a.property
        have hb : b.val ∈ C1 := hall b.val b.property
        exact ConnectedComponent.exact (ha.2.trans hb.2.symm))
    obtain ⟨y, hyC1, a, haC1, b, hbC1, hab, hya, hnyb⟩ :=
      exists_walk_sep_compl_of_isPrimeGraph hP hC1n hC1u hC1_conn
    have haT := hC1_sub_T haC1
    have hbT := hC1_sub_T hbC1
    have hnw_a : ¬ Gᶜ.Adj w a := fun hwa ↦ hwC1 ⟨hwT,
      (ConnectedComponent.eq.mpr (show (Gᶜ.induce T).Adj ⟨w, hwT⟩ ⟨a,
        haT⟩ from hwa).reachable).trans
        haC1.2⟩
    have hnw_b : ¬ Gᶜ.Adj w b := fun hwb ↦ hwC1 ⟨hwT,
      (ConnectedComponent.eq.mpr (show (Gᶜ.induce T).Adj ⟨w, hwT⟩ ⟨b,
        hbT⟩ from hwb).reachable).trans
        hbC1.2⟩
    have hy_notT : y ∉ T := fun hyT ↦ hyC1 ⟨hyT,
      (ConnectedComponent.eq.mpr (show (Gᶜ.induce T).Adj ⟨y, hyT⟩ ⟨a,
        haT⟩ from hya).reachable).trans
        haC1.2⟩
    have hya_ne := Gᶜ.ne_of_adj hya
    have hyb_ne : y ≠ b := fun h ↦ hyC1 (h ▸ hbC1)
    have hwa_ne : w ≠ a := fun h ↦ hwC1 (h ▸ haC1)
    have hwb_ne : w ≠ b := fun h ↦ hwC1 (h ▸ hbC1)
    have hyw_ne : y ≠ w := fun h ↦ hnw_a (h ▸ hya)
    have ht_uvx_a := hT_uvx a haT
    have ht_uvx_b := hT_uvx b hbT
    have ht_uvx_w := hT_uvx w hwT
    have hyu_ne : y ≠ u := fun h ↦ hnyb (h ▸ hbT.1.symm)
    have hyv_ne : y ≠ v := fun h ↦ hnyb (h ▸ hbT.2.1.symm)
    have hyx_ne : y ≠ x := fun h ↦ haT.2.2 (h ▸ hya.symm)
    have hsep := c4_T_sep_edge hP5 hKite huv_ne hx_ne_v hyu_ne hyv_ne hyx_ne
      hya_ne hyb_ne hnuv hxu hxnv haT.1 haT.2.1 haT.2.2 hbT.1 hbT.2.1 hbT.2.2
      hab hya hnyb hy_notT
    let v7 : Fin 7 → V := ![u, v, x, a, b, w, y]
    have hv7_inj : Function.Injective v7 := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | dsimp [v7] at hij
          first
        | exact absurd hij huv_ne | exact absurd hij huv_ne.symm
        | exact absurd hij (Gᶜ.ne_of_adj hxu).symm | exact absurd hij (Gᶜ.ne_of_adj hxu)
        | exact absurd hij hx_ne_v.symm | exact absurd hij hx_ne_v
        | exact absurd hij ht_uvx_a.1.symm | exact absurd hij ht_uvx_a.1
        | exact absurd hij ht_uvx_a.2.1.symm | exact absurd hij ht_uvx_a.2.1
        | exact absurd hij ht_uvx_a.2.2.symm | exact absurd hij ht_uvx_a.2.2
        | exact absurd hij ht_uvx_b.1.symm | exact absurd hij ht_uvx_b.1
        | exact absurd hij ht_uvx_b.2.1.symm | exact absurd hij ht_uvx_b.2.1
        | exact absurd hij ht_uvx_b.2.2.symm | exact absurd hij ht_uvx_b.2.2
        | exact absurd hij ht_uvx_w.1.symm | exact absurd hij ht_uvx_w.1
        | exact absurd hij ht_uvx_w.2.1.symm | exact absurd hij ht_uvx_w.2.1
        | exact absurd hij ht_uvx_w.2.2.symm | exact absurd hij ht_uvx_w.2.2
        | exact absurd hij (Gᶜ.ne_of_adj hab) | exact absurd hij (Gᶜ.ne_of_adj hab).symm
        | exact absurd hij hwa_ne.symm | exact absurd hij hwa_ne
        | exact absurd hij hwb_ne.symm | exact absurd hij hwb_ne
        | exact absurd hij hyu_ne.symm | exact absurd hij hyu_ne
        | exact absurd hij hyv_ne.symm | exact absurd hij hyv_ne
        | exact absurd hij hyx_ne.symm | exact absurd hij hyx_ne
        | exact absurd hij hya_ne.symm | exact absurd hij hya_ne
        | exact absurd hij hyb_ne.symm | exact absurd hij hyb_ne
        | exact absurd hij hyw_ne.symm | exact absurd hij hyw_ne
    let yu := decide (Gᶜ.Adj y u)
    let yv := decide (Gᶜ.Adj y v)
    let yx := decide (Gᶜ.Adj y x)
    let yw := decide (Gᶜ.Adj y w)
    have hy_bool : (yu == false && yv == true && yx == false) ||
        (yu == true && yv == false && yx == true) = true := by
      rcases hsep with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp [yu, yv, yx, h0, h1, h2]
    let m7 : Fin 7 → Fin 7 → Bool := fun i j ↦ match i, j with
      | 0, 2 | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 | 3, 4 | 6, 3 => true
      | 6, 0 => yu | 6, 1 => yv | 6, 2 => yx | 6, 5 => yw
      | _, _ => false
    have hmat : ∀ i j : Fin 7, symMat m7 i j = true ↔ Gᶜ.Adj (v7 i) (v7 j) := by
      refine symMat_eq_iff v7 m7 (fun i j h ↦ ?_) (fun i j hij hadj ↦ ?_)
      · fin_cases i <;> fin_cases j <;> dsimp only [m7] at h
        all_goals first
          | exact False.elim (Bool.false_ne_true h)
          | exact hxu.symm | exact haT.1 | exact haT.2.1 | exact hbT.1 | exact hbT.2.1
          | exact hwT.1 | exact hwT.2.1 | exact hab | exact hya
          | exact of_decide_eq_true h
      · by_cases h1 : m7 i j = true
        · exact Or.inl h1
        · by_cases h2 : m7 j i = true
          · exact Or.inr h2
          · exfalso
            fin_cases i <;> fin_cases j <;> dsimp only [m7] at h1 h2 <;>
              dsimp only [v7] at hadj hij
            all_goals first
              | exact absurd rfl hij | exact h1 rfl | exact h2 rfl
              | exact hnuv hadj | exact hnuv hadj.symm
              | exact hxnv hadj | exact hxnv hadj.symm
              | exact haT.2.2 hadj | exact haT.2.2 hadj.symm
              | exact hbT.2.2 hadj | exact hbT.2.2 hadj.symm
              | exact hwT.2.2 hadj | exact hwT.2.2 hadj.symm
              | exact hnw_a hadj | exact hnw_a hadj.symm
              | exact hnw_b hadj | exact hnw_b hadj.symm
              | exact hnyb hadj | exact hnyb hadj.symm
              | exact h1 (decide_eq_true hadj)
              | exact h2 (decide_eq_true hadj.symm)
    exact false_of_hasObs hP5 hKite v7 hv7_inj _ hmat _ (bool_T_Hcomp_w yu yv yx yw hy_bool)
  have hT_Hcconn : (Gᶜᶜ.induce T).Connected := by
    by_contra hnc
    let d0 : (Gᶜᶜ.induce T).ConnectedComponent := (Gᶜᶜ.induce T).connectedComponentMk ⟨q1, hq1T⟩
    let C0 : Set V := {t : V | ∃ ht : t ∈ T, (Gᶜᶜ.induce T).connectedComponentMk ⟨t, ht⟩ = d0}
    have hq1C0 : q1 ∈ C0 := ⟨hq1T, rfl⟩
    have hq2C0 : q2 ∈ C0 := ⟨hq2T, ConnectedComponent.eq.mpr
      (SimpleGraph.Adj.reachable (show (Gᶜᶜ.induce T).Adj ⟨q2, hq2T⟩ ⟨q1, hq1T⟩ from
        ⟨hq12_ne.symm, fun h ↦ hnq12 h.symm⟩))⟩
    have hC0_sub_T : C0 ⊆ T := fun _ h ↦ h.1
    have hC0n : C0.Nontrivial := ⟨q1, hq1C0, q2, hq2C0, hq12_ne⟩
    have hC0u : C0 ≠ Set.univ := fun hu ↦ hTu (Set.eq_univ_iff_forall.mpr fun a ↦
      hC0_sub_T (hu ▸ Set.mem_univ a))
    have hC0_conn : (Gᶜᶜ.induce C0).Connected := connected_induce_connectedComponentMk Gᶜᶜ hq1T
    obtain ⟨w, hwT, hwC0⟩ : ∃ w ∈ T, w ∉ C0 := by
      by_contra! hall
      exact hnc (Connected.mk fun a b ↦ by
        have ha : a.val ∈ C0 := hall a.val a.property
        have hb : b.val ∈ C0 := hall b.val b.property
        exact ConnectedComponent.exact (ha.2.trans hb.2.symm))
    obtain ⟨y, hyC0, a, haC0, b, hbC0, hab, hya, hnyb⟩ :=
      exists_walk_sep_compl_of_isPrimeGraph hP hC0n hC0u hC0_conn
    have haT := hC0_sub_T haC0
    have hbT := hC0_sub_T hbC0
    have hna_b : ¬ Gᶜ.Adj a b := hab.2
    have hwa_ne : w ≠ a := fun h ↦ hwC0 (h ▸ haC0)
    have hwb_ne : w ≠ b := fun h ↦ hwC0 (h ▸ hbC0)
    have hwa : Gᶜ.Adj w a := by
      by_contra hnw
      exact hwC0 ⟨hwT, (ConnectedComponent.eq.mpr
        (show (Gᶜᶜ.induce T).Adj ⟨w, hwT⟩ ⟨a, haT⟩ from ⟨hwa_ne, hnw⟩).reachable).trans haC0.2⟩
    have hwb : Gᶜ.Adj w b := by
      by_contra hnw
      exact hwC0 ⟨hwT, (ConnectedComponent.eq.mpr
        (show (Gᶜᶜ.induce T).Adj ⟨w, hwT⟩ ⟨b, hbT⟩ from ⟨hwb_ne, hnw⟩).reachable).trans hbC0.2⟩
    have hy_notT : y ∉ T := fun hyT ↦ hyC0 ⟨hyT, by
      exact absurd (Classical.byContradiction fun hna : ¬ Gᶜ.Adj y b ↦ by
        have hyb : (Gᶜᶜ.induce T).Adj ⟨y, hyT⟩ ⟨b, hbT⟩ :=
          ⟨fun h ↦ hyC0 ((by simpa using h : y = b) ▸ hbC0), hna⟩
        exact hyC0 ⟨hyT, (ConnectedComponent.eq.mpr hyb.reachable).trans hbC0.2⟩) hnyb⟩
    have hya_ne := Gᶜ.ne_of_adj hya
    have hyb_ne : y ≠ b := fun h ↦ hyC0 (h ▸ hbC0)
    have hyu_ne : y ≠ u := fun h ↦ hnyb (h ▸ hbT.1.symm)
    have hyv_ne : y ≠ v := fun h ↦ hnyb (h ▸ hbT.2.1.symm)
    have hyx_ne : y ≠ x := fun h ↦ haT.2.2 (h ▸ hya.symm)
    have hsep := c4_T_sep_nonedge hP5 hKite huv_ne hx_ne_v hab.1 hyu_ne hyv_ne hyx_ne
      hya_ne hyb_ne hnuv hxu hxnv haT.1 haT.2.1 haT.2.2 hbT.1 hbT.2.1 hbT.2.2
      hna_b hya hnyb hy_notT
    have hyw_ne : y ≠ w := fun h ↦ hsep.2.1 (h ▸ hwT.2.1)
    have ht_uvx_a := hT_uvx a haT
    have ht_uvx_b := hT_uvx b hbT
    have ht_uvx_w := hT_uvx w hwT
    let v7 : Fin 7 → V := ![u, v, x, a, b, w, y]
    have hv7_inj : Function.Injective v7 := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | dsimp [v7] at hij
          first
        | exact absurd hij huv_ne | exact absurd hij huv_ne.symm
        | exact absurd hij (Gᶜ.ne_of_adj hxu).symm | exact absurd hij (Gᶜ.ne_of_adj hxu)
        | exact absurd hij hx_ne_v.symm | exact absurd hij hx_ne_v
        | exact absurd hij ht_uvx_a.1.symm | exact absurd hij ht_uvx_a.1
        | exact absurd hij ht_uvx_a.2.1.symm | exact absurd hij ht_uvx_a.2.1
        | exact absurd hij ht_uvx_a.2.2.symm | exact absurd hij ht_uvx_a.2.2
        | exact absurd hij ht_uvx_b.1.symm | exact absurd hij ht_uvx_b.1
        | exact absurd hij ht_uvx_b.2.1.symm | exact absurd hij ht_uvx_b.2.1
        | exact absurd hij ht_uvx_b.2.2.symm | exact absurd hij ht_uvx_b.2.2
        | exact absurd hij ht_uvx_w.1.symm | exact absurd hij ht_uvx_w.1
        | exact absurd hij ht_uvx_w.2.1.symm | exact absurd hij ht_uvx_w.2.1
        | exact absurd hij ht_uvx_w.2.2.symm | exact absurd hij ht_uvx_w.2.2
        | exact absurd hij hab.1 | exact absurd hij hab.1.symm
        | exact absurd hij hwa_ne.symm | exact absurd hij hwa_ne
        | exact absurd hij hwb_ne.symm | exact absurd hij hwb_ne
        | exact absurd hij hyu_ne.symm | exact absurd hij hyu_ne
        | exact absurd hij hyv_ne.symm | exact absurd hij hyv_ne
        | exact absurd hij hyx_ne.symm | exact absurd hij hyx_ne
        | exact absurd hij hya_ne.symm | exact absurd hij hya_ne
        | exact absurd hij hyb_ne.symm | exact absurd hij hyb_ne
        | exact absurd hij hyw_ne.symm | exact absurd hij hyw_ne
    let yw := decide (Gᶜ.Adj y w)
    let m7 : Fin 7 → Fin 7 → Bool := fun i j ↦ match i, j with
      | 0, 2 | 3, 0 | 3, 1 | 4, 0 | 4, 1 | 5, 0 | 5, 1 | 3, 5 | 4, 5 | 6, 3 | 6, 2 => true
      | 6, 5 => yw
      | _, _ => false
    have hmat : ∀ i j : Fin 7, symMat m7 i j = true ↔ Gᶜ.Adj (v7 i) (v7 j) := by
      refine symMat_eq_iff v7 m7 (fun i j h ↦ ?_) (fun i j hij hadj ↦ ?_)
      · fin_cases i <;> fin_cases j <;> dsimp only [m7] at h
        all_goals first
          | exact False.elim (Bool.false_ne_true h)
          | exact hxu.symm | exact haT.1 | exact haT.2.1 | exact hbT.1 | exact hbT.2.1
          | exact hwT.1 | exact hwT.2.1 | exact hwa.symm | exact hwb.symm
          | exact hya | exact hsep.2.2
          | exact of_decide_eq_true h
      · by_cases h1 : m7 i j = true
        · exact Or.inl h1
        · by_cases h2 : m7 j i = true
          · exact Or.inr h2
          · exfalso
            fin_cases i <;> fin_cases j <;> dsimp only [m7] at h1 h2 <;>
              dsimp only [v7] at hadj hij
            all_goals first
              | exact absurd rfl hij | exact h1 rfl | exact h2 rfl
              | exact hnuv hadj | exact hnuv hadj.symm
              | exact hxnv hadj | exact hxnv hadj.symm
              | exact haT.2.2 hadj | exact haT.2.2 hadj.symm
              | exact hbT.2.2 hadj | exact hbT.2.2 hadj.symm
              | exact hwT.2.2 hadj | exact hwT.2.2 hadj.symm
              | exact hna_b hadj | exact hna_b hadj.symm
              | exact hsep.1 hadj | exact hsep.1 hadj.symm
              | exact hsep.2.1 hadj | exact hsep.2.1 hadj.symm
              | exact hnyb hadj | exact hnyb hadj.symm
              | exact h1 (decide_eq_true hadj) | exact h2 (decide_eq_true hadj.symm)
    exact false_of_hasObs hP5 hKite v7 hv7_inj _ hmat _ (bool_T_Hccomp_w yw)
  have hTn : T.Nontrivial := ⟨q1, hq1T, q2, hq2T, hq12_ne⟩
  obtain ⟨y₂, hy₂T, a₂, ha₂T, b₂, hb₂T, ha₂b₂, hy₂a₂, hny₂b₂⟩ :=
    exists_walk_sep_compl_of_isPrimeGraph hP hTn hTu hT_Hcconn
  have hy₂u_ne : y₂ ≠ u := fun h ↦ hny₂b₂ (h ▸ hb₂T.1.symm)
  have hy₂v_ne : y₂ ≠ v := fun h ↦ hny₂b₂ (h ▸ hb₂T.2.1.symm)
  have hy₂x_ne : y₂ ≠ x := fun h ↦ ha₂T.2.2 (h ▸ hy₂a₂.symm)
  have hy₂b_ne : y₂ ≠ b₂ := fun h ↦ hy₂T (h ▸ hb₂T)
  have hy2_uvx := c4_T_sep_nonedge hP5 hKite huv_ne hx_ne_v ha₂b₂.1
    hy₂u_ne hy₂v_ne hy₂x_ne
    (Gᶜ.ne_of_adj hy₂a₂) hy₂b_ne
    hnuv hxu hxnv ha₂T.1 ha₂T.2.1 ha₂T.2.2 hb₂T.1 hb₂T.2.1 hb₂T.2.2 ha₂b₂.2 hy₂a₂ hny₂b₂ hy₂T
  obtain ⟨wk⟩ := hT_Hconn ⟨a₂, ha₂T⟩ ⟨b₂, hb₂T⟩
  have walk_sep_T : ∀ {s t : ↥T}, (Gᶜ.induce T).Walk s t →
      Gᶜ.Adj y₂ s.val → ¬ Gᶜ.Adj y₂ t.val →
      ∃ q p : ↥T, (Gᶜ.induce T).Adj q p ∧ Gᶜ.Adj y₂ q.val ∧ ¬ Gᶜ.Adj y₂ p.val := by
    intro s t w hs ht
    induction w with
    | nil => exact (ht hs).elim
    | @cons c d _ hcd _rest ih =>
      by_cases hd : Gᶜ.Adj y₂ d.val
      · exact ih hd ht
      · exact ⟨c, d, hcd, hs, hd⟩
  obtain ⟨q, p, hqp, hyq, hnyp⟩ := walk_sep_T wk hy₂a₂ hny₂b₂
  exact not_house_compl_of_pathGraphFive hP5
    (fun h ↦ hy2_uvx.1 h.symm)
    hnyp
    p.property.2.2
    (fun h ↦ q.property.2.2 h.symm)
    p.property.1.symm
    hxu.symm
    q.property.1.symm
    hy2_uvx.2.2
    hyq
    hqp.symm

end Separation

end PaperLib.SimpleGraph
