/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import PaperLib.Combinatorics.StructuralDecomposition.CliqueWidth

/-!
# Quasi-Threshold Graphs and Bounded Linear Clique-Width Classes

This module develops quasi-threshold (trivially perfect) graphs and bounded linear clique-width
classes on `SimpleGraph`:

1. **Quasi-threshold (trivially perfect) and co-quasi-threshold graphs**:
   - `SimpleGraph.IsQuasiThreshold`: constructive inductive predicate in `Type u` generated from
     graphs on subsingleton vertex types by disjoint union `G ⊕g H`, join with a single vertex
     (`PUnit ⊕ V` / `Unit ⊕ V`), and graph isomorphism.
   - `SimpleGraph.IsCoQuasiThreshold`: complement of a quasi-threshold graph `Gᶜ.IsQuasiThreshold`.
   - `SimpleGraph.isQuasiThreshold_iff_isCograph_and_free_cycleGraph4`: Wolk's characterization of
     finite quasi-threshold graphs as `{P_4, C_4}`-free simple graphs.
   - Closure under induced embeddings (`SimpleGraph.Embedding.isQuasiThreshold`), induced
     subgraphs (`SimpleGraph.IsQuasiThreshold.induce`), and complements
     (`SimpleGraph.isCoQuasiThreshold_compl`).
2. **Bounded linear clique-width for graph classes**:
   - `SimpleGraph.HasBoundedLinearCliqueWidth`: uniform upper bound `B : ℕ` on
     `G.HasLinearCliqueWidth B` across finite graphs in `X : SimpleGraph.GraphClass`.
   - `SimpleGraph.linearCliqueWidth_le_two_of_isCompleteMultipartite` and
     `SimpleGraph.linearCliqueWidth_le_two_of_isInducedSubgraphFree_compl_pathGraph3`: every finite
     `(pathGraph 3)ᶜ`-free (`K_1 ⊕ K_2`-free) graph is complete multipartite and has linear
     clique-width at most `2`.
   - `SimpleGraph.linearCliqueWidth_le_three_of_isInducedSubgraphFree_pathGraph3`: every finite
     `pathGraph 3`-free (`P_3`-free) graph has linear clique-width at most `3`.

## Main definitions

* `SimpleGraph.IsQuasiThreshold`: inductive characterization of quasi-threshold graphs.
* `SimpleGraph.IsCoQuasiThreshold`: co-quasi-threshold graphs via complementation.
* `SimpleGraph.HasBoundedLinearCliqueWidth`: bounded linear clique-width for graph classes.

## Main results

* `SimpleGraph.IsQuasiThreshold.finite`, `SimpleGraph.IsQuasiThreshold.isCotree`,
  `SimpleGraph.IsQuasiThreshold.isCograph`,
  `SimpleGraph.IsQuasiThreshold.isInducedSubgraphFree_cycleGraph4`: constructive properties of
  quasi-threshold graphs.
* `SimpleGraph.exists_universal_of_connected_of_isCograph_of_free_cycleGraph4`,
  `SimpleGraph.isQuasiThreshold_iff_isCograph_and_free_cycleGraph4`: Wolk's universal-vertex
  lemma and `{P_4, C_4}`-free characterization of finite quasi-threshold graphs.
* `SimpleGraph.Embedding.isQuasiThreshold`, `SimpleGraph.IsQuasiThreshold.induce`,
  `SimpleGraph.Embedding.isCoQuasiThreshold`, `SimpleGraph.IsCoQuasiThreshold.induce`,
  `SimpleGraph.isCoQuasiThreshold_compl`: hereditary and complement closure.
* `SimpleGraph.hasBoundedLinearCliqueWidth_iff_le`, `SimpleGraph.HasBoundedLinearCliqueWidth.mono`:
  equivalence and monotonicity for bounded linear clique-width.
* `SimpleGraph.linearCliqueWidth_le_two_of_isCompleteMultipartite`,
  `SimpleGraph.linearCliqueWidth_le_two_of_isInducedSubgraphFree_compl_pathGraph3`,
  `SimpleGraph.linearCliqueWidth_le_three_of_isInducedSubgraphFree_pathGraph3`: linear clique-width
  bounds for complete multipartite, `(pathGraph 3)ᶜ`-free, and `pathGraph 3`-free graphs.

## References

* E. S. Wolk, *The Comparability Graph of a Tree*, Proceedings of the American Mathematical
  Society (1962), `doi:10.1090/s0002-9939-1962-0172273-0`.
* M. C. Golumbic, *Trivially perfect graphs*, Discrete Mathematics (1978),
  `doi:10.1016/0012-365x(78)90178-4`.
* J.-H. Yan, J.-J. Chen, and G. J. Chang, *Quasi-threshold graphs*, Discrete Applied Mathematics
  (1996), `doi:10.1016/0166-218x(96)00094-7`.
* B. Courcelle and S. Olariu, *Upper bounds to the clique width of graphs*, Discrete Applied
  Mathematics (2000), `doi:10.1016/s0166-218x(99)00184-5`.
* F. Gurski and E. Wanke, *Line graphs of bounded clique-width*, Discrete Mathematics (2007),
  `doi:10.1016/j.disc.2007.01.020`.
* A. Brandstädt, V. B. Le, and J. P. Spinrad, *Graph Classes: A Survey*, Society for Industrial
  and Applied Mathematics (1999), `doi:10.1137/1.9780898719796`.
* R. Diestel, *Graph Theory*, Springer (2017), `doi:10.1007/978-3-662-53622-3`.
* Robert Brignall, Michal Opler, Vincent Vatter, *Linear clique-width and modular
  decomposition*, arXiv:2602.22089 (2026) (source licensed under CC BY 4.0).

## Tags

quasi-threshold graph, trivially perfect graph, cograph, linear clique-width, complete multipartite
-/

public section

open Function

universe u v

namespace SimpleGraph

/-! ### Quasi-threshold and co-quasi-threshold graphs -/

section QuasiThreshold

/-- Universe-polymorphic constructive definition of *quasi-threshold* (trivially perfect) graphs:
the smallest isomorphism-closed class of simple graphs in `Type u` containing all graphs on
subsingleton vertex types, closed under disjoint unions `G ⊕g H`, and closed under joins
`(⊤ : SimpleGraph PUnit.{u + 1}).join G` with a single vertex. -/
inductive IsQuasiThreshold : ∀ {V : Type u}, SimpleGraph V → Prop
  | of_subsingleton {V : Type u} [Subsingleton V] (G : SimpleGraph V) : IsQuasiThreshold G
  | sum {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} :
      IsQuasiThreshold G → IsQuasiThreshold H → IsQuasiThreshold (G ⊕g H)
  | join_punit {V : Type u} {G : SimpleGraph V} :
      IsQuasiThreshold G → IsQuasiThreshold ((⊤ : SimpleGraph PUnit.{u + 1}).join G)
  | of_iso {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
      IsQuasiThreshold G → IsQuasiThreshold H

/-- Definitional characterization via `Iso`: isomorphic graphs agree on `IsQuasiThreshold`. -/
theorem Iso.isQuasiThreshold_iff {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsQuasiThreshold ↔ H.IsQuasiThreshold :=
  ⟨.of_iso e, .of_iso e.symm⟩

/-- Every graph on `Unit` (specifically `K_1`) is quasi-threshold. -/
theorem isQuasiThreshold_unit (G : SimpleGraph Unit) : G.IsQuasiThreshold :=
  .of_subsingleton G

/-- Every edgeless graph on a subsingleton type is quasi-threshold. -/
@[simp]
theorem isQuasiThreshold_bot_of_subsingleton {V : Type u} [Subsingleton V] :
    (⊥ : SimpleGraph V).IsQuasiThreshold :=
  .of_subsingleton ⊥

/-- Every complete graph on a subsingleton type is quasi-threshold. -/
@[simp]
theorem isQuasiThreshold_top_of_subsingleton {V : Type u} [Subsingleton V] :
    (⊤ : SimpleGraph V).IsQuasiThreshold :=
  .of_subsingleton ⊤

private def isoTopPUnitOfSubsingleton {V : Type v} [Subsingleton V] (G : SimpleGraph V)
    (v₀ : V) : (⊤ : SimpleGraph PUnit.{u + 1}) ≃g G :=
  { toFun := fun _ ↦ v₀
    invFun := fun _ ↦ PUnit.unit
    left_inv := fun _ ↦ rfl
    right_inv := fun v ↦ Subsingleton.elim v₀ v
    map_rel_iff' := fun {a b} ↦ by simp [Subsingleton.elim a b] }

/-- Joining a quasi-threshold graph with `K_1` (`Unit`) on the left gives a quasi-threshold
graph. -/
theorem IsQuasiThreshold.join_unit {V : Type u} {G : SimpleGraph V} (hG : G.IsQuasiThreshold) :
    ((⊤ : SimpleGraph Unit).join G).IsQuasiThreshold :=
  .of_iso
    (Iso.joinCongr (isoTopPUnitOfSubsingleton (⊤ : SimpleGraph Unit) ()) (RelIso.refl G.Adj))
    (.join_punit hG)

/-- Joining a quasi-threshold graph with `K_1` (`Unit`) on the right gives a quasi-threshold
graph. -/
theorem IsQuasiThreshold.join_unit_right {V : Type u} {G : SimpleGraph V}
    (hG : G.IsQuasiThreshold) : (G.join (⊤ : SimpleGraph Unit)).IsQuasiThreshold :=
  .of_iso Iso.joinComm hG.join_unit

/-- Joining a quasi-threshold graph with any graph on a subsingleton vertex type yields a
quasi-threshold graph. -/
theorem IsQuasiThreshold.join_of_subsingleton {V W : Type u} [Subsingleton V]
    {G : SimpleGraph V} {H : SimpleGraph W} (hH : H.IsQuasiThreshold) :
    (G.join H).IsQuasiThreshold := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    exact .of_iso (Iso.joinCongr (isoTopPUnitOfSubsingleton G v₀) (RelIso.refl H.Adj))
      (.join_punit hH)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have e : H ≃g G.join H :=
      { toEquiv :=
          { toFun := .inr
            invFun := Sum.elim (fun v ↦ (IsEmpty.false v).elim) id
            left_inv := fun _ ↦ rfl
            right_inv := fun x ↦ by
              rcases x with v | w
              · exact (IsEmpty.false v).elim
              · rfl }
        map_rel_iff' := fun {a b} ↦ join_adj_inr }
    exact .of_iso e hH

/-- Every quasi-threshold graph has a finite vertex type. -/
theorem IsQuasiThreshold.finite {V : Type u} {G : SimpleGraph V} (hG : G.IsQuasiThreshold) :
    Finite V := by
  induction hG with
  | of_subsingleton _ => infer_instance
  | sum _ _ ihG ihH => infer_instance
  | join_punit _ ihG => infer_instance
  | of_iso e _ ih => exact Finite.of_equiv _ e.toEquiv

/-- Every quasi-threshold graph is a cotree-generated graph, hence a cograph. -/
theorem IsQuasiThreshold.isCotree {V : Type u} {G : SimpleGraph V} (hG : G.IsQuasiThreshold) :
    G.IsCotree := by
  induction hG with
  | of_subsingleton G => exact .of_subsingleton G
  | sum _ _ ihG ihH => exact .sum ihG ihH
  | join_punit _ ihG => exact .join (.of_subsingleton _) ihG
  | of_iso e _ ih => exact .of_iso e ih

/-- Every quasi-threshold graph is a cograph (`P_4`-free). -/
theorem IsQuasiThreshold.isCograph {V : Type u} {G : SimpleGraph V} (hG : G.IsQuasiThreshold) :
    G.IsCograph :=
  hG.isCotree.isCograph

/-- Every quasi-threshold graph is `C_4`-free. -/
theorem IsQuasiThreshold.isInducedSubgraphFree_cycleGraph4 {V : Type u} {G : SimpleGraph V}
    (hG : G.IsQuasiThreshold) : G.IsInducedSubgraphFree (cycleGraph 4) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun e ↦ ?_⟩
  induction hG with
  | of_subsingleton H =>
      have h01 : (0 : Fin 4) = 1 := e.injective (Subsingleton.elim (e 0) (e 1))
      exact absurd h01 (by decide)
  | @sum V W G H _ _ ihG ihH =>
      rcases h0 : e 0 with u₀ | w₀
      · have hinl : ∀ i : Fin 4, ∃ v : V, e i = .inl v := by
          intro i
          have hreach : (G ⊕g H).Reachable (.inl u₀) (e i) :=
            h0 ▸ (preconnected_cycleGraph (n := 4) 0 i).map e.toHom
          cases hi : e i with
          | inl v => exact ⟨v, rfl⟩
          | inr w =>
              have hr : (G ⊕g H).Reachable (.inl u₀) (.inr w) := hi ▸ hreach
              exact (not_reachable_sum_inl_inr u₀ w hr).elim
        choose g hg using hinl
        refine ihG ⟨⟨g, fun i j hij ↦ e.injective (by rw [hg i, hg j, hij])⟩, fun {i j} ↦ ?_⟩
        change G.Adj (g i) (g j) ↔ (cycleGraph 4).Adj i j
        rw [← sum_adj_inl (G := G) (H := H), ← hg i, ← hg j, e.map_adj_iff]
      · have hinr : ∀ i : Fin 4, ∃ w : W, e i = .inr w := by
          intro i
          have hreach : (G ⊕g H).Reachable (.inr w₀) (e i) :=
            h0 ▸ (preconnected_cycleGraph (n := 4) 0 i).map e.toHom
          cases hi : e i with
          | inl v => exact (not_reachable_sum_inl_inr v w₀ (hi ▸ hreach.symm)).elim
          | inr w => exact ⟨w, rfl⟩
        choose g hg using hinr
        refine ihH ⟨⟨g, fun i j hij ↦ e.injective (by rw [hg i, hg j, hij])⟩, fun {i j} ↦ ?_⟩
        change H.Adj (g i) (g j) ↔ (cycleGraph 4).Adj i j
        rw [← sum_adj_inr (G := G) (H := H), ← hg i, ← hg j, e.map_adj_iff]
  | @join_punit V G _ ihG =>
      have hex_inl : ∀ i : Fin 4, e i ≠ .inl PUnit.unit → ∃ v : V, e i = .inr v := by
        intro i hi
        cases h : e i with
        | inl u => cases u; exact (hi h).elim
        | inr v => exact ⟨v, rfl⟩
      by_cases hnot : ∀ i : Fin 4, e i ≠ .inl PUnit.unit
      · choose g hg using fun i ↦ hex_inl i (hnot i)
        refine ihG ⟨⟨g, fun i j hij ↦ e.injective (by rw [hg i, hg j, hij])⟩, fun {i j} ↦ ?_⟩
        change G.Adj (g i) (g j) ↔ (cycleGraph 4).Adj i j
        rw [← join_adj_inr (G := (⊤ : SimpleGraph PUnit.{u + 1})) (H := G),
          ← hg i, ← hg j, e.map_adj_iff]
      · obtain ⟨k, hk⟩ := not_forall.mp hnot
        rw [not_not] at hk
        have hk2 : (k + 2 : Fin 4) ≠ k := by fin_cases k <;> decide
        have hk2_ne : e (k + 2) ≠ .inl PUnit.unit := fun h ↦ hk2 (e.injective (h.trans hk.symm))
        obtain ⟨v, hv⟩ := hex_inl (k + 2) hk2_ne
        have hadj_join : ((⊤ : SimpleGraph PUnit.{u + 1}).join G).Adj (e k) (e (k + 2)) := by
          rw [hk, hv]; exact join_adj_inl_inr PUnit.unit v
        have hadj_C4 : (cycleGraph 4).Adj k (k + 2) := e.map_adj_iff.mp hadj_join
        fin_cases k <;> exact absurd hadj_C4 (by decide)
  | of_iso f _ ih =>
      exact ih (f.symm.toEmbedding.comp e)

/-- A graph `G` is *co-quasi-threshold* if its complement `Gᶜ` is quasi-threshold. -/
@[expose] def IsCoQuasiThreshold {V : Type u} (G : SimpleGraph V) : Prop :=
  Gᶜ.IsQuasiThreshold

/-- Definitional unfolding of `SimpleGraph.IsCoQuasiThreshold`. -/
theorem isCoQuasiThreshold_def {V : Type u} (G : SimpleGraph V) :
    G.IsCoQuasiThreshold = Gᶜ.IsQuasiThreshold := rfl

/-- Equivalence unfolding `SimpleGraph.IsCoQuasiThreshold`. -/
@[simp, grind =]
theorem isCoQuasiThreshold_iff {V : Type u} {G : SimpleGraph V} :
    G.IsCoQuasiThreshold ↔ Gᶜ.IsQuasiThreshold := Iff.rfl

/-- Complementation swaps `IsCoQuasiThreshold` and `IsQuasiThreshold`. -/
theorem isCoQuasiThreshold_compl {V : Type u} {G : SimpleGraph V} :
    Gᶜ.IsCoQuasiThreshold ↔ G.IsQuasiThreshold := by
  rw [isCoQuasiThreshold_iff, compl_compl]

/-- Isomorphisms preserve `IsCoQuasiThreshold`. -/
theorem Iso.isCoQuasiThreshold_iff {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsCoQuasiThreshold ↔ H.IsCoQuasiThreshold :=
  e.compl.isQuasiThreshold_iff

private def cycleGraphFourEmbeddingOfVertices {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : ¬ G.Adj a c) (hbd : ¬ G.Adj b d) (hne_ac : a ≠ c) (hne_bd : b ≠ d) :
    cycleGraph 4 ↪g G :=
  let f : Fin 4 → V := ![a, b, c, d]
  have hf_inj : Injective f := fun i j hij ↦ by
    by_contra hne
    have h01 := hab.ne; have h12 := hbc.ne; have h23 := hcd.ne; have h30 := hda.ne
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij
    all_goals first | exact hne rfl | exact h01 hij | exact h01 hij.symm |
      exact h12 hij | exact h12 hij.symm | exact h23 hij | exact h23 hij.symm |
      exact h30 hij | exact h30 hij.symm | exact hne_ac hij | exact hne_ac hij.symm |
      exact hne_bd hij | exact hne_bd hij.symm
  have hrel (i j : Fin 4) : G.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j := by
    have hba := hab.symm; have hcb := hbc.symm; have hdc := hcd.symm; have had := hda.symm
    have hca : ¬ G.Adj c a := fun h ↦ hac h.symm
    have hdb : ¬ G.Adj d b := fun h ↦ hbd h.symm
    fin_cases i <;> fin_cases j <;> dsimp [f]
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hab⟩
    · exact ⟨fun h ↦ (hac h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ had⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hba⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hbc⟩
    · exact ⟨fun h ↦ (hbd h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ (hca h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hcb⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hcd⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hda⟩
    · exact ⟨fun h ↦ (hdb h).elim, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ hdc⟩
    · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ absurd h (by decide)⟩
  { toFun := f, inj' := hf_inj, map_rel_iff' := fun {i j} ↦ hrel i j }

/-- Wolk's universal-vertex lemma: every finite connected `{P_4, C_4}`-free simple graph on a
nonempty vertex type has a universal vertex adjacent to all other vertices. -/
theorem exists_universal_of_connected_of_isCograph_of_free_cycleGraph4 {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} (hconn : G.Connected)
    (hP4 : G.IsCograph) (hC4 : G.IsInducedSubgraphFree (cycleGraph 4)) :
    ∃ u : V, ∀ v : V, v ≠ u → G.Adj u v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  -- Step 1: Choose a maximum-degree vertex `u` and assume a non-neighbor `w₀ ≠ u` exists.
  let degFun (v : V) : ℕ := (Finset.univ.filter fun w : V ↦ G.Adj v w).card
  obtain ⟨u, -, humax⟩ := Finset.exists_max_image (Finset.univ : Finset V) degFun
    Finset.univ_nonempty
  by_contra! hnot
  obtain ⟨w₀, hw₀ne, hw₀nadj⟩ := hnot u
  -- Step 2: Connectivity yields a `2`-path `u - y - z` with `z` nonadjacent to `u`.
  have hex_dist2 : ∃ y z : V, G.Adj u y ∧ G.Adj y z ∧ z ≠ u ∧ ¬ G.Adj u z := by
    obtain ⟨p⟩ := hconn u w₀
    let N : Set V := {x | x = u ∨ G.Adj u x}
    have huN : u ∈ N := Or.inl rfl
    have hw₀notN : w₀ ∉ N := fun h ↦ h.elim hw₀ne hw₀nadj
    obtain ⟨d, _, hdfst, hdsnd⟩ := p.exists_boundary_dart N huN hw₀notN
    rcases hdfst with rfl | hud
    · exact (hdsnd (Or.inr d.adj)).elim
    · have hzne : d.snd ≠ u := fun h ↦ hdsnd (Or.inl h)
      have hznadj : ¬ G.Adj u d.snd := fun h ↦ hdsnd (Or.inr h)
      exact ⟨d.fst, d.snd, hud, d.adj, hzne, hznadj⟩
  obtain ⟨y, z, huy, hyz, hzu, hnuz⟩ := hex_dist2
  -- Step 3: `P_4`-freeness and degree maximality force a neighbor `x₀` closing an induced `C_4`.
  have hsub_u : ∀ x : V, G.Adj u x → x = y ∨ G.Adj y x ∨ G.Adj z x := by
    intro x hux
    by_cases hxy : x = y
    · exact Or.inl hxy
    · by_cases hxay : G.Adj y x
      · exact Or.inr (Or.inl hxay)
      · by_cases hxaz : G.Adj z x
        · exact Or.inr (Or.inr hxaz)
        · exfalso
          exact (isCograph_iff_forall_four.mp hP4) x u y z
            ⟨hux.symm, huy, hyz, fun h ↦ hxay h.symm, fun h ↦ hxaz h.symm, hnuz⟩
  have hsub_or : ∃ x₀ : V, G.Adj u x₀ ∧ x₀ ≠ y ∧ ¬ G.Adj y x₀ := by
    by_contra! hall
    have hsub_set : (Finset.univ.filter fun v : V ↦ G.Adj u v).erase y ⊂
        (Finset.univ.filter fun v : V ↦ G.Adj y v).erase u := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
      · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨fun hxu ↦ G.loopless.irrefl u (hxu ▸ hx.2), hall x hx.2 hx.1⟩
      · have hzmem : z ∈ (Finset.univ.filter fun v : V ↦ G.Adj y v).erase u := by
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hzu, hyz⟩
        rw [← heq] at hzmem
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hzmem
        exact hnuz hzmem.2
    have hcard_lt := Finset.card_lt_card hsub_set
    have hy_mem : y ∈ Finset.univ.filter fun v : V ↦ G.Adj u v := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact huy
    have hu_mem : u ∈ Finset.univ.filter fun v : V ↦ G.Adj y v := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact huy.symm
    have h1 := Finset.card_erase_add_one hy_mem
    have h2 := Finset.card_erase_add_one hu_mem
    have hle : degFun y ≤ degFun u := humax y (Finset.mem_univ y)
    dsimp only [degFun] at hle
    omega
  obtain ⟨x₀, hux₀, hx₀y, hnyx₀⟩ := hsub_or
  have hx₀z : G.Adj z x₀ := by
    rcases hsub_u x₀ hux₀ with rfl | h | h
    · exact (hx₀y rfl).elim
    · exact (hnyx₀ h).elim
    · exact h
  have hC4_mem : cycleGraph 4 ↪g G :=
    cycleGraphFourEmbeddingOfVertices huy hyz hx₀z hux₀.symm hnuz (fun h ↦ hnyx₀ h)
      hzu.symm hx₀y.symm
  rw [isInducedSubgraphFree_iff] at hC4
  exact hC4.false hC4_mem

private lemma isQuasiThreshold_of_isCograph_of_free_aux :
    ∀ n : ℕ, ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → H.IsCograph → H.IsInducedSubgraphFree (cycleGraph 4) →
      H.IsQuasiThreshold := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ H hcard hP4 hC4
    classical
    by_cases hsub : Subsingleton W
    · exact .of_subsingleton H
    · have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hsub
      by_cases hconn : H.Connected
      · -- Step 1: When `H` is connected, peel off a universal vertex `u`.
        obtain ⟨u, hu⟩ :=
          exists_universal_of_connected_of_isCograph_of_free_cycleGraph4 hconn hP4 hC4
        let U : Set W := {u}ᶜ
        have hlt : Fintype.card U < n := by
          subst hcard
          refine Fintype.card_lt_of_injective_of_notMem (Subtype.val : U → W)
            Subtype.coe_injective (b := u) ?_
          rintro ⟨⟨_, hne⟩, hxeq⟩; exact hne hxeq
        have hU_qt : (H.induce U).IsQuasiThreshold :=
          ih _ hlt (H.induce U) rfl (hP4.induce U) (hC4.induce U)
        have hall : ∀ ⦃x y : W⦄, x ∈ ({u} : Set W) → y ∉ ({u} : Set W) → H.Adj x y := by
          intro x y hx hy
          rw [Set.mem_singleton_iff] at hx hy
          subst hx
          exact hu y hy
        exact .of_iso (induceComplJoinIso H {u} hall) hU_qt.join_of_subsingleton
      · -- Step 2: When `H` is disconnected, split across a connected component `A` and `Aᶜ`.
        obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
        let A : Set W := (H.connectedComponentMk w₀).supp
        have hAne : A.Nonempty := ⟨w₀, rfl⟩
        have hAcne : Aᶜ.Nonempty := by
          by_contra hnot
          have hcov : ∀ x : W, x ∈ A := fun x ↦ by
            by_contra hx; exact hnot ⟨x, hx⟩
          exact hconn ⟨fun x y ↦ ConnectedComponent.exact ((hcov x).trans (hcov y).symm)⟩
        have hno : ∀ ⦃x y : W⦄, x ∈ A → y ∉ A → ¬ H.Adj x y := fun x y hx hy hadj ↦
          hy ((H.connectedComponentMk w₀).mem_supp_of_adj_mem_supp hx hadj)
        obtain ⟨a, ha⟩ := hAne
        obtain ⟨b, hb⟩ := hAcne
        have hltA : Fintype.card A < n := by
          subst hcard
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : A → W)
            Subtype.coe_injective (b := b) fun ⟨x, hxeq⟩ ↦ hb (hxeq ▸ x.property)
        have hltAc : Fintype.card ↥Aᶜ < n := by
          subst hcard
          exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : ↥Aᶜ → W)
            Subtype.coe_injective (b := a) fun ⟨x, hxeq⟩ ↦ x.property (hxeq ▸ ha)
        have hA_qt : (H.induce A).IsQuasiThreshold :=
          ih _ hltA (H.induce A) rfl (hP4.induce A) (hC4.induce A)
        have hAc_qt : (H.induce Aᶜ).IsQuasiThreshold :=
          ih _ hltAc (H.induce Aᶜ) rfl (hP4.induce Aᶜ) (hC4.induce Aᶜ)
        exact .of_iso (induceComplSumIso H A hno) (.sum hA_qt hAc_qt)

/-- Characterization of finite quasi-threshold graphs: a finite simple graph is quasi-threshold if
and only if it is `{P_4, C_4}`-free. -/
theorem isQuasiThreshold_iff_isCograph_and_free_cycleGraph4 {V : Type u} [Finite V]
    {G : SimpleGraph V} :
    G.IsQuasiThreshold ↔ G.IsCograph ∧ G.IsInducedSubgraphFree (cycleGraph 4) := by
  let _ : Fintype V := Fintype.ofFinite V
  exact ⟨fun hG ↦ ⟨hG.isCograph, hG.isInducedSubgraphFree_cycleGraph4⟩,
    fun ⟨hP4, hC4⟩ ↦ isQuasiThreshold_of_isCograph_of_free_aux (Fintype.card V) G rfl hP4 hC4⟩

/-- Induced embeddings into quasi-threshold graphs preserve `IsQuasiThreshold`. -/
theorem Embedding.isQuasiThreshold {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) (hH : H.IsQuasiThreshold) :
    G.IsQuasiThreshold := by
  have : Finite W := hH.finite
  have : Finite V := Finite.of_injective f f.injective
  rw [isQuasiThreshold_iff_isCograph_and_free_cycleGraph4] at hH ⊢
  exact ⟨f.isCograph hH.1, hH.2.of_embedding f⟩

/-- Induced subgraphs of quasi-threshold graphs are quasi-threshold. -/
theorem IsQuasiThreshold.induce {V : Type u} {G : SimpleGraph V}
    (hG : G.IsQuasiThreshold) (S : Set V) : (G.induce S).IsQuasiThreshold :=
  (Embedding.induce S).isQuasiThreshold hG

/-- Induced embeddings into co-quasi-threshold graphs preserve `IsCoQuasiThreshold`. -/
theorem Embedding.isCoQuasiThreshold {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) (hH : H.IsCoQuasiThreshold) :
    G.IsCoQuasiThreshold :=
  (Embedding.complEquiv f).isQuasiThreshold hH

/-- Induced subgraphs of co-quasi-threshold graphs are co-quasi-threshold. -/
theorem IsCoQuasiThreshold.induce {V : Type u} {G : SimpleGraph V}
    (hG : G.IsCoQuasiThreshold) (S : Set V) : (G.induce S).IsCoQuasiThreshold :=
  (Embedding.induce S).isCoQuasiThreshold hG

end QuasiThreshold

/-! ### Bounded linear clique-width for graph classes and small forbidden subgraphs -/

section BoundedLinearCliqueWidth

/-- A graph class `X : GraphClass` has *bounded linear clique-width* if there is a uniform bound
`B : ℕ` such that every finite graph `G` in `X` has linear clique-width at most `B`. -/
@[expose] def HasBoundedLinearCliqueWidth (X : GraphClass) : Prop :=
  ∃ B : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.HasLinearCliqueWidth B

/-- Definitional unfolding of `SimpleGraph.HasBoundedLinearCliqueWidth`. -/
theorem hasBoundedLinearCliqueWidth_def (X : GraphClass) :
    HasBoundedLinearCliqueWidth X =
      ∃ B : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.HasLinearCliqueWidth B :=
  rfl

/-- Equivalence characterization via `linearCliqueWidth ≤ B`. -/
theorem hasBoundedLinearCliqueWidth_iff_le (X : GraphClass) :
    HasBoundedLinearCliqueWidth X ↔
      ∃ B : ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → G.linearCliqueWidth ≤ B := by
  simp only [HasBoundedLinearCliqueWidth, linearCliqueWidth_le_iff]

/-- Monotonicity of `HasBoundedLinearCliqueWidth` under graph-class inclusion. -/
theorem HasBoundedLinearCliqueWidth.mono {X Y : GraphClass} (hY : HasBoundedLinearCliqueWidth Y)
    (hXY : X.Subset Y) : HasBoundedLinearCliqueWidth X :=
  let ⟨B, hB⟩ := hY
  ⟨B, fun _ _ G hG ↦ hB G (hXY G hG)⟩

private theorem foldl_introZeros {k : ℕ} [NeZero k] (m : ℕ) (s : LcwState k) :
    let r := (List.replicate m (.intro (0 : Fin k))).foldl LcwState.step s
    r.size = s.size + m ∧
    (∀ u v, r.adj u v ↔ s.adj u v) ∧
    (∀ u, r.label u = if s.size ≤ u ∧ u < s.size + m then some (0 : Fin k) else s.label u) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
      rw [List.replicate_succ, List.foldl_cons]
      obtain ⟨hsz, hadj, hlbl⟩ := ih (s.step (.intro 0))
      have hsz' : (List.foldl LcwState.step (s.step (.intro 0))
          (List.replicate m (.intro 0))).size = s.size + (m + 1) := by
        rw [hsz, LcwState.step_intro]
        dsimp only
        omega
      refine ⟨hsz', fun u v ↦ hadj u v, fun u ↦ ?_⟩
      rw [hlbl u, LcwState.step_intro]
      dsimp only
      rcases lt_trichotomy u s.size with hlt | rfl | hgt
      · have hn2 : ¬ (s.size ≤ u ∧ u < s.size + (m + 1)) := by omega
        have hn1 : ¬ (s.size + 1 ≤ u ∧ u < s.size + 1 + m) := by omega
        simp only [hn1, hn2, ↓reduceIte, Function.update_of_ne (Nat.ne_of_lt hlt)]
      · have h2 : s.size ≤ s.size ∧ s.size < s.size + (m + 1) := by omega
        simp [h2]
      · by_cases hlt2 : u < s.size + (m + 1)
        · have h1 : s.size + 1 ≤ u ∧ u < s.size + 1 + m := by omega
          have h2 : s.size ≤ u ∧ u < s.size + (m + 1) := by omega
          simp [h1, h2]
        · have h2 : ¬ (s.size ≤ u ∧ u < s.size + (m + 1)) := by omega
          have h1 : ¬ (s.size + 1 ≤ u ∧ u < s.size + 1 + m) := by omega
          simp only [h1, h2, ↓reduceIte, Function.update_of_ne (Nat.ne_of_gt hgt)]

private lemma partOps_flatten_cons {V : Type*} (hne01 : (0 : Fin 2) ≠ 1) (b : List V)
    (bs : List (List V)) (s : LcwState 2) :
    let partOps (x : List V) : List (LcwOp 2) :=
      List.replicate x.length (.intro (0 : Fin 2)) ++
        [.join (0 : Fin 2) 1 hne01, .relabel (0 : Fin 2) 1 hne01]
    let s₁ := (List.replicate b.length (.intro (0 : Fin 2))).foldl LcwState.step s
    let s₂ := s₁.step (.join 0 1 hne01)
    let s₃ := s₂.step (.relabel 0 1 hne01)
    ((b :: bs).map partOps).flatten.foldl LcwState.step s =
      (bs.map partOps).flatten.foldl LcwState.step s₃ := by
  simp [List.map_cons, List.flatten_cons, List.foldl_append]

private theorem foldl_completePartSeq {V : Type*} (part : V → ℕ) (hne01 : (0 : Fin 2) ≠ 1) :
    ∀ (bs : List (List V)) (s : LcwState 2),
      s.IsWellFormed →
      (∀ u < s.size, s.label u = some (1 : Fin 2)) →
      ∀ (prev : ℕ → V),
        (∀ u v, u < s.size → v < s.size → (s.adj u v ↔ part (prev u) ≠ part (prev v))) →
        (∀ b ∈ bs, ∀ v ∈ b, ∀ u < s.size, part v ≠ part (prev u)) →
        (∀ b ∈ bs, ∀ x ∈ b, ∀ y ∈ b, part x = part y) →
        bs.Pairwise (fun b₁ b₂ ↦ ∀ x ∈ b₁, ∀ y ∈ b₂, part x ≠ part y) →
        let partOps (b : List V) : List (LcwOp 2) :=
          List.replicate b.length (.intro (0 : Fin 2)) ++
            [.join (0 : Fin 2) 1 hne01, .relabel (0 : Fin 2) 1 hne01]
        let ops := (bs.map partOps).flatten
        let r := ops.foldl LcwState.step s
        r.size = s.size + bs.flatten.length ∧
        (∀ u < r.size, r.label u = some (1 : Fin 2)) ∧
        ∃ f : ℕ → V,
          (∀ u < s.size, f u = prev u) ∧
          (∀ k (hk : k < bs.flatten.length), f (s.size + k) = bs.flatten[k]) ∧
          (∀ u v, u < r.size → v < r.size → (r.adj u v ↔ part (f u) ≠ part (f v))) := by
  intro bs
  induction bs with
  | nil =>
      intro s _ hlbl prev hadj _ _ _
      exact ⟨rfl, hlbl, prev, fun _ _ ↦ rfl, fun k hk ↦ (Nat.not_lt_zero _ hk).elim, hadj⟩
  | cons b bs ih =>
      intro s hs hlbl prev hadj hdiff_prev hsame hpair
      rw [List.pairwise_cons] at hpair
      -- Step 1: Introduce `b`, join label `0` to `1`, and relabel `0` to `1`.
      let s₁ := (List.replicate b.length (.intro (0 : Fin 2))).foldl LcwState.step s
      let s₂ := s₁.step (.join 0 1 hne01)
      let s₃ := s₂.step (.relabel 0 1 hne01)
      obtain ⟨hsz₁, hadj₁, hlbl₁⟩ := foldl_introZeros b.length s
      have hs₁_wf : s₁.IsWellFormed := LcwState.isWellFormed_foldl hs _
      have hs₃_wf : s₃.IsWellFormed := (hs₁_wf.step _).step _
      have hsz₃ : s₃.size = s.size + b.length := hsz₁
      have hlbl₃ : ∀ u < s₃.size, s₃.label u = some (1 : Fin 2) := by
        intro u hu
        rw [hsz₃] at hu
        change (if s₁.label u = some 0 then some 1 else s₁.label u) = some 1
        rw [hlbl₁ u]
        by_cases hus : u < s.size
        · have hn : ¬ (s.size ≤ u ∧ u < s.size + b.length) := by omega
          simp [hn, hlbl u hus]
        · have hy : s.size ≤ u ∧ u < s.size + b.length := by omega
          simp [hy]
      -- Step 2: Verify the adjacency invariant for the extended vertex map `nextPrev`.
      let nextPrev : ℕ → V := fun u ↦
        if h : s.size ≤ u ∧ u < s.size + b.length then b[u - s.size]'(by omega) else prev u
      have hadj₃ : ∀ u v, u < s₃.size → v < s₃.size →
          (s₃.adj u v ↔ part (nextPrev u) ≠ part (nextPrev v)) := by
        intro u v hu hv
        rw [hsz₃] at hu hv
        have hstep : s₃.adj u v ↔ s.adj u v ∨
            (s₁.label u = some 0 ∧ s₁.label v = some 1) ∨
            (s₁.label u = some 1 ∧ s₁.label v = some 0) := by
          change s₂.adj u v ↔ _
          simp only [s₂, LcwState.step_join]
          rw [hadj₁ u v]
        rw [hstep]
        have hsame_b : ∀ i j (hi : i < b.length) (hj : j < b.length),
            part b[i] = part b[j] := fun i j hi hj ↦
          hsame b List.mem_cons_self _ (List.getElem_mem hi) _ (List.getElem_mem hj)
        have hdiff_b : ∀ i (hi : i < b.length) w, w < s.size →
            part b[i] ≠ part (prev w) := fun i hi w hw ↦
          hdiff_prev b List.mem_cons_self _ (List.getElem_mem hi) w hw
        by_cases hus : u < s.size <;> by_cases hvs : v < s.size
        · have hnu : ¬ (s.size ≤ u ∧ u < s.size + b.length) := by omega
          have hnv : ¬ (s.size ≤ v ∧ v < s.size + b.length) := by omega
          have hlu : s₁.label u = some 1 := by rw [hlbl₁ u]; simp [hnu, hlbl u hus]
          have hlv : s₁.label v = some 1 := by rw [hlbl₁ v]; simp [hnv, hlbl v hvs]
          simp [nextPrev, hnu, hnv, hlu, hlv, hadj u v hus hvs]
        · have hnu : ¬ (s.size ≤ u ∧ u < s.size + b.length) := by omega
          have hyv : s.size ≤ v ∧ v < s.size + b.length := by omega
          have hlu : s₁.label u = some 1 := by rw [hlbl₁ u]; simp [hnu, hlbl u hus]
          have hlv : s₁.label v = some 0 := by rw [hlbl₁ v]; simp [hyv]
          have hdiff := (hdiff_b (v - s.size) (by omega) u hus).symm
          simpa [nextPrev, hnu, hyv, hlu, hlv] using hdiff
        · have hyu : s.size ≤ u ∧ u < s.size + b.length := by omega
          have hnv : ¬ (s.size ≤ v ∧ v < s.size + b.length) := by omega
          have hlu : s₁.label u = some 0 := by rw [hlbl₁ u]; simp [hyu]
          have hlv : s₁.label v = some 1 := by rw [hlbl₁ v]; simp [hnv, hlbl v hvs]
          have hdiff := hdiff_b (u - s.size) (by omega) v hvs
          simpa [nextPrev, hyu, hnv, hlu, hlv] using hdiff
        · have hyu : s.size ≤ u ∧ u < s.size + b.length := by omega
          have hyv : s.size ≤ v ∧ v < s.size + b.length := by omega
          have hlu : s₁.label u = some 0 := by rw [hlbl₁ u]; simp [hyu]
          have hlv : s₁.label v = some 0 := by rw [hlbl₁ v]; simp [hyv]
          have hna : ¬ s.adj u v := fun h ↦ by
            have := hs.2.2.2 u v h
            omega
          have heq := hsame_b (u - s.size) (v - s.size) (by omega) (by omega)
          simp [nextPrev, hyu, hyv, hlu, hlv, hna, heq]
      -- Step 3: Apply the induction hypothesis to `bs` starting from `s₃`.
      have hdiff_next : ∀ c ∈ bs, ∀ v ∈ c, ∀ u < s₃.size, part v ≠ part (nextPrev u) := by
        intro c hc v hv u hu
        rw [hsz₃] at hu
        dsimp only [nextPrev]
        split_ifs with h
        · exact (hpair.1 c hc _ (List.getElem_mem (by omega)) v hv).symm
        · exact hdiff_prev c (List.mem_cons_of_mem _ hc) v hv u (by omega)
      have hsame_next : ∀ c ∈ bs, ∀ x ∈ c, ∀ y ∈ c, part x = part y :=
        fun c hc ↦ hsame c (List.mem_cons_of_mem _ hc)
      obtain ⟨hsz, hlbl_f, f, hfeq, hfget, hadj_f⟩ :=
        ih s₃ hs₃_wf hlbl₃ nextPrev hadj₃ hdiff_next hsame_next hpair.2
      have hfold_eq := partOps_flatten_cons hne01 b bs s
      refine ⟨by rw [hfold_eq, hsz, hsz₃, List.flatten_cons, List.length_append, add_assoc],
        by rw [hfold_eq]; exact hlbl_f, f, fun u hu ↦ ?_, fun k hk ↦ ?_,
        by rw [hfold_eq]; exact hadj_f⟩
      · rw [hfeq u (by omega)]
        have hnu : ¬ (s.size ≤ u ∧ u < s.size + b.length) := by omega
        simp [nextPrev, hnu]
      · rw [List.flatten_cons, List.length_append] at hk
        by_cases hkb : k < b.length
        · have hk3 : s.size + k < s₃.size := by rw [hsz₃]; omega
          rw [hfeq (s.size + k) hk3]
          have hy : s.size ≤ s.size + k ∧ s.size + k < s.size + b.length := by omega
          have hnext : nextPrev (s.size + k) = b[k] := by
            dsimp only [nextPrev]
            rw [dite_eq_left_of_eq_true (eq_true hy)]
            congr 1
            exact Nat.add_sub_cancel_left s.size k
          simpa [hnext, List.flatten_cons] using (List.getElem_append_left hkb).symm
        · have hge : b.length ≤ k := by omega
          have hk' : k - b.length < bs.flatten.length := by omega
          have heq_idx : s.size + k = s₃.size + (k - b.length) := by rw [hsz₃]; omega
          rw [heq_idx, hfget (k - b.length) hk']
          simpa [List.flatten_cons] using (List.getElem_append_right hge).symm

/-- Every finite complete multipartite graph has linear clique-width at most `2`. -/
theorem linearCliqueWidth_le_two_of_isCompleteMultipartite {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsCompleteMultipartite) : G.linearCliqueWidth ≤ 2 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hEmpty : IsEmpty V
  · exact (linearCliqueWidth_le_card G).trans (by simp only [Nat.card_of_isEmpty, zero_le])
  -- Step 1: Partition `V` into its twin equivalence classes (parts of `G`).
  have hneV : Nonempty V := not_isEmpty_iff.mp hEmpty
  let v₀ := hneV.some
  rw [linearCliqueWidth_le_iff]
  let part (x : V) : Quotient hG.setoid := Quotient.mk hG.setoid x
  let eQ : Quotient hG.setoid ≃ Fin (Fintype.card (Quotient hG.setoid)) :=
    Fintype.equivFin (Quotient hG.setoid)
  let pnum (x : V) : ℕ := (eQ (part x)).val
  have hpnum_iff : ∀ x y : V, G.Adj x y ↔ pnum x ≠ pnum y := by
    intro x y
    have hnot : (part x = part y) ↔ ¬ G.Adj x y := by
      rw [Quotient.eq]
      exact Iff.rfl
    have heq : pnum x = pnum y ↔ part x = part y := by
      simp only [pnum, Fin.val_eq_val, eQ.injective.eq_iff]
    rw [ne_eq, heq, hnot, not_not]
  -- Step 2: Build the linear `2`-expression processing the classes sequentially.
  let qs : List (Quotient hG.setoid) := Finset.univ.toList
  let bs : List (List V) := qs.map fun q ↦ (Finset.univ.filter fun v : V ↦ part v = q).toList
  have hnodup_qs : qs.Nodup := Finset.nodup_toList _
  have hsame : ∀ b ∈ bs, ∀ x ∈ b, ∀ y ∈ b, pnum x = pnum y := by
    intro b hb x hx y hy
    rw [List.mem_map] at hb
    obtain ⟨q, _, rfl⟩ := hb
    rw [Finset.mem_toList, Finset.mem_filter] at hx hy
    simp [pnum, hx.2, hy.2]
  have hpair : bs.Pairwise (fun b₁ b₂ ↦ ∀ x ∈ b₁, ∀ y ∈ b₂, pnum x ≠ pnum y) := by
    have hq_pair : qs.Pairwise (· ≠ ·) := List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      hnodup_qs.getElem_inj_iff.not.mpr hij.ne
    refine List.pairwise_map.mpr (hq_pair.imp fun {q₁ q₂} hne x hx y hy ↦ ?_)
    rw [Finset.mem_toList, Finset.mem_filter] at hx hy
    intro heq
    exact hne (hx.2.symm.trans ((eQ.injective (Fin.ext heq)).trans hy.2))
  let hne01 : (0 : Fin 2) ≠ 1 := by decide
  let partOps (b : List V) : List (LcwOp 2) :=
    List.replicate b.length (.intro (0 : Fin 2)) ++
      [.join (0 : Fin 2) 1 hne01, .relabel (0 : Fin 2) 1 hne01]
  let ops := (bs.map partOps).flatten
  obtain ⟨hsz, _, f, _, hfget, hadj⟩ :=
    foldl_completePartSeq pnum hne01 bs (LcwState.empty 2) (LcwState.isWellFormed_empty 2)
      (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
      (fun _ ↦ v₀) (fun _ _ h ↦ (Nat.not_lt_zero _ h).elim)
      (fun _ _ _ _ _ h ↦ (Nat.not_lt_zero _ h).elim) hsame hpair
  change (LcwState.run ops).size = 0 + bs.flatten.length at hsz
  rw [Nat.zero_add] at hsz
  -- Step 3: Establish the vertex bijection and adjacency isomorphism `G ≃g lcwGraph ops`.
  have hnodup_flat : bs.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun b hb ↦ ?_, ?_⟩
    · rw [List.mem_map] at hb; obtain ⟨q, _, rfl⟩ := hb; exact Finset.nodup_toList _
    · exact hpair.imp fun h ↦ List.disjoint_left.mpr fun x hx hy ↦ h x hx x hy rfl
  have hmem_flat : ∀ v : V, v ∈ bs.flatten := by
    intro v
    rw [List.mem_flatten]
    refine ⟨(Finset.univ.filter fun w : V ↦ part w = part v).toList, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨part v, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
    · exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  let toV : Fin (LcwState.run ops).size → V := fun u ↦ bs.flatten[u.val]'(hsz ▸ u.isLt)
  have hbij : Bijective toV := by
    refine ⟨fun u v heq ↦ ?_, fun v ↦ ?_⟩
    · have hidx : (⟨u.val, hsz ▸ u.isLt⟩ : Fin bs.flatten.length) = ⟨v.val, hsz ▸ v.isLt⟩ :=
        (List.nodup_iff_injective_getElem.mp hnodup_flat) heq
      exact Fin.ext (Fin.mk.inj hidx)
    · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hmem_flat v)
      exact ⟨⟨k, hsz ▸ hk⟩, hget⟩
  refine ⟨ops, ⟨⟨Equiv.ofBijective toV hbij, fun {u v} ↦ ?_⟩⟩⟩
  change G.Adj (toV u) (toV v) ↔ (lcwGraph ops).Adj u v
  rw [lcwGraph_adj]
  have hadj' := hadj u.val v.val u.isLt v.isLt
  change (LcwState.run ops).adj u.val v.val ↔ pnum (f u.val) ≠ pnum (f v.val) at hadj'
  rw [hadj', hpnum_iff]
  have hfu : f u.val = toV u := by
    have hk : u.val < bs.flatten.length := hsz ▸ u.isLt
    simpa [LcwState.empty_size] using hfget u.val hk
  have hfv : f v.val = toV v := by
    have hk : v.val < bs.flatten.length := hsz ▸ v.isLt
    simpa [LcwState.empty_size] using hfget v.val hk
  rw [hfu, hfv]

/-- Every finite `(pathGraph 3)ᶜ`-free graph (`K_1 ⊕ K_2`-free, i.e., `Q_2`-free) is complete
multipartite and therefore has linear clique-width at most `2`. -/
theorem linearCliqueWidth_le_two_of_isInducedSubgraphFree_compl_pathGraph3 {V : Type*} [Finite V]
    {G : SimpleGraph V} (hfree : G.IsInducedSubgraphFree (pathGraph 3)ᶜ) :
    G.linearCliqueWidth ≤ 2 := by
  have hcm : G.IsCompleteMultipartite := by
    by_contra hnot
    obtain ⟨v, w₁, w₂, hp3⟩ := exists_isPathGraph3Compl_of_not_isCompleteMultipartite hnot
    rw [isInducedSubgraphFree_iff] at hfree
    exact hfree.false hp3.pathGraph3ComplEmbedding
  exact linearCliqueWidth_le_two_of_isCompleteMultipartite hcm

/-- Every finite `pathGraph 3`-free graph (`P_3`-free, i.e., `\overline{Q}_2`-free) is a disjoint
union of cliques and therefore has linear clique-width at most `3`. -/
theorem linearCliqueWidth_le_three_of_isInducedSubgraphFree_pathGraph3 {V : Type*} [Finite V]
    {G : SimpleGraph V} (hfree : G.IsInducedSubgraphFree (pathGraph 3)) :
    G.linearCliqueWidth ≤ 3 := by
  have hfreeC : Gᶜ.IsInducedSubgraphFree (pathGraph 3)ᶜ :=
    (isInducedSubgraphFree_compl_iff G (pathGraph 3)).mpr hfree
  exact (linearCliqueWidth_compl_le G).trans
    (Nat.add_le_add_right
      (linearCliqueWidth_le_two_of_isInducedSubgraphFree_compl_pathGraph3 hfreeC) 1)

end BoundedLinearCliqueWidth

end SimpleGraph
