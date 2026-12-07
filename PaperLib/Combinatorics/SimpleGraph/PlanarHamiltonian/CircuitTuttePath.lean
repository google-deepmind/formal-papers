/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.TuttePathDef

import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.TwoCutReduction
import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.OuterIntervalReroute

/-!
# Thomassen's Circuit-Graph Tutte-Path Theorem

This module proves `PaperLib.PlanarHamiltonian.exists_circuit_tuttePath`, Thomassen's 1983
circuit-graph theorem on Tutte paths: in every finite circuit graph `(G, ν, γ, C)`, for any two
distinct outer vertices `v, u ∈ C` and any prescribed outer edge `e ∈ cycleEdgeSet C`, there exists
a `C`-Tutte `v`--`u` path `p` containing `e`.

The proof proceeds by strong induction on `Nat.card V`:
* Base case `e = s(v, u)` (`IsTuttePath.of_edge`).
* Symmetry reduction to `u ∉ e` by swapping `v` and `u` and reversing the resulting Tutte path
  (`IsTuttePath.reverse`).
* Dichotomy on existence of a `(v, e)`-separating `2`-cut:
  - Separating `2`-cut reduction (`exists_tuttePath_of_veSep`).
  - Outer-arc single-block decomposition and maximal-span cluster rerouting
    (`exists_tuttePath_of_no_veSep`).

## References

* W. T. Tutte, *A theorem on planar graphs*, Trans. Amer. Math. Soc. 82 (1956), 99--116.
* C. Thomassen, *A theorem on paths in planar graphs*, J. Graph Theory 7 (1983), 169--176.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics 244, Springer,
  2007.
-/

public section

open ChenYuPlanar Complex Function Set _root_.SimpleGraph TauCeti

namespace PaperLib.PlanarHamiltonian

universe u

/-- **Thomassen's Circuit-Graph Tutte-Path Theorem**: every finite circuit graph `(G, ν, γ, C)`
admits a `C`-Tutte path between any two distinct outer vertices `v, u ∈ C` containing any
prescribed outer edge `e ∈ cycleEdgeSet C`. -/
theorem exists_circuit_tuttePath {V : Type u} [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C : List V}
    (hCG : IsCircuitGraph G ν γ C) {v u : V} (hvC : v ∈ C) (huC : u ∈ C) (hvu : v ≠ u)
    {e : Sym2 V} (heC : e ∈ cycleEdgeSet C) :
    ∃ p : G.Walk v u, IsTuttePath G C p ∧ e ∈ p.edges := by
  suffices h : ∀ (n : ℕ) {W : Type u} [Finite W] {H : SimpleGraph W} {ν' : W → ℂ}
      {γ' : ∀ ⦃a b : W⦄, H.Adj a b → _root_.Path (ν' a) (ν' b)} {C' : List W},
      Nat.card W = n → IsCircuitGraph H ν' γ' C' →
      ∀ {v' u' : W}, v' ∈ C' → u' ∈ C' → v' ≠ u' →
      ∀ {e' : Sym2 W}, e' ∈ cycleEdgeSet C' →
        ∃ p : H.Walk v' u', IsTuttePath H C' p ∧ e' ∈ p.edges from
    h (Nat.card V) rfl hCG hvC huC hvu heC
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih_n =>
    intro W _ H ν' γ' C' hcard hCG' v' u' hv' hu' hvu' e' he'
    have ih_step : ∀ {U : Type u} [Finite U] {K : SimpleGraph U} {νU : U → ℂ}
        {γU : ∀ ⦃a b : U⦄, K.Adj a b → _root_.Path (νU a) (νU b)} {CU : List U},
        Nat.card U < Nat.card W → IsCircuitGraph K νU γU CU →
        ∀ {vU uU : U}, vU ∈ CU → uU ∈ CU → vU ≠ uU →
        ∀ {eU : Sym2 U}, eU ∈ cycleEdgeSet CU →
          ∃ p : K.Walk vU uU, IsTuttePath K CU p ∧ eU ∈ p.edges :=
      fun {U} _ _ _ _ _ hlt hCGU _ _ hvU huU hvuU _ heU ↦
        ih_n (Nat.card U) (hcard ▸ hlt) rfl hCGU hvU huU hvuU heU
    by_cases he_vu : e' = s(v', u')
    · have hadj : H.Adj v' u' := hCG'.outer.cycle.adj_of_mem_cycleEdgeSet (he_vu ▸ he')
      exact ⟨Walk.cons hadj Walk.nil, IsTuttePath.of_edge C' hadj,
        he_vu ▸ List.mem_cons_self⟩
    · have hmain : ∀ {a b : W}, a ∈ C' → b ∈ C' → a ≠ b → b ∉ e' →
          ∃ p : H.Walk a b, IsTuttePath H C' p ∧ e' ∈ p.edges := by
        intro a b haC hbC hab hb_not_e
        by_cases hsep : ∃ (x y : W) (pL pR : H.Walk x y) (V₂ : Set W),
            IsVESeparatingSet H C' a e' x y pL pR V₂
        · exact exists_tuttePath_of_veSep hCG' haC hbC hab hb_not_e hsep ih_step
        · push Not at hsep
          exact exists_tuttePath_of_no_veSep hCG' haC hbC hab he' hb_not_e hsep ih_step
      by_cases hu_e : u' ∈ e'
      · have hv_not_e : v' ∉ e' := by
          revert hu_e he_vu
          refine Sym2.ind (fun a b he_vu hu_e hv_e ↦ ?_) e'
          rw [Sym2.mem_iff] at hu_e hv_e
          rcases hv_e with rfl | rfl <;> rcases hu_e with rfl | rfl
          · exact hvu' rfl
          · exact he_vu rfl
          · exact he_vu Sym2.eq_swap
          · exact hvu' rfl
        obtain ⟨p, hp, hep⟩ := hmain hu' hv' hvu'.symm hv_not_e
        exact ⟨p.reverse, hp.reverse, by rw [Walk.edges_reverse, List.mem_reverse]; exact hep⟩
      · exact hmain hv' hu' hvu' hu_e

end PaperLib.PlanarHamiltonian
