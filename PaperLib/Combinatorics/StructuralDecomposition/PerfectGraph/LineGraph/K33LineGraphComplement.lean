/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import PaperLib.Combinatorics.ErdosHajnal.Basic
import Mathlib.Tactic.TypeStar

/-!
# The line graph of `K₃,₃` is self-complementary

The line graph of `K₃,₃` is the `3 × 3` rook's graph, where two cells are adjacent if they share a
row or a column. Its complement is again a rook's graph, after a shear of the board. This file
proves that the line graph of `K₃,₃` is isomorphic to its complement. So a graph with no induced
copy of it has a complement with no induced copy either.

## Main definitions

* `K33`: the graph `K₃,₃`
* `k33CellEdge`: the edge of `K₃,₃` for a cell of the board
* `k33CellEdgeSet`: that edge as an element of the edge set
* `RookAdj`: the rook's move relation
* `rook33`: the `3 × 3` rook's graph

## Main results

* `no_L33_induced_compl`: no induced copy in the complement

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-! ### `K₃,₃` and its nine edges -/

/-- `K₃,₃`, i.e. Mathlib's `completeBipartiteGraph (Fin 3) (Fin 3)`, on `Fin 3 ⊕ Fin 3`. -/
abbrev K33 : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)

/-- Mathlib does not register this; `decide` needs it (and, through
`SimpleGraph.fintypeEdgeSet`, so does `Fintype ↥K33.edgeSet`).

Written with `inferInstanceAs` rather than `by simp; infer_instance` on purpose: the latter
produces an `Eq.mpr` cast, which the kernel cannot reduce, and every `decide` below would get
stuck on it. -/
instance instDecidableK33Adj : DecidableRel K33.Adj := fun v w =>
  inferInstanceAs (Decidable ((v.isLeft ∧ w.isRight) ∨ (v.isRight ∧ w.isLeft)))

/-- The edge `xᵢyⱼ` of `K₃,₃` for the cell `(i, j)`. -/
@[expose] def k33CellEdge (p : Fin 3 × Fin 3) : Sym2 (Fin 3 ⊕ Fin 3) := s(Sum.inl p.1, Sum.inr p.2)

/-- The edge for a cell is an edge of `K₃,₃`. -/
theorem k33CellEdge_mem (p : Fin 3 × Fin 3) : k33CellEdge p ∈ K33.edgeSet := by revert p; decide

/-- The edge for a cell, as a vertex of the line graph of `K₃,₃`. -/
@[expose] def k33CellEdgeSet (p : Fin 3 × Fin 3) : K33.edgeSet := ⟨k33CellEdge p, k33CellEdge_mem p⟩

private theorem psiE_inj : Function.Injective k33CellEdgeSet := by decide

private theorem psiE_bij : Function.Bijective k33CellEdgeSet :=
  (Fintype.bijective_iff_injective_and_card k33CellEdgeSet).mpr ⟨psiE_inj, by decide⟩

/-! ### The `3 × 3` rook's graph -/

/-- Two distinct cells of a `3 × 3` board are a rook's move apart if they share a row or a column.
-/
@[expose] def RookAdj (p q : Fin 3 × Fin 3) : Prop := p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)

instance instDecidableRookAdj : DecidableRel RookAdj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The `3 × 3` rook's graph. -/
@[expose] def rook33 : SimpleGraph (Fin 3 × Fin 3) where
  Adj := RookAdj
  symm := by
    refine ⟨?_⟩
    intro p q h
    exact ⟨h.1.symm, h.2.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)⟩
  loopless := ⟨by decide⟩

instance instDecidableRook33Adj : DecidableRel rook33.Adj := inferInstanceAs (DecidableRel RookAdj)

/-- Two cells are adjacent in the rook's graph exactly when they are distinct and share a row or a
column. -/
theorem rook33_adj_iff (p q : Fin 3 × Fin 3) :
    rook33.Adj p q ↔ p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2) := Iff.rfl

/-- Two vertices are adjacent in the complement of the rook's graph when they differ in both
coordinates. -/
private theorem rook33_compl_adj_iff (p q : Fin 3 × Fin 3) :
    rook33ᶜ.Adj p q ↔ (p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by
  rw [SimpleGraph.compl_adj]
  revert p q
  decide

/-- **The `3 × 3` rook's graph is the line graph of `K₃,₃`.** -/
private noncomputable def rookIsoLine : rook33 ≃g K33.lineGraph where
  toEquiv := Equiv.ofBijective k33CellEdgeSet psiE_bij
  map_rel_iff' := by
    intro p q
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    revert p q
    decide

/-! ### Self-complementarity -/

/-- The invertible `𝔽₃`-linear map `(i, j) ↦ (i + j, i + 2j)` (determinant `2 - 1 = 1`).

It sends the four *rook* directions `(1,0), (2,0), (0,1), (0,2)` to `(1,1), (2,2), (1,2), (2,1)`,
which are exactly the four *non-rook* directions, so it carries `rook33` onto `rook33ᶜ`. -/
private def shear (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 := (p.1 + p.2, p.1 + 2 * p.2)

private theorem shear_bij : Function.Bijective shear := by decide

/-- **The `3 × 3` rook's graph is self-complementary.** -/
private noncomputable def rookSelfCompl : rook33 ≃g rook33ᶜ where
  toEquiv := Equiv.ofBijective shear shear_bij
  map_rel_iff' := by
    intro p q
    simp only [SimpleGraph.compl_adj]
    revert p q
    decide

/-- **`L(K₃,₃)` is self-complementary.** -/
private noncomputable def l33SelfCompl :
    (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g
      ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph)ᶜ :=
  rookIsoLine.symm.trans (rookSelfCompl.trans (SimpleGraph.Iso.compl rookIsoLine))

/-- The line graph of `K₃,₃` is isomorphic to its complement, stated with `Nonempty`. -/
private theorem lineGraph_K33_self_compl :
    Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g
              ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph)ᶜ) :=
  ⟨l33SelfCompl⟩

/-! ### Moving the complement across an appearance of `L(K₃,₃)`

`SimpleGraph.compl_induce` says `(G|K)ᶜ = Ḡ|K`; combined with self-complementarity it turns an
appearance of `L(K₃,₃)` in `Ḡ` into one in `G` on the *same* vertex set `K`, and back. -/

variable {V : Type*} {G : SimpleGraph V}

/-- `(Ḡ|K)ᶜ = G|K`. -/
private theorem induce_compl_compl (K : Set V) : (Gᶜ.induce K)ᶜ = G.induce K := by
  rw [← SimpleGraph.compl_induce _ K, compl_compl]

/-- **The engine.**  An induced copy of `L(K₃,₃)` in `Ḡ` on the vertex set `K` gives one in `G`
on the *same* vertex set `K`. -/
private noncomputable def isoInduceOfIsoInduceCompl {K : Set V}
    (e : (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g Gᶜ.induce K) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g G.induce K := by
  have e2 := SimpleGraph.Iso.compl e
  rw [induce_compl_compl] at e2
  exact l33SelfCompl.trans e2

/-- If no induced subgraph of `G` is isomorphic to the line graph of `K₃,₃`, then the same holds for
`Gᶜ`. -/
theorem no_L33_induced_compl
    (h : ¬ ∃ K : Set V,
      Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g G.induce K)) :
    ¬ ∃ K : Set V,
      Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g Gᶜ.induce K) := by
  rintro ⟨K, ⟨e⟩⟩
  exact h ⟨K, ⟨isoInduceOfIsoInduceCompl e⟩⟩

/-- The converse of `no_L33_induced_compl`. -/
private theorem no_L33_induced_of_compl
    (h : ¬ ∃ K : Set V,
      Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g Gᶜ.induce K)) :
    ¬ ∃ K : Set V,
      Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g G.induce K) := by
  have h2 := no_L33_induced_compl (G := Gᶜ) h
  rwa [compl_compl] at h2

/-- The two hypotheses of `no_L33_induced_compl` are in fact equivalent. -/
private theorem exists_L33_induced_compl_iff :
    (∃ K : Set V,
      Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g Gᶜ.induce K)) ↔
    (∃ K : Set V,
      Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ≃g G.induce K)) := by
  constructor
  · intro hh
    by_contra hc
    exact no_L33_induced_compl hc hh
  · intro hh
    by_contra hc
    exact no_L33_induced_of_compl hc hh

/-! #### The same four statements with the isomorphism written the other way round

`PaperLib.PerfectGraph.Types.Classes.InF2` phrases the clause as `Nonempty (G|K ≃g L(K₃,₃))`, so the
primed versions below are the ones that plug into it. -/

/-- `no_L33_induced_compl` in the `G|K ≃g L(K₃,₃)` orientation (the one `InF2` uses). -/
private theorem no_L33_induced_compl'
    (h : ¬ ∃ K : Set V,
      Nonempty (G.induce K ≃g (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph)) :
    ¬ ∃ K : Set V,
      Nonempty (Gᶜ.induce K ≃g (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph) := by
  rintro ⟨K, ⟨e⟩⟩
  refine no_L33_induced_compl (G := G) ?_ ⟨K, ⟨e.symm⟩⟩
  rintro ⟨K', ⟨e'⟩⟩
  exact h ⟨K', ⟨e'.symm⟩⟩

/-- The converse of `no_L33_induced_compl'`. -/
private theorem no_L33_induced_of_compl'
    (h : ¬ ∃ K : Set V,
      Nonempty (Gᶜ.induce K ≃g (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph)) :
    ¬ ∃ K : Set V,
      Nonempty (G.induce K ≃g (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph) := by
  have h2 := no_L33_induced_compl' (G := Gᶜ) h
  rwa [compl_compl] at h2

/-- `exists_L33_induced_compl_iff` in the `G|K ≃g L(K₃,₃)` orientation. -/
private theorem exists_L33_induced_compl_iff' :
    (∃ K : Set V,
      Nonempty (Gᶜ.induce K ≃g (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph)) ↔
    (∃ K : Set V,
      Nonempty (G.induce K ≃g (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph)) := by
  constructor
  · intro hh
    by_contra hc
    exact no_L33_induced_compl' hc hh
  · intro hh
    by_contra hc
    exact no_L33_induced_of_compl' hc hh

end PaperLib.PerfectGraph
