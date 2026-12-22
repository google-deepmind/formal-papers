/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM20.Assembled
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Minor.Basic

/-!
# The graph minor theorem for simple graphs

The proof of the graph minor theorem in this directory is about graphs `Graph α β`, which may have
loops and parallel edges, with the minor relation `PaperLib.GraphMinor.IsIsoMinor`. This file
turns it into the form used in the rest of `PaperLib`: in every sequence of finite simple graphs
`SimpleGraph (Fin n)` some term is a minor (`SimpleGraph.IsMinor`) of a later term.

A simple graph on `Fin n` becomes a graph on the vertices `0, …, n - 1` of `ℕ` with an edge
`s(a, b)` for each adjacent pair. A model of one such graph in another (Graph Minors IV, Section 7,
conditions (i)–(iv)) gives branch sets by pulling the sets of the model back along `Fin.val`.

## Main results

* `PaperLib.GraphMinor.exists_isMinor_of_seq_fin`: every sequence of finite simple graphs has
  indices `i < j` such that the `i`-th graph is a minor of the `j`-th.
-/

public section

namespace PaperLib.GraphMinor

open Graph

/-- A simple graph on `Fin n` as a graph on `ℕ` with vertex set `{0, …, n - 1}`. -/
private def ofFin {n : ℕ} (G : SimpleGraph (Fin n)) : Graph ℕ (Sym2 ℕ) where
  vertexSet := {v | v < n}
  IsLink e x y := e = s(x, y) ∧ ∃ (hx : x < n) (hy : y < n), G.Adj ⟨x, hx⟩ ⟨y, hy⟩
  isLink_symm _ _ := ⟨fun _ _ ⟨he, hx, hy, hadj⟩ ↦ ⟨he.trans Sym2.eq_swap, hy, hx, hadj.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h h' := by
    rw [h.1, Sym2.eq_iff] at h'
    rcases h'.1 with ⟨hxv, -⟩ | ⟨hxw, -⟩
    · exact Or.inl hxv
    · exact Or.inr hxw
  left_mem_of_isLink _ _ _ h := h.2.1

private theorem finite_vertexSet_ofFin {n : ℕ} (G : SimpleGraph (Fin n)) : V(ofFin G).Finite :=
  Set.finite_lt_nat n

private theorem finite_edgeSet_ofFin {n : ℕ} (G : SimpleGraph (Fin n)) : E(ofFin G).Finite := by
  refine (Set.finite_range fun p : Fin n × Fin n ↦ s(p.1.val, p.2.val)).subset ?_
  rintro e ⟨x, y, he, hx, hy, -⟩
  exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), he.symm⟩

/-- A relation whose steps are edges of `G` between vertices of `S` (as natural numbers) moves
only inside the subgraph of `G` induced on `S`. -/
private theorem reachable_of_reflTransGen {n : ℕ} {G : SimpleGraph (Fin n)} {S : Set ℕ}
    {r : ℕ → ℕ → Prop}
    (hr : ∀ x y, r x y → ∃ (hx : x < n) (hy : y < n), y ∈ S ∧ G.Adj ⟨x, hx⟩ ⟨y, hy⟩)
    {a : Fin n} (ha : a.val ∈ S) {y : ℕ} (h : Relation.ReflTransGen r a.val y) :
    ∃ (hy : y < n) (hyS : y ∈ S),
      (G.induce (Fin.val ⁻¹' S)).Reachable ⟨a, ha⟩ ⟨⟨y, hy⟩, hyS⟩ := by
  induction h with
  | refl => exact ⟨a.isLt, ha, .refl _⟩
  | tail _ hbc ih =>
    obtain ⟨hb, hbS, hreach⟩ := ih
    obtain ⟨hb', hc, hcS, hadj⟩ := hr _ _ hbc
    have hadj' : (G.induce (Fin.val ⁻¹' S)).Adj ⟨⟨_, hb⟩, hbS⟩ ⟨⟨_, hc⟩, hcS⟩ := hadj
    exact ⟨hc, hcS, hreach.trans hadj'.reachable⟩

/-- A model of `ofFin H` in `ofFin G` gives a minor model of `H` in `G`: the branch set of `u` is
the set of vertices of `G` whose values lie in the set of the model for `u`. -/
private theorem isMinor_of_isMinorModel {m n : ℕ} {H : SimpleGraph (Fin m)}
    {G : SimpleGraph (Fin n)} {ηv : ℕ → Set ℕ} {ηe : Sym2 ℕ → Sym2 ℕ}
    (h : IsMinorModel (ofFin H) (ofFin G) ηv ηe) : SimpleGraph.IsMinor H G := by
  have hdis : ∀ u v : Fin m, u ≠ v → Disjoint (ηv u.val) (ηv v.val) := fun u v huv ↦
    h.vertex_disjoint u.val u.isLt v.val v.isLt (Fin.val_injective.ne huv)
  refine ⟨fun u ↦ Fin.val ⁻¹' ηv u.val, fun u ↦ ?_, fun u ↦ ?_,
    fun u v huv ↦ (hdis u v huv).preimage Fin.val, fun u v hadj ↦ ?_⟩
  · -- (i): the set of the model for `u` is nonempty and lies in `{0, …, n - 1}`.
    obtain ⟨x, hx⟩ := h.vertex_nonempty u.val u.isLt
    exact ⟨⟨x, h.vertex_subset u.val u.isLt hx⟩, hx⟩
  · -- (iv): the set of the model for `u` is the vertex set of a connected subgraph of `G`.
    obtain ⟨K, hK, hVK, hx0, hpath⟩ := h.connected u.val u.isLt
    have hr : ∀ x y, K.Adj x y →
        ∃ (hx : x < n) (hy : y < n), y ∈ ηv u.val ∧ G.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hxy
      obtain ⟨e, -, hx, hy, hadj⟩ := hxy.mono (hK.trans deleteEdges_le)
      exact ⟨hx, hy, hVK ▸ hxy.right_mem, hadj⟩
    obtain ⟨x0, hx0⟩ := hx0
    rw [hVK] at hx0
    have : Nonempty (Fin.val ⁻¹' ηv u.val : Set (Fin n)) :=
      ⟨⟨⟨x0, h.vertex_subset u.val u.isLt hx0⟩, hx0⟩⟩
    refine SimpleGraph.Connected.mk fun a b ↦ ?_
    have ha : a.val.val ∈ ηv u.val := a.property
    have hb : b.val.val ∈ ηv u.val := b.property
    have hab := hpath _ (hVK ▸ ha) _ (hVK ▸ hb)
    obtain ⟨_, _, hreach⟩ := reachable_of_reflTransGen hr ha hab
    exact hreach
  · -- (iii): the edge of the model for the edge `uv` of `H` joins the sets for `u` and `v`.
    have he : s(u.val, v.val) ∈ E(ofFin H) := ⟨u.val, v.val, rfl, u.isLt, v.isLt, hadj⟩
    obtain ⟨x, hxu, z, hez, hxn, hzn, hxz⟩ :=
      (h.inc_iff u.val u.isLt _ he).mp ⟨v.val, rfl, u.isLt, v.isLt, hadj⟩
    obtain ⟨y, hyv, w, hew, -, -, -⟩ :=
      (h.inc_iff v.val v.isLt _ he).mp ⟨u.val, Sym2.eq_swap, v.isLt, u.isLt, hadj.symm⟩
    have hxy : x ≠ y := fun hxy ↦
      Set.disjoint_left.mp (hdis u v hadj.ne) hxu (hxy ▸ hyv)
    rw [hez, Sym2.eq_iff] at hew
    rcases hew with ⟨hxy', -⟩ | ⟨-, hzy⟩
    · exact absurd hxy' hxy
    · subst hzy
      exact ⟨⟨x, hxn⟩, hxu, ⟨z, hzn⟩, hyv, hxz⟩

/-- **The graph minor theorem for finite simple graphs** (Graph Minors XX, (1.1)): in every
sequence of finite simple graphs there are indices `i < j` such that the `i`-th graph is a minor
of the `j`-th. -/
theorem exists_isMinor_of_seq_fin (f : ℕ → Σ n : ℕ, SimpleGraph (Fin n)) :
    ∃ i j, i < j ∧ SimpleGraph.IsMinor (f i).2 (f j).2 := by
  obtain ⟨i, j, hij, hmin⟩ := GM20.graph_minor_theorem_assembled (fun k ↦ ofFin (f k).2)
    (fun k ↦ finite_vertexSet_ofFin (f k).2) (fun k ↦ finite_edgeSet_ofFin (f k).2)
  obtain ⟨ηv, ηe, h⟩ := exists_isMinorModel_of_isIsoMinor (finite_vertexSet_ofFin (f j).2)
    (finite_edgeSet_ofFin (f j).2) hmin
  exact ⟨i, j, hij, isMinor_of_isMinorModel h⟩

end PaperLib.GraphMinor
