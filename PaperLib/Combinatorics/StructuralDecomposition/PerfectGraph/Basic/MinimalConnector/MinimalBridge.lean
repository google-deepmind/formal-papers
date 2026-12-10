/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import Mathlib.Tactic.TypeStar

/-!
# A minimal bridge meets one side at one vertex

Let `F` be a connected set avoiding `Z` with a neighbour in `S` and a neighbour in `T`, and minimal
with these properties. This file shows that at most one vertex of `F` has a neighbour in `T`. If two
did, then a path inside `F` from a vertex with a neighbour in `S` would reach one of them first, and
its vertices would form a smaller set with the same properties.

## Main results

* `t_attachment_vertices_subsingleton_of_minimal_bridge`: the attachment is a single vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Rewriting the *index* of a `getElem` is a motive error; this is the usable form. -/
private theorem gidx {W : Type*} (q : List W) {a b : ℕ} (h : a = b)
    (ha : a < q.length) (hb : b < q.length) : q[a]'ha = q[b]'hb := by
  subst h; rfl

omit [DecidableEq V] [Fintype V] in
/-- **At most one vertex of a minimal bridge has a neighbour in `T`.**

`F` is connected, avoids `Z`, has a neighbour in `S`, and is minimal among the subsets of `F`
with those three properties that also have a neighbour in `T`.  Then the vertices of `F` with a
neighbour in `T` form a subsingleton.

This is the general form of the minimality argument for `F`: if
two distinct vertices of `F` both had a neighbour in `T`, the initial segment of a path through
one of them would be a smaller admissible set. -/
theorem t_attachment_vertices_subsingleton_of_minimal_bridge
    (S T F Z : Set V)
    (hFconn : ConnectedSet G F)
    (hFZ : ∀ x ∈ F, x ∉ Z)
    (hSF : ∃ s ∈ S, ∃ f ∈ F, G.Adj s f)
    (hmin : ∀ F' : Set V, F' ⊆ F → F' ≠ F → ConnectedSet G F' →
      (∀ x ∈ F', x ∉ Z) → (∃ s ∈ S, ∃ f ∈ F', G.Adj s f) →
      (∃ t ∈ T, ∃ f ∈ F', G.Adj t f) → False) :
    {f : V | f ∈ F ∧ ∃ t ∈ T, G.Adj t f}.Subsingleton := by
  classical
  rintro f₁ ⟨hf₁F, t₁, ht₁, ht₁f₁⟩ f₂ ⟨hf₂F, t₂, ht₂, ht₂f₂⟩
  by_contra hne
  obtain ⟨s, hs, a, haF, hsa⟩ := hSF
  obtain ⟨p, hp, hpF⟩ :=
    exists_isPathFrom_of_connected hFconn haF hf₁F
  have hpos : 0 < p.length := path_length_pos hp.1
  have hnd : p.Nodup := path_nodup hp.1
  have h0 : p[0]'hpos = a := getElem_zero_of_head? hp.2.1 hpos
  have hlast : p[p.length - 1]'(by omega) = f₁ :=
    getElem_last_of_getLast? hp.2.2 hpos
  have hamem : a ∈ p := by rw [← h0]; exact List.getElem_mem _
  have hf₁mem : f₁ ∈ p := by rw [← hlast]; exact List.getElem_mem _
  -- the whole path is `F`, by minimality
  have hpall : {x : V | x ∈ p} = F := by
    by_contra hcontra
    exact hmin {x : V | x ∈ p} (fun x hx => hpF x hx) hcontra
      (connectedSet_setOf_mem_of_isPathList hp.1)
      (fun x hx => hFZ x (hpF x hx)) ⟨s, hs, a, hamem, hsa⟩ ⟨t₁, ht₁, f₁, hf₁mem, ht₁f₁⟩
  -- `f₂` occurs on the path, strictly before its last vertex
  have hf₂mem : f₂ ∈ p := by
    have : f₂ ∈ {x : V | x ∈ p} := by rw [hpall]; exact hf₂F
    exact this
  obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hf₂mem
  have hilt : i < p.length - 1 := by
    rcases Nat.lt_or_ge i (p.length - 1) with h | h
    · exact h
    · exfalso
      have hieq : i = p.length - 1 := by omega
      have hstep := gidx p hieq hi (show p.length - 1 < p.length by omega)
      exact hne (((hpi.symm.trans hstep).trans hlast).symm)
  -- the initial segment of `p` ending at `f₂` is a strictly smaller admissible set
  set p' : List V := p.take (i + 1) with hp'
  have hp'len : p'.length = i + 1 := by
    simp only [hp', List.length_take]; omega
  have hp'path : IsPathList G p' := isPathList_take hp.1 (by omega)
  have hp'sub : ∀ x ∈ p', x ∈ p := fun x hx => (List.take_sublist (i + 1) p).mem hx
  have hamem' : a ∈ p' := by
    have : p'[0]'(by omega) = p[0]'hpos := by simp [hp']
    rw [← h0, ← this]
    exact List.getElem_mem _
  have hf₂mem' : f₂ ∈ p' := by
    have : p'[i]'(by omega) = p[i]'hi := by simp [hp']
    rw [← hpi, ← this]
    exact List.getElem_mem _
  have hf₁not : f₁ ∉ p' := by
    intro hmem
    obtain ⟨j, hj, hpj⟩ := List.mem_iff_getElem.mp hmem
    have hjp : p[j]'(by omega) = f₁ := by
      have : p'[j]'hj = p[j]'(by omega) := by simp [hp']
      rw [← this]; exact hpj
    have hjeq : j = p.length - 1 :=
      (List.Nodup.getElem_inj_iff hnd).mp (hjp.trans hlast.symm)
    omega
  refine hmin {x : V | x ∈ p'} (fun x hx => hpF x (hp'sub x hx)) ?_
    (connectedSet_setOf_mem_of_isPathList hp'path)
    (fun x hx => hFZ x (hpF x (hp'sub x hx)))
    ⟨s, hs, a, hamem', hsa⟩ ⟨t₂, ht₂, f₂, hf₂mem', ht₂f₂⟩
  intro hEq
  apply hf₁not
  have : f₁ ∈ {x : V | x ∈ p'} := by rw [hEq]; exact hf₁F
  exact this

end PaperLib.PerfectGraph
