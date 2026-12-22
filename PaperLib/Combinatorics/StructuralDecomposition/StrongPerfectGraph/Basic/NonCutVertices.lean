/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.TypeStar

/-!
# Two non-cut vertices of a connected set

A connected set with at least two vertices has two vertices whose removal leaves it connected. This
file proves this with distances, not trees. Fix a root and take a vertex farthest from it. Removing
it keeps the set connected, since every other vertex reaches the root by a shortest path that avoids
it. The same fact for anticonnected sets follows in the complement.

## Main results

* `exists_two_noncut`: two non-cut vertices
* `exists_two_nonanticut`: the version for anticonnected sets

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **A vertex at maximum distance from a root is non-cut.** -/
private theorem connectedSet_sdiff_of_max_dist {S : Set V} (hS : ConnectedSet G S) {r a : ↥S}
    (hmax : ∀ x : ↥S, (G.induce S).dist r x ≤ (G.induce S).dist r a)
    (hra : (r : V) ≠ (a : V)) :
    ConnectedSet G (S \ {(a : V)}) := by
  have hrT : (r : V) ∈ S \ {(a : V)} := ⟨r.property, hra⟩
  -- every vertex other than `a` can be reached from `r` without using `a`
  have key : ∀ (n : ℕ) (x : V) (hxS : x ∈ S) (hxa : x ≠ (a : V)),
      (G.induce S).dist r ⟨x, hxS⟩ ≤ n →
      (G.induce (S \ {(a : V)})).Reachable ⟨(r : V), hrT⟩ ⟨x, ⟨hxS, hxa⟩⟩ := by
    intro n
    induction n with
    | zero =>
        intro x hxS hxa hd
        have h0 : (G.induce S).dist r ⟨x, hxS⟩ = 0 := by omega
        have hxr : (r : ↥S) = ⟨x, hxS⟩ := ((hS r ⟨x, hxS⟩).dist_eq_zero_iff).mp h0
        have hval : (r : V) = x := congrArg Subtype.val hxr
        have : (⟨(r : V), hrT⟩ : ↥(S \ {(a : V)})) = ⟨x, ⟨hxS, hxa⟩⟩ := Subtype.ext hval
        rw [this]
    | succ m ih =>
        intro x hxS hxa hd
        by_cases h0 : (G.induce S).dist r ⟨x, hxS⟩ = 0
        · have hxr : (r : ↥S) = ⟨x, hxS⟩ := ((hS r ⟨x, hxS⟩).dist_eq_zero_iff).mp h0
          have hval : (r : V) = x := congrArg Subtype.val hxr
          have : (⟨(r : V), hrT⟩ : ↥(S \ {(a : V)})) = ⟨x, ⟨hxS, hxa⟩⟩ := Subtype.ext hval
          rw [this]
        · obtain ⟨w, hw⟩ := (hS r ⟨x, hxS⟩).exists_walk_length_eq_dist
          set d := (G.induce S).dist r ⟨x, hxS⟩ with hdef
          have hd1 : 1 ≤ d := by omega
          have hklt : d - 1 < w.length := by omega
          have hadj := w.adj_getVert_succ hklt
          have hk1 : (d - 1) + 1 = w.length := by omega
          have hend : w.getVert ((d - 1) + 1) = ⟨x, hxS⟩ := by
            rw [hk1]; exact w.getVert_length
          have hdy : (G.induce S).dist r (w.getVert (d - 1)) ≤ d - 1 := by
            have h := SimpleGraph.dist_le (w.take (d - 1))
            rw [SimpleGraph.Walk.take_length] at h
            omega
          have hya : ((w.getVert (d - 1) : ↥S) : V) ≠ (a : V) := by
            intro he
            have : (w.getVert (d - 1) : ↥S) = a := Subtype.ext he
            rw [this] at hdy
            have := hmax ⟨x, hxS⟩
            omega
          have hreach := ih ((w.getVert (d - 1) : ↥S) : V) (w.getVert (d - 1)).property hya
            (le_trans hdy (by omega))
          refine hreach.trans (SimpleGraph.Adj.reachable ?_)
          rw [SimpleGraph.induce_adj]
          have : G.Adj ((w.getVert (d - 1) : ↥S) : V) ((w.getVert ((d - 1) + 1) : ↥S) : V) := hadj
          rw [hend] at this
          exact this
  intro p q
  have hp : (G.induce (S \ {(a : V)})).Reachable ⟨(r : V), hrT⟩ p := by
    have := key ((G.induce S).dist r ⟨(p : V), p.property.1⟩) (p : V) p.property.1 p.property.2
        le_rfl
    convert this using 2
  have hq : (G.induce (S \ {(a : V)})).Reachable ⟨(r : V), hrT⟩ q := by
    have := key ((G.induce S).dist r ⟨(q : V), q.property.1⟩) (q : V) q.property.1 q.property.2
        le_rfl
    convert this using 2
  exact hp.symm.trans hq

/-- **Two non-cut vertices.**  A connected set with more than one vertex has two distinct
vertices whose removal leaves it connected. -/
theorem exists_two_noncut [Finite V] {S : Set V} (hS : ConnectedSet G S)
    (hns : ¬ S.Subsingleton) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      ConnectedSet G (S \ {a}) ∧ ConnectedSet G (S \ {b}) := by
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy⟩ := Set.not_subsingleton_iff.mp hns
  have : Nonempty ↥S := ⟨⟨x₀, hx₀⟩⟩
  set r : ↥S := ⟨x₀, hx₀⟩ with hrdef
  -- the first non-cut vertex: at maximum distance from `r`
  obtain ⟨a, hamax⟩ := Finite.exists_max (fun z : ↥S => (G.induce S).dist r z)
  have hra : (r : V) ≠ (a : V) := by
    intro he
    have hare : (a : ↥S) = r := Subtype.ext he.symm
    have h1 : 0 < (G.induce S).dist r ⟨y₀, hy₀⟩ :=
      (hS r ⟨y₀, hy₀⟩).pos_dist_of_ne (by
        intro hcon
        exact hxy (congrArg Subtype.val hcon))
    have h2 := hamax ⟨y₀, hy₀⟩
    rw [hare] at h2
    simp only [SimpleGraph.dist_self] at h2
    omega
  have h1 : ConnectedSet G (S \ {(a : V)}) := connectedSet_sdiff_of_max_dist hS hamax hra
  -- the second: at maximum distance from `a`
  obtain ⟨b, hbmax⟩ := Finite.exists_max (fun z : ↥S => (G.induce S).dist a z)
  have hab : (a : V) ≠ (b : V) := by
    intro he
    have hbae : (b : ↥S) = a := Subtype.ext he.symm
    have h1' : 0 < (G.induce S).dist a r :=
      (hS a r).pos_dist_of_ne (by
        intro hcon
        exact hra (congrArg Subtype.val hcon).symm)
    have h2 := hbmax r
    rw [hbae] at h2
    simp only [SimpleGraph.dist_self] at h2
    omega
  have h2 : ConnectedSet G (S \ {(b : V)}) := connectedSet_sdiff_of_max_dist hS hbmax hab
  exact ⟨(a : V), a.property, (b : V), b.property, hab, h1, h2⟩

/-- An anticonnected set with more than one vertex has two distinct vertices whose removal leaves it
anticonnected. -/
theorem exists_two_nonanticut [Finite V] {S : Set V} (hS : AnticonnectedSet G S)
    (hns : ¬ S.Subsingleton) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      AnticonnectedSet G (S \ {a}) ∧ AnticonnectedSet G (S \ {b}) :=
  exists_two_noncut (G := Gᶜ) hS hns

end PaperLib.PerfectGraph
