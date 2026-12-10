/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.CyclicallyThreeConnected
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchFreeSide
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchVerticesReachable
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.DegenerateK4.NoCrossTrack
import Mathlib.Tactic.TypeStar

/-!
# Connectivity tools for a window

This file gives three general facts used to show that parts of `H` stay connected after a stretch of
a branch is removed. A connection can be moved along a map that collapses a deleted region to one
vertex. Two branches that share two vertices have the same edges. Deleting two vertices leaves one
connected piece, plus possibly a set that lies inside a single branch.

## Main results

* `rchIn_map`: connections move along a map that collapses a region
* `trackEdges_eq_of_two_common`: two branches sharing two vertices have the same edges
* `exists_exceptional`: deleting two vertices leaves one connected piece and a part of one branch

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ### Transporting a connection along a collapsing map -/

omit [Fintype W] [DecidableEq W] in
/-- Transporting a walk in `H` along a collapsing map produces a reachable pair in `G`. -/
private theorem rchIn_map_walk {H G : SimpleGraph W} {A Y : Set W} (π : W → W)
    (hmem : ∀ t ∈ A, π t ∈ Y)
    (hstep : ∀ c ∈ A, ∀ t ∈ A, H.Adj c t → π c = π t ∨ G.Adj (π c) (π t)) :
    ∀ {a b : W} (p : H.Walk a b), (∀ t ∈ p.support, t ∈ A) → ReachableIn G Y (π a) (π b) := by
  intro a b p
  induction p with
  | nil => intro hp; exact ReachableIn.refl (hmem _ (hp _ (by simp)))
  | @cons u v w hadj q ih =>
      intro hp
      have hsub : ∀ t ∈ q.support, t ∈ A := by
        intro t ht
        exact hp t (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ ht)
      have hu : u ∈ A := hp u (by simp)
      have hv : v ∈ A := hsub v q.start_mem_support
      have hrest : ReachableIn G Y (π v) (π w) := ih hsub
      rcases hstep u hu v hv hadj with heq | hadjG
      · rw [heq]; exact hrest
      · exact (ReachableIn.of_adj (hmem u hu) (hmem v hv) hadjG).trans hrest

omit [DecidableEq W] [Fintype W] in
/-- **Collapsing the deleted region.**  If `π` maps the surviving set `A` of `H` into `Y` and
sends every edge of `H` inside `A` either to a point or to an edge of `G`, then a connection
inside `A` becomes a connection of `G` inside `Y`. -/
theorem rchIn_map [Finite W] {H G : SimpleGraph W} {A Y : Set W} (π : W → W)
    (hmem : ∀ t ∈ A, π t ∈ Y)
    (hstep : ∀ c ∈ A, ∀ t ∈ A, H.Adj c t → π c = π t ∨ G.Adj (π c) (π t))
    {a b : W} (h : ReachableIn H A a b) : ReachableIn G Y (π a) (π b) := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨p, hp⟩ := walk_of_reachableIn h
  exact rchIn_map_walk π hmem hstep p hp

/-! ### A branch is determined by any two of its vertices -/

omit [Fintype W] [DecidableEq W] in
/-- Two names for the same edge of `J` carry the same subdividing track. -/
theorem trackEdges_eq_of_sym2_eq {n : ℕ} {J : SimpleGraph (Fin n)} {T : Fin n → Fin n → List W}
    (hrev : ∀ u v : Fin n, J.Adj u v → T v u = (T u v).reverse)
    {u v u' v' : Fin n} (huv : J.Adj u v) (h : s(u, v) = s(u', v')) :
    trackEdges (T u' v') = trackEdges (T u v) := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [hrev _ _ huv, trackEdges_reverse]

/-- Two distinct vertices that each equal `p` or `q` determine the unordered pair `s(p, q)`. -/
private theorem sym2_eq_of_pair {α : Type*} {x y p q : α} (hxy : x ≠ y)
    (hx : x = p ∨ x = q) (hy : y = p ∨ y = q) : s(p, q) = s(x, y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

omit [Fintype W] [DecidableEq W] in
/-- A vertex of a track lies on every track with the same edges. -/
theorem mem_of_trackEdges_eq {q t : List W} (h2 : 2 ≤ q.length)
    (hE : trackEdges q = trackEdges t) {x : W} (hx : x ∈ q) : x ∈ t := by
  obtain ⟨i, hi, hor⟩ := exists_edge_of_mem
      h2 hx
  have he : s(q[i]'(by omega), q[i + 1]'hi) ∈ trackEdges t := by
    rw [← hE]; exact ⟨i, hi, rfl⟩
  have hmem := mem_of_mem_trackEdges he
  rcases hor with h | h
  · rw [h]; exact hmem.1
  · rw [h]; exact hmem.2

omit [DecidableEq W] [Fintype W] in
/-- In a cyclically 3-connected graph, two branches that share two distinct vertices have the same
edges. So there is only one branch through two given vertices. -/
theorem trackEdges_eq_of_two_common [Finite W] {H : SimpleGraph W}
    (hc3 : CyclicallyThreeConnected H)
    {q q' : List W} (hq : IsBranch H q) (hq' : IsBranch H q')
    (hq2 : 2 ≤ q.length) (hq2' : 2 ≤ q'.length)
    {x y : W} (hxy : x ≠ y) (hxq : x ∈ q) (hyq : y ∈ q) (hxq' : x ∈ q') (hyq' : y ∈ q') :
    trackEdges q = trackEdges q' := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨n, J, hJ, hsub⟩ := hc3
  obtain ⟨ι, T, hS⟩ := hsub
  have hdeg : ∀ u : Fin n, 3 ≤ (J.neighborSet u).ncard :=
    three_le_degree_of_three_connected J hJ
  obtain ⟨u, v, huv, hE⟩ :=
    exists_trackEdges_eq_of_isBranch
      hS.inj hS.track hS.len hS.rev hS.disj hS.new hS.cover hS.edges hdeg hq hq2
  obtain ⟨c, d, hcd, hE'⟩ :=
    exists_trackEdges_eq_of_isBranch
      hS.inj hS.track hS.len hS.rev hS.disj hS.new hS.cover hS.edges hdeg hq' hq2'
  have hxT : x ∈ T u v := mem_of_trackEdges_eq hq2 hE hxq
  have hyT : y ∈ T u v := mem_of_trackEdges_eq hq2 hE hyq
  have hxT' : x ∈ T c d := mem_of_trackEdges_eq hq2' hE' hxq'
  have hyT' : y ∈ T c d := mem_of_trackEdges_eq hq2' hE' hyq'
  have hsame : s(u, v) = s(c, d) := by
    by_contra hne
    -- neither `x` nor `y` is interior to either track
    have hends : ∀ {z : W}, z ∈ T u v → z ∈ T c d →
        (z = ι u ∨ z = ι v) ∧ (z = ι c ∨ z = ι d) := by
      intro z hz hz'
      have hnint : z ∉ trackInterior (T u v) := fun hc => hS.disj u v c d huv hcd hne z hc hz'
      have hnint' : z ∉ trackInterior (T c d) := fun hc =>
        hS.disj c d u v hcd huv (Ne.symm hne) z hc hz
      exact ⟨mem_ends_of_mem
          (hS.track u v huv).2.1 (hS.track u v huv).2.2 hz hnint,
        mem_ends_of_mem
          (hS.track c d hcd).2.1 (hS.track c d hcd).2.2 hz' hnint'⟩
    obtain ⟨hx1, hx2⟩ := hends hxT hxT'
    obtain ⟨hy1, hy2⟩ := hends hyT hyT'
    have h1 : s(ι u, ι v) = s(x, y) := sym2_eq_of_pair hxy hx1 hy1
    have h2 : s(ι c, ι d) = s(x, y) := sym2_eq_of_pair hxy hx2 hy2
    apply hne
    rcases Sym2.eq_iff.mp (h1.trans h2.symm) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨hS.inj e1, hS.inj e2⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨hS.inj e1, hS.inj e2⟩)
  rw [hE, hE',
    trackEdges_eq_of_sym2_eq hS.rev huv hsame]

/-! ### The exceptional piece after deleting two vertices -/

omit [DecidableEq W] [Fintype W] in
/-- Delete two vertices `x, y` of a cyclically 3-connected graph. There is a set `E` of remaining
vertices with no branch-vertex and no remaining neighbours outside `E`, such that all other
remaining vertices are joined by paths avoiding `x` and `y`. If `E` is nonempty, then `E` together
with `x` and `y` lies in a single branch. -/
theorem exists_exceptional [Finite W] {H : SimpleGraph W} (hc3 : CyclicallyThreeConnected H)
    (x y : W) :
    ∃ E : Set W,
      E ⊆ ({x, y} : Set W)ᶜ ∧
      (∀ e ∈ E, ∀ w ∈ ({x, y} : Set W)ᶜ, H.Adj e w → w ∈ E) ∧
      (∀ e ∈ E, e ∉ branchVertices H) ∧
      (∀ a ∈ ({x, y} : Set W)ᶜ \ E, ∀ b ∈ ({x, y} : Set W)ᶜ \ E,
        ReachableIn H (({x, y} : Set W)ᶜ) a b) ∧
      (E.Nonempty → ∃ q : List W, IsBranch H q ∧
        E ∪ ({x, y} : Set W) ⊆ {v : W | v ∈ q}) := by
  have := Fintype.ofFinite W
  classical
  set S : Set W := ({x, y} : Set W)ᶜ with hSdef
  set K : Set W := {w : W | ∃ hw : w ∈ S, ∃ b ∈ branchVertices H, ReachableIn H S w b} with hKdef
  have hcl : ∀ e ∈ S \ K, ∀ w ∈ S, H.Adj e w → w ∈ S \ K := by
    rintro e ⟨heS, heK⟩ w hwS hadj
    refine ⟨hwS, ?_⟩
    rintro ⟨-, b, hb, hwb⟩
    exact heK ⟨heS, b, hb, (ReachableIn.of_adj heS hwS hadj).trans hwb⟩
  have hnb : ∀ e ∈ S \ K, e ∉ branchVertices H := by
    rintro e ⟨heS, heK⟩ hbv
    exact heK ⟨heS, e, hbv, ReachableIn.refl heS⟩
  refine ⟨S \ K, Set.sdiff_subset, hcl, hnb, ?_, ?_⟩
  · -- everything outside `E` is joined
    rintro a ⟨haS, haE⟩ b ⟨hbS, hbE⟩
    have haK : a ∈ K := by
      by_contra hc
      exact haE ⟨haS, hc⟩
    have hbK : b ∈ K := by
      by_contra hc
      exact hbE ⟨hbS, hc⟩
    obtain ⟨-, ba, hba, hab⟩ := haK
    obtain ⟨-, bb, hbb, hbbr⟩ := hbK
    exact hab.trans
      ((branch_rchIn_compl_pair hc3 hba hbb
        hab.mem_right hbbr.mem_right).trans hbbr.symm)
  · intro hne
    have hcard : ({x, y} : Set W).ncard ≤ 2 := by
      have h1 := Set.ncard_insert_le x ({y} : Set W)
      have h2 : ({y} : Set W).ncard = 1 := Set.ncard_singleton y
      omega
    obtain ⟨q, hq, hsub, -⟩ :=
      branchless_side_contained H hc3
        ({x, y} : Set W) (S \ K) hcard hne Set.sdiff_subset hcl hnb
    exact ⟨q, hq, hsub⟩

end PaperLib.PerfectGraph
