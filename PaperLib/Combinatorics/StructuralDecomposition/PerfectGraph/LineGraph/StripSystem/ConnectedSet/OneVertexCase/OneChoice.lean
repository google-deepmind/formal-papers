/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.BranchOutcome
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.OneVertexCase.FirstSubcase
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# Attachments on the rungs at one vertex, for one choice

Suppose the attachments `X` of `F` lie in the strips at one vertex `v` of `J`. Let a choice of rungs
form `L(H)`, and suppose the result on paths with nonlocal attachments gives its first subcase, for
a path of `F` and a branch `D` of `H`. This file shows that `D` has an end at `v`. Then, for the
vertex `u₀` of `J` at the other end of `D`, the attachments of `F` on every rung at `v` other than
the one to `u₀` are exactly the vertex in `N v`.

## Main results

* `exists_attachments_iff_mem_N_of_first_subcase`: the attachments on the rungs at `v`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Fintype W]

omit [Fintype U] [DecidableEq V] [Fintype V] [Fintype W] in
/-- Once `{z | z ∈ P} = F` and `a1` is the centre, the attachments on every rung `a1 w` with
`w ≠ a2` are exactly the vertices in `N a1`. -/
private theorem mem_attachments_iff_mem_N_on_rung
    {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}
    (hSN : IsJStripSystem G J S N) {F : Set V}
    {H : SimpleGraph W} {Rchoice : U → U → List V} (hForms : FormsLineGraph G J S N Rchoice H)
    (phi : H.lineGraph ≃g
      G.induce (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ Rchoice a b}))
    {Nc : W → Set V}
    (hNc : ∀ c : W, Nc c =
      {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
        e ∈ incidentEdges H c ∧ x = (↑(phi ⟨e, he⟩) : V)})
    {iota : U → W} {E : U → U → Sym2 W}
    (hEedge : ∀ u v : U, J.Adj u v → E u v ∈ H.edgeSet)
    (hincident : ∀ u : U, incidentEdges H (iota u) = {e : Sym2 W | ∃ v : U, J.Adj u v ∧ e = E u v})
    (hEphi : ∀ (u v : U), J.Adj u v → ∀ (he : E u v ∈ H.edgeSet) (s t : V),
      IsPathFrom G (Rchoice u v) s t → (↑(phi ⟨E u v, he⟩) : V) = s)
    {P : List V} {p1 p2 r1 : V} (hp1F : p1 ∈ F) (hFP : {z : V | z ∈ P} = F)
    {b1 : W} {Rline : List V} {a1 a2 : U}
    (ha12adj : J.Adj a1 a2) (ha1 : iota a1 = b1) (ha1ne2 : a1 ≠ a2)
    (hRlineS : ∀ x ∈ Rline, x ∈ S a1 a2)
    (hcomp1 : ∀ x ∈ Nc b1 \ {r1}, G.Adj p1 x)
    (hall : ∀ x ∈ P, ∀ y ∈
      (⋃ (a : U) (b : U) (_ : J.Adj a b), {t : V | t ∈ Rchoice a b}),
      y ≠ r1 → G.Adj x y →
      (x = p1 ∧ y ∈ Nc b1 \ {r1}) ∨ (x = p2 ∧ y ∈ {t : V | t ∈ Rline} \ {r1}))
    (hstripne : ∀ w : U, J.Adj a1 w → w ≠ a2 → ∀ z ∈ S a1 w, z ≠ r1)
    (hend : ∀ (w : U) (hw : J.Adj a1 w), ∃ s : V, s ∈ Rchoice a1 w ∧ s ∈ S a1 w ∧
      s ∈ N a1 ∧ (↑(phi ⟨E a1 w, hEedge a1 w hw⟩) : V) = s ∧
      (∀ z ∈ Rchoice a1 w, z ∈ N a1 → z = s))
    (hNcmem : ∀ (w : U) (hw : J.Adj a1 w), (↑(phi ⟨E a1 w, hEedge a1 w hw⟩) : V) ∈ Nc b1)
    {w : U} (hvw : J.Adj a1 w) (hwa2 : w ≠ a2) {z : V} (hzR : z ∈ Rchoice a1 w) :
    z ∈ attachments G F (stripSystemVertices J S) ↔ z ∈ N a1 := by
  obtain ⟨-, -, -, -, hsub, -, -⟩ := hForms.1 a1 w hvw
  have hzS : z ∈ S a1 w := hsub z hzR
  have hzne : z ≠ r1 := hstripne w hvw hwa2 z hzS
  constructor
  · rintro ⟨-, f, hfF, hzf⟩
    have hfP : f ∈ P := by rw [← hFP] at hfF; exact hfF
    have hzK : z ∈ (⋃ (a : U) (b : U) (_ : J.Adj a b), {t : V | t ∈ Rchoice a b}) := by
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨a1, w, hvw, hzR⟩
    rcases hall f hfP z hzK hzne hzf.symm with ⟨-, hz1⟩ | ⟨-, hz2⟩
    · obtain ⟨-, -, hzN, -⟩ := exists_strip_of_mem_branch_clique
        G J S N H Rchoice hForms phi iota E hincident hEphi Nc hNc a1 z (by rw [ha1]; exact hz1.1)
      exact hzN
    · exfalso
      have hedge := edge_eq_of_mem_strips hSN hvw ha12adj hzS (hRlineS z hz2.1)
      rcases Sym2.eq_iff.mp hedge with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact hwa2 h2
      · exact ha1ne2 h1
  · intro hzN
    obtain ⟨s0, -, hs0S, -, hs0img, hs0uniq⟩ := hend w hvw
    have hzs0 : z = s0 := hs0uniq z hzR hzN
    have hs0Nc : s0 ∈ Nc b1 := by rw [← hs0img]; exact hNcmem w hvw
    have hadj : G.Adj p1 s0 := hcomp1 s0 ⟨hs0Nc, hstripne w hvw hwa2 s0 hs0S⟩
    rw [hzs0]
    exact ⟨strip_subset_vertices hvw hs0S, p1, hp1F, hadj.symm⟩

omit [Fintype U] [DecidableEq V] [Fintype V] [Fintype W] in
/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, and let `F` be a set such that every
connected subset of `F` whose attachments are not local equals `F`. Suppose the attachments of `F`
lie in the strips at `v`. Let a choice of rungs form `L(H)` through `phi`, and suppose the first
subcase of the branch outcome of the result on paths with nonlocal attachments holds for a path `P`
of `F` from `p1` to `p2` and a branch `q` of `H` from `b1` to `b2`. Then there is a neighbour `u0`
of `v` such that, for every other neighbour `w` of `v`, a vertex of the rung on `vw` is an
attachment of `F` exactly when it lies in `N v`. -/
theorem exists_attachments_iff_mem_N_of_first_subcase [Finite U] [Finite V] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (F : Set V)
    (hFmin : ∀ F1 : Set V, F1 ⊆ F → ConnectedSet G F1 →
      ¬ LocalForStripSystem J S N (attachments G F1 (stripSystemVertices J S)) → F1 = F)
    (v : U)
    (hXv : attachments G F (stripSystemVertices J S) ⊆
      ⋃ (a : U) (_ : J.Adj a v), S a v)
    (H : SimpleGraph W) (Rchoice : U → U → List V)
    (hForms : FormsLineGraph G J S N Rchoice H)
    (phi : H.lineGraph ≃g
      G.induce (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ Rchoice a b}))
    (Nc : W → Set V)
    (hNc : ∀ c : W, Nc c =
      {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
        e ∈ incidentEdges H c ∧ x = (↑(phi ⟨e, he⟩) : V)})
    (P : List V) (p1 p2 : V) (hP : IsPathFrom G P p1 p2) (hPF : ∀ x ∈ P, x ∈ F)
    (b1 b2 : W) (q : List W) (Rline : List V) (r1 r2 : V)
    (hb1 : b1 ∈ branchVertices H) (hb2 : b2 ∈ branchVertices H)
    (hq : IsBranch H q) (hqfrom : IsTrackFrom H q b1 b2)
    (hRimage : {x : V | x ∈ Rline} =
      {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
        e ∈ trackEdges q ∧ x = (↑(phi ⟨e, he⟩) : V)})
    (hr1 : Nc b1 ∩ {x : V | x ∈ Rline} = {r1})
    (hr2 : Nc b2 ∩ {x : V | x ∈ Rline} = {r2})
    (hfirst :
      (∀ x ∈ Nc b1 \ {r1}, G.Adj p1 x) ∧
      (∃ x ∈ {y : V | y ∈ Rline} \ {r1}, G.Adj p2 x) ∧
      (∀ x ∈ P, ∀ y ∈
        (⋃ (a : U) (b : U) (_ : J.Adj a b), {t : V | t ∈ Rchoice a b}),
        y ≠ r1 → G.Adj x y →
        (x = p1 ∧ y ∈ Nc b1 \ {r1}) ∨
        (x = p2 ∧ y ∈ {t : V | t ∈ Rline} \ {r1}))) :
    ∃ u0 : U, J.Adj v u0 ∧
      ∀ w : U, J.Adj v w → w ≠ u0 → ∀ z ∈ Rchoice v w,
        (z ∈ attachments G F (stripSystemVertices J S) ↔ z ∈ N v) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  obtain ⟨hcomp1, ⟨x0, hx0R, hx0adj⟩, hall⟩ := hfirst
  obtain ⟨iota, E, -, hrange, hEedge, hincident, hEinj, hEphi⟩ :=
    exists_rung_end_dictionary_of_iso G J hJ S N hSN H Rchoice hForms phi
  obtain ⟨a1, a2, ha12adj, ha1, ha2, -, -, hRlineS, hRlineU⟩ :=
    branch_ends_dictionary
      G J hJ S N hSN H Rchoice hForms phi Nc hNc iota E hrange hincident hEphi
      b1 b2 q Rline r1 r2 hb1 hb2 hq hqfrom hRimage hr1 hr2
  have hbne : b1 ≠ b2 := branch_ends_ne G J hJ S N H Rchoice hForms b1 b2 q hq hqfrom
  have ha1ne2 : a1 ≠ a2 := fun h => hbne (by rw [← ha1, ← ha2, h])
  have hr1S : r1 ∈ S a1 a2 := hRlineS r1 (hr1.symm.subset rfl).2
  have hp1P : p1 ∈ P := List.mem_of_mem_head? hP.head?_eq
  have hp2P : p2 ∈ P := List.mem_of_getLast? hP.getLast?_eq
  have hp1F : p1 ∈ F := hPF p1 hp1P
  have hcomp1' : ∀ x ∈ {z : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
      e ∈ incidentEdges H (iota a1) ∧ z = (↑(phi ⟨e, he⟩) : V)} \ {r1}, G.Adj p1 x :=
    fun x hx => hcomp1 x (by rw [hNc b1, ← ha1]; exact hx)
  obtain ⟨w1, w1', haw1, haw1', hn1, hm1, hm1'⟩ :=
    two_active_strips_at_branch
      G J hJ S N H Rchoice hForms phi iota E hEedge hincident hEinj hEphi F p1 hp1F a1 r1 hcomp1'
  have ha1v : a1 = v :=
    eq_common_center_of_two_active G J S N hSN _ v a1 w1 w1' hXv haw1 haw1' hn1 hm1 hm1'
  subst ha1v
  refine ⟨a2, ha12adj, ?_⟩
  obtain ⟨w0, hw0mem⟩ : (J.neighborSet a1 \ {a2}).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]
    have := two_le_ncard_diff (a := a2) (three_le_degree_of_three_connected J hJ a1)
    omega
  have haw0 : J.Adj a1 w0 := hw0mem.1
  have hw0a2 : w0 ≠ a2 := hw0mem.2
  have hstripne : ∀ w : U, J.Adj a1 w → w ≠ a2 → ∀ z ∈ S a1 w, z ≠ r1 := by
    intro w hw hwa2 z hz hcon
    rcases Sym2.eq_iff.mp (edge_eq_of_mem_strips hSN hw ha12adj (hcon ▸ hz) hr1S) with
      ⟨-, h2⟩ | ⟨h1, -⟩
    · exact hwa2 h2
    · exact ha1ne2 h1
  have hend : ∀ (w : U) (hw : J.Adj a1 w), ∃ s : V, s ∈ Rchoice a1 w ∧ s ∈ S a1 w ∧
      s ∈ N a1 ∧ (↑(phi ⟨E a1 w, hEedge a1 w hw⟩) : V) = s ∧
      (∀ z ∈ Rchoice a1 w, z ∈ N a1 → z = s) := by
    intro w hw
    obtain ⟨-, s, t, hpath, hsub, hs, -⟩ := hForms.1 a1 w hw
    have hsR : s ∈ Rchoice a1 w := List.mem_of_mem_head? hpath.head?_eq
    exact ⟨s, hsR, hsub s hsR, (hs s hsR).mpr rfl,
      hEphi a1 w hw (hEedge a1 w hw) s t hpath, fun z hz hzN => (hs z hz).mp hzN⟩
  have hNcmem : ∀ (w : U) (hw : J.Adj a1 w), (↑(phi ⟨E a1 w, hEedge a1 w hw⟩) : V) ∈ Nc b1 := by
    intro w hw
    rw [hNc b1, ← ha1]
    exact ⟨E a1 w, hEedge a1 w hw, by rw [hincident a1]; exact ⟨w, hw, rfl⟩, rfl⟩
  obtain ⟨y1, -, hy1S, -, hy1img, -⟩ := hend w0 haw0
  have hy1Nc : y1 ∈ Nc b1 := by rw [← hy1img]; exact hNcmem w0 haw0
  have hy1adj : G.Adj p1 y1 := hcomp1 y1 ⟨hy1Nc, hstripne w0 haw0 hw0a2 y1 hy1S⟩
  have hx0S : x0 ∈ S a1 a2 := hRlineS x0 hx0R.1
  have hx0notN : x0 ∉ N a1 := fun h => hx0R.2 (hRlineU x0 hx0R.1 h)
  have hFP : {z : V | z ∈ P} = F :=
    path_eq_F_of_two_attachments
      G J S N hSN F hFmin P hP.isPathList hPF a1 a2 w0 haw0 ha12adj hw0a2 ha1ne2
      p1 p2 y1 x0 hp1P hp2P hy1S hx0S hx0notN hy1adj hx0adj
  exact fun w hvw hwa2 z hzR =>
    mem_attachments_iff_mem_N_on_rung hSN hForms phi hNc hEedge hincident hEphi
      hp1F hFP ha12adj ha1 ha1ne2 hRlineS hcomp1 hall hstripne hend hNcmem hvw hwa2 hzR

end PaperLib.PerfectGraph
