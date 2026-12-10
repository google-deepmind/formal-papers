/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Dictionary.FlatComponents
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.DegenerateK4.TwoOddTracks
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Local and saturating sets of a subdivision of `K₄`

Let `H` be a bipartite subdivision of `K₄`. The triangles of the line graph of `H` are exactly the
sets of three edges at a branch-vertex, and its flat components are exactly the six branches. This
file uses this to show that a set of edges of `H` is local or saturating for the line graph exactly
when it is local or saturating in terms of triangles and flat edges.

## Main definitions

* `edgeSubtypeSet`: a set of edges as a set of vertices of the line graph

## Main results

* `localForLineGraph_iff_intrinsic`: local sets of the line graph
* `saturatesLineGraph_iff_intrinsic`: saturating sets of the line graph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The set of edges of `H` whose underlying unordered pair belongs to `X`. -/
@[expose] def edgeSubtypeSet (H : SimpleGraph W) (X : Set (Sym2 W)) : Set H.edgeSet :=
  {e | (e : Sym2 W) ∈ X}

/-- Every vertex of `K₄` has degree `3`. -/
private theorem k4_neighbor_ncard (u : Fin 4) :
    ((⊤ : SimpleGraph (Fin 4)).neighborSet u).ncard = 3 := by
  have heq : (⊤ : SimpleGraph (Fin 4)).neighborSet u = ({u} : Set (Fin 4))ᶜ := by
    ext v
    simp [ne_comm]
  rw [heq]
  have hsum := Set.ncard_add_ncard_compl ({u} : Set (Fin 4))
  rw [Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
  omega

section Setup

variable {H : SimpleGraph W} {ι : Fin 4 → W} {T : Fin 4 → Fin 4 → List W}
  (hι : Function.Injective ι)
  (htrack : ∀ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u v →
    IsTrackFrom H (T u v) (ι u) (ι v))
  (hlen : ∀ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u v →
    1 ≤ trackLength (T u v))
  (hrev : ∀ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u v →
    T v u = (T u v).reverse)
  (hdisj : ∀ u v u' v' : Fin 4,
    (⊤ : SimpleGraph (Fin 4)).Adj u v → (⊤ : SimpleGraph (Fin 4)).Adj u' v' →
    s(u, v) ≠ s(u', v') → ∀ w ∈ trackInterior (T u v), w ∉ T u' v')
  (hnew : ∀ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u v →
    ∀ w ∈ trackInterior (T u v), w ∉ Set.range ι)
  (hcover : ∀ w : W, (∃ u : Fin 4, w = ι u) ∨
    ∃ u v : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u v ∧ w ∈ trackInterior (T u v))
  (hedges : H.edgeSet = ⋃ (u : Fin 4) (v : Fin 4)
    (_ : (⊤ : SimpleGraph (Fin 4)).Adj u v), trackEdges (T u v))

include hι htrack hlen hrev hdisj hnew hcover hedges in
omit [Fintype W] [DecidableEq W] in
/-- The branch-vertices of a subdivision of `K₄` are the images of the four original vertices. -/
private theorem branchVertices_eq_range [Finite W] : branchVertices H = Set.range ι := by
  have := Fintype.ofFinite W
  apply Set.Subset.antisymm
  · exact branchVertices_subset_range htrack hrev hdisj hcover hedges
  · exact range_subset_branchVertices hι htrack hlen hdisj hnew
      (fun u => by rw [k4_neighbor_ncard])

include hι htrack hlen hrev hdisj hnew hcover hedges in
omit [DecidableEq W] [Fintype W] in
/-- Each branch-vertex of a subdivision of `K₄` has degree `3`. -/
private theorem branch_degree_eq_three [Finite W] (u : Fin 4) :
    (H.neighborSet (ι u)).ncard = 3 := by
  classical
  have := Fintype.ofFinite W
  apply le_antisymm
  · calc
      (H.neighborSet (ι u)).ncard ≤
          ((⊤ : SimpleGraph (Fin 4)).neighborSet u).ncard :=
        ncard_neighborSet_branch_le hι htrack hlen hrev hnew hedges u
      _ = 3 := k4_neighbor_ncard u
  · have hrange : ι u ∈ branchVertices H := by
      rw [branchVertices_eq_range hι htrack hlen hrev hdisj hnew hcover hedges]
      exact ⟨u, rfl⟩
    exact mem_branchVertices_iff.mp hrange

include hι htrack hlen hrev hdisj hnew hcover hedges in
omit [DecidableEq W] [Fintype W] in
/-- Each branch-vertex of a subdivision of `K₄` has three incident edges. -/
private theorem incidentEdges_ncard_eq_three [Finite W] {w : W} (hw : w ∈ branchVertices H) :
    (incidentEdges H w).ncard = 3 := by
  classical
  have := Fintype.ofFinite W
  rw [branchVertices_eq_range hι htrack hlen hrev hdisj hnew hcover hedges] at hw
  obtain ⟨u, rfl⟩ := hw
  rw [incidentEdges_ncard,
    branch_degree_eq_three hι htrack hlen hrev hdisj hnew hcover hedges]

include hι htrack hlen hrev hdisj hnew hcover hedges in
omit [DecidableEq W] [Fintype W] in
/-- Every subdividing track of a subdivision of `K₄` is a branch. -/
private theorem subdividingTrack_isBranch [Finite W] {u v : Fin 4}
    (huv : (⊤ : SimpleGraph (Fin 4)).Adj u v) : IsBranch H (T u v) := by
  classical
  have := Fintype.ofFinite W
  have hbv : branchVertices H = Set.range ι :=
    branchVertices_eq_range hι htrack hlen hrev hdisj hnew hcover hedges
  refine isBranch_of_ends_branch (htrack u v huv)
    (fun h => huv.ne (hι h)) ?_ ?_ ?_
  · intro w hw hwb
    exact hnew u v huv w hw (by rw [← hbv]; exact hwb)
  · rw [hbv]; exact ⟨u, rfl⟩
  · rw [hbv]; exact ⟨v, rfl⟩

include hedges in
omit [Fintype W] [DecidableEq W] in
/-- Every edge of `H` lies on one of the subdividing tracks. -/
private theorem edge_mem_some_track {e : Sym2 W} (he : e ∈ H.edgeSet) :
    ∃ u v : Fin 4, ∃ _huv : (⊤ : SimpleGraph (Fin 4)).Adj u v,
      e ∈ trackEdges (T u v) := by
  rw [hedges] at he
  simp only [Set.mem_iUnion] at he
  exact he

omit [Fintype W] [DecidableEq W] in
/-- A triangle of `L(H)` is the star of a branch vertex. -/
private theorem lineTriangle_common [Finite W] (hbip : H.IsBipartite) {e₁ e₂ e₃ : H.edgeSet}
    (h12 : H.lineGraph.Adj e₁ e₂) (h23 : H.lineGraph.Adj e₂ e₃)
    (h31 : H.lineGraph.Adj e₃ e₁) :
    ∃ w ∈ branchVertices H,
      (e₁ : Sym2 W) ∈ incidentEdges H w ∧ (e₂ : Sym2 W) ∈ incidentEdges H w ∧
        (e₃ : Sym2 W) ∈ incidentEdges H w := by
  have := Fintype.ofFinite W
  obtain ⟨hne12, a, ha1, ha2⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h12
  obtain ⟨hne23, b, hb2, hb3⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h23
  obtain ⟨hne31, c, hc3, hc1⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h31
  have ne12 : (e₁ : Sym2 W) ≠ (e₂ : Sym2 W) := fun h => hne12 (Subtype.ext h)
  have ne23 : (e₂ : Sym2 W) ≠ (e₃ : Sym2 W) := fun h => hne23 (Subtype.ext h)
  have ne13 : (e₁ : Sym2 W) ≠ (e₃ : Sym2 W) := fun h => hne31 (Subtype.ext h.symm)
  obtain ⟨w, hw1, hw2, hw3⟩ := exists_common_of_three hbip
    e₁.2 e₂.2 e₃.2 ne12 ne13 ⟨a, ha1, ha2⟩ ⟨c, hc1, hc3⟩ ⟨b, hb2, hb3⟩
  have hthree : ({(e₁ : Sym2 W), (e₂ : Sym2 W), (e₃ : Sym2 W)} : Set (Sym2 W)) ⊆
      incidentEdges H w := by
    rintro e (rfl | rfl | rfl)
    · exact ⟨e₁.2, hw1⟩
    · exact ⟨e₂.2, hw2⟩
    · exact ⟨e₃.2, hw3⟩
  have hcard : 3 ≤ (incidentEdges H w).ncard := by
    have hsetcard : ({(e₁ : Sym2 W), (e₂ : Sym2 W), (e₃ : Sym2 W)} : Set (Sym2 W)).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨_, _, _, ne12, ne13, ne23, rfl⟩
    rw [← hsetcard]
    exact Set.ncard_le_ncard hthree (Set.toFinite _)
  have hwb : w ∈ branchVertices H := by
    rw [mem_branchVertices_iff]
    rw [← incidentEdges_ncard]
    exact hcard
  exact ⟨w, hwb, ⟨e₁.2, hw1⟩, ⟨e₂.2, hw2⟩, ⟨e₃.2, hw3⟩⟩

omit [Fintype W] [DecidableEq W] in
/-- Two line-graph vertices meeting at a non-branch vertex form a flat edge. -/
private theorem flatAdj_of_common_nonbranch [Finite W] (hbip : H.IsBipartite) {e f : H.edgeSet}
    {w : W}
    (hef : e ≠ f) (hwe : w ∈ (e : Sym2 W)) (hwf : w ∈ (f : Sym2 W))
    (hwb : w ∉ branchVertices H) : FlatAdj H.lineGraph e f := by
  have := Fintype.ofFinite W
  refine ⟨(SimpleGraph.lineGraph_adj_iff_exists).mpr ⟨hef, w, hwe, hwf⟩, ?_⟩
  rintro ⟨g, heg, hfg⟩
  obtain ⟨hneeg, a, hae, hag⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp heg
  obtain ⟨hnefg, b, hbf, hbg⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hfg
  have neef : (e : Sym2 W) ≠ (f : Sym2 W) := fun h => hef (Subtype.ext h)
  have neeg : (e : Sym2 W) ≠ (g : Sym2 W) := fun h => hneeg (Subtype.ext h)
  have nefg : (f : Sym2 W) ≠ (g : Sym2 W) := fun h => hnefg (Subtype.ext h)
  obtain ⟨z, hze, hzf, hzg⟩ := exists_common_of_three hbip
    e.2 f.2 g.2 neef neeg ⟨w, hwe, hwf⟩ ⟨a, hae, hag⟩ ⟨b, hbf, hbg⟩
  have hzw : z = w := subsingleton_inter_of_ne neef hze hzf hwe hwf
  apply hwb
  rw [mem_branchVertices_iff]
  rw [← incidentEdges_ncard]
  have hsub : ({(e : Sym2 W), (f : Sym2 W), (g : Sym2 W)} : Set (Sym2 W)) ⊆
      incidentEdges H w := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨e.2, hwe⟩
    · exact ⟨f.2, hwf⟩
    · exact ⟨g.2, hzw ▸ hzg⟩
  have hc : ({(e : Sym2 W), (f : Sym2 W), (g : Sym2 W)} : Set (Sym2 W)).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨_, _, _, neef, neeg, nefg, rfl⟩
  rw [← hc]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

include hι htrack hlen hrev hdisj hnew hcover hedges in
omit [DecidableEq W] [Fintype W] in
/-- A flat step cannot leave one subdividing track. -/
private theorem flatAdj_closed_track [Finite W] {u v : Fin 4}
    (huv : (⊤ : SimpleGraph (Fin 4)).Adj u v) {e f : H.edgeSet}
    (heT : (e : Sym2 W) ∈ trackEdges (T u v)) (hef : FlatAdj H.lineGraph e f) :
    (f : Sym2 W) ∈ trackEdges (T u v) := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨hne, w, hwe, hwf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hef.1
  have hwb : w ∉ branchVertices H := by
    intro hbranch
    have hcard : 3 ≤ (incidentEdges H w).ncard := by
      rw [incidentEdges_ncard]
      exact mem_branchVertices_iff.mp hbranch
    have heI : (e : Sym2 W) ∈ incidentEdges H w := ⟨e.2, hwe⟩
    have hfI : (f : Sym2 W) ∈ incidentEdges H w := ⟨f.2, hwf⟩
    have hdiffcard : (incidentEdges H w \ {(e : Sym2 W)}).ncard =
        (incidentEdges H w).ncard - 1 := Set.ncard_sdiff_singleton_of_mem heI
    have hdiffgt : 1 < (incidentEdges H w \ {(e : Sym2 W)}).ncard := by omega
    obtain ⟨g, hg, hgf⟩ :=
      Set.exists_ne_of_one_lt_ncard hdiffgt (f : Sym2 W)
    have hgI : g ∈ incidentEdges H w := hg.1
    have hge : g ≠ (e : Sym2 W) := by
      intro h
      exact hg.2 (by simpa using h)
    let g' : H.edgeSet := ⟨g, hgI.1⟩
    apply hef.2
    refine ⟨g', ?_, ?_⟩
    · exact (SimpleGraph.lineGraph_adj_iff_exists).mpr
        ⟨fun h => hge (congrArg Subtype.val h).symm, w, hwe, hgI.2⟩
    · exact (SimpleGraph.lineGraph_adj_iff_exists).mpr
        ⟨fun h => hgf (congrArg Subtype.val h).symm, w, hwf, hgI.2⟩
  have hwT : w ∈ T u v := by
    obtain ⟨i, hi, hei⟩ := heT
    rw [hei, Sym2.mem_iff] at hwe
    rcases hwe with h | h
    · exact h ▸ List.getElem_mem _
    · exact h ▸ List.getElem_mem _
  have hwTint : w ∈ trackInterior (T u v) := by
    have hnotrange : w ∉ Set.range ι := by
      rw [← branchVertices_eq_range hι htrack hlen hrev hdisj hnew hcover hedges]
      exact hwb
    have hpos : 0 < (T u v).length := by
      have := hlen u v huv
      simp only [trackLength] at this
      omega
    by_contra hnotint
    rcases mem_ends_of_notMem_interior hwT hnotint hpos with h | h
    · rw [h, track_head (htrack u v huv) hpos] at hnotrange
      exact absurd ⟨u, rfl⟩ hnotrange
    · rw [h, track_getLast (htrack u v huv) hpos] at hnotrange
      exact absurd ⟨v, rfl⟩ hnotrange
  obtain ⟨p, q, hpq, hfT⟩ := edge_mem_some_track hedges f.2
  have hwT' : w ∈ T p q := by
    obtain ⟨i, hi, hfi⟩ := hfT
    rw [hfi, Sym2.mem_iff] at hwf
    rcases hwf with h | h
    · exact h ▸ List.getElem_mem _
    · exact h ▸ List.getElem_mem _
  by_cases hs : s(u, v) = s(p, q)
  · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hfT
    · rw [hrev u v huv, trackEdges_reverse] at hfT
      exact hfT
  · exact absurd hwT' (hdisj u v p q huv hpq hs w hwTint)

include hι htrack hlen hrev hdisj hnew hcover hedges in
omit [DecidableEq W] [Fintype W] in
/-- All edges of one subdividing track lie in one flat component of the line graph. -/
private theorem trackEdges_flat_reachable [Finite W] (hbip : H.IsBipartite) {u v : Fin 4}
    (huv : (⊤ : SimpleGraph (Fin 4)).Adj u v) {e f : H.edgeSet}
    (he : (e : Sym2 W) ∈ trackEdges (T u v))
    (hf : (f : Sym2 W) ∈ trackEdges (T u v)) :
    Relation.ReflTransGen (FlatAdj H.lineGraph) e f := by
  classical
  have := Fintype.ofFinite W
  let q := T u v
  have hq : IsTrackFrom H q (ι u) (ι v) := htrack u v huv
  obtain ⟨⟨-, hnd, hadjq⟩, -, -⟩ := hq
  have hq2 : 2 ≤ q.length := by
    have := hlen u v huv
    dsimp only [q]
    unfold trackLength at this
    omega
  let edgeAt : ∀ k : ℕ, k + 1 < q.length → H.edgeSet := fun k hk =>
    ⟨s(q[k]'(by omega), q[k + 1]'hk), hadjq k hk⟩
  have hstep : ∀ k (hk : k + 2 < q.length),
      FlatAdj H.lineGraph (edgeAt k (by omega)) (edgeAt (k + 1) (by omega)) := by
    intro k hk
    have hne : edgeAt k (by omega) ≠ edgeAt (k + 1) (by omega) := by
      intro h
      have hv := congrArg Subtype.val h
      dsimp only [edgeAt] at hv
      rcases Sym2.eq_iff.mp hv with hp | hp
      · have := hnd.getElem_inj_iff.mp hp.1
        omega
      · have := hnd.getElem_inj_iff.mp hp.1
        omega
    have hmid : q[k + 1]'(by omega) ∈ trackInterior q :=
      mem_trackInterior_getElem q k hk
    have hnotbranch : q[k + 1]'(by omega) ∉ branchVertices H := by
      intro hb
      have hrange : q[k + 1]'(by omega) ∈ Set.range ι := by
        rw [← branchVertices_eq_range hι htrack hlen hrev hdisj hnew hcover hedges]
        exact hb
      exact hnew u v huv _ hmid hrange
    exact flatAdj_of_common_nonbranch hbip hne (by simp [edgeAt]) (by simp [edgeAt]) hnotbranch
  have hreach0 : ∀ k (hk : k + 1 < q.length),
      Relation.ReflTransGen (FlatAdj H.lineGraph) (edgeAt 0 (by omega)) (edgeAt k hk) := by
    intro k
    induction k with
    | zero =>
        intro hk
        have heq : edgeAt 0 (by omega) = edgeAt 0 hk := Subtype.ext rfl
        rw [heq]
    | succ k ih =>
        intro hk
        exact Relation.ReflTransGen.tail (ih (by omega)) (hstep k (by omega))
  obtain ⟨i, hi, hei⟩ := he
  obtain ⟨j, hj, hfj⟩ := hf
  have heq : e = edgeAt i hi := Subtype.ext hei
  have hfeq : f = edgeAt j hj := Subtype.ext hfj
  rw [heq, hfeq]
  have hir := hreach0 i hi
  have hjr := hreach0 j hj
  exact ((@Relation.ReflTransGen.stdSymm _ _ ⟨fun _ _ => flatAdj_symm⟩).symm _ _ hir).trans hjr

include hι htrack hlen hrev hdisj hnew hcover hedges in
omit [DecidableEq W] [Fintype W] in
/-- The three edges incident to a branch-vertex form a triangle in the line graph whose underlying
set of edges is the star of that vertex. -/
private theorem exists_triangle_of_branchVertex [Finite W] {w : W} (hwb : w ∈ branchVertices H) :
    ∃ E₁ E₂ E₃ : H.edgeSet,
      H.lineGraph.Adj E₁ E₂ ∧ H.lineGraph.Adj E₂ E₃ ∧ H.lineGraph.Adj E₃ E₁ ∧
      incidentEdges H w = {(E₁ : Sym2 W), (E₂ : Sym2 W), (E₃ : Sym2 W)} := by
  classical
  have := Fintype.ofFinite W
  have hc := incidentEdges_ncard_eq_three hι htrack hlen hrev hdisj hnew hcover hedges hwb
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, hstar⟩ := Set.ncard_eq_three.mp hc
  have hm₁ : e₁ ∈ incidentEdges H w := by rw [hstar]; simp
  have hm₂ : e₂ ∈ incidentEdges H w := by rw [hstar]; simp
  have hm₃ : e₃ ∈ incidentEdges H w := by rw [hstar]; simp
  refine ⟨⟨e₁, hm₁.1⟩, ⟨e₂, hm₂.1⟩, ⟨e₃, hm₃.1⟩, ?_, ?_, ?_, hstar⟩
  · exact SimpleGraph.lineGraph_adj_iff_exists.mpr
      ⟨fun h => h12 (congrArg Subtype.val h), w, hm₁.2, hm₂.2⟩
  · exact SimpleGraph.lineGraph_adj_iff_exists.mpr
      ⟨fun h => h23 (congrArg Subtype.val h), w, hm₂.2, hm₃.2⟩
  · exact SimpleGraph.lineGraph_adj_iff_exists.mpr
      ⟨fun h => h13 (congrArg Subtype.val h).symm, w, hm₃.2, hm₁.2⟩

end Setup

/-! ### The two intrinsic dictionaries -/

omit [DecidableEq W] [Fintype W] in
/-- Let `H` be a bipartite subdivision of `K₄`, and let `X` be a set of edges of `H`. Then `X` is
local for the line graph of `H` exactly when, as a set of vertices of the line graph, it lies in a
triangle or in one flat component. -/
theorem localForLineGraph_iff_intrinsic [Finite W] {H : SimpleGraph W}
    (hsub : IsSubdivision (⊤ : SimpleGraph (Fin 4)) H) (hbip : H.IsBipartite)
    (X : Set (Sym2 W)) (hX : X ⊆ H.edgeSet) :
    LocalForLineGraph H X ↔ IntrinsicLocal H.lineGraph (edgeSubtypeSet H X) := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨ι, T, hι, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩ := hsub
  have hdeg : ∀ u : Fin 4, 3 ≤ ((⊤ : SimpleGraph (Fin 4)).neighborSet u).ncard :=
    fun u => by rw [k4_neighbor_ncard]
  constructor
  · rintro (⟨w, hwb, hsubX⟩ | ⟨q, hqB, hsubX⟩)
    · obtain ⟨E₁, E₂, E₃, hadj12, hadj23, hadj31, hstar⟩ :=
        exists_triangle_of_branchVertex hι htrack hlen hrev hdisj hnew hcover hedges hwb
      refine Or.inl ⟨E₁, E₂, E₃, hadj12, hadj23, hadj31, ?_⟩
      intro e heX
      have heI := hsubX heX
      rw [hstar] at heI
      rcases heI with he | he | he
      · exact Or.inl (Subtype.ext he)
      · exact Or.inr (Or.inl (Subtype.ext he))
      · exact Or.inr (Or.inr (Set.mem_singleton_iff.mpr
          (Subtype.ext (Set.mem_singleton_iff.mp he))))
    · refine Or.inr ?_
      by_cases hsmall : q.length < 2
      · left
        ext e
        constructor
        · intro he
          obtain ⟨i, hi, -⟩ := hsubX he
          omega
        · simp
      · have hq2 : 2 ≤ q.length := by omega
        obtain ⟨u, v, huv, hEq⟩ := exists_trackEdges_eq_of_isBranch
          hι htrack hlen hrev hdisj hnew hcover hedges hdeg hqB hq2
        by_cases hempty : edgeSubtypeSet H X = ∅
        · exact Or.inl hempty
        · right
          obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hempty
          refine ⟨e, he, ?_⟩
          intro f hf
          apply trackEdges_flat_reachable hι htrack hlen hrev hdisj hnew hcover hedges hbip huv
          · rw [← hEq]
            exact hsubX he
          · rw [← hEq]
            exact hsubX hf
  · rintro (⟨e₁, e₂, e₃, h12, h23, h31, hsubX⟩ | hflat)
    · obtain ⟨w, hwb, he₁, he₂, he₃⟩ := lineTriangle_common hbip h12 h23 h31
      exact Or.inl ⟨w, hwb, fun e he => by
        have he' : (⟨e, hX he⟩ : H.edgeSet) ∈ edgeSubtypeSet H X := he
        rcases hsubX he' with h | h | h
        · have hev : e = (e₁ : Sym2 W) := congrArg Subtype.val h; exact hev ▸ he₁
        · have hev : e = (e₂ : Sym2 W) := congrArg Subtype.val h; exact hev ▸ he₂
        · have hev : e = (e₃ : Sym2 W) := congrArg Subtype.val (Set.mem_singleton_iff.mp h)
          exact hev ▸ he₃⟩
    · rcases hflat with hempty | ⟨e, -, hreach⟩
      · have hXempty : X = ∅ := by
          ext x
          constructor
          · intro hx
            have : (⟨x, hX hx⟩ : H.edgeSet) ∈ edgeSubtypeSet H X := hx
            rw [hempty] at this
            exact this.elim
          · simp
        have huv : (⊤ : SimpleGraph (Fin 4)).Adj (0 : Fin 4) 1 := by simp
        exact Or.inr ⟨T 0 1,
          subdividingTrack_isBranch hι htrack hlen hrev hdisj hnew hcover hedges huv,
          by rw [hXempty]; exact Set.empty_subset _⟩
      · obtain ⟨u, v, huv, heT⟩ := edge_mem_some_track hedges e.2
        refine Or.inr ⟨T u v,
          subdividingTrack_isBranch hι htrack hlen hrev hdisj hnew hcover hedges huv, ?_⟩
        intro x hx
        have hr := hreach ⟨x, hX hx⟩ hx
        have hclosed : ∀ f : H.edgeSet, Relation.ReflTransGen (FlatAdj H.lineGraph) e f →
            (f : Sym2 W) ∈ trackEdges (T u v) := by
          intro f hreach'
          induction hreach' with
          | refl => exact heT
          | tail _ hstep ih =>
            exact flatAdj_closed_track hι htrack hlen hrev hdisj hnew hcover hedges huv ih hstep
        exact hclosed _ hr

omit [DecidableEq W] [Fintype W] in
/-- Let `H` be a bipartite subdivision of `K₄`, and let `X` be a set of unordered pairs. Then `X`
saturates the line graph of `H` exactly when the edges of `H` in `X`, as a set of vertices of the
line graph, miss at most one vertex of each triangle. -/
theorem saturatesLineGraph_iff_intrinsic [Finite W] {H : SimpleGraph W}
    (hsub : IsSubdivision (⊤ : SimpleGraph (Fin 4)) H) (hbip : H.IsBipartite)
    (X : Set (Sym2 W)) :
    SaturatesLineGraph H X ↔ IntrinsicSaturates H.lineGraph (edgeSubtypeSet H X) := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨ι, T, hι, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩ := hsub
  constructor
  · intro hsat e₁ e₂ e₃ h12 h23 h31 x hx y hy
    obtain ⟨w, hwb, he₁, he₂, he₃⟩ := lineTriangle_common hbip h12 h23 h31
    apply Subtype.ext
    apply hsat w hwb
    · refine ⟨?_, hx.2⟩
      rcases hx.1 with rfl | rfl | h
      · exact he₁
      · exact he₂
      · exact (Set.mem_singleton_iff.mp h) ▸ he₃
    · refine ⟨?_, hy.2⟩
      rcases hy.1 with rfl | rfl | h
      · exact he₁
      · exact he₂
      · exact (Set.mem_singleton_iff.mp h) ▸ he₃
  · intro hint w hwb
    obtain ⟨E₁, E₂, E₃, hadj12, hadj23, hadj31, hstar⟩ :=
      exists_triangle_of_branchVertex hι htrack hlen hrev hdisj hnew hcover hedges hwb
    have hs := hint E₁ E₂ E₃ hadj12 hadj23 hadj31
    intro e he f hf
    have heEdge : e ∈ H.edgeSet := he.1.1
    have hfEdge : f ∈ H.edgeSet := hf.1.1
    have hmem : ∀ {g : Sym2 W} (hg : g ∈ incidentEdges H w \ X),
        (⟨g, hg.1.1⟩ : H.edgeSet) ∈ ({E₁, E₂, E₃} : Set H.edgeSet) \ edgeSubtypeSet H X := by
      intro g hg
      refine ⟨?_, hg.2⟩
      rw [hstar] at hg
      rcases hg.1 with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp h))))
    exact congrArg Subtype.val (hs (hmem he) (hmem hf))

end PaperLib.PerfectGraph
