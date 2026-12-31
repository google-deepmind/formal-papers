/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.ExtendedRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.EdgeClasses
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.MajorAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.Square
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPair
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# The last two outcomes of statement 6.1

This file proves statement (1) in the proof of 6.1. Suppose that `J` is `K₄`, that four tracks of
length one form a square `a, b, c, d`, and that the two diagonal tracks have no edge in the class
`X` of complete edges. Then either `H` has six vertices, or two nonadjacent vertices of the antipath
have the neighbours described in the last outcome of the statement.

If the diagonal from `a` to `c` has length at least four, then it gives a path of `G` whose ends are
complete to the antipath `Q`, and no internal vertex is. This path is long and odd, so `Q` contains
a leap `y, y'` for it. The same two vertices are a leap for the other diagonal. So `y` sees only the
first edges of the two diagonals, and `y'` only the last edges. Both are major, which gives the
edges of the square that they see.

## Main results

* `MajorAntipath.card_or_fourCyclePair`: statement (1) in the proof of 6.1

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 6.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {U V W : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {H : SimpleGraph W} {K : Set V}
  {φ : H.lineGraph ≃g G.induce K} {ι : U → W} {T : U → U → List W} {Q : List V} {y₁ y₂ y : V}
  {a b c d : U}

/-- Suppose that the tracks of length other than one have no edge in `X`, and that the side from `a`
to `b` of the square is in `X₁`. Then the diagonal from `a` to `c` has even length and starts in
`X₂`, and the side from `a` to `d` starts in `X`. -/
private theorem EdgeClasses.starts_of_square [Finite U]
    {X X₁ X₂ : Set (Sym2 W)} (h : EdgeClasses J H ι T X X₁ X₂) (sq : IsSquare T a b c d)
    (hD : ∀ u v, J.Adj u v → pathLength (T u v) ≠ 1 → Disjoint X (trackEdges (T u v)))
    (hab : StartsIn J ι T X₁ a b) :
    pathLength (T a c) % 2 = 0 ∧ StartsIn J ι T X₂ a c ∧ StartsIn J ι T X a d := by
  have hnd := sq.nodup
  have hadj : ∀ {u v}, u ≠ v → J.Adj u v := sq.adj h.threeConnected
  have hac := hadj (by grind : a ≠ c)
  have lac : pathLength (T a c) % 2 = 0 := by
    obtain ⟨col, hcol⟩ := h.witness.exists_parity h.isBipartite
    have h₁ := hcol a b hab.1
    have h₂ := hcol b c (hadj (by grind))
    rw [sq.length_ab] at h₁
    rw [sq.length_bc] at h₂
    exact (hcol a c hac).mpr (by tauto)
  have hacN : StartsIn J ι T Xᶜ a c := ⟨hac, Set.disjoint_right.mp (hD a c hac (by omega))
    (h.witness.startEdge_mem_trackEdges hac)⟩
  exact ⟨lac, h.startsIn₂_of_ne hab hacN (by grind), h.startsIn_of_ne ⟨h.compl_of_startsIn₁ hab,
      hacN, by grind⟩ (hadj (by grind)) (by grind) (by grind)⟩

/-- Let the edges `px` and `zq` have their ends `p` and `q` outside the track `M`. Then the vertices
of these two edges see the vertices of the edges of `M` at `x` and at `z` only. -/
private theorem adj_iff_mem_ends (φ : H.lineGraph ≃g G.induce K) {M : List W} {p q x z : W}
    (hp : s(p, x) ∈ H.edgeSet) (hq : s(z, q) ∈ H.edgeSet) (hpM : p ∉ M) (hqM : q ∉ M)
    {e : H.edgeSet} (he : (e : Sym2 W) ∈ trackEdges M) :
    (G.Adj (φ ⟨_, hp⟩) (φ e) ↔ x ∈ (e : Sym2 W)) ∧
      (G.Adj (φ ⟨_, hq⟩) (φ e) ↔ z ∈ (e : Sym2 W)) := by
  rw [apply_eq_of_edge_eq φ hq (Sym2.eq_swap ▸ hq) Sym2.eq_swap]
  exact ⟨adj_iff_mem_of_notMem φ hp (hpM ∘ ends_mem_of_mem_trackEdges he),
    adj_iff_mem_of_notMem φ _ (hqM ∘ ends_mem_of_mem_trackEdges he)⟩

/-- Suppose that a vertex `y` sees only the first edges of the two diagonal tracks, and that it sees
the three sides other than `ab`. Then its neighbours are as in the last outcome of statement 6.1. -/
private theorem IsSquare.seesFourCycle [Finite U]
    (sq : IsSquare T a b c d) (hJ : J.IsVertexConnected 3) (hS : IsSubdivisionWith J H ι T)
    (hac : ∀ e : H.edgeSet, (e : Sym2 W) ∈ trackEdges (T a c) →
      (G.Adj y (φ e) ↔ ι a ∈ (e : Sym2 W)))
    (hbd : ∀ e : H.edgeSet, (e : Sym2 W) ∈ trackEdges (T b d) →
      (G.Adj y (φ e) ↔ ι b ∈ (e : Sym2 W)))
    (hsides : {s(ι c, ι d), s(ι d, ι a), s(ι b, ι c)} ⊆ edgePreimage φ (G.neighborSet y)) :
    SeesFourCycle φ y (ι c) (ι d) (ι a) (ι b) (startEdge ι T a c) (startEdge ι T b d) := by
  have hW := hS.toSubdivWitness
  have hnd := sq.nodup
  have jac := sq.adj hJ (by grind : a ≠ c)
  have jbd := sq.adj hJ (by grind : b ≠ d)
  obtain ⟨hcd, hda, hbc⟩ := Set.insert_subset_iff.mp hsides |>.imp_right Set.pair_subset_iff.mp
  refine ⟨sq.incidenceSet_eq hJ hS, sq.rotate.incidenceSet_eq hJ hS, ?_, ?_⟩
  · rintro _ (rfl | rfl | rfl | rfl | rfl)
    exacts [hcd, hda, hbc,
      ⟨(hW.startEdge_mem_incidenceSet jac).1,
        (hac ⟨_, _⟩ (hW.startEdge_mem_trackEdges jac)).mpr mem_startEdge⟩,
      ⟨(hW.startEdge_mem_incidenceSet jbd).1,
        (hbd ⟨_, _⟩ (hW.startEdge_mem_trackEdges jbd)).mpr mem_startEdge⟩]
  · rintro e ⟨he, hye⟩
    rcases sq.exists_diagonal hJ hS he with rfl | rfl | rfl | rfl | heT | heT
    all_goals simp only [Set.mem_insert_iff, true_or, or_true]
    · simp [hW.eq_startEdge_of_mem jac heT ((hac ⟨e, he⟩ heT).mp hye)]
    · simp [hW.eq_startEdge_of_mem jbd heT ((hbd ⟨e, he⟩ heT).mp hye)]

namespace MajorAntipath

/-- Let `M` be an even track of length at least four with no edge in `X`, between two edges in `X`.
Then the antipath contains nonadjacent vertices `y` and `y'` such that `y` sees only the first edge
of `M` and `y'` only the last one. Every common neighbour of `y` and `y'` is adjacent to a vertex of
`M`. -/
private theorem exists_leap [Finite V] (h : MajorAntipath J φ ι T Q y₁ y₂) {M : List W}
    {p q x z : W} (hM : IsTrackFrom H M x z) (heven : Even (pathLength M)) (h4 : 4 ≤ pathLength M)
    (hD : Disjoint (completeEdges φ {y | y ∈ Q}) (trackEdges M))
    (hp : s(p, x) ∈ completeEdges φ {y | y ∈ Q}) (hq : s(z, q) ∈ completeEdges φ {y | y ∈ Q})
    (hpM : p ∉ M) (hqM : q ∉ M) (hpq : p ≠ q) :
    ∃ y ∈ Q, ∃ y' ∈ Q, Gᶜ.Adj y y' ∧
      (∀ e : H.edgeSet, (e : Sym2 W) ∈ trackEdges M →
        (G.Adj y (φ e) ↔ x ∈ (e : Sym2 W)) ∧ (G.Adj y' (φ e) ↔ z ∈ (e : Sym2 W))) ∧
      ∀ w, G.Adj w y → G.Adj w y' →
        ∃ e : H.edgeSet, (e : Sym2 W) ∈ trackEdges M ∧ G.Adj w (φ e) := by
  obtain ⟨hp', hpQ⟩ := hp
  obtain ⟨hq', hqQ⟩ := hq
  obtain ⟨P, hP, hlen, hint⟩ := exists_isPathFrom_of_track φ hM hp' hq' hpM hqM hpq
  have hodd : Odd (pathLength P) := hlen ▸ heven.add_one
  obtain ⟨y, hy, y', hy', hl⟩ := exists_leap_of_long_odd_path h.isBerge hP hodd (by omega)
    h.antipath.isAntipathList.anticonnectedSet_setOf_mem (fun w hw hwQ => by
      obtain ⟨e, he, heM, rfl⟩ := (hint w).mp hw
      exact Set.disjoint_left.mp hD ⟨he, hwQ⟩ heM) hpQ hqQ
  refine ⟨y, hy, y', hy', ⟨hl.ne, hl.not_adj⟩, fun e he => ?_, fun w hwy hwy' => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hl.adj_iff_adj_ends hP ((hint _).mpr ⟨e, e.property, he, rfl⟩)
    obtain ⟨h₃, h₄⟩ := adj_iff_mem_ends φ hp' hq' hpM hqM he
    exact ⟨h₁.trans h₃, h₂.trans h₄⟩
  · by_contra! hw
    have := even_pathLength_of_common_neighbour h.isBerge
      hl.isPathFrom hl.not_adj hwy hwy' (fun x hx => by
        rw [interior_cons_append_singleton] at hx
        obtain ⟨e, he, heM, rfl⟩ := (hint x).mp hx
        exact hw ⟨e, he⟩ heM)
    rw [hl.pathLength_eq] at this
    exact Nat.not_even_iff_odd.mpr hodd this

/-- Let `M` be an even track between two edges in `X`. If two nonadjacent vertices `y` and `y'` of
the antipath have no common neighbour given by an edge of `M`, then one of them sees only the first
edge of `M` and the other one only the last edge. -/
private theorem leap_of_no_common [Finite V] (h : MajorAntipath J φ ι T Q y₁ y₂) {M : List W}
    {p q x z : W}
    (hM : IsTrackFrom H M x z) (heven : Even (pathLength M)) (h2 : 2 ≤ pathLength M)
    (hp : s(p, x) ∈ completeEdges φ {y | y ∈ Q}) (hq : s(z, q) ∈ completeEdges φ {y | y ∈ Q})
    (hpM : p ∉ M) (hqM : q ∉ M) (hpq : p ≠ q) {y y' : V} (hy : y ∈ Q) (hy' : y' ∈ Q)
    (hyy : Gᶜ.Adj y y') (hno : ∀ e : H.edgeSet, (e : Sym2 W) ∈ trackEdges M → G.Adj y (φ e) →
      ¬ G.Adj y' (φ e)) :
    (∀ e : H.edgeSet, (e : Sym2 W) ∈ trackEdges M →
      (G.Adj y (φ e) ↔ x ∈ (e : Sym2 W)) ∧ (G.Adj y' (φ e) ↔ z ∈ (e : Sym2 W))) ∨
    ∀ e : H.edgeSet, (e : Sym2 W) ∈ trackEdges M →
      (G.Adj y' (φ e) ↔ x ∈ (e : Sym2 W)) ∧ (G.Adj y (φ e) ↔ z ∈ (e : Sym2 W)) := by
  obtain ⟨P, hP, hlen, hint⟩ := exists_isPathFrom_of_track φ hM hp.1 hq.1 hpM hqM hpq
  refine (leap_of_pair h.isBerge hP (hlen ▸ heven.add_one) (by omega) hyy
    ⟨hp.2 y hy, hp.2 y' hy'⟩ ⟨hq.2 y hy, hq.2 y' hy'⟩ fun w hw hwy hwy' => ?_).imp ?_ ?_
  · obtain ⟨e, he, heM, rfl⟩ := (hint w).mp hw
    exact hno ⟨e, he⟩ heM hwy hwy'
  all_goals
    intro hl e he
    obtain ⟨h₁, h₂⟩ := hl _ ((hint _).mpr ⟨e, e.property, he, rfl⟩)
    obtain ⟨h₃, h₄⟩ := adj_iff_mem_ends φ hp.1 hq.1 hpM hqM he
    exact ⟨h₁.trans h₃, h₂.trans h₄⟩

/-- A vertex `y` of the antipath is major, so it sees all edges at a branch-vertex except at most
one. -/
private theorem startEdge_mem_completeEdges [Finite U]
    (h : MajorAntipath J φ ι T Q y₁ y₂) (hy : y ∈ Q) (hab : J.Adj a b) (hac : J.Adj a c)
    (hbc : b ≠ c)
    (hn : startEdge ι T a b ∉ completeEdges φ {y}) : startEdge ι T a c ∈ completeEdges φ {y} := by
  have hS := h.subdivision.toSubdivWitness
  rw [completeEdges_singleton] at hn ⊢
  by_contra hc
  exact hbc (hS.startEdge_injective hab hac ((h.major y hy).2 _ (h.edgeClasses.mem_branchVertices a)
    ⟨hS.startEdge_mem_incidenceSet hab, hn⟩ ⟨hS.startEdge_mem_incidenceSet hac, hc⟩))

/-- Suppose that the tracks of length other than one have no edge in `X`, that the side from `a` to
`b` of the square is in `X₁`, and that the diagonal from `a` to `c` does not have length two. Then
the antipath contains nonadjacent vertices `y` and `y'` such that `y` sees only the first edges of
the two diagonals and `y'` only the last ones. The sides `bc` and `da` lie in `X`, `y` sees `cd`,
and `y'` sees `ab`. -/
private theorem exists_nonadjacent_of_square [Finite V] [Finite U]
    (h : MajorAntipath J φ ι T Q y₁ y₂) (sq : IsSquare T a b c d)
    (hD : ∀ u v, J.Adj u v → pathLength (T u v) ≠ 1 →
      Disjoint (completeEdges φ {y | y ∈ Q}) (trackEdges (T u v)))
    (hab : StartsIn J ι T (extraEdges φ {y | y ∈ Q} y₁) a b) (hac : pathLength (T a c) ≠ 2) :
    ∃ y ∈ Q, ∃ y' ∈ Q, Gᶜ.Adj y y' ∧
      (∀ e : H.edgeSet, (e : Sym2 W) ∈ trackEdges (T a c) →
        (G.Adj y (φ e) ↔ ι a ∈ (e : Sym2 W)) ∧ (G.Adj y' (φ e) ↔ ι c ∈ (e : Sym2 W))) ∧
      (∀ e : H.edgeSet, (e : Sym2 W) ∈ trackEdges (T b d) →
        (G.Adj y (φ e) ↔ ι b ∈ (e : Sym2 W)) ∧ (G.Adj y' (φ e) ↔ ι d ∈ (e : Sym2 W))) ∧
      s(ι b, ι c) ∈ completeEdges φ {y | y ∈ Q} ∧ s(ι d, ι a) ∈ completeEdges φ {y | y ∈ Q} ∧
      s(ι c, ι d) ∈ completeEdges φ {y} ∧ s(ι a, ι b) ∈ completeEdges φ {y'} := by
  have hJ := h.threeConnected
  have hS := h.subdivision.toSubdivWitness
  have hE := h.edgeClasses
  have hnd := sq.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨nab, nac, nad⟩, ⟨nbc, nbd⟩, ncd, -⟩ := hnd
  have hba := hE.startsIn_comm hab sq.length_ab
  -- both diagonals have even length and start in `X₂`, and the sides `da` and `bc` are in `X`
  obtain ⟨lac, hac₂, had⟩ := hE.starts_of_square sq hD hab
  obtain ⟨lbd, hbd₂, hbc⟩ := hE.starts_of_square (sq.reflect hJ hS) hD hba
  have lad := (hS.pathLength_track_comm had.1).symm.trans sq.length_da
  have hDac := hD a c hac₂.1 (by omega)
  have startac := hS.startEdge_mem_trackEdges hac₂.1
  have startbd := hS.startEdge_mem_trackEdges hbd₂.1
  have startca := hS.startEdge_mem_trackEdges hac₂.1.symm
  rw [hS.rev _ _ hac₂.1, trackEdges_reverse] at startca
  have sbc : s(ι b, ι c) ∈ completeEdges φ {y | y ∈ Q} :=
    hS.startEdge_eq_of_length_one hbc.1 sq.length_bc ▸ hbc.2
  have sda : s(ι d, ι a) ∈ completeEdges φ {y | y ∈ Q} := by
    rw [Sym2.eq_swap, ← hS.startEdge_eq_of_length_one had.1 lad]
    exact had.2
  -- the two diagonals are disjoint
  have hmeet : ∀ {z}, z ∈ T a c → z ∈ T b d → False := fun hz hz' => by
    obtain ⟨r, -, hr, hr'⟩ := hS.eq_end_of_mem_two_tracks hac₂.1 hbd₂.1
      (by grind [Sym2.eq_iff]) hz hz'
    grind
  have hnotac : ∀ {r}, ι r ∈ T a c → r = a ∨ r = c := hS.eq_or_eq_of_mem hac₂.1
  have hnotbd : ∀ {r}, ι r ∈ T b d → r = b ∨ r = d := hS.eq_or_eq_of_mem hbd₂.1
  have hlac := hS.len a c hac₂.1
  have hlbd := hS.len b d hbd₂.1
  have scb : s(ι c, ι b) ∈ completeEdges φ {y | y ∈ Q} := Sym2.eq_swap ▸ sbc
  -- there is a leap: `y` sees only the first edge of the diagonal from `a` to `c`, and `y'` only
  -- the last one
  obtain ⟨y, hy, y', hy', hyy, hyT, hcommon⟩ := h.exists_leap (hS.track _ _ hac₂.1)
    (Nat.even_iff.mpr lac) (by omega) hDac sda scb
    (by grind) (by grind) (hS.inj.ne (Ne.symm nbd))
  have hnot : ∀ {u v}, J.Adj u v → pathLength (T u v) ≠ 1 → ι v ∉ startEdge ι T u v :=
    fun huv h1 hv => by
      rcases hS.eq_of_mem_startEdge huv hv with rfl | ⟨-, h⟩
      exacts [huv.ne rfl, h1 h]
  have hE' : ∀ {u v}, J.Adj u v → startEdge ι T u v ∈ H.edgeSet := fun huv =>
    (hS.startEdge_mem_incidenceSet huv).1
  have hy'ac : ¬ G.Adj y' (φ ⟨_, hE' hac₂.1⟩) := fun hadj =>
    hnot hac₂.1 (by omega) ((hyT ⟨_, _⟩ startac).2.mp hadj)
  -- the first edge of this diagonal is in `X₂` and `y'` does not see it, so `y'` is `y₂`
  have hy₂ : y' = y₂ := by
    by_contra hne
    exact hy'ac (((mem_completeEdges ⟨_, _⟩).mp hac₂.2.1) y' ⟨hy', hne⟩).symm
  have hybd : G.Adj y (φ ⟨_, hE' hbd₂.1⟩) :=
    (((mem_completeEdges ⟨_, _⟩).mp hbd₂.2.1) y ⟨hy, hy₂ ▸ hyy.ne⟩).symm
  -- no edge of the other diagonal is seen by both, so `y` and `y'` form a leap on it too, and `y`
  -- sees its first edge
  have hbd : ∀ e : H.edgeSet, (e : Sym2 W) ∈ trackEdges (T b d) →
      (G.Adj y (φ e) ↔ ι b ∈ (e : Sym2 W)) ∧ (G.Adj y' (φ e) ↔ ι d ∈ (e : Sym2 W)) := by
    refine (h.leap_of_no_common (hS.track _ _ hbd₂.1) (Nat.even_iff.mpr lbd) (by omega) scb sda
      (by grind) (by grind) (hS.inj.ne (Ne.symm nac)) hy hy' hyy
      fun e he hey hey' => ?_).resolve_right fun hl =>
        hnot hbd₂.1 (by omega) ((hl ⟨_, _⟩ startbd).2.mp hybd)
    obtain ⟨e', heM', hadj⟩ := hcommon _ hey.symm hey'.symm
    obtain ⟨-, z, hz, hz'⟩ := (adj_iff_edges_meet φ).mp hadj
    exact hmeet (ends_mem_of_mem_trackEdges heM' hz') (ends_mem_of_mem_trackEdges he hz)
  refine ⟨y, hy, y', hy', hyy, hyT, hbd, sbc, sda, ?_, ?_⟩
  · -- the vertex `y` sees the side `cd`
    rw [← hS.startEdge_eq_of_length_one (sq.adj hJ ncd) sq.length_cd]
    refine h.startEdge_mem_completeEdges hy hac₂.1.symm (sq.adj hJ ncd) nad fun hc => ?_
    exact hnot hac₂.1.symm (by rw [hS.pathLength_track_comm hac₂.1]; omega)
      ((hyT ⟨_, hE' hac₂.1.symm⟩ startca).1.mp (((mem_completeEdges ⟨_, _⟩).mp hc) y rfl).symm)
  · -- the vertex `y'` sees the side `ab`
    rw [← hS.startEdge_eq_of_length_one hab.1 sq.length_ab]
    exact h.startEdge_mem_completeEdges hy' hac₂.1 hab.1 (Ne.symm nbc) fun hc =>
      hy'ac (((mem_completeEdges ⟨_, _⟩).mp hc) y' rfl).symm

/-- In the situation of `exists_nonadjacent_of_square` the antipath contains two nonadjacent
vertices as in the last outcome of statement 6.1. -/
private theorem exists_fourCyclePair [Finite V] [Finite U]
    (h : MajorAntipath J φ ι T Q y₁ y₂) (sq : IsSquare T a b c d)
    (hD : ∀ u v, J.Adj u v → pathLength (T u v) ≠ 1 →
      Disjoint (completeEdges φ {y | y ∈ Q}) (trackEdges (T u v)))
    (hab : StartsIn J ι T (extraEdges φ {y | y ∈ Q} y₁) a b) (hac : pathLength (T a c) ≠ 2) :
    ∃ y ∈ Q, ∃ y' ∈ Q, ¬ G.Adj y y' ∧ FourCyclePair φ y y' := by
  obtain ⟨y, hy, y', hy', hyy, hyac, hybd, hbc, hda, hcd, hab'⟩ :=
    h.exists_nonadjacent_of_square sq hD hab hac
  have hJ := h.threeConnected
  have hS := h.subdivision
  have hW := hS.toSubdivWitness
  have hnd := sq.nodup
  have hbr : branchVertices H ⊆ {ι c, ι d, ι a, ι b} := by
    rw [branch_eq_range hJ hS]
    rintro _ ⟨u, rfl⟩
    rcases sq.cover u with rfl | rfl | rfl | rfl <;> simp
  have hsub : ∀ {Z : Set V} {z}, z ∈ Z → completeEdges φ Z ⊆ edgePreimage φ (G.neighborSet z) :=
    fun hz _ ⟨he, hc⟩ => ⟨he, (hc _ hz).symm⟩
  have tac : trackEdges (T c a) = trackEdges (T a c) := by
    rw [hW.rev _ _ (sq.adj hJ (by grind : a ≠ c)), trackEdges_reverse]
  have tbd : trackEdges (T d b) = trackEdges (T b d) := by
    rw [hW.rev _ _ (sq.adj hJ (by grind : b ≠ d)), trackEdges_reverse]
  refine ⟨y, hy, y', hy', hyy.2, ι c, ι d, ι a, ι b, startEdge ι T d b, startEdge ι T a c,
    startEdge ι T b d, startEdge ι T c a,
    ⟨by grind [hW.inj.eq_iff], hcd.1, hda.1, hab'.1, hbc.1, hbr⟩,
    sq.seesFourCycle hJ hS (fun e he => (hyac e he).1) (fun e he => (hybd e he).1) ?_,
    sq.rotate.rotate.seesFourCycle hJ hS (fun e he => (hyac e (tac ▸ he)).2)
      (fun e he => (hybd e (tbd ▸ he)).2) ?_⟩
  · rintro _ (rfl | rfl | rfl)
    exacts [hsub rfl hcd, hsub hy hda, hsub hy hbc]
  · rintro _ (rfl | rfl | rfl)
    exacts [hsub rfl hab', hsub hy' hbc, hsub hy' hda]

/-- In the setting of `MajorAntipath`, suppose that four tracks of length one form a square and that
the other tracks have no edge in `X`. Then `H` has six vertices, or the antipath contains two
nonadjacent vertices as in the last outcome of statement 6.1. This is statement (1) in the proof of
6.1. -/
theorem card_or_fourCyclePair [Finite V] [Finite U]
    (h : MajorAntipath J φ ι T Q y₁ y₂) (sq : IsSquare T a b c d)
    (hD : ∀ u v, J.Adj u v → pathLength (T u v) ≠ 1 →
      Disjoint (completeEdges φ {y | y ∈ Q}) (trackEdges (T u v))) :
    Nat.card W = 6 ∨ ∃ y ∈ Q, ∃ y' ∈ Q, ¬ G.Adj y y' ∧ FourCyclePair φ y y' := by
  by_contra hno
  have hJ := h.threeConnected
  have hS := h.subdivision.toSubdivWitness
  have key₁ : ∀ {Q y₁ y₂} (_ : MajorAntipath J φ ι T Q y₁ y₂) {a b c d}, IsSquare T a b c d →
      (∀ u v, J.Adj u v → pathLength (T u v) ≠ 1 →
        Disjoint (completeEdges φ {y | y ∈ Q}) (trackEdges (T u v))) →
      StartsIn J ι T (extraEdges φ {y | y ∈ Q} y₁) a b →
      Nat.card W = 6 ∨ ∃ y ∈ Q, ∃ y' ∈ Q, ¬ G.Adj y y' ∧ FourCyclePair φ y y' := by
    intro Q y₁ y₂ h a b c d sq hD hab
    by_cases hac : pathLength (T a c) = 2
    · by_cases hbd : pathLength (T b d) = 2
      · exact Or.inl (sq.card_eq_six hJ h.subdivision hac hbd)
      · exact Or.inr (h.exists_fourCyclePair (sq.reflect hJ hS) hD
          (h.edgeClasses.startsIn_comm hab sq.length_ab) hbd)
    · exact Or.inr (h.exists_fourCyclePair sq hD hab hac)
  have key₂ : ∀ {a b c d}, IsSquare T a b c d → ∀ {v w},
      IsSplit J ι T (completeEdges φ {y | y ∈ Q}) a v w → v = b → False := by
    rintro a b c d sq v w ha rfl
    refine hno ?_
    rcases h.edgeClasses.split_of_compl ha with ⟨hv, -⟩ | ⟨hv, -⟩
    · exact key₁ h sq hD hv
    · simpa using key₁ h.symm sq (by simpa using hD) (by simpa using hv)
  have key₃ : ∀ {a b c d}, IsSquare T a b c d → ∀ {v w},
      ¬ IsSplit J ι T (completeEdges φ {y | y ∈ Q}) a v w := by
    intro a b c d sq v w ha
    have h₁ := key₂ sq ha
    have h₂ := key₂ sq ha.symm
    have h₃ := key₂ (sq.reflect hJ hS).rotate ha
    have h₄ := key₂ (sq.reflect hJ hS).rotate ha.symm
    have := sq.cover v
    have := sq.cover w
    have := ha.left.1.ne
    have := ha.right.1.ne
    grind
  obtain ⟨u, v, w, hu⟩ := h.edgeClasses.exists_split
  rcases sq.cover u with rfl | rfl | rfl | rfl
  exacts [key₃ sq hu, key₃ sq.rotate hu, key₃ sq.rotate.rotate hu, key₃ sq.rotate.rotate.rotate hu]

end MajorAntipath

end PaperLib.PerfectGraph
