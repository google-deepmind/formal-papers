/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.OptimalCounterexample
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.AntipathHead
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.BlockFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.LaterComplete
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.SecondMissed
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OneSidedStrip.AnticompleteVertex
import Mathlib.Tactic.TypeStar

/-!
# No optimal counterexample

The last argument builds a connected set and an anticonnected set and applies the one-sided strip
lemma to the path `x₂-z-x₁-p_h`. Every vertex of the anticonnected set has a neighbour in the
connected set without its end, which contradicts the lemma.

## Main definitions

* `StripApplicationData`: the data for the final application of the one-sided strip lemma

## Main results

* `optimal_counterexample_absurd`: no optimal counterexample exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The data for the one-sided strip lemma: a connected set `F`, an anticonnected set `T` disjoint
from it, and a path `a-a₀-b₀-b` with the required properties, together with the fact that every
vertex of `T` has a neighbour in `F \ {a}`. -/
private structure StripApplicationData (G : SimpleGraph V) where
  /-- The connected set `F` for the one-sided strip lemma. -/
  F : Set V
  /-- The anticonnected set `T` disjoint from `F`. -/
  T : Set V
  /-- The `T`-complete vertex outside `F ∪ T` whose unique neighbour in `F` is `a`. -/
  a₀ : V
  /-- The `T`-complete vertex outside `F ∪ T` whose unique neighbour in `F` is `b`. -/
  b₀ : V
  /-- The vertex of `F` adjacent to `a₀`, such that `F \ {a}` stays connected. -/
  a : V
  /-- The vertex of `F` adjacent to `b₀`, forming the other end of `[a, a₀, b₀, b]`. -/
  b : V
  hFT : Disjoint F T
  hF : ConnectedSet G F
  hT : AnticonnectedSet G T
  ha₀ : a₀ ∉ F ∪ T
  hb₀ : b₀ ∉ F ∪ T
  ha : a ∈ F
  hb : b ∈ F
  hpath : IsPathList G [a, a₀, b₀, b]
  ha₀T : VertexComplete G a₀ T
  hb₀T : VertexComplete G b₀ T
  haT : ¬ VertexComplete G a T
  hbT : ¬ VertexComplete G b T
  ha₀F : {f ∈ F | G.Adj a₀ f} = {a}
  hb₀F : {f ∈ F | G.Adj b₀ f} = {b}
  hFa : ConnectedSet G (F \ {a})
  hhit : ∀ y ∈ T, ∃ f ∈ F \ {a}, G.Adj y f

/-- Verifies the four-vertex strip path, unique neighbour sets in `F`, and hitting condition for
`T`. -/
private theorem strip_path_and_neighbors {G : SimpleGraph V} {z : V}
    (c : EvenEdgeCounterexample G z) (blocks : AntipathBlocks G c.X c.Y)
    (last : LastNeighborContext c blocks) {x₂ : V} {r : List V}
    (hx : blocks.qX = blocks.x₁ :: x₂ :: r) {j : ℕ} (hj : j < c.core.p.length)
    (hjh : last.h + 1 < j)
    (hjX : VertexComplete G (c.core.p[j]'hj) (c.X \ {blocks.x₁}))
    (hmiss : ¬ G.Adj (c.core.p[last.h]'last.h_lt_length) x₂)
    (hx₁x₂ : blocks.x₁ ≠ x₂) (hx₁T : blocks.x₁ ∉ {v | v ∈ r ++ blocks.qY})
    (hx₁x₂no : ¬ G.Adj blocks.x₁ x₂) (hx₁X : blocks.x₁ ∈ c.X) (hx₂X : x₂ ∈ c.X) :
    let ph := c.core.p[last.h]'last.h_lt_length
    let tail : Set V := {v | v ∈ c.core.p.drop last.h}
    let F : Set V := tail ∪ {x₂}
    let T : Set V := {v | v ∈ r ++ blocks.qY}
    IsPathList G [x₂, z, blocks.x₁, ph] ∧
      {f ∈ F | G.Adj z f} = {x₂} ∧
      {f ∈ F | G.Adj blocks.x₁ f} = {ph} ∧
      (∀ y ∈ T, ∃ f ∈ tail, G.Adj y f) := by
  intro ph tail F T
  have htailP : ∀ v ∈ tail, v ∈ c.core.p := fun v hv => List.drop_subset _ _ hv
  have hx₂P : x₂ ∉ c.core.p := fun hv => c.core.notMem_X _ hv hx₂X
  have hphP : ph ∈ c.core.p := List.getElem_mem _
  have hphTail : ph ∈ tail :=
    (mem_drop_iff_exists_index _ _ _).mpr ⟨last.h, last.h_lt_length, le_rfl, rfl⟩
  have hpjTail : c.core.p[j]'hj ∈ tail :=
    (mem_drop_iff_exists_index _ _ _).mpr ⟨j, hj, by omega, rfl⟩
  have hpnP : c.core.pₙ ∈ c.core.p := mem_of_getLast?_eq_some c.core.isPathFrom.getLast?_eq
  have hpLast := getElem_last_of_getLast? c.core.isPathFrom.getLast?_eq
    (path_length_pos c.core.isPathFrom.isPathList)
  have hpnTail : c.core.pₙ ∈ tail :=
    (mem_drop_iff_exists_index _ _ _).mpr ⟨c.core.p.length - 1, by omega, by omega, hpLast⟩
  have hzx₁ : G.Adj z blocks.x₁ := c.vertexComplete_z _ (Or.inl hx₁X)
  have hzx₂ : G.Adj z x₂ := c.vertexComplete_z _ (Or.inl hx₂X)
  have hphx₂ : ph ≠ x₂ := fun he => hx₂P (he ▸ hphP)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply isPathList_four
    · have hzneph : z ≠ ph := fun he => c.core.z_notMem
        (List.mem_iff_getElem.mpr ⟨last.h, last.h_lt_length, he.symm⟩)
      have hxph : blocks.x₁ ≠ ph := last.adj_getElem_h.ne
      simp [hzx₂.ne.symm, hx₁x₂.symm, hphx₂.symm, hzx₁.ne, hzneph, hxph]
    · exact hzx₂.symm
    · exact hzx₁
    · exact last.adj_getElem_h
    · exact fun ha => hx₁x₂no ha.symm
    · exact fun ha => hmiss ha.symm
    · exact c.core.vertexAnticomplete_z ph hphP
  · ext f
    refine ⟨fun ⟨hf, ha⟩ =>
      hf.elim (fun h => (c.core.vertexAnticomplete_z f (htailP f h) ha).elim) id,
      fun hf => ?_⟩
    have he : f = x₂ := hf
    subst f; exact ⟨Or.inr rfl, hzx₂⟩
  · ext f
    refine ⟨fun ⟨hf, ha⟩ => ?_, fun hf => ?_⟩
    · rcases hf with hf | hf
      · obtain ⟨i, hi, hhi, he⟩ := (mem_drop_iff_exists_index _ _ _).mp hf
        have hle := last.le_h_of_adj i hi (he ▸ ha)
        have hie : i = last.h := by omega
        subst i; exact he.symm
      · have he : f = x₂ := hf
        exact (hx₁x₂no (he ▸ ha)).elim
    · have he : f = ph := hf
      subst f; exact ⟨Or.inl hphTail, last.adj_getElem_h⟩
  · intro y hy
    rcases List.mem_append.mp hy with hyr | hyY
    · have hyX : y ∈ c.X := (blocks.mem_qX_iff _).mp (by simp [hx, hyr])
      have hynex : y ≠ blocks.x₁ := fun he => hx₁T (he ▸ List.mem_append_left blocks.qY hyr)
      exact ⟨c.core.p[j]'hj, hpjTail, (hjX y ⟨hyX, hynex⟩).symm⟩
    · have hyY' := (blocks.mem_qY_iff y).mp hyY
      exact ⟨c.core.pₙ, hpnTail, ((c.core.vertexComplete_Y_iff _ hpnP).mpr rfl y hyY').symm⟩

/-- Constructs the one-sided strip application data from an optimal counterexample. -/
private theorem final_setup [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (z : V)
    (c : EvenEdgeCounterexample G z) (hopt : IsOptimalCounterexample c)
    (hfirst : ∀ w ∈ c.core.p,
      (VertexComplete G w c.X ↔ w = c.core.p₁))
    (blocks : AntipathBlocks G c.X c.Y)
    (firstMiss : FirstMissContext c.core.p₁ blocks)
    (h4 : EvenCompleteEdgesOnIntervals c blocks firstMiss)
    (last : LastNeighborContext c blocks)
    (h5 : 0 < last.h) :
    Nonempty (StripApplicationData G) := by
  classical
  obtain ⟨j, hj, hjh, hjW⟩ := exists_later_complete_vertex
    c hopt hfirst blocks firstMiss h4 last h5
  have hjX : VertexComplete G (c.core.p[j]'hj) (c.X \ {blocks.x₁}) :=
    fun v hv => hjW v (Or.inl hv)
  have hmiss := not_adj_second_of_last_neighbour hG c hfirst blocks last h5 j hj hjh hjX
  obtain ⟨x₂, r, hx⟩ := AntipathBlocks.exists_qX_eq_cons_cons blocks
  have hx₂idx : blocks.qX[1]'blocks.one_lt_length_qX = x₂ := by
    simp only [hx, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [hx₂idx] at hmiss
  let ph := c.core.p[last.h]'last.h_lt_length
  let pj := c.core.p[j]'hj
  let T : Set V := {v | v ∈ r ++ blocks.qY}
  let tail : Set V := {v | v ∈ c.core.p.drop last.h}
  let F : Set V := tail ∪ {x₂}
  have hRne : r ++ blocks.qY ≠ [] := fun he => by
    have hY := blocks.one_lt_length_qY
    rw [(List.append_eq_nil_iff.mp he).2] at hY
    simp at hY
  obtain ⟨hT, hx₁x₂, hx₁T, hx₂T, hx₁x₂no, hx₁comp, hx₂not⟩ :=
    head_pair_facts
      (by simpa only [hx, List.cons_append] using blocks.isAntipathFrom.isAntipathList.isPathList)
        hRne
  have hx₁X : blocks.x₁ ∈ c.X := (blocks.mem_qX_iff _).mp (mem_of_head?_eq_some blocks.head?_qX_eq)
  have hx₂X : x₂ ∈ c.X := (blocks.mem_qX_iff _).mp (by simp [hx])
  have hTsub : T ⊆ c.X ∪ c.Y := fun v hv => (List.mem_append.mp hv).elim
    (fun hvr => Or.inl ((blocks.mem_qX_iff _).mp (by simp [hx, hvr])))
    (fun hvY => Or.inr ((blocks.mem_qY_iff _).mp hvY))
  have hYsub : c.Y ⊆ T := fun v hv => List.mem_append_right _ ((blocks.mem_qY_iff v).mpr hv)
  have htailP : ∀ v ∈ tail, v ∈ c.core.p := fun v hv => List.drop_subset _ _ hv
  have hx₁P : blocks.x₁ ∉ c.core.p := fun hv => c.core.notMem_X _ hv hx₁X
  have hx₂P : x₂ ∉ c.core.p := fun hv => c.core.notMem_X _ hv hx₂X
  have hphP : ph ∈ c.core.p := List.getElem_mem _
  have hphTail : ph ∈ tail :=
    (mem_drop_iff_exists_index _ _ _).mpr ⟨last.h, last.h_lt_length, le_rfl, rfl⟩
  have hpjTail : pj ∈ tail :=
    (mem_drop_iff_exists_index _ _ _).mpr ⟨j, hj, by omega, rfl⟩
  have hpLast := getElem_last_of_getLast? c.core.isPathFrom.getLast?_eq
    (path_length_pos c.core.isPathFrom.isPathList)
  have hphnepn : ph ≠ c.core.pₙ := fun he => by
    have hidx := c.core.isPathFrom.nodup.getElem_inj_iff.mp (he.trans hpLast.symm); omega
  have hphnot : ¬ VertexComplete G ph T := fun hc =>
    hphnepn ((c.core.vertexComplete_Y_iff ph hphP).mp (fun v hv => hc v (hYsub hv)))
  have htailconn : ConnectedSet G tail :=
    connectedSet_setOf_mem_of_isChain ((isChain_of_isPathList c.core.isPathFrom.isPathList).drop _)
  have hFconn : ConnectedSet G F :=
    connectedSet_union_singleton htailconn ⟨pj, hpjTail, (hjX x₂ ⟨hx₂X, hx₁x₂.symm⟩).symm⟩
  have hdiff : F \ {x₂} = tail := by
    ext v
    refine ⟨fun ⟨hv, hne⟩ => hv.elim id (fun h => (hne h).elim),
      fun hv => ⟨Or.inl hv, fun he => hx₂P (he ▸ htailP v hv)⟩⟩
  have hFT : Disjoint F T := Set.disjoint_left.mpr fun v hv hvT => hv.elim
    (fun h => (hTsub hvT).elim (c.core.notMem_X v (htailP v h)) (c.core.notMem_Y v (htailP v h)))
    (fun h => hx₂T (h ▸ hvT))
  have hznotF : z ∉ F := fun h => h.elim (fun hz => c.core.z_notMem (htailP z hz))
    (fun hz => c.z_notMem_union (Or.inl (hz ▸ hx₂X)))
  have hx₁notF : blocks.x₁ ∉ F := fun h => h.elim (fun hv => hx₁P (htailP _ hv)) hx₁x₂
  obtain ⟨hpath, hzF, hx₁F, hhitTail⟩ :=
    strip_path_and_neighbors c blocks last hx hj hjh hjX hmiss hx₁x₂ hx₁T hx₁x₂no hx₁X hx₂X
  exact ⟨{
    F := F, T := T, a₀ := z, b₀ := blocks.x₁, a := x₂, b := ph
    hFT := hFT, hF := hFconn, hT := hT
    ha₀ := fun h => h.elim hznotF (fun hz => c.z_notMem_union (hTsub hz))
    hb₀ := fun h => h.elim hx₁notF hx₁T
    ha := Or.inr rfl, hb := Or.inl hphTail, hpath := hpath
    ha₀T := fun v hv => c.vertexComplete_z v (hTsub hv), hb₀T := hx₁comp
    haT := hx₂not, hbT := hphnot, ha₀F := hzF, hb₀F := hx₁F
    hFa := hdiff.symm ▸ htailconn
    hhit := fun y hy => by rw [hdiff]; exact hhitTail y hy }⟩

/-- The one-sided strip lemma refutes `StripApplicationData`. -/
private theorem finalSetup_absurd [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (s : StripApplicationData G) : False := by
  classical
  obtain ⟨y, hyT, hyanti⟩ :=
    exists_anticomplete_of_strip
      G hG s.F s.T s.hFT s.hF s.hT
      s.a₀ s.b₀ s.a s.b s.ha₀ s.hb₀ s.ha s.hb s.hpath
      s.ha₀T s.hb₀T s.haT s.hbT s.ha₀F s.hb₀F s.hFa
  obtain ⟨f, hf, hyf⟩ := s.hhit y hyT
  exact (hyanti f hf) hyf

/-- Let `G` be in `F₇`. An optimal counterexample to the odd edge count theorem does not exist. -/
theorem optimal_counterexample_absurd [Finite V]
    (G : SimpleGraph V) (hG : InF7 G) (z : V)
    (c : EvenEdgeCounterexample G z) (hopt : IsOptimalCounterexample c) : False := by
  classical
  have hfirst := first_unique_of_optimal G hG z c hopt
  have h2 := twoDeletableOutcome_of_optimal G hG z c hopt hfirst
  obtain ⟨blocks⟩ := nonempty_antipathBlocks G hG z c hopt hfirst h2
  obtain ⟨firstMiss⟩ := exists_first_miss G c blocks
  have h4 := evenCompleteEdgesOnIntervals_of_optimal G hG z c hopt hfirst blocks firstMiss
  obtain ⟨last⟩ := exists_last_neighbor G c blocks
  have h5 := last_neighbour_index_pos G hG z c hopt hfirst blocks firstMiss last
  obtain ⟨s⟩ := final_setup G hG z c hopt hfirst blocks firstMiss h4 last h5
  exact finalSetup_absurd G hG s

end PaperLib.PerfectGraph
