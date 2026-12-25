/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.AttachmentOutcome
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.CompleteAntipaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.LocalSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.MajorVertices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.OddLengths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.ShortAntipaths
import Mathlib.Tactic.TypeStar

/-!
# The attachment theorem for knots

Let `G` be Berge, with no appearance of an enlargement of `K₄` in `G` or its complement, and no
overshadowed appearance of `K₄` in either. Let `F` be a connected set off a knot whose attachments
in the knot are not local. This file shows that `F` has one of the four outcomes in
`Knot.AttachmentOutcome`.

In a Berge graph both antipaths or both paths of the knot have length one. The first case is treated
in another file. In the second case the knot of the complement graph has short antipaths, so the
first case applies there, but only to sets that are connected in the complement. If some vertex `f`
of `F` misses in the complement two vertices of a corner, then we apply the first case to `{f}`. The
outcomes for a single vertex in the complement are outcomes for the same vertex in `G`.

Otherwise the major attachment theorem or the theorem of Roussel and Rubio gives two vertices of `F`
that are nonadjacent in the complement and see the antipaths `Q j` there as the two ends of a path
`P i` do. In `G` these two vertices are adjacent and copy the two ends of `P i`, which is the third
outcome.

## Main results

* `Knot.attachmentOutcome_of_not_isLocal`: the attachment theorem for knots

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 9.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

namespace Knot

variable {V : Type*} {G : SimpleGraph V} (k : Knot G) {F : Set V}

/-- For a vertex off the knot, the neighbours in the complement graph are the nonneighbours. -/
private theorem compl_adj_iff {f : V} (hf : f ∉ k.verts) {w : V} (hw : w ∈ k.verts) :
    Gᶜ.Adj f w ↔ ¬ G.Adj f w := by
  rw [SimpleGraph.compl_adj, and_iff_right fun h : f = w => hf (h ▸ hw)]

/-- Let `f` be a vertex of `F` off the knot. If `{f}` has one of the four outcomes for the knot of
the complement graph, and the neighbours of `f` in the complement do not resolve that knot, then `F`
has one of the four outcomes for the knot. The second and the fourth outcome exchange their roles.
-/
private theorem attachmentOutcome_of_compl_singleton (hF : F ⊆ k.vertsᶜ) {f : V} (hf : f ∈ F)
    (hres : ¬ k.compl.Resolves (Gᶜ.neighborSet f)) (h : k.compl.AttachmentOutcome {f}) :
    k.AttachmentOutcome F := by
  have hfK := hF hf
  have hPV : ∀ {i w}, w ∈ k.P i → w ∈ k.verts := fun hw => Or.inl ⟨_, hw⟩
  have hQV : ∀ {j w}, w ∈ k.Q j → w ∈ k.verts := fun hw => Or.inr ⟨_, hw⟩
  -- the complement graph on the vertices of the knot
  have hiff : ∀ {w x}, w ∈ k.verts → x ∈ k.verts → w ≠ x → (Gᶜ.Adj f w ↔ Gᶜ.Adj x w) →
      (G.Adj f w ↔ G.Adj x w) := by
    intro w x hw hx hne h
    rw [k.compl_adj_iff hfK hw, SimpleGraph.compl_adj, and_iff_right hne.symm] at h
    exact not_iff_not.mp h
  rcases h with ⟨f', rfl, h⟩ | ⟨j, t, R, r₁, r₂, hR, h⟩ | ⟨j, t, R, r₁, r₂, hR, h, -⟩ |
    ⟨i, s, f', rfl, hoff, w, hw, hne, hadj⟩
  · exact absurd h hres
  · obtain ⟨h₁, h₂⟩ := h.isPathFrom.ends_mem
    obtain rfl := hR _ h₁
    obtain rfl := hR _ h₂
    obtain ⟨w, hw, hne, hadj⟩ := h.exists_adj
    refine Or.inr (Or.inr (Or.inr ⟨j, t, r₂, hf, fun v hv => ?_, w, hw, hne,
      (k.compl_adj_iff hfK (hQV hw)).mp hadj⟩))
    exact hiff ((k.compl.mem_verts_iff j).mpr (Or.inr hv)).symm (hQV (k.q_mem j t))
      (fun h' => k.compl.notMem_P_of_mem_offP hv (h' ▸ k.q_mem j t)) (h.adj_iff v hv)
  · obtain ⟨h₁, h₂⟩ := h.isPathFrom.ends_mem
    exact absurd ((hR _ h₁).trans (hR _ h₂).symm) (h.isPathFrom.ends_ne h.odd.pos)
  · have hmem : ∀ {v}, v ∈ [f'] ↔ v = f' := List.mem_singleton
    refine Or.inr (Or.inl ⟨i, s, [f'], f', f', fun v hv => hmem.mp hv ▸ hf,
      ⟨isPathFrom_singleton G f', rfl, fun v hv => ?_, fun v hv hne => absurd (hmem.mp hv) hne,
        ⟨w, hw, hne, ?_⟩, fun v hv hne => absurd (hmem.mp hv) hne⟩⟩)
    · exact hiff ((k.mem_verts_iff i).mpr (Or.inr hv)) (hPV (k.p_mem i s))
        (fun h' => k.notMem_P_of_mem_offP hv (h' ▸ k.p_mem i s)) (hoff v hv)
    · exact not_not.mp fun h => hadj ((k.compl_adj_iff hfK (hPV hw)).mpr h)

/-- Let the paths of the knot have length one. If in the complement graph a vertex `y` off the knot
sees the antipaths as the end `p i s` does, then `y` copies `p i s`, and on `P i` it sees at most
this end. -/
private theorem adj_iff_of_seesAs (hP : ∀ i, pathLength (k.P i) = 1) {y : V} (hy : y ∉ k.verts)
    {i s : Fin 2} (h : k.compl.SeesAs y i s) :
    (∀ w ∈ k.offP i, (G.Adj y w ↔ G.Adj (k.p i s) w)) ∧ ∀ w ∈ k.P i, G.Adj y w → w = k.p i s := by
  have hend : ∀ {i' w}, w ∈ k.P i' → ∃ s', w = k.p i' s' := fun hw =>
    (k.compl.mem_Q_iff (hP _)).mp hw
  refine ⟨fun w hw => ?_, fun w hw hyw => ?_⟩
  · rcases hw with hw | ⟨j, hw⟩
    · refine iff_of_false (fun hyw => ?_) (k.anticomplete i _ (k.p_mem i s) w hw)
      obtain ⟨s', rfl⟩ := hend hw
      exact (by decide : ∀ i : Fin 2, i + 1 ≠ i) i (h.eq_of_not_adj fun h' => h'.2 hyw).1
    · have hw' := h.adj_iff hw
      rw [k.compl_adj_iff hy (Or.inr ⟨j, hw⟩)] at hw'
      refine not_iff_not.mp (hw'.trans ?_)
      rw [k.not_adj_iff i j s w hw, add_assoc]
      exact Iff.rfl
  · obtain ⟨s', rfl⟩ := hend hw
    rw [(h.eq_of_not_adj fun h' => h'.2 hyw).2]

/-- Let `G` be Berge, with no appearance of an enlargement of `K₄` in `G` or its complement, and no
overshadowed appearance of `K₄` in `G` or its complement. Let `F` be a connected set off a knot,
whose set of attachments in the knot is not local. Then one of the four outcomes in
`AttachmentOutcome` holds: the neighbours of a vertex of `F` resolve the knot, or a path in `F`
copies one end or both ends of a path of the knot, or a vertex of `F` copies an end of an antipath
of the knot. This is statement 9.3 of Chudnovsky, Robertson, Seymour and Thomas (2006), with a
weaker last outcome. There the vertex of `F` that copies one end of an antipath is not adjacent to
the other end, which is not true in general. Here it only has some nonneighbour on the antipath
other than the end that it copies. -/
theorem attachmentOutcome_of_not_isLocal [Finite V] (hG : IsBerge G)
    (hnoenl : ¬ EnlargementAppearsInEither G (⊤ : SimpleGraph (Fin 4)))
    (hnoover : ¬ HasOvershadowedAppearance G (⊤ : SimpleGraph (Fin 4)))
    (hnoover' : ¬ HasOvershadowedAppearance Gᶜ (⊤ : SimpleGraph (Fin 4))) (hF : F ⊆ k.vertsᶜ)
    (hconn : ConnectedSet G F) (hloc : ¬ k.IsLocal (attachments G F k.verts)) :
    k.AttachmentOutcome F := by
  by_cases hQ : ∀ j, pathLength (k.Q j) = 1
  · exact k.attachmentOutcome_of_short_antipaths hG hQ hnoenl hnoover hF hconn hloc
  have hP : ∀ i, pathLength (k.P i) = 1 := (k.odd_and_short hG).2.2.resolve_right hQ
  have hV : k.compl.verts = k.verts := Set.ext fun v => or_comm
  by_cases hminor : ∃ f ∈ F, ¬ ∀ u, (k.compl.corner u \ Gᶜ.neighborSet f).Subsingleton
  · -- a vertex that is not major in the complement
    obtain ⟨f, hf, hnot⟩ := hminor
    by_cases hres : k.Resolves (G.neighborSet f)
    · exact Or.inl ⟨f, hf, hres⟩
    refine k.attachmentOutcome_of_compl_singleton hF hf
      (fun h => hnot ((k.compl.resolves_iff hP).mp h).1)
      (k.compl.attachmentOutcome_of_short_antipaths hG.compl hP
        (fun h => hnoenl (enlargementAppearsInEither_compl.mp h)) hnoover' ?_
        (connectedSet_singleton _ _) fun h => hres ?_)
    · rintro _ rfl
      exact hV ▸ hF hf
    · refine k.resolves_iff_isLocal_compl.mpr (h.congr fun v hv => ?_)
      have hadj := k.compl_adj_iff (hF hf) (hV ▸ hv)
      refine ⟨?_, fun h' => ⟨hv, f, rfl, (hadj.mpr h').symm⟩⟩
      rintro ⟨-, _, rfl, h'⟩
      exact hadj.mp h'.symm
  -- every vertex is major in the complement
  push Not at hminor
  have hanti : AnticonnectedSet Gᶜ F := hconn.anticonnectedSet_compl
  have hlong : ∃ j, pathLength (k.compl.P j) ≠ 1 := not_forall.mp hQ
  have hres : ¬ k.compl.Resolves {x | VertexComplete Gᶜ x F} := fun h => hloc <| by
    refine k.isLocal_iff_resolves_compl.mpr (h.congr fun v hv => ?_)
    rw [hV] at hv
    refine ⟨fun hv' h' => ?_, fun h' f hf => ?_⟩
    · obtain ⟨-, f, hf, hadj⟩ := h'
      exact (hv' f hf).2 hadj
    · exact ⟨fun he => hF hf (he ▸ hv), fun hadj => h' ⟨hv, f, hf, hadj⟩⟩
  obtain ⟨y, hy, y', hy', hyy', i, s, h, h'⟩ : ∃ y ∈ F, ∃ y' ∈ F, ¬ Gᶜ.Adj y y' ∧
      ∃ i s, k.compl.SeesAs y i s ∧ k.compl.SeesAs y' i (s + 1) := by
    by_cases hsat : ∀ u, (k.compl.corner u \ {x | VertexComplete Gᶜ x F}).Subsingleton
    · exact k.compl.exists_seesAs_of_subsingleton hG.compl hP hlong hanti hsat hres
    · exact k.compl.exists_seesAs_of_not_subsingleton hG.compl hP hlong hnoover'
        (by rwa [compl_compl]) (hV ▸ hF) hanti hminor hsat
  have hne : y ≠ y' := by
    rintro rfl
    have hq := (h'.adj_iff (k.q_mem 0 _)).mp ((h.adj_iff (k.q_mem 0 _)).mpr rfl)
    exact (by decide : ∀ s a : Fin 2, s + a ≠ s + 1 + a) _ _ (k.q_injective 0 hq)
  obtain ⟨hoff, hPi⟩ := k.adj_iff_of_seesAs hP (hF hy) h
  obtain ⟨hoff', hPi'⟩ := k.adj_iff_of_seesAs hP (hF hy') h'
  exact k.attachmentOutcome_of_adj hy hy' (adj_of_not_compl_adj hne hyy') i s hoff hoff' hPi hPi'

end Knot

end PaperLib.PerfectGraph
