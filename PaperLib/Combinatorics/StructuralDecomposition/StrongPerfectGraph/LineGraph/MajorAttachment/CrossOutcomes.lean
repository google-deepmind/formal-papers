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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.K33MinusEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.ComplementAppearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.EdgeClasses
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.MajorAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.Square
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks

/-!
# Overshadowed appearances in the complement

This file treats the two exceptional configurations of the even case of statement 6.1. In the first
one `J` is `K₄`, and in the second one `J` is `K₃,₃` and all tracks have length one. In both cases
four edges that are not in `X` form a four-cycle, and with the other edges near it they are part of
a `K₃,₃`. So the antipath gives an overshadowed appearance of `J` in `Gᶜ`.

## Main results

* `MajorAntipath.hasOvershadowedAppearance_compl_of_k4Cross`: the case `J = K₄`
* `MajorAntipath.hasOvershadowedAppearance_compl_of_k33Cross`: the case `J = K₃,₃`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 6.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {U V W : Type*} [Finite U] {G : SimpleGraph V} {J : SimpleGraph U} {H : SimpleGraph W}
  {K : Set V} {φ : H.lineGraph ≃g G.induce K} {ι : U → W} {T : U → U → List W} {Q : List V}
  {y₁ y₂ : V} {a b c d : U}

namespace MajorAntipath

/-- In the setting of `MajorAntipath`, let `Q` be even and let the complete edges for `Q` form the
configuration `IsK4Cross`. Then `Gᶜ` has an overshadowed appearance of `J`. To see this, let `m` be
the middle vertex of the track from `b` to `d`, and let `t` be the second vertex of the track from
`a` to `c`. The rows `t, b, d` and the columns `c, m, a` give `K₃,₃` without two disjoint edges in
`Gᶜ`, and the antipath completes it to a subdivision of `K₄`. -/
theorem hasOvershadowedAppearance_compl_of_k4Cross (h : MajorAntipath J φ ι T Q y₁ y₂)
    (hQ : pathLength Q % 2 = 0) (hc : IsK4Cross J ι T (completeEdges φ {y | y ∈ Q}) a b c d) :
    HasOvershadowedAppearance Gᶜ J := by
  obtain ⟨sq, hbd, hba, hda, hbdN, hdbN, hbc, hdc, hac⟩ := hc
  have hJ := h.threeConnected
  have hS := h.subdivision.toSubdivWitness
  obtain ⟨g⟩ := sq.nonempty_iso_top hJ
  obtain ⟨⟨nab, nac, nad⟩, ⟨nbc, nbd⟩, ncd⟩ :
      (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) ∧ c ≠ d := by
    simpa [and_assoc] using sq.nodup
  -- the track from `a` to `c` is not a single edge, by the colours of its ends
  have hac1 : pathLength (T a c) ≠ 1 := by
    obtain ⟨col, hcol⟩ := hS.exists_parity h.isBipartite
    have h₁ := hcol a b hba.1.symm
    have h₂ := hcol b c hbc.1
    have h₃ := hcol a c hac.1
    rw [sq.length_ab] at h₁
    rw [sq.length_bc] at h₂
    intro h1
    rw [h1] at h₃
    simp at h₁ h₂ h₃
    tauto
  -- the second vertex of a track of length more than one is not a branch-vertex
  have hsecond : ∀ {u v x}, J.Adj u v → pathLength (T u v) ≠ 1 → startEdge ι T u v = s(ι u, x) →
      x ∈ T u v ∧ ∀ p, ι p ≠ x := by
    intro u v x huv hne hx
    refine ⟨ends_mem_of_mem_trackEdges (hS.startEdge_mem_trackEdges huv)
      (hx ▸ Sym2.mem_mk_right _ _), ?_⟩
    rintro p rfl
    obtain rfl | ⟨-, h1⟩ := hS.eq_of_mem_startEdge huv (hx ▸ Sym2.mem_mk_right _ _)
    · exact H.irrefl (H.mem_edgeSet.mp (hx ▸ (hS.startEdge_mem_incidenceSet huv).1))
    · exact hne h1
  -- `m` is the middle vertex from `b` to `d`, and `t` is the second vertex from `a` to `c`
  obtain ⟨m, hbm, hdm⟩ := hS.exists_middle_of_length_two hbdN.1 hbd
  obtain ⟨t, hat⟩ : ∃ t, startEdge ι T a c = s(ι a, t) := ⟨_, rfl⟩
  obtain ⟨hmT, hm⟩ := hsecond hbdN.1 (by omega) hbm
  obtain ⟨htT, ht⟩ := hsecond hac.1 hac1 hat
  have hmac : m ∉ T a c := fun h' => by
    obtain ⟨r, hr, -⟩ := hS.eq_end_of_mem_two_tracks hbdN.1 hac.1 (by simp [nab.symm, nbc]) hmT h'
    exact hm r hr.symm
  have htm : t ≠ m := fun h' => hmac (h' ▸ htT)
  -- the sides of the square are single edges
  have e₁ := hS.startEdge_eq_of_length_one hba.1
    ((hS.pathLength_track_comm hba.1.symm).trans sq.length_ab)
  have e₂ := hS.startEdge_eq_of_length_one hda.1 sq.length_da
  have e₃ := hS.startEdge_eq_of_length_one hbc.1 sq.length_bc
  have e₄ := hS.startEdge_eq_of_length_one hdc.1
    ((hS.pathLength_track_comm hdc.1.symm).trans sq.length_cd)
  have hmem : ∀ {u v}, StartsIn J ι T (completeEdges φ {y | y ∈ Q})ᶜ u v →
      startEdge ι T u v ∈ H.edgeSet \ completeEdges φ {y | y ∈ Q} :=
    fun h' => ⟨(hS.startEdge_mem_incidenceSet h'.1).1, h'.2⟩
  have hca : ∀ p, ι p ∈ startEdge ι T c a → p = c := fun p hp =>
    (hS.eq_of_mem_startEdge hac.1.symm hp).resolve_right fun h' =>
      hac1 ((hS.pathLength_track_comm hac.1.symm).trans h'.2)
  -- the rows are `t, b, d` and the columns are `c, m, a`
  refine h.hasOvershadowedAppearance_compl_of_cross hQ isSubdivisionWith_k33ModelMinusTwo
    inf_le_left (a := 0) (b := 1) rfl rfl (by decide) (by rw [k4MinusEdge_sup_edge]; exact g.symm)
    (r := ![t, ι b, ι d]) (c := ![ι c, m, ι a]) ?_ ?_ ?_ (h.edgeClasses.mem_branchVertices b)
    (h.edgeClasses.mem_branchVertices d) (h.edgeClasses.mem_branchVertices a)
    ⟨startEdge ι T c a, (hS.startEdge_mem_incidenceSet hac.1.symm).1⟩ ?_
  · -- the six vertices are different
    refine Fintype.nodup_map_univ_iff_injective.mp
      (show [t, ι b, ι d, ι c, m, ι a].Nodup from ?_)
    simp [hS.inj.eq_iff, (ht _).symm, (hm _).symm, hm, htm, nab.symm, nad.symm, nbc, nbd, ncd.symm,
      nac.symm]
  · -- the edges `ta`, `bc` and `dc` are complete
    intro p hp hp0
    obtain rfl | rfl | rfl : p = (0, 2) ∨ p = (1, 0) ∨ p = (2, 0) := by
      revert p
      decide
    · exact Sym2.eq_swap ▸ hat ▸ hac.2
    · exact e₃ ▸ hbc.2
    · exact e₄ ▸ hdc.2
  · -- the edges from `b` and `d` to `m` and `a` are not complete
    intro i j hi hj
    have : (i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2) := by omega
    obtain ⟨rfl | rfl, rfl | rfl⟩ := this
    exacts [hbm ▸ hmem hbdN, e₁ ▸ hmem hba, hdm ▸ hmem hdbN, e₂ ▸ hmem hda]
  · -- the first edge of the track from `c` to `a` contains none of `b`, `d`, `m` and `a`
    intro i hi
    have hmca : m ∉ startEdge ι T c a := fun h' => hmac (by
      have := ends_mem_of_mem_trackEdges (hS.startEdge_mem_trackEdges hac.1.symm) h'
      rwa [hS.rev _ _ hac.1, List.mem_reverse] at this)
    obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
    exacts [⟨fun h' => nbc (hca _ h'), hmca⟩,
      ⟨fun h' => ncd (hca _ h').symm, fun h' => nac (hca _ h')⟩]

/-- In the setting of `MajorAntipath`, let `Q` be even, let the complete edges for `Q` form the
configuration `IsK33Cross`, and let all tracks have length one. Then `Gᶜ` has an overshadowed
appearance of `J`. In it the antipath takes the place of the edge in row `2` and column `2`, and the
vertex of this edge sees all other edges at the ends of the new track. -/
theorem hasOvershadowedAppearance_compl_of_k33Cross (h : MajorAntipath J φ ι T Q y₁ y₂)
    (hQ : pathLength Q % 2 = 0) {g : completeBipartiteGraph (Fin 3) (Fin 3) ≃g J}
    (hX : IsK33Cross J ι T (completeEdges φ {y | y ∈ Q}) g)
    (hg : ∀ i j, pathLength (T (g (Sum.inl i)) (g (Sum.inr j))) = 1) :
    HasOvershadowedAppearance Gᶜ J := by
  have hS := h.subdivision.toSubdivWitness
  have hadj : ∀ i j, J.Adj (g (Sum.inl i)) (g (Sum.inr j)) := fun i j =>
    g.map_adj_iff.mpr (by simp)
  have he : ∀ i j, startEdge ι T (g (Sum.inl i)) (g (Sum.inr j)) =
      s(ι (g (Sum.inl i)), ι (g (Sum.inr j))) := fun i j =>
    hS.startEdge_eq_of_length_one (hadj i j) (hg i j)
  have hE : ∀ i j, s(ι (g (Sum.inl i)), ι (g (Sum.inr j))) ∈ H.edgeSet := fun i j =>
    he i j ▸ (hS.startEdge_mem_incidenceSet (hadj i j)).1
  have h2 : ∀ i : Fin 3, i + 2 = 2 ↔ i = 0 := by decide
  refine h.hasOvershadowedAppearance_compl_of_cross hQ (isSubdivisionWith_self _) le_rfl
    (a := 0) (b := 3) rfl rfl (by decide)
    (by
      have h' := k33ModelMinus_sup_edge (0, 0)
      exact h' ▸ k33ModelIso.symm.trans g)
    (r := fun i => ι (g (Sum.inl (i + 2)))) (c := fun j => ι (g (Sum.inr (j + 2)))) ?_ ?_ ?_
    (h.edgeClasses.mem_branchVertices _) (h.edgeClasses.mem_branchVertices _)
    (h.edgeClasses.mem_branchVertices _) ⟨_, hE 2 2⟩ ?_
  · rw [show Sum.elim _ _ = ι ∘ g ∘ Sum.map (· + 2) (· + 2) by ext (i | i) <;> rfl]
    exact hS.inj.comp (g.injective.comp (Function.Injective.sumMap (add_left_injective 2)
      (add_left_injective 2)))
  · rintro ⟨i, j⟩ hp hij
    have hne : ¬ (i = 0 ∧ j = 0) := by
      rintro ⟨rfl, rfl⟩
      exact absurd hp (by decide)
    have := (hX.startsIn (i + 2) (j + 2) (by simpa [h2] using hne)).2
    rwa [ite_eq_left (by simpa [h2] using hij), he] at this
  · intro i j hi hj
    have := (hX.startsIn (i + 2) (j + 2) (by simp [h2, hi])).2
    rw [ite_eq_right (by simp [h2, hi, hj]), he] at this
    exact ⟨hE _ _, this⟩
  · intro i hi
    simp [hS.inj.eq_iff, h2, hi]

end MajorAntipath

end PaperLib.PerfectGraph
