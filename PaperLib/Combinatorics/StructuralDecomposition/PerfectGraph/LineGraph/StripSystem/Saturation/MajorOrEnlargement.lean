/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ChoiceFormsLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.PrescribedRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ReversedRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Saturation.AdjacentChoices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Saturation.ForkCount
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Saturation.K4.Outcome
import Mathlib.Tactic.TypeStar

/-!
# The saturation theorem for strip systems

Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and suppose the
system is nondegenerate if `J` is `K₄`. Let `X` be the set of neighbours of a vertex `y` outside the
system. This file states that if `X` saturates the line graph formed by one choice of rungs, then
`X` saturates the strip system, or some `J`-enlargement has a nondegenerate appearance, or `J` is
`K₄` and some appearance of `J` is overshadowed. If `X` does not saturate the strip system, then two
first ends at one vertex `u` miss `X`, and a choice of rungs through them is not saturated. Changing
a saturated choice into this one, one edge at a time, gives two choices that differ on one edge, the
first saturated and the second not. The file on forking vertices then gives the conclusion unless
`J` is `K₄`, and the files on the case `J = K₄` finish the proof.

## Main results

* `saturatesStripSystem_or_enlargement_or_overshadowed`: the saturation theorem for strip systems

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 8.4)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- If every choice of rungs is saturated, then `X` saturates the strip system. So if `X` does not
saturate the system, some choice of rungs is not saturated. -/
private theorem unsaturatedChoice [Finite V] {U : Type*} [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G)
    (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (X : Set V) (hSS : ¬ SaturatesStripSystem J S N X) :
    ∃ (n₁ : ℕ) (H₁ : SimpleGraph (Fin n₁)) (R₁ : U → U → List V)
      (φ₁ : H₁.lineGraph ≃g
        G.induce (⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R₁ u v})),
      FormsLineGraph G J S N R₁ H₁ ∧
      (∀ u v : U, J.Adj u v → R₁ v u = (R₁ u v).reverse) ∧
      ¬ SaturatesLineGraph H₁
        {e : Sym2 (Fin n₁) | ∃ he : e ∈ H₁.edgeSet, (↑(φ₁ ⟨e, he⟩) : V) ∈ X} := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  -- Some `u ∈ V(J)` has two `J`-neighbours `v ≠ w` with `N_{uv} ⊄ X` and `N_{uw} ⊄ X`.
  have hex : ∃ u : U,
      ¬ {v : U | J.Adj u v ∧ ¬ (stripSystemNuv S N u v ⊆ X)}.Subsingleton := by
    by_contra h
    push Not at h
    exact hSS h
  obtain ⟨u, hu⟩ := hex
  rw [Set.not_subsingleton_iff] at hu
  obtain ⟨v, hv, w, hw, hvw⟩ := hu
  obtain ⟨huv, hvX⟩ := hv
  obtain ⟨huw, hwX⟩ := hw
  obtain ⟨x, hxNuv, hx⟩ := Set.not_subset.mp hvX
  obtain ⟨x', hx'Nuw, hx'⟩ := Set.not_subset.mp hwX
  -- Each witness lies on a rung of its strip, and being in `N_u` it is that rung's `u`-end.
  obtain ⟨P, hP, hxP⟩ := hSN.exists_rung u v huv x hxNuv.2
  obtain ⟨Q, hQ, hx'Q⟩ := hSN.exists_rung u w huw x' hx'Nuw.2
  rcases hP with ⟨-, s, t, hPathP, hPStrip, hPNu, hPNv⟩
  rcases hQ with ⟨-, s', t', hPathQ, hQStrip, hQNu, hQNv⟩
  have hxs : x = s := (hPNu x hxP).1 hxNuv.1
  have hx's' : x' = s' := (hQNu x' hx'Q).1 hx'Nuw.1
  subst s
  subst s'
  -- Extend `P` and `Q` to a full (edge-indexed) choice of rungs, and form its line graph.
  obtain ⟨R, hR, hRsymm, hRuv, hRuw⟩ :=
    exists_symmetric_rungs_through_two
      G J S N hSN u v w huv huw hvw P Q
      ⟨huv, x, t, hPathP, hPStrip, hPNu, hPNv⟩
      ⟨huw, x', t', hPathQ, hQStrip, hQNu, hQNv⟩
  obtain ⟨n, H, hForms⟩ :=
    exists_formsLineGraph_of_rungs
      G hG J hJ S N hSN R hR hRsymm
  obtain ⟨φ, ι, E, hιInj, hRange, hEdges, hIncident, hEInj, hEnd⟩ :=
    exists_iso_rung_end_dictionary
      G J hJ S N hSN H R hForms
  refine ⟨n, H, R, φ, hForms, hRsymm, ?_⟩
  intro hSatLG
  -- `δ_H(ι u)` contains the two distinct edges indexed by `v` and by `w`, and `φ` carries them to
  -- the `u`-ends `x, x'`, neither of which is in `X`.
  have hPathRuv : IsPathFrom G (R u v) x t := by rw [hRuv]; exact hPathP
  have hPathRuw : IsPathFrom G (R u w) x' t' := by rw [hRuw]; exact hPathQ
  have hBranch : ι u ∈ branchVertices H := by rw [← hRange]; exact ⟨u, rfl⟩
  have heMissing : E u v ∈ incidentEdges H (ι u) \
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ X} := by
    refine ⟨?_, ?_⟩
    · rw [hIncident u]
      exact ⟨v, huv, rfl⟩
    · rintro ⟨he, heX⟩
      rw [hEnd u v huv he x t hPathRuv] at heX
      exact hx heX
  have hfMissing : E u w ∈ incidentEdges H (ι u) \
      {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ X} := by
    refine ⟨?_, ?_⟩
    · rw [hIncident u]
      exact ⟨w, huw, rfl⟩
    · rintro ⟨he, heX⟩
      rw [hEnd u w huw he x' t' hPathRuw] at heX
      exact hx' heX
  exact hvw (hEInj u v w huv huw (hSatLG (ι u) hBranch heMissing hfMissing))

omit [DecidableEq V] [Fintype V] in
/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and suppose
the system is nondegenerate if `J` is isomorphic to `K₄`. Let `y` be a vertex outside the system,
and let `X` be its set of neighbours. Suppose some choice of rungs forms a line graph `L(H)` that
`X` saturates. Then `X` saturates the strip system, or some `J`-enlargement has a nondegenerate
appearance in `G`, or `J` is isomorphic to `K₄` and some appearance of `J` in `G` is overshadowed.
This is statement 8.4 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem saturatesStripSystem_or_enlargement_or_overshadowed [Finite V] {U : Type*} [Finite U] (G :
    SimpleGraph V) (hG : IsBerge G)
    (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (hnd : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateStripSystem G J S N)
    (y : V) (hy : y ∉ stripSystemVertices J S)
    (X : Set V) (hX : X = G.neighborSet y)
    (hsat : ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V) (K : Set V)
        (φ : H.lineGraph ≃g G.induce K),
        K = (⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v}) ∧
        FormsLineGraph G J S N R H ∧
        SaturatesLineGraph H
          {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ X}) :
    SaturatesStripSystem J S N X ∨
    (∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
      ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V),
        IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H') ∨
    (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧
      ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V) (φ' : H'.lineGraph ≃g G.induce K'),
        IsAppearance G J H' K' ∧ IsOvershadowedAppearance G H' K' φ') := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  -- if every choice of rungs is saturated, then `X` saturates the strip system
  by_cases hSS : SaturatesStripSystem J S N X
  · exact Or.inl hSS
  -- otherwise some choice of rungs is not saturated
  obtain ⟨n₁, H₁, R₁, φ₁, hForms₁, hsym₁, hUnsat₁⟩ :=
    unsaturatedChoice G hG J hJ S N hSN X hSS
  -- The hypothesis supplies the saturated choice of rungs.
  obtain ⟨n₀, H₀, R₀, K₀, φ₀, hK₀, hForms₀, hSat₀⟩ := hsat
  subst hK₀
  have hsym₀ : ∀ u v : U, J.Adj u v → R₀ v u = (R₀ u v).reverse :=
    formsLineGraph_symm
      G J hJ S N hSN H₀ R₀ hForms₀
  -- two choices of rungs that differ on one edge of `J`, the first saturated and the second not
  obtain ⟨a, b, n, H, R, φ, n', H', R', φ', hab, hForms, hsym, hForms', hsym',
      hSat, hUnsat, hdiff⟩ :=
    exists_adjacent_choices_saturated_unsaturated
      G hG J hJ S N hSN X n₀ H₀ R₀ hForms₀ hsym₀ φ₀ hSat₀
      n₁ H₁ R₁ hForms₁ hsym₁ φ₁ hUnsat₁
  rcases enlargement_or_k4_of_adjacent_choices
      G hG J hJ S N hSN y hy X hX a b n H R φ n' H' R' φ'
      hForms hForms' hSat hUnsat hdiff with
    henl | hover | hK4
  · exact Or.inr (Or.inl henl)
  · exact Or.inr (Or.inr hover)
  -- when `J` is `K₄`, the two rung choices give an enlargement or an overshadowing
  · rcases enlargement_or_overshadowed_of_k4_adjacent_choices
        G hG J hJ S N hSN hnd y hy X hX hK4 a b hab n H R φ n' H' R' φ'
        hForms hsym hForms' hsym' hSat hUnsat hdiff with
      henl | hover
    · exact Or.inr (Or.inl henl)
    · exact Or.inr (Or.inr hover)

end PaperLib.PerfectGraph
