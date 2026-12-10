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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.TrackRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# The natural strip system of an appearance

An appearance `L(H)` of `J` turns into a `J`-strip system: the strip for an edge `uv` of `J` is the
set of edges on the track from `u` to `v`, and the set for a vertex `u` is the set of edges at `u`.
This file builds this strip system and shows that its rungs, one for each track, form `L(H)`. It
also shows that a nondegenerate appearance gives a nondegenerate strip system.

## Main results

* `exists_stripSystem_of_appearance`: the natural strip system

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Completeness and endpoint characterization at a shared end `u` for the natural strip system
of a subdivision appearance. -/
private theorem tracks_shared_end_complete_and_adj {V U W : Type*}
    {G : SimpleGraph V} {J : SimpleGraph U} {H : SimpleGraph W} {K : Set V}
    {iota : U → W} {T : U → U → List W} (hiota : Function.Injective iota)
    (htrack : ∀ (u v : U), J.Adj u v → IsTrackFrom H (T u v) (iota u) (iota v))
    (hlen : ∀ (u v : U), J.Adj u v → 1 ≤ trackLength (T u v))
    (hdisj : ∀ (u v u' v' : U), J.Adj u v → J.Adj u' v' → s(u, v) ≠ s(u', v') →
      ∀ w ∈ trackInterior (T u v), w ∉ T u' v')
    {phi : H.lineGraph ≃g SimpleGraph.induce K G} {S : U → U → Set V} {N : U → Set V}
    (hdef_N : N = fun u => {x | ∃ e : H.edgeSet, iota u ∈ e.1 ∧ x = (phi e : V)})
    (hmemS : ∀ (u v : U), J.Adj u v → ∀ (x : V), x ∈ S u v ↔ ∃ (e : ↑H.edgeSet),
      ↑e ∈ trackEdges (T u v) ∧ x = ↑(phi e))
    {u v w : U} (huv : J.Adj u v) (huw : J.Adj u w) (hvw : v ≠ w) :
    G.IsCompleteBetween (N u ∩ S u v) (N u ∩ S u w) ∧
      ∀ a ∈ S u v, ∀ b ∈ S u w, G.Adj a b → a ∈ N u ∧ b ∈ N u := by
  subst hdef_N
  have hedgeNe : s(u, v) ≠ s(u, w) := fun heq =>
    (Sym2.eq_iff.mp heq).elim (fun ⟨_, hvw'⟩ => hvw hvw') (fun ⟨_, hvu⟩ => huv.ne hvu.symm)
  constructor
  · intro a ha b hb
    obtain ⟨e, heuv, hae⟩ := (hmemS u v huv a).mp ha.2
    obtain ⟨f, heuw, hbf⟩ := (hmemS u w huw b).mp hb.2
    have heu : iota u ∈ e.1 := by
      obtain ⟨d, hdu, had⟩ := ha.1
      have hde : d = e := phi.injective (Subtype.ext (had.symm.trans hae))
      simpa [hde] using hdu
    have hfu : iota u ∈ f.1 := by
      obtain ⟨d, hdu, hbd⟩ := hb.1
      have hdf : d = f := phi.injective (Subtype.ext (hbd.symm.trans hbf))
      simpa [hdf] using hdu
    have hef : e ≠ f := fun heq => hedgeNe (trackEdges_disjoint
      hiota htrack hlen hdisj u v u w huv huw e.1 heuv (by simpa [heq] using heuw))
    have hline : H.lineGraph.Adj e f :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hef, iota u, heu, hfu⟩
    have hind : (G.induce K).Adj (phi e) (phi f) := phi.map_rel_iff.mpr hline
    simpa only [SimpleGraph.induce_adj, ← hae, ← hbf] using hind
  · intro a ha b hb hab
    obtain ⟨e, heuv, hae⟩ := (hmemS u v huv a).mp ha
    obtain ⟨f, heuw, hbf⟩ := (hmemS u w huw b).mp hb
    have habInd : (G.induce K).Adj (phi e) (phi f) := by
      simpa only [SimpleGraph.induce_adj, hae, hbf] using hab
    have hline : H.lineGraph.Adj e f := phi.map_rel_iff.mp habInd
    obtain ⟨-, z, hze, hzf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hline
    have hzuv : z ∈ T u v := endpoints_mem_of_mem_trackEdges heuv hze
    have hzuw : z ∈ T u w := endpoints_mem_of_mem_trackEdges heuw hzf
    have hzu : z = iota u := by
      rcases common_vertex_of_distinct_tracks hiota htrack hdisj huv huw hedgeNe hzuv hzuw with
        ⟨-, hz⟩ | ⟨huw', -⟩ | ⟨hvu, -⟩ | ⟨hvw', -⟩
      · exact hz
      · exact False.elim (huw.ne huw')
      · exact False.elim (huv.ne hvu.symm)
      · exact False.elim (hvw hvw')
    exact ⟨⟨e, hzu ▸ hze, hae⟩, ⟨f, hzu ▸ hzf, hbf⟩⟩

open Classical in
/-- The strips and end sets read off from the tracks of the subdivision form a `J`-strip system. -/
private theorem isJStripSystem_of_tracks {V U W : Type*} [Finite V] [Finite U] [Finite W]
    {G : SimpleGraph V} {J : SimpleGraph U} {H : SimpleGraph W} {K : Set V} (hbip : H.IsBipartite)
    {iota : U → W} {T : U → U → List W} (hiota : Function.Injective iota)
    (htrack : ∀ (u v : U), J.Adj u v → IsTrackFrom H (T u v) (iota u) (iota v))
    (hlen : ∀ (u v : U), J.Adj u v → 1 ≤ trackLength (T u v))
    (hrev : ∀ (u v : U), J.Adj u v → T v u = (T u v).reverse)
    (hdisj : ∀ (u v u' v' : U), J.Adj u v → J.Adj u' v' → s(u, v) ≠ s(u', v') →
      ∀ w ∈ trackInterior (T u v), w ∉ T u' v')
    (hnew : ∀ (u v : U), J.Adj u v → ∀ w ∈ trackInterior (T u v), w ∉ Set.range iota)
    (hedges : H.edgeSet = ⋃ (u : U), ⋃ (v : U), ⋃ (_ : J.Adj u v), trackEdges (T u v))
    {phi : H.lineGraph ≃g SimpleGraph.induce K G} (R : U → U → List V)
    (hdef_R : R = fun u v => if huv :
      J.Adj u v then trackRung phi (T u v) (htrack u v huv).1 else []) (S : U → U → Set V)
    (hdef_S : S = fun u v => {x | x ∈ R u v}) {N : U → Set V}
    (hdef_N : N = fun u => {x | ∃ e : H.edgeSet, iota u ∈ e.1 ∧ x = (phi e : V)})
    (hmem : ∀ (u v : U), J.Adj u v → ∀ (x : V), x ∈ R u v ↔ ∃ (e : ↑H.edgeSet),
      ↑e ∈ trackEdges (T u v) ∧ x = ↑(phi e)) :
    IsJStripSystem G J S N := by
  have := Fintype.ofFinite W
  have := Fintype.ofFinite V
  have := Fintype.ofFinite U
  subst hdef_R
  set R : U → U → List V :=
    fun u v => if huv : J.Adj u v then trackRung phi (T u v) (htrack u v huv).1 else [] with hdef_R
  subst hdef_S
  set S : U → U → Set V := fun u v => {x | x ∈ R u v} with hdef_S
  subst hdef_N
  set N : U → Set V := fun u => {x | ∃ e : H.edgeSet, iota u ∈ e.1 ∧ x = (phi e : V)} with hdef_N
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    ext z
    -- `S` is `R` by definition: the `show` terms let `rw` see the membership in `R`
    rw [show z ∈ S u v ↔ z ∈ R u v by rfl,
      -- the same unfolding for the reversed pair
      show z ∈ S v u ↔ z ∈ R v u by rfl,
      hmem u v huv z, hmem v u huv.symm z, hrev u v huv, trackEdges_reverse]
  · intro u v p q huv hpq hne
    refine Set.disjoint_left.mpr fun z hzuv hzpq => ?_
    obtain ⟨e, heuv, hze⟩ := (hmem u v huv z).mp hzuv
    obtain ⟨f, hefpq, hzf⟩ := (hmem p q hpq z).mp hzpq
    have hef : e = f := phi.injective (Subtype.ext (hze.symm.trans hzf))
    exact hne (trackEdges_disjoint
      hiota htrack hlen hdisj u v p q huv hpq e.1 heuv (by simpa [hef] using hefpq))
  · intro u z hzN
    obtain ⟨e, hue, rfl⟩ := hzN
    have heAll : e.1 ∈ ⋃ (p : U) (q : U) (_ : J.Adj p q), trackEdges (T p q) := by
      simpa only [← hedges] using e.2
    simp only [Set.mem_iUnion] at heAll
    obtain ⟨p, q, hpq, hepq⟩ := heAll
    have huiT : iota u ∈ T p q := endpoints_mem_of_mem_trackEdges hepq hue
    rcases range_mem_track_iff_end hiota htrack hnew hpq huiT with hup | huq
    · subst p; simp only [Set.mem_iUnion]
      exact ⟨q, hpq, (hmem u q hpq (phi e : V)).mpr ⟨e, hepq, rfl⟩⟩
    · subst q
      have heqp : e.1 ∈ trackEdges (T u p) := by
        rw [hrev p u hpq, trackEdges_reverse]; exact hepq
      simp only [Set.mem_iUnion]
      exact ⟨p, hpq.symm, (hmem u p hpq.symm (phi e : V)).mpr ⟨e, heqp, rfl⟩⟩
  · intro u v huv z hz
    refine ⟨R u v, ?_, hz⟩
    simpa [R, huv] using
      (trackRung_isUVRung phi iota T htrack hlen S N huv
        (fun x => by simp [S, R, huv]) (fun _ _ => Iff.rfl))
  · intro u v p q huv hpq hnodup a ha b hb hab
    obtain ⟨e, heuv, hae⟩ := (hmem u v huv a).mp ha
    obtain ⟨f, hefpq, hbf⟩ := (hmem p q hpq b).mp hb
    have habInd : (G.induce K).Adj (phi e) (phi f) := by
      simpa only [SimpleGraph.induce_adj, hae, hbf] using hab
    obtain ⟨-, z, hze, hzf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp (phi.map_rel_iff.mp habInd)
    have hzuv : z ∈ T u v := endpoints_mem_of_mem_trackEdges heuv hze
    have hzpq : z ∈ T p q := endpoints_mem_of_mem_trackEdges hefpq hzf
    have hne : s(u, v) ≠ s(p, q) := fun heq => by
      rcases Sym2.eq_iff.mp heq with ⟨hup, hvq⟩ | ⟨huq, hvp⟩ <;> subst_vars <;> simp at hnodup
    rcases common_vertex_of_distinct_tracks hiota htrack hdisj huv hpq hne hzuv hzpq with
      ⟨hup, -⟩ | ⟨huq, -⟩ | ⟨hvp, -⟩ | ⟨hvq, -⟩ <;> subst_vars <;> simp at hnodup
  · intro u v w huv huw hvw
    exact tracks_shared_end_complete_and_adj hiota htrack hlen hdisj rfl hmem huv huw hvw
  · refine ⟨R, fun u v huv => ?_, fun c hc3 hcnd hadj => ?_⟩
    · simpa [R, huv] using
        (trackRung_isUVRung phi iota T htrack hlen S N huv
          (fun x => by simp [S, R, huv]) (fun _ _ => Iff.rfl))
    · have hpar := sum_trackLength_pred_modEq hbip htrack hlen c hadj
      have hmaps :
          (c.zip (c.rotate 1)).map (fun p => pathLength (R p.1 p.2)) =
            (c.zip (c.rotate 1)).map (fun p => trackLength (T p.1 p.2) - 1) :=
        List.map_congr_left fun p hp => by simp [R, hadj p hp, trackRung_pathLength]
      rw [hmaps]; exact hpar

/-- If `L(H)` is an appearance of the 3-connected graph `J` with vertex set `K`, then there are a
`J`-strip system `(S, N)` with vertex set `K` and rungs `R` forming `L(H)`, such that each strip is
covered by its rung and the rungs come from the tracks of `H`. If the appearance is nondegenerate,
so is the strip system. -/
theorem exists_stripSystem_of_appearance
    {V U W : Type*} [Finite V] [Finite U] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (H : SimpleGraph W) (K : Set V)
    (hAppearance : IsAppearance G J H K) :
    ∃ (S : U → U → Set V) (N : U → Set V) (R : U → U → List V),
      IsJStripSystem G J S N ∧
      stripSystemVertices J S = K ∧
      FormsLineGraph G J S N R H ∧
      (∀ u v : U, J.Adj u v → ∀ x ∈ S u v, x ∈ R u v) ∧
      (∃ (φ : H.lineGraph ≃g G.induce K) (ι : U → W) (T : U → U → List W),
        Function.Injective ι ∧
        (∀ u v : U, J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v)) ∧
        (∀ u v : U, J.Adj u v → 1 ≤ trackLength (T u v)) ∧
        (∀ u v : U, J.Adj u v → T v u = (T u v).reverse) ∧
        (∀ u v u' v' : U, J.Adj u v → J.Adj u' v' → s(u, v) ≠ s(u', v') →
          ∀ w ∈ trackInterior (T u v), w ∉ T u' v') ∧
        (∀ u v : U, J.Adj u v → ∀ w ∈ trackInterior (T u v), w ∉ Set.range ι) ∧
        (∀ w : W, (∃ u : U, w = ι u) ∨
          ∃ u v : U, J.Adj u v ∧ w ∈ trackInterior (T u v)) ∧
        H.edgeSet = ⋃ (u : U) (v : U) (_ : J.Adj u v), trackEdges (T u v) ∧
        (∀ u v : U, J.Adj u v → ∀ x : V,
          x ∈ R u v ↔ ∃ e : H.edgeSet, e.1 ∈ trackEdges (T u v) ∧ x = (φ e : V))) ∧
      (NondegenerateAppearance J H → NondegenerateStripSystem G J S N) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  rcases hAppearance with ⟨⟨⟨iota, T, hiota, htrack, hlen, hrev, hdisj,
      hnew, hcover, hedges⟩, hbip⟩, ⟨phi⟩⟩
  let R : U → U → List V := fun u v =>
    if huv : J.Adj u v then trackRung phi (T u v) (htrack u v huv).1 else []
  let S : U → U → Set V := fun u v => {x | x ∈ R u v}
  let N : U → Set V := fun u =>
    {x | ∃ e : H.edgeSet, iota u ∈ e.1 ∧ x = (phi e : V)}
  have hmem : ∀ u v (huv : J.Adj u v) (x : V),
      x ∈ R u v ↔ ∃ e : H.edgeSet, e.1 ∈ trackEdges (T u v) ∧ x = (phi e : V) := by
    intro u v huv x
    simp only [R, huv, dite_true]
    constructor
    · intro hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      simp only [trackEdgeVerts, List.mem_ofFn] at he
      obtain ⟨j, hj⟩ := he
      refine ⟨e, ⟨j.1, by have := j.2; omega, ?_⟩, rfl⟩
      exact congrArg Subtype.val hj.symm
    · rintro ⟨e, ⟨i, hi, hie⟩, rfl⟩
      apply List.mem_map.mpr
      have hidx : i < (trackEdgeVerts H (T u v) (htrack u v huv).1).length := by
        simp only [trackEdgeVerts_length, trackLength]
        omega
      let f : H.edgeSet := (trackEdgeVerts H (T u v) (htrack u v huv).1)[i]'hidx
      have hfe : f = e := by
        apply Subtype.ext
        simpa [f, trackEdgeVerts] using hie.symm
      exact ⟨f, List.getElem_mem _, by rw [hfe]⟩
  have hSK : stripSystemVertices J S = K := by
    ext x
    constructor
    · intro hx
      simp only [stripSystemVertices, Set.mem_iUnion] at hx
      obtain ⟨u, v, huv, hx⟩ := hx
      exact trackRung_subset_K phi (T u v) (htrack u v huv).1 x (by simpa [S, R, huv] using hx)
    · intro hx
      let e : H.edgeSet := phi.symm ⟨x, hx⟩
      have he : e.1 ∈ H.edgeSet := e.2
      have he' : e.1 ∈ ⋃ (u : U) (v : U) (_ : J.Adj u v), trackEdges (T u v) := by
        simpa only [← hedges] using he
      simp only [Set.mem_iUnion] at he'
      obtain ⟨u, v, huv, heT⟩ := he'
      simp only [stripSystemVertices, Set.mem_iUnion]
      refine ⟨u, v, huv, ?_⟩
      have hphi : (phi e : V) = x := congrArg Subtype.val (phi.apply_symm_apply ⟨x, hx⟩)
      exact (show x ∈ S u v from (hmem u v huv x).2 ⟨e, heT, hphi.symm⟩)
  have hRrung : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v) := fun u v huv => by
    simpa [R, huv] using
      (trackRung_isUVRung phi iota T htrack hlen S N huv
        (fun x => by simp [S, R, huv]) (fun _ _ => Iff.rfl))
  refine ⟨S, N, R, ?_, hSK, ?_, ?_, ?_, ?_⟩
  · exact isJStripSystem_of_tracks hbip hiota htrack hlen hrev hdisj hnew hedges R rfl S rfl rfl
      hmem
  · refine ⟨hRrung, ?_⟩
    have hUnion : (⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v}) = K := hSK
    rw [hUnion]
    exact ⟨⟨⟨iota, T, hiota, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩, hbip⟩, ⟨phi⟩⟩
  · intro u v huv x hx
    exact hx
  · exact ⟨phi, iota, T, hiota, htrack, hlen, hrev, hdisj, hnew, hcover, hedges, hmem⟩
  · intro hnondeg
    let Hfin : SimpleGraph (Fin (Fintype.card W)) := H.overFin rfl
    let psi : H ≃g Hfin := H.overFinIso rfl
    have hsub : IsSubdivision J H :=
      ⟨iota, T, hiota, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩
    have happFin : IsAppearance G J Hfin K :=
      ⟨⟨isSubdivision_of_iso psi hsub,
        SimpleGraph.Colorable.of_hom psi.symm.toHom hbip⟩,
        ⟨psi.lineGraph.symm.trans phi⟩⟩
    have hnondegFin : NondegenerateAppearance J Hfin := by
      intro hdegFin
      apply hnondeg
      rcases hdegFin with ⟨hK4, hdegK4⟩ | ⟨hnotK4, hK33, ⟨hiso⟩⟩
      · exact Or.inl ⟨hK4, degenerateK4Appearance_of_iso psi.symm hdegK4⟩
      · exact Or.inr ⟨hnotK4, hK33, ⟨psi.trans hiso⟩⟩
    refine ⟨Fintype.card W, Hfin, R, ⟨hRrung, ?_⟩, hnondegFin⟩
    have hUnion : (⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v}) = K := hSK
    rw [hUnion]
    exact happFin

end PaperLib.PerfectGraph
