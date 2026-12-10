/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Berge
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.TrackRung
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# No even track between attachments of one vertex

This file shows that for a vertex `y` of a Berge graph outside the appearance, no even track of `H`
of length at least four has its two end edges among the attachments of `y` and no other edge among
them. Such a track would give an odd hole through `y`.

## Main results

* `noEvenTrackBetweenEdges_attachments_of_vertex`: the attachments of one vertex have no even track
  between them

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- If no interior edge of the track `q` maps to an attachment of `y`, then `y` has no neighbour in
the interior of `trackRung φ q hqt`. -/
private theorem not_adj_interior_trackRung
    {G : SimpleGraph V} {n : ℕ} {H : SimpleGraph (Fin n)} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) {y : V} {q : List (Fin n)} (hq5 : 5 ≤ q.length)
    (hqt : IsTrackList H q)
    (hother : ∀ e ∈ trackEdges q, e ≠ s(q[0], q[1]) →
      e ≠ s(q[q.length - 2], q[q.length - 1]) →
      e ∉ {f : Sym2 (Fin n) | ∃ hf : f ∈ H.edgeSet,
        (↑(φ ⟨f, hf⟩) : V) ∈ attachments G {y} K}) :
    ∀ z ∈ interior (trackRung φ q hqt), ¬ G.Adj y z := by
  have hlen1 : 1 ≤ trackLength q := by simp only [trackLength]; omega
  have hRlen' : (trackRung φ q hqt).length = q.length - 1 := by
    rw [trackRung_length φ q hqt]; rfl
  have hpath : IsPathList G (trackRung φ q hqt) := trackRung_isPathList φ q hqt hlen1
  have hnd : q.Nodup := hqt.nodup
  intro z hz hadj
  obtain ⟨k, hk, hk1, hk2, hkz⟩ := exists_getElem_of_mem_interior hpath hz
  have hkq : k + 1 < q.length := by omega
  have hek : s(q[k]'(by omega), q[k + 1]'hkq) ∈ H.edgeSet := trackEdge_mem_edgeSet hqt k hkq
  have hRk : (trackRung φ q hqt)[k]'hk
      = (↑(φ ⟨s(q[k]'(by omega), q[k + 1]'hkq), hek⟩) : V) :=
    trackRung_getElem φ q hqt k hk hkq hek
  have hne1 : s(q[k]'(by omega), q[k + 1]'hkq) ≠ s(q[0]'(by omega), q[1]'(by omega)) := by
    intro hcon
    rcases Sym2.eq_iff.mp hcon with ⟨e1, -⟩ | ⟨e1, e2⟩
    · have : k = 0 := hnd.getElem_inj_iff.mp e1; omega
    · have p1 : k = 1 := hnd.getElem_inj_iff.mp e1
      have p2 : k + 1 = 0 := hnd.getElem_inj_iff.mp e2
      omega
  have hne2 : s(q[k]'(by omega), q[k + 1]'hkq)
      ≠ s(q[q.length - 2]'(by omega), q[q.length - 1]'(by omega)) := by
    intro hcon
    rcases Sym2.eq_iff.mp hcon with ⟨e1, -⟩ | ⟨e1, e2⟩
    · have : k = q.length - 2 := hnd.getElem_inj_iff.mp e1; omega
    · have p1 : k = q.length - 1 := hnd.getElem_inj_iff.mp e1
      have p2 : k + 1 = q.length - 2 := hnd.getElem_inj_iff.mp e2
      omega
  refine hother _ ⟨k, hkq, rfl⟩ hne1 hne2 ⟨hek, Subtype.coe_prop _, y, rfl, ?_⟩
  rw [← hRk, hkz]
  exact hadj.symm

omit [Fintype V] [DecidableEq V] in
/-- Let `G` be Berge and let `y` be a vertex outside the appearance. Then the attachments of `y`,
read as edges of `H`, have no even track between them, as in `NoEvenTrackBetweenEdges`. -/
theorem noEvenTrackBetweenEdges_attachments_of_vertex
    (G : SimpleGraph V) (hG : IsBerge G)
    (n : ℕ) (H : SimpleGraph (Fin n)) (K : Set V)
    (φ : H.lineGraph ≃g G.induce K)
    (y : V) (hyK : y ∉ K) :
    ¬ ∃ (q : List (Fin n)) (_hq : 5 ≤ q.length),
      IsTrackList H q ∧ Even (trackLength q) ∧
      s(q[0], q[1]) ∈ {f : Sym2 (Fin n) | ∃ hf : f ∈ H.edgeSet,
        (↑(φ ⟨f, hf⟩) : V) ∈ attachments G {y} K} ∧
      s(q[q.length - 2], q[q.length - 1]) ∈ {f : Sym2 (Fin n) | ∃ hf : f ∈ H.edgeSet,
        (↑(φ ⟨f, hf⟩) : V) ∈ attachments G {y} K} ∧
      ∀ e ∈ trackEdges q, e ≠ s(q[0], q[1]) →
        e ≠ s(q[q.length - 2], q[q.length - 1]) →
        e ∉ {f : Sym2 (Fin n) | ∃ hf : f ∈ H.edgeSet,
          (↑(φ ⟨f, hf⟩) : V) ∈ attachments G {y} K} := by
  rintro ⟨q, hq5, hqt, hqeven, hfirst, hlast, hother⟩
  have hlen1 : 1 ≤ trackLength q := by simp only [trackLength]; omega
  have hRlen : (trackRung φ q hqt).length = trackLength q := trackRung_length φ q hqt
  have hRlen' : (trackRung φ q hqt).length = q.length - 1 := by rw [hRlen]; rfl
  have hRpos : 0 < (trackRung φ q hqt).length := by omega
  obtain ⟨s, t, hpf⟩ := trackRung_exists_isPathFrom φ q hqt hlen1
  have hyR : y ∉ trackRung φ q hqt := fun hc => hyK (trackRung_subset_K φ q hqt y hc)
  have hattach : ∀ (f : Sym2 (Fin n)) (hf : f ∈ H.edgeSet),
      (↑(φ ⟨f, hf⟩) : V) ∈ attachments G {y} K → G.Adj y (↑(φ ⟨f, hf⟩) : V) := by
    rintro f hf ⟨-, z, hz, hadj⟩
    have : z = y := hz
    subst this
    exact hadj.symm
  have he0 : s(q[0]'(by omega), q[0 + 1]'(by omega)) ∈ H.edgeSet :=
    trackEdge_mem_edgeSet hqt 0 (by omega)
  have hR0 : (trackRung φ q hqt)[0]'hRpos
      = (↑(φ ⟨s(q[0]'(by omega), q[0 + 1]'(by omega)), he0⟩) : V) :=
    trackRung_getElem φ q hqt 0 hRpos (by omega) he0
  have hxu : G.Adj y s := by
    have hs : (trackRung φ q hqt)[0]'hRpos = s := getElem_zero_of_head? hpf.head?_eq hRpos
    obtain ⟨_, hmem⟩ := hfirst
    rw [← hs, hR0]
    exact hattach _ he0 hmem
  have hidx : q.length - 2 + 1 < q.length := by omega
  have heL : s(q[q.length - 2]'(by omega), q[q.length - 2 + 1]'hidx) ∈ H.edgeSet :=
    trackEdge_mem_edgeSet hqt (q.length - 2) hidx
  have hqL : q[q.length - 2 + 1]'hidx = q[q.length - 1]'(by omega) :=
    getElem_eq_of_index_eq q (by omega) _ _
  have hRlast : (trackRung φ q hqt)[(trackRung φ q hqt).length - 1]'(by omega)
      = (↑(φ ⟨s(q[q.length - 2]'(by omega), q[q.length - 2 + 1]'hidx), heL⟩) : V) := by
    have hii : (trackRung φ q hqt).length - 1 = q.length - 2 := by omega
    rw [getElem_eq_of_index_eq (trackRung φ q hqt) hii (by omega) (by omega)]
    exact trackRung_getElem φ q hqt (q.length - 2) (by omega) hidx heL
  have hxw : G.Adj y t := by
    have ht : (trackRung φ q hqt)[(trackRung φ q hqt).length - 1]'(by omega) = t :=
      getElem_last_of_getLast? hpf.getLast?_eq hRpos
    obtain ⟨hf, hmem⟩ := hlast
    have hsub : (⟨s(q[q.length - 2]'(by omega), q[q.length - 2 + 1]'hidx), heL⟩ : ↥H.edgeSet)
        = ⟨s(q[q.length - 2]'(by omega), q[q.length - 1]'(by omega)), hf⟩ :=
      Subtype.ext (by simp only [hqL])
    rw [← ht, hRlast]
    exact hattach _ heL (by rw [hsub]; exact hmem)
  have hxint := not_adj_interior_trackRung φ hq5 hqt hother
  have hev := even_of_path_closed_by_vertex hG hpf (by omega) hyR hxu hxw hxint
  rw [hRlen] at hev
  rcases hqeven with ⟨m, hm⟩
  rcases hev with ⟨m', hm'⟩
  omega

end PaperLib.PerfectGraph
