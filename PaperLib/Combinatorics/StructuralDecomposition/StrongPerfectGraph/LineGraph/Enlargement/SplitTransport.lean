/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Enlargement.SplitTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# Moving a subdivision onto `Fin n`

This file proves two facts used to finish the cutting of tracks. A subdivision of a graph `B` gives
a subdivision of any graph on `Fin n` isomorphic to `B`. And if every vertex other than `a` and `b`
is a branch-vertex, then a branch through `a` and `b` makes them adjacent, so the two marks stay on
no common branch.

## Main results

* `isSubdivisionWith_of_iso`: moving a subdivision along an isomorphism
* `adj_of_common_branch`: a branch through `a` and `b` makes them adjacent

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- Transport a subdivision witness along an isomorphism of the graph being subdivided. -/
theorem isSubdivisionWith_of_iso {X : Type*} {n : ℕ} {B : SimpleGraph X} {B' : SimpleGraph (Fin n)}
    (ψ : B ≃g B') {H : SimpleGraph W} {ι : X → W} {T : X → X → List W}
    (h : FullWitness B H ι T) :
    IsSubdivisionWith B' H (fun u => ι (ψ.symm u)) (fun u v => T (ψ.symm u) (ψ.symm v)) := by
  have hadj : ∀ u v : Fin n, B'.Adj u v → B.Adj (ψ.symm u) (ψ.symm v) := by
    intro u v huv
    exact ψ.symm.map_rel_iff.mpr huv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.inj.comp (EquivLike.injective ψ.symm)
  · intro u v huv; exact h.track _ _ (hadj u v huv)
  · intro u v huv; exact h.len _ _ (hadj u v huv)
  · intro u v huv; exact h.rev _ _ (hadj u v huv)
  · intro u v u' v' huv hu'v' hne w hw
    refine h.disj _ _ _ _ (hadj u v huv) (hadj u' v' hu'v') ?_ w hw
    intro hq
    refine hne ?_
    rcases Sym2.eq_iff.mp hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [(EquivLike.injective ψ.symm) h1, (EquivLike.injective ψ.symm) h2]
    · rw [(EquivLike.injective ψ.symm) h1, (EquivLike.injective ψ.symm) h2]
      exact Sym2.eq_swap
  · intro u v huv w hw
    rintro ⟨u', hu'⟩
    exact h.new _ _ (hadj u v huv) w hw ⟨ψ.symm u', hu'⟩
  · intro w
    rcases h.cover w with ⟨x, hx⟩ | ⟨x, y, hxy, hw⟩
    · exact Or.inl ⟨ψ x, by simpa using hx⟩
    · exact Or.inr ⟨ψ x, ψ y, ψ.map_rel_iff.mpr hxy, by simpa using hw⟩
  · ext e
    rw [h.edges]
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨x, y, hxy, hw⟩
      exact ⟨ψ x, ψ y, ψ.map_rel_iff.mpr hxy, by simpa using hw⟩
    · rintro ⟨u, v, huv, hw⟩
      exact ⟨ψ.symm u, ψ.symm v, hadj u v huv, hw⟩

/-- If every vertex apart from `a` and `b` is a branch-vertex, then a branch through both of
them makes them adjacent: no vertex is available to sit between them. -/
theorem adj_of_common_branch {X : Type*} {B : SimpleGraph X} {a b : X} (hab : a ≠ b)
    (hcov : ∀ v : X, v ∈ branchVertices B ∨ v = a ∨ v = b)
    {q : List X} (hq : IsBranch B q) (ha : a ∈ q) (hb : b ∈ q) : B.Adj a b := by
  obtain ⟨p, hp, hpa⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨r, hr, hrb⟩ := List.mem_iff_getElem.mp hb
  have hne : p ≠ r := by
    intro h; subst h; exact hab (hpa.symm.trans hrb)
  -- no index lies strictly between the two
  have hmid : ∀ c : ℕ, ∀ hc : c < q.length, min p r < c → c < max p r → False := by
    intro c hc h1 h2
    have hc1 : 1 ≤ c := by
      have : min p r < c := h1
      omega
    have hc2 : c + 1 < q.length := by
      have : c < max p r := h2
      have : max p r < q.length := by
        rcases max_cases p r with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
      omega
    have hint : q[c] ∈ trackInterior q := by
      have := mem_trackInterior_getElem q
          (c - 1)
        (by omega)
      rwa [getElem_eq_of_index_eq q
        (show c - 1 + 1 = c by omega) (by omega) hc] at this
    rcases hcov q[c] with hbr | hqc
    · exact hq.2.1 _ hint hbr
    · have hnd := hq.1.2.1
      rcases hqc with hqc | hqc
      · have : c = p := (List.Nodup.getElem_inj_iff hnd).mp (hqc.trans hpa.symm)
        omega
      · have : c = r := (List.Nodup.getElem_inj_iff hnd).mp (hqc.trans hrb.symm)
        omega
  have hstep : max p r = min p r + 1 := by
    by_contra hcon
    have hlt : min p r < max p r := by
      rcases max_cases p r with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases min_cases p r with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    have : min p r + 1 < q.length := by
      have : max p r < q.length := by
        rcases max_cases p r with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
      omega
    exact hmid (min p r + 1) this (by omega) (by omega)
  have hlenmax : max p r < q.length := by
    rcases max_cases p r with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hadj : B.Adj (q[min p r]'(by omega)) (q[min p r + 1]'(by omega)) :=
    hq.1.2.2 (min p r) (by omega)
  rcases min_cases p r with ⟨hmin, -⟩ | ⟨hmin, -⟩
  · have hmax : max p r = r := by omega
    rw [getElem_eq_of_index_eq q hmin
        (by omega) hp,
      getElem_eq_of_index_eq q
        (show min p r + 1 = r by omega) (by omega) hr, hpa, hrb] at hadj
    exact hadj
  · have hmax : max p r = p := by omega
    rw [getElem_eq_of_index_eq q hmin
        (by omega) hr,
      getElem_eq_of_index_eq q
        (show min p r + 1 = p by omega) (by omega) hp, hpa, hrb] at hadj
    exact hadj.symm

end PaperLib.PerfectGraph
