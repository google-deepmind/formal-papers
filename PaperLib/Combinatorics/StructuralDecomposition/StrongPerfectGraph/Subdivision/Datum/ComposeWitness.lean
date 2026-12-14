/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import Mathlib.Tactic.TypeStar

/-!
# Composing a `K₄` datum with a subdivision witness

A `K₄` datum in `J` gives one in `H` whenever branch-vertices and tracks witness the six local
clauses of a subdivision of `J` in `H`. This file proves this slightly more general form. It is used
in the suppression step of the proof of Dirac's theorem, where a new edge is represented by a track
of length two.

## Main results

* `hasK4Datum_of_subdivWitness`: the composed datum

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* G. A. Dirac, *A property of 4-chromatic graphs and some remarks on critical graphs*, J. London
  Math. Soc. 27 (1952) 85–92, doi:10.1112/jlms/s1-27.1.85
-/

public section

namespace PaperLib.PerfectGraph

variable {U W : Type*}

/-- Distinct tracks of a `K₄`-subdivision datum share at most one vertex, so they share no edge. -/
private theorem k4Datum_tracks_edge_ne_witness {J : SimpleGraph U} {kappa : Fin 4 → U}
    {R : Fin 4 → Fin 4 → List U} (hkappa : Function.Injective kappa)
    (hRtrack : ∀ a b : Fin 4, a ≠ b → IsTrackFrom J (R a b) (kappa a) (kappa b))
    (hRdisj : ∀ a b a' b' : Fin 4, a ≠ b → a' ≠ b' → s(a, b) ≠ s(a', b') →
      ∀ w ∈ trackInterior (R a b), w ∉ R a' b')
    {a b a' b' : Fin 4} (hab : a ≠ b) (ha'b' : a' ≠ b') (hs : s(a, b) ≠ s(a', b'))
    {x y x' y' : U} (hxy : J.Adj x y)
    (hx : x ∈ R a b) (hy : y ∈ R a b) (hx' : x' ∈ R a' b') (hy' : y' ∈ R a' b') :
    s(x, y) ≠ s(x', y') := by
  have key : ∀ u v : U, u ≠ v → u ∈ R a b → v ∈ R a b → u ∈ R a' b' → v ∈ R a' b' → False := by
    intro u v huv hu hv hu' hv'
    have hui : u ∉ trackInterior (R a b) := fun hc ↦ hRdisj a b a' b' hab ha'b' hs u hc hu'
    have hvi : v ∉ trackInterior (R a b) := fun hc ↦ hRdisj a b a' b' hab ha'b' hs v hc hv'
    have hui' : u ∉ trackInterior (R a' b') := fun hc ↦
      hRdisj a' b' a b ha'b' hab (Ne.symm hs) u hc hu
    have hvi' : v ∉ trackInterior (R a' b') := fun hc ↦
      hRdisj a' b' a b ha'b' hab (Ne.symm hs) v hc hv
    have hu1 := mem_ends_of_mem (hRtrack a b hab).head?_eq (hRtrack a b hab).getLast?_eq hu hui
    have hv1 := mem_ends_of_mem (hRtrack a b hab).head?_eq (hRtrack a b hab).getLast?_eq hv hvi
    have hu2 := mem_ends_of_mem (hRtrack a' b' ha'b').head?_eq
      (hRtrack a' b' ha'b').getLast?_eq hu' hui'
    have hv2 := mem_ends_of_mem (hRtrack a' b' ha'b').head?_eq
      (hRtrack a' b' ha'b').getLast?_eq hv' hvi'
    have hc1 : (u = kappa a ∧ v = kappa b) ∨ (u = kappa b ∧ v = kappa a) := by
      rcases hu1 with h1 | h1 <;> rcases hv1 with h2 | h2
      · exact absurd (h1.trans h2.symm) huv
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) huv
    have hc2 : (u = kappa a' ∧ v = kappa b') ∨ (u = kappa b' ∧ v = kappa a') := by
      rcases hu2 with h1 | h1 <;> rcases hv2 with h2 | h2
      · exact absurd (h1.trans h2.symm) huv
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) huv
    apply hs
    rcases hc1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hc2 with ⟨e3, e4⟩ | ⟨e3, e4⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨hkappa (e1.symm.trans e3), hkappa (e2.symm.trans e4)⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨hkappa (e1.symm.trans e3), hkappa (e2.symm.trans e4)⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨hkappa (e2.symm.trans e4), hkappa (e1.symm.trans e3)⟩)
    · exact Sym2.eq_iff.mpr (Or.inl ⟨hkappa (e2.symm.trans e4), hkappa (e1.symm.trans e3)⟩)
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨p1, p2⟩ | ⟨p1, p2⟩
  · exact key x y hxy.ne hx hy (p1 ▸ hx') (p2 ▸ hy')
  · exact key x y hxy.ne hx hy (p1 ▸ hy') (p2 ▸ hx')

/-- Interior vertices of an expanded `K₄`-track miss every other expanded `K₄`-track. -/
private theorem expandTracks_k4Datum_disj_witness {J : SimpleGraph U} {H : SimpleGraph W}
    {iota : U → W} {T : U → U → List W} (hS : SubdivWitness J H iota T)
    {kappa : Fin 4 → U} {R : Fin 4 → Fin 4 → List U} (hkappa : Function.Injective kappa)
    (hRtrack : ∀ a b : Fin 4, a ≠ b → IsTrackFrom J (R a b) (kappa a) (kappa b))
    (hRdisj : ∀ a b a' b' : Fin 4, a ≠ b → a' ≠ b' → s(a, b) ≠ s(a', b') →
      ∀ w ∈ trackInterior (R a b), w ∉ R a' b')
    {a b a' b' : Fin 4} (hab : a ≠ b) (ha'b' : a' ≠ b') (hs : s(a, b) ≠ s(a', b'))
    {w : W} (hw : w ∈ trackInterior (expandTracks iota T (R a b))) :
    w ∉ expandTracks iota T (R a' b') := by
  have hRch : ∀ u v : Fin 4, u ≠ v → List.IsChain J.Adj (R u v) := fun u v huv ↦
    List.isChain_iff_getElem.mpr (hRtrack u v huv).adj
  have hEhead : (expandTracks iota T (R a b)).head? = some (iota (kappa a)) := by
    rw [expandTracks_head? hS (R a b) (hRch a b hab), (hRtrack a b hab).head?_eq]; rfl
  have hElast : (expandTracks iota T (R a b)).getLast? = some (iota (kappa b)) := by
    rw [expandTracks_getLast? hS (R a b) (hRch a b hab), (hRtrack a b hab).getLast?_eq]; rfl
  have hEnd : (expandTracks iota T (R a b)).Nodup :=
    expandTracks_nodup hS (R a b) (hRch a b hab) (hRtrack a b hab).nodup
  intro hmem
  have hwmem : w ∈ expandTracks iota T (R a b) := mem_track_of_mem_trackInterior hw
  have hwa : w ≠ iota (kappa a) := ne_head_of_mem_trackInterior hEnd hEhead hw
  have hwb : w ≠ iota (kappa b) := ne_getLast_of_mem_trackInterior hEnd hElast hw
  rcases mem_expandTracks hS (R a b) (hRch a b hab) w hwmem with
    ⟨x, hxR, hxeq⟩ | ⟨x, y, hxR, hyR, hxy, hint⟩
  · rcases mem_expandTracks hS (R a' b') (hRch a' b' ha'b') w hmem with
      ⟨x', hx'R, hx'eq⟩ | ⟨x', y', -, -, hx'y', hint'⟩
    · have hxx' : x = x' := hS.inj (hxeq.symm.trans hx'eq)
      have hxi : x ∉ trackInterior (R a b) := fun hc ↦
        hRdisj a b a' b' hab ha'b' hs x hc (hxx' ▸ hx'R)
      rcases mem_ends_of_mem (hRtrack a b hab).head?_eq (hRtrack a b hab).getLast?_eq hxR hxi with
        h | h
      · exact hwa (by rw [hxeq, h])
      · exact hwb (by rw [hxeq, h])
    · exact hS.new x' y' hx'y' w hint' ⟨x, hxeq.symm⟩
  · rcases mem_expandTracks hS (R a' b') (hRch a' b' ha'b') w hmem with
      ⟨x', -, hx'eq⟩ | ⟨x', y', hx'R, hy'R, hx'y', hint'⟩
    · exact hS.new x y hxy w hint ⟨x', hx'eq.symm⟩
    · exact hS.disj x y x' y' hxy hx'y'
        (k4Datum_tracks_edge_ne_witness hkappa hRtrack hRdisj hab ha'b' hs hxy hxR hyR hx'R hy'R)
        w hint (mem_track_of_mem_trackInterior hint')

/-- A `K₄` datum composes with the six local clauses of a subdivision witness. -/
theorem hasK4Datum_of_subdivWitness {J : SimpleGraph U} {H : SimpleGraph W}
    {iota : U → W} {T : U → U → List W}
    (hdat : HasK4Datum J) (hS : SubdivWitness J H iota T) : HasK4Datum H := by
  obtain ⟨kappa, R, hkappa, hRtrack, hRlen, hRrev, hRdisj, hRnew⟩ := hdat
  have hRchain : ∀ a b : Fin 4, a ≠ b → List.IsChain J.Adj (R a b) := fun a b h ↦
    List.isChain_iff_getElem.mpr (hRtrack a b h).adj
  have hEhead : ∀ a b : Fin 4, a ≠ b →
      (expandTracks iota T (R a b)).head? = some (iota (kappa a)) := fun a b h ↦ by
    rw [expandTracks_head? hS (R a b) (hRchain a b h), (hRtrack a b h).head?_eq]; rfl
  have hElast : ∀ a b : Fin 4, a ≠ b →
      (expandTracks iota T (R a b)).getLast? = some (iota (kappa b)) := fun a b h ↦ by
    rw [expandTracks_getLast? hS (R a b) (hRchain a b h), (hRtrack a b h).getLast?_eq]; rfl
  have hEnd : ∀ a b : Fin 4, a ≠ b → (expandTracks iota T (R a b)).Nodup := fun a b h ↦
    expandTracks_nodup hS (R a b) (hRchain a b h) (hRtrack a b h).nodup
  refine ⟨fun a ↦ iota (kappa a), fun a b ↦ expandTracks iota T (R a b), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab; exact hkappa (hS.inj hab)
  · intro a b hab
    exact ⟨⟨expandTracks_ne_nil hS (hRchain a b hab) (hRtrack a b hab).ne_nil, hEnd a b hab,
      List.isChain_iff_getElem.mp (expandTracks_isChain hS (R a b) (hRchain a b hab))⟩,
      hEhead a b hab, hElast a b hab⟩
  · intro a b hab
    have h1 := hRlen a b hab; simp only [trackLength] at h1
    have h := two_le_expandTracks_length hS (hRchain a b hab) (by omega)
    simp only [trackLength]; omega
  · intro a b hab
    dsimp only; rw [hRrev a b hab]
    exact expandTracks_reverse hS (R a b) (hRchain a b hab)
  · intro a b a' b' hab ha'b' hs w hw
    exact expandTracks_k4Datum_disj_witness hS hkappa hRtrack hRdisj hab ha'b' hs hw
  · intro a b hab w hw ⟨c, hc⟩
    have hwmem : w ∈ expandTracks iota T (R a b) := mem_track_of_mem_trackInterior hw
    have hwa : w ≠ iota (kappa a) := ne_head_of_mem_trackInterior (hEnd a b hab) (hEhead a b hab) hw
    have hwb : w ≠ iota (kappa b) :=
      ne_getLast_of_mem_trackInterior (hEnd a b hab) (hElast a b hab) hw
    rcases mem_expandTracks hS (R a b) (hRchain a b hab) w hwmem with
      ⟨x, hxR, hxeq⟩ | ⟨x, y, -, -, hxy, hint⟩
    · have hxc : x = kappa c := hS.inj (hxeq.symm.trans hc.symm)
      by_cases hxi : x ∈ trackInterior (R a b)
      · exact hRnew a b hab x hxi ⟨c, hxc.symm⟩
      · rcases mem_ends_of_mem (hRtrack a b hab).head?_eq (hRtrack a b hab).getLast?_eq hxR hxi with
          h | h
        · exact hwa (by rw [hxeq, h])
        · exact hwb (by rw [hxeq, h])
    · exact hS.new x y hxy w hint ⟨kappa c, hc⟩

end PaperLib.PerfectGraph
