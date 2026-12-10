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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.OneVertexCase.AllChoices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.OneVertexCase.Enlargement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.OneVertexCase.OneChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.RungChoices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# From the first subcase to the shape of the attachments

This file contains the last two steps of the case where the attachments `X` of `F` lie in the strips
at one vertex `v`. Let `x ∈ X` lie in `S u v` but not in `N v`, and let `x' ∈ X` lie in another
strip `S u' v`. Take a choice of rungs through `x` and `x'`, and suppose the result on paths with
nonlocal attachments gives its first subcase, with a branch `D` of `H`. The edges of `H` for `x` and
`x'` are disjoint, so one of them is an interior edge of `D`. Since the branch through `x'` misses
`x`, the branch `D` belongs to `uv` and has its end at `v`. So on every rung at `v` other than the
one to `u`, the attachments are exactly the vertex in `N v`. As this holds for every choice of
rungs, `X` minus `S u v` equals `N v` minus `S u v`. The second step shows that this equality
contradicts the maximality of the strip system.

## Main results

* `attachments_diff_strip_eq_of_first_subcase`: the shape of the attachments
* `attachment_identity_contradicts_maximality`: this shape contradicts maximality

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Two vertices of different strips at `v`, one of which lies outside `N v`, are not local. -/
private theorem not_local_pair_of_different_strips {V U : Type*}
    {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}
    (hSN : IsJStripSystem G J S N) {v u a : U} {x z : V}
    (huv : J.Adj u v) (hva : J.Adj v a) (hau : a ≠ u)
    (hxS : x ∈ S u v) (hxNv : x ∉ N v) (hzS : z ∈ S v a) :
    ¬ LocalForStripSystem J S N ({x, z} : Set V) := by
  have hxS' : x ∈ S v u := by rw [← strip_symm hSN huv]; exact hxS
  rintro (⟨w, hw⟩ | ⟨c, d, hcd, hsub⟩)
  · have hxw : x ∈ N w := hw (by simp)
    have hzw : z ∈ N w := hw (by simp)
    have hwu : w = u := by
      by_contra hc
      have hwv : w ≠ v := by rintro rfl; exact hxNv hxw
      have h0 : x ∈ S u v ∩ N w := ⟨hxS, hxw⟩
      rw [strip_inter_N_eq_empty hSN huv hc hwv] at h0
      exact h0
    have hwv : w ≠ v := by rw [hwu]; exact huv.ne
    have hwa : w ≠ a := by rw [hwu]; exact Ne.symm hau
    have h0 : z ∈ S v a ∩ N w := ⟨hzS, hzw⟩
    rw [strip_inter_N_eq_empty hSN hva hwv hwa] at h0
    exact h0
  · have h1 : s(c, d) = s(v, u) :=
      edge_eq_of_mem_strips hSN hcd huv.symm (hsub (by simp)) hxS'
    have h2 : s(c, d) = s(v, a) :=
      edge_eq_of_mem_strips hSN hcd hva (hsub (by simp)) hzS
    rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨-, h4⟩ | ⟨h3, -⟩
    · exact hau h4.symm
    · exact hva.ne h3

/-- Given one choice of rungs whose attachments on every strip at `v` other than `v u0` match
`N v`, the same holds for every vertex `z ∈ S v a` with `a ≠ u0`. -/
private theorem mem_attachments_iff_mem_N_of_other_strip
    {V U W : Type*} [Finite V] [Finite U]
    {G : SimpleGraph V} (hG : IsBerge G) {J : SimpleGraph U} (hJ : IsKConnected J 3)
    {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
      ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V),
        IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H')
    {F : Set V} (hFcompl : F ⊆ (stripSystemVertices J S)ᶜ) (hFconn : ConnectedSet G F)
    (hFmin : ∀ F₁ : Set V, F₁ ⊆ F → ConnectedSet G F₁ →
      ¬ LocalForStripSystem J S N (attachments G F₁ (stripSystemVertices J S)) → F₁ = F)
    (hallNotSat : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V) (K : Set V)
        (φ : H.lineGraph ≃g G.induce K),
        K = ⋃ (a : U) (b : U) (_ : J.Adj a b), {z : V | z ∈ R a b} →
        FormsLineGraph G J S N R H →
        (∀ y ∈ F, ¬ SaturatesLineGraph H
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
        (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H))
    {v u0 a : U} {x z : V} (huv : J.Adj u0 v) (hva : J.Adj v a) (hau : a ≠ u0)
    (hxX : x ∈ attachments G F (stripSystemVertices J S)) (hxS : x ∈ S u0 v) (hxNv : x ∉ N v)
    (hXv : attachments G F (stripSystemVertices J S) ⊆ ⋃ (a : U) (_ : J.Adj a v), S a v)
    {H : SimpleGraph W} {Rchoice : U → U → List V} (hForms : FormsLineGraph G J S N Rchoice H)
    (hu0prop : ∀ w : U, J.Adj v w → w ≠ u0 → ∀ y ∈ Rchoice v w,
      y ∈ attachments G F (stripSystemVertices J S) ↔ y ∈ N v)
    (hzS : z ∈ S v a) :
    z ∈ attachments G F (stripSystemVertices J S) ↔ z ∈ N v := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  have hstripsep : ∀ c d : U, J.Adj v c → J.Adj v d → c ≠ d → ∀ y : V,
      y ∈ S v c → y ∉ S v d := by
    intro c d hvc hvd hcd y hyc hyd
    rcases Sym2.eq_iff.mp (edge_eq_of_mem_strips hSN hvc hvd hyc hyd) with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact hcd h2
    · exact hvd.ne h1
  obtain ⟨b, hvb, hbu, hba⟩ : ∃ b ∈ J.neighborSet v, b ≠ u0 ∧ b ≠ a := by
    by_contra hcon
    push Not at hcon
    have hsub : J.neighborSet v ⊆ ({u0, a} : Set U) := fun y hy =>
      if hyu : y = u0 then Or.inl hyu else Or.inr (hcon y hy hyu)
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 : ({u0, a} : Set U).ncard ≤ 2 := by
      have := Set.ncard_insert_le u0 ({a} : Set U); simpa using this
    have h3 := three_le_degree_of_three_connected J hJ v
    omega
  obtain ⟨-, sb, _, hpathb, hsubb, hsb, -⟩ := hForms.1 v b hvb
  have hsbR : sb ∈ Rchoice v b := List.mem_of_mem_head? hpathb.head?_eq
  have hsbN : sb ∈ N v := (hsb sb hsbR).mpr rfl
  have hsbS : sb ∈ S v b := hsubb sb hsbR
  have hsbX : sb ∈ attachments G F (stripSystemVertices J S) :=
    (hu0prop b hvb hbu sb hsbR).mpr hsbN
  obtain ⟨R', hR', hR'symm, hmeet⟩ := exists_rung_family_meeting hSN ({x, sb, z} : Set V)
  have hxS' : x ∈ S v u0 := by rw [← strip_symm hSN huv]; exact hxS
  have hgetin : ∀ (c : U) (y : V), J.Adj v c → y ∈ ({x, sb, z} : Set V) → y ∈ S v c →
      (∀ y' ∈ ({x, sb, z} : Set V), y' ∈ S v c → y' = y) → y ∈ R' v c := by
    intro c y hvc hyD hyS huniq
    obtain ⟨w, hwD, hwR⟩ := hmeet v c hvc ⟨y, hyD, hyS⟩
    have hwS : w ∈ S v c := rung_subset_strip (hR' v c hvc) w hwR
    rwa [huniq w hwD hwS] at hwR
  have hxR' : x ∈ R' v u0 := hgetin u0 x huv.symm (by simp) hxS' <| by
    rintro y' (rfl | rfl | rfl) hy'
    · rfl
    · exact absurd hy' (hstripsep b u0 hvb huv.symm hbu y' hsbS)
    · exact absurd hy' (hstripsep a u0 hva huv.symm hau y' hzS)
  have hsbR' : sb ∈ R' v b := hgetin b sb hvb (by simp) hsbS <| by
    rintro y' (rfl | rfl | rfl) hy'
    · exact absurd hy' (hstripsep u0 b huv.symm hvb (Ne.symm hbu) y' hxS')
    · rfl
    · exact absurd hy' (hstripsep a b hva hvb (Ne.symm hba) y' hzS)
  have hzR' : z ∈ R' v a := hgetin a z hva (by simp) hzS <| by
    rintro y' (rfl | rfl | rfl) hy'
    · exact absurd hy' (hstripsep u0 a huv.symm hva (Ne.symm hau) y' hxS')
    · exact absurd hy' (hstripsep b a hvb hva hba y' hsbS)
    · rfl
  obtain ⟨u1, -, hu1prop⟩ :=
    exists_attachments_iff_mem_N_on_rungs
      G hG J hJ S N hSN hnoenl F hFcompl hFconn hFmin hallNotSat v hXv R' hR' hR'symm
      x sb u0 b huv.symm hvb hxX hsbX hxR' hsbR'
      (not_local_pair_of_different_strips hSN huv hvb hbu hxS hxNv hsbS)
  have hu1u : u1 = u0 := by
    by_contra hne
    exact hxNv ((hu1prop u0 huv.symm (Ne.symm hne) x hxR').mp hxX)
  subst hu1u
  exact hu1prop a hva hau z hzR'

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and let `F`
be a connected set outside the system such that every connected subset of `F` whose attachments are
not local equals `F`. Suppose also that for every choice of rungs forming a line graph `L(H)`, the
neighbours of no vertex of `F` saturate `L(H)`, and `L(H)` is nondegenerate if `J` is isomorphic to
`K₄`. Suppose the attachments `X` of `F` lie in the strips at `v`, and `x ∈ X` lies in `S u v`
but not in `N v`. Let a choice of rungs pass through `x` on `R v u`, and suppose the first subcase
of the branch outcome of the result on paths with nonlocal attachments holds for a path of `F` and
a branch of `H`. Then `X` minus `S u v` equals `N v` minus `S u v`. -/
theorem attachments_diff_strip_eq_of_first_subcase
    {V U W : Type*} [Finite V] [Finite U] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (F : Set V) (v u : U) (x : V)
    (huv : J.Adj u v)
    (hxX : x ∈ attachments G F (stripSystemVertices J S))
    (hxS : x ∈ S u v) (hxNv : x ∉ N v)
    (hXv : attachments G F (stripSystemVertices J S) ⊆
      ⋃ (a : U) (_ : J.Adj a v), S a v)
    (H : SimpleGraph W) (Rchoice : U → U → List V)
    (hForms : FormsLineGraph G J S N Rchoice H)
    (phi : H.lineGraph ≃g
      G.induce (⋃ (a : U) (b : U) (_ : J.Adj a b), {z : V | z ∈ Rchoice a b}))
    (hxR : x ∈ Rchoice v u)
    (Nc : W → Set V)
    (hNc : ∀ c : W, Nc c =
      {z : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
        e ∈ incidentEdges H c ∧ z = (↑(phi ⟨e, he⟩) : V)})
    (P : List V) (p1 p2 : V) (hP : IsPathFrom G P p1 p2) (hPF : ∀ z ∈ P, z ∈ F)
    (b1 b2 : W) (q : List W) (Rline : List V) (r1 r2 : V)
    (hb1 : b1 ∈ branchVertices H) (hb2 : b2 ∈ branchVertices H)
    (hq : IsBranch H q) (hqfrom : IsTrackFrom H q b1 b2)
    (hRimage : {z : V | z ∈ Rline} =
      {z : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
        e ∈ trackEdges q ∧ z = (↑(phi ⟨e, he⟩) : V)})
    (hr1 : Nc b1 ∩ {z : V | z ∈ Rline} = {r1})
    (hr2 : Nc b2 ∩ {z : V | z ∈ Rline} = {r2})
    (hfirst :
      (∀ z ∈ Nc b1 \ {r1}, G.Adj p1 z) ∧
      (∃ z ∈ {y : V | y ∈ Rline} \ {r1}, G.Adj p2 z) ∧
      (∀ z ∈ P, ∀ y ∈
        (⋃ (a : U) (b : U) (_ : J.Adj a b), {t : V | t ∈ Rchoice a b}),
        y ≠ r1 → G.Adj z y →
        (z = p1 ∧ y ∈ Nc b1 \ {r1}) ∨
        (z = p2 ∧ y ∈ {t : V | t ∈ Rline} \ {r1})) )
    (hG : IsBerge G)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)), IsJEnlargement J J' ∧
      ∃ (n : ℕ) (H' : SimpleGraph (Fin n)) (K' : Set V),
        IsAppearance G J' H' K' ∧ NondegenerateAppearance J' H')
    (hFcompl : F ⊆ (stripSystemVertices J S)ᶜ) (hFconn : ConnectedSet G F)
    (hFmin : ∀ F₁ : Set V, F₁ ⊆ F → ConnectedSet G F₁ →
      ¬ LocalForStripSystem J S N (attachments G F₁ (stripSystemVertices J S)) → F₁ = F)
    (hallNotSat : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V) (K : Set V)
        (φ : H.lineGraph ≃g G.induce K),
        K = ⋃ (a : U) (b : U) (_ : J.Adj a b), {z : V | z ∈ R a b} →
        FormsLineGraph G J S N R H →
        (∀ y ∈ F, ¬ SaturatesLineGraph H
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
        (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H)) :
    attachments G F (stripSystemVertices J S) \ S u v = N v \ S u v := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  obtain ⟨u0, -, hu0prop⟩ :=
    exists_attachments_iff_mem_N_of_first_subcase
      G J hJ S N hSN F hFmin v hXv H Rchoice hForms phi Nc hNc P p1 p2 hP hPF
      b1 b2 q Rline r1 r2 hb1 hb2 hq hqfrom hRimage hr1 hr2 hfirst
  have hu0u : u0 = u := by
    by_contra hne
    exact hxNv ((hu0prop u huv.symm (Ne.symm hne) x hxR).mp hxX)
  subst hu0u
  have hkey : ∀ (a : U) (z : V), J.Adj v a → a ≠ u0 → z ∈ S v a →
      (z ∈ attachments G F (stripSystemVertices J S) ↔ z ∈ N v) :=
    fun a z hva hau hzS =>
      mem_attachments_iff_mem_N_of_other_strip hG hJ hSN hnoenl hFcompl hFconn hFmin
        hallNotSat huv hva hau hxX hxS hxNv hXv hForms hu0prop hzS
  ext z
  simp only [Set.mem_sdiff]
  constructor
  · rintro ⟨hzX, hzS⟩
    refine ⟨?_, hzS⟩
    have hzu := hXv hzX
    simp only [Set.mem_iUnion] at hzu
    obtain ⟨a, hav, hzSa⟩ := hzu
    have hzSa' : z ∈ S v a := by rw [← strip_symm hSN hav]; exact hzSa
    have hau : a ≠ u0 := by
      rintro rfl
      exact hzS (by rw [strip_symm hSN huv]; exact hzSa')
    exact (hkey a z hav.symm hau hzSa').mp hzX
  · rintro ⟨hzN, hzS⟩
    refine ⟨?_, hzS⟩
    have hzu := N_subset_iUnion hSN v hzN
    simp only [Set.mem_iUnion] at hzu
    obtain ⟨a, hva, hzSa⟩ := hzu
    have hau : a ≠ u0 := by
      rintro rfl
      exact hzS (by rw [strip_symm hSN huv]; exact hzSa)
    exact (hkey a z hva hau hzSa).mpr hzN

/-- Let `(S, N)` be a maximal `J`-strip system, where `J` is 3-connected, and let `F` be a nonempty
connected set outside it such that every connected subset of `F` whose attachments are not local
equals `F`. Let `x` be an attachment of `F` in `S u v` but not in `N v`. If the attachments of `F`
outside `S u v` are exactly the vertices of `N v` outside `S u v`, then we get a contradiction. This
restates `false_of_attachments_diff_strip_eq`. -/
theorem attachment_identity_contradicts_maximality
    {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (hmax : MaximalStripSystem G J S N)
    (F : Set V) (hFcompl : F ⊆ (stripSystemVertices J S)ᶜ) (hFne : F.Nonempty)
    (hFconn : ConnectedSet G F)
    (hFmin : ∀ F1 : Set V, F1 ⊆ F → ConnectedSet G F1 →
      ¬ LocalForStripSystem J S N (attachments G F1 (stripSystemVertices J S)) → F1 = F)
    (u v : U) (huv : J.Adj u v) (x : V)
    (hxX : x ∈ attachments G F (stripSystemVertices J S))
    (hxS : x ∈ S u v) (hxNv : x ∉ N v)
    (hidentity : attachments G F (stripSystemVertices J S) \ S u v = N v \ S u v)
    (hJ : IsKConnected J 3) :
    False :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  false_of_attachments_diff_strip_eq
    G J hJ S N hSN hmax F hFcompl hFne hFconn hFmin u v huv x hxX hxS hxNv hidentity

end PaperLib.PerfectGraph
