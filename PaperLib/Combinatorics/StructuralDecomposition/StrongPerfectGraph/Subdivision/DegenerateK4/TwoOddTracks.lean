/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A degenerate subdivision of `K₄` is two tracks and four edges

Let `D` be a degenerate bipartite subdivision of `K₄`. This file shows that `D` consists of two
disjoint tracks `P` and `Q`, each with an odd number of vertices and at least three, whose ends are
joined by four edges. This is the starting point of the result that a bipartite graph contains
`K₃,₃`, a subdivision of `K₄`, or a nondegenerate subgraph.

## Main results

* `exists_two_tracks_of_degenerate`: the two tracks
* `exists_two_tracks_of_degenerate_subgraph`: the same for a subgraph of `H`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {X : Type*}

/-! ### Small facts about tracks -/

/-- The last vertex of a track from `a` to `b` is `b`. -/
theorem track_getLast {D : SimpleGraph X} {q : List X} {a b : X}
    (h : IsTrackFrom D q a b) (hlen : 0 < q.length) :
    q[q.length - 1]'(by omega) = b := by
  have h' := h.2.2
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h'
  exact Option.some_injective _ h'

/-- A vertex of a track which is not an internal vertex is one of the two ends. -/
theorem mem_ends_of_notMem_interior {q : List X} {x : X} (hx : x ∈ q)
    (hnot : x ∉ trackInterior q) (h0 : 0 < q.length) :
    x = q[0]'h0 ∨ x = q[q.length - 1]'(by omega) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  by_contra hc
  push Not at hc
  have hk0 : k ≠ 0 := by rintro rfl; exact hc.1 rfl
  have hkl : k ≠ q.length - 1 := fun h =>
    hc.2 (getElem_eq_of_index_eq q h hk (by omega))
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact hnot (mem_trackInterior_getElem q j (by omega))

/-- **Colours alternate along a track.**  In a proper 2-colouring, the colour of the `i`-th
vertex of a track differs from the colour of its first vertex exactly by the parity of `i`. -/
theorem track_color {D : SimpleGraph X} (col : D.Coloring (Fin 2))
    {q : List X} (hq : IsTrackList D q) :
    ∀ (i : ℕ) (hi : i < q.length) (h0 : 0 < q.length),
      ((col (q[i]'hi) : ℕ) + i) % 2 = ((col (q[0]'h0) : ℕ)) % 2 := by
  intro i
  induction i with
  | zero => intro hi h0; simp
  | succ k ih =>
      intro hi h0
      have hk : k < q.length := by omega
      have hadj : D.Adj (q[k]'hk) (q[k + 1]'hi) := hq.2.2 k (by omega)
      have hne : col (q[k]'hk) ≠ col (q[k + 1]'hi) := col.valid hadj
      have hne' : ((col (q[k]'hk) : ℕ)) ≠ ((col (q[k + 1]'hi) : ℕ)) := fun h =>
        hne (Fin.val_injective h)
      have h1 := (col (q[k]'hk)).isLt
      have h2 := (col (q[k + 1]'hi)).isLt
      have h3 := ih hk h0
      omega

/-! ### The main extraction -/

/-- A degenerate bipartite subdivision `D` of `K₄` consists of two disjoint tracks `P` and `Q`, each
with an odd number of vertices and at least three, together with the four edges `p₁q₁`, `p₁q_n`,
`p_mq₁` and `p_mq_n` between their ends. -/
theorem exists_two_tracks_of_degenerate [Finite X] {D : SimpleGraph X}
    (hbip : D.IsBipartite)
    (hsub : IsSubdivision (⊤ : SimpleGraph (Fin 4)) D)
    (hdegen : DegenerateK4Appearance D) :
    ∃ (P Q : List X) (_hP : 3 ≤ P.length) (_hQ : 3 ≤ Q.length),
      IsTrackList D P ∧ IsTrackList D Q ∧
      (∀ x ∈ P, x ∉ Q) ∧
      Odd P.length ∧ Odd Q.length ∧
      D.Adj P[0] Q[0] ∧
      D.Adj P[0] Q[Q.length - 1] ∧
      D.Adj P[P.length - 1] Q[0] ∧
      D.Adj P[P.length - 1] Q[Q.length - 1] := by
  classical
  obtain ⟨ι, T, hι, htrack, hlen, -, hdisjint, hnew, -, -⟩ := hsub
  obtain ⟨a, b, c, d, hnd, hab, hbc, hcd, hda, hbr⟩ := hdegen
  obtain ⟨col⟩ := hbip
  -- The four cycle vertices are pairwise distinct.
  have dab : a ≠ b := by rintro rfl; simp at hnd
  have dac : a ≠ c := by rintro rfl; simp at hnd
  have dad : a ≠ d := by rintro rfl; simp at hnd
  have dbc : b ≠ c := by rintro rfl; simp at hnd
  have dbd : b ≠ d := by rintro rfl; simp at hnd
  have dcd : c ≠ d := by rintro rfl; simp at hnd
  -- `Set.range ι = branchVertices D = {a, b, c, d}` : both sides have four elements.
  have hdeg4 : ∀ u : Fin 4, 3 ≤ ((⊤ : SimpleGraph (Fin 4)).neighborSet u).ncard :=
    three_le_degree_of_three_connected (⊤ : SimpleGraph (Fin 4)) k4_three_connected
  have hA : Set.range ι ⊆ branchVertices D :=
    range_subset_branchVertices hι htrack hlen hdisjint hnew hdeg4
  have hcard1 : (Set.range ι).ncard = 4 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hι, Set.ncard_univ]
    simp
  have hcard2 : ({a, b, c, d} : Set X).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [dab, dac, dad]),
      Set.ncard_insert_of_notMem (by simp [dbc, dbd]),
      Set.ncard_insert_of_notMem (by simp [dcd]), Set.ncard_singleton]
  have hrange : Set.range ι = ({a, b, c, d} : Set X) :=
    Set.eq_of_subset_of_ncard_le (hA.trans hbr) (by omega) (Set.toFinite _)
  obtain ⟨α, hα⟩ : a ∈ Set.range ι := by rw [hrange]; simp
  obtain ⟨β, hβ⟩ : b ∈ Set.range ι := by rw [hrange]; simp
  obtain ⟨γ, hγ⟩ : c ∈ Set.range ι := by rw [hrange]; simp
  obtain ⟨δ, hδ⟩ : d ∈ Set.range ι := by rw [hrange]; simp
  -- and so the four indices are pairwise distinct.
  have iαβ : α ≠ β := fun h => dab (by rw [← hα, ← hβ, h])
  have iαγ : α ≠ γ := fun h => dac (by rw [← hα, ← hγ, h])
  have iαδ : α ≠ δ := fun h => dad (by rw [← hα, ← hδ, h])
  have iβγ : β ≠ γ := fun h => dbc (by rw [← hβ, ← hγ, h])
  have iβδ : β ≠ δ := fun h => dbd (by rw [← hβ, ← hδ, h])
  have iγδ : γ ≠ δ := fun h => dcd (by rw [← hγ, ← hδ, h])
  have eαγ : (⊤ : SimpleGraph (Fin 4)).Adj α γ := by rw [SimpleGraph.top_adj]; exact iαγ
  have eβδ : (⊤ : SimpleGraph (Fin 4)).Adj β δ := by rw [SimpleGraph.top_adj]; exact iβδ
  -- The two diagonal tracks.
  have hPlen : 2 ≤ (T α γ).length := by
    have := hlen α γ eαγ; simp only [trackLength] at this; omega
  have hQlen : 2 ≤ (T β δ).length := by
    have := hlen β δ eβδ; simp only [trackLength] at this; omega
  have hPfirst : (T α γ)[0]'(by omega) = a := by
    rw [track_head (htrack α γ eαγ) (by omega)]; exact hα
  have hPlast : (T α γ)[(T α γ).length - 1]'(by omega) = c := by
    rw [track_getLast (htrack α γ eαγ) (by omega)]; exact hγ
  have hQfirst : (T β δ)[0]'(by omega) = b := by
    rw [track_head (htrack β δ eβδ) (by omega)]; exact hβ
  have hQlast : (T β δ)[(T β δ).length - 1]'(by omega) = d := by
    rw [track_getLast (htrack β δ eβδ) (by omega)]; exact hδ
  -- Parity of the two tracks, from the 2-colouring.
  have vala := (col a).isLt
  have valb := (col b).isLt
  have valc := (col c).isLt
  have vald := (col d).isLt
  have nab : ((col a : ℕ)) ≠ ((col b : ℕ)) := fun h => col.valid hab (Fin.val_injective h)
  have nbc : ((col b : ℕ)) ≠ ((col c : ℕ)) := fun h => col.valid hbc (Fin.val_injective h)
  have ncd : ((col c : ℕ)) ≠ ((col d : ℕ)) := fun h => col.valid hcd (Fin.val_injective h)
  have hcolP := track_color col (htrack α γ eαγ).1 ((T α γ).length - 1) (by omega) (by omega)
  have hcolQ := track_color col (htrack β δ eβδ).1 ((T β δ).length - 1) (by omega) (by omega)
  rw [hPfirst, hPlast] at hcolP
  rw [hQfirst, hQlast] at hcolQ
  have hoddP : Odd (T α γ).length := by rw [Nat.odd_iff]; omega
  have hoddQ : Odd (T β δ).length := by rw [Nat.odd_iff]; omega
  -- Vertex-disjointness of the two diagonal tracks.
  have hsne : s(α, γ) ≠ s(β, δ) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact iαβ h1
    · exact iαδ h1
  have hdisjPQ : ∀ x ∈ T α γ, x ∉ T β δ := by
    intro x hxP hxQ
    have hnotP : x ∉ trackInterior (T α γ) := fun hc =>
      hdisjint α γ β δ eαγ eβδ hsne _ hc hxQ
    have hrng : x ∈ Set.range ι := by
      rcases mem_ends_of_notMem_interior hxP hnotP (by omega) with h | h
      · exact ⟨α, by rw [hα]; rw [h, hPfirst]⟩
      · exact ⟨γ, by rw [hγ]; rw [h, hPlast]⟩
    have hnotQ : x ∉ trackInterior (T β δ) := fun hc => hnew β δ eβδ _ hc hrng
    rcases mem_ends_of_notMem_interior hxQ hnotQ (by omega) with h | h
    · rw [hQfirst] at h
      rcases mem_ends_of_notMem_interior hxP hnotP (by omega) with h' | h'
      · rw [hPfirst] at h'; exact dab (h'.symm.trans h)
      · rw [hPlast] at h'; exact dbc (h.symm.trans h')
    · rw [hQlast] at h
      rcases mem_ends_of_notMem_interior hxP hnotP (by omega) with h' | h'
      · rw [hPfirst] at h'; exact dad (h'.symm.trans h)
      · rw [hPlast] at h'; exact dcd (h'.symm.trans h)
  refine ⟨T α γ, T β δ, by omega, by omega, (htrack α γ eαγ).1, (htrack β δ eβδ).1,
    hdisjPQ, hoddP, hoddQ, ?_, ?_, ?_, ?_⟩
  · rw [hPfirst, hQfirst]; exact hab
  · rw [hPfirst, hQlast]; exact hda.symm
  · rw [hPlast, hQfirst]; exact hbc.symm
  · rw [hPlast, hQlast]; exact hcd

/-! ### Subgraph version -/

/-- A track of a subgraph `S` of `H` is a track of `H`, read along `Subtype.val`. -/
private theorem isTrackList_val {W : Type*} {H : SimpleGraph W} {S : H.Subgraph} {q : List ↥S.verts}
    (hq : IsTrackList S.coe q) : IsTrackList H (q.map Subtype.val) := by
  have hne : q.map Subtype.val ≠ [] := by
    cases q with
    | nil => exact absurd rfl hq.1
    | cons x t => exact List.cons_ne_nil _ _
  refine ⟨hne, hq.2.1.map Subtype.val_injective, ?_⟩
  intro i hi
  have hi' : i + 1 < q.length := by simpa using hi
  simpa using S.adj_sub (hq.2.2 i hi')

/-- If a bipartite graph `H` has a subgraph `S` that is a degenerate subdivision of `K₄`, then `H`
has two disjoint tracks `P` and `Q`, each with an odd number of vertices and at least three, whose
ends are joined by the four edges `p₁q₁`, `p₁q_n`, `p_mq₁` and `p_mq_n`. -/
theorem exists_two_tracks_of_degenerate_subgraph {W : Type*} [Finite W] {H : SimpleGraph W}
    (hbip : H.IsBipartite) (S : H.Subgraph)
    (hsub : IsSubdivision (⊤ : SimpleGraph (Fin 4)) S.coe)
    (hdegen : DegenerateK4Appearance S.coe) :
    ∃ (P Q : List W) (_hP : 3 ≤ P.length) (_hQ : 3 ≤ Q.length),
      IsTrackList H P ∧ IsTrackList H Q ∧
      (∀ x ∈ P, x ∉ Q) ∧
      Odd P.length ∧ Odd Q.length ∧
      H.Adj P[0] Q[0] ∧
      H.Adj P[0] Q[Q.length - 1] ∧
      H.Adj P[P.length - 1] Q[0] ∧
      H.Adj P[P.length - 1] Q[Q.length - 1] := by
  have hbip' : S.coe.IsBipartite :=
    SimpleGraph.Colorable.of_hom (subgraphCopy S).toHom hbip
  obtain ⟨P, Q, hP, hQ, htP, htQ, hdisj, hoP, hoQ, e1, e2, e3, e4⟩ :=
    exists_two_tracks_of_degenerate hbip' hsub hdegen
  refine ⟨P.map Subtype.val, Q.map Subtype.val, by simpa using hP, by simpa using hQ,
    isTrackList_val htP, isTrackList_val htQ, ?_, by simpa using hoP, by simpa using hoQ,
    ?_, ?_, ?_, ?_⟩
  · rintro x hx hxQ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, hvu⟩ := List.mem_map.mp hxQ
    exact hdisj u hu (by rw [← Subtype.val_injective hvu]; exact hv)
  · simpa using S.adj_sub e1
  · simpa using S.adj_sub e2
  · simpa using S.adj_sub e3
  · simpa using S.adj_sub e4

end PaperLib.PerfectGraph
