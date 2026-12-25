/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.NoEvenTrackOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.EndColours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.PairComplementConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# No connected set meets three disjoint edges of `X`

Let `X` be a set of edges of a cyclically 3-connected bipartite graph `H` such that no even track of
length at least four has its two end edges in `X` and no other edge in `X`. Let `H \ X` be the graph
without the edges of `X`. This file shows that no connected set of `H \ X` meets three pairwise
disjoint edges of `X`.

Take a minimal connected set `T` of `H \ X` that meets three such edges `e, f, g`. If `T` contains
only one end of each, then these three ends have pairwise different colours, which is impossible.
Suppose that `T` contains both ends `p, q` of `g`. By minimality `T` is a track of `H \ X` from an
end of `e` to an end of `f` that passes through `p` and `q`. Let `S` be the component of `H \ X`
minus `p, q` that contains the part of the track between `p` and `q`. Since `H` minus `p, q` is
connected, some edge `sv` of `X` leaves `S`. Then `pq`, `sv` and one of `e, f` again give three
vertices with pairwise different colours.

## Main results

* `no_connected_set_meets_three_disjoint_edges`: no connected set of `H \ X` meets three disjoint
  edges of `X`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W} {X : Set (Sym2 W)}

/-- Let `S` be a component of `H \ X` minus `p, q`, and let `C₃ ⊆ S` be a connected set with
neighbours of both `p` and `q` and with no end of an edge `e ∈ X` disjoint from `pq ∈ X`. Then `S`
contains no end of `e`. Otherwise the first end of `e` on a way from `C₃` through `S` has a colour
different from the colours of `p` and `q`, and these two are different. -/
private theorem notMem_component (hX : NoEvenTrackBetweenEdges H X) (hXE : X ⊆ H.edgeSet)
    (col : H.Coloring Bool) {e : Sym2 W} {p q : W} {S C₃ : Set W} (he : e ∈ X) (hpq : s(p, q) ∈ X)
    (hd : DisjointEdges e s(p, q)) (hS : IsComponent (H.deleteEdges X) {p, q}ᶜ S) (hCS : C₃ ⊆ S)
    (hC₃ : ConnectedSet (H.deleteEdges X) C₃) (hno : ∀ x ∈ C₃, x ∉ e)
    (hp : ∃ c ∈ C₃, (H.deleteEdges X).Adj p c) (hq : ∃ c ∈ C₃, (H.deleteEdges X).Adj q c) :
    ∀ x ∈ S, x ∉ e := by
  intro x hxS hxe
  obtain ⟨c, hc, -⟩ := id hp
  rcases (hS.connectedSet.reachableIn subset_rfl (hCS hc) hxS).sdiff_or_exists_adj
    (D := {z | z ∈ e}) (hno c hc) with h | ⟨y, hcy, a, ha, hya⟩
  · exact h.mem_right.2 hxe
  obtain ⟨a', rfl⟩ := Sym2.mem_iff_exists.mp ha
  obtain ⟨h1, h2, h3, h4⟩ := disjointEdges_mk.mp hd
  have haa' : a ≠ a' := (H.mem_edgeSet.mp (hXE he)).ne
  have hne : p ≠ q := (H.mem_edgeSet.mp (hXE hpq)).ne
  -- `a` reaches `p` and `q` through `C₃`, without passing through `a'` or the other one
  have hreach : ∀ {r r' : W}, (∃ c ∈ C₃, (H.deleteEdges X).Adj r c) → r ≠ a' → r ≠ r' →
      r' ∈ ({p, q} : Set W) → a ≠ r' → ReachableIn (H.deleteEdges X) {a', r'}ᶜ a r := by
    rintro r r' ⟨z, hz, hrz⟩ hra hrr' hr' har'
    have hsub : S \ {z | z ∈ s(a, a')} ⊆ {a', r'}ᶜ := by
      rintro w ⟨hwS, hw⟩ (rfl | rfl)
      exacts [hw (Sym2.mem_mk_right _ _), hS.subset hwS hr']
    have hC : C₃ ⊆ S \ {z | z ∈ s(a, a')} := fun w hw => ⟨hCS hw, hno w hw⟩
    exact (ReachableIn.of_adj (by simp [haa', har']) (hsub hcy.mem_right) hya.symm).trans
      (((hcy.symm.trans (hC₃.reachableIn hC hc hz)).mono le_rfl hsub).trans
        (ReachableIn.of_adj (hsub (hC hz)) (by simp [hra, hrr']) hrz.symm))
  exact false_of_ne
    (hX.color_ne hXE col he hpq h1 h4 (hreach hp h3.symm hne (by simp) h2) (by simp) (by simp))
    (hX.color_ne hXE col he (Sym2.eq_swap ▸ hpq) h2 h3 (hreach hq h4.symm hne.symm (by simp) h1)
      (by simp) (by simp))
    (col.valid (hXE hpq))

/-- Let `S` be a component of `H \ X` minus `p, q` with a neighbour of `p`, let `tt'` and `pq` be
disjoint edges of `X`, and let `C` be a connected set of `H \ X` that contains `t` and a neighbour
of `p`, but not `t', p, q`. Suppose `S` contains no end of `tt'`. Then no edge `sv ∈ X` with
`s ∈ S` and `v ∉ S` is disjoint from `tt'` and `pq`. If `v ∉ C`, then `t`, `p` and `s` have three
different colours. If `v ∈ C`, then `t`, `p` and `v` do. -/
private theorem false_of_crossing_edge (hX : NoEvenTrackBetweenEdges H X) (hXE : X ⊆ H.edgeSet)
    (col : H.Coloring Bool) {t t' p q s v : W} {S C : Set W} (ht : s(t, t') ∈ X)
    (hpq : s(p, q) ∈ X) (hsv : s(s, v) ∈ X) (hd : DisjointEdges s(t, t') s(p, q))
    (hd₁ : DisjointEdges s(s, v) s(t, t')) (hd₂ : DisjointEdges s(s, v) s(p, q))
    (hS : IsComponent (H.deleteEdges X) {p, q}ᶜ S) (hSp : ∃ c ∈ S, (H.deleteEdges X).Adj p c)
    (hSt : ∀ x ∈ S, x ∉ s(t, t')) (hsS : s ∈ S) (hvS : v ∉ S)
    (hC : ConnectedSet (H.deleteEdges X) C) (htC : t ∈ C) (ht'C : t' ∉ C) (hpC : p ∉ C)
    (hqC : q ∉ C) (hCp : ∃ c ∈ C, (H.deleteEdges X).Adj p c) : False := by
  obtain ⟨h1, h2, h3, h4⟩ := disjointEdges_mk.mp hd
  obtain ⟨h5, h6, h7, h8⟩ := disjointEdges_mk.mp hd₁
  obtain ⟨h9, h10, h11, h12⟩ := disjointEdges_mk.mp hd₂
  have hne : p ≠ q := (H.mem_edgeSet.mp (hXE hpq)).ne
  have hqS : q ∉ S := fun h => hS.subset h (by simp)
  have ht'S : t' ∉ S := fun h => hSt t' h (Sym2.mem_mk_right _ _)
  have hCp' := hC.union_singleton hCp
  have hSp' := hS.connectedSet.union_singleton hSp
  have htp : col t ≠ col p := hX.color_ne hXE col ht hpq h1 h4
    (hCp'.reachableIn subset_rfl (by simp [htC]) (by simp)) (by simp [ht'C, h3])
    (by simp [hqC, hne.symm])
  by_cases hvC : v ∈ C
  · have hsC : s ∉ C := fun h => hSt t (hS.subset_of_connectedSet_of_mem hC
      (fun x hx => by rintro (rfl | rfl) <;> contradiction) h hsS htC) (Sym2.mem_mk_left _ _)
    exact false_of_ne htp
      (hX.color_ne hXE col ht (Sym2.eq_swap ▸ hsv) h7.symm h6.symm
        (hC.reachableIn subset_rfl htC hvC) ht'C hsC)
      (hX.color_ne hXE col hpq (Sym2.eq_swap ▸ hsv) h11.symm h10.symm
        (hCp'.reachableIn subset_rfl (by simp) (by simp [hvC])) (by simp [hqC, hne.symm])
        (by simp [hsC, h9]))
  · have hCS := hCp'.union hSp' (Or.inl ⟨p, by simp, by simp⟩)
    exact false_of_ne htp
      (hX.color_ne hXE col ht hsv h5.symm h8.symm
        (hCS.reachableIn subset_rfl (by simp [htC]) (by simp [hsS])) (by simp [ht'C, h3, ht'S])
        (by simp [hvC, h11, hvS]))
      (hX.color_ne hXE col hpq hsv h9.symm h12.symm
        (hSp'.reachableIn subset_rfl (by simp) (by simp [hsS])) (by simp [hqS, hne.symm])
        (by simp [h11, hvS]))

/-- Let `tt'`, `ww'` and `pq` be disjoint edges of `X`, and let `P` be a track of `H \ X` from `t`
to `w` that passes first through `p` and later through `q`, but not through `t'` or `w'`. This is
impossible. Let `S` be the component of `H \ X` minus `p, q` that contains the piece of `P` between
`p` and `q`. It contains no end of `tt'` or `ww'`. Since `H` minus `p, q` is connected, some edge
`sv` of `H` leaves `S`. It lies in `X`, and `v` is not an end of both `tt'` and `ww'`, so
`false_of_crossing_edge` applies to the piece of `P` before `p` or to the piece after `q`. -/
private theorem false_of_track [Finite W] (hc3 : CyclicallyThreeConnected H)
    (hX : NoEvenTrackBetweenEdges H X) (hXE : X ⊆ H.edgeSet) (col : H.Coloring Bool)
    {t t' w w' p q : W} {l₁ l₂ l₃ : List W} (ht : s(t, t') ∈ X) (hw : s(w, w') ∈ X)
    (hpq : s(p, q) ∈ X) (hd₁ : DisjointEdges s(t, t') s(p, q))
    (hd₂ : DisjointEdges s(w, w') s(p, q)) (hd₃ : DisjointEdges s(t, t') s(w, w'))
    (hP : IsTrackFrom (H.deleteEdges X) (l₁ ++ p :: (l₂ ++ q :: l₃)) t w)
    (ht' : t' ∉ l₁ ++ p :: (l₂ ++ q :: l₃)) (hw' : w' ∉ l₁ ++ p :: (l₂ ++ q :: l₃)) : False := by
  have htp := disjointEdges_mk.mp hd₁
  have hwp := disjointEdges_mk.mp hd₂
  -- `t` lies before `p`, and `w` lies after `q`
  obtain ⟨l₁, rfl⟩ : ∃ l, l₁ = t :: l := by
    have h := hP.head?_eq
    cases l₁ with
    | nil => exact absurd (Option.some_injective _ h).symm htp.1
    | cons a l => exact ⟨l, by rw [Option.some_injective _ h]⟩
  have hwl : w ∈ l₃ := by
    have h := hP.getLast?_eq
    rw [show t :: l₁ ++ p :: (l₂ ++ q :: l₃) = (t :: l₁ ++ p :: l₂) ++ q :: l₃ by simp,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h
    exact List.mem_of_ne_of_mem hwp.2.1 (List.mem_of_getLast? h)
  -- the three pieces of the track are connected, and the middle one is not empty
  obtain ⟨hc₁, hr, hlp⟩ := List.isChain_append.mp hP.isTrackList.isChain
  obtain ⟨a, l₂, rfl⟩ : ∃ a l, l₂ = a :: l := by
    refine List.exists_cons_of_ne_nil ?_
    rintro rfl
    exact (SimpleGraph.deleteEdges_adj.mp (List.isChain_cons_cons.mp hr).1).2 hpq
  obtain ⟨b, l₃, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hwl)
  obtain ⟨hpa, hr⟩ := List.isChain_cons_cons.mp hr
  obtain ⟨hc₂, hr, hlq⟩ := List.isChain_append (l₁ := a :: l₂).mp hr
  obtain ⟨hqb, hc₃⟩ := List.isChain_cons_cons.mp hr
  obtain ⟨hp₁, hq₁, hp₂, hq₂, ht₂, hw₂, hp₃, hq₃⟩ : p ∉ t :: l₁ ∧ q ∉ t :: l₁ ∧ p ∉ a :: l₂ ∧
      q ∉ a :: l₂ ∧ t ∉ a :: l₂ ∧ w ∉ a :: l₂ ∧ p ∉ b :: l₃ ∧ q ∉ b :: l₃ := by
    have := hP.nodup
    grind [List.nodup_append]
  simp only [List.mem_append, List.mem_cons (b := p), List.mem_cons (b := q), not_or] at ht' hw'
  obtain ⟨ht'₁, -, ht'₂, -⟩ := ht'
  obtain ⟨-, -, hw'₂, -, hw'₃⟩ := hw'
  have hC₂ := connectedSet_setOf_mem_of_isChain hc₂
  have hpC₁ : ∃ c ∈ {x | x ∈ t :: l₁}, (H.deleteEdges X).Adj p c :=
    ⟨_, List.getLast_mem (List.cons_ne_nil _ _), (hlp _ (List.getLast_mem_getLast? _) p rfl).symm⟩
  have hqC₂ : ∃ c ∈ {x | x ∈ a :: l₂}, (H.deleteEdges X).Adj q c :=
    ⟨_, List.getLast_mem (List.cons_ne_nil _ _), (hlq _ (List.getLast_mem_getLast? _) q rfl).symm⟩
  have hpC₂ : ∃ c ∈ {x | x ∈ a :: l₂}, (H.deleteEdges X).Adj p c := ⟨a, by simp, hpa⟩
  obtain ⟨S, hS, hCS⟩ := hC₂.exists_isComponent_superset (A := {p, q}ᶜ) (by
    rintro x hx (rfl | rfl) <;> contradiction)
  have hSt := notMem_component hX hXE col ht hpq hd₁ hS hCS hC₂ (fun x hx h =>
    (Sym2.mem_iff.mp h).elim (fun h => ht₂ (h ▸ hx)) fun h => ht'₂ (h ▸ hx)) hpC₂ hqC₂
  have hSw := notMem_component hX hXE col hw hpq hd₂ hS hCS hC₂ (fun x hx h =>
    (Sym2.mem_iff.mp h).elim (fun h => hw₂ (h ▸ hx)) fun h => hw'₂ (h ▸ hx)) hpC₂ hqC₂
  -- some edge `sv` of `H` leaves `S`
  obtain ⟨s, -, hsS, v, hv, hvS, hsv⟩ := ((hc3.connectedSet_compl_pair_of_adj (hXE hpq)).reachableIn
    subset_rfl (hS.subset (hCS (by simp : a ∈ a :: l₂))) (show t ∈ ({p, q} : Set W)ᶜ by
      simp [htp.1, htp.2.1])).exists_adj_of_mem_of_notMem (hCS (by simp : a ∈ a :: l₂))
      fun h => hSt t h (by simp)
  have hsvX : s(s, v) ∈ X := by
    by_contra h
    exact hvS (hS.mem_of_adj hsS hv (SimpleGraph.deleteEdges_adj.mpr ⟨hsv, h⟩))
  have hdis : ∀ {x y}, (∀ z ∈ S, z ∉ s(x, y)) → v ∉ s(x, y) → DisjointEdges s(s, v) s(x, y) :=
    fun h h' z ⟨hz, hz'⟩ => (Sym2.mem_iff.mp hz).elim (fun e => h s hsS (e ▸ hz'))
      fun e => h' (e ▸ hz')
  have hd := hdis (x := p) (y := q) (fun z hz hz' => hS.subset hz (by simpa using hz'))
    fun h => hv (by simpa using h)
  by_cases hvt : v ∈ s(t, t')
  · have hvw : v ∉ s(w, w') := fun h => hd₃ v ⟨hvt, h⟩
    rw [Sym2.eq_swap (a := p) (b := q)] at hd hd₂ hpq
    exact false_of_crossing_edge hX hXE col hw hpq hsvX hd₂ (hdis hSw hvw) hd
      (Set.pair_comm p q ▸ hS) (hqC₂.imp fun _ h => ⟨hCS h.1, h.2⟩) hSw hsS hvS
      (connectedSet_setOf_mem_of_isChain hc₃) hwl hw'₃ hq₃ hp₃
      ⟨b, by simp, hqb⟩
  · exact false_of_crossing_edge hX hXE col ht hpq hsvX hd₁ (hdis hSt hvt) hd hS
      (hpC₂.imp fun _ h => ⟨hCS h.1, h.2⟩) hSt hsS hvS (connectedSet_setOf_mem_of_isChain hc₁)
      (List.mem_cons_self ..) ht'₁ hp₁ hq₁ hpC₁

/-- Let `T` be connected in `H \ X` and meet the disjoint edges `e, f, g ∈ X`, and suppose that no
smaller connected set meets all three. Then `T` contains only one end of `g`. Otherwise take a track
in `T` from `e` to `f`. If it misses `g`, then we may remove one end of `g` from `T` and keep the
component with the track and the other end, which is a smaller set. If it meets `g`, then it
contains all of `T`, which contradicts `false_of_track`. -/
private theorem eq_of_mem_of_minimal [Finite W] (hc3 : CyclicallyThreeConnected H)
    (hX : NoEvenTrackBetweenEdges H X) (hXE : X ⊆ H.edgeSet) (col : H.Coloring Bool)
    {e f g : Sym2 W} (he : e ∈ X) (hf : f ∈ X) (hg : g ∈ X) (hef : DisjointEdges e f)
    (heg : DisjointEdges e g) (hfg : DisjointEdges f g) {T : Set W}
    (hT : ConnectedSet (H.deleteEdges X) T) (heT : ∃ v ∈ T, v ∈ e) (hfT : ∃ v ∈ T, v ∈ f)
    (hmin : ∀ D ⊆ T, ConnectedSet (H.deleteEdges X) D → (∃ v ∈ D, v ∈ e) → (∃ v ∈ D, v ∈ f) →
      (∃ v ∈ D, v ∈ g) → T ⊆ D) {p q : W} (hpT : p ∈ T) (hqT : q ∈ T) (hpg : p ∈ g) (hqg : q ∈ g) :
    p = q := by
  by_contra hpq
  obtain rfl : g = s(p, q) := ((Sym2.mem_and_mem_iff hpq).mp ⟨hpg, hqg⟩)
  -- take a track `P` in `T` from `e` to `f` that meets these edges in `T` only at its ends
  obtain ⟨t, ⟨hte, htT⟩, w, ⟨hwf, hwT⟩, P, hP, hPT, hPe, hPf⟩ :=
    hT.exists_track_meeting_sets_only_at_ends {v | v ∈ e ∧ v ∈ T} {v | v ∈ f ∧ v ∈ T}
      (heT.imp fun _ h => h.symm) (hfT.imp fun _ h => h.symm) (fun _ h => h.2) fun _ h => h.2
  have hPc : ConnectedSet (H.deleteEdges X) {x | x ∈ P} :=
    connectedSet_setOf_mem_of_isChain hP.isTrackList.isChain
  have htP : t ∈ P := List.mem_of_head? hP.head?_eq
  have hwP : w ∈ P := List.mem_of_getLast? hP.getLast?_eq
  by_cases hPg : ∃ v ∈ P, v ∈ s(p, q)
  · -- if `P` meets `g`, then it contains all of `T`, and `false_of_track` applies
    have hTP := hmin {x | x ∈ P} hPT hPc ⟨t, htP, hte⟩ ⟨w, hwP, hwf⟩ hPg
    obtain ⟨t', rfl⟩ := Sym2.mem_iff_exists.mp hte
    obtain ⟨w', rfl⟩ := Sym2.mem_iff_exists.mp hwf
    have ht'P : t' ∉ P := fun h => (H.mem_edgeSet.mp (hXE he)).ne
      (hPe t' h ⟨Sym2.mem_mk_right _ _, hPT t' h⟩).symm
    have hw'P : w' ∉ P := fun h => (H.mem_edgeSet.mp (hXE hf)).ne
      (hPf w' h ⟨Sym2.mem_mk_right _ _, hPT w' h⟩).symm
    obtain ⟨l₁, r, rfl⟩ := List.append_of_mem (hTP hpT)
    rcases List.mem_append.mp (hTP hqT) with h | h
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h
      rw [Sym2.eq_swap (a := p) (b := q)] at hg heg hfg
      exact false_of_track hc3 hX hXE col he hf hg heg hfg hef (by simpa using hP)
        (by simpa using ht'P) (by simpa using hw'P)
    · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem (List.mem_of_ne_of_mem (Ne.symm hpq) h)
      exact false_of_track hc3 hX hXE col he hf hg heg hfg hef hP ht'P hw'P
  · -- some end `d` of `g` is reached from `t` without passing through the other end `d'`
    push Not at hPg
    rcases (hT.reachableIn subset_rfl htT hpT).sdiff_or_exists_adj (D := {v | v ∈ s(p, q)})
      (hPg t htP) with h | ⟨c, htc, d, hd, hcd⟩
    · exact h.mem_right.2 hpg
    obtain ⟨d', hdd'⟩ := Sym2.mem_iff_exists.mp hd
    have hgT : ∀ v ∈ s(p, q), v ∈ T := by simp [hpT, hqT]
    rw [hdd'] at hPg htc hgT hg
    have hsub : T \ {v | v ∈ s(d, d')} ⊆ T \ {d'} :=
      Set.sdiff_subset_sdiff_right (by simp)
    -- let `D` be the component of `T` without `d'` that contains `t`. It contains `d` and the
    -- track, so it meets all three edges
    obtain ⟨D, hD, htD⟩ := exists_isComponent_mem (H.deleteEdges X) (T \ {d'})
      (hsub htc.mem_left)
    have hcD : c ∈ D := (htc.mono le_rfl hsub).mem_of_closed
      (fun _ hx _ hy hxy => hD.mem_of_adj hx hy hxy) htD
    have hdD : d ∈ D := hD.mem_of_adj hcD ⟨hgT d (by simp), (H.mem_edgeSet.mp (hXE hg)).ne⟩ hcd
    have hwD : w ∈ D := hD.subset_of_connectedSet_of_mem (A := T \ {d'}) hPc
      (fun v hv => ⟨hPT v hv, fun h =>
      hPg v hv (h ▸ Sym2.mem_mk_right d d')⟩) htP htD hwP
    exact (hD.subset (hmin D (hD.subset.trans Set.sdiff_subset) hD.connectedSet ⟨t, htD, hte⟩
      ⟨w, hwD, hwf⟩ ⟨d, hdD, hd⟩ (hgT d' (by simp)))).2 rfl

/-- Let `H` be bipartite and cyclically 3-connected, and suppose there is no even track between
edges of `X`. Then no set that is connected in `H` with the edges of `X` deleted meets each of three
pairwise disjoint edges of `X`. -/
theorem no_connected_set_meets_three_disjoint_edges [Finite W] (hbip : H.IsBipartite)
    (hc3 : CyclicallyThreeConnected H) (hXE : X ⊆ H.edgeSet) (hX : NoEvenTrackBetweenEdges H X)
    {A : Set W} (hA : ConnectedSet (H.deleteEdges X) A) {e f g : Sym2 W} (he : e ∈ X) (hf : f ∈ X)
    (hg : g ∈ X) (hef : DisjointEdges e f) (heg : DisjointEdges e g) (hfg : DisjointEdges f g)
    (heA : ∃ v ∈ A, v ∈ e) (hfA : ∃ v ∈ A, v ∈ f) (hgA : ∃ v ∈ A, v ∈ g) : False := by
  obtain ⟨col⟩ := exists_boolColoring_of_isBipartite hbip
  obtain ⟨T, ⟨hT, ⟨a, haT, hae⟩, ⟨b, hbT, hbf⟩, c, hcT, hcg⟩, hmin⟩ :=
    (Set.toFinite {T : Set W | ConnectedSet (H.deleteEdges X) T ∧ (∃ v ∈ T, v ∈ e) ∧
      (∃ v ∈ T, v ∈ f) ∧ ∃ v ∈ T, v ∈ g}).exists_minimal ⟨A, hA, heA, hfA, hgA⟩
  have hswap : ∀ {e f : Sym2 W}, DisjointEdges e f → DisjointEdges f e := fun h w hw => h w hw.symm
  have hu : ∀ {x y}, x ∈ T → y ∈ T → x ∈ g → y ∈ g → x = y :=
    fun hx hy => eq_of_mem_of_minimal hc3 hX hXE col he hf hg hef heg hfg hT ⟨a, haT, hae⟩
      ⟨b, hbT, hbf⟩ (fun D hD hDc h1 h2 h3 => hmin ⟨hDc, h1, h2, h3⟩ hD) hx hy
  have hv : ∀ {x y}, x ∈ T → y ∈ T → x ∈ f → y ∈ f → x = y :=
    fun hx hy => eq_of_mem_of_minimal hc3 hX hXE col he hg hf heg hef (hswap hfg) hT ⟨a, haT, hae⟩
      ⟨c, hcT, hcg⟩ (fun D hD hDc h1 h2 h3 => hmin ⟨hDc, h1, h3, h2⟩ hD) hx hy
  have hw : ∀ {x y}, x ∈ T → y ∈ T → x ∈ e → y ∈ e → x = y :=
    fun hx hy => eq_of_mem_of_minimal hc3 hX hXE col hf hg he hfg (hswap hef) (hswap heg) hT
      ⟨b, hbT, hbf⟩ ⟨c, hcT, hcg⟩ (fun D hD hDc h1 h2 h3 => hmin ⟨hDc, h3, h1, h2⟩ hD) hx hy
  obtain ⟨a', rfl⟩ := Sym2.mem_iff_exists.mp hae
  obtain ⟨b', rfl⟩ := Sym2.mem_iff_exists.mp hbf
  obtain ⟨c', rfl⟩ := Sym2.mem_iff_exists.mp hcg
  have ha' : a' ∉ T := fun h => (H.mem_edgeSet.mp (hXE he)).ne (hw haT h hae (by simp))
  have hb' : b' ∉ T := fun h => (H.mem_edgeSet.mp (hXE hf)).ne (hv hbT h hbf (by simp))
  have hc' : c' ∉ T := fun h => (H.mem_edgeSet.mp (hXE hg)).ne (hu hcT h hcg (by simp))
  have hne : ∀ {x x' y y'}, s(x, x') ∈ X → s(y, y') ∈ X → DisjointEdges s(x, x') s(y, y') →
      x ∈ T → y ∈ T → x' ∉ T → y' ∉ T → col x ≠ col y := fun hx hy hd hxT hyT hx' hy' =>
    have ⟨hxy, _, _, hxy'⟩ := disjointEdges_mk.mp hd
    hX.color_ne hXE col hx hy hxy hxy'
      (hT.reachableIn subset_rfl hxT hyT) hx' hy'
  exact false_of_ne (hne he hf hef haT hbT ha' hb') (hne he hg heg haT hcT ha' hc')
    (hne hf hg hfg hbT hcT hb' hc')

end PaperLib.PerfectGraph
