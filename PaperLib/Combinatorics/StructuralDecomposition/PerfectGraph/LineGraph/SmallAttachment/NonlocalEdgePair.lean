/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Datum.Compose
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Tactic.TypeStar

/-!
# A nonlocal pair of edges

In a bipartite cyclically 3-connected graph, a set of edges that is not local contains two edges
that already form a set that is not local.

## Main results

* `exists_pair_not_local_of_not_local`: a nonlocal set contains a nonlocal pair

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A bipartite graph has no triangle. -/
private theorem no_triangle {W : Type*} {H : SimpleGraph W} (hbip : H.IsBipartite)
    {a b c : W} (hab : H.Adj a b) (hbc : H.Adj b c) (hac : H.Adj a c) : False := by
  obtain ⟨f⟩ := hbip
  have h1 := f.valid hab
  have h2 := f.valid hbc
  have h3 := f.valid hac
  revert h1 h2 h3
  generalize f a = A
  generalize f b = B
  generalize f c = C
  revert A B C
  decide

/-- When `x₁ = s(a, b)` is the sole edge of its branch and `{x₁, x'}` is local with `a ∉ x'`,
the edge `x'` must contain the other endpoint `b`. -/
private theorem mem_other_end_of_local_singleton_branch {W : Type*} [Finite W] {H : SimpleGraph W}
    {m : ℕ} {J : SimpleGraph (Fin m)} {ι : Fin m → W} {T : Fin m → Fin m → List W}
    (hι : Function.Injective ι)
    (htrack : ∀ (u v : Fin m), J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v))
    (hlen : ∀ (u v : Fin m), J.Adj u v → 1 ≤ trackLength (T u v))
    (hrev : ∀ (u v : Fin m), J.Adj u v → T v u = (T u v).reverse)
    (hdisjint : ∀ (u v u' v' : Fin m), J.Adj u v → J.Adj u' v' → s(u, v) ≠ s(u', v') →
      ∀ w ∈ trackInterior (T u v), w ∉ T u' v')
    (hnew : ∀ (u v : Fin m), J.Adj u v → ∀ w ∈ trackInterior (T u v), w ∉ Set.range ι)
    (hcover : ∀ (w : W), (∃ u, w = ι u) ∨ ∃ u v, J.Adj u v ∧ w ∈ trackInterior (T u v))
    (hedges : H.edgeSet = ⋃ u, ⋃ v, ⋃ (_ : J.Adj u v), trackEdges (T u v))
    (hdeg : ∀ (u : Fin m), 3 ≤ (J.neighborSet u).ncard)
    (htrackUniq : ∀ (u v u' v' : Fin m), J.Adj u v → J.Adj u' v' → ∀ e ∈ trackEdges (T u v),
      e ∈ trackEdges (T u' v') → trackEdges (T u v) = trackEdges (T u' v'))
    {p₀ q₀ : Fin m} (hpq : J.Adj p₀ q₀) {a b : W} {x₁ x' : Sym2 W}
    (hx₁eq : x₁ = s(a, b)) (hx₁Tp : x₁ ∈ trackEdges (T p₀ q₀))
    (hsingle : ∀ f ∈ trackEdges (T p₀ q₀), f = x₁)
    (hax' : a ∉ x') (hloc : LocalForLineGraph H ({x₁, x'} : Set (Sym2 W))) :
    b ∈ x' := by
  have := Fintype.ofFinite W
  have hax₁ : a ∈ x₁ := by rw [hx₁eq]; exact Sym2.mem_mk_left a b
  rcases hloc with ⟨c, _, hsub⟩ | ⟨qq, hqq, hsub⟩
  · have h1 : c ∈ x₁ := (hsub (Set.mem_insert _ _)).2
    have h2 : c ∈ x' := (hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))).2
    rw [hx₁eq] at h1
    rcases Sym2.mem_iff.mp h1 with h | h
    · exact absurd (h ▸ h2) hax'
    · exact h ▸ h2
  · exfalso
    have h1 : x₁ ∈ trackEdges qq := hsub (Set.mem_insert _ _)
    have h2 : x' ∈ trackEdges qq := hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hq2 : 2 ≤ qq.length := by obtain ⟨k, hk, -⟩ := h1; omega
    obtain ⟨a', b', hab', heq⟩ := exists_trackEdges_eq_of_isBranch
      hι htrack hlen hrev hdisjint hnew hcover hedges hdeg hqq hq2
    rw [heq] at h1 h2
    have := htrackUniq a' b' p₀ q₀ hab' hpq x₁ h1 hx₁Tp
    exact hax' (hsingle x' (this ▸ h2) ▸ hax₁)

/-- Case where an edge `x₁ ∈ X` has both ends in `branchVertices H`: two edges of `X` form a
nonlocal pair. -/
private theorem exists_nonlocal_pair_of_both_branch_ends {W : Type*} [Finite W] {H : SimpleGraph W}
    (hbip : H.IsBipartite) {X : Set (Sym2 W)} (hXE : X ⊆ H.edgeSet) {m : ℕ}
    {J : SimpleGraph (Fin m)} {ι : Fin m → W} {T : Fin m → Fin m → List W}
    (hι : Function.Injective ι)
    (htrack : ∀ (u v : Fin m), J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v))
    (hlen : ∀ (u v : Fin m), J.Adj u v → 1 ≤ trackLength (T u v))
    (hrev : ∀ (u v : Fin m), J.Adj u v → T v u = (T u v).reverse)
    (hdisjint : ∀ (u v u' v' : Fin m), J.Adj u v → J.Adj u' v' → s(u, v) ≠ s(u', v') →
      ∀ w ∈ trackInterior (T u v), w ∉ T u' v')
    (hnew : ∀ (u v : Fin m), J.Adj u v → ∀ w ∈ trackInterior (T u v), w ∉ Set.range ι)
    (hcover : ∀ (w : W), (∃ u, w = ι u) ∨ ∃ u v, J.Adj u v ∧ w ∈ trackInterior (T u v))
    (hedges : H.edgeSet = ⋃ u, ⋃ v, ⋃ (_ : J.Adj u v), trackEdges (T u v))
    (hdeg : ∀ (u : Fin m), 3 ≤ (J.neighborSet u).ncard) (hbv₂ : branchVertices H ⊆ Set.range ι)
    (htrackEq : ∀ (u v u' v' : Fin m), J.Adj u v → J.Adj u' v' → s(u, v) = s(u', v') →
      trackEdges (T u v) = trackEdges (T u' v'))
    (htrackUniq : ∀ (u v u' v' : Fin m), J.Adj u v → J.Adj u' v' → ∀ e ∈ trackEdges (T u v),
      e ∈ trackEdges (T u' v') → trackEdges (T u v) = trackEdges (T u' v'))
    (hendPair : ∀ (a b : W) (u' v' : Fin m), J.Adj u' v' → ∀ (e f : Sym2 W),
      e ∈ trackEdges (T u' v') → f ∈ trackEdges (T u' v') → a ∈ e → b ∈ f → a ∈ branchVertices H →
      b ∈ branchVertices H → a ≠ b → a = ι u' ∧ b = ι v' ∨ a = ι v' ∧ b = ι u')
    (hendTrack2 : ∀ (a b : W) (p₀ q₀ u' v' : Fin m), J.Adj p₀ q₀ → J.Adj u' v' → a = ι p₀ →
      b = ι q₀ → ∀ (e f : Sym2 W), e ∈ trackEdges (T u' v') → f ∈ trackEdges (T u' v') → a ∈ e →
      b ∈ f → trackEdges (T u' v') = trackEdges (T p₀ q₀))
    (hA : ∀ c ∈ branchVertices H, ∃ e ∈ X, c ∉ e)
    {x₁ : Sym2 W} (hx₁X : x₁ ∈ X) {b₁ d : W} (hx₁eq : x₁ = s(b₁, d))
    (hb₁bv : b₁ ∈ branchVertices H) (hd : d ∈ branchVertices H) (hadj : H.Adj b₁ d)
    {u v : Fin m} (huv : J.Adj u v) (hx₁T : x₁ ∈ trackEdges (T u v)) :
    ∃ x₁' ∈ X, ∃ x₂' ∈ X, ¬ LocalForLineGraph H {x₁', x₂'} := by
  have := Fintype.ofFinite W
  have hb₁x : b₁ ∈ x₁ := by rw [hx₁eq]; exact Sym2.mem_mk_left b₁ d
  have hdx : d ∈ x₁ := by rw [hx₁eq]; exact Sym2.mem_mk_right b₁ d
  obtain ⟨p₀, q₀, hpq, hb₁p, hdq, hx₁Tp⟩ :
      ∃ p₀ q₀ : Fin m, J.Adj p₀ q₀ ∧ b₁ = ι p₀ ∧ d = ι q₀ ∧ x₁ ∈ trackEdges (T p₀ q₀) := by
    rcases hendPair b₁ d u v huv x₁ x₁ hx₁T hx₁T hb₁x hdx hb₁bv hd hadj.ne with
      ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨u, v, huv, e1, e2, hx₁T⟩
    · exact ⟨v, u, huv.symm, e1, e2, by rw [htrackEq v u u v huv.symm huv Sym2.eq_swap]; exact hx₁T⟩
  obtain ⟨i, hi, hie⟩ := id hx₁Tp
  have hbvi : (T p₀ q₀)[i]'(by omega) ∈ branchVertices H ∧
      (T p₀ q₀)[i + 1]'hi ∈ branchVertices H := by
    have h' : s(b₁, d) = s((T p₀ q₀)[i]'(by omega), (T p₀ q₀)[i + 1]'hi) := by
      rw [← hx₁eq]; exact hie
    rcases Sym2.eq_iff.mp h' with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨e1 ▸ hb₁bv, e2 ▸ hd⟩
    · exact ⟨e2 ▸ hd, e1 ▸ hb₁bv⟩
  have hlen2 : (T p₀ q₀).length = 2 :=
    track_edge_len_two (T p₀ q₀) i hi
      (fun hh => hnew p₀ q₀ hpq _ hh (hbv₂ hbvi.1))
      (fun hh => hnew p₀ q₀ hpq _ hh (hbv₂ hbvi.2))
  have hi0 : i = 0 := by omega
  subst hi0
  have hsingle : ∀ f ∈ trackEdges (T p₀ q₀), f = x₁ := by
    rintro f ⟨j, hj, hje⟩
    have hj0 : j = 0 := by omega
    subst hj0; exact hje.trans hie.symm
  obtain ⟨x₂, hx₂X, hx₂b₁⟩ := hA b₁ hb₁bv
  obtain ⟨x₃, hx₃X, hx₃d⟩ := hA d hd
  by_cases hloc12 : LocalForLineGraph H ({x₁, x₂} : Set (Sym2 W))
  swap; · exact ⟨x₁, hx₁X, x₂, hx₂X, hloc12⟩
  by_cases hloc13 : LocalForLineGraph H ({x₁, x₃} : Set (Sym2 W))
  swap; · exact ⟨x₁, hx₁X, x₃, hx₃X, hloc13⟩
  have hdx₂ : d ∈ x₂ := mem_other_end_of_local_singleton_branch hι htrack hlen hrev hdisjint hnew
    hcover hedges hdeg htrackUniq hpq hx₁eq hx₁Tp hsingle hx₂b₁ hloc12
  have hb₁x₃ : b₁ ∈ x₃ := mem_other_end_of_local_singleton_branch hι htrack hlen hrev hdisjint hnew
    hcover hedges hdeg htrackUniq hpq (hx₁eq.trans Sym2.eq_swap) hx₁Tp hsingle hx₃d hloc13
  refine ⟨x₂, hx₂X, x₃, hx₃X, ?_⟩
  rintro (⟨c, _, hsub⟩ | ⟨qq, hqq, hsub⟩)
  · have h1 : c ∈ x₂ := (hsub (Set.mem_insert _ _)).2
    have h2 : c ∈ x₃ := (hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))).2
    have hcb₁ : c ≠ b₁ := fun h => hx₂b₁ (h ▸ h1)
    have hcd : c ≠ d := fun h => hx₃d (h ▸ h2)
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hdx₂
    rw [hw] at h1
    have hcw : c = w := (Sym2.mem_iff.mp h1).elim (fun h => absurd h hcd) id
    have hadj2 : H.Adj d c := by
      have hh := hXE hx₂X; rw [hw, ← hcw] at hh; rwa [SimpleGraph.mem_edgeSet] at hh
    obtain ⟨w', hw'⟩ := Sym2.mem_iff_exists.mp hb₁x₃
    rw [hw'] at h2
    have hcw' : c = w' := (Sym2.mem_iff.mp h2).elim (fun h => absurd h hcb₁) id
    have hadj3 : H.Adj b₁ c := by
      have hh := hXE hx₃X; rw [hw', ← hcw'] at hh; rwa [SimpleGraph.mem_edgeSet] at hh
    exact no_triangle hbip hadj hadj2 hadj3
  · have h1 : x₂ ∈ trackEdges qq := hsub (Set.mem_insert _ _)
    have h2 : x₃ ∈ trackEdges qq := hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hq2 : 2 ≤ qq.length := by obtain ⟨k, hk, -⟩ := h1; omega
    obtain ⟨a', b', hab', heq⟩ := exists_trackEdges_eq_of_isBranch
      hι htrack hlen hrev hdisjint hnew hcover hedges hdeg hqq hq2
    rw [heq] at h1 h2
    have hEq1 := hendTrack2 d b₁ q₀ p₀ a' b' hpq.symm hab' hdq hb₁p x₂ x₃ h1 h2 hdx₂ hb₁x₃
    have hEq2 := htrackEq q₀ p₀ p₀ q₀ hpq.symm hpq Sym2.eq_swap
    exact hx₂b₁ (hsingle x₂ (hEq2 ▸ hEq1 ▸ h1) ▸ hb₁x)

/-- The case where every edge of `X` has an end that is a branch-vertex: two edges of `X` already
form a set that is not local. -/
private theorem exists_nonlocal_pair_of_branchVertex_ends {W : Type*} [Finite W] {H : SimpleGraph W}
    (hbip : H.IsBipartite) {X : Set (Sym2 W)} (hXE : X ⊆ H.edgeSet) {m : ℕ}
    {J : SimpleGraph (Fin m)} {ι : Fin m → W} {T : Fin m → Fin m → List W}
    (hι : Function.Injective ι)
    (htrack : ∀ (u v : Fin m), J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v))
    (hlen : ∀ (u v : Fin m), J.Adj u v → 1 ≤ trackLength (T u v))
    (hrev : ∀ (u v : Fin m), J.Adj u v → T v u = (T u v).reverse)
    (hdisjint : ∀ (u v u' v' : Fin m), J.Adj u v → J.Adj u' v' → s(u, v) ≠ s(u', v') →
      ∀ w ∈ trackInterior (T u v), w ∉ T u' v')
    (hnew : ∀ (u v : Fin m), J.Adj u v → ∀ w ∈ trackInterior (T u v), w ∉ Set.range ι)
    (hcover : ∀ (w : W), (∃ u, w = ι u) ∨ ∃ u v, J.Adj u v ∧ w ∈ trackInterior (T u v))
    (hedges : H.edgeSet = ⋃ u, ⋃ v, ⋃ (_ : J.Adj u v), trackEdges (T u v))
    (hdeg : ∀ (u : Fin m), 3 ≤ (J.neighborSet u).ncard) (hbv₂ : branchVertices H ⊆ Set.range ι)
    (hedgeTrack : ∀ e ∈ H.edgeSet, ∃ u v, J.Adj u v ∧ e ∈ trackEdges (T u v))
    (htrackEq : ∀ (u v u' v' : Fin m), J.Adj u v → J.Adj u' v' → s(u, v) = s(u', v') →
      trackEdges (T u v) = trackEdges (T u' v'))
    (htrackUniq : ∀ (u v u' v' : Fin m), J.Adj u v → J.Adj u' v' → ∀ e ∈ trackEdges (T u v),
      e ∈ trackEdges (T u' v') → trackEdges (T u v) = trackEdges (T u' v'))
    (hBVend : ∀ (u v : Fin m), J.Adj u v → ∀ e ∈ trackEdges (T u v), ∀ c ∈ e,
      c ∈ branchVertices H → c = ι u ∨ c = ι v)
    (hendPair : ∀ (a b : W) (u' v' : Fin m), J.Adj u' v' → ∀ (e f : Sym2 W),
      e ∈ trackEdges (T u' v') → f ∈ trackEdges (T u' v') → a ∈ e → b ∈ f → a ∈ branchVertices H →
      b ∈ branchVertices H → a ≠ b → a = ι u' ∧ b = ι v' ∨ a = ι v' ∧ b = ι u')
    (hendTrack2 : ∀ (a b : W) (p₀ q₀ u' v' : Fin m), J.Adj p₀ q₀ → J.Adj u' v' → a = ι p₀ →
      b = ι q₀ → ∀ (e f : Sym2 W), e ∈ trackEdges (T u' v') → f ∈ trackEdges (T u' v') → a ∈ e →
      b ∈ f → trackEdges (T u' v') = trackEdges (T p₀ q₀))
    (hcrit : ∀ (x y : Sym2 W), (∀ c ∈ branchVertices H, ¬(c ∈ x ∧ c ∈ y)) → (∀ (u v : Fin m),
      J.Adj u v → ¬(x ∈ trackEdges (T u v) ∧ y ∈ trackEdges (T u v))) → ¬LocalForLineGraph H {x, y})
    (hA : ∀ c ∈ branchVertices H, ∃ e ∈ X, c ∉ e)
    (hB : ∀ (u v : Fin m), J.Adj u v → ∃ e ∈ X, e ∉ trackEdges (T u v)) (hXne : X.Nonempty)
    (hcaseA : ¬∃ x ∈ X, ∀ c ∈ x, c ∉ branchVertices H) :
    ∃ x₁ ∈ X, ∃ x₂ ∈ X, ¬LocalForLineGraph H {x₁, x₂} := by
  have := Fintype.ofFinite W
  have hbvend : ∀ x ∈ X, ∃ c ∈ x, c ∈ branchVertices H := by
    intro x hx
    by_contra hcon
    exact hcaseA ⟨x, hx, fun c hcx hcb => hcon ⟨c, hcx, hcb⟩⟩
  obtain ⟨x₁, hx₁X⟩ := hXne
  obtain ⟨b₁, hb₁x, hb₁bv⟩ := hbvend x₁ hx₁X
  obtain ⟨d, hx₁eq⟩ := Sym2.mem_iff_exists.mp hb₁x
  have hdx : d ∈ x₁ := by rw [hx₁eq]; exact Sym2.mem_mk_right b₁ d
  have hadj : H.Adj b₁ d := by
    have hh := hXE hx₁X
    rw [hx₁eq] at hh
    rwa [SimpleGraph.mem_edgeSet] at hh
  have hbd : b₁ ≠ d := hadj.ne
  obtain ⟨u, v, huv, hx₁T⟩ := hedgeTrack x₁ (hXE hx₁X)
  by_cases hd : d ∈ branchVertices H
  · exact exists_nonlocal_pair_of_both_branch_ends hbip hXE hι htrack hlen hrev hdisjint hnew
      hcover hedges hdeg hbv₂ htrackEq htrackUniq hendPair hendTrack2 hA hx₁X hx₁eq hb₁bv hd hadj
      huv hx₁T
  -- ### Case B-i: exactly one end of `x₁` is a branch-vertex
  · have hS1 : ∀ c ∈ x₁, c ∈ branchVertices H → c = b₁ := by
      intro c hc hcb
      rw [hx₁eq] at hc
      rcases Sym2.mem_iff.mp hc with h | h
      · exact h
      · exact absurd (h ▸ hcb) hd
    obtain ⟨p₀, q₀, hpq, hb₁p, hx₁Tp⟩ :
        ∃ p₀ q₀ : Fin m, J.Adj p₀ q₀ ∧ b₁ = ι p₀ ∧ x₁ ∈ trackEdges (T p₀ q₀) := by
      rcases hBVend u v huv x₁ hx₁T b₁ hb₁x hb₁bv with h | h
      · exact ⟨u, v, huv, h, hx₁T⟩
      · refine ⟨v, u, huv.symm, h, ?_⟩
        rw [htrackEq v u u v huv.symm huv Sym2.eq_swap]
        exact hx₁T
    obtain ⟨x₂, hx₂X, hx₂b₁⟩ := hA b₁ hb₁bv
    by_cases hx₂T : x₂ ∈ trackEdges (T p₀ q₀)
    swap
    · refine ⟨x₁, hx₁X, x₂, hx₂X, hcrit x₁ x₂ ?_ ?_⟩
      · rintro c hc ⟨hc1, hc2⟩
        exact hx₂b₁ (hS1 c hc1 hc ▸ hc2)
      · rintro u' v' hu'v' ⟨h1, h2⟩
        exact hx₂T (htrackUniq u' v' p₀ q₀ hu'v' hpq x₁ h1 hx₁Tp ▸ h2)
    -- `x₂` lies on the same branch, so its branch-vertex end is the far end `ι q₀`
    have hS2 : ∀ c ∈ x₂, c ∈ branchVertices H → c = ι q₀ := by
      intro c hc hcb
      rcases hBVend p₀ q₀ hpq x₂ hx₂T c hc hcb with h | h
      · exact absurd (show b₁ ∈ x₂ by rw [hb₁p, ← h]; exact hc) hx₂b₁
      · exact h
    obtain ⟨x₃, hx₃X, hx₃T⟩ := hB p₀ q₀ hpq
    by_cases hloc13 : LocalForLineGraph H ({x₁, x₃} : Set (Sym2 W))
    swap
    · exact ⟨x₁, hx₁X, x₃, hx₃X, hloc13⟩
    by_cases hloc23 : LocalForLineGraph H ({x₂, x₃} : Set (Sym2 W))
    swap
    · exact ⟨x₂, hx₂X, x₃, hx₃X, hloc23⟩
    exfalso
    have hb₁x₃ : b₁ ∈ x₃ := by
      rcases hloc13 with ⟨c, hcbv, hsub⟩ | ⟨qq, hqq, hsub⟩
      · have h1 : c ∈ x₁ := (hsub (Set.mem_insert _ _)).2
        have h2 : c ∈ x₃ := (hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))).2
        exact hS1 c h1 hcbv ▸ h2
      · exfalso
        have h1 : x₁ ∈ trackEdges qq := hsub (Set.mem_insert _ _)
        have h2 : x₃ ∈ trackEdges qq := hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have hq2 : 2 ≤ qq.length := by obtain ⟨k, hk, -⟩ := h1; omega
        obtain ⟨a', b', hab', heq⟩ := exists_trackEdges_eq_of_isBranch
          hι htrack hlen hrev hdisjint hnew hcover hedges hdeg hqq hq2
        rw [heq] at h1 h2
        exact hx₃T (htrackUniq a' b' p₀ q₀ hab' hpq x₁ h1 hx₁Tp ▸ h2)
    have hq₀x₃ : ι q₀ ∈ x₃ := by
      rcases hloc23 with ⟨c, hcbv, hsub⟩ | ⟨qq, hqq, hsub⟩
      · have h1 : c ∈ x₂ := (hsub (Set.mem_insert _ _)).2
        have h2 : c ∈ x₃ := (hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))).2
        exact hS2 c h1 hcbv ▸ h2
      · exfalso
        have h1 : x₂ ∈ trackEdges qq := hsub (Set.mem_insert _ _)
        have h2 : x₃ ∈ trackEdges qq := hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have hq2 : 2 ≤ qq.length := by obtain ⟨k, hk, -⟩ := h1; omega
        obtain ⟨a', b', hab', heq⟩ := exists_trackEdges_eq_of_isBranch
          hι htrack hlen hrev hdisjint hnew hcover hedges hdeg hqq hq2
        rw [heq] at h1 h2
        exact hx₃T (htrackUniq a' b' p₀ q₀ hab' hpq x₂ h1 hx₂T ▸ h2)
    -- then `x₃` joins the two ends of the branch, so it lies on that branch
    obtain ⟨a'', b'', hab'', hx₃T'⟩ := hedgeTrack x₃ (hXE hx₃X)
    have hEq := hendTrack2 b₁ (ι q₀) p₀ q₀ a'' b'' hpq hab'' hb₁p rfl x₃ x₃
      hx₃T' hx₃T' hb₁x₃ hq₀x₃
    exact hx₃T (hEq ▸ hx₃T')

/-- A pair of edges sharing no branch-vertex endpoint and lying on no common subdividing track is
not local. -/
private theorem not_local_pair_of_disjoint_ends_and_tracks {W : Type*} [Finite W]
    {H : SimpleGraph W} {m : ℕ} {J : SimpleGraph (Fin m)} {ι : Fin m → W}
    {T : Fin m → Fin m → List W} (hι : Function.Injective ι)
    (htrack : ∀ (u v : Fin m), J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v))
    (hlen : ∀ (u v : Fin m), J.Adj u v → 1 ≤ trackLength (T u v))
    (hrev : ∀ (u v : Fin m), J.Adj u v → T v u = (T u v).reverse)
    (hdisjint : ∀ (u v u' v' : Fin m), J.Adj u v → J.Adj u' v' → s(u, v) ≠ s(u', v') →
      ∀ w ∈ trackInterior (T u v), w ∉ T u' v')
    (hnew : ∀ (u v : Fin m), J.Adj u v → ∀ w ∈ trackInterior (T u v), w ∉ Set.range ι)
    (hcover : ∀ (w : W), (∃ u, w = ι u) ∨ ∃ u v, J.Adj u v ∧ w ∈ trackInterior (T u v))
    (hedges : H.edgeSet = ⋃ u, ⋃ v, ⋃ (_ : J.Adj u v), trackEdges (T u v))
    (hdeg : ∀ (u : Fin m), 3 ≤ (J.neighborSet u).ncard)
    {x y : Sym2 W} (h1 : ∀ c ∈ branchVertices H, ¬ (c ∈ x ∧ c ∈ y))
    (h2 : ∀ u v : Fin m, J.Adj u v → ¬ (x ∈ trackEdges (T u v) ∧ y ∈ trackEdges (T u v))) :
    ¬ LocalForLineGraph H ({x, y} : Set (Sym2 W)) := by
  have := Fintype.ofFinite W
  intro hloc
  rcases hloc with ⟨c, hc, hsub⟩ | ⟨q, hq, hsub⟩
  · exact h1 c hc ⟨(hsub (Set.mem_insert _ _)).2,
      (hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))).2⟩
  · have hx : x ∈ trackEdges q := hsub (Set.mem_insert _ _)
    have hy : y ∈ trackEdges q := hsub (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hq2 : 2 ≤ q.length := by obtain ⟨i, hi, -⟩ := hx; omega
    obtain ⟨u, v, huv, heq⟩ := exists_trackEdges_eq_of_isBranch
      hι htrack hlen hrev hdisjint hnew hcover hedges hdeg hq hq2
    rw [heq] at hx hy
    exact h2 u v huv ⟨hx, hy⟩

/-- Let `H` be bipartite and cyclically 3-connected. If a set `X` of edges of `H` is not local, then
there are two edges `x₁, x₂` in `X` such that `{x₁, x₂}` is not local. -/
theorem exists_pair_not_local_of_not_local {W : Type*} [Finite W]
    (H : SimpleGraph W) (hc3 : CyclicallyThreeConnected H) (hbip : H.IsBipartite)
    (X : Set (Sym2 W)) (hXE : X ⊆ H.edgeSet)
    (hnotlocal : ¬ LocalForLineGraph H X) :
    ∃ x₁ ∈ X, ∃ x₂ ∈ X, ¬ LocalForLineGraph H {x₁, x₂} := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨m, J, hJ, ι, T, hι, htrack, hlen, hrev, hdisjint, hnew, hcover, hedges⟩ := hc3
  -- ## Basic dictionary between `H` and its subdivision data
  have hdeg : ∀ u : Fin m, 3 ≤ (J.neighborSet u).ncard := fun u =>
    three_le_degree_of_three_connected J hJ u
  have hbv₁ : Set.range ι ⊆ branchVertices H :=
    range_subset_branchVertices hι htrack hlen hdisjint hnew hdeg
  have hbv₂ : branchVertices H ⊆ Set.range ι :=
    branchVertices_subset_range htrack hrev hdisjint hcover hedges
  -- every subdividing track is a branch
  have hTint : ∀ u v : Fin m, J.Adj u v → ∀ w ∈ trackInterior (T u v),
      w ∉ branchVertices H := fun u v huv w hw hb => hnew u v huv w hw (hbv₂ hb)
  have hTbranch : ∀ u v : Fin m, J.Adj u v → IsBranch H (T u v) := by
    intro u v huv
    exact isBranch_of_ends_branch (htrack u v huv)
      (fun h => huv.ne (hι h)) (hTint u v huv) (hbv₁ ⟨u, rfl⟩) (hbv₁ ⟨v, rfl⟩)
  -- every edge lies on a subdividing track
  have hedgeTrack : ∀ e ∈ H.edgeSet, ∃ u v : Fin m, J.Adj u v ∧ e ∈ trackEdges (T u v) := by
    intro e he
    rw [hedges] at he
    simp only [Set.mem_iUnion] at he
    obtain ⟨u, v, huv, h⟩ := he
    exact ⟨u, v, huv, h⟩
  -- tracks attached to the same edge of `J` have the same edge set
  have htrackEq : ∀ u v u' v' : Fin m, J.Adj u v → J.Adj u' v' → s(u, v) = s(u', v') →
      trackEdges (T u v) = trackEdges (T u' v') := by
    intro u v u' v' _ hu'v' hs
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, hrev u' v' hu'v']
      exact trackEdges_reverse _
  -- ... and a common edge forces that
  have htrackUniq : ∀ u v u' v' : Fin m, J.Adj u v → J.Adj u' v' → ∀ e : Sym2 W,
      e ∈ trackEdges (T u v) → e ∈ trackEdges (T u' v') →
      trackEdges (T u v) = trackEdges (T u' v') := by
    intro u v u' v' huv hu'v' e he he'
    exact htrackEq u v u' v' huv hu'v'
      (trackEdges_disjoint hι htrack hlen hdisjint u v u' v' huv hu'v' e he he')
  -- a branch-vertex lying on an edge of a track is an end of that track
  have hBVend : ∀ u v : Fin m, J.Adj u v → ∀ e ∈ trackEdges (T u v), ∀ c ∈ e,
      c ∈ branchVertices H → c = ι u ∨ c = ι v := by
    intro u v huv e he c hce hcb
    obtain ⟨_, rfl⟩ := Sym2.mem_iff_exists.mp hce
    exact mem_ends_of_mem (htrack u v huv).head?_eq (htrack u v huv).getLast?_eq
      (mem_of_mem_trackEdges he).1 fun hh => hnew u v huv c hh (hbv₂ hcb)
  -- two distinct branch-vertices on a single track are its two ends
  have hendPair : ∀ (a b : W) (u' v' : Fin m), J.Adj u' v' → ∀ e f : Sym2 W,
      e ∈ trackEdges (T u' v') → f ∈ trackEdges (T u' v') → a ∈ e → b ∈ f →
      a ∈ branchVertices H → b ∈ branchVertices H → a ≠ b →
      (a = ι u' ∧ b = ι v') ∨ (a = ι v' ∧ b = ι u') := by
    intro a b u' v' h e f he hf hae hbf hab' hbb' hne
    rcases hBVend u' v' h e he a hae hab' with h1 | h1 <;>
      rcases hBVend u' v' h f hf b hbf hbb' with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hne
  -- the track carrying two prescribed branch-vertices is determined
  have hendTrack2 : ∀ (a b : W) (p₀ q₀ u' v' : Fin m), J.Adj p₀ q₀ → J.Adj u' v' →
      a = ι p₀ → b = ι q₀ → ∀ e f : Sym2 W,
      e ∈ trackEdges (T u' v') → f ∈ trackEdges (T u' v') → a ∈ e → b ∈ f →
      trackEdges (T u' v') = trackEdges (T p₀ q₀) := by
    intro a b p₀ q₀ u' v' hpq huv hap hbq e f he hf hae hbf
    have hne : a ≠ b := by rw [hap, hbq]; exact fun h => hpq.ne (hι h)
    rcases hendPair a b u' v' huv e f he hf hae hbf (hap ▸ hbv₁ ⟨p₀, rfl⟩)
        (hbq ▸ hbv₁ ⟨q₀, rfl⟩) hne with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · refine htrackEq u' v' p₀ q₀ huv hpq ?_
      rw [hι (hap.symm.trans e1), hι (hbq.symm.trans e2)]
    · refine htrackEq u' v' p₀ q₀ huv hpq ?_
      rw [hι (hap.symm.trans e1), hι (hbq.symm.trans e2)]
      exact Sym2.eq_swap
  have hcrit : ∀ x y : Sym2 W,
      (∀ c ∈ branchVertices H, ¬ (c ∈ x ∧ c ∈ y)) →
      (∀ u v : Fin m, J.Adj u v →
        ¬ (x ∈ trackEdges (T u v) ∧ y ∈ trackEdges (T u v))) →
      ¬ LocalForLineGraph H ({x, y} : Set (Sym2 W)) := fun _ _ h1 h2 =>
    not_local_pair_of_disjoint_ends_and_tracks hι htrack hlen hrev hdisjint hnew hcover hedges
      hdeg h1 h2
  have hA : ∀ c ∈ branchVertices H, ∃ e ∈ X, c ∉ e := fun c hc =>
    by_contra fun hcon => hnotlocal (Or.inl ⟨c, hc, fun e he =>
      ⟨hXE he, by_contra fun hce => hcon ⟨e, he, hce⟩⟩⟩)
  have hB : ∀ u v : Fin m, J.Adj u v → ∃ e ∈ X, e ∉ trackEdges (T u v) := fun u v huv =>
    by_contra fun hcon => hnotlocal (Or.inr ⟨T u v, hTbranch u v huv, fun e he =>
      by_contra fun hce => hcon ⟨e, he, hce⟩⟩)
  have hXne : X.Nonempty := by
    rcases Set.eq_empty_or_nonempty X with rfl | h
    · exfalso
      have h4 : 3 < m := by have := hJ.1; simpa using this
      exact hnotlocal (Or.inl ⟨ι ⟨0, by omega⟩, hbv₁ ⟨_, rfl⟩, by simp⟩)
    · exact h
  by_cases hcaseA : ∃ x ∈ X, ∀ c ∈ x, c ∉ branchVertices H
  · obtain ⟨x₁, hx₁X, hx₁nb⟩ := hcaseA
    obtain ⟨u, v, huv, hx₁T⟩ := hedgeTrack x₁ (hXE hx₁X)
    obtain ⟨x₂, hx₂X, hx₂T⟩ := hB u v huv
    exact ⟨x₁, hx₁X, x₂, hx₂X, hcrit x₁ x₂ (fun c hc ⟨hc1, _⟩ => hx₁nb c hc1 hc)
      (fun u' v' hu'v' ⟨h1, h2⟩ => hx₂T (htrackUniq u' v' u v hu'v' huv x₁ h1 hx₁T ▸ h2))⟩
  · exact exists_nonlocal_pair_of_branchVertex_ends hbip hXE hι htrack hlen hrev hdisjint hnew
      hcover hedges hdeg hbv₂ hedgeTrack htrackEq htrackUniq hBVend hendPair hendTrack2 hcrit hA hB
      hXne hcaseA

end PaperLib.PerfectGraph
