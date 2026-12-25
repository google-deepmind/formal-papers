/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.CrossAdjacency
import Mathlib.Tactic.TypeStar

/-!
# Adding a set to one strip of a strip system

This file shows how to add a set `F` of vertices outside a `J`-strip system to one strip `S u v` of
the system. A part `A u` of `F` is added to `N u`, and a part `A v` of `F` is added to `N v`.
Suppose that a vertex `f` of `F` and a vertex `y` in the strip of another edge are adjacent exactly
when `f` lies in `A w` and `y` lies in `N w` for some end `w` of `uv`. Suppose also that every
vertex of `F` lies on a path in the new strip that meets the new sets at `u` and `v` only in its
ends. Then the new pair satisfies the axioms of a strip system. The old rungs are rungs of the new
system. If `F` is not empty, then the new system has a larger vertex set, so the old one was not
maximal.

## Main results

* `IsJStripSystem.largerStrip`: the enlarged system is a strip system
* `IsJStripSystem.false_of_enlarge_strip`: the enlarged system contradicts maximality

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V}
  {N : U → Set V}

/-- The strips after adding `F` to the strip of `uv`. -/
@[expose] def largerStrip (S : U → U → Set V) (u v : U) (F : Set V) (a b : U) : Set V :=
  S a b ∪ {x : V | x ∈ F ∧ s(a, b) = s(u, v)}

/-- Let `F` be a set outside the strip system, and for each vertex `w` of `J` let `A w` be a subset
of `F`. A rung of the strip system is still a rung when `F` is added to a strip and `A w` to `N w`
for every `w`. -/
theorem isUVRung_largerStrip {u v : U} {F : Set V} (hF : F ⊆ (stripSystemVertices J S)ᶜ)
    {A : U → Set V} (hA : ∀ w, A w ⊆ F) {a b : U} {R : List V} (hR : IsUVRung G J S N a b R) :
    IsUVRung G J (largerStrip S u v F) (fun w => N w ∪ A w) a b R := by
  obtain ⟨hab, hRS, s, t, hR, hs, ht⟩ := hR
  have hN : ∀ {w x}, x ∈ R → (x ∈ N w ∪ A w ↔ x ∈ N w) := fun hx =>
    ⟨fun h => h.elim id fun h' => absurd (strip_subset_vertices hab (hRS _ hx)) (hF (hA _ h')),
      Or.inl⟩
  exact ⟨hab, fun x hx => Or.inl (hRS x hx), s, t, hR, fun x hx => (hN hx).trans (hs x hx),
    fun x hx => (hN hx).trans (ht x hx)⟩

/-- Let `(S, N)` be a `J`-strip system, let `uv` be an edge of `J`, and let `F` be a set outside the
system. For `w = u, v` let `A w` be a subset of `F`, and let `A w` be empty for every other vertex
`w` of `J`. Suppose that for every edge `ab ≠ uv` of `J`, a vertex `f` of `F` is adjacent to a
vertex `y` of `S a b` exactly when `f ∈ A w` and `y ∈ N w` for some `w`. Suppose also that every
vertex of `F` lies on a path from some `s` to some `t` in `S u v ∪ F`, such that `s` is its only
vertex in `N u ∪ A u` and `t` is its only vertex in `N v ∪ A v`. Then adding `F` to `S u v` and `A
w` to each `N w` gives a `J`-strip system. -/
protected theorem IsJStripSystem.largerStrip (hSN : IsJStripSystem G J S N) {u v : U}
    (huv : J.Adj u v) {F : Set V} (hF : F ⊆ (stripSystemVertices J S)ᶜ) {A : U → Set V}
    (hA : ∀ w : U, ∀ f ∈ A w, f ∈ F ∧ (w = u ∨ w = v))
    (hadj : ∀ f ∈ F, ∀ a b : U, J.Adj a b → s(a, b) ≠ s(u, v) → ∀ y ∈ S a b,
      (G.Adj f y ↔ ∃ w : U, f ∈ A w ∧ y ∈ N w))
    (hrung : ∀ f ∈ F, ∃ (R : List V) (s t : V), IsPathFrom G R s t ∧ (∀ x ∈ R, x ∈ S u v ∪ F) ∧
      (∀ x ∈ R, (x ∈ N u ∪ A u ↔ x = s)) ∧ (∀ x ∈ R, (x ∈ N v ∪ A v ↔ x = t)) ∧ f ∈ R) :
    IsJStripSystem G J (largerStrip S u v F) fun w => N w ∪ A w := by
  have hFS : ∀ {a b : U} {x : V}, J.Adj a b → x ∈ F → x ∉ S a b := fun hab hx hxS =>
    hF hx (strip_subset_vertices hab hxS)
  -- on the old strips the new sets `N w ∪ A w` agree with `N w`, and on `F` with `A w`
  have hN : ∀ {a b w : U} {x : V}, J.Adj a b → x ∈ S a b → (x ∈ N w ∪ A w ↔ x ∈ N w) :=
    fun hab hx => ⟨fun h => h.elim id fun h' => absurd hx (hFS hab (hA _ _ h').1), Or.inl⟩
  have hNF : ∀ {w : U} {x : V}, x ∈ F → (x ∈ N w ∪ A w ↔ x ∈ A w) := fun hx =>
    or_iff_right fun h => hF hx (hSN.N_subset_vertices _ h)
  have hold : ∀ (a b : U) (R : List V), IsUVRung G J S N a b R →
      IsUVRung G J (largerStrip S u v F) (fun w => N w ∪ A w) a b R := fun a b R =>
    isUVRung_largerStrip hF fun w f hf => (hA w f hf).1
  -- the edges between `F` and a strip
  have hone : ∀ {a b : U} {x y : V}, J.Adj a b → s(u, v) ≠ s(a, b) → x ∈ F → y ∈ S a b →
      (G.Adj x y ↔ ∃ w, x ∈ N w ∪ A w ∧ y ∈ N w ∪ A w) := fun hab hne hx hy => by
    simp only [hNF hx, hN hab hy, hadj _ hx _ _ hab hne.symm _ hy]
  obtain ⟨R, hR, hpar⟩ := hSN.exists_special_rungs
  refine isJStripSystem_of_adj_iff (fun a b hab => ?_) ?_ (fun w x hx => ?_) ?_ ?_
    ⟨R, fun a b hab => hold a b _ (hR a b hab), hpar⟩
  · unfold largerStrip
    rw [hSN.symm a b hab, (Sym2.eq_swap : s(a, b) = s(b, a))]
  · rintro a b c d hab hcd x (hx | ⟨hx, he⟩) (hx' | ⟨hx', he'⟩)
    exacts [hSN.edge_eq_of_mem_strips hab hcd hx hx', absurd hx (hFS hab hx'),
      absurd hx' (hFS hcd hx), he.trans he'.symm]
  · rcases hx with hx | hx
    · obtain ⟨c, hwc, -, hxc⟩ := hSN.mem_Nuv_of_mem_N hx
      exact ⟨c, hwc, Or.inl hxc⟩
    · obtain ⟨hxF, rfl | rfl⟩ := hA w x hx
      exacts [⟨v, huv, Or.inr ⟨hxF, rfl⟩⟩, ⟨u, huv.symm, Or.inr ⟨hxF, Sym2.eq_swap⟩⟩]
  · rintro a b hab x (hx | ⟨hx, he⟩)
    · obtain ⟨R, hR, hxR⟩ := hSN.exists_rung a b hab x hx
      exact ⟨R, hold a b R hR, hxR⟩
    · obtain ⟨R, s, t, hR, hRS, hs, ht, hxR⟩ := hrung x hx
      have hr : IsUVRung G J (largerStrip S u v F) (fun w => N w ∪ A w) u v R :=
        ⟨huv, fun y hy => (hRS y hy).imp id fun h => ⟨h, rfl⟩, s, t, hR, hs, ht⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨R, hr, hxR⟩
      · refine ⟨R.reverse, ⟨hab, fun y hy => ?_, t, s, hR.reverse,
          fun y hy => ht y (List.mem_reverse.mp hy), fun y hy => hs y (List.mem_reverse.mp hy)⟩,
          List.mem_reverse.mpr hxR⟩
        exact (hRS y (List.mem_reverse.mp hy)).imp (fun h => (hSN.symm _ _ huv).subset h)
          fun h => ⟨h, Sym2.eq_swap⟩
  · rintro a b c d hab hcd hne x (hx | ⟨hx, he⟩) y (hy | ⟨hy, he'⟩)
    · simp only [hN hab hx, hN hcd hy]
      exact hSN.adj_iff_exists_mem_N_of_ne_edges hab hcd hne hx hy
    · simpa only [G.adj_comm x y, and_comm] using hone hab (he' ▸ hne.symm) hy hx
    · exact hone hcd (he ▸ hne) hx hy
    · exact absurd (he.trans he'.symm) hne

/-- Let `(S, N)` be a maximal `J`-strip system, let `F` be a nonempty set outside the system, and
let the sets `A w` satisfy the hypotheses of `IsJStripSystem.largerStrip`. Then we get a
contradiction, since adding `F` to `S u v` and `A w` to each `N w` gives a larger strip system. -/
theorem IsJStripSystem.false_of_enlarge_strip (hSN : IsJStripSystem G J S N)
    (hmax : MaximalStripSystem G J S N) {u v : U} (huv : J.Adj u v) {F : Set V} (hFne : F.Nonempty)
    (hF : F ⊆ (stripSystemVertices J S)ᶜ) {A : U → Set V}
    (hA : ∀ w : U, ∀ f ∈ A w, f ∈ F ∧ (w = u ∨ w = v))
    (hadj : ∀ f ∈ F, ∀ a b : U, J.Adj a b → s(a, b) ≠ s(u, v) → ∀ y ∈ S a b,
      (G.Adj f y ↔ ∃ w : U, f ∈ A w ∧ y ∈ N w))
    (hrung : ∀ f ∈ F, ∃ (R : List V) (s t : V), IsPathFrom G R s t ∧ (∀ x ∈ R, x ∈ S u v ∪ F) ∧
      (∀ x ∈ R, (x ∈ N u ∪ A u ↔ x = s)) ∧ (∀ x ∈ R, (x ∈ N v ∪ A v ↔ x = t)) ∧ f ∈ R) :
    False := by
  obtain ⟨f, hf⟩ := hFne
  have heq := hmax _ _ (hSN.largerStrip huv hF hA hadj hrung)
    ⟨fun x hx => by
        obtain ⟨a, b, hab, hxS⟩ := mem_stripSystemVertices_iff.mp hx
        exact mem_stripSystemVertices_iff.mpr ⟨a, b, hab, Or.inl hxS⟩,
      fun a b hab => Set.Subset.antisymm
        (fun x hx => hx.1.elim id fun h => absurd hx.2 (hF h.1))
        fun x hx => ⟨Or.inl hx, strip_subset_vertices hab hx⟩,
      fun w => Set.subset_union_left⟩
  exact hF hf (heq.superset (mem_stripSystemVertices_iff.mpr ⟨u, v, huv, Or.inr ⟨hf, rfl⟩⟩))

end PaperLib.PerfectGraph
