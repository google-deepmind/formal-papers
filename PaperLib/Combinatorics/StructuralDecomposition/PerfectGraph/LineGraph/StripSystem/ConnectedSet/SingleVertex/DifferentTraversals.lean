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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Generalized.TwoHubs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.SingleVertex.CrossRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.SingleVertex.K4Neighbourhoods
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.DisjointTraversals
import Mathlib.Tactic.TypeStar

/-!
# Different traversals when the set is a single vertex

This file proves the last step of the attachment theorem for strip systems in the case where `F` is
a single vertex `f₁`. Suppose two choices of rungs `R` and `R'` have traversals on different edges.
By the file on `K₄` neighbourhoods, `J` is `K₄` on vertices `h, i, j, k`, where `hi` is the
traversal of `R` and `jk` is the traversal of `R'`. By the file on cross rungs, every rung on an
edge with exactly one end in `{h, i}` has its end in `{h, i}` as its only vertex adjacent to `f₁`.
Applied to the rungs of `R'`, this says that `R'` satisfies the first two conditions of a traversal
at `hi`. But `jk` is a traversal of `R'` with no end in `{h, i}`, which the file on disjoint
traversals excludes.

## Main results

* `false_of_hasDifferentTraversals_of_ends_eq`: different traversals give a contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Four distinct vertices of a 3-connected graph, each adjacent exactly to the other three, cover
the graph and make it isomorphic to `K₄`. -/
private theorem k4_of_four_neighbourhoods {U : Type*} [Finite U] {J : SimpleGraph U}
    (hJ : IsKConnected J 3) {h i j k : U} (hnd : [h, i, j, k].Nodup)
    (hNh : ∀ w : U, J.Adj h w ↔ (w = i ∨ w = j ∨ w = k))
    (hNi : ∀ w : U, J.Adj i w ↔ (w = h ∨ w = j ∨ w = k))
    (hNj : ∀ w : U, J.Adj j w ↔ (w = h ∨ w = i ∨ w = k))
    (hNk : ∀ w : U, J.Adj k w ↔ (w = h ∨ w = i ∨ w = j)) :
    (∀ c : U, c = h ∨ c = i ∨ c = j ∨ c = k) ∧
      (∀ u v : U, u ≠ v → J.Adj u v) ∧
      Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) := by
  have hd : h ≠ i ∧ h ≠ j ∧ h ≠ k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      and_true, not_or] at hnd
    tauto
  obtain ⟨-, ehj, ehk, -, -, -⟩ := hd
  have hhi : J.Adj h i := (hNh i).mpr (Or.inl rfl)
  have hcover : ∀ c : U, c = h ∨ c = i ∨ c = j ∨ c = k :=
    cover_of_hub_neighbourhoods hJ ehj ehk (fun w hw => (hNh w).mp hw) (fun w hw => (hNi w).mp hw)
  have hall : ∀ u v : U, u ≠ v → J.Adj u v := by
    intro u v huv
    rcases hcover u with rfl | rfl | rfl | rfl <;> rcases hcover v with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl huv
      | exact (hNh _).mpr (by tauto)
      | exact (hNi _).mpr (by tauto)
      | exact (hNj _).mpr (by tauto)
      | exact (hNk _).mpr (by tauto)
  have hK4 : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) := by
    refine k4_of_two_hubs J hJ h i fun w hwh hwi x hx y hy => ?_
    have hxv : x = j ∨ x = k := by
      rcases hcover x with hc | hc | hc | hc
      · exact absurd hc hx.2.1
      · exact absurd hc hx.2.2
      · exact Or.inl hc
      · exact Or.inr hc
    have hyv : y = j ∨ y = k := by
      rcases hcover y with hc | hc | hc | hc
      · exact absurd hc hy.2.1
      · exact absurd hc hy.2.2
      · exact Or.inl hc
      · exact Or.inr hc
    rcases hcover w with hc | hc | hc | hc
    · exact absurd hc hwh
    · exact absurd hc hwi
    · subst hc
      rcases hxv with hx1 | hx1
      · exact absurd (hx1 ▸ hx.1) (SimpleGraph.irrefl J)
      · rcases hyv with hy1 | hy1
        · exact absurd (hy1 ▸ hy.1) (SimpleGraph.irrefl J)
        · rw [hx1, hy1]
    · subst hc
      rcases hxv with hx1 | hx1
      · rcases hyv with hy1 | hy1
        · rw [hx1, hy1]
        · exact absurd (hy1 ▸ hy.1) (SimpleGraph.irrefl J)
      · exact absurd (hx1 ▸ hx.1) (SimpleGraph.irrefl J)
  exact ⟨hcover, hall, hK4⟩

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. If `J` is
isomorphic to `K₄`, suppose the system is nondegenerate and no appearance of `J` in `G` is
overshadowed. Let `F` be a set outside the system such that every connected subset of `F` whose
attachments are not local equals `F`. Suppose also that for every choice of rungs forming a line
graph `L(H)`, the neighbours of no vertex of `F` saturate `L(H)`, and `L(H)` is nondegenerate if `J`
is isomorphic to `K₄`. Suppose `F` is the vertex set of a path from `f₁` to `fn` with `f₁ = fn`,
every broad choice of rungs has a traversal, and every choice of rungs is broad. If two choices of
rungs have different traversals, then we get a contradiction. -/
theorem false_of_hasDifferentTraversals_of_ends_eq {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (hK₄ : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) →
      NondegenerateStripSystem G J S N ∧
      ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
          (phi : H.lineGraph ≃g G.induce K'),
        IsAppearance G J H K' ∧ IsOvershadowedAppearance G H K' phi)
    (F : Set V) (hFcompl : F ⊆ (stripSystemVertices J S)ᶜ)
    (hallNotSat : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (Rc : U → U → List V) (K : Set V)
        (phi : H.lineGraph ≃g G.induce K),
        K = ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ Rc u v} →
        FormsLineGraph G J S N Rc H →
        (∀ y ∈ F, ¬ SaturatesLineGraph H
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
              (↑(phi ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
        (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H))
    (P : List V) (f₁ fn : V) (hP : IsPathFrom G P f₁ fn) (hPF : F = {x : V | x ∈ P})
    (hfeq : f₁ = fn)
    (hbroadUnique : ∀ Rc : U → U → List V,
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) Rc →
      ∃ p q : U, IsTraversal G J N F f₁ fn Rc p q)
    (hallBroad : ∀ Rc : U → U → List V, RungChoice G J S N Rc →
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) Rc)
    (hdiffTrav : HasDifferentTraversals G J S N F f₁ fn) :
    False := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  subst hfeq
  have hf₁F : f₁ ∈ F := by rw [hPF]; exact List.mem_of_mem_head? hP.head?_eq
  have hf₁out : f₁ ∉ stripSystemVertices J S := hFcompl hf₁F
  obtain ⟨R, R', h, i, j, k, hR, hR', htrav, htrav', hdiff⟩ := hdiffTrav
  obtain ⟨hnd, hNh, hNi, hNj, hNk⟩ :=
    k4_neighbourhoods G hG J hJ S N hSN F f₁ f₁ hf₁F hf₁F hallNotSat hbroadUnique hallBroad
      hR hR' htrav htrav' hdiff
  obtain ⟨hcover, hall, hK4⟩ := k4_of_four_neighbourhoods hJ hnd hNh hNi hNj hNk
  have hhi : J.Adj h i := (hNh i).mpr (Or.inl rfl)
  -- the four cross edges: every rung meets `f₁` only at its end on `hi`
  have hcross : ∀ u v : U, (u = h ∨ u = i) → (v = j ∨ v = k) →
      ∃ r : V, r ∈ R' u v ∧ r ∈ N u ∧
        UniqueEdgeBetween G {x : V | x ∈ R' u v} F r f₁ := by
    have hperm : ∀ u v w x : U, [u, v, w, x].Nodup →
        (∀ c : U, c = u ∨ c = v ∨ c = w ∨ c = x) →
        IsTraversal G J N F f₁ f₁ R u v →
        ∃ r : V, r ∈ R' u w ∧ r ∈ N u ∧
          UniqueEdgeBetween G {y : V | y ∈ R' u w} F r f₁ := by
      intro u v w x hnd' hcover' htrav''
      have huw : J.Adj u w := by
        refine hall u w ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          and_true, not_or] at hnd'
        tauto
      exact cross_rung_end G hG J hJ S N hSN hK4 F f₁ hf₁F hf₁out hallNotSat hbroadUnique hallBroad
        u v w x hnd' hcover' (fun p q hpq _ _ => hall p q hpq)
        R hR htrav'' (R' u w) (hR'.1 u w huw)
    have hswapt : IsTraversal G J N F f₁ f₁ R i h := isTraversal_swap_of_eq htrav
    intro u v hu hv
    rcases hu with rfl | rfl
    · rcases hv with rfl | rfl
      · exact hperm u i v k hnd hcover htrav
      · refine hperm u i v j ?_ (fun c => by rcases hcover c with h | h | h | h <;> tauto) htrav
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          and_true, not_or] at hnd ⊢
        tauto
    · rcases hv with rfl | rfl
      · refine hperm u h v k ?_ (fun c => by rcases hcover c with h | h | h | h <;> tauto) hswapt
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          and_true, not_or] at hnd ⊢
        tauto
      · refine hperm u h v j ?_ (fun c => by rcases hcover c with h | h | h | h <;> tauto) hswapt
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          and_true, not_or] at hnd ⊢
        tauto
  have hb1 : ∀ w : U, w ≠ i → J.Adj h w →
      ∃ r : V, r ∈ R' h w ∧ r ∈ N h ∧ UniqueEdgeBetween G {x : V | x ∈ R' h w} F r f₁ := by
    intro w hw hhw
    rcases hcover w with hc | hc | hc | hc
    · exact absurd (hc ▸ hhw) (SimpleGraph.irrefl J)
    · exact absurd hc hw
    · exact hcross h w (Or.inl rfl) (Or.inl hc)
    · exact hcross h w (Or.inl rfl) (Or.inr hc)
  have hb2 : ∀ w : U, w ≠ h → J.Adj i w →
      ∃ r : V, r ∈ R' i w ∧ r ∈ N i ∧ UniqueEdgeBetween G {x : V | x ∈ R' i w} F r f₁ := by
    intro w hw hiw
    rcases hcover w with hc | hc | hc | hc
    · exact absurd hc hw
    · exact absurd (hc ▸ hiw) (SimpleGraph.irrefl J)
    · exact hcross i w (Or.inr rfl) (Or.inl hc)
    · exact hcross i w (Or.inr rfl) (Or.inr hc)
  exact false_of_disjoint_traversals G hG J hJ S N hSN F f₁ f₁
    hallNotSat R' hR' h i j k hnd hb1 hb2 htrav'

end PaperLib.PerfectGraph
