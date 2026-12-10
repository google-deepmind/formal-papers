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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.DisjointTraversals
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.ReplaceOneRung
import Mathlib.Tactic.TypeStar

/-!
# Optimal choices with different traversals

This file proves the last step of the attachment theorem for strip systems. Recall that a choice of
rungs is optimal if its rung meets the attachments `X` of `F` on every edge whose strip meets `X`.
Any choice can be made optimal without changing its traversal, by replacing rungs that miss `X` with
rungs that meet it. For an optimal choice with traversal `hi`, the edges whose strips meet `X` are
the edges with exactly one end in `{h, i}`, and perhaps `hi` itself. So two optimal choices with
different traversals `hi` and `jk` force `J` to be `K₄`, with `jk` disjoint from `hi`. Then the
rungs of `hk` and `ik` have length zero, every `hj`-rung has even length since `G` is Berge, and the
cycle through `f₁`, a rung of `hj` and the end of a rung at `j` is an odd hole.

## Main results

* `false_of_hasDifferentTraversals`: different traversals give a contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*}

/-! ## `K` contains every edge with exactly one end on the traversal -/

/-- The third condition of a traversal makes the chosen rung of an edge disjoint from `hi`
anticomplete to `F`, and optimality says that this rung meets `X` as soon as the strip does. -/
private theorem optimal_traversal_meets {G : SimpleGraph V} {J : SimpleGraph U}
    {S : U → U → Set V} {N : U → Set V}
    {R : U → U → List V} {F : Set V} {f₁ fn : V} {h i : U}
    (hopt : OptimalChoice G J S N (attachments G F (stripSystemVertices J S)) R)
    (htrav : IsTraversal G J N F f₁ fn R h i)
    {u v : U} (huv : J.Adj u v)
    (hK : (attachments G F (stripSystemVertices J S) ∩ S u v).Nonempty) :
    u = h ∨ u = i ∨ v = h ∨ v = i := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hxX, hxR⟩ := hopt.2 u v huv hK
  obtain ⟨-, f, hfF, hadj⟩ := hxX
  have hnd : [u, v, h, i].Nodup := by
    have h1 : u ≠ v := huv.ne
    have h2 : h ≠ i := htrav.1.ne
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      and_true, not_or]
    tauto
  exact htrav.2.2.2 u v huv hnd hxR hfF hadj

/-! ## The `K₄` structure -/

/-- Two different traversal edges `hi` and `jk` force `J` to be `K₄`: the two edges have no common
end, and each of the four vertices is adjacent to the other three and to nothing else. -/
private theorem k4_neighbourhoods [Finite U] {G : SimpleGraph V} {J : SimpleGraph U}
    (hJ : IsKConnected J 3) {S : U → U → Set V} {N : U → Set V}
    {F : Set V} {f₁ fn : V} (hf₁ : f₁ ∈ F) (hfn : fn ∈ F)
    {R R' : U → U → List V} {h i j k : U}
    (hopt : OptimalChoice G J S N (attachments G F (stripSystemVertices J S)) R)
    (hopt' : OptimalChoice G J S N (attachments G F (stripSystemVertices J S)) R')
    (htrav : IsTraversal G J N F f₁ fn R h i)
    (htrav' : IsTraversal G J N F f₁ fn R' j k)
    (hne : s(h, i) ≠ s(j, k)) :
    [h, i, j, k].Nodup ∧
      (∀ w : U, J.Adj h w ↔ (w = i ∨ w = j ∨ w = k)) ∧
      (∀ w : U, J.Adj i w ↔ (w = h ∨ w = j ∨ w = k)) ∧
      (∀ w : U, J.Adj j w ↔ (w = h ∨ w = i ∨ w = k)) ∧
      (∀ w : U, J.Adj k w ↔ (w = h ∨ w = i ∨ w = j)) := by
  have := Fintype.ofFinite U
  classical
  have hhi : J.Adj h i := htrav.1
  have hjk : J.Adj j k := htrav'.1
  -- every edge at an end of one traversal, other than that traversal, meets the other
  have hmeet : ∀ w : U, w ≠ i → J.Adj h w → (w = j ∨ w = k ∨ h = j ∨ h = k) := by
    intro w hw hhw
    rcases optimal_traversal_meets hopt' htrav' hhw
      (attachment_at_traversal_end hopt.1.1 hf₁ htrav hw hhw) with
      hc | hc | hc | hc
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr hc))
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
  have hmeet' : ∀ w : U, w ≠ h → J.Adj i w → (w = j ∨ w = k ∨ i = j ∨ i = k) := by
    intro w hw hiw
    have hiw' : J.Adj i w := hiw
    obtain ⟨r, hrR, hrN, -, -, hadj, -⟩ := htrav.2.2.1 w hw hiw'
    have hrS : r ∈ S i w := rung_subset_strip (hopt.1.1 i w hiw') r hrR
    have hKne : (attachments G F (stripSystemVertices J S) ∩ S i w).Nonempty :=
      ⟨r, ⟨strip_subset_vertices hiw' hrS, fn, hfn, hadj⟩, hrS⟩
    rcases optimal_traversal_meets hopt' htrav' hiw' hKne with hc | hc | hc | hc
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr hc))
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
  have hmeetj : ∀ w : U, w ≠ k → J.Adj j w → (w = h ∨ w = i ∨ j = h ∨ j = i) := by
    intro w hw hjw
    rcases optimal_traversal_meets hopt htrav hjw
      (attachment_at_traversal_end hopt'.1.1 hf₁ htrav' hw hjw) with
      hc | hc | hc | hc
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr hc))
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
  have hmeetk : ∀ w : U, w ≠ j → J.Adj k w → (w = h ∨ w = i ∨ k = h ∨ k = i) := by
    intro w hw hkw
    have hkw' : J.Adj k w := hkw
    obtain ⟨r, hrR, hrN, -, -, hadj, -⟩ := htrav'.2.2.1 w hw hkw'
    have hrS : r ∈ S k w := rung_subset_strip (hopt'.1.1 k w hkw') r hrR
    have hKne : (attachments G F (stripSystemVertices J S) ∩ S k w).Nonempty :=
      ⟨r, ⟨strip_subset_vertices hkw' hrS, fn, hfn, hadj⟩, hrS⟩
    rcases optimal_traversal_meets hopt htrav hkw' hKne with hc | hc | hc | hc
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr hc))
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
  exact k4_of_edges_meet hJ hhi hjk hne hmeet hmeet' hmeetj hmeetk

/-! ## The two steps that remain open -/

private theorem optimal_with_same_traversal [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (F : Set V)
    (hallNotSat : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (Rc : U → U → List V) (K : Set V)
        (phi : H.lineGraph ≃g G.induce K),
        K = ⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ Rc a b} →
        FormsLineGraph G J S N Rc H →
        (∀ y ∈ F, ¬ SaturatesLineGraph H
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
              (↑(phi ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
        (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H))
    (f₁ fn : V)
    (hbroadUnique : ∀ Rc : U → U → List V,
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) Rc →
      HasUniqueTraversal G J N F f₁ fn Rc)
    (hallBroad : ∀ Rc : U → U → List V, RungChoice G J S N Rc →
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) Rc)
    (R : U → U → List V) (hR : RungChoice G J S N R)
    (i j : U) (htrav : IsTraversal G J N F f₁ fn R i j) :
    ∃ R' : U → U → List V,
      OptimalChoice G J S N (attachments G F (stripSystemVertices J S)) R' ∧
      IsTraversal G J N F f₁ fn R' i j := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  have hij : J.Adj i j := htrav.1
  have hijne : i ≠ j := hij.ne
  -- no strip of an edge disjoint from `ij` meets `X`, so only the rung on `ij` needs changing
  have hA : ∀ {u v : U}, J.Adj u v →
      (attachments G F (stripSystemVertices J S) ∩ S u v).Nonempty →
      u = i ∨ u = j ∨ v = i ∨ v = j := fun {u v} huv hK =>
    attachment_edges_meet_traversal G hG J hJ S N hSN F f₁ fn
      hallNotSat hbroadUnique hallBroad R hR i j htrav huv hK
  -- choose a rung on `ij` through `X` if there is one
  obtain ⟨L, hL, hLX⟩ : ∃ L : List V, IsUVRung G J S N i j L ∧
      ((attachments G F (stripSystemVertices J S) ∩ S i j).Nonempty →
        ∃ z ∈ attachments G F (stripSystemVertices J S), z ∈ L) := by
    by_cases hne : (attachments G F (stripSystemVertices J S) ∩ S i j).Nonempty
    · obtain ⟨z, hzX, hzS⟩ := hne
      obtain ⟨L, hL, hzL⟩ := exists_uvRung_of_mem_strip hSN hij hzS
      exact ⟨L, hL, fun _ => ⟨z, hzX, hzL⟩⟩
    · exact ⟨R i j, hR.1 i j hij, fun hc => absurd hc hne⟩
  obtain ⟨R', hR', hR'ij, hR'eq⟩ :=
    exists_rung_choice_replacing hSN R hR hij hL
  -- the rungs of the edges at `i` and at `j` already meet `X`
  have hmeetI : ∀ w : U, w ≠ j → J.Adj i w →
      ∃ z ∈ attachments G F (stripSystemVertices J S), z ∈ R i w := by
    intro w hw hiw
    obtain ⟨r, hrR, -, hu⟩ := htrav.2.1 w hw hiw
    exact ⟨r, ⟨strip_subset_vertices hiw
      (rung_subset_strip (hR.1 i w hiw) r hrR), f₁, hu.2.1, hu.2.2.1⟩, hrR⟩
  have hmeetJ : ∀ w : U, w ≠ i → J.Adj j w →
      ∃ z ∈ attachments G F (stripSystemVertices J S), z ∈ R j w := by
    intro w hw hjw
    obtain ⟨r, hrR, -, hu⟩ := htrav.2.2.1 w hw hjw
    exact ⟨r, ⟨strip_subset_vertices hjw
      (rung_subset_strip (hR.1 j w hjw) r hrR), fn, hu.2.1, hu.2.2.1⟩, hrR⟩
  refine ⟨R', ⟨hR', ?_⟩, hij, ?_, ?_, ?_⟩
  · -- optimality
    intro u v huv hXuv
    by_cases hs : s(u, v) = s(i, j)
    · have hXij : (attachments G F (stripSystemVertices J S) ∩ S i j).Nonempty := by
        rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hXuv
        · rwa [strip_symm hSN huv] at hXuv
      obtain ⟨z, hzX, hzL⟩ := hLX hXij
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨z, hzX, by rw [hR'ij]; exact hzL⟩
      · refine ⟨z, hzX, ?_⟩
        rw [hR'.2 v u huv.symm, hR'ij, List.mem_reverse]
        exact hzL
    · rw [hR'eq u v huv hs]
      have hvj : u = i → v ≠ j := by rintro rfl rfl; exact hs rfl
      have hvi : u = j → v ≠ i := by rintro rfl rfl; exact hs Sym2.eq_swap
      have huj : v = i → u ≠ j := by rintro rfl rfl; exact hs Sym2.eq_swap
      have hui : v = j → u ≠ i := by rintro rfl rfl; exact hs rfl
      rcases hA huv hXuv with h | h | h | h
      · subst h
        exact hmeetI v (hvj rfl) huv
      · subst h
        exact hmeetJ v (hvi rfl) huv
      · subst h
        obtain ⟨z, hzX, hzR⟩ := hmeetI u (huj rfl) huv.symm
        exact ⟨z, hzX, by rw [hR.2 v u huv.symm, List.mem_reverse]; exact hzR⟩
      · subst h
        obtain ⟨z, hzX, hzR⟩ := hmeetJ u (hui rfl) huv.symm
        exact ⟨z, hzX, by rw [hR.2 v u huv.symm, List.mem_reverse]; exact hzR⟩
  · intro w hw hiw
    rw [hR'eq i w hiw (by
      intro hc
      rcases Sym2.eq_iff.mp hc with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact hw h2
      · exact hijne h1)]
    exact htrav.2.1 w hw hiw
  · intro w hw hjw
    rw [hR'eq j w hjw (by
      intro hc
      rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact hijne h1.symm
      · exact hw h2)]
    exact htrav.2.2.1 w hw hjw
  · intro u v huv hnd
    have hd : u ≠ i ∧ u ≠ j ∧ v ≠ i ∧ v ≠ j := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        and_true, not_or] at hnd
      tauto
    rw [hR'eq u v huv (by
      intro hc
      rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hd.1 h1
      · exact hd.2.1 h1)]
    exact htrav.2.2.2 u v huv hnd

private theorem k4_endgame [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (hK₄ : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) →
      NondegenerateStripSystem G J S N ∧
      ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
          (phi : H.lineGraph ≃g G.induce K'),
        IsAppearance G J H K' ∧ IsOvershadowedAppearance G H K' phi)
    (F : Set V)
    (hallNotSat : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (Rc : U → U → List V) (K : Set V)
        (phi : H.lineGraph ≃g G.induce K),
        K = ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ Rc u v} →
        FormsLineGraph G J S N Rc H →
        (∀ y ∈ F, ¬ SaturatesLineGraph H
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
              (↑(phi ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
        (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H))
    (P : List V) (f₁ fn : V) (hP : IsPathFrom G P f₁ fn) (hPF : F = {x : V | x ∈ P})
    (hbroadUnique : ∀ Rc : U → U → List V,
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) Rc →
      HasUniqueTraversal G J N F f₁ fn Rc)
    (hallBroad : ∀ Rc : U → U → List V, RungChoice G J S N Rc →
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) Rc)
    (h i j k : U) (hnd : [h, i, j, k].Nodup)
    (hNh : ∀ w : U, J.Adj h w ↔ (w = i ∨ w = j ∨ w = k))
    (hNi : ∀ w : U, J.Adj i w ↔ (w = h ∨ w = j ∨ w = k))
    (R R' : U → U → List V)
    (hopt : OptimalChoice G J S N (attachments G F (stripSystemVertices J S)) R)
    (hopt' : OptimalChoice G J S N (attachments G F (stripSystemVertices J S)) R')
    (htrav : IsTraversal G J N F f₁ fn R h i)
    (htrav' : IsTraversal G J N F f₁ fn R' j k) :
    False := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  -- the six edges of `K₄`
  have hhi : J.Adj h i := (hNh i).mpr (Or.inl rfl)
  have hhj : J.Adj h j := (hNh j).mpr (Or.inr (Or.inl rfl))
  have hhk : J.Adj h k := (hNh k).mpr (Or.inr (Or.inr rfl))
  have hijA : J.Adj i j := (hNi j).mpr (Or.inr (Or.inl rfl))
  have hik : J.Adj i k := (hNi k).mpr (Or.inr (Or.inr rfl))
  have hd : h ≠ i ∧ h ≠ j ∧ h ≠ k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      and_true, not_or] at hnd
    tauto
  obtain ⟨ehi, ehj, ehk, eij, eik, ejk⟩ := hd
  have hcover : ∀ c : U, c = h ∨ c = i ∨ c = j ∨ c = k :=
    cover_of_hub_neighbourhoods hJ ehj ehk
      (fun w hw => (hNh w).mp hw) (fun w hw => (hNi w).mp hw)
  have hf₁F : f₁ ∈ F := by rw [hPF]; exact List.mem_of_mem_head? hP.head?_eq
  have hfnF : fn ∈ F := by rw [hPF]; exact List.mem_of_getLast? hP.getLast?_eq
  -- the four strips `S_hj, S_hk, S_ij, S_ik` all meet `X`
  have hXh : ∀ w : U, w ≠ i → J.Adj h w →
      (attachments G F (stripSystemVertices J S) ∩ S h w).Nonempty :=
    fun w hw hhw => attachment_at_traversal_end hopt.1.1 hf₁F htrav hw hhw
  have hXi : ∀ w : U, w ≠ h → J.Adj i w →
      (attachments G F (stripSystemVertices J S) ∩ S i w).Nonempty := by
    intro w hw hiw
    obtain ⟨r, hrR, -, hu⟩ := htrav.2.2.1 w hw hiw
    have hrS := rung_subset_strip (hopt.1.1 i w hiw) r hrR
    exact ⟨r, ⟨strip_subset_vertices hiw hrS, fn, hu.2.1, hu.2.2.1⟩, hrS⟩
  -- change the choice `R` on the edge `ij` to the `ij`-rung of `R'`
  obtain ⟨R₂, hR₂, hR₂ij, hR₂eq⟩ :=
    exists_rung_choice_replacing hSN R hopt.1 hijA
      (hopt'.1.1 i j hijA)
  obtain ⟨p, q, htrav₂, -⟩ := hbroadUnique R₂ (hallBroad R₂ hR₂)
  have hA2 : ∀ {u v : U}, J.Adj u v →
      (attachments G F (stripSystemVertices J S) ∩ S u v).Nonempty →
      u = p ∨ u = q ∨ v = p ∨ v = q := fun {u v} huv hK =>
    attachment_edges_meet_traversal G hG J hJ S N hSN F f₁ fn
      hallNotSat hbroadUnique hallBroad R₂ hR₂ p q htrav₂ huv hK
  have hfour := edge_meeting_four hnd hcover htrav₂.1.ne
    (hA2 hhj (hXh j eij.symm hhj)) (hA2 hhk (hXh k eik.symm hhk))
    (hA2 hijA (hXi j ehj.symm hijA)) (hA2 hik (hXi k ehk.symm hik))
  -- comparing the traversal of `R₂` with those of `R` and `R'` on a common edge gives `n = 1`
  have hfeq : f₁ = fn := by
    rcases hfour with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> rw [hp, hq] at htrav₂
    · obtain ⟨r, -, -, hu⟩ := htrav₂.2.2.1 j ehj.symm hijA
      rw [hR₂ij] at hu
      obtain ⟨r', hr'R, -, hu'⟩ := htrav'.2.1 i eik hijA.symm
      have hr'mem : r' ∈ {z : V | z ∈ R' i j} := by
        rw [hopt'.1.2 i j hijA, List.mem_reverse] at hr'R
        exact hr'R
      exact (hu.2.2.2 r' hr'mem f₁ hu'.2.1 hu'.2.2.1).2
    · obtain ⟨r, -, -, hu⟩ := htrav₂.2.1 k ehk.symm hik
      rw [hR₂eq i k hik (by
        intro hc
        rcases Sym2.eq_iff.mp hc with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact ejk.symm h2
        · exact eij h1)] at hu
      obtain ⟨r', hr'R, -, hu'⟩ := htrav.2.2.1 k ehk.symm hik
      exact ((hu.2.2.2 r' hu'.1 fn hu'.2.1 hu'.2.2.1).2).symm
    · obtain ⟨r, -, -, hu⟩ := htrav₂.2.2.1 h ehj hhk.symm
      rw [hR₂eq k h hhk.symm (by
        intro hc
        rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact eik.symm h1
        · exact ejk.symm h1)] at hu
      obtain ⟨r', hr'R, -, hu'⟩ := htrav.2.1 k eik.symm hhk
      have hr'mem : r' ∈ {z : V | z ∈ R k h} := by
        -- unfold the goal: the steps below need this form
        change r' ∈ R k h
        rw [hopt.1.2 h k hhk, List.mem_reverse]
        exact hr'R
      exact (hu.2.2.2 r' hr'mem f₁ hu'.2.1 hu'.2.2.1).2
    · obtain ⟨r, -, -, hu⟩ := htrav₂.2.2.1 h ehk hhj.symm
      rw [hR₂eq j h hhj.symm (by
        intro hc
        rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact eij.symm h1
        · exact ehi h2)] at hu
      obtain ⟨r', hr'R, -, hu'⟩ := htrav.2.1 j eij.symm hhj
      have hr'mem : r' ∈ {z : V | z ∈ R j h} := by
        -- unfold the goal: the steps below need this form
        change r' ∈ R j h
        rw [hopt.1.2 h j hhj, List.mem_reverse]
        exact hr'R
      exact (hu.2.2.2 r' hr'mem f₁ hu'.2.1 hu'.2.2.1).2
  -- With `f₁ = fn` the reversed pair is a traversal too, against uniqueness of traversals.
  subst hfeq
  have hswap : IsTraversal G J N F f₁ f₁ R i h := by
    refine ⟨hhi.symm, htrav.2.2.1, htrav.2.1, ?_⟩
    intro u v huv hnd2
    refine htrav.2.2.2 u v huv ?_
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      and_true, not_or] at hnd2 ⊢
    tauto
  obtain ⟨p', q', -, huniq⟩ := hbroadUnique R (hallBroad R hopt.1)
  exact ehi ((huniq h i htrav).1.trans (huniq i h hswap).1.symm)

/-! ## The contradiction -/

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. If `J` is
isomorphic to `K₄`, suppose the system is nondegenerate and no appearance of `J` in `G` is
overshadowed. Let `F` be a set outside the system such that every connected subset of `F` whose
attachments are not local equals `F`. Suppose also that for every choice of rungs forming a line
graph `L(H)`, the neighbours of no vertex of `F` saturate `L(H)`, and `L(H)` is nondegenerate if `J`
is isomorphic to `K₄`. Suppose `F` is the vertex set of a path from `f₁` to `fn`, every broad choice
of rungs has exactly one traversal, and every choice of rungs is broad. If two choices of rungs have
different traversals, then we get a contradiction. -/
theorem false_of_hasDifferentTraversals [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (hK₄ : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) →
      NondegenerateStripSystem G J S N ∧
      ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
          (phi : H.lineGraph ≃g G.induce K'),
        IsAppearance G J H K' ∧ IsOvershadowedAppearance G H K' phi)
    (F : Set V)
    (hallNotSat : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (Rc : U → U → List V) (K : Set V)
        (phi : H.lineGraph ≃g G.induce K),
        K = ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ Rc u v} →
        FormsLineGraph G J S N Rc H →
        (∀ y ∈ F, ¬ SaturatesLineGraph H
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
              (↑(phi ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
        (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H))
    (P : List V) (f₁ fn : V) (hP : IsPathFrom G P f₁ fn) (hPF : F = {x : V | x ∈ P})
    (hbroadUnique : ∀ Rc : U → U → List V,
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) Rc →
      HasUniqueTraversal G J N F f₁ fn Rc)
    (hallBroad : ∀ Rc : U → U → List V, RungChoice G J S N Rc →
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) Rc)
    (hdiffTrav : HasDifferentTraversals G J S N F f₁ fn) :
    False := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  obtain ⟨R₀, R₀', a, b, a', b', hR₀, hR₀', htrav₀, htrav₀', hdiff⟩ := hdiffTrav
  obtain ⟨R, hopt, htrav⟩ := optimal_with_same_traversal G hG J hJ S N hSN F
    hallNotSat f₁ fn hbroadUnique hallBroad R₀ hR₀ a b htrav₀
  obtain ⟨R', hopt', htrav'⟩ := optimal_with_same_traversal G hG J hJ S N hSN F
    hallNotSat f₁ fn hbroadUnique hallBroad R₀' hR₀' a' b' htrav₀'
  have hf₁F : f₁ ∈ F := by
    rw [hPF]
    exact List.mem_of_mem_head? hP.head?_eq
  have hfnF : fn ∈ F := by
    rw [hPF]
    exact List.mem_of_getLast? hP.getLast?_eq
  obtain ⟨hnd, hNa, hNb, hNa', hNb'⟩ :=
    k4_neighbourhoods hJ hf₁F hfnF hopt hopt' htrav htrav' hdiff
  exact k4_endgame G hG J hJ S N hSN hK₄ F hallNotSat P f₁ fn hP hPF
    hbroadUnique hallBroad a b a' b' hnd hNa hNb R R' hopt hopt' htrav htrav'

end PaperLib.PerfectGraph
