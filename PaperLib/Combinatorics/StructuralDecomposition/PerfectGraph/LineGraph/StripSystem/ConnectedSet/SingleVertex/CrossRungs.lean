/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ChoiceFormsLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.SingleVertex.OddHole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.DisjointTraversals
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.ReplaceOneRung
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.CycleOfRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Saturation.K4.Degenerate
import Mathlib.Tactic.TypeStar

/-!
# Where the single vertex meets a cross rung

Let `J` be `K₄` on `h, i, j, k`, let `F` be the single vertex `f₁`, and let `R` be a choice of rungs
with traversal `hi`. When `F` is a single vertex, a traversal can be read in either direction. This
file shows that for every `hj`-rung `L`, not only the chosen one, the only edge between `L` and `F`
joins the end of `L` in `N h` to `f₁`. Change the choice on `hj` to `L`. The new choice is broad, so
it has a traversal `pq`. The rung on `jk` still has no neighbour at `f₁`, so `pq` is `hi` or `jk`.
If it is `hi`, the conclusion is one of the conditions of a traversal. If it is `jk`, the conditions
of the two traversals show that the rungs of `R` on `ij`, `ik` and `hk` have length zero. The
lengths of the rungs around the cycle `h-j-i-k-h` then make `R h j` even. A rung of `hj` of positive
length is odd, by the file on the odd hole, so `R h j` has length zero as well. Then the line graph
formed by `R` is degenerate, which the hypothesis on choices of rungs excludes.

## Main results

* `isTraversal_swap_of_eq`: a traversal read backwards
* `cross_rung_end`: the edge between a cross rung and the vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*}

/-- If `F` is the vertex set of a path whose two ends are both `f₁`, and `pq` is a traversal of `R`,
then `qp` is also a traversal of `R`. -/
theorem isTraversal_swap_of_eq {G : SimpleGraph V} {J : SimpleGraph U} {N : U → Set V}
    {F : Set V} {f₁ : V} {R : U → U → List V} {p q : U}
    (hT : IsTraversal G J N F f₁ f₁ R p q) : IsTraversal G J N F f₁ f₁ R q p := by
  obtain ⟨hpq, hleft, hright, hanti⟩ := hT
  refine ⟨hpq.symm, hright, hleft, ?_⟩
  intro u v huv hnd2
  refine hanti u v huv ?_
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    and_true, not_or] at hnd2 ⊢
  tauto

/-- A traversal of `Rc` must be `hi` or `jk` when `Rc j k` and `Rc k j` equal `R j k` and `R k j`
and `R j k` is anticomplete to `F`. -/
private theorem traversal_edge_eq_hi_or_jk {G : SimpleGraph V} {J : SimpleGraph U}
    {N : U → Set V} {F : Set V} {f₁ : V} {R Rc : U → U → List V}
    {h i j k p q : U} (hf₁F : f₁ ∈ F) (hjk : J.Adj j k)
    (hcover : ∀ c : U, c = h ∨ c = i ∨ c = j ∨ c = k)
    (hrev : R k j = (R j k).reverse) (hRcjk : Rc j k = R j k) (hRckj : Rc k j = R k j)
    (hjkanti : G.IsAntiCompleteBetween {x : V | x ∈ R j k} F)
    (htrav₂ : IsTraversal G J N F f₁ f₁ Rc p q) :
    s(p, q) = s(h, i) ∨ s(p, q) = s(j, k) := by
  obtain ⟨hpq_adj, hleft, hright, -⟩ := htrav₂
  have hpq : p ≠ q := hpq_adj.ne
  have hpj : p = j → q = k := by
    intro hp
    by_contra hqk
    obtain ⟨r, hrR, -, -, -, hadj, -⟩ := hleft k (fun hc => hqk hc.symm) (hp ▸ hjk)
    rw [hp, hRcjk] at hrR
    exact hjkanti hrR hf₁F hadj
  have hpk : p = k → q = j := by
    intro hp
    by_contra hqj
    obtain ⟨r, hrR, -, -, -, hadj, -⟩ := hleft j (fun hc => hqj hc.symm) (hp ▸ hjk.symm)
    rw [hp, hRckj, hrev, List.mem_reverse] at hrR
    exact hjkanti hrR hf₁F hadj
  have hqj : q = j → p = k := by
    intro hq
    by_contra hpk'
    obtain ⟨r, hrR, -, -, -, hadj, -⟩ := hright k (fun hc => hpk' hc.symm) (hq ▸ hjk)
    rw [hq, hRcjk] at hrR
    exact hjkanti hrR hf₁F hadj
  have hqk : q = k → p = j := by
    intro hq
    by_contra hpj'
    obtain ⟨r, hrR, -, -, -, hadj, -⟩ := hright j (fun hc => hpj' hc.symm) (hq ▸ hjk.symm)
    rw [hq, hRckj, hrev, List.mem_reverse] at hrR
    exact hjkanti hrR hf₁F hadj
  by_cases hp1 : p = j
  · exact Or.inr (by rw [hp1, hpj hp1])
  by_cases hp2 : p = k
  · exact Or.inr (by rw [hp2, hpk hp2]; exact Sym2.eq_swap)
  by_cases hq1 : q = j
  · exact absurd (hqj hq1) hp2
  by_cases hq2 : q = k
  · exact absurd (hqk hq2) hp1
  have hpin : p = h ∨ p = i := by
    rcases hcover p with a | a | a | a
    · exact Or.inl a
    · exact Or.inr a
    · exact absurd a hp1
    · exact absurd a hp2
  have hqin : q = h ∨ q = i := by
    rcases hcover q with a | a | a | a
    · exact Or.inl a
    · exact Or.inr a
    · exact absurd a hq1
    · exact absurd a hq2
  refine Or.inl ?_
  rcases hpin with rfl | rfl <;> rcases hqin with rfl | rfl
  · exact absurd rfl hpq
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hpq

/-- A rung whose unique edge to `F` meets both `N a` and `N b` has length zero. -/
private theorem zero_pathLength_of_both_ends_unique {G : SimpleGraph V} {J : SimpleGraph U}
    {S : U → U → Set V} {N : U → Set V} {F : Set V} {f₁ : V} (hf₁F : f₁ ∈ F)
    {R : U → U → List V} {a b : U} (hab : J.Adj a b) (hR : RungChoice G J S N R)
    {r r' : V} (hrN : r ∈ N b) (hu : UniqueEdgeBetween G {x : V | x ∈ R b a} F r f₁)
    (hr'R : r' ∈ R a b) (hr'N : r' ∈ N a) (hu' : UniqueEdgeBetween G {x : V | x ∈ R a b} F r' f₁) :
    pathLength (R a b) = 0 := by
  obtain ⟨-, -, -, huniq⟩ := hu
  obtain ⟨-, -, hadj', -⟩ := hu'
  have hr'mem : r' ∈ {x : V | x ∈ R b a} := by
    simp only [Set.mem_ofPred_eq, hR.2 a b hab, List.mem_reverse]
    exact hr'R
  have hreq : r' = r := (huniq r' hr'mem f₁ hf₁F hadj').1
  exact zero_rung_of_common_end (hR.1 a b hab) hr'R hr'N (hreq ▸ hrN)

/-- When the modified rung choice `Rc` has traversal `jk`, the four rungs around `h-j-i-k-h` all
have length zero, making `R` form a degenerate `K₄` appearance and contradicting `hallNotSat`. -/
private theorem false_of_traversal_jk [Finite V] [Finite U]
    {G : SimpleGraph V} (hG : IsBerge G) {J : SimpleGraph U} (hJ : IsKConnected J 3)
    {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N)
    (hK4 : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))))
    {F : Set V} {f₁ : V} (hf₁F : f₁ ∈ F) (hf₁out : f₁ ∉ stripSystemVertices J S)
    (hallNotSat : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (Rc : U → U → List V) (K : Set V)
        (phi : H.lineGraph ≃g G.induce K),
        K = ⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ Rc a b} →
        FormsLineGraph G J S N Rc H →
        (∀ y ∈ F, ¬ SaturatesLineGraph H
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
              (↑(phi ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
        (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H))
    {h i j k : U} (ehi : h ≠ i) (ehj : h ≠ j) (ehk : h ≠ k)
    (eij : i ≠ j) (eik : i ≠ k) (ejk : j ≠ k)
    (hcover : ∀ c : U, c = h ∨ c = i ∨ c = j ∨ c = k)
    (hhj : J.Adj h j) (hhk : J.Adj h k) (hij : J.Adj i j) (hik : J.Adj i k)
    {R Rc : U → U → List V} (hR : RungChoice G J S N R)
    (hRceq : ∀ u v : U, J.Adj u v → s(u, v) ≠ s(h, j) → Rc u v = R u v)
    (htrav : IsTraversal G J N F f₁ f₁ R h i)
    (htrav₃ : IsTraversal G J N F f₁ f₁ Rc j k) : False := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, htravL, htravR, -⟩ := htrav
  obtain ⟨-, htrav3L, htrav3R, -⟩ := htrav₃
  have hRcne : ∀ u v : U, J.Adj u v → ¬ (u = h ∧ v = j) → ¬ (u = j ∧ v = h) →
      Rc u v = R u v := fun u v huv h1 h2 => hRceq u v huv fun hc => by
    rcases Sym2.eq_iff.mp hc with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact h1 ⟨e1, e2⟩
    · exact h2 ⟨e1, e2⟩
  have hRcji : Rc j i = R j i :=
    hRcne j i hij.symm (fun hc => ehj hc.1.symm) (fun hc => ehi hc.2.symm)
  obtain ⟨r₁, hr₁R, hr₁N, hu₁⟩ := htrav3L i eik hij.symm
  rw [hRcji] at hr₁R hu₁
  obtain ⟨r₁', hr₁'R, hr₁'N, hu₁'⟩ := htravR j (fun hc => ehj hc.symm) hij
  have hz_ij : pathLength (R i j) = 0 :=
    zero_pathLength_of_both_ends_unique hf₁F hij hR hr₁N hu₁ hr₁'R hr₁'N hu₁'
  have hRcki : Rc k i = R k i :=
    hRcne k i hik.symm (fun hc => ehk hc.1.symm) (fun hc => ejk hc.1.symm)
  obtain ⟨r₂, -, hr₂N, hu₂⟩ := htrav3R i eij hik.symm
  rw [hRcki] at hu₂
  obtain ⟨r₂', hr₂'R, hr₂'N, hu₂'⟩ := htravR k (fun hc => ehk hc.symm) hik
  have hz_ik : pathLength (R i k) = 0 :=
    zero_pathLength_of_both_ends_unique hf₁F hik hR hr₂N hu₂ hr₂'R hr₂'N hu₂'
  have hRckh : Rc k h = R k h :=
    hRcne k h hhk.symm (fun hc => ehk hc.1.symm) (fun hc => ejk hc.1.symm)
  obtain ⟨r₃, -, hr₃N, hu₃⟩ := htrav3R h ehj hhk.symm
  rw [hRckh] at hu₃
  obtain ⟨r₃', hr₃'R, hr₃'N, hu₃'⟩ := htravL k (fun hc => eik hc.symm) hhk
  have hz_hk : pathLength (R h k) = 0 :=
    zero_pathLength_of_both_ends_unique hf₁F hhk hR hr₃N hu₃ hr₃'R hr₃'N hu₃'
  have hzip : ([h, j, i, k] : List U).zip (([h, j, i, k] : List U).rotate 1) =
      [(h, j), (j, i), (i, k), (k, h)] := by simp [List.rotate_cons_succ]
  have hnd4 : ([h, j, i, k] : List U).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true, not_or, or_false]
    exact ⟨⟨ehj, ehi, ehk⟩, ⟨fun hc => eij hc.symm, ejk⟩, eik⟩
  have hadj4 : ∀ pr ∈ ([h, j, i, k] : List U).zip (([h, j, i, k] : List U).rotate 1),
      J.Adj pr.1 pr.2 := by
    rw [hzip]
    intro pr hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl | rfl
    · exact hhj
    · exact hij.symm
    · exact hik
    · exact hhk.symm
  have heven := even_cycle_sum G hG J S N hSN [h, j, i, k]
    (by simp) hnd4 R (fun pr hpr => hR.1 pr.1 pr.2 (hadj4 pr hpr))
  rw [hzip] at heven
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil] at heven
  have hji : pathLength (R j i) = pathLength (R i j) := by rw [hR.2 i j hij, pathLength_reverse]
  have hkh : pathLength (R k h) = pathLength (R h k) := by rw [hR.2 h k hhk, pathLength_reverse]
  rw [hji, hkh, hz_ij, hz_ik, hz_hk] at heven
  have hevenhj : Even (pathLength (R h j)) := by rcases heven with ⟨m, hm⟩; exact ⟨m - 2, by omega⟩
  have hz_hj : pathLength (R h j) = 0 := by
    by_contra hne
    obtain ⟨r₀, hr₀R, hr₀N, -, -, hadj₀, huniq₀⟩ := htravL j (fun hc => eij hc.symm) hhj
    obtain ⟨-, -, hadj₁, -⟩ := hu₁
    have hr₁S : r₁ ∈ S i j :=
      rung_subset_strip (hR.1 i j hij) r₁
        (by rw [hR.2 i j hij, List.mem_reverse] at hr₁R; exact hr₁R)
    have hodd := odd_pathLength_rung_of_adj_ends hG hSN hij ehi (hR.1 h j hhj) hf₁out hr₀R hr₀N
      hadj₀ (fun x hx hadj => (huniq₀ x hx f₁ hf₁F hadj).1) hr₁N hr₁S hadj₁
      (Nat.pos_of_ne_zero hne)
    exact (Nat.not_odd_iff_even.mpr hevenhj) hodd
  obtain ⟨n, H, hForms⟩ := exists_formsLineGraph_of_rungs G hG J hJ S N hSN R hR.1 hR.2
  have hcover4 : ∀ u : U, u = h ∨ u = j ∨ u = i ∨ u = k := fun u => by
    rcases hcover u with a | a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inr a))
  have hdegen : DegenerateAppearance J H :=
    degenerate_of_zero_four_cycle hJ hSN hForms hK4 hnd4 hcover4
      hhj hij.symm hik hhk.symm hz_hj (by rw [hji]; exact hz_ij) hz_ik (by rw [hkh]; exact hz_hk)
  obtain ⟨-, ⟨phi⟩⟩ := hForms.2
  exact (hallNotSat n H R _ phi rfl hForms).2 hK4 hdegen

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected, where `J` is
isomorphic to `K₄` on distinct vertices `h, i, j, k`. Let `F` be a set outside the system such that
every connected subset of `F` whose attachments are not local equals `F`, and let `f₁ ∈ F`. Suppose
also that for every choice of rungs forming a line graph `L(H)`, the neighbours of no vertex of `F`
saturate `L(H)`, and `L(H)` is nondegenerate if `J` is isomorphic to `K₄`. Suppose `F` is the vertex
set of a path from `f₁` to `f₁`, every broad choice of rungs has a traversal, and every choice of
rungs is broad. Let `R` be a choice of rungs with traversal `hi`. Then for every `hj`-rung `L`,
there is a vertex `r` of `L` in `N h` such that `r f₁` is the only edge between `L` and `F`. -/
theorem cross_rung_end [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (hK4 : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))))
    (F : Set V) (f₁ : V) (hf₁F : f₁ ∈ F) (hf₁out : f₁ ∉ stripSystemVertices J S)
    (hallNotSat : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (Rc : U → U → List V) (K : Set V)
        (phi : H.lineGraph ≃g G.induce K),
        K = ⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ Rc a b} →
        FormsLineGraph G J S N Rc H →
        (∀ y ∈ F, ¬ SaturatesLineGraph H
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
              (↑(phi ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
        (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H))
    (hbroadUnique : ∀ Rc : U → U → List V,
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) Rc →
      ∃ p q : U, IsTraversal G J N F f₁ f₁ Rc p q)
    (hallBroad : ∀ Rc : U → U → List V, RungChoice G J S N Rc →
      BroadChoice G J S N (attachments G F (stripSystemVertices J S)) Rc)
    (h i j k : U) (hnd : [h, i, j, k].Nodup)
    (hcover : ∀ c : U, c = h ∨ c = i ∨ c = j ∨ c = k)
    (hall : ∀ u v : U, u ≠ v → (u = h ∨ u = i ∨ u = j ∨ u = k) →
      (v = h ∨ v = i ∨ v = j ∨ v = k) → J.Adj u v)
    (R : U → U → List V) (hR : RungChoice G J S N R)
    (htrav : IsTraversal G J N F f₁ f₁ R h i)
    (L : List V) (hL : IsUVRung G J S N h j L) :
    ∃ r : V, r ∈ L ∧ r ∈ N h ∧ UniqueEdgeBetween G {x : V | x ∈ L} F r f₁ := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_false_eq_true, and_true, not_or, or_false] at hnd
  obtain ⟨⟨ehi, ehj, ehk⟩, ⟨eij, eik⟩, ejk⟩ := hnd
  have mh : h = h ∨ h = i ∨ h = j ∨ h = k := Or.inl rfl
  have mi : i = h ∨ i = i ∨ i = j ∨ i = k := Or.inr (Or.inl rfl)
  have mj : j = h ∨ j = i ∨ j = j ∨ j = k := Or.inr (Or.inr (Or.inl rfl))
  have mk : k = h ∨ k = i ∨ k = j ∨ k = k := Or.inr (Or.inr (Or.inr rfl))
  have hhj : J.Adj h j := hall h j ehj mh mj
  have hhk : J.Adj h k := hall h k ehk mh mk
  have hij : J.Adj i j := hall i j eij mi mj
  have hik : J.Adj i k := hall i k eik mi mk
  have hjk : J.Adj j k := hall j k ejk mj mk
  have hndjk : [j, k, h, i].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true, not_or, or_false]
    exact ⟨⟨ejk, fun hc => ehj hc.symm, fun hc => eij hc.symm⟩,
      ⟨fun hc => ehk hc.symm, fun hc => eik hc.symm⟩, ehi⟩
  have hjkanti : G.IsAntiCompleteBetween {x : V | x ∈ R j k} F := by
    obtain ⟨-, -, -, hanti⟩ := htrav
    exact hanti j k hjk hndjk
  obtain ⟨Rc, hRc, hRchj, hRceq⟩ := exists_rung_choice_replacing hSN R hR hhj hL
  obtain ⟨p, q, htrav₂⟩ := hbroadUnique Rc (hallBroad Rc hRc)
  have hRcjk : Rc j k = R j k := hRceq j k hjk fun hc => by
    rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact ehj h1.symm
    · exact ehk h2.symm
  have hRckj : Rc k j = R k j := hRceq k j hjk.symm fun hc => by
    rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ehk h1.symm
    · exact ejk h1.symm
  have key := traversal_edge_eq_hi_or_jk hf₁F hjk hcover (hR.2 j k hjk) hRcjk hRckj hjkanti htrav₂
  rcases key with hkey | hkey
  · have htrav₃ : IsTraversal G J N F f₁ f₁ Rc h i := by
      rcases Sym2.eq_iff.mp hkey with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact htrav₂
      · exact isTraversal_swap_of_eq htrav₂
    obtain ⟨r, hrR, hrN, hu⟩ := htrav₃.2.1 j (fun hc => eij hc.symm) hhj
    rw [hRchj] at hrR hu
    exact ⟨r, hrR, hrN, hu⟩
  · have htrav₃ : IsTraversal G J N F f₁ f₁ Rc j k := by
      rcases Sym2.eq_iff.mp hkey with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact htrav₂
      · exact isTraversal_swap_of_eq htrav₂
    exact (false_of_traversal_jk hG hJ hSN hK4 hf₁F hf₁out hallNotSat
      ehi ehj ehk eij eik ejk hcover hhj hhk hij hik hR hRceq htrav htrav₃).elim

end PaperLib.PerfectGraph
