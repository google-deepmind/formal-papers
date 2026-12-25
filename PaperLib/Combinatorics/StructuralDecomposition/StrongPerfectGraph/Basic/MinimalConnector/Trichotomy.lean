/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.MinimalConnector.Shapes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.TypeStar

/-!
# A minimal connector has one of three shapes

Let `F` be a connected set that meets each of three sets `N 0, N 1, N 2`, with no vertex of `F` in
two of them. Suppose no connected subset of `F` with fewer vertices meets all three sets. This file
shows that `F` is a spider, a triangle with legs, or a through-path.

The proof takes a path `Q` in `F` from a vertex of `N 0` to a vertex of `N 1`, and a path `T` from a
vertex of `N 2` that stops at the first vertex `y` with a neighbour on `Q`. By minimality, `y` has
one neighbour on `Q` or two consecutive ones. In the first case `F` is a spider or a through-path,
and in the second case it is a triangle with legs.

## Main results

* `spider_or_triangleLegs_or_throughPath`: the three shapes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {F : Set V} {N : Fin 3 → Set V}

/-- The set `F` is a minimal connector for `N 0, N 1, N 2`: it meets each of them, no vertex of `F`
lies in two of them, and no other connected subset of `F` meets all three. -/
private structure IsMinimalConnector (G : SimpleGraph V) (F : Set V) (N : Fin 3 → Set V) :
    Prop where
  exists_mem : ∀ i, ∃ f ∈ F, f ∈ N i
  not_mem_and_mem : ∀ w ∈ F, ∀ i j, i ≠ j → ¬ (w ∈ N i ∧ w ∈ N j)
  eq_of_subset : ∀ S ⊆ F, ConnectedSet G S → (∀ i, ∃ f ∈ S, f ∈ N i) → S = F

/-- If a minimal connector stays connected without its vertex `a ∈ N i`, then `a` is its only vertex
in `N i`. -/
private theorem eq_of_connectedSet_sdiff (hF : IsMinimalConnector G F N)
    {i : Fin 3} {a : V} (haF : a ∈ F) (haN : a ∈ N i) (hconn : ConnectedSet G (F \ {a})) :
    ∀ w ∈ F, w ∈ N i → w = a := by
  intro w hwF hwN
  by_contra hwa
  have h : F \ {a} = F := hF.eq_of_subset _ Set.sdiff_subset hconn fun j => by
    by_cases hji : j = i
    · exact ⟨w, ⟨hwF, hwa⟩, hji ▸ hwN⟩
    · obtain ⟨f, hf, hfN⟩ := hF.exists_mem j
      exact ⟨f, ⟨hf, fun hfa =>
        hF.not_mem_and_mem f hf j i hji ⟨hfN, Set.mem_singleton_iff.mp hfa ▸ haN⟩⟩, hfN⟩
  rw [← h] at haF
  exact haF.2 rfl

/-- A path in a minimal connector from `N i` to `N j` that meets `N k` is a through-path. -/
private theorem isThroughPath_of_path (hF : IsMinimalConnector G F N)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {P : List V} {a b : V}
    (hP : IsPathFrom G P a b) (hPF : ∀ w ∈ P, w ∈ F) (ha : a ∈ N i) (hb : b ∈ N j)
    (hk : ∃ w ∈ P, w ∈ N k) : IsThroughPath G F N i j k P a b := by
  obtain ⟨haP, hbP⟩ := hP.ends_mem
  have h : {w | w ∈ P} = F :=
    hF.eq_of_subset _ hPF hP.isPathList.connectedSet_setOf_mem fun l => by
      rcases (by omega : l = i ∨ l = j ∨ l = k) with rfl | rfl | rfl
      exacts [⟨a, haP, ha⟩, ⟨b, hbP, hb⟩, hk]
  exact ⟨hij, hik, hjk, hP, hPF, ha, hb,
    eq_of_connectedSet_sdiff hF (hPF a haP) ha (h ▸ hP.connectedSet_sdiff_first),
    eq_of_connectedSet_sdiff hF (hPF b hbP) hb (h ▸ hP.connectedSet_sdiff_last), hk⟩

/-- Let three paths in a minimal connector start at vertices `v i ∈ N i` and end at vertices `u i`
that are pairwise equal or adjacent. If no `v i` lies on another path, then `v i` is the only vertex
of the connector in `N i`. -/
private theorem eq_of_legs (hF : IsMinimalConnector G F N)
    {v u : Fin 3 → V} {P : Fin 3 → List V} (hv : ∀ i, v i ∈ N i)
    (hP : ∀ i, IsPathFrom G (P i) (v i) (u i)) (hPF : ∀ i, ∀ w ∈ P i, w ∈ F)
    (hlink : ∀ i j, i ≠ j → u i = u j ∨ G.Adj (u i) (u j)) (hdisj : ∀ i j, i ≠ j → v i ∉ P j)
    (i : Fin 3) : ∀ w ∈ F, w ∈ N i → w = v i := by
  obtain ⟨j, k, hij, hik, hjk⟩ := fin3_exists_others i
  have hunion {A B : Set V} (hA : ConnectedSet G A) (hB : ConnectedSet G B) {a b : V} (ha : a ∈ A)
      (hb : b ∈ B) (h : a = b ∨ G.Adj a b) : ConnectedSet G (A ∪ B) := by
    refine hA.union hB (h.imp (fun h => ?_) fun h => ⟨a, ha, b, hb, h⟩)
    exact ⟨b, h ▸ ha, hb⟩
  have hconn l := (hP l).isPathList.connectedSet_setOf_mem
  have hends l := (hP l).ends_mem
  have hjk' := hunion (hconn j) (hconn k) (hends j).2 (hends k).2 (hlink j k hjk)
  have h : {w | w ∈ P i} ∪ ({w | w ∈ P j} ∪ {w | w ∈ P k}) = F :=
    hF.eq_of_subset _ (Set.union_subset (hPF i) (Set.union_subset (hPF j) (hPF k)))
      (hunion (hconn i) hjk' (hends i).2 (Or.inl (hends j).2) (hlink i j hij)) fun l => by
        rcases (by omega : l = i ∨ l = j ∨ l = k) with rfl | rfl | rfl
        exacts [⟨_, Or.inl (hends l).1, hv l⟩, ⟨_, Or.inr (Or.inl (hends l).1), hv l⟩,
          ⟨_, Or.inr (Or.inr (hends l).1), hv l⟩]
  refine eq_of_connectedSet_sdiff hF (hPF i _ (hends i).1) (hv i) ?_
  rw [← h, Set.union_sdiff_distrib, Set.sdiff_singleton_eq_self
    (s := {w | w ∈ P j} ∪ {w | w ∈ P k}) (not_or.mpr ⟨hdisj i j hij, hdisj i k hik⟩)]
  by_cases hvu : v i = u i
  · rw [IsPathFrom.eq_singleton_of_self (hvu ▸ hP i : IsPathFrom G (P i) (v i) (v i))]
    simpa using hjk'
  · exact hunion (hP i).connectedSet_sdiff_first hjk' ⟨(hends i).2, Ne.symm hvu⟩
      (Or.inl (hends j).2) (hlink i j hij)

/-- The case where `y` has only one neighbour `Q[p]` on `Q`. If `Q[p]` is an end of `Q`, then `T`
followed by `Q` is a through-path. Otherwise `F` is a spider with centre `Q[p]`. -/
private theorem spider_or_throughPath (hF : IsMinimalConnector G F N)
    {v : Fin 3 → V} (hv : ∀ i, v i ∈ N i) {Q T : List V} {y : V} (hQ : IsPathFrom G Q (v 0) (v 1))
    (hQF : ∀ w ∈ Q, w ∈ F) (hT : IsPathFrom G T (v 2) y) (hTF : ∀ w ∈ T, w ∈ F)
    (hTQ : ∀ w ∈ T, w ∉ Q) {p : ℕ} (hp : p < Q.length)
    (hcross : ∀ x ∈ T, ∀ z ∈ Q, (G.Adj x z ↔ x = y ∧ z = Q[p])) :
    (∃ v u P, IsSpider G F N v u P) ∨ ∃ i j k P a b, IsThroughPath G F N i j k P a b := by
  have hpQ : Q[p] ∈ Q := List.getElem_mem hp
  obtain ⟨h0Q, h1Q⟩ := hQ.ends_mem
  obtain ⟨h2T, hyT⟩ := hT.ends_mem
  by_cases h0 : Q[p] = v 0
  · exact Or.inr ⟨2, 1, 0, T ++ Q, v 2, v 1, isThroughPath_of_path hF (by decide)
      (by decide) (by decide) (hT.append hQ hTQ (h0 ▸ hcross))
      (List.forall_mem_append.mpr ⟨hTF, hQF⟩) (hv 2) (hv 1)
      ⟨v 0, List.mem_append_right _ h0Q, hv 0⟩⟩
  by_cases h1 : Q[p] = v 1
  · exact Or.inr ⟨2, 0, 1, T ++ Q.reverse, v 2, v 0, isThroughPath_of_path hF
      (by decide) (by decide) (by decide) (hT.append hQ.reverse
        (by simpa using hTQ) (by simpa [← h1] using hcross))
      (List.forall_mem_append.mpr ⟨hTF, by simpa using hQF⟩) (hv 2) (hv 0)
      ⟨v 1, List.mem_append_right _ (List.mem_reverse.mpr h1Q), hv 1⟩⟩
  have hpT : Q[p] ∉ T := fun h => hTQ _ h hpQ
  have hP : ∀ i,
      IsPathFrom G (![Q.take (p + 1), (Q.drop p).reverse, T ++ [Q[p]]] i) (v i) Q[p] := by
    intro i
    fin_cases i
    · exact hQ.take_succ hp
    · exact (hQ.drop hp).reverse
    · exact hT.concat ((hcross y hyT _ hpQ).mpr ⟨rfl, rfl⟩).symm hpT
        fun x hx hxy h => hxy ((hcross x hx _ hpQ).mp h.symm).1
  have hPF : ∀ i, ∀ w ∈ ![Q.take (p + 1), (Q.drop p).reverse, T ++ [Q[p]]] i, w ∈ F := by
    intro i
    fin_cases i
    · exact fun w hw => hQF w (List.mem_of_mem_take hw)
    · exact fun w hw => hQF w (List.mem_of_mem_drop (List.mem_reverse.mp hw))
    · exact List.forall_mem_append.mpr ⟨hTF, by simpa using hQF _ hpQ⟩
  -- a vertex of `Q` and a vertex of `T` other than the centre
  have hleg : ∀ a ∈ Q, ∀ b ∈ T ++ [Q[p]], a ≠ Q[p] → b ≠ Q[p] → a ≠ b ∧ ¬ G.Adj a b := by
    intro a ha b hb hap hbp
    have hbT : b ∈ T := (List.mem_append.mp hb).resolve_right (by simpa using hbp)
    exact ⟨fun h => hTQ b hbT (h ▸ ha), fun h => hap ((hcross b hbT a ha).mp h.symm).2⟩
  have hPP : ∀ i j : Fin 3, i ≠ j → ∀ a ∈ ![Q.take (p + 1), (Q.drop p).reverse, T ++ [Q[p]]] i,
      ∀ b ∈ ![Q.take (p + 1), (Q.drop p).reverse, T ++ [Q[p]]] j, a ≠ Q[p] → b ≠ Q[p] →
        a ≠ b ∧ ¬ G.Adj a b := by
    refine fin3_pairs (fun i j h a ha b hb hap hbp => (h b hb a ha hbp hap).imp Ne.symm
      fun h h' => h h'.symm) ?_ ?_ ?_
    · intro a ha b hb hap hbp
      obtain ⟨m, hm, hmp, rfl⟩ := mem_take_succ_iff_exists_getElem.mp ha
      obtain ⟨n, hn, hpn, rfl⟩ := mem_drop_iff_exists_le_getElem.mp (List.mem_reverse.mp hb)
      have hmp' : m ≠ p := fun h => hap (getElem_congr_idx h)
      have hnp' : n ≠ p := fun h => hbp (getElem_congr_idx h)
      rw [Ne, hQ.nodup.getElem_inj_iff, hQ.adj_iff hm hn]
      omega
    · exact fun a ha => hleg a (List.mem_of_mem_take ha)
    · exact fun a ha => hleg a (List.mem_of_mem_drop (List.mem_reverse.mp ha))
  have hne : ∀ i, Q[p] ≠ v i := by
    intro i
    fin_cases i
    exacts [h0, h1, fun h => hTQ _ h2T (h ▸ hpQ)]
  exact Or.inl ⟨v, Q[p], _, hv, eq_of_legs hF hv hP hPF (fun _ _ _ => Or.inl rfl)
    fun i j hij h => (hPP i j hij _ (hP i).ends_mem.1 _ h (hne i).symm (hne i).symm).1
      rfl, hne, hP, hPF, hPP⟩

/-- The case where `y` has exactly the two neighbours `Q[p]` and `Q[p + 1]` on `Q`. Then `F` is a
triangle with legs, and the triangle is `{Q[p], Q[p + 1], y}`. -/
private theorem exists_triangleLegs (hF : IsMinimalConnector G F N)
    {v : Fin 3 → V} (hv : ∀ i, v i ∈ N i) {Q T : List V} {y : V} (hQ : IsPathFrom G Q (v 0) (v 1))
    (hQF : ∀ w ∈ Q, w ∈ F) (hT : IsPathFrom G T (v 2) y) (hTF : ∀ w ∈ T, w ∈ F)
    (hTQ : ∀ w ∈ T, w ∉ Q) {p : ℕ} (hp : p + 1 < Q.length)
    (hcross : ∀ (m : ℕ) (hm : m < Q.length), ∀ x ∈ T,
      (G.Adj Q[m] x ↔ (m = p ∨ m = p + 1) ∧ x = y)) :
    ∃ v u P, IsTriangleLegs G F N v u P := by
  have hP : ∀ i, IsPathFrom G (![Q.take (p + 1), (Q.drop (p + 1)).reverse, T] i) (v i)
      (![Q[p], Q[p + 1], y] i) := by
    intro i
    fin_cases i
    exacts [hQ.take_succ (by omega), (hQ.drop hp).reverse, hT]
  have hPF : ∀ i, ∀ w ∈ ![Q.take (p + 1), (Q.drop (p + 1)).reverse, T] i, w ∈ F := by
    intro i
    fin_cases i
    exacts [fun w hw => hQF w (List.mem_of_mem_take hw),
      fun w hw => hQF w (List.mem_of_mem_drop (List.mem_reverse.mp hw)), hTF]
  have hne : ∀ i j : Fin 3, i ≠ j → ∀ a ∈ ![Q.take (p + 1), (Q.drop (p + 1)).reverse, T] i,
      ∀ b ∈ ![Q.take (p + 1), (Q.drop (p + 1)).reverse, T] j, a ≠ b := by
    refine fin3_pairs (fun i j h a ha b hb => (h b hb a ha).symm) ?_ ?_ ?_
    · intro a ha b hb
      obtain ⟨m, hm, hmp, rfl⟩ := mem_take_succ_iff_exists_getElem.mp ha
      obtain ⟨n, hn, hpn, rfl⟩ := mem_drop_iff_exists_le_getElem.mp (List.mem_reverse.mp hb)
      rw [Ne, hQ.nodup.getElem_inj_iff]
      omega
    · exact fun a ha b hb h => hTQ b hb (h ▸ List.mem_of_mem_take ha)
    · exact fun a ha b hb h => hTQ b hb (h ▸ List.mem_of_mem_drop (List.mem_reverse.mp ha))
  have hadj : ∀ i j : Fin 3, i ≠ j → ∀ a ∈ ![Q.take (p + 1), (Q.drop (p + 1)).reverse, T] i,
      ∀ b ∈ ![Q.take (p + 1), (Q.drop (p + 1)).reverse, T] j,
        (G.Adj a b ↔ a = ![Q[p], Q[p + 1], y] i ∧ b = ![Q[p], Q[p + 1], y] j) := by
    refine fin3_pairs (fun i j h a ha b hb => (G.adj_comm a b).trans
      ((h b hb a ha).trans and_comm)) ?_ ?_ ?_
    · intro a ha b hb
      obtain ⟨m, hm, hmp, rfl⟩ := mem_take_succ_iff_exists_getElem.mp ha
      obtain ⟨n, hn, hpn, rfl⟩ := mem_drop_iff_exists_le_getElem.mp (List.mem_reverse.mp hb)
      simp only [Matrix.cons_val, hQ.nodup.getElem_inj_iff, hQ.adj_iff hm hn]
      omega
    · intro a ha b hb
      obtain ⟨m, hm, hmp, rfl⟩ := mem_take_succ_iff_exists_getElem.mp ha
      simp only [Matrix.cons_val, hQ.nodup.getElem_inj_iff, hcross m hm b hb]
      exact and_congr_left' (by omega)
    · intro a ha b hb
      obtain ⟨n, hn, hpn, rfl⟩ := mem_drop_iff_exists_le_getElem.mp (List.mem_reverse.mp ha)
      simp only [Matrix.cons_val, hQ.nodup.getElem_inj_iff, hcross n hn b hb]
      exact and_congr_left' (by omega)
  have hends i := (hP i).ends_mem
  exact ⟨v, _, _, hv, eq_of_legs hF hv hP hPF
    (fun i j hij => Or.inr ((hadj i j hij _ (hends i).2 _ (hends j).2).mpr ⟨rfl, rfl⟩))
    fun i j hij h => hne i j hij _ (hends i).1 _ h rfl, hP, hPF, hne, hadj⟩

/-- Let `F` be connected, `S` a nonempty subset of `F`, and `x ∈ F` outside `S`. Then there is a
path from `x` to some `y` in `F` that avoids `S`, and `y` is its only vertex with a neighbour in
`S`. -/
private theorem exists_path_to_first_neighbour {V : Type*} {G : SimpleGraph V} {F S : Set V} {x : V}
    (hF : ConnectedSet G F) (hS : S.Nonempty) (hSF : S ⊆ F) (hxF : x ∈ F) (hxS : x ∉ S) :
    ∃ (T : List V) (y : V), IsPathFrom G T x y ∧ (∀ w ∈ T, w ∈ F) ∧ (∀ w ∈ T, w ∉ S) ∧
      ∀ w ∈ T, ((∃ z ∈ S, G.Adj w z) ↔ w = y) := by
  obtain ⟨s, hs⟩ := hS
  obtain ⟨c, hc, hcS⟩ := ((hF.reachableIn subset_rfl hxF (hSF hs)).sdiff_or_exists_adj
    hxS).resolve_left fun h => h.mem_right.2 hs
  obtain ⟨P, hP, hPF⟩ := hc.exists_isPathFrom
  obtain ⟨T, y, hTP, hT, hy⟩ := hP.exists_prefix_to_first (Q := fun w => ∃ z ∈ S, G.Adj w z)
    ⟨c, hP.ends_mem.2, hcS⟩
  exact ⟨T, y, hT, fun w hw => (hPF w (hTP.subset hw)).1, fun w hw => (hPF w (hTP.subset hw)).2, hy⟩

/-- Let `F` be connected, meet each of `N 0, N 1, N 2`, and contain no vertex that lies in two of
them. If no connected subset of `F` with fewer vertices meets all three sets, then `F` is a spider,
a triangle with legs, or a through-path. -/
theorem spider_or_triangleLegs_or_throughPath
    {V : Type*} [Finite V] {G : SimpleGraph V} {F : Set V} {N : Fin 3 → Set V}
    (hFconn : ConnectedSet G F)
    (hmeet : ∀ i : Fin 3, ∃ f ∈ F, f ∈ N i)
    (hsep : ∀ w ∈ F, ∀ i j : Fin 3, i ≠ j → ¬ (w ∈ N i ∧ w ∈ N j))
    (hmin : ∀ S : Set V, S ⊆ F → ConnectedSet G S →
      (∀ i : Fin 3, ∃ f ∈ S, f ∈ N i) → F.ncard ≤ S.ncard) :
    (∃ v : Fin 3 → V, ∃ u : V, ∃ P : Fin 3 → List V, IsSpider G F N v u P) ∨
    (∃ v u : Fin 3 → V, ∃ P : Fin 3 → List V, IsTriangleLegs G F N v u P) ∨
    (∃ i j k : Fin 3, ∃ P : List V, ∃ a b : V, IsThroughPath G F N i j k P a b) := by
  have hF : IsMinimalConnector G F N :=
    ⟨hmeet, hsep, fun S hSF hS hSN => Set.eq_of_subset_of_ncard_le hSF (hmin S hSF hS hSN)⟩
  choose v hvF hv using hmeet
  -- take a path `Q` from `v 0` to `v 1`
  obtain ⟨Q, hQ, hQF⟩ := hFconn.exists_isPathFrom (hvF 0) (hvF 1)
  obtain ⟨h0Q, h1Q⟩ := hQ.ends_mem
  by_cases h2Q : v 2 ∈ Q
  · exact Or.inr (Or.inr ⟨0, 1, 2, Q, v 0, v 1, isThroughPath_of_path hF (by decide)
      (by decide) (by decide) hQ hQF (hv 0) (hv 1) ⟨v 2, h2Q, hv 2⟩⟩)
  -- take a path `T` from `v 2` to the first vertex `y` with a neighbour on `Q`
  obtain ⟨T, y, hT, hTF, hTQ, hnbr⟩ :=
    exists_path_to_first_neighbour (S := {w | w ∈ Q}) hFconn ⟨_, h0Q⟩ hQF (hvF 2) h2Q
  obtain ⟨h2T, hyT⟩ := hT.ends_mem
  -- the first neighbour `Q[p]` and the last neighbour `Q[q]` of `y` on `Q`
  have hyQ := (hnbr y hyT).mpr rfl
  obtain ⟨p, ⟨hp, hyp⟩, hpmin⟩ := exists_isLeast_positions hyQ
  obtain ⟨q, ⟨hq, hyq⟩, hqmax⟩ := exists_isGreatest_positions hyQ
  have hpq := hpmin ⟨hq, hyq⟩
  -- these positions are equal or consecutive, since otherwise `F` without `Q[p + 1]` contains a
  -- smaller set
  have hqp : q ≤ p + 1 := by
    by_contra hlt
    have hTq : ConnectedSet G ({w | w ∈ T} ∪ {w | w ∈ Q.drop q}) :=
      hT.isPathList.connectedSet_setOf_mem.union (hQ.drop hq).isPathList.connectedSet_setOf_mem
        (Or.inr ⟨y, hyT, _, (hQ.drop hq).ends_mem.1, hyq⟩)
    have h := hF.eq_of_subset ({w | w ∈ Q.take (p + 1)} ∪ ({w | w ∈ T} ∪ {w | w ∈ Q.drop q}))
      (Set.union_subset (fun w hw => hQF w (List.mem_of_mem_take hw))
        (Set.union_subset hTF fun w hw => hQF w (List.mem_of_mem_drop hw)))
      (ConnectedSet.union (hQ.take_succ hp).isPathList.connectedSet_setOf_mem hTq
        (Or.inr ⟨_, (hQ.take_succ hp).ends_mem.2, y, Or.inl hyT,
          hyp.symm⟩)) fun i => by
        fin_cases i
        exacts [⟨v 0, Or.inl (hQ.take_succ hp).ends_mem.1, hv 0⟩,
          ⟨v 1, Or.inr (Or.inr (hQ.drop hq).ends_mem.2), hv 1⟩, ⟨v 2, Or.inr (Or.inl h2T), hv 2⟩]
    have hmem : Q[p + 1]'(by omega) ∈ F := hQF _ (List.getElem_mem _)
    rw [← h] at hmem
    rcases hmem with h | h | h
    · obtain ⟨m, hm, hmp, he⟩ := mem_take_succ_iff_exists_getElem.mp h
      have := hQ.nodup.getElem_inj_iff.mp he
      omega
    · exact hTQ _ h (List.getElem_mem _)
    · obtain ⟨m, hm, hqm, he⟩ := mem_drop_iff_exists_le_getElem.mp h
      have := hQ.nodup.getElem_inj_iff.mp he
      omega
  rcases (by omega : q = p ∨ q = p + 1) with rfl | rfl
  · -- the vertex `y` has one neighbour on `Q`
    refine (spider_or_throughPath hF hv hQ hQF hT hTF hTQ hp
      fun x hx z hz => ⟨fun h => ?_, ?_⟩).imp_right Or.inr
    · obtain rfl := (hnbr x hx).mp ⟨z, hz, h⟩
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hz
      exact ⟨rfl, getElem_congr_idx (le_antisymm (hqmax ⟨hm, h⟩) (hpmin ⟨hm, h⟩))⟩
    · rintro ⟨rfl, rfl⟩
      exact hyp
  · -- the vertex `y` has two consecutive neighbours on `Q`
    refine Or.inr (Or.inl (exists_triangleLegs hF hv hQ hQF hT hTF hTQ hq
      fun m hm x hx => ⟨fun h => ?_, ?_⟩))
    · obtain rfl := (hnbr x hx).mp ⟨_, List.getElem_mem hm, h.symm⟩
      have := hpmin ⟨hm, h.symm⟩
      have := hqmax ⟨hm, h.symm⟩
      exact ⟨by omega, rfl⟩
    · rintro ⟨rfl | rfl, rfl⟩
      exacts [hyp.symm, hyq.symm]

end PaperLib.PerfectGraph
