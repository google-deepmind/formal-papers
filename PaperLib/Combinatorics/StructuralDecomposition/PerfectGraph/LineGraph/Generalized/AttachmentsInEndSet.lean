/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Neighbourhood
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.BalancedOfVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.BalancedTransfer
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.FourSets
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A component attached inside one end set

Let `(S, N)` be a `J`-strip system in a Berge graph, where `J` is 3-connected. Let `F` be a nonempty
connected set outside the system whose attachments in the system all lie in `N v` for one vertex `v`
of `J`, and which has no neighbours outside `F ∪ N v`. This file shows that `G` admits a balanced
skew partition. Let `u₁` be a neighbour of `v`, and let `Y` be the part of `N v` in the strip `S v
u₁`. Choose `n₁` in the end set at `u₁` of another strip `S u₁ w`, and `n₂` in the end set at `v` of
a third strip `S v u₂`, where `u₁w` and `vu₂` have no common end. The set `K` made of `n₁` and the
vertices of `S v u₁` outside `N v` is connected, every vertex of `Y` has a neighbour in `K`, and
`n₂` has no neighbour in `K`. This makes the pair `(K, Y)` balanced, so `(F, Y)` is balanced too,
and the result on building skew partitions gives a balanced skew partition.

## Main results

* `admitsBalancedSkewPartition_of_attachments_in_N`: the balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
  {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}

/-! ## Two small utilities -/

/-- A finite set with at least three elements has a member different from any two given elements. -/
theorem exists_mem_ne_two {α : Type*} [Finite α] {s : Set α} (hs : 3 ≤ s.ncard) (a b : α) :
    ∃ x ∈ s, x ≠ a ∧ x ≠ b := by
  by_contra hcon
  push Not at hcon
  have hsub : s ⊆ ({a, b} : Set α) := by
    intro x hx
    rcases eq_or_ne x a with rfl | hxa
    · exact Or.inl rfl
    · exact Or.inr (hcon x hx hxa)
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : ({a, b} : Set α).ncard ≤ 2 := by
    have h3 := Set.ncard_insert_le a ({b} : Set α)
    rw [Set.ncard_singleton] at h3
    omega
  omega

omit [Fintype V] [DecidableEq V] in
/-- Reachability inside an induced subgraph is monotone in the vertex set. -/
private theorem reachable_mono {A B : Set V} (hAB : A ⊆ B) {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    (hr : (G.induce A).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    (G.induce B).Reachable ⟨x, hAB hx⟩ ⟨y, hAB hy⟩ := by
  obtain ⟨p⟩ := hr
  exact ⟨SimpleGraph.Walk.map
    (⟨fun z => ⟨z.1, hAB z.2⟩, fun {_ _} hab => hab⟩ : (G.induce A) →g (G.induce B)) p⟩

/-! ## Attachments inside one end set -/

omit [Fintype U] [DecidableEq V] [Fintype V] in
/-- A `vu₁`-rung splits as `a :: l` where `a` is its unique vertex in `N v`, `l` is connected in
`K = {n₁} ∪ (S v u₁ \ stripSystemNuv S N v u₁)`, and `n₁` is adjacent to the `u₁`-end. -/
private theorem vu_rung_decomposition (h : IsJStripSystem G J S N)
    {v u₁ w : U} (hvu₁ : J.Adj v u₁) (hu₁w : J.Adj u₁ w) (hwv : w ≠ v)
    {n₁ : V} (hn₁N : n₁ ∈ N u₁) (hn₁S : n₁ ∈ S u₁ w)
    (R : List V) (hR : IsUVRung G J S N v u₁ R) :
    let K : Set V := {n₁} ∪ (S v u₁ \ stripSystemNuv S N v u₁)
    ∃ (a : V) (l : List V), R = a :: l ∧ (∀ y ∈ R, (y ∈ N v ↔ y = a)) ∧
      (∀ y ∈ l, y ∈ K) ∧ ConnectedSet G {y : V | y ∈ l} ∧
      (l ≠ [] → ∃ z ∈ l, G.Adj n₁ z) ∧ (l = [] → G.Adj n₁ a) ∧
      (∀ b : V, ∀ l' : List V, l = b :: l' → G.Adj a b) := by
  let K : Set V := {n₁} ∪ (S v u₁ \ stripSystemNuv S N v u₁)
  have hSsymm : S v u₁ = S u₁ v := strip_symm h hvu₁
  have hn₁compl : ∀ z, z ∈ N u₁ → z ∈ S u₁ v → G.Adj n₁ z := fun z hzN hzS =>
    stripSystemNuv_complete h hu₁w hvu₁.symm hwv ⟨hn₁N, hn₁S⟩ ⟨hzN, hzS⟩
  obtain ⟨-, s, t, ⟨hpl, hhead, hlast⟩, hsub, hs, ht⟩ := hR
  obtain ⟨a, l, rfl⟩ : ∃ a l, R = a :: l := by
    cases R with
    | nil => exact absurd hhead (by simp)
    | cons a l => exact ⟨a, l, rfl⟩
  have has : a = s := by simpa using hhead
  subst has
  have hlK : ∀ y ∈ l, y ∈ K := by
    intro y hy
    have hyR : y ∈ a :: l := List.mem_cons_of_mem _ hy
    have hya : y ≠ a := fun hc => (List.nodup_cons.mp hpl.nodup).1 (hc ▸ hy)
    have hyNv : y ∉ N v := fun hc => hya ((hs y hyR).mp hc)
    exact Or.inr ⟨hsub y hyR, fun hc => hyNv hc.1⟩
  have hlconn : ConnectedSet G {y : V | y ∈ l} := by
    refine connectedSet_of_consecutive_adj l fun i hi => ?_
    have hi' : (i + 1) + 1 < (a :: l).length := by simp only [List.length_cons]; omega
    simpa using path_adj_succ hpl hi'
  have htmem : t ∈ a :: l := List.mem_of_getLast? hlast
  have htadj : G.Adj n₁ t := hn₁compl t ((ht t htmem).mpr rfl) (hSsymm ▸ hsub t htmem)
  refine ⟨a, l, rfl, hs, hlK, hlconn, ?_, ?_, ?_⟩
  · intro hlne
    refine ⟨t, ?_, htadj⟩
    cases l with
    | nil => exact absurd rfl hlne
    | cons b l' => rw [List.getLast?_cons_cons] at hlast; exact List.mem_of_getLast? hlast
  · intro hlnil
    subst hlnil
    have hta : t = a := by simpa using hlast.symm
    exact hta ▸ htadj
  · rintro b l' rfl
    simpa using path_adj_succ hpl (show (0 : ℕ) + 1 < (a :: b :: l').length by simp)

omit [Fintype U] [DecidableEq V] [Fintype V] in
/-- The set `K = {n₁} ∪ (S v u₁ \ Y)` is connected inside `stripSystemVertices J S`, misses `N v`,
covers every vertex of `Y = stripSystemNuv S N v u₁` by an edge, and forms a balanced pair `(K, Y)`
witnessed by `n₂`. -/
private theorem connected_and_balanced_strip_complement [Finite V]
    (hG : IsBerge G) (h : IsJStripSystem G J S N)
    {v u₁ u₂ w : U} (hvu₁ : J.Adj v u₁) (hvu₂ : J.Adj v u₂) (hu₂u₁ : u₂ ≠ u₁)
    (hu₁w : J.Adj u₁ w) (hwv : w ≠ v)
    {n₁ n₂ : V} (hn₁N : n₁ ∈ N u₁) (hn₁S : n₁ ∈ S u₁ w)
    (hn₂N : n₂ ∈ N v) (hn₂S : n₂ ∈ S v u₂) (hn₁n₂ : ¬ G.Adj n₁ n₂) :
    let Y : Set V := stripSystemNuv S N v u₁
    let K : Set V := {n₁} ∪ (S v u₁ \ Y)
    K ⊆ stripSystemVertices J S ∧ (∀ x ∈ K, x ∉ N v) ∧ ConnectedSet G K ∧
      (∀ y ∈ Y, ∃ x ∈ K, G.Adj y x) ∧ Balanced G K Y ∧ n₂ ∉ S v u₁ := by
  have := Fintype.ofFinite V
  classical
  let Y : Set V := stripSystemNuv S N v u₁
  let K : Set V := {n₁} ∪ (S v u₁ \ Y)
  have hn₁K : n₁ ∈ K := Or.inl rfl
  have hSu₁wNv : ∀ x ∈ S u₁ w, x ∉ N v := fun x hx hxN => by
    have := strip_inter_N_eq_empty h hu₁w hvu₁.symm.ne.symm hwv.symm
    rw [Set.eq_empty_iff_forall_notMem] at this
    exact this x ⟨hx, hxN⟩
  have hKsub : K ⊆ stripSystemVertices J S := by
    rintro x (rfl | hx)
    · exact strip_subset_vertices hu₁w hn₁S
    · exact strip_subset_vertices hvu₁ hx.1
  have hKNv : ∀ x ∈ K, x ∉ N v := by
    rintro x (rfl | hx)
    · exact hSu₁wNv x hn₁S
    · exact fun hxN => hx.2 ⟨hxN, hx.1⟩
  have hKconn : ConnectedSet G K := by
    have key : ∀ x, ∀ hx : x ∈ K, (G.induce K).Reachable ⟨x, hx⟩ ⟨n₁, hn₁K⟩ := by
      intro x hx
      rcases hx with rfl | hx2
      · exact SimpleGraph.Reachable.refl _
      · obtain ⟨R, hR, hxR⟩ := exists_uvRung_of_mem_strip h hvu₁ hx2.1
        obtain ⟨a, l, rfl, hs, hlK, hlconn, hlz, -, -⟩ :=
          vu_rung_decomposition h hvu₁ hu₁w hwv hn₁N hn₁S R hR
        have hxa : x ≠ a := fun hc => hx2.2 ⟨(hs x hxR).mpr hc, hx2.1⟩
        have hxl : x ∈ l := (List.mem_cons.mp hxR).resolve_left hxa
        obtain ⟨z, hzl, hzadj⟩ := hlz (List.ne_nil_of_mem hxl)
        exact (reachable_mono (A := {y : V | y ∈ l}) (fun y hy => hlK y hy) hxl hzl
          (hlconn ⟨x, hxl⟩ ⟨z, hzl⟩)).trans
          (SimpleGraph.Adj.reachable (show (G.induce K).Adj ⟨z, hlK z hzl⟩ ⟨n₁, hn₁K⟩ from
            hzadj.symm))
    intro p q; exact (key p.1 p.2).trans (key q.1 q.2).symm
  have hYnbr : ∀ y ∈ Y, ∃ x ∈ K, G.Adj y x := by
    intro y hy
    obtain ⟨R, hR, hyR⟩ := exists_uvRung_of_mem_strip h hvu₁ hy.2
    obtain ⟨a, l, rfl, hs, hlK, -, -, hnil, hcons⟩ :=
      vu_rung_decomposition h hvu₁ hu₁w hwv hn₁N hn₁S R hR
    have hya : y = a := (hs y hyR).mp hy.1
    subst hya
    cases l with
    | nil => exact ⟨n₁, hn₁K, (hnil rfl).symm⟩
    | cons b l' => exact ⟨b, hlK b List.mem_cons_self, hcons b l' rfl⟩
  have hn₂notS : n₂ ∉ S v u₁ := fun hc => by
    have hne : s(v, u₂) ≠ s(v, u₁) := fun hcon =>
      (Sym2.eq_iff.mp hcon).elim (fun ⟨_, h2⟩ => hu₂u₁ h2) (fun ⟨h1, _⟩ => hvu₁.ne h1)
    exact (Set.disjoint_left.mp (strip_disjoint h hvu₂ hvu₁ hne) hn₂S) hc
  have hn₂notin : n₂ ∉ K ∪ Y := by
    rintro ((h1 | hc) | hc)
    · exact hSu₁wNv n₁ hn₁S (h1 ▸ hn₂N)
    · exact hn₂notS hc.1
    · exact hn₂notS hc.2
  have hn₂anti : VertexAnticomplete G n₂ K := by
    rintro x (rfl | hx2) hadj
    · exact hn₁n₂ hadj.symm
    · exact hx2.2 ⟨(mem_N_of_adj h hvu₁ hvu₂ hu₂u₁.symm hx2.1 hn₂S hadj.symm).1, hx2.1⟩
  have hn₂compl : VertexComplete G n₂ Y := fun y hy =>
    stripSystemNuv_complete h hvu₂ hvu₁ hu₂u₁ ⟨hn₂N, hn₂S⟩ hy
  exact ⟨hKsub, hKNv, hKconn, hYnbr,
    balanced_of_complete_anticomplete_vertex G hG K Y n₂ hn₂notin hn₂compl hn₂anti, hn₂notS⟩

omit [Fintype U] [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with a `J`-strip system `(S, N)`, where `J` is 3-connected. Let `F` be a
nonempty connected set disjoint from the system, whose attachments in the system lie in `N v`, and
suppose `F` is anticomplete to the vertices outside `F ∪ N v`. Then `G` admits a balanced skew
partition. -/
theorem admitsBalancedSkewPartition_of_attachments_in_N [Finite U] [Finite V]
    (hG : IsBerge G) (hJ : IsKConnected J 3) (h : IsJStripSystem G J S N)
    {F : Set V} {v : U}
    (hFne : F.Nonempty)
    (hFdisj : Disjoint F (stripSystemVertices J S))
    (hFattach : attachments G F (stripSystemVertices J S) ⊆ N v)
    (hFsep : G.IsAntiCompleteBetween F ((F ∪ N v)ᶜ)) :
    AdmitsBalancedSkewPartition G := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  have hFdisj' : ∀ x ∈ F, x ∉ stripSystemVertices J S := fun x hx => Set.disjoint_left.mp hFdisj hx
  have hNv : N v ⊆ stripSystemVertices J S := N_subset_vertices h v
  have hdegv : 3 ≤ (J.neighborSet v).ncard := three_le_degree_of_three_connected J hJ v
  obtain ⟨u₁, hu₁, -⟩ := Set.exists_ne_of_one_lt_ncard (s := J.neighborSet v) (by omega) v
  obtain ⟨u₂, hu₂, hu₂u₁⟩ := Set.exists_ne_of_one_lt_ncard (s := J.neighborSet v) (by omega) u₁
  have hvu₁ : J.Adj v u₁ := hu₁
  have hvu₂ : J.Adj v u₂ := hu₂
  have hdegu₁ : 3 ≤ (J.neighborSet u₁).ncard := three_le_degree_of_three_connected J hJ u₁
  obtain ⟨w, hw, hwv, hwu₂⟩ := exists_mem_ne_two hdegu₁ v u₂
  have hu₁w : J.Adj u₁ w := hw
  obtain ⟨n₁, hn₁N, hn₁S⟩ := stripSystemNuv_nonempty h hu₁w
  obtain ⟨n₂, hn₂N, hn₂S⟩ := stripSystemNuv_nonempty h hvu₂
  have hnodup : [u₁, w, v, u₂].Nodup := by
    have h1 : u₁ ≠ w := hu₁w.ne; have h2 : u₁ ≠ v := hvu₁.symm.ne
    have h3 : u₁ ≠ u₂ := hu₂u₁.symm; have h6 : v ≠ u₂ := hvu₂.ne
    simp [h1, h2, h3, hwv, hwu₂, h6]
  have hn₁n₂ : ¬ G.Adj n₁ n₂ := not_adj_of_disjoint_edges h hu₁w hvu₂ hnodup hn₁S hn₂S
  let Y : Set V := stripSystemNuv S N v u₁
  let K : Set V := {n₁} ∪ (S v u₁ \ Y)
  obtain ⟨hKsub, hKNv, hKconn, hYnbr, hbalK, hn₂notS⟩ :=
    connected_and_balanced_strip_complement hG h hvu₁ hvu₂ hu₂u₁ hu₁w hwv hn₁N hn₁S hn₂N hn₂S hn₁n₂
  have hKF : G.IsAntiCompleteBetween K F := fun x hx f hf hadj =>
    hKNv x hx (hFattach ⟨hKsub hx, f, hf, hadj⟩)
  have hFcompl : F ⊆ (K ∪ Y)ᶜ := fun f hf hc =>
    hc.elim (fun h1 => hFdisj' f hf (hKsub h1)) (fun h2 => hFdisj' f hf (hNv h2.1))
  have hbalF : Balanced G F Y :=
    (balanced_transfer G hG K Y hbalK F hFcompl).1 hKconn hYnbr hKF
  have hXY : G.IsCompleteBetween (N v \ Y) Y := by
    intro x hx y hy
    obtain ⟨w', hvw', hxw'⟩ := mem_Nuv_of_mem_N h hx.1
    have hw'u₁ : w' ≠ u₁ := by rintro rfl; exact hx.2 hxw'
    exact stripSystemNuv_complete h hvw' hvu₁ hw'u₁ hxw' hy
  have hn₂X : n₂ ∈ N v \ Y := ⟨hn₂N, fun hc => hn₂notS hc.2⟩
  obtain ⟨y₀, hy₀Y⟩ := stripSystemNuv_nonempty h hvu₁
  obtain ⟨z₀, hz₀V, hz₀N⟩ := exists_mem_not_mem_N hJ h v
  have hz₀ : z₀ ∈ ((F ∪ N v)ᶜ : Set V) := fun hc =>
    hc.elim (fun h1 => hFdisj' z₀ h1 hz₀V) (fun h2 => hz₀N h2)
  refine balancedSkewPartition_of_four_sets G hG (N v \ Y) Y F ((F ∪ N v)ᶜ)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨n₂, hn₂X⟩ ⟨y₀, hy₀Y⟩ hFne ⟨z₀, hz₀⟩ hFsep hXY (Or.inr (Or.inr hbalF))
  · ext z
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_univ, iff_true]
    by_cases hz : z ∈ F
    · tauto
    · by_cases hz2 : z ∈ N v
      · by_cases hz3 : z ∈ Y <;> tauto
      · tauto
  · exact Set.disjoint_left.mpr (fun _ hx hxY => hx.2 hxY)
  · exact Set.disjoint_left.mpr (fun x hx hxF => hFdisj' x hxF (hNv hx.1))
  · exact Set.disjoint_left.mpr (fun _ hx hxR => hxR (Or.inr hx.1))
  · exact Set.disjoint_left.mpr (fun x hx hxF => hFdisj' x hxF (hNv hx.1))
  · exact Set.disjoint_left.mpr (fun _ hx hxR => hxR (Or.inr hx.1))
  · exact Set.disjoint_left.mpr (fun _ hx hxR => hxR (Or.inl hx))

end PaperLib.PerfectGraph
