/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedOfVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedTransfer
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.FourSets
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A component attached only to the `A`-sets

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
This file treats a component `F` outside the hyperprism whose attachments all lie in `A₀ ∪ A₁ ∪ A₂`.
Then removing the `A`-sets separates `F`, and the results on balanced skew partitions show that `G`
admits a balanced skew partition.

## Main results

* `admitsBalancedSkewPartition_of_attachments_subset_A`: the balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A B C : Fin 3 → Set V}

private theorem dl {X Y : Set V} (h : Disjoint X Y) {x : V} (hx : x ∈ X) : x ∉ Y :=
  Set.disjoint_left.mp h hx

/-! ### Connectivity through a hub -/

private theorem reach_mono {S X : Set V} (hSX : S ⊆ X) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hr : (G.induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    (G.induce X).Reachable ⟨x, hSX hx⟩ ⟨y, hSX hy⟩ := by
  obtain ⟨p⟩ := hr
  exact ⟨SimpleGraph.Walk.map
    (⟨fun z => ⟨z.1, hSX z.2⟩, fun {_ _} hab => hab⟩ : (G.induce S) →g (G.induce X)) p⟩

/-- A set is connected as soon as every one of its vertices lies in a connected subset that
also contains one fixed *hub* vertex. -/
private theorem connectedSet_of_hub {X : Set V} {b : V} (hbX : b ∈ X)
    (h : ∀ w ∈ X, ∃ S : Set V, S ⊆ X ∧ ConnectedSet G S ∧ w ∈ S ∧ b ∈ S) :
    ConnectedSet G X := by
  have key : ∀ u : ↥X, (G.induce X).Reachable u ⟨b, hbX⟩ := by
    rintro ⟨u, hu⟩
    obtain ⟨S, hSX, hS, hwS, hbS⟩ := h u hu
    exact reach_mono hSX hwS hbS (hS ⟨u, hwS⟩ ⟨b, hbS⟩)
  intro u v
  exact (key u).trans (key v).symm

private theorem connectedSet_singleton (G : SimpleGraph V) (v : V) :
    ConnectedSet G ({v} : Set V) := by
  intro a b
  exact (Subtype.ext (a.2.trans b.2.symm) ▸ SimpleGraph.Reachable.refl a)

/-! ### Connectivity of one side with an opposite hub -/

/-- The set `B i ∪ C i ∪ {b}` is connected whenever `b ∈ B j` with `j ≠ i`: `b` is complete to
`B i`, and each vertex of `C i` reaches `B i` along a suffix of an `i`-rung. -/
private theorem connectedSet_side (hH : IsHyperprism G A B C) {i j : Fin 3} (hji : j ≠ i)
    {b : V} (hb : b ∈ B j) :
    ConnectedSet G (B i ∪ C i ∪ ({b} : Set V)) := by
  have ⟨_, _, hDisjAC, hDisjBC, _⟩ := hH
  refine connectedSet_of_hub (Or.inr rfl) ?_
  rintro w ((hw | hw) | rfl)
  · -- `w ∈ B i`: the edge `w b` connects `w` to the hub.
    have hadj : G.Adj w b := complete_B hH (Ne.symm hji) hw hb
    refine ⟨{v : V | v ∈ [w, b]}, ?_,
      connectedSet_setOf_mem_of_isPathList (isPathList_pair hadj),
      List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
    intro z hz
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact Or.inl (Or.inl hw)
    · exact Or.inr rfl
  · -- `w ∈ C i`: take the suffix of an `i`-rung from `w` to its `B`-end, together with `b`.
    obtain ⟨p, x, y, hp, hwp⟩ := exists_isRungFrom_mem hH i (Or.inr hw)
    have ⟨hxA, hyB, hpath, hpC⟩ := hp
    have ⟨hpPath, _, hpLast⟩ := hpath
    have hwx : w ≠ x := fun h => dl (hDisjAC i i) hxA (h ▸ hw)
    have hwy : w ≠ y := fun h => dl (hDisjBC i i) hyB (h ▸ hw)
    have hwint : w ∈ interior p :=
      (mem_interior_iff_of_pathFrom hpath).mpr ⟨hwp, hwx, hwy⟩
    obtain ⟨k, hk, hk1, hk2, hkw⟩ := exists_getElem_of_mem_interior hpPath hwint
    have hpos : 0 < p.length := by omega
    have hlast : p[p.length - 1]'(by omega) = y := getElem_last_of_getLast? hpLast hpos
    have hkl : k < p.length - 1 := by omega
    have hjl : p.length - 1 < p.length := by omega
    have hQ : IsPathFrom G ((p.drop k).take (p.length - 1 - k + 1))
        (p[k]'(by omega)) (p[p.length - 1]'hjl) :=
      isPathFrom_slice hpPath hkl hjl
    have hmemQ : ∀ z ∈ (p.drop k).take (p.length - 1 - k + 1), z ∈ B i ∪ C i := by
      intro z hz
      obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_slice_iff p (le_of_lt hkl) hjl).mp hz
      rcases eq_or_lt_of_le hm2 with rfl | hlt
      · exact Or.inl (hlast ▸ hyB)
      · exact Or.inr (hpC _ (getElem_mem_interior hpPath hm (by omega) (by omega)))
    have hyQ : y ∈ {v : V | v ∈ (p.drop k).take (p.length - 1 - k + 1)} :=
      (mem_slice_iff p (le_of_lt hkl) hjl).mpr ⟨p.length - 1, hjl, by omega, le_rfl, hlast⟩
    refine ⟨{v : V | v ∈ (p.drop k).take (p.length - 1 - k + 1)} ∪ ({b} : Set V), ?_,
      connectedSet_union_singleton (connectedSet_setOf_mem_of_isPathList hQ.1)
        ⟨y, hyQ, complete_B hH hji hb hyB⟩, ?_, Or.inr rfl⟩
    · rintro z (hz | hz)
      · exact Or.inl (hmemQ z hz)
      · exact Or.inr hz
    · exact Or.inl ((mem_slice_iff p (le_of_lt hkl) hjl).mpr ⟨k, hk, le_rfl, by omega, hkw⟩)
  · exact ⟨({w} : Set V), fun _ hz => Or.inr hz, connectedSet_singleton G w, rfl, rfl⟩

/-! ### Attachments from `A i` to `B i ∪ C i` -/

/-- Every vertex of `A i` has a neighbour in `B i ∪ C i`, given by its successor on an `i`-rung. -/
private theorem exists_adj_mem_BC (hH : IsHyperprism G A B C) {i : Fin 3}
    {a : V} (ha : a ∈ A i) :
    ∃ d ∈ B i ∪ C i, G.Adj a d := by
  obtain ⟨p, x, y, hp, hap⟩ := exists_isRungFrom_mem hH i (Or.inl (Or.inl ha))
  have ⟨_, hyB, ⟨hpPath, hpHead, hpLast⟩, hpC⟩ := hp
  have hax : a = x := rung_eq_A hH hp hap ha
  have h2 : 2 ≤ p.length := rung_two_le_length hH hp
  have hpos : 0 < p.length := by omega
  have h1 : 1 < p.length := by omega
  have h0 : p[0]'hpos = x := getElem_zero_of_head? hpHead hpos
  have hadj : G.Adj (p[0]'hpos) (p[1]'h1) := path_adj_succ hpPath h1
  have hadja : G.Adj a (p[1]'h1) := by rw [hax, ← h0]; exact hadj
  rcases eq_or_lt_of_le h2 with hlen | hlen
  · have hlast : p[p.length - 1]'(by omega) = y := getElem_last_of_getLast? hpLast hpos
    have he : p[1]'h1 = p[p.length - 1]'(by omega) :=
      (hpPath.nodup).getElem_inj_iff.mpr (by omega)
    exact ⟨y, Or.inl hyB, by rw [← hlast, ← he]; exact hadja⟩
  · have hint : p[1]'h1 ∈ interior p := getElem_mem_interior hpPath h1 (by omega) (by omega)
    exact ⟨_, Or.inr (hpC _ hint), hadja⟩

/-! ### Balanced skew partition from `A`-attachments -/

/-- In a Berge hyperprism, for `b₂ ∈ B 1`, the pair `(B 0 ∪ C 0 ∪ {b₂}, A 0)` is balanced. -/
private theorem balanced_side_A0 (hG : IsBerge G) (hH : IsHyperprism G A B C)
    {b₂ : V} (hb₂ : b₂ ∈ B 1) :
    Balanced G (B 0 ∪ C 0 ∪ ({b₂} : Set V)) (A 0) := by
  have ⟨hNe, hDisjAB, hDisjAC, _, hDisjA, _⟩ := hH
  obtain ⟨a₃, ha₃⟩ := (hNe 2).1
  have hDdisj : Disjoint (B 0 ∪ C 0 ∪ ({b₂} : Set V)) (A 0) := by
    refine Set.disjoint_left.mpr ?_
    rintro z ((hz | hz) | rfl) hz0
    · exact dl (hDisjAB 0 0) hz0 hz
    · exact dl (hDisjAC 0 0) hz0 hz
    · exact dl (hDisjAB 0 1) hz0 hb₂
  have ha₃out : a₃ ∉ (B 0 ∪ C 0 ∪ ({b₂} : Set V)) ∪ A 0 := by
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    rintro (((h | h) | h) | hz)
    · exact notMem_strip_of_isHyperprism hH h20 (Or.inl (Or.inl ha₃)) (Or.inl (Or.inr h))
    · exact notMem_strip_of_isHyperprism hH h20 (Or.inl (Or.inl ha₃)) (Or.inr h)
    · rw [Set.mem_singleton_iff.mp h] at ha₃
      exact notMem_strip_of_isHyperprism hH h12 (Or.inl (Or.inr hb₂)) (Or.inl (Or.inl ha₃))
    · exact dl (hDisjA 2 0 h20) ha₃ hz
  have ha₃compl : VertexComplete G a₃ (A 0) :=
    complete_A hH (by decide : (2 : Fin 3) ≠ 0) ha₃
  have ha₃anti : VertexAnticomplete G a₃ (B 0 ∪ C 0 ∪ ({b₂} : Set V)) := by
    intro z hz hadj
    have key : ∀ (l : Fin 3), (2 : Fin 3) ≠ l → z ∈ B l ∪ C l → False := by
      intro l hl hzl
      have hzS : z ∈ A l ∪ B l ∪ C l := hzl.elim (fun h => Or.inl (Or.inr h)) Or.inr
      have ha₃S : a₃ ∈ A 2 ∪ B 2 ∪ C 2 := Or.inl (Or.inl ha₃)
      rcases adj_cross_of_isHyperprism hH hl ha₃S hzS hadj with ⟨_, h2⟩ | ⟨h1, _⟩
      · rcases hzl with h | h
        · exact dl (hDisjAB l l) h2 h
        · exact dl (hDisjAC l l) h2 h
      · exact dl (hDisjAB 2 2) ha₃ h1
    rcases hz with (h | h) | rfl
    · exact key 0 (by decide) (Or.inl h)
    · exact key 0 (by decide) (Or.inr h)
    · exact key 1 (by decide) (Or.inl hb₂)
  exact balanced_of_complete_anticomplete_vertex G hG (B 0 ∪ C 0 ∪ ({b₂} : Set V)) (A 0)
    a₃ ha₃out ha₃compl ha₃anti

/-- A component `F` outside the hyperprism whose attachments lie in `A 0 ∪ A 1 ∪ A 2` is
anticomplete to the complement of `(A 0 ∪ A 1 ∪ A 2) ∪ F`. -/
private theorem anticomplete_component_outside_A
    {F : Set V} (hF : IsComponent G (hyperVerts A B C)ᶜ F)
    (hatt : attachments G F (hyperVerts A B C) ⊆ A 0 ∪ A 1 ∪ A 2) :
    G.IsAntiCompleteBetween F ((A 0 ∪ A 1 ∪ A 2) ∪ F)ᶜ := by
  intro f hf z hz hadj
  refine hz ?_
  by_cases hzH : z ∈ hyperVerts A B C
  · exact Or.inl (hatt ⟨hzH, f, hf, hadj.symm⟩)
  · refine Or.inr ?_
    have hconn : ConnectedSet G (F ∪ ({z} : Set V)) :=
      connectedSet_union_singleton hF.2.1 ⟨f, hf, hadj.symm⟩
    have hsub : F ∪ ({z} : Set V) ⊆ (hyperVerts A B C)ᶜ := by
      rintro u (hu | rfl)
      · exact hF.1 hu
      · exact hzH
    have heq := hF.2.2 (F ∪ ({z} : Set V)) Set.subset_union_left hsub hconn
    rw [← heq]
    exact Or.inr rfl

/-- Let `G` be Berge with a hyperprism, and let `F` be a nonempty component outside the hyperprism
whose attachments all lie in `A₀ ∪ A₁ ∪ A₂`. Then `G` admits a balanced skew partition. -/
theorem admitsBalancedSkewPartition_of_attachments_subset_A [Finite V]
    (hG : IsBerge G) (hH : IsHyperprism G A B C) {F : Set V}
    (hF : IsComponent G (hyperVerts A B C)ᶜ F) (hFne : F.Nonempty)
    (hatt : attachments G F (hyperVerts A B C) ⊆ A 0 ∪ A 1 ∪ A 2) :
    AdmitsBalancedSkewPartition G := by
  have ⟨hNe, hDisjAB, hDisjAC, _, hDisjA, _⟩ := hH
  obtain ⟨b₂, hb₂⟩ := (hNe 1).2.1
  have hFH : ∀ z ∈ F, z ∉ hyperVerts A B C := fun _ hz => hF.1 hz
  have hAH : ∀ (k : Fin 3), ∀ z ∈ A k, z ∈ hyperVerts A B C :=
    fun k _ hz => subset_hyperVerts k (Or.inl (Or.inl hz))
  have hBH : ∀ (k : Fin 3), ∀ z ∈ B k, z ∈ hyperVerts A B C :=
    fun k _ hz => subset_hyperVerts k (Or.inl (Or.inr hz))
  have hCH : ∀ (k : Fin 3), ∀ z ∈ C k, z ∈ hyperVerts A B C :=
    fun k _ hz => subset_hyperVerts k (Or.inr hz)
  have hb₂A : b₂ ∉ A 0 ∪ A 1 ∪ A 2 := by
    rintro ((h | h) | h)
    · exact dl (hDisjAB 0 1) h hb₂
    · exact dl (hDisjAB 1 1) h hb₂
    · exact dl (hDisjAB 2 1) h hb₂
  have hDconn : ConnectedSet G (B 0 ∪ C 0 ∪ ({b₂} : Set V)) :=
    connectedSet_side hH (by decide) hb₂
  have hDattach : ∀ z ∈ A 0, ∃ d ∈ B 0 ∪ C 0 ∪ ({b₂} : Set V), G.Adj z d := fun z hz =>
    let ⟨d, hd, hadj⟩ := exists_adj_mem_BC hH hz
    ⟨d, Or.inl hd, hadj⟩
  have hDH : ∀ z ∈ B 0 ∪ C 0 ∪ ({b₂} : Set V), z ∈ hyperVerts A B C := by
    rintro z ((h | h) | rfl)
    · exact hBH 0 z h
    · exact hCH 0 z h
    · exact hBH 1 z hb₂
  have hDA : ∀ z ∈ B 0 ∪ C 0 ∪ ({b₂} : Set V), z ∉ A 0 ∪ A 1 ∪ A 2 := by
    rintro z ((h | h) | rfl)
    · rintro ((ha | ha) | ha)
      · exact dl (hDisjAB 0 0) ha h
      · exact dl (hDisjAB 1 0) ha h
      · exact dl (hDisjAB 2 0) ha h
    · rintro ((ha | ha) | ha)
      · exact dl (hDisjAC 0 0) ha h
      · exact dl (hDisjAC 1 0) ha h
      · exact dl (hDisjAC 2 0) ha h
    · exact hb₂A
  have hbalD : Balanced G (B 0 ∪ C 0 ∪ ({b₂} : Set V)) (A 0) :=
    balanced_side_A0 hG hH hb₂
  have hFsub : F ⊆ ((B 0 ∪ C 0 ∪ ({b₂} : Set V)) ∪ A 0)ᶜ := by
    intro z hz hcon
    exact hFH z hz (hcon.elim (hDH z) (hAH 0 z))
  have hDantiF : G.IsAntiCompleteBetween (B 0 ∪ C 0 ∪ ({b₂} : Set V)) F :=
    fun d hd f hf hadj => hDA d hd (hatt ⟨hDH d hd, f, hf, hadj⟩)
  have hbalF : Balanced G F (A 0) :=
    (balanced_transfer G hG
      (B 0 ∪ C 0 ∪ ({b₂} : Set V)) (A 0) hbalD F hFsub).1 hDconn hDattach hDantiF
  have hcover : (A 1 ∪ A 2) ∪ A 0 ∪ F ∪ ((A 0 ∪ A 1 ∪ A 2) ∪ F)ᶜ = Set.univ := by
    ext v
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    tauto
  refine balancedSkewPartition_of_four_sets G hG (A 1 ∪ A 2) (A 0) F
    ((A 0 ∪ A 1 ∪ A 2) ∪ F)ᶜ hcover ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hFne ?_
    (anticomplete_component_outside_A hF hatt) ?_ (Or.inr (Or.inr hbalF))
  · refine Set.disjoint_left.mpr ?_
    rintro z (h | h) hz0
    · exact dl (hDisjA 1 0 (by decide)) h hz0
    · exact dl (hDisjA 2 0 (by decide)) h hz0
  · refine Set.disjoint_left.mpr ?_
    rintro z (h | h) hzF
    · exact hFH z hzF (hAH 1 z h)
    · exact hFH z hzF (hAH 2 z h)
  · exact Set.disjoint_left.mpr fun z hz hzR =>
      hzR (Or.inl (hz.elim (fun h => Or.inl (Or.inr h)) Or.inr))
  · exact Set.disjoint_left.mpr fun z hz hzF => hFH z hzF (hAH 0 z hz)
  · exact Set.disjoint_left.mpr fun z hz hzR => hzR (Or.inl (Or.inl (Or.inl hz)))
  · exact Set.disjoint_left.mpr fun z hz hzR => hzR (Or.inr hz)
  · obtain ⟨z, hz⟩ := (hNe 1).1
    exact ⟨z, Or.inl hz⟩
  · exact (hNe 0).1
  · refine ⟨b₂, ?_⟩
    rintro (h | h)
    · exact hb₂A h
    · exact hFH b₂ h (hBH 1 b₂ hb₂)
  · rintro z (hz | hz)
    · exact complete_A hH (by decide : (1 : Fin 3) ≠ 0) hz
    · exact complete_A hH (by decide : (2 : Fin 3) ≠ 0) hz

end PaperLib.PerfectGraph
