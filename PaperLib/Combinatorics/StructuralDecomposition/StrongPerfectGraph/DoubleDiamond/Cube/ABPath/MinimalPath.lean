/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleDiamond.Cube.MinorAttachments.PathConfiguration
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import Mathlib.Tactic.TypeStar

/-!
# A shortest path between nonadjacent vertices of `A` and `B`

Let `(A, B, C, D)` be a cube, and let `F` be a connected set of minor vertices outside it. Suppose
some `a₀ ∈ A` and `b₀ ∈ B` are nonadjacent and both have neighbours in `F`. This file chooses a path
`a-f₁-⋯-f_k-b` with `a ∈ A`, `b ∈ B` nonadjacent and all `fᵢ` in `F`, with `k` as small as possible.
The structure `ABPathConfig` records this choice, together with a minimality property for connected
subsets of the path. The file also proves the facts used later. Here `k ≥ 2`, a nonadjacent pair
from `A` and `B` with neighbours on the path attaches at its two ends, and such a pair extends it to
a path of `G`. If no vertex of the path has a neighbour in `C ∪ D`, then `k` is even. The setting is
symmetric under swapping `A` with `B` and `C` with `D`.

## Main definitions

* `ABPathConfig`: a shortest path from `A` to `B` through `F`

## Main results

* `exists_minimal_ab_path`: a shortest path exists
* `attachment_indices_span`: nonadjacent pairs attach at the two ends
* `even_length_of_end_attachments`: the path has an even number of vertices

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- A connected subset of `F` that still has neighbours of some nonadjacent `a ∈ A` and `b ∈ B`. -/
private def BadAB {V : Type*} (G : SimpleGraph V) (A B F S : Set V) : Prop :=
  S ⊆ F ∧ ConnectedSet G S ∧
    ∃ a ∈ A, ∃ b ∈ B, ¬ G.Adj a b ∧
      (∃ x ∈ S, G.Adj a x) ∧ (∃ y ∈ S, G.Adj b y)

/-- A minor vertex of a cube cannot be adjacent to nonadjacent vertices in `A` and `B`. -/
private theorem adj_of_minor_adj_ab {V : Type*} {G : SimpleGraph V} {A B C D : Set V}
    {v a b : V} (hminor : MinorForCube G A B C D v) (haA : a ∈ A) (hbB : b ∈ B)
    (hva : G.Adj a v) (hvb : G.Adj b v) : G.Adj a b := by
  have haN : a ∈ G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ∩ (A ∪ C) :=
    ⟨⟨hva.symm, Or.inl (Or.inl (Or.inl haA))⟩, Or.inl haA⟩
  have hbN : b ∈ G.neighborSet v ∩ (A ∪ B ∪ C ∪ D) ∩ (B ∪ D) :=
    ⟨⟨hvb.symm, Or.inl (Or.inl (Or.inr hbB))⟩, Or.inl hbB⟩
  exact hminor.2.2 haN hbN

/-- The list `f` and the vertices `a ∈ A` and `b ∈ B` record a shortest path `a-f₁-⋯-f_k-b` through
`F`. The list `f` is a path of `G` with at least two vertices, it lies in `F` and outside the cube,
and all its vertices are minor. The vertices `a` and `b` are nonadjacent, `a` is adjacent only to
the first vertex of `f`, and `b` only to the last. Finally `f` is minimal: if some nonadjacent `a' ∈
A` and `b' ∈ B` both have neighbours in a connected subset of `f`, then that subset is all of `f`.
-/
structure ABPathConfig {V : Type*} (G : SimpleGraph V) (A B C D F : Set V)
    (f : List V) (a b : V) : Prop where
  path : IsPathList G f
  len : 2 ≤ f.length
  subset : {z : V | z ∈ f} ⊆ F
  outside : ∀ z ∈ f, z ∉ A ∪ B ∪ C ∪ D
  a_mem_A : a ∈ A
  b_mem_B : b ∈ B
  nonadj : ¬ G.Adj a b
  adj_a_iff : ∀ (i : ℕ) (hi : i < f.length), G.Adj a (f[i]'hi) ↔ i = 0
  adj_b_iff : ∀ (i : ℕ) (hi : i < f.length), G.Adj b (f[i]'hi) ↔ i = f.length - 1
  minor : ∀ z ∈ f, MinorForCube G A B C D z
  minimal : ∀ S : Set V, S ⊆ {z : V | z ∈ f} → ConnectedSet G S →
    (∃ a' ∈ A, ∃ b' ∈ B, ¬ G.Adj a' b' ∧
      (∃ x ∈ S, G.Adj a' x) ∧ (∃ y ∈ S, G.Adj b' y)) →
    S = {z : V | z ∈ f}

/-- Let `A` and `B` be disjoint, and let `F` be a connected set of minor vertices outside the cube.
If `a₀ ∈ A` and `b₀ ∈ B` are nonadjacent and both have neighbours in `F`, then some `f`, `a` and `b`
satisfy `ABPathConfig`. -/
theorem exists_minimal_ab_path {V : Type*} [Finite V]
    (G : SimpleGraph V) (A B C D F : Set V)
    (hAB : Disjoint A B)
    (hF : F ⊆ (A ∪ B ∪ C ∪ D)ᶜ) (hFconn : ConnectedSet G F)
    (hFminor : ∀ v ∈ F, MinorForCube G A B C D v)
    (a₀ b₀ : V) (ha₀A : a₀ ∈ A) (hb₀B : b₀ ∈ B) (ha₀b₀ : ¬ G.Adj a₀ b₀)
    (ha₀F : ∃ x ∈ F, G.Adj a₀ x) (hb₀F : ∃ y ∈ F, G.Adj b₀ y) :
    ∃ (f : List V) (a b : V), ABPathConfig G A B C D F f a b := by
  classical
  let P : ℕ → Prop := fun n => ∃ S : Set V, BadAB G A B F S ∧ S.ncard = n
  have hP : ∃ n, P n :=
    ⟨F.ncard, F, ⟨subset_rfl, hFconn, a₀, ha₀A, b₀, hb₀B, ha₀b₀, ha₀F, hb₀F⟩, rfl⟩
  let n₀ : ℕ := Nat.find hP
  obtain ⟨F₀, hbad₀, hcard₀⟩ := Nat.find_spec hP
  obtain ⟨hF₀F, hF₀conn, a, haA, b, hbB, hab, haF₀, hbF₀⟩ := hbad₀
  have hmin : ∀ S : Set V, S ⊆ F₀ → ConnectedSet G S →
      (∃ a' ∈ A, ∃ b' ∈ B, ¬ G.Adj a' b' ∧
        (∃ x ∈ S, G.Adj a' x) ∧ (∃ y ∈ S, G.Adj b' y)) → S = F₀ := by
    intro S hSF₀ hSconn hSwit
    by_contra hne
    have hlt : S.ncard < F₀.ncard :=
      Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hSF₀, hne⟩) (Set.toFinite _)
    have hle : n₀ ≤ S.ncard :=
      Nat.find_min' hP ⟨S, ⟨hSF₀.trans hF₀F, hSconn, hSwit⟩, rfl⟩
    omega
  have haK : a ∈ A ∪ B ∪ C ∪ D := Or.inl (Or.inl (Or.inl haA))
  have hbK : b ∈ A ∪ B ∪ C ∪ D := Or.inl (Or.inl (Or.inr hbB))
  have haF : a ∉ F₀ := fun ha => hF (hF₀F ha) haK
  have hbF : b ∉ F₀ := fun hb => hF (hF₀F hb) hbK
  have habne : a ≠ b := by
    intro he
    exact (Set.disjoint_left.mp hAB haA) (he ▸ hbB)
  obtain ⟨p, hp, hp3, hpint, hpconn, ⟨x, hx, hax⟩, ⟨y, hy, hby⟩⟩ :=
    exists_path_interior_attached hF₀conn habne hab haF₀ hbF₀
  have hIeq : {z : V | z ∈ interior p} = F₀ :=
    hmin _ hpint hpconn ⟨a, haA, b, hbB, hab, ⟨x, hx, hax⟩, ⟨y, hy, hby⟩⟩
  let f := interior p
  have hfpath : IsPathList G f := by
    dsimp [f]
    exact (isPathFrom_interior hp.1 hp3).1
  have hflen : f.length = p.length - 2 := by
    dsimp [f]
    exact length_interior p
  have hfpos : 0 < f.length := by omega
  have hp0 : p[0]'(by omega) = a :=
    getElem_zero_of_head? hp.2.1 (by omega)
  have hplast : p[p.length - 1]'(by omega) = b :=
    getElem_last_of_getLast? hp.2.2 (by omega)
  have hfget : ∀ (i : ℕ) (hi : i < f.length), f[i]'hi = p[i + 1]'(by omega) := by
    intro i hi
    dsimp [f]
    exact interior_getElem p i hi
  have hadjA : ∀ (i : ℕ) (hi : i < f.length), G.Adj a (f[i]'hi) ↔ i = 0 := by
    intro i hi
    rw [hfget i hi, ← hp0, hp.1.adj_iff (by omega) (by omega)]
    omega
  have hadjB : ∀ (i : ℕ) (hi : i < f.length),
      G.Adj b (f[i]'hi) ↔ i = f.length - 1 := by
    intro i hi
    rw [hfget i hi, ← hplast, hp.1.adj_iff (by omega) (by omega)]
    rw [hflen]
    omega
  have hfsub : {z : V | z ∈ f} ⊆ F := by
    intro z hz
    exact hF₀F (by rw [← hIeq]; exact hz)
  have hlen2 : 2 ≤ f.length := by
    by_contra hnot
    have hlen1 : f.length = 1 := by omega
    exact hab (adj_of_minor_adj_ab (hFminor (f[0]'hfpos) (hfsub (List.getElem_mem hfpos)))
      haA hbB ((hadjA 0 hfpos).mpr rfl) ((hadjB 0 hfpos).mpr (by omega)))
  refine ⟨f, a, b, hfpath, hlen2, hfsub, ?_, haA, hbB, hab, hadjA, hadjB, ?_, ?_⟩
  · intro z hz
    exact hF (hfsub hz)
  · intro z hz
    exact hFminor z (hfsub hz)
  · intro S hS hconn hwit
    exact (hmin S (by rw [← hIeq]; exact hS) hconn hwit).trans hIeq.symm

/-- If a slice `f[lo..hi]` of a minimal path `f` spans all of `f`, then `lo = 0` and
`hi = f.length - 1`. -/
private theorem slice_ends_of_minimal {V : Type*} {G : SimpleGraph V} {A B C D F : Set V}
    {f : List V} {a b : V} (hcfg : ABPathConfig G A B C D F f a b)
    {lo hi : ℕ} (hlo_lt : lo < hi) (hhi : hi < f.length)
    (hwit : ∃ a' ∈ A, ∃ b' ∈ B, ¬ G.Adj a' b' ∧
      (∃ x ∈ ({z : V | z ∈ (f.drop lo).take (hi - lo + 1)} : Set V), G.Adj a' x) ∧
      (∃ y ∈ ({z : V | z ∈ (f.drop lo).take (hi - lo + 1)} : Set V), G.Adj b' y)) :
    lo = 0 ∧ hi = f.length - 1 := by
  have hnd : f.Nodup := hcfg.path.nodup
  let S : Set V := {z : V | z ∈ (f.drop lo).take (hi - lo + 1)}
  have hSsub : S ⊆ {z : V | z ∈ f} := by
    intro z hz
    obtain ⟨k, hk, -, -, rfl⟩ := (mem_slice_iff f (le_of_lt hlo_lt) hhi).mp hz
    exact List.getElem_mem hk
  have hSconn : ConnectedSet G S :=
    connectedSet_setOf_mem_of_isPathList (isPathList_slice hcfg.path hlo_lt hhi)
  have hSeq : S = {z : V | z ∈ f} := hcfg.minimal S hSsub hSconn hwit
  have hf0S : f[0]'(by omega) ∈ S := hSeq.symm ▸ List.getElem_mem (by omega)
  obtain ⟨k₀, hk₀, hlok₀, -, heq₀⟩ := (mem_slice_iff f (le_of_lt hlo_lt) hhi).mp hf0S
  have hk₀0 : k₀ = 0 := (List.Nodup.getElem_inj_iff hnd).mp heq₀
  have hflS : f[f.length - 1]'(by omega) ∈ S := hSeq.symm ▸ List.getElem_mem (by omega)
  obtain ⟨k₁, hk₁, -, hk₁hi, heq₁⟩ := (mem_slice_iff f (le_of_lt hlo_lt) hhi).mp hflS
  have hk₁last : k₁ = f.length - 1 := (List.Nodup.getElem_inj_iff hnd).mp heq₁
  exact ⟨by omega, by omega⟩

/-- If a nonadjacent pair from `A` and `B` attaches at positions `i` and `j` of a minimal path `f`,
then `i` and `j` are the two endpoints of `f` in one of the two orders. -/
theorem attachment_indices_span {V : Type*} {G : SimpleGraph V} {A B C D F : Set V}
    {f : List V} {a b : V} (hcfg : ABPathConfig G A B C D F f a b)
    {a' b' : V} (ha'A : a' ∈ A) (hb'B : b' ∈ B) (ha'b' : ¬ G.Adj a' b')
    {i j : ℕ} (hi : i < f.length) (hj : j < f.length)
    (hai : G.Adj a' (f[i]'hi)) (hbj : G.Adj b' (f[j]'hj)) :
    (i = 0 ∧ j = f.length - 1) ∨ (j = 0 ∧ i = f.length - 1) := by
  have hneij : i ≠ j := by
    rintro rfl
    exact ha'b' (adj_of_minor_adj_ab (hcfg.minor (f[i]'hi) (List.getElem_mem hi))
      ha'A hb'B hai hbj)
  rcases lt_or_gt_of_ne hneij with hij | hji
  · left
    exact slice_ends_of_minimal hcfg hij hj
      ⟨a', ha'A, b', hb'B, ha'b',
        ⟨f[i]'hi, (mem_slice_iff f (le_of_lt hij) hj).mpr ⟨i, hi, le_rfl, le_of_lt hij, rfl⟩, hai⟩,
        ⟨f[j]'hj, (mem_slice_iff f (le_of_lt hij) hj).mpr ⟨j, hj, le_of_lt hij, le_rfl, rfl⟩, hbj⟩⟩
  · right
    exact slice_ends_of_minimal hcfg hji hi
      ⟨a', ha'A, b', hb'B, ha'b',
        ⟨f[i]'hi, (mem_slice_iff f (le_of_lt hji) hi).mpr ⟨i, hi, le_of_lt hji, le_rfl, rfl⟩, hai⟩,
        ⟨f[j]'hj, (mem_slice_iff f (le_of_lt hji) hi).mpr ⟨j, hj, le_rfl, le_of_lt hji, rfl⟩, hbj⟩⟩

/-- Let `a' ∈ A` and `b' ∈ B` be nonadjacent, with `a'` adjacent to the first vertex of `f` and `b'`
adjacent to the last. Then `a' :: (f ++ [b'])` is a path from `a'` to `b'`. -/
theorem full_path_of_end_attachments {V : Type*} {G : SimpleGraph V}
    {A B C D F : Set V} (hAB : Disjoint A B)
    {f : List V} {a b a' b' : V} (hcfg : ABPathConfig G A B C D F f a b)
    (ha'A : a' ∈ A) (hb'B : b' ∈ B) (ha'b' : ¬ G.Adj a' b')
    (hafirst : G.Adj a' (f[0]'(by have := hcfg.len; omega)))
    (hblast : G.Adj b' (f[f.length - 1]'(by have := hcfg.len; omega))) :
    IsPathFrom G (a' :: (f ++ [b'])) a' b' := by
  have hlen := hcfg.len
  have hfpos : 0 < f.length := by omega
  have hlast : f.length - 1 < f.length := by omega
  have hnd : f.Nodup := hcfg.path.nodup
  have hfpath : IsPathFrom G f (f[0]'hfpos) (f[f.length - 1]'hlast) :=
    isPathFrom_self hcfg.path hfpos
  have ha'not : a' ∉ f := by
    intro ha'f
    exact hcfg.outside a' ha'f (Or.inl (Or.inl (Or.inl ha'A)))
  have hb'not : b' ∉ f := by
    intro hb'f
    exact hcfg.outside b' hb'f (Or.inl (Or.inl (Or.inr hb'B)))
  have ha'other : ∀ x ∈ f, x ≠ f[0]'hfpos → ¬ G.Adj a' x := by
    intro x hx hx0 hadj
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rcases attachment_indices_span hcfg ha'A hb'B ha'b' hi hlast hadj hblast with h | h
    · exact hx0 ((List.Nodup.getElem_inj_iff hnd).mpr h.1)
    · omega
  have hb'other : ∀ x ∈ f, x ≠ f[f.length - 1]'hlast → ¬ G.Adj b' x := by
    intro x hx hxlast hadj
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    rcases attachment_indices_span hcfg ha'A hb'B ha'b' hfpos hj hafirst hadj with h | h
    · exact hxlast ((List.Nodup.getElem_inj_iff hnd).mpr h.2)
    · omega
  exact isPathFrom_cons_concat hfpath hafirst hblast ha'b'
    (fun he => (Set.disjoint_left.mp hAB ha'A) (he ▸ hb'B))
    ha'not hb'not ha'other hb'other

/-- In a Berge graph, let `a' ∈ A` and `b' ∈ B` be nonadjacent, with `a'` adjacent to the first
vertex of `f` and `b'` adjacent to the last. If no vertex of `C ∪ D` has a neighbour in `f`, then
`f` has an even number of vertices. The path from `a'` to `b'` closes into a hole through a vertex
of `D` and a vertex of `C`. -/
theorem even_length_of_end_attachments {V : Type*} {G : SimpleGraph V}
    {A B C D F : Set V} (hG : IsBerge G) (hcube : IsCube G A B C D)
    {f : List V} {a b a' b' : V} (hcfg : ABPathConfig G A B C D F f a b)
    (ha'A : a' ∈ A) (hb'B : b' ∈ B) (ha'b' : ¬ G.Adj a' b')
    (hafirst : G.Adj a' (f[0]'(by have := hcfg.len; omega)))
    (hblast : G.Adj b' (f[f.length - 1]'(by have := hcfg.len; omega)))
    (hnoC : ∀ c ∈ C, ∀ x ∈ f, ¬ G.Adj c x)
    (hnoD : ∀ d ∈ D, ∀ x ∈ f, ¬ G.Adj d x) : Even f.length := by
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, -, -, -, hDne⟩,
    ⟨cAC, cBD, aAD, aBC⟩, -, sCD⟩ := hcube
  obtain ⟨d, hdD⟩ := hDne
  obtain ⟨c, hcC, hcd⟩ := exists_adj_of_mem_right dCD sCD hdD
  let q := a' :: (f ++ [b'])
  have hq : IsPathFrom G q a' b' := by
    dsimp [q]
    exact full_path_of_end_attachments dAB hcfg ha'A hb'B ha'b' hafirst hblast
  have hqmem : ∀ x ∈ q, x = a' ∨ x ∈ f ∨ x = b' := by
    intro x hx
    simpa [q] using hx
  have hcq : c ∉ q := by
    intro hcq
    rcases hqmem c hcq with rfl | hcf | rfl
    · exact Set.disjoint_left.mp dAC ha'A hcC
    · exact hcfg.outside c hcf (Or.inl (Or.inr hcC))
    · exact Set.disjoint_left.mp dBC hb'B hcC
  have hdq : d ∉ q := by
    intro hdq
    rcases hqmem d hdq with rfl | hdf | rfl
    · exact Set.disjoint_left.mp dAD ha'A hdD
    · exact hcfg.outside d hdf (Or.inr hdD)
    · exact Set.disjoint_left.mp dBD hb'B hdD
  have hcint : ∀ x ∈ interior q, ¬ G.Adj c x := by
    intro x hx
    have hxi := (mem_interior_iff_of_pathFrom hq).mp hx
    rcases hqmem x hxi.1 with rfl | hxf | rfl
    · exact absurd rfl hxi.2.1
    · exact hnoC c hcC x hxf
    · exact absurd rfl hxi.2.2
  have hdint : ∀ x ∈ interior q, ¬ G.Adj d x := by
    intro x hx
    have hxi := (mem_interior_iff_of_pathFrom hq).mp hx
    rcases hqmem x hxi.1 with rfl | hxf | rfl
    · exact absurd rfl hxi.2.1
    · exact hnoD d hdD x hxf
    · exact absurd rfl hxi.2.2
  have hhole : IsHoleList G (d :: c :: q) :=
    isHoleList_of_path_add_two_vertices hq
      (by
        simp only [q, pathLength, List.length_cons, List.length_append]
        have hlen := hcfg.len
        omega)
      (cAC ha'A hcC).symm (cBD hb'B hdD).symm hcd hcq hdq
      (fun hadj => aBC hb'B hcC hadj.symm)
      (fun hadj => aAD ha'A hdD hadj.symm) hcint hdint
  have heven := hG.even_of_isHoleList hhole
  have heven' : Even (f.length + 4) := by
    simpa [holeLength, q, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using heven
  exact (Nat.even_add.mp heven').mpr ⟨2, rfl⟩

/-- Swapping `A` with `B` and `C` with `D`, and reversing `f`, turns the configuration for `a` and
`b` into one for `b` and `a`. -/
theorem ABPathConfig.swap_reverse {V : Type*} {G : SimpleGraph V} {A B C D F : Set V}
    {f : List V} {a b : V} (hcfg : ABPathConfig G A B C D F f a b) :
    ABPathConfig G B A D C F f.reverse b a := by
  have hlen : 2 ≤ f.reverse.length := by simpa using hcfg.len
  have hrevlen : f.reverse.length = f.length := List.length_reverse
  refine ⟨isPathList_reverse hcfg.path, hlen, ?_, ?_, hcfg.b_mem_B, hcfg.a_mem_A,
    (fun hadj => hcfg.nonadj hadj.symm), ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hcfg.subset (List.mem_reverse.mp hz)
  · intro z hz
    rw [union4_swap A B C D]
    exact hcfg.outside z (List.mem_reverse.mp hz)
  · intro i hi
    simp only [List.length_reverse] at hi ⊢
    simp only [List.getElem_reverse]
    have hk : f.length - 1 - i < f.length := by omega
    rw [hcfg.adj_b_iff (f.length - 1 - i) hk]
    have := hcfg.len
    omega
  · intro i hi
    simp only [List.length_reverse] at hi ⊢
    simp only [List.getElem_reverse]
    have hk : f.length - 1 - i < f.length := by omega
    rw [hcfg.adj_a_iff (f.length - 1 - i) hk]
    have := hcfg.len
    omega
  · intro z hz
    exact minorForCube_swap (hcfg.minor z (List.mem_reverse.mp hz))
  · intro S hS hconn hwit
    have hS' : S ⊆ {z : V | z ∈ f} := by
      intro z hz
      exact List.mem_reverse.mp (hS hz)
    obtain ⟨a', ha'B, b', hb'A, ha'b', ⟨x, hxS, ha'x⟩, ⟨y, hyS, hb'y⟩⟩ := hwit
    have heq := hcfg.minimal S hS' hconn
      ⟨b', hb'A, a', ha'B, (fun hadj => ha'b' hadj.symm),
        ⟨y, hyS, hb'y⟩, ⟨x, hxS, ha'x⟩⟩
    calc
      S = {z : V | z ∈ f} := heq
      _ = {z : V | z ∈ f.reverse} := by ext z; simp

/-- Suppose every vertex of `A` is adjacent to the first vertex of `f` and has a nonneighbour in `B`
adjacent to the last vertex of `f`. Then no vertex of `A` is adjacent to a later vertex of `f`. -/
theorem no_A_after_first_of_left_full {V : Type*} {G : SimpleGraph V}
    {A B C D F : Set V} {f : List V} {a b : V}
    (hcfg : ABPathConfig G A B C D F f a b)
    (hfull : ∀ a' ∈ A, G.Adj a' (f[0]'(by have := hcfg.len; omega)) ∧
      ∃ b' ∈ B, ¬ G.Adj a' b' ∧
        G.Adj b' (f[f.length - 1]'(by have := hcfg.len; omega))) :
    ∀ a' ∈ A, ∀ (i : ℕ) (hi : i < f.length), 0 < i → ¬ G.Adj a' (f[i]'hi) := by
  intro a' ha'A i hi hi0 hai
  obtain ⟨-, b', hb'B, ha'b', hblast⟩ := hfull a' ha'A
  rcases attachment_indices_span hcfg ha'A hb'B ha'b' hi (by have := hcfg.len; omega)
      hai hblast with h | h
  · omega
  · have := hcfg.len; omega

/-- Suppose every vertex of `B` is adjacent to the last vertex of `f` and has a nonneighbour in `A`
adjacent to the first vertex of `f`. Then no vertex of `B` is adjacent to an earlier vertex of `f`.
-/
theorem no_B_before_last_of_right_full {V : Type*} {G : SimpleGraph V}
    {A B C D F : Set V} {f : List V} {a b : V}
    (hcfg : ABPathConfig G A B C D F f a b)
    (hfull : ∀ b' ∈ B, G.Adj b' (f[f.length - 1]'(by have := hcfg.len; omega)) ∧
      ∃ a' ∈ A, ¬ G.Adj a' b' ∧ G.Adj a' (f[0]'(by have := hcfg.len; omega))) :
    ∀ b' ∈ B, ∀ (i : ℕ) (hi : i < f.length), i < f.length - 1 →
      ¬ G.Adj b' (f[i]'hi) := by
  intro b' hb'B i hi hilast hbi
  obtain ⟨-, a', ha'A, ha'b', hafirst⟩ := hfull b' hb'B
  rcases attachment_indices_span hcfg ha'A hb'B ha'b' (by have := hcfg.len; omega) hi
      hafirst hbi with h | h
  · omega
  · have := hcfg.len; omega

/-- In the `X ⊆ A ∪ B` branch, no vertex of the minimal outside path has a neighbour in
`C ∪ D`; otherwise that cube vertex itself would be an attachment lying in `A ∪ B`. -/
theorem path_anticomplete_cd {V : Type*} {G : SimpleGraph V}
    {A B C D F X : Set V} {f : List V} {a b : V}
    (hcube : IsCube G A B C D) (hcfg : ABPathConfig G A B C D F f a b)
    (hX : X = attachments G F (A ∪ B ∪ C ∪ D)) (hXAB : X ⊆ A ∪ B) :
    G.IsAntiCompleteBetween (C ∪ D) {z : V | z ∈ f} := by
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, -⟩, -, -⟩ := hcube
  intro x hx y hy hxy
  have hxK : x ∈ A ∪ B ∪ C ∪ D := by
    rcases hx with hxC | hxD
    · exact Or.inl (Or.inr hxC)
    · exact Or.inr hxD
  have hxatt : x ∈ X := by
    rw [hX]
    exact ⟨hxK, y, hcfg.subset hy, hxy⟩
  rcases hXAB hxatt with hxA | hxB <;> rcases hx with hxC | hxD
  · exact Set.disjoint_left.mp dAC hxA hxC
  · exact Set.disjoint_left.mp dAD hxA hxD
  · exact Set.disjoint_left.mp dBC hxB hxC
  · exact Set.disjoint_left.mp dBD hxB hxD

end PaperLib.PerfectGraph
