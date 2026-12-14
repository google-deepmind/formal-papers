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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.FromEvenPrism
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A hyperprism made of three paths

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
This file treats the case where every `Aᵢ` and `Bᵢ` is a single vertex and the whole graph is the
union of three paths `Pᵢ` from `aᵢ` to `bᵢ` containing the strips. Then `G` is an even prism, and
either it has exactly nine vertices or it admits a proper 2-join.

## Main results

* `nine_vertices_or_proper2Join_of_paths`: nine vertices or a proper 2-join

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

/-- Three pairwise distinct indices exhaust `Fin 3`. -/
private theorem fin3_triple : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    (l = i ∨ l = j ∨ l = k) := by decide

/-! ### Cutting a long path of the prism -/

/-- A vertex lies in the first four entries of a list iff it appears at index at most `3`. -/
private theorem mem_take_four_iff {L : List V} (h5 : 5 ≤ L.length) {v : V} :
    v ∈ L.take 4 ↔ ∃ (s : ℕ) (hs : s < L.length), s ≤ 3 ∧ L[s]'hs = v := by
  have hT4 : L.take 4 = (L.drop 0).take (3 - 0 + 1) := rfl
  rw [hT4, mem_slice_iff L (Nat.zero_le 3) (by omega)]
  exact ⟨fun ⟨s, hs, _, h2, h3⟩ => ⟨s, hs, h2, h3⟩,
    fun ⟨s, hs, h2, h3⟩ => ⟨s, hs, Nat.zero_le _, h2, h3⟩⟩

/-- In a prism, if `P i` has at least five vertices, then the complement of its first four vertices
is connected. -/
private theorem connectedSet_prism_drop_four
    {a b : Fin 3 → V} {P : Fin 3 → List V}
    (hP : ∀ l, IsPathFrom G (P l) (a l) (b l))
    (hpc : ∀ l m : Fin 3, l ≠ m → ∀ u ∈ P l, ∀ v ∈ P m,
        (G.Adj u v ↔ (u = a l ∧ v = a m) ∨ (u = b l ∧ v = b m)))
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (h5 : 5 ≤ (P i).length) (hbiD : b i ∈ (P i).drop 4) :
    ConnectedSet G ({v : V | v ∈ (P i).drop 4} ∪ {v : V | v ∈ P j} ∪ {v : V | v ∈ P k}) := by
  have hajP : a j ∈ P j := mem_of_head?_eq_some (hP j).2.1
  have hakP : a k ∈ P k := mem_of_head?_eq_some (hP k).2.1
  have hbjP : b j ∈ P j := mem_of_getLast?_eq_some (hP j).2.2
  have hajak : G.Adj (a j) (a k) :=
    (hpc j k hjk (a j) hajP (a k) hakP).mpr (Or.inl ⟨rfl, rfl⟩)
  have hbibj : G.Adj (b i) (b j) :=
    (hpc i j hij (b i) (mem_of_getLast?_eq_some (hP i).2.2) (b j) hbjP).mpr
      (Or.inr ⟨rfl, rfl⟩)
  exact connectedSet_union
    (connectedSet_union
      (connectedSet_setOf_mem_of_isPathList (isPathList_drop (hP i).1 (by omega)))
      (connectedSet_setOf_mem_of_isPathList (hP j).1)
      (Or.inr ⟨b i, hbiD, b j, hbjP, hbibj⟩))
    (connectedSet_setOf_mem_of_isPathList (hP k).1)
    (Or.inr ⟨a j, Or.inr hajP, a k, hakP, hajak⟩)

/-- Edges between the first four vertices of `P i` and the rest of the prism join `a i` to
`{a j, a k}` or the fourth vertex `p3` to the fifth vertex `p4`. -/
private theorem adj_take_four_rest_iff
    {a b : Fin 3 → V} {P : Fin 3 → List V}
    (hP : ∀ l, IsPathFrom G (P l) (a l) (b l))
    (hpc : ∀ l m : Fin 3, l ≠ m → ∀ u ∈ P l, ∀ v ∈ P m,
        (G.Adj u v ↔ (u = a l ∧ v = a m) ∨ (u = b l ∧ v = b m)))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (h5 : 5 ≤ (P i).length)
    {p3 p4 : V} (hp3 : (P i)[3]'(by omega) = p3) (hp4 : (P i)[4]'(by omega) = p4)
    (hTD : ∀ x ∈ (P i).take 4, ∀ y ∈ (P i).drop 4, x ≠ y)
    (hbinT : b i ∉ (P i).take 4)
    {u v : V} (hu : u ∈ (P i).take 4)
    (hv : v ∈ ({v : V | v ∈ (P i).drop 4} ∪ {v : V | v ∈ P j} ∪ {v : V | v ∈ P k})) :
    G.Adj u v ↔
      ((u ∈ ({a i} : Set V) ∧ v ∈ ({a j, a k} : Set V)) ∨
       (u ∈ ({p3} : Set V) ∧ v ∈ ({p4} : Set V))) := by
  have hnd : (P i).Nodup := (hP i).1.nodup
  have huP : u ∈ P i := List.mem_of_mem_take hu
  have hajP : a j ∈ P j := mem_of_head?_eq_some (hP j).2.1
  have hakP : a k ∈ P k := mem_of_head?_eq_some (hP k).2.1
  obtain ⟨s, hs, hs3, hsu⟩ := (mem_take_four_iff h5).mp hu
  constructor
  · intro hadj
    rcases hv with (h | h) | h
    · have hvnT : v ∉ (P i).take 4 := fun hc => hTD v hc v h rfl
      obtain ⟨t, ht, htv⟩ := List.getElem_of_mem (List.mem_of_mem_drop h)
      have ht4 : 4 ≤ t := by
        by_contra hc
        exact hvnT ((mem_take_four_iff h5).mpr ⟨t, ht, by omega, htv⟩)
      have hadj' : G.Adj ((P i)[s]'hs) ((P i)[t]'ht) := by rw [hsu, htv]; exact hadj
      have hidx := ((hP i).1.adj_iff hs ht).mp hadj'
      have hst : s = 3 ∧ t = 4 := by omega
      refine Or.inr ⟨?_, ?_⟩
      · rw [Set.mem_singleton_iff, ← hsu, ← hp3]
        exact hnd.getElem_inj_iff.mpr hst.1
      · rw [Set.mem_singleton_iff, ← htv, ← hp4]
        exact hnd.getElem_inj_iff.mpr hst.2
    · rcases (hpc i j hij u huP v h).mp hadj with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inl ⟨e1, Or.inl e2⟩
      · exact absurd (e1 ▸ hu) hbinT
    · rcases (hpc i k hik u huP v h).mp hadj with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inl ⟨e1, Or.inr e2⟩
      · exact absurd (e1 ▸ hu) hbinT
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩)
    · exact (hpc i j hij (a i) huP (a j) hajP).mpr (Or.inl ⟨rfl, rfl⟩)
    · exact (hpc i k hik (a i) huP (a k) hakP).mpr (Or.inl ⟨rfl, rfl⟩)
    · rw [← hp3, ← hp4]
      exact path_adj_succ (hP i).1 (by omega)

/-- A prism with a path of length at least four admits a proper 2-join, formed by taking the first
four vertices of that path on one side and the remaining vertices on the other. -/
private theorem proper2Join_of_long
    {a b : Fin 3 → V} {P : Fin 3 → List V}
    (hP : ∀ l, IsPathFrom G (P l) (a l) (b l))
    (hpc : ∀ l m : Fin 3, l ≠ m → ∀ u ∈ P l, ∀ v ∈ P m,
        (G.Adj u v ↔ (u = a l ∧ v = a m) ∨ (u = b l ∧ v = b m)))
    (hdisj : ∀ l m : Fin 3, l ≠ m → ∀ u ∈ P l, u ∉ P m)
    (hcov : ∀ v : V, ∃ l : Fin 3, v ∈ P l)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h5 : 5 ≤ (P i).length) :
    AdmitsProper2Join G := by
  classical
  have hnd : (P i).Nodup := (hP i).1.nodup
  have hpos : 0 < (P i).length := by omega
  have h0 : (P i)[0]'hpos = a i := getElem_zero_of_head? (hP i).2.1 hpos
  have hlastget : (P i)[(P i).length - 1]'(by omega) = b i :=
    getElem_last_of_getLast? (hP i).2.2 hpos
  set p3 := (P i)[3]'(by omega) with hp3
  set p4 := (P i)[4]'(by omega) with hp4
  have hsplit : (P i).take 4 ++ (P i).drop 4 = P i := List.take_append_drop 4 (P i)
  obtain ⟨hndT, _, hTD⟩ := List.nodup_append.mp (hsplit.symm ▸ hnd)
  have hmemsplit : ∀ v : V, v ∈ P i ↔ v ∈ (P i).take 4 ∨ v ∈ (P i).drop 4 := by
    intro v
    rw [← List.mem_append, hsplit]
  have hlenT : ((P i).take 4).length = 4 := by rw [List.length_take]; omega
  have haiT : a i ∈ (P i).take 4 := (mem_take_four_iff h5).mpr ⟨0, hpos, by omega, h0⟩
  have hp3T : p3 ∈ (P i).take 4 := (mem_take_four_iff h5).mpr ⟨3, by omega, by omega, rfl⟩
  have hnotT : ∀ (s : ℕ) (hs : s < (P i).length), 4 ≤ s → (P i)[s]'hs ∉ (P i).take 4 := by
    intro s hs hs4 hmem
    obtain ⟨t, ht, ht3, hteq⟩ := (mem_take_four_iff h5).mp hmem
    exact absurd (hnd.getElem_inj_iff.mp hteq) (by omega)
  have hp4D : p4 ∈ (P i).drop 4 :=
    ((hmemsplit p4).mp (List.getElem_mem (by omega))).resolve_left (hnotT 4 (by omega) le_rfl)
  have hbinT : b i ∉ (P i).take 4 := by rw [← hlastget]; exact hnotT _ (by omega) (by omega)
  have hbiD : b i ∈ (P i).drop 4 :=
    ((hmemsplit (b i)).mp (mem_of_getLast?_eq_some (hP i).2.2)).resolve_left hbinT
  have hajP : a j ∈ P j := mem_of_head?_eq_some (hP j).2.1
  have hakP : a k ∈ P k := mem_of_head?_eq_some (hP k).2.1
  have hajak : G.Adj (a j) (a k) := (hpc j k hjk (a j) hajP (a k) hakP).mpr (Or.inl ⟨rfl, rfl⟩)
  have hX1X2 : Disjoint ({v : V | v ∈ (P i).take 4})
      ({v : V | v ∈ (P i).drop 4} ∪ {v : V | v ∈ P j} ∪ {v : V | v ∈ P k}) := by
    refine Set.disjoint_left.mpr ?_
    rintro v hv ((h | h) | h)
    · exact hTD v hv v h rfl
    · exact hdisj i j hij v (List.mem_of_mem_take hv) h
    · exact hdisj i k hik v (List.mem_of_mem_take hv) h
  have hcover2 : ({v : V | v ∈ (P i).take 4}) ∪
      ({v : V | v ∈ (P i).drop 4} ∪ {v : V | v ∈ P j} ∪ {v : V | v ∈ P k}) = Set.univ := by
    ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨l, hl⟩ := hcov v
    rcases fin3_triple i j k l hij hik hjk with rfl | rfl | rfl
    · rcases (hmemsplit v).mp hl with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr hl))
    · exact Or.inr (Or.inr hl)
  have hX1conn : ConnectedSet G {v : V | v ∈ (P i).take 4} :=
    connectedSet_setOf_mem_of_isPathList (isPathList_take (hP i).1 (by omega))
  have hX2conn := connectedSet_prism_drop_four hP hpc hij hjk h5 hbiD
  have hajX2 : a j ∈ ({v : V | v ∈ (P i).drop 4} ∪ {v : V | v ∈ P j} ∪ {v : V | v ∈ P k}) :=
    Or.inl (Or.inr hajP)
  have hp4X2 : p4 ∈ ({v : V | v ∈ (P i).drop 4} ∪ {v : V | v ∈ P j} ∪ {v : V | v ∈ P k}) :=
    Or.inl (Or.inl hp4D)
  refine ⟨{v : V | v ∈ (P i).take 4},
    {v : V | v ∈ (P i).drop 4} ∪ {v : V | v ∈ P j} ∪ {v : V | v ∈ P k},
    hcover2, hX1X2, ({a i} : Set V), ({p3} : Set V), ({a j, a k} : Set V), ({p4} : Set V),
    ?_, ?_, ?_, ?_, ⟨a i, rfl⟩, ⟨p3, rfl⟩, ⟨a j, Or.inl rfl⟩, ⟨p4, rfl⟩, ?_, ?_,
    fun _ hu _ hv => adj_take_four_rest_iff hP hpc hij hik h5 hp3.symm hp4.symm hTD hbinT hu hv,
    ?_, ?_, ?_, ?_⟩
  · rintro z rfl; exact haiT
  · rintro z rfl; exact hp3T
  · rintro z (rfl | rfl)
    · exact hajX2
    · exact Or.inr hakP
  · rintro z rfl; exact hp4X2
  · refine Set.disjoint_left.mpr ?_
    rintro z rfl hzp3
    have heq : (P i)[0]'hpos = (P i)[3]'(by omega) := h0.trans hzp3
    have h03 := hnd.getElem_inj_iff.mp heq
    omega
  · refine Set.disjoint_left.mpr ?_
    rintro z (rfl | rfl) h
    · exact hdisj j i (Ne.symm hij) (a j) hajP
        (by rw [Set.mem_singleton_iff.mp h]; exact List.getElem_mem (by omega))
    · exact hdisj k i (Ne.symm hik) (a k) hakP
        (by rw [Set.mem_singleton_iff.mp h]; exact List.getElem_mem (by omega))
  · intro D hD
    have hDeq : {v : V | v ∈ (P i).take 4} = D := hD.2.2 _ hD.1 (subset_refl _) hX1conn
    exact ⟨⟨a i, hDeq ▸ haiT, rfl⟩, ⟨p3, hDeq ▸ hp3T, rfl⟩⟩
  · intro D hD
    have hDeq : ({v : V | v ∈ (P i).drop 4} ∪ {v : V | v ∈ P j} ∪ {v : V | v ∈ P k}) = D :=
      hD.2.2 _ hD.1 (subset_refl _) hX2conn
    exact ⟨⟨a j, hDeq ▸ hajX2, Or.inl rfl⟩, ⟨p4, hDeq ▸ hp4X2, rfl⟩⟩
  · intro a' b' _ _ q hq hqset
    have hfin : q.toFinset = ((P i).take 4).toFinset := by
      ext v
      simp only [List.mem_toFinset]
      exact Set.ext_iff.mp hqset v
    have hc1 := List.toFinset_card_of_nodup hq.1.nodup
    have hc2 := List.toFinset_card_of_nodup hndT
    rw [hfin, hc2, hlenT] at hc1
    rw [pathLength.eq_1, ← hc1]
    exact ⟨by decide, by omega⟩
  · intro a' _ ha' _ _ _ _
    exfalso
    have h1 : a j = a' := by have hm : a j ∈ ({a j, a k} : Set V) := Or.inl rfl; rwa [ha'] at hm
    have h2 : a k = a' := by have hm : a k ∈ ({a j, a k} : Set V) := Or.inr rfl; rwa [ha'] at hm
    exact hajak.ne (h1.trans h2.symm)

/-! ### Nine vertices or a proper 2-join -/

/-- Each path `P l` in a prism containing the strips of a hyperprism in a Berge graph has even
length. -/
private theorem even_pathLength_of_prism_paths
    (hG : IsBerge G) (hH : IsHyperprism G A B C)
    {a b : Fin 3 → V} (hA : ∀ i, A i = {a i}) (hB : ∀ i, B i = {b i})
    {P : Fin 3 → List V} (hP : ∀ i, IsPathFrom G (P i) (a i) (b i))
    (hSP : ∀ i, A i ∪ B i ∪ C i ⊆ {v : V | v ∈ P i})
    (hpc : ∀ l m : Fin 3, l ≠ m → ∀ u ∈ P l, ∀ v ∈ P m,
        (G.Adj u v ↔ (u = a l ∧ v = a m) ∨ (u = b l ∧ v = b m)))
    (hdisj : ∀ l m : Fin 3, l ≠ m → ∀ u ∈ P l, u ∉ P m)
    (hlen2 : ∀ l : Fin 3, 2 ≤ (P l).length)
    (l : Fin 3) : Even (pathLength (P l)) := by
  obtain ⟨m, hlm⟩ : ∃ m : Fin 3, l ≠ m := by
    rcases fin3_cases l with rfl | rfl | rfl
    exacts [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
  obtain ⟨R, x, y, hR⟩ := exists_isRungFrom hH m
  have ⟨hxA, hyB, hRpath, _⟩ := hR
  have hxa : x = a m := by rwa [hA m] at hxA
  have hyb : y = b m := by rwa [hB m] at hyB
  have hRsub : ∀ u ∈ R, u ∈ P m := fun u hu => hSP m (rung_mem_S hR u hu)
  have hhole : IsHoleList G (P l ++ R.reverse) := by
    refine glue_hole (hP l) (isPathFrom_reverse hRpath) ?_ ?_ ?_
    · intro u hu hcon
      exact hdisj l m hlm u hu (hRsub u (List.mem_reverse.mp hcon))
    · intro u hu v hv
      rw [hpc l m hlm u hu v (hRsub v (List.mem_reverse.mp hv)), hxa, hyb]
      exact or_comm
    · have := hlen2 l
      have := rung_two_le_length hH hR
      simp only [List.length_reverse]
      omega
  have hev : Even ((P l ++ R.reverse).length) := hG.even_of_isHoleList hhole
  simp only [List.length_append, List.length_reverse] at hev
  have hRev : Even (pathLength R) := rung_even hG hH hR
  have e1 : (P l).length = pathLength (P l) + 1 := length_eq_pathLength_add_one (hP l).1
  have e2 : R.length = pathLength R + 1 := length_eq_pathLength_add_one hRpath.1
  rw [e1, e2] at hev
  rw [Nat.even_iff] at hev hRev ⊢
  omega

/-- Three pairwise disjoint paths of length two that cover `V` imply `Nat.card V = 9`. -/
private theorem card_eq_nine_of_three_paths [Finite V]
    {a b : Fin 3 → V} {P : Fin 3 → List V}
    (hP : ∀ i, IsPathFrom G (P i) (a i) (b i))
    (hdisj : ∀ l m : Fin 3, l ≠ m → ∀ u ∈ P l, u ∉ P m)
    (hcov : ∀ v : V, ∃ l : Fin 3, v ∈ P l)
    (hall : ∀ l : Fin 3, (P l).length = 3) :
    Nat.card V = 9 := by
  have := Fintype.ofFinite V
  classical
  have hnodupL : (P 0 ++ P 1 ++ P 2).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨(hP 0).1.nodup, (hP 1).1.nodup, ?_⟩, (hP 2).1.nodup, ?_⟩
    · intro x hx y hy hxy
      exact hdisj 0 1 (by decide) x hx (hxy ▸ hy)
    · intro x hx y hy hxy
      rcases List.mem_append.mp hx with hx' | hx'
      · exact hdisj 0 2 (by decide) x hx' (hxy ▸ hy)
      · exact hdisj 1 2 (by decide) x hx' (hxy ▸ hy)
  have hmemL : ∀ v : V, v ∈ P 0 ++ P 1 ++ P 2 := by
    intro v
    obtain ⟨l, hl⟩ := hcov v
    rcases fin3_cases l with rfl | rfl | rfl
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hl)))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hl)))
    · exact List.mem_append.mpr (Or.inr hl)
  have hu : (P 0 ++ P 1 ++ P 2).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun v => List.mem_toFinset.mpr (hmemL v)
  have hc := List.toFinset_card_of_nodup hnodupL
  rw [hu, Finset.card_univ, ← Nat.card_eq_fintype_card] at hc
  simp only [List.length_append] at hc
  rw [hall 0, hall 1, hall 2] at hc
  omega

/-- Let `G` be a finite Berge graph with a hyperprism where `Aᵢ = {aᵢ}` and `Bᵢ = {bᵢ}`. Suppose
there are paths `Pᵢ` from `aᵢ` to `bᵢ` that contain the strips, cover `G`, and receive all edges
leaving them. Then either `G` is an even prism with exactly nine vertices, or `G` admits a proper
2-join. -/
theorem nine_vertices_or_proper2Join_of_paths [Finite V]
    (hG : IsBerge G) (hH : IsHyperprism G A B C)
    (a b : Fin 3 → V) (hA : ∀ i, A i = {a i}) (hB : ∀ i, B i = {b i})
    (P : Fin 3 → List V)
    (hP : ∀ i, IsPathFrom G (P i) (a i) (b i))
    (hSP : ∀ i, A i ∪ B i ∪ C i ⊆ {v : V | v ∈ P i})
    (hout : ∀ i j : Fin 3, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, G.Adj u v →
        u ∈ A i ∪ B i ∪ C i ∧ v ∈ A j ∪ B j ∪ C j)
    (hcover : {v : V | v ∈ P 0} ∪ {v : V | v ∈ P 1} ∪ {v : V | v ∈ P 2} = Set.univ) :
    ((∃ (a' b' : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a' b' R₁ R₂ R₃ ∧
        {v : V | v ∈ R₁} ∪ {v : V | v ∈ R₂} ∪ {v : V | v ∈ R₃} = Set.univ) ∧
      Nat.card V = 9) ∨
    AdmitsProper2Join G := by
  have ⟨_, hDisjAB, _⟩ := hH
  have hmemA : ∀ (l : Fin 3), a l ∈ A l := fun l => by rw [hA l]; rfl
  have hmemB : ∀ (l : Fin 3), b l ∈ B l := fun l => by rw [hB l]; rfl
  -- The three paths form a prism.
  have hpc : ∀ l m : Fin 3, l ≠ m → ∀ u ∈ P l, ∀ v ∈ P m,
      (G.Adj u v ↔ (u = a l ∧ v = a m) ∨ (u = b l ∧ v = b m)) := by
    intro l m hlm u hu v hv
    constructor
    · intro hadj
      obtain ⟨huS, hvS⟩ := hout l m hlm u hu v hv hadj
      rcases adj_cross_of_isHyperprism hH hlm huS hvS hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hA l] at h1; rw [hA m] at h2
        exact Or.inl ⟨h1, h2⟩
      · rw [hB l] at h1; rw [hB m] at h2
        exact Or.inr ⟨h1, h2⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact complete_A hH hlm (hmemA l) (hmemA m)
      · exact complete_B hH hlm (hmemB l) (hmemB m)
  have hanb : ∀ l m : Fin 3, a l ≠ b m := fun l m h =>
    dl (hDisjAB l m) (hmemA l) (by rw [hB m]; exact h)
  have hform : FormPrism G a b (P 0) (P 1) (P 2) :=
    ⟨fun l m hlm => complete_A hH hlm (hmemA l) (hmemA m),
      fun l m hlm => complete_B hH hlm (hmemB l) (hmemB m), hanb,
      hP 0, hP 1, hP 2,
      hpc 0 1 (by decide), hpc 0 2 (by decide), hpc 1 2 (by decide)⟩
  have hdisj : ∀ l m : Fin 3, l ≠ m → ∀ u ∈ P l, u ∉ P m := fun l m hlm u hu =>
    formPrism_disjoint (R := P) hform hlm u hu
  have hlen2 : ∀ l : Fin 3, 2 ≤ (P l).length := fun l =>
    two_le_length_of_ends_ne (hP l) (hanb l l)
  have heven : ∀ l : Fin 3, Even (pathLength (P l)) :=
    even_pathLength_of_prism_paths hG hH hA hB hP hSP hpc hdisj hlen2
  have hlen3 : ∀ l : Fin 3, 3 ≤ (P l).length := by
    intro l
    have h2 := hlen2 l
    have hE := heven l
    rw [pathLength.eq_1, Nat.even_iff] at hE
    omega
  have hcov : ∀ v : V, ∃ l : Fin 3, v ∈ P l := by
    intro v
    have hv : v ∈ ({v : V | v ∈ P 0} ∪ {v : V | v ∈ P 1} ∪ {v : V | v ∈ P 2}) := by
      rw [hcover]; trivial
    rcases hv with (h | h) | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  -- Either all three paths have length two (giving nine vertices), or some path gives a 2-join.
  by_cases hall : ∀ l : Fin 3, (P l).length = 3
  · exact Or.inl ⟨⟨a, b, P 0, P 1, P 2, ⟨hform, heven 0, heven 1, heven 2⟩, hcover⟩,
      card_eq_nine_of_three_paths hP hdisj hcov hall⟩
  · right
    push Not at hall
    obtain ⟨l, hl⟩ := hall
    have h5 : 5 ≤ (P l).length := by
      have h3 := hlen3 l
      have hE := heven l
      rw [pathLength.eq_1, Nat.even_iff] at hE
      omega
    rcases fin3_cases l with rfl | rfl | rfl
    · exact proper2Join_of_long (i := 0) (j := 1) (k := 2) hP hpc hdisj hcov
        (by decide) (by decide) (by decide) h5
    · exact proper2Join_of_long (i := 1) (j := 0) (k := 2) hP hpc hdisj hcov
        (by decide) (by decide) (by decide) h5
    · exact proper2Join_of_long (i := 2) (j := 0) (k := 1) hP hpc hdisj hcov
        (by decide) (by decide) (by decide) h5

end PaperLib.PerfectGraph
