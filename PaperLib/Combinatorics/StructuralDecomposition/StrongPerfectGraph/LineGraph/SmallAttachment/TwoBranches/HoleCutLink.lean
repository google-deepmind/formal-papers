/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import Mathlib.Tactic.TypeStar

/-!
# Cutting a hole into two paths of a triangle link

This file cuts a hole of `G` into two induced paths that, together with a third path, form the three
paths needed to link a vertex onto a triangle. The first vertex of the hole is deleted, and the
remaining path is cut at one edge whose ends are two vertices of the triangle.

## Main results

* `link_of_hole_cut`: a hole cut at one edge gives two paths of a triangle link

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A hole with its first vertex deleted is a path. -/
private theorem isPathList_hole_drop_one {Z : List V} (hZ : IsHoleList G Z) :
    IsPathList G (Z.drop 1) := by
  obtain ⟨h4, hnd, hadj⟩ := hZ
  have hlen : (Z.drop 1).length = Z.length - 1 := List.length_drop
  refine ⟨?_, List.Nodup.sublist (List.drop_sublist 1 Z) hnd, ?_⟩
  · intro hc
    have h0 : (Z.drop 1).length = 0 := by rw [hc]; rfl
    omega
  · intro i j hi hj
    have hi' : 1 + i < Z.length := by omega
    have hj' : 1 + j < Z.length := by omega
    simp only [List.getElem_drop]
    rw [hadj (1 + i) (1 + j) hi' hj', succ_mod_eq hi', succ_mod_eq hj']
    split_ifs <;> omega

/-- The only edge between the two arcs `(Z.drop 1).take j` and `(Z.drop 1).drop j` of a cut hole is
the cut edge between `Z[j]? = some α` and `Z[j + 1]? = some β`. -/
private theorem adj_between_cut_arcs_iff {Z : List V} {j : ℕ} {α β : V}
    (hZ : IsHoleList G Z) (hj : 1 ≤ j) (hj' : j + 1 < Z.length)
    (hα : Z[j]? = some α) (hβ : Z[j + 1]? = some β)
    (hmemA : ∀ x, x ∈ (Z.drop 1).take j ↔ ∃ i, i < j ∧ Z[1 + i]? = some x)
    (hmemB : ∀ x, x ∈ (Z.drop 1).drop j ↔ ∃ i, 1 + j + i < Z.length ∧ Z[1 + j + i]? = some x) :
    ∀ x ∈ (Z.drop 1).take j, ∀ y ∈ (Z.drop 1).drop j, G.Adj x y ↔ (x = α ∧ y = β) := by
  obtain ⟨_, hnd, hZadj⟩ := hZ
  have key : ∀ (a b : ℕ) (x y : V), Z[a]? = some x → Z[b]? = some y →
      (G.Adj x y ↔ (b = (a + 1) % Z.length ∨ a = (b + 1) % Z.length)) := by
    intro a b x y hx hy
    obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.mp hy
    exact hZadj a b ha hb
  have hinj : ∀ (a b : ℕ) (x : V), Z[a]? = some x → Z[b]? = some x → a = b := by
    intro a b x hx hy
    obtain ⟨ha, hxa⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hb, hxb⟩ := List.getElem?_eq_some_iff.mp hy
    exact hnd.getElem_inj_iff.mp (hxa.trans hxb.symm)
  intro x hx y hy
  obtain ⟨i, hi, hzi⟩ := (hmemA x).mp hx
  obtain ⟨k, hk, hzk⟩ := (hmemB y).mp hy
  rw [key _ _ _ _ hzi hzk, succ_mod_eq (by omega : 1 + i < Z.length),
    succ_mod_eq (by omega : 1 + j + k < Z.length)]
  constructor
  · intro h
    have ⟨hi', hk'⟩ : i = j - 1 ∧ k = 0 := by split_ifs at h <;> omega
    subst hi'; subst hk'
    refine ⟨?_, ?_⟩
    · exact Option.some_injective _ (hzi.symm.trans (by
        have hidx : 1 + (j - 1) = j := by omega
        rw [hidx]; exact hα))
    · exact Option.some_injective _ (hzk.symm.trans (by
        have hidx : 1 + j + 0 = j + 1 := by omega
        rw [hidx]; exact hβ))
  · rintro ⟨rfl, rfl⟩
    have h1 : 1 + i = j := hinj _ _ _ hzi hα
    have h2 : 1 + j + k = j + 1 := hinj _ _ _ hzk hβ
    split_ifs <;> omega

/-- The two arcs of the cut, together with everything the triangle link needs.

`Z` is the hole; its first vertex is deleted, and the cut edge is the one
between positions `j` and `j + 1`, whose ends `α` and `β` are two of the three
triangle vertices.  `R` is the third path, with end `t`. -/
theorem link_of_hole_cut {Z R : List V} {j : ℕ} {α β t v : V}
    (hZ : IsHoleList G Z) (hj : 1 ≤ j) (hj' : j + 1 < Z.length)
    (hα : Z[j]? = some α) (hβ : Z[j + 1]? = some β)
    (hR : IsPathList G R) (hRhead : R.head? = some t)
    (hRZ : ∀ z ∈ R, z ∉ Z)
    (hcross : ∀ z ∈ R, ∀ zz ∈ Z.drop 1, (G.Adj z zz ↔ (z = t ∧ (zz = α ∨ zz = β))))
    (hnA : ∃ i, 1 ≤ i ∧ i ≤ j ∧ ∃ z, Z[i]? = some z ∧ G.Adj v z)
    (hnB : ∃ k, j + 1 ≤ k ∧ k < Z.length ∧ ∃ z, Z[k]? = some z ∧ G.Adj v z)
    (hnR : ∃ z ∈ R, G.Adj v z) :
    VertexCanBeLinkedOntoTriangle G v α β t := by
  classical
  obtain ⟨h4, hnd, hZadj⟩ := hZ
  set L := Z.length with hL
  set W : List V := Z.drop 1 with hW
  have hWlen : W.length = L - 1 := List.length_drop
  have hWpath : IsPathList G W := isPathList_hole_drop_one ⟨h4, hnd, hZadj⟩
  have hWget : ∀ i : ℕ, W[i]? = Z[1 + i]? := fun i => List.getElem?_drop
  set A : List V := W.take j with hA
  set B : List V := W.drop j with hB
  have hAlen : A.length = j := by simp only [hA, List.length_take, hWlen]; omega
  have hBlen : B.length = L - 1 - j := by simp only [hB, List.length_drop, hWlen]
  have hAget : ∀ i : ℕ, i < j → A[i]? = Z[1 + i]? := fun i hi => by
    rw [hA, List.getElem?_take_of_lt hi, hWget]
  have hBget : ∀ i : ℕ, B[i]? = Z[1 + j + i]? := fun i => by
    rw [hB, List.getElem?_drop, hWget]; congr 1; omega
  have hmemA : ∀ x, x ∈ A ↔ ∃ i, i < j ∧ Z[1 + i]? = some x := fun x =>
    ⟨fun hx => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
      obtain ⟨hilt, -⟩ := List.getElem?_eq_some_iff.mp hi
      exact ⟨i, by omega, by rw [← hAget i (by omega)]; exact hi⟩,
     fun ⟨i, hi, hz⟩ => List.mem_iff_getElem?.mpr ⟨i, by rw [hAget i hi]; exact hz⟩⟩
  have hmemB : ∀ x, x ∈ B ↔ ∃ i, 1 + j + i < L ∧ Z[1 + j + i]? = some x := fun x =>
    ⟨fun hx => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
      obtain ⟨hilt, -⟩ := List.getElem?_eq_some_iff.mp hi
      exact ⟨i, by omega, by rw [← hBget i]; exact hi⟩,
     fun ⟨i, _, hz⟩ => List.mem_iff_getElem?.mpr ⟨i, by rw [hBget i]; exact hz⟩⟩
  have hinj : ∀ (a b : ℕ) (x : V), Z[a]? = some x → Z[b]? = some x → a = b := by
    intro a b x hx hy
    obtain ⟨ha, hxa⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hb, hxb⟩ := List.getElem?_eq_some_iff.mp hy
    exact hnd.getElem_inj_iff.mp (hxa.trans hxb.symm)
  have hαA : α ∈ A := (hmemA α).mpr ⟨j - 1, by omega, by
    have hidx : 1 + (j - 1) = j := by omega
    rw [hidx]; exact hα⟩
  have hβB : β ∈ B := (hmemB β).mpr ⟨0, by omega, by
    have hidx : 1 + j + 0 = j + 1 := by omega
    rw [hidx]; exact hβ⟩
  have hdisjAB : ∀ x ∈ A, x ∉ B := by
    intro x hx hx'
    obtain ⟨i, hi, hzi⟩ := (hmemA x).mp hx
    obtain ⟨k, hk, hzk⟩ := (hmemB x).mp hx'
    have := hinj _ _ _ hzi hzk
    omega
  have hAlast : A.getLast? = some α := by
    rw [List.getLast?_eq_getElem?, hAlen, hAget (j - 1) (by omega)]
    have hidx : 1 + (j - 1) = j := by omega
    rw [hidx]; exact hα
  have hBhead : B.head? = some β := by
    rw [List.head?_eq_getElem?, hBget 0]
    have hidx : 1 + j + 0 = j + 1 := by omega
    rw [hidx]; exact hβ
  refine ⟨A, B, R, ⟨isPathList_take hWpath (by omega), isPathList_drop hWpath (by omega), hR⟩,
    ⟨hdisjAB, fun x hx hx' => hRZ x hx' (List.mem_of_mem_drop (List.mem_of_mem_take hx)),
      fun x hx hx' => hRZ x hx' (List.mem_of_mem_drop (List.mem_of_mem_drop hx))⟩,
    ⟨Or.inr hAlast, Or.inl hBhead, Or.inl hRhead⟩,
    ⟨adj_between_cut_arcs_iff ⟨h4, hnd, hZadj⟩ hj hj' hα hβ hmemA hmemB, ?_, ?_⟩, ?_, ?_, hnR⟩
  · intro x hx y hy
    have hxβ : x ≠ β := fun hh => hdisjAB x hx (hh ▸ hβB)
    rw [SimpleGraph.adj_comm, hcross y hy x (List.mem_of_mem_take hx)]
    exact ⟨fun ⟨h1, h2⟩ => h2.elim (fun h => ⟨h, h1⟩) (fun h => absurd h hxβ),
      fun ⟨h1, h2⟩ => ⟨h2, Or.inl h1⟩⟩
  · intro x hx y hy
    have hxα : x ≠ α := fun hh => hdisjAB α hαA (hh ▸ hx)
    rw [SimpleGraph.adj_comm, hcross y hy x (List.mem_of_mem_drop hx)]
    exact ⟨fun ⟨h1, h2⟩ => h2.elim (fun h => absurd h hxα) (fun h => ⟨h, h1⟩),
      fun ⟨h1, h2⟩ => ⟨h2, Or.inr h1⟩⟩
  · obtain ⟨i, hi1, hi2, z, hz, hvz⟩ := hnA
    refine ⟨z, (hmemA z).mpr ⟨i - 1, by omega, ?_⟩, hvz⟩
    have hidx : 1 + (i - 1) = i := by omega
    rw [hidx]; exact hz
  · obtain ⟨k, hk1, hk2, z, hz, hvz⟩ := hnB
    refine ⟨z, (hmemB z).mpr ⟨k - (1 + j), by omega, ?_⟩, hvz⟩
    have hidx : 1 + j + (k - (1 + j)) = k := by omega
    rw [hidx]; exact hz

end PaperLib.PerfectGraph
