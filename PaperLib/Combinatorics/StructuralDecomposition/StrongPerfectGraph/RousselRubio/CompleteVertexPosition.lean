/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.VertexOntoTriangle
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.TypeStar

/-!
# Where a complete vertex sees an odd path

Let `P = p₁-⋯-pₙ` be an odd path off `X` whose ends are `X`-complete and with no `X`-complete edge.
Then an `X`-complete vertex is adjacent to `p₁` or `p₂`, or its only neighbour in the interior of
`P` is `pₙ₋₁`.

## Main results

* `adj_first_two_or_only_penultimate`: the two outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Given a leap `(a, b)` in `X` for a path `p` of length at least six starting with `p₁ :: p₂ :: _`
and an `X`-complete vertex `v` seeing some `p[k]` with `1 ≤ k ≤ p.length - 3`, `v` can be linked
onto the triangle `{p₁, p₂, a}`. -/
private theorem linked_onto_triangle_of_leap {G : SimpleGraph V} {X : Set V}
    {p : List V} {p₁ p₂ a b v : V}
    (hp : IsPathList G p) (hn6 : 6 ≤ p.length)
    (hp0 : p[0]'(by omega) = p₁) (hp1 : p[1]'(by omega) = p₂)
    (hpX : ∀ w ∈ p, w ∉ X) (haX : a ∈ X) (hbX : b ∈ X)
    (hleap : IsLeapForPath G p a b) (hv : VertexComplete G v X)
    {k : ℕ} (hk : k < p.length) (hk1 : 1 ≤ k) (hk2 : k ≤ p.length - 3)
    (hwadj : G.Adj v (p[k]'hk)) : VertexCanBeLinkedOntoTriangle G v p₁ p₂ a := by
  obtain ⟨-, -, hab, hnab, hadja, hadjb⟩ := hleap
  have hp₁mem : p₁ ∈ p := hp0 ▸ List.getElem_mem (by omega)
  have hp₂mem : p₂ ∈ p := hp1 ▸ List.getElem_mem (by omega)
  have hanp : a ∉ p := fun h => hpX a h haX
  have hbnp : b ∉ p := fun h => hpX b h hbX
  have hap₁ : G.Adj a p₁ := by rw [← hp0]; exact (hadja 0 (by omega)).mpr (Or.inl rfl)
  have hbp₁ : G.Adj b p₁ := by rw [← hp0]; exact (hadjb 0 (by omega)).mpr (Or.inl rfl)
  have hbp₁ne : b ≠ p₁ := fun h => hbnp (h ▸ hp₁mem)
  have hap₁ne : a ≠ p₁ := fun h => hanp (h ▸ hp₁mem)
  set P₂ : List V := (p.drop 1).take (p.length - 3 - 1 + 1)
  have hP₂list : IsPathList G P₂ := isPathList_slice hp (by omega) (by omega)
  have hP₂head : P₂.head? = some (p[1]'(by omega)) := head?_slice p (by omega) (by omega)
  have hP₂mem : ∀ x, x ∈ P₂ ↔ ∃ (m : ℕ) (hm : m < p.length),
      1 ≤ m ∧ m ≤ p.length - 3 ∧ p[m]'hm = x := fun x => mem_slice_iff p (by omega) (by omega)
  have hP₂sub : ∀ x ∈ P₂, x ∈ p := fun x hx => by
    obtain ⟨m, hm, -, -, rfl⟩ := (hP₂mem x).mp hx; exact List.getElem_mem hm
  refine ⟨[b, p₁], P₂, [a], ⟨isPathList_pair hbp₁, hP₂list, isPathList_singleton G a⟩,
    ⟨?_, ?_, ?_⟩, ⟨Or.inr (by simp), Or.inl (by rw [hP₂head, hp1]), Or.inl (by simp)⟩,
    ⟨?_, ?_, ?_⟩, ⟨⟨b, by simp, hv b hbX⟩,
      ⟨p[k]'hk, (hP₂mem _).mpr ⟨k, hk, hk1, hk2, rfl⟩, hwadj⟩, ⟨a, by simp, hv a haX⟩⟩⟩
  · intro x hx hxP2
    obtain ⟨m, hm, hm1, _, rfl⟩ := (hP₂mem x).mp hxP2
    rcases List.mem_cons.mp hx with hxb | hx'
    · exact hbnp (hxb ▸ List.getElem_mem hm)
    · have hxp1 : p[m]'hm = p[0]'(by omega) := (List.mem_singleton.mp hx').trans hp0.symm
      have := hp.nodup.getElem_inj_iff.mp hxp1; omega
  · intro x hx hxa
    have hxa' : x = a := List.mem_singleton.mp hxa
    rcases List.mem_cons.mp hx with hxb | hx'
    · exact hab (hxa'.symm.trans hxb)
    · exact hap₁ne (hxa'.symm.trans (List.mem_singleton.mp hx'))
  · intro x hx hxa
    exact hanp (List.mem_singleton.mp hxa ▸ hP₂sub x hx)
  · intro x hx y hy
    obtain ⟨m, hm, hm1, hm2, rfl⟩ := (hP₂mem y).mp hy
    rcases List.mem_cons.mp hx with hxb | hx'
    · refine iff_of_false (fun hadjxy => by have := (hadjb m hm).mp (hxb ▸ hadjxy); omega) ?_
      rintro ⟨hc, -⟩; exact hbp₁ne (hxb ▸ hc)
    · rw [List.mem_singleton.mp hx']
      have hEq : p[m]'hm = p₂ ↔ m = 1 := by rw [← hp1]; exact hp.nodup.getElem_inj_iff
      have hAdj : G.Adj p₁ (p[m]'hm) ↔ m = 1 := by
        rw [← hp0, hp.adj_iff (i := 0) (j := m) (by omega) hm]; omega
      rw [hAdj, hEq]; simp
  · intro x hx y hy
    rw [List.mem_singleton.mp hy]
    rcases List.mem_cons.mp hx with hxb | hx'
    · rw [hxb]
      exact iff_of_false (fun h => hnab h.symm) (fun ⟨hc, _⟩ => hbp₁ne hc)
    · rw [List.mem_singleton.mp hx']
      exact iff_of_true hap₁.symm ⟨rfl, rfl⟩
  · intro x hx y hy
    rw [List.mem_singleton.mp hy]
    obtain ⟨m, hm, hm1, hm2, rfl⟩ := (hP₂mem x).mp hx
    have hEq : p[m]'hm = p₂ ↔ m = 1 := by rw [← hp1]; exact hp.nodup.getElem_inj_iff
    have hAdj : G.Adj (p[m]'hm) a ↔ m = 1 :=
      ⟨fun h => by have := (hadja m hm).mp h.symm; omega,
        fun h => ((hadja m hm).mpr (by omega)).symm⟩
    rw [hAdj, hEq]; simp

/-- Let `G` be Berge, let `X` be anticonnected, and let `P` be a path from `p₁` to `pₙ` off `X` with
odd length, such that `p₁` and `pₙ` are `X`-complete, and no edge of `P` is `X`-complete. If `v` is
`X`-complete, then `v` is adjacent to `p₁` or `p₂`, or the only neighbour of `v` in the interior of
`P` is `pₙ₋₁`. This is statement 2.5 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem adj_first_two_or_only_penultimate [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (X :
    Set V)
    (hX : AnticonnectedSet G X)
    (p : List V) (p₁ p₂ pn1 pn : V) (rest : List V)
    (hp : IsPathList G p) (hpdef : p = p₁ :: p₂ :: rest)
    (hpn1 : p.dropLast.getLast? = some pn1) (hpnlast : p.getLast? = some pn)
    (hpX : ∀ w ∈ p, w ∉ X) (hodd : Odd (pathLength p))
    (hcp₁ : VertexComplete G p₁ X) (hcpn : VertexComplete G pn X)
    (hnoedge : ¬ ∃ u ∈ p, ∃ v ∈ p, EdgeComplete G X u v)
    (v : V) (hv : VertexComplete G v X) :
    (G.Adj v p₁ ∨ G.Adj v p₂) ∨
    {w : V | w ∈ interior p ∧ G.Adj v w} = {pn1} := by
  classical
  have hlen2 : 2 ≤ p.length := by rw [hpdef]; simp
  have hhead : p.head? = some p₁ := by rw [hpdef]; rfl
  have hPF : IsPathFrom G p p₁ pn := ⟨hp, hhead, hpnlast⟩
  have hp0 : p[0]'(by omega) = p₁ := getElem_zero_of_head? hhead (by omega)
  have hp1 : p[1]'(by omega) = p₂ := by simp [hpdef]
  have hdl : p.dropLast.length = p.length - 1 := by simp
  have hpn1' : p[p.length - 2]'(by omega) = pn1 := by
    have hlt : p.length - 2 < p.dropLast.length := by omega
    have hidx : p.dropLast.length - 1 = p.length - 2 := by omega
    have h := hpn1
    rw [List.getLast?_eq_getElem?, hidx, List.getElem?_eq_getElem hlt] at h
    exact (List.getElem_dropLast hlt).symm.trans (Option.some_injective _ h)
  by_cases hset : {w : V | w ∈ interior p ∧ G.Adj v w} = {pn1}
  · exact Or.inr hset
  refine Or.inl ?_
  obtain ⟨w0, hw0i, hw0adj⟩ :=
    exists_interior_adj_of_vertexComplete G hG X hX p p₁ pn hPF hpX hodd hcp₁ hcpn hnoedge v hv
  have hex : ∃ w ∈ interior p, G.Adj v w ∧ w ≠ pn1 := by
    by_contra hcon; push Not at hcon
    refine hset (Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun x ⟨hx1, hx2⟩ => hcon x hx1 hx2⟩)
    have he : w0 = pn1 := hcon w0 hw0i hw0adj
    exact ⟨he ▸ hw0i, he ▸ hw0adj⟩
  obtain ⟨w, hwi, hwadj, hwne⟩ := hex
  obtain ⟨k, hk, hk1, hk2, hpk⟩ := exists_getElem_of_mem_interior hp hwi
  have hkne : k ≠ p.length - 2 := fun hkeq =>
    hwne (by rw [← hpk, ← hpn1']; exact hp.nodup.getElem_inj_iff.mpr hkeq)
  have hoddm : pathLength p % 2 = 1 := Nat.odd_iff.mp hodd
  have hlenp : pathLength p = p.length - 1 := pathLength.eq_1 p
  rcases (by omega : pathLength p = 3 ∨ 5 ≤ pathLength p) with hcase3 | hcase5
  · refine Or.inr ?_
    have hpw : p₂ = w := by rw [← hp1, ← hpk]; exact hp.nodup.getElem_inj_iff.mpr (by omega)
    exact hpw ▸ hwadj
  rcases completeEdge_or_leap_or_short_antipath G hG X hX p p₁ pn hPF hpX hodd hcp₁ hcpn with
    hc1 | ⟨-, a, haX, b, hbX, hleap⟩ | ⟨hc3, -⟩
  · exact absurd hc1 hnoedge
  · have hlink := linked_onto_triangle_of_leap hp (by omega) hp0 hp1 hpX haX hbX hleap hv
      hk hk1 (by omega) (hpk.symm ▸ hwadj)
    rcases adj_two_of_linked_onto_triangle G hG v p₁ p₂ a hlink with ⟨h₁, -⟩ | ⟨h₁, -⟩ | ⟨h₂, -⟩
    · exact Or.inl h₁
    · exact Or.inl h₁
    · exact Or.inr h₂
  · omega

end PaperLib.PerfectGraph
