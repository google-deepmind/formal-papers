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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import Mathlib.Tactic.TypeStar

/-!
# A balanced pair admits no leap for an even hole

Let `C` be an even hole and `B` a set disjoint from `C` such that `(V(C), B)` is balanced. This file
shows that no two vertices of `B` form a leap for `C`. A leap would give an odd path between two
vertices of `B` with interior in `C`, and the two ends would be nonadjacent, which balance forbids.
This rules out the leap outcome of the Roussel–Rubio lemma in the odd wheel proofs.

## Main results

* `not_leap_of_balanced`: no leap

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The hole `q` with its first and its last vertex removed is an induced path of `G`:
it is a cyclically contiguous block of `q` on `|q| - 2 ≤ |q| - 1` vertices. -/
private theorem isPathList_hole_interior {G : SimpleGraph V} {q : List V}
    (hq : IsHoleList G q) :
    IsPathList G ((q.drop 1).take (q.length - 2)) := by
  have hn : 4 ≤ q.length := hq.four_le_length
  have hMlen : ((q.drop 1).take (q.length - 2)).length = q.length - 2 := by
    simp only [List.length_take, List.length_drop]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hnil
    rw [hnil] at hMlen
    simp only [List.length_nil] at hMlen
    omega
  · exact List.Nodup.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _)) hq.nodup
  · intro s t hs ht
    have hs2 : s < q.length - 2 := by omega
    have ht2 : t < q.length - 2 := by omega
    have es : ((q.drop 1).take (q.length - 2))[s]'hs = q[1 + s]'(by omega) := by
      simp only [List.getElem_take, List.getElem_drop]
    have et : ((q.drop 1).take (q.length - 2))[t]'ht = q[1 + t]'(by omega) := by
      simp only [List.getElem_take, List.getElem_drop]
    have hadj := hq.adj_iff (i := 1 + s) (j := 1 + t) (by omega) (by omega)
    rw [es, et, hadj]
    have m1 : (1 + s + 1) % q.length = 1 + s + 1 := Nat.mod_eq_of_lt (by omega)
    have m2 : (1 + t + 1) % q.length = 1 + t + 1 := Nat.mod_eq_of_lt (by omega)
    rw [m1, m2]
    omega

/-- The middle of a hole `p` is an induced path from `p[1]` to `p[p.length - 2]`. -/
private theorem isPathFrom_hole_interior {G : SimpleGraph V} {p : List V}
    (hp : IsHoleList G p) :
    IsPathFrom G ((p.drop 1).take (p.length - 2))
      (p[1]'(by have := hp.four_le_length; omega))
      (p[p.length - 2]'(by have := hp.four_le_length; omega)) := by
  have hn : 4 ≤ p.length := hp.four_le_length
  have hidx : p.length - 2 - 1 + 1 = p.length - 2 := by omega
  refine ⟨isPathList_hole_interior hp, ?_, ?_⟩
  · have h := head?_slice p (i := 1) (j := p.length - 2) (by omega) (by omega)
    rwa [hidx] at h
  · have h := getLast?_slice p (i := 1) (j := p.length - 2) (by omega) (by omega)
    rwa [hidx] at h

/-- Deleting the edge `s(u, v)` between vertices of `p` does not affect edges incident to a
vertex outside `p`. -/
private theorem deleteEdges_adj_of_notMem {G : SimpleGraph V} {p : List V} {u v w x : V}
    (hu : u ∈ p) (hv : v ∈ p) (hw : w ∉ p) :
    (G.deleteEdges {s(u, v)}).Adj w x ↔ G.Adj w x := by
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  intro hmem
  rw [Set.mem_singleton_iff] at hmem
  rcases Sym2.eq_iff.mp hmem with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact hw hu
  · exact hw hv

/-- The heart of the argument, stated for the *path* `p = C \ uv` directly. -/
private theorem key {G : SimpleGraph V} {p : List V} {B : Set V} {u v a b : V}
    (hp : IsHoleList G p) (heven : Even p.length)
    (hpB : ∀ w ∈ p, w ∉ B)
    (hbal : Balanced G {w : V | w ∈ p} B)
    (ha : a ∈ B) (hb : b ∈ B) (hu : u ∈ p) (hv : v ∈ p)
    (hleap : IsLeapForPath (G.deleteEdges {s(u, v)}) p a b) : False := by
  obtain ⟨-, -, hab_ne, hab_nadj', hAd, hBd⟩ := hleap
  have hn : 4 ≤ p.length := hp.four_le_length
  have hanot : a ∉ p := fun h => hpB a h ha
  have hbnot : b ∉ p := fun h => hpB b h hb
  have hab_nadj : ¬ G.Adj a b := fun h =>
    hab_nadj' ((deleteEdges_adj_of_notMem hu hv hanot).mpr h)
  have hAg : ∀ (k : ℕ) (hk : k < p.length),
      G.Adj a (p[k]'hk) ↔ k = 0 ∨ k = 1 ∨ k = p.length - 1 := fun k hk => by
    rw [← deleteEdges_adj_of_notMem hu hv hanot]; exact hAd k hk
  have hBg : ∀ (k : ℕ) (hk : k < p.length),
      G.Adj b (p[k]'hk) ↔ k = 0 ∨ k = p.length - 2 ∨ k = p.length - 1 := fun k hk => by
    rw [← deleteEdges_adj_of_notMem hu hv hbnot]; exact hBd k hk
  set M : List V := (p.drop 1).take (p.length - 2)
  have hMlen : M.length = p.length - 2 := by
    simp only [M, List.length_take, List.length_drop]; omega
  have hMmem : ∀ x : V, x ∈ M ↔
      ∃ (k : ℕ) (hk : k < p.length), 1 ≤ k ∧ k ≤ p.length - 2 ∧ p[k]'hk = x := by
    intro x
    have hidx : p.length - 2 - 1 + 1 = p.length - 2 := by omega
    have h := mem_slice_iff p (i := 1) (j := p.length - 2) (x := x) (by omega) (by omega)
    rwa [hidx] at h
  have hsubp : ∀ x : V, x ∈ M → x ∈ p := fun x hx => by
    obtain ⟨k, hk, -, -, rfl⟩ := (hMmem x).mp hx; exact List.getElem_mem hk
  have hsother : ∀ x ∈ M, x ≠ p[1]'(by omega) → ¬ G.Adj a x := by
    intro x hx hxne hadj
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := (hMmem x).mp hx
    have hcases := (hAg k hk).mp hadj
    exact hxne (hp.nodup.getElem_inj_iff.mpr (by omega))
  have htother : ∀ x ∈ M, x ≠ p[p.length - 2]'(by omega) → ¬ G.Adj b x := by
    intro x hx hxne hadj
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := (hMmem x).mp hx
    have hcases := (hBg k hk).mp hadj
    exact hxne (hp.nodup.getElem_inj_iff.mpr (by omega))
  have hPth : IsPathFrom G (a :: (M ++ [b])) a b :=
    isPathFrom_cons_concat (isPathFrom_hole_interior hp)
      ((hAg 1 (by omega)).mpr (Or.inr (Or.inl rfl)))
      ((hBg (p.length - 2) (by omega)).mpr (Or.inr (Or.inl rfl)))
      hab_nadj hab_ne (fun h => hanot (hsubp a h)) (fun h => hbnot (hsubp b h)) hsother htother
  have hPlen : pathLength (a :: (M ++ [b])) = p.length - 1 := by
    rw [pathLength_cons_append_singleton, hMlen]; omega
  have hint : ∀ x ∈ interior (a :: (M ++ [b])), x ∈ {w : V | w ∈ p} := by
    intro x hx
    obtain ⟨hx1, hx2, hx3⟩ := (mem_interior_iff_of_pathFrom hPth).mp hx
    rcases mem_cons_append_singleton.mp hx1 with h | h | h
    · exact absurd h hx2
    · exact hsubp x h
    · exact absurd h hx3
  have hodd : Odd (pathLength (a :: (M ++ [b]))) := by
    rw [hPlen, Nat.odd_iff]; obtain ⟨m, hm⟩ := heven; omega
  exact hbal.1 a b _ ha hb hab_nadj hPth hint hodd

/-- **A balanced pair admits no leap for an even hole.**

If `(V(C), B)` is balanced, `C` is a hole of even length none of whose vertices lies in `B`,
and `a, b ∈ B`, then `a, b` is not a leap for `C` at any edge `uv` of `C`. -/
theorem not_leap_of_balanced {G : SimpleGraph V}
    {c : List V} (hc : IsHoleList G c) (heven : Even c.length)
    {B : Set V} (hcB : ∀ w ∈ c, w ∉ B)
    (hbal : Balanced G {w : V | w ∈ c} B)
    {u v a b : V} (ha : a ∈ B) (hb : b ∈ B)
    (hleap : IsLeapForHole G c u v a b) : False := by
  obtain ⟨-, i, hhead, hlast, hlp⟩ := hleap
  refine key (p := c.rotate i) (u := u) (v := v) (isHoleList_rotate hc i)
    (by simpa using heven) (fun w hw => hcB w (List.mem_rotate.mp hw)) ?_ ha hb
    (List.mem_of_mem_getLast? hlast) (List.mem_of_mem_head? hhead) hlp
  rw [setOf_mem_rotate]
  exact hbal

end PaperLib.PerfectGraph
