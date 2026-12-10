/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.BalancedOfVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.BalancedTransfer
import Mathlib.Tactic.TypeStar

/-!
# Balanced pairs from a complete vertex

If `F` is connected and anticomplete to `S`, every vertex of `X` has a neighbour in `F`, and some
vertex of `S` is complete to `X` and has no neighbour in `F`, then `(S, X)` is balanced. A balanced
pair admits no leap for an odd path through `S`.

## Main results

* `balanced_of_complete_star`: the pair is balanced
* `not_leap_of_balanced_path`: no leap

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge, `F` connected and anticomplete to `S`, with `S` disjoint from `F ∪ X`, and
every vertex of `X` with a neighbour in `F`. If some `v ∈ S` is complete to `X` and has no neighbour
in `F`, then `(S, X)` is balanced. The pair `(F, X)` is balanced first, and the balance is carried
across `F` to `S`. -/
theorem balanced_of_complete_star [Finite V] {G : SimpleGraph V} (hG : IsBerge G) (S F X : Set V)
    (hFconn : ConnectedSet G F)
    (hFS : G.IsAntiCompleteBetween F S)
    (hSFX : S ⊆ (F ∪ X)ᶜ)
    (hXnbr : ∀ x ∈ X, ∃ f ∈ F, G.Adj x f)
    (v : V) (hvFX : v ∉ F ∪ X)
    (hvX : VertexComplete G v X) (hvF : VertexAnticomplete G v F) :
    Balanced G S X := by
  classical
  have := Fintype.ofFinite V
  have h1 : Balanced G F X :=
    balanced_of_complete_anticomplete_vertex G hG F X v hvFX hvX hvF
  exact (balanced_transfer G hG F X h1 S hSFX).1 hFconn hXnbr hFS

omit [Fintype V] [DecidableEq V] in
/-- If `(S, X)` is balanced, `p` is an odd path whose interior lies in `S` and none of whose
vertices lies in `X`, then no two vertices `a, b ∈ X` form a leap for `p`. -/
theorem not_leap_of_balanced_path {G : SimpleGraph V} {p : List V} {S X : Set V}
    (hbal : Balanced G S X)
    (hint : ∀ w ∈ interior p, w ∈ S)
    (hpX : ∀ w ∈ p, w ∉ X)
    (hodd : Odd (pathLength p))
    {a b : V} (ha : a ∈ X) (hb : b ∈ X)
    (hleap : IsLeapForPath G p a b) : False := by
  classical
  obtain ⟨hp, hlen, hab, hnab, hA, hB⟩ := hleap
  obtain ⟨-, hpnd, -⟩ := id hp
  have hp3 : 3 ≤ p.length := by
    rw [pathLength] at hlen
    omega
  have haP : a ∉ p := fun h => hpX a h ha
  have hbP : b ∉ p := fun h => hpX b h hb
  let M := (p.drop 1).take (p.length - 2)
  have hMlen : M.length = p.length - 2 := by
    simp only [M, List.length_take, List.length_drop]
    omega
  have hidx : p.length - 2 - 1 + 1 = p.length - 2 := by omega
  have hMpath : IsPathList G M := by
    dsimp only [M]
    exact isPathList_take (isPathList_drop hp (k := 1) (by omega)) (by omega)
  have hMhead : M.head? = some (p[1]'(by omega)) := by
    dsimp only [M]
    have h := head?_slice p (i := 1) (j := p.length - 2) (by omega) (by omega)
    rwa [hidx] at h
  have hMlast : M.getLast? = some (p[p.length - 2]'(by omega)) := by
    dsimp only [M]
    have h := getLast?_slice p (i := 1) (j := p.length - 2) (by omega) (by omega)
    rwa [hidx] at h
  have hMmem : ∀ x : V, x ∈ M ↔
      ∃ (k : ℕ) (hk : k < p.length), 1 ≤ k ∧ k ≤ p.length - 2 ∧ p[k]'hk = x := by
    intro x
    dsimp only [M]
    have h := mem_slice_iff p (i := 1) (j := p.length - 2) (x := x) (by omega) (by omega)
    rwa [hidx] at h
  have hMfrom : IsPathFrom G M (p[1]'(by omega)) (p[p.length - 2]'(by omega)) :=
    ⟨hMpath, hMhead, hMlast⟩
  have haM : a ∉ M := fun hm => haP (by
    obtain ⟨k, hk, -, -, rfl⟩ := (hMmem a).mp hm
    exact List.getElem_mem hk)
  have hbM : b ∉ M := fun hm => hbP (by
    obtain ⟨k, hk, -, -, rfl⟩ := (hMmem b).mp hm
    exact List.getElem_mem hk)
  have ha1 : G.Adj a (p[1]'(by omega)) := (hA 1 (by omega)).2 (Or.inr (Or.inl rfl))
  have hb1 : G.Adj b (p[p.length - 2]'(by omega)) :=
    (hB (p.length - 2) (by omega)).2 (Or.inr (Or.inl rfl))
  have haother : ∀ x ∈ M, x ≠ p[1]'(by omega) → ¬ G.Adj a x := by
    intro x hx hne hadj
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := (hMmem x).mp hx
    have hk := (hA k hk).1 hadj
    exact hne (hpnd.getElem_inj_iff.2 (by omega))
  have hbother : ∀ x ∈ M, x ≠ p[p.length - 2]'(by omega) → ¬ G.Adj b x := by
    intro x hx hne hadj
    obtain ⟨k, hk, hk1, hk2, rfl⟩ := (hMmem x).mp hx
    have hk := (hB k hk).1 hadj
    exact hne (hpnd.getElem_inj_iff.2 (by omega))
  let R := a :: (M ++ [b])
  have hR : IsPathFrom G R a b := by
    dsimp only [R]
    exact isPathFrom_cons_concat hMfrom ha1 hb1 hnab hab haM hbM haother hbother
  have hRlen : pathLength R = pathLength p := by
    dsimp only [R]
    rw [pathLength_cons_append_singleton, hMlen]
    simp only [pathLength]
    omega
  have hRint : ∀ x ∈ interior R, x ∈ S := by
    intro x hx
    obtain ⟨hxmem, hxne1, hxne2⟩ := (mem_interior_iff_of_pathFrom hR).1 hx
    rcases mem_cons_append_singleton.mp hxmem with hxa | hxM | hxb
    · exact absurd hxa hxne1
    · obtain ⟨k, hk, hk1, hk2, rfl⟩ := (hMmem x).mp hxM
      exact hint _ (getElem_mem_interior hp hk hk1 (by omega))
    · exact absurd hxb hxne2
  exact hbal.1 a b R ha hb hnab hR hRint (hRlen ▸ hodd)

end PaperLib.PerfectGraph
