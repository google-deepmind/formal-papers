/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Saturation.K4.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Saturation.K4.OddHoleArguments
import Mathlib.Tactic.TypeStar

/-!
# The changed rung has length zero

Let `J` be `K₄` with vertices `a, b, c, d`, and let the choices of rungs `R` and `R'` differ only on
`ab`. Let `y` be a vertex outside the system that is adjacent to the end of `R a b` in `N b` and has
no neighbour on `R' a b`. Suppose that for `u ∈ {a, b}` and `v ∈ {c, d}`, the only neighbour of `y`
on `R' u v` is its end in `N v`, and that `R' b c` and `R' c d` have length zero. This file shows
that `R a b` has length zero. Otherwise its two ends differ. If the end in `N b` has no neighbour on
`R' a b`, then it lies on an odd hole through `y`. If it has one, then `y` can be linked onto the
triangle of first ends at `a` in the choice `R'`, against the result on linking a vertex onto a
triangle.

## Main results

* `pathLength_changed_rung_eq_zero`: the changed rung has length zero

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
  {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}
  {R R' : U → U → List V} {r r' : U → U → V}

omit [Fintype U] [DecidableEq V] [Fintype V] in
/-- If `r b a ∉ N a`, then `r b a` has no neighbour on `R' b a`, since otherwise `y` would link onto
the triangle of first ends at `a`. -/
private theorem not_adj_end_rung_of_not_mem_N [Finite U] [Finite V]
    (hG : IsBerge G) (hJ : IsKConnected J 3) (hSN : IsJStripSystem G J S N)
    (hR' : ∀ u v, J.Adj u v → IsUVRung G J S N u v (R' u v))
    (hsym' : ∀ u v, J.Adj u v → R' v u = (R' u v).reverse)
    (h' : RungEnds G J S N R' r')
    {a b c d : U} (hab : J.Adj a b) (hac : J.Adj a c) (had : J.Adj a d)
    (hbc : J.Adj b c) (hbd : J.Adj b d) (hcd : J.Adj c d)
    {y t : V} (hyt : G.Adj y t)
    (hnone : ∀ x ∈ R' a b, ¬ G.Adj y x)
    (hclean : ∀ u, u = a ∨ u = b → ∀ v, v = c ∨ v = d →
      ∀ x ∈ R' u v, G.Adj y x ↔ x = r' v u)
    (hcdzero : pathLength (R' c d) = 0)
    (htout : ∀ v, v = c ∨ v = d → t ∉ R' a v)
    (htanti : ∀ v, v = c ∨ v = d → ∀ x ∈ R' a v, ¬ G.Adj t x) :
    ∀ x ∈ R' b a, ¬ G.Adj t x := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  have hbadA : ¬ (G.Adj y (r' a d) ∧ G.Adj y (r' a c)) := by
    rintro ⟨hyd, hyc⟩
    have hzad := (h'.zero_iff had).mpr
      ((hclean a (Or.inl rfl) d (Or.inr rfl) _ (h'.head_mem had)).mp hyd)
    have hzac := (h'.zero_iff hac).mpr
      ((hclean a (Or.inl rfl) c (Or.inl rfl) _ (h'.head_mem hac)).mp hyc)
    have hp := odd_sum_rung_lengths_triangle hG hJ hSN hR' hac hcd had.symm
    rw [hzac, hcdzero, hsym' a d had] at hp
    simp only [pathLength, List.length_reverse] at hzad hp
    rw [hzad] at hp
    simp at hp
  have hsba_ad : s(b, a) ≠ s(a, d) := by simp [hab.ne', had.ne, hbd.ne]
  have hsba_ac : s(b, a) ≠ s(a, c) := by simp [hab.ne', hac.ne, hbc.ne]
  have hsad_ac : s(a, d) ≠ s(a, c) := by simp [hac.ne, had.ne', hcd.ne']
  have hPQ : ∀ x ∈ R' b a, ∀ w ∈ R' a d, G.Adj x w ↔ x = r' a b ∧ w = r' a d := fun x hx w hw =>
    h'.cross hSN hab had hbd.ne x (by simpa [hsym' a b hab] using hx) w hw
  have hPC : ∀ x ∈ R' b a, ∀ w ∈ R' a c, G.Adj x w ↔ x = r' a b ∧ w = r' a c := fun x hx w hw =>
    h'.cross hSN hab hac hbc.ne x (by simpa [hsym' a b hab] using hx) w hw
  exact no_neighbor_of_triangle_link hG
    (h'.path b a hab.symm).isPathList (h'.path a d had).isPathList (h'.path a c hac).isPathList
    (h'.path b a hab.symm).getLast?_eq (h'.path a d had).head?_eq (h'.path a c hac).head?_eq
    (h'.disjoint hSN hab.symm had hsba_ad) (h'.disjoint hSN hab.symm hac hsba_ac)
    (h'.disjoint hSN had hac hsad_ac) hPQ hPC (h'.cross hSN had hac hcd.ne')
    (htout d (Or.inr rfl)) (htout c (Or.inl rfl))
    (htanti d (Or.inr rfl)) (htanti c (Or.inl rfl)) hyt
    ⟨r' d a, h'.last_mem had, (hclean a (Or.inl rfl) d (Or.inr rfl) _ (h'.last_mem had)).mpr rfl⟩
    ⟨r' c a, h'.last_mem hac, (hclean a (Or.inl rfl) c (Or.inl rfl) _ (h'.last_mem hac)).mpr rfl⟩
    (hnone _ (h'.head_mem hab)) hbadA

omit [Fintype U] [DecidableEq V] [Fintype V] in
/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected, and let `a,
b, c, d` be four pairwise adjacent vertices of `J`. Let `R` and `R'` be choices of rungs with named
ends `r` and `r'`, where `R'` is symmetric. Let `y` be a vertex outside the system that is adjacent
to `r b a` and has no neighbour on `R' a b`. Suppose that for `u ∈ {a, b}` and `v ∈ {c, d}`, the
only neighbour of `y` on `R' u v` is `r' v u`. If `R' b c` and `R' c d` have length zero, then `R a
b` has length zero. -/
theorem pathLength_changed_rung_eq_zero [Finite U] [Finite V]
    (hG : IsBerge G) (hJ : IsKConnected J 3) (hSN : IsJStripSystem G J S N)
    (hR' : ∀ u v, J.Adj u v → IsUVRung G J S N u v (R' u v))
    (hsym' : ∀ u v, J.Adj u v → R' v u = (R' u v).reverse)
    (h : RungEnds G J S N R r) (h' : RungEnds G J S N R' r')
    {a b c d : U} (hab : J.Adj a b) (hac : J.Adj a c) (had : J.Adj a d)
    (hbc : J.Adj b c) (hbd : J.Adj b d) (hcd : J.Adj c d)
    {y : V} (hy : y ∉ stripSystemVertices J S)
    (hyt : G.Adj y (r b a))
    (hnone : ∀ x ∈ R' a b, ¬ G.Adj y x)
    (hclean : ∀ u, u = a ∨ u = b → ∀ v, v = c ∨ v = d →
      ∀ x ∈ R' u v, G.Adj y x ↔ x = r' v u)
    (hbczero : pathLength (R' b c) = 0) (hcdzero : pathLength (R' c d) = 0) :
    pathLength (R a b) = 0 := by
  have := Fintype.ofFinite U
  classical
  have := Fintype.ofFinite V
  by_contra hpos
  have hendsne : r a b ≠ r b a := fun he => hpos ((h.zero_iff hab).mpr he)
  have htNa : r b a ∉ N a := fun ht =>
    hendsne ((h.first a b hab _ (h.last_mem hab)).mp ht).symm
  have htS : r b a ∈ S a b := h.sub a b hab _ (h.last_mem hab)
  have htNb := h.head_N hab.symm
  have hbdo : Odd (pathLength (R' b d)) := by
    have hp := odd_sum_rung_lengths_triangle hG hJ hSN hR' hbc hcd hbd.symm
    rw [hbczero, hcdzero, hsym' b d hbd] at hp
    simpa [pathLength] using hp
  have hbdne : r' b d ≠ r' d b := fun he => by
    have hz := (h'.zero_iff hbd).mpr he
    rw [hz] at hbdo
    simp at hbdo
  have hzNd : r' b d ∉ N d := fun hz =>
    hbdne ((h'.last b d hbd _ (h'.head_mem hbd)).mp hz)
  have hyz : ¬ G.Adj y (r' b d) := fun hz =>
    hbdne ((hclean b (Or.inr rfl) d (Or.inr rfl) _ (h'.head_mem hbd)).mp hz)
  have hsab_ad : s(a, b) ≠ s(a, d) := by simp [hab.ne', had.ne, hbd.ne]
  have hsab_ac : s(a, b) ≠ s(a, c) := by simp [hab.ne', hac.ne, hbc.ne]
  have hsba_ad : s(b, a) ≠ s(a, d) := by simp [hab.ne', had.ne, hbd.ne]
  have hsbd_ba : s(b, d) ≠ s(b, a) := by simp [hab.ne', had.ne', hbd.ne']
  have hsbd_ad : s(b, d) ≠ s(a, d) := by simp [hab.ne', had.ne', hbd.ne]
  have htout : ∀ v, v = c ∨ v = d → r b a ∉ R' a v := by
    rintro v (hv | hv) hx <;> subst v
    · exact Set.disjoint_left.mp (strip_disjoint hSN hab hac hsab_ac) htS (h'.sub a c hac _ hx)
    · exact Set.disjoint_left.mp (strip_disjoint hSN hab had hsab_ad) htS (h'.sub a d had _ hx)
  have htanti : ∀ v, v = c ∨ v = d → ∀ x ∈ R' a v, ¬ G.Adj (r b a) x := by
    rintro v (hv | hv) x hx htx <;> subst v
    · exact htNa (mem_N_of_adj hSN hab hac hbc.ne htS (h'.sub a c hac _ hx) htx).1
    · exact htNa (mem_N_of_adj hSN hab had hbd.ne htS (h'.sub a d had _ hx) htx).1
  have hPno : ∀ x ∈ R' b a, ¬ G.Adj y x := fun x hx =>
    hnone x (by simpa [hsym' a b hab] using hx)
  have hPQ : ∀ x ∈ R' b a, ∀ w ∈ R' a d, G.Adj x w ↔ x = r' a b ∧ w = r' a d := fun x hx w hw =>
    h'.cross hSN hab had hbd.ne x (by simpa [hsym' a b hab] using hx) w hw
  have htP : ∀ x ∈ R' b a, ¬ G.Adj (r b a) x :=
    not_adj_end_rung_of_not_mem_N hG hJ hSN hR' hsym' h' hab hac had hbc hbd hcd
      hyt hnone hclean hcdzero htout htanti
  have hzP : ∀ x ∈ R' b a, G.Adj (r' b d) x ↔ x = r' b a := fun x hx => by
    simpa using h'.cross hSN hbd hab.symm had.ne' (r' b d) (h'.head_mem hbd) x hx
  have hzQ : ∀ x ∈ R' a d, ¬ G.Adj (r' b d) x := fun x hx hzx => hzNd <|
    (mem_N_of_adj hSN hbd.symm had.symm hab.ne'
      (by rw [strip_symm hSN hbd.symm]; exact h'.head_strip hbd)
      (by rw [strip_symm hSN had.symm]; exact h'.sub a d had x hx) hzx).1
  have hyout : ∀ u v, J.Adj u v → y ∉ R' u v := fun u v huv hyR =>
    hy (strip_subset_vertices huv (h'.sub u v huv y hyR))
  have htz : G.Adj (r b a) (r' b d) :=
    stripSystemNuv_complete hSN hab.symm hbd had.ne ⟨htNb, h.head_strip hab.symm⟩
      ⟨h'.head_N hbd, h'.head_strip hbd⟩
  have hpar : Even (pathLength (R' b a) + pathLength (R' a d)) := by
    have hp := odd_sum_rung_lengths_triangle hG hJ hSN hR' hab.symm had hbd.symm
    rw [hsym' b d hbd] at hp
    simp only [pathLength, List.length_reverse, Nat.odd_iff] at hp hbdo
    simp only [pathLength, Nat.even_iff]
    omega
  exact short_case_hole_absurd hG
    (h'.path b a hab.symm) (h'.path a d had)
    (h'.disjoint hSN hab.symm had hsba_ad) hPQ hPno
    (hclean a (Or.inl rfl) d (Or.inr rfl)) htP (htanti d (Or.inr rfl)) hzP hzQ
    ⟨hyout b a hab.symm, hyout a d had⟩
    ⟨fun ht => hPno _ ht hyt, htout d (Or.inr rfl)⟩
    ⟨fun hz => h'.disjoint hSN hbd hab.symm hsbd_ba _ (h'.head_mem hbd) hz,
      fun hz => h'.disjoint hSN hbd had hsbd_ad _ (h'.head_mem hbd) hz⟩
    hyt htz hyz hpar

end PaperLib.PerfectGraph
