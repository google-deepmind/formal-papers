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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Saturation.K4.ChangedRung
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.ZeroRungOfDegenerate
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A degenerate line graph from rungs of length zero

Let a choice of rungs `R` form `L(H)`, where `J` is isomorphic to `K₄` with vertices `a, b, c, d`.
If the rungs on `ab`, `bc`, `cd` and `da` all have length zero, then their branches are single edges
that form a 4-cycle through the four branch-vertices, so `L(H)` is degenerate. The second result
reaches this situation when the branch given by the theorem on edge sets with no even track has one
edge. There, the neighbours of `y` on the rungs give rungs of length zero from `a` to one of `c` and
`d`, and from `b` to one of them. The rung on `ab` has length zero by the file on the changed rung,
and `cd` has a rung of length zero by the file on short branches. Since `G` is Berge, the lengths of
the rungs around every triangle of `J` have odd sum. This forces the two other zero rungs to end at
different vertices, so that the four zero rungs form a 4-cycle.

## Main results

* `degenerate_of_zero_four_cycle`: four zero rungs around a 4-cycle
* `degenerate_of_short_attachment`: the degenerate line graph in the short case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U W : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Fintype W]
  {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}
  {R R' : U → U → List V} {r r' : U → U → V} {H : SimpleGraph W}

omit [Fintype U] [DecidableEq V] [Fintype V] [Fintype W] in
/-- Let a choice of rungs `R` form `L(H)`, where `J` is isomorphic to `K₄` with distinct vertices
`a, b, c, d`. If the rungs `R a b`, `R b c`, `R c d` and `R d a` all have length zero, then the
appearance given by `H` is degenerate. -/
theorem degenerate_of_zero_four_cycle [Finite U] [Finite V] [Finite W] (hJ : IsKConnected J 3)
    (hSN : IsJStripSystem G J S N) (hForms : FormsLineGraph G J S N R H)
    (hK4 : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))))
    {a b c d : U} (hnd : [a, b, c, d].Nodup)
    (hcover : ∀ u, u = a ∨ u = b ∨ u = c ∨ u = d)
    (hab : J.Adj a b) (hbc : J.Adj b c) (hcd : J.Adj c d) (hda : J.Adj d a)
    (hzab : pathLength (R a b) = 0) (hzbc : pathLength (R b c) = 0)
    (hzcd : pathLength (R c d) = 0) (hzda : pathLength (R d a) = 0) :
    DegenerateAppearance J H := by
  have := Fintype.ofFinite U
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  obtain ⟨ι, B, hinj, hrange, hbranch, hdict, -⟩ :=
    exists_branch_dictionary_of_formsLineGraph G J hJ S N hSN H R hForms
  refine Or.inl ⟨hK4, ι a, ι b, ι c, ι d, ?_,
    adj_of_zero_length_rung hbranch hdict hab hzab,
    adj_of_zero_length_rung hbranch hdict hbc hzbc,
    adj_of_zero_length_rung hbranch hdict hcd hzcd,
    adj_of_zero_length_rung hbranch hdict hda hzda, ?_⟩
  · simpa only [List.map_cons, List.map_nil] using hnd.map hinj
  · intro w hw
    rw [← hrange] at hw
    obtain ⟨u, rfl⟩ := hw
    rcases hcover u with he | he | he | he <;> rw [he] <;> simp

omit [Fintype U] [DecidableEq V] [Fintype V] [Fintype W] in
/-- Let `J` be isomorphic to `K₄` with vertices `a, b, c, d`, let a choice of rungs `R` with named
ends `r` form `L(H)`, and let `R'` with named ends `r'` be a symmetric choice of rungs that agrees
with `R` off the edge `ab`. Let `y` be a vertex outside the system. Suppose that at every vertex `u`
of `J`, at most one first end `r u v` is not adjacent to `y`. Suppose also that `y` has no neighbour
on `R' a b`, and that for `u ∈ {a, b}` and `v ∈ {c, d}` the only neighbour of `y` on `R' u v` is `r'
v u`. If `R' c d` has length zero, then the appearance given by `H` is degenerate. -/
theorem degenerate_of_short_attachment [Finite U] [Finite V] [Finite W]
    (hG : IsBerge G) (hJ : IsKConnected J 3) (hSN : IsJStripSystem G J S N)
    (hForms : FormsLineGraph G J S N R H)
    (hR' : ∀ u v, J.Adj u v → IsUVRung G J S N u v (R' u v))
    (hsym : ∀ u v, J.Adj u v → R v u = (R u v).reverse)
    (hsym' : ∀ u v, J.Adj u v → R' v u = (R' u v).reverse)
    (h : RungEnds G J S N R r) (h' : RungEnds G J S N R' r')
    (hK4 : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))))
    {a b c d : U} (hab : J.Adj a b) (hac : J.Adj a c) (had : J.Adj a d)
    (hbc : J.Adj b c) (hbd : J.Adj b d) (hcd : J.Adj c d)
    (hcover : ∀ u, u = a ∨ u = b ∨ u = c ∨ u = d)
    (hdiff : ∀ u v, J.Adj u v → s(u, v) ≠ s(a, b) → R u v = R' u v)
    {y : V} (hy : y ∉ stripSystemVertices J S)
    (hsat : ∀ u v w, J.Adj u v → J.Adj u w →
      ¬ G.Adj y (r u v) → ¬ G.Adj y (r u w) → v = w)
    (hnone : ∀ x ∈ R' a b, ¬ G.Adj y x)
    (hclean : ∀ u, u = a ∨ u = b → ∀ v, v = c ∨ v = d →
      ∀ x ∈ R' u v, G.Adj y x ↔ x = r' v u)
    (hcdzero : pathLength (R' c d) = 0) : DegenerateAppearance J H := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  have hcross_adj : ∀ u, u = a ∨ u = b → ∀ v, v = c ∨ v = d → J.Adj u v := by
    intro u hu v hv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> subst u <;> subst v <;> assumption
  have hcross_diff : ∀ u, u = a ∨ u = b → ∀ v, v = c ∨ v = d → R u v = R' u v := by
    intro u hu v hv
    apply hdiff u v (hcross_adj u hu v hv)
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> subst u <;> subst v <;>
      simp [hab.ne, hab.ne', hac.ne', had.ne',
        hbc.ne', hbd.ne']
  have hhead : ∀ u, u = a ∨ u = b → ∀ v, v = c ∨ v = d → r u v = r' u v := by
    intro u hu v hv
    exact rungEnds_head_eq_of_eq h h' (hcross_adj u hu v hv) (hcross_diff u hu v hv)
  have zero_of_head : ∀ u, u = a ∨ u = b → ∀ v, v = c ∨ v = d →
      G.Adj y (r u v) → pathLength (R' u v) = 0 := by
    intro u hu v hv hyuv
    rw [hhead u hu v hv] at hyuv
    exact (h'.zero_iff (hcross_adj u hu v hv)).mpr
      ((hclean u hu v hv _ (h'.head_mem (hcross_adj u hu v hv))).mp hyuv)
  have exists_zero : ∀ u, u = a ∨ u = b →
      pathLength (R' u c) = 0 ∨ pathLength (R' u d) = 0 := by
    intro u hu
    by_cases hc : G.Adj y (r u c)
    · exact Or.inl (zero_of_head u hu c (Or.inl rfl) hc)
    by_cases hd : G.Adj y (r u d)
    · exact Or.inr (zero_of_head u hu d (Or.inr rfl) hd)
    exact (hcd.ne (hsat u c d (hcross_adj u hu c (Or.inl rfl))
      (hcross_adj u hu d (Or.inr rfl)) hc hd)).elim
  have low_b : ¬ (G.Adj y (r b c) ∧ G.Adj y (r b d)) := by
    rintro ⟨hyc, hyd⟩
    have hzc := zero_of_head b (Or.inr rfl) c (Or.inl rfl) hyc
    have hzd := zero_of_head b (Or.inr rfl) d (Or.inr rfl) hyd
    have hp := odd_sum_rung_lengths_triangle hG hJ hSN hR' hbc hcd hbd.symm
    rw [hzc, hcdzero, hsym' b d hbd] at hp
    simp [pathLength, show (R' b d).length - 1 = 0 from hzd] at hp
  have hyt : G.Adj y (r b a) := by
    by_contra ht
    by_cases hc : G.Adj y (r b c)
    · have hd : ¬ G.Adj y (r b d) := fun hd => low_b ⟨hc, hd⟩
      exact had.ne (hsat b a d hab.symm hbd ht hd)
    · exact hac.ne (hsat b a c hab.symm hbc ht hc)
  have hzab : pathLength (R a b) = 0 := by
    rcases exists_zero b (Or.inr rfl) with hzbc | hzbd
    · exact pathLength_changed_rung_eq_zero hG hJ hSN hR' hsym' h h'
        hab hac had hbc hbd hcd hy hyt hnone hclean hzbc hcdzero
    · have hzdc : pathLength (R' d c) = 0 := by rw [hsym' c d hcd]; simpa [pathLength] using hcdzero
      exact pathLength_changed_rung_eq_zero hG hJ hSN hR' hsym' h h'
        hab had hac hbd hbc hcd.symm hy hyt hnone
        (fun u hu v hv => hclean u hu v hv.symm) hzbd hzdc
  have hzcd : pathLength (R c d) = 0 := by
    rw [hdiff c d hcd (by simp [hac.ne', hbc.ne'])]
    exact hcdzero
  have zero_old : ∀ u, u = a ∨ u = b →
      pathLength (R u c) = 0 ∨ pathLength (R u d) = 0 := by
    intro u hu
    rw [hcross_diff u hu c (Or.inl rfl), hcross_diff u hu d (Or.inr rfl)]
    exact exists_zero u hu
  have hnd : [a, b, c, d].Nodup := by simp [hab.ne, hac.ne, had.ne, hbc.ne, hbd.ne, hcd.ne]
  have hzrev : ∀ u v, J.Adj u v → pathLength (R u v) = 0 → pathLength (R v u) = 0 := by
    intro u v huv hz
    rw [hsym u v huv]
    simpa [pathLength] using hz
  have no_same : ∀ v, J.Adj a v → J.Adj b v →
      pathLength (R a v) = 0 → pathLength (R b v) = 0 → False := by
    intro v hav hbv hzav hzbv
    have hp := odd_sum_rung_lengths_triangle hG hJ hSN hForms.1 hab hbv hav.symm
    rw [hzab, hzbv, hzrev a v hav hzav] at hp
    simp at hp
  rcases zero_old a (Or.inl rfl) with hzac | hzad <;>
    rcases zero_old b (Or.inr rfl) with hzbc | hzbd
  · exact (no_same c hac hbc hzac hzbc).elim
  · apply degenerate_of_zero_four_cycle hJ hSN hForms hK4
      (a := a) (b := b) (c := d) (d := c)
    · simp [hab.ne, hac.ne, had.ne, hbc.ne, hbd.ne, hcd.ne']
    · intro u; rcases hcover u with h | h | h | h <;> tauto
    · exact hab
    · exact hbd
    · exact hcd.symm
    · exact hac.symm
    · exact hzab
    · exact hzbd
    · exact hzrev c d hcd hzcd
    · exact hzrev a c hac hzac
  · exact degenerate_of_zero_four_cycle hJ hSN hForms hK4 hnd hcover hab hbc hcd had.symm
      hzab hzbc hzcd (hzrev a d had hzad)
  · exact (no_same d had hbd hzad hzbd).elim

end PaperLib.PerfectGraph
