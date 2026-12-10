/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.K4AppearanceWitness
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.NoMajorVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.FromEvenPrism
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A prism and an attached path give `K₄`

In the first alternative of the theorem on paths attached to a prism, the ends of the path see two
adjacent vertices on two different paths of the prism and there are no other edges. Then `G`
contains an appearance of `K₄`.

## Main results

* `appears_k4_of_prism_path`: the prism and the path give an appearance of `K₄`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- A vertex with at least two neighbors in a triangle that misses the third vertex sees the first.
-/
private theorem adj_first_of_two_neighbors_miss_third {G : SimpleGraph V} {c : Fin 3 → V} {x : V}
    (hc : 2 ≤ (({c 0, c 1, c 2} : Set V) ∩ G.neighborSet x).ncard) (hc2 : ¬ G.Adj x (c 2)) :
    G.Adj x (c 0) := by
  by_contra hc0
  have hsub : ({c 0, c 1, c 2} : Set V) ∩ G.neighborSet x ⊆ ({c 1} : Set V) := by
    rintro z ⟨hz, hzx⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rw [SimpleGraph.mem_neighborSet] at hzx
    rcases hz with rfl | rfl | rfl
    · exact absurd hzx hc0
    · rfl
    · exact absurd hzx hc2
  have hle := Set.ncard_le_ncard hsub (Set.finite_singleton _)
  rw [Set.ncard_singleton] at hle
  omega

omit [DecidableEq V] [Fintype V] in
/-- If the prism is even, no vertex of `f` can be major for the prism. -/
private theorem not_major_of_evenPrism_of_attached_path {G : SimpleGraph V}
    {a b : Fin 3 → V} {R : Fin 3 → List V} {K : Set V} {f : List V} {f₁ fn u u' w w' : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (huu' : G.Adj u u')
    (hw : w ∈ R 1) (hw' : w' ∈ R 1)
    (hno : ∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
      (x = f₁ ∧ (k = u ∨ k = u')) ∨ (x = fn ∧ (k = w ∨ k = w')))
    (hnoR2 : ∀ x ∈ f, ∀ k ∈ R 2, ¬ G.Adj x k)
    (heven : IsEvenPrism G a b (R 0) (R 1) (R 2)) {x : V} (hx : x ∈ f) :
    ¬ MajorForPrism G a b x := by
  obtain ⟨-, -, hab, hR0, -, hR2, -, -, -⟩ := id hprism
  intro hmajor
  have hxa0 := adj_first_of_two_neighbors_miss_third hmajor.1
    (hnoR2 x hx (a 2) (List.mem_of_mem_head? hR2.2.1))
  have hxb0 := adj_first_of_two_neighbors_miss_third hmajor.2
    (hnoR2 x hx (b 2) (List.mem_of_mem_getLast? hR2.2.2))
  have ownR0 : ∀ k ∈ R 0, G.Adj x k → k = u ∨ k = u' := by
    intro k hk hadj
    have hkK : k ∈ K := by rw [hK]; exact Or.inl (Or.inl hk)
    rcases hno x hx k hkK hadj with hx0 | hx1
    · exact hx0.2
    · rcases hx1.2 with rfl | rfl
      · exact False.elim (formPrism_disjoint hprism (by decide : (0 : Fin 3) ≠ 1) k hk hw)
      · exact False.elim (formPrism_disjoint hprism (by decide : (0 : Fin 3) ≠ 1) k hk hw')
  have ha0pair := ownR0 (a 0) (List.mem_of_mem_head? hR0.2.1) hxa0
  have hb0pair := ownR0 (b 0) (List.mem_of_mem_getLast? hR0.2.2) hxb0
  have ha0b0 : G.Adj (a 0) (b 0) := by
    rcases ha0pair with ha | ha <;> rcases hb0pair with hb | hb
    · exact False.elim (hab 0 0 (ha.trans hb.symm))
    · simpa [ha, hb] using huu'
    · simpa [ha, hb] using huu'.symm
    · exact False.elim (hab 0 0 (ha.trans hb.symm))
  have hR0one : pathLength (R 0) = 1 := by
    have hpos : 0 < (R 0).length := path_length_pos hR0.1
    have hfirst : (R 0)[0]'hpos = a 0 := getElem_zero_of_head? hR0.2.1 hpos
    have hlast : (R 0)[(R 0).length - 1]'(by omega) = b 0 :=
      getElem_last_of_getLast? hR0.2.2 hpos
    have hidx := (path_adj_iff hR0.1 hpos
      (show (R 0).length - 1 < (R 0).length by omega)).mp (by rw [hfirst, hlast]; exact ha0b0)
    rw [pathLength.eq_1]
    omega
  have hR0even : Even (pathLength (R 0)) := heven.2.1
  rw [hR0one] at hR0even
  rcases hR0even with ⟨q, hq⟩
  omega

omit [DecidableEq V] [Fintype V] in
/-- Let `f` be a path from `f₁` to `fn` off a prism, where `f₁` sees exactly two adjacent vertices
`u, u'` of the first path, `fn` sees exactly two adjacent vertices `w, w'` of the second path, and
there are no other edges from `f` to the prism. Then `K₄` appears in `G`. -/
theorem appears_k4_of_prism_path [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (a b : Fin 3 → V) (R : Fin 3 → List V)
    (K : Set V) (f : List V) (f₁ fn u u' w w' : V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hf : IsPathFrom G f f₁ fn) (hfK : ∀ x ∈ f, x ∈ Kᶜ)
    (hu : u ∈ R 0) (hu' : u' ∈ R 0) (huu' : G.Adj u u')
    (hf₁u : G.Adj f₁ u) (hf₁u' : G.Adj f₁ u')
    (hw : w ∈ R 1) (hw' : w' ∈ R 1) (hww' : G.Adj w w')
    (hfnw : G.Adj fn w) (hfnw' : G.Adj fn w')
    (hno : ∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
      (x = f₁ ∧ (k = u ∨ k = u')) ∨ (x = fn ∧ (k = w ∨ k = w'))) :
    Appears G (⊤ : SimpleGraph (Fin 4)) := by
  have := Fintype.ofFinite V
  classical
  let F : Set V := {x : V | x ∈ f}
  have hnoR2 : ∀ x ∈ f, ∀ k ∈ R 2, ¬ G.Adj x k := by
    intro x hx k hk hadj
    have hkK : k ∈ K := by rw [hK]; exact Or.inr hk
    rcases hno x hx k hkK hadj with hx0 | hx1
    · rcases hx0.2 with rfl | rfl
      · exact formPrism_disjoint hprism (by decide : (0 : Fin 3) ≠ 2) k hu hk
      · exact formPrism_disjoint hprism (by decide : (0 : Fin 3) ≠ 2) k hu' hk
    · rcases hx1.2 with rfl | rfl
      · exact formPrism_disjoint hprism (by decide : (1 : Fin 3) ≠ 2) k hw hk
      · exact formPrism_disjoint hprism (by decide : (1 : Fin 3) ≠ 2) k hw' hk
  have hR2attachments : ∀ k ∈ attachments G F K, k ∉ R 2 := by
    rintro k ⟨_, x, hx, hkx⟩ hkR2
    exact hnoR2 x hx k hkR2 hkx.symm
  have hfNonmajor : ∀ x ∈ f, ¬ MajorForPrism G a b x :=
    not_major_of_no_attachment_in_third G hG a b R K F hprism hK hfK
      (fun heven x hx => not_major_of_evenPrism_of_attached_path hprism hK
        huu' hw hw' hno hnoR2 heven hx)
      hR2attachments
  obtain ⟨m, H, K', _, happearance, _⟩ :=
    exists_k4_appearance_witness G hG a b R K f f₁ fn u u' w w' hprism hK hf hfK hfNonmajor
      hu hu' huu' hf₁u hf₁u' hw hw' hww' hfnw hfnw' hno
  exact ⟨m, H, K', happearance⟩

end PaperLib.PerfectGraph
