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
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.CliqueNumber
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Perfect.ColourClass
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A stable set across a star separation

Let the vertices of `K` be split into `X`, `Y` and `B`, where `X` and `Y` are anticomplete and `B`
contains a centre `v` adjacent to every other vertex of `B`. If `K` restricted to `X ∪ B` and to `Y
∪ B` are both perfect, this file finds a stable set through `v` that meets every maximum clique.
Each side has an optimal colouring, and the colour class of `v` meets every maximum clique of that
side. Since `v` sees every other vertex of `B`, both classes meet `B` only in `v`, so their union is
stable. Every clique lies in one side, so the union meets every maximum clique. This is a step in
the proof that a minimum imperfect graph has no star cutset.

## Main results

* `exists_indepSet_meets_maxCliques_of_star_separation`: the stable set

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* V. Chvátal, *Star-cutsets and perfect graphs*, J. Combin. Theory Ser. B 39 (1985) 189–199,
  doi:10.1016/0095-8956(85)90049-8
-/

public section

namespace PaperLib.PerfectGraph

/-- If `U` induces a perfect subgraph and the centre `v` lies in `U`, then the colour
class of `v` in an optimal colouring of `K|U`, pushed back down to `V` along
`Subtype.val`, is a stable subset of `U` containing `v` which meets every maximum
clique of `K` that happens to lie inside `U`. -/
private theorem sideTransversal
    {V : Type*} [Finite V]
    (K : SimpleGraph V) (U : Set V) (v : V) (hvU : v ∈ U)
    (hperf : (K.induce U).IsPerfect) :
    ∃ T : Set V, v ∈ T ∧ T ⊆ U ∧ K.IsIndepSet T ∧
      ∀ Q : Finset V, K.IsClique (↑Q : Set V) → Q.card = K.cliqueNum →
        (↑Q : Set V) ⊆ U → ∃ q : V, q ∈ Q ∧ q ∈ T := by
  have := Fintype.ofFinite V
  classical
  have hchi : (K.induce U).chromaticNumber = (((K.induce U).cliqueNum : ℕ) : ℕ∞) :=
    chromaticNumber_eq_cliqueNum_of_isPerfect (K.induce U) hperf
  obtain ⟨T', hvT', hT'ind, hT'hit⟩ :=
    exists_indepSet_meets_maximum_cliques (K.induce U) ⟨v, hvU⟩ hchi
  refine ⟨Subtype.val '' T', ⟨⟨v, hvU⟩, hvT', rfl⟩, ?_, ?_, ?_⟩
  · rintro z ⟨w, -, rfl⟩
    exact w.2
  · rintro p ⟨p', hp', rfl⟩ q ⟨q', hq', rfl⟩ hpq
    exact hT'ind hp' hq' (fun h => hpq (congrArg Subtype.val h))
  · intro Q hQclique hQcard hQU
    -- carry `Q` up into the subtype `↥U`
    set Q' : Finset ↥U :=
      Q.attach.map ⟨fun a => ⟨a.1, hQU (by simp)⟩,
        by intro a b hab; exact Subtype.ext (by simpa using hab)⟩ with hQ'
    have hcard : Q'.card = Q.card := by
      rw [hQ', Finset.card_map, Finset.card_attach]
    have hclique : (K.induce U).IsClique (↑Q' : Set ↥U) := by
      rintro a ha b hb hab
      simp only [hQ', Finset.coe_map, Set.mem_image, Finset.mem_coe,
        Finset.mem_attach] at ha hb
      obtain ⟨x, -, rfl⟩ := ha
      obtain ⟨y, -, rfl⟩ := hb
      have hxy : (x : V) ≠ (y : V) := fun h => hab (Subtype.ext h)
      exact hQclique x.2 y.2 hxy
    -- `ω(K|U) ≤ ω(K)` because every clique of `K|U` projects to a clique of `K`
    have hle1 : (K.induce U).cliqueNum ≤ K.cliqueNum := by
      obtain ⟨K0, hK0U, hK0clique, hK0card⟩ :=
        exists_clique_card_eq_cliqueNum K U
      rw [← hK0card]
      exact SimpleGraph.IsClique.card_le_cliqueNum (tc := hK0clique)
    have hle2 : Q.card ≤ (K.induce U).cliqueNum :=
      card_le_cliqueNum_induce K hQU hQclique
    have hQ'card : Q'.card = (K.induce U).cliqueNum := by
      rw [hcard]; omega
    obtain ⟨q', hq'Q, hq'T⟩ := hT'hit Q' hclique hQ'card
    refine ⟨q'.1, ?_, ⟨q', hq'T, rfl⟩⟩
    rw [hQ'] at hq'Q
    simp only [Finset.mem_map, Finset.mem_attach,
      true_and] at hq'Q
    obtain ⟨x, hx⟩ := hq'Q
    have hval : (q' : V) = (x : V) := by rw [← hx]; rfl
    rw [hval]
    exact x.2

/-- Let `X`, `Y` and `B` cover the vertices of `K`, with `X` and `Y` disjoint and anticomplete, `v ∈
B`, and `v` adjacent to every other vertex of `B`. If `K` restricted to `X ∪ B` and `K` restricted
to `Y ∪ B` are perfect, then there is a stable set containing `v` that meets every maximum clique of
`K`. -/
theorem exists_indepSet_meets_maxCliques_of_star_separation
    {V : Type*} [Finite V]
    (K : SimpleGraph V) (X Y B : Set V) (v : V)
    (hvB : v ∈ B)
    (hcover : (X ∪ Y) ∪ B = Set.univ)
    (hXYdisj : Disjoint X Y)
    (hXYanti : K.IsAntiCompleteBetween X Y)
    (hcenter : ∀ b ∈ B, b ≠ v → K.Adj v b)
    (hperfectX : (K.induce (X ∪ B)).IsPerfect)
    (hperfectY : (K.induce (Y ∪ B)).IsPerfect) :
    ∃ S : Set V, v ∈ S ∧ K.IsIndepSet S ∧
      ∀ Q : Finset V, K.IsClique (↑Q : Set V) → Q.card = K.cliqueNum →
        ∃ q : V, q ∈ Q ∧ q ∈ S := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨TX, hvTX, hTXU, hTXind, hTXhit⟩ :=
    sideTransversal K (X ∪ B) v (Or.inr hvB) hperfectX
  obtain ⟨TY, hvTY, hTYU, hTYind, hTYhit⟩ :=
    sideTransversal K (Y ∪ B) v (Or.inr hvB) hperfectY
  have hTXB : ∀ b ∈ TX, b ∈ B → b = v := by
    intro b hbT hbB
    by_contra hbv
    exact hTXind hvTX hbT (fun h => hbv h.symm) (hcenter b hbB hbv)
  have hTYB : ∀ b ∈ TY, b ∈ B → b = v := by
    intro b hbT hbB
    by_contra hbv
    exact hTYind hvTY hbT (fun h => hbv h.symm) (hcenter b hbB hbv)
  have hcross : ∀ p ∈ TX, ∀ q ∈ TY, p ≠ q → ¬ K.Adj p q := by
    intro p hp q hq hpq
    by_cases hpB : p ∈ B
    · have hpv : p = v := hTXB p hp hpB
      rw [hpv]
      have hvq : v ≠ q := by rw [← hpv]; exact hpq
      exact hTYind hvTY hq hvq
    · have hpX : p ∈ X := by
        rcases (Set.mem_union p X B).mp (hTXU hp) with h | h
        · exact h
        · exact absurd h hpB
      by_cases hqB : q ∈ B
      · have hqv : q = v := hTYB q hq hqB
        rw [hqv]
        have hpv : p ≠ v := by rw [← hqv]; exact hpq
        exact hTXind hp hvTX hpv
      · have hqY : q ∈ Y := by
          rcases (Set.mem_union q Y B).mp (hTYU hq) with h | h
          · exact h
          · exact absurd h hqB
        exact hXYanti hpX hqY
  refine ⟨TX ∪ TY, Or.inl hvTX, ?_, ?_⟩
  · intro p hp q hq hpq
    rcases (Set.mem_union p TX TY).mp hp with hp | hp <;>
      rcases (Set.mem_union q TX TY).mp hq with hq | hq
    · exact hTXind hp hq hpq
    · exact hcross p hp q hq hpq
    · exact fun hadj => hcross q hq p hp (Ne.symm hpq) hadj.symm
    · exact hTYind hp hq hpq
  · intro Q hQclique hQcard
    by_cases hQX : ∃ x, x ∈ Q ∧ x ∈ X
    · obtain ⟨x, hxQ, hxX⟩ := hQX
      have hQU : (↑Q : Set V) ⊆ X ∪ B := by
        intro z hz
        have hzc : z ∈ (X ∪ Y) ∪ B := by rw [hcover]; trivial
        rcases (Set.mem_union z (X ∪ Y) B).mp hzc with hzXY | hzB
        · rcases (Set.mem_union z X Y).mp hzXY with hzX | hzY
          · exact Or.inl hzX
          · exfalso
            have hxz : x ≠ z := by
              rintro rfl
              exact Set.disjoint_left.mp hXYdisj hxX hzY
            exact hXYanti hxX hzY (hQclique (by simpa using hxQ) hz hxz)
        · exact Or.inr hzB
      obtain ⟨q, hqQ, hqT⟩ := hTXhit Q hQclique hQcard hQU
      exact ⟨q, hqQ, Or.inl hqT⟩
    · have hQU : (↑Q : Set V) ⊆ Y ∪ B := by
        intro z hz
        have hzc : z ∈ (X ∪ Y) ∪ B := by rw [hcover]; trivial
        rcases (Set.mem_union z (X ∪ Y) B).mp hzc with hzXY | hzB
        · rcases (Set.mem_union z X Y).mp hzXY with hzX | hzY
          · exact absurd ⟨z, by simpa using hz, hzX⟩ hQX
          · exact Or.inl hzY
        · exact Or.inr hzB
      obtain ⟨q, hqQ, hqT⟩ := hTYhit Q hQclique hQcard hQU
      exact ⟨q, hqQ, Or.inr hqT⟩

end PaperLib.PerfectGraph
