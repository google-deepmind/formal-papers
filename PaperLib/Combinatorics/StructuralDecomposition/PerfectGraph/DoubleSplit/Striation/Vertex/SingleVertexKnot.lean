/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.AttachmentTheorem
import Mathlib.Tactic.TypeStar

/-!
# The attachment theorem for a single vertex

Let `f` be a vertex outside a knot in a Berge graph, with no appearance of a `K₄`-enlargement in `G`
or its complement and no overshadowed appearance of `K₄` in either. Suppose `f` has nonadjacent
neighbours on `P₁` and on `Q₁`, no neighbour on `P₂`, and a nonneighbour on each antipath. This file
applies the attachment theorem for knots to `F = {f}`. The nonadjacent pair makes the attachments
nonlocal. The nonneighbours on the antipaths rule out the first and fourth outcomes. A single vertex
is not an odd path, so the third outcome fails. Since `f` misses `P₂`, the second outcome concerns
`P₁`. So `f` copies an end of `P₁` on both antipaths and has a neighbour on `P₁` other than that
end.

## Main results

* `singleton_forces_end_copy`: the vertex copies an end of `P₁`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either. Let `f` be a vertex outside a knot. Suppose `f` has
neighbours `p ∈ P₁` and `q ∈ Q₁` that are not adjacent, has no neighbour in `P₂`, and has a
nonneighbour in `Q₁` and in `Q₂`. Then for one end of `P₁`, say `a₁`, the vertex `f` has a neighbour
in `P₁` other than `a₁` and has the same neighbours as `a₁` in `Q₁ ∪ Q₂`. -/
theorem singleton_forces_end_copy [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ f : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hnoenl : ¬ ∃ (m : ℕ) (J' : SimpleGraph (Fin m)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears G J' ∨ Appears Gᶜ J'))
    (hnoover : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
      (φ : H.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance G H K' φ)
    (hnoovercompl : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V)
      (φ : H.lineGraph ≃g Gᶜ.induce K'),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gᶜ H K' φ)
    (hfK : f ∉ ({v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪
      {v : V | v ∈ Q₂} : Set V))
    (hbad : ∃ p ∈ P₁, ∃ q ∈ Q₁, G.Adj f p ∧ G.Adj f q ∧ ¬ G.Adj p q)
    (hnoP₂ : ∀ p ∈ P₂, ¬ G.Adj f p)
    (hnoQ₁ : ∃ q ∈ Q₁, ¬ G.Adj f q)
    (hnoQ₂ : ∃ q ∈ Q₂, ¬ G.Adj f q) :
    ((∃ p ∈ ({v : V | v ∈ P₁} \ {a₁} : Set V), G.Adj f p) ∧
      ∀ q ∈ ({v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
        (G.Adj f q ↔ G.Adj a₁ q)) ∨
    ((∃ p ∈ ({v : V | v ∈ P₁} \ {b₁} : Set V), G.Adj f p) ∧
      ∀ q ∈ ({v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂} : Set V),
        (G.Adj f q ↔ G.Adj b₁ q)) := by
  classical
  have := Fintype.ofFinite V
  let K : Set V :=
    {v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ Q₁} ∪ {v : V | v ∈ Q₂}
  have hK : KnotInduces P₁ P₂ Q₁ Q₂ K := rfl
  have hFsub : ({f} : Set V) ⊆ Kᶜ := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact hfK
  have hFconn : ConnectedSet G ({f} : Set V) := by
    intro z w
    have hzw : z = w :=
      Subtype.ext ((Set.mem_singleton_iff.mp z.2).trans (Set.mem_singleton_iff.mp w.2).symm)
    subst w
    exact SimpleGraph.Reachable.refl z
  have hFattach : ¬ LocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G ({f} : Set V) K) := by
    rintro ⟨-, -, -, hcomplete⟩
    obtain ⟨p, hpP, q, hqQ, hfp, hfq, hpq⟩ := hbad
    have hpA : p ∈ attachments G ({f} : Set V) K :=
      ⟨Or.inl (Or.inl (Or.inl hpP)), f, rfl, hfp.symm⟩
    have hqA : q ∈ attachments G ({f} : Set V) K :=
      ⟨Or.inl (Or.inr hqQ), f, rfl, hfq.symm⟩
    exact hpq (hcomplete ⟨hpA, Or.inl hpP⟩ ⟨hqA, Or.inl hqQ⟩)
  have hout := attachment_outcomes_of_nonlocal_knot G hG P₁ P₂ Q₁ Q₂
    a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂ K hK hnoenl hnoover
    hnoovercompl ({f} : Set V) hFsub hFconn hFattach
  have hx₁Q₁ : x₁ ∈ Q₁ := (isPathFrom_ends_mem hQ₁).1
  have hy₁Q₁ : y₁ ∈ Q₁ := (isPathFrom_ends_mem hQ₁).2
  have hx₂Q₂ : x₂ ∈ Q₂ := (isPathFrom_ends_mem hQ₂).1
  have hy₂Q₂ : y₂ ∈ Q₂ := (isPathFrom_ends_mem hQ₂).2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcompQQ,
    -, -, -, -, -, -, -, -⟩ := id hknot
  rcases hout with h1 | h2 | h3 | h4
  · obtain ⟨g, hg, hres⟩ := h1
    rw [Set.mem_singleton_iff] at hg
    subst g
    rcases hres.1 with hsub | hsub
    · obtain ⟨q, hq, hnq⟩ := hnoQ₁
      exact (hnq (hsub hq).1).elim
    · obtain ⟨q, hq, hnq⟩ := hnoQ₂
      exact (hnq (hsub hq).1).elim
  · obtain ⟨a, P, P', hcase, R, r₁, r₂, hR, hRF, hsame, -, hnear, -⟩ := h2
    have hr₁ : r₁ = f := by
      exact Set.mem_singleton_iff.mp (hRF r₁ (mem_of_head?_eq_some
          hR.2.1))
    have hr₂ : r₂ = f := by
      exact Set.mem_singleton_iff.mp
        (hRF r₂ (isPathFrom_ends_mem hR).2)
    subst r₁
    subst r₂
    rcases hcase with hc | hc | hc | hc <;>
      simp only [Prod.mk.injEq] at hc <;> obtain ⟨rfl, rfl, rfl⟩ := hc
    · exact Or.inl ⟨hnear, fun q hq => hsame q (hq.elim (fun h => Or.inl (Or.inr h)) Or.inr)⟩
    · exact Or.inr ⟨hnear, fun q hq => hsame q (hq.elim (fun h => Or.inl (Or.inr h)) Or.inr)⟩
    · obtain ⟨p, hp, hadj⟩ := hnear
      exact absurd hadj (hnoP₂ p hp.1)
    · obtain ⟨p, hp, hadj⟩ := hnear
      exact absurd hadj (hnoP₂ p hp.1)
  · obtain ⟨a, b, P, P', -, R, r₁, r₂, hR, hRF, hodd, -⟩ := h3
    have hlen : R.length ≤ 1 := by
      by_contra hc
      push Not at hc
      have h0 : R[0]'(by omega) = f :=
        Set.mem_singleton_iff.mp (hRF _ (List.getElem_mem (by omega)))
      have h1 : R[1]'(by omega) = f :=
        Set.mem_singleton_iff.mp (hRF _ (List.getElem_mem (by omega)))
      exact path_ne_of_ne_index hR.1 (by omega)
          (by omega)
        (by omega : (0 : ℕ) ≠ 1) (h0.trans h1.symm)
    have hz : pathLength R = 0 := by
      simp only [pathLength]
      omega
    rw [hz] at hodd
    simp at hodd
  · obtain ⟨x, y, Q', hcase, g, hg, hsame, -⟩ := h4
    rw [Set.mem_singleton_iff] at hg
    subst g
    rcases hcase with hc | hc | hc | hc <;> simp only [Prod.mk.injEq] at hc
    · obtain ⟨hx, -, hQ'⟩ := hc
      obtain ⟨q, hq, hnq⟩ := hnoQ₂
      have hxQ : x ∈ Q₁ := by rw [hx]; exact hx₁Q₁
      exact (hnq ((hsame q (by rw [hQ']; exact Or.inr hq)).mpr (hcompQQ hxQ hq))).elim
    · obtain ⟨hx, -, hQ'⟩ := hc
      obtain ⟨q, hq, hnq⟩ := hnoQ₂
      have hxQ : x ∈ Q₁ := by rw [hx]; exact hy₁Q₁
      exact (hnq ((hsame q (by rw [hQ']; exact Or.inr hq)).mpr (hcompQQ hxQ hq))).elim
    · obtain ⟨hx, -, hQ'⟩ := hc
      obtain ⟨q, hq, hnq⟩ := hnoQ₁
      have hxQ : x ∈ Q₂ := by rw [hx]; exact hx₂Q₂
      exact (hnq ((hsame q (by rw [hQ']; exact Or.inr hq)).mpr (hcompQQ hq hxQ).symm)).elim
    · obtain ⟨hx, -, hQ'⟩ := hc
      obtain ⟨q, hq, hnq⟩ := hnoQ₁
      have hxQ : x ∈ Q₂ := by rw [hx]; exact hy₂Q₂
      exact (hnq ((hsame q (by rw [hQ']; exact Or.inr hq)).mpr (hcompQQ hq hxQ).symm)).elim

end PaperLib.PerfectGraph
