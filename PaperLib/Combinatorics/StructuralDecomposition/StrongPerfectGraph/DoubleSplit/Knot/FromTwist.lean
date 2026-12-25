/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.EndPatterns
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import Mathlib.Tactic.TypeStar

/-!
# A twist gives a knot

In a striation, two strips and two antistrips can form a twist. This file shows that any rungs of
the two strips and any antirungs of the two antistrips then form a knot. The sign of a rung and an
antirung is `0` if their strip and antistrip are parallel, and `1` if they are co-parallel. In a
twist the two strips agree on one antistrip and disagree on the other, so the four signs have odd
sum.

## Main results

* `IsStriation.exists_knot_of_twist`: a twist gives a knot

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- For a twist, let the sign of a strip and an antistrip be `0` if they are parallel and `1` if
they are co-parallel. Then the sum of the four signs is odd. -/
private theorem exists_signs {S T : Fin 2 → StripTriple V}
    (h : IsTwist G (S 0) (S 1) (T 0) (T 1)) :
    ∃ σ : Fin 2 → Fin 2 → Fin 2, σ 0 0 + σ 0 1 + σ 1 0 + σ 1 1 = 1 ∧
      ∀ i j, (σ i j = 0 → ParallelStripAntistrip G (S i) (T j)) ∧
        (σ i j = 1 → CoParallel G (S i) (T j)) := by
  rcases h with ⟨⟨h₁, h₂⟩ | ⟨h₁, h₂⟩, ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩⟩ |
    ⟨⟨h₁, h₂⟩ | ⟨h₁, h₂⟩, ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩⟩
  · exact ⟨![![0, 0], ![0, 1]], by decide, by simp [Fin.forall_fin_two, *]⟩
  · exact ⟨![![0, 1], ![0, 0]], by decide, by simp [Fin.forall_fin_two, *]⟩
  · exact ⟨![![1, 0], ![1, 1]], by decide, by simp [Fin.forall_fin_two, *]⟩
  · exact ⟨![![1, 1], ![1, 0]], by decide, by simp [Fin.forall_fin_two, *]⟩
  · exact ⟨![![0, 0], ![1, 0]], by decide, by simp [Fin.forall_fin_two, *]⟩
  · exact ⟨![![1, 0], ![0, 0]], by decide, by simp [Fin.forall_fin_two, *]⟩
  · exact ⟨![![0, 1], ![1, 1]], by decide, by simp [Fin.forall_fin_two, *]⟩
  · exact ⟨![![1, 1], ![0, 1]], by decide, by simp [Fin.forall_fin_two, *]⟩

/-- Let `P` be a rung of `S` from `p 0` to `p 1`, and let `Q` be an antirung of `T` from `q 0` to
`q 1`. Let `S` and `T` be parallel if `σ` is `0` and co-parallel if `σ` is `1`. Then the ends of `P`
and `Q` see each other as in a knot with this sign. -/
private theorem adj_iff_of_sign {S T : StripTriple V} {P Q : List V} {p q : Fin 2 → V}
    (hP : IsSRung G S P) (hp : IsPathFrom G P (p 0) (p 1)) (hQ : IsSRung Gᶜ T Q)
    (hq : IsPathFrom Gᶜ Q (q 0) (q 1)) {σ : Fin 2} (h₀ : σ = 0 → ParallelStripAntistrip G S T)
    (h₁ : σ = 1 → CoParallel G S T) :
    (∀ t, ∀ u ∈ P, (G.Adj u (q t) ↔ u = p (t + σ))) ∧
      ∀ s, ∀ w ∈ Q, (¬ G.Adj (p s) w ↔ w = q (s + σ + 1)) := by
  obtain ⟨hp₀, hp₁⟩ := hP.ends_mem hp
  obtain ⟨hq₀, hq₁⟩ := hQ.ends_mem hq
  rcases (by decide : ∀ σ : Fin 2, σ = 0 ∨ σ = 1) σ with rfl | rfl
  · have hP' := (h₀ rfl).adj_iff_eq_end hP hp hq₀ hq₁
    have hQ' := (h₀ rfl).not_adj_iff_eq_end hp₀ hp₁ hQ hq
    exact ⟨Fin.forall_fin_two.mpr hP', Fin.forall_fin_two.mpr hQ'⟩
  · have h : ParallelStripAntistrip G S T.reverse := h₁ rfl
    have hP' := h.adj_iff_eq_end hP hp hq₁ hq₀
    have hQ' := h.not_adj_iff_eq_end hp₀ hp₁ (IsSRung.reverse hQ) hq.reverse
    simp only [List.mem_reverse] at hQ'
    exact ⟨Fin.forall_fin_two.mpr hP'.symm, Fin.forall_fin_two.mpr hQ'⟩

/-- Let two strips and two antistrips of a striation form a twist. Then any two rungs of the strips
and any two antirungs of the antistrips are the paths and the antipaths of a knot. -/
theorem IsStriation.exists_knot_of_twist {ι κ : Type*} {S : ι → StripTriple V}
    {T : κ → StripTriple V} (hL : IsStriation G S T) {i : Fin 2 → ι}
    {j : Fin 2 → κ} (hi : i 0 ≠ i 1) (hj : j 0 ≠ j 1)
    (htw : IsTwist G (S (i 0)) (S (i 1)) (T (j 0)) (T (j 1))) {P Q : Fin 2 → List V}
    (hP : ∀ l, IsSRung G (S (i l)) (P l)) (hQ : ∀ l, IsSRung Gᶜ (T (j l)) (Q l)) :
    ∃ k : Knot G, k.P = P ∧ k.Q = Q := by
  have hi' : ∀ l, i l ≠ i (l + 1) := Fin.forall_fin_two.mpr ⟨hi, hi.symm⟩
  have hj' : ∀ l, j l ≠ j (l + 1) := Fin.forall_fin_two.mpr ⟨hj, hj.symm⟩
  have hends : ∀ {H : SimpleGraph V} {S : StripTriple V} {p : List V}, IsSRung H S p →
      ∃ f : Fin 2 → V, IsPathFrom H p (f 0) (f 1) := fun h => by
    obtain ⟨a, b, hab, -⟩ := h.exists_ends
    exact ⟨![a, b], hab⟩
  choose p hp using fun l => hends (hP l)
  choose q hq using fun l => hends (hQ l)
  obtain ⟨σ, hsum, hσ⟩ := exists_signs (S := fun l => S (i l)) (T := fun l => T (j l)) htw
  have hadj := fun l l' =>
    adj_iff_of_sign (hP l) (hp l) (hQ l') (hq l') (hσ l l').1 (hσ l l').2
  have hPS : ∀ l, ∀ v ∈ P l, v ∈ (S (i l)).vertices := fun l v hv =>
    (hP l).mem_vertices hv
  have hQT : ∀ l, ∀ v ∈ Q l, v ∈ (T (j l)).vertices := fun l v hv =>
    (hQ l).mem_vertices hv
  exact ⟨{
    P := P
    Q := Q
    p := p
    q := q
    sign := σ
    isPathFrom := hp
    isAntipathFrom := hq
    one_le_P := fun l => (hL.odd_of_isSRung _ (hP l)).pos
    one_le_Q := fun l => (hL.odd_of_isSRung_compl _ (hQ l)).pos
    disjoint_P := fun l v hv hv' =>
      Set.disjoint_left.mp (hL.disjoint_strips (hi' l)) (hPS l v hv) (hPS _ v hv')
    disjoint := fun l l' v hv hv' =>
      Set.disjoint_left.mp (hL.disjoint_strip_antistrip _ _) (hPS l v hv) (hQT l' v hv')
    anticomplete := fun l u hu w hw => hL.anticomplete_strips (hi' l) (hPS l u hu) (hPS _ w hw)
    complete := fun l u hu w hw => hL.complete_antistrips (hj' l) (hQT l u hu) (hQT _ w hw)
    adj_iff := fun l l' => (hadj l l').1
    not_adj_iff := fun l l' => (hadj l l').2
    sign_sum := hsum }, rfl, rfl⟩

end PaperLib.PerfectGraph
