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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.MajorVertex.OptimalChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.InteriorAttachment
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.MajorVertex.RungReplacementContradiction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.FromEvenPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Components that see both sides

In the setting of the major vertex theorem for even prisms, delete the prism and a cutset made of
the vertices complete to `Y`, `a 0`, `b 0` and `Y`. No component of the rest attaches both to the
interior of the first path and to one of the other two paths. Otherwise the interior attachment
theorem gives a path that leads to a rung replacement contradiction.

## Main results

* `no_component_attaches_both`: no component attaches to both sides

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- A vertex outside the prism and the cutset cannot be major for the prism when `Y` is maximal. -/
private lemma not_major_outside_cutset (G : SimpleGraph V) (a b : Fin 3 → V) (Y K : Set V)
    (hYanti : AnticonnectedSet G Y) (hYmajor : ∀ y ∈ Y, MajorForPrism G a b y)
    (hYmax : ∀ Z : Set V, Y ⊆ Z → AnticonnectedSet G Z →
      (∀ z ∈ Z, MajorForPrism G a b z) → Z = Y)
    {x : V} (hxK : x ∉ K)
    (hxZ : x ∉ (({z : V | VertexComplete G z Y} \ K) ∪ {a 0, b 0}) ∪ Y) :
    ¬ MajorForPrism G a b x := by
  intro hxmajor
  have hxnotcomplete : ¬ VertexComplete G x Y := fun hc ↦ hxZ (Or.inl (Or.inl ⟨hc, hxK⟩))
  have hanti : AnticonnectedSet G (Y ∪ {x}) :=
    anticonnectedSet_union_singleton hYanti hxnotcomplete
  have hmajor : ∀ z ∈ Y ∪ {x}, MajorForPrism G a b z := by
    rintro z (hzY | rfl)
    · exact hYmajor z hzY
    · exact hxmajor
  have heq := hYmax (Y ∪ {x}) Set.subset_union_left hanti hmajor
  exact hxZ (Or.inr (heq ▸ Or.inr rfl))

omit [DecidableEq V] [Fintype V] in
/-- Symmetric version of `replacement_contradiction_left` for a path attaching to `b 1`, `b 2` and
the first rung, obtained by reversing the rungs and swapping the two triangles. -/
private lemma replacement_contradiction_right [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (Y K : Set V)
    (hprism : IsEvenPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {x : V | x ∈ R 0} ∪ {x : V | x ∈ R 1} ∪ {x : V | x ∈ R 2})
    (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForPrism G a b y)
    (hmin : ∀ (a' b' : Fin 3 → V) (R' : Fin 3 → List V) (Y' : Set V),
      EvenPrismMajorChoice G a' b' R' Y' →
        triangleCompleteCount G a b Y ≤ triangleCompleteCount G a' b' Y')
    (hb₀complete : VertexComplete G (b 0) Y)
    (f : List V) (f₁ fₙ : V) (hf : IsPathFrom G f f₁ fₙ)
    (hfK : ∀ x ∈ f, x ∉ K) (hf₁not : ¬ VertexComplete G f₁ Y)
    (hf₁b₁ : G.Adj f₁ (b 1)) (hf₁b₂ : G.Adj f₁ (b 2))
    (hy : ∃ y ∈ R 0, y ≠ b 0 ∧ G.Adj fₙ y)
    (hother : ∀ x ∈ f, ∀ k ∈ K, k ≠ b 0 → G.Adj x k →
      (x = f₁ ∧ (k = b 1 ∨ k = b 2)) ∨ (x = fₙ ∧ k ∈ R 0)) : False := by
  obtain ⟨hform, heven0, heven1, heven2⟩ := hprism
  let Rrev : Fin 3 → List V := fun i ↦ (R i).reverse
  have hswapPrism : IsEvenPrism G b a (Rrev 0) (Rrev 1) (Rrev 2) := by
    refine ⟨formPrism_swap hform, ?_, ?_, ?_⟩
    · simp only [Rrev, pathLength, List.length_reverse]; exact heven0
    · simp only [Rrev, pathLength, List.length_reverse]; exact heven1
    · simp only [Rrev, pathLength, List.length_reverse]; exact heven2
  have hKrev : K = {x : V | x ∈ Rrev 0} ∪ {x : V | x ∈ Rrev 1} ∪ {x : V | x ∈ Rrev 2} := by
    simp only [Rrev, List.mem_reverse]; exact hK
  have hYmajorSwap : ∀ y ∈ Y, MajorForPrism G b a y := fun y hy ↦
    majorForPrism_swap.2 (hYmajor y hy)
  have hminSwap : ∀ (a' b' : Fin 3 → V) (R' : Fin 3 → List V) (Y' : Set V),
      EvenPrismMajorChoice G a' b' R' Y' →
        triangleCompleteCount G b a Y ≤ triangleCompleteCount G a' b' Y' := by
    intro a' b' R' Y' hgood
    rw [triangleCompleteCount_swap G a b Y]
    exact hmin a' b' R' Y' hgood
  obtain ⟨y, hyR, hyb, hfy⟩ := hy
  have hySwap : ∃ y ∈ Rrev 0, y ≠ b 0 ∧ G.Adj fₙ y := ⟨y, List.mem_reverse.mpr hyR, hyb, hfy⟩
  have hotherSwap : ∀ x ∈ f, ∀ k ∈ K, k ≠ b 0 → G.Adj x k →
      (x = f₁ ∧ (k = b 1 ∨ k = b 2)) ∨ (x = fₙ ∧ k ∈ Rrev 0) := by
    intro x hx k hk hkb hxk
    rcases hother x hx k hk hkb hxk with h | ⟨hxf, hkR⟩
    · exact Or.inl h
    · exact Or.inr ⟨hxf, List.mem_reverse.mpr hkR⟩
  exact replacement_contradiction_left
    G hG b a Rrev Y K hswapPrism hKrev hYne hYanti hYmajorSwap hminSwap hb₀complete
    f f₁ fₙ hf hfK hf₁not hf₁b₁ hf₁b₂ hySwap hotherSwap

omit [DecidableEq V] [Fintype V] in
/-- Let the prism and `Y` be an optimal choice with `a 0` and `b 0` both `Y`-complete. Then no
component outside the prism and the cutset has a neighbour in the interior of the first path and a
neighbour on the second or third path. -/
theorem no_component_attaches_both [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (K' : Set V),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H K' ∧
        NondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) H)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (Y K : Set V)
    (hprism : IsEvenPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {x : V | x ∈ R 0} ∪ {x : V | x ∈ R 1} ∪ {x : V | x ∈ R 2})
    (hYne : Y.Nonempty) (hYanti : AnticonnectedSet G Y)
    (hYmajor : ∀ y ∈ Y, MajorForPrism G a b y)
    (hYmax : ∀ Z : Set V, Y ⊆ Z → AnticonnectedSet G Z →
      (∀ z ∈ Z, MajorForPrism G a b z) → Z = Y)
    (hmin : ∀ (a' b' : Fin 3 → V) (R' : Fin 3 → List V) (Y' : Set V),
      EvenPrismMajorChoice G a' b' R' Y' →
        triangleCompleteCount G a b Y ≤ triangleCompleteCount G a' b' Y')
    (ha₀complete : VertexComplete G (a 0) Y)
    (hb₀complete : VertexComplete G (b 0) Y)
    (C : Set V)
    (hC : IsComponent G
      (K ∪ ((({x : V | VertexComplete G x Y} \ K) ∪ {a 0, b 0}) ∪ Y))ᶜ C)
    (hleft : ∃ s ∈ interior (R 0), ∃ c ∈ C, G.Adj s c)
    (hright : ∃ t ∈ ({x : V | x ∈ R 1} ∪ {x : V | x ∈ R 2}),
      ∃ c ∈ C, G.Adj t c) : False := by
  have := Fintype.ofFinite V
  classical
  have hform := hprism.1
  have hRmemK : ∀ i : Fin 3, ∀ x ∈ R i, x ∈ K := by
    intro i x hx
    rw [hK]
    fin_cases i
    exacts [Or.inl (Or.inl hx), Or.inl (Or.inr hx), Or.inr hx]
  have hCK : C ⊆ Kᶜ := fun x hx hxK ↦ hC.1 hx (Or.inl hxK)
  have hCZ : ∀ x ∈ C,
      x ∉ (({z : V | VertexComplete G z Y} \ K) ∪ {a 0, b 0}) ∪ Y :=
    fun x hx hxZ ↦ hC.1 hx (Or.inr hxZ)
  have hCmajor : ∀ x ∈ C, ¬ MajorForPrism G a b x := fun x hx ↦
    not_major_outside_cutset G a b Y K hYanti hYmajor hYmax (hCK hx) (hCZ x hx)
  obtain ⟨x₁, hx₁int, c₁, hc₁C, hx₁c₁⟩ := hleft
  obtain ⟨x₂, hx₂right, c₂, hc₂C, hx₂c₂⟩ := hright
  have hx₁att : IsAttachment G C K x₁ := ⟨hRmemK 0 x₁ (interior_subset hx₁int), c₁, hc₁C, hx₁c₁⟩
  obtain ⟨i, hi0, hx₂Ri⟩ : ∃ i : Fin 3, i ≠ 0 ∧ x₂ ∈ R i := by
    rcases hx₂right with hx | hx
    · exact ⟨1, by decide, hx⟩
    · exact ⟨2, by decide, hx⟩
  have hx₂notR₀ : x₂ ∉ R 0 := fun hx₂R₀ ↦ formPrism_disjoint hform hi0 x₂ hx₂Ri hx₂R₀
  have hx₂att : IsAttachment G C K x₂ := ⟨hRmemK i x₂ hx₂Ri, c₂, hc₂C, hx₂c₂⟩
  obtain ⟨f, f₁, fₙ, hf, hfC, hcase⟩ :=
    exists_path_of_interior_attachment G hG hK4 a b R K C hform hK hCK hC.2.1
      hCmajor x₁ x₂ hx₁att hx₁int hx₂att hx₂notR₀
  have hfK : ∀ x ∈ f, x ∉ K := fun x hx ↦ hCK (hfC x hx)
  have hf₁C : f₁ ∈ C := hfC f₁ (mem_of_head?_eq_some hf.2.1)
  have hf₁not : ¬ VertexComplete G f₁ Y := fun hc ↦
    hCZ f₁ hf₁C (Or.inl (Or.inl ⟨hc, hCK hf₁C⟩))
  rcases hcase with ⟨hf₁a₁, hf₁a₂, hy, hother⟩ | ⟨hf₁b₁, hf₁b₂, hy, hother⟩
  · exact replacement_contradiction_left
      G hG a b R Y K hprism hK hYne hYanti hYmajor hmin ha₀complete
      f f₁ fₙ hf hfK hf₁not hf₁a₁ hf₁a₂ hy hother
  · exact replacement_contradiction_right
      G hG a b R Y K hprism hK hYne hYanti hYmajor hmin hb₀complete
      f f₁ fₙ hf hfK hf₁not hf₁b₁ hf₁b₂ hy hother

end PaperLib.PerfectGraph
