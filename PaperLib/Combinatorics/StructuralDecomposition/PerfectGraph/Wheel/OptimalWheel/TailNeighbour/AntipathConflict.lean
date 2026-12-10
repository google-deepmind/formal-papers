/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.MinimalSegment
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.BasicFacts
import Mathlib.Tactic.TypeStar

/-!
# The antipath through the hub gives a contradiction

Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. An
even antipath `z-L-y` as in the previous step, with `L` from `u₁` to `x_{t+1}` through `X_t`, is
impossible.

## Main results

* `false_of_antipath_from_first_vertex`: the antipath cannot exist

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Appending `y` to the antipath `L` yields an odd antipath from `u₁` to `y`. -/
private theorem antipath_concat_y {V : Type*} {G : SimpleGraph V}
    {L : List V} {A X : Set V} {z y u₁ q : V}
    (hL : IsPathFrom Gᶜ L u₁ q) (hLint : ∀ w ∈ interior L, w ∈ X)
    (hext : IsPathFrom Gᶜ (z :: (L ++ [y])) z y)
    (heven : Even (pathLength (z :: (L ++ [y]))))
    (hcon : VertexAnticomplete G y (A ∪ {q}))
    (hqy : q ≠ y) (hyu₁ : G.Adj y u₁) (hyX : VertexComplete G y X) :
    IsPathFrom Gᶜ (L ++ [y]) u₁ y ∧ Odd (pathLength (L ++ [y])) := by
  have hyL : y ∉ L := by
    intro hyL
    have hndtail : (L ++ [y]).Nodup := (List.nodup_cons.mp (path_nodup hext.1)).2
    exact (List.nodup_append.mp hndtail).2.2 y hyL y (by simp) rfl
  have hyq : Gᶜ.Adj y q := (G.compl_adj y q).mpr ⟨hqy.symm, hcon q (Or.inr rfl)⟩
  have hyother : ∀ w ∈ L, w ≠ q → ¬ Gᶜ.Adj y w := by
    intro w hw hwq hyw
    by_cases hwu₁ : w = u₁
    · subst w
      exact ((G.compl_adj y u₁).mp hyw).2 hyu₁
    · have hwint : w ∈ interior L := (mem_interior_iff_of_pathFrom hL).mpr ⟨hw, hwu₁, hwq⟩
      exact ((G.compl_adj y w).mp hyw).2 (hyX w (hLint w hwint))
  refine ⟨isPathFrom_concat hL hyq hyL hyother, ?_⟩
  rw [Nat.even_iff] at heven
  rw [Nat.odd_iff]
  simp only [pathLength, List.length_cons, List.length_append, List.length_nil] at heven ⊢
  omega

/-- No edge on the antipath `L ++ [y]` is complete to `A` in the complement graph. -/
private theorem no_edgeComplete_concat_y {V : Type*} {G : SimpleGraph V}
    {L : List V} {A : Set V} {y u₁ : V} {x : ℕ → V} {t : ℕ}
    (hL : IsPathFrom Gᶜ L u₁ (x (t + 1)))
    (hLint : ∀ w ∈ interior L, w ∈ wheelSystemX x t)
    (hK : IsPathFrom Gᶜ (L ++ [y]) u₁ y)
    (hxNbr : ∀ j ≤ t + 1, ∃ a ∈ A, G.Adj (x j) a)
    (hyu₁ : G.Adj y u₁) :
    ¬ ∃ a ∈ L ++ [y], ∃ b ∈ L ++ [y], EdgeComplete Gᶜ A a b := by
  have hintNotComplete : ∀ w ∈ interior (L ++ [y]), ¬ VertexComplete Gᶜ w A := by
    intro w hw hwAc
    obtain ⟨hwK, hwu₁, hwy⟩ := (mem_interior_iff_of_pathFrom hK).mp hw
    have hwL : w ∈ L := by
      rcases List.mem_append.mp hwK with hwL | hwy'
      · exact hwL
      · exact (hwy (by simpa using hwy')).elim
    by_cases hwq : w = x (t + 1)
    · subst w
      obtain ⟨a, ha, hqa⟩ := hxNbr (t + 1) (le_refl _)
      exact ((G.compl_adj _ a).mp (hwAc a ha)).2 hqa
    · have hwLint : w ∈ interior L := (mem_interior_iff_of_pathFrom hL).mpr ⟨hwL, hwu₁, hwq⟩
      obtain ⟨j, hj, hwj⟩ := hLint w hwLint
      obtain ⟨a, ha, hxa⟩ := hxNbr j (by omega)
      exact ((G.compl_adj w a).mp (hwAc a ha)).2 (by rw [hwj]; exact hxa)
  have hends : ∀ w ∈ L ++ [y], VertexComplete Gᶜ w A → w = u₁ ∨ w = y := by
    intro w hw hwAc
    by_cases hwu₁ : w = u₁
    · exact Or.inl hwu₁
    by_cases hwy : w = y
    · exact Or.inr hwy
    exact (hintNotComplete w ((mem_interior_iff_of_pathFrom hK).mpr ⟨hw, hwu₁, hwy⟩) hwAc).elim
  rintro ⟨a, ha, b, hb, hab, haAc, hbAc⟩
  rcases hends a ha haAc with rfl | rfl <;> rcases hends b hb hbAc with rfl | rfl
  · exact (Gᶜ).irrefl hab
  · exact ((G.compl_adj _ _).mp hab).2 (by simpa using hyu₁.symm)
  · exact ((G.compl_adj _ _).mp hab).2 (by simpa using hyu₁)
  · exact (Gᶜ).irrefl hab

/-- Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`.
Suppose `u` has at least two vertices. Let `L` be an antipath from `u₁` to `x_{t+1}` with interior
in `X_t`, such that `z-L-y` is an antipath of even length that avoids `A_t`. Then we get a
contradiction. -/
theorem false_of_antipath_from_first_vertex
    {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : InF8 G)
    {C T R u r L : List V} {Y A₀ : Set V} {z y u₁ u₂ : V} {x : ℕ → V} {t : ℕ}
    (hT : IsTail G C Y z (x 0) (x 1) T)
    (hTshape : T = z :: y :: R)
    (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1})
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y}))
    (hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t ∪ {x (t + 1)}))
    (hu : IsMinimalTailSegment G z A₀ x t Y T y u)
    (hushape : u = u₁ :: u₂ :: r)
    (hL : IsPathFrom Gᶜ L u₁ (x (t + 1)))
    (hLint : ∀ w ∈ interior L, w ∈ wheelSystemX x t)
    (hext : IsPathFrom Gᶜ (z :: (L ++ [y])) z y)
    (heven : Even (pathLength (z :: (L ++ [y]))))
    (havoid : wheelSystemA G z A₀ x t ⊆ {w : V | w ∈ z :: (L ++ [y])}ᶜ) :
    False := by
  have := Fintype.ofFinite V
  classical
  have hcons := wheel_system_tail_facts hT hTshape hA₀ hhub hu
  obtain ⟨-, -, -, -, hAconn, hzA, -, hxNbr, -, -, -, -, -, hqYy,
    -, hzXq, -, -, hyX, -, -, -, hyu, -⟩ := hcons
  obtain ⟨-, -, -, huAanti, -⟩ := hu
  have hu₁u : u₁ ∈ u := by rw [hushape]; simp
  have hu₁head : u.head? = some u₁ := by rw [hushape]; simp
  have hyu₁ : G.Adj y u₁ := (hyu u₁ hu₁u).mpr hu₁head
  have hu₁Aanti : VertexAnticomplete G u₁ (wheelSystemA G z A₀ x t) := by
    apply huAanti u₁
    rw [hushape]
    cases r <;> simp
  have hqy : x (t + 1) ≠ y := fun hEq => hqYy (hEq ▸ Or.inr rfl)
  obtain ⟨hK, hoddK⟩ := antipath_concat_y hL hLint hext heven hcon hqy hyu₁ hyX
  have hnotA : ∀ {w : V}, w ∈ z :: (L ++ [y]) → w ∉ wheelSystemA G z A₀ x t :=
    fun hw hwA => havoid hwA hw
  have hu₁notA : u₁ ∉ wheelSystemA G z A₀ x t :=
    hnotA (List.mem_cons_of_mem z (List.mem_append_left [y] (isPathFrom_ends_mem hL).1))
  have hynotA : y ∉ wheelSystemA G z A₀ x t := hnotA (by simp)
  have hznotA : z ∉ wheelSystemA G z A₀ x t := hnotA List.mem_cons_self
  have hu₁Ac : VertexComplete Gᶜ u₁ (wheelSystemA G z A₀ x t) := fun a ha =>
    (G.compl_adj u₁ a).mpr ⟨fun hEq => hu₁notA (hEq.symm ▸ ha), hu₁Aanti a ha⟩
  have hyAc : VertexComplete Gᶜ y (wheelSystemA G z A₀ x t) := fun a ha =>
    (G.compl_adj y a).mpr ⟨fun hEq => hynotA (hEq.symm ▸ ha), hcon a (Or.inl ha)⟩
  have hzAc : VertexComplete Gᶜ z (wheelSystemA G z A₀ x t) := fun a ha =>
    (G.compl_adj z a).mpr ⟨fun hEq => hznotA (hEq.symm ▸ ha), hzA a ha⟩
  have hnoedge := no_edgeComplete_concat_y hL hLint hK hxNbr hyu₁
  have ⟨⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hAanti : AnticonnectedSet Gᶜ (wheelSystemA G z A₀ x t) := by
    simpa only [AnticonnectedSet, compl_compl] using hAconn
  obtain ⟨w, hwint, hzw⟩ :=
    exists_interior_adj_of_vertexComplete Gᶜ hBerge.compl (wheelSystemA G z A₀ x t) hAanti
      (L ++ [y]) u₁ y hK (fun w hw => hnotA (List.mem_cons_of_mem z hw))
      hoddK hu₁Ac hyAc hnoedge z hzAc
  obtain ⟨hwK, hwu₁, hwy⟩ := (mem_interior_iff_of_pathFrom hK).mp hwint
  have hwL : w ∈ L := by
    rcases List.mem_append.mp hwK with hwL | hwy'
    · exact hwL
    · exact (hwy (by simpa using hwy')).elim
  by_cases hwq : w = x (t + 1)
  · subst w
    exact ((G.compl_adj z _).mp hzw).2 (hzXq _ (Or.inr rfl))
  · have hwLint : w ∈ interior L := (mem_interior_iff_of_pathFrom hL).mpr ⟨hwL, hwu₁, hwq⟩
    exact ((G.compl_adj z w).mp hzw).2 (hzXq w (Or.inl (hLint w hwLint)))

end PaperLib.PerfectGraph
