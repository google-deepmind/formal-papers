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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.BasicFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.FirstSegmentVertex
import Mathlib.Tactic.TypeStar

/-!
# The hole through the first neighbour

Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. Take
the first `uₖ` among `u₁, …, uₙ₋₁` that is adjacent to `x_{t+1}`. Then `z-y-u₁-⋯-uₖ-x_{t+1}-z` is a
hole of length at least six, off `X_t`, whose only `X_t`-complete vertices are `z` and `y`.

## Main results

* `exists_least_neighbour_hole`: the hole

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Two equal indices yield equal elements of a list. -/
private theorem getElem_eq_of_index_eq {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i = j) :
    l[i]'hi = l[j]'hj := by
  subst j
  rfl

/-- The cycle `z-y-u₁-⋯-uₖ-q-z` through the least neighbour `uₖ` of `q` on `u.dropLast` is a
hole. -/
private theorem least_neighbour_isHoleList {V : Type*} {G : SimpleGraph V}
    {u : List V} {z y q : V} {k : ℕ} (hk : k < u.dropLast.length)
    (hqk : G.Adj q (u.dropLast[k]'hk))
    (hkmin : ∀ (j : ℕ) (hj : j < k), ¬ G.Adj q (u.dropLast[j]'(lt_trans hj hk)))
    (hpath : IsPathList G (z :: y :: u))
    (hzu : VertexAnticomplete G z {v : V | v ∈ u})
    (hyu : ∀ v ∈ u, G.Adj y v ↔ u.head? = some v)
    (hzy : G.Adj z y) (hzq : G.Adj z q) (hyq : ¬ G.Adj y q) (hy_ne_q : y ≠ q) :
    IsHoleList G ([z, y] ++ u.take (k + 1) ++ [q]) := by
  have hdropLen : u.dropLast.length = u.length - 1 := List.length_dropLast
  have hkU : k < u.length := by omega
  have huPos : 0 < u.length := by omega
  have htakeLen : (u.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
  have hupath : IsPathList G u := by
    have hdrop := isPathList_drop hpath (k := 2) (by simp only [List.length_cons]; omega)
    simpa using hdrop
  let u₁ := u[0]'huPos
  let uᵢ := u[k]'hkU
  have huHead : u.head? = some u₁ := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem huPos]
  have hprefix : IsPathFrom G (u.take (k + 1)) u₁ uᵢ := by
    refine ⟨isPathList_take hupath (by omega), ?_, ?_⟩
    · rw [List.head?_take, ite_eq_right (by omega), huHead]
    · rw [List.getLast?_take, ite_eq_right (by omega)]
      simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hkU, Option.some_or]
      rfl
  have hqki : G.Adj q uᵢ := by simpa only [uᵢ, List.getElem_dropLast] using hqk
  have hyu₁ : G.Adj y u₁ := (hyu u₁ (List.getElem_mem huPos)).2 huHead
  have hy_not_u : y ∉ u := (List.nodup_cons.mp (List.nodup_cons.mp (path_nodup hpath)).2).1
  have hq_not_u : q ∉ u := fun hqu => hzu q hqu hzq
  have hy_other : ∀ v ∈ u.take (k + 1), v ≠ u₁ → ¬ G.Adj y v := by
    intro v hv hvne hyv
    have hh := (hyu v (List.take_subset _ _ hv)).mp hyv
    exact hvne (Option.some_injective _ (huHead.symm.trans hh)).symm
  have hq_other : ∀ v ∈ u.take (k + 1), v ≠ uᵢ → ¬ G.Adj q v := by
    intro v hv hvne hqv
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
    have hjle : j ≤ k := by rw [htakeLen] at hj; omega
    have hjU : j < u.length := by omega
    have hvj : u[j]'hjU = v := by rw [← hjv]; exact List.getElem_take.symm
    have hjne : j ≠ k := fun heq => by
      subst j; exact hvne (by simpa only [uᵢ] using hvj.symm)
    exact hkmin j (by omega) (by simpa only [List.getElem_dropLast, hvj] using hqv)
  have hmiddle : IsPathFrom G (y :: (u.take (k + 1) ++ [q])) y q :=
    isPathFrom_cons_concat hprefix hyu₁ hqki hyq hy_ne_q
      (fun h => hy_not_u (List.take_subset _ _ h))
      (fun h => hq_not_u (List.take_subset _ _ h)) hy_other hq_other
  have hz_not_middle : z ∉ y :: (u.take (k + 1) ++ [q]) := by
    intro hzmem
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hzmem
    rcases hzmem with rfl | hzpre | rfl
    · exact hzy.ne rfl
    · exact (List.nodup_cons.mp (path_nodup hpath)).1
        (List.mem_cons_of_mem y (List.take_subset _ _ hzpre))
    · exact hzq.ne rfl
  have hz_middle_anti : ∀ v ∈ interior (y :: (u.take (k + 1) ++ [q])), ¬ G.Adj z v := by
    intro v hv
    have hv' := (mem_interior_iff_of_pathFrom hmiddle).mp hv
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv'
    rcases hv'.1 with rfl | hvpre | rfl
    · exact (hv'.2.1 rfl).elim
    · exact hzu v (List.take_subset _ _ hvpre)
    · exact (hv'.2.2 rfl).elim
  have hmiddleLen : 2 ≤ pathLength (y :: (u.take (k + 1) ++ [q])) := by
    simp only [pathLength, List.length_cons, List.length_append, htakeLen]; omega
  have hclose := isHoleList_of_path_add_vertex hmiddle hmiddleLen
    hzy hzq hz_not_middle hz_middle_anti
  simpa only [List.cons_append, List.nil_append, List.append_assoc] using hclose

/-- The least-neighbour hole `H` avoids `X` and its only `X`-complete vertices are `z` and `y`. -/
private theorem least_neighbour_hole_complete {V : Type*} {G : SimpleGraph V}
    {u : List V} {X : Set V} {z y q : V} {k : ℕ}
    (hk : k < u.dropLast.length)
    (hXt : ∀ v ∈ u.dropLast, ¬ VertexComplete G v X)
    (hzX : VertexComplete G z X) (hyX : VertexComplete G y X)
    (hqX : q ∉ X) (hqXnc : ¬ VertexComplete G q X)
    (hu_not_X : ∀ v ∈ u, v ∉ X) :
    let H := [z, y] ++ u.take (k + 1) ++ [q]
    (∀ w ∈ H, w ∉ X) ∧ (∀ w ∈ H, VertexComplete G w X ↔ w = z ∨ w = y) := by
  have hdropLen : u.dropLast.length = u.length - 1 := List.length_dropLast
  have htakeLen : (u.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
  have htake_sub_drop : ∀ v ∈ u.take (k + 1), v ∈ u.dropLast := by
    intro v hv
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
    have hjlt : j < k + 1 := by rw [htakeLen] at hj; exact hj
    have hjdrop : j < u.dropLast.length := by omega
    have heq : (u.take (k + 1))[j]'hj = u.dropLast[j]'hjdrop := by
      rw [List.getElem_take, List.getElem_dropLast]
    rw [← hjv, heq]
    exact List.getElem_mem hjdrop
  have hmemH (v : V) :
      v ∈ ([z, y] ++ u.take (k + 1) ++ [q]) ↔
        v = z ∨ v = y ∨ v ∈ u.take (k + 1) ∨ v = q := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto
  refine ⟨fun v hv => ?_, fun v hv => ⟨fun hvc => ?_, ?_⟩⟩
  · rcases (hmemH v).mp hv with rfl | rfl | hvpre | rfl
    · exact fun hzmem => G.irrefl (hzX v hzmem)
    · exact fun hymem => G.irrefl (hyX v hymem)
    · exact hu_not_X v (List.take_subset _ _ hvpre)
    · exact hqX
  · rcases (hmemH v).mp hv with rfl | rfl | hvpre | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hXt v (htake_sub_drop v hvpre) hvc).elim
    · exact (hqXnc hvc).elim
  · rintro (rfl | rfl)
    · exact hzX
    · exact hyX

/-- Let `G` be in `F₈`, let `(C, Y)` be a wheel, and let `T` be a tail for it that starts `z-y`. Let
`x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no neighbour in
`A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. Suppose `n` is
even, `x_{t+1}` is adjacent to one of `u₁, …, uₙ₋₁`, and none of these is `X_t`-complete. Then there
is a least `k` such that `x_{t+1}` is adjacent to `uₖ`, and `H = z-y-u₁-⋯-uₖ-x_{t+1}-z` is a hole of
length at least six off `X_t` whose only `X_t`-complete vertices are `z` and `y`. -/
theorem exists_least_neighbour_hole
    {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : InF8 G)
    {C T R u : List V} {Y A₀ : Set V} {z y : V} {x : ℕ → V} {t : ℕ}
    (hT : IsTail G C Y z (x 0) (x 1) T)
    (hTshape : T = z :: y :: R)
    (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1})
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y}))
    (hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t ∪ {x (t + 1)}))
    (hu : IsMinimalTailSegment G z A₀ x t Y T y u)
    (hlen : Even u.length)
    (hadj : ∃ v ∈ u.dropLast, G.Adj (x (t + 1)) v)
    (hXt : ∀ v ∈ u.dropLast, ¬ VertexComplete G v (wheelSystemX x t)) :
    ∃ (k : ℕ) (hk : k < u.dropLast.length),
      G.Adj (x (t + 1)) (u.dropLast[k]'hk) ∧
      (∀ (j : ℕ) (hj : j < k),
        ¬ G.Adj (x (t + 1)) (u.dropLast[j]'(lt_trans hj hk))) ∧
      let H := [z, y] ++ u.take (k + 1) ++
          [x (t + 1)]
      IsHoleList G H ∧
      6 ≤ holeLength H ∧
      (∀ w ∈ H, w ∉ wheelSystemX x t) ∧
      (∀ w ∈ H, VertexComplete G w (wheelSystemX x t) ↔ w = z ∨ w = y) := by
  have := Fintype.ofFinite V
  classical
  have hex : ∃ i : ℕ, ∃ hi : i < u.dropLast.length, G.Adj (x (t + 1)) (u.dropLast[i]'hi) := by
    obtain ⟨v, hv, hqv⟩ := hadj
    obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hv
    exact ⟨i, hi, by rwa [hiv]⟩
  let k := Nat.find hex
  obtain ⟨hk, hqk⟩ := Nat.find_spec hex
  have hkmin : ∀ (j : ℕ) (hj : j < k), ¬ G.Adj (x (t + 1)) (u.dropLast[j]'(lt_trans hj hk)) :=
    fun j hj hqj => Nat.find_min hex hj ⟨lt_trans hj hk, hqj⟩
  have hcons := wheel_system_tail_facts hT hTshape hA₀ hhub hu
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hqX, hqYy, hqXnc, hzXq,
      hzYy, hXY, hyX, -, hpath, hzu, hyu, -⟩ := hcons
  have hdropLen : u.dropLast.length = u.length - 1 := List.length_dropLast
  have huPos : 0 < u.length := by omega
  have hhole := least_neighbour_isHoleList hk hqk hkmin hpath hzu hyu
    (hzYy y (Or.inr rfl)) (hzXq _ (Or.inr rfl)) (hcon _ (Or.inr rfl))
    (fun h => hqYy (Or.inr h.symm))
  have hkPos : 0 < k := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    have hkzero : 0 < u.dropLast.length := by omega
    have hqzero : G.Adj (x (t + 1)) (u.dropLast[0]'hkzero) :=
      (getElem_eq_of_index_eq hkzero hk hk0.symm) ▸ hqk
    have hhead : u.head? = some (u.dropLast[0]'hkzero) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem huPos]
      congr 1; rw [List.getElem_dropLast]
    have hcomplete := vertexComplete_first_of_adj_next_term
      hG hT hTshape hA₀ hhub hcon hu hlen
      (u.dropLast[0]'hkzero) (by simp only [Option.mem_def, hhead]) hqzero
    exact hXt (u.dropLast[0]'hkzero) (List.getElem_mem hkzero) hcomplete
  have htakeLen : (u.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
  have hholeLen : holeLength ([z, y] ++ u.take (k + 1) ++ [x (t + 1)]) = k + 4 := by
    simp only [holeLength, List.length_append, List.length_cons, List.length_nil, htakeLen]; omega
  have ⟨⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hholeSix : 6 ≤ holeLength ([z, y] ++ u.take (k + 1) ++ [x (t + 1)]) := by
    rcases hBerge.even_of_isHoleList hhole with ⟨m, hm⟩
    rw [hholeLen] at hm ⊢; omega
  obtain ⟨-, -, -, -, huNotY⟩ := hu
  obtain ⟨houtside, hcompleteIff⟩ := least_neighbour_hole_complete hk hXt
    (fun v hv => hzXq v (Or.inl hv)) hyX hqX hqXnc (fun v hv hvX => huNotY v hv (hXY hvX))
  exact ⟨k, hk, hqk, hkmin, hhole, hholeSix, houtside, hcompleteIff⟩

end PaperLib.PerfectGraph
