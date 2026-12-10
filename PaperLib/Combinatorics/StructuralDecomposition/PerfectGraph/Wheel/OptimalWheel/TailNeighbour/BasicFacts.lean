/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.TailNeighbour.MinimalSegment
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Basic facts in the tail setting

Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. This
file collects the elementary facts used throughout. They concern the frame, the set `A_t`, the
anticonnected sets `X_t` and `X_t ∪ {x_{t+1}}`, the path `z-y-u₁-⋯-uₙ`, and two adjacent
`Y`-complete rim vertices in `A₀`.

## Main results

* `wheel_system_tail_facts`: the list of basic facts

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The set `X_{k+1}` is obtained from `X_k` by adjoining `x (k + 1)`. -/
private theorem wheelSystemX_succ {V : Type*} (x : ℕ → V) (k : ℕ) :
    wheelSystemX x (k + 1) = wheelSystemX x k ∪ {x (k + 1)} := by
  ext v
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases lt_or_eq_of_le hj with hjlt | rfl
    · exact Or.inl ⟨j, by omega, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨j, hj, rfl⟩ | rfl)
    · exact ⟨j, by omega, rfl⟩
    · exact ⟨k + 1, le_rfl, rfl⟩

/-- Every prefix set `X_k` of a wheel system is anticonnected. -/
private theorem anticonnected_wheelSystemX_prefix
    {V : Type*} [Finite V]
    {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {n k : ℕ}
    (hws : IsWheelSystem G z A₀ x n) (hk : k ≤ n) :
    AnticonnectedSet G (wheelSystemX x k) := by
  classical
  have := Fintype.ofFinite V
  revert hk
  induction k with
  | zero =>
      intro _
      rw [wheelSystemX_zero]
      intro a b
      exact (Subtype.ext (a.2.trans b.2.symm) ▸ SimpleGraph.Reachable.refl a)
  | succ k ih =>
      intro hk
      have hanti : AnticonnectedSet G (wheelSystemX x k) := ih (by omega)
      have hnc : ¬ VertexComplete G (x (k + 1)) (wheelSystemX x k) := by
        simpa using hws.not_vertexComplete (k + 1) (by omega) hk
      rw [wheelSystemX_succ]
      exact anticonnectedSet_union_singleton hanti hnc

/-- The initial prefix `z-y-u₁-⋯-uₙ` of a tail is a path where `z` misses `u` and `y` is adjacent
only to the first vertex of `u`. -/
private theorem tail_prefix_path_facts {V : Type*} {G : SimpleGraph V}
    {R : List V} {z y u₁ : V} {us : List V}
    (hTpath : IsPathList G (z :: y :: R))
    (hpre : z :: y :: u₁ :: us <+: z :: y :: R) :
    IsPathList G (z :: y :: u₁ :: us) ∧
      VertexAnticomplete G z {v : V | v ∈ u₁ :: us} ∧
      (∀ v ∈ u₁ :: us, G.Adj y v ↔ (u₁ :: us).head? = some v) := by
  obtain ⟨S, hpre⟩ := hpre
  have htake : z :: y :: u₁ :: us = (z :: y :: R).take (z :: y :: u₁ :: us).length := by
    rw [← hpre]; simp
  have hpath : IsPathList G (z :: y :: u₁ :: us) := by
    rw [htake]; exact isPathList_take hTpath (by simp)
  have hzu : VertexAnticomplete G z {v : V | v ∈ u₁ :: us} := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · have hnot := path_not_adj_of_gap hpath (i := 0) (j := 2)
        (by simp) (by simp) (by omega) (by omega)
      simpa using hnot
    · obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
      have hnot := path_not_adj_of_gap hpath (i := 0) (j := j + 3)
        (by simp) (by simp only [List.length_cons]; omega) (by omega) (by omega)
      rw [← hjv]
      simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using hnot
  have hanotus : u₁ ∉ us := by
    have hnd1 : (y :: u₁ :: us).Nodup := (List.nodup_cons.mp (path_nodup hpath)).2
    have hnd2 : (u₁ :: us).Nodup := (List.nodup_cons.mp hnd1).2
    exact (List.nodup_cons.mp hnd2).1
  have hyu : ∀ v ∈ u₁ :: us, G.Adj y v ↔ (u₁ :: us).head? = some v := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · have hadj := path_adj_succ hpath (i := 1) (by simp)
      simpa using hadj
    · obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
      have hnot := path_not_adj_of_gap hpath (i := 1) (j := j + 3)
        (by simp) (by simp only [List.length_cons]; omega) (by omega) (by omega)
      have hnot' : ¬ G.Adj y v := by
        rw [← hjv]
        simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using hnot
      have hvne : v ≠ u₁ := fun hEq => hanotus (hEq ▸ hv)
      simpa only [List.head?_cons, Option.some.injEq] using iff_of_false hnot' (Ne.symm hvne)
  exact ⟨hpath, hzu, hyu⟩

/-- Elementary frame, connectivity, and completeness facts for `A_t`, `X_t`, and `x_{t+1}` in a
wheel system built on a tail. -/
private theorem wheel_system_set_facts {V : Type*} [Finite V] {G : SimpleGraph V}
    {C R : List V} {Y A₀ : Set V} {z y : V} {x : ℕ → V} {t : ℕ}
    (hT : IsTail G C Y z (x 0) (x 1) (z :: y :: R))
    (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1})
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y})) :
    let A := wheelSystemA G z A₀ x t
    let X := wheelSystemX x t
    let q := x (t + 1)
    1 ≤ t ∧ IsFrame G z A₀ ∧ A₀ ⊆ A ∧ A.Nonempty ∧ ConnectedSet G A ∧
    VertexAnticomplete G z A ∧ (∀ a ∈ A, ¬ VertexComplete G a X) ∧
    (∀ j ≤ t + 1, ∃ a ∈ A, G.Adj (x j) a) ∧
    X.Nonempty ∧ AnticonnectedSet G X ∧ (X ∪ {q}).Nonempty ∧ AnticonnectedSet G (X ∪ {q}) ∧
    q ∉ X ∧ q ∉ Y ∪ {y} ∧ ¬ VertexComplete G q X ∧
    VertexComplete G z (X ∪ {q}) ∧ VertexComplete G z (Y ∪ {y}) ∧
    G.IsCompleteBetween X Y ∧ VertexComplete G y X ∧ Disjoint A Y := by
  have := Fintype.ofFinite V
  classical
  have hw : IsWheel G C Y := tail_isWheel hT
  have hC : IsHoleList G C := wheel_isHoleList hw
  have hlen5 : 5 ≤ C.length := by have := wheel_six_le_length hw; omega
  have hzC : z ∈ C := tail_mem_rim hT
  have hnb := tail_rimNeighbours hT
  obtain ⟨-, -, hc1⟩ := tail_complete_triple hT
  obtain ⟨y', R', hTeq0, -, -, -, hy1', -, -, -, -, -, -, -⟩ := tail_snd_spec hT
  obtain ⟨hyy, -⟩ : y = y' ∧ R = R' := by simpa only [List.cons.injEq, true_and] using hTeq0
  have hy1 : G.Adj y (x 1) := hyy ▸ hy1'
  have ht1 : 1 ≤ t := by
    by_contra hlt
    have ht0 : t = 0 := by omega
    subst ht0
    exact hhub.not_vertexComplete_last (vertexComplete_union_singleton hc1 hy1.symm)
  have hframe : IsFrame G z A₀ := hA₀ ▸ isFrame_rim_minus hC hzC hnb
  have hnoXt : ∀ v ∈ A₀, ¬ VertexComplete G v (wheelSystemX x t) := by
    intro v hv hvc
    rw [hA₀] at hv
    refine no_pair_complete_rim_minus hC hlen5 hzC hnb v hv fun a ha =>
      hvc a (wheelSystemX_mono x ht1 (by rw [wheelSystemX_one]; exact ha))
  have hA₀sub : A₀ ⊆ wheelSystemA G z A₀ x t := A₀_subset_wheelSystemA hframe hnoXt
  have hAne : (wheelSystemA G z A₀ x t).Nonempty :=
    let ⟨a, ha⟩ := hframe.nonempty; ⟨a, hA₀sub ha⟩
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have hxNbr : ∀ j ≤ t + 1, ∃ a ∈ wheelSystemA G z A₀ x t, G.Adj (x j) a := by
    intro j hj
    by_cases hj0 : j = 0
    · subst j; obtain ⟨a, ha, hadj⟩ := hws.start.1; exact ⟨a, hA₀sub ha, hadj⟩
    by_cases hj1 : j = 1
    · subst j; obtain ⟨a, ha, hadj⟩ := hws.start.2.1; exact ⟨a, hA₀sub ha, hadj⟩
    obtain ⟨B, hA₀B, hBconn, hBadj, hBz, hBX⟩ := hws.exists_connectedSet j (by omega) hj
    obtain ⟨a, ha, hadj⟩ := exists_adj_wheelSystemA_of_witness hA₀B hBconn hBz hBX hBadj
    exact ⟨a, wheelSystemA_mono (by omega) ha, hadj⟩
  have hXqanti : AnticonnectedSet G (wheelSystemX x t ∪ {x (t + 1)}) := by
    rw [← wheelSystemX_succ x t]; exact anticonnected_wheelSystemX_prefix hws (le_refl _)
  have hqX : x (t + 1) ∉ wheelSystemX x t := fun ⟨j, hj, hqeq⟩ => hub_last_ne hhub hj hqeq
  have hzXq : VertexComplete G z (wheelSystemX x t ∪ {x (t + 1)}) := by
    intro v hv
    rcases hv with ⟨j, hj, rfl⟩ | hv
    · exact hws.adj j (by omega)
    · rw [Set.mem_singleton_iff.mp hv]; exact hws.adj (t + 1) (le_refl _)
  have hAY : Disjoint (wheelSystemA G z A₀ x t) Y :=
    Set.disjoint_left.mpr fun a haA haY =>
      wheelSystemA_no_nbr haA (hhub.vertexComplete_center a (Or.inl haY))
  refine ⟨ht1, hframe, hA₀sub, hAne, connectedSet_wheelSystemA hframe.nonempty,
    fun a ha => wheelSystemA_no_nbr ha, fun a ha => wheelSystemA_no_complete ha, hxNbr,
    ⟨x 0, self_mem_wheelSystemX x (by omega)⟩, anticonnected_wheelSystemX_prefix hws (by omega),
    ⟨x (t + 1), Or.inr rfl⟩, hXqanti, hqX, hub_last_notMem hhub,
    by simpa using hws.not_vertexComplete (t + 1) (by omega) (le_refl _),
    hzXq, hhub.vertexComplete_center,
    fun v ⟨j, hj, hveq⟩ w hw => hveq ▸ hhub.vertexComplete_lt j (by omega) w (Or.inl hw),
    fun v ⟨j, hj, hveq⟩ => hveq ▸ (hhub.vertexComplete_lt j (by omega) y (Or.inr rfl)).symm, hAY⟩

/-- Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`. Let `u = u₁-⋯-uₙ` be a
minimal segment of the tail after `y`. Write `A = A_t`, `X = X_t` and `q = x_{t+1}`. Then `t ≥ 1`
and `(z, A₀)` is a frame. The set `A` contains `A₀`, is connected, misses `z`, has no `X`-complete
vertex, and contains a neighbour of each `x_j` with `j ≤ t + 1`. The sets `X` and `X ∪ {q}` are
nonempty and anticonnected, `q` is outside `X` and `Y ∪ {y}` and is not `X`-complete, and `z` is
complete to `X ∪ {q}` and to `Y ∪ {y}`. Also `X` is complete to `Y`, `y` is `X`-complete, and `A` is
disjoint from `Y`. The list `z-y-u₁-⋯-uₙ` is a path, `z` has no neighbour in `u`, and `u₁` is the
only neighbour of `y` in `u`. Finally `A₀` contains two adjacent `Y`-complete rim vertices. -/
theorem wheel_system_tail_facts
    {V : Type*} [Finite V]
    {G : SimpleGraph V}
    {C T R u : List V} {Y A₀ : Set V} {z y : V} {x : ℕ → V} {t : ℕ}
    (hT : IsTail G C Y z (x 0) (x 1) T)
    (hTshape : T = z :: y :: R)
    (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1})
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y}))
    (hu : IsMinimalTailSegment G z A₀ x t Y T y u) :
    let A := wheelSystemA G z A₀ x t
    let X := wheelSystemX x t
    let q := x (t + 1)
    1 ≤ t ∧
    IsFrame G z A₀ ∧
    A₀ ⊆ A ∧
    A.Nonempty ∧
    ConnectedSet G A ∧
    VertexAnticomplete G z A ∧
    (∀ a ∈ A, ¬ VertexComplete G a X) ∧
    (∀ j ≤ t + 1, ∃ a ∈ A, G.Adj (x j) a) ∧
    X.Nonempty ∧
    AnticonnectedSet G X ∧
    (X ∪ {q}).Nonempty ∧
    AnticonnectedSet G (X ∪ {q}) ∧
    q ∉ X ∧
    q ∉ Y ∪ {y} ∧
    ¬ VertexComplete G q X ∧
    VertexComplete G z (X ∪ {q}) ∧
    VertexComplete G z (Y ∪ {y}) ∧
    G.IsCompleteBetween X Y ∧
    VertexComplete G y X ∧
    Disjoint A Y ∧
    IsPathList G (z :: y :: u) ∧
    VertexAnticomplete G z {v : V | v ∈ u} ∧
    (∀ v ∈ u, G.Adj y v ↔ u.head? = some v) ∧
    ∃ a ∈ A₀, ∃ b ∈ A₀,
      a ≠ b ∧ a ∈ C ∧ b ∈ C ∧ G.Adj a b ∧
      VertexComplete G a Y ∧ VertexComplete G b Y := by
  have := Fintype.ofFinite V
  classical
  subst hTshape
  rcases u with _ | ⟨u₁, us⟩
  · exact (hu.2.1 rfl).elim
  · obtain ⟨ht1, hframe, hA₀sub, hAne, hAconn, hzA, hAnoX, hxNbr,
      hXne, hXanti, hXqne, hXqanti, hqX, hqYy, hqXnc, hzXq, hzYy, hXY, hyX, hAY⟩ :=
      wheel_system_set_facts hT hA₀ hhub
    obtain ⟨hpath, hzu, hyu⟩ := tail_prefix_path_facts (tail_isPathList hT) hu.1
    obtain ⟨a, b, haC, hbC, haout, hbout, hab, haY, hbY⟩ := tail_exists_yEdge hT
    have haA₀ : a ∈ A₀ := by
      rw [hA₀]
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      exact ⟨haC, haout.2.1, haout.1, haout.2.2⟩
    have hbA₀ : b ∈ A₀ := by
      rw [hA₀]
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
      exact ⟨hbC, hbout.2.1, hbout.1, hbout.2.2⟩
    exact ⟨ht1, hframe, hA₀sub, hAne, hAconn, hzA, hAnoX, hxNbr,
      hXne, hXanti, hXqne, hXqanti, hqX, hqYy, hqXnc, hzXq, hzYy,
      hXY, hyX, hAY, hpath, hzu, hyu,
      a, haA₀, b, hbA₀, hab.ne, haC, hbC, hab, haY, hbY⟩

end PaperLib.PerfectGraph
