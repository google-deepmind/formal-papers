/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Regions.StripConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OneSidedStrip.AnticompleteVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.FourNeighbourSubset
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.NonadjacentHubVertex.BasicFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.NoSharedNeighbours
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Unique neighbours at the ends

Let `A` be the path `f₁-⋯-f_k`. This file shows that `f₁` is the only neighbour of `x₂` in `A`, and
`f_k` is the only neighbour of `x₁` in `A`. Also `y` has a neighbour in `A` other than `f_k`.

## Main results

* `unique_neighbours_of_goodSet_path`: the uniqueness facts

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Two distinct nonadjacent vertices form an anticonnected set. -/
theorem anticonnectedSet_pair_of_not_adj {G : SimpleGraph V} {u v : V} (hne : u ≠ v) (huv : ¬ G.Adj
    u v) :
    AnticonnectedSet G ({u, v} : Set V) := by
  have he : ({u, v} : Set V) = {v} ∪ {u} := by rw [Set.union_singleton]
  rw [AnticonnectedSet, he]
  exact connectedSet_union_singleton
    (connectedSet_singleton Gᶜ v) ⟨v, rfl, ⟨hne, huv⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- Deleting the first vertex of a path leaves the stretch from its second vertex on. -/
private theorem tail_eq {G : SimpleGraph V} {R : List V} {f₁ fk : V}
    (hR : IsPathFrom G R f₁ fk) (hlen : 2 ≤ R.length) :
    {w : V | w ∈ (R.drop 1).take (R.length - 1 - 1 + 1)} = {w : V | w ∈ R} \ {f₁} := by
  have ⟨⟨_, hnd, _⟩, hhead, _⟩ := hR
  have h0 : R[0]'(by omega) = f₁ := getElem_zero_of_head? hhead (by omega)
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
  rw [mem_slice_iff R (by omega) (show R.length - 1 < R.length by omega)]
  constructor
  · rintro ⟨k, hk, h1k, hkj, rfl⟩
    refine ⟨List.getElem_mem hk, ?_⟩
    intro he
    rw [← h0] at he
    have : k = 0 := (List.Nodup.getElem_inj_iff hnd).mp he
    omega
  · rintro ⟨hw, hne⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
    refine ⟨k, hk, ?_, by omega, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd h0 hne
    · omega

omit [Fintype V] [DecidableEq V] in
/-- Deleting the last vertex of a path leaves the stretch up to its second to last vertex. -/
theorem setOf_mem_take_eq_diff_last {G : SimpleGraph V} {R : List V} {f₁ fk : V}
    (hR : IsPathFrom G R f₁ fk) (hlen : 2 ≤ R.length) :
    {w : V | w ∈ (R.drop 0).take (R.length - 2 - 0 + 1)} = {w : V | w ∈ R} \ {fk} := by
  have ⟨⟨_, hnd, _⟩, _, hlast⟩ := hR
  have hl : R[R.length - 1]'(by omega) = fk :=
    getElem_last_of_getLast? hlast (by omega)
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
  rw [mem_slice_iff R (by omega) (show R.length - 2 < R.length by omega)]
  constructor
  · rintro ⟨k, hk, h1k, hkj, rfl⟩
    refine ⟨List.getElem_mem hk, ?_⟩
    intro he
    rw [← hl] at he
    have : k = R.length - 1 := (List.Nodup.getElem_inj_iff hnd).mp he
    omega
  · rintro ⟨hw, hne⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
    refine ⟨k, hk, by omega, ?_, rfl⟩
    by_contra hcon
    exact hne (by rw [← hl]; exact getElem_congr_idx R _ _ (by omega))

omit [Fintype V] [DecidableEq V] in
/-- The vertex set of a stretch of a path is connected (also when the stretch is a single
vertex). -/
private theorem connected_slice {G : SimpleGraph V} {p : List V} (hp : IsPathList G p) {i j : ℕ}
    (hij : i ≤ j) (hj : j < p.length) :
    ConnectedSet G {w : V | w ∈ (p.drop i).take (j - i + 1)} := by
  rcases lt_or_eq_of_le hij with h | h
  · exact connectedSet_setOf_mem_of_isPathList
      (isPathFrom_slice hp h hj).1
  · have hset : {w : V | w ∈ (p.drop i).take (j - i + 1)} = {p[j]'hj} := by
      ext w
      rw [Set.mem_ofPred_eq, mem_slice_iff p hij hj, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, hk, h1, h2, rfl⟩
        exact getElem_congr_idx p _ _ (by omega)
      · rintro rfl
        exact ⟨j, hj, by omega, by omega, rfl⟩
    rw [hset]
    exact connectedSet_singleton G _

omit [DecidableEq V] [Fintype V] in
/-- In a height-2 wheel system, if `x 2` is adjacent to `x 0`, it is not adjacent to `x 1`. -/
private theorem not_adj_x2_x1 {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    (hws : IsWheelSystem G z A₀ x 2) (hx20 : G.Adj (x 2) (x 0)) : ¬ G.Adj (x 2) (x 1) := by
  intro hadj
  refine hws.not_vertexComplete 2 (by omega) (by omega) ?_
  rw [show (2 : ℕ) - 1 = 1 from rfl, wheelSystemX_one_eq_pair]
  rintro w (rfl | rfl)
  · exact hx20
  · exact hadj

omit [DecidableEq V] [Fintype V] in
/-- Adding a vertex `u ∉ A` to `A` satisfies `(A ∪ {u}) \ {u} = A` and records the singleton
neighbourhoods of `z` and a vertex `b` with unique neighbour `f` in `A`. -/
private theorem strip_singleton_sets {G : SimpleGraph V} {A : Set V} {u z b f : V}
    (huA : u ∉ A) (hzA : ∀ g ∈ A, ¬ G.Adj z g) (hzu : G.Adj z u) (hfA : f ∈ A) (hbf : G.Adj b f)
    (hbu : ¬ G.Adj b u) (hub : ∀ a ∈ A, G.Adj b a → a = f) :
    (A ∪ {u}) \ {u} = A ∧ {w ∈ A ∪ {u} | G.Adj z w} = {u} ∧
      {w ∈ A ∪ {u} | G.Adj b w} = {f} := by
  refine ⟨?_, ?_, ?_⟩
  · ext w
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    exact ⟨fun ⟨hw, hne⟩ => hw.resolve_right hne, fun hw => ⟨Or.inl hw, fun he => huA (he ▸ hw)⟩⟩
  · ext w
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    exact ⟨fun ⟨hw, hadj⟩ => hw.resolve_left fun h => hzA w h hadj,
      fun h => ⟨Or.inr h, h ▸ hzu⟩⟩
  · ext w
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    exact ⟨fun ⟨hw, hadj⟩ => hw.elim (fun h => hub w h hadj) (fun h => absurd (h ▸ hadj) hbu),
      fun h => ⟨Or.inl (h ▸ hfA), h ▸ hbf⟩⟩

omit [DecidableEq V] [Fintype V] in
/-- Shows that `f₁` is the unique neighbour of `x 2` in `A`, ruling out any other neighbour via the
one-sided strip `A ∪ {x 1}` against `{x 2, y}`. -/
private theorem unique_third_term_neighbour_of_goodSet_path [Finite V] {G : SimpleGraph V}
    (hG : InF7 G) {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    {A : Set V} (hA : IsGoodSet G z A₀ x Y y A) (hx20 : G.Adj (x 2) (x 0)) (h2y : ¬ G.Adj (x 2) y)
    {f₁ fk : V} (hf₁A : f₁ ∈ A) (hfkA : fk ∈ A) (h0f₁ : G.Adj (x 0) f₁)
    (h2f₁ : G.Adj (x 2) f₁) (h1fk : G.Adj (x 1) fk) (hyfk : G.Adj y fk) (hfne : f₁ ≠ fk)
    (hL2 : ¬ ((∃ a ∈ A, a ≠ f₁ ∧ G.Adj (x 2) a) ∧ (∃ a ∈ A, a ≠ f₁ ∧ G.Adj (x 0) a)))
    (hL1 : ¬ ((∃ a ∈ A, a ≠ fk ∧ G.Adj (x 1) a) ∧ (∃ a ∈ A, a ≠ fk ∧ G.Adj y a)))
    (hL7 : ¬ ((∀ a ∈ A, G.Adj (x 0) a → a = f₁) ∧ (∀ a ∈ A, G.Adj (x 1) a → a = fk))) :
    ∀ a ∈ A, G.Adj (x 2) a → a = f₁ := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, _, hYx0, _, _, _⟩ := hHyp
  have ⟨hyz_ne, hy0_ne, hy1_ne, hy2_ne⟩ := hYsub y hyY
  have ⟨hAsub, hAconn, _, _, _, _, _⟩ := hA
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := hws.adj
  have hzA : ∀ g ∈ A, ¬ G.Adj z g := fun g hg => wheelSystemA_no_z g (hAsub hg)
  have hxA : ∀ j : ℕ, j ≤ 2 → x j ∉ A := fun j hj hm => hzA _ hm (hzx j hj)
  have hzAmem : z ∉ A := z_not_mem_of_subset_wheelSystemA hws hAsub
  have hyA : y ∉ A := fun hm => hzA _ hm hyz.symm
  have hnoc : ∀ g ∈ A, ¬ (G.Adj (x 0) g ∧ G.Adj (x 1) g) := fun g hg hc =>
    not_adj_both_of_mem_subset_wheelSystemA hAsub g hg ⟨hc.1.symm, hc.2.symm⟩
  have hx21 : ¬ G.Adj (x 2) (x 1) := not_adj_x2_x1 hws hx20
  have hx01 : ¬ G.Adj (x 0) (x 1) := x0_not_adj_x1 hws
  have hxne : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → i ≠ j → x i ≠ x j := fun i j hi hj hij he =>
    hij (hws.inj i hi j hj he)
  have hxz : ∀ j : ℕ, j ≤ 2 → x j ≠ z := fun j hj => (hws.notMem_and_ne j hj).2
  have hf₁ne : ∀ j : ℕ, j ≤ 2 → f₁ ≠ x j := fun j hj he => hxA j hj (he ▸ hf₁A)
  have h1f₁ : ¬ G.Adj (x 1) f₁ := fun h => hnoc f₁ hf₁A ⟨h0f₁, h⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨a2, ha2, hadj2, hne2⟩ := hcon
  have hu0 : ∀ a ∈ A, G.Adj (x 0) a → a = f₁ := fun a ha hadj =>
    by_contra fun hne => hL2 ⟨⟨a2, ha2, hne2, hadj2⟩, ⟨a, ha, hne, hadj⟩⟩
  have hnu1 : ∃ a ∈ A, a ≠ fk ∧ G.Adj (x 1) a := by
    by_contra hcon1; push Not at hcon1
    exact hL7 ⟨hu0, fun a ha hadj => by_contra fun hne => hcon1 a ha hne hadj⟩
  have huy : ∀ a ∈ A, G.Adj y a → a = fk := fun a ha hadj =>
    by_contra fun hne => hL1 ⟨hnu1, ⟨a, ha, hne, hadj⟩⟩
  have hyf₁ : ¬ G.Adj y f₁ := fun h => hfne (huy f₁ hf₁A h)
  obtain ⟨hFA, hzF, hx0F⟩ := strip_singleton_sets (hxA 1 (by omega)) hzA (hzx 1 (by omega)) hf₁A
    h0f₁ hx01 hu0
  have hdisj : Disjoint (A ∪ {x 1}) ({x 2, y} : Set V) := by
    rw [Set.disjoint_left]
    rintro a (ha | ha) hb
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl
      · exact hxA 2 (by omega) ha
      · exact hyA ha
    · rw [Set.mem_singleton_iff] at ha; subst ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with h | h
      · exact hxne 1 2 (by omega) (by omega) (by omega) h
      · exact hy1_ne h.symm
  have hpath : IsPathList G [x 1, z, x 0, f₁] := by
    refine isPathList_four ?_ (hzx 1 (by omega)).symm (hzx 0 (by omega)) h0f₁
      (fun h => hx01 h.symm) h1f₁ (hzA _ hf₁A)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      and_true, not_or, not_false_eq_true, or_false]
    exact ⟨⟨hxz 1 (by omega), (hxne 0 1 (by omega) (by omega) (by omega)).symm,
      (hf₁ne 1 (by omega)).symm⟩,
      ⟨(hxz 0 (by omega)).symm, fun h => hzAmem (h ▸ hf₁A)⟩, (hf₁ne 0 (by omega)).symm⟩
  have hz₀ : z ∉ (A ∪ {x 1}) ∪ ({x 2, y} : Set V) := by
    rintro ((h | h) | h)
    · exact hzAmem h
    · exact hxz 1 (by omega) (Set.mem_singleton_iff.mp h).symm
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h
      · exact hxz 2 (by omega) h.symm
      · exact hyz_ne h.symm
  have hb₀ : x 0 ∉ (A ∪ {x 1}) ∪ ({x 2, y} : Set V) := by
    rintro ((h | h) | h)
    · exact hxA 0 (by omega) h
    · exact hxne 0 1 (by omega) (by omega) (by omega) (Set.mem_singleton_iff.mp h)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h
      · exact hxne 0 2 (by omega) (by omega) (by omega) h
      · exact hy0_ne h.symm
  obtain ⟨w, hw, hwanti⟩ := exists_anticomplete_of_strip G hG (A ∪ {x 1}) ({x 2, y} : Set V)
    hdisj (connectedSet_union_singleton hAconn ⟨fk, hfkA, h1fk⟩)
    (anticonnectedSet_pair_of_not_adj hy2_ne.symm h2y) z (x 0) (x 1) f₁ hz₀ hb₀
    (Or.inr rfl) (Or.inl hf₁A) hpath
    (by rintro v (rfl | rfl)
        · exact hzx 2 (by omega)
        · exact hyz.symm)
    (by rintro v (rfl | rfl)
        · exact hx20.symm
        · exact hYx0 v hyY)
    (fun hc => hx21 (hc (x 2) (by simp)).symm) (fun hc => hyf₁ (hc y (by simp)).symm)
    hzF hx0F (by rw [hFA]; exact hAconn)
  rw [hFA] at hwanti
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with hw | hw
  · rw [hw] at hwanti; exact hwanti f₁ hf₁A h2f₁
  · rw [hw] at hwanti; exact hwanti fk hfkA hyfk

omit [DecidableEq V] [Fintype V] in
/-- Shows that `y` has a neighbour in `A` other than `fk`, ruling out uniqueness via the one-sided
strip `A ∪ {x 2}` against `{x 0, x 1}`. -/
private theorem exists_other_hub_neighbour_of_goodSet_path [Finite V] {G : SimpleGraph V}
    (hG : InF7 G) {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    {A : Set V} (hA : IsGoodSet G z A₀ x Y y A) (hx20 : G.Adj (x 2) (x 0)) (h2y : ¬ G.Adj (x 2) y)
    {f₁ fk : V} (hf₁A : f₁ ∈ A) (hfkA : fk ∈ A) (h0f₁ : G.Adj (x 0) f₁)
    (h2f₁ : G.Adj (x 2) f₁) (h1fk : G.Adj (x 1) fk) (hyfk : G.Adj y fk) (hfne : f₁ ≠ fk)
    (hu2 : ∀ a ∈ A, G.Adj (x 2) a → a = f₁) :
    ∃ a ∈ A, a ≠ fk ∧ G.Adj y a := by
  have := Fintype.ofFinite V
  classical
  have ⟨hYsub, _, hYx0, hYx1, _, _⟩ := hHyp
  have ⟨hyz_ne, hy0_ne, hy1_ne, hy2_ne⟩ := hYsub y hyY
  have ⟨hAsub, hAconn, _, _, _, _, _⟩ := hA
  have hzx : ∀ j : ℕ, j ≤ 2 → G.Adj z (x j) := hws.adj
  have hzA : ∀ g ∈ A, ¬ G.Adj z g := fun g hg => wheelSystemA_no_z g (hAsub hg)
  have hxA : ∀ j : ℕ, j ≤ 2 → x j ∉ A := fun j hj hm => hzA _ hm (hzx j hj)
  have hzAmem : z ∉ A := z_not_mem_of_subset_wheelSystemA hws hAsub
  have hyA : y ∉ A := fun hm => hzA _ hm hyz.symm
  have hnoc : ∀ g ∈ A, ¬ (G.Adj (x 0) g ∧ G.Adj (x 1) g) := fun g hg hc =>
    not_adj_both_of_mem_subset_wheelSystemA hAsub g hg ⟨hc.1.symm, hc.2.symm⟩
  have hx21 : ¬ G.Adj (x 2) (x 1) := not_adj_x2_x1 hws hx20
  have hx01 : ¬ G.Adj (x 0) (x 1) := x0_not_adj_x1 hws
  have hxne : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → i ≠ j → x i ≠ x j := fun i j hi hj hij he =>
    hij (hws.inj i hi j hj he)
  have hxz : ∀ j : ℕ, j ≤ 2 → x j ≠ z := fun j hj => (hws.notMem_and_ne j hj).2
  have hfkne : ∀ j : ℕ, j ≤ 2 → fk ≠ x j := fun j hj he => hxA j hj (he ▸ hfkA)
  have h0fk : ¬ G.Adj (x 0) fk := fun h => hnoc fk hfkA ⟨h, h1fk⟩
  by_contra hcon
  push Not at hcon
  have huy : ∀ a ∈ A, G.Adj y a → a = fk := fun a ha hadj =>
    by_contra fun hne => hcon a ha hne hadj
  have h2fk : ¬ G.Adj (x 2) fk := fun h => hfne (hu2 fk hfkA h).symm
  obtain ⟨hFA, hzF, hyF⟩ := strip_singleton_sets (hxA 2 (by omega)) hzA (hzx 2 (by omega)) hfkA
    hyfk (fun h => h2y h.symm) huy
  have hdisj : Disjoint (A ∪ {x 2}) ({x 0, x 1} : Set V) := by
    rw [Set.disjoint_left]
    rintro a (ha | ha) hb
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with rfl | rfl
      · exact hxA 0 (by omega) ha
      · exact hxA 1 (by omega) ha
    · rw [Set.mem_singleton_iff] at ha; subst ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with h | h
      · exact hxne 2 0 (by omega) (by omega) (by omega) h
      · exact hxne 2 1 (by omega) (by omega) (by omega) h
  have hpath : IsPathList G [x 2, z, y, fk] := by
    refine isPathList_four ?_ (hzx 2 (by omega)).symm hyz.symm hyfk h2y h2fk (hzA _ hfkA)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      and_true, not_or, not_false_eq_true, or_false]
    exact ⟨⟨hxz 2 (by omega), hy2_ne.symm, (hfkne 2 (by omega)).symm⟩,
      ⟨hyz_ne.symm, fun h => hzAmem (h ▸ hfkA)⟩, fun h => hyA (h ▸ hfkA)⟩
  have hz₀ : z ∉ (A ∪ {x 2}) ∪ ({x 0, x 1} : Set V) := by
    rintro ((h | h) | h)
    · exact hzAmem h
    · exact hxz 2 (by omega) (Set.mem_singleton_iff.mp h).symm
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h
      · exact hxz 0 (by omega) h.symm
      · exact hxz 1 (by omega) h.symm
  have hb₀ : y ∉ (A ∪ {x 2}) ∪ ({x 0, x 1} : Set V) := by
    rintro ((h | h) | h)
    · exact hyA h
    · exact hy2_ne (Set.mem_singleton_iff.mp h)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h
      · exact hy0_ne h
      · exact hy1_ne h
  obtain ⟨w, hw, hwanti⟩ := exists_anticomplete_of_strip G hG (A ∪ {x 2}) ({x 0, x 1} : Set V)
    hdisj (connectedSet_union_singleton hAconn ⟨f₁, hf₁A, h2f₁⟩)
    (anticonnectedSet_pair_of_not_adj (hxne 0 1 (by omega) (by omega) (by omega)) hx01)
    z y (x 2) fk hz₀ hb₀ (Or.inr rfl) (Or.inl hfkA) hpath
    (by rintro v (rfl | rfl)
        · exact hzx 0 (by omega)
        · exact hzx 1 (by omega))
    (by rintro v (rfl | rfl)
        · exact (hYx0 y hyY).symm
        · exact (hYx1 y hyY).symm)
    (fun hc => hx21 (hc (x 1) (by simp))) (fun hc => h0fk (hc (x 0) (by simp)).symm)
    hzF hyF (by rw [hFA]; exact hAconn)
  rw [hFA] at hwanti
  rcases hw with rfl | rfl
  · exact hwanti f₁ hf₁A h0f₁
  · exact hwanti fk hfkA h1fk

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or
anticonnected, and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem
fails for `Y`. Suppose `x₂` is adjacent to `x₀` but not to `y`, and `A` is the vertex set of a path
`f₁-⋯-f_k` with `f₁` adjacent to `x₀` and `x₂`, and `f_k` adjacent to `x₁` and `y`. Then `f₁` is the
only neighbour of `x₂` in `A`, `f_k` is the only neighbour of `x₁` in `A`, and `y` has a neighbour
in `A` other than `f_k`. -/
theorem unique_neighbours_of_goodSet_path [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V) (A₀
    : Set V)
    (hframe : IsFrame G z A₀) (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hAmin : ∀ B : Set V, IsGoodSet G z A₀ x Y y B → A.ncard ≤ B.ncard)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    (hx20 : G.Adj (x 2) (x 0)) (h2y : ¬ G.Adj (x 2) y)
    (R : List V) (f₁ fk : V) (hR : IsPathFrom G R f₁ fk) (hRA : {w : V | w ∈ R} = A)
    (h0f₁ : G.Adj (x 0) f₁) (h2f₁ : G.Adj (x 2) f₁) (h1fk : G.Adj (x 1) fk)
    (hyfk : G.Adj y fk) (hfne : f₁ ≠ fk) :
    (∀ a ∈ A, G.Adj (x 2) a → a = f₁) ∧ (∀ a ∈ A, G.Adj (x 1) a → a = fk) ∧
      (∃ a ∈ A, a ≠ fk ∧ G.Adj y a) := by
  have := Fintype.ofFinite V
  classical
  have hAsub : A ⊆ wheelSystemA G z A₀ x 1 := hA.1
  have hxA : ∀ j : ℕ, j ≤ 2 → x j ∉ A := fun j hj hm =>
    wheelSystemA_no_z _ (hAsub hm) (hws.adj j hj)
  have hx01 : ¬ G.Adj (x 0) (x 1) := x0_not_adj_x1 hws
  have hxne : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → i ≠ j → x i ≠ x j := fun i j hi hj hij he =>
    hij (hws.inj i hi j hj he)
  have hf₁A : f₁ ∈ A := by rw [← hRA]; exact List.mem_of_mem_head? hR.2.1
  have hfkA : fk ∈ A := by rw [← hRA]; exact List.mem_of_mem_getLast? hR.2.2
  have hpos : 0 < R.length := List.length_pos_iff.mpr hR.1.1
  have h0R : R[0]'hpos = f₁ := getElem_zero_of_head? hR.2.1 hpos
  have hlR : R[R.length - 1]'(by omega) = fk := getElem_last_of_getLast? hR.2.2 hpos
  have hlen : 2 ≤ R.length := by
    by_contra hcon
    exact hfne (h0R.symm.trans ((getElem_congr_idx R _ _ (by omega)).symm.trans hlR))
  have hconnTail : ConnectedSet G (A \ {f₁}) := by
    have := connected_slice hR.1 (i := 1) (j := R.length - 1) (by omega) (by omega)
    rwa [tail_eq hR hlen, hRA] at this
  have hconnInit : ConnectedSet G (A \ {fk}) := by
    have := connected_slice hR.1 (i := 0) (j := R.length - 2) (by omega) (by omega)
    rwa [setOf_mem_take_eq_diff_last hR hlen, hRA] at this
  -- Deleting an end of `R` cannot preserve neighbours of all four vertices.
  have hL2 : ¬ ((∃ a ∈ A, a ≠ f₁ ∧ G.Adj (x 2) a) ∧ (∃ a ∈ A, a ≠ f₁ ∧ G.Adj (x 0) a)) := by
    rintro ⟨⟨a2, ha2, hne2, hadj2⟩, ⟨a0, ha0, hne0, hadj0⟩⟩
    have heq := eq_of_connected_subset_with_four_neighbours G hG z A₀ hframe x hws Y hHyp ih y hyY
        hyz hY0 A hA hAmin (A \ {f₁}) Set.sdiff_subset hconnTail ⟨a0, ⟨ha0, hne0⟩, hadj0⟩
      ⟨fk, ⟨hfkA, hfne.symm⟩, h1fk⟩ ⟨a2, ⟨ha2, hne2⟩, hadj2⟩ ⟨fk, ⟨hfkA, hfne.symm⟩, hyfk⟩
    exact (heq.symm ▸ hf₁A).2 rfl
  have hL1 : ¬ ((∃ a ∈ A, a ≠ fk ∧ G.Adj (x 1) a) ∧ (∃ a ∈ A, a ≠ fk ∧ G.Adj y a)) := by
    rintro ⟨⟨a1, ha1, hne1, hadj1⟩, ⟨ay, hay, hney, hadjy⟩⟩
    have heq := eq_of_connected_subset_with_four_neighbours G hG z A₀ hframe x hws Y hHyp ih y hyY
        hyz hY0 A hA hAmin (A \ {fk}) Set.sdiff_subset hconnInit ⟨f₁, ⟨hf₁A, hfne⟩, h0f₁⟩
      ⟨a1, ⟨ha1, hne1⟩, hadj1⟩ ⟨f₁, ⟨hf₁A, hfne⟩, h2f₁⟩ ⟨ay, ⟨hay, hney⟩, hadjy⟩
    exact (heq.symm ▸ hfkA).2 rfl
  have hL7 : ¬ ((∀ a ∈ A, G.Adj (x 0) a → a = f₁) ∧ (∀ a ∈ A, G.Adj (x 1) a → a = fk)) := by
    rintro ⟨hu0, hu1⟩
    have hx0R : x 0 ∉ R := fun h => hxA 0 (by omega) (by rw [← hRA]; exact h)
    have hx1R : x 1 ∉ R := fun h => hxA 1 (by omega) (by rw [← hRA]; exact h)
    have hP : IsPathFrom G (x 0 :: (R ++ [x 1])) (x 0) (x 1) :=
      isPathFrom_cons_concat hR h0f₁ h1fk hx01
        (hxne 0 1 (by omega) (by omega) (by omega)) hx0R hx1R
        (fun w hw hwne hadj => hwne (hu0 w (by rw [← hRA]; exact hw) hadj))
        (fun w hw hwne hadj => hwne (hu1 w (by rw [← hRA]; exact hw) hadj))
    have hint : interior (x 0 :: (R ++ [x 1])) = R := by simp [interior]
    have hPint : ∀ w ∈ interior (x 0 :: (R ++ [x 1])), w ∈ A := fun w hw => by
      rw [hint] at hw; rw [← hRA]; exact hw
    have hPlen : 3 ≤ (x 0 :: (R ++ [x 1])).length := by
      rw [length_cons_append_singleton]; omega
    have hAP : ∀ a ∈ A, a ∈ (x 0 :: (R ++ [x 1])) := fun a ha =>
      mem_cons_append_singleton.mpr (Or.inr (Or.inl (by rw [← hRA] at ha; exact ha)))
    have hchoice := vertexComplete_third_term_or_isWheel G hG z A₀ hframe x hws Y hHyp ih y hyY
      hyz hY0 A hA _ hP hPint hPlen hAP
    refine not_both_adj_path_interior G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA hAmin
      hcex _ hP hPint hPlen hchoice ⟨⟨f₁, ?_, h2f₁⟩, ⟨fk, ?_, hyfk⟩⟩
    · rw [hint]; rw [← hRA] at hf₁A; exact hf₁A
    · rw [hint]; rw [← hRA] at hfkA; exact hfkA
  have hu2 := unique_third_term_neighbour_of_goodSet_path hG hws hHyp hyY hyz hA hx20 h2y
    hf₁A hfkA h0f₁ h2f₁ h1fk hyfk hfne hL2 hL1 hL7
  have hnuy := exists_other_hub_neighbour_of_goodSet_path hG hws hHyp hyY hyz hA hx20 h2y
    hf₁A hfkA h0f₁ h2f₁ h1fk hyfk hfne hu2
  exact ⟨hu2, fun a ha hadj => by_contra fun hne => hL1 ⟨⟨a, ha, hne, hadj⟩, hnuy⟩, hnuy⟩

end PaperLib.PerfectGraph
