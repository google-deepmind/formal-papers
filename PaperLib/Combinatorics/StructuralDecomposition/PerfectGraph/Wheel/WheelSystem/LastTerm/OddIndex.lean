/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.LastTerm.AttachingPath
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.LastTerm.WheelPathFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OnlyTwoComplete
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.LastTerm.HubNeighbourTools
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The index `i` is odd

Assume the hypotheses of the last-term theorem: `G` is in `F₇` with no pseudowheel with hub `Y`,
`x₀, …, x_{t+1}` is a wheel system with hub `Y` and `t ≥ 2`, `x_{t+1}` has no neighbour in
`A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any such member
has a neighbour in `A_t`. This file shows that the index `i` of an extended path is odd and that
`pᵢ` is `Y`-complete. It also defines the odd return paths and shows that a prefix
`z-x_{t+1}-p₁-⋯-p_k` ending at the first `X_{t−1}`-complete vertex meets the common hypotheses of
the result on paths with complete ends.

## Main definitions

* `OddReturnPaths`: odd return paths

## Main results

* `odd_index_and_complete_of_isExtendedPath`: `i` is odd and `pᵢ` is complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section
namespace PaperLib.PerfectGraph
open PaperLib.SimpleGraph (IsBerge)
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Assume the hypotheses of the last-term theorem: `G` is in `F₇` with no pseudowheel with hub `Y`,
`x₀, …, x_{t+1}` is a wheel system with hub `Y` and `t ≥ 2`, `x_{t+1}` has no neighbour in
`A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any such member
has a neighbour in `A_t`. Let `x_{t+1}-p₁-⋯-p_m` be an attaching path. Suppose `x_{t+1}` is not
`X_{t−1}`-complete, and `p_k` with `3 ≤ k ≤ m` is the first `X_{t−1}`-complete vertex of the path.
Then `z-x_{t+1}-p₁-⋯-p_k` satisfies the common hypotheses of the result on paths with complete ends,
for `X_{t−1}` and `Y`. -/
theorem wheelPathHypotheses_prefix [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p : List V} (hp : IsAttachingPath G z A₀ x t p)
    {k : ℕ} (hk3 : 3 ≤ k) (hkm : k ≤ p.length)
    (hunc : ¬ VertexComplete G (x (t + 1)) (wheelSystemX x (t - 1)))
    (hkc : VertexComplete G p[k - 1] (wheelSystemX x (t - 1)))
    (hfirst : ∀ j (hj : j < p.length), j + 1 < k →
      ¬ VertexComplete G p[j] (wheelSystemX x (t - 1))) :
    WheelPathHypotheses G (wheelSystemX x (t - 1)) Y
      (z :: x (t + 1) :: p.take k) z p[k - 1] := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨_, _, hframe, ht, hhub, _, _, _⟩ := id h
  obtain ⟨hppath, _, hpA, _⟩ := hp
  have hws := hhub.isWheelSystem
  have hlast : (x (t + 1) :: p.take k).getLast? = some p[k - 1] := by
    have he : k - 1 + 1 = k := by omega
    have hh := getLast?_take_succ p (k - 1) (by omega)
    rw [he] at hh
    have htakepos : 0 < (p.take k).length := by simp only [List.length_take]; omega
    rw [List.getLast?_cons_of_ne_nil (List.ne_nil_of_length_pos htakepos)]
    exact hh
  have hpath : IsPathFrom G (x (t + 1) :: p.take k) (x (t + 1)) p[k - 1] := by
    refine ⟨?_, rfl, hlast⟩
    simpa only [List.take_succ_cons] using isPathList_take hppath (k := k + 1) (by omega)
  have hzP : z ∉ x (t + 1) :: p.take k := by
    intro hm
    rcases List.mem_cons.mp hm with he | hm
    · exact (hws.notMem_and_ne (t + 1) le_rfl).2 he.symm
    · exact z_notMem_wheelSystemA_of_le hws (i := t) (by omega)
        ((hpA z (List.take_subset _ _ hm)).1)
  have hpath' : IsPathFrom G (z :: x (t + 1) :: p.take k) z p[k - 1] := by
    apply isPathFrom_cons hpath (hws.adj (t + 1) le_rfl) hzP
    intro w hw hwu
    rcases List.mem_cons.mp hw with he | hw
    · exact (hwu he).elim
    · exact wheelSystemA_no_nbr ((hpA w (List.take_subset _ _ hw)).1)
  have hXY : G.IsCompleteBetween (wheelSystemX x (t - 1)) Y := by
    rintro w ⟨j, hj, rfl⟩ y hy
    exact hhub.vertexComplete_lt j (by omega) y hy
  have hzX : VertexComplete G z (wheelSystemX x (t - 1)) := by
    rintro w ⟨j, hj, rfl⟩
    exact hws.adj j (by omega)
  refine ⟨?_, ⟨x 0, 0, by omega, rfl⟩, hhub.nonempty,
    anticonnected_wheelSystemX hws (t - 1) (by omega),
    hhub.anticonnected, hXY, hpath', ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr (fun v hvX hvY => G.irrefl (hXY hvX hvY))
  · intro v hv
    rcases List.mem_cons.mp hv with he | hv
    · subst v
      exact ⟨fun hvX => G.irrefl (hzX z hvX),
        fun hvY => G.irrefl (hhub.vertexComplete_center z hvY)⟩
    · rcases List.mem_cons.mp hv with he | hv
      · subst v
        refine ⟨?_, hub_last_notMem hhub⟩
        rintro ⟨j, hj, he⟩
        exact hub_last_ne hhub (by omega) he
      · have hvAt := (hpA v (List.take_subset _ _ hv)).1
        refine ⟨?_, ?_⟩
        · rintro ⟨j, hj, he⟩
          exact wheelSystemA_no_nbr hvAt
            (by simpa only [he] using hws.adj j (by omega))
        · intro hvY
          exact not_mem_wheelSystemA_of_mem_hub hhub.vertexComplete_lt (by omega) hvY hvAt
  · simp only [pathLength, List.length_cons, List.length_take]
    omega
  · intro v hv
    constructor
    · intro hvc
      rcases List.mem_cons.mp hv with he | hv
      · exact Or.inl he
      · rcases List.mem_cons.mp hv with he | hv
        · exact (hunc (he ▸ hvc)).elim
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
          have hjp : j < p.length := by simp only [List.length_take] at hj; omega
          have hjk : j < k := by simp only [List.length_take] at hj; omega
          simp only [List.getElem_take] at hvc ⊢
          have he : j = k - 1 := by
            by_contra hne
            exact hfirst j hjp (by omega) hvc
          subst j
          exact Or.inr rfl
    · rintro (he | he)
      · exact he ▸ hzX
      · exact he ▸ hkc

/-- Every path `R` from `x_t` to a vertex `r`, whose only `X_{t−1}`-complete vertex is `r` and whose
other vertices lie in `A_{t−1}` or on `p`, is odd and has length at least three. -/
@[expose] def OddReturnPaths (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V)
    (t : ℕ) (p : List V) : Prop :=
  ∀ (R : List V) (r : V), IsPathFrom G R (x t) r →
    (∀ v ∈ R, VertexComplete G v (wheelSystemX x (t - 1)) ↔ v = r) →
    (∀ v ∈ R, v ≠ x t → v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p) →
    Odd (pathLength R) ∧ 3 ≤ pathLength R

omit [DecidableEq V] [Fintype V] in
/-- For an extended path, the prefix ending at `q[i - 1]` extends by `x_s` to an induced path
avoiding `z` with no interior neighbour of `z`. -/
private theorem extended_path_to_x_s [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p q : List V} {i s : ℕ} (hext : IsExtendedPath G z A₀ x t p q i s) :
    ∃ hi : i - 1 < q.length,
      IsPathFrom G ((x (t + 1) :: q).take (i + 1)) (x (t + 1)) (q[i - 1]'hi) ∧
      IsPathFrom G (((x (t + 1) :: q).take (i + 1)) ++ [x s]) (x (t + 1)) (x s) ∧
      z ∉ ((x (t + 1) :: q).take (i + 1)) ++ [x s] ∧
      (∀ w ∈ interior (((x (t + 1) :: q).take (i + 1)) ++ [x s]), ¬ G.Adj z w) ∧
      (((x (t + 1) :: q).take (i + 1)) ++ [x s]).length = i + 2 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨_, _, _, ht, hhub, _, _, _⟩ := id h
  obtain ⟨_, hq, hqAt, _, hi2, hiq, hst, hsnone, hcover⟩ := hext
  have hws := hhub.isWheelSystem
  have hi : i - 1 < q.length := by omega
  have hwhole : i < (x (t + 1) :: q).length := by simp only [List.length_cons]; omega
  have helem : (x (t + 1) :: q)[i] = q[i - 1]'hi := by
    cases i with
    | zero => omega
    | succ i => rfl
  have hspi : G.Adj (x s) (q[i - 1]'hi) := by
    obtain ⟨w, hw, hsw⟩ := hcover s hst
    rw [List.take_succ_eq_append_getElem hwhole, List.mem_append] at hw
    rcases hw with hw | hw
    · exact (hsnone w hw hsw).elim
    · have he : w = (x (t + 1) :: q)[i] := List.mem_singleton.mp hw
      simpa only [he, helem] using hsw
  have hpre : IsPathFrom G ((x (t + 1) :: q).take (i + 1)) (x (t + 1)) (q[i - 1]'hi) := by
    refine ⟨isPathList_take hq (by omega), by simp only [List.take_succ_cons, List.head?_cons], ?_⟩
    simpa only [helem] using getLast?_take_succ (x (t + 1) :: q) i hwhole
  have hsNot : x s ∉ (x (t + 1) :: q).take (i + 1) := by
    intro hm
    have hm' := List.take_subset _ _ hm
    rcases List.mem_cons.mp hm' with he | hm'
    · have hi' := hws.inj s (by omega) (t + 1) le_rfl he
      omega
    · exact x_notMem_wheelSystemA hws (j := s) (by omega) (hqAt _ hm')
  have hpath : IsPathFrom G (((x (t + 1) :: q).take (i + 1)) ++ [x s])
      (x (t + 1)) (x s) := by
    apply isPathFrom_concat hpre hspi hsNot
    intro w hw hne
    rw [List.take_succ_eq_append_getElem hwhole, List.mem_append] at hw
    rcases hw with hw | hw
    · exact hsnone w hw
    · exact (hne (by simpa only [List.mem_singleton, helem] using hw)).elim
  have hzNot : z ∉ ((x (t + 1) :: q).take (i + 1)) ++ [x s] := by
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_cons.mp (List.take_subset _ _ hm) with he | hm
      · exact (hws.notMem_and_ne (t + 1) le_rfl).2 he.symm
      · exact z_notMem_wheelSystemA_of_le hws (i := t) (by omega) (hqAt _ hm)
    · exact (hws.notMem_and_ne s (by omega)).2 (List.mem_singleton.mp hm).symm
  have hzI : ∀ w ∈ interior (((x (t + 1) :: q).take (i + 1)) ++ [x s]),
      ¬ G.Adj z w := by
    intro w hw
    have hd := (mem_interior_iff_of_pathFrom hpath).mp hw
    rcases List.mem_append.mp hd.1 with hw | hw
    · rcases List.mem_cons.mp (List.take_subset _ _ hw) with he | hw
      · exact (hd.2.1 he).elim
      · exact wheelSystemA_no_nbr (hqAt _ hw)
    · exact (hd.2.2 (List.mem_singleton.mp hw)).elim
  have hlen : (((x (t + 1) :: q).take (i + 1)) ++ [x s]).length = i + 2 := by
    simp only [List.length_append, List.length_take, List.length_cons, List.length_nil]
    omega
  exact ⟨hi, hpre, hpath, hzNot, hzI, hlen⟩

omit [DecidableEq V] [Fintype V] in
/-- For an extended path, the index `i` is odd, because `z-x_{t+1}-p₁-⋯-pᵢ-x_s-z` is a hole. -/
theorem extended_index_odd [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p q : List V} {i s : ℕ}
    (hext : IsExtendedPath G z A₀ x t p q i s) : Odd i := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hGF, _, _, ht, hhub, _, _, _⟩ := id h
  have ⟨_, _, _, _, hi2, _, hst, _, _⟩ := hext
  have hws := hhub.isWheelSystem
  obtain ⟨_, _, hpath, hzNot, hzI, hlen⟩ := extended_path_to_x_s h hext
  have heven := even_of_path_closed_by_vertex hGF.isBerge hpath
    (by rw [hlen]; omega) hzNot
    (hws.adj (t + 1) le_rfl) (hws.adj s (by omega)) hzI
  rw [hlen] at heven
  obtain ⟨d, hd⟩ := heven
  exact ⟨d - 2, by omega⟩

omit [DecidableEq V] [Fintype V] in
/-- Deleting an edge `{u, v}` does not change adjacency from any vertex `c` distinct from `u` and
`v`. -/
private theorem deleteEdges_adj_iff_of_ne {G : SimpleGraph V} {u v c w : V}
    (hcu : c ≠ u) (hcv : c ≠ v) :
    (G.deleteEdges {s(u, v)}).Adj c w ↔ G.Adj c w := by
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨fun hq => hq.1, fun hq => ⟨hq, ?_⟩⟩
  simp only [Set.mem_singleton_iff, Sym2.eq_iff]
  rintro (⟨h1, -⟩ | ⟨h1, -⟩)
  · exact hcu h1
  · exact hcv h1

omit [DecidableEq V] [Fintype V] in
/-- Every element of `z :: x (t + 1) :: p.take J` is `z`, `x (t + 1)`, or `p[l]` with `l < J`. -/
private theorem mem_prefix_list {z : V} {x : ℕ → V} {t J : ℕ} {p : List V} {v : V}
    (hv : v ∈ z :: x (t + 1) :: p.take J) :
    v = z ∨ v = x (t + 1) ∨ ∃ (l : ℕ) (hl : l < p.length), l < J ∧ p[l]'hl = v := by
  rcases List.mem_cons.mp hv with he | hv
  · exact Or.inl he
  rcases List.mem_cons.mp hv with he | hv
  · exact Or.inr (Or.inl he)
  · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hv
    simp only [List.length_take] at hn
    exact Or.inr (Or.inr ⟨n, by omega, by omega, by simp only [List.getElem_take]⟩)

omit [DecidableEq V] [Fintype V] in
/-- If `l + 1 < i` and `l < q.length`, then `q[l]` belongs to `(u :: q).take i`. -/
private theorem getElem_mem_take_cons {u : V} {q : List V} {i l : ℕ}
    (hl : l < q.length) (hli : l + 1 < i) :
    q[l]'hl ∈ (u :: q).take i := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [List.take_succ_cons]
  refine List.mem_cons_of_mem _ ?_
  have hlt : l < (q.take i').length := by simp only [List.length_take]; omega
  have hh := List.getElem_mem hlt
  rwa [List.getElem_take] at hh

omit [DecidableEq V] [Fintype V] in
/-- The prefix `z :: x (t + 1) :: p.take J` is an induced path from `z` to `p[J - 1]`. -/
private theorem prefix_path_from_z [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t J : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p : List V} (hp : IsAttachingPath G z A₀ x t p) (hJ1 : 1 ≤ J) (hJp : J ≤ p.length) :
    IsPathFrom G (z :: x (t + 1) :: p.take J) z (p[J - 1]'(by omega)) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨_, _, _, ht, hhub, _, _, _⟩ := id h
  obtain ⟨hpcons, _, hpAboth, _⟩ := hp
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have hJ1p : J - 1 < p.length := by omega
  have hpretake : (x (t + 1) :: p).take (J + 1) = x (t + 1) :: p.take J := List.take_succ_cons
  have hpre0 : IsPathList G (x (t + 1) :: p.take J) := by
    rw [← hpretake]; exact isPathList_take hpcons (by omega)
  have hprelast : (x (t + 1) :: p.take J).getLast? = some (p[J - 1]'hJ1p) := by
    have hh := getLast?_slice (x (t + 1) :: p) (i := 0) (j := J)
      (Nat.zero_le _) (by simp only [List.length_cons]; omega)
    simp only [List.drop_zero, Nat.sub_zero] at hh
    rw [hpretake] at hh
    rw [hh]
    congr 1
    rw [getElem_congr_idx (x (t + 1) :: p)
      (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons]; omega) (by omega : J = J - 1 + 1)]
    rfl
  have hznot : z ∉ (x (t + 1) :: p.take J) := by
    intro hm
    rcases List.mem_cons.mp hm with he | hm
    · exact (hws.notMem_and_ne (t + 1) le_rfl).2 he.symm
    · exact z_notMem_wheelSystemA_of_le hws (i := t) (by omega)
        (hpAboth _ (List.mem_of_mem_take hm)).1
  have hzother : ∀ w ∈ (x (t + 1) :: p.take J), w ≠ x (t + 1) → ¬ G.Adj z w := by
    intro w hw hne
    rcases List.mem_cons.mp hw with he | hw
    · exact (hne he).elim
    · exact wheelSystemA_no_nbr (hpAboth w (List.mem_of_mem_take hw)).1
  exact isPathFrom_cons ⟨hpre0, List.head?_cons, hprelast⟩ (hws.adj (t + 1) le_rfl) hznot hzother

omit [DecidableEq V] [Fintype V] in
/-- Construct a path `W` from `p[J - 1]` to `y` of length at least three whose interior lies in
`A_{t-1} ∪ p.drop J`. -/
private theorem exists_tail_path_to_hub [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t i : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p : List V} (hp : IsAttachingPath G z A₀ x t p) (hc3 : HubHasNeighbours G z A₀ x t Y p)
    (hi2 : 2 ≤ i) {y : V} (hy : y ∈ Y) (hyx : ¬ G.Adj y (x (t + 1)))
    (hypp : ∀ (l : ℕ) (hl : l < p.length), l < i → ¬ G.Adj y (p[l]'hl)) :
    ∃ (hJ1p : min i p.length - 1 < p.length) (W : List V),
      IsPathFrom G W (p[min i p.length - 1]'hJ1p) y ∧ 3 ≤ W.length ∧
      (∀ v ∈ interior W,
        v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p.drop (min i p.length)) ∧
      (∀ v ∈ W.drop 1,
        v = y ∨ v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p.drop (min i p.length)) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨_, _, _, ht, hhub, _, _, _⟩ := id h
  obtain ⟨hpcons, hpne, hpAboth, hpatt⟩ := id hp
  have hpm : 0 < p.length := List.length_pos_of_ne_nil hpne
  have hppath : IsPathList G p := by
    have := isPathList_drop hpcons (k := 1) (by simp only [List.length_cons]; omega)
    simpa only [List.drop_succ_cons, List.drop_zero] using this
  set J : ℕ := min i p.length
  have hJ1p : J - 1 < p.length := by omega
  set B : Set V := wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p.drop J}
  have hdropmem : ∀ (l : ℕ) (hl : l < p.length), J ≤ l → (p[l]'hl) ∈ p.drop J := by
    intro l hl hJl
    have hidx : l - J < (p.drop J).length := by simp only [List.length_drop]; omega
    have hh := List.getElem_mem hidx
    rw [List.getElem_drop] at hh
    rwa [getElem_congr_idx p (by omega) hl (by omega)] at hh
  have hstartnbr : ∃ b ∈ B, G.Adj (p[J - 1]'hJ1p) b := by
    rcases Nat.lt_or_ge J p.length with hlt | hge
    · refine ⟨p[J]'hlt, Or.inr (hdropmem J hlt le_rfl), ?_⟩
      have hh := path_adj_succ hppath (i := J - 1) (by omega)
      rwa [getElem_congr_idx p (a := J - 1 + 1) (b := J) (by omega) hlt (by omega)] at hh
    · obtain ⟨a, ha, hadj⟩ := (hpatt (p.length - 1) (by omega)).mpr (by omega)
      exact ⟨a, Or.inl ha, by
        rw [getElem_congr_idx p (a := J - 1) (b := p.length - 1) hJ1p (by omega) (by omega)]
        exact hadj⟩
  have hynbr : ∃ b ∈ B, G.Adj y b := by
    obtain ⟨a, ha, hya⟩ := hc3 y hy
    rcases ha with ha | ha | ha
    · exact ⟨a, Or.inl ha, hya⟩
    · exact absurd (ha ▸ hya) hyx
    · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem ha
      have hli : ¬ l < i := fun hc => hypp l hl hc hya
      exact ⟨_, Or.inr (hdropmem l hl (by omega)), hya⟩
  obtain ⟨W, hW, hWint⟩ :=
    exists_path_interior_in (connectedSet_union_drop_of_isAttachingPath h hp J) hstartnbr hynbr
  have hyAt : y ∉ wheelSystemA G z A₀ x t :=
    not_mem_wheelSystemA_of_mem_hub hhub.vertexComplete_lt (j := t) (by omega) hy
  have hW3 : 3 ≤ W.length := three_le_length_of_not_adj hW
    (fun he => hyAt (he ▸ (hpAboth _ (List.getElem_mem hJ1p)).1))
    (fun hc => hypp (J - 1) hJ1p (by omega) hc.symm)
  have hWnd : W.Nodup := path_nodup hW.1
  have hW0 : W[0]'(by omega) = (p[J - 1]'hJ1p) := getElem_zero_of_head? hW.2.1 (by omega)
  have hRmem : ∀ v ∈ W.drop 1, v = y ∨ v ∈ B := by
    intro v hv
    by_cases hvy : v = y
    · exact Or.inl hvy
    refine Or.inr (hWint v ?_)
    rw [mem_interior_iff_of_pathFrom hW]
    refine ⟨List.mem_of_mem_drop hv, ?_, hvy⟩
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hv
    simp only [List.length_drop] at hn
    simp only [List.getElem_drop]
    intro he
    rw [← hW0] at he
    have := hWnd.getElem_inj_iff.mp he
    omega
  exact ⟨hJ1p, W, hW, hW3, hWint, hRmem⟩

omit [DecidableEq V] [Fintype V] in
/-- The prefix `Pl = z :: x (t + 1) :: p.take J` and `W.drop 1` are disjoint and have cross edges
only between `p[J - 1]` and `W[1]` and between `z` and `y`. -/
private theorem disjoint_and_cross_adj_prefix_tail [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t i : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p W : List V} (hp : IsAttachingPath G z A₀ x t p) (hi2 : 2 ≤ i)
    {y : V} (hy : y ∈ Y) (hyx : ¬ G.Adj y (x (t + 1)))
    (hypp : ∀ (l : ℕ) (hl : l < p.length), l < i → ¬ G.Adj y (p[l]'hl))
    {hJ1p : min i p.length - 1 < p.length}
    (hW : IsPathFrom G W (p[min i p.length - 1]'hJ1p) y) (hW3 : 3 ≤ W.length)
    (hRmem : ∀ v ∈ W.drop 1,
      v = y ∨ v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p.drop (min i p.length)) :
    (∀ v ∈ z :: x (t + 1) :: p.take (min i p.length), v ∉ W.drop 1) ∧
    (∀ v ∈ z :: x (t + 1) :: p.take (min i p.length), ∀ w ∈ W.drop 1,
      G.Adj v w ↔
        (v = p[min i p.length - 1]'hJ1p ∧ w = W[1]'(by omega)) ∨ (v = z ∧ w = y)) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨_, _, _, ht, hhub, hxt1A, _, _⟩ := id h
  obtain ⟨hpcons, hpne, hpAboth, hpatt⟩ := id hp
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have hppath : IsPathList G p := by
    have := isPathList_drop hpcons (k := 1) (by simp only [List.length_cons]; omega)
    simpa only [List.drop_succ_cons, List.drop_zero] using this
  have hpnd : p.Nodup := path_nodup hppath
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hpAboth v hv).1
  set J : ℕ := min i p.length
  set B : Set V := wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p.drop J}
  have hBAt : B ⊆ wheelSystemA G z A₀ x t := by
    rintro v (hv | hv)
    · exact wheelSystemA_mono (by omega) hv
    · exact hpA v (List.mem_of_mem_drop hv)
  have hdropidx : ∀ w ∈ p.drop J, ∃ (l : ℕ) (hl : l < p.length), J ≤ l ∧ p[l]'hl = w := by
    intro w hw
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hw
    simp only [List.length_drop] at hn
    exact ⟨J + n, by omega, by omega, by simp only [List.getElem_drop]⟩
  have hW0 : W[0]'(by omega) = p[J - 1]'hJ1p := getElem_zero_of_head? hW.2.1 (by omega)
  have hzy : G.Adj z y := hhub.vertexComplete_center y hy
  have hyAt : y ∉ wheelSystemA G z A₀ x t :=
    not_mem_wheelSystemA_of_mem_hub hhub.vertexComplete_lt (j := t) (by omega) hy
  have hdisj : ∀ v ∈ z :: x (t + 1) :: p.take J, v ∉ W.drop 1 := by
    intro v hv hvR
    rcases hRmem v hvR with rfl | hvB
    · rcases mem_prefix_list hv with rfl | rfl | ⟨l, hl, _, he⟩
      · exact G.irrefl hzy
      · exact hub_last_notMem hhub hy
      · exact hyAt (he ▸ hpA _ (List.getElem_mem hl))
    · rcases mem_prefix_list hv with rfl | rfl | ⟨l, hl, hlJ, he⟩
      · exact z_notMem_wheelSystemA_of_le hws (i := t) (by omega) (hBAt hvB)
      · exact x_notMem_wheelSystemA hws (j := t + 1) le_rfl (hBAt hvB)
      · rcases hvB with hvB | hvB
        · exact (hpAboth _ (List.getElem_mem hl)).2 (he ▸ hvB)
        · obtain ⟨l', hl', hJl', he'⟩ := hdropidx _ hvB
          have := hpnd.getElem_inj_iff.mp (he.trans he'.symm)
          omega
  have hWuniq : ∀ v ∈ W.drop 1, G.Adj (p[J - 1]'hJ1p) v → v = W[1]'(by omega) := by
    intro v hv hadj
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hv
    simp only [List.length_drop] at hn
    simp only [List.getElem_drop] at hadj ⊢
    rw [← hW0] at hadj
    have hnn := (path_adj_iff hW.1 (by omega) (by omega)).mp hadj
    exact getElem_congr_idx W (by omega) (by omega) (by omega)
  refine ⟨hdisj, fun v hv w hw => ⟨fun hadj => ?_, ?_⟩⟩
  · rcases mem_prefix_list hv with rfl | rfl | ⟨l, hl, hlJ, rfl⟩
    · rcases hRmem w hw with rfl | hwB
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd hadj (wheelSystemA_no_nbr (hBAt hwB))
    · exfalso
      rcases hRmem w hw with rfl | hwB
      · exact hyx hadj.symm
      · rcases hwB with hwB | hwB
        · exact hxt1A w hwB hadj
        · obtain ⟨l', hl', hJl', rfl⟩ := hdropidx _ hwB
          have hcons : G.Adj ((x (t + 1) :: p)[0]'(by simp only [List.length_cons]; omega))
              ((x (t + 1) :: p)[l' + 1]'(by simp only [List.length_cons]; omega)) := hadj
          have := (path_adj_iff hpcons (by simp only [List.length_cons]; omega)
            (by simp only [List.length_cons]; omega)).mp hcons
          omega
    · by_cases hlJ1 : l = J - 1
      · refine Or.inl ⟨getElem_congr_idx p hl hJ1p hlJ1, ?_⟩
        exact hWuniq w hw (by rwa [← getElem_congr_idx p hl hJ1p hlJ1])
      · exfalso
        rcases hRmem w hw with rfl | hwB
        · exact hypp l hl (by omega) hadj.symm
        · rcases hwB with hwB | hwB
          · have := (hpatt l hl).mp ⟨w, hwB, hadj⟩
            omega
          · obtain ⟨l', hl', hJl', rfl⟩ := hdropidx _ hwB
            have := (path_adj_iff hppath hl hl').mp hadj
            omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [← hW0]; exact path_adj_succ hW.1 (i := 0) (by omega)
    · exact hzy

omit [DecidableEq V] [Fintype V] in
/-- Given a hub vertex `y` nonadjacent to `x_{t+1}` and `q.take i`, construct a hole through
`z-x_{t+1}-p₁-⋯-p_J` and a path `W` from `p_J` to `y` whose interior lies in
`A_{t-1} ∪ p.drop J`. -/
private theorem exists_hole_through_prefix_and_hub [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p q : List V} {i s : ℕ} (hp : IsAttachingPath G z A₀ x t p)
    (hc3 : HubHasNeighbours G z A₀ x t Y p)
    (hext : IsExtendedPath G z A₀ x t p q i s)
    {y : V} (hy : y ∈ Y) (hyx : ¬ G.Adj y (x (t + 1)))
    (hyp : ∀ w ∈ q.take i, ¬ G.Adj y w) :
    ∃ (hJ1p : min i p.length - 1 < p.length) (W : List V),
      IsPathFrom G W (p[min i p.length - 1]'hJ1p) y ∧ 3 ≤ W.length ∧
      (∀ v ∈ interior W,
        v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p.drop (min i p.length)) ∧
      (∀ v ∈ W.drop 1,
        v = y ∨ v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p.drop (min i p.length)) ∧
      IsHoleList G ((z :: x (t + 1) :: p.take (min i p.length)) ++ W.drop 1) ∧
      y ∉ (z :: x (t + 1) :: p.take (min i p.length)) ∧
      (∀ v ∈ z :: x (t + 1) :: p.take (min i p.length), G.Adj y v → v = z) ∧
      (∀ w ∈ (z :: x (t + 1) :: p.take (min i p.length)) ++ W.drop 1,
        G.Adj z w → w = x (t + 1) ∨ w = y) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨_, _, _, ht, hhub, _, _, _⟩ := id h
  obtain ⟨hpref, _, _, _, hi2, _, _, _, _⟩ := id hext
  have ⟨_, hpne, hpAboth, _⟩ := hp
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have hpm : 0 < p.length := List.length_pos_of_ne_nil hpne
  set J : ℕ := min i p.length
  have hypp : ∀ (l : ℕ) (hl : l < p.length), l < i → ¬ G.Adj y (p[l]'hl) := by
    intro l hl hli
    have hlq : l < q.length := by have := hpref.length_le; omega
    have hlt : l < (q.take i).length := by simp only [List.length_take]; omega
    have hmem : q[l]'hlq ∈ q.take i := by
      have hh := List.getElem_mem hlt; rwa [List.getElem_take] at hh
    rw [hpref.getElem hl]
    exact hyp _ hmem
  have hPpath := prefix_path_from_z h hp (J := J) (by omega) (by omega)
  obtain ⟨hJ1p, W, hW, hW3, hWint, hRmem⟩ := exists_tail_path_to_hub h hp hc3 hi2 hy hyx hypp
  obtain ⟨hdisj, hcross⟩ :=
    disjoint_and_cross_adj_prefix_tail h hp hi2 hy hyx hypp hW hW3 hRmem
  have hWlast : W[W.length - 1]'(by omega) = y := getElem_last_of_getLast? hW.2.2 (by omega)
  have hRhead : (W.drop 1).head? = some (W[1]'(by omega)) := by
    rw [List.head?_eq_getElem?,
      List.getElem?_eq_getElem (by simp only [List.length_drop]; omega)]
    congr 1; simp only [List.getElem_drop]
  have hRlast : (W.drop 1).getLast? = some y := by
    rw [List.getLast?_drop, ite_eq_right (by omega), List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega), hWlast]
  have hR : IsPathFrom G (W.drop 1) (W[1]'(by omega)) y :=
    ⟨isPathList_drop hW.1 (by omega), hRhead, hRlast⟩
  set Pl : List V := z :: x (t + 1) :: p.take J
  have hPllen : Pl.length = J + 2 := by simp only [Pl, List.length_cons, List.length_take]; omega
  have hC : IsHoleList G (Pl ++ W.drop 1) :=
    glue_hole hPpath hR hdisj hcross (by simp only [List.length_drop]; omega)
  have hyPl : y ∉ Pl := fun hm => hdisj y hm (mem_of_getLast?_eq_some hRlast)
  have hW1ney : W[1]'(by omega) ≠ y := by
    rw [← hWlast]
    exact fun he => by have := (path_nodup hW.1).getElem_inj_iff.mp he; omega
  have hCne_y : ∀ v ∈ Pl, G.Adj y v → v = z := by
    intro v hv hadj
    rcases (hcross v hv y (mem_of_getLast?_eq_some hRlast)).mp hadj.symm with ⟨-, he⟩ | ⟨he, -⟩
    · exact absurd he.symm hW1ney
    · exact he
  have hpmz : p[J - 1]'hJ1p ≠ z := fun he =>
    z_notMem_wheelSystemA_of_le hws (i := t) (by omega) (he ▸ (hpAboth _ (List.getElem_mem hJ1p)).1)
  have hzC : ∀ w ∈ Pl ++ W.drop 1, G.Adj z w → w = x (t + 1) ∨ w = y := by
    intro w hw hadj
    rcases List.mem_append.mp hw with hw | hw
    · refine Or.inl ?_
      obtain ⟨n, hn, hnw⟩ := List.getElem_of_mem hw
      have hz0 : Pl[0]'(by omega) = z := rfl
      rw [← hnw] at hadj ⊢; rw [← hz0] at hadj
      have := (path_adj_iff hPpath.1 (by omega) hn).mp hadj
      rw [getElem_congr_idx Pl hn (by omega) (by omega : n = 1)]; rfl
    · rcases (hcross z List.mem_cons_self w hw).mp hadj with ⟨he, -⟩ | ⟨-, he⟩
      · exact absurd he hpmz.symm
      · exact Or.inr he
  exact ⟨hJ1p, W, hW, hW3, hWint, hRmem, hC, hyPl, hCne_y, hzC⟩

omit [DecidableEq V] [Fintype V] in
/-- The set `X_t` either has a hat or a leap on the prefix hole `Pl ++ W.drop 1` across `z-y`. -/
private theorem hat_or_leap_on_prefix_hole [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p : List V} {i : ℕ} (hp : IsAttachingPath G z A₀ x t p) (hi2 : 2 ≤ i)
    {y : V} (hy : y ∈ Y) {hJ1p : min i p.length - 1 < p.length} {W : List V}
    (hW : IsPathFrom G W (p[min i p.length - 1]'hJ1p) y) (hW3 : 3 ≤ W.length)
    (hRmem : ∀ v ∈ W.drop 1,
      v = y ∨ v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p.drop (min i p.length))
    (hC : IsHoleList G ((z :: x (t + 1) :: p.take (min i p.length)) ++ W.drop 1)) :
    (∃ v ∈ wheelSystemX x t,
        IsHatForHole G ((z :: x (t + 1) :: p.take (min i p.length)) ++ W.drop 1) z y v) ∨
      ∃ a ∈ wheelSystemX x t, ∃ b ∈ wheelSystemX x t,
        IsLeapForHole G ((z :: x (t + 1) :: p.take (min i p.length)) ++ W.drop 1) z y a b ∨
        IsLeapForHole G ((z :: x (t + 1) :: p.take (min i p.length)) ++ W.drop 1) y z a b := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hGF, _, _, ht, hhub, _, _, _⟩ := id h
  obtain ⟨_, hpne, hpAboth, _⟩ := hp
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have hpm : 0 < p.length := List.length_pos_of_ne_nil hpne
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hpAboth v hv).1
  set J : ℕ := min i p.length
  set B : Set V := wheelSystemA G z A₀ x (t - 1) ∪ {v : V | v ∈ p.drop J}
  have hBAt : B ⊆ wheelSystemA G z A₀ x t := by
    rintro v (hv | hv)
    · exact wheelSystemA_mono (by omega) hv
    · exact hpA v (List.mem_of_mem_drop hv)
  set Pl : List V := z :: x (t + 1) :: p.take J
  set C : List V := Pl ++ W.drop 1
  have hClen : C.length = J + 2 + (W.length - 1) := by
    simp only [C, Pl, List.length_append, List.length_cons, List.length_take, List.length_drop]
    omega
  have hWlast : W[W.length - 1]'(by omega) = y := getElem_last_of_getLast? hW.2.2 (by omega)
  have hRlast : (W.drop 1).getLast? = some y := by
    rw [List.getLast?_drop, ite_eq_right (by omega), List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega), hWlast]
  have hymem : y ∈ C := List.mem_append_right _ (mem_of_getLast?_eq_some hRlast)
  have hzmem : z ∈ C := List.mem_append_left _ List.mem_cons_self
  have hCmem : ∀ w ∈ C, w = y ∨ w ∈ Pl ∨ w ∈ B := by
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact Or.inr (Or.inl hw)
    · rcases hRmem w hw with rfl | hwB
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hwB)
  have hCX : ∀ w ∈ C, w ∉ wheelSystemX x t := by
    rintro w hw ⟨j, hj, rfl⟩
    rcases hCmem _ hw with he | hw' | hwB
    · exact G.irrefl (he ▸ hhub.vertexComplete_lt j (by omega) y hy)
    · rcases mem_prefix_list hw' with he | he | ⟨l, hl, _, he⟩
      · exact (hws.notMem_and_ne j (by omega)).2 he
      · have := hws.inj j (by omega) (t + 1) le_rfl he; omega
      · exact x_notMem_wheelSystemA hws (j := j) (by omega) (he ▸ hpA _ (List.getElem_mem hl))
    · exact x_notMem_wheelSystemA hws (j := j) (by omega) (hBAt hwB)
  have hzX : VertexComplete G z (wheelSystemX x t) := fun _ ⟨j, hj, he⟩ =>
    he ▸ hws.adj j (by omega)
  have hyX : VertexComplete G y (wheelSystemX x t) := fun _ ⟨j, hj, he⟩ =>
    he ▸ (hhub.vertexComplete_lt j (by omega) y hy).symm
  have honly : ∀ w ∈ C, VertexComplete G w (wheelSystemX x t) → w = z ∨ w = y := by
    intro w hw hwc
    rcases hCmem w hw with rfl | hw' | hwB
    · exact Or.inr rfl
    · rcases mem_prefix_list hw' with he | he | ⟨l, hl, _, he⟩
      · exact Or.inl he
      · exfalso
        have hh := hws.not_vertexComplete (t + 1) (by omega) le_rfl
        simp only [Nat.add_sub_cancel] at hh
        exact hh (he ▸ hwc)
      · exact absurd hwc (wheelSystemA_no_complete (he ▸ hpA _ (List.getElem_mem hl)))
    · exact absurd hwc (wheelSystemA_no_complete (hBAt hwB))
  exact hat_or_leap_of_complete_edge G hGF.isBerge (wheelSystemX x t)
    (anticonnected_wheelSystemX hws t (by omega)) C hC hCX
    (by simp only [holeLength]; omega) z y hzmem hymem (hhub.vertexComplete_center y hy) hzX hyX
    honly

omit [DecidableEq V] [Fintype V] in
/-- Given a rotation `D` of the prefix hole `C` with endpoints `{z, y}`, a leap vertex `c₁` whose
only neighbours on `D` are the endpoints and a neighbour of `y` avoids `Pl \ {z}`, and a leap vertex
`c₂` whose neighbours on `D` are the endpoints and `x_{t+1}` is adjacent to `x_{t+1}` and not to
`p[J - 1]`. -/
private theorem avoid_and_adj_of_leap_endpoints {G : SimpleGraph V} {z y xt1 pm : V}
    {Pl C D : List V} (hPlC : ∀ w ∈ Pl, w ∈ C) (hCD : ∀ w ∈ C, w ∈ D)
    (hyPl : y ∉ Pl) (hCne_y : ∀ v ∈ Pl, G.Adj y v → v = z)
    (hpmC : pm ∈ C) (hpmz : pm ≠ z) (hpmy : pm ≠ y) (hpmx : pm ≠ xt1)
    (hends : ∀ (n : ℕ) (hn : n < D.length), (n = 0 ∨ n = D.length - 1) →
      D[n]'hn = z ∨ D[n]'hn = y)
    {c₁ c₂ : V} {e₁ e₂ : ℕ} (he₁ : e₁ < D.length) (he₂ : e₂ < D.length)
    (hye₁ : G.Adj y (D[e₁]'he₁)) (hDe₂ : D[e₂]'he₂ = xt1)
    (hnb₁ : ∀ (n : ℕ) (hn : n < D.length),
      G.Adj c₁ (D[n]'hn) → n = 0 ∨ n = e₁ ∨ n = D.length - 1)
    (hnb₂ : ∀ (n : ℕ) (hn : n < D.length),
      G.Adj c₂ (D[n]'hn) ↔ n = 0 ∨ n = e₂ ∨ n = D.length - 1) :
    (∀ w ∈ Pl, w ≠ z → ¬ G.Adj c₁ w) ∧ (G.Adj c₂ xt1 ∧ ¬ G.Adj c₂ pm) := by
  refine ⟨?_, by rw [← hDe₂]; exact (hnb₂ e₂ he₂).mpr (Or.inr (Or.inl rfl)), ?_⟩
  · intro w hw hwz hadj
    obtain ⟨n, hn, hnw⟩ := List.getElem_of_mem (hCD w (hPlC w hw))
    rw [← hnw] at hadj hwz hw
    rcases hnb₁ n hn hadj with h0 | h1 | h2
    · rcases hends n hn (Or.inl h0) with hc | hc
      · exact hwz hc
      · exact hyPl (hc ▸ hw)
    · exact hwz (hCne_y _ hw (by rw [getElem_congr_idx D hn he₁ h1]; exact hye₁))
    · rcases hends n hn (Or.inr h2) with hc | hc
      · exact hwz hc
      · exact hyPl (hc ▸ hw)
  · intro hadj
    obtain ⟨n, hn, hnw⟩ := List.getElem_of_mem (hCD pm hpmC)
    rw [← hnw] at hadj
    rcases (hnb₂ n hn).mp hadj with h0 | h1 | h2
    · rcases hends n hn (Or.inl h0) with hc | hc
      · exact hpmz (by rw [← hnw, hc])
      · exact hpmy (by rw [← hnw, hc])
    · exact hpmx (by rw [← hnw, getElem_congr_idx D hn he₂ h1, hDe₂])
    · rcases hends n hn (Or.inr h2) with hc | hc
      · exact hpmz (by rw [← hnw, hc])
      · exact hpmy (by rw [← hnw, hc])

omit [DecidableEq V] [Fintype V] in
/-- From a hat or leap in `X_t` on the prefix hole `Pl ++ W.drop 1`, extract an `x_j` with no
neighbour on `x_{t+1} :: p.take J` together with either full avoidance of the hole interior or
an `x_{j'}` adjacent to `x_{t+1}` and nonadjacent to `p_{J-1}`. -/
private theorem exists_avoiding_x_of_prefix_hole [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p : List V} {i : ℕ} (hp : IsAttachingPath G z A₀ x t p) (hi2 : 2 ≤ i)
    {y : V} (hy : y ∈ Y) {hJ1p : min i p.length - 1 < p.length} {W : List V}
    (hW : IsPathFrom G W (p[min i p.length - 1]'hJ1p) y) (hW3 : 3 ≤ W.length)
    (hRmem : ∀ v ∈ W.drop 1,
      v = y ∨ v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p.drop (min i p.length))
    (hC : IsHoleList G ((z :: x (t + 1) :: p.take (min i p.length)) ++ W.drop 1))
    (hyPl : y ∉ (z :: x (t + 1) :: p.take (min i p.length)))
    (hCne_y : ∀ v ∈ z :: x (t + 1) :: p.take (min i p.length), G.Adj y v → v = z)
    (hzC : ∀ w ∈ (z :: x (t + 1) :: p.take (min i p.length)) ++ W.drop 1,
      G.Adj z w → w = x (t + 1) ∨ w = y) :
    ∃ j ≤ t,
      (∀ w ∈ z :: x (t + 1) :: p.take (min i p.length), w ≠ z → ¬ G.Adj (x j) w) ∧
      ((∀ w ∈ (z :: x (t + 1) :: p.take (min i p.length)) ++ W.drop 1,
          w ≠ z → w ≠ y → ¬ G.Adj (x j) w) ∨
        ∃ j' ≤ t, G.Adj (x j') (x (t + 1)) ∧
          ¬ G.Adj (x j') (p[min i p.length - 1]'hJ1p)) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨_, _, _, ht, hhub, _, _, _⟩ := id h
  obtain ⟨_, hpne, hpAboth, _⟩ := id hp
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have hpm : 0 < p.length := List.length_pos_of_ne_nil hpne
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hpAboth v hv).1
  have h210 := hat_or_leap_on_prefix_hole h hp hi2 hy hW hW3 hRmem hC
  set J : ℕ := min i p.length
  set Pl : List V := z :: x (t + 1) :: p.take J
  set C : List V := Pl ++ W.drop 1
  have hJ1 : 1 ≤ J := by omega
  have hClen : C.length = J + 2 + (W.length - 1) := by
    simp only [C, Pl, List.length_append, List.length_cons, List.length_take, List.length_drop]
    omega
  have hC5 : 5 ≤ C.length := by omega
  have hpmC : p[J - 1]'hJ1p ∈ C := by
    refine List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))
    have hlt : J - 1 < (p.take J).length := by simp only [List.length_take]; omega
    have hh := List.getElem_mem hlt; rwa [List.getElem_take] at hh
  have hpmz : p[J - 1]'hJ1p ≠ z := fun he =>
    z_notMem_wheelSystemA_of_le hws (i := t) (by omega) (he ▸ hpA _ (List.getElem_mem hJ1p))
  have hpmy : p[J - 1]'hJ1p ≠ y := fun he =>
    not_mem_wheelSystemA_of_mem_hub hhub.vertexComplete_lt (j := t) (by omega) hy
      (he ▸ hpA _ (List.getElem_mem hJ1p))
  have hpmx : p[J - 1]'hJ1p ≠ x (t + 1) := fun he =>
    x_notMem_wheelSystemA hws (j := t + 1) le_rfl (he ▸ hpA _ (List.getElem_mem hJ1p))
  rcases h210 with ⟨_, ⟨j, hj, rfl⟩, hhat⟩ | ⟨a, haX, b, hbX, hleap⟩
  · obtain ⟨_, _, _, _, _, _, hfull⟩ := hhat
    exact ⟨j, by omega, fun w hw hwz => hfull w (List.mem_append_left _ hw) hwz
      (fun he => hyPl (he ▸ hw)), Or.inl hfull⟩
  · have hXne : ∀ c ∈ wheelSystemX x t, c ≠ z ∧ c ≠ y := fun _ ⟨j, hj, he⟩ => he ▸
      ⟨(hws.notMem_and_ne j (by omega)).2,
        fun hcy => G.irrefl (hcy ▸ hhub.vertexComplete_lt j (by omega) y hy)⟩
    have ⟨haz, hay⟩ := hXne a haX
    have ⟨hbz, hby⟩ := hXne b hbX
    obtain ⟨ja, hja, rfl⟩ := haX
    obtain ⟨jb, hjb, rfl⟩ := hbX
    rcases hleap with ⟨-, idx, hhead, hlast, hDpath, _, -, -, hAdjA, hAdjB⟩ |
        ⟨-, idx, hhead, hlast, hDpath, _, -, -, hAdjA, hAdjB⟩
    · have hDlen : (C.rotate idx).length = C.length := List.length_rotate ..
      have hD0 : (C.rotate idx)[0]'(by omega) = y := getElem_zero_of_head? hhead (by omega)
      have hDl : (C.rotate idx)[(C.rotate idx).length - 1]'(by omega) = z :=
        getElem_last_of_getLast? hlast (by omega)
      have hadj2 : G.Adj z ((C.rotate idx)[(C.rotate idx).length - 2]'(by omega)) := by
        have hh := path_adj_succ hDpath (i := (C.rotate idx).length - 2) (by omega)
        rw [getElem_congr_idx (C.rotate idx) (a := (C.rotate idx).length - 2 + 1)
          (b := (C.rotate idx).length - 1) (by omega) (by omega) (by omega), hDl] at hh
        exact ((SimpleGraph.deleteEdges_adj.mp hh).1).symm
      have hDe : (C.rotate idx)[(C.rotate idx).length - 2]'(by omega) = x (t + 1) := by
        rcases hzC _ (List.mem_rotate.mp (List.getElem_mem _)) hadj2 with hc | hc
        · exact hc
        · rw [← hD0] at hc; have := (List.nodup_rotate.mpr hC.2.1).getElem_inj_iff.mp hc; omega
      have ⟨h1, h2⟩ := avoid_and_adj_of_leap_endpoints (D := C.rotate idx)
        (fun _ => List.mem_append_left _)
        (fun _ => List.mem_rotate.mpr) hyPl hCne_y hpmC hpmz hpmy hpmx
        (fun n hn hc => hc.elim
          (fun h0 => Or.inr (by rw [getElem_congr_idx _ hn (by omega) h0]; exact hD0))
          (fun hl => Or.inl (by rw [getElem_congr_idx _ hn (by omega) hl]; exact hDl)))
        (e₁ := 1) (e₂ := (C.rotate idx).length - 2) (by omega) (by omega)
        (by have hh := path_adj_succ hDpath (i := 0) (by omega)
            rw [hD0] at hh; exact (SimpleGraph.deleteEdges_adj.mp hh).1) hDe
        (fun n hn hadj => (hAdjA n hn).mp ((deleteEdges_adj_iff_of_ne haz hay).mpr hadj))
        (fun n hn => (deleteEdges_adj_iff_of_ne hbz hby).symm.trans (hAdjB n hn))
      exact ⟨ja, by omega, h1, Or.inr ⟨jb, by omega, h2⟩⟩
    · have hDlen : (C.rotate idx).length = C.length := List.length_rotate ..
      have hD0 : (C.rotate idx)[0]'(by omega) = z := getElem_zero_of_head? hhead (by omega)
      have hDl : (C.rotate idx)[(C.rotate idx).length - 1]'(by omega) = y :=
        getElem_last_of_getLast? hlast (by omega)
      have hadj2 : G.Adj z ((C.rotate idx)[1]'(by omega)) := by
        have hh := path_adj_succ hDpath (i := 0) (by omega)
        rw [hD0] at hh; exact (SimpleGraph.deleteEdges_adj.mp hh).1
      have hDe : (C.rotate idx)[1]'(by omega) = x (t + 1) := by
        rcases hzC _ (List.mem_rotate.mp (List.getElem_mem _)) hadj2 with hc | hc
        · exact hc
        · rw [← hDl] at hc; have := (List.nodup_rotate.mpr hC.2.1).getElem_inj_iff.mp hc; omega
      have ⟨h1, h2⟩ := avoid_and_adj_of_leap_endpoints (D := C.rotate idx)
        (fun _ => List.mem_append_left _)
        (fun _ => List.mem_rotate.mpr) hyPl hCne_y hpmC hpmz hpmy hpmx
        (fun n hn hc => hc.elim
          (fun h0 => Or.inl (by rw [getElem_congr_idx _ hn (by omega) h0]; exact hD0))
          (fun hl => Or.inr (by rw [getElem_congr_idx _ hn (by omega) hl]; exact hDl)))
        (e₁ := (C.rotate idx).length - 2) (e₂ := 1) (by omega) (by omega)
        (by have hh := path_adj_succ hDpath (i := (C.rotate idx).length - 2) (by omega)
            rw [getElem_congr_idx (C.rotate idx) (a := (C.rotate idx).length - 2 + 1)
              (b := (C.rotate idx).length - 1) (by omega) (by omega) (by omega), hDl] at hh
            exact ((SimpleGraph.deleteEdges_adj.mp hh).1).symm) hDe
        (fun n hn hadj => (hAdjB n hn).mp ((deleteEdges_adj_iff_of_ne hby hbz).mpr hadj))
        (fun n hn => (deleteEdges_adj_iff_of_ne hay haz).symm.trans (hAdjA n hn))
      exact ⟨jb, by omega, h1, Or.inr ⟨ja, by omega, h2⟩⟩

omit [DecidableEq V] [Fintype V] in
/-- If `y ∈ Y` has no neighbour in `x_{t+1} :: q.take i`, then some `x_j` with `j ≤ t` avoids
`x_{t+1} :: p.take (min i p.length)` and either avoids a connected set in `A_t` linking
`p[min i p.length - 1]` to `y`, or some `x_{j'}` is adjacent to `x_{t+1}` and nonadjacent to
`p[min i p.length - 1]`. -/
private theorem exists_avoiding_x_of_nonadj_hub [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p q : List V} {i s : ℕ} (hp : IsAttachingPath G z A₀ x t p)
    (hc3 : HubHasNeighbours G z A₀ x t Y p)
    (hext : IsExtendedPath G z A₀ x t p q i s)
    {y : V} (hy : y ∈ Y) (hyx : ¬ G.Adj y (x (t + 1)))
    (hyp : ∀ w ∈ q.take i, ¬ G.Adj y w) :
    ∃ hJ : min i p.length - 1 < p.length, ∃ j ≤ t,
      (∀ w ∈ x (t + 1) :: p.take (min i p.length), ¬ G.Adj (x j) w) ∧
      ((∃ R : Set V, ConnectedSet G R ∧ R ⊆ wheelSystemA G z A₀ x t ∧
          (∃ r ∈ R, G.Adj (p[min i p.length - 1]'hJ) r) ∧ (∃ r ∈ R, G.Adj y r) ∧
          (∀ r ∈ R, ¬ G.Adj (x j) r)) ∨
        (∃ j' ≤ t, G.Adj (x j') (x (t + 1)) ∧
          ¬ G.Adj (x j') (p[min i p.length - 1]'hJ))) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨_, _, _, ht, hhub, _, _, _⟩ := id h
  obtain ⟨_, _, _, _, hi2, _, _, _, _⟩ := id hext
  have ⟨_, _, hpAboth, _⟩ := hp
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hpAboth v hv).1
  obtain ⟨hJ1p, W, hW, hW3, hWint, hRmem, hC, hyPl, hCne_y, hzC⟩ :=
    exists_hole_through_prefix_and_hub h hp hc3 hext hy hyx hyp
  obtain ⟨j, hj, hjbad, hjmore⟩ :=
    exists_avoiding_x_of_prefix_hole h hp hi2 hy hW hW3 hRmem hC hyPl hCne_y hzC
  have hzAt : z ∉ wheelSystemA G z A₀ x t :=
    z_notMem_wheelSystemA_of_le hws (i := t) (by omega)
  have hznot : z ∉ (x (t + 1) :: p.take (min i p.length)) := by
    intro hm
    rcases List.mem_cons.mp hm with he | hm
    · exact (hws.notMem_and_ne (t + 1) le_rfl).2 he.symm
    · exact hzAt (hpA _ (List.mem_of_mem_take hm))
  have hBAt : ∀ v ∈ interior W, v ∈ wheelSystemA G z A₀ x t := by
    intro v hv
    rcases hWint v hv with hv' | hv'
    · exact wheelSystemA_mono (by omega) hv'
    · exact hpA v (List.mem_of_mem_drop hv')
  have hWnd : W.Nodup := path_nodup hW.1
  have hW0 : W[0]'(by omega) = (p[min i p.length - 1]'hJ1p) :=
    getElem_zero_of_head? hW.2.1 (by omega)
  have hWlast : W[W.length - 1]'(by omega) = y := getElem_last_of_getLast? hW.2.2 (by omega)
  have hWadj01 : G.Adj (W[0]'(by omega)) (W[1]'(by omega)) :=
    path_adj_succ hW.1 (i := 0) (by omega)
  refine ⟨hJ1p, j, hj, fun w hw => hjbad w (List.mem_cons_of_mem _ hw)
    (fun he => hznot (he ▸ hw)), ?_⟩
  rcases hjmore with hfull | hlp
  · refine Or.inl ⟨{v : V | v ∈ interior W}, connectedSet_interior hW, hBAt, ?_, ?_, ?_⟩
    · refine ⟨W[1]'(by omega), ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq]
        rw [mem_interior_iff_of_pathFrom hW]
        refine ⟨List.getElem_mem _, ?_, ?_⟩
        · rw [← hW0]; exact fun he => by have := hWnd.getElem_inj_iff.mp he; omega
        · rw [← hWlast]; exact fun he => by have := hWnd.getElem_inj_iff.mp he; omega
      · rw [← hW0]; exact hWadj01
    · refine ⟨W[W.length - 2]'(by omega), ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq]
        rw [mem_interior_iff_of_pathFrom hW]
        refine ⟨List.getElem_mem _, ?_, ?_⟩
        · rw [← hW0]; exact fun he => by have := hWnd.getElem_inj_iff.mp he; omega
        · rw [← hWlast]; exact fun he => by have := hWnd.getElem_inj_iff.mp he; omega
      · have hh := path_adj_succ hW.1 (i := W.length - 2) (by omega)
        rw [getElem_congr_idx W (a := W.length - 2 + 1) (b := W.length - 1)
          (by omega) (by omega) (by omega), hWlast] at hh
        exact hh.symm
    · intro r hr
      refine hfull r ?_ (fun he => hzAt (he ▸ hBAt r hr))
        ((mem_interior_iff_of_pathFrom hW).mp hr).2.2
      refine List.mem_append_right _ ?_
      have hr' := (mem_interior_iff_of_pathFrom hW).mp hr
      obtain ⟨n, hn, hnw⟩ := List.getElem_of_mem hr'.1
      have hn0 : n ≠ 0 := by
        intro he
        exact hr'.2.1 (by rw [← hnw, getElem_congr_idx W hn (by omega) he, hW0])
      have hidx : n - 1 < (W.drop 1).length := by simp only [List.length_drop]; omega
      have hh := List.getElem_mem hidx
      rw [List.getElem_drop, getElem_congr_idx W (by omega) hn (by omega), hnw] at hh
      exact hh
  · exact Or.inr hlp

omit [DecidableEq V] [Fintype V] in
/-- The union of `(x (t + 1) :: q).take (i + 1)` and `R` catches the triangle `{y, z, x t}`. -/
private theorem catches_triangle_of_connectedSet [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p q : List V} {i s : ℕ} (hext : IsExtendedPath G z A₀ x t p q i s)
    {y : V} (hy : y ∈ Y) {m1 : ℕ} (hqJ1 : m1 < q.length) (hm1i : m1 < i)
    {R : Set V} (hRcon : ConnectedSet G R) (hRA : R ⊆ wheelSystemA G z A₀ x t)
    (hRpm : ∃ r ∈ R, G.Adj (q[m1]'hqJ1) r) (hRy : ∃ r ∈ R, G.Adj y r) :
    Catches G ({v : V | v ∈ (x (t + 1) :: q).take (i + 1)} ∪ R) ({y, z, x t} : Set V) ∧
    (∀ w ∈ ({v : V | v ∈ (x (t + 1) :: q).take (i + 1)} ∪ R),
      w = x (t + 1) ∨ w ∈ wheelSystemA G z A₀ x t) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨_, _, _, ht, hhub, _, _, _⟩ := id h
  obtain ⟨_, hqpath, hqAt, _, hi2, hiq, _, _, hcover⟩ := id hext
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  obtain ⟨r0, hr0R, hr0adj⟩ := hRpm
  obtain ⟨r1, hr1R, hr1adj⟩ := hRy
  have hzy : G.Adj z y := hhub.vertexComplete_center y hy
  have hzxt1 : G.Adj z (x (t + 1)) := hws.adj (t + 1) le_rfl
  have hzxt : G.Adj z (x t) := hws.adj t (by omega)
  have hxty : G.Adj (x t) y := hhub.vertexComplete_lt t (by omega) y hy
  have hTri : IsTriangle G ({y, z, x t} : Set V) := by
    refine ⟨Set.ncard_eq_three.mpr ⟨y, z, x t, hzy.ne', hxty.ne', hzxt.ne, rfl⟩, ?_⟩
    intro u hu v hv huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact hzy.symm
    · exact hxty.symm
    · exact hzy
    · exact absurd rfl huv
    · exact hzxt
    · exact hxty
    · exact hzxt.symm
    · exact absurd rfl huv
  set T : List V := (x (t + 1) :: q).take (i + 1)
  have hTsplit : T = x (t + 1) :: q.take i := List.take_succ_cons
  have hFAt : ∀ w ∈ ({v : V | v ∈ T} ∪ R), w = x (t + 1) ∨ w ∈ wheelSystemA G z A₀ x t := by
    rintro w (hw | hw)
    · rw [hTsplit] at hw
      rcases List.mem_cons.mp hw with he | hw
      · exact Or.inl he
      · exact Or.inr (hqAt w (List.mem_of_mem_take hw))
    · exact Or.inr (hRA hw)
  have hpmT : q[m1]'hqJ1 ∈ T := getElem_mem_take_cons hqJ1 (by omega)
  have hFcon : ConnectedSet G ({v : V | v ∈ T} ∪ R) :=
    connectedSet_union (connectedSet_setOf_mem_of_isPathList (isPathList_take hqpath (by omega)))
      hRcon (Or.inr ⟨q[m1]'hqJ1, hpmT, r0, hr0R, hr0adj⟩)
  have hFdisj : Disjoint ({v : V | v ∈ T} ∪ R) ({y, z, x t} : Set V) := by
    rw [Set.disjoint_left]
    intro w hwF hwT
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwT
    rcases hFAt w hwF with he | hwA
    · rcases hwT with rfl | rfl | rfl
      · exact hub_last_notMem hhub (he ▸ hy)
      · exact (hws.notMem_and_ne (t + 1) le_rfl).2 he.symm
      · have := hws.inj (t + 1) le_rfl t (by omega) he.symm; omega
    · rcases hwT with rfl | rfl | rfl
      · exact not_mem_wheelSystemA_of_mem_hub hhub.vertexComplete_lt (j := t) (by omega) hy hwA
      · exact z_notMem_wheelSystemA_of_le hws (i := t) (by omega) hwA
      · exact x_notMem_wheelSystemA hws (j := t) (by omega) hwA
  refine ⟨⟨hTri, hFcon, hFdisj, ?_⟩, hFAt⟩
  intro a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨r1, Or.inr hr1R, hr1adj⟩
  · exact ⟨x (t + 1), Or.inl (by rw [hTsplit]; exact List.mem_cons_self), hzxt1⟩
  · obtain ⟨w, hw, hadjw⟩ := hcover t le_rfl
    exact ⟨w, Or.inl hw, hadjw⟩

omit [DecidableEq V] [Fintype V] in
/-- A connected set `R ⊆ A_t` joining `q[m1]` to `y` while avoiding `x_t` combines with the prefix
of `x_{t+1} :: q` to catch the triangle `{y, z, x_t}` with a unique neighbour of `z`, giving a
contradiction. -/
private theorem false_of_connectedSet_avoiding_last_term [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p q : List V} {i s : ℕ} (hext : IsExtendedPath G z A₀ x t p q i s)
    {y : V} (hy : y ∈ Y) (hyx : ¬ G.Adj y (x (t + 1)))
    (hyp : ∀ w ∈ q.take i, ¬ G.Adj y w) (hs : s = t)
    (hxtxt1 : ¬ G.Adj (x t) (x (t + 1)))
    {m1 : ℕ} (hqJ1 : m1 < q.length) (hm1i : m1 < i)
    {R : Set V} (hRcon : ConnectedSet G R) (hRA : R ⊆ wheelSystemA G z A₀ x t)
    (hRpm : ∃ r ∈ R, G.Adj (q[m1]'hqJ1) r) (hRy : ∃ r ∈ R, G.Adj y r)
    (hRbad : ∀ r ∈ R, ¬ G.Adj (x t) r) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hGF, _, _, ht, hhub, _, _, _⟩ := id h
  obtain ⟨_, hqpath, hqAt, _, hi2, _, _, hsnone, _⟩ := id hext
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  set TT : Set V := ({y, z, x t} : Set V)
  set T : List V := (x (t + 1) :: q).take (i + 1)
  set F : Set V := {v : V | v ∈ T} ∪ R
  have hTsplit : T = x (t + 1) :: q.take i := List.take_succ_cons
  obtain ⟨hFcatch, hFAt⟩ :=
    catches_triangle_of_connectedSet h hext hy hqJ1 hm1i hRcon hRA hRpm hRy
  have hunique : ∀ w ∈ F, G.Adj z w → w = x (t + 1) := fun w hwF hadj =>
    (hFAt w hwF).elim id (fun hwA => absurd hadj (wheelSystemA_no_nbr hwA))
  have hcommon : ∀ w ∈ F, G.Adj (x (t + 1)) w → ¬ G.Adj (x t) w := by
    rintro w (hw | hw) hadj1 hadj2
    · rw [hTsplit] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact G.irrefl hadj1
      · obtain ⟨l, hl, hlw⟩ := List.mem_iff_getElem.mp hw
        have hlq : l < q.length := by simp only [List.length_take] at hl; omega
        have he : q[l]'hlq = w := by rw [← hlw, List.getElem_take]
        have hcons : G.Adj ((x (t + 1) :: q)[0]'(by simp only [List.length_cons]; omega))
            ((x (t + 1) :: q)[l + 1]'(by simp only [List.length_cons]; omega)) := he.symm ▸ hadj1
        have := (path_adj_iff hqpath (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega)).mp hcons
        exact hsnone _ (getElem_mem_take_cons hlq (by omega)) (by rw [hs, he]; exact hadj2)
    · exact hRbad w hw hadj2
  have honesub : ∀ (w c : V), (∀ a ∈ TT, G.Adj w a → a = c) →
      (G.neighborSet w ∩ TT).ncard ≤ 1 := by
    intro w c hsub
    calc (G.neighborSet w ∩ TT).ncard
        ≤ ({c} : Set V).ncard :=
          Set.ncard_le_ncard (fun _ ⟨h1, h2⟩ => hsub _ h2 h1) (Set.toFinite _)
      _ = 1 := Set.ncard_singleton _
  have hone : ∀ w ∈ F, (G.neighborSet w ∩ TT).ncard ≤ 1 := by
    rintro w (hw | hw)
    · rw [hTsplit] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · refine honesub _ z (fun a ha hadj => ?_)
        simp only [TT, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
        rcases ha with rfl | rfl | rfl
        · exact absurd hadj.symm hyx
        · rfl
        · exact absurd hadj.symm hxtxt1
      · refine honesub _ (x t) (fun a ha hadj => ?_)
        simp only [TT, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
        rcases ha with rfl | rfl | rfl
        · exact absurd hadj.symm (hyp w hw)
        · exact absurd hadj.symm (wheelSystemA_no_nbr (hqAt w (List.mem_of_mem_take hw)))
        · rfl
    · refine honesub _ y (fun a ha hadj => ?_)
      simp only [TT, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl
      · rfl
      · exact absurd hadj.symm (wheelSystemA_no_nbr (hRA hw))
      · exact absurd hadj.symm (hRbad w hw)
  exact false_of_catches_unique_neighbour hGF (F := F) (T := TT) (u := z) (v := x t)
    (z := x (t + 1)) hFcatch
    (by simp only [TT, Set.mem_insert_iff, true_or, or_true])
    (by simp only [TT, Set.mem_insert_iff, Set.mem_singleton_iff, or_true])
    (hws.adj t (by omega)).ne hunique hcommon hone

omit [DecidableEq V] [Fintype V] in
/-- A hub vertex `y` nonadjacent to `x_{t+1}` and `q.take i` yields a contradiction when
`p.length < i`. -/
private theorem false_of_nonadj_hub_of_lt [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p q : List V} {i s : ℕ} (hp : IsAttachingPath G z A₀ x t p)
    (hc3 : HubHasNeighbours G z A₀ x t Y p)
    (hext : IsExtendedPath G z A₀ x t p q i s)
    {y : V} (hy : y ∈ Y) (hyx : ¬ G.Adj y (x (t + 1)))
    (hyp : ∀ w ∈ q.take i, ¬ G.Adj y w) (hbig : p.length < i) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨_, _, hframe, ht, hhub, _, _, _⟩ := id h
  obtain ⟨hpref, _, _, _, hi2, _, hst, hsnone, _⟩ := id hext
  have ⟨_, hpne, hpAboth, hpatt⟩ := hp
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have hpm0 : 0 < p.length := List.length_pos_of_ne_nil hpne
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hpAboth v hv).1
  have hJm : min i p.length = p.length := by omega
  obtain ⟨hJ1p, j, hj, hjbad, hjmore⟩ :=
    exists_avoiding_x_of_nonadj_hub h hp hc3 hext hy hyx hyp
  set m1 : ℕ := min i p.length - 1 with hm1def
  set pm : V := p[m1]'hJ1p with hpmdef
  have hm1e : m1 = p.length - 1 := by omega
  have hpmA : pm ∈ wheelSystemA G z A₀ x t := hpA _ (List.getElem_mem hJ1p)
  have hpmc : VertexComplete G pm (wheelSystemX x (t - 1)) := by
    refine vertexComplete_of_nbr_of_notMem hframe hws (i := t - 1) (by omega)
      (wheelSystemA_no_nbr hpmA) (hpAboth _ (List.getElem_mem hJ1p)).2 ?_
    exact (hpatt m1 hJ1p).mpr (by omega)
  have hqJ1 : m1 < q.length := by have := hpref.length_le; omega
  have hpmq : q[m1]'hqJ1 = pm := (hpref.getElem hJ1p).symm
  have hjbadp : ∀ w ∈ p, ¬ G.Adj (x j) w := by
    intro w hw
    refine hjbad w (List.mem_cons_of_mem _ ?_)
    rw [hJm, List.take_length]; exact hw
  have hspm : ¬ G.Adj (x s) pm := by
    have hmem := getElem_mem_take_cons (u := x (t + 1)) hqJ1 (by omega : m1 + 1 < i)
    rw [hpmq] at hmem
    exact hsnone _ hmem
  have hs : s = t := by
    by_contra hne
    exact hspm (hpmc (x s) ⟨s, by omega, rfl⟩).symm
  have hxtxt1 : ¬ G.Adj (x t) (x (t + 1)) := by
    rw [hs] at hsnone
    refine hsnone _ ?_
    obtain ⟨i', hi'⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [hi', List.take_succ_cons]
    exact List.mem_cons_self
  have hjt : j = t := by
    by_contra hne
    exact hjbadp pm (List.getElem_mem hJ1p) (hpmc (x j) ⟨j, by omega, rfl⟩).symm
  obtain ⟨R, hRcon, hRA, hRpm, hRy, hRbad⟩ :
      ∃ R : Set V, ConnectedSet G R ∧ R ⊆ wheelSystemA G z A₀ x t ∧
        (∃ r ∈ R, G.Adj pm r) ∧ (∃ r ∈ R, G.Adj y r) ∧ (∀ r ∈ R, ¬ G.Adj (x t) r) := by
    rcases hjmore with ⟨R, h1, h2, h3, h4, h5⟩ | ⟨j', hj', hadj', hnadj'⟩
    · exact ⟨R, h1, h2, h3, h4, by rwa [hjt] at h5⟩
    · exfalso
      have hj't : j' = t := by
        by_contra hne
        exact hnadj' (hpmc (x j') ⟨j', by omega, rfl⟩).symm
      rw [hj't] at hadj'
      exact hxtxt1 hadj'
  exact false_of_connectedSet_avoiding_last_term h hext hy hyx hyp hs hxtxt1 hqJ1 (by omega)
    hRcon hRA (by rwa [hpmq]) hRy hRbad

omit [DecidableEq V] [Fintype V] in
/-- No hub vertex `y ∈ Y` can be nonadjacent to `x_{t+1}` and all vertices of `q.take i`. -/
private theorem false_of_nonadj_hub [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p q : List V} {i s : ℕ} (hp : IsAttachingPath G z A₀ x t p)
    (hc3 : HubHasNeighbours G z A₀ x t Y p)
    (hext : IsExtendedPath G z A₀ x t p q i s)
    {y : V} (hy : y ∈ Y) (hyx : ¬ G.Adj y (x (t + 1)))
    (hyp : ∀ w ∈ q.take i, ¬ G.Adj y w) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hpref, _, _, _, _, _, _, _, hcover⟩ := id hext
  rcases Nat.lt_or_ge p.length i with hbig | hsmall
  · exact false_of_nonadj_hub_of_lt h hp hc3 hext hy hyx hyp hbig
  · obtain ⟨_, j, hj, hjbad, -⟩ := exists_avoiding_x_of_nonadj_hub h hp hc3 hext hy hyx hyp
    obtain ⟨w, hw, hadjw⟩ := hcover j hj
    have hsplit : (x (t + 1) :: q).take (i + 1) = x (t + 1) :: q.take i := List.take_succ_cons
    rw [hsplit] at hw
    refine hjbad w ?_ hadjw
    rcases List.mem_cons.mp hw with he | hw
    · rw [he]; exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ ?_
      obtain ⟨l, hl, hlw⟩ := List.mem_iff_getElem.mp hw
      have hli : l < i := by simp only [List.length_take] at hl; omega
      have hlp : l < p.length := by omega
      have hlq : l < q.length := by simp only [List.length_take] at hl; omega
      have hwq : q[l]'hlq = w := by rw [← hlw, List.getElem_take]
      have hwp : (p[l]'hlp) = w := by rw [← hwq]; exact hpref.getElem hlp
      rw [← hwp]
      have hlt : l < (p.take (min i p.length)).length := by simp only [List.length_take]; omega
      have hh := List.getElem_mem hlt
      rwa [List.getElem_take] at hh

omit [DecidableEq V] [Fintype V] in
/-- A leap across `z-x_s` on the extended-path hole must be oriented from `z` to `x_s`, yielding a
leap for the unrotated list after deleting `{x_s, z}`. -/
private theorem isLeapForPath_of_extended_hole {G : SimpleGraph V} {z xs : V}
    {Mid : List V} (hMidlen : 4 ≤ Mid.length)
    (hC : IsHoleList G (z :: (Mid ++ [xs]))) {a b : V}
    (hleap : IsLeapForHole G (z :: (Mid ++ [xs])) z xs a b ∨
      IsLeapForHole G (z :: (Mid ++ [xs])) xs z a b) :
    IsLeapForPath (G.deleteEdges {s(xs, z)}) (z :: (Mid ++ [xs])) a b := by
  have hnd : (z :: (Mid ++ [xs])).Nodup := hC.2.1
  have hClen : (z :: (Mid ++ [xs])).length = Mid.length + 2 := by
    simp only [List.length_cons, List.length_append, List.length_nil]
  have hxsidx : (z :: (Mid ++ [xs]))[Mid.length + 1]'(by omega) = xs := by
    simp only [List.getElem_cons_succ]
    rw [List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_singleton]
  rcases hleap with hl | hl
  · exfalso
    obtain ⟨-, k, hhd, hlst, -⟩ := hl
    have hrot := rotate_eq_rotate_of_head hnd (j := Mid.length + 1) (by omega) hhd hxsidx
    rw [hrot] at hlst
    have hlen' : ((z :: (Mid ++ [xs])).rotate (Mid.length + 1)).length = Mid.length + 2 := by
      rw [List.length_rotate]; omega
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlst
    have hg : ((z :: (Mid ++ [xs])).rotate (Mid.length + 1))[
        ((z :: (Mid ++ [xs])).rotate (Mid.length + 1)).length - 1]'(by omega) = z :=
      Option.some.inj hlst
    rw [List.getElem_rotate] at hg
    have hidx : (((z :: (Mid ++ [xs])).rotate (Mid.length + 1)).length - 1 + (Mid.length + 1)) %
        (z :: (Mid ++ [xs])).length = Mid.length := by
      rw [hlen', hClen]
      have : Mid.length + 2 - 1 + (Mid.length + 1) = Mid.length + (Mid.length + 2) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [getElem_congr_idx _ _ (by omega) hidx] at hg
    have hz0 : (z :: (Mid ++ [xs]))[0]'(by omega) = z := rfl
    have := hnd.getElem_inj_iff.mp (hg.trans hz0.symm)
    omega
  · obtain ⟨-, k, hhd, -, hlp⟩ := hl
    have hrot := rotate_eq_rotate_of_head hnd (j := 0) (by omega) hhd rfl
    rw [hrot, List.rotate_zero] at hlp
    exact hlp

omit [DecidableEq V] [Fintype V] in
/-- A leap for the unrotated extended-path hole turns `a :: Mid ++ [b]` into an induced path
between nonadjacent vertices `a` and `b`. -/
private theorem isPathFrom_of_leap_extended_hole {G : SimpleGraph V} {z xs u v a b : V}
    {Mid : List V} (hpre : IsPathFrom G Mid u v) (hMid4 : 4 ≤ Mid.length)
    (hgood : IsLeapForPath (G.deleteEdges {s(xs, z)}) (z :: (Mid ++ [xs])) a b)
    (haC : a ∉ z :: (Mid ++ [xs])) (hbC : b ∉ z :: (Mid ++ [xs])) :
    IsPathFrom G (a :: (Mid ++ [b])) a b ∧ ¬ G.Adj a b := by
  obtain ⟨-, -, hab, hnab0, hAdjA, hAdjB⟩ := hgood
  have haz : a ≠ z := fun he => haC (he ▸ List.mem_cons_self)
  have hbz : b ≠ z := fun he => hbC (he ▸ List.mem_cons_self)
  have has : a ≠ xs := fun he =>
    haC (he ▸ List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hbs : b ≠ xs := fun he =>
    hbC (he ▸ List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have haMid : a ∉ Mid := fun hm => haC (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
  have hbMid : b ∉ Mid := fun hm => hbC (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
  have hClen : (z :: (Mid ++ [xs])).length = Mid.length + 2 := by
    simp only [List.length_cons, List.length_append, List.length_nil]
  have hCidx : ∀ (m : ℕ) (hm : m < Mid.length) (h2 : m + 1 < (z :: (Mid ++ [xs])).length),
      (z :: (Mid ++ [xs]))[m + 1]'h2 = Mid[m]'hm := fun m hm _ => by
    simp only [List.getElem_cons_succ]; exact List.getElem_append_left hm
  have hnab : ¬ G.Adj a b := fun hq => hnab0 ((deleteEdges_adj_iff_of_ne has haz).mpr hq)
  have hM0 : Mid[0]'(by omega) = u := getElem_zero_of_head? hpre.2.1 (by omega)
  have hMl : Mid[Mid.length - 1]'(by omega) = v := getElem_last_of_getLast? hpre.2.2 (by omega)
  have hAM : G.Adj a u := by
    have hq0 := (hAdjA 1 (by omega)).mpr (Or.inr (Or.inl rfl))
    rw [hCidx 0 (by omega) (by omega), hM0] at hq0
    exact (deleteEdges_adj_iff_of_ne has haz).mp hq0
  have hAother : ∀ w ∈ Mid, w ≠ u → ¬ G.Adj a w := by
    intro w hw hwne hcon
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hw
    have hq0 := (hAdjA (m + 1) (by omega)).mp
      (by rw [hCidx m hm (by omega)]; exact (deleteEdges_adj_iff_of_ne has haz).mpr hcon)
    have hm0 : m = 0 := by omega
    subst hm0; exact hwne hM0
  have hBM : G.Adj b v := by
    have hq0 := (hAdjB Mid.length (by omega)).mpr (Or.inr (Or.inl (by omega)))
    rw [getElem_congr_idx (z :: (Mid ++ [xs])) (by omega) (by omega)
        (by omega : Mid.length = (Mid.length - 1) + 1),
      hCidx (Mid.length - 1) (by omega) (by omega), hMl] at hq0
    exact (deleteEdges_adj_iff_of_ne hbs hbz).mp hq0
  have hBother : ∀ w ∈ Mid, w ≠ v → ¬ G.Adj b w := by
    intro w hw hwne hcon
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hw
    have hq0 := (hAdjB (m + 1) (by omega)).mp
      (by rw [hCidx m hm (by omega)]; exact (deleteEdges_adj_iff_of_ne hbs hbz).mpr hcon)
    have hml : m = Mid.length - 1 := by omega
    subst hml; exact hwne hMl
  exact ⟨isPathFrom_cons_concat hpre hAM hBM hnab hab haMid hbMid hAother hBother, hnab⟩

omit [DecidableEq V] [Fintype V] in
/-- A leap in `Y` across the edge `z-x_s` of the extended-path hole produces an odd path between
two nonadjacent `X_t`-complete vertices with no internal `X_t`-complete vertex, a contradiction. -/
private theorem false_of_leap_on_extended_hole [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p q : List V} {i s : ℕ} (hext : IsExtendedPath G z A₀ x t p q i s) (hiodd : Odd i)
    {hi : i - 1 < q.length}
    (hpre : IsPathFrom G ((x (t + 1) :: q).take (i + 1)) (x (t + 1)) (q[i - 1]'hi))
    (hC : IsHoleList G (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])))
    (hCY : ∀ w ∈ (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])), w ∉ Y)
    {a b : V} (haY : a ∈ Y) (hbY : b ∈ Y)
    (hleap : IsLeapForHole G (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])) z (x s) a b ∨
      IsLeapForHole G (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])) (x s) z a b) :
    False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨_, _, hqAt, _, hi2, hiq, _, _, _⟩ := id hext
  obtain ⟨hG, _, _, ht, hhub, _, _, _⟩ := id h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have hi3 : 3 ≤ i := by obtain ⟨d, hd⟩ := hiodd; omega
  have hMideq : (x (t + 1) :: q).take (i + 1) = x (t + 1) :: q.take i := List.take_succ_cons
  have hMidlen : ((x (t + 1) :: q).take (i + 1)).length = i + 1 := by
    simp only [List.length_take, List.length_cons]; omega
  have hgood := isLeapForPath_of_extended_hole (by omega) hC hleap
  obtain ⟨hL, hnab⟩ := isPathFrom_of_leap_extended_hole hpre (by omega) hgood
    (fun hm => hCY a hm haY) (fun hm => hCY b hm hbY)
  have hLlen : pathLength (a :: (((x (t + 1) :: q).take (i + 1)) ++ [b])) = i + 2 := by
    rw [pathLength_cons_append_singleton, hMidlen]
  have hXcomp : ∀ w : V, w ∈ Y → VertexComplete G w (wheelSystemX x t) :=
    fun w hwY _ ⟨j, hj, he⟩ => he ▸ (hhub.vertexComplete_lt j (by omega) w hwY).symm
  have hLcomplete : ∀ w ∈ (a :: (((x (t + 1) :: q).take (i + 1)) ++ [b])),
      VertexComplete G w (wheelSystemX x t) → w = a ∨ w = b := by
    intro w hw hwc
    rcases List.mem_cons.mp hw with he | hw
    · exact Or.inl he
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp (by rwa [hMideq] at hw) with he | hw'
      · exfalso
        have hh := hws.not_vertexComplete (t + 1) (by omega) le_rfl
        simp only [Nat.add_sub_cancel] at hh
        exact hh (he ▸ hwc)
      · exact absurd hwc (wheelSystemA_no_complete (hqAt w (List.mem_of_mem_take hw')))
    · exact Or.inr (List.mem_singleton.mp hw)
  have hXP : wheelSystemX x t ⊆
      {v : V | v ∈ (a :: (((x (t + 1) :: q).take (i + 1)) ++ [b]))}ᶜ := by
    rintro u ⟨j, hj, rfl⟩ hmem
    simp only [Set.mem_ofPred_eq] at hmem
    rcases List.mem_cons.mp hmem with he | hmem
    · exact G.irrefl (he ▸ hhub.vertexComplete_lt j (by omega) a haY)
    rcases List.mem_append.mp hmem with hmem | hmem
    · rcases List.mem_cons.mp (by rwa [hMideq] at hmem) with he | hmem'
      · have := hws.inj j (by omega) (t + 1) le_rfl he; omega
      · exact x_notMem_wheelSystemA hws (j := j) (by omega)
          (hqAt _ (List.mem_of_mem_take hmem'))
    · exact G.irrefl ((List.mem_singleton.mp hmem) ▸ hhub.vertexComplete_lt j (by omega) b hbY)
  have h136 := complete_edge_or_short_of_odd_path G hG.inF6.inF5
    (a :: (((x (t + 1) :: q).take (i + 1)) ++ [b])) a b hL
    (by rw [hLlen]; obtain ⟨d, hd⟩ := hiodd; exact ⟨d + 1, by omega⟩)
    (wheelSystemX x t) hXP (anticonnected_wheelSystemX hws t (by omega))
    (hXcomp a haY) (hXcomp b hbY)
  rcases h136 with ⟨u, hu, v, hv, hedge⟩ | ⟨h3, -⟩
  · rcases hLcomplete u hu hedge.2.1 with rfl | rfl <;>
      rcases hLcomplete v hv hedge.2.2 with he | he
    · exact G.irrefl (he ▸ hedge.1)
    · exact hnab (he ▸ hedge.1)
    · exact hnab (he ▸ hedge.1).symm
    · exact G.irrefl (he ▸ hedge.1)
  · rw [hLlen] at h3; omega

omit [DecidableEq V] [Fintype V] in
/-- For an extended path with odd index `i`, the vertex `q[i - 1]` is `Y`-complete. -/
private theorem exists_vertexComplete_hub_of_isExtendedPath [Finite V] {G : SimpleGraph V}
    {Y : Set V} {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ}
    (h : LastTermHypothesis G Y z A₀ x t) {p q : List V} {i s : ℕ}
    (hp : IsAttachingPath G z A₀ x t p) (hc3 : HubHasNeighbours G z A₀ x t Y p)
    (hext : IsExtendedPath G z A₀ x t p q i s) (hiodd : Odd i) :
    ∃ hi : i - 1 < q.length, VertexComplete G q[i - 1] Y := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨_, _, hqAt, _, hi2, hiq, hst, hsnone, _⟩ := id hext
  obtain ⟨hG, _, _, ht, hhub, _, _, _⟩ := id h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have hBerge : IsBerge G := hG.isBerge
  have hi3 : 3 ≤ i := by obtain ⟨d, hd⟩ := hiodd; omega
  obtain ⟨hi, hpre, hpath, hzNot, hzI, hlen⟩ := extended_path_to_x_s h hext
  refine ⟨hi, ?_⟩
  by_contra hnc
  have hwhole : i < (x (t + 1) :: q).length := by simp only [List.length_cons]; omega
  have helem : (x (t + 1) :: q)[i] = q[i - 1]'hi := by
    cases i with
    | zero => omega
    | succ i => rfl
  have hplen : pathLength (((x (t + 1) :: q).take (i + 1)) ++ [x s]) = i + 1 := by
    rw [pathLength.eq_1, hlen]; omega
  have hC : IsHoleList G (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])) :=
    isHoleList_of_path_add_vertex hpath (by rw [hplen]; omega)
      (hws.adj (t + 1) le_rfl) (hws.adj s (by omega)) hzNot hzI
  have hClen : (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])).length = i + 3 := by
    simp only [List.length_cons, hlen]
  have hzY : VertexComplete G z Y := hhub.vertexComplete_center
  have hxsY : VertexComplete G (x s) Y := hhub.vertexComplete_lt s (by omega)
  have hzxs : G.Adj z (x s) := hws.adj s (by omega)
  have htakeS : ∀ w ∈ (x (t + 1) :: q).take (i + 1),
      w ∈ (x (t + 1) :: q).take i ∨ w = q[i - 1]'hi := by
    intro w hw
    rw [List.take_succ_eq_append_getElem hwhole, List.mem_append] at hw
    rcases hw with hw | hw
    · exact Or.inl hw
    · exact Or.inr (by simpa only [List.mem_singleton, helem] using hw)
  have hCY : ∀ w ∈ (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])), w ∉ Y := by
    intro w hw hwY
    rcases List.mem_cons.mp hw with he | hw
    · exact G.irrefl (he ▸ hzY w hwY)
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp (List.take_subset _ _ hw) with he | hw'
      · exact hub_last_notMem hhub (he ▸ hwY)
      · exact not_mem_wheelSystemA_of_mem_hub hhub.vertexComplete_lt (j := t) (by omega)
          hwY (hqAt w hw')
    · exact G.irrefl ((List.mem_singleton.mp hw) ▸ hxsY w hwY)
  have hnbr : ∀ w ∈ (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])),
      (G.Adj w z ∨ G.Adj w (x s)) → VertexComplete G w Y → w = z ∨ w = x s := by
    intro w hw hadjw hcw
    rcases List.mem_cons.mp hw with he | hw
    · exact Or.inl he
    rcases List.mem_append.mp hw with hw | hw
    · rcases htakeS w hw with hw' | he
      · rcases List.mem_cons.mp (List.take_subset _ _ hw') with he | hw''
        · exact absurd (he ▸ hcw) hhub.not_vertexComplete_last
        · rcases hadjw with hadjw | hadjw
          · exact absurd hadjw.symm (wheelSystemA_no_nbr (hqAt w hw''))
          · exact absurd hadjw.symm (hsnone w hw')
      · exact absurd (he ▸ hcw) hnc
    · exact Or.inr (List.mem_singleton.mp hw)
  have hxsMem : x s ∈ z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s]) :=
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))
  have honly := only_two_complete hBerge hG.not_isOddWheel hC
    (by rw [hClen]; omega) hhub.nonempty hhub.anticonnected hCY List.mem_cons_self
    hxsMem hzxs hzY hxsY hnbr
  have h210 := hat_or_leap_of_complete_edge G hBerge Y hhub.anticonnected
    (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])) hC hCY
    (by simp only [holeLength, hClen]; omega) z (x s) List.mem_cons_self hxsMem hzxs hzY hxsY honly
  rcases h210 with ⟨w0, hw0Y, hhat⟩ | ⟨a, haY, b, hbY, hleap⟩
  · -- Hat case: `w0 ∈ Y` has no neighbour in `{x_{t+1}} ∪ q.take i`.
    obtain ⟨_, _, _, _, _, _, hnoC⟩ := hhat
    have hxt1mem : x (t + 1) ∈ (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])) := by
      refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
      rw [List.take_succ_cons]; exact List.mem_cons_self
    have hxt1nez : x (t + 1) ≠ z := (hws.notMem_and_ne (t + 1) le_rfl).2
    have hxt1nes : x (t + 1) ≠ x s := fun he => by
      have := hws.inj (t + 1) le_rfl s (by omega) he; omega
    refine false_of_nonadj_hub h hp hc3 hext hw0Y
      (hnoC (x (t + 1)) hxt1mem hxt1nez hxt1nes) ?_
    intro w hw hadj
    have hwmem : w ∈ (z :: (((x (t + 1) :: q).take (i + 1)) ++ [x s])) := by
      refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
      rw [List.take_succ_cons]
      exact List.mem_cons_of_mem _ hw
    have hwq : w ∈ q := List.mem_of_mem_take hw
    refine hnoC w hwmem ?_ ?_ hadj
    · intro he
      exact z_notMem_wheelSystemA_of_le hws (i := t) (by omega) (he ▸ hqAt w hwq)
    · intro he
      exact x_notMem_wheelSystemA hws (j := s) (by omega) (he ▸ hqAt w hwq)
  · -- Leap case: nonadjacent `a, b ∈ Y` give an odd path ending at `X_t`-complete vertices.
    exact false_of_leap_on_extended_hole h hext hiodd hpre hC hCY haY hbY hleap

omit [DecidableEq V] [Fintype V] in
/-- Assume the hypotheses of the last-term theorem: `G` is in `F₇` with no pseudowheel with hub `Y`,
`x₀, …, x_{t+1}` is a wheel system with hub `Y` and `t ≥ 2`, `x_{t+1}` has no neighbour in
`A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any such member
has a neighbour in `A_t`. Let `x_{t+1}-p₁-⋯-p_m` be an attaching path. Suppose every member of `Y`
has a neighbour in `A_{t−1} ∪ {x_{t+1}, p₁, …, p_m}`. Let `x_{t+1}-p₁-⋯-p_n` be an extended path
with indices `i` and `s`. Then `i` is odd and `pᵢ` is `Y`-complete. -/
theorem odd_index_and_complete_of_isExtendedPath [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p q : List V} {i s : ℕ}
    (hp : IsAttachingPath G z A₀ x t p)
    (hc3 : HubHasNeighbours G z A₀ x t Y p) (hext : IsExtendedPath G z A₀ x t p q i s) :
    Odd i ∧ ∃ hi : i - 1 < q.length, VertexComplete G q[i - 1] Y := by
  classical
  have := Fintype.ofFinite V
  have hi := extended_index_odd h hext
  exact ⟨hi, exists_vertexComplete_hub_of_isExtendedPath h hp hc3 hext hi⟩

end PaperLib.PerfectGraph
end
