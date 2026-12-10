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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.TriangleReflection
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.AntipathFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.HatOrLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondTheorem
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The attaching path

This file sets up the proof of the last-term theorem. Since `x_{t+1}` has a neighbour in `A_t` and
none in `A_{t−1}`, there is a path `x_{t+1}-p₁-⋯-p_m` with `p₁, …, p_m ∈ A_t \ A_{t−1}` where only
`p_m` has a neighbour in `A_{t−1}`. It is chosen, if possible, so that every member of `Y` has a
neighbour in `A_{t−1} ∪ {x_{t+1}, p₁, …, p_m}`. The file also proves that there is no odd leap path
and that some term misses both `x_{t+1}` and `p₁`, unless a wheel already exists.

## Main definitions

* `LastTermHypothesis`: the hypotheses
* `HasWheelWithHub`: the conclusion
* `IsAttachingPath`: attaching paths
* `HubHasNeighbours`: the hub sees the path
* `NoOddLeapPath`: no odd leap path
* `HasCommonNonneighbour`: a term missing `x_{t+1}` and `p₁`
* `IsExtendedPath`: the extended path

## Main results

* `exists_isAttachingPath`: the path exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The hypotheses of the last-term theorem: `G` is in `F₇` and has no pseudowheel with hub `Y`,
`(z, A₀)` is a frame, `t ≥ 2`, and `x₀, …, x_{t+1}` is a wheel system with hub `Y`. Also `x_{t+1}`
has no neighbour in `A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`,
and any such member has a neighbour in `A_t`. -/
@[expose]
def LastTermHypothesis (G : SimpleGraph V) (Y : Set V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ) :
    Prop :=
  InF7 G ∧
  (¬ ∃ (X : Set V) (P : List V), IsPseudowheel G X Y P) ∧
  IsFrame G z A₀ ∧
  2 ≤ t ∧
  IsHubForWheelSystem G z A₀ x (t + 1) Y ∧
  VertexAnticomplete G (x (t + 1)) (wheelSystemA G z A₀ x (t - 1)) ∧
  Set.Subsingleton
    {y ∈ Y | VertexAnticomplete G y
      (wheelSystemA G z A₀ x (t - 1) ∪ {x (t + 1)})} ∧
  (∀ y ∈ Y,
    VertexAnticomplete G y (wheelSystemA G z A₀ x (t - 1) ∪ {x (t + 1)}) →
      ∃ a ∈ wheelSystemA G z A₀ x t, G.Adj y a)

/-- There is a wheel with hub `Y`. -/
@[expose] def HasWheelWithHub (G : SimpleGraph V) (Y : Set V) : Prop := ∃ C : List V, IsWheel G C Y

/-- The path `x_{t+1}-p₁-⋯-p_m` is an attaching path: it is a path with `m ≥ 1`, each `pⱼ` lies in
`A_t \ A_{t−1}`, and `p_m` is the only `pⱼ` with a neighbour in `A_{t−1}`. -/
@[expose] def IsAttachingPath (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ) (p :
    List V) :
    Prop :=
  IsPathList G (x (t + 1) :: p) ∧ p ≠ [] ∧
  (∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t ∧ v ∉ wheelSystemA G z A₀ x (t - 1)) ∧
  (∀ (k : ℕ) (hk : k < p.length),
    (∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj (p[k]'hk) a) ↔ k + 1 = p.length)

/-- Every member of `Y` has a neighbour in `A_{t−1} ∪ {x_{t+1}, p₁, …, p_m}`. -/
@[expose] def HubHasNeighbours (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ) (Y :
    Set V)
    (p : List V) : Prop :=
  ∀ y ∈ Y, ∃ a : V,
    (a ∈ wheelSystemA G z A₀ x (t - 1) ∨ a = x (t + 1) ∨ a ∈ p) ∧ G.Adj y a

/-- There are no terms `xᵢ, xⱼ` with `i, j ≤ t` joined by an odd path `xᵢ-x_{t+1}-P-xⱼ` of length at
least five whose other vertices lie in `A_t`. -/
@[expose] def NoOddLeapPath (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ) : Prop :=
  ¬ ∃ (i j : ℕ) (P : List V), i ≤ t ∧ j ≤ t ∧
      IsPathFrom G (x i :: x (t + 1) :: P) (x i) (x j) ∧
      Odd (pathLength (x i :: x (t + 1) :: P)) ∧
      5 ≤ pathLength (x i :: x (t + 1) :: P) ∧
      (∀ v ∈ P, v ≠ x j → v ∈ wheelSystemA G z A₀ x t)

/-- Some `x_s` with `s ≤ t` is adjacent to neither `x_{t+1}` nor `p₁`. -/
@[expose] def HasCommonNonneighbour (G : SimpleGraph V) (x : ℕ → V) (t : ℕ) (p : List V) : Prop :=
  ∃ s ≤ t, ¬ G.Adj (x s) (x (t + 1)) ∧ ∃ p₁ : V, p.head? = some p₁ ∧ ¬ G.Adj (x s) p₁

/-- The path `x_{t+1}-p₁-⋯-p_n` extends `x_{t+1}-p₁-⋯-p_m` inside `A_t`, and every `x_j` with `j ≤
t` has a neighbour on it. Also `2 ≤ i ≤ n`, the term `x_s` with `s ≤ t` has no neighbour among
`x_{t+1}, p₁, …, p_{i−1}`, and every `x_j` with `j ≤ t` has a neighbour among `x_{t+1}, p₁, …, p_i`.
-/
@[expose] def IsExtendedPath (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ)
    (p q : List V) (i s : ℕ) : Prop :=
  p <+: q ∧
  IsPathList G (x (t + 1) :: q) ∧
  (∀ v ∈ q, v ∈ wheelSystemA G z A₀ x t) ∧
  (∀ j ≤ t, ∃ w ∈ x (t + 1) :: q, G.Adj (x j) w) ∧
  2 ≤ i ∧ i ≤ q.length ∧ s ≤ t ∧
  (∀ w ∈ (x (t + 1) :: q).take i, ¬ G.Adj (x s) w) ∧
  (∀ j ≤ t, ∃ w ∈ (x (t + 1) :: q).take (i + 1), G.Adj (x j) w)

/-- Auxiliary: the family of *candidate* paths minimised over in `exists_goodPath_aux`.  A
candidate is an induced path `x_{t+1}-p₁-⋯-p_k` with all of `p₁,…,p_k` in `A_t`, whose last
vertex either lies in `A_{t−1}` or has a neighbour there. -/
private def Cand (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ) (p : List V) :
    Prop :=
  IsPathList G (x (t + 1) :: p) ∧ p ≠ [] ∧
  (∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t) ∧
  (∃ a ∈ wheelSystemA G z A₀ x (t - 1), ∃ v : V,
    p.getLast? = some v ∧ (v = a ∨ G.Adj v a))

omit [DecidableEq V] [Fintype V] in
/-- There exists a candidate path from `x (t + 1)` through `A_t` ending in or adjacent to
`A_{t - 1}`. -/
private theorem exists_cand_of_lastTermHypothesis [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) :
    ∃ r : List V, Cand G z A₀ x t r := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, hframe, ht, hhub, -, -, -⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  have hcond2 := hws.exists_connectedSet
  have hcond4 := hws.adj
  obtain ⟨B, hB0, hBcon, -, hBz, hBX⟩ := hcond2 t ht (by omega)
  have hA₀A1 : A₀ ⊆ wheelSystemA G z A₀ x (t - 1) := fun v hv =>
    mem_wheelSystemA_of_witness hB0 hBcon hBz hBX (hB0 hv)
  obtain ⟨c, hcA₀⟩ := hframe.1
  have hcA1 : c ∈ wheelSystemA G z A₀ x (t - 1) := hA₀A1 hcA₀
  have hcAt : c ∈ wheelSystemA G z A₀ x t := wheelSystemA_mono (by omega) hcA1
  obtain ⟨B', hB'0, hB'con, ⟨b, hbB', hxb⟩, hB'z, hB'X⟩ := hcond2 (t + 1) (by omega) le_rfl
  simp only [Nat.add_sub_cancel] at hB'X
  have hbAt : b ∈ wheelSystemA G z A₀ x t :=
    mem_wheelSystemA_of_witness hB'0 hB'con hB'z hB'X hbB'
  have hxnotAt : x (t + 1) ∉ wheelSystemA G z A₀ x t := fun hm =>
    wheelSystemA_no_nbr hm (hcond4 (t + 1) le_rfl)
  have hAtcon : ConnectedSet G (wheelSystemA G z A₀ x t) :=
    connectedSet_wheelSystemA hframe.1
  have hScon : ConnectedSet G (wheelSystemA G z A₀ x t ∪ {x (t + 1)}) :=
    connectedSet_union_singleton hAtcon ⟨b, hbAt, hxb⟩
  obtain ⟨q, hq, hqS⟩ := exists_isPathFrom_of_connected hScon
    (Set.mem_union_right _ rfl) (Set.mem_union_left _ hcAt)
  obtain ⟨r, hr⟩ : ∃ r : List V, q = x (t + 1) :: r := by
    rcases q with _ | ⟨w, l⟩
    · exact absurd hq.2.1 (by simp only [List.head?_nil, reduceCtorEq, not_false_eq_true])
    · exact ⟨l, by rw [Option.some.inj hq.2.1]⟩
  subst hr
  have hrne : r ≠ [] := by
    rintro rfl
    have heq : x (t + 1) = c := by
      simpa only [List.getLast?_singleton, Option.some.injEq] using hq.2.2
    exact hxnotAt (heq ▸ hcAt)
  have hrlast : r.getLast? = some c := by
    have hgl := hq.2.2
    rwa [List.getLast?_cons_of_ne_nil hrne] at hgl
  refine ⟨r, hq.1, hrne, ?_, c, hcA1, c, hrlast, Or.inl rfl⟩
  intro v hv
  rcases hqS v (List.mem_cons_of_mem _ hv) with hvAt | hvx
  · exact hvAt
  · rw [Set.mem_singleton_iff.mp hvx] at hv
    exact absurd hv (List.nodup_cons.mp (path_nodup hq.1)).1

omit [DecidableEq V] [Fintype V] in
/-- There exists an attaching path from `x (t + 1)` through `A_t \ A_{t - 1}` to `A_{t - 1}`. -/
private theorem exists_goodPath_aux [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) :
    ∃ p : List V, IsAttachingPath G z A₀ x t p := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, -, -, -, hxt1, -, -⟩ := id h
  obtain ⟨r, hcandr⟩ := exists_cand_of_lastTermHypothesis h
  have hexn : ∃ n : ℕ, ∃ p : List V, Cand G z A₀ x t p ∧ p.length = n :=
    ⟨r.length, r, hcandr, rfl⟩
  obtain ⟨p, hpc, hpn⟩ := Nat.find_spec hexn
  have hmin : ∀ w : List V, Cand G z A₀ x t w → p.length ≤ w.length := fun w hw => by
    rw [hpn]; exact Nat.find_min' hexn ⟨w, hw, rfl⟩
  obtain ⟨hppath, hpne, hpAt, a₀, ha₀, v₀, hv₀last, hv₀⟩ := hpc
  have hplen0 : 0 < p.length := List.length_pos_of_ne_nil hpne
  have hadj0 : G.Adj (x (t + 1)) (p[0]'hplen0) := by
    have := path_adj_succ hppath (i := 0) (by simp only [List.length_cons]; omega)
    simpa using this
  have hadjp : ∀ (k : ℕ) (hk : k + 1 < p.length),
      G.Adj (p[k]'(by omega)) (p[k + 1]'hk) := by
    intro k hk
    have := path_adj_succ hppath (i := k + 1) (by simp only [List.length_cons]; omega)
    simpa using this
  have htrunc : ∀ (k : ℕ) (hk : k < p.length),
      (∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj (p[k]'hk) a) → k + 1 = p.length := by
    intro k hk ⟨a, haA1, hpa⟩
    by_contra hne
    have hcandw : Cand G z A₀ x t (p.take (k + 1)) := by
      refine ⟨isPathList_take hppath (k := k + 2) (by omega), ?_,
        fun w hw => hpAt w (List.take_subset _ _ hw), a, haA1, p[k]'hk,
        getLast?_take_succ p k hk, Or.inr hpa⟩
      simp only [ne_eq, List.take_eq_nil_iff, not_or]
      exact ⟨by omega, hpne⟩
    have := hmin _ hcandw
    rw [List.length_take] at this
    omega
  have hnotA1 : ∀ (k : ℕ) (hk : k < p.length), (p[k]'hk) ∉ wheelSystemA G z A₀ x (t - 1) := by
    intro k hk hmem
    rcases k with _ | k'
    · exact hxt1 _ hmem hadj0
    · have := htrunc k' (by omega) ⟨_, hmem, hadjp k' hk⟩
      omega
  have hlastnbr : ∀ (k : ℕ) (hk : k < p.length), k + 1 = p.length →
      ∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj (p[k]'hk) a := by
    intro k hk hkeq
    have hgl : p.getLast? = some (p[k]'hk) := by
      have h := getLast?_take_succ p k hk
      rwa [hkeq, List.take_length] at h
    have hveq : v₀ = p[k]'hk := Option.some.inj (hv₀last.symm.trans hgl)
    rcases hv₀ with heq | hadj
    · exact absurd (by rw [← hveq, heq]; exact ha₀ : (p[k]'hk) ∈ _) (hnotA1 k hk)
    · exact ⟨a₀, ha₀, by rw [← hveq]; exact hadj⟩
  refine ⟨p, hppath, hpne, fun w hw => ?_, fun k hk => ⟨htrunc k hk, hlastnbr k hk⟩⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  exact ⟨hpAt _ hw, hnotA1 k hk⟩

omit [DecidableEq V] [Fintype V] in
/-- Assume the hypotheses of the last-term theorem: `G` is in `F₇` with no pseudowheel with hub `Y`,
`x₀, …, x_{t+1}` is a wheel system with hub `Y` and `t ≥ 2`, `x_{t+1}` has no neighbour in
`A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any such member
has a neighbour in `A_t`. Then there is an attaching path, chosen so that every member of `Y` has a
neighbour in `A_{t−1} ∪ {x_{t+1}, p₁, …, p_m}` whenever some attaching path has this property. -/
theorem exists_isAttachingPath [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V} {x :
    ℕ → V}
    {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) :
    ∃ p : List V, IsAttachingPath G z A₀ x t p ∧
      ((∃ q : List V, IsAttachingPath G z A₀ x t q ∧ HubHasNeighbours G z A₀ x t Y q) →
        HubHasNeighbours G z A₀ x t Y p) := by
  classical
  have := Fintype.ofFinite V
  by_cases hex : ∃ q : List V, IsAttachingPath G z A₀ x t q ∧ HubHasNeighbours G z A₀ x t Y q
  · obtain ⟨q, hq, hs⟩ := hex
    exact ⟨q, hq, fun _ => hs⟩
  · obtain ⟨p, hp⟩ := exists_goodPath_aux h
    exact ⟨p, hp, fun hc => absurd hc hex⟩

omit [DecidableEq V] [Fintype V] in
/-- An odd leap path `x i :: x (t + 1) :: P` to `x j` links `P \ {x j}` to `A_{t - 1}` and makes
`{v | v ∈ P} ∪ A_{t - 1}` connected. -/
private theorem exists_bridge_of_odd_leap [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {i j : ℕ} {P : List V} (hi : i ≤ t) (hj : j ≤ t)
    (hL : IsPathFrom G (x i :: x (t + 1) :: P) (x i) (x j))
    (hLodd : Odd (pathLength (x i :: x (t + 1) :: P)))
    (hL5 : 5 ≤ pathLength (x i :: x (t + 1) :: P)) :
    let A := wheelSystemA G z A₀ x (t - 1)
    ((∃ v ∈ P, v ≠ x j ∧ v ∈ A) ∨ ∃ v ∈ P, v ≠ x j ∧ ∃ a ∈ A, G.Adj v a) ∧
      ConnectedSet G ({v : V | v ∈ P} ∪ A) := by
  have := Fintype.ofFinite V
  classical
  have ⟨hG, _, hframe, ht, hhub, hxt₁A, _, _⟩ := h
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  let A := wheelSystemA G z A₀ x (t - 1)
  have hAcon : ConnectedSet G A := connectedSet_wheelSystemA hframe.1
  have hxiA : ∃ a ∈ A, G.Adj (x i) a :=
    exists_nbr_wheelSystemA hframe hws (by omega) (by omega) (by omega)
  have hxjA : ∃ a ∈ A, G.Adj (x j) a :=
    exists_nbr_wheelSystemA hframe hws (by omega) (by omega) (by omega)
  have hEndsNe : x i ≠ x j := isPathFrom_ends_ne hL (by omega)
  have hEndsNonadj : ¬ G.Adj (x i) (x j) := by
    have hlen : 3 ≤ (x i :: x (t + 1) :: P).length := by rw [pathLength.eq_1] at hL5; omega
    have hn := path_ends_not_adj hL.1 hlen
    have hpos : 0 < (x i :: x (t + 1) :: P).length :=
      List.length_pos_of_ne_nil (List.cons_ne_nil _ _)
    have hlast : (x i :: x (t + 1) :: P)[(x i :: x (t + 1) :: P).length - 1]'(by omega) = x j :=
      getElem_last_of_getLast? hL.2.2 hpos
    simpa only [List.getElem_cons_zero, hlast] using hn
  obtain ⟨S, hS, hSint⟩ := exists_path_interior_in hAcon hxiA hxjA
  have hS3 : 3 ≤ S.length := three_le_length_of_not_adj hS hEndsNe hEndsNonadj
  have hzS : z ∉ S := by
    intro hz
    by_cases hzi : z = x i
    · exact (hws.notMem_and_ne i (by omega)).2 hzi.symm
    by_cases hzj : z = x j
    · exact (hws.notMem_and_ne j (by omega)).2 hzj.symm
    exact z_notMem_wheelSystemA_of_le hws (by omega)
      (hSint z ((mem_interior_iff_of_pathFrom hS).2 ⟨hz, hzi, hzj⟩))
  have hSeven : Even (pathLength S) := by
    by_cases hS4 : 4 ≤ S.length
    · obtain ⟨r, hr⟩ := even_of_path_closed_by_vertex hBerge hS hS4 hzS
        (hws.adj i (by omega)) (hws.adj j (by omega))
        (fun v hv => wheelSystemA_no_nbr (hSint v hv))
      refine ⟨r - 1, ?_⟩
      rw [pathLength.eq_1]; omega
    · have hlen : S.length = 3 := by omega
      rw [pathLength.eq_1, hlen]; decide
  have hpar : ¬ Even (pathLength (x i :: x (t + 1) :: P) + pathLength S) := by
    intro he
    obtain ⟨a, ha⟩ := hLodd; obtain ⟨b, hb⟩ := hSeven; obtain ⟨c, hc⟩ := he; omega
  have hlinked := interiors_linked hBerge hL hS (by rw [pathLength.eq_1] at hL5; omega) hS3 hpar
  have hPpath : IsPathList G P := by
    have hpos : 0 < P.length := by
      rw [pathLength.eq_1] at hL5; simp only [List.length_cons] at hL5; omega
    have hd := isPathList_drop hL.1 (k := 2) (by simp only [List.length_cons]; omega)
    simpa using hd
  have hxt₁NotA : x (t + 1) ∉ A := x_notMem_wheelSystemA hws (by omega)
  have hBridge :
      (∃ v ∈ P, v ≠ x j ∧ v ∈ A) ∨ ∃ v ∈ P, v ≠ x j ∧ ∃ a ∈ A, G.Adj v a := by
    rcases hlinked with ⟨v, hvL, hvS⟩ | ⟨v, hvL, a, haS, hva⟩
    · have hvA := hSint v hvS
      have hvEnds := (mem_interior_iff_of_pathFrom hL).1 hvL
      rcases List.mem_cons.mp hvEnds.1 with hvi | hvrest
      · exact absurd hvi hvEnds.2.1
      rcases List.mem_cons.mp hvrest with hvt | hvP
      · exact absurd (hvt.symm ▸ hvA) hxt₁NotA
      exact Or.inl ⟨v, hvP, hvEnds.2.2, hvA⟩
    · have haA := hSint a haS
      have hvEnds := (mem_interior_iff_of_pathFrom hL).1 hvL
      rcases List.mem_cons.mp hvEnds.1 with hvi | hvrest
      · exact absurd hvi hvEnds.2.1
      rcases List.mem_cons.mp hvrest with hvt | hvP
      · subst hvt; exact absurd hva (hxt₁A a haA)
      exact Or.inr ⟨v, hvP, hvEnds.2.2, a, haA, hva⟩
  have hLink : ({v : V | v ∈ P} ∩ A).Nonempty ∨
      ∃ v ∈ ({v : V | v ∈ P} : Set V), ∃ a ∈ A, G.Adj v a := by
    rcases hBridge with ⟨v, hvP, -, hvA⟩ | ⟨v, hvP, -, a, haA, hva⟩
    · exact Or.inl ⟨v, hvP, hvA⟩
    · exact Or.inr ⟨v, hvP, a, haA, hva⟩
  exact ⟨hBridge, connectedSet_union (connectedSet_setOf_mem_of_isPathList hPpath) hAcon hLink⟩

omit [DecidableEq V] [Fintype V] in
/-- For an odd leap path `x i :: x (t + 1) :: P` linked to `A_{t - 1}`, we have `i = t`,
`G.Adj (x t) (x (t + 1))`, and `P[0]` is distinct from and nonadjacent to `x j`. -/
private theorem index_eq_t_of_odd_leap [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {i j : ℕ} {P : List V} (hi : i ≤ t)
    (hL : IsPathFrom G (x i :: x (t + 1) :: P) (x i) (x j))
    (hL5 : 5 ≤ pathLength (x i :: x (t + 1) :: P))
    (hPAt : ∀ v ∈ P, v ≠ x j → v ∈ wheelSystemA G z A₀ x t)
    (hBridge : (∃ v ∈ P, v ≠ x j ∧ v ∈ wheelSystemA G z A₀ x (t - 1)) ∨
      ∃ v ∈ P, v ≠ x j ∧ ∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj v a) :
    i = t ∧ G.Adj (x t) (x (t + 1)) ∧ 4 ≤ P.length ∧
      (∀ (h0 : 0 < P.length), P[0]'h0 ≠ x j ∧ ¬ G.Adj (P[0]'h0) (x j)) := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, _, hframe, ht, hhub, hxt₁A, _, _⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  let A := wheelSystemA G z A₀ x (t - 1)
  have hPlen : 4 ≤ P.length := by
    rw [pathLength.eq_1] at hL5; simp only [List.length_cons] at hL5; omega
  have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hPpath : IsPathList G P := by
    have hd := isPathList_drop hL.1 (k := 2) (by simp only [List.length_cons]; omega)
    simpa using hd
  have hPlast : P.getLast? = some (x j) := by
    have hlast := hL.2.2
    simpa [List.getLast?_cons_of_ne_nil hPne] using hlast
  have hxjLast : P[P.length - 1]'(by omega) = x j := getElem_last_of_getLast? hPlast (by omega)
  have hp₁A : P[0]'(by omega) ∉ A := by
    intro hpA
    have hadj := path_adj_succ hL.1 (i := 1) (by simp only [List.length_cons]; omega)
    exact hxt₁A _ hpA (by simpa using hadj)
  have hexk : ∃ k : ℕ, ∃ hk : k + 1 < P.length,
      (P[k]'(by omega) ∈ A ∨ ∃ a ∈ A, G.Adj (P[k]'(by omega)) a) := by
    have hidx : ∀ v ∈ P, v ≠ x j → ∃ k : ℕ, ∃ hk : k + 1 < P.length, P[k]'(by omega) = v := by
      intro v hvP hvj
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hvP
      have hk' : k + 1 < P.length := by
        by_contra hnot
        exact hvj (by rw [← hxjLast]; exact hPpath.2.1.getElem_inj_iff.mpr (by omega))
      exact ⟨k, hk', rfl⟩
    rcases hBridge with ⟨v, hvP, hvj, hvA⟩ | ⟨v, hvP, hvj, a, haA, hva⟩
    · obtain ⟨k, hk', rfl⟩ := hidx v hvP hvj
      exact ⟨k, hk', Or.inl hvA⟩
    · obtain ⟨k, hk', rfl⟩ := hidx v hvP hvj
      exact ⟨k, hk', Or.inr ⟨a, haA, hva⟩⟩
  let k := Nat.find hexk
  obtain ⟨hkBound, hkSpec⟩ := Nat.find_spec hexk
  have hpkNotA : P[k]'(by omega) ∉ A := by
    intro hpkA
    have hkpos : 0 < k := by
      by_contra hk0
      have hkeq : k = 0 := by omega
      exact hp₁A (by simpa only [hkeq] using hpkA)
    have hadj := path_adj_succ hPpath (i := k - 1) (by omega)
    have hidx : k - 1 + 1 = k := by omega
    have hadj' : G.Adj (P[k - 1]'(by omega)) (P[k]'(by omega)) := by simpa only [hidx] using hadj
    exact Nat.find_min hexk (by omega) ⟨by omega, Or.inr ⟨P[k]'(by omega), hpkA, hadj'⟩⟩
  obtain ⟨a, haA, hpka⟩ := hkSpec.resolve_left hpkNotA
  have hpkNeXj : P[k]'(by omega) ≠ x j := by
    rw [← hxjLast]; exact path_ne_of_ne_index hPpath (by omega) (by omega) (by omega)
  have hpkAt : P[k]'(by omega) ∈ wheelSystemA G z A₀ x t :=
    hPAt _ (List.getElem_mem (by omega)) hpkNeXj
  have hpkComplete : VertexComplete G (P[k]'(by omega)) (wheelSystemX x (t - 1)) :=
    vertexComplete_of_nbr_of_notMem hframe hws (by omega)
      (wheelSystemA_no_nbr hpkAt) hpkNotA ⟨a, haA, hpka⟩
  have hit : i = t := by
    by_contra hne
    have hadj := hpkComplete (x i) ⟨i, by omega, rfl⟩
    have hnadj := path_not_adj_of_gap hL.1 (i := 0) (j := k + 2)
      (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
      (by omega) (by omega)
    exact hnadj (by simpa using hadj.symm)
  have hxtxt₁ : G.Adj (x t) (x (t + 1)) := by
    have hadj := path_adj_succ hL.1 (i := 0) (by simp only [List.length_cons]; omega)
    simpa [hit] using hadj
  refine ⟨hit, hxtxt₁, hPlen, fun h0 => ⟨?_, ?_⟩⟩
  · rw [← hxjLast]; exact path_ne_of_ne_index hPpath h0 (by omega) (by omega)
  · rw [← hxjLast]; exact path_not_adj_of_gap hPpath h0 (by omega) (by omega) (by omega)

omit [DecidableEq V] [Fintype V] in
/-- For an odd leap path `x t :: x (t + 1) :: P` to `x j`, the set `{v | v ∈ P} ∪ A_{t - 1}`
catches the triangle `{z, x (t + 1), x t}`. -/
private theorem catches_triangle_of_odd_leap [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {j : ℕ} {P : List V} (hj : j ≤ t) (hPlen : 4 ≤ P.length)
    (hL : IsPathFrom G (x t :: x (t + 1) :: P) (x t) (x j))
    (hPAt : ∀ v ∈ P, v ≠ x j → v ∈ wheelSystemA G z A₀ x t)
    (hFcon : ConnectedSet G ({v : V | v ∈ P} ∪ wheelSystemA G z A₀ x (t - 1)))
    (hxtxt₁ : G.Adj (x t) (x (t + 1))) :
    let T : Set V := {z, x (t + 1), x t}
    IsTriangle G T ∧ Catches G ({v : V | v ∈ P} ∪ wheelSystemA G z A₀ x (t - 1)) T := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, _, hframe, ht, hhub, _, _, _⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  let A := wheelSystemA G z A₀ x (t - 1)
  have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hPlast : P.getLast? = some (x j) := by
    have hlast := hL.2.2
    simpa [List.getLast?_cons_of_ne_nil hPne] using hlast
  let T : Set V := {z, x (t + 1), x t}
  let F : Set V := {v : V | v ∈ P} ∪ A
  have hTtri : IsTriangle G T := by
    have hzne1 : z ≠ x (t + 1) := (hws.notMem_and_ne (t + 1) le_rfl).2.symm
    have hznet : z ≠ x t := (hws.notMem_and_ne t (by omega)).2.symm
    refine ⟨Set.ncard_eq_three.mpr ⟨z, x (t + 1), x t, hzne1, hznet, hxtxt₁.ne.symm, rfl⟩, ?_⟩
    intro u hu v hv huv
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact hws.adj (t + 1) le_rfl
    · exact hws.adj t (by omega)
    · exact (hws.adj (t + 1) le_rfl).symm
    · exact (huv rfl).elim
    · exact hxtxt₁.symm
    · exact (hws.adj t (by omega)).symm
    · exact hxtxt₁
    · exact (huv rfl).elim
  have hFTA : F ⊆ Tᶜ := by
    intro v hv hvT
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hvT
    rcases hv with hvP | hvA
    · rcases hvT with rfl | rfl | rfl
      · by_cases he : v = x j
        · exact (hws.notMem_and_ne j (by omega)).2 he.symm
        · exact z_notMem_wheelSystemA_of_le hws (i := t) (by omega) (hPAt v hvP he)
      · exact (List.nodup_cons.mp (List.nodup_cons.mp (path_nodup hL.1)).2).1 hvP
      · exact (List.nodup_cons.mp (path_nodup hL.1)).1 (List.mem_cons_of_mem _ hvP)
    · rcases hvT with rfl | rfl | rfl
      · exact z_notMem_wheelSystemA_of_le hws (by omega) hvA
      · exact x_notMem_wheelSystemA hws le_rfl hvA
      · exact x_notMem_wheelSystemA hws (by omega) hvA
  refine ⟨hTtri, hTtri, hFcon, Set.disjoint_left.mpr hFTA, ?_⟩
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨x j, Or.inl (mem_of_getLast?_eq_some hPlast), hws.adj j (by omega)⟩
  · have hadj := path_adj_succ hL.1 (i := 1) (by simp only [List.length_cons]; omega)
    exact ⟨P[0]'(by omega), Or.inl (List.getElem_mem _), by simpa using hadj⟩
  · obtain ⟨a, ha, hxa⟩ :=
      exists_nbr_wheelSystemA hframe hws (i := t) (k := t - 1) (by omega) (by omega) (by omega)
    exact ⟨a, Or.inr ha, hxa⟩

omit [DecidableEq V] [Fintype V] in
/-- Catching the triangle `{z, x (t + 1), x t}` with `{v | v ∈ P} ∪ A_{t - 1}` yields a
contradiction for an odd leap path starting at `x t`. -/
private theorem false_of_triangle_catch_odd_leap [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {j : ℕ} {P : List V} (hj : j ≤ t) (hPlen : 4 ≤ P.length)
    (hL : IsPathFrom G (x t :: x (t + 1) :: P) (x t) (x j))
    (hPAt : ∀ v ∈ P, v ≠ x j → v ∈ wheelSystemA G z A₀ x t)
    (hFcon : ConnectedSet G ({v : V | v ∈ P} ∪ wheelSystemA G z A₀ x (t - 1)))
    (hxtxt₁ : G.Adj (x t) (x (t + 1)))
    (hp₁NeXj : P[0]'(by omega) ≠ x j) (hp₁NonadjXj : ¬ G.Adj (P[0]'(by omega)) (x j)) : False := by
  have := Fintype.ofFinite V
  classical
  have ⟨hG, _, _, _, hhub, hxt₁A, _, _⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  let A := wheelSystemA G z A₀ x (t - 1)
  let T : Set V := {z, x (t + 1), x t}
  let F : Set V := {v : V | v ∈ P} ∪ A
  obtain ⟨hTtri, hcatch⟩ := catches_triangle_of_odd_leap h hj hPlen hL hPAt hFcon hxtxt₁
  have hzUnique : ∀ f ∈ F, G.Adj z f → f = x j := by
    rintro f (hfP | hfA) hzf
    · by_cases he : f = x j
      · exact he
      · exact absurd hzf (wheelSystemA_no_nbr (hPAt f hfP he))
    · exact absurd hzf (wheelSystemA_no_nbr hfA)
  have hxt₁Unique : ∀ f ∈ F, G.Adj (x (t + 1)) f → f = P[0]'(by omega) := by
    rintro f (hfP | hfA) hadj
    · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hfP
      have hadj' : G.Adj
          ((x t :: x (t + 1) :: P)[1]'(by simp only [List.length_cons]; omega))
          ((x t :: x (t + 1) :: P)[r + 2]'(by simp only [List.length_cons]; omega)) := by
        simpa using hadj
      rcases (path_adj_iff hL.1 (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega)).1 hadj' with he | he
      · have hr0 : r = 0 := by omega
        subst hr0; rfl
      · omega
    · exact absurd hadj (hxt₁A f hfA)
  have hxtNoP : ∀ f ∈ P, ¬ G.Adj (x t) f := by
    intro f hfP
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hfP
    have hn := path_not_adj_of_gap hL.1 (i := 0) (j := r + 2)
      (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
      (by omega) (by omega)
    simpa using hn
  have hAtMostOne : ∀ f ∈ F, (G.neighborSet f ∩ T).ncard ≤ 1 := by
    intro f hf
    apply (Set.ncard_le_one (Set.toFinite _)).2
    intro u ⟨hfu, huT⟩ v ⟨hfv, hvT⟩
    have hfu' : G.Adj f u := hfu
    have hfv' : G.Adj f v := hfv
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at huT hvT
    rcases hf with hfP | hfA
    · have hft : ¬ G.Adj (x t) f := hxtNoP f hfP
      rcases huT with rfl | rfl | rfl <;> rcases hvT with rfl | rfl | rfl
      · rfl
      · exact absurd ((hzUnique f (Or.inl hfP) hfu'.symm).symm.trans
          (hxt₁Unique f (Or.inl hfP) hfv'.symm)) hp₁NeXj.symm
      · exact (hft hfv'.symm).elim
      · exact absurd ((hxt₁Unique f (Or.inl hfP) hfu'.symm).symm.trans
          (hzUnique f (Or.inl hfP) hfv'.symm)) hp₁NeXj
      · rfl
      · exact (hft hfv'.symm).elim
      · exact (hft hfu'.symm).elim
      · exact (hft hfu'.symm).elim
      · rfl
    · have hnz : ¬ G.Adj z f := wheelSystemA_no_nbr hfA
      have hnx : ¬ G.Adj (x (t + 1)) f := hxt₁A f hfA
      rcases huT with rfl | rfl | rfl <;> rcases hvT with rfl | rfl | rfl
      · rfl
      · exact (hnz hfu'.symm).elim
      · exact (hnz hfu'.symm).elim
      · exact (hnz hfv'.symm).elim
      · rfl
      · exact (hnx hfu'.symm).elim
      · exact (hnz hfv'.symm).elim
      · exact (hnx hfv'.symm).elim
      · rfl
  rcases reflection_or_two_neighbours_of_catches G hG T hTtri F hcatch with href | ⟨f, hfF, hf2⟩
  · obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, hTeq, hbF, href⟩ := href
    have hzT : z ∈ ({a₁, a₂, a₃} : Set V) := by rw [← hTeq]; exact Set.mem_insert _ _
    have hxT : x (t + 1) ∈ ({a₁, a₂, a₃} : Set V) := by
      rw [← hTeq]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    obtain ⟨bz, hbz, bx, hbx, hzbz, hxbx, hbzbx⟩ :=
      reflection_pair href hzT hxT (hws.notMem_and_ne (t + 1) le_rfl).2.symm
    have hbzj := hzUnique bz (hbF hbz) hzbz
    have hbxp := hxt₁Unique bx (hbF hbx) hxbx
    exact hp₁NonadjXj (by simpa [hbzj, hbxp] using hbzbx.symm)
  · have hf1 := hAtMostOne f hfF
    omega

omit [DecidableEq V] [Fintype V] in
/-- Assume the hypotheses of the last-term theorem: `G` is in `F₇` with no pseudowheel with hub `Y`,
`x₀, …, x_{t+1}` is a wheel system with hub `Y` and `t ≥ 2`, `x_{t+1}` has no neighbour in
`A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any such member
has a neighbour in `A_t`. Then there is no odd leap path. -/
theorem noOddLeapPath_of_lastTermHypothesis [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀
    : Set V} {x : ℕ → V} {t : ℕ}
    (h : LastTermHypothesis G Y z A₀ x t) :
    NoOddLeapPath G z A₀ x t := by
  have := Fintype.ofFinite V
  classical
  rintro ⟨i, j, P, hi, hj, hL, hLodd, hL5, hPAt⟩
  obtain ⟨hBridge, hFcon⟩ := exists_bridge_of_odd_leap h hi hj hL hLodd hL5
  obtain ⟨hit, hxtxt₁, hPlen, hp₁⟩ := index_eq_t_of_odd_leap h hi hL hL5 hPAt hBridge
  subst hit
  obtain ⟨hp₁NeXj, hp₁NonadjXj⟩ := hp₁ (by omega)
  exact false_of_triangle_catch_odd_leap h hj hPlen hL hPAt hFcon hxtxt₁ hp₁NeXj hp₁NonadjXj

omit [DecidableEq V] [Fintype V] in
/-- For an attaching path `p`, the set `A_{t - 1} ∪ {w | w ∈ p.tail}` is connected, misses `z`,
has no neighbour of `z` or `x (t + 1)`, and `p[0]` does not lie in `p.tail` while having a
neighbour in that set. -/
private theorem attaching_tail_union_facts [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p : List V} (hp : IsAttachingPath G z A₀ x t p) (hplen : 0 < p.length) :
    let T : Set V := wheelSystemA G z A₀ x (t - 1) ∪ {w : V | w ∈ p.tail}
    ConnectedSet G T ∧ z ∉ T ∧ (∀ a ∈ T, ¬ G.Adj z a) ∧ (∀ a ∈ T, ¬ G.Adj (x (t + 1)) a) ∧
      (p[0]'hplen) ∉ p.tail ∧ ∃ a ∈ T, G.Adj (p[0]'hplen) a := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, _, hframe, ht, hhub, hxt₁A, _, _⟩ := h
  have ⟨hppath, _, hpAt, hpattach⟩ := hp
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  let A := wheelSystemA G z A₀ x (t - 1)
  let T : Set V := A ∪ {w : V | w ∈ p.tail}
  have hMemTail : ∀ {w : V}, w ∈ p.tail → ∃ j : ℕ, ∃ hj : j < p.length, 1 ≤ j ∧ p[j]'hj = w := by
    intro w hw
    cases p with
    | nil => exact absurd hw List.not_mem_nil
    | cons a l =>
        simp only [List.tail_cons] at hw
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
        exact ⟨j + 1, by simp only [List.length_cons]; omega, by omega, rfl⟩
  have hGetElemTail : ∀ (j : ℕ) (hj : j < p.length), 1 ≤ j → p[j]'hj ∈ p.tail := by
    intro j hj hj1
    cases p with
    | nil => simp only [List.length_nil] at hj; omega
    | cons a l =>
        cases j with
        | zero => omega
        | succ k => exact List.getElem_mem _
  have hAcon : ConnectedSet G A := connectedSet_wheelSystemA hframe.1
  have hTcon : ConnectedSet G T := by
    by_cases htail : p.tail = []
    · simpa [T, htail] using hAcon
    · have htailpos : 0 < p.tail.length := List.length_pos_of_ne_nil htail
      have htailPath : IsPathList G p.tail := by
        have hd := isPathList_drop hppath (k := 2)
          (by simp only [List.length_cons, List.length_tail] at htailpos ⊢; omega)
        simpa using hd
      have hlen2 : 2 ≤ p.length := by simp only [List.length_tail] at htailpos; omega
      have hpmTail : p[p.length - 1]'(by omega) ∈ p.tail :=
        hGetElemTail (p.length - 1) (by omega) (by omega)
      obtain ⟨a, ha, hpma⟩ := (hpattach (p.length - 1) (by omega)).mpr (by omega)
      exact connectedSet_union hAcon (connectedSet_setOf_mem_of_isPathList htailPath)
        (Or.inr ⟨a, ha, _, hpmTail, hpma.symm⟩)
  have hzT : z ∉ T := by
    rintro (hzA | hzTail)
    · exact z_notMem_wheelSystemA_of_le hws (by omega) hzA
    · exact z_notMem_wheelSystemA_of_le hws (i := t) (by omega)
        (hpAt z (List.mem_of_mem_tail hzTail)).1
  have hzTAnti : ∀ a ∈ T, ¬ G.Adj z a := by
    rintro a (ha | ha)
    · exact wheelSystemA_no_nbr ha
    · exact wheelSystemA_no_nbr (hpAt a (List.mem_of_mem_tail ha)).1
  have hxt₁TAnti : ∀ a ∈ T, ¬ G.Adj (x (t + 1)) a := by
    rintro a (ha | ha)
    · exact hxt₁A a ha
    · obtain ⟨j, hj, hj1, hje⟩ := hMemTail ha
      have hn := path_not_adj_of_gap hppath (i := 0) (j := j + 1)
        (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
        (by omega) (by omega)
      exact fun hadj => hn (by simpa only [List.getElem_cons_zero, List.getElem_cons_succ, hje]
        using hadj)
  have hp₁NotTail : p[0]'hplen ∉ p.tail := by
    intro hpTail
    obtain ⟨j, hj, hj1, hje⟩ := hMemTail hpTail
    have hpNodup : p.Nodup := (List.nodup_cons.mp hppath.2.1).2
    have : j = 0 := hpNodup.getElem_inj_iff.mp hje
    omega
  have hp₁NbrT : ∃ a ∈ T, G.Adj (p[0]'hplen) a := by
    by_cases hlen : p.length = 1
    · obtain ⟨a, ha, hadj⟩ := (hpattach 0 hplen).mpr (by omega)
      exact ⟨a, Or.inl ha, hadj⟩
    · have hp₂Tail : p[1]'(by omega) ∈ p.tail := hGetElemTail 1 (by omega) (by omega)
      have hadj := path_adj_succ hppath (i := 1) (by simp only [List.length_cons]; omega)
      exact ⟨p[1]'(by omega), Or.inr hp₂Tail, by simpa using hadj⟩
  exact ⟨hTcon, hzT, hzTAnti, hxt₁TAnti, hp₁NotTail, hp₁NbrT⟩

omit [DecidableEq V] [Fintype V] in
/-- An even antipath `Q` from `x (t + 1)` to `p[0]` with interior in `wheelSystemX x t` has length
two, so its middle vertex is a common nonneighbour of `x (t + 1)` and `p[0]`. -/
private theorem hasCommonNonneighbour_of_even_antipath [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p Q : List V} (hp : IsAttachingPath G z A₀ x t p) (hplen : 0 < p.length)
    (hQ : IsAntipathFrom G Q (x (t + 1)) (p[0]'hplen))
    (hQint : ∀ w ∈ interior Q, w ∈ wheelSystemX x t)
    (hQNotA : ∀ w ∈ Q, w ∉ wheelSystemA G z A₀ x (t - 1))
    (hQintA : ∀ w ∈ interior Q, ∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj w a)
    (hQintz : ∀ w ∈ interior Q, G.Adj z w) (hQeven : Even (pathLength Q)) :
    HasCommonNonneighbour G x t p := by
  have := Fintype.ofFinite V
  classical
  have ⟨hG, _, _, ht, hhub, _, _, _⟩ := h
  have ⟨⟨hInF5, _⟩, _⟩ := hG
  have ⟨_, _, hpAt, _⟩ := hp
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  let A := wheelSystemA G z A₀ x (t - 1)
  let p₁ : V := p[0]'hplen
  have hp₁head : p.head? = some p₁ := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hplen]
  have hp₁At : p₁ ∈ wheelSystemA G z A₀ x t := (hpAt p₁ (List.getElem_mem hplen)).1
  have hzNotP₁ : z ≠ p₁ := fun he =>
    z_notMem_wheelSystemA_of_le hws (i := t) (by omega) (he ▸ hp₁At)
  have hzQ : ∀ w ∈ Q, w ≠ p₁ → G.Adj z w := by
    intro w hw hwp
    by_cases hwxt : w = x (t + 1)
    · simpa [hwxt] using hws.adj (t + 1) le_rfl
    · exact hQintz w ((mem_interior_iff_of_pathFrom hQ).2 ⟨hw, hwxt, hwp⟩)
  have hzNotQ : z ∉ Q := fun hzQmem => G.irrefl (hzQ z hzQmem hzNotP₁)
  let R := z :: Q.reverse
  have hR : IsAntipathFrom G R z (x (t + 1)) := by
    apply isPathFrom_cons (isAntipathFrom_reverse hQ)
    · rw [SimpleGraph.compl_adj]; exact ⟨hzNotP₁, wheelSystemA_no_nbr hp₁At⟩
    · simpa [R] using hzNotQ
    · intro w hw hwp
      rw [SimpleGraph.compl_adj]
      exact fun hc => hc.2 (hzQ w (List.mem_reverse.mp hw) hwp)
  let T : Set V := A ∪ {w : V | w ∈ p.tail}
  obtain ⟨hTcon, hzT, hzTAnti, hxt₁TAnti, hp₁NotTail, hp₁NbrT⟩ :=
    attaching_tail_union_facts h hp hplen
  have hQTails : ∀ w ∈ Q, w ∉ p.tail := by
    intro w hw hwTail
    by_cases hwp : w = p₁
    · subst hwp; exact hp₁NotTail hwTail
    · exact wheelSystemA_no_nbr (hpAt w (List.mem_of_mem_tail hwTail)).1 (hzQ w hw hwp)
  have hRT : ∀ w ∈ R, w ∉ T := by
    intro w hw hwT
    rcases hwT with hwA | hwTail
    · rcases List.mem_cons.mp hw with hwz | hwQ
      · exact z_notMem_wheelSystemA_of_le hws (by omega) (hwz ▸ hwA)
      · exact hQNotA w (List.mem_reverse.mp hwQ) hwA
    · rcases List.mem_cons.mp hw with hwz | hwQ
      · exact hzT (Or.inr (hwz ▸ hwTail))
      · exact hQTails w (List.mem_reverse.mp hwQ) hwTail
  have hRintT : ∀ w ∈ interior R, ∃ a ∈ T, G.Adj w a := by
    intro w hw
    have hwdata := (mem_interior_iff_of_pathFrom hR).1 hw
    have hwQ : w ∈ Q := by
      rcases List.mem_cons.mp hwdata.1 with hwz | hwQr
      · exact absurd hwz hwdata.2.1
      · exact List.mem_reverse.mp hwQr
    by_cases hwp : w = p₁
    · subst hwp; exact hp₁NbrT
    · obtain ⟨a, ha, hadj⟩ := hQintA w
        ((mem_interior_iff_of_pathFrom hQ).2 ⟨hwQ, hwdata.2.2, hwp⟩)
      exact ⟨a, Or.inl ha, hadj⟩
  have hRodd : Odd (pathLength R) := by
    obtain ⟨d, hd⟩ := hQeven
    refine ⟨d, ?_⟩
    rw [pathLength_cons, List.length_reverse, pathLength.eq_1] at *
    have hQpos := path_length_pos hQ.1
    omega
  have hRlen : pathLength R = 3 :=
    antipath_length_three_of_odd hInF5 hTcon hR hRodd
      (hws.adj (t + 1) le_rfl) hRT hzTAnti hxt₁TAnti hRintT
  have hQlength : Q.length = 3 := by
    have hrevlen : Q.reverse.length = 3 := by simpa only [R, pathLength_cons] using hRlen
    rwa [List.length_reverse] at hrevlen
  let q : V := Q[1]'(by omega)
  have hQzero : Q[0]'(by omega) = x (t + 1) := getElem_zero_of_head? hQ.2.1 (by omega)
  have hQtwo : Q[2]'(by omega) = p₁ := by
    have hh := getElem_last_of_getLast? hQ.2.2 (by omega)
    simpa [hQlength] using hh
  have hqInt : q ∈ interior Q := by
    refine (mem_interior_iff_of_pathFrom hQ).2 ⟨List.getElem_mem (by omega), ?_, ?_⟩
    · intro he
      have he' : Q[0]'(by omega) = Q[1]'(by omega) := by rw [hQzero]; exact he.symm
      exact (by omega : (0 : ℕ) ≠ 1) ((path_nodup hQ.1).getElem_inj_iff.mp he')
    · intro he
      have he' : Q[1]'(by omega) = Q[2]'(by omega) := by rw [hQtwo]; exact he
      exact (by omega : (1 : ℕ) ≠ 2) ((path_nodup hQ.1).getElem_inj_iff.mp he')
  obtain ⟨s, hs, hq⟩ := hQint q hqInt
  have hqxt₁ : ¬ G.Adj q (x (t + 1)) := by
    have hadj := path_adj_succ hQ.1 (i := 0) (by omega)
    rw [SimpleGraph.compl_adj] at hadj
    exact fun h => hadj.2 (by simpa only [hQzero, q] using h.symm)
  have hqp₁ : ¬ G.Adj q p₁ := by
    have hadj := path_adj_succ hQ.1 (i := 1) (by omega)
    rw [SimpleGraph.compl_adj] at hadj
    exact fun h => hadj.2 (by simpa only [q, hQtwo] using h)
  exact ⟨s, hs, by simpa [← hq] using hqxt₁, p₁, hp₁head, by simpa [← hq] using hqp₁⟩

omit [DecidableEq V] [Fintype V] in
/-- An odd antipath `Q` from `x (t + 1)` to `p[0]` with interior in `wheelSystemX x t` yields
either a wheel with hub `Y` (via a `Y`-square) or a common nonneighbour `x t`. -/
private theorem hasWheelWithHub_or_common_of_odd_antipath [Finite V] {G : SimpleGraph V}
    {Y : Set V} {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p Q : List V} (hp : IsAttachingPath G z A₀ x t p) (hplen : 0 < p.length)
    (hxt₁p₁ : G.Adj (x (t + 1)) (p[0]'hplen))
    (hQ : IsAntipathFrom G Q (x (t + 1)) (p[0]'hplen))
    (hQNotA : ∀ w ∈ Q, w ∉ wheelSystemA G z A₀ x (t - 1))
    (hQintA : ∀ w ∈ interior Q, ∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj w a)
    (hQintz : ∀ w ∈ interior Q, G.Adj z w) (hQodd : Odd (pathLength Q)) :
    HasWheelWithHub G Y ∨ HasCommonNonneighbour G x t p := by
  have := Fintype.ofFinite V
  classical
  have ⟨hG, _, hframe, ht, hhub, hxt₁A, _, _⟩ := h
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have ⟨hws, hYne, hYanti, hYsub, _, hxY, hxt1notY⟩ := hhub
  have ⟨_, _, hpAt, _⟩ := hp
  let A := wheelSystemA G z A₀ x (t - 1)
  let p₁ : V := p[0]'hplen
  have hp₁head : p.head? = some p₁ := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hplen]
  have hp₁At : p₁ ∈ wheelSystemA G z A₀ x t := (hpAt p₁ (List.getElem_mem hplen)).1
  have hp₁NotA : p₁ ∉ A := (hpAt p₁ (List.getElem_mem hplen)).2
  have hp₁Nbr : ∃ a ∈ A, G.Adj p₁ a := by
    rcases exists_adj_end_of_odd_antipath hBerge (connectedSet_wheelSystemA hframe.1)
        (z_notMem_wheelSystemA_of_le hws (by omega)) (fun a ha => wheelSystemA_no_nbr ha)
        hQ hQodd hxt₁p₁ hQNotA hQintA hQintz with ⟨a, ha, hadj⟩ | hright
    · exact (hxt₁A a ha hadj).elim
    · exact hright
  have hp₁Complete : VertexComplete G p₁ (wheelSystemX x (t - 1)) :=
    vertexComplete_of_nbr_of_notMem hframe hws (by omega)
      (wheelSystemA_no_nbr hp₁At) hp₁NotA hp₁Nbr
  have hp₁xt : ¬ G.Adj p₁ (x t) := by
    intro hadj
    apply wheelSystemA_no_complete hp₁At
    rintro w ⟨j, hj, rfl⟩
    by_cases hjt : j = t
    · simpa [hjt] using hadj
    · exact hp₁Complete (x j) ⟨j, by omega, rfl⟩
  by_cases htxt₁ : G.Adj (x t) (x (t + 1))
  · left
    have hYSquare : IsYSquare G z A₀ x (t + 1) Y := by
      refine ⟨hws, hYne, hYanti, ⟨fun hzY => (hYsub z hzY).2 rfl, ?_⟩,
        hxY, hxt1notY, by omega, ?_, ?_, ?_⟩
      · intro i hi hxiY
        by_cases hie : i = t + 1
        · exact hub_last_notMem hhub (hie ▸ hxiY)
        · exact G.irrefl (hxY i (by omega) (x i) hxiY)
      · simpa only [Nat.add_sub_cancel] using htxt₁.symm
      · rw [show t + 1 - 2 = t - 1 by omega]; exact hxt₁A
      · refine ⟨p₁, ?_, hxt₁p₁.symm, ?_⟩
        · simpa only [Nat.add_sub_cancel] using hp₁At
        · rw [show t + 1 - 2 = t - 1 by omega]; exact hp₁Nbr
    exact (exists_wheel_of_yDiamond_or_ySquare G hG z A₀ hframe Y
      hYsub hYne hYanti (Or.inr ⟨x, t + 1, hYSquare⟩)).2
  · exact Or.inr ⟨t, le_rfl, htxt₁, p₁, hp₁head, fun hadj => hp₁xt hadj.symm⟩

omit [DecidableEq V] [Fintype V] in
/-- Assume the hypotheses of the last-term theorem: `G` is in `F₇` with no pseudowheel with hub `Y`,
`x₀, …, x_{t+1}` is a wheel system with hub `Y` and `t ≥ 2`, `x_{t+1}` has no neighbour in
`A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any such member
has a neighbour in `A_t`. Let `x_{t+1}-p₁-⋯-p_m` be an attaching path. Then there is a wheel with
hub `Y`, or some `x_s` with `s ≤ t` is adjacent to neither `x_{t+1}` nor `p₁`. -/
theorem hasWheelWithHub_or_hasCommonNonneighbour [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ}
    (h : LastTermHypothesis G Y z A₀ x t) {p : List V} (hp : IsAttachingPath G z A₀ x t p) :
    HasWheelWithHub G Y ∨ HasCommonNonneighbour G x t p := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, _, hframe, ht, hhub, _, _, _⟩ := h
  have ⟨hppath, hpne, hpAt, _⟩ := hp
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  let A := wheelSystemA G z A₀ x (t - 1)
  let X := wheelSystemX x t
  have hplen : 0 < p.length := List.length_pos_of_ne_nil hpne
  let p₁ : V := p[0]'hplen
  have hp₁At : p₁ ∈ wheelSystemA G z A₀ x t := (hpAt p₁ (List.getElem_mem hplen)).1
  have hp₁NotA : p₁ ∉ A := (hpAt p₁ (List.getElem_mem hplen)).2
  have hxt₁p₁ : G.Adj (x (t + 1)) p₁ := by
    have hadj := path_adj_succ hppath (i := 0) (by simp only [List.length_cons]; omega)
    simpa [p₁] using hadj
  have hXanti : AnticonnectedSet G X := anticonnected_wheelSystemX hws t (by omega)
  have hxt₁NotX : x (t + 1) ∉ X := by
    rintro ⟨j, hj, he⟩; exact hub_last_ne hhub hj he
  have hp₁NotX : p₁ ∉ X := by
    rintro ⟨j, hj, he⟩; exact wheelSystemA_no_nbr hp₁At (he ▸ hws.adj j (by omega))
  have hxt₁NC' : ∃ w ∈ X, ¬ G.Adj (x (t + 1)) w := by
    by_contra hn
    refine hws.not_vertexComplete (t + 1) (by omega) le_rfl fun w hw => ?_
    by_contra hnadj; exact hn ⟨w, hw, hnadj⟩
  have hp₁NC' : ∃ w ∈ X, ¬ G.Adj p₁ w := by
    by_contra hn
    refine wheelSystemA_no_complete hp₁At fun w hw => ?_
    by_contra hnadj; exact hn ⟨w, hw, hnadj⟩
  obtain ⟨Q, hQ, hQint⟩ := exists_antipath_interior_in hXanti hxt₁NotX hp₁NotX hxt₁NC' hp₁NC'
  have hQNotA : ∀ w ∈ Q, w ∉ A := by
    intro w hw hwA
    by_cases hw₁ : w = x (t + 1)
    · exact x_notMem_wheelSystemA hws (j := t + 1) le_rfl (hw₁ ▸ hwA)
    by_cases hwp : w = p₁
    · exact hp₁NotA (hwp ▸ hwA)
    obtain ⟨j, hj, he⟩ := hQint w ((mem_interior_iff_of_pathFrom hQ).2 ⟨hw, hw₁, hwp⟩)
    exact x_notMem_wheelSystemA hws (j := j) (by omega) (he ▸ hwA)
  have hQintA : ∀ w ∈ interior Q, ∃ a ∈ A, G.Adj w a := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := hQint w hw
    exact exists_nbr_wheelSystemA hframe hws (by omega) (by omega) (by omega)
  have hQintz : ∀ w ∈ interior Q, G.Adj z w := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := hQint w hw
    exact hws.adj j (by omega)
  rcases Nat.even_or_odd (pathLength Q) with hQeven | hQodd
  · exact Or.inr (hasCommonNonneighbour_of_even_antipath h hp hplen hQ hQint hQNotA hQintA hQintz
      hQeven)
  · exact hasWheelWithHub_or_common_of_odd_antipath h hp hplen hxt₁p₁ hQ hQNotA hQintA hQintz hQodd

omit [DecidableEq V] [Fintype V] in
/-- Assume the hypotheses of the last-term theorem: `G` is in `F₇` with no pseudowheel with hub `Y`,
`x₀, …, x_{t+1}` is a wheel system with hub `Y` and `t ≥ 2`, `x_{t+1}` has no neighbour in
`A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any such member
has a neighbour in `A_t`. Let `x_{t+1}-p₁-⋯-p_m` be an attaching path. Then for every `k`, the set
`A_{t−1}` together with the vertices of `p` from position `k` on is connected, since `p_m` has a
neighbour in `A_{t−1}`. -/
theorem connectedSet_union_drop_of_isAttachingPath [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p : List V} (hp : IsAttachingPath G z A₀ x t p) (k : ℕ) :
    ConnectedSet G (wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p.drop k}) := by
  classical
  have := Fintype.ofFinite V
  have ⟨_, _, hframe, _, _, _, _, _⟩ := h
  have hA : ConnectedSet G (wheelSystemA G z A₀ x (t - 1)) := connectedSet_wheelSystemA hframe.1
  by_cases hk : k < p.length
  · have hpath : IsPathList G (p.drop k) := by
      have hh := isPathList_drop hp.1 (k := k + 1) (by simp only [List.length_cons]; omega)
      simpa using hh
    have hlast : (p.drop k).getLast? = some (p[p.length - 1]'(by omega)) := by
      rw [List.getLast?_drop, ite_eq_right (by omega), List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega)]
    obtain ⟨_, _, _, hpatt⟩ := hp
    obtain ⟨a, ha, hadj⟩ := (hpatt (p.length - 1) (by omega)).mpr (by omega)
    exact connectedSet_union hA (connectedSet_setOf_mem_of_isPathList hpath)
      (Or.inr ⟨a, ha, _, mem_of_getLast?_eq_some hlast, hadj.symm⟩)
  · simpa [List.drop_eq_nil_of_le (by omega : p.length ≤ k)] using hA

omit [DecidableEq V] [Fintype V] in
/-- Assume the hypotheses of the last-term theorem: `G` is in `F₇` with no pseudowheel with hub `Y`,
`x₀, …, x_{t+1}` is a wheel system with hub `Y` and `t ≥ 2`, `x_{t+1}` has no neighbour in
`A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any such member
has a neighbour in `A_t`. Let `y ∈ Y` have no neighbour in `A_{t−1} ∪ {x_{t+1}}`. All other members
of `Y` have neighbours there. So if `y` has a neighbour on a path `r`, every member of `Y` has a
neighbour in `A_{t−1} ∪ {x_{t+1}} ∪ r`. -/
theorem hubHasNeighbours_of_exceptional {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {y : V} (hy : y ∈ Y)
    (hyno : VertexAnticomplete G y (wheelSystemA G z A₀ x (t - 1) ∪ {x (t + 1)}))
    {r : List V} (hyr : ∃ a ∈ r, G.Adj y a) : HubHasNeighbours G z A₀ x t Y r := by
  classical
  have ⟨_, _, _, _, _, _, hsub, _⟩ := h
  intro w hw
  by_cases hwe : w = y
  · obtain ⟨a, ha, hya⟩ := hyr
    exact ⟨a, Or.inr (Or.inr ha), by simpa [hwe] using hya⟩
  · have hn : ¬ VertexAnticomplete G w (wheelSystemA G z A₀ x (t - 1) ∪ {x (t + 1)}) :=
      fun hn => hwe (hsub ⟨hw, hn⟩ ⟨hy, hyno⟩)
    simp only [VertexAnticomplete, not_forall, not_not, exists_prop] at hn
    obtain ⟨a, ha, hwa⟩ := hn
    exact ⟨a, ha.imp_right Or.inl, hwa⟩

omit [Fintype V] [DecidableEq V] in
/-- A rotation of a list with no repeated entry is determined by its first entry. -/
theorem rotate_eq_rotate_of_head {H : List V} (hnd : H.Nodup)
    {i j : ℕ} (hj : j < H.length) {w : V}
    (hhead : (H.rotate i).head? = some w) (hjw : H[j]'hj = w) :
    H.rotate i = H.rotate j := by
  have hpos : 0 < H.length := by omega
  have hmod : i % H.length < H.length := Nat.mod_lt _ hpos
  have hg : (H.rotate i).head? = H[(0 + i) % H.length]? := by
    rw [List.head?_eq_getElem?, List.getElem?_rotate hpos]
  rw [hg, Nat.zero_add, List.getElem?_eq_getElem hmod] at hhead
  have heq : H[i % H.length]'hmod = w := Option.some.inj hhead
  have hij : i % H.length = j := hnd.getElem_inj_iff.mp (heq.trans hjw.symm)
  rw [← List.rotate_mod H i, hij]

end PaperLib.PerfectGraph
end
