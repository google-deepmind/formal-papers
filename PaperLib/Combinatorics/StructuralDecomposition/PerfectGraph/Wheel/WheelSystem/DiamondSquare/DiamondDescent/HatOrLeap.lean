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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.TriangleCatching
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.ReflectionAntihole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.TriangleReflection
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.HoleAntiholeMeet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.OddEdgeCount.OddOrShortAntipath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ThreeCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondTruncation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CommonFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The hat and leap cases

Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `x₀, …, x_t` be a `Y`-diamond with `t ≥ 4`.
This file collects tools for the descent for diamonds. It defines the set `A_{t−3} ∪ V(R \ q)` for a
path `R` from `q`, and the property found in the first part of the proof: a vertex `q ∈ A_{t−2}`
adjacent to `x_t` and `x_{t−1}`, with a path `R` to `A_{t−3}` such that not both of them see that
set. It then handles the leap and hat cases for a hole through `z`, `x_t` and `x_{t−1}`.

## Main definitions

* `unionPathTail`: the set `A_{t−3} ∪ V(R \ q)`
* `IsCommonNeighbourPath`: the vertex `q` and the path `R`

## Main results

* `exists_wheel_of_leap`: the leap case
* `exists_wheel_of_hat`: the hat case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set `A ∪ V(R \ q)`, where `R` is a path whose first vertex is `q`. -/
@[expose] def unionPathTail (A3 : Set V) (R : List V) : Set V := A3 ∪ {v : V | v ∈ R.tail}

omit [Fintype V] [DecidableEq V] in
/-- Let `A` be connected and `R` a path from `q` to a vertex of `A` other than `q`. Then `A ∪ V(R \
q)` is connected. -/
theorem connectedSet_unionPathTail {G : SimpleGraph V} {A3 : Set V} (hA3 : ConnectedSet G A3)
    {R : List V} {q rn : V} (hR : IsPathFrom G R q rn) (hrn : rn ∈ A3) (hqrn : q ≠ rn) :
    ConnectedSet G (unionPathTail A3 R) := by
  classical
  have hlen : 2 ≤ R.length := by
    by_contra hcon
    have h1 : R.length = 1 := by
      have := path_length_pos hR.1
      omega
    have hhead : R.head? = some q := hR.2.1
    have hlast : R.getLast? = some rn := hR.2.2
    match R, h1 with
    | [a], _ =>
      simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
      exact hqrn (hhead.symm.trans hlast)
  have htail : IsPathList G R.tail := by
    have := isPathList_drop hR.1 (k := 1) (by omega)
    simpa using this
  have hrnmem : rn ∈ R.tail := by
    have hlast : R.getLast? = some rn := hR.2.2
    have hmem : rn ∈ R := mem_of_getLast?_eq_some hlast
    match R, hlen with
    | a :: rest, _ =>
      have hhead : a = q := by
        have := hR.2.1
        simpa using this
      rcases List.mem_cons.mp hmem with h | h
      · exact absurd (h.trans hhead) (Ne.symm hqrn)
      · simpa using h
  refine connectedSet_union hA3
    (connectedSet_setOf_mem_of_isPathList htail) ?_
  exact Or.inl ⟨rn, hrn, hrnmem⟩

omit [Fintype V] [DecidableEq V] in
/-- `q` has a neighbour in `V(R \ q)` when `R` is a path from `q` to some `rn ≠ q`. -/
theorem exists_adj_tail {G : SimpleGraph V} {R : List V} {q rn : V}
    (hR : IsPathFrom G R q rn) (hqrn : q ≠ rn) : ∃ s ∈ R.tail, G.Adj q s := by
  obtain ⟨hp, hh, hl⟩ := hR
  match R with
  | [] => exact absurd rfl hp.1
  | [a] =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      exact absurd (hh.symm.trans hl) hqrn
  | a :: b :: rest =>
      have ha : a = q := by simpa using hh
      refine ⟨b, by simp, ?_⟩
      have h2 : G.Adj ((a :: b :: rest)[0]) ((a :: b :: rest)[1]) :=
        path_adj_succ hp (i := 0) (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h2
      exact ha ▸ h2

/-- Equal indices give equal list entries. -/
theorem getElem_of_index_eq {W : Type*} (q : List W) {i j : ℕ} (h : i = j)
    (hi : i < q.length) (hj : j < q.length) : q[i]'hi = q[j]'hj := by
  subst h; rfl

/-- For a `Nodup` list, the rotation with a prescribed head is unique.  This is what turns
`IsLeapForHole`'s existential rotation into the concrete cut of the cycle. -/
private theorem rotate_eq_of_head {α : Type*} {L : List α} (hnd : L.Nodup)
    {i j : ℕ} (hj : j < L.length) {v : α}
    (hi : (L.rotate i).head? = some v) (hjv : L[j]'hj = v) :
    L.rotate i = L.rotate j := by
  have hpos : 0 < L.length := by omega
  have hlenr : (L.rotate i).length = L.length := List.length_rotate ..
  have hposr : 0 < (L.rotate i).length := by omega
  have hmod : (0 + i) % L.length < L.length := Nat.mod_lt _ hpos
  have hg : ((L.rotate i)[0]'hposr) = L[(0 + i) % L.length]'hmod := by
    simp only [List.getElem_rotate]
  have hhead : ((L.rotate i)[0]'hposr) = v := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hposr] at hi
    exact Option.some_injective _ hi
  have heq : L[(0 + i) % L.length]'hmod = L[j]'hj := by rw [← hg, hhead, hjv]
  have hidx : (0 + i) % L.length = j := (List.Nodup.getElem_inj_iff hnd).mp heq
  have hij : i % L.length = j := by simpa using hidx
  rw [← List.rotate_mod L i, hij]

private theorem getLast?_dropLast_getElem {α : Type*} (l : List α) (hl : 2 ≤ l.length) :
    l.dropLast.getLast? = some (l[l.length - 2]'(by omega)) := by
  have hd : l.dropLast.length = l.length - 1 := List.length_dropLast
  rw [List.getLast?_eq_getElem?,
    List.getElem?_eq_getElem (by omega : l.dropLast.length - 1 < l.dropLast.length)]
  congr 1
  rw [List.getElem_dropLast]
  exact getElem_of_index_eq l (by omega) (by omega) (by omega)

private theorem getLast?_dropLast_dropLast_getElem {α : Type*} (l : List α) (hl : 3 ≤ l.length) :
    l.dropLast.dropLast.getLast? = some (l[l.length - 3]'(by omega)) := by
  have hd : l.dropLast.length = l.length - 1 := List.length_dropLast
  rw [getLast?_dropLast_getElem l.dropLast (by omega)]
  congr 1
  rw [List.getElem_dropLast]
  exact getElem_of_index_eq l (by omega) (by omega) (by omega)

omit [Fintype V] [DecidableEq V] in
/-- A subset of a singleton has at most one element. -/
theorem ncard_le_one_of_subset_singleton [Finite V] {S : Set V} {w : V} (h : S ⊆ {w}) : S.ncard ≤
    1 := by
  have := Fintype.ofFinite V
  have := Set.ncard_le_ncard h (Set.finite_singleton w)
  simpa using this

omit [Fintype V] [DecidableEq V] in
/-- The three named vertices of a triangle written `{b₁,b₂,b₃}` are pairwise distinct. -/
private theorem triangle_ne {G : SimpleGraph V} {b₁ b₂ b₃ : V}
    (h : IsTriangle G ({b₁, b₂, b₃} : Set V)) : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ := by
  have hcard : ({b₁, b₂, b₃} : Set V).ncard = 3 := h.1
  have hne : ∀ u v w : V, ({u, v, w} : Set V).ncard = 3 → u ≠ v := by
    intro u v w hc he
    have hset : ({u, v, w} : Set V) = ({v, w} : Set V) := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, he]; tauto
    rw [hset] at hc
    have hle : ({v, w} : Set V).ncard ≤ 2 := by simpa using Set.ncard_insert_le v ({w} : Set V)
    omega
  refine ⟨hne b₁ b₂ b₃ hcard, hne b₁ b₃ b₂ ?_, hne b₂ b₃ b₁ ?_⟩
  · convert hcard using 2; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · convert hcard using 2; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

omit [DecidableEq V] [Fintype V] in
/-- From a reflection of the triangle `{a₁,a₂,a₃}`: two distinct vertices `u ≠ v` of the
triangle have *adjacent* partners `bu`, `bv` in the reflecting triangle. -/
theorem reflection_pair [Finite V] {G : SimpleGraph V} {a₁ a₂ a₃ b₁ b₂ b₃ : V}
    (h : IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃)
    {u v : V} (hu : u ∈ ({a₁, a₂, a₃} : Set V)) (hv : v ∈ ({a₁, a₂, a₃} : Set V))
    (huv : u ≠ v) :
    ∃ bu ∈ ({b₁, b₂, b₃} : Set V), ∃ bv ∈ ({b₁, b₂, b₃} : Set V),
      G.Adj u bu ∧ G.Adj v bv ∧ G.Adj bu bv := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hA, hB, hdisj, hiff⟩ := h
  obtain ⟨hb12, hb13, hb23⟩ := triangle_ne hB
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact ⟨b₁, by simp, b₂, by simp,
      (hiff _ (by simp) _ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩),
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      hB.2 _ (by simp) _ (by simp) hb12⟩
  · exact ⟨b₁, by simp, b₃, by simp,
      (hiff _ (by simp) _ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩),
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      hB.2 _ (by simp) _ (by simp) hb13⟩
  · exact ⟨b₂, by simp, b₁, by simp,
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      (hiff _ (by simp) _ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩),
      hB.2 _ (by simp) _ (by simp) (Ne.symm hb12)⟩
  · exact absurd rfl huv
  · exact ⟨b₂, by simp, b₃, by simp,
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      hB.2 _ (by simp) _ (by simp) hb23⟩
  · exact ⟨b₃, by simp, b₁, by simp,
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      (hiff _ (by simp) _ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩),
      hB.2 _ (by simp) _ (by simp) (Ne.symm hb13)⟩
  · exact ⟨b₃, by simp, b₂, by simp,
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
      (hiff _ (by simp) _ (by simp)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      hB.2 _ (by simp) _ (by simp) (Ne.symm hb23)⟩
  · exact absurd rfl huv

/-- The vertex `q ∈ A_{t−2}` is adjacent to `x_t` and `x_{t−1}`, and `R` is a path in `A_{t−2}` from
`q` to `rₙ ∈ A_{t−3}` such that not both `x_t` and `x_{t−1}` have neighbours in `A_{t−3} ∪ V(R \
q)`. -/
@[expose] def IsCommonNeighbourPath (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ)
    (q : V) (R : List V) (rn : V) : Prop :=
  q ∈ wheelSystemA G z A₀ x (t - 2) ∧ G.Adj q (x t) ∧ G.Adj q (x (t - 1)) ∧
  IsPathFrom G R q rn ∧ (∀ v ∈ R, v ∈ wheelSystemA G z A₀ x (t - 2)) ∧
  rn ∈ wheelSystemA G z A₀ x (t - 3) ∧
  ¬ ((∃ s ∈ unionPathTail (wheelSystemA G z A₀ x (t - 3)) R, G.Adj (x t) s) ∧
     (∃ s ∈ unionPathTail (wheelSystemA G z A₀ x (t - 3)) R, G.Adj (x (t - 1)) s))

omit [Fintype V] [DecidableEq V] in
/-- A vertex of a path other than its first vertex lies in the tail. -/
private theorem mem_tail_of_ne_head {G : SimpleGraph V} {L : List V} {u v : V}
    (hL : IsPathFrom G L u v) {w : V} (hw : w ∈ L) (hne : w ≠ u) : w ∈ L.tail := by
  obtain ⟨hp, hh, hl⟩ := hL
  cases L with
  | nil => exact absurd rfl hp.1
  | cons c rest =>
      have hc : c = u := by simpa using hh
      simp only [List.tail_cons]
      rcases List.mem_cons.mp hw with hq | hq
      · exact absurd (hq.trans hc) hne
      · exact hq

omit [Fintype V] [DecidableEq V] in
/-- Each vertex of a reflected triangle is adjacent to its partner. -/
private theorem reflection_partner {G : SimpleGraph V} {a₁ a₂ a₃ b₁ b₂ b₃ : V}
    (h : IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃)
    {u : V} (hu : u ∈ ({a₁, a₂, a₃} : Set V)) :
    ∃ bu ∈ ({b₁, b₂, b₃} : Set V), G.Adj u bu := by
  obtain ⟨hA, hB, hdisj, hcross⟩ := h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl
  · exact ⟨b₁, by simp, (hcross _ (by simp) _ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨b₂, by simp, (hcross _ (by simp) _ (by simp)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · exact ⟨b₃, by simp, (hcross _ (by simp) _ (by simp)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

omit [Fintype V] [DecidableEq V] in
/-- The first vertex of a path does not lie in its tail. -/
theorem head_notMem_tail {G : SimpleGraph V} {R : List V} {u v : V}
    (hR : IsPathFrom G R u v) : u ∉ R.tail := by
  obtain ⟨hp, hh, hl⟩ := hR
  cases R with
  | nil => simp
  | cons a rest =>
      have ha : a = u := by simpa using hh
      simp only [List.tail_cons]
      rw [← ha]
      exact (List.nodup_cons.mp (path_nodup hp)).1

omit [DecidableEq V] [Fintype V] in
/-- Given the odd leap path `W = a :: ((c1 :: Prest) ++ [b])` where `c1` is not adjacent to `z`,
`z` must be `Y`-complete. -/
private theorem vertexComplete_z_of_leap_path [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {c0 c1 : V} {Prest : List V} {a b : V}
    (haX : a ∈ wheelSystemX x (t - 2)) (hbX : b ∈ wheelSystemX x (t - 2))
    (hnabG : ¬ G.Adj a b) (hW : IsPathFrom G (a :: ((c1 :: Prest) ++ [b])) a b)
    (hWodd : Odd (pathLength (a :: ((c1 :: Prest) ++ [b]))))
    (hWlen5 : 5 ≤ pathLength (a :: ((c1 :: Prest) ++ [b])))
    (hWmem : ∀ v ∈ (a :: ((c1 :: Prest) ++ [b])), v = a ∨ v ∈ (c1 :: Prest) ∨ v = b)
    (hXanti : AnticonnectedSet G (Y ∪ {x t}))
    (hxtW : x t ∉ (a :: ((c1 :: Prest) ++ [b])))
    (hYW : ∀ y ∈ Y, y ∉ (a :: ((c1 :: Prest) ++ [b])))
    (hzP : z ∉ c0 :: c1 :: Prest) (hzc1n : ¬ G.Adj z c1)
    (hcomplW : ∀ w ∈ (a :: ((c1 :: Prest) ++ [b])),
      VertexComplete G w (Y ∪ {x t}) → w = a ∨ w = b ∨ w = c1) :
    VertexComplete G z Y := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hws, _, _, ⟨hzY, _⟩, hVC, _, _, hXc, _⟩ := id hd
  have ⟨_, _, hout, _, _, _, hzadj⟩ := hws
  obtain ⟨ja, hja, haje⟩ := id haX
  obtain ⟨jb, hjb, hbje⟩ := id hbX
  have haxt : G.Adj a (x t) := (hXc a haX).symm
  have hbxt : G.Adj b (x t) := (hXc b hbX).symm
  have hanez : a ≠ z := haje ▸ (hout ja (by omega)).2
  have hbnez : b ≠ z := hbje ▸ (hout jb (by omega)).2
  by_contra hznc
  have hzne : z ∉ (Y ∪ {x t}) := by
    rintro (h | h)
    · exact hzY h
    · rw [Set.mem_singleton_iff] at h; exact (hout t le_rfl).2 h.symm
  have hX'anti : AnticonnectedSet G (Y ∪ {x t, z}) := by
    have h2 := anticonnectedSet_union_singleton_of_not_complete hXanti hzne
      (fun hcon => hznc fun y hy => hcon y (Or.inl hy))
    have hset : (Y ∪ {x t}) ∪ {z} = Y ∪ {x t, z} := by
      ext v; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset] at h2
  have hX'P : (Y ∪ {x t, z}) ⊆ {v : V | v ∈ (a :: ((c1 :: Prest) ++ [b]))}ᶜ := by
    rintro v (hv | hv | hv) hm
    · exact hYW v hv hm
    · exact hxtW (hv ▸ hm)
    · rw [Set.mem_singleton_iff] at hv
      rcases hWmem _ hm with h | h | h
      · exact hanez (hv ▸ h.symm)
      · exact hzP (List.mem_cons_of_mem _ (hv ▸ h))
      · exact hbnez (hv ▸ h.symm)
  have haC' : VertexComplete G a (Y ∪ {x t, z}) := by
    rintro w (hw | hw | hw)
    · exact haje ▸ hVC ja (by omega) w hw
    · exact hw ▸ haxt
    · rw [Set.mem_singleton_iff] at hw; rw [hw, haje]; exact (hzadj ja (by omega)).symm
  have hbC' : VertexComplete G b (Y ∪ {x t, z}) := by
    rintro w (hw | hw | hw)
    · exact hbje ▸ hVC jb (by omega) w hw
    · exact hw ▸ hbxt
    · rw [Set.mem_singleton_iff] at hw; rw [hw, hbje]; exact (hzadj jb (by omega)).symm
  rcases complete_edge_or_short_of_odd_path G hF5
      (a :: ((c1 :: Prest) ++ [b])) a b hW hWodd (Y ∪ {x t, z}) hX'P hX'anti haC' hbC'
    with ⟨u, hu, v, hv, huv, huc, hvc⟩ | hlen3
  · have hmono : ∀ w, VertexComplete G w (Y ∪ {x t, z}) → VertexComplete G w (Y ∪ {x t}) := by
      rintro w hwc s (hs | hs)
      · exact hwc s (Or.inl hs)
      · rw [Set.mem_singleton_iff] at hs; exact hwc s (Or.inr (Or.inl hs))
    have hnc1 : ∀ w, w = c1 → ¬ VertexComplete G w (Y ∪ {x t, z}) := by
      rintro w rfl hcon; exact hzc1n (hcon z (Or.inr (Or.inr rfl))).symm
    rcases hcomplW u hu (hmono u huc) with rfl | rfl | hu' <;>
      rcases hcomplW v hv (hmono v hvc) with rfl | rfl | hv'
    · exact G.irrefl huv
    · exact hnabG huv
    · exact hnc1 v hv' hvc
    · exact hnabG huv.symm
    · exact G.irrefl huv
    · exact hnc1 v hv' hvc
    · exact hnc1 u hu' huc
    · exact hnc1 u hu' huc
    · exact hnc1 u hu' huc
  · exact absurd hlen3.1 (by omega)

omit [DecidableEq V] [Fintype V] in
/-- On the odd path `W = a :: (c1 :: Prest ++ [b])` obtained from a leap, both `c1` and `z` must be
`Y`-complete. -/
private theorem vertexComplete_c1_and_z_of_leap [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {F : Set V} (hFsub : F ⊆ wheelSystemA G z A₀ x (t - 2))
    {c0 c1 : V} {Prest : List V} (hP : IsPathFrom G (c0 :: c1 :: Prest) (x t) (x (t - 1)))
    (hc0 : c0 = x t) (hPint : ∀ v ∈ interior (c0 :: c1 :: Prest), v ∈ F)
    (hPeven : Even (pathLength (c0 :: c1 :: Prest))) (hPlen : 4 ≤ pathLength (c0 :: c1 :: Prest))
    {a b : V} (haX : a ∈ wheelSystemX x (t - 2)) (hbX : b ∈ wheelSystemX x (t - 2))
    (hnabG : ¬ G.Adj a b) (hW : IsPathFrom G (a :: ((c1 :: Prest) ++ [b])) a b)
    (hPmem : ∀ w ∈ c0 :: c1 :: Prest, w = x t ∨ w = x (t - 1) ∨ w ∈ F)
    (hzP : z ∉ c0 :: c1 :: Prest) :
    VertexComplete G c1 Y ∧ VertexComplete G z Y := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨_, _, hYanti, ⟨_, hxY⟩, hVC, hnVC, _, hXc, _⟩ := id hd
  obtain ⟨ja, hja, haje⟩ := id haX
  obtain ⟨jb, hjb, hbje⟩ := id hbX
  have haxt : G.Adj a (x t) := (hXc a haX).symm
  have hbxt : G.Adj b (x t) := (hXc b hbX).symm
  have hanext : a ≠ x t := fun h => G.irrefl (h ▸ haxt)
  have hbnext : b ≠ x t := fun h => G.irrefl (h ▸ hbxt)
  have hnd : (c0 :: c1 :: Prest).Nodup := path_nodup hP.1
  have hPl : (c0 :: c1 :: Prest).length = pathLength (c0 :: c1 :: Prest) + 1 :=
    length_eq_pathLength_add_one hP.1
  have hYF : ∀ y ∈ Y, y ∉ F := fun y hy hm =>
    not_mem_wheelSystemA_of_mem_hub hVC (by omega : t - 2 < t) hy (hFsub hm)
  have hWlen : (a :: ((c1 :: Prest) ++ [b])).length = (c0 :: c1 :: Prest).length + 1 := by simp
  have hWodd : Odd (pathLength (a :: ((c1 :: Prest) ++ [b]))) := by
    have h1 := pathLength.eq_1 (a :: ((c1 :: Prest) ++ [b]))
    obtain ⟨k, hk⟩ := hPeven
    exact ⟨k, by omega⟩
  have hWlen5 : 5 ≤ pathLength (a :: ((c1 :: Prest) ++ [b])) := by
    have h1 := pathLength.eq_1 (a :: ((c1 :: Prest) ++ [b])); omega
  have hWmem : ∀ v ∈ (a :: ((c1 :: Prest) ++ [b])), v = a ∨ v ∈ (c1 :: Prest) ∨ v = b := by
    intro v hv
    rcases List.mem_cons.mp hv with h | h
    · exact Or.inl h
    · rcases List.mem_append.mp h with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (by simpa using h'))
  have hXanti : AnticonnectedSet G (Y ∪ {x t}) :=
    anticonnectedSet_union_singleton_of_not_complete hYanti (hxY t le_rfl) hnVC
  have hxtW : x t ∉ (a :: ((c1 :: Prest) ++ [b])) := fun hm => by
    rcases hWmem _ hm with h | h | h
    · exact hanext h.symm
    · exact (List.nodup_cons.mp hnd).1 (hc0 ▸ h)
    · exact hbnext h.symm
  have hYW : ∀ y ∈ Y, y ∉ (a :: ((c1 :: Prest) ++ [b])) := fun y hy hm => by
    rcases hWmem _ hm with h | h | h
    · exact hxY ja (by omega) (by rw [← haje, ← h]; exact hy)
    · rcases hPmem y (List.mem_cons_of_mem _ h) with h' | h' | h'
      · exact hxY t le_rfl (h' ▸ hy)
      · exact hxY (t - 1) (by omega) (h' ▸ hy)
      · exact hYF y hy h'
    · exact hxY jb (by omega) (by rw [← hbje, ← h]; exact hy)
  have hXP : (Y ∪ {x t}) ⊆ {v : V | v ∈ (a :: ((c1 :: Prest) ++ [b]))}ᶜ := by
    rintro v (hv | hv) hm
    · exact hYW v hv hm
    · rw [Set.mem_singleton_iff] at hv; exact hxtW (hv ▸ hm)
  have haC : VertexComplete G a (Y ∪ {x t}) := by
    rintro w (hw | hw)
    · rw [haje]; exact hVC ja (by omega) w hw
    · rw [Set.mem_singleton_iff] at hw; rw [hw]; exact haxt
  have hbC : VertexComplete G b (Y ∪ {x t}) := by
    rintro w (hw | hw)
    · rw [hbje]; exact hVC jb (by omega) w hw
    · rw [Set.mem_singleton_iff] at hw; rw [hw]; exact hbxt
  have hcomplW : ∀ w ∈ (a :: ((c1 :: Prest) ++ [b])),
      VertexComplete G w (Y ∪ {x t}) → w = a ∨ w = b ∨ w = c1 := by
    intro w hw hwc
    have hwxt : G.Adj w (x t) := hwc (x t) (Or.inr rfl)
    rcases hWmem w hw with h | h | h
    · exact Or.inl h
    · rcases List.mem_cons.mp h with h' | h'
      · exact Or.inr (Or.inr h')
      · exfalso
        obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem h'
        refine path_not_adj_of_gap hP.1 (i := 0) (j := k + 2)
          (by simp only [List.length_cons]; omega) (by simp only [List.length_cons] at hk ⊢; omega)
          (by omega) (by omega) ?_
        rw [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_cons_succ, hkv, hc0]
        exact hwxt.symm
    · exact Or.inr (Or.inl h)
  have hc1c : VertexComplete G c1 (Y ∪ {x t}) := by
    rcases complete_edge_or_short_of_odd_path G hF5
        (a :: ((c1 :: Prest) ++ [b])) a b hW hWodd (Y ∪ {x t}) hXP hXanti haC hbC
      with ⟨u, hu, v, hv, huv, huc, hvc⟩ | hlen3
    · by_cases hu1 : u = c1
      · exact hu1 ▸ huc
      by_cases hv1 : v = c1
      · exact hv1 ▸ hvc
      exfalso
      rcases hcomplW u hu huc with rfl | rfl | hu' <;>
        rcases hcomplW v hv hvc with rfl | rfl | hv' <;>
        first | exact G.irrefl huv | exact hnabG huv | exact hnabG huv.symm
              | exact hu1 hu' | exact hv1 hv'
    · exact absurd hlen3.1 (by omega)
  have hc1F : c1 ∈ F := hPint _ (getElem_mem_interior hP.1 (k := 1)
    (by omega) (by omega) (by omega))
  have hzc1n : ¬ G.Adj z c1 := wheelSystemA_no_nbr (hFsub hc1F)
  have hzYC : VertexComplete G z Y :=
    vertexComplete_z_of_leap_path hF5 hd ht haX hbX hnabG hW hWodd hWlen5 hWmem hXanti hxtW hYW
      hzP hzc1n hcomplW
  exact ⟨fun y hy => hc1c y (Or.inl hy), hzYC⟩

omit [DecidableEq V] [Fintype V] in
/-- Builds the wheel `z :: a :: c1 :: Prest` with hub `Y` once `c1` and `z` are `Y`-complete. -/
private theorem wheel_of_leap_c1_z [Finite V] {G : SimpleGraph V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {F : Set V} (hFsub : F ⊆ wheelSystemA G z A₀ x (t - 2))
    {c0 c1 : V} {Prest : List V} (hP : IsPathFrom G (c0 :: c1 :: Prest) (x t) (x (t - 1)))
    (hc0 : c0 = x t) (hPint : ∀ v ∈ interior (c0 :: c1 :: Prest), v ∈ F)
    (hPrest3 : 3 ≤ Prest.length) (hPr : IsPathFrom G (c1 :: Prest) c1 (x (t - 1)))
    {a : V} (haX : a ∈ wheelSystemX x (t - 2)) (hac1 : G.Adj a c1)
    (haP' : a ∉ c1 :: Prest) (hsother : ∀ v ∈ c1 :: Prest, v ≠ c1 → ¬ G.Adj a v)
    (hPmem : ∀ w ∈ c0 :: c1 :: Prest, w = x t ∨ w = x (t - 1) ∨ w ∈ F)
    (hzP : z ∉ c0 :: c1 :: Prest) (hc1Y : VertexComplete G c1 Y) (hzYC : VertexComplete G z Y) :
    IsWheel G (z :: (a :: (c1 :: Prest))) Y := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hws, hYne, hYanti, ⟨hzY, hxY⟩, hVC, _, _, _, _⟩ := id hd
  have ⟨_, hinj, hout, _, _, _, hzadj⟩ := hws
  obtain ⟨ja, hja, haje⟩ := id haX
  have hanez : a ≠ z := haje ▸ (hout ja (by omega)).2
  have hnd : (c0 :: c1 :: Prest).Nodup := path_nodup hP.1
  have hzFnadj : ∀ v ∈ F, ¬ G.Adj z v := fun v hv => wheelSystemA_no_nbr (hFsub hv)
  have hYF : ∀ y ∈ Y, y ∉ F := fun y hy hm =>
    not_mem_wheelSystemA_of_mem_hub hVC (by omega : t - 2 < t) hy (hFsub hm)
  have hac1path : IsPathFrom G (a :: (c1 :: Prest)) a (x (t - 1)) :=
    isPathFrom_cons hPr hac1 haP' hsother
  have hza : G.Adj z a := haje ▸ hzadj ja (by omega)
  have hzW' : z ∉ (a :: (c1 :: Prest)) := fun hm => by
    rcases List.mem_cons.mp hm with h | h
    · exact hanez h.symm
    · exact hzP (List.mem_cons_of_mem _ h)
  have hzint : ∀ v ∈ interior (a :: (c1 :: Prest)), ¬ G.Adj z v := by
    intro v hv
    obtain ⟨hvm, hva, hvx1⟩ := (mem_interior_iff_of_pathFrom hac1path).mp hv
    have hvin : v ∈ (c1 :: Prest) := (List.mem_cons.mp hvm).resolve_left hva
    have hvxt : v ≠ x t := fun h => (List.nodup_cons.mp hnd).1 (by rw [hc0, ← h]; exact hvin)
    exact hzFnadj v (hPint v ((mem_interior_iff_of_pathFrom hP).mpr
      ⟨List.mem_cons_of_mem _ hvin, hvxt, hvx1⟩))
  have hC1hole : IsHoleList G (z :: (a :: (c1 :: Prest))) := by
    refine isHoleList_of_path_add_vertex hac1path ?_ hza (hzadj (t - 1) (by omega)) hzW' hzint
    have h1 := pathLength.eq_1 (a :: (c1 :: Prest))
    simp only [List.length_cons] at h1 ⊢
    omega
  have haY : VertexComplete G a Y := haje ▸ hVC ja (by omega)
  have hx1Y : VertexComplete G (x (t - 1)) Y := hVC (t - 1) (by omega)
  have hC1Y : ∀ w ∈ (z :: (a :: (c1 :: Prest))), w ∉ Y := fun w hw hwY => by
    rcases List.mem_cons.mp hw with rfl | h
    · exact hzY hwY
    · rcases List.mem_cons.mp h with rfl | h'
      · exact hxY ja (by omega) (haje ▸ hwY)
      · rcases hPmem w (List.mem_cons_of_mem _ h') with rfl | rfl | h''
        · exact hxY t le_rfl hwY
        · exact hxY (t - 1) (by omega) hwY
        · exact hYF w hwY h''
  have hC1len : 6 ≤ holeLength (z :: (a :: (c1 :: Prest))) := by
    simp only [holeLength, List.length_cons]; omega
  have hax1 : a ≠ x (t - 1) := fun h => by
    have := hinj ja (by omega) (t - 1) (by omega) (haje.symm.trans h); omega
  have hzc1ne : z ≠ c1 := fun h => hzP (by rw [h]; simp)
  have h3 : 3 ≤ yEdgeCount G Y (z :: (a :: (c1 :: Prest))) := by
    rw [yEdgeCount_def]
    have hsub : ({s(z, a), s(a, c1), s(x (t - 1), z)} : Set (Sym2 V)) ⊆
        {e : Sym2 V | ∃ u ∈ (z :: (a :: (c1 :: Prest))), ∃ v ∈ (z :: (a :: (c1 :: Prest))),
          e = s(u, v) ∧ EdgeComplete G Y u v} := by
      rintro e (rfl | rfl | rfl)
      · exact ⟨z, by simp, a, by simp, rfl, hza, hzYC, haY⟩
      · exact ⟨a, by simp, c1, by simp, rfl, hac1, haY, hc1Y⟩
      · exact ⟨x (t - 1), List.mem_cons_of_mem _ (isPathFrom_ends_mem hac1path).2, z, by simp,
          rfl, (hzadj (t - 1) (by omega)).symm, hx1Y, hzYC⟩
    have hcard : ({s(z, a), s(a, c1), s(x (t - 1), z)} : Set (Sym2 V)).ncard = 3 := by
      refine Set.ncard_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩
      · simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
        exact ⟨fun h => absurd h hanez.symm, fun h => absurd h hzc1ne⟩
      · simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
        exact ⟨fun _ => hanez, fun _ => hax1⟩
      · simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
        exact ⟨fun h => absurd h hax1, fun h => absurd h hanez⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  exact isWheel_of_three_yEdges hC1hole hC1len hYne hYanti hC1Y h3

omit [DecidableEq V] [Fintype V] in
/-- Extracts the extended path `a :: ((c1 :: Prest) ++ [b])` and its non-adjacency data from a leap
`(a, b)` for `z :: P` at the edge `z - x_t`. -/
private theorem leap_path_from_hole [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} {Y : Set V} (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {F : Set V} (hFsub : F ⊆ wheelSystemA G z A₀ x (t - 2))
    {P : List V} (hP : IsPathFrom G P (x t) (x (t - 1))) (hPlen : 4 ≤ pathLength P)
    (hCh : IsHoleList G (z :: P))
    (hPmem : ∀ w ∈ P, w = x t ∨ w = x (t - 1) ∨ w ∈ F)
    {a b : V} (haX : a ∈ wheelSystemX x (t - 2)) (hbX : b ∈ wheelSystemX x (t - 2))
    (hl : IsLeapForHole G (z :: P) z (x t) a b) :
    ∃ (c0 c1 : V) (Prest : List V) (_ : P = c0 :: c1 :: Prest),
      c0 = x t ∧ 3 ≤ Prest.length ∧ ¬ G.Adj a b ∧
      IsPathFrom G (c1 :: Prest) c1 (x (t - 1)) ∧ G.Adj a c1 ∧
      a ∉ c1 :: Prest ∧ (∀ v ∈ c1 :: Prest, v ≠ c1 → ¬ G.Adj a v) ∧
      IsPathFrom G (a :: ((c1 :: Prest) ++ [b])) a b := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hws, _, _, _, _, _, _, hXc, _⟩ := id hd
  have ⟨_, hinj, hout, _, _, _, _⟩ := hws
  have hCnd : (z :: P).Nodup := hole_nodup hCh
  have hPl : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.1
  have hCl : (z :: P).length = P.length + 1 := by simp
  have hP0 : P[0]'(by omega) = x t := getElem_zero_of_head? hP.2.1 (by omega)
  have hC1 : (z :: P)[1]'(by omega) = x t := by simp only [List.getElem_cons_succ]; exact hP0
  have hPlast : P[P.length - 1]'(by omega) = x (t - 1) := getElem_last_of_getLast? hP.2.2 (by omega)
  obtain ⟨ja, hja, haje⟩ := id haX
  obtain ⟨jb, hjb, hbje⟩ := id hbX
  have hanez : a ≠ z := haje ▸ (hout ja (by omega)).2
  have hbnez : b ≠ z := hbje ▸ (hout jb (by omega)).2
  have hanext : a ≠ x t := fun h => G.irrefl (h ▸ (hXc a haX).symm)
  have hbnext : b ≠ x t := fun h => G.irrefl (h ▸ (hXc b hbX).symm)
  have hxjF : ∀ j ≤ t, x j ∉ F := fun j hj hm => x_notMem_wheelSystemA hws hj (hFsub hm)
  obtain ⟨-, i, hhead, _, hlp⟩ := hl
  have hrot : (z :: P).rotate i = P ++ [z] := by
    rw [rotate_eq_of_head hCnd (j := 1) (by omega) hhead hC1]
    simp [List.rotate_cons_succ]
  rw [hrot] at hlp
  obtain ⟨_, _, hab, hnab, hA, hB⟩ := hlp
  have hLen : (P ++ [z]).length = P.length + 1 := by simp
  have hdel : ∀ (w u : V), w ≠ z → w ≠ x t →
      ((G.deleteEdges {s(z, x t)}).Adj w u ↔ G.Adj w u) := fun w u hwz hwx => by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or, not_and]
    exact ⟨fun hh => absurd hh hwz, fun hh => absurd hh hwx⟩
  have hAP : ∀ (k : ℕ) (hk : k < P.length), G.Adj a (P[k]'hk) ↔ (k = 0 ∨ k = 1) := by
    intro k hk
    have h := hA k (by omega)
    rw [List.getElem_append_left hk, hdel a _ hanez hanext] at h
    rw [h]; constructor <;> [rintro (h1 | h1 | h1); rintro (h1 | h1)] <;> omega
  have hBP : ∀ (k : ℕ) (hk : k < P.length),
      G.Adj b (P[k]'hk) ↔ (k = 0 ∨ k = P.length - 1) := by
    intro k hk
    have h := hB k (by omega)
    rw [List.getElem_append_left hk, hdel b _ hbnez hbnext] at h
    rw [h]; constructor <;> [rintro (h1 | h1 | h1); rintro (h1 | h1)] <;> omega
  have hnabG : ¬ G.Adj a b := fun h => hnab ((hdel a b hanez hanext).mpr h)
  obtain ⟨c0, c1, Prest, rfl⟩ : ∃ c0 c1 Prest, P = c0 :: c1 :: Prest := by
    match P, (by omega : 2 ≤ P.length) with
    | c0 :: c1 :: rest, _ => exact ⟨c0, c1, rest, rfl⟩
  have hPrest3 : 3 ≤ Prest.length := by
    have h1 : (c0 :: c1 :: Prest).length = Prest.length + 2 := by simp
    omega
  have hPr : IsPathFrom G (c1 :: Prest) c1 (x (t - 1)) :=
    ⟨by simpa using isPathList_drop hP.1 (k := 1) (by simp only [List.length_cons]; omega),
      rfl, by simpa using hP.2.2⟩
  have hac1 : G.Adj a c1 := by
    have h := (hAP 1 (by simp only [List.length_cons]; omega)).mpr (Or.inr rfl)
    simpa using h
  have hbx1 : G.Adj b (x (t - 1)) := by
    have h := (hBP ((c0 :: c1 :: Prest).length - 1) (by simp only [List.length_cons]; omega)).mpr
      (Or.inr rfl)
    rwa [hPlast] at h
  have hsother : ∀ v ∈ (c1 :: Prest), v ≠ c1 → ¬ G.Adj a v := by
    intro v hv hvne hadj
    have hvP : v ∈ Prest := (List.mem_cons.mp hv).resolve_left hvne
    obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hvP
    have h := (hAP (k + 2) (by simp only [List.length_cons] at hk ⊢; omega)).mp (by simpa [hkv])
    omega
  have hbnadj : ∀ v ∈ (c1 :: Prest), v ≠ x (t - 1) → ¬ G.Adj b v := by
    intro v hv hvne hadj
    obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hv
    have hk1 : k + 1 < (c0 :: c1 :: Prest).length := by
      simp only [List.length_cons] at hk ⊢; omega
    rcases (hBP (k + 1) hk1).mp (by simpa [hkv]) with h | h
    · omega
    · exact hvne (by
        rw [← hkv]; exact (getElem_of_index_eq _ h hk1 (by omega)).trans hPlast)
  have haP' : a ∉ (c1 :: Prest) := fun hm => by
    rcases hPmem a (List.mem_cons_of_mem _ hm) with h | h | h
    · exact hanext h
    · have := hinj ja (by omega) (t - 1) (by omega) (haje.symm.trans h); omega
    · exact hxjF ja (by omega) (haje ▸ h)
  have hbP' : b ∉ (c1 :: Prest) := fun hm => by
    rcases hPmem b (List.mem_cons_of_mem _ hm) with h | h | h
    · exact hbnext h
    · have := hinj jb (by omega) (t - 1) (by omega) (hbje.symm.trans h); omega
    · exact hxjF jb (by omega) (hbje ▸ h)
  exact ⟨c0, c1, Prest, rfl, hP0, hPrest3, hnabG, hPr, hac1, haP', hsother,
    isPathFrom_cons_concat hPr hac1 hbx1 hnabG hab haP' hbP' hsother hbnadj⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `x₀, …, x_t` be a `Y`-diamond with `t ≥
4`. Let `F ⊆ A_{t−2}` be connected, and let `P` be an even path from `x_t` to `x_{t−1}` of length at
least four with interior in `F`, such that `z-P` is a hole. If two vertices of `X_{t−2}` form a leap
for this hole at the edge `zx_t`, then `z` is `Y`-complete and there is a wheel with hub `Y`. -/
theorem exists_wheel_of_leap [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {F : Set V}
    (hFsub : F ⊆ wheelSystemA G z A₀ x (t - 2))
    (P : List V) (hP : IsPathFrom G P (x t) (x (t - 1)))
    (hPint : ∀ v ∈ interior P, v ∈ F) (hPeven : Even (pathLength P))
    (hPlen : 4 ≤ pathLength P) (hCh : IsHoleList G (z :: P))
    (a : V) (haX : a ∈ wheelSystemX x (t - 2))
    (b : V) (hbX : b ∈ wheelSystemX x (t - 2))
    (hleap : IsLeapForHole G (z :: P) z (x t) a b ∨
      IsLeapForHole G (z :: P) (x t) z a b) :
    VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hF5, _⟩, _⟩ := hG
  obtain ⟨hws, _, _, _, _, _, _, hXc, _⟩ := id hd
  have ⟨_, _, hout, _, _, _, _⟩ := hws
  have hCnd : (z :: P).Nodup := hole_nodup hCh
  have hPl : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.1
  have hCl : (z :: P).length = P.length + 1 := by simp
  have hP0 : P[0]'(by omega) = x t := getElem_zero_of_head? hP.2.1 (by omega)
  have hC0 : (z :: P)[0]'(by omega) = z := rfl
  have hC1 : (z :: P)[1]'(by omega) = x t := by simp only [List.getElem_cons_succ]; exact hP0
  have hbxt : G.Adj b (x t) := (hXc b hbX).symm
  obtain ⟨jb, hjb, hbje⟩ := id hbX
  have hbnez : b ≠ z := hbje ▸ (hout jb (by omega)).2
  have hbnext : b ≠ x t := fun h => G.irrefl (h ▸ hbxt)
  have hPmem : ∀ w ∈ P, w = x t ∨ w = x (t - 1) ∨ w ∈ F := by
    intro w hw
    by_cases h1 : w = x t
    · exact Or.inl h1
    by_cases h2 : w = x (t - 1)
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hPint w ((mem_interior_iff_of_pathFrom hP).mpr ⟨hw, h1, h2⟩)))
  have hzF : z ∉ F := fun hm => z_notMem_wheelSystemA_of_le hws (by omega : t - 2 ≤ t) (hFsub hm)
  have hzP : z ∉ P := fun hm => by
    rcases hPmem z hm with h | h | h
    · exact (hout t le_rfl).2 h.symm
    · exact (hout (t - 1) (by omega)).2 h.symm
    · exact hzF h
  rcases hleap with hl | hl
  · obtain ⟨c0, c1, Prest, rfl, hc0, hPrest3, hnabG, hPr, hac1, haP', hsother, hW⟩ :=
      leap_path_from_hole hd ht hFsub hP hPlen hCh hPmem haX hbX hl
    obtain ⟨hc1Y, hzYC⟩ := vertexComplete_c1_and_z_of_leap hF5 hd ht hFsub hP hc0 hPint hPeven
      hPlen haX hbX hnabG hW hPmem hzP
    exact ⟨hzYC, z :: (a :: (c1 :: Prest)),
      wheel_of_leap_c1_z hd ht hFsub hP hc0 hPint hPrest3 hPr haX hac1 haP' hsother hPmem hzP
        hc1Y hzYC⟩
  · -- impossible: `b ∈ X_{t−2}` is adjacent to `x_t`, which sits at position `1` of `z :: P`
    exfalso
    obtain ⟨-, i, hhead, _, hlp⟩ := hl
    have hrot : (z :: P).rotate i = z :: P := by
      simpa using rotate_eq_of_head hCnd (j := 0) (by omega) hhead hC0
    rw [hrot] at hlp
    obtain ⟨_, _, _, _, _, hB⟩ := hlp
    have h1 : (1 : ℕ) < (z :: P).length := by omega
    have hbadj : (G.deleteEdges {s(x t, z)}).Adj b ((z :: P)[1]'h1) := by
      rw [hC1, SimpleGraph.deleteEdges_adj]
      refine ⟨hbxt, ?_⟩
      simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or, not_and]
      exact ⟨fun h => absurd h hbnext, fun h => absurd h hbnez⟩
    have := (hB 1 h1).mp hbadj
    omega

omit [DecidableEq V] [Fintype V] in
/-- Takes `i` to be the largest index on `S` where `x_t` is adjacent to `S[i]`, and shows that
`P' = x_t :: S.drop i` is an even path of length at least four from `x_t` to `x_{t−1}` whose
interior lies in `F`. -/
private theorem hat_endgame_subpath [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {F : Set V} (hFsub : F ⊆ wheelSystemA G z A₀ x (t - 2))
    {h : V} {S : List V} (hS : IsPathFrom G S h (x (t - 1)))
    (hSint : ∀ v ∈ interior S, v ∈ F)
    (hSmem : ∀ v ∈ S, v = h ∨ v = x (t - 1) ∨ v ∈ F) (hzS : z ∉ S) (hxtS : x t ∉ S)
    {f : V} (hfint : f ∈ interior S) (hfxt : G.Adj f (x t))
    (hnocommon : ¬ ∃ g ∈ F, G.Adj (x t) g ∧ G.Adj (x (t - 1)) g) :
    ∃ i : ℕ, 0 < i ∧ i + 2 ≤ S.length ∧
      IsPathFrom G (x t :: S.drop i) (x t) (x (t - 1)) ∧
      (∀ w ∈ interior (x t :: S.drop i), w ∈ F) ∧
      Even (pathLength (x t :: S.drop i)) ∧
      4 ≤ pathLength (x t :: S.drop i) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hws, _, _, _, _, _, _, _, _⟩ := id hd
  have ⟨_, _, _, _, _, _, hzadj⟩ := hws
  have hzFnadj : ∀ v ∈ F, ¬ G.Adj z v := fun v hv => wheelSystemA_no_nbr (hFsub hv)
  have hxtx1nadj : ¬ G.Adj (x t) (x (t - 1)) := ydiamond_top_nonadj hd
  have hSpos : 0 < S.length := path_length_pos hS.1
  have hSlast : S[S.length - 1]'(by omega) = x (t - 1) := getElem_last_of_getLast? hS.2.2 (by omega)
  have hS0 : S[0]'(by omega) = h := getElem_zero_of_head? hS.2.1 (by omega)
  obtain ⟨kf, hkf, hkf1, hkf2, hkfe⟩ := exists_getElem_of_mem_interior hS.1 hfint
  have hQkf : ∃ hk : kf < S.length, G.Adj (x t) (S[kf]'hk) := ⟨hkf, hkfe ▸ hfxt.symm⟩
  have hQi := Nat.findGreatest_spec (P := fun k => ∃ hk : k < S.length, G.Adj (x t) (S[k]'hk))
    (m := kf) (n := S.length - 1) (by omega) hQkf
  have hile := Nat.findGreatest_le (P := fun k => ∃ hk : k < S.length, G.Adj (x t) (S[k]'hk))
    (S.length - 1)
  have hkfi : kf ≤ Nat.findGreatest (fun k => ∃ hk : k < S.length, G.Adj (x t) (S[k]'hk))
      (S.length - 1) := Nat.le_findGreatest (by omega) hQkf
  obtain ⟨hilt, hiadj⟩ := hQi
  set i : ℕ := Nat.findGreatest (fun k => ∃ hk : k < S.length, G.Adj (x t) (S[k]'hk)) (S.length - 1)
  have hinex1 : i ≠ S.length - 1 := fun he => by
    have heq : S[i]'hilt = x (t - 1) := (getElem_of_index_eq S he hilt (by omega)).trans hSlast
    exact hxtx1nadj (heq ▸ hiadj)
  have hi2 : i + 2 ≤ S.length := by omega
  have hi1 : 0 < i := by omega
  have huadj : ∀ (k : ℕ) (hk : k < S.length), i ≤ k → (G.Adj (x t) (S[k]'hk) ↔ k = i) := by
    intro k hk hik
    constructor
    · intro hadj; by_contra hne
      exact Nat.findGreatest_is_greatest (P := fun k => ∃ hk : k < S.length,
        G.Adj (x t) (S[k]'hk)) (k := k) (n := S.length - 1) (by omega) (by omega) ⟨hk, hadj⟩
    · intro he; rw [getElem_of_index_eq S he hk hilt]; exact hiadj
  have hPP : IsHoleList G (z :: x t :: S.drop i) :=
    isHoleList_cons_cons_drop hS hSint hzFnadj (hzadj (t - 1) (by omega))
      (hzadj t le_rfl) hzS hxtS hi1 hi2 huadj
  have hslice : (S.drop i).take (S.length - 1 - i + 1) = S.drop i :=
    List.take_of_length_le (by simp only [List.length_drop]; omega)
  have hdp : IsPathFrom G (S.drop i) (S[i]'hilt) (x (t - 1)) := by
    have hq := isPathFrom_slice hS.1 (i := i) (j := S.length - 1) (by omega) (by omega)
    rwa [hslice, hSlast] at hq
  have hdropmem : ∀ w ∈ S.drop i, ∃ (k : ℕ) (hk : k < S.length), i ≤ k ∧ S[k]'hk = w := by
    intro w hw
    obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem hw
    simp only [List.length_drop] at hk
    exact ⟨i + k, by omega, by omega, by rw [← hkw]; simp [List.getElem_drop]⟩
  have hP' : IsPathFrom G (x t :: S.drop i) (x t) (x (t - 1)) := by
    refine isPathFrom_cons hdp hiadj (fun hm => hxtS (List.mem_of_mem_drop hm)) ?_
    intro w hw hne hadj
    obtain ⟨k, hk, hik, hkw⟩ := hdropmem w hw
    rw [← hkw] at hadj hne
    exact hne (getElem_of_index_eq S ((huadj k hk hik).mp hadj) hk hilt)
  have hP'pl : pathLength (x t :: S.drop i) = S.length - i := by
    have hq := pathLength.eq_1 (x t :: S.drop i)
    simp only [List.length_cons, List.length_drop] at hq
    omega
  have hP'int : ∀ w ∈ interior (x t :: S.drop i), w ∈ F := by
    intro w hw
    obtain ⟨hwm, hwxt, hwx1⟩ := (mem_interior_iff_of_pathFrom hP').mp hw
    have hwd : w ∈ S.drop i := (List.mem_cons.mp hwm).resolve_left hwxt
    rcases hSmem w (List.mem_of_mem_drop hwd) with hq | hq | hq
    · exfalso
      obtain ⟨k, hk, hik, hkw⟩ := hdropmem w hwd
      have h0 : S[k]'hk = S[0]'(by omega) := by rw [hkw, hq, ← hS0]
      have := (List.Nodup.getElem_inj_iff (path_nodup hS.1)).mp h0
      omega
    · exact absurd hq hwx1
    · exact hq
  have hP'even : Even (pathLength (x t :: S.drop i)) := by
    have hq := hBerge.even_of_isHoleList hPP
    have hlen : holeLength (z :: x t :: S.drop i) = S.length - i + 2 := by
      simp only [holeLength, List.length_cons, List.length_drop]
    rw [hlen] at hq
    obtain ⟨k, hk⟩ := hq
    exact ⟨k - 1, by omega⟩
  have hP'ne1 : pathLength (x t :: S.drop i) ≠ 1 := fun hq =>
    hxtx1nadj (isPathFrom_ends_adj_of_length_one hP' hq)
  have hP'ne2 : pathLength (x t :: S.drop i) ≠ 2 := fun hq => by
    have hidx : i + 1 = S.length - 1 := by omega
    refine hnocommon ⟨S[i]'hilt, hSint _ (getElem_mem_interior hS.1 hilt (by omega) (by omega)),
      hiadj, ?_⟩
    have hadj : G.Adj (S[i]'hilt) (S[i + 1]'(by omega)) := path_adj_succ hS.1 (by omega)
    have he : S[i + 1]'(by omega) = x (t - 1) :=
      (getElem_of_index_eq S hidx (by omega) (by omega)).trans hSlast
    exact (he ▸ hadj).symm
  have hP'4 : 4 ≤ pathLength (x t :: S.drop i) := by obtain ⟨k, hk⟩ := hP'even; omega
  exact ⟨i, hi1, hi2, hP', hP'int, hP'even, hP'4⟩

omit [DecidableEq V] [Fintype V] in
/-- Finds a `Y`-complete edge on the path `S` by applying `odd_completeEdges_or_short_antipath`
to the reversed subpath `(x t :: S.drop i).reverse`. -/
private theorem exists_completeEdge_on_hat_subpath [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {F : Set V} (hFsub : F ⊆ wheelSystemA G z A₀ x (t - 2))
    {h : V} {S : List V} (hS : IsPathFrom G S h (x (t - 1)))
    (hSmem : ∀ v ∈ S, v = h ∨ v = x (t - 1) ∨ v ∈ F)
    {i : ℕ} (hi1 : 0 < i) (hi2 : i + 2 ≤ S.length)
    (hP' : IsPathFrom G (x t :: S.drop i) (x t) (x (t - 1)))
    (hP'int : ∀ w ∈ interior (x t :: S.drop i), w ∈ F)
    (hP'even : Even (pathLength (x t :: S.drop i)))
    (hP'4 : 4 ≤ pathLength (x t :: S.drop i)) :
    ∃ u ∈ S, ∃ v ∈ S, EdgeComplete G Y u v := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hws, _, hYanti, ⟨_, hxY⟩, hVC, hnVC, _, hXc, _⟩ := id hd
  have ⟨_, _, _, _, _, hcond3, hzadj⟩ := hws
  have hzFnadj : ∀ v ∈ F, ¬ G.Adj z v := fun v hv => wheelSystemA_no_nbr (hFsub hv)
  have hS0 : S[0]'(by omega) = h := getElem_zero_of_head? hS.2.1 (by omega)
  set P_rev := (x t :: S.drop i).reverse
  have hp : IsPathFrom G P_rev (x (t - 1)) (x t) := isPathFrom_reverse hP'
  have hplen : P_rev.length = S.length - i + 1 := by
    simp only [P_rev, List.length_reverse, List.length_cons, List.length_drop]
  have hppl : pathLength P_rev = S.length - i := by
    have h1 := pathLength.eq_1 P_rev; omega
  have hP_rev4 : 4 ≤ pathLength P_rev := by rw [pathLength_reverse]; exact hP'4
  have hpeven : Even (pathLength P_rev) := by rw [pathLength_reverse]; exact hP'even
  have hpmem : ∀ w ∈ P_rev, w = x t ∨ w ∈ S.drop i := fun w hw =>
    List.mem_cons.mp (List.mem_reverse.mp hw)
  have hpintF : ∀ w ∈ interior P_rev, w ∈ F := fun w hw => hP'int w (mem_interior_reverse.mp hw)
  have hpn1 := getLast?_dropLast_getElem P_rev (by omega)
  have hpn2 := getLast?_dropLast_dropLast_getElem P_rev (by omega)
  have hpn1int : P_rev[P_rev.length - 2]'(by omega) ∈ interior P_rev :=
    getElem_mem_interior hp.1 (by omega) (by omega) (by omega)
  have hpn2int : P_rev[P_rev.length - 3]'(by omega) ∈ interior P_rev :=
    getElem_mem_interior hp.1 (by omega) (by omega) (by omega)
  have hdisj : Disjoint Y (wheelSystemX x (t - 2)) := by
    rw [Set.disjoint_left]
    rintro y hy ⟨j, hj, rfl⟩
    exact hxY j (by omega) hy
  have hcompl : G.IsCompleteBetween Y (wheelSystemX x (t - 2)) := by
    rintro y hy _ ⟨j, hj, rfl⟩
    exact (hVC j (by omega) y hy).symm
  have hYuniq : ∀ w ∈ P_rev, (VertexComplete G w (wheelSystemX x (t - 2)) ↔ w = x t) := by
    intro w hw
    refine ⟨fun hwc => ?_, fun hq => hq ▸ hXc⟩
    rcases hpmem w hw with hq | hq
    · exact hq
    · exfalso
      rcases hSmem w (List.mem_of_mem_drop hq) with hq' | hq' | hq'
      · obtain ⟨k, hk, hkw⟩ := List.getElem_of_mem hq
        have hk' : k < S.length - i := by simpa only [List.length_drop] using hk
        have hdk : (S.drop i)[k]'hk = S[i + k]'(by omega) := List.getElem_drop
        have h0 : S[i + k]'(by omega) = S[0]'(by omega) := by rw [← hdk, hkw, hq', ← hS0]
        have := (List.Nodup.getElem_inj_iff (path_nodup hS.1)).mp h0
        omega
      · have he : t - 1 - 1 = t - 2 := by omega
        refine hcond3 (t - 1) (by omega) (by omega) ?_
        rwa [he, ← hq']
      · exact wheelSystemA_no_complete (hFsub hq') hwc
  have hvy : ∃ v : V, VertexComplete G v (wheelSystemX x (t - 2)) ∧
      ¬ G.Adj v (P_rev[P_rev.length - 2]'(by omega)) ∧
      ¬ G.Adj v (P_rev[P_rev.length - 3]'(by omega)) := by
    refine ⟨z, ?_, hzFnadj _ (hpintF _ hpn1int), hzFnadj _ (hpintF _ hpn2int)⟩
    rintro _ ⟨j, hj, rfl⟩
    exact hzadj j (by omega)
  obtain ⟨u, hu, v, hv, hedge⟩ : ∃ u ∈ P_rev, ∃ v ∈ P_rev, EdgeComplete G Y u v := by
    rcases odd_completeEdges_or_short_antipath G hG Y (wheelSystemX x (t - 2))
        hdisj hYanti (anticonnected_wheelSystemX hws (t - 2) (by omega))
        hcompl P_rev (x (t - 1)) _ _ (x t) hp.1 hpeven (by omega) hp.2.1 hp.2.2 hpn1 hpn2
        (hVC (t - 1) (by omega)) hnVC hYuniq hvy with hodd | hlen3
    · have hne0 : {e : Sym2 V | ∃ a ∈ P_rev, ∃ b ∈ P_rev,
          e = s(a, b) ∧ EdgeComplete G Y a b}.ncard ≠ 0 := by
        intro h0; rw [h0] at hodd; exact Nat.not_odd_zero hodd
      obtain ⟨_, a, ha, b, hb, -, hab⟩ := Set.nonempty_of_ncard_ne_zero hne0
      exact ⟨a, ha, b, hb, hab⟩
    · exact absurd hlen3.1 (by omega)
  exact ⟨u, List.mem_of_mem_drop ((hpmem u hu).resolve_left fun hq => hnVC (hq ▸ hedge.2.1)),
    v, List.mem_of_mem_drop ((hpmem v hv).resolve_left fun hq => hnVC (hq ▸ hedge.2.2)), hedge⟩

omit [DecidableEq V] [Fintype V] in
/-- Uses the maximal attachment of `x_t` on `S` and `odd_completeEdges_or_short_antipath` to find a
third `Y`-complete edge on `z :: S`, producing a wheel with hub `Y`. -/
private theorem step2_hat_endgame [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {F : Set V} (hFsub : F ⊆ wheelSystemA G z A₀ x (t - 2))
    (h : V) (hhX : h ∈ wheelSystemX x (t - 2)) (hzh : G.Adj z h)
    (S : List V) (hS : IsPathFrom G S h (x (t - 1)))
    (hSint : ∀ v ∈ interior S, v ∈ F)
    (f : V) (hfint : f ∈ interior S) (hfxt : G.Adj f (x t))
    (hnocommon : ¬ ∃ g ∈ F, G.Adj (x t) g ∧ G.Adj (x (t - 1)) g)
    (hzYC : VertexComplete G z Y) :
    ∃ C : List V, IsWheel G C Y := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  obtain ⟨hws, hYne, hYanti, ⟨hzY, hxY⟩, hVC, _, _, _, _⟩ := id hd
  have ⟨_, hinj, hout, _, _, _, hzadj⟩ := hws
  obtain ⟨jh, hjh, hhje⟩ := id hhX
  have hxjF : ∀ j ≤ t, x j ∉ F := fun j hj hm => x_notMem_wheelSystemA hws hj (hFsub hm)
  have hzFnadj : ∀ v ∈ F, ¬ G.Adj z v := fun v hv => wheelSystemA_no_nbr (hFsub hv)
  have hzF : z ∉ F := fun hm => z_notMem_wheelSystemA_of_le hws (by omega : t - 2 ≤ t) (hFsub hm)
  have hYF : ∀ y ∈ Y, y ∉ F := fun y hy hm =>
    not_mem_wheelSystemA_of_mem_hub hVC (by omega : t - 2 < t) hy (hFsub hm)
  have hhnez : h ≠ z := hhje ▸ (hout jh (by omega)).2
  have hhnex1 : h ≠ x (t - 1) := fun hq => by
    have := hinj jh (by omega) (t - 1) (by omega) (hhje.symm.trans hq); omega
  have hhnext : h ≠ x t := fun hq => by
    have := hinj jh (by omega) t le_rfl (hhje.symm.trans hq); omega
  have hxtnex1 : x t ≠ x (t - 1) := fun hq => by
    have := hinj t le_rfl (t - 1) (by omega) hq; omega
  have hSmem : ∀ v ∈ S, v = h ∨ v = x (t - 1) ∨ v ∈ F := by
    intro v hv
    by_cases h1 : v = h
    · exact Or.inl h1
    by_cases h2 : v = x (t - 1)
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hSint v ((mem_interior_iff_of_pathFrom hS).mpr ⟨hv, h1, h2⟩)))
  have hzS : z ∉ S := fun hm => by
    rcases hSmem z hm with hq | hq | hq
    · exact hhnez hq.symm
    · exact (hout (t - 1) (by omega)).2 hq.symm
    · exact hzF hq
  have hxtS : x t ∉ S := fun hm => by
    rcases hSmem (x t) hm with hq | hq | hq
    · exact hhnext hq.symm
    · exact hxtnex1 hq
    · exact hxjF t le_rfl hq
  obtain ⟨i, hi1, hi2, hP', hP'int, hP'even, hP'4⟩ :=
    hat_endgame_subpath hBerge hd ht hFsub hS hSint hSmem hzS hxtS hfint hfxt hnocommon
  have hSl : S.length = pathLength S + 1 := length_eq_pathLength_add_one hS.1
  have hP'pl : pathLength (x t :: S.drop i) = S.length - i := by
    rw [pathLength.eq_1]; simp only [List.length_cons, List.length_drop]; omega
  have hCS : IsHoleList G (z :: S) :=
    isHoleList_of_path_add_vertex hS (by omega) hzh (hzadj (t - 1) (by omega)) hzS
      (fun v hv => hzFnadj v (hSint v hv))
  obtain ⟨u, huS, v, hvS, hedge⟩ :=
    exists_completeEdge_on_hat_subpath hG hd ht hFsub hS hSmem hi1 hi2 hP' hP'int hP'even hP'4
  refine ⟨z :: S, isWheel_of_three_yEdges hCS (by simp only [holeLength, List.length_cons]; omega)
    hYne hYanti ?_ ?_⟩
  · intro w hw hwY
    rcases List.mem_cons.mp hw with rfl | hq
    · exact hzY hwY
    · rcases hSmem w hq with rfl | rfl | hq'
      · exact hxY jh (by omega) (hhje ▸ hwY)
      · exact hxY (t - 1) (by omega) hwY
      · exact hYF w hwY hq'
  · rw [yEdgeCount_def]
    have hsub : ({s(z, h), s(x (t - 1), z), s(u, v)} : Set (Sym2 V)) ⊆
        {e : Sym2 V | ∃ a ∈ (z :: S), ∃ b ∈ (z :: S), e = s(a, b) ∧ EdgeComplete G Y a b} := by
      rintro e (rfl | rfl | rfl)
      · exact ⟨z, by simp, h, List.mem_cons_of_mem _ (isPathFrom_ends_mem hS).1, rfl, hzh,
          hzYC, hhje ▸ hVC jh (by omega)⟩
      · exact ⟨x (t - 1), List.mem_cons_of_mem _ (isPathFrom_ends_mem hS).2, z, by simp, rfl,
          (hzadj (t - 1) (by omega)).symm, hVC (t - 1) (by omega), hzYC⟩
      · exact ⟨u, List.mem_cons_of_mem _ huS, v, List.mem_cons_of_mem _ hvS, rfl, hedge⟩
    have hcard : ({s(z, h), s(x (t - 1), z), s(u, v)} : Set (Sym2 V)).ncard = 3 := by
      refine Set.ncard_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩
      · simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
        exact ⟨fun _ => hhnez, fun _ => hhnex1⟩
      · simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
        exact ⟨fun hq _ => hzS (hq ▸ huS), fun hq _ => hzS (hq ▸ hvS)⟩
      · simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
        exact ⟨fun _ hq => hzS (hq ▸ hvS), fun _ hq => hzS (hq ▸ huS)⟩
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega

omit [DecidableEq V] [Fintype V] in
/-- The union of the tails of `S` and `P` catches the triangle `{z, h, x_t}`. -/
private theorem tails_catch_z_h_xt [Finite V] {G : SimpleGraph V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (hws : IsWheelSystem G z A₀ x t) (ht : 4 ≤ t)
    {F : Set V} (hFsub : F ⊆ wheelSystemA G z A₀ x (t - 2))
    {P S : List V} {h : V} (hhX : h ∈ wheelSystemX x (t - 2))
    (hzh : G.Adj z h) (hhxt : G.Adj h (x t))
    (hP : IsPathFrom G P (x t) (x (t - 1))) (hPl : 4 ≤ P.length)
    (hS : IsPathFrom G S h (x (t - 1))) (hS3 : 3 ≤ S.length)
    (hF'conn : ConnectedSet G ({v : V | v ∈ S.tail} ∪ {v : V | v ∈ P.tail}))
    (hF'sub : ∀ v ∈ ({v : V | v ∈ S.tail} ∪ {v : V | v ∈ P.tail}), v ∈ F ∨ v = x (t - 1)) :
    IsTriangle G ({z, h, x t} : Set V) ∧
      ({v : V | v ∈ S.tail} ∪ {v : V | v ∈ P.tail}) ⊆ ({z, h, x t} : Set V)ᶜ ∧
      Catches G ({v : V | v ∈ S.tail} ∪ {v : V | v ∈ P.tail}) ({z, h, x t} : Set V) := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, hinj, hout, _, _, _, hzadj⟩ := hws
  obtain ⟨jh, hjh, hhje⟩ := id hhX
  have hxjF : ∀ j ≤ t, x j ∉ F := fun j hj hm => x_notMem_wheelSystemA hws hj (hFsub hm)
  have hzF : z ∉ F := fun hm => z_notMem_wheelSystemA_of_le hws (by omega : t - 2 ≤ t) (hFsub hm)
  have hhnez : h ≠ z := hhje ▸ (hout jh (by omega)).2
  have hhnext : h ≠ x t := fun hq => G.irrefl (hq ▸ hhxt)
  have hhnex1 : h ≠ x (t - 1) := fun hq => by
    have := hinj jh (by omega) (t - 1) (by omega) (hhje.symm.trans hq); omega
  have hxtnex1 : x t ≠ x (t - 1) := fun hq => by
    have := hinj t le_rfl (t - 1) (by omega) hq; omega
  have hhF : h ∉ F := hhje ▸ hxjF jh (by omega)
  have htri : IsTriangle G ({z, h, x t} : Set V) := by
    refine ⟨Set.ncard_eq_three.mpr ⟨z, h, x t, hhnez.symm, (hout t le_rfl).2.symm, hhnext, rfl⟩, ?_⟩
    intro u hu v hv huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact absurd rfl huv | exact hzh | exact hzadj t le_rfl | exact hzh.symm
            | exact (hzadj t le_rfl).symm | exact hhxt | exact hhxt.symm
  have hF'A : ({v : V | v ∈ S.tail} ∪ {v : V | v ∈ P.tail}) ⊆ ({z, h, x t} : Set V)ᶜ := by
    intro v hv hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hF'sub v hv with hq | rfl
    · rcases hmem with rfl | rfl | rfl
      · exact hzF hq
      · exact hhF hq
      · exact hxjF t le_rfl hq
    · rcases hmem with hq | hq | hq
      · exact (hout (t - 1) (by omega)).2 hq
      · exact hhnex1 hq.symm
      · exact hxtnex1 hq.symm
  have hS0 : S[0]'(by omega) = h := getElem_zero_of_head? hS.2.1 (by omega)
  have hP0 : P[0]'(by omega) = x t := getElem_zero_of_head? hP.2.1 (by omega)
  have hx1Pt : x (t - 1) ∈ P.tail := mem_tail_of_ne_head hP (isPathFrom_ends_mem hP).2 hxtnex1.symm
  have hS1t : S[1]'(by omega) ∈ S.tail := mem_tail_of_ne_head hS (List.getElem_mem _)
    (hS0 ▸ path_ne_of_ne_index hS.1 (by omega) (by omega) (by omega))
  have hP1t : P[1]'(by omega) ∈ P.tail := mem_tail_of_ne_head hP (List.getElem_mem _)
    (hP0 ▸ path_ne_of_ne_index hP.1 (by omega) (by omega) (by omega))
  refine ⟨htri, hF'A, htri, hF'conn, Set.disjoint_left.mpr fun v hv hm => hF'A hv hm, ?_⟩
  intro c hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨x (t - 1), Or.inr hx1Pt, hzadj (t - 1) (by omega)⟩
  · exact ⟨S[1]'(by omega), Or.inl hS1t, hS0 ▸ path_adj_succ hS.1 (by omega)⟩
  · exact ⟨P[1]'(by omega), Or.inr hP1t, hP0 ▸ path_adj_succ hP.1 (by omega)⟩

omit [DecidableEq V] [Fintype V] in
/-- Constructs a path `S` from `h` to `x_{t−1}` through `F` and shows that `S.tail ∪ P.tail`
catches the triangle `{z, h, x_t}` with `x_{t−1}` as the only possible neighbour of `z`. -/
private theorem hat_path_catches_triangle [Finite V] {G : SimpleGraph V}
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x t) (ht : 4 ≤ t)
    {F : Set V} (hFconn : ConnectedSet G F)
    (hFsub : F ⊆ wheelSystemA G z A₀ x (t - 2))
    (hA3F : wheelSystemA G z A₀ x (t - 3) ⊆ F)
    {P : List V} (hP : IsPathFrom G P (x t) (x (t - 1)))
    (hPint : ∀ v ∈ interior P, v ∈ F) (hPlen : 4 ≤ pathLength P)
    {h : V} (hhX : h ∈ wheelSystemX x (t - 2)) (hzh : G.Adj z h) (hhxt : G.Adj h (x t))
    (hhother' : ∀ v ∈ P, v ≠ x t → ¬ G.Adj h v) :
    ∃ S : List V, IsPathFrom G S h (x (t - 1)) ∧ (∀ v ∈ interior S, v ∈ F) ∧
      IsTriangle G ({z, h, x t} : Set V) ∧
      ({v : V | v ∈ S.tail} ∪ {v : V | v ∈ P.tail}) ⊆ ({z, h, x t} : Set V)ᶜ ∧
      Catches G ({v : V | v ∈ S.tail} ∪ {v : V | v ∈ P.tail}) ({z, h, x t} : Set V) ∧
      (∀ v ∈ ({v : V | v ∈ S.tail} ∪ {v : V | v ∈ P.tail}), G.Adj z v → v = x (t - 1)) := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, hinj, _, _, _, _, _⟩ := hws
  obtain ⟨jh, hjh, hhje⟩ := id hhX
  have hPl : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.1
  have hzFnadj : ∀ v ∈ F, ¬ G.Adj z v := fun v hv => wheelSystemA_no_nbr (hFsub hv)
  have hhnex1 : h ≠ x (t - 1) := fun hq => by
    have := hinj jh (by omega) (t - 1) (by omega) (hhje.symm.trans hq); omega
  have hxtnex1 : x t ≠ x (t - 1) := fun hq => by
    have := hinj t le_rfl (t - 1) (by omega) hq; omega
  have hPmem : ∀ w ∈ P, w = x t ∨ w = x (t - 1) ∨ w ∈ F := by
    intro w hw
    by_cases h1 : w = x t
    · exact Or.inl h1
    by_cases h2 : w = x (t - 1)
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hPint w ((mem_interior_iff_of_pathFrom hP).mpr ⟨hw, h1, h2⟩)))
  have hhnbr : ∃ f ∈ F, G.Adj h f := by
    obtain ⟨f, hf, hfadj⟩ := exists_nbr_wheelSystemA hframe hws (i := jh) (k := t - 3)
      (by omega) (by omega) (by omega)
    exact ⟨f, hA3F hf, hhje ▸ hfadj⟩
  have hx1nbr : ∃ f ∈ F, G.Adj (x (t - 1)) f := by
    refine ⟨P[P.length - 2]'(by omega),
      hPint _ (getElem_mem_interior hP.1 (by omega) (by omega) (by omega)), ?_⟩
    have hadj : G.Adj (P[P.length - 2]'(by omega)) (P[P.length - 2 + 1]'(by omega)) :=
      path_adj_succ hP.1 (by omega)
    have he : P[P.length - 2 + 1]'(by omega) = x (t - 1) :=
      (getElem_of_index_eq P (by omega) (by omega) (by omega)).trans
        (getElem_last_of_getLast? hP.2.2 (by omega))
    exact (he ▸ hadj).symm
  obtain ⟨S, hS, hSint⟩ := exists_path_interior_in hFconn hhnbr hx1nbr
  have hhx1nadj : ¬ G.Adj h (x (t - 1)) :=
    hhother' (x (t - 1)) (isPathFrom_ends_mem hP).2 hxtnex1.symm
  have hS3 : 3 ≤ S.length := three_le_length_of_not_adj hS hhnex1 hhx1nadj
  have hSmem : ∀ v ∈ S, v = h ∨ v = x (t - 1) ∨ v ∈ F := by
    intro v hv
    by_cases h1 : v = h
    · exact Or.inl h1
    by_cases h2 : v = x (t - 1)
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hSint v ((mem_interior_iff_of_pathFrom hS).mpr ⟨hv, h1, h2⟩)))
  have hSt : IsPathList G S.tail := by simpa using isPathList_drop hS.1 (k := 1) (by omega)
  have hPt : IsPathList G P.tail := by simpa using isPathList_drop hP.1 (k := 1) (by omega)
  have hx1St : x (t - 1) ∈ S.tail := mem_tail_of_ne_head hS (isPathFrom_ends_mem hS).2 hhnex1.symm
  have hx1Pt : x (t - 1) ∈ P.tail := mem_tail_of_ne_head hP (isPathFrom_ends_mem hP).2 hxtnex1.symm
  have hF'conn : ConnectedSet G ({v : V | v ∈ S.tail} ∪ {v : V | v ∈ P.tail}) :=
    connectedSet_union (connectedSet_setOf_mem_of_isPathList hSt)
      (connectedSet_setOf_mem_of_isPathList hPt) (Or.inl ⟨x (t - 1), hx1St, hx1Pt⟩)
  have hF'sub : ∀ v ∈ ({v : V | v ∈ S.tail} ∪ {v : V | v ∈ P.tail}), v ∈ F ∨ v = x (t - 1) := by
    rintro v (hv | hv)
    · rcases hSmem v (List.mem_of_mem_tail hv) with rfl | hq | hq
      · exact absurd hv (head_notMem_tail hS)
      · exact Or.inr hq
      · exact Or.inl hq
    · rcases hPmem v (List.mem_of_mem_tail hv) with rfl | hq | hq
      · exact absurd hv (head_notMem_tail hP)
      · exact Or.inr hq
      · exact Or.inl hq
  have hzF'only : ∀ v ∈ ({v : V | v ∈ S.tail} ∪ {v : V | v ∈ P.tail}),
      G.Adj z v → v = x (t - 1) := fun v hv hadj =>
    (hF'sub v hv).resolve_left fun hq => hzFnadj v hq hadj
  obtain ⟨htri, hF'A, hcatch⟩ :=
    tails_catch_z_h_xt hws ht hFsub hhX hzh hhxt hP (by omega) hS hS3 hF'conn hF'sub
  exact ⟨S, hS, hSint, htri, hF'A, hcatch, hzF'only⟩

omit [DecidableEq V] [Fintype V] in
/-- A reflection of the triangle `{z, h, x_t}` inside `F'` would form a 6-antihole meeting the hole
`z :: P` in `{z, x_t, x_{t−1}}`, contradicting `ncard_hole_inter_antihole_le_two`. -/
private theorem false_of_hat_triangle_reflection [Finite V] {G : SimpleGraph V} (hF6 : InF6 G)
    {z h : V} {x : ℕ → V} {t : ℕ} {F' : Set V} {P : List V}
    (hP : IsPathFrom G P (x t) (x (t - 1))) (hCh : IsHoleList G (z :: P))
    (hClen6 : 4 < holeLength (z :: P)) (hznext : z ≠ x t) (hznex1 : z ≠ x (t - 1))
    (hxtnex1 : x t ≠ x (t - 1)) (hzF'only : ∀ v ∈ F', G.Adj z v → v = x (t - 1))
    {a₁ a₂ a₃ b₁ b₂ b₃ : V} (hAeq : ({z, h, x t} : Set V) = {a₁, a₂, a₃})
    (hBF : ({b₁, b₂, b₃} : Set V) ⊆ F') (hRfl : IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃) :
    False := by
  have := Fintype.ofFinite V
  classical
  have hD : IsAntiholeList G [a₁, b₂, a₃, b₁, a₂, b₃] := isAntiholeList_of_reflection hRfl
  have hmemDa : ∀ w ∈ ({a₁, a₂, a₃} : Set V), w ∈ [a₁, b₂, a₃, b₁, a₂, b₃] := fun w hw => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> simp
  have hmemDb : ∀ w ∈ ({b₁, b₂, b₃} : Set V), w ∈ [a₁, b₂, a₃, b₁, a₂, b₃] := fun w hw => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> simp
  have hzA : z ∈ ({a₁, a₂, a₃} : Set V) := by rw [← hAeq]; simp
  have hxtA : x t ∈ ({a₁, a₂, a₃} : Set V) := by rw [← hAeq]; simp
  obtain ⟨bz, hbz, hzbz⟩ := reflection_partner hRfl hzA
  have hbzeq : bz = x (t - 1) := hzF'only bz (hBF hbz) hzbz
  have hsub : ({z, x t, x (t - 1)} : Set V) ⊆
      ({w : V | w ∈ (z :: P)} ∩ {w : V | w ∈ [a₁, b₂, a₃, b₁, a₂, b₃]}) := by
    rintro v (rfl | rfl | rfl)
    · exact ⟨by simp, hmemDa v hzA⟩
    · exact ⟨List.mem_cons_of_mem _ (isPathFrom_ends_mem hP).1, hmemDa _ hxtA⟩
    · exact ⟨List.mem_cons_of_mem _ (isPathFrom_ends_mem hP).2, hbzeq ▸ hmemDb bz hbz⟩
  have hcard3 : ({z, x t, x (t - 1)} : Set V).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨z, x t, x (t - 1), hznext, hznex1, hxtnex1, rfl⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h157 := ncard_hole_inter_antihole_le_two G hF6 (z :: P) [a₁, b₂, a₃, b₁, a₂, b₃]
    hCh hClen6 hD (by rw [holeLength_reflection]; omega)
  omega

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `x₀, …, x_t` be a `Y`-diamond with `t ≥
4`. Let `F` be connected with `A_{t−3} ⊆ F ⊆ A_{t−2}`, and let `P` be a path from `x_t` to `x_{t−1}`
of length at least four with interior in `F`, such that `z-P` is a hole. Suppose some vertex of
`X_{t−2}` is a hat for this hole at the edge `zx_t`, no vertex of `F` is adjacent to both `x_t` and
`x_{t−1}`, and `z` is `Y`-complete. Then there is a wheel with hub `Y`. -/
theorem exists_wheel_of_hat [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {F : Set V} (hFconn : ConnectedSet G F)
    (hFsub : F ⊆ wheelSystemA G z A₀ x (t - 2))
    (hA3F : wheelSystemA G z A₀ x (t - 3) ⊆ F)
    (P : List V) (hP : IsPathFrom G P (x t) (x (t - 1)))
    (hPint : ∀ v ∈ interior P, v ∈ F)
    (hPlen : 4 ≤ pathLength P) (hCh : IsHoleList G (z :: P))
    (h : V) (hhX : h ∈ wheelSystemX x (t - 2))
    (hhat : IsHatForHole G (z :: P) z (x t) h)
    (hnocommon : ¬ ∃ g ∈ F, G.Adj (x t) g ∧ G.Adj (x (t - 1)) g)
    (hzYC : VertexComplete G z Y) :
    ∃ C : List V, IsWheel G C Y := by
  have := Fintype.ofFinite V
  classical
  have ⟨hF6, _⟩ := hG
  obtain ⟨hws, _, _, _, _, _, _, _, _⟩ := id hd
  have ⟨_, hinj, hout, _, _, _, _⟩ := hws
  have hPl : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.1
  have hzP : z ∉ P := fun hm => by
    by_cases h1 : z = x t
    · exact (hout t le_rfl).2 h1.symm
    by_cases h2 : z = x (t - 1)
    · exact (hout (t - 1) (by omega)).2 h2.symm
    exact z_notMem_wheelSystemA_of_le hws (by omega : t - 2 ≤ t)
      (hFsub (hPint z ((mem_interior_iff_of_pathFrom hP).mpr ⟨hm, h1, h2⟩)))
  obtain ⟨-, -, -, -, hhz, hhxt, hhother⟩ := hhat
  have hhother' : ∀ v ∈ P, v ≠ x t → ¬ G.Adj h v := fun v hv hvne =>
    hhother v (List.mem_cons_of_mem _ hv) (fun hq => hzP (hq ▸ hv)) hvne
  obtain ⟨S, hS, hSint, htri, hF'A, hcatch, hzF'only⟩ :=
    hat_path_catches_triangle hframe hws ht hFconn hFsub hA3F hP hPint hPlen hhX hhz.symm hhxt
      hhother'
  have hxtnex1 : x t ≠ x (t - 1) := fun hq => by
    have := hinj t le_rfl (t - 1) (by omega) hq; omega
  have hhx1nadj : ¬ G.Adj h (x (t - 1)) :=
    hhother' (x (t - 1)) (isPathFrom_ends_mem hP).2 hxtnex1.symm
  have hClen6 : 4 < holeLength (z :: P) := by simp only [holeLength, List.length_cons]; omega
  rcases reflection_or_two_neighbours_of_catches G hG ({z, h, x t} : Set V) htri
      ({v : V | v ∈ S.tail} ∪ {v : V | v ∈ P.tail}) hcatch with hrefl | ⟨f, hfF', hfcard⟩
  · obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, hAeq, hBF, hRfl⟩ := hrefl
    exact absurd (false_of_hat_triangle_reflection hF6 hP hCh hClen6
      (hout t le_rfl).2.symm (hout (t - 1) (by omega)).2.symm hxtnex1 hzF'only hAeq hBF hRfl)
      id
  · have hxtx1nadj : ¬ G.Adj (x t) (x (t - 1)) := ydiamond_top_nonadj hd
    have hnot_sub (w : V) (hsub : (G.neighborSet f ∩ ({z, h, x t} : Set V)) ⊆ {w}) : False := by
      have := ncard_le_one_of_subset_singleton hsub; omega
    have hfz : ¬ G.Adj f z := fun hadj => by
      have hfe : f = x (t - 1) := hzF'only f hfF' hadj.symm
      refine hnot_sub z fun u ⟨hu1, hu2⟩ => ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu2
      rcases hu2 with rfl | rfl | rfl
      · rfl
      · exact absurd (hfe ▸ hu1).symm hhx1nadj
      · exact absurd (hfe ▸ hu1).symm hxtx1nadj
    have hfh : G.Adj f h := by
      by_contra hcon
      refine hnot_sub (x t) fun u ⟨hu1, hu2⟩ => ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu2
      rcases hu2 with rfl | rfl | rfl
      · exact absurd hu1 hfz
      · exact absurd hu1 hcon
      · rfl
    have hfxt : G.Adj f (x t) := by
      by_contra hcon
      refine hnot_sub h fun u ⟨hu1, hu2⟩ => ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu2
      rcases hu2 with rfl | rfl | rfl
      · exact absurd hu1 hfz
      · rfl
      · exact absurd hu1 hcon
    have hfSt : f ∈ S.tail := hfF'.resolve_right fun hq =>
      hhother' f (List.mem_of_mem_tail hq) (fun he => head_notMem_tail hP (he ▸ hq)) hfh.symm
    have hfnex1 : f ≠ x (t - 1) := fun he => hhx1nadj (he ▸ hfh).symm
    have hfint : f ∈ interior S := (mem_interior_iff_of_pathFrom hS).mpr
      ⟨List.mem_of_mem_tail hfSt, fun he => head_notMem_tail hS (he ▸ hfSt), hfnex1⟩
    exact step2_hat_endgame hG hd ht hFsub h hhX hhz.symm S hS hSint f hfint hfxt hnocommon hzYC

end PaperLib.PerfectGraph
end
