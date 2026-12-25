/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.OfRungs
import Mathlib.Tactic.TypeStar

/-!
# The strip system of a knot with short antipaths

Let the two antipaths of a knot have length one. Then the vertex set of the knot is `L(H)` for a
subdivision `H` of `K₄`. This file writes the knot as a strip system, so that the results on strip
systems of a line graph apply to it.

The four vertices of `K₄` are the four ends of the two paths. The set `N (i, s)` for the end `p i s`
consists of this end and its two neighbours, one end of each antipath. The strip between the two
ends of `P i` is the path `P i`. The strip between an end of `P 0` and an end of `P 1` is a single
vertex, the only end of an antipath that sees both. There is exactly one such vertex, since the
signs of the knot have odd sum. So every strip is one rung. The rungs `P i` have odd length, and the
other four rungs have length zero. Two vertices of different rungs are adjacent exactly when some `N
(i, s)` contains both.

## Main definitions

* `Knot.corner`: the set `N (i, s)`
* `Knot.rung`: the rungs

## Main results

* `Knot.isJStripSystem`: the strip system
* `Knot.rungChoice`: its choice of rungs
* `Knot.rungUnion_eq`: the rungs cover the knot

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

namespace Knot

variable {V : Type*} {G : SimpleGraph V} (k : Knot G)

/-- The end `p i s` of a path, for `u = (i, s)`, together with its neighbours among the ends of the
antipaths. -/
@[expose] def corner (u : Fin 2 × Fin 2) : Set V :=
  {v | v = k.p u.1 u.2 ∨ ∃ j, v = k.q j (u.2 + k.sign u.1 j)}

/-- The antipath with an end that sees both `p u` and `p v`, for ends of different paths. -/
private def link (u v : Fin 2 × Fin 2) : Fin 2 := u.2 + v.2 + k.sign u.1 0 + k.sign v.1 0

/-- The rung between two ends of the paths. For the two ends of one path it is the path, read in the
right direction. For ends of different paths it is their common neighbour among the ends of the
antipaths. -/
def rung (u v : Fin 2 × Fin 2) : List V :=
  if u.1 = v.1 then if u.2 = 0 then k.P u.1 else (k.P u.1).reverse
  else [k.q (k.link u v) (u.2 + k.sign u.1 (k.link u v))]

/-! ### Pairs of ends

The next lemmas are finite checks about indices and signs. The pair `{(i, 0), (i, 1)}` consists of
the two ends of `P i`. For a column `a = sign · j` of the signs, the pair `{(0, t + a 0), (1, t + a
1)}` consists of the two ends of the paths that see `q j t`. -/

/-- Two ends of different paths have exactly one common neighbour among the ends of the antipaths.
-/
private theorem link_iff : ∀ σ : Fin 2 → Fin 2 → Fin 2, σ 0 0 + σ 0 1 + σ 1 0 + σ 1 1 = 1 →
    ∀ u v : Fin 2 × Fin 2, u.1 ≠ v.1 → ∀ j,
      (u.2 + σ u.1 j = v.2 + σ v.1 j ↔ j = u.2 + v.2 + σ u.1 0 + σ v.1 0) := by
  decide

/-- An end of one antipath and an end of the other have a common neighbour among the ends of the
paths. -/
private theorem exists_common : ∀ σ : Fin 2 → Fin 2 → Fin 2, σ 0 0 + σ 0 1 + σ 1 0 + σ 1 1 = 1 →
    ∀ t : Fin 2 → Fin 2, ∃ u : Fin 2 × Fin 2, ∀ j, t j = u.2 + σ u.1 j := by
  decide

/-- If two ends of different paths have a common neighbour on one antipath, then their neighbours
among the ends of the other antipath are different. -/
private theorem eq_or_eq_of_common : ∀ σ : Fin 2 → Fin 2 → Fin 2,
    σ 0 0 + σ 0 1 + σ 1 0 + σ 1 1 = 1 → ∀ u v : Fin 2 × Fin 2, u.1 ≠ v.1 → ∀ j,
      u.2 + σ u.1 j = v.2 + σ v.1 j → ∀ t,
        t = u.2 + σ u.1 (j + 1) ∨ t = v.2 + σ v.1 (j + 1) := by
  decide

/-- Two different ends of the same path are the two ends of this path. -/
private theorem pair_iff_of_eq : ∀ {u v : Fin 2 × Fin 2}, u ≠ v → u.1 = v.1 → ∀ i,
    (s(u, v) = s((i, 0), (i, 1)) ↔ u.1 = i) := by
  decide

/-- Two ends of the same path are not a common pair of neighbours of an end of an antipath. -/
private theorem pair_ne_of_eq : ∀ {u v : Fin 2 × Fin 2}, u.1 = v.1 → ∀ a b,
    s(u, v) ≠ s((0, a), (1, b)) := by
  decide

/-- Two ends of different paths are not the two ends of one path. -/
private theorem pair_ne_of_ne : ∀ {u v : Fin 2 × Fin 2}, u.1 ≠ v.1 → ∀ i,
    s(u, v) ≠ s((i, 0), (i, 1)) := by
  decide

/-- Two ends of different paths are the neighbours of `q j t` exactly when both see it. -/
private theorem pair_iff_of_ne : ∀ {u v : Fin 2 × Fin 2}, u.1 ≠ v.1 → ∀ (a : Fin 2 → Fin 2) t,
    (s(u, v) = s((0, t + a 0), (1, t + a 1)) ↔ t = u.2 + a u.1 ∧ t = v.2 + a v.1) := by
  decide

/-- An end of a path that sees `q j t` is one of the two such ends. -/
private theorem exists_pair : ∀ (u : Fin 2 × Fin 2) (a : Fin 2 → Fin 2), ∃ v, u ≠ v ∧
    s(u, v) = s((0, u.2 + a u.1 + a 0), (1, u.2 + a u.1 + a 1)) := by
  decide

/-! ### The rungs -/

/-- The rung between the two ends of a path consists of the vertices of the path. -/
theorem mem_rung_iff_of_eq {u v : Fin 2 × Fin 2} (h : u.1 = v.1) {x : V} :
    x ∈ k.rung u v ↔ x ∈ k.P u.1 := by
  rw [rung, ite_eq_left h]
  split_ifs
  exacts [Iff.rfl, List.mem_reverse]

/-- The rung between the two ends of a path has the length of the path. -/
theorem pathLength_rung_of_eq {u v : Fin 2 × Fin 2} (h : u.1 = v.1) :
    pathLength (k.rung u v) = pathLength (k.P u.1) := by
  rw [rung, ite_eq_left h]
  split_ifs
  exacts [rfl, pathLength_reverse _]

/-- The rung between ends of different paths consists of one vertex, which is an end of an antipath
that sees both of them. -/
theorem exists_rung_eq {u v : Fin 2 × Fin 2} (h : u.1 ≠ v.1) :
    ∃ j t, k.rung u v = [k.q j t] ∧ t = u.2 + k.sign u.1 j ∧ t = v.2 + k.sign v.1 j :=
  ⟨k.link u v, _, by rw [rung, ite_eq_right h], rfl, (link_iff _ k.sign_sum u v h _).mpr rfl⟩

/-- The vertices of a rung: either the two ends are those of a path `P i`, and the rung consists of
the vertices of `P i`, or they are the two ends that see some `q j t`, and `q j t` is the only
vertex of the rung. -/
theorem mem_rung_iff {u v : Fin 2 × Fin 2} (huv : u ≠ v) {x : V} :
    x ∈ k.rung u v ↔ (∃ i, x ∈ k.P i ∧ s(u, v) = s((i, 0), (i, 1))) ∨
      ∃ j t, x = k.q j t ∧ s(u, v) = s((0, t + k.sign 0 j), (1, t + k.sign 1 j)) := by
  by_cases h : u.1 = v.1
  · rw [k.mem_rung_iff_of_eq h]
    constructor
    · exact fun hx => Or.inl ⟨u.1, hx, (pair_iff_of_eq huv h _).mpr rfl⟩
    · rintro (⟨i, hx, hi⟩ | ⟨j, t, -, ht⟩)
      · exact (pair_iff_of_eq huv h i).mp hi ▸ hx
      · exact absurd ht (pair_ne_of_eq h _ _)
  · obtain ⟨j, t, hr, hu, hv⟩ := k.exists_rung_eq h
    rw [hr, List.mem_singleton]
    constructor
    · rintro rfl
      exact Or.inr ⟨_, _, rfl, (pair_iff_of_ne h (k.sign · _) _).mpr ⟨hu, hv⟩⟩
    · rintro (⟨i, -, hi⟩ | ⟨j', t', rfl, ht⟩)
      · exact absurd hi (pair_ne_of_ne h i)
      · obtain ⟨rfl, ht'⟩ := (pair_iff_of_ne h (k.sign · j') t').mp ht
        obtain rfl := ((link_iff _ k.sign_sum u v h j').mp ht').trans
          ((link_iff _ k.sign_sum u v h j).mp (hu.symm.trans hv)).symm
        rw [hu]

/-- On the path `P i`, the set of a corner contains only the end of `P i` at this corner. -/
theorem mem_corner_iff_of_mem_P {i : Fin 2} {x : V} (hx : x ∈ k.P i) {u : Fin 2 × Fin 2} :
    x ∈ k.corner u ↔ u.1 = i ∧ x = k.p i u.2 := by
  constructor
  · rintro (rfl | ⟨j, rfl⟩)
    · obtain rfl := k.eq_of_mem_P (k.p_mem _ _) hx
      exact ⟨rfl, rfl⟩
    · exact absurd (k.q_mem j _) (k.disjoint i j _ hx)
  · rintro ⟨rfl, rfl⟩
    exact Or.inl rfl

/-- An end of an antipath lies in the set of a corner exactly when the end at this corner sees it.
-/
theorem q_mem_corner_iff {j t : Fin 2} {u : Fin 2 × Fin 2} :
    k.q j t ∈ k.corner u ↔ t = u.2 + k.sign u.1 j := by
  constructor
  · rintro (h | ⟨j', h⟩)
    · exact absurd (k.q_mem j t) (h ▸ k.disjoint u.1 j _ (k.p_mem _ _))
    · obtain rfl := k.eq_of_mem_Q (k.q_mem j t) (h ▸ k.q_mem j' _)
      exact k.q_injective j h
  · rintro rfl
    exact Or.inr ⟨j, rfl⟩

/-- For any choice of an end of each antipath, some corner contains both ends. -/
theorem exists_corner (t : Fin 2 → Fin 2) : ∃ u, ∀ j, k.q j (t j) ∈ k.corner u :=
  (exists_common _ k.sign_sum t).imp fun _ h j => k.q_mem_corner_iff.mpr (h j)

/-- If the corners at two ends of different paths contain the same end of one antipath, then each
end of the other antipath lies in one of these two corners. -/
theorem q_mem_corner_or {u v : Fin 2 × Fin 2} (huv : u.1 ≠ v.1) {j t : Fin 2}
    (hu : k.q j t ∈ k.corner u) (hv : k.q j t ∈ k.corner v) (t' : Fin 2) :
    k.q (j + 1) t' ∈ k.corner u ∨ k.q (j + 1) t' ∈ k.corner v := by
  rw [q_mem_corner_iff] at hu hv ⊢
  rw [q_mem_corner_iff]
  exact eq_or_eq_of_common _ k.sign_sum u v huv j (hu.symm.trans hv) t'

/-- If the corners at two different ends share a vertex, then the ends belong to different paths,
and the vertex is an end of an antipath. -/
theorem exists_eq_q_of_mem_corners {u v : Fin 2 × Fin 2} (huv : u ≠ v) {x : V}
    (hu : x ∈ k.corner u) (hv : x ∈ k.corner v) : u.1 ≠ v.1 ∧ ∃ j t, x = k.q j t := by
  rcases id hu with rfl | ⟨j, rfl⟩
  · exact absurd (Prod.ext_iff.mpr (((k.mem_corner_iff_of_mem_P (k.p_mem _ _)).mp hv).imp Eq.symm
      fun h => (k.p_injective _ h))) huv
  · refine ⟨fun h => huv (Prod.ext h ?_), j, _, rfl⟩
    have h' := k.q_mem_corner_iff.mp hv
    rw [h] at h'
    exact add_right_cancel h'

/-- The corners at ends of different paths share only one vertex. -/
theorem eq_of_mem_corners {u v : Fin 2 × Fin 2} (huv : u.1 ≠ v.1) {x y : V}
    (hx : x ∈ k.corner u ∧ x ∈ k.corner v) (hy : y ∈ k.corner u ∧ y ∈ k.corner v) : x = y := by
  have hne : u ≠ v := fun h => huv (congrArg Prod.fst h)
  obtain ⟨-, j, t, rfl⟩ := k.exists_eq_q_of_mem_corners hne hx.1 hx.2
  obtain ⟨-, j', t', rfl⟩ := k.exists_eq_q_of_mem_corners hne hy.1 hy.2
  simp only [q_mem_corner_iff] at hx hy
  obtain rfl := ((link_iff _ k.sign_sum u v huv j).mp (hx.1.symm.trans hx.2)).trans
    ((link_iff _ k.sign_sum u v huv j').mp (hy.1.symm.trans hy.2)).symm
  rw [hx.1, hy.1]

/-- The rung between the two ends of a path is a path between them. -/
private theorem isPathFrom_rung {u v : Fin 2 × Fin 2} (huv : u ≠ v) (h : u.1 = v.1) :
    IsPathFrom G (k.rung u v) (k.p u.1 u.2) (k.p v.1 v.2) := by
  have hs : ∀ {u v : Fin 2 × Fin 2}, u ≠ v → u.1 = v.1 →
      (u.2 = 0 ∧ v.2 = 1) ∨ (u.2 = 1 ∧ v.2 = 0) := by decide
  rw [rung, ite_eq_left h, ← h]
  rcases hs huv h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hu, hv]
  · rw [ite_eq_left rfl]
    exact k.isPathFrom u.1
  · rw [ite_eq_right (by decide)]
    exact (k.isPathFrom u.1).reverse

/-- The rungs are rungs of the strip system in which every strip is one rung. -/
private theorem isUVRung_rung {u v : Fin 2 × Fin 2} (huv : u ≠ v) :
    IsUVRung G (⊤ : SimpleGraph (Fin 2 × Fin 2)) (fun u v => {x | x ∈ k.rung u v}) k.corner u v
      (k.rung u v) := by
  by_cases h : u.1 = v.1
  · have hP : ∀ x ∈ k.rung u v, x ∈ k.P u.1 := fun x hx => (k.mem_rung_iff_of_eq h).mp hx
    refine ⟨huv, fun _ hx => hx, _, _, k.isPathFrom_rung huv h, fun x hx => ?_, fun x hx => ?_⟩ <;>
      rw [k.mem_corner_iff_of_mem_P (hP x hx)]
    · exact and_iff_right rfl
    · rw [← h]
      exact and_iff_right rfl
  · obtain ⟨j, t, hr, hu, hv⟩ := k.exists_rung_eq h
    have hx : ∀ x ∈ k.rung u v, x = k.q j t := by simp [hr]
    refine ⟨huv, fun _ hx => hx, _, _, hr ▸ isPathFrom_singleton G _, fun x hxr => ?_,
      fun x hxr => ?_⟩ <;> obtain rfl := hx x hxr
    · exact iff_of_true (k.q_mem_corner_iff.mpr hu) rfl
    · exact iff_of_true (k.q_mem_corner_iff.mpr hv) rfl

/-! ### The strip system -/

/-- An antipath of length one consists of its two ends. -/
theorem mem_Q_iff {j : Fin 2} (hQ : pathLength (k.Q j) = 1) {v : V} :
    v ∈ k.Q j ↔ ∃ t, v = k.q j t := by
  rw [(k.isAntipathFrom j).eq_pair_of_length_one hQ, Fin.exists_fin_two]
  simp

/-- If the antipaths have length one, then their ends `q j t` and `q j' t'` are adjacent exactly
when `j ≠ j'`. -/
theorem adj_q_q_iff (hQ : ∀ j, pathLength (k.Q j) = 1) {j j' t t' : Fin 2} :
    G.Adj (k.q j t) (k.q j' t') ↔ j ≠ j' := by
  refine ⟨?_, fun h => k.complete_of_ne h (k.q_mem _ _) (k.q_mem _ _)⟩
  rintro hadj rfl
  have h := ((k.isAntipathFrom j).adj_ends_iff.mpr (hQ j)).2
  fin_cases t <;> fin_cases t'
  exacts [G.irrefl hadj, h hadj, h hadj.symm, G.irrefl hadj]

/-- If the antipaths have length one, then two vertices on the rungs of different pairs of ends are
adjacent exactly when some corner contains both. -/
private theorem adj_iff_exists_corner (hQ : ∀ j, pathLength (k.Q j) = 1)
    {u v w x : Fin 2 × Fin 2} (huv : u ≠ v) (hwx : w ≠ x) (hne : s(u, v) ≠ s(w, x)) {a b : V}
    (ha : a ∈ k.rung u v) (hb : b ∈ k.rung w x) :
    G.Adj a b ↔ ∃ c, a ∈ k.corner c ∧ b ∈ k.corner c := by
  have hs : ∀ a b : Fin 2, a + b + b = a := by decide
  -- a vertex of a path and an end of an antipath
  have key : ∀ {i j t a}, a ∈ k.P i →
      (G.Adj a (k.q j t) ↔ ∃ c, a ∈ k.corner c ∧ k.q j t ∈ k.corner c) := by
    intro i j t a ha
    rw [k.adj_iff i j t a ha]
    constructor
    · intro h
      exact ⟨(i, t + k.sign i j), (k.mem_corner_iff_of_mem_P ha).mpr ⟨rfl, h⟩,
        k.q_mem_corner_iff.mpr (hs _ _).symm⟩
    · rintro ⟨c, hac, hc⟩
      obtain ⟨rfl, h⟩ := (k.mem_corner_iff_of_mem_P ha).mp hac
      rw [h, k.q_mem_corner_iff.mp hc, hs]
  rcases (k.mem_rung_iff huv).mp ha with ⟨i, ha, hi⟩ | ⟨j, t, rfl, ht⟩ <;>
    rcases (k.mem_rung_iff hwx).mp hb with ⟨i', hb, hi'⟩ | ⟨j', t', rfl, ht'⟩
  · have hii' : i ≠ i' := by
      rintro rfl
      exact hne (hi.trans hi'.symm)
    refine iff_of_false (k.anticomplete_of_ne hii' ha hb) ?_
    rintro ⟨c, hac, hbc⟩
    exact hii' (((k.mem_corner_iff_of_mem_P ha).mp hac).1.symm.trans
      ((k.mem_corner_iff_of_mem_P hb).mp hbc).1)
  · exact key ha
  · rw [G.adj_comm, key hb]
    exact exists_congr fun _ => and_comm
  · rw [k.adj_q_q_iff hQ]
    constructor
    · intro hjj'
      obtain ⟨c, hc⟩ := k.exists_corner fun l => if l = j then t else t'
      have h₁ := hc j
      have h₂ := hc j'
      rw [ite_eq_left rfl] at h₁
      rw [ite_eq_right hjj'.symm] at h₂
      exact ⟨c, h₁, h₂⟩
    · rintro ⟨c, h₁, h₂⟩ rfl
      obtain rfl := (k.q_mem_corner_iff.mp h₁).trans (k.q_mem_corner_iff.mp h₂).symm
      exact hne (ht.trans ht'.symm)

/-- A knot whose paths have odd length and whose antipaths have length one is a strip system for
`K₄`, with the ends of the paths as vertices of `K₄`. -/
theorem isJStripSystem (hP : ∀ i, Odd (pathLength (k.P i))) (hQ : ∀ j, pathLength (k.Q j) = 1) :
    IsJStripSystem G (⊤ : SimpleGraph (Fin 2 × Fin 2)) (fun u v => {x | x ∈ k.rung u v})
      k.corner := by
  refine isJStripSystem_of_rungs (fun u v huv => k.isUVRung_rung huv) (fun u v huv x hx => ?_)
    (fun u v w x huv hwx z hz hz' => ?_) (fun u x hx => ?_)
    (fun u v w x huv hwx hne a ha b hb => k.adj_iff_exists_corner hQ huv hwx hne ha hb)
    (fun u => finTwoEquiv u.1) fun u v huv => ?_
  · rw [k.mem_rung_iff (Ne.symm huv), Sym2.eq_swap]
    exact (k.mem_rung_iff huv).mp hx
  · rcases (k.mem_rung_iff huv).mp hz with ⟨i, hi, h⟩ | ⟨j, t, rfl, h⟩ <;>
      rcases (k.mem_rung_iff hwx).mp hz' with ⟨i', hi', h'⟩ | ⟨j', t', he, h'⟩
    · obtain rfl := k.eq_of_mem_P hi hi'
      exact h.trans h'.symm
    · exact absurd (k.q_mem j' t') (he ▸ k.disjoint i j' _ hi)
    · exact absurd (k.q_mem j t) (k.disjoint i' j _ hi')
    · obtain rfl := k.eq_of_mem_Q (k.q_mem j t) (he ▸ k.q_mem j' t')
      obtain rfl := k.q_injective j he
      exact h.trans h'.symm
  · rcases hx with rfl | ⟨j, rfl⟩
    · have hv : ∀ u : Fin 2 × Fin 2, u ≠ (u.1, u.2 + 1) ∧
          s(u, (u.1, u.2 + 1)) = s((u.1, 0), (u.1, 1)) := by decide
      exact ⟨_, (hv u).1, (k.mem_rung_iff (hv u).1).mpr (Or.inl ⟨_, k.p_mem _ _, (hv u).2⟩)⟩
    · obtain ⟨v, huv, hv⟩ := exists_pair u (k.sign · j)
      exact ⟨v, huv, (k.mem_rung_iff huv).mpr (Or.inr ⟨j, _, rfl, hv⟩)⟩
  · rw [finTwoEquiv.injective.eq_iff, rung]
    split_ifs with h h'
    · exact iff_of_true (hP _) h
    · exact iff_of_true (by rw [pathLength_reverse]; exact hP _) h
    · exact iff_of_false (by simp [pathLength]) h

/-- The rungs of a knot are a choice of rungs for its strip system. -/
theorem rungChoice : RungChoice G (⊤ : SimpleGraph (Fin 2 × Fin 2))
    (fun u v => {x | x ∈ k.rung u v}) k.corner k.rung := by
  refine ⟨fun u v huv => k.isUVRung_rung huv, fun u v huv => ?_⟩
  by_cases h : u.1 = v.1
  · have hs : ∀ {u v : Fin 2 × Fin 2}, u ≠ v → u.1 = v.1 →
        (u.2 = 0 ∧ v.2 = 1) ∨ (u.2 = 1 ∧ v.2 = 0) := by decide
    rw [rung, rung, ite_eq_left h, ite_eq_left h.symm, ← h]
    rcases hs huv h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hu, hv]
    · rw [ite_eq_right (by decide), ite_eq_left rfl]
    · rw [ite_eq_left rfl, ite_eq_right (by decide), List.reverse_reverse]
  · have hc : k.link v u = k.link u v := by
      unfold link
      ac_rfl
    have ht : u.2 + k.sign u.1 (k.link u v) = v.2 + k.sign v.1 (k.link u v) :=
      (link_iff _ k.sign_sum u v h _).mpr rfl
    rw [rung, rung, ite_eq_right h, ite_eq_right (Ne.symm h), List.reverse_singleton, hc, ht]

/-- If the antipaths have length one, then the rungs cover the knot. -/
theorem rungUnion_eq (hQ : ∀ j, pathLength (k.Q j) = 1) :
    rungUnion (⊤ : SimpleGraph (Fin 2 × Fin 2)) k.rung = k.verts := by
  ext x
  rw [mem_rungUnion]
  constructor
  · rintro ⟨u, v, huv, hx⟩
    rcases (k.mem_rung_iff huv).mp hx with ⟨i, hx, -⟩ | ⟨j, t, rfl, -⟩
    exacts [Or.inl ⟨i, hx⟩, Or.inr ⟨j, k.q_mem j t⟩]
  · rintro (⟨i, hx⟩ | ⟨j, hx⟩)
    · have hi : ∀ i : Fin 2, ((i, 0) : Fin 2 × Fin 2) ≠ (i, 1) := by decide
      exact ⟨(i, 0), (i, 1), hi i, (k.mem_rung_iff (hi i)).mpr (Or.inl ⟨i, hx, rfl⟩)⟩
    · obtain ⟨t, rfl⟩ := (k.mem_Q_iff (hQ j)).mp hx
      have ht : ∀ a b : Fin 2, ((0, a) : Fin 2 × Fin 2) ≠ (1, b) := by decide
      exact ⟨_, _, ht _ _, (k.mem_rung_iff (ht _ _)).mpr (Or.inr ⟨j, t, rfl, rfl⟩)⟩

end Knot

end PaperLib.PerfectGraph
