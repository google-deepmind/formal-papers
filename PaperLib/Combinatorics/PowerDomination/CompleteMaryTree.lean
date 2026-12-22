module

public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import PaperLib.Combinatorics.SpectralGraph.BalancedTree
public import Mathlib.Data.Finset.Option

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Complete $m$-ary Trees, Extended Complete $m$-ary Trees, and Subtree Decompositions

Reusable combinatorics for canonical complete $m$-ary trees $T_{m,h}$ of uniform height $h$,
their stem-extended trees $T^+_{m,h}$ obtained by attaching a degree-$1$ stem leaf $r'$ to the
root $r$, isolating subtree graph embeddings $G_i$, and bijective subset decompositions for
inductive counting.

## Main declarations

- **Canonical complete $m$-ary tree $T_{m,h}$**: `SimpleGraph.CompleteMaryVert`,
  `SimpleGraph.instDecidableEqCompleteMaryVert`, `SimpleGraph.instFintypeCompleteMaryVert`,
  `SimpleGraph.completeMaryRoot`, `SimpleGraph.completeMaryChild`,
  `SimpleGraph.instInhabitedCompleteMaryVert`, `SimpleGraph.completeMaryZeroEquiv`,
  `SimpleGraph.completeMarySuccEquiv`, `SimpleGraph.card_completeMaryVert_zero`,
  `SimpleGraph.card_completeMaryVert_succ`, `SimpleGraph.card_completeMaryVert_eq_sum`,
  `SimpleGraph.mul_card_completeMaryVert`, `SimpleGraph.card_completeMaryVert_two`,
  `SimpleGraph.completeMaryAdj`, `SimpleGraph.completeMaryTree`,
  `SimpleGraph.instDecidableRelCompleteMaryTreeAdj`, `SimpleGraph.completeMaryTree_adj_root_child`,
  `SimpleGraph.completeMaryTree_adj_child_root`, `SimpleGraph.completeMaryTree_adj_child_child`,
  `SimpleGraph.completeMaryTree_adj_succ`, `SimpleGraph.completeMaryDepth`,
  `SimpleGraph.isTree_completeMaryTree`, `SimpleGraph.vertexLength_completeMaryRoot`,
  `SimpleGraph.neighborSet_completeMaryRoot_zero`,
  `SimpleGraph.neighborSet_completeMaryRoot_succ`, `SimpleGraph.isBalancedTree_completeMaryTree`,
  `SimpleGraph.nonempty_iso_balancedTree_completeMaryTree`.
- **Extended complete $m$-ary tree $T^+_{m,h}$**: `SimpleGraph.extCompleteMaryTree`,
  `SimpleGraph.instDecidableRelExtCompleteMaryTreeAdj`, `SimpleGraph.isTree_extCompleteMaryTree`,
  `SimpleGraph.extCompleteMaryTree_stem_unique_adj`,
  `SimpleGraph.extCompleteMaryTree_adj_none_some`,
  `SimpleGraph.extCompleteMaryTree_adj_some_none`,
  `SimpleGraph.extCompleteMaryTree_adj_some_some`,
  `SimpleGraph.neighborSet_extCompleteMaryTree_none`,
  `SimpleGraph.neighborSet_extCompleteMaryTree_root`,
  `SimpleGraph.degree_extCompleteMaryTree_none`.
- **Subtree embeddings $G_i$**: `SimpleGraph.extMarySubtreeMap`,
  `SimpleGraph.extMarySubtreeEmbed`, `SimpleGraph.marySubtreeEmbed`,
  `SimpleGraph.extMarySubtreeEmbed_isolated_stem`, `SimpleGraph.marySubtreeEmbed_isolated_stem`,
  `SimpleGraph.extCompleteMaryTree_stem_adj_unique`,
  `SimpleGraph.extMarySubtreeEmbed_inj_on_some`, `SimpleGraph.marySubtreeEmbed_inj_on_some`.
- **Subset decompositions and witnesses**: `SimpleGraph.finsetCompleteMarySuccEquiv`,
  `SimpleGraph.card_finsetCompleteMarySuccEquiv`, `SimpleGraph.finsetOptionSomeEquiv`,
  `SimpleGraph.card_finsetOptionSomeEquiv`, `SimpleGraph.finsetExtCompleteMaryNoStemSuccEquiv`,
  `SimpleGraph.card_finsetExtCompleteMaryNoStemSuccEquiv`, and concrete witnesses on
  `completeMaryTree 2 2` and `extCompleteMaryTree 2 1`.

## References

* Sviatlana Kniahnitskaya, Michele Ortiz, Olivia Ramirez, Katharine Shultis, Hays Whitlatch,
  *Counting Power Domination Sets in Complete m-ary Trees*, arXiv:2201.09111 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Canonical Complete $m$-ary Tree $T_{m,h}$ -/

section CompleteMaryTree

/-- Vertex type of the canonical complete `m`-ary tree of height `h`: a single root `Unit` at
height `0`, and `Option (Fin m × CompleteMaryVert m h)` (root `none` plus `m` child subtrees) at
height `h + 1`. -/
def CompleteMaryVert (m : ℕ) : ℕ → Type
  | 0 => Unit
  | h + 1 => Option (Fin m × CompleteMaryVert m h)

/-- Base-height equation for `SimpleGraph.CompleteMaryVert`. -/
theorem completeMaryVert_zero (m : ℕ) : CompleteMaryVert m 0 = Unit := rfl

/-- Recursive-height equation for `SimpleGraph.CompleteMaryVert`. -/
theorem completeMaryVert_succ (m h : ℕ) :
    CompleteMaryVert m (h + 1) = Option (Fin m × CompleteMaryVert m h) := rfl

/-- Decidable equality on `SimpleGraph.CompleteMaryVert m h`. -/
instance instDecidableEqCompleteMaryVert (m : ℕ) :
    ∀ h : ℕ, DecidableEq (CompleteMaryVert m h)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | h + 1 =>
    have := instDecidableEqCompleteMaryVert m h
    inferInstanceAs (DecidableEq (Option (Fin m × CompleteMaryVert m h)))

/-- Finiteness instance on `SimpleGraph.CompleteMaryVert m h`. -/
instance instFintypeCompleteMaryVert (m : ℕ) :
    ∀ h : ℕ, Fintype (CompleteMaryVert m h)
  | 0 => inferInstanceAs (Fintype Unit)
  | h + 1 =>
    have := instFintypeCompleteMaryVert m h
    inferInstanceAs (Fintype (Option (Fin m × CompleteMaryVert m h)))

/-- Canonical root vertex of `SimpleGraph.CompleteMaryVert m h`. -/
def completeMaryRoot (m : ℕ) : ∀ h : ℕ, CompleteMaryVert m h
  | 0 => ()
  | _ + 1 => none

/-- Child constructor embedding a vertex `v` at height `h` into branch `i : Fin m` at height
`h + 1`. -/
def completeMaryChild {m h : ℕ} (i : Fin m) (v : CompleteMaryVert m h) :
    CompleteMaryVert m (h + 1) :=
  some (i, v)

/-- Inhabited instance on `SimpleGraph.CompleteMaryVert m h`, witnessed by the root. -/
instance instInhabitedCompleteMaryVert (m h : ℕ) : Inhabited (CompleteMaryVert m h) :=
  ⟨completeMaryRoot m h⟩

/-- Definitional expansion of `SimpleGraph.completeMaryChild`. -/
theorem completeMaryChild_def {m h : ℕ} (i : Fin m) (v : CompleteMaryVert m h) :
    completeMaryChild i v = (some (i, v) : CompleteMaryVert m (h + 1)) := rfl

/-- Every child vertex at height `h + 1` differs from the root. -/
@[simp]
theorem completeMaryChild_ne_root {m h : ℕ} (i : Fin m) (v : CompleteMaryVert m h) :
    completeMaryChild i v ≠ completeMaryRoot m (h + 1) :=
  Option.some_ne_none (i, v)

/-- The root at height `h + 1` differs from every child vertex. -/
@[simp]
theorem completeMaryRoot_ne_child {m h : ℕ} (i : Fin m) (v : CompleteMaryVert m h) :
    completeMaryRoot m (h + 1) ≠ completeMaryChild i v :=
  (completeMaryChild_ne_root i v).symm

/-- Injectivity of `SimpleGraph.completeMaryChild` in both branch index and subtree vertex. -/
@[simp]
theorem completeMaryChild_inj {m h : ℕ} {i j : Fin m} {u v : CompleteMaryVert m h} :
    completeMaryChild i u = completeMaryChild j v ↔ i = j ∧ u = v :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩

/-- Equivalence identifying `CompleteMaryVert m 0` with `Unit`. -/
def completeMaryZeroEquiv (m : ℕ) : CompleteMaryVert m 0 ≃ Unit := Equiv.refl _

/-- Equivalence identifying `CompleteMaryVert m (h + 1)` with
`Option (Fin m × CompleteMaryVert m h)`. -/
def completeMarySuccEquiv (m h : ℕ) :
    CompleteMaryVert m (h + 1) ≃ Option (Fin m × CompleteMaryVert m h) :=
  Equiv.refl _

/-- At height `0`, the complete `m`-ary tree has `1` vertex. -/
theorem card_completeMaryVert_zero (m : ℕ) : Fintype.card (CompleteMaryVert m 0) = 1 :=
  (Fintype.card_congr (completeMaryZeroEquiv m)).trans Fintype.card_unit

/-- Recursive vertex count formula for `SimpleGraph.CompleteMaryVert m (h + 1)`. -/
theorem card_completeMaryVert_succ (m h : ℕ) :
    Fintype.card (CompleteMaryVert m (h + 1)) = 1 + m * Fintype.card (CompleteMaryVert m h) := by
  rw [Fintype.card_congr (completeMarySuccEquiv m h), Fintype.card_option, Fintype.card_prod,
    Fintype.card_fin]
  omega

/-- Geometric-sum formula for the vertex count of `SimpleGraph.CompleteMaryVert m h`. -/
theorem card_completeMaryVert_eq_sum (m h : ℕ) :
    Fintype.card (CompleteMaryVert m h) = ∑ j ∈ Finset.range (h + 1), m ^ j := by
  induction h with
  | zero => simp [card_completeMaryVert_zero]
  | succ h ih =>
    rw [card_completeMaryVert_succ, ih, Finset.mul_sum]
    simp_rw [← pow_succ']
    nth_rw 2 [Finset.sum_range_succ']
    rw [pow_zero, add_comm]

/-- Closed-form identity `(m - 1) * |T_{m,h}| = m ^ (h + 1) - 1` for `1 ≤ m`. -/
theorem mul_card_completeMaryVert (m h : ℕ) (hm : 1 ≤ m) :
    (m - 1) * Fintype.card (CompleteMaryVert m h) = m ^ (h + 1) - 1 := by
  induction h with
  | zero => rw [card_completeMaryVert_zero, mul_one, pow_one]
  | succ h ih =>
    rw [card_completeMaryVert_succ, Nat.mul_add, mul_one,
      show (m - 1) * (m * Fintype.card (CompleteMaryVert m h)) =
        m * ((m - 1) * Fintype.card (CompleteMaryVert m h)) by ring, ih]
    have hpow : 1 ≤ m ^ (h + 1) := Nat.one_le_pow (h + 1) m hm
    have hpow2 : m ≤ m ^ (h + 2) := by
      rw [pow_succ']
      exact Nat.le_mul_of_pos_right m hpow
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ', show h + 1 + 1 = h + 2 from rfl]
    omega

/-- Exact vertex count `2 ^ (h + 1) - 1` of the complete binary tree `T_{2,h}`. -/
theorem card_completeMaryVert_two (h : ℕ) :
    Fintype.card (CompleteMaryVert 2 h) = 2 ^ (h + 1) - 1 := by
  simpa using mul_card_completeMaryVert 2 h (by decide)

/-- Adjacency relation for the canonical complete `m`-ary tree of height `h`. -/
def completeMaryAdj (m : ℕ) :
    ∀ {h : ℕ}, CompleteMaryVert m h → CompleteMaryVert m h → Prop
  | 0, _, _ => False
  | _ + 1, none, none => False
  | h + 1, none, some (_, v) => v = completeMaryRoot m h
  | h + 1, some (_, u), none => u = completeMaryRoot m h
  | _ + 1, some (i, u), some (j, v) => i = j ∧ completeMaryAdj m u v

/-- Symmetry of `SimpleGraph.completeMaryAdj`. -/
theorem completeMaryAdj_symm (m : ℕ) :
    ∀ {h : ℕ} {u v : CompleteMaryVert m h}, completeMaryAdj m u v → completeMaryAdj m v u
  | 0, _, _, h => h
  | _ + 1, none, none, h => h
  | _ + 1, none, some (_, _), h => h
  | _ + 1, some (_, _), none, h => h
  | _ + 1, some (_, _), some (_, _), h => ⟨h.1.symm, completeMaryAdj_symm m h.2⟩

/-- Irreflexivity of `SimpleGraph.completeMaryAdj`. -/
theorem completeMaryAdj_loopless (m : ℕ) :
    ∀ {h : ℕ} (u : CompleteMaryVert m h), ¬ completeMaryAdj m u u
  | 0, _, h => h
  | _ + 1, none, h => h
  | _ + 1, some (_, u), h => completeMaryAdj_loopless m u h.2

/-- The canonical complete `m`-ary tree $T_{m,h}$ of height `h` on
`SimpleGraph.CompleteMaryVert m h`. -/
def completeMaryTree (m h : ℕ) : SimpleGraph (CompleteMaryVert m h) where
  Adj := completeMaryAdj m
  symm := ⟨fun _ _ h ↦ completeMaryAdj_symm m h⟩
  loopless := ⟨fun u h ↦ completeMaryAdj_loopless m u h⟩

/-- Decidability of adjacency in `SimpleGraph.completeMaryTree m h`. -/
instance instDecidableRelCompleteMaryTreeAdj (m : ℕ) :
    ∀ h : ℕ, DecidableRel (completeMaryTree m h).Adj
  | 0, _, _ => instDecidableFalse
  | h + 1, u, v =>
    have := instDecidableRelCompleteMaryTreeAdj m h
    match u, v with
    | none, none => instDecidableFalse
    | none, some (_, v') => inferInstanceAs (Decidable (v' = completeMaryRoot m h))
    | some (_, u'), none => inferInstanceAs (Decidable (u' = completeMaryRoot m h))
    | some (i, u'), some (j, v') =>
      inferInstanceAs (Decidable (i = j ∧ (completeMaryTree m h).Adj u' v'))

/-- No two vertices are adjacent in `SimpleGraph.completeMaryTree m 0`. -/
@[simp]
theorem completeMaryTree_adj_zero (m : ℕ) (u v : CompleteMaryVert m 0) :
    ¬ (completeMaryTree m 0).Adj u v := id

/-- The root of `SimpleGraph.completeMaryTree m (h + 1)` is not adjacent to itself. -/
theorem completeMaryTree_adj_root_root (m h : ℕ) :
    ¬ (completeMaryTree m (h + 1)).Adj (completeMaryRoot m (h + 1))
      (completeMaryRoot m (h + 1)) := id

/-- The root at height `h + 1` is adjacent to child `(i, v)` iff `v` is the height-`h` root. -/
@[simp, grind =]
theorem completeMaryTree_adj_root_child (m h : ℕ) (i : Fin m) (v : CompleteMaryVert m h) :
    (completeMaryTree m (h + 1)).Adj (completeMaryRoot m (h + 1)) (completeMaryChild i v) ↔
      v = completeMaryRoot m h := Iff.rfl

/-- Child `(i, u)` at height `h + 1` is adjacent to the root iff `u` is the height-`h` root. -/
@[simp, grind =]
theorem completeMaryTree_adj_child_root (m h : ℕ) (i : Fin m) (u : CompleteMaryVert m h) :
    (completeMaryTree m (h + 1)).Adj (completeMaryChild i u) (completeMaryRoot m (h + 1)) ↔
      u = completeMaryRoot m h := Iff.rfl

/-- Two children at height `h + 1` are adjacent iff they lie in the same branch `i = j` and
their underlying height-`h` vertices are adjacent. -/
@[simp, grind =]
theorem completeMaryTree_adj_child_child (m h : ℕ) (i j : Fin m)
    (u v : CompleteMaryVert m h) :
    (completeMaryTree m (h + 1)).Adj (completeMaryChild i u) (completeMaryChild j v) ↔
      i = j ∧ (completeMaryTree m h).Adj u v := Iff.rfl

/-- General adjacency characterization in `SimpleGraph.completeMaryTree m (h + 1)` in terms of
`completeMaryRoot` and `completeMaryChild`. -/
theorem completeMaryTree_adj_succ (m h : ℕ) (u v : CompleteMaryVert m (h + 1)) :
    (completeMaryTree m (h + 1)).Adj u v ↔
      (u = completeMaryRoot m (h + 1) ∧
        ∃ i, v = completeMaryChild i (completeMaryRoot m h)) ∨
      (v = completeMaryRoot m (h + 1) ∧
        ∃ i, u = completeMaryChild i (completeMaryRoot m h)) ∨
      ∃ i u' v', u = completeMaryChild i u' ∧ v = completeMaryChild i v' ∧
        (completeMaryTree m h).Adj u' v' := by
  cases u with
  | none =>
    rw [show (none : CompleteMaryVert m (h + 1)) = completeMaryRoot m (h + 1) from rfl]
    cases v with
    | none =>
      refine ⟨fun hadj ↦ False.elim (completeMaryTree_adj_root_root m h hadj), ?_⟩
      rintro (⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, _, hc, _⟩) <;>
        exact False.elim (completeMaryRoot_ne_child _ _ hc)
    | some p =>
      rcases p with ⟨i, v'⟩
      rw [show (some (i, v') : CompleteMaryVert m (h + 1)) = completeMaryChild i v' from rfl,
        completeMaryTree_adj_root_child]
      refine ⟨fun hv ↦ Or.inl ⟨rfl, i, by rw [hv]⟩, ?_⟩
      rintro (⟨_, j, hj⟩ | ⟨hnone, _⟩ | ⟨_, _, _, hnone, _⟩)
      · exact (completeMaryChild_inj.mp hj).2
      · exact False.elim (completeMaryChild_ne_root _ _ hnone)
      · exact False.elim (completeMaryRoot_ne_child _ _ hnone)
  | some p =>
    rcases p with ⟨i, u'⟩
    rw [show (some (i, u') : CompleteMaryVert m (h + 1)) = completeMaryChild i u' from rfl]
    cases v with
    | none =>
      rw [show (none : CompleteMaryVert m (h + 1)) = completeMaryRoot m (h + 1) from rfl,
        completeMaryTree_adj_child_root]
      refine ⟨fun hu ↦ Or.inr (Or.inl ⟨rfl, i, by rw [hu]⟩), ?_⟩
      rintro (⟨hnone, _⟩ | ⟨_, j, hj⟩ | ⟨_, _, _, _, hnone, _⟩)
      · exact False.elim (completeMaryChild_ne_root _ _ hnone)
      · exact (completeMaryChild_inj.mp hj).2
      · exact False.elim (completeMaryRoot_ne_child _ _ hnone)
    | some q =>
      rcases q with ⟨j, v'⟩
      rw [show (some (j, v') : CompleteMaryVert m (h + 1)) = completeMaryChild j v' from rfl,
        completeMaryTree_adj_child_child]
      refine ⟨fun ⟨hij, hadj⟩ ↦ Or.inr (Or.inr ⟨i, u', v', rfl, by rw [hij], hadj⟩), ?_⟩
      rintro (⟨hnone, _⟩ | ⟨hnone, _⟩ | ⟨k, u'', v'', hu, hv, hadj⟩)
      · exact False.elim (completeMaryChild_ne_root _ _ hnone)
      · exact False.elim (completeMaryChild_ne_root _ _ hnone)
      · rcases completeMaryChild_inj.mp hu with ⟨rfl, rfl⟩
        rcases completeMaryChild_inj.mp hv with ⟨rfl, rfl⟩
        exact ⟨rfl, hadj⟩

/-- Depth of a vertex in `SimpleGraph.CompleteMaryVert m h` from `completeMaryRoot m h`. -/
def completeMaryDepth (m : ℕ) : ∀ {h : ℕ}, CompleteMaryVert m h → ℕ
  | 0, _ => 0
  | _ + 1, none => 0
  | _ + 1, some (_, v) => completeMaryDepth m v + 1

/-- The root has depth `0`. -/
@[simp]
theorem completeMaryDepth_root (m h : ℕ) :
    completeMaryDepth m (completeMaryRoot m h) = 0 := by
  cases h <;> rfl

/-- Taking child `(i, v)` increases depth by `1`. -/
@[simp]
theorem completeMaryDepth_child (m h : ℕ) (i : Fin m) (v : CompleteMaryVert m h) :
    completeMaryDepth m (completeMaryChild i v) = completeMaryDepth m v + 1 := rfl

/-- Only the root has depth `0`. -/
theorem completeMaryDepth_eq_zero_iff (m : ℕ) :
    ∀ {h : ℕ} {v : CompleteMaryVert m h}, completeMaryDepth m v = 0 ↔ v = completeMaryRoot m h
  | 0, () => ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | _ + 1, none => ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | _ + 1, some (_, _) => by simp [completeMaryDepth, completeMaryRoot]

/-- Every vertex at height `h` has depth at most `h`. -/
theorem completeMaryDepth_le (m : ℕ) :
    ∀ {h : ℕ} (v : CompleteMaryVert m h), completeMaryDepth m v ≤ h
  | 0, _ => Nat.le_refl 0
  | _ + 1, none => Nat.zero_le _
  | _ + 1, some (_, v') => Nat.succ_le_succ (completeMaryDepth_le m v')

private theorem completeMaryDepth_diff_of_adj (m : ℕ) :
    ∀ {h : ℕ} {u v : CompleteMaryVert m h}, (completeMaryTree m h).Adj u v →
      completeMaryDepth m v = completeMaryDepth m u + 1 ∨
        completeMaryDepth m u = completeMaryDepth m v + 1
  | 0, _, _, hadj => False.elim hadj
  | h + 1, none, none, hadj => False.elim hadj
  | h + 1, none, some (i, v'), hadj => by
    have hv : v' = completeMaryRoot m h := hadj
    subst hv
    left
    change completeMaryDepth m (completeMaryChild i (completeMaryRoot m h)) =
      completeMaryDepth m (completeMaryRoot m (h + 1)) + 1
    simp
  | h + 1, some (i, u'), none, hadj => by
    have hu : u' = completeMaryRoot m h := hadj
    subst hu
    right
    change completeMaryDepth m (completeMaryChild i (completeMaryRoot m h)) =
      completeMaryDepth m (completeMaryRoot m (h + 1)) + 1
    simp
  | h + 1, some (i, u'), some (j, v'), hadj => by
    rcases completeMaryDepth_diff_of_adj m hadj.2 with h1 | h1
    · left
      change completeMaryDepth m v' + 1 = completeMaryDepth m u' + 1 + 1
      omega
    · right
      change completeMaryDepth m u' + 1 = completeMaryDepth m v' + 1 + 1
      omega

private theorem completeMaryTree_exists_walk_root (m : ℕ) :
    ∀ {h : ℕ} (v : CompleteMaryVert m h),
      ∃ p : (completeMaryTree m h).Walk (completeMaryRoot m h) v,
        p.length = completeMaryDepth m v
  | 0, () => ⟨.nil, rfl⟩
  | h + 1, none => ⟨.nil, rfl⟩
  | h + 1, some (i, v') => by
    obtain ⟨p, hp⟩ := completeMaryTree_exists_walk_root m v'
    let f : completeMaryTree m h →g completeMaryTree m (h + 1) :=
      ⟨completeMaryChild i, fun {a b} hab ↦ (completeMaryTree_adj_child_child m h i i a b).mpr
        ⟨rfl, hab⟩⟩
    have hadj : (completeMaryTree m (h + 1)).Adj (completeMaryRoot m (h + 1))
        (completeMaryChild i (completeMaryRoot m h)) :=
      (completeMaryTree_adj_root_child m h i (completeMaryRoot m h)).mpr rfl
    exact ⟨Walk.cons hadj (p.map f),
      (Walk.length_cons hadj (p.map f)).trans (congrArg (· + 1) ((p.length_map f).trans hp))⟩

private theorem completeMaryTree_adj_depth_le_unique (m : ℕ) :
    ∀ {h : ℕ} ⦃v u w : CompleteMaryVert m h⦄,
      (completeMaryTree m h).Adj v u → (completeMaryTree m h).Adj v w →
      completeMaryDepth m u ≤ completeMaryDepth m v →
      completeMaryDepth m w ≤ completeMaryDepth m v → u = w
  | 0, _, _, _, hvu, _, _, _ => False.elim hvu
  | h + 1, none, u, _, hvu, _, hdu, _ => by
    cases u with
    | none => exact False.elim hvu
    | some p =>
      change completeMaryDepth m p.2 + 1 ≤ 0 at hdu
      omega
  | h + 1, some (i, v'), u, w, hvu, hvw, hdu, hdw => by
    cases u with
    | none =>
      have hv' : v' = completeMaryRoot m h := hvu
      cases w with
      | none => rfl
      | some q =>
        rcases q with ⟨k, w'⟩
        have hadjw : (completeMaryTree m h).Adj v' w' := hvw.2
        have hdw' : completeMaryDepth m w' ≤ completeMaryDepth m v' := by
          change completeMaryDepth m w' + 1 ≤ completeMaryDepth m v' + 1 at hdw
          omega
        rw [hv', completeMaryDepth_root] at hdw'
        have hw' : w' = completeMaryRoot m h :=
          (completeMaryDepth_eq_zero_iff m).mp (Nat.eq_zero_of_le_zero hdw')
        exact False.elim ((completeMaryTree m h).loopless.irrefl _ (hv' ▸ hw' ▸ hadjw))
    | some p =>
      rcases p with ⟨j, u'⟩
      have hij : i = j := hvu.1
      have hadju : (completeMaryTree m h).Adj v' u' := hvu.2
      cases w with
      | none =>
        have hv' : v' = completeMaryRoot m h := hvw
        have hdu' : completeMaryDepth m u' ≤ completeMaryDepth m v' := by
          change completeMaryDepth m u' + 1 ≤ completeMaryDepth m v' + 1 at hdu
          omega
        rw [hv', completeMaryDepth_root] at hdu'
        have hu' : u' = completeMaryRoot m h :=
          (completeMaryDepth_eq_zero_iff m).mp (Nat.eq_zero_of_le_zero hdu')
        exact False.elim ((completeMaryTree m h).loopless.irrefl _ (hv' ▸ hu' ▸ hadju))
      | some q =>
        rcases q with ⟨k, w'⟩
        have hik : i = k := hvw.1
        have hadjw : (completeMaryTree m h).Adj v' w' := hvw.2
        have hdu' : completeMaryDepth m u' ≤ completeMaryDepth m v' := by
          change completeMaryDepth m u' + 1 ≤ completeMaryDepth m v' + 1 at hdu
          omega
        have hdw' : completeMaryDepth m w' ≤ completeMaryDepth m v' := by
          change completeMaryDepth m w' + 1 ≤ completeMaryDepth m v' + 1 at hdw
          omega
        have heq := completeMaryTree_adj_depth_le_unique m hadju hadjw hdu' hdw'
        subst hij hik heq
        rfl

/-- Every canonical complete `m`-ary tree `SimpleGraph.completeMaryTree m h` is a tree, for all
`m, h : ℕ`. -/
theorem isTree_completeMaryTree (m h : ℕ) : (completeMaryTree m h).IsTree where
  connected := Connected.mk fun u v ↦ by
    obtain ⟨pu, -⟩ := completeMaryTree_exists_walk_root m u
    obtain ⟨pv, -⟩ := completeMaryTree_exists_walk_root m v
    exact (pu.reverse.append pv).reachable
  isAcyclic :=
    isAcyclic_of_forall_adj_le_eq (completeMaryDepth m)
      (completeMaryTree_adj_depth_le_unique m)

/-- Root distance in `SimpleGraph.completeMaryTree m h` equals `SimpleGraph.completeMaryDepth`. -/
@[simp]
theorem vertexLength_completeMaryRoot (m h : ℕ) (v : CompleteMaryVert m h) :
    (completeMaryTree m h).vertexLength (completeMaryRoot m h) v = completeMaryDepth m v := by
  rw [vertexLength_def]
  have hwalk_le : ∀ {a b : CompleteMaryVert m h} (p : (completeMaryTree m h).Walk a b),
      completeMaryDepth m b ≤ completeMaryDepth m a + p.length := by
    intro a b p
    induction p with
    | nil => exact Nat.le_refl _
    | @cons x y z hxy tail ih =>
      rw [Walk.length_cons]
      rcases completeMaryDepth_diff_of_adj m hxy with hstep | hstep <;> omega
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := completeMaryTree_exists_walk_root m v
    exact hp ▸ dist_le p
  · obtain ⟨q, hq⟩ :=
      (isTree_completeMaryTree m h).connected.exists_walk_length_eq_dist (completeMaryRoot m h) v
    have hle := hwalk_le q
    rw [hq, completeMaryDepth_root, zero_add] at hle
    exact hle

private theorem completeMaryTree_children_root_succ (m h : ℕ) :
    (isTree_completeMaryTree m (h + 1)).children
        (completeMaryRoot m (h + 1)) (completeMaryRoot m (h + 1)) =
      ↑(Finset.univ.image fun i : Fin m ↦ completeMaryChild i (completeMaryRoot m h)) := by
  ext v
  rw [IsTree.mem_children_iff, IsTree.isChild_iff_adj_and_dist_eq, ← vertexLength_def,
    ← vertexLength_def, vertexLength_completeMaryRoot, vertexLength_completeMaryRoot,
    Finset.mem_coe, Finset.mem_image]
  cases v with
  | none =>
    rw [show (none : CompleteMaryVert m (h + 1)) = completeMaryRoot m (h + 1) from rfl]
    simp
  | some p =>
    rcases p with ⟨i, v'⟩
    rw [show (some (i, v') : CompleteMaryVert m (h + 1)) = completeMaryChild i v' from rfl]
    simp only [completeMaryTree_adj_root_child, completeMaryDepth_child, completeMaryDepth_root,
      zero_add, completeMaryChild_inj, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨rfl, _⟩
      exact ⟨i, rfl, rfl⟩
    · rintro ⟨j, rfl, hv⟩
      exact ⟨hv.symm, by rw [← hv]; simp⟩

private theorem completeMaryTree_children_child_succ (m h : ℕ) (i : Fin m)
    (u' : CompleteMaryVert m h) :
    (isTree_completeMaryTree m (h + 1)).children
        (completeMaryRoot m (h + 1)) (completeMaryChild i u') =
      completeMaryChild i ''
        (isTree_completeMaryTree m h).children (completeMaryRoot m h) u' := by
  ext v
  rw [IsTree.mem_children_iff, IsTree.isChild_iff_adj_and_dist_eq, ← vertexLength_def,
    ← vertexLength_def, vertexLength_completeMaryRoot, vertexLength_completeMaryRoot,
    Set.mem_image]
  cases v with
  | none =>
    rw [show (none : CompleteMaryVert m (h + 1)) = completeMaryRoot m (h + 1) from rfl]
    simp [completeMaryDepth_root, completeMaryDepth_child]
  | some p =>
    rcases p with ⟨j, v'⟩
    rw [show (some (j, v') : CompleteMaryVert m (h + 1)) = completeMaryChild j v' from rfl]
    simp only [completeMaryTree_adj_child_child, completeMaryDepth_child,
      IsTree.mem_children_iff, IsTree.isChild_iff_adj_and_dist_eq, ← vertexLength_def,
      vertexLength_completeMaryRoot, completeMaryChild_inj]
    constructor
    · rintro ⟨⟨rfl, hadj⟩, hdep⟩
      exact ⟨v', ⟨hadj, by omega⟩, rfl, rfl⟩
    · rintro ⟨x, ⟨hadj, hdep⟩, rfl, rfl⟩
      exact ⟨⟨rfl, hadj⟩, by omega⟩

/-- Every vertex at depth strictly less than `h` in `completeMaryTree m h` has finitely many
children of exact cardinality `m`. -/
theorem completeMaryTree_children_ncard_of_lt (m : ℕ) :
    ∀ {h : ℕ} (v : CompleteMaryVert m h), completeMaryDepth m v < h →
      ((isTree_completeMaryTree m h).children (completeMaryRoot m h) v).Finite ∧
      ((isTree_completeMaryTree m h).children (completeMaryRoot m h) v).ncard = m
  | 0, v, hv => False.elim (Nat.not_lt_zero _ hv)
  | h + 1, none, _ => by
    change ((isTree_completeMaryTree m (h + 1)).children
        (completeMaryRoot m (h + 1)) (completeMaryRoot m (h + 1))).Finite ∧
      ((isTree_completeMaryTree m (h + 1)).children
        (completeMaryRoot m (h + 1)) (completeMaryRoot m (h + 1))).ncard = m
    rw [completeMaryTree_children_root_succ]
    refine ⟨Finset.finite_toSet _, ?_⟩
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ fun i j hij ↦
      (completeMaryChild_inj.mp hij).1, Finset.card_fin]
  | h + 1, some (i, v'), hv => by
    have hv' : completeMaryDepth m v' < h := by
      change completeMaryDepth m v' + 1 < h + 1 at hv
      omega
    obtain ⟨hfin, hcard⟩ := completeMaryTree_children_ncard_of_lt m v' hv'
    change ((isTree_completeMaryTree m (h + 1)).children
        (completeMaryRoot m (h + 1)) (completeMaryChild i v')).Finite ∧
      ((isTree_completeMaryTree m (h + 1)).children
        (completeMaryRoot m (h + 1)) (completeMaryChild i v')).ncard = m
    rw [completeMaryTree_children_child_succ]
    have hinj : Function.Injective (completeMaryChild (h := h) i) := fun _ _ hxy ↦
      (completeMaryChild_inj.mp hxy).2
    exact ⟨hfin.image _, by rw [Set.ncard_image_of_injective _ hinj, hcard]⟩

/-- Every vertex at depth `h` in `completeMaryTree m h` is a rooted leaf (has no children). -/
theorem completeMaryTree_children_eq_empty_of_eq (m : ℕ) :
    ∀ {h : ℕ} (v : CompleteMaryVert m h), completeMaryDepth m v = h →
      (isTree_completeMaryTree m h).children (completeMaryRoot m h) v = ∅
  | 0, _, _ => by
    ext w
    simp [IsTree.mem_children_iff, IsTree.isChild_iff_adj_and_dist_eq]
  | h + 1, none, hv => by
    change 0 = h + 1 at hv
    omega
  | h + 1, some (i, v'), hv => by
    have hv' : completeMaryDepth m v' = h := by
      change completeMaryDepth m v' + 1 = h + 1 at hv
      omega
    change (isTree_completeMaryTree m (h + 1)).children
      (completeMaryRoot m (h + 1)) (completeMaryChild i v') = ∅
    rw [completeMaryTree_children_child_succ,
      completeMaryTree_children_eq_empty_of_eq m v' hv', Set.image_empty]

/-- For `0 < m`, `SimpleGraph.completeMaryTree m h` rooted at `completeMaryRoot m h` is a
balanced tree of height `h` and constant branching vector `fun _ ↦ ⟨m, hm⟩`. -/
theorem isBalancedTree_completeMaryTree (m h : ℕ) (hm : 0 < m) :
    (isTree_completeMaryTree m h).IsBalancedTree (completeMaryRoot m h) h (fun _ ↦ ⟨m, hm⟩) := by
  refine (IsTree.isBalancedTree_def _ _ _ _).mpr ⟨fun v ↦ ?_, fun j v hv ↦ ?_⟩
  · rw [vertexLength_completeMaryRoot]
    exact completeMaryDepth_le m v
  · rw [vertexLength_completeMaryRoot] at hv
    exact completeMaryTree_children_ncard_of_lt m v (hv ▸ j.isLt)

/-- At height `0`, the root of `completeMaryTree m 0` has empty neighbor set. -/
@[simp]
theorem neighborSet_completeMaryRoot_zero (m : ℕ) :
    (completeMaryTree m 0).neighborSet (completeMaryRoot m 0) = ∅ := by
  ext v
  simp

/-- At height `h + 1`, the neighbor set of the root of `completeMaryTree m (h + 1)` consists of
the `m` root children `completeMaryChild i (completeMaryRoot m h)`. -/
theorem neighborSet_completeMaryRoot_succ (m h : ℕ) :
    (completeMaryTree m (h + 1)).neighborSet (completeMaryRoot m (h + 1)) =
      Set.range fun i : Fin m ↦ completeMaryChild i (completeMaryRoot m h) := by
  ext v
  rw [mem_neighborSet, Set.mem_range]
  cases v with
  | none =>
    rw [show (none : CompleteMaryVert m (h + 1)) = completeMaryRoot m (h + 1) from rfl]
    simp
  | some p =>
    rcases p with ⟨i, v'⟩
    rw [show (some (i, v') : CompleteMaryVert m (h + 1)) = completeMaryChild i v' from rfl,
      completeMaryTree_adj_root_child]
    constructor
    · rintro rfl
      exact ⟨i, rfl⟩
    · rintro ⟨j, hj⟩
      exact (completeMaryChild_inj.mp hj).2.symm

/-- For `0 < m`, `SimpleGraph.completeMaryTree m h` is isomorphic to the canonical balanced tree
`SimpleGraph.balancedTree h (fun _ ↦ ⟨m, hm⟩)`. -/
theorem nonempty_iso_balancedTree_completeMaryTree (m h : ℕ) (hm : 0 < m) :
    Nonempty (completeMaryTree m h ≃g balancedTree h (fun _ ↦ ⟨m, hm⟩)) :=
  (isBalancedTree_completeMaryTree m h hm).nonempty_iso_balancedTree

end CompleteMaryTree

/-! ### 2. Extended Complete $m$-ary Tree $T^+_{m,h}$ -/

section ExtCompleteMaryTree

/-- The extended complete `m`-ary tree $T^+_{m,h}$ on `Option (CompleteMaryVert m h)`, obtained by
attaching a stem leaf `none` to `completeMaryRoot m h` in `completeMaryTree m h`. -/
def extCompleteMaryTree (m h : ℕ) : SimpleGraph (Option (CompleteMaryVert m h)) :=
  (completeMaryTree m h).adjoinLeaf (completeMaryRoot m h)

/-- Definitional expansion of `SimpleGraph.extCompleteMaryTree`. -/
theorem extCompleteMaryTree_def (m h : ℕ) :
    extCompleteMaryTree m h = (completeMaryTree m h).adjoinLeaf (completeMaryRoot m h) := rfl

/-- Decidability of adjacency in `SimpleGraph.extCompleteMaryTree m h`. -/
instance instDecidableRelExtCompleteMaryTreeAdj (m h : ℕ) :
    DecidableRel (extCompleteMaryTree m h).Adj :=
  inferInstanceAs
    (DecidableRel ((completeMaryTree m h).adjoinLeaf (completeMaryRoot m h)).Adj)

/-- Every extended complete `m`-ary tree `SimpleGraph.extCompleteMaryTree m h` is a tree. -/
theorem isTree_extCompleteMaryTree (m h : ℕ) : (extCompleteMaryTree m h).IsTree :=
  isTree_attachLeaf (isTree_completeMaryTree m h) (completeMaryRoot m h)

/-- The stem `none` is not adjacent to itself in `SimpleGraph.extCompleteMaryTree m h`. -/
theorem extCompleteMaryTree_adj_none_none (m h : ℕ) :
    ¬ (extCompleteMaryTree m h).Adj none none :=
  attachLeaf_adj_none_none _ _

/-- Unique adjacency characterization of the stem `none` in
`SimpleGraph.extCompleteMaryTree m h`. -/
@[simp, grind =]
theorem extCompleteMaryTree_stem_unique_adj (m h : ℕ) (x : Option (CompleteMaryVert m h)) :
    (extCompleteMaryTree m h).Adj none x ↔ x = some (completeMaryRoot m h) := by
  cases x with
  | none => simp
  | some v =>
    rw [extCompleteMaryTree_def, attachLeaf_adj_none_some, Option.some.injEq]

/-- Adjacency between the stem `none` and `some v` in `SimpleGraph.extCompleteMaryTree m h`. -/
@[simp 1100, grind =]
theorem extCompleteMaryTree_adj_none_some (m h : ℕ) (v : CompleteMaryVert m h) :
    (extCompleteMaryTree m h).Adj none (some v) ↔ v = completeMaryRoot m h :=
  attachLeaf_adj_none_some _ _ _

/-- Adjacency between `some v` and the stem `none` in `SimpleGraph.extCompleteMaryTree m h`. -/
@[simp, grind =]
theorem extCompleteMaryTree_adj_some_none (m h : ℕ) (v : CompleteMaryVert m h) :
    (extCompleteMaryTree m h).Adj (some v) none ↔ v = completeMaryRoot m h :=
  attachLeaf_adj_some_none _ _ _

/-- Adjacency between non-stem vertices `some u` and `some v` in
`SimpleGraph.extCompleteMaryTree m h`. -/
@[simp, grind =]
theorem extCompleteMaryTree_adj_some_some (m h : ℕ) (u v : CompleteMaryVert m h) :
    (extCompleteMaryTree m h).Adj (some u) (some v) ↔ (completeMaryTree m h).Adj u v :=
  attachLeaf_adj_some_some _ _ _ _

/-- The neighbor set of the stem `none` in `extCompleteMaryTree m h` is
`{some (completeMaryRoot m h)}`. -/
@[simp]
theorem neighborSet_extCompleteMaryTree_none (m h : ℕ) :
    (extCompleteMaryTree m h).neighborSet none = {some (completeMaryRoot m h)} := by
  ext x
  simp [mem_neighborSet]

/-- The neighbor set of the root `some (completeMaryRoot m h)` in `extCompleteMaryTree m h` is
`insert none (Option.some '' (completeMaryTree m h).neighborSet (completeMaryRoot m h))`. -/
theorem neighborSet_extCompleteMaryTree_root (m h : ℕ) :
    (extCompleteMaryTree m h).neighborSet (some (completeMaryRoot m h)) =
      insert none (Option.some '' (completeMaryTree m h).neighborSet (completeMaryRoot m h)) := by
  ext x
  cases x with
  | none => simp [mem_neighborSet]
  | some v => simp [mem_neighborSet]

/-- The stem `none` of `SimpleGraph.extCompleteMaryTree m h` is a terminal vertex (leaf). -/
theorem isTerminalVertex_extCompleteMaryTree_none (m h : ℕ) :
    (extCompleteMaryTree m h).IsTerminalVertex none :=
  isTerminalVertex_attachLeaf_none _ _

/-- The stem `none` of `SimpleGraph.extCompleteMaryTree m h` has degree `1`. -/
@[simp]
theorem degree_extCompleteMaryTree_none (m h : ℕ) :
    (extCompleteMaryTree m h).degree none = 1 :=
  degree_attachLeaf_none _ _

end ExtCompleteMaryTree

/-! ### 3. Extended Subtree Embeddings $G_i$ -/

section SubtreeEmbeddings

/-- Vertex map sending the extended `m`-ary tree of height `h` into branch `i : Fin m` of the
extended `m`-ary tree of height `h + 1`, placing the stem `none` at the height-`(h + 1)` root
and `some v` at `some (completeMaryChild i v)`. -/
def extMarySubtreeMap (m h : ℕ) (i : Fin m) :
    Option (CompleteMaryVert m h) → Option (CompleteMaryVert m (h + 1))
  | none => some (completeMaryRoot m (h + 1))
  | some v => some (completeMaryChild i v)

/-- Evaluation of `SimpleGraph.extMarySubtreeMap` on the stem `none`. -/
@[simp]
theorem extMarySubtreeMap_none (m h : ℕ) (i : Fin m) :
    extMarySubtreeMap m h i none = some (completeMaryRoot m (h + 1)) := rfl

/-- Evaluation of `SimpleGraph.extMarySubtreeMap` on `some v`. -/
@[simp]
theorem extMarySubtreeMap_some (m h : ℕ) (i : Fin m) (v : CompleteMaryVert m h) :
    extMarySubtreeMap m h i (some v) = some (completeMaryChild i v) := rfl

/-- Injectivity of `SimpleGraph.extMarySubtreeMap m h i`. -/
theorem extMarySubtreeMap_injective (m h : ℕ) (i : Fin m) :
    Function.Injective (extMarySubtreeMap m h i) := by
  intro a b hab
  cases a <;> cases b
  · rfl
  · simp at hab
  · simp at hab
  · simp only [extMarySubtreeMap_some, Option.some.injEq, completeMaryChild_inj] at hab
    exact congrArg Option.some hab.2

/-- Graph embedding $G_i : T^+_{m,h} \hookrightarrow T^+_{m,h+1}$ onto the `i`-th extended
subtree, mapping `none` to the root `some (completeMaryRoot m (h + 1))`. -/
def extMarySubtreeEmbed (m h : ℕ) (i : Fin m) :
    extCompleteMaryTree m h ↪g extCompleteMaryTree m (h + 1) where
  toFun := extMarySubtreeMap m h i
  inj' := extMarySubtreeMap_injective m h i
  map_rel_iff' {a b} := by
    cases a <;> cases b <;> simp

/-- Evaluation of `SimpleGraph.extMarySubtreeEmbed` on the stem `none`. -/
@[simp]
theorem extMarySubtreeEmbed_none (m h : ℕ) (i : Fin m) :
    extMarySubtreeEmbed m h i none = some (completeMaryRoot m (h + 1)) := rfl

/-- Evaluation of `SimpleGraph.extMarySubtreeEmbed` on `some v`. -/
@[simp]
theorem extMarySubtreeEmbed_some (m h : ℕ) (i : Fin m) (v : CompleteMaryVert m h) :
    extMarySubtreeEmbed m h i (some v) = some (completeMaryChild i v) := rfl

/-- Vertex map sending the extended `m`-ary tree of height `h` into branch `i : Fin m` of
`completeMaryTree m (h + 1)`, placing `none` at `completeMaryRoot m (h + 1)` and `some v` at
`completeMaryChild i v`. -/
def marySubtreeMap (m h : ℕ) (i : Fin m) :
    Option (CompleteMaryVert m h) → CompleteMaryVert m (h + 1)
  | none => completeMaryRoot m (h + 1)
  | some v => completeMaryChild i v

/-- Evaluation of `SimpleGraph.marySubtreeMap` on the stem `none`. -/
@[simp]
theorem marySubtreeMap_none (m h : ℕ) (i : Fin m) :
    marySubtreeMap m h i none = completeMaryRoot m (h + 1) := rfl

/-- Evaluation of `SimpleGraph.marySubtreeMap` on `some v`. -/
@[simp]
theorem marySubtreeMap_some (m h : ℕ) (i : Fin m) (v : CompleteMaryVert m h) :
    marySubtreeMap m h i (some v) = completeMaryChild i v := rfl

/-- Injectivity of `SimpleGraph.marySubtreeMap m h i`. -/
theorem marySubtreeMap_injective (m h : ℕ) (i : Fin m) :
    Function.Injective (marySubtreeMap m h i) := by
  intro a b hab
  cases a <;> cases b
  · rfl
  · simp at hab
  · simp at hab
  · simp only [marySubtreeMap_some, completeMaryChild_inj] at hab
    exact congrArg Option.some hab.2

/-- Graph embedding $T^+_{m,h} \hookrightarrow T_{m,h+1}$ onto the `i`-th branch of
`completeMaryTree m (h + 1)` together with its root, mapping `none` to
`completeMaryRoot m (h + 1)` and `some v` to `completeMaryChild i v`. -/
def marySubtreeEmbed (m h : ℕ) (i : Fin m) :
    extCompleteMaryTree m h ↪g completeMaryTree m (h + 1) where
  toFun := marySubtreeMap m h i
  inj' := marySubtreeMap_injective m h i
  map_rel_iff' {a b} := by
    cases a <;> cases b <;> simp

/-- Evaluation of `SimpleGraph.marySubtreeEmbed` on the stem `none`. -/
@[simp]
theorem marySubtreeEmbed_none (m h : ℕ) (i : Fin m) :
    marySubtreeEmbed m h i none = completeMaryRoot m (h + 1) := rfl

/-- Evaluation of `SimpleGraph.marySubtreeEmbed` on `some v`. -/
@[simp]
theorem marySubtreeEmbed_some (m h : ℕ) (i : Fin m) (v : CompleteMaryVert m h) :
    marySubtreeEmbed m h i (some v) = completeMaryChild i v := rfl

/-- Stem degree-$1$ uniqueness in `SimpleGraph.extCompleteMaryTree m h`: any two neighbors of
`none` coincide. -/
theorem extCompleteMaryTree_stem_adj_unique (m h : ℕ) (x y : Option (CompleteMaryVert m h))
    (hx : (extCompleteMaryTree m h).Adj none x) (hy : (extCompleteMaryTree m h).Adj none y) :
    x = y := by
  rw [extCompleteMaryTree_stem_unique_adj] at hx hy
  exact hx.trans hy.symm

/-- Isolating-stem condition for `SimpleGraph.extMarySubtreeEmbed`: every neighbor in
`extCompleteMaryTree m (h + 1)` of a non-stem image vertex `extMarySubtreeEmbed m h i u`
(`u ≠ none`) lies in the image of `extMarySubtreeEmbed m h i`. -/
theorem extMarySubtreeEmbed_isolated_stem (m h : ℕ) (i : Fin m)
    (u : Option (CompleteMaryVert m h)) (hu : u ≠ none)
    (w : Option (CompleteMaryVert m (h + 1)))
    (hadj : (extCompleteMaryTree m (h + 1)).Adj (extMarySubtreeEmbed m h i u) w) :
    ∃ v : Option (CompleteMaryVert m h), extMarySubtreeEmbed m h i v = w := by
  cases u with
  | none => exact False.elim (hu rfl)
  | some u₀ =>
    cases w with
    | none => simp at hadj
    | some w' =>
      cases w' with
      | none => exact ⟨none, rfl⟩
      | some q =>
        rcases q with ⟨j, w₀⟩
        change (extCompleteMaryTree m (h + 1)).Adj
          (extMarySubtreeEmbed m h i (some u₀)) (some (completeMaryChild j w₀)) at hadj
        rw [extMarySubtreeEmbed_some, extCompleteMaryTree_adj_some_some,
          completeMaryTree_adj_child_child] at hadj
        rcases hadj with ⟨rfl, _⟩
        exact ⟨some w₀, rfl⟩

/-- Isolating-stem condition for `SimpleGraph.marySubtreeEmbed`: every neighbor in
`completeMaryTree m (h + 1)` of a non-stem image vertex `marySubtreeEmbed m h i u` (`u ≠ none`)
lies in the image of `marySubtreeEmbed m h i`. -/
theorem marySubtreeEmbed_isolated_stem (m h : ℕ) (i : Fin m)
    (u : Option (CompleteMaryVert m h)) (hu : u ≠ none)
    (w : CompleteMaryVert m (h + 1))
    (hadj : (completeMaryTree m (h + 1)).Adj (marySubtreeEmbed m h i u) w) :
    ∃ v : Option (CompleteMaryVert m h), marySubtreeEmbed m h i v = w := by
  cases u with
  | none => exact False.elim (hu rfl)
  | some u₀ =>
    cases w with
    | none => exact ⟨none, rfl⟩
    | some q =>
      rcases q with ⟨j, w₀⟩
      rw [marySubtreeEmbed_some,
        show (some (j, w₀) : CompleteMaryVert m (h + 1)) = completeMaryChild j w₀ from rfl,
        completeMaryTree_adj_child_child] at hadj
      rcases hadj with ⟨rfl, _⟩
      exact ⟨some w₀, rfl⟩

/-- Distinct subtree embeddings `extMarySubtreeEmbed m h i` and `extMarySubtreeEmbed m h j` have
disjoint non-stem images. -/
theorem extMarySubtreeEmbed_inj_on_some (m h : ℕ) {i j : Fin m} (hij : i ≠ j)
    (u v : CompleteMaryVert m h) :
    extMarySubtreeEmbed m h i (some u) ≠ extMarySubtreeEmbed m h j (some v) := by
  intro heq
  simp only [extMarySubtreeEmbed_some, Option.some.injEq, completeMaryChild_inj] at heq
  exact hij heq.1

/-- Distinct subtree embeddings `marySubtreeEmbed m h i` and `marySubtreeEmbed m h j` have
disjoint non-stem images. -/
theorem marySubtreeEmbed_inj_on_some (m h : ℕ) {i j : Fin m} (hij : i ≠ j)
    (u v : CompleteMaryVert m h) :
    marySubtreeEmbed m h i (some u) ≠ marySubtreeEmbed m h j (some v) := by
  intro heq
  simp only [marySubtreeEmbed_some, completeMaryChild_inj] at heq
  exact hij heq.1

end SubtreeEmbeddings

/-! ### 4. Subset Decomposition Equivalences and Concrete Witnesses -/

section SubsetDecomposition

/-- Embedding of `CompleteMaryVert m h` into the `i`-th branch of `CompleteMaryVert m (h + 1)`
via `SimpleGraph.completeMaryChild i`. -/
def completeMaryChildEmbedding (m h : ℕ) (i : Fin m) :
    CompleteMaryVert m h ↪ CompleteMaryVert m (h + 1) where
  toFun := completeMaryChild i
  inj' _ _ hxy := (completeMaryChild_inj.mp hxy).2

/-- Evaluation of `SimpleGraph.completeMaryChildEmbedding`. -/
@[simp]
theorem completeMaryChildEmbedding_apply (m h : ℕ) (i : Fin m) (v : CompleteMaryVert m h) :
    completeMaryChildEmbedding m h i v = completeMaryChild i v := rfl

/-- Decomposition equivalence splitting any finite vertex subset of `CompleteMaryVert m (h + 1)`
into whether `completeMaryRoot m (h + 1)` belongs to it together with its `m` branch traces in
`Finset (CompleteMaryVert m h)`. -/
def finsetCompleteMarySuccEquiv (m h : ℕ) :
    Finset (CompleteMaryVert m (h + 1)) ≃
      Bool × (Fin m → Finset (CompleteMaryVert m h)) where
  toFun S :=
    (decide (completeMaryRoot m (h + 1) ∈ S),
      fun i ↦ Finset.univ.filter fun v ↦ completeMaryChild i v ∈ S)
  invFun p :=
    (if p.1 then {completeMaryRoot m (h + 1)} else ∅) ∪
      Finset.univ.biUnion fun i ↦ (p.2 i).map (completeMaryChildEmbedding m h i)
  left_inv S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map,
      Finset.mem_filter, completeMaryChildEmbedding_apply, true_and]
    cases x with
    | none =>
      rw [show (none : CompleteMaryVert m (h + 1)) = completeMaryRoot m (h + 1) from rfl]
      simp only [completeMaryChild_ne_root, and_false, exists_false, or_false]
      by_cases hr : completeMaryRoot m (h + 1) ∈ S <;> simp [hr]
    | some q =>
      rcases q with ⟨j, w⟩
      rw [show (some (j, w) : CompleteMaryVert m (h + 1)) = completeMaryChild j w from rfl]
      have hnot : completeMaryChild j w ∉ if decide (completeMaryRoot m (h + 1) ∈ S) then
          ({completeMaryRoot m (h + 1)} : Finset (CompleteMaryVert m (h + 1))) else ∅ := by
        split_ifs <;> simp
      simp only [hnot, false_or, completeMaryChild_inj]
      exact ⟨by rintro ⟨i, v, hv, rfl, rfl⟩; exact hv, fun hw ↦ ⟨j, w, hw, rfl, rfl⟩⟩
  right_inv p := by
    rcases p with ⟨b, f⟩
    ext1
    · dsimp only
      cases b <;> simp
    · funext i
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_map, completeMaryChildEmbedding_apply, true_and]
      have hnot : completeMaryChild i v ∉
          if b = true then ({completeMaryRoot m (h + 1)} : Finset (CompleteMaryVert m (h + 1)))
          else ∅ := by
        split_ifs <;> simp
      simp only [hnot, false_or]
      constructor
      · rintro ⟨j, w, hw, heq⟩
        rcases completeMaryChild_inj.mp heq with ⟨rfl, rfl⟩
        exact hw
      · intro hv
        exact ⟨i, v, hv, rfl⟩

/-- First coordinate of `SimpleGraph.finsetCompleteMarySuccEquiv`. -/
@[simp]
theorem finsetCompleteMarySuccEquiv_fst (m h : ℕ) (S : Finset (CompleteMaryVert m (h + 1))) :
    (finsetCompleteMarySuccEquiv m h S).1 = decide (completeMaryRoot m (h + 1) ∈ S) := rfl

/-- Membership in the `i`-th branch of `SimpleGraph.finsetCompleteMarySuccEquiv`. -/
@[simp]
theorem mem_finsetCompleteMarySuccEquiv_snd (m h : ℕ)
    (S : Finset (CompleteMaryVert m (h + 1))) (i : Fin m) (v : CompleteMaryVert m h) :
    v ∈ (finsetCompleteMarySuccEquiv m h S).2 i ↔ completeMaryChild i v ∈ S := by
  simp [finsetCompleteMarySuccEquiv]

/-- Root membership characterization for `(finsetCompleteMarySuccEquiv m h).symm`. -/
@[simp]
theorem mem_finsetCompleteMarySuccEquiv_symm_root (m h : ℕ)
    (p : Bool × (Fin m → Finset (CompleteMaryVert m h))) :
    completeMaryRoot m (h + 1) ∈ (finsetCompleteMarySuccEquiv m h).symm p ↔ p.1 = true := by
  have h1 := congrArg Prod.fst ((finsetCompleteMarySuccEquiv m h).apply_symm_apply p)
  simp only [finsetCompleteMarySuccEquiv_fst] at h1
  rw [← h1]
  simp

/-- Child membership characterization for `(finsetCompleteMarySuccEquiv m h).symm`. -/
@[simp]
theorem mem_finsetCompleteMarySuccEquiv_symm_child (m h : ℕ)
    (p : Bool × (Fin m → Finset (CompleteMaryVert m h))) (i : Fin m)
    (v : CompleteMaryVert m h) :
    completeMaryChild i v ∈ (finsetCompleteMarySuccEquiv m h).symm p ↔ v ∈ p.2 i := by
  have h2 := congrFun (congrArg Prod.snd ((finsetCompleteMarySuccEquiv m h).apply_symm_apply p)) i
  rw [← mem_finsetCompleteMarySuccEquiv_snd m h ((finsetCompleteMarySuccEquiv m h).symm p) i v, h2]

/-- Cardinality preservation for `SimpleGraph.finsetCompleteMarySuccEquiv`:
`S.card` equals `(1 or 0)` plus the sum of the `m` branch subset cardinalities. -/
theorem card_finsetCompleteMarySuccEquiv (m h : ℕ)
    (S : Finset (CompleteMaryVert m (h + 1))) :
    S.card = (if (finsetCompleteMarySuccEquiv m h S).1 then 1 else 0) +
      ∑ i : Fin m, ((finsetCompleteMarySuccEquiv m h S).2 i).card := by
  let p := finsetCompleteMarySuccEquiv m h S
  have hS : S = (if p.1 then ({completeMaryRoot m (h + 1)} : Finset (CompleteMaryVert m (h + 1)))
      else ∅) ∪ Finset.univ.biUnion fun i ↦ (p.2 i).map (completeMaryChildEmbedding m h i) :=
    ((finsetCompleteMarySuccEquiv m h).symm_apply_apply S).symm
  have hdisj : Disjoint
      (if p.1 then ({completeMaryRoot m (h + 1)} : Finset (CompleteMaryVert m (h + 1))) else ∅)
      (Finset.univ.biUnion fun i ↦ (p.2 i).map (completeMaryChildEmbedding m h i)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_biUnion] at hx2
    rcases hx2 with ⟨i, -, hxi⟩
    rw [Finset.mem_map] at hxi
    rcases hxi with ⟨v, -, rfl⟩
    split_ifs at hx1 <;> simp at hx1
  have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m))
      fun i ↦ (p.2 i).map (completeMaryChildEmbedding m h i) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    rw [Finset.mem_map] at hxi hxj
    rcases hxi with ⟨u, -, rfl⟩
    rcases hxj with ⟨v, -, heq⟩
    simp only [completeMaryChildEmbedding_apply, completeMaryChild_inj] at heq
    exact hij heq.1.symm
  nth_rw 1 [hS]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpair]
  have hcard1 : (if p.1 then
      ({completeMaryRoot m (h + 1)} : Finset (CompleteMaryVert m (h + 1))) else ∅).card =
      if p.1 then 1 else 0 := by
    split_ifs <;> simp
  rw [hcard1]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.card_map (completeMaryChildEmbedding m h i)

/-- Equivalence identifying `Finset (CompleteMaryVert m h)` with stem-avoiding subsets
`{S : Finset (Option (CompleteMaryVert m h)) // none ∉ S}` via
`Finset.map Function.Embedding.some`. -/
def finsetOptionSomeEquiv (m h : ℕ) :
    Finset (CompleteMaryVert m h) ≃ {S : Finset (Option (CompleteMaryVert m h)) // none ∉ S} where
  toFun S := ⟨S.map Function.Embedding.some, by simp⟩
  invFun S := S.val.eraseNone
  left_inv S := Finset.eraseNone_map_some S
  right_inv S := Subtype.ext (by
    dsimp only
    rw [Finset.map_some_eraseNone, Finset.erase_eq_of_notMem S.property])

/-- Image finset formula for `SimpleGraph.finsetOptionSomeEquiv`. -/
theorem coe_finsetOptionSomeEquiv (m h : ℕ) (S : Finset (CompleteMaryVert m h)) :
    (finsetOptionSomeEquiv m h S).val = S.map Function.Embedding.some := rfl

/-- Membership of `some v` in `SimpleGraph.finsetOptionSomeEquiv m h S`. -/
@[simp]
theorem mem_finsetOptionSomeEquiv (m h : ℕ) (S : Finset (CompleteMaryVert m h))
    (v : CompleteMaryVert m h) :
    some v ∈ (finsetOptionSomeEquiv m h S).val ↔ v ∈ S := by
  rw [coe_finsetOptionSomeEquiv, Finset.mem_map]
  exact ⟨fun ⟨w, hw, heq⟩ ↦ Option.some_injective _ heq ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩

/-- The stem `none` never belongs to `SimpleGraph.finsetOptionSomeEquiv m h S`. -/
@[simp]
theorem none_notMem_finsetOptionSomeEquiv (m h : ℕ) (S : Finset (CompleteMaryVert m h)) :
    none ∉ (finsetOptionSomeEquiv m h S).val :=
  (finsetOptionSomeEquiv m h S).property

/-- Cardinality preservation for `SimpleGraph.finsetOptionSomeEquiv`. -/
@[simp]
theorem card_finsetOptionSomeEquiv (m h : ℕ) (S : Finset (CompleteMaryVert m h)) :
    (finsetOptionSomeEquiv m h S).val.card = S.card :=
  Finset.card_map _

/-- Membership characterization for `(finsetOptionSomeEquiv m h).symm`. -/
@[simp]
theorem mem_finsetOptionSomeEquiv_symm (m h : ℕ)
    (S : {S : Finset (Option (CompleteMaryVert m h)) // none ∉ S})
    (v : CompleteMaryVert m h) :
    v ∈ (finsetOptionSomeEquiv m h).symm S ↔ some v ∈ S.val :=
  Finset.mem_eraseNone

/-- Cardinality preservation for `(finsetOptionSomeEquiv m h).symm`. -/
@[simp]
theorem card_finsetOptionSomeEquiv_symm (m h : ℕ)
    (S : {S : Finset (Option (CompleteMaryVert m h)) // none ∉ S}) :
    ((finsetOptionSomeEquiv m h).symm S).card = S.val.card :=
  Finset.card_eraseNone_of_notMem S.property

/-- Bijective decomposition of stem-avoiding subsets of `extCompleteMaryTree m (h + 1)` across the
root `some (completeMaryRoot m (h + 1))` and `m` stem-avoiding branch subsets of
`extCompleteMaryTree m h`. -/
def finsetExtCompleteMaryNoStemSuccEquiv (m h : ℕ) :
    {S : Finset (Option (CompleteMaryVert m (h + 1))) // none ∉ S} ≃
      Bool × (Fin m → {S : Finset (Option (CompleteMaryVert m h)) // none ∉ S}) :=
  (finsetOptionSomeEquiv m (h + 1)).symm.trans
    ((finsetCompleteMarySuccEquiv m h).trans
      (Equiv.prodCongr (Equiv.refl Bool)
        (Equiv.piCongrRight fun _ ↦ finsetOptionSomeEquiv m h)))

/-- First coordinate of `SimpleGraph.finsetExtCompleteMaryNoStemSuccEquiv`. -/
@[simp]
theorem finsetExtCompleteMaryNoStemSuccEquiv_fst (m h : ℕ)
    (S : {S : Finset (Option (CompleteMaryVert m (h + 1))) // none ∉ S}) :
    (finsetExtCompleteMaryNoStemSuccEquiv m h S).1 =
      decide (some (completeMaryRoot m (h + 1)) ∈ S.val) := by
  simp [finsetExtCompleteMaryNoStemSuccEquiv]

/-- Non-stem membership in the `i`-th branch of
`SimpleGraph.finsetExtCompleteMaryNoStemSuccEquiv`. -/
@[simp]
theorem mem_finsetExtCompleteMaryNoStemSuccEquiv_snd (m h : ℕ)
    (S : {S : Finset (Option (CompleteMaryVert m (h + 1))) // none ∉ S})
    (i : Fin m) (v : CompleteMaryVert m h) :
    some v ∈ ((finsetExtCompleteMaryNoStemSuccEquiv m h S).2 i).val ↔
      extMarySubtreeEmbed m h i (some v) ∈ S.val := by
  simp [finsetExtCompleteMaryNoStemSuccEquiv]

/-- Cardinality preservation for `SimpleGraph.finsetExtCompleteMaryNoStemSuccEquiv`. -/
theorem card_finsetExtCompleteMaryNoStemSuccEquiv (m h : ℕ)
    (S : {S : Finset (Option (CompleteMaryVert m (h + 1))) // none ∉ S}) :
    S.val.card = (if (finsetExtCompleteMaryNoStemSuccEquiv m h S).1 then 1 else 0) +
      ∑ i : Fin m, ((finsetExtCompleteMaryNoStemSuccEquiv m h S).2 i).val.card := by
  have h0 : S.val.card = ((finsetOptionSomeEquiv m (h + 1)).symm S).card :=
    (card_finsetOptionSomeEquiv_symm m (h + 1) S).symm
  rw [h0, card_finsetCompleteMarySuccEquiv]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change _ = (finsetOptionSomeEquiv m h _).val.card
  rw [card_finsetOptionSomeEquiv]
  rfl

/-! #### Concrete Witnesses on $T_{2,2}$ and $T^+_{2,1}$ -/

/-- Witness: `completeMaryTree 2 2` has `7` vertices. -/
theorem card_completeMaryVert_two_two : Fintype.card (CompleteMaryVert 2 2) = 7 := by
  rw [card_completeMaryVert_two]
  decide

/-- Witness: `completeMaryTree 2 2` has `6` edges. -/
theorem card_edgeFinset_completeMaryTree_two_two :
    (completeMaryTree 2 2).edgeFinset.card = 6 := by
  have h := (isTree_completeMaryTree 2 2).card_edgeFinset
  rw [card_completeMaryVert_two_two] at h
  omega

/-- Witness: `extCompleteMaryTree 2 1` is a `4`-vertex tree with `3` edges. -/
theorem card_edgeFinset_extCompleteMaryTree_two_one :
    (extCompleteMaryTree 2 1).edgeFinset.card = 3 := by
  have h := (isTree_extCompleteMaryTree 2 1).card_edgeFinset
  rw [Fintype.card_option, card_completeMaryVert_two] at h
  omega

/-- Witness: in `extCompleteMaryTree 2 1`, the stem `none` has degree `1` while the root
`some (completeMaryRoot 2 1)` has degree `3`. -/
theorem degree_extCompleteMaryTree_two_one_root :
    (extCompleteMaryTree 2 1).degree (some (completeMaryRoot 2 1)) = 3 := by
  have hset : (extCompleteMaryTree 2 1).neighborFinset (some (completeMaryRoot 2 1)) =
      {none, some (completeMaryChild 0 (completeMaryRoot 2 0)),
        some (completeMaryChild 1 (completeMaryRoot 2 0))} := by
    ext x
    rw [mem_neighborFinset]
    rcases x with _ | (_ | ⟨i, w⟩)
    · simp
    · rw [show (none : CompleteMaryVert 2 1) = completeMaryRoot 2 1 from rfl]
      simp
    · cases w
      rw [show (some (i, PUnit.unit) : CompleteMaryVert 2 1) =
        completeMaryChild i (completeMaryRoot 2 0) from rfl]
      fin_cases i <;> simp
  rw [← card_neighborFinset_eq_degree, hset]
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]

/-- Witness: in `completeMaryTree 2 2`, sibling subtrees `0` and `1` are non-adjacent, and
`completeMaryTree 2 2` is isomorphic to `balancedTree 2 (fun _ ↦ ⟨2, by decide⟩)`. -/
theorem witness_completeMaryTree_two_two :
    ¬ (completeMaryTree 2 2).Adj
        (completeMaryChild 0 (completeMaryRoot 2 1))
        (completeMaryChild 1 (completeMaryRoot 2 1)) ∧
      Nonempty (completeMaryTree 2 2 ≃g balancedTree 2 (fun _ ↦ ⟨2, by decide⟩)) :=
  ⟨by simp, nonempty_iso_balancedTree_completeMaryTree 2 2 (by decide)⟩

end SubsetDecomposition

end SimpleGraph
