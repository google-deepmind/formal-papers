module

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
public import PaperLib.Combinatorics.SimpleGraph.DistanceBalanced

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Möbius Ladder Graphs and Circulant Reflection Automorphisms

This module defines the Möbius ladder graphs $M_{2n} = \mathrm{Cir}(2n, \{1, n\})$ on
`ZMod (2 * n)` via `SimpleGraph.circulantGraph` and establishes their symmetry, degree,
connectivity, clique-freeness, bipartiteness, metric, and line-graph distance-balance properties:

1. **Circulant reflection automorphisms (`SimpleGraph.circulantSwapIso`)**: on any additive
   commutative group `A`, the involution $z \mapsto x + y - z$ is a graph automorphism of
   `SimpleGraph.circulantGraph s` exchanging `x` and `y`, so every pair of vertices in a circulant
   graph over `A` is pairwise distance-balanced (`SimpleGraph.areDistanceBalanced_circulantGraph`).
2. **Möbius ladder graphs (`SimpleGraph.mobiusLadderGraph`)**: defined for `n : ℕ` on
   `ZMod (2 * n)` as `circulantGraph {1, (n : ZMod (2 * n))}`, with decidable adjacency, explicit
   cycle-and-rung neighbor sets, translation/reflection automorphisms, connectedness for `1 ≤ n`,
   $3$-regularity for `2 ≤ n`, triangle-freeness for `3 ≤ n`, and bipartiteness if and only if
   `Odd n` for `1 ≤ n`.
3. **Eight-vertex Möbius ladder $M_8$ (`mobiusLadderGraph 4`)**: $(8, 3, 0)$-edge-regularity,
   exact diameter `2`, exact closer-set cardinality `3` on every edge, distance balance of $M_8$,
   and explicit refutation of distance balance on its $12$-vertex line graph
   `(mobiusLadderGraph 4).lineGraph`.

## Main declarations

- `SimpleGraph.circulantShiftIso`, `SimpleGraph.circulantSwapIso`,
  `SimpleGraph.areDistanceBalanced_circulantGraph`,
  `SimpleGraph.isDistanceBalanced_circulantGraph`
- `SimpleGraph.mobiusLadderGraph`, `SimpleGraph.mobiusLadderGraph_def`,
  `SimpleGraph.mobiusLadderGraph_adj`, `SimpleGraph.instDecidableRelMobiusLadderGraphAdj`
- `SimpleGraph.connected_mobiusLadderGraph`, `SimpleGraph.neighborSet_mobiusLadderGraph`,
  `SimpleGraph.isRegularOfDegree_mobiusLadderGraph`,
  `SimpleGraph.cliqueFree_three_mobiusLadderGraph`,
  `SimpleGraph.isBipartite_mobiusLadderGraph_of_odd`,
  `SimpleGraph.not_isBipartite_mobiusLadderGraph_of_even`,
  `SimpleGraph.isBipartite_mobiusLadderGraph_iff`
- `SimpleGraph.isEdgeRegularWith_mobiusLadderGraph_four`,
  `SimpleGraph.diam_mobiusLadderGraph_four`,
  `SimpleGraph.ncard_closerSet_mobiusLadderGraph_four_of_adj`,
  `SimpleGraph.isDistanceBalanced_mobiusLadderGraph_four`,
  `SimpleGraph.not_isDistanceBalanced_lineGraph_mobiusLadderGraph_four`

## References

* Blas Fernandez, Štefko Miklavič, Safet Penjić, *On certain regular nicely distance-balanced
  graphs*, arXiv:2105.10655 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Circulant Translation and Reflection Automorphisms -/

section CirculantAutomorphisms

variable {A : Type*} [AddCommGroup A]

/-- Translation automorphism $z \mapsto z + a$ of `SimpleGraph.circulantGraph s`. -/
def circulantShiftIso (s : Set A) (a : A) : circulantGraph s ≃g circulantGraph s where
  toFun z := z + a
  invFun z := z - a
  left_inv z := add_sub_cancel_right z a
  right_inv z := sub_add_cancel z a
  map_rel_iff' := circulantGraph_adj_translate

@[simp, grind =]
theorem circulantShiftIso_apply (s : Set A) (a z : A) :
    circulantShiftIso s a z = z + a := rfl

@[simp, grind =]
theorem circulantShiftIso_symm_apply (s : Set A) (a z : A) :
    (circulantShiftIso s a).symm z = z - a := rfl

/-- Reflection automorphism $z \mapsto x + y - z$ of `SimpleGraph.circulantGraph s` on an additive
commutative group `A`, exchanging `x` and `y`. -/
def circulantSwapIso (s : Set A) (x y : A) : circulantGraph s ≃g circulantGraph s where
  toFun z := x + y - z
  invFun z := x + y - z
  left_inv z := sub_sub_cancel (x + y) z
  right_inv z := sub_sub_cancel (x + y) z
  map_rel_iff' {a b} := by
    simp only [Equiv.coe_fn_mk, circulantGraph_adj]
    have h1 : (x + y - a) - (x + y - b) = b - a := by abel
    have h2 : (x + y - b) - (x + y - a) = a - b := by abel
    have heq : x + y - a = x + y - b ↔ a = b :=
      ⟨fun h ↦ by simpa only [sub_sub_cancel] using congrArg (fun t ↦ x + y - t) h,
        fun h ↦ h ▸ rfl⟩
    rw [heq, h1, h2, or_comm]

@[simp, grind =]
theorem circulantSwapIso_apply (s : Set A) (x y z : A) :
    circulantSwapIso s x y z = x + y - z := rfl

@[simp]
theorem circulantSwapIso_symm (s : Set A) (x y : A) :
    (circulantSwapIso s x y).symm = circulantSwapIso s x y := by
  ext z; rfl

/-- `SimpleGraph.circulantSwapIso s x y` maps `x` to `y`. -/
theorem circulantSwapIso_self_left (s : Set A) (x y : A) :
    circulantSwapIso s x y x = y :=
  add_sub_cancel_left x y

/-- `SimpleGraph.circulantSwapIso s x y` maps `y` to `x`. -/
theorem circulantSwapIso_self_right (s : Set A) (x y : A) :
    circulantSwapIso s x y y = x :=
  add_sub_cancel_right x y

/-- Every pair of vertices in a circulant graph over an additive commutative group is pairwise
distance-balanced. -/
theorem areDistanceBalanced_circulantGraph (s : Set A) (x y : A) :
    (circulantGraph s).AreDistanceBalanced x y :=
  areDistanceBalanced_of_iso_swap (circulantSwapIso s x y)
    (circulantSwapIso_self_left s x y) (circulantSwapIso_self_right s x y)

/-- Every connected circulant graph on a nontrivial additive commutative group is
distance-balanced. -/
theorem isDistanceBalanced_circulantGraph [Nontrivial A] {s : Set A}
    (hconn : (circulantGraph s).Connected) : (circulantGraph s).IsDistanceBalanced := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne A
  have hed : (1 : ℕ∞) ≤ (circulantGraph s).ediam := by
    have hne : (circulantGraph s).edist u v ≠ 0 := by simpa [edist_eq_zero_iff] using huv
    exact Order.one_le_iff_ne_zero.mpr fun h0 ↦
      hne (nonpos_iff_eq_zero.mp (edist_le_ediam.trans_eq h0))
  exact ⟨hconn, le_rfl, hed, fun x y _ ↦ areDistanceBalanced_circulantGraph s x y⟩

end CirculantAutomorphisms

/-! ### 2. Möbius Ladder Graphs $M_{2n}$ -/

/-- The **Möbius ladder graph** $M_{2n} = \mathrm{Cir}(2n, \{1, n\})$ on `ZMod (2 * n)`, consisting
of the $2n$-cycle of unit steps `±1` together with the $n$ diametral rungs `+n`. -/
def mobiusLadderGraph (n : ℕ) : SimpleGraph (ZMod (2 * n)) :=
  circulantGraph ({1, (n : ZMod (2 * n))} : Set (ZMod (2 * n)))

/-- Definitional unfolding of `SimpleGraph.mobiusLadderGraph` via `SimpleGraph.circulantGraph`. -/
theorem mobiusLadderGraph_def (n : ℕ) :
    mobiusLadderGraph n = circulantGraph ({1, (n : ZMod (2 * n))} : Set (ZMod (2 * n))) := rfl

/-- Adjacency characterization in `SimpleGraph.mobiusLadderGraph n`. -/
@[simp, grind =]
theorem mobiusLadderGraph_adj {n : ℕ} {u v : ZMod (2 * n)} :
    (mobiusLadderGraph n).Adj u v ↔
      u ≠ v ∧ (u - v = 1 ∨ u - v = (n : ZMod (2 * n)) ∨
        v - u = 1 ∨ v - u = (n : ZMod (2 * n))) := by
  simp only [mobiusLadderGraph, circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    or_assoc]

/-- Decidable adjacency instance for `SimpleGraph.mobiusLadderGraph n`. -/
instance instDecidableRelMobiusLadderGraphAdj (n : ℕ) :
    DecidableRel (mobiusLadderGraph n).Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ (u - v = 1 ∨ u - v = (n : ZMod (2 * n)) ∨
      v - u = 1 ∨ v - u = (n : ZMod (2 * n))))
    mobiusLadderGraph_adj.symm

private lemma zmod_two_mul_one_ne_zero {n : ℕ} (hn : 1 ≤ n) : (1 : ZMod (2 * n)) ≠ 0 := fun h ↦ by
  have := Nat.le_of_dvd Nat.one_pos ((ZMod.natCast_eq_zero_iff 1 (2 * n)).mp (by simpa using h))
  omega

private lemma zmod_two_mul_natCast_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (n : ZMod (2 * n)) ≠ 0 := fun h ↦ by
  have := Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n (2 * n)).mp h)
  omega

private lemma zmod_two_mul_two_ne_zero {n : ℕ} (hn : 2 ≤ n) : (2 : ZMod (2 * n)) ≠ 0 := fun h ↦ by
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 (2 * n)).mp (by simpa using h))
  omega

private lemma zmod_two_mul_natCast_add_natCast (n : ℕ) :
    (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
  simpa [two_mul] using (ZMod.natCast_self (2 * n))

private lemma zmod_two_mul_neg_natCast (n : ℕ) :
    -(n : ZMod (2 * n)) = (n : ZMod (2 * n)) :=
  neg_eq_iff_add_eq_zero.mpr (zmod_two_mul_natCast_add_natCast n)

private lemma zmod_two_mul_one_ne_natCast {n : ℕ} (hn : 2 ≤ n) :
    (1 : ZMod (2 * n)) ≠ (n : ZMod (2 * n)) := fun h ↦ by
  have hsub : ((n - 1 : ℕ) : ZMod (2 * n)) = 0 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, ← h, sub_self]
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (n - 1) (2 * n)).mp hsub)
  omega

private lemma zmod_two_mul_neg_one_ne_natCast {n : ℕ} (hn : 2 ≤ n) :
    (-1 : ZMod (2 * n)) ≠ (n : ZMod (2 * n)) := fun h ↦ by
  have hadd : ((n + 1 : ℕ) : ZMod (2 * n)) = 0 := by
    rw [Nat.cast_add, Nat.cast_one, ← h, neg_add_cancel]
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (n + 1) (2 * n)).mp hadd)
  omega

/-- Unit step adjacency `i ~ i + 1` in `SimpleGraph.mobiusLadderGraph n` for `1 ≤ n`. -/
theorem mobiusLadderGraph_adj_add_one {n : ℕ} (hn : 1 ≤ n) (i : ZMod (2 * n)) :
    (mobiusLadderGraph n).Adj i (i + 1) := by
  rw [mobiusLadderGraph_adj]
  refine ⟨fun h ↦ zmod_two_mul_one_ne_zero hn ?_, Or.inr (Or.inr (Or.inl (by abel)))⟩
  simpa using congrArg (· - i) h.symm

/-- Rung adjacency `i ~ i + n` in `SimpleGraph.mobiusLadderGraph n` for `1 ≤ n`. -/
theorem mobiusLadderGraph_adj_add_rung {n : ℕ} (hn : 1 ≤ n) (i : ZMod (2 * n)) :
    (mobiusLadderGraph n).Adj i (i + (n : ZMod (2 * n))) := by
  rw [mobiusLadderGraph_adj]
  refine ⟨fun h ↦ zmod_two_mul_natCast_ne_zero hn ?_, Or.inr (Or.inr (Or.inr (by abel)))⟩
  simpa using congrArg (· - i) h.symm

/-- For `1 ≤ n`, `SimpleGraph.mobiusLadderGraph n` is connected. -/
theorem connected_mobiusLadderGraph {n : ℕ} (hn : 1 ≤ n) :
    (mobiusLadderGraph n).Connected := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hreach0 : ∀ k : ℕ, (mobiusLadderGraph n).Reachable 0 (k : ZMod (2 * n)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      exact ih.trans (mobiusLadderGraph_adj_add_one hn (k : ZMod (2 * n))).reachable
  refine Connected.mk fun u v ↦ ?_
  have hu : (mobiusLadderGraph n).Reachable 0 u := by
    simpa [ZMod.natCast_zmod_val] using hreach0 u.val
  have hv : (mobiusLadderGraph n).Reachable 0 v := by
    simpa [ZMod.natCast_zmod_val] using hreach0 v.val
  exact hu.symm.trans hv

/-- Explicit neighbor set of vertex `i` in `SimpleGraph.mobiusLadderGraph n` for `2 ≤ n`. -/
theorem neighborSet_mobiusLadderGraph {n : ℕ} (hn : 2 ≤ n) (i : ZMod (2 * n)) :
    (mobiusLadderGraph n).neighborSet i = {i + 1, i - 1, i + (n : ZMod (2 * n))} := by
  have hn1 : 1 ≤ n := by omega
  ext j
  simp only [mem_neighborSet, mobiusLadderGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, ?_⟩
  · rcases h with h | h | h | h
    · right; left; linear_combination -h
    · right; right
      calc j = i - (n : ZMod (2 * n)) := by linear_combination -h
        _ = i + (n : ZMod (2 * n)) := by rw [sub_eq_add_neg, zmod_two_mul_neg_natCast]
    · left; linear_combination h
    · right; right; linear_combination h
  · rintro (rfl | rfl | rfl)
    · exact mobiusLadderGraph_adj.mp (mobiusLadderGraph_adj_add_one hn1 i)
    · refine ⟨fun h ↦ zmod_two_mul_one_ne_zero hn1 (by linear_combination h), Or.inl (by abel)⟩
    · exact mobiusLadderGraph_adj.mp (mobiusLadderGraph_adj_add_rung hn1 i)

/-- For `2 ≤ n`, `SimpleGraph.mobiusLadderGraph n` is $3$-regular. -/
theorem isRegularOfDegree_mobiusLadderGraph {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (mobiusLadderGraph n).IsRegularOfDegree 3 := by
  have : NeZero (2 * n) := ⟨by omega⟩
  intro i
  rw [SimpleGraph.degree, ← Set.ncard_coe_finset, coe_neighborFinset,
    neighborSet_mobiusLadderGraph hn i]
  have h12 : i + 1 ≠ i - 1 := fun h ↦
    zmod_two_mul_two_ne_zero hn (by linear_combination h)
  have h13 : i + 1 ≠ i + (n : ZMod (2 * n)) := fun h ↦
    zmod_two_mul_one_ne_natCast hn (add_left_cancel h)
  have h23 : i - 1 ≠ i + (n : ZMod (2 * n)) := fun h ↦
    zmod_two_mul_neg_one_ne_natCast hn (by linear_combination h)
  rw [Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]

/-- For `3 ≤ n`, `SimpleGraph.mobiusLadderGraph n` is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_three_mobiusLadderGraph {n : ℕ} (hn : 3 ≤ n) :
    (mobiusLadderGraph n).CliqueFree 3 := by
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
  have hab_adj : (mobiusLadderGraph n).Adj a b := hs.isClique (by simp) (by simp) hab
  have hac_adj : (mobiusLadderGraph n).Adj a c := hs.isClique (by simp) (by simp) hac
  have hbc_adj : (mobiusLadderGraph n).Adj b c := hs.isClique (by simp) (by simp) hbc
  have hb_mem : b ∈ ({a + 1, a - 1, a + (n : ZMod (2 * n))} : Set (ZMod (2 * n))) := by
    rwa [← neighborSet_mobiusLadderGraph hn2 a]
  have hc_mem : c ∈ ({a + 1, a - 1, a + (n : ZMod (2 * n))} : Set (ZMod (2 * n))) := by
    rwa [← neighborSet_mobiusLadderGraph hn2 a]
  have htwo_ne_one : (2 : ZMod (2 * n)) ≠ 1 :=
    fun h ↦ zmod_two_mul_one_ne_zero hn1 (by linear_combination h)
  have htwo_ne_n : (2 : ZMod (2 * n)) ≠ (n : ZMod (2 * n)) := fun h ↦ by
    have hsub : ((n - 2 : ℕ) : ZMod (2 * n)) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_two, ← h, sub_self]
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (n - 2) (2 * n)).mp hsub)
    omega
  have hneg_two_ne_n : (-2 : ZMod (2 * n)) ≠ (n : ZMod (2 * n)) := fun h ↦ by
    have hadd : ((n + 2 : ℕ) : ZMod (2 * n)) = 0 := by
      rw [Nat.cast_add, Nat.cast_two, ← h, neg_add_cancel]
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (n + 2) (2 * n)).mp hadd)
    omega
  have hneg_two_ne_one : (-2 : ZMod (2 * n)) ≠ 1 := fun h ↦ by
    have hdvd : 2 * n ∣ 3 := (ZMod.natCast_eq_zero_iff 3 (2 * n)).mp
      (by push_cast; linear_combination -h)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  have hn_sub_one_ne_one : (n : ZMod (2 * n)) - 1 ≠ 1 :=
    fun h ↦ htwo_ne_n (by linear_combination -h)
  have hn_add_one_ne_one : (n : ZMod (2 * n)) + 1 ≠ 1 :=
    fun h ↦ zmod_two_mul_natCast_ne_zero hn1 (by linear_combination h)
  have hn_sub_one_ne_n : (n : ZMod (2 * n)) - 1 ≠ (n : ZMod (2 * n)) :=
    fun h ↦ zmod_two_mul_one_ne_zero hn1 (by linear_combination -h)
  have hn_add_one_ne_n : (n : ZMod (2 * n)) + 1 ≠ (n : ZMod (2 * n)) :=
    fun h ↦ zmod_two_mul_one_ne_zero hn1 (by linear_combination h)
  have h2n : 2 * (n : ZMod (2 * n)) = 0 := by
    simpa [two_mul] using zmod_two_mul_natCast_add_natCast n
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb_mem hc_mem
  rcases (mobiusLadderGraph_adj.mp hbc_adj) with ⟨_, hd⟩
  rcases hb_mem with rfl | rfl | rfl <;> rcases hc_mem with rfl | rfl | rfl
  · exact hbc rfl
  · rcases hd with h | h | h | h
    · exact htwo_ne_one (by linear_combination h)
    · exact htwo_ne_n (by linear_combination h)
    · exact hneg_two_ne_one (by linear_combination h)
    · exact hneg_two_ne_n (by linear_combination h)
  · rcases hd with h | h | h | h
    · exact zmod_two_mul_natCast_ne_zero hn1 (by linear_combination -h)
    · exact zmod_two_mul_one_ne_zero hn1 (by linear_combination h + h2n)
    · exact hn_sub_one_ne_one (by linear_combination h)
    · exact hn_sub_one_ne_n (by linear_combination h)
  · rcases hd with h | h | h | h
    · exact hneg_two_ne_one (by linear_combination h)
    · exact hneg_two_ne_n (by linear_combination h)
    · exact htwo_ne_one (by linear_combination h)
    · exact htwo_ne_n (by linear_combination h)
  · exact hbc rfl
  · rcases hd with h | h | h | h
    · exact hn_sub_one_ne_one (by linear_combination h + 2 * zmod_two_mul_natCast_add_natCast n -
        zmod_two_mul_natCast_add_natCast n)
    · exact hn_sub_one_ne_n (by linear_combination h + zmod_two_mul_natCast_add_natCast n)
    · exact hn_add_one_ne_one (by linear_combination h)
    · exact hn_add_one_ne_n (by linear_combination h)
  · rcases hd with h | h | h | h
    · exact hn_sub_one_ne_one (by linear_combination h)
    · exact hn_sub_one_ne_n (by linear_combination h)
    · exact zmod_two_mul_natCast_ne_zero hn1 (by linear_combination -h)
    · exact zmod_two_mul_one_ne_zero hn1 (by linear_combination h + h2n)
  · rcases hd with h | h | h | h
    · exact hn_add_one_ne_one (by linear_combination h)
    · exact hn_add_one_ne_n (by linear_combination h)
    · exact hn_sub_one_ne_one (by linear_combination h + zmod_two_mul_natCast_add_natCast n)
    · exact hn_sub_one_ne_n (by linear_combination h + zmod_two_mul_natCast_add_natCast n)
  · exact hbc rfl

/-- When `Odd n` (`1 ≤ n`), `SimpleGraph.mobiusLadderGraph n` is bipartite (colored by residue
modulo `2`). -/
theorem isBipartite_mobiusLadderGraph_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    (mobiusLadderGraph n).IsBipartite := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have : Fact (1 < 2 * n) := ⟨by omega⟩
  refine ⟨⟨fun x ↦ Fin.ofNat 2 x.val, fun {u v} huv ↦ ?_⟩⟩
  have hpar : ∀ x y : ZMod (2 * n), y = x + 1 ∨ y = x + (n : ZMod (2 * n)) →
      x.val % 2 ≠ y.val % 2 := by
    rintro x y (rfl | rfl)
    · rw [ZMod.val_add, ZMod.val_one, Nat.mod_mod_of_dvd _ ⟨n, rfl⟩]; omega
    · rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega), Nat.mod_mod_of_dvd _ ⟨n, rfl⟩]
      rcases hodd with ⟨k, rfl⟩; omega
  intro heq
  have hval : u.val % 2 = v.val % 2 := by simpa [Fin.ext_iff] using heq
  rcases (mobiusLadderGraph_adj.mp huv) with ⟨_, h | h | h | h⟩
  · exact hpar v u (.inl (by linear_combination h)) hval.symm
  · exact hpar v u (.inr (by linear_combination h)) hval.symm
  · exact hpar u v (.inl (by linear_combination h)) hval
  · exact hpar u v (.inr (by linear_combination h)) hval

/-- When `Even n` and `1 ≤ n`, `SimpleGraph.mobiusLadderGraph n` is not bipartite (witnessed by an
odd cycle of length `n + 1` along `0, 1, ..., n, 0`). -/
theorem not_isBipartite_mobiusLadderGraph_of_even {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    ¬ (mobiusLadderGraph n).IsBipartite := by
  rintro ⟨c⟩
  have hstep : ∀ k : ℕ, c ((k + 1 : ℕ) : ZMod (2 * n)) ≠ c (k : ZMod (2 * n)) := fun k ↦ by
    rw [Nat.cast_add, Nat.cast_one]
    exact (c.valid (mobiusLadderGraph_adj_add_one hn (k : ZMod (2 * n)))).symm
  have hpar : ∀ k : ℕ, (Even k → c (k : ZMod (2 * n)) = c 0) ∧
      (Odd k → c (k : ZMod (2 * n)) ≠ c 0) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨fun he ↦ ?_, fun ho ↦ ?_⟩
      · have hko : Odd k := by rcases he with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
        have h1 : (c (k : ZMod (2 * n))).val ≠ (c 0).val := fun hv ↦ ih.2 hko (Fin.ext hv)
        have h2 : (c ((k + 1 : ℕ) : ZMod (2 * n))).val ≠ (c (k : ZMod (2 * n))).val :=
          fun hv ↦ hstep k (Fin.ext hv)
        have := (c 0).isLt; have := (c (k : ZMod (2 * n))).isLt
        have := (c ((k + 1 : ℕ) : ZMod (2 * n))).isLt
        exact Fin.ext (by omega)
      · have hke : Even k := by rcases ho with ⟨m, hm⟩; exact ⟨m, by omega⟩
        exact ih.1 hke ▸ hstep k
  have hadj0n : (mobiusLadderGraph n).Adj 0 (n : ZMod (2 * n)) := by
    simpa using mobiusLadderGraph_adj_add_rung hn 0
  exact c.valid hadj0n ((hpar n).1 heven).symm

/-- For `1 ≤ n`, `SimpleGraph.mobiusLadderGraph n` is bipartite if and only if `Odd n`. -/
theorem isBipartite_mobiusLadderGraph_iff {n : ℕ} (hn : 1 ≤ n) :
    (mobiusLadderGraph n).IsBipartite ↔ Odd n :=
  ⟨fun hb ↦ Nat.not_even_iff_odd.mp fun he ↦ not_isBipartite_mobiusLadderGraph_of_even hn he hb,
    isBipartite_mobiusLadderGraph_of_odd hn⟩

/-! ### 3. The Eight-Vertex Möbius Ladder $M_8$ (`mobiusLadderGraph 4`) -/

/-- The eight-vertex Möbius ladder `mobiusLadderGraph 4` is `(8, 3, 0)`-edge-regular. -/
theorem isEdgeRegularWith_mobiusLadderGraph_four :
    (mobiusLadderGraph 4).IsEdgeRegularWith 8 3 0 := by
  refine ⟨by decide, by decide, isRegularOfDegree_mobiusLadderGraph (n := 4) (by decide),
    fun x y hxy ↦ ?_⟩
  rw [← (mobiusLadderGraph 4).card_neighborFinset_inter_eq_card_commonNeighbors]
  revert x y hxy; decide

private lemma dist_mobiusLadderGraph_four_le_two (x y : ZMod (2 * 4)) :
    (mobiusLadderGraph 4).dist x y ≤ 2 := by
  have hconn : (mobiusLadderGraph 4).Connected := connected_mobiusLadderGraph (n := 4) (by decide)
  have h0 : ∀ z : ZMod (2 * 4), (mobiusLadderGraph 4).dist 0 z ≤ 2 := fun z ↦ by
    have hz : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 := by
      revert z; decide
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [dist_self]; omega
    · exact (dist_eq_one_iff_adj.mpr (by decide)).le.trans (by decide)
    · refine (hconn.dist_triangle (u := 0) (v := 1) (w := 2)).trans ?_
      rw [dist_eq_one_iff_adj.mpr (by decide), dist_eq_one_iff_adj.mpr (by decide)]
    · refine (hconn.dist_triangle (u := 0) (v := 4) (w := 3)).trans ?_
      rw [dist_eq_one_iff_adj.mpr (by decide), dist_eq_one_iff_adj.mpr (by decide)]
    · exact (dist_eq_one_iff_adj.mpr (by decide)).le.trans (by decide)
    · refine (hconn.dist_triangle (u := 0) (v := 4) (w := 5)).trans ?_
      rw [dist_eq_one_iff_adj.mpr (by decide), dist_eq_one_iff_adj.mpr (by decide)]
    · refine (hconn.dist_triangle (u := 0) (v := 7) (w := 6)).trans ?_
      rw [dist_eq_one_iff_adj.mpr (by decide), dist_eq_one_iff_adj.mpr (by decide)]
    · exact (dist_eq_one_iff_adj.mpr (by decide)).le.trans (by decide)
  have hiso := (circulantShiftIso ({1, (4 : ZMod (2 * 4))} : Set (ZMod (2 * 4))) (-x)).dist_eq x y
  change (mobiusLadderGraph 4).dist (x + -x) (y + -x) = (mobiusLadderGraph 4).dist x y at hiso
  rw [add_neg_cancel] at hiso
  exact hiso ▸ h0 (y + -x)

/-- Exact diameter of the eight-vertex Möbius ladder `mobiusLadderGraph 4`: equals `2`. -/
theorem diam_mobiusLadderGraph_four : (mobiusLadderGraph 4).diam = 2 := by
  have hconn : (mobiusLadderGraph 4).Connected := connected_mobiusLadderGraph (n := 4) (by decide)
  have hed_ne_top : (mobiusLadderGraph 4).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  obtain ⟨u₀, v₀, hdiam⟩ := (mobiusLadderGraph 4).exists_dist_eq_diam
  refine le_antisymm (hdiam ▸ dist_mobiusLadderGraph_four_le_two u₀ v₀) ?_
  have hd02 : (mobiusLadderGraph 4).dist 0 2 = 2 := by
    have hle := dist_mobiusLadderGraph_four_le_two 0 2
    have h0 : (mobiusLadderGraph 4).dist 0 2 ≠ 0 :=
      (hconn 0 2).dist_eq_zero_iff.not.mpr (by decide)
    have h1 : (mobiusLadderGraph 4).dist 0 2 ≠ 1 :=
      dist_eq_one_iff_adj.not.mpr (by decide)
    omega
  calc 2 = (mobiusLadderGraph 4).dist 0 2 := hd02.symm
    _ ≤ (mobiusLadderGraph 4).diam := dist_le_diam hed_ne_top

/-- Every adjacent pair `(u, v)` in `mobiusLadderGraph 4` has closer-set cardinality `3`. -/
theorem ncard_closerSet_mobiusLadderGraph_four_of_adj {u v : ZMod (2 * 4)}
    (huv : (mobiusLadderGraph 4).Adj u v) :
    ((mobiusLadderGraph 4).closerSet u v).ncard = 3 := by
  have hconn : (mobiusLadderGraph 4).Connected := connected_mobiusLadderGraph (n := 4) (by decide)
  have hno_tri : ∀ a b c : ZMod (2 * 4),
      (mobiusLadderGraph 4).Adj a b → (mobiusLadderGraph 4).Adj a c →
      ¬ (mobiusLadderGraph 4).Adj c b := by decide
  have hsub : (mobiusLadderGraph 4).closerSet u v =
      insert u ((mobiusLadderGraph 4).neighborSet u \ {v}) := by
    ext z
    rw [hconn.mem_closerSet_iff, Set.mem_insert_iff, Set.mem_sdiff, mem_neighborSet,
      Set.mem_singleton_iff]
    refine ⟨fun hlt ↦ ?_, ?_⟩
    · have hle2 : (mobiusLadderGraph 4).dist z v ≤ 2 := dist_mobiusLadderGraph_four_le_two z v
      have hlt2 : (mobiusLadderGraph 4).dist z u < 2 := by omega
      interval_cases hzu : (mobiusLadderGraph 4).dist z u
      · exact .inl ((hconn z u).dist_eq_zero_iff.mp hzu)
      · exact .inr ⟨(dist_eq_one_iff_adj.mp hzu).symm, fun hzv ↦ by subst hzv; simp at hlt⟩
    · rintro (rfl | ⟨huz, hzv⟩)
      · rw [dist_self, dist_eq_one_iff_adj.mpr huv]; omega
      · rw [dist_eq_one_iff_adj.mpr huz.symm]
        have hzv0 : (mobiusLadderGraph 4).dist z v ≠ 0 :=
          (hconn z v).dist_eq_zero_iff.not.mpr hzv
        have hzv1 : (mobiusLadderGraph 4).dist z v ≠ 1 :=
          fun h1 ↦ hno_tri u v z huv huz (dist_eq_one_iff_adj.mp h1)
        omega
  have hu_notMem : u ∉ (mobiusLadderGraph 4).neighborSet u \ {v} := by simp
  rw [hsub, Set.ncard_insert_of_notMem hu_notMem,
    Set.ncard_sdiff (Set.singleton_subset_iff.mpr huv), Set.ncard_singleton,
    ← coe_neighborFinset, Set.ncard_coe_finset, ← SimpleGraph.degree,
    isRegularOfDegree_mobiusLadderGraph (n := 4) (by decide) u]

/-- The eight-vertex Möbius ladder `mobiusLadderGraph 4` is distance-balanced. -/
theorem isDistanceBalanced_mobiusLadderGraph_four :
    (mobiusLadderGraph 4).IsDistanceBalanced := by
  have : Fact (1 < 2 * 4) := ⟨by decide⟩
  exact isDistanceBalanced_circulantGraph (connected_mobiusLadderGraph (n := 4) (by decide))

/-- The $12$-vertex line graph `(mobiusLadderGraph 4).lineGraph` is not distance-balanced:
a cycle edge `s(0, 1)` and an incident rung edge `s(0, 4)` have unequal closer-set sizes. -/
theorem not_isDistanceBalanced_lineGraph_mobiusLadderGraph_four :
    ¬ (mobiusLadderGraph 4).lineGraph.IsDistanceBalanced := by
  let G := mobiusLadderGraph 4
  let e₁ : G.edgeSet := ⟨s((0 : ZMod (2 * 4)), 1), by decide⟩
  let e₂ : G.edgeSet := ⟨s((0 : ZMod (2 * 4)), 4), by decide⟩
  let f₁ : G.edgeSet := ⟨s((1 : ZMod (2 * 4)), 2), by decide⟩
  let f₂ : G.edgeSet := ⟨s((1 : ZMod (2 * 4)), 5), by decide⟩
  let f₃ : G.edgeSet := ⟨s((2 : ZMod (2 * 4)), 6), by decide⟩
  let g₁ : G.edgeSet := ⟨s((3 : ZMod (2 * 4)), 4), by decide⟩
  let g₂ : G.edgeSet := ⟨s((4 : ZMod (2 * 4)), 5), by decide⟩
  have hadj : G.lineGraph.Adj e₁ e₂ :=
    lineGraph_adj_iff_exists.mpr ⟨by decide, 0, by decide, by decide⟩
  intro hdb
  have hconn : G.lineGraph.Connected := hdb.connected
  have hbal : (G.lineGraph.closerSet e₁ e₂).ncard = (G.lineGraph.closerSet e₂ e₁).ncard :=
    (isDistanceBalanced_iff.mp hdb).2.2 e₁ e₂ hadj
  have hcov_endpoints : ∀ a b : ZMod (2 * 4), (mobiusLadderGraph 4).Adj a b →
      a ∈ ({0, 1, 2, 4, 5, 7} : Set (ZMod (2 * 4))) ∨
        b ∈ ({0, 1, 2, 4, 5, 7} : Set (ZMod (2 * 4))) := by decide
  have hdec_right : ∀ a b v : ZMod (2 * 4), (mobiusLadderGraph 4).Adj a b →
      (v = a ∨ v = b) → (v = 0 ∨ v = 4) → ¬ (0 = a ∨ 0 = b) → ¬ (1 = a ∨ 1 = b) →
      s(a, b) = s((3 : ZMod (2 * 4)), 4) ∨ s(a, b) = s((4 : ZMod (2 * 4)), 5) := by decide
  have hdec_f3 : ∀ p q : ZMod (2 * 4), (mobiusLadderGraph 4).Adj p q →
      (2 = p ∨ 2 = q ∨ 6 = p ∨ 6 = q) →
      ¬ (0 = p ∨ 0 = q ∨ 4 = p ∨ 4 = q) := by decide
  have hle2_e1 : ∀ e : G.edgeSet, G.lineGraph.dist e e₁ ≤ 2 := by
    rintro ⟨se, hse⟩
    induction se using Sym2.ind with | _ a b =>
    have hmem := hcov_endpoints a b hse
    have hstep : ∀ x y : ZMod (2 * 4), (hy : s(x, y) ∈ G.edgeSet) →
        x ∈ ({0, 1, 2, 4, 5, 7} : Set (ZMod (2 * 4))) →
        G.lineGraph.dist ⟨s(x, y), hy⟩ e₁ ≤ 2 := by
      intro x y hy hx
      by_cases h01 : (⟨s(x, y), hy⟩ : G.edgeSet) = e₁
      · rw [h01, dist_self]; omega
      · by_cases hx01 : x = 0 ∨ x = 1
        · refine (dist_eq_one_iff_adj.mpr ?_).le.trans (by decide)
          rcases hx01 with rfl | rfl
          · exact lineGraph_adj_iff_exists.mpr ⟨h01, 0, by simp, by simp [e₁]⟩
          · exact lineGraph_adj_iff_exists.mpr ⟨h01, 1, by simp, by simp [e₁]⟩
        · have hx' : x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 7 := by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; tauto
          have hvia : ∀ (mid : G.edgeSet) (v : ZMod (2 * 4)), v = x → v ∈ (mid : Sym2 _) →
              G.lineGraph.Adj mid e₁ → G.lineGraph.dist ⟨s(x, y), hy⟩ e₁ ≤ 2 := by
            intro mid v hvx hvm hme
            refine (hconn.dist_triangle (v := mid)).trans ?_
            have h1 : G.lineGraph.dist ⟨s(x, y), hy⟩ mid ≤ 1 := by
              by_cases he : (⟨s(x, y), hy⟩ : G.edgeSet) = mid
              · rw [he, dist_self]; omega
              · exact (dist_eq_one_iff_adj.mpr (lineGraph_adj_iff_exists.mpr
                  ⟨he, v, hvx ▸ Sym2.mem_mk_left x y, hvm⟩)).le
            have h2 := dist_eq_one_iff_adj.mpr hme
            omega
          rcases hx' with rfl | rfl | rfl | rfl
          · exact hvia f₁ 2 rfl (by simp [f₁])
              (lineGraph_adj_iff_exists.mpr ⟨by decide, 1, by simp [f₁], by simp [e₁]⟩)
          · exact hvia e₂ 4 rfl (by simp [e₂]) hadj.symm
          · exact hvia f₂ 5 rfl (by simp [f₂])
              (lineGraph_adj_iff_exists.mpr ⟨by decide, 1, by simp [f₂], by simp [e₁]⟩)
          · exact hvia ⟨s((0 : ZMod (2 * 4)), 7), by decide⟩ 7 rfl (by simp)
              (lineGraph_adj_iff_exists.mpr ⟨by decide, 0, by simp, by simp [e₁]⟩)
    rcases hmem with ha | hb
    · exact hstep a b hse ha
    · have hse' : s(b, a) ∈ G.edgeSet := Sym2.eq_swap ▸ hse
      have hsym : (⟨s(a, b), hse⟩ : G.edgeSet) = ⟨s(b, a), hse'⟩ := Subtype.ext Sym2.eq_swap
      exact hsym ▸ hstep b a hse' hb
  have hsub_right : G.lineGraph.closerSet e₂ e₁ ⊆ ({e₂, g₁, g₂} : Set G.edgeSet) := by
    intro e he
    have he' : G.lineGraph.dist e e₂ < G.lineGraph.dist e e₁ := hconn.mem_closerSet_iff.mp he
    have hle := hle2_e1 e
    have hlt2 : G.lineGraph.dist e e₂ < 2 := by omega
    interval_cases hde : G.lineGraph.dist e e₂
    · exact Set.mem_insert_iff.mpr (.inl ((hconn e e₂).dist_eq_zero_iff.mp hde))
    · have hadj_e := dist_eq_one_iff_adj.mp hde
      have hnot1 : ¬ G.lineGraph.Adj e e₁ := fun ha ↦ by
        rw [dist_eq_one_iff_adj.mpr ha] at he'; omega
      rcases e with ⟨se, hse⟩
      induction se using Sym2.ind with | _ a b =>
      rw [lineGraph_adj_iff_exists] at hadj_e hnot1
      push Not at hnot1
      rcases hadj_e with ⟨_, v, hv1, hv2⟩
      have hne1 : (⟨s(a, b), hse⟩ : G.edgeSet) ≠ e₁ := fun h ↦ by
        rw [h, dist_self] at he'; omega
      have hn0 : ¬ (0 = a ∨ 0 = b) := fun h0 ↦ hnot1 hne1 0 (by simpa using h0) (by simp [e₁])
      have hn1 : ¬ (1 = a ∨ 1 = b) := fun h1 ↦ hnot1 hne1 1 (by simpa using h1) (by simp [e₁])
      rcases hdec_right a b v hse (by simpa using hv1) (by simpa [e₂] using hv2) hn0 hn1 with
        hab | hab
      · exact .inr (.inl (Subtype.ext hab))
      · exact .inr (.inr (Subtype.ext hab))
  have hsub_left : ({e₁, f₁, f₂, f₃} : Set G.edgeSet) ⊆ G.lineGraph.closerSet e₁ e₂ := by
    intro e he
    rw [hconn.mem_closerSet_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl
    · rw [dist_self, dist_eq_one_iff_adj.mpr hadj]; omega
    · rw [dist_eq_one_iff_adj.mpr (lineGraph_adj_iff_exists.mpr
        ⟨by decide, 1, by simp [f₁], by simp [e₁]⟩)]
      have h0 : G.lineGraph.dist f₁ e₂ ≠ 0 := (hconn f₁ e₂).dist_eq_zero_iff.not.mpr (by decide)
      have h1 : G.lineGraph.dist f₁ e₂ ≠ 1 := dist_eq_one_iff_adj.not.mpr fun ha ↦ by
        rcases lineGraph_adj_iff_exists.mp ha with ⟨_, v, hv1, hv2⟩
        simp only [f₁, e₂, Sym2.mem_iff] at hv1 hv2; revert v hv1 hv2; decide
      omega
    · rw [dist_eq_one_iff_adj.mpr (lineGraph_adj_iff_exists.mpr
        ⟨by decide, 1, by simp [f₂], by simp [e₁]⟩)]
      have h0 : G.lineGraph.dist f₂ e₂ ≠ 0 := (hconn f₂ e₂).dist_eq_zero_iff.not.mpr (by decide)
      have h1 : G.lineGraph.dist f₂ e₂ ≠ 1 := dist_eq_one_iff_adj.not.mpr fun ha ↦ by
        rcases lineGraph_adj_iff_exists.mp ha with ⟨_, v, hv1, hv2⟩
        simp only [f₂, e₂, Sym2.mem_iff] at hv1 hv2; revert v hv1 hv2; decide
      omega
    · have hd1 : G.lineGraph.dist f₃ e₁ ≤ 2 := hle2_e1 f₃
      have h3 : 3 ≤ G.lineGraph.dist f₃ e₂ := by
        by_contra hlt3
        interval_cases h : G.lineGraph.dist f₃ e₂
        · exact absurd ((hconn f₃ e₂).dist_eq_zero_iff.mp h) (by decide)
        · rcases lineGraph_adj_iff_exists.mp (dist_eq_one_iff_adj.mp h) with ⟨_, v, hv1, hv2⟩
          simp only [f₃, e₂, Sym2.mem_iff] at hv1 hv2; revert v hv1 hv2; decide
        · have hed2 : G.lineGraph.edist f₃ e₂ = 2 := by
            rw [← (hconn f₃ e₂).coe_dist_eq_edist, h]; rfl
          obtain ⟨_, _, w, hw1, hw2⟩ := edist_eq_two_iff.mp hed2
          rcases w with ⟨sw, hsw⟩
          induction sw using Sym2.ind with | _ p q =>
          rcases lineGraph_adj_iff_exists.mp hw1 with ⟨_, v₁, hu1, hu2⟩
          rcases lineGraph_adj_iff_exists.mp hw2 with ⟨_, v₂, hk1, hk2⟩
          have hv1 : 2 = p ∨ 2 = q ∨ 6 = p ∨ 6 = q := by
            simp only [Sym2.mem_iff] at hu2
            rcases (by simpa [f₃] using hu1 : v₁ = 2 ∨ v₁ = 6) with rfl | rfl <;> tauto
          have hv2 : 0 = p ∨ 0 = q ∨ 4 = p ∨ 4 = q := by
            simp only [Sym2.mem_iff] at hk2
            rcases (by simpa [e₂] using hk1 : v₂ = 0 ∨ v₂ = 4) with rfl | rfl <;> tauto
          exact hdec_f3 p q hsw hv1 hv2
      omega
  have hc_right : (G.lineGraph.closerSet e₂ e₁).ncard ≤ 3 :=
    (Set.ncard_le_ncard hsub_right).trans <|
      (Set.ncard_insert_le _ _).trans <| Nat.add_le_add_right
        ((Set.ncard_insert_le _ _).trans (by simp)) 1
  have hc_left : 4 ≤ (G.lineGraph.closerSet e₁ e₂).ncard := by
    have h4 : ({e₁, f₁, f₂, f₃} : Set G.edgeSet).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem
          (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide),
        Set.ncard_insert_of_notMem
          (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide),
        Set.ncard_pair (by decide)]
    calc 4 = ({e₁, f₁, f₂, f₃} : Set G.edgeSet).ncard := h4.symm
      _ ≤ (G.lineGraph.closerSet e₁ e₂).ncard := Set.ncard_le_ncard hsub_left
  omega

end SimpleGraph
