module

public import PaperLib.Combinatorics.SimpleGraph.HypercubeBandwidth.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Simplicial Order and Initial Segments on the Boolean Hypercube

This module defines the Hamming weight `PaperLib.SimpleGraph.cubeWeight` and Harper's simplicial
total order `PaperLib.SimpleGraph.simplicialLt` / `PaperLib.SimpleGraph.simplicialLe` on
`Fin n → Bool` (ordered first by increasing weight and then lexicographically with `true`
preceding `false`), the resulting canonical vertex numbering
`PaperLib.SimpleGraph.simplicialNumbering` and initial segments
`PaperLib.SimpleGraph.simplicialSegment`, and proves two core structural theorems:

1. `PaperLib.SimpleGraph.simplicialLt_insertNth_iff`: coordinate insertion `Fin.insertNth i b`
   strictly preserves the simplicial order in every coordinate `i`.
2. `PaperLib.SimpleGraph.setClosedNeighborFinset_simplicialSegment`: the closed neighborhood of
   every initial segment in `SimpleGraph.hypercubeGraph n` is again an initial segment.

It also develops complete weight-level sums `PaperLib.SimpleGraph.levelSum` and exact
vertex-boundary cardinalities
`PaperLib.SimpleGraph.setVertexBoundaryFinset_simplicialSegment_levelSum`.

## Main definitions

* `PaperLib.SimpleGraph.cubeWeight`: Hamming weight of binary vectors `Fin n → Bool`.
* `PaperLib.SimpleGraph.simplicialLt`, `PaperLib.SimpleGraph.simplicialLe`: weight-first
  lexicographic simplicial order.
* `PaperLib.SimpleGraph.simplicialIndex`, `PaperLib.SimpleGraph.simplicialNumbering`,
  `PaperLib.SimpleGraph.simplicialSegment`: simplicial rank, numbering bijection, and initial
  segments.
* `PaperLib.SimpleGraph.levelSum`: cumulative size of the first `w` weight levels.

## Main results

* `PaperLib.SimpleGraph.cubeWeight_insertNth`, `PaperLib.SimpleGraph.card_filter_cubeWeight_eq`:
  insertion identity and exact level cardinalities `n.choose w`.
* `PaperLib.SimpleGraph.simplicialLt_insertNth_iff`,
  `PaperLib.SimpleGraph.simplicialSegment_eq_of_downwardClosed`: coordinate-insertion monotonicity
  and characterization of downward-closed sets as initial segments.
* `PaperLib.SimpleGraph.setClosedNeighborFinset_simplicialSegment_downwardClosed`,
  `PaperLib.SimpleGraph.setClosedNeighborFinset_simplicialSegment`: closure of initial segments
  under closed neighborhoods in `SimpleGraph.hypercubeGraph n`.
* `PaperLib.SimpleGraph.simplicialSegment_levelSum`,
  `PaperLib.SimpleGraph.setVertexBoundaryFinset_simplicialSegment_levelSum`: level-sum initial
  segments and their vertex boundaries.

## References

* L. H. Harper, *Optimal numberings and isoperimetric problems on graphs*, J. Combin. Theory 1(3)
  (1966), 385–393. DOI: `10.1016/s0021-9800(66)80059-5`.
* L. H. Harper, *Global Methods for Combinatorial Isoperimetric Problems*, Cambridge University
  Press, 2004. DOI: `10.1017/cbo9780511616679`.
* Simone Costa, Stefano Della Fiore, *A bandwidth refinement of the Erdős distinct subset sums
  bound*, arXiv:2609.27941 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

section CubeWeight

/-- Hamming weight of a binary vector `x : Fin n → Bool`: the number of coordinates `i` with
`x i = true`. -/
def cubeWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  #(Finset.univ.filter fun i ↦ x i = true)

/-- Definitional unfolding of `PaperLib.SimpleGraph.cubeWeight`. -/
theorem cubeWeight_def {n : ℕ} (x : Fin n → Bool) :
    cubeWeight x = #(Finset.univ.filter fun i ↦ x i = true) := by
  rfl

/-- The Hamming weight of `x : Fin n → Bool` is at most `n`. -/
theorem cubeWeight_le {n : ℕ} (x : Fin n → Bool) : cubeWeight x ≤ n := by
  rw [cubeWeight_def]
  calc
    #(Finset.univ.filter fun i : Fin n ↦ x i = true) ≤ #(Finset.univ : Finset (Fin n)) :=
      Finset.card_filter_le _ _
    _ = n := Finset.card_fin n

/-- Summation formula for `PaperLib.SimpleGraph.cubeWeight` over `Fin n`. -/
theorem cubeWeight_eq_sum {n : ℕ} (x : Fin n → Bool) :
    cubeWeight x = ∑ i : Fin n, if x i = true then 1 else 0 := by
  rw [cubeWeight_def, Finset.card_filter]

/-- Inserting coordinate `b` at position `i` increases `cubeWeight` by `b.toNat`. -/
@[simp]
theorem cubeWeight_insertNth {n : ℕ} (i : Fin (n + 1)) (b : Bool) (x : Fin n → Bool) :
    cubeWeight (Fin.insertNth i b x) = cubeWeight x + b.toNat := by
  rw [cubeWeight_eq_sum, cubeWeight_eq_sum]
  conv_lhs => rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  cases b <;> simp [Nat.add_comm]

/-- Flipping a `false` coordinate to `true` increases `cubeWeight` by `1`. -/
theorem cubeWeight_update_true {n : ℕ} {x : Fin n → Bool} {i : Fin n} (hxi : x i = false) :
    cubeWeight (Function.update x i true) = cubeWeight x + 1 := by
  rw [cubeWeight_def, cubeWeight_def]
  have hset : (Finset.univ.filter fun j ↦ Function.update x i true j = true) =
      insert i (Finset.univ.filter fun j ↦ x j = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hij : j = i
    · subst hij
      simp [hxi]
    · simp [hij]
  have hnot : i ∉ Finset.univ.filter fun j ↦ x j = true := by
    simp [hxi]
  rw [hset, Finset.card_insert_of_notMem hnot, Nat.add_comm]

/-- Flipping a `true` coordinate to `false` decreases `cubeWeight` by `1`. -/
theorem cubeWeight_update_false {n : ℕ} {x : Fin n → Bool} {i : Fin n} (hxi : x i = true) :
    cubeWeight (Function.update x i false) + 1 = cubeWeight x := by
  rw [cubeWeight_def, cubeWeight_def]
  have hset : (Finset.univ.filter fun j ↦ Function.update x i false j = true) =
      (Finset.univ.filter fun j ↦ x j = true).erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hij : j = i
    · subst hij
      simp
    · simp [hij]
  have hmem : i ∈ Finset.univ.filter fun j ↦ x j = true := by
    simp [hxi]
  rw [hset, Finset.card_erase_add_one hmem]

/-- A vector has `cubeWeight x = 0` if and only if all its coordinates are `false`. -/
theorem cubeWeight_eq_zero_iff {n : ℕ} {x : Fin n → Bool} :
    cubeWeight x = 0 ↔ ∀ i : Fin n, x i = false := by
  rw [cubeWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- A vector has `0 < cubeWeight x` if and only if some coordinate is `true`. -/
theorem cubeWeight_pos_iff {n : ℕ} {x : Fin n → Bool} :
    0 < cubeWeight x ↔ ∃ i : Fin n, x i = true := by
  rw [cubeWeight_def, Finset.card_pos, Finset.Nonempty]
  simp

/-- Adjacent vertices in `hypercubeGraph n` differ in Hamming weight by `1`. -/
theorem cubeWeight_adj {n : ℕ} {x y : Fin n → Bool} (hxy : (hypercubeGraph n).Adj x y) :
    cubeWeight y = cubeWeight x + 1 ∨ cubeWeight x = cubeWeight y + 1 := by
  obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hxy
  cases hxi : x i
  · left
    simpa [hxi] using cubeWeight_update_true hxi
  · right
    simpa [hxi] using (cubeWeight_update_false hxi).symm

/-- Exact count of weight-`w` vertices in the `n`-dimensional hypercube: `n.choose w`. -/
theorem card_filter_cubeWeight_eq (n w : ℕ) :
    #(Finset.univ.filter fun x : Fin n → Bool ↦ cubeWeight x = w) = n.choose w := by
  conv_rhs => rw [← Finset.card_fin n, ← Finset.card_powersetCard w (Finset.univ : Finset (Fin n))]
  refine Finset.card_bij (fun x _ ↦ hypercubeGraphIsoSubsetHypercubeGraph n x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    simpa [hypercubeGraphIsoSubsetHypercubeGraph_apply, cubeWeight_def] using hx.2
  · intro x₁ _ x₂ _ heq
    exact (hypercubeGraphIsoSubsetHypercubeGraph n).injective heq
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    refine ⟨(hypercubeGraphIsoSubsetHypercubeGraph n).symm S, ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcard : cubeWeight ((hypercubeGraphIsoSubsetHypercubeGraph n).symm S) = S.card := by
      rw [cubeWeight_def]
      congr 1
      ext i
      simp [hypercubeGraphIsoSubsetHypercubeGraph_symm_apply]
    exact hcard.trans hS.2

end CubeWeight

section SimplicialOrder

/-- Harper's simplicial strict order on `Fin n → Bool`: vectors are ordered first by increasing
Hamming weight, and within equal weight lexicographically with `true` preceding `false` at the
first differing coordinate. -/
@[expose]
def simplicialLt {n : ℕ} (x y : Fin n → Bool) : Prop :=
  cubeWeight x < cubeWeight y ∨
    (cubeWeight x = cubeWeight y ∧ ∃ i : Fin n, (∀ j < i, x j = y j) ∧ x i = true ∧ y i = false)

/-- Harper's simplicial non-strict order on `Fin n → Bool`. -/
@[expose]
def simplicialLe {n : ℕ} (x y : Fin n → Bool) : Prop :=
  x = y ∨ simplicialLt x y

/-- Definitional unfolding of `PaperLib.SimpleGraph.simplicialLt`. -/
theorem simplicialLt_def {n : ℕ} (x y : Fin n → Bool) :
    simplicialLt x y ↔
      cubeWeight x < cubeWeight y ∨
        (cubeWeight x = cubeWeight y ∧
          ∃ i : Fin n, (∀ j < i, x j = y j) ∧ x i = true ∧ y i = false) :=
  Iff.rfl

/-- Definitional unfolding of `PaperLib.SimpleGraph.simplicialLe`. -/
theorem simplicialLe_def {n : ℕ} (x y : Fin n → Bool) :
    simplicialLe x y ↔ x = y ∨ simplicialLt x y :=
  Iff.rfl

instance (n : ℕ) : DecidableRel (simplicialLt (n := n)) :=
  fun x y ↦ inferInstanceAs (Decidable (cubeWeight x < cubeWeight y ∨
    (cubeWeight x = cubeWeight y ∧ ∃ i : Fin n, (∀ j < i, x j = y j) ∧ x i = true ∧ y i = false)))

instance (n : ℕ) : DecidableRel (simplicialLe (n := n)) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ simplicialLt x y))

/-- `PaperLib.SimpleGraph.simplicialLt` is irreflexive. -/
theorem simplicialLt_irrefl {n : ℕ} (x : Fin n → Bool) : ¬simplicialLt x x := by
  rw [simplicialLt_def]
  rintro (hlt | ⟨_, i, _, h1, h2⟩)
  · exact lt_irrefl _ hlt
  · simp [h1] at h2

/-- `PaperLib.SimpleGraph.simplicialLt` is transitive. -/
theorem simplicialLt_trans {n : ℕ} {x y z : Fin n → Bool}
    (hxy : simplicialLt x y) (hyz : simplicialLt y z) : simplicialLt x z := by
  rw [simplicialLt_def] at hxy hyz ⊢
  rcases hxy with hwx | ⟨hwx, i₁, hpre₁, hx₁, hy₁⟩ <;>
    rcases hyz with hwy | ⟨hwy, i₂, hpre₂, hy₂, hz₂⟩
  · exact Or.inl (lt_trans hwx hwy)
  · exact Or.inl (hwy ▸ hwx)
  · exact Or.inl (hwx ▸ hwy)
  · right
    refine ⟨hwx.trans hwy, ?_⟩
    rcases lt_trichotomy i₁ i₂ with h12 | rfl | h21
    · refine ⟨i₁, fun j hj ↦ (hpre₁ j hj).trans (hpre₂ j (lt_trans hj h12)), hx₁, ?_⟩
      rw [← hpre₂ i₁ h12, hy₁]
    · simp [hy₁] at hy₂
    · refine ⟨i₂, fun j hj ↦ (hpre₁ j (lt_trans hj h21)).trans (hpre₂ j hj), ?_, hz₂⟩
      rw [hpre₁ i₂ h21, hy₂]

/-- `PaperLib.SimpleGraph.simplicialLt` is asymmetric. -/
theorem simplicialLt_asymm {n : ℕ} {x y : Fin n → Bool}
    (hxy : simplicialLt x y) : ¬simplicialLt y x :=
  fun hyx ↦ simplicialLt_irrefl x (simplicialLt_trans hxy hyx)

/-- `PaperLib.SimpleGraph.simplicialLt` satisfies trichotomy. -/
theorem simplicialLt_trichotomous {n : ℕ} (x y : Fin n → Bool) :
    simplicialLt x y ∨ x = y ∨ simplicialLt y x := by
  rcases lt_trichotomy (cubeWeight x) (cubeWeight y) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · by_cases hxy : x = y
    · exact Or.inr (Or.inl hxy)
    · have hne : ∃ i : Fin n, x i ≠ y i := by
        by_contra hall
        push Not at hall
        exact hxy (funext hall)
      let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ y i
      have hS : S.Nonempty := by
        obtain ⟨i, hi⟩ := hne
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let i : Fin n := S.min' hS
      have hi_mem : x i ≠ y i := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      have hpre : ∀ j < i, x j = y j := by
        intro j hj
        by_contra hjne
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne⟩
        exact absurd (Finset.min'_le S j hjS) (not_le_of_gt hj)
      cases hxi : x i <;> cases hyi : y i
      · exact absurd (hxi.trans hyi.symm) hi_mem
      · right; right
        exact Or.inr ⟨heq.symm, i, fun j hj ↦ (hpre j hj).symm, hyi, hxi⟩
      · left
        exact Or.inr ⟨heq, i, hpre, hxi, hyi⟩
      · exact absurd (hxi.trans hyi.symm) hi_mem
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- `PaperLib.SimpleGraph.simplicialLe` is reflexive. -/
theorem simplicialLe_refl {n : ℕ} (x : Fin n → Bool) : simplicialLe x x :=
  Or.inl rfl

/-- `PaperLib.SimpleGraph.simplicialLe` is transitive. -/
theorem simplicialLe_trans {n : ℕ} {x y z : Fin n → Bool}
    (hxy : simplicialLe x y) (hyz : simplicialLe y z) : simplicialLe x z := by
  rcases hxy with rfl | hxy
  · exact hyz
  · rcases hyz with rfl | hyz
    · exact Or.inr hxy
    · exact Or.inr (simplicialLt_trans hxy hyz)

/-- `PaperLib.SimpleGraph.simplicialLe` is antisymmetric. -/
theorem simplicialLe_antisymm {n : ℕ} {x y : Fin n → Bool}
    (hxy : simplicialLe x y) (hyx : simplicialLe y x) : x = y := by
  rcases hxy with rfl | hxy
  · rfl
  · rcases hyx with rfl | hyx
    · rfl
    · exact absurd hyx (simplicialLt_asymm hxy)

/-- `PaperLib.SimpleGraph.simplicialLe` is total. -/
theorem simplicialLe_total {n : ℕ} (x y : Fin n → Bool) :
    simplicialLe x y ∨ simplicialLe y x := by
  rcases simplicialLt_trichotomous x y with h | h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Negation equivalence `¬simplicialLt x y ↔ simplicialLe y x`. -/
theorem not_simplicialLt_iff_simplicialLe {n : ℕ} {x y : Fin n → Bool} :
    ¬simplicialLt x y ↔ simplicialLe y x := by
  constructor
  · intro hnot
    rcases simplicialLt_trichotomous x y with h | rfl | h
    · exact absurd h hnot
    · exact Or.inl rfl
    · exact Or.inr h
  · rintro (rfl | hyx) hxy
    · exact simplicialLt_irrefl _ hxy
    · exact simplicialLt_asymm hyx hxy

/-- Negation equivalence `simplicialLt x y ↔ ¬simplicialLe y x`. -/
theorem simplicialLt_iff_not_simplicialLe {n : ℕ} {x y : Fin n → Bool} :
    simplicialLt x y ↔ ¬simplicialLe y x := by
  rw [← not_simplicialLt_iff_simplicialLe, not_not]

/-- Weight monotonicity under `PaperLib.SimpleGraph.simplicialLe`. -/
theorem cubeWeight_le_of_simplicialLe {n : ℕ} {x y : Fin n → Bool} (hxy : simplicialLe x y) :
    cubeWeight x ≤ cubeWeight y := by
  rcases hxy with rfl | (hlt | ⟨heq, _⟩)
  · exact le_rfl
  · exact hlt.le
  · exact heq.le

/-- Coordinate insertion `Fin.insertNth i b` preserves `PaperLib.SimpleGraph.simplicialLt`. -/
theorem simplicialLt_insertNth_iff {n : ℕ} (i : Fin (n + 1)) (b : Bool) {x y : Fin n → Bool} :
    simplicialLt (Fin.insertNth i b x) (Fin.insertNth i b y) ↔ simplicialLt x y := by
  simp only [simplicialLt_def, cubeWeight_insertNth, add_lt_add_iff_right, add_left_inj]
  constructor
  · rintro (hlt | ⟨heq, k, hpre, hk1, hk2⟩)
    · exact Or.inl hlt
    · right
      refine ⟨heq, ?_⟩
      have hne : k ≠ i := by
        intro hki
        subst hki
        simp only [Fin.insertNth_apply_same] at hk1 hk2
        exact Bool.false_ne_true (hk2.symm.trans hk1)
      obtain ⟨k₀, rfl⟩ := Fin.exists_succAbove_eq hne
      refine ⟨k₀, fun j hj ↦ ?_, ?_, ?_⟩
      · have hj' := hpre (i.succAbove j) (Fin.succAbove_lt_succAbove_iff.mpr hj)
        simpa [Fin.insertNth_apply_succAbove] using hj'
      · simpa [Fin.insertNth_apply_succAbove] using hk1
      · simpa [Fin.insertNth_apply_succAbove] using hk2
  · rintro (hlt | ⟨heq, k₀, hpre, hk1, hk2⟩)
    · exact Or.inl hlt
    · right
      refine ⟨heq, i.succAbove k₀, fun m hm ↦ ?_, ?_, ?_⟩
      · rcases eq_or_ne m i with rfl | hmi
        · simp [Fin.insertNth_apply_same]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hmi
          have hj : j < k₀ := Fin.succAbove_lt_succAbove_iff.mp hm
          simpa [Fin.insertNth_apply_succAbove] using hpre j hj
      · simpa [Fin.insertNth_apply_succAbove] using hk1
      · simpa [Fin.insertNth_apply_succAbove] using hk2

/-- Coordinate insertion `Fin.insertNth i b` preserves `PaperLib.SimpleGraph.simplicialLe`. -/
theorem simplicialLe_insertNth_iff {n : ℕ} (i : Fin (n + 1)) (b : Bool) {x y : Fin n → Bool} :
    simplicialLe (Fin.insertNth i b x) (Fin.insertNth i b y) ↔ simplicialLe x y := by
  simp only [simplicialLe_def, Fin.insertNth_inj, true_and, simplicialLt_insertNth_iff]

end SimplicialOrder

section NumberingAndSegments

/-- Zero-based simplicial rank of `x : Fin n → Bool`: the number of vertices strictly preceding
`x` in `PaperLib.SimpleGraph.simplicialLt`. -/
def simplicialIndex {n : ℕ} (x : Fin n → Bool) : ℕ :=
  #(Finset.univ.filter fun y ↦ simplicialLt y x)

/-- Definitional unfolding of `PaperLib.SimpleGraph.simplicialIndex`. -/
theorem simplicialIndex_def {n : ℕ} (x : Fin n → Bool) :
    simplicialIndex x = #(Finset.univ.filter fun y ↦ simplicialLt y x) := by
  rfl

/-- The simplicial index of any `x : Fin n → Bool` is strictly less than `2 ^ n`. -/
theorem simplicialIndex_lt {n : ℕ} (x : Fin n → Bool) : simplicialIndex x < 2 ^ n := by
  rw [simplicialIndex_def]
  have hssub : (Finset.univ.filter fun y ↦ simplicialLt y x) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    refine ⟨x, Finset.mem_univ x, ?_⟩
    simp [simplicialLt_irrefl]
  calc
    #(Finset.univ.filter fun y ↦ simplicialLt y x) < #(Finset.univ : Finset (Fin n → Bool)) :=
      Finset.card_lt_card hssub
    _ = 2 ^ n := by simp

/-- Order isomorphism property of `PaperLib.SimpleGraph.simplicialIndex`. -/
@[simp, grind =]
theorem simplicialIndex_lt_iff {n : ℕ} {x y : Fin n → Bool} :
    simplicialIndex x < simplicialIndex y ↔ simplicialLt x y := by
  constructor
  · intro hlt
    by_contra hnot
    rcases not_simplicialLt_iff_simplicialLe.mp hnot with rfl | hyx
    · exact lt_irrefl _ hlt
    · have hsub : (Finset.univ.filter fun z ↦ simplicialLt z y) ⊆
          (Finset.univ.filter fun z ↦ simplicialLt z x) := fun z hz ↦ by
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨Finset.mem_univ _, simplicialLt_trans hz.2 hyx⟩
      exact absurd hlt (not_lt_of_ge (Finset.card_le_card hsub))
  · intro hxy
    rw [simplicialIndex_def, simplicialIndex_def]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨Finset.mem_univ _, simplicialLt_trans hz.2 hxy⟩
    · refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, ?_⟩
      simp [simplicialLt_irrefl]

/-- Non-strict order isomorphism property of `PaperLib.SimpleGraph.simplicialIndex`. -/
theorem simplicialIndex_le_iff {n : ℕ} {x y : Fin n → Bool} :
    simplicialIndex x ≤ simplicialIndex y ↔ simplicialLe x y := by
  rw [← not_lt, simplicialIndex_lt_iff, not_simplicialLt_iff_simplicialLe]

/-- `PaperLib.SimpleGraph.simplicialIndex` is injective on `Fin n → Bool`. -/
theorem simplicialIndex_injective {n : ℕ} : Function.Injective (simplicialIndex (n := n)) := by
  intro x y hxy
  exact simplicialLe_antisymm
    (simplicialIndex_le_iff.mp hxy.le) (simplicialIndex_le_iff.mp hxy.ge)

/-- Canonical vertex numbering of `hypercubeGraph n` by simplicial order. -/
noncomputable def simplicialNumbering (n : ℕ) :
    (Fin n → Bool) ≃ Fin (Fintype.card (Fin n → Bool)) :=
  Equiv.ofBijective
    (fun x ↦ ⟨simplicialIndex x, by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact simplicialIndex_lt x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x y h ↦ simplicialIndex_injective (congrArg Fin.val h), (Fintype.card_fin _).symm⟩)

/-- The underlying natural value of `PaperLib.SimpleGraph.simplicialNumbering` is
`simplicialIndex`. -/
@[simp, grind =]
theorem simplicialNumbering_apply_val (n : ℕ) (x : Fin n → Bool) :
    (simplicialNumbering n x).val = simplicialIndex x := by
  rfl

/-- The initial segment of size `k` (or `min k (2 ^ n)`) in the simplicial order on `Fin n → Bool`.
-/
def simplicialSegment (n k : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x ↦ simplicialIndex x < k

/-- Definitional unfolding of `PaperLib.SimpleGraph.simplicialSegment`. -/
theorem simplicialSegment_def (n k : ℕ) :
    simplicialSegment n k = Finset.univ.filter fun x ↦ simplicialIndex x < k := by
  rfl

@[simp, grind =]
theorem mem_simplicialSegment {n k : ℕ} {x : Fin n → Bool} :
    x ∈ simplicialSegment n k ↔ simplicialIndex x < k := by
  simp [simplicialSegment_def]

@[simp]
theorem simplicialSegment_zero (n : ℕ) : simplicialSegment n 0 = ∅ := by
  ext x
  simp

theorem simplicialSegment_of_two_pow_le {n k : ℕ} (hk : 2 ^ n ≤ k) :
    simplicialSegment n k = Finset.univ := by
  ext x
  simp [lt_of_lt_of_le (simplicialIndex_lt x) hk]

@[simp]
theorem simplicialSegment_two_pow (n : ℕ) : simplicialSegment n (2 ^ n) = Finset.univ :=
  simplicialSegment_of_two_pow_le le_rfl

/-- Inclusion monotonicity of initial segments. -/
theorem simplicialSegment_mono {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    simplicialSegment n k₁ ⊆ simplicialSegment n k₂ := fun _ hx ↦
  mem_simplicialSegment.mpr (lt_of_lt_of_le (mem_simplicialSegment.mp hx) hk)

/-- Exact cardinality of `PaperLib.SimpleGraph.simplicialSegment n k` for `k ≤ 2 ^ n`. -/
theorem card_simplicialSegment {n k : ℕ} (hk : k ≤ 2 ^ n) :
    (simplicialSegment n k).card = k := by
  conv_rhs => rw [← Finset.card_range k]
  refine Finset.card_bij (fun x _ ↦ simplicialIndex x) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_range.mpr (mem_simplicialSegment.mp hx)
  · intro x₁ _ x₂ _ h
    exact simplicialIndex_injective h
  · intro j hj
    have hj_lt : j < Fintype.card (Fin n → Bool) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact lt_of_lt_of_le (Finset.mem_range.mp hj) hk
    let x : Fin n → Bool := (simplicialNumbering n).symm ⟨j, hj_lt⟩
    refine ⟨x, mem_simplicialSegment.mpr ?_, ?_⟩
    · have hval : simplicialIndex x = j := by
        rw [← simplicialNumbering_apply_val n x]
        simp [x]
      rw [hval]
      exact Finset.mem_range.mp hj
    · rw [← simplicialNumbering_apply_val n x]
      simp [x]

/-- Initial segments are downward closed under `PaperLib.SimpleGraph.simplicialLe`. -/
theorem isDownwardClosed_simplicialSegment {n k : ℕ} {x y : Fin n → Bool}
    (hx : x ∈ simplicialSegment n k) (hyx : simplicialLe y x) :
    y ∈ simplicialSegment n k :=
  mem_simplicialSegment.mpr
    (lt_of_le_of_lt (simplicialIndex_le_iff.mpr hyx) (mem_simplicialSegment.mp hx))

/-- Any downward-closed subset `S` under `PaperLib.SimpleGraph.simplicialLe` is the initial segment
`simplicialSegment n S.card`. -/
theorem simplicialSegment_eq_of_downwardClosed {n : ℕ} {S : Finset (Fin n → Bool)}
    (hdown : ∀ ⦃x y : Fin n → Bool⦄, x ∈ S → simplicialLe y x → y ∈ S) :
    S = simplicialSegment n S.card := by
  have hsub : S ⊆ simplicialSegment n S.card := fun x hx ↦ by
    rw [mem_simplicialSegment, simplicialIndex_def]
    have hssub : (Finset.univ.filter fun y ↦ simplicialLt y x) ⊂ S := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨x, hx, ?_⟩
        simp [simplicialLt_irrefl]
      · intro y hy
        rw [Finset.mem_filter] at hy
        exact hdown hx (Or.inr hy.2)
    exact Finset.card_lt_card hssub
  have hcard_le : S.card ≤ 2 ^ n := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_le_univ S
      _ = 2 ^ n := by simp
  exact Finset.eq_of_subset_of_card_le hsub (by rw [card_simplicialSegment hcard_le])

end NumberingAndSegments

section ClosedNeighborhoodSegments

/-- If `I : Finset (Fin n → Bool)` is downward closed under `PaperLib.SimpleGraph.simplicialLe`,
then its closed neighborhood in `hypercubeGraph n` is also downward closed under `simplicialLe`. -/
theorem setClosedNeighborFinset_simplicialSegment_downwardClosed {n : ℕ}
    {I : Finset (Fin n → Bool)}
    (hdown : ∀ ⦃x y : Fin n → Bool⦄, x ∈ I → simplicialLe y x → y ∈ I)
    {y z : Fin n → Bool} (hy : y ∈ setClosedNeighborFinset (hypercubeGraph n) I)
    (hzy : simplicialLe z y) :
    z ∈ setClosedNeighborFinset (hypercubeGraph n) I := by
  rcases hzy with rfl | hzy
  · exact hy
  rcases (mem_setClosedNeighborFinset (hypercubeGraph n)).mp hy with hyI | ⟨x, hxI, hxy⟩
  · exact (mem_setClosedNeighborFinset (hypercubeGraph n)).mpr
      (Or.inl (hdown hyI (Or.inr hzy)))
  by_cases hzI : z ∈ I
  · exact (mem_setClosedNeighborFinset (hypercubeGraph n)).mpr (Or.inl hzI)
  by_cases hyI : y ∈ I
  · exact (mem_setClosedNeighborFinset (hypercubeGraph n)).mpr
      (Or.inl (hdown hyI (Or.inr hzy)))
  have hxy_lt : simplicialLt x y := simplicialLt_iff_not_simplicialLe.mpr fun hyx ↦
    hyI (hdown hxI hyx)
  obtain ⟨p, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hxy
  have hxp : x p = false := by
    cases hxpf : x p
    · rfl
    · have hwt : cubeWeight (Function.update x p !(x p)) + 1 = cubeWeight x := by
        simpa [hxpf] using cubeWeight_update_false hxpf
      have hwx := cubeWeight_le_of_simplicialLe (Or.inr hxy_lt)
      omega
  have hwt_y : cubeWeight (Function.update x p !(x p)) = cubeWeight x + 1 := by
    simpa [hxp] using cubeWeight_update_true hxp
  have hwt_z_le : cubeWeight z ≤ cubeWeight x + 1 := by
    rw [← hwt_y]
    exact cubeWeight_le_of_simplicialLe (Or.inr hzy)
  rcases lt_trichotomy (cubeWeight z) (cubeWeight x) with hw_lt | hw_eq | hw_gt
  · exact (mem_setClosedNeighborFinset (hypercubeGraph n)).mpr
      (Or.inl (hdown hxI (Or.inr (Or.inl hw_lt))))
  · rcases Nat.eq_zero_or_pos (cubeWeight x) with hx0 | hx_pos
    · have hzx : z = x := funext fun j ↦ by
        have hzf := cubeWeight_eq_zero_iff.mp (hw_eq.trans hx0) j
        have hxf := cubeWeight_eq_zero_iff.mp hx0 j
        exact hzf.trans hxf.symm
      exact (mem_setClosedNeighborFinset (hypercubeGraph n)).mpr (Or.inl (hzx ▸ hxI))
    · obtain ⟨q, hzq⟩ := cubeWeight_pos_iff.mp (hw_eq.symm ▸ hx_pos)
      let u : Fin n → Bool := Function.update z q false
      have hu_wt : cubeWeight u < cubeWeight x := by
        have h1 := cubeWeight_update_false hzq
        dsimp only [u]
        omega
      have huI : u ∈ I := hdown hxI (Or.inr (Or.inl hu_wt))
      have huz : (hypercubeGraph n).Adj u z := by
        rw [adj_comm, hypercubeGraph_adj_iff_exists_update_not]
        exact ⟨q, by simp [u, hzq]⟩
      exact (mem_setClosedNeighborFinset (hypercubeGraph n)).mpr (Or.inr ⟨u, huI, huz⟩)
  · have hwt_zy : cubeWeight z = cubeWeight (Function.update x p !(x p)) := by omega
    rw [simplicialLt_def] at hzy
    rcases hzy with hlt | ⟨_, i, hpre, hzi, hyi⟩
    · exact absurd hlt (not_lt_of_ge hwt_zy.ge)
    have hip : i ≠ p := by
      intro heq
      subst heq
      simp [hxp] at hyi
    rcases lt_trichotomy p i with hpi | hpi | hip_lt
    · have hzp : z p = true := by
        rw [hpre p hpi]
        simp [hxp]
      let u : Fin n → Bool := Function.update z p false
      have hu_wt : cubeWeight u = cubeWeight x := by
        have h1 := cubeWeight_update_false hzp
        dsimp only [u]
        omega
      have hu_lt : simplicialLt u x := by
        rw [simplicialLt_def]
        right
        refine ⟨hu_wt, i, fun j hj ↦ ?_, ?_, ?_⟩
        · rcases eq_or_ne j p with rfl | hjp
          · simp [u, hxp]
          · simp only [u, Function.update_of_ne hjp]
            rw [hpre j hj, Function.update_of_ne hjp]
        · simp [u, Function.update_of_ne hip, hzi]
        · simpa [Function.update_of_ne hip] using hyi
      have huI : u ∈ I := hdown hxI (Or.inr hu_lt)
      have huz : (hypercubeGraph n).Adj u z := by
        rw [adj_comm, hypercubeGraph_adj_iff_exists_update_not]
        exact ⟨p, by simp [u, hzp]⟩
      exact (mem_setClosedNeighborFinset (hypercubeGraph n)).mpr (Or.inr ⟨u, huI, huz⟩)
    · exact absurd hpi.symm hip
    · by_cases hq : ∃ q : Fin n, i < q ∧ z q = true
      · obtain ⟨q, hiq, hzq⟩ := hq
        let u : Fin n → Bool := Function.update z q false
        have hu_wt : cubeWeight u = cubeWeight x := by
          have h1 := cubeWeight_update_false hzq
          dsimp only [u]
          omega
        have hu_lt : simplicialLt u x := by
          rw [simplicialLt_def]
          right
          refine ⟨hu_wt, i, fun j hj ↦ ?_, ?_, ?_⟩
          · have hjq : j ≠ q := Fin.ne_of_lt (lt_trans hj hiq)
            have hjp : j ≠ p := Fin.ne_of_lt (lt_trans hj hip_lt)
            simp only [u, Function.update_of_ne hjq]
            rw [hpre j hj, Function.update_of_ne hjp]
          · have hiq_ne : i ≠ q := Fin.ne_of_lt hiq
            simp [u, Function.update_of_ne hiq_ne, hzi]
          · simpa [Function.update_of_ne hip] using hyi
        have huI : u ∈ I := hdown hxI (Or.inr hu_lt)
        have huz : (hypercubeGraph n).Adj u z := by
          rw [adj_comm, hypercubeGraph_adj_iff_exists_update_not]
          exact ⟨q, by simp [u, hzq]⟩
        exact (mem_setClosedNeighborFinset (hypercubeGraph n)).mpr (Or.inr ⟨u, huI, huz⟩)
      · push Not at hq
        let u : Fin n → Bool := Function.update z i false
        have hu_wt : cubeWeight u = cubeWeight x := by
          have h1 := cubeWeight_update_false hzi
          dsimp only [u]
          omega
        have hsub : (Finset.univ.filter fun j ↦ u j = true) ⊆
            Finset.univ.filter fun j ↦ x j = true := by
          intro j hj
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hji : j < i := by
            rcases lt_trichotomy j i with h | rfl | h
            · exact h
            · simp [u] at hj
            · have hzf : z j = false := Bool.eq_false_iff.mpr (hq j h)
              have hij : j ≠ i := Fin.ne_of_gt h
              simp [u, Function.update_of_ne hij, hzf] at hj
          have hjp : j ≠ p := Fin.ne_of_lt (lt_trans hji hip_lt)
          have hji_ne : j ≠ i := Fin.ne_of_lt hji
          have hzj : z j = true := by simpa [u, Function.update_of_ne hji_ne] using hj.2
          rw [hpre j hji, Function.update_of_ne hjp] at hzj
          exact hzj
        have heq_set : (Finset.univ.filter fun j ↦ u j = true) =
            Finset.univ.filter fun j ↦ x j = true :=
          Finset.eq_of_subset_of_card_le hsub (by simpa [cubeWeight_def] using hu_wt.ge)
        have hux : u = x := funext fun j ↦ by
          have hmem : u j = true ↔ x j = true := by
            simpa using Finset.ext_iff.mp heq_set j
          cases huj : u j <;> cases hxj : x j <;> simp_all
        have huz : (hypercubeGraph n).Adj x z := by
          rw [← hux, adj_comm, hypercubeGraph_adj_iff_exists_update_not]
          exact ⟨i, by simp [u, hzi]⟩
        exact (mem_setClosedNeighborFinset (hypercubeGraph n)).mpr (Or.inr ⟨x, hxI, huz⟩)

/-- The closed neighborhood of any initial segment `simplicialSegment n k` in `hypercubeGraph n`
is again an initial segment
`simplicialSegment n #(setClosedNeighborFinset (hypercubeGraph n) _)`. -/
theorem setClosedNeighborFinset_simplicialSegment (n k : ℕ) :
    setClosedNeighborFinset (hypercubeGraph n) (simplicialSegment n k) =
      simplicialSegment n
        (#(setClosedNeighborFinset (hypercubeGraph n) (simplicialSegment n k))) :=
  simplicialSegment_eq_of_downwardClosed fun _ _ hy hzy ↦
    setClosedNeighborFinset_simplicialSegment_downwardClosed
      (fun _ _ ha hba ↦ isDownwardClosed_simplicialSegment ha hba) hy hzy

end ClosedNeighborhoodSegments

section LevelSums

/-- Cumulative size of the first `w` weight levels (`cubeWeight x < w`) in `Q_n`:
`∑ j ∈ range w, n.choose j`. -/
def levelSum (n w : ℕ) : ℕ :=
  ∑ j ∈ Finset.range w, n.choose j

/-- Definitional unfolding of `PaperLib.SimpleGraph.levelSum`. -/
theorem levelSum_def (n w : ℕ) :
    levelSum n w = ∑ j ∈ Finset.range w, n.choose j := by
  rfl

@[simp]
theorem levelSum_zero (n : ℕ) : levelSum n 0 = 0 := by
  simp [levelSum_def]

theorem levelSum_succ (n w : ℕ) : levelSum n (w + 1) = levelSum n w + n.choose w := by
  simp [levelSum_def, Finset.sum_range_succ]

theorem levelSum_mono (n : ℕ) {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) :
    levelSum n w₁ ≤ levelSum n w₂ := by
  rw [levelSum_def, levelSum_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hw)

/-- Pascal recurrence for `PaperLib.SimpleGraph.levelSum`:
`levelSum (n + 1) (w + 1) = levelSum n (w + 1) + levelSum n w`. -/
theorem levelSum_succ_succ (n w : ℕ) :
    levelSum (n + 1) (w + 1) = levelSum n (w + 1) + levelSum n w := by
  induction w with
  | zero => simp [levelSum_succ]
  | succ w ih =>
    rw [levelSum_succ, ih, levelSum_succ (n := n) (w := w + 1),
      levelSum_succ (n := n) (w := w), Nat.choose_succ_succ]
    ring

private theorem card_filter_cubeWeight_lt (n w : ℕ) :
    #(Finset.univ.filter fun x : Fin n → Bool ↦ cubeWeight x < w) = levelSum n w := by
  have hpart : (Finset.univ.filter fun x : Fin n → Bool ↦ cubeWeight x < w) =
      (Finset.range w).biUnion
        (fun j ↦ Finset.univ.filter fun x : Fin n → Bool ↦ cubeWeight x = j) := by
    ext x
    simp
  rw [hpart, Finset.card_biUnion]
  · simp only [levelSum_def]
    exact Finset.sum_congr rfl fun j _ ↦ card_filter_cubeWeight_eq n j
  · intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)

/-- The initial segment of size `levelSum n w` consists precisely of vertices of weight `< w`. -/
theorem simplicialSegment_levelSum (n w : ℕ) :
    simplicialSegment n (levelSum n w) =
      Finset.univ.filter fun x : Fin n → Bool ↦ cubeWeight x < w := by
  let L : Finset (Fin n → Bool) := Finset.univ.filter fun x ↦ cubeWeight x < w
  have hL_card : L.card = levelSum n w := card_filter_cubeWeight_lt n w
  have hL_down : ∀ ⦃x y : Fin n → Bool⦄, x ∈ L → simplicialLe y x → y ∈ L := by
    intro x y hx hyx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, lt_of_le_of_lt (cubeWeight_le_of_simplicialLe hyx) hx.2⟩
  rw [← hL_card]
  exact (simplicialSegment_eq_of_downwardClosed hL_down).symm

/-- For every `n, w : ℕ`, `levelSum n w ≤ 2 ^ n`. -/
theorem levelSum_le_two_pow (n w : ℕ) : levelSum n w ≤ 2 ^ n := by
  rw [← card_filter_cubeWeight_lt n w]
  calc
    #(Finset.univ.filter fun x : Fin n → Bool ↦ cubeWeight x < w) ≤
        #(Finset.univ : Finset (Fin n → Bool)) := Finset.card_filter_le _ _
    _ = 2 ^ n := by simp

/-- Complete weight levels have exterior vertex boundary at most `n.choose w`. -/
theorem setVertexBoundaryFinset_simplicialSegment_levelSum_le (n w : ℕ) :
    #(setVertexBoundaryFinset (hypercubeGraph n) (simplicialSegment n (levelSum n w))) ≤
      n.choose w := by
  rw [simplicialSegment_levelSum]
  have hsub : setVertexBoundaryFinset (hypercubeGraph n)
      (Finset.univ.filter fun x : Fin n → Bool ↦ cubeWeight x < w) ⊆
      Finset.univ.filter fun y : Fin n → Bool ↦ cubeWeight y = w := by
    intro y hy
    rw [mem_setVertexBoundaryFinset (hypercubeGraph n)] at hy
    rcases hy with ⟨hyL, x, hxL, hxy⟩
    rw [Finset.mem_filter] at hyL hxL ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hwy : w ≤ cubeWeight y := Nat.le_of_not_lt (fun h ↦ hyL ⟨Finset.mem_univ _, h⟩)
    rcases cubeWeight_adj hxy with h | h <;> omega
  calc
    #(setVertexBoundaryFinset (hypercubeGraph n)
        (Finset.univ.filter fun x : Fin n → Bool ↦ cubeWeight x < w))
        ≤ #(Finset.univ.filter fun y : Fin n → Bool ↦ cubeWeight y = w) :=
      Finset.card_le_card hsub
    _ = n.choose w := card_filter_cubeWeight_eq n w

/-- For `1 ≤ w`, the exterior vertex boundary of the `w`-level initial segment has exact
cardinality `n.choose w`. -/
theorem setVertexBoundaryFinset_simplicialSegment_levelSum {n w : ℕ} (hw1 : 1 ≤ w) :
    #(setVertexBoundaryFinset (hypercubeGraph n) (simplicialSegment n (levelSum n w))) =
      n.choose w := by
  rw [simplicialSegment_levelSum]
  have heq : setVertexBoundaryFinset (hypercubeGraph n)
      (Finset.univ.filter fun x : Fin n → Bool ↦ cubeWeight x < w) =
      Finset.univ.filter fun y : Fin n → Bool ↦ cubeWeight y = w := by
    ext y
    rw [mem_setVertexBoundaryFinset (hypercubeGraph n), Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨hyL, x, hxL, hxy⟩
      rw [Finset.mem_filter] at hxL
      have hwy : w ≤ cubeWeight y := Nat.le_of_not_lt (fun h ↦ hyL ⟨Finset.mem_univ _, h⟩)
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases cubeWeight_adj hxy with h | h <;> omega
    · rintro ⟨_, hyw⟩
      refine ⟨fun h ↦ ?_, ?_⟩
      · omega
      · obtain ⟨i, hyi⟩ := cubeWeight_pos_iff.mp (by omega : 0 < cubeWeight y)
        let x : Fin n → Bool := Function.update y i false
        have hx_wt : cubeWeight x + 1 = cubeWeight y := cubeWeight_update_false hyi
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
        rw [adj_comm, hypercubeGraph_adj_iff_exists_update_not]
        exact ⟨i, by simp [x, hyi]⟩
  rw [heq, card_filter_cubeWeight_eq]

end LevelSums

end PaperLib.SimpleGraph
