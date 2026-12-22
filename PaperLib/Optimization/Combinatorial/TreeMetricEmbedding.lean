module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Tree Metric Embeddings (Fakcharoenphol–Rao–Talwar)

This module formalizes the Fakcharoenphol–Rao–Talwar (FRT) probabilistic embedding of finite
metric spaces into hierarchically well-separated trees (`HierarchicalTree`) with expected
distortion `O(log |X|)`.

Using a finite uniform product probability space `Equiv.Perm X × Fin Q` over permutations of `X`
and a sufficiently fine discrete scale grid `β_t = 1 + t / Q ∈ [1, 2)` avoids measure-theoretic
overhead while yielding both the exact probabilistic distortion theorem and the deterministic
single-tree weighted-distortion corollary used in oblivious routing and robust network design.

## Main definitions

* `PaperLib.Optimization.TreeMetricEmbedding.HierarchicalTree`: a finite hierarchical cluster tree
  on `X` with representative vertices `center i x ∈ X`, level radii `radius i ≥ 0`, leaf identity
  `center 0 x = x`, and common root `center M x = center M y`.
* `PaperLib.Optimization.TreeMetricEmbedding.HierarchicalTree.label`: the hierarchical cluster
  address `(center i x, …, center M x)` of `x` at level `i`.
* `PaperLib.Optimization.TreeMetricEmbedding.HierarchicalTree.edgeWeight`,
  `PaperLib.Optimization.TreeMetricEmbedding.HierarchicalTree.treeDist`: tree edge weights
  `3 * radius i` and induced ultrametric-type tree distance.

## Main results

* `PaperLib.Optimization.TreeMetricEmbedding.HierarchicalTree.dist_le_treeDist`: domination
  `dist x y ≤ T.treeDist x y` whenever consecutive cluster representatives satisfy
  `dist (T.center i x) (T.center (i + 1) x) ≤ T.edgeWeight i`.
* `PaperLib.Optimization.TreeMetricEmbedding.exists_prob_hierarchicalTree_embedding`: FRT
  probabilistic tree embedding with uniform finite distribution and expected distortion at most
  `144 * Real.log (Fintype.card X)`.
* `PaperLib.Optimization.TreeMetricEmbedding.exists_hierarchicalTree_weighted_bound`: single-tree
  weighted-distortion corollary for any nonnegative pair weights `w : X → X → ℝ`.

## References

* J. Fakcharoenphol, S. Rao, and K. Talwar, *A tight bound on approximating arbitrary metrics by
  tree metrics*, Journal of Computer and System Sciences 69(3) (2004), 485–497.
  DOI: 10.1016/j.jcss.2004.04.011.
* A. Gupta (2004), *A note on the oblivious routing problem*; C. Chekuri, *Routing and network
  design with robustness to changing or uncertain traffic demands*, ACM SIGACT News 38(3) (2007),
  106–129.
* Yacine Al-Najjar, Walid Ben-Ameur, Jérémie Leguay, *On the Approximability of Robust Network
  Design*, arXiv:2009.12291 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Optimization

namespace TreeMetricEmbedding

open Finset

/-! ### 1. Hierarchical cluster trees on a finite type -/

/-- A finite hierarchical cluster tree on `X` with `numLevels + 1` levels (`0` through
`numLevels`), representative vertices `center i x ∈ X`, and level radii `radius i ≥ 0`. -/
@[ext]
structure HierarchicalTree (X : Type*) where
  /-- Number of hierarchical edge levels (`0, …, numLevels - 1`). -/
  numLevels : ℕ
  /-- Representative vertex of the level-`i` cluster containing `x`. -/
  center : Fin (numLevels + 1) → X → X
  /-- Level-`i` radius bound. -/
  radius : Fin (numLevels + 1) → ℝ
  /-- Every level radius is nonnegative. -/
  radius_nonneg : ∀ i, 0 ≤ radius i
  /-- Bottom level `0` identifies every leaf with itself. -/
  center_zero : ∀ x, center 0 x = x
  /-- Top level `numLevels` merges all vertices into a single root cluster. -/
  center_top : ∀ x y, center (Fin.last numLevels) x = center (Fin.last numLevels) y

namespace HierarchicalTree

variable {X : Type*}

/-- Suffix cluster address `(center i x, center (i + 1) x, …, center M x)` of `x` at level `i`. -/
def label (T : HierarchicalTree X) (i : Fin (T.numLevels + 1)) (x : X) :
    Fin (T.numLevels + 1) → X :=
  fun j => if i ≤ j then T.center j x else T.center (Fin.last T.numLevels) x

theorem label_top (T : HierarchicalTree X) (x y : X) :
    T.label (Fin.last T.numLevels) x = T.label (Fin.last T.numLevels) y := by
  funext j
  simp only [label]
  split_ifs with h
  · have hj : j = Fin.last T.numLevels := le_antisymm (Fin.le_last j) h
    subst hj; exact T.center_top x y
  · exact T.center_top x y

theorem center_eq_of_label_eq {T : HierarchicalTree X} {i : Fin (T.numLevels + 1)} {x y : X}
    (h : T.label i x = T.label i y) : T.center i x = T.center i y := by
  have := congrFun h i
  simpa [label] using this

theorem label_succ_eq_of_label_eq {T : HierarchicalTree X} {i : Fin T.numLevels} {x y : X}
    (h : T.label i.castSucc x = T.label i.castSucc y) :
    T.label i.succ x = T.label i.succ y := by
  funext j
  simp only [label]
  split_ifs with hj
  · have hi : i.castSucc ≤ j := le_trans (Fin.castSucc_le_succ i) hj
    have := congrFun h j
    simpa [label, hi] using this
  · exact T.center_top x y

theorem label_zero_injective (T : HierarchicalTree X) : Function.Injective (T.label 0) := by
  intro x y h
  have h0 := center_eq_of_label_eq h
  rwa [T.center_zero, T.center_zero] at h0

theorem label_eq_iff (T : HierarchicalTree X) (i : Fin (T.numLevels + 1)) (x y : X) :
    T.label i x = T.label i y ↔
      ∀ j : Fin (T.numLevels + 1), i ≤ j → T.center j x = T.center j y := by
  constructor
  · intro h j hj
    have := congrFun h j
    simpa [label, hj] using this
  · intro h
    funext j
    simp only [label]
    split_ifs with hj
    · exact h j hj
    · exact T.center_top x y

/-- Tree edge length at level `i`: `3 * radius i`. -/
def edgeWeight (T : HierarchicalTree X) (i : Fin T.numLevels) : ℝ :=
  3 * T.radius i.castSucc

theorem edgeWeight_nonneg (T : HierarchicalTree X) (i : Fin T.numLevels) :
    0 ≤ T.edgeWeight i :=
  mul_nonneg (by norm_num) (T.radius_nonneg _)

/-- Tree distance between `x` and `y`: twice the sum of `edgeWeight i` over all levels `i` where
`x` and `y` belong to distinct clusters. -/
noncomputable def treeDist (T : HierarchicalTree X) (x y : X) : ℝ :=
  let _ := Classical.decEq X
  ∑ i : Fin T.numLevels,
    if T.label i.castSucc x = T.label i.castSucc y then 0 else 2 * T.edgeWeight i

/-- Express `treeDist` as an explicit level sum using any decidable equality on `X`. -/
theorem treeDist_eq_sum [DecidableEq X] (T : HierarchicalTree X) (x y : X) :
    T.treeDist x y =
      ∑ i : Fin T.numLevels,
        if T.label i.castSucc x = T.label i.castSucc y then 0 else 2 * T.edgeWeight i := by
  classical
  simp only [treeDist]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : T.label i.castSucc x = T.label i.castSucc y <;> simp [h]

theorem treeDist_nonneg (T : HierarchicalTree X) (x y : X) : 0 ≤ T.treeDist x y := by
  classical
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (T.edgeWeight_nonneg i)

theorem treeDist_self (T : HierarchicalTree X) (x : X) : T.treeDist x x = 0 := by
  classical
  simp [treeDist]

theorem treeDist_comm (T : HierarchicalTree X) (x y : X) : T.treeDist x y = T.treeDist y x := by
  classical
  simp only [treeDist]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : T.label i.castSucc x = T.label i.castSucc y
  · simp only [h1, ↓reduceIte]
  · have h2 : T.label i.castSucc y ≠ T.label i.castSucc x := fun h => h1 h.symm
    simp only [h1, ↓reduceIte]
    simp only [h2, ↓reduceIte]

/-- Domination: if every parent–child step has metric length at most `edgeWeight i`, then
`dist x y ≤ T.treeDist x y` for all `x, y ∈ X`. -/
theorem dist_le_treeDist [PseudoMetricSpace X] (T : HierarchicalTree X)
    (hstep : ∀ (i : Fin T.numLevels) (z : X),
      dist (T.center i.castSucc z) (T.center i.succ z) ≤ T.edgeWeight i)
    (x y : X) : dist x y ≤ T.treeDist x y := by
  classical
  have haux : ∀ k : ℕ, ∀ hk : k ≤ T.numLevels,
      dist (T.center ⟨0, Nat.succ_pos _⟩ x) (T.center ⟨0, Nat.succ_pos _⟩ y) ≤
        dist (T.center ⟨k, Nat.lt_succ_of_le hk⟩ x) (T.center ⟨k, Nat.lt_succ_of_le hk⟩ y) +
        ∑ i : Fin T.numLevels with i.val < k,
          if T.label i.castSucc x = T.label i.castSucc y then 0 else 2 * T.edgeWeight i := by
    intro k
    induction k with
    | zero =>
        intro _
        simp
    | succ k ih =>
        intro hk
        have hk' : k ≤ T.numLevels := Nat.le_of_succ_le hk
        have hlt : k < T.numLevels := hk
        set idx : Fin T.numLevels := ⟨k, hlt⟩
        have hsplit :
            (Finset.univ.filter fun i : Fin T.numLevels => i.val < k + 1) =
            insert idx (Finset.univ.filter fun i : Fin T.numLevels => i.val < k) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, idx]
          omega
        have hnotmem : idx ∉ Finset.univ.filter fun i : Fin T.numLevels => i.val < k := by
          simp [idx]
        rw [hsplit, Finset.sum_insert hnotmem]
        have hprev := ih hk'
        by_cases hlab : T.label idx.castSucc x = T.label idx.castSucc y
        · have hc : T.center idx.castSucc x = T.center idx.castSucc y :=
            center_eq_of_label_eq hlab
          have hzero : dist (T.center ⟨k, Nat.lt_succ_of_le hk'⟩ x)
              (T.center ⟨k, Nat.lt_succ_of_le hk'⟩ y) = 0 := by
            change dist (T.center idx.castSucc x) (T.center idx.castSucc y) = 0
            rw [hc, dist_self]
          simp only [hlab, ↓reduceIte, zero_add]
          linarith [dist_nonneg (x := T.center ⟨k + 1, Nat.lt_succ_of_le hk⟩ x)
            (y := T.center ⟨k + 1, Nat.lt_succ_of_le hk⟩ y)]
        · simp only [hlab, ↓reduceIte]
          have htri :
              dist (T.center idx.castSucc x) (T.center idx.castSucc y) ≤
                dist (T.center idx.castSucc x) (T.center idx.succ x) +
                dist (T.center idx.succ x) (T.center idx.succ y) +
                dist (T.center idx.succ y) (T.center idx.castSucc y) := by
            calc dist (T.center idx.castSucc x) (T.center idx.castSucc y)
                ≤ dist (T.center idx.castSucc x) (T.center idx.succ y) +
                    dist (T.center idx.succ y) (T.center idx.castSucc y) := dist_triangle _ _ _
              _ ≤ dist (T.center idx.castSucc x) (T.center idx.succ x) +
                    dist (T.center idx.succ x) (T.center idx.succ y) +
                    dist (T.center idx.succ y) (T.center idx.castSucc y) := by
                  linarith [dist_triangle (T.center idx.castSucc x) (T.center idx.succ x)
                    (T.center idx.succ y)]
          have hsx := hstep idx x
          have hsy : dist (T.center idx.succ y) (T.center idx.castSucc y) ≤ T.edgeWeight idx := by
            rw [dist_comm]; exact hstep idx y
          have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (T.numLevels + 1)) = idx.succ := rfl
          rw [hsucc]
          change dist (T.center ⟨0, _⟩ x) (T.center ⟨0, _⟩ y) ≤ _ at hprev
          change dist (T.center idx.castSucc x) (T.center idx.castSucc y) + _ ≥ _ at hprev
          linarith
  have htop := haux T.numLevels le_rfl
  have h0x : T.center ⟨0, Nat.succ_pos _⟩ x = x := T.center_zero x
  have h0y : T.center ⟨0, Nat.succ_pos _⟩ y = y := T.center_zero y
  have htop_eq : T.center ⟨T.numLevels, Nat.lt_succ_self _⟩ x =
      T.center ⟨T.numLevels, Nat.lt_succ_self _⟩ y := T.center_top x y
  rw [h0x, h0y, htop_eq, dist_self, zero_add] at htop
  refine htop.trans_eq ?_
  rw [treeDist]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact (hi i.isLt).elim

end HierarchicalTree

/-! ### 2. Elementary combinatorial and harmonic inequalities for FRT -/

/-- Harmonic number bound: for `2 ≤ k`, `∑ s : Fin k, 1 / (s + 1) ≤ 3 * log k`. -/
private theorem harmonic_le_three_log {k : ℕ} (hk : 2 ≤ k) :
    (∑ s : Fin k, (1 : ℝ) / ((s.val : ℝ) + 1)) ≤ 3 * Real.log (k : ℝ) := by
  have hstep : ∀ n : ℕ, 1 ≤ n →
      (∑ s ∈ Finset.range n, (1 : ℝ) / ((s : ℝ) + 1)) ≤ 1 + Real.log (n : ℝ) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
        intro _
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
          rw [Finset.sum_range_succ]
          have hprev := ih hn1
          have hlog : (1 : ℝ) / ((n : ℝ) + 1) ≤
              Real.log (((n + 1 : ℕ) : ℝ)) - Real.log (n : ℝ) := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
            have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
            have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
            have hinv : Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) =
                -Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
              rw [← Real.log_inv, inv_div]
            rw [hinv] at h1
            have hdiff : 1 - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 / ((n : ℝ) + 1) := by
              push_cast; field_simp; ring
            linarith
          linarith
  have hsum : (∑ s : Fin k, (1 : ℝ) / ((s.val : ℝ) + 1)) =
      ∑ s ∈ Finset.range k, (1 : ℝ) / ((s : ℝ) + 1) :=
    Fin.sum_univ_eq_sum_range (fun s => (1 : ℝ) / ((s : ℝ) + 1)) k
  rw [hsum]
  have h1 := hstep k (by omega)
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log (k : ℝ) := by
    have hl2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hk2 : Real.log 2 ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hk)
    linarith
  linarith

/-- Among all permutations `π : Equiv.Perm (Fin k)`, the fraction in which index `s : Fin k` has
strictly smaller `π`-image than all `t < s` is `1 / (s + 1)`. -/
private theorem card_perm_min_prefix (k : ℕ) (s : Fin k) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin k) =>
        ∀ t : Fin k, t.val ≤ s.val → π s ≤ π t).card : ℝ) * ((s.val : ℝ) + 1) =
      (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by
  classical
  let A (r : Fin (s.val + 1)) : Finset (Equiv.Perm (Fin k)) :=
    Finset.univ.filter fun π : Equiv.Perm (Fin k) =>
      ∀ t : Fin k, t.val ≤ s.val → π ⟨r.val, by omega⟩ ≤ π t
  have hcard_eq : ∀ r : Fin (s.val + 1), (A r).card = (A ⟨s.val, Nat.lt_succ_self _⟩).card := by
    intro r
    let τ : Equiv.Perm (Fin k) := Equiv.swap ⟨r.val, by omega⟩ s
    refine Finset.card_bij (fun π _ => π * τ) ?_ ?_ ?_
    · intro π hπ
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      intro t ht
      have hτs : τ s = ⟨r.val, by omega⟩ := Equiv.swap_apply_right _ _
      change π (τ s) ≤ π (τ t)
      rw [hτs]
      have hτt_le : (τ t).val ≤ s.val := by
        dsimp only [τ]
        by_cases h1 : t = ⟨r.val, by omega⟩
        · rw [h1, Equiv.swap_apply_left]
        · by_cases h2 : t = s
          · rw [h2, Equiv.swap_apply_right]; exact Nat.le_of_lt_succ r.isLt
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ht
      exact hπ (τ t) hτt_le
    · intro π₁ _ π₂ _ h
      exact mul_right_cancel h
    · intro σ hσ
      refine ⟨σ * τ, ?_, by simp [mul_assoc, τ]⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro t ht
      change σ (τ ⟨r.val, by omega⟩) ≤ σ (τ t)
      have hτr : τ ⟨r.val, by omega⟩ = s := Equiv.swap_apply_left _ _
      rw [hτr]
      have hτt_le : (τ t).val ≤ s.val := by
        dsimp only [τ]
        by_cases h1 : t = ⟨r.val, by omega⟩
        · rw [h1, Equiv.swap_apply_left]
        · by_cases h2 : t = s
          · rw [h2, Equiv.swap_apply_right]; exact Nat.le_of_lt_succ r.isLt
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ht
      exact hσ (τ t) hτt_le
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (s.val + 1)))) A := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro π h1 h2
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hle1 := h1 ⟨r₂.val, by omega⟩ (Nat.le_of_lt_succ r₂.isLt)
    have hle2 := h2 ⟨r₁.val, by omega⟩ (Nat.le_of_lt_succ r₁.isLt)
    have heq := π.injective (le_antisymm hle1 hle2)
    exact hne (Fin.ext (congrArg (Fin.val : Fin k → ℕ) heq))
  have hunion : Finset.univ.biUnion A = (Finset.univ : Finset (Equiv.Perm (Fin k))) := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, A, Finset.mem_filter]
    let pref : Finset (Fin (s.val + 1)) := Finset.univ
    have hne : pref.Nonempty := ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
    obtain ⟨r, _, hr⟩ := Finset.exists_min_image pref (fun r => π ⟨r.val, by omega⟩) hne
    refine ⟨r, fun t ht => ?_⟩
    exact hr ⟨t.val, Nat.lt_succ_of_le ht⟩ (Finset.mem_univ _)
  have hsum : (Finset.univ : Finset (Equiv.Perm (Fin k))).card =
      ∑ r : Fin (s.val + 1), (A r).card := by
    rw [← hunion, Finset.card_biUnion hdisj]
  have hconst : ∑ r : Fin (s.val + 1), (A r).card =
      (s.val + 1) * (A ⟨s.val, Nat.lt_succ_self _⟩).card := by
    calc ∑ r : Fin (s.val + 1), (A r).card
        = ∑ _r : Fin (s.val + 1), (A ⟨s.val, Nat.lt_succ_self _⟩).card :=
          Finset.sum_congr rfl fun r _ => hcard_eq r
      _ = (s.val + 1) * (A ⟨s.val, Nat.lt_succ_self _⟩).card := by simp
  have hnat : (A ⟨s.val, Nat.lt_succ_self _⟩).card * (s.val + 1) =
      Fintype.card (Equiv.Perm (Fin k)) := by
    rw [mul_comm, ← hconst, ← hsum, Finset.card_univ]
  have hcast : ((A ⟨s.val, Nat.lt_succ_self _⟩).card : ℝ) * ((s.val : ℝ) + 1) =
      (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by
    exact_mod_cast hnat
  simpa [A] using hcast

/-- Grid-point counting bound on a dyadic shell `[2^q, 2^(q+1))`: for `u_t = (1 + t/Q) * 2^q`,
the scaled count `((#{t ∈ Fin Q | a ≤ u_t < b}) : ℝ) * (2^q / Q)` is at most
`max 0 (min b (2^(q+1)) - max a (2^q)) + 2^q / Q`. -/
private theorem dyadic_grid_count_le (Q : ℕ) (hQ : 1 ≤ Q) (q : ℤ) (a b : ℝ) :
    let u : Fin Q → ℝ := fun t => (1 + (t.val : ℝ) / (Q : ℝ)) * (2 : ℝ) ^ q
    ((Finset.univ.filter fun t : Fin Q => a ≤ u t ∧ u t < b).card : ℝ) *
        ((2 : ℝ) ^ q / (Q : ℝ)) ≤
      max 0 (min b ((2 : ℝ) ^ (q + 1)) - max a ((2 : ℝ) ^ q)) + (2 : ℝ) ^ q / (Q : ℝ) := by
  intro u
  set S := Finset.univ.filter fun t : Fin Q => a ≤ u t ∧ u t < b
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := zpow_pos zero_lt_two q
  have hstep_pos : (0 : ℝ) < (2 : ℝ) ^ q / (Q : ℝ) := by positivity
  by_cases hSne : S.Nonempty
  · set tmin := S.min' hSne
    set tmax := S.max' hSne
    have hmin_mem : tmin ∈ S := Finset.min'_mem S hSne
    have hmax_mem : tmax ∈ S := Finset.max'_mem S hSne
    have hmin_props := (Finset.mem_filter.mp hmin_mem).2
    have hmax_props := (Finset.mem_filter.mp hmax_mem).2
    have hcard_le : S.card ≤ tmax.val - tmin.val + 1 := by
      have hsub : S.image Fin.val ⊆ Finset.Icc tmin.val tmax.val := by
        intro v hv
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le S t ht, Finset.le_max' S t ht⟩
      have h1 : S.card = (S.image Fin.val).card :=
        (Finset.card_image_of_injective S Fin.val_injective).symm
      have h2 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h2
      omega
    have hle_t : tmin.val ≤ tmax.val := Finset.min'_le S tmax hmax_mem
    have hcardR : (S.card : ℝ) - 1 ≤ (tmax.val : ℝ) - (tmin.val : ℝ) := by
      have h1 : (S.card : ℝ) ≤ ((tmax.val - tmin.val + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
      have h2 : ((tmax.val - tmin.val : ℕ) : ℝ) = (tmax.val : ℝ) - (tmin.val : ℝ) :=
        Nat.cast_sub hle_t
      push_cast at h1; linarith
    have hdiff : ((tmax.val : ℝ) - (tmin.val : ℝ)) * ((2 : ℝ) ^ q / (Q : ℝ)) = u tmax - u tmin := by
      dsimp only [u]; ring
    have humin_ge : max a ((2 : ℝ) ^ q) ≤ u tmin := by
      refine max_le hmin_props.1 ?_
      have : (1 : ℝ) ≤ 1 + (tmin.val : ℝ) / (Q : ℝ) := by
        linarith [show (0 : ℝ) ≤ (tmin.val : ℝ) / (Q : ℝ) by positivity]
      nlinarith
    have humax_le : u tmax ≤ min b ((2 : ℝ) ^ (q + 1)) := by
      refine le_min hmax_props.2.le ?_
      have htQ : (tmax.val : ℝ) / (Q : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast tmax.isLt.le
      have h2q1 : (2 : ℝ) ^ (q + 1) = 2 * (2 : ℝ) ^ q := by
        rw [zpow_add_one₀ two_ne_zero, mul_comm]
      rw [h2q1]; dsimp only [u]; nlinarith
    have h1 : ((S.card : ℝ) - 1) * ((2 : ℝ) ^ q / (Q : ℝ)) ≤ u tmax - u tmin := by
      rw [← hdiff]
      exact mul_le_mul_of_nonneg_right hcardR hstep_pos.le
    have h2 : u tmax - u tmin ≤ max 0 (min b ((2 : ℝ) ^ (q + 1)) - max a ((2 : ℝ) ^ q)) :=
      (by linarith : u tmax - u tmin ≤ min b ((2 : ℝ) ^ (q + 1)) - max a ((2 : ℝ) ^ q)).trans
        (le_max_right _ _)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty, Nat.cast_zero, zero_mul]
    linarith [le_max_left (0 : ℝ) (min b ((2 : ℝ) ^ (q + 1)) - max a ((2 : ℝ) ^ q))]

/-- Telescoping bound for overlapping a half-open interval `[a, b)` with disjoint consecutive shells
`[c_j, c_{j+1})`. -/
private theorem sum_shell_overlap_le {M : ℕ} {c : ℕ → ℝ} (hmono : ∀ j, c j ≤ c (j + 1))
    {a b : ℝ} (hab : a ≤ b) :
    (∑ j ∈ Finset.range M, max 0 (min b (c (j + 1)) - max a (c j))) ≤ b - a := by
  have hcl : ∀ j, max 0 (min b (c (j + 1)) - max a (c j)) =
      min b (max a (c (j + 1))) - min b (max a (c j)) := by
    intro j
    have hcm := hmono j
    rcases le_total (c (j + 1)) a with h1 | h1
    · have h0 : c j ≤ a := hcm.trans h1
      rw [max_eq_left h0, max_eq_left h1, min_eq_right hab, sub_self,
        max_eq_left (by linarith [min_le_right b (c (j + 1))])]
    · rcases le_total b (c j) with h2 | h2
      · have h3 : b ≤ c (j + 1) := h2.trans hcm
        rw [max_eq_right (hab.trans h2), max_eq_right (hab.trans h3), min_eq_left h2,
          min_eq_left h3, sub_self, max_eq_left (by linarith [min_le_left b (c (j + 1))])]
      · have hle : max a (c j) ≤ min b (c (j + 1)) :=
          max_le (le_min hab h1) (le_min h2 hcm)
        rw [max_eq_right (sub_nonneg.mpr hle), max_eq_right h1,
          min_eq_right (max_le hab h2)]
  have hsum : (∑ j ∈ Finset.range M, max 0 (min b (c (j + 1)) - max a (c j))) =
      min b (max a (c M)) - min b (max a (c 0)) := by
    trans ∑ j ∈ Finset.range M, (min b (max a (c (j + 1))) - min b (max a (c j)))
    · exact Finset.sum_congr rfl fun j _ => hcl j
    · exact Finset.sum_range_sub (fun j => min b (max a (c j))) M
  rw [hsum]
  have h1 : min b (max a (c M)) ≤ b := min_le_left _ _
  have h2 : a ≤ min b (max a (c 0)) := le_min hab (le_max_left _ _)
  linarith

/-! ### 3. Main FRT probabilistic tree embedding theorem -/

private theorem exists_zpow_bounds {δ Δ : ℝ} (hδ : 0 < δ) :
    ∃ (Lmin Lmax : ℤ), Lmin ≤ Lmax ∧ (2 : ℝ) ^ Lmin < δ ∧ Δ ≤ (2 : ℝ) ^ (Lmax - 1) := by
  have hlow : ∃ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) < δ := by
    obtain ⟨k, hk⟩ := exists_nat_gt δ⁻¹
    refine ⟨k, ?_⟩
    rw [zpow_neg, zpow_natCast]
    have hlt : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have hinv : δ⁻¹ < (2 : ℝ) ^ k := hk.trans hlt
    exact (inv_lt_comm₀ hδ (by positivity)).mp hinv
  have hhigh : ∃ k : ℕ, Δ ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := exists_nat_ge Δ
    exact ⟨k, hk.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)⟩
  obtain ⟨k1, hk1⟩ := hlow
  obtain ⟨k2, hk2⟩ := hhigh
  refine ⟨-(k1 : ℤ), (k2 : ℤ) + 1, by omega, hk1, ?_⟩
  simpa using hk2

/-- **Fakcharoenphol–Rao–Talwar (2004) probabilistic tree metric embedding**: every finite metric
space `X` with `|X| ≥ 2` admits a uniform finite family of `HierarchicalTree X` structures whose
parent–child steps are bounded by `edgeWeight` (hence every tree dominates `dist`) and whose
average `treeDist x y` is at most `144 * Real.log (Fintype.card X) * dist x y` for all `x, y`. -/
theorem exists_prob_hierarchicalTree_embedding {X : Type*} [Fintype X] [MetricSpace X]
    (hcard : 2 ≤ Fintype.card X) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (T : Ω → HierarchicalTree X),
      (∀ (ω : Ω) (i : Fin (T ω).numLevels) (x : X),
        dist ((T ω).center i.castSucc x) ((T ω).center i.succ x) ≤ (T ω).edgeWeight i) ∧
      ∀ x y : X,
        (∑ ω : Ω, (T ω).treeDist x y) / (Fintype.card Ω : ℝ) ≤
          144 * Real.log (Fintype.card X : ℝ) * dist x y := by
  classical
  set k := Fintype.card X
  let eX : Fin k ≃ X := (Fintype.equivFin X).symm
  -- Find positive minimum nonzero distance `δ` and maximum distance `Δ`.
  let offDiag : Finset (X × X) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hoff_ne : offDiag.Nonempty := by
    have h01 : eX ⟨0, by omega⟩ ≠ eX ⟨1, by omega⟩ := fun h => by
      have := eX.injective h; simp at this
    exact ⟨(eX ⟨0, by omega⟩, eX ⟨1, by omega⟩), by simp [offDiag, h01]⟩
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := Finset.exists_min_image offDiag (fun p => dist p.1 p.2) hoff_ne
  obtain ⟨pmax, hpmax_mem, hpmax⟩ := Finset.exists_max_image offDiag (fun p => dist p.1 p.2) hoff_ne
  set δ : ℝ := dist pmin.1 pmin.2
  set Δ : ℝ := dist pmax.1 pmax.2
  have hδ_pos : 0 < δ := dist_pos.mpr (Finset.mem_filter.mp hpmin_mem).2
  have hδ_le_Δ : δ ≤ Δ := hpmax pmin hpmin_mem
  have hδ_le : ∀ x y : X, x ≠ y → δ ≤ dist x y := fun x y hne =>
    hpmin (x, y) (by simp [offDiag, hne])
  have hΔ_ge : ∀ x y : X, dist x y ≤ Δ := fun x y => by
    by_cases h : x = y
    · subst h; rw [dist_self]; linarith
    · exact hpmax (x, y) (by simp [offDiag, h])
  obtain ⟨Lmin, Lmax, hLle, hLmin, hLmax⟩ := exists_zpow_bounds (Δ := Δ) hδ_pos
  set M : ℕ := (Lmax - Lmin).toNat
  have hM_eq : Lmin + (M : ℤ) = Lmax := by
    dsimp [M]; omega
  obtain ⟨Q0, hQ0⟩ := exists_nat_gt ((2 : ℝ) ^ Lmax / δ)
  set Q : ℕ := Q0 + 1
  have hQ_pos : 1 ≤ Q := Nat.succ_pos _
  have hQ_bound : (2 : ℝ) ^ Lmax / (Q : ℝ) ≤ δ := by
    have h1 : (2 : ℝ) ^ Lmax / δ < (Q : ℝ) := by
      have : (Q0 : ℝ) < (Q : ℝ) := by dsimp [Q]; push_cast; linarith
      linarith
    have h2 : (2 : ℝ) ^ Lmax < (Q : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp h1
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  -- Define the FRT hierarchical tree for each `(π, t) ∈ Perm (Fin k) × Fin Q`.
  let rad : Fin Q → Fin (M + 1) → ℝ := fun t i =>
    (1 + (t.val : ℝ) / (Q : ℝ)) * (2 : ℝ) ^ (Lmin + (i.val : ℤ) - 1)
  have hrad_pos : ∀ t i, 0 < rad t i := fun t i =>
    mul_pos (by linarith [show (0 : ℝ) ≤
      (t.val : ℝ) / (Q : ℝ) by positivity]) (zpow_pos zero_lt_two _)
  have hrad_succ : ∀ t (i : Fin M), rad t i.succ = 2 * rad t i.castSucc := fun t i => by
    dsimp only [rad]
    have hexp : Lmin + ((i.succ : ℕ) : ℤ) - 1 = (Lmin + ((i.castSucc : ℕ) : ℤ) - 1) + 1 := by
      simp; omega
    rw [hexp, zpow_add_one₀ two_ne_zero]; ring
  let ballFin (t : Fin Q) (i : Fin (M + 1)) (x : X) : Finset (Fin k) :=
    Finset.univ.filter fun idx => dist x (eX idx) ≤ rad t i
  have hball_ne : ∀ t i x, (ballFin t i x).Nonempty := fun t i x =>
    ⟨eX.symm x, by simp [ballFin, (hrad_pos t i).le]⟩
  let centerIdx (π : Equiv.Perm (Fin k)) (t : Fin Q) (i : Fin (M + 1)) (x : X) : Fin k :=
    (Finset.exists_min_image (ballFin t i x) π (hball_ne t i x)).choose
  have hcenterIdx_mem : ∀ (π : Equiv.Perm (Fin k)) t i x, centerIdx π t i x ∈ ballFin t i x :=
    fun π t i x => (Finset.exists_min_image (ballFin t i x) π (hball_ne t i x)).choose_spec.1
  have hcenterIdx_min : ∀ (π : Equiv.Perm (Fin k)) t i x, ∀ idx ∈ ballFin t i x,
      π (centerIdx π t i x) ≤ π idx := fun π t i x =>
    (Finset.exists_min_image (ballFin t i x) π (hball_ne t i x)).choose_spec.2
  have hcenterIdx_unique : ∀ (π : Equiv.Perm (Fin k)) t i x (idx : Fin k),
      idx ∈ ballFin t i x → (∀ idx' ∈ ballFin t i x, π idx ≤ π idx') →
      centerIdx π t i x = idx := fun π t i x idx hmem hmin => by
    have h1 := hcenterIdx_min π t i x idx hmem
    have h2 := hmin (centerIdx π t i x) (hcenterIdx_mem π t i x)
    exact π.injective (le_antisymm h1 h2)
  let T : Equiv.Perm (Fin k) × Fin Q → HierarchicalTree X := fun ω =>
    { numLevels := M
      center := fun i x => eX (centerIdx ω.1 ω.2 i x)
      radius := fun i => rad ω.2 i
      radius_nonneg := fun i => (hrad_pos ω.2 i).le
      center_zero := fun x => by
        have hmem := hcenterIdx_mem ω.1 ω.2 0 x
        simp only [ballFin, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have hrad0 : rad ω.2 0 < δ := by
          have htlt : 1 + (ω.2.val : ℝ) / (Q : ℝ) < 2 := by
            have : (ω.2.val : ℝ) / (Q : ℝ) < 1 := (div_lt_one (by positivity)).mpr
              (by exact_mod_cast ω.2.isLt)
            linarith
          have h1 : rad ω.2 0 < 2 * (2 : ℝ) ^ (Lmin - 1) := by
            dsimp only [rad]; simp only [Fin.val_zero, Nat.cast_zero, add_zero]
            exact mul_lt_mul_of_pos_right htlt (zpow_pos zero_lt_two _)
          have h2 : 2 * (2 : ℝ) ^ (Lmin - 1) = (2 : ℝ) ^ Lmin := by
            rw [mul_comm, ← zpow_add_one₀ two_ne_zero]; congr 1; omega
          linarith
        by_contra hne
        have hge := hδ_le _ _ (Ne.symm hne)
        linarith
      center_top := fun x y => by
        have hall : ∀ z : X, ballFin ω.2 (Fin.last M) z = Finset.univ := fun z => by
          ext idx
          simp only [ballFin, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have hge1 : (1 : ℝ) ≤ 1 + (ω.2.val : ℝ) / (Q : ℝ) := by
            linarith [show (0 : ℝ) ≤ (ω.2.val : ℝ) / (Q : ℝ) by positivity]
          have hradM : Δ ≤ rad ω.2 (Fin.last M) := by
            dsimp only [rad]
            have hexp : Lmin + ((Fin.last M : ℕ) : ℤ) - 1 = Lmax - 1 := by
              simp only [Fin.val_last]; omega
            rw [hexp]
            have h1 : (2 : ℝ) ^ (Lmax - 1) ≤ (1 + (ω.2.val : ℝ) / (Q : ℝ)) * (2 : ℝ) ^ (Lmax - 1) :=
              le_mul_of_one_le_left (zpow_nonneg zero_le_two _) hge1
            exact hLmax.trans h1
          exact (hΔ_ge z (eX idx)).trans hradM
        congr 1
        refine hcenterIdx_unique ω.1 ω.2 (Fin.last M) x (centerIdx ω.1 ω.2 (Fin.last M) y)
          (by rw [hall x]; exact Finset.mem_univ _) fun idx' _ => ?_
        exact hcenterIdx_min ω.1 ω.2 (Fin.last M) y idx' (by rw [hall y]; exact Finset.mem_univ _) }
  refine ⟨Equiv.Perm (Fin k) × Fin Q, inferInstance,
    ⟨(1, ⟨0, hQ_pos⟩)⟩, T, ?_, ?_⟩
  · -- Step 1: parent–child distance bound `dist (center i x) (center (i+1) x) ≤ 3 * radius i`.
    intro ω i x
    have h1 := (Finset.mem_filter.mp (hcenterIdx_mem ω.1 ω.2 i.castSucc x)).2
    have h2 := (Finset.mem_filter.mp (hcenterIdx_mem ω.1 ω.2 i.succ x)).2
    have htri : dist (eX (centerIdx ω.1 ω.2 i.castSucc x)) (eX (centerIdx ω.1 ω.2 i.succ x)) ≤
        dist (eX (centerIdx ω.1 ω.2 i.castSucc x)) x + dist x (eX (centerIdx ω.1 ω.2 i.succ x)) :=
      dist_triangle _ x _
    rw [dist_comm (eX (centerIdx ω.1 ω.2 i.castSucc x)) x] at htri
    change dist (eX (centerIdx ω.1 ω.2 i.castSucc x)) (eX (centerIdx ω.1 ω.2 i.succ x)) ≤
      3 * rad ω.2 i.castSucc
    rw [hrad_succ ω.2 i] at h2
    linarith
  · -- Step 2: expected tree distance bound.
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp [HierarchicalTree.treeDist_self, dist_self]
    · -- Bound `(T ω).treeDist x y` by `12 * ∑ j, if center j x ≠ center j y then rad j else 0`.
      have hgeo : ∀ ω : Equiv.Perm (Fin k) × Fin Q,
          (T ω).treeDist x y ≤
            12 * ∑ j : Fin M,
              if centerIdx ω.1 ω.2 j.castSucc x = centerIdx ω.1 ω.2 j.castSucc y then 0
              else rad ω.2 j.castSucc := by
        intro ω
        let diffSet : Finset (Fin M) :=
          Finset.univ.filter fun j =>
            centerIdx ω.1 ω.2 j.castSucc x ≠ centerIdx ω.1 ω.2 j.castSucc y
        by_cases hne : diffSet.Nonempty
        · set jmax := diffSet.max' hne
          have hjmax_mem : jmax ∈ diffSet := Finset.max'_mem diffSet hne
          have hlab_eq : ∀ i : Fin M, jmax < i →
              (T ω).label i.castSucc x = (T ω).label i.castSucc y := by
            intro i hi
            rw [HierarchicalTree.label_eq_iff]
            intro l hl
            by_cases hlM : l.val < M
            · have hnot : (⟨l.val, hlM⟩ : Fin M) ∉ diffSet := fun hmem =>
                not_lt.mpr (Finset.le_max' diffSet ⟨l.val, hlM⟩ hmem) (lt_of_lt_of_le hi hl)
              simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
              change eX (centerIdx ω.1 ω.2 l x) = eX (centerIdx ω.1 ω.2 l y)
              exact congrArg eX hnot
            · have hl_lt : l.val < M + 1 := l.isLt
              have hl_last : l = Fin.last M := Fin.ext (by simp [Fin.last]; omega)
              subst hl_last
              exact (T ω).center_top x y
          have hsum_le : (T ω).treeDist x y ≤
              ∑ i : Fin M with i.val ≤ jmax.val, 6 * rad ω.2 i.castSucc := by
            rw [HierarchicalTree.treeDist]
            calc ∑ i : Fin M,
                  (if (T ω).label i.castSucc x = (T ω).label i.castSucc y then 0
                    else 2 * (T ω).edgeWeight i)
                ≤ ∑ i : Fin M with i.val ≤ jmax.val,
                    (if (T ω).label i.castSucc x = (T ω).label i.castSucc y then 0
                      else 2 * (T ω).edgeWeight i) := by
                  refine le_of_eq
                    (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_).symm
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
                  simp only [hlab_eq i hi, ↓reduceIte]
              _ ≤ ∑ i : Fin M with i.val ≤ jmax.val, 6 * rad ω.2 i.castSucc := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  split_ifs
                  · exact mul_nonneg (by norm_num) (hrad_pos ω.2 i.castSucc).le
                  · change 2 * (3 * rad ω.2 i.castSucc) ≤ 6 * rad ω.2 i.castSucc; linarith
          have hgeom_sum : (∑ i : Fin M with i.val ≤ jmax.val, rad ω.2 i.castSucc) ≤
              2 * rad ω.2 jmax.castSucc := by
            have hpow : ∀ r : ℕ, (∑ t ∈ Finset.range (r + 1), (2 : ℝ) ^ t) ≤ 2 * (2 : ℝ) ^ r := by
              intro r
              induction r with
              | zero => simp
              | succ r ihr => rw [Finset.sum_range_succ, pow_succ]; linarith
            have h1 : (∑ i : Fin M with i.val ≤ jmax.val, rad ω.2 i.castSucc) =
                (1 + (ω.2.val : ℝ) / (Q : ℝ)) * (2 : ℝ) ^ (Lmin - 1) *
                  ∑ t ∈ Finset.range (jmax.val + 1), (2 : ℝ) ^ t := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
              · intro i₁ _ i₂ _ h; exact Fin.ext h
              · intro t ht
                have htlt : t < jmax.val + 1 := Finset.mem_range.mp ht
                have hjlt : jmax.val < M := jmax.isLt
                exact ⟨⟨t, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change t ≤ jmax.val; omega⟩, rfl⟩
              · intro i _
                dsimp only [rad, Fin.val_castSucc]
                have hexp : Lmin + (i.val : ℤ) - 1 = (Lmin - 1) + (i.val : ℤ) := by omega
                rw [hexp, zpow_add₀ two_ne_zero, zpow_natCast]; ring
            rw [h1]
            have hrad_jmax : rad ω.2 jmax.castSucc =
                (1 + (ω.2.val : ℝ) / (Q : ℝ)) * (2 : ℝ) ^ (Lmin - 1) * (2 : ℝ) ^ jmax.val := by
              dsimp only [rad, Fin.val_castSucc]
              have hexp : Lmin + (jmax.val : ℤ) - 1 = (Lmin - 1) + (jmax.val : ℤ) := by omega
              rw [hexp, zpow_add₀ two_ne_zero, zpow_natCast]; ring
            rw [hrad_jmax]
            have hfac_nn : 0 ≤ (1 + (ω.2.val : ℝ) / (Q : ℝ)) * (2 : ℝ) ^ (Lmin - 1) :=
              mul_nonneg (by linarith [show (0 : ℝ) ≤ (ω.2.val : ℝ) / (Q : ℝ) by positivity])
                (zpow_nonneg zero_le_two _)
            nlinarith [hpow jmax.val]
          have hsingle : rad ω.2 jmax.castSucc ≤
              ∑ j : Fin M,
                if centerIdx ω.1 ω.2 j.castSucc x = centerIdx ω.1 ω.2 j.castSucc y then 0
                else rad ω.2 j.castSucc := by
            have hjmax_ne : centerIdx ω.1 ω.2 jmax.castSucc x ≠
                centerIdx ω.1 ω.2 jmax.castSucc y := (Finset.mem_filter.mp hjmax_mem).2
            calc rad ω.2 jmax.castSucc
                = (if centerIdx ω.1 ω.2 jmax.castSucc x = centerIdx ω.1 ω.2 jmax.castSucc y then 0
                    else rad ω.2 jmax.castSucc) := by simp [hjmax_ne]
              _ ≤ ∑ j : Fin M,
                    if centerIdx ω.1 ω.2 j.castSucc x = centerIdx ω.1 ω.2 j.castSucc y then 0
                    else rad ω.2 j.castSucc :=
                  Finset.single_le_sum
                    (f := fun j : Fin M =>
                      if centerIdx ω.1 ω.2 j.castSucc x = centerIdx ω.1 ω.2 j.castSucc y then 0
                      else rad ω.2 j.castSucc)
                    (fun j _ => by
                      split_ifs
                      · exact le_rfl
                      · exact (hrad_pos ω.2 j.castSucc).le)
                    (Finset.mem_univ jmax)
          rw [← Finset.mul_sum] at hsum_le
          linarith
        · -- All `centerIdx` agree for `j < M`, so `(T ω).treeDist x y = 0`.
          have hzero : (T ω).treeDist x y = 0 := by
            rw [HierarchicalTree.treeDist]
            refine Finset.sum_eq_zero fun i _ => ?_
            have hlab : (T ω).label i.castSucc x = (T ω).label i.castSucc y := by
              rw [HierarchicalTree.label_eq_iff]
              intro l hl
              by_cases hlM : l.val < M
              · have hnot : (⟨l.val, hlM⟩ : Fin M) ∉ diffSet := by
                  rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
                simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
                exact congrArg eX hnot
              · have hl_lt : l.val < M + 1 := l.isLt
                have hl_last : l = Fin.last M := Fin.ext (by simp [Fin.last]; omega)
                subst hl_last; exact (T ω).center_top x y
            simp only [hlab, ↓reduceIte]
          rw [hzero]
          refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => ?_)
          split_ifs
          · exact le_rfl
          · exact (hrad_pos ω.2 j.castSucc).le
      -- Sort `Fin k` in nondecreasing order of `a(idx) = min (dist x (eX idx)) (dist y (eX idx))`.
      let aVal : Fin k → ℝ := fun idx => min (dist x (eX idx)) (dist y (eX idx))
      let bVal : Fin k → ℝ := fun idx => max (dist x (eX idx)) (dist y (eX idx))
      have hab_le : ∀ idx : Fin k, aVal idx ≤ bVal idx ∧ bVal idx - aVal idx ≤ dist x y := by
        intro idx
        refine ⟨min_le_max, ?_⟩
        dsimp only [aVal, bVal]
        rcases le_total (dist x (eX idx)) (dist y (eX idx)) with h | h
        · rw [min_eq_left h, max_eq_right h]
          linarith [dist_triangle y x (eX idx), dist_comm y x]
        · rw [min_eq_right h, max_eq_left h]
          linarith [dist_triangle x y (eX idx)]
      let ordPerm : Equiv.Perm (Fin k) := Tuple.sort aVal
      have hord_mono : Monotone (aVal ∘ ordPerm) := Tuple.monotone_sort aVal
      -- Separation event indicator bounded by sum over sorted rank `s : Fin k`.
      have hsep_bound : ∀ (π : Equiv.Perm (Fin k)) (t : Fin Q) (j : Fin M),
          (if centerIdx π t j.castSucc x = centerIdx π t j.castSucc y then (0 : ℝ)
            else rad t j.castSucc) ≤
          ∑ s : Fin k,
            (if ∀ u : Fin k, u.val ≤ s.val → π (ordPerm s) ≤ π (ordPerm u) then (1 : ℝ) else 0) *
            (if aVal (ordPerm s) ≤ rad t j.castSucc ∧ rad t j.castSucc < bVal (ordPerm s)
              then rad t j.castSucc else 0) := by
        intro π t j
        split_ifs with hceq
        · refine Finset.sum_nonneg fun s _ => mul_nonneg (by split_ifs <;> norm_num) ?_
          split_ifs
          · exact (hrad_pos t j.castSucc).le
          · exact le_rfl
        · -- Pick the minimum `π`-rank vertex in `ball(x, r) ∪ ball(y, r)`.
          let U : Finset (Fin k) := ballFin t j.castSucc x ∪ ballFin t j.castSucc y
          have hUne : U.Nonempty := (hball_ne t j.castSucc x).mono Finset.subset_union_left
          obtain ⟨w, hwU, hwMin⟩ := Finset.exists_min_image U π hUne
          have hnotboth : ¬(w ∈ ballFin t j.castSucc x ∧ w ∈ ballFin t j.castSucc y) := by
            rintro ⟨hwx, hwy⟩
            have hcx : centerIdx π t j.castSucc x = w :=
              hcenterIdx_unique π t j.castSucc x w hwx fun z hz =>
                hwMin z (Finset.mem_union_left _ hz)
            have hcy : centerIdx π t j.castSucc y = w :=
              hcenterIdx_unique π t j.castSucc y w hwy fun z hz =>
                hwMin z (Finset.mem_union_right _ hz)
            exact hceq (hcx.trans hcy.symm)
          have hshell : aVal w ≤ rad t j.castSucc ∧ rad t j.castSucc < bVal w := by
            simp only [U, ballFin, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and] at hwU hnotboth
            constructor
            · rcases hwU with hx | hy
              · exact (min_le_left _ _).trans hx
              · exact (min_le_right _ _).trans hy
            · by_contra hle
              push Not at hle
              exact hnotboth ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩
          let s : Fin k := ordPerm.symm w
          have hs_eq : ordPerm s = w := ordPerm.apply_symm_apply w
          have hmin_pref : ∀ u : Fin k, u.val ≤ s.val → π (ordPerm s) ≤ π (ordPerm u) := by
            intro u hu
            have hau : aVal (ordPerm u) ≤ rad t j.castSucc := by
              have h1 : aVal (ordPerm u) ≤ aVal (ordPerm s) := hord_mono hu
              rw [hs_eq] at h1
              exact h1.trans hshell.1
            have huU : ordPerm u ∈ U := by
              simp only [U, ballFin, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [aVal] at hau
              rcases le_total (dist x (eX (ordPerm u))) (dist y (eX (ordPerm u))) with h | h
              · exact Or.inl (by rwa [min_eq_left h] at hau)
              · exact Or.inr (by rwa [min_eq_right h] at hau)
            rw [hs_eq]
            exact hwMin (ordPerm u) huU
          have hshell_s : aVal (ordPerm s) ≤ rad t j.castSucc ∧
              rad t j.castSucc < bVal (ordPerm s) := by
            rw [hs_eq]; exact hshell
          have hterm : rad t j.castSucc =
              (if ∀ u : Fin k, u.val ≤ s.val → π (ordPerm s) ≤ π (ordPerm u) then (1 : ℝ) else 0) *
              (if aVal (ordPerm s) ≤ rad t j.castSucc ∧ rad t j.castSucc < bVal (ordPerm s)
                then rad t j.castSucc else 0) := by
            split_ifs
            ring
          calc rad t j.castSucc
              = (if ∀ u : Fin k, u.val ≤ s.val →
                π (ordPerm s) ≤ π (ordPerm u) then (1 : ℝ) else 0) *
                (if aVal (ordPerm s) ≤ rad t j.castSucc ∧ rad t j.castSucc < bVal (ordPerm s)
                  then rad t j.castSucc else 0) := hterm
            _ ≤ ∑ r : Fin k,
                  (if ∀ u : Fin k, u.val ≤ r.val →
                    π (ordPerm r) ≤ π (ordPerm u) then (1 : ℝ) else 0) *
                  (if aVal (ordPerm r) ≤ rad t j.castSucc ∧ rad t j.castSucc < bVal (ordPerm r)
                    then rad t j.castSucc else 0) :=
                Finset.single_le_sum
                  (f := fun r : Fin k =>
                    (if ∀ u : Fin k, u.val ≤ r.val → π (ordPerm r) ≤ π (ordPerm u)
                      then (1 : ℝ) else 0) *
                    (if aVal (ordPerm r) ≤ rad t j.castSucc ∧ rad t j.castSucc < bVal (ordPerm r)
                      then rad t j.castSucc else 0))
                  (fun r _ => mul_nonneg (by split_ifs <;> norm_num) (by
                    split_ifs
                    · exact (hrad_pos t j.castSucc).le
                    · exact le_rfl))
                  (Finset.mem_univ s)
      -- Average over `π ∈ Perm (Fin k)` and `t ∈ Fin Q`.
      have hcard_prod : (Fintype.card (Equiv.Perm (Fin k) × Fin Q) : ℝ) =
          (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (Q : ℝ) := by
        rw [Fintype.card_prod, Nat.cast_mul, Fintype.card_fin]
      have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin k) × Fin Q) : ℝ) := by
        rw [hcard_prod]
        have h1 : 0 < Fintype.card (Equiv.Perm (Fin k)) := Fintype.card_pos
        positivity
      rw [div_le_iff₀ hcard_pos]
      -- Bound the sum over `ω = (π, t)`.
      have hsum_step1 :
          (∑ ω : Equiv.Perm (Fin k) × Fin Q, (T ω).treeDist x y) ≤
            12 * ∑ s : Fin k,
              (∑ π : Equiv.Perm (Fin k),
                if ∀ u : Fin k, u.val ≤ s.val → π (ordPerm s) ≤ π (ordPerm u) then (1 : ℝ) else 0) *
              (∑ t : Fin Q, ∑ j : Fin M,
                if aVal (ordPerm s) ≤ rad t j.castSucc ∧ rad t j.castSucc < bVal (ordPerm s)
                then rad t j.castSucc else 0) := by
        calc ∑ ω : Equiv.Perm (Fin k) × Fin Q, (T ω).treeDist x y
            ≤ ∑ ω : Equiv.Perm (Fin k) × Fin Q,
                12 * ∑ j : Fin M,
                  if centerIdx ω.1 ω.2 j.castSucc x = centerIdx ω.1 ω.2 j.castSucc y then 0
                  else rad ω.2 j.castSucc := Finset.sum_le_sum fun ω _ => hgeo ω
          _ = 12 * ∑ π : Equiv.Perm (Fin k), ∑ t : Fin Q, ∑ j : Fin M,
                if centerIdx π t j.castSucc x = centerIdx π t j.castSucc y then 0
                else rad t j.castSucc := by
                rw [← Finset.mul_sum, Fintype.sum_prod_type]
          _ ≤ 12 * ∑ π : Equiv.Perm (Fin k), ∑ t : Fin Q, ∑ j : Fin M, ∑ s : Fin k,
                (if ∀ u : Fin k, u.val ≤ s.val →
                  π (ordPerm s) ≤ π (ordPerm u) then (1 : ℝ) else 0) *
                (if aVal (ordPerm s) ≤ rad t j.castSucc ∧ rad t j.castSucc < bVal (ordPerm s)
                  then rad t j.castSucc else 0) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ =>
                  Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun j _ =>
                    hsep_bound π t j) (by norm_num)
          _ = 12 * ∑ s : Fin k,
                (∑ π : Equiv.Perm (Fin k),
                  if ∀ u : Fin k, u.val ≤ s.val →
                    π (ordPerm s) ≤ π (ordPerm u) then (1 : ℝ) else 0) *
                (∑ t : Fin Q, ∑ j : Fin M,
                  if aVal (ordPerm s) ≤ rad t j.castSucc ∧ rad t j.castSucc < bVal (ordPerm s)
                  then rad t j.castSucc else 0) := by
                congr 1
                trans ∑ π : Equiv.Perm (Fin k), ∑ s : Fin k,
                  (if ∀ u : Fin k, u.val ≤ s.val →
                    π (ordPerm s) ≤ π (ordPerm u) then (1 : ℝ) else 0) *
                  (∑ t : Fin Q, ∑ j : Fin M,
                    if aVal (ordPerm s) ≤ rad t j.castSucc ∧ rad t j.castSucc < bVal (ordPerm s)
                    then rad t j.castSucc else 0)
                · refine Finset.sum_congr rfl fun π _ => ?_
                  trans ∑ t : Fin Q, ∑ s : Fin k, ∑ j : Fin M,
                    (if ∀ u : Fin k, u.val ≤ s.val →
                      π (ordPerm s) ≤ π (ordPerm u) then (1 : ℝ) else 0) *
                    (if aVal (ordPerm s) ≤ rad t j.castSucc ∧ rad t j.castSucc < bVal (ordPerm s)
                      then rad t j.castSucc else 0)
                  · exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
                  · rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun s _ => ?_
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
                · rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm
      -- Evaluate the permutation factor `= |Perm(Fin k)| / (s + 1)` by reindexing `π ↦ π *
      -- ordPerm`.
      have hperm_eq : ∀ s : Fin k,
          (∑ π : Equiv.Perm (Fin k),
            if ∀ u : Fin k, u.val ≤ s.val → π (ordPerm s) ≤ π (ordPerm u) then (1 : ℝ) else 0) =
          (Fintype.card (Equiv.Perm (Fin k)) : ℝ) / ((s.val : ℝ) + 1) := by
        intro s
        have hbij : (∑ π : Equiv.Perm (Fin k),
            if ∀ u : Fin k, u.val ≤ s.val → π (ordPerm s) ≤ π (ordPerm u) then (1 : ℝ) else 0) =
          (∑ π : Equiv.Perm (Fin k),
            if ∀ u : Fin k, u.val ≤ s.val → π s ≤ π u then (1 : ℝ) else 0) := by
          refine Fintype.sum_equiv (Equiv.mulRight ordPerm) _ _ fun π => ?_
          simp [Equiv.Perm.mul_apply]
        rw [hbij, Finset.sum_boole]
        exact (eq_div_iff (by positivity)).mpr (card_perm_min_prefix k s)
      -- Bound the `t, j` sum for each `s : Fin k`: `≤ 4 * Q * dist x y`.
      have hgrid_le : ∀ s : Fin k,
          (∑ t : Fin Q, ∑ j : Fin M,
            if aVal (ordPerm s) ≤ rad t j.castSucc ∧ rad t j.castSucc < bVal (ordPerm s)
            then rad t j.castSucc else 0) ≤
          4 * (Q : ℝ) * dist x y := by
        intro s
        set a := aVal (ordPerm s)
        set b := bVal (ordPerm s)
        have hswap :
            (∑ t : Fin Q, ∑ j : Fin M,
              if a ≤ rad t j.castSucc ∧ rad t j.castSucc < b then rad t j.castSucc else 0) ≤
            2 * (Q : ℝ) * ∑ j : Fin M,
              ((Finset.univ.filter fun t : Fin Q =>
                  a ≤ rad t j.castSucc ∧ rad t j.castSucc < b).card : ℝ) *
                ((2 : ℝ) ^ (Lmin + (j.val : ℤ) - 1) / (Q : ℝ)) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          have hrad_le2 : ∀ t : Fin Q, rad t j.castSucc ≤ 2 * (2 : ℝ) ^ (Lmin + (j.val : ℤ) - 1) :=
            fun t => by
              dsimp only [rad]
              have ht2 : 1 + (t.val : ℝ) / (Q : ℝ) ≤ 2 := by
                have : (t.val : ℝ) / (Q : ℝ) ≤ 1 :=
                  (div_le_one (by positivity)).mpr (by exact_mod_cast t.isLt.le)
                linarith
              exact mul_le_mul_of_nonneg_right ht2 (zpow_nonneg zero_le_two _)
          calc ∑ t : Fin Q, (if a ≤ rad t j.castSucc ∧ rad t j.castSucc < b
                  then rad t j.castSucc else 0)
              ≤ ∑ t : Fin Q, (if a ≤ rad t j.castSucc ∧ rad t j.castSucc < b
                  then 2 * (2 : ℝ) ^ (Lmin + (j.val : ℤ) - 1) else 0) :=
                Finset.sum_le_sum fun t _ => by
                  split_ifs
                  · exact hrad_le2 t
                  · exact le_rfl
            _ = ((Finset.univ.filter fun t : Fin Q =>
                    a ≤ rad t j.castSucc ∧ rad t j.castSucc < b).card : ℝ) *
                  (2 * (2 : ℝ) ^ (Lmin + (j.val : ℤ) - 1)) := by
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            _ = 2 * (Q : ℝ) * (((Finset.univ.filter fun t : Fin Q =>
                    a ≤ rad t j.castSucc ∧ rad t j.castSucc < b).card : ℝ) *
                  ((2 : ℝ) ^ (Lmin + (j.val : ℤ) - 1) / (Q : ℝ))) := by
                have hQne : (Q : ℝ) ≠ 0 := by positivity
                field_simp [hQne]
        have hshell_sum :
            (∑ j : Fin M,
              ((Finset.univ.filter fun t : Fin Q =>
                  a ≤ rad t j.castSucc ∧ rad t j.castSucc < b).card : ℝ) *
                ((2 : ℝ) ^ (Lmin + (j.val : ℤ) - 1) / (Q : ℝ))) ≤
            (b - a) + δ := by
          have h1 := Finset.sum_le_sum (s := Finset.univ) fun (j : Fin M) _ =>
            dyadic_grid_count_le Q hQ_pos (Lmin + (j.val : ℤ) - 1) a b
          rw [Finset.sum_add_distrib] at h1
          have hpart1 : (∑ j : Fin M,
              max 0 (min b ((2 : ℝ) ^ (Lmin + (j.val : ℤ) - 1 + 1)) -
                max a ((2 : ℝ) ^ (Lmin + (j.val : ℤ) - 1)))) ≤ b - a := by
            let c : ℕ → ℝ := fun r => (2 : ℝ) ^ (Lmin + (r : ℤ) - 1)
            have hcmono : ∀ r, c r ≤ c (r + 1) := fun r => by
              dsimp only [c]
              exact zpow_le_zpow_right₀ one_le_two (by omega)
            have heq : (∑ j : Fin M,
                max 0 (min b ((2 : ℝ) ^ (Lmin + (j.val : ℤ) - 1 + 1)) -
                  max a ((2 : ℝ) ^ (Lmin + (j.val : ℤ) - 1)))) =
                ∑ r ∈ Finset.range M, max 0 (min b (c (r + 1)) - max a (c r)) := by
              rw [Fin.sum_univ_eq_sum_range (fun r =>
                max 0 (min b ((2 : ℝ) ^ (Lmin + (r : ℤ) - 1 + 1)) -
                  max a ((2 : ℝ) ^ (Lmin + (r : ℤ) - 1)))) M]
              refine Finset.sum_congr rfl fun r _ => ?_
              have hexp : Lmin + (r : ℤ) - 1 + 1 = Lmin + ((r + 1 : ℕ) : ℤ) - 1 := by
                push_cast; omega
              dsimp only [c]; rw [hexp]
            rw [heq]
            exact sum_shell_overlap_le hcmono (hab_le (ordPerm s)).1
          have hpart2 : (∑ j : Fin M, (2 : ℝ) ^ (Lmin + (j.val : ℤ) - 1) / (Q : ℝ)) ≤ δ := by
            have hgeom : (∑ j : Fin M, (2 : ℝ) ^ (Lmin + (j.val : ℤ) - 1)) ≤ (2 : ℝ) ^ Lmax := by
              have hsum_nat : ∀ r : ℕ, (∑ t ∈ Finset.range r, (2 : ℝ) ^ t) ≤ (2 : ℝ) ^ r := by
                intro r
                induction r with
                | zero => simp
                | succ r ihr => rw [Finset.sum_range_succ, pow_succ]; linarith
              have heq : (∑ j : Fin M, (2 : ℝ) ^ (Lmin + (j.val : ℤ) - 1)) =
                  (2 : ℝ) ^ (Lmin - 1) * ∑ t ∈ Finset.range M, (2 : ℝ) ^ t := by
                rw [Fin.sum_univ_eq_sum_range (fun t => (2 : ℝ) ^ (Lmin + (t : ℤ) - 1)) M,
                  Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => ?_
                have hexp : Lmin + (t : ℤ) - 1 = (Lmin - 1) + (t : ℤ) := by omega
                rw [hexp, zpow_add₀ two_ne_zero, zpow_natCast]
              rw [heq]
              calc (2 : ℝ) ^ (Lmin - 1) * ∑ t ∈ Finset.range M, (2 : ℝ) ^ t
                  ≤ (2 : ℝ) ^ (Lmin - 1) * (2 : ℝ) ^ M :=
                    mul_le_mul_of_nonneg_left (hsum_nat M) (zpow_nonneg zero_le_two _)
                _ = (2 : ℝ) ^ (Lmax - 1) := by
                    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; omega
                _ ≤ (2 : ℝ) ^ Lmax := zpow_le_zpow_right₀ one_le_two (by omega)
            have hdiv_eq : (∑ j : Fin M, (2 : ℝ) ^ (Lmin + (j.val : ℤ) - 1) / (Q : ℝ)) =
                (∑ j : Fin M, (2 : ℝ) ^ (Lmin + (j.val : ℤ) - 1)) / (Q : ℝ) := by
              simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
            rw [hdiv_eq]
            exact (div_le_div_of_nonneg_right hgeom (by positivity)).trans hQ_bound
          exact h1.trans (add_le_add hpart1 hpart2)
        have hba : (b - a) + δ ≤ 2 * dist x y := by
          linarith [(hab_le (ordPerm s)).2, hδ_le x y hxy]
        have h2Q : (0 : ℝ) ≤ 2 * (Q : ℝ) := by positivity
        nlinarith [hswap, hshell_sum, hba, h2Q]
      -- Combine everything!
      have htotal :
          (∑ ω : Equiv.Perm (Fin k) × Fin Q, (T ω).treeDist x y) ≤
            (48 * ∑ s : Fin k, (1 : ℝ) / ((s.val : ℝ) + 1)) * dist x y *
              (Fintype.card (Equiv.Perm (Fin k) × Fin Q) : ℝ) := by
        calc ∑ ω : Equiv.Perm (Fin k) × Fin Q, (T ω).treeDist x y
            ≤ 12 * ∑ s : Fin k,
                ((Fintype.card (Equiv.Perm (Fin k)) : ℝ) / ((s.val : ℝ) + 1)) *
                (4 * (Q : ℝ) * dist x y) := by
                refine hsum_step1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_)
                  (by norm_num))
                rw [hperm_eq s]
                exact mul_le_mul_of_nonneg_left (hgrid_le s) (by positivity)
          _ = (48 * ∑ s : Fin k, (1 : ℝ) / ((s.val : ℝ) + 1)) * dist x y *
                (Fintype.card (Equiv.Perm (Fin k) × Fin Q) : ℝ) := by
                rw [hcard_prod]
                simp_rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun s _ => by ring
      have hharm := harmonic_le_three_log hcard
      have hmul_nn : 0 ≤ dist x y * (Fintype.card (Equiv.Perm (Fin k) × Fin Q) : ℝ) :=
        mul_nonneg dist_nonneg hcard_pos.le
      calc ∑ ω : Equiv.Perm (Fin k) × Fin Q, (T ω).treeDist x y
          ≤ (48 * ∑ s : Fin k, (1 : ℝ) / ((s.val : ℝ) + 1)) * dist x y *
              (Fintype.card (Equiv.Perm (Fin k) × Fin Q) : ℝ) := htotal
        _ = (48 * ∑ s : Fin k, (1 : ℝ) / ((s.val : ℝ) + 1)) *
              (dist x y * (Fintype.card (Equiv.Perm (Fin k) × Fin Q) : ℝ)) := by ring
        _ ≤ (48 * (3 * Real.log (k : ℝ))) *
              (dist x y * (Fintype.card (Equiv.Perm (Fin k) × Fin Q) : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hharm (by norm_num)) hmul_nn
        _ = 144 * Real.log (Fintype.card X : ℝ) * dist x y *
              (Fintype.card (Equiv.Perm (Fin k) × Fin Q) : ℝ) := by ring

/-- **Single-tree FRT corollary**: for any finite metric space `X` (`|X| ≥ 2`) and any nonnegative
pair weights `w : X → X → ℝ`, there exists a single dominating `HierarchicalTree X` whose
weighted tree distance is at most `144 * Real.log (Fintype.card X)` times the weighted metric
distance. -/
theorem exists_hierarchicalTree_weighted_bound {X : Type*} [Fintype X] [MetricSpace X]
    (hcard : 2 ≤ Fintype.card X) {w : X → X → ℝ} (hw : ∀ a b, 0 ≤ w a b) :
    ∃ T : HierarchicalTree X,
      (∀ (i : Fin T.numLevels) (x : X),
        dist (T.center i.castSucc x) (T.center i.succ x) ≤ T.edgeWeight i) ∧
      (∑ a : X, ∑ b : X, w a b * T.treeDist a b) ≤
        144 * Real.log (Fintype.card X : ℝ) * ∑ a : X, ∑ b : X, w a b * dist a b := by
  obtain ⟨Ω, _, hΩne, T, hstep, hexp⟩ := exists_prob_hierarchicalTree_embedding (X := X) hcard
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have havg :
      ∑ ω : Ω, (∑ a : X, ∑ b : X, w a b * (T ω).treeDist a b) ≤
        ∑ _ω : Ω,
          (144 * Real.log (Fintype.card X : ℝ) * ∑ a : X, ∑ b : X, w a b * dist a b) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hswap : (∑ ω : Ω, ∑ a : X, ∑ b : X, w a b * (T ω).treeDist a b) =
        ∑ a : X, ∑ b : X, w a b * ∑ ω : Ω, (T ω).treeDist a b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    calc ∑ a : X, ∑ b : X, w a b * ∑ ω : Ω, (T ω).treeDist a b
        ≤ ∑ a : X, ∑ b : X, w a b *
            ((Fintype.card Ω : ℝ) * (144 * Real.log (Fintype.card X : ℝ) * dist a b)) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          have h1 := (div_le_iff₀ hcard_pos).mp (hexp a b)
          exact mul_le_mul_of_nonneg_left (by linarith) (hw a b)
      _ = (Fintype.card Ω : ℝ) *
            (144 * Real.log (Fintype.card X : ℝ) * ∑ a : X, ∑ b : X, w a b * dist a b) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
  obtain ⟨ω, _, hω⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty havg
  exact ⟨T ω, hstep ω, hω⟩

private example :
    ∃ T : HierarchicalTree ({(0 : ℝ), 1} : Finset ℝ),
      (∀ (i : Fin T.numLevels) (x : ({(0 : ℝ), 1} : Finset ℝ)),
        dist (T.center i.castSucc x) (T.center i.succ x) ≤ T.edgeWeight i) ∧
      (∑ a : ({(0 : ℝ), 1} : Finset ℝ),
          ∑ b : ({(0 : ℝ), 1} : Finset ℝ), (1 : ℝ) * T.treeDist a b) ≤
        144 * Real.log (Fintype.card ({(0 : ℝ), 1} : Finset ℝ) : ℝ) *
          ∑ a : ({(0 : ℝ), 1} : Finset ℝ),
            ∑ b : ({(0 : ℝ), 1} : Finset ℝ), (1 : ℝ) * dist a b := by
  have hcard : 2 ≤ Fintype.card ({(0 : ℝ), 1} : Finset ℝ) := by
    rw [Fintype.card_coe, Finset.card_pair (by norm_num)]
  exact exists_hierarchicalTree_weighted_bound hcard (fun _ _ => zero_le_one)

end TreeMetricEmbedding

end Optimization

end PaperLib
