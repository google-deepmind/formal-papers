/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DistanceBalanced
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic

import Mathlib.Tactic.Linarith

/-!
# Distance-Balanced Generalized Petersen Graphs and the Miklavič–Šparl Conjecture

This module develops dihedral orbit criteria, computable closed-form closer-set evaluators, the
Miklavič–Šparl threshold and open conjecture, least-threshold equivalences, and concrete positive
and negative witnesses for distance-balanced and $\ell$-distance-balanced generalized Petersen
graphs `SimpleGraph.generalizedPetersenGraph n k`:

1. **Computable closed-form distance and closer-set evaluator**
   **(`2 ≤ k`, `2 * k < n`, `k ^ 2 ≤ n`)**:
   `SimpleGraph.gpClosedDist` and `SimpleGraph.gpCloserFinset` evaluate shortest-path distances and
   closer vertex sets on `ZMod n ⊕ ZMod n`, with bridge theorems
   `SimpleGraph.dist_generalizedPetersenGraph_eq_gpClosedDist`,
   `SimpleGraph.ncard_closerSet_gp_eq_card_gpCloserFinset`, and
   `SimpleGraph.areDistanceBalanced_gp_iff_card_gpCloserFinset_eq`.
2. **Dihedral orbit reductions for $1$- and $2$-distance-balancedness**:
   `SimpleGraph.isDistanceBalanced_generalizedPetersenGraph_iff` and
   `SimpleGraph.isLDistanceBalanced_one_generalizedPetersenGraph_iff` reduce classical
   ($1$-)distance-balancedness of `GP(n, k)` (`1 ≤ n`) to balance of the single spoke pair
   `(.inl 0, .inr 0)`, while `SimpleGraph.isLDistanceBalanced_two_generalizedPetersenGraph_iff`
   reduces $2$-distance-balancedness (`1 ≤ k`, `2 * k < n`) to simultaneous balance of the two
   canonical mixed pairs `(.inl 0, .inr 1)` and `(.inl 0, .inr (-(k : ZMod n)))`.
3. **Miklavič–Šparl threshold, open conjecture, and least-threshold consequences**:
   `SimpleGraph.miklavicSparlThreshold` ($n_2 = 11$, $n_k = (k + 1)^2$ for odd $k \ge 3$, and
   $n_k = k(k + 2)$ for even $k \ge 4$), regime bounds placing $n \ge n_k$ in the quadratic
   distance regime, the upper-tail non-balance predicate
   `SimpleGraph.IsGPNonLDistanceBalancedAbove`,
   the open conjecture predicates `SimpleGraph.MiklavicSparlConjectureAt` and
   `SimpleGraph.MiklavicSparlConjecture`, the diameter lower bound
   `SimpleGraph.three_le_diam_gp_of_miklavicSparlThreshold_le`, least-threshold characterizations
   `SimpleGraph.miklavicSparlConjectureAt_iff_pred` and
   `SimpleGraph.miklavicSparlConjectureAt_iff_isLeast`, and spoke/mixed-orbit non-balance
   corollaries above $n_k$.
4. **Concrete small witnesses (`GP(5, 2)` vs. `GP(6, 2)`)**:
   exact closer-set cardinalities confirming that the Petersen graph `GP(5, 2)` is both
   distance-balanced and $2$-distance-balanced, whereas the Dürer graph `GP(6, 2)` is neither
   distance-balanced nor $2$-distance-balanced.

## Main declarations

- `SimpleGraph.gpClosedDist`, `SimpleGraph.dist_generalizedPetersenGraph_eq_gpClosedDist`,
  `SimpleGraph.gpCloserFinset`, `SimpleGraph.ncard_closerSet_gp_eq_card_gpCloserFinset`,
  `SimpleGraph.areDistanceBalanced_gp_iff_card_gpCloserFinset_eq`
- `SimpleGraph.isDistanceBalanced_generalizedPetersenGraph_iff`,
  `SimpleGraph.isLDistanceBalanced_one_generalizedPetersenGraph_iff`,
  `SimpleGraph.isLDistanceBalanced_two_generalizedPetersenGraph_iff`
- `SimpleGraph.miklavicSparlThreshold`, `SimpleGraph.eleven_le_miklavicSparlThreshold`,
  `SimpleGraph.two_mul_lt_miklavicSparlThreshold`, `SimpleGraph.sq_lt_miklavicSparlThreshold`,
  `SimpleGraph.IsGPNonLDistanceBalancedAbove`, `SimpleGraph.MiklavicSparlConjectureAt`,
  `SimpleGraph.MiklavicSparlConjecture`,
  `SimpleGraph.three_le_diam_gp_of_miklavicSparlThreshold_le`,
  `SimpleGraph.miklavicSparlConjectureAt_iff_pred`,
  `SimpleGraph.miklavicSparlConjectureAt_iff_isLeast`,
  `SimpleGraph.IsGPNonLDistanceBalancedAbove.not_isDistanceBalanced`,
  `SimpleGraph.IsGPNonLDistanceBalancedAbove.not_areDistanceBalanced_spoke`,
  `SimpleGraph.IsGPNonLDistanceBalancedAbove.not_isLDistanceBalanced_two`,
  `SimpleGraph.IsGPNonLDistanceBalancedAbove.not_both_areDistanceBalanced_mixed`
- `SimpleGraph.ncard_closerSet_gp_five_two_inl_zero_inr_zero`,
  `SimpleGraph.ncard_closerSet_gp_five_two_inr_zero_inl_zero`,
  `SimpleGraph.ncard_closerSet_gp_five_two_inl_zero_inr_one`,
  `SimpleGraph.ncard_closerSet_gp_five_two_inr_one_inl_zero`,
  `SimpleGraph.ncard_closerSet_gp_five_two_inl_zero_inr_three`,
  `SimpleGraph.ncard_closerSet_gp_five_two_inr_three_inl_zero`,
  `SimpleGraph.isDistanceBalanced_generalizedPetersenGraph_five_two`,
  `SimpleGraph.isLDistanceBalanced_two_generalizedPetersenGraph_five_two`,
  `SimpleGraph.ncard_closerSet_gp_six_two_inl_zero_inr_zero`,
  `SimpleGraph.ncard_closerSet_gp_six_two_inr_zero_inl_zero`,
  `SimpleGraph.ncard_closerSet_gp_six_two_inl_zero_inr_one`,
  `SimpleGraph.ncard_closerSet_gp_six_two_inr_one_inl_zero`,
  `SimpleGraph.not_isDistanceBalanced_generalizedPetersenGraph_six_two`,
  `SimpleGraph.not_isLDistanceBalanced_two_generalizedPetersenGraph_six_two`

## References

* Gang Ma, Jianfeng Wang, Sandi Klavžar, *On $\{1,2\}$-distance-balancedness of generalized
  Petersen graphs*, arXiv:2407.02635 (2024) (source licensed under CC BY 4.0).
-/

namespace SimpleGraph

/-! ### 1. Computable Closed-Form Distance and Closer-Set Evaluator -/

section ClosedFormEvaluator

/-- Computable closed-form shortest-path distance expression on `ZMod n ⊕ ZMod n` for the
generalized Petersen graph `GP(n, k)` in the quadratic regime `2 ≤ k`, `2 * k < n`, `k ^ 2 ≤ n`. -/
@[expose] public def gpClosedDist (n k : ℕ) : ZMod n ⊕ ZMod n → ZMod n ⊕ ZMod n → ℕ
  | .inl i, .inl j => min (min (j - i).val (n - (j - i).val)) (gpMixedDist n k (j - i).val + 2)
  | .inl i, .inr j => gpMixedDist n k (j - i).val + 1
  | .inr i, .inl j => gpMixedDist n k (j - i).val + 1
  | .inr i, .inr j => min (gpPureInnerDist n k (j - i).val) (gpMixedDist n k (j - i).val + 2)

/-- Explicit case-split formula for `SimpleGraph.gpClosedDist`. -/
public theorem gpClosedDist_def (n k : ℕ) (u v : ZMod n ⊕ ZMod n) :
    gpClosedDist n k u v =
      match u, v with
      | .inl i, .inl j => min (min (j - i).val (n - (j - i).val)) (gpMixedDist n k (j - i).val + 2)
      | .inl i, .inr j => gpMixedDist n k (j - i).val + 1
      | .inr i, .inl j => gpMixedDist n k (j - i).val + 1
      | .inr i, .inr j =>
          min (gpPureInnerDist n k (j - i).val) (gpMixedDist n k (j - i).val + 2) := by
  cases u <;> cases v <;> rfl

@[simp, grind =]
public theorem gpClosedDist_inl_inl (n k : ℕ) (i j : ZMod n) :
    gpClosedDist n k (.inl i) (.inl j) =
      min (min (j - i).val (n - (j - i).val)) (gpMixedDist n k (j - i).val + 2) :=
  rfl

@[simp, grind =]
public theorem gpClosedDist_inl_inr (n k : ℕ) (i j : ZMod n) :
    gpClosedDist n k (.inl i) (.inr j) = gpMixedDist n k (j - i).val + 1 :=
  rfl

@[simp, grind =]
public theorem gpClosedDist_inr_inl (n k : ℕ) (i j : ZMod n) :
    gpClosedDist n k (.inr i) (.inl j) = gpMixedDist n k (j - i).val + 1 :=
  rfl

@[simp, grind =]
public theorem gpClosedDist_inr_inr (n k : ℕ) (i j : ZMod n) :
    gpClosedDist n k (.inr i) (.inr j) =
      min (gpPureInnerDist n k (j - i).val) (gpMixedDist n k (j - i).val + 2) :=
  rfl

/-- Whenever `2 ≤ k`, `2 * k < n`, and `k ^ 2 ≤ n`, the graph distance
`(generalizedPetersenGraph n k).dist u v` agrees with `gpClosedDist n k u v` for all vertices
`u, v : ZMod n ⊕ ZMod n`. -/
public theorem dist_generalizedPetersenGraph_eq_gpClosedDist {n k : ℕ} (hk : 2 ≤ k)
    (hnk : 2 * k < n) (hsq : k ^ 2 ≤ n) (u v : ZMod n ⊕ ZMod n) :
    (generalizedPetersenGraph n k).dist u v = gpClosedDist n k u v := by
  have : NeZero n := ⟨by omega⟩
  rcases u with i | i <;> rcases v with j | j
  · have hj : j = i + (((j - i).val : ℕ) : ZMod n) := by
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    conv_lhs => rw [hj]
    exact dist_generalizedPetersenGraph_inl_add_inl hk hnk hsq (ZMod.val_lt (j - i)) i
  · have hj : j = i + (((j - i).val : ℕ) : ZMod n) := by
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    conv_lhs => rw [hj]
    exact dist_generalizedPetersenGraph_inl_add_inr hk hnk hsq (ZMod.val_lt (j - i)) i
  · have hj : j = i + (((j - i).val : ℕ) : ZMod n) := by
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    conv_lhs => rw [hj]
    exact dist_generalizedPetersenGraph_inr_add_inl hk hnk hsq (ZMod.val_lt (j - i)) i
  · have hj : j = i + (((j - i).val : ℕ) : ZMod n) := by
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    conv_lhs => rw [hj]
    exact dist_generalizedPetersenGraph_inr_add_inr hk hnk hsq (ZMod.val_lt (j - i)) i

/-- Computable `Finset` of vertices strictly closer to `x` than to `y` under `gpClosedDist n k`. -/
@[expose] public def gpCloserFinset (n k : ℕ) [NeZero n] (x y : ZMod n ⊕ ZMod n) :
    Finset (ZMod n ⊕ ZMod n) :=
  Finset.univ.filter fun w ↦ gpClosedDist n k w x < gpClosedDist n k w y

/-- Explicit `Finset.filter` formula for `SimpleGraph.gpCloserFinset`. -/
public theorem gpCloserFinset_def (n k : ℕ) [NeZero n] (x y : ZMod n ⊕ ZMod n) :
    gpCloserFinset n k x y =
      Finset.univ.filter fun w ↦ gpClosedDist n k w x < gpClosedDist n k w y :=
  rfl

@[simp, grind =]
public theorem mem_gpCloserFinset {n k : ℕ} [NeZero n] {x y w : ZMod n ⊕ ZMod n} :
    w ∈ gpCloserFinset n k x y ↔ gpClosedDist n k w x < gpClosedDist n k w y := by
  simp [gpCloserFinset]

/-- In the quadratic regime `2 ≤ k`, `2 * k < n`, `k ^ 2 ≤ n`, the closer-set cardinality
`((generalizedPetersenGraph n k).closerSet x y).ncard` equals `(gpCloserFinset n k x y).card`. -/
public theorem ncard_closerSet_gp_eq_card_gpCloserFinset {n k : ℕ} [NeZero n] (hk : 2 ≤ k)
    (hnk : 2 * k < n) (hsq : k ^ 2 ≤ n) (x y : ZMod n ⊕ ZMod n) :
    ((generalizedPetersenGraph n k).closerSet x y).ncard = (gpCloserFinset n k x y).card := by
  have hconn := connected_generalizedPetersenGraph (n := n) (k := k) (by omega)
  have hset : (generalizedPetersenGraph n k).closerSet x y =
      (gpCloserFinset n k x y : Set (ZMod n ⊕ ZMod n)) := by
    ext w
    rw [hconn.mem_closerSet_iff, Finset.mem_coe, mem_gpCloserFinset,
      dist_generalizedPetersenGraph_eq_gpClosedDist hk hnk hsq w x,
      dist_generalizedPetersenGraph_eq_gpClosedDist hk hnk hsq w y]
  rw [hset, Set.ncard_coe_finset]

/-- In the quadratic regime `2 ≤ k`, `2 * k < n`, `k ^ 2 ≤ n`, vertices `x` and `y` are
distance-balanced in `GP(n, k)` if and only if `gpCloserFinset n k x y` and
`gpCloserFinset n k y x` have equal cardinality. -/
public theorem areDistanceBalanced_gp_iff_card_gpCloserFinset_eq {n k : ℕ} [NeZero n] (hk : 2 ≤ k)
    (hnk : 2 * k < n) (hsq : k ^ 2 ≤ n) (x y : ZMod n ⊕ ZMod n) :
    (generalizedPetersenGraph n k).AreDistanceBalanced x y ↔
      (gpCloserFinset n k x y).card = (gpCloserFinset n k y x).card := by
  rw [areDistanceBalanced_iff_ncard_eq,
    ncard_closerSet_gp_eq_card_gpCloserFinset hk hnk hsq x y,
    ncard_closerSet_gp_eq_card_gpCloserFinset hk hnk hsq y x]

end ClosedFormEvaluator

/-! ### 2. Dihedral Orbit Criteria for $1$- and $2$-Distance-Balancedness -/

section DihedralOrbitCriteria

/-- For `1 ≤ n`, the generalized Petersen graph `GP(n, k)` is distance-balanced if and only if the
canonical spoke pair `(.inl 0, .inr 0)` is distance-balanced in `GP(n, k)`. -/
public theorem isDistanceBalanced_generalizedPetersenGraph_iff {n k : ℕ} (hn : 1 ≤ n) :
    (generalizedPetersenGraph n k).IsDistanceBalanced ↔
      (generalizedPetersenGraph n k).AreDistanceBalanced (.inl 0) (.inr 0) := by
  have : NeZero n := ⟨by omega⟩
  have hconn := connected_generalizedPetersenGraph (k := k) hn
  have hdiam : 1 ≤ (generalizedPetersenGraph n k).diam := by
    have htop : (generalizedPetersenGraph n k).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
    calc 1 = (generalizedPetersenGraph n k).dist (.inl 0) (.inr 0) :=
          (dist_generalizedPetersenGraph_spoke 0).symm
      _ ≤ (generalizedPetersenGraph n k).diam := dist_le_diam htop
  rw [isDistanceBalanced_iff_adj_areDistanceBalanced]
  refine ⟨fun ⟨_, _, h⟩ ↦ h (.inl 0) (.inr 0) (generalizedPetersenGraph_adj_spoke 0),
    fun h0 ↦ ⟨hconn, hdiam, fun x y hadj ↦ ?_⟩⟩
  rcases gp_adj_orbits hadj with ⟨φ, hx, hy⟩ | ⟨φ, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
  · exact areDistanceBalanced_of_iso_swap φ hx hy
  · exact φ.areDistanceBalanced_iff.mp (by rwa [hx, hy])
  · exact φ.areDistanceBalanced_iff.mp (by rw [hx, hy]; exact h0.symm)

/-- For `1 ≤ n`, `GP(n, k)` is $1$-distance-balanced if and only if the canonical spoke pair
`(.inl 0, .inr 0)` is distance-balanced in `GP(n, k)`. -/
public theorem isLDistanceBalanced_one_generalizedPetersenGraph_iff {n k : ℕ} (hn : 1 ≤ n) :
    (generalizedPetersenGraph n k).IsLDistanceBalanced 1 ↔
      (generalizedPetersenGraph n k).AreDistanceBalanced (.inl 0) (.inr 0) := by
  rw [← isDistanceBalanced_def, isDistanceBalanced_generalizedPetersenGraph_iff hn]

/-- For `1 ≤ k` and `2 * k < n`, `GP(n, k)` is $2$-distance-balanced if and only if both canonical
mixed pairs `(.inl 0, .inr 1)` and `(.inl 0, .inr (-(k : ZMod n)))` are distance-balanced in
`GP(n, k)`. -/
public theorem isLDistanceBalanced_two_generalizedPetersenGraph_iff {n k : ℕ} (hk : 1 ≤ k)
    (hnk : 2 * k < n) :
    (generalizedPetersenGraph n k).IsLDistanceBalanced 2 ↔
      (generalizedPetersenGraph n k).AreDistanceBalanced (.inl 0) (.inr 1) ∧
        (generalizedPetersenGraph n k).AreDistanceBalanced (.inl 0) (.inr (-(k : ZMod n))) := by
  have hn3 : 3 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hconn := connected_generalizedPetersenGraph (n := n) (k := k) (by omega)
  have hdiam := two_le_diam_generalizedPetersenGraph (k := k) hn3
  rw [isLDistanceBalanced_iff]
  refine ⟨fun ⟨_, _, _, h⟩ ↦
    ⟨areDistanceBalanced_iff_ncard_eq.mpr (h _ _ (dist_generalizedPetersenGraph_inl_inr_one hn3)),
     areDistanceBalanced_iff_ncard_eq.mpr
       (h _ _ (dist_generalizedPetersenGraph_inl_inr_neg_k hk hnk))⟩, ?_⟩
  rintro ⟨h1, hk0⟩
  refine ⟨hconn, by decide, hdiam, fun x y hd ↦ areDistanceBalanced_iff_ncard_eq.mp ?_⟩
  rcases gp_dist_eq_two_orbits hd with
    ⟨φ, hx, hy⟩ | ⟨φ, ⟨hx, hy⟩ | ⟨hy, hx⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
  · exact areDistanceBalanced_of_iso_swap φ hx hy
  · exact φ.areDistanceBalanced_iff.mp (by rwa [hx, hy])
  · exact φ.areDistanceBalanced_iff.mp (by rw [hx, hy]; exact h1.symm)
  · exact φ.areDistanceBalanced_iff.mp (by rwa [hx, hy])
  · exact φ.areDistanceBalanced_iff.mp (by rw [hx, hy]; exact hk0.symm)

end DihedralOrbitCriteria

/-! ### 3. Miklavič–Šparl Threshold, Open Conjecture, and Least-Threshold Consequences -/

section MiklavicSparlConjecture

/-- The **Miklavič–Šparl threshold** $n_k$: equals `11` for `k = 2`, `(k + 1) ^ 2` when `k ≠ 2` is
odd, and `k * (k + 2)` when `k ≠ 2` is even. -/
@[expose] public def miklavicSparlThreshold (k : ℕ) : ℕ :=
  if k = 2 then 11 else if Odd k then (k + 1) ^ 2 else k * (k + 2)

/-- Explicit formula for `SimpleGraph.miklavicSparlThreshold`. -/
public theorem miklavicSparlThreshold_def (k : ℕ) :
    miklavicSparlThreshold k =
      if k = 2 then 11 else if Odd k then (k + 1) ^ 2 else k * (k + 2) :=
  rfl

@[simp, grind =]
public theorem miklavicSparlThreshold_two : miklavicSparlThreshold 2 = 11 :=
  rfl

/-- For every odd natural number `k`, `miklavicSparlThreshold k = (k + 1) ^ 2`. -/
public theorem miklavicSparlThreshold_of_odd {k : ℕ} (hodd : Odd k) :
    miklavicSparlThreshold k = (k + 1) ^ 2 := by
  have hk2 : k ≠ 2 := by
    rintro rfl
    exact (Nat.not_odd_iff_even.mpr (by decide)) hodd
  simp [miklavicSparlThreshold, hk2, hodd]

/-- For every even natural number `k` with `3 ≤ k`, `miklavicSparlThreshold k = k * (k + 2)`. -/
public theorem miklavicSparlThreshold_of_even {k : ℕ} (hk : 3 ≤ k) (heven : Even k) :
    miklavicSparlThreshold k = k * (k + 2) := by
  have hk2 : k ≠ 2 := by omega
  have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr heven
  simp [miklavicSparlThreshold, hk2, hno]

/-- For every `k ≥ 2`, `11 ≤ miklavicSparlThreshold k`. -/
public theorem eleven_le_miklavicSparlThreshold {k : ℕ} (hk : 2 ≤ k) :
    11 ≤ miklavicSparlThreshold k := by
  by_cases hk2 : k = 2
  · subst hk2; decide
  · have hk3 : 3 ≤ k := by omega
    rcases Nat.even_or_odd k with heven | hodd
    · rw [miklavicSparlThreshold_of_even hk3 heven]; nlinarith
    · rw [miklavicSparlThreshold_of_odd hodd]; nlinarith

/-- For every `k ≥ 2`, `2 * k < miklavicSparlThreshold k`. -/
public theorem two_mul_lt_miklavicSparlThreshold {k : ℕ} (hk : 2 ≤ k) :
    2 * k < miklavicSparlThreshold k := by
  by_cases hk2 : k = 2
  · subst hk2; decide
  · have hk3 : 3 ≤ k := by omega
    rcases Nat.even_or_odd k with heven | hodd
    · rw [miklavicSparlThreshold_of_even hk3 heven]; nlinarith
    · rw [miklavicSparlThreshold_of_odd hodd]; nlinarith

/-- For every `k ≥ 2`, `k ^ 2 < miklavicSparlThreshold k`. -/
public theorem sq_lt_miklavicSparlThreshold {k : ℕ} (hk : 2 ≤ k) :
    k ^ 2 < miklavicSparlThreshold k := by
  by_cases hk2 : k = 2
  · subst hk2; decide
  · have hk3 : 3 ≤ k := by omega
    rcases Nat.even_or_odd k with heven | hodd
    · rw [miklavicSparlThreshold_of_even hk3 heven]; nlinarith
    · rw [miklavicSparlThreshold_of_odd hodd]; nlinarith

private lemma three_mul_add_one_le_miklavicSparlThreshold {k : ℕ} (hk : 2 ≤ k) :
    3 * k + 1 ≤ miklavicSparlThreshold k := by
  by_cases hk2 : k = 2
  · subst hk2; decide
  · have hk3 : 3 ≤ k := by omega
    rcases Nat.even_or_odd k with heven | hodd
    · rw [miklavicSparlThreshold_of_even hk3 heven]; nlinarith
    · rw [miklavicSparlThreshold_of_odd hodd]; nlinarith

private lemma one_le_gpStepCost {k y : ℕ} (hy : 1 ≤ y) : 1 ≤ gpStepCost k y := by
  rw [gpStepCost_def]
  refine le_min ?_ (Nat.le_add_right_of_le (Nat.le_add_left 1 (y / k)))
  by_contra hlt
  have hsum : y / k + y % k = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hlt)
  obtain ⟨hdiv, hmod⟩ := Nat.add_eq_zero_iff.mp hsum
  have hy0 := Nat.div_add_mod y k
  rw [hdiv, hmod, mul_zero, add_zero] at hy0
  omega

/-- Upper-tail non-$\ell$-distance-balancedness property $P_k(m)$: for every $n > m$ and every
integer $\ell$ with $1 \le \ell < \mathrm{diam}(\mathrm{GP}(n, k))$, the graph `GP(n, k)` is not
$\ell$-distance-balanced. -/
def IsGPNonLDistanceBalancedAbove (k m : ℕ) : Prop :=
  ∀ n : ℕ, m < n → ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < (generalizedPetersenGraph n k).diam →
    ¬ (generalizedPetersenGraph n k).IsLDistanceBalanced ℓ

/-- Definitional unfolding of `SimpleGraph.IsGPNonLDistanceBalancedAbove`. -/
theorem isGPNonLDistanceBalancedAbove_def (k m : ℕ) :
    IsGPNonLDistanceBalancedAbove k m ↔
      ∀ n : ℕ, m < n → ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < (generalizedPetersenGraph n k).diam →
        ¬ (generalizedPetersenGraph n k).IsLDistanceBalanced ℓ :=
  Iff.rfl

/-- `SimpleGraph.IsGPNonLDistanceBalancedAbove k` is upward monotone in the threshold `m`. -/
theorem IsGPNonLDistanceBalancedAbove.mono {k m m' : ℕ}
    (h : IsGPNonLDistanceBalancedAbove k m) (hmm' : m ≤ m') :
    IsGPNonLDistanceBalancedAbove k m' :=
  fun n hn ↦ h n (lt_of_le_of_lt hmm' hn)

/-- The **Miklavič–Šparl conjecture** at parameter `k`: `GP(n, k)` is not $\ell$-distance-balanced
for any `n > miklavicSparlThreshold k` and `1 ≤ ℓ < diam(GP(n, k))`, while at
`n = miklavicSparlThreshold k` there exists `1 ≤ ℓ < diam(GP(n_k, k))` for which `GP(n_k, k)` is
$\ell$-distance-balanced. -/
def MiklavicSparlConjectureAt (k : ℕ) : Prop :=
  IsGPNonLDistanceBalancedAbove k (miklavicSparlThreshold k) ∧
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ < (generalizedPetersenGraph (miklavicSparlThreshold k) k).diam ∧
      (generalizedPetersenGraph (miklavicSparlThreshold k) k).IsLDistanceBalanced ℓ

/-- Definitional unfolding of `SimpleGraph.MiklavicSparlConjectureAt`. -/
theorem miklavicSparlConjectureAt_def (k : ℕ) :
    MiklavicSparlConjectureAt k ↔
      IsGPNonLDistanceBalancedAbove k (miklavicSparlThreshold k) ∧
        ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ < (generalizedPetersenGraph (miklavicSparlThreshold k) k).diam ∧
          (generalizedPetersenGraph (miklavicSparlThreshold k) k).IsLDistanceBalanced ℓ :=
  Iff.rfl

/-- The **Miklavič–Šparl threshold conjecture** across all shift parameters `k ≥ 2`. -/
def MiklavicSparlConjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k → MiklavicSparlConjectureAt k

/-- Definitional unfolding of `SimpleGraph.MiklavicSparlConjecture`. -/
theorem miklavicSparlConjecture_def :
    MiklavicSparlConjecture ↔ ∀ k : ℕ, 2 ≤ k → MiklavicSparlConjectureAt k :=
  Iff.rfl

/-- For every `k ≥ 2` and every `n ≥ miklavicSparlThreshold k`, `GP(n, k)` has diameter at least
`3`. -/
theorem three_le_diam_gp_of_miklavicSparlThreshold_le {n k : ℕ} (hk : 2 ≤ k)
    (hn : miklavicSparlThreshold k ≤ n) :
    3 ≤ (generalizedPetersenGraph n k).diam := by
  have hn11 : 11 ≤ n := (eleven_le_miklavicSparlThreshold hk).trans hn
  have hnk : 2 * k < n := (two_mul_lt_miklavicSparlThreshold hk).trans_le hn
  have hsq : k ^ 2 ≤ n := (sq_lt_miklavicSparlThreshold hk).le.trans hn
  have h3k : 3 * k + 1 ≤ n := (three_mul_add_one_le_miklavicSparlThreshold hk).trans hn
  have : NeZero n := ⟨by omega⟩
  have hconn := connected_generalizedPetersenGraph (n := n) (k := k) (by omega)
  have htop : (generalizedPetersenGraph n k).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hd : 3 ≤ (generalizedPetersenGraph n k).dist (.inr 0) (.inr ((1 : ℕ) : ZMod n)) := by
    rw [dist_generalizedPetersenGraph_inr_zero_inr hk hnk hsq (by omega : 1 < n)]
    refine le_min ?_ ?_
    · rw [gpPureInnerDist_def]
      refine le_min ?_ ?_
      · have hmod : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
        split_ifs <;> omega
      · split_ifs with hmod
        · calc 3 = (3 * k) / k := (Nat.mul_div_cancel 3 (by omega : 0 < k)).symm
            _ ≤ (n - 1) / k := Nat.div_le_div_right (by omega)
        · omega
    · rw [gpMixedDist_def]
      have h1 : 1 ≤ gpStepCost k 1 := one_le_gpStepCost le_rfl
      have h2 : 1 ≤ gpStepCost k (n - 1) := one_le_gpStepCost (by omega)
      omega
  exact hd.trans (dist_le_diam htop)

/-- For `k ≥ 2`, `MiklavicSparlConjectureAt k` holds if and only if the upper-tail property holds
at `miklavicSparlThreshold k` and fails at `miklavicSparlThreshold k - 1`. -/
theorem miklavicSparlConjectureAt_iff_pred {k : ℕ} (hk : 2 ≤ k) :
    MiklavicSparlConjectureAt k ↔
      IsGPNonLDistanceBalancedAbove k (miklavicSparlThreshold k) ∧
        ¬ IsGPNonLDistanceBalancedAbove k (miklavicSparlThreshold k - 1) := by
  have h11 := eleven_le_miklavicSparlThreshold hk
  rw [miklavicSparlConjectureAt_def]
  refine ⟨fun ⟨hup, ℓ, hℓ1, hℓd, hdb⟩ ↦ ⟨hup, fun hpred ↦
    hpred (miklavicSparlThreshold k) (by omega) ℓ hℓ1 hℓd hdb⟩, ?_⟩
  rintro ⟨hup, hnot⟩
  rw [isGPNonLDistanceBalancedAbove_def] at hnot
  push Not at hnot
  obtain ⟨n, hn, ℓ, hℓ1, hℓd, hdb⟩ := hnot
  have hle : n ≤ miklavicSparlThreshold k := by
    by_contra hgt
    exact hup n (by omega) ℓ hℓ1 hℓd hdb
  have hn_eq : n = miklavicSparlThreshold k := by omega
  subst hn_eq
  exact ⟨hup, ℓ, hℓ1, hℓd, hdb⟩

/-- For `k ≥ 2`, `MiklavicSparlConjectureAt k` holds if and only if `miklavicSparlThreshold k` is
the least natural number `m` satisfying `IsGPNonLDistanceBalancedAbove k m`. -/
theorem miklavicSparlConjectureAt_iff_isLeast {k : ℕ} (hk : 2 ≤ k) :
    MiklavicSparlConjectureAt k ↔
      IsLeast {m : ℕ | IsGPNonLDistanceBalancedAbove k m} (miklavicSparlThreshold k) := by
  have h11 := eleven_le_miklavicSparlThreshold hk
  rw [miklavicSparlConjectureAt_iff_pred hk]
  refine ⟨fun ⟨hup, hnot⟩ ↦ ⟨hup, fun m hm ↦ ?_⟩, fun ⟨hup, hlb⟩ ↦ ⟨hup, fun hpred ↦ ?_⟩⟩
  · by_contra hlt
    exact hnot (hm.mono (by omega))
  · have hle : miklavicSparlThreshold k ≤ miklavicSparlThreshold k - 1 := hlb hpred
    omega

/-- Assuming `IsGPNonLDistanceBalancedAbove k (miklavicSparlThreshold k)` for `2 ≤ k`, `GP(n, k)`
is not distance-balanced for any `n > miklavicSparlThreshold k`. -/
theorem IsGPNonLDistanceBalancedAbove.not_isDistanceBalanced {n k : ℕ}
    (h : IsGPNonLDistanceBalancedAbove k (miklavicSparlThreshold k)) (hk : 2 ≤ k)
    (hn : miklavicSparlThreshold k < n) :
    ¬ (generalizedPetersenGraph n k).IsDistanceBalanced := by
  rw [isDistanceBalanced_def]
  exact h n hn 1 le_rfl (by have := three_le_diam_gp_of_miklavicSparlThreshold_le hk hn.le; omega)

/-- Assuming `IsGPNonLDistanceBalancedAbove k (miklavicSparlThreshold k)` for `2 ≤ k`, the
canonical spoke pair `(.inl 0, .inr 0)` is not distance-balanced in `GP(n, k)` for any
`n > miklavicSparlThreshold k`. -/
theorem IsGPNonLDistanceBalancedAbove.not_areDistanceBalanced_spoke {n k : ℕ}
    (h : IsGPNonLDistanceBalancedAbove k (miklavicSparlThreshold k)) (hk : 2 ≤ k)
    (hn : miklavicSparlThreshold k < n) :
    ¬ (generalizedPetersenGraph n k).AreDistanceBalanced (.inl 0) (.inr 0) := by
  have hn1 : 1 ≤ n := by have := eleven_le_miklavicSparlThreshold hk; omega
  rw [← isDistanceBalanced_generalizedPetersenGraph_iff hn1]
  exact h.not_isDistanceBalanced hk hn

/-- Assuming `IsGPNonLDistanceBalancedAbove k (miklavicSparlThreshold k)` for `2 ≤ k`, `GP(n, k)`
is not $2$-distance-balanced for any `n > miklavicSparlThreshold k`. -/
theorem IsGPNonLDistanceBalancedAbove.not_isLDistanceBalanced_two {n k : ℕ}
    (h : IsGPNonLDistanceBalancedAbove k (miklavicSparlThreshold k)) (hk : 2 ≤ k)
    (hn : miklavicSparlThreshold k < n) :
    ¬ (generalizedPetersenGraph n k).IsLDistanceBalanced 2 :=
  h n hn 2 (by decide) (by have := three_le_diam_gp_of_miklavicSparlThreshold_le hk hn.le; omega)

/-- Assuming `IsGPNonLDistanceBalancedAbove k (miklavicSparlThreshold k)` for `2 ≤ k`, the two
canonical mixed pairs `(.inl 0, .inr 1)` and `(.inl 0, .inr (-(k : ZMod n)))` cannot both be
distance-balanced in `GP(n, k)` for any `n > miklavicSparlThreshold k`. -/
theorem IsGPNonLDistanceBalancedAbove.not_both_areDistanceBalanced_mixed {n k : ℕ}
    (h : IsGPNonLDistanceBalancedAbove k (miklavicSparlThreshold k)) (hk : 2 ≤ k)
    (hn : miklavicSparlThreshold k < n) :
    ¬ ((generalizedPetersenGraph n k).AreDistanceBalanced (.inl 0) (.inr 1) ∧
        (generalizedPetersenGraph n k).AreDistanceBalanced (.inl 0) (.inr (-(k : ZMod n)))) := by
  have hnk : 2 * k < n := (two_mul_lt_miklavicSparlThreshold hk).trans hn
  rw [← isLDistanceBalanced_two_generalizedPetersenGraph_iff (by omega) hnk]
  exact h.not_isLDistanceBalanced_two hk hn

end MiklavicSparlConjecture

/-! ### 4. Concrete Small Witnesses: `GP(5, 2)` vs. `GP(6, 2)` -/

section SmallWitnesses

/-- In `GP(5, 2)`, `closerSet (.inl 0) (.inr 0)` has cardinality `3`. -/
theorem ncard_closerSet_gp_five_two_inl_zero_inr_zero :
    ((generalizedPetersenGraph 5 2).closerSet (.inl 0) (.inr 0)).ncard = 3 := by
  rw [ncard_closerSet_gp_eq_card_gpCloserFinset (by decide) (by decide) (by decide)]
  decide

/-- In `GP(5, 2)`, `closerSet (.inr 0) (.inl 0)` has cardinality `3`. -/
theorem ncard_closerSet_gp_five_two_inr_zero_inl_zero :
    ((generalizedPetersenGraph 5 2).closerSet (.inr 0) (.inl 0)).ncard = 3 := by
  rw [ncard_closerSet_gp_eq_card_gpCloserFinset (by decide) (by decide) (by decide)]
  decide

/-- In `GP(5, 2)`, `closerSet (.inl 0) (.inr 1)` has cardinality `3`. -/
theorem ncard_closerSet_gp_five_two_inl_zero_inr_one :
    ((generalizedPetersenGraph 5 2).closerSet (.inl 0) (.inr 1)).ncard = 3 := by
  rw [ncard_closerSet_gp_eq_card_gpCloserFinset (by decide) (by decide) (by decide)]
  decide

/-- In `GP(5, 2)`, `closerSet (.inr 1) (.inl 0)` has cardinality `3`. -/
theorem ncard_closerSet_gp_five_two_inr_one_inl_zero :
    ((generalizedPetersenGraph 5 2).closerSet (.inr 1) (.inl 0)).ncard = 3 := by
  rw [ncard_closerSet_gp_eq_card_gpCloserFinset (by decide) (by decide) (by decide)]
  decide

/-- In `GP(5, 2)`, `closerSet (.inl 0) (.inr 3)` has cardinality `3`. -/
theorem ncard_closerSet_gp_five_two_inl_zero_inr_three :
    ((generalizedPetersenGraph 5 2).closerSet (.inl 0) (.inr 3)).ncard = 3 := by
  rw [ncard_closerSet_gp_eq_card_gpCloserFinset (by decide) (by decide) (by decide)]
  decide

/-- In `GP(5, 2)`, `closerSet (.inr 3) (.inl 0)` has cardinality `3`. -/
theorem ncard_closerSet_gp_five_two_inr_three_inl_zero :
    ((generalizedPetersenGraph 5 2).closerSet (.inr 3) (.inl 0)).ncard = 3 := by
  rw [ncard_closerSet_gp_eq_card_gpCloserFinset (by decide) (by decide) (by decide)]
  decide

/-- The classical Petersen graph `GP(5, 2)` is distance-balanced. -/
theorem isDistanceBalanced_generalizedPetersenGraph_five_two :
    (generalizedPetersenGraph 5 2).IsDistanceBalanced := by
  rw [isDistanceBalanced_generalizedPetersenGraph_iff (by decide),
    areDistanceBalanced_iff_ncard_eq,
    ncard_closerSet_gp_five_two_inl_zero_inr_zero,
    ncard_closerSet_gp_five_two_inr_zero_inl_zero]

/-- The classical Petersen graph `GP(5, 2)` is $2$-distance-balanced. -/
theorem isLDistanceBalanced_two_generalizedPetersenGraph_five_two :
    (generalizedPetersenGraph 5 2).IsLDistanceBalanced 2 := by
  rw [isLDistanceBalanced_two_generalizedPetersenGraph_iff (by decide) (by decide)]
  have hneg : -((2 : ℕ) : ZMod 5) = 3 := by decide
  rw [hneg, areDistanceBalanced_iff_ncard_eq, areDistanceBalanced_iff_ncard_eq,
    ncard_closerSet_gp_five_two_inl_zero_inr_one,
    ncard_closerSet_gp_five_two_inr_one_inl_zero,
    ncard_closerSet_gp_five_two_inl_zero_inr_three,
    ncard_closerSet_gp_five_two_inr_three_inl_zero]
  exact ⟨rfl, rfl⟩

/-- In the Dürer graph `GP(6, 2)`, `closerSet (.inl 0) (.inr 0)` has cardinality `6`. -/
theorem ncard_closerSet_gp_six_two_inl_zero_inr_zero :
    ((generalizedPetersenGraph 6 2).closerSet (.inl 0) (.inr 0)).ncard = 6 := by
  rw [ncard_closerSet_gp_eq_card_gpCloserFinset (by decide) (by decide) (by decide)]
  decide

/-- In the Dürer graph `GP(6, 2)`, `closerSet (.inr 0) (.inl 0)` has cardinality `3`. -/
theorem ncard_closerSet_gp_six_two_inr_zero_inl_zero :
    ((generalizedPetersenGraph 6 2).closerSet (.inr 0) (.inl 0)).ncard = 3 := by
  rw [ncard_closerSet_gp_eq_card_gpCloserFinset (by decide) (by decide) (by decide)]
  decide

/-- In the Dürer graph `GP(6, 2)`, `closerSet (.inl 0) (.inr 1)` has cardinality `6`. -/
theorem ncard_closerSet_gp_six_two_inl_zero_inr_one :
    ((generalizedPetersenGraph 6 2).closerSet (.inl 0) (.inr 1)).ncard = 6 := by
  rw [ncard_closerSet_gp_eq_card_gpCloserFinset (by decide) (by decide) (by decide)]
  decide

/-- In the Dürer graph `GP(6, 2)`, `closerSet (.inr 1) (.inl 0)` has cardinality `4`. -/
theorem ncard_closerSet_gp_six_two_inr_one_inl_zero :
    ((generalizedPetersenGraph 6 2).closerSet (.inr 1) (.inl 0)).ncard = 4 := by
  rw [ncard_closerSet_gp_eq_card_gpCloserFinset (by decide) (by decide) (by decide)]
  decide

/-- The Dürer graph `GP(6, 2)` is not distance-balanced. -/
theorem not_isDistanceBalanced_generalizedPetersenGraph_six_two :
    ¬ (generalizedPetersenGraph 6 2).IsDistanceBalanced := by
  rw [isDistanceBalanced_generalizedPetersenGraph_iff (by decide),
    areDistanceBalanced_iff_ncard_eq,
    ncard_closerSet_gp_six_two_inl_zero_inr_zero,
    ncard_closerSet_gp_six_two_inr_zero_inl_zero]
  decide

/-- The Dürer graph `GP(6, 2)` is not $2$-distance-balanced. -/
theorem not_isLDistanceBalanced_two_generalizedPetersenGraph_six_two :
    ¬ (generalizedPetersenGraph 6 2).IsLDistanceBalanced 2 := by
  rw [isLDistanceBalanced_two_generalizedPetersenGraph_iff (by decide) (by decide)]
  rintro ⟨h1, _⟩
  rw [areDistanceBalanced_iff_ncard_eq,
    ncard_closerSet_gp_six_two_inl_zero_inr_one,
    ncard_closerSet_gp_six_two_inr_one_inl_zero] at h1
  omega

end SmallWitnesses

end SimpleGraph
