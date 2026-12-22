/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Analysis.Subadditive

import PaperLib.Topology.Dimension.ZeroDimensional
import Mathlib.Topology.UrysohnsLemma

/-!
# Orbit Capacity and the Small Boundary Property

This module develops orbit capacity, small sets, the small boundary property (SBP) for
discrete-time topological dynamical systems, and the Lindenstrauss–Weiss small-boundary partition of
unity, all proved unconditionally under standard Lean axioms:

1. **Orbit capacity**: finite-time visitation sums `Dynamics.orbitCapSum`, uniform finite-time
   suprema `Dynamics.orbitCapSeq`, subadditivity `Dynamics.subadditive_orbitCapSeq`, asymptotic
   orbit capacity `Dynamics.orbitCap` defined via `Filter.limUnder` and identified with
   `⨅ n : ℕ+, orbitCapSeq T E n / n` via Fekete's lemma (`Subadditive.tendsto_lim`), basic bounds
   and finite subadditivity, and the uniform finite-time threshold equivalence
   `Dynamics.orbitCap_lt_iff_exists_forall_ge`.
2. **Small sets and the small boundary property**: `Dynamics.IsSmallSet`, closure under subsets,
   finite unions, and interior/closure frontiers, `Dynamics.HasSmallBoundaryProperty`, equivalence
   to open neighborhood bases (`Dynamics.hasSmallBoundaryProperty_iff_isOpen`), zero-dimensionality
   implying SBP (`Dynamics.HasSmallBoundaryProperty.of_zeroDimensional`), and examples on `Bool`
   (`Dynamics.hasSmallBoundaryProperty_id_bool`) and `[0, 1]`
   (`Dynamics.not_hasSmallBoundaryProperty_id_unitInterval`).
3. **Lindenstrauss–Weiss small-boundary partition of unity**: upper-semicontinuous open
   neighborhood shrinking for closed sets (`Dynamics.exists_isOpen_orbitCap_lt_of_isClosed`) and the
   existence of subordinate partitions of unity whose overlap-interior locus has arbitrarily small
   orbit capacity (`Dynamics.HasSmallBoundaryProperty.exists_partitionOfUnity` and
   `Dynamics.HasSmallBoundaryProperty.exists_partitionOfUnity_iterate_bound`).

## Main definitions

* `Dynamics.orbitCapSum`: finite-time orbit visitation count
  $\sum_{i=0}^{n-1} \mathbf{1}_E(T^i x)$.
* `Dynamics.orbitCapSeq`: uniform finite-time visitation supremum
  $\sup_{x \in X} S_n(T, E, x)$.
* `Dynamics.orbitCap`: asymptotic orbit capacity
  $\mathrm{ocap}_T(E) = \lim_{n \to \infty} \sigma_n(T, E) / n$.
* `Dynamics.IsSmallSet`: predicate `orbitCap T E = 0` characterizing small subsets.
* `Dynamics.HasSmallBoundaryProperty`: the small boundary property (SBP) for a self-map
  $T : X \to X$ on a topological space $X$.

## Main results

* `Dynamics.orbitCapSum_eq_sum_indicator`, `Dynamics.orbitCapSum_eq_sum_ite`,
  `Dynamics.orbitCapSum_zero`, `Dynamics.orbitCapSum_add`, `Dynamics.orbitCapSum_succ`,
  `Dynamics.orbitCapSum_nonneg`, `Dynamics.orbitCapSum_le`, `Dynamics.orbitCapSum_empty`,
  `Dynamics.orbitCapSum_univ`, `Dynamics.orbitCapSum_mono`, `Dynamics.orbitCapSum_union_le`:
  algebraic, monotonicity, and subadditivity laws for finite-time visitation sums.
* `Dynamics.subadditive_orbitCapSeq`, `Dynamics.tendsto_orbitCapSeq_div`,
  `Dynamics.orbitCap_eq_iInf`, `Dynamics.orbitCap_le_div`, `Dynamics.orbitCap_nonneg`,
  `Dynamics.orbitCap_le_one`, `Dynamics.orbitCap_empty`, `Dynamics.orbitCap_univ`,
  `Dynamics.orbitCap_mono`, `Dynamics.orbitCap_union_le`, `Dynamics.orbitCap_biUnion_finset_le`,
  `Dynamics.orbitCap_id_of_nonempty`, `Dynamics.orbitCap_lt_iff_exists_forall_ge`: Fekete limit
  characterization, bounds, subadditivity, and uniform finite-time threshold equivalence for orbit
  capacity.
* `Dynamics.isSmallSet_empty`, `Dynamics.isSmallSet_of_isEmpty`, `Dynamics.IsSmallSet.mono`,
  `Dynamics.IsSmallSet.union`, `Dynamics.IsSmallSet.biUnion_finset`,
  `Dynamics.IsSmallSet.frontier_interior`, `Dynamics.IsSmallSet.frontier_closure`: closure and
  frontier invariance of small sets.
* `Dynamics.hasSmallBoundaryProperty_iff_isOpen`,
  `Dynamics.HasSmallBoundaryProperty.of_zeroDimensionalSpace`,
  `Dynamics.HasSmallBoundaryProperty.of_zeroDimensional`,
  `Dynamics.hasSmallBoundaryProperty_id_bool`,
  `Dynamics.not_hasSmallBoundaryProperty_id_of_connectedSpace`,
  `Dynamics.not_hasSmallBoundaryProperty_id_unitInterval`: open-neighborhood characterization,
  zero-dimensional sufficiency, and discrete/connected examples for SBP.
* `Dynamics.exists_isOpen_orbitCap_lt_of_isClosed`,
  `Dynamics.HasSmallBoundaryProperty.exists_partitionOfUnity`,
  `Dynamics.HasSmallBoundaryProperty.exists_partitionOfUnity_iterate_bound`: upper semicontinuity of
  orbit capacity on closed sets and Lindenstrauss–Weiss small-boundary partitions of unity.

## References

* E. Lindenstrauss and B. Weiss, *Mean topological dimension*, Israel Journal of Mathematics
  **115**(1) (2000), 1–24, `doi:10.1007/bf02810577`.
* R. Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics **6**, Heldermann
  Verlag, Berlin, 1989, Chapters 1, 6, 7, ISBN 3-88538-006-4.
* P. Walters, *An Introduction to Ergodic Theory*, Springer-Verlag, New York, 1982,
  `doi:10.1007/978-1-4612-5775-2`.
* Yunping Wang, *Weighted Mean Topological Dimension*, arXiv:2109.11786 (2021) (source licensed
  under CC BY 4.0).

## Tags

orbit capacity, small boundary property, topological dynamics, partition of unity, mean dimension
-/

public section

namespace Dynamics

open Filter Function Set Topology
open scoped BigOperators

/-! ### Section 1: Orbit Capacity -/

section OrbitCapacity

variable {X : Type*}

/-- Finite-time orbit visitation count $\sum_{i=0}^{n-1} \mathbf{1}_E(T^i x)$ along the first
$n$ iterates of $x$ under $T$. -/
@[expose]
noncomputable def orbitCapSum (T : X → X) (E : Set X) (n : ℕ) (x : X) : ℝ :=
  let := Classical.propDecidable
  ∑ i ∈ Finset.range n, if T^[i] x ∈ E then (1 : ℝ) else 0

/-- Definitional formula for `Dynamics.orbitCapSum`. -/
theorem orbitCapSum_def (T : X → X) (E : Set X) (n : ℕ) (x : X) :
    orbitCapSum T E n x =
      let := Classical.propDecidable
      ∑ i ∈ Finset.range n, if T^[i] x ∈ E then (1 : ℝ) else 0 := rfl

/-- Expression of `Dynamics.orbitCapSum` using `Set.indicator`. -/
theorem orbitCapSum_eq_sum_indicator (T : X → X) (E : Set X) (n : ℕ) (x : X) :
    orbitCapSum T E n x = ∑ i ∈ Finset.range n, E.indicator (fun _ ↦ (1 : ℝ)) (T^[i] x) := by
  classical
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : T^[i] x ∈ E <;> simp [Set.indicator, hi]

/-- Expression of `Dynamics.orbitCapSum` with any decidable membership predicate. -/
theorem orbitCapSum_eq_sum_ite (T : X → X) (E : Set X) [DecidablePred (· ∈ E)]
    (n : ℕ) (x : X) :
    orbitCapSum T E n x = ∑ i ∈ Finset.range n, if T^[i] x ∈ E then (1 : ℝ) else 0 := by
  classical
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : T^[i] x ∈ E <;> simp [hi]

/-- At time $n = 0$, the visitation count `Dynamics.orbitCapSum` vanishes. -/
@[simp, grind =]
theorem orbitCapSum_zero (T : X → X) (E : Set X) (x : X) :
    orbitCapSum T E 0 x = 0 := by
  simp [orbitCapSum_def]

/-- Splitting `Dynamics.orbitCapSum` at $m + n$ along the forward orbit. -/
theorem orbitCapSum_add (T : X → X) (E : Set X) (m n : ℕ) (x : X) :
    orbitCapSum T E (m + n) x = orbitCapSum T E m x + orbitCapSum T E n (T^[m] x) := by
  classical
  simp only [orbitCapSum_def, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.add_comm m j, Function.iterate_add_apply]

/-- Successor recurrence for `Dynamics.orbitCapSum`. -/
theorem orbitCapSum_succ (T : X → X) (E : Set X) (n : ℕ) (x : X) :
    orbitCapSum T E (n + 1) x =
      orbitCapSum T E n x + E.indicator (fun _ ↦ (1 : ℝ)) (T^[n] x) := by
  rw [orbitCapSum_eq_sum_indicator, Finset.sum_range_succ, orbitCapSum_eq_sum_indicator]

/-- Nonnegativity of `Dynamics.orbitCapSum`. -/
theorem orbitCapSum_nonneg (T : X → X) (E : Set X) (n : ℕ) (x : X) :
    0 ≤ orbitCapSum T E n x := by
  classical
  exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num

/-- Upper bound `Dynamics.orbitCapSum T E n x ≤ n`. -/
theorem orbitCapSum_le (T : X → X) (E : Set X) (n : ℕ) (x : X) :
    orbitCapSum T E n x ≤ n := by
  classical
  calc
    orbitCapSum T E n x ≤ ∑ _ ∈ Finset.range n, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
    _ = n := by simp

/-- Visitation sum into the empty set is $0$. -/
@[simp, grind =]
theorem orbitCapSum_empty (T : X → X) (n : ℕ) (x : X) :
    orbitCapSum T ∅ n x = 0 := by
  classical simp [orbitCapSum_def]

/-- Visitation sum into the whole space equals $n$. -/
@[simp, grind =]
theorem orbitCapSum_univ (T : X → X) (n : ℕ) (x : X) :
    orbitCapSum T Set.univ n x = n := by
  classical simp [orbitCapSum_def]

/-- Monotonicity of `Dynamics.orbitCapSum` in the target set. -/
@[gcongr]
theorem orbitCapSum_mono (T : X → X) {A B : Set X} (hAB : A ⊆ B) (n : ℕ) (x : X) :
    orbitCapSum T A n x ≤ orbitCapSum T B n x := by
  classical
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : T^[i] x ∈ A
  · simp [hi, hAB hi]
  · split_ifs <;> norm_num

/-- Finite subadditivity of `Dynamics.orbitCapSum` under set union. -/
theorem orbitCapSum_union_le (T : X → X) (A B : Set X) (n : ℕ) (x : X) :
    orbitCapSum T (A ∪ B) n x ≤ orbitCapSum T A n x + orbitCapSum T B n x := by
  classical
  simp only [orbitCapSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hA : T^[i] x ∈ A <;> by_cases hB : T^[i] x ∈ B <;> simp [hA, hB]

private lemma orbitCapSum_eq_nat_card (T : X → X) (E : Set X) (n : ℕ) (x : X)
    [DecidablePred (· ∈ E)] :
    orbitCapSum T E n x = (((Finset.range n).filter fun i ↦ T^[i] x ∈ E).card : ℝ) := by
  rw [orbitCapSum_eq_sum_ite, Finset.sum_boole]

private lemma finite_range_orbitCapSum (T : X → X) (E : Set X) (n : ℕ) :
    (Set.range fun x : X ↦ orbitCapSum T E n x).Finite := by
  classical
  refine ((Set.finite_Iic n).image (Nat.cast : ℕ → ℝ)).subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨((Finset.range n).filter fun i ↦ T^[i] x ∈ E).card, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
  · exact (orbitCapSum_eq_nat_card T E n x).symm

/-- The uniform finite-time orbit visitation supremum
$\sup_{x \in X} \sum_{i=0}^{n-1} \mathbf{1}_E(T^i x)$ (equal to $0$ when $X$ is empty). -/
@[expose]
noncomputable def orbitCapSeq (T : X → X) (E : Set X) (n : ℕ) : ℝ :=
  sSup (Set.range fun x : X ↦ orbitCapSum T E n x)

/-- Definitional formula for `Dynamics.orbitCapSeq`. -/
theorem orbitCapSeq_def (T : X → X) (E : Set X) (n : ℕ) :
    orbitCapSeq T E n = sSup (Set.range fun x : X ↦ orbitCapSum T E n x) := rfl

private lemma bddAbove_range_orbitCapSum (T : X → X) (E : Set X) (n : ℕ) :
    BddAbove (Set.range fun x : X ↦ orbitCapSum T E n x) :=
  ⟨n, by rintro _ ⟨x, rfl⟩; exact orbitCapSum_le T E n x⟩

/-- On an empty space, `Dynamics.orbitCapSeq T E n = 0`. -/
theorem orbitCapSeq_of_isEmpty [IsEmpty X] (T : X → X) (E : Set X) (n : ℕ) :
    orbitCapSeq T E n = 0 := by
  rw [orbitCapSeq_def, Set.range_eq_empty, Real.sSup_empty]

/-- At time $n = 0$, `Dynamics.orbitCapSeq` vanishes. -/
@[simp, grind =]
theorem orbitCapSeq_zero (T : X → X) (E : Set X) :
    orbitCapSeq T E 0 = 0 := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact orbitCapSeq_of_isEmpty T E 0
  · simp [orbitCapSeq_def]

/-- Nonnegativity of `Dynamics.orbitCapSeq`. -/
theorem orbitCapSeq_nonneg (T : X → X) (E : Set X) (n : ℕ) :
    0 ≤ orbitCapSeq T E n :=
  Real.sSup_nonneg fun _ ⟨x, hx⟩ ↦ hx ▸ orbitCapSum_nonneg T E n x

/-- Upper bound `Dynamics.orbitCapSeq T E n ≤ n`. -/
theorem orbitCapSeq_le (T : X → X) (E : Set X) (n : ℕ) :
    orbitCapSeq T E n ≤ n :=
  Real.sSup_le (fun _ ⟨x, hx⟩ ↦ hx ▸ orbitCapSum_le T E n x) (Nat.cast_nonneg n)

/-- Pointwise domination of `Dynamics.orbitCapSum` by `Dynamics.orbitCapSeq`. -/
theorem orbitCapSum_le_orbitCapSeq (T : X → X) (E : Set X) (n : ℕ) (x : X) :
    orbitCapSum T E n x ≤ orbitCapSeq T E n :=
  le_csSup (bddAbove_range_orbitCapSum T E n) (Set.mem_range_self x)

/-- Attainment of `Dynamics.orbitCapSeq` at some point when $X$ is nonempty. -/
theorem exists_orbitCapSum_eq_orbitCapSeq [Nonempty X] (T : X → X) (E : Set X) (n : ℕ) :
    ∃ x : X, orbitCapSum T E n x = orbitCapSeq T E n := by
  have hmem := (Set.range_nonempty fun x : X ↦ orbitCapSum T E n x).csSup_mem
    (finite_range_orbitCapSum T E n)
  rcases hmem with ⟨x, hx⟩
  exact ⟨x, hx⟩

/-- Uniform visitation supremum into the empty set is $0$. -/
@[simp, grind =]
theorem orbitCapSeq_empty (T : X → X) (n : ℕ) :
    orbitCapSeq T ∅ n = 0 := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact orbitCapSeq_of_isEmpty T ∅ n
  · simp [orbitCapSeq_def]

/-- On a nonempty space, `Dynamics.orbitCapSeq T Set.univ n = n`. -/
@[simp, grind =]
theorem orbitCapSeq_univ [Nonempty X] (T : X → X) (n : ℕ) :
    orbitCapSeq T Set.univ n = n := by
  simp [orbitCapSeq_def]

/-- Monotonicity of `Dynamics.orbitCapSeq` in the target set. -/
@[gcongr]
theorem orbitCapSeq_mono (T : X → X) {A B : Set X} (hAB : A ⊆ B) (n : ℕ) :
    orbitCapSeq T A n ≤ orbitCapSeq T B n :=
  Real.sSup_le
    (fun _ ⟨x, hx⟩ ↦ hx ▸ (orbitCapSum_mono T hAB n x).trans (orbitCapSum_le_orbitCapSeq T B n x))
    (orbitCapSeq_nonneg T B n)

/-- Finite subadditivity of `Dynamics.orbitCapSeq` under set union. -/
theorem orbitCapSeq_union_le (T : X → X) (A B : Set X) (n : ℕ) :
    orbitCapSeq T (A ∪ B) n ≤ orbitCapSeq T A n + orbitCapSeq T B n :=
  Real.sSup_le
    (fun _ ⟨x, hx⟩ ↦ hx ▸ (orbitCapSum_union_le T A B n x).trans
      (add_le_add (orbitCapSum_le_orbitCapSeq T A n x) (orbitCapSum_le_orbitCapSeq T B n x)))
    (add_nonneg (orbitCapSeq_nonneg T A n) (orbitCapSeq_nonneg T B n))

/-- Subadditivity of `Dynamics.orbitCapSeq T E` in the time parameter. -/
theorem subadditive_orbitCapSeq (T : X → X) (E : Set X) : Subadditive (orbitCapSeq T E) := by
  intro m n
  refine Real.sSup_le ?_ (add_nonneg (orbitCapSeq_nonneg T E m) (orbitCapSeq_nonneg T E n))
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [orbitCapSum_add]
  exact add_le_add (orbitCapSum_le_orbitCapSeq T E m x)
    (orbitCapSum_le_orbitCapSeq T E n (T^[m] x))

private lemma bddBelow_range_orbitCapSeq_div (T : X → X) (E : Set X) :
    BddBelow (Set.range fun n : ℕ ↦ orbitCapSeq T E n / n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (orbitCapSeq_nonneg T E n) (Nat.cast_nonneg n)

private lemma bddBelow_range_orbitCapSeq_div_pnat (T : X → X) (E : Set X) :
    BddBelow (Set.range fun n : ℕ+ ↦ orbitCapSeq T E n / n) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (orbitCapSeq_nonneg T E n) (Nat.cast_nonneg n)⟩

/-- The asymptotic orbit capacity
$\mathrm{ocap}_T(E) = \lim_{n \to \infty} \frac{1}{n} \sup_{x \in X} \sum_{i=0}^{n-1}
\mathbf{1}_E(T^i x)$. -/
@[expose]
noncomputable def orbitCap (T : X → X) (E : Set X) : ℝ :=
  Filter.limUnder atTop fun n : ℕ ↦ orbitCapSeq T E n / n

/-- Definitional formula for `Dynamics.orbitCap`. -/
theorem orbitCap_def (T : X → X) (E : Set X) :
    orbitCap T E = Filter.limUnder atTop (fun n : ℕ ↦ orbitCapSeq T E n / n) := rfl

/-- Convergence of the finite-time orbit capacity averages to `Dynamics.orbitCap T E`. -/
theorem tendsto_orbitCapSeq_div (T : X → X) (E : Set X) :
    Tendsto (fun n : ℕ ↦ orbitCapSeq T E n / n) atTop (𝓝 (orbitCap T E)) := by
  have hlim := (subadditive_orbitCapSeq T E).tendsto_lim (bddBelow_range_orbitCapSeq_div T E)
  rwa [orbitCap_def, hlim.limUnder_eq]

/-- Fekete infimum formula `Dynamics.orbitCap T E = ⨅ n : ℕ+, orbitCapSeq T E n / n`. -/
theorem orbitCap_eq_iInf (T : X → X) (E : Set X) :
    orbitCap T E = ⨅ n : ℕ+, orbitCapSeq T E n / n := by
  have hlim := (subadditive_orbitCapSeq T E).tendsto_lim (bddBelow_range_orbitCapSeq_div T E)
  have heq : orbitCap T E = (subadditive_orbitCapSeq T E).lim := by
    rw [orbitCap_def, hlim.limUnder_eq]
  have hbdd := bddBelow_range_orbitCapSeq_div_pnat T E
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun n ↦ ?_
    rw [heq]
    exact (subadditive_orbitCapSeq T E).lim_le_div
      (bddBelow_range_orbitCapSeq_div T E) n.ne_zero
  · refine ge_of_tendsto (tendsto_orbitCapSeq_div T E) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact ciInf_le hbdd ⟨n, hn⟩

/-- Every positive-time average upper-bounds `Dynamics.orbitCap T E`. -/
theorem orbitCap_le_div (T : X → X) (E : Set X) {n : ℕ} (hn : 0 < n) :
    orbitCap T E ≤ orbitCapSeq T E n / n := by
  rw [orbitCap_eq_iInf]
  exact ciInf_le (bddBelow_range_orbitCapSeq_div_pnat T E) ⟨n, hn⟩

/-- Nonnegativity of `Dynamics.orbitCap`. -/
theorem orbitCap_nonneg (T : X → X) (E : Set X) : 0 ≤ orbitCap T E := by
  refine ge_of_tendsto (tendsto_orbitCapSeq_div T E) ?_
  filter_upwards with n
  exact div_nonneg (orbitCapSeq_nonneg T E n) (Nat.cast_nonneg n)

/-- Upper bound `Dynamics.orbitCap T E ≤ 1`. -/
theorem orbitCap_le_one (T : X → X) (E : Set X) : orbitCap T E ≤ 1 := by
  calc
    orbitCap T E ≤ orbitCapSeq T E 1 / (1 : ℕ) := orbitCap_le_div T E Nat.one_pos
    _ ≤ (1 : ℕ) / (1 : ℕ) := by gcongr; exact orbitCapSeq_le T E 1
    _ = 1 := by norm_num

/-- On an empty space, `Dynamics.orbitCap T E = 0`. -/
theorem orbitCap_of_isEmpty [IsEmpty X] (T : X → X) (E : Set X) : orbitCap T E = 0 := by
  have ht : Tendsto (fun n : ℕ ↦ orbitCapSeq T E n / n) atTop (𝓝 0) := by
    simp [orbitCapSeq_of_isEmpty]
  exact tendsto_nhds_unique (tendsto_orbitCapSeq_div T E) ht

/-- The orbit capacity of the empty set is $0$. -/
@[simp, grind =]
theorem orbitCap_empty (T : X → X) : orbitCap T ∅ = 0 := by
  have ht : Tendsto (fun n : ℕ ↦ orbitCapSeq T ∅ n / n) atTop (𝓝 0) := by
    simp
  exact tendsto_nhds_unique (tendsto_orbitCapSeq_div T ∅) ht

/-- On a nonempty space, the orbit capacity of `Set.univ` is $1$. -/
@[simp, grind =]
theorem orbitCap_univ [Nonempty X] (T : X → X) : orbitCap T Set.univ = 1 := by
  have ht : Tendsto (fun n : ℕ ↦ orbitCapSeq T Set.univ n / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hn']
  exact tendsto_nhds_unique (tendsto_orbitCapSeq_div T Set.univ) ht

/-- Monotonicity of `Dynamics.orbitCap` under set inclusion. -/
@[gcongr]
theorem orbitCap_mono (T : X → X) {A B : Set X} (hAB : A ⊆ B) :
    orbitCap T A ≤ orbitCap T B := by
  refine le_of_tendsto_of_tendsto (tendsto_orbitCapSeq_div T A)
    (tendsto_orbitCapSeq_div T B) ?_
  filter_upwards with n
  exact div_le_div_of_nonneg_right (orbitCapSeq_mono T hAB n) (Nat.cast_nonneg n)

/-- Binary finite subadditivity of `Dynamics.orbitCap` under set union. -/
theorem orbitCap_union_le (T : X → X) (A B : Set X) :
    orbitCap T (A ∪ B) ≤ orbitCap T A + orbitCap T B := by
  refine le_of_tendsto_of_tendsto (tendsto_orbitCapSeq_div T (A ∪ B))
    ((tendsto_orbitCapSeq_div T A).add (tendsto_orbitCapSeq_div T B)) ?_
  filter_upwards with n
  rw [← add_div]
  exact div_le_div_of_nonneg_right (orbitCapSeq_union_le T A B n) (Nat.cast_nonneg n)

/-- Finite subadditivity of `Dynamics.orbitCap` over `Finset` unions. -/
theorem orbitCap_biUnion_finset_le {ι : Type*} (T : X → X) (s : Finset ι) (A : ι → Set X) :
    orbitCap T (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, orbitCap T (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert his]
    exact (orbitCap_union_le T (A i) (⋃ j ∈ s, A j)).trans (add_le_add le_rfl ih)

/-- Any nonempty subset has orbit capacity $1$ under the identity map. -/
theorem orbitCap_id_of_nonempty {E : Set X} (hE : E.Nonempty) :
    orbitCap (id : X → X) E = 1 := by
  obtain ⟨x, hx⟩ := hE
  refine le_antisymm (orbitCap_le_one id E) ?_
  have hseq (n : ℕ) : (n : ℝ) ≤ orbitCapSeq id E n := by
    have hsum : orbitCapSum id E n x = n := by
      classical simp [orbitCapSum_def, hx]
    exact hsum ▸ orbitCapSum_le_orbitCapSeq id E n x
  refine ge_of_tendsto (tendsto_orbitCapSeq_div id E) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [le_div_iff₀ hnpos, one_mul]
  exact hseq n

/-- Strict threshold characterization of `Dynamics.orbitCap`: for `0 < ε`, `orbitCap T E < ε`
if and only if every sufficiently long finite orbit average of $\mathbf{1}_E$ is strictly below
$\varepsilon$ uniformly over $X$. -/
theorem orbitCap_lt_iff_exists_forall_ge (T : X → X) (E : Set X) {ε : ℝ} (hε : 0 < ε) :
    orbitCap T E < ε ↔
      ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ n ≥ N₀, ∀ x : X, orbitCapSum T E n x / n < ε := by
  constructor
  · intro hlt
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_orbitCapSeq_div T E).eventually
      (Iio_mem_nhds hlt))
    refine ⟨max N₁ 1, lt_of_lt_of_le Nat.one_pos (le_max_right _ _), fun n hn x ↦ ?_⟩
    have hle : orbitCapSum T E n x / n ≤ orbitCapSeq T E n / n :=
      div_le_div_of_nonneg_right (orbitCapSum_le_orbitCapSeq T E n x) (Nat.cast_nonneg n)
    exact hle.trans_lt (hN₁ n ((le_max_left _ _).trans hn))
  · rintro ⟨N₀, hN₀, hbound⟩
    rcases isEmpty_or_nonempty X with _ | _
    · rwa [orbitCap_of_isEmpty]
    · obtain ⟨x₀, hx₀⟩ := exists_orbitCapSum_eq_orbitCapSeq T E N₀
      calc
        orbitCap T E ≤ orbitCapSeq T E N₀ / N₀ := orbitCap_le_div T E hN₀
        _ = orbitCapSum T E N₀ x₀ / N₀ := by rw [hx₀]
        _ < ε := hbound N₀ le_rfl x₀

end OrbitCapacity

/-! ### Section 2: Small Sets and the Small Boundary Property -/

section SmallBoundaryProperty

variable {X : Type*}

/-- A subset $E \subseteq X$ is *small* for $T : X \to X$ if its orbit capacity vanishes:
$\mathrm{ocap}_T(E) = 0$. -/
@[expose]
def IsSmallSet (T : X → X) (E : Set X) : Prop :=
  orbitCap T E = 0

/-- Definitional formula for `Dynamics.IsSmallSet`. -/
theorem isSmallSet_def (T : X → X) (E : Set X) :
    IsSmallSet T E = (orbitCap T E = 0) := rfl

/-- Equivalence characterization of `Dynamics.IsSmallSet`. -/
@[simp, grind =]
theorem isSmallSet_iff {T : X → X} {E : Set X} :
    IsSmallSet T E ↔ orbitCap T E = 0 := Iff.rfl

/-- The empty set is small for every map $T$. -/
theorem isSmallSet_empty (T : X → X) : IsSmallSet T ∅ :=
  orbitCap_empty T

/-- Every subset of an empty space is small. -/
theorem isSmallSet_of_isEmpty [IsEmpty X] (T : X → X) (E : Set X) : IsSmallSet T E :=
  orbitCap_of_isEmpty T E

/-- Subsets of small sets are small. -/
theorem IsSmallSet.mono {T : X → X} {A B : Set X} (hAB : A ⊆ B) (hB : IsSmallSet T B) :
    IsSmallSet T A :=
  le_antisymm ((orbitCap_mono T hAB).trans_eq hB) (orbitCap_nonneg T A)

/-- Finite binary unions of small sets are small. -/
theorem IsSmallSet.union {T : X → X} {A B : Set X} (hA : IsSmallSet T A) (hB : IsSmallSet T B) :
    IsSmallSet T (A ∪ B) :=
  le_antisymm
    ((orbitCap_union_le T A B).trans (by rw [isSmallSet_iff.mp hA, isSmallSet_iff.mp hB]; norm_num))
    (orbitCap_nonneg T (A ∪ B))

/-- Finite `Finset`-indexed unions of small sets are small. -/
theorem IsSmallSet.biUnion_finset {ι : Type*} {T : X → X} (s : Finset ι) {A : ι → Set X}
    (hA : ∀ i ∈ s, IsSmallSet T (A i)) : IsSmallSet T (⋃ i ∈ s, A i) := by
  refine le_antisymm ((orbitCap_biUnion_finset_le T s A).trans_eq ?_)
    (orbitCap_nonneg T (⋃ i ∈ s, A i))
  calc
    ∑ i ∈ s, orbitCap T (A i) = ∑ _ ∈ s, (0 : ℝ) :=
      Finset.sum_congr rfl fun i hi ↦ isSmallSet_iff.mp (hA i hi)
    _ = 0 := by simp

section TopologicalSBP

variable [TopologicalSpace X]

/-- If $V$ has a small frontier, then $\mathrm{int}(V)$ also has a small frontier. -/
theorem IsSmallSet.frontier_interior {T : X → X} {V : Set X}
    (hV : IsSmallSet T (frontier V)) : IsSmallSet T (frontier (interior V)) :=
  hV.mono frontier_interior_subset

/-- If $V$ has a small frontier, then $\overline{V}$ also has a small frontier. -/
theorem IsSmallSet.frontier_closure {T : X → X} {V : Set X}
    (hV : IsSmallSet T (frontier V)) : IsSmallSet T (frontier (closure V)) :=
  hV.mono frontier_closure_subset

/-- A map $T : X \to X$ on a topological space has the *small boundary property* (SBP) if every
point $x \in X$ and open neighborhood $U \ni x$ admit a neighborhood $V \in \mathcal{N}(x)$ with
$V \subseteq U$ and `IsSmallSet T (frontier V)`. -/
@[expose]
def HasSmallBoundaryProperty (T : X → X) : Prop :=
  ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsSmallSet T (frontier V)

/-- Definitional formula for `Dynamics.HasSmallBoundaryProperty`. -/
theorem hasSmallBoundaryProperty_def (T : X → X) :
    HasSmallBoundaryProperty T =
      (∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
        ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsSmallSet T (frontier V)) := rfl

/-- Equivalence characterization of `Dynamics.HasSmallBoundaryProperty`. -/
theorem hasSmallBoundaryProperty_iff {T : X → X} :
    HasSmallBoundaryProperty T ↔
      ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
        ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsSmallSet T (frontier V) := Iff.rfl

/-- Characterization of the small boundary property via open neighborhoods with small frontier. -/
theorem hasSmallBoundaryProperty_iff_isOpen {T : X → X} :
    HasSmallBoundaryProperty T ↔
      ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
        ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsSmallSet T (frontier V) := by
  refine ⟨fun h x U hUo hxU ↦ ?_, fun h x U hUo hxU ↦ ?_⟩
  · obtain ⟨V, hVnhds, hVU, hVf⟩ := h x U hUo hxU
    exact ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.mpr hVnhds,
      interior_subset.trans hVU, hVf.frontier_interior⟩
  · obtain ⟨V, hVo, hxV, hVU, hVf⟩ := h x U hUo hxU
    exact ⟨V, hVo.mem_nhds hxV, hVU, hVf⟩

/-- Every zero-dimensional topological space satisfies the small boundary property for every
self-map $T : X \to X$, since every point has a neighborhood basis of clopen sets (whose
frontiers are empty). -/
theorem HasSmallBoundaryProperty.of_zeroDimensionalSpace [ZeroDimensionalSpace X] (T : X → X) :
    HasSmallBoundaryProperty T := by
  intro x U hUo hxU
  obtain ⟨V, hVc, hxV, hVU⟩ := exists_isClopen_mem_of_isOpen hUo hxU
  refine ⟨V, hVc.isOpen.mem_nhds hxV, hVU, ?_⟩
  rw [hVc.frontier_eq]
  exact isSmallSet_empty T

/-- Every $T_1$ topological space of Lebesgue covering dimension at most $0$ (in particular, every
zero-dimensional compact Hausdorff space) satisfies the small boundary property for every self-map
$T : X \to X$. -/
theorem HasSmallBoundaryProperty.of_zeroDimensional [T1Space X] {T : X → X}
    (hdim : HasCoveringDimLE X 0) : HasSmallBoundaryProperty T :=
  have := zeroDimensionalSpace_of_hasCoveringDimLE_zero hdim
  HasSmallBoundaryProperty.of_zeroDimensionalSpace T

/-- The identity map on `Bool` has the small boundary property. -/
theorem hasSmallBoundaryProperty_id_bool :
    HasSmallBoundaryProperty (id : Bool → Bool) :=
  HasSmallBoundaryProperty.of_zeroDimensional hasCoveringDimLE_bool_zero

/-- On any nontrivial connected $T_1$ space, the identity map does not have the small boundary
property. -/
theorem not_hasSmallBoundaryProperty_id_of_connectedSpace [ConnectedSpace X] [T1Space X]
    [Nontrivial X] : ¬ HasSmallBoundaryProperty (id : X → X) := by
  intro hSBP
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨V, hVnhds, hVU, hVsmall⟩ :=
    hSBP x ({y}ᶜ) isClosed_singleton.isOpen_compl hxy
  have hxV : x ∈ V := mem_of_mem_nhds hVnhds
  have hyV : y ∉ V := fun hy ↦ hVU hy rfl
  have hfr_ne : (frontier V).Nonempty := by
    by_contra hfr_empty
    rw [Set.not_nonempty_iff_eq_empty] at hfr_empty
    have hcl_sub : closure V ⊆ interior V := sdiff_eq_empty.mp hfr_empty
    have hV_clopen : IsClopen V :=
      ⟨closure_subset_iff_isClosed.mp (hcl_sub.trans interior_subset),
        interior_eq_iff_isOpen.mp (subset_antisymm interior_subset
          (subset_closure.trans hcl_sub))⟩
    rcases isClopen_iff.mp hV_clopen with rfl | rfl
    · exact hxV
    · exact hyV (Set.mem_univ y)
  have h1 : orbitCap (id : X → X) (frontier V) = 1 := orbitCap_id_of_nonempty hfr_ne
  rw [isSmallSet_iff, h1] at hVsmall
  norm_num at hVsmall

/-- The identity map on the unit interval $[0, 1]$ does not have the small boundary property. -/
theorem not_hasSmallBoundaryProperty_id_unitInterval :
    ¬ HasSmallBoundaryProperty (id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) := by
  have hconn : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace ⟨Set.nonempty_Icc.mpr zero_le_one, isPreconnected_Icc⟩
  have hnt : Nontrivial (Set.Icc (0 : ℝ) 1) :=
    ⟨⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, by simp⟩⟩
  exact not_hasSmallBoundaryProperty_id_of_connectedSpace

end TopologicalSBP

end SmallBoundaryProperty

/-! ### Section 3: Lindenstrauss--Weiss Small-Boundary Partition of Unity -/

section PartitionOfUnity

private lemma exists_isOpen_avoiding_finset_of_isClosed {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {T : X → X} (hT : Continuous T) {F : Set X} (hF : IsClosed F)
    {J : Finset ℕ} (hex : ∀ x : X, ∃ i ∈ J, T^[i] x ∉ F) :
    ∃ O : Set X, IsOpen O ∧ F ⊆ O ∧ ∀ y : X, ∃ i ∈ J, T^[i] y ∉ O := by
  choose idx hidx_mem hidx_nF using hex
  have hsep (x : X) : ∃ G O : Set X,
      IsOpen G ∧ IsOpen O ∧ T^[idx x] x ∈ G ∧ F ⊆ O ∧ Disjoint G O := by
    obtain ⟨G, O, hGo, hOo, hxG, hFO, hdisj⟩ :=
      normal_separation isClosed_singleton hF (Set.disjoint_singleton_left.mpr (hidx_nF x))
    exact ⟨G, O, hGo, hOo, hxG rfl, hFO, hdisj⟩
  choose G O hGo hOo hxG hFO hdisj using hsep
  have hcov : Set.univ ⊆ ⋃ x : X, (T^[idx x]) ⁻¹' G x := fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxG x⟩
  obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ (T^[idx x]) ⁻¹' G x) (fun x ↦ (hGo x).preimage (hT.iterate (idx x))) hcov
  refine ⟨⋂ x ∈ S, O x, isOpen_biInter_finset fun x _ ↦ hOo x,
    Set.subset_iInter₂ fun x _ ↦ hFO x, fun y ↦ ?_⟩
  obtain ⟨x, hxS, hyG⟩ := Set.mem_iUnion₂.mp (hScov (Set.mem_univ y))
  exact ⟨idx x, hidx_mem x, fun hyO ↦
    Set.disjoint_left.mp (hdisj x) hyG (Set.mem_iInter₂.mp hyO x hxS)⟩

/-- **Upper semicontinuity of orbit capacity on closed sets**: if $F \subseteq X$ is a closed subset
of a compact Hausdorff space, $T : X \to X$ is continuous, and $\mathrm{ocap}_T(F) < \delta$,
then there exists an open neighborhood $O \supseteq F$ with $\mathrm{ocap}_T(O) < \delta$. -/
theorem exists_isOpen_orbitCap_lt_of_isClosed {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {T : X → X} (hT : Continuous T) {F : Set X} (hF : IsClosed F)
    {δ : ℝ} (hδ : orbitCap T F < δ) :
    ∃ O : Set X, IsOpen O ∧ F ⊆ O ∧ orbitCap T O < δ := by
  classical
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · refine ⟨Set.univ, isOpen_univ, Set.subset_univ F, ?_⟩
    simpa [orbitCap_of_isEmpty] using hδ
  · -- Step 1: Fix `N ≥ 1` with `orbitCapSeq T F N / N < δ` and exact integer cap `M`.
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_orbitCapSeq_div T F).eventually
      (Iio_mem_nhds hδ))
    let N : ℕ := max N₀ 1
    have hN_pos : 0 < N := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
    have hN_lt : orbitCapSeq T F N / N < δ := hN₀ N (le_max_left _ _)
    obtain ⟨x₀, hx₀⟩ := exists_orbitCapSum_eq_orbitCapSeq T F N
    have hcard_eq (x : X) :
        (((Finset.range N).filter fun i ↦ T^[i] x ∈ F).card : ℝ) = orbitCapSum T F N x := by
      rw [orbitCapSum_eq_nat_card]
    let M : ℕ := ((Finset.range N).filter fun i ↦ T^[i] x₀ ∈ F).card
    have hM_eq : (M : ℝ) = orbitCapSeq T F N := by
      rw [← hx₀, ← hcard_eq x₀]
    have hM_bound (x : X) : ((Finset.range N).filter fun i ↦ T^[i] x ∈ F).card ≤ M := by
      have hle : (((Finset.range N).filter fun i ↦ T^[i] x ∈ F).card : ℝ) ≤ (M : ℝ) := by
        rw [hM_eq, hcard_eq x]
        exact orbitCapSum_le_orbitCapSeq T F N x
      exact_mod_cast hle
    -- Step 2: For each `(M + 1)`-subset `J ⊆ Finset.range N`, build an avoiding open `O_J ⊇ F`.
    let P : Finset (Finset ℕ) := (Finset.range N).powersetCard (M + 1)
    have hJ (J : P) :
        ∃ O_J : Set X, IsOpen O_J ∧ F ⊆ O_J ∧ ∀ y : X, ∃ i ∈ J.val, T^[i] y ∉ O_J := by
      obtain ⟨hJ_sub, hJ_card⟩ := Finset.mem_powersetCard.mp J.property
      refine exists_isOpen_avoiding_finset_of_isClosed hT hF fun x ↦ ?_
      by_contra hnot
      push Not at hnot
      have hJ_filt : J.val ⊆ (Finset.range N).filter fun i ↦ T^[i] x ∈ F :=
        fun i hi ↦ Finset.mem_filter.mpr ⟨hJ_sub hi, hnot i hi⟩
      have hcard := (Finset.card_le_card hJ_filt).trans (hM_bound x)
      omega
    choose O_J hO_J_open hF_O_J hO_J_avoid using hJ
    -- Step 3: Intersect the finitely many `O_J` and bound `orbitCapSum` on `⋂ J, O_J` by `M`.
    refine ⟨⋂ J : P, O_J J, isOpen_iInter_of_finite hO_J_open, Set.subset_iInter hF_O_J, ?_⟩
    have hO_sum_le (y : X) : orbitCapSum T (⋂ J : P, O_J J) N y ≤ (M : ℝ) := by
      rw [orbitCapSum_eq_nat_card]
      norm_cast
      by_contra hgt
      push Not at hgt
      obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
      have hJP : J ∈ P := Finset.mem_powersetCard.mpr ⟨hJ_sub.trans (Finset.filter_subset _ _),
        hJ_card⟩
      obtain ⟨i, hiJ, hi_nO⟩ := hO_J_avoid ⟨J, hJP⟩ y
      exact hi_nO (Set.mem_iInter.mp (Finset.mem_filter.mp (hJ_sub hiJ)).2 ⟨J, hJP⟩)
    have hO_seq_le : orbitCapSeq T (⋂ J : P, O_J J) N ≤ (M : ℝ) :=
      Real.sSup_le (fun _ ⟨y, hy⟩ ↦ hy ▸ hO_sum_le y) (Nat.cast_nonneg M)
    calc
      orbitCap T (⋂ J : P, O_J J)
        ≤ orbitCapSeq T (⋂ J : P, O_J J) N / N := orbitCap_le_div T _ hN_pos
      _ ≤ (M : ℝ) / N := div_le_div_of_nonneg_right hO_seq_le (Nat.cast_nonneg N)
      _ = orbitCapSeq T F N / N := by rw [hM_eq]
      _ < δ := hN_lt

private lemma exists_smallBoundary_finset_cover {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {T : X → X} (hSBP : HasSmallBoundaryProperty T)
    {m : ℕ} {U : Fin m → Set X} (hU_open : ∀ i, IsOpen (U i)) (hU_cov : (⋃ i, U i) = Set.univ) :
    ∃ W : Fin m → Set X,
      (∀ i, IsOpen (W i)) ∧
      (∀ i, closure (W i) ⊆ U i) ∧
      (⋃ i, W i) = Set.univ ∧
      (∀ i, IsSmallSet T (frontier (W i))) := by
  classical
  have hex_nbhd (x : X) :
      ∃ (i : Fin m) (V : Set X),
        IsOpen V ∧ x ∈ V ∧ closure V ⊆ U i ∧ IsSmallSet T (frontier V) := by
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hU_cov ▸ Set.mem_univ x)
    obtain ⟨G, hGo, hxG, hGcl⟩ := normal_exists_closure_subset isClosed_singleton
      (hU_open i) (Set.singleton_subset_iff.mpr hxi)
    obtain ⟨V, hVo, hxV, hVG, hVf⟩ :=
      hasSmallBoundaryProperty_iff_isOpen.mp hSBP x G hGo (hxG rfl)
    exact ⟨i, V, hVo, hxV, (closure_mono hVG).trans hGcl, hVf⟩
  choose idx V hVo hxV hVcl hVf using hex_nbhd
  obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxV x⟩)
  let W : Fin m → Set X := fun i ↦ ⋃ x ∈ S.filter (fun x ↦ idx x = i), V x
  refine ⟨W, fun i ↦ isOpen_biUnion fun x _ ↦ hVo x, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · rw [Finset.closure_biUnion]
    refine Set.iUnion₂_subset fun x hx ↦ ?_
    have hidx : idx x = i := (Finset.mem_filter.mp hx).2
    simpa [hidx] using hVcl x
  · refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨x, hxS, hyV⟩ := Set.mem_iUnion₂.mp (hScov (Set.mem_univ y))
    exact Set.mem_iUnion.mpr ⟨idx x, Set.mem_iUnion₂.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hxS, rfl⟩, hyV⟩⟩
  · exact (IsSmallSet.biUnion_finset (S.filter (fun x ↦ idx x = i)) fun x _ ↦ hVf x).mono
      (Finset.frontier_biUnion_subset _ _)

private lemma orderedPartitionOfUnity_transition_subset {X : Type*} [TopologicalSpace X]
    {m : ℕ} {W O N : Fin m → Set X} {f : Fin m → C(X, ℝ)}
    (hf_tsupp : ∀ i, tsupport (f i) ⊆ N i) (hf_one : ∀ i, Set.EqOn (f i) 1 (closure (W i)))
    (hNW : ∀ i, N i ⊆ W i ∪ O i) :
    (⋃ i : Fin m, (fun x ↦ f i x * ∏ j ∈ Finset.univ with j < i, (1 - f j x)) ⁻¹'
      Set.Ioo (0 : ℝ) 1) ⊆ ⋃ k : Fin m, O k := by
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  have hnot_zo : ¬ ∀ k : Fin m, f k x = 0 ∨ f k x = 1 := by
    intro hzo
    have hval : f i x * ∏ j ∈ Finset.univ with j < i, (1 - f j x) = 0 ∨
        f i x * ∏ j ∈ Finset.univ with j < i, (1 - f j x) = 1 := by
      by_cases hi0 : f i x = 0
      · left; simp [hi0]
      · have hi1 : f i x = 1 := (hzo i).resolve_left hi0
        by_cases hex1 : ∃ j ∈ Finset.univ.filter (· < i), f j x = 1
        · obtain ⟨j, hj, hj1⟩ := hex1
          left
          rw [Finset.prod_eq_zero hj (by simp [hj1]), mul_zero]
        · right
          rw [hi1, one_mul]
          refine Finset.prod_eq_one fun j hj ↦ ?_
          have hj0 : f j x = 0 := (hzo j).resolve_right fun hj1 ↦ hex1 ⟨j, hj, hj1⟩
          simp [hj0]
    rcases hval with h0 | h1
    · exact hi.1.ne' h0
    · exact hi.2.ne h1
  push Not at hnot_zo
  obtain ⟨k, hk0, hk1⟩ := hnot_zo
  have hxN : x ∈ N k := hf_tsupp k (subset_tsupport (f k) hk0)
  have hxnW : x ∉ W k := fun hxW ↦ hk1 (hf_one k (subset_closure hxW))
  exact Set.mem_iUnion.mpr ⟨k, (hNW k hxN).resolve_left hxnW⟩

/-- **Lindenstrauss--Weiss small-boundary partition of unity**: if $T : X \to X$ is a continuous
self-map of a compact Hausdorff space with the small boundary property, then every finite open
cover $\{U_i\}_{i < m}$ of $X$ admits a subordinate continuous partition of unity
$\{\varphi_i\}_{i < m}$ such that the open transition locus
$\bigcup_{i < m} \varphi_i^{-1}((0, 1))$ has orbit capacity strictly less than $\varepsilon$. -/
theorem HasSmallBoundaryProperty.exists_partitionOfUnity {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {T : X → X} (hT : Continuous T)
    (hSBP : HasSmallBoundaryProperty T) {m : ℕ} {U : Fin m → Set X}
    (hU_open : ∀ i, IsOpen (U i)) (hU_cov : (⋃ i, U i) = Set.univ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Fin m → X → ℝ,
      (∀ i, Continuous (φ i)) ∧
      (∀ i x, φ i x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, ∑ i, φ i x = 1) ∧
      (∀ i, tsupport (φ i) ⊆ U i) ∧
      orbitCap T (⋃ i, (φ i) ⁻¹' Set.Ioo (0 : ℝ) 1) < ε := by
  classical
  rcases isEmpty_or_nonempty X with _ | _
  · refine ⟨fun _ _ ↦ 0, fun _ ↦ continuous_const, fun _ x ↦ isEmptyElim x,
      fun x ↦ isEmptyElim x, fun _ x ↦ isEmptyElim x, ?_⟩
    rwa [orbitCap_of_isEmpty]
  · -- Step 1: Build an open cover `{W_i}` with `closure (W i) ⊆ U i` and small boundaries.
    obtain ⟨W, hW_open, hW_cl, hW_cov, hW_small⟩ :=
      exists_smallBoundary_finset_cover hSBP hU_open hU_cov
    -- Step 2: Thicken `frontier (W i)` to open sets `O i` of orbit capacity `< ε / (m + 1)`.
    let δ : ℝ := ε / (m + 1 : ℝ)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hex_O (i : Fin m) : ∃ O : Set X, IsOpen O ∧ frontier (W i) ⊆ O ∧ orbitCap T O < δ :=
      exists_isOpen_orbitCap_lt_of_isClosed hT isClosed_frontier (by rw [hW_small i]; exact hδ)
    choose O hO_open hO_fr hO_cap using hex_O
    -- Step 3: Apply Urysohn's lemma on `closure (W i) ⊆ (W i ∪ O i) ∩ U i` and form `φ_i`.
    let N : Fin m → Set X := fun i ↦ (W i ∪ O i) ∩ U i
    have hW_cl_N (i : Fin m) : closure (W i) ⊆ N i := fun x hx ↦ by
      refine ⟨?_, hW_cl i hx⟩
      by_cases hxW : x ∈ W i
      · exact Or.inl hxW
      · refine Or.inr (hO_fr i ⟨hx, ?_⟩)
        rwa [(hW_open i).interior_eq]
    have hex_f (i : Fin m) :
        ∃ f : C(X, ℝ), tsupport f ⊆ N i ∧ Set.EqOn f 1 (closure (W i)) ∧
          ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 :=
      exists_tsupport_one_of_isOpen_isClosed (((hW_open i).union (hO_open i)).inter (hU_open i))
        isClosed_closure.isCompact isClosed_closure (hW_cl_N i)
    choose f hf_tsupp hf_one hf_icc using hex_f
    let φ : Fin m → X → ℝ := fun i x ↦ f i x * ∏ j ∈ Finset.univ with j < i, (1 - f j x)
    refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact (f i).continuous.mul (continuous_finsetProd _ fun j _ ↦
        continuous_const.sub (f j).continuous)
    · intro i x
      have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.univ with j < i, (1 - f j x) :=
        Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hf_icc j x).2
      have hprod_le_one : (∏ j ∈ Finset.univ with j < i, (1 - f j x)) ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (hf_icc j x).2)
          fun j _ ↦ sub_le_self 1 (hf_icc j x).1
      exact ⟨mul_nonneg (hf_icc i x).1 hprod_nonneg,
        (mul_le_of_le_one_right (hf_icc i x).1 hprod_le_one).trans (hf_icc i x).2⟩
    · intro x
      have hsum : ∑ i : Fin m, φ i x = 1 - ∏ i : Fin m, (1 - f i x) := by
        rw [Finset.prod_one_sub_ordered Finset.univ (fun i ↦ f i x), sub_sub_cancel]
      obtain ⟨i₀, hxi₀⟩ := Set.mem_iUnion.mp (hW_cov ▸ Set.mem_univ x)
      have hfi₀ : f i₀ x = 1 := hf_one i₀ (subset_closure hxi₀)
      have hprod0 : ∏ i : Fin m, (1 - f i x) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hfi₀])
      rw [hsum, hprod0, sub_zero]
    · intro i
      have hsupp : Function.support (φ i) ⊆ Function.support (f i) := fun x hx hf0 ↦ by
        simp only [Function.mem_support, ne_eq, φ, mul_eq_zero] at hx
        exact hx (Or.inl hf0)
      exact (closure_mono hsupp).trans ((hf_tsupp i).trans Set.inter_subset_right)
    · -- Step 4: Bound the transition locus `⋃ i, (φ i) ⁻¹' Ioo 0 1 ⊆ ⋃ k, O k`.
      have hsub := orderedPartitionOfUnity_transition_subset hf_tsupp hf_one
        (fun i _ hxN ↦ hxN.1)
      have hsum_cap :
          orbitCap T (⋃ i, (φ i) ⁻¹' Set.Ioo (0 : ℝ) 1) ≤ ∑ k : Fin m, orbitCap T (O k) := by
        calc
          orbitCap T (⋃ i, (φ i) ⁻¹' Set.Ioo (0 : ℝ) 1)
            ≤ orbitCap T (⋃ k ∈ (Finset.univ : Finset (Fin m)), O k) :=
                orbitCap_mono T (by simpa using hsub)
          _ ≤ ∑ k : Fin m, orbitCap T (O k) := orbitCap_biUnion_finset_le T Finset.univ O
      have hsum_lt : ∑ k : Fin m, orbitCap T (O k) < ε := by
        calc
          ∑ k : Fin m, orbitCap T (O k)
            ≤ ∑ _ : Fin m, δ := Finset.sum_le_sum fun k _ ↦ (hO_cap k).le
          _ = m * (ε / (m + 1 : ℝ)) := by simp [δ]
          _ < ε := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < m + 1)]
              nlinarith
      exact hsum_cap.trans_lt hsum_lt

/-- Uniform finite-time visitation bound for the Lindenstrauss--Weiss small-boundary partition
of unity: combines `Dynamics.HasSmallBoundaryProperty.exists_partitionOfUnity` with
`Dynamics.orbitCap_lt_iff_exists_forall_ge`. -/
theorem HasSmallBoundaryProperty.exists_partitionOfUnity_iterate_bound
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {T : X → X}
    (hT : Continuous T) (hSBP : HasSmallBoundaryProperty T)
    {m : ℕ} {U : Fin m → Set X} (hU_open : ∀ i, IsOpen (U i))
    (hU_cov : (⋃ i, U i) = Set.univ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : Fin m → X → ℝ) (N₀ : ℕ), 0 < N₀ ∧
      (∀ i, Continuous (φ i)) ∧
      (∀ i x, φ i x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, ∑ i, φ i x = 1) ∧
      (∀ i, tsupport (φ i) ⊆ U i) ∧
      ∀ n ≥ N₀, ∀ x : X,
        orbitCapSum T (⋃ i, (φ i) ⁻¹' Set.Ioo (0 : ℝ) 1) n x / n < ε := by
  obtain ⟨φ, hcont, hicc, hsum, hsupp, hcap⟩ :=
    hSBP.exists_partitionOfUnity hT hU_open hU_cov hε
  obtain ⟨N₀, hN₀, hbound⟩ :=
    (orbitCap_lt_iff_exists_forall_ge T (⋃ i, (φ i) ⁻¹' Set.Ioo (0 : ℝ) 1) hε).mp hcap
  exact ⟨φ, N₀, hN₀, hcont, hicc, hsum, hsupp, hbound⟩

-- Example: the Boolean bit-flip system `(Bool, (!·))` satisfies all hypotheses of
-- `HasSmallBoundaryProperty.exists_partitionOfUnity_iterate_bound`.
example :
    ∃ (φ : Fin 2 → Bool → ℝ) (N₀ : ℕ), 0 < N₀ ∧
      (∀ i, Continuous (φ i)) ∧
      (∀ i x, φ i x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, ∑ i, φ i x = 1) ∧
      (∀ i, tsupport (φ i) ⊆ ![({false} : Set Bool), ({true} : Set Bool)] i) ∧
      ∀ n ≥ N₀, ∀ x : Bool,
        orbitCapSum (!· : Bool → Bool) (⋃ i, (φ i) ⁻¹' Set.Ioo (0 : ℝ) 1) n x / n < (1 / 2 : ℝ) :=
  HasSmallBoundaryProperty.exists_partitionOfUnity_iterate_bound
    continuous_of_discreteTopology
    (HasSmallBoundaryProperty.of_zeroDimensional hasCoveringDimLE_bool_zero)
    (Fin.forall_fin_two.mpr ⟨isOpen_discrete _, isOpen_discrete _⟩)
    (Set.eq_univ_of_forall fun b ↦ by
      cases b
      · exact ⟨_, ⟨0, rfl⟩, rfl⟩
      · exact ⟨_, ⟨1, rfl⟩, rfl⟩)
    (by norm_num)

end PartitionOfUnity

end Dynamics

end
