module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fuzzy Partitions and Uniform Basis Integrals

This module develops Perfilieva's fuzzy partitions and $h$-uniform fuzzy partitions on compact
real intervals $[a, b]$ ($a < b$), establishing nodal order and local two-term partition-of-unity
reductions, support-restricted interval integral identities, exact basis integral formulas ($h/2$
at boundary nodes and $h$ at interior nodes for $m \ge 3$), and two-node base/sharpness witnesses
under standard Lean axioms.

## Main declarations

- **Fuzzy partitions (`FuzzyPartition`)**: `FuzzyPartition`, `FuzzyPartition.step`,
  `FuzzyPartition.step_def`, `FuzzyPartition.step_pos`,
  `FuzzyPartition.natCast_sub_one_mul_step`, `FuzzyPartition.nodes_mem_Icc`,
  `FuzzyPartition.nodes_lt_iff`, `FuzzyPartition.nodes_le_iff`, `FuzzyPartition.basis_nonneg`,
  `FuzzyPartition.basis_le_one`, `FuzzyPartition.abs_basis_le_one`, `FuzzyPartition.basis_nodes`,
  `FuzzyPartition.exists_mem_Icc_subinterval`, `FuzzyPartition.basis_eq_zero_of_not_adj`,
  `FuzzyPartition.sum_pair_eq_one_of_mem_Icc`, `FuzzyPartition.intervalIntegrable_basis`,
  `FuzzyPartition.intervalIntegrable_basis_sub`, `FuzzyPartition.intervalIntegral_basis_pos`,
  `FuzzyPartition.intervalIntegral_basis_eq_zero_of_le_left`,
  `FuzzyPartition.intervalIntegral_basis_eq_zero_of_right_le`,
  `FuzzyPartition.intervalIntegral_basis_zero`, `FuzzyPartition.intervalIntegral_basis_last`,
  `FuzzyPartition.intervalIntegral_basis_interior`.
- **Uniform fuzzy partitions (`UniformFuzzyPartition`)**: `UniformFuzzyPartition`,
  `UniformFuzzyPartition.ext_basis`, `UniformFuzzyPartition.nodes_succ`,
  `UniformFuzzyPartition.nodes_pred`,
  `UniformFuzzyPartition.integral_right_eq_left_of_interior`,
  `UniformFuzzyPartition.integral_succ_eq_prev_of_interior`,
  `UniformFuzzyPartition.integral_pair_add_eq_step`,
  `UniformFuzzyPartition.integral_basis_zero`, `UniformFuzzyPartition.integral_basis_last`,
  `UniformFuzzyPartition.integral_basis_interior`.
- **Witnesses**: `exists_uniformFuzzyPartition_two`,
  `uniformFuzzyPartition_sharpness_two_nodes`.

## References

* Abha Tripathi, S. P. Tiwari, J. Kavikumar, *Granular F-transform and its application*,
  arXiv:2211.09700 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

section FuzzyPartition

/-- A fuzzy partition of a compact interval $[a, b]$ ($a < b$) with $m \ge 2$ strictly
increasing nodes $a = u_0 < u_1 < \dots < u_{m-1} = b$ and continuous basic functions
$P_0, \dots, P_{m-1} : \mathbb{R} \to [0, 1]$ forming a locally supported partition of unity on
$[a, b]$ and vanishing outside $[a, b]$. -/
@[ext]
structure FuzzyPartition (a b : ℝ) (m : ℕ) where
  /-- Number of nodes is at least `2`. -/
  hm : 2 ≤ m
  /-- Left endpoint is strictly less than the right endpoint. -/
  hab : a < b
  /-- Partition nodes indexed by `Fin m`. -/
  nodes : Fin m → ℝ
  /-- Nodes are strictly increasing. -/
  strictMono_nodes : StrictMono nodes
  /-- First node equals `a`. -/
  nodes_zero : nodes ⟨0, by omega⟩ = a
  /-- Last node equals `b`. -/
  nodes_last : nodes ⟨m - 1, by omega⟩ = b
  /-- Basic membership functions indexed by `Fin m`, extended by `0` outside `[a, b]`. -/
  basis : Fin m → ℝ → ℝ
  /-- Basic functions are nonnegative on `[a, b]`. -/
  nonneg : ∀ i u, u ∈ Set.Icc a b → 0 ≤ basis i u
  /-- Basic functions are bounded above by `1` on `[a, b]`. -/
  le_one : ∀ i u, u ∈ Set.Icc a b → basis i u ≤ 1
  /-- Each basic function attains `1` at its corresponding node. -/
  at_node : ∀ i, basis i (nodes i) = 1
  /-- Each basic function vanishes to the left of the preceding node on `[a, b]`. -/
  eq_zero_of_le_left : ∀ (i : Fin m) (hi : 0 < (i : ℕ)) (u : ℝ),
    u ∈ Set.Icc a b → u ≤ nodes ⟨i - 1, by omega⟩ → basis i u = 0
  /-- Each basic function vanishes to the right of the succeeding node on `[a, b]`. -/
  eq_zero_of_right_le : ∀ (i : Fin m) (hi : (i : ℕ) + 1 < m) (u : ℝ),
    u ∈ Set.Icc a b → nodes ⟨i + 1, hi⟩ ≤ u → basis i u = 0
  /-- Basic functions are continuous on `[a, b]`. -/
  continuousOn_basis : ∀ i, ContinuousOn (basis i) (Set.Icc a b)
  /-- Each basic function is strictly increasing on its left half-support `[u_{i-1}, u_i]`. -/
  strictMonoOn_left : ∀ (i : Fin m) (hi : 0 < (i : ℕ)),
    StrictMonoOn (basis i) (Set.Icc (nodes ⟨i - 1, by omega⟩) (nodes i))
  /-- Each basic function is strictly decreasing on its right half-support `[u_i, u_{i+1}]`. -/
  strictAntiOn_right : ∀ (i : Fin m) (hi : (i : ℕ) + 1 < m),
    StrictAntiOn (basis i) (Set.Icc (nodes i) (nodes ⟨i + 1, hi⟩))
  /-- Basic functions sum to `1` pointwise on `[a, b]`. -/
  sum_eq_one : ∀ u ∈ Set.Icc a b, ∑ i : Fin m, basis i u = 1
  /-- Basic functions vanish outside `[a, b]`. -/
  eq_zero_outside : ∀ i u, u ∉ Set.Icc a b → basis i u = 0

namespace FuzzyPartition

variable {a b : ℝ} {m : ℕ}

/-- Nominal grid step `(b - a) / (m - 1)` of a fuzzy partition on `[a, b]`. -/
noncomputable def step (_P : FuzzyPartition a b m) : ℝ := (b - a) / (m - 1 : ℝ)

/-- Definitional unfolding of `FuzzyPartition.step`. -/
theorem step_def (P : FuzzyPartition a b m) : P.step = (b - a) / (m - 1 : ℝ) := by rfl

/-- Positivity of the nominal step `P.step` for any fuzzy partition. -/
theorem step_pos (P : FuzzyPartition a b m) : 0 < P.step := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr P.hm
  rw [step_def]
  exact div_pos (sub_pos.mpr P.hab) (by linarith)

/-- Product identity `((m - 1 : ℕ) : ℝ) * P.step = b - a`. -/
theorem natCast_sub_one_mul_step (P : FuzzyPartition a b m) :
    ((m - 1 : ℕ) : ℝ) * P.step = b - a := by
  have hm2 : 2 ≤ m := P.hm
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm2
  rw [step_def, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  exact mul_div_cancel₀ (b - a) (by linarith)

/-- Every partition node lies in `[a, b]`. -/
theorem nodes_mem_Icc (P : FuzzyPartition a b m) (i : Fin m) : P.nodes i ∈ Set.Icc a b := by
  have hm2 : 2 ≤ m := P.hm
  have hi_lt : (i : ℕ) < m := i.isLt
  exact ⟨le_trans P.nodes_zero.symm.le
      (P.strictMono_nodes.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))),
    le_trans (P.strictMono_nodes.monotone (Fin.mk_le_mk.mpr (by omega))) P.nodes_last.le⟩

/-- Strict order equivalence for partition nodes. -/
@[simp, grind =]
theorem nodes_lt_iff (P : FuzzyPartition a b m) (i j : Fin m) :
    P.nodes i < P.nodes j ↔ i < j :=
  P.strictMono_nodes.lt_iff_lt

/-- Non-strict order equivalence for partition nodes. -/
@[simp, grind =]
theorem nodes_le_iff (P : FuzzyPartition a b m) (i j : Fin m) :
    P.nodes i ≤ P.nodes j ↔ i ≤ j :=
  P.strictMono_nodes.le_iff_le

/-- Global nonnegativity of `P.basis i` on `ℝ`. -/
theorem basis_nonneg (P : FuzzyPartition a b m) (i : Fin m) (u : ℝ) : 0 ≤ P.basis i u := by
  by_cases hu : u ∈ Set.Icc a b
  · exact P.nonneg i u hu
  · rw [P.eq_zero_outside i u hu]

/-- Global upper bound `P.basis i u ≤ 1` on `ℝ`. -/
theorem basis_le_one (P : FuzzyPartition a b m) (i : Fin m) (u : ℝ) : P.basis i u ≤ 1 := by
  by_cases hu : u ∈ Set.Icc a b
  · exact P.le_one i u hu
  · rw [P.eq_zero_outside i u hu]; exact zero_le_one

/-- Global bound `|P.basis i u| ≤ 1` on `ℝ`. -/
theorem abs_basis_le_one (P : FuzzyPartition a b m) (i : Fin m) (u : ℝ) : |P.basis i u| ≤ 1 :=
  abs_le.mpr ⟨by linarith [P.basis_nonneg i u], P.basis_le_one i u⟩

/-- Kronecker-delta property of `P.basis` at partition nodes. -/
@[simp, grind =]
theorem basis_nodes (P : FuzzyPartition a b m) (i j : Fin m) :
    P.basis i (P.nodes j) = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij; exact P.at_node i
  · have hj_mem : P.nodes j ∈ Set.Icc a b := P.nodes_mem_Icc j
    have hi_lt : (i : ℕ) < m := i.isLt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hi1 : (i : ℕ) + 1 < m := by omega
      exact P.eq_zero_of_right_le i hi1 (P.nodes j) hj_mem
        ((P.nodes_le_iff _ _).mpr (Fin.mk_le_mk.mpr hlt))
    · have hi0 : 0 < (i : ℕ) := by omega
      exact P.eq_zero_of_le_left i hi0 (P.nodes j) hj_mem
        ((P.nodes_le_iff _ _).mpr (Fin.mk_le_mk.mpr (by omega)))

/-- Every point `u ∈ [a, b]` lies in at least one adjacent nodal subinterval `[u_i, u_{i+1}]`. -/
theorem exists_mem_Icc_subinterval (P : FuzzyPartition a b m) {u : ℝ} (hu : u ∈ Set.Icc a b) :
    ∃ (i : Fin m) (hi : (i : ℕ) + 1 < m), u ∈ Set.Icc (P.nodes i) (P.nodes ⟨i + 1, hi⟩) := by
  have hm2 : 2 ≤ m := P.hm
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ P.nodes i ≤ u
  have h0S : (⟨0, by omega⟩ : Fin m) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [P.nodes_zero]; exact hu.1
  let i : Fin m := S.max' ⟨⟨0, by omega⟩, h0S⟩
  have hiu : P.nodes i ≤ u := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
  have hi_lt : (i : ℕ) < m := i.isLt
  by_cases hi1 : (i : ℕ) + 1 < m
  · refine ⟨i, hi1, hiu, ?_⟩
    by_contra hnot; push Not at hnot
    have hle : (⟨(i : ℕ) + 1, hi1⟩ : Fin m) ≤ i :=
      Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot.le⟩)
    have hval : (i : ℕ) + 1 ≤ (i : ℕ) := Fin.mk_le_mk.mp hle
    omega
  · have hi_val : (i : ℕ) = m - 1 := by omega
    have hlast_eq : i = ⟨m - 1, by omega⟩ := Fin.ext hi_val
    have hub : u = b := le_antisymm hu.2 (by rwa [hlast_eq, P.nodes_last] at hiu)
    let i' : Fin m := ⟨m - 2, by omega⟩
    have hi'_val : (i' : ℕ) = m - 2 := rfl
    have hi' : (i' : ℕ) + 1 < m := by rw [hi'_val]; omega
    have hsucc_eq : (⟨(i' : ℕ) + 1, hi'⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
      Fin.ext (by dsimp [i']; omega)
    refine ⟨i', hi', ?_, ?_⟩
    · calc P.nodes i'
        _ ≤ P.nodes ⟨m - 1, by omega⟩ :=
          (P.nodes_le_iff _ _).mpr (Fin.mk_le_mk.mpr (Nat.sub_le_sub_left (by decide) m))
        _ = b := P.nodes_last
        _ = u := hub.symm
    · rw [hsucc_eq, P.nodes_last, hub]

/-- On `[u_i, u_{i+1}]`, every basic function `P.basis j` with `j ∉ {i, i + 1}` vanishes. -/
theorem basis_eq_zero_of_not_adj (P : FuzzyPartition a b m)
    {i j : Fin m} (hi : (i : ℕ) + 1 < m) {u : ℝ}
    (hu : u ∈ Set.Icc (P.nodes i) (P.nodes ⟨i + 1, hi⟩))
    (hj0 : j ≠ i) (hj1 : j ≠ ⟨i + 1, hi⟩) :
    P.basis j u = 0 := by
  have hu_Icc : u ∈ Set.Icc a b :=
    Set.Icc_subset_Icc (P.nodes_mem_Icc i).1 (P.nodes_mem_Icc ⟨i + 1, hi⟩).2 hu
  have hne0 : (j : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne hj0
  have _hne1 : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hj1 (Fin.ext h)
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · have hj_succ : (j : ℕ) + 1 < m := by omega
    exact P.eq_zero_of_right_le j hj_succ u hu_Icc
      (((P.nodes_le_iff _ _).mpr (Fin.mk_le_mk.mpr hlt)).trans hu.1)
  · have hj_pos : 0 < (j : ℕ) := by omega
    exact P.eq_zero_of_le_left j hj_pos u hu_Icc
      (hu.2.trans ((P.nodes_le_iff _ _).mpr (Fin.mk_le_mk.mpr (by omega))))

/-- On `[u_i, u_{i+1}]`, the partition of unity reduces to
`P.basis i u + P.basis (i + 1) u = 1`. -/
theorem sum_pair_eq_one_of_mem_Icc (P : FuzzyPartition a b m)
    {i : Fin m} (hi : (i : ℕ) + 1 < m) {u : ℝ}
    (hu : u ∈ Set.Icc (P.nodes i) (P.nodes ⟨i + 1, hi⟩)) :
    P.basis i u + P.basis ⟨i + 1, hi⟩ u = 1 := by
  have hu_Icc : u ∈ Set.Icc a b :=
    Set.Icc_subset_Icc (P.nodes_mem_Icc i).1 (P.nodes_mem_Icc ⟨i + 1, hi⟩).2 hu
  have hne : i ≠ ⟨(i : ℕ) + 1, hi⟩ := Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
  have hsum : ∑ j : Fin m, P.basis j u = P.basis i u + P.basis ⟨(i : ℕ) + 1, hi⟩ u := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i, ⟨(i : ℕ) + 1, hi⟩} : Finset (Fin m)))]
    · exact Finset.sum_pair hne
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact P.basis_eq_zero_of_not_adj hi hu hj.1 hj.2
  rw [← hsum, P.sum_eq_one u hu_Icc]

/-- Each basic function `P.basis i` is interval integrable on `[a, b]`. -/
theorem intervalIntegrable_basis (P : FuzzyPartition a b m) (i : Fin m) :
    IntervalIntegrable (P.basis i) MeasureTheory.volume a b :=
  (P.continuousOn_basis i).intervalIntegrable_of_Icc P.hab.le

/-- Each basic function `P.basis i` is interval integrable on any subinterval
`[c, d] ⊆ [a, b]`. -/
theorem intervalIntegrable_basis_sub (P : FuzzyPartition a b m) (i : Fin m)
    {c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IntervalIntegrable (P.basis i) MeasureTheory.volume c d :=
  ((P.continuousOn_basis i).mono (Set.Icc_subset_Icc hac hdb)).intervalIntegrable_of_Icc hcd

/-- Every basic function has strictly positive integral over `[a, b]`. -/
theorem intervalIntegral_basis_pos (P : FuzzyPartition a b m) (i : Fin m) :
    0 < ∫ u in a..b, P.basis i u :=
  intervalIntegral.integral_pos P.hab (P.continuousOn_basis i)
    (fun u hu ↦ P.nonneg i u (Set.Ioc_subset_Icc_self hu))
    ⟨P.nodes i, P.nodes_mem_Icc i, by rw [P.at_node i]; exact zero_lt_one⟩

/-- For `0 < i`, `P.basis i` has zero integral over `[a, u_{i-1}]`. -/
theorem intervalIntegral_basis_eq_zero_of_le_left (P : FuzzyPartition a b m)
    (i : Fin m) (hi : 0 < (i : ℕ)) :
    ∫ u in a..(P.nodes ⟨i - 1, by omega⟩), P.basis i u = 0 := by
  have hle : a ≤ P.nodes ⟨i - 1, by omega⟩ := (P.nodes_mem_Icc ⟨i - 1, by omega⟩).1
  have hdb : P.nodes ⟨i - 1, by omega⟩ ≤ b := (P.nodes_mem_Icc ⟨i - 1, by omega⟩).2
  have hcongr : Set.EqOn (P.basis i) (fun _ ↦ (0 : ℝ))
      (Set.uIcc a (P.nodes ⟨i - 1, by omega⟩)) := fun u hu ↦ by
    rw [Set.uIcc_of_le hle] at hu
    exact P.eq_zero_of_le_left i hi u (Set.Icc_subset_Icc le_rfl hdb hu) hu.2
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

/-- For `i + 1 < m`, `P.basis i` has zero integral over `[u_{i+1}, b]`. -/
theorem intervalIntegral_basis_eq_zero_of_right_le (P : FuzzyPartition a b m)
    (i : Fin m) (hi : (i : ℕ) + 1 < m) :
    ∫ u in (P.nodes ⟨i + 1, hi⟩)..b, P.basis i u = 0 := by
  have hac : a ≤ P.nodes ⟨i + 1, hi⟩ := (P.nodes_mem_Icc ⟨i + 1, hi⟩).1
  have hle : P.nodes ⟨i + 1, hi⟩ ≤ b := (P.nodes_mem_Icc ⟨i + 1, hi⟩).2
  have hcongr : Set.EqOn (P.basis i) (fun _ ↦ (0 : ℝ))
      (Set.uIcc (P.nodes ⟨i + 1, hi⟩) b) := fun u hu ↦ by
    rw [Set.uIcc_of_le hle] at hu
    exact P.eq_zero_of_right_le i hi u (Set.Icc_subset_Icc hac le_rfl hu) hu.1
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

/-- Support reduction of the integral of `P.basis 0` to `[u_0, u_1]`. -/
theorem intervalIntegral_basis_zero (P : FuzzyPartition a b m) :
    ∫ u in a..b, P.basis ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two P.hm⟩ u =
      ∫ u in (P.nodes ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two P.hm⟩)..(P.nodes ⟨1, P.hm⟩),
        P.basis ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two P.hm⟩ u := by
  have hm : 2 ≤ m := P.hm
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, hm⟩
  have hint1 := P.intervalIntegrable_basis_sub i0 (P.nodes_mem_Icc i0).1
    ((P.nodes_le_iff _ _).mpr (Fin.mk_le_mk.mpr (Nat.zero_le 1))) (P.nodes_mem_Icc i1).2
  have hint2 := P.intervalIntegrable_basis_sub i0 (P.nodes_mem_Icc i1).1
    (P.nodes_mem_Icc i1).2 le_rfl
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hzero := P.intervalIntegral_basis_eq_zero_of_right_le i0 hm
  calc ∫ u in a..b, P.basis i0 u
    _ = ∫ u in (P.nodes i0)..b, P.basis i0 u := by rw [P.nodes_zero]
    _ = (∫ u in (P.nodes i0)..(P.nodes i1), P.basis i0 u) +
          ∫ u in (P.nodes i1)..b, P.basis i0 u := hsplit.symm
    _ = ∫ u in (P.nodes i0)..(P.nodes i1), P.basis i0 u := by rw [hzero, add_zero]

/-- Support reduction of the integral of `P.basis (m - 1)` to `[u_{m-2}, u_{m-1}]`. -/
theorem intervalIntegral_basis_last (P : FuzzyPartition a b m) :
    ∫ u in a..b,
        P.basis
          ⟨m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two P.hm) Nat.zero_lt_one⟩ u =
      ∫ u in
        (P.nodes
          ⟨m - 2, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two P.hm) Nat.zero_lt_two⟩)..
        (P.nodes
          ⟨m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two P.hm) Nat.zero_lt_one⟩),
        P.basis
          ⟨m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two P.hm) Nat.zero_lt_one⟩ u := by
  have hm : 2 ≤ m := P.hm
  let ipred : Fin m := ⟨m - 2, by omega⟩
  let ilast : Fin m := ⟨m - 1, by omega⟩
  have hilast : 0 < (ilast : ℕ) := by dsimp [ilast]; omega
  have hpred_eq : (⟨(ilast : ℕ) - 1, by omega⟩ : Fin m) = ipred :=
    Fin.ext (by dsimp [ilast, ipred]; omega)
  have hint1 := P.intervalIntegrable_basis_sub ilast le_rfl
    (P.nodes_mem_Icc ipred).1 (P.nodes_mem_Icc ipred).2
  have hint2 := P.intervalIntegrable_basis_sub ilast (P.nodes_mem_Icc ipred).1
    ((P.nodes_le_iff _ _).mpr (Fin.mk_le_mk.mpr (Nat.sub_le_sub_left (by decide) m)))
    (P.nodes_mem_Icc ilast).2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hzero : ∫ u in a..(P.nodes ipred), P.basis ilast u = 0 :=
    hpred_eq ▸ P.intervalIntegral_basis_eq_zero_of_le_left ilast hilast
  calc ∫ u in a..b, P.basis ilast u
    _ = ∫ u in a..(P.nodes ilast), P.basis ilast u := by rw [P.nodes_last]
    _ = (∫ u in a..(P.nodes ipred), P.basis ilast u) +
          ∫ u in (P.nodes ipred)..(P.nodes ilast), P.basis ilast u := hsplit.symm
    _ = ∫ u in (P.nodes ipred)..(P.nodes ilast), P.basis ilast u := by rw [hzero, zero_add]

/-- Support reduction of the integral of an interior `P.basis i` (`0 < i`, `i + 1 < m`) to
`[u_{i-1}, u_i]` and `[u_i, u_{i+1}]`. -/
theorem intervalIntegral_basis_interior (P : FuzzyPartition a b m)
    (i : Fin m) (hi0 : 0 < (i : ℕ)) (hi1 : (i : ℕ) + 1 < m) :
    ∫ u in a..b, P.basis i u =
      (∫ u in (P.nodes ⟨i - 1, by omega⟩)..(P.nodes i), P.basis i u) +
        (∫ u in (P.nodes i)..(P.nodes ⟨i + 1, hi1⟩), P.basis i u) := by
  let ipred : Fin m := ⟨(i : ℕ) - 1, by omega⟩
  let isucc : Fin m := ⟨(i : ℕ) + 1, hi1⟩
  have hint_left := P.intervalIntegrable_basis_sub i le_rfl
    (P.nodes_mem_Icc ipred).1 (P.nodes_mem_Icc ipred).2
  have hint_mid1 := P.intervalIntegrable_basis_sub i (P.nodes_mem_Icc ipred).1
    ((P.nodes_le_iff _ _).mpr (Fin.mk_le_mk.mpr (Nat.sub_le _ 1))) (P.nodes_mem_Icc i).2
  have hint_mid2 := P.intervalIntegrable_basis_sub i (P.nodes_mem_Icc i).1
    ((P.nodes_le_iff _ _).mpr (Fin.mk_le_mk.mpr (Nat.le_succ _))) (P.nodes_mem_Icc isucc).2
  have hint_right := P.intervalIntegrable_basis_sub i (P.nodes_mem_Icc isucc).1
    (P.nodes_mem_Icc isucc).2 le_rfl
  have h1 := intervalIntegral.integral_add_adjacent_intervals hint_left hint_mid1
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hint_left.trans hint_mid1) hint_mid2
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    ((hint_left.trans hint_mid1).trans hint_mid2) hint_right
  have hz1 := P.intervalIntegral_basis_eq_zero_of_le_left i hi0
  have hz2 := P.intervalIntegral_basis_eq_zero_of_right_le i hi1
  linarith

end FuzzyPartition

end FuzzyPartition

section UniformFuzzyPartition

/-- An $h$-uniform fuzzy partition of $[a, b]$ with step $h = (b - a) / (m - 1)$: equidistant
nodes $u_i = a + i h$, interior reflection symmetry $P_i(u_i - s) = P_i(u_i + s)$ for
$s \in [0, h]$, and interior shift invariance $P_{i+1}(u) = P_i(u - h)$ on $[u_i, u_{i+1}]$. -/
@[ext]
structure UniformFuzzyPartition (a b : ℝ) (m : ℕ) extends FuzzyPartition a b m where
  /-- Equidistant node placement `nodes i = a + i * ((b - a) / (m - 1))`. -/
  nodes_eq : ∀ i : Fin m, nodes i = a + (i : ℝ) * ((b - a) / (m - 1 : ℝ))
  /-- Symmetry of each interior basic function around its node on `[0, h]`. -/
  symm_interior : ∀ (i : Fin m), 0 < (i : ℕ) → (i : ℕ) + 1 < m → ∀ (s : ℝ),
    s ∈ Set.Icc 0 ((b - a) / (m - 1 : ℝ)) →
      basis i (nodes i - s) = basis i (nodes i + s)
  /-- Shift invariance `basis (i + 1) u = basis i (u - h)` on `[u_i, u_{i+1}]` for `0 < i`. -/
  shift_succ : ∀ (i : Fin m), 0 < (i : ℕ) → ∀ (hi1 : (i : ℕ) + 1 < m) (u : ℝ),
    u ∈ Set.Icc (nodes i) (nodes ⟨i + 1, hi1⟩) →
      basis ⟨i + 1, hi1⟩ u = basis i (u - (b - a) / (m - 1 : ℝ))

namespace UniformFuzzyPartition

variable {a b : ℝ} {m : ℕ}

/-- Two $h$-uniform fuzzy partitions on `[a, b]` with identical basis functions are equal. -/
theorem ext_basis {P Q : UniformFuzzyPartition a b m} (h : P.basis = Q.basis) : P = Q := by
  ext i
  · exact (P.nodes_eq i).trans (Q.nodes_eq i).symm
  · exact congrFun (congrFun h i) _

/-- Node successor relation `P.nodes (i + 1) = P.nodes i + P.step`. -/
theorem nodes_succ (P : UniformFuzzyPartition a b m) (i : Fin m) (hi : (i : ℕ) + 1 < m) :
    P.nodes ⟨i + 1, hi⟩ = P.nodes i + P.step := by
  rw [P.nodes_eq ⟨(i : ℕ) + 1, hi⟩, P.nodes_eq i, P.step_def]; push_cast; ring

/-- Node predecessor relation `P.nodes (i - 1) = P.nodes i - P.step`. -/
theorem nodes_pred (P : UniformFuzzyPartition a b m) (i : Fin m) (hi : 0 < (i : ℕ)) :
    P.nodes ⟨i - 1, by omega⟩ = P.nodes i - P.step := by
  rw [P.nodes_eq ⟨(i : ℕ) - 1, by omega⟩, P.nodes_eq i, P.step_def, Nat.cast_sub hi,
    Nat.cast_one]
  ring

/-- Reflection symmetry of half-integrals for an interior node:
`∫ u in u_i..u_{i+1}, P.basis i u = ∫ u in u_{i-1}..u_i, P.basis i u`. -/
theorem integral_right_eq_left_of_interior (P : UniformFuzzyPartition a b m)
    (i : Fin m) (hi0 : 0 < (i : ℕ)) (hi1 : (i : ℕ) + 1 < m) :
    ∫ u in (P.nodes i)..(P.nodes ⟨i + 1, hi1⟩), P.basis i u =
      ∫ u in (P.nodes ⟨i - 1, by omega⟩)..(P.nodes i), P.basis i u := by
  have hle : P.nodes i ≤ P.nodes ⟨(i : ℕ) + 1, hi1⟩ :=
    (P.nodes_le_iff _ _).mpr (Fin.mk_le_mk.mpr (Nat.le_succ _))
  have hsucc := P.nodes_succ i hi1
  have hpred := P.nodes_pred i hi0
  have hcongr : Set.EqOn (P.basis i) (fun u ↦ P.basis i (2 * P.nodes i - u))
      (Set.uIcc (P.nodes i) (P.nodes ⟨(i : ℕ) + 1, hi1⟩)) := fun u hu ↦ by
    rw [Set.uIcc_of_le hle, hsucc, P.step_def] at hu
    have hsymm := P.symm_interior i hi0 hi1 (u - P.nodes i)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h1 : P.nodes i - (u - P.nodes i) = 2 * P.nodes i - u := by ring
    have h2 : P.nodes i + (u - P.nodes i) = u := by ring
    rw [h1, h2] at hsymm; exact hsymm.symm
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_comp_sub_left (f := P.basis i) (2 * P.nodes i)]
  rw [show 2 * P.nodes i - P.nodes ⟨(i : ℕ) + 1, hi1⟩ = P.nodes ⟨(i : ℕ) - 1, by omega⟩ by
    rw [hsucc, hpred]; ring, show 2 * P.nodes i - P.nodes i = P.nodes i by ring]

/-- Shift relation for adjacent interior half-integrals:
`∫ u in u_i..u_{i+1}, P.basis (i + 1) u = ∫ u in u_{i-1}..u_i, P.basis i u`. -/
theorem integral_succ_eq_prev_of_interior (P : UniformFuzzyPartition a b m)
    (i : Fin m) (hi0 : 0 < (i : ℕ)) (hi1 : (i : ℕ) + 1 < m) :
    ∫ u in (P.nodes i)..(P.nodes ⟨i + 1, hi1⟩), P.basis ⟨i + 1, hi1⟩ u =
      ∫ u in (P.nodes ⟨i - 1, by omega⟩)..(P.nodes i), P.basis i u := by
  have hle : P.nodes i ≤ P.nodes ⟨(i : ℕ) + 1, hi1⟩ :=
    (P.nodes_le_iff _ _).mpr (Fin.mk_le_mk.mpr (Nat.le_succ _))
  have hcongr : Set.EqOn (P.basis ⟨(i : ℕ) + 1, hi1⟩) (fun u ↦ P.basis i (u - P.step))
      (Set.uIcc (P.nodes i) (P.nodes ⟨(i : ℕ) + 1, hi1⟩)) := fun u hu ↦ by
    rw [Set.uIcc_of_le hle] at hu
    dsimp only; rw [P.step_def]
    exact P.shift_succ i hi0 hi1 u hu
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_comp_sub_right (f := P.basis i) P.step,
    P.nodes_succ i hi1, P.nodes_pred i hi0]
  ring_nf

/-- Complementary half-integrals on any adjacent nodal subinterval `[u_k, u_{k+1}]` sum to
`P.step`. -/
theorem integral_pair_add_eq_step (P : UniformFuzzyPartition a b m)
    (k : Fin m) (hk : (k : ℕ) + 1 < m) :
    (∫ u in (P.nodes k)..(P.nodes ⟨k + 1, hk⟩), P.basis k u) +
      (∫ u in (P.nodes k)..(P.nodes ⟨k + 1, hk⟩), P.basis ⟨k + 1, hk⟩ u) = P.step := by
  have hle : P.nodes k ≤ P.nodes ⟨(k : ℕ) + 1, hk⟩ :=
    (P.nodes_le_iff _ _).mpr (Fin.mk_le_mk.mpr (Nat.le_succ _))
  have hint1 := P.intervalIntegrable_basis_sub k
    (P.nodes_mem_Icc k).1 hle (P.nodes_mem_Icc ⟨(k : ℕ) + 1, hk⟩).2
  have hint2 := P.intervalIntegrable_basis_sub ⟨(k : ℕ) + 1, hk⟩
    (P.nodes_mem_Icc k).1 hle (P.nodes_mem_Icc ⟨(k : ℕ) + 1, hk⟩).2
  rw [← intervalIntegral.integral_add hint1 hint2]
  have hcongr : Set.EqOn (fun u ↦ P.basis k u + P.basis ⟨(k : ℕ) + 1, hk⟩ u)
      (fun _ ↦ (1 : ℝ)) (Set.uIcc (P.nodes k) (P.nodes ⟨(k : ℕ) + 1, hk⟩)) := fun u hu ↦ by
    rw [Set.uIcc_of_le hle] at hu; exact P.sum_pair_eq_one_of_mem_Icc hk hu
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
    mul_one, P.nodes_succ k hk]
  ring

private lemma integral_subinterval_eq_half_step (P : UniformFuzzyPartition a b m) (hm3 : 3 ≤ m)
    (n : ℕ) (hn0 : 0 < n) (hn1 : n + 1 < m) :
    (∫ u in (P.nodes ⟨n, by omega⟩)..(P.nodes ⟨n + 1, hn1⟩), P.basis ⟨n, by omega⟩ u) =
      P.step / 2 ∧
    (∫ u in (P.nodes ⟨n - 1, by omega⟩)..(P.nodes ⟨n, by omega⟩), P.basis ⟨n, by omega⟩ u) =
      P.step / 2 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hn0) with rfl | hk0
    · let i0 : Fin m := ⟨0, by omega⟩
      let i1 : Fin m := ⟨1, by omega⟩
      let i2 : Fin m := ⟨2, hn1⟩
      have hsymm := P.integral_right_eq_left_of_interior i1 Nat.zero_lt_one hn1
      have hshift := P.integral_succ_eq_prev_of_interior i1 Nat.zero_lt_one hn1
      have hpair := P.integral_pair_add_eq_step i1 hn1
      change (∫ u in (P.nodes i1)..(P.nodes i2), P.basis i1 u) =
        ∫ u in (P.nodes i0)..(P.nodes i1), P.basis i1 u at hsymm
      change (∫ u in (P.nodes i1)..(P.nodes i2), P.basis i2 u) =
        ∫ u in (P.nodes i0)..(P.nodes i1), P.basis i1 u at hshift
      change (∫ u in (P.nodes i1)..(P.nodes i2), P.basis i1 u) +
        (∫ u in (P.nodes i1)..(P.nodes i2), P.basis i2 u) = P.step at hpair
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨_, ih_left⟩ := ih hk0 (by omega)
      let ik_pred : Fin m := ⟨k - 1, by omega⟩
      let ik : Fin m := ⟨k, by omega⟩
      let ik1 : Fin m := ⟨k + 1, by omega⟩
      let ik2 : Fin m := ⟨k + 2, hn1⟩
      have hik_succ : (ik : ℕ) + 1 < m := by dsimp [ik]; omega
      have hshift := P.integral_succ_eq_prev_of_interior ik hk0 hik_succ
      have hsymm := P.integral_right_eq_left_of_interior ik1 (Nat.zero_lt_succ k) hn1
      have hpred_eq : (⟨(ik1 : ℕ) - 1, by dsimp [ik1]; omega⟩ : Fin m) = ik := Fin.ext rfl
      rw [hpred_eq] at hsymm
      change (∫ u in (P.nodes ik)..(P.nodes ik1), P.basis ik1 u) =
        ∫ u in (P.nodes ik_pred)..(P.nodes ik), P.basis ik u at hshift
      change (∫ u in (P.nodes ik1)..(P.nodes ik2), P.basis ik1 u) =
        ∫ u in (P.nodes ik)..(P.nodes ik1), P.basis ik1 u at hsymm
      have hL := hshift.trans ih_left
      exact ⟨hsymm.trans hL, hL⟩

/-- For an $h$-uniform fuzzy partition with $m \ge 3$, the first basis function has integral
`P.step / 2` over `[a, b]`. -/
theorem integral_basis_zero (P : UniformFuzzyPartition a b m) (hm3 : 3 ≤ m) :
    ∫ u in a..b, P.basis ⟨0, by omega⟩ u = P.step / 2 := by
  rw [P.toFuzzyPartition.intervalIntegral_basis_zero]
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, P.hm⟩
  have hpair := P.integral_pair_add_eq_step i0 P.hm
  have h1 := (P.integral_subinterval_eq_half_step hm3 1 Nat.zero_lt_one (by omega)).2
  change (∫ u in (P.nodes i0)..(P.nodes i1), P.basis i0 u) +
    (∫ u in (P.nodes i0)..(P.nodes i1), P.basis i1 u) = P.step at hpair
  change (∫ u in (P.nodes i0)..(P.nodes i1), P.basis i1 u) = P.step / 2 at h1
  linarith

/-- For an $h$-uniform fuzzy partition with $m \ge 3$, the last basis function has integral
`P.step / 2` over `[a, b]`. -/
theorem integral_basis_last (P : UniformFuzzyPartition a b m) (hm3 : 3 ≤ m) :
    ∫ u in a..b, P.basis ⟨m - 1, by omega⟩ u = P.step / 2 := by
  rw [P.toFuzzyPartition.intervalIntegral_basis_last]
  let ipred : Fin m := ⟨m - 2, by omega⟩
  let ilast : Fin m := ⟨m - 1, by omega⟩
  have hipred1 : (ipred : ℕ) + 1 < m := by dsimp [ipred]; omega
  have hpair := P.integral_pair_add_eq_step ipred hipred1
  have h1 := (P.integral_subinterval_eq_half_step hm3 (m - 2) (by omega) (by omega)).1
  rw [show (⟨(ipred : ℕ) + 1, hipred1⟩ : Fin m) = ilast from
    Fin.ext (by dsimp [ipred, ilast]; omega)] at hpair
  rw [show (⟨(m - 2 : ℕ) + 1, (by omega : m - 2 + 1 < m)⟩ : Fin m) = ilast from
    Fin.ext (by dsimp [ilast]; omega)] at h1
  linarith

/-- For an $h$-uniform fuzzy partition with $m \ge 3$, every interior basis function
(`0 < i` and `i + 1 < m`) has integral `P.step` over `[a, b]`. -/
theorem integral_basis_interior (P : UniformFuzzyPartition a b m) (hm3 : 3 ≤ m)
    (i : Fin m) (hi0 : 0 < (i : ℕ)) (hi1 : (i : ℕ) + 1 < m) :
    ∫ u in a..b, P.basis i u = P.step := by
  rw [P.toFuzzyPartition.intervalIntegral_basis_interior i hi0 hi1]
  have hsub := P.integral_subinterval_eq_half_step hm3 (i : ℕ) hi0 hi1
  linarith [hsub.1, hsub.2]

end UniformFuzzyPartition

end UniformFuzzyPartition

section Witnesses

private noncomputable def twoNodePartition (φ : ℝ → ℝ)
    (h0 : φ 0 = 1) (h1 : φ 1 = 0)
    (hnn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ u)
    (hle : ∀ u ∈ Set.Icc (0 : ℝ) 1, φ u ≤ 1)
    (hcont : Continuous φ)
    (hanti : StrictAntiOn φ (Set.Icc 0 1)) :
    UniformFuzzyPartition 0 1 2 where
  hm := le_rfl
  hab := zero_lt_one
  nodes i := (i : ℝ)
  strictMono_nodes := fun _ _ hij ↦ Nat.cast_lt.mpr hij
  nodes_zero := by simp
  nodes_last := by simp
  basis i u :=
    if u ∈ Set.Icc (0 : ℝ) 1 then (if (i : ℕ) = 0 then φ u else 1 - φ u) else 0
  nonneg := fun _ u hu ↦ by
    split_ifs
    · exact hnn u hu
    · linarith [hle u hu]
  le_one := fun _ u hu ↦ by
    split_ifs
    · exact hle u hu
    · linarith [hnn u hu]
  at_node := fun i ↦ by fin_cases i <;> simp [h0, h1]
  eq_zero_of_le_left := fun i hi u hu hle0 ↦ by
    fin_cases i
    · simp at hi
    · simp [le_antisymm (by simpa using hle0) hu.1, h0]
  eq_zero_of_right_le := fun i hi u hu hge1 ↦ by
    fin_cases i
    · simp [le_antisymm hu.2 (by simpa using hge1), h1]
    · simp at hi
  continuousOn_basis := fun _ ↦ by
    split_ifs
    · exact hcont.continuousOn.congr fun _ _ ↦ by split_ifs; rfl
    · exact (continuous_const.sub hcont).continuousOn.congr fun _ _ ↦ by split_ifs; rfl
  strictMonoOn_left := fun i hi u hu v hv huv ↦ by
    fin_cases i
    · simp at hi
    · have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 := by simpa using hu
      have hv_Icc : v ∈ Set.Icc (0 : ℝ) 1 := by simpa using hv
      simp only [one_ne_zero, ↓reduceIte]; split_ifs
      linarith [hanti hu_Icc hv_Icc huv]
  strictAntiOn_right := fun i hi u hu v hv huv ↦ by
    fin_cases i
    · have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 := by simpa using hu
      have hv_Icc : v ∈ Set.Icc (0 : ℝ) 1 := by simpa using hv
      simp only [↓reduceIte]; split_ifs
      exact hanti hu_Icc hv_Icc huv
    · simp at hi
  sum_eq_one := fun u _ ↦ by
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]; split_ifs; ring
  eq_zero_outside := fun _ _ _ ↦ by split_ifs; rfl
  nodes_eq := fun _ ↦ by norm_num
  symm_interior := fun _ _ _ ↦ by omega
  shift_succ := fun _ _ _ ↦ by omega

/-- Base witness for `m = 2`: on `[0, 1]` with `m = 2` nodes (`0` and `1`), the affine partition
`P₀(u) = 1 - u`, `P₁(u) = u` forms a `UniformFuzzyPartition 0 1 2` with `P.step = 1` and equal
basis integrals `1 / 2`. -/
theorem exists_uniformFuzzyPartition_two :
    ∃ P : UniformFuzzyPartition 0 1 2,
      P.step = 1 ∧
      (∫ u in (0 : ℝ)..1, P.basis ⟨0, by norm_num⟩ u) = 1 / 2 ∧
      (∫ u in (0 : ℝ)..1, P.basis ⟨1, by norm_num⟩ u) = 1 / 2 := by
  let P := twoNodePartition (fun u ↦ 1 - u) (by norm_num) (by norm_num)
    (fun u hu ↦ by linarith [hu.2]) (fun u hu ↦ by linarith [hu.1])
    (continuous_const.sub continuous_id) (fun _ _ _ _ huv ↦ by linarith)
  have hstep : P.step = 1 := by rw [FuzzyPartition.step_def]; norm_num
  have hint1 : (∫ u in (0 : ℝ)..1, P.basis ⟨1, by norm_num⟩ u) = 1 / 2 := by
    have hcongr : Set.EqOn (P.basis ⟨1, by norm_num⟩) (fun u : ℝ ↦ u)
        (Set.uIcc (0 : ℝ) 1) := fun u hu ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hu
      simp only [P, twoNodePartition, hu, one_ne_zero, ↓reduceIte]; ring
    rw [intervalIntegral.integral_congr hcongr, integral_id]; norm_num
  have hpair := P.integral_pair_add_eq_step ⟨0, by norm_num⟩ (by norm_num)
  have hn0 : P.nodes ⟨0, by norm_num⟩ = 0 := by dsimp [P, twoNodePartition]; norm_num
  have hn1 : P.nodes ⟨1, by norm_num⟩ = 1 := by dsimp [P, twoNodePartition]; norm_num
  rw [hn0, hn1, hstep, hint1] at hpair
  exact ⟨P, hstep, by linarith, hint1⟩

/-- Sharpness witness for `m = 2`: on `[0, 1]` with `m = 2` nodes, the quadratic partition
`P₀(u) = (1 - u)^2`, `P₁(u) = 1 - (1 - u)^2` forms a valid `UniformFuzzyPartition 0 1 2` with
`P.step = 1`, yet `∫ u in 0..1, P.basis ⟨0, _⟩ u = 1 / 3 ≠ 1 / 2 = P.step / 2`, proving that
the hypothesis `3 ≤ m` in `UniformFuzzyPartition.integral_basis_zero` is essential. -/
theorem uniformFuzzyPartition_sharpness_two_nodes :
    ∃ P : UniformFuzzyPartition 0 1 2,
      P.step = 1 ∧ (∫ u in (0 : ℝ)..1, P.basis ⟨0, by norm_num⟩ u) = 1 / 3 := by
  let P := twoNodePartition (fun u ↦ (1 - u) ^ 2) (by norm_num) (by norm_num)
    (fun u _ ↦ sq_nonneg (1 - u)) (fun u hu ↦ by nlinarith [hu.1, hu.2])
    ((continuous_const.sub continuous_id).pow 2)
    (fun u hu v hv huv ↦ by
      dsimp only
      linarith [mul_pos (by linarith : 0 < v - u)
        (by linarith [hu.2, hv.2] : 0 < (1 - u) + (1 - v))])
  refine ⟨P, by rw [FuzzyPartition.step_def]; norm_num, ?_⟩
  have hcongr : Set.EqOn (P.basis ⟨0, by norm_num⟩) (fun u : ℝ ↦ (1 - u) ^ 2)
      (Set.uIcc (0 : ℝ) 1) := fun u hu ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hu
    simp only [P, twoNodePartition, hu, ↓reduceIte]
  have hcomp := intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t ^ 2) (1 : ℝ)
    (a := (0 : ℝ)) (b := 1)
  simp only [sub_zero, sub_self] at hcomp
  rw [intervalIntegral.integral_congr hcongr, hcomp, integral_pow]; norm_num

end Witnesses

end NumericalAnalysis
