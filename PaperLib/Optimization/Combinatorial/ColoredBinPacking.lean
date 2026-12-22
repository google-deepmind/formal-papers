/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Enumerative.AlternatingColorPerm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Colored Bin Packing Problem and Kantorovich–Gilmore–Gomory Relaxation

Canonical combinatorial optimization formulation of the Colored Bin Packing Problem (CBPP) and its
set-partition integer/linear programming formulation:

1. **Instances, patterns, and feasible packings (`Optimization.CBPPInstance`, `IsPattern`,
   `Optimization.CBPPPacking`)**: finite item universe `ι : Type*` with positive weights
   `0 < w i ≤ W` and colors `c i : κ`, feasible patterns satisfying capacity and non-adjacent color
   permutations (`Finset.HasNonAdjColorPerm`), and ordered bin lists `bins : List (Finset ι)`
   forming a partition of `Finset.univ` into nonempty valid patterns (`CBPPPacking.nodup`,
   `CBPPPacking.length_le_card`, `CBPPPacking.sum_weights_eq`).
2. **Continuous lower bound (`CBPPInstance.l1Bound`)**: `L₁ = ⌈(∑ i, w i) / W⌉`, together with
   its validity for every feasible packing (`CBPPInstance.l1Bound_le_length`).
3. **Kantorovich–Gilmore–Gomory (KGG) formulation (`Optimization.IsKggRelaxSol`,
   `Optimization.IsKggIntegralSol`, `Optimization.kggObj`)**: LP relaxation and 0-1 integer
   program over all valid patterns, exact correspondence with `CBPPPacking`, and the lower bound
   `∑ w_i / W ≤ kggObj lam` (`l1Bound_le_kggRelax`).
4. **Non-vacuity and color-separation witness**: a `Fin 2` instance with `L₁ = 1` where every
   feasible CBPP packing requires `2` bins (`cbpp_fin2_witness`).

## Main declarations

- `Optimization.CBPPInstance`, `Optimization.CBPPInstance.IsPattern`,
  `Optimization.CBPPInstance.isPattern_iff`, `Optimization.CBPPPacking`,
  `Optimization.CBPPPacking.nodup`, `Optimization.CBPPPacking.length_le_card`,
  `Optimization.CBPPPacking.sum_weights_eq`.
- `Optimization.CBPPInstance.l1Bound`, `Optimization.CBPPInstance.l1Bound_le_length`.
- `Optimization.CBPPInstance.patternFinset`, `Optimization.IsKggRelaxSol`,
  `Optimization.IsKggIntegralSol`, `Optimization.kggObj`,
  `Optimization.CBPPPacking.toKggIntegralSol`, `Optimization.IsKggIntegralSol.toPacking`,
  `Optimization.sum_weights_div_capacity_le_kggObj`, `Optimization.l1Bound_le_kggRelax`.
- `Optimization.cbpp_fin2_witness`.

## References

* Renan F. F. da Silva, Yulle G. F. Borges, Rafael C. S. Schouery, *Fast Neighborhood Search
  Heuristics for the Colored Bin Packing Problem*, arXiv:2310.04471 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace Optimization

section FoldrAux

variable {ι : Type*}

private lemma mem_foldr_union_iff [DecidableEq ι] (x : ι) :
    ∀ L : List (Finset ι), x ∈ L.foldr (fun A B : Finset ι ↦ A ∪ B) ∅ ↔ ∃ B ∈ L, x ∈ B
  | [] => by simp
  | B :: L' => by
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp,
      mem_foldr_union_iff x L']

private lemma disjoint_foldr_union [DecidableEq ι] {B : Finset ι} {L : List (Finset ι)}
    (h : ∀ C ∈ L, Disjoint B C) : Disjoint B (L.foldr (fun A C : Finset ι ↦ A ∪ C) ∅) := by
  rw [Finset.disjoint_left]
  intro x hxB hxU
  rw [mem_foldr_union_iff] at hxU
  rcases hxU with ⟨C, hC, hxC⟩
  exact Finset.disjoint_left.mp (h C hC) hxB hxC

private lemma sum_weights_foldr_union [DecidableEq ι] (w : ι → ℝ) :
    ∀ L : List (Finset ι), L.Pairwise Disjoint →
      (L.map fun B ↦ ∑ i ∈ B, w i).sum =
        ∑ i ∈ L.foldr (fun A B : Finset ι ↦ A ∪ B) ∅, w i
  | [], _ => by simp
  | B :: L', hpair => by
    rw [List.pairwise_cons] at hpair
    have hdisj := disjoint_foldr_union hpair.1
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [sum_weights_foldr_union w L' hpair.2, Finset.sum_union hdisj]

private lemma card_foldr_union [DecidableEq ι] :
    ∀ L : List (Finset ι), L.Pairwise Disjoint → (∀ B ∈ L, B.Nonempty) →
      L.length ≤ (L.foldr (fun A B : Finset ι ↦ A ∪ B) ∅).card
  | [], _, _ => by simp
  | B :: L', hpair, hne => by
    rw [List.pairwise_cons] at hpair
    have hdisj := disjoint_foldr_union hpair.1
    have ih := card_foldr_union L' hpair.2 (fun C hC ↦ hne C (List.mem_cons_of_mem B hC))
    have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr (hne B List.mem_cons_self)
    simp only [List.length_cons, List.foldr_cons]
    rw [Finset.card_union_of_disjoint hdisj]
    omega

end FoldrAux

section CBPP

/-- An instance of the Colored Bin Packing Problem (CBPP) over finite item type `ι` and color
type `κ`, with bin capacity `0 < capacity`, positive weights `0 < weight i ≤ capacity`, and item
colors `color : ι → κ`. -/
structure CBPPInstance (ι κ : Type*) [Fintype ι] where
  /-- Common bin capacity `W > 0`. -/
  capacity : ℝ
  /-- Strict positivity of the bin capacity. -/
  hcap : 0 < capacity
  /-- Item weight function `w`. -/
  weight : ι → ℝ
  /-- Strict positivity of every item weight. -/
  hweight_pos : ∀ i, 0 < weight i
  /-- Every item fits in an empty bin (`w_i ≤ W`). -/
  hweight_le : ∀ i, weight i ≤ capacity
  /-- Item color assignment `c`. -/
  color : ι → κ

namespace CBPPInstance

variable {ι κ : Type*} [Fintype ι]

/-- A subset `B : Finset ι` is a valid *pattern* if its total weight is at most `inst.capacity`
and its items admit a non-adjacent coloring permutation. -/
@[expose] def IsPattern (inst : CBPPInstance ι κ) (B : Finset ι) : Prop :=
  ∑ i ∈ B, inst.weight i ≤ inst.capacity ∧ B.HasNonAdjColorPerm inst.color

/-- Definitional characterization of `CBPPInstance.IsPattern`. -/
@[grind =]
theorem isPattern_iff (inst : CBPPInstance ι κ) (B : Finset ι) :
    inst.IsPattern B ↔
      ∑ i ∈ B, inst.weight i ≤ inst.capacity ∧ B.HasNonAdjColorPerm inst.color :=
  Iff.rfl

/-- Every singleton `{i}` is a valid CBPP pattern. -/
@[simp]
theorem isPattern_singleton (inst : CBPPInstance ι κ) (i : ι) : inst.IsPattern {i} := by
  simp [isPattern_iff, inst.hweight_le i]

/-- The empty subset `∅` is a valid CBPP pattern. -/
@[simp]
theorem isPattern_empty (inst : CBPPInstance ι κ) : inst.IsPattern ∅ := by
  simp [isPattern_iff, inst.hcap.le]

/-- Residual capacity `W - ∑_{j ∈ B} w_j` of a subset `B`. -/
@[expose] noncomputable def resCap (inst : CBPPInstance ι κ) (B : Finset ι) : ℝ :=
  inst.capacity - ∑ i ∈ B, inst.weight i

/-- Definitional formula for `CBPPInstance.resCap`. -/
theorem resCap_def (inst : CBPPInstance ι κ) (B : Finset ι) :
    inst.resCap B = inst.capacity - ∑ i ∈ B, inst.weight i :=
  rfl

/-- Evaluation of `CBPPInstance.resCap`. -/
@[simp, grind =]
theorem resCap_apply (inst : CBPPInstance ι κ) (B : Finset ι) :
    inst.resCap B = inst.capacity - ∑ i ∈ B, inst.weight i :=
  rfl

/-- A pattern has nonnegative residual capacity. -/
theorem resCap_nonneg_of_isPattern {inst : CBPPInstance ι κ} {B : Finset ι}
    (hB : inst.IsPattern B) : 0 ≤ inst.resCap B :=
  sub_nonneg.mpr hB.1

/-- Continuous bin lower bound `L₁ = ⌈(∑_{i ∈ I} w_i) / W⌉`. -/
@[expose] noncomputable def l1Bound (inst : CBPPInstance ι κ) : ℕ :=
  Nat.ceil ((∑ i : ι, inst.weight i) / inst.capacity)

/-- Definitional formula for `CBPPInstance.l1Bound`. -/
theorem l1Bound_def (inst : CBPPInstance ι κ) :
    inst.l1Bound = Nat.ceil ((∑ i : ι, inst.weight i) / inst.capacity) :=
  rfl

end CBPPInstance

/-- A feasible ordered packing for `inst : CBPPInstance ι κ`: a list of nonempty pairwise
disjoint patterns covering every item in `ι`. -/
structure CBPPPacking {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ) where
  /-- Ordered list of used bins `B₁, …, B_k`. -/
  bins : List (Finset ι)
  /-- Every used bin is nonempty. -/
  nonempty : ∀ B ∈ bins, B.Nonempty
  /-- Bins are pairwise disjoint. -/
  pairwiseDisjoint : bins.Pairwise Disjoint
  /-- Every item belongs to some bin. -/
  cover : ∀ i : ι, ∃ B ∈ bins, i ∈ B
  /-- Every bin satisfies the capacity and color constraints. -/
  valid : ∀ B ∈ bins, inst.IsPattern B

namespace CBPPPacking

variable {ι κ : Type*} [Fintype ι] {inst : CBPPInstance ι κ}

@[ext]
theorem ext {S₁ S₂ : CBPPPacking inst} (h : S₁.bins = S₂.bins) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]; exact h

/-- Because bins are nonempty and pairwise disjoint, no bin appears twice in `S.bins`. -/
theorem nodup (S : CBPPPacking inst) : S.bins.Nodup := by
  refine List.pairwise_iff_forall_sublist.mpr ?_
  intro a b hab heq
  have hdisj : Disjoint a b := List.pairwise_iff_forall_sublist.mp S.pairwiseDisjoint hab
  have ha_mem : a ∈ S.bins := hab.mem (by simp)
  obtain ⟨x, hx⟩ := S.nonempty a ha_mem
  have hx' : x ∈ b := heq ▸ hx
  exact Finset.disjoint_left.mp hdisj hx hx'

/-- Every item belongs to a unique bin in `S.bins`. -/
theorem eq_of_mem_bins {S : CBPPPacking inst} {B₁ B₂ : Finset ι} {i : ι}
    (hB₁ : B₁ ∈ S.bins) (hB₂ : B₂ ∈ S.bins) (hi₁ : i ∈ B₁) (hi₂ : i ∈ B₂) : B₁ = B₂ := by
  by_contra hne
  have hdisj : Disjoint B₁ B₂ := S.pairwiseDisjoint.forall hB₁ hB₂ hne
  exact Finset.disjoint_left.mp hdisj hi₁ hi₂

private lemma foldr_union_eq_univ [DecidableEq ι] (S : CBPPPacking inst) :
    S.bins.foldr (fun A B : Finset ι ↦ A ∪ B) ∅ = Finset.univ := by
  ext i
  simp only [Finset.mem_univ, iff_true]
  rw [mem_foldr_union_iff]
  exact S.cover i

/-- Any feasible CBPP packing uses at most `Fintype.card ι` bins. -/
theorem length_le_card (S : CBPPPacking inst) : S.bins.length ≤ Fintype.card ι := by
  classical
  calc
    S.bins.length ≤ (S.bins.foldr (fun A B : Finset ι ↦ A ∪ B) ∅).card :=
      card_foldr_union S.bins S.pairwiseDisjoint S.nonempty
    _ = (Finset.univ : Finset ι).card := by rw [foldr_union_eq_univ S]
    _ = Fintype.card ι := Finset.card_univ

/-- Total item weight across all bins of a feasible packing equals `∑ i : ι, inst.weight i`. -/
theorem sum_weights_eq (S : CBPPPacking inst) :
    (S.bins.map fun B ↦ ∑ i ∈ B, inst.weight i).sum = ∑ i : ι, inst.weight i := by
  classical
  rw [sum_weights_foldr_union inst.weight S.bins S.pairwiseDisjoint, foldr_union_eq_univ S]

end CBPPPacking

private lemma list_sum_weights_le {ι : Type*} (w : ι → ℝ) (W : ℝ) :
    ∀ L : List (Finset ι), (∀ B ∈ L, ∑ i ∈ B, w i ≤ W) →
      (L.map fun B ↦ ∑ i ∈ B, w i).sum ≤ (L.map fun _ ↦ W).sum
  | [], _ => by simp
  | B :: L', hL => by
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hL B List.mem_cons_self)
      (list_sum_weights_le w W L' fun C hC ↦ hL C (List.mem_cons_of_mem B hC))

/-- Continuous lower bound `L₁` is at most the number of bins of every feasible packing. -/
theorem CBPPInstance.l1Bound_le_length {ι κ : Type*} [Fintype ι] {inst : CBPPInstance ι κ}
    (S : CBPPPacking inst) : inst.l1Bound ≤ S.bins.length := by
  rw [CBPPInstance.l1Bound_def, Nat.ceil_le]
  rw [div_le_iff₀ inst.hcap]
  rw [← S.sum_weights_eq]
  have hlen : (S.bins.length : ℝ) * inst.capacity =
      (S.bins.map fun _ ↦ inst.capacity).sum := by
    simp
  rw [hlen]
  exact list_sum_weights_le inst.weight inst.capacity S.bins fun B hB ↦ (S.valid B hB).1

section KGGFormulation

variable {ι κ : Type*} [Fintype ι]

/-- Finite set `𝒫` of all valid CBPP patterns for `inst`. -/
@[expose] noncomputable def CBPPInstance.patternFinset (inst : CBPPInstance ι κ) :
    Finset (Finset ι) := by
  classical
  exact (Finset.univ : Finset ι).powerset.filter fun B ↦ inst.IsPattern B

/-- Membership characterization for `inst.patternFinset`. -/
@[simp, grind =]
theorem CBPPInstance.mem_patternFinset {inst : CBPPInstance ι κ} {B : Finset ι} :
    B ∈ inst.patternFinset ↔ inst.IsPattern B := by
  classical
  unfold CBPPInstance.patternFinset
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]

/-- Objective value `∑_{p ∈ 𝒫} λ_p` of a pattern assignment `lam : Finset ι → ℝ`. -/
@[expose] noncomputable def kggObj (inst : CBPPInstance ι κ) (lam : Finset ι → ℝ) : ℝ :=
  ∑ B ∈ inst.patternFinset, lam B

/-- Definitional formula for `Optimization.kggObj`. -/
theorem kggObj_def (inst : CBPPInstance ι κ) (lam : Finset ι → ℝ) :
    kggObj inst lam = ∑ B ∈ inst.patternFinset, lam B :=
  rfl

/-- Feasibility predicate for the Kantorovich–Gilmore–Gomory linear programming relaxation:
nonnegative pattern weights `lam : Finset ι → ℝ` covering every item `i ∈ ι` with total weight
`∑_{p ∈ 𝒫, i ∈ p} λ_p = 1`. -/
@[expose] def IsKggRelaxSol [DecidableEq ι] (inst : CBPPInstance ι κ)
    (lam : Finset ι → ℝ) : Prop :=
  (∀ B ∈ inst.patternFinset, 0 ≤ lam B) ∧
    ∀ i : ι, (∑ B ∈ inst.patternFinset with i ∈ B, lam B) = 1

/-- Characterization of `Optimization.IsKggRelaxSol`. -/
@[simp, grind =]
theorem isKggRelaxSol_iff [DecidableEq ι] (inst : CBPPInstance ι κ) (lam : Finset ι → ℝ) :
    IsKggRelaxSol inst lam ↔
      (∀ B ∈ inst.patternFinset, 0 ≤ lam B) ∧
        ∀ i : ι, (∑ B ∈ inst.patternFinset with i ∈ B, lam B) = 1 :=
  Iff.rfl

/-- Feasibility predicate for the Kantorovich–Gilmore–Gomory 0-1 set-partition integer program
`(P)`. -/
@[expose] def IsKggIntegralSol [DecidableEq ι] (inst : CBPPInstance ι κ)
    (lam : Finset ι → ℝ) : Prop :=
  IsKggRelaxSol inst lam ∧ ∀ B ∈ inst.patternFinset, lam B = 0 ∨ lam B = 1

/-- Characterization of `Optimization.IsKggIntegralSol`. -/
@[simp, grind =]
theorem isKggIntegralSol_iff [DecidableEq ι] (inst : CBPPInstance ι κ) (lam : Finset ι → ℝ) :
    IsKggIntegralSol inst lam ↔
      IsKggRelaxSol inst lam ∧ ∀ B ∈ inst.patternFinset, lam B = 0 ∨ lam B = 1 :=
  Iff.rfl

/-- Indicator vector `λ_B = 1` iff `B ∈ S.bins` associated with a feasible packing `S`. -/
@[expose] noncomputable def CBPPPacking.toKggVec {inst : CBPPInstance ι κ} (S : CBPPPacking inst) :
    Finset ι → ℝ := by
  classical
  exact fun B ↦ if B ∈ S.bins then 1 else 0

/-- Definitional formula for `CBPPPacking.toKggVec`. -/
theorem CBPPPacking.toKggVec_def {inst : CBPPInstance ι κ} (S : CBPPPacking inst) :
    S.toKggVec = fun B ↦ by classical exact if B ∈ S.bins then 1 else 0 :=
  rfl

/-- Evaluation of `CBPPPacking.toKggVec`. -/
@[simp, grind =]
theorem CBPPPacking.toKggVec_apply [DecidableEq ι] {inst : CBPPInstance ι κ}
    (S : CBPPPacking inst) (B : Finset ι) :
    S.toKggVec B = if B ∈ S.bins then 1 else 0 := by
  classical
  rw [CBPPPacking.toKggVec_def]
  by_cases h : B ∈ S.bins <;> simp [h]

/-- Every feasible packing induces a feasible 0-1 KGG integer solution with matching objective. -/
theorem CBPPPacking.toKggIntegralSol [DecidableEq ι] {inst : CBPPInstance ι κ}
    (S : CBPPPacking inst) :
    IsKggIntegralSol inst S.toKggVec ∧ kggObj inst S.toKggVec = (S.bins.length : ℝ) := by
  classical
  have hsub : S.bins.toFinset ⊆ inst.patternFinset := by
    intro B hB
    rw [List.mem_toFinset] at hB
    exact CBPPInstance.mem_patternFinset.mpr (S.valid B hB)
  refine ⟨⟨⟨fun B _ ↦ by
      rw [CBPPPacking.toKggVec_apply]
      split_ifs <;> norm_num, fun i ↦ ?_⟩,
      fun B _ ↦ by
      rw [CBPPPacking.toKggVec_apply]
      split_ifs <;> simp⟩, ?_⟩
  · obtain ⟨B₀, hB₀_mem, hiB₀⟩ := S.cover i
    have hB₀_pat : B₀ ∈ inst.patternFinset :=
      CBPPInstance.mem_patternFinset.mpr (S.valid B₀ hB₀_mem)
    rw [Finset.sum_filter]
    have hsingle : ∀ B ∈ inst.patternFinset, B ≠ B₀ →
        (if i ∈ B then S.toKggVec B else 0) = 0 := by
      intro B _ hne
      split_ifs with hiB
      · rw [CBPPPacking.toKggVec_apply]
        split_ifs with hBin
        · exact False.elim (hne (S.eq_of_mem_bins hBin hB₀_mem hiB hiB₀))
        · rfl
      · rfl
    rw [Finset.sum_eq_single_of_mem B₀ hB₀_pat hsingle]
    simp [hiB₀, hB₀_mem]
  · rw [kggObj_def]
    have hsum : (∑ B ∈ inst.patternFinset, S.toKggVec B) =
        ∑ _B ∈ S.bins.toFinset, (1 : ℝ) := by
      rw [← Finset.sum_subset hsub (fun B _ hnot ↦ by
        rw [List.mem_toFinset] at hnot
        simp [hnot])]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [List.mem_toFinset] at hB
      simp [hB]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, List.toFinset_card_of_nodup S.nodup]

/-- A feasible 0-1 KGG integer solution `lam` defines a feasible CBPP packing whose bin count is
at most `kggObj inst lam` (and equals `kggObj inst lam` when `lam ∅ = 0`). -/
noncomputable def IsKggIntegralSol.toPacking [DecidableEq ι] {inst : CBPPInstance ι κ}
    {lam : Finset ι → ℝ} (hlam : IsKggIntegralSol inst lam) : CBPPPacking inst := by
  classical
  let used : Finset (Finset ι) := inst.patternFinset.filter fun B ↦ lam B = 1 ∧ B.Nonempty
  have hused_mem : ∀ B, B ∈ used ↔ B ∈ inst.patternFinset ∧ lam B = 1 ∧ B.Nonempty := by
    intro B; simp [used]
  refine
    { bins := used.toList
      nonempty := fun B hB ↦ by
        rw [Finset.mem_toList, hused_mem] at hB
        exact hB.2.2
      pairwiseDisjoint := by
        rw [List.pairwise_iff_forall_sublist]
        intro A B hsub
        have hA_mem : A ∈ used.toList := hsub.mem (by simp)
        have hB_mem : B ∈ used.toList := hsub.mem (by simp)
        have hne : A ≠ B := by
          have hnodup : used.toList.Nodup := Finset.nodup_toList used
          intro heq
          subst heq
          have hdup : ¬ [A, A].Nodup := by simp
          exact hdup (hnodup.sublist hsub)
        rw [Finset.mem_toList, hused_mem] at hA_mem hB_mem
        rw [Finset.disjoint_left]
        intro i hiA hiB
        have hcov := hlam.1.2 i
        let filt := inst.patternFinset.filter (fun C ↦ i ∈ C)
        have hA_filt : A ∈ filt := Finset.mem_filter.mpr ⟨hA_mem.1, hiA⟩
        have hB_filt : B ∈ filt := Finset.mem_filter.mpr ⟨hB_mem.1, hiB⟩
        have hle : lam A + lam B ≤ ∑ C ∈ filt, lam C := by
          have hsub2 : ({A, B} : Finset (Finset ι)) ⊆ filt := by
            intro C hC
            rcases Finset.mem_insert.mp hC with rfl | hCB
            · exact hA_filt
            · rw [Finset.mem_singleton] at hCB; subst hCB; exact hB_filt
          have hsum2 : (∑ C ∈ ({A, B} : Finset (Finset ι)), lam C) = lam A + lam B := by
            rw [Finset.sum_pair hne]
          rw [← hsum2]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun C hC _ ↦
            hlam.1.1 C (Finset.mem_filter.mp hC).1
        rw [hA_mem.2.1, hB_mem.2.1] at hle
        rw [hcov] at hle
        linarith
      cover := fun i ↦ by
        have hcov := hlam.1.2 i
        by_contra hnone
        push Not at hnone
        have hzero : (∑ B ∈ inst.patternFinset with i ∈ B, lam B) = 0 := by
          refine Finset.sum_eq_zero fun B hB ↦ ?_
          rw [Finset.mem_filter] at hB
          rcases hlam.2 B hB.1 with h0 | h1
          · exact h0
          · exfalso
            exact hnone B (Finset.mem_toList.mpr ((hused_mem B).mpr ⟨hB.1, h1, ⟨i, hB.2⟩⟩)) hB.2
        rw [hzero] at hcov
        norm_num at hcov
      valid := fun B hB ↦ by
        rw [Finset.mem_toList, hused_mem] at hB
        exact CBPPInstance.mem_patternFinset.mp hB.1 }

/-- Membership characterization for bins of `IsKggIntegralSol.toPacking`. -/
@[simp]
theorem IsKggIntegralSol.mem_toPacking_bins_iff [DecidableEq ι] {inst : CBPPInstance ι κ}
    {lam : Finset ι → ℝ} (hlam : IsKggIntegralSol inst lam) {B : Finset ι} :
    B ∈ hlam.toPacking.bins ↔ B ∈ inst.patternFinset ∧ lam B = 1 ∧ B.Nonempty := by
  classical
  change B ∈ (inst.patternFinset.filter fun B ↦ lam B = 1 ∧ B.Nonempty).toList ↔ _
  simp

/-- Number of bins of `IsKggIntegralSol.toPacking` equals `kggObj inst lam` whenever
`lam ∅ = 0`. -/
theorem IsKggIntegralSol.toPacking_length [DecidableEq ι] {inst : CBPPInstance ι κ}
    {lam : Finset ι → ℝ} (hlam : IsKggIntegralSol inst lam) (hempty : lam ∅ = 0) :
    ((hlam.toPacking).bins.length : ℝ) = kggObj inst lam := by
  classical
  have hsub :
      (inst.patternFinset.filter fun B ↦ lam B = 1 ∧ B.Nonempty) ⊆ inst.patternFinset :=
    Finset.filter_subset _ _
  change ((inst.patternFinset.filter fun B ↦ lam B = 1 ∧ B.Nonempty).toList.length : ℝ) =
    ∑ B ∈ inst.patternFinset, lam B
  rw [Finset.length_toList]
  have hcard :
      ((inst.patternFinset.filter fun B ↦ lam B = 1 ∧ B.Nonempty).card : ℝ) =
        ∑ _B ∈ inst.patternFinset.filter (fun B ↦ lam B = 1 ∧ B.Nonempty), (1 : ℝ) := by
    simp
  rw [hcard, ← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun B hB ↦ ?_
    exact (Finset.mem_filter.mp hB).2.1.symm
  · intro B hB hnot
    rw [Finset.mem_filter, not_and, not_and] at hnot
    rcases hlam.2 B hB with h0 | h1
    · exact h0
    · have hne : ¬ B.Nonempty := hnot hB h1
      rw [Finset.not_nonempty_iff_eq_empty.mp hne] at h1
      linarith [hempty]

/-- Every feasible KGG LP relaxation solution `lam` satisfies `(∑ i, w_i) / W ≤ kggObj inst lam`. -/
theorem sum_weights_div_capacity_le_kggObj [DecidableEq ι] {inst : CBPPInstance ι κ}
    {lam : Finset ι → ℝ} (hlam : IsKggRelaxSol inst lam) :
    (∑ i : ι, inst.weight i) / inst.capacity ≤ kggObj inst lam := by
  classical
  rw [div_le_iff₀ inst.hcap, kggObj_def, Finset.sum_mul]
  have hstep1 : (∑ i : ι, inst.weight i) =
      ∑ i : ι, ∑ B ∈ inst.patternFinset with i ∈ B, inst.weight i * lam B := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, hlam.2 i, mul_one]
  have hstep2 :
      (∑ i : ι, ∑ B ∈ inst.patternFinset with i ∈ B, inst.weight i * lam B) =
        ∑ B ∈ inst.patternFinset, lam B * ∑ i ∈ B, inst.weight i := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [Finset.mul_sum]
    have hsplit : (∑ i : ι, if i ∈ B then inst.weight i * lam B else 0) =
        ∑ i ∈ B, inst.weight i * lam B := by
      simp [Finset.sum_ite_mem]
    rw [hsplit]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hstep1, hstep2]
  refine Finset.sum_le_sum fun B hB ↦ ?_
  have hpat := CBPPInstance.mem_patternFinset.mp hB
  exact mul_le_mul_of_nonneg_left hpat.1 (hlam.1 B hB)

/-- Every feasible KGG LP relaxation solution `lam` satisfies `inst.l1Bound ≤ ⌈kggObj inst lam⌉`. -/
theorem l1Bound_le_kggRelax [DecidableEq ι] {inst : CBPPInstance ι κ} {lam : Finset ι → ℝ}
    (hlam : IsKggRelaxSol inst lam) : inst.l1Bound ≤ Nat.ceil (kggObj inst lam) := by
  rw [CBPPInstance.l1Bound_def, Nat.ceil_le]
  exact le_trans (sum_weights_div_capacity_le_kggObj hlam) (Nat.le_ceil _)

end KGGFormulation

/-! ### Non-vacuity and color-separation witness -/

/-- Explicit `Fin 2` witness: two items of weight `3` and color `0` in bins of capacity `10`
satisfy `l1Bound = 1`, yet every feasible CBPP packing requires `2` bins because same-colored
items cannot share a 2-item bin. -/
theorem cbpp_fin2_witness :
    let inst : CBPPInstance (Fin 2) ℕ :=
      { capacity := 10
        hcap := by norm_num
        weight := fun _ ↦ 3
        hweight_pos := fun _ ↦ by norm_num
        hweight_le := fun _ ↦ by norm_num
        color := fun _ ↦ 0 }
    inst.l1Bound = 1 ∧
      (∃ S : CBPPPacking inst, S.bins.length = 2) ∧
      (∀ S : CBPPPacking inst, 2 ≤ S.bins.length) := by
  dsimp only
  let inst : CBPPInstance (Fin 2) ℕ :=
    { capacity := 10
      hcap := by norm_num
      weight := fun _ ↦ 3
      hweight_pos := fun _ ↦ by norm_num
      hweight_le := fun _ ↦ by norm_num
      color := fun _ ↦ 0 }
  refine ⟨?_, ?_, ?_⟩
  · rw [CBPPInstance.l1Bound_def]
    have hsum : ((∑ _ : Fin 2, (3 : ℝ)) / 10) = 6 / 10 := by norm_num
    rw [hsum]
    apply le_antisymm
    · exact Nat.ceil_le.mpr (by norm_num)
    · exact Nat.one_le_iff_ne_zero.mpr fun h ↦ by
        rw [Nat.ceil_eq_zero] at h
        norm_num at h
  · refine ⟨
      { bins := [{0}, {1}]
        nonempty := fun B hB ↦ by
          rcases List.mem_cons.mp hB with rfl | hB'
          · exact ⟨0, by simp⟩
          · rw [List.mem_singleton] at hB'; subst hB'; exact ⟨1, by simp⟩
        pairwiseDisjoint := by
          rw [List.pairwise_cons]
          refine ⟨fun B hB ↦ ?_, List.pairwise_singleton _ _⟩
          rw [List.mem_singleton] at hB
          subst hB
          decide
        cover := fun i ↦ by
          fin_cases i
          · exact ⟨{0}, List.mem_cons_self, by simp⟩
          · exact ⟨{1}, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
        valid := fun B hB ↦ by
          rcases List.mem_cons.mp hB with rfl | hB'
          · exact CBPPInstance.isPattern_singleton inst 0
          · rw [List.mem_singleton] at hB'; subst hB'
            exact CBPPInstance.isPattern_singleton inst 1 }, rfl⟩
  · intro S
    by_contra hlt
    have hle1 : S.bins.length ≤ 1 := by omega
    have hpos : 1 ≤ S.bins.length := by
      obtain ⟨B, hB, _⟩ := S.cover 0
      exact List.length_pos_of_mem hB
    have hlen1 : S.bins.length = 1 := by omega
    obtain ⟨B₀, hB₀⟩ := List.length_eq_one_iff.mp hlen1
    have h0 : (0 : Fin 2) ∈ B₀ := by
      obtain ⟨B, hB, hi⟩ := S.cover 0
      rw [hB₀, List.mem_singleton] at hB
      exact hB ▸ hi
    have h1 : (1 : Fin 2) ∈ B₀ := by
      obtain ⟨B, hB, hi⟩ := S.cover 1
      rw [hB₀, List.mem_singleton] at hB
      exact hB ▸ hi
    have hpat : inst.IsPattern B₀ := S.valid B₀ (by rw [hB₀]; exact List.mem_singleton.mpr rfl)
    have hcol : B₀.HasNonAdjColorPerm inst.color := hpat.2
    rw [Finset.hasNonAdjColorPerm_iff] at hcol
    have h0_col := hcol 0
    have huniv : B₀ = Finset.univ := by
      ext x; fin_cases x <;> simp [h0, h1]
    rw [huniv] at h0_col
    simp only [inst] at h0_col
    have : 2 * ((Finset.univ : Finset (Fin 2)).filter fun _ : Fin 2 ↦ (0 : ℕ) = 0).card ≤
        (Finset.univ : Finset (Fin 2)).card + 1 := h0_col
    have hcard : ((Finset.univ : Finset (Fin 2)).filter fun _ : Fin 2 ↦ (0 : ℕ) = 0).card = 2 := by
      decide
    rw [hcard, Finset.card_fin] at this
    omega

end CBPP

end Optimization
