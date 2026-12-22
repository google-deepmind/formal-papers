module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Uniform Parallel-Machine Makespan Scheduling

Foundational theory for deterministic uniform parallel-machine makespan scheduling
($Q \mid \mid C_{\max}$), where a finite set of jobs `J` with processing times `p : J → ℝ` is
assigned to a nonempty finite set of parallel machines `M` running at speeds `v : M → ℝ` via a
job-to-machine allocation `φ : J → M`. Machine `i` incurs load
`uniformMachineLoad v p φ i = (∑_{φ(j) = i} p j) / v i`, and the schedule makespan is
`uniformMakespan v p φ = max_{i ∈ M} uniformMachineLoad v p φ i`.

## Main declarations

- **Machine load & makespan**: `Scheduling.uniformMachineLoad`,
  `Scheduling.uniformMachineLoad_def`, `Scheduling.uniformMachineLoad_apply`,
  `Scheduling.uniformMachineLoad_eq_filter`, `Scheduling.uniformMachineLoad_nonneg`,
  `Scheduling.sum_mul_uniformMachineLoad`, `Scheduling.uniformMakespan`,
  `Scheduling.uniformMakespan_def`, `Scheduling.uniformMakespan_apply`,
  `Scheduling.uniformMachineLoad_le_uniformMakespan`, `Scheduling.uniformMakespan_le_iff`,
  `Scheduling.lt_uniformMakespan_iff`, `Scheduling.uniformMakespan_nonneg`,
  `Scheduling.uniformMakespan_eq_zero_of_isEmpty`, `Scheduling.uniformMakespan_mono_proc`,
  `Scheduling.uniformMakespan_antitone_speed`, and `Scheduling.uniformMakespan_congr`.
- **Optimal allocation & optimal makespan**: `Scheduling.IsOptimalUniformAlloc`,
  `Scheduling.isOptimalUniformAlloc_def`, `Scheduling.isOptimalUniformAlloc_iff`,
  `Scheduling.IsOptimalUniformAlloc.le`, `Scheduling.exists_isOptimalUniformAlloc`,
  `Scheduling.optimalUniformMakespan`, `Scheduling.optimalUniformMakespan_def`,
  `Scheduling.optimalUniformMakespan_le`, `Scheduling.le_optimalUniformMakespan_iff`,
  `Scheduling.IsOptimalUniformAlloc.uniformMakespan_eq`,
  `Scheduling.exists_uniformMakespan_eq_optimalUniformMakespan`,
  `Scheduling.optimalUniformMakespan_nonneg`, `Scheduling.optimalUniformMakespan_mono_proc`, and
  `Scheduling.optimalUniformMakespan_antitone_speed`.
- **Total-work lower bound & single-job exchange upper bound**:
  `Scheduling.sum_div_sum_le_uniformMakespan`, `Scheduling.sum_div_sum_le_optimalUniformMakespan`,
  `Scheduling.exists_uniformMakespan_le_sum_div_sum_add`, and
  `Scheduling.optimalUniformMakespan_le_sum_div_sum_add`.
- **Identical-job & uniform-bound inequalities**: `Scheduling.ceilDiv_mul_le_uniformMakespan`,
  `Scheduling.card_div_card_mul_le_optimalUniformMakespan`,
  `Scheduling.exists_uniformMakespan_le_ceilDiv_mul`,
  `Scheduling.optimalUniformMakespan_le_ceilDiv_mul`,
  `Scheduling.optimalUniformMakespan_le_card_div_card_add_one_mul`, and
  `Scheduling.optimalUniformMakespan_const`.
- **Active non-vacuity, sharpness & non-monotonicity witnesses**:
  `Scheduling.exists_heterogeneous_optimalUniformMakespan_eq_three`,
  `Scheduling.exists_single_job_exchange_gap_sharp`, and
  `Scheduling.exists_total_load_lt_and_optimalUniformMakespan_gt`.

## References

* Daiki Suruga, *A probabilistic analysis on general probabilistic scheduling problems*,
  arXiv:2401.15677 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Scheduling

/-! ### Machine load and makespan -/

section LoadAndMakespan

/-- Load `(∑_{φ(j) = i} p j) / v i` of machine `i` under machine speeds `v`, job processing times
`p`, and job-to-machine assignment `φ`. -/
noncomputable def uniformMachineLoad {M J : Type*} [Fintype J] (v : M → ℝ) (p : J → ℝ)
    (φ : J → M) (i : M) : ℝ :=
  (∑ j ∈ @Finset.filter J (fun j ↦ φ j = i) (Classical.decPred _) Finset.univ, p j) / v i

lemma uniformMachineLoad_def {M J : Type*} [Fintype J] (v : M → ℝ) (p : J → ℝ) (φ : J → M)
    (i : M) :
    uniformMachineLoad v p φ i =
      (∑ j ∈ @Finset.filter J (fun j ↦ φ j = i) (Classical.decPred _) Finset.univ, p j) / v i :=
  rfl

@[simp, grind =] lemma uniformMachineLoad_apply {M J : Type*} [Fintype J] (v : M → ℝ) (p : J → ℝ)
    (φ : J → M) (i : M) :
    uniformMachineLoad v p φ i =
      (∑ j ∈ @Finset.filter J (fun j ↦ φ j = i) (Classical.decPred _) Finset.univ, p j) / v i :=
  rfl

/-- Rewrites `uniformMachineLoad` using any available `DecidableEq M` instance. -/
theorem uniformMachineLoad_eq_filter {M J : Type*} [DecidableEq M] [Fintype J] (v : M → ℝ)
    (p : J → ℝ) (φ : J → M) (i : M) :
    uniformMachineLoad v p φ i = (∑ j ∈ Finset.univ.filter (fun j ↦ φ j = i), p j) / v i := by
  rw [uniformMachineLoad_def]
  congr 1
  exact Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ ↦ rfl

/-- Machine load is nonnegative when machine speeds and job processing times are nonnegative. -/
theorem uniformMachineLoad_nonneg {M J : Type*} [Fintype J] {v : M → ℝ} (hv : ∀ i, 0 ≤ v i)
    {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) (φ : J → M) (i : M) :
    0 ≤ uniformMachineLoad v p φ i :=
  div_nonneg (Finset.sum_nonneg fun j _ ↦ hp j) (hv i)

/-- Speed-weighted work conservation: when all machine speeds are nonzero, summing `v i * load i`
over all machines recovers the total processing time `∑ j, p j`. -/
theorem sum_mul_uniformMachineLoad {M J : Type*} [Fintype M] [Fintype J] {v : M → ℝ}
    (hv : ∀ i, v i ≠ 0) (p : J → ℝ) (φ : J → M) :
    ∑ i, v i * uniformMachineLoad v p φ i = ∑ j, p j := by
  classical
  have hterm : ∀ i : M, v i * uniformMachineLoad v p φ i =
      ∑ j ∈ Finset.univ.filter (fun j ↦ φ j = i), p j := fun i ↦ by
    rw [uniformMachineLoad_eq_filter, mul_div_cancel₀ _ (hv i)]
  simp_rw [hterm]
  exact Finset.sum_fiberwise Finset.univ φ p

/-- Makespan `max_{i ∈ M} uniformMachineLoad v p φ i` of job-to-machine assignment `φ` on
nonempty finite uniform parallel machines `M`. -/
noncomputable def uniformMakespan {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    (v : M → ℝ) (p : J → ℝ) (φ : J → M) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (uniformMachineLoad v p φ)

lemma uniformMakespan_def {M J : Type*} [Fintype M] [Nonempty M] [Fintype J] (v : M → ℝ)
    (p : J → ℝ) (φ : J → M) :
    uniformMakespan v p φ = Finset.univ.sup' Finset.univ_nonempty (uniformMachineLoad v p φ) :=
  rfl

@[simp, grind =] lemma uniformMakespan_apply {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    (v : M → ℝ) (p : J → ℝ) (φ : J → M) :
    uniformMakespan v p φ = Finset.univ.sup' Finset.univ_nonempty (uniformMachineLoad v p φ) :=
  rfl

/-- The load of every machine is bounded above by the makespan. -/
theorem uniformMachineLoad_le_uniformMakespan {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    (v : M → ℝ) (p : J → ℝ) (φ : J → M) (i : M) :
    uniformMachineLoad v p φ i ≤ uniformMakespan v p φ :=
  Finset.le_sup' (uniformMachineLoad v p φ) (Finset.mem_univ i)

/-- The makespan is at most `B` if and only if every machine has load at most `B`. -/
theorem uniformMakespan_le_iff {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    (v : M → ℝ) (p : J → ℝ) (φ : J → M) (B : ℝ) :
    uniformMakespan v p φ ≤ B ↔ ∀ i, uniformMachineLoad v p φ i ≤ B := by
  rw [uniformMakespan_def, Finset.sup'_le_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- `B` is strictly less than the makespan if and only if some machine has load strictly
exceeding `B`. -/
theorem lt_uniformMakespan_iff {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    (v : M → ℝ) (p : J → ℝ) (φ : J → M) (B : ℝ) :
    B < uniformMakespan v p φ ↔ ∃ i, B < uniformMachineLoad v p φ i := by
  rw [uniformMakespan_def, Finset.lt_sup'_iff]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩⟩

/-- Makespan is nonnegative when machine speeds and job processing times are nonnegative. -/
theorem uniformMakespan_nonneg {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    {v : M → ℝ} (hv : ∀ i, 0 ≤ v i) {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) (φ : J → M) :
    0 ≤ uniformMakespan v p φ :=
  (uniformMachineLoad_nonneg hv hp φ (Classical.arbitrary M)).trans
    (uniformMachineLoad_le_uniformMakespan v p φ _)

/-- When the job set is empty, every assignment has makespan `0`. -/
theorem uniformMakespan_eq_zero_of_isEmpty {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    [IsEmpty J] (v : M → ℝ) (p : J → ℝ) (φ : J → M) :
    uniformMakespan v p φ = 0 := by
  have hload : uniformMachineLoad v p φ = fun _ ↦ 0 := funext fun i ↦ by
    rw [uniformMachineLoad_def, Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty,
      zero_div]
  rw [uniformMakespan_def, hload, Finset.sup'_const]

/-- Makespan is monotone nondecreasing in job processing times when machine speeds are
nonnegative. -/
theorem uniformMakespan_mono_proc {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    {v : M → ℝ} (hv : ∀ i, 0 ≤ v i) {p q : J → ℝ} (hpq : ∀ j, p j ≤ q j) (φ : J → M) :
    uniformMakespan v p φ ≤ uniformMakespan v q φ := by
  rw [uniformMakespan_le_iff]
  intro i
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ hpq j) (hv i)).trans ?_
  exact uniformMachineLoad_le_uniformMakespan v q φ i

/-- Makespan is antitone (nonincreasing) in machine speeds when speeds are positive and job
processing times are nonnegative. -/
theorem uniformMakespan_antitone_speed {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    {v₁ v₂ : M → ℝ} (hv₁ : ∀ i, 0 < v₁ i) (hv₁₂ : ∀ i, v₁ i ≤ v₂ i) {p : J → ℝ}
    (hp : ∀ j, 0 ≤ p j) (φ : J → M) :
    uniformMakespan v₂ p φ ≤ uniformMakespan v₁ p φ := by
  rw [uniformMakespan_le_iff]
  intro i
  have hsum : 0 ≤ ∑ j ∈ @Finset.filter J (fun j ↦ φ j = i) (Classical.decPred _) Finset.univ,
      p j :=
    Finset.sum_nonneg fun j _ ↦ hp j
  exact (div_le_div_of_nonneg_left hsum (hv₁ i) (hv₁₂ i)).trans
    (uniformMachineLoad_le_uniformMakespan v₁ p φ i)

/-- Makespan is invariant under pointwise equal machine speeds, processing times, and
assignments. -/
theorem uniformMakespan_congr {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    {v₁ v₂ : M → ℝ} (hv : ∀ i, v₁ i = v₂ i) {p₁ p₂ : J → ℝ} (hp : ∀ j, p₁ j = p₂ j)
    {φ₁ φ₂ : J → M} (hφ : ∀ j, φ₁ j = φ₂ j) :
    uniformMakespan v₁ p₁ φ₁ = uniformMakespan v₂ p₂ φ₂ := by
  rw [funext hv, funext hp, funext hφ]

end LoadAndMakespan

/-! ### Optimal allocation and optimal makespan -/

section Optimality

/-- An assignment `φ : J → M` is optimal for machine speeds `v` and job processing times `p` if
its makespan does not exceed that of any alternative assignment `ψ : J → M`. -/
def IsOptimalUniformAlloc {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    (v : M → ℝ) (p : J → ℝ) (φ : J → M) : Prop :=
  ∀ ψ : J → M, uniformMakespan v p φ ≤ uniformMakespan v p ψ

lemma isOptimalUniformAlloc_def {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    (v : M → ℝ) (p : J → ℝ) (φ : J → M) :
    IsOptimalUniformAlloc v p φ ↔ ∀ ψ : J → M, uniformMakespan v p φ ≤ uniformMakespan v p ψ :=
  Iff.rfl

@[simp, grind =] lemma isOptimalUniformAlloc_iff {M J : Type*} [Fintype M] [Nonempty M]
    [Fintype J] (v : M → ℝ) (p : J → ℝ) (φ : J → M) :
    IsOptimalUniformAlloc v p φ ↔ ∀ ψ : J → M, uniformMakespan v p φ ≤ uniformMakespan v p ψ :=
  Iff.rfl

/-- An optimal allocation has makespan at most that of any competing allocation `ψ`. -/
theorem IsOptimalUniformAlloc.le {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    {v : M → ℝ} {p : J → ℝ} {φ : J → M} (hφ : IsOptimalUniformAlloc v p φ) (ψ : J → M) :
    uniformMakespan v p φ ≤ uniformMakespan v p ψ :=
  hφ ψ

/-- Every finite uniform parallel-machine instance with at least one machine admits an optimal
job-to-machine allocation minimizing makespan. -/
theorem exists_isOptimalUniformAlloc {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    (v : M → ℝ) (p : J → ℝ) :
    ∃ φ : J → M, IsOptimalUniformAlloc v p φ :=
  Finite.exists_min (uniformMakespan v p)

/-- Minimum achievable makespan `inf_{φ : J → M} uniformMakespan v p φ` over all job-to-machine
allocations. -/
noncomputable def optimalUniformMakespan {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    (v : M → ℝ) (p : J → ℝ) : ℝ :=
  sInf (Set.range (uniformMakespan v p))

lemma optimalUniformMakespan_def {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    (v : M → ℝ) (p : J → ℝ) :
    optimalUniformMakespan v p = sInf (Set.range (uniformMakespan v p)) :=
  rfl

/-- The optimal makespan is bounded above by the makespan of any concrete allocation `φ`. -/
theorem optimalUniformMakespan_le {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    (v : M → ℝ) (p : J → ℝ) (φ : J → M) :
    optimalUniformMakespan v p ≤ uniformMakespan v p φ := by
  obtain ⟨φ₀, hφ₀⟩ := exists_isOptimalUniformAlloc v p
  have hbdd : BddBelow (Set.range (uniformMakespan v p)) :=
    ⟨uniformMakespan v p φ₀, by rintro _ ⟨ψ, rfl⟩; exact hφ₀ ψ⟩
  exact csInf_le hbdd ⟨φ, rfl⟩

/-- `B` is a lower bound on the optimal makespan if and only if every allocation has makespan at
least `B`. -/
theorem le_optimalUniformMakespan_iff {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    (v : M → ℝ) (p : J → ℝ) (B : ℝ) :
    B ≤ optimalUniformMakespan v p ↔ ∀ φ : J → M, B ≤ uniformMakespan v p φ :=
  ⟨fun hB φ ↦ hB.trans (optimalUniformMakespan_le v p φ),
    fun hB ↦ le_csInf (Set.range_nonempty _) (by rintro _ ⟨φ, rfl⟩; exact hB φ)⟩

/-- Any optimal allocation achieves the optimal makespan. -/
theorem IsOptimalUniformAlloc.uniformMakespan_eq {M J : Type*} [Fintype M] [Nonempty M]
    [Fintype J] {v : M → ℝ} {p : J → ℝ} {φ : J → M} (hφ : IsOptimalUniformAlloc v p φ) :
    uniformMakespan v p φ = optimalUniformMakespan v p :=
  le_antisymm ((le_optimalUniformMakespan_iff v p _).mpr hφ) (optimalUniformMakespan_le v p φ)

/-- There exists an allocation attaining the exact optimal makespan. -/
theorem exists_uniformMakespan_eq_optimalUniformMakespan {M J : Type*} [Fintype M] [Nonempty M]
    [Fintype J] (v : M → ℝ) (p : J → ℝ) :
    ∃ φ : J → M, uniformMakespan v p φ = optimalUniformMakespan v p := by
  obtain ⟨φ, hφ⟩ := exists_isOptimalUniformAlloc v p
  exact ⟨φ, hφ.uniformMakespan_eq⟩

/-- Optimal makespan is nonnegative when machine speeds and job processing times are nonnegative. -/
theorem optimalUniformMakespan_nonneg {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    {v : M → ℝ} (hv : ∀ i, 0 ≤ v i) {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) :
    0 ≤ optimalUniformMakespan v p :=
  (le_optimalUniformMakespan_iff v p 0).mpr fun φ ↦ uniformMakespan_nonneg hv hp φ

/-- Optimal makespan is monotone nondecreasing in job processing times when machine speeds are
nonnegative. -/
theorem optimalUniformMakespan_mono_proc {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    {v : M → ℝ} (hv : ∀ i, 0 ≤ v i) {p q : J → ℝ} (hpq : ∀ j, p j ≤ q j) :
    optimalUniformMakespan v p ≤ optimalUniformMakespan v q :=
  (le_optimalUniformMakespan_iff v q _).mpr fun φ ↦
    (optimalUniformMakespan_le v p φ).trans (uniformMakespan_mono_proc hv hpq φ)

/-- Optimal makespan is antitone (nonincreasing) in machine speeds when speeds are positive and
job processing times are nonnegative. -/
theorem optimalUniformMakespan_antitone_speed {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    {v₁ v₂ : M → ℝ} (hv₁ : ∀ i, 0 < v₁ i) (hv₁₂ : ∀ i, v₁ i ≤ v₂ i) {p : J → ℝ}
    (hp : ∀ j, 0 ≤ p j) :
    optimalUniformMakespan v₂ p ≤ optimalUniformMakespan v₁ p :=
  (le_optimalUniformMakespan_iff v₁ p _).mpr fun φ ↦
    (optimalUniformMakespan_le v₂ p φ).trans (uniformMakespan_antitone_speed hv₁ hv₁₂ hp φ)

end Optimality

/-! ### Total-work lower bound and single-job exchange upper bound -/

section TotalWorkBounds

/-- Total-work lower bound: for positive machine speeds, the ratio `(∑ j, p j) / (∑ i, v i)` of
total processing time to aggregate speed bounds every allocation's makespan from below. -/
theorem sum_div_sum_le_uniformMakespan {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    {v : M → ℝ} (hv : ∀ i, 0 < v i) (p : J → ℝ) (φ : J → M) :
    (∑ j, p j) / (∑ i, v i) ≤ uniformMakespan v p φ := by
  have hsum_v : 0 < ∑ i, v i := Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty
  rw [div_le_iff₀ hsum_v, ← sum_mul_uniformMachineLoad (fun i ↦ (hv i).ne') p φ]
  calc
    ∑ i, v i * uniformMachineLoad v p φ i
      ≤ ∑ i, v i * uniformMakespan v p φ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (uniformMachineLoad_le_uniformMakespan v p φ i) (hv i).le
    _ = uniformMakespan v p φ * ∑ i, v i := by rw [← Finset.sum_mul, mul_comm]

/-- Total-work lower bound on optimal makespan: `(∑ j, p j) / (∑ i, v i) ≤ optimalUniformMakespan
v p`. -/
theorem sum_div_sum_le_optimalUniformMakespan {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    {v : M → ℝ} (hv : ∀ i, 0 < v i) (p : J → ℝ) :
    (∑ j, p j) / (∑ i, v i) ≤ optimalUniformMakespan v p :=
  (le_optimalUniformMakespan_iff v p _).mpr fun φ ↦ sum_div_sum_le_uniformMakespan hv p φ

private noncomputable def subsetUniformLoad {M J : Type*} [DecidableEq M] (v : M → ℝ) (p : J → ℝ)
    (s : Finset J) (φ : J → M) (i : M) : ℝ :=
  (∑ j ∈ s.filter (fun j ↦ φ j = i), p j) / v i

private lemma sum_mul_subsetUniformLoad {M J : Type*} [Fintype M] [DecidableEq M] {v : M → ℝ}
    (hv : ∀ i, v i ≠ 0) (p : J → ℝ) (s : Finset J) (φ : J → M) :
    ∑ i, v i * subsetUniformLoad v p s φ i = ∑ j ∈ s, p j := by
  have hterm : ∀ i : M, v i * subsetUniformLoad v p s φ i =
      ∑ j ∈ s.filter (fun j ↦ φ j = i), p j := fun i ↦ by
    rw [subsetUniformLoad, mul_div_cancel₀ _ (hv i)]
  simp_rw [hterm]
  exact Finset.sum_fiberwise s φ p

/-- Greedy minimum-load constructive upper bound: assigning jobs sequentially to a machine of
currently minimum load achieves makespan at most `(∑ j, p j) / (∑ i, v i) + pMax / vMin`. -/
theorem exists_uniformMakespan_le_sum_div_sum_add {M J : Type*} [Fintype M] [Nonempty M]
    [Fintype J] {v : M → ℝ} (hv : ∀ i, 0 < v i) {vMin pMax : ℝ} (hvMin_pos : 0 < vMin)
    (hvMin : ∀ i, vMin ≤ v i) (hpMax_nonneg : 0 ≤ pMax) {p : J → ℝ} (hp_nonneg : ∀ j, 0 ≤ p j)
    (hpMax : ∀ j, p j ≤ pMax) :
    ∃ φ : J → M, uniformMakespan v p φ ≤ (∑ j, p j) / (∑ i, v i) + pMax / vMin := by
  classical
  have hsum_v : 0 < ∑ i, v i := Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty
  have hinv : ∀ s : Finset J, ∃ φ : J → M,
      ∀ i, subsetUniformLoad v p s φ i ≤ (∑ j ∈ s, p j) / (∑ i, v i) + pMax / vMin := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ ↦ Classical.arbitrary M, fun i ↦ ?_⟩
      simp only [subsetUniformLoad, Finset.filter_empty, Finset.sum_empty, zero_div, zero_add]
      exact div_nonneg hpMax_nonneg hvMin_pos.le
    | @insert a s ha ih =>
      obtain ⟨φ, hφ⟩ := ih
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_min_image Finset.univ (subsetUniformLoad v p s φ) Finset.univ_nonempty
      have hi₀_avg : subsetUniformLoad v p s φ i₀ ≤ (∑ j ∈ s, p j) / (∑ i, v i) := by
        rw [le_div_iff₀ hsum_v, ← sum_mul_subsetUniformLoad (fun i ↦ (hv i).ne') p s φ]
        calc
          subsetUniformLoad v p s φ i₀ * ∑ i, v i
            = (∑ i, v i) * subsetUniformLoad v p s φ i₀ := mul_comm _ _
          _ = ∑ i, v i * subsetUniformLoad v p s φ i₀ := by rw [Finset.sum_mul]
          _ ≤ ∑ i, v i * subsetUniformLoad v p s φ i := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hi₀ i (Finset.mem_univ i)) (hv i).le
      have ha_step : p a / v i₀ ≤ pMax / vMin :=
        (div_le_div_of_nonneg_right (hpMax a) (hv i₀).le).trans
          (div_le_div_of_nonneg_left hpMax_nonneg hvMin_pos (hvMin i₀))
      have hsum_mono : (∑ j ∈ s, p j) / (∑ i, v i) ≤ (∑ j ∈ insert a s, p j) / (∑ i, v i) := by
        refine div_le_div_of_nonneg_right ?_ hsum_v.le
        rw [Finset.sum_insert ha]
        exact le_add_of_nonneg_left (hp_nonneg a)
      let φ' : J → M := fun j ↦ if j = a then i₀ else φ j
      refine ⟨φ', fun i ↦ ?_⟩
      by_cases hi : i = i₀
      · subst hi
        have hfilt : (insert a s).filter (fun j ↦ φ' j = i) =
            insert a (s.filter (fun j ↦ φ j = i)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_insert, φ']
          split_ifs with hja <;> simp [hja]
        have ha_notMem : a ∉ s.filter (fun j ↦ φ j = i) := fun hm ↦
          ha (Finset.mem_filter.mp hm).1
        have hload : subsetUniformLoad v p (insert a s) φ' i =
            subsetUniformLoad v p s φ i + p a / v i := by
          rw [subsetUniformLoad, hfilt, Finset.sum_insert ha_notMem, add_div, add_comm]
          rfl
        linarith
      · have hfilt : (insert a s).filter (fun j ↦ φ' j = i) = s.filter (fun j ↦ φ j = i) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_insert, φ']
          constructor
          · rintro ⟨rfl | hjs, hφj⟩
            · rw [ite_eq_left rfl] at hφj; exact (hi hφj.symm).elim
            · by_cases hja : j = a
              · exact (ha (hja ▸ hjs)).elim
              · rw [ite_eq_right hja] at hφj; exact ⟨hjs, hφj⟩
          · rintro ⟨hjs, hφj⟩
            have hja : j ≠ a := fun h ↦ ha (h ▸ hjs)
            exact ⟨Or.inr hjs, by rw [ite_eq_right hja]; exact hφj⟩
        have hload : subsetUniformLoad v p (insert a s) φ' i = subsetUniformLoad v p s φ i := by
          rw [subsetUniformLoad, hfilt]; rfl
        linarith [hφ i]
  obtain ⟨φ, hφ⟩ := hinv Finset.univ
  refine ⟨φ, (uniformMakespan_le_iff v p φ _).mpr fun i ↦ ?_⟩
  rw [uniformMachineLoad_eq_filter]
  exact hφ i

/-- Single-job exchange upper bound on optimal makespan:
`optimalUniformMakespan v p ≤ (∑ j, p j) / (∑ i, v i) + pMax / vMin`. -/
theorem optimalUniformMakespan_le_sum_div_sum_add {M J : Type*} [Fintype M] [Nonempty M]
    [Fintype J] {v : M → ℝ} (hv : ∀ i, 0 < v i) {vMin pMax : ℝ} (hvMin_pos : 0 < vMin)
    (hvMin : ∀ i, vMin ≤ v i) (hpMax_nonneg : 0 ≤ pMax) {p : J → ℝ} (hp_nonneg : ∀ j, 0 ≤ p j)
    (hpMax : ∀ j, p j ≤ pMax) :
    optimalUniformMakespan v p ≤ (∑ j, p j) / (∑ i, v i) + pMax / vMin := by
  obtain ⟨φ, hφ⟩ := exists_uniformMakespan_le_sum_div_sum_add hv hvMin_pos hvMin hpMax_nonneg
    hp_nonneg hpMax
  exact (optimalUniformMakespan_le v p φ).trans hφ

end TotalWorkBounds

/-! ### Identical-job and uniform-bound inequalities -/

section UniformBounds

private lemma ceilDiv_eq_zero_of_zero (m : ℕ) : (0 + m - 1) / m = 0 := by
  cases m with
  | zero => simp
  | succ k =>
    have h : 0 + (k + 1) - 1 = k := by omega
    rw [h]
    exact Nat.div_eq_of_lt (Nat.lt_succ_self k)

private lemma ceilDiv_eq_sub_div_add_one {n m : ℕ} (hn : 1 ≤ n) (hm : 0 < m) :
    (n + m - 1) / m = (n - 1) / m + 1 := by
  have h : n + m - 1 = (n - 1) + 1 * m := by omega
  rw [h, Nat.add_mul_div_right _ _ hm]

private lemma mul_pred_ceilDiv_lt {n m : ℕ} (hm : 0 < m) (hq : 1 ≤ (n + m - 1) / m) :
    m * ((n + m - 1) / m - 1) < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ceilDiv_eq_zero_of_zero] at hq; omega
  · rw [ceilDiv_eq_sub_div_add_one hn hm, Nat.add_sub_cancel]
    have hmod := Nat.div_add_mod (n - 1) m
    omega

private lemma le_ceilDiv_mul {n m : ℕ} (hm : 0 < m) :
    n ≤ (n + m - 1) / m * m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · rw [ceilDiv_eq_sub_div_add_one hn hm, Nat.add_mul, one_mul]
    have hdiv := Nat.div_add_mod (n - 1) m
    have hmod := Nat.mod_lt (n - 1) hm
    rw [Nat.mul_comm] at hdiv
    omega

private lemma ceilDiv_le_div_add_one (n : ℕ) {m : ℕ} (hm : 0 < m) :
    (n + m - 1) / m ≤ n / m + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ceilDiv_eq_zero_of_zero]; exact Nat.zero_le _
  · rw [ceilDiv_eq_sub_div_add_one hn hm]
    exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le n 1)) 1

private lemma exists_le_card_fiber {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    (φ : J → M) :
    ∃ i : M, (Fintype.card J + Fintype.card M - 1) / Fintype.card M ≤
      (@Finset.filter J (fun j ↦ φ j = i) (Classical.decPred _) Finset.univ).card := by
  classical
  by_contra h
  push Not at h
  set q := (Fintype.card J + Fintype.card M - 1) / Fintype.card M
  have hq_pos : 1 ≤ q := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (h (Classical.arbitrary M)))
  have hle : ∀ i ∈ (Finset.univ : Finset M),
      (Finset.univ.filter (fun j ↦ φ j = i)).card ≤ q - 1 := by
    intro i _
    have hi : (Finset.univ.filter (fun j ↦ φ j = i)).card < q := by
      convert h i using 2
    omega
  have hcard_eq : Fintype.card J = ∑ i : M, (Finset.univ.filter (fun j ↦ φ j = i)).card := by
    simpa using Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  have hsum : Fintype.card J ≤ Fintype.card M * (q - 1) := by
    calc
      Fintype.card J = ∑ i : M, (Finset.univ.filter (fun j ↦ φ j = i)).card := hcard_eq
      _ ≤ ∑ _i : M, (q - 1) := Finset.sum_le_sum hle
      _ = Fintype.card M * (q - 1) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact (mul_pred_ceilDiv_lt Fintype.card_pos hq_pos).not_ge hsum

/-- Pigeonhole ceiling-division lower bound: when `0 ≤ pMin ≤ p j` for all `j` and
`0 < v i ≤ vMax` for all `i`, every allocation `φ` has makespan at least
`⌈|J| / |M|⌉ * (pMin / vMax)`. -/
theorem ceilDiv_mul_le_uniformMakespan {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    {v : M → ℝ} (hv : ∀ i, 0 < v i) {p : J → ℝ} {pMin vMax : ℝ}
    (hpMin_nonneg : 0 ≤ pMin) (hpMin : ∀ j, pMin ≤ p j)
    (hvMax_pos : 0 < vMax) (hvMax : ∀ i, v i ≤ vMax) (φ : J → M) :
    (((Fintype.card J + Fintype.card M - 1) / Fintype.card M : ℕ) : ℝ) * (pMin / vMax) ≤
      uniformMakespan v p φ := by
  obtain ⟨i, hi⟩ := exists_le_card_fiber φ
  set F := @Finset.filter J (fun j ↦ φ j = i) (Classical.decPred _) Finset.univ
  have hcard : (((Fintype.card J + Fintype.card M - 1) / Fintype.card M : ℕ) : ℝ) ≤ (F.card : ℝ) :=
    Nat.cast_le.mpr hi
  have hsum : (F.card : ℝ) * pMin ≤ ∑ j ∈ F, p j := by
    calc
      (F.card : ℝ) * pMin = ∑ _j ∈ F, pMin := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ F, p j := Finset.sum_le_sum fun j _ ↦ hpMin j
  have hvi_nonneg : 0 ≤ (F.card : ℝ) * pMin := mul_nonneg (Nat.cast_nonneg _) hpMin_nonneg
  calc
    (((Fintype.card J + Fintype.card M - 1) / Fintype.card M : ℕ) : ℝ) * (pMin / vMax)
      ≤ (F.card : ℝ) * (pMin / vMax) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg hpMin_nonneg hvMax_pos.le)
    _ = ((F.card : ℝ) * pMin) / vMax := by rw [mul_div_assoc]
    _ ≤ ((F.card : ℝ) * pMin) / v i :=
        div_le_div_of_nonneg_left hvi_nonneg (hv i) (hvMax i)
    _ ≤ (∑ j ∈ F, p j) / v i := div_le_div_of_nonneg_right hsum (hv i).le
    _ = uniformMachineLoad v p φ i := rfl
    _ ≤ uniformMakespan v p φ := uniformMachineLoad_le_uniformMakespan v p φ i

/-- Relaxed cardinality lower bound on optimal makespan:
`(|J| / |M|) * (pMin / vMax) ≤ optimalUniformMakespan v p`. -/
theorem card_div_card_mul_le_optimalUniformMakespan {M J : Type*} [Fintype M] [Nonempty M]
    [Fintype J] {v : M → ℝ} (hv : ∀ i, 0 < v i) {p : J → ℝ} {pMin vMax : ℝ}
    (hpMin_nonneg : 0 ≤ pMin) (hpMin : ∀ j, pMin ≤ p j)
    (hvMax_pos : 0 < vMax) (hvMax : ∀ i, v i ≤ vMax) :
    ((Fintype.card J : ℝ) / (Fintype.card M : ℝ)) * (pMin / vMax) ≤
      optimalUniformMakespan v p := by
  have hm_pos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv_le : ((Fintype.card J : ℝ) / (Fintype.card M : ℝ)) ≤
      (((Fintype.card J + Fintype.card M - 1) / Fintype.card M : ℕ) : ℝ) := by
    rw [div_le_iff₀ hm_pos, ← Nat.cast_mul, Nat.cast_le]
    exact le_ceilDiv_mul Fintype.card_pos
  refine (le_optimalUniformMakespan_iff v p _).mpr fun φ ↦ ?_
  exact (mul_le_mul_of_nonneg_right hdiv_le (div_nonneg hpMin_nonneg hvMax_pos.le)).trans
    (ceilDiv_mul_le_uniformMakespan hv hpMin_nonneg hpMin hvMax_pos hvMax φ)

/-- Round-robin ceiling-division upper bound: assigning job `j` to machine
`(Fintype.equivFin J j).1 % Fintype.card M` achieves makespan at most
`⌈|J| / |M|⌉ * (pMax / vMin)`. -/
theorem exists_uniformMakespan_le_ceilDiv_mul {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    {v : M → ℝ} {p : J → ℝ} {pMax vMin : ℝ}
    (hpMax_nonneg : 0 ≤ pMax) (hpMax : ∀ j, p j ≤ pMax)
    (hvMin_pos : 0 < vMin) (hvMin : ∀ i, vMin ≤ v i) :
    ∃ φ : J → M,
      uniformMakespan v p φ ≤
        (((Fintype.card J + Fintype.card M - 1) / Fintype.card M : ℕ) : ℝ) * (pMax / vMin) := by
  classical
  let n := Fintype.card J
  let m := Fintype.card M
  have hm : 0 < m := Fintype.card_pos
  let eJ : J ≃ Fin n := Fintype.equivFin J
  let eM : M ≃ Fin m := Fintype.equivFin M
  let φ : J → M := fun j ↦ eM.symm ⟨(eJ j).val % m, Nat.mod_lt (eJ j).val hm⟩
  refine ⟨φ, (uniformMakespan_le_iff v p φ _).mpr fun i ↦ ?_⟩
  let q := (n + m - 1) / m
  let F := @Finset.filter J (fun j ↦ φ j = i) (Classical.decPred _) Finset.univ
  have hmaps : Set.MapsTo (fun j : J ↦ (eJ j).val / m) (F : Set J) (Finset.range q) := by
    intro j hj
    have hj_lt : (eJ j).val < n := (eJ j).isLt
    have hn_pos : 1 ≤ n := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hj_lt)
    have hdiv_mod := Nat.div_add_mod (eJ j).val m
    have hmul_le : (eJ j).val / m * m ≤ n - 1 := by
      have : m * ((eJ j).val / m) ≤ n - 1 := by omega
      simpa [Nat.mul_comm] using this
    have hq_eq : q = (n - 1) / m + 1 := ceilDiv_eq_sub_div_add_one hn_pos hm
    rw [Finset.mem_coe, Finset.mem_range, hq_eq]
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hm).mpr hmul_le)
  have hinj : (F : Set J).InjOn (fun j : J ↦ (eJ j).val / m) := by
    intro j₁ hj₁ j₂ hj₂ hdiv
    dsimp only at hdiv
    have hφ₁ : φ j₁ = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2
    have hφ₂ : φ j₂ = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).2
    have hmod₁ : (eJ j₁).val % m = (eM i).val := by
      have := congrArg (fun x ↦ (eM x).val) hφ₁
      simpa [φ] using this
    have hmod₂ : (eJ j₂).val % m = (eM i).val := by
      have := congrArg (fun x ↦ (eM x).val) hφ₂
      simpa [φ] using this
    have hval : (eJ j₁).val = (eJ j₂).val := by
      rw [← Nat.div_add_mod (eJ j₁).val m, ← Nat.div_add_mod (eJ j₂).val m, hdiv, hmod₁, hmod₂]
    exact eJ.injective (Fin.ext hval)
  have hcard : F.card ≤ q := by
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn _ hmaps hinj
  have hvi_pos : 0 < v i := hvMin_pos.trans_le (hvMin i)
  have hsum : ∑ j ∈ F, p j ≤ (q : ℝ) * pMax := by
    calc
      ∑ j ∈ F, p j ≤ ∑ _j ∈ F, pMax := Finset.sum_le_sum fun j _ ↦ hpMax j
      _ = (F.card : ℝ) * pMax := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * pMax := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hpMax_nonneg
  have hnonneg : 0 ≤ (q : ℝ) * pMax := mul_nonneg (Nat.cast_nonneg q) hpMax_nonneg
  calc
    uniformMachineLoad v p φ i = (∑ j ∈ F, p j) / v i := rfl
    _ ≤ ((q : ℝ) * pMax) / v i := div_le_div_of_nonneg_right hsum hvi_pos.le
    _ ≤ ((q : ℝ) * pMax) / vMin := div_le_div_of_nonneg_left hnonneg hvMin_pos (hvMin i)
    _ = (q : ℝ) * (pMax / vMin) := by rw [mul_div_assoc]

/-- Ceiling-division upper bound on optimal makespan:
`optimalUniformMakespan v p ≤ ⌈|J| / |M|⌉ * (pMax / vMin)`. -/
theorem optimalUniformMakespan_le_ceilDiv_mul {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    {v : M → ℝ} {p : J → ℝ} {pMax vMin : ℝ}
    (hpMax_nonneg : 0 ≤ pMax) (hpMax : ∀ j, p j ≤ pMax)
    (hvMin_pos : 0 < vMin) (hvMin : ∀ i, vMin ≤ v i) :
    optimalUniformMakespan v p ≤
      (((Fintype.card J + Fintype.card M - 1) / Fintype.card M : ℕ) : ℝ) * (pMax / vMin) := by
  obtain ⟨φ, hφ⟩ := exists_uniformMakespan_le_ceilDiv_mul hpMax_nonneg hpMax hvMin_pos hvMin
  exact (optimalUniformMakespan_le v p φ).trans hφ

/-- Relaxed cardinality upper bound on optimal makespan:
`optimalUniformMakespan v p ≤ (|J| / |M| + 1) * (pMax / vMin)`. -/
theorem optimalUniformMakespan_le_card_div_card_add_one_mul {M J : Type*} [Fintype M] [Nonempty M]
    [Fintype J] {v : M → ℝ} {p : J → ℝ} {pMax vMin : ℝ}
    (hpMax_nonneg : 0 ≤ pMax) (hpMax : ∀ j, p j ≤ pMax)
    (hvMin_pos : 0 < vMin) (hvMin : ∀ i, vMin ≤ v i) :
    optimalUniformMakespan v p ≤
      ((Fintype.card J : ℝ) / (Fintype.card M : ℝ) + 1) * (pMax / vMin) := by
  have hceil : (((Fintype.card J + Fintype.card M - 1) / Fintype.card M : ℕ) : ℝ) ≤
      (Fintype.card J : ℝ) / (Fintype.card M : ℝ) + 1 := by
    have hnat : (((Fintype.card J + Fintype.card M - 1) / Fintype.card M : ℕ) : ℝ) ≤
        ((Fintype.card J / Fintype.card M : ℕ) : ℝ) + 1 := by
      exact_mod_cast ceilDiv_le_div_add_one (Fintype.card J) Fintype.card_pos
    have hdiv : ((Fintype.card J / Fintype.card M : ℕ) : ℝ) ≤
        (Fintype.card J : ℝ) / (Fintype.card M : ℝ) :=
      Nat.cast_div_le (m := Fintype.card J) (n := Fintype.card M) (α := ℝ)
    linarith
  exact (optimalUniformMakespan_le_ceilDiv_mul hpMax_nonneg hpMax hvMin_pos hvMin).trans
    (mul_le_mul_of_nonneg_right hceil (div_nonneg hpMax_nonneg hvMin_pos.le))

/-- Exact closed-form optimal makespan for identical jobs of processing time `a ≥ 0` on identical
machines of speed `c > 0`: `optimalUniformMakespan = ⌈|J| / |M|⌉ * (a / c)`. -/
theorem optimalUniformMakespan_const {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    optimalUniformMakespan (fun _ : M ↦ c) (fun _ : J ↦ a) =
      (((Fintype.card J + Fintype.card M - 1) / Fintype.card M : ℕ) : ℝ) * (a / c) :=
  le_antisymm
    (optimalUniformMakespan_le_ceilDiv_mul ha (fun _ ↦ le_rfl) hc (fun _ ↦ le_rfl))
    ((le_optimalUniformMakespan_iff _ _ _).mpr fun φ ↦
      ceilDiv_mul_le_uniformMakespan (fun _ ↦ hc) ha (fun _ ↦ le_rfl) hc (fun _ ↦ le_rfl) φ)

end UniformBounds

/-! ### Active non-vacuity, sharpness, and non-monotonicity witnesses -/

section Witnesses

private lemma uniformMakespan_fin2_le {J : Type*} [Fintype J] (v : Fin 2 → ℝ) (p : J → ℝ)
    (φ : J → Fin 2) (B : ℝ)
    (h0 : (∑ j ∈ Finset.univ.filter (fun j ↦ φ j = 0), p j) / v 0 ≤ B)
    (h1 : (∑ j ∈ Finset.univ.filter (fun j ↦ φ j = 1), p j) / v 1 ≤ B) :
    uniformMakespan v p φ ≤ B := by
  rw [uniformMakespan_le_iff]
  intro i
  rw [uniformMachineLoad_eq_filter]
  fin_cases i
  · exact h0
  · exact h1

/-- Heterogeneous uniform-machine non-vacuity witness: on `Fin 2` machines with speeds `![1, 2]`
and `Fin 3` jobs with processing times `![2, 3, 4]`, assigning jobs `0, 2` to machine `1` and job
`1` to machine `0` achieves the total-work lower bound `9 / 3 = 3`, so `optimalUniformMakespan = 3`.
-/
theorem exists_heterogeneous_optimalUniformMakespan_eq_three :
    ∃ (v : Fin 2 → ℝ) (p : Fin 3 → ℝ) (φ : Fin 3 → Fin 2),
      v = ![1, 2] ∧ p = ![2, 3, 4] ∧
      IsOptimalUniformAlloc v p φ ∧
      uniformMakespan v p φ = 3 ∧
      optimalUniformMakespan v p = 3 := by
  let v : Fin 2 → ℝ := ![1, 2]
  let p : Fin 3 → ℝ := ![2, 3, 4]
  let φ : Fin 3 → Fin 2 := ![1, 0, 1]
  have hv : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hsum_p : ∑ j, p j = 9 := by rw [Fin.sum_univ_three]; norm_num [p]
  have hsum_v : ∑ i, v i = 3 := by rw [Fin.sum_univ_two]; norm_num [v]
  have hlb : 3 ≤ optimalUniformMakespan v p := by
    have h := sum_div_sum_le_optimalUniformMakespan hv p
    rw [hsum_p, hsum_v] at h
    linarith
  have hub : uniformMakespan v p φ ≤ 3 := by
    refine uniformMakespan_fin2_le v p φ 3 ?_ ?_
    · have hf : Finset.univ.filter (fun j : Fin 3 ↦ φ j = 0) = {1} := by decide
      rw [hf, Finset.sum_singleton]; norm_num [v, p]
    · have hf : Finset.univ.filter (fun j : Fin 3 ↦ φ j = 1) = {0, 2} := by decide
      rw [hf, Finset.sum_pair (by decide)]; norm_num [v, p]
  have hopt_le : optimalUniformMakespan v p ≤ uniformMakespan v p φ :=
    optimalUniformMakespan_le v p φ
  have hmk : uniformMakespan v p φ = 3 := le_antisymm hub (hlb.trans hopt_le)
  have hopt : optimalUniformMakespan v p = 3 := le_antisymm (hopt_le.trans hub) hlb
  refine ⟨v, p, φ, rfl, rfl, fun ψ ↦ ?_, hmk, hopt⟩
  rw [hmk]
  exact hlb.trans (optimalUniformMakespan_le v p ψ)

/-- Single-job exchange gap witness: on `Fin 2` unit-speed machines with `Fin 1` job of size `2`,
the total-work average load is `2 / 2 = 1`, while every allocation places the job on one machine
and incurs `optimalUniformMakespan = 2`. -/
theorem exists_single_job_exchange_gap_sharp :
    ∃ (v : Fin 2 → ℝ) (p : Fin 1 → ℝ),
      v = ![1, 1] ∧ p = ![2] ∧
      (∑ j, p j) / (∑ i, v i) = 1 ∧
      optimalUniformMakespan v p = 2 := by
  let v : Fin 2 → ℝ := ![1, 1]
  let p : Fin 1 → ℝ := ![2]
  let φ₀ : Fin 1 → Fin 2 := ![0]
  have hsum_v : ∑ i, v i = 2 := by rw [Fin.sum_univ_two]; norm_num [v]
  have hsum_p : ∑ j, p j = 2 := by simp [p]
  have hub : uniformMakespan v p φ₀ ≤ 2 := by
    refine uniformMakespan_fin2_le v p φ₀ 2 ?_ ?_
    · have hf : Finset.univ.filter (fun j : Fin 1 ↦ φ₀ j = 0) = {0} := by decide
      rw [hf, Finset.sum_singleton]; norm_num [v, p]
    · have hf : Finset.univ.filter (fun j : Fin 1 ↦ φ₀ j = 1) = ∅ := by decide
      rw [hf, Finset.sum_empty]; norm_num [v]
  have hlb : 2 ≤ optimalUniformMakespan v p := by
    refine (le_optimalUniformMakespan_iff v p 2).mpr fun ψ ↦ ?_
    have hle := uniformMachineLoad_le_uniformMakespan v p ψ (ψ 0)
    rw [uniformMachineLoad_eq_filter] at hle
    have hf : Finset.univ.filter (fun j : Fin 1 ↦ ψ j = ψ 0) = {0} := by
      ext j
      fin_cases j
      simp
    rw [hf, Finset.sum_singleton] at hle
    have hv_val : v (ψ 0) = 1 := by
      generalize hx : ψ 0 = x
      fin_cases x <;> norm_num [v]
    rw [hv_val] at hle
    linarith [show p 0 = 2 by norm_num [p]]
  refine ⟨v, p, rfl, rfl, ?_, le_antisymm ((optimalUniformMakespan_le v p φ₀).trans hub) hlb⟩
  rw [hsum_p, hsum_v]
  norm_num

/-- Non-monotonicity of optimal makespan in aggregate job load: on `Fin 2` unit-speed machines,
the `Fin 4` job vector `p = ![0, 5, 5, 5]` has strictly smaller total processing time (`15 < 18`)
than `q = ![4, 4, 5, 5]`, yet strictly larger optimal makespan (`9 < 10`). -/
theorem exists_total_load_lt_and_optimalUniformMakespan_gt :
    ∃ (v : Fin 2 → ℝ) (p q : Fin 4 → ℝ),
      v = ![1, 1] ∧ p = ![0, 5, 5, 5] ∧ q = ![4, 4, 5, 5] ∧
      (∀ j, 0 ≤ p j) ∧ (∀ j, 0 ≤ q j) ∧
      ∑ j, p j < ∑ j, q j ∧
      optimalUniformMakespan v q < optimalUniformMakespan v p := by
  let v : Fin 2 → ℝ := ![1, 1]
  let p : Fin 4 → ℝ := ![0, 5, 5, 5]
  let q : Fin 4 → ℝ := ![4, 4, 5, 5]
  let φq : Fin 4 → Fin 2 := ![0, 1, 0, 1]
  have hp_nonneg : ∀ j, 0 ≤ p j := fun j ↦ by fin_cases j <;> norm_num [p]
  have hq_nonneg : ∀ j, 0 ≤ q j := fun j ↦ by fin_cases j <;> norm_num [q]
  have hsum_lt : ∑ j, p j < ∑ j, q j := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    norm_num [p, q]
  have hq_ub : uniformMakespan v q φq ≤ 9 := by
    refine uniformMakespan_fin2_le v q φq 9 ?_ ?_
    · have hf : Finset.univ.filter (fun j : Fin 4 ↦ φq j = 0) = {0, 2} := by decide
      rw [hf, Finset.sum_pair (by decide)]; norm_num [v, q]
    · have hf : Finset.univ.filter (fun j : Fin 4 ↦ φq j = 1) = {1, 3} := by decide
      rw [hf, Finset.sum_pair (by decide)]; norm_num [v, q]
  have hq_opt : optimalUniformMakespan v q ≤ 9 :=
    (optimalUniformMakespan_le v q φq).trans hq_ub
  have hp_opt : 10 ≤ optimalUniformMakespan v p := by
    refine (le_optimalUniformMakespan_iff v p 10).mpr fun ψ ↦ ?_
    by_contra hlt
    push Not at hlt
    let s : Finset (Fin 4) := {1, 2, 3}
    have hs_card : s.card = 3 := by decide
    have hs_val : ∀ j ∈ s, p j = 5 := by
      intro j hj
      fin_cases j <;> simp_all [s, p]
    have hfiber_le : ∀ i : Fin 2, (s.filter (fun j ↦ ψ j = i)).card ≤ 1 := by
      intro i
      by_contra hcard
      have h2 : 2 ≤ (s.filter (fun j ↦ ψ j = i)).card := by omega
      have hsub : s.filter (fun j ↦ ψ j = i) ⊆ Finset.univ.filter (fun j ↦ ψ j = i) :=
        Finset.filter_subset_filter _ (Finset.subset_univ s)
      have hsum5 : ((s.filter (fun j ↦ ψ j = i)).card : ℝ) * 5 ≤
          ∑ j ∈ Finset.univ.filter (fun j ↦ ψ j = i), p j := by
        calc
          ((s.filter (fun j ↦ ψ j = i)).card : ℝ) * 5
            = ∑ _j ∈ s.filter (fun j ↦ ψ j = i), (5 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ j ∈ s.filter (fun j ↦ ψ j = i), p j :=
              Finset.sum_congr rfl fun j hj ↦ (hs_val j (Finset.mem_filter.mp hj).1).symm
          _ ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ ψ j = i), p j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hp_nonneg j
      have hvi : v i = 1 := by fin_cases i <;> norm_num [v]
      have hload : 10 ≤ uniformMachineLoad v p ψ i := by
        rw [uniformMachineLoad_eq_filter, hvi, div_one]
        have h2r : (2 : ℝ) ≤ ((s.filter (fun j ↦ ψ j = i)).card : ℝ) := by exact_mod_cast h2
        linarith
      exact hlt.not_ge (hload.trans (uniformMachineLoad_le_uniformMakespan v p ψ i))
    have htotal : s.card ≤ ∑ i : Fin 2, 1 := by
      rw [Finset.card_eq_sum_card_fiberwise (f := ψ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      exact Finset.sum_le_sum fun i _ ↦ hfiber_le i
    simp [hs_card] at htotal
  exact ⟨v, p, q, rfl, rfl, rfl, hp_nonneg, hq_nonneg, hsum_lt, by linarith⟩

end Witnesses

end Scheduling
