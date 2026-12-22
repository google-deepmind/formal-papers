module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partition-Refined Jensen Bounds and Stochastic Recourse Approximation

Reusable infrastructure for finite-support stochastic optimization under successive partition
refinement (Huang–Ziemba–Ben-Tal 1977; Cormican–Morton–Wood 1998):

1. **Finite-support distributions and cell expectations**: nonnegative probability weights summing
   to `1` on a finite support `Ξ : Finset E`, cell probabilities `cellProb`, conditional cell
   expectations `cellMean` and `cellExpect`, and the partition-aggregated recourse functional
   `partitionBound`.
2. **Law of total expectation and convex-combination barycenters**: cellwise decomposition of
   expectations over any `Finpartition Ξ`, refinement subcell partitioning, and membership of cell
   means in any convex superset `S ⊇ Ξ`.
3. **Huang–Ziemba–Ben-Tal partition-refined Jensen bounds**: monotonic tightening of
   `partitionBound` under `Finpartition` refinement (`Φ₁ ≤ Φ₂`) for both convex lower bounds and
   concave upper bounds, exactness on the discrete singleton partition `⊥ : Finpartition Ξ`, and
   recovery of the mean-value recourse value on `Finpartition.indiscrete`.
4. **Minimax order preservation, cellwise approximation errors, and binary cell splits**:
   monotonicity of `sSup` and `sInf`/`sSup` minimax values under pointwise dominance and inner-set
   enlargement, probability-weighted cellwise error `cellApproxError` bounding the global gap (both
   by the cell sum and by `|Φ|` times a uniform cell error bound), and binary predicate refinement
   `refineBinary` producing a strict `Finpartition` refinement of cardinality `|Φ| + 1`.
5. **Non-vacuity and sharpness witnesses**: concrete two-point witnesses on `{0, 2} ⊆ ℝ` verifying
   strict tightening under refinement and necessity of convexity/concavity.

## Main declarations

- `Optimization.IsFiniteProbDist`, `Optimization.cellProb`, `Optimization.cellMean`,
  `Optimization.finiteExpect`, `Optimization.cellExpect`, `Optimization.partitionBound`,
  `Optimization.IsStrictRefinement`.
- `Optimization.sum_cellProb_eq_one`, `Optimization.finiteExpect_eq_sum_cellProb_mul_cellExpect`,
  `Optimization.sum_subcell_cellProb`, `Optimization.sum_subcell_cellProb_smul_cellMean`,
  `Optimization.cellMean_mem_of_convex`.
- `Optimization.partitionBound_le_finiteExpect`, `Optimization.partitionBound_antitone_of_convexOn`,
  `Optimization.finiteExpect_le_partitionBound_of_concaveOn`,
  `Optimization.partitionBound_mono_of_concaveOn`,
  `Optimization.partitionBound_bot_eq_finiteExpect`,
  `Optimization.partitionBound_indiscrete_eq`.
- `Optimization.sSup_le_sSup_of_forall_le`, `Optimization.sInf_sSup_le_sInf_sSup_of_forall_le`,
  `Optimization.sInf_sSup_mono_inner`.
- `Optimization.cellApproxError`, `Optimization.cellApproxError_nonneg`,
  `Optimization.finiteExpect_sub_partitionBound_le_sum_cellApproxError`,
  `Optimization.sum_cellApproxError_le_card_mul_max`,
  `Optimization.refineBinary`, `Optimization.refineBinary_le`,
  `Optimization.isStrictRefinement_refineBinary`, `Optimization.card_parts_refineBinary`.
- `Optimization.exists_nontrivial_partitionBound_strict_tightening`,
  `Optimization.exists_nontrivial_concave_partitionBound_strict_tightening`,
  `Optimization.exists_nonconvex_partitionBound_refinement_fails`.

## References

* Samuel Affar, Hugh Medal, *A Successive Refinement Algorithm for Tri-Level Stochastic
  Defender-Attacker Problems with Decision-Dependent Probability Distributions*,
  arXiv:2409.08385 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

open scoped BigOperators

/-! ### 1. Finite-support probability distributions and cell expectations -/

section FiniteSupportDefs

variable {E : Type*}

/-- A real weight function `p : E → ℝ` is a discrete probability distribution supported on the
finite set `Ξ : Finset E` if `p ξ ≥ 0` for all `ξ ∈ Ξ` and `∑ ξ ∈ Ξ, p ξ = 1`. -/
def IsFiniteProbDist (Ξ : Finset E) (p : E → ℝ) : Prop :=
  (∀ ξ ∈ Ξ, 0 ≤ p ξ) ∧ ∑ ξ ∈ Ξ, p ξ = 1

lemma isFiniteProbDist_def (Ξ : Finset E) (p : E → ℝ) :
    IsFiniteProbDist Ξ p = ((∀ ξ ∈ Ξ, 0 ≤ p ξ) ∧ ∑ ξ ∈ Ξ, p ξ = 1) := rfl

@[simp, grind =] lemma isFiniteProbDist_iff {Ξ : Finset E} {p : E → ℝ} :
    IsFiniteProbDist Ξ p ↔ (∀ ξ ∈ Ξ, 0 ≤ p ξ) ∧ ∑ ξ ∈ Ξ, p ξ = 1 := .rfl

/-- Every point of `Ξ` has nonnegative probability under a finite-support probability
distribution. -/
theorem IsFiniteProbDist.nonneg {Ξ : Finset E} {p : E → ℝ} (hp : IsFiniteProbDist Ξ p)
    {ξ : E} (hξ : ξ ∈ Ξ) : 0 ≤ p ξ := hp.1 ξ hξ

/-- The probabilities over `Ξ` sum to `1`. -/
theorem IsFiniteProbDist.sum_eq_one {Ξ : Finset E} {p : E → ℝ} (hp : IsFiniteProbDist Ξ p) :
    ∑ ξ ∈ Ξ, p ξ = 1 := hp.2

/-- A finite support carrying a probability distribution is nonempty. -/
theorem IsFiniteProbDist.nonempty {Ξ : Finset E} {p : E → ℝ} (hp : IsFiniteProbDist Ξ p) :
    Ξ.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum := hp.sum_eq_one
  rw [h, Finset.sum_empty] at hsum
  norm_num at hsum

/-- Probability mass of a finite cell `Δ : Finset E` under weight function `p : E → ℝ`. -/
def cellProb (p : E → ℝ) (Δ : Finset E) : ℝ :=
  ∑ ξ ∈ Δ, p ξ

lemma cellProb_def (p : E → ℝ) (Δ : Finset E) :
    cellProb p Δ = ∑ ξ ∈ Δ, p ξ := rfl

@[simp, grind =] lemma cellProb_apply (p : E → ℝ) (Δ : Finset E) :
    cellProb p Δ = ∑ ξ ∈ Δ, p ξ := rfl

/-- Total expectation of `Q : E → ℝ` over a finite support `Ξ : Finset E`. -/
def finiteExpect (Ξ : Finset E) (p : E → ℝ) (Q : E → ℝ) : ℝ :=
  ∑ ξ ∈ Ξ, p ξ * Q ξ

lemma finiteExpect_def (Ξ : Finset E) (p : E → ℝ) (Q : E → ℝ) :
    finiteExpect Ξ p Q = ∑ ξ ∈ Ξ, p ξ * Q ξ := rfl

@[simp, grind =] lemma finiteExpect_apply (Ξ : Finset E) (p : E → ℝ) (Q : E → ℝ) :
    finiteExpect Ξ p Q = ∑ ξ ∈ Ξ, p ξ * Q ξ := rfl

/-- Conditional expectation of `Q : E → ℝ` on a finite cell `Δ : Finset E` (taking `0` when
`cellProb p Δ = 0`). -/
noncomputable def cellExpect (p : E → ℝ) (Q : E → ℝ) (Δ : Finset E) : ℝ :=
  (cellProb p Δ)⁻¹ * ∑ ξ ∈ Δ, p ξ * Q ξ

lemma cellExpect_def (p : E → ℝ) (Q : E → ℝ) (Δ : Finset E) :
    cellExpect p Q Δ = (cellProb p Δ)⁻¹ * ∑ ξ ∈ Δ, p ξ * Q ξ := rfl

@[simp, grind =] lemma cellExpect_apply (p : E → ℝ) (Q : E → ℝ) (Δ : Finset E) :
    cellExpect p Q Δ = (cellProb p Δ)⁻¹ * ∑ ξ ∈ Δ, p ξ * Q ξ := rfl

/-- Conditional expectation (barycenter) of the identity vector in a real module `E` on a finite
cell `Δ : Finset E` (taking `0` when `cellProb p Δ = 0`). -/
noncomputable def cellMean [AddCommMonoid E] [Module ℝ E] (p : E → ℝ) (Δ : Finset E) : E :=
  (cellProb p Δ)⁻¹ • ∑ ξ ∈ Δ, p ξ • ξ

lemma cellMean_def [AddCommMonoid E] [Module ℝ E] (p : E → ℝ) (Δ : Finset E) :
    cellMean p Δ = (cellProb p Δ)⁻¹ • ∑ ξ ∈ Δ, p ξ • ξ := rfl

@[simp, grind =] lemma cellMean_apply [AddCommMonoid E] [Module ℝ E] (p : E → ℝ) (Δ : Finset E) :
    cellMean p Δ = (cellProb p Δ)⁻¹ • ∑ ξ ∈ Δ, p ξ • ξ := rfl

/-- Partition-aggregated recourse functional `∑ Δ ∈ Φ.parts, cellProb p Δ * Q (cellMean p Δ)` for
a finite partition `Φ : Finpartition Ξ`. -/
noncomputable def partitionBound [DecidableEq E] [AddCommMonoid E] [Module ℝ E] {Ξ : Finset E}
    (p : E → ℝ) (Q : E → ℝ) (Φ : Finpartition Ξ) : ℝ :=
  ∑ Δ ∈ Φ.parts, cellProb p Δ * Q (cellMean p Δ)

lemma partitionBound_def [DecidableEq E] [AddCommMonoid E] [Module ℝ E] {Ξ : Finset E}
    (p : E → ℝ) (Q : E → ℝ) (Φ : Finpartition Ξ) :
    partitionBound p Q Φ = ∑ Δ ∈ Φ.parts, cellProb p Δ * Q (cellMean p Δ) := rfl

@[simp, grind =] lemma partitionBound_apply [DecidableEq E] [AddCommMonoid E] [Module ℝ E]
    {Ξ : Finset E} (p : E → ℝ) (Q : E → ℝ) (Φ : Finpartition Ξ) :
    partitionBound p Q Φ = ∑ Δ ∈ Φ.parts, cellProb p Δ * Q (cellMean p Δ) := rfl

/-- Strict refinement of finite partitions: `Φ₁` refines `Φ₂` (`Φ₁ ≤ Φ₂`) and some cell of `Φ₁` is
strictly contained in a cell of `Φ₂`. -/
def IsStrictRefinement [DecidableEq E] {Ξ : Finset E} (Φ₁ Φ₂ : Finpartition Ξ) : Prop :=
  Φ₁ ≤ Φ₂ ∧ ∃ Δ₁ ∈ Φ₁.parts, ∃ Δ₂ ∈ Φ₂.parts, Δ₁ ⊂ Δ₂

lemma isStrictRefinement_def [DecidableEq E] {Ξ : Finset E} (Φ₁ Φ₂ : Finpartition Ξ) :
    IsStrictRefinement Φ₁ Φ₂ = (Φ₁ ≤ Φ₂ ∧ ∃ Δ₁ ∈ Φ₁.parts, ∃ Δ₂ ∈ Φ₂.parts, Δ₁ ⊂ Δ₂) := rfl

@[simp, grind =] lemma isStrictRefinement_iff [DecidableEq E] {Ξ : Finset E}
    {Φ₁ Φ₂ : Finpartition Ξ} :
    IsStrictRefinement Φ₁ Φ₂ ↔ Φ₁ ≤ Φ₂ ∧ ∃ Δ₁ ∈ Φ₁.parts, ∃ Δ₂ ∈ Φ₂.parts, Δ₁ ⊂ Δ₂ := .rfl

/-- Strict refinement implies weak refinement (`Φ₁ ≤ Φ₂`). -/
theorem IsStrictRefinement.le [DecidableEq E] {Ξ : Finset E} {Φ₁ Φ₂ : Finpartition Ξ}
    (h : IsStrictRefinement Φ₁ Φ₂) : Φ₁ ≤ Φ₂ := h.1

end FiniteSupportDefs

/-! ### 2. Law of total expectation and refinement subcell barycenters -/

section TotalExpectation

variable {E : Type*}

/-- Every subset of `Ξ` has nonnegative `cellProb` under a finite-support probability
distribution. -/
theorem cellProb_nonneg {Ξ Δ : Finset E} {p : E → ℝ} (hp : IsFiniteProbDist Ξ p) (hΔ : Δ ⊆ Ξ) :
    0 ≤ cellProb p Δ :=
  Finset.sum_nonneg fun _ hξ ↦ hp.nonneg (hΔ hξ)

/-- If a subset `Δ ⊆ Ξ` has `cellProb p Δ = 0` under a finite-support distribution `p`, then
`p ξ = 0` for every `ξ ∈ Δ`. -/
theorem eq_zero_of_cellProb_eq_zero {Ξ Δ : Finset E} {p : E → ℝ} (hp : IsFiniteProbDist Ξ p)
    (hΔ : Δ ⊆ Ξ) (h0 : cellProb p Δ = 0) {ξ : E} (hξ : ξ ∈ Δ) : p ξ = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun _ hη ↦ hp.nonneg (hΔ hη)).mp h0 ξ hξ

/-- On any subset `Δ ⊆ Ξ`, `cellProb p Δ * cellExpect p Q Δ = ∑ ξ ∈ Δ, p ξ * Q ξ`, including when
`cellProb p Δ = 0`. -/
theorem cellProb_mul_cellExpect {Ξ Δ : Finset E} {p : E → ℝ} (hp : IsFiniteProbDist Ξ p)
    (hΔ : Δ ⊆ Ξ) (Q : E → ℝ) :
    cellProb p Δ * cellExpect p Q Δ = ∑ ξ ∈ Δ, p ξ * Q ξ := by
  by_cases h0 : cellProb p Δ = 0
  · rw [h0, zero_mul]
    symm
    exact Finset.sum_eq_zero fun ξ hξ ↦ by rw [eq_zero_of_cellProb_eq_zero hp hΔ h0 hξ, zero_mul]
  · rw [cellExpect_apply, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

/-- On any subset `Δ ⊆ Ξ` in a real module,
`cellProb p Δ • cellMean p Δ = ∑ ξ ∈ Δ, p ξ • ξ`, including when `cellProb p Δ = 0`. -/
theorem cellProb_smul_cellMean [AddCommMonoid E] [Module ℝ E] {Ξ Δ : Finset E} {p : E → ℝ}
    (hp : IsFiniteProbDist Ξ p) (hΔ : Δ ⊆ Ξ) :
    cellProb p Δ • cellMean p Δ = ∑ ξ ∈ Δ, p ξ • ξ := by
  by_cases h0 : cellProb p Δ = 0
  · rw [h0, zero_smul]
    symm
    exact Finset.sum_eq_zero fun ξ hξ ↦ by rw [eq_zero_of_cellProb_eq_zero hp hΔ h0 hξ, zero_smul]
  · rw [cellMean_apply, smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- For a finite partition `Φ` of `Ξ`, `∑ Δ ∈ Φ.parts, ∑ ξ ∈ Δ, f ξ = ∑ ξ ∈ Ξ, f ξ`. -/
theorem sum_parts_sum [DecidableEq E] {M : Type*} [AddCommMonoid M] {Ξ : Finset E}
    (Φ : Finpartition Ξ) (f : E → M) :
    ∑ Δ ∈ Φ.parts, ∑ ξ ∈ Δ, f ξ = ∑ ξ ∈ Ξ, f ξ := by
  have hbi : Φ.parts.biUnion id = Ξ := Φ.biUnion_parts
  have hsum := Finset.sum_biUnion (s := Φ.parts) (t := id) (f := f) Φ.supIndep.pairwiseDisjoint
  simpa [hbi] using hsum.symm

/-- The cell probabilities across any finite partition `Φ` of `Ξ` sum to `1`. -/
theorem sum_cellProb_eq_one [DecidableEq E] {Ξ : Finset E} {p : E → ℝ} (hp : IsFiniteProbDist Ξ p)
    (Φ : Finpartition Ξ) :
    ∑ Δ ∈ Φ.parts, cellProb p Δ = 1 := by
  calc
    ∑ Δ ∈ Φ.parts, cellProb p Δ = ∑ ξ ∈ Ξ, p ξ := sum_parts_sum Φ p
    _ = 1 := hp.sum_eq_one

/-- **Law of total expectation** over a finite partition `Φ` of `Ξ`. -/
theorem finiteExpect_eq_sum_cellProb_mul_cellExpect [DecidableEq E] {Ξ : Finset E} {p : E → ℝ}
    (hp : IsFiniteProbDist Ξ p) (Q : E → ℝ) (Φ : Finpartition Ξ) :
    finiteExpect Ξ p Q = ∑ Δ ∈ Φ.parts, cellProb p Δ * cellExpect p Q Δ := by
  rw [finiteExpect_apply, ← sum_parts_sum Φ (fun ξ ↦ p ξ * Q ξ)]
  refine Finset.sum_congr rfl fun Δ hΔ ↦ ?_
  exact (cellProb_mul_cellExpect hp (Φ.le hΔ) Q).symm

/-- If `Q₁` and `Q₂` agree pointwise on `Ξ`, then their finite expectations over `Ξ` coincide. -/
theorem finiteExpect_congr {Ξ : Finset E} {p Q₁ Q₂ : E → ℝ} (hQ : ∀ ξ ∈ Ξ, Q₁ ξ = Q₂ ξ) :
    finiteExpect Ξ p Q₁ = finiteExpect Ξ p Q₂ :=
  Finset.sum_congr rfl fun ξ hξ ↦ by rw [hQ ξ hξ]

/-- For a refinement `Φ₁ ≤ Φ₂` and a coarse cell `Δ₂ ∈ Φ₂.parts`, the subcells of `Φ₁` contained
in `Δ₂` form a pairwise disjoint cover of `Δ₂`. -/
theorem biUnion_filter_subset_eq [DecidableEq E] {Ξ : Finset E} {Φ₁ Φ₂ : Finpartition Ξ}
    (hle : Φ₁ ≤ Φ₂) {Δ₂ : Finset E} (hΔ₂ : Δ₂ ∈ Φ₂.parts) :
    (Φ₁.parts.filter fun Δ₁ ↦ Δ₁ ⊆ Δ₂).biUnion id = Δ₂ := by
  ext ξ
  simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
  constructor
  · rintro ⟨Δ₁, ⟨_, hsub⟩, hξ⟩
    exact hsub hξ
  · intro hξ
    have hξΞ : ξ ∈ Ξ := Φ₂.le hΔ₂ hξ
    obtain ⟨Δ₁, hΔ₁, hξ₁⟩ := Φ₁.exists_mem hξΞ
    obtain ⟨Δ₂', hΔ₂', hsub⟩ := hle hΔ₁
    have hξ₂' : ξ ∈ Δ₂' := hsub hξ₁
    have hEq : Δ₂' = Δ₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (Φ₂.supIndep.pairwiseDisjoint hΔ₂' hΔ₂ hne) hξ₂' hξ
    exact ⟨Δ₁, ⟨hΔ₁, hEq ▸ hsub⟩, hξ₁⟩

/-- Sum decomposition over subcells of a refinement `Φ₁ ≤ Φ₂` inside a coarse cell `Δ₂ ∈ Φ₂.parts`.
-/
theorem sum_subcell_sum [DecidableEq E] {M : Type*} [AddCommMonoid M] {Ξ : Finset E}
    {Φ₁ Φ₂ : Finpartition Ξ} (hle : Φ₁ ≤ Φ₂) {Δ₂ : Finset E} (hΔ₂ : Δ₂ ∈ Φ₂.parts)
    (f : E → M) :
    ∑ Δ₁ ∈ Φ₁.parts.filter (fun Δ₁ ↦ Δ₁ ⊆ Δ₂), ∑ ξ ∈ Δ₁, f ξ = ∑ ξ ∈ Δ₂, f ξ := by
  have hdisj : Set.PairwiseDisjoint (Φ₁.parts.filter fun Δ₁ ↦ Δ₁ ⊆ Δ₂ : Set (Finset E)) id :=
    Φ₁.supIndep.pairwiseDisjoint.subset (by intro x hx; exact (Finset.mem_filter.mp hx).1)
  have hsum := Finset.sum_biUnion (t := id) (f := f) hdisj
  rw [biUnion_filter_subset_eq hle hΔ₂] at hsum
  exact hsum.symm

/-- Grouping a sum over `Φ₁.parts` by coarse cells of `Φ₂` when `Φ₁ ≤ Φ₂`. -/
theorem sum_parts_eq_sum_coarse [DecidableEq E] {M : Type*} [AddCommMonoid M] {Ξ : Finset E}
    {Φ₁ Φ₂ : Finpartition Ξ} (hle : Φ₁ ≤ Φ₂) (g : Finset E → M) :
    ∑ Δ₁ ∈ Φ₁.parts, g Δ₁ =
      ∑ Δ₂ ∈ Φ₂.parts, ∑ Δ₁ ∈ Φ₁.parts.filter (fun Δ₁ ↦ Δ₁ ⊆ Δ₂), g Δ₁ := by
  have hdisj : Set.PairwiseDisjoint (Φ₂.parts : Set (Finset E))
      (fun Δ₂ ↦ Φ₁.parts.filter fun Δ₁ ↦ Δ₁ ⊆ Δ₂) := by
    intro Δ₂ hΔ₂ Δ₂' hΔ₂' hne
    change Disjoint (Φ₁.parts.filter fun Δ₁ ↦ Δ₁ ⊆ Δ₂) (Φ₁.parts.filter fun Δ₁ ↦ Δ₁ ⊆ Δ₂')
    rw [Finset.disjoint_left]
    intro Δ₁ h1 h2
    rw [Finset.mem_filter] at h1 h2
    obtain ⟨ξ, hξ⟩ := Finset.ne_empty_iff_nonempty.mp (Φ₁.ne_bot h1.1)
    exact Finset.disjoint_left.mp (Φ₂.supIndep.pairwiseDisjoint hΔ₂ hΔ₂' hne)
      (h1.2 hξ) (h2.2 hξ)
  have hcover : Φ₂.parts.biUnion (fun Δ₂ ↦ Φ₁.parts.filter fun Δ₁ ↦ Δ₁ ⊆ Δ₂) = Φ₁.parts := by
    ext Δ₁
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hΔ₁, _⟩
      exact hΔ₁
    · intro hΔ₁
      obtain ⟨Δ₂, hΔ₂, hsub⟩ := hle hΔ₁
      exact ⟨Δ₂, hΔ₂, hΔ₁, hsub⟩
  calc
    ∑ Δ₁ ∈ Φ₁.parts, g Δ₁
      = ∑ Δ₁ ∈ Φ₂.parts.biUnion (fun Δ₂ ↦ Φ₁.parts.filter fun Δ₁ ↦ Δ₁ ⊆ Δ₂), g Δ₁ := by
          rw [hcover]
    _ = ∑ Δ₂ ∈ Φ₂.parts, ∑ Δ₁ ∈ Φ₁.parts.filter (fun Δ₁ ↦ Δ₁ ⊆ Δ₂), g Δ₁ :=
          Finset.sum_biUnion hdisj

/-- Additivity of `cellProb` over subcells of a refinement `Φ₁ ≤ Φ₂`. -/
theorem sum_subcell_cellProb [DecidableEq E] {Ξ : Finset E} {p : E → ℝ} {Φ₁ Φ₂ : Finpartition Ξ}
    (hle : Φ₁ ≤ Φ₂) {Δ₂ : Finset E} (hΔ₂ : Δ₂ ∈ Φ₂.parts) :
    ∑ Δ₁ ∈ Φ₁.parts.filter (fun Δ₁ ↦ Δ₁ ⊆ Δ₂), cellProb p Δ₁ = cellProb p Δ₂ :=
  sum_subcell_sum hle hΔ₂ p

/-- Barycenter decomposition of `cellMean` over subcells of a refinement `Φ₁ ≤ Φ₂`. -/
theorem sum_subcell_cellProb_smul_cellMean [DecidableEq E] [AddCommMonoid E] [Module ℝ E]
    {Ξ : Finset E} {p : E → ℝ} (hp : IsFiniteProbDist Ξ p) {Φ₁ Φ₂ : Finpartition Ξ}
    (hle : Φ₁ ≤ Φ₂) {Δ₂ : Finset E} (hΔ₂ : Δ₂ ∈ Φ₂.parts) :
    ∑ Δ₁ ∈ Φ₁.parts.filter (fun Δ₁ ↦ Δ₁ ⊆ Δ₂), cellProb p Δ₁ • cellMean p Δ₁ =
      cellProb p Δ₂ • cellMean p Δ₂ := by
  calc
    ∑ Δ₁ ∈ Φ₁.parts.filter (fun Δ₁ ↦ Δ₁ ⊆ Δ₂), cellProb p Δ₁ • cellMean p Δ₁
      = ∑ Δ₁ ∈ Φ₁.parts.filter (fun Δ₁ ↦ Δ₁ ⊆ Δ₂), ∑ ξ ∈ Δ₁, p ξ • ξ := by
          refine Finset.sum_congr rfl fun Δ₁ hΔ₁ ↦ ?_
          exact cellProb_smul_cellMean hp (Φ₁.le (Finset.mem_filter.mp hΔ₁).1)
    _ = ∑ ξ ∈ Δ₂, p ξ • ξ := sum_subcell_sum hle hΔ₂ (fun ξ ↦ p ξ • ξ)
    _ = cellProb p Δ₂ • cellMean p Δ₂ := (cellProb_smul_cellMean hp (Φ₂.le hΔ₂)).symm

/-- Whenever `S ⊆ E` is convex, `Ξ ⊆ S`, and `Δ ⊆ Ξ` has positive cell probability, the conditional
cell expectation `cellMean p Δ` belongs to `S`. -/
theorem cellMean_mem_of_convex [AddCommGroup E] [Module ℝ E] {S : Set E} {Ξ Δ : Finset E}
    {p : E → ℝ} (hS : Convex ℝ S) (hΞS : (Ξ : Set E) ⊆ S) (hp : IsFiniteProbDist Ξ p)
    (hΔ : Δ ⊆ Ξ) (hpos : 0 < cellProb p Δ) :
    cellMean p Δ ∈ S := by
  have hmem : ∀ ξ ∈ Δ, ξ ∈ S := fun ξ hξ ↦ hΞS (hΔ hξ)
  have hw0 : ∀ ξ ∈ Δ, 0 ≤ (cellProb p Δ)⁻¹ * p ξ := fun ξ hξ ↦
    mul_nonneg (inv_nonneg.mpr hpos.le) (hp.nonneg (hΔ hξ))
  have hw1 : ∑ ξ ∈ Δ, (cellProb p Δ)⁻¹ * p ξ = 1 := by
    rw [← Finset.mul_sum, ← cellProb_def, inv_mul_cancel₀ hpos.ne']
  have hcm := hS.sum_mem hw0 hw1 hmem
  rw [cellMean_apply, Finset.smul_sum]
  simpa [smul_smul] using hcm

end TotalExpectation

/-! ### 3. Huang–Ziemba–Ben-Tal partition-refined Jensen bounds -/

section PartitionJensen

section Extremes

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- **Exactness on the discrete singleton partition** `⊥ : Finpartition Ξ`: for any
weight function `p` on `Ξ` and any function `Q : E → ℝ`,
`partitionBound p Q ⊥ = finiteExpect Ξ p Q`. -/
theorem partitionBound_bot_eq_finiteExpect [DecidableEq E] {Ξ : Finset E} (p Q : E → ℝ) :
    partitionBound p Q (⊥ : Finpartition Ξ) = finiteExpect Ξ p Q := by
  rw [partitionBound_apply, Finpartition.parts_bot, Finset.sum_map, finiteExpect_apply]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  change cellProb p {ξ} * Q (cellMean p {ξ}) = p ξ * Q ξ
  rw [cellProb_apply, Finset.sum_singleton, cellMean_apply, cellProb_apply, Finset.sum_singleton,
    Finset.sum_singleton, smul_smul]
  by_cases h0 : p ξ = 0
  · simp [h0]
  · rw [inv_mul_cancel₀ h0, one_smul]

/-- **Mean-value specialization on the indiscrete partition**: for a probability distribution `p` on
a nonempty finite support `Ξ`, the one-cell partition `Finpartition.indiscrete` evaluates `Q` at the
overall expectation `cellMean p Ξ`. -/
theorem partitionBound_indiscrete_eq [DecidableEq E] {Ξ : Finset E} {p Q : E → ℝ}
    (hp : IsFiniteProbDist Ξ p) (hne : Ξ ≠ ⊥) :
    partitionBound p Q (Finpartition.indiscrete hne) = Q (cellMean p Ξ) := by
  rw [partitionBound_apply, Finpartition.indiscrete_parts, Finset.sum_singleton, cellProb_apply,
    hp.sum_eq_one, one_mul]

end Extremes

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Cellwise Jensen lower bound for a convex function `Q` on `S ⊇ Ξ`:
`cellProb p Δ * Q (cellMean p Δ) ≤ ∑ ξ ∈ Δ, p ξ * Q ξ`. -/
theorem cellProb_mul_le_sum_of_convexOn {S : Set E} {Ξ Δ : Finset E} {p Q : E → ℝ}
    (hQ : ConvexOn ℝ S Q) (hΞS : (Ξ : Set E) ⊆ S) (hp : IsFiniteProbDist Ξ p) (hΔ : Δ ⊆ Ξ) :
    cellProb p Δ * Q (cellMean p Δ) ≤ ∑ ξ ∈ Δ, p ξ * Q ξ := by
  rcases (cellProb_nonneg hp hΔ).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    have hsum : ∑ ξ ∈ Δ, p ξ * Q ξ = 0 :=
      Finset.sum_eq_zero fun ξ hξ ↦ by rw [eq_zero_of_cellProb_eq_zero hp hΔ h0.symm hξ, zero_mul]
    rw [hsum]
  · have hw0 : ∀ ξ ∈ Δ, 0 ≤ (cellProb p Δ)⁻¹ * p ξ := fun ξ hξ ↦
      mul_nonneg (inv_nonneg.mpr hpos.le) (hp.nonneg (hΔ hξ))
    have hw1 : ∑ ξ ∈ Δ, (cellProb p Δ)⁻¹ * p ξ = 1 := by
      rw [← Finset.mul_sum, ← cellProb_def, inv_mul_cancel₀ hpos.ne']
    have hmem : ∀ ξ ∈ Δ, ξ ∈ S := fun ξ hξ ↦ hΞS (hΔ hξ)
    have hj := hQ.map_sum_le hw0 hw1 hmem
    have hcm : (∑ ξ ∈ Δ, ((cellProb p Δ)⁻¹ * p ξ) • ξ) = cellMean p Δ := by
      rw [cellMean_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [smul_smul]
    rw [hcm] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hpos.le
    calc
      cellProb p Δ * Q (cellMean p Δ)
        ≤ cellProb p Δ * ∑ ξ ∈ Δ, ((cellProb p Δ)⁻¹ * p ξ) * Q ξ := by
            simpa [smul_eq_mul] using hmul
      _ = ∑ ξ ∈ Δ, p ξ * Q ξ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- Cellwise Jensen lower bound expressed with `cellExpect`: for `cellProb p Δ > 0`,
`Q (cellMean p Δ) ≤ cellExpect p Q Δ`. -/
theorem le_cellExpect_of_convexOn {S : Set E} {Ξ Δ : Finset E} {p Q : E → ℝ}
    (hQ : ConvexOn ℝ S Q) (hΞS : (Ξ : Set E) ⊆ S) (hp : IsFiniteProbDist Ξ p) (hΔ : Δ ⊆ Ξ)
    (hpos : 0 < cellProb p Δ) :
    Q (cellMean p Δ) ≤ cellExpect p Q Δ := by
  have h := cellProb_mul_le_sum_of_convexOn hQ hΞS hp hΔ
  rw [← cellProb_mul_cellExpect hp hΔ Q] at h
  exact le_of_mul_le_mul_left h hpos

/-- For any finite partition `Φ` of `Ξ` and any function `Q` convex on `S ⊇ Ξ`,
`partitionBound p Q Φ ≤ finiteExpect Ξ p Q`. -/
theorem partitionBound_le_finiteExpect [DecidableEq E] {S : Set E} {Ξ : Finset E} {p Q : E → ℝ}
    (hQ : ConvexOn ℝ S Q) (hΞS : (Ξ : Set E) ⊆ S) (hp : IsFiniteProbDist Ξ p)
    (Φ : Finpartition Ξ) :
    partitionBound p Q Φ ≤ finiteExpect Ξ p Q := by
  rw [partitionBound_apply, finiteExpect_apply, ← sum_parts_sum Φ (fun ξ ↦ p ξ * Q ξ)]
  exact Finset.sum_le_sum fun Δ hΔ ↦ cellProb_mul_le_sum_of_convexOn hQ hΞS hp (Φ.le hΔ)

/-- **Huang–Ziemba–Ben-Tal refinement monotonicity (convex lower bound)**: if `Φ₁` refines `Φ₂`
(`Φ₁ ≤ Φ₂`) and `Q` is convex on `S ⊇ Ξ`, then
`partitionBound p Q Φ₂ ≤ partitionBound p Q Φ₁`. -/
theorem partitionBound_antitone_of_convexOn [DecidableEq E] {S : Set E} {Ξ : Finset E}
    {p Q : E → ℝ} (hQ : ConvexOn ℝ S Q) (hΞS : (Ξ : Set E) ⊆ S) (hp : IsFiniteProbDist Ξ p)
    {Φ₁ Φ₂ : Finpartition Ξ} (hle : Φ₁ ≤ Φ₂) :
    partitionBound p Q Φ₂ ≤ partitionBound p Q Φ₁ := by
  rw [partitionBound_apply, partitionBound_apply, sum_parts_eq_sum_coarse hle]
  refine Finset.sum_le_sum fun Δ₂ hΔ₂ ↦ ?_
  set sub := Φ₁.parts.filter (fun Δ₁ ↦ Δ₁ ⊆ Δ₂)
  rcases (cellProb_nonneg hp (Φ₂.le hΔ₂)).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    have hsub0 : ∑ Δ₁ ∈ sub, cellProb p Δ₁ = 0 := by
      rw [sum_subcell_cellProb hle hΔ₂, ← h0]
    have hall0 : ∀ Δ₁ ∈ sub, cellProb p Δ₁ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun Δ₁ hΔ₁ ↦
        cellProb_nonneg hp (Φ₁.le (Finset.mem_filter.mp hΔ₁).1)).mp hsub0
    have hsum0 : ∑ Δ₁ ∈ sub, cellProb p Δ₁ * Q (cellMean p Δ₁) = 0 :=
      Finset.sum_eq_zero fun Δ₁ hΔ₁ ↦ by rw [hall0 Δ₁ hΔ₁, zero_mul]
    rw [hsum0]
  · set posSub := sub.filter (fun Δ₁ ↦ 0 < cellProb p Δ₁)
    have hpos_sum_prob : ∑ Δ₁ ∈ posSub, cellProb p Δ₁ = cellProb p Δ₂ := by
      rw [← sum_subcell_cellProb hle hΔ₂]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun Δ₁ hΔ₁ hnot ↦ ?_
      have hnn : 0 ≤ cellProb p Δ₁ := cellProb_nonneg hp (Φ₁.le (Finset.mem_filter.mp hΔ₁).1)
      have hle0 : cellProb p Δ₁ ≤ 0 := by
        by_contra hlt
        exact hnot (Finset.mem_filter.mpr ⟨hΔ₁, not_le.mp hlt⟩)
      exact le_antisymm hle0 hnn
    have hpos_sum_mean :
        ∑ Δ₁ ∈ posSub, cellProb p Δ₁ • cellMean p Δ₁ = cellProb p Δ₂ • cellMean p Δ₂ := by
      rw [← sum_subcell_cellProb_smul_cellMean hp hle hΔ₂]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun Δ₁ hΔ₁ hnot ↦ ?_
      have hnn : 0 ≤ cellProb p Δ₁ := cellProb_nonneg hp (Φ₁.le (Finset.mem_filter.mp hΔ₁).1)
      have hle0 : cellProb p Δ₁ ≤ 0 := by
        by_contra hlt
        exact hnot (Finset.mem_filter.mpr ⟨hΔ₁, not_le.mp hlt⟩)
      rw [le_antisymm hle0 hnn, zero_smul]
    have hw0 : ∀ Δ₁ ∈ posSub, 0 ≤ (cellProb p Δ₂)⁻¹ * cellProb p Δ₁ := fun Δ₁ hΔ₁ ↦
      mul_nonneg (inv_nonneg.mpr hpos.le) (Finset.mem_filter.mp hΔ₁).2.le
    have hw1 : ∑ Δ₁ ∈ posSub, (cellProb p Δ₂)⁻¹ * cellProb p Δ₁ = 1 := by
      rw [← Finset.mul_sum, hpos_sum_prob, inv_mul_cancel₀ hpos.ne']
    have hmem : ∀ Δ₁ ∈ posSub, cellMean p Δ₁ ∈ S := fun Δ₁ hΔ₁ ↦ by
      have hsubmem := Finset.mem_filter.mp hΔ₁
      exact cellMean_mem_of_convex hQ.1 hΞS hp (Φ₁.le (Finset.mem_filter.mp hsubmem.1).1) hsubmem.2
    have hj := hQ.map_sum_le hw0 hw1 hmem
    have hcm : (∑ Δ₁ ∈ posSub, ((cellProb p Δ₂)⁻¹ * cellProb p Δ₁) • cellMean p Δ₁) =
        cellMean p Δ₂ := by
      calc
        ∑ Δ₁ ∈ posSub, ((cellProb p Δ₂)⁻¹ * cellProb p Δ₁) • cellMean p Δ₁
          = (cellProb p Δ₂)⁻¹ • ∑ Δ₁ ∈ posSub, cellProb p Δ₁ • cellMean p Δ₁ := by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ (smul_smul _ _ _).symm
        _ = (cellProb p Δ₂)⁻¹ • (cellProb p Δ₂ • cellMean p Δ₂) := by rw [hpos_sum_mean]
        _ = cellMean p Δ₂ := by rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    rw [hcm] at hj
    have hmul : cellProb p Δ₂ * Q (cellMean p Δ₂) ≤ cellProb p Δ₂ * ∑ Δ₁ ∈ posSub,
        ((cellProb p Δ₂)⁻¹ * cellProb p Δ₁) * Q (cellMean p Δ₁) := by
      simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left hj hpos.le
    have hrhs : cellProb p Δ₂ * ∑ Δ₁ ∈ posSub,
        ((cellProb p Δ₂)⁻¹ * cellProb p Δ₁) * Q (cellMean p Δ₁) =
        ∑ Δ₁ ∈ sub, cellProb p Δ₁ * Q (cellMean p Δ₁) := by
      calc
        cellProb p Δ₂ * ∑ Δ₁ ∈ posSub, ((cellProb p Δ₂)⁻¹ * cellProb p Δ₁) * Q (cellMean p Δ₁)
          = ∑ Δ₁ ∈ posSub, cellProb p Δ₁ * Q (cellMean p Δ₁) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun Δ₁ _ ↦ ?_
              rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
        _ = ∑ Δ₁ ∈ sub, cellProb p Δ₁ * Q (cellMean p Δ₁) := by
              refine Finset.sum_subset (Finset.filter_subset _ _) fun Δ₁ hΔ₁ hnot ↦ ?_
              have hnn : 0 ≤ cellProb p Δ₁ :=
                cellProb_nonneg hp (Φ₁.le (Finset.mem_filter.mp hΔ₁).1)
              have hle0 : cellProb p Δ₁ ≤ 0 := by
                by_contra hlt
                exact hnot (Finset.mem_filter.mpr ⟨hΔ₁, not_le.mp hlt⟩)
              rw [le_antisymm hle0 hnn, zero_mul]
    exact hmul.trans_eq hrhs

/-- Cellwise Jensen upper bound for a concave function `Qtilde` on `S ⊇ Ξ`:
`∑ ξ ∈ Δ, p ξ * Qtilde ξ ≤ cellProb p Δ * Qtilde (cellMean p Δ)`. -/
theorem sum_le_cellProb_mul_of_concaveOn {S : Set E} {Ξ Δ : Finset E} {p Qtilde : E → ℝ}
    (hQ : ConcaveOn ℝ S Qtilde) (hΞS : (Ξ : Set E) ⊆ S) (hp : IsFiniteProbDist Ξ p)
    (hΔ : Δ ⊆ Ξ) :
    ∑ ξ ∈ Δ, p ξ * Qtilde ξ ≤ cellProb p Δ * Qtilde (cellMean p Δ) := by
  have h := cellProb_mul_le_sum_of_convexOn hQ.neg hΞS hp hΔ
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at h
  exact h

/-- Cellwise Jensen upper bound expressed with `cellExpect`: for `cellProb p Δ > 0`,
`cellExpect p Qtilde Δ ≤ Qtilde (cellMean p Δ)`. -/
theorem cellExpect_le_of_concaveOn {S : Set E} {Ξ Δ : Finset E} {p Qtilde : E → ℝ}
    (hQ : ConcaveOn ℝ S Qtilde) (hΞS : (Ξ : Set E) ⊆ S) (hp : IsFiniteProbDist Ξ p) (hΔ : Δ ⊆ Ξ)
    (hpos : 0 < cellProb p Δ) :
    cellExpect p Qtilde Δ ≤ Qtilde (cellMean p Δ) := by
  have h := sum_le_cellProb_mul_of_concaveOn hQ hΞS hp hΔ
  rw [← cellProb_mul_cellExpect hp hΔ Qtilde] at h
  exact le_of_mul_le_mul_left h hpos

/-- For any finite partition `Φ` of `Ξ` and any function `Qtilde` concave on `S ⊇ Ξ`,
`finiteExpect Ξ p Qtilde ≤ partitionBound p Qtilde Φ`. -/
theorem finiteExpect_le_partitionBound_of_concaveOn [DecidableEq E] {S : Set E} {Ξ : Finset E}
    {p Qtilde : E → ℝ} (hQ : ConcaveOn ℝ S Qtilde) (hΞS : (Ξ : Set E) ⊆ S)
    (hp : IsFiniteProbDist Ξ p) (Φ : Finpartition Ξ) :
    finiteExpect Ξ p Qtilde ≤ partitionBound p Qtilde Φ := by
  have h := partitionBound_le_finiteExpect hQ.neg hΞS hp Φ
  simp only [partitionBound_apply, finiteExpect_apply, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib, neg_le_neg_iff] at h
  exact h

/-- **Huang–Ziemba–Ben-Tal refinement monotonicity (concave upper bound)**: if `Φ₁` refines `Φ₂`
(`Φ₁ ≤ Φ₂`) and `Qtilde` is concave on `S ⊇ Ξ`, then
`partitionBound p Qtilde Φ₁ ≤ partitionBound p Qtilde Φ₂`. -/
theorem partitionBound_mono_of_concaveOn [DecidableEq E] {S : Set E} {Ξ : Finset E}
    {p Qtilde : E → ℝ} (hQ : ConcaveOn ℝ S Qtilde) (hΞS : (Ξ : Set E) ⊆ S)
    (hp : IsFiniteProbDist Ξ p) {Φ₁ Φ₂ : Finpartition Ξ} (hle : Φ₁ ≤ Φ₂) :
    partitionBound p Qtilde Φ₁ ≤ partitionBound p Qtilde Φ₂ := by
  have h := partitionBound_antitone_of_convexOn hQ.neg hΞS hp hle
  simp only [partitionBound_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
    neg_le_neg_iff] at h
  exact h

end PartitionJensen

/-! ### 4. Minimax order preservation under pointwise bounds -/

section MinimaxOrder

variable {X V : Type*}

/-- Pointwise inequality `f v ≤ g v` on a nonempty set `V₀` transfers to `sSup` whenever `g '' V₀`
is bounded above. -/
theorem sSup_le_sSup_of_forall_le {V₀ : Set V} {f g : V → ℝ}
    (hV₀ : V₀.Nonempty) (hBdd : BddAbove (g '' V₀)) (hle : ∀ v ∈ V₀, f v ≤ g v) :
    sSup (f '' V₀) ≤ sSup (g '' V₀) := by
  refine csSup_le (hV₀.image f) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact (hle v hv).trans (le_csSup hBdd ⟨v, hv, rfl⟩)

/-- Pointwise inequality `f x v ≤ g x v` on `X₀ × V₀` transfers to the minimax value
`sInf_{x ∈ X₀} sSup_{v ∈ V₀}`. -/
theorem sInf_sSup_le_sInf_sSup_of_forall_le {X₀ : Set X} {V₀ : Set V} {f g : X → V → ℝ}
    (hX₀ : X₀.Nonempty) (hV₀ : V₀.Nonempty)
    (hBddG : ∀ x ∈ X₀, BddAbove (g x '' V₀))
    (hBddInf : BddBelow ((fun x ↦ sSup (f x '' V₀)) '' X₀))
    (hle : ∀ x ∈ X₀, ∀ v ∈ V₀, f x v ≤ g x v) :
    sInf ((fun x ↦ sSup (f x '' V₀)) '' X₀) ≤ sInf ((fun x ↦ sSup (g x '' V₀)) '' X₀) := by
  refine le_csInf (hX₀.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (csInf_le hBddInf ⟨x, hx, rfl⟩).trans
    (sSup_le_sSup_of_forall_le hV₀ (hBddG x hx) (hle x hx))

/-- Enlarging the inner maximization set `V₁ ⊆ V₂` cannot decrease the minimax value
`sInf_{x ∈ X₀} sSup_{v ∈ Vᵢ} h x v`. -/
theorem sInf_sSup_mono_inner {X₀ : Set X} {V₁ V₂ : Set V} {h : X → V → ℝ}
    (hX₀ : X₀.Nonempty) (hV₁ : V₁.Nonempty) (hSub : V₁ ⊆ V₂)
    (hBdd₂ : ∀ x ∈ X₀, BddAbove (h x '' V₂))
    (hBddInf₁ : BddBelow ((fun x ↦ sSup (h x '' V₁)) '' X₀)) :
    sInf ((fun x ↦ sSup (h x '' V₁)) '' X₀) ≤ sInf ((fun x ↦ sSup (h x '' V₂)) '' X₀) := by
  refine le_csInf (hX₀.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hsup : sSup (h x '' V₁) ≤ sSup (h x '' V₂) :=
    csSup_le_csSup (hBdd₂ x hx) (hV₁.image _) (Set.image_mono hSub)
  exact (csInf_le hBddInf₁ ⟨x, hx, rfl⟩).trans hsup

end MinimaxOrder

/-! ### 5. Probability-weighted cellwise error and binary partition refinement -/

section CellErrorAndRefine

variable {E : Type*}

/-- Probability-weighted approximation error of a cell `Δ` relative to an upper-bound estimator
`ub : Finset E → ℝ`. -/
noncomputable def cellApproxError [AddCommMonoid E] [Module ℝ E]
    (p Q : E → ℝ) (ub : Finset E → ℝ) (Δ : Finset E) : ℝ :=
  cellProb p Δ * (ub Δ - Q (cellMean p Δ))

lemma cellApproxError_def [AddCommMonoid E] [Module ℝ E]
    (p Q : E → ℝ) (ub : Finset E → ℝ) (Δ : Finset E) :
    cellApproxError p Q ub Δ = cellProb p Δ * (ub Δ - Q (cellMean p Δ)) := rfl

@[simp, grind =] lemma cellApproxError_apply [AddCommMonoid E] [Module ℝ E]
    (p Q : E → ℝ) (ub : Finset E → ℝ) (Δ : Finset E) :
    cellApproxError p Q ub Δ = cellProb p Δ * (ub Δ - Q (cellMean p Δ)) := rfl

/-- If `Q` is convex on `S ⊇ Ξ` and `ub Δ` upper-bounds `cellExpect p Q Δ` whenever
`0 < cellProb p Δ`, then `0 ≤ cellApproxError p Q ub Δ`. -/
theorem cellApproxError_nonneg [AddCommGroup E] [Module ℝ E] {S : Set E} {Ξ Δ : Finset E}
    {p Q : E → ℝ} {ub : Finset E → ℝ}
    (hQ : ConvexOn ℝ S Q) (hΞS : (Ξ : Set E) ⊆ S) (hp : IsFiniteProbDist Ξ p) (hΔ : Δ ⊆ Ξ)
    (hub : 0 < cellProb p Δ → cellExpect p Q Δ ≤ ub Δ) :
    0 ≤ cellApproxError p Q ub Δ := by
  rw [cellApproxError_apply]
  rcases (cellProb_nonneg hp hΔ).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
  · refine mul_nonneg hpos.le (sub_nonneg.mpr ?_)
    exact (le_cellExpect_of_convexOn hQ hΞS hp hΔ hpos).trans (hub hpos)

/-- Summing `cellApproxError` across all cells of `Φ` upper-bounds the global approximation gap
`finiteExpect Ξ p Q - partitionBound p Q Φ`. -/
theorem finiteExpect_sub_partitionBound_le_sum_cellApproxError [DecidableEq E] [AddCommMonoid E]
    [Module ℝ E] {Ξ : Finset E} {p Q : E → ℝ} {ub : Finset E → ℝ}
    (hp : IsFiniteProbDist Ξ p) (Φ : Finpartition Ξ)
    (hub : ∀ Δ ∈ Φ.parts, 0 < cellProb p Δ → cellExpect p Q Δ ≤ ub Δ) :
    finiteExpect Ξ p Q - partitionBound p Q Φ ≤ ∑ Δ ∈ Φ.parts, cellApproxError p Q ub Δ := by
  rw [finiteExpect_eq_sum_cellProb_mul_cellExpect hp Q Φ, partitionBound_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun Δ hΔ ↦ ?_
  rw [cellApproxError_apply, ← mul_sub]
  rcases (cellProb_nonneg hp (Φ.le hΔ)).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hub Δ hΔ hpos) _) hpos.le

/-- If every cell error on `Φ.parts` is at most `ε`, the total cell error sum is at most
`Φ.parts.card * ε`. -/
theorem sum_cellApproxError_le_card_mul_max [DecidableEq E] [AddCommMonoid E] [Module ℝ E]
    {Ξ : Finset E} (Φ : Finpartition Ξ) {p Q : E → ℝ} {ub : Finset E → ℝ} {ε : ℝ}
    (hmax : ∀ Δ ∈ Φ.parts, cellApproxError p Q ub Δ ≤ ε) :
    ∑ Δ ∈ Φ.parts, cellApproxError p Q ub Δ ≤ (Φ.parts.card : ℝ) * ε := by
  calc
    ∑ Δ ∈ Φ.parts, cellApproxError p Q ub Δ ≤ ∑ _Δ ∈ Φ.parts, ε := Finset.sum_le_sum hmax
    _ = (Φ.parts.card : ℝ) * ε := by simp

/-- Splitting one cell `Δ₀ ∈ Φ.parts` by a predicate `R : E → Prop` whose true and false halves on
`Δ₀` are both nonempty produces a refined `Finpartition Ξ`. -/
noncomputable def refineBinary [DecidableEq E] {Ξ : Finset E} (Φ : Finpartition Ξ)
    (Δ₀ : Finset E) (hΔ₀ : Δ₀ ∈ Φ.parts) (R : E → Prop) [DecidablePred R]
    (h0 : (Δ₀.filter fun ξ ↦ ¬ R ξ).Nonempty) (h1 : (Δ₀.filter R).Nonempty) :
    Finpartition Ξ where
  parts := (Φ.parts.erase Δ₀) ∪ {Δ₀.filter fun ξ ↦ ¬ R ξ, Δ₀.filter R}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hne
    rw [Finset.coe_union, Set.mem_union] at hA hB
    have hdisj01 : Disjoint (Δ₀.filter fun ξ ↦ ¬ R ξ) (Δ₀.filter R) := by
      rw [Finset.disjoint_left]
      intro ξ hξ0 hξ1
      exact (Finset.mem_filter.mp hξ0).2 (Finset.mem_filter.mp hξ1).2
    have hdisj_erase : ∀ C ∈ Φ.parts.erase Δ₀,
        Disjoint C (Δ₀.filter fun ξ ↦ ¬ R ξ) ∧ Disjoint C (Δ₀.filter R) := fun C hC ↦ by
      have hC' := Finset.mem_erase.mp hC
      have hd := Φ.supIndep.pairwiseDisjoint hC'.2 hΔ₀ hC'.1
      exact ⟨hd.mono_right (Finset.filter_subset _ _), hd.mono_right (Finset.filter_subset _ _)⟩
    rcases hA with hA | hA <;> rcases hB with hB | hB
    · exact Φ.supIndep.pairwiseDisjoint (Finset.mem_of_mem_erase hA)
        (Finset.mem_of_mem_erase hB) hne
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl
      · exact (hdisj_erase A hA).1
      · exact (hdisj_erase A hA).2
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl
      · exact (hdisj_erase B hB).1.symm
      · exact (hdisj_erase B hB).2.symm
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact absurd rfl hne
      · exact hdisj01
      · exact hdisj01.symm
      · exact absurd rfl hne
  sup_parts := by
    rw [Finset.sup_union, Finset.sup_insert, Finset.sup_singleton, id_eq, id_eq]
    have hunion : (Δ₀.filter fun ξ ↦ ¬ R ξ) ⊔ (Δ₀.filter R) = Δ₀ := by
      ext ξ
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    rw [hunion]
    calc
      (Φ.parts.erase Δ₀).sup id ⊔ Δ₀ = (insert Δ₀ (Φ.parts.erase Δ₀)).sup id := by
        rw [Finset.sup_insert, id_eq, sup_comm]
      _ = Φ.parts.sup id := by rw [Finset.insert_erase hΔ₀]
      _ = Ξ := Φ.sup_parts
  bot_notMem := by
    intro hbot
    rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hbot
    rcases hbot with hbot | hbot | hbot
    · exact Φ.bot_notMem (Finset.mem_of_mem_erase hbot)
    · exact h0.ne_empty hbot.symm
    · exact h1.ne_empty hbot.symm

lemma refineBinary_parts [DecidableEq E] {Ξ : Finset E} (Φ : Finpartition Ξ)
    (Δ₀ : Finset E) (hΔ₀ : Δ₀ ∈ Φ.parts) (R : E → Prop) [DecidablePred R]
    (h0 : (Δ₀.filter fun ξ ↦ ¬ R ξ).Nonempty) (h1 : (Δ₀.filter R).Nonempty) :
    (refineBinary Φ Δ₀ hΔ₀ R h0 h1).parts =
      (Φ.parts.erase Δ₀) ∪ {Δ₀.filter fun ξ ↦ ¬ R ξ, Δ₀.filter R} := rfl

/-- `refineBinary` produces a refinement (`≤`) of `Φ`. -/
theorem refineBinary_le [DecidableEq E] {Ξ : Finset E} (Φ : Finpartition Ξ)
    (Δ₀ : Finset E) (hΔ₀ : Δ₀ ∈ Φ.parts) (R : E → Prop) [DecidablePred R]
    (h0 : (Δ₀.filter fun ξ ↦ ¬ R ξ).Nonempty) (h1 : (Δ₀.filter R).Nonempty) :
    refineBinary Φ Δ₀ hΔ₀ R h0 h1 ≤ Φ := by
  intro Δ hΔ
  rw [refineBinary_parts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hΔ
  rcases hΔ with hΔ | rfl | rfl
  · exact ⟨Δ, Finset.mem_of_mem_erase hΔ, le_rfl⟩
  · exact ⟨Δ₀, hΔ₀, Finset.filter_subset _ _⟩
  · exact ⟨Δ₀, hΔ₀, Finset.filter_subset _ _⟩

/-- `refineBinary` produces a strict refinement of `Φ`. -/
theorem isStrictRefinement_refineBinary [DecidableEq E] {Ξ : Finset E} (Φ : Finpartition Ξ)
    (Δ₀ : Finset E) (hΔ₀ : Δ₀ ∈ Φ.parts) (R : E → Prop) [DecidablePred R]
    (h0 : (Δ₀.filter fun ξ ↦ ¬ R ξ).Nonempty) (h1 : (Δ₀.filter R).Nonempty) :
    IsStrictRefinement (refineBinary Φ Δ₀ hΔ₀ R h0 h1) Φ := by
  refine ⟨refineBinary_le Φ Δ₀ hΔ₀ R h0 h1, Δ₀.filter fun ξ ↦ ¬ R ξ, ?_, Δ₀, hΔ₀, ?_⟩
  · rw [refineBinary_parts, Finset.mem_union]
    exact Or.inr (Finset.mem_insert_self _ _)
  · rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
    obtain ⟨ξ, hξ⟩ := h1
    have hmem : ξ ∈ Δ₀.filter fun ξ ↦ ¬ R ξ := heq.symm ▸ (Finset.mem_filter.mp hξ).1
    exact (Finset.mem_filter.mp hmem).2 (Finset.mem_filter.mp hξ).2

/-- Splitting one cell increases the number of partition cells by exactly `1`. -/
theorem card_parts_refineBinary [DecidableEq E] {Ξ : Finset E} (Φ : Finpartition Ξ)
    (Δ₀ : Finset E) (hΔ₀ : Δ₀ ∈ Φ.parts) (R : E → Prop) [DecidablePred R]
    (h0 : (Δ₀.filter fun ξ ↦ ¬ R ξ).Nonempty) (h1 : (Δ₀.filter R).Nonempty) :
    (refineBinary Φ Δ₀ hΔ₀ R h0 h1).parts.card = Φ.parts.card + 1 := by
  rw [refineBinary_parts]
  have hne01 : (Δ₀.filter fun ξ ↦ ¬ R ξ) ≠ Δ₀.filter R := by
    intro heq
    obtain ⟨ξ, hξ⟩ := h1
    have hmem : ξ ∈ Δ₀.filter fun ξ ↦ ¬ R ξ := heq ▸ hξ
    exact (Finset.mem_filter.mp hmem).2 (Finset.mem_filter.mp hξ).2
  have hdisj : Disjoint (Φ.parts.erase Δ₀) {Δ₀.filter fun ξ ↦ ¬ R ξ, Δ₀.filter R} := by
    rw [Finset.disjoint_right]
    intro C hC hmem
    have hC' := Finset.mem_erase.mp hmem
    have hd := Φ.supIndep.pairwiseDisjoint hC'.2 hΔ₀ hC'.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · obtain ⟨ξ, hξ⟩ := h0
      exact Finset.disjoint_left.mp hd hξ (Finset.mem_filter.mp hξ).1
    · obtain ⟨ξ, hξ⟩ := h1
      exact Finset.disjoint_left.mp hd hξ (Finset.mem_filter.mp hξ).1
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hΔ₀, Finset.card_pair hne01]
  have hpos : 1 ≤ Φ.parts.card := Finset.card_pos.mpr ⟨Δ₀, hΔ₀⟩
  omega

end CellErrorAndRefine

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete two-point witness on `{0, 2} ⊆ ℝ` with `Q(t) = t^2` showing strict tightening of the
convex partition lower bound under refinement (`1 < 2`). -/
theorem exists_nontrivial_partitionBound_strict_tightening :
    ∃ (Ξ : Finset ℝ) (p Q : ℝ → ℝ) (Φ₁ Φ₂ : Finpartition Ξ),
      IsFiniteProbDist Ξ p ∧ ConvexOn ℝ Set.univ Q ∧ IsStrictRefinement Φ₁ Φ₂ ∧
        partitionBound p Q Φ₂ < partitionBound p Q Φ₁ ∧
        partitionBound p Q Φ₁ = finiteExpect Ξ p Q := by
  let Ξ : Finset ℝ := {0, 2}
  let p : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let Q : ℝ → ℝ := fun t ↦ t ^ 2
  have hne : Ξ ≠ ⊥ := by simp [Ξ]
  let Φ₁ : Finpartition Ξ := ⊥
  let Φ₂ : Finpartition Ξ := Finpartition.indiscrete hne
  have hp : IsFiniteProbDist Ξ p := by
    refine ⟨fun _ _ ↦ by positivity, ?_⟩
    have h02 : (0 : ℝ) ≠ 2 := by norm_num
    rw [Finset.sum_pair h02]
    norm_num [p]
  have hQ : ConvexOn ℝ Set.univ Q := Even.convexOn_pow (by decide : Even 2)
  have hstrict : IsStrictRefinement Φ₁ Φ₂ := by
    refine ⟨bot_le, {0}, ?_, Ξ, ?_, ?_⟩
    · simp [Φ₁, Ξ]
    · simp [Φ₂]
    · rw [Finset.ssubset_iff_subset_ne]
      refine ⟨by simp [Ξ], fun heq ↦ ?_⟩
      have h2 : (2 : ℝ) ∈ ({0} : Finset ℝ) := heq ▸ by simp [Ξ]
      norm_num at h2
  have h1 : partitionBound p Q Φ₁ = finiteExpect Ξ p Q :=
    partitionBound_bot_eq_finiteExpect p Q
  have hexp : finiteExpect Ξ p Q = 2 := by
    have h02 : (0 : ℝ) ≠ 2 := by norm_num
    rw [finiteExpect_apply, Finset.sum_pair h02]
    norm_num [p, Q]
  have hmean : cellMean p Ξ = 1 := by
    have h02 : (0 : ℝ) ≠ 2 := by norm_num
    rw [cellMean_apply, cellProb_apply, Finset.sum_pair h02, Finset.sum_pair h02]
    norm_num [p]
  have h2 : partitionBound p Q Φ₂ = 1 := by
    rw [partitionBound_indiscrete_eq hp hne, hmean]
    norm_num [Q]
  refine ⟨Ξ, p, Q, Φ₁, Φ₂, hp, hQ, hstrict, ?_, h1⟩
  rw [h2, h1, hexp]
  norm_num

/-- Concrete two-point witness on `{0, 2} ⊆ ℝ` with `Qtilde(t) = -t^2` showing strict tightening of
the concave partition upper bound under refinement (`-2 < -1`). -/
theorem exists_nontrivial_concave_partitionBound_strict_tightening :
    ∃ (Ξ : Finset ℝ) (p Qtilde : ℝ → ℝ) (Φ₁ Φ₂ : Finpartition Ξ),
      IsFiniteProbDist Ξ p ∧ ConcaveOn ℝ Set.univ Qtilde ∧ IsStrictRefinement Φ₁ Φ₂ ∧
        partitionBound p Qtilde Φ₁ < partitionBound p Qtilde Φ₂ ∧
        partitionBound p Qtilde Φ₁ = finiteExpect Ξ p Qtilde := by
  obtain ⟨Ξ, p, Q, Φ₁, Φ₂, hp, hQ, hstrict, hlt, heq⟩ :=
    exists_nontrivial_partitionBound_strict_tightening
  refine ⟨Ξ, p, -Q, Φ₁, Φ₂, hp, hQ.neg, hstrict, ?_, ?_⟩
  · simp only [partitionBound_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
      neg_lt_neg_iff]
    exact hlt
  · simp only [partitionBound_apply, finiteExpect_apply, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib, neg_inj]
    exact heq

/-- Sharpness witness: the convex refinement monotonicity
`partitionBound p f Φ₂ ≤ partitionBound p f Φ₁` fails without convexity (`f(t) = -t^2` on `{0, 2}`).
-/
theorem exists_nonconvex_partitionBound_refinement_fails :
    ∃ (Ξ : Finset ℝ) (p f : ℝ → ℝ) (Φ₁ Φ₂ : Finpartition Ξ),
      IsFiniteProbDist Ξ p ∧ Φ₁ ≤ Φ₂ ∧
        ¬ (partitionBound p f Φ₂ ≤ partitionBound p f Φ₁) := by
  obtain ⟨Ξ, p, Qtilde, Φ₁, Φ₂, hp, _, hstrict, hlt, _⟩ :=
    exists_nontrivial_concave_partitionBound_strict_tightening
  exact ⟨Ξ, p, Qtilde, Φ₁, Φ₂, hp, hstrict.le, not_le.mpr hlt⟩

end Witnesses

end Optimization
