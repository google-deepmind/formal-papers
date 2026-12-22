/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Finite-Constraint Hard-Margin Conic and Normed Optimization

Paper-independent theory for finite-constraint hard-margin optimization over closed (possibly
nonconvex, e.g. bounded-rank) constraint sets in real inner product spaces and matrix spaces,
covering both strictly convex Euclidean/Frobenius norms and non-strictly-convex norms such as the
matrix nuclear norm:

1. **Hard-margin feasibility, optimal value, and optimality predicates (`Optimization`)**:
   - `Optimization.HardMarginFeasible`, `Optimization.hardMarginSet`,
     `Optimization.hardMarginOptVal`, and `Optimization.IsHardMarginOptimal` over an arbitrary
     constraint set `C : Set E` and constraint family `A : ι → E` in a real inner product space `E`.
   - Complete `_def`, `_iff`, membership, subset, monotonicity, closedness
     (`isClosed_hardMarginSet`), convexity (`convex_hardMarginSet`), and nonzero-feasibility
     lemmas.
2. **Coercivity, compact sublevels, attainment, uniqueness, and margin-violation gap**:
   - Finite-dimensional positive-definite positively-homogeneous coercivity
     (`Optimization.exists_pos_mul_norm_le_of_continuous_posHom`) and compact sublevel slices
     (`Optimization.isCompact_hardMarginSet_inter_le`).
   - Existence of hard-margin minimizers (`Optimization.exists_isHardMarginOptimal`,
     `Optimization.exists_isHardMarginOptimal_and_eq`,
     `Optimization.exists_isHardMarginOptimal_of_posHom`,
     `Optimization.exists_isHardMarginOptimal_norm`) and strict positivity of the optimal value
     (`Optimization.hardMarginOptVal_pos_of_nonempty`).
   - Strict uniqueness under an inner-product norm on convex constraint sets via the parallelogram
     law (`Optimization.unique_isHardMarginOptimal_norm`,
     `Optimization.existsUnique_isHardMarginOptimal_norm`).
   - Compactness-based strict margin-violation gap
     (`Optimization.exists_margin_suboptimal_of_dist_ge` and
     `Optimization.exists_margin_suboptimal_of_dist_ge_unique_norm`): any competitor `W' ∈ C` with
     objective value at most `hardMarginOptVal` at uniform distance `≥ δ > 0` from the optimal
     set violates at least one margin constraint by a uniform slack `ν > 0`.
3. **Matrix rank closedness, full row-rank feasibility, and bounded-rank attainment (`Matrix`)**:
   - Closedness of bounded-rank matrix sets `{A : Matrix m n ℝ | A.rank ≤ r}`
     (`Matrix.isClosed_rank_le`), surjectivity of full row-rank real matrices
     (`Matrix.exists_mulVec_eq_one_of_rank_eq_card`,
     `Matrix.exists_forall_one_le_of_rank_eq_card`), orthonormal-basis feasibility lifting
     (`Matrix.hardMarginFeasible_of_orthonormalBasis_rank_eq_card`), and bounded-rank hard-margin
     attainment for coercive continuous objectives and the nuclear seminorm
     (`Matrix.exists_isHardMarginOptimal_rank_le`,
     `Matrix.exists_isHardMarginOptimal_nuclear_rank_le`).
4. **Planar and `2 × 2` matrix witnesses**:
   - Concrete `EuclideanSpace ℝ (Fin 2)` positive attainment and uniqueness for `‖·‖`,
     non-uniqueness for the `ℓ₁` norm, explicit quadratic margin-violation gap `ν = δ ^ 2 / 4`,
     full row-rank `2 × 2` linear feasibility, and nonconvex rank-at-most-1 matrix attainment.

## Main declarations

- `Optimization.HardMarginFeasible`, `Optimization.hardMarginSet`, `Optimization.hardMarginOptVal`,
  `Optimization.IsHardMarginOptimal`, `Optimization.convex_hardMarginSet`,
  `Optimization.isClosed_hardMarginSet`.
- `Optimization.exists_pos_mul_norm_le_of_continuous_posHom`,
  `Optimization.isCompact_hardMarginSet_inter_le`, `Optimization.exists_isHardMarginOptimal`,
  `Optimization.exists_isHardMarginOptimal_and_eq`,
  `Optimization.exists_isHardMarginOptimal_of_posHom`,
  `Optimization.exists_isHardMarginOptimal_norm`, `Optimization.hardMarginOptVal_pos_of_nonempty`,
  `Optimization.hardMarginOptVal_pos_of_isHardMarginOptimal`.
- `Optimization.unique_isHardMarginOptimal_norm`,
  `Optimization.existsUnique_isHardMarginOptimal_norm`,
  `Optimization.exists_margin_suboptimal_of_dist_ge`,
  `Optimization.exists_margin_suboptimal_of_dist_ge_unique_norm`.
- `Matrix.isClosed_rank_le`, `Matrix.exists_mulVec_eq_one_of_rank_eq_card`,
  `Matrix.exists_forall_one_le_of_rank_eq_card`,
  `Matrix.hardMarginFeasible_of_orthonormalBasis_rank_eq_card`,
  `Matrix.hardMarginFeasible_of_matrix_rank_eq_card`,
  `Matrix.exists_isHardMarginOptimal_rank_le`,
  `Matrix.exists_isHardMarginOptimal_nuclear_rank_le`.
- `Optimization.fin2_euclidean_hardMargin_unique_witness`,
  `Optimization.fin2_l1_hardMargin_nonunique_witness`,
  `Optimization.fin2_euclidean_hardMargin_gap_witness`,
  `Matrix.fin2_matrix_full_row_rank_witness`,
  `Matrix.fin2_matrix_rank_one_nonconvex_witness`.

## References

* Davoud Ataee Tarzanagh, Yingcong Li, Christos Thrampoulidis, Samet Oymak, *Transformers as
  Support Vector Machines*, arXiv:2308.16898 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Optimization

/-! ### 1. Hard-Margin Feasibility, Optimal Value, and Optimality Predicates -/

section CoreDefinitions

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A constraint set `C : Set E` and linear measurement family `A : ι → E` are *hard-margin
feasible* if there exists `W ∈ C` satisfying `1 ≤ ⟪A j, W⟫` for every `j : ι`. -/
def HardMarginFeasible (C : Set E) (A : ι → E) : Prop :=
  ∃ W ∈ C, ∀ j : ι, 1 ≤ ⟪A j, W⟫

/-- Definitional equality for `Optimization.HardMarginFeasible`. -/
lemma hardMarginFeasible_def (C : Set E) (A : ι → E) :
    HardMarginFeasible C A = (∃ W ∈ C, ∀ j : ι, 1 ≤ ⟪A j, W⟫) := rfl

/-- Characterization of `Optimization.HardMarginFeasible`. -/
@[simp, grind =] lemma hardMarginFeasible_iff {C : Set E} {A : ι → E} :
    HardMarginFeasible C A ↔ ∃ W ∈ C, ∀ j : ι, 1 ≤ ⟪A j, W⟫ := .rfl

/-- The *hard-margin feasible set* `{W ∈ C | ∀ j : ι, 1 ≤ ⟪A j, W⟫}`. -/
def hardMarginSet (C : Set E) (A : ι → E) : Set E :=
  {W ∈ C | ∀ j : ι, 1 ≤ ⟪A j, W⟫}

/-- Definitional equality for `Optimization.hardMarginSet`. -/
lemma hardMarginSet_def (C : Set E) (A : ι → E) :
    hardMarginSet C A = {W ∈ C | ∀ j : ι, 1 ≤ ⟪A j, W⟫} := rfl

/-- Membership characterization for `Optimization.hardMarginSet`. -/
@[simp, grind =] lemma mem_hardMarginSet {C : Set E} {A : ι → E} {W : E} :
    W ∈ hardMarginSet C A ↔ W ∈ C ∧ ∀ j : ι, 1 ≤ ⟪A j, W⟫ := .rfl

/-- Hard-margin feasibility is equivalent to nonemptiness of `Optimization.hardMarginSet`. -/
theorem hardMarginFeasible_iff_nonempty {C : Set E} {A : ι → E} :
    HardMarginFeasible C A ↔ (hardMarginSet C A).Nonempty :=
  ⟨fun ⟨W, hWC, hW⟩ ↦ ⟨W, hWC, hW⟩, fun ⟨W, hWC, hW⟩ ↦ ⟨W, hWC, hW⟩⟩

/-- Every hard-margin feasible point belongs to the ambient constraint set `C`. -/
theorem hardMarginSet_subset (C : Set E) (A : ι → E) : hardMarginSet C A ⊆ C :=
  fun _ hW ↦ hW.1

/-- Set-intersection decomposition of `Optimization.hardMarginSet`. -/
theorem hardMarginSet_eq_inter (C : Set E) (A : ι → E) :
    hardMarginSet C A = C ∩ ⋂ j : ι, {W : E | 1 ≤ ⟪A j, W⟫} := by
  ext W
  simp only [mem_hardMarginSet, mem_inter_iff, mem_iInter, mem_ofPred_eq]

/-- Monotonicity of `Optimization.hardMarginSet` in the constraint set `C`. -/
theorem hardMarginSet_mono_set {C₁ C₂ : Set E} (hC : C₁ ⊆ C₂) (A : ι → E) :
    hardMarginSet C₁ A ⊆ hardMarginSet C₂ A :=
  fun _ hW ↦ ⟨hC hW.1, hW.2⟩

/-- Monotonicity of `Optimization.HardMarginFeasible` in the constraint set `C`. -/
theorem hardMarginFeasible_mono_set {C₁ C₂ : Set E} (hC : C₁ ⊆ C₂) (A : ι → E) :
    HardMarginFeasible C₁ A → HardMarginFeasible C₂ A :=
  fun ⟨W, hWC, hW⟩ ↦ ⟨W, hC hWC, hW⟩

/-- Antitonicity of `Optimization.hardMarginSet` under reindexing / subsampling constraints. -/
theorem hardMarginSet_comp {ι' : Type*} (C : Set E) (A : ι → E) (f : ι' → ι) :
    hardMarginSet C A ⊆ hardMarginSet C (A ∘ f) :=
  fun _ hW ↦ ⟨hW.1, fun j' ↦ hW.2 (f j')⟩

/-- Subsampling or reindexing constraints preserves `Optimization.HardMarginFeasible`. -/
theorem hardMarginFeasible_comp {ι' : Type*} (C : Set E) (A : ι → E) (f : ι' → ι) :
    HardMarginFeasible C A → HardMarginFeasible C (A ∘ f) :=
  fun ⟨W, hWC, hW⟩ ↦ ⟨W, hWC, fun j' ↦ hW (f j')⟩

/-- If `C` is closed, then `Optimization.hardMarginSet C A` is closed. -/
theorem isClosed_hardMarginSet {C : Set E} (hC : IsClosed C) (A : ι → E) :
    IsClosed (hardMarginSet C A) := by
  rw [hardMarginSet_eq_inter]
  refine hC.inter (isClosed_iInter fun j ↦ ?_)
  exact isClosed_le continuous_const (continuous_const.inner continuous_id)

/-- If `C` is convex, then `Optimization.hardMarginSet C A` is convex. -/
theorem convex_hardMarginSet {C : Set E} (hC : Convex ℝ C) (A : ι → E) :
    Convex ℝ (hardMarginSet C A) := by
  rintro W₁ ⟨hW₁C, hW₁⟩ W₂ ⟨hW₂C, hW₂⟩ a b ha hb hab
  refine ⟨hC hW₁C hW₂C ha hb hab, fun j ↦ ?_⟩
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc
    (1 : ℝ) = a * 1 + b * 1 := by linear_combination -hab
    _ ≤ a * ⟪A j, W₁⟫ + b * ⟪A j, W₂⟫ :=
      add_le_add (mul_le_mul_of_nonneg_left (hW₁ j) ha) (mul_le_mul_of_nonneg_left (hW₂ j) hb)

/-- Whenever `ι` is nonempty, no element of `Optimization.hardMarginSet C A` can be zero. -/
theorem ne_zero_of_mem_hardMarginSet [Nonempty ι] {C : Set E} {A : ι → E} {W : E}
    (hW : W ∈ hardMarginSet C A) : W ≠ 0 := by
  rintro rfl
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have h1 := hW.2 j₀
  rw [inner_zero_right] at h1
  linarith

/-- The *hard-margin optimal value* `inf {φ W | W ∈ hardMarginSet C A}`. -/
noncomputable def hardMarginOptVal (φ : E → ℝ) (C : Set E) (A : ι → E) : ℝ :=
  sInf (φ '' hardMarginSet C A)

/-- Definitional equality for `Optimization.hardMarginOptVal`. -/
lemma hardMarginOptVal_def (φ : E → ℝ) (C : Set E) (A : ι → E) :
    hardMarginOptVal φ C A = sInf (φ '' hardMarginSet C A) := rfl

/-- Upper bound on `Optimization.hardMarginOptVal` from any feasible point. -/
theorem hardMarginOptVal_le_of_mem {φ : E → ℝ} {C : Set E} {A : ι → E} {W : E}
    (hW : W ∈ hardMarginSet C A) (hbdd : BddBelow (φ '' hardMarginSet C A)) :
    hardMarginOptVal φ C A ≤ φ W :=
  csInf_le hbdd ⟨W, hW, rfl⟩

/-- Lower bound on `Optimization.hardMarginOptVal` from a uniform feasible lower bound. -/
theorem le_hardMarginOptVal_of_forall_mem {φ : E → ℝ} {C : Set E} {A : ι → E}
    (hfeas : HardMarginFeasible C A) {r : ℝ} (hr : ∀ W ∈ hardMarginSet C A, r ≤ φ W) :
    r ≤ hardMarginOptVal φ C A := by
  obtain ⟨W₀, hW₀⟩ := hardMarginFeasible_iff_nonempty.mp hfeas
  exact le_csInf ⟨φ W₀, W₀, hW₀, rfl⟩ (by rintro _ ⟨W, hW, rfl⟩; exact hr W hW)

/-- Enlarging the constraint set `C` cannot increase `Optimization.hardMarginOptVal`. -/
theorem hardMarginOptVal_anti_set {φ : E → ℝ} {C₁ C₂ : Set E} (hC : C₁ ⊆ C₂) (A : ι → E)
    (hfeas : HardMarginFeasible C₁ A) (hbdd : BddBelow (φ '' hardMarginSet C₂ A)) :
    hardMarginOptVal φ C₂ A ≤ hardMarginOptVal φ C₁ A :=
  le_hardMarginOptVal_of_forall_mem hfeas fun _ hW ↦
    hardMarginOptVal_le_of_mem (hardMarginSet_mono_set hC A hW) hbdd

/-- Reindexing or subsampling constraints cannot increase `Optimization.hardMarginOptVal`. -/
theorem hardMarginOptVal_comp_le {ι' : Type*} (φ : E → ℝ) (C : Set E) (A : ι → E) (f : ι' → ι)
    (hfeas : HardMarginFeasible C A) (hbdd : BddBelow (φ '' hardMarginSet C (A ∘ f))) :
    hardMarginOptVal φ C (A ∘ f) ≤ hardMarginOptVal φ C A :=
  le_hardMarginOptVal_of_forall_mem hfeas fun _ hW ↦
    hardMarginOptVal_le_of_mem (hardMarginSet_comp C A f hW) hbdd

/-- Pointwise monotonicity of `Optimization.hardMarginOptVal` in the objective `φ`. -/
theorem hardMarginOptVal_mono_obj {φ₁ φ₂ : E → ℝ} {C : Set E} {A : ι → E}
    (hfeas : HardMarginFeasible C A) (hbdd : BddBelow (φ₁ '' hardMarginSet C A))
    (hφ : ∀ W ∈ hardMarginSet C A, φ₁ W ≤ φ₂ W) :
    hardMarginOptVal φ₁ C A ≤ hardMarginOptVal φ₂ C A :=
  le_hardMarginOptVal_of_forall_mem hfeas fun W hW ↦
    (hardMarginOptVal_le_of_mem hW hbdd).trans (hφ W hW)

/-- `W : E` is *hard-margin optimal* for `(φ, C, A)` if `W ∈ hardMarginSet C A` and `φ W ≤ φ W'`
for all `W' ∈ hardMarginSet C A`. -/
def IsHardMarginOptimal (φ : E → ℝ) (C : Set E) (A : ι → E) (W : E) : Prop :=
  W ∈ hardMarginSet C A ∧ ∀ W' ∈ hardMarginSet C A, φ W ≤ φ W'

/-- Definitional equality for `Optimization.IsHardMarginOptimal`. -/
lemma isHardMarginOptimal_def (φ : E → ℝ) (C : Set E) (A : ι → E) (W : E) :
    IsHardMarginOptimal φ C A W =
      (W ∈ hardMarginSet C A ∧ ∀ W' ∈ hardMarginSet C A, φ W ≤ φ W') := rfl

/-- Characterization of `Optimization.IsHardMarginOptimal`. -/
@[simp, grind =] lemma isHardMarginOptimal_iff {φ : E → ℝ} {C : Set E} {A : ι → E} {W : E} :
    IsHardMarginOptimal φ C A W ↔
      W ∈ hardMarginSet C A ∧ ∀ W' ∈ hardMarginSet C A, φ W ≤ φ W' := .rfl

/-- An optimal point belongs to `Optimization.hardMarginSet C A`. -/
theorem IsHardMarginOptimal.mem_hardMarginSet {φ : E → ℝ} {C : Set E} {A : ι → E} {W : E}
    (h : IsHardMarginOptimal φ C A W) : W ∈ hardMarginSet C A := h.1

/-- An optimal point belongs to the constraint set `C`. -/
theorem IsHardMarginOptimal.mem_constraint {φ : E → ℝ} {C : Set E} {A : ι → E} {W : E}
    (h : IsHardMarginOptimal φ C A W) : W ∈ C := h.1.1

/-- An optimal point satisfies every hard-margin inequality `1 ≤ ⟪A j, W⟫`. -/
theorem IsHardMarginOptimal.margin_le {φ : E → ℝ} {C : Set E} {A : ι → E} {W : E}
    (h : IsHardMarginOptimal φ C A W) (j : ι) : 1 ≤ ⟪A j, W⟫ := h.1.2 j

/-- An optimal point achieves objective value at most that of any feasible point. -/
theorem IsHardMarginOptimal.le_of_mem {φ : E → ℝ} {C : Set E} {A : ι → E} {W : E}
    (h : IsHardMarginOptimal φ C A W) {W' : E} (hW' : W' ∈ hardMarginSet C A) :
    φ W ≤ φ W' := h.2 W' hW'

/-- Existence of an optimal point implies `Optimization.HardMarginFeasible`. -/
theorem IsHardMarginOptimal.hardMarginFeasible {φ : E → ℝ} {C : Set E} {A : ι → E} {W : E}
    (h : IsHardMarginOptimal φ C A W) : HardMarginFeasible C A := ⟨W, h.1⟩

/-- Existence of an optimal point implies `BddBelow (φ '' hardMarginSet C A)`. -/
theorem IsHardMarginOptimal.bddBelow_image {φ : E → ℝ} {C : Set E} {A : ι → E} {W : E}
    (h : IsHardMarginOptimal φ C A W) : BddBelow (φ '' hardMarginSet C A) :=
  ⟨φ W, by rintro _ ⟨W', hW', rfl⟩; exact h.2 W' hW'⟩

/-- Every hard-margin optimal point attains `Optimization.hardMarginOptVal φ C A`. -/
theorem IsHardMarginOptimal.apply_eq_hardMarginOptVal {φ : E → ℝ} {C : Set E} {A : ι → E} {W : E}
    (h : IsHardMarginOptimal φ C A W) : φ W = hardMarginOptVal φ C A :=
  le_antisymm
    (le_hardMarginOptVal_of_forall_mem h.hardMarginFeasible fun _ hW' ↦ h.2 _ hW')
    (hardMarginOptVal_le_of_mem h.1 h.bddBelow_image)

/-- Under `BddBelow`, a feasible point is hard-margin optimal iff its objective value equals
`Optimization.hardMarginOptVal`. -/
theorem isHardMarginOptimal_iff_apply_eq_hardMarginOptVal {φ : E → ℝ} {C : Set E} {A : ι → E}
    {W : E} (hW : W ∈ hardMarginSet C A) (hbdd : BddBelow (φ '' hardMarginSet C A)) :
    IsHardMarginOptimal φ C A W ↔ φ W = hardMarginOptVal φ C A :=
  ⟨fun h ↦ h.apply_eq_hardMarginOptVal,
   fun heq ↦ ⟨hW, fun _ hW' ↦ heq ▸ hardMarginOptVal_le_of_mem hW' hbdd⟩⟩

/-- Whenever `ι` is nonempty, every hard-margin optimal point is nonzero. -/
theorem IsHardMarginOptimal.ne_zero [Nonempty ι] {φ : E → ℝ} {C : Set E} {A : ι → E} {W : E}
    (h : IsHardMarginOptimal φ C A W) : W ≠ 0 :=
  ne_zero_of_mem_hardMarginSet h.1

end CoreDefinitions

/-! ### 2. Coercivity, Compact Sublevels, Attainment, Uniqueness, and Margin-Violation Gap -/

section AttainmentAndUniqueness

/-- **Finite-dimensional positive-homogeneous coercivity**: on a finite-dimensional real normed
space `E`, every continuous function `φ : E → ℝ` that is strictly positive away from `0` and
positively homogeneous (`φ (c • W) = c * φ W` for `0 ≤ c`) dominates a positive multiple of
`‖·‖`. In particular, this applies to every norm on `E` (such as `ℓ₁`, `ℓ_∞`, or the matrix
nuclear norm). -/
theorem exists_pos_mul_norm_le_of_continuous_posHom
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → ℝ} (hφ_cont : Continuous φ)
    (hφ_pos : ∀ W : E, W ≠ 0 → 0 < φ W)
    (hφ_hom : ∀ (c : ℝ) (W : E), 0 ≤ c → φ (c • W) = c * φ W) :
    ∃ c > 0, ∀ W : E, c * ‖W‖ ≤ φ W := by
  have hφ0 : φ 0 = 0 := by simpa using hφ_hom 0 0 le_rfl
  by_cases hne : (Metric.sphere (0 : E) 1).Nonempty
  · obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMinOn hne hφ_cont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := by
      rintro rfl
      simp at hx₀_mem
    refine ⟨φ x₀, hφ_pos x₀ hx₀_ne, fun W ↦ ?_⟩
    rcases eq_or_ne W 0 with rfl | hW
    · simp [hφ0]
    · have hnorm_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW
      have hunit : (‖W‖⁻¹) • W ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
          hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
      have hle : φ x₀ ≤ φ ((‖W‖⁻¹) • W) := hx₀_min hunit
      rw [hφ_hom (‖W‖⁻¹) W (inv_nonneg.mpr hnorm_pos.le)] at hle
      calc
        φ x₀ * ‖W‖ ≤ (‖W‖⁻¹ * φ W) * ‖W‖ :=
          mul_le_mul_of_nonneg_right hle hnorm_pos.le
        _ = φ W := by field_simp [hnorm_pos.ne']
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun W ↦ ?_⟩
    rcases eq_or_ne W 0 with rfl | hW
    · simp [hφ0]
    · exfalso
      have hnorm_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW
      have hunit : (‖W‖⁻¹) • W ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
          hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
      rw [hne] at hunit
      exact Set.notMem_empty _ hunit

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Under linear norm coercivity `∃ c > 0, ∀ W, c * ‖W‖ ≤ φ W`, the feasible image
`φ '' hardMarginSet C A` is bounded below by `0`. -/
theorem bddBelow_image_hardMarginSet_of_coercive {φ : E → ℝ} {C : Set E} {A : ι → E}
    (hφ_coerc : ∃ c > 0, ∀ W : E, c * ‖W‖ ≤ φ W) :
    BddBelow (φ '' hardMarginSet C A) := by
  obtain ⟨c, hc, hcoerc⟩ := hφ_coerc
  exact ⟨0, by rintro _ ⟨W, _, rfl⟩; exact (mul_nonneg hc.le (norm_nonneg W)).trans (hcoerc W)⟩

/-- Under linear norm coercivity and feasibility, `0 ≤ hardMarginOptVal φ C A`. -/
theorem hardMarginOptVal_nonneg_of_coercive {φ : E → ℝ} {C : Set E} {A : ι → E}
    (hφ_coerc : ∃ c > 0, ∀ W : E, c * ‖W‖ ≤ φ W) (hfeas : HardMarginFeasible C A) :
    0 ≤ hardMarginOptVal φ C A := by
  obtain ⟨c, hc, hcoerc⟩ := hφ_coerc
  exact le_hardMarginOptVal_of_forall_mem hfeas fun W _ ↦
    (mul_nonneg hc.le (norm_nonneg W)).trans (hcoerc W)

/-- **Compactness of sublevel slices**: in a finite-dimensional real inner product space, if `C`
is closed and `φ` is continuous and linearly coercive (`∃ c > 0, ∀ W, c * ‖W‖ ≤ φ W`), then every
sublevel slice `{W ∈ hardMarginSet C A | φ W ≤ R}` is compact. -/
theorem isCompact_hardMarginSet_inter_le [FiniteDimensional ℝ E] {C : Set E} (hC : IsClosed C)
    {φ : E → ℝ} (hφ_cont : Continuous φ) (hφ_coerc : ∃ c > 0, ∀ W : E, c * ‖W‖ ≤ φ W)
    (A : ι → E) (R : ℝ) :
    IsCompact {W ∈ hardMarginSet C A | φ W ≤ R} := by
  have hclosed : IsClosed {W ∈ hardMarginSet C A | φ W ≤ R} :=
    (isClosed_hardMarginSet hC A).inter (isClosed_le hφ_cont continuous_const)
  obtain ⟨c, hc, hcoerc⟩ := hφ_coerc
  have hsub : {W ∈ hardMarginSet C A | φ W ≤ R} ⊆ Metric.closedBall 0 (R / c) := by
    intro W hW
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀' hc]
    exact (hcoerc W).trans hW.2
  exact Metric.isCompact_of_isClosed_isBounded hclosed (Metric.isBounded_closedBall.subset hsub)

/-- **Hard-margin attainment**: in a finite-dimensional real inner product space, if `C` is closed,
`φ` is continuous and linearly coercive (`∃ c > 0, ∀ W, c * ‖W‖ ≤ φ W`), and `(C, A)` is
hard-margin feasible, then there exists a hard-margin optimal `W₀`. -/
theorem exists_isHardMarginOptimal [FiniteDimensional ℝ E] {C : Set E} (hC : IsClosed C)
    {φ : E → ℝ} (hφ_cont : Continuous φ) (hφ_coerc : ∃ c > 0, ∀ W : E, c * ‖W‖ ≤ φ W)
    {A : ι → E} (hfeas : HardMarginFeasible C A) :
    ∃ W₀, IsHardMarginOptimal φ C A W₀ := by
  obtain ⟨W₁, hW₁⟩ := hardMarginFeasible_iff_nonempty.mp hfeas
  have hcomp := isCompact_hardMarginSet_inter_le hC hφ_cont hφ_coerc A (φ W₁)
  obtain ⟨W₀, hW₀_mem, hW₀_min⟩ :=
    hcomp.exists_isMinOn ⟨W₁, hW₁, le_rfl⟩ hφ_cont.continuousOn
  refine ⟨W₀, hW₀_mem.1, fun W' hW' ↦ ?_⟩
  rcases le_or_gt (φ W') (φ W₁) with hle | hgt
  · exact hW₀_min ⟨hW', hle⟩
  · exact hW₀_mem.2.trans hgt.le

/-- **Hard-margin attainment with value equality**: under the hypotheses of
`Optimization.exists_isHardMarginOptimal`, there exists `W₀` with `IsHardMarginOptimal φ C A W₀`
and `φ W₀ = hardMarginOptVal φ C A`. -/
theorem exists_isHardMarginOptimal_and_eq [FiniteDimensional ℝ E] {C : Set E} (hC : IsClosed C)
    {φ : E → ℝ} (hφ_cont : Continuous φ) (hφ_coerc : ∃ c > 0, ∀ W : E, c * ‖W‖ ≤ φ W)
    {A : ι → E} (hfeas : HardMarginFeasible C A) :
    ∃ W₀, IsHardMarginOptimal φ C A W₀ ∧ φ W₀ = hardMarginOptVal φ C A := by
  obtain ⟨W₀, hopt⟩ := exists_isHardMarginOptimal hC hφ_cont hφ_coerc hfeas
  exact ⟨W₀, hopt, hopt.apply_eq_hardMarginOptVal⟩

/-- **Hard-margin attainment for positive-definite positively-homogeneous objectives**: applies in
particular to any norm on a finite-dimensional real inner product space (such as `ℓ₁`, `ℓ_∞`, or
the matrix nuclear norm). -/
theorem exists_isHardMarginOptimal_of_posHom [FiniteDimensional ℝ E] {C : Set E} (hC : IsClosed C)
    {φ : E → ℝ} (hφ_cont : Continuous φ) (hφ_pos : ∀ W : E, W ≠ 0 → 0 < φ W)
    (hφ_hom : ∀ (c : ℝ) (W : E), 0 ≤ c → φ (c • W) = c * φ W)
    {A : ι → E} (hfeas : HardMarginFeasible C A) :
    ∃ W₀, IsHardMarginOptimal φ C A W₀ :=
  exists_isHardMarginOptimal hC hφ_cont
    (exists_pos_mul_norm_le_of_continuous_posHom hφ_cont hφ_pos hφ_hom) hfeas

/-- **Hard-margin attainment for the ambient Hilbert norm `‖·‖`**. -/
theorem exists_isHardMarginOptimal_norm [FiniteDimensional ℝ E] {C : Set E} (hC : IsClosed C)
    {A : ι → E} (hfeas : HardMarginFeasible C A) :
    ∃ W₀, IsHardMarginOptimal (fun W : E ↦ ‖W‖) C A W₀ :=
  exists_isHardMarginOptimal hC continuous_norm ⟨1, zero_lt_one, fun W ↦ by simp⟩ hfeas

/-- **Strict positivity of the hard-margin optimal value**: if `ι` is nonempty, `φ` is linearly
coercive (`∃ c > 0, ∀ W, c * ‖W‖ ≤ φ W`), and `(C, A)` is hard-margin feasible, then
`0 < hardMarginOptVal φ C A`. -/
theorem hardMarginOptVal_pos_of_nonempty [Nonempty ι] {φ : E → ℝ} {C : Set E} {A : ι → E}
    (hφ_coerc : ∃ c > 0, ∀ W : E, c * ‖W‖ ≤ φ W) (hfeas : HardMarginFeasible C A) :
    0 < hardMarginOptVal φ C A := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  obtain ⟨c, hc, hcoerc⟩ := hφ_coerc
  obtain ⟨W₀, hW₀⟩ := hardMarginFeasible_iff_nonempty.mp hfeas
  have h1 : 1 ≤ ‖A j₀‖ * ‖W₀‖ := (hW₀.2 j₀).trans (real_inner_le_norm (A j₀) W₀)
  have hA_pos : 0 < ‖A j₀‖ := by
    rcases (norm_nonneg (A j₀)).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul] at h1
      linarith
    · exact hpos
  have hlb : 0 < c / ‖A j₀‖ := div_pos hc hA_pos
  refine hlb.trans_le (le_hardMarginOptVal_of_forall_mem hfeas fun W hW ↦ ?_)
  have hW_bound : 1 ≤ ‖A j₀‖ * ‖W‖ := (hW.2 j₀).trans (real_inner_le_norm (A j₀) W)
  have hW_div : 1 / ‖A j₀‖ ≤ ‖W‖ := (div_le_iff₀' hA_pos).mpr hW_bound
  calc
    c / ‖A j₀‖ = c * (1 / ‖A j₀‖) := by ring
    _ ≤ c * ‖W‖ := mul_le_mul_of_nonneg_left hW_div hc.le
    _ ≤ φ W := hcoerc W

/-- Strict positivity of the objective value at any hard-margin optimal point under linear
coercivity when `ι` is nonempty. -/
theorem IsHardMarginOptimal.apply_pos [Nonempty ι] {φ : E → ℝ} {C : Set E} {A : ι → E} {W₀ : E}
    (hφ_coerc : ∃ c > 0, ∀ W : E, c * ‖W‖ ≤ φ W) (hopt : IsHardMarginOptimal φ C A W₀) :
    0 < φ W₀ := by
  rw [hopt.apply_eq_hardMarginOptVal]
  exact hardMarginOptVal_pos_of_nonempty hφ_coerc hopt.hardMarginFeasible

/-- Strict positivity of the objective value at any hard-margin optimal point for any nonnegative
objective vanishing only at `0` when `ι` is nonempty. -/
theorem IsHardMarginOptimal.apply_pos_of_eq_zero_imp [Nonempty ι] {φ : E → ℝ} {C : Set E}
    {A : ι → E} {W₀ : E} (hφ_nonneg : ∀ W : E, 0 ≤ φ W)
    (hφ_zero : ∀ W : E, φ W = 0 → W = 0) (hopt : IsHardMarginOptimal φ C A W₀) :
    0 < φ W₀ :=
  lt_of_le_of_ne (hφ_nonneg W₀) (fun h0 ↦ hopt.ne_zero (hφ_zero W₀ h0.symm))

/-- Strict positivity of `Optimization.hardMarginOptVal` when an optimal solution exists for a
nonnegative objective vanishing only at `0` and `ι` is nonempty. -/
theorem hardMarginOptVal_pos_of_isHardMarginOptimal [Nonempty ι] {φ : E → ℝ} {C : Set E}
    {A : ι → E} {W₀ : E} (hφ_nonneg : ∀ W : E, 0 ≤ φ W)
    (hφ_zero : ∀ W : E, φ W = 0 → W = 0) (hopt : IsHardMarginOptimal φ C A W₀) :
    0 < hardMarginOptVal φ C A := by
  rw [← hopt.apply_eq_hardMarginOptVal]
  exact hopt.apply_pos_of_eq_zero_imp hφ_nonneg hφ_zero

/-- **Uniqueness under an inner-product norm**: if `C` is convex, then the hard-margin minimizer
of the ambient Hilbert norm `‖·‖` is unique. -/
theorem unique_isHardMarginOptimal_norm {C : Set E} (hC : Convex ℝ C) {A : ι → E} {W₁ W₂ : E}
    (h₁ : IsHardMarginOptimal (fun W : E ↦ ‖W‖) C A W₁)
    (h₂ : IsHardMarginOptimal (fun W : E ↦ ‖W‖) C A W₂) :
    W₁ = W₂ := by
  have hmid : (1 / 2 : ℝ) • W₁ + (1 / 2 : ℝ) • W₂ ∈ hardMarginSet C A :=
    convex_hardMarginSet hC A h₁.1 h₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hnorm_eq : ‖W₁‖ = ‖W₂‖ := le_antisymm (h₁.2 W₂ h₂.1) (h₂.2 W₁ h₁.1)
  have hle_mid : ‖W₁‖ ≤ ‖(1 / 2 : ℝ) • W₁ + (1 / 2 : ℝ) • W₂‖ := h₁.2 _ hmid
  have hmid_eq : (1 / 2 : ℝ) • W₁ + (1 / 2 : ℝ) • W₂ = (1 / 2 : ℝ) • (W₁ + W₂) := by
    rw [smul_add]
  rw [hmid_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hle_mid
  have hsum_ge : 2 * ‖W₁‖ ≤ ‖W₁ + W₂‖ := by linarith
  have hsq_ge : (2 * ‖W₁‖) ^ 2 ≤ ‖W₁ + W₂‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum_ge 2
  have hpar := parallelogram_law_with_norm ℝ W₁ W₂
  rw [← hnorm_eq] at hpar
  have hdiff_sq : ‖W₁ - W₂‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖W₁ - W₂‖]
  have hdiff_zero : ‖W₁ - W₂‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hdiff_sq (sq_nonneg ‖W₁ - W₂‖))
  exact sub_eq_zero.mp (norm_eq_zero.mp hdiff_zero)

/-- **Existence and uniqueness under an inner-product norm**: in a finite-dimensional real inner
product space, if `C` is closed and convex and `(C, A)` is hard-margin feasible, then there is a
unique hard-margin minimizer of `‖·‖`. -/
theorem existsUnique_isHardMarginOptimal_norm [FiniteDimensional ℝ E] {C : Set E}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : ι → E} (hfeas : HardMarginFeasible C A) :
    ∃! W₀, IsHardMarginOptimal (fun W : E ↦ ‖W‖) C A W₀ := by
  obtain ⟨W₀, hW₀⟩ := exists_isHardMarginOptimal_norm hC_closed hfeas
  exact ⟨W₀, hW₀, fun W' hW' ↦ unique_isHardMarginOptimal_norm hC_conv hW' hW₀⟩

/-- **Compactness strict-margin-violation gap**: in a finite-dimensional real inner product space,
suppose `C` is closed, `φ` is continuous and linearly coercive (`∃ c > 0, ∀ W, c * ‖W‖ ≤ φ W`),
and `(C, A)` is hard-margin feasible. For every `δ > 0`, there exists `ν > 0` such that any
`W' ∈ C` with `φ W' ≤ hardMarginOptVal φ C A` at distance at least `δ` from every optimal
solution violates at least one constraint by at least `ν`: `∃ j : ι, ⟪A j, W'⟫ ≤ 1 - ν`. -/
theorem exists_margin_suboptimal_of_dist_ge [FiniteDimensional ℝ E] {C : Set E} (hC : IsClosed C)
    {φ : E → ℝ} (hφ_cont : Continuous φ) (hφ_coerc : ∃ c > 0, ∀ W : E, c * ‖W‖ ≤ φ W)
    {A : ι → E} (hfeas : HardMarginFeasible C A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ν > 0, ∀ W' ∈ C, φ W' ≤ hardMarginOptVal φ C A →
      (∀ W₀, IsHardMarginOptimal φ C A W₀ → δ ≤ ‖W' - W₀‖) →
      ∃ j : ι, ⟪A j, W'⟫ ≤ 1 - ν := by
  let M : ℝ := hardMarginOptVal φ C A
  let K : Set E :=
    {W' : E | W' ∈ C ∧ φ W' ≤ M ∧ ∀ W₀, IsHardMarginOptimal φ C A W₀ → δ ≤ ‖W' - W₀‖}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {W' : E | φ W' ≤ M} := isClosed_le hφ_cont continuous_const
    have h2 : IsClosed {W' : E | ∀ W₀, IsHardMarginOptimal φ C A W₀ → δ ≤ ‖W' - W₀‖} := by
      have heq : {W' : E | ∀ W₀, IsHardMarginOptimal φ C A W₀ → δ ≤ ‖W' - W₀‖} =
          ⋂ W₀ ∈ {W : E | IsHardMarginOptimal φ C A W}, {W' : E | δ ≤ ‖W' - W₀‖} := by
        ext W'; simp
      rw [heq]
      refine isClosed_biInter fun W₀ _ ↦ ?_
      exact isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
    have hK_eq : K = C ∩ ({W' : E | φ W' ≤ M} ∩
        {W' : E | ∀ W₀, IsHardMarginOptimal φ C A W₀ → δ ≤ ‖W' - W₀‖}) := by
      ext W'
      simp only [K, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [hK_eq]
    exact hC.inter (h1.inter h2)
  have hK_bdd : Bornology.IsBounded K := by
    obtain ⟨c, hc, hcoerc⟩ := hφ_coerc
    refine Metric.isBounded_closedBall (x := (0 : E)) (r := M / c) |>.subset fun W' hW' ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀' hc]
    exact (hcoerc W').trans hW'.2.1
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  by_contra! hnot
  have hex : ∀ k : ℕ, ∃ W' ∈ K, ∀ j : ι, 1 - 1 / (k + 1 : ℝ) < ⟪A j, W'⟫ := fun k ↦ by
    obtain ⟨W', hW'C, hW'M, hW'dist, hW'm⟩ := hnot (1 / (k + 1 : ℝ)) (by positivity)
    exact ⟨W', ⟨hW'C, hW'M, hW'dist⟩, hW'm⟩
  choose W' hW'_mem hW'_margin using hex
  obtain ⟨W_inf, hW_inf_K, ψ, hψ_mono, hsub⟩ := hK_compact.tendsto_subseq hW'_mem
  obtain ⟨W₀, hW₀⟩ := exists_isHardMarginOptimal hC hφ_cont hφ_coerc hfeas
  have hW_inf_opt : IsHardMarginOptimal φ C A W_inf := by
    refine ⟨⟨hW_inf_K.1, fun j ↦ ?_⟩, fun Z hZ ↦ ?_⟩
    · have htend_lhs : Tendsto (fun n : ℕ ↦ 1 - 1 / (n + 1 : ℝ)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at htend_lhs
      have htend_rhs : Tendsto (fun n : ℕ ↦ ⟪A j, W' (ψ n)⟫) atTop (nhds ⟪A j, W_inf⟫) :=
        ((continuous_const.inner continuous_id).tendsto W_inf).comp hsub
      refine le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall fun n ↦ ?_)
      have hn_le : (n + 1 : ℝ) ≤ (ψ n + 1 : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (hψ_mono.id_le n) 1
      have hdiv : 1 / (ψ n + 1 : ℝ) ≤ 1 / (n + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) hn_le
      linarith [(hW'_margin (ψ n) j).le]
    · exact hW_inf_K.2.1.trans (hardMarginOptVal_le_of_mem hZ hW₀.bddBelow_image)
  have hdist : δ ≤ ‖W_inf - W_inf‖ := hW_inf_K.2.2 W_inf hW_inf_opt
  rw [sub_self, norm_zero] at hdist
  linarith

/-- Specialization of `Optimization.exists_margin_suboptimal_of_dist_ge` to the ambient Hilbert
norm `‖·‖` on a closed convex set `C`, where the optimal solution `W₀` is unique. -/
theorem exists_margin_suboptimal_of_dist_ge_unique_norm [FiniteDimensional ℝ E] {C : Set E}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : ι → E} {W₀ : E}
    (hopt : IsHardMarginOptimal (fun W : E ↦ ‖W‖) C A W₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ν > 0, ∀ W' ∈ C, ‖W'‖ ≤ ‖W₀‖ → δ ≤ ‖W' - W₀‖ → ∃ j : ι, ⟪A j, W'⟫ ≤ 1 - ν := by
  obtain ⟨ν, hν, hgap⟩ := exists_margin_suboptimal_of_dist_ge hC_closed continuous_norm
    ⟨1, zero_lt_one, fun W ↦ by simp⟩ hopt.hardMarginFeasible hδ
  refine ⟨ν, hν, fun W' hW'C hnorm hdist ↦ hgap W' hW'C ?_ fun W₁ hW₁ ↦ ?_⟩
  · rwa [← hopt.apply_eq_hardMarginOptVal]
  · rwa [unique_isHardMarginOptimal_norm hC_conv hW₁ hopt]

end AttainmentAndUniqueness

end Optimization

/-! ### 3. Matrix Rank Closedness, Full Row-Rank Feasibility, and Bounded-Rank Attainment -/

namespace Matrix

/-- **Closedness of bounded-rank matrices**: for any finite index types `m, n` and `r : ℕ`, the set
`{A : Matrix m n ℝ | A.rank ≤ r}` is closed. -/
theorem isClosed_rank_le {m n : Type*} [Finite m] [Finite n] (r : ℕ) :
    IsClosed {A : Matrix m n ℝ | A.rank ≤ r} := by
  have heq : {A : Matrix m n ℝ | A.rank ≤ r} =
      ⋂ (rowEmb : Fin (r + 1) ↪ m) (colEmb : Fin (r + 1) ↪ n),
        {A : Matrix m n ℝ | (A.submatrix rowEmb colEmb).det = 0} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
  rw [heq]
  refine isClosed_iInter fun rowEmb ↦ isClosed_iInter fun colEmb ↦ ?_
  have hcont : Continuous fun A : Matrix m n ℝ ↦ (A.submatrix rowEmb colEmb).det :=
    Continuous.matrix_det (continuous_matrix fun i j ↦ continuous_apply_apply (rowEmb i) (colEmb j))
  exact isClosed_eq hcont continuous_const

/-- A real matrix `M : Matrix ι κ ℝ` with full row rank `M.rank = Fintype.card ι` has surjective
matrix-vector multiplication map. -/
theorem range_mulVecLin_eq_top_of_rank_eq_card {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (h : M.rank = Fintype.card ι) :
    LinearMap.range M.mulVecLin = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, h]

/-- Every right-hand side `y : ι → ℝ` is attained by `M *ᵥ w` when `M` has full row rank. -/
theorem exists_mulVec_eq_of_rank_eq_card {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (h : M.rank = Fintype.card ι) (y : ι → ℝ) :
    ∃ w : κ → ℝ, M *ᵥ w = y := by
  have hy : y ∈ LinearMap.range M.mulVecLin := by
    rw [range_mulVecLin_eq_top_of_rank_eq_card M h]
    exact Submodule.mem_top
  obtain ⟨w, hw⟩ := hy
  exact ⟨w, hw⟩

/-- **Full row-rank all-ones linear feasibility**: if `M : Matrix ι κ ℝ` satisfies
`M.rank = Fintype.card ι`, then there exists `w : κ → ℝ` with `M *ᵥ w = fun _ ↦ 1`. -/
theorem exists_mulVec_eq_one_of_rank_eq_card {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (h : M.rank = Fintype.card ι) :
    ∃ w : κ → ℝ, M *ᵥ w = fun _ ↦ 1 :=
  exists_mulVec_eq_of_rank_eq_card M h (fun _ ↦ 1)

/-- Corollary of `Matrix.exists_mulVec_eq_one_of_rank_eq_card`: full row rank implies existence
of `w : κ → ℝ` satisfying `1 ≤ (M *ᵥ w) j` for every `j : ι`. -/
theorem exists_forall_one_le_of_rank_eq_card {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (h : M.rank = Fintype.card ι) :
    ∃ w : κ → ℝ, ∀ j : ι, 1 ≤ (M *ᵥ w) j := by
  obtain ⟨w, hw⟩ := exists_mulVec_eq_one_of_rank_eq_card M h
  exact ⟨w, fun j ↦ by simp [congr_fun hw j]⟩

/-- If the coordinate matrix of `A : ι → E` in an orthonormal basis `b : OrthonormalBasis κ ℝ E`
has full row rank `Fintype.card ι`, then `(Set.univ, A)` is hard-margin feasible. -/
theorem hardMarginFeasible_of_orthonormalBasis_rank_eq_card {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis κ ℝ E) (A : ι → E)
    (h : (Matrix.of fun j k ↦ ⟪A j, b k⟫).rank = Fintype.card ι) :
    Optimization.HardMarginFeasible Set.univ A := by
  obtain ⟨w, hw⟩ := exists_forall_one_le_of_rank_eq_card (Matrix.of fun j k ↦ ⟪A j, b k⟫) h
  refine ⟨∑ k : κ, w k • b k, Set.mem_univ _, fun j ↦ ?_⟩
  rw [inner_sum]
  simpa only [inner_smul_right, mul_comm, Matrix.mulVec, dotProduct, Matrix.of_apply] using hw j

open scoped Matrix.Norms.Frobenius in
/-- If the row-vectorized matrix `Matrix.of fun j (p : m × n) ↦ A j p.1 p.2` of a finite family
`A : ι → Matrix m n ℝ` has full row rank `Fintype.card ι`, then `(Set.univ, A)` is hard-margin
feasible with respect to the Frobenius inner product. -/
theorem hardMarginFeasible_of_matrix_rank_eq_card {ι m n : Type*} [Fintype ι] [Fintype m]
    [Fintype n] (A : ι → Matrix m n ℝ)
    (h : (Matrix.of fun j (p : m × n) ↦ A j p.1 p.2).rank = Fintype.card ι) :
    Optimization.HardMarginFeasible Set.univ A := by
  obtain ⟨w, hw⟩ := exists_forall_one_le_of_rank_eq_card
    (Matrix.of fun j (p : m × n) ↦ A j p.1 p.2) h
  refine ⟨Matrix.of fun i k ↦ w (i, k), Set.mem_univ _, fun j ↦ ?_⟩
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type] using hw j

section BoundedRankAttainment

open scoped Matrix.Norms.Frobenius

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ht := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hat, Finset.sum_insert hat, add_sq]
    nlinarith [hf a (Finset.mem_insert_self a t), Finset.sum_nonneg ht, ih ht]

private lemma frobenius_norm_eq_unitarilyInvariant_frobenius {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (W : Matrix m n ℝ) :
    ‖W‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ (EuclideanSpace ℝ n)
      (EuclideanSpace ℝ m) W.toEuclideanLin := by
  simpa only [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin] using
    LinearMap.frobenius_norm_toMatrix (𝕜 := ℝ) (A := W.toEuclideanLin)
      (EuclideanSpace.basisFun n ℝ) (EuclideanSpace.basisFun m ℝ)

private lemma frobenius_norm_le_unitarilyInvariant_nuclear {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (W : Matrix m n ℝ) :
    ‖W‖ ≤ TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ n)
      (EuclideanSpace ℝ m) W.toEuclideanLin := by
  rw [frobenius_norm_eq_unitarilyInvariant_frobenius]
  have hnonneg : 0 ≤ TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ n)
      (EuclideanSpace ℝ m) W.toEuclideanLin :=
    apply_nonneg (TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ n)
      (EuclideanSpace ℝ m)).toSeminorm W.toEuclideanLin
  refine le_of_sq_le_sq ?_ hnonneg
  rw [LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues,
    TauCeti.UnitarilyInvariantSeminorm.nuclear_apply,
    ← W.toEuclideanLin.sum_fin_singularValues (fun s ↦ s) rfl]
  exact sum_sq_le_sq_sum_of_nonneg fun i _ ↦ W.toEuclideanLin.singularValues_nonneg i

private lemma continuous_unitarilyInvariant_nuclear {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] :
    Continuous (fun W : Matrix m n ℝ ↦
      TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ n)
        (EuclideanSpace ℝ m) W.toEuclideanLin) := by
  let N := TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ (EuclideanSpace ℝ n) (EuclideanSpace ℝ m)
  refine (LipschitzWith.of_dist_le_mul (K := ⟨√(Fintype.card n : ℝ), Real.sqrt_nonneg _⟩)
    fun X Y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  have hsub : |N X.toEuclideanLin - N Y.toEuclideanLin| ≤ N (X - Y).toEuclideanLin := by
    rw [map_sub]
    have h1 : N X.toEuclideanLin ≤
        N (X.toEuclideanLin - Y.toEuclideanLin) + N Y.toEuclideanLin := by
      simpa only [sub_add_cancel] using
        map_add_le_add N (X.toEuclideanLin - Y.toEuclideanLin) Y.toEuclideanLin
    have h2 : N Y.toEuclideanLin ≤
        N (X.toEuclideanLin - Y.toEuclideanLin) + N X.toEuclideanLin := by
      have h2' := map_add_le_add N (Y.toEuclideanLin - X.toEuclideanLin) X.toEuclideanLin
      rwa [sub_add_cancel, ← neg_sub X.toEuclideanLin Y.toEuclideanLin, map_neg_eq_map] at h2'
    exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr h1, sub_le_iff_le_add.mpr h2⟩
  have hrank : Module.finrank ℝ (LinearMap.range (X - Y).toEuclideanLin) ≤ Fintype.card n := by
    have hle := LinearMap.finrank_range_le (X - Y).toEuclideanLin
    rwa [finrank_euclideanSpace] at hle
  calc
    |N X.toEuclideanLin - N Y.toEuclideanLin|
        ≤ N (X - Y).toEuclideanLin := hsub
    _ ≤ √(Module.finrank ℝ (LinearMap.range (X - Y).toEuclideanLin) : ℝ) *
          TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ (EuclideanSpace ℝ n)
            (EuclideanSpace ℝ m) (X - Y).toEuclideanLin :=
        TauCeti.UnitarilyInvariantSeminorm.nuclear_apply_le_sqrt_finrank_range_mul_frobenius_apply
          (X - Y).toEuclideanLin
    _ = √(Module.finrank ℝ (LinearMap.range (X - Y).toEuclideanLin) : ℝ) * ‖X - Y‖ := by
        rw [frobenius_norm_eq_unitarilyInvariant_frobenius]
    _ ≤ √(Fintype.card n : ℝ) * ‖X - Y‖ := by
        gcongr

/-- **Bounded-rank hard-margin attainment**: over the closed (nonconvex for `0 < r < min m n`)
rank-constraint set `{W : Matrix m n ℝ | W.rank ≤ r}`, every continuous linearly coercive
objective `φ` (such as Frobenius norm or matrix nuclear norm) attains its hard-margin minimum
whenever feasible. -/
theorem exists_isHardMarginOptimal_rank_le {ι m n : Type*} [Fintype m] [Fintype n] (r : ℕ)
    {φ : Matrix m n ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_coerc : ∃ c > 0, ∀ W : Matrix m n ℝ, c * ‖W‖ ≤ φ W)
    {A : ι → Matrix m n ℝ}
    (hfeas : Optimization.HardMarginFeasible {W : Matrix m n ℝ | W.rank ≤ r} A) :
    ∃ W₀, Optimization.IsHardMarginOptimal φ {W : Matrix m n ℝ | W.rank ≤ r} A W₀ := by
  let instMod : Module ℝ (Matrix m n ℝ) := Matrix.frobeniusInnerProductSpace.toModule
  let f : @LinearMap ℝ ℝ _ _ (RingHom.id ℝ) (m → n → ℝ) (Matrix m n ℝ) _
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid _ instMod :=
    @LinearMap.mk ℝ ℝ _ _ (RingHom.id ℝ) (m → n → ℝ) (Matrix m n ℝ) _
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid _ instMod
      ⟨fun g ↦ Matrix.of g, fun _ _ ↦ rfl⟩
      (fun r g ↦ by
        apply ext_inner_right ℝ
        intro C
        rw [RingHom.id_apply, inner_smul_left, RCLike.conj_to_real]
        exact Matrix.frobenius_inner_smul_left r (Matrix.of g) C)
  let e : @LinearEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
      (m → n → ℝ) (Matrix m n ℝ) _ Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
      _ instMod :=
    { toLinearMap := f
      invFun := fun W i j ↦ W i j
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfin : @FiniteDimensional ℝ (Matrix m n ℝ) _
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup instMod :=
    Module.Finite.equiv e
  exact @Optimization.exists_isHardMarginOptimal _ (Matrix m n ℝ) _ _
    hfin {W : Matrix m n ℝ | W.rank ≤ r} (isClosed_rank_le r) φ hφ_cont hφ_coerc A hfeas

/-- **Bounded-rank nuclear-norm hard-margin attainment**: instantiation of
`Matrix.exists_isHardMarginOptimal_rank_le` to the nuclear seminorm
`TauCeti.UnitarilyInvariantSeminorm.nuclear`. -/
theorem exists_isHardMarginOptimal_nuclear_rank_le {ι m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (r : ℕ) {A : ι → Matrix m n ℝ}
    (hfeas : Optimization.HardMarginFeasible {W : Matrix m n ℝ | W.rank ≤ r} A) :
    ∃ W₀, Optimization.IsHardMarginOptimal
      (fun W : Matrix m n ℝ ↦ TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ
        (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) W.toEuclideanLin)
      {W : Matrix m n ℝ | W.rank ≤ r} A W₀ :=
  exists_isHardMarginOptimal_rank_le r continuous_unitarilyInvariant_nuclear
    ⟨1, zero_lt_one, fun W ↦ by simpa using frobenius_norm_le_unitarilyInvariant_nuclear W⟩ hfeas

end BoundedRankAttainment

end Matrix

/-! ### 4. Planar Euclidean, `ℓ₁`, Margin-Gap, and `2 × 2` Matrix Witnesses -/

namespace Optimization

/-- **Planar Euclidean attainment and uniqueness witness**: on `EuclideanSpace ℝ (Fin 2)` with
constraints `A 0 = (1, 0)` and `A 1 = (0, 1)` over `Set.univ`, the Euclidean norm `‖·‖` attains
its positive optimal value `√2` uniquely at `W₀ = (1, 1)`. -/
theorem fin2_euclidean_hardMargin_unique_witness :
    let A : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[0, 1]]
    let W₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    HardMarginFeasible Set.univ A ∧
      IsHardMarginOptimal (fun W ↦ ‖W‖) Set.univ A W₀ ∧
      0 < hardMarginOptVal (fun W ↦ ‖W‖) Set.univ A ∧
      hardMarginOptVal (fun W ↦ ‖W‖) Set.univ A = √2 ∧
      ∀ W', IsHardMarginOptimal (fun W ↦ ‖W‖) Set.univ A W' → W' = W₀ := by
  intro A W₀
  have hinner0 : ∀ W : EuclideanSpace ℝ (Fin 2), ⟪A 0, W⟫ = W.ofLp 0 := fun W ↦ by
    change ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), W⟫ = W.ofLp 0
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp
  have hinner1 : ∀ W : EuclideanSpace ℝ (Fin 2), ⟪A 1, W⟫ = W.ofLp 1 := fun W ↦ by
    change ⟪(!₂[0, 1] : EuclideanSpace ℝ (Fin 2)), W⟫ = W.ofLp 1
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp
  have hW_norm_sq : ‖W₀‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [W₀]
    norm_num
  have hW_norm : ‖W₀‖ = √2 := by
    rw [← hW_norm_sq, Real.sqrt_sq (norm_nonneg W₀)]
  have hopt : IsHardMarginOptimal (fun W ↦ ‖W‖) Set.univ A W₀ := by
    refine ⟨⟨Set.mem_univ W₀, fun j ↦ ?_⟩, fun W' hW' ↦ ?_⟩
    · fin_cases j <;> simp [hinner0, hinner1, W₀]
    · have h0 : 1 ≤ W'.ofLp 0 := by simpa [hinner0] using hW'.2 0
      have h1 : 1 ≤ W'.ofLp 1 := by simpa [hinner1] using hW'.2 1
      have hsq : ‖W₀‖ ^ 2 ≤ ‖W'‖ ^ 2 := by
        rw [hW_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith
      exact le_of_sq_le_sq hsq (norm_nonneg W')
  refine ⟨hopt.hardMarginFeasible, hopt, ?_, ?_, fun W' hW' ↦
    unique_isHardMarginOptimal_norm convex_univ hW' hopt⟩
  · rw [← hopt.apply_eq_hardMarginOptVal, hW_norm]
    positivity
  · rw [← hopt.apply_eq_hardMarginOptVal, hW_norm]

/-- **Planar `ℓ₁` non-uniqueness witness**: on `EuclideanSpace ℝ (Fin 2)` with the single
constraint `A 0 = (1, 1)` over `Set.univ`, the `ℓ₁` norm `W ↦ |W₀| + |W₁|` attains its optimal
value `1` at both `(1, 0)` and `(0, 1)`. -/
theorem fin2_l1_hardMargin_nonunique_witness :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun W ↦ |W.ofLp 0| + |W.ofLp 1|
    let A : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 1]
    let W₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let W₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    IsHardMarginOptimal φ Set.univ A W₁ ∧
      IsHardMarginOptimal φ Set.univ A W₂ ∧
      hardMarginOptVal φ Set.univ A = 1 ∧
      W₁ ≠ W₂ := by
  intro φ A W₁ W₂
  have hinner : ∀ W : EuclideanSpace ℝ (Fin 2), ⟪A 0, W⟫ = W.ofLp 0 + W.ofLp 1 := fun W ↦ by
    change ⟪(!₂[1, 1] : EuclideanSpace ℝ (Fin 2)), W⟫ = W.ofLp 0 + W.ofLp 1
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp
  have hlb : ∀ W' ∈ hardMarginSet Set.univ A, 1 ≤ φ W' := fun W' hW' ↦ by
    have h1 : 1 ≤ W'.ofLp 0 + W'.ofLp 1 := by simpa [hinner] using hW'.2 0
    exact h1.trans (add_le_add (le_abs_self _) (le_abs_self _))
  have hW₁_val : φ W₁ = 1 := by simp [φ, W₁]
  have hW₂_val : φ W₂ = 1 := by simp [φ, W₂]
  have hopt₁ : IsHardMarginOptimal φ Set.univ A W₁ := by
    refine ⟨⟨Set.mem_univ W₁, fun j ↦ ?_⟩, fun W' hW' ↦ by rw [hW₁_val]; exact hlb W' hW'⟩
    fin_cases j
    rw [hinner]
    simp [W₁]
  have hopt₂ : IsHardMarginOptimal φ Set.univ A W₂ := by
    refine ⟨⟨Set.mem_univ W₂, fun j ↦ ?_⟩, fun W' hW' ↦ by rw [hW₂_val]; exact hlb W' hW'⟩
    fin_cases j
    rw [hinner]
    simp [W₂]
  refine ⟨hopt₁, hopt₂, ?_, fun h ↦ ?_⟩
  · rw [← hopt₁.apply_eq_hardMarginOptVal, hW₁_val]
  · have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [W₁, W₂] at h0

/-- **Planar margin-violation gap witness**: for `A = ![!₂[1, 0], !₂[0, 1]]` and `W₀ = !₂[1, 1]`,
the point `W' = !₂[1, 0]` has `‖W'‖ ≤ hardMarginOptVal`, `1 ≤ ‖W' - W₀‖`, and `⟪A 1, W'⟫ = 0`,
and generally any `W'` with `‖W'‖ ≤ hardMarginOptVal` and `δ ≤ ‖W' - W₀‖` (`0 < δ`) satisfies
`∃ j : Fin 2, ⟪A j, W'⟫ ≤ 1 - δ ^ 2 / 4`. -/
theorem fin2_euclidean_hardMargin_gap_witness :
    let A : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[0, 1]]
    let W₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ≤ hardMarginOptVal (fun W ↦ ‖W‖) Set.univ A ∧
      1 ≤ ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) - W₀‖ ∧
      ⟪A 1, (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))⟫ = 0 ∧
      ∀ {δ : ℝ}, 0 < δ → ∀ W' : EuclideanSpace ℝ (Fin 2),
        ‖W'‖ ≤ hardMarginOptVal (fun W ↦ ‖W‖) Set.univ A →
        δ ≤ ‖W' - W₀‖ →
        ∃ j : Fin 2, ⟪A j, W'⟫ ≤ 1 - δ ^ 2 / 4 := by
  intro A W₀
  obtain ⟨_, _, _, hval, _⟩ := fin2_euclidean_hardMargin_unique_witness
  have hinner0 : ∀ W : EuclideanSpace ℝ (Fin 2), ⟪A 0, W⟫ = W.ofLp 0 := fun W ↦ by
    change ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)), W⟫ = W.ofLp 0
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp
  have hinner1 : ∀ W : EuclideanSpace ℝ (Fin 2), ⟪A 1, W⟫ = W.ofLp 1 := fun W ↦ by
    change ⟪(!₂[0, 1] : EuclideanSpace ℝ (Fin 2)), W⟫ = W.ofLp 1
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp
  have hW'_norm : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    have hsq : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))]
  have hdiff_norm : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) - W₀‖ = 1 := by
    have hsq : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) - W₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [W₀]
    nlinarith [norm_nonneg ((!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) - W₀)]
  refine ⟨?_, ?_, ?_, fun {δ} hδ W' hnorm hdist ↦ ?_⟩
  · rw [hW'_norm, hval]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  · rw [hdiff_norm]
  · rw [hinner1]; simp
  · rw [hval] at hnorm
    have hnorm_sq : W'.ofLp 0 ^ 2 + W'.ofLp 1 ^ 2 ≤ 2 := by
      have hsq : ‖W'‖ ^ 2 ≤ (√2) ^ 2 := pow_le_pow_left₀ (norm_nonneg W') hnorm 2
      rw [Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
      simpa only [Real.norm_eq_abs, sq_abs] using hsq
    have hdist_sq : δ ^ 2 ≤ (W'.ofLp 0 - 1) ^ 2 + (W'.ofLp 1 - 1) ^ 2 := by
      have hsq : δ ^ 2 ≤ ‖W' - W₀‖ ^ 2 := pow_le_pow_left₀ hδ.le hdist 2
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
      simpa only [PiLp.sub_apply, W₀, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs] using hsq
    by_cases h0 : W'.ofLp 0 ≤ 1 - δ ^ 2 / 4
    · exact ⟨0, by rwa [hinner0]⟩
    · push Not at h0
      refine ⟨1, ?_⟩
      rw [hinner1]
      nlinarith

end Optimization

namespace Matrix

/-- **Full row-rank `2 × 2` linear feasibility witness**: the matrix `M` with rows `(2, 1)` and
`(1, 3)` has rank `2` and satisfies `M *ᵥ ![2 / 5, 1 / 5] = fun _ ↦ 1`. -/
theorem fin2_matrix_full_row_rank_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 2
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => 3
    M.rank = Fintype.card (Fin 2) ∧ ∃ w : Fin 2 → ℝ, M *ᵥ w = fun _ ↦ 1 := by
  intro M
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [M]
    norm_num
  have hrank : M.rank = Fintype.card (Fin 2) := Matrix.rank_of_det_ne_zero hdet
  exact ⟨hrank, exists_mulVec_eq_one_of_rank_eq_card M hrank⟩

section MatrixWitness

open scoped Matrix.Norms.Frobenius

/-- **Nonconvex rank-1 matrix hard-margin witness**: on `Matrix (Fin 2) (Fin 2) ℝ`, the constraint
set `C = {W | W.rank ≤ 1}` is closed and nonconvex, `(C, fun _ ↦ single 0 0 1)` is hard-margin
feasible, `single 0 0 1` minimizes the Frobenius norm over `C`, and the nuclear seminorm also
attains its hard-margin minimum on `C`. -/
theorem fin2_matrix_rank_one_nonconvex_witness :
    let C : Set (Matrix (Fin 2) (Fin 2) ℝ) := {W | W.rank ≤ 1}
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.single 0 0 1
    IsClosed C ∧
      ¬ Convex ℝ C ∧
      Optimization.HardMarginFeasible C A ∧
      Optimization.IsHardMarginOptimal (fun W ↦ ‖W‖) C A (Matrix.single 0 0 1) ∧
      0 < Optimization.hardMarginOptVal (fun W ↦ ‖W‖) C A ∧
      ∃ W₀, Optimization.IsHardMarginOptimal
        (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ TauCeti.UnitarilyInvariantSeminorm.nuclear ℝ
          (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) W.toEuclideanLin) C A W₀ := by
  intro C A
  have hsingle0_rank : (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ)).rank ≤ 1 := by
    have hfactor : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) =
        (Matrix.of fun i (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0) *
          (Matrix.of fun (_ : Fin 1) j ↦ if j = 0 then (1 : ℝ) else 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.single, Matrix.mul_apply]
    rw [hfactor]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin 1))
  have hsingle1_rank : (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℝ)).rank ≤ 1 := by
    have hfactor : Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℝ) =
        (Matrix.of fun i (_ : Fin 1) ↦ if i = 1 then (1 : ℝ) else 0) *
          (Matrix.of fun (_ : Fin 1) j ↦ if j = 1 then (1 : ℝ) else 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.single, Matrix.mul_apply]
    rw [hfactor]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin 1))
  have hnot_conv : ¬ Convex ℝ C := by
    intro hconv
    have hmid := hconv hsingle0_rank hsingle1_rank
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 / 2 : ℝ) • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) +
        (1 / 2 : ℝ) • Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℝ)
    change M.rank ≤ 1 at hmid
    have hdet : M.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp [M, Matrix.single]
    have hrank2 := Matrix.rank_of_det_ne_zero hdet
    rw [hrank2] at hmid
    simp at hmid
  have hinner : ∀ W : Matrix (Fin 2) (Fin 2) ℝ, ⟪A 0, W⟫ = W 0 0 := fun W ↦ by
    change ⟪Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ), W⟫ = W 0 0
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Matrix.single]
  have hsingle0_norm : ‖Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    have hsq : ‖Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner]
      simp [Matrix.single]
    nlinarith [norm_nonneg (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ))]
  have hopt : Optimization.IsHardMarginOptimal (fun W ↦ ‖W‖) C A (Matrix.single 0 0 1) := by
    refine ⟨⟨hsingle0_rank, fun j ↦ ?_⟩, fun W' hW' ↦ ?_⟩
    · fin_cases j
      rw [hinner]
      simp [Matrix.single]
    · have h00 : 1 ≤ W' 0 0 := by simpa [hinner] using hW'.2 0
      have hsq : ‖Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ)‖ ^ 2 ≤ ‖W'‖ ^ 2 := by
        rw [hsingle0_norm, one_pow, ← real_inner_self_eq_norm_sq,
          Matrix.frobenius_real_inner_eq_sum_mul]
        simp only [Fin.sum_univ_two]
        nlinarith [sq_nonneg (W' 0 1), sq_nonneg (W' 1 0), sq_nonneg (W' 1 1)]
      exact le_of_sq_le_sq hsq (norm_nonneg W')
  refine ⟨isClosed_rank_le 1, hnot_conv, hopt.hardMarginFeasible, hopt,
    Optimization.hardMarginOptVal_pos_of_nonempty
      ⟨1, zero_lt_one, fun W ↦ by simp⟩ hopt.hardMarginFeasible,
    exists_isHardMarginOptimal_nuclear_rank_le 1 hopt.hardMarginFeasible⟩

end MatrixWitness

end Matrix
