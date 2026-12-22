module

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Multiple-Choice Disaggregation, Perspective Homogenization, and Secant Interpolation

Reusable mixed-integer linear programming (MILP) infrastructure for Balas–Jeroslow–Lowe–
Vielma binary multiple-choice (disaggregated) representations over `ℝ`:

1. **Binary selector sum lemmas**: zero-sum vanishing (`eq_zero_of_isBinaryVec_sum_eq_zero`) and
   unique active coordinate selection (`existsUnique_eq_one_of_isBinaryVec_sum_eq_one`,
   `eq_zero_of_isBinaryVec_sum_eq_one_of_ne`) for `Optimization.IsBinaryVec`.
2. **Gated multiple-choice disaggregation and perspective homogenization**:
   `Optimization.IsMultipleChoiceBox`, `Optimization.IsHomogenizedPolytope`, and
   `Optimization.disaggAffineEval`; exact inactive collapse at `u = 0` for arbitrary variable
   bounds and arbitrary polyhedral offsets (`IsMultipleChoiceBox.eq_zero_of_gate_zero`,
   `isHomogenizedPolytope_zero`); unique active regime extraction at `u = 1`
   (`IsMultipleChoiceBox.existsUnique_active_of_gate_one`,
   `IsMultipleChoiceBox.disaggAffineEval_eq_of_active`,
   `IsHomogenizedPolytope.active_le_of_eq_one`); constructive unit-selector completeness
   (`exists_isMultipleChoice_of_active`); projected disjunctive equivalence
   (`exists_isMultipleChoice_iff`); and sharpness of perspective homogenization showing that
   unhomogenized constraints `A i *ᵥ w i + c i ≤ 0` fail at `u = 0` when a single regime excludes
   the origin (`not_exists_inhomogeneous_of_gate_zero`) and fail across *all* `u : ℝ` when at
   least two regimes exist and every regime excludes the origin
   (`not_exists_inhomogeneous_of_all_origin_excluded`).
3. **One-dimensional secant piecewise-linear interpolation**: `Optimization.secantSlope` and
   `Optimization.secantIntercept`, exact endpoint and affine-combination evaluation, odd-function
   symmetry under negated breakpoints and origin-symmetric segments, shared-breakpoint continuity,
   and equivalence with one-dimensional multiple-choice disaggregation across strictly increasing
   breakpoints.
4. **Non-vacuity and sharpness benchmarks**: concrete four-regime planar (`ι = Fin 4`, `d = Fin 2`,
   `m = Fin 3`) multiple-choice benchmark witnessing inactive feasibility, active regime evaluation,
   and total infeasibility of unhomogenized constraints, alongside symmetric secant witnesses.

## Main declarations

- **Binary selector sums**: `Optimization.eq_zero_of_isBinaryVec_sum_eq_zero`,
  `Optimization.eq_zero_of_isBinaryVec_sum_eq_one_of_ne`,
  `Optimization.existsUnique_eq_one_of_isBinaryVec_sum_eq_one`.
- **Gated multiple-choice disaggregation & perspective homogenization**:
  `Optimization.IsMultipleChoiceBox`, `Optimization.isMultipleChoiceBox_def`,
  `Optimization.isMultipleChoiceBox_iff`, `Optimization.isMultipleChoiceBox_zero`,
  `Optimization.isMultipleChoiceBox_zero_iff`, `Optimization.IsHomogenizedPolytope`,
  `Optimization.isHomogenizedPolytope_def`, `Optimization.isHomogenizedPolytope_iff`,
  `Optimization.isHomogenizedPolytope_zero`, `Optimization.disaggAffineEval`,
  `Optimization.disaggAffineEval_def`, `Optimization.disaggAffineEval_zero`,
  `Optimization.IsMultipleChoiceBox.eq_zero_triple_of_gate_zero`,
  `Optimization.IsMultipleChoiceBox.eq_zero_of_gate_zero`,
  `Optimization.IsMultipleChoiceBox.active_of_eq_one`,
  `Optimization.IsMultipleChoiceBox.existsUnique_active_of_gate_one`,
  `Optimization.IsMultipleChoiceBox.disaggAffineEval_eq_of_active`,
  `Optimization.IsHomogenizedPolytope.active_le_of_eq_one`,
  `Optimization.exists_isMultipleChoice_of_active`, `Optimization.exists_isMultipleChoice_iff`,
  `Optimization.not_exists_inhomogeneous_of_gate_zero`,
  `Optimization.not_exists_inhomogeneous_of_all_origin_excluded`.
- **1D secant interpolation & PWL disaggregation**: `Optimization.secantSlope`,
  `Optimization.secantSlope_def`, `Optimization.secantSlope_apply`,
  `Optimization.secantIntercept`, `Optimization.secantIntercept_def`,
  `Optimization.secantIntercept_apply`, `Optimization.secant_eval_left`,
  `Optimization.secant_eval_right`, `Optimization.secant_eval_affine`,
  `Optimization.secant_eval_shared_breakpoint`, `Optimization.secantSlope_neg_endpoints`,
  `Optimization.secantIntercept_neg_endpoints`, `Optimization.secantSlope_symm_origin`,
  `Optimization.secantIntercept_symm_origin`,
  `Optimization.exists_isMultipleChoiceBox_secant_iff`,
  `Optimization.secant_unique_of_strictMono_breakpoints`.
- **Non-vacuity & sharpness benchmarks**: `Optimization.multipleChoice_quadrant_benchmark`,
  `Optimization.secant_symm_pwl_benchmark`.
-/

@[expose] public section

namespace Optimization

open scoped Matrix

/-! ### 1. Zero-sum vanishing and unique active selector on `{0, 1}^ι` -/

section BinarySelectorSums

variable {ι : Type*} [Fintype ι]

/-- If a binary vector `z : ι → ℝ` has coordinate sum `∑ i, z i = 0`, then every coordinate
vanishes (`∀ i, z i = 0`). -/
theorem eq_zero_of_isBinaryVec_sum_eq_zero {z : ι → ℝ} (hz : IsBinaryVec z)
    (hsum : ∑ i, z i = 0) : ∀ i, z i = 0 := fun i ↦
  (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ (isBinaryVec_iff.mp hz k).nonneg).mp hsum i
    (Finset.mem_univ i)

/-- If a binary vector `z : ι → ℝ` satisfies `∑ k, z k = 1` and `z i = 1`, then `z j = 0` for every
`j ≠ i`. -/
theorem eq_zero_of_isBinaryVec_sum_eq_one_of_ne {z : ι → ℝ} {i j : ι} (hz : IsBinaryVec z)
    (hsum : ∑ k, z k = 1) (hi : z i = 1) (hne : j ≠ i) : z j = 0 := by
  classical
  have herase : ∑ k ∈ Finset.univ.erase i, z k = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)
    linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ (isBinaryVec_iff.mp hz k).nonneg).mp herase j
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)

/-- If a binary vector `z : ι → ℝ` satisfies `∑ i, z i = 1`, then there exists a unique index `i`
such that `z i = 1`. -/
theorem existsUnique_eq_one_of_isBinaryVec_sum_eq_one {z : ι → ℝ} (hz : IsBinaryVec z)
    (hsum : ∑ i, z i = 1) : ∃! i, z i = 1 := by
  have hex : ∃ i, z i = 1 := by
    by_contra hno
    push Not at hno
    have hzero : ∀ i, z i = 0 := fun i ↦ (isBinaryVec_iff.mp hz i).eq_zero_of_ne_one (hno i)
    simp [hzero] at hsum
  rcases hex with ⟨i, hi⟩
  refine ⟨i, hi, fun j hj ↦ by_contra fun hne ↦ ?_⟩
  have hj0 := eq_zero_of_isBinaryVec_sum_eq_one_of_ne hz hsum hi hne
  linarith

end BinarySelectorSums

/-! ### 2. Gated multiple-choice disaggregation and perspective homogenization -/

section MultipleChoiceDefs

/-- Gated binary multiple-choice box disaggregation over `ℝ`: binary gate `u ∈ {0, 1}`, binary
selector vector `z ∈ {0, 1}^ι` summing to `u`, disaggregated vectors `w : ι → d → ℝ` summing
coordinatewise to `x : d → ℝ`, and variable-bound linking `z i * ℓ i k ≤ w i k ≤ z i * r i k`. -/
def IsMultipleChoiceBox {ι d : Type*} [Fintype ι] (u : ℝ) (ℓ r : ι → d → ℝ)
    (z : ι → ℝ) (w : ι → d → ℝ) (x : d → ℝ) : Prop :=
  IsBinary u ∧ IsBinaryVec z ∧ (∑ i, z i = u) ∧ (∀ k, ∑ i, w i k = x k) ∧
    (∀ i k, z i * ℓ i k ≤ w i k ∧ w i k ≤ z i * r i k)

lemma isMultipleChoiceBox_def {ι d : Type*} [Fintype ι] (u : ℝ) (ℓ r : ι → d → ℝ)
    (z : ι → ℝ) (w : ι → d → ℝ) (x : d → ℝ) :
    IsMultipleChoiceBox u ℓ r z w x =
      (IsBinary u ∧ IsBinaryVec z ∧ (∑ i, z i = u) ∧ (∀ k, ∑ i, w i k = x k) ∧
        (∀ i k, z i * ℓ i k ≤ w i k ∧ w i k ≤ z i * r i k)) := rfl

@[simp, grind =]
lemma isMultipleChoiceBox_iff {ι d : Type*} [Fintype ι] {u : ℝ} {ℓ r : ι → d → ℝ}
    {z : ι → ℝ} {w : ι → d → ℝ} {x : d → ℝ} :
    IsMultipleChoiceBox u ℓ r z w x ↔
      IsBinary u ∧ IsBinaryVec z ∧ (∑ i, z i = u) ∧ (∀ k, ∑ i, w i k = x k) ∧
        (∀ i k, z i * ℓ i k ≤ w i k ∧ w i k ≤ z i * r i k) := Iff.rfl

/-- Perspective-homogenized polyhedral constraints `(A i *ᵥ w i) p + z i * c i p ≤ 0` for
disaggregated vectors `w : ι → d → ℝ` and binary selector weights `z : ι → ℝ`. -/
def IsHomogenizedPolytope {ι m d : Type*} [Fintype d] (A : ι → Matrix m d ℝ)
    (c : ι → m → ℝ) (z : ι → ℝ) (w : ι → d → ℝ) : Prop :=
  ∀ i p, (A i *ᵥ w i) p + z i * c i p ≤ 0

lemma isHomogenizedPolytope_def {ι m d : Type*} [Fintype d] (A : ι → Matrix m d ℝ)
    (c : ι → m → ℝ) (z : ι → ℝ) (w : ι → d → ℝ) :
    IsHomogenizedPolytope A c z w = (∀ i p, (A i *ᵥ w i) p + z i * c i p ≤ 0) := rfl

@[simp, grind =]
lemma isHomogenizedPolytope_iff {ι m d : Type*} [Fintype d] {A : ι → Matrix m d ℝ}
    {c : ι → m → ℝ} {z : ι → ℝ} {w : ι → d → ℝ} :
    IsHomogenizedPolytope A c z w ↔ ∀ i p, (A i *ᵥ w i) p + z i * c i p ≤ 0 := Iff.rfl

/-- Disaggregated piecewise-affine evaluation `∑ i, (a i ⬝ᵥ w i + b i * z i)` over `ℝ`. -/
def disaggAffineEval {ι d : Type*} [Fintype ι] [Fintype d] (a : ι → d → ℝ) (b : ι → ℝ)
    (z : ι → ℝ) (w : ι → d → ℝ) : ℝ :=
  ∑ i, (a i ⬝ᵥ w i + b i * z i)

lemma disaggAffineEval_def {ι d : Type*} [Fintype ι] [Fintype d] (a : ι → d → ℝ) (b : ι → ℝ)
    (z : ι → ℝ) (w : ι → d → ℝ) :
    disaggAffineEval a b z w = ∑ i, (a i ⬝ᵥ w i + b i * z i) := rfl

@[simp, grind =]
theorem disaggAffineEval_zero {ι d : Type*} [Fintype ι] [Fintype d] (a : ι → d → ℝ) (b : ι → ℝ) :
    disaggAffineEval a b 0 0 = 0 := by
  simp [disaggAffineEval_def]

end MultipleChoiceDefs

section MultipleChoiceExactness

/-- For arbitrary box bounds `ℓ, r`, the zero assignment `(z, w, x) = (0, 0, 0)` satisfies
`IsMultipleChoiceBox 0 ℓ r 0 0 0`. -/
theorem isMultipleChoiceBox_zero {ι d : Type*} [Fintype ι] (ℓ r : ι → d → ℝ) :
    IsMultipleChoiceBox 0 ℓ r 0 0 0 :=
  ⟨isBinary_zero, isBinaryVec_zero, by simp, fun _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- When the binary gate is `u = 0` (with `ℓ, r` completely arbitrary), any `(z, w, x)` satisfying
`IsMultipleChoiceBox 0 ℓ r z w x` collapses identically to `(0, 0, 0)`. -/
theorem IsMultipleChoiceBox.eq_zero_triple_of_gate_zero {ι d : Type*} [Fintype ι]
    {ℓ r : ι → d → ℝ} {z : ι → ℝ} {w : ι → d → ℝ} {x : d → ℝ}
    (h : IsMultipleChoiceBox 0 ℓ r z w x) :
    z = 0 ∧ w = 0 ∧ x = 0 := by
  have hz : ∀ i, z i = 0 := eq_zero_of_isBinaryVec_sum_eq_zero h.2.1 h.2.2.1
  have hw : ∀ i k, w i k = 0 := by
    intro i k
    have hb := h.2.2.2.2 i k
    rw [hz i, zero_mul, zero_mul] at hb
    exact le_antisymm hb.2 hb.1
  have hx : ∀ k, x k = 0 := by
    intro k
    rw [← h.2.2.2.1 k]
    simp [hw]
  exact ⟨funext hz, funext fun i ↦ funext (hw i), funext hx⟩

/-- Exact characterization of `IsMultipleChoiceBox` at gate `u = 0` for arbitrary `ℓ, r`. -/
theorem isMultipleChoiceBox_zero_iff {ι d : Type*} [Fintype ι] {ℓ r : ι → d → ℝ}
    {z : ι → ℝ} {w : ι → d → ℝ} {x : d → ℝ} :
    IsMultipleChoiceBox 0 ℓ r z w x ↔ z = 0 ∧ w = 0 ∧ x = 0 :=
  ⟨IsMultipleChoiceBox.eq_zero_triple_of_gate_zero,
    by rintro ⟨rfl, rfl, rfl⟩; exact isMultipleChoiceBox_zero ℓ r⟩

/-- Inactive-branch collapse at `u = 0` (for arbitrary `ℓ, r`): `IsMultipleChoiceBox 0 ℓ r z w x`
forces `z = 0`, `w = 0`, `x = 0`, and `disaggAffineEval a b z w = 0`. -/
theorem IsMultipleChoiceBox.eq_zero_of_gate_zero {ι d : Type*} [Fintype ι] [Fintype d]
    {ℓ r : ι → d → ℝ} {z : ι → ℝ} {w : ι → d → ℝ} {x : d → ℝ}
    (h : IsMultipleChoiceBox 0 ℓ r z w x) (a : ι → d → ℝ) (b : ι → ℝ) :
    z = 0 ∧ w = 0 ∧ x = 0 ∧ disaggAffineEval a b z w = 0 := by
  rcases h.eq_zero_triple_of_gate_zero with ⟨rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, disaggAffineEval_zero a b⟩

/-- Active-regime extraction from `IsMultipleChoiceBox 1 ℓ r z w x` given `z i = 1`: `w i = x`,
all other regimes `j ≠ i` satisfy `z j = 0 ∧ w j = 0`, and `x` lies in `[ℓ i, r i]`. -/
theorem IsMultipleChoiceBox.active_of_eq_one {ι d : Type*} [Fintype ι]
    {ℓ r : ι → d → ℝ} {z : ι → ℝ} {w : ι → d → ℝ} {x : d → ℝ} {i : ι}
    (h : IsMultipleChoiceBox 1 ℓ r z w x) (hi : z i = 1) :
    w i = x ∧ (∀ j, j ≠ i → z j = 0 ∧ w j = 0) ∧ (∀ k, ℓ i k ≤ x k ∧ x k ≤ r i k) := by
  classical
  have hother : ∀ j, j ≠ i → z j = 0 ∧ w j = 0 := by
    intro j hne
    have hzj : z j = 0 := eq_zero_of_isBinaryVec_sum_eq_one_of_ne h.2.1 h.2.2.1 hi hne
    refine ⟨hzj, funext fun k ↦ ?_⟩
    have hb := h.2.2.2.2 j k
    rw [hzj, zero_mul, zero_mul] at hb
    exact le_antisymm hb.2 hb.1
  have hwi : w i = x := funext fun k ↦ by
    rw [← h.2.2.2.1 k]
    symm
    exact Finset.sum_eq_single i (fun j _ hne ↦ congr_fun (hother j hne).2 k)
      (fun hnot ↦ absurd (Finset.mem_univ i) hnot)
  have hbox : ∀ k, ℓ i k ≤ x k ∧ x k ≤ r i k := by
    intro k
    have hb := h.2.2.2.2 i k
    rw [hi, one_mul, one_mul, hwi] at hb
    exact hb
  exact ⟨hwi, hother, hbox⟩

/-- Unique active regime theorem at `u = 1`: whenever `IsMultipleChoiceBox 1 ℓ r z w x` holds,
there exists a unique `i : ι` with `z i = 1`, `w i = x`, `z j = 0 ∧ w j = 0` for all `j ≠ i`,
and `ℓ i k ≤ x k ≤ r i k` for all `k`. -/
theorem IsMultipleChoiceBox.existsUnique_active_of_gate_one {ι d : Type*} [Fintype ι]
    {ℓ r : ι → d → ℝ} {z : ι → ℝ} {w : ι → d → ℝ} {x : d → ℝ}
    (h : IsMultipleChoiceBox 1 ℓ r z w x) :
    ∃! i, z i = 1 ∧ w i = x ∧ (∀ j, j ≠ i → z j = 0 ∧ w j = 0) ∧
      (∀ k, ℓ i k ≤ x k ∧ x k ≤ r i k) := by
  obtain ⟨i, hi, huniq⟩ := existsUnique_eq_one_of_isBinaryVec_sum_eq_one h.2.1 h.2.2.1
  refine ⟨i, ⟨hi, h.active_of_eq_one hi⟩, fun j hj ↦ huniq j hj.1⟩

/-- When `IsMultipleChoiceBox 1 ℓ r z w x` holds and `z i = 1`, the disaggregated affine
evaluation collapses to the active piece `a i ⬝ᵥ x + b i`. -/
theorem IsMultipleChoiceBox.disaggAffineEval_eq_of_active {ι d : Type*} [Fintype ι] [Fintype d]
    {ℓ r : ι → d → ℝ} {z : ι → ℝ} {w : ι → d → ℝ} {x : d → ℝ} {i : ι}
    (h : IsMultipleChoiceBox 1 ℓ r z w x) (hi : z i = 1) (a : ι → d → ℝ) (b : ι → ℝ) :
    disaggAffineEval a b z w = a i ⬝ᵥ x + b i := by
  classical
  obtain ⟨hwi, hother, _⟩ := h.active_of_eq_one hi
  rw [disaggAffineEval_def, Finset.sum_eq_single i]
  · rw [hwi, hi, mul_one]
  · intro j _ hne
    rcases hother j hne with ⟨hzj, hwj⟩
    simp [hzj, hwj]
  · intro hnot
    exact absurd (Finset.mem_univ i) hnot

/-- Perspective-homogenized polyhedral constraints `IsHomogenizedPolytope A c 0 0` hold
unconditionally at `(z, w) = (0, 0)` for all `A` and `c` (even when `0` is excluded from the
underlying polyhedra `A i *ᵥ x + c i ≤ 0`). -/
theorem isHomogenizedPolytope_zero {ι m d : Type*} [Fintype d]
    (A : ι → Matrix m d ℝ) (c : ι → m → ℝ) :
    IsHomogenizedPolytope A c 0 0 := by
  intro i p
  simp

/-- When `IsMultipleChoiceBox 1 ℓ r z w x` and `IsHomogenizedPolytope A c z w` hold with `z i = 1`,
`x` satisfies the active polyhedral constraint `(A i *ᵥ x) p + c i p ≤ 0` for every row `p`. -/
theorem IsHomogenizedPolytope.active_le_of_eq_one {ι m d : Type*} [Fintype ι] [Fintype d]
    {A : ι → Matrix m d ℝ} {c : ι → m → ℝ} {ℓ r : ι → d → ℝ}
    {z : ι → ℝ} {w : ι → d → ℝ} {x : d → ℝ} {i : ι}
    (hP : IsHomogenizedPolytope A c z w) (hMC : IsMultipleChoiceBox 1 ℓ r z w x) (hi : z i = 1) :
    ∀ p, (A i *ᵥ x) p + c i p ≤ 0 := by
  obtain ⟨hwi, _, _⟩ := hMC.active_of_eq_one hi
  intro p
  have hp := hP i p
  rwa [hwi, hi, one_mul] at hp

/-- Constructive completeness of the multiple-choice formulation: if `x` satisfies the box bounds
`ℓ i k ≤ x k ≤ r i k` and polyhedral inequalities `(A i *ᵥ x) p + c i p ≤ 0` for regime `i`, then
there exist `z` and `w` with `z i = 1` satisfying `IsMultipleChoiceBox 1 ℓ r z w x`,
`IsHomogenizedPolytope A c z w`, and `disaggAffineEval a b z w = a i ⬝ᵥ x + b i`. -/
theorem exists_isMultipleChoice_of_active {ι m d : Type*} [Fintype ι] [Fintype d]
    {ℓ r : ι → d → ℝ} {A : ι → Matrix m d ℝ} {c : ι → m → ℝ}
    (a : ι → d → ℝ) (b : ι → ℝ) {i : ι} {x : d → ℝ}
    (hbox : ∀ k, ℓ i k ≤ x k ∧ x k ≤ r i k)
    (hpoly : ∀ p, (A i *ᵥ x) p + c i p ≤ 0) :
    ∃ z w, z i = 1 ∧ IsMultipleChoiceBox 1 ℓ r z w x ∧
      IsHomogenizedPolytope A c z w ∧ disaggAffineEval a b z w = a i ⬝ᵥ x + b i := by
  classical
  let z : ι → ℝ := fun j ↦ if j = i then 1 else 0
  let w : ι → d → ℝ := fun j ↦ if j = i then x else 0
  have hzi : z i = 1 := by simp [z]
  have hMC : IsMultipleChoiceBox 1 ℓ r z w x := by
    refine ⟨isBinary_one, fun j ↦ isBinary_ite (j = i), ?_, ?_, ?_⟩
    · simp [z]
    · intro k
      have hw_apply : ∀ j, w j k = if j = i then x k else 0 := by
        intro j; dsimp [w]; split_ifs <;> rfl
      simp [hw_apply]
    · intro j k
      dsimp [z, w]
      split_ifs with hji
      · subst hji
        simpa only [one_mul] using hbox k
      · simp
  have hP : IsHomogenizedPolytope A c z w := by
    intro j p
    dsimp [z, w]
    split_ifs with hji
    · subst hji
      simpa only [one_mul] using hpoly p
    · simp
  exact ⟨z, w, hzi, hMC, hP, hMC.disaggAffineEval_eq_of_active hzi a b⟩

/-- Projected disjunctive equivalence for the gated multiple-choice system: `(u, x, y)` lifts to a
feasible pair `(z, w)` if and only if either `(u, x, y) = (0, 0, 0)` or `u = 1` and `x` lies in
some regime box `[ℓ i, r i]` and polyhedron `{x | A i *ᵥ x + c i ≤ 0}` with
`y = a i ⬝ᵥ x + b i`. -/
theorem exists_isMultipleChoice_iff {ι m d : Type*} [Fintype ι] [Fintype d]
    {u : ℝ} {ℓ r : ι → d → ℝ} {A : ι → Matrix m d ℝ} {c : ι → m → ℝ}
    {a : ι → d → ℝ} {b : ι → ℝ} {x : d → ℝ} {y : ℝ} :
    (∃ z w, IsMultipleChoiceBox u ℓ r z w x ∧ IsHomogenizedPolytope A c z w ∧
      y = disaggAffineEval a b z w) ↔
    (u = 0 ∧ x = 0 ∧ y = 0) ∨
      (u = 1 ∧ ∃ i, (∀ k, ℓ i k ≤ x k ∧ x k ≤ r i k) ∧
        (∀ p, (A i *ᵥ x) p + c i p ≤ 0) ∧ y = a i ⬝ᵥ x + b i) := by
  constructor
  · rintro ⟨z, w, hMC, hP, rfl⟩
    rcases hMC.1 with rfl | rfl
    · obtain ⟨_, _, hx, hy⟩ := hMC.eq_zero_of_gate_zero a b
      exact Or.inl ⟨rfl, hx, hy⟩
    · obtain ⟨i, ⟨hi, _, _, hbox⟩, _⟩ := hMC.existsUnique_active_of_gate_one
      exact Or.inr ⟨rfl, i, hbox, hP.active_le_of_eq_one hMC hi,
        hMC.disaggAffineEval_eq_of_active hi a b⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, i, hbox, hpoly, rfl⟩)
    · exact ⟨0, 0, isMultipleChoiceBox_zero ℓ r, isHomogenizedPolytope_zero A c,
        (disaggAffineEval_zero a b).symm⟩
    · obtain ⟨z, w, _, hMC, hP, heval⟩ := exists_isMultipleChoice_of_active a b hbox hpoly
      exact ⟨z, w, hMC, hP, heval.symm⟩

/-- Sharpness of perspective homogenization on the inactive branch (`u = 0`): if some regime `i₀`
excludes the origin via `0 < c i₀ p₀`, then replacing `IsHomogenizedPolytope A c z w` by the
unhomogenized constraints `∀ i p, (A i *ᵥ w i) p + c i p ≤ 0` renders `u = 0` strictly
infeasible. -/
theorem not_exists_inhomogeneous_of_gate_zero {ι m d : Type*} [Fintype ι] [Fintype d]
    {ℓ r : ι → d → ℝ} {A : ι → Matrix m d ℝ} {c : ι → m → ℝ} {i₀ : ι} {p₀ : m}
    (hc : 0 < c i₀ p₀) :
    ¬ ∃ z w x, IsMultipleChoiceBox 0 ℓ r z w x ∧ ∀ i p, (A i *ᵥ w i) p + c i p ≤ 0 := by
  rintro ⟨z, w, x, hMC, hInhom⟩
  rcases hMC.eq_zero_triple_of_gate_zero with ⟨_, rfl, _⟩
  have hp := hInhom i₀ p₀
  simp only [Pi.zero_apply, Matrix.mulVec_zero, zero_add] at hp
  linarith

/-- Total infeasibility of unhomogenized multiple-choice constraints: if `2 ≤ Fintype.card ι` and
every regime excludes the origin (`∀ i, ∃ p, 0 < c i p`), then for *every* `u : ℝ` (including both
`u = 0` and `u = 1`), no `(z, w, x)` satisfies `IsMultipleChoiceBox u ℓ r z w x` together with
`∀ i p, (A i *ᵥ w i) p + c i p ≤ 0`. -/
theorem not_exists_inhomogeneous_of_all_origin_excluded {ι m d : Type*} [Fintype ι] [Fintype d]
    {ℓ r : ι → d → ℝ} {A : ι → Matrix m d ℝ} {c : ι → m → ℝ}
    (hcard : 2 ≤ Fintype.card ι) (hc : ∀ i, ∃ p, 0 < c i p) (u : ℝ) :
    ¬ ∃ z w x, IsMultipleChoiceBox u ℓ r z w x ∧ ∀ i p, (A i *ᵥ w i) p + c i p ≤ 0 := by
  rintro ⟨z, w, x, hMC, hInhom⟩
  rcases hMC.1 with rfl | rfl
  · have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i₀⟩ := hne
    obtain ⟨p₀, hp₀⟩ := hc i₀
    exact not_exists_inhomogeneous_of_gate_zero hp₀ ⟨z, w, x, hMC, hInhom⟩
  · obtain ⟨i, ⟨_, _, hother, _⟩, _⟩ := hMC.existsUnique_active_of_gate_one
    have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨j, hji⟩ := exists_ne i
    have hwj : w j = 0 := (hother j hji).2
    obtain ⟨p, hp⟩ := hc j
    have hle := hInhom j p
    rw [hwj, Matrix.mulVec_zero, Pi.zero_apply, zero_add] at hle
    linarith

end MultipleChoiceExactness

/-! ### 3. One-dimensional secant interpolation and 1D multiple-choice equivalence -/

section SecantInterpolation

/-- Slope `(y₁ - y₀) / (x₁ - x₀)` of the secant line through `(x₀, y₀)` and `(x₁, y₁)` in `ℝ²`
(totalized to `0` if `x₀ = x₁`). -/
noncomputable def secantSlope (x₀ y₀ x₁ y₁ : ℝ) : ℝ :=
  (y₁ - y₀) / (x₁ - x₀)

lemma secantSlope_def (x₀ y₀ x₁ y₁ : ℝ) :
    secantSlope x₀ y₀ x₁ y₁ = (y₁ - y₀) / (x₁ - x₀) := rfl

@[simp, grind =]
lemma secantSlope_apply (x₀ y₀ x₁ y₁ : ℝ) :
    secantSlope x₀ y₀ x₁ y₁ = (y₁ - y₀) / (x₁ - x₀) := rfl

/-- Vertical intercept `(y₀ * x₁ - y₁ * x₀) / (x₁ - x₀)` of the secant line through `(x₀, y₀)` and
`(x₁, y₁)` in `ℝ²` (totalized to `0` if `x₀ = x₁`). -/
noncomputable def secantIntercept (x₀ y₀ x₁ y₁ : ℝ) : ℝ :=
  (y₀ * x₁ - y₁ * x₀) / (x₁ - x₀)

lemma secantIntercept_def (x₀ y₀ x₁ y₁ : ℝ) :
    secantIntercept x₀ y₀ x₁ y₁ = (y₀ * x₁ - y₁ * x₀) / (x₁ - x₀) := rfl

@[simp, grind =]
lemma secantIntercept_apply (x₀ y₀ x₁ y₁ : ℝ) :
    secantIntercept x₀ y₀ x₁ y₁ = (y₀ * x₁ - y₁ * x₀) / (x₁ - x₀) := rfl

/-- Exact interpolation at the left endpoint `x₀` whenever `x₀ ≠ x₁`. -/
theorem secant_eval_left {x₀ y₀ x₁ y₁ : ℝ} (hx : x₀ ≠ x₁) :
    secantSlope x₀ y₀ x₁ y₁ * x₀ + secantIntercept x₀ y₀ x₁ y₁ = y₀ := by
  have hsub : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [secantSlope_apply, secantIntercept_apply]
  field_simp [hsub]
  ring

/-- Exact interpolation at the right endpoint `x₁` whenever `x₀ ≠ x₁`. -/
theorem secant_eval_right {x₀ y₀ x₁ y₁ : ℝ} (hx : x₀ ≠ x₁) :
    secantSlope x₀ y₀ x₁ y₁ * x₁ + secantIntercept x₀ y₀ x₁ y₁ = y₁ := by
  have hsub : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [secantSlope_apply, secantIntercept_apply]
  field_simp [hsub]
  ring

/-- Exact affine-combination interpolation along the secant through `(x₀, y₀)` and `(x₁, y₁)` when
`x₀ ≠ x₁`. -/
theorem secant_eval_affine {x₀ y₀ x₁ y₁ : ℝ} (hx : x₀ ≠ x₁) (t : ℝ) :
    secantSlope x₀ y₀ x₁ y₁ * ((1 - t) * x₀ + t * x₁) + secantIntercept x₀ y₀ x₁ y₁ =
      (1 - t) * y₀ + t * y₁ := by
  have hL := secant_eval_left (y₀ := y₀) (y₁ := y₁) hx
  have hR := secant_eval_right (y₀ := y₀) (y₁ := y₁) hx
  calc
    secantSlope x₀ y₀ x₁ y₁ * ((1 - t) * x₀ + t * x₁) + secantIntercept x₀ y₀ x₁ y₁
      = (1 - t) * (secantSlope x₀ y₀ x₁ y₁ * x₀ + secantIntercept x₀ y₀ x₁ y₁) +
          t * (secantSlope x₀ y₀ x₁ y₁ * x₁ + secantIntercept x₀ y₀ x₁ y₁) := by ring
    _ = (1 - t) * y₀ + t * y₁ := by rw [hL, hR]

/-- Shared-breakpoint continuity: consecutive secant segments on `[x₀, x₁]` and `[x₁, x₂]` sharing
the nodal point `(x₁, y₁)` agree at `x₁`. -/
theorem secant_eval_shared_breakpoint {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ}
    (hx₀₁ : x₀ ≠ x₁) (hx₁₂ : x₁ ≠ x₂) :
    secantSlope x₀ y₀ x₁ y₁ * x₁ + secantIntercept x₀ y₀ x₁ y₁ =
      secantSlope x₁ y₁ x₂ y₂ * x₁ + secantIntercept x₁ y₁ x₂ y₂ := by
  rw [secant_eval_right hx₀₁, secant_eval_left hx₁₂]

/-- Odd-function slope symmetry: negating and reversing the endpoints `(-x₁, -y₁)` and
`(-x₀, -y₀)` preserves `secantSlope`. -/
theorem secantSlope_neg_endpoints (x₀ y₀ x₁ y₁ : ℝ) :
    secantSlope (-x₁) (-y₁) (-x₀) (-y₀) = secantSlope x₀ y₀ x₁ y₁ := by
  rw [secantSlope_apply, secantSlope_apply]
  congr 1 <;> ring

/-- Odd-function intercept symmetry: negating and reversing the endpoints `(-x₁, -y₁)` and
`(-x₀, -y₀)` negates `secantIntercept`. -/
theorem secantIntercept_neg_endpoints (x₀ y₀ x₁ y₁ : ℝ) :
    secantIntercept (-x₁) (-y₁) (-x₀) (-y₀) = -secantIntercept x₀ y₀ x₁ y₁ := by
  rw [secantIntercept_apply, secantIntercept_apply, ← neg_div]
  congr 1 <;> ring

/-- Origin-symmetric odd secant slope: for `x₁ ≠ 0`, the secant through `(-x₁, -y₁)` and
`(x₁, y₁)` has slope `y₁ / x₁`. -/
theorem secantSlope_symm_origin {x₁ y₁ : ℝ} (hx : x₁ ≠ 0) :
    secantSlope (-x₁) (-y₁) x₁ y₁ = y₁ / x₁ := by
  have hne : -x₁ ≠ x₁ := fun h ↦ hx (by linarith)
  have hL := secant_eval_left (y₀ := -y₁) (y₁ := y₁) hne
  have hR := secant_eval_right (y₀ := -y₁) (y₁ := y₁) hne
  have hmul : secantSlope (-x₁) (-y₁) x₁ y₁ * (2 * x₁) = 2 * y₁ := by linarith
  have h2x : 2 * x₁ ≠ 0 := mul_ne_zero two_ne_zero hx
  rw [eq_div_iff hx]
  linarith

/-- Origin-symmetric odd secant intercept: for `x₁ ≠ 0`, the secant through `(-x₁, -y₁)` and
`(x₁, y₁)` passes through the origin (`secantIntercept (-x₁) (-y₁) x₁ y₁ = 0`). -/
theorem secantIntercept_symm_origin {x₁ y₁ : ℝ} (hx : x₁ ≠ 0) :
    secantIntercept (-x₁) (-y₁) x₁ y₁ = 0 := by
  have hne : -x₁ ≠ x₁ := fun h ↦ hx (by linarith)
  have hL := secant_eval_left (y₀ := -y₁) (y₁ := y₁) hne
  have hR := secant_eval_right (y₀ := -y₁) (y₁ := y₁) hne
  linarith

/-- Equivalence between one-dimensional multiple-choice disaggregation over `Fin m` (`d = Fin 1`)
and piecewise-affine secant evaluation across consecutive breakpoints `(b i.castSucc, b i.succ)`. -/
theorem exists_isMultipleChoiceBox_secant_iff {m : ℕ} (b v : Fin (m + 1) → ℝ) (x y : ℝ) :
    (∃ z : Fin m → ℝ, ∃ w : Fin m → Fin 1 → ℝ,
      IsMultipleChoiceBox 1 (fun i _ ↦ b i.castSucc) (fun i _ ↦ b i.succ) z w (fun _ ↦ x) ∧
      y = disaggAffineEval
        (fun i _ ↦ secantSlope (b i.castSucc) (v i.castSucc) (b i.succ) (v i.succ))
        (fun i ↦ secantIntercept (b i.castSucc) (v i.castSucc) (b i.succ) (v i.succ)) z w) ↔
    ∃ i : Fin m, b i.castSucc ≤ x ∧ x ≤ b i.succ ∧
      y = secantSlope (b i.castSucc) (v i.castSucc) (b i.succ) (v i.succ) * x +
        secantIntercept (b i.castSucc) (v i.castSucc) (b i.succ) (v i.succ) := by
  let A0 : Fin m → Matrix (Fin 0) (Fin 1) ℝ := fun _ ↦ 0
  let c0 : Fin m → Fin 0 → ℝ := fun _ ↦ 0
  have hvac : ∀ (z : Fin m → ℝ) (w : Fin m → Fin 1 → ℝ), IsHomogenizedPolytope A0 c0 z w :=
    fun _ _ _ p ↦ Fin.elim0 p
  have hiff := exists_isMultipleChoice_iff (u := 1)
    (ℓ := fun i (_ : Fin 1) ↦ b i.castSucc) (r := fun i (_ : Fin 1) ↦ b i.succ)
    (A := A0) (c := c0)
    (a := fun i (_ : Fin 1) ↦ secantSlope (b i.castSucc) (v i.castSucc) (b i.succ) (v i.succ))
    (b := fun i ↦ secantIntercept (b i.castSucc) (v i.castSucc) (b i.succ) (v i.succ))
    (x := fun _ ↦ x) (y := y)
  constructor
  · rintro ⟨z, w, hMC, hy⟩
    rcases hiff.mp ⟨z, w, hMC, hvac z w, hy⟩ with ⟨h10, _, _⟩ | ⟨_, i, hbox, _, hyi⟩
    · norm_num at h10
    · refine ⟨i, (hbox 0).1, (hbox 0).2, ?_⟩
      simpa [dotProduct] using hyi
  · rintro ⟨i, hlo, hhi, hyi⟩
    have hbox : ∀ k : Fin 1, b i.castSucc ≤ x ∧ x ≤ b i.succ := fun _ ↦ ⟨hlo, hhi⟩
    have hpoly : ∀ p : Fin 0, (A0 i *ᵥ fun _ ↦ x) p + c0 i p ≤ 0 := fun p ↦ Fin.elim0 p
    have hy' : y =
        (fun _ : Fin 1 ↦ secantSlope (b i.castSucc) (v i.castSucc) (b i.succ) (v i.succ)) ⬝ᵥ
          (fun _ : Fin 1 ↦ x) +
          secantIntercept (b i.castSucc) (v i.castSucc) (b i.succ) (v i.succ) := by
      simpa [dotProduct] using hyi
    obtain ⟨z, w, hMC, _, hy⟩ := hiff.mpr (Or.inr ⟨rfl, i, hbox, hpoly, hy'⟩)
    exact ⟨z, w, hMC, hy⟩

/-- Single-valuedness of secant evaluation across strictly increasing breakpoints: if `StrictMono b`
and `x` belongs to both `[b i.castSucc, b i.succ]` and `[b j.castSucc, b j.succ]`, then both
segment secants evaluate to the same value at `x` (including at shared interior breakpoints). -/
theorem secant_unique_of_strictMono_breakpoints {m : ℕ} {b : Fin (m + 1) → ℝ}
    (hb : StrictMono b) (v : Fin (m + 1) → ℝ) {i j : Fin m} {x : ℝ}
    (hi : b i.castSucc ≤ x ∧ x ≤ b i.succ) (hj : b j.castSucc ≤ x ∧ x ≤ b j.succ) :
    secantSlope (b i.castSucc) (v i.castSucc) (b i.succ) (v i.succ) * x +
        secantIntercept (b i.castSucc) (v i.castSucc) (b i.succ) (v i.succ) =
      secantSlope (b j.castSucc) (v j.castSucc) (b j.succ) (v j.succ) * x +
        secantIntercept (b j.castSucc) (v j.castSucc) (b j.succ) (v j.succ) := by
  have aux : ∀ {p q : Fin m}, p ≤ q →
      b p.castSucc ≤ x ∧ x ≤ b p.succ → b q.castSucc ≤ x ∧ x ≤ b q.succ →
      secantSlope (b p.castSucc) (v p.castSucc) (b p.succ) (v p.succ) * x +
          secantIntercept (b p.castSucc) (v p.castSucc) (b p.succ) (v p.succ) =
        secantSlope (b q.castSucc) (v q.castSucc) (b q.succ) (v q.succ) * x +
          secantIntercept (b q.castSucc) (v q.castSucc) (b q.succ) (v q.succ) := by
    intro p q hpq hp hq
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · rfl
    · have hps_le : p.succ ≤ q.castSucc := Fin.le_def.mpr (by
        simp only [Fin.val_succ, Fin.val_castSucc]
        exact Fin.lt_def.mp hlt)
      have hb_le : b p.succ ≤ b q.castSucc := hb.monotone hps_le
      have hps_eq : p.succ = q.castSucc := by
        by_contra hne
        have hb_lt : b p.succ < b q.castSucc := hb (lt_of_le_of_ne hps_le hne)
        linarith [hp.2, hq.1]
      have hx_eq : x = b p.succ := le_antisymm hp.2 (by linarith [hq.1, hb_le])
      have hp_ne : b p.castSucc ≠ b p.succ :=
        (hb (Fin.castSucc_lt_succ (i := p))).ne
      have hq_ne : b q.castSucc ≠ b q.succ :=
        (hb (Fin.castSucc_lt_succ (i := q))).ne
      calc
        secantSlope (b p.castSucc) (v p.castSucc) (b p.succ) (v p.succ) * x +
            secantIntercept (b p.castSucc) (v p.castSucc) (b p.succ) (v p.succ)
          = v p.succ := by rw [hx_eq, secant_eval_right hp_ne]
        _ = v q.castSucc := by rw [hps_eq]
        _ = secantSlope (b q.castSucc) (v q.castSucc) (b q.succ) (v q.succ) * x +
              secantIntercept (b q.castSucc) (v q.castSucc) (b q.succ) (v q.succ) := by
            rw [hx_eq, hps_eq, secant_eval_left hq_ne]
  rcases le_total i j with hij | hji
  · exact aux hij hi hj
  · exact (aux hji hj hi).symm

end SecantInterpolation

/-! ### 4. Concrete non-vacuity and sharpness benchmarks -/

section Benchmarks

private def quadBenchLo : Fin 4 → Fin 2 → ℝ
  | 0 => ![1, 1]
  | 1 => ![-3, 1]
  | 2 => ![-3, -3]
  | 3 => ![1, -3]

private def quadBenchHi : Fin 4 → Fin 2 → ℝ
  | 0 => ![3, 3]
  | 1 => ![-1, 3]
  | 2 => ![-1, -1]
  | 3 => ![3, -1]

private def quadBenchMat : Fin 4 → Matrix (Fin 3) (Fin 2) ℝ
  | 0 => Matrix.of fun p k ↦ match p, k with
      | 0, _ => 1
      | 1, 0 => -1 | 1, 1 => 0
      | 2, 0 => 0  | 2, 1 => -1
  | 1 => Matrix.of fun p k ↦ match p, k with
      | 0, 0 => -1 | 0, 1 => 1
      | 1, 0 => 1  | 1, 1 => 0
      | 2, 0 => 0  | 2, 1 => -1
  | 2 => Matrix.of fun p k ↦ match p, k with
      | 0, _ => -1
      | 1, 0 => 1  | 1, 1 => 0
      | 2, 0 => 0  | 2, 1 => 1
  | 3 => Matrix.of fun p k ↦ match p, k with
      | 0, 0 => 1  | 0, 1 => -1
      | 1, 0 => -1 | 1, 1 => 0
      | 2, 0 => 0  | 2, 1 => 1

private def quadBenchOffset : Fin 4 → Fin 3 → ℝ :=
  fun _ ↦ ![-5, 1, 1]

private def quadBenchSlope : Fin 4 → Fin 2 → ℝ
  | 0 => ![3, 4]
  | 1 => ![-2, 5]
  | 2 => ![-3, -4]
  | 3 => ![2, -5]

private def quadBenchIntercept : Fin 4 → ℝ :=
  ![2, 1, -2, -1]

private def quadBenchCenter : Fin 4 → Fin 2 → ℝ
  | 0 => ![2, 2]
  | 1 => ![-2, 2]
  | 2 => ![-2, -2]
  | 3 => ![2, -2]

/-- Four-regime planar (`ι = Fin 4`, `d = Fin 2`, `m = Fin 3`) benchmark with strict interior boxes
(`ℓ i k < r i k`) where every regime polyhedron excludes the origin (`0 < c i 1`), simultaneously
witnessing:
(1) inactive feasibility at `(u, x, y) = (0, 0, 0)` under perspective homogenization;
(2) active inhabitation of every regime `i : Fin 4`, with exact evaluations `y = 16` at `(2, 2)`
(regime `0`) and `y = 15` at `(-2, 2)` (regime `1`); and
(3) complete infeasibility of the unhomogenized polyhedral constraints across *every* `u : ℝ`. -/
theorem multipleChoice_quadrant_benchmark :
    ∃ (ℓ r : Fin 4 → Fin 2 → ℝ) (A : Fin 4 → Matrix (Fin 3) (Fin 2) ℝ)
      (c : Fin 4 → Fin 3 → ℝ) (a : Fin 4 → Fin 2 → ℝ) (b : Fin 4 → ℝ),
      (∀ i k, ℓ i k < r i k) ∧
      (∀ i, 0 < c i 1) ∧
      (∃ z w, IsMultipleChoiceBox 0 ℓ r z w 0 ∧
        IsHomogenizedPolytope A c z w ∧
        (0 : ℝ) = disaggAffineEval a b z w) ∧
      (∀ i : Fin 4, ∃ x z w, z i = 1 ∧ IsMultipleChoiceBox 1 ℓ r z w x ∧
        IsHomogenizedPolytope A c z w) ∧
      (∃ z w, z 0 = 1 ∧ IsMultipleChoiceBox 1 ℓ r z w (fun _ ↦ 2) ∧
        IsHomogenizedPolytope A c z w ∧
        disaggAffineEval a b z w = 16) ∧
      (∃ z w, z 1 = 1 ∧ IsMultipleChoiceBox 1 ℓ r z w (fun k ↦ if k = 0 then -2 else 2) ∧
        IsHomogenizedPolytope A c z w ∧
        disaggAffineEval a b z w = 15) ∧
      (∀ u : ℝ, ¬ ∃ z w x, IsMultipleChoiceBox u ℓ r z w x ∧
        ∀ i p, (A i *ᵥ w i) p + c i p ≤ 0) := by
  have hCenterBox : ∀ i : Fin 4, ∀ k : Fin 2,
      quadBenchLo i k ≤ quadBenchCenter i k ∧ quadBenchCenter i k ≤ quadBenchHi i k := by
    intro i k; fin_cases i <;> fin_cases k <;>
      norm_num [quadBenchLo, quadBenchCenter, quadBenchHi]
  have hCenterPoly : ∀ i : Fin 4, ∀ p : Fin 3,
      (quadBenchMat i *ᵥ quadBenchCenter i) p + quadBenchOffset i p ≤ 0 := by
    intro i p; fin_cases i <;> fin_cases p <;>
      norm_num [quadBenchMat, quadBenchCenter, quadBenchOffset, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  refine ⟨quadBenchLo, quadBenchHi, quadBenchMat, quadBenchOffset, quadBenchSlope,
    quadBenchIntercept, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k; fin_cases i <;> fin_cases k <;> norm_num [quadBenchLo, quadBenchHi]
  · intro i; norm_num [quadBenchOffset]
  · exact ⟨0, 0, isMultipleChoiceBox_zero _ _, isHomogenizedPolytope_zero _ _,
      (disaggAffineEval_zero _ _).symm⟩
  · intro i
    obtain ⟨z, w, hzi, hMC, hP, _⟩ :=
      exists_isMultipleChoice_of_active quadBenchSlope quadBenchIntercept
        (hCenterBox i) (hCenterPoly i)
    exact ⟨quadBenchCenter i, z, w, hzi, hMC, hP⟩
  · have hbox : ∀ k : Fin 2, quadBenchLo 0 k ≤ (fun _ : Fin 2 ↦ (2 : ℝ)) k ∧
        (fun _ : Fin 2 ↦ (2 : ℝ)) k ≤ quadBenchHi 0 k := by
      intro k; fin_cases k <;> norm_num [quadBenchLo, quadBenchHi]
    have hpoly : ∀ p : Fin 3,
        (quadBenchMat 0 *ᵥ (fun _ : Fin 2 ↦ (2 : ℝ))) p + quadBenchOffset 0 p ≤ 0 := by
      intro p; fin_cases p <;>
        norm_num [quadBenchMat, quadBenchOffset, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    obtain ⟨z, w, hz0, hMC, hP, heval⟩ :=
      exists_isMultipleChoice_of_active quadBenchSlope quadBenchIntercept hbox hpoly
    refine ⟨z, w, hz0, hMC, hP, heval.trans ?_⟩
    norm_num [quadBenchSlope, quadBenchIntercept, dotProduct, Fin.sum_univ_two]
  · let x₁ : Fin 2 → ℝ := fun k ↦ if k = 0 then -2 else 2
    have hbox : ∀ k : Fin 2, quadBenchLo 1 k ≤ x₁ k ∧ x₁ k ≤ quadBenchHi 1 k := by
      intro k; fin_cases k <;> norm_num [x₁, quadBenchLo, quadBenchHi]
    have hpoly : ∀ p : Fin 3,
        (quadBenchMat 1 *ᵥ x₁) p + quadBenchOffset 1 p ≤ 0 := by
      intro p; fin_cases p <;>
        norm_num [x₁, quadBenchMat, quadBenchOffset, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    obtain ⟨z, w, hz1, hMC, hP, heval⟩ :=
      exists_isMultipleChoice_of_active quadBenchSlope quadBenchIntercept hbox hpoly
    refine ⟨z, w, hz1, hMC, hP, heval.trans ?_⟩
    norm_num [x₁, quadBenchSlope, quadBenchIntercept, dotProduct, Fin.sum_univ_two]
  · intro u
    apply not_exists_inhomogeneous_of_all_origin_excluded (ι := Fin 4) (by decide)
    intro i
    exact ⟨(1 : Fin 3), by norm_num [quadBenchOffset]⟩

/-- Concrete symmetric cubic-nodal 1D secant benchmark across breakpoints `-2 < -1 < 1 < 2` with
nodal values `-8, -1, 1, 8`, witnessing odd-segment slope/intercept symmetry (`slope = 7`,
`intercept = ±6` on `[-2, -1]` and `[1, 2]`) and zero-intercept origin secant on `[-1, 1]`. -/
theorem secant_symm_pwl_benchmark :
    secantSlope (-2) (-8) (-1) (-1) = 7 ∧
    secantSlope 1 1 2 8 = 7 ∧
    secantIntercept (-2) (-8) (-1) (-1) = 6 ∧
    secantIntercept 1 1 2 8 = -6 ∧
    secantSlope (-1) (-1) 1 1 = 1 ∧
    secantIntercept (-1) (-1) 1 1 = 0 := by
  simp only [secantSlope_apply, secantIntercept_apply]
  norm_num

end Benchmarks

end Optimization
