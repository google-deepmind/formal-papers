module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Graph-Laplacian Algebraic Stabilization Forms and Young Absorption

This module develops the discrete algebraic stabilization matrix and bilinear form associated with
a finite element stiffness matrix `A : Matrix ι ι ℝ`, symmetric nodal flux limiters
`α : Matrix ι ι ℝ`, and linear nodal evaluation functionals `eval : ι → V →ₗ[ℝ] ℝ`:

1. **Stabilization matrix entries (`algebraicStabCoeff`)**: off-diagonal entries
   `b_{ij} = -max{(1 - α_{ij}) A_{ij}, 0, (1 - α_{ji}) A_{ji}}` (`i ≠ j`) and zero-row-sum
   diagonal entries `b_{ii} = -∑_{k ≠ i} b_{ik}`, satisfying symmetry `b_{ij} = b_{ji}`,
   off-diagonal non-positivity `b_{ij} ≤ 0`, zero row and column sums, and entrywise domination
   `|b_{ij}| ≤ max |A_{ij}| |A_{ji}|` whenever `0 ≤ α ≤ 1`.
2. **Symmetric positive-semidefinite bilinear form (`algebraicStabForm`)**:
   `b(v, w) = ∑_{i, j} b_{ij} eval_j(v) eval_i(w)`, edge-difference representations
   `∑_{i ≠ j} b_{ij} (v_j - v_i) w_i` and `(1/2) ∑_{i ≠ j} (-b_{ij}) (v_j - v_i)(w_j - w_i)`,
   symmetry, and positive semi-definiteness `0 ≤ b(v, v)`.
3. **Weighted Young absorption (`weighted_young_absorption_three`,
   `weighted_young_absorption_three_four`)**: coupled Young-inequality absorption for a posteriori
   energy-norm bounds, including the specialization at `C_Y = 4`.

## Main declarations

* `FiniteElement.algebraicStabCoeff`, `FiniteElement.algebraicStabCoeff_def`,
  `FiniteElement.algebraicStabCoeff_symm`, `FiniteElement.algebraicStabCoeff_nonpos_of_ne`,
  `FiniteElement.algebraicStabCoeff_diag`, `FiniteElement.sum_algebraicStabCoeff_right`,
  `FiniteElement.sum_algebraicStabCoeff_left`, `FiniteElement.abs_algebraicStabCoeff_le`.
* `FiniteElement.algebraicStabForm`, `FiniteElement.algebraicStabForm_apply`,
  `FiniteElement.algebraicStabForm_def`, `FiniteElement.algebraicStabForm_eq_sum_diff`,
  `FiniteElement.algebraicStabForm_eq_half_sum_diff`, `FiniteElement.algebraicStabForm_symm`,
  `FiniteElement.algebraicStabForm_self_nonneg`.
* `FiniteElement.weighted_young_absorption_three`,
  `FiniteElement.weighted_young_absorption_three_four`,
  `FiniteElement.weighted_young_absorption_three_sharp`.

## References

* Abhinav Jha, *Residual-Based a Posteriori Error Estimators for Algebraic Stabilizations*,
  arXiv:2404.02804 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace FiniteElement

/-! ### 1. Stabilization Matrix Entries -/

section StabCoeffHelpers

variable {ι : Type*}

private def offDiagStabEntry (A α : Matrix ι ι ℝ) (i j : ι) : ℝ :=
  -max ((1 - α i j) * A i j) (max 0 ((1 - α j i) * A j i))

private lemma offDiagStabEntry_symm (A α : Matrix ι ι ℝ) (i j : ι) :
    offDiagStabEntry A α i j = offDiagStabEntry A α j i := by
  unfold offDiagStabEntry
  congr 1
  exact le_antisymm
    (max_le (le_max_of_le_right (le_max_right _ _))
      (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _)))
    (max_le (le_max_of_le_right (le_max_right _ _))
      (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _)))

private lemma offDiagStabEntry_nonpos (A α : Matrix ι ι ℝ) (i j : ι) :
    offDiagStabEntry A α i j ≤ 0 := by
  unfold offDiagStabEntry
  have h0 : (0 : ℝ) ≤ max ((1 - α i j) * A i j) (max 0 ((1 - α j i) * A j i)) :=
    le_max_of_le_right (le_max_left 0 _)
  linarith

end StabCoeffHelpers

section StabCoeff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric zero-row-sum algebraic stabilization matrix entry `b_{ij}` generated from stiffness
matrix `A` and flux limiters `α`. -/
def algebraicStabCoeff (A α : Matrix ι ι ℝ) (i j : ι) : ℝ :=
  if i = j then
    -∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i), offDiagStabEntry A α i k
  else
    offDiagStabEntry A α i j

/-- Definitional unfolding of `FiniteElement.algebraicStabCoeff`. -/
theorem algebraicStabCoeff_def (A α : Matrix ι ι ℝ) (i j : ι) :
    algebraicStabCoeff A α i j =
      if i = j then
        -∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i),
          (-max ((1 - α i k) * A i k) (max 0 ((1 - α k i) * A k i)))
      else
        -max ((1 - α i j) * A i j) (max 0 ((1 - α j i) * A j i)) := by
  simp only [algebraicStabCoeff, offDiagStabEntry]

/-- Off-diagonal formula for `FiniteElement.algebraicStabCoeff`. -/
theorem algebraicStabCoeff_of_ne (A α : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) :
    algebraicStabCoeff A α i j =
      -max ((1 - α i j) * A i j) (max 0 ((1 - α j i) * A j i)) := by
  simp [algebraicStabCoeff, offDiagStabEntry, hij]

/-- Diagonal formula for `FiniteElement.algebraicStabCoeff`. -/
theorem algebraicStabCoeff_diag (A α : Matrix ι ι ℝ) (i : ι) :
    algebraicStabCoeff A α i i =
      -∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i), algebraicStabCoeff A α i k := by
  simp only [algebraicStabCoeff, ↓reduceIte, neg_inj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hki : k ≠ i := (Finset.mem_filter.mp hk).2
  simp [Ne.symm hki]

/-- Symmetry of the algebraic stabilization coefficients: `b_{ij} = b_{ji}`. -/
theorem algebraicStabCoeff_symm (A α : Matrix ι ι ℝ) (i j : ι) :
    algebraicStabCoeff A α i j = algebraicStabCoeff A α j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [algebraicStabCoeff, hij, hji, ↓reduceIte]
    exact offDiagStabEntry_symm A α i j

/-- Off-diagonal entries of `algebraicStabCoeff` are non-positive. -/
theorem algebraicStabCoeff_nonpos_of_ne (A α : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) :
    algebraicStabCoeff A α i j ≤ 0 := by
  simp only [algebraicStabCoeff, hij, ↓reduceIte]
  exact offDiagStabEntry_nonpos A α i j

/-- Zero row sum property: `∑ j, b_{ij} = 0`. -/
theorem sum_algebraicStabCoeff_right (A α : Matrix ι ι ℝ) (i : ι) :
    ∑ j : ι, algebraicStabCoeff A α i j = 0 := by
  have hsplit : ∑ j : ι, algebraicStabCoeff A α i j =
      algebraicStabCoeff A α i i +
        ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), algebraicStabCoeff A α i j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp [Finset.mem_erase]
  rw [hsplit, algebraicStabCoeff_diag, neg_add_cancel]

/-- Zero column sum property: `∑ i, b_{ij} = 0`. -/
theorem sum_algebraicStabCoeff_left (A α : Matrix ι ι ℝ) (j : ι) :
    ∑ i : ι, algebraicStabCoeff A α i j = 0 := by
  simp_rw [algebraicStabCoeff_symm A α _ j]
  exact sum_algebraicStabCoeff_right A α j

/-- When `0 ≤ α ≤ 1`, off-diagonal entries satisfy `|b_{ij}| ≤ max |A_{ij}| |A_{ji}|`. -/
theorem abs_algebraicStabCoeff_le {A α : Matrix ι ι ℝ}
    (hα0 : ∀ i j, 0 ≤ α i j) (hα1 : ∀ i j, α i j ≤ 1) {i j : ι} (hij : i ≠ j) :
    |algebraicStabCoeff A α i j| ≤ max |A i j| |A j i| := by
  rw [algebraicStabCoeff_of_ne A α hij, abs_neg]
  have h1 : (1 - α i j) * A i j ≤ max |A i j| |A j i| := by
    have hcoeff0 : 0 ≤ 1 - α i j := sub_nonneg.mpr (hα1 i j)
    have hcoeff1 : 1 - α i j ≤ 1 := sub_le_self 1 (hα0 i j)
    calc (1 - α i j) * A i j
        ≤ (1 - α i j) * |A i j| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hcoeff0
      _ ≤ 1 * |A i j| :=
          mul_le_mul_of_nonneg_right hcoeff1 (abs_nonneg _)
      _ = |A i j| := one_mul _
      _ ≤ max |A i j| |A j i| := le_max_left _ _
  have h2 : (1 - α j i) * A j i ≤ max |A i j| |A j i| := by
    have hcoeff0 : 0 ≤ 1 - α j i := sub_nonneg.mpr (hα1 j i)
    have hcoeff1 : 1 - α j i ≤ 1 := sub_le_self 1 (hα0 j i)
    calc (1 - α j i) * A j i
        ≤ (1 - α j i) * |A j i| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hcoeff0
      _ ≤ 1 * |A j i| :=
          mul_le_mul_of_nonneg_right hcoeff1 (abs_nonneg _)
      _ = |A j i| := one_mul _
      _ ≤ max |A i j| |A j i| := le_max_right _ _
  have h0 : (0 : ℝ) ≤ max |A i j| |A j i| :=
    (abs_nonneg (A i j)).trans (le_max_left _ _)
  have hmax_le : max ((1 - α i j) * A i j) (max 0 ((1 - α j i) * A j i)) ≤
      max |A i j| |A j i| :=
    max_le h1 (max_le h0 h2)
  have hmax_nn : 0 ≤ max ((1 - α i j) * A i j) (max 0 ((1 - α j i) * A j i)) :=
    le_max_of_le_right (le_max_left 0 _)
  rwa [abs_of_nonneg hmax_nn]

end StabCoeff

/-! ### 2. Algebraic Stabilization Bilinear Form -/

section StabForm

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]

/-- Discrete algebraic stabilization bilinear form
`b(v, w) = ∑_{i, j} b_{ij} eval_j(v) eval_i(w)`. -/
def algebraicStabForm (A α : Matrix ι ι ℝ) (eval : ι → V →ₗ[ℝ] ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun v :=
    { toFun := fun w ↦ ∑ i : ι, ∑ j : ι, algebraicStabCoeff A α i j * eval j v * eval i w
      map_add' := fun w₁ w₂ ↦ by
        simp only [map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r w ↦ by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring }
  map_add' v₁ v₂ := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r v := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Evaluation formula for `FiniteElement.algebraicStabForm`. -/
@[simp, grind =]
theorem algebraicStabForm_apply (A α : Matrix ι ι ℝ) (eval : ι → V →ₗ[ℝ] ℝ) (v w : V) :
    algebraicStabForm A α eval v w =
      ∑ i : ι, ∑ j : ι, algebraicStabCoeff A α i j * eval j v * eval i w := by
  simp only [algebraicStabForm, LinearMap.coe_mk, AddHom.coe_mk]

/-- Alias of `FiniteElement.algebraicStabForm_apply`. -/
theorem algebraicStabForm_def (A α : Matrix ι ι ℝ) (eval : ι → V →ₗ[ℝ] ℝ) (v w : V) :
    algebraicStabForm A α eval v w =
      ∑ i : ι, ∑ j : ι, algebraicStabCoeff A α i j * eval j v * eval i w :=
  algebraicStabForm_apply A α eval v w

/-- Zero-row-sum difference identity:
`b(v, w) = ∑_{i} ∑_{j ≠ i} b_{ij} (eval_j(v) - eval_i(v)) eval_i(w)`. -/
theorem algebraicStabForm_eq_sum_diff (A α : Matrix ι ι ℝ) (eval : ι → V →ₗ[ℝ] ℝ) (v w : V) :
    algebraicStabForm A α eval v w =
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
        algebraicStabCoeff A α i j * (eval j v - eval i v) * eval i w := by
  rw [algebraicStabForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit : ∑ j : ι, algebraicStabCoeff A α i j * eval j v * eval i w =
      algebraicStabCoeff A α i i * eval i v * eval i w +
        ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
          algebraicStabCoeff A α i j * eval j v * eval i w := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp [Finset.mem_erase]
  rw [hsplit, algebraicStabCoeff_diag, neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul,
    ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Symmetric edge-difference identity:
`b(v, w) = (1/2) ∑_{i} ∑_{j ≠ i} (-b_{ij}) (eval_j(v) - eval_i(v)) (eval_j(w) - eval_i(w))`. -/
theorem algebraicStabForm_eq_half_sum_diff (A α : Matrix ι ι ℝ) (eval : ι → V →ₗ[ℝ] ℝ)
    (v w : V) :
    algebraicStabForm A α eval v w =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
        (-algebraicStabCoeff A α i j) * (eval j v - eval i v) * (eval j w - eval i w) := by
  have h1 := algebraicStabForm_eq_sum_diff A α eval v w
  have hswap :
      (∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
        algebraicStabCoeff A α i j * (eval j v - eval i v) * eval i w) =
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
        algebraicStabCoeff A α i j * (eval i v - eval j v) * eval j w := by
    have hfilter :
        ∀ (f : ι → ι → ℝ),
          (∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i), f i j) =
            ∑ i : ι, ∑ j : ι, if j ≠ i then f i j else 0 := fun f ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_filter _ _
    rw [hfilter, hfilter, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [algebraicStabCoeff_symm]
  have hsum2 :
      2 * algebraicStabForm A α eval v w =
        ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
          (-algebraicStabCoeff A α i j) * (eval j v - eval i v) * (eval j w - eval i w) := by
    calc 2 * algebraicStabForm A α eval v w
        = algebraicStabForm A α eval v w + algebraicStabForm A α eval v w := two_mul _
      _ = (∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
            algebraicStabCoeff A α i j * (eval j v - eval i v) * eval i w) +
          (∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
            algebraicStabCoeff A α i j * (eval i v - eval j v) * eval j w) := by
          rw [h1]
          conv_rhs => rw [← hswap]
      _ = ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
            (algebraicStabCoeff A α i j * (eval j v - eval i v) * eval i w +
              algebraicStabCoeff A α i j * (eval i v - eval j v) * eval j w) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
      _ = ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
            (-algebraicStabCoeff A α i j) * (eval j v - eval i v) * (eval j w - eval i w) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  linarith

/-- Symmetry of the algebraic stabilization bilinear form: `b(v, w) = b(w, v)`. -/
theorem algebraicStabForm_symm (A α : Matrix ι ι ℝ) (eval : ι → V →ₗ[ℝ] ℝ) (v w : V) :
    algebraicStabForm A α eval v w = algebraicStabForm A α eval w v := by
  rw [algebraicStabForm_eq_half_sum_diff, algebraicStabForm_eq_half_sum_diff]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Positive semi-definiteness of the algebraic stabilization bilinear form: `0 ≤ b(v, v)`. -/
theorem algebraicStabForm_self_nonneg (A α : Matrix ι ι ℝ) (eval : ι → V →ₗ[ℝ] ℝ) (v : V) :
    0 ≤ algebraicStabForm A α eval v v := by
  rw [algebraicStabForm_eq_half_sum_diff]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_)
  have hji : j ≠ i := (Finset.mem_filter.mp hj).2
  have hb : 0 ≤ -algebraicStabCoeff A α i j :=
    neg_nonneg.mpr (algebraicStabCoeff_nonpos_of_ne A α (Ne.symm hji))
  have hsq : 0 ≤ (eval j v - eval i v) * (eval j v - eval i v) := mul_self_nonneg _
  nlinarith

end StabForm

/-! ### 3. Coupled Young Absorption -/

section YoungAbsorption

/-- Coupled Young-inequality absorption for three-term energy-norm a posteriori bounds.
From `E^2 ≤ (C_Y^2 / (2(C_Y - 1))) (A_1^2 + A_2^2) + (C_Y / (C_Y - 1)) |B|` and `|B| ≤ A_3 E`
with `1 < C_Y`, splitting `|B| ≤ (δ / 2) A_3^2 + (1 / (2 δ)) E^2` at `δ = 2 C_Y / (C_Y - 1)`
absorbs `(1 / 4) E^2` into the left-hand side. -/
theorem weighted_young_absorption_three {E A₁ A₂ A₃ B C_Y : ℝ} (hCY : 1 < C_Y)
    (hstep : E ^ 2 ≤ C_Y ^ 2 / (2 * (C_Y - 1)) * (A₁ ^ 2 + A₂ ^ 2) +
      C_Y / (C_Y - 1) * |B|)
    (hB : |B| ≤ A₃ * E) :
    E ^ 2 ≤ 2 * C_Y ^ 2 / (3 * (C_Y - 1)) * (A₁ ^ 2 + A₂ ^ 2) +
      4 * C_Y ^ 2 / (3 * (C_Y - 1) ^ 2) * A₃ ^ 2 := by
  have hCY_pos : 0 < C_Y := by linarith
  have hsub_pos : 0 < C_Y - 1 := by linarith
  let δ : ℝ := 2 * C_Y / (C_Y - 1)
  have hδ_pos : 0 < δ := by positivity
  have hyoung : A₃ * E ≤ δ / 2 * A₃ ^ 2 + 1 / (2 * δ) * E ^ 2 := by
    have hsq : 0 ≤ (δ * A₃ - E) ^ 2 := sq_nonneg _
    have hnum : (δ * A₃ - E) ^ 2 = 2 * δ * (δ / 2 * A₃ ^ 2 + 1 / (2 * δ) * E ^ 2 - A₃ * E) := by
      field_simp [hδ_pos.ne']
      ring
    have hprod : 0 ≤ 2 * δ * (δ / 2 * A₃ ^ 2 + 1 / (2 * δ) * E ^ 2 - A₃ * E) := hnum ▸ hsq
    have hdiff : 0 ≤ δ / 2 * A₃ ^ 2 + 1 / (2 * δ) * E ^ 2 - A₃ * E :=
      nonneg_of_mul_nonneg_right hprod (by positivity)
    linarith
  have hB' : |B| ≤ δ / 2 * A₃ ^ 2 + 1 / (2 * δ) * E ^ 2 := hB.trans hyoung
  have hcoeff_pos : 0 < C_Y / (C_Y - 1) := div_pos hCY_pos hsub_pos
  have hcomb : E ^ 2 ≤ C_Y ^ 2 / (2 * (C_Y - 1)) * (A₁ ^ 2 + A₂ ^ 2) +
      C_Y / (C_Y - 1) * (δ / 2 * A₃ ^ 2 + 1 / (2 * δ) * E ^ 2) :=
    hstep.trans (add_le_add_right (mul_le_mul_of_nonneg_left hB' hcoeff_pos.le) _)
  have hcancel : C_Y / (C_Y - 1) * (1 / (2 * δ)) = 1 / 4 := by
    dsimp only [δ]
    field_simp [hCY_pos.ne', hsub_pos.ne']
    ring
  have hdist : C_Y / (C_Y - 1) * (δ / 2 * A₃ ^ 2 + 1 / (2 * δ) * E ^ 2) =
      C_Y / (C_Y - 1) * (δ / 2) * A₃ ^ 2 + (1 / 4 : ℝ) * E ^ 2 := by
    calc C_Y / (C_Y - 1) * (δ / 2 * A₃ ^ 2 + 1 / (2 * δ) * E ^ 2)
        = C_Y / (C_Y - 1) * (δ / 2) * A₃ ^ 2 +
            (C_Y / (C_Y - 1) * (1 / (2 * δ))) * E ^ 2 := by ring
      _ = C_Y / (C_Y - 1) * (δ / 2) * A₃ ^ 2 + (1 / 4 : ℝ) * E ^ 2 := by rw [hcancel]
  have h34 : (3 / 4 : ℝ) * E ^ 2 ≤ C_Y ^ 2 / (2 * (C_Y - 1)) * (A₁ ^ 2 + A₂ ^ 2) +
      C_Y / (C_Y - 1) * (δ / 2) * A₃ ^ 2 := by
    linarith
  have halg1 : (4 / 3 : ℝ) * (C_Y ^ 2 / (2 * (C_Y - 1))) = 2 * C_Y ^ 2 / (3 * (C_Y - 1)) := by
    field_simp [hsub_pos.ne']
    norm_num
  have halg2 : (4 / 3 : ℝ) * (C_Y / (C_Y - 1) * (δ / 2)) =
      4 * C_Y ^ 2 / (3 * (C_Y - 1) ^ 2) := by
    dsimp only [δ]
    field_simp [hsub_pos.ne']
  calc E ^ 2
      = (4 / 3 : ℝ) * ((3 / 4 : ℝ) * E ^ 2) := by ring
    _ ≤ (4 / 3 : ℝ) * (C_Y ^ 2 / (2 * (C_Y - 1)) * (A₁ ^ 2 + A₂ ^ 2) +
          C_Y / (C_Y - 1) * (δ / 2) * A₃ ^ 2) :=
        mul_le_mul_of_nonneg_left h34 (by positivity)
    _ = 2 * C_Y ^ 2 / (3 * (C_Y - 1)) * (A₁ ^ 2 + A₂ ^ 2) +
          4 * C_Y ^ 2 / (3 * (C_Y - 1) ^ 2) * A₃ ^ 2 := by
        rw [mul_add, ← mul_assoc, halg1, ← mul_assoc, halg2]

/-- Specialization of `weighted_young_absorption_three` at parameter `C_Y = 4`:
`E^2 ≤ (32/9)(A_1^2 + A_2^2) + (64/27) A_3^2 ≤ 4 (A_1^2 + A_2^2 + A_3^2)`.
(Note: `C_Y = 4` is not optimal; for example, `C_Y = 3` yields the sharper constant `3`.) -/
theorem weighted_young_absorption_three_four {E A₁ A₂ A₃ B : ℝ}
    (hstep : E ^ 2 ≤ 4 ^ 2 / (2 * (4 - 1)) * (A₁ ^ 2 + A₂ ^ 2) + 4 / (4 - 1) * |B|)
    (hB : |B| ≤ A₃ * E) :
    E ^ 2 ≤ 4 * (A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2) := by
  have habs := weighted_young_absorption_three (by norm_num : (1 : ℝ) < 4) hstep hB
  have h1 : (2 * (4 : ℝ) ^ 2 / (3 * (4 - 1))) * (A₁ ^ 2 + A₂ ^ 2) ≤ 4 * (A₁ ^ 2 + A₂ ^ 2) :=
    mul_le_mul_of_nonneg_right (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h2 : (4 * (4 : ℝ) ^ 2 / (3 * (4 - 1) ^ 2)) * A₃ ^ 2 ≤ 4 * A₃ ^ 2 :=
    mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  linarith

/-- Concrete numerical instance illustrating the hypotheses and conclusion of
`weighted_young_absorption_three_four` at `E = 4`, `A₁ = 3`, `A₂ = 0`, `A₃ = 3 / 2`, and
`B = 6` (where the conclusion `16 ≤ 45` is strict). -/
theorem weighted_young_absorption_three_sharp :
    let E : ℝ := 4
    let A₁ : ℝ := 3
    let A₂ : ℝ := 0
    let A₃ : ℝ := 3 / 2
    let B : ℝ := 6
    E ^ 2 ≤ 4 ^ 2 / (2 * (4 - 1)) * (A₁ ^ 2 + A₂ ^ 2) + 4 / (4 - 1) * |B| ∧
    |B| ≤ A₃ * E ∧
    E ^ 2 ≤ 4 * (A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2) := by
  dsimp only
  norm_num

end YoungAbsorption

end FiniteElement

end
