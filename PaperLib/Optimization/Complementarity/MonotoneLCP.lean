module

public import PaperLib.Optimization.Complementarity.Basic
public import PaperLib.Optimization.Complementarity.Copositive

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Monotone Linear Complementarity Problems, Central Paths, and Principal Pivoting

Theory of non-symmetric monotone (positive semidefinite) Linear Complementarity Problems `LCP(M, q)`
over finite index types `ι`:

1. **Monotone matrices (`IsMonotoneMatrix`)**: `∀ x, 0 ≤ x ⬝ᵥ (M *ᵥ x)`, equivalence with
   `IsMonotoneMapOn`, diagonal nonnegativity, and closure under transposition, addition,
   nonnegative scaling, and principal submatrices.
2. **Search-direction linear system and Hadamard bounds**: nonsingularity of
   `diagonal s + diagonal x * M`, unique solvability via `lcpSearchDirX`/`lcpSearchDirS`, and
   `E := ∑ i, a i ^ 2 / (x i * s i)` bounds on `dx ⬝ᵥ ds` and `dx * ds`.
3. **Weighted central path and solution set**: homotopy existence and uniqueness of
   `x i * (M *ᵥ x + q) i = c i` under strict feasibility, and solution-set compactness.
4. **Strict complementarity, principal pivoting, and resolvents**: nonsingularity of `M_{BB}`,
   `principalPivotTransform` action and monotonicity, and `ℓ₂` resolvent bounds for `‖A‖ * ν_D < 2`.
5. **Concrete `Fin 2` witnesses**: non-symmetric monotone `![![1, 2], ![-2, 0]]`, non-monotone
   `![![0, 1], ![1, 0]]`, and active central-path / principal-pivot witnesses.

## Main declarations

- `IsMonotoneMatrix`, `isMonotoneMatrix_def`, `isMonotoneMatrix_iff`,
  `isMonotoneMatrix_iff_isMonotoneMapOn`, `IsMonotoneMatrix.dotProduct_sub_mulVec_sub_nonneg`,
  `IsMonotoneMatrix.diag_nonneg`, `IsMonotoneMatrix.transpose`, `isMonotoneMatrix_transpose_iff`,
  `IsMonotoneMatrix.add`, `IsMonotoneMatrix.smul`, `IsMonotoneMatrix.submatrix`.
- `isUnit_det_diagonal_add_diagonal_mul_of_isMonotoneMatrix`, `existsUnique_lcpSearchDir`,
  `lcpSearchDirX`, `lcpSearchDirX_def`, `lcpSearchDirX_apply`, `lcpSearchDirS`,
  `lcpSearchDirS_def`, `lcpSearchDirS_apply`, `lcpSearchDir_spec`, `lcpSearchDir_eq_of_spec`,
  `lcpSearchDir_dotProduct_nonneg`, `lcpSearchDir_dotProduct_le`, `lcpSearchDir_abs_mul_le`,
  `lcpSearchDir_sum_abs_mul_le`, `lcpSearchDir_sum_sq_mul_le`, `lcpSearchDir_l2_mul_le`,
  `lcpSearchDir_combined_le`.
- `existsUnique_weightedCentralPath`, `nonempty_and_isCompact_lcpSolutionSet_of_isMonotoneMatrix`.
- `isUnit_det_submatrix_posSupport_of_unique_strictComp`, `principalPivotTransform`,
  `principalPivotTransform_def`, `principalPivotTransform_one`, `principalPivotTransform_mulVec_eq`,
  `isMonotoneMatrix_principalPivotTransform`,
  `l2Norm_le_of_add_diagonal_mulVec_of_isMonotoneMatrix`,
  `l2Norm_le_of_add_diagonal_mulVec_of_isMonotoneMatrix_lt_one`.
- `witnesses_isMonotoneMatrix_fin_two`, `exists_weightedCentralPath_and_principalPivot_fin_two`.

## References

* A. Dutta, A. K. Das, R. Jana, *Bounded Homotopy Path Approach to Find the Solution of Linear
  Complementarity Problems*, arXiv:2108.06497 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace Complementarity

/-! ### Non-symmetric positive semidefinite (monotone) matrices -/

section MonotoneMatrix
variable {ι : Type*} [Fintype ι]

/-- A square real matrix `M : Matrix ι ι ℝ` is **monotone** (positive semidefinite, not
necessarily symmetric) if `0 ≤ x ⬝ᵥ (M *ᵥ x)` for every `x : ι → ℝ`. -/
def IsMonotoneMatrix (M : Matrix ι ι ℝ) : Prop := ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x)

/-- Definitional expansion of `Complementarity.IsMonotoneMatrix`. -/
theorem isMonotoneMatrix_def (M : Matrix ι ι ℝ) :
    IsMonotoneMatrix M ↔ ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x) := Iff.rfl

/-- Logical equivalence unfolding `Complementarity.IsMonotoneMatrix`. -/
@[simp, grind =] theorem isMonotoneMatrix_iff {M : Matrix ι ι ℝ} :
    IsMonotoneMatrix M ↔ ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x) := Iff.rfl

/-- Difference dot-product monotonicity for the affine map `x ↦ M *ᵥ x + q`. -/
theorem IsMonotoneMatrix.dotProduct_sub_mulVec_sub_nonneg {M : Matrix ι ι ℝ}
    (hM : IsMonotoneMatrix M) (q x y : ι → ℝ) :
    0 ≤ (x - y) ⬝ᵥ ((M *ᵥ x + q) - (M *ᵥ y + q)) := by
  rw [show (M *ᵥ x + q) - (M *ᵥ y + q) = M *ᵥ (x - y) by rw [add_sub_add_right_eq_sub, mulVec_sub]]
  exact hM (x - y)

/-- A matrix `M` is monotone if and only if `x ↦ M *ᵥ x + q` is monotone on `Set.univ`. -/
theorem isMonotoneMatrix_iff_isMonotoneMapOn (M : Matrix ι ι ℝ) (q : ι → ℝ) :
    IsMonotoneMatrix M ↔ IsMonotoneMapOn (fun x ↦ M *ᵥ x + q) Set.univ := by
  refine ⟨fun hM x _ y _ ↦ hM.dotProduct_sub_mulVec_sub_nonneg q x y, fun hm x ↦ ?_⟩
  simpa [mulVec_zero] using hm x (Set.mem_univ x) 0 (Set.mem_univ 0)

/-- Every diagonal entry of a monotone matrix is nonnegative. -/
theorem IsMonotoneMatrix.diag_nonneg {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) (i : ι) :
    0 ≤ M i i := by
  classical
  let e : ι → ℝ := fun j ↦ if j = i then 1 else 0
  have he : e ⬝ᵥ (M *ᵥ e) = M i i := by simp [e, dotProduct, mulVec]
  exact he ▸ hM e

/-- The transpose of a monotone matrix is monotone. -/
theorem IsMonotoneMatrix.transpose {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) :
    IsMonotoneMatrix Mᵀ := fun x ↦ by
  rw [dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec]; exact hM x

/-- A matrix is monotone if and only if its transpose is monotone. -/
theorem isMonotoneMatrix_transpose_iff {M : Matrix ι ι ℝ} :
    IsMonotoneMatrix Mᵀ ↔ IsMonotoneMatrix M :=
  ⟨fun h ↦ by simpa using h.transpose, IsMonotoneMatrix.transpose⟩

/-- The sum of two monotone matrices is monotone. -/
theorem IsMonotoneMatrix.add {M N : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M)
    (hN : IsMonotoneMatrix N) : IsMonotoneMatrix (M + N) := fun x ↦ by
  rw [add_mulVec, dotProduct_add]; exact add_nonneg (hM x) (hN x)

/-- Nonnegative scalar multiplication preserves `Complementarity.IsMonotoneMatrix`. -/
theorem IsMonotoneMatrix.smul {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) {c : ℝ} (hc : 0 ≤ c) :
    IsMonotoneMatrix (c • M) := fun x ↦ by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_nonneg hc (hM x)

/-- Any principal submatrix `M.submatrix f f` of a monotone matrix is monotone. -/
theorem IsMonotoneMatrix.submatrix {κ : Type*} [Fintype κ] {M : Matrix ι ι ℝ}
    (hM : IsMonotoneMatrix M) (f : κ → ι) : IsMonotoneMatrix (M.submatrix f f) := fun y ↦ by
  classical
  let x : ι → ℝ := fun i ↦ ∑ k : κ, if f k = i then y k else 0
  have hMv : ∀ i : ι, (M *ᵥ x) i = ∑ l : κ, M i (f l) * y l := fun i ↦ by
    simp only [mulVec, dotProduct, x, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ ↦ by simp [mul_ite]
  have hdot : x ⬝ᵥ (M *ᵥ x) = y ⬝ᵥ ((M.submatrix f f) *ᵥ y) := by
    simp only [dotProduct, x, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hMv (f k)]; simp [mulVec, dotProduct]
  exact hdot ▸ hM x
end MonotoneMatrix

/-! ### Search-direction linear system and Hadamard/dot-product bounds -/

section SearchDirection

private lemma mulVec_eq_zero_of_diagonal_add_diagonal_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) {x s v : ι → ℝ} (hx : ∀ i, 0 < x i)
    (hs : ∀ i, 0 < s i) (hv : (diagonal s + diagonal x * M) *ᵥ v = 0) : v = 0 := by
  have hMv : ∀ i, (M *ᵥ v) i = -(s i / x i) * v i := fun i ↦ by
    have hi : s i * v i + x i * (M *ᵥ v) i = 0 := by
      simpa [add_mulVec, mulVec_diagonal, ← mulVec_mulVec] using congrFun hv i
    have hxi : x i ≠ 0 := (hx i).ne'; field_simp; linarith
  have hnonneg : ∀ i, 0 ≤ (s i / x i) * v i ^ 2 := fun i ↦
    mul_nonneg (div_pos (hs i) (hx i)).le (sq_nonneg (v i))
  have hsum : ∑ i : ι, (s i / x i) * v i ^ 2 = 0 := by
    have hM0 := hM v
    have hneg : v ⬝ᵥ (M *ᵥ v) = -∑ i : ι, (s i / x i) * v i ^ 2 := by
      simp only [dotProduct, hMv, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    exact le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ hnonneg i)
  ext i
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg j).mp hsum i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left (div_pos (hs i) (hx i)).ne')

/-- For a monotone matrix `M` and strictly positive vectors `x, s > 0`, the Newton/search-direction
matrix `diagonal s + diagonal x * M` has unit determinant. -/
theorem isUnit_det_diagonal_add_diagonal_mul_of_isMonotoneMatrix {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) {x s : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) : IsUnit (diagonal s + diagonal x * M).det := by
  refine Ne.isUnit fun hdet ↦ ?_
  obtain ⟨v, hvne, hv0⟩ := (exists_mulVec_eq_zero_iff (M := diagonal s + diagonal x * M)).mpr hdet
  exact hvne (mulVec_eq_zero_of_diagonal_add_diagonal_mul hM hx hs hv0)

/-- The primal search-direction component `(diagonal s + diagonal x * M)⁻¹ *ᵥ a`. -/
noncomputable def lcpSearchDirX {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x s a : ι → ℝ) : ι → ℝ := (diagonal s + diagonal x * M)⁻¹ *ᵥ a

/-- Definitional expansion of `Complementarity.lcpSearchDirX`. -/
theorem lcpSearchDirX_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x s a : ι → ℝ) :
    lcpSearchDirX M x s a = (diagonal s + diagonal x * M)⁻¹ *ᵥ a := rfl

/-- Coordinatewise evaluation of `Complementarity.lcpSearchDirX`. -/
@[simp, grind =] theorem lcpSearchDirX_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x s a : ι → ℝ) (i : ι) :
    lcpSearchDirX M x s a i = ((diagonal s + diagonal x * M)⁻¹ *ᵥ a) i := rfl

/-- The dual search-direction component `M *ᵥ lcpSearchDirX M x s a`. -/
noncomputable def lcpSearchDirS {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x s a : ι → ℝ) : ι → ℝ := M *ᵥ lcpSearchDirX M x s a

/-- Definitional expansion of `Complementarity.lcpSearchDirS`. -/
theorem lcpSearchDirS_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x s a : ι → ℝ) :
    lcpSearchDirS M x s a = M *ᵥ lcpSearchDirX M x s a := rfl

/-- Coordinatewise evaluation of `Complementarity.lcpSearchDirS`. -/
@[simp, grind =] theorem lcpSearchDirS_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x s a : ι → ℝ) (i : ι) :
    lcpSearchDirS M x s a i = (M *ᵥ lcpSearchDirX M x s a) i := rfl

/-- `(lcpSearchDirX M x s a, lcpSearchDirS M x s a)` solves the search-direction linear system
when `M` is monotone and `x, s > 0`. -/
theorem lcpSearchDir_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) {x s : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) (a : ι → ℝ) :
    M *ᵥ lcpSearchDirX M x s a = lcpSearchDirS M x s a ∧
      ∀ i, s i * lcpSearchDirX M x s a i + x i * lcpSearchDirS M x s a i = a i := by
  refine ⟨rfl, fun i ↦ ?_⟩
  have hmul : (diagonal s + diagonal x * M) *ᵥ lcpSearchDirX M x s a = a := by
    rw [lcpSearchDirX_def, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_det_diagonal_add_diagonal_mul_of_isMonotoneMatrix hM hx hs),
      one_mulVec]
  simpa [add_mulVec, mulVec_diagonal, ← mulVec_mulVec] using congrFun hmul i

/-- Any solution `(dx, ds)` to the search-direction linear system agrees with
`(lcpSearchDirX M x s a, lcpSearchDirS M x s a)`. -/
theorem lcpSearchDir_eq_of_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) {x s a dx ds : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (hMx : M *ᵥ dx = ds) (hlin : ∀ i, s i * dx i + x i * ds i = a i) :
    dx = lcpSearchDirX M x s a ∧ ds = lcpSearchDirS M x s a := by
  have hspec := lcpSearchDir_spec hM hx hs a
  have hdiff : (diagonal s + diagonal x * M) *ᵥ (dx - lcpSearchDirX M x s a) = 0 := by
    ext i; simp only [add_mulVec, mulVec_diagonal, ← mulVec_mulVec, mulVec_sub, Pi.sub_apply,
      Pi.add_apply, Pi.zero_apply, hMx, hspec.1]
    linear_combination hlin i - hspec.2 i
  have hdx := sub_eq_zero.mp (mulVec_eq_zero_of_diagonal_add_diagonal_mul hM hx hs hdiff)
  exact ⟨hdx, by rw [← hMx, hdx, lcpSearchDirS_def]⟩

/-- Unique solvability of the search-direction linear system for a monotone matrix `M` and
positive vectors `x, s > 0`. -/
theorem existsUnique_lcpSearchDir {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) {x s : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) (a : ι → ℝ) :
    ∃! p : (ι → ℝ) × (ι → ℝ), M *ᵥ p.1 = p.2 ∧ ∀ i, s i * p.1 i + x i * p.2 i = a i := by
  classical
  refine ⟨(lcpSearchDirX M x s a, lcpSearchDirS M x s a), lcpSearchDir_spec hM hx hs a, ?_⟩
  rintro ⟨dx, ds⟩ ⟨hMx, hlin⟩
  obtain ⟨rfl, rfl⟩ := lcpSearchDir_eq_of_spec hM hx hs hMx hlin; rfl

section HadamardBounds

private lemma pos_part_le_of_searchDir {ι : Type*} {x s a dx ds : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i) (hlin : ∀ i, s i * dx i + x i * ds i = a i) (i : ι) :
    max (dx i * ds i) 0 ≤ a i ^ 2 / (4 * (x i * s i)) := by
  have hxs : 0 < x i * s i := mul_pos (hx i) (hs i)
  refine max_le ?_ (div_nonneg (sq_nonneg _) (by positivity))
  have hid : 4 * (x i * s i) * (dx i * ds i) =
      (s i * dx i + x i * ds i) ^ 2 - (s i * dx i - x i * ds i) ^ 2 := by ring
  rw [hlin i] at hid; rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (s i * dx i - x i * ds i)]

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) : ∑ i ∈ S, f i ^ 2 ≤ (∑ i ∈ S, f i) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    nlinarith [ih hs0, mul_nonneg (hf a (Finset.mem_insert_self a s)) (Finset.sum_nonneg hs0)]

private lemma searchDir_pos_neg_sum_le {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) {x s a dx ds : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (hMx : M *ᵥ dx = ds) (hlin : ∀ i, s i * dx i + x i * ds i = a i) :
    ∑ i : ι, max (-(dx i * ds i)) 0 ≤ ∑ i : ι, max (dx i * ds i) 0 ∧
      ∑ i : ι, max (dx i * ds i) 0 ≤ (∑ i : ι, a i ^ 2 / (x i * s i)) / 4 := by
  have hdot : 0 ≤ ∑ i : ι, dx i * ds i := by simpa [dotProduct, hMx] using hM dx
  have hdiff : ∑ i : ι, max (dx i * ds i) 0 - ∑ i : ι, max (-(dx i * ds i)) 0 =
      ∑ i : ι, dx i * ds i := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total 0 (dx i * ds i) with h | h <;> simp [h, neg_nonpos.mpr, neg_nonneg.mpr]
  refine ⟨by linarith, ?_⟩
  calc ∑ i : ι, max (dx i * ds i) 0
      ≤ ∑ i : ι, a i ^ 2 / (4 * (x i * s i)) :=
        Finset.sum_le_sum fun i _ ↦ pos_part_le_of_searchDir hx hs hlin i
    _ = (∑ i : ι, a i ^ 2 / (x i * s i)) / 4 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Monotonicity yields nonnegativity of the search-direction inner product `dx ⬝ᵥ ds`. -/
theorem lcpSearchDir_dotProduct_nonneg {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) {dx ds : ι → ℝ} (hMx : M *ᵥ dx = ds) :
    0 ≤ dx ⬝ᵥ ds := by rw [← hMx]; exact hM dx

/-- Upper bound `dx ⬝ᵥ ds ≤ E / 4` on the search-direction inner product. -/
theorem lcpSearchDir_dotProduct_le {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) {x s a dx ds : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (hMx : M *ᵥ dx = ds) (hlin : ∀ i, s i * dx i + x i * ds i = a i) :
    dx ⬝ᵥ ds ≤ (∑ i : ι, a i ^ 2 / (x i * s i)) / 4 :=
  (Finset.sum_le_sum fun i _ ↦ le_max_left (dx i * ds i) 0).trans
    (searchDir_pos_neg_sum_le hM hx hs hMx hlin).2

/-- Coordinatewise Hadamard bound `|dx i * ds i| ≤ E / 4`. -/
theorem lcpSearchDir_abs_mul_le {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) {x s a dx ds : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (hMx : M *ᵥ dx = ds) (hlin : ∀ i, s i * dx i + x i * ds i = a i) (i : ι) :
    |dx i * ds i| ≤ (∑ j : ι, a j ^ 2 / (x j * s j)) / 4 := by
  obtain ⟨hnp, hp⟩ := searchDir_pos_neg_sum_le hM hx hs hMx hlin
  rcases le_total 0 (dx i * ds i) with h | h
  · rw [abs_of_nonneg h, ← max_eq_left h]
    exact (Finset.single_le_sum (f := fun j ↦ max (dx j * ds j) 0)
      (fun j _ ↦ le_max_right _ _) (Finset.mem_univ i)).trans hp
  · rw [abs_of_nonpos h, ← max_eq_left (neg_nonneg.mpr h)]
    exact (Finset.single_le_sum (f := fun j ↦ max (-(dx j * ds j)) 0)
      (fun j _ ↦ le_max_right _ _) (Finset.mem_univ i)).trans (hnp.trans hp)

/-- `ℓ₁` Hadamard bound `∑ i, |dx i * ds i| ≤ E / 2`. -/
theorem lcpSearchDir_sum_abs_mul_le {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) {x s a dx ds : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (hMx : M *ᵥ dx = ds) (hlin : ∀ i, s i * dx i + x i * ds i = a i) :
    ∑ i : ι, |dx i * ds i| ≤ (∑ i : ι, a i ^ 2 / (x i * s i)) / 2 := by
  obtain ⟨hnp, hp⟩ := searchDir_pos_neg_sum_le hM hx hs hMx hlin
  have habs : ∀ i : ι, |dx i * ds i| = max (dx i * ds i) 0 + max (-(dx i * ds i)) 0 := fun i ↦ by
    rcases le_total 0 (dx i * ds i) with h | h <;> simp [h, abs_of_nonneg, abs_of_nonpos]
  simp_rw [habs, Finset.sum_add_distrib]; linarith

/-- Squared `ℓ₂` Hadamard bound `∑ i, (dx i * ds i) ^ 2 ≤ E ^ 2 / 8`. -/
theorem lcpSearchDir_sum_sq_mul_le {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) {x s a dx ds : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (hMx : M *ᵥ dx = ds) (hlin : ∀ i, s i * dx i + x i * ds i = a i) :
    ∑ i : ι, (dx i * ds i) ^ 2 ≤ (∑ i : ι, a i ^ 2 / (x i * s i)) ^ 2 / 8 := by
  classical
  obtain ⟨hnp, hp⟩ := searchDir_pos_neg_sum_le hM hx hs hMx hlin
  have hsq : ∀ i : ι, (dx i * ds i) ^ 2 =
      max (dx i * ds i) 0 ^ 2 + max (-(dx i * ds i)) 0 ^ 2 := fun i ↦ by
    rcases le_total 0 (dx i * ds i) with h | h <;> simp [h]
  simp_rw [hsq, Finset.sum_add_distrib]
  have hP2 := sum_sq_le_sq_sum_nonneg Finset.univ (fun i ↦ max (dx i * ds i) 0)
    fun _ _ ↦ le_max_right _ _
  have hN2 := sum_sq_le_sq_sum_nonneg Finset.univ (fun i ↦ max (-(dx i * ds i)) 0)
    fun _ _ ↦ le_max_right _ _
  have hN_nn : 0 ≤ ∑ i : ι, max (-(dx i * ds i)) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hE_nn : 0 ≤ ∑ i : ι, a i ^ 2 / (x i * s i) :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (mul_pos (hx i) (hs i)).le
  nlinarith

/-- Euclidean `ℓ₂` Hadamard bound `√(∑ i, (dx i * ds i) ^ 2) ≤ E / (2 * √2)`. -/
theorem lcpSearchDir_l2_mul_le {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) {x s a dx ds : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (hMx : M *ᵥ dx = ds) (hlin : ∀ i, s i * dx i + x i * ds i = a i) :
    Real.sqrt (∑ i : ι, (dx i * ds i) ^ 2) ≤
      (∑ i : ι, a i ^ 2 / (x i * s i)) / (2 * Real.sqrt 2) := by
  have hE_nn : 0 ≤ ∑ i : ι, a i ^ 2 / (x i * s i) :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (mul_pos (hx i) (hs i)).le
  refine Real.sqrt_le_iff.mpr ⟨div_nonneg hE_nn (by positivity), ?_⟩
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  exact (lcpSearchDir_sum_sq_mul_le hM hx hs hMx hlin).trans_eq (by ring)

/-- Combined inner-product and Hadamard bound
`√((dx ⬝ᵥ ds) ^ 2 + ∑ i, (dx i * ds i) ^ 2) ≤ E / 2`. -/
theorem lcpSearchDir_combined_le {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) {x s a dx ds : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (hMx : M *ᵥ dx = ds) (hlin : ∀ i, s i * dx i + x i * ds i = a i) :
    Real.sqrt ((dx ⬝ᵥ ds) ^ 2 + ∑ i : ι, (dx i * ds i) ^ 2) ≤
      (∑ i : ι, a i ^ 2 / (x i * s i)) / 2 := by
  have hE_nn : 0 ≤ ∑ i : ι, a i ^ 2 / (x i * s i) :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (mul_pos (hx i) (hs i)).le
  refine Real.sqrt_le_iff.mpr ⟨div_nonneg hE_nn (by norm_num), ?_⟩
  nlinarith [lcpSearchDir_dotProduct_nonneg hM hMx, lcpSearchDir_dotProduct_le hM hx hs hMx hlin,
    lcpSearchDir_sum_sq_mul_le hM hx hs hMx hlin]
end HadamardBounds

end SearchDirection

/-! ### Weighted central path and solution-set compactness -/

section WeightedCentralPath

private lemma lcp_pair_dot_le_of_isMonotoneMatrix {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) (q xHat x : ι → ℝ) :
    xHat ⬝ᵥ (M *ᵥ x + q) + x ⬝ᵥ (M *ᵥ xHat + q) ≤
      xHat ⬝ᵥ (M *ᵥ xHat + q) + x ⬝ᵥ (M *ᵥ x + q) := by
  have h := hM.dotProduct_sub_mulVec_sub_nonneg q xHat x
  rw [dotProduct_sub, sub_dotProduct, sub_dotProduct] at h; linarith

private lemma weightedCentralPath_unique {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) {q c x y : ι → ℝ}
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxc : ∀ i, x i * (M *ᵥ x + q) i = c i) (hyc : ∀ i, y i * (M *ᵥ y + q) i = c i) :
    x = y := by
  have hle : (x - y) ⬝ᵥ ((M *ᵥ x + q) - (M *ᵥ y + q)) =
      -∑ i : ι, c i * (x i - y i) ^ 2 / (x i * y i) := by
    simp only [dotProduct, Pi.sub_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsx : (M *ᵥ x + q) i = c i / x i := eq_div_of_mul_eq (hx i).ne' (by rw [mul_comm, hxc i])
    have hsy : (M *ᵥ y + q) i = c i / y i := eq_div_of_mul_eq (hy i).ne' (by rw [mul_comm, hyc i])
    rw [hsx, hsy]; have hxi : x i ≠ 0 := (hx i).ne'; have hyi : y i ≠ 0 := (hy i).ne'
    field_simp; ring
  have hnonneg := hM.dotProduct_sub_mulVec_sub_nonneg q x y
  have hnn : ∀ i, 0 ≤ c i * (x i - y i) ^ 2 / (x i * y i) := fun i ↦
    div_nonneg (mul_nonneg (hc i).le (sq_nonneg _)) (mul_pos (hx i) (hy i)).le
  have hsum0 : ∑ i : ι, c i * (x i - y i) ^ 2 / (x i * y i) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ hnn i)
  ext i
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp hsum0 i (Finset.mem_univ i)
  have hnum := (div_eq_zero_iff.mp hterm).resolve_right (mul_pos (hx i) (hy i)).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hnum).resolve_left (hc i).ne'))

private lemma weightedCentralPath_box_bounds {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) {q xHat cMax x : ι → ℝ}
    (hxHat : ∀ i, 0 < xHat i) (hsHat : ∀ i, 0 < (M *ᵥ xHat + q) i)
    (hx : ∀ i, 0 ≤ x i) (hs : ∀ i, 0 ≤ (M *ᵥ x + q) i)
    (hcMax : x ⬝ᵥ (M *ᵥ x + q) ≤ ∑ j : ι, cMax j) (i : ι) :
    x i ≤ (∑ j : ι, xHat j * (M *ᵥ xHat + q) j + ∑ j : ι, cMax j) / (M *ᵥ xHat + q) i ∧
      (M *ᵥ x + q) i ≤
        (∑ j : ι, xHat j * (M *ᵥ xHat + q) j + ∑ j : ι, cMax j) / xHat i := by
  have hB : xHat ⬝ᵥ (M *ᵥ x + q) + x ⬝ᵥ (M *ᵥ xHat + q) ≤
      ∑ j : ι, xHat j * (M *ᵥ xHat + q) j + ∑ j : ι, cMax j :=
    (lcp_pair_dot_le_of_isMonotoneMatrix hM q xHat x).trans (add_le_add le_rfl hcMax)
  have hxHat_s_nn : 0 ≤ xHat ⬝ᵥ (M *ᵥ x + q) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hxHat j).le (hs j)
  have hx_sHat_nn : 0 ≤ x ⬝ᵥ (M *ᵥ xHat + q) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hx j) (hsHat j).le
  have hs1 : x i * (M *ᵥ xHat + q) i ≤ x ⬝ᵥ (M *ᵥ xHat + q) :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (hx j) (hsHat j).le) (Finset.mem_univ i)
  have hs2 : xHat i * (M *ᵥ x + q) i ≤ xHat ⬝ᵥ (M *ᵥ x + q) :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (hxHat j).le (hs j)) (Finset.mem_univ i)
  exact ⟨(le_div_iff₀ (hsHat i)).mpr (by linarith), (le_div_iff₀ (hxHat i)).mpr (by linarith)⟩

private noncomputable def complementarityMap {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (q x : ι → ℝ) (i : ι) : ℝ := x i * (M *ᵥ x + q) i

private noncomputable def complementarityFDerivCLM {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (x s : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h i ↦ s i * h i + x i * (M *ᵥ h) i
      map_add' := fun _ _ ↦ by ext i; simp only [mulVec_add, Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        ext i; simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

private lemma hasStrictFDerivAt_complementarityMap {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (q x₀ : ι → ℝ) :
    HasStrictFDerivAt (complementarityMap M q)
      (complementarityFDerivCLM M x₀ (M *ᵥ x₀ + q)) x₀ := by
  let rowCLM (i : ι) : (ι → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ (M *ᵥ h) i
      map_add' := fun _ _ ↦ by simp [mulVec_add]
      map_smul' := fun _ _ ↦ by simp [mulVec_smul] }
  have hcoord : ∀ i : ι, HasStrictFDerivAt (fun x : ι → ℝ ↦ x i * (M *ᵥ x + q) i)
      (x₀ i • rowCLM i + (M *ᵥ x₀ + q) i • ContinuousLinearMap.proj (R := ℝ) i) x₀ := fun i ↦ by
    have haff : HasStrictFDerivAt (fun x : ι → ℝ ↦ (M *ᵥ x + q) i) (rowCLM i) x₀ := by
      simpa [rowCLM] using (rowCLM i).hasStrictFDerivAt (x := x₀) |>.add_const (q i)
    exact (ContinuousLinearMap.proj (R := ℝ) i).hasStrictFDerivAt.mul haff
  have hderiv : complementarityFDerivCLM M x₀ (M *ᵥ x₀ + q) =
      ContinuousLinearMap.pi fun i ↦
        x₀ i • rowCLM i + (M *ᵥ x₀ + q) i • ContinuousLinearMap.proj (R := ℝ) i := by
    ext h i; simp [complementarityFDerivCLM, rowCLM, add_comm]
  rw [hderiv]; exact hasStrictFDerivAt_pi.mpr hcoord

private noncomputable def complementarityFDerivCLE {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) {x₀ s₀ : ι → ℝ}
    (hx₀ : ∀ i, 0 < x₀ i) (hs₀ : ∀ i, 0 < s₀ i) : (ι → ℝ) ≃L[ℝ] (ι → ℝ) :=
  let A : Matrix ι ι ℝ := diagonal s₀ + diagonal x₀ * M
  let hunit := isUnit_det_diagonal_add_diagonal_mul_of_isMonotoneMatrix hM hx₀ hs₀
  have hA : ∀ h, (fun i ↦ s₀ i * h i + x₀ i * (M *ᵥ h) i) = A *ᵥ h := fun h ↦ by
    ext i; simp [A, add_mulVec, mulVec_diagonal, ← mulVec_mulVec]
  LinearEquiv.toContinuousLinearEquiv
    { (complementarityFDerivCLM M x₀ s₀ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) with
      invFun := fun y ↦ A⁻¹ *ᵥ y
      left_inv := fun h ↦ by
        change A⁻¹ *ᵥ (fun i ↦ s₀ i * h i + x₀ i * (M *ᵥ h) i) = h
        rw [hA h, mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec]
      right_inv := fun y ↦ by
        change (fun i ↦ s₀ i * (A⁻¹ *ᵥ y) i + x₀ i * (M *ᵥ (A⁻¹ *ᵥ y)) i) = y
        rw [hA (A⁻¹ *ᵥ y), mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec] }

private lemma continuous_mulVec_add {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (q : ι → ℝ) :
    Continuous (fun x : ι → ℝ ↦ M *ᵥ x + q) :=
  continuous_pi fun _ ↦ (continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (continuous_apply j)).add continuous_const

private lemma isOpen_inter_forall_pos {ι α : Type*} [Finite ι] [TopologicalSpace α]
    {U : Set α} (hU : IsOpen U) {g : α → ι → ℝ} (hg : ContinuousOn g U) :
    IsOpen (U ∩ {y | ∀ i, 0 < g y i}) := by
  rw [show U ∩ {y | ∀ i, 0 < g y i} = U ∩ ⋂ i : ι, U ∩ {y | 0 < g y i} by
    ext y; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h, hi⟩ ↦ ⟨h, fun i ↦ ⟨h, hi i⟩⟩, fun ⟨h, hi⟩ ↦ ⟨h, fun i ↦ (hi i).2⟩⟩]
  exact hU.inter (isOpen_iInter_of_finite fun i ↦
    hg.isOpen_inter_preimage hU (isOpen_lt continuous_const (continuous_apply i)))

/-- **Weighted central path existence and uniqueness**: for any monotone matrix `M`, strictly
feasible point `xHat > 0` with `M *ᵥ xHat + q > 0`, and positive target vector `c > 0`, there is a
unique `x > 0` satisfying `M *ᵥ x + q > 0` and `x i * (M *ᵥ x + q) i = c i` for all `i`. -/
theorem existsUnique_weightedCentralPath {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) {q : ι → ℝ}
    (hfeas : ∃ xHat : ι → ℝ, (∀ i, 0 < xHat i) ∧ (∀ i, 0 < (M *ᵥ xHat + q) i))
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    ∃! x : ι → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < (M *ᵥ x + q) i) ∧
      ∀ i, x i * (M *ᵥ x + q) i = c i := by
  classical
  by_cases hemp : IsEmpty ι
  · exact ⟨0, ⟨fun i ↦ (hemp.false i).elim, fun i ↦ (hemp.false i).elim,
      fun i ↦ (hemp.false i).elim⟩, fun _ _ ↦ funext fun i ↦ (hemp.false i).elim⟩
  rw [not_isEmpty_iff] at hemp; obtain ⟨i₀⟩ := hemp; obtain ⟨xHat, hxHat, hsHat⟩ := hfeas
  let sHat := M *ᵥ xHat + q; let cHat := fun i ↦ xHat i * sHat i
  have hcHat : ∀ i, 0 < cHat i := fun i ↦ mul_pos (hxHat i) (hsHat i)
  let cMin := fun i ↦ min (cHat i) (c i); let cMax := fun i ↦ max (cHat i) (c i)
  have hcMin : ∀ i, 0 < cMin i := fun i ↦ lt_min (hcHat i) (hc i)
  let ct : ℝ → ι → ℝ := fun t i ↦ (1 - t) * cHat i + t * c i
  have hct_bounds : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, cMin i ≤ ct t i ∧ ct t i ≤ cMax i := by
    intro t ⟨ht0, ht1⟩ i; have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    exact ⟨by nlinarith [min_le_left (cHat i) (c i), min_le_right (cHat i) (c i)],
      by nlinarith [le_max_left (cHat i) (c i), le_max_right (cHat i) (c i)]⟩
  let B : ℝ := ∑ j : ι, cHat j + ∑ j : ι, cMax j
  have hB_pos : 0 < B := by
    have := Finset.sum_pos (fun j _ ↦ hcHat j) ⟨i₀, Finset.mem_univ i₀⟩
    have : 0 ≤ ∑ j : ι, cMax j := Finset.sum_nonneg fun j _ ↦ (lt_max_of_lt_left (hcHat j)).le
    linarith
  let K : Set (ι → ℝ) := Set.univ.pi fun i ↦ Set.Icc (cMin i * xHat i / B) (B / sHat i)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let I01 := Set.Icc (0 : ℝ) 1
  let T : Set I01 := {t | ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < (M *ᵥ x + q) i) ∧
    ∀ i, x i * (M *ᵥ x + q) i = ct t.val i}
  have hcont_ct : Continuous (fun t : I01 ↦ ct t.val) := continuous_pi fun _ ↦
    ((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
      (continuous_subtypeVal.mul continuous_const)
  have hT_closed : IsClosed T := by
    let P : Set (I01 × (ι → ℝ)) :=
      {p | p.2 ∈ K} ∩ ⋂ i : ι, {p | p.2 i * (M *ᵥ p.2 + q) i = ct p.1.val i}
    have hP_closed : IsClosed P := (hK_compact.isClosed.preimage continuous_snd).inter
      (isClosed_iInter fun i ↦ isClosed_eq (((continuous_apply i).comp continuous_snd).mul
        ((continuous_apply i).comp ((continuous_mulVec_add M q).comp continuous_snd)))
        ((continuous_apply i).comp (hcont_ct.comp continuous_fst)))
    have hP_compact : IsCompact P := (isCompact_univ.prod hK_compact).of_isClosed_subset
      hP_closed fun _ hp ↦ ⟨Set.mem_univ _, hp.1⟩
    have hT_eq : T = Prod.fst '' P := by
      ext t; constructor
      · rintro ⟨x, hx, hs, hxc⟩; refine ⟨(t, x), ⟨fun i _ ↦ ?_, Set.mem_iInter.mpr hxc⟩, rfl⟩
        have hb := weightedCentralPath_box_bounds hM hxHat hsHat (fun j ↦ (hx j).le)
          (fun j ↦ (hs j).le)
          (Finset.sum_le_sum fun j _ ↦ (hxc j).symm ▸ (hct_bounds t.val t.property j).2) i
        have hle2 : cMin i ≤ x i * (B / xHat i) :=
          ((hxc i).symm ▸ (hct_bounds t.val t.property i).1).trans
              (mul_le_mul_of_nonneg_left hb.2 (hx i).le)
        refine ⟨(div_le_iff₀ hB_pos).mpr ?_, hb.1⟩
        exact (mul_le_mul_of_nonneg_right hle2 (hxHat i).le).trans_eq
          (by field_simp [(hxHat i).ne'])
      · rintro ⟨⟨t', x⟩, ⟨hxK, hxc⟩, rfl⟩
        have hxc' : ∀ i, x i * (M *ᵥ x + q) i = ct t'.val i := Set.mem_iInter.mp hxc
        have hxpos : ∀ i, 0 < x i := fun i ↦
          lt_of_lt_of_le (div_pos (mul_pos (hcMin i) (hxHat i)) hB_pos) (hxK i (Set.mem_univ i)).1
        exact ⟨x, hxpos, fun i ↦ pos_of_mul_pos_right ((hxc' i).symm ▸
          lt_of_lt_of_le (hcMin i) (hct_bounds t'.val t'.property i).1) (hxpos i).le, hxc'⟩
    rw [hT_eq]; exact (hP_compact.image continuous_fst).isClosed
  have hT_open : IsOpen T := by
    rw [isOpen_iff_mem_nhds]; intro t₀ ⟨x₀, hx₀, hs₀, hxc₀⟩
    let e := complementarityFDerivCLE hM hx₀ hs₀
    have hf' : HasStrictFDerivAt (complementarityMap M q) (e : (ι → ℝ) →L[ℝ] (ι → ℝ)) x₀ :=
      hasStrictFDerivAt_complementarityMap M q x₀
    let Φ := hf'.toOpenPartialHomeomorph (complementarityMap M q)
    have hU := (isOpen_inter_forall_pos Φ.open_target Φ.continuousOn_symm).inter
      (isOpen_inter_forall_pos Φ.open_target
        ((continuous_mulVec_add M q).comp_continuousOn Φ.continuousOn_symm))
    have hfx₀ : Φ x₀ = ct t₀.val := funext hxc₀
    have hm : ct t₀.val ∈ Φ.target := hfx₀ ▸ Φ.map_source hf'.mem_toOpenPartialHomeomorph_source
    have hsx : Φ.symm (ct t₀.val) = x₀ := hfx₀ ▸ Φ.left_inv hf'.mem_toOpenPartialHomeomorph_source
    refine Filter.mem_of_superset ((hU.preimage hcont_ct).mem_nhds ⟨⟨hm, fun i ↦ by
      simpa [hsx] using hx₀ i⟩, ⟨hm, fun i ↦ by simpa [hsx] using hs₀ i⟩⟩) fun t ht ↦ ?_
    exact ⟨Φ.symm (ct t.val), ht.1.2, ht.2.2, fun i ↦ by
      simpa [Φ, complementarityMap] using congrFun (Φ.right_inv ht.1.1) i⟩
  obtain ⟨xStar, hxStar, hsStar, hxcStar⟩ : (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : I01) ∈ T :=
    (@isPreconnected_univ I01 _ (Subtype.preconnectedSpace isPreconnected_Icc)).subset_isClopen
      ⟨hT_closed, hT_open⟩ ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, Set.mem_univ _,
        ⟨xHat, hxHat, hsHat, fun i ↦ by simp [ct, cHat, sHat]⟩⟩ (Set.mem_univ _)
  exact ⟨xStar, ⟨hxStar, hsStar, fun i ↦ by simpa [ct] using hxcStar i⟩, fun y ⟨hy, _, hyc⟩ ↦
    weightedCentralPath_unique hM hc hy hxStar hyc fun i ↦ by simpa [ct] using hxcStar i⟩

/-- For a monotone matrix `M`, if `LCP(M, q)` is strictly feasible, then its solution set
`{x | IsLCPSolution M q x}` is nonempty and compact. -/
theorem nonempty_and_isCompact_lcpSolutionSet_of_isMonotoneMatrix {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) {q : ι → ℝ}
    (hfeas : ∃ xHat : ι → ℝ, (∀ i, 0 < xHat i) ∧ (∀ i, 0 < (M *ᵥ xHat + q) i)) :
    {x : ι → ℝ | IsLCPSolution M q x}.Nonempty ∧ IsCompact {x : ι → ℝ | IsLCPSolution M q x} := by
  classical
  obtain ⟨xHat, hxHat, hsHat⟩ := hfeas; let sHat := M *ᵥ xHat + q
  let K : Set (ι → ℝ) := Set.univ.pi fun i ↦
    Set.Icc 0 ((∑ j : ι, xHat j * sHat j + ∑ _j : ι, (1 : ℝ)) / sHat i)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcompact : IsCompact {x : ι → ℝ | IsLCPSolution M q x} :=
    hK_compact.of_isClosed_subset (isClosed_ncpSolutionSet (continuous_mulVec_add M q).continuousOn)
      fun x (hx : IsLCPSolution M q x) i _ ↦ by
        have hle : x ⬝ᵥ (M *ᵥ x + q) ≤ ∑ _j : ι, (1 : ℝ) := by
          rw [(isLCPSolution_iff_dotProduct_eq_zero.mp hx).2.2, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, mul_one]; exact Nat.cast_nonneg _
        exact ⟨hx.nonneg i, (weightedCentralPath_box_bounds hM hxHat hsHat hx.nonneg
          hx.map_nonneg hle i).1⟩
  have hx_seq : ∀ k : ℕ, ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < (M *ᵥ x + q) i) ∧
      ∀ i, x i * (M *ᵥ x + q) i = 1 / ((k : ℝ) + 1) := fun k ↦
    (existsUnique_weightedCentralPath hM ⟨xHat, hxHat, hsHat⟩
      (fun _ ↦ one_div_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1))).exists
  choose x hx_pos hs_pos hx_eq using hx_seq
  have hx_mem_K : ∀ k : ℕ, x k ∈ K := fun k i _ ↦ by
    have hxc : x k ⬝ᵥ (M *ᵥ x k + q) ≤ ∑ _j : ι, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
      rw [hx_eq k j]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    exact ⟨(hx_pos k i).le, (weightedCentralPath_box_bounds hM hxHat hsHat
      (fun j ↦ (hx_pos k j).le) (fun j ↦ (hs_pos k j).le) hxc i).1⟩
  obtain ⟨xStar, -, φ, hφ_mono, hx_lim⟩ := hK_compact.tendsto_subseq hx_mem_K
  have hcoord : ∀ i, Tendsto (fun m ↦ x (φ m) i) atTop (𝓝 (xStar i)) := fun i ↦
    (continuous_apply i).tendsto xStar |>.comp hx_lim
  have hs_lim : ∀ i, Tendsto (fun m ↦ (M *ᵥ x (φ m) + q) i) atTop (𝓝 ((M *ᵥ xStar + q) i)) :=
    fun i ↦ ((continuous_apply i).comp (continuous_mulVec_add M q)).tendsto xStar |>.comp hx_lim
  have hinv_lim : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
  exact ⟨⟨xStar, isLCPSolution_iff.mpr ⟨fun i ↦ ge_of_tendsto' (hcoord i) fun m ↦ (hx_pos _ i).le,
    fun i ↦ ge_of_tendsto' (hs_lim i) fun m ↦ (hs_pos _ i).le,
    fun i ↦ tendsto_nhds_unique (((hcoord i).mul (hs_lim i)).congr'
      (Eventually.of_forall fun m ↦ hx_eq _ i)) hinv_lim⟩⟩, hcompact⟩
end WeightedCentralPath

/-! ### Strict complementarity, principal pivot transform, and resolvent bounds -/

section PivotAndResolvent

/-- At a unique strictly complementary solution `xStar` of `LCP(M, q)`, the active principal
submatrix `M_{B, B}` on `B := posSupport xStar = {i | 0 < xStar i}` is invertible.
(This holds for any square real matrix `M`, without requiring monotonicity.) -/
theorem isUnit_det_submatrix_posSupport_of_unique_strictComp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {q xStar : ι → ℝ}
    (hx : IsLCPSolution M q xStar) (huniq : ∀ y, IsLCPSolution M q y → y = xStar)
    (hstrict : ∀ i, 0 < xStar i ∨ 0 < (M *ᵥ xStar + q) i)
    [DecidablePred (· ∈ posSupport xStar)] :
    IsUnit ((M.submatrix (Subtype.val : posSupport xStar → ι) Subtype.val).det) := by
  refine Ne.isUnit fun hdet ↦ ?_
  let B : Set ι := posSupport xStar
  let M_BB : Matrix B B ℝ := M.submatrix (Subtype.val : B → ι) (Subtype.val : B → ι)
  by_cases hBne : IsEmpty B
  · exact absurd (by rw [Matrix.det_isEmpty] at hdet; exact hdet) one_ne_zero
  rw [not_isEmpty_iff] at hBne; obtain ⟨k₀⟩ := hBne
  obtain ⟨vB, hvBne, hvB0⟩ := (exists_mulVec_eq_zero_iff (M := M_BB)).mpr hdet
  let v : ι → ℝ := fun i ↦ if hi : i ∈ B then vB ⟨i, hi⟩ else 0
  have hvne : v ≠ 0 := by
    have ⟨k, hk⟩ : ∃ k : B, vB k ≠ 0 := by by_contra h; push Not at h; exact hvBne (funext h)
    intro hv0; have hvk :=
        congrFun hv0 k.val; simp only [v, k.property, ↓reduceDIte] at hvk; exact hk hvk
  have hMv_B : ∀ i (hi : i ∈ B), (M *ᵥ v) i = 0 := fun i hi ↦ by
    let e : {j // j ∈ B} ⊕ {j // j ∉ B} ≃ ι := Equiv.sumCompl (· ∈ B)
    have hsum : (M *ᵥ v) i = (M_BB *ᵥ vB) ⟨i, hi⟩ := by
      simp only [mulVec, dotProduct, M_BB, submatrix_apply]
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; simp [e, v, fun k : {j // j ∉ B} ↦ k.property]
    rw [hsum, congrFun hvB0 ⟨i, hi⟩, Pi.zero_apply]
  have hsStar_B : ∀ i ∈ B, (M *ᵥ xStar + q) i = 0 := fun i hi ↦
    (mul_eq_zero.mp (hx.mul_eq_zero i)).resolve_left (ne_of_gt hi)
  have hxStar_N : ∀ i, i ∉ B → xStar i = 0 := fun i hi ↦ le_antisymm (not_lt.mp hi) (hx.nonneg i)
  have hsStar_N : ∀ i, i ∉ B → 0 < (M *ᵥ xStar + q) i := fun i hi ↦ (hstrict i).resolve_left hi
  let bound : ι → ℝ := fun i ↦
    if _ : i ∈ B then (if v i < 0 then xStar i / (-v i) else 1)
    else (if (M *ᵥ v) i < 0 then (M *ᵥ xStar + q) i / (-(M *ᵥ v) i) else 1)
  have hbound_pos : ∀ i, 0 < bound i := fun i ↦ by
    dsimp only [bound]; split_ifs with hi hv hm <;> [exact div_pos hi (neg_pos.mpr hv);
      exact one_pos; exact div_pos (hsStar_N i hi) (neg_pos.mpr hm); exact one_pos]
  let eps : ℝ := Finset.univ.inf' ⟨k₀.val, Finset.mem_univ _⟩ bound
  have heps_pos : 0 < eps := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hbound_pos i
  have heps_le : ∀ i, eps ≤ bound i := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  let y : ι → ℝ := xStar + eps • v
  have hMy_eq : ∀ i, (M *ᵥ y + q) i = (M *ᵥ xStar + q) i + eps * (M *ᵥ v) i := fun i ↦ by
    simp only [y, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hy_sol : IsLCPSolution M q y := isLCPSolution_iff.mpr ⟨fun i ↦ by
    by_cases hi : i ∈ B
    · have hbi := heps_le i; simp only [bound, hi, ↓reduceDIte] at hbi
      by_cases hv : v i < 0
      · simp only [hv, ↓reduceIte, le_div_iff₀ (neg_pos.mpr hv)] at hbi
        simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
      · have hxi : 0 < xStar i := hi; have hv0 := not_lt.mp hv
        simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith
    · simp [y, v, hi, hxStar_N i hi], fun i ↦ by
    rw [hMy_eq i]; by_cases hi : i ∈ B
    · rw [hsStar_B i hi, hMv_B i hi, mul_zero, add_zero]
    · have hbi := heps_le i; simp only [bound, hi, ↓reduceDIte] at hbi
      by_cases hm : (M *ᵥ v) i < 0
      · simp only [hm, ↓reduceIte, le_div_iff₀ (neg_pos.mpr hm)] at hbi; linarith
      · nlinarith [(hsStar_N i hi).le, not_lt.mp hm], fun i ↦ by
    by_cases hi : i ∈ B
    · rw [hMy_eq i, hsStar_B i hi, hMv_B i hi, mul_zero, add_zero, mul_zero]
    · simp [y, v, hi, hxStar_N i hi]⟩
  exact hvne ((smul_eq_zero.mp (by simpa [y] using sub_eq_zero.mpr (huniq y hy_sol))).resolve_left
    heps_pos.ne')

private abbrev blkBB {ι : Type*} (M : Matrix ι ι ℝ) (B : Set ι) :=
  M.submatrix (Subtype.val : {i // i ∈ B} → ι) (Subtype.val : {i // i ∈ B} → ι)

private abbrev blkBN {ι : Type*} (M : Matrix ι ι ℝ) (B : Set ι) :=
  M.submatrix (Subtype.val : {i // i ∈ B} → ι) (Subtype.val : {i // i ∉ B} → ι)

private abbrev blkNB {ι : Type*} (M : Matrix ι ι ℝ) (B : Set ι) :=
  M.submatrix (Subtype.val : {i // i ∉ B} → ι) (Subtype.val : {i // i ∈ B} → ι)

private abbrev blkNN {ι : Type*} (M : Matrix ι ι ℝ) (B : Set ι) :=
  M.submatrix (Subtype.val : {i // i ∉ B} → ι) (Subtype.val : {i // i ∉ B} → ι)

/-- The **principal pivot transform** of `M : Matrix ι ι ℝ` with respect to an index subset
`B : Set ι`, defined by partitioning `ι ≃ {i // i ∈ B} ⊕ {i // i ∉ B}` and pivoting on `M_{B, B}`:
`[[M_BB⁻¹, -M_BB⁻¹ * M_BN], [M_NB * M_BB⁻¹, M_NN - M_NB * M_BB⁻¹ * M_BN]]`. -/
noncomputable def principalPivotTransform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (B : Set ι) [DecidablePred (· ∈ B)] : Matrix ι ι ℝ :=
  let e := Equiv.sumCompl (· ∈ B)
  let M_BB := M.submatrix (Subtype.val : {i // i ∈ B} → ι) (Subtype.val : {i // i ∈ B} → ι)
  let M_BN := M.submatrix (Subtype.val : {i // i ∈ B} → ι) (Subtype.val : {i // i ∉ B} → ι)
  let M_NB := M.submatrix (Subtype.val : {i // i ∉ B} → ι) (Subtype.val : {i // i ∈ B} → ι)
  let M_NN := M.submatrix (Subtype.val : {i // i ∉ B} → ι) (Subtype.val : {i // i ∉ B} → ι)
  (fromBlocks M_BB⁻¹ (-M_BB⁻¹ * M_BN) (M_NB * M_BB⁻¹)
    (M_NN - M_NB * M_BB⁻¹ * M_BN)).submatrix e.symm e.symm

/-- Definitional expansion of `Complementarity.principalPivotTransform`. -/
theorem principalPivotTransform_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (B : Set ι) [DecidablePred (· ∈ B)] :
    principalPivotTransform M B =
      (fromBlocks (M.submatrix (Subtype.val : {i // i ∈ B} → ι) Subtype.val)⁻¹
        (-(M.submatrix (Subtype.val : {i // i ∈ B} → ι) Subtype.val)⁻¹ *
          M.submatrix (Subtype.val : {i // i ∈ B} → ι) (Subtype.val : {i // i ∉ B} → ι))
        (M.submatrix (Subtype.val : {i // i ∉ B} → ι) (Subtype.val : {i // i ∈ B} → ι) *
          (M.submatrix (Subtype.val : {i // i ∈ B} → ι) Subtype.val)⁻¹)
        (M.submatrix (Subtype.val : {i // i ∉ B} → ι) (Subtype.val : {i // i ∉ B} → ι) -
          M.submatrix (Subtype.val : {i // i ∉ B} → ι) (Subtype.val : {i // i ∈ B} → ι) *
            (M.submatrix (Subtype.val : {i // i ∈ B} → ι) Subtype.val)⁻¹ *
            M.submatrix (Subtype.val : {i // i ∈ B} → ι)
              (Subtype.val : {i // i ∉ B} → ι))).submatrix
        (Equiv.sumCompl (· ∈ B)).symm (Equiv.sumCompl (· ∈ B)).symm := rfl

private lemma fromBlocks_mulVec_sumElim {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (x : m → ℝ) (y : n → ℝ) :
    fromBlocks A B C D *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) := by
  ext (i | j) <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]

private lemma submatrix_sumCompl_mulVec {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (B : Set ι) [DecidablePred (· ∈ B)] (x : ι → ℝ) :
    fromBlocks (blkBB M B) (blkBN M B) (blkNB M B) (blkNN M B) *ᵥ
        Sum.elim (x ∘ Subtype.val) (x ∘ Subtype.val) =
      Sum.elim ((M *ᵥ x) ∘ Subtype.val) ((M *ᵥ x) ∘ Subtype.val) := by
  let e := Equiv.sumCompl (· ∈ B)
  ext (i | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, mulVec, dotProduct]
  · have h : (∑ k, fromBlocks (blkBB M B) (blkBN M B) (blkNB M B) (blkNN M B) (Sum.inl i) k *
        Sum.elim (x ∘ Subtype.val) (x ∘ Subtype.val) k) = ∑ k, M i.val (e k) * x (e k) :=
      Finset.sum_congr rfl fun k _ ↦ by rcases k with k | k <;> simp [e]
    exact h.trans (Equiv.sum_comp e (fun z ↦ M i.val z * x z))
  · have h : (∑ k, fromBlocks (blkBB M B) (blkBN M B) (blkNB M B) (blkNN M B) (Sum.inr j) k *
        Sum.elim (x ∘ Subtype.val) (x ∘ Subtype.val) k) = ∑ k, M j.val (e k) * x (e k) :=
      Finset.sum_congr rfl fun k _ ↦ by rcases k with k | k <;> simp [e]
    exact h.trans (Equiv.sum_comp e (fun z ↦ M j.val z * x z))

private lemma principalPivotTransform_mulVec_sumCompl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (B : Set ι) [DecidablePred (· ∈ B)] (u : ι → ℝ) :
    ((principalPivotTransform M B *ᵥ u) ∘ Equiv.sumCompl (· ∈ B)) =
      fromBlocks (blkBB M B)⁻¹ (-(blkBB M B)⁻¹ * blkBN M B) (blkNB M B * (blkBB M B)⁻¹)
        (blkNN M B - blkNB M B * (blkBB M B)⁻¹ * blkBN M B) *ᵥ
        (u ∘ Equiv.sumCompl (· ∈ B)) := by
  let e := Equiv.sumCompl (· ∈ B)
  ext v; simp only [principalPivotTransform, Function.comp_apply, mulVec, dotProduct]
  rw [← Equiv.sum_comp e]; simp [e]

private lemma schur_complement_mulVec_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (u : m → ℝ) (v : n → ℝ) :
    (C * A⁻¹) *ᵥ u + (D - C * A⁻¹ * B) *ᵥ v =
      C *ᵥ (A⁻¹ *ᵥ u + (-A⁻¹ * B) *ᵥ v) + D *ᵥ v := by
  simp only [sub_mulVec, mulVec_add, Matrix.neg_mul, neg_mulVec, mulVec_neg, ← mulVec_mulVec,
    Matrix.mul_assoc]; abel_nf

/-- The principal pivot transform of the identity matrix is the identity matrix. -/
@[simp] theorem principalPivotTransform_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Set ι) [DecidablePred (· ∈ B)] :
    principalPivotTransform (1 : Matrix ι ι ℝ) B = 1 := by
  have hBB : blkBB (1 : Matrix ι ι ℝ) B = 1 := by ext ⟨a, _⟩ ⟨b, _⟩; simp [Matrix.one_apply]
  have hNN : blkNN (1 : Matrix ι ι ℝ) B = 1 := by ext ⟨a, _⟩ ⟨b, _⟩; simp [Matrix.one_apply]
  have hBN : blkBN (1 : Matrix ι ι ℝ) B = 0 := by
    ext ⟨a, ha⟩ ⟨b, hb⟩; simp [show a ≠ b from fun h ↦ hb (h ▸ ha)]
  have hNB : blkNB (1 : Matrix ι ι ℝ) B = 0 := by
    ext ⟨a, ha⟩ ⟨b, hb⟩; simp [show a ≠ b from fun h ↦ ha (h ▸ hb)]
  have hfb : fromBlocks (blkBB (1 : Matrix ι ι ℝ) B)⁻¹
      (-(blkBB (1 : Matrix ι ι ℝ) B)⁻¹ * blkBN (1 : Matrix ι ι ℝ) B)
      (blkNB (1 : Matrix ι ι ℝ) B * (blkBB (1 : Matrix ι ι ℝ) B)⁻¹)
      (blkNN (1 : Matrix ι ι ℝ) B - blkNB (1 : Matrix ι ι ℝ) B *
        (blkBB (1 : Matrix ι ι ℝ) B)⁻¹ * blkBN (1 : Matrix ι ι ℝ) B) = 1 := by
    rw [hBB, hBN, hNB, hNN, Matrix.inv_def, det_one, Ring.inverse_one, one_smul, adjugate_one]
    simp [fromBlocks_one]
  change (fromBlocks _ _ _ _).submatrix _ _ = 1; rw [hfb]; ext i j; simp [Matrix.one_apply]

/-- If `M *ᵥ x = s` and `M_{B, B}` is invertible, then the principal pivot transform exchanges
`x` and `s` on `B`. -/
theorem principalPivotTransform_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {B : Set ι} [DecidablePred (· ∈ B)]
    (hunit : IsUnit (M.submatrix (Subtype.val : {i // i ∈ B} → ι) Subtype.val).det)
    {x s : ι → ℝ} (hMx : M *ᵥ x = s) :
    principalPivotTransform M B *ᵥ (fun i ↦ if i ∈ B then s i else x i) =
      fun i ↦ if i ∈ B then x i else s i := by
  let e := Equiv.sumCompl (· ∈ B); have hblocks := submatrix_sumCompl_mulVec M B x
  rw [hMx, fromBlocks_mulVec_sumElim] at hblocks
  have hB_eq : blkBB M B *ᵥ (x ∘ Subtype.val) + blkBN M B *ᵥ (x ∘ Subtype.val) = s ∘ Subtype.val :=
    congrArg (· ∘ Sum.inl) hblocks
  have hN_eq : blkNB M B *ᵥ (x ∘ Subtype.val) + blkNN M B *ᵥ (x ∘ Subtype.val) = s ∘ Subtype.val :=
    congrArg (· ∘ Sum.inr) hblocks
  let lhsVec : ι → ℝ := fun i ↦ if i ∈ B then s i else x i
  have hlhs : lhsVec ∘ e = Sum.elim (s ∘ Subtype.val) (x ∘ Subtype.val) := by
    ext u; rcases u with i | j <;> [simp [lhsVec, e, i.property]; simp [lhsVec, e, j.property]]
  have hP := principalPivotTransform_mulVec_sumCompl M B lhsVec
  rw [hlhs, fromBlocks_mulVec_sumElim] at hP
  have hxB : (blkBB M B)⁻¹ *ᵥ (s ∘ Subtype.val) +
      (-(blkBB M B)⁻¹ * blkBN M B) *ᵥ (x ∘ Subtype.val) = x ∘ Subtype.val := by
    rw [← hB_eq, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec,
      Matrix.neg_mul, neg_mulVec, mulVec_mulVec, add_neg_cancel_right]
  have hsN : (blkNB M B * (blkBB M B)⁻¹) *ᵥ (s ∘ Subtype.val) +
      (blkNN M B - blkNB M B * (blkBB M B)⁻¹ * blkBN M B) *ᵥ (x ∘ Subtype.val) =
      s ∘ Subtype.val := by
    rw [schur_complement_mulVec_eq (blkBB M B) (blkBN M B) (blkNB M B) (blkNN M B), hxB, hN_eq]
  rw [hxB, hsN] at hP; ext i
  have hi := congrFun hP (e.symm i); rw [Function.comp_apply, Equiv.apply_symm_apply] at hi; rw [hi]
  by_cases hmem : i ∈ B
  · simp [e.injective (by simp [e, hmem] : e (e.symm i) = e (Sum.inl ⟨i, hmem⟩)), hmem]
  · simp [e.injective (by simp [e, hmem] : e (e.symm i) = e (Sum.inr ⟨i, hmem⟩)), hmem]

/-- The principal pivot transform of a monotone matrix (with invertible pivot `M_{B, B}`) is
monotone. -/
theorem isMonotoneMatrix_principalPivotTransform {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsMonotoneMatrix M) {B : Set ι} [DecidablePred (· ∈ B)]
    (hunit : IsUnit (M.submatrix (Subtype.val : {i // i ∈ B} → ι) Subtype.val).det) :
    IsMonotoneMatrix (principalPivotTransform M B) := by
  intro z; let e := Equiv.sumCompl (· ∈ B); let w : ι → ℝ := principalPivotTransform M B *ᵥ z
  let x : ι → ℝ := fun i ↦ if i ∈ B then w i else z i
  let s : ι → ℝ := fun i ↦ if i ∈ B then z i else w i
  have hw := principalPivotTransform_mulVec_sumCompl M B z
  rw [show z ∘ e = Sum.elim (z ∘ Subtype.val) (z ∘ Subtype.val) by ext (i | j) <;> rfl,
    fromBlocks_mulVec_sumElim] at hw
  have hwB : w ∘ Subtype.val =
      (blkBB M B)⁻¹ *ᵥ (z ∘ Subtype.val) + (-(blkBB M B)⁻¹ * blkBN M B) *ᵥ (z ∘ Subtype.val) :=
    congrArg (· ∘ Sum.inl) hw
  have hwN : w ∘ Subtype.val = (blkNB M B * (blkBB M B)⁻¹) *ᵥ (z ∘ Subtype.val) +
      (blkNN M B - blkNB M B * (blkBB M B)⁻¹ * blkBN M B) *ᵥ (z ∘ Subtype.val) :=
    congrArg (· ∘ Sum.inr) hw
  have hB_eq : blkBB M B *ᵥ (w ∘ Subtype.val) + blkBN M B *ᵥ (z ∘ Subtype.val) =
      z ∘ Subtype.val := by
    have hmul := congrArg (blkBB M B *ᵥ ·) hwB
    rw [mulVec_add, Matrix.neg_mul, neg_mulVec, mulVec_neg, mulVec_mulVec, mulVec_mulVec,
      ← Matrix.mul_assoc, mul_nonsing_inv _ hunit, one_mulVec, Matrix.one_mul] at hmul
    rw [hmul, neg_add_cancel_right]
  have hN_eq : blkNB M B *ᵥ (w ∘ Subtype.val) + blkNN M B *ᵥ (z ∘ Subtype.val) = w ∘ Subtype.val :=
    by rw [hwB, ← schur_complement_mulVec_eq (blkBB M B) (blkBN M B) (blkNB M B) (blkNN M B), ← hwN]
  have hMxs : M *ᵥ x = s := by
    have hblocks := submatrix_sumCompl_mulVec M B x
    have hx_e : Sum.elim (x ∘ (Subtype.val : {i // i ∈ B} → ι))
        (x ∘ (Subtype.val : {i // i ∉ B} → ι)) = Sum.elim (w ∘ Subtype.val) (z ∘ Subtype.val) := by
      ext u; rcases u with i | j <;> [simp [x, i.property]; simp [x, j.property]]
    have hs_e : Sum.elim (s ∘ (Subtype.val : {i // i ∈ B} → ι))
        (s ∘ (Subtype.val : {i // i ∉ B} → ι)) = Sum.elim (z ∘ Subtype.val) (w ∘ Subtype.val) := by
      ext u; rcases u with i | j <;> [simp [s, i.property]; simp [s, j.property]]
    rw [hx_e, fromBlocks_mulVec_sumElim, hB_eq, hN_eq, ← hs_e] at hblocks
    ext i; have hi := congrFun hblocks (e.symm i)
    by_cases hmem : i ∈ B
    · simpa [e.injective (by simp [e, hmem] : e (e.symm i) = e (Sum.inl ⟨i, hmem⟩))] using hi.symm
    · simpa [e.injective (by simp [e, hmem] : e (e.symm i) = e (Sum.inr ⟨i, hmem⟩))] using hi.symm
  have hdot : z ⬝ᵥ w = x ⬝ᵥ (M *ᵥ x) := by
    rw [hMxs]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ B <;> simp [x, s, hi, mul_comm]
  exact hdot ▸ hM x

section ResolventBounds
open scoped Matrix.Norms.L2Operator

/-- Euclidean `ℓ₂` diagonal-resolvent bound for a monotone matrix `A`: if `0 ≤ d i ≤ ν_D`,
`‖A‖ * ν_D < 2`, and `u + diagonal d *ᵥ (A *ᵥ u) = b`, then
`‖u‖₂ ≤ ‖b‖₂ / (1 - (1 / 2) * ‖A‖ * ν_D)` and
`‖A *ᵥ u‖₂ ≤ ‖A‖ * ‖b‖₂ / (1 - (1 / 2) * ‖A‖ * ν_D)`. -/
theorem l2Norm_le_of_add_diagonal_mulVec_of_isMonotoneMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsMonotoneMatrix A) {d u b : ι → ℝ} {ν_D : ℝ}
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ ν_D) (hbound : ‖A‖ * ν_D < 2)
    (heq : ∀ i, u i + d i * (A *ᵥ u) i = b i) :
    ‖WithLp.toLp 2 u‖ ≤ ‖WithLp.toLp 2 b‖ / (1 - (1 / 2) * ‖A‖ * ν_D) ∧
      ‖WithLp.toLp 2 (A *ᵥ u)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 b‖ / (1 - (1 / 2) * ‖A‖ * ν_D) := by
  have hden : 0 < 1 - (1 / 2) * ‖A‖ * ν_D := by linarith
  by_cases hemp : IsEmpty ι
  · rw [show WithLp.toLp 2 u = 0 by ext i; exact (hemp.false i).elim,
      show WithLp.toLp 2 (A *ᵥ u) = 0 by ext i; exact (hemp.false i).elim, norm_zero]
    exact ⟨div_nonneg (norm_nonneg _) hden.le,
      div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hden.le⟩
  rw [not_isEmpty_iff] at hemp; obtain ⟨i₀⟩ := hemp
  have hν_nn : 0 ≤ ν_D := (hd i₀).1.trans (hd i₀).2
  let uLp := WithLp.toLp 2 u; let bLp := WithLp.toLp 2 b; let AuLp := WithLp.toLp 2 (A *ᵥ u)
  let r : ι → ℝ := fun i ↦ (d i - ν_D / 2) * (A *ᵥ u) i; let rLp := WithLp.toLp 2 r
  have hr_norm : ‖rLp‖ ≤ (ν_D / 2) * ‖AuLp‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (div_nonneg hν_nn zero_le_two) (norm_nonneg _))
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have habs : |d i - ν_D / 2| ≤ ν_D / 2 :=
      abs_sub_le_iff.mpr ⟨by linarith [(hd i).2], by linarith [(hd i).1]⟩
    have hsq : (d i - ν_D / 2) ^ 2 ≤ (ν_D / 2) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    simpa [r, rLp, AuLp, mul_pow] using mul_le_mul_of_nonneg_right hsq (sq_nonneg ((A *ᵥ u) i))
  have hAu_norm : ‖AuLp‖ ≤ ‖A‖ * ‖uLp‖ := A.l2_opNorm_mulVec uLp
  have hinner_id : ‖uLp‖ ^ 2 + (ν_D / 2) * (u ⬝ᵥ (A *ᵥ u)) = u ⬝ᵥ b - u ⬝ᵥ r := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [uLp, dotProduct, r, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by linear_combination u i * heq i
  have hcs_b : u ⬝ᵥ b ≤ ‖uLp‖ * ‖bLp‖ := by
    simpa [PiLp.inner_apply, uLp, bLp, dotProduct, mul_comm] using real_inner_le_norm uLp bLp
  have hcs_r : -(u ⬝ᵥ r) ≤ ‖uLp‖ * ‖rLp‖ := by
    simpa [PiLp.inner_apply, uLp, rLp, dotProduct, mul_comm] using real_inner_le_norm (-uLp) rLp
  have hquad : ‖uLp‖ ^ 2 ≤ ‖uLp‖ * ‖bLp‖ + (1 / 2) * ‖A‖ * ν_D * ‖uLp‖ ^ 2 := by
    calc ‖uLp‖ ^ 2 ≤ ‖uLp‖ ^ 2 + (ν_D / 2) * (u ⬝ᵥ (A *ᵥ u)) :=
          le_add_of_nonneg_right (mul_nonneg (div_nonneg hν_nn zero_le_two) (hA u))
      _ = u ⬝ᵥ b - u ⬝ᵥ r := hinner_id
      _ ≤ ‖uLp‖ * ‖bLp‖ + ‖uLp‖ * ‖rLp‖ := by linarith
      _ ≤ ‖uLp‖ * ‖bLp‖ + ‖uLp‖ * ((ν_D / 2) * (‖A‖ * ‖uLp‖)) := by
          gcongr; exact hr_norm.trans (mul_le_mul_of_nonneg_left hAu_norm (by positivity))
      _ = ‖uLp‖ * ‖bLp‖ + (1 / 2) * ‖A‖ * ν_D * ‖uLp‖ ^ 2 := by ring
  have hu_le : ‖uLp‖ ≤ ‖bLp‖ / (1 - (1 / 2) * ‖A‖ * ν_D) := by
    rcases (norm_nonneg uLp).eq_or_lt with hu0 | hu_pos
    · rw [← hu0]; exact div_nonneg (norm_nonneg _) hden.le
    · exact (le_div_iff₀ hden).mpr (le_of_mul_le_mul_left
        (by linarith : ‖uLp‖ * (‖uLp‖ * (1 - (1 / 2) * ‖A‖ * ν_D)) ≤ ‖uLp‖ * ‖bLp‖) hu_pos)
  exact ⟨hu_le, (hAu_norm.trans (mul_le_mul_of_nonneg_left hu_le (norm_nonneg _))).trans_eq
    (by ring)⟩

/-- Stronger-hypothesis corollary of
`Complementarity.l2Norm_le_of_add_diagonal_mulVec_of_isMonotoneMatrix` when `‖A‖ * ν_D < 1`. -/
theorem l2Norm_le_of_add_diagonal_mulVec_of_isMonotoneMatrix_lt_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : IsMonotoneMatrix A) {d u b : ι → ℝ} {ν_D : ℝ}
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ ν_D) (hbound : ‖A‖ * ν_D < 1)
    (heq : ∀ i, u i + d i * (A *ᵥ u) i = b i) :
    ‖WithLp.toLp 2 u‖ ≤ ‖WithLp.toLp 2 b‖ / (1 - ‖A‖ * ν_D) ∧
      ‖WithLp.toLp 2 (A *ᵥ u)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 b‖ / (1 - ‖A‖ * ν_D) := by
  have hden1 : 0 < 1 - ‖A‖ * ν_D := by linarith
  obtain ⟨hu, hAu⟩ := l2Norm_le_of_add_diagonal_mulVec_of_isMonotoneMatrix hA hd (by linarith) heq
  by_cases hemp : IsEmpty ι
  · rw [show WithLp.toLp 2 u = 0 by ext i; exact (hemp.false i).elim,
      show WithLp.toLp 2 (A *ᵥ u) = 0 by ext i; exact (hemp.false i).elim, norm_zero]
    exact ⟨div_nonneg (norm_nonneg _) hden1.le,
      div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hden1.le⟩
  rw [not_isEmpty_iff] at hemp; obtain ⟨i₀⟩ := hemp
  have hden_le : 1 - ‖A‖ * ν_D ≤ 1 - (1 / 2) * ‖A‖ * ν_D := by
    have := mul_nonneg (norm_nonneg A) ((hd i₀).1.trans (hd i₀).2); linarith
  exact ⟨hu.trans (div_le_div_of_nonneg_left (norm_nonneg _) hden1 hden_le), hAu.trans
    (div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hden1 hden_le)⟩
end ResolventBounds
end PivotAndResolvent

/-! ### Concrete `Fin 2` witnesses -/

section Witnesses

/-- Non-vacuity and separation witnesses on `Fin 2`: `![![1, 2], ![-2, 0]]` is a non-symmetric
monotone matrix, while `![![0, 1], ![1, 0]]` is not monotone. -/
theorem witnesses_isMonotoneMatrix_fin_two :
    ∃ (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ),
      IsMonotoneMatrix M₁ ∧ ¬ M₁.IsSymm ∧ ¬ IsMonotoneMatrix M₂ := by
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![-2, 0]]
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  refine ⟨M₁, M₂, fun x ↦ ?_, fun hsym ↦ ?_, fun hmon ↦ ?_⟩
  · rw [show x ⬝ᵥ (M₁ *ᵥ x) = x 0 ^ 2 by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, M₁, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring]; exact sq_nonneg (x 0)
  · have h01 := congrFun (congrFun hsym 0) 1
    simp only [transpose_apply, M₁, of_apply, cons_val_one, cons_val_fin_one, cons_val_zero] at h01
    norm_num at h01
  · have hle := hmon ![1, -1]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, M₂, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hle; norm_num at hle

/-- Active `Fin 2` witness for the weighted central path, strict complementarity, and the
principal pivot transform on `M = 1`, `q = ![-1, 1]`. -/
theorem exists_weightedCentralPath_and_principalPivot_fin_two :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (q xStar : Fin 2 → ℝ),
      IsMonotoneMatrix M ∧ IsLCPSolution M q xStar ∧
        (∀ y, IsLCPSolution M q y → y = xStar) ∧
        (∀ i, 0 < xStar i ∨ 0 < (M *ᵥ xStar + q) i) ∧
        (∃ c : Fin 2 → ℝ, (∀ i, 0 < c i) ∧
          ∃ x : Fin 2 → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < (M *ᵥ x + q) i) ∧
            ∀ i, x i * (M *ᵥ x + q) i = c i) ∧
        posSupport xStar = {0} ∧ principalPivotTransform M ({0} : Set (Fin 2)) = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let q : Fin 2 → ℝ := ![-1, 1]; let xStar : Fin 2 → ℝ := ![1, 0]
  have hM : IsMonotoneMatrix M := fun x ↦ by
    simpa [M, one_mulVec, dotProduct] using
      add_nonneg (mul_self_nonneg (x 0)) (mul_self_nonneg (x 1))
  have hxStar : IsLCPSolution M q xStar := isLCPSolution_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [xStar], fun i ↦ by fin_cases i <;> norm_num [M, q, xStar],
      fun i ↦ by fin_cases i <;> norm_num [M, q, xStar]⟩
  have huniq : ∀ y, IsLCPSolution M q y → y = xStar := fun y hy ↦ by
    ext i; fin_cases i
    · have h0 := hy.mul_eq_zero 0; have hy0 := hy.nonneg 0; have hs0 := hy.map_nonneg 0
      simp only [M, one_mulVec, Pi.add_apply, q, Matrix.cons_val_zero] at h0 hs0
      simp only [Fin.zero_eta, Fin.isValue, xStar, Matrix.cons_val_zero]
      rcases mul_eq_zero.mp h0 with h | h <;> linarith
    · have h1 := hy.mul_eq_zero 1; have hy1 := hy.nonneg 1
      simp only [M, one_mulVec, Pi.add_apply, q, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h1
      simp only [Fin.mk_one, Fin.isValue, xStar, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (mul_eq_zero.mp h1).resolve_right (by linarith : 0 < y 1 + 1).ne'
  exact ⟨M, q, xStar, hM, hxStar, huniq,
    fun i ↦ by fin_cases i <;> [left; right] <;> norm_num [M, q, xStar],
    ⟨![2, 2], fun i ↦ by fin_cases i <;> norm_num, ![2, 1],
      fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num [M, q],
      fun i ↦ by fin_cases i <;> norm_num [M, q]⟩,
    by ext i; fin_cases i <;> simp [xStar], principalPivotTransform_one _⟩
end Witnesses

end Complementarity
