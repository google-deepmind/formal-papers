module

public import PaperLib.Optimization.Complementarity.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed

import PaperLib.Optimization.Complementarity.Copositive
import PaperLib.Optimization.Complementarity.PositivelyBounded

/-!
# Q-Matrices, R₀-Matrices, and Complementary Cone Arrangements

This module develops Q-matrices (`Matrix.IsQMatrix`), R₀-matrices (`Matrix.IsR0Matrix`),
positive diagonal scaling and permutation invariances, Murty's nonnegative Q-matrix theorem (1972),
complementary cones (`Complementarity.complementaryCone`), generalized lines
(`Complementarity.genLine`) and their Minkowski-sum identity, complementary-cone, ray, and
unit-sphere covering characterizations of `LCP(M, q)` and `Matrix.IsQMatrix`, and the
Ghorbal–Kozaily `3 × 3` matrix separating `IsQMatrix` from `IsR0Matrix`.

## Main declarations

- `Matrix.IsQMatrix`, `Matrix.isQMatrix_def`, `Matrix.isQMatrix_iff`,
  `Matrix.isLCPSolution_zero_zero`, `Matrix.IsR0Matrix`, `Matrix.isR0Matrix_def`,
  `Matrix.isR0Matrix_iff`, `Matrix.isR0Matrix_iff_existsUnique_zero`.
- `Matrix.IsPMatrix.isQMatrix`, `Matrix.IsPMatrix.isR0Matrix`,
  `Matrix.isQMatrix_diagonal_mul_iff`, `Matrix.isQMatrix_mul_diagonal_iff`,
  `Matrix.isR0Matrix_diagonal_mul_iff`, `Matrix.isR0Matrix_mul_diagonal_iff`,
  `Matrix.isQMatrix_submatrix_equiv_iff`, `Matrix.isR0Matrix_submatrix_equiv_iff`,
  `Matrix.isR0Matrix_of_nonneg_of_diag_pos`, `Matrix.isQMatrix_iff_diag_pos_of_nonneg`.
- `Complementarity.compGenerator`, `Complementarity.complementaryCone`,
  `Complementarity.mem_complementaryCone_iff`, `Complementarity.IsNondegenerateCone`,
  `Complementarity.IsNondegeneratePair`,
  `Complementarity.lineal_complementaryCone_eq_bot_of_isNondegenerateCone`.
- `Complementarity.genLine`, `Complementarity.genLine_eq_union_rays`,
  `Complementarity.iUnion_complementaryCone_eq_setOf_sum_genLine`,
  `Complementarity.iUnion_complementaryCone_eq_sum_genLine`.
- `Complementarity.exists_isLCPSolution_iff_mem_iUnion_complementaryCone`,
  `Matrix.isQMatrix_iff_iUnion_complementaryCone_eq_univ`,
  `Complementarity.exists_isLCPSolution_iff_mem_iUnion_euclidean_complementaryCone`,
  `Matrix.isQMatrix_iff_iUnion_euclidean_complementaryCone_eq_univ`,
  `Matrix.isQMatrix_iff_sphere_subset_iUnion_euclidean_complementaryCone`.
- `Complementarity.complementaryCone_congr_sameRay`,
  `Complementarity.complementaryCone_smul_pos`, `Complementarity.norm_inv_smul_mem_sphere`,
  `Complementarity.complementaryCone_norm_inv_smul`,
  `Complementarity.iUnion_complementaryCone_eq_univ_iff_sphere_subset`,
  `Complementarity.iUnion_complementaryCone_eq_univ_iff_sphere_subset_norm_inv_smul`.
- `Matrix.isQMatrix_one`, `Matrix.not_isQMatrix_neg_one`, `Matrix.isR0Matrix_one`,
  `Matrix.isR0Matrix_neg_one`, `Matrix.not_isR0Matrix_zero`, `Matrix.not_isQMatrix_zero`,
  `Complementarity.isNondegeneratePair_single_neg_single`,
  `Complementarity.ghorbalKozailyMatrix`,
  `Complementarity.not_isR0Matrix_ghorbalKozailyMatrix`,
  `Complementarity.lineal_complementaryCone_ghorbalKozailyMatrix_ne_bot`,
  `Complementarity.isQMatrix_ghorbalKozailyMatrix`.

## References

* A. Dutta, A. K. Das, R. Jana, *Bounded Homotopy Path Approach to Find the Solution of Linear
  Complementarity Problems*, arXiv:2108.06497 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Q-matrices, R₀-matrices, scaling symmetries, and Murty's nonnegative theorem -/

namespace Matrix

section DefinitionsAndSymmetries

variable {ι κ : Type*} [Fintype ι]

/-- A real square matrix `M : Matrix ι ι ℝ` is a **Q-matrix** if the linear complementarity
problem `LCP(M, q)` admits at least one solution for every vector `q : ι → ℝ`. -/
def IsQMatrix (M : Matrix ι ι ℝ) : Prop :=
  ∀ q : ι → ℝ, ∃ x : ι → ℝ, Complementarity.IsLCPSolution M q x

theorem isQMatrix_def (M : Matrix ι ι ℝ) :
    M.IsQMatrix ↔ ∀ q : ι → ℝ, ∃ x : ι → ℝ, Complementarity.IsLCPSolution M q x := Iff.rfl

@[simp, grind =]
theorem isQMatrix_iff {M : Matrix ι ι ℝ} :
    M.IsQMatrix ↔ ∀ q : ι → ℝ, ∃ x : ι → ℝ, Complementarity.IsLCPSolution M q x := Iff.rfl

/-- Applying `Matrix.IsQMatrix` to `q : ι → ℝ` yields a solution to `LCP(M, q)`. -/
theorem IsQMatrix.exists_isLCPSolution {M : Matrix ι ι ℝ} (hM : M.IsQMatrix) (q : ι → ℝ) :
    ∃ x : ι → ℝ, Complementarity.IsLCPSolution M q x := hM q

/-- For any real square matrix `M`, the zero vector `0` solves `LCP(M, 0)`. -/
theorem isLCPSolution_zero_zero (M : Matrix ι ι ℝ) : Complementarity.IsLCPSolution M 0 0 := by
  rw [Complementarity.isLCPSolution_iff]; simp

/-- A real square matrix `M : Matrix ι ι ℝ` is an **R₀-matrix** if `0` is the only solution to the
homogeneous linear complementarity problem `LCP(M, 0)`. -/
def IsR0Matrix (M : Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ, Complementarity.IsLCPSolution M 0 x → x = 0

theorem isR0Matrix_def (M : Matrix ι ι ℝ) :
    M.IsR0Matrix ↔ ∀ x : ι → ℝ, Complementarity.IsLCPSolution M 0 x → x = 0 := Iff.rfl

@[simp, grind =]
theorem isR0Matrix_iff {M : Matrix ι ι ℝ} :
    M.IsR0Matrix ↔ ∀ x : ι → ℝ, Complementarity.IsLCPSolution M 0 x → x = 0 := Iff.rfl

/-- `M` is an R₀-matrix if and only if `LCP(M, 0)` has a unique solution. -/
theorem isR0Matrix_iff_existsUnique_zero {M : Matrix ι ι ℝ} :
    M.IsR0Matrix ↔ ∃! x : ι → ℝ, Complementarity.IsLCPSolution M 0 x :=
  ⟨fun hM ↦ ⟨0, M.isLCPSolution_zero_zero, fun x hx ↦ hM x hx⟩,
    fun ⟨_, _, huniq⟩ x hx ↦ (huniq x hx).trans (huniq 0 M.isLCPSolution_zero_zero).symm⟩

/-- Every finite real P-matrix is a Q-matrix. -/
theorem IsPMatrix.isQMatrix [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsPMatrix) :
    M.IsQMatrix :=
  fun q ↦ (hM.existsUnique_isLCPSolution q).exists

/-- Every finite real P-matrix is an R₀-matrix. -/
theorem IsPMatrix.isR0Matrix [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsPMatrix) :
    M.IsR0Matrix :=
  fun _ hx ↦ Complementarity.eq_of_isLCPSolution_of_isPMatrix hM hx M.isLCPSolution_zero_zero

/-- Left multiplication by a positive diagonal matrix preserves and reflects `Matrix.IsQMatrix`. -/
theorem isQMatrix_diagonal_mul_iff [DecidableEq ι] {M : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) : (diagonal d * M).IsQMatrix ↔ M.IsQMatrix := by
  refine ⟨fun h q ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h (diagonal d *ᵥ q)
    exact ⟨x, (Complementarity.isLCPSolution_left_diag_scale_iff hd).mp hx⟩
  · obtain ⟨x, hx⟩ := h fun i ↦ (d i)⁻¹ * q i
    have hq : diagonal d *ᵥ (fun i ↦ (d i)⁻¹ * q i) = q :=
      funext fun i ↦ by rw [mulVec_diagonal, mul_inv_cancel_left₀ (hd i).ne']
    exact ⟨x, hq ▸ (Complementarity.isLCPSolution_left_diag_scale_iff hd).mpr hx⟩

/-- Left multiplication by a positive diagonal matrix preserves `Matrix.IsQMatrix`. -/
theorem IsQMatrix.diagonal_mul [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsQMatrix) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) : (diagonal d * M).IsQMatrix :=
  (isQMatrix_diagonal_mul_iff hd).mpr hM

/-- Right multiplication by a positive diagonal matrix preserves and reflects `Matrix.IsQMatrix`. -/
theorem isQMatrix_mul_diagonal_iff [DecidableEq ι] {M : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) : (M * diagonal d).IsQMatrix ↔ M.IsQMatrix := by
  refine ⟨fun h q ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h q
    exact ⟨fun i ↦ d i * y i, (Complementarity.isLCPSolution_right_diag_scale_iff hd).mp hy⟩
  · obtain ⟨x, hx⟩ := h q
    have hx' : (fun i ↦ d i * ((d i)⁻¹ * x i)) = x :=
      funext fun i ↦ mul_inv_cancel_left₀ (hd i).ne' (x i)
    exact ⟨fun i ↦ (d i)⁻¹ * x i,
      (Complementarity.isLCPSolution_right_diag_scale_iff hd).mpr (hx'.symm ▸ hx)⟩

/-- Right multiplication by a positive diagonal matrix preserves `Matrix.IsQMatrix`. -/
theorem IsQMatrix.mul_diagonal [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsQMatrix) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) : (M * diagonal d).IsQMatrix :=
  (isQMatrix_mul_diagonal_iff hd).mpr hM

/-- Left multiplication by a positive diagonal matrix preserves and reflects `Matrix.IsR0Matrix`. -/
theorem isR0Matrix_diagonal_mul_iff [DecidableEq ι] {M : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) : (diagonal d * M).IsR0Matrix ↔ M.IsR0Matrix := by
  have hzero : diagonal d *ᵥ (0 : ι → ℝ) = 0 := mulVec_zero _
  simp only [isR0Matrix_iff]
  refine forall_congr' fun x ↦ imp_congr_left ?_
  rw [← hzero, Complementarity.isLCPSolution_left_diag_scale_iff hd, hzero]

/-- Left multiplication by a positive diagonal matrix preserves `Matrix.IsR0Matrix`. -/
theorem IsR0Matrix.diagonal_mul [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsR0Matrix) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) : (diagonal d * M).IsR0Matrix :=
  (isR0Matrix_diagonal_mul_iff hd).mpr hM

/-- Right multiplication by a positive diagonal matrix preserves and reflects
`Matrix.IsR0Matrix`. -/
theorem isR0Matrix_mul_diagonal_iff [DecidableEq ι] {M : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) : (M * diagonal d).IsR0Matrix ↔ M.IsR0Matrix := by
  constructor
  · intro h x hx
    have hx' : (fun i ↦ d i * ((d i)⁻¹ * x i)) = x :=
      funext fun i ↦ mul_inv_cancel_left₀ (hd i).ne' (x i)
    have hy0 := h _ ((Complementarity.isLCPSolution_right_diag_scale_iff hd).mpr (hx'.symm ▸ hx))
    ext i; simpa [(hd i).ne'] using congrFun hy0 i
  · intro h y hy
    have hdy0 := h _ ((Complementarity.isLCPSolution_right_diag_scale_iff hd).mp hy)
    ext i; simpa [(hd i).ne'] using congrFun hdy0 i

/-- Right multiplication by a positive diagonal matrix preserves `Matrix.IsR0Matrix`. -/
theorem IsR0Matrix.mul_diagonal [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsR0Matrix) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) : (M * diagonal d).IsR0Matrix :=
  (isR0Matrix_mul_diagonal_iff hd).mpr hM

private lemma isLCPSolution_submatrix_equiv_iff [Fintype κ] (e : κ ≃ ι) {M : Matrix ι ι ℝ}
    {q x : ι → ℝ} :
    Complementarity.IsLCPSolution M q x ↔
      Complementarity.IsLCPSolution (M.submatrix e e) (q ∘ e) (x ∘ e) := by
  have hmv : ∀ j : κ, ((M.submatrix e e) *ᵥ (x ∘ e)) j = (M *ᵥ x) (e j) := fun j ↦ by
    simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  simp only [Complementarity.isLCPSolution_iff, Pi.add_apply, Function.comp_apply, hmv]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun j ↦ h1 (e j), fun j ↦ h2 (e j), fun j ↦ h3 (e j)⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun i ↦ by simpa using h1 (e.symm i),
      fun i ↦ by simpa using h2 (e.symm i), fun i ↦ by simpa using h3 (e.symm i)⟩⟩

/-- Simultaneous row and column permutation preserves and reflects `Matrix.IsQMatrix`. -/
@[grind =]
theorem isQMatrix_submatrix_equiv_iff [Fintype κ] {M : Matrix ι ι ℝ} (e : κ ≃ ι) :
    (M.submatrix e e).IsQMatrix ↔ M.IsQMatrix := by
  refine ⟨fun h q ↦ ?_, fun h q' ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h (q ∘ e)
    have hy_eq : (y ∘ e.symm) ∘ e = y := funext fun _ ↦ by simp
    exact ⟨y ∘ e.symm, (isLCPSolution_submatrix_equiv_iff e).mpr (hy_eq.symm ▸ hy)⟩
  · obtain ⟨x, hx⟩ := h (q' ∘ e.symm)
    have hq_eq : (q' ∘ e.symm) ∘ e = q' := funext fun _ ↦ by simp
    exact ⟨x ∘ e, hq_eq ▸ (isLCPSolution_submatrix_equiv_iff e).mp hx⟩

/-- Simultaneous row and column permutation preserves `Matrix.IsQMatrix`. -/
theorem IsQMatrix.submatrix_equiv [Fintype κ] {M : Matrix ι ι ℝ} (hM : M.IsQMatrix) (e : κ ≃ ι) :
    (M.submatrix e e).IsQMatrix :=
  (isQMatrix_submatrix_equiv_iff e).mpr hM

/-- Simultaneous row and column permutation preserves and reflects `Matrix.IsR0Matrix`. -/
@[grind =]
theorem isR0Matrix_submatrix_equiv_iff [Fintype κ] {M : Matrix ι ι ℝ} (e : κ ≃ ι) :
    (M.submatrix e e).IsR0Matrix ↔ M.IsR0Matrix := by
  constructor
  · intro h x hx
    have hxe : x ∘ e = 0 := h (x ∘ e) ((isLCPSolution_submatrix_equiv_iff e).mp hx)
    ext i; simpa using congrFun hxe (e.symm i)
  · intro h y hy
    have hy_eq : (y ∘ e.symm) ∘ e = y := funext fun _ ↦ by simp
    have hz_eq : (0 : ι → ℝ) ∘ e = 0 := rfl
    have hy' : Complementarity.IsLCPSolution M 0 (y ∘ e.symm) :=
      (isLCPSolution_submatrix_equiv_iff e).mpr (hz_eq ▸ hy_eq.symm ▸ hy)
    have h0 := h (y ∘ e.symm) hy'
    ext j; simpa using congrFun h0 (e j)

/-- Simultaneous row and column permutation preserves `Matrix.IsR0Matrix`. -/
theorem IsR0Matrix.submatrix_equiv [Fintype κ] {M : Matrix ι ι ℝ} (hM : M.IsR0Matrix) (e : κ ≃ ι) :
    (M.submatrix e e).IsR0Matrix :=
  (isR0Matrix_submatrix_equiv_iff e).mpr hM

/-- Every entrywise nonnegative real matrix with strictly positive diagonal entries is an
R₀-matrix. -/
theorem isR0Matrix_of_nonneg_of_diag_pos {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hdiag : ∀ i, 0 < M i i) : M.IsR0Matrix := by
  intro x hx
  rw [Complementarity.isLCPSolution_iff] at hx
  rcases hx with ⟨hx_nn, _, hcomp⟩
  ext i; by_contra hne
  have hx_pos : 0 < x i := lt_of_le_of_ne (hx_nn i) (Ne.symm hne)
  have hMx0 : (M *ᵥ x) i = 0 := by
    have hi := hcomp i
    rw [Pi.add_apply, Pi.zero_apply, add_zero] at hi
    exact (mul_eq_zero.mp hi).resolve_left hx_pos.ne'
  have hMx_pos : 0 < (M *ᵥ x) i :=
    lt_of_lt_of_le (mul_pos (hdiag i) hx_pos) <|
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (hM i j) (hx_nn j)) (Finset.mem_univ i)
  exact hMx_pos.ne' hMx0

/-- **Murty's nonnegative Q-matrix theorem (1972)**: an entrywise nonnegative real square matrix
`M` is a Q-matrix if and only if all of its diagonal entries are strictly positive. -/
theorem isQMatrix_iff_diag_pos_of_nonneg {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    M.IsQMatrix ↔ ∀ i, 0 < M i i := by
  constructor
  · intro hQ i
    classical
    by_contra hle
    have hMii : M i i = 0 := le_antisymm (not_lt.mp hle) (hM i i)
    let q : ι → ℝ := fun j ↦ if j = i then -1 else 1
    obtain ⟨x, hx⟩ := hQ q
    rw [Complementarity.isLCPSolution_iff] at hx
    rcases hx with ⟨hx_nn, hw_nn, hcomp⟩
    have hxj_zero : ∀ j, j ≠ i → x j = 0 := fun j hji ↦ by
      have hMx_nn : 0 ≤ (M *ᵥ x) j := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hM j k) (hx_nn k)
      have hw_pos : 0 < (M *ᵥ x + q) j := by
        simp only [Pi.add_apply, q, hji, ↓reduceIte]; linarith
      exact (mul_eq_zero.mp (hcomp j)).resolve_right hw_pos.ne'
    have hMxi : (M *ᵥ x) i = 0 := Finset.sum_eq_zero fun k _ ↦ by
      by_cases hki : k = i
      · subst hki; simp [hMii]
      · simp [hxj_zero k hki]
    have hwi := hw_nn i
    simp only [Pi.add_apply, hMxi, q, ↓reduceIte, zero_add] at hwi
    linarith
  · intro hdiag q
    let f : (ι → ℝ) → (ι → ℝ) := fun x ↦ M *ᵥ x + q
    have hf_cont : Continuous f :=
      continuous_pi fun i ↦
        (continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul (continuous_apply j)).add continuous_const
    have hshift : ∀ x : ι → ℝ, Complementarity.shiftedMap f x = M *ᵥ x := fun x ↦ by
      ext i; simp [Complementarity.shiftedMap_apply, f]
    have hhom : Complementarity.IsPosHomogeneousOfDeg (Complementarity.shiftedMap f) 1 := by
      rw [Complementarity.isPosHomogeneousOfDeg_iff]
      intro t _ x _; rw [hshift, hshift, Real.rpow_one, mulVec_smul]
    have hd : (fun _ : ι ↦ (1 : ℝ)) ∈ Complementarity.posOrthant ι :=
      Complementarity.mem_posOrthant.mpr fun _ ↦ one_pos
    have hreg : Complementarity.IsDRegular (Complementarity.shiftedMap f) (fun _ ↦ 1) := by
      rw [Complementarity.isDRegular_iff]
      rintro x t ⟨hx_nn, hne, ht, hpos, -⟩
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      have hx_pos : 0 < x i := lt_of_le_of_ne (hx_nn i) (Ne.symm hi)
      have heq := hpos i hx_pos
      rw [congrFun (hshift x) i, mul_one] at heq
      have hMx_pos : 0 < (M *ᵥ x) i :=
        lt_of_lt_of_le (mul_pos (hdiag i) hx_pos) <|
          Finset.single_le_sum (fun j _ ↦ mul_nonneg (hM i j) (hx_nn j)) (Finset.mem_univ i)
      linarith
    obtain ⟨x, hx⟩ :=
      Complementarity.nonempty_ncpSolutionSet_of_isDRegular hf_cont.continuousOn one_pos hhom hd
        hreg
    rw [Complementarity.mem_ncpSolutionSet] at hx
    exact ⟨x, (Complementarity.isLCPSolution_def M q x).mpr hx⟩

end DefinitionsAndSymmetries

end Matrix

/-! ### Complementary cones, non-degeneracy, generalized lines, and Q-covering -/

namespace Complementarity

open Matrix

section GeneratorSelector

variable {ι E : Type*}

/-- Given two vector families `s t : ι → E` and a Boolean selector `b : ι → Bool`,
`compGenerator s t b i` equals `s i` when `b i = false` and `t i` when `b i = true`. -/
def compGenerator (s t : ι → E) (b : ι → Bool) (i : ι) : E :=
  cond (b i) (t i) (s i)

theorem compGenerator_def (s t : ι → E) (b : ι → Bool) (i : ι) :
    compGenerator s t b i = cond (b i) (t i) (s i) := rfl

@[simp, grind =]
theorem compGenerator_false (s t : ι → E) {b : ι → Bool} {i : ι} (hb : b i = false) :
    compGenerator s t b i = s i := by simp [compGenerator, hb]

@[simp, grind =]
theorem compGenerator_true (s t : ι → E) {b : ι → Bool} {i : ι} (hb : b i = true) :
    compGenerator s t b i = t i := by simp [compGenerator, hb]

end GeneratorSelector

section ConesAndLines

variable {ι E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The **complementary cone** associated with generator families `s t : ι → E` and Boolean
selector `b : ι → Bool`, defined as the pointed conical hull of `Set.range (compGenerator s t b)`.
-/
def complementaryCone (s t : ι → E) (b : ι → Bool) : PointedCone ℝ E :=
  PointedCone.hull ℝ (Set.range (compGenerator s t b))

theorem complementaryCone_def (s t : ι → E) (b : ι → Bool) :
    complementaryCone s t b = PointedCone.hull ℝ (Set.range (compGenerator s t b)) := rfl

/-- Each selected generator `compGenerator s t b i` lies in `complementaryCone s t b`. -/
theorem compGenerator_mem_complementaryCone (s t : ι → E) (b : ι → Bool) (i : ι) :
    compGenerator s t b i ∈ complementaryCone s t b :=
  PointedCone.subset_hull ⟨i, rfl⟩

/-- Over a finite index type, membership in `complementaryCone s t b` is equivalent to admitting a
nonnegative linear combination `∑ i, lam i • compGenerator s t b i`. -/
theorem mem_complementaryCone_iff [Fintype ι] {s t : ι → E} {b : ι → Bool} {x : E} :
    x ∈ complementaryCone s t b ↔
      ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ x = ∑ i, lam i • compGenerator s t b i := by
  classical
  constructor
  · refine Submodule.span_induction ?_ ⟨0, fun _ ↦ le_rfl, by simp⟩ ?_ ?_
    · rintro _ ⟨i₀, rfl⟩
      exact ⟨Pi.single i₀ 1, fun i ↦ by by_cases hi : i = i₀ <;> simp [hi], by simp⟩
    · rintro y₁ y₂ _ _ ⟨lam₁, hlam₁, rfl⟩ ⟨lam₂, hlam₂, rfl⟩
      exact ⟨lam₁ + lam₂, fun i ↦ add_nonneg (hlam₁ i) (hlam₂ i), by
        simp [add_smul, Finset.sum_add_distrib]⟩
    · rintro c y _ ⟨lam, hlam, rfl⟩
      refine ⟨fun i ↦ (c : ℝ) * lam i, fun i ↦ mul_nonneg c.val_nonneg (hlam i), ?_⟩
      change (c : ℝ) • ∑ i, lam i • compGenerator s t b i = _
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (mul_smul (c : ℝ) (lam i) _).symm
  · rintro ⟨lam, hlam, rfl⟩
    exact (complementaryCone s t b).sum_mem fun i _ ↦
      (complementaryCone s t b).smul_mem (hlam i) (compGenerator_mem_complementaryCone s t b i)

/-- Linear maps commute with `Complementarity.complementaryCone`. -/
theorem map_complementaryCone (f : E →ₗ[ℝ] F) (s t : ι → E) (b : ι → Bool) :
    (complementaryCone s t b).map f = complementaryCone (f ∘ s) (f ∘ t) b := by
  have hcomp : f ∘ compGenerator s t b = compGenerator (f ∘ s) (f ∘ t) b := by
    ext i; cases hb : b i <;> simp [hb]
  apply le_antisymm
  · rw [PointedCone.map, Submodule.map_le_iff_le_comap, complementaryCone_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change f (compGenerator s t b i) ∈ complementaryCone (f ∘ s) (f ∘ t) b
    simpa [← congrFun hcomp i] using compGenerator_mem_complementaryCone (f ∘ s) (f ∘ t) b i
  · rw [complementaryCone_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨compGenerator s t b i, compGenerator_mem_complementaryCone s t b i, congrFun hcomp i⟩

/-- Linear equivalences preserve and reflect membership in `Complementarity.complementaryCone`. -/
theorem mem_complementaryCone_map_equiv_iff (e : E ≃ₗ[ℝ] F) {s t : ι → E} {b : ι → Bool} {x : E} :
    e x ∈ complementaryCone (e ∘ s) (e ∘ t) b ↔ x ∈ complementaryCone s t b := by
  have hm := (PointedCone.mem_map (f := e.toLinearMap) (C := complementaryCone s t b) (y := e x))
  rw [map_complementaryCone] at hm
  exact hm.trans ⟨fun ⟨y, hy, hey⟩ ↦ e.injective hey ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Positive coordinatewise rescaling of generators leaves every complementary cone unchanged. -/
theorem complementaryCone_smul_pos {s t : ι → E} {α β : ι → ℝ} (hα : ∀ i, 0 < α i)
    (hβ : ∀ i, 0 < β i) (b : ι → Bool) :
    complementaryCone (fun i ↦ α i • s i) (fun i ↦ β i • t i) b = complementaryCone s t b := by
  apply le_antisymm <;> rw [complementaryCone_def, Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
  · cases hb : b i
    · simpa [hb] using (complementaryCone s t b).smul_mem (hα i).le
        (by simpa [hb] using compGenerator_mem_complementaryCone s t b i)
    · simpa [hb] using (complementaryCone s t b).smul_mem (hβ i).le
        (by simpa [hb] using compGenerator_mem_complementaryCone s t b i)
  · cases hb : b i
    · have hmem : α i • s i ∈ complementaryCone (fun j ↦ α j • s j) (fun j ↦ β j • t j) b := by
        simpa [hb] using
          compGenerator_mem_complementaryCone (fun j ↦ α j • s j) (fun j ↦ β j • t j) b i
      simpa [hb, inv_smul_smul₀ (hα i).ne'] using
        (complementaryCone _ _ b).smul_mem (inv_pos.mpr (hα i)).le hmem
    · have hmem : β i • t i ∈ complementaryCone (fun j ↦ α j • s j) (fun j ↦ β j • t j) b := by
        simpa [hb] using
          compGenerator_mem_complementaryCone (fun j ↦ α j • s j) (fun j ↦ β j • t j) b i
      simpa [hb, inv_smul_smul₀ (hβ i).ne'] using
        (complementaryCone _ _ b).smul_mem (inv_pos.mpr (hβ i)).le hmem

/-- A complementary cone `complementaryCone s t b` is **non-degenerate** if its selected generator
family `compGenerator s t b` is `ℝ`-linearly independent. -/
def IsNondegenerateCone (s t : ι → E) (b : ι → Bool) : Prop :=
  LinearIndependent ℝ (compGenerator s t b)

theorem isNondegenerateCone_def (s t : ι → E) (b : ι → Bool) :
    IsNondegenerateCone s t b ↔ LinearIndependent ℝ (compGenerator s t b) := Iff.rfl

@[simp, grind =]
theorem isNondegenerateCone_iff {s t : ι → E} {b : ι → Bool} :
    IsNondegenerateCone s t b ↔ LinearIndependent ℝ (compGenerator s t b) := Iff.rfl

/-- Two generator families `s t : ι → E` form a **non-degenerate pair** if every complementary cone
`b : ι → Bool` is non-degenerate. -/
def IsNondegeneratePair (s t : ι → E) : Prop :=
  ∀ b : ι → Bool, IsNondegenerateCone s t b

theorem isNondegeneratePair_def (s t : ι → E) :
    IsNondegeneratePair s t ↔ ∀ b : ι → Bool, IsNondegenerateCone s t b := Iff.rfl

@[simp, grind =]
theorem isNondegeneratePair_iff {s t : ι → E} :
    IsNondegeneratePair s t ↔ ∀ b : ι → Bool, LinearIndependent ℝ (compGenerator s t b) := Iff.rfl

/-- The **generalized line** `[u, v]` spanned by `u, v : E`, consisting of vectors `a • u + b • v`
with `0 ≤ a`, `0 ≤ b`, and `a * b = 0`. -/
def genLine (u v : E) : Set E :=
  {x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 ∧ x = a • u + b • v}

theorem genLine_def (u v : E) :
    genLine u v = {x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 ∧ x = a • u + b • v} := rfl

@[simp, grind =]
theorem mem_genLine_iff {u v x : E} :
    x ∈ genLine u v ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 ∧ x = a • u + b • v := Iff.rfl

/-- `0` belongs to every generalized line `genLine u v`. -/
theorem zero_mem_genLine (u v : E) : (0 : E) ∈ genLine u v :=
  ⟨0, 0, le_rfl, le_rfl, mul_zero 0, by simp⟩

/-- Generalized lines are symmetric in their two generators. -/
theorem genLine_comm (u v : E) : genLine u v = genLine v u := by
  ext x; simp only [mem_genLine_iff]
  exact ⟨fun ⟨a, b, ha, hb, hab, hx⟩ ↦ ⟨b, a, hb, ha, mul_comm a b ▸ hab, add_comm (a • u) _ ▸ hx⟩,
    fun ⟨b, a, hb, ha, hba, hx⟩ ↦ ⟨a, b, ha, hb, mul_comm b a ▸ hba, add_comm (b • v) _ ▸ hx⟩⟩

/-- A generalized line `genLine u v` equals the union of the two pointed rays `(ℝ ∙₊ u : Set E)`
and `(ℝ ∙₊ v : Set E)`. -/
theorem genLine_eq_union_rays (u v : E) :
    genLine u v = ((ℝ ∙₊ u : PointedCone ℝ E) : Set E) ∪ (ℝ ∙₊ v : PointedCone ℝ E) := by
  ext x
  simp only [mem_genLine_iff, Set.mem_union, SetLike.mem_coe, PointedCone.mem_hull_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    rcases mul_eq_zero.mp hab with rfl | rfl
    · exact Or.inr ⟨b, hb, by simp⟩
    · exact Or.inl ⟨a, ha, by simp⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact ⟨a, 0, ha, le_rfl, mul_zero a, by simp⟩
    · exact ⟨0, b, le_rfl, hb, zero_mul b, by simp⟩

/-- Tuple-sum characterization of the union of all complementary cones over a finite index type:
`x` lies in `⋃ b, complementaryCone s t b` iff `x = ∑ i, y i` with `y i ∈ genLine (s i) (t i)`. -/
theorem iUnion_complementaryCone_eq_setOf_sum_genLine [Fintype ι] (s t : ι → E) :
    (⋃ b : ι → Bool, (complementaryCone s t b : Set E)) =
      {x | ∃ y : ι → E, (∀ i, y i ∈ genLine (s i) (t i)) ∧ x = ∑ i, y i} := by
  classical
  ext x
  simp only [Set.mem_iUnion, SetLike.mem_coe, mem_complementaryCone_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, lam, hlam, rfl⟩
    refine ⟨fun i ↦ lam i • compGenerator s t b i, fun i ↦ ?_, rfl⟩
    cases hb : b i
    · exact ⟨lam i, 0, hlam i, le_rfl, mul_zero _, by simp [hb]⟩
    · exact ⟨0, lam i, le_rfl, hlam i, zero_mul _, by simp [hb]⟩
  · rintro ⟨y, hy, rfl⟩
    choose a c ha hc hac hy_eq using hy
    let b : ι → Bool := fun i ↦ decide (a i = 0)
    let lam : ι → ℝ := fun i ↦ if a i = 0 then c i else a i
    refine ⟨b, lam, fun i ↦ by by_cases h0 : a i = 0 <;> simp [lam, h0, ha i, hc i],
      Finset.sum_congr rfl fun i _ ↦ ?_⟩
    by_cases h0 : a i = 0
    · simp [lam, h0, show b i = true from decide_eq_true h0, hy_eq i]
    · have hc0 : c i = 0 := (mul_eq_zero.mp (hac i)).resolve_left h0
      simp [lam, h0, show b i = false from decide_eq_false h0, hy_eq i, hc0]

open scoped Pointwise in
/-- **Minkowski-sum characterization of the Q-arrangement**: over a finite index type, the union
of all complementary cones equals the Minkowski sum `∑ i : ι, genLine (s i) (t i)`. -/
theorem iUnion_complementaryCone_eq_sum_genLine [Fintype ι] (s t : ι → E) :
    (⋃ b : ι → Bool, (complementaryCone s t b : Set E)) = ∑ i : ι, genLine (s i) (t i) := by
  rw [iUnion_complementaryCone_eq_setOf_sum_genLine]
  ext x
  rw [Set.mem_fintype_sum]
  simp only [Set.mem_ofPred_eq, exists_prop, eq_comm]

end ConesAndLines

section GroupAndRayInvariance

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Every non-degenerate finite complementary cone is pointed, i.e., has trivial lineality space
`(complementaryCone s t b).lineal = ⊥`. -/
theorem lineal_complementaryCone_eq_bot_of_isNondegenerateCone [Finite ι] {s t : ι → E}
    {b : ι → Bool} (h : IsNondegenerateCone s t b) :
    (complementaryCone s t b).lineal = ⊥ := by
  let _ := Fintype.ofFinite ι
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [PointedCone.mem_lineal, mem_complementaryCone_iff, mem_complementaryCone_iff] at hx
  rcases hx with ⟨⟨lam₁, hlam₁, rfl⟩, ⟨lam₂, hlam₂, hneg⟩⟩
  have hsum : ∑ i : ι, (lam₁ i + lam₂ i) • compGenerator s t b i = 0 := by
    simp_rw [add_smul, Finset.sum_add_distrib, ← hneg, add_neg_cancel]
  have hzero := Fintype.linearIndependent_iff.mp h (lam₁ + lam₂) hsum
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : lam₁ i + lam₂ i = 0 := hzero i
  have h1 : lam₁ i = 0 := le_antisymm (by linarith [hlam₂ i]) (hlam₁ i)
  simp [h1]

/-- **Ray invariance of complementary cones**: replacing nonzero generator families `s, t` by
nonzero families `s', t'` lying on the same open rays (`SameRay ℝ (s i) (s' i)` and
`SameRay ℝ (t i) (t' i)`) leaves every complementary cone unchanged. -/
theorem complementaryCone_congr_sameRay {s s' t t' : ι → E} (hs : ∀ i, s i ≠ 0)
    (hs' : ∀ i, s' i ≠ 0) (ht : ∀ i, t i ≠ 0) (ht' : ∀ i, t' i ≠ 0)
    (hrs : ∀ i, SameRay ℝ (s i) (s' i)) (hrt : ∀ i, SameRay ℝ (t i) (t' i)) (b : ι → Bool) :
    complementaryCone s t b = complementaryCone s' t' b := by
  choose α hα hα_eq using fun i ↦ (hrs i).exists_pos_right (hs i) (hs' i)
  choose β hβ hβ_eq using fun i ↦ (hrt i).exists_pos_right (ht i) (ht' i)
  rw [funext hα_eq, funext hβ_eq]
  exact complementaryCone_smul_pos hα hβ b

end GroupAndRayInvariance

section LCPAndEuclideanCovering

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Complementary cone characterization of LCP solvability**: `LCP(M, q)` has a solution if and
only if `q` belongs to the union of the complementary cones generated by `s_i = Pi.single i 1` and
`t_i = fun j ↦ -M j i`. -/
theorem exists_isLCPSolution_iff_mem_iUnion_complementaryCone {M : Matrix ι ι ℝ} {q : ι → ℝ} :
    (∃ z : ι → ℝ, IsLCPSolution M q z) ↔
      q ∈ ⋃ b : ι → Bool,
        (complementaryCone (fun i ↦ Pi.single i (1 : ℝ)) (fun i j ↦ -M j i) b : Set (ι → ℝ)) := by
  rw [iUnion_complementaryCone_eq_setOf_sum_genLine, Set.mem_ofPred_eq]
  have hsum_col : ∀ (z : ι → ℝ) (j : ι), ∑ i : ι, z i * -M j i = -(M *ᵥ z) j := fun z j ↦ by
    simp only [mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ mul_comm (z i) (M j i))
  have hsum_single : ∀ (w : ι → ℝ) (j : ι),
      ∑ i : ι, w i * Pi.single (M := fun _ : ι ↦ ℝ) i 1 j = w j := fun w j ↦ by
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij.symm])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp
  constructor
  · rintro ⟨z, hz⟩
    rw [isLCPSolution_iff] at hz
    rcases hz with ⟨hz_nn, hw_nn, hcomp⟩
    refine ⟨fun i ↦ (M *ᵥ z + q) i • Pi.single i (1 : ℝ) + z i • fun j ↦ -M j i,
      fun i ↦ ⟨(M *ᵥ z + q) i, z i, hw_nn i, hz_nn i, mul_comm (z i) _ ▸ hcomp i, rfl⟩, ?_⟩
    ext j
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
    change q j = ∑ i : ι, (M *ᵥ z + q) i * Pi.single (M := fun _ : ι ↦ ℝ) i 1 j +
      ∑ i : ι, z i * -M j i
    rw [hsum_single (M *ᵥ z + q) j, hsum_col z j, Pi.add_apply]; ring
  · rintro ⟨y, hy, rfl⟩
    choose w z hw hz hwz hy_eq using hy
    have hq_eq : ∀ j : ι, (M *ᵥ z + ∑ i : ι, y i) j = w j := fun j ↦ by
      simp only [Pi.add_apply, Finset.sum_apply, hy_eq, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib]
      rw [hsum_single w j, hsum_col z j]; ring
    refine ⟨z, isLCPSolution_iff.mpr ⟨hz, fun j ↦ hq_eq j ▸ hw j, fun j ↦ ?_⟩⟩
    rw [hq_eq j, mul_comm]; exact hwz j

/-- **Complementary cone covering characterization of `Matrix.IsQMatrix`**: a finite real matrix
`M` is a Q-matrix if and only if the `2 ^ |ι|` complementary cones generated by `Pi.single i 1`
and `fun j ↦ -M j i` cover `ι → ℝ`. -/
theorem _root_.Matrix.isQMatrix_iff_iUnion_complementaryCone_eq_univ {M : Matrix ι ι ℝ} :
    M.IsQMatrix ↔
      (⋃ b : ι → Bool,
        (complementaryCone (fun i ↦ Pi.single i (1 : ℝ)) (fun i j ↦ -M j i) b :
          Set (ι → ℝ))) = Set.univ := by
  rw [Matrix.isQMatrix_iff, Set.eq_univ_iff_forall]
  exact forall_congr' fun _ ↦ exists_isLCPSolution_iff_mem_iUnion_complementaryCone

/-- Euclidean `WithLp.toLp 2` transport of
`Complementarity.exists_isLCPSolution_iff_mem_iUnion_complementaryCone` to `EuclideanSpace ℝ ι`. -/
theorem exists_isLCPSolution_iff_mem_iUnion_euclidean_complementaryCone {M : Matrix ι ι ℝ}
    {q : ι → ℝ} :
    (∃ z : ι → ℝ, IsLCPSolution M q z) ↔
      WithLp.toLp 2 q ∈ ⋃ b : ι → Bool,
        (complementaryCone (fun i ↦ EuclideanSpace.single i (1 : ℝ))
          (fun i ↦ WithLp.toLp 2 (fun j ↦ -M j i)) b : Set (EuclideanSpace ℝ ι)) := by
  let e : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
  have hes : e ∘ (fun i ↦ Pi.single i (1 : ℝ)) = fun i ↦ EuclideanSpace.single i (1 : ℝ) := by
    ext i j; simp [e, EuclideanSpace.single, PiLp.single_apply]
  have het : e ∘ (fun i j ↦ -M j i) = fun i ↦ WithLp.toLp 2 (fun j ↦ -M j i) := rfl
  rw [exists_isLCPSolution_iff_mem_iUnion_complementaryCone, Set.mem_iUnion, Set.mem_iUnion]
  refine exists_congr fun b ↦ ?_
  rw [← hes, ← het]; exact (mem_complementaryCone_map_equiv_iff e).symm

/-- Euclidean `EuclideanSpace ℝ ι` covering characterization of `Matrix.IsQMatrix`. -/
theorem _root_.Matrix.isQMatrix_iff_iUnion_euclidean_complementaryCone_eq_univ {M : Matrix ι ι ℝ} :
    M.IsQMatrix ↔
      (⋃ b : ι → Bool,
        (complementaryCone (fun i ↦ EuclideanSpace.single i (1 : ℝ))
          (fun i ↦ WithLp.toLp 2 (fun j ↦ -M j i)) b : Set (EuclideanSpace ℝ ι))) = Set.univ := by
  rw [Matrix.isQMatrix_iff, Set.eq_univ_iff_forall]
  exact ⟨fun h v ↦ exists_isLCPSolution_iff_mem_iUnion_euclidean_complementaryCone.mp (h v.ofLp),
    fun h q ↦ exists_isLCPSolution_iff_mem_iUnion_euclidean_complementaryCone.mpr
      (h (WithLp.toLp 2 q))⟩

end LCPAndEuclideanCovering

section NormedSphereCovering

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalizing any nonzero vector `u` in a real normed space by `‖u‖⁻¹` lands on the unit sphere
`Metric.sphere 0 1`. -/
theorem norm_inv_smul_mem_sphere {u : E} (hu : u ≠ 0) :
    ‖u‖⁻¹ • u ∈ Metric.sphere (0 : E) 1 := by
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- Unit-sphere normalization of non-vanishing generator families `s, t` preserves every
complementary cone. -/
theorem complementaryCone_norm_inv_smul {s t : ι → E} (hs : ∀ i, s i ≠ 0) (ht : ∀ i, t i ≠ 0)
    (b : ι → Bool) :
    complementaryCone (fun i ↦ ‖s i‖⁻¹ • s i) (fun i ↦ ‖t i‖⁻¹ • t i) b =
      complementaryCone s t b :=
  complementaryCone_smul_pos (fun i ↦ inv_pos.mpr (norm_pos_iff.mpr (hs i)))
    (fun i ↦ inv_pos.mpr (norm_pos_iff.mpr (ht i))) b

/-- **Unit-sphere covering equivalence**: in any real normed vector space `E`, the complementary
cones cover `E` if and only if they cover the unit sphere `Metric.sphere 0 1`. -/
theorem iUnion_complementaryCone_eq_univ_iff_sphere_subset (s t : ι → E) :
    (⋃ b : ι → Bool, (complementaryCone s t b : Set E)) = Set.univ ↔
      Metric.sphere (0 : E) 1 ⊆ ⋃ b : ι → Bool, (complementaryCone s t b : Set E) := by
  refine ⟨fun h ↦ h ▸ Set.subset_univ _, fun hsphere ↦ Set.eq_univ_of_forall fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact Set.mem_iUnion.mpr ⟨fun _ ↦ false, (complementaryCone s t (fun _ ↦ false)).zero_mem⟩
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (hsphere (norm_inv_smul_mem_sphere hx))
    exact Set.mem_iUnion.mpr ⟨b, by
      simpa [smul_inv_smul₀ hpos.ne' x] using (complementaryCone s t b).smul_mem hpos.le hb⟩

/-- Combined unit-normalization and unit-sphere covering equivalence for non-vanishing generator
families `s, t`. -/
theorem iUnion_complementaryCone_eq_univ_iff_sphere_subset_norm_inv_smul {s t : ι → E}
    (hs : ∀ i, s i ≠ 0) (ht : ∀ i, t i ≠ 0) :
    (⋃ b : ι → Bool, (complementaryCone s t b : Set E)) = Set.univ ↔
      Metric.sphere (0 : E) 1 ⊆
        ⋃ b : ι → Bool,
          (complementaryCone (fun i ↦ ‖s i‖⁻¹ • s i) (fun i ↦ ‖t i‖⁻¹ • t i) b : Set E) := by
  simp_rw [complementaryCone_norm_inv_smul hs ht]
  exact iUnion_complementaryCone_eq_univ_iff_sphere_subset s t

/-- **Spherical Q-covering characterization of `Matrix.IsQMatrix`**: `M` is a Q-matrix if and only
if the complementary cones in `EuclideanSpace ℝ ι` cover the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ ι) 1`. -/
theorem _root_.Matrix.isQMatrix_iff_sphere_subset_iUnion_euclidean_complementaryCone
    [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} :
    M.IsQMatrix ↔
      Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ⊆
        ⋃ b : ι → Bool,
          (complementaryCone (fun i ↦ EuclideanSpace.single i (1 : ℝ))
            (fun i ↦ WithLp.toLp 2 (fun j ↦ -M j i)) b : Set (EuclideanSpace ℝ ι)) :=
  Matrix.isQMatrix_iff_iUnion_euclidean_complementaryCone_eq_univ.trans
    (iUnion_complementaryCone_eq_univ_iff_sphere_subset _ _)

end NormedSphereCovering

end Complementarity

/-! ### Generic witnesses and the Ghorbal–Kozaily `3 × 3` `Q \ R₀` matrix -/

namespace Matrix

section GenericWitnesses

variable {ι : Type*} [Fintype ι]

/-- The identity matrix `(1 : Matrix ι ι ℝ)` is a Q-matrix. -/
theorem isQMatrix_one [DecidableEq ι] : (1 : Matrix ι ι ℝ).IsQMatrix :=
  isPMatrix_one.isQMatrix

/-- The identity matrix `(1 : Matrix ι ι ℝ)` is an R₀-matrix. -/
theorem isR0Matrix_one [DecidableEq ι] : (1 : Matrix ι ι ℝ).IsR0Matrix :=
  isPMatrix_one.isR0Matrix

/-- The negative identity matrix `(-1 : Matrix ι ι ℝ)` is an R₀-matrix on every finite index
type. -/
theorem isR0Matrix_neg_one [DecidableEq ι] : (-1 : Matrix ι ι ℝ).IsR0Matrix := by
  intro x hx
  rw [Complementarity.isLCPSolution_iff] at hx
  rcases hx with ⟨hx_nn, hneg_nn, -⟩
  ext i
  rw [Pi.zero_apply]
  have hi := hneg_nn i
  simp only [Pi.add_apply, Pi.zero_apply, add_zero, neg_mulVec, one_mulVec, Pi.neg_apply] at hi
  linarith [hx_nn i]

/-- On any nonempty finite index type, `(-1 : Matrix ι ι ℝ)` is not a Q-matrix (hence separates
`IsR0Matrix` from `IsQMatrix`). -/
theorem not_isQMatrix_neg_one [DecidableEq ι] [Nonempty ι] : ¬ (-1 : Matrix ι ι ℝ).IsQMatrix := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro hQ
  obtain ⟨x, hx⟩ := hQ fun _ ↦ -1
  rw [Complementarity.isLCPSolution_iff] at hx
  have hi := hx.2.1 i₀
  simp only [Pi.add_apply, neg_mulVec, one_mulVec, Pi.neg_apply] at hi
  linarith [hx.1 i₀]

/-- On any nonempty finite index type, the zero matrix `(0 : Matrix ι ι ℝ)` is not an R₀-matrix. -/
theorem not_isR0Matrix_zero [Nonempty ι] : ¬ (0 : Matrix ι ι ℝ).IsR0Matrix := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro hR0
  have hsol : Complementarity.IsLCPSolution (0 : Matrix ι ι ℝ) 0 (fun _ ↦ 1) := by
    rw [Complementarity.isLCPSolution_iff]; simp
  have h0 := congrFun (hR0 (fun _ ↦ 1) hsol) i₀
  norm_num at h0

/-- On any nonempty finite index type, the zero matrix `(0 : Matrix ι ι ℝ)` is not a Q-matrix. -/
theorem not_isQMatrix_zero [Nonempty ι] : ¬ (0 : Matrix ι ι ℝ).IsQMatrix := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro hQ
  obtain ⟨x, hx⟩ := hQ fun _ ↦ -1
  rw [Complementarity.isLCPSolution_iff] at hx
  have hi := hx.2.1 i₀
  simp only [Pi.add_apply, zero_mulVec, Pi.zero_apply, zero_add] at hi
  linarith

end GenericWitnesses

end Matrix

namespace Complementarity

open Matrix

section NondegeneracyWitnesses

/-- The standard orthant/negated-orthant pair `(e_i), (-e_i)` forms a non-degenerate pair on
`ι → ℝ` for every finite index type `ι`. -/
theorem isNondegeneratePair_single_neg_single {ι : Type*} [Finite ι] [DecidableEq ι] :
    IsNondegeneratePair (fun i : ι ↦ Pi.single i (1 : ℝ)) (fun i ↦ -Pi.single i (1 : ℝ)) := by
  let _ := Fintype.ofFinite ι
  intro b
  rw [isNondegenerateCone_iff, Fintype.linearIndependent_iff]
  intro g hg i
  have hi := congrFun hg i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  rw [Finset.sum_eq_single i] at hi
  · cases hb : b i <;> simpa [hb] using hi
  · intro j _ hji; cases hb : b j <;> simp [hb, Pi.single_eq_of_ne hji.symm]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

end NondegeneracyWitnesses

section GhorbalKozaily

/-- The **Ghorbal–Kozaily `3 × 3` matrix**, an explicit low-dimensional example of a Q-matrix that
is not an R₀-matrix and possesses two flat non-pointed complementary cones. -/
def ghorbalKozailyMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2, 1, -1], ![4, 0, -1], ![3, 0, -1]]

theorem ghorbalKozailyMatrix_def :
    ghorbalKozailyMatrix = Matrix.of ![![2, 1, -1], ![4, 0, -1], ![3, 0, -1]] := rfl

@[simp, grind =]
theorem ghorbalKozailyMatrix_apply (i j : Fin 3) :
    ghorbalKozailyMatrix i j = ![![(2 : ℝ), 1, -1], ![4, 0, -1], ![3, 0, -1]] i j := rfl

private lemma ghorbalKozailyMatrix_mulVec (z : Fin 3 → ℝ) :
    ghorbalKozailyMatrix *ᵥ z =
      ![2 * z 0 + z 1 - z 2, 4 * z 0 - z 2, 3 * z 0 - z 2] := by
  ext i
  simp only [mulVec, dotProduct, Fin.sum_univ_three, ghorbalKozailyMatrix_apply]
  fin_cases i
  · dsimp; ring
  · dsimp; ring
  · dsimp; simp only [cons_val, cons_val_zero, cons_val_one]; ring

/-- Every nonnegative ray `![0, t, 0]` (`0 ≤ t`) solves `LCP(ghorbalKozailyMatrix, 0)`. -/
theorem isLCPSolution_ghorbalKozailyMatrix_zero_ray {t : ℝ} (ht : 0 ≤ t) :
    IsLCPSolution ghorbalKozailyMatrix 0 ![0, t, 0] := by
  rw [isLCPSolution_iff, ghorbalKozailyMatrix_mulVec]
  exact ⟨fun i ↦ by fin_cases i <;> simp [ht],
    fun i ↦ by fin_cases i <;> simp [ht],
    fun i ↦ by fin_cases i <;> simp⟩

/-- `ghorbalKozailyMatrix` is not an R₀-matrix (and consequently not a P-matrix). -/
theorem not_isR0Matrix_ghorbalKozailyMatrix : ¬ ghorbalKozailyMatrix.IsR0Matrix := by
  intro hR0
  have h0 := congrFun (hR0 ![0, 1, 0] (isLCPSolution_ghorbalKozailyMatrix_zero_ray zero_le_one)) 1
  norm_num at h0

/-- For both `b = ![false, true, false]` (`⟨s₁, t₂, s₃⟩`) and `b = ![false, true, true]`
(`⟨s₁, t₂, t₃⟩`), the complementary cone of `ghorbalKozailyMatrix` is degenerate and non-pointed:
`Pi.single 0 1` lies in its lineality space, so `lineal ≠ ⊥` and `¬ IsNondegenerateCone`. -/
theorem lineal_complementaryCone_ghorbalKozailyMatrix_ne_bot (b₂ : Bool) :
    let s : Fin 3 → Fin 3 → ℝ := fun i ↦ Pi.single i 1
    let t : Fin 3 → Fin 3 → ℝ := fun i j ↦ -ghorbalKozailyMatrix j i
    let b : Fin 3 → Bool := ![false, true, b₂]
    Pi.single 0 (1 : ℝ) ∈ (complementaryCone s t b).lineal ∧
      (complementaryCone s t b).lineal ≠ ⊥ ∧
      ¬ IsNondegenerateCone s t b := by
  intro s t b
  have hmem_pos : Pi.single 0 (1 : ℝ) ∈ complementaryCone s t b := by
    have h0 := compGenerator_mem_complementaryCone s t b 0
    rwa [compGenerator_false s t (by simp [b])] at h0
  have ht1 : t 1 = -Pi.single 0 (1 : ℝ) := by ext j; fin_cases j <;> simp [t]
  have hmem_neg : -Pi.single 0 (1 : ℝ) ∈ complementaryCone s t b := by
    have h1 := compGenerator_mem_complementaryCone s t b 1
    rwa [compGenerator_true s t (by simp [b]), ht1] at h1
  have hlin : Pi.single 0 (1 : ℝ) ∈ (complementaryCone s t b).lineal :=
    PointedCone.mem_lineal.mpr ⟨hmem_pos, hmem_neg⟩
  have hne_bot : (complementaryCone s t b).lineal ≠ ⊥ := fun hbot ↦ by
    have h0 : Pi.single (M := fun _ : Fin 3 ↦ ℝ) 0 (1 : ℝ) = 0 := by
      rwa [hbot, Submodule.mem_bot] at hlin
    have := congrFun h0 0; norm_num at this
  exact ⟨hlin, hne_bot,
    fun hnd ↦ hne_bot (lineal_complementaryCone_eq_bot_of_isNondegenerateCone hnd)⟩

private lemma ghorbalKozaily_sol_000 {q : Fin 3 → ℝ} (h0 : 0 ≤ q 0) (h1 : 0 ≤ q 1)
    (h2 : 0 ≤ q 2) : IsLCPSolution ghorbalKozailyMatrix q ![0, 0, 0] := by
  rw [isLCPSolution_iff, ghorbalKozailyMatrix_mulVec]
  exact ⟨fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> simpa using ‹_›,
    fun i ↦ by fin_cases i <;> simp⟩

private lemma ghorbalKozaily_sol_100 {q : Fin 3 → ℝ} (h0 : q 0 ≤ 0) (h1 : 2 * q 0 ≤ q 1)
    (h2 : 3 * q 0 ≤ 2 * q 2) : IsLCPSolution ghorbalKozailyMatrix q ![-q 0 / 2, 0, 0] := by
  rw [isLCPSolution_iff, ghorbalKozailyMatrix_mulVec]
  exact ⟨fun i ↦ by fin_cases i <;> (dsimp; linarith),
    fun i ↦ by fin_cases i <;> (dsimp; linarith),
    fun i ↦ by fin_cases i <;> (dsimp; ring)⟩

private lemma ghorbalKozaily_sol_101 {q : Fin 3 → ℝ} (h0 : q 2 ≤ q 0)
    (h1 : 2 * q 2 ≤ q 0 + q 1) (h2 : 2 * q 2 ≤ 3 * q 0) :
    IsLCPSolution ghorbalKozailyMatrix q ![q 0 - q 2, 0, 3 * q 0 - 2 * q 2] := by
  rw [isLCPSolution_iff, ghorbalKozailyMatrix_mulVec]
  exact ⟨fun i ↦ by fin_cases i <;> (dsimp; linarith),
    fun i ↦ by fin_cases i <;> (dsimp; linarith),
    fun i ↦ by fin_cases i <;> (dsimp; ring)⟩

private lemma ghorbalKozaily_sol_111 {q : Fin 3 → ℝ} (h0 : q 1 ≤ q 2)
    (h1 : q 0 + q 1 ≤ 2 * q 2) (h2 : 3 * q 1 ≤ 4 * q 2) :
    IsLCPSolution ghorbalKozailyMatrix q
      ![-q 1 + q 2, -q 0 - q 1 + 2 * q 2, -3 * q 1 + 4 * q 2] := by
  rw [isLCPSolution_iff, ghorbalKozailyMatrix_mulVec]
  exact ⟨fun i ↦ by fin_cases i <;> (dsimp; linarith),
    fun i ↦ by fin_cases i <;> (dsimp; linarith),
    fun i ↦ by fin_cases i <;> (dsimp; ring)⟩

/-- **Ghorbal–Kozaily theorem**: `ghorbalKozailyMatrix` is a Q-matrix on `Fin 3 → ℝ`. -/
theorem isQMatrix_ghorbalKozailyMatrix : ghorbalKozailyMatrix.IsQMatrix := by
  intro q
  by_cases hnn : 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ 0 ≤ q 2
  · exact ⟨_, ghorbalKozaily_sol_000 hnn.1 hnn.2.1 hnn.2.2⟩
  by_cases h20 : 2 * q 0 ≤ q 1
  · by_cases hq0 : 0 ≤ q 0
    · have hq2 : q 2 < 0 := by
        by_contra hge; exact hnn ⟨hq0, by linarith, not_lt.mp hge⟩
      exact ⟨_, ghorbalKozaily_sol_101 (by linarith) (by linarith) (by linarith)⟩
    · by_cases h30 : 3 * q 0 ≤ 2 * q 2
      · exact ⟨_, ghorbalKozaily_sol_100 (by linarith) h20 h30⟩
      · exact ⟨_, ghorbalKozaily_sol_101 (by linarith) (by linarith) (by linarith)⟩
  · by_cases hsum : 2 * q 2 ≤ q 0 + q 1
    · have hq02 : q 2 ≤ q 0 := by
        by_contra hlt
        exact hnn ⟨by linarith, by linarith, by linarith⟩
      exact ⟨_, ghorbalKozaily_sol_101 hq02 hsum (by linarith)⟩
    · have hq1_neg : q 1 < 0 := by
        by_contra hge
        have hq1_nn : 0 ≤ q 1 := not_lt.mp hge
        exact hnn ⟨by linarith, hq1_nn, by linarith⟩
      exact ⟨_, ghorbalKozaily_sol_111 (by linarith) (by linarith) (by linarith)⟩

end GhorbalKozaily

end Complementarity
