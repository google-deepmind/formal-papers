module

public import PaperLib.Algebra.Polynomial.MonicQuarticPositivity
public import PaperLib.LinearAlgebra.StructuredTensor.Dominance

/-!
# Positive Semidefinite Congruence, Subtensor Transforms, and Quartic Criteria

Reusable positivity theory for positive semidefinite real cubic tensors
`CubicTensor m n ℝ` (building on `PaperLib.LinearAlgebra.StructuredTensor.Dominance`),
covering matrix congruence preservation, coordinate subtensors, reindexings, and sign-flip
transforms, order-`4` symmetric expansions in dimensions `2` and `3`, and exact quartic positive
(semi)definiteness criteria in dimension `2` and at zero diagonal entries.

## Main declarations

* Matrix and congruence positivity: `CubicTensor.isPosSemidef_ofMatrix_of_posSemidef`,
  `CubicTensor.IsPosSemidef.allModeMatrixProd`, `CubicTensor.isPosSemidef_allModeMatrixProd_iff`.
* Subtensors, permutations, and sign flips: `CubicTensor.subtensor`,
  `CubicTensor.subtensor₂`, `CubicTensor.reindex`, `CubicTensor.signFlip` (with `_def`, `_apply`,
  `IsSymmetric.*`, `homogForm_*`, `IsPosSemidef.*`, and `IsPosDef.*` APIs).
* Order-`4` expansions & general criteria: `CubicTensor.homogForm_four_two`,
  `CubicTensor.homogForm_four_three`,
  `CubicTensor.isPosDef_iff_eq_zero_of_homogForm_eq_zero_and_exists_pos`,
  `CubicTensor.IsSymmetric.eq_zero_and_nonneg_of_diag_eq_zero_of_isPosSemidef`.
* Order-`4`, dimension-`2` criterion:
  `CubicTensor.IsSymmetric.isPosSemidef_four_two_iff_isNonnegRealPoly`,
  `CubicTensor.IsSymmetric.isPosDef_four_two_iff_isPosRealPoly`,
  `CubicTensor.isPosSemidef_four_two_iff`, `CubicTensor.isPosDef_four_two_iff`,
  `CubicTensor.isPosSemidef_four_two_iff_of_abs_le_one`,
  `CubicTensor.isPosDef_four_two_iff_of_abs_le_one`.
* Concrete `CubicTensor 4 2 ℝ` and sharpness witnesses: `CubicTensor.symmQuarticTwo`,
  `CubicTensor.psdNotPdQuarticWitness`, `CubicTensor.pdDiscZeroQuarticWitness`,
  `CubicTensor.zeroDiagQuarticWitness`, `CubicTensor.zeroDiagNonPsdWitness`, and sharpness
  theorems for symmetry separation, dimension `0`, and odd order.

## References

* Li Ye, Yisheng Song, *Positive Definiteness of $4$th Order $3$-Dimensional Symmetric Tensors
  with entries $-1$, $0$, $1$*, arXiv:2503.03127 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace CubicTensor

/-! ### Private algebraic and combinatorial helpers -/

private lemma exists_coord_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∃ i : Fin n, x i ≠ 0 := by
  by_contra h; push Not at h; exact hx (funext h)

private def fin4FunEquiv (n : ℕ) : (Fin 4 → Fin n) ≃ Fin n × Fin n × Fin n × Fin n where
  toFun idx := (idx 0, idx 1, idx 2, idx 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv idx := funext fun k ↦ by fin_cases k <;> rfl
  right_inv _ := rfl

private def tupleToFin4 {n : ℕ} (p : Fin n × Fin n × Fin n × Fin n) : Fin 4 → Fin n :=
  ![p.1, p.2.1, p.2.2.1, p.2.2.2]

private def cswap01 {n : ℕ} (p : Fin n × Fin n × Fin n × Fin n) :
    Fin n × Fin n × Fin n × Fin n :=
  if p.2.1 < p.1 then (p.2.1, p.1, p.2.2.1, p.2.2.2) else p

private def cswap23 {n : ℕ} (p : Fin n × Fin n × Fin n × Fin n) :
    Fin n × Fin n × Fin n × Fin n :=
  if p.2.2.2 < p.2.2.1 then (p.1, p.2.1, p.2.2.2, p.2.2.1) else p

private def cswap02 {n : ℕ} (p : Fin n × Fin n × Fin n × Fin n) :
    Fin n × Fin n × Fin n × Fin n :=
  if p.2.2.1 < p.1 then (p.2.2.1, p.2.1, p.1, p.2.2.2) else p

private def cswap13 {n : ℕ} (p : Fin n × Fin n × Fin n × Fin n) :
    Fin n × Fin n × Fin n × Fin n :=
  if p.2.2.2 < p.2.1 then (p.1, p.2.2.2, p.2.2.1, p.2.1) else p

private def cswap12 {n : ℕ} (p : Fin n × Fin n × Fin n × Fin n) :
    Fin n × Fin n × Fin n × Fin n :=
  if p.2.2.1 < p.2.1 then (p.1, p.2.2.1, p.2.1, p.2.2.2) else p

private def sort4Tuple {n : ℕ} (p : Fin n × Fin n × Fin n × Fin n) :
    Fin n × Fin n × Fin n × Fin n :=
  cswap12 (cswap13 (cswap02 (cswap23 (cswap01 p))))

private lemma isSymmetric_swap_tuple {n : ℕ} {R : Type*} {A : CubicTensor 4 n R}
    (hA : A.IsSymmetric) (u v : Fin 4) (idx : Fin 4 → Fin n) (jdx : Fin 4 → Fin n)
    (h : idx ∘ Equiv.swap u v = jdx) : A jdx = A idx := by
  rw [← h]; exact hA (Equiv.swap u v) idx

private lemma isSymmetric_cswap01 {n : ℕ} {R : Type*} {A : CubicTensor 4 n R}
    (hA : A.IsSymmetric) (p : Fin n × Fin n × Fin n × Fin n) :
    A (tupleToFin4 (cswap01 p)) = A (tupleToFin4 p) := by
  dsimp only [cswap01, tupleToFin4]; split_ifs
  · exact isSymmetric_swap_tuple hA 0 1 _ _ (funext fun k ↦ by fin_cases k <;> rfl)
  · rfl

private lemma isSymmetric_cswap23 {n : ℕ} {R : Type*} {A : CubicTensor 4 n R}
    (hA : A.IsSymmetric) (p : Fin n × Fin n × Fin n × Fin n) :
    A (tupleToFin4 (cswap23 p)) = A (tupleToFin4 p) := by
  dsimp only [cswap23, tupleToFin4]; split_ifs
  · exact isSymmetric_swap_tuple hA 2 3 _ _ (funext fun k ↦ by fin_cases k <;> rfl)
  · rfl

private lemma isSymmetric_cswap02 {n : ℕ} {R : Type*} {A : CubicTensor 4 n R}
    (hA : A.IsSymmetric) (p : Fin n × Fin n × Fin n × Fin n) :
    A (tupleToFin4 (cswap02 p)) = A (tupleToFin4 p) := by
  dsimp only [cswap02, tupleToFin4]; split_ifs
  · exact isSymmetric_swap_tuple hA 0 2 _ _ (funext fun k ↦ by fin_cases k <;> rfl)
  · rfl

private lemma isSymmetric_cswap13 {n : ℕ} {R : Type*} {A : CubicTensor 4 n R}
    (hA : A.IsSymmetric) (p : Fin n × Fin n × Fin n × Fin n) :
    A (tupleToFin4 (cswap13 p)) = A (tupleToFin4 p) := by
  dsimp only [cswap13, tupleToFin4]; split_ifs
  · exact isSymmetric_swap_tuple hA 1 3 _ _ (funext fun k ↦ by fin_cases k <;> rfl)
  · rfl

private lemma isSymmetric_cswap12 {n : ℕ} {R : Type*} {A : CubicTensor 4 n R}
    (hA : A.IsSymmetric) (p : Fin n × Fin n × Fin n × Fin n) :
    A (tupleToFin4 (cswap12 p)) = A (tupleToFin4 p) := by
  dsimp only [cswap12, tupleToFin4]; split_ifs
  · exact isSymmetric_swap_tuple hA 1 2 _ _ (funext fun k ↦ by fin_cases k <;> rfl)
  · rfl

private lemma isSymmetric_sort4Tuple {n : ℕ} {R : Type*} {A : CubicTensor 4 n R}
    (hA : A.IsSymmetric) (p : Fin n × Fin n × Fin n × Fin n) :
    A (tupleToFin4 (sort4Tuple p)) = A (tupleToFin4 p) := by
  dsimp only [sort4Tuple]
  rw [isSymmetric_cswap12 hA, isSymmetric_cswap13 hA, isSymmetric_cswap02 hA,
    isSymmetric_cswap23 hA, isSymmetric_cswap01 hA]

private lemma homogForm_four_eq_sum_sort4 {n : ℕ} {R : Type*} [CommSemiring R]
    {A : CubicTensor 4 n R} (hA : A.IsSymmetric) (x : Fin n → R) :
    A.homogForm x =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        A (tupleToFin4 (sort4Tuple (i, j, k, l))) * (x i * x j * x k * x l) := by
  rw [homogForm_def, ← Equiv.sum_comp (fin4FunEquiv n).symm, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have heq : (fin4FunEquiv n).symm (i, j, k, l) = tupleToFin4 (i, j, k, l) := rfl
  rw [heq, ← isSymmetric_sort4Tuple hA (i, j, k, l)]
  dsimp only [tupleToFin4]
  rw [Fin.prod_univ_four]
  simp [mul_assoc]

/-! ### Section 1: Matrix and congruence positivity lemmas -/

section PosSemidef
variable {m n : ℕ}

/-- Every positive semidefinite real matrix yields a positive semidefinite order-2 cubic
tensor. -/
theorem isPosSemidef_ofMatrix_of_posSemidef {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) : (ofMatrix M).IsPosSemidef := by
  rw [isPosSemidef_two_iff_forall_dotProduct_mulVec_nonneg, toMatrix_ofMatrix]
  exact fun x ↦ by simpa using hM.dotProduct_mulVec_nonneg x

/-- All-mode matrix congruence preserves positive semidefiniteness for any matrix `B`. -/
theorem IsPosSemidef.allModeMatrixProd {A : CubicTensor m n ℝ} (hA : A.IsPosSemidef)
    (B : Matrix (Fin n) (Fin n) ℝ) : (A.allModeMatrixProd B).IsPosSemidef := fun x ↦ by
  rw [homogForm_allModeMatrixProd]; exact hA (Bᵀ *ᵥ x)

/-- Invertible all-mode congruence preserves and reflects positive semidefiniteness. -/
theorem isPosSemidef_allModeMatrixProd_iff {A : CubicTensor m n ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.det ≠ 0) :
    (A.allModeMatrixProd B).IsPosSemidef ↔ A.IsPosSemidef := by
  refine ⟨fun h y ↦ ?_, fun h ↦ h.allModeMatrixProd B⟩
  have hBt_det : Bᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  let x : Fin n → ℝ := Bᵀ⁻¹ *ᵥ y
  have hBtx : Bᵀ *ᵥ x = y := by
    simp only [x, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hBt_det), Matrix.one_mulVec]
  have hnn := h x; rwa [homogForm_allModeMatrixProd, hBtx] at hnn

end PosSemidef

/-! ### Section 2: Subtensors, coordinate permutations, and sign flips -/

section SubtensorDefs
variable {m n k : ℕ} {R : Type*}

/-- Coordinate subtensor obtained by pulling back `A` along `f : Fin k → Fin n`. -/
def subtensor (A : CubicTensor m n R) (f : Fin k → Fin n) : CubicTensor m k R :=
  fun idx ↦ A (f ∘ idx)

theorem subtensor_def (A : CubicTensor m n R) (f : Fin k → Fin n) :
    A.subtensor f = fun idx ↦ A (f ∘ idx) := rfl

@[simp, grind =] theorem subtensor_apply (A : CubicTensor m n R) (f : Fin k → Fin n)
    (idx : Fin m → Fin k) : A.subtensor f idx = A (f ∘ idx) := rfl

/-- Pulling back along any coordinate map preserves tensor symmetry. -/
theorem IsSymmetric.subtensor {A : CubicTensor m n R} (hA : A.IsSymmetric)
    (f : Fin k → Fin n) : (A.subtensor f).IsSymmetric := fun π idx ↦ by
  rw [subtensor_apply, subtensor_apply, ← Function.comp_assoc]; exact hA π (f ∘ idx)

/-- Two-dimensional coordinate subtensor obtained by restricting to indices `i` and `j`. -/
def subtensor₂ (A : CubicTensor m n R) (i j : Fin n) : CubicTensor m 2 R :=
  A.subtensor ![i, j]

theorem subtensor₂_def (A : CubicTensor m n R) (i j : Fin n) :
    A.subtensor₂ i j = A.subtensor ![i, j] := rfl

@[simp, grind =] theorem subtensor₂_apply (A : CubicTensor m n R) (i j : Fin n)
    (idx : Fin m → Fin 2) : A.subtensor₂ i j idx = A (![i, j] ∘ idx) := rfl

/-- Restriction to a two-coordinate subtensor preserves tensor symmetry. -/
theorem IsSymmetric.subtensor₂ {A : CubicTensor m n R} (hA : A.IsSymmetric) (i j : Fin n) :
    (A.subtensor₂ i j).IsSymmetric := hA.subtensor ![i, j]

/-- Simultaneous coordinate permutation `A (σ ∘ idx)` by `σ : Equiv.Perm (Fin n)`. -/
def reindex (A : CubicTensor m n R) (σ : Equiv.Perm (Fin n)) : CubicTensor m n R :=
  fun idx ↦ A (σ ∘ idx)

theorem reindex_def (A : CubicTensor m n R) (σ : Equiv.Perm (Fin n)) :
    A.reindex σ = fun idx ↦ A (σ ∘ idx) := rfl

@[simp, grind =] theorem reindex_apply (A : CubicTensor m n R) (σ : Equiv.Perm (Fin n))
    (idx : Fin m → Fin n) : A.reindex σ idx = A (σ ∘ idx) := rfl

/-- Coordinate reindexing preserves tensor symmetry. -/
theorem IsSymmetric.reindex {A : CubicTensor m n R} (hA : A.IsSymmetric)
    (σ : Equiv.Perm (Fin n)) : (A.reindex σ).IsSymmetric := fun π idx ↦ by
  rw [reindex_apply, reindex_apply, ← Function.comp_assoc]; exact hA π (σ ∘ idx)

/-- Coordinate reindexing preserves and reflects tensor symmetry. -/
theorem isSymmetric_reindex_iff (A : CubicTensor m n R) (σ : Equiv.Perm (Fin n)) :
    (A.reindex σ).IsSymmetric ↔ A.IsSymmetric :=
  ⟨fun h π idx ↦ by
    have h' := h π (σ.symm ∘ idx)
    simpa [reindex_apply, Function.comp_def] using h', fun h ↦ h.reindex σ⟩

end SubtensorDefs

section SubtensorAlg
variable {m n k : ℕ} {R : Type*} [CommSemiring R]

/-- Homogeneous form of a general coordinate pullback `A.subtensor f` as a fiberwise sum. -/
theorem homogForm_subtensor_eq_sum (A : CubicTensor m n R) (f : Fin k → Fin n) (y : Fin k → R) :
    (A.subtensor f).homogForm y =
      A.homogForm fun i ↦ ∑ j : Fin k, if f j = i then y j else 0 := by
  classical
  rw [homogForm_def, homogForm_def]
  have hprod (idx : Fin m → Fin n) :
      ∏ l : Fin m, (∑ j : Fin k, if f j = idx l then y j else 0) =
        ∑ jdx : Fin m → Fin k, if f ∘ jdx = idx then ∏ l : Fin m, y (jdx l) else 0 := by
    rw [show (∏ l : Fin m, ∑ j : Fin k, if f j = idx l then y j else 0) =
        ∑ jdx : Fin m → Fin k, ∏ l : Fin m, if f (jdx l) = idx l then y (jdx l) else 0 by
      simpa [Fintype.piFinset_univ] using
        Fintype.prod_sum fun (l : Fin m) (j : Fin k) ↦ if f j = idx l then y j else 0]
    refine Finset.sum_congr rfl fun jdx _ ↦ ?_
    split_ifs with h
    · exact Finset.prod_congr rfl fun l _ ↦ by
        have hl : f (jdx l) = idx l := congrFun h l
        simp [hl]
    · have ⟨l, hl⟩ : ∃ l : Fin m, f (jdx l) ≠ idx l := by
        by_contra hall; push Not at hall; exact h (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])
  simp_rw [hprod, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun jdx _ ↦ ?_
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ (f ∘ jdx)]
  simp [subtensor_apply]

/-- Homogeneous form of `A.subtensor f` for injective `f` via zero extension
`Function.extend f y 0`. -/
theorem homogForm_subtensor (A : CubicTensor m n R) {f : Fin k → Fin n}
    (hf : Function.Injective f) (y : Fin k → R) :
    (A.subtensor f).homogForm y = A.homogForm (Function.extend f y 0) := by
  rw [homogForm_subtensor_eq_sum]; congr 1; funext i
  by_cases hi : ∃ j : Fin k, f j = i
  · rcases hi with ⟨j, rfl⟩
    rw [hf.extend_apply y 0 j, Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [hf.ne hlj]
    · intro h; exact absurd (Finset.mem_univ j) h
  · rw [Function.extend_apply' (f := f) y 0 i hi]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : f j ≠ i := fun e ↦ hi ⟨j, e⟩
    simp [hj]

/-- Homogeneous form of a coordinate permutation `A.reindex σ`. -/
theorem homogForm_reindex (A : CubicTensor m n R) (σ : Equiv.Perm (Fin n)) (x : Fin n → R) :
    (A.reindex σ).homogForm x = A.homogForm (x ∘ σ.symm) := by
  let e : (Fin m → Fin n) ≃ (Fin m → Fin n) :=
    ⟨(σ ∘ ·), (σ.symm ∘ ·), fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  rw [homogForm_def, homogForm_def, ← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  dsimp [e, reindex]
  have hcomp : σ ∘ (σ.symm ∘ idx) = idx := funext fun k ↦ by simp
  rw [hcomp]

/-- Coordinatewise diagonal sign-flip / scaling transform `A ×_0 diag(s) ×_1 ⋯ ×_{m-1} diag(s)`. -/
def signFlip (A : CubicTensor m n R) (s : Fin n → R) : CubicTensor m n R :=
  A.allModeMatrixProd (Matrix.diagonal s)

theorem signFlip_def (A : CubicTensor m n R) (s : Fin n → R) :
    A.signFlip s = A.allModeMatrixProd (Matrix.diagonal s) := rfl

@[simp, grind =] theorem signFlip_apply (A : CubicTensor m n R) (s : Fin n → R)
    (idx : Fin m → Fin n) : A.signFlip s idx = A idx * ∏ k : Fin m, s (idx k) := by
  rw [signFlip_def, allModeMatrixProd_apply, Finset.sum_eq_single idx]
  · simp
  · intro jdx _ hne
    have ⟨k, hk⟩ : ∃ k : Fin m, idx k ≠ jdx k := by
      by_contra hall; push Not at hall; exact hne (funext fun k ↦ (hall k).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk]), mul_zero]
  · intro h; exact absurd (Finset.mem_univ idx) h

/-- Diagonal sign-flip / scaling preserves tensor symmetry. -/
theorem IsSymmetric.signFlip {A : CubicTensor m n R} (hA : A.IsSymmetric) (s : Fin n → R) :
    (A.signFlip s).IsSymmetric := hA.allModeMatrixProd (Matrix.diagonal s)

/-- Homogeneous form of `A.signFlip s` scales coordinates by `s`. -/
theorem homogForm_signFlip (A : CubicTensor m n R) (s x : Fin n → R) :
    (A.signFlip s).homogForm x = A.homogForm fun i ↦ s i * x i := by
  rw [signFlip_def, homogForm_allModeMatrixProd, Matrix.diagonal_transpose]
  congr 1; funext i; simp [Matrix.mulVec_diagonal]

end SubtensorAlg

section SubtensorPositivity
variable {m n k : ℕ}

/-- Every coordinate pullback of a positive semidefinite cubic tensor is positive semidefinite. -/
theorem IsPosSemidef.subtensor {A : CubicTensor m n ℝ} (hA : A.IsPosSemidef)
    (f : Fin k → Fin n) : (A.subtensor f).IsPosSemidef := fun y ↦ by
  rw [homogForm_subtensor_eq_sum]; exact hA _

/-- Pulling back a positive definite cubic tensor along an injective map is positive definite. -/
theorem IsPosDef.subtensor {A : CubicTensor m n ℝ} (hA : A.IsPosDef) {f : Fin k → Fin n}
    (hf : Function.Injective f) : (A.subtensor f).IsPosDef := fun y hy ↦ by
  rw [homogForm_subtensor A hf y]
  obtain ⟨j, hj⟩ := exists_coord_ne_zero hy
  exact hA _ fun e ↦ hj (by simpa [hf.extend_apply] using congrFun e (f j))

/-- Every 2D coordinate subtensor of a positive semidefinite tensor is positive semidefinite. -/
theorem IsPosSemidef.subtensor₂ {A : CubicTensor m n ℝ} (hA : A.IsPosSemidef) (i j : Fin n) :
    (A.subtensor₂ i j).IsPosSemidef := hA.subtensor ![i, j]

/-- Restricting a positive definite tensor to two distinct coordinates `i ≠ j` is positive
definite. -/
theorem IsPosDef.subtensor₂ {A : CubicTensor m n ℝ} (hA : A.IsPosDef) {i j : Fin n}
    (hij : i ≠ j) : (A.subtensor₂ i j).IsPosDef :=
  hA.subtensor fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all

/-- Coordinate permutations preserve and reflect positive semidefiniteness. -/
theorem isPosSemidef_reindex_iff (A : CubicTensor m n ℝ) (σ : Equiv.Perm (Fin n)) :
    (A.reindex σ).IsPosSemidef ↔ A.IsPosSemidef := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have h' := h (x ∘ σ); rw [homogForm_reindex] at h'
    simpa [Function.comp_def] using h'
  · rw [homogForm_reindex]; exact h (x ∘ σ.symm)

/-- Coordinate permutations preserve and reflect positive definiteness. -/
theorem isPosDef_reindex_iff (A : CubicTensor m n ℝ) (σ : Equiv.Perm (Fin n)) :
    (A.reindex σ).IsPosDef ↔ A.IsPosDef := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hne : x ∘ σ ≠ 0 := fun e ↦ hx (funext fun i ↦ by simpa using congrFun e (σ.symm i))
    have h' := h (x ∘ σ) hne; rw [homogForm_reindex] at h'
    simpa [Function.comp_def] using h'
  · have hne : x ∘ σ.symm ≠ 0 := fun e ↦ hx (funext fun i ↦ by simpa using congrFun e (σ i))
    rw [homogForm_reindex]; exact h (x ∘ σ.symm) hne

/-- Diagonal scaling / sign flips preserve positive semidefiniteness. -/
theorem IsPosSemidef.signFlip {A : CubicTensor m n ℝ} (hA : A.IsPosSemidef) (s : Fin n → ℝ) :
    (A.signFlip s).IsPosSemidef := fun x ↦ by
  rw [homogForm_signFlip]; exact hA _

/-- Nonzero diagonal scaling / sign flips preserve and reflect positive semidefiniteness. -/
theorem isPosSemidef_signFlip_iff {A : CubicTensor m n ℝ} {s : Fin n → ℝ}
    (hs : ∀ i : Fin n, s i ≠ 0) : (A.signFlip s).IsPosSemidef ↔ A.IsPosSemidef := by
  rw [signFlip_def]
  exact isPosSemidef_allModeMatrixProd_iff
    (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hs i)

/-- Nonzero diagonal scaling / sign flips preserve and reflect positive definiteness. -/
theorem isPosDef_signFlip_iff {A : CubicTensor m n ℝ} {s : Fin n → ℝ}
    (hs : ∀ i : Fin n, s i ≠ 0) : (A.signFlip s).IsPosDef ↔ A.IsPosDef := by
  rw [signFlip_def]
  exact isPosDef_allModeMatrixProd_iff
    (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hs i)

end SubtensorPositivity

/-! ### Section 3: Order-4 symmetric expansions and general positivity criteria -/

section QuarticGeneral

/-- Explicit 5-term symmetric homogeneous quartic expansion in dimension `2`. -/
theorem homogForm_four_two {R : Type*} [CommSemiring R] {A : CubicTensor 4 2 R}
    (hA : A.IsSymmetric) (x : Fin 2 → R) :
    A.homogForm x =
      A ![0, 0, 0, 0] * x 0 ^ 4 + 4 * A ![0, 0, 0, 1] * x 0 ^ 3 * x 1 +
        6 * A ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + 4 * A ![0, 1, 1, 1] * x 0 * x 1 ^ 3 +
        A ![1, 1, 1, 1] * x 1 ^ 4 := by
  rw [homogForm_four_eq_sum_sort4 hA x]
  simp only [Fin.sum_univ_two, sort4Tuple, cswap12, cswap13, cswap02, cswap23, cswap01,
    tupleToFin4]
  norm_num
  ring

/-- Explicit 15-term symmetric homogeneous quartic expansion in dimension `3`. -/
theorem homogForm_four_three {R : Type*} [CommSemiring R] {A : CubicTensor 4 3 R}
    (hA : A.IsSymmetric) (x : Fin 3 → R) :
    A.homogForm x =
      A ![0, 0, 0, 0] * x 0 ^ 4 + A ![1, 1, 1, 1] * x 1 ^ 4 + A ![2, 2, 2, 2] * x 2 ^ 4 +
        4 * A ![0, 0, 0, 1] * x 0 ^ 3 * x 1 + 4 * A ![0, 0, 0, 2] * x 0 ^ 3 * x 2 +
        4 * A ![0, 1, 1, 1] * x 0 * x 1 ^ 3 + 4 * A ![1, 1, 1, 2] * x 1 ^ 3 * x 2 +
        4 * A ![0, 2, 2, 2] * x 0 * x 2 ^ 3 + 4 * A ![1, 2, 2, 2] * x 1 * x 2 ^ 3 +
        6 * A ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 + 6 * A ![0, 0, 2, 2] * x 0 ^ 2 * x 2 ^ 2 +
        6 * A ![1, 1, 2, 2] * x 1 ^ 2 * x 2 ^ 2 +
        12 * A ![0, 0, 1, 2] * x 0 ^ 2 * x 1 * x 2 +
        12 * A ![0, 1, 1, 2] * x 0 * x 1 ^ 2 * x 2 +
        12 * A ![0, 1, 2, 2] * x 0 * x 1 * x 2 ^ 2 := by
  rw [homogForm_four_eq_sum_sort4 hA x]
  simp only [Fin.sum_univ_three, sort4Tuple, cswap12, cswap13, cswap02, cswap23, cswap01,
    tupleToFin4]
  norm_num
  ring

/-- Sign-definiteness criterion for even-order real cubic tensors (`Even m`, `0 < m`, `0 < n`):
`A` is positive definite if and only if `0` is the sole zero of `A.homogForm` and `A.homogForm`
attains at least one strictly positive value. -/
theorem isPosDef_iff_eq_zero_of_homogForm_eq_zero_and_exists_pos {m n : ℕ}
    (he : Even m) (hm : 0 < m) (hn : 0 < n) (A : CubicTensor m n ℝ) :
    A.IsPosDef ↔
      (∀ x : Fin n → ℝ, A.homogForm x = 0 → x = 0) ∧ ∃ y : Fin n → ℝ, 0 < A.homogForm y := by
  constructor
  · intro hpd
    refine ⟨fun x hx ↦ ?_, Pi.single ⟨0, hn⟩ 1, hpd _ fun e ↦ by
      have h0 := congrFun e ⟨0, hn⟩; simp at h0⟩
    by_contra hne
    exact (hpd x hne).ne' hx
  · rintro ⟨hzero, y, hy⟩ z hz
    by_contra hle; push Not at hle
    have hlt : A.homogForm z < 0 := lt_of_le_of_ne hle fun heq ↦ hz (hzero z heq)
    have hy0 : y ≠ 0 := fun e ↦ by subst e; rw [homogForm_zero hm A] at hy; exact lt_irrefl 0 hy
    by_cases hline : ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • z + t • y = 0
    · rcases hline with ⟨t, ⟨ht0, ht1⟩, hcomb⟩
      have ht_lt : t < 1 := lt_of_le_of_ne ht1 fun e ↦ hy0 (by simpa [e] using hcomb)
      have h1mt : 1 - t ≠ 0 := sub_ne_zero.mpr ht_lt.ne'
      have hz_eq : z = (-(t / (1 - t))) • y := by
        funext i
        have hi := congrFun hcomb i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        field_simp [h1mt]; linarith
      have hnn : 0 ≤ A.homogForm z := by
        rw [hz_eq, homogForm_smul]
        exact mul_nonneg (he.pow_nonneg _) hy.le
      exact hlt.not_ge hnn
    · let g : ℝ → ℝ := fun t ↦ A.homogForm ((1 - t) • z + t • y)
      have hg : Continuous g :=
        (continuous_homogForm A).comp
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const))
      have hg0 : g 0 = A.homogForm z := by simp [g]
      have hg1 : g 1 = A.homogForm y := by simp [g]
      obtain ⟨t, htmem, hgt⟩ :=
        intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg.continuousOn
          (by rw [hg0, hg1]; exact ⟨hlt.le, hy.le⟩)
      exact hline ⟨t, htmem, hzero _ hgt⟩

/-- Zero-diagonal necessary condition for order-`4` symmetric positive semidefinite tensors: if
`A (fun _ ↦ i) = 0`, then `A ![i, i, i, j] = 0` and `0 ≤ A ![i, i, j, j]`. -/
theorem IsSymmetric.eq_zero_and_nonneg_of_diag_eq_zero_of_isPosSemidef {n : ℕ}
    {A : CubicTensor 4 n ℝ} (hsym : A.IsSymmetric) (hpsd : A.IsPosSemidef) {i j : Fin n}
    (hdiag : A (fun _ ↦ i) = 0) : A ![i, i, i, j] = 0 ∧ 0 ≤ A ![i, i, j, j] := by
  let B : CubicTensor 4 2 ℝ := A.subtensor₂ i j
  have hBsym : B.IsSymmetric := hsym.subtensor₂ i j
  have hBpsd : B.IsPosSemidef := hpsd.subtensor₂ i j
  set a : ℝ := A ![i, i, i, j]
  set b : ℝ := A ![i, i, j, j]
  set c : ℝ := A ![i, j, j, j]
  set d : ℝ := A ![j, j, j, j]
  have hB0 : B ![0, 0, 0, 0] = 0 := by
    rw [show B ![0, 0, 0, 0] = A (fun _ ↦ i) from
      congrArg A (funext fun k ↦ by fin_cases k <;> rfl)]
    exact hdiag
  have hB1 : B ![0, 0, 0, 1] = a := congrArg A (funext fun k ↦ by fin_cases k <;> rfl)
  have hB2 : B ![0, 0, 1, 1] = b := congrArg A (funext fun k ↦ by fin_cases k <;> rfl)
  have hB3 : B ![0, 1, 1, 1] = c := congrArg A (funext fun k ↦ by fin_cases k <;> rfl)
  have hB4 : B ![1, 1, 1, 1] = d := congrArg A (funext fun k ↦ by fin_cases k <;> rfl)
  have hpoly (t : ℝ) : 0 ≤ 4 * a * t ^ 3 + 6 * b * t ^ 2 + 4 * c * t + d := by
    have ht := hBpsd ![t, 1]
    rw [homogForm_four_two hBsym ![t, 1], hB0, hB1, hB2, hB3, hB4] at ht
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, zero_mul, zero_add]
      using ht
  have ha0 : a = 0 := by
    by_contra hne
    let K : ℝ := (6 * |b| + 4 * |c| + |d| + 1) / (4 * |a|) + 1
    have ha_pos : 0 < |a| := abs_pos.mpr hne
    have hK_ge : 1 ≤ K := by
      have : 0 ≤ (6 * |b| + 4 * |c| + |d| + 1) / (4 * |a|) := by positivity
      linarith
    have hKa : 6 * |b| + 4 * |c| + |d| + 1 ≤ 4 * |a| * K := by
      have hK_eq : 4 * |a| * K = 6 * |b| + 4 * |c| + |d| + 1 + 4 * |a| := by
        simp only [K]; field_simp [ha_pos.ne']
      linarith
    let s : ℝ := if 0 < a then -K else K
    have hs_cub : 4 * a * s ^ 3 = -(4 * |a| * K) * K ^ 2 := by
      by_cases ha : 0 < a
      · simp only [s, ha, ↓reduceIte, abs_of_pos ha]; ring
      · have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha) hne
        simp only [s, ha, ↓reduceIte, abs_of_neg ha_neg]; ring
    have hs_sq : 6 * b * s ^ 2 ≤ 6 * |b| * K ^ 2 := by
      have hs2 : s ^ 2 = K ^ 2 := by by_cases ha : 0 < a <;> simp [s, ha]
      rw [hs2]; exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self b]) (sq_nonneg K)
    have hs_lin : 4 * c * s ≤ 4 * |c| * K ^ 2 := by
      have h1 : 4 * c * s ≤ 4 * |c| * |s| := by
        calc 4 * c * s ≤ |4 * c * s| := le_abs_self _
          _ = 4 * |c| * |s| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have h2 : |s| = K := by
        have hK0 : 0 ≤ K := by linarith
        by_cases ha : 0 < a <;> simp [s, ha, abs_of_nonneg hK0]
      have h3 : K ≤ K ^ 2 := by nlinarith
      rw [h2] at h1; exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    have hs_const : d ≤ |d| * K ^ 2 := by
      have h1 : 1 ≤ K ^ 2 := by nlinarith
      exact (le_abs_self d).trans (le_mul_of_one_le_right (abs_nonneg d) h1)
    have hneg : 4 * a * s ^ 3 + 6 * b * s ^ 2 + 4 * c * s + d ≤ -K ^ 2 := by
      nlinarith [sq_nonneg K]
    have hK2 : 0 < K ^ 2 := by positivity
    linarith [hpoly s]
  refine ⟨ha0, ?_⟩
  by_contra hblt; push Not at hblt
  let t : ℝ := (4 * |c| + |d| + 1) / (6 * (-b)) + 1
  have hnb : 0 < -b := neg_pos.mpr hblt
  have ht_ge : 1 ≤ t := by
    have : 0 ≤ (4 * |c| + |d| + 1) / (6 * (-b)) := by positivity
    linarith
  have htb : 4 * |c| + |d| + 1 ≤ 6 * (-b) * t := by
    have ht_eq : 6 * (-b) * t = 4 * |c| + |d| + 1 + 6 * (-b) := by
      simp only [t]; field_simp [hblt.ne]; ring
    linarith
  have ht_lin : 4 * c * t ≤ 4 * |c| * t :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) (by linarith)
  have ht_const : d ≤ |d| * t := (le_abs_self d).trans (le_mul_of_one_le_right (abs_nonneg d) ht_ge)
  have hpt := hpoly t
  rw [ha0, mul_zero, zero_mul, zero_add] at hpt
  nlinarith

end QuarticGeneral

/-! ### Section 4: Order-4, dimension-2 positive (semi)definiteness criterion -/

section QuarticTwoDim

private lemma homogForm_four_two_eval_one {A : CubicTensor 4 2 ℝ} (hA : A.IsSymmetric)
    (h0 : A ![0, 0, 0, 0] = 1) (h1 : A ![1, 1, 1, 1] = 1) (t : ℝ) :
    A.homogForm ![t, 1] =
      (Polynomial.unitQuarticPoly
        (A ![0, 0, 0, 1]) (A ![0, 0, 1, 1]) (A ![0, 1, 1, 1])).eval t := by
  rw [homogForm_four_two hA, h0, h1, Polynomial.eval_unitQuarticPoly]
  simp

private lemma homogForm_four_two_div {A : CubicTensor 4 2 ℝ} (hA : A.IsSymmetric)
    (h0 : A ![0, 0, 0, 0] = 1) (h1 : A ![1, 1, 1, 1] = 1) {x : Fin 2 → ℝ} (hx1 : x 1 ≠ 0) :
    A.homogForm x =
      x 1 ^ 4 * (Polynomial.unitQuarticPoly
        (A ![0, 0, 0, 1]) (A ![0, 0, 1, 1]) (A ![0, 1, 1, 1])).eval (x 0 / x 1) := by
  have hx_eq : x = x 1 • ![x 0 / x 1, 1] := by
    funext k; fin_cases k
    · simp [mul_div_cancel₀ _ hx1]
    · simp
  conv_lhs => rw [hx_eq, homogForm_smul, homogForm_four_two_eval_one hA h0 h1]

/-- Reduction of order-`4`, dimension-`2` positive semidefiniteness (with unit diagonal entries)
to pointwise non-negativity of `Polynomial.unitQuarticPoly`. -/
theorem IsSymmetric.isPosSemidef_four_two_iff_isNonnegRealPoly {A : CubicTensor 4 2 ℝ}
    (hsym : A.IsSymmetric) (h0 : A ![0, 0, 0, 0] = 1) (h1 : A ![1, 1, 1, 1] = 1) :
    A.IsPosSemidef ↔
      (Polynomial.unitQuarticPoly
        (A ![0, 0, 0, 1]) (A ![0, 0, 1, 1]) (A ![0, 1, 1, 1])).IsNonnegRealPoly := by
  rw [isPosSemidef_iff, Polynomial.isNonnegRealPoly_iff]
  refine ⟨fun h t ↦ by rw [← homogForm_four_two_eval_one hsym h0 h1 t]; exact h ![t, 1],
    fun h x ↦ ?_⟩
  by_cases hx1 : x 1 = 0
  · rw [homogForm_four_two hsym, h0, hx1]; norm_num; positivity
  · rw [homogForm_four_two_div hsym h0 h1 hx1]
    exact mul_nonneg (by positivity) (h (x 0 / x 1))

/-- Reduction of order-`4`, dimension-`2` positive definiteness (with unit diagonal entries)
to strict pointwise positivity of `Polynomial.unitQuarticPoly`. -/
theorem IsSymmetric.isPosDef_four_two_iff_isPosRealPoly {A : CubicTensor 4 2 ℝ}
    (hsym : A.IsSymmetric) (h0 : A ![0, 0, 0, 0] = 1) (h1 : A ![1, 1, 1, 1] = 1) :
    A.IsPosDef ↔
      (Polynomial.unitQuarticPoly
        (A ![0, 0, 0, 1]) (A ![0, 0, 1, 1]) (A ![0, 1, 1, 1])).IsPosRealPoly := by
  rw [isPosDef_iff, Polynomial.isPosRealPoly_iff]
  refine ⟨fun h t ↦ ?_, fun h x hx ↦ ?_⟩
  · have hne : (![t, 1] : Fin 2 → ℝ) ≠ 0 := fun e ↦ by
      have ht1 := congrFun e 1; norm_num at ht1
    rw [← homogForm_four_two_eval_one hsym h0 h1 t]; exact h ![t, 1] hne
  · by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0' ↦ hx (funext fun k ↦ by fin_cases k <;> assumption)
      rw [homogForm_four_two hsym, h0, hx1]; norm_num; positivity
    · rw [homogForm_four_two_div hsym h0 h1 hx1]
      exact mul_pos (by positivity) (h (x 0 / x 1))

/-- Exact coefficient and discriminant criterion for positive semidefiniteness of a symmetric
order-`4`, dimension-`2` real cubic tensor with unit diagonal entries and `A ![0, 0, 1, 1] ≤ 1`. -/
theorem isPosSemidef_four_two_iff {A : CubicTensor 4 2 ℝ} (hsym : A.IsSymmetric)
    (h0 : A ![0, 0, 0, 0] = 1) (h1 : A ![1, 1, 1, 1] = 1) (hb : A ![0, 0, 1, 1] ≤ 1) :
    A.IsPosSemidef ↔
      -1 / 3 ≤ A ![0, 0, 1, 1] ∧ A ![0, 0, 1, 1] ≤ 1 ∧
        (A ![0, 0, 0, 1] - A ![0, 1, 1, 1]) ^ 2 ≤ 6 * A ![0, 0, 1, 1] + 2 ∧
        27 * (A ![0, 0, 1, 1] + 2 * A ![0, 0, 0, 1] * A ![0, 0, 1, 1] * A ![0, 1, 1, 1] -
          A ![0, 0, 1, 1] ^ 3 - A ![0, 1, 1, 1] ^ 2 - A ![0, 0, 0, 1] ^ 2) ^ 2 ≤
          (1 - 4 * A ![0, 0, 0, 1] * A ![0, 1, 1, 1] + 3 * A ![0, 0, 1, 1] ^ 2) ^ 3 := by
  rw [hsym.isPosSemidef_four_two_iff_isNonnegRealPoly h0 h1,
    Polynomial.isNonnegRealPoly_unitQuarticPoly_iff hb]

/-- Exact coefficient and discriminant criterion for positive definiteness of a symmetric
order-`4`, dimension-`2` real cubic tensor with unit diagonal entries and `A ![0, 0, 1, 1] ≤ 1`. -/
theorem isPosDef_four_two_iff {A : CubicTensor 4 2 ℝ} (hsym : A.IsSymmetric)
    (h0 : A ![0, 0, 0, 0] = 1) (h1 : A ![1, 1, 1, 1] = 1) (hb : A ![0, 0, 1, 1] ≤ 1) :
    A.IsPosDef ↔
      (1 / 3 ≤ A ![0, 0, 1, 1] ∧ A ![0, 0, 1, 1] < 1 ∧
        2 * A ![0, 0, 0, 1] ^ 2 + 1 = 3 * A ![0, 0, 1, 1] ∧
        A ![0, 0, 0, 1] = A ![0, 1, 1, 1]) ∨
      (-1 / 3 < A ![0, 0, 1, 1] ∧ A ![0, 0, 1, 1] ≤ 1 ∧
        (A ![0, 0, 0, 1] - A ![0, 1, 1, 1]) ^ 2 ≤ 6 * A ![0, 0, 1, 1] + 2 ∧
        27 * (A ![0, 0, 1, 1] + 2 * A ![0, 0, 0, 1] * A ![0, 0, 1, 1] * A ![0, 1, 1, 1] -
          A ![0, 0, 1, 1] ^ 3 - A ![0, 1, 1, 1] ^ 2 - A ![0, 0, 0, 1] ^ 2) ^ 2 <
          (1 - 4 * A ![0, 0, 0, 1] * A ![0, 1, 1, 1] + 3 * A ![0, 0, 1, 1] ^ 2) ^ 3) := by
  rw [hsym.isPosDef_four_two_iff_isPosRealPoly h0 h1,
    Polynomial.isPosRealPoly_unitQuarticPoly_iff hb]

/-- Positive semidefiniteness criterion for normalized symmetric order-`4`, dimension-`2` real
cubic tensors with `∀ idx, |A idx| ≤ 1`. -/
theorem isPosSemidef_four_two_iff_of_abs_le_one {A : CubicTensor 4 2 ℝ} (hsym : A.IsSymmetric)
    (h0 : A ![0, 0, 0, 0] = 1) (h1 : A ![1, 1, 1, 1] = 1)
    (habs : ∀ idx : Fin 4 → Fin 2, |A idx| ≤ 1) :
    A.IsPosSemidef ↔
      -1 / 3 ≤ A ![0, 0, 1, 1] ∧ A ![0, 0, 1, 1] ≤ 1 ∧
        (A ![0, 0, 0, 1] - A ![0, 1, 1, 1]) ^ 2 ≤ 6 * A ![0, 0, 1, 1] + 2 ∧
        27 * (A ![0, 0, 1, 1] + 2 * A ![0, 0, 0, 1] * A ![0, 0, 1, 1] * A ![0, 1, 1, 1] -
          A ![0, 0, 1, 1] ^ 3 - A ![0, 1, 1, 1] ^ 2 - A ![0, 0, 0, 1] ^ 2) ^ 2 ≤
          (1 - 4 * A ![0, 0, 0, 1] * A ![0, 1, 1, 1] + 3 * A ![0, 0, 1, 1] ^ 2) ^ 3 :=
  isPosSemidef_four_two_iff hsym h0 h1 ((le_abs_self _).trans (habs ![0, 0, 1, 1]))

/-- Positive definiteness criterion for normalized symmetric order-`4`, dimension-`2` real cubic
tensors with `∀ idx, |A idx| ≤ 1`. -/
theorem isPosDef_four_two_iff_of_abs_le_one {A : CubicTensor 4 2 ℝ} (hsym : A.IsSymmetric)
    (h0 : A ![0, 0, 0, 0] = 1) (h1 : A ![1, 1, 1, 1] = 1)
    (habs : ∀ idx : Fin 4 → Fin 2, |A idx| ≤ 1) :
    A.IsPosDef ↔
      (1 / 3 ≤ A ![0, 0, 1, 1] ∧ A ![0, 0, 1, 1] < 1 ∧
        2 * A ![0, 0, 0, 1] ^ 2 + 1 = 3 * A ![0, 0, 1, 1] ∧
        A ![0, 0, 0, 1] = A ![0, 1, 1, 1]) ∨
      (-1 / 3 < A ![0, 0, 1, 1] ∧ A ![0, 0, 1, 1] ≤ 1 ∧
        (A ![0, 0, 0, 1] - A ![0, 1, 1, 1]) ^ 2 ≤ 6 * A ![0, 0, 1, 1] + 2 ∧
        27 * (A ![0, 0, 1, 1] + 2 * A ![0, 0, 0, 1] * A ![0, 0, 1, 1] * A ![0, 1, 1, 1] -
          A ![0, 0, 1, 1] ^ 3 - A ![0, 1, 1, 1] ^ 2 - A ![0, 0, 0, 1] ^ 2) ^ 2 <
          (1 - 4 * A ![0, 0, 0, 1] * A ![0, 1, 1, 1] + 3 * A ![0, 0, 1, 1] ^ 2) ^ 3) :=
  isPosDef_four_two_iff hsym h0 h1 ((le_abs_self _).trans (habs ![0, 0, 1, 1]))

end QuarticTwoDim

/-! ### Section 5: Quartic positivity and sharpness witnesses -/

section Witnesses

/-- Construct a symmetric order-`4`, dimension-`2` cubic tensor from its five distinct orbital
coefficients `a₄, a₃, a₂, a₁, a₀` indexed by the multiplicity of `1 : Fin 2`. -/
def symmQuarticTwo {R : Type*} (a₄ a₃ a₂ a₁ a₀ : R) : CubicTensor 4 2 R :=
  fun idx ↦
    if countModeIdx idx 1 = 0 then a₄
    else if countModeIdx idx 1 = 1 then a₃
    else if countModeIdx idx 1 = 2 then a₂
    else if countModeIdx idx 1 = 3 then a₁
    else a₀

theorem symmQuarticTwo_def {R : Type*} (a₄ a₃ a₂ a₁ a₀ : R) :
    symmQuarticTwo a₄ a₃ a₂ a₁ a₀ = fun idx ↦
      if countModeIdx idx 1 = 0 then a₄
      else if countModeIdx idx 1 = 1 then a₃
      else if countModeIdx idx 1 = 2 then a₂
      else if countModeIdx idx 1 = 3 then a₁
      else a₀ := rfl

@[simp, grind =] theorem symmQuarticTwo_apply {R : Type*} (a₄ a₃ a₂ a₁ a₀ : R)
    (idx : Fin 4 → Fin 2) :
    symmQuarticTwo a₄ a₃ a₂ a₁ a₀ idx =
      if countModeIdx idx 1 = 0 then a₄
      else if countModeIdx idx 1 = 1 then a₃
      else if countModeIdx idx 1 = 2 then a₂
      else if countModeIdx idx 1 = 3 then a₁
      else a₀ := rfl

/-- Every `symmQuarticTwo` tensor is symmetric. -/
theorem isSymmetric_symmQuarticTwo {R : Type*} (a₄ a₃ a₂ a₁ a₀ : R) :
    (symmQuarticTwo a₄ a₃ a₂ a₁ a₀).IsSymmetric := fun _ _ ↦ by
  simp only [symmQuarticTwo_apply, countModeIdx_comp_perm]

private lemma countModeIdx_four_two (idx : Fin 4 → Fin 2) :
    countModeIdx idx 1 = (if idx 0 = 1 then 1 else 0) + (if idx 1 = 1 then 1 else 0) +
      (if idx 2 = 1 then 1 else 0) + (if idx 3 = 1 then 1 else 0) := by
  rw [countModeIdx_def, Fin.sum_univ_four]

/-- Entry `![0, 0, 0, 0]` of `symmQuarticTwo` equals `a₄`. -/
theorem symmQuarticTwo_0000 {R : Type*} (a₄ a₃ a₂ a₁ a₀ : R) :
    symmQuarticTwo a₄ a₃ a₂ a₁ a₀ ![0, 0, 0, 0] = a₄ := by simp [countModeIdx_four_two]

/-- Entry `![0, 0, 0, 1]` of `symmQuarticTwo` equals `a₃`. -/
theorem symmQuarticTwo_0001 {R : Type*} (a₄ a₃ a₂ a₁ a₀ : R) :
    symmQuarticTwo a₄ a₃ a₂ a₁ a₀ ![0, 0, 0, 1] = a₃ := by simp [countModeIdx_four_two]

/-- Entry `![0, 0, 1, 1]` of `symmQuarticTwo` equals `a₂`. -/
theorem symmQuarticTwo_0011 {R : Type*} (a₄ a₃ a₂ a₁ a₀ : R) :
    symmQuarticTwo a₄ a₃ a₂ a₁ a₀ ![0, 0, 1, 1] = a₂ := by simp [countModeIdx_four_two]

/-- Entry `![0, 1, 1, 1]` of `symmQuarticTwo` equals `a₁`. -/
theorem symmQuarticTwo_0111 {R : Type*} (a₄ a₃ a₂ a₁ a₀ : R) :
    symmQuarticTwo a₄ a₃ a₂ a₁ a₀ ![0, 1, 1, 1] = a₁ := by simp [countModeIdx_four_two]

/-- Entry `![1, 1, 1, 1]` of `symmQuarticTwo` equals `a₀`. -/
theorem symmQuarticTwo_1111 {R : Type*} (a₄ a₃ a₂ a₁ a₀ : R) :
    symmQuarticTwo a₄ a₃ a₂ a₁ a₀ ![1, 1, 1, 1] = a₀ := by simp [countModeIdx_four_two]

/-- Homogeneous form of `symmQuarticTwo a₄ a₃ a₂ a₁ a₀`. -/
theorem homogForm_symmQuarticTwo {R : Type*} [CommSemiring R] (a₄ a₃ a₂ a₁ a₀ : R)
    (x : Fin 2 → R) :
    (symmQuarticTwo a₄ a₃ a₂ a₁ a₀).homogForm x =
      a₄ * x 0 ^ 4 + 4 * a₃ * x 0 ^ 3 * x 1 + 6 * a₂ * x 0 ^ 2 * x 1 ^ 2 +
        4 * a₁ * x 0 * x 1 ^ 3 + a₀ * x 1 ^ 4 := by
  rw [homogForm_four_two (isSymmetric_symmQuarticTwo _ _ _ _ _),
    symmQuarticTwo_0000, symmQuarticTwo_0001, symmQuarticTwo_0011, symmQuarticTwo_0111,
    symmQuarticTwo_1111]

/-- Symmetric order-`4`, dimension-`2` tensor with `t_{0000} = t_{1111} = 1`, `t_{0011} = -1/3`,
and odd mixed entries `0`: positive semidefinite (representing `(x₀² - x₁²)²`) yet not positive
definite. -/
noncomputable def psdNotPdQuarticWitness : CubicTensor 4 2 ℝ :=
  symmQuarticTwo 1 0 (-1 / 3) 0 1

theorem psdNotPdQuarticWitness_def :
    psdNotPdQuarticWitness = symmQuarticTwo 1 0 (-1 / 3) 0 1 := rfl

@[simp, grind =] theorem psdNotPdQuarticWitness_apply (idx : Fin 4 → Fin 2) :
    psdNotPdQuarticWitness idx =
      if countModeIdx idx 1 = 0 then (1 : ℝ)
      else if countModeIdx idx 1 = 1 then 0
      else if countModeIdx idx 1 = 2 then -1 / 3
      else if countModeIdx idx 1 = 3 then 0
      else 1 := rfl

/-- `psdNotPdQuarticWitness` is symmetric. -/
theorem isSymmetric_psdNotPdQuarticWitness : psdNotPdQuarticWitness.IsSymmetric :=
  isSymmetric_symmQuarticTwo 1 0 (-1 / 3) 0 1

/-- `psdNotPdQuarticWitness` is positive semidefinite. -/
theorem isPosSemidef_psdNotPdQuarticWitness : psdNotPdQuarticWitness.IsPosSemidef := by
  rw [psdNotPdQuarticWitness_def,
    isPosSemidef_four_two_iff (isSymmetric_symmQuarticTwo _ _ _ _ _)
      (symmQuarticTwo_0000 _ _ _ _ _) (symmQuarticTwo_1111 _ _ _ _ _)
      (by rw [symmQuarticTwo_0011]; norm_num)]
  rw [symmQuarticTwo_0001, symmQuarticTwo_0011, symmQuarticTwo_0111]; norm_num

/-- `psdNotPdQuarticWitness` is not positive definite (vanishes at `![1, 1]`). -/
theorem not_isPosDef_psdNotPdQuarticWitness : ¬ psdNotPdQuarticWitness.IsPosDef := by
  intro hpd
  have hne : (![(1 : ℝ), 1] : Fin 2 → ℝ) ≠ 0 := fun e ↦ by
    have h0 := congrFun e 0; norm_num at h0
  have hpos := hpd ![1, 1] hne
  rw [psdNotPdQuarticWitness_def, homogForm_symmQuarticTwo] at hpos
  norm_num at hpos

/-- Symmetric order-`4`, dimension-`2` tensor with `t_{0000} = t_{1111} = 1` and
`t_{0001} = t_{0011} = t_{0111} = 1 / 2`: positive definite on the vanishing-discriminant
boundary `Δ = 0` (representing `(x₀² + x₀ x₁ + x₁²)²`). -/
noncomputable def pdDiscZeroQuarticWitness : CubicTensor 4 2 ℝ :=
  symmQuarticTwo 1 (1 / 2) (1 / 2) (1 / 2) 1

theorem pdDiscZeroQuarticWitness_def :
    pdDiscZeroQuarticWitness = symmQuarticTwo 1 (1 / 2) (1 / 2) (1 / 2) 1 := rfl

@[simp, grind =] theorem pdDiscZeroQuarticWitness_apply (idx : Fin 4 → Fin 2) :
    pdDiscZeroQuarticWitness idx =
      if countModeIdx idx 1 = 0 then (1 : ℝ)
      else if countModeIdx idx 1 = 1 then 1 / 2
      else if countModeIdx idx 1 = 2 then 1 / 2
      else if countModeIdx idx 1 = 3 then 1 / 2
      else 1 := rfl

/-- `pdDiscZeroQuarticWitness` is symmetric. -/
theorem isSymmetric_pdDiscZeroQuarticWitness : pdDiscZeroQuarticWitness.IsSymmetric :=
  isSymmetric_symmQuarticTwo 1 (1 / 2) (1 / 2) (1 / 2) 1

/-- `pdDiscZeroQuarticWitness` is positive definite. -/
theorem isPosDef_pdDiscZeroQuarticWitness : pdDiscZeroQuarticWitness.IsPosDef := by
  rw [pdDiscZeroQuarticWitness_def,
    isPosDef_four_two_iff (isSymmetric_symmQuarticTwo _ _ _ _ _)
      (symmQuarticTwo_0000 _ _ _ _ _) (symmQuarticTwo_1111 _ _ _ _ _)
      (by rw [symmQuarticTwo_0011]; norm_num)]
  rw [symmQuarticTwo_0001, symmQuarticTwo_0011, symmQuarticTwo_0111]
  left; norm_num

/-- The quartic polynomial associated with `pdDiscZeroQuarticWitness` lies on the `Δ = 0`
discriminant boundary. -/
theorem quarticPolyDisc_pdDiscZeroQuarticWitness :
    (Polynomial.unitQuarticPoly
      (pdDiscZeroQuarticWitness ![0, 0, 0, 1]) (pdDiscZeroQuarticWitness ![0, 0, 1, 1])
      (pdDiscZeroQuarticWitness ![0, 1, 1, 1])).quarticPolyDisc = 0 := by
  rw [pdDiscZeroQuarticWitness_def, symmQuarticTwo_0001, symmQuarticTwo_0011,
    symmQuarticTwo_0111, Polynomial.quarticPolyDisc_unitQuarticPoly]
  norm_num

/-- Zero-diagonal symmetric positive semidefinite order-`4`, dimension-`2` tensor
`symmQuarticTwo 0 0 1 0 1` (representing `6 x₀² x₁² + x₁⁴`). -/
def zeroDiagQuarticWitness : CubicTensor 4 2 ℝ := symmQuarticTwo 0 0 1 0 1

theorem zeroDiagQuarticWitness_def :
    zeroDiagQuarticWitness = symmQuarticTwo 0 0 1 0 1 := rfl

@[simp, grind =] theorem zeroDiagQuarticWitness_apply (idx : Fin 4 → Fin 2) :
    zeroDiagQuarticWitness idx =
      if countModeIdx idx 1 = 0 then (0 : ℝ)
      else if countModeIdx idx 1 = 1 then 0
      else if countModeIdx idx 1 = 2 then 1
      else if countModeIdx idx 1 = 3 then 0
      else 1 := rfl

/-- `zeroDiagQuarticWitness` is symmetric. -/
theorem isSymmetric_zeroDiagQuarticWitness : zeroDiagQuarticWitness.IsSymmetric :=
  isSymmetric_symmQuarticTwo 0 0 1 0 1

/-- `zeroDiagQuarticWitness` is positive semidefinite. -/
theorem isPosSemidef_zeroDiagQuarticWitness : zeroDiagQuarticWitness.IsPosSemidef := fun x ↦ by
  rw [zeroDiagQuarticWitness_def, homogForm_symmQuarticTwo]; norm_num; positivity

/-- `zeroDiagQuarticWitness` has vanishing `(0, 0, 0, 0)` diagonal entry, hence satisfies
`t_{0001} = 0` and `0 ≤ t_{0011}` with `t_{0011} = 1`. -/
theorem zeroDiagQuarticWitness_zero_diag_conseq :
    zeroDiagQuarticWitness (fun _ ↦ 0) = 0 ∧
      zeroDiagQuarticWitness ![0, 0, 0, 1] = 0 ∧
      0 ≤ zeroDiagQuarticWitness ![0, 0, 1, 1] := by
  have hdiag : zeroDiagQuarticWitness (fun _ ↦ 0) = 0 := by
    rw [zeroDiagQuarticWitness_def, show (fun _ : Fin 4 ↦ (0 : Fin 2)) = ![0, 0, 0, 0] from
      funext fun k ↦ by fin_cases k <;> rfl, symmQuarticTwo_0000]
  have hcon := isSymmetric_zeroDiagQuarticWitness.eq_zero_and_nonneg_of_diag_eq_zero_of_isPosSemidef
    isPosSemidef_zeroDiagQuarticWitness (j := 1) hdiag
  exact ⟨hdiag, hcon.1, hcon.2⟩

/-- Zero-diagonal symmetric order-`4`, dimension-`2` tensor `symmQuarticTwo 0 1 0 0 1` whose
nonzero entry `t_{0001} = 1` falsifies positive semidefiniteness. -/
def zeroDiagNonPsdWitness : CubicTensor 4 2 ℝ := symmQuarticTwo 0 1 0 0 1

theorem zeroDiagNonPsdWitness_def :
    zeroDiagNonPsdWitness = symmQuarticTwo 0 1 0 0 1 := rfl

@[simp, grind =] theorem zeroDiagNonPsdWitness_apply (idx : Fin 4 → Fin 2) :
    zeroDiagNonPsdWitness idx =
      if countModeIdx idx 1 = 0 then (0 : ℝ)
      else if countModeIdx idx 1 = 1 then 1
      else if countModeIdx idx 1 = 2 then 0
      else if countModeIdx idx 1 = 3 then 0
      else 1 := rfl

/-- `zeroDiagNonPsdWitness` is symmetric. -/
theorem isSymmetric_zeroDiagNonPsdWitness : zeroDiagNonPsdWitness.IsSymmetric :=
  isSymmetric_symmQuarticTwo 0 1 0 0 1

/-- `zeroDiagNonPsdWitness` has vanishing `(0, 0, 0, 0)` entry and `t_{0001} = 1 ≠ 0`, so it is
not positive semidefinite. -/
theorem not_isPosSemidef_zeroDiagNonPsdWitness : ¬ zeroDiagNonPsdWitness.IsPosSemidef := by
  intro hpsd
  have hdiag : zeroDiagNonPsdWitness (fun _ ↦ 0) = 0 := by
    rw [zeroDiagNonPsdWitness_def, show (fun _ : Fin 4 ↦ (0 : Fin 2)) = ![0, 0, 0, 0] from
      funext fun k ↦ by fin_cases k <;> rfl, symmQuarticTwo_0000]
  have h01 := (isSymmetric_zeroDiagNonPsdWitness.eq_zero_and_nonneg_of_diag_eq_zero_of_isPosSemidef
    hpsd (j := 1) hdiag).1
  rw [zeroDiagNonPsdWitness_def, symmQuarticTwo_0001] at h01
  norm_num at h01

/-- Separation witness on `CubicTensor 4 2 ℝ`: symmetric and positive semidefinite yet not
positive definite. -/
theorem exists_isPosSemidef_not_isPosDef_four_two :
    ∃ A : CubicTensor 4 2 ℝ, A.IsSymmetric ∧ A.IsPosSemidef ∧ ¬ A.IsPosDef :=
  ⟨psdNotPdQuarticWitness, isSymmetric_psdNotPdQuarticWitness,
    isPosSemidef_psdNotPdQuarticWitness, not_isPosDef_psdNotPdQuarticWitness⟩

/-- Boundary positive-definite witness on `CubicTensor 4 2 ℝ` with vanishing quartic
discriminant. -/
theorem exists_isPosDef_disc_zero_four_two :
    ∃ A : CubicTensor 4 2 ℝ,
      A.IsSymmetric ∧ A.IsPosDef ∧
      (Polynomial.unitQuarticPoly
        (A ![0, 0, 0, 1]) (A ![0, 0, 1, 1]) (A ![0, 1, 1, 1])).quarticPolyDisc = 0 :=
  ⟨pdDiscZeroQuarticWitness, isSymmetric_pdDiscZeroQuarticWitness,
    isPosDef_pdDiscZeroQuarticWitness, quarticPolyDisc_pdDiscZeroQuarticWitness⟩

/-- Negative witness on `CubicTensor 4 2 ℝ`: symmetric with zero `(0, 0, 0, 0)` diagonal entry
yet not positive semidefinite. -/
theorem exists_isSymmetric_not_isPosSemidef_four_two :
    ∃ A : CubicTensor 4 2 ℝ, A.IsSymmetric ∧ ¬ A.IsPosSemidef :=
  ⟨zeroDiagNonPsdWitness, isSymmetric_zeroDiagNonPsdWitness, not_isPosSemidef_zeroDiagNonPsdWitness⟩

/-- Sharpness witness for `0 < n` in the sign-definiteness criterion: on `Fin 0`,
`identity 4 0` is vacuously positive definite while no vector has strictly positive form. -/
theorem exists_isPosDef_fin_zero_not_exists_homogForm_pos :
    (identity 4 0 : CubicTensor 4 0 ℝ).IsPosDef ∧
      ¬ ∃ y : Fin 0 → ℝ, 0 < (identity 4 0 : CubicTensor 4 0 ℝ).homogForm y := by
  refine ⟨fun x hx ↦ absurd (funext fun i ↦ Fin.elim0 i) hx, ?_⟩
  rintro ⟨y, hy⟩
  rw [show y = 0 from funext fun i ↦ Fin.elim0 i, homogForm_zero (by decide)] at hy
  exact lt_irrefl 0 hy

/-- Sharpness witness for `Even m` in the sign-definiteness criterion: for odd order `m = 3`,
`identity 3 1` has `0` as sole root of `homogForm` and attains `1 > 0`, yet fails `IsPosDef`. -/
theorem exists_odd_eq_zero_and_pos_not_isPosDef :
    (∀ x : Fin 1 → ℝ, (identity 3 1 : CubicTensor 3 1 ℝ).homogForm x = 0 → x = 0) ∧
      (∃ y : Fin 1 → ℝ, 0 < (identity 3 1 : CubicTensor 3 1 ℝ).homogForm y) ∧
      ¬ (identity 3 1 : CubicTensor 3 1 ℝ).IsPosDef := by
  refine ⟨fun x hx ↦ ?_, ⟨![1], ?_⟩, not_isPosDef_of_odd (by decide) (by decide) _⟩
  · rw [identity_def, homogForm_diagonal (by decide)] at hx
    simp only [Fin.sum_univ_one, Fin.isValue, one_mul, pow_eq_zero_iff, OfNat.ofNat_ne_zero,
      ne_eq, not_false_eq_true] at hx
    exact funext fun k ↦ by fin_cases k; exact hx
  · rw [identity_def, homogForm_diagonal (by decide)]
    simp

end Witnesses

end CubicTensor
