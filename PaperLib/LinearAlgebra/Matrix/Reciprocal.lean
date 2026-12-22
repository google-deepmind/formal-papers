module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

import Mathlib.Algebra.BigOperators.Field
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Positive Reciprocal and Multiplicatively Consistent Matrices

Theory of positive reciprocal (pairwise comparison) matrices and multiplicatively consistent
matrices over arbitrary linearly ordered fields, including ratio-matrix characterizations,
uniqueness up to positive scaling, the canonical column-sum reciprocal priority vector in the
standard simplex, Saaty's principal eigenvector identity, the `3 × 3` consistency criterion and
closed-form priority formula, and concrete `3 × 3` examples.

## Main declarations

- `Matrix.ratioMatrix`: pairwise ratio matrix `(w i / w j)_{i, j}` associated with a weight vector.
- `Matrix.IsPositiveReciprocal`: predicate asserting that all entries are strictly positive and
  `M j i = (M i j)⁻¹`.
- `Matrix.IsMultiplicativelyConsistent`: predicate asserting that all entries are strictly positive
  and satisfy `M i k = M i j * M j k`.
- `Matrix.IsMultiplicativelyConsistent.isPositiveReciprocal`: every multiplicatively consistent
  matrix is positive reciprocal.
- `Matrix.isMultiplicativelyConsistent_iff_exists_ratioMatrix`: a matrix is multiplicatively
  consistent if and only if it is the ratio matrix of a strictly positive weight vector.
- `Matrix.exists_pos_smul_eq_of_ratioMatrix_eq`: positive weight vectors with equal ratio matrices
  differ by a positive scalar multiple.
- `Matrix.normalizedPriority`: column-sum reciprocal priority vector `i ↦ (∑ j, M j i)⁻¹`, proved
  positive, and for multiplicatively consistent matrices unit-sum, lying in
  `Convexity.StdSimplex 𝕜 ι`, reconstructing `M`, unique among positive unit-sum generators, and
  satisfying Saaty's eigenvector identity `M *ᵥ w = |ι| • w`.
- `Matrix.isMultiplicativelyConsistent_fin3_iff` and `Matrix.normalizedPriority_fin3_formula`:
  exact consistency criterion `M 0 2 = M 0 1 * M 1 2` and explicit priority formula for `3 × 3`
  matrices.
- `Matrix.exists_isMultiplicativelyConsistent_fin3`,
  `Matrix.exists_isPositiveReciprocal_not_isMultiplicativelyConsistent_fin3`, and
  `Matrix.exists_not_isPositiveReciprocal_fin3`: concrete `3 × 3` examples and separation
  counterexample on `Fin 3` over `ℚ`.

## References

* Giovanni Covi, Matti Lassas, *An inverse problem for fractional random walks on finite
  graphs*, arXiv:2408.05072 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Matrix

/-! ### Section 1: Pairwise Ratio Matrices -/

section RatioMatrix

variable {ι κ 𝕜 : Type*}

/-- The pairwise ratio matrix associated with a weight vector `w`, with `(i, j)` entry
`w i / w j`. -/
@[expose]
def ratioMatrix [Div 𝕜] (w : ι → 𝕜) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j ↦ w i / w j

/-- Unfolded definition of `Matrix.ratioMatrix`. -/
theorem ratioMatrix_def [Div 𝕜] (w : ι → 𝕜) :
    ratioMatrix w = Matrix.of fun i j ↦ w i / w j :=
  rfl

@[simp, grind =]
theorem ratioMatrix_apply [Div 𝕜] (w : ι → 𝕜) (i j : ι) :
    ratioMatrix w i j = w i / w j :=
  rfl

/-- Symmetric reindexing of a ratio matrix pulls back the weight vector along the reindexing map. -/
theorem ratioMatrix_submatrix [Div 𝕜] (w : ι → 𝕜) (f : κ → ι) :
    (ratioMatrix w).submatrix f f = ratioMatrix (w ∘ f) :=
  rfl

/-- Scaling a weight vector by a nonzero scalar leaves its ratio matrix unchanged. -/
theorem ratioMatrix_smul [Field 𝕜] {c : 𝕜} (hc : c ≠ 0) (w : ι → 𝕜) :
    ratioMatrix (c • w) = ratioMatrix w := by
  ext i j
  simp only [ratioMatrix_apply, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

/-- Transposing a ratio matrix replaces each weight by its reciprocal. -/
theorem ratioMatrix_transpose [Field 𝕜] (w : ι → 𝕜) :
    (ratioMatrix w)ᵀ = ratioMatrix fun i ↦ (w i)⁻¹ := by
  ext i j
  simp only [transpose_apply, ratioMatrix_apply, div_eq_mul_inv, inv_inv, mul_comm]

/-- Any nowhere-vanishing weight vector is an eigenvector of its own ratio matrix with eigenvalue
equal to the cardinality of the index set. -/
theorem mulVec_ratioMatrix [Fintype ι] [Field 𝕜] {w : ι → 𝕜} (hw : ∀ i, w i ≠ 0) :
    (ratioMatrix w).mulVec w = (Fintype.card ι : 𝕜) • w := by
  ext i
  simp only [mulVec, dotProduct, ratioMatrix_apply, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ j : ι, w i / w j * w j = ∑ _j : ι, w i :=
      Finset.sum_congr rfl fun j _ ↦ div_mul_cancel₀ (w i) (hw j)
    _ = (Fintype.card ι : 𝕜) * w i := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end RatioMatrix

/-! ### Section 2: Positive Reciprocal Matrices -/

section PositiveReciprocal

variable {ι κ 𝕜 : Type*}

/-- A square matrix `M` is positive reciprocal (a pairwise comparison matrix) if every entry is
strictly positive and `M j i = (M i j)⁻¹` for all `i, j`. -/
@[expose]
def IsPositiveReciprocal [Zero 𝕜] [LT 𝕜] [Inv 𝕜] (M : Matrix ι ι 𝕜) : Prop :=
  ∀ i j, 0 < M i j ∧ M j i = (M i j)⁻¹

/-- Unfolded definition of `Matrix.IsPositiveReciprocal`. -/
theorem isPositiveReciprocal_def [Zero 𝕜] [LT 𝕜] [Inv 𝕜] (M : Matrix ι ι 𝕜) :
    M.IsPositiveReciprocal ↔ ∀ i j, 0 < M i j ∧ M j i = (M i j)⁻¹ :=
  Iff.rfl

/-- Characterization of `Matrix.IsPositiveReciprocal` by entrywise positivity and reciprocity. -/
theorem isPositiveReciprocal_iff [Zero 𝕜] [LT 𝕜] [Inv 𝕜] {M : Matrix ι ι 𝕜} :
    M.IsPositiveReciprocal ↔ ∀ i j, 0 < M i j ∧ M j i = (M i j)⁻¹ :=
  Iff.rfl

/-- Every entry of a positive reciprocal matrix is strictly positive. -/
theorem IsPositiveReciprocal.pos [Zero 𝕜] [LT 𝕜] [Inv 𝕜] {M : Matrix ι ι 𝕜}
    (h : M.IsPositiveReciprocal) (i j : ι) : 0 < M i j :=
  (h i j).1

/-- The reciprocal of the `(i, j)` entry of a positive reciprocal matrix is the `(j, i)` entry. -/
theorem IsPositiveReciprocal.inv_eq_swap [Zero 𝕜] [LT 𝕜] [Inv 𝕜] {M : Matrix ι ι 𝕜}
    (h : M.IsPositiveReciprocal) (i j : ι) : (M i j)⁻¹ = M j i :=
  (h i j).2.symm

/-- Transposing a positive reciprocal matrix yields a positive reciprocal matrix. -/
theorem IsPositiveReciprocal.transpose [Zero 𝕜] [LT 𝕜] [Inv 𝕜] {M : Matrix ι ι 𝕜}
    (h : M.IsPositiveReciprocal) : Mᵀ.IsPositiveReciprocal :=
  fun i j ↦ h j i

/-- The transpose of a matrix is positive reciprocal if and only if the matrix itself is. -/
theorem isPositiveReciprocal_transpose_iff [Zero 𝕜] [LT 𝕜] [Inv 𝕜] {M : Matrix ι ι 𝕜} :
    Mᵀ.IsPositiveReciprocal ↔ M.IsPositiveReciprocal :=
  ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

/-- Every symmetric reindexing (in particular every principal submatrix) of a positive reciprocal
matrix is positive reciprocal. -/
theorem IsPositiveReciprocal.submatrix [Zero 𝕜] [LT 𝕜] [Inv 𝕜] {M : Matrix ι ι 𝕜}
    (h : M.IsPositiveReciprocal) (f : κ → ι) : (M.submatrix f f).IsPositiveReciprocal :=
  fun i j ↦ h (f i) (f j)

/-- Every entry of a positive reciprocal matrix over a preordered type is nonzero. -/
theorem IsPositiveReciprocal.ne_zero [Zero 𝕜] [Preorder 𝕜] [Inv 𝕜] {M : Matrix ι ι 𝕜}
    (h : M.IsPositiveReciprocal) (i j : ι) : M i j ≠ 0 :=
  (h.pos i j).ne'

/-- Opposite entries of a positive reciprocal matrix multiply to `1`. -/
theorem IsPositiveReciprocal.mul_swap_eq_one [Field 𝕜] [Preorder 𝕜] {M : Matrix ι ι 𝕜}
    (h : M.IsPositiveReciprocal) (i j : ι) : M i j * M j i = 1 := by
  rw [(h i j).2, mul_inv_cancel₀ (h.ne_zero i j)]

section OrderedField

variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Every diagonal entry of a positive reciprocal matrix over a linearly ordered field equals
`1`. -/
theorem IsPositiveReciprocal.diag_eq_one {M : Matrix ι ι 𝕜}
    (h : M.IsPositiveReciprocal) (i : ι) : M i i = 1 := by
  have hsq : M i i ^ 2 = 1 := by
    rw [sq]
    exact h.mul_swap_eq_one i i
  have hpos : 0 < M i i := h.pos i i
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exact h1
  · linarith

/-- The ratio matrix of a strictly positive weight vector is positive reciprocal. -/
theorem isPositiveReciprocal_of_ratio {w : ι → 𝕜} (hw : ∀ i, 0 < w i) :
    (ratioMatrix w).IsPositiveReciprocal := by
  intro i j
  exact ⟨div_pos (hw i) (hw j), by simp only [ratioMatrix_apply, inv_div]⟩

/-- The all-ones matrix is positive reciprocal. -/
theorem isPositiveReciprocal_one_const :
    (Matrix.of fun _ _ : ι ↦ (1 : 𝕜)).IsPositiveReciprocal := by
  intro i j
  exact ⟨zero_lt_one, by simp only [of_apply, inv_one]⟩

end OrderedField

end PositiveReciprocal

/-! ### Section 3: Multiplicatively Consistent Matrices -/

section MultiplicativelyConsistent

variable {ι κ 𝕜 : Type*}

/-- A square matrix `M` is multiplicatively consistent if every entry is strictly positive and
`M i k = M i j * M j k` for all `i, j, k`. -/
@[expose]
def IsMultiplicativelyConsistent [Zero 𝕜] [LT 𝕜] [Mul 𝕜] (M : Matrix ι ι 𝕜) : Prop :=
  (∀ i j, 0 < M i j) ∧ ∀ i j k, M i k = M i j * M j k

/-- Unfolded definition of `Matrix.IsMultiplicativelyConsistent`. -/
theorem isMultiplicativelyConsistent_def [Zero 𝕜] [LT 𝕜] [Mul 𝕜] (M : Matrix ι ι 𝕜) :
    M.IsMultiplicativelyConsistent ↔ (∀ i j, 0 < M i j) ∧ ∀ i j k, M i k = M i j * M j k :=
  Iff.rfl

/-- Characterization of `Matrix.IsMultiplicativelyConsistent` by positivity and transitivity. -/
theorem isMultiplicativelyConsistent_iff [Zero 𝕜] [LT 𝕜] [Mul 𝕜] {M : Matrix ι ι 𝕜} :
    M.IsMultiplicativelyConsistent ↔ (∀ i j, 0 < M i j) ∧ ∀ i j k, M i k = M i j * M j k :=
  Iff.rfl

/-- Every entry of a multiplicatively consistent matrix is strictly positive. -/
theorem IsMultiplicativelyConsistent.pos [Zero 𝕜] [LT 𝕜] [Mul 𝕜] {M : Matrix ι ι 𝕜}
    (h : M.IsMultiplicativelyConsistent) (i j : ι) : 0 < M i j :=
  h.1 i j

/-- Transitive multiplication law `M i j * M j k = M i k` for a multiplicatively consistent
matrix. -/
theorem IsMultiplicativelyConsistent.mul_eq [Zero 𝕜] [LT 𝕜] [Mul 𝕜] {M : Matrix ι ι 𝕜}
    (h : M.IsMultiplicativelyConsistent) (i j k : ι) : M i j * M j k = M i k :=
  (h.2 i j k).symm

/-- Every symmetric reindexing of a multiplicatively consistent matrix is multiplicatively
consistent. -/
theorem IsMultiplicativelyConsistent.submatrix [Zero 𝕜] [LT 𝕜] [Mul 𝕜] {M : Matrix ι ι 𝕜}
    (h : M.IsMultiplicativelyConsistent) (f : κ → ι) :
    (M.submatrix f f).IsMultiplicativelyConsistent :=
  ⟨fun i j ↦ h.1 (f i) (f j), fun i j k ↦ h.2 (f i) (f j) (f k)⟩

/-- Every entry of a multiplicatively consistent matrix over a preordered type is nonzero. -/
theorem IsMultiplicativelyConsistent.ne_zero [Zero 𝕜] [Preorder 𝕜] [Mul 𝕜] {M : Matrix ι ι 𝕜}
    (h : M.IsMultiplicativelyConsistent) (i j : ι) : M i j ≠ 0 :=
  (h.pos i j).ne'

/-- Transposing a multiplicatively consistent matrix preserves multiplicative consistency. -/
theorem IsMultiplicativelyConsistent.transpose [Zero 𝕜] [LT 𝕜] [CommMagma 𝕜] {M : Matrix ι ι 𝕜}
    (h : M.IsMultiplicativelyConsistent) : Mᵀ.IsMultiplicativelyConsistent := by
  refine ⟨fun i j ↦ h.1 j i, fun i j k ↦ ?_⟩
  simp only [transpose_apply]
  rw [mul_comm, ← h.2 k j i]

/-- The transpose of a matrix is multiplicatively consistent if and only if the matrix itself is. -/
theorem isMultiplicativelyConsistent_transpose_iff [Zero 𝕜] [LT 𝕜] [CommMagma 𝕜]
    {M : Matrix ι ι 𝕜} :
    Mᵀ.IsMultiplicativelyConsistent ↔ M.IsMultiplicativelyConsistent :=
  ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

/-- Every diagonal entry of a multiplicatively consistent matrix equals `1`. -/
theorem IsMultiplicativelyConsistent.diag_eq_one [Field 𝕜] [Preorder 𝕜] {M : Matrix ι ι 𝕜}
    (h : M.IsMultiplicativelyConsistent) (i : ι) : M i i = 1 := by
  have hmul : M i i * 1 = M i i * M i i := by
    rw [mul_one]
    exact h.2 i i i
  exact (mul_left_cancel₀ (h.ne_zero i i) hmul).symm

/-- Every multiplicatively consistent matrix is automatically positive reciprocal. -/
theorem IsMultiplicativelyConsistent.isPositiveReciprocal [Field 𝕜] [Preorder 𝕜] {M : Matrix ι ι 𝕜}
    (h : M.IsMultiplicativelyConsistent) : M.IsPositiveReciprocal := by
  intro i j
  refine ⟨h.1 i j, ?_⟩
  have hmul : M i j * M j i = 1 := by
    rw [h.mul_eq i j i, h.diag_eq_one i]
  exact eq_inv_of_mul_eq_one_right hmul

section OrderedField

variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- The all-ones matrix is multiplicatively consistent. -/
theorem isMultiplicativelyConsistent_one_const :
    (Matrix.of fun _ _ : ι ↦ (1 : 𝕜)).IsMultiplicativelyConsistent :=
  ⟨fun _ _ ↦ zero_lt_one, fun _ _ _ ↦ by simp only [of_apply, mul_one]⟩

/-- The ratio matrix of a strictly positive weight vector is multiplicatively consistent. -/
theorem isMultiplicativelyConsistent_ratioMatrix {w : ι → 𝕜} (hw : ∀ i, 0 < w i) :
    (ratioMatrix w).IsMultiplicativelyConsistent := by
  refine ⟨fun i j ↦ div_pos (hw i) (hw j), fun i j k ↦ ?_⟩
  simp only [ratioMatrix_apply, div_mul_div_cancel₀ (hw j).ne']

/-- Characterization of multiplicative consistency: a square matrix over a linearly ordered field is
multiplicatively consistent if and only if it is the ratio matrix of a strictly positive weight
vector. -/
theorem isMultiplicativelyConsistent_iff_exists_ratioMatrix {M : Matrix ι ι 𝕜} :
    M.IsMultiplicativelyConsistent ↔
      ∃ w : ι → 𝕜, (∀ i, 0 < w i) ∧ M = ratioMatrix w := by
  constructor
  · intro hM
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · exact ⟨isEmptyElim, fun i ↦ isEmptyElim i, by ext i; exact isEmptyElim i⟩
    · refine ⟨fun i ↦ M i i₀, fun i ↦ hM.pos i i₀, ?_⟩
      ext i j
      rw [ratioMatrix_apply, eq_div_iff (hM.ne_zero j i₀), hM.mul_eq i j i₀]
  · rintro ⟨w, hw, rfl⟩
    exact isMultiplicativelyConsistent_ratioMatrix hw

/-- Uniqueness up to positive scaling: two strictly positive weight vectors have the same ratio
matrix only if one is a positive scalar multiple of the other. -/
theorem exists_pos_smul_eq_of_ratioMatrix_eq {w w' : ι → 𝕜}
    (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i) (h : ratioMatrix w = ratioMatrix w') :
    ∃ c : 𝕜, 0 < c ∧ ∀ i, w' i = c * w i := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨1, zero_lt_one, fun i ↦ isEmptyElim i⟩
  · refine ⟨w' i₀ / w i₀, div_pos (hw' i₀) (hw i₀), fun i ↦ ?_⟩
    have hij : w i / w i₀ = w' i / w' i₀ := by
      simpa only [ratioMatrix_apply] using congr_fun (congr_fun h i) i₀
    have hwi₀ : w i₀ ≠ 0 := (hw i₀).ne'
    have hw'i₀ : w' i₀ ≠ 0 := (hw' i₀).ne'
    have hcross : w i * w' i₀ = w' i * w i₀ := (div_eq_div_iff hwi₀ hw'i₀).mp hij
    field_simp [hwi₀]
    linarith

end OrderedField

end MultiplicativelyConsistent

/-! ### Section 4: Canonical Normalized Priority Vector and Saaty's Eigenvector Identity -/

section NormalizedPriority

variable {ι 𝕜 : Type*}

/-- The column-sum reciprocal priority vector of a matrix `M`, defined by
`i ↦ (∑ j, M j i)⁻¹`. For a multiplicatively consistent matrix `M = ratioMatrix w` on a
nonempty finite index set, this equals `w i / ∑ j, w j` independently of any choice of reference
index, and in particular has unit sum. -/
@[expose]
def normalizedPriority [Fintype ι] [AddCommMonoid 𝕜] [Inv 𝕜] (M : Matrix ι ι 𝕜) (i : ι) : 𝕜 :=
  (∑ j : ι, M j i)⁻¹

/-- Unfolded definition of `Matrix.normalizedPriority`. -/
theorem normalizedPriority_def [Fintype ι] [AddCommMonoid 𝕜] [Inv 𝕜] (M : Matrix ι ι 𝕜) :
    M.normalizedPriority = fun i ↦ (∑ j : ι, M j i)⁻¹ :=
  rfl

@[simp, grind =]
theorem normalizedPriority_apply [Fintype ι] [AddCommMonoid 𝕜] [Inv 𝕜]
    (M : Matrix ι ι 𝕜) (i : ι) :
    M.normalizedPriority i = (∑ j : ι, M j i)⁻¹ :=
  rfl

section OrderedField

variable [Fintype ι] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Every coordinate of the normalized priority vector of a positive reciprocal matrix is strictly
positive. -/
theorem normalizedPriority_pos_of_isPositiveReciprocal {M : Matrix ι ι 𝕜}
    (hM : M.IsPositiveReciprocal) (i : ι) : 0 < M.normalizedPriority i := by
  rw [normalizedPriority_apply]
  exact inv_pos.mpr (Finset.sum_pos (fun j _ ↦ hM.pos j i) ⟨i, Finset.mem_univ i⟩)

/-- Every coordinate of the normalized priority vector of a multiplicatively consistent matrix is
strictly positive. -/
theorem normalizedPriority_pos {M : Matrix ι ι 𝕜}
    (hM : M.IsMultiplicativelyConsistent) (i : ι) : 0 < M.normalizedPriority i :=
  normalizedPriority_pos_of_isPositiveReciprocal hM.isPositiveReciprocal i

/-- For a strictly positive weight vector `w`, the normalized priority vector of `ratioMatrix w`
equals `i ↦ w i / ∑ j, w j`. -/
theorem normalizedPriority_ratioMatrix_eq {w : ι → 𝕜} (hw : ∀ j, 0 < w j) (i : ι) :
    (ratioMatrix w).normalizedPriority i = w i / ∑ j : ι, w j := by
  have hwi : w i ≠ 0 := (hw i).ne'
  have hsum : ∑ j : ι, w j ≠ 0 :=
    (Finset.sum_pos (fun j _ ↦ hw j) ⟨i, Finset.mem_univ i⟩).ne'
  rw [normalizedPriority_apply]
  simp only [ratioMatrix_apply, ← Finset.sum_div]
  field_simp [hwi, hsum]

/-- The coordinates of the normalized priority vector of a multiplicatively consistent matrix on a
nonempty finite index set sum to `1`. -/
theorem sum_normalizedPriority_eq_one [Nonempty ι] {M : Matrix ι ι 𝕜}
    (hM : M.IsMultiplicativelyConsistent) : ∑ i : ι, M.normalizedPriority i = 1 := by
  obtain ⟨w, hw, rfl⟩ := isMultiplicativelyConsistent_iff_exists_ratioMatrix.mp hM
  have hsum : ∑ j : ι, w j ≠ 0 :=
    (Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty).ne'
  calc
    ∑ i : ι, (ratioMatrix w).normalizedPriority i = ∑ i : ι, w i / ∑ j : ι, w j :=
      Finset.sum_congr rfl fun i _ ↦ normalizedPriority_ratioMatrix_eq hw i
    _ = (∑ i : ι, w i) / ∑ j : ι, w j := (Finset.sum_div _ _ _).symm
    _ = 1 := div_self hsum

/-- The normalized priority vector of a multiplicatively consistent matrix on a nonempty finite
index set belongs to the standard simplex `Convexity.StdSimplex 𝕜 ι`. -/
theorem normalizedPriority_mem_stdSimplex [Nonempty ι] {M : Matrix ι ι 𝕜}
    (hM : M.IsMultiplicativelyConsistent) :
    M.normalizedPriority ∈ Set.range fun t : Convexity.StdSimplex 𝕜 ι ↦ ⇑t.weights := by
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
  exact ⟨fun i ↦ (normalizedPriority_pos hM i).le, sum_normalizedPriority_eq_one hM⟩

/-- The ratio matrix of the normalized priority vector of a multiplicatively consistent matrix
reconstructs the matrix itself. -/
theorem ratioMatrix_normalizedPriority_eq {M : Matrix ι ι 𝕜}
    (hM : M.IsMultiplicativelyConsistent) : ratioMatrix M.normalizedPriority = M := by
  obtain ⟨w, hw, rfl⟩ := isMultiplicativelyConsistent_iff_exists_ratioMatrix.mp hM
  ext i j
  have hsum : ∑ k : ι, w k ≠ 0 :=
    (Finset.sum_pos (fun k _ ↦ hw k) ⟨i, Finset.mem_univ i⟩).ne'
  rw [ratioMatrix_apply, normalizedPriority_ratioMatrix_eq hw i,
    normalizedPriority_ratioMatrix_eq hw j, div_div_div_cancel_right₀ hsum, ratioMatrix_apply]

/-- Uniqueness of the unit-sum priority vector: any strictly positive unit-sum weight vector whose
ratio matrix equals `M` is equal to `M.normalizedPriority`. -/
theorem normalizedPriority_eq_of_ratioMatrix_eq {M : Matrix ι ι 𝕜} {w : ι → 𝕜}
    (hw : ∀ i, 0 < w i) (hsum : ∑ i : ι, w i = 1) (hM : ratioMatrix w = M) :
    M.normalizedPriority = w := by
  subst hM
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  have hcons : (ratioMatrix w).IsMultiplicativelyConsistent :=
    isMultiplicativelyConsistent_ratioMatrix hw
  obtain ⟨c, _, hc⟩ := exists_pos_smul_eq_of_ratioMatrix_eq
    (normalizedPriority_pos hcons) hw (ratioMatrix_normalizedPriority_eq hcons)
  have hc1 : c = 1 := by
    have h1 : (1 : 𝕜) = c * ∑ i : ι, (ratioMatrix w).normalizedPriority i := by
      rw [← hsum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hc i
    rw [sum_normalizedPriority_eq_one hcons, mul_one] at h1
    exact h1.symm
  ext i
  rw [hc i, hc1, one_mul]

/-- Saaty's eigenvector identity: for a multiplicatively consistent matrix `M`, the normalized
priority vector is an eigenvector of `M` with eigenvalue `Fintype.card ι`. -/
theorem mulVec_normalizedPriority {M : Matrix ι ι 𝕜}
    (hM : M.IsMultiplicativelyConsistent) :
    M.mulVec M.normalizedPriority = (Fintype.card ι : 𝕜) • M.normalizedPriority := by
  have hvec := mulVec_ratioMatrix fun i ↦ (normalizedPriority_pos hM i).ne'
  rwa [ratioMatrix_normalizedPriority_eq hM] at hvec

end OrderedField

end NormalizedPriority

/-! ### Section 5: `3 × 3` Consistency Criterion and Priority Formula -/

section Fin3

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- A `3 × 3` positive reciprocal matrix is multiplicatively consistent if and only if the single
transitivity relation `M 0 2 = M 0 1 * M 1 2` holds. -/
theorem isMultiplicativelyConsistent_fin3_iff {M : Matrix (Fin 3) (Fin 3) 𝕜}
    (hM : M.IsPositiveReciprocal) :
    M.IsMultiplicativelyConsistent ↔ M 0 2 = M 0 1 * M 1 2 := by
  constructor
  · intro h
    exact h.2 0 1 2
  · intro h02
    have hpos : ∀ i : Fin 3, 0 < (![M 0 2, M 1 2, 1] : Fin 3 → 𝕜) i := by
      intro i
      fin_cases i
      · exact hM.pos 0 2
      · exact hM.pos 1 2
      · exact zero_lt_one
    have hEq : M = ratioMatrix ![M 0 2, M 1 2, 1] := by
      have h12_ne : M 1 2 ≠ 0 := hM.ne_zero 1 2
      have h02_ne : M 0 2 ≠ 0 := hM.ne_zero 0 2
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ratioMatrix_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, div_one, one_div]
      · rw [hM.diag_eq_one 0, div_self h02_ne]
      · rw [h02, mul_div_cancel_right₀ _ h12_ne]
      · rw [(hM 0 1).2, h02, div_mul_cancel_right₀ h12_ne]
      · rw [hM.diag_eq_one 1, div_self h12_ne]
      · exact (hM 0 2).2
      · exact (hM 1 2).2
      · exact hM.diag_eq_one 2
    rw [hEq]
    exact isMultiplicativelyConsistent_ratioMatrix hpos

/-- Closed-form priority formula for a `3 × 3` multiplicatively consistent matrix in terms of
its entries `M 0 1` and `M 0 2`, with common denominator `M 0 1 + M 0 2 + M 0 1 * M 0 2`. -/
theorem normalizedPriority_fin3_formula {M : Matrix (Fin 3) (Fin 3) 𝕜}
    (hM : M.IsMultiplicativelyConsistent) :
    M.normalizedPriority 0 = (M 0 1 * M 0 2) / (M 0 1 + M 0 2 + M 0 1 * M 0 2) ∧
      M.normalizedPriority 1 = M 0 2 / (M 0 1 + M 0 2 + M 0 1 * M 0 2) ∧
      M.normalizedPriority 2 = M 0 1 / (M 0 1 + M 0 2 + M 0 1 * M 0 2) := by
  have hrec : M.IsPositiveReciprocal := hM.isPositiveReciprocal
  have h01 : 0 < M 0 1 := hM.pos 0 1
  have h02 : 0 < M 0 2 := hM.pos 0 2
  have h01_ne : M 0 1 ≠ 0 := h01.ne'
  have h02_ne : M 0 2 ≠ 0 := h02.ne'
  have hD : M 0 1 + M 0 2 + M 0 1 * M 0 2 ≠ 0 := by
    have : 0 < M 0 1 + M 0 2 + M 0 1 * M 0 2 := add_pos (add_pos h01 h02) (mul_pos h01 h02)
    exact this.ne'
  have h12 : M 1 2 = M 0 2 / M 0 1 := by
    rw [eq_div_iff h01_ne, mul_comm, hM.mul_eq 0 1 2]
  have h21 : M 2 1 = M 0 1 / M 0 2 := by
    rw [(hrec 1 2).2, h12, inv_div]
  refine ⟨?_, ?_, ?_⟩
  · rw [normalizedPriority_apply, Fin.sum_univ_three, hM.diag_eq_one 0,
      (hrec 0 1).2, (hrec 0 2).2]
    field_simp [h01_ne, h02_ne, hD]
    ring
  · rw [normalizedPriority_apply, Fin.sum_univ_three, hM.diag_eq_one 1, h21]
    field_simp [h02_ne, hD]
    ring
  · rw [normalizedPriority_apply, Fin.sum_univ_three, hM.diag_eq_one 2, h12]
    field_simp [h01_ne, hD]
    ring

end Fin3

/-! ### Section 6: Concrete `3 × 3` Examples -/

section Witnesses

/-- Example on `Fin 3` over `ℚ`: `ratioMatrix ![2, 1, 1]` is both multiplicatively consistent
and positive reciprocal. -/
theorem exists_isMultiplicativelyConsistent_fin3 :
    ∃ M : Matrix (Fin 3) (Fin 3) ℚ,
      M.IsMultiplicativelyConsistent ∧ M.IsPositiveReciprocal := by
  have hw : ∀ i : Fin 3, 0 < (![2, 1, 1] : Fin 3 → ℚ) i := by
    intro i
    fin_cases i <;> norm_num
  have hcons := isMultiplicativelyConsistent_ratioMatrix hw
  exact ⟨ratioMatrix ![2, 1, 1], hcons, hcons.isPositiveReciprocal⟩

/-- There exists a `3 × 3` positive reciprocal matrix over `ℚ` (with `M 0 1 = 2`, `M 1 2 = 2`,
and `M 0 2 = 1`) that is not multiplicatively consistent. -/
theorem exists_isPositiveReciprocal_not_isMultiplicativelyConsistent_fin3 :
    ∃ M : Matrix (Fin 3) (Fin 3) ℚ,
      M.IsPositiveReciprocal ∧ ¬ M.IsMultiplicativelyConsistent := by
  let M : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 1 => 2
    | 1, 0 => 2⁻¹
    | 1, 2 => 2
    | 2, 1 => 2⁻¹
    | _, _ => 1
  have hrec : M.IsPositiveReciprocal := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [M]
  refine ⟨M, hrec, ?_⟩
  rw [isMultiplicativelyConsistent_fin3_iff hrec]
  norm_num [M]

/-- The `3 × 3` zero matrix over `ℚ` is not positive reciprocal. -/
theorem exists_not_isPositiveReciprocal_fin3 :
    ∃ M : Matrix (Fin 3) (Fin 3) ℚ, ¬ M.IsPositiveReciprocal := by
  refine ⟨0, fun h ↦ ?_⟩
  have h0 : (0 : ℚ) < 0 := h.pos 0 0
  exact lt_irrefl _ h0

end Witnesses

end Matrix
