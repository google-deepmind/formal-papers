module

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Basic.Real.Sign

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Signed Digraph Laplacians, Structural Balance, and Gauge-Switched Spectra

Combinatorial and spectral theory of signed weighted digraphs modeled on real square weight
matrices `W : Matrix V V ℝ`, building on `PaperLib.Combinatorics.Digraph.WeightedLaplacian`,
`PaperLib.LinearAlgebra.Matrix.ConsensusProjection`, and `Mathlib.Analysis.CStarAlgebra.Matrix`:

1. **Absolute weight matrix, signed connectivity, and signed out-Laplacian**: `Matrix.absMatrix`,
   `Matrix.IsSignedConnected`, `Matrix.signedLaplacian`, scalar and `PiLp 2` Kronecker action via
   `Real.sign`, symmetric Dirichlet identity, and unconditional `PosSemidef` for symmetric `W`.
2. **Sign vectors, structural balance, and Altafini gauge switching**: `Matrix.IsSignVector`,
   `Matrix.IsStructurallyBalanced`, `Matrix.IsGaugeSwitching`, the switching equivalence
   `Matrix.isStructurallyBalanced_iff_exists_isGaugeSwitching`, diagonal conjugation identities
   (`D * W * D = |W|`, `D * L_s(W) * D = L(|W|)` without looplessness), and sign uniqueness under
   signed connectivity.
3. **Kernel classification and Zaslavsky–Altafini balance theorem**: characterization of
   `ker W.signedLaplacian`, equivalence of nontrivial kernel with structural balance for symmetric
   signed-connected matrices, and `PosDef` for unbalanced symmetric signed-connected matrices.
4. **Orthogonal spectral congruence, algebraic connectivity, and L2 operator norms**: unitary
   conjugation invariance `Matrix.eigenvalues₀_conj_unitary`, equality and positivity of
   `Matrix.secondSmallestEigenvalue` under gauge switching, Rayleigh lower bound and `IsLeast`
   attainment on `σ^⊥`, and `Matrix.Norms.L2Operator` invariance and strict positivity.
5. **Concrete `Fin 2` and `Fin 3` witnesses**: `Matrix.antagonisticEdge2`,
   `Matrix.frustratedTriangle3`, and `Matrix.balancedTriangle3`.

## Main declarations

- `Matrix.absMatrix`, `Matrix.IsSignedConnected`, `Matrix.signedLaplacian`
- `Matrix.IsSymm.dotProduct_signedLaplacian_mulVec_eq_dirichlet`,
  `Matrix.IsSymm.posSemidef_signedLaplacian`
- `Matrix.IsSignVector`, `Matrix.IsStructurallyBalanced`, `Matrix.IsGaugeSwitching`,
  `Matrix.isStructurallyBalanced_iff_exists_isGaugeSwitching`,
  `Matrix.IsStructurallyBalanced.gaugeSign`,
  `Matrix.IsGaugeSwitching.diagonal_mul_signedLaplacian_mul_diagonal`,
  `Matrix.IsGaugeSwitching.eq_or_eq_neg_of_isSignedConnected`
- `Matrix.IsGaugeSwitching.signedLaplacian_mulVec_eq_zero_iff`,
  `Matrix.exists_ne_zero_signedLaplacian_mulVec_eq_zero_iff_isStructurallyBalanced`,
  `Matrix.IsSymm.posDef_signedLaplacian_of_not_isStructurallyBalanced`
- `Matrix.eigenvalues₀_conj_unitary`,
  `Matrix.IsGaugeSwitching.secondSmallestEigenvalue_signedLaplacian_eq`,
  `Matrix.IsGaugeSwitching.secondSmallestEigenvalue_signedLaplacian_pos`,
  `Matrix.IsGaugeSwitching.secondSmallestEigenvalue_mul_dotProduct_le`,
  `Matrix.IsGaugeSwitching.isLeast_rayleigh_signedLaplacian`,
  `Matrix.IsGaugeSwitching.l2_opNorm_outLaplacian_absMatrix_eq`,
  `Matrix.l2_opNorm_outLaplacian_absMatrix_pos`
- `Matrix.antagonisticEdge2`, `Matrix.frustratedTriangle3`, `Matrix.balancedTriangle3`

## References

* Nhan-Phu Chung, Thanh-Son Trinh, Woocheol Choi, *Event-triggered bipartite consensus for
  multiagent system with general linear dynamics: an integral-type event triggered control*,
  arXiv:2111.14337 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

private lemma abs_mul_sign (r : ℝ) : |r| * Real.sign r = r := by
  obtain hn | rfl | hp := lt_trichotomy r 0
  · rw [abs_of_neg hn, Real.sign_of_neg hn]; ring
  · simp
  · rw [abs_of_pos hp, Real.sign_of_pos hp, mul_one]

private lemma sign_mul_self (r : ℝ) : r * Real.sign r = |r| := by
  obtain hn | rfl | hp := lt_trichotomy r 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, mul_one]

private lemma sign_mul_eq (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  obtain ha | rfl | ha := lt_trichotomy a 0 <;> obtain hb | rfl | hb := lt_trichotomy b 0
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb, Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]
    ring
  · simp
  · rw [Real.sign_of_neg ha, Real.sign_of_pos hb, Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]
    ring
  · simp
  · simp
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_neg hb, Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]
    ring
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_pos hb, Real.sign_of_pos (mul_pos ha hb), one_mul]

private lemma sign_sign_eq (r : ℝ) : Real.sign (Real.sign r) = Real.sign r := by
  obtain hn | hz | hp := Real.sign_apply_eq r
  · rw [hn, Real.sign_of_neg (by norm_num)]
  · rw [hz, Real.sign_zero]
  · rw [hp, Real.sign_one]

private lemma eigenvalues₀_congr {α : Type*} [Fintype α] [DecidableEq α] {A B : Matrix α α ℝ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

/-! ### Absolute weight matrix, signed connectivity, and signed out-Laplacian -/

section AbsAndSignedConn
variable {V U : Type*}

/-- Entrywise absolute weight matrix `|W|` of `W : Matrix V V ℝ`. -/
def absMatrix (W : Matrix V V ℝ) : Matrix V V ℝ := Matrix.of fun i j ↦ |W i j|

theorem absMatrix_def (W : Matrix V V ℝ) : W.absMatrix = Matrix.of fun i j ↦ |W i j| := rfl

@[simp, grind =] theorem absMatrix_apply (W : Matrix V V ℝ) (i j : V) :
    W.absMatrix i j = |W i j| := rfl

/-- The entrywise absolute weight matrix is nonnegative. -/
theorem isNonnegWeightMatrix_absMatrix (W : Matrix V V ℝ) : W.absMatrix.IsNonnegWeightMatrix :=
  fun i j ↦ abs_nonneg (W i j)

@[simp] theorem absMatrix_zero : (0 : Matrix V V ℝ).absMatrix = 0 := by ext; simp

@[simp] theorem absMatrix_neg (W : Matrix V V ℝ) : (-W).absMatrix = W.absMatrix := by
  ext i j; simp [abs_neg]

@[simp] theorem absMatrix_transpose (W : Matrix V V ℝ) : Wᵀ.absMatrix = W.absMatrixᵀ := by
  ext; rfl

@[simp] theorem isSymm_absMatrix_iff (W : Matrix V V ℝ) :
    W.absMatrix.IsSymm ↔ ∀ i j, |W j i| = |W i j| := IsSymm.ext_iff

/-- Symmetry of `W` implies symmetry of `W.absMatrix`. -/
theorem IsSymm.absMatrix {W : Matrix V V ℝ} (hW : W.IsSymm) : W.absMatrix.IsSymm :=
  (isSymm_absMatrix_iff W).mpr fun i j ↦ by rw [hW.apply i j]

/-- For a nonnegative weight matrix, `W.absMatrix = W`. -/
theorem absMatrix_eq_self_of_isNonnegWeightMatrix {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) : W.absMatrix = W := by
  ext i j; exact abs_of_nonneg (hW.apply_nonneg i j)

/-- Principal reindexing commutes with `Matrix.absMatrix`. -/
theorem absMatrix_submatrix_equiv (W : Matrix V V ℝ) (e : U ≃ V) :
    (W.submatrix e e).absMatrix = W.absMatrix.submatrix e e := by ext; rfl

/-- A signed weight matrix `W` is signed-connected if `W.absMatrix` is strongly connected. -/
def IsSignedConnected (W : Matrix V V ℝ) : Prop := W.absMatrix.IsStronglyConnected

lemma isSignedConnected_def (W : Matrix V V ℝ) :
    W.IsSignedConnected ↔ W.absMatrix.IsStronglyConnected := Iff.rfl

@[grind =] theorem isSignedConnected_iff {W : Matrix V V ℝ} :
    W.IsSignedConnected ↔ W.absMatrix.IsStronglyConnected := Iff.rfl

@[simp] theorem isSignedConnected_neg (W : Matrix V V ℝ) :
    (-W).IsSignedConnected ↔ W.IsSignedConnected := by
  simp only [isSignedConnected_iff, absMatrix_neg]

@[simp] theorem isSignedConnected_transpose_iff (W : Matrix V V ℝ) :
    Wᵀ.IsSignedConnected ↔ W.IsSignedConnected := by
  simp only [isSignedConnected_iff, absMatrix_transpose, isStronglyConnected_transpose_iff]

/-- Principal reindexing along an equivalence preserves and reflects signed connectivity. -/
theorem isSignedConnected_submatrix_equiv (W : Matrix V V ℝ) (e : U ≃ V) :
    (W.submatrix e e).IsSignedConnected ↔ W.IsSignedConnected := by
  simp only [isSignedConnected_iff, absMatrix_submatrix_equiv, isStronglyConnected_submatrix_equiv]

/-- For a nonnegative weight matrix, signed connectivity coincides with strong connectivity. -/
theorem isSignedConnected_iff_isStronglyConnected_of_isNonnegWeightMatrix {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) : W.IsSignedConnected ↔ W.IsStronglyConnected := by
  rw [isSignedConnected_iff, absMatrix_eq_self_of_isNonnegWeightMatrix hW]

end AbsAndSignedConn

section SignedLaplacian
variable {V U : Type*} [Fintype V] [DecidableEq V]

/-- The signed out-Laplacian `Matrix.diagonal W.absMatrix.outWeight - W` of `W : Matrix V V ℝ`. -/
def signedLaplacian (W : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal W.absMatrix.outWeight - W

theorem signedLaplacian_def (W : Matrix V V ℝ) :
    W.signedLaplacian = Matrix.diagonal W.absMatrix.outWeight - W := rfl

@[simp, grind =] theorem signedLaplacian_apply (W : Matrix V V ℝ) (i j : V) :
    W.signedLaplacian i j = (if i = j then W.absMatrix.outWeight i else 0) - W i j := by
  simp [signedLaplacian_def, diagonal_apply]

theorem signedLaplacian_diag (W : Matrix V V ℝ) (i : V) :
    W.signedLaplacian i i = W.absMatrix.outWeight i - W i i := by simp

theorem signedLaplacian_apply_of_ne (W : Matrix V V ℝ) {i j : V} (hij : i ≠ j) :
    W.signedLaplacian i j = -W i j := by simp [hij]

@[simp] theorem signedLaplacian_zero : (0 : Matrix V V ℝ).signedLaplacian = 0 := by ext; simp

/-- For a nonnegative weight matrix, `W.signedLaplacian = W.outLaplacian`. -/
theorem signedLaplacian_eq_outLaplacian_of_isNonnegWeightMatrix {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) : W.signedLaplacian = W.outLaplacian := by
  rw [signedLaplacian_def, outLaplacian_def, absMatrix_eq_self_of_isNonnegWeightMatrix hW]

@[simp] theorem isSymm_signedLaplacian_iff (W : Matrix V V ℝ) :
    W.signedLaplacian.IsSymm ↔ W.IsSymm := by
  refine ⟨fun h ↦ ext fun i j ↦ ?_, fun h ↦ ext fun i j ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; rfl
    · simpa [transpose_apply, hij, Ne.symm hij] using congrFun₂ h i j
  · by_cases hij : i = j
    · subst hij; rfl
    · have h' : W j i = W i j := h.apply i j
      simp [transpose_apply, hij, Ne.symm hij, h']

/-- `W.signedLaplacian` is Hermitian over `ℝ` if and only if `W` is symmetric. -/
theorem isHermitian_signedLaplacian_iff (W : Matrix V V ℝ) :
    W.signedLaplacian.IsHermitian ↔ W.IsSymm := by
  rw [isHermitian_iff_isSymm, isSymm_signedLaplacian_iff]

/-- Principal reindexing commutes with taking the signed out-Laplacian. -/
theorem signedLaplacian_submatrix_equiv [Fintype U] [DecidableEq U] (W : Matrix V V ℝ)
    (e : U ≃ V) : (W.submatrix e e).signedLaplacian = W.signedLaplacian.submatrix e e := by
  ext i j
  simp [submatrix_apply, absMatrix_submatrix_equiv, outWeight_submatrix_equiv, e.apply_eq_iff_eq]

/-- Row-wise action of `W.signedLaplacian` on `x : V → ℝ`. -/
theorem signedLaplacian_mulVec_apply (W : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    (W.signedLaplacian *ᵥ x) i = ∑ j, (|W i j| * x i - W i j * x j) := by
  simp only [mulVec, dotProduct, signedLaplacian_apply, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, outWeight_def,
    absMatrix_apply, Finset.sum_mul]

/-- Signed-difference action of `W.signedLaplacian` on `x : V → ℝ` using `Real.sign`. -/
theorem signedLaplacian_mulVec_eq_sum_sign (W : Matrix V V ℝ) (x : V → ℝ) (i : V) :
    (W.signedLaplacian *ᵥ x) i = ∑ j, |W i j| * (x i - Real.sign (W i j) * x j) := by
  rw [signedLaplacian_mulVec_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_sub, ← mul_assoc, abs_mul_sign]

/-- Vector-valued Kronecker action `kronIdMap W.signedLaplacian` on `PiLp 2 fun _ : V ↦ E`. -/
theorem kronIdMap_signedLaplacian_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Matrix V V ℝ) (x : PiLp 2 fun _ : V ↦ E) (i : V) :
    kronIdMap W.signedLaplacian x i = ∑ j, |W i j| • (x i - Real.sign (W i j) • x j) := by
  simp only [kronIdMap_apply, signedLaplacian_apply, sub_smul, ite_smul, zero_smul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, outWeight_def,
    absMatrix_apply, Finset.sum_smul]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_sub, smul_smul, abs_mul_sign]

/-- **Signed Dirichlet identity**: for symmetric `W : Matrix V V ℝ`,
`x ⬝ᵥ (W.signedLaplacian *ᵥ x) = (2 : ℝ)⁻¹ * ∑ i, ∑ j, |W i j| * (x i - sign(W i j) * x j)^2`. -/
theorem IsSymm.dotProduct_signedLaplacian_mulVec_eq_dirichlet {W : Matrix V V ℝ} (hW : W.IsSymm)
    (x : V → ℝ) :
    x ⬝ᵥ (W.signedLaplacian *ᵥ x) =
      (2 : ℝ)⁻¹ * ∑ i, ∑ j, |W i j| * (x i - Real.sign (W i j) * x j) ^ 2 := by
  have hexp : ∀ i j, |W i j| * (x i - Real.sign (W i j) * x j) ^ 2 =
      |W i j| * x i ^ 2 - 2 * (W i j * x i * x j) + |W i j| * x j ^ 2 := fun i j ↦ by
    have hmul : W i j = |W i j| * Real.sign (W i j) := (abs_mul_sign (W i j)).symm
    have hsq : |W i j| * (Real.sign (W i j) ^ 2 * x j ^ 2) = |W i j| * x j ^ 2 := by
      by_cases h0 : W i j = 0
      · simp [h0]
      · obtain hs | hs := Real.sign_apply_eq_of_ne_zero (W i j) h0 <;> simp [hs]
    calc |W i j| * (x i - Real.sign (W i j) * x j) ^ 2
        = |W i j| * x i ^ 2 - 2 * ((|W i j| * Real.sign (W i j)) * x i * x j) +
            |W i j| * (Real.sign (W i j) ^ 2 * x j ^ 2) := by ring
      _ = |W i j| * x i ^ 2 - 2 * (W i j * x i * x j) + |W i j| * x j ^ 2 := by rw [← hmul, hsq]
  have h1 : ∑ i, ∑ j, |W i j| * x i ^ 2 = ∑ i, W.absMatrix.outWeight i * x i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [outWeight_def, absMatrix_apply, Finset.sum_mul]
  have h3 : ∑ i, ∑ j, |W i j| * x j ^ 2 = ∑ i, W.absMatrix.outWeight i * x i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [outWeight_def, absMatrix_apply, ← Finset.sum_mul]
    exact congrArg (· * x j ^ 2) (Finset.sum_congr rfl fun i _ ↦ by rw [hW.apply j i])
  have hq : x ⬝ᵥ (W.signedLaplacian *ᵥ x) =
      (∑ i, W.absMatrix.outWeight i * x i ^ 2) - ∑ i, ∑ j, W i j * x i * x j := by
    simp only [dotProduct, signedLaplacian_mulVec_apply, Finset.sum_sub_distrib, outWeight_def,
      absMatrix_apply]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    refine congrArg₂ (· - ·) ?_ ?_
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum : ∑ i, ∑ j, |W i j| * (x i - Real.sign (W i j) * x j) ^ 2 =
      2 * (x ⬝ᵥ (W.signedLaplacian *ᵥ x)) := by
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h3, hq]
    ring
  linarith

/-- Every symmetric signed weight matrix has a positive semidefinite signed out-Laplacian. -/
theorem IsSymm.posSemidef_signedLaplacian {W : Matrix V V ℝ} (hW : W.IsSymm) :
    W.signedLaplacian.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ((isHermitian_signedLaplacian_iff W).mpr hW)
    fun x ↦ ?_
  rw [star_trivial, hW.dotProduct_signedLaplacian_mulVec_eq_dirichlet]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))

end SignedLaplacian

/-! ### Sign vectors, structural balance, and Altafini gauge switching -/

section SignVector
variable {V : Type*}

/-- A real vector `σ : V → ℝ` is a sign vector if every coordinate is `1` or `-1`. -/
def IsSignVector (σ : V → ℝ) : Prop := ∀ i, σ i = 1 ∨ σ i = -1

lemma isSignVector_def (σ : V → ℝ) : IsSignVector σ ↔ ∀ i, σ i = 1 ∨ σ i = -1 := Iff.rfl

@[grind =] theorem isSignVector_iff {σ : V → ℝ} :
    IsSignVector σ ↔ ∀ i, σ i = 1 ∨ σ i = -1 := Iff.rfl

/-- Negating a sign vector yields a sign vector. -/
theorem IsSignVector.neg {σ : V → ℝ} (hσ : IsSignVector σ) : IsSignVector (-σ) := fun i ↦ by
  obtain h | h := hσ i <;> [exact Or.inr (by simp [h]); exact Or.inl (by simp [h])]

theorem IsSignVector.mul_self {σ : V → ℝ} (hσ : IsSignVector σ) (i : V) : σ i * σ i = 1 := by
  obtain h | h := hσ i <;> simp [h]

theorem IsSignVector.sq_eq_one {σ : V → ℝ} (hσ : IsSignVector σ) (i : V) : σ i ^ 2 = 1 := by
  rw [sq, hσ.mul_self i]

theorem IsSignVector.abs_eq_one {σ : V → ℝ} (hσ : IsSignVector σ) (i : V) : |σ i| = 1 := by
  obtain h | h := hσ i <;> simp [h]

theorem IsSignVector.ne_zero {σ : V → ℝ} (hσ : IsSignVector σ) (i : V) : σ i ≠ 0 := by
  obtain h | h := hσ i <;> simp [h]

section Diagonal
variable [Fintype V] [DecidableEq V]

/-- Squaring the diagonal matrix of a sign vector gives the identity matrix. -/
theorem IsSignVector.diagonal_mul_self {σ : V → ℝ} (hσ : IsSignVector σ) :
    diagonal σ * diagonal σ = 1 := by
  rw [diagonal_mul_diagonal]
  exact (congrArg diagonal (funext fun i ↦ hσ.mul_self i)).trans diagonal_one

/-- `(diagonal σ)ᵀ * diagonal σ = 1` for every sign vector `σ`. -/
theorem IsSignVector.diagonal_transpose_mul_self {σ : V → ℝ} (hσ : IsSignVector σ) :
    (diagonal σ)ᵀ * diagonal σ = 1 := by
  rw [diagonal_transpose, hσ.diagonal_mul_self]

/-- The diagonal matrix of a sign vector belongs to `Matrix.unitaryGroup V ℝ`. -/
theorem IsSignVector.diagonal_mem_unitaryGroup {σ : V → ℝ} (hσ : IsSignVector σ) :
    diagonal σ ∈ Matrix.unitaryGroup V ℝ :=
  mem_unitaryGroup_iff.mpr (by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, diagonal_transpose] using
      hσ.diagonal_mul_self)

end Diagonal
end SignVector

section StructuralBalance
variable {V U : Type*}

/-- A weight matrix `W : Matrix V V ℝ` is structurally balanced if `V` splits into two disjoint
clusters with nonnegative intra-cluster weights and nonpositive inter-cluster weights. -/
def IsStructurallyBalanced (W : Matrix V V ℝ) : Prop :=
  ∃ V₁ V₂ : Set V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
    (∀ i ∈ V₁, ∀ j ∈ V₁, 0 ≤ W i j) ∧ (∀ i ∈ V₂, ∀ j ∈ V₂, 0 ≤ W i j) ∧
    (∀ i ∈ V₁, ∀ j ∈ V₂, W i j ≤ 0) ∧ (∀ i ∈ V₂, ∀ j ∈ V₁, W i j ≤ 0)

lemma isStructurallyBalanced_def (W : Matrix V V ℝ) :
    W.IsStructurallyBalanced ↔
      ∃ V₁ V₂ : Set V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Set.univ ∧
        (∀ i ∈ V₁, ∀ j ∈ V₁, 0 ≤ W i j) ∧ (∀ i ∈ V₂, ∀ j ∈ V₂, 0 ≤ W i j) ∧
        (∀ i ∈ V₁, ∀ j ∈ V₂, W i j ≤ 0) ∧ (∀ i ∈ V₂, ∀ j ∈ V₁, W i j ≤ 0) :=
  Iff.rfl

/-- Every nonnegative weight matrix is structurally balanced. -/
theorem IsNonnegWeightMatrix.isStructurallyBalanced {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) : W.IsStructurallyBalanced :=
  ⟨Set.univ, ∅, disjoint_bot_right, Set.union_empty _,
    fun i _ j _ ↦ hW.apply_nonneg i j, fun _ h ↦ False.elim h,
    fun _ _ _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩

@[simp] theorem isStructurallyBalanced_transpose_iff (W : Matrix V V ℝ) :
    Wᵀ.IsStructurallyBalanced ↔ W.IsStructurallyBalanced := by
  constructor <;> rintro ⟨V₁, V₂, hd, hu, h11, h22, h12, h21⟩
  · exact ⟨V₁, V₂, hd, hu, fun i hi j hj ↦ h11 j hj i hi, fun i hi j hj ↦ h22 j hj i hi,
      fun i hi j hj ↦ h21 j hj i hi, fun i hi j hj ↦ h12 j hj i hi⟩
  · exact ⟨V₁, V₂, hd, hu, fun i hi j hj ↦ h11 j hj i hi, fun i hi j hj ↦ h22 j hj i hi,
      fun i hi j hj ↦ h21 j hj i hi, fun i hi j hj ↦ h12 j hj i hi⟩

/-- Principal reindexing along an equivalence preserves and reflects structural balance. -/
theorem isStructurallyBalanced_submatrix_equiv (W : Matrix V V ℝ) (e : U ≃ V) :
    (W.submatrix e e).IsStructurallyBalanced ↔ W.IsStructurallyBalanced := by
  constructor <;> rintro ⟨V₁, V₂, hd, hu, h11, h22, h12, h21⟩
  · refine ⟨e '' V₁, e '' V₂, (Set.disjoint_image_iff e.injective).mpr hd, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← Set.image_union, hu, Set.image_univ_of_surjective e.surjective]
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩; simpa using h11 i hi j hj
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩; simpa using h22 i hi j hj
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩; simpa using h12 i hi j hj
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩; simpa using h21 i hi j hj
  · refine ⟨e ⁻¹' V₁, e ⁻¹' V₂, hd.preimage e, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← Set.preimage_union, hu, Set.preimage_univ]
    · exact fun i hi j hj ↦ h11 (e i) hi (e j) hj
    · exact fun i hi j hj ↦ h22 (e i) hi (e j) hj
    · exact fun i hi j hj ↦ h12 (e i) hi (e j) hj
    · exact fun i hi j hj ↦ h21 (e i) hi (e j) hj

end StructuralBalance

section GaugeSwitching
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A sign vector `σ : V → ℝ` is a gauge switching for `W` if `diagonal σ * W * diagonal σ` is a
nonnegative weight matrix. -/
def IsGaugeSwitching (W : Matrix V V ℝ) (σ : V → ℝ) : Prop :=
  IsSignVector σ ∧ (diagonal σ * W * diagonal σ).IsNonnegWeightMatrix

lemma isGaugeSwitching_def (W : Matrix V V ℝ) (σ : V → ℝ) :
    W.IsGaugeSwitching σ ↔
      IsSignVector σ ∧ (diagonal σ * W * diagonal σ).IsNonnegWeightMatrix := Iff.rfl

@[grind =] theorem isGaugeSwitching_iff {W : Matrix V V ℝ} {σ : V → ℝ} :
    W.IsGaugeSwitching σ ↔
      IsSignVector σ ∧ (diagonal σ * W * diagonal σ).IsNonnegWeightMatrix := Iff.rfl

theorem IsGaugeSwitching.isSignVector {W : Matrix V V ℝ} {σ : V → ℝ} (h : W.IsGaugeSwitching σ) :
    IsSignVector σ := h.1

theorem IsGaugeSwitching.isNonnegWeightMatrix {W : Matrix V V ℝ} {σ : V → ℝ}
    (h : W.IsGaugeSwitching σ) : (diagonal σ * W * diagonal σ).IsNonnegWeightMatrix := h.2

/-- Negating a gauge switching yields another gauge switching for `W`. -/
theorem IsGaugeSwitching.neg {W : Matrix V V ℝ} {σ : V → ℝ} (h : W.IsGaugeSwitching σ) :
    W.IsGaugeSwitching (-σ) := by
  refine ⟨h.isSignVector.neg, isNonnegWeightMatrix_iff.mpr fun i j ↦ ?_⟩
  have hij := h.isNonnegWeightMatrix.apply_nonneg i j
  simp only [mul_diagonal, diagonal_mul, Pi.neg_apply, neg_mul, mul_neg, neg_neg] at hij ⊢
  exact hij

/-- **Altafini's gauge switching theorem**: `W : Matrix V V ℝ` is structurally balanced iff it
admits a gauge switching `σ : V → ℝ`. -/
theorem isStructurallyBalanced_iff_exists_isGaugeSwitching (W : Matrix V V ℝ) :
    W.IsStructurallyBalanced ↔ ∃ σ : V → ℝ, W.IsGaugeSwitching σ := by
  classical
  constructor
  · rintro ⟨V₁, V₂, hd, hu, h11, h22, h12, h21⟩
    let σ : V → ℝ := fun i ↦ if i ∈ V₁ then 1 else -1
    have hmem : ∀ i : V, i ∈ V₁ ∨ i ∈ V₂ := fun i ↦ by
      rw [← Set.mem_union, hu]; exact Set.mem_univ i
    refine ⟨σ, fun i ↦ by by_cases hi : i ∈ V₁ <;> simp [σ, hi],
      isNonnegWeightMatrix_iff.mpr fun i j ↦ ?_⟩
    simp only [mul_diagonal, diagonal_mul, σ]
    rcases hmem i with hi₁ | hi₂ <;> rcases hmem j with hj₁ | hj₂
    · simp [hi₁, hj₁, h11 i hi₁ j hj₁]
    · simp [hi₁, Set.disjoint_right.mp hd hj₂, h12 i hi₁ j hj₂]
    · simp [Set.disjoint_right.mp hd hi₂, hj₁, h21 i hi₂ j hj₁]
    · simp [Set.disjoint_right.mp hd hi₂, Set.disjoint_right.mp hd hj₂, h22 i hi₂ j hj₂]
  · rintro ⟨σ, hσ⟩
    refine ⟨{i | σ i = 1}, {i | σ i = -1},
      Set.disjoint_left.mpr fun i (h1 : σ i = 1) (h2 : σ i = -1) ↦ by linarith,
      by ext i; simpa using hσ.isSignVector i, ?_, ?_, ?_, ?_⟩ <;>
      intro i hi j hj <;>
      have hij := hσ.isNonnegWeightMatrix.apply_nonneg i j <;>
      simp only [mul_diagonal, diagonal_mul] at hij <;>
      have hi' : σ i = _ := hi <;> have hj' : σ j = _ := hj
    · simpa [hi', hj'] using hij
    · simpa [hi', hj'] using hij
    · rw [hi', hj', one_mul, mul_neg_one] at hij; linarith
    · rw [hi', hj', mul_one, neg_one_mul] at hij; linarith

/-- Chosen gauge switching sign vector for a structurally balanced weight matrix. -/
noncomputable def IsStructurallyBalanced.gaugeSign {W : Matrix V V ℝ}
    (h : W.IsStructurallyBalanced) : V → ℝ :=
  ((isStructurallyBalanced_iff_exists_isGaugeSwitching W).mp h).choose

theorem IsStructurallyBalanced.isGaugeSwitching_gaugeSign {W : Matrix V V ℝ}
    (h : W.IsStructurallyBalanced) : W.IsGaugeSwitching h.gaugeSign :=
  ((isStructurallyBalanced_iff_exists_isGaugeSwitching W).mp h).choose_spec

theorem IsGaugeSwitching.mul_apply_mul_eq_abs {W : Matrix V V ℝ} {σ : V → ℝ}
    (h : W.IsGaugeSwitching σ) (i j : V) : σ i * W i j * σ j = |W i j| := by
  have hnn : 0 ≤ σ i * W i j * σ j := by
    simpa [mul_diagonal, diagonal_mul] using h.isNonnegWeightMatrix.apply_nonneg i j
  rw [← abs_of_nonneg hnn, abs_mul, abs_mul, h.isSignVector.abs_eq_one i,
    h.isSignVector.abs_eq_one j, one_mul, mul_one]

theorem IsGaugeSwitching.abs_mul_sign_eq {W : Matrix V V ℝ} {σ : V → ℝ}
    (h : W.IsGaugeSwitching σ) (i j : V) :
    |W i j| * Real.sign (W i j) = |W i j| * (σ i * σ j) := by
  rw [abs_mul_sign, ← h.mul_apply_mul_eq_abs i j]
  calc W i j = (σ i * σ i) * W i j * (σ j * σ j) := by
        rw [h.isSignVector.mul_self i, h.isSignVector.mul_self j, one_mul, mul_one]
    _ = σ i * W i j * σ j * (σ i * σ j) := by ring

/-- Gauge conjugation of `W` recovers `W.absMatrix` without assuming looplessness. -/
theorem IsGaugeSwitching.diagonal_mul_self_eq_absMatrix {W : Matrix V V ℝ} {σ : V → ℝ}
    (h : W.IsGaugeSwitching σ) : diagonal σ * W * diagonal σ = W.absMatrix := by
  ext i j; simp only [mul_diagonal, diagonal_mul, absMatrix_apply, h.mul_apply_mul_eq_abs]

/-- Gauge conjugation intertwines `W.signedLaplacian` with `W.absMatrix.outLaplacian`. -/
theorem IsGaugeSwitching.diagonal_mul_signedLaplacian_mul_diagonal {W : Matrix V V ℝ} {σ : V → ℝ}
    (h : W.IsGaugeSwitching σ) :
    diagonal σ * W.signedLaplacian * diagonal σ = W.absMatrix.outLaplacian := by
  rw [signedLaplacian_def, outLaplacian_def, mul_sub, sub_mul, h.diagonal_mul_self_eq_absMatrix,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; exact congrArg diagonal (funext fun i ↦ by
    rw [mul_right_comm, h.isSignVector.mul_self i, one_mul])

/-- Factorization `W.signedLaplacian = diagonal σ * W.absMatrix.outLaplacian * diagonal σ`. -/
theorem IsGaugeSwitching.signedLaplacian_eq_diagonal_mul_outLaplacian {W : Matrix V V ℝ}
    {σ : V → ℝ} (h : W.IsGaugeSwitching σ) :
    W.signedLaplacian = diagonal σ * W.absMatrix.outLaplacian * diagonal σ := by
  calc W.signedLaplacian
      = (diagonal σ * diagonal σ) * W.signedLaplacian * (diagonal σ * diagonal σ) := by
        rw [h.isSignVector.diagonal_mul_self, one_mul, mul_one]
    _ = diagonal σ * (diagonal σ * W.signedLaplacian * diagonal σ) * diagonal σ := by
        simp only [Matrix.mul_assoc]
    _ = diagonal σ * W.absMatrix.outLaplacian * diagonal σ := by
        rw [h.diagonal_mul_signedLaplacian_mul_diagonal]

theorem IsGaugeSwitching.sum_abs_smul_sub_sign_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W : Matrix V V ℝ} {σ : V → ℝ} (h : W.IsGaugeSwitching σ)
    (x : PiLp 2 fun _ : V ↦ E) (i : V) :
    ∑ j, |W i j| • (x i - Real.sign (W i j) • x j) =
      σ i • ∑ j, |W i j| • (σ i • x i - σ j • x j) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : σ i * (|W i j| * σ i) = |W i j| := by
    rw [mul_comm |W i j| (σ i), ← mul_assoc, h.isSignVector.mul_self i, one_mul]
  have h2 : σ i * (|W i j| * σ j) = |W i j| * Real.sign (W i j) := by
    rw [h.abs_mul_sign_eq i j]; ring
  simp only [smul_sub, smul_smul, h1, h2]

/-- Gauge-switched form of `kronIdMap W.signedLaplacian` on `PiLp 2 fun _ : V ↦ E`. -/
theorem IsGaugeSwitching.kronIdMap_signedLaplacian_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W : Matrix V V ℝ} {σ : V → ℝ} (h : W.IsGaugeSwitching σ)
    (x : PiLp 2 fun _ : V ↦ E) (i : V) :
    kronIdMap W.signedLaplacian x i = σ i • ∑ j, |W i j| • (σ i • x i - σ j • x j) := by
  rw [kronIdMap_signedLaplacian_apply, h.sum_abs_smul_sub_sign_eq]

/-- Under signed connectivity, the gauge switching sign vector is unique up to global sign. -/
theorem IsGaugeSwitching.eq_or_eq_neg_of_isSignedConnected {W : Matrix V V ℝ} {σ τ : V → ℝ}
    (hConn : W.IsSignedConnected) (hσ : W.IsGaugeSwitching σ) (hτ : W.IsGaugeSwitching τ) :
    (∀ i, τ i = σ i) ∨ (∀ i, τ i = -σ i) := by
  rcases isEmpty_or_nonempty V with hE | hN
  · exact Or.inl fun i ↦ hE.elim i
  · obtain ⟨i₀⟩ := hN
    have hstep : ∀ {i j : V}, W.absMatrix.supportDigraph.Adj i j → τ j * σ j = τ i * σ i := by
      intro i j hij
      have hwij : W i j ≠ 0 := by simpa [supportDigraph_adj, absMatrix_apply, abs_pos] using hij
      have h1 : σ i * W i j * σ j = τ i * W i j * τ j :=
        (hσ.mul_apply_mul_eq_abs i j).trans (hτ.mul_apply_mul_eq_abs i j).symm
      have h3 : σ i * σ j = τ i * τ j := mul_left_cancel₀ hwij (by linarith)
      calc τ j * σ j = (σ i * σ i) * (τ j * σ j) := by rw [hσ.isSignVector.mul_self i, one_mul]
        _ = (σ i * σ j) * (σ i * τ j) := by ring
        _ = (τ i * τ j) * (σ i * τ j) := by rw [h3]
        _ = (τ i * σ i) * (τ j * τ j) := by ring
        _ = τ i * σ i := by rw [hτ.isSignVector.mul_self j, mul_one]
    have hprod : ∀ k : V, τ k * σ k = τ i₀ * σ i₀ := fun k ↦ by
      induction (isSignedConnected_iff.mp hConn i₀ k) with
      | refl => rfl
      | tail _ huv ih => exact (hstep huv).trans ih
    have hmul : ∀ c : ℝ, (∀ k, τ k * σ k = c) → ∀ k, τ k = c * σ k := fun c hc k ↦ by
      calc τ k = τ k * (σ k * σ k) := by rw [hσ.isSignVector.mul_self k, mul_one]
        _ = (τ k * σ k) * σ k := by ring
        _ = c * σ k := by rw [hc k]
    obtain h0 | h0 := hτ.isSignVector i₀ <;> obtain h1 | h1 := hσ.isSignVector i₀
    · exact Or.inl fun k ↦ by simpa using hmul 1 (fun k ↦ (hprod k).trans (by rw [h0, h1]; ring)) k
    · exact Or.inr fun k ↦ by
        simpa using hmul (-1) (fun k ↦ (hprod k).trans (by rw [h0, h1]; ring)) k
    · exact Or.inr fun k ↦ by
        simpa using hmul (-1) (fun k ↦ (hprod k).trans (by rw [h0, h1]; ring)) k
    · exact Or.inl fun k ↦ by simpa using hmul 1 (fun k ↦ (hprod k).trans (by rw [h0, h1]; ring)) k

end GaugeSwitching

/-! ### Kernel classification and Zaslavsky–Altafini balance theorem -/

section SignedKernel
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any gauge switching sign vector lies in the right kernel of `W.signedLaplacian`. -/
theorem IsGaugeSwitching.signedLaplacian_mulVec_self {W : Matrix V V ℝ} {σ : V → ℝ}
    (h : W.IsGaugeSwitching σ) : W.signedLaplacian *ᵥ σ = 0 := by
  have hds : diagonal σ *ᵥ σ = fun _ ↦ 1 := by
    ext i; simp [mulVec_diagonal, h.isSignVector.mul_self i]
  rw [h.signedLaplacian_eq_diagonal_mul_outLaplacian, ← mulVec_mulVec, ← mulVec_mulVec, hds,
    outLaplacian_mulVec_const, mulVec_zero]

/-- Under signed connectivity and a gauge switching `σ`, the right kernel of `W.signedLaplacian`
consists precisely of scalar multiples of `σ`. -/
theorem IsGaugeSwitching.signedLaplacian_mulVec_eq_zero_iff {W : Matrix V V ℝ} {σ : V → ℝ}
    (h : W.IsGaugeSwitching σ) (hConn : W.IsSignedConnected) (x : V → ℝ) :
    W.signedLaplacian *ᵥ x = 0 ↔ ∃ c : ℝ, x = c • σ := by
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hlap : W.absMatrix.outLaplacian *ᵥ (diagonal σ *ᵥ x) = 0 := by
      calc W.absMatrix.outLaplacian *ᵥ (diagonal σ *ᵥ x)
          = (diagonal σ * W.signedLaplacian * diagonal σ) *ᵥ (diagonal σ *ᵥ x) := by
              rw [h.diagonal_mul_signedLaplacian_mul_diagonal]
        _ = diagonal σ *ᵥ (W.signedLaplacian *ᵥ ((diagonal σ * diagonal σ) *ᵥ x)) := by
              simp only [Matrix.mul_assoc, mulVec_mulVec]
        _ = 0 := by rw [h.isSignVector.diagonal_mul_self, one_mulVec, hx, mulVec_zero]
    obtain ⟨c, hc⟩ := eq_const_of_outLaplacian_mulVec_eq_zero
      (fun i j ↦ (isNonnegWeightMatrix_absMatrix W).apply_nonneg i j)
      (isSignedConnected_iff.mp hConn) hlap
    refine ⟨c, ?_⟩
    calc x = (diagonal σ * diagonal σ) *ᵥ x := by rw [h.isSignVector.diagonal_mul_self, one_mulVec]
      _ = diagonal σ *ᵥ (diagonal σ *ᵥ x) := (mulVec_mulVec _ _ _).symm
      _ = diagonal σ *ᵥ (fun _ ↦ c) := by rw [hc]
      _ = c • σ := by ext i; simp [mulVec_diagonal, mul_comm]
  · rw [hc, mulVec_smul, h.signedLaplacian_mulVec_self, smul_zero]

/-- **Zaslavsky–Altafini structural balance theorem**: for a symmetric, signed-connected weight
matrix `W` on a nonempty finite vertex set, `W.signedLaplacian` has a nontrivial kernel if and only
if `W` is structurally balanced. -/
theorem exists_ne_zero_signedLaplacian_mulVec_eq_zero_iff_isStructurallyBalanced [Nonempty V]
    {W : Matrix V V ℝ} (hSymm : W.IsSymm) (hConn : W.IsSignedConnected) :
    (∃ x : V → ℝ, x ≠ 0 ∧ W.signedLaplacian *ᵥ x = 0) ↔ W.IsStructurallyBalanced := by
  constructor
  · rintro ⟨x, hx_ne, hx0⟩
    have hdir : ∑ i, ∑ j, |W i j| * (x i - Real.sign (W i j) * x j) ^ 2 = 0 := by
      have hq : x ⬝ᵥ (W.signedLaplacian *ᵥ x) = 0 := by rw [hx0, dotProduct_zero]
      rw [hSymm.dotProduct_signedLaplacian_mulVec_eq_dirichlet] at hq
      linarith
    have hstep : ∀ {u v : V}, W.absMatrix.supportDigraph.Adj u v →
        x u = Real.sign (W u v) * x v := by
      intro u v huv
      have hu : ∑ j, |W u j| * (x u - Real.sign (W u j) * x j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)).mp
          hdir u (Finset.mem_univ u)
      have huv0 : |W u v| * (x u - Real.sign (W u v) * x v) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          mul_nonneg (abs_nonneg _) (sq_nonneg _)).mp hu v (Finset.mem_univ v)
      have hpos : 0 < |W u v| := by simpa [supportDigraph_adj, absMatrix_apply] using huv
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp huv0).resolve_left hpos.ne'))
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx_ne
    have hnz : ∀ j : V, x j ≠ 0 := fun j ↦ by
      induction (isSignedConnected_iff.mp hConn i₀ j) with
      | refl => exact hi₀
      | tail _ huv ih => intro hz; exact ih (by rw [hstep huv, hz, mul_zero])
    let σ : V → ℝ := fun i ↦ Real.sign (x i)
    have hσ : IsSignVector σ := fun i ↦ (Real.sign_apply_eq_of_ne_zero (x i) (hnz i)).symm
    refine (isStructurallyBalanced_iff_exists_isGaugeSwitching W).mpr
      ⟨σ, hσ, isNonnegWeightMatrix_iff.mpr fun i j ↦ ?_⟩
    simp only [mul_diagonal, diagonal_mul]
    by_cases h0 : W i j = 0
    · simp [h0]
    · have hadj : W.absMatrix.supportDigraph.Adj i j := by
        rw [supportDigraph_adj, absMatrix_apply]; exact abs_pos.mpr h0
      have hsgn : σ i = Real.sign (W i j) * σ j := by
        have hx := congrArg Real.sign (hstep hadj)
        rwa [sign_mul_eq, sign_sign_eq] at hx
      have hmul : σ i * σ j = Real.sign (W i j) := by
        calc σ i * σ j = Real.sign (W i j) * (σ j * σ j) := by rw [hsgn]; ring
          _ = Real.sign (W i j) := by rw [hσ.mul_self j, mul_one]
      calc 0 ≤ |W i j| := abs_nonneg _
        _ = W i j * Real.sign (W i j) := (sign_mul_self _).symm
        _ = σ i * W i j * σ j := by rw [← hmul]; ring
  · intro hBal
    let σ := hBal.gaugeSign
    have hG := hBal.isGaugeSwitching_gaugeSign
    refine ⟨σ, fun h0 ↦ ?_, hG.signedLaplacian_mulVec_self⟩
    obtain ⟨i₀⟩ := ‹Nonempty V›
    exact hG.isSignVector.ne_zero i₀ (congrFun h0 i₀)

/-- Every symmetric, signed-connected, structurally unbalanced weight matrix has a strictly
positive definite signed out-Laplacian. -/
theorem IsSymm.posDef_signedLaplacian_of_not_isStructurallyBalanced {W : Matrix V V ℝ}
    (hSymm : W.IsSymm) (hConn : W.IsSignedConnected) (hUnbal : ¬ W.IsStructurallyBalanced) :
    W.signedLaplacian.PosDef := by
  have hne : Nonempty V := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    have hnn : W.IsNonnegWeightMatrix := fun i _ ↦ isEmptyElim i
    exact hUnbal hnn.isStructurallyBalanced
  refine hSymm.posSemidef_signedLaplacian.posDef_iff_mulVec_injective.mpr fun x y hxy ↦ ?_
  by_contra hne_xy
  exact hUnbal ((exists_ne_zero_signedLaplacian_mulVec_eq_zero_iff_isStructurallyBalanced
    hSymm hConn).mp ⟨x - y, sub_ne_zero.mpr hne_xy, by rw [mulVec_sub, hxy, sub_self]⟩)

end SignedKernel

/-! ### Orthogonal spectral congruence, algebraic connectivity, and L2 operator norms -/

section SpectralCongruence
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Orthogonal congruence `Uᵀ * S * U` (`Uᵀ * U = 1`) preserves the decreasingly ordered
eigenvalues `Matrix.IsHermitian.eigenvalues₀`. -/
theorem eigenvalues₀_conj_unitary {S U : Matrix V V ℝ} (hS : S.IsHermitian) (hUtU : Uᵀ * U = 1)
    (hU : (Uᵀ * S * U).IsHermitian) : hU.eigenvalues₀ = hS.eigenvalues₀ := by
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have hchar : (Uᵀ * S * U).charpoly = S.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUUt, Matrix.one_mul]
  exact List.ofFn_inj.mp
    ((hU.sort_roots_charpoly_eq_eigenvalues₀).symm.trans
      (by rw [hchar, hS.sort_roots_charpoly_eq_eigenvalues₀]))

/-- Diagonal sign-vector conjugation preserves `Matrix.IsHermitian.eigenvalues₀`. -/
theorem IsSignVector.eigenvalues₀_diagonal_conj {S : Matrix V V ℝ} (hS : S.IsHermitian)
    {σ : V → ℝ} (hσ : IsSignVector σ) (hD : (diagonal σ * S * diagonal σ).IsHermitian) :
    hD.eigenvalues₀ = hS.eigenvalues₀ := by
  have hDeq : (diagonal σ)ᵀ * S * diagonal σ = diagonal σ * S * diagonal σ := by
    rw [diagonal_transpose]
  have hD' : ((diagonal σ)ᵀ * S * diagonal σ).IsHermitian := hDeq ▸ hD
  exact (eigenvalues₀_congr hDeq.symm hD hD').trans
    (eigenvalues₀_conj_unitary hS hσ.diagonal_transpose_mul_self hD')

/-- Under gauge switching, the algebraic connectivity `secondSmallestEigenvalue` of
`W.signedLaplacian` coincides with that of `W.absMatrix.outLaplacian`. -/
theorem IsGaugeSwitching.secondSmallestEigenvalue_signedLaplacian_eq {W : Matrix V V ℝ}
    {σ : V → ℝ} (hG : W.IsGaugeSwitching σ) (hSymm : W.IsSymm) (hCard : 2 ≤ Fintype.card V) :
    secondSmallestEigenvalue ((isHermitian_signedLaplacian_iff W).mpr hSymm) hCard =
      secondSmallestEigenvalue
        (isHermitian_iff_isSymm.mpr ((isSymm_outLaplacian_iff W.absMatrix).mpr hSymm.absMatrix))
        hCard := by
  let hL : W.signedLaplacian.IsHermitian := (isHermitian_signedLaplacian_iff W).mpr hSymm
  let hAbs : W.absMatrix.outLaplacian.IsHermitian :=
    isHermitian_iff_isSymm.mpr ((isSymm_outLaplacian_iff W.absMatrix).mpr hSymm.absMatrix)
  have hD : (diagonal σ * W.absMatrix.outLaplacian * diagonal σ).IsHermitian := by
    rw [← hG.signedLaplacian_eq_diagonal_mul_outLaplacian]; exact hL
  have hcongr := eigenvalues₀_congr hG.signedLaplacian_eq_diagonal_mul_outLaplacian hL hD
  simp only [secondSmallestEigenvalue_def, hcongr,
    hG.isSignVector.eigenvalues₀_diagonal_conj hAbs hD]

/-- Under signed connectivity and gauge switching, `0 < secondSmallestEigenvalue` for
`W.signedLaplacian`. -/
theorem IsGaugeSwitching.secondSmallestEigenvalue_signedLaplacian_pos {W : Matrix V V ℝ}
    {σ : V → ℝ} (hG : W.IsGaugeSwitching σ) (hSymm : W.IsSymm) (hConn : W.IsSignedConnected)
    (hCard : 2 ≤ Fintype.card V) :
    0 < secondSmallestEigenvalue ((isHermitian_signedLaplacian_iff W).mpr hSymm) hCard := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hsymAbs : W.absMatrix.IsSymm := hSymm.absMatrix
  have hpsd : W.absMatrix.outLaplacian.PosSemidef := by
    rw [← symOutLaplacian_eq_of_isSymm hsymAbs]
    exact posSemidef_symOutLaplacian_of_isWeightBalanced
      (fun i j ↦ (isNonnegWeightMatrix_absMatrix W).apply_nonneg i j) hsymAbs.isWeightBalanced
  rw [hG.secondSmallestEigenvalue_signedLaplacian_eq hSymm hCard]
  exact secondSmallestEigenvalue_pos hpsd (outLaplacian_mulVec_const W.absMatrix 1)
    (fun x hx i j ↦ (outLaplacian_mulVec_eq_zero_iff_forall_eq
      (fun a b ↦ (isNonnegWeightMatrix_absMatrix W).apply_nonneg a b)
      (isSignedConnected_iff.mp hConn)).mp hx i j) hCard

private lemma dotProduct_star_eigenvectorUnitary_self {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (y : α → ℝ) :
    y ⬝ᵥ y = ∑ k, ((star (hM.eigenvectorUnitary : Matrix α α ℝ) *ᵥ y) k) ^ 2 := by
  have hUs : (star (hM.eigenvectorUnitary : Matrix α α ℝ))ᵀ = hM.eigenvectorUnitary := by
    simp [Matrix.star_eq_conjTranspose]
  have h1 : (star (hM.eigenvectorUnitary : Matrix α α ℝ) *ᵥ y) ⬝ᵥ
      (star (hM.eigenvectorUnitary : Matrix α α ℝ) *ᵥ y) = y ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hUs, mulVec_mulVec, ← Unitary.coe_star,
      Unitary.coe_mul_star_self, one_mulVec]
  simpa [dotProduct, sq] using h1.symm

private lemma dotProduct_mulVec_spectral_real {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (y : α → ℝ) :
    y ⬝ᵥ (M *ᵥ y) =
      ∑ k, hM.eigenvalues k * ((star (hM.eigenvectorUnitary : Matrix α α ℝ) *ᵥ y) k) ^ 2 := by
  have hspec : M = (hM.eigenvectorUnitary : Matrix α α ℝ) * diagonal hM.eigenvalues *
      star (hM.eigenvectorUnitary : Matrix α α ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using hM.spectral_theorem
  have hUs : (hM.eigenvectorUnitary : Matrix α α ℝ)ᵀ =
      star (hM.eigenvectorUnitary : Matrix α α ℝ) := by
    simp [Matrix.star_eq_conjTranspose]
  conv_lhs => rw [hspec]
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    hUs]
  simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]

/-- Rayleigh lower bound on `σ^⊥` for any symmetric gauge-switchable weight matrix. -/
theorem IsGaugeSwitching.secondSmallestEigenvalue_mul_dotProduct_le {W : Matrix V V ℝ}
    {σ : V → ℝ} (hG : W.IsGaugeSwitching σ) (hSymm : W.IsSymm) (hCard : 2 ≤ Fintype.card V)
    {y : V → ℝ} (hy : y ⬝ᵥ σ = 0) :
    secondSmallestEigenvalue ((isHermitian_signedLaplacian_iff W).mpr hSymm) hCard * (y ⬝ᵥ y) ≤
      y ⬝ᵥ (W.signedLaplacian *ᵥ y) := by
  let hL : W.signedLaplacian.IsHermitian := (isHermitian_signedLaplacian_iff W).mpr hSymm
  have hpsd : W.signedLaplacian.PosSemidef := hSymm.posSemidef_signedLaplacian
  by_cases hlam : secondSmallestEigenvalue hL hCard ≤ 0
  · have hnn : 0 ≤ y ⬝ᵥ (W.signedLaplacian *ᵥ y) := by
      simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg y
    exact (mul_nonpos_of_nonpos_of_nonneg hlam
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)).trans hnn
  · push Not at hlam
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    have heig (k : Fin (Fintype.card V)) : hL.eigenvalues (e k) = hL.eigenvalues₀ k := by
      simp [e, IsHermitian.eigenvalues]
    let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
    have hlt_pos : ∀ k : Fin (Fintype.card V), k.val < Fintype.card V - 1 →
        0 < hL.eigenvalues₀ k := fun k hk ↦
      hlam.trans_le (hL.eigenvalues₀_antitone (Fin.le_def.mpr (by dsimp; omega)))
    have hqr : ∑ i, hL.eigenvalues i *
        ((star (hL.eigenvectorUnitary : Matrix V V ℝ) *ᵥ σ) i) ^ 2 = 0 := by
      rw [← dotProduct_mulVec_spectral_real hL σ, hG.signedLaplacian_mulVec_self, dotProduct_zero]
    have hterm_zero : ∀ i, i ≠ e last →
        (star (hL.eigenvectorUnitary : Matrix V V ℝ) *ᵥ σ) i = 0 := fun i hi ↦ by
      have hk_lt : (e.symm i).val < Fintype.card V - 1 := by
        by_contra hge
        apply hi
        have heq : e.symm i = last :=
          Fin.ext (le_antisymm (Nat.le_sub_one_of_lt (e.symm i).isLt) (le_of_not_gt hge))
        rw [← heq, Equiv.apply_symm_apply]
      have hpos : 0 < hL.eigenvalues i := by
        rw [← e.apply_symm_apply i, heig]; exact hlt_pos (e.symm i) hk_lt
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hpsd.eigenvalues_nonneg j) (sq_nonneg _)).mp hqr i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hpos.ne')
    let clast : ℝ := (star (hL.eigenvectorUnitary : Matrix V V ℝ) *ᵥ σ) (e last)
    have hclast_sq : clast ^ 2 = (Fintype.card V : ℝ) := by
      have hs := dotProduct_star_eigenvectorUnitary_self hL σ
      have hr : σ ⬝ᵥ σ = (Fintype.card V : ℝ) := by simp [dotProduct, hG.isSignVector.mul_self]
      rw [hr, Finset.sum_eq_single (e last)
        (fun i _ hi ↦ by simp [hterm_zero i hi]) (fun h ↦ (h (Finset.mem_univ _)).elim)] at hs
      exact hs.symm
    have hclast_ne : clast ≠ 0 := fun h0 ↦ by
      have hcard0 : (Fintype.card V : ℝ) = 0 := by simpa [h0] using hclast_sq.symm
      exact (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < Fintype.card V).ne' hcard0
    have hσ_eq : σ = clast • ⇑(hL.eigenvectorBasis (e last)) := by
      have hUσ : star (hL.eigenvectorUnitary : Matrix V V ℝ) *ᵥ σ =
          clast • Pi.single (e last) 1 := by
        ext i; by_cases hi : i = e last <;> simp [hi, clast, hterm_zero]
      have := congrArg ((hL.eigenvectorUnitary : Matrix V V ℝ) *ᵥ ·) hUσ
      rw [mulVec_mulVec, ← Unitary.coe_star, Unitary.coe_mul_star_self, one_mulVec,
        mulVec_smul, IsHermitian.eigenvectorUnitary_mulVec] at this
      exact this
    have hy_last : (star (hL.eigenvectorUnitary : Matrix V V ℝ) *ᵥ y) (e last) = 0 := by
      have hdot := dotProduct_comm σ y
      rw [hy, hσ_eq, smul_dotProduct, smul_eq_mul] at hdot
      simpa [mulVec, dotProduct, Matrix.star_eq_conjTranspose] using
        (mul_eq_zero.mp hdot).resolve_left hclast_ne
    rw [dotProduct_star_eigenvectorUnitary_self hL y, dotProduct_mulVec_spectral_real hL y,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i = e last
    · subst hi; simp [hy_last]
    · have hk_le : (e.symm i).val ≤ Fintype.card V - 2 := by
        have hne : e.symm i ≠ last := fun h ↦ hi (by rw [← h, Equiv.apply_symm_apply])
        have hlt := (e.symm i).isLt
        have hne_val : (e.symm i).val ≠ Fintype.card V - 1 := fun hv ↦ hne (Fin.ext hv)
        omega
      have hle : secondSmallestEigenvalue hL hCard ≤ hL.eigenvalues i := by
        rw [secondSmallestEigenvalue_def, ← e.apply_symm_apply i, heig]
        exact hL.eigenvalues₀_antitone (Fin.le_def.mpr (by dsimp; omega))
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Exact variational characterization (`IsLeast`) of `secondSmallestEigenvalue` of
`W.signedLaplacian` on `σ^⊥ \ {0}` under signed connectivity and gauge switching. -/
theorem IsGaugeSwitching.isLeast_rayleigh_signedLaplacian {W : Matrix V V ℝ} {σ : V → ℝ}
    (hG : W.IsGaugeSwitching σ) (hSymm : W.IsSymm) (hConn : W.IsSignedConnected)
    (hCard : 2 ≤ Fintype.card V) :
    IsLeast
      { r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ y ⬝ᵥ σ = 0 ∧
        r = (y ⬝ᵥ (W.signedLaplacian *ᵥ y)) / (y ⬝ᵥ y) }
      (secondSmallestEigenvalue ((isHermitian_signedLaplacian_iff W).mpr hSymm) hCard) := by
  let hL : W.signedLaplacian.IsHermitian := (isHermitian_signedLaplacian_iff W).mpr hSymm
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let k₂ : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
  let y : V → ℝ := ⇑(hL.eigenvectorBasis (e k₂))
  have hy_norm : y ⬝ᵥ y = 1 := by
    have h : ‖hL.eigenvectorBasis (e k₂)‖ ^ 2 = 1 := by
      rw [hL.eigenvectorBasis.orthonormal.1 (e k₂), one_pow]
    rw [PiLp.norm_sq_eq_of_L2] at h; simpa [y, dotProduct, sq] using h
  have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy_norm
  have hy_eig : W.signedLaplacian *ᵥ y = secondSmallestEigenvalue hL hCard • y := by
    simpa [y, secondSmallestEigenvalue_def, e, IsHermitian.eigenvalues] using
      hL.mulVec_eigenvectorBasis (e k₂)
  have hpos := hG.secondSmallestEigenvalue_signedLaplacian_pos hSymm hConn hCard
  have hy_orth : y ⬝ᵥ σ = 0 := by
    have h1 : secondSmallestEigenvalue hL hCard * (y ⬝ᵥ σ) = 0 := by
      calc secondSmallestEigenvalue hL hCard * (y ⬝ᵥ σ)
          = (W.signedLaplacian *ᵥ y) ⬝ᵥ σ := by rw [hy_eig, smul_dotProduct, smul_eq_mul]
        _ = y ⬝ᵥ (W.signedLaplacian *ᵥ σ) := by
            rw [dotProduct_comm, ((isSymm_signedLaplacian_iff W).mpr hSymm).dotProduct_mulVec_comm,
              dotProduct_comm]
        _ = 0 := by rw [hG.signedLaplacian_mulVec_self, dotProduct_zero]
    exact (mul_eq_zero.mp h1).resolve_left hpos.ne'
  refine ⟨⟨y, hy_ne, hy_orth, ?_⟩, ?_⟩
  · rw [hy_eig, dotProduct_smul, smul_eq_mul, hy_norm, mul_one, div_one]
  · rintro r ⟨z, hz_ne, hz_orth, rfl⟩
    have hzz : 0 < z ⬝ᵥ z := lt_of_le_of_ne'
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (mt dotProduct_self_eq_zero.mp hz_ne)
    exact (le_div_iff₀ hzz).mpr (hG.secondSmallestEigenvalue_mul_dotProduct_le hSymm hCard hz_orth)

section L2OpNorm
open scoped Matrix.Norms.L2Operator

/-- Gauge switching preserves the Euclidean L2 operator norm between `W.absMatrix.outLaplacian`
and `W.signedLaplacian`. -/
theorem IsGaugeSwitching.l2_opNorm_outLaplacian_absMatrix_eq {W : Matrix V V ℝ} {σ : V → ℝ}
    (hG : W.IsGaugeSwitching σ) :
    ‖W.absMatrix.outLaplacian‖ = ‖W.signedLaplacian‖ := by
  rw [← hG.diagonal_mul_signedLaplacian_mul_diagonal,
    CStarRing.norm_mul_mem_unitary _ hG.isSignVector.diagonal_mem_unitaryGroup,
    CStarRing.norm_mem_unitary_mul _ hG.isSignVector.diagonal_mem_unitaryGroup]

/-- Strict positivity of `‖W.absMatrix.outLaplacian‖` under symmetry, signed connectivity, and
`2 ≤ Fintype.card V`. -/
theorem l2_opNorm_outLaplacian_absMatrix_pos {W : Matrix V V ℝ} (hSymm : W.IsSymm)
    (hConn : W.IsSignedConnected) (hCard : 2 ≤ Fintype.card V) :
    0 < ‖W.absMatrix.outLaplacian‖ := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hsymAbs : W.absMatrix.IsSymm := hSymm.absMatrix
  have hpsd : W.absMatrix.outLaplacian.PosSemidef := by
    rw [← symOutLaplacian_eq_of_isSymm hsymAbs]
    exact posSemidef_symOutLaplacian_of_isWeightBalanced
      (fun i j ↦ (isNonnegWeightMatrix_absMatrix W).apply_nonneg i j) hsymAbs.isWeightBalanced
  have hpos : 0 < secondSmallestEigenvalue hpsd.isHermitian hCard :=
    secondSmallestEigenvalue_pos hpsd (outLaplacian_mulVec_const W.absMatrix 1)
      (fun x hx i j ↦ (outLaplacian_mulVec_eq_zero_iff_forall_eq
        (fun a b ↦ (isNonnegWeightMatrix_absMatrix W).apply_nonneg a b)
        (isSignedConnected_iff.mp hConn)).mp hx i j) hCard
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let k₂ : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
  let v : EuclideanSpace ℝ V := hpsd.isHermitian.eigenvectorBasis (e k₂)
  have hv_norm : ‖v‖ = 1 := hpsd.isHermitian.eigenvectorBasis.norm_eq_one (e k₂)
  have hv_eig : W.absMatrix.outLaplacian *ᵥ v =
      secondSmallestEigenvalue hpsd.isHermitian hCard • v := by
    simpa [v, secondSmallestEigenvalue_def, e, IsHermitian.eigenvalues] using
      hpsd.isHermitian.mulVec_eigenvectorBasis (e k₂)
  have hop := W.absMatrix.outLaplacian.l2_opNorm_mulVec v
  have hmul : WithLp.toLp 2 (W.absMatrix.outLaplacian *ᵥ v.ofLp) =
      secondSmallestEigenvalue hpsd.isHermitian hCard • v := by ext i; simp [hv_eig]
  exact hpos.trans_le (by simpa [hmul, norm_smul, Real.norm_of_nonneg hpos.le, hv_norm] using hop)

end L2OpNorm
end SpectralCongruence

/-! ### Concrete `Fin 2` and `Fin 3` witnesses -/

section Witnesses

/-- Antagonistic `2`-vertex edge weight matrix on `Fin 2`. -/
def antagonisticEdge2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else -1

@[simp, grind =] theorem antagonisticEdge2_apply (i j : Fin 2) :
    antagonisticEdge2 i j = if i = j then 0 else -1 := rfl

theorem isSymm_antagonisticEdge2 : antagonisticEdge2.IsSymm :=
  ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

/-- Concrete `Fin 2` witness: `antagonisticEdge2` is symmetric, loopless, signed-connected,
structurally balanced with gauge switching `![1, -1]`, and has `secondSmallestEigenvalue = 2`,
while `y = ![1, -1]` satisfies `y ⬝ᵥ 1 = 0` yet gives Rayleigh quotient `0 ≠ 2`. -/
theorem antagonisticEdge2_properties :
    antagonisticEdge2.IsSymm ∧ (∀ i, antagonisticEdge2 i i = 0) ∧
      antagonisticEdge2.IsSignedConnected ∧ antagonisticEdge2.IsStructurallyBalanced ∧
      antagonisticEdge2.IsGaugeSwitching ![(1 : ℝ), -1] ∧
      secondSmallestEigenvalue
        ((isHermitian_signedLaplacian_iff antagonisticEdge2).mpr isSymm_antagonisticEdge2)
        (by simp) = 2 ∧
      let y : Fin 2 → ℝ := ![(1 : ℝ), -1]
      y ⬝ᵥ (fun _ ↦ 1) = 0 ∧
        (y ⬝ᵥ (antagonisticEdge2.signedLaplacian *ᵥ y)) / (y ⬝ᵥ y) = 0 := by
  have hsym := isSymm_antagonisticEdge2
  have hconn : antagonisticEdge2.IsSignedConnected := fun i j ↦ by
    fin_cases i <;> fin_cases j
    exacts [.refl, .single (by simp [supportDigraph_adj]),
      .single (by simp [supportDigraph_adj]), .refl]
  let σ : Fin 2 → ℝ := ![(1 : ℝ), -1]
  have hG : antagonisticEdge2.IsGaugeSwitching σ := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [σ], isNonnegWeightMatrix_iff.mpr fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [σ, mul_diagonal, diagonal_mul]
  have hbal := (isStructurallyBalanced_iff_exists_isGaugeSwitching antagonisticEdge2).mpr ⟨σ, hG⟩
  let hL := (isHermitian_signedLaplacian_iff antagonisticEdge2).mpr hsym
  have hchar : antagonisticEdge2.signedLaplacian.charpoly =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 0) := by
    rw [Matrix.charpoly, det_fin_two, charmatrix_apply_eq, charmatrix_apply_eq,
      charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0)]
    have h00 : antagonisticEdge2.signedLaplacian 0 0 = 1 := by
      simp [signedLaplacian_apply, outWeight_def, Fin.sum_univ_two]
    have h01 : antagonisticEdge2.signedLaplacian 0 1 = 1 := by simp [signedLaplacian_apply]
    have h10 : antagonisticEdge2.signedLaplacian 1 0 = 1 := by simp [signedLaplacian_apply]
    have h11 : antagonisticEdge2.signedLaplacian 1 1 = 1 := by
      simp [signedLaplacian_apply, outWeight_def, Fin.sum_univ_two]
    simp only [h00, h01, h10, h11, Polynomial.C_0, Polynomial.C_1, sub_zero, map_ofNat]
    ring
  have heig2 : secondSmallestEigenvalue hL (by simp) = 2 := by
    have hroots : (antagonisticEdge2.signedLaplacian.charpoly.roots.map RCLike.re) =
        {(2 : ℝ), 0} := by
      rw [hchar, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 2)
        (Polynomial.X_sub_C_ne_zero 0)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      simp
    have hsort := hL.sort_roots_charpoly_eq_eigenvalues₀
    rw [hroots, show ({(2 : ℝ), 0} : Multiset ℝ).sort (· ≥ ·) = [(2 : ℝ), 0] by
      change ([(2 : ℝ), 0] : Multiset ℝ).sort (· ≥ ·) = [(2 : ℝ), 0]
      rw [Multiset.coe_sort]; apply List.mergeSort_of_pairwise; simp] at hsort
    have h0 := congrArg (fun l : List ℝ ↦ l[0]?) hsort.symm
    simp only [List.getElem?_ofFn, Fintype.card_fin, Nat.reduceLT, ↓reduceDIte] at h0
    simpa [secondSmallestEigenvalue_def] using Option.some.inj h0
  refine ⟨hsym, fun i ↦ by simp, hconn, hbal, hG, heig2, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_two]
  · rw [hG.signedLaplacian_mulVec_self, dotProduct_zero, zero_div]

/-- Frustrated (all-negative) `3`-vertex triangle weight matrix on `Fin 3`. -/
def frustratedTriangle3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 0 else -1

@[simp, grind =] theorem frustratedTriangle3_apply (i j : Fin 3) :
    frustratedTriangle3 i j = if i = j then 0 else -1 := rfl

/-- Concrete `Fin 3` negative balance witness: `frustratedTriangle3` is symmetric and
signed-connected, fails structural balance, and has positive definite signed out-Laplacian. -/
theorem frustratedTriangle3_properties :
    frustratedTriangle3.IsSymm ∧ frustratedTriangle3.IsSignedConnected ∧
      ¬ frustratedTriangle3.IsStructurallyBalanced ∧
      frustratedTriangle3.signedLaplacian.PosDef := by
  have hsym : frustratedTriangle3.IsSymm :=
    ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  have hconn : frustratedTriangle3.IsSignedConnected := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; exact .refl
    · exact .single (by simp [supportDigraph_adj, hij])
  have hunbal : ¬ frustratedTriangle3.IsStructurallyBalanced := by
    rintro ⟨V₁, V₂, _, hu, h11, h22, -, -⟩
    have hmem : ∀ i : Fin 3, i ∈ V₁ ∨ i ∈ V₂ := fun i ↦ by
      rw [← Set.mem_union, hu]; exact Set.mem_univ i
    rcases hmem 0 with h0 | h0 <;> rcases hmem 1 with h1 | h1 <;> rcases hmem 2 with h2 | h2
    · have := h11 0 h0 1 h1; norm_num at this
    · have := h11 0 h0 1 h1; norm_num at this
    · have := h11 0 h0 2 h2; norm_num at this
    · have := h22 1 h1 2 h2; norm_num at this
    · have := h11 1 h1 2 h2; norm_num at this
    · have := h22 0 h0 2 h2; norm_num at this
    · have := h22 0 h0 1 h1; norm_num at this
    · have := h22 0 h0 1 h1; norm_num at this
  exact ⟨hsym, hconn, hunbal,
    hsym.posDef_signedLaplacian_of_not_isStructurallyBalanced hconn hunbal⟩

/-- Balanced signed `3`-vertex triangle weight matrix on `Fin 3` with negative edges incident to
vertex `0` and positive edge `{1, 2}`. -/
def balancedTriangle3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i = 0 ∨ j = 0 then -1 else 1

@[simp, grind =] theorem balancedTriangle3_apply (i j : Fin 3) :
    balancedTriangle3 i j = if i = j then 0 else if i = 0 ∨ j = 0 then -1 else 1 := rfl

/-- Concrete `Fin 3` positive balance witness: `balancedTriangle3` is symmetric, signed-connected,
and structurally balanced with gauge switching `fun i ↦ if i = 0 then 1 else -1`, yet is not a
nonnegative weight matrix. -/
theorem balancedTriangle3_properties :
    balancedTriangle3.IsSymm ∧ balancedTriangle3.IsSignedConnected ∧
      balancedTriangle3.IsGaugeSwitching (fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else -1) ∧
      balancedTriangle3.IsStructurallyBalanced ∧ ¬ balancedTriangle3.IsNonnegWeightMatrix := by
  have hsym : balancedTriangle3.IsSymm :=
    ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  have hconn : balancedTriangle3.IsSignedConnected := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; exact .refl
    · refine .single ?_
      rw [supportDigraph_adj, absMatrix_apply, balancedTriangle3_apply]
      split_ifs <;> norm_num
  let σ : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hG : balancedTriangle3.IsGaugeSwitching σ := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [σ], isNonnegWeightMatrix_iff.mpr fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [σ, mul_diagonal, diagonal_mul]
  have hbal := (isStructurallyBalanced_iff_exists_isGaugeSwitching balancedTriangle3).mpr ⟨σ, hG⟩
  have hnnn : ¬ balancedTriangle3.IsNonnegWeightMatrix := fun h ↦ by
    have h01 := h.apply_nonneg 0 1; norm_num at h01
  exact ⟨hsym, hconn, hG, hbal, hnnn⟩

end Witnesses

end Matrix

