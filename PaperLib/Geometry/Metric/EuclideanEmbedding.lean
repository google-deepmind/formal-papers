module

public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.Basic
public import PaperLib.Geometry.Metric.ComparisonAngle.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Euclidean Isometric Embeddings of Metric Spaces (Morgan's Theorem)

This module develops the basepoint Gram kernel and matrix on pseudometric spaces, the
comparison-cosine Gram matrix, the Cayley–Menger determinant bridge on Euclidean simplices,
$k$-flatness (`Metric.IsKFlat`), the Euclidean dimension bound
(`Metric.HasEuclideanDimensionAtMost`), and C. Morgan's (1974) Gram-determinant characterization of
isometric embeddability of metric spaces into $n$-dimensional Euclidean space (`EuclideanSpace ℝ
(Fin n)`), proved under standard Lean axioms.

## Main declarations

- `Metric.basepointGramEntry`, `Metric.basepointGramMatrix`, `Metric.comparisonCosGramMatrix`:
  basepoint Gram kernel and matrices on pseudometric spaces.
- `Metric.basepointGramEntry_eq_dist_mul_cos_comparisonAngle`,
  `Metric.basepointGramEntry_eq_inner_of_isometry`,
  `Metric.basepointGramMatrix_eq_gram_of_isometry`,
  `Metric.cayleyMengerDet_eq_det_basepointGramMatrix`: comparison-angle, inner-product, and
  Cayley–Menger determinant identities.
- `Metric.IsKFlat`, `Metric.HasEuclideanDimensionAtMost`: nonnegativity and vanishing criteria for
  basepoint Gram determinants.
- `Metric.exists_isometry_euclideanSpace_iff`,
  `Metric.exists_isometry_euclideanSpace_iff_comparisonCos`,
  `Metric.exists_isometry_euclideanSpace_iff_of_card_le`: Morgan's Euclidean isometric embedding
  theorem and its comparison-cosine and finite-cardinality forms.
- `Metric.isKFlat_euclideanSpace`, `Metric.hasEuclideanDimensionAtMost_euclideanSpace`,
  `Metric.exists_isometry_twoPoint_euclideanSpace_one`,
  `Metric.not_exists_isometry_twoPoint_euclideanSpace_zero`: sharpness and non-vacuity results.

## References

* Luis Felipe Prieto-Martínez, *A solution to two old problems by Menger concerning angle
  spaces*, arXiv:2011.12152 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Metric

/-! ### 1. Basepoint Gram Kernel and Matrix -/

section BasepointGram

variable {X : Type*} [PseudoMetricSpace X]

/-- The basepoint Gram kernel $K_{x_0}(x, y) = \tfrac{1}{2}(d(x, x_0)^2 + d(y, x_0)^2 -
d(x, y)^2)$ at a basepoint $x_0$ in a pseudometric space. -/
@[expose] noncomputable def basepointGramEntry (x₀ x y : X) : ℝ :=
  (dist x x₀ ^ 2 + dist y x₀ ^ 2 - dist x y ^ 2) / 2

/-- Definitional unfolding of `Metric.basepointGramEntry`. -/
theorem basepointGramEntry_def (x₀ x y : X) :
    basepointGramEntry x₀ x y = (dist x x₀ ^ 2 + dist y x₀ ^ 2 - dist x y ^ 2) / 2 := rfl

/-- The basepoint Gram kernel is symmetric in its two outer arguments. -/
@[grind =]
theorem basepointGramEntry_comm (x₀ x y : X) :
    basepointGramEntry x₀ x y = basepointGramEntry x₀ y x := by
  rw [basepointGramEntry_def, basepointGramEntry_def, dist_comm x y]
  ring

/-- Evaluating `Metric.basepointGramEntry` with the basepoint as first outer argument gives `0`. -/
@[simp]
theorem basepointGramEntry_self_left (x₀ y : X) : basepointGramEntry x₀ x₀ y = 0 := by
  simp [basepointGramEntry_def, dist_comm y x₀]

/-- Evaluating `Metric.basepointGramEntry` with the basepoint as second outer argument gives `0`. -/
@[simp]
theorem basepointGramEntry_self_right (x₀ x : X) : basepointGramEntry x₀ x x₀ = 0 := by
  simp [basepointGramEntry_def, dist_comm x x₀]

/-- The diagonal value `Metric.basepointGramEntry x₀ x x` equals `dist x x₀ ^ 2`. -/
@[simp]
theorem basepointGramEntry_diag (x₀ x : X) : basepointGramEntry x₀ x x = dist x x₀ ^ 2 := by
  rw [basepointGramEntry_def, dist_self]
  ring

/-- Polarization identity recovering `dist x y ^ 2` from the basepoint Gram kernel. -/
theorem dist_sq_eq_basepointGramEntry (x₀ x y : X) :
    dist x y ^ 2 =
      basepointGramEntry x₀ x x + basepointGramEntry x₀ y y - 2 * basepointGramEntry x₀ x y := by
  rw [basepointGramEntry_diag, basepointGramEntry_diag, basepointGramEntry_def]
  ring

/-- Expression of the basepoint Gram kernel in terms of the Euclidean comparison angle at $x_0$. -/
theorem basepointGramEntry_eq_dist_mul_cos_comparisonAngle (x₀ x y : X) :
    basepointGramEntry x₀ x y = dist x₀ x * dist x₀ y * Real.cos (comparisonAngle x₀ x y) := by
  rw [basepointGramEntry_def, dist_sq_eq_of_comparisonAngle x₀ x y, dist_comm x x₀, dist_comm y x₀]
  ring

/-- Along any isometry into a real inner product space, the basepoint Gram kernel coincides with
the inner product of the difference vectors from the image of the basepoint. -/
theorem basepointGramEntry_eq_inner_of_isometry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : X → E} (hf : Isometry f) (x₀ x y : X) :
    basepointGramEntry x₀ x y = ⟪f x - f x₀, f y - f x₀⟫_ℝ := by
  rw [basepointGramEntry_def, ← hf.dist_eq x x₀, ← hf.dist_eq y x₀, ← hf.dist_eq x y,
    dist_eq_norm, dist_eq_norm, dist_eq_norm,
    (show f x - f y = (f x - f x₀) - (f y - f x₀) by abel),
    norm_sub_sq_real (f x - f x₀) (f y - f x₀)]
  ring

/-- The $k \times k$ basepoint Gram matrix $(K_{x_0}(x_i, x_j))_{i,j}$ at basepoint $x_0$ for a
$k$-tuple of points $x : \mathrm{Fin}\,k \to X$. -/
@[expose] noncomputable def basepointGramMatrix {k : ℕ} (x₀ : X) (x : Fin k → X) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ basepointGramEntry x₀ (x i) (x j)

/-- Definitional unfolding of `Metric.basepointGramMatrix`. -/
theorem basepointGramMatrix_def {k : ℕ} (x₀ : X) (x : Fin k → X) :
    basepointGramMatrix x₀ x = Matrix.of fun i j ↦ basepointGramEntry x₀ (x i) (x j) := rfl

/-- Entrywise formula for `Metric.basepointGramMatrix`. -/
@[simp, grind =]
theorem basepointGramMatrix_apply {k : ℕ} (x₀ : X) (x : Fin k → X) (i j : Fin k) :
    basepointGramMatrix x₀ x i j = basepointGramEntry x₀ (x i) (x j) := rfl

/-- Any basepoint Gram matrix is symmetric. -/
theorem isSymm_basepointGramMatrix {k : ℕ} (x₀ : X) (x : Fin k → X) :
    (basepointGramMatrix x₀ x).IsSymm := by
  ext i j
  simp [basepointGramEntry_comm]

/-- Any basepoint Gram matrix is Hermitian. -/
theorem isHermitian_basepointGramMatrix {k : ℕ} (x₀ : X) (x : Fin k → X) :
    (basepointGramMatrix x₀ x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_basepointGramMatrix x₀ x)

/-- Along any isometry into a real inner product space, the basepoint Gram matrix equals the
Euclidean Gram matrix `Matrix.gram ℝ` of the translated vectors `f (x i) - f x₀`. -/
theorem basepointGramMatrix_eq_gram_of_isometry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : X → E} (hf : Isometry f) {k : ℕ} (x₀ : X) (x : Fin k → X) :
    basepointGramMatrix x₀ x = Matrix.gram ℝ (fun i ↦ f (x i) - f x₀) := by
  ext i j
  simp [basepointGramEntry_eq_inner_of_isometry hf]

/-- The $k \times k$ comparison-cosine Gram matrix
$(d(x_0, x_i)\,d(x_0, x_j)\cos \tilde{\angle}_0(x_i x_0 x_j))_{i,j}$ at basepoint $x_0$. -/
@[expose] noncomputable def comparisonCosGramMatrix {k : ℕ} (x₀ : X) (x : Fin k → X) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ dist x₀ (x i) * dist x₀ (x j) * Real.cos (comparisonAngle x₀ (x i) (x j))

/-- Definitional unfolding of `Metric.comparisonCosGramMatrix`. -/
theorem comparisonCosGramMatrix_def {k : ℕ} (x₀ : X) (x : Fin k → X) :
    comparisonCosGramMatrix x₀ x =
      Matrix.of fun i j ↦
        dist x₀ (x i) * dist x₀ (x j) * Real.cos (comparisonAngle x₀ (x i) (x j)) := rfl

/-- Entrywise formula for `Metric.comparisonCosGramMatrix`. -/
@[simp, grind =]
theorem comparisonCosGramMatrix_apply {k : ℕ} (x₀ : X) (x : Fin k → X) (i j : Fin k) :
    comparisonCosGramMatrix x₀ x i j =
      dist x₀ (x i) * dist x₀ (x j) * Real.cos (comparisonAngle x₀ (x i) (x j)) := rfl

/-- In any pseudometric space, the comparison-cosine Gram matrix coincides identically with the
basepoint Gram matrix. -/
theorem comparisonCosGramMatrix_eq_basepointGramMatrix {k : ℕ} (x₀ : X) (x : Fin k → X) :
    comparisonCosGramMatrix x₀ x = basepointGramMatrix x₀ x := by
  ext i j
  simp [basepointGramEntry_eq_dist_mul_cos_comparisonAngle]

end BasepointGram

section CayleyMengerBridge

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

/-- Bridge between the bordered Cayley–Menger determinant of a Euclidean $n$-simplex and the
determinant of the basepoint Gram matrix anchored at vertex `0`. -/
theorem cayleyMengerDet_eq_det_basepointGramMatrix {n : ℕ} (s : Affine.Simplex ℝ P n) :
    s.cayleyMengerDet =
      (-1 : ℝ) ^ (n + 1) * 2 ^ n *
        (basepointGramMatrix (s.points 0) (fun i : Fin n ↦ s.points i.succ)).det := by
  rw [s.cayleyMengerDet_eq_gram]
  congr 2
  ext i j
  simp only [basepointGramMatrix_apply, basepointGramEntry_def, Matrix.gram_apply,
    dist_eq_norm_vsub V, ← vsub_sub_vsub_cancel_right (s.points i.succ) (s.points j.succ)
      (s.points 0), norm_sub_sq_real]
  ring

end CayleyMengerBridge

/-! ### 2. $k$-Flatness and Euclidean Dimension Bound -/

section FlatnessAndDimension

/-- A metric space $X$ is *$k$-flat* if every $(k + 1)$-tuple $(x_0, x_1, \dots, x_k)$ in $X$
has nonnegative basepoint Gram determinant $\det G_{x_0}(x_1, \dots, x_k) \ge 0$. -/
@[expose] def IsKFlat (X : Type*) [MetricSpace X] (k : ℕ) : Prop :=
  ∀ x : Fin (k + 1) → X, 0 ≤ (basepointGramMatrix (x 0) (fun i : Fin k ↦ x i.succ)).det

/-- Definitional unfolding of `Metric.IsKFlat`. -/
theorem isKFlat_def (X : Type*) [MetricSpace X] (k : ℕ) :
    IsKFlat X k =
      ∀ x : Fin (k + 1) → X, 0 ≤ (basepointGramMatrix (x 0) (fun i : Fin k ↦ x i.succ)).det :=
  rfl

/-- Unfolding equivalence for `Metric.IsKFlat`. -/
@[simp, grind =]
theorem isKFlat_iff {X : Type*} [MetricSpace X] {k : ℕ} :
    IsKFlat X k ↔
      ∀ x : Fin (k + 1) → X, 0 ≤ (basepointGramMatrix (x 0) (fun i : Fin k ↦ x i.succ)).det :=
  Iff.rfl

private lemma det_basepointGramMatrix_eq_zero_of_not_injective {X : Type*} [PseudoMetricSpace X]
    {k : ℕ} {x : Fin (k + 1) → X} (hinj : ¬ Function.Injective x) :
    (basepointGramMatrix (x 0) (fun i : Fin k ↦ x i.succ)).det = 0 := by
  rw [Function.Injective] at hinj
  push Not at hinj
  obtain ⟨a, b, hab, hne⟩ := hinj
  revert hab hne
  refine Fin.cases ?_ (fun i ↦ ?_) a
  · refine Fin.cases (fun _ h ↦ absurd rfl h) (fun j hab _ ↦ ?_) b
    exact Matrix.det_eq_zero_of_row_eq_zero j fun m ↦ by simp [← hab]
  · refine Fin.cases (fun hab _ ↦ ?_) (fun j hab h ↦ ?_) b
    · exact Matrix.det_eq_zero_of_row_eq_zero i fun m ↦ by simp [hab]
    · have hij : i ≠ j := fun h' ↦ h (congrArg Fin.succ h')
      exact Matrix.det_zero_of_row_eq hij (funext fun m ↦ by simp [hab])

/-- To check `Metric.IsKFlat X k`, it suffices to check injective $(k + 1)$-tuples. -/
theorem isKFlat_of_injective {X : Type*} [MetricSpace X] {k : ℕ}
    (h : ∀ x : Fin (k + 1) → X, Function.Injective x →
      0 ≤ (basepointGramMatrix (x 0) (fun i : Fin k ↦ x i.succ)).det) :
    IsKFlat X k := by
  intro x
  by_cases hx : Function.Injective x
  · exact h x hx
  · rw [det_basepointGramMatrix_eq_zero_of_not_injective hx]

/-- A metric space $X$ has *Euclidean dimension at most $n$* in the sense of Morgan if every
$(n + 2)$-tuple $(x_0, x_1, \dots, x_{n+1})$ in $X$ has vanishing basepoint Gram determinant
$\det G_{x_0}(x_1, \dots, x_{n+1}) = 0$. -/
@[expose] def HasEuclideanDimensionAtMost (X : Type*) [MetricSpace X] (n : ℕ) : Prop :=
  ∀ x : Fin (n + 2) → X, (basepointGramMatrix (x 0) (fun i : Fin (n + 1) ↦ x i.succ)).det = 0

/-- Definitional unfolding of `Metric.HasEuclideanDimensionAtMost`. -/
theorem hasEuclideanDimensionAtMost_def (X : Type*) [MetricSpace X] (n : ℕ) :
    HasEuclideanDimensionAtMost X n =
      ∀ x : Fin (n + 2) → X,
        (basepointGramMatrix (x 0) (fun i : Fin (n + 1) ↦ x i.succ)).det = 0 :=
  rfl

/-- Unfolding equivalence for `Metric.HasEuclideanDimensionAtMost`. -/
@[simp, grind =]
theorem hasEuclideanDimensionAtMost_iff {X : Type*} [MetricSpace X] {n : ℕ} :
    HasEuclideanDimensionAtMost X n ↔
      ∀ x : Fin (n + 2) → X,
        (basepointGramMatrix (x 0) (fun i : Fin (n + 1) ↦ x i.succ)).det = 0 :=
  Iff.rfl

/-- To check `Metric.HasEuclideanDimensionAtMost X n`, it suffices to check injective
$(n + 2)$-tuples. -/
theorem hasEuclideanDimensionAtMost_of_injective {X : Type*} [MetricSpace X] {n : ℕ}
    (h : ∀ x : Fin (n + 2) → X, Function.Injective x →
      (basepointGramMatrix (x 0) (fun i : Fin (n + 1) ↦ x i.succ)).det = 0) :
    HasEuclideanDimensionAtMost X n := by
  intro x
  by_cases hx : Function.Injective x
  · exact h x hx
  · exact det_basepointGramMatrix_eq_zero_of_not_injective hx

/-- Any finite metric space of cardinality at most $n + 1$ has Euclidean dimension at most $n$. -/
theorem hasEuclideanDimensionAtMost_of_card_le {X : Type*} [MetricSpace X] [Fintype X] {n : ℕ}
    (hcard : Fintype.card X ≤ n + 1) : HasEuclideanDimensionAtMost X n := by
  refine hasEuclideanDimensionAtMost_of_injective fun x hx ↦ ?_
  have hle := Fintype.card_le_of_injective x hx
  simp only [Fintype.card_fin] at hle
  omega

end FlatnessAndDimension

/-! ### 3. Sylvester's Criterion and Morgan's Embedding Theorem -/

section MorganTheorem

private lemma posDef_of_fin_one {M : Matrix (Fin 1) (Fin 1) ℝ} (h0 : 0 < M 0 0) : M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i; fin_cases j; rfl)) fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
  have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
  have hmul : 0 < x 0 * (M 0 0 * x 0) := by
    have : x 0 * (M 0 0 * x 0) = (x 0 * x 0) * M 0 0 := by ring
    rw [this]
    exact mul_pos hsq h0
  simpa [dotProduct, Matrix.mulVec] using hmul

private lemma posDef_of_principal_minors_nonneg :
    ∀ {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ},
      M.IsSymm →
      (∀ (k : ℕ) (_ : k ≤ r) (ι : Fin k → Fin r),
        Function.Injective ι → 0 ≤ (M.submatrix ι ι).det) →
      0 < M.det → M.PosDef
  | 0, M, hM, _, _ =>
    Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hM) fun x hx ↦
      absurd (Subsingleton.elim x 0) hx
  | r + 1, M, hM, hmin, hdet => by
    classical
    let S_k : Finset ℕ := (Finset.range (r + 1)).filter fun k ↦
      ∃ ι : Fin k → Fin (r + 1), Function.Injective ι ∧ 0 < (M.submatrix ι ι).det
    have h0_mem : 0 ∈ S_k := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ r), Fin.elim0, ?_, ?_⟩
      · intro a; exact Fin.elim0 a
      · simp [Matrix.det_isEmpty]
    set k : ℕ := S_k.max' ⟨0, h0_mem⟩ with hk_def
    have hk_mem : k ∈ S_k := by
      rw [hk_def]
      exact Finset.max'_mem S_k ⟨0, h0_mem⟩
    have hle_max : ∀ m ∈ S_k, m ≤ k := by
      intro m hm
      rw [hk_def]
      exact Finset.le_max' S_k m hm
    have hk_mem' := Finset.mem_filter.mp hk_mem
    have hk_lt : k < r + 1 := Finset.mem_range.mp hk_mem'.1
    obtain ⟨ι, hι, hι_det⟩ := hk_mem'.2
    let A : Matrix (Fin k) (Fin k) ℝ := M.submatrix ι ι
    have hA : A.PosDef :=
      posDef_of_principal_minors_nonneg (hM.submatrix ι)
        (fun m hm κ hκ ↦ hmin m (hm.trans hk_lt.le) (ι ∘ κ) (hι.comp hκ)) hι_det
    clear hk_def
    have h_sigma : ∃ σ : Fin k ⊕ Fin (r + 1 - k) ≃ Fin (r + 1),
        ∀ a : Fin k, σ (Sum.inl a) = ι a := by
      let P : Fin (r + 1) → Prop := fun x ↦ x ∈ Set.range ι
      let e₁ : Fin k ≃ {x : Fin (r + 1) // P x} := Equiv.ofInjective ι hι
      have hcard_compl : Fintype.card {x : Fin (r + 1) // ¬ P x} = r + 1 - k := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, ← Fintype.card_congr e₁, Fintype.card_fin]
      let e₂ : Fin (r + 1 - k) ≃ {x : Fin (r + 1) // ¬ P x} :=
        (Fintype.equivFinOfCardEq hcard_compl).symm
      exact ⟨(e₁.sumCongr e₂).trans (Equiv.sumCompl P), fun _ ↦ rfl⟩
    obtain ⟨σ, hσ_inl⟩ := h_sigma
    let N : Matrix (Fin k ⊕ Fin (r + 1 - k)) (Fin k ⊕ Fin (r + 1 - k)) ℝ := M.submatrix σ σ
    let B : Matrix (Fin k) (Fin (r + 1 - k)) ℝ :=
      Matrix.of fun a b ↦ M (ι a) (σ (Sum.inr b))
    let D : Matrix (Fin (r + 1 - k)) (Fin (r + 1 - k)) ℝ :=
      Matrix.of fun b₁ b₂ ↦ M (σ (Sum.inr b₁)) (σ (Sum.inr b₂))
    have hN_blocks : N = Matrix.fromBlocks A B Bᵀ D := by
      ext x y
      rcases x with a | b <;> rcases y with a' | b'
      · change M (σ (Sum.inl a)) (σ (Sum.inl a')) = A a a'
        simp only [hσ_inl, A, Matrix.submatrix_apply]
      · change M (σ (Sum.inl a)) (σ (Sum.inr b')) = B a b'
        simp only [hσ_inl, B, Matrix.of_apply]
      · change M (σ (Sum.inr b)) (σ (Sum.inl a')) = B a' b
        simp only [hσ_inl, B, Matrix.of_apply]
        exact hM.apply _ _
      · change M (σ (Sum.inr b)) (σ (Sum.inr b')) = D b b'
        simp only [D, Matrix.of_apply]
    let _ : Invertible A := hA.isUnit.invertible
    let S : Matrix (Fin (r + 1 - k)) (Fin (r + 1 - k)) ℝ := D - Bᵀ * ⅟A * B
    have hN_det : N.det = M.det := Matrix.det_submatrix_equiv_self σ M
    have hS_det_eq : M.det = A.det * S.det := by
      rw [← hN_det, hN_blocks, Matrix.det_fromBlocks₁₁]
    have hS_symm : S.IsSymm := by
      have hD_symm : D.IsSymm := by ext i j; simp [D, hM.apply]
      have hA_inv_symm : (⅟A).IsSymm := by
        rw [Matrix.invOf_eq_nonsing_inv, Matrix.IsSymm, Matrix.transpose_nonsing_inv]
        exact congrArg Inv.inv hA.1.isSymm
      ext i j
      rw [Matrix.transpose_apply]
      simp only [S, Matrix.sub_apply]
      rw [hD_symm.apply]
      have hquad : (Bᵀ * ⅟A * B) j i = (Bᵀ * ⅟A * B) i j := by
        calc
          (Bᵀ * ⅟A * B) j i = ((Bᵀ * ⅟A * B)ᵀ) i j := rfl
          _ = (Bᵀ * (⅟A)ᵀ * B) i j := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
                Matrix.mul_assoc]
          _ = (Bᵀ * ⅟A * B) i j := by rw [hA_inv_symm.eq]
      linarith
    have hk_eq : k + 1 = r + 1 := by
      by_contra hne
      have hk_succ_lt : k + 1 < r + 1 := lt_of_le_of_ne hk_lt hne
      have hS_diag : ∀ j : Fin (r + 1 - k), S j j = 0 := by
        intro j
        let κ : Fin k ⊕ Unit → Fin k ⊕ Fin (r + 1 - k) :=
          Sum.elim Sum.inl (fun _ ↦ Sum.inr j)
        have hκ_inj : Function.Injective κ := by
          intro x y hxy
          rcases x with a | u <;> rcases y with a' | u'
          · exact congrArg Sum.inl (Sum.inl.inj hxy)
          · cases hxy
          · cases hxy
          · cases u; cases u'; rfl
        let e_k : Fin (k + 1) ≃ Fin k ⊕ Unit :=
          { toFun := Fin.lastCases (Sum.inr ()) Sum.inl
            invFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last k)
            left_inv := fun i ↦ by refine Fin.lastCases ?_ (fun j' ↦ ?_) i <;> simp
            right_inv := fun x ↦ by
              rcases x with a | u
              · simp
              · cases u; simp }
        let ι_j : Fin (k + 1) → Fin (r + 1) := σ ∘ κ ∘ e_k
        have hι_j_inj : Function.Injective ι_j :=
          σ.injective.comp (hκ_inj.comp e_k.injective)
        have h_sub_eq :
            N.submatrix κ κ =
              Matrix.fromBlocks A (Matrix.replicateCol Unit (fun a ↦ B a j))
                (Matrix.replicateRow Unit (fun a ↦ B a j)) (Matrix.of fun _ _ ↦ D j j) := by
          ext x y
          rcases x with a | u <;> rcases y with a' | u'
          · change M (σ (Sum.inl a)) (σ (Sum.inl a')) = A a a'
            simp only [hσ_inl, A, Matrix.submatrix_apply]
          · cases u'
            change M (σ (Sum.inl a)) (σ (Sum.inr j)) = B a j
            simp only [hσ_inl, B, Matrix.of_apply]
          · cases u
            change M (σ (Sum.inr j)) (σ (Sum.inl a')) = B a' j
            simp only [hσ_inl, B, Matrix.of_apply]
            exact hM.apply _ _
          · cases u; cases u'
            change M (σ (Sum.inr j)) (σ (Sum.inr j)) = D j j
            simp only [D, Matrix.of_apply]
        have h_det_j : (M.submatrix ι_j ι_j).det = A.det * S j j := by
          have h1 : (M.submatrix ι_j ι_j).det = (N.submatrix κ κ).det :=
            Matrix.det_submatrix_equiv_self e_k (N.submatrix κ κ)
          rw [h1, h_sub_eq, Matrix.det_fromBlocks₁₁,
            Matrix.det_unique ((Matrix.of fun _ _ : Unit ↦ D j j) -
              Matrix.replicateRow Unit (fun a ↦ B a j) * ⅟A *
                Matrix.replicateCol Unit (fun a ↦ B a j))]
          simp only [S, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
            Finset.sum_mul]
        have h_nonneg : 0 ≤ A.det * S j j := by
          rw [← h_det_j]
          exact hmin (k + 1) hk_succ_lt.le ι_j hι_j_inj
        have h_nonpos : A.det * S j j ≤ 0 := by
          by_contra hpos
          push Not at hpos
          have hmem : k + 1 ∈ S_k :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_succ_lt, ι_j, hι_j_inj,
              by rwa [h_det_j]⟩
          have hle : k + 1 ≤ k := hle_max (k + 1) hmem
          omega
        exact le_antisymm (nonpos_of_mul_nonpos_right h_nonpos hι_det)
          (nonneg_of_mul_nonneg_right h_nonneg hι_det)
      have hS_off : ∀ j₁ j₂ : Fin (r + 1 - k), j₁ ≠ j₂ → S j₁ j₂ = 0 := by
        intro j₁ j₂ hj
        let κ : Fin k ⊕ Fin 2 → Fin k ⊕ Fin (r + 1 - k) :=
          Sum.elim Sum.inl (fun u : Fin 2 ↦ Sum.inr (![j₁, j₂] u))
        have hκ_inj : Function.Injective κ := by
          intro x y hxy
          rcases x with a | u <;> rcases y with a' | u'
          · exact congrArg Sum.inl (Sum.inl.inj hxy)
          · cases hxy
          · cases hxy
          · have hu : (![j₁, j₂] u) = ![j₁, j₂] u' := Sum.inr.inj hxy
            fin_cases u <;> fin_cases u'
            · rfl
            · exact absurd hu hj
            · exact absurd hu.symm hj
            · rfl
        let e_k2 : Fin (k + 2) ≃ Fin k ⊕ Fin 2 :=
          { toFun := Fin.lastCases (Sum.inr 1) (Fin.lastCases (Sum.inr 0) Sum.inl)
            invFun := Sum.elim (fun a ↦ a.castSucc.castSucc)
              (fun u ↦ if u = 0 then (Fin.last k).castSucc else Fin.last (k + 1))
            left_inv := fun i ↦ by
              refine Fin.lastCases ?_ (fun i' ↦ ?_) i
              · simp
              · refine Fin.lastCases ?_ (fun a ↦ ?_) i' <;> simp
            right_inv := fun x ↦ by
              rcases x with a | u
              · simp
              · fin_cases u <;> simp }
        let ι₂ : Fin (k + 2) → Fin (r + 1) := σ ∘ κ ∘ e_k2
        have hι₂_inj : Function.Injective ι₂ :=
          σ.injective.comp (hκ_inj.comp e_k2.injective)
        let B₂ : Matrix (Fin k) (Fin 2) ℝ := Matrix.of fun a u ↦ B a (![j₁, j₂] u)
        let D₂ : Matrix (Fin 2) (Fin 2) ℝ := D.submatrix ![j₁, j₂] ![j₁, j₂]
        have h_sub_eq : N.submatrix κ κ = Matrix.fromBlocks A B₂ B₂ᵀ D₂ := by
          ext x y
          rcases x with a | u <;> rcases y with a' | u'
          · change M (σ (Sum.inl a)) (σ (Sum.inl a')) = A a a'
            simp only [hσ_inl, A, Matrix.submatrix_apply]
          · change M (σ (Sum.inl a)) (σ (Sum.inr (![j₁, j₂] u'))) = B₂ a u'
            simp only [hσ_inl, B₂, B, Matrix.of_apply]
          · change M (σ (Sum.inr (![j₁, j₂] u))) (σ (Sum.inl a')) = B₂ a' u
            simp only [hσ_inl, B₂, B, Matrix.of_apply]
            exact hM.apply _ _
          · change M (σ (Sum.inr (![j₁, j₂] u))) (σ (Sum.inr (![j₁, j₂] u'))) = D₂ u u'
            simp only [D₂, D, Matrix.submatrix_apply, Matrix.of_apply]
        have h_schur_eq : D₂ - B₂ᵀ * ⅟A * B₂ = S.submatrix ![j₁, j₂] ![j₁, j₂] := by
          ext u v
          simp only [S, D₂, B₂, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
        have h_det_2 :
            (M.submatrix ι₂ ι₂).det = A.det * (S.submatrix ![j₁, j₂] ![j₁, j₂]).det := by
          have h1 : (M.submatrix ι₂ ι₂).det = (N.submatrix κ κ).det :=
            Matrix.det_submatrix_equiv_self e_k2 (N.submatrix κ κ)
          rw [h1, h_sub_eq, Matrix.det_fromBlocks₁₁, h_schur_eq]
        have h_nonneg : 0 ≤ A.det * (S.submatrix ![j₁, j₂] ![j₁, j₂]).det := by
          rw [← h_det_2]
          exact hmin (k + 2) (Nat.succ_le_of_lt hk_succ_lt) ι₂ hι₂_inj
        have h2_nonneg : 0 ≤ (S.submatrix ![j₁, j₂] ![j₁, j₂]).det :=
          nonneg_of_mul_nonneg_right h_nonneg hι_det
        rw [Matrix.det_fin_two] at h2_nonneg
        simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          hS_diag j₁, hS_diag j₂, mul_zero, zero_sub, hS_symm.apply j₂ j₁] at h2_nonneg
        nlinarith [sq_nonneg (S j₂ j₁), hS_symm.apply j₂ j₁]
      have hS_zero : S = 0 := by
        ext j₁ j₂
        by_cases h : j₁ = j₂
        · subst h; exact hS_diag j₁
        · exact hS_off j₁ j₂ h
      have h_nonempty : Nonempty (Fin (r + 1 - k)) := ⟨⟨0, by omega⟩⟩
      have hS_det_zero : S.det = 0 := by
        rw [hS_zero, Matrix.det_zero]
      rw [hS_det_eq, hS_det_zero, mul_zero] at hdet
      exact lt_irrefl 0 hdet
    let e_one : Fin 1 ≃ Fin (r + 1 - k) := finCongr (by omega)
    let S₁ : Matrix (Fin 1) (Fin 1) ℝ := S.submatrix e_one e_one
    have hS₁_det : S₁.det = S.det := Matrix.det_submatrix_equiv_self e_one S
    have hS₁_pos : 0 < S₁ 0 0 := by
      have h1 : 0 < A.det * S₁.det := by rw [hS₁_det, ← hS_det_eq]; exact hdet
      have h2 : 0 < S₁.det := pos_of_mul_pos_right h1 hι_det.le
      simpa [Matrix.det_fin_one] using h2
    have hS₁_pd : S₁.PosDef := posDef_of_fin_one hS₁_pos
    have hS_pd : S.PosDef := by
      simpa [S₁, Matrix.submatrix_submatrix] using hS₁_pd.submatrix e_one.symm.injective
    have hN_psd : N.PosSemidef := by
      rw [hN_blocks]
      have hB_star : Bᴴ = Bᵀ := Matrix.conjTranspose_eq_transpose_of_trivial B
      rw [← hB_star]
      refine (Matrix.PosDef.fromBlocks₁₁ B D hA).mpr ?_
      have hinv : ⅟A = A⁻¹ := Matrix.invOf_eq_nonsing_inv A
      rw [hB_star, ← hinv]
      exact hS_pd.posSemidef
    have hN_pd : N.PosDef :=
      (hN_psd.posDef_iff_det_ne_zero).mpr (by rw [hN_det]; exact hdet.ne')
    simpa [N] using hN_pd.submatrix σ.symm.injective
termination_by r => r
decreasing_by
  rw [← hk_def]
  exact hk_lt

private noncomputable def borderMatrix {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (b : Fin r → ℝ) (c : ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases c (fun j' ↦ b j') j)
      (fun i' ↦ Fin.lastCases (b i') (fun j' ↦ M i' j') j)
      i

private lemma det_borderMatrix {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.PosDef)
    (b : Fin r → ℝ) (c : ℝ) :
    (borderMatrix M b c).det = M.det * (c - b ⬝ᵥ (M⁻¹ *ᵥ b)) := by
  let e : Fin r ⊕ Unit ≃ Fin (r + 1) :=
    { toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last r)
      invFun := Fin.lastCases (Sum.inr ()) Sum.inl
      left_inv := fun x ↦ by
        rcases x with i | u
        · simp
        · fin_cases u; simp
      right_inv := fun i ↦ by refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp }
  have hsub :
      (borderMatrix M b c).submatrix e e =
        Matrix.fromBlocks M (Matrix.replicateCol Unit b) (Matrix.replicateRow Unit b)
          (Matrix.of fun _ _ ↦ c) := by
    ext x y
    rcases x with i | u <;> rcases y with j | v
    · simp [borderMatrix, e]
    · fin_cases v; simp [borderMatrix, e]
    · fin_cases u; simp [borderMatrix, e]
    · fin_cases u; fin_cases v; simp [borderMatrix, e]
  let _ : Invertible M := hM.isUnit.invertible
  rw [← Matrix.det_submatrix_equiv_self e (borderMatrix M b c), hsub, Matrix.det_fromBlocks₁₁,
    Matrix.det_unique ((Matrix.of fun _ _ : Unit ↦ c) -
      Matrix.replicateRow Unit b * ⅟M * Matrix.replicateCol Unit b)]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.replicateRow_apply,
    Matrix.replicateCol_apply, Matrix.invOf_eq_nonsing_inv, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private noncomputable def borderMatrixTwo {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (b₁ b₂ : Fin r → ℝ) (c₁₁ c₁₂ c₂₂ : ℝ) :
    Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ :=
  borderMatrix (borderMatrix M b₁ c₁₁) (Fin.snoc b₂ c₁₂) c₂₂

private lemma det_borderMatrixTwo {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.PosDef)
    (b₁ b₂ : Fin r → ℝ) (c₁₁ c₁₂ c₂₂ : ℝ) :
    (borderMatrixTwo M b₁ b₂ c₁₁ c₁₂ c₂₂).det =
      M.det *
        ((c₁₁ - b₁ ⬝ᵥ (M⁻¹ *ᵥ b₁)) * (c₂₂ - b₂ ⬝ᵥ (M⁻¹ *ᵥ b₂)) -
          (c₁₂ - b₁ ⬝ᵥ (M⁻¹ *ᵥ b₂)) ^ 2) := by
  let e : Fin r ⊕ Fin 2 ≃ Fin (r + 2) :=
    { toFun := Sum.elim (fun i ↦ i.castSucc.castSucc)
        (fun u ↦ if u = 0 then (Fin.last r).castSucc else Fin.last (r + 1))
      invFun := Fin.lastCases (Sum.inr 1) (Fin.lastCases (Sum.inr 0) Sum.inl)
      left_inv := fun x ↦ by
        rcases x with i | u
        · simp
        · fin_cases u <;> simp
      right_inv := fun i ↦ by
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simp
        · refine Fin.lastCases ?_ (fun j ↦ ?_) i' <;> simp }
  let B : Matrix (Fin r) (Fin 2) ℝ := Matrix.of fun i u ↦ if u = 0 then b₁ i else b₂ i
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c₁₁, c₁₂], ![c₁₂, c₂₂]]
  have hsub :
      (borderMatrixTwo M b₁ b₂ c₁₁ c₁₂ c₂₂).submatrix e e =
        Matrix.fromBlocks M B Bᵀ D := by
    ext x y
    rcases x with i | u <;> rcases y with j | v
    · simp [borderMatrixTwo, borderMatrix, e]
    · fin_cases v <;> simp [borderMatrixTwo, borderMatrix, e, B]
    · fin_cases u <;> simp [borderMatrixTwo, borderMatrix, e, B]
    · fin_cases u <;> fin_cases v <;> simp [borderMatrixTwo, borderMatrix, e, D]
  let _ : Invertible M := hM.isUnit.invertible
  have hM_inv_symm : M⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv]
    exact congrArg Inv.inv hM.1.isSymm
  have hquad_comm : b₂ ⬝ᵥ (M⁻¹ *ᵥ b₁) = b₁ ⬝ᵥ (M⁻¹ *ᵥ b₂) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hM_inv_symm.apply j i]
    ring
  rw [← Matrix.det_submatrix_equiv_self e (borderMatrixTwo M b₁ b₂ c₁₁ c₁₂ c₂₂), hsub,
    Matrix.det_fromBlocks₁₁, Matrix.det_fin_two]
  have h00 : (D - Bᵀ * ⅟M * B) 0 0 = c₁₁ - b₁ ⬝ᵥ (M⁻¹ *ᵥ b₁) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, B, D,
      Matrix.of_apply, Matrix.cons_val_zero, ↓reduceIte, Matrix.invOf_eq_nonsing_inv,
      dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h11 : (D - Bᵀ * ⅟M * B) 1 1 = c₂₂ - b₂ ⬝ᵥ (M⁻¹ *ᵥ b₂) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, B, D,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, one_ne_zero, ↓reduceIte,
      Matrix.invOf_eq_nonsing_inv, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h01 : (D - Bᵀ * ⅟M * B) 0 1 = c₁₂ - b₁ ⬝ᵥ (M⁻¹ *ᵥ b₂) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, B, D,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero, ↓reduceIte,
      Matrix.invOf_eq_nonsing_inv, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h10 : (D - Bᵀ * ⅟M * B) 1 0 = c₁₂ - b₁ ⬝ᵥ (M⁻¹ *ᵥ b₂) := by
    rw [← hquad_comm]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, B, D,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, one_ne_zero, ↓reduceIte,
      Matrix.invOf_eq_nonsing_inv, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h00, h11, h01, h10]
  ring

private lemma basepointGramMatrix_snoc {X : Type*} [PseudoMetricSpace X] {r : ℕ}
    (x₀ : X) (s : Fin r → X) (x : X) :
    basepointGramMatrix x₀ (Fin.snoc s x) =
      borderMatrix (basepointGramMatrix x₀ s)
        (fun i ↦ basepointGramEntry x₀ (s i) x) (basepointGramEntry x₀ x x) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [borderMatrix]
  · simp [borderMatrix, basepointGramEntry_comm]
  · simp [borderMatrix]
  · simp [borderMatrix]

private lemma basepointGramMatrix_snoc_snoc {X : Type*} [PseudoMetricSpace X] {r : ℕ}
    (x₀ : X) (s : Fin r → X) (x y : X) :
    basepointGramMatrix x₀ (Fin.snoc (Fin.snoc s x) y) =
      borderMatrixTwo (basepointGramMatrix x₀ s)
        (fun i ↦ basepointGramEntry x₀ (s i) x) (fun i ↦ basepointGramEntry x₀ (s i) y)
        (basepointGramEntry x₀ x x) (basepointGramEntry x₀ x y) (basepointGramEntry x₀ y y) := by
  rw [basepointGramMatrix_snoc, basepointGramMatrix_snoc, borderMatrixTwo]
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp

private noncomputable def HasPosGramMinor {X : Type*} [PseudoMetricSpace X]
    (x₀ : X) (r : ℕ) : Prop :=
  ∃ s : Fin r → X, 0 < (basepointGramMatrix x₀ s).det

/-- **Morgan's Theorem (1974).** A metric space $(X, d)$ admits an isometric embedding into
$n$-dimensional Euclidean space `EuclideanSpace ℝ (Fin n)` if and only if $X$ is $k$-flat for every
$1 \le k \le n$ and has vanishing basepoint Gram determinants on all $(n + 2)$-tuples and
$(n + 3)$-tuples (`Metric.HasEuclideanDimensionAtMost X n` and
`Metric.HasEuclideanDimensionAtMost X (n + 1)`). -/
theorem exists_isometry_euclideanSpace_iff {X : Type*} [MetricSpace X] (n : ℕ) :
    (∃ f : X → EuclideanSpace ℝ (Fin n), Isometry f) ↔
      (∀ k : ℕ, 1 ≤ k → k ≤ n → IsKFlat X k) ∧
        HasEuclideanDimensionAtMost X n ∧ HasEuclideanDimensionAtMost X (n + 1) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun k _ _ x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [basepointGramMatrix_eq_gram_of_isometry hf]
      exact (Matrix.posSemidef_gram ℝ (fun i : Fin k ↦ f (x i.succ) - f (x 0))).det_nonneg
    · rw [basepointGramMatrix_eq_gram_of_isometry hf]
      by_contra hne
      have hli := Matrix.det_gram_ne_zero_iff_linearIndependent.mp hne
      have hcard := hli.fintype_card_le_finrank
      simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
      omega
    · rw [basepointGramMatrix_eq_gram_of_isometry hf]
      by_contra hne
      have hli := Matrix.det_gram_ne_zero_iff_linearIndependent.mp hne
      have hcard := hli.fintype_card_le_finrank
      simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
      omega
  · rintro ⟨hflat, hdim₁, hdim₂⟩
    classical
    by_cases hempty : IsEmpty X
    · exact ⟨isEmptyElim, fun x ↦ isEmptyElim x⟩
    rw [not_isEmpty_iff] at hempty
    obtain ⟨x₀⟩ := hempty
    have hdet_nonneg : ∀ (m : ℕ) (_ : m ≤ n) (t : Fin m → X),
        0 ≤ (basepointGramMatrix x₀ t).det := by
      intro m hm t
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · rw [Matrix.det_isEmpty]
        exact zero_le_one
      · have h := hflat m hm_pos hm (Fin.cases x₀ t)
        simpa only [Fin.cases_zero, Fin.cases_succ] using h
    let R_set : Finset ℕ := (Finset.range (n + 1)).filter (HasPosGramMinor x₀)
    have h0_mem : 0 ∈ R_set := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), Fin.elim0, ?_⟩
      rw [Matrix.det_isEmpty]
      exact zero_lt_one
    set r : ℕ := R_set.max' ⟨0, h0_mem⟩ with hr_def
    have hr_mem : r ∈ R_set := by
      rw [hr_def]
      exact Finset.max'_mem R_set ⟨0, h0_mem⟩
    have hr_mem' := Finset.mem_filter.mp hr_mem
    have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem'.1)
    obtain ⟨s, hs_det⟩ := hr_mem'.2
    have h_max_zero : ∀ (m : ℕ), r < m → m ≤ n + 2 → ∀ (t : Fin m → X),
        (basepointGramMatrix x₀ t).det = 0 := by
      intro m hrm hmn t
      by_cases hle_n : m ≤ n
      · have h_nonneg := hdet_nonneg m hle_n t
        have h_nonpos : (basepointGramMatrix x₀ t).det ≤ 0 := by
          by_contra hpos
          push Not at hpos
          have hm_mem : m ∈ R_set :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle_n), t, hpos⟩
          have hle : m ≤ r := by
            rw [hr_def]
            exact Finset.le_max' R_set m hm_mem
          omega
        exact le_antisymm h_nonpos h_nonneg
      · have hm_cases : m = n + 1 ∨ m = n + 2 := by omega
        rcases hm_cases with rfl | rfl
        · have h := hdim₁ (Fin.cases x₀ t)
          simpa only [Fin.cases_zero, Fin.cases_succ] using h
        · have h := hdim₂ (Fin.cases x₀ t)
          simpa only [Fin.cases_zero, Fin.cases_succ] using h
    let M : Matrix (Fin r) (Fin r) ℝ := basepointGramMatrix x₀ s
    have hM_pd : M.PosDef := by
      refine posDef_of_principal_minors_nonneg (isSymm_basepointGramMatrix x₀ s)
        (fun m hm ι _ ↦ ?_) hs_det
      have hsub : M.submatrix ι ι = basepointGramMatrix x₀ (s ∘ ι) := rfl
      rw [hsub]
      exact hdet_nonneg m (hm.trans hr_le) (s ∘ ι)
    let hM_herm : M.IsHermitian := hM_pd.isHermitian
    let U : Matrix (Fin r) (Fin r) ℝ := (hM_herm.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
    let d : Fin r → ℝ := hM_herm.eigenvalues
    have hd_pos : ∀ i : Fin r, 0 < d i := hM_pd.eigenvalues_pos
    have hU_star_mul : Uᵀ * U = 1 := Unitary.coe_star_mul_self hM_herm.eigenvectorUnitary
    have hU_mul_star : U * Uᵀ = 1 := Unitary.coe_mul_star_self hM_herm.eigenvectorUnitary
    have hM_spec : M = U * Matrix.diagonal d * Uᵀ := by
      simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hM_herm.spectral_theorem
    have hM_inv : M⁻¹ = U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ := by
      refine Matrix.inv_eq_right_inv ?_
      calc
        M * (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ)
            = U * Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ := by
              rw [hM_spec]
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹)) * Uᵀ := by
              rw [hU_star_mul, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = U * 1 * Uᵀ := by
              congr 2
              ext i j
              by_cases h : i = j
              · subst h; simp [(hd_pos i).ne']
              · simp [h]
        _ = 1 := by rw [Matrix.mul_one, hU_mul_star]
    let φ : X → Fin r → ℝ := fun x i ↦
      (Real.sqrt (d i))⁻¹ * ∑ j : Fin r, U j i * basepointGramEntry x₀ (s j) x
    let f : X → EuclideanSpace ℝ (Fin n) := fun x ↦
      WithLp.toLp 2 fun m : Fin n ↦ if hm : (m : ℕ) < r then φ x ⟨m, hm⟩ else 0
    have h_inner_eq_quad : ∀ x y : X,
        ⟪f x, f y⟫_ℝ =
          (fun j ↦ basepointGramEntry x₀ (s j) x) ⬝ᵥ
            (M⁻¹ *ᵥ (fun k ↦ basepointGramEntry x₀ (s k) y)) := by
      intro x y
      have h_sum_n :
          ⟪f x, f y⟫_ℝ = ∑ i : Fin r, φ x i * φ y i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, f]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (Fin.castLE hr_le) Finset.univ))]
        · rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hr_le hab)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : ((Fin.castLE hr_le i : Fin n) : ℕ) < r := i.isLt
          split_ifs
          have hidx : (⟨((Fin.castLE hr_le i : Fin n) : ℕ), hi⟩ : Fin r) = i := rfl
          rw [hidx]
          ring
        · intro m _ hm
          have hnot : ¬ (m : ℕ) < r := fun hlt ↦
            hm (Finset.mem_image.mpr ⟨⟨m, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          split_ifs
          ring
      rw [h_sum_n, hM_inv]
      simp only [φ, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      calc
        ∑ i : Fin r,
            ((Real.sqrt (d i))⁻¹ * ∑ j : Fin r, U j i * basepointGramEntry x₀ (s j) x) *
              ((Real.sqrt (d i))⁻¹ * ∑ k : Fin r, U k i * basepointGramEntry x₀ (s k) y)
            = ∑ i : Fin r, ∑ j : Fin r,
                basepointGramEntry x₀ (s j) x *
                  (U j i * (d i)⁻¹ * ∑ k : Fin r, U k i * basepointGramEntry x₀ (s k) y) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hsqrt : (Real.sqrt (d i))⁻¹ * (Real.sqrt (d i))⁻¹ = (d i)⁻¹ := by
                rw [← mul_inv, Real.mul_self_sqrt (hd_pos i).le]
              have hrew :
                  ((Real.sqrt (d i))⁻¹ * ∑ j : Fin r, U j i * basepointGramEntry x₀ (s j) x) *
                      ((Real.sqrt (d i))⁻¹ * ∑ k : Fin r, U k i * basepointGramEntry x₀ (s k) y) =
                    (∑ j : Fin r, U j i * basepointGramEntry x₀ (s j) x) *
                      ((d i)⁻¹ * ∑ k : Fin r, U k i * basepointGramEntry x₀ (s k) y) := by
                rw [← hsqrt]; ring
              rw [hrew, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
        _ = ∑ j : Fin r, basepointGramEntry x₀ (s j) x *
              ∑ i : Fin r,
                U j i * (d i)⁻¹ * ∑ k : Fin r, U k i * basepointGramEntry x₀ (s k) y := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
        _ = ∑ j : Fin r, basepointGramEntry x₀ (s j) x *
              ∑ k : Fin r, (∑ i : Fin r, U j i * (d i)⁻¹ * U k i) *
                basepointGramEntry x₀ (s k) y := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              congr 1
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
    have h_inner_self : ∀ x : X, ⟪f x, f x⟫_ℝ = basepointGramEntry x₀ x x := by
      intro x
      have h0 := h_max_zero (r + 1) (Nat.lt_succ_self r) (by omega) (Fin.snoc s x)
      rw [basepointGramMatrix_snoc, det_borderMatrix hM_pd, ← h_inner_eq_quad x x] at h0
      have hsub : basepointGramEntry x₀ x x - ⟪f x, f x⟫_ℝ = 0 :=
        (mul_eq_zero.mp h0).resolve_left hs_det.ne'
      linarith
    have h_inner : ∀ x y : X, ⟪f x, f y⟫_ℝ = basepointGramEntry x₀ x y := by
      intro x y
      have h0 := h_max_zero (r + 2) (by omega) (by omega) (Fin.snoc (Fin.snoc s x) y)
      rw [basepointGramMatrix_snoc_snoc, det_borderMatrixTwo hM_pd,
        ← h_inner_eq_quad x x, ← h_inner_eq_quad y y, ← h_inner_eq_quad x y,
        h_inner_self x, h_inner_self y] at h0
      have hsub : -((basepointGramEntry x₀ x y - ⟪f x, f y⟫_ℝ) ^ 2) = 0 := by
        have hfac := (mul_eq_zero.mp h0).resolve_left hs_det.ne'
        linarith
      have hsq0 : (basepointGramEntry x₀ x y - ⟪f x, f y⟫_ℝ) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp hsq0]
    refine ⟨f, Isometry.of_dist_eq fun x y ↦ ?_⟩
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) dist_nonneg, norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq (f x), ← real_inner_self_eq_norm_sq (f y),
      h_inner x x, h_inner y y, h_inner x y, dist_sq_eq_basepointGramEntry x₀ x y]
    ring

/-- Comparison-cosine formulation of Morgan's theorem: isometric embeddability into
`EuclideanSpace ℝ (Fin n)` is equivalent to nonnegativity of the comparison-cosine Gram
determinants up to order $n$ and vanishing in orders $n + 1$ and $n + 2$. -/
theorem exists_isometry_euclideanSpace_iff_comparisonCos {X : Type*} [MetricSpace X] (n : ℕ) :
    (∃ f : X → EuclideanSpace ℝ (Fin n), Isometry f) ↔
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        ∀ x : Fin (k + 1) → X,
          0 ≤ (comparisonCosGramMatrix (x 0) (fun i : Fin k ↦ x i.succ)).det) ∧
      (∀ x : Fin (n + 2) → X,
        (comparisonCosGramMatrix (x 0) (fun i : Fin (n + 1) ↦ x i.succ)).det = 0) ∧
      (∀ x : Fin (n + 3) → X,
        (comparisonCosGramMatrix (x 0) (fun i : Fin (n + 2) ↦ x i.succ)).det = 0) := by
  simpa only [comparisonCosGramMatrix_eq_basepointGramMatrix, isKFlat_iff,
    hasEuclideanDimensionAtMost_iff] using exists_isometry_euclideanSpace_iff (X := X) n

/-- Finite-cardinality specialization of Morgan's theorem: a metric space $X$ with
$|X| \le n + 2$ embeds isometrically into `EuclideanSpace ℝ (Fin n)` if and only if $X$ is
$k$-flat for $1 \le k \le n$ and `Metric.HasEuclideanDimensionAtMost X n` holds. -/
theorem exists_isometry_euclideanSpace_iff_of_card_le {X : Type*} [MetricSpace X] [Fintype X]
    {n : ℕ} (hcard : Fintype.card X ≤ n + 2) :
    (∃ f : X → EuclideanSpace ℝ (Fin n), Isometry f) ↔
      (∀ k : ℕ, 1 ≤ k → k ≤ n → IsKFlat X k) ∧ HasEuclideanDimensionAtMost X n := by
  rw [exists_isometry_euclideanSpace_iff]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, ?_⟩⟩
  exact hasEuclideanDimensionAtMost_of_card_le (by omega)

end MorganTheorem

/-! ### 4. Non-Vacuity and Sharpness Examples -/

section Sharpness

/-- Every $n$-dimensional Euclidean space `EuclideanSpace ℝ (Fin n)` is $k$-flat for every
$k \in \mathbb{N}$. -/
theorem isKFlat_euclideanSpace (n k : ℕ) : IsKFlat (EuclideanSpace ℝ (Fin n)) k := by
  intro x
  rw [basepointGramMatrix_eq_gram_of_isometry isometry_id]
  exact (Matrix.posSemidef_gram ℝ (fun i : Fin k ↦ x i.succ - x 0)).det_nonneg

/-- Every $n$-dimensional Euclidean space `EuclideanSpace ℝ (Fin n)` has Euclidean dimension at
most $n$. -/
theorem hasEuclideanDimensionAtMost_euclideanSpace (n : ℕ) :
    HasEuclideanDimensionAtMost (EuclideanSpace ℝ (Fin n)) n :=
  ((exists_isometry_euclideanSpace_iff n).mp ⟨id, isometry_id⟩).2.1

/-- The two-point unit-distance subspace `{x : ℝ // x = 0 ∨ x = 1}` embeds isometrically into
`EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_isometry_twoPoint_euclideanSpace_one :
    ∃ f : {x : ℝ // x = 0 ∨ x = 1} → EuclideanSpace ℝ (Fin 1), Isometry f := by
  refine ⟨fun p ↦ WithLp.toLp 2 fun _ ↦ p.val, Isometry.of_dist_eq fun p q ↦ ?_⟩
  rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

/-- The two-point unit-distance subspace `{x : ℝ // x = 0 ∨ x = 1}` does not embed isometrically
into `EuclideanSpace ℝ (Fin 0)`. -/
theorem not_exists_isometry_twoPoint_euclideanSpace_zero :
    ¬ ∃ f : {x : ℝ // x = 0 ∨ x = 1} → EuclideanSpace ℝ (Fin 0), Isometry f := by
  rintro ⟨f, hf⟩
  let p₀ : {x : ℝ // x = 0 ∨ x = 1} := ⟨0, Or.inl rfl⟩
  let p₁ : {x : ℝ // x = 0 ∨ x = 1} := ⟨1, Or.inr rfl⟩
  have h1 : dist (f p₀) (f p₁) = dist p₀ p₁ := hf.dist_eq p₀ p₁
  have h0 : f p₀ = f p₁ := Subsingleton.elim _ _
  rw [h0, dist_self] at h1
  simp [p₀, p₁, Subtype.dist_eq] at h1

end Sharpness

end Metric

end
