module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Dimension-Normalized Frobenius Inner Product and Norm

Dimension-normalized Frobenius inner product
$\langle A, B \rangle_{F,p} = p^{-1} \mathrm{tr}(A^\top B)$ and squared norm
$\|A\|_{F,p}^2 = p^{-1} \mathrm{tr}(A^\top A)$ on square real matrices, with bilinearity,
Cauchy–Schwarz, Pythagorean identity-centering decomposition, rank-one outer product formulas,
and Euclidean spectral operator-norm domination (Ledoit and Wolf 2004).

## Main declarations

* `Matrix.scaledFrobeniusInner`, `Matrix.scaledFrobeniusInner_def`,
  `Matrix.scaledFrobeniusInner_apply`, `Matrix.scaledFrobeniusInner_comm`,
  `Matrix.scaledFrobeniusInner_add_left`, `Matrix.scaledFrobeniusInner_add_right`,
  `Matrix.scaledFrobeniusInner_sum_left`, `Matrix.scaledFrobeniusInner_sum_right`,
  `Matrix.scaledFrobeniusInner_smul_left`, `Matrix.scaledFrobeniusInner_smul_right`,
  `Matrix.scaledFrobeniusInner_sub_left`, `Matrix.scaledFrobeniusInner_sub_right`,
  `Matrix.scaledFrobeniusInner_one_right`, `Matrix.scaledFrobeniusInner_one_left`,
  `Matrix.scaledFrobeniusInner_one_self`, `Matrix.scaledFrobeniusInner_sub_scaled_trace_one`:
  definition, bilinearity, and trace/identity orthogonality identities.
* `Matrix.scaledFrobeniusNormSq`, `Matrix.scaledFrobeniusNormSq_def`,
  `Matrix.scaledFrobeniusNormSq_eq_inner`, `Matrix.scaledFrobeniusNormSq_eq_sum_sq`,
  `Matrix.scaledFrobeniusNormSq_nonneg`, `Matrix.scaledFrobeniusNormSq_eq_zero_iff`,
  `Matrix.scaledFrobeniusNormSq_smul`, `Matrix.scaledFrobeniusNormSq_neg`,
  `Matrix.scaledFrobeniusNormSq_one`, `Matrix.scaledFrobeniusNormSq_add`,
  `Matrix.scaledFrobeniusNormSq_sub`, `Matrix.scaledFrobeniusInner_sq_le`,
  `Matrix.scaledFrobeniusNormSq_add_le`, `Matrix.scaledFrobeniusNormSq_eq_sub_sq_add`:
  norm-squared identities, Cauchy–Schwarz, and Pythagorean decomposition around `c • 1`.
* `Matrix.scaledFrobeniusInner_vecMulVec`, `Matrix.scaledFrobeniusNormSq_vecMulVec`,
  `Matrix.scaledFrobeniusInner_vecMulVec_right`, `Matrix.scaledFrobeniusNormSq_le_l2_opNorm_sq`,
  `Matrix.abs_scaledFrobeniusInner_vecMulVec_le`:
  rank-one `vecMulVec` evaluation and spectral operator-norm bounds.

## References

* Javier Enrique Aguilar, Paul-Christian Bürkner, *Dependency-Aware Shrinkage Priors for High
  Dimensional Regression*, arXiv:2505.10715 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace

namespace Matrix

section ScaledFrobenius

variable {ι : Type*} [Fintype ι]

/-- Dimension-normalized Frobenius inner product
`⟨A, B⟩_{F,p} = (Aᵀ * B).trace / Fintype.card ι`. -/
noncomputable def scaledFrobeniusInner (A B : Matrix ι ι ℝ) : ℝ :=
  (Aᵀ * B).trace / (Fintype.card ι : ℝ)

/-- Unfolding lemma for `Matrix.scaledFrobeniusInner`. -/
theorem scaledFrobeniusInner_def (A B : Matrix ι ι ℝ) :
    scaledFrobeniusInner A B = (Aᵀ * B).trace / (Fintype.card ι : ℝ) :=
  rfl

/-- Entrywise expansion of `Matrix.scaledFrobeniusInner`. -/
theorem scaledFrobeniusInner_apply (A B : Matrix ι ι ℝ) :
    scaledFrobeniusInner A B = (∑ i : ι, ∑ j : ι, A i j * B i j) / (Fintype.card ι : ℝ) := by
  rw [scaledFrobeniusInner_def]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Symmetry of `Matrix.scaledFrobeniusInner`. -/
theorem scaledFrobeniusInner_comm (A B : Matrix ι ι ℝ) :
    scaledFrobeniusInner A B = scaledFrobeniusInner B A := by
  simp only [scaledFrobeniusInner_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Left additivity of `Matrix.scaledFrobeniusInner`. -/
theorem scaledFrobeniusInner_add_left (A₁ A₂ B : Matrix ι ι ℝ) :
    scaledFrobeniusInner (A₁ + A₂) B =
      scaledFrobeniusInner A₁ B + scaledFrobeniusInner A₂ B := by
  simp only [scaledFrobeniusInner_def, Matrix.transpose_add, Matrix.add_mul,
    Matrix.trace_add, add_div]

/-- Right additivity of `Matrix.scaledFrobeniusInner`. -/
theorem scaledFrobeniusInner_add_right (A B₁ B₂ : Matrix ι ι ℝ) :
    scaledFrobeniusInner A (B₁ + B₂) =
      scaledFrobeniusInner A B₁ + scaledFrobeniusInner A B₂ := by
  simp only [scaledFrobeniusInner_def, Matrix.mul_add, Matrix.trace_add, add_div]

/-- Left finite-sum linearity of `Matrix.scaledFrobeniusInner`. -/
theorem scaledFrobeniusInner_sum_left {α : Type*} (s : Finset α) (A : α → Matrix ι ι ℝ)
    (B : Matrix ι ι ℝ) :
    scaledFrobeniusInner (∑ a ∈ s, A a) B = ∑ a ∈ s, scaledFrobeniusInner (A a) B := by
  classical
  induction s using Finset.induction with
  | empty => simp [scaledFrobeniusInner_def]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, scaledFrobeniusInner_add_left, ih]

/-- Right finite-sum linearity of `Matrix.scaledFrobeniusInner`. -/
theorem scaledFrobeniusInner_sum_right {α : Type*} (A : Matrix ι ι ℝ) (s : Finset α)
    (B : α → Matrix ι ι ℝ) :
    scaledFrobeniusInner A (∑ a ∈ s, B a) = ∑ a ∈ s, scaledFrobeniusInner A (B a) := by
  rw [scaledFrobeniusInner_comm, scaledFrobeniusInner_sum_left]
  refine Finset.sum_congr rfl fun a _ ↦ scaledFrobeniusInner_comm _ _

/-- Left homogeneity of `Matrix.scaledFrobeniusInner`. -/
@[simp]
theorem scaledFrobeniusInner_smul_left (c : ℝ) (A B : Matrix ι ι ℝ) :
    scaledFrobeniusInner (c • A) B = c * scaledFrobeniusInner A B := by
  simp only [scaledFrobeniusInner_def, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

/-- Right homogeneity of `Matrix.scaledFrobeniusInner`. -/
@[simp]
theorem scaledFrobeniusInner_smul_right (c : ℝ) (A B : Matrix ι ι ℝ) :
    scaledFrobeniusInner A (c • B) = c * scaledFrobeniusInner A B := by
  simp only [scaledFrobeniusInner_def, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, mul_div_assoc]

/-- Left subtraction for `Matrix.scaledFrobeniusInner`. -/
theorem scaledFrobeniusInner_sub_left (A₁ A₂ B : Matrix ι ι ℝ) :
    scaledFrobeniusInner (A₁ - A₂) B =
      scaledFrobeniusInner A₁ B - scaledFrobeniusInner A₂ B := by
  simp only [scaledFrobeniusInner_def, Matrix.transpose_sub, Matrix.sub_mul,
    Matrix.trace_sub, sub_div]

/-- Right subtraction for `Matrix.scaledFrobeniusInner`. -/
theorem scaledFrobeniusInner_sub_right (A B₁ B₂ : Matrix ι ι ℝ) :
    scaledFrobeniusInner A (B₁ - B₂) =
      scaledFrobeniusInner A B₁ - scaledFrobeniusInner A B₂ := by
  simp only [scaledFrobeniusInner_def, Matrix.mul_sub, Matrix.trace_sub, sub_div]

@[simp]
theorem scaledFrobeniusInner_zero_left (B : Matrix ι ι ℝ) :
    scaledFrobeniusInner 0 B = 0 := by
  simp [scaledFrobeniusInner_def]

@[simp]
theorem scaledFrobeniusInner_zero_right (A : Matrix ι ι ℝ) :
    scaledFrobeniusInner A 0 = 0 := by
  simp [scaledFrobeniusInner_def]

/-- Inner product against the identity matrix equals the dimension-normalized trace. -/
theorem scaledFrobeniusInner_one_right [DecidableEq ι] (A : Matrix ι ι ℝ) :
    scaledFrobeniusInner A 1 = A.trace / (Fintype.card ι : ℝ) := by
  rw [scaledFrobeniusInner_def, Matrix.mul_one, Matrix.trace_transpose]

/-- Inner product with the identity matrix on the left equals the dimension-normalized trace. -/
theorem scaledFrobeniusInner_one_left [DecidableEq ι] (A : Matrix ι ι ℝ) :
    scaledFrobeniusInner 1 A = A.trace / (Fintype.card ι : ℝ) := by
  rw [scaledFrobeniusInner_comm, scaledFrobeniusInner_one_right]

/-- The identity matrix has unit scaled Frobenius inner product with itself on nonempty index
types. -/
@[simp]
theorem scaledFrobeniusInner_one_self [DecidableEq ι] [Nonempty ι] :
    scaledFrobeniusInner (1 : Matrix ι ι ℝ) 1 = 1 := by
  rw [scaledFrobeniusInner_one_right, Matrix.trace_one, div_self]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- Orthogonality of trace-centered matrices `A - (A.trace / card ι) • 1` to any scalar multiple
of `1`. -/
theorem scaledFrobeniusInner_sub_scaled_trace_one [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (c : ℝ) :
    scaledFrobeniusInner (A - (A.trace / (Fintype.card ι : ℝ)) • 1) (c • 1) = 0 := by
  rw [scaledFrobeniusInner_smul_right, scaledFrobeniusInner_sub_left,
    scaledFrobeniusInner_smul_left, scaledFrobeniusInner_one_right,
    scaledFrobeniusInner_one_self, mul_one, sub_self, mul_zero]

/-- Dimension-normalized squared Frobenius norm
`‖A‖_{F,p}^2 = (Aᵀ * A).trace / Fintype.card ι`. -/
noncomputable def scaledFrobeniusNormSq (A : Matrix ι ι ℝ) : ℝ :=
  (Aᵀ * A).trace / (Fintype.card ι : ℝ)

/-- Unfolding lemma for `Matrix.scaledFrobeniusNormSq`. -/
theorem scaledFrobeniusNormSq_def (A : Matrix ι ι ℝ) :
    scaledFrobeniusNormSq A = (Aᵀ * A).trace / (Fintype.card ι : ℝ) :=
  rfl

/-- Bridge expressing `Matrix.scaledFrobeniusNormSq` as a self inner product. -/
theorem scaledFrobeniusNormSq_eq_inner (A : Matrix ι ι ℝ) :
    scaledFrobeniusNormSq A = scaledFrobeniusInner A A :=
  rfl

/-- Entrywise sum-of-squares expansion of `Matrix.scaledFrobeniusNormSq`. -/
theorem scaledFrobeniusNormSq_eq_sum_sq (A : Matrix ι ι ℝ) :
    scaledFrobeniusNormSq A = (∑ i : ι, ∑ j : ι, A i j ^ 2) / (Fintype.card ι : ℝ) := by
  rw [scaledFrobeniusNormSq_eq_inner, scaledFrobeniusInner_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

/-- Nonnegativity of `Matrix.scaledFrobeniusNormSq`. -/
theorem scaledFrobeniusNormSq_nonneg (A : Matrix ι ι ℝ) :
    0 ≤ scaledFrobeniusNormSq A := by
  rw [scaledFrobeniusNormSq_eq_sum_sq]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Nat.cast_nonneg _)

@[simp]
theorem scaledFrobeniusNormSq_zero : scaledFrobeniusNormSq (0 : Matrix ι ι ℝ) = 0 := by
  simp [scaledFrobeniusNormSq_def]

/-- Positivity/definiteness: on a nonempty finite index type, `scaledFrobeniusNormSq A = 0` iff
`A = 0`. -/
theorem scaledFrobeniusNormSq_eq_zero_iff [Nonempty ι] (A : Matrix ι ι ℝ) :
    scaledFrobeniusNormSq A = 0 ↔ A = 0 := by
  rw [scaledFrobeniusNormSq_eq_sum_sq]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_eq_zero_iff, or_iff_left hcard]
  have hsum : (∑ i : ι, ∑ j : ι, A i j ^ 2) = 0 ↔ ∀ i : ι, (∑ j : ι, A i j ^ 2) = 0 := by
    simpa only [Finset.mem_univ, forall_true_left] using
      (Finset.sum_eq_zero_iff_of_nonneg (s := (Finset.univ : Finset ι))
        (f := fun i ↦ ∑ j : ι, A i j ^ 2)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)))
  rw [hsum]
  constructor
  · intro h
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (s := (Finset.univ : Finset ι))
      (f := fun j ↦ A i j ^ 2) (fun j _ ↦ sq_nonneg (A i j))).mp (h i) j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · intro h i
    subst h
    simp

/-- Quadratic scaling of `Matrix.scaledFrobeniusNormSq`. -/
@[simp]
theorem scaledFrobeniusNormSq_smul (c : ℝ) (A : Matrix ι ι ℝ) :
    scaledFrobeniusNormSq (c • A) = c ^ 2 * scaledFrobeniusNormSq A := by
  rw [scaledFrobeniusNormSq_eq_inner, scaledFrobeniusInner_smul_left,
    scaledFrobeniusInner_smul_right, ← scaledFrobeniusNormSq_eq_inner]
  ring

@[simp]
theorem scaledFrobeniusNormSq_neg (A : Matrix ι ι ℝ) :
    scaledFrobeniusNormSq (-A) = scaledFrobeniusNormSq A := by
  simp [scaledFrobeniusNormSq_def]

/-- On a nonempty finite index type, `scaledFrobeniusNormSq 1 = 1`. -/
@[simp]
theorem scaledFrobeniusNormSq_one [DecidableEq ι] [Nonempty ι] :
    scaledFrobeniusNormSq (1 : Matrix ι ι ℝ) = 1 :=
  scaledFrobeniusInner_one_self

/-- Expansion of `scaledFrobeniusNormSq (A + B)`. -/
theorem scaledFrobeniusNormSq_add (A B : Matrix ι ι ℝ) :
    scaledFrobeniusNormSq (A + B) =
      scaledFrobeniusNormSq A + 2 * scaledFrobeniusInner A B + scaledFrobeniusNormSq B := by
  simp only [scaledFrobeniusNormSq_eq_inner, scaledFrobeniusInner_add_left,
    scaledFrobeniusInner_add_right, scaledFrobeniusInner_comm B A]
  ring

/-- Expansion of `scaledFrobeniusNormSq (A - B)`. -/
theorem scaledFrobeniusNormSq_sub (A B : Matrix ι ι ℝ) :
    scaledFrobeniusNormSq (A - B) =
      scaledFrobeniusNormSq A - 2 * scaledFrobeniusInner A B + scaledFrobeniusNormSq B := by
  simp only [scaledFrobeniusNormSq_eq_inner, scaledFrobeniusInner_sub_left,
    scaledFrobeniusInner_sub_right, scaledFrobeniusInner_comm B A]
  ring

/-- Cauchy–Schwarz inequality for `Matrix.scaledFrobeniusInner`. -/
theorem scaledFrobeniusInner_sq_le (A B : Matrix ι ι ℝ) :
    scaledFrobeniusInner A B ^ 2 ≤ scaledFrobeniusNormSq A * scaledFrobeniusNormSq B := by
  rw [scaledFrobeniusInner_apply, scaledFrobeniusNormSq_eq_sum_sq,
    scaledFrobeniusNormSq_eq_sum_sq, div_pow, div_mul_div_comm, ← sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)
  simpa only [Fintype.sum_prod_type] using hcs

/-- Triangle inequality `scaledFrobeniusNormSq (A + B) ≤ 2 * ‖A‖² + 2 * ‖B‖²`. -/
theorem scaledFrobeniusNormSq_add_le (A B : Matrix ι ι ℝ) :
    scaledFrobeniusNormSq (A + B) ≤
      2 * scaledFrobeniusNormSq A + 2 * scaledFrobeniusNormSq B := by
  have hsub := scaledFrobeniusNormSq_nonneg (A - B)
  rw [scaledFrobeniusNormSq_sub] at hsub
  rw [scaledFrobeniusNormSq_add]
  linarith

/-- Pythagorean decomposition around the scalar trace multiple `(A.trace / card ι) • 1`. -/
theorem scaledFrobeniusNormSq_eq_sub_sq_add [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (c : ℝ) :
    scaledFrobeniusNormSq (A - c • 1) =
      scaledFrobeniusNormSq (A - (A.trace / (Fintype.card ι : ℝ)) • 1) +
        (A.trace / (Fintype.card ι : ℝ) - c) ^ 2 := by
  set μ : ℝ := A.trace / (Fintype.card ι : ℝ)
  have hsplit : A - c • (1 : Matrix ι ι ℝ) = (A - μ • 1) + (μ - c) • (1 : Matrix ι ι ℝ) := by
    rw [sub_smul]
    abel
  rw [hsplit, scaledFrobeniusNormSq_add,
    scaledFrobeniusInner_sub_scaled_trace_one A (μ - c), scaledFrobeniusNormSq_smul,
    scaledFrobeniusNormSq_one]
  ring

/-- Rank-one matrix inner product and norm identities. -/
theorem scaledFrobeniusInner_vecMulVec (u v : EuclideanSpace ℝ ι) :
    scaledFrobeniusInner (Matrix.vecMulVec u.ofLp u.ofLp) (Matrix.vecMulVec v.ofLp v.ofLp) =
      ⟪u, v⟫_ℝ ^ 2 / (Fintype.card ι : ℝ) := by
  rw [scaledFrobeniusInner_apply, PiLp.inner_apply]
  congr 1
  simp only [Matrix.vecMulVec_apply, RCLike.inner_apply, conj_trivial]
  calc ∑ i : ι, ∑ j : ι, (u i * u j) * (v i * v j)
      = ∑ i : ι, ∑ j : ι, (v i * u i) * (v j * u j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = (∑ i : ι, v i * u i) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- Dimension-normalized Frobenius squared norm of a rank-one symmetric matrix `u uᵀ`. -/
theorem scaledFrobeniusNormSq_vecMulVec (u : EuclideanSpace ℝ ι) :
    scaledFrobeniusNormSq (Matrix.vecMulVec u.ofLp u.ofLp) =
      (‖u‖ ^ 2) ^ 2 / (Fintype.card ι : ℝ) := by
  rw [scaledFrobeniusNormSq_eq_inner, scaledFrobeniusInner_vecMulVec, real_inner_self_eq_norm_sq]

/-- Dimension-normalized Frobenius inner product of `A` with rank-one `u uᵀ`. -/
theorem scaledFrobeniusInner_vecMulVec_right [DecidableEq ι] (A : Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι) :
    scaledFrobeniusInner A (Matrix.vecMulVec u.ofLp u.ofLp) =
      ⟪u, A.toEuclideanLin u⟫_ℝ / (Fintype.card ι : ℝ) := by
  rw [scaledFrobeniusInner_apply, PiLp.inner_apply]
  congr 1
  simp only [Matrix.vecMulVec_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

section OpNormDomination

open scoped Matrix.Norms.L2Operator

/-- The dimension-normalized Frobenius squared norm is bounded above by the squared Euclidean
operator norm. -/
theorem scaledFrobeniusNormSq_le_l2_opNorm_sq [DecidableEq ι] (A : Matrix ι ι ℝ) :
    scaledFrobeniusNormSq A ≤ ‖A‖ ^ 2 := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · simp [scaledFrobeniusNormSq_def]
  · rw [scaledFrobeniusNormSq_eq_sum_sq, Finset.sum_comm]
    have hcol : ∀ j : ι, ∑ i : ι, A i j ^ 2 ≤ ‖A‖ ^ 2 := fun j ↦ by
      let e : EuclideanSpace ℝ ι := EuclideanSpace.single j (1 : ℝ)
      have he : ‖e‖ = 1 := by simp [e]
      have hcoord : ∀ i : ι, (A.toEuclideanLin e) i = A i j := fun i ↦ by
        simp [e, Matrix.toLpLin_apply]
      have hnorm_eq : ∑ i : ι, A i j ^ 2 = ‖A.toEuclideanLin e‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hcoord i, Real.norm_eq_abs, sq_abs]
      rw [hnorm_eq]
      have hop : ‖A.toEuclideanLin e‖ ≤ ‖A‖ * ‖e‖ := by
        rw [← Matrix.toEuclideanCLM_apply, ← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ) A]
        exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm e
      rw [he, mul_one] at hop
      exact pow_le_pow_left₀ (norm_nonneg _) hop 2
    have hsum : (∑ j : ι, ∑ i : ι, A i j ^ 2) ≤ (Fintype.card ι : ℝ) * ‖A‖ ^ 2 := by
      calc ∑ j : ι, ∑ i : ι, A i j ^ 2 ≤ ∑ _j : ι, ‖A‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hcol j
        _ = (Fintype.card ι : ℝ) * ‖A‖ ^ 2 := by simp
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    exact (div_le_iff₀ hcard_pos).mpr (by linarith)

/-- Spectral operator-norm bound on `scaledFrobeniusInner A (vecMulVec u u)`. -/
theorem abs_scaledFrobeniusInner_vecMulVec_le [DecidableEq ι] (A : Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι) :
    |scaledFrobeniusInner A (Matrix.vecMulVec u.ofLp u.ofLp)| ≤
      ‖A‖ * (‖u‖ ^ 2 / (Fintype.card ι : ℝ)) := by
  rw [scaledFrobeniusInner_vecMulVec_right, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)]
  have hinner : |⟪u, A.toEuclideanLin u⟫_ℝ| ≤ ‖A‖ * ‖u‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hop : ‖A.toEuclideanLin u‖ ≤ ‖A‖ * ‖u‖ := by
      rw [← Matrix.toEuclideanCLM_apply, ← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ) A]
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm u
    calc ‖u‖ * ‖A.toEuclideanLin u‖ ≤ ‖u‖ * (‖A‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left hop (norm_nonneg _)
      _ = ‖A‖ * ‖u‖ ^ 2 := by ring
  calc |⟪u, A.toEuclideanLin u⟫_ℝ| / (Fintype.card ι : ℝ)
      ≤ (‖A‖ * ‖u‖ ^ 2) / (Fintype.card ι : ℝ) :=
        div_le_div_of_nonneg_right hinner (Nat.cast_nonneg _)
    _ = ‖A‖ * (‖u‖ ^ 2 / (Fintype.card ι : ℝ)) := by ring

end OpNormDomination

end ScaledFrobenius

end Matrix
