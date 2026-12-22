module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.Positivity

/-!
# Complex Multivariate Ordinary Least Squares and Orthogonal Projections

Finite-dimensional multivariate ordinary least squares (OLS) and orthogonal subspace projections
for a complex design matrix `A : Matrix ι κ ℂ` and response vector `y : ι → ℂ` over arbitrary
finite observation and predictor index types `[Fintype ι]` and `[Fintype κ]`. Using Mathlib's
nonsingular matrix inverse (`(complexGramMatrix A)⁻¹`), the complex least-squares estimator
`(Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ y)` and orthogonal complement projector `1 - A * (Aᴴ * A)⁻¹ * Aᴴ` remain
everywhere defined, while positive definiteness and determinant invertibility of
`complexGramMatrix A = Aᴴ * A` characterize full column rank (`Function.Injective A.mulVec`).

## Main declarations

- `ProbabilityTheory.complexGramMatrix`, `ProbabilityTheory.complexOlsObjective`,
  `ProbabilityTheory.complexOlsEstimate`, `ProbabilityTheory.complexOlsResidual`,
  `ProbabilityTheory.complexProjMatrix`, `ProbabilityTheory.complexOrthProjMatrix`: Hermitian
  Gram matrix $A^{\mathsf{H}} A$, squared Euclidean residual objective
  $\sum_{i \in \iota} \lVert y_i - (A \gamma)_i \rVert^2$, closed-form complex OLS estimator,
  residual vector, column-space projector $P_A$, and orthogonal complement projector
  $\Pi_A^\perp = I - P_A$.
- `ProbabilityTheory.re_dotProduct_complexGramMatrix_mulVec`,
  `ProbabilityTheory.complexGramMatrix_posSemidef`,
  `ProbabilityTheory.complexGramMatrix_mulVec_eq_zero_iff`,
  `ProbabilityTheory.isUnit_det_complexGramMatrix_iff_injective`,
  `ProbabilityTheory.posDef_complexGramMatrix_iff_injective`: Gram quadratic-form identity,
  positive semidefiniteness, kernel coincidence $\ker(A^{\mathsf{H}} A) = \ker A$, and
  equivalence between Gram determinant invertibility / positive definiteness and injectivity of
  `A.mulVec`.
- `ProbabilityTheory.complexOlsObjective_eq_add_of_normalEq`,
  `ProbabilityTheory.isMinOn_complexOlsObjective_iff_normalEq`,
  `ProbabilityTheory.complexGramMatrix_mulVec_complexOlsEstimate`,
  `ProbabilityTheory.conjTranspose_mulVec_complexOlsResidual`,
  `ProbabilityTheory.complexOlsObjective_complexOlsEstimate_le`,
  `ProbabilityTheory.isMinOn_complexOlsObjective_iff_eq_complexOlsEstimate`: quadratic excess
  decomposition, variational equivalence with the complex normal equations
  $A^{\mathsf{H}} (y - A \gamma) = 0$, residual orthogonality, and strict minimizer uniqueness.
- `ProbabilityTheory.complexProjMatrix_isHermitian`, `ProbabilityTheory.complexProjMatrix_mul_self`,
  `ProbabilityTheory.complexOrthProjMatrix_isHermitian`,
  `ProbabilityTheory.complexOrthProjMatrix_mul_self`,
  `ProbabilityTheory.complexOrthProjMatrix_mul_eq_zero`,
  `ProbabilityTheory.complexOlsObjective_complexOlsEstimate_eq_re_dotProduct`,
  `ProbabilityTheory.complexOlsObjective_complexOlsEstimate_eq_sum_norm_sq`,
  `ProbabilityTheory.complexOrthProjMatrix_eq_of_range_eq`,
  `ProbabilityTheory.complexOlsObjective_le_of_range_le`: Hermitian idempotence of $P_A$ and
  $\Pi_A^\perp$, quadratic-form minimum residual representation
  $y^{\mathsf{H}} \Pi_A^\perp y = \lVert \Pi_A^\perp y \rVert^2$, range invariance, and
  monotone residual decrease under column-space inclusion.
- `ProbabilityTheory.complexOlsEstimate_of_orth_cols`,
  `ProbabilityTheory.complexOlsObjective_of_orth_cols`: closed-form decoupling when the columns of
  `A` are mutually orthogonal with equal squared norm ($A^{\mathsf{H}} A = c I$).
- `ProbabilityTheory.complexOls_fin_three_two_full_rank_witness`,
  `ProbabilityTheory.complexOls_fin_two_rank_deficient_nonunique`: concrete full-rank and
  rank-deficient witnesses.

## References

* Ahmad Naghavi, Mohammad Sadegh Fazel, Mojtaba Beheshti, Ehsan Yazdian, *Super-resolving
  multiple scatterers detection in SAR Tomography assisted by correlation information*,
  arXiv:2203.15745 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace ProbabilityTheory

/-! ### Complex Multivariate OLS Definitions and Basic API -/

section ComplexGramDefs

variable {ι κ : Type*} [Fintype ι]

/-- The Hermitian Gram matrix $A^{\mathsf{H}} A \in \mathbb{C}^{\kappa \times \kappa}$ of a
complex design matrix `A : Matrix ι κ ℂ`. -/
def complexGramMatrix (A : Matrix ι κ ℂ) : Matrix κ κ ℂ :=
  Aᴴ * A

lemma complexGramMatrix_def (A : Matrix ι κ ℂ) :
    complexGramMatrix A = Aᴴ * A := rfl

@[simp, grind =]
lemma complexGramMatrix_apply (A : Matrix ι κ ℂ) (j k : κ) :
    complexGramMatrix A j k = ∑ i : ι, star (A i j) * A i k := by
  simp [complexGramMatrix_def, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The Hermitian Gram matrix `complexGramMatrix A = Aᴴ * A` is Hermitian. -/
lemma complexGramMatrix_isHermitian (A : Matrix ι κ ℂ) :
    (complexGramMatrix A).IsHermitian := by
  rw [Matrix.IsHermitian, complexGramMatrix_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

@[simp, grind =]
lemma complexGramMatrix_conjTranspose (A : Matrix ι κ ℂ) :
    (complexGramMatrix A)ᴴ = complexGramMatrix A :=
  complexGramMatrix_isHermitian A

end ComplexGramDefs

section ComplexOLSDefs

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Complex multivariate ordinary least-squares sum-of-squared-errors objective
$\sum_{i \in \iota} \lVert y_i - (A \gamma)_i \rVert^2$ for design matrix `A : Matrix ι κ ℂ`,
response `y : ι → ℂ`, and parameter vector `γ : κ → ℂ`. -/
noncomputable def complexOlsObjective (A : Matrix ι κ ℂ) (y : ι → ℂ) (γ : κ → ℂ) : ℝ :=
  ∑ i : ι, ‖y i - (A *ᵥ γ) i‖ ^ 2

lemma complexOlsObjective_def (A : Matrix ι κ ℂ) (y : ι → ℂ) (γ : κ → ℂ) :
    complexOlsObjective A y γ = ∑ i : ι, ‖y i - (A *ᵥ γ) i‖ ^ 2 := rfl

@[simp, grind =]
lemma complexOlsObjective_apply (A : Matrix ι κ ℂ) (y : ι → ℂ) (γ : κ → ℂ) :
    complexOlsObjective A y γ = ∑ i : ι, ‖y i - (A *ᵥ γ) i‖ ^ 2 := rfl

/-- The complex OLS sum-of-squared-errors objective is unconditionally nonnegative. -/
lemma complexOlsObjective_nonneg (A : Matrix ι κ ℂ) (y : ι → ℂ) (γ : κ → ℂ) :
    0 ≤ complexOlsObjective A y γ :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖y i - (A *ᵥ γ) i‖

section EstimatorDefs

variable [DecidableEq κ]

/-- Closed-form complex multivariate OLS parameter estimator
$\hat{\gamma}(A, y) = (A^{\mathsf{H}} A)^{-1} A^{\mathsf{H}} y$, totalized via Mathlib's
nonsingular matrix inverse on `Matrix κ κ ℂ`. -/
noncomputable def complexOlsEstimate (A : Matrix ι κ ℂ) (y : ι → ℂ) : κ → ℂ :=
  (complexGramMatrix A)⁻¹ *ᵥ (Aᴴ *ᵥ y)

lemma complexOlsEstimate_def (A : Matrix ι κ ℂ) (y : ι → ℂ) :
    complexOlsEstimate A y = (complexGramMatrix A)⁻¹ *ᵥ (Aᴴ *ᵥ y) := rfl

@[simp, grind =]
lemma complexOlsEstimate_apply (A : Matrix ι κ ℂ) (y : ι → ℂ) (j : κ) :
    complexOlsEstimate A y j = ((complexGramMatrix A)⁻¹ *ᵥ (Aᴴ *ᵥ y)) j := rfl

/-- Complex multivariate OLS residual vector $\hat{r}(A, y) = y - A \hat{\gamma}(A, y)$. -/
noncomputable def complexOlsResidual (A : Matrix ι κ ℂ) (y : ι → ℂ) (i : ι) : ℂ :=
  y i - (A *ᵥ complexOlsEstimate A y) i

lemma complexOlsResidual_def (A : Matrix ι κ ℂ) (y : ι → ℂ) :
    complexOlsResidual A y = fun i ↦ y i - (A *ᵥ complexOlsEstimate A y) i := rfl

@[simp, grind =]
lemma complexOlsResidual_apply (A : Matrix ι κ ℂ) (y : ι → ℂ) (i : ι) :
    complexOlsResidual A y i = y i - (A *ᵥ complexOlsEstimate A y) i := rfl

lemma complexOlsObjective_complexOlsEstimate (A : Matrix ι κ ℂ) (y : ι → ℂ) :
    complexOlsObjective A y (complexOlsEstimate A y) =
      ∑ i : ι, ‖complexOlsResidual A y i‖ ^ 2 :=
  rfl

/-- Orthogonal projection matrix $P_A = A (A^{\mathsf{H}} A)^{-1} A^{\mathsf{H}}$ onto the
column space of `A : Matrix ι κ ℂ`. -/
noncomputable def complexProjMatrix (A : Matrix ι κ ℂ) : Matrix ι ι ℂ :=
  A * (complexGramMatrix A)⁻¹ * Aᴴ

lemma complexProjMatrix_def (A : Matrix ι κ ℂ) :
    complexProjMatrix A = A * (complexGramMatrix A)⁻¹ * Aᴴ := rfl

/-- Orthogonal complement projection matrix
$\Pi_A^\perp = I - A (A^{\mathsf{H}} A)^{-1} A^{\mathsf{H}}$ onto the orthogonal complement of
the column space of `A : Matrix ι κ ℂ`. -/
noncomputable def complexOrthProjMatrix [DecidableEq ι] (A : Matrix ι κ ℂ) : Matrix ι ι ℂ :=
  1 - complexProjMatrix A

lemma complexOrthProjMatrix_def [DecidableEq ι] (A : Matrix ι κ ℂ) :
    complexOrthProjMatrix A = 1 - complexProjMatrix A := rfl

end EstimatorDefs

end ComplexOLSDefs

/-! ### Hermitian Gram Positive Semidefiniteness and Full-Column-Rank Equivalence -/

section ComplexGramPosSemidef

variable {ι κ : Type*} [Fintype ι]

/-- The Hermitian Gram matrix `complexGramMatrix A` is positive semidefinite for every complex
design matrix `A`. -/
theorem complexGramMatrix_posSemidef [Finite κ] (A : Matrix ι κ ℂ) :
    (complexGramMatrix A).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self A

end ComplexGramPosSemidef

section ComplexGramProperties

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma star_mul_self_complex (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma re_star_mul_self_complex (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [star_mul_self_complex, Complex.ofReal_re]

/-- The Hermitian quadratic form of `complexGramMatrix A` equals the sum of squared norms of
`A *ᵥ v`:
$\mathrm{Re}(v^{\mathsf{H}} A^{\mathsf{H}} A v) = \sum_{i \in \iota} \lVert (A v)_i \rVert^2$. -/
theorem re_dotProduct_complexGramMatrix_mulVec (A : Matrix ι κ ℂ) (v : κ → ℂ) :
    (star v ⬝ᵥ (complexGramMatrix A *ᵥ v)).re = ∑ i : ι, ‖(A *ᵥ v) i‖ ^ 2 := by
  have h1 : star v ⬝ᵥ (complexGramMatrix A *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
    rw [complexGramMatrix_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.star_mulVec]
  rw [h1, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, re_star_mul_self_complex]

/-- Kernel coincidence: `complexGramMatrix A *ᵥ v = 0` holds if and only if `A *ᵥ v = 0`. -/
theorem complexGramMatrix_mulVec_eq_zero_iff (A : Matrix ι κ ℂ) (v : κ → ℂ) :
    complexGramMatrix A *ᵥ v = 0 ↔ A *ᵥ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [complexGramMatrix_def, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]⟩
  have hre : (star v ⬝ᵥ (complexGramMatrix A *ᵥ v)).re = 0 := by simp [h]
  rw [re_dotProduct_complexGramMatrix_mulVec,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg ‖(A *ᵥ v) i‖)] at hre
  ext i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hre i (Finset.mem_univ i)))

/-- `complexGramMatrix A` has invertible determinant if and only if `A.mulVec` is injective
(full column rank). -/
theorem isUnit_det_complexGramMatrix_iff_injective [DecidableEq κ] (A : Matrix ι κ ℂ) :
    IsUnit (complexGramMatrix A).det ↔ Function.Injective A.mulVec := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine ⟨fun hinj u v huv ↦ hinj ?_, fun hinj u v huv ↦ hinj ?_⟩
  · rw [complexGramMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, huv]
  · have hsub : complexGramMatrix A *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    have ha : A *ᵥ (u - v) = 0 := (complexGramMatrix_mulVec_eq_zero_iff A (u - v)).mp hsub
    rwa [Matrix.mulVec_sub, sub_eq_zero] at ha

/-- `complexGramMatrix A` is positive definite if and only if `A.mulVec` is injective. -/
theorem posDef_complexGramMatrix_iff_injective (A : Matrix ι κ ℂ) :
    (complexGramMatrix A).PosDef ↔ Function.Injective A.mulVec := by
  classical
  rw [(complexGramMatrix_posSemidef A).posDef_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_det_complexGramMatrix_iff_injective]

end ComplexGramProperties

/-! ### Complex Normal Equations, Pythagorean Decomposition, and Global Optimality -/

section ComplexNormalEquations

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma norm_sub_sq_complex (u v : ℂ) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (star u * v).re := by
  have h1 : (‖u - v‖ ^ 2 : ℝ) = Complex.normSq (u - v) := (Complex.normSq_eq_norm_sq _).symm
  have h2 : (‖u‖ ^ 2 : ℝ) = Complex.normSq u := (Complex.normSq_eq_norm_sq _).symm
  have h3 : (‖v‖ ^ 2 : ℝ) = Complex.normSq v := (Complex.normSq_eq_norm_sq _).symm
  rw [h1, h2, h3, Complex.normSq_sub, Complex.star_def]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  ring

private lemma complexOlsObjective_add_perturbation (A : Matrix ι κ ℂ) (y : ι → ℂ) (γ₀ δ : κ → ℂ) :
    complexOlsObjective A y (γ₀ + δ) =
      complexOlsObjective A y γ₀ + (∑ i : ι, ‖(A *ᵥ δ) i‖ ^ 2) +
        2 * (star δ ⬝ᵥ (complexGramMatrix A *ᵥ γ₀ - Aᴴ *ᵥ y)).re := by
  have hterm : ∀ i : ι,
      ‖y i - (A *ᵥ (γ₀ + δ)) i‖ ^ 2 =
        ‖y i - (A *ᵥ γ₀) i‖ ^ 2 + ‖(A *ᵥ δ) i‖ ^ 2 +
          2 * (star ((A *ᵥ δ) i) * ((A *ᵥ γ₀) i - y i)).re := fun i ↦ by
    have hsub : y i - (A *ᵥ (γ₀ + δ)) i = (y i - (A *ᵥ γ₀) i) - (A *ᵥ δ) i := by
      rw [Matrix.mulVec_add, Pi.add_apply]
      ring
    rw [hsub, norm_sub_sq_complex]
    have hconj : (star (y i - (A *ᵥ γ₀) i) * (A *ᵥ δ) i).re =
        (star ((A *ᵥ δ) i) * (y i - (A *ᵥ γ₀) i)).re := by
      rw [← Complex.conj_re, starRingEnd_apply, star_mul, star_star, mul_comm]
    rw [hconj]
    have hneg : star ((A *ᵥ δ) i) * ((A *ᵥ γ₀) i - y i) =
        -(star ((A *ᵥ δ) i) * (y i - (A *ᵥ γ₀) i)) := by ring
    rw [hneg, Complex.neg_re]
    ring
  simp_rw [complexOlsObjective_def, hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Complex.re_sum]
  congr 1
  congr 1
  congr 1
  have hcross : (∑ i : ι, star ((A *ᵥ δ) i) * ((A *ᵥ γ₀) i - y i)) =
      star (A *ᵥ δ) ⬝ᵥ (A *ᵥ γ₀ - y) := rfl
  rw [hcross, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← complexGramMatrix_def]

/-- Exact quadratic excess identity around any solution `γ₀` of the complex normal equations
`complexGramMatrix A *ᵥ γ₀ = Aᴴ *ᵥ y`:
$\mathcal{L}(A, y; \gamma) = \mathcal{L}(A, y; \gamma_0) +
  \sum_{i \in \iota} \lVert (A(\gamma - \gamma_0))_i \rVert^2$. -/
theorem complexOlsObjective_eq_add_of_normalEq {A : Matrix ι κ ℂ} {y : ι → ℂ} {γ₀ : κ → ℂ}
    (hγ₀ : complexGramMatrix A *ᵥ γ₀ = Aᴴ *ᵥ y) (γ : κ → ℂ) :
    complexOlsObjective A y γ =
      complexOlsObjective A y γ₀ + ∑ i : ι, ‖(A *ᵥ (γ - γ₀)) i‖ ^ 2 := by
  have heq : γ = γ₀ + (γ - γ₀) := (add_sub_cancel γ₀ γ).symm
  conv_lhs => rw [heq]
  rw [complexOlsObjective_add_perturbation, hγ₀, sub_self, dotProduct_zero, Complex.zero_re,
    mul_zero, add_zero]

/-- Variational characterization of unconstrained complex OLS minimizers: `γ₀` minimizes
`complexOlsObjective A y` on `Set.univ` if and only if `γ₀` satisfies the complex normal
equations `complexGramMatrix A *ᵥ γ₀ = Aᴴ *ᵥ y`. -/
theorem isMinOn_complexOlsObjective_iff_normalEq (A : Matrix ι κ ℂ) (y : ι → ℂ) (γ₀ : κ → ℂ) :
    IsMinOn (complexOlsObjective A y) Set.univ γ₀ ↔
      complexGramMatrix A *ᵥ γ₀ = Aᴴ *ᵥ y := by
  refine ⟨fun hmin ↦ ?_, fun hnorm γ _ ↦ ?_⟩
  · set g : κ → ℂ := complexGramMatrix A *ᵥ γ₀ - Aᴴ *ᵥ y
    suffices hg : g = 0 from sub_eq_zero.mp hg
    by_contra hg_ne
    have hgnorm : 0 < ∑ j : κ, ‖g j‖ ^ 2 := by
      by_contra hle
      have hsum0 := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖g j‖)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ‖g j‖)] at hsum0
      exact hg_ne (funext fun j ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hsum0 j (Finset.mem_univ j))))
    set S : ℝ := ∑ i : ι, ‖(A *ᵥ g) i‖ ^ 2
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖(A *ᵥ g) i‖
    have hS1_pos : 0 < S + 1 := by linarith
    set t : ℝ := (∑ j : κ, ‖g j‖ ^ 2) / (S + 1)
    have hstep : complexOlsObjective A y γ₀ ≤ complexOlsObjective A y (γ₀ + ((-t : ℝ) : ℂ) • g) :=
      hmin (Set.mem_univ _)
    rw [complexOlsObjective_add_perturbation] at hstep
    have hAg : (∑ i : ι, ‖(A *ᵥ (((-t : ℝ) : ℂ) • g)) i‖ ^ 2) = t ^ 2 * S := by
      have hsq : ∀ i : ι, ‖(A *ᵥ (((-t : ℝ) : ℂ) • g)) i‖ ^ 2 = t ^ 2 * ‖(A *ᵥ g) i‖ ^ 2 :=
        fun i ↦ by
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
      simp_rw [hsq, ← Finset.mul_sum]
      rfl
    have hdg : (star (((-t : ℝ) : ℂ) • g) ⬝ᵥ g).re = -t * ∑ j : κ, ‖g j‖ ^ 2 := by
      have hdot : star (((-t : ℝ) : ℂ) • g) ⬝ᵥ g =
          ((-t : ℝ) : ℂ) * ∑ j : κ, ((‖g j‖ ^ 2 : ℝ) : ℂ) := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        calc
          star (((-t : ℝ) : ℂ) • g) j * g j
            = ((-t : ℝ) : ℂ) * (star (g j) * g j) := by
              rw [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def,
                Complex.conj_ofReal, ← Complex.star_def]
              ring
          _ = ((-t : ℝ) : ℂ) * ((‖g j‖ ^ 2 : ℝ) : ℂ) := by
              rw [star_mul_self_complex]
      rw [hdot, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hAg, hdg] at hstep
    have hdiff : 0 ≤ t ^ 2 * S + 2 * (-t * ∑ j : κ, ‖g j‖ ^ 2) := by linarith
    have hcalc : t ^ 2 * S + 2 * (-t * ∑ j : κ, ‖g j‖ ^ 2) =
        -((∑ j : κ, ‖g j‖ ^ 2) ^ 2 * (S + 2)) / (S + 1) ^ 2 := by
      dsimp [t]
      field_simp [hS1_pos.ne']
      ring
    rw [hcalc] at hdiff
    have hneg : -((∑ j : κ, ‖g j‖ ^ 2) ^ 2 * (S + 2)) / (S + 1) ^ 2 < 0 := by
      apply div_neg_of_neg_of_pos
      · nlinarith [sq_pos_of_pos hgnorm]
      · positivity
    linarith
  · change complexOlsObjective A y γ₀ ≤ complexOlsObjective A y γ
    rw [complexOlsObjective_eq_add_of_normalEq hnorm γ]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

section FullRankOptimality

variable [DecidableEq κ]

/-- Under invertible Gram determinant, `complexOlsEstimate A y` satisfies the complex normal
equations `complexGramMatrix A *ᵥ complexOlsEstimate A y = Aᴴ *ᵥ y`. -/
theorem complexGramMatrix_mulVec_complexOlsEstimate {A : Matrix ι κ ℂ}
    (hA : IsUnit (complexGramMatrix A).det) (y : ι → ℂ) :
    complexGramMatrix A *ᵥ complexOlsEstimate A y = Aᴴ *ᵥ y := by
  rw [complexOlsEstimate_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA,
    Matrix.one_mulVec]

/-- Residual orthogonality: when `IsUnit (complexGramMatrix A).det`, the residual vector is
orthogonal to every column of `A` (`Aᴴ *ᵥ complexOlsResidual A y = 0`). -/
theorem conjTranspose_mulVec_complexOlsResidual {A : Matrix ι κ ℂ}
    (hA : IsUnit (complexGramMatrix A).det) (y : ι → ℂ) :
    Aᴴ *ᵥ complexOlsResidual A y = 0 := by
  have hres : complexOlsResidual A y = y - A *ᵥ complexOlsEstimate A y := rfl
  rw [hres, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← complexGramMatrix_def,
    complexGramMatrix_mulVec_complexOlsEstimate hA y, sub_self]

/-- Global optimality of `complexOlsEstimate A y` when `IsUnit (complexGramMatrix A).det`. -/
theorem complexOlsObjective_complexOlsEstimate_le {A : Matrix ι κ ℂ}
    (hA : IsUnit (complexGramMatrix A).det) (y : ι → ℂ) (γ : κ → ℂ) :
    complexOlsObjective A y (complexOlsEstimate A y) ≤ complexOlsObjective A y γ :=
  (isMinOn_complexOlsObjective_iff_normalEq A y (complexOlsEstimate A y)).mpr
    (complexGramMatrix_mulVec_complexOlsEstimate hA y) (Set.mem_univ γ)

/-- Strict uniqueness of the global complex OLS minimizer under full column rank: `γ` minimizes
`complexOlsObjective A y` on `Set.univ` if and only if `γ = complexOlsEstimate A y`. -/
theorem isMinOn_complexOlsObjective_iff_eq_complexOlsEstimate {A : Matrix ι κ ℂ}
    (hA : IsUnit (complexGramMatrix A).det) (y : ι → ℂ) (γ : κ → ℂ) :
    IsMinOn (complexOlsObjective A y) Set.univ γ ↔ γ = complexOlsEstimate A y := by
  rw [isMinOn_complexOlsObjective_iff_normalEq]
  refine ⟨fun hnorm ↦ ?_, fun hγ ↦ hγ ▸ complexGramMatrix_mulVec_complexOlsEstimate hA y⟩
  rw [complexOlsEstimate_def, ← hnorm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA,
    Matrix.one_mulVec]

/-- Exact noiseless parameter recovery: when `IsUnit (complexGramMatrix A).det`,
`complexOlsEstimate A (A *ᵥ γ) = γ`. -/
theorem complexOlsEstimate_mulVec {A : Matrix ι κ ℂ} (hA : IsUnit (complexGramMatrix A).det)
    (γ : κ → ℂ) :
    complexOlsEstimate A (A *ᵥ γ) = γ := by
  rw [complexOlsEstimate_def, Matrix.mulVec_mulVec γ Aᴴ A, ← complexGramMatrix_def,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]

/-- Additivity of `complexOlsEstimate A` in the response vector `y`. -/
theorem complexOlsEstimate_add (A : Matrix ι κ ℂ) (y₁ y₂ : ι → ℂ) :
    complexOlsEstimate A (y₁ + y₂) = complexOlsEstimate A y₁ + complexOlsEstimate A y₂ := by
  rw [complexOlsEstimate_def, complexOlsEstimate_def, complexOlsEstimate_def,
    Matrix.mulVec_add, Matrix.mulVec_add]

/-- Scalar homogeneity of `complexOlsEstimate A` in the response vector `y`. -/
theorem complexOlsEstimate_smul (A : Matrix ι κ ℂ) (c : ℂ) (y : ι → ℂ) :
    complexOlsEstimate A (c • y) = c • complexOlsEstimate A y := by
  rw [complexOlsEstimate_def, complexOlsEstimate_def, Matrix.mulVec_smul, Matrix.mulVec_smul]

/-! ### Orthogonal Projector Algebra and Minimum Residual Representation -/

/-- The column-space projector $P_A = A (A^{\mathsf{H}} A)^{-1} A^{\mathsf{H}}$ is Hermitian. -/
theorem complexProjMatrix_isHermitian (A : Matrix ι κ ℂ) :
    (complexProjMatrix A).IsHermitian := by
  rw [Matrix.IsHermitian, complexProjMatrix_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_nonsing_inv, complexGramMatrix_conjTranspose, Matrix.mul_assoc]

/-- Idempotence $P_A^2 = P_A$ when `IsUnit (complexGramMatrix A).det`. -/
theorem complexProjMatrix_mul_self {A : Matrix ι κ ℂ}
    (hA : IsUnit (complexGramMatrix A).det) :
    complexProjMatrix A * complexProjMatrix A = complexProjMatrix A := by
  calc
    complexProjMatrix A * complexProjMatrix A
      = A * (complexGramMatrix A)⁻¹ * (Aᴴ * A) * (complexGramMatrix A)⁻¹ * Aᴴ := by
        simp only [complexProjMatrix_def, Matrix.mul_assoc]
    _ = A * ((complexGramMatrix A)⁻¹ * complexGramMatrix A) * (complexGramMatrix A)⁻¹ * Aᴴ := by
        rw [← complexGramMatrix_def, Matrix.mul_assoc A]
    _ = A * (complexGramMatrix A)⁻¹ * Aᴴ := by
        rw [Matrix.nonsing_inv_mul _ hA, Matrix.mul_one]

/-- Column reproduction $P_A A = A$ when `IsUnit (complexGramMatrix A).det`. -/
theorem complexProjMatrix_mul {A : Matrix ι κ ℂ}
    (hA : IsUnit (complexGramMatrix A).det) :
    complexProjMatrix A * A = A := by
  rw [complexProjMatrix_def, Matrix.mul_assoc, Matrix.mul_assoc, ← complexGramMatrix_def,
    Matrix.nonsing_inv_mul _ hA, Matrix.mul_one]

section OrthProj

variable [DecidableEq ι]

/-- The orthogonal complement projector $\Pi_A^\perp = I - P_A$ is Hermitian. -/
theorem complexOrthProjMatrix_isHermitian (A : Matrix ι κ ℂ) :
    (complexOrthProjMatrix A).IsHermitian := by
  rw [Matrix.IsHermitian, complexOrthProjMatrix_def, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, (complexProjMatrix_isHermitian A).eq]

/-- Idempotence $(\Pi_A^\perp)^2 = \Pi_A^\perp$ when `IsUnit (complexGramMatrix A).det`. -/
theorem complexOrthProjMatrix_mul_self {A : Matrix ι κ ℂ}
    (hA : IsUnit (complexGramMatrix A).det) :
    complexOrthProjMatrix A * complexOrthProjMatrix A = complexOrthProjMatrix A := by
  rw [complexOrthProjMatrix_def, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one,
    complexProjMatrix_mul_self hA]
  abel

/-- Column annihilation $\Pi_A^\perp A = 0$ when `IsUnit (complexGramMatrix A).det`. -/
theorem complexOrthProjMatrix_mul_eq_zero {A : Matrix ι κ ℂ}
    (hA : IsUnit (complexGramMatrix A).det) :
    complexOrthProjMatrix A * A = 0 := by
  rw [complexOrthProjMatrix_def, Matrix.sub_mul, Matrix.one_mul, complexProjMatrix_mul hA, sub_self]

/-- Left column-conjugate annihilation $A^{\mathsf{H}} \Pi_A^\perp = 0$ when
`IsUnit (complexGramMatrix A).det`. -/
theorem conjTranspose_mul_complexOrthProjMatrix_eq_zero {A : Matrix ι κ ℂ}
    (hA : IsUnit (complexGramMatrix A).det) :
    Aᴴ * complexOrthProjMatrix A = 0 := by
  have h := congrArg Matrix.conjTranspose (complexOrthProjMatrix_mul_eq_zero hA)
  rwa [Matrix.conjTranspose_mul, (complexOrthProjMatrix_isHermitian A).eq,
    Matrix.conjTranspose_zero] at h

/-- Action of $\Pi_A^\perp$ on `y` equals the complex OLS residual vector:
$\Pi_A^\perp y = y - A \hat{\gamma}(A, y)$. -/
theorem complexOrthProjMatrix_mulVec_eq_residual (A : Matrix ι κ ℂ) (y : ι → ℂ) :
    complexOrthProjMatrix A *ᵥ y = complexOlsResidual A y := by
  ext i
  simp [complexOrthProjMatrix_def, Matrix.sub_mulVec, complexProjMatrix_def,
    Matrix.mul_assoc, Matrix.mulVec_mulVec, complexOlsEstimate_def]

/-- Minimum residual energy equals the squared Euclidean norm of $\Pi_A^\perp y$:
$\mathcal{L}(A, y; \hat{\gamma}) = \sum_{i \in \iota} \lVert (\Pi_A^\perp y)_i \rVert^2$. -/
theorem complexOlsObjective_complexOlsEstimate_eq_sum_norm_sq (A : Matrix ι κ ℂ) (y : ι → ℂ) :
    complexOlsObjective A y (complexOlsEstimate A y) =
      ∑ i : ι, ‖(complexOrthProjMatrix A *ᵥ y) i‖ ^ 2 := by
  rw [complexOrthProjMatrix_mulVec_eq_residual, complexOlsObjective_complexOlsEstimate]

/-- Minimum residual energy equals the quadratic form $y^{\mathsf{H}} \Pi_A^\perp y$:
$\mathcal{L}(A, y; \hat{\gamma})
  = \mathrm{Re}(y^{\mathsf{H}} \Pi_A^\perp y) = y^{\mathsf{H}} \Pi_A^\perp y$. -/
theorem complexOlsObjective_complexOlsEstimate_eq_dotProduct {A : Matrix ι κ ℂ}
    (hA : IsUnit (complexGramMatrix A).det) (y : ι → ℂ) :
    ((complexOlsObjective A y (complexOlsEstimate A y) : ℝ) : ℂ) =
      star y ⬝ᵥ (complexOrthProjMatrix A *ᵥ y) := by
  have hidem : (complexOrthProjMatrix A)ᴴ * complexOrthProjMatrix A = complexOrthProjMatrix A := by
    rw [(complexOrthProjMatrix_isHermitian A).eq, complexOrthProjMatrix_mul_self hA]
  calc
    ((complexOlsObjective A y (complexOlsEstimate A y) : ℝ) : ℂ)
      = ∑ i : ι, ((‖(complexOrthProjMatrix A *ᵥ y) i‖ ^ 2 : ℝ) : ℂ) := by
        rw [complexOlsObjective_complexOlsEstimate_eq_sum_norm_sq, Complex.ofReal_sum]
    _ = star (complexOrthProjMatrix A *ᵥ y) ⬝ᵥ (complexOrthProjMatrix A *ᵥ y) := by
        rw [dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Pi.star_apply, star_mul_self_complex]
    _ = star y ⬝ᵥ (((complexOrthProjMatrix A)ᴴ * complexOrthProjMatrix A) *ᵥ y) := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = star y ⬝ᵥ (complexOrthProjMatrix A *ᵥ y) := by rw [hidem]

/-- Real quadratic-form formula for the minimum residual energy:
$\mathcal{L}(A, y; \hat{\gamma}) = \mathrm{Re}(y^{\mathsf{H}} \Pi_A^\perp y)$. -/
theorem complexOlsObjective_complexOlsEstimate_eq_re_dotProduct {A : Matrix ι κ ℂ}
    (hA : IsUnit (complexGramMatrix A).det) (y : ι → ℂ) :
    complexOlsObjective A y (complexOlsEstimate A y) =
      (star y ⬝ᵥ (complexOrthProjMatrix A *ᵥ y)).re := by
  have h := congrArg Complex.re (complexOlsObjective_complexOlsEstimate_eq_dotProduct hA y)
  simpa only [Complex.ofReal_re] using h

omit [DecidableEq ι] in
/-- Monotonicity of minimum residual energy under column-space inclusion: if `A₁` has full
column rank and every column of `A₁` lies in the column space of `A₂` (with `A₂` full column
rank), then $\mathcal{L}(A_2, y; \hat{\gamma}_2) \le \mathcal{L}(A_1, y; \hat{\gamma}_1)$. -/
theorem complexOlsObjective_le_of_range_le {κ₂ : Type*} [Fintype κ₂] [DecidableEq κ₂]
    {A₁ : Matrix ι κ ℂ} {A₂ : Matrix ι κ₂ ℂ}
    (hA₂ : IsUnit (complexGramMatrix A₂).det)
    (hrange : LinearMap.range A₁.mulVecLin ≤ LinearMap.range A₂.mulVecLin) (y : ι → ℂ) :
    complexOlsObjective A₂ y (complexOlsEstimate A₂ y) ≤
      complexOlsObjective A₁ y (complexOlsEstimate A₁ y) := by
  have hmem : A₁ *ᵥ complexOlsEstimate A₁ y ∈ LinearMap.range A₂.mulVecLin :=
    hrange ⟨complexOlsEstimate A₁ y, rfl⟩
  obtain ⟨γ₂, hγ₂⟩ := hmem
  calc
    complexOlsObjective A₂ y (complexOlsEstimate A₂ y)
      ≤ complexOlsObjective A₂ y γ₂ :=
        complexOlsObjective_complexOlsEstimate_le hA₂ y γ₂
    _ = complexOlsObjective A₁ y (complexOlsEstimate A₁ y) := by
        simp only [complexOlsObjective_def, Matrix.mulVecLin_apply] at hγ₂ ⊢
        simp_rw [hγ₂]

/-- Column-space invariance of $\Pi_A^\perp$: two full-column-rank matrices with the same column
space define the identical orthogonal complement projector. -/
theorem complexOrthProjMatrix_eq_of_range_eq {κ₂ : Type*} [Fintype κ₂] [DecidableEq κ₂]
    {A₁ : Matrix ι κ ℂ} {A₂ : Matrix ι κ₂ ℂ}
    (hA₁ : IsUnit (complexGramMatrix A₁).det) (hA₂ : IsUnit (complexGramMatrix A₂).det)
    (hrange : LinearMap.range A₁.mulVecLin = LinearMap.range A₂.mulVecLin) :
    complexOrthProjMatrix A₁ = complexOrthProjMatrix A₂ := by
  have h1 : ∀ y : ι → ℂ, complexOrthProjMatrix A₁ *ᵥ y = complexOrthProjMatrix A₂ *ᵥ y := by
    intro y
    set d : ι → ℂ := complexOrthProjMatrix A₁ *ᵥ y - complexOrthProjMatrix A₂ *ᵥ y
    have hd_range : d ∈ LinearMap.range A₁.mulVecLin := by
      have hp1 : complexProjMatrix A₁ *ᵥ y ∈ LinearMap.range A₁.mulVecLin :=
        ⟨(complexGramMatrix A₁)⁻¹ *ᵥ (A₁ᴴ *ᵥ y), by
          rw [complexProjMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; rfl⟩
      have hp2 : complexProjMatrix A₂ *ᵥ y ∈ LinearMap.range A₁.mulVecLin := by
        rw [hrange]
        exact ⟨(complexGramMatrix A₂)⁻¹ *ᵥ (A₂ᴴ *ᵥ y), by
          rw [complexProjMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; rfl⟩
      have hdeq : d = complexProjMatrix A₂ *ᵥ y - complexProjMatrix A₁ *ᵥ y := by
        simp only [d, complexOrthProjMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec]
        abel
      rw [hdeq]
      exact Submodule.sub_mem _ hp2 hp1
    obtain ⟨v, hv⟩ := hd_range
    have horth1 : A₁ᴴ *ᵥ (complexOrthProjMatrix A₁ *ᵥ y) = 0 := by
      rw [Matrix.mulVec_mulVec, conjTranspose_mul_complexOrthProjMatrix_eq_zero hA₁,
        Matrix.zero_mulVec]
    have horth2 : A₁ᴴ *ᵥ (complexOrthProjMatrix A₂ *ᵥ y) = 0 := by
      ext j
      have hj_col : A₁ᵀ j ∈ LinearMap.range A₂.mulVecLin := by
        rw [← hrange]
        exact ⟨Pi.single j 1, by ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
      obtain ⟨w, hw⟩ := hj_col
      have hw' : A₂ *ᵥ w = A₁ᵀ j := hw
      have hcol : (fun i ↦ A₁ᴴ j i) = star (A₁ᵀ j) := by
        ext i; simp [Matrix.conjTranspose_apply]
      change (fun i ↦ A₁ᴴ j i) ⬝ᵥ (complexOrthProjMatrix A₂ *ᵥ y) = 0
      rw [hcol, ← hw', Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        conjTranspose_mul_complexOrthProjMatrix_eq_zero hA₂, Matrix.vecMul_zero, zero_dotProduct]
    have hgram0 : complexGramMatrix A₁ *ᵥ v = 0 := by
      rw [complexGramMatrix_def, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVecLin_apply] at hv
      rw [hv]
      simp only [d, Matrix.mulVec_sub, horth1, horth2, sub_self]
    have hv0 : v = 0 := by
      have hinv := congrArg ((complexGramMatrix A₁)⁻¹ *ᵥ ·) hgram0
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA₁, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
    simp only [Matrix.mulVecLin_apply] at hv
    have hd0 : d = 0 := by rw [← hv, hv0, Matrix.mulVec_zero]
    exact sub_eq_zero.mp hd0
  ext i j
  have h := congrFun (h1 (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using h

end OrthProj

/-! ### Orthogonal-Column Specialization -/

/-- Closed-form complex OLS estimator when the columns of `A` are mutually orthogonal with equal
squared norm $c > 0$ (`complexGramMatrix A = (c : ℂ) • 1`). -/
theorem complexOlsEstimate_of_orth_cols {A : Matrix ι κ ℂ} {c : ℝ} (hc : 0 < c)
    (horth : complexGramMatrix A = (c : ℂ) • (1 : Matrix κ κ ℂ)) (y : ι → ℂ) (j : κ) :
    complexOlsEstimate A y j = ((c⁻¹ : ℝ) : ℂ) * (star (fun i ↦ A i j) ⬝ᵥ y) := by
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hinv : (complexGramMatrix A)⁻¹ = ((c⁻¹ : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [horth, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
  rw [complexOlsEstimate_def, hinv, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    smul_eq_mul]
  simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]

/-- Closed-form minimum residual energy when `complexGramMatrix A = (c : ℂ) • 1` ($c > 0$):
$\mathcal{L}(A, y; \hat{\gamma}) =
  \sum_{i \in \iota} \lVert y_i \rVert^2
  - c^{-1} \sum_{j \in \kappa} \lVert A_{\cdot, j}^{\mathsf{H}} y \rVert^2$. -/
theorem complexOlsObjective_of_orth_cols {A : Matrix ι κ ℂ} {c : ℝ} (hc : 0 < c)
    (horth : complexGramMatrix A = (c : ℂ) • (1 : Matrix κ κ ℂ)) (y : ι → ℂ) :
    complexOlsObjective A y (complexOlsEstimate A y) =
      (∑ i : ι, ‖y i‖ ^ 2) - c⁻¹ * ∑ j : κ, ‖star (fun i ↦ A i j) ⬝ᵥ y‖ ^ 2 := by
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hdet : IsUnit (complexGramMatrix A).det := by
    rw [horth, Matrix.det_smul, Matrix.det_one, mul_one, isUnit_iff_ne_zero]
    exact pow_ne_zero _ hc_ne
  have hinv : (complexGramMatrix A)⁻¹ = ((c⁻¹ : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [horth, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
  have hy_norm : (star y ⬝ᵥ y).re = ∑ i : ι, ‖y i‖ ^ 2 := by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, re_star_mul_self_complex]
  have hproj : (star y ⬝ᵥ (complexProjMatrix A *ᵥ y)).re =
      c⁻¹ * ∑ j : κ, ‖star (fun i ↦ A i j) ⬝ᵥ y‖ ^ 2 := by
    have hstar : star (Aᴴ *ᵥ y) = star y ᵥ* A := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    have h1 : star y ⬝ᵥ (complexProjMatrix A *ᵥ y) =
        ((c⁻¹ : ℝ) : ℂ) * (star (Aᴴ *ᵥ y) ⬝ᵥ (Aᴴ *ᵥ y)) := by
      rw [complexProjMatrix_def, hinv, Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, hstar]
    have hre : (((c⁻¹ : ℝ) : ℂ) * (star (Aᴴ *ᵥ y) ⬝ᵥ (Aᴴ *ᵥ y))).re =
        c⁻¹ * (star (Aᴴ *ᵥ y) ⬝ᵥ (Aᴴ *ᵥ y)).re := by
      simp [Complex.mul_re]
    rw [h1, hre]
    congr 1
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.star_apply, re_star_mul_self_complex]
    congr 2
  classical
  rw [complexOlsObjective_complexOlsEstimate_eq_re_dotProduct hdet y, complexOrthProjMatrix_def,
    Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re, hy_norm, hproj]

end FullRankOptimality

end ComplexNormalEquations

/-! ### Concrete Complex OLS Witnesses -/

section ComplexOLSWitnesses

/-- Concrete full-rank `Fin 3 × Fin 2` complex witness: for orthogonal columns
`a₁ = ![1, 1, 1]` and `a₂ = ![1, Complex.I, -1 - Complex.I]`, the Hermitian Gram matrix is
diagonal with determinant `12 > 0` and noiseless observations `y = A *ᵥ ![2, -Complex.I]` are
recovered identically. -/
theorem complexOls_fin_three_two_full_rank_witness :
    let A : Matrix (Fin 3) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if j = 0 then 1 else (![1, Complex.I, -1 - Complex.I] : Fin 3 → ℂ) i
    let γ₀ : Fin 2 → ℂ := ![2, -Complex.I]
    let y : Fin 3 → ℂ := A *ᵥ γ₀
    IsUnit (complexGramMatrix A).det ∧
      complexOlsEstimate A y = γ₀ ∧
      complexOlsObjective A y γ₀ = 0 ∧
      (∀ γ : Fin 2 → ℂ, IsMinOn (complexOlsObjective A y) Set.univ γ ↔ γ = γ₀) := by
  intro A γ₀ y
  have hgram : complexGramMatrix A = !![3, 0; 0, 4] := by
    ext i j
    dsimp only [A]
    fin_cases i <;> fin_cases j
    · simp [complexGramMatrix_apply]
    · simp [complexGramMatrix_apply, Fin.sum_univ_three]
    · simp [complexGramMatrix_apply, Fin.sum_univ_three]; ring
    · simp [complexGramMatrix_apply, Fin.sum_univ_three]
      ring_nf
      rw [Complex.I_sq]
      norm_num
  have hdet : IsUnit (complexGramMatrix A).det := by
    rw [hgram, Matrix.det_fin_two, isUnit_iff_ne_zero]
    norm_num
  have hest : complexOlsEstimate A y = γ₀ := complexOlsEstimate_mulVec hdet γ₀
  have hobj : complexOlsObjective A y γ₀ = 0 := by
    simp [y]
  refine ⟨hdet, hest, hobj, fun γ ↦ ?_⟩
  rw [isMinOn_complexOlsObjective_iff_eq_complexOlsEstimate hdet y γ, hest]

/-- Concrete rank-deficient `Fin 2 × Fin 2` complex witness: for identical columns
`A i j = 1` and `y = ![2, 2]`, `¬ IsUnit (complexGramMatrix A).det` and
`complexOlsObjective A y` admits distinct global minimizers `![2, 0] ≠ ![0, 2]`. -/
theorem complexOls_fin_two_rank_deficient_nonunique :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
    let y : Fin 2 → ℂ := ![2, 2]
    let γ₁ : Fin 2 → ℂ := ![2, 0]
    let γ₂ : Fin 2 → ℂ := ![0, 2]
    ¬ IsUnit (complexGramMatrix A).det ∧
      γ₁ ≠ γ₂ ∧
      IsMinOn (complexOlsObjective A y) Set.univ γ₁ ∧
      IsMinOn (complexOlsObjective A y) Set.univ γ₂ := by
  intro A y γ₁ γ₂
  have hgram : complexGramMatrix A = !![2, 2; 2, 2] := by
    ext i j
    dsimp only [A]
    fin_cases i <;> fin_cases j <;> simp [complexGramMatrix_apply]
  have hnot_unit : ¬ IsUnit (complexGramMatrix A).det := by
    rw [hgram, Matrix.det_fin_two, isUnit_iff_ne_zero]
    simp
  have hne : γ₁ ≠ γ₂ := by
    intro h
    have h0 := congrFun h 0
    simp [γ₁, γ₂] at h0
  have hobj₁ : complexOlsObjective A y γ₁ = 0 := by
    dsimp only [A, y, γ₁]
    simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  have hobj₂ : complexOlsObjective A y γ₂ = 0 := by
    dsimp only [A, y, γ₂]
    simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  refine ⟨hnot_unit, hne, ?_, ?_⟩
  · intro γ _
    change complexOlsObjective A y γ₁ ≤ complexOlsObjective A y γ
    rw [hobj₁]
    exact complexOlsObjective_nonneg A y γ
  · intro γ _
    change complexOlsObjective A y γ₂ ≤ complexOlsObjective A y γ
    rw [hobj₂]
    exact complexOlsObjective_nonneg A y γ

end ComplexOLSWitnesses

end ProbabilityTheory
