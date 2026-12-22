module

public import Mathlib.Analysis.Matrix.Order

import PaperLib.Optimization.Conic.YakubovichSLemma
import TauCeti.Analysis.Matrix.Realify

/-!
# Complex Inhomogeneous Yakubovich $\mathcal{S}$-Lemma

For finite-dimensional complex Hermitian matrices `Matrix n n ℂ` (`[Fintype n]`), this module
develops the inhomogeneous complex quadratic-form and homogenized Hermitian block-matrix API,
unconditional linear matrix inequality (LMI) sufficiency, the exact complex inhomogeneous
Yakubovich $\mathcal{S}$-lemma proved via `Matrix.realify` and the real inhomogeneous
$\mathcal{S}$-lemma `Matrix.sLemma_inhomog_iff`, and concrete `Fin 2` and `Fin 1` non-vacuity and
Slater-sharpness witnesses:

1. **Complex inhomogeneous quadratic forms**:
   `Matrix.complexInhomogQuad A b c x = (star x ⬝ᵥ A *ᵥ x).re + 2 * (star b ⬝ᵥ x).re + c` with
   definitional, evaluation, zero, homogeneous, negation, addition, subtraction, and real-scaling
   lemmas (`Matrix.complexInhomogQuad_def`, `Matrix.complexInhomogQuad_apply`,
   `Matrix.complexInhomogQuad_zero`, `Matrix.complexInhomogQuad_homog`,
   `Matrix.complexInhomogQuad_neg`, `Matrix.complexInhomogQuad_add`,
   `Matrix.complexInhomogQuad_sub`, `Matrix.complexInhomogQuad_smul`).
2. **Homogenized Hermitian block matrices**:
   `Matrix.complexHomogQuadMatrix A b c` on `(n ⊕ Unit) × (n ⊕ Unit)` with `@[simp, grind =]` block
   entry formulas (`Matrix.complexHomogQuadMatrix_inl_inl`,
   `Matrix.complexHomogQuadMatrix_inl_inr`, `Matrix.complexHomogQuadMatrix_inr_inl`,
   `Matrix.complexHomogQuadMatrix_inr_inr`), Hermitian preservation
   (`Matrix.IsHermitian.complexHomogQuadMatrix`, `Matrix.complexHomogQuadMatrix_isHermitian_iff`),
   algebraic operations (`Matrix.complexHomogQuadMatrix_neg`,
   `Matrix.complexHomogQuadMatrix_add`, `Matrix.complexHomogQuadMatrix_sub`,
   `Matrix.complexHomogQuadMatrix_smul`), quadratic form identities
   (`Matrix.sumElim_complexHomogQuadMatrix_mulVec`,
   `Matrix.sumElim_one_complexHomogQuadMatrix_mulVec`,
   `Matrix.sumElim_complexHomogQuadMatrix_mulVec_eq_normSq_mul`), and exact positive/negative
   semidefinite characterizations (`Matrix.complexHomogQuadMatrix_posSemidef_iff`,
   `Matrix.neg_complexHomogQuadMatrix_posSemidef_iff`).
3. **Unconditional LMI sufficiency and Complex Inhomogeneous Yakubovich $\mathcal{S}$-Lemma**:
   unconditional sufficiency (`Matrix.complexInhomogQuad_nonpos_of_lmi`,
   `Matrix.complexInhomogQuad_nonneg_of_lmi`) and, under Slater strict feasibility
   `∃ x₀, complexInhomogQuad A₁ b₁ c₁ x₀ < 0`, exact equivalence between quadratic implication,
   multiplier domination, Hermitian LMI difference/sum certificates, and strict infeasibility
   (`Matrix.complex_sLemma_inhomog_iff`, `Matrix.complex_sLemma_inhomog_lmi_iff`,
   `Matrix.complex_sLemma_inhomog_ge_lmi_iff`,
   `Matrix.complex_sLemma_inhomog_not_exists_lt_iff`).
4. **Non-vacuity and Slater-sharpness witnesses**:
   explicit `Fin 2` witness (`Matrix.exists_complex_sLemma_inhomog_witness_fin_two`) and `Fin 1`
   Slater-sharpness witness (`Matrix.exists_complex_sLemma_inhomog_slater_sharpness_fin_one`).

## Main declarations

- `Matrix.complexInhomogQuad`, `Matrix.complexInhomogQuad_def`, `Matrix.complexInhomogQuad_apply`,
  `Matrix.complexInhomogQuad_zero`, `Matrix.complexInhomogQuad_homog`,
  `Matrix.complexInhomogQuad_neg`, `Matrix.complexInhomogQuad_add`,
  `Matrix.complexInhomogQuad_sub`, `Matrix.complexInhomogQuad_smul`.
- `Matrix.complexHomogQuadMatrix`, `Matrix.complexHomogQuadMatrix_def`,
  `Matrix.complexHomogQuadMatrix_inl_inl`, `Matrix.complexHomogQuadMatrix_inl_inr`,
  `Matrix.complexHomogQuadMatrix_inr_inl`, `Matrix.complexHomogQuadMatrix_inr_inr`,
  `Matrix.IsHermitian.complexHomogQuadMatrix`, `Matrix.complexHomogQuadMatrix_isHermitian_iff`,
  `Matrix.complexHomogQuadMatrix_neg`, `Matrix.complexHomogQuadMatrix_add`,
  `Matrix.complexHomogQuadMatrix_sub`, `Matrix.complexHomogQuadMatrix_smul`,
  `Matrix.sumElim_complexHomogQuadMatrix_mulVec`,
  `Matrix.sumElim_one_complexHomogQuadMatrix_mulVec`,
  `Matrix.sumElim_complexHomogQuadMatrix_mulVec_eq_normSq_mul`,
  `Matrix.complexHomogQuadMatrix_posSemidef_iff`,
  `Matrix.neg_complexHomogQuadMatrix_posSemidef_iff`.
- `Matrix.complexInhomogQuad_nonpos_of_lmi`, `Matrix.complexInhomogQuad_nonneg_of_lmi`,
  `Matrix.complex_sLemma_inhomog_iff`, `Matrix.complex_sLemma_inhomog_lmi_iff`,
  `Matrix.complex_sLemma_inhomog_ge_lmi_iff`,
  `Matrix.complex_sLemma_inhomog_not_exists_lt_iff`.
- `Matrix.exists_complex_sLemma_inhomog_witness_fin_two`,
  `Matrix.exists_complex_sLemma_inhomog_slater_sharpness_fin_one`.

## References

* Shuai Ma, Haihong Sheng, Ruixin Yang, Hang Li, Youlong Wu, et al., *Covert Beamforming Design
  for Integrated Radar Sensing and Communication Systems*, arXiv:2208.05878 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder Matrix MatrixOrder

namespace Matrix

/-! ### Complex Inhomogeneous Quadratic Forms and Homogenized Hermitian Block Matrices -/

section ComplexInhomogQuad

variable {n : Type*}

/-- The inhomogeneous real-valued quadratic form
`x ↦ (star x ⬝ᵥ A *ᵥ x).re + 2 * (star b ⬝ᵥ x).re + c` associated with complex matrix
`A : Matrix n n ℂ`, linear vector `b : n → ℂ`, and real constant `c : ℝ`. -/
def complexInhomogQuad [Fintype n] (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ) (x : n → ℂ) : ℝ :=
  (star x ⬝ᵥ A *ᵥ x).re + 2 * (star b ⬝ᵥ x).re + c

/-- Definitional expansion of `Matrix.complexInhomogQuad`. -/
lemma complexInhomogQuad_def [Fintype n] (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ) :
    complexInhomogQuad A b c = fun x ↦ (star x ⬝ᵥ A *ᵥ x).re + 2 * (star b ⬝ᵥ x).re + c :=
  rfl

/-- Evaluation formula for `Matrix.complexInhomogQuad`. -/
@[simp, grind =]
lemma complexInhomogQuad_apply [Fintype n] (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ) (x : n → ℂ) :
    complexInhomogQuad A b c x = (star x ⬝ᵥ A *ᵥ x).re + 2 * (star b ⬝ᵥ x).re + c :=
  rfl

/-- Evaluating `Matrix.complexInhomogQuad` at `0` recovers its constant term `c`. -/
lemma complexInhomogQuad_zero [Fintype n] (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ) :
    complexInhomogQuad A b c 0 = c := by
  simp

/-- When the linear and constant terms vanish, `Matrix.complexInhomogQuad` reduces to
`(star x ⬝ᵥ A *ᵥ x).re`. -/
lemma complexInhomogQuad_homog [Fintype n] (A : Matrix n n ℂ) (x : n → ℂ) :
    complexInhomogQuad A 0 0 x = (star x ⬝ᵥ A *ᵥ x).re := by
  simp

/-- Negation rule for `Matrix.complexInhomogQuad`. -/
lemma complexInhomogQuad_neg [Fintype n] (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ) (x : n → ℂ) :
    complexInhomogQuad (-A) (-b) (-c) x = -complexInhomogQuad A b c x := by
  simp only [complexInhomogQuad_apply, neg_mulVec, dotProduct_neg, star_neg, neg_dotProduct,
    Complex.neg_re]
  ring

/-- Additivity of `Matrix.complexInhomogQuad` in its quadratic, linear, and constant
coefficients. -/
lemma complexInhomogQuad_add [Fintype n] (A₁ A₂ : Matrix n n ℂ) (b₁ b₂ : n → ℂ) (c₁ c₂ : ℝ)
    (x : n → ℂ) :
    complexInhomogQuad (A₁ + A₂) (b₁ + b₂) (c₁ + c₂) x =
      complexInhomogQuad A₁ b₁ c₁ x + complexInhomogQuad A₂ b₂ c₂ x := by
  simp only [complexInhomogQuad_apply, add_mulVec, dotProduct_add, star_add, add_dotProduct,
    Complex.add_re]
  ring

/-- Subtraction rule for `Matrix.complexInhomogQuad` in its coefficients. -/
lemma complexInhomogQuad_sub [Fintype n] (A₁ A₂ : Matrix n n ℂ) (b₁ b₂ : n → ℂ) (c₁ c₂ : ℝ)
    (x : n → ℂ) :
    complexInhomogQuad (A₁ - A₂) (b₁ - b₂) (c₁ - c₂) x =
      complexInhomogQuad A₁ b₁ c₁ x - complexInhomogQuad A₂ b₂ c₂ x := by
  simp only [complexInhomogQuad_apply, sub_mulVec, dotProduct_sub, star_sub, sub_dotProduct,
    Complex.sub_re]
  ring

/-- Real scalar multiplication rule for `Matrix.complexInhomogQuad` in its coefficients. -/
lemma complexInhomogQuad_smul [Fintype n] (r : ℝ) (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ)
    (x : n → ℂ) :
    complexInhomogQuad (r • A) (r • b) (r * c) x = r * complexInhomogQuad A b c x := by
  simp only [complexInhomogQuad_apply, smul_mulVec, dotProduct_smul, star_smul, star_trivial,
    smul_dotProduct, Complex.real_smul, Complex.re_ofReal_mul]
  ring

/-- The `(n ⊕ Unit) × (n ⊕ Unit)` homogenized complex block matrix associated with
`complexInhomogQuad A b c`. -/
def complexHomogQuadMatrix (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ :=
  fromBlocks A (Matrix.of fun i _ ↦ b i) (Matrix.of fun _ j ↦ star (b j))
    (Matrix.of fun _ _ ↦ (c : ℂ))

/-- Definitional expansion of `Matrix.complexHomogQuadMatrix`. -/
lemma complexHomogQuadMatrix_def (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ) :
    complexHomogQuadMatrix A b c =
      fromBlocks A (Matrix.of fun i _ ↦ b i) (Matrix.of fun _ j ↦ star (b j))
        (Matrix.of fun _ _ ↦ (c : ℂ)) :=
  rfl

@[simp, grind =]
lemma complexHomogQuadMatrix_inl_inl (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ) (i j : n) :
    complexHomogQuadMatrix A b c (Sum.inl i) (Sum.inl j) = A i j :=
  rfl

@[simp, grind =]
lemma complexHomogQuadMatrix_inl_inr (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ) (i : n) (u : Unit) :
    complexHomogQuadMatrix A b c (Sum.inl i) (Sum.inr u) = b i :=
  rfl

@[simp, grind =]
lemma complexHomogQuadMatrix_inr_inl (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ) (u : Unit) (j : n) :
    complexHomogQuadMatrix A b c (Sum.inr u) (Sum.inl j) = star (b j) :=
  rfl

@[simp, grind =]
lemma complexHomogQuadMatrix_inr_inr (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ) (u v : Unit) :
    complexHomogQuadMatrix A b c (Sum.inr u) (Sum.inr v) = (c : ℂ) :=
  rfl

/-- If `A` is Hermitian, then its homogenized block matrix `Matrix.complexHomogQuadMatrix A b c`
is Hermitian. -/
theorem IsHermitian.complexHomogQuadMatrix {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (b : n → ℂ) (c : ℝ) :
    (complexHomogQuadMatrix A b c).IsHermitian := by
  ext (i | u) (j | v)
  · simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA i) j
  · simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply]

/-- `Matrix.complexHomogQuadMatrix A b c` is Hermitian if and only if `A` is Hermitian. -/
theorem complexHomogQuadMatrix_isHermitian_iff {A : Matrix n n ℂ} {b : n → ℂ} {c : ℝ} :
    (complexHomogQuadMatrix A b c).IsHermitian ↔ A.IsHermitian := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.complexHomogQuadMatrix b c⟩
  ext i j
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h (Sum.inl i)) (Sum.inl j)

/-- Negation rule for `Matrix.complexHomogQuadMatrix` in its coefficients. -/
lemma complexHomogQuadMatrix_neg (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ) :
    complexHomogQuadMatrix (-A) (-b) (-c) = -complexHomogQuadMatrix A b c := by
  ext (i | u) (j | v) <;> simp

/-- Additivity of `Matrix.complexHomogQuadMatrix` in its coefficients. -/
lemma complexHomogQuadMatrix_add (A₁ A₂ : Matrix n n ℂ) (b₁ b₂ : n → ℂ) (c₁ c₂ : ℝ) :
    complexHomogQuadMatrix (A₁ + A₂) (b₁ + b₂) (c₁ + c₂) =
      complexHomogQuadMatrix A₁ b₁ c₁ + complexHomogQuadMatrix A₂ b₂ c₂ := by
  ext (i | u) (j | v) <;> simp

/-- Subtraction rule for `Matrix.complexHomogQuadMatrix` in its coefficients. -/
lemma complexHomogQuadMatrix_sub (A₁ A₂ : Matrix n n ℂ) (b₁ b₂ : n → ℂ) (c₁ c₂ : ℝ) :
    complexHomogQuadMatrix (A₁ - A₂) (b₁ - b₂) (c₁ - c₂) =
      complexHomogQuadMatrix A₁ b₁ c₁ - complexHomogQuadMatrix A₂ b₂ c₂ := by
  ext (i | u) (j | v) <;> simp

/-- Real scalar multiplication rule for `Matrix.complexHomogQuadMatrix` in its coefficients. -/
lemma complexHomogQuadMatrix_smul (r : ℝ) (A : Matrix n n ℂ) (b : n → ℂ) (c : ℝ) :
    complexHomogQuadMatrix (r • A) (r • b) (r * c) = r • complexHomogQuadMatrix A b c := by
  ext (i | u) (j | v) <;> simp [Complex.real_smul]

private lemma sumElim_complexHomogQuadMatrix_mulVec_complex [Fintype n] (A : Matrix n n ℂ)
    (b : n → ℂ) (c : ℝ) (x : n → ℂ) (t : ℂ) :
    star (x ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ complexHomogQuadMatrix A b c *ᵥ
        (x ⊕ᵥ fun _ : Unit ↦ t) =
      star x ⬝ᵥ A *ᵥ x + t * (star x ⬝ᵥ b) + star t * (star b ⬝ᵥ x) +
        (c : ℂ) * (star t * t) := by
  rw [complexHomogQuadMatrix_def, fromBlocks_mulVec]
  have hstar : star (x ⊕ᵥ fun _ : Unit ↦ t) = star x ⊕ᵥ fun _ : Unit ↦ star t := by
    ext (i | u) <;> rfl
  rw [hstar, sumElim_dotProduct_sumElim]
  have h1 : (Matrix.of fun i (_ : Unit) ↦ b i) *ᵥ (fun _ : Unit ↦ t) = t • b := by
    ext i; simp [mulVec, dotProduct, mul_comm]
  have h2 : (Matrix.of fun (_ : Unit) j ↦ star (b j)) *ᵥ x = fun _ : Unit ↦ star b ⬝ᵥ x := by
    ext u; simp [mulVec, dotProduct]
  have h3 : (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (c : ℂ)) *ᵥ (fun _ : Unit ↦ t) =
      fun _ : Unit ↦ (c : ℂ) * t := by
    ext u; simp [mulVec, dotProduct]
  change star x ⬝ᵥ (A *ᵥ x + (Matrix.of fun i (_ : Unit) ↦ b i) *ᵥ (fun _ : Unit ↦ t)) +
      (fun _ : Unit ↦ star t) ⬝ᵥ
        ((Matrix.of fun (_ : Unit) j ↦ star (b j)) *ᵥ x +
          (Matrix.of fun (_ : Unit) (_ : Unit) ↦ (c : ℂ)) *ᵥ (fun _ : Unit ↦ t)) = _
  rw [h1, h2, h3, dotProduct_add, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, Pi.add_apply, Fintype.sum_unique]
  ring

/-- Quadratic form identity for `Matrix.complexHomogQuadMatrix A b c` at a general homogenized
complex vector `x ⊕ᵥ fun _ : Unit ↦ t`. -/
theorem sumElim_complexHomogQuadMatrix_mulVec [Fintype n] (A : Matrix n n ℂ) (b : n → ℂ)
    (c : ℝ) (x : n → ℂ) (t : ℂ) :
    (star (x ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ complexHomogQuadMatrix A b c *ᵥ
        (x ⊕ᵥ fun _ : Unit ↦ t)).re =
      (star x ⬝ᵥ A *ᵥ x).re + 2 * (star t * (star b ⬝ᵥ x)).re + c * Complex.normSq t := by
  rw [sumElim_complexHomogQuadMatrix_mulVec_complex]
  have hdot : star (star b ⬝ᵥ x) = star x ⬝ᵥ b := by
    simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star]
  have hconj : star (star t * (star b ⬝ᵥ x)) = t * (star x ⬝ᵥ b) := by
    rw [star_mul, star_star, hdot, mul_comm]
  have hre : (t * (star x ⬝ᵥ b)).re = (star t * (star b ⬝ᵥ x)).re := by
    rw [← hconj, Complex.star_def, Complex.conj_re]
  have hnorm : star t * t = (Complex.normSq t : ℂ) := by
    apply Complex.ext <;> simp [Complex.normSq_apply]
    ring
  simp only [Complex.add_re]
  rw [hre, hnorm, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- Evaluating the real part of the quadratic form of `Matrix.complexHomogQuadMatrix A b c` at
`x ⊕ᵥ fun _ ↦ 1` recovers `Matrix.complexInhomogQuad A b c x`. -/
theorem sumElim_one_complexHomogQuadMatrix_mulVec [Fintype n] (A : Matrix n n ℂ) (b : n → ℂ)
    (c : ℝ) (x : n → ℂ) :
    (star (x ⊕ᵥ fun _ : Unit ↦ (1 : ℂ)) ⬝ᵥ complexHomogQuadMatrix A b c *ᵥ
        (x ⊕ᵥ fun _ : Unit ↦ (1 : ℂ))).re =
      complexInhomogQuad A b c x := by
  rw [sumElim_complexHomogQuadMatrix_mulVec, complexInhomogQuad_apply]
  simp

/-- For `t ≠ 0`, the real part of the quadratic form of `Matrix.complexHomogQuadMatrix A b c` at
`x ⊕ᵥ fun _ ↦ t` equals `Complex.normSq t * complexInhomogQuad A b c (t⁻¹ • x)`. -/
theorem sumElim_complexHomogQuadMatrix_mulVec_eq_normSq_mul [Fintype n] (A : Matrix n n ℂ)
    (b : n → ℂ) (c : ℝ) (x : n → ℂ) {t : ℂ} (ht : t ≠ 0) :
    (star (x ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ complexHomogQuadMatrix A b c *ᵥ
        (x ⊕ᵥ fun _ : Unit ↦ t)).re =
      Complex.normSq t * complexInhomogQuad A b c (t⁻¹ • x) := by
  rw [sumElim_complexHomogQuadMatrix_mulVec, complexInhomogQuad_apply]
  have hnorm : (Complex.normSq t : ℂ) = star t * t := by
    apply Complex.ext <;> simp [Complex.normSq_apply]
    ring
  have hquad : Complex.normSq t * (star (t⁻¹ • x) ⬝ᵥ A *ᵥ (t⁻¹ • x)).re =
      (star x ⬝ᵥ A *ᵥ x).re := by
    rw [← Complex.re_ofReal_mul, hnorm]
    congr 1
    simp only [mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul, star_inv₀]
    calc (star t * t) * (t⁻¹ * ((star t)⁻¹ * (star x ⬝ᵥ A *ᵥ x)))
        = (star t * (star t)⁻¹) * (t * t⁻¹) * (star x ⬝ᵥ A *ᵥ x) := by ring
      _ = star x ⬝ᵥ A *ᵥ x := by
          rw [mul_inv_cancel₀ (star_ne_zero.mpr ht), mul_inv_cancel₀ ht, one_mul, one_mul]
  have hlin : Complex.normSq t * (star b ⬝ᵥ (t⁻¹ • x)).re =
      (star t * (star b ⬝ᵥ x)).re := by
    rw [← Complex.re_ofReal_mul, hnorm]
    congr 1
    simp only [dotProduct_smul, smul_eq_mul]
    calc (star t * t) * (t⁻¹ * (star b ⬝ᵥ x))
        = star t * (t * t⁻¹) * (star b ⬝ᵥ x) := by ring
      _ = star t * (star b ⬝ᵥ x) := by rw [mul_inv_cancel₀ ht, mul_one]
  rw [mul_add, mul_add, hquad, ← mul_assoc, mul_comm (Complex.normSq t) 2, mul_assoc, hlin,
    mul_comm (Complex.normSq t) c]

private lemma nonneg_of_forall_nonneg_quad_nonneg {p q k : ℝ}
    (h : ∀ r : ℝ, 0 ≤ r → 0 ≤ p * r ^ 2 + q * r + k) : 0 ≤ p := by
  by_contra! hp
  let r : ℝ := max 1 ((|q| + |k| + 1) / (-p))
  have hp_pos : 0 < -p := by linarith
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr0 : 0 ≤ r := by linarith
  have hpr : |q| + |k| + 1 ≤ (-p) * r := by
    have hdiv : (|q| + |k| + 1) / (-p) ≤ r := le_max_right _ _
    linarith [(div_le_iff₀ hp_pos).mp hdiv]
  have hq : q ≤ |q| := le_abs_self q
  have hk : k ≤ |k| := le_abs_self k
  have hval := h r hr0
  have h1 : |k| + 1 ≤ (-p) * r - q := by linarith
  have h2 : r * (|k| + 1) ≤ r * ((-p) * r - q) := mul_le_mul_of_nonneg_left h1 hr0
  have h3 : 1 ≤ r * (|k| + 1) - |k| := by nlinarith [abs_nonneg k]
  nlinarith

private def splitComplexVec {m : Type*} (x : m → ℂ) : m ⊕ m → ℝ :=
  Sum.elim (fun i ↦ (x i).re) (fun i ↦ (x i).im)

private def joinComplexVec {m : Type*} (y : m ⊕ m → ℝ) : m → ℂ :=
  fun i ↦ ⟨y (Sum.inl i), y (Sum.inr i)⟩

private lemma splitComplexVec_joinComplexVec {m : Type*} (y : m ⊕ m → ℝ) :
    splitComplexVec (joinComplexVec y) = y := by
  ext (i | i) <;> rfl

private lemma dotProduct_realify_splitComplexVec {m : Type*} [Fintype m]
    (M : Matrix m m ℂ) (z : m → ℂ) :
    splitComplexVec z ⬝ᵥ M.realify *ᵥ splitComplexVec z = (star z ⬝ᵥ M *ᵥ z).re := by
  simpa [splitComplexVec] using dotProduct_realify_mulVec M z

private lemma real_posSemidef_iff {m : Type*} [Fintype m] (R : Matrix m m ℝ) :
    R.PosSemidef ↔ R.IsSymm ∧ ∀ w : m → ℝ, 0 ≤ w ⬝ᵥ R *ᵥ w := by
  have hle : R.PosSemidef ↔ -R ≤ 0 := by
    rw [Matrix.le_iff, zero_sub, neg_neg]
  rw [hle, le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
  refine ⟨fun ⟨hsymm, hquad⟩ ↦ ⟨?_, fun w ↦ ?_⟩, fun ⟨hsymm, hquad⟩ ↦ ⟨?_, fun w ↦ ?_⟩⟩
  · simpa [IsSymm, transpose_neg] using hsymm
  · have hw := hquad w
    simp only [neg_mulVec, dotProduct_neg, neg_nonpos] at hw
    exact hw
  · simpa [IsSymm, transpose_neg] using hsymm
  · simp only [neg_mulVec, dotProduct_neg, neg_nonpos]
    exact hquad w

/-- The homogenized complex block matrix `Matrix.complexHomogQuadMatrix A b c` is positive
semidefinite if and only if `A` is Hermitian and `0 ≤ complexInhomogQuad A b c x` for all
`x : n → ℂ`. -/
theorem complexHomogQuadMatrix_posSemidef_iff [Fintype n] {A : Matrix n n ℂ} {b : n → ℂ}
    {c : ℝ} :
    (complexHomogQuadMatrix A b c).PosSemidef ↔
      A.IsHermitian ∧ ∀ x : n → ℂ, 0 ≤ complexInhomogQuad A b c x := by
  rw [← posSemidef_realify_iff, real_posSemidef_iff]
  have hsymm_iff :
      (complexHomogQuadMatrix A b c).realify.IsSymm ↔ A.IsHermitian := by
    rw [← complexHomogQuadMatrix_isHermitian_iff (A := A) (b := b) (c := c)]
    refine ⟨fun h ↦ realify_injective ?_, fun h ↦ h.isSymm_realify⟩
    rw [realify_conjTranspose, h.eq]
  have hquad_iff :
      (∀ w : (n ⊕ Unit) ⊕ (n ⊕ Unit) → ℝ,
        0 ≤ w ⬝ᵥ (complexHomogQuadMatrix A b c).realify *ᵥ w) ↔
      ∀ x : n → ℂ, 0 ≤ complexInhomogQuad A b c x := by
    refine ⟨fun h x ↦ ?_, fun h w ↦ ?_⟩
    · have hz := h (splitComplexVec (x ⊕ᵥ fun _ : Unit ↦ (1 : ℂ)))
      rwa [dotProduct_realify_splitComplexVec, sumElim_one_complexHomogQuadMatrix_mulVec] at hz
    · rw [← splitComplexVec_joinComplexVec w, dotProduct_realify_splitComplexVec]
      let z : n ⊕ Unit → ℂ := joinComplexVec w
      let x : n → ℂ := z ∘ Sum.inl
      let t : ℂ := z (Sum.inr ())
      have hz : z = x ⊕ᵥ fun _ : Unit ↦ t := by ext (i | ⟨⟩) <;> rfl
      change 0 ≤ (star z ⬝ᵥ complexHomogQuadMatrix A b c *ᵥ z).re
      rw [hz]
      by_cases ht : t = 0
      · rw [ht, sumElim_complexHomogQuadMatrix_mulVec]
        simp only [star_zero, zero_mul, Complex.zero_re, mul_zero, Complex.normSq_zero, add_zero]
        refine nonneg_of_forall_nonneg_quad_nonneg
          (q := 2 * (star b ⬝ᵥ x).re) (k := c) fun r _ ↦ ?_
        have hr := h ((r : ℂ) • x)
        simp only [complexInhomogQuad_apply, mulVec_smul, dotProduct_smul, star_smul,
          smul_dotProduct, smul_eq_mul, Complex.re_ofReal_mul] at hr
        rw [Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul] at hr
        linarith
      · rw [sumElim_complexHomogQuadMatrix_mulVec_eq_normSq_mul A b c x ht]
        exact mul_nonneg (Complex.normSq_nonneg t) (h (t⁻¹ • x))
  rw [hsymm_iff, hquad_iff]

/-- The negated homogenized complex block matrix `-Matrix.complexHomogQuadMatrix A b c` is
positive semidefinite if and only if `A` is Hermitian and `complexInhomogQuad A b c x ≤ 0` for
all `x : n → ℂ`. -/
theorem neg_complexHomogQuadMatrix_posSemidef_iff [Fintype n] {A : Matrix n n ℂ} {b : n → ℂ}
    {c : ℝ} :
    (-complexHomogQuadMatrix A b c).PosSemidef ↔
      A.IsHermitian ∧ ∀ x : n → ℂ, complexInhomogQuad A b c x ≤ 0 := by
  have hneg_herm : (-A).IsHermitian ↔ A.IsHermitian :=
    ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
  rw [← complexHomogQuadMatrix_neg, complexHomogQuadMatrix_posSemidef_iff, hneg_herm]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [complexInhomogQuad_neg, neg_nonneg]

end ComplexInhomogQuad

/-! ### Unconditional LMI Sufficiency and Complex Inhomogeneous Yakubovich $\mathcal{S}$-Lemma -/

section ComplexSLemma

variable {n : Type*}

private lemma complexInhomogQuad_le_mul_of_lmi [Fintype n] {A₁ A₂ : Matrix n n ℂ}
    {b₁ b₂ : n → ℂ} {c₁ c₂ : ℝ} {η : ℝ}
    (hLMI : (η • complexHomogQuadMatrix A₁ b₁ c₁ - complexHomogQuadMatrix A₂ b₂ c₂).PosSemidef)
    (x : n → ℂ) :
    complexInhomogQuad A₂ b₂ c₂ x ≤ η * complexInhomogQuad A₁ b₁ c₁ x := by
  rw [← complexHomogQuadMatrix_smul, ← complexHomogQuadMatrix_sub,
    complexHomogQuadMatrix_posSemidef_iff] at hLMI
  have hx := hLMI.2 x
  rw [complexInhomogQuad_sub, complexInhomogQuad_smul, sub_nonneg] at hx
  exact hx

/-- **Unconditional LMI sufficiency (nonpositive target)**: if `0 ≤ η` and
`η • complexHomogQuadMatrix A₁ b₁ c₁ - complexHomogQuadMatrix A₂ b₂ c₂` is positive semidefinite,
then `complexInhomogQuad A₁ b₁ c₁ x ≤ 0 → complexInhomogQuad A₂ b₂ c₂ x ≤ 0` for every
`x : n → ℂ` (without Hermitian or Slater hypotheses). -/
theorem complexInhomogQuad_nonpos_of_lmi [Fintype n] {A₁ A₂ : Matrix n n ℂ} {b₁ b₂ : n → ℂ}
    {c₁ c₂ : ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hLMI : (η • complexHomogQuadMatrix A₁ b₁ c₁ - complexHomogQuadMatrix A₂ b₂ c₂).PosSemidef)
    (x : n → ℂ) (hx : complexInhomogQuad A₁ b₁ c₁ x ≤ 0) :
    complexInhomogQuad A₂ b₂ c₂ x ≤ 0 :=
  le_trans (complexInhomogQuad_le_mul_of_lmi hLMI x) (mul_nonpos_of_nonneg_of_nonpos hη hx)

/-- **Unconditional LMI sufficiency (nonnegative target)**: if `0 ≤ η` and
`complexHomogQuadMatrix G g γ + η • complexHomogQuadMatrix A₁ b₁ c₁` is positive semidefinite,
then `complexInhomogQuad A₁ b₁ c₁ x ≤ 0 → 0 ≤ complexInhomogQuad G g γ x` for every `x : n → ℂ`
(without Hermitian or Slater hypotheses). -/
theorem complexInhomogQuad_nonneg_of_lmi [Fintype n] {G A₁ : Matrix n n ℂ} {g b₁ : n → ℂ}
    {γ c₁ : ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hLMI : (complexHomogQuadMatrix G g γ + η • complexHomogQuadMatrix A₁ b₁ c₁).PosSemidef)
    (x : n → ℂ) (hx : complexInhomogQuad A₁ b₁ c₁ x ≤ 0) :
    0 ≤ complexInhomogQuad G g γ x := by
  have hsub :
      (η • complexHomogQuadMatrix A₁ b₁ c₁ - complexHomogQuadMatrix (-G) (-g) (-γ)).PosSemidef := by
    simpa [complexHomogQuadMatrix_neg, sub_neg_eq_add, add_comm] using hLMI
  have hle := complexInhomogQuad_nonpos_of_lmi hη hsub x hx
  rwa [complexInhomogQuad_neg, neg_nonpos] at hle

private lemma splitComplexVec_dotProduct [Fintype n] (b x : n → ℂ) :
    splitComplexVec b ⬝ᵥ splitComplexVec x = (star b ⬝ᵥ x).re := by
  simp only [dotProduct, splitComplexVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma inhomogQuad_realify_splitComplexVec [Fintype n] (A : Matrix n n ℂ)
    (b : n → ℂ) (c : ℝ) (x : n → ℂ) :
    inhomogQuad A.realify (splitComplexVec b) c (splitComplexVec x) =
      complexInhomogQuad A b c x := by
  rw [inhomogQuad_apply, complexInhomogQuad_apply, splitComplexVec_dotProduct,
    dotProduct_realify_splitComplexVec]

private lemma inhomogQuad_realify_eq [Fintype n] (A : Matrix n n ℂ)
    (b : n → ℂ) (c : ℝ) (y : n ⊕ n → ℝ) :
    inhomogQuad A.realify (splitComplexVec b) c y =
      complexInhomogQuad A b c (joinComplexVec y) := by
  conv_lhs => rw [← splitComplexVec_joinComplexVec y]
  exact inhomogQuad_realify_splitComplexVec A b c (joinComplexVec y)

/-- **Complex Inhomogeneous Yakubovich $\mathcal{S}$-Lemma (multiplier form)**: for complex
Hermitian matrices `A₁` and `A₂`, vectors `b₁` and `b₂`, and real constants `c₁` and `c₂`
satisfying Slater strict feasibility `∃ x₀, complexInhomogQuad A₁ b₁ c₁ x₀ < 0`, the implication
`∀ x, complexInhomogQuad A₁ b₁ c₁ x ≤ 0 → complexInhomogQuad A₂ b₂ c₂ x ≤ 0` holds if and only if
there exists `η ≥ 0` such that `complexInhomogQuad A₂ b₂ c₂ x ≤ η * complexInhomogQuad A₁ b₁ c₁ x`
for all `x : n → ℂ`. -/
theorem complex_sLemma_inhomog_iff [Fintype n] {A₁ A₂ : Matrix n n ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) {b₁ b₂ : n → ℂ} {c₁ c₂ : ℝ}
    (hSlater : ∃ x₀ : n → ℂ, complexInhomogQuad A₁ b₁ c₁ x₀ < 0) :
    (∀ x : n → ℂ, complexInhomogQuad A₁ b₁ c₁ x ≤ 0 → complexInhomogQuad A₂ b₂ c₂ x ≤ 0) ↔
      ∃ η : ℝ, 0 ≤ η ∧ ∀ x : n → ℂ,
        complexInhomogQuad A₂ b₂ c₂ x ≤ η * complexInhomogQuad A₁ b₁ c₁ x := by
  obtain ⟨x₀, hx₀⟩ := hSlater
  have hSlater_real :
      ∃ y₀ : n ⊕ n → ℝ, inhomogQuad A₁.realify (splitComplexVec b₁) c₁ y₀ < 0 :=
    ⟨splitComplexVec x₀, by rwa [inhomogQuad_realify_splitComplexVec]⟩
  have himp_iff :
      (∀ x : n → ℂ, complexInhomogQuad A₁ b₁ c₁ x ≤ 0 → complexInhomogQuad A₂ b₂ c₂ x ≤ 0) ↔
        ∀ y : n ⊕ n → ℝ,
          inhomogQuad A₁.realify (splitComplexVec b₁) c₁ y ≤ 0 →
            inhomogQuad A₂.realify (splitComplexVec b₂) c₂ y ≤ 0 := by
    refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
    · rw [inhomogQuad_realify_eq] at hy ⊢
      exact h (joinComplexVec y) hy
    · rw [← inhomogQuad_realify_splitComplexVec] at hx ⊢
      exact h (splitComplexVec x) hx
  rw [himp_iff, sLemma_inhomog_iff hA₂.isSymm_realify hA₁.isSymm_realify hSlater_real]
  refine exists_congr fun η ↦ and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have hx := h (splitComplexVec x)
    rwa [inhomogQuad_realify_splitComplexVec, inhomogQuad_realify_splitComplexVec] at hx
  · rw [inhomogQuad_realify_eq, inhomogQuad_realify_eq]
    exact h (joinComplexVec y)

/-- **Complex Inhomogeneous Yakubovich $\mathcal{S}$-Lemma (LMI difference form)**: for complex
Hermitian matrices `A₁` and `A₂`, vectors `b₁` and `b₂`, and real constants `c₁` and `c₂`
satisfying Slater strict feasibility `∃ x₀, complexInhomogQuad A₁ b₁ c₁ x₀ < 0`, the implication
`∀ x, complexInhomogQuad A₁ b₁ c₁ x ≤ 0 → complexInhomogQuad A₂ b₂ c₂ x ≤ 0` holds if and only if
there exists `η ≥ 0` such that
`(η • complexHomogQuadMatrix A₁ b₁ c₁ - complexHomogQuadMatrix A₂ b₂ c₂).PosSemidef`. -/
theorem complex_sLemma_inhomog_lmi_iff [Fintype n] {A₁ A₂ : Matrix n n ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) {b₁ b₂ : n → ℂ} {c₁ c₂ : ℝ}
    (hSlater : ∃ x₀ : n → ℂ, complexInhomogQuad A₁ b₁ c₁ x₀ < 0) :
    (∀ x : n → ℂ, complexInhomogQuad A₁ b₁ c₁ x ≤ 0 → complexInhomogQuad A₂ b₂ c₂ x ≤ 0) ↔
      ∃ η : ℝ, 0 ≤ η ∧
        (η • complexHomogQuadMatrix A₁ b₁ c₁ - complexHomogQuadMatrix A₂ b₂ c₂).PosSemidef := by
  have hηA : ∀ η : ℝ, (η • A₁ - A₂).IsHermitian := fun η ↦ by
    have h1 : (η • A₁).IsHermitian := by
      ext i j
      simp [Matrix.conjTranspose_apply, Complex.real_smul, hA₁.apply]
    exact h1.sub hA₂
  rw [complex_sLemma_inhomog_iff hA₁ hA₂ hSlater]
  refine exists_congr fun η ↦ and_congr_right fun _ ↦ ?_
  rw [← complexHomogQuadMatrix_smul, ← complexHomogQuadMatrix_sub,
    complexHomogQuadMatrix_posSemidef_iff, and_iff_right (hηA η)]
  refine forall_congr' fun x ↦ ?_
  rw [complexInhomogQuad_sub, complexInhomogQuad_smul, sub_nonneg]

/-- **Complex Inhomogeneous Yakubovich $\mathcal{S}$-Lemma (LMI sum / lower-bound form)**: for
complex Hermitian matrices `A₁` and `G`, vectors `b₁` and `g`, and real constants `c₁` and `γ`
satisfying Slater strict feasibility `∃ x₀, complexInhomogQuad A₁ b₁ c₁ x₀ < 0`, the lower-bound
implication `∀ x, complexInhomogQuad A₁ b₁ c₁ x ≤ 0 → 0 ≤ complexInhomogQuad G g γ x` holds if and
only if there exists `η ≥ 0` such that
`(complexHomogQuadMatrix G g γ + η • complexHomogQuadMatrix A₁ b₁ c₁).PosSemidef`. -/
theorem complex_sLemma_inhomog_ge_lmi_iff [Fintype n] {A₁ G : Matrix n n ℂ}
    (hA₁ : A₁.IsHermitian) (hG : G.IsHermitian) {b₁ g : n → ℂ} {c₁ γ : ℝ}
    (hSlater : ∃ x₀ : n → ℂ, complexInhomogQuad A₁ b₁ c₁ x₀ < 0) :
    (∀ x : n → ℂ, complexInhomogQuad A₁ b₁ c₁ x ≤ 0 → 0 ≤ complexInhomogQuad G g γ x) ↔
      ∃ η : ℝ, 0 ≤ η ∧
        (complexHomogQuadMatrix G g γ + η • complexHomogQuadMatrix A₁ b₁ c₁).PosSemidef := by
  have hlhs :
      (∀ x : n → ℂ, complexInhomogQuad A₁ b₁ c₁ x ≤ 0 → 0 ≤ complexInhomogQuad G g γ x) ↔
        ∀ x : n → ℂ, complexInhomogQuad A₁ b₁ c₁ x ≤ 0 →
          complexInhomogQuad (-G) (-g) (-γ) x ≤ 0 := by
    refine forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_
    rw [complexInhomogQuad_neg, neg_nonpos]
  rw [hlhs, complex_sLemma_inhomog_lmi_iff hA₁ hG.neg hSlater]
  refine exists_congr fun η ↦ and_congr_right fun _ ↦ ?_
  rw [complexHomogQuadMatrix_neg, sub_neg_eq_add, add_comm]

/-- **Complex Inhomogeneous Yakubovich $\mathcal{S}$-Lemma (strict infeasibility form)**: for
complex Hermitian matrices `A₁` and `A₂`, vectors `b₁` and `b₂`, and real constants `c₁` and `c₂`
satisfying Slater strict feasibility `∃ x₀, complexInhomogQuad A₁ b₁ c₁ x₀ < 0`, the system
`complexInhomogQuad A₂ b₂ c₂ x < 0 ∧ complexInhomogQuad A₁ b₁ c₁ x ≤ 0` has no solution if and only
if there exists `η ≥ 0` such that
`0 ≤ complexInhomogQuad A₂ b₂ c₂ x + η * complexInhomogQuad A₁ b₁ c₁ x` for all `x : n → ℂ`. -/
theorem complex_sLemma_inhomog_not_exists_lt_iff [Fintype n] {A₁ A₂ : Matrix n n ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) {b₁ b₂ : n → ℂ} {c₁ c₂ : ℝ}
    (hSlater : ∃ x₀ : n → ℂ, complexInhomogQuad A₁ b₁ c₁ x₀ < 0) :
    (¬ ∃ x : n → ℂ, complexInhomogQuad A₂ b₂ c₂ x < 0 ∧ complexInhomogQuad A₁ b₁ c₁ x ≤ 0) ↔
      ∃ η : ℝ, 0 ≤ η ∧ ∀ x : n → ℂ,
        0 ≤ complexInhomogQuad A₂ b₂ c₂ x + η * complexInhomogQuad A₁ b₁ c₁ x := by
  have hlhs :
      (¬ ∃ x : n → ℂ, complexInhomogQuad A₂ b₂ c₂ x < 0 ∧ complexInhomogQuad A₁ b₁ c₁ x ≤ 0) ↔
        ∀ x : n → ℂ, complexInhomogQuad A₁ b₁ c₁ x ≤ 0 →
          complexInhomogQuad (-A₂) (-b₂) (-c₂) x ≤ 0 := by
    constructor
    · intro h x hx
      rw [complexInhomogQuad_neg, neg_nonpos]
      by_contra! hlt
      exact h ⟨x, hlt, hx⟩
    · rintro h ⟨x, hlt, hx⟩
      have hle := h x hx
      rw [complexInhomogQuad_neg, neg_nonpos] at hle
      linarith
  rw [hlhs, complex_sLemma_inhomog_iff hA₁ hA₂.neg hSlater]
  refine exists_congr fun η ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [complexInhomogQuad_neg]
  constructor <;> intro h <;> linarith

end ComplexSLemma

/-! ### Concrete `Fin 2` Non-Vacuity Witness and `Fin 1` Slater-Sharpness Witness -/

section Witnesses

/-- Nontrivial `Fin 2` witness for the Complex Inhomogeneous Yakubovich $\mathcal{S}$-Lemma: on
the shifted complex ball `|x₀|² + |x₁|² + 2 Im(x₀) ≤ 0` (strictly feasible at `![-I, 0]`), the
imaginary-part inequality `2 Im(x₀) ≤ 0` holds for every feasible `x : Fin 2 → ℂ`, yielding a
multiplier `η ≥ 0` with
`(η • complexHomogQuadMatrix A₁ b₁ c₁ - complexHomogQuadMatrix A₂ b₂ c₂).PosSemidef`. -/
theorem exists_complex_sLemma_inhomog_witness_fin_two :
    ∃ (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ) (b₁ b₂ : Fin 2 → ℂ) (c₁ c₂ : ℝ),
      A₁.IsHermitian ∧ A₂.IsHermitian ∧
      (∃ x₀ : Fin 2 → ℂ, complexInhomogQuad A₁ b₁ c₁ x₀ < 0) ∧
      (∀ x : Fin 2 → ℂ,
        complexInhomogQuad A₁ b₁ c₁ x ≤ 0 → complexInhomogQuad A₂ b₂ c₂ x ≤ 0) ∧
      ∃ η : ℝ, 0 ≤ η ∧
        (η • complexHomogQuadMatrix A₁ b₁ c₁ - complexHomogQuadMatrix A₂ b₂ c₂).PosSemidef := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let A₂ : Matrix (Fin 2) (Fin 2) ℂ := 0
  let b₁ : Fin 2 → ℂ := Fin.cases Complex.I fun _ ↦ 0
  let b₂ : Fin 2 → ℂ := Fin.cases Complex.I fun _ ↦ 0
  let c₁ : ℝ := 0
  let c₂ : ℝ := 0
  have hA₁ : A₁.IsHermitian := isHermitian_one
  have hA₂ : A₂.IsHermitian := isHermitian_zero
  have hb₁₀ : b₁ 0 = Complex.I := rfl
  have hb₁₁ : b₁ 1 = 0 := rfl
  have hb₂₀ : b₂ 0 = Complex.I := rfl
  have hb₂₁ : b₂ 1 = 0 := rfl
  have hQuad₁ : ∀ x : Fin 2 → ℂ,
      complexInhomogQuad A₁ b₁ c₁ x =
        (x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2 + 2 * (x 0).im := by
    intro x
    simp only [complexInhomogQuad_apply, A₁, c₁, one_mulVec, dotProduct, Fin.sum_univ_two,
      Pi.star_apply, hb₁₀, hb₁₁, Complex.star_def, Complex.conj_I, map_zero, zero_mul, add_zero,
      Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im]
    ring
  have hQuad₂ : ∀ x : Fin 2 → ℂ, complexInhomogQuad A₂ b₂ c₂ x = 2 * (x 0).im := by
    intro x
    simp only [complexInhomogQuad_apply, A₂, c₂, zero_mulVec, dotProduct, Fin.sum_univ_two,
      Pi.zero_apply, mul_zero, add_zero, Complex.zero_re, Pi.star_apply, hb₂₀, hb₂₁,
      Complex.star_def, Complex.conj_I, map_zero, zero_mul, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im]
    ring
  have hSlater : ∃ x₀ : Fin 2 → ℂ, complexInhomogQuad A₁ b₁ c₁ x₀ < 0 := by
    refine ⟨![-Complex.I, 0], ?_⟩
    rw [hQuad₁]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.neg_re, Complex.I_re,
      Complex.neg_im, Complex.I_im, Complex.zero_re, Complex.zero_im]
    norm_num
  have himp :
      ∀ x : Fin 2 → ℂ, complexInhomogQuad A₁ b₁ c₁ x ≤ 0 → complexInhomogQuad A₂ b₂ c₂ x ≤ 0 := by
    intro x hx
    rw [hQuad₁] at hx
    rw [hQuad₂]
    nlinarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im, sq_nonneg (x 1).re, sq_nonneg (x 1).im]
  exact ⟨A₁, A₂, b₁, b₂, c₁, c₂, hA₁, hA₂, hSlater, himp,
    (complex_sLemma_inhomog_lmi_iff hA₁ hA₂ hSlater).mp himp⟩

/-- Sharpness of Slater's condition in the Complex Inhomogeneous Yakubovich $\mathcal{S}$-Lemma
on `Fin 1`: for `|x₀|² ≤ 0 → Re(x₀) ≤ 0`, Slater strict feasibility fails, the implication holds
for every `x : Fin 1 → ℂ`, yet no `η ≥ 0` satisfies either the pointwise multiplier inequality or
the homogenized Hermitian LMI. -/
theorem exists_complex_sLemma_inhomog_slater_sharpness_fin_one :
    ∃ (A₁ A₂ : Matrix (Fin 1) (Fin 1) ℂ) (b₁ b₂ : Fin 1 → ℂ) (c₁ c₂ : ℝ),
      A₁.IsHermitian ∧ A₂.IsHermitian ∧
      (¬ ∃ x₀ : Fin 1 → ℂ, complexInhomogQuad A₁ b₁ c₁ x₀ < 0) ∧
      (∀ x : Fin 1 → ℂ,
        complexInhomogQuad A₁ b₁ c₁ x ≤ 0 → complexInhomogQuad A₂ b₂ c₂ x ≤ 0) ∧
      (¬ ∃ η : ℝ, 0 ≤ η ∧ ∀ x : Fin 1 → ℂ,
        complexInhomogQuad A₂ b₂ c₂ x ≤ η * complexInhomogQuad A₁ b₁ c₁ x) ∧
      ¬ ∃ η : ℝ, 0 ≤ η ∧
        (η • complexHomogQuadMatrix A₁ b₁ c₁ - complexHomogQuadMatrix A₂ b₂ c₂).PosSemidef := by
  let A₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
  let A₂ : Matrix (Fin 1) (Fin 1) ℂ := 0
  let b₁ : Fin 1 → ℂ := 0
  let b₂ : Fin 1 → ℂ := fun _ ↦ (1 / 2 : ℂ)
  let c₁ : ℝ := 0
  let c₂ : ℝ := 0
  have hQuad₁ : ∀ x : Fin 1 → ℂ, complexInhomogQuad A₁ b₁ c₁ x = (x 0).re ^ 2 + (x 0).im ^ 2 := by
    intro x
    simp only [complexInhomogQuad_apply, A₁, b₁, c₁, one_mulVec, dotProduct, Fin.sum_univ_one,
      Pi.star_apply, Pi.zero_apply, star_zero, zero_mul, Complex.zero_re, mul_zero, add_zero,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
    ring
  have hQuad₂ : ∀ x : Fin 1 → ℂ, complexInhomogQuad A₂ b₂ c₂ x = (x 0).re := by
    intro x
    simp only [complexInhomogQuad_apply, A₂, b₂, c₂, zero_mulVec, dotProduct, Fin.sum_univ_one,
      Pi.zero_apply, mul_zero, Complex.zero_re, zero_add, add_zero, Pi.star_apply]
    have hstar : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      apply Complex.ext <;> simp
    rw [hstar, Complex.mul_re]
    norm_num
    ring
  have hno_mult : ¬ ∃ η : ℝ, 0 ≤ η ∧ ∀ x : Fin 1 → ℂ,
      complexInhomogQuad A₂ b₂ c₂ x ≤ η * complexInhomogQuad A₁ b₁ c₁ x := by
    rintro ⟨η, hη, hle⟩
    let t : ℝ := 1 / (η + 1)
    have htest := hle (fun _ ↦ (t : ℂ))
    rw [hQuad₂, hQuad₁] at htest
    simp only [Complex.ofReal_re, Complex.ofReal_im, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] at htest
    have hmul : t * (η + 1) = 1 := by
      dsimp [t]
      field_simp [show η + 1 ≠ 0 by linarith]
    have hscaled : t * (η + 1) ^ 2 ≤ η * (t * (η + 1)) ^ 2 := by
      nlinarith [sq_nonneg (η + 1)]
    rw [hmul] at hscaled
    nlinarith
  refine ⟨A₁, A₂, b₁, b₂, c₁, c₂, isHermitian_one, isHermitian_zero, ?_, ?_, hno_mult, ?_⟩
  · rintro ⟨x₀, hx₀⟩
    rw [hQuad₁] at hx₀
    linarith [sq_nonneg (x₀ 0).re, sq_nonneg (x₀ 0).im]
  · intro x hx
    rw [hQuad₁] at hx
    rw [hQuad₂]
    nlinarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im]
  · rintro ⟨η, hη, hLMI⟩
    exact hno_mult ⟨η, hη, fun x ↦ complexInhomogQuad_le_mul_of_lmi hLMI x⟩

end Witnesses

end Matrix
