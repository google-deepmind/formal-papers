module

public import PaperLib.Analysis.OrthogonalPolynomials.UnitCircle

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Orthonormal OPUC, Christoffel–Darboux Kernel, Perturbed Szegő Updates, and Poisson Witnesses

Building on the monic orthogonal polynomials on the unit circle from
`PaperLib.Analysis.OrthogonalPolynomials.UnitCircle`, this module develops:

1. **Orthonormal OPUC (`opucOrthonormalPhi`, `opucOrthonormalPhiStar`)**: `L²(Circle, μ)`
   normalized polynomials `φ_n(μ)` and their reversed counterparts `φ_n^*(μ)`, their
   orthonormality, and the orthonormal forward Szegő recurrence in terms of the Verblunsky
   parameters `a_n = -conj(verblunskyAlpha μ (n + 1))`.
2. **Christoffel–Darboux kernel (`opucReproKernel`, `opucReproKernelPoly`)**: the reproducing
   kernel `K_n(z₁, z₂) = ∑_{k < n} conj(φ_k(z₂)) φ_k(z₁)`, its reproducing property on
   polynomials of degree `< n`, and the Christoffel–Darboux identity.
3. **Perturbed Szegő polynomials (`opucPerturbedPhi`, `opucPerturbedPhiStar`)**: one-step Szegő
   updates with an arbitrary parameter `a` in the open unit disk `‖a‖ < 1`, the Christoffel–Darboux
   invariance identity, positivity on `‖z‖ < 1`, and nonvanishing of `φ̃_n^*` on `‖z‖ ≤ 1`.
4. **Poisson-kernel OPUC witnesses (`poissonKernelCircleMeasure`)**: explicit degree-1
   Bernstein–Szegő measures on `Circle` with parameter `w` (`‖w‖ < 1`), probability-measure and
   full-support proofs, and closed-form formulas for `Φ_n`, `Φ_n^*`, `φ_n`, and `φ_n^*`.

Second-kind orthogonal polynomials `opucOrthonormalPsi`, Wronskian identities, and Herglotz
integral representations live in the companion module
`PaperLib.Analysis.OrthogonalPolynomials.CircleSecondKind`.

## Main declarations

* Orthonormal OPUC (`Polynomial`): `Polynomial.opucOrthonormalPhi`,
  `Polynomial.opucOrthonormalPhiStar`, `Polynomial.opucOrthonormalPhiStar_eq_circleStar`,
  `Polynomial.circlePolyInner_opucOrthonormalPhi`, `Polynomial.opucOrthonormalPhi_succ_eq`,
  `Polynomial.opucOrthonormalPhiStar_succ_eq`.
* Christoffel–Darboux kernel (`Polynomial`): `Polynomial.opucReproKernel`,
  `Polynomial.opucReproKernelPoly`, `Polynomial.circlePolyInner_opucReproKernelPoly`,
  `Polynomial.christoffel_darboux_opuc`, `Polynomial.opucReproKernel_self_pos`.
* Perturbed Szegő polynomials (`Polynomial`): `Polynomial.opucPerturbedPhi`,
  `Polynomial.opucPerturbedPhiStar`, `Polynomial.opucPerturbedPhiStar_eq_circleStar`,
  `Polynomial.opucPerturbedPhiStar_mul_sub_opucPerturbedPhi_mul`,
  `Polynomial.norm_sq_opucPerturbedPhi_lt_opucPerturbedPhiStar`,
  `Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one`.
* Poisson-kernel witnesses (`MeasureTheory`, `Polynomial`):
  `MeasureTheory.poissonKernelCircleMeasure`,
  `MeasureTheory.isProbabilityMeasure_poissonKernelCircleMeasure`,
  `MeasureTheory.infinite_support_poissonKernelCircleMeasure`,
  `Polynomial.opucOrthonormalPhi_poissonKernelCircleMeasure`,
  `Polynomial.opucOrthonormalPhiStar_poissonKernelCircleMeasure`.

## References

* Roman Bessonov, *On rate of convergence for universality limits*, arXiv:2306.13722 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Complex Finset MeasureTheory Metric Polynomial
open scoped ComplexOrder ComplexConjugate

namespace Polynomial

/-! ### Section 1: Orthonormal OPUC and Orthonormal Szegő Recurrence -/

/-- The `n`-th orthonormal orthogonal polynomial on the unit circle,
`φ_n(μ) = (opucNormSq μ n)^(-1/2) • opucPhi μ n`. -/
def opucOrthonormalPhi (μ : Measure Circle) (n : ℕ) : ℂ[X] :=
  ((Real.sqrt (opucNormSq μ n))⁻¹ : ℂ) • opucPhi μ n

/-- The `n`-th reversed orthonormal orthogonal polynomial on the unit circle,
`φ_n^*(μ) = (opucNormSq μ n)^(-1/2) • opucPhiStar μ n`. -/
def opucOrthonormalPhiStar (μ : Measure Circle) (n : ℕ) : ℂ[X] :=
  ((Real.sqrt (opucNormSq μ n))⁻¹ : ℂ) • opucPhiStar μ n

/-- Definitional unfolding of `Polynomial.opucOrthonormalPhi`. -/
theorem opucOrthonormalPhi_def (μ : Measure Circle) (n : ℕ) :
    opucOrthonormalPhi μ n = ((Real.sqrt (opucNormSq μ n))⁻¹ : ℂ) • opucPhi μ n := rfl

/-- Definitional unfolding of `Polynomial.opucOrthonormalPhiStar`. -/
theorem opucOrthonormalPhiStar_def (μ : Measure Circle) (n : ℕ) :
    opucOrthonormalPhiStar μ n = ((Real.sqrt (opucNormSq μ n))⁻¹ : ℂ) • opucPhiStar μ n := rfl

/-- `opucOrthonormalPhiStar μ n` equals the `n`-th reversal `circleStar n (opucOrthonormalPhi μ n)`.
-/
theorem opucOrthonormalPhiStar_eq_circleStar (μ : Measure Circle) (n : ℕ) :
    opucOrthonormalPhiStar μ n = circleStar n (opucOrthonormalPhi μ n) := by
  rw [opucOrthonormalPhiStar_def, opucOrthonormalPhi_def, circleStar_smul, ← opucPhiStar_def]
  have hconj : starRingEnd ℂ ((Real.sqrt (opucNormSq μ n))⁻¹ : ℂ) =
      ((Real.sqrt (opucNormSq μ n))⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  rw [hconj]

@[simp, grind =]
theorem opucOrthonormalPhi_zero (μ : Measure Circle) :
    opucOrthonormalPhi μ 0 = C ((Real.sqrt (μ.real Set.univ))⁻¹ : ℂ) := by
  rw [opucOrthonormalPhi_def, opucNormSq_zero, opucPhi_zero, smul_eq_C_mul, mul_one]

@[simp, grind =]
theorem opucOrthonormalPhiStar_zero (μ : Measure Circle) :
    opucOrthonormalPhiStar μ 0 = C ((Real.sqrt (μ.real Set.univ))⁻¹ : ℂ) := by
  rw [opucOrthonormalPhiStar_def, opucNormSq_zero, opucPhiStar_zero, smul_eq_C_mul, mul_one]

/-- When `μ` is a probability measure, `opucOrthonormalPhi μ 0 = 1`. -/
theorem opucOrthonormalPhi_zero_of_isProbabilityMeasure (μ : Measure Circle)
    [IsProbabilityMeasure μ] :
    opucOrthonormalPhi μ 0 = 1 := by
  simp [Measure.real, measure_univ]

/-- When `μ` is a probability measure, `opucOrthonormalPhiStar μ 0 = 1`. -/
theorem opucOrthonormalPhiStar_zero_of_isProbabilityMeasure (μ : Measure Circle)
    [IsProbabilityMeasure μ] :
    opucOrthonormalPhiStar μ 0 = 1 := by
  simp [Measure.real, measure_univ]

/-- The degree of `opucOrthonormalPhi μ n` is unconditionally at most `n`. -/
theorem degree_opucOrthonormalPhi_le (μ : Measure Circle) (n : ℕ) :
    (opucOrthonormalPhi μ n).degree ≤ (n : WithBot ℕ) := by
  rw [opucOrthonormalPhi_def, smul_eq_C_mul]
  exact (degree_mul_le _ _).trans (by
    simpa [degree_opucPhi] using add_le_add degree_C_le le_rfl)

/-- The degree of `opucOrthonormalPhiStar μ n` is unconditionally at most `n`. -/
theorem degree_opucOrthonormalPhiStar_le (μ : Measure Circle) (n : ℕ) :
    (opucOrthonormalPhiStar μ n).degree ≤ (n : WithBot ℕ) := by
  rw [opucOrthonormalPhiStar_eq_circleStar]
  exact degree_circleStar_le n _

/-- Under finite measure with infinite support, `(√(opucNormSq μ n))⁻¹ ≠ 0`. -/
private lemma inv_sqrt_opucNormSq_ne_zero {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    ((Real.sqrt (opucNormSq μ n))⁻¹ : ℂ) ≠ 0 := by
  have hpos : 0 < Real.sqrt (opucNormSq μ n) := Real.sqrt_pos.mpr (opucNormSq_pos hsupp n)
  rw [← Complex.ofReal_inv]
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero hpos.ne')

/-- Under finite measure with infinite support, `opucOrthonormalPhi μ n` has exact degree `n`. -/
theorem degree_opucOrthonormalPhi {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    (opucOrthonormalPhi μ n).degree = (n : WithBot ℕ) := by
  rw [opucOrthonormalPhi_def, smul_eq_C_mul,
    degree_C_mul (inv_sqrt_opucNormSq_ne_zero hsupp n), degree_opucPhi]

/-- Under finite measure with infinite support, `opucOrthonormalPhi μ n` is nonzero. -/
theorem opucOrthonormalPhi_ne_zero {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    opucOrthonormalPhi μ n ≠ 0 :=
  smul_ne_zero (inv_sqrt_opucNormSq_ne_zero hsupp n) (opucPhi_ne_zero μ n)

/-- The value of `opucOrthonormalPhiStar μ n` at `0` is `(opucNormSq μ n)^(-1/2)`. -/
@[simp, grind =]
theorem eval_zero_opucOrthonormalPhiStar (μ : Measure Circle) (n : ℕ) :
    (opucOrthonormalPhiStar μ n).eval 0 = ((Real.sqrt (opucNormSq μ n))⁻¹ : ℂ) := by
  rw [opucOrthonormalPhiStar_def, smul_eq_C_mul, eval_mul, eval_C, eval_zero_opucPhiStar, mul_one]

/-- Under finite measure with infinite support, `opucOrthonormalPhiStar μ n` is nonzero. -/
theorem opucOrthonormalPhiStar_ne_zero {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    opucOrthonormalPhiStar μ n ≠ 0 := fun hzero ↦ by
  have h1 := eval_zero_opucOrthonormalPhiStar μ n
  rw [hzero, eval_zero] at h1
  exact inv_sqrt_opucNormSq_ne_zero hsupp n h1.symm

/-- Orthogonality of `opucOrthonormalPhi μ n` to polynomials of degree strictly less than `n`. -/
theorem opucOrthonormalPhi_orthog_of_degree_lt {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) {q : ℂ[X]} (hq : q.degree < (n : WithBot ℕ)) :
    circlePolyInner μ (opucOrthonormalPhi μ n) q = 0 := by
  rw [opucOrthonormalPhi_def, circlePolyInner_smul_left, opucPhi_orthog_of_degree_lt hsupp n hq,
    mul_zero]

/-- Orthonormality of `opucOrthonormalPhi μ` in `L²(Circle, μ)`. -/
theorem circlePolyInner_opucOrthonormalPhi {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (j k : ℕ) :
    circlePolyInner μ (opucOrthonormalPhi μ j) (opucOrthonormalPhi μ k) =
      if j = k then 1 else 0 := by
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · rw [ite_eq_right hjk.ne]
    rw [← circlePolyInner_conj_symm,
      opucOrthonormalPhi_orthog_of_degree_lt hsupp k
        ((degree_opucOrthonormalPhi_le μ j).trans_lt (WithBot.coe_lt_coe.mpr hjk)),
      map_zero]
  · rw [ite_eq_left rfl, opucOrthonormalPhi_def, circlePolyInner_smul_left,
      circlePolyInner_smul_right]
    have hconj : starRingEnd ℂ ((Real.sqrt (opucNormSq μ j))⁻¹ : ℂ) =
        ((Real.sqrt (opucNormSq μ j))⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv, Complex.conj_ofReal]
    have hpos : 0 < opucNormSq μ j := opucNormSq_pos hsupp j
    rw [hconj, ← coe_opucNormSq μ j, ← Complex.ofReal_inv]
    norm_cast
    rw [← mul_assoc, ← mul_inv_rev, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [ite_eq_right hkj.ne']
    exact opucOrthonormalPhi_orthog_of_degree_lt hsupp j
      ((degree_opucOrthonormalPhi_le μ k).trans_lt (WithBot.coe_lt_coe.mpr hkj))

/-- Unit norm of the reversed orthonormal polynomial `opucOrthonormalPhiStar μ n`. -/
theorem circlePolyInner_opucOrthonormalPhiStar_self {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    circlePolyInner μ (opucOrthonormalPhiStar μ n) (opucOrthonormalPhiStar μ n) = 1 := by
  rw [opucOrthonormalPhiStar_eq_circleStar,
    circlePolyInner_circleStar_circleStar μ (degree_opucOrthonormalPhi_le μ n)
      (degree_opucOrthonormalPhi_le μ n),
    circlePolyInner_opucOrthonormalPhi hsupp n n, ite_eq_left rfl]

/-- Step relation for `(√(opucNormSq μ (n + 1)))⁻¹`. -/
theorem inv_sqrt_opucNormSq_succ {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    let a := -starRingEnd ℂ (verblunskyAlpha μ (n + 1))
    ((Real.sqrt (opucNormSq μ (n + 1)))⁻¹ : ℂ) =
      ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) * ((Real.sqrt (opucNormSq μ n))⁻¹ : ℂ) := by
  intro a
  have ha_norm : ‖a‖ = ‖verblunskyAlpha μ (n + 1)‖ := by simp [a]
  have hρ_pos : 0 < 1 - ‖a‖ ^ 2 := by
    rw [ha_norm, ← opucRho_def]
    exact opucRho_succ_pos hsupp n
  rw [opucNormSq_succ hsupp n, ← ha_norm, Real.sqrt_mul hρ_pos.le, ← Complex.ofReal_inv,
    mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_inv]

/-- Orthonormal forward Szegő recurrence for `opucOrthonormalPhi`:
with `a = -conj(verblunskyAlpha μ (n + 1))` (`‖a‖ < 1`),
`φ_{n+1} = (1 - ‖a‖^2)^(-1/2) • (X * φ_n - conj a * φ_n^*)`. -/
theorem opucOrthonormalPhi_succ_eq {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    let a := -starRingEnd ℂ (verblunskyAlpha μ (n + 1))
    opucOrthonormalPhi μ (n + 1) =
      ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) •
        (X * opucOrthonormalPhi μ n - C (starRingEnd ℂ a) * opucOrthonormalPhiStar μ n) := by
  intro a
  have ha : verblunskyAlpha μ (n + 1) = -starRingEnd ℂ a := by simp [a]
  rw [opucOrthonormalPhi_def, opucPhi_succ_eq hsupp n, ha, map_neg, neg_mul,
    ← sub_eq_add_neg, inv_sqrt_opucNormSq_succ hsupp n, mul_smul, smul_sub,
    opucOrthonormalPhi_def, opucOrthonormalPhiStar_def, smul_eq_C_mul, smul_eq_C_mul,
    smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul]
  dsimp [a]
  ring

/-- Orthonormal forward Szegő recurrence for `opucOrthonormalPhiStar`:
with `a = -conj(verblunskyAlpha μ (n + 1))`,
`φ_{n+1}^* = (1 - ‖a‖^2)^(-1/2) • (φ_n^* - a * X * φ_n)`. -/
theorem opucOrthonormalPhiStar_succ_eq {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) :
    let a := -starRingEnd ℂ (verblunskyAlpha μ (n + 1))
    opucOrthonormalPhiStar μ (n + 1) =
      ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) •
        (opucOrthonormalPhiStar μ n - C a * X * opucOrthonormalPhi μ n) := by
  intro a
  have ha : starRingEnd ℂ (verblunskyAlpha μ (n + 1)) = -a := by simp [a]
  rw [opucOrthonormalPhiStar_def, opucPhiStar_succ_eq hsupp n, ha, C_neg, neg_mul, neg_mul,
    ← sub_eq_add_neg, inv_sqrt_opucNormSq_succ hsupp n, mul_smul, smul_sub,
    ← opucOrthonormalPhiStar_def, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul,
    opucOrthonormalPhi_def, smul_eq_C_mul]
  congr 2; ring

/-- `opucOrthonormalPhi μ n` does not vanish on `{z : ℂ | 1 ≤ ‖z‖}`. -/
theorem opucOrthonormalPhi_eval_ne_zero_of_one_le_norm {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    (opucOrthonormalPhi μ n).eval z ≠ 0 := by
  rw [opucOrthonormalPhi_def, smul_eq_C_mul, eval_mul, eval_C]
  exact mul_ne_zero (inv_sqrt_opucNormSq_ne_zero hsupp n)
    (opucPhi_eval_ne_zero_of_one_le_norm hsupp n hz)

/-- `opucOrthonormalPhiStar μ n` does not vanish on the closed unit disk `{z : ℂ | ‖z‖ ≤ 1}`. -/
theorem opucOrthonormalPhiStar_eval_ne_zero_of_norm_le_one {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (opucOrthonormalPhiStar μ n).eval z ≠ 0 := by
  rw [opucOrthonormalPhiStar_def, smul_eq_C_mul, eval_mul, eval_C]
  exact mul_ne_zero (inv_sqrt_opucNormSq_ne_zero hsupp n)
    (opucPhiStar_eval_ne_zero_of_norm_le_one hsupp n hz)

/-! ### Section 2: Christoffel–Darboux Reproducing Kernel and Identity -/

/-- The `n`-th OPUC Christoffel–Darboux reproducing kernel
`K_n(z₁, z₂) = ∑ k < n, conj(φ_k(z₂)) * φ_k(z₁)`. -/
def opucReproKernel (μ : Measure Circle) (n : ℕ) (z₁ z₂ : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n,
    starRingEnd ℂ ((opucOrthonormalPhi μ k).eval z₂) * (opucOrthonormalPhi μ k).eval z₁

/-- The reproducing kernel polynomial `K_n(·, z₂) = ∑ k < n, conj(φ_k(z₂)) • φ_k`. -/
def opucReproKernelPoly (μ : Measure Circle) (n : ℕ) (z₂ : ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range n, C (starRingEnd ℂ ((opucOrthonormalPhi μ k).eval z₂)) *
    opucOrthonormalPhi μ k

/-- Definitional unfolding of `Polynomial.opucReproKernel`. -/
theorem opucReproKernel_def (μ : Measure Circle) (n : ℕ) (z₁ z₂ : ℂ) :
    opucReproKernel μ n z₁ z₂ =
      ∑ k ∈ Finset.range n,
        starRingEnd ℂ ((opucOrthonormalPhi μ k).eval z₂) * (opucOrthonormalPhi μ k).eval z₁ := rfl

/-- Definitional unfolding of `Polynomial.opucReproKernelPoly`. -/
theorem opucReproKernelPoly_def (μ : Measure Circle) (n : ℕ) (z₂ : ℂ) :
    opucReproKernelPoly μ n z₂ =
      ∑ k ∈ Finset.range n,
        C (starRingEnd ℂ ((opucOrthonormalPhi μ k).eval z₂)) * opucOrthonormalPhi μ k := rfl

@[simp, grind =]
theorem opucReproKernel_zero (μ : Measure Circle) (z₁ z₂ : ℂ) :
    opucReproKernel μ 0 z₁ z₂ = 0 := by simp [opucReproKernel_def]

@[simp, grind =]
theorem opucReproKernelPoly_zero (μ : Measure Circle) (z₂ : ℂ) :
    opucReproKernelPoly μ 0 z₂ = 0 := by simp [opucReproKernelPoly_def]

/-- Step recurrence for `opucReproKernel`. -/
theorem opucReproKernel_succ (μ : Measure Circle) (n : ℕ) (z₁ z₂ : ℂ) :
    opucReproKernel μ (n + 1) z₁ z₂ =
      opucReproKernel μ n z₁ z₂ +
        starRingEnd ℂ ((opucOrthonormalPhi μ n).eval z₂) * (opucOrthonormalPhi μ n).eval z₁ := by
  simp [opucReproKernel_def, Finset.sum_range_succ]

/-- Evaluating `opucReproKernelPoly μ n z₂` at `z₁` gives `opucReproKernel μ n z₁ z₂`. -/
@[simp, grind =]
theorem eval_opucReproKernelPoly (μ : Measure Circle) (n : ℕ) (z₁ z₂ : ℂ) :
    (opucReproKernelPoly μ n z₂).eval z₁ = opucReproKernel μ n z₁ z₂ := by
  simp [opucReproKernelPoly_def, opucReproKernel_def, eval_finsetSum]

/-- The degree of `opucReproKernelPoly μ n z₂` is strictly less than `n`. -/
theorem degree_opucReproKernelPoly_lt (μ : Measure Circle) (n : ℕ) (z₂ : ℂ) :
    (opucReproKernelPoly μ n z₂).degree < (n : WithBot ℕ) := by
  rw [opucReproKernelPoly_def]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk ↦ ?_)
  have hk_lt : k < n := Finset.mem_range.mp hk
  calc
    (C (starRingEnd ℂ ((opucOrthonormalPhi μ k).eval z₂)) * opucOrthonormalPhi μ k).degree
        ≤ (C (starRingEnd ℂ ((opucOrthonormalPhi μ k).eval z₂))).degree +
            (opucOrthonormalPhi μ k).degree := degree_mul_le _ _
    _ ≤ 0 + (k : WithBot ℕ) := add_le_add degree_C_le (degree_opucOrthonormalPhi_le μ k)
    _ = (k : WithBot ℕ) := zero_add _
    _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr hk_lt

/-- Hermitian symmetry of `opucReproKernel`: `K_n(z₂, z₁) = conj(K_n(z₁, z₂))`. -/
theorem opucReproKernel_conj_symm (μ : Measure Circle) (n : ℕ) (z₁ z₂ : ℂ) :
    opucReproKernel μ n z₂ z₁ = starRingEnd ℂ (opucReproKernel μ n z₁ z₂) := by
  simp only [opucReproKernel_def, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- On the diagonal, `opucReproKernel μ n z z` has nonnegative real part equal to the sum of
squared moduli `∑ k < n, ‖φ_k(z)‖^2`. -/
theorem opucReproKernel_self_re_eq_sum (μ : Measure Circle) (n : ℕ) (z : ℂ) :
    (opucReproKernel μ n z z).re =
      ∑ k ∈ Finset.range n, ‖(opucOrthonormalPhi μ k).eval z‖ ^ 2 := by
  simp only [opucReproKernel_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- On the diagonal, `opucReproKernel μ n z z` has imaginary part `0`. -/
theorem opucReproKernel_self_im (μ : Measure Circle) (n : ℕ) (z : ℂ) :
    (opucReproKernel μ n z z).im = 0 := by
  simp only [opucReproKernel_def, Complex.im_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]

/-- Unconditionally, `0 ≤ (opucReproKernel μ n z z).re`. -/
theorem opucReproKernel_self_re_nonneg (μ : Measure Circle) (n : ℕ) (z : ℂ) :
    0 ≤ (opucReproKernel μ n z z).re := by
  rw [opucReproKernel_self_re_eq_sum]
  exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- For `1 ≤ n` and a finite measure with infinite support, `(opucReproKernel μ n z z).re > 0`. -/
theorem opucReproKernel_self_pos {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    0 < (opucReproKernel μ n z z).re := by
  rw [opucReproKernel_self_re_eq_sum]
  have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
  have h0_pos : 0 < ‖(opucOrthonormalPhi μ 0).eval z‖ ^ 2 := by
    rw [opucOrthonormalPhi_zero, eval_C, sq_pos_iff, norm_ne_zero_iff]
    simpa [opucNormSq_zero] using inv_sqrt_opucNormSq_ne_zero hsupp 0
  have hle : ‖(opucOrthonormalPhi μ 0).eval z‖ ^ 2 ≤
      ∑ k ∈ Finset.range n, ‖(opucOrthonormalPhi μ k).eval z‖ ^ 2 :=
    Finset.single_le_sum (f := fun k ↦ ‖(opucOrthonormalPhi μ k).eval z‖ ^ 2)
      (fun k _ ↦ sq_nonneg _) h0
  exact lt_of_lt_of_le h0_pos hle

/-- Orthonormal Fourier expansion of any polynomial `p` of degree `< n` in `{φ_0, ..., φ_{n-1}}`. -/
theorem eq_sum_circlePolyInner_opucOrthonormalPhi {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) {p : ℂ[X]} (hp : p.degree < (n : WithBot ℕ)) :
    p = ∑ k ∈ Finset.range n,
      C (circlePolyInner μ p (opucOrthonormalPhi μ k)) * opucOrthonormalPhi μ k := by
  induction n generalizing p with
  | zero =>
    have hp0 : p = 0 := by
      rw [← degree_eq_bot]
      exact WithBot.lt_coe_bot.mp (by simpa using hp)
    simp [hp0]
  | succ n ih =>
    have hdeg_n : (opucOrthonormalPhi μ n).degree = (n : WithBot ℕ) :=
      degree_opucOrthonormalPhi hsupp n
    have hnd_n : (opucOrthonormalPhi μ n).natDegree = n := natDegree_eq_of_degree_eq_some hdeg_n
    have hlc_ne : (opucOrthonormalPhi μ n).coeff n ≠ 0 := by
      have hlc := leadingCoeff_ne_zero.mpr (opucOrthonormalPhi_ne_zero hsupp n)
      rwa [leadingCoeff, hnd_n] at hlc
    let c : ℂ := p.coeff n / (opucOrthonormalPhi μ n).coeff n
    let r : ℂ[X] := p - C c * opucOrthonormalPhi μ n
    have hr_deg : r.degree < (n : WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero]
      intro m hm
      rcases eq_or_lt_of_le hm with rfl | hgt
      · simp [r, c, hlc_ne]
      · have hpm : p.coeff m = 0 := coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hp (WithBot.coe_le_coe.mpr hgt))
        have hφm : (opucOrthonormalPhi μ n).coeff m = 0 := coeff_eq_zero_of_degree_lt
          (lt_of_eq_of_lt hdeg_n (WithBot.coe_lt_coe.mpr hgt))
        simp [r, hpm, coeff_C_mul, hφm]
    have ihr := ih hr_deg
    have hp_eq : p = r + C c * opucOrthonormalPhi μ n := (sub_add_cancel p _).symm
    have hc_inner : circlePolyInner μ p (opucOrthonormalPhi μ n) = c := by
      rw [hp_eq, circlePolyInner_add_left, circlePolyInner_C_mul_left,
        circlePolyInner_opucOrthonormalPhi hsupp n n, ite_eq_left rfl, mul_one]
      have horth : circlePolyInner μ r (opucOrthonormalPhi μ n) = 0 := by
        rw [← circlePolyInner_conj_symm, opucOrthonormalPhi_orthog_of_degree_lt hsupp n hr_deg,
          map_zero]
      rw [horth, zero_add]
    have hinner_lt : ∀ k ∈ Finset.range n,
        circlePolyInner μ r (opucOrthonormalPhi μ k) =
          circlePolyInner μ p (opucOrthonormalPhi μ k) := fun k hk ↦ by
      have hk_lt : k < n := Finset.mem_range.mp hk
      rw [show r = p - C c * opucOrthonormalPhi μ n from rfl, circlePolyInner_sub_left,
        circlePolyInner_C_mul_left, circlePolyInner_opucOrthonormalPhi hsupp n k,
        ite_eq_right hk_lt.ne', mul_zero, sub_zero]
    rw [Finset.sum_range_succ, hc_inner]
    have hsum : ∑ k ∈ Finset.range n,
        C (circlePolyInner μ r (opucOrthonormalPhi μ k)) * opucOrthonormalPhi μ k =
      ∑ k ∈ Finset.range n,
        C (circlePolyInner μ p (opucOrthonormalPhi μ k)) * opucOrthonormalPhi μ k :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hinner_lt k hk]
    rw [← hsum, ← ihr]
    exact hp_eq

/-- Reproducing property of `opucReproKernelPoly`: for any `p` with `p.degree < n`,
`⟨p, K_n(·, z₂)⟩_μ = p(z₂)`. -/
theorem circlePolyInner_opucReproKernelPoly {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) (z₂ : ℂ) {p : ℂ[X]} (hp : p.degree < (n : WithBot ℕ)) :
    circlePolyInner μ p (opucReproKernelPoly μ n z₂) = p.eval z₂ := by
  rw [opucReproKernelPoly_def, circlePolyInner_sum_right]
  simp_rw [circlePolyInner_C_mul_right, RingHomCompTriple.comp_apply, RingHom.id_apply]
  conv_rhs => rw [eq_sum_circlePolyInner_opucOrthonormalPhi hsupp n hp]
  simp only [eval_finsetSum, eval_mul, eval_C]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma szego_step_quadratic_identity {c : ℂ} (hc : ‖c‖ < 1)
    (u₁ u₂ v₁ v₂ z₁ z₂ : ℂ) :
    let s : ℂ := ((Real.sqrt (1 - ‖c‖ ^ 2))⁻¹ : ℂ)
    starRingEnd ℂ (s * (v₂ - c * z₂ * u₂)) * (s * (v₁ - c * z₁ * u₁)) -
        starRingEnd ℂ (s * (z₂ * u₂ - starRingEnd ℂ c * v₂)) *
          (s * (z₁ * u₁ - starRingEnd ℂ c * v₁)) =
      starRingEnd ℂ v₂ * v₁ - starRingEnd ℂ z₂ * z₁ * (starRingEnd ℂ u₂ * u₁) := by
  intro s
  have h1_pos : 0 < 1 - ‖c‖ ^ 2 := by
    have : ‖c‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hc (norm_nonneg _) (by norm_num)
    linarith
  have hs_conj : starRingEnd ℂ s = s := by
    dsimp [s]; rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  have hs_sq : s * s = (((1 - ‖c‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    dsimp [s]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h1_pos.le]
  have hcc : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnum :
      starRingEnd ℂ (v₂ - c * z₂ * u₂) * (v₁ - c * z₁ * u₁) -
        starRingEnd ℂ (z₂ * u₂ - starRingEnd ℂ c * v₂) * (z₁ * u₁ - starRingEnd ℂ c * v₁) =
      ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) *
        (starRingEnd ℂ v₂ * v₁ - starRingEnd ℂ z₂ * z₁ * (starRingEnd ℂ u₂ * u₁)) := by
    simp only [map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hsub : ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) = 1 - c * starRingEnd ℂ c := by
      rw [hcc]; push_cast; rfl
    rw [hsub]
    ring
  calc
    starRingEnd ℂ (s * (v₂ - c * z₂ * u₂)) * (s * (v₁ - c * z₁ * u₁)) -
        starRingEnd ℂ (s * (z₂ * u₂ - starRingEnd ℂ c * v₂)) *
          (s * (z₁ * u₁ - starRingEnd ℂ c * v₁))
        = (s * s) * (starRingEnd ℂ (v₂ - c * z₂ * u₂) * (v₁ - c * z₁ * u₁) -
            starRingEnd ℂ (z₂ * u₂ - starRingEnd ℂ c * v₂) * (z₁ * u₁ - starRingEnd ℂ c * v₁)) := by
          rw [map_mul, map_mul, hs_conj]; ring
    _ = (((1 - ‖c‖ ^ 2)⁻¹ : ℝ) : ℂ) * (((1 - ‖c‖ ^ 2 : ℝ) : ℂ) *
          (starRingEnd ℂ v₂ * v₁ - starRingEnd ℂ z₂ * z₁ * (starRingEnd ℂ u₂ * u₁))) := by
          rw [hs_sq, hnum]
    _ = starRingEnd ℂ v₂ * v₁ - starRingEnd ℂ z₂ * z₁ * (starRingEnd ℂ u₂ * u₁) := by
          rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h1_pos.ne', Complex.ofReal_one,
            one_mul]

/-- **Christoffel–Darboux identity** for orthonormal OPUC: for all `n : ℕ` and `z₁, z₂ : ℂ`,
`(1 - conj z₂ * z₁) * K_n(z₁, z₂) = conj(φ_n^*(z₂)) φ_n^*(z₁) - conj(φ_n(z₂)) φ_n(z₁)`. -/
theorem christoffel_darboux_opuc {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) (z₁ z₂ : ℂ) :
    (1 - starRingEnd ℂ z₂ * z₁) * opucReproKernel μ n z₁ z₂ =
      starRingEnd ℂ ((opucOrthonormalPhiStar μ n).eval z₂) *
          (opucOrthonormalPhiStar μ n).eval z₁ -
        starRingEnd ℂ ((opucOrthonormalPhi μ n).eval z₂) *
          (opucOrthonormalPhi μ n).eval z₁ := by
  induction n with
  | zero => simp [sub_self]
  | succ n ih =>
    let a := -starRingEnd ℂ (verblunskyAlpha μ (n + 1))
    have ha : ‖a‖ < 1 := by
      simpa [a] using norm_verblunskyAlpha_lt_one hsupp n
    have hphi := opucOrthonormalPhi_succ_eq hsupp n
    have hstar := opucOrthonormalPhiStar_succ_eq hsupp n
    have hstep := szego_step_quadratic_identity ha
      ((opucOrthonormalPhi μ n).eval z₁) ((opucOrthonormalPhi μ n).eval z₂)
      ((opucOrthonormalPhiStar μ n).eval z₁) ((opucOrthonormalPhiStar μ n).eval z₂) z₁ z₂
    have hev_phi : ∀ z, (opucOrthonormalPhi μ (n + 1)).eval z =
        ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) *
          (z * (opucOrthonormalPhi μ n).eval z -
            starRingEnd ℂ a * (opucOrthonormalPhiStar μ n).eval z) := fun z ↦ by
      rw [hphi, smul_eq_C_mul, eval_mul, eval_C, eval_sub, eval_mul, eval_X, eval_mul, eval_C]
    have hev_star : ∀ z, (opucOrthonormalPhiStar μ (n + 1)).eval z =
        ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) *
          ((opucOrthonormalPhiStar μ n).eval z -
            a * z * (opucOrthonormalPhi μ n).eval z) := fun z ↦ by
      rw [hstar, smul_eq_C_mul, eval_mul, eval_C, eval_sub, eval_mul, eval_mul, eval_C, eval_X]
    rw [opucReproKernel_succ, mul_add, ih, hev_phi z₁, hev_phi z₂, hev_star z₁, hev_star z₂,
      hstep]
    ring

/-- Diagonal Christoffel–Darboux identity:
`(1 - ‖z‖^2) * Re(K_n(z, z)) = ‖φ_n^*(z)‖^2 - ‖φ_n(z)‖^2`. -/
theorem opucReproKernel_self_eq_norm_sq {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (n : ℕ) (z : ℂ) :
    (1 - ‖z‖ ^ 2) * (opucReproKernel μ n z z).re =
      ‖(opucOrthonormalPhiStar μ n).eval z‖ ^ 2 - ‖(opucOrthonormalPhi μ n).eval z‖ ^ 2 := by
  have hcd := congrArg Complex.re (christoffel_darboux_opuc hsupp n z z)
  have h1 : (1 - starRingEnd ℂ z * z : ℂ) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.conj_mul']
  have h2 : starRingEnd ℂ ((opucOrthonormalPhiStar μ n).eval z) *
      (opucOrthonormalPhiStar μ n).eval z =
      ((‖(opucOrthonormalPhiStar μ n).eval z‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.conj_mul']
  have h3 : starRingEnd ℂ ((opucOrthonormalPhi μ n).eval z) *
      (opucOrthonormalPhi μ n).eval z =
      ((‖(opucOrthonormalPhi μ n).eval z‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.conj_mul']
  rw [h1, h2, h3, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
    at hcd
  exact hcd

/-! ### Section 3: Perturbed Szegő Polynomials and Nonvanishing on the Closed Unit Disk -/

/-- The `n`-th perturbed orthonormal OPUC with parameter `a : ℂ`: at `n = 0`,
`opucOrthonormalPhi μ 0`; at `n = m + 1`,
`(1 - ‖a‖^2)^(-1/2) • (X * φ_m(μ) - conj a * φ_m^*(μ))`. -/
def opucPerturbedPhi (μ : Measure Circle) (n : ℕ) (a : ℂ) : ℂ[X] :=
  match n with
  | 0 => opucOrthonormalPhi μ 0
  | m + 1 => ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) •
      (X * opucOrthonormalPhi μ m - C (starRingEnd ℂ a) * opucOrthonormalPhiStar μ m)

/-- The `n`-th perturbed reversed orthonormal OPUC with parameter `a : ℂ`: at `n = 0`,
`opucOrthonormalPhiStar μ 0`; at `n = m + 1`, `(1 - ‖a‖^2)^(-1/2) • (φ_m^*(μ) - a * X * φ_m(μ))`. -/
def opucPerturbedPhiStar (μ : Measure Circle) (n : ℕ) (a : ℂ) : ℂ[X] :=
  match n with
  | 0 => opucOrthonormalPhiStar μ 0
  | m + 1 => ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) •
      (opucOrthonormalPhiStar μ m - C a * X * opucOrthonormalPhi μ m)

/-- Definitional unfolding of `Polynomial.opucPerturbedPhi`. -/
theorem opucPerturbedPhi_def (μ : Measure Circle) (n : ℕ) (a : ℂ) :
    opucPerturbedPhi μ n a =
      match n with
      | 0 => opucOrthonormalPhi μ 0
      | m + 1 => ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) •
          (X * opucOrthonormalPhi μ m - C (starRingEnd ℂ a) * opucOrthonormalPhiStar μ m) := rfl

/-- Definitional unfolding of `Polynomial.opucPerturbedPhiStar`. -/
theorem opucPerturbedPhiStar_def (μ : Measure Circle) (n : ℕ) (a : ℂ) :
    opucPerturbedPhiStar μ n a =
      match n with
      | 0 => opucOrthonormalPhiStar μ 0
      | m + 1 => ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) •
          (opucOrthonormalPhiStar μ m - C a * X * opucOrthonormalPhi μ m) := rfl

@[simp, grind =]
theorem opucPerturbedPhi_zero (μ : Measure Circle) (a : ℂ) :
    opucPerturbedPhi μ 0 a = opucOrthonormalPhi μ 0 := rfl

@[simp, grind =]
theorem opucPerturbedPhiStar_zero (μ : Measure Circle) (a : ℂ) :
    opucPerturbedPhiStar μ 0 a = opucOrthonormalPhiStar μ 0 := rfl

@[simp, grind =]
theorem opucPerturbedPhi_succ (μ : Measure Circle) (m : ℕ) (a : ℂ) :
    opucPerturbedPhi μ (m + 1) a = ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) •
      (X * opucOrthonormalPhi μ m - C (starRingEnd ℂ a) * opucOrthonormalPhiStar μ m) := rfl

@[simp, grind =]
theorem opucPerturbedPhiStar_succ (μ : Measure Circle) (m : ℕ) (a : ℂ) :
    opucPerturbedPhiStar μ (m + 1) a = ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) •
      (opucOrthonormalPhiStar μ m - C a * X * opucOrthonormalPhi μ m) := rfl

/-- `opucPerturbedPhiStar μ n a` equals `circleStar n (opucPerturbedPhi μ n a)` unconditionally. -/
theorem opucPerturbedPhiStar_eq_circleStar (μ : Measure Circle) (n : ℕ) (a : ℂ) :
    opucPerturbedPhiStar μ n a = circleStar n (opucPerturbedPhi μ n a) := by
  cases n with
  | zero => exact opucOrthonormalPhiStar_eq_circleStar μ 0
  | succ m =>
    rw [opucPerturbedPhiStar_succ, opucPerturbedPhi_succ, circleStar_smul, circleStar_sub,
      circleStar_succ_X_mul, ← opucOrthonormalPhiStar_eq_circleStar, circleStar_C_mul]
    simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [opucOrthonormalPhiStar_eq_circleStar,
      circleStar_succ_of_degree_le (degree_circleStar_le m _),
      circleStar_circleStar (degree_opucOrthonormalPhi_le μ m), mul_assoc]
    have hconj : starRingEnd ℂ ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) =
        ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv, Complex.conj_ofReal]
    rw [hconj]

/-- The degree of `opucPerturbedPhi μ n a` is at most `n`. -/
theorem degree_opucPerturbedPhi_le (μ : Measure Circle) (n : ℕ) (a : ℂ) :
    (opucPerturbedPhi μ n a).degree ≤ (n : WithBot ℕ) := by
  cases n with
  | zero => exact degree_opucOrthonormalPhi_le μ 0
  | succ m =>
    rw [opucPerturbedPhi_succ, smul_eq_C_mul]
    refine (degree_mul_le _ _).trans ?_
    have h1 : (X * opucOrthonormalPhi μ m).degree ≤ ((m + 1 : ℕ) : WithBot ℕ) :=
      (degree_mul_le _ _).trans (by
        have hsum : (X : ℂ[X]).degree + (opucOrthonormalPhi μ m).degree ≤
            (1 : WithBot ℕ) + (m : WithBot ℕ) :=
          add_le_add degree_X_le (degree_opucOrthonormalPhi_le μ m)
        simpa [add_comm] using hsum)
    have h2 : (C (starRingEnd ℂ a) * opucOrthonormalPhiStar μ m).degree ≤
        ((m + 1 : ℕ) : WithBot ℕ) :=
      (degree_mul_le _ _).trans (by
        have hsum : (C (starRingEnd ℂ a)).degree + (opucOrthonormalPhiStar μ m).degree ≤
            (0 : WithBot ℕ) + ((m + 1 : ℕ) : WithBot ℕ) :=
          add_le_add degree_C_le
            ((degree_opucOrthonormalPhiStar_le μ m).trans (WithBot.coe_le_coe.mpr (Nat.le_succ m)))
        simpa using hsum)
    have hsub := (degree_sub_le _ _).trans (max_le h1 h2)
    simpa using add_le_add degree_C_le hsub

/-- The degree of `opucPerturbedPhiStar μ n a` is at most `n`. -/
theorem degree_opucPerturbedPhiStar_le (μ : Measure Circle) (n : ℕ) (a : ℂ) :
    (opucPerturbedPhiStar μ n a).degree ≤ (n : WithBot ℕ) := by
  rw [opucPerturbedPhiStar_eq_circleStar]
  exact degree_circleStar_le n _

/-- At the actual Verblunsky parameter `a = -conj(verblunskyAlpha μ (m + 1))`, `opucPerturbedPhi`
specializes to `opucOrthonormalPhi`. -/
theorem opucPerturbedPhi_eq_opucOrthonormalPhi {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (m : ℕ) :
    opucPerturbedPhi μ (m + 1) (-starRingEnd ℂ (verblunskyAlpha μ (m + 1))) =
      opucOrthonormalPhi μ (m + 1) :=
  (opucOrthonormalPhi_succ_eq hsupp m).symm

/-- At the actual Verblunsky parameter `a = -conj(verblunskyAlpha μ (m + 1))`,
`opucPerturbedPhiStar` specializes to `opucOrthonormalPhiStar`. -/
theorem opucPerturbedPhiStar_eq_opucOrthonormalPhiStar {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) (m : ℕ) :
    opucPerturbedPhiStar μ (m + 1) (-starRingEnd ℂ (verblunskyAlpha μ (m + 1))) =
      opucOrthonormalPhiStar μ (m + 1) :=
  (opucOrthonormalPhiStar_succ_eq hsupp m).symm

/-- **Perturbed Christoffel–Darboux invariance**: for `n ≥ 1`, `‖a‖ < 1`, and all `z₁, z₂ ∈ ℂ`,
`conj(φ̃_n^*(z₂)) φ̃_n^*(z₁) - conj(φ̃_n(z₂)) φ̃_n(z₁) =
conj(φ_n^*(z₂)) φ_n^*(z₁) - conj(φ_n(z₂)) φ_n(z₁)`. -/
theorem opucPerturbedPhiStar_mul_sub_opucPerturbedPhi_mul {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {a : ℂ} (ha : ‖a‖ < 1) (z₁ z₂ : ℂ) :
    starRingEnd ℂ ((opucPerturbedPhiStar μ n a).eval z₂) *
          (opucPerturbedPhiStar μ n a).eval z₁ -
        starRingEnd ℂ ((opucPerturbedPhi μ n a).eval z₂) *
          (opucPerturbedPhi μ n a).eval z₁ =
      starRingEnd ℂ ((opucOrthonormalPhiStar μ n).eval z₂) *
          (opucOrthonormalPhiStar μ n).eval z₁ -
        starRingEnd ℂ ((opucOrthonormalPhi μ n).eval z₂) *
          (opucOrthonormalPhi μ n).eval z₁ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  have hstep := szego_step_quadratic_identity ha
    ((opucOrthonormalPhi μ m).eval z₁) ((opucOrthonormalPhi μ m).eval z₂)
    ((opucOrthonormalPhiStar μ m).eval z₁) ((opucOrthonormalPhiStar μ m).eval z₂) z₁ z₂
  have hev_phi : ∀ z, (opucPerturbedPhi μ (m + 1) a).eval z =
      ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) *
        (z * (opucOrthonormalPhi μ m).eval z -
          starRingEnd ℂ a * (opucOrthonormalPhiStar μ m).eval z) := fun z ↦ by
    rw [opucPerturbedPhi_succ, smul_eq_C_mul, eval_mul, eval_C, eval_sub, eval_mul, eval_X,
      eval_mul, eval_C]
  have hev_star : ∀ z, (opucPerturbedPhiStar μ (m + 1) a).eval z =
      ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) *
        ((opucOrthonormalPhiStar μ m).eval z -
          a * z * (opucOrthonormalPhi μ m).eval z) := fun z ↦ by
    rw [opucPerturbedPhiStar_succ, smul_eq_C_mul, eval_mul, eval_C, eval_sub, eval_mul, eval_mul,
      eval_C, eval_X]
  rw [hev_phi z₁, hev_phi z₂, hev_star z₁, hev_star z₂, hstep,
    ← christoffel_darboux_opuc hsupp (m + 1) z₁ z₂, opucReproKernel_succ,
    mul_add, christoffel_darboux_opuc hsupp m z₁ z₂]
  ring

/-- On all `z : ℂ`, `‖φ̃_n^*(z)‖^2 - ‖φ̃_n(z)‖^2 = (1 - ‖z‖^2) * Re(K_n(z, z))`. -/
theorem norm_sq_opucPerturbedPhiStar_sub_opucPerturbedPhi {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {a : ℂ} (ha : ‖a‖ < 1) (z : ℂ) :
    ‖(opucPerturbedPhiStar μ n a).eval z‖ ^ 2 - ‖(opucPerturbedPhi μ n a).eval z‖ ^ 2 =
      (1 - ‖z‖ ^ 2) * (opucReproKernel μ n z z).re := by
  have hinv := congrArg Complex.re
    (opucPerturbedPhiStar_mul_sub_opucPerturbedPhi_mul hsupp hn ha z z)
  have h2 : starRingEnd ℂ ((opucPerturbedPhiStar μ n a).eval z) *
      (opucPerturbedPhiStar μ n a).eval z =
      ((‖(opucPerturbedPhiStar μ n a).eval z‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.conj_mul']
  have h3 : starRingEnd ℂ ((opucPerturbedPhi μ n a).eval z) *
      (opucPerturbedPhi μ n a).eval z =
      ((‖(opucPerturbedPhi μ n a).eval z‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.conj_mul']
  have h4 : starRingEnd ℂ ((opucOrthonormalPhiStar μ n).eval z) *
      (opucOrthonormalPhiStar μ n).eval z =
      ((‖(opucOrthonormalPhiStar μ n).eval z‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.conj_mul']
  have h5 : starRingEnd ℂ ((opucOrthonormalPhi μ n).eval z) *
      (opucOrthonormalPhi μ n).eval z =
      ((‖(opucOrthonormalPhi μ n).eval z‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.conj_mul']
  rw [h2, h3, h4, h5, Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re,
    Complex.ofReal_re, Complex.ofReal_re, ← opucReproKernel_self_eq_norm_sq hsupp n z] at hinv
  exact hinv

/-- On the open unit disk `‖z‖ < 1`, `‖φ̃_n(z)‖^2 < ‖φ̃_n^*(z)‖^2`. -/
theorem norm_sq_opucPerturbedPhi_lt_opucPerturbedPhiStar {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {a : ℂ} (ha : ‖a‖ < 1) {z : ℂ}
    (hz : ‖z‖ < 1) :
    0 < ‖(opucPerturbedPhiStar μ n a).eval z‖ ^ 2 - ‖(opucPerturbedPhi μ n a).eval z‖ ^ 2 := by
  rw [norm_sq_opucPerturbedPhiStar_sub_opucPerturbedPhi hsupp hn ha z]
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := by
    have : ‖z‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hz (norm_nonneg _) (by norm_num)
    linarith
  exact mul_pos hz_pos (opucReproKernel_self_pos hsupp hn z)

/-- The perturbed reversed polynomial `opucPerturbedPhiStar μ n a` does not vanish on the closed
unit disk `‖z‖ ≤ 1` for any `n ≥ 1` and `‖a‖ < 1`. -/
theorem opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one {μ : Measure Circle} [IsFiniteMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {a : ℂ} (ha : ‖a‖ < 1) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    (opucPerturbedPhiStar μ n a).eval z ≠ 0 := by
  rcases lt_or_eq_of_le hz with hlt | heq
  · have hpos := norm_sq_opucPerturbedPhi_lt_opucPerturbedPhiStar hsupp hn ha hlt
    have hsq : 0 < ‖(opucPerturbedPhiStar μ n a).eval z‖ ^ 2 := by
      linarith [sq_nonneg ‖(opucPerturbedPhi μ n a).eval z‖]
    exact norm_ne_zero_iff.mp (sq_pos_iff.mp hsq)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    intro hroot
    have hz_circle : z ∈ Metric.sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr heq
    let ζ : Circle := ⟨z, hz_circle⟩
    have hstar_norm : ‖(opucOrthonormalPhiStar μ m).eval z‖ =
        ‖(opucOrthonormalPhi μ m).eval z‖ := by
      have hζ : (opucOrthonormalPhiStar μ m).eval (ζ : ℂ) =
          (ζ : ℂ) ^ m * starRingEnd ℂ ((opucOrthonormalPhi μ m).eval (ζ : ℂ)) := by
        rw [opucOrthonormalPhiStar_eq_circleStar]
        exact eval_circleStar_circle m (degree_opucOrthonormalPhi_le μ m) ζ
      change ‖(opucOrthonormalPhiStar μ m).eval (ζ : ℂ)‖ =
        ‖(opucOrthonormalPhi μ m).eval (ζ : ℂ)‖
      rw [hζ, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul, Complex.norm_conj]
    have h1_pos : 0 < 1 - ‖a‖ ^ 2 := by
      have : ‖a‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ ha (norm_nonneg _) (by norm_num)
      linarith
    have hs_ne : ((Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_inv]
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr h1_pos).ne')
    rw [opucPerturbedPhiStar_succ, smul_eq_C_mul, eval_mul, eval_C, eval_sub, eval_mul, eval_mul,
      eval_C, eval_X] at hroot
    have hdiff : (opucOrthonormalPhiStar μ m).eval z =
        a * z * (opucOrthonormalPhi μ m).eval z :=
      sub_eq_zero.mp ((mul_eq_zero.mp hroot).resolve_left hs_ne)
    have hnorm_eq : ‖(opucOrthonormalPhi μ m).eval z‖ =
        ‖a‖ * ‖(opucOrthonormalPhi μ m).eval z‖ := by
      calc
        ‖(opucOrthonormalPhi μ m).eval z‖ = ‖(opucOrthonormalPhiStar μ m).eval z‖ :=
          hstar_norm.symm
        _ = ‖a * z * (opucOrthonormalPhi μ m).eval z‖ := by rw [hdiff]
        _ = ‖a‖ * ‖z‖ * ‖(opucOrthonormalPhi μ m).eval z‖ := by rw [norm_mul, norm_mul]
        _ = ‖a‖ * ‖(opucOrthonormalPhi μ m).eval z‖ := by rw [heq, mul_one]
    have hφ_ne : (opucOrthonormalPhi μ m).eval z ≠ 0 :=
      opucOrthonormalPhi_eval_ne_zero_of_one_le_norm hsupp m heq.ge
    have hnorm_pos : 0 < ‖(opucOrthonormalPhi μ m).eval z‖ := norm_pos_iff.mpr hφ_ne
    have ha_eq : ‖a‖ = 1 := by nlinarith
    exact ha.ne ha_eq

end Polynomial

/-! ### Section 4: Poisson-Kernel Circle Measure and Explicit OPUC Formulas -/

namespace MeasureTheory

/-- The Poisson-kernel Borel measure on `Circle` with parameter `w : ℂ`:
density `(1 - ‖w‖^2) / ‖1 - w * ξ‖^2` against normalized arc length. For `‖w‖ < 1`, this is
a probability measure with full support `Set.univ` (the degree-1 Bernstein–Szegő measure). -/
def poissonKernelCircleMeasure (w : ℂ) : Measure Circle :=
  TauCeti.circleDensityMeasure (fun ξ ↦ (1 - ‖w‖ ^ 2) / ‖1 - w * ξ‖ ^ 2)

/-- Definitional unfolding of `MeasureTheory.poissonKernelCircleMeasure`. -/
theorem poissonKernelCircleMeasure_def (w : ℂ) :
    poissonKernelCircleMeasure w =
      TauCeti.circleDensityMeasure (fun ξ ↦ (1 - ‖w‖ ^ 2) / ‖1 - w * ξ‖ ^ 2) := rfl

private lemma poissonKernelCircleMeasure_density_eq {w : ℂ} {ξ : ℂ}
    (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) :
    (1 - ‖w‖ ^ 2) / ‖1 - w * ξ‖ ^ 2 = poissonKernel 0 (starRingEnd ℂ w) ξ := by
  rw [mem_sphere_zero_iff_norm] at hξ
  have hξ_conj : ξ * starRingEnd ℂ ξ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ]; simp
  have hnorm_eq : ‖1 - w * ξ‖ = ‖ξ - starRingEnd ℂ w‖ := by
    have h1 : 1 - w * ξ = ξ * (starRingEnd ℂ ξ - w) := by
      calc
        1 - w * ξ = ξ * starRingEnd ℂ ξ - w * ξ := by rw [hξ_conj]
        _ = ξ * (starRingEnd ℂ ξ - w) := by ring
    rw [h1, norm_mul, hξ, one_mul, ← Complex.norm_conj]
    simp
  rw [poissonKernel_def, sub_zero, sub_zero, hξ, one_pow, Complex.norm_conj, hnorm_eq]

private lemma continuousOn_poissonKernelCircleMeasure_density {w : ℂ} (hw : ‖w‖ < 1) :
    ContinuousOn (fun ξ : ℂ ↦ (1 - ‖w‖ ^ 2) / ‖1 - w * ξ‖ ^ 2) (Metric.sphere (0 : ℂ) 1) := by
  have hnot : starRingEnd ℂ w ∉ Metric.sphere (0 : ℂ) 1 := fun hmem ↦ by
    rw [mem_sphere_zero_iff_norm, Complex.norm_conj] at hmem
    linarith
  exact (TauCeti.continuousOn_poissonKernel hnot).congr fun ξ hξ ↦
    poissonKernelCircleMeasure_density_eq hξ

private lemma continuous_poissonKernelCircleMeasure_circleMap {w : ℂ} (hw : ‖w‖ < 1) :
    Continuous (fun θ : ℝ ↦ (1 - ‖w‖ ^ 2) / ‖1 - w * circleMap 0 1 θ‖ ^ 2) :=
  (continuousOn_poissonKernelCircleMeasure_density hw).comp_continuous
    (continuous_circleMap 0 1) (fun θ ↦ circleMap_mem_sphere 0 zero_le_one θ)

private lemma poissonKernelCircleMeasure_density_pos {w : ℂ} (hw : ‖w‖ < 1)
    {ξ : ℂ} (hξ : ξ ∈ Metric.sphere (0 : ℂ) 1) :
    0 < (1 - ‖w‖ ^ 2) / ‖1 - w * ξ‖ ^ 2 := by
  rw [mem_sphere_zero_iff_norm] at hξ
  have hnum : 0 < 1 - ‖w‖ ^ 2 := by
    have : ‖w‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hw (norm_nonneg _) (by norm_num)
    linarith
  have hden : 0 < ‖1 - w * ξ‖ := by
    have hle : 1 - ‖w * ξ‖ ≤ ‖1 - w * ξ‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (w * ξ)
    have hmul : ‖w * ξ‖ = ‖w‖ := by rw [norm_mul, hξ, mul_one]
    linarith
  exact div_pos hnum (sq_pos_iff.mpr hden.ne')

/-- For `‖w‖ < 1`, `poissonKernelCircleMeasure w` is a finite measure. -/
private lemma isFiniteMeasure_poissonKernelCircleMeasure {w : ℂ} (hw : ‖w‖ < 1) :
    IsFiniteMeasure (poissonKernelCircleMeasure w) :=
  TauCeti.isFiniteMeasure_circleDensityMeasure
    ((continuous_poissonKernelCircleMeasure_circleMap hw).intervalIntegrable 0 (2 * Real.pi))

/-- For `‖w‖ < 1`, `poissonKernelCircleMeasure w` is a probability measure on `Circle`. -/
theorem isProbabilityMeasure_poissonKernelCircleMeasure {w : ℂ} (hw : ‖w‖ < 1) :
    IsProbabilityMeasure (poissonKernelCircleMeasure w) := by
  have : IsFiniteMeasure (poissonKernelCircleMeasure w) :=
    isFiniteMeasure_poissonKernelCircleMeasure hw
  refine ⟨?_⟩
  have hreal : (poissonKernelCircleMeasure w).real Set.univ = 1 := by
    have h1 : (poissonKernelCircleMeasure w).real Set.univ =
        ∫ _ : Circle, (1 : ℝ) ∂poissonKernelCircleMeasure w := by
      simp [Measure.real]
    rw [h1, poissonKernelCircleMeasure_def, TauCeti.integral_circleDensityMeasure
      (continuous_poissonKernelCircleMeasure_circleMap hw).aestronglyMeasurable
      (fun ξ hξ ↦ (poissonKernelCircleMeasure_density_pos hw hξ).le) (fun _ ↦ (1 : ℝ))]
    have hcongr : Set.EqOn
        (fun ζ : ℂ ↦ ((1 - ‖w‖ ^ 2) / ‖1 - w * ζ‖ ^ 2) • (1 : ℝ))
        (poissonKernel 0 (starRingEnd ℂ w)) (Metric.sphere (0 : ℂ) |1|) := by
      intro ζ hζ
      rw [abs_one] at hζ
      simp [smul_eq_mul, poissonKernelCircleMeasure_density_eq hζ]
    rw [Real.circleAverage_congr_sphere hcongr]
    exact TauCeti.circleAverage_poissonKernel (by simpa [mem_ball_zero_iff] using hw)
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ Set.univ), ← Measure.real, hreal,
    ENNReal.ofReal_one]

/-- For `‖w‖ < 1`, `poissonKernelCircleMeasure w` has full support `Set.univ` on `Circle`. -/
theorem support_poissonKernelCircleMeasure_eq_univ {w : ℂ} (hw : ‖w‖ < 1) :
    (poissonKernelCircleMeasure w).support = Set.univ := by
  have : IsFiniteMeasure (poissonKernelCircleMeasure w) :=
    isFiniteMeasure_poissonKernelCircleMeasure hw
  ext z₀
  simp only [Set.mem_univ, iff_true]
  rw [Measure.support_eq_forall_isOpen]
  intro U hz₀U hUopen
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hUopen z₀ hz₀U
  let g : ℂ → ℝ := fun ζ ↦ max 0 (1 - dist ζ (z₀ : ℂ) / r)
  have hg_cont : Continuous g :=
    continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const r))
  have hg_le_ind : ∀ z : Circle, g (z : ℂ) ≤ U.indicator (fun _ ↦ (1 : ℝ)) z := fun z ↦ by
    by_cases hzU : z ∈ U
    · rw [Set.indicator_of_mem hzU]
      refine max_le zero_le_one ?_
      have hdiv : 0 ≤ dist (z : ℂ) (z₀ : ℂ) / r :=
        div_nonneg (dist_nonneg (x := (z : ℂ)) (y := (z₀ : ℂ))) hr_pos.le
      linarith
    · rw [Set.indicator_of_notMem hzU]
      have hdist : r ≤ dist (z : ℂ) (z₀ : ℂ) := by
        rw [← not_lt]
        intro hlt
        exact hzU (hr_ball hlt)
      exact max_le le_rfl (sub_nonpos.mpr ((one_le_div hr_pos).mpr hdist))
  have havg_eq : ∫ z : Circle, g (z : ℂ) ∂poissonKernelCircleMeasure w =
      Real.circleAverage (fun ζ ↦ ((1 - ‖w‖ ^ 2) / ‖1 - w * ζ‖ ^ 2) * g ζ) 0 1 := by
    rw [poissonKernelCircleMeasure_def]
    simpa [smul_eq_mul] using TauCeti.integral_circleDensityMeasure (E := ℝ)
      (continuous_poissonKernelCircleMeasure_circleMap hw).aestronglyMeasurable
      (fun ξ hξ ↦ (poissonKernelCircleMeasure_density_pos hw hξ).le) g
  let θ₀ : ℝ := if 0 ≤ Complex.arg (z₀ : ℂ) then Complex.arg (z₀ : ℂ) else
    Complex.arg (z₀ : ℂ) + 2 * Real.pi
  have hθ₀_mem : θ₀ ∈ Set.Icc 0 (2 * Real.pi) := by
    have hlt := Complex.neg_pi_lt_arg (z₀ : ℂ)
    have hle := Complex.arg_le_pi (z₀ : ℂ)
    dsimp [θ₀]; split_ifs <;> constructor <;> linarith [Real.pi_pos]
  have hθ₀_map : circleMap 0 1 θ₀ = (z₀ : ℂ) := by
    have hcirc : ∀ θ : ℝ, circleMap 0 1 θ = (Circle.exp θ : ℂ) := fun θ ↦ by
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Circle.coe_exp]
    rw [hcirc]
    dsimp [θ₀]
    split_ifs
    · exact congrArg ((↑) : Circle → ℂ) (Circle.exp_arg z₀)
    · exact congrArg ((↑) : Circle → ℂ) ((Circle.exp_add_two_pi _).trans (Circle.exp_arg z₀))
  have hprod_cont : Continuous (fun θ ↦
      ((1 - ‖w‖ ^ 2) / ‖1 - w * circleMap 0 1 θ‖ ^ 2) * g (circleMap 0 1 θ)) :=
    (continuous_poissonKernelCircleMeasure_circleMap hw).mul
      (hg_cont.comp (continuous_circleMap 0 1))
  have hφ_pos : 0 < (1 - ‖w‖ ^ 2) / ‖1 - w * (z₀ : ℂ)‖ ^ 2 :=
    poissonKernelCircleMeasure_density_pos hw (mem_sphere_zero_iff_norm.mpr z₀.norm_coe)
  have hprod_pos : 0 < ∫ θ in 0..2 * Real.pi,
      ((1 - ‖w‖ ^ 2) / ‖1 - w * circleMap 0 1 θ‖ ^ 2) * g (circleMap 0 1 θ) :=
    intervalIntegral.integral_pos Real.two_pi_pos hprod_cont.continuousOn
      (fun θ _ ↦ mul_nonneg
        (poissonKernelCircleMeasure_density_pos hw
          (circleMap_mem_sphere 0 zero_le_one θ)).le
        (le_max_left 0 _))
      ⟨θ₀, hθ₀_mem, by simpa [g, hθ₀_map] using hφ_pos⟩
  have hint_pos : 0 < ∫ z : Circle, g (z : ℂ) ∂poissonKernelCircleMeasure w := by
    rw [havg_eq, Real.circleAverage_def, smul_eq_mul]
    exact mul_pos (inv_pos.mpr Real.two_pi_pos) hprod_pos
  have hg_cont_c : Continuous fun z : Circle ↦ g (z : ℂ) :=
    hg_cont.comp ((Isometry.of_dist_eq (fun (_ _ : Circle) ↦ rfl) :
      Isometry ((↑) : Circle → ℂ)).continuous)
  have hg_int : Integrable (fun z : Circle ↦ g (z : ℂ)) (poissonKernelCircleMeasure w) :=
    hg_cont_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hind_int : Integrable (U.indicator fun _ ↦ (1 : ℝ)) (poissonKernelCircleMeasure w) :=
    (integrable_const (1 : ℝ)).indicator hUopen.measurableSet
  have hreal_pos : 0 < (poissonKernelCircleMeasure w).real U := by
    have hmono := integral_mono hg_int hind_int hg_le_ind
    have hind_eq : ∫ z : Circle, U.indicator (fun _ ↦ (1 : ℝ)) z ∂poissonKernelCircleMeasure w =
        (poissonKernelCircleMeasure w).real U := by
      simp [integral_indicator hUopen.measurableSet, integral_const]
    linarith
  rw [Measure.real] at hreal_pos
  exact (ENNReal.toReal_pos_iff.mp hreal_pos).1

/-- For `‖w‖ < 1`, `poissonKernelCircleMeasure w` has infinite support on `Circle`. -/
theorem infinite_support_poissonKernelCircleMeasure {w : ℂ} (hw : ‖w‖ < 1) :
    (poissonKernelCircleMeasure w).support.Infinite := by
  rw [support_poissonKernelCircleMeasure_eq_univ hw]
  exact ((Set.Ioc_infinite Real.two_pi_pos).image
    (Circle.exp_injOn_Ioc (by norm_num : 2 * Real.pi - 0 ≤ 2 * Real.pi))).mono (Set.subset_univ _)

/-- Moment identity for the Poisson-kernel measure: for `‖w‖ < 1` and `m : ℕ`,
`⟨X^m, 1⟩_{μ_w} = (conj w)^m`. -/
theorem circlePolyInner_poissonKernelCircleMeasure_X_pow_one {w : ℂ} (hw : ‖w‖ < 1) (m : ℕ) :
    circlePolyInner (poissonKernelCircleMeasure w) (X ^ m) 1 = (starRingEnd ℂ w) ^ m := by
  rw [circlePolyInner_def, poissonKernelCircleMeasure_def]
  simp only [eval_one, map_one, mul_one]
  rw [TauCeti.integral_circleDensityMeasure (E := ℂ)
    (continuous_poissonKernelCircleMeasure_circleMap hw).aestronglyMeasurable
    (fun ξ hξ ↦ (poissonKernelCircleMeasure_density_pos hw hξ).le)
    (fun ξ : ℂ ↦ (X ^ m).eval ξ)]
  have hcongr : Set.EqOn
      (fun ξ : ℂ ↦ ((1 - ‖w‖ ^ 2) / ‖1 - w * ξ‖ ^ 2) • (X ^ m).eval ξ)
      (poissonKernel 0 (starRingEnd ℂ w) • fun ξ : ℂ ↦ ξ ^ m) (Metric.sphere (0 : ℂ) |1|) := by
    intro ξ hξ
    rw [abs_one] at hξ
    simp only [eval_pow, eval_X, poissonKernelCircleMeasure_density_eq hξ]
    rfl
  rw [Real.circleAverage_congr_sphere hcongr]
  have hdiff : DiffContOnCl ℂ (fun ξ : ℂ ↦ ξ ^ m) (ball 0 1) :=
    (differentiable_id.pow m).diffContOnCl
  exact hdiff.circleAverage_poissonKernel_smul (by simpa [mem_ball_zero_iff] using hw)

end MeasureTheory

namespace Polynomial

/-- Explicit monic OPUC for the Poisson-kernel measure (`‖w‖ < 1`, `n ≥ 1`):
`opucPhi (poissonKernelCircleMeasure w) n = X ^ n - C (conj w) * X ^ (n - 1)`. -/
theorem opucPhi_poissonKernelCircleMeasure {w : ℂ} (hw : ‖w‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    opucPhi (poissonKernelCircleMeasure w) n = X ^ n - C (starRingEnd ℂ w) * X ^ (n - 1) := by
  have : IsFiniteMeasure (poissonKernelCircleMeasure w) :=
    MeasureTheory.isFiniteMeasure_poissonKernelCircleMeasure hw
  have hsupp : (poissonKernelCircleMeasure w).support.Infinite :=
    MeasureTheory.infinite_support_poissonKernelCircleMeasure hw
  let q : ℂ[X] := X ^ n - C (starRingEnd ℂ w) * X ^ (n - 1)
  have hlt : (C (starRingEnd ℂ w) * X ^ (n - 1)).degree < (X ^ n : ℂ[X]).degree := by
    refine (degree_mul_le _ _).trans_lt ?_
    rw [degree_X_pow, degree_X_pow]
    have hlt_nat : n - 1 < n := by omega
    calc
      (C (starRingEnd ℂ w)).degree + ((n - 1 : ℕ) : WithBot ℕ)
          ≤ 0 + ((n - 1 : ℕ) : WithBot ℕ) := add_le_add degree_C_le le_rfl
      _ = ((n - 1 : ℕ) : WithBot ℕ) := zero_add _
      _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr hlt_nat
  have hqm : q.Monic := (monic_X_pow n).sub_of_left hlt
  have hqd : q.degree = (n : WithBot ℕ) := by
    dsimp [q]; rw [degree_sub_eq_left_of_degree_lt hlt, degree_X_pow]
  refine (opucPhi_unique hsupp hqm hqd fun k hk ↦ ?_).symm
  have hk_le : k ≤ n - 1 := by omega
  have h1 : circlePolyInner (poissonKernelCircleMeasure w) (X ^ n) (X ^ k) =
      (starRingEnd ℂ w) ^ (n - k) := by
    rw [show (X ^ n : ℂ[X]) = X ^ k * X ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' hk.le]]
    simpa [one_mul] using (circlePolyInner_X_pow_mul (poissonKernelCircleMeasure w) k
      (X ^ (n - k)) 1).trans
      (MeasureTheory.circlePolyInner_poissonKernelCircleMeasure_X_pow_one hw (n - k))
  have h2 : circlePolyInner (poissonKernelCircleMeasure w) (X ^ (n - 1)) (X ^ k) =
      (starRingEnd ℂ w) ^ (n - 1 - k) := by
    rw [show (X ^ (n - 1) : ℂ[X]) = X ^ k * X ^ (n - 1 - k) by
        rw [← pow_add, Nat.add_sub_cancel' hk_le]]
    simpa [one_mul] using (circlePolyInner_X_pow_mul (poissonKernelCircleMeasure w) k
      (X ^ (n - 1 - k)) 1).trans
      (MeasureTheory.circlePolyInner_poissonKernelCircleMeasure_X_pow_one hw (n - 1 - k))
  rw [show q = X ^ n - C (starRingEnd ℂ w) * X ^ (n - 1) from rfl,
    circlePolyInner_sub_left, circlePolyInner_C_mul_left, h1, h2,
    show n - k = (n - 1 - k) + 1 by omega, pow_succ', sub_self]

/-- Explicit reversed monic OPUC for the Poisson-kernel measure (`‖w‖ < 1`, `n ≥ 1`):
`opucPhiStar (poissonKernelCircleMeasure w) n = 1 - C w * X`. -/
theorem opucPhiStar_poissonKernelCircleMeasure {w : ℂ} (hw : ‖w‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    opucPhiStar (poissonKernelCircleMeasure w) n = 1 - C w * X := by
  rw [opucPhiStar_def, opucPhi_poissonKernelCircleMeasure hw hn, circleStar_sub, circleStar_C_mul]
  simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hXn : circleStar n (X ^ n : ℂ[X]) = 1 := by
    ext k
    rw [coeff_circleStar, coeff_one]
    by_cases hk : k ≤ n
    · rw [ite_eq_left (by omega)]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hlt : n - k < n := Nat.sub_lt_self (Nat.pos_of_ne_zero hk0) hk
        rw [coeff_X_pow, ite_eq_right hlt.ne, map_zero, ite_eq_right hk0]
    · rw [ite_eq_right hk, ite_eq_right (by omega)]
  have hXnm1 : circleStar n (X ^ (n - 1) : ℂ[X]) = X := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    rw [Nat.succ_sub_one, circleStar_succ_of_degree_le (degree_X_pow m).le]
    have hXm : circleStar m (X ^ m : ℂ[X]) = 1 := by
      ext k
      rw [coeff_circleStar, coeff_one]
      by_cases hk : k ≤ m
      · rw [ite_eq_left (by omega)]
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · have hlt : m - k < m := Nat.sub_lt_self (Nat.pos_of_ne_zero hk0) hk
          rw [coeff_X_pow, ite_eq_right hlt.ne, map_zero, ite_eq_right hk0]
      · rw [ite_eq_right hk, ite_eq_right (by omega)]
    rw [hXm, mul_one]
  rw [hXn, hXnm1]

/-- Squared norm of `opucPhi (poissonKernelCircleMeasure w) n` for `‖w‖ < 1` and `n ≥ 1`:
`opucNormSq (poissonKernelCircleMeasure w) n = 1 - ‖w‖ ^ 2`. -/
theorem opucNormSq_poissonKernelCircleMeasure {w : ℂ} (hw : ‖w‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    opucNormSq (poissonKernelCircleMeasure w) n = 1 - ‖w‖ ^ 2 := by
  have : IsFiniteMeasure (poissonKernelCircleMeasure w) :=
    MeasureTheory.isFiniteMeasure_poissonKernelCircleMeasure hw
  have hsupp : (poissonKernelCircleMeasure w).support.Infinite :=
    MeasureTheory.infinite_support_poissonKernelCircleMeasure hw
  have hinner : circlePolyInner (poissonKernelCircleMeasure w)
      (opucPhi (poissonKernelCircleMeasure w) n)
      (opucPhi (poissonKernelCircleMeasure w) n) = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [opucPhi_inner_self_eq_X_pow hsupp n, ← circlePolyInner_conj_symm,
      opucPhi_poissonKernelCircleMeasure hw hn, circlePolyInner_sub_left,
      circlePolyInner_C_mul_left]
    have hnn : circlePolyInner (poissonKernelCircleMeasure w) (X ^ n) (X ^ n) = 1 := by
      simpa [one_mul] using (circlePolyInner_X_pow_mul (poissonKernelCircleMeasure w) n 1 1).trans
        (by simpa using MeasureTheory.circlePolyInner_poissonKernelCircleMeasure_X_pow_one hw 0)
    have hnm1 : circlePolyInner (poissonKernelCircleMeasure w) (X ^ (n - 1)) (X ^ n) = w := by
      rw [← circlePolyInner_conj_symm,
        show (X ^ n : ℂ[X]) = X ^ (n - 1) * X by rw [← pow_succ, Nat.sub_add_cancel hn]]
      have hinner1 : circlePolyInner (poissonKernelCircleMeasure w) (X ^ (n - 1) * X)
          (X ^ (n - 1)) = starRingEnd ℂ w := by
        simpa [one_mul] using (circlePolyInner_X_pow_mul (poissonKernelCircleMeasure w)
          (n - 1) X 1).trans
          (by simpa using MeasureTheory.circlePolyInner_poissonKernelCircleMeasure_X_pow_one hw 1)
      rw [hinner1, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [hnn, hnm1, map_sub, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [opucNormSq_def, hinner, Complex.ofReal_re]

/-- Verblunsky coefficients of the Poisson-kernel measure (`‖w‖ < 1`):
`verblunskyAlpha (poissonKernelCircleMeasure w) 1 = -conj w`, and `0` for all `n ≥ 2`. -/
theorem verblunskyAlpha_poissonKernelCircleMeasure_one {w : ℂ} (hw : ‖w‖ < 1) :
    verblunskyAlpha (poissonKernelCircleMeasure w) 1 = -starRingEnd ℂ w := by
  rw [verblunskyAlpha_def, opucPhi_poissonKernelCircleMeasure hw le_rfl]
  simp

/-- For `n ≥ 2`, `verblunskyAlpha (poissonKernelCircleMeasure w) n = 0`. -/
theorem verblunskyAlpha_poissonKernelCircleMeasure_of_two_le {w : ℂ} (hw : ‖w‖ < 1)
    {n : ℕ} (hn : 2 ≤ n) :
    verblunskyAlpha (poissonKernelCircleMeasure w) n = 0 := by
  rw [verblunskyAlpha_def, opucPhi_poissonKernelCircleMeasure hw (by omega)]
  have hne : n - 1 ≠ 0 := by omega
  simp [zero_pow (by omega : n ≠ 0), zero_pow hne]

/-- At `n = 0`, `opucOrthonormalPhi (poissonKernelCircleMeasure w) 0 = 1` for `‖w‖ < 1`. -/
theorem opucOrthonormalPhi_poissonKernelCircleMeasure_zero {w : ℂ} (hw : ‖w‖ < 1) :
    opucOrthonormalPhi (poissonKernelCircleMeasure w) 0 = 1 := by
  have : IsProbabilityMeasure (poissonKernelCircleMeasure w) :=
    MeasureTheory.isProbabilityMeasure_poissonKernelCircleMeasure hw
  exact opucOrthonormalPhi_zero_of_isProbabilityMeasure _

/-- At `n = 0`, `opucOrthonormalPhiStar (poissonKernelCircleMeasure w) 0 = 1` for `‖w‖ < 1`. -/
theorem opucOrthonormalPhiStar_poissonKernelCircleMeasure_zero {w : ℂ} (hw : ‖w‖ < 1) :
    opucOrthonormalPhiStar (poissonKernelCircleMeasure w) 0 = 1 := by
  have : IsProbabilityMeasure (poissonKernelCircleMeasure w) :=
    MeasureTheory.isProbabilityMeasure_poissonKernelCircleMeasure hw
  exact opucOrthonormalPhiStar_zero_of_isProbabilityMeasure _

/-- Explicit orthonormal OPUC for the Poisson-kernel measure (`‖w‖ < 1`, `n ≥ 1`):
`φ_n(μ_w) = (1 - ‖w‖^2)^(-1/2) • (X^n - conj w * X^(n - 1))`. -/
theorem opucOrthonormalPhi_poissonKernelCircleMeasure {w : ℂ} (hw : ‖w‖ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    opucOrthonormalPhi (poissonKernelCircleMeasure w) n =
      ((Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ : ℂ) • (X ^ n - C (starRingEnd ℂ w) * X ^ (n - 1)) := by
  rw [opucOrthonormalPhi_def, opucNormSq_poissonKernelCircleMeasure hw hn,
    opucPhi_poissonKernelCircleMeasure hw hn]

/-- Explicit reversed orthonormal OPUC for the Poisson-kernel measure (`‖w‖ < 1`, `n ≥ 1`):
`φ_n^*(μ_w) = (1 - ‖w‖^2)^(-1/2) • (1 - w * X)`. -/
theorem opucOrthonormalPhiStar_poissonKernelCircleMeasure {w : ℂ} (hw : ‖w‖ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    opucOrthonormalPhiStar (poissonKernelCircleMeasure w) n =
      ((Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ : ℂ) • (1 - C w * X) := by
  rw [opucOrthonormalPhiStar_def, opucNormSq_poissonKernelCircleMeasure hw hn,
    opucPhiStar_poissonKernelCircleMeasure hw hn]

end Polynomial

end
