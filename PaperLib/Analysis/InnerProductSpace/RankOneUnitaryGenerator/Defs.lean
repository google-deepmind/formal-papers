module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Definitions for Rank-One Difference Unitary Generators

Core definitions, Lie algebra structure, real quadratic invariants, characteristic polynomials, and
Lagrange spectral projectors for the rank-at-most-two anti-Hermitian generator
`unitaryGenerator a b = rankOne ℂ b a - rankOne ℂ a b` on an arbitrary (not necessarily complete)
complex inner product space `H`.

## Main declarations

- `InnerProductSpace.IsAntiHermitian`, `InnerProductSpace.unitaryLieSubmodule`,
  `InnerProductSpace.unitaryLieSubalgebra`: the real Lie subalgebra of anti-Hermitian operators.
- `InnerProductSpace.unitaryGenerator`, `InnerProductSpace.unitaryGenerator_commutator`,
  `InnerProductSpace.unitaryGenerator_eq_zero_iff`: elementary anti-Hermitian generators.
- `InnerProductSpace.metricG`, `InnerProductSpace.symplecticForm`,
  `InnerProductSpace.bigInnerSq`, `InnerProductSpace.bigInner`,
  `InnerProductSpace.bigMetricSq`, `InnerProductSpace.bigMetric`: real quadratic invariants.
- `InnerProductSpace.eigOne`, `InnerProductSpace.eigTwo`,
  `InnerProductSpace.quadFactorPoly`, `InnerProductSpace.annihilatingPoly`,
  `InnerProductSpace.edgeLinearPoly`, `InnerProductSpace.edgeAnnihilatingPoly`:
  characteristic eigenvalues and annihilating polynomials.
- `InnerProductSpace.projZero`, `InnerProductSpace.projOne`, `InnerProductSpace.projTwo`,
  `InnerProductSpace.edgeProjZero`, `InnerProductSpace.edgeProjOne`: Lagrange spectral projectors.

## Formalization notes

None.

## References

* Peter T. J. Bradshaw, Marcus Gouveia, Jonte R. Hance, *How to unitarily map between any two
  pure states with a single closed-form exponential*, arXiv:2604.16285 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace InnerProductSpace

open Polynomial
open scoped ComplexConjugate

section AntiHermitianAndLie

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An operator `T : H →L[ℂ] H` is anti-Hermitian if `⟪T x, y⟫_ℂ = -⟪x, T y⟫_ℂ` for all
`x, y : H`. -/
def IsAntiHermitian (T : H →L[ℂ] H) : Prop :=
  ∀ x y : H, ⟪T x, y⟫_ℂ = -⟪x, T y⟫_ℂ

/-- Unfolding lemma for `IsAntiHermitian`. -/
theorem isAntiHermitian_def (T : H →L[ℂ] H) :
    IsAntiHermitian T ↔ ∀ x y : H, ⟪T x, y⟫_ℂ = -⟪x, T y⟫_ℂ :=
  Iff.rfl

/-- The zero operator is anti-Hermitian. -/
@[simp]
theorem isAntiHermitian_zero : IsAntiHermitian (0 : H →L[ℂ] H) := by
  intro x y; simp

/-- The sum of two anti-Hermitian operators is anti-Hermitian. -/
theorem IsAntiHermitian.add {S T : H →L[ℂ] H}
    (hS : IsAntiHermitian S) (hT : IsAntiHermitian T) : IsAntiHermitian (S + T) := by
  intro x y; simp only [add_apply, inner_add_left, inner_add_right, hS x y,
    hT x y, neg_add]

/-- A real scalar multiple of an anti-Hermitian operator is anti-Hermitian. -/
theorem IsAntiHermitian.smul_real {r : ℝ} {T : H →L[ℂ] H} (hT : IsAntiHermitian T) :
    IsAntiHermitian (r • T) := by
  intro x y
  simp only [smul_apply, inner_smul_left_eq_smul,
    inner_smul_right_eq_smul, hT x y, smul_neg]

/-- The negation of an anti-Hermitian operator is anti-Hermitian. -/
theorem IsAntiHermitian.neg {T : H →L[ℂ] H} (hT : IsAntiHermitian T) :
    IsAntiHermitian (-T) := by
  intro x y; simp [hT x y]

/-- The commutator of two anti-Hermitian operators is anti-Hermitian. -/
theorem IsAntiHermitian.commutator {S T : H →L[ℂ] H}
    (hS : IsAntiHermitian S) (hT : IsAntiHermitian T) :
    IsAntiHermitian (S.comp T - T.comp S) := by
  intro x y
  simp only [sub_apply, ContinuousLinearMap.comp_apply, inner_sub_left,
    inner_sub_right]
  rw [hS (T x) y, hT x (S y), hT (S x) y, hS x (T y)]
  ring

/-- On a complete inner product space, `T` is anti-Hermitian iff `T† = -T`. -/
theorem isAntiHermitian_iff_adjoint [CompleteSpace H] (T : H →L[ℂ] H) :
    IsAntiHermitian T ↔ ContinuousLinearMap.adjoint T = -T := by
  rw [isAntiHermitian_def, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  refine forall₂_congr fun x y ↦ ?_
  simp only [neg_apply, inner_neg_left, neg_eq_iff_eq_neg]

/-- Scoped Lie ring structure on `H →L[ℂ] H` given by the operator commutator. -/
scoped instance instLieRingCLM : LieRing (H →L[ℂ] H) :=
  LieRing.ofAssociativeRing

/-- Scoped real Lie algebra structure on `H →L[ℂ] H`. -/
noncomputable scoped instance instLieAlgebraCLM : LieAlgebra ℝ (H →L[ℂ] H) :=
  LieAlgebra.ofAssociativeAlgebra

end AntiHermitianAndLie

section UnitaryLieSubobjects

/-- The real vector subspace of anti-Hermitian bounded operators on `H`. -/
def unitaryLieSubmodule (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Submodule ℝ (H →L[ℂ] H) where
  carrier := { T | IsAntiHermitian T }
  zero_mem' := isAntiHermitian_zero
  add_mem' hS hT := hS.add hT
  smul_mem' _ _ hT := hT.smul_real

/-- The real Lie subalgebra of anti-Hermitian bounded operators on `H`. -/
noncomputable def unitaryLieSubalgebra (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : LieSubalgebra ℝ (H →L[ℂ] H) where
  __ := unitaryLieSubmodule H
  lie_mem' {S T} hS hT := by
    change IsAntiHermitian (S * T - T * S)
    simpa only [ContinuousLinearMap.mul_def] using IsAntiHermitian.commutator hS hT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Membership in `unitaryLieSubmodule H` is equivalent to `IsAntiHermitian`. -/
@[simp]
theorem mem_unitaryLieSubmodule_iff {T : H →L[ℂ] H} :
    T ∈ unitaryLieSubmodule H ↔ IsAntiHermitian T := by
  rw [unitaryLieSubmodule]; rfl

/-- Membership in `unitaryLieSubalgebra H` is equivalent to `IsAntiHermitian`. -/
@[simp]
theorem mem_unitaryLieSubalgebra_iff {T : H →L[ℂ] H} :
    T ∈ unitaryLieSubalgebra H ↔ IsAntiHermitian T := by
  rw [unitaryLieSubalgebra]; rfl

/-- The Lie bracket on `H →L[ℂ] H` is the operator commutator `S ∘ T - T ∘ S`. -/
theorem coe_unitaryLieSubalgebra_bracket (S T : H →L[ℂ] H) :
    ⁅S, T⁆ = S.comp T - T.comp S := by
  rw [LieRing.of_associative_ring_bracket, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def]

end UnitaryLieSubobjects

section UnitaryGenerators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma real_smul_vec (r : ℝ) (v : H) : r • v = (r : ℂ) • v := by
  rw [← algebraMap_smul ℂ r v, Complex.coe_algebraMap]

/-- Elementary anti-Hermitian generator `t(a; b) = |b⟩⟨a| - |a⟩⟨b|` sending `c` to
`⟪a, c⟫_ℂ • b - ⟪b, c⟫_ℂ • a`. -/
noncomputable def unitaryGenerator (a b : H) : H →L[ℂ] H :=
  rankOne ℂ b a - rankOne ℂ a b

/-- Definitional formula for `unitaryGenerator`. -/
theorem unitaryGenerator_def (a b : H) :
    unitaryGenerator a b = rankOne ℂ b a - rankOne ℂ a b := by
  rw [unitaryGenerator]

/-- Pointwise evaluation of `unitaryGenerator a b` on `c`. -/
@[simp]
theorem unitaryGenerator_apply (a b c : H) :
    unitaryGenerator a b c = ⟪a, c⟫_ℂ • b - ⟪b, c⟫_ℂ • a := by
  simp [unitaryGenerator]

/-- Every elementary generator `unitaryGenerator a b` is anti-Hermitian. -/
theorem unitaryGenerator_isAntiHermitian (a b : H) :
    IsAntiHermitian (unitaryGenerator a b) := by
  rw [isAntiHermitian_def]
  intro x y
  simp only [unitaryGenerator_apply, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

/-- On a complete space, the adjoint of `unitaryGenerator a b` is `-unitaryGenerator a b`. -/
@[simp]
theorem unitaryGenerator_adjoint [CompleteSpace H] (a b : H) :
    ContinuousLinearMap.adjoint (unitaryGenerator a b) = -unitaryGenerator a b :=
  (isAntiHermitian_iff_adjoint (unitaryGenerator a b)).mp (unitaryGenerator_isAntiHermitian a b)

/-- Additivity of `unitaryGenerator` in the first argument. -/
theorem unitaryGenerator_add_left (a₁ a₂ b : H) :
    unitaryGenerator (a₁ + a₂) b = unitaryGenerator a₁ b + unitaryGenerator a₂ b := by
  ext c
  simp only [unitaryGenerator_apply, add_apply, inner_add_left,
    add_smul, smul_add]
  abel

/-- Additivity of `unitaryGenerator` in the second argument. -/
theorem unitaryGenerator_add_right (a b₁ b₂ : H) :
    unitaryGenerator a (b₁ + b₂) = unitaryGenerator a b₁ + unitaryGenerator a b₂ := by
  ext c
  simp only [unitaryGenerator_apply, add_apply, inner_add_left,
    add_smul, smul_add]
  abel

/-- Real homogeneity of `unitaryGenerator` in the first argument. -/
theorem unitaryGenerator_smul_real_left (r : ℝ) (a b : H) :
    unitaryGenerator (r • a) b = r • unitaryGenerator a b := by
  ext c
  simp only [unitaryGenerator_apply, smul_apply, real_smul_vec,
    inner_smul_left, Complex.conj_ofReal, smul_sub, smul_smul, mul_comm (⟪b, c⟫_ℂ) (r : ℂ)]

/-- Real homogeneity of `unitaryGenerator` in the second argument. -/
theorem unitaryGenerator_smul_real_right (r : ℝ) (a b : H) :
    unitaryGenerator a (r • b) = r • unitaryGenerator a b := by
  ext c
  simp only [unitaryGenerator_apply, smul_apply, real_smul_vec,
    inner_smul_left, Complex.conj_ofReal, smul_sub, smul_smul, mul_comm (⟪a, c⟫_ℂ) (r : ℂ)]

/-- Antisymmetry `unitaryGenerator b a = -unitaryGenerator a b`. -/
theorem unitaryGenerator_antisymm (a b : H) :
    unitaryGenerator b a = -unitaryGenerator a b := by
  ext c; simp [neg_sub]

/-- Vanishing of `unitaryGenerator a a`. -/
@[simp]
theorem unitaryGenerator_self (a : H) : unitaryGenerator a a = 0 := by
  ext c; simp

/-- Vanishing of `unitaryGenerator 0 b`. -/
@[simp]
theorem unitaryGenerator_zero_left (b : H) : unitaryGenerator (0 : H) b = 0 := by
  ext c; simp

/-- Vanishing of `unitaryGenerator a 0`. -/
@[simp]
theorem unitaryGenerator_zero_right (a : H) : unitaryGenerator a (0 : H) = 0 := by
  ext c; simp

/-- Complex scalar adjunction across the two arguments of `unitaryGenerator`. -/
theorem unitaryGenerator_middle_conj_smul (α : ℂ) (a b : H) :
    unitaryGenerator (α • a) b = unitaryGenerator a (starRingEnd ℂ α • b) := by
  ext c
  simp only [unitaryGenerator_apply, inner_smul_left, starRingEnd_self_apply, smul_smul, mul_comm]

/-- Vanishing criterion: `unitaryGenerator a b = 0` iff `a = 0` or `b = k • a` for some `k : ℝ`. -/
theorem unitaryGenerator_eq_zero_iff (a b : H) :
    unitaryGenerator a b = 0 ↔ a = 0 ∨ ∃ k : ℝ, b = (k : ℂ) • a := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have haa : ⟪a, a⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr ha
      have hca := congrArg (fun T : H →L[ℂ] H ↦ T a) h
      simp only [unitaryGenerator_apply, zero_apply, sub_eq_zero] at hca
      let α : ℂ := ⟪b, a⟫_ℂ / ⟪a, a⟫_ℂ
      have hb : b = α • a := by
        simpa only [smul_smul, inv_mul_cancel₀ haa, one_smul, inv_mul_eq_div, α] using
          congrArg (fun x : H ↦ (⟪a, a⟫_ℂ)⁻¹ • x) hca
      have hself : unitaryGenerator a (α • a) a = 0 := by
        rw [← hb]; exact congrArg (fun T : H →L[ℂ] H ↦ T a) h
      simp only [unitaryGenerator_apply, inner_smul_left, smul_smul, ← sub_smul,
        smul_eq_zero, ha, or_false] at hself
      have hconj : α = starRingEnd ℂ α := by
        have : ⟪a, a⟫_ℂ * (α - starRingEnd ℂ α) = 0 := by linear_combination hself
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left haa)
      have him : α.im = 0 := Complex.conj_eq_iff_im.mp hconj.symm
      exact ⟨α.re, by rw [hb]; congr 1; exact Complex.ext rfl (by simp [him])⟩
  · rintro (rfl | ⟨k, rfl⟩)
    · exact unitaryGenerator_zero_left b
    · ext c
      simp only [unitaryGenerator_apply, inner_smul_left,
        Complex.conj_ofReal, smul_smul, mul_comm ⟪a, c⟫_ℂ (k : ℂ), sub_self, zero_apply]

/-- Derivation identity for the commutator of two elementary generators. -/
theorem unitaryGenerator_commutator (a b c d : H) :
    ⁅unitaryGenerator a b, unitaryGenerator c d⁆ =
      unitaryGenerator (unitaryGenerator a b c) d +
        unitaryGenerator c (unitaryGenerator a b d) := by
  have hflip : ∀ u x : H, ⟪u, unitaryGenerator a b x⟫_ℂ = -⟪unitaryGenerator a b u, x⟫_ℂ :=
    fun u x ↦ neg_eq_iff_eq_neg.mp (unitaryGenerator_isAntiHermitian a b u x).symm
  ext x
  rw [coe_unitaryLieSubalgebra_bracket, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    add_apply, unitaryGenerator_apply c d x, map_sub, map_smul, map_smul,
    unitaryGenerator_apply c d (unitaryGenerator a b x),
    unitaryGenerator_apply (unitaryGenerator a b c) d x,
    unitaryGenerator_apply c (unitaryGenerator a b d) x, hflip c x, hflip d x]
  simp only [neg_smul]
  abel

end UnitaryGenerators


section QuadraticInvariants

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The real inner-product metric component `g(a, b) = re ⟪a, b⟫_ℂ`. -/
def metricG (a b : H) : ℝ := Complex.re ⟪a, b⟫_ℂ

/-- Definitional formula for `metricG`. -/
theorem metricG_def (a b : H) : metricG a b = Complex.re ⟪a, b⟫_ℂ := by rw [metricG]

/-- On the diagonal, `metricG a a = ‖a‖ ^ 2`. -/
@[simp]
theorem metricG_self (a : H) : metricG a a = ‖a‖ ^ 2 := by
  rw [metricG]; simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) a).symm

/-- The real symplectic invariant `ω(a, b) = im ⟪b, a⟫_ℂ`. -/
def symplecticForm (a b : H) : ℝ := Complex.im ⟪b, a⟫_ℂ

/-- Definitional formula for `symplecticForm`. -/
theorem symplecticForm_def (a b : H) : symplecticForm a b = Complex.im ⟪b, a⟫_ℂ := by
  rw [symplecticForm]

/-- Alternating property `symplecticForm a a = 0`. -/
@[simp]
theorem symplecticForm_self (a : H) : symplecticForm a a = 0 := by
  rw [symplecticForm]; simpa using inner_self_im (𝕜 := ℂ) a

private lemma symplecticForm_eq_div_two_I (a b : H) :
    (symplecticForm a b : ℂ) = (⟪b, a⟫_ℂ - ⟪a, b⟫_ℂ) / (2 * Complex.I) := by
  have hre : (⟪b, a⟫_ℂ).re = (⟪a, b⟫_ℂ).re := by simpa using inner_re_symm (𝕜 := ℂ) b a
  have him : (⟪a, b⟫_ℂ).im = -(⟪b, a⟫_ℂ).im := by simpa using inner_im_symm (𝕜 := ℂ) a b
  apply Complex.ext
  · simp [symplecticForm, Complex.div_re, him]; ring
  · simp [Complex.div_im, hre]

private lemma inner_eq_metricG_sub_I_mul_symplecticForm (a b : H) :
    ⟪a, b⟫_ℂ = (metricG a b : ℂ) - Complex.I * (symplecticForm a b : ℂ) := by
  have him : (⟪a, b⟫_ℂ).im = -(⟪b, a⟫_ℂ).im := by simpa using inner_im_symm (𝕜 := ℂ) a b
  apply Complex.ext <;> simp [metricG, symplecticForm, him]

private lemma inner_eq_metricG_add_I_mul_symplecticForm (a b : H) :
    ⟪b, a⟫_ℂ = (metricG a b : ℂ) + Complex.I * (symplecticForm a b : ℂ) := by
  have hre : (⟪b, a⟫_ℂ).re = (⟪a, b⟫_ℂ).re := by simpa using inner_re_symm (𝕜 := ℂ) b a
  apply Complex.ext <;> simp [metricG, symplecticForm, hre]

/-- Squared Gram-type invariant `H(a, b)² = ‖a‖² ‖b‖² - ‖⟪a, b⟫_ℂ‖²`. -/
noncomputable def bigInnerSq (a b : H) : ℝ :=
  ‖a‖ ^ 2 * ‖b‖ ^ 2 - ‖⟪a, b⟫_ℂ‖ ^ 2

/-- Definitional formula for `bigInnerSq`. -/
theorem bigInnerSq_def (a b : H) :
    bigInnerSq a b = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ‖⟪a, b⟫_ℂ‖ ^ 2 := by
  rw [bigInnerSq]

/-- Vanishing of `bigInnerSq a a`. -/
@[simp]
theorem bigInnerSq_self (a : H) : bigInnerSq a a = 0 := by
  have h : ⟪a, a⟫_ℂ = ((‖a‖ ^ 2 : ℝ) : ℂ) := by simp
  rw [bigInnerSq, h, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; ring

private lemma bigInnerSq_eq_inner (a b : H) :
    (bigInnerSq a b : ℂ) = ⟪a, a⟫_ℂ * ⟪b, b⟫_ℂ - ⟪a, b⟫_ℂ * ⟪b, a⟫_ℂ := by
  have ha : ⟪a, a⟫_ℂ = ((‖a‖ ^ 2 : ℝ) : ℂ) := by simp
  have hb : ⟪b, b⟫_ℂ = ((‖b‖ ^ 2 : ℝ) : ℂ) := by simp
  rw [bigInnerSq, ha, hb, ← inner_conj_symm b a, Complex.mul_conj', norm_inner_symm]
  push_cast; ring

/-- Nonnegativity `0 ≤ bigInnerSq a b` from the Cauchy–Schwarz inequality. -/
theorem bigInnerSq_nonneg (a b : H) : 0 ≤ bigInnerSq a b := by
  rw [bigInnerSq, sub_nonneg]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) a b
  calc ‖⟪a, b⟫_ℂ‖ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by gcongr
    _ = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by ring

/-- Nonnegative Gram-type invariant `H(a, b) = √(‖a‖² ‖b‖² - ‖⟪a, b⟫_ℂ‖²)`. -/
noncomputable def bigInner (a b : H) : ℝ := Real.sqrt (bigInnerSq a b)

/-- Definitional formula for `bigInner`. -/
theorem bigInner_def (a b : H) : bigInner a b = Real.sqrt (bigInnerSq a b) := by rw [bigInner]

/-- Nonnegativity `0 ≤ bigInner a b`. -/
theorem bigInner_nonneg (a b : H) : 0 ≤ bigInner a b := by
  rw [bigInner]; exact Real.sqrt_nonneg _

/-- Squaring `bigInner a b` recovers `bigInnerSq a b`. -/
@[simp]
theorem bigInner_sq (a b : H) : bigInner a b ^ 2 = bigInnerSq a b := by
  rw [bigInner]; exact Real.sq_sqrt (bigInnerSq_nonneg a b)

/-- Vanishing of `bigInner a a`. -/
@[simp]
theorem bigInner_self (a : H) : bigInner a a = 0 := by simp [bigInner]

/-- Squared normalization invariant `G(a, b)² = H(a, b)² + ω(a, b)²`. -/
noncomputable def bigMetricSq (a b : H) : ℝ := bigInnerSq a b + symplecticForm a b ^ 2

/-- Definitional formula for `bigMetricSq`. -/
theorem bigMetricSq_def (a b : H) :
    bigMetricSq a b = bigInnerSq a b + symplecticForm a b ^ 2 := by
  rw [bigMetricSq]

/-- Nonnegativity `0 ≤ bigMetricSq a b`. -/
theorem bigMetricSq_nonneg (a b : H) : 0 ≤ bigMetricSq a b := by
  rw [bigMetricSq]; exact add_nonneg (bigInnerSq_nonneg a b) (sq_nonneg _)

/-- Nonnegative normalization invariant `G(a, b) = √(H(a, b)² + ω(a, b)²)`. -/
noncomputable def bigMetric (a b : H) : ℝ := Real.sqrt (bigMetricSq a b)

/-- Definitional formula for `bigMetric`. -/
theorem bigMetric_def (a b : H) : bigMetric a b = Real.sqrt (bigMetricSq a b) := by rw [bigMetric]

/-- Nonnegativity `0 ≤ bigMetric a b`. -/
theorem bigMetric_nonneg (a b : H) : 0 ≤ bigMetric a b := by
  rw [bigMetric]; exact Real.sqrt_nonneg _

/-- Squaring `bigMetric a b` recovers `bigMetricSq a b`. -/
@[simp]
theorem bigMetric_sq (a b : H) : bigMetric a b ^ 2 = bigMetricSq a b := by
  rw [bigMetric]; exact Real.sq_sqrt (bigMetricSq_nonneg a b)

end QuadraticInvariants

section PolynomialsAndProjectors

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Nonzero eigenvalue `λ₁(a, b) = -i(G(a, b) + ω(a, b))` of `unitaryGenerator a b`. -/
noncomputable def eigOne (a b : H) : ℂ :=
  -Complex.I * ((bigMetric a b : ℂ) + (symplecticForm a b : ℂ))

/-- Definitional formula for `eigOne`. -/
theorem eigOne_def (a b : H) :
    eigOne a b = -Complex.I * ((bigMetric a b : ℂ) + (symplecticForm a b : ℂ)) := by
  rw [eigOne]

/-- Nonzero eigenvalue `λ₂(a, b) = i(G(a, b) - ω(a, b))` of `unitaryGenerator a b`. -/
noncomputable def eigTwo (a b : H) : ℂ :=
  Complex.I * ((bigMetric a b : ℂ) - (symplecticForm a b : ℂ))

/-- Definitional formula for `eigTwo`. -/
theorem eigTwo_def (a b : H) :
    eigTwo a b = Complex.I * ((bigMetric a b : ℂ) - (symplecticForm a b : ℂ)) := by
  rw [eigTwo]

/-- Quadratic factor `X² + 2iωX + H²` of the annihilating polynomial of `unitaryGenerator a b`. -/
noncomputable def quadFactorPoly (a b : H) : ℂ[X] :=
  X ^ 2 + C (2 * Complex.I * (symplecticForm a b : ℂ)) * X + C (bigInnerSq a b : ℂ)

/-- Definitional formula for `quadFactorPoly`. -/
theorem quadFactorPoly_def (a b : H) :
    quadFactorPoly a b =
      X ^ 2 + C (2 * Complex.I * (symplecticForm a b : ℂ)) * X + C (bigInnerSq a b : ℂ) := by
  rw [quadFactorPoly]

/-- Cubic annihilating polynomial `X(X² + 2iωX + H²)` for `unitaryGenerator a b`. -/
noncomputable def annihilatingPoly (a b : H) : ℂ[X] := X * quadFactorPoly a b

/-- Definitional formula for `annihilatingPoly`. -/
theorem annihilatingPoly_def (a b : H) :
    annihilatingPoly a b = X * quadFactorPoly a b := by
  rw [annihilatingPoly]

/-- Linear factor `X + 2iω` in the collinear regime `H(a, b) = 0`. -/
noncomputable def edgeLinearPoly (a b : H) : ℂ[X] :=
  X + C (2 * Complex.I * (symplecticForm a b : ℂ))

/-- Definitional formula for `edgeLinearPoly`. -/
theorem edgeLinearPoly_def (a b : H) :
    edgeLinearPoly a b = X + C (2 * Complex.I * (symplecticForm a b : ℂ)) := by
  rw [edgeLinearPoly]

/-- Quadratic annihilating polynomial `X(X + 2iω)` in the collinear regime `H(a, b) = 0`. -/
noncomputable def edgeAnnihilatingPoly (a b : H) : ℂ[X] := X * edgeLinearPoly a b

/-- Definitional formula for `edgeAnnihilatingPoly`. -/
theorem edgeAnnihilatingPoly_def (a b : H) :
    edgeAnnihilatingPoly a b = X * edgeLinearPoly a b := by
  rw [edgeAnnihilatingPoly]

/-- Spectral projector onto the `0`-eigenspace in the non-collinear regime `H(a, b) ≠ 0`. -/
noncomputable def projZero (a b : H) : H →L[ℂ] H :=
  (eigOne a b * eigTwo a b)⁻¹ •
    ((unitaryGenerator a b - eigOne a b • ContinuousLinearMap.id ℂ H).comp
      (unitaryGenerator a b - eigTwo a b • ContinuousLinearMap.id ℂ H))

/-- Definitional formula for `projZero`. -/
theorem projZero_def (a b : H) :
    projZero a b = (eigOne a b * eigTwo a b)⁻¹ •
      ((unitaryGenerator a b - eigOne a b • ContinuousLinearMap.id ℂ H).comp
        (unitaryGenerator a b - eigTwo a b • ContinuousLinearMap.id ℂ H)) := by
  rw [projZero]

/-- Spectral projector onto the `λ₁`-eigenspace in the non-collinear regime `H(a, b) ≠ 0`. -/
noncomputable def projOne (a b : H) : H →L[ℂ] H :=
  (eigOne a b * (eigOne a b - eigTwo a b))⁻¹ •
    ((unitaryGenerator a b).comp
      (unitaryGenerator a b - eigTwo a b • ContinuousLinearMap.id ℂ H))

/-- Definitional formula for `projOne`. -/
theorem projOne_def (a b : H) :
    projOne a b = (eigOne a b * (eigOne a b - eigTwo a b))⁻¹ •
      ((unitaryGenerator a b).comp
        (unitaryGenerator a b - eigTwo a b • ContinuousLinearMap.id ℂ H)) := by
  rw [projOne]

/-- Spectral projector onto the `λ₂`-eigenspace in the non-collinear regime `H(a, b) ≠ 0`. -/
noncomputable def projTwo (a b : H) : H →L[ℂ] H :=
  (eigTwo a b * (eigTwo a b - eigOne a b))⁻¹ •
    ((unitaryGenerator a b).comp
      (unitaryGenerator a b - eigOne a b • ContinuousLinearMap.id ℂ H))

/-- Definitional formula for `projTwo`. -/
theorem projTwo_def (a b : H) :
    projTwo a b = (eigTwo a b * (eigTwo a b - eigOne a b))⁻¹ •
      ((unitaryGenerator a b).comp
        (unitaryGenerator a b - eigOne a b • ContinuousLinearMap.id ℂ H)) := by
  rw [projTwo]

/-- Spectral projector onto the `0`-eigenspace in the collinear regime
`H(a, b) = 0, unitaryGenerator a b ≠ 0`. -/
noncomputable def edgeProjZero (a b : H) : H →L[ℂ] H :=
  (2 * Complex.I * (symplecticForm a b : ℂ))⁻¹ •
    (unitaryGenerator a b + (2 * Complex.I * (symplecticForm a b : ℂ)) •
      ContinuousLinearMap.id ℂ H)

/-- Definitional formula for `edgeProjZero`. -/
theorem edgeProjZero_def (a b : H) :
    edgeProjZero a b = (2 * Complex.I * (symplecticForm a b : ℂ))⁻¹ •
      (unitaryGenerator a b + (2 * Complex.I * (symplecticForm a b : ℂ)) •
        ContinuousLinearMap.id ℂ H) := by
  rw [edgeProjZero]

/-- Spectral projector onto the `-2iω`-eigenspace in the collinear regime
`H(a, b) = 0, unitaryGenerator a b ≠ 0`. -/
noncomputable def edgeProjOne (a b : H) : H →L[ℂ] H :=
  (-2 * Complex.I * (symplecticForm a b : ℂ))⁻¹ • unitaryGenerator a b

/-- Definitional formula for `edgeProjOne`. -/
theorem edgeProjOne_def (a b : H) :
    edgeProjOne a b = (-2 * Complex.I * (symplecticForm a b : ℂ))⁻¹ • unitaryGenerator a b := by
  rw [edgeProjOne]

end PolynomialsAndProjectors


end InnerProductSpace
