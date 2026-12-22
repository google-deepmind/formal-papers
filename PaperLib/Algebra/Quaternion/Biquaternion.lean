module

public import PaperLib.Algebra.Quaternion.AxisAngle
public import Mathlib.Analysis.Quaternion
public import TauCeti.Algebra.Quaternion.BaseChange

/-!
# Complexified Quaternions (Biquaternions), Complex Semi-Norm, and Roots of `-1`

This module develops Hamilton's complexified quaternion algebra (biquaternions) `ℍ[ℂ]` over `ℝ`
and `ℂ`, connecting Porteous's Euclidean inner product and pure anticommutator calculus on `ℍ[ℝ]`
with the `ℝ`-linear real/imaginary decomposition `ℍ[ℂ] ≃ₗ[ℝ] ℍ[ℝ] × ℍ[ℝ]`, the scalar-extension
isomorphism `ℂ ⊗[ℝ] ℍ[ℝ] ≃ₐ[ℂ] ℍ[ℂ]` from `TauCeti`, componentwise complex conjugation
`complexConj`, the `ℂ`-valued quadratic semi-norm `Quaternion.normSq` (including null
biquaternions), and Sangwine's classification of biquaternion square roots of `-1`.

## Main declarations

* `Quaternion.inner_eq_re_mul_add`, `Quaternion.mul_star_add_mul_star`,
  `Quaternion.mul_add_mul_eq_neg_two_inner_of_re_eq_zero`,
  `Quaternion.inner_eq_zero_iff_mul_add_mul_eq_zero_of_re_eq_zero`,
  `Quaternion.inner_eq_zero_iff_mul_eq_neg_mul_of_re_eq_zero`,
  `Quaternion.IsPure.mul_add_mul_eq_neg_two_inner`,
  `Quaternion.IsPure.inner_eq_zero_iff_mul_add_mul_eq_zero`,
  `Quaternion.IsPure.inner_eq_zero_iff_mul_eq_neg_mul`: coordinate formula for the
  Euclidean inner product on `ℍ[ℝ]`, polarization of `p * star q + q * star p`, and pure
  quaternion anticommutator orthogonality criteria.
* `Quaternion.toComplex`, `Quaternion.realPart`, `Quaternion.imagPart`,
  `Quaternion.complexEquivProdReal`, `Quaternion.isPure_complex_iff`: canonical `ℝ`-algebra
  embedding `ℍ[ℝ] →ₐ[ℝ] ℍ[ℂ]`, `ℝ`-linear real and imaginary component projections
  `ℍ[ℂ] →ₗ[ℝ] ℍ[ℝ]`, and the `ℝ`-linear decomposition `ℍ[ℂ] ≃ₗ[ℝ] ℍ[ℝ] × ℍ[ℝ]`
  (`q = toComplex q.realPart + I • toComplex q.imagPart`).
* `Quaternion.baseChangeRealComplex`, `Quaternion.baseChangeRealComplex_symm_apply`: `ℂ`-algebra
  isomorphism `ℂ ⊗[ℝ] ℍ[ℝ] ≃ₐ[ℂ] ℍ[ℂ]` specializing `TauCeti.QuaternionAlgebra.baseChangeTwoParams`
  with explicit inverse `q ↦ 1 ⊗ₜ q.realPart + I ⊗ₜ q.imagPart`.
* `Quaternion.complexConj`: involutive `ℝ`-algebra automorphism `ℍ[ℂ] ≃ₐ[ℝ] ℍ[ℂ]` applying
  complex conjugation coordinatewise, commuting with quaternion `star` and carving out
  `Set.range toComplex` as its fixed-point locus.
* `Quaternion.realPart_mul`, `Quaternion.imagPart_mul`, `Quaternion.re_normSq_complex`,
  `Quaternion.im_normSq_complex`, `Quaternion.normSq_complex_eq_sub_add_two_inner_mul_I`,
  `Quaternion.normSq_complex_eq_zero_iff`, `Quaternion.normSq_complex_eq_one_iff`: real/imaginary
  product laws and decomposition of the `ℂ`-valued reduced norm `q.normSq` on `ℍ[ℂ]`.
* `Quaternion.pure_sq_eq_neg_one_complex_iff`, `Quaternion.isPureRootNegOne_complex_iff`,
  `Quaternion.sq_eq_neg_one_complex_iff`, `Quaternion.isRootNegOne_complex_iff`,
  `Quaternion.exists_ne_zero_normSq_complex_eq_zero`,
  `Quaternion.exists_nonreal_pure_sq_eq_neg_one_complex`: Sangwine's classification of pure and
  general square roots of `-1` in `ℍ[ℂ]`, together with explicit null and nonreal pure witnesses.
-/

public section

open scoped Quaternion RealInnerProductSpace TensorProduct

namespace Quaternion

/-! ### 1. Euclidean inner product and pure anticommutator identities on `ℍ[ℝ]` -/

section RealInner

/-- Coordinate expansion of the Euclidean inner product `⟪p, q⟫ = (p * star q).re` on `ℍ[ℝ]`. -/
theorem inner_eq_re_mul_add (p q : ℍ[ℝ]) :
    ⟪p, q⟫ = p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK := by
  simp only [inner_def, re_mul, re_star, imI_star, imJ_star, imK_star, mul_neg, sub_neg_eq_add]

/-- Polarization identity `p * star q + q * star p = 2 * ⟪p, q⟫` in `ℍ[ℝ]`. -/
theorem mul_star_add_mul_star (p q : ℍ[ℝ]) :
    p * star q + q * star p = ((2 * ⟪p, q⟫ : ℝ) : ℍ[ℝ]) := by
  calc
    p * star q + q * star p = p * star q + star (p * star q) := by simp
    _ = ((2 * ⟪p, q⟫ : ℝ) : ℍ[ℝ]) := by rw [self_add_star', inner_def]

/-- For pure real quaternions (`p.re = 0`, `q.re = 0`), the anticommutator `p * q + q * p` equals
`-2 * ⟪p, q⟫`. -/
theorem mul_add_mul_eq_neg_two_inner_of_re_eq_zero {p q : ℍ[ℝ]} (hp : p.re = 0) (hq : q.re = 0) :
    p * q + q * p = ((-2 * ⟪p, q⟫ : ℝ) : ℍ[ℝ]) := by
  have hp' : star p = -p := star_eq_neg.mpr hp
  have hq' : star q = -q := star_eq_neg.mpr hq
  have h := mul_star_add_mul_star p q
  rw [hq', hp', mul_neg, mul_neg, ← neg_add, neg_eq_iff_eq_neg, ← coe_neg] at h
  simpa only [neg_mul] using h

/-- Two pure real quaternions are Euclidean-orthogonal if and only if their anticommutator
vanishes. -/
theorem inner_eq_zero_iff_mul_add_mul_eq_zero_of_re_eq_zero {p q : ℍ[ℝ]}
    (hp : p.re = 0) (hq : q.re = 0) :
    ⟪p, q⟫ = 0 ↔ p * q + q * p = 0 := by
  rw [mul_add_mul_eq_neg_two_inner_of_re_eq_zero hp hq, ← coe_zero, coe_inj, mul_eq_zero]
  exact (or_iff_right (by norm_num : (-2 : ℝ) ≠ 0)).symm

/-- Two pure real quaternions are Euclidean-orthogonal if and only if they anticommute
(`p * q = -q * p`). -/
theorem inner_eq_zero_iff_mul_eq_neg_mul_of_re_eq_zero {p q : ℍ[ℝ]}
    (hp : p.re = 0) (hq : q.re = 0) :
    ⟪p, q⟫ = 0 ↔ p * q = -q * p := by
  rw [inner_eq_zero_iff_mul_add_mul_eq_zero_of_re_eq_zero hp hq, add_eq_zero_iff_eq_neg, neg_mul]

/-- Every real scalar quaternion `(c : ℍ[ℝ])` is orthogonal to every pure real quaternion. -/
theorem inner_coe_left_of_re_eq_zero (c : ℝ) {q : ℍ[ℝ]} (hq : q.re = 0) :
    ⟪(c : ℍ[ℝ]), q⟫ = 0 := by
  rw [inner_eq_re_mul_add, hq]
  simp

/-- Every pure real quaternion is orthogonal to every real scalar quaternion `(c : ℍ[ℝ])`. -/
theorem inner_coe_right_of_re_eq_zero {p : ℍ[ℝ]} (hp : p.re = 0) (c : ℝ) :
    ⟪p, (c : ℍ[ℝ])⟫ = 0 := by
  rw [real_inner_comm]
  exact inner_coe_left_of_re_eq_zero c hp

/-- For pure real quaternions `p, q : ℍ[ℝ]`, the anticommutator `p * q + q * p` equals
`-2 * ⟪p, q⟫`. -/
theorem IsPure.mul_add_mul_eq_neg_two_inner {p q : ℍ[ℝ]} (hp : p.IsPure) (hq : q.IsPure) :
    p * q + q * p = ((-2 * ⟪p, q⟫ : ℝ) : ℍ[ℝ]) :=
  mul_add_mul_eq_neg_two_inner_of_re_eq_zero hp.re_eq_zero hq.re_eq_zero

/-- Two pure real quaternions are Euclidean-orthogonal if and only if their anticommutator
vanishes. -/
theorem IsPure.inner_eq_zero_iff_mul_add_mul_eq_zero {p q : ℍ[ℝ]} (hp : p.IsPure)
    (hq : q.IsPure) : ⟪p, q⟫ = 0 ↔ p * q + q * p = 0 :=
  inner_eq_zero_iff_mul_add_mul_eq_zero_of_re_eq_zero hp.re_eq_zero hq.re_eq_zero

/-- Two pure real quaternions are Euclidean-orthogonal if and only if they anticommute
(`p * q = -q * p`). -/
theorem IsPure.inner_eq_zero_iff_mul_eq_neg_mul {p q : ℍ[ℝ]} (hp : p.IsPure) (hq : q.IsPure) :
    ⟪p, q⟫ = 0 ↔ p * q = -q * p :=
  inner_eq_zero_iff_mul_eq_neg_mul_of_re_eq_zero hp.re_eq_zero hq.re_eq_zero

/-- Every real scalar quaternion `(c : ℍ[ℝ])` is Euclidean-orthogonal to every pure real
quaternion. -/
theorem IsPure.inner_coe_left {q : ℍ[ℝ]} (hq : q.IsPure) (c : ℝ) : ⟪(c : ℍ[ℝ]), q⟫ = 0 :=
  inner_coe_left_of_re_eq_zero c hq.re_eq_zero

/-- Every pure real quaternion is Euclidean-orthogonal to every real scalar quaternion
`(c : ℍ[ℝ])`. -/
theorem IsPure.inner_coe_right {p : ℍ[ℝ]} (hp : p.IsPure) (c : ℝ) : ⟪p, (c : ℍ[ℝ])⟫ = 0 :=
  inner_coe_right_of_re_eq_zero hp.re_eq_zero c

end RealInner

/-! ### 2. Embedding `toComplex`, real/imaginary parts, base change, and `complexConj` -/

section Structure

/-- Canonical `ℝ`-algebra embedding `ℍ[ℝ] →ₐ[ℝ] ℍ[ℂ]` induced coordinatewise by `ℝ →+* ℂ`. -/
noncomputable def toComplex : ℍ[ℝ] →ₐ[ℝ] ℍ[ℂ] :=
  { mapRingHom (algebraMap ℝ ℂ) with
    commutes' r := by
      change mapRingHom (algebraMap ℝ ℂ) (r : ℍ[ℝ]) = _
      rw [IsScalarTower.algebraMap_apply ℝ ℂ ℍ[ℂ], algebraMap_def, mapRingHom_apply_coe] }

/-- Explicit description of `Quaternion.toComplex` via `Quaternion.mapRingHom (algebraMap ℝ ℂ)`. -/
theorem toComplex_def (q : ℍ[ℝ]) : toComplex q = mapRingHom (algebraMap ℝ ℂ) q := by rfl

/-- Scalar (`re`) coordinate of `Quaternion.toComplex q`. -/
@[simp, grind =]
theorem re_toComplex (q : ℍ[ℝ]) : (toComplex q).re = q.re := by rfl

/-- First imaginary (`imI`) coordinate of `Quaternion.toComplex q`. -/
@[simp, grind =]
theorem imI_toComplex (q : ℍ[ℝ]) : (toComplex q).imI = q.imI := by rfl

/-- Second imaginary (`imJ`) coordinate of `Quaternion.toComplex q`. -/
@[simp, grind =]
theorem imJ_toComplex (q : ℍ[ℝ]) : (toComplex q).imJ = q.imJ := by rfl

/-- Third imaginary (`imK`) coordinate of `Quaternion.toComplex q`. -/
@[simp, grind =]
theorem imK_toComplex (q : ℍ[ℝ]) : (toComplex q).imK = q.imK := by rfl

/-- Action of `Quaternion.toComplex` on an explicit coordinate constructor `⟨a₀, a₁, a₂, a₃⟩`. -/
@[simp, grind =]
theorem toComplex_mk (a₀ a₁ a₂ a₃ : ℝ) :
    toComplex ⟨a₀, a₁, a₂, a₃⟩ = ⟨a₀, a₁, a₂, a₃⟩ := by rfl

/-- Coordinatewise complexification `Quaternion.toComplex` commutes with quaternion `star`. -/
@[simp, grind =]
theorem toComplex_star (q : ℍ[ℝ]) : toComplex (star q) = star (toComplex q) :=
  mapRingHom_star (algebraMap ℝ ℂ) q

/-- Coordinatewise complexification `Quaternion.toComplex` commutes with `Quaternion.im`. -/
@[simp, grind =]
theorem im_toComplex (q : ℍ[ℝ]) : (toComplex q).im = toComplex q.im := by
  ext <;> simp

/-- The `ℂ`-valued `normSq` of `Quaternion.toComplex q` is `(q.normSq : ℂ)`. -/
@[simp, grind =]
theorem normSq_toComplex (q : ℍ[ℝ]) : (toComplex q).normSq = (q.normSq : ℂ) :=
  normSq_mapRingHom (algebraMap ℝ ℂ) q

/-- Embedding `Quaternion.toComplex` maps `(r : ℍ[ℝ])` to `((r : ℂ) : ℍ[ℂ])`. -/
@[simp, grind =]
theorem toComplex_coe (r : ℝ) : toComplex (r : ℍ[ℝ]) = ((r : ℂ) : ℍ[ℂ]) :=
  mapRingHom_apply_coe (algebraMap ℝ ℂ) r

/-- Coordinatewise complexification `Quaternion.toComplex` maps `basisI ℝ` to `basisI ℂ`. -/
@[simp, grind =]
theorem toComplex_basisI : toComplex (basisI ℝ) = basisI ℂ :=
  mapRingHom_basisI (algebraMap ℝ ℂ)

/-- Coordinatewise complexification `Quaternion.toComplex` maps `basisJ ℝ` to `basisJ ℂ`. -/
@[simp, grind =]
theorem toComplex_basisJ : toComplex (basisJ ℝ) = basisJ ℂ :=
  mapRingHom_basisJ (algebraMap ℝ ℂ)

/-- Coordinatewise complexification `Quaternion.toComplex` maps `basisK ℝ` to `basisK ℂ`. -/
@[simp, grind =]
theorem toComplex_basisK : toComplex (basisK ℝ) = basisK ℂ :=
  mapRingHom_basisK (algebraMap ℝ ℂ)

/-- The canonical embedding `Quaternion.toComplex : ℍ[ℝ] →ₐ[ℝ] ℍ[ℂ]` is injective. -/
theorem toComplex_injective : Function.Injective toComplex :=
  mapRingHom_injective Complex.ofReal_injective

/-- Equality of `Quaternion.toComplex` images is equivalent to equality in `ℍ[ℝ]`. -/
@[simp]
theorem toComplex_inj {p q : ℍ[ℝ]} : toComplex p = toComplex q ↔ p = q :=
  toComplex_injective.eq_iff

/-- `Quaternion.toComplex q` vanishes if and only if `q = 0`. -/
@[grind =]
theorem toComplex_eq_zero {q : ℍ[ℝ]} : toComplex q = 0 ↔ q = 0 :=
  map_eq_zero toComplex

/-- The canonical embedding `Quaternion.toComplex` preserves and reflects pure quaternions. -/
@[grind =]
theorem isPure_toComplex_iff {q : ℍ[ℝ]} : (toComplex q).IsPure ↔ q.IsPure := by
  rw [isPure_iff, isPure_iff, re_toComplex, Complex.ofReal_eq_zero]

/-- Coordinatewise complexification `Quaternion.toComplex` preserves pure quaternions. -/
theorem IsPure.toComplex {q : ℍ[ℝ]} (hq : q.IsPure) : (Quaternion.toComplex q).IsPure :=
  isPure_toComplex_iff.mpr hq

/-- Coordinatewise complexification `Quaternion.toComplex` preserves unit pure quaternions. -/
theorem IsUnitPure.toComplex {q : ℍ[ℝ]} (hq : q.IsUnitPure) :
    (Quaternion.toComplex q).IsUnitPure := by
  rw [toComplex_def]
  exact hq.mapRingHom (algebraMap ℝ ℂ)

/-- Coordinatewise complexification `Quaternion.toComplex` preserves square roots of `-1`. -/
theorem IsRootNegOne.toComplex {ξ : ℍ[ℝ]} (hξ : ξ.IsRootNegOne) :
    (Quaternion.toComplex ξ).IsRootNegOne := by
  rw [toComplex_def]
  exact hξ.mapRingHom (algebraMap ℝ ℂ)

/-- Coordinatewise complexification `Quaternion.toComplex` preserves pure square roots of `-1`. -/
theorem IsPureRootNegOne.toComplex {ξ : ℍ[ℝ]} (hξ : ξ.IsPureRootNegOne) :
    (Quaternion.toComplex ξ).IsPureRootNegOne := by
  rw [toComplex_def]
  exact hξ.mapRingHom (algebraMap ℝ ℂ)

/-- Every real unit pure quaternion embeds via `Quaternion.toComplex` as a pure square root of
`-1` in `ℍ[ℂ]`. -/
theorem IsUnitPure.isPureRootNegOne_toComplex {μ : ℍ[ℝ]} (hμ : μ.IsUnitPure) :
    (Quaternion.toComplex μ).IsPureRootNegOne :=
  hμ.isPureRootNegOne.toComplex

/-- For every real unit pure quaternion `μ : ℍ[ℝ]`, `-Quaternion.toComplex μ` is a pure square
root of `-1` in `ℍ[ℂ]`. -/
theorem IsUnitPure.isPureRootNegOne_neg_toComplex {μ : ℍ[ℝ]} (hμ : μ.IsUnitPure) :
    (-Quaternion.toComplex μ).IsPureRootNegOne :=
  hμ.isPureRootNegOne_toComplex.neg

/-- Bundled `ℝ`-linear real-part projection `ℍ[ℂ] →ₗ[ℝ] ℍ[ℝ]` taking `Complex.re` on each
quaternion coordinate. -/
def realPart : ℍ[ℂ] →ₗ[ℝ] ℍ[ℝ] where
  toFun q := ⟨q.re.re, q.imI.re, q.imJ.re, q.imK.re⟩
  map_add' p q := by ext <;> simp
  map_smul' r q := by ext <;> simp

/-- Bundled `ℝ`-linear imaginary-part projection `ℍ[ℂ] →ₗ[ℝ] ℍ[ℝ]` taking `Complex.im` on each
quaternion coordinate. -/
def imagPart : ℍ[ℂ] →ₗ[ℝ] ℍ[ℝ] where
  toFun q := ⟨q.re.im, q.imI.im, q.imJ.im, q.imK.im⟩
  map_add' p q := by ext <;> simp
  map_smul' r q := by ext <;> simp

/-- Coordinate formula for `Quaternion.realPart`. -/
theorem realPart_def (q : ℍ[ℂ]) : q.realPart = ⟨q.re.re, q.imI.re, q.imJ.re, q.imK.re⟩ := by rfl

/-- Coordinate formula for `Quaternion.imagPart`. -/
theorem imagPart_def (q : ℍ[ℂ]) : q.imagPart = ⟨q.re.im, q.imI.im, q.imJ.im, q.imK.im⟩ := by rfl

/-- Scalar (`re`) coordinate of `q.realPart`. -/
@[simp, grind =]
theorem re_realPart (q : ℍ[ℂ]) : q.realPart.re = q.re.re := by rfl

/-- First imaginary (`imI`) coordinate of `q.realPart`. -/
@[simp, grind =]
theorem imI_realPart (q : ℍ[ℂ]) : q.realPart.imI = q.imI.re := by rfl

/-- Second imaginary (`imJ`) coordinate of `q.realPart`. -/
@[simp, grind =]
theorem imJ_realPart (q : ℍ[ℂ]) : q.realPart.imJ = q.imJ.re := by rfl

/-- Third imaginary (`imK`) coordinate of `q.realPart`. -/
@[simp, grind =]
theorem imK_realPart (q : ℍ[ℂ]) : q.realPart.imK = q.imK.re := by rfl

/-- Scalar (`re`) coordinate of `q.imagPart`. -/
@[simp, grind =]
theorem re_imagPart (q : ℍ[ℂ]) : q.imagPart.re = q.re.im := by rfl

/-- First imaginary (`imI`) coordinate of `q.imagPart`. -/
@[simp, grind =]
theorem imI_imagPart (q : ℍ[ℂ]) : q.imagPart.imI = q.imI.im := by rfl

/-- Second imaginary (`imJ`) coordinate of `q.imagPart`. -/
@[simp, grind =]
theorem imJ_imagPart (q : ℍ[ℂ]) : q.imagPart.imJ = q.imJ.im := by rfl

/-- Third imaginary (`imK`) coordinate of `q.imagPart`. -/
@[simp, grind =]
theorem imK_imagPart (q : ℍ[ℂ]) : q.imagPart.imK = q.imK.im := by rfl

/-- Action of `Quaternion.realPart` on an explicit coordinate constructor `⟨z₀, z₁, z₂, z₃⟩`. -/
@[simp, grind =]
theorem realPart_mk (z₀ z₁ z₂ z₃ : ℂ) :
    realPart ⟨z₀, z₁, z₂, z₃⟩ = ⟨z₀.re, z₁.re, z₂.re, z₃.re⟩ := by rfl

/-- Action of `Quaternion.imagPart` on an explicit coordinate constructor `⟨z₀, z₁, z₂, z₃⟩`. -/
@[simp, grind =]
theorem imagPart_mk (z₀ z₁ z₂ z₃ : ℂ) :
    imagPart ⟨z₀, z₁, z₂, z₃⟩ = ⟨z₀.im, z₁.im, z₂.im, z₃.im⟩ := by rfl

/-- Projecting `Quaternion.toComplex q` onto its real quaternion part recovers `q`. -/
@[simp, grind =]
theorem realPart_toComplex (q : ℍ[ℝ]) : (toComplex q).realPart = q := by
  ext <;> simp

/-- An embedded real quaternion `Quaternion.toComplex q` has zero imaginary quaternion part. -/
@[simp, grind =]
theorem imagPart_toComplex (q : ℍ[ℝ]) : (toComplex q).imagPart = 0 := by
  ext <;> simp

/-- Real quaternion part of `Complex.I • q` in `ℍ[ℂ]`. -/
@[simp, grind =]
theorem realPart_I_smul (q : ℍ[ℂ]) : (Complex.I • q).realPart = -q.imagPart := by
  ext <;> simp

/-- Imaginary quaternion part of `Complex.I • q` in `ℍ[ℂ]`. -/
@[simp, grind =]
theorem imagPart_I_smul (q : ℍ[ℂ]) : (Complex.I • q).imagPart = q.realPart := by
  ext <;> simp

/-- Real-part projection `Quaternion.realPart` commutes with quaternion `star`. -/
@[simp, grind =]
theorem realPart_star (q : ℍ[ℂ]) : (star q).realPart = star q.realPart := by
  ext <;> simp

/-- Imaginary-part projection `Quaternion.imagPart` commutes with quaternion `star`. -/
@[simp, grind =]
theorem imagPart_star (q : ℍ[ℂ]) : (star q).imagPart = star q.imagPart := by
  ext <;> simp

/-- Real-part projection `Quaternion.realPart` commutes with `Quaternion.im`. -/
@[simp, grind =]
theorem realPart_im (q : ℍ[ℂ]) : q.im.realPart = q.realPart.im := by
  ext <;> simp

/-- Imaginary-part projection `Quaternion.imagPart` commutes with `Quaternion.im`. -/
@[simp, grind =]
theorem imagPart_im (q : ℍ[ℂ]) : q.im.imagPart = q.imagPart.im := by
  ext <;> simp

/-- Real quaternion part of `(1 : ℍ[ℂ])`. -/
@[simp, grind =]
theorem realPart_one : (1 : ℍ[ℂ]).realPart = 1 := by
  ext <;> simp

/-- Imaginary quaternion part of `(1 : ℍ[ℂ])`. -/
@[simp, grind =]
theorem imagPart_one : (1 : ℍ[ℂ]).imagPart = 0 := by
  ext <;> simp

/-- Real quaternion part of a complex scalar `(z : ℍ[ℂ])`. -/
@[simp, grind =]
theorem realPart_coe (z : ℂ) : realPart (z : ℍ[ℂ]) = (z.re : ℍ[ℝ]) := by
  ext <;> simp

/-- Imaginary quaternion part of a complex scalar `(z : ℍ[ℂ])`. -/
@[simp, grind =]
theorem imagPart_coe (z : ℂ) : imagPart (z : ℍ[ℂ]) = (z.im : ℍ[ℝ]) := by
  ext <;> simp

/-- Real quaternion part of `basisI ℂ`. -/
@[simp, grind =]
theorem realPart_basisI : (basisI ℂ).realPart = basisI ℝ := by
  ext <;> simp

/-- Real quaternion part of `basisJ ℂ`. -/
@[simp, grind =]
theorem realPart_basisJ : (basisJ ℂ).realPart = basisJ ℝ := by
  ext <;> simp

/-- Real quaternion part of `basisK ℂ`. -/
@[simp, grind =]
theorem realPart_basisK : (basisK ℂ).realPart = basisK ℝ := by
  ext <;> simp

/-- Imaginary quaternion part of `basisI ℂ`. -/
@[simp, grind =]
theorem imagPart_basisI : (basisI ℂ).imagPart = 0 := by
  ext <;> simp

/-- Imaginary quaternion part of `basisJ ℂ`. -/
@[simp, grind =]
theorem imagPart_basisJ : (basisJ ℂ).imagPart = 0 := by
  ext <;> simp

/-- Imaginary quaternion part of `basisK ℂ`. -/
@[simp, grind =]
theorem imagPart_basisK : (basisK ℂ).imagPart = 0 := by
  ext <;> simp

/-- Every biquaternion `q : ℍ[ℂ]` decomposes uniquely as
`toComplex q.realPart + Complex.I • toComplex q.imagPart`. -/
theorem eq_toComplex_realPart_add_I_smul_toComplex_imagPart (q : ℍ[ℂ]) :
    q = toComplex q.realPart + Complex.I • toComplex q.imagPart := by
  ext <;> apply Complex.ext <;> simp

/-- Canonical `ℝ`-linear equivalence `ℍ[ℂ] ≃ₗ[ℝ] ℍ[ℝ] × ℍ[ℝ]` sending `q` to
`(q.realPart, q.imagPart)`. -/
noncomputable def complexEquivProdReal : ℍ[ℂ] ≃ₗ[ℝ] ℍ[ℝ] × ℍ[ℝ] where
  toFun q := (q.realPart, q.imagPart)
  invFun p := toComplex p.1 + Complex.I • toComplex p.2
  left_inv q := (eq_toComplex_realPart_add_I_smul_toComplex_imagPart q).symm
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp
  map_smul' r q := by ext <;> simp

/-- Evaluation of `Quaternion.complexEquivProdReal` on `q : ℍ[ℂ]`. -/
@[simp, grind =]
theorem complexEquivProdReal_apply (q : ℍ[ℂ]) :
    complexEquivProdReal q = (q.realPart, q.imagPart) := by rfl

/-- Evaluation of `Quaternion.complexEquivProdReal.symm` on a pair `p : ℍ[ℝ] × ℍ[ℝ]`. -/
@[simp, grind =]
theorem complexEquivProdReal_symm_apply (p : ℍ[ℝ] × ℍ[ℝ]) :
    complexEquivProdReal.symm p = toComplex p.1 + Complex.I • toComplex p.2 := by rfl

/-- Two biquaternions are equal when their real and imaginary quaternion parts agree. -/
theorem ext_realPart_imagPart {p q : ℍ[ℂ]} (hr : p.realPart = q.realPart)
    (hi : p.imagPart = q.imagPart) : p = q :=
  complexEquivProdReal.injective (Prod.ext hr hi)

/-- A biquaternion `q : ℍ[ℂ]` is pure (`q.re = 0`) if and only if both `q.realPart` and
`q.imagPart` are pure in `ℍ[ℝ]`. -/
theorem re_eq_zero_complex_iff {q : ℍ[ℂ]} :
    q.re = 0 ↔ q.realPart.re = 0 ∧ q.imagPart.re = 0 := by
  rw [Complex.ext_iff]
  simp

/-- A biquaternion `q : ℍ[ℂ]` is pure if and only if both `q.realPart` and `q.imagPart` are pure
in `ℍ[ℝ]`. -/
theorem isPure_complex_iff {q : ℍ[ℂ]} :
    q.IsPure ↔ q.realPart.IsPure ∧ q.imagPart.IsPure := by
  rw [isPure_iff, isPure_iff, isPure_iff]
  exact re_eq_zero_complex_iff

private lemma algEquiv_cast_mk {t : ℂ} (h : t = -1) (a₀ a₁ a₂ a₃ : ℂ) :
    AlgEquiv.cast (R := ℂ) (A := fun s ↦ ℍ[ℂ, s, s]) h ⟨a₀, a₁, a₂, a₃⟩ = ⟨a₀, a₁, a₂, a₃⟩ := by
  subst h; rfl

/-- Canonical `ℂ`-algebra isomorphism `ℂ ⊗[ℝ] ℍ[ℝ] ≃ₐ[ℂ] ℍ[ℂ]` specializing
`TauCeti.QuaternionAlgebra.baseChangeTwoParams`. -/
noncomputable def baseChangeRealComplex : ℂ ⊗[ℝ] ℍ[ℝ] ≃ₐ[ℂ] ℍ[ℂ] :=
  (TauCeti.QuaternionAlgebra.baseChangeTwoParams ℝ ℂ (-1) (-1)).trans
    (AlgEquiv.cast (A := fun t ↦ ℍ[ℂ, t, t]) (by simp))

/-- Explicit definition of `Quaternion.baseChangeRealComplex` via
`TauCeti.QuaternionAlgebra.baseChangeTwoParams`. -/
theorem baseChangeRealComplex_def :
    baseChangeRealComplex =
      (TauCeti.QuaternionAlgebra.baseChangeTwoParams ℝ ℂ (-1) (-1)).trans
        (AlgEquiv.cast (A := fun t ↦ ℍ[ℂ, t, t]) (by simp)) := by rfl

/-- Action of `Quaternion.baseChangeRealComplex` on a pure tensor `z ⊗ₜ[ℝ] q`. -/
@[simp]
theorem baseChangeRealComplex_tmul (z : ℂ) (q : ℍ[ℝ]) :
    baseChangeRealComplex (z ⊗ₜ[ℝ] q) = z • toComplex q := by
  rw [baseChangeRealComplex_def, AlgEquiv.trans_apply,
    TauCeti.QuaternionAlgebra.baseChangeTwoParams_tmul, map_smul, algEquiv_cast_mk]
  ext <;> rfl

/-- Explicit inverse formula for `Quaternion.baseChangeRealComplex`: every biquaternion `q : ℍ[ℂ]`
maps to `1 ⊗ₜ[ℝ] q.realPart + Complex.I ⊗ₜ[ℝ] q.imagPart` in `ℂ ⊗[ℝ] ℍ[ℝ]`. -/
@[simp]
theorem baseChangeRealComplex_symm_apply (q : ℍ[ℂ]) :
    baseChangeRealComplex.symm q = 1 ⊗ₜ[ℝ] q.realPart + Complex.I ⊗ₜ[ℝ] q.imagPart := by
  apply baseChangeRealComplex.injective
  rw [baseChangeRealComplex.apply_symm_apply, map_add, baseChangeRealComplex_tmul,
    baseChangeRealComplex_tmul, one_smul]
  exact eq_toComplex_realPart_add_I_smul_toComplex_imagPart q

/-- Inverse of `Quaternion.baseChangeRealComplex` on embedded real quaternions `toComplex q`. -/
theorem baseChangeRealComplex_symm_toComplex (q : ℍ[ℝ]) :
    baseChangeRealComplex.symm (toComplex q) = 1 ⊗ₜ[ℝ] q := by
  simp

/-- Involutive `ℝ`-algebra automorphism `ℍ[ℂ] ≃ₐ[ℝ] ℍ[ℂ]` applying complex conjugation
`star : ℂ → ℂ` coordinatewise via `Complex.conjAe`. -/
noncomputable def complexConj : ℍ[ℂ] ≃ₐ[ℝ] ℍ[ℂ] :=
  { mapRingEquiv Complex.conjAe.toRingEquiv with
    map_smul' r q := by
      ext <;> exact Complex.conjAe.map_smul' r _ }

/-- Coordinate formula for `Quaternion.complexConj`. -/
theorem complexConj_def (q : ℍ[ℂ]) :
    complexConj q = ⟨star q.re, star q.imI, star q.imJ, star q.imK⟩ := by rfl

/-- Scalar (`re`) coordinate of `Quaternion.complexConj q`. -/
@[simp, grind =]
theorem re_complexConj (q : ℍ[ℂ]) : (complexConj q).re = star q.re := by rfl

/-- First imaginary (`imI`) coordinate of `Quaternion.complexConj q`. -/
@[simp, grind =]
theorem imI_complexConj (q : ℍ[ℂ]) : (complexConj q).imI = star q.imI := by rfl

/-- Second imaginary (`imJ`) coordinate of `Quaternion.complexConj q`. -/
@[simp, grind =]
theorem imJ_complexConj (q : ℍ[ℂ]) : (complexConj q).imJ = star q.imJ := by rfl

/-- Third imaginary (`imK`) coordinate of `Quaternion.complexConj q`. -/
@[simp, grind =]
theorem imK_complexConj (q : ℍ[ℂ]) : (complexConj q).imK = star q.imK := by rfl

/-- Action of `Quaternion.complexConj` on an explicit coordinate constructor `⟨z₀, z₁, z₂, z₃⟩`. -/
@[simp, grind =]
theorem complexConj_mk (z₀ z₁ z₂ z₃ : ℂ) :
    complexConj ⟨z₀, z₁, z₂, z₃⟩ = ⟨star z₀, star z₁, star z₂, star z₃⟩ := by rfl

/-- Coordinatewise complex conjugation `Quaternion.complexConj` is involutive on `ℍ[ℂ]`. -/
@[simp]
theorem complexConj_complexConj (q : ℍ[ℂ]) : complexConj (complexConj q) = q := by
  ext <;> simp

/-- The inverse of the `ℝ`-algebra equivalence `Quaternion.complexConj` is itself. -/
@[simp]
theorem complexConj_symm : complexConj.symm = complexConj :=
  AlgEquiv.ext fun q ↦ complexConj.injective (by simp [complexConj_complexConj])

/-- Complex conjugation `Quaternion.complexConj` commutes with quaternion conjugation `star`. -/
theorem complexConj_star (q : ℍ[ℂ]) : complexConj (star q) = star (complexConj q) := by
  ext <;> simp

/-- Coordinatewise complex conjugation `Quaternion.complexConj` fixes `Quaternion.toComplex q`. -/
@[simp]
theorem complexConj_toComplex (q : ℍ[ℝ]) : complexConj (toComplex q) = toComplex q := by
  ext <;> simp

/-- Coordinatewise complex conjugation `Quaternion.complexConj` preserves `Quaternion.realPart`. -/
@[simp]
theorem realPart_complexConj (q : ℍ[ℂ]) : (complexConj q).realPart = q.realPart := by
  ext <;> simp

/-- Coordinatewise complex conjugation `Quaternion.complexConj` negates `Quaternion.imagPart`. -/
@[simp]
theorem imagPart_complexConj (q : ℍ[ℂ]) : (complexConj q).imagPart = -q.imagPart := by
  ext <;> simp

/-- Action of `Quaternion.complexConj` in terms of `realPart` and `imagPart`: it negates the
`Complex.I`-component while fixing `realPart`. -/
theorem complexConj_eq_toComplex_realPart_sub_I_smul_toComplex_imagPart (q : ℍ[ℂ]) :
    complexConj q = toComplex q.realPart - Complex.I • toComplex q.imagPart := by
  calc
    complexConj q =
        toComplex (complexConj q).realPart + Complex.I • toComplex (complexConj q).imagPart :=
      eq_toComplex_realPart_add_I_smul_toComplex_imagPart (complexConj q)
    _ = toComplex q.realPart - Complex.I • toComplex q.imagPart := by
      rw [realPart_complexConj, imagPart_complexConj, map_neg, smul_neg, sub_eq_add_neg]

/-- Action of quaternion conjugation `star` on `ℍ[ℂ]` in terms of `realPart` and `imagPart`. -/
theorem star_eq_toComplex_star_realPart_add_I_smul_toComplex_star_imagPart (q : ℍ[ℂ]) :
    star q = toComplex (star q.realPart) + Complex.I • toComplex (star q.imagPart) := by
  calc
    star q = toComplex (star q).realPart + Complex.I • toComplex (star q).imagPart :=
      eq_toComplex_realPart_add_I_smul_toComplex_imagPart (star q)
    _ = toComplex (star q.realPart) + Complex.I • toComplex (star q.imagPart) := by
      rw [realPart_star, imagPart_star]

/-- The fixed-point locus of `Quaternion.complexConj` on `ℍ[ℂ]` is `Set.range toComplex`. -/
theorem complexConj_eq_self_iff_mem_range_toComplex {q : ℍ[ℂ]} :
    complexConj q = q ↔ q ∈ Set.range toComplex := by
  constructor
  · intro h
    have hneg : -q.imagPart = q.imagPart := by
      simpa only [imagPart_complexConj] using congrArg imagPart h
    have htwo : (2 : ℝ) • q.imagPart = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.mp hneg
    have him : q.imagPart = 0 := (smul_eq_zero.mp htwo).resolve_left two_ne_zero
    refine ⟨q.realPart, ?_⟩
    have hq := eq_toComplex_realPart_add_I_smul_toComplex_imagPart q
    rw [him, map_zero, smul_zero, add_zero] at hq
    exact hq.symm
  · rintro ⟨p, rfl⟩
    exact complexConj_toComplex p

end Structure

/-! ### 3. Products, squares, complex semi-norm (`normSq`), and Sangwine's classification -/

section NormAndRoots

private lemma mul_eq_toComplex_realPart_imagPart (p q : ℍ[ℂ]) :
    p * q = toComplex (p.realPart * q.realPart - p.imagPart * q.imagPart) +
      Complex.I • toComplex (p.realPart * q.imagPart + p.imagPart * q.realPart) := by
  conv_lhs =>
    rw [eq_toComplex_realPart_add_I_smul_toComplex_imagPart p,
      eq_toComplex_realPart_add_I_smul_toComplex_imagPart q]
  simp only [add_mul, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
    Complex.I_mul_I, neg_one_smul, map_sub, map_add, map_mul, smul_add]
  abel

/-- Real quaternion part of a biquaternion product `p * q` in `ℍ[ℂ]`. -/
@[simp]
theorem realPart_mul (p q : ℍ[ℂ]) :
    (p * q).realPart = p.realPart * q.realPart - p.imagPart * q.imagPart := by
  rw [mul_eq_toComplex_realPart_imagPart, map_add, realPart_toComplex, realPart_I_smul,
    imagPart_toComplex, neg_zero, add_zero]

/-- Imaginary quaternion part of a biquaternion product `p * q` in `ℍ[ℂ]`. -/
@[simp]
theorem imagPart_mul (p q : ℍ[ℂ]) :
    (p * q).imagPart = p.realPart * q.imagPart + p.imagPart * q.realPart := by
  rw [mul_eq_toComplex_realPart_imagPart, map_add, imagPart_toComplex, imagPart_I_smul,
    realPart_toComplex, zero_add]

/-- Expansion of `q * star q` in `ℍ[ℂ]` into its real and `Complex.I`-imaginary quaternion
components. -/
theorem self_mul_star_eq_toComplex_realPart_imagPart (q : ℍ[ℂ]) :
    q * star q = toComplex (q.realPart * star q.realPart - q.imagPart * star q.imagPart) +
      Complex.I • toComplex (q.realPart * star q.imagPart + q.imagPart * star q.realPart) := by
  conv_lhs => rw [eq_toComplex_realPart_add_I_smul_toComplex_imagPart (q * star q)]
  rw [realPart_mul, imagPart_mul, realPart_star, imagPart_star]

/-- The real part of the `ℂ`-valued reduced norm `q.normSq` on `ℍ[ℂ]` is the Lorentzian difference
`q.realPart.normSq - q.imagPart.normSq`. -/
theorem re_normSq_complex (q : ℍ[ℂ]) :
    (q.normSq).re = q.realPart.normSq - q.imagPart.normSq := by
  rw [normSq_def, self_mul_star_eq_toComplex_realPart_imagPart, self_mul_star, self_mul_star,
    mul_star_add_mul_star]
  simp

/-- The imaginary part of the `ℂ`-valued reduced norm `q.normSq` on `ℍ[ℂ]` equals
`2 * ⟪q.realPart, q.imagPart⟫`. -/
theorem im_normSq_complex (q : ℍ[ℂ]) :
    (q.normSq).im = 2 * ⟪q.realPart, q.imagPart⟫ := by
  rw [normSq_def, self_mul_star_eq_toComplex_realPart_imagPart, self_mul_star, self_mul_star,
    mul_star_add_mul_star]
  simp

/-- Porteous's decomposition of the `ℂ`-valued reduced norm `q.normSq` on `ℍ[ℂ]` in terms of the
Euclidean norms and inner product of `q.realPart` and `q.imagPart`. -/
theorem normSq_complex_eq_sub_add_two_inner_mul_I (q : ℍ[ℂ]) :
    q.normSq = ((q.realPart.normSq - q.imagPart.normSq : ℝ) : ℂ) +
      ((2 * ⟪q.realPart, q.imagPart⟫ : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [re_normSq_complex, im_normSq_complex]

/-- Characterization of null biquaternions (`q.normSq = 0`): `q.realPart` and `q.imagPart` have
equal Euclidean norm and are orthogonal in `ℍ[ℝ]`. -/
theorem normSq_complex_eq_zero_iff (q : ℍ[ℂ]) :
    q.normSq = 0 ↔ q.realPart.normSq = q.imagPart.normSq ∧ ⟪q.realPart, q.imagPart⟫ = 0 := by
  rw [Complex.ext_iff, re_normSq_complex, im_normSq_complex, Complex.zero_re, Complex.zero_im,
    sub_eq_zero, mul_eq_zero, or_iff_right two_ne_zero]

/-- Characterization of unit-semi-norm biquaternions (`q.normSq = 1`): `q.realPart` and
`q.imagPart` satisfy `q.realPart.normSq - q.imagPart.normSq = 1` and are orthogonal in `ℍ[ℝ]`. -/
theorem normSq_complex_eq_one_iff (q : ℍ[ℂ]) :
    q.normSq = 1 ↔ q.realPart.normSq - q.imagPart.normSq = 1 ∧ ⟪q.realPart, q.imagPart⟫ = 0 := by
  rw [Complex.ext_iff, re_normSq_complex, im_normSq_complex, Complex.one_re, Complex.one_im,
    mul_eq_zero, or_iff_right two_ne_zero]

/-- Real part of the square of a biquaternion: `(q ^ 2).realPart = q.realPart ^ 2 - q.imagPart ^ 2`.
-/
theorem realPart_sq (q : ℍ[ℂ]) : (q ^ 2).realPart = q.realPart ^ 2 - q.imagPart ^ 2 := by
  simp only [sq, realPart_mul]

/-- Imaginary part of the square of a biquaternion: `(q ^ 2).imagPart` is the anticommutator
`q.realPart * q.imagPart + q.imagPart * q.realPart`. -/
theorem imagPart_sq (q : ℍ[ℂ]) :
    (q ^ 2).imagPart = q.realPart * q.imagPart + q.imagPart * q.realPart := by
  simp only [sq, imagPart_mul]

/-- Decomposition of `q ^ 2` in `ℍ[ℂ]` into its real and `Complex.I`-imaginary quaternion parts. -/
theorem sq_eq_toComplex_realPart_imagPart (q : ℍ[ℂ]) :
    q ^ 2 = toComplex (q.realPart ^ 2 - q.imagPart ^ 2) +
      Complex.I • toComplex (q.realPart * q.imagPart + q.imagPart * q.realPart) := by
  conv_lhs => rw [eq_toComplex_realPart_add_I_smul_toComplex_imagPart (q ^ 2)]
  rw [realPart_sq, imagPart_sq]

/-- Sangwine's criterion for pure biquaternion square roots of `-1`: a biquaternion `ξ : ℍ[ℂ]` is
pure with `ξ ^ 2 = -1` if and only if `ξ.re = 0`, `ξ.realPart.normSq - ξ.imagPart.normSq = 1`,
and `⟪ξ.realPart, ξ.imagPart⟫ = 0`. -/
theorem pure_sq_eq_neg_one_complex_iff {ξ : ℍ[ℂ]} :
    (ξ.re = 0 ∧ ξ ^ 2 = -1) ↔
      ξ.re = 0 ∧ ξ.realPart.normSq - ξ.imagPart.normSq = 1 ∧ ⟪ξ.realPart, ξ.imagPart⟫ = 0 := by
  refine and_congr_right fun hre ↦ ?_
  have him : ξ.im = ξ := by rw [← sub_re_self, hre, coe_zero, sub_zero]
  have hsq : ξ ^ 2 = -(ξ.normSq : ℍ[ℂ]) := by simpa only [him] using im_sq ξ
  rw [hsq, ← coe_one, neg_inj, coe_inj, normSq_complex_eq_one_iff]

/-- Sangwine's complete classification of square roots of `-1` in `ℍ[ℂ]`: either `ξ = ±Complex.I`
(central scalar roots) or `ξ` is a pure biquaternion satisfying
`ξ.realPart.normSq - ξ.imagPart.normSq = 1` and `⟪ξ.realPart, ξ.imagPart⟫ = 0`. -/
theorem sq_eq_neg_one_complex_iff {ξ : ℍ[ℂ]} :
    ξ ^ 2 = -1 ↔
      ξ = (Complex.I : ℍ[ℂ]) ∨ ξ = -(Complex.I : ℍ[ℂ]) ∨
        (ξ.re = 0 ∧ ξ.realPart.normSq - ξ.imagPart.normSq = 1 ∧
          ⟪ξ.realPart, ξ.imagPart⟫ = 0) := by
  rw [← isRootNegOne_iff, isRootNegOne_iff_eq_coe_or_neg_coe_or_isPureRootNegOne Complex.I_sq,
    isPureRootNegOne_iff, pure_sq_eq_neg_one_complex_iff]

/-- Sangwine's classification of pure biquaternion square roots of `-1`: a biquaternion
`ξ : ℍ[ℂ]` is a pure square root of `-1` if and only if `ξ.realPart` and `ξ.imagPart` are pure
in `ℍ[ℝ]`, `ξ.realPart.normSq - ξ.imagPart.normSq = 1`, and `⟪ξ.realPart, ξ.imagPart⟫ = 0`. -/
theorem isPureRootNegOne_complex_iff {ξ : ℍ[ℂ]} :
    ξ.IsPureRootNegOne ↔
      ξ.realPart.IsPure ∧ ξ.imagPart.IsPure ∧
        ξ.realPart.normSq - ξ.imagPart.normSq = 1 ∧ ⟪ξ.realPart, ξ.imagPart⟫ = 0 := by
  rw [isPureRootNegOne_iff, pure_sq_eq_neg_one_complex_iff, ← isPure_iff, isPure_complex_iff,
    and_assoc]

/-- A pure biquaternion `ξ : ℍ[ℂ]` is a pure square root of `-1` if and only if
`ξ.realPart.normSq - ξ.imagPart.normSq = 1` and `⟪ξ.realPart, ξ.imagPart⟫ = 0`. -/
theorem IsPure.isPureRootNegOne_complex_iff {ξ : ℍ[ℂ]} (hξ : ξ.IsPure) :
    ξ.IsPureRootNegOne ↔
      ξ.realPart.normSq - ξ.imagPart.normSq = 1 ∧ ⟪ξ.realPart, ξ.imagPart⟫ = 0 := by
  rw [hξ.isPureRootNegOne_iff_normSq_eq_one, normSq_complex_eq_one_iff]

/-- The central imaginary scalar `(Complex.I : ℍ[ℂ])` is a square root of `-1` in `ℍ[ℂ]`. -/
theorem isRootNegOne_coe_I : IsRootNegOne ((Complex.I : ℂ) : ℍ[ℂ]) := by
  rw [isRootNegOne_iff, ← coe_pow, Complex.I_sq, coe_neg, coe_one]

/-- The negated central imaginary scalar `-(Complex.I : ℍ[ℂ])` is a square root of `-1` in
`ℍ[ℂ]`. -/
theorem isRootNegOne_neg_coe_I : IsRootNegOne (-((Complex.I : ℂ) : ℍ[ℂ])) :=
  isRootNegOne_coe_I.neg

/-- Sangwine's full classification of square roots of `-1` in `ℍ[ℂ]`: an element `ξ : ℍ[ℂ]`
satisfies `ξ.IsRootNegOne` if and only if `ξ = (Complex.I : ℍ[ℂ])`, `ξ = -(Complex.I : ℍ[ℂ])`,
or `ξ` is a pure square root of `-1`. -/
theorem isRootNegOne_complex_iff {ξ : ℍ[ℂ]} :
    ξ.IsRootNegOne ↔
      ξ = (Complex.I : ℍ[ℂ]) ∨ ξ = -(Complex.I : ℍ[ℂ]) ∨ ξ.IsPureRootNegOne :=
  isRootNegOne_iff_eq_coe_or_neg_coe_or_isPureRootNegOne Complex.I_sq

/-- Non-vacuity witness: `⟨0, 1, Complex.I, 0⟩` is a nonzero null biquaternion (`normSq = 0`),
demonstrating that `ℍ[ℂ]` has nontrivial zero divisors of the reduced norm. -/
theorem exists_ne_zero_normSq_complex_eq_zero : ∃ q : ℍ[ℂ], q ≠ 0 ∧ q.normSq = 0 := by
  refine ⟨⟨0, 1, Complex.I, 0⟩, fun h ↦ one_ne_zero (congrArg QuaternionAlgebra.imI h), ?_⟩
  rw [normSq_def']
  simp

/-- Non-vacuity witness: `⟨0, Real.sqrt 2, Complex.I, 0⟩` is a pure biquaternion square root of
`-1` with nonzero imaginary part (`imagPart ≠ 0`), lying outside the real quaternion sphere. -/
theorem exists_nonreal_pure_sq_eq_neg_one_complex :
    ∃ ξ : ℍ[ℂ], ξ.re = 0 ∧ ξ ^ 2 = -1 ∧ ξ.imagPart ≠ 0 := by
  refine ⟨⟨0, (Real.sqrt 2 : ℂ), Complex.I, 0⟩, rfl, ?_, ?_⟩
  · refine (pure_sq_eq_neg_one_complex_iff.mpr ⟨rfl, ?_, ?_⟩).2
    · simp [normSq_def', Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · rw [inner_eq_re_mul_add]
      simp
  · intro h
    exact one_ne_zero (α := ℝ) (by simpa using congrArg QuaternionAlgebra.imJ h)

end NormAndRoots

end Quaternion
