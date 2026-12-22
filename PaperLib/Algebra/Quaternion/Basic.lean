module

public import TauCeti.Algebra.Quaternion.AlgEquiv
public import TauCeti.Algebra.Quaternion.BaseChange

import TauCeti.Algebra.Quaternion.SpecialLinear

/-!
# Reduced trace, Cayley–Hamilton identity, and multiplication determinants on quaternions

This module develops characteristic-free properties of the reduced trace
(`QuaternionAlgebra.reducedTrace` from `TauCeti.Algebra.Quaternion.ReducedTrace`), quadratic
Cayley–Hamilton identity, reduced characteristic polynomial, matrix splitting invariance, minimal
polynomial dichotomy, multiplication determinants, explicit norm-unit inversion, and
non-zero-divisor characterization for general quaternion algebras `ℍ[R,c₁,c₂,c₃]` over a
commutative ring `R`, building directly on `Mathlib.Algebra.Quaternion` and
`TauCeti.Algebra.Quaternion`.

## Main declarations

* `QuaternionAlgebra.reducedTrace_def`, `QuaternionAlgebra.reducedTrace_mk`,
  `QuaternionAlgebra.reducedTrace_zero_middle`: coordinate and linear-combination formulas for
  `QuaternionAlgebra.reducedTrace`.
* `QuaternionAlgebra.starLinearEquiv`: quaternion conjugation as a self-inverse `R`-linear
  equivalence `ℍ[R,c₁,c₂,c₃] ≃ₗ[R] ℍ[R,c₁,c₂,c₃]` intertwining `LinearMap.mulRight` and
  `LinearMap.mulLeft`, together with `QuaternionAlgebra.star_eq_neg_of_re_eq_zero` on `ℍ[R,a,b]`.
* `QuaternionAlgebra.re_mul_comm`, `QuaternionAlgebra.reducedTrace_commutator`,
  `QuaternionAlgebra.reducedTrace_mul_cycle`: scalar-part symmetry on `ℍ[R,a,b]`, vanishing on
  commutators, and cyclic invariance of `reducedTrace`.
* `QuaternionAlgebra.polar_normForm_eq_reducedTrace_mul_star`,
  `QuaternionAlgebra.polar_normForm_eq_reducedTrace_star_mul`: identification of the polar bilinear
  form of `QuaternionAlgebra.normForm` with `reducedTrace` of `x * star y` and `star x * y`.
* `QuaternionAlgebra.trace_mul`, `QuaternionAlgebra.trace_lmul`,
  `QuaternionAlgebra.trace_mulRight`: multiplication endomorphisms have module trace
  `2 * reducedTrace c₁ c₂ c₃ x`.
* `QuaternionAlgebra.reducedCharpoly`: monic degree-`2` reduced characteristic polynomial
  `X ^ 2 - C (reducedTrace c₁ c₂ c₃ x) * X + C (normForm c₁ c₂ c₃ x)`.
* `QuaternionAlgebra.sq_sub_reducedTrace_smul_add_normForm`,
  `QuaternionAlgebra.aeval_self_reducedCharpoly`,
  `QuaternionAlgebra.isIntegral_quaternionAlgebra`,
  `QuaternionAlgebra.instAlgebraIsIntegral`: characteristic-free quadratic Cayley–Hamilton identity
  and `Algebra.IsIntegral` structure of `ℍ[R,c₁,c₂,c₃]` over `R`.
* `QuaternionAlgebra.trace_algEquiv_matrix`, `QuaternionAlgebra.charpoly_algEquiv_matrix`:
  characteristic-free invariance of matrix trace and characteristic polynomial under any splitting
  `ℍ[R,c₁,c₂,c₃] ≃ₐ[R] M₂(R)`.
* `QuaternionAlgebra.minpoly_coe`, `QuaternionAlgebra.minpoly_eq_reducedCharpoly_iff`,
  `QuaternionAlgebra.minpoly_natDegree_eq_two_iff`: minimal polynomial dichotomy over fields.
* `QuaternionAlgebra.det_mulLeft`, `QuaternionAlgebra.det_mulRight`,
  `Algebra.norm_quaternionAlgebra_apply`: determinants of left and right multiplication and the
  `R`-algebra norm equal `normForm c₁ c₂ c₃ x ^ 2`.
* `QuaternionAlgebra.unitOfNormUnit`, `QuaternionAlgebra.mem_nonZeroDivisors_iff`: explicit unit
  construction from a norm unit and characterization of non-zero-divisors via `normForm`.
-/

public section

open Polynomial
open scoped Quaternion

namespace QuaternionAlgebra

section CommRing

variable {R : Type*} [CommRing R]

/-! ### 1. Reduced trace formulas and linear conjugation -/

/-- Decomposition of `QuaternionAlgebra.reducedTrace` as a linear combination of the coordinate
projections `reₗ` and `imIₗ`. -/
theorem reducedTrace_def (c₁ c₂ c₃ : R) :
    reducedTrace c₁ c₂ c₃ = (2 : R) • reₗ c₁ c₂ c₃ + c₂ • imIₗ c₁ c₂ c₃ := by
  ext x
  simp [reducedTrace_apply]

/-- Action of `QuaternionAlgebra.reducedTrace` on an explicit coordinate tuple `⟨w, x, y, z⟩`. -/
@[grind =]
theorem reducedTrace_mk (c₁ c₂ c₃ w x y z : R) :
    reducedTrace c₁ c₂ c₃ ⟨w, x, y, z⟩ = 2 * w + c₂ * x :=
  reducedTrace_apply c₁ c₂ c₃ ⟨w, x, y, z⟩

/-- When the middle structure parameter vanishes (`ℍ[R,a,b] = ℍ[R,a,0,b]`), the reduced trace is
twice the scalar part. -/
theorem reducedTrace_zero_middle (a b : R) (x : ℍ[R,a,b]) :
    reducedTrace a 0 b x = 2 * x.re := by
  simp [reducedTrace_apply]

section FixedParams

variable {c₁ c₂ c₃ : R}

/-- The reduced trace of `x : ℍ[R,c₁,c₂,c₃]` equals the scalar part `(x + star x).re` of `x` plus
its conjugate. -/
theorem reducedTrace_eq_re_add_star (x : ℍ[R,c₁,c₂,c₃]) :
    reducedTrace c₁ c₂ c₃ x = (x + star x).re := by
  rw [← coe_reducedTrace, re_coe]

/-- The conjugate of a quaternion plus itself equals its reduced trace coerced into
`ℍ[R,c₁,c₂,c₃]`. -/
theorem star_add_self_eq_reducedTrace (x : ℍ[R,c₁,c₂,c₃]) :
    star x + x = (reducedTrace c₁ c₂ c₃ x : ℍ[R,c₁,c₂,c₃]) := by
  rw [add_comm, coe_reducedTrace]

/-- Quaternion conjugation expressed as the reduced trace minus the quaternion itself. -/
theorem star_eq_reducedTrace_sub (x : ℍ[R,c₁,c₂,c₃]) :
    star x = (reducedTrace c₁ c₂ c₃ x : ℍ[R,c₁,c₂,c₃]) - x := by
  rw [coe_reducedTrace, add_sub_cancel_left]

/-- The reduced trace of `algebraMap R ℍ[R,c₁,c₂,c₃] r` is `2 * r`. -/
@[grind =]
theorem reducedTrace_algebraMap (r : R) :
    reducedTrace c₁ c₂ c₃ (algebraMap R ℍ[R,c₁,c₂,c₃] r) = 2 * r :=
  reducedTrace_coe c₁ c₂ c₃ r

/-- The reduced trace of the canonical generator `i` of `ℍ[R,c₁,c₂,c₃]` is `c₂`. -/
@[grind =]
theorem reducedTrace_i :
    reducedTrace c₁ c₂ c₃ (Basis.self R).i = c₂ := by
  simp [reducedTrace_apply]

/-- The reduced trace of the canonical generator `j` of `ℍ[R,c₁,c₂,c₃]` vanishes. -/
@[grind =]
theorem reducedTrace_j :
    reducedTrace c₁ c₂ c₃ (Basis.self R).j = 0 := by
  simp [reducedTrace_apply]

/-- The reduced trace of the canonical generator `k` of `ℍ[R,c₁,c₂,c₃]` vanishes. -/
@[grind =]
theorem reducedTrace_k :
    reducedTrace c₁ c₂ c₃ (Basis.self R).k = 0 := by
  simp [reducedTrace_apply]

/-- The reduced trace of a natural number cast `(n : ℍ[R,c₁,c₂,c₃])` is `2 * (n : R)`. -/
@[grind =]
theorem reducedTrace_natCast (n : ℕ) :
    reducedTrace c₁ c₂ c₃ (n : ℍ[R,c₁,c₂,c₃]) = 2 * (n : R) := by
  simp [reducedTrace_apply]

/-- The reduced trace of an integer cast `(z : ℍ[R,c₁,c₂,c₃])` is `2 * (z : R)`. -/
@[grind =]
theorem reducedTrace_intCast (z : ℤ) :
    reducedTrace c₁ c₂ c₃ (z : ℍ[R,c₁,c₂,c₃]) = 2 * (z : R) := by
  simp [reducedTrace_apply]

end FixedParams

/-- Quaternion conjugation packaged as a self-inverse `R`-linear equivalence on `ℍ[R,c₁,c₂,c₃]`. -/
def starLinearEquiv (c₁ c₂ c₃ : R) : ℍ[R,c₁,c₂,c₃] ≃ₗ[R] ℍ[R,c₁,c₂,c₃] where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_add' := star_add
  map_smul' := star_smul

/-- Evaluation formula `starLinearEquiv c₁ c₂ c₃ x = star x`. -/
@[simp, grind =]
theorem starLinearEquiv_apply {c₁ c₂ c₃ : R} (x : ℍ[R,c₁,c₂,c₃]) :
    starLinearEquiv c₁ c₂ c₃ x = star x := by
  rfl

/-- `QuaternionAlgebra.starLinearEquiv` is its own inverse. -/
@[simp, grind =]
theorem starLinearEquiv_symm (c₁ c₂ c₃ : R) :
    (starLinearEquiv c₁ c₂ c₃).symm = starLinearEquiv c₁ c₂ c₃ := by
  rfl

/-- Conjugating right multiplication by `x` with `starLinearEquiv` yields left multiplication by
`star x`. -/
theorem starLinearEquiv_conj_mulRight {c₁ c₂ c₃ : R} (x : ℍ[R,c₁,c₂,c₃]) :
    (starLinearEquiv c₁ c₂ c₃).conj (LinearMap.mulRight R x) = LinearMap.mulLeft R (star x) :=
  LinearMap.ext fun y ↦ by simp [LinearEquiv.conj_apply]

/-- Conjugating left multiplication by `x` with `starLinearEquiv` yields right multiplication by
`star x`. -/
theorem starLinearEquiv_conj_mulLeft {c₁ c₂ c₃ : R} (x : ℍ[R,c₁,c₂,c₃]) :
    (starLinearEquiv c₁ c₂ c₃).conj (LinearMap.mulLeft R x) = LinearMap.mulRight R (star x) :=
  LinearMap.ext fun y ↦ by simp [LinearEquiv.conj_apply]

/-- Over any commutative ring `R`, every pure quaternion `u` in `ℍ[R,a,b]` (`u.re = 0`) satisfies
`star u = -u`. -/
theorem star_eq_neg_of_re_eq_zero {a b : R} {u : ℍ[R,a,b]} (hu : u.re = 0) :
    star u = -u := by
  ext <;> simp [hu]

/-! ### 2. Traciality, module trace, polar norm form, and functoriality -/

section TraceProps

variable {c₁ c₂ c₃ : R}

/-- On `ℍ[R,a,b]`, the real part `QuaternionAlgebra.re` is symmetric on products. -/
theorem re_mul_comm (a b : R) (x y : ℍ[R,a,b]) : (x * y).re = (y * x).re := by
  simp only [re_mul, zero_mul, add_zero]
  ring

/-- The reduced trace vanishes identically on additive commutators `x * y - y * x`. -/
@[grind =]
theorem reducedTrace_commutator (x y : ℍ[R,c₁,c₂,c₃]) :
    reducedTrace c₁ c₂ c₃ (x * y - y * x) = 0 := by
  rw [map_sub, reducedTrace_mul_comm, sub_self]

/-- Cyclic invariance of the reduced trace on triple products in `ℍ[R,c₁,c₂,c₃]`. -/
theorem reducedTrace_mul_cycle (x y z : ℍ[R,c₁,c₂,c₃]) :
    reducedTrace c₁ c₂ c₃ (x * y * z) = reducedTrace c₁ c₂ c₃ (y * z * x) := by
  rw [mul_assoc, reducedTrace_mul_comm]

/-- The polar bilinear form associated to `QuaternionAlgebra.normForm` equals the reduced trace of
`x * star y` over any commutative ring `R`. -/
theorem polar_normForm_eq_reducedTrace_mul_star (x y : ℍ[R,c₁,c₂,c₃]) :
    QuadraticMap.polar (normForm c₁ c₂ c₃) x y = reducedTrace c₁ c₂ c₃ (x * star y) := by
  rw [polar_normForm_eq_reducedTraceForm, reducedTraceForm_apply]

/-- The polar bilinear form associated to `QuaternionAlgebra.normForm` equals the reduced trace of
`star x * y` over any commutative ring `R`. -/
theorem polar_normForm_eq_reducedTrace_star_mul (x y : ℍ[R,c₁,c₂,c₃]) :
    QuadraticMap.polar (normForm c₁ c₂ c₃) x y = reducedTrace c₁ c₂ c₃ (star x * y) := by
  rw [QuadraticMap.polar_comm, polar_normForm_eq_reducedTrace_mul_star, reducedTrace_mul_comm]

/-- The module trace of `LinearMap.mul R ℍ[R,c₁,c₂,c₃] x` is twice `reducedTrace x`. -/
@[simp]
theorem trace_mul (x : ℍ[R,c₁,c₂,c₃]) :
    LinearMap.trace R ℍ[R,c₁,c₂,c₃] (LinearMap.mul R ℍ[R,c₁,c₂,c₃] x) =
      2 * reducedTrace c₁ c₂ c₃ x := by
  have hmul : LinearMap.mul R ℍ[R,c₁,c₂,c₃] x = LinearMap.mulLeft R x :=
    LinearMap.ext fun _ ↦ rfl
  rw [hmul, trace_mulLeft]

/-- The module trace of `Algebra.lmul R ℍ[R,c₁,c₂,c₃] x` is twice `reducedTrace x`. -/
theorem trace_lmul (x : ℍ[R,c₁,c₂,c₃]) :
    LinearMap.trace R ℍ[R,c₁,c₂,c₃] (Algebra.lmul R ℍ[R,c₁,c₂,c₃] x) =
      2 * reducedTrace c₁ c₂ c₃ x := by
  rw [Algebra.coe_lmul_eq_mul, trace_mul]

/-- The module trace of right multiplication by `x : ℍ[R,c₁,c₂,c₃]` is twice `reducedTrace x`. -/
theorem trace_mulRight (x : ℍ[R,c₁,c₂,c₃]) :
    LinearMap.trace R ℍ[R,c₁,c₂,c₃] (LinearMap.mulRight R x) =
      2 * reducedTrace c₁ c₂ c₃ x := by
  rw [← LinearMap.trace_conj' (LinearMap.mulRight R x) (starLinearEquiv c₁ c₂ c₃),
    starLinearEquiv_conj_mulRight, trace_mulLeft, reducedTrace_star]

/-- Coefficientwise ring homomorphisms `TauCeti.QuaternionAlgebra.map` commute with the reduced
trace. -/
@[grind =]
theorem reducedTrace_map {S : Type*} [CommRing S] {a' b' c' : S} (f : R →+* S)
    (ha : f c₁ = a') (hb : f c₂ = b') (hc : f c₃ = c') (x : ℍ[R,c₁,c₂,c₃]) :
    reducedTrace a' b' c' (TauCeti.QuaternionAlgebra.map c₁ c₂ c₃ f ha hb hc x) =
      f (reducedTrace c₁ c₂ c₃ x) := by
  subst ha hb hc
  simp only [reducedTrace_apply, TauCeti.QuaternionAlgebra.re_map,
    TauCeti.QuaternionAlgebra.imI_map, map_add, map_mul, map_ofNat]

end TraceProps

/-! ### 3. Universal quadratic Cayley–Hamilton identity and reduced characteristic polynomial -/

section ReducedCharpoly

variable {c₁ c₂ c₃ : R}

/-- Characteristic-free quadratic Cayley–Hamilton identity on `ℍ[R,c₁,c₂,c₃]`: every quaternion `x`
satisfies `x ^ 2 - reducedTrace x • x + normForm x = 0`. -/
theorem sq_sub_reducedTrace_smul_add_normForm (x : ℍ[R,c₁,c₂,c₃]) :
    x ^ 2 - reducedTrace c₁ c₂ c₃ x • x + (normForm c₁ c₂ c₃ x : ℍ[R,c₁,c₂,c₃]) = 0 := by
  rw [← coe_mul_eq_smul, coe_reducedTrace, add_mul, ← sq, star_mul_self]
  abel

/-- Every square `x ^ 2` in `ℍ[R,c₁,c₂,c₃]` is the `R`-linear combination
`reducedTrace x • x - normForm x` of `x` and `1`. -/
theorem sq_eq_reducedTrace_smul_sub_normForm (x : ℍ[R,c₁,c₂,c₃]) :
    x ^ 2 = reducedTrace c₁ c₂ c₃ x • x - (normForm c₁ c₂ c₃ x : ℍ[R,c₁,c₂,c₃]) := by
  have h := sq_sub_reducedTrace_smul_add_normForm x
  rw [eq_sub_iff_add_eq, ← sub_eq_zero]
  convert h using 1
  abel

variable (c₁ c₂ c₃) in
/-- The monic degree-`2` reduced characteristic polynomial
`X ^ 2 - C (reducedTrace c₁ c₂ c₃ x) * X + C (normForm c₁ c₂ c₃ x)` of `x : ℍ[R,c₁,c₂,c₃]`. -/
noncomputable def reducedCharpoly (x : ℍ[R,c₁,c₂,c₃]) : R[X] :=
  X ^ 2 - C (reducedTrace c₁ c₂ c₃ x) * X + C (normForm c₁ c₂ c₃ x)

/-- Explicit polynomial formula for `QuaternionAlgebra.reducedCharpoly`. -/
theorem reducedCharpoly_def (c₁ c₂ c₃ : R) (x : ℍ[R,c₁,c₂,c₃]) :
    reducedCharpoly c₁ c₂ c₃ x =
      X ^ 2 - C (reducedTrace c₁ c₂ c₃ x) * X + C (normForm c₁ c₂ c₃ x) := by
  rfl

/-- Constant term of `reducedCharpoly c₁ c₂ c₃ x` equals `normForm c₁ c₂ c₃ x`. -/
@[simp, grind =]
theorem coeff_reducedCharpoly_zero (x : ℍ[R,c₁,c₂,c₃]) :
    (reducedCharpoly c₁ c₂ c₃ x).coeff 0 = normForm c₁ c₂ c₃ x := by
  rw [reducedCharpoly_def]
  simp only [coeff_add, coeff_sub, coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte, coeff_C_mul,
    coeff_X_zero, mul_zero, sub_zero, coeff_C_zero, zero_add]

/-- Degree-`1` coefficient of `reducedCharpoly c₁ c₂ c₃ x` equals `-reducedTrace c₁ c₂ c₃ x`. -/
@[simp, grind =]
theorem coeff_reducedCharpoly_one (x : ℍ[R,c₁,c₂,c₃]) :
    (reducedCharpoly c₁ c₂ c₃ x).coeff 1 = -reducedTrace c₁ c₂ c₃ x := by
  rw [reducedCharpoly_def]
  simp only [coeff_add, coeff_sub, coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte, coeff_C_mul,
    coeff_X_one, mul_one, zero_sub, coeff_C_of_ne_zero one_ne_zero, add_zero]

/-- Degree-`2` coefficient of `reducedCharpoly c₁ c₂ c₃ x` equals `1`. -/
@[simp, grind =]
theorem coeff_reducedCharpoly_two (x : ℍ[R,c₁,c₂,c₃]) :
    (reducedCharpoly c₁ c₂ c₃ x).coeff 2 = 1 := by
  rw [reducedCharpoly_def]
  simp

/-- All coefficients of `reducedCharpoly` strictly above degree `2` vanish. -/
theorem coeff_reducedCharpoly_of_two_lt (x : ℍ[R,c₁,c₂,c₃]) {n : ℕ} (hn : 2 < n) :
    (reducedCharpoly c₁ c₂ c₃ x).coeff n = 0 := by
  have hn2 : n ≠ 2 := hn.ne'
  have hn1 : n ≠ 1 := by omega
  have hn0 : n ≠ 0 := by omega
  rw [reducedCharpoly_def]
  simp only [coeff_add, coeff_sub, coeff_X_pow, hn2, ↓reduceIte, coeff_C_mul, coeff_X, hn1,
    mul_zero, sub_zero, coeff_C_of_ne_zero hn0, add_zero]

/-- Over any commutative ring `R`, `reducedCharpoly c₁ c₂ c₃ x` has natural degree at most `2`. -/
theorem natDegree_reducedCharpoly_le (x : ℍ[R,c₁,c₂,c₃]) :
    (reducedCharpoly c₁ c₂ c₃ x).natDegree ≤ 2 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hn ↦ coeff_reducedCharpoly_of_two_lt x hn

/-- Over any nontrivial commutative ring `R`, `reducedCharpoly c₁ c₂ c₃ x` has natural degree
`2`. -/
@[simp]
theorem natDegree_reducedCharpoly [Nontrivial R] (x : ℍ[R,c₁,c₂,c₃]) :
    (reducedCharpoly c₁ c₂ c₃ x).natDegree = 2 := by
  refine le_antisymm (natDegree_reducedCharpoly_le x) (le_natDegree_of_ne_zero ?_)
  rw [coeff_reducedCharpoly_two]
  exact one_ne_zero

/-- Over any nontrivial commutative ring `R`, `reducedCharpoly c₁ c₂ c₃ x` has degree `2`. -/
@[simp]
theorem degree_reducedCharpoly [Nontrivial R] (x : ℍ[R,c₁,c₂,c₃]) :
    (reducedCharpoly c₁ c₂ c₃ x).degree = 2 := by
  have hne : reducedCharpoly c₁ c₂ c₃ x ≠ 0 := by
    intro h
    have h2 := congrArg (fun p ↦ p.coeff 2) h
    simp only [coeff_reducedCharpoly_two, coeff_zero] at h2
    exact one_ne_zero h2
  rw [degree_eq_natDegree hne, natDegree_reducedCharpoly, Nat.cast_ofNat]

/-- The reduced characteristic polynomial of any quaternion is monic over every commutative ring. -/
theorem monic_reducedCharpoly (c₁ c₂ c₃ : R) (x : ℍ[R,c₁,c₂,c₃]) :
    (reducedCharpoly c₁ c₂ c₃ x).Monic := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · rw [Monic.def, leadingCoeff, natDegree_reducedCharpoly, coeff_reducedCharpoly_two]

/-- Quaternion conjugation preserves `QuaternionAlgebra.reducedCharpoly`. -/
@[simp, grind =]
theorem reducedCharpoly_star (x : ℍ[R,c₁,c₂,c₃]) :
    reducedCharpoly c₁ c₂ c₃ (star x) = reducedCharpoly c₁ c₂ c₃ x := by
  rw [reducedCharpoly_def, reducedCharpoly_def, reducedTrace_star, normForm_star]

/-- The reduced characteristic polynomial of a scalar `r : R` in `ℍ[R,c₁,c₂,c₃]` is
`(X - C r) ^ 2`. -/
theorem reducedCharpoly_coe (r : R) :
    reducedCharpoly c₁ c₂ c₃ (r : ℍ[R,c₁,c₂,c₃]) = (X - C r) ^ 2 := by
  simp only [reducedCharpoly_def, reducedTrace_coe, normForm_coe, map_mul, map_ofNat, map_pow]
  ring

/-- Polynomial form of the quadratic Cayley–Hamilton theorem: every quaternion annihilates its own
reduced characteristic polynomial. -/
@[simp]
theorem aeval_self_reducedCharpoly (x : ℍ[R,c₁,c₂,c₃]) :
    aeval x (reducedCharpoly c₁ c₂ c₃ x) = 0 := by
  simp only [reducedCharpoly_def, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C,
    coe_algebraMap, coe_mul_eq_smul]
  exact sq_sub_reducedTrace_smul_add_normForm x

/-- Every quaternion conjugate `star x` is also a root of `reducedCharpoly c₁ c₂ c₃ x`. -/
@[simp]
theorem aeval_star_reducedCharpoly (x : ℍ[R,c₁,c₂,c₃]) :
    aeval (star x) (reducedCharpoly c₁ c₂ c₃ x) = 0 := by
  rw [← reducedCharpoly_star, aeval_self_reducedCharpoly]

/-- Every element of `ℍ[R,c₁,c₂,c₃]` is integral over `R`, witnessed directly by its monic
degree-`2` reduced characteristic polynomial. -/
theorem isIntegral_quaternionAlgebra (x : ℍ[R,c₁,c₂,c₃]) : IsIntegral R x :=
  ⟨reducedCharpoly c₁ c₂ c₃ x, monic_reducedCharpoly c₁ c₂ c₃ x, aeval_self_reducedCharpoly x⟩

/-- Every quaternion algebra `ℍ[R,c₁,c₂,c₃]` over a commutative ring `R` is an integral
`R`-algebra. -/
instance instAlgebraIsIntegral (c₁ c₂ c₃ : R) : Algebra.IsIntegral R ℍ[R,c₁,c₂,c₃] :=
  ⟨isIntegral_quaternionAlgebra⟩

end ReducedCharpoly

/-! ### 4. Characteristic-free matrix splitting invariance -/

section MatrixSplitting

variable {c₁ c₂ c₃ : R}

/-- Under any `R`-algebra equivalence `e : ℍ[R,c₁,c₂,c₃] ≃ₐ[R] M₂(R)` over an arbitrary commutative
ring `R` (with no assumption on `2`), the matrix trace of `e x` equals `reducedTrace c₁ c₂ c₃ x`. -/
@[simp]
theorem trace_algEquiv_matrix (e : ℍ[R,c₁,c₂,c₃] ≃ₐ[R] Matrix (Fin 2) (Fin 2) R)
    (x : ℍ[R,c₁,c₂,c₃]) : (e x).trace = reducedTrace c₁ c₂ c₃ x := by
  have h1 : e x + Matrix.adjugate (e x) = (e x).trace • (1 : Matrix (Fin 2) (Fin 2) R) := by
    rw [Matrix.adjugate_fin_two_eq_trace_smul_one_sub, add_sub_cancel]
  have h2 : e x + Matrix.adjugate (e x) =
      reducedTrace c₁ c₂ c₃ x • (1 : Matrix (Fin 2) (Fin 2) R) := by
    rw [← map_star_eq_adjugate_of_algEquiv_matrix, ← map_add, ← coe_reducedTrace,
      ← coe_algebraMap, e.commutes, Algebra.algebraMap_eq_smul_one]
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0) (h1.symm.trans h2)
  simpa using h00

/-- Under any `R`-algebra equivalence `e : ℍ[R,c₁,c₂,c₃] ≃ₐ[R] M₂(R)` over an arbitrary commutative
ring `R` (with no assumption on `2`), the matrix characteristic polynomial of `e x` equals
`reducedCharpoly c₁ c₂ c₃ x`. -/
@[simp]
theorem charpoly_algEquiv_matrix (e : ℍ[R,c₁,c₂,c₃] ≃ₐ[R] Matrix (Fin 2) (Fin 2) R)
    (x : ℍ[R,c₁,c₂,c₃]) : (e x).charpoly = reducedCharpoly c₁ c₂ c₃ x := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · rw [Matrix.charpoly_fin_two, trace_algEquiv_matrix, det_apply_eq_normForm_of_algEquiv_matrix,
      reducedCharpoly_def]

end MatrixSplitting

/-! ### 5. Multiplication determinants, explicit norm-units, and non-zero-divisors -/

section MulDetAndUnits

variable {c₁ c₂ c₃ : R}

/-- Explicit `4 × 4` matrix of left multiplication by `x : ℍ[R,c₁,c₂,c₃]` in the standard ordered
basis `QuaternionAlgebra.basisOneIJK c₁ c₂ c₃ = (1, i, j, k)`. -/
theorem leftMulMatrix_basisOneIJK (x : ℍ[R,c₁,c₂,c₃]) :
    Algebra.leftMulMatrix (basisOneIJK c₁ c₂ c₃) x =
      Matrix.of ![![x.re, c₁ * x.imI, c₃ * x.imJ, c₂ * c₃ * x.imJ - c₁ * c₃ * x.imK],
        ![x.imI, x.re + c₂ * x.imI, c₃ * x.imK, -(c₃ * x.imJ)],
        ![x.imJ, c₂ * x.imJ - c₁ * x.imK, x.re, c₁ * x.imI],
        ![x.imK, -x.imJ, x.imI, x.re + c₂ * x.imI]] := by
  ext a b
  rw [Algebra.leftMulMatrix_eq_repr_mul, coe_basisOneIJK_repr]
  fin_cases a <;> fin_cases b <;> simp [basisOneIJK]

/-- Over any commutative ring `R`, the determinant of left multiplication by `x : ℍ[R,c₁,c₂,c₃]` is
the square of its reduced norm `normForm c₁ c₂ c₃ x`. -/
@[simp]
theorem det_mulLeft (x : ℍ[R,c₁,c₂,c₃]) :
    LinearMap.det (LinearMap.mulLeft R x) = normForm c₁ c₂ c₃ x ^ 2 := by
  rw [← LinearMap.det_toMatrix (basisOneIJK c₁ c₂ c₃), Algebra.toMatrix_lmul_eq,
    leftMulMatrix_basisOneIJK]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, normForm_apply_coordinates]
  ring

/-- Over any commutative ring `R`, the determinant of right multiplication by `x : ℍ[R,c₁,c₂,c₃]`
is the square of its reduced norm `normForm c₁ c₂ c₃ x`. -/
@[simp]
theorem det_mulRight (x : ℍ[R,c₁,c₂,c₃]) :
    LinearMap.det (LinearMap.mulRight R x) = normForm c₁ c₂ c₃ x ^ 2 := by
  have hconj :
      (starLinearEquiv c₁ c₂ c₃ : ℍ[R,c₁,c₂,c₃] →ₗ[R] ℍ[R,c₁,c₂,c₃]) ∘ₗ
        LinearMap.mulRight R x ∘ₗ (starLinearEquiv c₁ c₂ c₃).symm =
        LinearMap.mulLeft R (star x) :=
    LinearMap.ext fun y ↦ by simp
  rw [← LinearMap.det_conj (LinearMap.mulRight R x) (starLinearEquiv c₁ c₂ c₃),
    hconj, det_mulLeft, normForm_star]

/-- Construct an explicit unit in `ℍ[R,c₁,c₂,c₃]ˣ` from a quaternion `x` whose reduced norm equals
`u : Rˣ`, with inverse `(↑u⁻¹ : R) • star x`. -/
def unitOfNormUnit (x : ℍ[R,c₁,c₂,c₃]) (u : Rˣ) (hu : normForm c₁ c₂ c₃ x = u) :
    ℍ[R,c₁,c₂,c₃]ˣ where
  val := x
  inv := (↑u⁻¹ : R) • star x
  val_inv := by
    rw [Algebra.mul_smul_comm, self_mul_star, hu, smul_coe, Units.inv_mul, coe_one]
  inv_val := by
    rw [Algebra.smul_mul_assoc, star_mul_self, hu, smul_coe, Units.inv_mul, coe_one]

/-- Underlying quaternion value of `QuaternionAlgebra.unitOfNormUnit x u hu` is `x`. -/
@[simp, grind =]
theorem val_unitOfNormUnit (x : ℍ[R,c₁,c₂,c₃]) (u : Rˣ) (hu : normForm c₁ c₂ c₃ x = u) :
    (unitOfNormUnit x u hu : ℍ[R,c₁,c₂,c₃]) = x := by
  rfl

/-- Underlying inverse value of `QuaternionAlgebra.unitOfNormUnit x u hu` is `u⁻¹ • star x`. -/
@[simp, grind =]
theorem val_inv_unitOfNormUnit (x : ℍ[R,c₁,c₂,c₃]) (u : Rˣ) (hu : normForm c₁ c₂ c₃ x = u) :
    (↑(unitOfNormUnit x u hu)⁻¹ : ℍ[R,c₁,c₂,c₃]) = (↑u⁻¹ : R) • star x := by
  rfl

/-- A quaternion `x : ℍ[R,c₁,c₂,c₃]` is a left non-zero-divisor if and only if its reduced norm
belongs to `nonZeroDivisors R`. -/
theorem mem_nonZeroDivisorsLeft_iff {x : ℍ[R,c₁,c₂,c₃]} :
    x ∈ nonZeroDivisorsLeft ℍ[R,c₁,c₂,c₃] ↔ normForm c₁ c₂ c₃ x ∈ nonZeroDivisors R := by
  constructor
  · intro hx
    rw [mem_nonZeroDivisors_iff]
    have hright : ∀ r : R, r * normForm c₁ c₂ c₃ x = 0 → r = 0 := by
      intro r hr
      have h1 : x * (star x * (r : ℍ[R,c₁,c₂,c₃])) = 0 := by
        rw [← mul_assoc, self_mul_star, ← coe_mul, mul_comm (normForm c₁ c₂ c₃ x) r, hr, coe_zero]
      have h2 : star x * (r : ℍ[R,c₁,c₂,c₃]) = 0 := hx _ h1
      have h3 : x * (r : ℍ[R,c₁,c₂,c₃]) = 0 := by
        have hs := congrArg star h2
        simpa [coe_commutes] using hs
      exact coe_injective (hx _ h3)
    exact ⟨fun r hr ↦ hright r (mul_comm r _ ▸ hr), hright⟩
  · intro hn y hxy
    have hsmul : normForm c₁ c₂ c₃ x • y = 0 := by
      rw [← coe_mul_eq_smul, ← star_mul_self, mul_assoc, hxy, mul_zero]
    exact (isRegular_iff_mem_nonZeroDivisors.mpr hn).smul_eq_zero_iff_right.mp hsmul

/-- A quaternion `x : ℍ[R,c₁,c₂,c₃]` is a right non-zero-divisor if and only if its reduced norm
belongs to `nonZeroDivisors R`. -/
theorem mem_nonZeroDivisorsRight_iff {x : ℍ[R,c₁,c₂,c₃]} :
    x ∈ nonZeroDivisorsRight ℍ[R,c₁,c₂,c₃] ↔ normForm c₁ c₂ c₃ x ∈ nonZeroDivisors R := by
  constructor
  · intro hx
    rw [mem_nonZeroDivisors_iff]
    have hright : ∀ r : R, r * normForm c₁ c₂ c₃ x = 0 → r = 0 := by
      intro r hr
      have h1 : ((r : ℍ[R,c₁,c₂,c₃]) * star x) * x = 0 := by
        rw [mul_assoc, star_mul_self, ← coe_mul, hr, coe_zero]
      have h2 : (r : ℍ[R,c₁,c₂,c₃]) * star x = 0 := hx _ h1
      have h3 : (r : ℍ[R,c₁,c₂,c₃]) * x = 0 := by
        have hs := congrArg star h2
        simpa [coe_commutes] using hs
      exact coe_injective (hx _ h3)
    exact ⟨fun r hr ↦ hright r (mul_comm r _ ▸ hr), hright⟩
  · intro hn y hyx
    have hsmul : normForm c₁ c₂ c₃ x • y = 0 := by
      rw [← mul_coe_eq_smul, ← self_mul_star, ← mul_assoc, hyx, zero_mul]
    exact (isRegular_iff_mem_nonZeroDivisors.mpr hn).smul_eq_zero_iff_right.mp hsmul

/-- A quaternion `x : ℍ[R,c₁,c₂,c₃]` belongs to `nonZeroDivisors ℍ[R,c₁,c₂,c₃]` if and only if its
reduced norm `normForm c₁ c₂ c₃ x` belongs to `nonZeroDivisors R`. In particular, left, right, and
two-sided non-zero-divisors coincide in every quaternion algebra over a commutative ring. -/
theorem mem_nonZeroDivisors_iff {x : ℍ[R,c₁,c₂,c₃]} :
    x ∈ nonZeroDivisors ℍ[R,c₁,c₂,c₃] ↔ normForm c₁ c₂ c₃ x ∈ nonZeroDivisors R := by
  rw [_root_.mem_nonZeroDivisors_iff', mem_nonZeroDivisorsLeft_iff, mem_nonZeroDivisorsRight_iff,
    and_self]

end MulDetAndUnits

end CommRing

/-! ### 6. Minimal polynomial dichotomy over fields -/

section Field

variable {K : Type*} [Field K] {c₁ c₂ c₃ : K}

/-- Over a field `K`, the minimal polynomial of a scalar `r : K` coerced into `ℍ[K,c₁,c₂,c₃]` is
`X - C r`. -/
@[simp]
theorem minpoly_coe (r : K) :
    minpoly K (r : ℍ[K,c₁,c₂,c₃]) = X - C r :=
  minpoly.eq_X_sub_C_of_algebraMap_inj r algebraMap_injective

/-- Over a field `K`, the minimal polynomial of `algebraMap K ℍ[K,c₁,c₂,c₃] r` is `X - C r`. -/
theorem minpoly_algebraMap (r : K) :
    minpoly K (algebraMap K ℍ[K,c₁,c₂,c₃] r) = X - C r :=
  minpoly_coe r

/-- Over a field `K`, every non-scalar quaternion `x ∉ Set.range (algebraMap K ℍ[K,c₁,c₂,c₃])` has
minimal polynomial equal to its degree-`2` reduced characteristic polynomial. -/
theorem minpoly_eq_reducedCharpoly_of_not_mem_range {x : ℍ[K,c₁,c₂,c₃]}
    (hx : x ∉ Set.range (algebraMap K ℍ[K,c₁,c₂,c₃])) :
    minpoly K x = reducedCharpoly c₁ c₂ c₃ x := by
  have hint : IsIntegral K x := isIntegral_quaternionAlgebra x
  have hmon_min : (minpoly K x).Monic := minpoly.monic hint
  have hmon_red : (reducedCharpoly c₁ c₂ c₃ x).Monic := monic_reducedCharpoly c₁ c₂ c₃ x
  have hdvd : minpoly K x ∣ reducedCharpoly c₁ c₂ c₃ x :=
    minpoly.dvd K x (aeval_self_reducedCharpoly x)
  have hle : (minpoly K x).natDegree ≤ 2 := by
    simpa only [natDegree_reducedCharpoly] using natDegree_le_of_dvd hdvd hmon_red.ne_zero
  have hpos : 0 < (minpoly K x).natDegree := minpoly.natDegree_pos hint
  have hne1 : (minpoly K x).natDegree ≠ 1 := by
    intro h1
    have hp : minpoly K x = X + C ((minpoly K x).coeff 0) := by
      have hcoeff1 : (minpoly K x).coeff 1 = 1 := by
        rw [← h1, ← leadingCoeff, hmon_min.leadingCoeff]
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h1.le, hcoeff1, map_one, one_mul]
    have haeval : aeval x (minpoly K x) = 0 := minpoly.aeval K x
    rw [hp, map_add, aeval_X, aeval_C, add_eq_zero_iff_eq_neg, ← map_neg] at haeval
    exact hx ⟨-(minpoly K x).coeff 0, haeval.symm⟩
  have hdeg2 : (minpoly K x).natDegree = 2 := by omega
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hmon_red.ne_zero hq
  have hdeg_q : q.natDegree = 0 := by
    have hsum := natDegree_mul hmon_min.ne_zero hq0
    rw [← hq, natDegree_reducedCharpoly, hdeg2] at hsum
    omega
  have hmon_q : q.Monic := by
    rw [Monic.def]
    calc q.leadingCoeff
        = (minpoly K x).leadingCoeff * q.leadingCoeff := by
          rw [hmon_min.leadingCoeff, one_mul]
      _ = (reducedCharpoly c₁ c₂ c₃ x).leadingCoeff := by
          rw [← leadingCoeff_mul, ← hq]
      _ = 1 := hmon_red.leadingCoeff
  have hq1 : q = 1 := eq_one_of_monic_natDegree_zero hmon_q hdeg_q
  rw [hq, hq1, mul_one]

/-- Over a field `K`, the minimal polynomial of `x : ℍ[K,c₁,c₂,c₃]` equals its reduced
characteristic polynomial if and only if `x` does not lie in the scalar subalgebra
`Set.range (algebraMap K ℍ[K,c₁,c₂,c₃])`. -/
theorem minpoly_eq_reducedCharpoly_iff {x : ℍ[K,c₁,c₂,c₃]} :
    minpoly K x = reducedCharpoly c₁ c₂ c₃ x ↔ x ∉ Set.range (algebraMap K ℍ[K,c₁,c₂,c₃]) := by
  refine ⟨?_, minpoly_eq_reducedCharpoly_of_not_mem_range⟩
  rintro hEq ⟨r, rfl⟩
  have hdeg := congrArg Polynomial.natDegree hEq
  rw [minpoly_algebraMap, natDegree_X_sub_C, natDegree_reducedCharpoly] at hdeg
  omega

/-- Over a field `K`, the minimal polynomial of `x : ℍ[K,c₁,c₂,c₃]` has degree `2` if and only if
`x` does not lie in the scalar subalgebra `Set.range (algebraMap K ℍ[K,c₁,c₂,c₃])`. -/
theorem minpoly_natDegree_eq_two_iff {x : ℍ[K,c₁,c₂,c₃]} :
    (minpoly K x).natDegree = 2 ↔ x ∉ Set.range (algebraMap K ℍ[K,c₁,c₂,c₃]) := by
  refine ⟨?_, fun hx ↦ by
    rw [minpoly_eq_reducedCharpoly_of_not_mem_range hx, natDegree_reducedCharpoly]⟩
  rintro h2 ⟨r, rfl⟩
  rw [minpoly_algebraMap, natDegree_X_sub_C] at h2
  omega

/-- Over a field `K`, the minimal polynomial of `x : ℍ[K,c₁,c₂,c₃]` has degree `1` if and only if
`x` lies in the scalar subalgebra `Set.range (algebraMap K ℍ[K,c₁,c₂,c₃])`. -/
theorem minpoly_natDegree_eq_one_iff {x : ℍ[K,c₁,c₂,c₃]} :
    (minpoly K x).natDegree = 1 ↔ x ∈ Set.range (algebraMap K ℍ[K,c₁,c₂,c₃]) := by
  refine ⟨fun h1 ↦ ?_, fun ⟨r, hr⟩ ↦ by rw [← hr, minpoly_algebraMap, natDegree_X_sub_C]⟩
  by_contra hx
  have h2 := minpoly_natDegree_eq_two_iff.mpr hx
  omega

end Field

end QuaternionAlgebra

/-- Over any commutative ring `R`, the `R`-algebra norm `Algebra.norm R x` of `x : ℍ[R,c₁,c₂,c₃]`
equals the square of its reduced norm `QuaternionAlgebra.normForm c₁ c₂ c₃ x`. -/
@[simp]
theorem Algebra.norm_quaternionAlgebra_apply {R : Type*} [CommRing R] {c₁ c₂ c₃ : R}
    (x : ℍ[R,c₁,c₂,c₃]) :
    Algebra.norm R x = QuaternionAlgebra.normForm c₁ c₂ c₃ x ^ 2 := by
  rw [Algebra.norm_apply]
  have hlmul : Algebra.lmul R ℍ[R,c₁,c₂,c₃] x = LinearMap.mulLeft R x :=
    LinearMap.ext fun _ ↦ rfl
  rw [hlmul, QuaternionAlgebra.det_mulLeft]

namespace QuaternionAlgebra

/-! ### 7. Domain-authentic non-vacuity and separation witnesses -/

/-- Nonzero nilpotent element `i + j = ⟨0, 1, 1, 0⟩` in the split integer quaternion algebra
`ℍ[ℤ,1,0,-1]`. -/
def splitNilpotentInt : ℍ[ℤ,(1 : ℤ),0,(-1 : ℤ)] :=
  ⟨0, 1, 1, 0⟩

/-- Explicit coordinate formula for `QuaternionAlgebra.splitNilpotentInt`. -/
theorem splitNilpotentInt_def :
    splitNilpotentInt = (⟨0, 1, 1, 0⟩ : ℍ[ℤ,(1 : ℤ),0,(-1 : ℤ)]) := by
  rfl

/-- The split nilpotent integer quaternion `i + j ∈ ℍ[ℤ,1,0,-1]` has reduced norm `0`. -/
@[simp, grind =]
theorem normForm_splitNilpotentInt :
    normForm (1 : ℤ) 0 (-1 : ℤ) splitNilpotentInt = 0 := by
  simp [splitNilpotentInt_def, normForm_apply_coordinates]

/-- `splitNilpotentInt` is nonzero, squares to `0`, has reduced norm `0`, and lies outside
`nonZeroDivisors`. -/
theorem splitNilpotentInt_spec :
    splitNilpotentInt ≠ 0 ∧
      splitNilpotentInt ^ 2 = 0 ∧
      normForm (1 : ℤ) 0 (-1 : ℤ) splitNilpotentInt = 0 ∧
      splitNilpotentInt ∉ nonZeroDivisors ℍ[ℤ,(1 : ℤ),0,(-1 : ℤ)] := by
  refine ⟨?_, ?_, normForm_splitNilpotentInt, ?_⟩
  · intro h
    have hI := congrArg imI h
    simp [splitNilpotentInt_def] at hI
  · ext <;> simp [splitNilpotentInt_def, sq]
  · rw [mem_nonZeroDivisors_iff, normForm_splitNilpotentInt]
    exact zero_notMem_nonZeroDivisors

/-- The Lipschitz integer quaternion `1 + i = ⟨1, 1, 0, 0⟩ : ℍ[ℤ]` of reduced norm `2`. -/
def hurwitzLipNonUnit : ℍ[ℤ] :=
  ⟨1, 1, 0, 0⟩

/-- Explicit coordinate formula for `QuaternionAlgebra.hurwitzLipNonUnit`. -/
theorem hurwitzLipNonUnit_def : hurwitzLipNonUnit = (⟨1, 1, 0, 0⟩ : ℍ[ℤ]) := by
  rfl

/-- `hurwitzLipNonUnit = 1 + i` belongs to `nonZeroDivisors ℍ[ℤ]` (since its reduced norm is `2`),
yet is not a unit in `ℍ[ℤ]`, strictly separating `nonZeroDivisors` from `IsUnit`. -/
theorem hurwitzLipNonUnit_mem_nonZeroDivisors_and_not_isUnit :
    hurwitzLipNonUnit ∈ nonZeroDivisors ℍ[ℤ] ∧ ¬ IsUnit hurwitzLipNonUnit := by
  have hnorm : normForm (-1 : ℤ) 0 (-1 : ℤ) hurwitzLipNonUnit = 2 := by
    simp [hurwitzLipNonUnit_def, normForm_apply_coordinates]
  refine ⟨?_, ?_⟩
  · rw [QuaternionAlgebra.mem_nonZeroDivisors_iff, hnorm]
    exact mem_nonZeroDivisors_of_ne_zero (by decide)
  · rw [isUnit_iff_normForm_isUnit, hnorm, Int.isUnit_iff]
    omega

/-- Active `[Nontrivial]` witness for `unitOfNormUnit` on `ℍ[ℤ]`: the imaginary generator
`i = ⟨0, 1, 0, 0⟩ : ℍ[ℤ]` has reduced norm `1` and explicit inverse `-i = ⟨0, -1, 0, 0⟩`. -/
theorem exists_nontrivial_unitOfNormUnit_int :
    ∃ (x : ℍ[ℤ]) (h : normForm (-1 : ℤ) 0 (-1 : ℤ) x = ((1 : ℤˣ) : ℤ)),
      x ∉ Set.range (algebraMap ℤ ℍ[ℤ]) ∧
        (↑(unitOfNormUnit x 1 h)⁻¹ : ℍ[ℤ]) = ⟨0, -1, 0, 0⟩ := by
  refine ⟨⟨0, 1, 0, 0⟩, by simp [normForm_apply_coordinates], ?_, ?_⟩
  · rintro ⟨r, hr⟩
    have hI := congrArg imI hr
    simp at hI
  · ext <;> simp

/-- Active `[Nontrivial]` witnesses over `ℚ` realizing both degree-`1` and degree-`2` branches of
`minpoly_natDegree_eq_two_iff` on `ℍ[ℚ]`. -/
theorem exists_minpoly_natDegree_dichotomy_rat :
    (∃ x : ℍ[ℚ], (minpoly ℚ x).natDegree = 1) ∧
      (∃ y : ℍ[ℚ], (minpoly ℚ y).natDegree = 2 ∧
        minpoly ℚ y = X ^ 2 - C 2 * X + C 2) := by
  refine ⟨⟨algebraMap ℚ ℍ[ℚ] 3, by rw [minpoly_algebraMap, natDegree_X_sub_C]⟩,
    ⟨⟨1, 1, 0, 0⟩, ?_, ?_⟩⟩
  · rw [minpoly_natDegree_eq_two_iff]
    rintro ⟨r, hr⟩
    have hI := congrArg imI hr
    simp at hI
  · have hy : (⟨1, 1, 0, 0⟩ : ℍ[ℚ]) ∉ Set.range (algebraMap ℚ ℍ[ℚ]) := by
      rintro ⟨r, hr⟩
      have hI := congrArg imI hr
      simp at hI
    rw [minpoly_eq_reducedCharpoly_of_not_mem_range hy, reducedCharpoly_def]
    have htr : reducedTrace (-1 : ℚ) 0 (-1 : ℚ) ⟨1, 1, 0, 0⟩ = 2 := by
      norm_num [reducedTrace_apply]
    have hnm : normForm (-1 : ℚ) 0 (-1 : ℚ) ⟨1, 1, 0, 0⟩ = 2 := by
      norm_num [normForm_apply_coordinates]
    rw [htr, hnm]

end QuaternionAlgebra
