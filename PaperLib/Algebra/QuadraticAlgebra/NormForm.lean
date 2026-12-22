module

public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import TauCeti.Algebra.QuadraticAlgebra.Split

import Mathlib.LinearAlgebra.Matrix.Nonsingular
import TauCeti.Algebra.QuadraticAlgebra.Discriminant
import TauCeti.Algebra.QuadraticAlgebra.Trichotomy
import TauCeti.LinearAlgebra.PerfectPairing.Basis

/-!
# The quadratic norm form, diagonalization, anisotropy, and Hilbert's Theorem 90

For a commutative ring `R` and parameters `a, b ∈ R`, the norm
`norm (x + y ω) = x² + b x y - a y²` of `QuadraticAlgebra R a b` is a multiplicative quadratic form
`QuadraticAlgebra.normForm a b : QuadraticForm R (QuadraticAlgebra R a b)` whose polar bilinear
form is `(x, y) ↦ trace (x * star y)`. In the canonical basis `(1, ω)`, the Gram matrix of the
polar bilinear form is `[[2, b], [b, -2a]]`, with determinant `-discr a b`. Consequently, the polar
bilinear form is nondegenerate if and only if `discr a b` is regular, and is a perfect pairing if
and only if `discr a b` is a unit (equivalently, `QuadraticAlgebra R a b` is étale over `R`).

We develop:

1. **Norm form and polar pairing**: construction of `QuadraticAlgebra.normForm` via
   `QuadraticMap.ofPolar`, coordinate and multiplicativity API, polar trace formulas, Gram matrix
   and determinant `-discr a b`, nondegeneracy and perfect-pairing criteria, and functoriality
   under `R`-algebra isomorphisms (`QuadraticAlgebra.normFormIsometryEquivOfAlgEquiv`, building on
   Mathlib's `QuadraticAlgebra.trace_algHom` and `QuadraticAlgebra.norm_algHom`).
2. **Diagonalization and hyperbolic splitting**: orthogonal diagonalization to `⟨1, -a⟩` when
   `b = 0` (`normFormIsometryEquivWeightedSumSquares`), to `⟨1, -discr a b⟩` when `2` is invertible
   (`normFormIsometryEquivDiscr`), and hyperbolic splitting to the product form `(u, v) ↦ u * v`
   (`hyperbolicProdForm`) for `QuadraticAlgebra R 0 1` (`normFormIdempotentIsometryEquiv`) and for
   any pair of roots with unit difference (`normFormRootsIsometryEquiv`).
3. **Anisotropy and positivity**: characteristic-free field anisotropy criteria
   (`anisotropic_normForm_iff_isField`, `anisotropic_normForm_iff_forall_sq_ne`,
   `anisotropic_normForm_zero_iff`, and `anisotropic_normForm_iff_not_isSquare_discr` for
   `2 ≠ 0`), together with strict positivity and anisotropy over strictly ordered commutative rings
   when `discr a b < 0`.
4. **Quadratic Hilbert's Theorem 90**: the homomorphism `hilbert90Hom : Aˣ →* unitary A` sending
   `u ↦ u * (star u)⁻¹`, its kernel characterization (in general and as the image of `Rˣ` when
   `discr a b` is regular), its characteristic-free surjectivity over any quadratic field extension
   `QuadraticAlgebra K a b`, and the resulting quotient isomorphism
   `(QuadraticAlgebra K a b)ˣ ⧸ Kˣ ≃* unitary (QuadraticAlgebra K a b)` when `discr a b ≠ 0`,
   accompanied by concrete witnesses over `ℚ`.

## Main declarations

* `QuadraticAlgebra.normForm`: the quadratic norm form on `QuadraticAlgebra R a b`.
* `QuadraticAlgebra.polar_normForm_eq_trace_mul_star`,
  `QuadraticAlgebra.toMatrix_polarBilin_normForm`,
  `QuadraticAlgebra.det_toMatrix_polarBilin_normForm`: polar trace identity, Gram matrix, and
  determinant `-discr a b`.
* `QuadraticAlgebra.nondegenerate_polarBilin_normForm_iff`,
  `QuadraticAlgebra.isPerfPair_polarBilin_normForm_iff`: regularity and unit-discriminant criteria
  for nondegeneracy and perfection of the polar bilinear form.
* `QuadraticAlgebra.normFormIsometryEquivOfAlgEquiv`: isometry induced by an algebra isomorphism.
* `QuadraticAlgebra.normFormIsometryEquivWeightedSumSquares`,
  `QuadraticAlgebra.normFormIsometryEquivDiscr`, `QuadraticAlgebra.hyperbolicProdForm`,
  `QuadraticAlgebra.normFormIdempotentIsometryEquiv`,
  `QuadraticAlgebra.normFormRootsIsometryEquiv`: diagonal and hyperbolic-plane isometries.
* `QuadraticAlgebra.anisotropic_normForm_iff_isField`,
  `QuadraticAlgebra.anisotropic_normForm_iff_forall_sq_ne`,
  `QuadraticAlgebra.anisotropic_normForm_zero_iff`,
  `QuadraticAlgebra.anisotropic_normForm_iff_not_isSquare_discr`,
  `QuadraticAlgebra.normForm_pos_of_discr_neg`,
  `QuadraticAlgebra.anisotropic_normForm_of_discr_neg`: anisotropy and positivity theorems.
* `QuadraticAlgebra.unitOfNormUnit`, `QuadraticAlgebra.coe_inv_unit`,
  `QuadraticAlgebra.re_coe_inv_unit`, `QuadraticAlgebra.im_coe_inv_unit`,
  `QuadraticAlgebra.unitaryMulEquivKerNorm`: constructive unit inversion and unitary-group
  identification with `(Units.map norm).ker`.
* `QuadraticAlgebra.hilbert90Hom`, `QuadraticAlgebra.mem_ker_hilbert90Hom_iff_star_eq_self`,
  `QuadraticAlgebra.mem_ker_hilbert90Hom_iff_im_eq_zero_of_isRegular_discr`,
  `QuadraticAlgebra.ker_hilbert90Hom_eq_range_unitsMap`,
  `QuadraticAlgebra.exists_div_star_eq_of_norm_eq_one`,
  `QuadraticAlgebra.surjective_hilbert90Hom`,
  `QuadraticAlgebra.unitsQuotientEquivUnitary`: characteristic-free quadratic Hilbert's Theorem 90
  and its quotient isomorphism.
* `QuadraticAlgebra.rat_anisotropic_and_isotropic_witness`,
  `QuadraticAlgebra.rat_hilbert90_witness`: concrete witnesses over `ℚ`.
-/

public section

open QuadraticMap

namespace QuadraticAlgebra

section NormForm

variable {R : Type*} [CommRing R]

/-- The **quadratic norm form** of `QuadraticAlgebra R a b`, given by the norm
`z ↦ z.re ^ 2 + b * z.re * z.im - a * z.im ^ 2`. -/
def normForm (a b : R) : QuadraticForm R (QuadraticAlgebra R a b) :=
  QuadraticMap.ofPolar (fun z : QuadraticAlgebra R a b ↦ norm z)
    (fun r z ↦ by simp only [norm_smul, smul_eq_mul, pow_two])
    (fun x x' y ↦ by simp only [polar, norm_def, re_add, im_add]; ring)
    (fun r x y ↦ by
      simp only [polar, norm_def, re_add, im_add, re_smul, im_smul, smul_eq_mul]
      ring)

/-- Function-level definitional characterization of `QuadraticAlgebra.normForm`. -/
theorem normForm_def (a b : R) :
    (normForm a b : QuadraticAlgebra R a b → R) = norm := (rfl)

/-- Evaluation of `QuadraticAlgebra.normForm` at `z` equals `norm z`. -/
@[simp, grind =]
theorem normForm_apply (a b : R) (z : QuadraticAlgebra R a b) :
    normForm a b z = norm z := (rfl)

/-- Coordinate expansion of the quadratic norm form:
`normForm a b z = z.re ^ 2 + b * z.re * z.im - a * z.im ^ 2`. -/
theorem normForm_apply_coords (a b : R) (z : QuadraticAlgebra R a b) :
    normForm a b z = z.re ^ 2 + b * z.re * z.im - a * z.im ^ 2 := by
  rw [normForm_apply, norm_def]
  ring

/-- The quadratic norm form satisfies the composition law `N(x * y) = N(x) * N(y)`. -/
theorem normForm_mul (a b : R) (x y : QuadraticAlgebra R a b) :
    normForm a b (x * y) = normForm a b x * normForm a b y := by
  simp only [normForm_apply, map_mul]

/-- The quadratic norm form evaluates to `1` on the multiplicative identity. -/
theorem normForm_one (a b : R) :
    normForm a b (1 : QuadraticAlgebra R a b) = 1 := by
  simp only [normForm_apply, norm_one]

/-- The quadratic norm form vanishes at `0`. -/
theorem normForm_zero (a b : R) :
    normForm a b (0 : QuadraticAlgebra R a b) = 0 := by
  simp only [normForm_apply, norm_zero]

/-- On scalars `algebraMap R _ r`, the quadratic norm form evaluates to `r ^ 2`. -/
theorem normForm_algebraMap (a b : R) (r : R) :
    normForm a b (algebraMap R (QuadraticAlgebra R a b) r) = r ^ 2 := by
  simp only [normForm_apply, norm_algebraMap]

/-- The quadratic norm form is invariant under conjugation `star`. -/
theorem normForm_star (a b : R) (z : QuadraticAlgebra R a b) :
    normForm a b (star z) = normForm a b z := by
  simp only [normForm_apply, norm_star]

/-- The quadratic norm form evaluates to `-a` on the canonical generator `ω`. -/
theorem normForm_omega (a b : R) :
    normForm a b (ω : QuadraticAlgebra R a b) = -a := by
  rw [normForm_apply_coords]
  simp

/-- The polar bilinear form of `normForm a b` is `(x, y) ↦ trace (x * star y)`. -/
theorem polar_normForm_eq_trace_mul_star (a b : R) (x y : QuadraticAlgebra R a b) :
    QuadraticMap.polar (normForm a b) x y = trace (x * star y) := by
  simp only [QuadraticMap.polar, normForm_apply, norm_def, trace_def, re_add, im_add, re_mul,
    im_mul, re_star, im_star]
  ring

/-- Symmetry of the polar bilinear form: `polar (normForm a b) x y = trace (star x * y)`. -/
theorem polar_normForm_eq_trace_star_mul (a b : R) (x y : QuadraticAlgebra R a b) :
    QuadraticMap.polar (normForm a b) x y = trace (star x * y) := by
  rw [QuadraticMap.polar_comm, polar_normForm_eq_trace_mul_star, mul_comm]

/-- Coordinate formula for the polar bilinear form of `normForm a b`. -/
theorem polar_normForm_coords (a b : R) (x y : QuadraticAlgebra R a b) :
    QuadraticMap.polar (normForm a b) x y =
      2 * x.re * y.re + b * (x.re * y.im + x.im * y.re) - 2 * a * x.im * y.im := by
  simp only [QuadraticMap.polar, normForm_apply, norm_def, re_add, im_add]
  ring

/-- In the canonical basis `(1, ω)`, the Gram matrix of the polar bilinear form of `normForm a b`
is `[[2, b], [b, -2a]]`. -/
theorem toMatrix_polarBilin_normForm (a b : R) :
    LinearMap.BilinForm.toMatrix (basis a b) (normForm a b).polarBilin =
      Matrix.of ![![(2 : R), b], ![b, -(2 * a)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.BilinForm.toMatrix_apply, polar_normForm_coords, norm_def]

/-- The determinant of the polar Gram matrix of `normForm a b` in the basis `(1, ω)` is
`-discr a b`. -/
theorem det_toMatrix_polarBilin_normForm (a b : R) :
    (LinearMap.BilinForm.toMatrix (basis a b) (normForm a b).polarBilin).det = -(discr a b) := by
  rw [toMatrix_polarBilin_normForm, Matrix.det_fin_two_of, discr_def]
  ring

private theorem matrix_nondegenerate_iff_isRegular_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) : M.Nondegenerate ↔ IsRegular M.det := by
  rw [Matrix.nondegenerate_iff_forall_vecMul_and_mulVec_eq_zero,
    isRegular_iff_mem_nonZeroDivisors, ← Matrix.nonsingular_iff_det_mem_nonZeroDivisors]
  have hmul : (∀ v, M.mulVec v = 0 → v = 0) ↔ Function.Injective M.mulVec := by
    refine ⟨fun h v w hvw ↦ sub_eq_zero.mp (h (v - w) ?_), fun h v hv ↦ h (by simpa using hv)⟩
    rw [Matrix.mulVec_sub, hvw, sub_self]
  have hvec : (∀ v, Matrix.vecMul v M = 0 → v = 0) ↔
      Function.Injective (fun v ↦ Matrix.vecMul v M) := by
    refine ⟨fun h v w hvw ↦ sub_eq_zero.mp (h (v - w) ?_), fun h v hv ↦ h (by simpa using hv)⟩
    dsimp only at hvw
    rw [Matrix.sub_vecMul, hvw, sub_self]
  rw [hmul, hvec, ← Matrix.isLeftRegular_iff_mulVec_injective,
    ← Matrix.isRightRegular_iff_vecMul_injective,
    Matrix.isLeftRegular_iff_nonsingular, Matrix.isRightRegular_iff_nonsingular, and_self]

private theorem isRegular_neg_iff (r : R) : IsRegular (-r) ↔ IsRegular r := by
  have hmul : -r = (-1 : R) * r := by ring
  rw [hmul, isRegular_mul_iff, and_iff_right (isUnit_neg_one.isRegular)]

/-- Over any commutative ring `R`, the polar bilinear form of `normForm a b` is nondegenerate if
and only if `discr a b` is regular in `R`. -/
theorem nondegenerate_polarBilin_normForm_iff (a b : R) :
    (normForm a b).polarBilin.Nondegenerate ↔ IsRegular (discr a b) := by
  change LinearMap.BilinForm.Nondegenerate (normForm a b).polarBilin ↔ IsRegular (discr a b)
  rw [← LinearMap.BilinForm.nondegenerate_toMatrix_iff (basis a b),
    matrix_nondegenerate_iff_isRegular_det, det_toMatrix_polarBilin_normForm, isRegular_neg_iff]

/-- Over any commutative ring `R`, the polar bilinear form of `normForm a b` is a perfect pairing
if and only if `discr a b` is a unit in `R`. -/
theorem isPerfPair_polarBilin_normForm_iff (a b : R) :
    (normForm a b).polarBilin.IsPerfPair ↔ IsUnit (discr a b) := by
  have hdet : (LinearMap.toMatrix₂ (basis a b) (basis a b) (normForm a b).polarBilin).det =
      -(discr a b) := det_toMatrix_polarBilin_normForm a b
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hu := (basis a b).isUnit_det_of_isPerfPair (basis a b) (normForm a b).polarBilin h
    rw [hdet, IsUnit.neg_iff] at hu
    exact hu
  · refine (basis a b).isPerfPair_of_isUnit_det (basis a b) (normForm a b).polarBilin ?_
    rw [hdet, IsUnit.neg_iff]
    exact h

/-- Any `R`-algebra isomorphism between quadratic algebras is an isometric equivalence of their
quadratic norm forms. -/
def normFormIsometryEquivOfAlgEquiv {a b a' b' : R}
    (e : QuadraticAlgebra R a b ≃ₐ[R] QuadraticAlgebra R a' b') :
    (normForm a b).IsometryEquiv (normForm a' b') where
  __ := e.toLinearEquiv
  map_app' z := by
    change normForm a' b' (e z) = normForm a b z
    rw [normForm_apply, normForm_apply]
    exact norm_algHom e.toAlgHom e.injective z

/-- Structural definitional characterization of
`QuadraticAlgebra.normFormIsometryEquivOfAlgEquiv`. -/
theorem normFormIsometryEquivOfAlgEquiv_def {a b a' b' : R}
    (e : QuadraticAlgebra R a b ≃ₐ[R] QuadraticAlgebra R a' b') :
    (normFormIsometryEquivOfAlgEquiv e).toLinearEquiv = e.toLinearEquiv := (rfl)

/-- Forward evaluation of `normFormIsometryEquivOfAlgEquiv e` agrees with `e`. -/
@[simp, grind =]
theorem normFormIsometryEquivOfAlgEquiv_apply {a b a' b' : R}
    (e : QuadraticAlgebra R a b ≃ₐ[R] QuadraticAlgebra R a' b') (z : QuadraticAlgebra R a b) :
    normFormIsometryEquivOfAlgEquiv e z = e z := (rfl)

/-- Inverse evaluation of `normFormIsometryEquivOfAlgEquiv e` agrees with `e.symm`. -/
@[simp, grind =]
theorem normFormIsometryEquivOfAlgEquiv_symm_apply {a b a' b' : R}
    (e : QuadraticAlgebra R a b ≃ₐ[R] QuadraticAlgebra R a' b') (z : QuadraticAlgebra R a' b') :
    (normFormIsometryEquivOfAlgEquiv e).symm z = e.symm z := (rfl)

end NormForm

section Diagonalization

/-- The hyperbolic product quadratic form `(u, v) ↦ u * v` on `R × R`. -/
def hyperbolicProdForm (R : Type*) [CommRing R] : QuadraticForm R (R × R) :=
  QuadraticMap.linMulLin (LinearMap.fst R R R) (LinearMap.snd R R R)

variable {R : Type*} [CommRing R]

/-- Structural definitional characterization of `QuadraticAlgebra.hyperbolicProdForm`. -/
theorem hyperbolicProdForm_def :
    hyperbolicProdForm R = QuadraticMap.linMulLin (LinearMap.fst R R R) (LinearMap.snd R R R) :=
  (rfl)

/-- Evaluation of `QuadraticAlgebra.hyperbolicProdForm` at `p` equals `p.1 * p.2`. -/
@[simp, grind =]
theorem hyperbolicProdForm_apply (p : R × R) :
    hyperbolicProdForm R p = p.1 * p.2 := (rfl)

/-- When `b = 0`, the coordinate map `z ↦ ![z.re, z.im]` is an isometric equivalence from
`normForm a 0` to the binary diagonal form `⟨1, -a⟩`. -/
def normFormIsometryEquivWeightedSumSquares (a : R) :
    (normForm a 0).IsometryEquiv (QuadraticMap.weightedSumSquares R ![(1 : R), -a]) where
  __ := linearEquivTuple a 0
  map_app' z := by
    change QuadraticMap.weightedSumSquares R ![(1 : R), -a] (linearEquivTuple a 0 z) =
      normForm a 0 z
    rw [linearEquivTuple_apply, weightedSumSquares_apply, Fin.sum_univ_two, normForm_apply_coords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring

/-- Structural definitional characterization of `normFormIsometryEquivWeightedSumSquares`. -/
theorem normFormIsometryEquivWeightedSumSquares_def (a : R) :
    (normFormIsometryEquivWeightedSumSquares a).toLinearEquiv = linearEquivTuple a 0 := (rfl)

/-- Forward evaluation of `normFormIsometryEquivWeightedSumSquares a` sends `z` to `![z.re, z.im]`.
-/
@[simp, grind =]
theorem normFormIsometryEquivWeightedSumSquares_apply (a : R) (z : QuadraticAlgebra R a 0) :
    normFormIsometryEquivWeightedSumSquares a z = ![z.re, z.im] := (rfl)

/-- Inverse evaluation of `normFormIsometryEquivWeightedSumSquares a` sends `v` to `⟨v 0, v 1⟩`. -/
@[simp, grind =]
theorem normFormIsometryEquivWeightedSumSquares_symm_apply (a : R) (v : Fin 2 → R) :
    (normFormIsometryEquivWeightedSumSquares a).symm v = ⟨v 0, v 1⟩ := (rfl)

/-- When `b = 0`, `normForm a 0` is equivalent to the diagonal form `⟨1, -a⟩`. -/
theorem equivalent_normForm_weightedSumSquares (a : R) :
    (normForm a 0).Equivalent (QuadraticMap.weightedSumSquares R ![(1 : R), -a]) :=
  ⟨normFormIsometryEquivWeightedSumSquares a⟩

/-- When `2` is invertible in `R`, `normForm a b` is isometrically equivalent to the diagonal form
`⟨1, -discr a b⟩`, obtained by completing the square via `algEquivDiscrZero a b`. -/
def normFormIsometryEquivDiscr [Invertible (2 : R)] (a b : R) :
    (normForm a b).IsometryEquiv (QuadraticMap.weightedSumSquares R ![(1 : R), -(discr a b)]) :=
  (normFormIsometryEquivOfAlgEquiv (algEquivDiscrZero a b)).trans
    (normFormIsometryEquivWeightedSumSquares (discr a b))

/-- Structural definitional characterization of `normFormIsometryEquivDiscr`. -/
theorem normFormIsometryEquivDiscr_def [Invertible (2 : R)] (a b : R) :
    normFormIsometryEquivDiscr a b =
      (normFormIsometryEquivOfAlgEquiv (algEquivDiscrZero a b)).trans
        (normFormIsometryEquivWeightedSumSquares (discr a b)) := (rfl)

/-- Forward evaluation formula for `normFormIsometryEquivDiscr a b` in coordinates. -/
@[simp, grind =]
theorem normFormIsometryEquivDiscr_apply [Invertible (2 : R)] (a b : R)
    (z : QuadraticAlgebra R a b) :
    normFormIsometryEquivDiscr a b z = ![z.re + ⅟(2 : R) * b * z.im, ⅟(2 : R) * z.im] := by
  change normFormIsometryEquivWeightedSumSquares (discr a b)
      (normFormIsometryEquivOfAlgEquiv (algEquivDiscrZero a b) z) =
    ![z.re + ⅟(2 : R) * b * z.im, ⅟(2 : R) * z.im]
  rw [normFormIsometryEquivWeightedSumSquares_apply, normFormIsometryEquivOfAlgEquiv_apply,
    algEquivDiscrZero_re, algEquivDiscrZero_im]

/-- Inverse evaluation formula for `normFormIsometryEquivDiscr a b` in coordinates. -/
@[simp, grind =]
theorem normFormIsometryEquivDiscr_symm_apply [Invertible (2 : R)] (a b : R) (v : Fin 2 → R) :
    (normFormIsometryEquivDiscr a b).symm v = ⟨v 0 - b * v 1, 2 * v 1⟩ := by
  rw [IsometryEquiv.symm_apply_eq, normFormIsometryEquivDiscr_apply]
  have h2 : ⅟(2 : R) * (2 : R) = 1 := invOf_mul_self (2 : R)
  ext i
  fin_cases i
  · change v 0 = v 0 - b * v 1 + ⅟(2 : R) * b * (2 * v 1)
    linear_combination -b * v 1 * h2
  · change v 1 = ⅟(2 : R) * (2 * v 1)
    linear_combination -v 1 * h2

/-- When `2` is invertible in `R`, `normForm a b` is equivalent to the diagonal form
`⟨1, -discr a b⟩`. -/
theorem equivalent_normForm_weightedSumSquares_discr [Invertible (2 : R)] (a b : R) :
    (normForm a b).Equivalent (QuadraticMap.weightedSumSquares R ![(1 : R), -(discr a b)]) :=
  ⟨normFormIsometryEquivDiscr a b⟩

/-- The idempotent splitting `algEquivProdOfIdempotent` is an isometric equivalence from
`normForm 0 1` to the hyperbolic product form `(u, v) ↦ u * v`. -/
def normFormIdempotentIsometryEquiv :
    (normForm (0 : R) 1).IsometryEquiv (hyperbolicProdForm R) where
  __ := algEquivProdOfIdempotent.toLinearEquiv
  map_app' z := by
    change hyperbolicProdForm R (algEquivProdOfIdempotent z) = normForm (0 : R) 1 z
    rw [algEquivProdOfIdempotent_apply, hyperbolicProdForm_apply, normForm_apply_coords]
    ring

/-- Structural definitional characterization of `normFormIdempotentIsometryEquiv`. -/
theorem normFormIdempotentIsometryEquiv_def :
    (normFormIdempotentIsometryEquiv (R := R)).toLinearEquiv =
      algEquivProdOfIdempotent.toLinearEquiv := (rfl)

/-- Forward evaluation of `normFormIdempotentIsometryEquiv` sends `z` to `(z.re + z.im, z.re)`. -/
@[simp, grind =]
theorem normFormIdempotentIsometryEquiv_apply (z : QuadraticAlgebra R 0 1) :
    normFormIdempotentIsometryEquiv z = (z.re + z.im, z.re) := by
  change algEquivProdOfIdempotent z = (z.re + z.im, z.re)
  exact algEquivProdOfIdempotent_apply z

/-- Inverse evaluation of `normFormIdempotentIsometryEquiv` sends `p` to `⟨p.2, p.1 - p.2⟩`. -/
@[simp, grind =]
theorem normFormIdempotentIsometryEquiv_symm_apply (p : R × R) :
    (normFormIdempotentIsometryEquiv (R := R)).symm p = ⟨p.2, p.1 - p.2⟩ := by
  change (algEquivProdOfIdempotent (R := R)).symm p = ⟨p.2, p.1 - p.2⟩
  exact algEquivProdOfIdempotent_symm_apply p

/-- If `X² - b X - a` splits as `(X - r)(X - s)` with `r - s` a unit in `R`, then `normForm a b`
is isometrically equivalent to the hyperbolic product form `(u, v) ↦ u * v` via
`algEquivProdOfRoots`. -/
noncomputable def normFormRootsIsometryEquiv {a b : R} (r s : R)
    (h : IsUnit (r - s)) (ha : a = -(r * s)) (hb : b = r + s) :
    (normForm a b).IsometryEquiv (hyperbolicProdForm R) where
  __ := (algEquivProdOfRoots r s h ha hb).toLinearEquiv
  map_app' z := by
    change hyperbolicProdForm R (algEquivProdOfRoots r s h ha hb z) = normForm a b z
    rw [algEquivProdOfRoots_apply, hyperbolicProdForm_apply, normForm_apply_coords]
    linear_combination z.im ^ 2 * ha - z.re * z.im * hb

/-- Structural definitional characterization of `normFormRootsIsometryEquiv`. -/
theorem normFormRootsIsometryEquiv_def {a b : R} (r s : R)
    (h : IsUnit (r - s)) (ha : a = -(r * s)) (hb : b = r + s) :
    (normFormRootsIsometryEquiv r s h ha hb).toLinearEquiv =
      (algEquivProdOfRoots r s h ha hb).toLinearEquiv := (rfl)

/-- Forward evaluation of `normFormRootsIsometryEquiv` sends `z` to
`(z.re + r * z.im, z.re + s * z.im)`. -/
@[simp, grind =]
theorem normFormRootsIsometryEquiv_apply {a b : R} (r s : R)
    (h : IsUnit (r - s)) (ha : a = -(r * s)) (hb : b = r + s) (z : QuadraticAlgebra R a b) :
    normFormRootsIsometryEquiv r s h ha hb z = (z.re + r * z.im, z.re + s * z.im) := by
  change algEquivProdOfRoots r s h ha hb z = (z.re + r * z.im, z.re + s * z.im)
  exact algEquivProdOfRoots_apply r s h ha hb z

/-- Inverse evaluation formula for `normFormRootsIsometryEquiv` in coordinates. -/
@[simp, grind =]
theorem normFormRootsIsometryEquiv_symm_apply {a b : R} (r s : R)
    (h : IsUnit (r - s)) (ha : a = -(r * s)) (hb : b = r + s) (p : R × R) :
    (normFormRootsIsometryEquiv r s h ha hb).symm p =
      ⟨(r * p.2 - s * p.1) * (h.unit⁻¹ : Rˣ), (p.1 - p.2) * (h.unit⁻¹ : Rˣ)⟩ := by
  change (algEquivProdOfRoots r s h ha hb).symm p = _
  exact algEquivProdOfRoots_symm_apply r s h ha hb p

end Diagonalization

section Anisotropy

/-- Over a field `K` (of arbitrary characteristic), `normForm a b` is anisotropic if and only if
`QuadraticAlgebra K a b` is a field. -/
theorem anisotropic_normForm_iff_isField {K : Type*} [Field K] (a b : K) :
    (normForm a b).Anisotropic ↔ IsField (QuadraticAlgebra K a b) := by
  constructor
  · intro h
    refine
      { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
        mul_comm := mul_comm
        mul_inv_cancel := fun {z} hz ↦ ?_ }
    have hnz : norm z ≠ 0 := fun h0 ↦ hz (h z h0)
    have hunit : IsUnit z := isUnit_iff_norm_isUnit.mpr (isUnit_iff_ne_zero.mpr hnz)
    obtain ⟨u, rfl⟩ := hunit
    exact ⟨(u⁻¹ : (QuadraticAlgebra K a b)ˣ), u.mul_inv⟩
  · intro hf z hz
    by_contra hne
    obtain ⟨w, hw⟩ := hf.mul_inv_cancel hne
    have h1 : (1 : K) = 0 := by
      have hmul := congrArg norm hw
      rw [normForm_apply] at hz
      rw [map_mul, hz, zero_mul, norm_one] at hmul
      exact hmul.symm
    exact one_ne_zero h1

/-- Over a field `K` (of arbitrary characteristic), `normForm a b` is anisotropic if and only if
`r ^ 2 ≠ a + b * r` for every `r : K`. -/
theorem anisotropic_normForm_iff_forall_sq_ne {K : Type*} [Field K] (a b : K) :
    (normForm a b).Anisotropic ↔ ∀ r : K, r ^ 2 ≠ a + b * r := by
  constructor
  · intro h r hr
    have hz : normForm a b (⟨r, -1⟩ : QuadraticAlgebra K a b) = 0 := by
      rw [normForm_apply_coords]
      linear_combination hr
    have h0 := h ⟨r, -1⟩ hz
    exact neg_ne_zero.mpr one_ne_zero (congrArg im h0)
  · intro h
    have : Fact (∀ r : K, r ^ 2 ≠ a + b * r) := ⟨h⟩
    intro z hz
    exact norm_eq_zero_iff_eq_zero.mp (normForm_apply a b z ▸ hz)

/-- Over a field `K` (of arbitrary characteristic), `normForm a 0` is anisotropic if and only if
`a` is not a square in `K`. -/
theorem anisotropic_normForm_zero_iff {K : Type*} [Field K] (a : K) :
    (normForm a 0).Anisotropic ↔ ¬ IsSquare a := by
  rw [anisotropic_normForm_iff_isField, isField_iff_not_isSquare]

/-- Over a field `K` with `2 ≠ 0`, `normForm a b` is anisotropic if and only if `discr a b` is not
a square in `K`. -/
theorem anisotropic_normForm_iff_not_isSquare_discr {K : Type*} [Field K] [NeZero (2 : K)]
    (a b : K) : (normForm a b).Anisotropic ↔ ¬ IsSquare (discr a b) := by
  rw [anisotropic_normForm_iff_isField, isField_iff_not_isSquare_discr]

/-- Over a strictly ordered commutative ring `R`, if `discr a b < 0` then `normForm a b z > 0` for
every nonzero `z : QuadraticAlgebra R a b`. -/
theorem normForm_pos_of_discr_neg {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {a b : R} (h : discr a b < 0) {z : QuadraticAlgebra R a b} (hz : z ≠ 0) :
    0 < normForm a b z := by
  rw [normForm_apply]
  have hnn : 0 ≤ norm z := norm_nonneg_of_discr_nonpos h.le z
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ hz ?_)
  have h4 : 0 = trace z ^ 2 - discr a b * z.im ^ 2 := by
    have := four_mul_norm_eq z
    rw [h0, mul_zero] at this
    exact this
  have him : z.im = 0 := by
    by_contra him_ne
    have hpos_im : 0 < z.im ^ 2 := sq_pos_of_ne_zero him_ne
    have hneg_prod : discr a b * z.im ^ 2 < 0 := mul_neg_of_neg_of_pos h hpos_im
    have htr_nn : 0 ≤ trace z ^ 2 := sq_nonneg (trace z)
    have hpos_rhs : 0 < trace z ^ 2 - discr a b * z.im ^ 2 :=
      sub_pos.mpr (lt_of_lt_of_le hneg_prod htr_nn)
    exact hpos_rhs.ne h4
  have hre : z.re = 0 := by
    rw [norm_def, him, mul_zero, mul_zero, add_zero, sub_zero] at h0
    exact mul_self_eq_zero.mp h0
  exact QuadraticAlgebra.ext hre him

/-- Over a strictly ordered commutative ring `R`, a negative discriminant makes `normForm a b`
anisotropic. -/
theorem anisotropic_normForm_of_discr_neg {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {a b : R} (h : discr a b < 0) :
    (normForm a b).Anisotropic := by
  intro z hz
  by_contra hne
  exact (normForm_pos_of_discr_neg h hne).ne' hz

end Anisotropy

section ConstructiveUnits

variable {R : Type*} [CommRing R] {a b : R}

/-- Explicit choice-free construction of a unit in `(QuadraticAlgebra R a b)ˣ` from an element
`z : QuadraticAlgebra R a b` whose norm equals a unit `u : Rˣ`, with explicit inverse
`(↑u⁻¹ : R) • star z`. -/
def unitOfNormUnit (z : QuadraticAlgebra R a b) (u : Rˣ) (hu : (u : R) = norm z) :
    (QuadraticAlgebra R a b)ˣ where
  val := z
  inv := (↑u⁻¹ : R) • star z
  val_inv := by
    rw [Algebra.mul_smul_comm, ← algebraMap_norm_eq_mul_star, ← hu, Algebra.smul_def,
      ← map_mul, Units.inv_mul, map_one]
  inv_val := by
    rw [mul_comm, Algebra.mul_smul_comm, ← algebraMap_norm_eq_mul_star, ← hu, Algebra.smul_def,
      ← map_mul, Units.inv_mul, map_one]

/-- Explicit characterization of the forward and inverse values of `unitOfNormUnit`. -/
theorem unitOfNormUnit_def (z : QuadraticAlgebra R a b) (u : Rˣ) (hu : (u : R) = norm z) :
    (unitOfNormUnit z u hu : QuadraticAlgebra R a b) = z ∧
      (↑(unitOfNormUnit z u hu)⁻¹ : QuadraticAlgebra R a b) = (↑u⁻¹ : R) • star z :=
  ⟨rfl, rfl⟩

/-- The underlying element of `unitOfNormUnit z u hu` is `z`. -/
@[simp, grind =]
theorem val_unitOfNormUnit (z : QuadraticAlgebra R a b) (u : Rˣ) (hu : (u : R) = norm z) :
    (unitOfNormUnit z u hu : QuadraticAlgebra R a b) = z := by rfl

/-- The underlying element of `(unitOfNormUnit z u hu)⁻¹` is `(↑u⁻¹ : R) • star z`. -/
@[simp, grind =]
theorem val_inv_unitOfNormUnit (z : QuadraticAlgebra R a b) (u : Rˣ) (hu : (u : R) = norm z) :
    (↑(unitOfNormUnit z u hu)⁻¹ : QuadraticAlgebra R a b) = (↑u⁻¹ : R) • star z := by rfl

/-- Applying `Units.map norm` to `unitOfNormUnit z u hu` recovers `u`. -/
@[simp, grind =]
theorem map_norm_unitOfNormUnit (z : QuadraticAlgebra R a b) (u : Rˣ) (hu : (u : R) = norm z) :
    Units.map norm (unitOfNormUnit z u hu) = u :=
  Units.ext hu.symm

/-- Reconstructing a unit from its value and its unit norm recovers the original unit `w`. -/
@[simp]
theorem unitOfNormUnit_map_norm (w : (QuadraticAlgebra R a b)ˣ) :
    unitOfNormUnit (w : QuadraticAlgebra R a b) (Units.map norm w) rfl = w :=
  Units.ext rfl

/-- Explicit inverse formula for any unit `w : (QuadraticAlgebra R a b)ˣ`: its inverse in
`QuadraticAlgebra R a b` equals `(↑(Units.map norm w)⁻¹ : R) • star (w : QuadraticAlgebra R a b)`.
-/
theorem coe_inv_unit (w : (QuadraticAlgebra R a b)ˣ) :
    (↑w⁻¹ : QuadraticAlgebra R a b) =
      (↑(Units.map norm w)⁻¹ : R) • star (w : QuadraticAlgebra R a b) := by
  conv_lhs => rw [← unitOfNormUnit_map_norm w]
  rfl

/-- Real coordinate of the inverse of a unit `w : (QuadraticAlgebra R a b)ˣ`. -/
theorem re_coe_inv_unit (w : (QuadraticAlgebra R a b)ˣ) :
    (↑w⁻¹ : QuadraticAlgebra R a b).re =
      (↑(Units.map norm w)⁻¹ : R) *
        ((w : QuadraticAlgebra R a b).re + b * (w : QuadraticAlgebra R a b).im) := by
  rw [coe_inv_unit]; simp [smul_eq_mul]

/-- Imaginary coordinate of the inverse of a unit `w : (QuadraticAlgebra R a b)ˣ`. -/
theorem im_coe_inv_unit (w : (QuadraticAlgebra R a b)ˣ) :
    (↑w⁻¹ : QuadraticAlgebra R a b).im =
      -((↑(Units.map norm w)⁻¹ : R) * (w : QuadraticAlgebra R a b).im) := by
  rw [coe_inv_unit]; simp [smul_eq_mul]

/-- Constructive multiplicative isomorphism identifying the unitary group
`unitary (QuadraticAlgebra R a b)` with the kernel of `Units.map norm` on
`(QuadraticAlgebra R a b)ˣ`, i.e., the subgroup of norm-one units. -/
def unitaryMulEquivKerNorm (a b : R) :
    unitary (QuadraticAlgebra R a b) ≃*
      (Units.map (norm (R := R) (a := a) (b := b))).ker where
  toFun z := ⟨Unitary.toUnits z, Units.ext (norm_eq_one_iff_mem_unitary.mpr z.prop)⟩
  invFun w :=
    ⟨((w : (QuadraticAlgebra R a b)ˣ) : QuadraticAlgebra R a b),
      norm_eq_one_iff_mem_unitary.mp (congrArg Units.val (MonoidHom.mem_ker.mp w.prop))⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' _ _ := Subtype.ext (Units.ext rfl)

/-- Explicit formula for `unitaryMulEquivKerNorm` in `(QuadraticAlgebra R a b)ˣ`. -/
theorem unitaryMulEquivKerNorm_def (a b : R) (z : unitary (QuadraticAlgebra R a b)) :
    (unitaryMulEquivKerNorm a b z : (QuadraticAlgebra R a b)ˣ) = Unitary.toUnits z := by rfl

/-- Underlying unit of `unitaryMulEquivKerNorm a b z` equals `Unitary.toUnits z`. -/
@[simp, grind =]
theorem coe_unitaryMulEquivKerNorm (z : unitary (QuadraticAlgebra R a b)) :
    (unitaryMulEquivKerNorm a b z : (QuadraticAlgebra R a b)ˣ) = Unitary.toUnits z := by rfl

/-- Underlying quadratic-algebra element of `unitaryMulEquivKerNorm a b z` is `z`. -/
@[grind =]
theorem val_coe_unitaryMulEquivKerNorm (z : unitary (QuadraticAlgebra R a b)) :
    ((unitaryMulEquivKerNorm a b z : (QuadraticAlgebra R a b)ˣ) : QuadraticAlgebra R a b) = z := by
  rfl

/-- Underlying quadratic-algebra element of `(unitaryMulEquivKerNorm a b).symm w` is `w`. -/
@[simp, grind =]
theorem coe_unitaryMulEquivKerNorm_symm
    (w : (Units.map (norm (R := R) (a := a) (b := b))).ker) :
    (↑((unitaryMulEquivKerNorm a b).symm w) : QuadraticAlgebra R a b) =
      ((w : (QuadraticAlgebra R a b)ˣ) : QuadraticAlgebra R a b) := by rfl

end ConstructiveUnits

section Hilbert90

variable {R : Type*} [CommRing R]

/-- For every unit `u` of `QuadraticAlgebra R a b`, the Hilbert 90 ratio `u * (star u)⁻¹` lies
in the unitary subgroup `unitary (QuadraticAlgebra R a b)`. -/
theorem mul_inv_star_mem_unitary {a b : R} (u : (QuadraticAlgebra R a b)ˣ) :
    (u : QuadraticAlgebra R a b) * ((star u)⁻¹ : (QuadraticAlgebra R a b)ˣ) ∈
      unitary (QuadraticAlgebra R a b) := by
  have h : ((u * (star u)⁻¹ : (QuadraticAlgebra R a b)ˣ) : QuadraticAlgebra R a b) ∈
      unitary (QuadraticAlgebra R a b) :=
    (Units.mul_inv_mem_unitary u (star u)).mpr (by simp [mul_comm])
  simpa only [Units.val_mul] using h

/-- The **Hilbert 90 homomorphism** `(QuadraticAlgebra R a b)ˣ →* unitary (QuadraticAlgebra R a b)`
sending a unit `u` to `u * (star u)⁻¹`. -/
def hilbert90Hom (a b : R) :
    (QuadraticAlgebra R a b)ˣ →* unitary (QuadraticAlgebra R a b) where
  toFun u :=
    ⟨(u : QuadraticAlgebra R a b) * ((star u)⁻¹ : (QuadraticAlgebra R a b)ˣ),
      mul_inv_star_mem_unitary u⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' u v := by
    apply Subtype.ext
    simp only [Submonoid.coe_mul, Units.val_mul, star_mul, mul_inv_rev]
    ring

/-- Subtype-level definitional characterization of `QuadraticAlgebra.hilbert90Hom`. -/
theorem hilbert90Hom_def (a b : R) (u : (QuadraticAlgebra R a b)ˣ) :
    hilbert90Hom a b u =
      ⟨(u : QuadraticAlgebra R a b) * ((star u)⁻¹ : (QuadraticAlgebra R a b)ˣ),
        mul_inv_star_mem_unitary u⟩ := (rfl)

/-- Underlying quadratic-algebra element of `hilbert90Hom a b u` is `u * (star u)⁻¹`. -/
@[simp, grind =]
theorem coe_hilbert90Hom (a b : R) (u : (QuadraticAlgebra R a b)ˣ) :
    (hilbert90Hom a b u : QuadraticAlgebra R a b) =
      (u : QuadraticAlgebra R a b) * ((star u)⁻¹ : (QuadraticAlgebra R a b)ˣ) := (rfl)

/-- A unit `u` lies in the kernel of `hilbert90Hom a b` if and only if `star u = u`. -/
theorem mem_ker_hilbert90Hom_iff_star_eq_self (a b : R) (u : (QuadraticAlgebra R a b)ˣ) :
    u ∈ (hilbert90Hom a b).ker ↔ star (u : QuadraticAlgebra R a b) = u := by
  rw [MonoidHom.mem_ker, Subtype.ext_iff, OneMemClass.coe_one, coe_hilbert90Hom]
  constructor
  · intro h
    have hmul := congrArg (· * star (u : QuadraticAlgebra R a b)) h
    rw [one_mul, mul_assoc, ← Units.coe_star, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      mul_one] at hmul
    exact hmul.symm
  · intro h
    have hsu : star u = u := Units.ext (by simpa only [Units.coe_star] using h)
    rw [hsu, ← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- When `discr a b` is regular in `R`, the kernel of `hilbert90Hom a b` consists precisely of the
units with vanishing imaginary part. -/
theorem mem_ker_hilbert90Hom_iff_im_eq_zero_of_isRegular_discr {a b : R}
    (hd : IsRegular (discr a b)) (u : (QuadraticAlgebra R a b)ˣ) :
    u ∈ (hilbert90Hom a b).ker ↔ (u : QuadraticAlgebra R a b).im = 0 := by
  rw [mem_ker_hilbert90Hom_iff_star_eq_self]
  constructor
  · intro h
    have hre : (u : QuadraticAlgebra R a b).re + b * (u : QuadraticAlgebra R a b).im =
        (u : QuadraticAlgebra R a b).re := by
      simpa only [re_star] using congrArg re h
    have him : -(u : QuadraticAlgebra R a b).im = (u : QuadraticAlgebra R a b).im := by
      simpa only [im_star] using congrArg im h
    have hbim : b * (u : QuadraticAlgebra R a b).im = 0 := by linear_combination hre
    have h2im : 2 * (u : QuadraticAlgebra R a b).im = 0 := by linear_combination -him
    have hdim : discr a b * (u : QuadraticAlgebra R a b).im = 0 := by
      rw [discr_def]
      linear_combination b * hbim + 2 * a * h2im
    exact hd.left (by simpa only [mul_zero] using hdim)
  · intro him
    ext
    · simp [re_star, him]
    · simp [im_star, him]

/-- When `discr a b` is regular in `R`, the kernel of `hilbert90Hom a b` equals the image of `Rˣ`
inside `(QuadraticAlgebra R a b)ˣ`. -/
theorem ker_hilbert90Hom_eq_range_unitsMap {a b : R} (hd : IsRegular (discr a b)) :
    (hilbert90Hom a b).ker =
      (Units.map (algebraMap R (QuadraticAlgebra R a b) : R →* QuadraticAlgebra R a b)).range := by
  ext u
  rw [mem_ker_hilbert90Hom_iff_im_eq_zero_of_isRegular_discr hd, MonoidHom.mem_range]
  constructor
  · intro him
    have hnorm : IsUnit (norm (u : QuadraticAlgebra R a b)) := isUnit_iff_norm_isUnit.mp u.isUnit
    have hsq : norm (u : QuadraticAlgebra R a b) = (u : QuadraticAlgebra R a b).re ^ 2 := by
      rw [norm_def, him]
      ring
    rw [hsq] at hnorm
    have hre : IsUnit (u : QuadraticAlgebra R a b).re :=
      isUnit_of_mul_isUnit_left (by simpa only [pow_two] using hnorm)
    refine ⟨hre.unit, Units.ext ?_⟩
    ext
    · simp
    · simp [him]
  · rintro ⟨r, rfl⟩
    simp

/-- **Characteristic-free quadratic Hilbert's Theorem 90** in field form: in a quadratic field
extension `QuadraticAlgebra K a b` (of arbitrary characteristic), every element of norm `1` has the
form `z / star z` for some nonzero `z`. -/
theorem exists_div_star_eq_of_norm_eq_one {K : Type*} [Field K] {a b : K}
    [Fact (∀ r : K, r ^ 2 ≠ a + b * r)] {u : QuadraticAlgebra K a b} (hu : norm u = 1) :
    ∃ z : QuadraticAlgebra K a b, z ≠ 0 ∧ z / star z = u := by
  have hmul_star : u * star u = 1 := by
    rw [← algebraMap_norm_eq_mul_star, hu, map_one]
  by_cases hneg : u = -1
  · by_cases h2 : (2 : K) = 0
    · refine ⟨1, one_ne_zero, ?_⟩
      rw [star_one, div_one, hneg]
      ext
      · simp only [re_one, re_neg]
        linear_combination h2
      · simp
    · have hdiff_ne : (ω - star ω : QuadraticAlgebra K a b) ≠ 0 := by
        intro h0
        have him := congrArg im h0
        simp only [im_sub, im_omega, im_star, im_zero] at him
        exact h2 (by linear_combination him)
      refine ⟨ω - star ω, hdiff_ne, ?_⟩
      have hstar : star (ω - star ω : QuadraticAlgebra K a b) = -(ω - star ω) := by
        rw [star_sub, star_star, neg_sub]
      rw [hstar, div_neg, div_self hdiff_ne, hneg]
  · have hz : u + 1 ≠ 0 := by
      intro h0
      exact hneg (eq_neg_of_add_eq_zero_left h0)
    refine ⟨u + 1, hz, ?_⟩
    have hstar_ne : star (u + 1) ≠ 0 := by
      intro h0
      exact hz (by simpa only [star_star, star_zero] using congrArg star h0)
    rw [div_eq_iff hstar_ne, star_add, star_one, mul_add, mul_one, hmul_star, add_comm]

/-- **Characteristic-free quadratic Hilbert's Theorem 90**: over a field `K` with no root of
`X ^ 2 - b * X - a`, the homomorphism `hilbert90Hom a b : (QuadraticAlgebra K a b)ˣ →* unitary _`
is surjective. -/
theorem surjective_hilbert90Hom {K : Type*} [Field K] (a b : K)
    [Fact (∀ r : K, r ^ 2 ≠ a + b * r)] :
    Function.Surjective (hilbert90Hom (R := K) a b) := by
  intro u
  have hu : norm (u : QuadraticAlgebra K a b) = 1 := norm_eq_one_iff_mem_unitary.mpr u.property
  obtain ⟨z, hz, hdiv⟩ := exists_div_star_eq_of_norm_eq_one hu
  refine ⟨Units.mk0 z hz, ?_⟩
  apply Subtype.ext
  rw [coe_hilbert90Hom]
  have hstar_ne : star z ≠ 0 := by
    intro h0
    exact hz (by simpa only [star_star, star_zero] using congrArg star h0)
  have hinv_coe :
      (((star (Units.mk0 z hz))⁻¹ : (QuadraticAlgebra K a b)ˣ) : QuadraticAlgebra K a b) =
        (star z)⁻¹ := by
    have hsu :
        star z = ((star (Units.mk0 z hz) : (QuadraticAlgebra K a b)ˣ) :
          QuadraticAlgebra K a b) := by
      rw [Units.coe_star, Units.val_mk0]
    apply mul_left_cancel₀ hstar_ne
    rw [mul_inv_cancel₀ hstar_ne, hsu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [Units.val_mk0, hinv_coe, ← div_eq_mul_inv, hdiv]

/-- **Quadratic Hilbert's Theorem 90 quotient isomorphism**: when `QuadraticAlgebra K a b` is a
separable quadratic field extension (`discr a b ≠ 0`), `hilbert90Hom a b` induces a group
isomorphism `(QuadraticAlgebra K a b)ˣ ⧸ Kˣ ≃* unitary (QuadraticAlgebra K a b)`. -/
noncomputable def unitsQuotientEquivUnitary {K : Type*} [Field K] (a b : K)
    [Fact (∀ r : K, r ^ 2 ≠ a + b * r)] (hd : discr a b ≠ 0) :
    (QuadraticAlgebra K a b)ˣ ⧸
        (Units.map (algebraMap K (QuadraticAlgebra K a b) : K →* QuadraticAlgebra K a b)).range ≃*
      unitary (QuadraticAlgebra K a b) :=
  (QuotientGroup.quotientMulEquivOfEq
      (ker_hilbert90Hom_eq_range_unitsMap (IsRegular.of_ne_zero hd)).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (hilbert90Hom a b) (surjective_hilbert90Hom a b))

/-- Structural definitional characterization of `QuadraticAlgebra.unitsQuotientEquivUnitary`. -/
theorem unitsQuotientEquivUnitary_def {K : Type*} [Field K] (a b : K)
    [Fact (∀ r : K, r ^ 2 ≠ a + b * r)] (hd : discr a b ≠ 0) :
    unitsQuotientEquivUnitary a b hd =
      (QuotientGroup.quotientMulEquivOfEq
          (ker_hilbert90Hom_eq_range_unitsMap (IsRegular.of_ne_zero hd)).symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective (hilbert90Hom a b)
          (surjective_hilbert90Hom a b)) := (rfl)

/-- Applying `unitsQuotientEquivUnitary a b hd` to the coset of `u` yields `hilbert90Hom a b u`. -/
@[simp, grind =]
theorem unitsQuotientEquivUnitary_mk {K : Type*} [Field K] (a b : K)
    [Fact (∀ r : K, r ^ 2 ≠ a + b * r)] (hd : discr a b ≠ 0) (u : (QuadraticAlgebra K a b)ˣ) :
    unitsQuotientEquivUnitary a b hd (QuotientGroup.mk u) = hilbert90Hom a b u := by
  change QuotientGroup.quotientKerEquivOfSurjective (hilbert90Hom a b)
      (surjective_hilbert90Hom a b)
      (QuotientGroup.quotientMulEquivOfEq
        (ker_hilbert90Hom_eq_range_unitsMap (IsRegular.of_ne_zero hd)).symm
        (QuotientGroup.mk u)) = hilbert90Hom a b u
  rw [QuotientGroup.quotientMulEquivOfEq_mk]
  exact QuotientGroup.kerLift_mk (hilbert90Hom a b) u

/-- Inverse characterization of `QuadraticAlgebra.unitsQuotientEquivUnitary`: the inverse maps `v`
to the coset of `u` if and only if `hilbert90Hom a b u = v`. -/
theorem unitsQuotientEquivUnitary_symm_eq_mk_iff {K : Type*} [Field K] (a b : K)
    [Fact (∀ r : K, r ^ 2 ≠ a + b * r)] (hd : discr a b ≠ 0)
    (v : unitary (QuadraticAlgebra K a b)) (u : (QuadraticAlgebra K a b)ˣ) :
    (unitsQuotientEquivUnitary a b hd).symm v = QuotientGroup.mk u ↔ hilbert90Hom a b u = v := by
  rw [MulEquiv.symm_apply_eq, unitsQuotientEquivUnitary_mk, eq_comm]

end Hilbert90

section Witnesses

/-- Concrete non-vacuity and non-tautology witness over `ℚ`: `normForm (-1) 0` is anisotropic,
whereas `normForm 1 0` is isotropic with nonzero null vector `⟨1, 1⟩`. -/
theorem rat_anisotropic_and_isotropic_witness :
    (normForm (-1 : ℚ) 0).Anisotropic ∧
      ¬ (normForm (1 : ℚ) 0).Anisotropic ∧
      (⟨1, 1⟩ : QuadraticAlgebra ℚ 1 0) ≠ 0 ∧
      normForm (1 : ℚ) 0 ⟨1, 1⟩ = 0 := by
  have h0 : normForm (1 : ℚ) 0 ⟨1, 1⟩ = 0 := by
    rw [normForm_apply_coords]
    norm_num
  refine ⟨?_, ?_, ?_, h0⟩
  · exact anisotropic_normForm_of_discr_neg (by rw [discr_def]; norm_num)
  · intro h
    have h1 := h ⟨1, 1⟩ h0
    exact one_ne_zero (congrArg re h1)
  · intro h
    exact one_ne_zero (congrArg re h)

/-- Concrete witness for quadratic Hilbert's Theorem 90 over `ℚ(i) = QuadraticAlgebra ℚ (-1) 0`:
the unit `z = ⟨2, 1⟩` maps under `hilbert90Hom (-1) 0` to `⟨3 / 5, 4 / 5⟩` with norm `1` (and, in
field form, `z / star z = ⟨3 / 5, 4 / 5⟩`). -/
theorem rat_hilbert90_witness :
    ∃ _ : Fact (∀ r : ℚ, r ^ 2 ≠ (-1 : ℚ) + 0 * r),
      ∃ z : (QuadraticAlgebra ℚ (-1) 0)ˣ,
        (z : QuadraticAlgebra ℚ (-1) 0) = ⟨2, 1⟩ ∧
        (hilbert90Hom (-1 : ℚ) 0 z : QuadraticAlgebra ℚ (-1) 0) =
          ⟨(3 : ℚ) / 5, (4 : ℚ) / 5⟩ ∧
        norm (⟨(3 : ℚ) / 5, (4 : ℚ) / 5⟩ : QuadraticAlgebra ℚ (-1) 0) = 1 ∧
        (z : QuadraticAlgebra ℚ (-1) 0) / star (z : QuadraticAlgebra ℚ (-1) 0) =
          ⟨(3 : ℚ) / 5, (4 : ℚ) / 5⟩ := by
  have hfact : Fact (∀ r : ℚ, r ^ 2 ≠ (-1 : ℚ) + 0 * r) :=
    ⟨fun r hr ↦ by
      have hsq : (0 : ℚ) ≤ r ^ 2 := sq_nonneg r
      rw [hr] at hsq
      norm_num at hsq⟩
  have hz_norm : IsUnit (norm (⟨2, 1⟩ : QuadraticAlgebra ℚ (-1) 0)) := by
    rw [norm_def]
    norm_num
  have hzu : IsUnit (⟨2, 1⟩ : QuadraticAlgebra ℚ (-1) 0) := isUnit_iff_norm_isUnit.mpr hz_norm
  refine ⟨hfact, hzu.unit, hzu.unit_spec, ?_, ?_, ?_⟩
  · have hstar_eq :
        (((star hzu.unit)⁻¹ : (QuadraticAlgebra ℚ (-1) 0)ˣ) : QuadraticAlgebra ℚ (-1) 0) =
          ⟨(2 : ℚ) / 5, (1 : ℚ) / 5⟩ := by
      have hmul :
          star (⟨2, 1⟩ : QuadraticAlgebra ℚ (-1) 0) * ⟨(2 : ℚ) / 5, (1 : ℚ) / 5⟩ = 1 := by
        ext <;> norm_num
      have hsu :
          star (⟨2, 1⟩ : QuadraticAlgebra ℚ (-1) 0) =
            ((star hzu.unit : (QuadraticAlgebra ℚ (-1) 0)ˣ) : QuadraticAlgebra ℚ (-1) 0) := by
        rw [Units.coe_star, hzu.unit_spec]
      have hunit_mul :
          (((star hzu.unit)⁻¹ : (QuadraticAlgebra ℚ (-1) 0)ˣ) : QuadraticAlgebra ℚ (-1) 0) *
            star (⟨2, 1⟩ : QuadraticAlgebra ℚ (-1) 0) = 1 := by
        rw [hsu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      calc
        (((star hzu.unit)⁻¹ : (QuadraticAlgebra ℚ (-1) 0)ˣ) : QuadraticAlgebra ℚ (-1) 0)
            = (((star hzu.unit)⁻¹ : (QuadraticAlgebra ℚ (-1) 0)ˣ) : QuadraticAlgebra ℚ (-1) 0) *
              (star (⟨2, 1⟩ : QuadraticAlgebra ℚ (-1) 0) * ⟨(2 : ℚ) / 5, (1 : ℚ) / 5⟩) := by
          rw [hmul, mul_one]
        _ = ⟨(2 : ℚ) / 5, (1 : ℚ) / 5⟩ := by
          rw [← mul_assoc, hunit_mul, one_mul]
    rw [coe_hilbert90Hom, hzu.unit_spec, hstar_eq]
    ext <;> norm_num
  · rw [norm_def]
    norm_num
  · rw [hzu.unit_spec]
    have hstar_ne : star (⟨2, 1⟩ : QuadraticAlgebra ℚ (-1) 0) ≠ 0 := by
      intro h
      have hre := congrArg re h
      norm_num at hre
    rw [div_eq_iff hstar_ne]
    ext <;> norm_num

end Witnesses

end QuadraticAlgebra
