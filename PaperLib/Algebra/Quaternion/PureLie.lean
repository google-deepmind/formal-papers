module

public import PaperLib.Algebra.Quaternion.Basic
public import TauCeti.Algebra.Lie.Derivation.Basic

/-!
# Pure Quaternions, Characteristic-Free Cross Product, and Inner Derivations

This module develops the linear, quadratic, Lie-algebraic, and derivation theory of pure
quaternions across general three-parameter quaternion algebras `ℍ[R,c₁,c₂,c₃]` and diagonal
two-parameter quaternion algebras `ℍ[R,a,b] = ℍ[R,a,0,b]` over an arbitrary commutative ring `R`:

1. **Imaginary projection and scalar-pure direct sum (`imₗ`, `pureBasis`)**: idempotent `R`-linear
   endomorphism `imₗ c₁ c₂ c₃`, rank-`3` ordered basis `(i, j, k)` of `ker (reₗ c₁ c₂ c₃)`, and
   characteristic-free complement `IsCompl (range (Algebra.linearMap R _)) (ker (reₗ c₁ c₂ c₃))`.
2. **Pure squares, conjugation, and anticommutators**: `star u = -u`,
   `u ^ 2 = -normForm a 0 b u = ↑(a * u.imI ^ 2 + b * u.imJ ^ 2 - a * b * u.imK ^ 2)`, domain
   scalar-square dichotomy, and
   `u * v + v * u = ↑(2 * (u * v).re) = -↑(polar (normForm a 0 b) u v)`.
3. **Pure commutator Lie algebra and cross product**: canonical `LieRing`/`LieAlgebra R` instances
   on `ker (reₗ a 0 b)`, characteristic-free bilinear `crossProd a b x y = (x.im * y.im).im`, and
   characteristic-free Lie algebra structures `pureCrossLieRing` / `pureCrossLieAlgebra`.
4. **Cross-product identities and inner derivations**: double cross-product, Jacobi, and Lagrange
   norm identities, plus `innerDerivation` into `TauCeti.derivationLieAlgebra` with conjugation
   equivariance and `polar (normForm c₁ c₂ c₃)` skew-symmetry.

## Main declarations

* `QuaternionAlgebra.imₗ`, `QuaternionAlgebra.pureLinearEquiv`, `QuaternionAlgebra.pureBasis`,
  `QuaternionAlgebra.finrank_ker_reₗ`: bundled `R`-linear imaginary-part projection on
  `ℍ[R,c₁,c₂,c₃]` and the rank-`3` coordinate equivalence and ordered basis `(i, j, k)` of
  `LinearMap.ker (reₗ c₁ c₂ c₃)`.
* `QuaternionAlgebra.ker_imₗ_eq_range_algebraMap`, `QuaternionAlgebra.range_imₗ_eq_ker_reₗ`,
  `QuaternionAlgebra.isCompl_range_algebraMap_ker_reₗ`: kernel, range, and characteristic-free
  scalar-pure direct-sum complement.
* `QuaternionAlgebra.im_sq`, `QuaternionAlgebra.sq_of_re_eq_zero`,
  `QuaternionAlgebra.sq_mem_range_algebraMap_iff`,
  `QuaternionAlgebra.mul_add_mul_of_re_eq_zero`,
  `QuaternionAlgebra.anticommute_iff_polar_eq_zero`: pure squares, scalar-square dichotomy, and
  polar anticommutator characterization on `ℍ[R,a,b]`.
* `QuaternionAlgebra.instBracketKerReₗ`, `QuaternionAlgebra.instLieRingKerReₗ`,
  `QuaternionAlgebra.instLieAlgebraKerReₗ`: canonical commutator Lie algebra structure on
  `LinearMap.ker (reₗ a (0 : R) b)`.
* `QuaternionAlgebra.crossProd`, `QuaternionAlgebra.pureCrossProd`,
  `QuaternionAlgebra.pureCrossLieRing`, `QuaternionAlgebra.pureCrossLieAlgebra`:
  characteristic-free quaternion cross product `(x.im * y.im).im` on `ℍ[R,a,b]` and its
  characteristic-free Lie algebra structure on `LinearMap.ker (reₗ a (0 : R) b)`.
* `QuaternionAlgebra.commutator_eq_two_smul_crossProd`,
  `QuaternionAlgebra.mul_eq_re_add_crossProd_of_re_eq_zero`,
  `QuaternionAlgebra.crossProd_crossProd`, `QuaternionAlgebra.crossProd_jacobi`,
  `QuaternionAlgebra.normForm_crossProd_add_sq_re_mul`,
  `Quaternion.normSq_crossProd_add_sq_re_mul`: commutator factor-of-two bridge, double cross
  product, Jacobi identity, and Lagrange norm identity.
* `QuaternionAlgebra.innerDerivation`, `QuaternionAlgebra.innerDerivation_mem_ker_reₗ`,
  `QuaternionAlgebra.star_innerDerivation`, `QuaternionAlgebra.polar_normForm_innerDerivation_add`:
  bundled inner derivations of `ℍ[R,c₁,c₂,c₃]`, conjugation equivariance, and skew-symmetry with
  respect to `QuadraticMap.polar (normForm c₁ c₂ c₃)`.
* `QuaternionAlgebra.pure_bracket_ij_int_ne_zero`,
  `QuaternionAlgebra.commutator_eq_zero_and_crossProd_ne_zero_zmod_two`: concrete nontriviality
  and characteristic-`2` separation witnesses over `ℤ` and `ZMod 2`.
-/

public section

open scoped Quaternion

namespace QuaternionAlgebra

/-! ### 1. Imaginary Linear Projection and Scalar-Pure Decomposition -/

section ImaginaryProjection

variable {R : Type*} [CommRing R]

/-- The imaginary part `x ↦ x.im = ⟨0, x.imI, x.imJ, x.imK⟩` of a quaternion in `ℍ[R,c₁,c₂,c₃]`,
bundled as an `R`-linear endomorphism. -/
def imₗ (c₁ c₂ c₃ : R) : ℍ[R,c₁,c₂,c₃] →ₗ[R] ℍ[R,c₁,c₂,c₃] where
  toFun := im
  map_add' x y := im_add x y
  map_smul' r x := im_smul x r

/-- Explicit underlying function of `QuaternionAlgebra.imₗ`. -/
theorem imₗ_def (c₁ c₂ c₃ : R) : ⇑(imₗ c₁ c₂ c₃) = im := (rfl)

/-- Evaluation formula `imₗ c₁ c₂ c₃ x = x.im` for `QuaternionAlgebra.imₗ`. -/
@[simp, grind =]
theorem imₗ_apply (c₁ c₂ c₃ : R) (x : ℍ[R,c₁,c₂,c₃]) : imₗ c₁ c₂ c₃ x = x.im := (rfl)

/-- The imaginary projection `QuaternionAlgebra.imₗ` is idempotent under composition. -/
@[simp]
theorem imₗ_comp_imₗ (c₁ c₂ c₃ : R) : imₗ c₁ c₂ c₃ ∘ₗ imₗ c₁ c₂ c₃ = imₗ c₁ c₂ c₃ := by
  ext x <;> simp

/-- Real-part extraction vanishes after `QuaternionAlgebra.imₗ`. -/
@[simp]
theorem reₗ_comp_imₗ (c₁ c₂ c₃ : R) : reₗ c₁ c₂ c₃ ∘ₗ imₗ c₁ c₂ c₃ = 0 := by
  ext x; simp

/-- `QuaternionAlgebra.imₗ` vanishes on scalar quaternions in the image of `Algebra.linearMap`. -/
@[simp]
theorem imₗ_comp_algebraMap (c₁ c₂ c₃ : R) :
    imₗ c₁ c₂ c₃ ∘ₗ Algebra.linearMap R ℍ[R,c₁,c₂,c₃] = 0 := by
  ext <;> simp [Algebra.linearMap_apply, coe_algebraMap]

/-- `QuaternionAlgebra.reₗ` is a left inverse to `Algebra.linearMap R ℍ[R,c₁,c₂,c₃]`. -/
@[simp]
theorem reₗ_comp_algebraMap (c₁ c₂ c₃ : R) :
    reₗ c₁ c₂ c₃ ∘ₗ Algebra.linearMap R ℍ[R,c₁,c₂,c₃] = LinearMap.id := by
  ext; simp [Algebra.linearMap_apply, coe_algebraMap]

/-- Operator-level scalar-plus-imaginary decomposition on `ℍ[R,c₁,c₂,c₃]` over any commutative
ring `R`. -/
theorem add_imₗ_eq_id (c₁ c₂ c₃ : R) :
    Algebra.linearMap R ℍ[R,c₁,c₂,c₃] ∘ₗ reₗ c₁ c₂ c₃ + imₗ c₁ c₂ c₃ = LinearMap.id := by
  ext x <;> simp [Algebra.linearMap_apply, coe_algebraMap]

/-- A quaternion equals its imaginary part if and only if its real part is zero. -/
@[simp]
theorem im_eq_self_iff {c₁ c₂ c₃ : R} {x : ℍ[R,c₁,c₂,c₃]} : x.im = x ↔ x.re = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, re_im]
  · conv_rhs => rw [← re_add_im x]
    rw [h, coe_zero, zero_add]

/-- A quaternion has zero imaginary part if and only if it lies in the range of `algebraMap`. -/
theorem im_eq_zero_iff {c₁ c₂ c₃ : R} {x : ℍ[R,c₁,c₂,c₃]} :
    x.im = 0 ↔ x ∈ Set.range (algebraMap R ℍ[R,c₁,c₂,c₃]) := by
  refine ⟨fun hx ↦ ⟨x.re, ?_⟩, ?_⟩
  · rw [coe_algebraMap]
    conv_rhs => rw [← re_add_im x]
    rw [hx, add_zero]
  · rintro ⟨r, rfl⟩
    rw [coe_algebraMap, im_coe]

/-- The kernel of `QuaternionAlgebra.imₗ` is the scalar subalgebra `range (Algebra.linearMap)`. -/
theorem ker_imₗ_eq_range_algebraMap (c₁ c₂ c₃ : R) :
    LinearMap.ker (imₗ c₁ c₂ c₃) = LinearMap.range (Algebra.linearMap R ℍ[R,c₁,c₂,c₃]) := by
  ext x
  simp only [LinearMap.mem_ker, imₗ_apply, im_eq_zero_iff, Set.mem_range, LinearMap.mem_range,
    Algebra.linearMap_apply]

/-- The range of `QuaternionAlgebra.imₗ` is the submodule `ker (reₗ c₁ c₂ c₃)` of pure
quaternions. -/
theorem range_imₗ_eq_ker_reₗ (c₁ c₂ c₃ : R) :
    LinearMap.range (imₗ c₁ c₂ c₃) = LinearMap.ker (reₗ c₁ c₂ c₃) := by
  ext x
  simp only [LinearMap.mem_range, imₗ_apply, LinearMap.mem_ker, reₗ_apply]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ re_im y, fun hx ↦ ⟨x, im_eq_self_iff.mpr hx⟩⟩

/-- Characteristic-free internal direct-sum decomposition `ℍ[R,c₁,c₂,c₃] = R · 1 ⊕ ker reₗ` over
any commutative ring `R`. -/
theorem isCompl_range_algebraMap_ker_reₗ (c₁ c₂ c₃ : R) :
    IsCompl (LinearMap.range (Algebra.linearMap R ℍ[R,c₁,c₂,c₃]))
      (LinearMap.ker (reₗ c₁ c₂ c₃)) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    rintro x ⟨⟨r, rfl⟩, hx⟩
    have hr0 : r = 0 := hx
    simp [hr0]
  · rw [eq_top_iff]
    intro x _
    have hdecomp : Algebra.linearMap R ℍ[R,c₁,c₂,c₃] x.re + x.im = x := by
      simpa only [Algebra.linearMap_apply, coe_algebraMap] using re_add_im x
    rw [← hdecomp]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x.re) (re_im x)

/-- Over any nontrivial commutative ring `R`, the pure quaternion submodule
`LinearMap.ker (reₗ c₁ c₂ c₃)` is nontrivial. -/
instance instNontrivialKerReₗ [Nontrivial R] (c₁ c₂ c₃ : R) :
    Nontrivial (LinearMap.ker (reₗ c₁ c₂ c₃)) :=
  ⟨⟨⟨0, 0, 0, 0⟩, rfl⟩, ⟨⟨0, 1, 0, 0⟩, rfl⟩, fun h ↦
    zero_ne_one (congrArg (fun u : LinearMap.ker (reₗ c₁ c₂ c₃) ↦ (u : ℍ[R,c₁,c₂,c₃]).imI) h)⟩

/-- Coordinate `R`-linear equivalence between the pure quaternion submodule
`LinearMap.ker (reₗ c₁ c₂ c₃)` and `Fin 3 → R` sending `u` to `![u.imI, u.imJ, u.imK]`. -/
def pureLinearEquiv (c₁ c₂ c₃ : R) : LinearMap.ker (reₗ c₁ c₂ c₃) ≃ₗ[R] (Fin 3 → R) where
  toFun u := ![(u : ℍ[R,c₁,c₂,c₃]).imI, (u : ℍ[R,c₁,c₂,c₃]).imJ, (u : ℍ[R,c₁,c₂,c₃]).imK]
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  invFun v := ⟨⟨0, v 0, v 1, v 2⟩, rfl⟩
  left_inv u := by
    have hu : (u : ℍ[R,c₁,c₂,c₃]).re = 0 := u.property
    ext1
    ext <;> simp [hu]
  right_inv _ := by ext i; fin_cases i <;> rfl

/-- Evaluation formula for `QuaternionAlgebra.pureLinearEquiv` in imaginary coordinates. -/
@[simp, grind =]
theorem pureLinearEquiv_apply (c₁ c₂ c₃ : R) (u : LinearMap.ker (reₗ c₁ c₂ c₃)) :
    pureLinearEquiv c₁ c₂ c₃ u =
      ![(u : ℍ[R,c₁,c₂,c₃]).imI, (u : ℍ[R,c₁,c₂,c₃]).imJ, (u : ℍ[R,c₁,c₂,c₃]).imK] :=
  (rfl)

/-- Inverse formula for `(QuaternionAlgebra.pureLinearEquiv c₁ c₂ c₃).symm` on `Fin 3 → R`. -/
@[simp, grind =]
theorem pureLinearEquiv_symm_apply (c₁ c₂ c₃ : R) (v : Fin 3 → R) :
    (pureLinearEquiv c₁ c₂ c₃).symm v = ⟨⟨0, v 0, v 1, v 2⟩, rfl⟩ :=
  (rfl)

/-- The ordered `R`-basis `(i, j, k)` of the pure quaternion submodule
`LinearMap.ker (reₗ c₁ c₂ c₃)`. -/
noncomputable def pureBasis (c₁ c₂ c₃ : R) :
    Module.Basis (Fin 3) R (LinearMap.ker (reₗ c₁ c₂ c₃)) :=
  Module.Basis.ofEquivFun (pureLinearEquiv c₁ c₂ c₃)

/-- Explicit definition of `QuaternionAlgebra.pureBasis` via `Module.Basis.ofEquivFun`. -/
theorem pureBasis_def (c₁ c₂ c₃ : R) :
    pureBasis c₁ c₂ c₃ = Module.Basis.ofEquivFun (pureLinearEquiv c₁ c₂ c₃) :=
  (rfl)

/-- Coordinate representation `(pureBasis c₁ c₂ c₃).repr u` in the ordered basis `(i, j, k)`. -/
@[simp, grind =]
theorem pureBasis_repr_apply (c₁ c₂ c₃ : R) (u : LinearMap.ker (reₗ c₁ c₂ c₃)) :
    (pureBasis c₁ c₂ c₃).repr u =
      ![(u : ℍ[R,c₁,c₂,c₃]).imI, (u : ℍ[R,c₁,c₂,c₃]).imJ, (u : ℍ[R,c₁,c₂,c₃]).imK] :=
  (rfl)

/-- The `0`-th vector of `QuaternionAlgebra.pureBasis` is the imaginary generator `i`. -/
@[simp, grind =]
theorem pureBasis_zero (c₁ c₂ c₃ : R) :
    pureBasis c₁ c₂ c₃ 0 = ⟨⟨0, 1, 0, 0⟩, rfl⟩ := by
  ext1; ext <;> simp [pureBasis]

/-- The `1`-st vector of `QuaternionAlgebra.pureBasis` is the imaginary generator `j`. -/
@[simp, grind =]
theorem pureBasis_one (c₁ c₂ c₃ : R) :
    pureBasis c₁ c₂ c₃ 1 = ⟨⟨0, 0, 1, 0⟩, rfl⟩ := by
  ext1; ext <;> simp [pureBasis]

/-- The `2`-nd vector of `QuaternionAlgebra.pureBasis` is the imaginary generator `k`. -/
@[simp, grind =]
theorem pureBasis_two (c₁ c₂ c₃ : R) :
    pureBasis c₁ c₂ c₃ 2 = ⟨⟨0, 0, 0, 1⟩, rfl⟩ := by
  ext1; ext <;> simp [pureBasis]

/-- The pure quaternion submodule `LinearMap.ker (reₗ c₁ c₂ c₃)` is finitely generated over `R`. -/
instance instModuleFiniteKerReₗ (c₁ c₂ c₃ : R) :
    Module.Finite R (LinearMap.ker (reₗ c₁ c₂ c₃)) :=
  Module.Finite.of_basis (pureBasis c₁ c₂ c₃)

/-- The pure quaternion submodule `LinearMap.ker (reₗ c₁ c₂ c₃)` is free over `R`. -/
instance instModuleFreeKerReₗ (c₁ c₂ c₃ : R) :
    Module.Free R (LinearMap.ker (reₗ c₁ c₂ c₃)) :=
  Module.Free.of_basis (pureBasis c₁ c₂ c₃)

/-- The pure quaternion submodule `LinearMap.ker (reₗ c₁ c₂ c₃)` has `R`-rank `3`. -/
@[simp]
theorem finrank_ker_reₗ [StrongRankCondition R] (c₁ c₂ c₃ : R) :
    Module.finrank R (LinearMap.ker (reₗ c₁ c₂ c₃)) = 3 := by
  rw [Module.finrank_eq_card_basis (pureBasis c₁ c₂ c₃), Fintype.card_fin]

end ImaginaryProjection

/-! ### 2. Pure Quaternion Squares, Anticommutators, and Scalar-Square Dichotomy -/

section PureSquares

variable {R : Type*} [CommRing R]

/-- Rank-two quadratic equation `x ^ 2 = (2 * x.re) • x - normForm a 0 b x` in `ℍ[R,a,b]` over any
commutative ring `R`. -/
theorem sq_eq_two_re_smul_sub_normForm (a b : R) (x : ℍ[R,a,b]) :
    x ^ 2 = (2 * x.re) • x - (normForm a 0 b x : ℍ[R,a,b]) := by
  have hstar : star x = ((2 * x.re : R) : ℍ[R,a,b]) - x := by
    simpa only [zero_mul, add_zero] using star_eq_two_re_sub x
  have hmul : x * star x = (2 * x.re) • x - x ^ 2 := by
    rw [hstar, mul_sub, mul_coe_eq_smul, sq]
  rw [self_mul_star] at hmul
  exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hmul.symm).symm

/-- Imaginary part of a square in `ℍ[R,a,b]`: `(x ^ 2).im = (2 * x.re) • x.im`. -/
theorem im_sq (a b : R) (x : ℍ[R,a,b]) : (x ^ 2).im = (2 * x.re) • x.im := by
  rw [sq_eq_two_re_smul_sub_normForm, im_sub, im_smul, im_coe, sub_zero]

/-- In `ℍ[R,a,b]`, any quaternion with vanishing real part squares to `-normForm a 0 b x`. -/
theorem sq_of_re_eq_zero {a b : R} {x : ℍ[R,a,b]} (hx : x.re = 0) :
    x ^ 2 = -(normForm a 0 b x : ℍ[R,a,b]) := by
  rw [sq_eq_two_re_smul_sub_normForm, hx, mul_zero, zero_smul, zero_sub]

/-- Submodule-membership form of `QuaternionAlgebra.sq_of_re_eq_zero` on
`LinearMap.ker (reₗ a (0 : R) b)`. -/
theorem sq_of_mem_ker_reₗ {a b : R} {x : ℍ[R,a,b]}
    (hx : x ∈ LinearMap.ker (reₗ a (0 : R) b)) :
    x ^ 2 = -(normForm a 0 b x : ℍ[R,a,b]) :=
  sq_of_re_eq_zero hx

/-- Explicit coordinate formula `u ^ 2 = ↑(a * u.imI ^ 2 + b * u.imJ ^ 2 - a * b * u.imK ^ 2)` for
any pure quaternion `u` in `ℍ[R,a,b]` over an arbitrary commutative ring `R`. -/
theorem sq_coords_of_re_eq_zero {a b : R} {u : ℍ[R,a,b]} (hu : u.re = 0) :
    u ^ 2 = ((a * u.imI ^ 2 + b * u.imJ ^ 2 - a * b * u.imK ^ 2 : R) : ℍ[R,a,b]) := by
  rw [sq_of_re_eq_zero hu, ← coe_neg]
  congr 1
  simp [normForm_apply_coordinates, hu]
  ring

/-- Over a commutative ring with no zero divisors and `2 ≠ 0`, the square of `x : ℍ[R,a,b]` is a
scalar if and only if `x` is either pure (`x.re = 0`) or scalar (`x.im = 0`). -/
theorem sq_mem_range_algebraMap_iff [NoZeroDivisors R] [NeZero (2 : R)]
    {a b : R} {x : ℍ[R,a,b]} :
    x ^ 2 ∈ Set.range (algebraMap R ℍ[R,a,b]) ↔ x.re = 0 ∨ x.im = 0 := by
  rw [← im_eq_zero_iff, im_sq]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hre : x.re = 0
    · exact Or.inl hre
    · have h2re : 2 * x.re ≠ 0 := mul_ne_zero (NeZero.ne (2 : R)) hre
      refine Or.inr ?_
      ext
      · rfl
      · exact (mul_eq_zero.mp (congrArg imI h)).resolve_left h2re
      · exact (mul_eq_zero.mp (congrArg imJ h)).resolve_left h2re
      · exact (mul_eq_zero.mp (congrArg imK h)).resolve_left h2re
  · rintro (hre | him)
    · rw [hre, mul_zero, zero_smul]
    · rw [him, smul_zero]

/-- Characteristic-free pure anticommutator formula on `ℍ[R,a,b]`: for pure quaternions `u, v`,
`u * v + v * u = -polar (normForm a 0 b) u v`. -/
theorem mul_add_mul_of_re_eq_zero {a b : R} {u v : ℍ[R,a,b]}
    (hu : u.re = 0) (hv : v.re = 0) :
    u * v + v * u = -((QuadraticMap.polar (normForm a 0 b) u v : R) : ℍ[R,a,b]) := by
  have huv : (u + v).re = 0 := by rw [re_add, hu, hv, add_zero]
  have hsq_uv := sq_of_re_eq_zero huv
  have hsq_u := sq_of_re_eq_zero hu
  have hsq_v := sq_of_re_eq_zero hv
  have hexp : (u + v) ^ 2 - u ^ 2 - v ^ 2 = u * v + v * u := by
    simp only [sq, add_mul, mul_add]
    abel
  rw [← hexp, hsq_uv, hsq_u, hsq_v, QuadraticMap.polar]
  push_cast
  abel

/-- Characteristic-free pure anticommutator scalar-part formula on `ℍ[R,a,b]`: for pure quaternions
`u, v`, `u * v + v * u = ↑(2 * (u * v).re)`. -/
theorem mul_add_mul_eq_two_mul_re_of_re_eq_zero {a b : R} {u v : ℍ[R,a,b]}
    (hu : u.re = 0) (hv : v.re = 0) :
    u * v + v * u = ((2 * (u * v).re : R) : ℍ[R,a,b]) := by
  rw [mul_add_mul_of_re_eq_zero hu hv, ← coe_neg, polar_normForm, star_eq_neg_of_re_eq_zero hu,
    star_eq_neg_of_re_eq_zero hv]
  congr 1
  simp only [mul_neg, re_add, re_neg, re_mul, hu, hv, zero_mul, add_zero]
  ring

/-- Explicit coordinate expansion
`u * v + v * u = ↑(2 * (a * u₁ * v₁ + b * u₂ * v₂ - a * b * u₃ * v₃))`
of the anticommutator of two pure quaternions in `ℍ[R,a,b]` over any commutative ring `R`. -/
theorem mul_add_mul_coords_of_re_eq_zero {a b : R} {u v : ℍ[R,a,b]}
    (hu : u.re = 0) (hv : v.re = 0) :
    u * v + v * u =
      ((2 * (a * u.imI * v.imI + b * u.imJ * v.imJ - a * b * u.imK * v.imK) : R) : ℍ[R,a,b]) := by
  rw [mul_add_mul_eq_two_mul_re_of_re_eq_zero hu hv]
  congr 1
  simp only [re_mul, hu, hv, zero_mul, add_zero]
  ring

/-- Over any commutative ring `R` (with zero torsion assumptions), two pure quaternions in
`ℍ[R,a,b]` anticommute if and only if they are orthogonal for `QuadraticMap.polar (normForm a 0 b)`.
-/
theorem anticommute_iff_polar_eq_zero {a b : R} {u v : ℍ[R,a,b]}
    (hu : u.re = 0) (hv : v.re = 0) :
    u * v + v * u = 0 ↔ QuadraticMap.polar (normForm a 0 b) u v = 0 := by
  rw [mul_add_mul_of_re_eq_zero hu hv, neg_eq_zero, ← coe_zero, coe_inj]

end PureSquares

/-! ### 3. Pure Commutator Lie Algebra and Characteristic-Free Cross Product -/

section PureLieAndCrossProd

variable {R : Type*} [CommRing R]

/-- Every ring commutator in `ℍ[R,a,b]` has vanishing real part. -/
@[grind =]
theorem re_commutator (a b : R) (x y : ℍ[R,a,b]) : (x * y - y * x).re = 0 := by
  rw [re_sub, re_mul_comm, sub_self]

/-- Every ring commutator in `ℍ[R,a,b]` belongs to the pure submodule
`LinearMap.ker (reₗ a (0 : R) b)`. -/
theorem commutator_mem_ker_reₗ (a b : R) (x y : ℍ[R,a,b]) :
    x * y - y * x ∈ LinearMap.ker (reₗ a (0 : R) b) :=
  re_commutator a b x y

/-- Canonical commutator Lie bracket `⁅u, v⁆ = u * v - v * u` on the pure quaternions
`LinearMap.ker (reₗ a (0 : R) b)`. -/
instance instBracketKerReₗ (a b : R) :
    Bracket (LinearMap.ker (reₗ a (0 : R) b)) (LinearMap.ker (reₗ a (0 : R) b)) where
  bracket u v := ⟨(u : ℍ[R,a,b]) * v - v * u, commutator_mem_ker_reₗ a b u v⟩

/-- Underlying quaternion commutator `(u : ℍ[R,a,b]) * v - v * u` of `⁅u, v⁆`. -/
@[simp, grind =]
theorem coe_bracket {a b : R} (u v : LinearMap.ker (reₗ a (0 : R) b)) :
    ((⁅u, v⁆ : LinearMap.ker (reₗ a (0 : R) b)) : ℍ[R,a,b]) = (u : ℍ[R,a,b]) * v - v * u :=
  (rfl)

/-- Canonical `LieRing` structure on the pure quaternions `LinearMap.ker (reₗ a (0 : R) b)` via the
ring commutator. -/
instance instLieRingKerReₗ (a b : R) : LieRing (LinearMap.ker (reₗ a (0 : R) b)) where
  add_lie u v w := by
    ext1
    simp only [coe_bracket, Submodule.coe_add, add_mul, mul_add]
    abel
  lie_add u v w := by
    ext1
    simp only [coe_bracket, Submodule.coe_add, add_mul, mul_add]
    abel
  lie_self u := by
    ext1
    simp only [coe_bracket, sub_self, Submodule.coe_zero]
  leibniz_lie u v w := by
    ext1
    simp only [coe_bracket, Submodule.coe_add, mul_sub, sub_mul, mul_assoc]
    abel

/-- Canonical `LieAlgebra R` structure on the pure quaternions `LinearMap.ker (reₗ a (0 : R) b)`. -/
instance instLieAlgebraKerReₗ (a b : R) : LieAlgebra R (LinearMap.ker (reₗ a (0 : R) b)) where
  lie_smul r u v := by
    ext1
    simp only [coe_bracket, SetLike.val_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      smul_sub]

/-- Characteristic-free `R`-bilinear quaternion cross product `(x, y) ↦ (x.im * y.im).im` on
`ℍ[R,a,b]`. -/
def crossProd (a b : R) : ℍ[R,a,b] →ₗ[R] ℍ[R,a,b] →ₗ[R] ℍ[R,a,b] :=
  LinearMap.mk₂ R (fun x y ↦ (x.im * y.im).im)
    (fun x₁ x₂ y ↦ by rw [im_add, add_mul, im_add])
    (fun r x y ↦ by rw [im_smul, Algebra.smul_mul_assoc, im_smul])
    (fun x y₁ y₂ ↦ by rw [im_add, mul_add, im_add])
    (fun r x y ↦ by rw [im_smul, Algebra.mul_smul_comm, im_smul])

/-- Evaluation formula for `QuaternionAlgebra.crossProd` as `(x.im * y.im).im`. -/
@[grind =]
theorem crossProd_apply (a b : R) (x y : ℍ[R,a,b]) :
    crossProd a b x y = (x.im * y.im).im := (rfl)

/-- The scalar (`re`) part of `QuaternionAlgebra.crossProd a b x y` vanishes. -/
@[simp, grind =]
theorem re_crossProd (a b : R) (x y : ℍ[R,a,b]) : (crossProd a b x y).re = 0 := (rfl)

/-- First imaginary (`imI`) coordinate of `QuaternionAlgebra.crossProd a b x y`. -/
@[simp, grind =]
theorem imI_crossProd (a b : R) (x y : ℍ[R,a,b]) :
    (crossProd a b x y).imI = b * (x.imK * y.imJ - x.imJ * y.imK) := by
  rw [crossProd_apply]
  simp only [imI_im, imI_mul, re_im, imJ_im, imK_im, zero_mul, mul_zero, add_zero]
  ring

/-- Second imaginary (`imJ`) coordinate of `QuaternionAlgebra.crossProd a b x y`. -/
@[simp, grind =]
theorem imJ_crossProd (a b : R) (x y : ℍ[R,a,b]) :
    (crossProd a b x y).imJ = a * (x.imI * y.imK - x.imK * y.imI) := by
  rw [crossProd_apply]
  simp only [imJ_im, imJ_mul, re_im, imI_im, imK_im, zero_mul, mul_zero, add_zero, zero_add]
  ring

/-- Third imaginary (`imK`) coordinate of `QuaternionAlgebra.crossProd a b x y`. -/
@[simp, grind =]
theorem imK_crossProd (a b : R) (x y : ℍ[R,a,b]) :
    (crossProd a b x y).imK = x.imI * y.imJ - x.imJ * y.imI := by
  rw [crossProd_apply]
  simp only [imK_im, imK_mul, re_im, imI_im, imJ_im, zero_mul, mul_zero, add_zero, zero_add]

/-- Every value of `QuaternionAlgebra.crossProd` equals its own imaginary part. -/
@[simp, grind =]
theorem im_crossProd (a b : R) (x y : ℍ[R,a,b]) :
    (crossProd a b x y).im = crossProd a b x y :=
  im_eq_self_iff.mpr (re_crossProd a b x y)

/-- Values of `QuaternionAlgebra.crossProd` lie in `LinearMap.ker (reₗ a (0 : R) b)`. -/
theorem crossProd_mem_ker_reₗ (a b : R) (x y : ℍ[R,a,b]) :
    crossProd a b x y ∈ LinearMap.ker (reₗ a (0 : R) b) :=
  re_crossProd a b x y

/-- `QuaternionAlgebra.crossProd` is alternating (`crossProd a b x x = 0`) over any commutative
ring `R`, including in characteristic `2`. -/
@[simp, grind =]
theorem crossProd_self (a b : R) (x : ℍ[R,a,b]) : crossProd a b x x = 0 := by
  ext
  · simp
  · simp only [imI_crossProd, imI_zero]
    ring
  · simp only [imJ_crossProd, imJ_zero]
    ring
  · simp only [imK_crossProd, imK_zero]
    ring

/-- Skew-symmetry of `QuaternionAlgebra.crossProd`. -/
theorem crossProd_anticomm (a b : R) (x y : ℍ[R,a,b]) :
    crossProd a b x y = -crossProd a b y x := by
  have h := crossProd_self a b (x + y)
  simp only [map_add, LinearMap.add_apply, crossProd_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- `QuaternionAlgebra.crossProd` depends only on the imaginary part of its first argument. -/
@[simp, grind =]
theorem crossProd_im_left (a b : R) (x y : ℍ[R,a,b]) :
    crossProd a b x.im y = crossProd a b x y := by
  rw [crossProd_apply, crossProd_apply, im_idem]

/-- `QuaternionAlgebra.crossProd` depends only on the imaginary part of its second argument. -/
@[simp, grind =]
theorem crossProd_im_right (a b : R) (x y : ℍ[R,a,b]) :
    crossProd a b x y.im = crossProd a b x y := by
  rw [crossProd_apply, crossProd_apply, im_idem]

/-- `QuaternionAlgebra.crossProd` vanishes when its first argument is a coerced scalar. -/
@[simp, grind =]
theorem crossProd_coe_left (a b r : R) (y : ℍ[R,a,b]) :
    crossProd a b (r : ℍ[R,a,b]) y = 0 := by
  rw [crossProd_apply, im_coe, zero_mul, im_zero]

/-- `QuaternionAlgebra.crossProd` vanishes when its second argument is a coerced scalar. -/
@[simp, grind =]
theorem crossProd_coe_right (a b : R) (x : ℍ[R,a,b]) (r : R) :
    crossProd a b x (r : ℍ[R,a,b]) = 0 := by
  rw [crossProd_apply, im_coe, mul_zero, im_zero]

/-- On the basis units `i = ⟨0, 1, 0, 0⟩` and `j = ⟨0, 0, 1, 0⟩` of `ℍ[R,a,b]`,
`i ×_{a,b} j = k = ⟨0, 0, 0, 1⟩`. -/
@[simp, grind =]
theorem crossProd_i_j (a b : R) :
    crossProd a b ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩ := by
  ext <;> simp

/-- On the basis units `j = ⟨0, 0, 1, 0⟩` and `k = ⟨0, 0, 0, 1⟩` of `ℍ[R,a,b]`,
`j ×_{a,b} k = -(b • i)`. -/
@[simp, grind =]
theorem crossProd_j_k (a b : R) :
    crossProd a b ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 1⟩ = -(b • (⟨0, 1, 0, 0⟩ : ℍ[R,a,b])) := by
  ext <;> simp

/-- On the basis units `k = ⟨0, 0, 0, 1⟩` and `i = ⟨0, 1, 0, 0⟩` of `ℍ[R,a,b]`,
`k ×_{a,b} i = -(a • j)`. -/
@[simp, grind =]
theorem crossProd_k_i (a b : R) :
    crossProd a b ⟨0, 0, 0, 1⟩ ⟨0, 1, 0, 0⟩ = -(a • (⟨0, 0, 1, 0⟩ : ℍ[R,a,b])) := by
  ext <;> simp

/-- Restriction of `QuaternionAlgebra.crossProd` to an `R`-bilinear operation on the pure
quaternions `LinearMap.ker (reₗ a (0 : R) b)`. -/
def pureCrossProd (a b : R) :
    LinearMap.ker (reₗ a (0 : R) b) →ₗ[R]
      LinearMap.ker (reₗ a (0 : R) b) →ₗ[R]
        LinearMap.ker (reₗ a (0 : R) b) :=
  LinearMap.mk₂ R
    (fun u v ↦ ⟨crossProd a b u v, crossProd_mem_ker_reₗ a b u v⟩)
    (fun u₁ u₂ v ↦ by ext1; exact LinearMap.map_add₂ (crossProd a b) (u₁ : ℍ[R,a,b]) u₂ v)
    (fun r u v ↦ by ext1; exact LinearMap.map_smul₂ (crossProd a b) r (u : ℍ[R,a,b]) v)
    (fun u v₁ v₂ ↦ by ext1; exact map_add (crossProd a b (u : ℍ[R,a,b])) (v₁ : ℍ[R,a,b]) v₂)
    (fun r u v ↦ by ext1; exact map_smul (crossProd a b (u : ℍ[R,a,b])) r (v : ℍ[R,a,b]))

/-- Explicit definition of `QuaternionAlgebra.pureCrossProd` in `ℍ[R,a,b]`. -/
theorem pureCrossProd_def (a b : R) (u v : LinearMap.ker (reₗ a (0 : R) b)) :
    pureCrossProd a b u v = ⟨crossProd a b u v, crossProd_mem_ker_reₗ a b u v⟩ := (rfl)

/-- Underlying quaternion value of `QuaternionAlgebra.pureCrossProd a b u v`. -/
@[simp, grind =]
theorem coe_pureCrossProd (a b : R) (u v : LinearMap.ker (reₗ a (0 : R) b)) :
    (pureCrossProd a b u v : ℍ[R,a,b]) = crossProd a b u v := (rfl)

/-- `QuaternionAlgebra.pureCrossProd` is alternating (`pureCrossProd a b u u = 0`). -/
@[simp]
theorem pureCrossProd_self (a b : R) (u : LinearMap.ker (reₗ a (0 : R) b)) :
    pureCrossProd a b u u = 0 := by
  ext1
  exact crossProd_self a b u

/-- Skew-symmetry of `QuaternionAlgebra.pureCrossProd`. -/
theorem pureCrossProd_anticomm (a b : R) (u v : LinearMap.ker (reₗ a (0 : R) b)) :
    pureCrossProd a b u v = -pureCrossProd a b v u := by
  ext1
  exact crossProd_anticomm a b u v

end PureLieAndCrossProd

/-! ### 4. Cross-Product Identities, Jacobi, Lagrange Norm Identity, and Inner Derivations -/

section CrossIdentities

variable {R : Type*} [CommRing R]

/-- Over any commutative ring `R`, the ring commutator in `ℍ[R,a,b]` equals twice the cross
product. -/
theorem commutator_eq_two_smul_crossProd (a b : R) (x y : ℍ[R,a,b]) :
    x * y - y * x = (2 : R) • crossProd a b x y := by
  ext
  · rw [re_commutator, re_smul, re_crossProd, smul_zero]
  · simp only [imI_sub, imI_mul, imI_smul, imI_crossProd, smul_eq_mul, zero_mul, add_zero]
    ring
  · simp only [imJ_sub, imJ_mul, imJ_smul, imJ_crossProd, smul_eq_mul, zero_mul, add_zero]
    ring
  · simp only [imK_sub, imK_mul, imK_smul, imK_crossProd, smul_eq_mul, zero_mul, add_zero]
    ring

/-- On `LinearMap.ker (reₗ a (0 : R) b)`, the commutator Lie bracket equals twice
`QuaternionAlgebra.pureCrossProd`. -/
theorem bracket_eq_two_smul_pureCrossProd (a b : R)
    (u v : LinearMap.ker (reₗ a (0 : R) b)) :
    ⁅u, v⁆ = (2 : R) • pureCrossProd a b u v := by
  ext1
  simpa only [coe_bracket, SetLike.val_smul, coe_pureCrossProd] using
    commutator_eq_two_smul_crossProd a b (u : ℍ[R,a,b]) (v : ℍ[R,a,b])

/-- Decomposition of the product of imaginary parts into scalar part plus `crossProd`. -/
theorem im_mul_im (a b : R) (x y : ℍ[R,a,b]) :
    x.im * y.im = ((x.im * y.im).re : ℍ[R,a,b]) + crossProd a b x y :=
  (re_add_im (x.im * y.im)).symm

/-- Decomposition of the product of two pure quaternions in `ℍ[R,a,b]` into scalar part plus cross
product. -/
theorem mul_eq_re_add_crossProd_of_re_eq_zero {a b : R} {u v : ℍ[R,a,b]}
    (hu : u.re = 0) (hv : v.re = 0) :
    u * v = ((u * v).re : ℍ[R,a,b]) + crossProd a b u v := by
  have hu' : u.im = u := im_eq_self_iff.mpr hu
  have hv' : v.im = v := im_eq_self_iff.mpr hv
  simpa only [hu', hv'] using im_mul_im a b u v

/-- Generalized double cross-product (BAC-CAB) identity on `ℍ[R,a,b]` over any commutative ring
`R`. -/
theorem crossProd_crossProd (a b : R) (x y z : ℍ[R,a,b]) :
    crossProd a b x (crossProd a b y z) =
      (x.im * y.im).re • z.im - (x.im * z.im).re • y.im := by
  ext
  · simp
  · simp only [imI_crossProd, imJ_crossProd, imK_crossProd, imI_sub, imI_smul, imI_im, imJ_im,
      imK_im, re_mul, re_im, smul_eq_mul, zero_mul, mul_zero, add_zero, zero_add]
    ring
  · simp only [imI_crossProd, imJ_crossProd, imK_crossProd, imJ_sub, imJ_smul, imI_im, imJ_im,
      imK_im, re_mul, re_im, smul_eq_mul, zero_mul, mul_zero, add_zero, zero_add]
    ring
  · simp only [imI_crossProd, imJ_crossProd, imK_crossProd, imK_sub, imK_smul, imI_im, imJ_im,
      imK_im, re_mul, re_im, smul_eq_mul, zero_mul, mul_zero, add_zero, zero_add]
    ring

/-- Restricted double cross-product identity on `LinearMap.ker (reₗ a (0 : R) b)`. -/
theorem pureCrossProd_pureCrossProd (a b : R)
    (u v w : LinearMap.ker (reₗ a (0 : R) b)) :
    pureCrossProd a b u (pureCrossProd a b v w) =
      ((u : ℍ[R,a,b]) * v).re • w - ((u : ℍ[R,a,b]) * w).re • v := by
  have hu : (u : ℍ[R,a,b]).im = u := im_eq_self_iff.mpr u.property
  have hv : (v : ℍ[R,a,b]).im = v := im_eq_self_iff.mpr v.property
  have hw : (w : ℍ[R,a,b]).im = w := im_eq_self_iff.mpr w.property
  ext1
  simpa only [coe_pureCrossProd, Submodule.coe_sub, SetLike.val_smul, hu, hv, hw] using
    crossProd_crossProd a b (u : ℍ[R,a,b]) (v : ℍ[R,a,b]) (w : ℍ[R,a,b])

/-- Characteristic-free Jacobi identity for `QuaternionAlgebra.crossProd` over any commutative ring
`R`, including in characteristic `2`. -/
theorem crossProd_jacobi (a b : R) (x y z : ℍ[R,a,b]) :
    crossProd a b x (crossProd a b y z) +
      crossProd a b y (crossProd a b z x) +
      crossProd a b z (crossProd a b x y) = 0 := by
  rw [crossProd_crossProd, crossProd_crossProd, crossProd_crossProd,
    re_mul_comm a b y.im x.im, re_mul_comm a b z.im x.im, re_mul_comm a b z.im y.im]
  abel

/-- Characteristic-free Jacobi identity for `QuaternionAlgebra.pureCrossProd` on
`LinearMap.ker (reₗ a (0 : R) b)`. -/
theorem pureCrossProd_jacobi (a b : R) (u v w : LinearMap.ker (reₗ a (0 : R) b)) :
    pureCrossProd a b u (pureCrossProd a b v w) +
      pureCrossProd a b v (pureCrossProd a b w u) +
      pureCrossProd a b w (pureCrossProd a b u v) = 0 := by
  ext1
  simpa only [Submodule.coe_add, Submodule.coe_zero, coe_pureCrossProd] using
    crossProd_jacobi a b (u : ℍ[R,a,b]) (v : ℍ[R,a,b]) (w : ℍ[R,a,b])

/-- Characteristic-free `LieRing` structure on `LinearMap.ker (reₗ a (0 : R) b)` with bracket
given by `QuaternionAlgebra.pureCrossProd a b`. -/
@[instance_reducible]
def pureCrossLieRing (a b : R) : LieRing (LinearMap.ker (reₗ a (0 : R) b)) where
  bracket u v := pureCrossProd a b u v
  add_lie u v w := LinearMap.map_add₂ (pureCrossProd a b) u v w
  lie_add u v w := map_add (pureCrossProd a b u) v w
  lie_self u := pureCrossProd_self a b u
  leibniz_lie u v w := by
    have hjac := pureCrossProd_jacobi a b u v w
    rw [pureCrossProd_anticomm a b w (pureCrossProd a b u v),
      pureCrossProd_anticomm a b w u, map_neg] at hjac
    exact eq_of_sub_eq_zero (by rw [← hjac]; abel)

/-- Characteristic-free `LieAlgebra R` structure on `LinearMap.ker (reₗ a (0 : R) b)` equipped
with `QuaternionAlgebra.pureCrossLieRing a b`. -/
@[instance_reducible]
def pureCrossLieAlgebra (a b : R) :
    @LieAlgebra R (LinearMap.ker (reₗ a (0 : R) b)) _ (pureCrossLieRing a b) :=
  @LieAlgebra.mk R (LinearMap.ker (reₗ a (0 : R) b)) _ (pureCrossLieRing a b) _
    (fun r u v ↦ map_smul (pureCrossProd a b u) r v)

private theorem normForm_coe_add_of_re_eq_zero {a b : R} (r : R) {w : ℍ[R,a,b]}
    (hw : w.re = 0) :
    normForm a 0 b ((r : ℍ[R,a,b]) + w) = r ^ 2 + normForm a 0 b w := by
  simp only [normForm_apply_coordinates, re_add, imI_add, imJ_add, imK_add, re_coe, imI_coe,
    imJ_coe, imK_coe, hw, add_zero, zero_add, zero_mul]
  ring

/-- Generalized Lagrange norm identity on `ℍ[R,a,b]` over any commutative ring `R`:
`normForm a 0 b (crossProd a b x y) + (x.im * y.im).re ^ 2 =
normForm a 0 b x.im * normForm a 0 b y.im`. -/
theorem normForm_crossProd_add_sq_re_mul (a b : R) (x y : ℍ[R,a,b]) :
    normForm a 0 b (crossProd a b x y) + (x.im * y.im).re ^ 2 =
      normForm a 0 b x.im * normForm a 0 b y.im := by
  conv_rhs =>
    rw [← normForm_mul, im_mul_im a b x y,
      normForm_coe_add_of_re_eq_zero _ (re_crossProd a b x y), add_comm]

/-- Specialization of the Lagrange norm identity to pure quaternions `u, v : ℍ[R,a,b]`. -/
theorem normForm_crossProd_add_sq_re_mul_of_re_eq_zero {a b : R} {u v : ℍ[R,a,b]}
    (hu : u.re = 0) (hv : v.re = 0) :
    normForm a 0 b (crossProd a b u v) + (u * v).re ^ 2 =
      normForm a 0 b u * normForm a 0 b v := by
  have hu' : u.im = u := im_eq_self_iff.mpr hu
  have hv' : v.im = v := im_eq_self_iff.mpr hv
  simpa only [hu', hv'] using normForm_crossProd_add_sq_re_mul a b u v

/-- Pure-norm-form Lagrange identity on `LinearMap.ker (reₗ a (0 : R) b)`. -/
theorem pureNormForm_pureCrossProd_add_sq_re_mul (a b : R)
    (u v : LinearMap.ker (reₗ a (0 : R) b)) :
    pureNormForm a b (pureCrossProd a b u v) + ((u : ℍ[R,a,b]) * v).re ^ 2 =
      pureNormForm a b u * pureNormForm a b v := by
  simpa only [pureNormForm_apply, coe_pureCrossProd] using
    normForm_crossProd_add_sq_re_mul_of_re_eq_zero u.property v.property

/-- Characteristic-free quadratic skew-symmetry of `crossProd a b q` with respect to
`QuadraticMap.polar (normForm a 0 b)`. -/
@[simp]
theorem polar_normForm_crossProd_self (a b : R) (q x : ℍ[R,a,b]) :
    QuadraticMap.polar (normForm a 0 b) x (crossProd a b q x) = 0 := by
  rw [polar_normForm]
  simp only [re_add, re_mul, re_star, imI_star, imJ_star, imK_star, re_crossProd, imI_crossProd,
    imJ_crossProd, imK_crossProd, zero_mul, mul_zero, add_zero]
  ring

/-- Characteristic-free bilinear skew-symmetry of `crossProd a b q` with respect to
`QuadraticMap.polar (normForm a 0 b)`. -/
theorem polar_normForm_crossProd_add (a b : R) (q x y : ℍ[R,a,b]) :
    QuadraticMap.polar (normForm a 0 b) (crossProd a b q x) y +
      QuadraticMap.polar (normForm a 0 b) x (crossProd a b q y) = 0 := by
  have h := polar_normForm_crossProd_self a b q (x + y)
  rw [map_add, QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
    QuadraticMap.polar_add_right, polar_normForm_crossProd_self, polar_normForm_crossProd_self,
    zero_add, add_zero, QuadraticMap.polar_comm (⇑(normForm a 0 b)) y, add_comm] at h
  exact h

end CrossIdentities

section InnerDerivations

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R]

/-- Bundled inner `R`-derivation `x ↦ q * x - x * q` of `ℍ[R,c₁,c₂,c₃]`, packaged as an `R`-linear
map into `TauCeti.derivationLieAlgebra R ℍ[R,c₁,c₂,c₃]`. -/
def innerDerivation (c₁ c₂ c₃ : R) :
    ℍ[R,c₁,c₂,c₃] →ₗ[R] TauCeti.derivationLieAlgebra R ℍ[R,c₁,c₂,c₃] :=
  (TauCeti.innerDerivation R (A := ℍ[R,c₁,c₂,c₃])).toLinearMap

/-- Explicit bridge identifying `QuaternionAlgebra.innerDerivation` with
`TauCeti.innerDerivation`. -/
theorem innerDerivation_def (c₁ c₂ c₃ : R) (q : ℍ[R,c₁,c₂,c₃]) :
    innerDerivation c₁ c₂ c₃ q = TauCeti.innerDerivation R q := (rfl)

/-- Evaluation formula `(innerDerivation c₁ c₂ c₃ q) x = q * x - x * q`. -/
@[simp, grind =]
theorem innerDerivation_apply (c₁ c₂ c₃ : R) (q x : ℍ[R,c₁,c₂,c₃]) :
    (innerDerivation c₁ c₂ c₃ q : Module.End R ℍ[R,c₁,c₂,c₃]) x = q * x - x * q := by
  rw [innerDerivation_def, TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def]

/-- Associative Leibniz rule for `QuaternionAlgebra.innerDerivation`. -/
theorem innerDerivation_mul (c₁ c₂ c₃ : R) (q x y : ℍ[R,c₁,c₂,c₃]) :
    (innerDerivation c₁ c₂ c₃ q : Module.End R ℍ[R,c₁,c₂,c₃]) (x * y) =
      (innerDerivation c₁ c₂ c₃ q : Module.End R ℍ[R,c₁,c₂,c₃]) x * y +
        x * (innerDerivation c₁ c₂ c₃ q : Module.End R ℍ[R,c₁,c₂,c₃]) y :=
  TauCeti.derivationLieAlgebra.leibniz (innerDerivation c₁ c₂ c₃ q) x y

/-- Scalar quaternions induce the zero inner derivation. -/
@[simp]
theorem innerDerivation_coe (c₁ c₂ c₃ r : R) :
    innerDerivation c₁ c₂ c₃ (r : ℍ[R,c₁,c₂,c₃]) = 0 :=
  TauCeti.derivationLieAlgebra.ext fun x ↦ by
    simp [coe_commutes]

/-- Replacing `q` by `q.im` leaves `QuaternionAlgebra.innerDerivation` unchanged. -/
@[simp]
theorem innerDerivation_im (c₁ c₂ c₃ : R) (q : ℍ[R,c₁,c₂,c₃]) :
    innerDerivation c₁ c₂ c₃ q.im = innerDerivation c₁ c₂ c₃ q := by
  rw [← sub_re_self q, map_sub, innerDerivation_coe, sub_zero]

/-- On `ℍ[R,a,b]`, every inner derivation maps `ℍ[R,a,b]` into the pure quaternion submodule
`LinearMap.ker (reₗ a (0 : R) b)`. -/
theorem innerDerivation_mem_ker_reₗ (a b : R) (q x : ℍ[R,a,b]) :
    (innerDerivation a 0 b q : Module.End R ℍ[R,a,b]) x ∈
      LinearMap.ker (reₗ a (0 : R) b) := by
  rw [innerDerivation_apply]
  exact commutator_mem_ker_reₗ a b q x

/-- On `ℍ[R,a,b]`, every inner derivation stabilizes `LinearMap.ker (reₗ a (0 : R) b)`. -/
theorem innerDerivation_mem_stableDerivations_ker_reₗ (a b : R) (q : ℍ[R,a,b]) :
    innerDerivation a 0 b q ∈
      TauCeti.stableDerivations R (LinearMap.ker (reₗ a (0 : R) b)) :=
  (TauCeti.mem_stableDerivations R _ _).mpr fun x _ ↦ innerDerivation_mem_ker_reₗ a b q x

/-- On `ℍ[R,a,b]`, `QuaternionAlgebra.innerDerivation` acts as twice `QuaternionAlgebra.crossProd`.
-/
theorem innerDerivation_eq_two_smul_crossProd (a b : R) (q x : ℍ[R,a,b]) :
    (innerDerivation a 0 b q : Module.End R ℍ[R,a,b]) x = (2 : R) • crossProd a b q x := by
  rw [innerDerivation_apply, commutator_eq_two_smul_crossProd]

private theorem star_commutator (c₁ c₂ c₃ : R) (q x : ℍ[R,c₁,c₂,c₃]) :
    star (q * x - x * q) = q * star x - star x * q := by
  rw [star_sub, star_mul, star_mul, star_eq_two_re_sub q, mul_sub, sub_mul, coe_commutes]
  abel

/-- Every inner derivation of `ℍ[R,c₁,c₂,c₃]` commutes with canonical quaternion conjugation
`star`. -/
theorem star_innerDerivation (c₁ c₂ c₃ : R) (q x : ℍ[R,c₁,c₂,c₃]) :
    star ((innerDerivation c₁ c₂ c₃ q : Module.End R ℍ[R,c₁,c₂,c₃]) x) =
      (innerDerivation c₁ c₂ c₃ q : Module.End R ℍ[R,c₁,c₂,c₃]) (star x) := by
  rw [innerDerivation_apply, innerDerivation_apply, star_commutator]

/-- Every inner derivation of `ℍ[R,c₁,c₂,c₃]` is quadratically skew-adjoint for
`QuadraticMap.polar (normForm c₁ c₂ c₃)` over any commutative ring `R`. -/
theorem polar_normForm_innerDerivation_self (c₁ c₂ c₃ : R) (q x : ℍ[R,c₁,c₂,c₃]) :
    QuadraticMap.polar (normForm c₁ c₂ c₃) x
      ((innerDerivation c₁ c₂ c₃ q : Module.End R ℍ[R,c₁,c₂,c₃]) x) = 0 := by
  rw [polar_normForm, innerDerivation_apply, star_commutator]
  have hzero : x * (q * star x - star x * q) + (q * x - x * q) * star x = 0 := by
    calc
      x * (q * star x - star x * q) + (q * x - x * q) * star x
          = q * (x * star x) - (x * star x) * q := by noncomm_ring
      _ = q * (normForm c₁ c₂ c₃ x : ℍ[R,c₁,c₂,c₃]) -
            (normForm c₁ c₂ c₃ x : ℍ[R,c₁,c₂,c₃]) * q := by rw [self_mul_star]
      _ = 0 := sub_eq_zero.mpr (coe_commutes (normForm c₁ c₂ c₃ x) q).symm
  rw [hzero, re_zero]

/-- Every inner derivation of `ℍ[R,c₁,c₂,c₃]` is skew-symmetric with respect to
`QuadraticMap.polar (normForm c₁ c₂ c₃)` over any commutative ring `R`. -/
theorem polar_normForm_innerDerivation_add (c₁ c₂ c₃ : R) (q x y : ℍ[R,c₁,c₂,c₃]) :
    QuadraticMap.polar (normForm c₁ c₂ c₃)
        ((innerDerivation c₁ c₂ c₃ q : Module.End R ℍ[R,c₁,c₂,c₃]) x) y +
      QuadraticMap.polar (normForm c₁ c₂ c₃) x
        ((innerDerivation c₁ c₂ c₃ q : Module.End R ℍ[R,c₁,c₂,c₃]) y) = 0 := by
  have h := polar_normForm_innerDerivation_self c₁ c₂ c₃ q (x + y)
  rw [map_add, QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
    QuadraticMap.polar_add_right, polar_normForm_innerDerivation_self,
    polar_normForm_innerDerivation_self, zero_add, add_zero,
    QuadraticMap.polar_comm (⇑(normForm c₁ c₂ c₃)) y, add_comm] at h
  exact h

end InnerDerivations

/-! ### 5. Domain-Authentic Nontriviality and Characteristic-2 Separating Witnesses -/

section Witnesses

/-- Over `ℤ`, the pure Hamilton quaternion basis elements `i = ⟨0, 1, 0, 0⟩` and
`j = ⟨0, 0, 1, 0⟩` in `LinearMap.ker (reₗ (-1 : ℤ) (0 : ℤ) (-1))` have nonzero Lie bracket
`⁅i, j⁆ = 2 k ≠ 0`, and `innerDerivation (-1) 0 (-1) i ≠ 0`. -/
theorem pure_bracket_ij_int_ne_zero :
    let u : LinearMap.ker (reₗ (-1 : ℤ) (0 : ℤ) (-1)) := ⟨⟨0, 1, 0, 0⟩, rfl⟩
    let v : LinearMap.ker (reₗ (-1 : ℤ) (0 : ℤ) (-1)) := ⟨⟨0, 0, 1, 0⟩, rfl⟩
    ⁅u, v⁆ = ⟨⟨0, 0, 0, 2⟩, rfl⟩ ∧
      ⁅u, v⁆ ≠ 0 ∧
      innerDerivation (-1 : ℤ) 0 (-1) (u : ℍ[ℤ]) ≠ 0 := by
  intro u v
  have hbr : ⁅u, v⁆ = ⟨⟨0, 0, 0, 2⟩, rfl⟩ := by
    ext1
    ext <;> simp [u, v]
  have hne : ⁅u, v⁆ ≠ 0 := by
    rw [hbr]
    intro h0
    have hk := congrArg (fun z : LinearMap.ker (reₗ (-1 : ℤ) (0 : ℤ) (-1)) ↦ (z : ℍ[ℤ]).imK) h0
    norm_num at hk
  have hder : innerDerivation (-1 : ℤ) 0 (-1) (u : ℍ[ℤ]) ≠ 0 := by
    intro h0
    have hv := congrArg (fun D : TauCeti.derivationLieAlgebra ℤ ℍ[ℤ] ↦
      (D : Module.End ℤ ℍ[ℤ]) (v : ℍ[ℤ])) h0
    simp only [innerDerivation_apply, ZeroMemClass.coe_zero, LinearMap.zero_apply] at hv
    exact hne (Subtype.ext hv)
  exact ⟨hbr, hne, hder⟩

/-- Over `ℤ`, `(⟨0, 1, 0, 0⟩ : ℍ[ℤ]) ^ 2` lies in `Set.range (algebraMap ℤ ℍ[ℤ])` whereas
`(⟨1, 1, 0, 0⟩ : ℍ[ℤ]) ^ 2` does not, witnessing both branches of
`QuaternionAlgebra.sq_mem_range_algebraMap_iff`. -/
theorem sq_mem_range_algebraMap_int_witness :
    (⟨0, 1, 0, 0⟩ : ℍ[ℤ]) ^ 2 ∈ Set.range (algebraMap ℤ ℍ[ℤ]) ∧
      (⟨1, 1, 0, 0⟩ : ℍ[ℤ]) ^ 2 ∉ Set.range (algebraMap ℤ ℍ[ℤ]) := by
  refine ⟨sq_mem_range_algebraMap_iff.mpr (Or.inl rfl), ?_⟩
  rw [sq_mem_range_algebraMap_iff]
  rintro (hre | him)
  · exact one_ne_zero hre
  · exact one_ne_zero (congrArg imI him)

/-- Over `ZMod 2`, the ring commutator of `i = ⟨0, 1, 0, 0⟩` and `j = ⟨0, 0, 1, 0⟩` in
`ℍ[ZMod 2]` vanishes, whereas the characteristic-free cross product
`crossProd (-1) (-1) i j = k = ⟨0, 0, 0, 1⟩` is nonzero. -/
theorem commutator_eq_zero_and_crossProd_ne_zero_zmod_two :
    let i : ℍ[ZMod 2] := ⟨0, 1, 0, 0⟩
    let j : ℍ[ZMod 2] := ⟨0, 0, 1, 0⟩
    i * j - j * i = 0 ∧
      crossProd (-1 : ZMod 2) (-1) i j = ⟨0, 0, 0, 1⟩ ∧
      crossProd (-1 : ZMod 2) (-1) i j ≠ 0 := by
  intro i j
  have hcomm : i * j - j * i = 0 := by
    rw [commutator_eq_two_smul_crossProd]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_smul]
  have hcp : crossProd (-1 : ZMod 2) (-1) i j = ⟨0, 0, 0, 1⟩ := by
    ext <;> simp [i, j]
  have hne : crossProd (-1 : ZMod 2) (-1) i j ≠ 0 := by
    rw [hcp]
    intro h0
    exact one_ne_zero (congrArg imK h0)
  exact ⟨hcomm, hcp, hne⟩

end Witnesses

end QuaternionAlgebra

namespace Quaternion

variable {R : Type*} [CommRing R]

/-- Hamilton-quaternion Lagrange identity for `Quaternion.normSq` over any commutative ring `R`. -/
theorem normSq_crossProd_add_sq_re_mul (x y : ℍ[R]) :
    normSq (QuaternionAlgebra.crossProd (-1) (-1) x y) + (x.im * y.im).re ^ 2 =
      normSq x.im * normSq y.im := by
  simp only [normSq_eq_normForm]
  exact QuaternionAlgebra.normForm_crossProd_add_sq_re_mul (-1) (-1) x y

/-- Pure Hamilton-quaternion Lagrange identity for `Quaternion.normSq`. -/
theorem normSq_crossProd_add_sq_re_mul_of_re_eq_zero {u v : ℍ[R]}
    (hu : u.re = 0) (hv : v.re = 0) :
    normSq (QuaternionAlgebra.crossProd (-1) (-1) u v) + (u * v).re ^ 2 =
      normSq u * normSq v := by
  simp only [normSq_eq_normForm]
  exact QuaternionAlgebra.normForm_crossProd_add_sq_re_mul_of_re_eq_zero hu hv

end Quaternion

end
