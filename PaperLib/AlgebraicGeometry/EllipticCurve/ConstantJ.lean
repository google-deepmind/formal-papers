module

public import PaperLib.AlgebraicGeometry.EllipticCurve.EisensteinCM
public import PaperLib.AlgebraicGeometry.EllipticCurve.SpecialAut
public import TauCeti.NumberTheory.Zsqrtd.Basic

import Mathlib.LinearAlgebra.Dimension.Domain
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.NagellLutz
import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Even-Rank Parity, Exact Low-Order Torsion, and Rational-Function Integrality for Constant-$j$

This module develops three reusable tools for short Weierstrass elliptic curves, focused on the
constant-$j$ curves $y^2 = x^3 + A x$ ($j = 1728$) and $y^2 = x^3 + B$ ($j = 0$) and on integral
short Weierstrass models over rational function fields $F(t)$ of characteristic zero:

1. **Even-rank parity for modules over rank-$2$ orders**: any module $M$ over a finite integral
   domain $\mathcal{O}/\mathbb{Z}$ of rank $2$ satisfies $\mathrm{rank}_{\mathbb{Z}}(M) =
   2\,\mathrm{rank}_{\mathcal{O}}(M)$ and hence has even $\mathbb{Z}$-rank. Specializing to the
   Gaussian integers $\mathbb{Z}[i]$ and Eisenstein integers $\mathbb{Z}[\omega]$ via the explicit
   complex-multiplication automorphisms $(x, y) \mapsto (-x, i y)$ on $y^2 = x^3 + A x$ and
   $(x, y) \mapsto (\omega x, y)$ on $y^2 = x^3 + B$ yields even $\mathbb{Z}$-rank for their
   rational point groups whenever the relevant roots of unity lie in the base field.
2. **Exact algebraic $2$-, $3$-, and $4$-torsion criteria**: over a field $K$ of characteristic
   different from $2$ (and $3$ for $j = 0$), we give exact algebraic characterizations of order-$2$
   points on $y^2 = x^3 + A x + B$, full $2$-torsion and exact $4$-torsion criteria on
   $y^2 = x^3 + A x$ (including the fourth-power criterion $A = g^4$ when $2$ and $-1$ are squares
   in $K$), and exact $2$-torsion and $3$-torsion criteria on $y^2 = x^3 + B$ (including the
   off-axis $3$-torsion criterion $x \ne 0$).
3. **Equicharacteristic-zero Nagell--Lutz integrality over $F(t)$**: for a characteristic-zero
   field $F$ and $A, B \in F[X]$, every nonzero torsion point on $(y^2 = x^3 + A x + B)_{F(X)}$
   has polynomial coordinates $x, y \in F[X]$ (`denom = 1`). Consequently, any point with a
   nonconstant denominator (or any polynomial point $(x_0, y_0)$ with an irreducible divisor $p$ of
   $y_0$ not dividing $3 x_0^2 + A$, such as a simple root of $y_0$ away from $3 x_0^2 + A = 0$)
   has infinite order.

## Main declarations

* `GaussianInt.linearEquivProd`, `GaussianInt.finrank_int_eq_two`: computable $\mathbb{Z}$-linear
  equivalence and $\mathbb{Z}$-rank $2$ of the Gaussian integers $\mathbb{Z}[i]$.
* `Module.rank_int_eq_two_mul_of_finrank_eq_two`, `Module.finrank_int_eq_two_mul_of_finrank_eq_two`,
  `Module.even_finrank_int_of_finrank_eq_two`, `Module.even_finrank_int_of_module_gaussianInt`,
  `Module.even_finrank_int_of_module_eisensteinInt`: unconditional cardinal-rank identity and
  even $\mathbb{Z}$-rank for finite-rank modules over rank-$2$ integral domains, specialized to
  $\mathbb{Z}[i]$ and $\mathbb{Z}[\omega]$.
* `WeierstrassCurve.shortCurveZeroRightAut`,
  `WeierstrassCurve.gaussianIntModuleShortCurveZeroRight`,
  `WeierstrassCurve.rank_int_shortCurve_zero_right`,
  `WeierstrassCurve.even_finrank_int_shortCurve_zero_right`: explicit order-$4$ automorphism
  $(x, y) \mapsto (-x, i y)$, $\mathbb{Z}[i]$-module structure, cardinal-rank identity, and even
  $\mathbb{Z}$-rank on $y^2 = x^3 + A x$.
* `WeierstrassCurve.shortCurveZeroLeftAut`,
  `WeierstrassCurve.eisensteinIntModuleShortCurveZeroLeft`,
  `WeierstrassCurve.rank_int_shortCurve_zero_left`,
  `WeierstrassCurve.even_finrank_int_shortCurve_zero_left`: explicit order-$3$ automorphism
  $(x, y) \mapsto (\omega x, y)$, $\mathbb{Z}[\omega]$-module structure, cardinal-rank identity,
  and even $\mathbb{Z}$-rank on $y^2 = x^3 + B$.
* `WeierstrassCurve.shortCurve_addOrderOf_eq_two_iff`,
  `WeierstrassCurve.shortCurve_zero_right_addOrderOf_zero_zero`,
  `WeierstrassCurve.shortCurve_zero_right_exists_nonzero_x_addOrderOf_eq_two_iff`,
  `WeierstrassCurve.shortCurve_zero_right_two_nsmul_eq_zero_zero_iff`,
  `WeierstrassCurve.shortCurve_zero_right_exists_addOrderOf_eq_four_of_eq_pow_four`,
  `WeierstrassCurve.shortCurve_zero_right_exists_eq_pow_four_of_addOrderOf_eq_four`,
  `WeierstrassCurve.shortCurve_zero_right_not_exists_addOrderOf_eq_four_of_sq`:
  exact $2$- and $4$-torsion criteria for $y^2 = x^3 + A x$.
* `WeierstrassCurve.shortCurve_zero_left_exists_addOrderOf_eq_two_iff`,
  `WeierstrassCurve.shortCurve_zero_left_three_points_of_order_two`,
  `WeierstrassCurve.shortCurve_zero_left_addOrderOf_eq_three_iff`,
  `WeierstrassCurve.shortCurve_zero_left_addOrderOf_zero_of_sq`,
  `WeierstrassCurve.shortCurve_zero_left_exists_addOrderOf_eq_three_iff_isSquare`,
  `WeierstrassCurve.shortCurve_zero_left_exists_nonzero_x_addOrderOf_eq_three_iff`:
  exact $2$- and $3$-torsion criteria for $y^2 = x^3 + B$.
* `WeierstrassCurve.shortCurve_ratFunc_isInteger_of_isOfFinAddOrder`,
  `WeierstrassCurve.shortCurve_ratFunc_not_isOfFinAddOrder_of_irreducible_dvd_denom`,
  `WeierstrassCurve.shortCurve_ratFunc_not_isOfFinAddOrder_of_natDegree_denom_pos`,
  `WeierstrassCurve.shortCurve_ratFunc_not_isOfFinAddOrder_of_irreducible_dvd_y`,
  `WeierstrassCurve.shortCurve_ratFunc_not_isOfFinAddOrder_of_eval_y_eq_zero`:
  equicharacteristic-zero Nagell--Lutz integrality over $F(X)$ and its doubling non-torsion
  corollaries.
* `WeierstrassCurve.constantJ_rank_and_rat_witnesses`,
  `WeierstrassCurve.constantJ_torsion_witnesses_zmod`,
  `WeierstrassCurve.shortCurve_ratFunc_infinite_order_and_sharpness_witness`:
  concrete positive, negative, and sharpness witnesses over $\mathbb{Z}$, $\mathbb{Q}$,
  $\mathbb{F}_7$, $\mathbb{F}_{17}$, and $\mathbb{Q}(X)$.
-/

public section

open Polynomial

/-! ### Even-rank parity for modules over rank-2 quadratic orders -/

namespace GaussianInt

/-- Linear equivalence $\mathbb{Z}[i] \simeq_{\mathbb{Z}} \mathbb{Z} \times \mathbb{Z}$ sending
$a + b i \mapsto (a, b)$. -/
def linearEquivProd : GaussianInt ≃ₗ[ℤ] ℤ × ℤ where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' n z := by
    ext <;> simp [zsmul_eq_mul]

/-- Definitional formula for `GaussianInt.linearEquivProd`. -/
theorem linearEquivProd_def (z : GaussianInt) : linearEquivProd z = (z.re, z.im) := (rfl)

@[simp]
theorem linearEquivProd_apply (z : GaussianInt) : linearEquivProd z = (z.re, z.im) := (rfl)

@[simp]
theorem linearEquivProd_symm_apply (p : ℤ × ℤ) :
    linearEquivProd.symm p = (⟨p.1, p.2⟩ : GaussianInt) := (rfl)

/-- The Gaussian integers $\mathbb{Z}[i]$ have $\mathbb{Z}$-rank $2$. -/
theorem finrank_int_eq_two : Module.finrank ℤ GaussianInt = 2 := by
  rw [linearEquivProd.finrank_eq, Module.finrank_prod, Module.finrank_self]

end GaussianInt

namespace Module

/-- Unconditional cardinal-rank tower law specialization: if $\mathcal{O}$ is an integral domain
that is finite of $\mathbb{Z}$-rank $2$, then any $\mathcal{O}$-module $M$ satisfies
$\mathrm{rank}_{\mathbb{Z}}(M) = 2 \cdot \mathrm{rank}_{\mathcal{O}}(M)$ as cardinals. -/
theorem rank_int_eq_two_mul_of_finrank_eq_two.{u, v}
    (O : Type u) [CommRing O] [IsDomain O] [Module.Finite ℤ O]
    (hO : Module.finrank ℤ O = 2)
    (M : Type v) [AddCommGroup M] [Module O M] :
    Cardinal.lift.{u} (Module.rank ℤ M) = 2 * Cardinal.lift.{u} (Module.rank O M) := by
  have : Algebra.IsAlgebraic ℤ O := Algebra.IsAlgebraic.of_finite ℤ O
  have hcard : Module.rank ℤ O = (2 : Cardinal) := by
    rw [← Module.finrank_eq_rank ℤ O, hO]
    norm_num
  have h := Algebra.IsAlgebraic.lift_rank_mul_lift_rank ℤ O M
  rw [hcard, Cardinal.lift_ofNat] at h
  exact h.symm

/-- Tower law specialization: if $\mathcal{O}$ is an integral domain that is finite of
$\mathbb{Z}$-rank $2$, then any finitely generated $\mathbb{Z}$-module $M$ with an
$\mathcal{O}$-module structure satisfies
$\mathrm{rank}_{\mathbb{Z}}(M) = 2\,\mathrm{rank}_{\mathcal{O}}(M)$. -/
theorem finrank_int_eq_two_mul_of_finrank_eq_two.{u, v}
    (O : Type u) [CommRing O] [IsDomain O] [Module.Finite ℤ O]
    (hO : Module.finrank ℤ O = 2)
    (M : Type v) [AddCommGroup M] [Module.Finite ℤ M] [Module O M] :
    Module.finrank ℤ M = 2 * Module.finrank O M := by
  have : Module.Finite O M := Module.Finite.of_restrictScalars_finite ℤ O M
  have hcard := rank_int_eq_two_mul_of_finrank_eq_two O hO M
  rw [← Module.finrank_eq_rank ℤ M, ← Module.finrank_eq_rank O M,
    Cardinal.lift_natCast, Cardinal.lift_natCast] at hcard
  exact_mod_cast hcard

/-- Any finitely generated $\mathbb{Z}$-module $M$ carrying a module structure over an integral
domain $\mathcal{O}$ finite of $\mathbb{Z}$-rank $2$ has even $\mathbb{Z}$-rank. -/
theorem even_finrank_int_of_finrank_eq_two
    (O : Type*) [CommRing O] [IsDomain O] [Module.Finite ℤ O]
    (hO : Module.finrank ℤ O = 2)
    (M : Type*) [AddCommGroup M] [Module.Finite ℤ M] [Module O M] :
    Even (Module.finrank ℤ M) := by
  rw [even_iff_two_dvd, finrank_int_eq_two_mul_of_finrank_eq_two O hO M]
  exact dvd_mul_right 2 _

/-- Any finitely generated $\mathbb{Z}$-module carrying a $\mathbb{Z}[i]$-module structure has
even $\mathbb{Z}$-rank. -/
theorem even_finrank_int_of_module_gaussianInt
    (M : Type*) [AddCommGroup M] [Module.Finite ℤ M] [Module GaussianInt M] :
    Even (Module.finrank ℤ M) :=
  even_finrank_int_of_finrank_eq_two GaussianInt GaussianInt.finrank_int_eq_two M

/-- Any finitely generated $\mathbb{Z}$-module carrying a $\mathbb{Z}[\omega]$-module structure has
even $\mathbb{Z}$-rank. -/
theorem even_finrank_int_of_module_eisensteinInt
    (M : Type*) [AddCommGroup M] [Module.Finite ℤ M] [Module EisensteinInt M] :
    Even (Module.finrank ℤ M) :=
  even_finrank_int_of_finrank_eq_two EisensteinInt (QuadraticAlgebra.finrank_eq_two (-1) (-1)) M

end Module

namespace WeierstrassCurve

/-! ### Explicit complex-multiplication automorphisms and even-rank corollaries -/

section CMPointActions

variable {K : Type*} [Field K]

private lemma scaleHom_inv_unitOfSqEqNegOne_smul (A : K) {i : K} (hi : i ^ 2 = -1) :
    VariableChange.scaleHom (unitOfSqEqNegOne hi)⁻¹ • shortCurve A 0 = shortCurve A 0 := by
  rw [VariableChange.scaleHom_smul_shortCurve, inv_inv, coe_unitOfSqEqNegOne, mul_zero]
  have hi4 : i ^ 4 = 1 := by linear_combination (i ^ 2 - 1) * hi
  rw [hi4, one_mul]

/-- Over a field $K$ with $i^2 = -1$, the scaling $(x, y) \mapsto (-x, i y)$ preserves
nonsingularity on $y^2 = x^3 + A x$. -/
theorem shortCurve_zero_right_nonsingular_neg_mul (A : K) {i : K} (hi : i ^ 2 = -1) {x y : K}
    (h : (shortCurve A 0).toAffine.Nonsingular x y) :
    (shortCurve A 0).toAffine.Nonsingular (-x) (i * y) := by
  have hi0 : i ≠ 0 := fun h0 ↦ one_ne_zero (α := K) (by rw [h0] at hi; linear_combination hi)
  rw [Affine.nonsingular_iff', shortCurve_equation_iff] at h ⊢
  refine ⟨by linear_combination y ^ 2 * hi - h.1, ?_⟩
  simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, zero_mul, zero_sub,
    add_zero, neg_ne_zero] at h ⊢
  rcases h.2 with hx | hy
  · exact Or.inl (by simpa [neg_sq] using hx)
  · exact Or.inr (by
      have : 2 * (i * y) = i * (2 * y) := by ring
      rw [this]
      exact mul_ne_zero hi0 hy)

variable [DecidableEq K]

/-- Explicit additive group automorphism $(x, y) \mapsto (-x, i y)$ on the nonsingular points of
$y^2 = x^3 + A x$ over a field $K$ containing a square root $i$ of $-1$. -/
noncomputable def shortCurveZeroRightAut (A : K) {i : K} (hi : i ^ 2 = -1) :
    (shortCurve A 0).toAffine.Point ≃+ (shortCurve A 0).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point)
      (scaleHom_inv_unitOfSqEqNegOne_smul A hi).symm).trans
    (Affine.Point.addEquivVariableChange (shortCurve A 0)
      (VariableChange.scaleHom (unitOfSqEqNegOne hi)⁻¹))

/-- The automorphism `shortCurveZeroRightAut` fixes the point at infinity. -/
@[simp]
theorem shortCurveZeroRightAut_zero (A : K) {i : K} (hi : i ^ 2 = -1) :
    shortCurveZeroRightAut A hi 0 = 0 :=
  map_zero _

/-- On affine points, `shortCurveZeroRightAut` sends $(x, y)$ to $(-x, i y)$. -/
@[simp]
theorem shortCurveZeroRightAut_some (A : K) {i : K} (hi : i ^ 2 = -1) {x y : K}
    (h : (shortCurve A 0).toAffine.Nonsingular x y) :
    shortCurveZeroRightAut A hi (.some x y h) =
      .some (-x) (i * y) (shortCurve_zero_right_nonsingular_neg_mul A hi h) := by
  have hsq : (-i) ^ 2 = -1 := by linear_combination hi
  have hcu : (-i) ^ 3 = i := by linear_combination -i * hi
  rw [shortCurveZeroRightAut, AddEquiv.trans_apply, AddEquiv.cast_apply,
    Affine.Point.cast_some (scaleHom_inv_unitOfSqEqNegOne_smul A hi).symm,
    Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some]
  simp only [VariableChange.scaleHom_u, VariableChange.scaleHom_r, VariableChange.scaleHom_s,
    VariableChange.scaleHom_t, coe_unitOfSqEqNegOne_inv, hsq, hcu, neg_one_mul, add_zero,
    zero_mul, mul_zero]

/-- On affine points, the inverse of `shortCurveZeroRightAut` sends $(x, y)$ to $(-x, -i y)$. -/
@[simp]
theorem shortCurveZeroRightAut_symm_some (A : K) {i : K} (hi : i ^ 2 = -1) {x y : K}
    (h : (shortCurve A 0).toAffine.Nonsingular x y) :
    (shortCurveZeroRightAut A hi).symm (.some x y h) =
      .some (-x) (-i * y)
        (shortCurve_zero_right_nonsingular_neg_mul A (by linear_combination hi) h) := by
  apply (shortCurveZeroRightAut A hi).injective
  rw [AddEquiv.apply_symm_apply, shortCurveZeroRightAut_some]
  simp only [Affine.Point.some.injEq, neg_neg, true_and]
  linear_combination y * hi

/-- Squaring `shortCurveZeroRightAut` equals negation: $\varphi(\varphi(P)) = -P$. -/
@[simp]
theorem shortCurveZeroRightAut_apply_apply (A : K) {i : K} (hi : i ^ 2 = -1)
    (P : (shortCurve A 0).toAffine.Point) :
    shortCurveZeroRightAut A hi (shortCurveZeroRightAut A hi P) = -P := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Affine.Point.zero_def]
  · rw [shortCurveZeroRightAut_some, shortCurveZeroRightAut_some]
    change Affine.Point.some (- -x) (i * (i * y)) _ =
      Affine.Point.some x ((shortCurve A 0).toAffine.negY x y) _
    simp only [Affine.Point.some.injEq, neg_neg, Affine.negY, shortCurve_a₁, shortCurve_a₃,
      zero_mul, sub_zero, true_and]
    linear_combination y * hi

/-- Applying `shortCurveZeroRightAut` four times is the identity. -/
theorem shortCurveZeroRightAut_iterate_four (A : K) {i : K} (hi : i ^ 2 = -1)
    (P : (shortCurve A 0).toAffine.Point) :
    (shortCurveZeroRightAut A hi)^[4] P = P := by
  simp [Function.iterate_succ_apply']

/-- Explicit $\mathbb{Z}[i]$-module structure on the rational point group of $y^2 = x^3 + A x$
via $(a + b i) \cdot P = a P + b\,\varphi(P)$. -/
@[instance_reducible]
noncomputable def gaussianIntModuleShortCurveZeroRight (A : K) {i : K} (hi : i ^ 2 = -1) :
    Module GaussianInt (shortCurve A 0).toAffine.Point where
  smul z P := z.re • P + z.im • shortCurveZeroRightAut A hi P
  one_smul P := by
    change (1 : ℤ) • P + (0 : ℤ) • shortCurveZeroRightAut A hi P = P
    simp
  mul_smul z w P := by
    set φ := shortCurveZeroRightAut A hi
    have hφ2 : ∀ Q, φ (φ Q) = -Q := shortCurveZeroRightAut_apply_apply A hi
    change (z.re * w.re + (-1) * z.im * w.im) • P + (z.re * w.im + z.im * w.re) • φ P =
      z.re • (w.re • P + w.im • φ P) + z.im • φ (w.re • P + w.im • φ P)
    rw [map_add, map_zsmul, map_zsmul, hφ2, smul_add, smul_add, smul_neg, smul_neg,
      ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    simp only [add_zsmul, neg_mul, one_mul, neg_zsmul]
    abel
  smul_zero z := by
    change z.re • (0 : (shortCurve A 0).toAffine.Point) +
      z.im • shortCurveZeroRightAut A hi 0 = 0
    simp
  smul_add z P Q := by
    change z.re • (P + Q) + z.im • shortCurveZeroRightAut A hi (P + Q) =
      (z.re • P + z.im • shortCurveZeroRightAut A hi P) +
        (z.re • Q + z.im • shortCurveZeroRightAut A hi Q)
    rw [map_add, smul_add, smul_add]
    abel
  add_smul z w P := by
    change (z.re + w.re) • P + (z.im + w.im) • shortCurveZeroRightAut A hi P =
      (z.re • P + z.im • shortCurveZeroRightAut A hi P) +
        (w.re • P + w.im • shortCurveZeroRightAut A hi P)
    rw [add_zsmul, add_zsmul]
    abel
  zero_smul P := by
    change (0 : ℤ) • P + (0 : ℤ) • shortCurveZeroRightAut A hi P = 0
    simp

/-- Definitional scalar-action formula for `gaussianIntModuleShortCurveZeroRight`. -/
theorem gaussianIntModuleShortCurveZeroRight_smul_def (A : K) {i : K} (hi : i ^ 2 = -1)
    (z : GaussianInt) (P : (shortCurve A 0).toAffine.Point) :
    let _ := gaussianIntModuleShortCurveZeroRight A hi
    z • P = z.re • P + z.im • shortCurveZeroRightAut A hi P := (rfl)

/-- Over any field $K$ containing a square root $i$ of $-1$, the cardinal $\mathbb{Z}$-rank of
$y^2 = x^3 + A x$ equals twice its $\mathbb{Z}[i]$-rank. -/
theorem rank_int_shortCurve_zero_right (A : K) {i : K} (hi : i ^ 2 = -1) :
    let _ := gaussianIntModuleShortCurveZeroRight A hi
    Module.rank ℤ (shortCurve A 0).toAffine.Point =
      2 * Module.rank GaussianInt (shortCurve A 0).toAffine.Point := by
  let _ : Module GaussianInt (shortCurve A 0).toAffine.Point :=
    gaussianIntModuleShortCurveZeroRight A hi
  simpa using Module.rank_int_eq_two_mul_of_finrank_eq_two GaussianInt
    GaussianInt.finrank_int_eq_two (shortCurve A 0).toAffine.Point

/-- Over any field $K$ containing a square root $i$ of $-1$, if the rational point group of
$y^2 = x^3 + A x$ is finitely generated as a $\mathbb{Z}$-module, then its Mordell--Weil
$\mathbb{Z}$-rank is even. -/
theorem even_finrank_int_shortCurve_zero_right (A : K) {i : K} (hi : i ^ 2 = -1)
    [Module.Finite ℤ (shortCurve A 0).toAffine.Point] :
    Even (Module.finrank ℤ (shortCurve A 0).toAffine.Point) := by
  let _ : Module GaussianInt (shortCurve A 0).toAffine.Point :=
    gaussianIntModuleShortCurveZeroRight A hi
  exact Module.even_finrank_int_of_module_gaussianInt _

omit [DecidableEq K] in
private lemma scaleHom_inv_cubeRootUnityUnit_smul (B : K) {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    VariableChange.scaleHom (cubeRootUnityUnit hω)⁻¹ • shortCurve 0 B = shortCurve 0 B := by
  rw [VariableChange.scaleHom_smul_shortCurve, inv_inv, coe_cubeRootUnityUnit, mul_zero]
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hω6 : ω ^ 6 = 1 := by
    calc ω ^ 6 = (ω ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hω3, one_pow]
  rw [hω6, one_mul]

omit [DecidableEq K] in
/-- Over a field $K$ with $\zeta^3 = 1$, the scaling $(x, y) \mapsto (\zeta x, y)$ preserves
nonsingularity on $y^2 = x^3 + B$. -/
theorem shortCurve_zero_left_nonsingular_mul (B : K) {ζ : K} (hζ3 : ζ ^ 3 = 1) {x y : K}
    (h : (shortCurve 0 B).toAffine.Nonsingular x y) :
    (shortCurve 0 B).toAffine.Nonsingular (ζ * x) y := by
  have hζ0 : ζ ≠ 0 := fun h0 ↦
    one_ne_zero (α := K) (by rw [h0, zero_pow (by decide)] at hζ3; exact hζ3.symm)
  rw [Affine.nonsingular_iff', shortCurve_equation_iff] at h ⊢
  refine ⟨by rw [mul_pow, hζ3, one_mul]; linear_combination h.1, ?_⟩
  simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, zero_mul, zero_sub,
    add_zero, neg_ne_zero] at h ⊢
  rcases h.2 with hx | hy
  · exact Or.inl (by
      have : 3 * (ζ * x) ^ 2 + 2 * 0 * (ζ * x) = ζ ^ 2 * (3 * x ^ 2 + 2 * 0 * x) := by ring
      rw [this]
      exact mul_ne_zero (pow_ne_zero 2 hζ0) hx)
  · exact Or.inr hy

/-- Explicit additive group automorphism $(x, y) \mapsto (\omega x, y)$ on the nonsingular points
of $y^2 = x^3 + B$ over a field $K$ containing a root $\omega$ of $\omega^2 + \omega + 1 = 0$. -/
noncomputable def shortCurveZeroLeftAut (B : K) {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    (shortCurve 0 B).toAffine.Point ≃+ (shortCurve 0 B).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point)
      (scaleHom_inv_cubeRootUnityUnit_smul B hω).symm).trans
    (Affine.Point.addEquivVariableChange (shortCurve 0 B)
      (VariableChange.scaleHom (cubeRootUnityUnit hω)⁻¹))

/-- The automorphism `shortCurveZeroLeftAut` fixes the point at infinity. -/
@[simp]
theorem shortCurveZeroLeftAut_zero (B : K) {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    shortCurveZeroLeftAut B hω 0 = 0 :=
  map_zero _

/-- On affine points, `shortCurveZeroLeftAut` sends $(x, y)$ to $(\omega x, y)$. -/
@[simp]
theorem shortCurveZeroLeftAut_some (B : K) {ω : K} (hω : ω ^ 2 + ω + 1 = 0) {x y : K}
    (h : (shortCurve 0 B).toAffine.Nonsingular x y) :
    shortCurveZeroLeftAut B hω (.some x y h) =
      .some (ω * x) y
        (shortCurve_zero_left_nonsingular_mul B (by linear_combination (ω - 1) * hω) h) := by
  have hsq : (ω ^ 2) ^ 2 = ω := by linear_combination (ω ^ 2 - ω) * hω
  have hcu : (ω ^ 2) ^ 3 = 1 := by linear_combination (ω ^ 4 - ω ^ 3 + ω - 1) * hω
  rw [shortCurveZeroLeftAut, AddEquiv.trans_apply, AddEquiv.cast_apply,
    Affine.Point.cast_some (scaleHom_inv_cubeRootUnityUnit_smul B hω).symm,
    Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some]
  simp only [VariableChange.scaleHom_u, VariableChange.scaleHom_r, VariableChange.scaleHom_s,
    VariableChange.scaleHom_t, coe_cubeRootUnityUnit_inv, hsq, hcu, one_mul, add_zero,
    zero_mul, mul_zero]

/-- On affine points, the inverse of `shortCurveZeroLeftAut` sends $(x, y)$ to
$(\omega^2 x, y)$. -/
@[simp]
theorem shortCurveZeroLeftAut_symm_some (B : K) {ω : K} (hω : ω ^ 2 + ω + 1 = 0) {x y : K}
    (h : (shortCurve 0 B).toAffine.Nonsingular x y) :
    (shortCurveZeroLeftAut B hω).symm (.some x y h) =
      .some (ω ^ 2 * x) y
        (shortCurve_zero_left_nonsingular_mul B
          (by linear_combination (ω ^ 4 - ω ^ 3 + ω - 1) * hω) h) := by
  apply (shortCurveZeroLeftAut B hω).injective
  rw [AddEquiv.apply_symm_apply, shortCurveZeroLeftAut_some]
  simp only [Affine.Point.some.injEq, and_true]
  linear_combination -x * (ω - 1) * hω

/-- Applying `shortCurveZeroLeftAut` three times is the identity. -/
theorem shortCurveZeroLeftAut_iterate_three (B : K) {ω : K} (hω : ω ^ 2 + ω + 1 = 0)
    (P : (shortCurve 0 B).toAffine.Point) :
    (shortCurveZeroLeftAut B hω)^[3] P = P := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Affine.Point.zero_def]
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      shortCurveZeroLeftAut_some, Affine.Point.some.injEq, and_true]
    linear_combination x * (ω - 1) * hω

/-- In characteristic $\ne 3$, `shortCurveZeroLeftAut` satisfies the Eisenstein quadratic relation
$\varphi^2(P) + \varphi(P) + P = 0$. -/
theorem shortCurveZeroLeftAut_sq_add_self_add_id [NeZero (3 : K)] (B : K) {ω : K}
    (hω : ω ^ 2 + ω + 1 = 0) (P : (shortCurve 0 B).toAffine.Point) :
    shortCurveZeroLeftAut B hω (shortCurveZeroLeftAut B hω P) +
      shortCurveZeroLeftAut B hω P + P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Affine.Point.zero_def]
  · rw [shortCurveZeroLeftAut_some, shortCurveZeroLeftAut_some]
    rw [add_eq_zero_iff_eq_neg]
    by_cases hx : x = 0
    · subst hx
      have h2y : 2 * y ≠ 0 := by
        have hns := (Affine.nonsingular_iff' (W := (shortCurve 0 B).toAffine) 0 y).mp h
        rcases hns.2 with hx0 | hy0
        · simp [shortCurve_a₄] at hx0
        · simpa [shortCurve_a₁, shortCurve_a₃] using hy0
      have hyne : y ≠ (shortCurve 0 B).toAffine.negY 0 y := by
        simp only [Affine.negY, shortCurve_a₁, shortCurve_a₃, zero_mul, sub_zero]
        intro hy
        exact h2y (by linear_combination hy)
      have hzero : ω * 0 = 0 := mul_zero ω
      simp only [hzero]
      rw [Affine.Point.add_self_of_Y_ne hyne]
      change Affine.Point.some _ _ _ = Affine.Point.some 0 ((shortCurve 0 B).toAffine.negY 0 y) _
      simp only [Affine.Point.some.injEq, Affine.addX, Affine.addY, Affine.negAddY,
        Affine.slope_of_Y_ne rfl hyne, Affine.negY, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃,
        shortCurve_a₄]
      ring_nf
      exact ⟨trivial, trivial⟩
    · have hω1 : ω ≠ 1 := fun h1 ↦ NeZero.ne (3 : K) (by rw [h1] at hω; linear_combination hω)
      have hω0 : ω ≠ 0 := fun h0 ↦ one_ne_zero (α := K) (by rw [h0] at hω; linear_combination hω)
      have hne : ω * (ω * x) ≠ ω * x := fun heq ↦
        hω1 (mul_right_cancel₀ (mul_ne_zero hω0 hx) (by linear_combination heq))
      rw [Affine.Point.add_of_X_ne hne]
      change Affine.Point.some _ _ _ = Affine.Point.some x ((shortCurve 0 B).toAffine.negY x y) _
      simp only [Affine.Point.some.injEq, Affine.addX, Affine.addY, Affine.negAddY,
        Affine.slope_of_X_ne hne, Affine.negY, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃,
        sub_self, zero_div, sq, zero_mul, sub_zero]
      exact ⟨by linear_combination -x * hω, by ring⟩

/-- Explicit $\mathbb{Z}[\omega]$-module structure on the rational point group of $y^2 = x^3 + B$
in characteristic $\ne 3$ via $(a + b\omega) \cdot P = a P + b\,\varphi(P)$. -/
@[instance_reducible]
noncomputable def eisensteinIntModuleShortCurveZeroLeft [NeZero (3 : K)] (B : K) {ω : K}
    (hω : ω ^ 2 + ω + 1 = 0) :
    Module EisensteinInt (shortCurve 0 B).toAffine.Point where
  smul z P := z.re • P + z.im • shortCurveZeroLeftAut B hω P
  one_smul P := by
    change (1 : ℤ) • P + (0 : ℤ) • shortCurveZeroLeftAut B hω P = P
    simp
  mul_smul z w P := by
    set φ := shortCurveZeroLeftAut B hω
    have hφ2 : ∀ Q, φ (φ Q) = -Q - φ Q := fun Q ↦ by
      have h := shortCurveZeroLeftAut_sq_add_self_add_id B hω Q
      exact eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left h)
    change (z.re * w.re + (-1) * z.im * w.im) • P +
        (z.re * w.im + z.im * w.re + (-1) * z.im * w.im) • φ P =
      z.re • (w.re • P + w.im • φ P) + z.im • φ (w.re • P + w.im • φ P)
    rw [map_add, map_zsmul, map_zsmul, hφ2, smul_sub, smul_neg, smul_add, smul_add, smul_sub,
      smul_neg, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    simp only [add_zsmul, neg_mul, one_mul, neg_zsmul, sub_eq_add_neg]
    abel
  smul_zero z := by
    change z.re • (0 : (shortCurve 0 B).toAffine.Point) +
      z.im • shortCurveZeroLeftAut B hω 0 = 0
    simp
  smul_add z P Q := by
    change z.re • (P + Q) + z.im • shortCurveZeroLeftAut B hω (P + Q) =
      (z.re • P + z.im • shortCurveZeroLeftAut B hω P) +
        (z.re • Q + z.im • shortCurveZeroLeftAut B hω Q)
    rw [map_add, smul_add, smul_add]
    abel
  add_smul z w P := by
    change (z.re + w.re) • P + (z.im + w.im) • shortCurveZeroLeftAut B hω P =
      (z.re • P + z.im • shortCurveZeroLeftAut B hω P) +
        (w.re • P + w.im • shortCurveZeroLeftAut B hω P)
    rw [add_zsmul, add_zsmul]
    abel
  zero_smul P := by
    change (0 : ℤ) • P + (0 : ℤ) • shortCurveZeroLeftAut B hω P = 0
    simp

/-- Definitional scalar-action formula for `eisensteinIntModuleShortCurveZeroLeft`. -/
theorem eisensteinIntModuleShortCurveZeroLeft_smul_def [NeZero (3 : K)] (B : K) {ω : K}
    (hω : ω ^ 2 + ω + 1 = 0) (z : EisensteinInt) (P : (shortCurve 0 B).toAffine.Point) :
    let _ := eisensteinIntModuleShortCurveZeroLeft B hω
    z • P = z.re • P + z.im • shortCurveZeroLeftAut B hω P := (rfl)

/-- Over any field $K$ of characteristic $\ne 3$ containing a root $\omega$ of
$\omega^2 + \omega + 1 = 0$, the cardinal $\mathbb{Z}$-rank of $y^2 = x^3 + B$ equals twice its
$\mathbb{Z}[\omega]$-rank. -/
theorem rank_int_shortCurve_zero_left [NeZero (3 : K)] (B : K) {ω : K}
    (hω : ω ^ 2 + ω + 1 = 0) :
    let _ := eisensteinIntModuleShortCurveZeroLeft B hω
    Module.rank ℤ (shortCurve 0 B).toAffine.Point =
      2 * Module.rank EisensteinInt (shortCurve 0 B).toAffine.Point := by
  let _ : Module EisensteinInt (shortCurve 0 B).toAffine.Point :=
    eisensteinIntModuleShortCurveZeroLeft B hω
  simpa using Module.rank_int_eq_two_mul_of_finrank_eq_two EisensteinInt
    (QuadraticAlgebra.finrank_eq_two (-1) (-1)) (shortCurve 0 B).toAffine.Point

/-- Over any field $K$ of characteristic $\ne 3$ containing a root $\omega$ of
$\omega^2 + \omega + 1 = 0$, if the rational point group of $y^2 = x^3 + B$ is finitely generated as
a $\mathbb{Z}$-module, then its Mordell--Weil $\mathbb{Z}$-rank is even. -/
theorem even_finrank_int_shortCurve_zero_left [NeZero (3 : K)] (B : K) {ω : K}
    (hω : ω ^ 2 + ω + 1 = 0) [Module.Finite ℤ (shortCurve 0 B).toAffine.Point] :
    Even (Module.finrank ℤ (shortCurve 0 B).toAffine.Point) := by
  let _ : Module EisensteinInt (shortCurve 0 B).toAffine.Point :=
    eisensteinIntModuleShortCurveZeroLeft B hω
  exact Module.even_finrank_int_of_module_eisensteinInt _

end CMPointActions

/-! ### Exact algebraic torsion criteria for short Weierstrass curves -/

section ShortCurveTorsion

variable {K : Type*} [Field K]

/-- For $A \ne 0$, the origin $(0, 0)$ is a nonsingular point on $y^2 = x^3 + A x$. -/
theorem shortCurve_zero_right_nonsingular_zero_zero {A : K} (hA : A ≠ 0) :
    (shortCurve A 0).toAffine.Nonsingular 0 0 := by
  rw [Affine.nonsingular_zero, shortCurve_a₆, shortCurve_a₄]
  exact ⟨rfl, Or.inr hA⟩

/-- A root $\omega$ of $\omega^2 + \omega + 1 = 0$ yields a square root $2\omega + 1$ of $-3$. -/
theorem isSquare_neg_three_of_sq_add_self_add_one {ω : K} (hω : ω ^ 2 + ω + 1 = 0) :
    IsSquare (-3 : K) :=
  ⟨2 * ω + 1, by linear_combination -4 * hω⟩

variable [DecidableEq K]

private lemma addOrderOf_eq_two_iff_two_nsmul_eq_zero {G : Type*} [AddCommGroup G] (g : G) :
    addOrderOf g = 2 ↔ 2 • g = 0 ∧ g ≠ 0 := by
  constructor
  · intro h
    refine ⟨h ▸ addOrderOf_nsmul_eq_zero g, fun h0 ↦ ?_⟩
    rw [h0, addOrderOf_zero] at h
    omega
  · rintro ⟨h2, hg⟩
    exact addOrderOf_eq_prime h2 hg

private lemma addOrderOf_eq_three_iff_two_nsmul_eq_neg {G : Type*} [AddCommGroup G] (g : G) :
    addOrderOf g = 3 ↔ 2 • g = -g ∧ g ≠ 0 := by
  have h3 : 3 • g = 0 ↔ 2 • g = -g := by
    rw [show (3 : ℕ) • g = 2 • g + g by rw [succ_nsmul], add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    refine ⟨h3.mp (h ▸ addOrderOf_nsmul_eq_zero g), fun h0 ↦ ?_⟩
    rw [h0, addOrderOf_zero] at h
    omega
  · rintro ⟨h2, hg⟩
    exact addOrderOf_eq_prime (h3.mpr h2) hg

private lemma addOrderOf_eq_four_iff_addOrderOf_two_nsmul {G : Type*} [AddCommGroup G] (g : G) :
    addOrderOf g = 4 ↔ addOrderOf (2 • g) = 2 := by
  rw [addOrderOf_eq_two_iff_two_nsmul_eq_zero]
  constructor
  · intro h
    refine ⟨by rw [← mul_nsmul, show 2 * 2 = 4 by norm_num, ← h]; exact addOrderOf_nsmul_eq_zero g,
      fun h2 ↦ ?_⟩
    have hdvd : addOrderOf g ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2
    rw [h] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by decide)
  · rintro ⟨h4, h2⟩
    have h4' : 4 • g = 0 := by simpa [← mul_nsmul] using h4
    have hdvd : addOrderOf g ∣ 4 := addOrderOf_dvd_of_nsmul_eq_zero h4'
    have hpos : 0 < addOrderOf g := Nat.pos_of_ne_zero (fun h0 ↦ by
      rw [h0] at hdvd; exact absurd (zero_dvd_iff.mp hdvd) (by decide))
    have hle : addOrderOf g ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hndvd : ¬ addOrderOf g ∣ 2 := fun h ↦ h2 (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
    interval_cases n : addOrderOf g
    · exact absurd (by decide : 1 ∣ 2) hndvd
    · exact absurd dvd_rfl hndvd
    · exact absurd hdvd (by decide)
    · rfl

/-- Over a field of characteristic $\ne 2$, a point $P$ on $y^2 = x^3 + A x + B$ has exact order
$2$ if and only if $P = (x, 0)$ for some nonsingular affine point $(x, 0)$ on the curve. -/
theorem shortCurve_addOrderOf_eq_two_iff [NeZero (2 : K)] (A B : K)
    (P : (shortCurve A B).toAffine.Point) :
    addOrderOf P = 2 ↔
      ∃ x : K, ∃ h : (shortCurve A B).toAffine.Nonsingular x 0, P = .some x 0 h := by
  rw [addOrderOf_eq_two_iff_two_nsmul_eq_zero]
  constructor
  · rintro ⟨h2P, hP0⟩
    obtain ⟨x, y, h, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hP0
    have hy : y = 0 := (Affine.Point.two_nsmul_some_eq_zero_iff (NeZero.ne (2 : K)) h).mp h2P
    subst hy
    exact ⟨x, h, rfl⟩
  · rintro ⟨x, h, rfl⟩
    refine ⟨?_, Affine.Point.some_ne_zero h⟩
    rw [two_nsmul]
    exact Affine.Point.add_self_of_Y_eq (by simp [Affine.negY])

/-- Over a field of characteristic $\ne 2$, if $4 A^3 + 27 B^2 \ne 0$, then $y^2 = x^3 + A x + B$
has a point of order $2$ if and only if $x^3 + A x + B = 0$ has a root in $K$. -/
theorem shortCurve_exists_addOrderOf_eq_two_iff [NeZero (2 : K)] {A B : K}
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    (∃ P : (shortCurve A B).toAffine.Point, addOrderOf P = 2) ↔
      ∃ x : K, x ^ 3 + A * x + B = 0 := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨x, h, rfl⟩ := (shortCurve_addOrderOf_eq_two_iff A B P).mp hP
    have heq := (shortCurve_equation_iff A B x 0).mp h.1
    exact ⟨x, by linear_combination -heq⟩
  · rintro ⟨x, hx⟩
    have hns : (shortCurve A B).toAffine.Nonsingular x 0 := by
      rw [Affine.nonsingular_iff', shortCurve_equation_iff]
      refine ⟨by linear_combination -hx, Or.inl ?_⟩
      simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₄, zero_mul, zero_sub, neg_ne_zero]
      intro h3
      exact hΔ (by
        have hB : B = 2 * x ^ 3 := by linear_combination hx - x * h3
        have hA : A = -3 * x ^ 2 := by linear_combination h3
        rw [hA, hB]; ring)
    exact ⟨.some x 0 hns, (shortCurve_addOrderOf_eq_two_iff A B _).mpr ⟨x, hns, rfl⟩⟩

/-! #### Case $j = 1728$: $y^2 = x^3 + A x$ -/

/-- Over a field of characteristic $\ne 2$, $(0, 0)$ always has exact order $2$ on
$y^2 = x^3 + A x$ ($A \ne 0$). -/
theorem shortCurve_zero_right_addOrderOf_zero_zero [NeZero (2 : K)] {A : K} (hA : A ≠ 0) :
    addOrderOf (Affine.Point.some 0 0 (shortCurve_zero_right_nonsingular_zero_zero hA)) = 2 :=
  (shortCurve_addOrderOf_eq_two_iff A 0 _).mpr
    ⟨0, shortCurve_zero_right_nonsingular_zero_zero hA, rfl⟩

/-- Over a field of characteristic $\ne 2$, $y^2 = x^3 + A x$ ($A \ne 0$) has a $2$-torsion point
other than $(0, 0)$ if and only if $-A$ is a square in $K$. -/
theorem shortCurve_zero_right_exists_nonzero_x_addOrderOf_eq_two_iff [NeZero (2 : K)] {A : K}
    (hA : A ≠ 0) :
    (∃ x : K, x ≠ 0 ∧ ∃ h : (shortCurve A 0).toAffine.Nonsingular x 0,
        addOrderOf (Affine.Point.some x 0 h) = 2) ↔ IsSquare (-A) := by
  constructor
  · rintro ⟨x, hx0, h, -⟩
    have heq := (shortCurve_equation_iff A 0 x 0).mp h.1
    have hsq : x ^ 2 + A = 0 := mul_left_cancel₀ hx0 (by linear_combination -heq)
    exact ⟨x, by linear_combination -hsq⟩
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := fun h0 ↦ hA (by rw [h0, mul_zero] at hr; linear_combination -hr)
    have hns : (shortCurve A 0).toAffine.Nonsingular r 0 := by
      rw [Affine.nonsingular_iff', shortCurve_equation_iff]
      refine ⟨by linear_combination r * hr, Or.inl ?_⟩
      simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₄, zero_mul, zero_sub, neg_ne_zero]
      have h3r : 3 * r ^ 2 + 2 * 0 * r + A = 2 * r ^ 2 := by linear_combination -hr
      rw [h3r]
      exact mul_ne_zero (NeZero.ne (2 : K)) (pow_ne_zero 2 hr0)
    exact ⟨r, hr0, hns, (shortCurve_addOrderOf_eq_two_iff A 0 _).mpr ⟨r, hns, rfl⟩⟩

/-- When $-1$ is a square in $K$ ($\mathrm{char}(K) \ne 2$), $y^2 = x^3 + A x$ ($A \ne 0$) has full
$2$-torsion if and only if $A$ is a square in $K$. -/
theorem shortCurve_zero_right_exists_nonzero_x_addOrderOf_eq_two_iff_isSquare [NeZero (2 : K)]
    {A : K} (hA : A ≠ 0) (hneg1 : IsSquare (-1 : K)) :
    (∃ x : K, x ≠ 0 ∧ ∃ h : (shortCurve A 0).toAffine.Nonsingular x 0,
        addOrderOf (Affine.Point.some x 0 h) = 2) ↔ IsSquare A := by
  rw [shortCurve_zero_right_exists_nonzero_x_addOrderOf_eq_two_iff hA]
  obtain ⟨i, hi⟩ := hneg1
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨i * r, by linear_combination -hr + r ^ 2 * hi⟩
  · rintro ⟨r, hr⟩
    exact ⟨i * r, by linear_combination -hr + r ^ 2 * hi⟩

/-- Exact characterization of points $P$ on $y^2 = x^3 + A x$ ($A \ne 0$, $\mathrm{char}(K) \ne 2$)
satisfying $2 P = (0, 0)$: they are precisely the affine points $(x, y)$ with $x^2 = A$ and
$y^2 = 2 x^3$. -/
theorem shortCurve_zero_right_two_nsmul_eq_zero_zero_iff [NeZero (2 : K)] {A : K} (hA : A ≠ 0)
    (P : (shortCurve A 0).toAffine.Point) :
    2 • P = .some 0 0 (shortCurve_zero_right_nonsingular_zero_zero hA) ↔
      ∃ x y : K, ∃ h : (shortCurve A 0).toAffine.Nonsingular x y,
        P = .some x y h ∧ x ^ 2 = A ∧ y ^ 2 = 2 * x ^ 3 := by
  have hT := shortCurve_zero_right_nonsingular_zero_zero hA
  have hψ0 : (shortCurve A 0).toAffine.polynomialY.evalEval 0 0 = 0 := by
    simp [Affine.evalEval_polynomialY]
  constructor
  · intro h2P
    have hP0 : P ≠ 0 := fun h0 ↦ by
      rw [h0, smul_zero] at h2P
      exact Affine.Point.some_ne_zero hT h2P.symm
    obtain ⟨x, y, h, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hP0
    have hy : (shortCurve A 0).toAffine.polynomialY.evalEval x y ≠ 0 := by
      intro h0
      have hsum := (Affine.Point.some_add_self_eq_zero_iff h).mpr h0
      rw [← two_nsmul, h2P] at hsum
      exact Affine.Point.some_ne_zero hT hsum
    have hdbl := Affine.Point.xCoord_add_self_sub_mul_sq hT.1 hψ0 h hy
    rw [← two_nsmul, h2P, Affine.Point.xCoord_some, sub_self, zero_mul, sub_zero,
      Affine.evalEval_polynomialX_zero, shortCurve_a₄] at hdbl
    have hx2 : x ^ 2 = A := by
      have := sq_eq_zero_iff.mp hdbl.symm
      linear_combination this
    have heq := (shortCurve_equation_iff A 0 x y).mp h.1
    exact ⟨x, y, h, rfl, hx2, by linear_combination heq - x * hx2⟩
  · rintro ⟨x, y, h, rfl, hx2, hy2⟩
    have hx0 : x ≠ 0 := fun h0 ↦ hA (by rw [h0] at hx2; simpa using hx2.symm)
    have hy0 : y ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by decide)] at hy2
      exact mul_ne_zero (NeZero.ne (2 : K)) (pow_ne_zero 3 hx0) hy2.symm
    have hψ : (shortCurve A 0).toAffine.polynomialY.evalEval x y ≠ 0 := by
      rw [Affine.evalEval_polynomialY, shortCurve_a₁, shortCurve_a₃]
      simpa using mul_ne_zero (NeZero.ne (2 : K)) hy0
    have h2ne : 2 • (Affine.Point.some x y h : (shortCurve A 0).toAffine.Point) ≠ 0 := by
      rw [two_nsmul]
      exact fun h0 ↦ hψ ((Affine.Point.some_add_self_eq_zero_iff h).mp h0)
    have hdbl := Affine.Point.xCoord_add_self_sub_mul_sq hT.1 hψ0 h hψ
    rw [← two_nsmul, sub_zero, Affine.evalEval_polynomialX_zero, shortCurve_a₄] at hdbl
    have hx2P : (2 • (Affine.Point.some x y h : (shortCurve A 0).toAffine.Point)).xCoord = 0 := by
      have h0 : (2 • (Affine.Point.some x y h : (shortCurve A 0).toAffine.Point)).xCoord *
          (shortCurve A 0).toAffine.polynomialY.evalEval x y ^ 2 = 0 := by
        rw [hdbl, sub_zero, show x ^ 2 + -A = 0 by linear_combination hx2, zero_pow (by decide)]
      exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 hψ)
    have hy2P : (2 • (Affine.Point.some x y h : (shortCurve A 0).toAffine.Point)).yCoord = 0 := by
      have heq := (shortCurve_equation_iff A 0 _ _).mp (Affine.Point.nonsingular_coords h2ne).1
      rw [hx2P] at heq
      exact sq_eq_zero_iff.mp (by linear_combination heq)
    exact Affine.Point.eq_of_coords h2ne (Affine.Point.some_ne_zero hT)
      (by simpa using hx2P) (by simpa using hy2P)

/-- If $A = g^4$ ($g \ne 0$) and $s^2 = 2$ in a field $K$ of characteristic $\ne 2$, then
$(g^2, s g^3)$ is a nonsingular point of exact order $4$ on $y^2 = x^3 + A x$. -/
theorem shortCurve_zero_right_exists_addOrderOf_eq_four_of_eq_pow_four [NeZero (2 : K)]
    {A g s : K} (hg : g ≠ 0) (hA : A = g ^ 4) (hs : s ^ 2 = 2) :
    ∃ h : (shortCurve A 0).toAffine.Nonsingular (g ^ 2) (s * g ^ 3),
      addOrderOf (Affine.Point.some (g ^ 2) (s * g ^ 3) h) = 4 := by
  have hA0 : A ≠ 0 := hA ▸ pow_ne_zero 4 hg
  have hs0 : s ≠ 0 := fun h0 ↦ NeZero.ne (2 : K) (by rw [h0] at hs; simpa using hs.symm)
  have hns : (shortCurve A 0).toAffine.Nonsingular (g ^ 2) (s * g ^ 3) := by
    rw [Affine.nonsingular_iff', shortCurve_equation_iff]
    refine ⟨by linear_combination g ^ 6 * hs - g ^ 2 * hA, Or.inr ?_⟩
    simp only [shortCurve_a₁, shortCurve_a₃, zero_mul, add_zero]
    exact mul_ne_zero (NeZero.ne (2 : K)) (mul_ne_zero hs0 (pow_ne_zero 3 hg))
  refine ⟨hns, (addOrderOf_eq_four_iff_addOrderOf_two_nsmul _).mpr ?_⟩
  have h2P : 2 • (Affine.Point.some (g ^ 2) (s * g ^ 3) hns : (shortCurve A 0).toAffine.Point) =
      .some 0 0 (shortCurve_zero_right_nonsingular_zero_zero hA0) :=
    (shortCurve_zero_right_two_nsmul_eq_zero_zero_iff hA0 _).mpr
      ⟨g ^ 2, s * g ^ 3, hns, rfl, by linear_combination -hA, by linear_combination g ^ 6 * hs⟩
  rw [h2P]
  exact shortCurve_zero_right_addOrderOf_zero_zero hA0

/-- Exact fourth-power criterion for $4$-torsion at $j = 1728$: if $\mathrm{char}(K) \ne 2$,
$2$ and $-1$ are squares in $K$, and $y^2 = x^3 + A x$ ($A \ne 0$) admits a point of order $4$,
then $A = g^4$ for some $g \in K$. -/
theorem shortCurve_zero_right_exists_eq_pow_four_of_addOrderOf_eq_four [NeZero (2 : K)] {A : K}
    (hA : A ≠ 0) (h2sq : IsSquare (2 : K)) (hneg1 : IsSquare (-1 : K))
    (h4 : ∃ P : (shortCurve A 0).toAffine.Point, addOrderOf P = 4) :
    ∃ g : K, A = g ^ 4 := by
  obtain ⟨s, hs⟩ := h2sq
  have hs2 : s ^ 2 = 2 := by rw [sq]; exact hs.symm
  have hs0 : s ≠ 0 := fun h0 ↦ NeZero.ne (2 : K) (by rw [h0] at hs2; simpa using hs2.symm)
  obtain ⟨i, hi⟩ := hneg1
  have hi2 : i ^ 2 = -1 := by rw [sq]; exact hi.symm
  obtain ⟨P, hP4⟩ := h4
  have h2ord : addOrderOf (2 • P) = 2 := (addOrderOf_eq_four_iff_addOrderOf_two_nsmul P).mp hP4
  obtain ⟨r, hr, h2P⟩ := (shortCurve_addOrderOf_eq_two_iff A 0 (2 • P)).mp h2ord
  have hP0 : P ≠ 0 := fun h0 ↦ by rw [h0, addOrderOf_zero] at hP4; omega
  obtain ⟨x, y, h, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hP0
  by_cases hr0 : r = 0
  · subst hr0
    obtain ⟨x', y', h', -, hx2, hy2⟩ :=
      (shortCurve_zero_right_two_nsmul_eq_zero_zero_iff hA _).mp h2P
    have hx'0 : x' ≠ 0 := fun h0 ↦ hA (by rw [h0] at hx2; simpa using hx2.symm)
    refine ⟨y' / (s * x'), ?_⟩
    rw [div_pow, mul_pow, show s ^ 4 = 4 by linear_combination (s ^ 2 + 2) * hs2,
      show y' ^ 4 = (y' ^ 2) ^ 2 by ring, hy2]
    have hden : (4 : K) * x' ^ 4 ≠ 0 :=
      mul_ne_zero (by
        have : (4 : K) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero (NeZero.ne (2 : K)) (NeZero.ne (2 : K)))
        (pow_ne_zero 4 hx'0)
    rw [eq_div_iff hden]
    linear_combination -4 * x' ^ 4 * hx2
  · have hreq := (shortCurve_equation_iff A 0 r 0).mp hr.1
    have hr2 : r ^ 2 = -A := mul_left_cancel₀ hr0 (by linear_combination -hreq)
    have hψr : (shortCurve A 0).toAffine.polynomialY.evalEval r 0 = 0 := by
      simp [Affine.evalEval_polynomialY]
    have hψ : (shortCurve A 0).toAffine.polynomialY.evalEval x y ≠ 0 := by
      intro h0
      have hsum := (Affine.Point.some_add_self_eq_zero_iff h).mpr h0
      rw [← two_nsmul, h2P] at hsum
      exact Affine.Point.some_ne_zero hr hsum
    have hdbl := Affine.Point.xCoord_add_self_sub_mul_sq hr.1 hψr h hψ
    rw [← two_nsmul, h2P, Affine.Point.xCoord_some, sub_self, zero_mul,
      Affine.evalEval_polynomialX, shortCurve_a₁, shortCurve_a₂, shortCurve_a₄] at hdbl
    have hfac : (x - r) ^ 2 = (s * r) ^ 2 := by
      have hsq0 := sq_eq_zero_iff.mp hdbl.symm
      linear_combination hsq0 - r ^ 2 * hs2 + hr2
    have hxr : ∃ s' : K, s' ^ 2 = 2 ∧ x = r * (1 + s') := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hfac with hpos | hneg
      · exact ⟨s, hs2, by linear_combination hpos⟩
      · exact ⟨-s, by linear_combination hs2, by linear_combination hneg⟩
    obtain ⟨s', hs'2, hx⟩ := hxr
    have h1s' : 1 + s' ≠ 0 := fun h0 ↦ by
      have hs'm1 : s' = -1 := by linear_combination h0
      rw [hs'm1] at hs'2
      exact one_ne_zero (α := K) (by linear_combination -hs'2)
    have heq := (shortCurve_equation_iff A 0 x y).mp h.1
    have hy2 : y ^ 2 = 2 * r ^ 3 * (1 + s') ^ 2 := by
      linear_combination heq + x * hr2 +
        (x ^ 2 + r * (1 + s') * x + r ^ 2 * (1 + s') ^ 2 - r ^ 2) * hx +
        r ^ 3 * (1 + s') * hs'2
    set t : K := y / (s * r * (1 + s'))
    have ht2 : t ^ 2 = r := by
      have hden : s * r * (1 + s') ≠ 0 := mul_ne_zero (mul_ne_zero hs0 hr0) h1s'
      rw [show t ^ 2 = y ^ 2 / (s * r * (1 + s')) ^ 2 from div_pow _ _ 2,
        div_eq_iff (pow_ne_zero 2 hden)]
      linear_combination hy2 - r ^ 3 * (1 + s') ^ 2 * hs2
    refine ⟨((1 + i) / s) * t, ?_⟩
    have hζ8 : ((1 + i) / s) ^ 4 = -1 := by
      rw [div_pow, show s ^ 4 = 4 by linear_combination (s ^ 2 + 2) * hs2]
      have h4ne : (4 : K) ≠ 0 := by
        have : (4 : K) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero (NeZero.ne (2 : K)) (NeZero.ne (2 : K))
      rw [div_eq_iff h4ne]
      linear_combination (i ^ 2 + 4 * i + 5) * hi2
    rw [mul_pow, hζ8, show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2]
    linear_combination hr2

/-- If $\mathrm{char}(K) \ne 2$, $2$ and $-1$ are squares in $K$, and neither $f$ nor $-f$ is a
square in $K$, then $y^2 = x^3 + f^2 x$ has no $K$-rational point of order $4$. -/
theorem shortCurve_zero_right_not_exists_addOrderOf_eq_four_of_sq [NeZero (2 : K)] {f : K}
    (hf : ¬ IsSquare f) (hnf : ¬ IsSquare (-f))
    (h2sq : IsSquare (2 : K)) (hneg1 : IsSquare (-1 : K)) :
    ¬ ∃ P : (shortCurve (f ^ 2) 0).toAffine.Point, addOrderOf P = 4 := by
  intro h4
  have hf0 : f ≠ 0 := fun h0 ↦ hf ⟨0, by simp [h0]⟩
  obtain ⟨g, hg⟩ := shortCurve_zero_right_exists_eq_pow_four_of_addOrderOf_eq_four
    (pow_ne_zero 2 hf0) h2sq hneg1 h4
  have hsq : f ^ 2 = (g ^ 2) ^ 2 := by linear_combination hg
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact hf ⟨g, by rw [← sq]; exact hpos⟩
  · exact hnf ⟨g, by rw [← sq]; linear_combination -hneg⟩

/-! #### Case $j = 0$: $y^2 = x^3 + B$ -/

/-- Over a field of characteristic $\ne 2, 3$, the curve $y^2 = x^3 + B$ ($B \ne 0$) has a
$2$-torsion point if and only if $-B$ is a cube in $K$. -/
theorem shortCurve_zero_left_exists_addOrderOf_eq_two_iff [NeZero (2 : K)] [NeZero (3 : K)]
    {B : K} (hB : B ≠ 0) :
    (∃ P : (shortCurve 0 B).toAffine.Point, addOrderOf P = 2) ↔ ∃ t : K, t ^ 3 = -B := by
  have hΔ : 4 * (0 : K) ^ 3 + 27 * B ^ 2 ≠ 0 := by
    have h27 : (27 : K) = 3 ^ 3 := by norm_num
    rw [zero_pow (by decide), mul_zero, zero_add, h27]
    exact mul_ne_zero (pow_ne_zero 3 (NeZero.ne (3 : K))) (pow_ne_zero 2 hB)
  rw [shortCurve_exists_addOrderOf_eq_two_iff hΔ]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by linear_combination ht⟩, fun ⟨t, ht⟩ ↦ ⟨t, by linear_combination ht⟩⟩

/-- When $\omega^2 + \omega + 1 = 0$ and $t^3 = -B$ ($B \ne 0$, $\mathrm{char}(K) \ne 2, 3$),
the three points $(t, 0)$, $(\omega t, 0)$, and $(\omega^2 t, 0)$ are pairwise distinct points of
exact order $2$ on $y^2 = x^3 + B$. -/
theorem shortCurve_zero_left_three_points_of_order_two [NeZero (2 : K)] [NeZero (3 : K)]
    {B t ω : K} (hB : B ≠ 0) (ht : t ^ 3 = -B) (hω : ω ^ 2 + ω + 1 = 0) :
    ∃ (h₁ : (shortCurve 0 B).toAffine.Nonsingular t 0)
      (h₂ : (shortCurve 0 B).toAffine.Nonsingular (ω * t) 0)
      (h₃ : (shortCurve 0 B).toAffine.Nonsingular (ω ^ 2 * t) 0),
      addOrderOf (Affine.Point.some t 0 h₁) = 2 ∧
      addOrderOf (Affine.Point.some (ω * t) 0 h₂) = 2 ∧
      addOrderOf (Affine.Point.some (ω ^ 2 * t) 0 h₃) = 2 ∧
      Affine.Point.some t 0 h₁ ≠ Affine.Point.some (ω * t) 0 h₂ ∧
      Affine.Point.some t 0 h₁ ≠ Affine.Point.some (ω ^ 2 * t) 0 h₃ ∧
      Affine.Point.some (ω * t) 0 h₂ ≠ Affine.Point.some (ω ^ 2 * t) 0 h₃ := by
  have ht0 : t ≠ 0 := fun h0 ↦ hB (by rw [h0, zero_pow (by decide)] at ht; linear_combination ht)
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hω0 : ω ≠ 0 := fun h0 ↦ one_ne_zero (α := K) (by rw [h0] at hω; linear_combination hω)
  have hω1 : ω ≠ 1 := fun h1 ↦ NeZero.ne (3 : K) (by rw [h1] at hω; linear_combination hω)
  have hω21 : ω ^ 2 ≠ 1 := fun h21 ↦ hω1 (by linear_combination hω3 - ω * h21)
  have mkNs : ∀ u : K, u ≠ 0 → u ^ 3 = -B → (shortCurve 0 B).toAffine.Nonsingular u 0 :=
    fun u hu0 hu3 ↦ by
      rw [Affine.nonsingular_iff', shortCurve_equation_iff]
      refine ⟨by linear_combination -hu3, Or.inl ?_⟩
      simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₄, zero_mul, zero_sub, add_zero,
        neg_ne_zero]
      simpa using mul_ne_zero (NeZero.ne (3 : K)) (pow_ne_zero 2 hu0)
  have h₁ := mkNs t ht0 ht
  have h₂ := mkNs (ω * t) (mul_ne_zero hω0 ht0) (by rw [mul_pow, hω3, one_mul, ht])
  have h₃ := mkNs (ω ^ 2 * t) (mul_ne_zero (pow_ne_zero 2 hω0) ht0) (by
    rw [mul_pow, show (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 by ring, hω3, one_pow, one_mul, ht])
  refine ⟨h₁, h₂, h₃,
    (shortCurve_addOrderOf_eq_two_iff 0 B _).mpr ⟨t, h₁, rfl⟩,
    (shortCurve_addOrderOf_eq_two_iff 0 B _).mpr ⟨ω * t, h₂, rfl⟩,
    (shortCurve_addOrderOf_eq_two_iff 0 B _).mpr ⟨ω ^ 2 * t, h₃, rfl⟩,
    fun h ↦ hω1 (mul_right_cancel₀ ht0 (by
      have hx := ((Affine.Point.some.injEq ..).mp h).1; linear_combination -hx)),
    fun h ↦ hω21 (mul_right_cancel₀ ht0 (by
      have hx := ((Affine.Point.some.injEq ..).mp h).1; linear_combination -hx)),
    fun h ↦ hω1 (mul_right_cancel₀ (mul_ne_zero hω0 ht0) (by
      have hx := ((Affine.Point.some.injEq ..).mp h).1; linear_combination -hx))⟩

/-- Exact characterization of order-$3$ points on $y^2 = x^3 + B$ ($B \ne 0$,
$\mathrm{char}(K) \ne 2, 3$): $P$ has order $3$ if and only if $P = (x, y)$ with either
$(x = 0 \wedge y^2 = B)$ or $(x^3 = -4 B \wedge y^2 = -3 B)$. -/
theorem shortCurve_zero_left_addOrderOf_eq_three_iff [NeZero (2 : K)] [NeZero (3 : K)]
    {B : K} (hB : B ≠ 0) (P : (shortCurve 0 B).toAffine.Point) :
    addOrderOf P = 3 ↔
      ∃ x y : K, ∃ h : (shortCurve 0 B).toAffine.Nonsingular x y,
        P = .some x y h ∧ ((x = 0 ∧ y ^ 2 = B) ∨ (x ^ 3 = -4 * B ∧ y ^ 2 = -3 * B)) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h3 : (3 : K) ≠ 0 := NeZero.ne (3 : K)
  rw [addOrderOf_eq_three_iff_two_nsmul_eq_neg]
  constructor
  · rintro ⟨h2P, hP0⟩
    obtain ⟨x, y, h, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hP0
    have hy0 : y ≠ 0 := by
      intro hy
      subst hy
      have h0 : 2 • (Affine.Point.some x 0 h : (shortCurve 0 B).toAffine.Point) = 0 := by
        rw [two_nsmul]
        exact Affine.Point.add_self_of_Y_eq (by simp [Affine.negY])
      rw [h0] at h2P
      exact Affine.Point.some_ne_zero h (neg_eq_zero.mp h2P.symm)
    have hyne : y ≠ (shortCurve 0 B).toAffine.negY x y := by
      simp only [Affine.negY, shortCurve_a₁, shortCurve_a₃, zero_mul, sub_zero]
      exact fun hneg ↦ mul_ne_zero h2 hy0 (by linear_combination hneg)
    have hxEq : (2 • (Affine.Point.some x y h : (shortCurve 0 B).toAffine.Point)).xCoord = x := by
      rw [h2P, Affine.Point.xCoord_neg, Affine.Point.xCoord_some]
    rw [two_nsmul, Affine.Point.add_self_of_Y_ne hyne, Affine.Point.xCoord_some, Affine.addX,
      Affine.slope_of_Y_ne rfl hyne, Affine.sub_negY, Affine.evalEval_polynomialY,
      shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄] at hxEq
    simp only [zero_mul, add_zero, sub_zero] at hxEq
    have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy0
    have hpoly : 3 * x * (x ^ 3 + 4 * B) = 0 := by
      have heq := (shortCurve_equation_iff 0 B x y).mp h.1
      have hmul := congrArg (fun z : K ↦ z * (2 * y) ^ 2) hxEq
      simp only [sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h2y)] at hmul
      linear_combination -hmul - 12 * x * heq
    have heq := (shortCurve_equation_iff 0 B x y).mp h.1
    rcases mul_eq_zero.mp hpoly with h3x | hx3
    · have hx0 : x = 0 := (mul_eq_zero.mp h3x).resolve_left h3
      exact ⟨x, y, h, rfl, Or.inl ⟨hx0, by rw [hx0] at heq; linear_combination heq⟩⟩
    · have hx3' : x ^ 3 = -4 * B := by linear_combination hx3
      exact ⟨x, y, h, rfl, Or.inr ⟨hx3', by linear_combination heq + hx3'⟩⟩
  · rintro ⟨x, y, h, rfl, (⟨hx0, hy2⟩ | ⟨hx3, hy2⟩)⟩
    · have hy0 : y ≠ 0 := fun h0 ↦ hB (by rw [h0, zero_pow (by decide)] at hy2; exact hy2.symm)
      have hyne : y ≠ (shortCurve 0 B).toAffine.negY x y := by
        simp only [Affine.negY, shortCurve_a₁, shortCurve_a₃, zero_mul, sub_zero]
        exact fun hneg ↦ mul_ne_zero h2 hy0 (by linear_combination hneg)
      have h2ne : 2 • (Affine.Point.some x y h : (shortCurve 0 B).toAffine.Point) ≠ 0 := by
        rw [two_nsmul, Affine.Point.add_self_of_Y_ne hyne]
        exact Affine.Point.some_ne_zero _
      have hx2P : (2 • (Affine.Point.some x y h : (shortCurve 0 B).toAffine.Point)).xCoord =
          (Affine.Point.some x y h : (shortCurve 0 B).toAffine.Point).xCoord := by
        rw [two_nsmul, Affine.Point.add_self_of_Y_ne hyne, Affine.Point.xCoord_some,
          Affine.Point.xCoord_some, Affine.addX, Affine.slope_of_Y_ne rfl hyne, Affine.sub_negY,
          Affine.evalEval_polynomialY, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄,
          hx0]
        simp
      rcases (Affine.Point.xCoord_eq_xCoord_iff h2ne (Affine.Point.some_ne_zero h)).mp hx2P with
        heq | hneg
      · exfalso
        have h0 : (Affine.Point.some x y h : (shortCurve 0 B).toAffine.Point) = 0 := by
          rw [two_nsmul] at heq
          exact add_left_cancel (heq.trans (add_zero _).symm)
        exact Affine.Point.some_ne_zero h h0
      · exact ⟨hneg, Affine.Point.some_ne_zero h⟩
    · have hy0 : y ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow (by decide)] at hy2
        exact mul_ne_zero (neg_ne_zero.mpr h3) hB hy2.symm
      have hyne : y ≠ (shortCurve 0 B).toAffine.negY x y := by
        simp only [Affine.negY, shortCurve_a₁, shortCurve_a₃, zero_mul, sub_zero]
        exact fun hneg ↦ mul_ne_zero h2 hy0 (by linear_combination hneg)
      have h2ne : 2 • (Affine.Point.some x y h : (shortCurve 0 B).toAffine.Point) ≠ 0 := by
        rw [two_nsmul, Affine.Point.add_self_of_Y_ne hyne]
        exact Affine.Point.some_ne_zero _
      have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy0
      have hx2P : (2 • (Affine.Point.some x y h : (shortCurve 0 B).toAffine.Point)).xCoord =
          (Affine.Point.some x y h : (shortCurve 0 B).toAffine.Point).xCoord := by
        rw [two_nsmul, Affine.Point.add_self_of_Y_ne hyne, Affine.Point.xCoord_some,
          Affine.Point.xCoord_some, Affine.addX, Affine.slope_of_Y_ne rfl hyne, Affine.sub_negY,
          Affine.evalEval_polynomialY, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄]
        simp only [zero_mul, add_zero, sub_zero, div_pow]
        rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, div_eq_iff (pow_ne_zero 2 h2y)]
        linear_combination 9 * x * hx3 - 12 * x * hy2
      rcases (Affine.Point.xCoord_eq_xCoord_iff h2ne (Affine.Point.some_ne_zero h)).mp hx2P with
        heq | hneg
      · exfalso
        have h0 : (Affine.Point.some x y h : (shortCurve 0 B).toAffine.Point) = 0 := by
          rw [two_nsmul] at heq
          exact add_left_cancel (heq.trans (add_zero _).symm)
        exact Affine.Point.some_ne_zero h h0
      · exact ⟨hneg, Affine.Point.some_ne_zero h⟩

/-- If $f \ne 0$ in a field $K$ of characteristic $\ne 2, 3$, then $(0, f)$ is a nonsingular point
of exact order $3$ on $y^2 = x^3 + f^2$. -/
theorem shortCurve_zero_left_addOrderOf_zero_of_sq [NeZero (2 : K)] [NeZero (3 : K)] {f : K}
    (hf : f ≠ 0) :
    ∃ h : (shortCurve 0 (f ^ 2)).toAffine.Nonsingular 0 f,
      addOrderOf (Affine.Point.some 0 f h) = 3 := by
  have hns : (shortCurve 0 (f ^ 2)).toAffine.Nonsingular 0 f := by
    rw [Affine.nonsingular_iff', shortCurve_equation_iff]
    refine ⟨by ring, Or.inr ?_⟩
    simp only [shortCurve_a₁, shortCurve_a₃, zero_mul, add_zero]
    exact mul_ne_zero (NeZero.ne (2 : K)) hf
  exact ⟨hns, (shortCurve_zero_left_addOrderOf_eq_three_iff (pow_ne_zero 2 hf) _).mpr
    ⟨0, f, hns, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩

/-- When $-3$ is a square in $K$ ($\mathrm{char}(K) \ne 2, 3$), the curve $y^2 = x^3 + B$
($B \ne 0$) has a $K$-rational point of order $3$ if and only if $B$ is a square in $K$. -/
theorem shortCurve_zero_left_exists_addOrderOf_eq_three_iff_isSquare [NeZero (2 : K)]
    [NeZero (3 : K)] {B : K} (hB : B ≠ 0) (h3sq : IsSquare (-3 : K)) :
    (∃ P : (shortCurve 0 B).toAffine.Point, addOrderOf P = 3) ↔ IsSquare B := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨x, y, h, rfl, ⟨-, hy2⟩ | ⟨-, hy2⟩⟩ :=
      (shortCurve_zero_left_addOrderOf_eq_three_iff hB P).mp hP
    · exact ⟨y, by rw [← sq]; exact hy2.symm⟩
    · obtain ⟨r, hr⟩ := h3sq
      have hr2 : r ^ 2 = -3 := by rw [sq]; exact hr.symm
      have hr0 : r ≠ 0 := fun h0 ↦ NeZero.ne (3 : K) (by rw [h0] at hr2; linear_combination hr2)
      refine ⟨y / r, ?_⟩
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hr0)]
      linear_combination B * hr2 - hy2
  · rintro ⟨f, hf⟩
    have hf0 : f ≠ 0 := fun h0 ↦ hB (by rw [h0, mul_zero] at hf; exact hf)
    have hBsq : B = f ^ 2 := by rw [sq]; exact hf
    subst hBsq
    obtain ⟨hns, hord⟩ := shortCurve_zero_left_addOrderOf_zero_of_sq hf0
    exact ⟨.some 0 f hns, hord⟩

/-- Full $3$-torsion criterion on $y^2 = x^3 + f^2$ ($f \ne 0$, $\mathrm{char}(K) \ne 2, 3$):
there exists a $K$-rational point of order $3$ with $x \ne 0$ if and only if $-3$ is a square and
$2 f$ is a cube in $K$. -/
theorem shortCurve_zero_left_exists_nonzero_x_addOrderOf_eq_three_iff [NeZero (2 : K)]
    [NeZero (3 : K)] {f : K} (hf : f ≠ 0) :
    (∃ x y : K, ∃ h : (shortCurve 0 (f ^ 2)).toAffine.Nonsingular x y,
        x ≠ 0 ∧ addOrderOf (Affine.Point.some x y h) = 3) ↔
      IsSquare (-3 : K) ∧ ∃ v : K, v ^ 3 = 2 * f := by
  have hf2 : f ^ 2 ≠ 0 := pow_ne_zero 2 hf
  constructor
  · rintro ⟨x, y, h, hx0, hord⟩
    obtain ⟨x', y', h', hEq, hcase⟩ :=
      (shortCurve_zero_left_addOrderOf_eq_three_iff hf2 _).mp hord
    obtain ⟨rfl, rfl⟩ := (Affine.Point.some.injEq ..).mp hEq
    rcases hcase with ⟨hx0', -⟩ | ⟨hx3, hy2⟩
    · exact absurd hx0' hx0
    · refine ⟨⟨y / f, ?_⟩, -2 * f / x, ?_⟩
      · rw [← sq, div_pow, eq_div_iff hf2]
        linear_combination -hy2
      · rw [div_pow, div_eq_iff (pow_ne_zero 3 hx0)]
        linear_combination -2 * f * hx3
  · rintro ⟨⟨r, hr⟩, v, hv⟩
    have hr2 : r ^ 2 = -3 := by rw [sq]; exact hr.symm
    have hr0 : r ≠ 0 := fun h0 ↦ NeZero.ne (3 : K) (by rw [h0] at hr2; linear_combination hr2)
    have hv0 : v ≠ 0 := fun h0 ↦
      mul_ne_zero (NeZero.ne (2 : K)) hf (by rw [h0, zero_pow (by decide)] at hv; exact hv.symm)
    have hx3 : (-v ^ 2) ^ 3 = -4 * f ^ 2 := by
      calc (-v ^ 2) ^ 3 = -(v ^ 3) ^ 2 := by ring
        _ = -(2 * f) ^ 2 := by rw [hv]
        _ = -4 * f ^ 2 := by ring
    have hy2 : (r * f) ^ 2 = -3 * f ^ 2 := by linear_combination f ^ 2 * hr2
    have hns : (shortCurve 0 (f ^ 2)).toAffine.Nonsingular (-v ^ 2) (r * f) := by
      rw [Affine.nonsingular_iff', shortCurve_equation_iff]
      refine ⟨by linear_combination hy2 - hx3, Or.inr ?_⟩
      simp only [shortCurve_a₁, shortCurve_a₃, zero_mul, add_zero]
      exact mul_ne_zero (NeZero.ne (2 : K)) (mul_ne_zero hr0 hf)
    exact ⟨-v ^ 2, r * f, hns, neg_ne_zero.mpr (pow_ne_zero 2 hv0),
      (shortCurve_zero_left_addOrderOf_eq_three_iff hf2 _).mpr
        ⟨-v ^ 2, r * f, hns, rfl, Or.inr ⟨hx3, hy2⟩⟩⟩

end ShortCurveTorsion

/-! ### Equicharacteristic-zero Nagell--Lutz integrality over `RatFunc F` -/

section RatFuncLutz

variable {F : Type*} [Field F] [CharZero F] [DecidableEq (RatFunc F)]

/-- **Equicharacteristic-zero Nagell--Lutz integrality**: for a field $F$ of characteristic zero
and $A, B \in F[X]$, every nonzero torsion point $(x, y)$ on
$(y^2 = x^3 + A x + B)_{F(X)}$ has polynomial coordinates $x, y \in F[X]$. -/
theorem shortCurve_ratFunc_isInteger_of_isOfFinAddOrder (A B : F[X]) {x y : RatFunc F}
    (hns : ((shortCurve A B).baseChange (RatFunc F)).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some x y hns)) :
    IsLocalization.IsInteger F[X] x ∧ IsLocalization.IsInteger F[X] y := by
  have hsf : addOrderOf (Affine.Point.some x y hns) ≠ 2 →
      ∀ p : ℕ, p.Prime → p ∣ addOrderOf (Affine.Point.some x y hns) →
        Squarefree ((p : ℤ) : F[X]) := fun _ p hp _ ↦ by
    have hpF : ((p : ℤ) : F) ≠ 0 := Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr hp.ne_zero)
    have hunit : IsUnit ((p : ℤ) : F[X]) := by
      rw [show ((p : ℤ) : F[X]) = Polynomial.C ((p : ℤ) : F) by simp]
      exact Polynomial.isUnit_C.mpr hpF.isUnit
    exact hunit.squarefree
  rcases isInteger_or_order_two_of_torsion_of_squarefree (shortCurve A B) hns htor hsf with
    h | ⟨h2, -, -⟩
  · exact h
  · have h2R : (2 : RatFunc F) ≠ 0 := by norm_num
    have hns' : (shortCurve (algebraMap F[X] (RatFunc F) A)
        (algebraMap F[X] (RatFunc F) B)).toAffine.Nonsingular x y := by
      simpa using hns
    have h2P : 2 • (Affine.Point.some x y hns :
        ((shortCurve A B).baseChange (RatFunc F)).toAffine.Point) = 0 :=
      h2 ▸ addOrderOf_nsmul_eq_zero _
    have hy : y = 0 := by
      have : ((shortCurve A B).baseChange (RatFunc F)).IsCharNeTwoNF := by
        rw [baseChange_shortCurve]; infer_instance
      exact (Affine.Point.two_nsmul_some_eq_zero_iff h2R hns).mp h2P
    refine ⟨?_, hy ▸ ⟨0, map_zero _⟩⟩
    have hmonic : (X ^ 3 + C A * X + C B : (F[X])[X]).Monic := by
      have hdeg : (C A * X + C B : (F[X])[X]).degree < (3 : ℕ) := by
        calc (C A * X + C B : (F[X])[X]).degree
            ≤ max (C A * X).degree (C B).degree := degree_add_le _ _
          _ < (3 : ℕ) := max_lt
              ((degree_mul_le _ _).trans_lt (by
                calc (C A).degree + X.degree ≤ 0 + 1 := add_le_add degree_C_le degree_X_le
                  _ < (3 : ℕ) := by decide))
              (degree_C_le.trans_lt (by decide))
      simpa [add_assoc] using monic_X_pow_add hdeg
    have heq := (shortCurve_equation_iff _ _ x y).mp hns'.1
    rw [hy] at heq
    refine isInteger_of_is_root_of_monic hmonic ?_
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
    linear_combination -heq

/-- Under the hypotheses of `shortCurve_ratFunc_isInteger_of_isOfFinAddOrder`, every nonzero
torsion point has trivial denominators `x.denom = 1` and `y.denom = 1`. -/
theorem shortCurve_ratFunc_denom_eq_one_of_isOfFinAddOrder (A B : F[X]) {x y : RatFunc F}
    (hns : ((shortCurve A B).baseChange (RatFunc F)).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some x y hns)) :
    x.denom = 1 ∧ y.denom = 1 := by
  obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := shortCurve_ratFunc_isInteger_of_isOfFinAddOrder A B hns htor
  rw [← hx₀, ← hy₀, RatFunc.denom_algebraMap, RatFunc.denom_algebraMap]
  exact ⟨rfl, rfl⟩

/-- **Equicharacteristic-zero Lutz non-torsion criterion (irreducible-divisor form)**: if some
irreducible polynomial $p \in F[X]$ divides `x.denom`, then $(x, y)$ has infinite order on
$(y^2 = x^3 + A x + B)_{F(X)}$. -/
theorem shortCurve_ratFunc_not_isOfFinAddOrder_of_irreducible_dvd_denom (A B : F[X])
    {x y : RatFunc F}
    (hns : ((shortCurve A B).baseChange (RatFunc F)).toAffine.Nonsingular x y)
    {p : F[X]} (hp : Irreducible p) (hdvd : p ∣ x.denom) :
    ¬ IsOfFinAddOrder (Affine.Point.some x y hns) := by
  intro htor
  have hx1 := (shortCurve_ratFunc_denom_eq_one_of_isOfFinAddOrder A B hns htor).1
  rw [hx1] at hdvd
  exact hp.not_isUnit (isUnit_of_dvd_one hdvd)

/-- **Equicharacteristic-zero Lutz non-torsion criterion (degree form)**: if
$0 < \deg(\mathrm{denom}(x))$, then $(x, y)$ has infinite order on
$(y^2 = x^3 + A x + B)_{F(X)}$. -/
theorem shortCurve_ratFunc_not_isOfFinAddOrder_of_natDegree_denom_pos (A B : F[X])
    {x y : RatFunc F}
    (hns : ((shortCurve A B).baseChange (RatFunc F)).toAffine.Nonsingular x y)
    (hdeg : 0 < x.denom.natDegree) :
    ¬ IsOfFinAddOrder (Affine.Point.some x y hns) := by
  intro htor
  have hx1 := (shortCurve_ratFunc_denom_eq_one_of_isOfFinAddOrder A B hns htor).1
  rw [hx1, Polynomial.natDegree_one] at hdeg
  omega

/-- **Doubling non-torsion corollary (irreducible-divisor form)**: if $P = (x_0, y_0)$ is a
polynomial point on $y^2 = x^3 + A x + B$ over $F(X)$ ($\mathrm{char}(F) = 0$) with $y_0 \ne 0$,
and an irreducible polynomial $p \in F[X]$ divides $y_0$ but does not divide $3 x_0^2 + A$, then
$p$ divides the denominator of $x(2 P)$ and $P$ has infinite order. -/
theorem shortCurve_ratFunc_not_isOfFinAddOrder_of_irreducible_dvd_y (A B x₀ y₀ : F[X])
    (hns : ((shortCurve A B).baseChange (RatFunc F)).toAffine.Nonsingular
      (algebraMap F[X] (RatFunc F) x₀) (algebraMap F[X] (RatFunc F) y₀))
    (hy₀ : y₀ ≠ 0) {p : F[X]} (hp : Irreducible p)
    (hpy : p ∣ y₀) (hpA : ¬ p ∣ 3 * x₀ ^ 2 + A) :
    p ∣ (2 • (Affine.Point.some (algebraMap F[X] (RatFunc F) x₀)
        (algebraMap F[X] (RatFunc F) y₀) hns :
      ((shortCurve A B).baseChange (RatFunc F)).toAffine.Point)).xCoord.denom ∧
    ¬ IsOfFinAddOrder (Affine.Point.some (algebraMap F[X] (RatFunc F) x₀)
      (algebraMap F[X] (RatFunc F) y₀) hns) := by
  set P : ((shortCurve A B).baseChange (RatFunc F)).toAffine.Point :=
    Affine.Point.some (algebraMap F[X] (RatFunc F) x₀) (algebraMap F[X] (RatFunc F) y₀) hns
  have h2R : (2 : RatFunc F) ≠ 0 := by norm_num
  have hyR : algebraMap F[X] (RatFunc F) y₀ ≠ 0 := RatFunc.algebraMap_ne_zero hy₀
  have h2yR : 2 * algebraMap F[X] (RatFunc F) y₀ ≠ 0 := mul_ne_zero h2R hyR
  have hyne : algebraMap F[X] (RatFunc F) y₀ ≠
      ((shortCurve A B).baseChange (RatFunc F)).toAffine.negY
        (algebraMap F[X] (RatFunc F) x₀) (algebraMap F[X] (RatFunc F) y₀) := by
    simp only [baseChange_shortCurve, Affine.negY, shortCurve_a₁, shortCurve_a₃, zero_mul,
      sub_zero]
    exact fun h ↦ h2yR (by linear_combination h)
  have hx2 : (2 • P).xCoord =
      algebraMap F[X] (RatFunc F) ((3 * x₀ ^ 2 + A) ^ 2 - 8 * x₀ * y₀ ^ 2) /
        algebraMap F[X] (RatFunc F) (4 * y₀ ^ 2) := by
    rw [two_nsmul, Affine.Point.add_self_of_Y_ne hyne, Affine.Point.xCoord_some, Affine.addX,
      Affine.slope_of_Y_ne rfl hyne, Affine.sub_negY, Affine.evalEval_polynomialY]
    simp only [baseChange_shortCurve, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄,
      zero_mul, add_zero, sub_zero, map_sub, map_add, map_mul, map_pow, map_ofNat]
    have h4yR : (4 : RatFunc F) * algebraMap F[X] (RatFunc F) y₀ ^ 2 ≠ 0 := by
      have h4 : (4 : RatFunc F) = 2 * 2 := by norm_num
      rw [h4]
      exact mul_ne_zero (mul_ne_zero h2R h2R) (pow_ne_zero 2 hyR)
    field_simp [h2yR, h4yR]
    ring
  have h4y0 : (4 : F[X]) * y₀ ^ 2 ≠ 0 := by
    have h4 : (4 : F[X]) ≠ 0 := by
      intro h
      have h0 := congrArg (Polynomial.eval 0) h
      simp at h0
    exact mul_ne_zero h4 (pow_ne_zero 2 hy₀)
  have hrel := (RatFunc.num_mul_eq_mul_denom_iff h4y0).mpr hx2
  have hpD : p ∣ (4 : F[X]) * y₀ ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpy (by decide)) 4
  have hpND : p ∣ ((3 * x₀ ^ 2 + A) ^ 2 - 8 * x₀ * y₀ ^ 2) * (2 • P).xCoord.denom := by
    rw [← hrel]
    exact dvd_mul_of_dvd_right hpD _
  have hpN : ¬ p ∣ (3 * x₀ ^ 2 + A) ^ 2 - 8 * x₀ * y₀ ^ 2 := by
    intro hdiv
    have h8 : p ∣ 8 * x₀ * y₀ ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpy (by decide)) (8 * x₀)
    have hsq : p ∣ (3 * x₀ ^ 2 + A) ^ 2 := by
      have := dvd_add hdiv h8
      simpa using this
    exact hpA (hp.prime.dvd_of_dvd_pow hsq)
  have hpDen : p ∣ (2 • P).xCoord.denom := (hp.prime.dvd_mul.mp hpND).resolve_left hpN
  refine ⟨hpDen, fun htor ↦ ?_⟩
  have h2ne : 2 • P ≠ 0 := by
    rw [two_nsmul, Affine.Point.add_self_of_Y_ne hyne]
    exact Affine.Point.some_ne_zero _
  obtain ⟨x₂, y₂, hns₂, h2eq⟩ := Affine.Point.exists_eq_some_of_ne_zero h2ne
  rw [h2eq, Affine.Point.xCoord_some] at hpDen
  exact shortCurve_ratFunc_not_isOfFinAddOrder_of_irreducible_dvd_denom A B hns₂ hp hpDen
    (h2eq ▸ htor.nsmul)

/-- **Doubling non-torsion corollary (evaluation-root form)**: if $P = (x_0, y_0)$ is a polynomial
point on $y^2 = x^3 + A x + B$ over $F(X)$ ($\mathrm{char}(F) = 0$) with $y_0 \ne 0$, and there
exists $c \in F$ such that $y_0(c) = 0$ and $3 x_0(c)^2 + A(c) \ne 0$, then $P$ has infinite
order. -/
theorem shortCurve_ratFunc_not_isOfFinAddOrder_of_eval_y_eq_zero (A B x₀ y₀ : F[X])
    (hns : ((shortCurve A B).baseChange (RatFunc F)).toAffine.Nonsingular
      (algebraMap F[X] (RatFunc F) x₀) (algebraMap F[X] (RatFunc F) y₀))
    (hy₀ : y₀ ≠ 0) {c : F} (hyc : y₀.eval c = 0) (hAc : (3 * x₀ ^ 2 + A).eval c ≠ 0) :
    ¬ IsOfFinAddOrder (Affine.Point.some (algebraMap F[X] (RatFunc F) x₀)
      (algebraMap F[X] (RatFunc F) y₀) hns) :=
  (shortCurve_ratFunc_not_isOfFinAddOrder_of_irreducible_dvd_y A B x₀ y₀ hns hy₀
    (Polynomial.irreducible_X_sub_C c)
    (Polynomial.dvd_iff_isRoot.mpr hyc)
    (fun h ↦ hAc (Polynomial.dvd_iff_isRoot.mp h))).2

end RatFuncLutz

/-! ### Non-vacuity and sharpness witnesses -/

section ConstantJWitnesses

/-- Concrete rank-parity and $\mathbb{Q}$-rational torsion witnesses:
1. $\mathrm{rank}_{\mathbb{Z}}(\mathbb{Z}[i]) = 2$ and
   $\mathrm{rank}_{\mathbb{Z}}(\mathbb{Z}[\omega]) = 2$ are even, while
   $\mathrm{rank}_{\mathbb{Z}}(\mathbb{Z}) = 1$ is odd.
2. Over $\mathbb{Q}$, $y^2 = x^3 + 4 x$ has the order-$4$ point $(2, 4)$, while $y^2 = x^3 + x$
   has $(0, 0)$ of order $2$ and no other $2$-torsion point.
3. Over $\mathbb{Q}$, $y^2 = x^3 + 1$ has the order-$3$ point $(0, 1)$ and no order-$3$ point with
   $x \ne 0$. -/
theorem constantJ_rank_and_rat_witnesses :
    (Module.finrank ℤ GaussianInt = 2 ∧ Module.finrank ℤ EisensteinInt = 2 ∧
      Even (Module.finrank ℤ GaussianInt) ∧ Even (Module.finrank ℤ EisensteinInt) ∧
      ¬ Even (Module.finrank ℤ ℤ)) ∧
    ((∃ h : (shortCurve (4 : ℚ) 0).toAffine.Nonsingular 2 4,
        addOrderOf (Affine.Point.some 2 4 h) = 4) ∧
      addOrderOf (Affine.Point.some (0 : ℚ) 0
        (shortCurve_zero_right_nonsingular_zero_zero (one_ne_zero : (1 : ℚ) ≠ 0))) = 2 ∧
      ¬ ∃ x : ℚ, x ≠ 0 ∧ ∃ h : (shortCurve (1 : ℚ) 0).toAffine.Nonsingular x 0,
        addOrderOf (Affine.Point.some x 0 h) = 2) ∧
    ((∃ h : (shortCurve (0 : ℚ) 1).toAffine.Nonsingular 0 1,
        addOrderOf (Affine.Point.some 0 1 h) = 3) ∧
      ¬ ∃ x y : ℚ, ∃ h : (shortCurve (0 : ℚ) ((1 : ℚ) ^ 2)).toAffine.Nonsingular x y,
        x ≠ 0 ∧ addOrderOf (Affine.Point.some x y h) = 3) := by
  refine ⟨⟨GaussianInt.finrank_int_eq_two, QuadraticAlgebra.finrank_eq_two (-1) (-1),
    Module.even_finrank_int_of_module_gaussianInt GaussianInt,
    Module.even_finrank_int_of_module_eisensteinInt EisensteinInt, by simp⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_⟩⟩
  · have hns : (shortCurve (4 : ℚ) 0).toAffine.Nonsingular 2 4 := by
      rw [Affine.nonsingular_iff', shortCurve_equation_iff]
      exact ⟨by norm_num, Or.inr (by simp)⟩
    refine ⟨hns, (addOrderOf_eq_four_iff_addOrderOf_two_nsmul _).mpr ?_⟩
    have h4ne : (4 : ℚ) ≠ 0 := by norm_num
    have h2P : 2 • (Affine.Point.some 2 4 hns : (shortCurve (4 : ℚ) 0).toAffine.Point) =
        .some 0 0 (shortCurve_zero_right_nonsingular_zero_zero h4ne) :=
      (shortCurve_zero_right_two_nsmul_eq_zero_zero_iff h4ne _).mpr
        ⟨2, 4, hns, rfl, by norm_num, by norm_num⟩
    rw [h2P]
    exact shortCurve_zero_right_addOrderOf_zero_zero h4ne
  · exact shortCurve_zero_right_addOrderOf_zero_zero (one_ne_zero : (1 : ℚ) ≠ 0)
  · rw [shortCurve_zero_right_exists_nonzero_x_addOrderOf_eq_two_iff (one_ne_zero : (1 : ℚ) ≠ 0)]
    rintro ⟨r, hr⟩
    nlinarith [sq_nonneg r]
  · have hns : (shortCurve (0 : ℚ) 1).toAffine.Nonsingular 0 1 := by
      rw [Affine.nonsingular_iff', shortCurve_equation_iff]
      exact ⟨by norm_num, Or.inr (by simp)⟩
    exact ⟨hns, (shortCurve_zero_left_addOrderOf_eq_three_iff (one_ne_zero : (1 : ℚ) ≠ 0) _).mpr
      ⟨0, 1, hns, rfl, Or.inl ⟨rfl, by norm_num⟩⟩⟩
  · rw [shortCurve_zero_left_exists_nonzero_x_addOrderOf_eq_three_iff (one_ne_zero : (1 : ℚ) ≠ 0)]
    rintro ⟨⟨r, hr⟩, -⟩
    nlinarith [sq_nonneg r]

/-- Local primality witness `Fact (Nat.Prime 17)` providing `Field (ZMod 17)` for the
$\mathbb{F}_{17}$ torsion witness. -/
local instance instFactPrimeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Local primality witness `Fact (Nat.Prime 7)` providing `Field (ZMod 7)` for the
$\mathbb{F}_7$ torsion witness. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete finite-field positive and negative witnesses for exact $4$-torsion at $j = 1728$ and
$3$-torsion at $j = 0$:
1. Over $\mathbb{F}_{17}$ ($6^2 = 2$, $4^2 = -1$), $y^2 = x^3 + x$ has the order-$4$ point $(1, 6)$,
   whereas $y^2 = x^3 + 3^2 x$ has no point of order $4$.
2. Over $\mathbb{F}_7$ ($2^2 + 2 + 1 = 0$), $y^2 = x^3 + 3$ has no point of order $3$,
   $y^2 = x^3 + 1^2$ has no order-$3$ point with $x \ne 0$, and $y^2 = x^3 + 4^2$ admits an
   order-$3$ point with $x \ne 0$. -/
theorem constantJ_torsion_witnesses_zmod :
    ((∃ h : (shortCurve (1 : ZMod 17) 0).toAffine.Nonsingular 1 6,
        addOrderOf (Affine.Point.some 1 6 h) = 4) ∧
      ¬ ∃ P : (shortCurve ((3 : ZMod 17) ^ 2) 0).toAffine.Point, addOrderOf P = 4) ∧
    ((¬ ∃ P : (shortCurve (0 : ZMod 7) 3).toAffine.Point, addOrderOf P = 3) ∧
      (¬ ∃ x y : ZMod 7,
        ∃ h : (shortCurve (0 : ZMod 7) ((1 : ZMod 7) ^ 2)).toAffine.Nonsingular x y,
        x ≠ 0 ∧ addOrderOf (Affine.Point.some x y h) = 3) ∧
      (∃ x y : ZMod 7,
        ∃ h : (shortCurve (0 : ZMod 7) ((4 : ZMod 7) ^ 2)).toAffine.Nonsingular x y,
        x ≠ 0 ∧ addOrderOf (Affine.Point.some x y h) = 3)) := by
  have h2_17 : (2 : ZMod 17) ≠ 0 := by decide
  have h1_17 : (1 : ZMod 17) ≠ 0 := by decide
  have h6_17 : (6 : ZMod 17) ≠ 0 := by decide
  have h6sq_17 : (6 : ZMod 17) ^ 2 = 2 := by decide
  have h4sq_17 : (4 : ZMod 17) ^ 2 = -1 := by decide
  have hnsq3 : ∀ r : ZMod 17, 3 ≠ r * r := by decide
  have hnsqm3 : ∀ r : ZMod 17, -3 ≠ r * r := by decide
  have h2_7 : (2 : ZMod 7) ≠ 0 := by decide
  have h3_7 : (3 : ZMod 7) ≠ 0 := by decide
  have h1_7 : (1 : ZMod 7) ≠ 0 := by decide
  have h4_7 : (4 : ZMod 7) ≠ 0 := by decide
  have hm3_7 : (-3 : ZMod 7) = 2 * 2 := by decide
  have hnsq3_7 : ∀ r : ZMod 7, 3 ≠ r * r := by decide
  have hncub2_7 : ∀ v : ZMod 7, v ^ 3 ≠ 2 * 1 := by decide
  have hcub8_7 : (1 : ZMod 7) ^ 3 = 2 * 4 := by decide
  constructor
  · have : NeZero (2 : ZMod 17) := ⟨h2_17⟩
    refine ⟨?_, ?_⟩
    · have hns : (shortCurve (1 : ZMod 17) 0).toAffine.Nonsingular 1 6 := by
        rw [Affine.nonsingular_iff', shortCurve_equation_iff]
        refine ⟨by linear_combination h6sq_17, Or.inr ?_⟩
        simp only [shortCurve_a₁, shortCurve_a₃, zero_mul, add_zero]
        exact mul_ne_zero h2_17 h6_17
      refine ⟨hns, (addOrderOf_eq_four_iff_addOrderOf_two_nsmul _).mpr ?_⟩
      have h2P : 2 • (Affine.Point.some 1 6 hns : (shortCurve (1 : ZMod 17) 0).toAffine.Point) =
          .some 0 0 (shortCurve_zero_right_nonsingular_zero_zero h1_17) :=
        (shortCurve_zero_right_two_nsmul_eq_zero_zero_iff h1_17 _).mpr
          ⟨1, 6, hns, rfl, one_pow 2, by linear_combination h6sq_17⟩
      rw [h2P]
      exact shortCurve_zero_right_addOrderOf_zero_zero h1_17
    · exact shortCurve_zero_right_not_exists_addOrderOf_eq_four_of_sq (K := ZMod 17) (f := 3)
        (fun ⟨r, hr⟩ ↦ hnsq3 r hr) (fun ⟨r, hr⟩ ↦ hnsqm3 r hr)
        ⟨6, by linear_combination -h6sq_17⟩ ⟨4, by linear_combination -h4sq_17⟩
  · have : NeZero (2 : ZMod 7) := ⟨h2_7⟩
    have : NeZero (3 : ZMod 7) := ⟨h3_7⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [shortCurve_zero_left_exists_addOrderOf_eq_three_iff_isSquare (K := ZMod 7) (B := 3)
        h3_7 ⟨2, hm3_7⟩]
      rintro ⟨r, hr⟩
      exact hnsq3_7 r hr
    · rw [shortCurve_zero_left_exists_nonzero_x_addOrderOf_eq_three_iff (K := ZMod 7) (f := 1) h1_7]
      rintro ⟨-, v, hv⟩
      exact hncub2_7 v hv
    · rw [shortCurve_zero_left_exists_nonzero_x_addOrderOf_eq_three_iff (K := ZMod 7) (f := 4) h4_7]
      exact ⟨⟨2, hm3_7⟩, ⟨1, hcub8_7⟩⟩

/-- Concrete rational-function Lutz witness and sharpness contrast over $\mathbb{Q}(X)$:
1. On $y^2 = x^3 + x + X^2$ over $\mathbb{Q}(X)$, the polynomial point $(0, X)$ has infinite
   order (proved via `shortCurve_ratFunc_not_isOfFinAddOrder_of_eval_y_eq_zero` at $c = 0$).
2. On $y^2 = x^3 + X^2$ over $\mathbb{Q}(X)$, where $3 \cdot 0^2 + A = 0$ vanishes at $c = 0$, the
   same polynomial point $(0, X)$ has exact order $3$ (hence finite order), demonstrating sharpness
   of the hypothesis $(3 x_0^2 + A)(c) \ne 0$. -/
theorem shortCurve_ratFunc_infinite_order_and_sharpness_witness [DecidableEq (RatFunc ℚ)] :
    (∃ h : ((shortCurve (1 : ℚ[X]) (X ^ 2)).baseChange (RatFunc ℚ)).toAffine.Nonsingular
        0 (algebraMap ℚ[X] (RatFunc ℚ) X),
      ¬ IsOfFinAddOrder (Affine.Point.some 0 (algebraMap ℚ[X] (RatFunc ℚ) X) h)) ∧
    (∃ h : ((shortCurve (0 : ℚ[X]) (X ^ 2)).baseChange (RatFunc ℚ)).toAffine.Nonsingular
        0 (algebraMap ℚ[X] (RatFunc ℚ) X),
      addOrderOf (Affine.Point.some 0 (algebraMap ℚ[X] (RatFunc ℚ) X) h) = 3) := by
  have hX0 : (X : ℚ[X]) ≠ 0 := Polynomial.X_ne_zero
  have hXR : algebraMap ℚ[X] (RatFunc ℚ) X ≠ 0 := RatFunc.algebraMap_ne_zero hX0
  constructor
  · have hns : ((shortCurve (1 : ℚ[X]) (X ^ 2)).baseChange (RatFunc ℚ)).toAffine.Nonsingular
        (algebraMap ℚ[X] (RatFunc ℚ) 0) (algebraMap ℚ[X] (RatFunc ℚ) X) := by
      rw [baseChange_shortCurve, Affine.nonsingular_iff', shortCurve_equation_iff]
      refine ⟨by simp, Or.inr ?_⟩
      simp only [shortCurve_a₁, shortCurve_a₃, zero_mul, add_zero]
      exact mul_ne_zero (by norm_num) hXR
    have hinf := shortCurve_ratFunc_not_isOfFinAddOrder_of_eval_y_eq_zero
      (1 : ℚ[X]) (X ^ 2) 0 X hns hX0 (c := 0) (by simp) (by simp)
    exact ⟨by simpa using hns, by simpa using hinf⟩
  · have hW : (shortCurve (0 : ℚ[X]) (X ^ 2)).baseChange (RatFunc ℚ) =
        shortCurve (0 : RatFunc ℚ) ((algebraMap ℚ[X] (RatFunc ℚ) X) ^ 2) := by
      simp [baseChange_shortCurve]
    have hns0 : (shortCurve (0 : RatFunc ℚ)
        ((algebraMap ℚ[X] (RatFunc ℚ) X) ^ 2)).toAffine.Nonsingular
        0 (algebraMap ℚ[X] (RatFunc ℚ) X) := by
      rw [Affine.nonsingular_iff', shortCurve_equation_iff]
      refine ⟨by ring, Or.inr ?_⟩
      simp only [shortCurve_a₁, shortCurve_a₃, zero_mul, add_zero]
      exact mul_ne_zero (by norm_num) hXR
    have hord0 := (shortCurve_zero_left_addOrderOf_eq_three_iff (pow_ne_zero 2 hXR)
      (Affine.Point.some 0 (algebraMap ℚ[X] (RatFunc ℚ) X) hns0)).mpr
      ⟨0, algebraMap ℚ[X] (RatFunc ℚ) X, hns0, rfl, Or.inl ⟨rfl, rfl⟩⟩
    set e := AddEquiv.cast (M := fun V : WeierstrassCurve (RatFunc ℚ) ↦ V.toAffine.Point) hW
    have hns : ((shortCurve (0 : ℚ[X]) (X ^ 2)).baseChange (RatFunc ℚ)).toAffine.Nonsingular
        0 (algebraMap ℚ[X] (RatFunc ℚ) X) := hW.symm ▸ hns0
    refine ⟨hns, ?_⟩
    have he : e (Affine.Point.some 0 (algebraMap ℚ[X] (RatFunc ℚ) X) hns) =
        Affine.Point.some 0 (algebraMap ℚ[X] (RatFunc ℚ) X) hns0 := by
      rw [show e = AddEquiv.cast (M := fun V : WeierstrassCurve (RatFunc ℚ) ↦ V.toAffine.Point) hW
        from rfl, AddEquiv.cast_apply, Affine.Point.cast_some hW]
    rw [← e.addOrderOf_eq, he, hord0]

end ConstantJWitnesses

end WeierstrassCurve

end
