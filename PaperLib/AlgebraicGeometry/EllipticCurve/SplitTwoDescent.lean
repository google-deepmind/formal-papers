module

public import PaperLib.AlgebraicGeometry.Surface.EllipticSurface.WeierstrassPencil
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.XSubT

import Mathlib.Data.Rat.Lemmas
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.LocalCondition

/-!
# Explicit Two-Descent and Halving on Split-Cubic Weierstrass Curves

Over a commutative ring $R$, the split-cubic Weierstrass curve `WeierstrassCurve.splitCubic p q r`
is defined by $y^2 = (x - p)(x - q)(x - r) = x^3 - (p + q + r)x^2 + (p q + q r + r p)x - p q r$.
When $K$ is a field of characteristic different from $2$ and $p, q, r \in K$ are pairwise distinct,
all three nontrivial $2$-torsion points $(p, 0)$, $(q, 0)$, $(r, 0)$ are $K$-rational and the cubic
étale algebra $K[X]/(f)$ splits completely as $K \times K \times K$.

This module establishes the factored-cubic API for `WeierstrassCurve.splitCubic`, proves Knapp's
explicit $2$-divisibility criterion characterizing $2 \cdot W(K)$ by the simultaneous squareness of
$x - p$, $x - q$, and $x - r$ in $K$ (A. W. Knapp, *Elliptic Curves*, Princeton University Press,
1992), constructs the closed-form rational halving point
$(\xi, \eta) = (x + u v + u w + v w,\; (u + v)(u + w)(v + w))$ satisfying $2 \cdot (\xi, \eta) =
(x, u v w)$ whenever $u^2 = x - p$, $v^2 = x - q$, $w^2 = x - r$, and records concrete positive and
negative benchmark witnesses over $\mathbb{Q}$.

## Main declarations

- `WeierstrassCurve.splitCubic_b₂`, `WeierstrassCurve.splitCubic_b₄`,
  `WeierstrassCurve.splitCubic_b₆`, `WeierstrassCurve.splitCubic_b₈`: Tate $b$-invariants of
  `WeierstrassCurve.splitCubic p q r`.
- `WeierstrassCurve.splitCubic_f_eq`, `WeierstrassCurve.splitCubic_eval_f`,
  `WeierstrassCurve.splitCubic_equation_iff`: factored cubic polynomial
  $(X - p)(X - q)(X - r)$ and affine point equation $y^2 = (x - p)(x - q)(x - r)$.
- `WeierstrassCurve.isElliptic_splitCubic_iff_isUnit_mul`,
  `WeierstrassCurve.isElliptic_splitCubic_of_ne`,
  `WeierstrassCurve.nonsingular_splitCubic_iff`: product-unit ellipticity criterion, field
  ellipticity away from characteristic $2$ for distinct roots, and nonsingularity equivalence.
- `WeierstrassCurve.exists_eq_two_smul_of_f_eq_mul_iff`,
  `WeierstrassCurve.exists_eq_two_smul_splitCubic_iff`: Knapp's split-cubic $2$-divisibility
  criterion on any elliptic curve in characteristic-$\neq 2$ normal form with factored cubic, and
  specialized to `WeierstrassCurve.splitCubic p q r`.
- `WeierstrassCurve.splitCubicHalvingX`, `WeierstrassCurve.splitCubicHalvingY`,
  `WeierstrassCurve.splitCubic_equation_halving`, `WeierstrassCurve.splitCubicHalvingY_ne_zero`,
  `WeierstrassCurve.nonsingular_splitCubicHalving`,
  `WeierstrassCurve.two_nsmul_splitCubicHalving`,
  `WeierstrassCurve.two_nsmul_neg_splitCubicHalving`: explicit halving coordinates, curve
  membership over commutative rings, ordinate nonvanishing over integral domains, nonsingularity,
  and exact point-doubling formulas $2 \cdot (\xi, \pm\eta) = (x, \pm u v w)$.
- `WeierstrassCurve.two_nsmul_splitCubic_zero_three_four_two_two`,
  `WeierstrassCurve.exists_eq_two_smul_splitCubic_zero_three_four`,
  `WeierstrassCurve.not_exists_eq_two_smul_splitCubic_zero_six_eight`: positive halving witness
  $(4, 0) = 2 \cdot (2, 2)$ on $y^2 = x(x - 3)(x - 4)$ and negative sharpness witness at $(8, 0)$
  on $y^2 = x(x - 6)(x - 8)$ over $\mathbb{Q}$.

## References

* Kalyan Chakraborty, Shubham Gupta, Azizul Hoque, *Diophantine triples with the property $D(n)$
  for distinct $n$*, arXiv:2204.14208 (2022) (source licensed under CC BY 4.0).
-/

public section

open Polynomial PaperLib.WeierstrassCurve

namespace WeierstrassCurve

/-! ### Factored cubic polynomial, affine equation, and ellipticity of `splitCubic` -/

section CommRing

variable {R : Type*} [CommRing R]

/-- The Tate invariant $b_2$ of `splitCubic p q r` is $-4(p + q + r)$. -/
theorem splitCubic_b₂ (p q r : R) : (splitCubic p q r).b₂ = -4 * (p + q + r) := by
  rw [b₂_of_isCharNeTwoNF, splitCubic_a₂]
  ring

/-- The Tate invariant $b_4$ of `splitCubic p q r` is $2(p q + q r + r p)$. -/
theorem splitCubic_b₄ (p q r : R) :
    (splitCubic p q r).b₄ = 2 * (p * q + q * r + r * p) := by
  rw [b₄_of_isCharNeTwoNF, splitCubic_a₄]

/-- The Tate invariant $b_6$ of `splitCubic p q r` is $-4 p q r$. -/
theorem splitCubic_b₆ (p q r : R) : (splitCubic p q r).b₆ = -4 * (p * q * r) := by
  rw [b₆_of_isCharNeTwoNF, splitCubic_a₆]
  ring

/-- The Tate invariant $b_8$ of `splitCubic p q r` is
$4(p + q + r) p q r - (p q + q r + r p)^2$. -/
theorem splitCubic_b₈ (p q r : R) :
    (splitCubic p q r).b₈ = 4 * (p + q + r) * (p * q * r) - (p * q + q * r + r * p) ^ 2 := by
  rw [b₈_of_isCharNeTwoNF, splitCubic_a₂, splitCubic_a₄, splitCubic_a₆]
  ring

/-- The right-hand cubic polynomial `f` of `splitCubic p q r` factors over `R[X]` as
$(X - p)(X - q)(X - r)$. -/
theorem splitCubic_f_eq (p q r : R) :
    (splitCubic p q r).toAffine.f = (X - C p) * (X - C q) * (X - C r) := by
  have hf : (splitCubic p q r).toAffine.f =
      (((splitCubic p q r).map (C : R →+* R[X])).toAffine.f).eval X := by
    rw [Affine.map_f, Polynomial.eval_map, Polynomial.eval₂_C_X]
  rw [hf, Affine.eval_f, map_splitCubic, splitCubic_a₂, splitCubic_a₄, splitCubic_a₆]
  ring

/-- Evaluating the right-hand cubic polynomial of `splitCubic p q r` at $x$ gives
$(x - p)(x - q)(x - r)$. -/
@[grind =]
theorem splitCubic_eval_f (p q r x : R) :
    (splitCubic p q r).toAffine.f.eval x = (x - p) * (x - q) * (x - r) := by
  rw [splitCubic_f_eq]
  simp

/-- A pair $(x, y) \in R^2$ satisfies the affine Weierstrass equation of `splitCubic p q r` if and
only if $y^2 = (x - p)(x - q)(x - r)$. -/
@[grind =]
theorem splitCubic_equation_iff (p q r x y : R) :
    (splitCubic p q r).toAffine.Equation x y ↔ y ^ 2 = (x - p) * (x - q) * (x - r) := by
  rw [Affine.equation_iff_eval_f_eq_sq, splitCubic_eval_f, eq_comm]

/-- `splitCubic p q r` is elliptic over a commutative ring $R$ if and only if the product
$2(p - q)(p - r)(q - r)$ is a unit in $R$. -/
theorem isElliptic_splitCubic_iff_isUnit_mul (p q r : R) :
    (splitCubic p q r).IsElliptic ↔ IsUnit (2 * (p - q) * (p - r) * (q - r)) := by
  rw [isElliptic_splitCubic_iff]
  have hpr : IsUnit (r - p) ↔ IsUnit (p - r) := by
    rw [← neg_sub p r, IsUnit.neg_iff]
  simp only [IsUnit.mul_iff, hpr, and_assoc]
  tauto

end CommRing

section FieldElliptic

variable {K : Type*} [Field K]

/-- Over a field $K$ of characteristic different from $2$, `splitCubic p q r` is elliptic whenever
$p, q, r$ are pairwise distinct. -/
theorem isElliptic_splitCubic_of_ne {p q r : K} (hchar : ringChar K ≠ 2)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (splitCubic p q r).IsElliptic :=
  ⟨(splitCubic_Δ_ne_zero (Ring.two_ne_zero hchar) hpq hqr hpr.symm).isUnit⟩

/-- Over a field $K$ of characteristic different from $2$ with pairwise distinct $p, q, r \in K$,
an affine coordinate pair $(x, y)$ is a nonsingular point of `splitCubic p q r` if and only if
$y^2 = (x - p)(x - q)(x - r)$. -/
theorem nonsingular_splitCubic_iff {p q r : K} (hchar : ringChar K ≠ 2)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (x y : K) :
    (splitCubic p q r).toAffine.Nonsingular x y ↔ y ^ 2 = (x - p) * (x - q) * (x - r) := by
  let _ : (splitCubic p q r).IsElliptic := isElliptic_splitCubic_of_ne hchar hpq hpr hqr
  rw [← Affine.equation_iff_nonsingular, splitCubic_equation_iff]

end FieldElliptic

/-! ### Knapp's split-cubic `2`-divisibility criterion -/

section TwoDivisibility

/-- Core root-evaluation and linear-factor cancellation step: if
$(X - \xi)^2 (X - x) = (X - p)(X - q)(X - r) - (\ell X + m)^2$ over a field $K$ with $p \neq q$
and $p \neq r$, then $x - p$ is a square in $K$. -/
private lemma isSquare_sub_of_poly_eq {K : Type*} [Field K] {p q r x ξ l m : K}
    (hpq : p ≠ q) (hpr : p ≠ r)
    (H : (X - C ξ) ^ 2 * (X - C x) =
      (X - C p) * (X - C q) * (X - C r) - (C l * X + C m) ^ 2) :
    IsSquare (x - p) := by
  have heval := congrArg (Polynomial.eval p) H
  simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_C, sub_self, zero_mul] at heval
  have hsq : (p - ξ) ^ 2 * (x - p) = (l * p + m) ^ 2 := by
    linear_combination -heval
  by_cases hpξ : p - ξ = 0
  · exfalso
    have hξ : ξ = p := (sub_eq_zero.mp hpξ).symm
    have hlpm0 : l * p + m = 0 :=
      sq_eq_zero_iff.mp (by rw [← hsq, hpξ, zero_pow two_ne_zero, zero_mul])
    have hm : m = -(l * p) := by linear_combination hlpm0
    have hlin : C l * X + C m = C l * (X - C p) := by
      rw [hm, map_neg, map_mul]
      ring
    have H' : (X - C p) * ((X - C p) * (X - C x)) =
        (X - C p) * ((X - C q) * (X - C r) - C (l ^ 2) * (X - C p)) := by
      have H0 := H
      rw [hξ, hlin] at H0
      calc
        (X - C p) * ((X - C p) * (X - C x)) = (X - C p) ^ 2 * (X - C x) := by ring
        _ = (X - C p) * (X - C q) * (X - C r) - (C l * (X - C p)) ^ 2 := H0
        _ = (X - C p) * ((X - C q) * (X - C r) - C (l ^ 2) * (X - C p)) := by
              rw [map_pow]
              ring
    have Hcancel := (monic_X_sub_C p).isRegular.left H'
    have heval2 := congrArg (Polynomial.eval p) Hcancel
    simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, mul_zero,
      sub_zero] at heval2
    exact mul_ne_zero (sub_ne_zero.mpr hpq) (sub_ne_zero.mpr hpr) heval2.symm
  · refine ⟨(l * p + m) / (p - ξ), ?_⟩
    field_simp [hpξ]
    linear_combination hsq

/-- Reverse polynomial identity for halving on a split cubic: if $x - p = u^2$, $x - q = v^2$,
and $x - r = w^2$ in a commutative ring $R$, setting $\xi = x + u v + u w + v w$,
$\ell = u + v + w$, and $m = -(u + v + w)x - u v w$ solves
$(X - \xi)^2 (X - x) = (X - p)(X - q)(X - r) - (\ell X + m)^2$. -/
private lemma poly_eq_of_sq_sub {R : Type*} [CommRing R] {p q r x u v w : R}
    (hu : x - p = u * u) (hv : x - q = v * v) (hw : x - r = w * w) :
    (X - C (x + u * v + u * w + v * w)) ^ 2 * (X - C x) =
      (X - C p) * (X - C q) * (X - C r) -
        (C (u + v + w) * X + C (-(u + v + w) * x - u * v * w)) ^ 2 := by
  have hp : p = x - u * u := by linear_combination -hu
  have hq : q = x - v * v := by linear_combination -hv
  have hr : r = x - w * w := by linear_combination -hw
  rw [hp, hq, hr]
  simp only [map_add, map_sub, map_mul, map_neg]
  ring

/-- For an elliptic curve $W$ in characteristic-$\neq 2$ normal form over a field $K$, if
$W.f = (X - p)(X - q)(X - r)$, then $p, q, r$ are pairwise distinct. -/
private lemma pairwise_ne_of_f_eq_mul {K : Type*} [Field K]
    {W : WeierstrassCurve K} [W.IsElliptic] [W.IsCharNeTwoNF] {p q r : K}
    (hf : W.toAffine.f = (X - C p) * (X - C q) * (X - C r)) :
    p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  have hderiv (x : K) (hx : W.toAffine.f.eval x = 0) :
      (derivative ((X - C p) * (X - C q) * (X - C r))).eval x ≠ 0 := by
    rw [← hf, W.toAffine.derivative_f]
    simpa only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] using
      W.toAffine.deriv_f_ne_zero hx
  have hp0 : W.toAffine.f.eval p = 0 := by rw [hf]; simp
  have hq0 : W.toAffine.f.eval q = 0 := by rw [hf]; simp
  have hdp := hderiv p hp0
  have hdq := hderiv q hq0
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    mul_one, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, mul_zero,
    zero_add, add_zero] at hdp hdq
  exact ⟨sub_ne_zero.mp (left_ne_zero_of_mul hdp),
    sub_ne_zero.mp (right_ne_zero_of_mul hdp),
    sub_ne_zero.mp (right_ne_zero_of_mul hdq)⟩

/-- **Knapp's split-cubic `2`-divisibility criterion (factored-cubic form).** For any elliptic
Weierstrass curve $W$ in characteristic-$\neq 2$ normal form over a field $K$ whose right-hand
cubic factors as $W.f = (X - p)(X - q)(X - r)$, a nonsingular affine point $(x, y) \in W(K)$ lies
in $2 \cdot W(K)$ if and only if $x - p$, $x - q$, and $x - r$ are all squares in $K$. -/
theorem exists_eq_two_smul_of_f_eq_mul_iff {K : Type*} [Field K] [DecidableEq K]
    {W : WeierstrassCurve K} [W.IsElliptic] [W.IsCharNeTwoNF] {p q r x y : K}
    (hf : W.toAffine.f = (X - C p) * (X - C q) * (X - C r))
    (h : W.toAffine.Nonsingular x y) :
    (∃ Q : W.toAffine.Point, .some x y h = 2 • Q) ↔
      IsSquare (x - p) ∧ IsSquare (x - q) ∧ IsSquare (x - r) := by
  obtain ⟨hpq, hpr, hqr⟩ := pairwise_ne_of_f_eq_mul hf
  rw [Affine.exists_eq_two_smul_iff, hf]
  refine ⟨fun ⟨ξ, l, m, H⟩ ↦ ⟨isSquare_sub_of_poly_eq hpq hpr H,
    isSquare_sub_of_poly_eq hpq.symm hqr (by convert H using 2; ring),
    isSquare_sub_of_poly_eq hpr.symm hqr.symm (by convert H using 2; ring)⟩, ?_⟩
  rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩
  exact ⟨x + u * v + u * w + v * w, u + v + w, -(u + v + w) * x - u * v * w,
    poly_eq_of_sq_sub hu hv hw⟩

/-- **Knapp's split-cubic `2`-divisibility criterion.** Over a field $K$ of characteristic
different from $2$ with pairwise distinct $p, q, r \in K$, a nonsingular affine point $(x, y)$ on
`splitCubic p q r` satisfies $(x, y) = 2 \cdot Q$ for some $Q \in (\mathrm{splitCubic}\; p\; q\;
r)(K)$ if and only if $x - p$, $x - q$, and $x - r$ are all squares in $K$. -/
theorem exists_eq_two_smul_splitCubic_iff {K : Type*} [Field K] [DecidableEq K]
    {p q r x y : K} (hchar : ringChar K ≠ 2)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h : (splitCubic p q r).toAffine.Nonsingular x y) :
    (∃ Q : (splitCubic p q r).toAffine.Point, .some x y h = 2 • Q) ↔
      IsSquare (x - p) ∧ IsSquare (x - q) ∧ IsSquare (x - r) := by
  let _ : (splitCubic p q r).IsElliptic := isElliptic_splitCubic_of_ne hchar hpq hpr hqr
  exact exists_eq_two_smul_of_f_eq_mul_iff (splitCubic_f_eq p q r) h

end TwoDivisibility

/-! ### Explicit halving coordinates and doubling formula on `splitCubic` -/

section HalvingCommRing

variable {R : Type*} [CommRing R]

/-- The abscissa $x + u v + u w + v w$ of the explicit halving point on `splitCubic p q r`
associated to square roots $u^2 = x - p$, $v^2 = x - q$, $w^2 = x - r$. -/
def splitCubicHalvingX (x u v w : R) : R :=
  x + u * v + u * w + v * w

/-- Definitional unfolding of `splitCubicHalvingX`. -/
theorem splitCubicHalvingX_def (x u v w : R) :
    splitCubicHalvingX x u v w = x + u * v + u * w + v * w := by
  rfl

/-- The ordinate $(u + v)(u + w)(v + w)$ of the explicit halving point on `splitCubic p q r`
associated to square roots $u^2 = x - p$, $v^2 = x - q$, $w^2 = x - r$. -/
def splitCubicHalvingY (u v w : R) : R :=
  (u + v) * (u + w) * (v + w)

/-- Definitional unfolding of `splitCubicHalvingY`. -/
theorem splitCubicHalvingY_def (u v w : R) :
    splitCubicHalvingY u v w = (u + v) * (u + w) * (v + w) := by
  rfl

/-- Negating all three square-root parameters leaves `splitCubicHalvingX` invariant. -/
@[simp, grind =]
theorem splitCubicHalvingX_neg (x u v w : R) :
    splitCubicHalvingX x (-u) (-v) (-w) = splitCubicHalvingX x u v w := by
  simp only [splitCubicHalvingX_def]
  ring

/-- Negating all three square-root parameters negates `splitCubicHalvingY`. -/
@[simp, grind =]
theorem splitCubicHalvingY_neg (u v w : R) :
    splitCubicHalvingY (-u) (-v) (-w) = -splitCubicHalvingY u v w := by
  simp only [splitCubicHalvingY_def]
  ring

/-- Over any commutative ring $R$, if $u^2 = x - p$, $v^2 = x - q$, and $w^2 = x - r$, then
`(splitCubicHalvingX x u v w, splitCubicHalvingY u v w)` lies on `splitCubic p q r`. -/
theorem splitCubic_equation_halving {p q r x u v w : R}
    (hu : u ^ 2 = x - p) (hv : v ^ 2 = x - q) (hw : w ^ 2 = x - r) :
    (splitCubic p q r).toAffine.Equation
      (splitCubicHalvingX x u v w) (splitCubicHalvingY u v w) := by
  rw [splitCubic_equation_iff, splitCubicHalvingX_def, splitCubicHalvingY_def]
  have hp : p = x - u ^ 2 := by linear_combination hu
  have hq : q = x - v ^ 2 := by linear_combination hv
  have hr : r = x - w ^ 2 := by linear_combination hw
  rw [hp, hq, hr]
  ring

/-- Over any commutative ring $R$, if $u^2 = x - p$, $v^2 = x - q$, and $w^2 = x - r$, then
$(x, u v w)$ lies on `splitCubic p q r`. -/
theorem splitCubic_equation_mul_of_sq {p q r x u v w : R}
    (hu : u ^ 2 = x - p) (hv : v ^ 2 = x - q) (hw : w ^ 2 = x - r) :
    (splitCubic p q r).toAffine.Equation x (u * v * w) := by
  rw [splitCubic_equation_iff, ← hu, ← hv, ← hw]
  ring

/-- Over an integral domain $R$ with pairwise distinct $p, q, r \in R$, any triple $(u, v, w)$
satisfying $u^2 = x - p$, $v^2 = x - q$, $w^2 = x - r$ has nonzero halving ordinate
`splitCubicHalvingY u v w ≠ 0`. -/
theorem splitCubicHalvingY_ne_zero [IsDomain R] {p q r x u v w : R}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hu : u ^ 2 = x - p) (hv : v ^ 2 = x - q) (hw : w ^ 2 = x - r) :
    splitCubicHalvingY u v w ≠ 0 := by
  rw [splitCubicHalvingY_def]
  have huv : u + v ≠ 0 := fun h ↦ hpq (by linear_combination hu - hv - (u - v) * h)
  have huw : u + w ≠ 0 := fun h ↦ hpr (by linear_combination hu - hw - (u - w) * h)
  have hvw : v + w ≠ 0 := fun h ↦ hqr (by linear_combination hv - hw - (v - w) * h)
  exact mul_ne_zero (mul_ne_zero huv huw) hvw

end HalvingCommRing

section HalvingField

/-- Over a field $K$ of characteristic different from $2$ with pairwise distinct $p, q, r \in K$,
the explicit halving point `(splitCubicHalvingX x u v w, splitCubicHalvingY u v w)` is a
nonsingular point of `splitCubic p q r` whenever $u^2 = x - p$, $v^2 = x - q$, $w^2 = x - r$. -/
theorem nonsingular_splitCubicHalving {K : Type*} [Field K] {p q r x u v w : K}
    (hchar : ringChar K ≠ 2) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hu : u ^ 2 = x - p) (hv : v ^ 2 = x - q) (hw : w ^ 2 = x - r) :
    (splitCubic p q r).toAffine.Nonsingular
      (splitCubicHalvingX x u v w) (splitCubicHalvingY u v w) := by
  let _ : (splitCubic p q r).IsElliptic := isElliptic_splitCubic_of_ne hchar hpq hpr hqr
  exact Affine.equation_iff_nonsingular.mp (splitCubic_equation_halving hu hv hw)

/-- **Explicit halving formula on `splitCubic`.** Over a field $K$ of characteristic different from
$2$ with pairwise distinct $p, q, r \in K$, if $u^2 = x - p$, $v^2 = x - q$, and $w^2 = x - r$,
then doubling the nonsingular affine point
`Q = (splitCubicHalvingX x u v w, splitCubicHalvingY u v w)` on `splitCubic p q r` yields
`2 • Q = (x, u * v * w)`. -/
theorem two_nsmul_splitCubicHalving {K : Type*} [Field K] [DecidableEq K]
    {p q r x u v w : K} (hchar : ringChar K ≠ 2)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hu : u ^ 2 = x - p) (hv : v ^ 2 = x - q) (hw : w ^ 2 = x - r)
    (hQ : (splitCubic p q r).toAffine.Nonsingular
      (splitCubicHalvingX x u v w) (splitCubicHalvingY u v w))
    (hP : (splitCubic p q r).toAffine.Nonsingular x (u * v * w)) :
    2 • Affine.Point.some _ _ hQ = Affine.Point.some x (u * v * w) hP := by
  set ξ := splitCubicHalvingX x u v w
  set η := splitCubicHalvingY u v w
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hchar
  have hη0 : η ≠ 0 := splitCubicHalvingY_ne_zero hpq hpr hqr hu hv hw
  have h2η : (2 : K) * η ≠ 0 := mul_ne_zero h2 hη0
  have hy : η ≠ (splitCubic p q r).toAffine.negY ξ η := by
    rw [Affine.negY_of_isCharNeTwoNF]
    intro hneg
    exact h2η (by linear_combination hneg)
  have hp : p = x - u ^ 2 := by linear_combination hu
  have hq : q = x - v ^ 2 := by linear_combination hv
  have hr : r = x - w ^ 2 := by linear_combination hw
  have hsl : (splitCubic p q r).toAffine.slope ξ ξ η η = u + v + w := by
    rw [Affine.slope_of_Y_ne rfl hy, a₁_of_isCharNeTwoNF, splitCubic_a₂, splitCubic_a₄,
      Affine.negY_of_isCharNeTwoNF, sub_neg_eq_add, ← two_mul, div_eq_iff h2η]
    simp only [ξ, η, splitCubicHalvingX_def, splitCubicHalvingY_def, hp, hq, hr]
    ring
  rw [two_nsmul, Affine.Point.add_self_of_Y_ne hy, Affine.Point.some.injEq]
  have haddX : (splitCubic p q r).toAffine.addX ξ ξ
      ((splitCubic p q r).toAffine.slope ξ ξ η η) = x := by
    rw [hsl]
    simp only [Affine.addX, a₁_of_isCharNeTwoNF, splitCubic_a₂, ξ, splitCubicHalvingX_def,
      hp, hq, hr]
    ring
  refine ⟨haddX, ?_⟩
  rw [Affine.addY, Affine.negY_of_isCharNeTwoNF, Affine.negAddY, haddX, hsl]
  simp only [ξ, η, splitCubicHalvingX_def, splitCubicHalvingY_def]
  ring

/-- Negated-ordinate form of the explicit halving formula: under $u^2 = x - p$, $v^2 = x - q$,
$w^2 = x - r$, doubling `(splitCubicHalvingX x u v w, -splitCubicHalvingY u v w)` on
`splitCubic p q r` yields `(x, -(u * v * w))`. -/
theorem two_nsmul_neg_splitCubicHalving {K : Type*} [Field K] [DecidableEq K]
    {p q r x u v w : K} (hchar : ringChar K ≠ 2)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hu : u ^ 2 = x - p) (hv : v ^ 2 = x - q) (hw : w ^ 2 = x - r)
    (hQ : (splitCubic p q r).toAffine.Nonsingular
      (splitCubicHalvingX x u v w) (-splitCubicHalvingY u v w))
    (hP : (splitCubic p q r).toAffine.Nonsingular x (-(u * v * w))) :
    2 • Affine.Point.some _ _ hQ = Affine.Point.some x (-(u * v * w)) hP := by
  have hu' : (-u) ^ 2 = x - p := by rw [neg_sq]; exact hu
  have hv' : (-v) ^ 2 = x - q := by rw [neg_sq]; exact hv
  have hw' : (-w) ^ 2 = x - r := by rw [neg_sq]; exact hw
  have hQ' : (splitCubic p q r).toAffine.Nonsingular
      (splitCubicHalvingX x (-u) (-v) (-w)) (splitCubicHalvingY (-u) (-v) (-w)) := by
    simpa only [splitCubicHalvingX_neg, splitCubicHalvingY_neg] using hQ
  have hP' : (splitCubic p q r).toAffine.Nonsingular x ((-u) * (-v) * (-w)) := by
    convert hP using 2
    ring
  have h2 := two_nsmul_splitCubicHalving hchar hpq hpr hqr hu' hv' hw' hQ' hP'
  refine Eq.trans ?_ (Eq.trans h2 ?_)
  · congr 1
    rw [Affine.Point.some.injEq]
    exact ⟨(splitCubicHalvingX_neg x u v w).symm, (splitCubicHalvingY_neg u v w).symm⟩
  · rw [Affine.Point.some.injEq]
    exact ⟨rfl, by ring⟩

end HalvingField

/-! ### Concrete benchmark witnesses over `ℚ` -/

section RationalWitnesses

/-- Explicit rational halving witness on $y^2 = x(x - 3)(x - 4)$: the nonsingular point $(2, 2)$
doubles to the $2$-torsion point $(4, 0)$. -/
theorem two_nsmul_splitCubic_zero_three_four_two_two
    (hQ : (splitCubic (0 : ℚ) 3 4).toAffine.Nonsingular 2 2)
    (hP : (splitCubic (0 : ℚ) 3 4).toAffine.Nonsingular 4 0) :
    2 • Affine.Point.some (2 : ℚ) 2 hQ = Affine.Point.some 4 0 hP := by
  have hchar : ringChar ℚ ≠ 2 := by simp
  have hQ' : (splitCubic (0 : ℚ) 3 4).toAffine.Nonsingular
      (splitCubicHalvingX 4 (-2) 1 0) (splitCubicHalvingY (-2) 1 0) := by
    convert hQ using 2 <;> norm_num [splitCubicHalvingX_def, splitCubicHalvingY_def]
  have hP' : (splitCubic (0 : ℚ) 3 4).toAffine.Nonsingular 4 ((-2 : ℚ) * 1 * 0) := by
    convert hP using 2
    norm_num
  have h := two_nsmul_splitCubicHalving hchar (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hQ' hP'
  refine Eq.trans ?_ (Eq.trans h ?_)
  · congr 1
    rw [Affine.Point.some.injEq]
    norm_num [splitCubicHalvingX_def, splitCubicHalvingY_def]
  · rw [Affine.Point.some.injEq]
    norm_num

/-- Positive rational benchmark witness: on $y^2 = x(x - 3)(x - 4)$ over $\mathbb{Q}$, the
$2$-torsion point $(4, 0)$ lies in $2 \cdot W(\mathbb{Q})$ because $4 - 0 = 2^2$, $4 - 3 = 1^2$,
and $4 - 4 = 0^2$ are all rational squares. -/
theorem exists_eq_two_smul_splitCubic_zero_three_four
    (h : (splitCubic (0 : ℚ) 3 4).toAffine.Nonsingular 4 0) :
    ∃ Q : (splitCubic (0 : ℚ) 3 4).toAffine.Point, .some 4 0 h = 2 • Q := by
  have hchar : ringChar ℚ ≠ 2 := by simp
  rw [exists_eq_two_smul_splitCubic_iff hchar (by norm_num) (by norm_num) (by norm_num) h]
  exact ⟨⟨2, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩

/-- Negative rational sharpness witness: on $y^2 = x(x - 6)(x - 8)$ over $\mathbb{Q}$, even though
the cofactor value $(8 - 0)(8 - 6) = 16 = 4^2$ and $8 - 8 = 0^2$ are squares in $\mathbb{Q}$, the
$2$-torsion point $(8, 0)$ does **not** lie in $2 \cdot W(\mathbb{Q})$ because $8 - 0 = 8$ is not a
square in $\mathbb{Q}$. -/
theorem not_exists_eq_two_smul_splitCubic_zero_six_eight
    (h : (splitCubic (0 : ℚ) 6 8).toAffine.Nonsingular 8 0) :
    ((8 : ℚ) - 0) * ((8 : ℚ) - 6) = 4 ^ 2 ∧
      ¬ ∃ Q : (splitCubic (0 : ℚ) 6 8).toAffine.Point, .some 8 0 h = 2 • Q := by
  refine ⟨by norm_num, ?_⟩
  have hchar : ringChar ℚ ≠ 2 := by simp
  rw [exists_eq_two_smul_splitCubic_iff hchar (by norm_num) (by norm_num) (by norm_num) h]
  rintro ⟨h8, -, -⟩
  rw [sub_zero, show (8 : ℚ) = ((8 : ℕ) : ℚ) by norm_num, Rat.isSquare_natCast_iff] at h8
  rcases h8 with ⟨k, hk⟩
  have hk3 : k < 3 := by nlinarith
  interval_cases k <;> omega

end RationalWitnesses

end WeierstrassCurve

end
