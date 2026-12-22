/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.NumberField.Basic
public import PaperLib.Algebra.Polynomial.QuarticDiscriminant

import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated

/-!
# Quartic Genus-One Models and Birational Weierstrass Equivalence

This module develops affine quartic genus-one models $v^2 = a u^4 + b u^3 + c u^2 + d u + e$ over
commutative rings and fields, Taylor basepoint translation moving a rational solution $(u_0, v_0)$
with $v_0 \neq 0$ to $(0, v_0)$, Washington's associated cubic Weierstrass model and its
discriminant identity $\Delta(W) = 16\,\Delta_{\mathrm{quartic}}(a, b, c, d, q^2)$, the explicit
birational forward and inverse coordinate maps between regular loci, and the resulting Mordell–Weil
rank criteria for infinitude of rational solutions over number fields, together with elliptic and
singular benchmarks. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `WeierstrassCurve.QuarticEquation`: affine quartic curve predicate
  $v^2 = a u^4 + b u^3 + c u^2 + d u + e$ over a commutative ring.
- `WeierstrassCurve.quarticShiftB`, `WeierstrassCurve.quarticShiftC`,
  `WeierstrassCurve.quarticShiftD`: Taylor-shifted degree-$3$, $2$, and $1$ coefficients under
  $u = T + u_0$.
- `WeierstrassCurve.quarticWeierstrass`: Washington's cubic Weierstrass model associated to a
  quartic curve with basepoint $(0, q)$.
- `WeierstrassCurve.quarticToWeierstrassX`, `WeierstrassCurve.quarticToWeierstrassY`,
  `WeierstrassCurve.quarticToWeierstrass`: forward rational map $(u, v) \mapsto (X, Y)$ from a
  quartic curve to `WeierstrassCurve.quarticWeierstrass`.
- `WeierstrassCurve.weierstrassToQuarticU`, `WeierstrassCurve.weierstrassToQuarticV`,
  `WeierstrassCurve.weierstrassToQuartic`: inverse rational map $(x, y) \mapsto (u, v)$ from
  `WeierstrassCurve.quarticWeierstrass` back to the quartic curve.

## Main results

- **Basepoint translation and discriminant invariance**: `WeierstrassCurve.quarticEquation_add_iff`,
  `WeierstrassCurve.quarticDisc_quarticShift`, `WeierstrassCurve.quarticDisc_depressed_const`.
- **Weierstrass discriminant and ellipticity criteria**:
  `WeierstrassCurve.Δ_quarticWeierstrass`, `WeierstrassCurve.isElliptic_quarticWeierstrass_iff`,
  `WeierstrassCurve.Δ_quarticWeierstrass_shift`,
  `WeierstrassCurve.isElliptic_quarticWeierstrass_shift_iff`,
  `WeierstrassCurve.isElliptic_quarticWeierstrass_depressed`.
- **Birational equivalence and regular-locus bijections**:
  `WeierstrassCurve.quarticToWeierstrassY_mul_u`,
  `WeierstrassCurve.quarticToWeierstrassY_mul_u_eq_add_a₂`,
  `WeierstrassCurve.equation_quarticWeierstrass_of_quarticEquation`,
  `WeierstrassCurve.quarticEquation_of_equation_quarticWeierstrass`,
  `WeierstrassCurve.equation_quarticWeierstrass_neg_a₂`,
  `WeierstrassCurve.weierstrassToQuartic_neg_a₂`,
  `WeierstrassCurve.weierstrassToQuartic_quarticToWeierstrass`,
  `WeierstrassCurve.quarticToWeierstrass_weierstrassToQuartic`,
  `WeierstrassCurve.bijOn_quarticToWeierstrass`, `WeierstrassCurve.bijOn_weierstrassToQuartic`.
- **Rational-point infinitude and Mordell–Weil rank criteria**:
  `WeierstrassCurve.infinite_quarticEquation_iff_infinite_point`,
  `WeierstrassCurve.infinite_point_iff_finrank_pos_numberField`,
  `WeierstrassCurve.infinite_quarticEquation_iff_finrank_pos`,
  `WeierstrassCurve.infinite_quarticEquation_iff_finrank_pos_shift`.
- **Elliptic and singular benchmarks**:
  `WeierstrassCurve.quarticWeierstrass_neg_one_twelfth_seven`,
  `WeierstrassCurve.isElliptic_quarticWeierstrass_neg_one_twelfth_seven`,
  `WeierstrassCurve.Δ_quarticWeierstrass_sq_u_sq_sub_one`,
  `WeierstrassCurve.not_isElliptic_quarticWeierstrass_sq_u_sq_sub_one`,
  `WeierstrassCurve.quarticToWeierstrassY_sq_u_sq_sub_one`,
  `WeierstrassCurve.infinite_quarticEquation_and_y_eq_zero_sq_u_sq_sub_one_rat`,
  `WeierstrassCurve.infinite_quarticEquation_sq_u_sq_sub_one_rat`.

## References

- L. C. Washington, *Elliptic Curves: Number Theory and Cryptography*, 2nd ed., Chapman &
  Hall/CRC, 2008, Theorem 2.17, ISBN 978-1-4200-7146-7.
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  **106**, Springer, 2009, `doi:10.1007/978-0-387-09494-6`, ISBN 978-0-387-09493-9.
- J. Tate, *The arithmetic of elliptic curves*, Inventiones Mathematicae **23** (1974), 179–206,
  `doi:10.1007/bf01389745`.
* Farzali Izadi, Mehdi Baghalaghdam, *On the Diophantine equations
  X^3+Y^3+Z^3+aU^k=a_0U_0^{t_0}+...+a_nU_n^{t_n}, k=3,4*, arXiv:1702.08500 (2017) (source
  licensed under CC0 1.0).

## Tags

elliptic curves, quartic model, birational equivalence, Weierstrass equation, Mordell–Weil rank
-/

public section

namespace WeierstrassCurve

/-! ### Quartic curve predicate and Taylor basepoint translation -/

section QuarticEquation

variable {R : Type*} [CommRing R]

/-- The affine quartic double-cover equation $v^2 = a u^4 + b u^3 + c u^2 + d u + e$ over a
commutative ring $R$. -/
@[expose] def QuarticEquation (a b c d e u v : R) : Prop :=
  v ^ 2 = a * u ^ 4 + b * u ^ 3 + c * u ^ 2 + d * u + e

/-- Unfolding characterization of `WeierstrassCurve.QuarticEquation`. -/
theorem quarticEquation_def (a b c d e u v : R) :
    QuarticEquation a b c d e u v ↔
      v ^ 2 = a * u ^ 4 + b * u ^ 3 + c * u ^ 2 + d * u + e :=
  Iff.rfl

/-- Characterization of `WeierstrassCurve.QuarticEquation` as an explicit polynomial equality. -/
@[simp, grind =] theorem quarticEquation_iff (a b c d e u v : R) :
    QuarticEquation a b c d e u v ↔
      v ^ 2 = a * u ^ 4 + b * u ^ 3 + c * u ^ 2 + d * u + e := Iff.rfl

/-- Negating the $v$-coordinate is an equivalence for `WeierstrassCurve.QuarticEquation`. -/
theorem quarticEquation_neg_right_iff (a b c d e u v : R) :
    QuarticEquation a b c d e u (-v) ↔ QuarticEquation a b c d e u v := by
  simp only [quarticEquation_iff, even_two.neg_pow]

/-- The distinguished point $(0, q)$ satisfies $v^2 = a u^4 + b u^3 + c u^2 + d u + q^2$. -/
theorem quarticEquation_zero_pos (a b c d q : R) : QuarticEquation a b c d (q ^ 2) 0 q := by
  rw [quarticEquation_iff]; ring1

/-- The opposite distinguished point $(0, -q)$ satisfies
$v^2 = a u^4 + b u^3 + c u^2 + d u + q^2$. -/
theorem quarticEquation_zero_neg (a b c d q : R) : QuarticEquation a b c d (q ^ 2) 0 (-q) := by
  rw [quarticEquation_iff]; ring1

/-- The Taylor-shifted degree-$3$ coefficient $4 a u_0 + b$ of $a u^4 + b u^3 + c u^2 + d u + e$
under $u = T + u_0$. -/
@[expose] def quarticShiftB (a b u₀ : R) : R := 4 * a * u₀ + b

/-- Unfolding definition of `WeierstrassCurve.quarticShiftB`. -/
theorem quarticShiftB_def (a b u₀ : R) : quarticShiftB a b u₀ = 4 * a * u₀ + b := rfl

/-- Evaluating `WeierstrassCurve.quarticShiftB` at $u_0 = 0$ recovers $b$. -/
@[simp, grind =] theorem quarticShiftB_zero (a b : R) : quarticShiftB a b 0 = b := by
  rw [quarticShiftB_def]; ring1

/-- The Taylor-shifted degree-$2$ coefficient $6 a u_0^2 + 3 b u_0 + c$ of
$a u^4 + b u^3 + c u^2 + d u + e$ under $u = T + u_0$. -/
@[expose] def quarticShiftC (a b c u₀ : R) : R := 6 * a * u₀ ^ 2 + 3 * b * u₀ + c

/-- Unfolding definition of `WeierstrassCurve.quarticShiftC`. -/
theorem quarticShiftC_def (a b c u₀ : R) :
    quarticShiftC a b c u₀ = 6 * a * u₀ ^ 2 + 3 * b * u₀ + c := rfl

/-- Evaluating `WeierstrassCurve.quarticShiftC` at $u_0 = 0$ recovers $c$. -/
@[simp, grind =] theorem quarticShiftC_zero (a b c : R) : quarticShiftC a b c 0 = c := by
  rw [quarticShiftC_def]; ring1

/-- The Taylor-shifted degree-$1$ coefficient $4 a u_0^3 + 3 b u_0^2 + 2 c u_0 + d$ of
$a u^4 + b u^3 + c u^2 + d u + e$ under $u = T + u_0$. -/
@[expose] def quarticShiftD (a b c d u₀ : R) : R :=
  4 * a * u₀ ^ 3 + 3 * b * u₀ ^ 2 + 2 * c * u₀ + d

/-- Unfolding definition of `WeierstrassCurve.quarticShiftD`. -/
theorem quarticShiftD_def (a b c d u₀ : R) :
    quarticShiftD a b c d u₀ = 4 * a * u₀ ^ 3 + 3 * b * u₀ ^ 2 + 2 * c * u₀ + d := rfl

/-- Evaluating `WeierstrassCurve.quarticShiftD` at $u_0 = 0$ recovers $d$. -/
@[simp, grind =] theorem quarticShiftD_zero (a b c d : R) : quarticShiftD a b c d 0 = d := by
  rw [quarticShiftD_def]; ring1

/-- Given a basepoint $(u_0, v_0)$ on $v^2 = a u^4 + b u^3 + c u^2 + d u + e$, translating the
abscissa via $u = T + u_0$ identifies solutions with those of the shifted quartic having constant
term $v_0^2$. -/
theorem quarticEquation_add_iff {a b c d e u₀ v₀ : R}
    (h₀ : QuarticEquation a b c d e u₀ v₀) (T v : R) :
    QuarticEquation a b c d e (T + u₀) v ↔
      QuarticEquation a (quarticShiftB a b u₀) (quarticShiftC a b c u₀)
        (quarticShiftD a b c d u₀) (v₀ ^ 2) T v := by
  rw [quarticEquation_iff] at h₀
  simp only [quarticEquation_iff, quarticShiftB_def, quarticShiftC_def, quarticShiftD_def, h₀]
  constructor <;> intro h <;> linear_combination h

/-- Given $(u_0, v_0)$ satisfying $v_0^2 = a u_0^4 + b u_0^3 + c u_0^2 + d u_0 + e$, the Taylor
basepoint shift preserves `Polynomial.quarticDisc`. -/
theorem quarticDisc_quarticShift {a b c d e u₀ v₀ : R}
    (h₀ : QuarticEquation a b c d e u₀ v₀) :
    Polynomial.quarticDisc a (quarticShiftB a b u₀) (quarticShiftC a b c u₀)
      (quarticShiftD a b c d u₀) (v₀ ^ 2) = Polynomial.quarticDisc a b c d e := by
  rw [quarticEquation_iff] at h₀
  rw [quarticShiftB_def, quarticShiftC_def, quarticShiftD_def, h₀]
  exact Polynomial.quarticDisc_shift u₀ a b c d e

/-- For a depressed constant quartic $a X^4 + e$, `Polynomial.quarticDisc` equals $256 a^3 e^3$. -/
theorem quarticDisc_depressed_const (a e : R) :
    Polynomial.quarticDisc a 0 0 0 e = 256 * a ^ 3 * e ^ 3 := by
  rw [Polynomial.quarticDisc_biquadratic]; ring1

end QuarticEquation

/-! ### Washington's Weierstrass model and discriminant -/

private lemma four_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have h := pow_ne_zero 2 h2; norm_num at h; exact h

private lemma eight_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) : (8 : K) ≠ 0 := by
  have h := pow_ne_zero 3 h2; norm_num at h; exact h

section QuarticWeierstrass

variable {K : Type*} [Field K]

/-- Washington's cubic Weierstrass model associated to the quartic curve
$v^2 = a u^4 + b u^3 + c u^2 + d u + q^2$ with rational basepoint $(0, q)$. -/
@[expose] def quarticWeierstrass (a b c d q : K) : WeierstrassCurve K where
  a₁ := d / q
  a₂ := c - d ^ 2 / (4 * q ^ 2)
  a₃ := 2 * q * b
  a₄ := -4 * q ^ 2 * a
  a₆ := (c - d ^ 2 / (4 * q ^ 2)) * (-4 * q ^ 2 * a)

/-- Unfolding definition of `WeierstrassCurve.quarticWeierstrass`. -/
theorem quarticWeierstrass_def (a b c d q : K) :
    quarticWeierstrass a b c d q =
      ⟨d / q, c - d ^ 2 / (4 * q ^ 2), 2 * q * b, -4 * q ^ 2 * a,
        (c - d ^ 2 / (4 * q ^ 2)) * (-4 * q ^ 2 * a)⟩ := rfl

/-- The $a_1$-coefficient of `WeierstrassCurve.quarticWeierstrass`. -/
@[simp, grind =] theorem quarticWeierstrass_a₁ (a b c d q : K) :
    (quarticWeierstrass a b c d q).a₁ = d / q := rfl

/-- The $a_2$-coefficient of `WeierstrassCurve.quarticWeierstrass`. -/
@[simp, grind =] theorem quarticWeierstrass_a₂ (a b c d q : K) :
    (quarticWeierstrass a b c d q).a₂ = c - d ^ 2 / (4 * q ^ 2) := rfl

/-- The $a_3$-coefficient of `WeierstrassCurve.quarticWeierstrass`. -/
@[simp, grind =] theorem quarticWeierstrass_a₃ (a b c d q : K) :
    (quarticWeierstrass a b c d q).a₃ = 2 * q * b := rfl

/-- The $a_4$-coefficient of `WeierstrassCurve.quarticWeierstrass`. -/
@[simp, grind =] theorem quarticWeierstrass_a₄ (a b c d q : K) :
    (quarticWeierstrass a b c d q).a₄ = -4 * q ^ 2 * a := rfl

/-- The $a_6$-coefficient of `WeierstrassCurve.quarticWeierstrass`. -/
@[simp, grind =] theorem quarticWeierstrass_a₆ (a b c d q : K) :
    (quarticWeierstrass a b c d q).a₆ = (c - d ^ 2 / (4 * q ^ 2)) * (-4 * q ^ 2 * a) := rfl

/-- In the depressed case $b = c = d = 0$, `WeierstrassCurve.quarticWeierstrass` reduces to the
short Weierstrass curve $Y^2 = X^3 - 4 q^2 a X$. -/
theorem quarticWeierstrass_depressed (a q : K) :
    quarticWeierstrass a 0 0 0 q = ⟨0, 0, 0, -4 * q ^ 2 * a, 0⟩ := by ext <;> simp

/-- Over a field $K$ with $2 \neq 0$ and $q \neq 0$, the Weierstrass discriminant of
`WeierstrassCurve.quarticWeierstrass` equals $16$ times the degree-$6$ quartic discriminant of
$a X^4 + b X^3 + c X^2 + d X + q^2$. -/
theorem Δ_quarticWeierstrass {a b c d q : K} (h2 : (2 : K) ≠ 0) (hq : q ≠ 0) :
    (quarticWeierstrass a b c d q).Δ = 16 * Polynomial.quarticDisc a b c d (q ^ 2) := by
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  set W := quarticWeierstrass a b c d q
  -- Step 1: Compute the Tate invariants `b₂`, `b₄`, `b₆`, and `b₈` of `W`.
  have hb₂ : W.b₂ = 4 * c := by
    simp only [WeierstrassCurve.b₂, W, quarticWeierstrass_a₁, quarticWeierstrass_a₂]
    field_simp; ring1
  have hb₄ : W.b₄ = -8 * q ^ 2 * a + 2 * b * d := by
    simp only [WeierstrassCurve.b₄, W, quarticWeierstrass_a₁, quarticWeierstrass_a₃,
      quarticWeierstrass_a₄]
    field_simp; ring1
  have hb₆ : W.b₆ = 4 * q ^ 2 * b ^ 2 - 16 * q ^ 2 * a * c + 4 * a * d ^ 2 := by
    simp only [WeierstrassCurve.b₆, W, quarticWeierstrass_a₃, quarticWeierstrass_a₆]
    field_simp; ring1
  have hb₈ : W.b₈ = 4 * q ^ 2 * b ^ 2 * c - 16 * q ^ 2 * a * c ^ 2 + 4 * a * c * d ^ 2 -
      (-4 * q ^ 2 * a + b * d) ^ 2 := by
    have hrel := W.b_relation
    rw [hb₂, hb₄, hb₆] at hrel
    apply mul_left_cancel₀ h4
    linear_combination hrel
  -- Step 2: Expand `W.Δ` and match `16 * Polynomial.quarticDisc`.
  rw [WeierstrassCurve.Δ, hb₂, hb₄, hb₆, hb₈, Polynomial.quarticDisc_def]
  ring1

/-- Over a field $K$ with $2 \neq 0$ and $q \neq 0$, `WeierstrassCurve.quarticWeierstrass` is
elliptic if and only if `Polynomial.quarticDisc a b c d (q ^ 2) ≠ 0`. -/
theorem isElliptic_quarticWeierstrass_iff {a b c d q : K} (h2 : (2 : K) ≠ 0) (hq : q ≠ 0) :
    (quarticWeierstrass a b c d q).IsElliptic ↔ Polynomial.quarticDisc a b c d (q ^ 2) ≠ 0 := by
  have h16 : (16 : K) ≠ 0 := by
    have h := pow_ne_zero 4 h2; norm_num at h; exact h
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, Δ_quarticWeierstrass h2 hq,
    mul_ne_zero_iff, and_iff_right h16]

/-- Given a basepoint $(u_0, v_0)$ on $v^2 = a u^4 + b u^3 + c u^2 + d u + e$ with $2 \neq 0$ and
$v_0 \neq 0$, the Weierstrass discriminant of the shifted model equals
$16\,\Delta_{\mathrm{quartic}}(a, b, c, d, e)$. -/
theorem Δ_quarticWeierstrass_shift {a b c d e u₀ v₀ : K}
    (h₀ : QuarticEquation a b c d e u₀ v₀) (h2 : (2 : K) ≠ 0) (hv₀ : v₀ ≠ 0) :
    (quarticWeierstrass a (quarticShiftB a b u₀) (quarticShiftC a b c u₀)
      (quarticShiftD a b c d u₀) v₀).Δ = 16 * Polynomial.quarticDisc a b c d e := by
  rw [Δ_quarticWeierstrass h2 hv₀, quarticDisc_quarticShift h₀]

/-- Given a basepoint $(u_0, v_0)$ on $v^2 = a u^4 + b u^3 + c u^2 + d u + e$ with $2 \neq 0$ and
$v_0 \neq 0$, the shifted Weierstrass model is elliptic if and only if
`Polynomial.quarticDisc a b c d e ≠ 0`. -/
theorem isElliptic_quarticWeierstrass_shift_iff {a b c d e u₀ v₀ : K}
    (h₀ : QuarticEquation a b c d e u₀ v₀) (h2 : (2 : K) ≠ 0) (hv₀ : v₀ ≠ 0) :
    (quarticWeierstrass a (quarticShiftB a b u₀) (quarticShiftC a b c u₀)
      (quarticShiftD a b c d u₀) v₀).IsElliptic ↔ Polynomial.quarticDisc a b c d e ≠ 0 := by
  rw [isElliptic_quarticWeierstrass_iff h2 hv₀, quarticDisc_quarticShift h₀]

/-- Over a field $K$ with $2 \neq 0$, $a \neq 0$, and $q \neq 0$, the depressed Weierstrass model
`quarticWeierstrass a 0 0 0 q` is elliptic. -/
theorem isElliptic_quarticWeierstrass_depressed {a q : K} (h2 : (2 : K) ≠ 0) (ha : a ≠ 0)
    (hq : q ≠ 0) : (quarticWeierstrass a 0 0 0 q).IsElliptic := by
  have h256 : (256 : K) ≠ 0 := by
    have h := pow_ne_zero 8 h2; norm_num at h; exact h
  rw [isElliptic_quarticWeierstrass_iff h2 hq, quarticDisc_depressed_const]
  exact mul_ne_zero (mul_ne_zero h256 (pow_ne_zero 3 ha)) (pow_ne_zero 3 (pow_ne_zero 2 hq))

end QuarticWeierstrass

/-! ### Birational forward and inverse maps -/

section BirationalMaps

variable {K : Type*} [Field K]

/-- The $X$-coordinate $(2 q (v + q) + d u) / u^2$ of Washington's birational map from the quartic
model to the Weierstrass model. -/
@[expose] def quarticToWeierstrassX (d q u v : K) : K := (2 * q * (v + q) + d * u) / u ^ 2

/-- Unfolding definition of `WeierstrassCurve.quarticToWeierstrassX`. -/
theorem quarticToWeierstrassX_def (d q u v : K) :
    quarticToWeierstrassX d q u v = (2 * q * (v + q) + d * u) / u ^ 2 := rfl

/-- At $d = 0$, `WeierstrassCurve.quarticToWeierstrassX` simplifies to $2 q (v + q) / u^2$. -/
@[simp, grind =] theorem quarticToWeierstrassX_zero (q u v : K) :
    quarticToWeierstrassX 0 q u v = 2 * q * (v + q) / u ^ 2 := by
  simp [quarticToWeierstrassX_def]

/-- The $Y$-coordinate $(4 q^2 (v + q) + 2 q (d u + c u^2) - d^2 u^2 / (2 q)) / u^3$ of
Washington's birational map from the quartic model to the Weierstrass model. -/
@[expose] def quarticToWeierstrassY (c d q u v : K) : K :=
  (4 * q ^ 2 * (v + q) + 2 * q * (d * u + c * u ^ 2) - d ^ 2 * u ^ 2 / (2 * q)) / u ^ 3

/-- Unfolding definition of `WeierstrassCurve.quarticToWeierstrassY`. -/
theorem quarticToWeierstrassY_def (c d q u v : K) :
    quarticToWeierstrassY c d q u v =
      (4 * q ^ 2 * (v + q) + 2 * q * (d * u + c * u ^ 2) - d ^ 2 * u ^ 2 / (2 * q)) / u ^ 3 := rfl

/-- At $c = d = 0$, `WeierstrassCurve.quarticToWeierstrassY` simplifies to $4 q^2 (v + q) / u^3$. -/
@[simp, grind =] theorem quarticToWeierstrassY_zero_zero (q u v : K) :
    quarticToWeierstrassY 0 0 q u v = 4 * q ^ 2 * (v + q) / u ^ 3 := by
  simp [quarticToWeierstrassY_def]

/-- Washington's forward rational map $(u, v) \mapsto (X, Y)$ from a quartic curve with basepoint
$(0, q)$ to its associated Weierstrass curve. -/
@[expose] def quarticToWeierstrass (c d q : K) (p : K × K) : K × K :=
  (quarticToWeierstrassX d q p.1 p.2, quarticToWeierstrassY c d q p.1 p.2)

/-- Unfolding definition of `WeierstrassCurve.quarticToWeierstrass`. -/
theorem quarticToWeierstrass_def (c d q : K) (p : K × K) :
    quarticToWeierstrass c d q p =
      (quarticToWeierstrassX d q p.1 p.2, quarticToWeierstrassY c d q p.1 p.2) := rfl

/-- First coordinate of `WeierstrassCurve.quarticToWeierstrass`. -/
@[simp, grind =] theorem quarticToWeierstrass_fst (c d q : K) (p : K × K) :
    (quarticToWeierstrass c d q p).1 = quarticToWeierstrassX d q p.1 p.2 := rfl

/-- Second coordinate of `WeierstrassCurve.quarticToWeierstrass`. -/
@[simp, grind =] theorem quarticToWeierstrass_snd (c d q : K) (p : K × K) :
    (quarticToWeierstrass c d q p).2 = quarticToWeierstrassY c d q p.1 p.2 := rfl

/-- The $u$-coordinate $(2 q (x + c) - d^2 / (2 q)) / y$ of Washington's inverse rational map from
the Weierstrass model to the quartic model. -/
@[expose] def weierstrassToQuarticU (c d q x y : K) : K := (2 * q * (x + c) - d ^ 2 / (2 * q)) / y

/-- Unfolding definition of `WeierstrassCurve.weierstrassToQuarticU`. -/
theorem weierstrassToQuarticU_def (c d q x y : K) :
    weierstrassToQuarticU c d q x y = (2 * q * (x + c) - d ^ 2 / (2 * q)) / y := rfl

/-- Depressed specialization of `WeierstrassCurve.weierstrassToQuarticU` at $c = 0$ and $d = 0$. -/
@[simp, grind =] theorem weierstrassToQuarticU_zero_zero (q x y : K) :
    weierstrassToQuarticU 0 0 q x y = 2 * q * x / y := by
  simp [weierstrassToQuarticU_def]

/-- The $v$-coordinate $-q + u (u x - d) / (2 q)$ of Washington's inverse rational map from the
Weierstrass model to the quartic model, expressed in terms of $x$ and $u$. -/
@[expose] def weierstrassToQuarticV (d q x u : K) : K := -q + u * (u * x - d) / (2 * q)

/-- Unfolding definition of `WeierstrassCurve.weierstrassToQuarticV`. -/
theorem weierstrassToQuarticV_def (d q x u : K) :
    weierstrassToQuarticV d q x u = -q + u * (u * x - d) / (2 * q) := rfl

/-- Depressed specialization of `WeierstrassCurve.weierstrassToQuarticV` at $d = 0$. -/
@[simp, grind =] theorem weierstrassToQuarticV_zero (q x u : K) :
    weierstrassToQuarticV 0 q x u = -q + u ^ 2 * x / (2 * q) := by
  rw [weierstrassToQuarticV_def, sub_zero, ← mul_assoc, ← sq]

/-- Washington's inverse rational map $(x, y) \mapsto (u, v)$ from the associated Weierstrass curve
back to the quartic model. -/
@[expose] def weierstrassToQuartic (c d q : K) (p : K × K) : K × K :=
  let u := weierstrassToQuarticU c d q p.1 p.2
  (u, weierstrassToQuarticV d q p.1 u)

/-- Unfolding definition of `WeierstrassCurve.weierstrassToQuartic`. -/
theorem weierstrassToQuartic_def (c d q : K) (p : K × K) :
    weierstrassToQuartic c d q p =
      (weierstrassToQuarticU c d q p.1 p.2,
        weierstrassToQuarticV d q p.1 (weierstrassToQuarticU c d q p.1 p.2)) := rfl

/-- First coordinate of `WeierstrassCurve.weierstrassToQuartic`. -/
@[simp, grind =] theorem weierstrassToQuartic_fst (c d q : K) (p : K × K) :
    (weierstrassToQuartic c d q p).1 = weierstrassToQuarticU c d q p.1 p.2 := rfl

/-- Second coordinate of `WeierstrassCurve.weierstrassToQuartic`. -/
@[simp, grind =] theorem weierstrassToQuartic_snd (c d q : K) (p : K × K) :
    (weierstrassToQuartic c d q p).2 =
      weierstrassToQuarticV d q p.1 (weierstrassToQuarticU c d q p.1 p.2) := rfl

private lemma two_mul_add_a₂_eq {a b c d q : K} (h2 : (2 : K) ≠ 0) (hq : q ≠ 0) (x : K) :
    2 * q * (x + (quarticWeierstrass a b c d q).a₂) = 2 * q * (x + c) - d ^ 2 / (2 * q) := by
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  rw [quarticWeierstrass_a₂]
  field_simp
  ring1

private lemma four_sq_mul_a₂_eq {a b c d q : K} (h2 : (2 : K) ≠ 0) (hq : q ≠ 0) :
    4 * q ^ 2 * (quarticWeierstrass a b c d q).a₂ = 4 * q ^ 2 * c - d ^ 2 := by
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  rw [quarticWeierstrass_a₂]
  field_simp

/-- Fundamental syzygy relating `quarticToWeierstrassY`, `u`, and `quarticToWeierstrassX` whenever
$2 \neq 0$, $q \neq 0$, and $u \neq 0$. -/
theorem quarticToWeierstrassY_mul_u {c d q u v : K} (h2 : (2 : K) ≠ 0) (hq : q ≠ 0)
    (hu : u ≠ 0) :
    quarticToWeierstrassY c d q u v * u =
      2 * q * (quarticToWeierstrassX d q u v + c) - d ^ 2 / (2 * q) := by
  rw [quarticToWeierstrassX_def, quarticToWeierstrassY_def]
  field_simp
  ring1

/-- Second form of the fundamental syzygy expressing `quarticToWeierstrassY c d q u v * u` in terms
of `(quarticWeierstrass a b c d q).a₂` when $2 \neq 0$, $q \neq 0$, and $u \neq 0$. -/
theorem quarticToWeierstrassY_mul_u_eq_add_a₂ {a b c d q u v : K}
    (h2 : (2 : K) ≠ 0) (hq : q ≠ 0) (hu : u ≠ 0) :
    quarticToWeierstrassY c d q u v * u =
      2 * q * (quarticToWeierstrassX d q u v + (quarticWeierstrass a b c d q).a₂) := by
  rw [quarticToWeierstrassY_mul_u h2 hq hu, two_mul_add_a₂_eq h2 hq]

/-- Forward curve soundness: every solution $(u, v)$ of
$v^2 = a u^4 + b u^3 + c u^2 + d u + q^2$ with $u \neq 0$ (over a field with $2 \neq 0$ and
$q \neq 0$) maps to an affine solution of `quarticWeierstrass a b c d q`. -/
theorem equation_quarticWeierstrass_of_quarticEquation {a b c d q u v : K}
    (h2 : (2 : K) ≠ 0) (hq : q ≠ 0) (hu : u ≠ 0) (h : QuarticEquation a b c d (q ^ 2) u v) :
    (quarticWeierstrass a b c d q).toAffine.Equation
      (quarticToWeierstrassX d q u v) (quarticToWeierstrassY c d q u v) := by
  rw [quarticEquation_iff] at h
  rw [Affine.equation_iff]
  simp only [quarticWeierstrass_a₁, quarticWeierstrass_a₂, quarticWeierstrass_a₃,
    quarticWeierstrass_a₄, quarticWeierstrass_a₆]
  set X := quarticToWeierstrassX d q u v
  set Y := quarticToWeierstrassY c d q u v
  -- Step 1: Express `Y * u` and `2 * q * (v + q)` in terms of `(X, u)`.
  have hYu : Y * u = 2 * q * (X + (c - d ^ 2 / (4 * q ^ 2))) :=
    quarticToWeierstrassY_mul_u_eq_add_a₂ (a := a) (b := b) h2 hq hu
  have hv : 2 * q * (v + q) = u ^ 2 * X - d * u := by
    have hX : X = (2 * q * (v + q) + d * u) / u ^ 2 := rfl
    rw [eq_div_iff (pow_ne_zero 2 hu)] at hX
    linear_combination -hX
  -- Step 2: Eliminate `v` using `h` and cancel `u ^ 2`, then cancel `u` via `hYu`.
  have hquad : (X ^ 2 - 4 * q ^ 2 * a) * u ^ 2 =
      (2 * d * X + 4 * q ^ 2 * b) * u + 4 * q ^ 2 * (X + (c - d ^ 2 / (4 * q ^ 2))) := by
    have hv2 : 4 * q ^ 2 * v ^ 2 = (u ^ 2 * X - d * u - 2 * q ^ 2) ^ 2 := by
      have hv' : 2 * q * v = u ^ 2 * X - d * u - 2 * q ^ 2 := by linear_combination hv
      linear_combination (2 * q * v + (u ^ 2 * X - d * u - 2 * q ^ 2)) * hv'
    have h4q2 : 4 * q ^ 2 * (c - d ^ 2 / (4 * q ^ 2)) = 4 * q ^ 2 * c - d ^ 2 :=
      four_sq_mul_a₂_eq (a := a) (b := b) h2 hq
    apply mul_right_cancel₀ (pow_ne_zero 2 hu)
    linear_combination -hv2 + 4 * q ^ 2 * h - u ^ 2 * h4q2
  have hlin : (X ^ 2 - 4 * q ^ 2 * a) * u = 2 * q * Y + 2 * d * X + 4 * q ^ 2 * b := by
    apply mul_right_cancel₀ hu
    linear_combination hquad - 2 * q * hYu
  -- Step 3: Multiply by `Y` and substitute `hYu` to obtain the cubic Weierstrass equation.
  have hdq : q * (d / q) = d := mul_div_cancel₀ d hq
  apply mul_left_cancel₀ (mul_ne_zero h2 hq)
  linear_combination -Y * hlin + (X ^ 2 - 4 * q ^ 2 * a) * hYu + 2 * X * Y * hdq

/-- Inverse curve soundness: every affine solution $(x, y)$ of `quarticWeierstrass a b c d q` with
$y \neq 0$ (over a field with $2 \neq 0$ and $q \neq 0$) maps to a solution of
$v^2 = a u^4 + b u^3 + c u^2 + d u + q^2$. -/
theorem quarticEquation_of_equation_quarticWeierstrass {a b c d q x y : K}
    (h2 : (2 : K) ≠ 0) (hq : q ≠ 0) (hy : y ≠ 0)
    (h : (quarticWeierstrass a b c d q).toAffine.Equation x y) :
    QuarticEquation a b c d (q ^ 2) (weierstrassToQuarticU c d q x y)
      (weierstrassToQuarticV d q x (weierstrassToQuarticU c d q x y)) := by
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  rw [Affine.equation_iff] at h
  simp only [quarticWeierstrass_a₁, quarticWeierstrass_a₂, quarticWeierstrass_a₃,
    quarticWeierstrass_a₄, quarticWeierstrass_a₆] at h
  set a₂ := c - d ^ 2 / (4 * q ^ 2)
  set u := weierstrassToQuarticU c d q x y
  set v := weierstrassToQuarticV d q x u
  -- Step 1: Relate `y * u` to `x + a₂` and derive `(x ^ 2 - 4 q ^ 2 a) * u`.
  have hyu : y * u = 2 * q * (x + a₂) := by
    have hnum := two_mul_add_a₂_eq (a := a) (b := b) (c := c) (d := d) h2 hq x
    rw [quarticWeierstrass_a₂] at hnum
    dsimp only [u]
    rw [weierstrassToQuarticU_def, ← hnum, mul_div_cancel₀ _ hy]
  have hdq : q * (d / q) = d := mul_div_cancel₀ d hq
  have hlin : (x ^ 2 - 4 * q ^ 2 * a) * u = 2 * q * y + 2 * d * x + 4 * q ^ 2 * b := by
    apply mul_left_cancel₀ hy
    linear_combination (x ^ 2 - 4 * q ^ 2 * a) * hyu - 2 * q * h + 2 * x * y * hdq
  -- Step 2: Clear `2 * q` from `v` and combine `hv2`, `hlin`, `hyu`, and `4 * q ^ 2 * a₂`.
  have hv_eq : 2 * q * (v + q) = u * (u * x - d) := by
    rw [show v = -q + u * (u * x - d) / (2 * q) from rfl]
    field_simp
    ring1
  have ha₂ : 4 * q ^ 2 * a₂ = 4 * q ^ 2 * c - d ^ 2 :=
    four_sq_mul_a₂_eq (a := a) (b := b) h2 hq
  rw [quarticEquation_iff]
  apply mul_left_cancel₀ (mul_ne_zero h4 (pow_ne_zero 2 hq))
  have hv2 : 4 * q ^ 2 * v ^ 2 = (u * (u * x - d) - 2 * q ^ 2) ^ 2 := by
    have hv' : 2 * q * v = u * (u * x - d) - 2 * q ^ 2 := by linear_combination hv_eq
    linear_combination (2 * q * v + (u * (u * x - d) - 2 * q ^ 2)) * hv'
  linear_combination hv2 + u ^ 3 * hlin + 2 * q * u ^ 2 * hyu + u ^ 2 * ha₂

/-- Over every field $K$, the distinguished point $(-a_2, a_1 a_2 - a_3)$ satisfies the affine
Weierstrass equation of `quarticWeierstrass a b c d q`. -/
theorem equation_quarticWeierstrass_neg_a₂ (a b c d q : K) :
    (quarticWeierstrass a b c d q).toAffine.Equation
      (-(quarticWeierstrass a b c d q).a₂)
      ((quarticWeierstrass a b c d q).a₁ * (quarticWeierstrass a b c d q).a₂ -
        (quarticWeierstrass a b c d q).a₃) := by
  rw [Affine.equation_iff]
  simp only [quarticWeierstrass_a₁, quarticWeierstrass_a₂, quarticWeierstrass_a₃,
    quarticWeierstrass_a₄, quarticWeierstrass_a₆]
  ring1

/-- When $2 \neq 0$, $q \neq 0$, and $a_1 a_2 - a_3 \neq 0$, the inverse rational map sends the
special Weierstrass point $(-a_2, a_1 a_2 - a_3)$ to $(0, -q)$. -/
theorem weierstrassToQuartic_neg_a₂ {a b c d q : K} (h2 : (2 : K) ≠ 0) (hq : q ≠ 0)
    (hy : (quarticWeierstrass a b c d q).a₁ * (quarticWeierstrass a b c d q).a₂ -
      (quarticWeierstrass a b c d q).a₃ ≠ 0) :
    weierstrassToQuartic c d q
      (-(quarticWeierstrass a b c d q).a₂,
        (quarticWeierstrass a b c d q).a₁ * (quarticWeierstrass a b c d q).a₂ -
          (quarticWeierstrass a b c d q).a₃) = (0, -q) := by
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  have hu : weierstrassToQuarticU c d q (-(quarticWeierstrass a b c d q).a₂)
      ((quarticWeierstrass a b c d q).a₁ * (quarticWeierstrass a b c d q).a₂ -
        (quarticWeierstrass a b c d q).a₃) = 0 := by
    rw [weierstrassToQuarticU_def, div_eq_iff hy, zero_mul, quarticWeierstrass_a₂]
    field_simp
    ring1
  ext
  · simp only [weierstrassToQuartic_fst, hu]
  · simp only [weierstrassToQuartic_snd, hu, weierstrassToQuarticV_def, zero_mul, zero_div,
      add_zero]

/-- Round-trip identity $\Psi(\Phi(u, v)) = (u, v)$ on the locus where $u \neq 0$ and
`quarticToWeierstrassY c d q u v ≠ 0` (for $2 \neq 0$ and $q \neq 0$). -/
theorem weierstrassToQuartic_quarticToWeierstrass {c d q u v : K} (h2 : (2 : K) ≠ 0)
    (hq : q ≠ 0) (hu : u ≠ 0) (hy : quarticToWeierstrassY c d q u v ≠ 0) :
    weierstrassToQuartic c d q (quarticToWeierstrass c d q (u, v)) = (u, v) := by
  have hu' : weierstrassToQuarticU c d q (quarticToWeierstrassX d q u v)
      (quarticToWeierstrassY c d q u v) = u := by
    rw [weierstrassToQuarticU_def, ← quarticToWeierstrassY_mul_u h2 hq hu,
      mul_div_cancel_left₀ u hy]
  ext
  · simp only [weierstrassToQuartic_fst, quarticToWeierstrass_fst, quarticToWeierstrass_snd, hu']
  · simp only [weierstrassToQuartic_snd, quarticToWeierstrass_fst, quarticToWeierstrass_snd]
    rw [hu', weierstrassToQuarticV_def, quarticToWeierstrassX_def]
    field_simp
    ring1

private lemma weierstrassToQuarticU_ne_zero {a b c d q x y : K} (h2 : (2 : K) ≠ 0) (hq : q ≠ 0)
    (hy : y ≠ 0) (hx : x ≠ -(quarticWeierstrass a b c d q).a₂) :
    weierstrassToQuarticU c d q x y ≠ 0 := by
  have hxa₂ : x + (quarticWeierstrass a b c d q).a₂ ≠ 0 :=
    fun h0 ↦ hx (eq_neg_of_add_eq_zero_left h0)
  rw [weierstrassToQuarticU_def, ← two_mul_add_a₂_eq h2 hq x]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h2 hq) hxa₂) hy

/-- Round-trip identity $\Phi(\Psi(x, y)) = (x, y)$ on the locus where $y \neq 0$ and
$x \neq -a_2$ (for $2 \neq 0$ and $q \neq 0$). -/
theorem quarticToWeierstrass_weierstrassToQuartic {a b c d q x y : K} (h2 : (2 : K) ≠ 0)
    (hq : q ≠ 0) (hy : y ≠ 0) (hx : x ≠ -(quarticWeierstrass a b c d q).a₂) :
    quarticToWeierstrass c d q (weierstrassToQuartic c d q (x, y)) = (x, y) := by
  set u := weierstrassToQuarticU c d q x y
  have hu : u ≠ 0 := weierstrassToQuarticU_ne_zero h2 hq hy hx
  have hX : quarticToWeierstrassX d q u (weierstrassToQuarticV d q x u) = x := by
    rw [quarticToWeierstrassX_def, weierstrassToQuarticV_def]
    field_simp
    ring1
  have hY : quarticToWeierstrassY c d q u (weierstrassToQuarticV d q x u) = y := by
    apply mul_right_cancel₀ hu
    rw [quarticToWeierstrassY_mul_u h2 hq hu, hX]
    have hyu : y * u = 2 * q * (x + c) - d ^ 2 / (2 * q) :=
      mul_div_cancel₀ _ hy
    linear_combination -hyu
  ext
  · simp only [quarticToWeierstrass_fst, weierstrassToQuartic_fst, weierstrassToQuartic_snd]
    exact hX
  · simp only [quarticToWeierstrass_snd, weierstrassToQuartic_fst, weierstrassToQuartic_snd]
    exact hY

private lemma invOn_quarticToWeierstrass {a b c d q : K} (h2 : (2 : K) ≠ 0) (hq : q ≠ 0) :
    Set.InvOn (weierstrassToQuartic c d q) (quarticToWeierstrass c d q)
      {p : K × K | QuarticEquation a b c d (q ^ 2) p.1 p.2 ∧ p.1 ≠ 0 ∧
        quarticToWeierstrassY c d q p.1 p.2 ≠ 0}
      {p : K × K | (quarticWeierstrass a b c d q).toAffine.Equation p.1 p.2 ∧ p.2 ≠ 0 ∧
        p.1 ≠ -(quarticWeierstrass a b c d q).a₂} :=
  ⟨fun _ ⟨_, hu, hy⟩ ↦ weierstrassToQuartic_quarticToWeierstrass h2 hq hu hy,
   fun _ ⟨_, hy, hx⟩ ↦ quarticToWeierstrass_weierstrassToQuartic h2 hq hy hx⟩

private lemma mapsTo_quarticToWeierstrass {a b c d q : K} (h2 : (2 : K) ≠ 0) (hq : q ≠ 0) :
    Set.MapsTo (quarticToWeierstrass c d q)
      {p : K × K | QuarticEquation a b c d (q ^ 2) p.1 p.2 ∧ p.1 ≠ 0 ∧
        quarticToWeierstrassY c d q p.1 p.2 ≠ 0}
      {p : K × K | (quarticWeierstrass a b c d q).toAffine.Equation p.1 p.2 ∧ p.2 ≠ 0 ∧
        p.1 ≠ -(quarticWeierstrass a b c d q).a₂} := by
  rintro ⟨u, v⟩ ⟨heq, hu, hy⟩
  refine ⟨equation_quarticWeierstrass_of_quarticEquation h2 hq hu heq, hy, ?_⟩
  simp only [quarticToWeierstrass_fst]
  intro hX
  have hYu := quarticToWeierstrassY_mul_u_eq_add_a₂ (a := a) (b := b) (c := c) (d := d) (v := v)
    h2 hq hu
  rw [hX, neg_add_cancel, mul_zero] at hYu
  exact mul_ne_zero hy hu hYu

private lemma mapsTo_weierstrassToQuartic {a b c d q : K} (h2 : (2 : K) ≠ 0) (hq : q ≠ 0) :
    Set.MapsTo (weierstrassToQuartic c d q)
      {p : K × K | (quarticWeierstrass a b c d q).toAffine.Equation p.1 p.2 ∧ p.2 ≠ 0 ∧
        p.1 ≠ -(quarticWeierstrass a b c d q).a₂}
      {p : K × K | QuarticEquation a b c d (q ^ 2) p.1 p.2 ∧ p.1 ≠ 0 ∧
        quarticToWeierstrassY c d q p.1 p.2 ≠ 0} := by
  rintro ⟨x, y⟩ ⟨heq, hy, hx⟩
  have hu : weierstrassToQuarticU c d q x y ≠ 0 :=
    weierstrassToQuarticU_ne_zero h2 hq hy hx
  have hrt := quarticToWeierstrass_weierstrassToQuartic h2 hq hy hx
  have hy' : quarticToWeierstrassY c d q (weierstrassToQuartic c d q (x, y)).1
      (weierstrassToQuartic c d q (x, y)).2 = y := by
    simpa only [quarticToWeierstrass_snd] using congrArg Prod.snd hrt
  exact ⟨quarticEquation_of_equation_quarticWeierstrass h2 hq hy heq, hu, hy'.symm ▸ hy⟩

/-- Washington's forward rational map restricts to a bijection between the regular quartic locus
($u \neq 0$ and $Y(u, v) \neq 0$) and the regular Weierstrass locus ($y \neq 0$ and
$x \neq -a_2$). -/
theorem bijOn_quarticToWeierstrass {a b c d q : K} (h2 : (2 : K) ≠ 0) (hq : q ≠ 0) :
    Set.BijOn (quarticToWeierstrass c d q)
      {p : K × K | QuarticEquation a b c d (q ^ 2) p.1 p.2 ∧ p.1 ≠ 0 ∧
        quarticToWeierstrassY c d q p.1 p.2 ≠ 0}
      {p : K × K | (quarticWeierstrass a b c d q).toAffine.Equation p.1 p.2 ∧ p.2 ≠ 0 ∧
        p.1 ≠ -(quarticWeierstrass a b c d q).a₂} :=
  (invOn_quarticToWeierstrass h2 hq).bijOn
    (mapsTo_quarticToWeierstrass h2 hq) (mapsTo_weierstrassToQuartic h2 hq)

/-- Washington's inverse rational map restricts to a bijection between the regular Weierstrass
locus ($y \neq 0$ and $x \neq -a_2$) and the regular quartic locus ($u \neq 0$ and
$Y(u, v) \neq 0$). -/
theorem bijOn_weierstrassToQuartic {a b c d q : K} (h2 : (2 : K) ≠ 0) (hq : q ≠ 0) :
    Set.BijOn (weierstrassToQuartic c d q)
      {p : K × K | (quarticWeierstrass a b c d q).toAffine.Equation p.1 p.2 ∧ p.2 ≠ 0 ∧
        p.1 ≠ -(quarticWeierstrass a b c d q).a₂}
      {p : K × K | QuarticEquation a b c d (q ^ 2) p.1 p.2 ∧ p.1 ≠ 0 ∧
        quarticToWeierstrassY c d q p.1 p.2 ≠ 0} :=
  (invOn_quarticToWeierstrass h2 hq).symm.bijOn
    (mapsTo_weierstrassToQuartic h2 hq) (mapsTo_quarticToWeierstrass h2 hq)

end BirationalMaps

/-! ### Rational-point infinitude and Mordell–Weil rank criteria -/

section Infinitude

variable {K : Type*} [Field K]

private lemma quarticDisc_sq_quadratic (r₂ r₁ r₀ : K) :
    Polynomial.quarticDisc (r₂ ^ 2) (2 * r₂ * r₁) (2 * r₂ * r₀ + r₁ ^ 2)
      (2 * r₁ * r₀) (r₀ ^ 2) = 0 := by
  rw [Polynomial.quarticDisc_def]; ring1

private lemma finite_setOf_isRoot {P : Polynomial K} (hP : P ≠ 0) :
    {x : K | P.IsRoot x}.Finite := by
  classical
  refine P.roots.toFinset.finite_toSet.subset fun x hx ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
  exact hx

private lemma finite_quartic_exceptional_zero (a b c d q : K) :
    {p : K × K | QuarticEquation a b c d (q ^ 2) p.1 p.2 ∧ p.1 = 0}.Finite := by
  refine (({(0, q), (0, -q)} : Set (K × K)).toFinite).subset ?_
  rintro ⟨u, v⟩ ⟨heq, rfl⟩
  rw [quarticEquation_iff] at heq
  have hv : v = q ∨ v = -q := by
    refine sq_eq_sq_iff_eq_or_eq_neg.mp ?_
    simpa [zero_pow] using heq
  rcases hv with rfl | rfl <;> simp

private lemma finite_quartic_exceptional_Y_zero {a b c d q : K}
    (h2 : (2 : K) ≠ 0) (hq : q ≠ 0) (hΔ : Polynomial.quarticDisc a b c d (q ^ 2) ≠ 0) :
    {p : K × K | QuarticEquation a b c d (q ^ 2) p.1 p.2 ∧ p.1 ≠ 0 ∧
      quarticToWeierstrassY c d q p.1 p.2 = 0}.Finite := by
  have h4 : (4 : K) ≠ 0 := four_ne_zero h2
  have h8 : (8 : K) ≠ 0 := eight_ne_zero h2
  set r₂ : K := d ^ 2 / (8 * q ^ 3) - c / (2 * q)
  set r₁ : K := -d / (2 * q)
  set r₀ : K := -q
  let Q : Polynomial K :=
    Polynomial.C r₂ * Polynomial.X ^ 2 + Polynomial.C r₁ * Polynomial.X + Polynomial.C r₀
  let P : Polynomial K := Q ^ 2 - Polynomial.quarticPoly a b c d (q ^ 2)
  -- Step 1: Show `P ≠ 0` by contradiction against `hΔ ≠ 0`, since `Q ^ 2` has zero discriminant.
  have hQ_sq : Q ^ 2 = Polynomial.quarticPoly (r₂ ^ 2) (2 * r₂ * r₁)
      (2 * r₂ * r₀ + r₁ ^ 2) (2 * r₁ * r₀) (r₀ ^ 2) := by
    simp only [Q, Polynomial.quarticPoly_def, Polynomial.C_add, Polynomial.C_mul,
      Polynomial.C_pow, map_ofNat]
    ring1
  have hP_ne : P ≠ 0 := by
    intro hP0
    have heq_poly : Polynomial.quarticPoly a b c d (q ^ 2) = Q ^ 2 :=
      (sub_eq_zero.mp hP0).symm
    have hd := congrArg Polynomial.quarticPolyDisc heq_poly
    rw [Polynomial.quarticPolyDisc_quarticPoly, hQ_sq,
      Polynomial.quarticPolyDisc_quarticPoly, quarticDisc_sq_quadratic] at hd
    exact hΔ hd
  -- Step 2: Map each exceptional point `(u, v)` to `u` as a root of `P` with `v = Q.eval u`.
  refine ((finite_setOf_isRoot hP_ne).image (fun u ↦ (u, Q.eval u))).subset ?_
  rintro ⟨u, v⟩ ⟨heq, hu, hy0⟩
  rw [quarticToWeierstrassY_def, div_eq_zero_iff] at hy0
  have hnum0 : 4 * q ^ 2 * (v + q) + 2 * q * (d * u + c * u ^ 2) -
      d ^ 2 * u ^ 2 / (2 * q) = 0 := hy0.resolve_right (pow_ne_zero 3 hu)
  have h4q2 : 4 * q ^ 2 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 2 hq)
  have hv_eq : v = r₂ * u ^ 2 + r₁ * u + r₀ := by
    apply mul_left_cancel₀ h4q2
    simp only [r₂, r₁, r₀]
    have hclear : 4 * q ^ 2 * (d ^ 2 / (8 * q ^ 3) - c / (2 * q)) * u ^ 2 +
        4 * q ^ 2 * (-d / (2 * q)) * u + 4 * q ^ 2 * (-q) =
        -4 * q ^ 2 * q - 2 * q * (d * u + c * u ^ 2) + d ^ 2 * u ^ 2 / (2 * q) := by
      field_simp; ring1
    linear_combination hnum0 - hclear
  have hQ_eval : Q.eval u = v := by
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, hv_eq]
  refine ⟨u, ?_, Prod.ext rfl hQ_eval⟩
  rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
  simp only [P, Polynomial.quarticPoly_def, Polynomial.eval_sub, Polynomial.eval_pow, hQ_eval,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [quarticEquation_iff] at heq
  linear_combination heq

private lemma finite_quartic_exceptional {a b c d q : K}
    (h2 : (2 : K) ≠ 0) (hq : q ≠ 0) (hΔ : Polynomial.quarticDisc a b c d (q ^ 2) ≠ 0) :
    {p : K × K | QuarticEquation a b c d (q ^ 2) p.1 p.2 ∧
      (p.1 = 0 ∨ quarticToWeierstrassY c d q p.1 p.2 = 0)}.Finite := by
  refine ((finite_quartic_exceptional_zero a b c d q).union
    (finite_quartic_exceptional_Y_zero h2 hq hΔ)).subset ?_
  rintro ⟨u, v⟩ ⟨heq, hcond⟩
  by_cases hu : u = 0
  · exact Or.inl ⟨heq, hu⟩
  · exact Or.inr ⟨heq, hu, hcond.resolve_left hu⟩

private lemma finite_weierstrass_exceptional (a b c d q : K) :
    let W := quarticWeierstrass a b c d q
    {p : K × K | W.toAffine.Equation p.1 p.2 ∧ (p.2 = 0 ∨ p.1 = -W.a₂)}.Finite := by
  intro W
  let f : Polynomial K := Polynomial.X ^ 3 + Polynomial.C W.a₂ * Polynomial.X ^ 2 +
    Polynomial.C W.a₄ * Polynomial.X + Polynomial.C W.a₆
  have hf_monic : f.Monic := by
    have hf_cubic : (Cubic.toPoly ⟨1, W.a₂, W.a₄, W.a₆⟩ : Polynomial K) = f := by
      simp [Cubic.toPoly, f]
    exact hf_cubic ▸ Cubic.monic_of_a_eq_one'
  -- Step 1: Bound the `y = 0` slice by the roots of the monic cubic `f`.
  have hC₀ : {p : K × K | W.toAffine.Equation p.1 p.2 ∧ p.2 = 0}.Finite := by
    refine ((finite_setOf_isRoot hf_monic.ne_zero).image (fun x ↦ (x, (0 : K)))).subset ?_
    rintro ⟨x, y⟩ ⟨heq, rfl⟩
    refine ⟨x, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
    rw [Affine.equation_iff] at heq
    simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    linear_combination -heq
  -- Step 2: Bound the `x = -W.a₂` fiber to `{(-W.a₂, 0), (-W.a₂, W.a₁ * W.a₂ - W.a₃)}`.
  have hC₁ : {p : K × K | W.toAffine.Equation p.1 p.2 ∧ p.1 = -W.a₂}.Finite := by
    refine (({(-W.a₂, 0), (-W.a₂, W.a₁ * W.a₂ - W.a₃)} : Set (K × K)).toFinite).subset ?_
    rintro ⟨x, y⟩ ⟨heq, rfl⟩
    rw [Affine.equation_iff] at heq
    have hprod : y * (y - (W.a₁ * W.a₂ - W.a₃)) = 0 := by
      have ha₆ : W.a₆ = W.a₂ * W.a₄ := rfl
      linear_combination heq + ha₆
    rcases mul_eq_zero.mp hprod with rfl | hy
    · simp
    · rw [sub_eq_zero.mp hy]; simp
  refine (hC₀.union hC₁).subset ?_
  rintro ⟨x, y⟩ ⟨heq, h0 | h1⟩
  · exact Or.inl ⟨heq, h0⟩
  · exact Or.inr ⟨heq, h1⟩

private lemma infinite_iff_infinite_sep {α : Type*} {P R : α → Prop}
    (hfin : {x : α | P x ∧ ¬R x}.Finite) :
    {x : α | P x}.Infinite ↔ {x : α | P x ∧ R x}.Infinite := by
  refine ⟨fun hinf ↦ ?_, fun hinf ↦ hinf.mono fun _ h ↦ And.left h⟩
  have hsub : {x : α | P x} ⊆ {x : α | P x ∧ R x} ∪ {x : α | P x ∧ ¬R x} := by
    intro x hx
    by_cases hR : R x
    · exact Or.inl ⟨hx, hR⟩
    · exact Or.inr ⟨hx, hR⟩
  exact (Set.infinite_union.mp (hinf.mono hsub)).resolve_right hfin.not_infinite

/-- Over a field $K$ with $2 \neq 0$ and $q \neq 0$, when `quarticWeierstrass a b c d q` is
elliptic, the quartic locus $v^2 = a u^4 + b u^3 + c u^2 + d u + q^2$ has infinitely many
$K$-rational solutions if and only if the group of $K$-rational points of
`quarticWeierstrass a b c d q` is infinite. -/
theorem infinite_quarticEquation_iff_infinite_point {a b c d q : K}
    [(quarticWeierstrass a b c d q).IsElliptic] (h2 : (2 : K) ≠ 0) (hq : q ≠ 0) :
    {p : K × K | QuarticEquation a b c d (q ^ 2) p.1 p.2}.Infinite ↔
      Infinite (quarticWeierstrass a b c d q).toAffine.Point := by
  set W := quarticWeierstrass a b c d q
  have hΔ : Polynomial.quarticDisc a b c d (q ^ 2) ≠ 0 :=
    (isElliptic_quarticWeierstrass_iff h2 hq).mp ‹_›
  -- Step 1: Reduce `Infinite W.toAffine.Point` to the affine Weierstrass equation locus.
  have hpt_iff : Infinite W.toAffine.Point ↔ {p : K × K | W.toAffine.Equation p.1 p.2}.Infinite :=
    W.toAffine.pointEquiv.infinite_iff.trans <|
      (Option.infinite_iff (α := {xy : K × K // W.toAffine.Equation xy.1 xy.2})).trans
        (Set.infinite_coe_iff (s := {p : K × K | W.toAffine.Equation p.1 p.2}))
  rw [hpt_iff]
  -- Step 2: Equate both affine loci with their regular loci via finiteness of exceptional points.
  set Uq : Set (K × K) := {p : K × K | QuarticEquation a b c d (q ^ 2) p.1 p.2 ∧ p.1 ≠ 0 ∧
    quarticToWeierstrassY c d q p.1 p.2 ≠ 0}
  set Uw : Set (K × K) := {p : K × K | W.toAffine.Equation p.1 p.2 ∧ p.2 ≠ 0 ∧ p.1 ≠ -W.a₂}
  have hU_iff : Uq.Infinite ↔ Uw.Infinite := by
    simp only [← Set.infinite_coe_iff]
    exact (bijOn_quarticToWeierstrass (a := a) (b := b) (c := c) (d := d) h2 hq).equiv.infinite_iff
  have hUq_iff : {p : K × K | QuarticEquation a b c d (q ^ 2) p.1 p.2}.Infinite ↔ Uq.Infinite := by
    have hfin : {p : K × K | QuarticEquation a b c d (q ^ 2) p.1 p.2 ∧
        ¬(p.1 ≠ 0 ∧ quarticToWeierstrassY c d q p.1 p.2 ≠ 0)}.Finite := by
      simpa only [not_and_or, not_ne_iff] using finite_quartic_exceptional h2 hq hΔ
    exact infinite_iff_infinite_sep hfin
  have hUw_iff : {p : K × K | W.toAffine.Equation p.1 p.2}.Infinite ↔ Uw.Infinite := by
    have hfin : {p : K × K | W.toAffine.Equation p.1 p.2 ∧ ¬(p.2 ≠ 0 ∧ p.1 ≠ -W.a₂)}.Finite := by
      simpa only [not_and_or, not_ne_iff] using finite_weierstrass_exceptional a b c d q
    exact infinite_iff_infinite_sep hfin
  exact hUq_iff.trans (hU_iff.trans hUw_iff.symm)

end Infinitude

section NumberFieldRank

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

/-- Over a number field $K$, an elliptic Weierstrass curve $W$ has infinitely many $K$-rational
points if and only if its Mordell–Weil $\mathbb{Z}$-rank is strictly positive. -/
theorem infinite_point_iff_finrank_pos_numberField (W : WeierstrassCurve K) [W.IsElliptic] :
    Infinite W.toAffine.Point ↔ 0 < Module.finrank ℤ W.toAffine.Point := by
  rw [← not_finite_iff_infinite, Nat.pos_iff_ne_zero, ne_eq,
    Module.finrank_eq_zero_iff_isTorsion]
  refine not_congr ⟨fun hfin ↦ ?_, fun htor ↦ Module.finite_of_fg_torsion W.toAffine.Point htor⟩
  exact isAddTorsion_iff_isTorsion_int.mp isAddTorsion_of_finite

/-- Over a number field $K$ with $q \neq 0$, when `quarticWeierstrass a b c d q` is elliptic, the
quartic curve $v^2 = a u^4 + b u^3 + c u^2 + d u + q^2$ has infinitely many $K$-rational solutions
if and only if the Mordell–Weil rank of `quarticWeierstrass a b c d q` is strictly positive. -/
theorem infinite_quarticEquation_iff_finrank_pos {a b c d q : K}
    [(quarticWeierstrass a b c d q).IsElliptic] (hq : q ≠ 0) :
    {p : K × K | QuarticEquation a b c d (q ^ 2) p.1 p.2}.Infinite ↔
      0 < Module.finrank ℤ (quarticWeierstrass a b c d q).toAffine.Point :=
  (infinite_quarticEquation_iff_infinite_point two_ne_zero hq).trans
    (infinite_point_iff_finrank_pos_numberField (quarticWeierstrass a b c d q))

/-- Over a number field $K$, given any $K$-rational basepoint $(u_0, v_0)$ on
$v^2 = a u^4 + b u^3 + c u^2 + d u + e$ with $v_0 \neq 0$ and nonvanishing quartic discriminant
`Polynomial.quarticDisc a b c d e ≠ 0`, the quartic has infinitely many $K$-rational solutions if
and only if its shifted Weierstrass model has strictly positive Mordell–Weil rank. -/
theorem infinite_quarticEquation_iff_finrank_pos_shift {a b c d e u₀ v₀ : K}
    (h₀ : QuarticEquation a b c d e u₀ v₀) (hv₀ : v₀ ≠ 0)
    (hΔ : Polynomial.quarticDisc a b c d e ≠ 0) :
    {p : K × K | QuarticEquation a b c d e p.1 p.2}.Infinite ↔
      0 < Module.finrank ℤ (quarticWeierstrass a (quarticShiftB a b u₀)
        (quarticShiftC a b c u₀) (quarticShiftD a b c d u₀) v₀).toAffine.Point := by
  -- Step 1: Establish ellipticity of the shifted model and build the translation bijection.
  have : (quarticWeierstrass a (quarticShiftB a b u₀) (quarticShiftC a b c u₀)
      (quarticShiftD a b c d u₀) v₀).IsElliptic :=
    (isElliptic_quarticWeierstrass_shift_iff h₀ two_ne_zero hv₀).mpr hΔ
  have hshift_bij : Set.BijOn (fun p : K × K ↦ (p.1 + u₀, p.2))
      {p : K × K | QuarticEquation a (quarticShiftB a b u₀) (quarticShiftC a b c u₀)
        (quarticShiftD a b c d u₀) (v₀ ^ 2) p.1 p.2}
      {p : K × K | QuarticEquation a b c d e p.1 p.2} := by
    refine Set.InvOn.bijOn (f' := fun p : K × K ↦ (p.1 - u₀, p.2))
      ⟨fun ⟨T, _⟩ _ ↦ Prod.ext (add_sub_cancel_right T u₀) rfl,
       fun ⟨u, _⟩ _ ↦ Prod.ext (sub_add_cancel u u₀) rfl⟩
      (fun p hp ↦ (quarticEquation_add_iff h₀ p.1 p.2).mpr hp)
      (fun p hp ↦ ?_)
    have hp' : QuarticEquation a b c d e (p.1 - u₀ + u₀) p.2 := by
      have hmem : QuarticEquation a b c d e p.1 p.2 := hp
      rwa [sub_add_cancel]
    exact (quarticEquation_add_iff h₀ (p.1 - u₀) p.2).mp hp'
  -- Step 2: Transfer infinitude across the translation and apply the rank criterion at `(0, v₀)`.
  have hshift_inf :
      {p : K × K | QuarticEquation a b c d e p.1 p.2}.Infinite ↔
        {p : K × K | QuarticEquation a (quarticShiftB a b u₀) (quarticShiftC a b c u₀)
          (quarticShiftD a b c d u₀) (v₀ ^ 2) p.1 p.2}.Infinite := by
    simp only [← Set.infinite_coe_iff]
    exact hshift_bij.equiv.symm.infinite_iff
  exact hshift_inf.trans (infinite_quarticEquation_iff_finrank_pos hv₀)

end NumberFieldRank

/-! ### Concrete elliptic and singular benchmarks -/

section Benchmarks

/-- Explicit short Weierstrass form $Y^2 = X^3 + \frac{49}{3} X$ of Washington's Weierstrass model
over $\mathbb{Q}$ for $v^2 = -\frac{1}{12} u^4 + 49$ ($a = -1/12$, $b = c = d = 0$, $q = 7$). -/
theorem quarticWeierstrass_neg_one_twelfth_seven :
    quarticWeierstrass (-1 / 12 : ℚ) 0 0 0 7 = ⟨0, 0, 0, 49 / 3, 0⟩ := by
  rw [quarticWeierstrass_depressed]
  ext <;> norm_num

/-- Positive ellipticity benchmark over $\mathbb{Q}$: `quarticWeierstrass (-1 / 12) 0 0 0 7` is
elliptic. -/
theorem isElliptic_quarticWeierstrass_neg_one_twelfth_seven :
    (quarticWeierstrass (-1 / 12 : ℚ) 0 0 0 7).IsElliptic :=
  isElliptic_quarticWeierstrass_depressed (by norm_num) (by norm_num) (by norm_num)

/-- Over every field $K$, the Weierstrass model associated to the reducible quartic
$v^2 = (u^2 - 1)^2 = u^4 - 2 u^2 + 1$ ($a = 1$, $b = 0$, $c = -2$, $d = 0$, $q = 1$) has vanishing
discriminant. -/
theorem Δ_quarticWeierstrass_sq_u_sq_sub_one (K : Type*) [Field K] :
    (quarticWeierstrass (1 : K) 0 (-2) 0 1).Δ = 0 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, quarticWeierstrass_a₁, quarticWeierstrass_a₂, quarticWeierstrass_a₃,
    quarticWeierstrass_a₄, quarticWeierstrass_a₆]
  norm_num

/-- Negative ellipticity benchmark: over every field $K$, the Weierstrass model associated to
$v^2 = (u^2 - 1)^2$ ($a = 1$, $b = 0$, $c = -2$, $d = 0$, $q = 1$) is not elliptic. -/
theorem not_isElliptic_quarticWeierstrass_sq_u_sq_sub_one (K : Type*) [Field K] :
    ¬ (quarticWeierstrass (1 : K) 0 (-2) 0 1).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, Δ_quarticWeierstrass_sq_u_sq_sub_one]
  exact not_isUnit_zero

/-- Over every field $K$, every point $(t, t^2 - 1)$ on the reducible branch of
$v^2 = (u^2 - 1)^2$ ($c = -2$, $d = 0$, $q = 1$) maps to $Y_{-2, 0, 1}(t, t^2 - 1) = 0$. -/
@[simp, grind =]
theorem quarticToWeierstrassY_sq_u_sq_sub_one {K : Type*} [Field K] (t : K) :
    quarticToWeierstrassY (-2 : K) 0 1 t (t ^ 2 - 1) = 0 := by
  rw [quarticToWeierstrassY_def]
  have hnum : 4 * (1 : K) ^ 2 * (t ^ 2 - 1 + 1) + 2 * 1 * (0 * t + (-2) * t ^ 2) -
      0 ^ 2 * t ^ 2 / (2 * 1) = 0 := by ring1
  rw [hnum, zero_div]

/-- Hypothesis-sharpness witness over $\mathbb{Q}$: the singular reducible quartic
$v^2 = u^4 - 2 u^2 + 1$ contains infinitely many rational points $(t, t^2 - 1)$ on all of which
$Y_{-2, 0, 1}(u, v) = 0$. -/
theorem infinite_quarticEquation_and_y_eq_zero_sq_u_sq_sub_one_rat :
    {p : ℚ × ℚ | QuarticEquation 1 0 (-2) 0 (1 ^ 2) p.1 p.2 ∧
      quarticToWeierstrassY (-2) 0 1 p.1 p.2 = 0}.Infinite := by
  refine (Set.infinite_univ.image (f := fun t : ℚ ↦ (t, t ^ 2 - 1))
    (fun _ _ _ _ h ↦ congrArg Prod.fst h)).mono ?_
  rintro _ ⟨t, -, rfl⟩
  refine ⟨?_, quarticToWeierstrassY_sq_u_sq_sub_one t⟩
  rw [quarticEquation_iff]
  ring1

/-- Hypothesis-sharpness witness over $\mathbb{Q}$: the singular reducible quartic
$v^2 = u^4 - 2 u^2 + 1$ has infinitely many rational solutions $(t, t^2 - 1)$ despite
`quarticWeierstrass 1 0 (-2) 0 1` failing to be elliptic. -/
theorem infinite_quarticEquation_sq_u_sq_sub_one_rat :
    {p : ℚ × ℚ | QuarticEquation 1 0 (-2) 0 (1 ^ 2) p.1 p.2}.Infinite := by
  refine infinite_quarticEquation_and_y_eq_zero_sq_u_sq_sub_one_rat.mono ?_
  rintro _ ⟨h, -⟩
  exact h

end Benchmarks

end WeierstrassCurve
