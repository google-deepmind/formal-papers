module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

import PaperLib.NumberTheory.EulerBrick.PythagoreanProduct

/-!
# The Congruent-Number Elliptic Curve, Point Duplication, and Koblitz's Correspondence

For an element $N$ of a commutative ring $R$, the congruent-number Weierstrass curve is the short
Weierstrass model
$$E_N : y^2 = x^3 - N^2 x,$$
realized as
`PaperLib.WeierstrassCurve.congruentCurve R N := WeierstrassCurve.shortCurve (-(N ^ 2)) 0`.
This module develops the arithmetic and group-law infrastructure for $E_N$:

1. **Short Weierstrass model, discriminant, and nonsingularity**: coefficient, ring-map, and
   base-change simplifications, short normal form instance, affine equation equivalence
   $y^2 = x^3 - N^2 x$, discriminant $\Delta(E_N) = 64 N^6$, ellipticity over fields with
   $2 \neq 0$ and $N \neq 0$ (including a characteristic-zero `[NeZero N]` instance), and
   equivalence between nonsingularity and the affine curve equation.
2. **Exact $2$-torsion classification on $E_N(K)$**: for a nonsingular affine point $P = (x, y)$
   over a field of characteristic different from $2$, $2 \cdot P = 0 \iff y = 0$; solutions with
   $y = 0$ satisfy $x \in \{0, N, -N\}$; and $2 \cdot P \neq 0$ holds if and only if $P$ is an
   affine point $(x, y)$ with $y \neq 0$.
3. **Point duplication and rational-square identities**: for $(x, y)$ on $E_N(K)$ with $2 \neq 0$
   and $y \neq 0$, the duplicated abscissa $x(2 P) = -2 x + ((3 x^2 - N^2) / (2 y))^2$ equals the
   square $((x^2 + N^2) / (2 y))^2$, while $x(2 P) \pm N = ((x^2 \pm 2 N x - N^2) / (2 y))^2$,
   together with the projective representative `Point.xRep` of $2 \cdot P$ and cleared integer
   fraction duplication formulas (`congruentDupNum`, `congruentDupTau`, `congruentDupDen`).
4. **Koblitz's correspondence between rational right triangles of area $N$ and non-$2$-torsion
   rational points on $E_N(\mathbb{Q})$**: for $N \in \mathbb{N}$ with $N > 0$, non-vanishing of
   $x^2 \pm 2 N x - N^2$ on $\mathbb{Q}$ (via $\neg\,\mathrm{IsSquare}(2 : \mathbb{Q})$), positivity
   of $x(2 P) \pm N$, explicit rational side maps (`congruentPointAlpha`, `congruentPointBeta`,
   `congruentPointGamma`) with real square-root representations $\sqrt{x' + N} \mp \sqrt{x' - N}$,
   explicit inverse point maps (`congruentTrianglePointX`, `congruentTrianglePointY`) recovering
   $\min(\alpha, \beta)$, $\max(\alpha, \beta)$, and $\gamma$, the bidirectional existence
   equivalence `exists_rightTriangle_iff_exists_point_two_nsmul_ne_zero`, the $N = 5$ witness
   $(-4, 6) \mapsto (3/2, 20/3, 41/6)$, and failure of ellipticity at $N = 0$.

## Main declarations

* `PaperLib.WeierstrassCurve.congruentCurve`,
  `PaperLib.WeierstrassCurve.instIsShortNFCongruentCurve`,
  `PaperLib.WeierstrassCurve.congruentCurve_equation_iff`,
  `PaperLib.WeierstrassCurve.congruentCurve_Δ`,
  `PaperLib.WeierstrassCurve.isElliptic_congruentCurve`,
  `PaperLib.WeierstrassCurve.instIsEllipticCongruentCurveOfCharZero`,
  `PaperLib.WeierstrassCurve.congruentCurve_nonsingular_iff`.
* `PaperLib.WeierstrassCurve.two_nsmul_congruentCurve_some_eq_zero_iff`,
  `PaperLib.WeierstrassCurve.congruentCurve_equation_y_eq_zero_iff`,
  `PaperLib.WeierstrassCurve.congruentCurve_nonsingular_y_eq_zero_iff`,
  `PaperLib.WeierstrassCurve.two_nsmul_congruentCurve_ne_zero_iff`.
* `PaperLib.WeierstrassCurve.congruentCurve_dblX_eq_sq`,
  `PaperLib.WeierstrassCurve.congruentCurve_dblX_add_eq_sq`,
  `PaperLib.WeierstrassCurve.congruentCurve_dblX_sub_eq_sq`,
  `PaperLib.WeierstrassCurve.xRep_two_nsmul_congruentCurve_some`,
  `PaperLib.WeierstrassCurve.exists_two_nsmul_congruentCurve_some_eq`,
  `PaperLib.WeierstrassCurve.congruentDupNum`, `PaperLib.WeierstrassCurve.congruentDupTau`,
  `PaperLib.WeierstrassCurve.congruentDupDen`, `PaperLib.WeierstrassCurve.congruentDupNum_eq_sq`,
  `PaperLib.WeierstrassCurve.congruentDup_div_eq`,
  `PaperLib.WeierstrassCurve.congruentDupNum_add_eq_sq`,
  `PaperLib.WeierstrassCurve.congruentDupNum_sub_eq_sq`.
* `PaperLib.WeierstrassCurve.congruentPointAlpha`, `PaperLib.WeierstrassCurve.congruentPointBeta`,
  `PaperLib.WeierstrassCurve.congruentPointGamma`,
  `PaperLib.WeierstrassCurve.congruentTrianglePointX`,
  `PaperLib.WeierstrassCurve.congruentTrianglePointY`,
  `PaperLib.WeierstrassCurve.congruentTrianglePoint_spec`,
  `PaperLib.WeierstrassCurve.exists_rightTriangle_iff_exists_point_two_nsmul_ne_zero`.

## References

* N. Koblitz, *Introduction to Elliptic Curves and Modular Forms*, 2nd ed., Graduate Texts in
  Mathematics, vol. 97, Springer, New York, 1993. DOI: 10.1007/978-1-4612-0909-6,
  ISBN: 978-1-4612-6942-7.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, Graduate Texts in Mathematics, vol. 106,
  Springer, New York, 1986. DOI: 10.1007/978-1-4757-1920-8.
* J. B. Tunnell, *A classical Diophantine problem and modular forms of weight 3/2*,
  Inventiones Mathematicae 72 (1983), no. 2, 323–334. DOI: 10.1007/BF01389327.
* David Goldberg, *Triangle Sides for Congruent Numbers less than 10,000*, arXiv:2106.07373
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.WeierstrassCurve

open _root_.WeierstrassCurve

/-! ### 1. The Congruent-Number Weierstrass Curve $E_N : y^2 = x^3 - N^2 x$ -/

/-- The congruent-number Weierstrass curve $E_N : y^2 = x^3 - N^2 x$ over a commutative ring `R`,
defined in short Weierstrass form as `WeierstrassCurve.shortCurve (-(N ^ 2)) 0`. -/
def congruentCurve (R : Type*) [CommRing R] (N : R) : WeierstrassCurve R :=
  shortCurve (-(N ^ 2)) 0

/-- Defining formula for `PaperLib.WeierstrassCurve.congruentCurve` in terms of
`WeierstrassCurve.shortCurve`. -/
theorem congruentCurve_def (R : Type*) [CommRing R] (N : R) :
    congruentCurve R N = shortCurve (-(N ^ 2)) 0 := by
  rfl

section RingModel

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `PaperLib.WeierstrassCurve.congruentCurve R N` is in short Weierstrass normal form. -/
instance instIsShortNFCongruentCurve (N : R) : (congruentCurve R N).IsShortNF := by
  rw [congruentCurve_def]
  infer_instance

/-- The `a₁` coefficient of `PaperLib.WeierstrassCurve.congruentCurve R N` vanishes. -/
@[simp high, grind =]
theorem congruentCurve_a₁ (N : R) : (congruentCurve R N).a₁ = 0 := by
  rw [congruentCurve_def, shortCurve_a₁]

/-- The `a₂` coefficient of `PaperLib.WeierstrassCurve.congruentCurve R N` vanishes. -/
@[simp high, grind =]
theorem congruentCurve_a₂ (N : R) : (congruentCurve R N).a₂ = 0 := by
  rw [congruentCurve_def, shortCurve_a₂]

/-- The `a₃` coefficient of `PaperLib.WeierstrassCurve.congruentCurve R N` vanishes. -/
@[simp high, grind =]
theorem congruentCurve_a₃ (N : R) : (congruentCurve R N).a₃ = 0 := by
  rw [congruentCurve_def, shortCurve_a₃]

/-- The `a₄` coefficient of `PaperLib.WeierstrassCurve.congruentCurve R N` is `-N ^ 2`. -/
@[simp, grind =]
theorem congruentCurve_a₄ (N : R) : (congruentCurve R N).a₄ = -(N ^ 2) := by
  rw [congruentCurve_def, shortCurve_a₄]

/-- The `a₆` coefficient of `PaperLib.WeierstrassCurve.congruentCurve R N` vanishes. -/
@[simp, grind =]
theorem congruentCurve_a₆ (N : R) : (congruentCurve R N).a₆ = 0 := by
  rw [congruentCurve_def, shortCurve_a₆]

/-- Mapping `PaperLib.WeierstrassCurve.congruentCurve R N` along a ring homomorphism `f : R →+* S`
yields `PaperLib.WeierstrassCurve.congruentCurve S (f N)`. -/
@[simp, grind =]
theorem map_congruentCurve (f : R →+* S) (N : R) :
    (congruentCurve R N).map f = congruentCurve S (f N) := by
  rw [congruentCurve_def, map_shortCurve, map_neg, map_pow, map_zero, ← congruentCurve_def]

/-- Base-changing `PaperLib.WeierstrassCurve.congruentCurve R N` to an `R`-algebra `S` yields
`PaperLib.WeierstrassCurve.congruentCurve S (algebraMap R S N)`. -/
@[simp, grind =]
theorem baseChange_congruentCurve [Algebra R S] (N : R) :
    (congruentCurve R N).baseChange S = congruentCurve S (algebraMap R S N) := by
  rw [congruentCurve_def, baseChange_shortCurve, map_neg, map_pow, map_zero, ← congruentCurve_def]

/-- An affine point `(x, y)` lies on `PaperLib.WeierstrassCurve.congruentCurve R N` if and only if
$y^2 = x^3 - N^2 x$. -/
@[simp, grind =]
theorem congruentCurve_equation_iff (N x y : R) :
    (congruentCurve R N).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - N ^ 2 * x := by
  rw [congruentCurve_def, shortCurve_equation_iff]
  have h : x ^ 3 + -(N ^ 2) * x + 0 = x ^ 3 - N ^ 2 * x := by ring
  rw [h]

/-- The discriminant of `PaperLib.WeierstrassCurve.congruentCurve R N` is $64 N^6$. -/
@[simp high, grind =]
theorem congruentCurve_Δ (N : R) : (congruentCurve R N).Δ = 64 * N ^ 6 := by
  rw [congruentCurve_def, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
  ring

/-- Over any nontrivial commutative ring `R`, `congruentCurve R 0` has zero discriminant and is
therefore not elliptic. -/
theorem not_isElliptic_congruentCurve_zero [Nontrivial R] : ¬ (congruentCurve R 0).IsElliptic := by
  rw [isElliptic_iff, congruentCurve_Δ, zero_pow (by decide), mul_zero]
  exact not_isUnit_zero

end RingModel

/-- Negative benchmark: `congruentCurve ℚ 0` ($y^2 = x^3$) is singular at $(0, 0)$ and not an
elliptic curve over $\mathbb{Q}$. -/
theorem not_isElliptic_congruentCurve_rat_zero : ¬ (congruentCurve ℚ 0).IsElliptic :=
  not_isElliptic_congruentCurve_zero

section FieldEllipticity

variable {K : Type*} [Field K]

/-- Over a field `K` in which $2 \neq 0$ and $N \neq 0$,
`PaperLib.WeierstrassCurve.congruentCurve K N` is an elliptic curve. -/
theorem isElliptic_congruentCurve {N : K} (h2 : (2 : K) ≠ 0) (hN : N ≠ 0) :
    (congruentCurve K N).IsElliptic := by
  rw [isElliptic_iff, congruentCurve_Δ, isUnit_iff_ne_zero]
  have h64 : (64 : K) = (2 : K) ^ 6 := by norm_num
  rw [h64]
  exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 6 hN)

/-- Over any characteristic-zero field `K`, `PaperLib.WeierstrassCurve.congruentCurve K N` is an
elliptic curve for every nonzero parameter `N`. -/
instance instIsEllipticCongruentCurveOfCharZero [CharZero K] (N : K) [NeZero N] :
    (congruentCurve K N).IsElliptic :=
  isElliptic_congruentCurve two_ne_zero (NeZero.ne N)

/-- Over a field `K` with $2 \neq 0$ and $N \neq 0$, an affine pair `(x, y)` is nonsingular on
`congruentCurve K N` if and only if $y^2 = x^3 - N^2 x$. -/
theorem congruentCurve_nonsingular_iff {N : K} (h2 : (2 : K) ≠ 0) (hN : N ≠ 0) (x y : K) :
    (congruentCurve K N).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 - N ^ 2 * x := by
  let _ : (congruentCurve K N).IsElliptic := isElliptic_congruentCurve h2 hN
  rw [← Affine.equation_iff_nonsingular, congruentCurve_equation_iff]

end FieldEllipticity

/-! ### 2. Exact $2$-Torsion Classification on `(congruentCurve K N).toAffine.Point` -/

section TwoTorsion

/-- Over any integral domain `R` (in particular any field `K`), an affine point `(x, 0)` satisfies
the equation of `congruentCurve R N` if and only if $x \in \{0, N, -N\}$. -/
theorem congruentCurve_equation_y_eq_zero_iff {R : Type*} [CommRing R] [NoZeroDivisors R]
    (N x : R) :
    (congruentCurve R N).toAffine.Equation x 0 ↔ x = 0 ∨ x = N ∨ x = -N := by
  rw [congruentCurve_equation_iff]
  have hfac : (0 : R) ^ 2 = x ^ 3 - N ^ 2 * x ↔ x * (x - N) * (x + N) = 0 := by
    constructor <;> intro h <;> linear_combination -h
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

/-- Over a field `K` with $2 \neq 0$ and $N \neq 0$, `(x, 0)` is a nonsingular point on
`congruentCurve K N` if and only if $x = 0$, $x = N$, or $x = -N$. -/
theorem congruentCurve_nonsingular_y_eq_zero_iff {K : Type*} [Field K] {N : K}
    (h2 : (2 : K) ≠ 0) (hN : N ≠ 0) (x : K) :
    (congruentCurve K N).toAffine.Nonsingular x 0 ↔ x = 0 ∨ x = N ∨ x = -N := by
  let _ : (congruentCurve K N).IsElliptic := isElliptic_congruentCurve h2 hN
  rw [← Affine.equation_iff_nonsingular, congruentCurve_equation_y_eq_zero_iff]

section FieldNegY

variable {K : Type*} [Field K] {N : K}

private lemma negY_congruentCurve (x y : K) :
    (congruentCurve K N).toAffine.negY x y = -y := by
  simp

private lemma eq_negY_congruentCurve_iff (h2 : (2 : K) ≠ 0) (x y : K) :
    y = (congruentCurve K N).toAffine.negY x y ↔ y = 0 := by
  rw [negY_congruentCurve]
  constructor
  · intro hy
    apply mul_left_cancel₀ h2
    linear_combination hy
  · rintro rfl
    ring

end FieldNegY

section PointTwoTorsion

variable {K : Type*} [Field K] [DecidableEq K] {N : K}

/-- For a nonsingular affine point $P = (x, y)$ on `congruentCurve K N` over a field `K` of
characteristic different from $2$, $2 \cdot P = 0$ if and only if $y = 0$. -/
theorem two_nsmul_congruentCurve_some_eq_zero_iff (h2 : (2 : K) ≠ 0) {x y : K}
    (h : (congruentCurve K N).toAffine.Nonsingular x y) :
    2 • Affine.Point.some x y h = 0 ↔ y = 0 := by
  rw [two_nsmul]
  by_cases hy : y = 0
  · refine ⟨fun _ ↦ hy, fun _ ↦ Affine.Point.add_self_of_Y_eq ?_⟩
    exact (eq_negY_congruentCurve_iff h2 x y).mpr hy
  · have hne : y ≠ (congruentCurve K N).toAffine.negY x y :=
      fun heq ↦ hy ((eq_negY_congruentCurve_iff h2 x y).mp heq)
    rw [Affine.Point.add_self_of_Y_ne hne]
    exact ⟨fun h0 ↦ False.elim (Affine.Point.some_ne_zero _ h0), fun h0 ↦ False.elim (hy h0)⟩

/-- Over a field `K` of characteristic different from $2$, a point $P \in E_N(K)$ satisfies
$2 \cdot P \neq 0$ if and only if $P$ is a nonsingular affine point $(x, y)$ with $y \neq 0$. -/
theorem two_nsmul_congruentCurve_ne_zero_iff (h2 : (2 : K) ≠ 0)
    (P : (congruentCurve K N).toAffine.Point) :
    2 • P ≠ 0 ↔
      ∃ x y : K, ∃ h : (congruentCurve K N).toAffine.Nonsingular x y,
        P = Affine.Point.some x y h ∧ y ≠ 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · constructor
    · intro h0
      exact False.elim (h0 (smul_zero 2))
    · rintro ⟨x, y, hns, h0, _⟩
      exact False.elim (Affine.Point.some_ne_zero hns h0.symm)
  · rw [ne_eq, two_nsmul_congruentCurve_some_eq_zero_iff h2 h]
    constructor
    · intro hy
      exact ⟨x, y, h, rfl, hy⟩
    · rintro ⟨x', y', h', heq, hy'⟩
      obtain ⟨_, rfl⟩ := Affine.Point.some.inj heq
      exact hy'

end PointTwoTorsion

end TwoTorsion

/-! ### 3. Point Duplication and Rational-Square Identities -/

section DuplicationField

variable {K : Type*} [Field K]

/-- On $y^2 = x^3 - N^2 x$ over a field `K` with $2 \neq 0$ and $y \neq 0$, the duplicated
abscissa $-2 x + ((3 x^2 - N^2) / (2 y))^2$ is the square $((x^2 + N^2) / (2 y))^2$. -/
theorem congruentCurve_dblX_eq_sq {N x y : K} (h2 : (2 : K) ≠ 0)
    (heq : y ^ 2 = x ^ 3 - N ^ 2 * x) (hy : y ≠ 0) :
    -2 * x + ((3 * x ^ 2 - N ^ 2) / (2 * y)) ^ 2 = ((x ^ 2 + N ^ 2) / (2 * y)) ^ 2 := by
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  rw [div_pow, div_pow]
  apply mul_right_cancel₀ (pow_ne_zero 2 h2y)
  field_simp [h2y]
  linear_combination -8 * x * heq

/-- On $y^2 = x^3 - N^2 x$ over a field `K` with $2 \neq 0$ and $y \neq 0$, shifting the duplicated
abscissa by $+N$ yields the square $((x^2 + 2 N x - N^2) / (2 y))^2$. -/
theorem congruentCurve_dblX_add_eq_sq {N x y : K} (h2 : (2 : K) ≠ 0)
    (heq : y ^ 2 = x ^ 3 - N ^ 2 * x) (hy : y ≠ 0) :
    ((x ^ 2 + N ^ 2) / (2 * y)) ^ 2 + N = ((x ^ 2 + 2 * N * x - N ^ 2) / (2 * y)) ^ 2 := by
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  rw [div_pow, div_pow]
  apply mul_right_cancel₀ (pow_ne_zero 2 h2y)
  field_simp [h2y]
  linear_combination 4 * N * heq

/-- On $y^2 = x^3 - N^2 x$ over a field `K` with $2 \neq 0$ and $y \neq 0$, shifting the duplicated
abscissa by $-N$ yields the square $((x^2 - 2 N x - N^2) / (2 y))^2$. -/
theorem congruentCurve_dblX_sub_eq_sq {N x y : K} (h2 : (2 : K) ≠ 0)
    (heq : y ^ 2 = x ^ 3 - N ^ 2 * x) (hy : y ≠ 0) :
    ((x ^ 2 + N ^ 2) / (2 * y)) ^ 2 - N = ((x ^ 2 - 2 * N * x - N ^ 2) / (2 * y)) ^ 2 := by
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  rw [div_pow, div_pow]
  apply mul_right_cancel₀ (pow_ne_zero 2 h2y)
  field_simp [h2y]
  linear_combination -4 * N * heq

section PointDuplication

variable [DecidableEq K] {N x y : K}

/-- For a nonsingular affine point $P = (x, y)$ on `congruentCurve K N` with $2 \neq 0$ and
$y \neq 0$, the projective $x$-coordinate representative `(2 • P).xRep` equals
`![((x ^ 2 + N ^ 2) / (2 * y)) ^ 2, 1]`. -/
theorem xRep_two_nsmul_congruentCurve_some (h2 : (2 : K) ≠ 0)
    (h : (congruentCurve K N).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    (2 • Affine.Point.some x y h).xRep = ![((x ^ 2 + N ^ 2) / (2 * y)) ^ 2, 1] := by
  have heq : y ^ 2 = x ^ 3 - N ^ 2 * x := (congruentCurve_equation_iff N x y).mp h.1
  have hne : y ≠ (congruentCurve K N).toAffine.negY x y :=
    fun hneg ↦ hy ((eq_negY_congruentCurve_iff h2 x y).mp hneg)
  rw [two_nsmul, Affine.Point.xRep_add_self_of_Y_ne h hne]
  congr 1
  rw [b₂_of_isShortNF, b₄_of_isShortNF, b₆_of_isShortNF, b₈_of_isShortNF,
    congruentCurve_a₄, congruentCurve_a₆, div_pow]
  have hden : 4 * x ^ 3 + 0 * x ^ 2 + 2 * (2 * -(N ^ 2)) * x + 4 * 0 = (2 * y) ^ 2 := by
    linear_combination -4 * heq
  rw [hden]
  congr 1
  ring

/-- For a nonsingular affine point $P = (x, y)$ on `congruentCurve K N` with $2 \neq 0$ and
$y \neq 0$, $2 \cdot P$ is an affine point with abscissa $((x^2 + N^2) / (2 y))^2$. -/
theorem exists_two_nsmul_congruentCurve_some_eq (h2 : (2 : K) ≠ 0)
    (h : (congruentCurve K N).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ y' : K, ∃ h' : (congruentCurve K N).toAffine.Nonsingular
      (((x ^ 2 + N ^ 2) / (2 * y)) ^ 2) y',
        2 • Affine.Point.some x y h =
          Affine.Point.some (((x ^ 2 + N ^ 2) / (2 * y)) ^ 2) y' h' := by
  have hne : y ≠ (congruentCurve K N).toAffine.negY x y :=
    fun hneg ↦ hy ((eq_negY_congruentCurve_iff h2 x y).mp hneg)
  have hadd := Affine.Point.add_self_of_Y_ne (h₁ := h) hne
  rw [← two_nsmul] at hadd
  have hxrep := xRep_two_nsmul_congruentCurve_some h2 h hy
  rw [hadd, Affine.Point.xRep_some] at hxrep
  have hx : (congruentCurve K N).toAffine.addX x x
      ((congruentCurve K N).toAffine.slope x x y y) = ((x ^ 2 + N ^ 2) / (2 * y)) ^ 2 :=
    congrFun hxrep 0
  refine ⟨(congruentCurve K N).toAffine.addY x x y
    ((congruentCurve K N).toAffine.slope x x y y), ?_, ?_⟩
  · rw [← hx]
    exact Affine.nonsingular_add h h fun hxy ↦ hne hxy.2
  · convert hadd using 2
    exact hx.symm

end PointDuplication

end DuplicationField

section DuplicationInt

/-- Cleared integer numerator $-8 s u^2 t^3 + v^2 (3 s^2 - t^2 N^2)^2$ for the abscissa of $2 P$
when $P = (s / t, u / v)$ lies on $y^2 = x^3 - N^2 x$. -/
def congruentDupNum (N s t u v : ℤ) : ℤ :=
  -8 * s * u ^ 2 * t ^ 3 + v ^ 2 * (3 * s ^ 2 - t ^ 2 * N ^ 2) ^ 2

/-- Defining formula for `PaperLib.WeierstrassCurve.congruentDupNum`. -/
theorem congruentDupNum_def (N s t u v : ℤ) :
    congruentDupNum N s t u v =
      -8 * s * u ^ 2 * t ^ 3 + v ^ 2 * (3 * s ^ 2 - t ^ 2 * N ^ 2) ^ 2 := by
  rfl

/-- Root denominator $\tau = 2 u t^2$ whose square clears the denominator of $x(2 P)$ for
$P = (s / t, u / v)$. -/
def congruentDupTau (t u : ℤ) : ℤ :=
  2 * u * t ^ 2

/-- Defining formula for `PaperLib.WeierstrassCurve.congruentDupTau`. -/
theorem congruentDupTau_def (t u : ℤ) :
    congruentDupTau t u = 2 * u * t ^ 2 := by
  rfl

/-- Cleared integer denominator $t' = \tau^2 = (2 u t^2)^2$ for the abscissa of $2 P$ when
$P = (s / t, u / v)$. -/
def congruentDupDen (t u : ℤ) : ℤ :=
  (congruentDupTau t u) ^ 2

/-- Defining formula for `PaperLib.WeierstrassCurve.congruentDupDen`. -/
theorem congruentDupDen_def (t u : ℤ) :
    congruentDupDen t u = (congruentDupTau t u) ^ 2 := by
  rfl

/-- For nonzero integers `t` and `u`, `congruentDupDen t u = (2 u t^2)^2` is strictly positive. -/
theorem congruentDupDen_pos {t u : ℤ} (ht : t ≠ 0) (hu : u ≠ 0) :
    0 < congruentDupDen t u := by
  rw [congruentDupDen_def, congruentDupTau_def]
  exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hu) (pow_ne_zero 2 ht))

private lemma rat_curve_eq_to_int {N s t u v : ℤ} (ht : t ≠ 0) (hv : v ≠ 0)
    (heq : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - (N : ℚ) ^ 2 * ((s : ℚ) / t)) :
    u ^ 2 * t ^ 3 = v ^ 2 * (s ^ 3 - N ^ 2 * s * t ^ 2) := by
  have htq : (t : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ht
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
  have hq : ((u : ℚ) ^ 2 * (t : ℚ) ^ 3) =
      (v : ℚ) ^ 2 * ((s : ℚ) ^ 3 - (N : ℚ) ^ 2 * s * t ^ 2) := by
    have h1 := heq
    field_simp [htq, hvq] at h1
    linear_combination h1
  exact_mod_cast hq

/-- If $x = s / t$ and $y = u / v$ ($t, v \neq 0$) satisfy $y^2 = x^3 - N^2 x$ in $\mathbb{Q}$,
then `congruentDupNum N s t u v` factors as the integer square $v^2 (s^2 + N^2 t^2)^2$. -/
theorem congruentDupNum_eq_sq {N s t u v : ℤ} (ht : t ≠ 0) (hv : v ≠ 0)
    (heq : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - (N : ℚ) ^ 2 * ((s : ℚ) / t)) :
    congruentDupNum N s t u v = v ^ 2 * (s ^ 2 + N ^ 2 * t ^ 2) ^ 2 := by
  have hint := rat_curve_eq_to_int ht hv heq
  rw [congruentDupNum_def]
  linear_combination -8 * s * hint

/-- For $t, u, v \neq 0$, the rational quotient `congruentDupNum N s t u v / congruentDupDen t u`
equals the tangent-chord duplication expression
$-2 (s / t) + ((3 (s / t)^2 - N^2) / (2 (u / v)))^2$. -/
theorem congruentDup_div_eq (N s : ℤ) {t u v : ℤ} (ht : t ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    (congruentDupNum N s t u v : ℚ) / (congruentDupDen t u : ℚ) =
      -2 * ((s : ℚ) / t) + ((3 * ((s : ℚ) / t) ^ 2 - (N : ℚ) ^ 2) / (2 * ((u : ℚ) / v))) ^ 2 := by
  have htq : (t : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ht
  have huq : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu
  have hvq : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
  rw [congruentDupNum_def, congruentDupDen_def, congruentDupTau_def]
  push_cast
  field_simp [htq, huq, hvq]
  ring

/-- If $x = s / t$ and $y = u / v$ ($t, v \neq 0$) satisfy $y^2 = x^3 - N^2 x$ in $\mathbb{Q}$,
then $s' + N t'$ is the integer square $(v (s^2 + 2 N s t - N^2 t^2))^2$. -/
theorem congruentDupNum_add_eq_sq {N s t u v : ℤ} (ht : t ≠ 0) (hv : v ≠ 0)
    (heq : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - (N : ℚ) ^ 2 * ((s : ℚ) / t)) :
    congruentDupNum N s t u v + N * congruentDupDen t u =
      (v * (s ^ 2 + 2 * N * s * t - N ^ 2 * t ^ 2)) ^ 2 := by
  have hint := rat_curve_eq_to_int ht hv heq
  rw [congruentDupNum_eq_sq ht hv heq, congruentDupDen_def, congruentDupTau_def]
  linear_combination 4 * N * t * hint

/-- If $x = s / t$ and $y = u / v$ ($t, v \neq 0$) satisfy $y^2 = x^3 - N^2 x$ in $\mathbb{Q}$,
then $s' - N t'$ is the integer square $(v (s^2 - 2 N s t - N^2 t^2))^2$. -/
theorem congruentDupNum_sub_eq_sq {N s t u v : ℤ} (ht : t ≠ 0) (hv : v ≠ 0)
    (heq : ((u : ℚ) / v) ^ 2 = ((s : ℚ) / t) ^ 3 - (N : ℚ) ^ 2 * ((s : ℚ) / t)) :
    congruentDupNum N s t u v - N * congruentDupDen t u =
      (v * (s ^ 2 - 2 * N * s * t - N ^ 2 * t ^ 2)) ^ 2 := by
  have hint := rat_curve_eq_to_int ht hv heq
  rw [congruentDupNum_eq_sq ht hv heq, congruentDupDen_def, congruentDupTau_def]
  linear_combination -4 * N * t * hint

end DuplicationInt

/-! ### 4. Koblitz's Elliptic-Curve Correspondence over $\mathbb{Q}$ -/

section KoblitzCorrespondence

private lemma not_isSquare_two_rat : ¬ IsSquare (2 : ℚ) := by
  rintro ⟨q, hq⟩
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hqd : (q.den : ℚ) * q = q.num :=
    (congrArg ((q.den : ℚ) * ·) q.num_div_den.symm).trans (mul_div_cancel₀ _ hden)
  have hnum_q : (q.den : ℚ) ^ 2 * 2 = (q.num : ℚ) * (q.num : ℚ) := by
    calc (q.den : ℚ) ^ 2 * 2 = ((q.den : ℚ) * q) * ((q.den : ℚ) * q) := by
          linear_combination (q.den : ℚ) ^ 2 * hq
      _ = (q.num : ℚ) * (q.num : ℚ) := by rw [hqd]
  have hnum : (q.den : ℤ) ^ 2 * 2 = q.num * q.num := by exact_mod_cast hnum_q
  exact Int.not_isSquare_two
    (Int.isSquare_of_mul_sq_left (Int.natCast_ne_zero.mpr q.den_ne_zero) ⟨q.num, hnum⟩)

/-- For every positive natural number $N > 0$ and rational $x \in \mathbb{Q}$, the quadratic
$x^2 + 2 N x - N^2$ is nonzero in $\mathbb{Q}$. -/
theorem congruentCurve_quad_add_ne_zero {N : ℕ} (hN : 0 < N) (x : ℚ) :
    x ^ 2 + 2 * (N : ℚ) * x - (N : ℚ) ^ 2 ≠ 0 := by
  intro h0
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  apply not_isSquare_two_rat
  refine ⟨(x + (N : ℚ)) / (N : ℚ), ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 hNq)
  field_simp [hNq]
  linear_combination -h0

/-- For every positive natural number $N > 0$ and rational $x \in \mathbb{Q}$, the quadratic
$x^2 - 2 N x - N^2$ is nonzero in $\mathbb{Q}$. -/
theorem congruentCurve_quad_sub_ne_zero {N : ℕ} (hN : 0 < N) (x : ℚ) :
    x ^ 2 - 2 * (N : ℚ) * x - (N : ℚ) ^ 2 ≠ 0 := by
  intro h0
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  apply not_isSquare_two_rat
  refine ⟨(x - (N : ℚ)) / (N : ℚ), ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 hNq)
  field_simp [hNq]
  linear_combination -h0

/-- For $N > 0$ and any rational point $(x, y)$ on $y^2 = x^3 - N^2 x$ with $y \neq 0$, the shifted
duplicated abscissa $((x^2 + N^2) / (2 y))^2 - N$ is strictly positive. -/
theorem congruentCurve_dblX_sub_pos {N : ℕ} {x y : ℚ} (hN : 0 < N)
    (heq : y ^ 2 = x ^ 3 - (N : ℚ) ^ 2 * x) (hy : y ≠ 0) :
    0 < ((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2 - (N : ℚ) := by
  rw [congruentCurve_dblX_sub_eq_sq two_ne_zero heq hy]
  exact sq_pos_of_ne_zero (div_ne_zero (congruentCurve_quad_sub_ne_zero hN x)
    (mul_ne_zero two_ne_zero hy))

/-- For $N > 0$ and any rational point $(x, y)$ on $y^2 = x^3 - N^2 x$ with $y \neq 0$, the shifted
duplicated abscissa $((x^2 + N^2) / (2 y))^2 + N$ is strictly positive. -/
theorem congruentCurve_dblX_add_pos {N : ℕ} {x y : ℚ} (hN : 0 < N)
    (heq : y ^ 2 = x ^ 3 - (N : ℚ) ^ 2 * x) (hy : y ≠ 0) :
    0 < ((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2 + (N : ℚ) := by
  rw [congruentCurve_dblX_add_eq_sq two_ne_zero heq hy]
  exact sq_pos_of_ne_zero (div_ne_zero (congruentCurve_quad_add_ne_zero hN x)
    (mul_ne_zero two_ne_zero hy))

/-- Smaller perpendicular leg
$\alpha = |(x^2 + 2 N x - N^2) / (2 y)| - |(x^2 - 2 N x - N^2) / (2 y)|$
associated to a rational point $(x, y)$ on $E_N(\mathbb{Q})$. -/
def congruentPointAlpha (N : ℕ) (x y : ℚ) : ℚ :=
  |(x ^ 2 + 2 * (N : ℚ) * x - (N : ℚ) ^ 2) / (2 * y)| -
    |(x ^ 2 - 2 * (N : ℚ) * x - (N : ℚ) ^ 2) / (2 * y)|

/-- Defining formula for `PaperLib.WeierstrassCurve.congruentPointAlpha`. -/
theorem congruentPointAlpha_def (N : ℕ) (x y : ℚ) :
    congruentPointAlpha N x y =
      |(x ^ 2 + 2 * (N : ℚ) * x - (N : ℚ) ^ 2) / (2 * y)| -
        |(x ^ 2 - 2 * (N : ℚ) * x - (N : ℚ) ^ 2) / (2 * y)| := by
  rfl

/-- Larger perpendicular leg
$\beta = |(x^2 + 2 N x - N^2) / (2 y)| + |(x^2 - 2 N x - N^2) / (2 y)|$
associated to a rational point $(x, y)$ on $E_N(\mathbb{Q})$. -/
def congruentPointBeta (N : ℕ) (x y : ℚ) : ℚ :=
  |(x ^ 2 + 2 * (N : ℚ) * x - (N : ℚ) ^ 2) / (2 * y)| +
    |(x ^ 2 - 2 * (N : ℚ) * x - (N : ℚ) ^ 2) / (2 * y)|

/-- Defining formula for `PaperLib.WeierstrassCurve.congruentPointBeta`. -/
theorem congruentPointBeta_def (N : ℕ) (x y : ℚ) :
    congruentPointBeta N x y =
      |(x ^ 2 + 2 * (N : ℚ) * x - (N : ℚ) ^ 2) / (2 * y)| +
        |(x ^ 2 - 2 * (N : ℚ) * x - (N : ℚ) ^ 2) / (2 * y)| := by
  rfl

/-- Hypotenuse $\gamma = (x^2 + N^2) / |y|$ associated to a rational point $(x, y)$ on
$E_N(\mathbb{Q})$. -/
def congruentPointGamma (N : ℕ) (x y : ℚ) : ℚ :=
  (x ^ 2 + (N : ℚ) ^ 2) / |y|

/-- Defining formula for `PaperLib.WeierstrassCurve.congruentPointGamma`. -/
theorem congruentPointGamma_def (N : ℕ) (x y : ℚ) :
    congruentPointGamma N x y = (x ^ 2 + (N : ℚ) ^ 2) / |y| := by
  rfl

/-- For any $N \in \mathbb{N}$ and a rational point $(x, y)$ on $y^2 = x^3 - N^2 x$ with
$y \neq 0$, the product `congruentPointAlpha N x y * congruentPointBeta N x y / 2` equals $N$. -/
theorem congruentPointAlpha_mul_congruentPointBeta_div_two {N : ℕ} {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 - (N : ℚ) ^ 2 * x) (hy : y ≠ 0) :
    congruentPointAlpha N x y * congruentPointBeta N x y / 2 = (N : ℚ) := by
  have hdiff :
      |(x ^ 2 + 2 * (N : ℚ) * x - (N : ℚ) ^ 2) / (2 * y)| ^ 2 -
        |(x ^ 2 - 2 * (N : ℚ) * x - (N : ℚ) ^ 2) / (2 * y)| ^ 2 = 2 * (N : ℚ) := by
    rw [sq_abs, sq_abs, ← congruentCurve_dblX_add_eq_sq two_ne_zero heq hy,
      ← congruentCurve_dblX_sub_eq_sq two_ne_zero heq hy]
    ring
  rw [congruentPointAlpha_def, congruentPointBeta_def]
  linear_combination hdiff / 2

/-- For $N > 0$ and $(x, y) \in \mathbb{Q}^2$ with $y \neq 0$,
`congruentPointAlpha N x y < congruentPointBeta N x y`. -/
theorem congruentPointAlpha_lt_congruentPointBeta {N : ℕ} {x y : ℚ} (hN : 0 < N) (hy : y ≠ 0) :
    congruentPointAlpha N x y < congruentPointBeta N x y := by
  have hpos : 0 < |(x ^ 2 - 2 * (N : ℚ) * x - (N : ℚ) ^ 2) / (2 * y)| :=
    abs_pos.mpr (div_ne_zero (congruentCurve_quad_sub_ne_zero hN x) (mul_ne_zero two_ne_zero hy))
  rw [congruentPointAlpha_def, congruentPointBeta_def]
  linarith

/-- For $N > 0$ and $(x, y) \in \mathbb{Q}^2$ with $y \neq 0$, `congruentPointBeta N x y` is
strictly positive. -/
theorem congruentPointBeta_pos {N : ℕ} {x y : ℚ} (hN : 0 < N) (hy : y ≠ 0) :
    0 < congruentPointBeta N x y := by
  have h1 : 0 < |(x ^ 2 + 2 * (N : ℚ) * x - (N : ℚ) ^ 2) / (2 * y)| :=
    abs_pos.mpr (div_ne_zero (congruentCurve_quad_add_ne_zero hN x) (mul_ne_zero two_ne_zero hy))
  have h2 : 0 < |(x ^ 2 - 2 * (N : ℚ) * x - (N : ℚ) ^ 2) / (2 * y)| :=
    abs_pos.mpr (div_ne_zero (congruentCurve_quad_sub_ne_zero hN x) (mul_ne_zero two_ne_zero hy))
  rw [congruentPointBeta_def]
  linarith

/-- For $N > 0$ and a rational point $(x, y)$ on $y^2 = x^3 - N^2 x$ with $y \neq 0$,
`congruentPointAlpha N x y` is strictly positive. -/
theorem congruentPointAlpha_pos {N : ℕ} {x y : ℚ} (hN : 0 < N)
    (heq : y ^ 2 = x ^ 3 - (N : ℚ) ^ 2 * x) (hy : y ≠ 0) :
    0 < congruentPointAlpha N x y := by
  have hβ : 0 < congruentPointBeta N x y := congruentPointBeta_pos hN hy
  have hmul : 0 < congruentPointAlpha N x y * congruentPointBeta N x y := by
    have harea := congruentPointAlpha_mul_congruentPointBeta_div_two heq hy
    have hNq : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
    linarith
  exact pos_of_mul_pos_left hmul hβ.le

/-- For $N > 0$ and $(x, y) \in \mathbb{Q}^2$ with $y \neq 0$, `congruentPointGamma N x y` is
strictly positive. -/
theorem congruentPointGamma_pos {N : ℕ} {x y : ℚ} (hN : 0 < N) (hy : y ≠ 0) :
    0 < congruentPointGamma N x y := by
  have hNq : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have hnum : 0 < x ^ 2 + (N : ℚ) ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hNq)
  rw [congruentPointGamma_def]
  exact div_pos hnum (abs_pos.mpr hy)

/-- For a rational point $(x, y)$ on $y^2 = x^3 - N^2 x$ with $y \neq 0$, the sides
`congruentPointAlpha N x y`, `congruentPointBeta N x y`, and `congruentPointGamma N x y` satisfy
the Pythagorean relation $\alpha^2 + \beta^2 = \gamma^2$. -/
theorem congruentPointAlpha_sq_add_congruentPointBeta_sq {N : ℕ} {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 - (N : ℚ) ^ 2 * x) (hy : y ≠ 0) :
    (congruentPointAlpha N x y) ^ 2 + (congruentPointBeta N x y) ^ 2 =
      (congruentPointGamma N x y) ^ 2 := by
  have hsum :
      |(x ^ 2 + 2 * (N : ℚ) * x - (N : ℚ) ^ 2) / (2 * y)| ^ 2 +
        |(x ^ 2 - 2 * (N : ℚ) * x - (N : ℚ) ^ 2) / (2 * y)| ^ 2 =
          2 * ((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2 := by
    rw [sq_abs, sq_abs, ← congruentCurve_dblX_add_eq_sq two_ne_zero heq hy,
      ← congruentCurve_dblX_sub_eq_sq two_ne_zero heq hy]
    ring
  have hγ : (congruentPointGamma N x y) ^ 2 = 4 * ((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2 := by
    rw [congruentPointGamma_def, div_pow, div_pow, sq_abs]
    field_simp [hy]
    ring
  rw [congruentPointAlpha_def, congruentPointBeta_def, hγ]
  linear_combination 2 * hsum

private lemma real_sqrt_shifted_dblX_eq {N : ℕ} {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 - (N : ℚ) ^ 2 * x) (hy : y ≠ 0) :
    Real.sqrt (((((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2 : ℚ) : ℝ) + N) =
        ((|(x ^ 2 + 2 * (N : ℚ) * x - (N : ℚ) ^ 2) / (2 * y)| : ℚ) : ℝ) ∧
      Real.sqrt (((((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2 : ℚ) : ℝ) - N) =
        ((|(x ^ 2 - 2 * (N : ℚ) * x - (N : ℚ) ^ 2) / (2 * y)| : ℚ) : ℝ) := by
  set uAdd : ℚ := |(x ^ 2 + 2 * (N : ℚ) * x - (N : ℚ) ^ 2) / (2 * y)|
  set uSub : ℚ := |(x ^ 2 - 2 * (N : ℚ) * x - (N : ℚ) ^ 2) / (2 * y)|
  have huAdd_sq : (uAdd : ℝ) ^ 2 =
      ((((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2 : ℚ) : ℝ) + N := by
    have hq : uAdd ^ 2 = ((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2 + (N : ℚ) := by
      rw [sq_abs, ← congruentCurve_dblX_add_eq_sq two_ne_zero heq hy]
    simpa only [Rat.cast_pow, Rat.cast_add, Rat.cast_natCast] using
      congrArg (Rat.cast : ℚ → ℝ) hq
  have huSub_sq : (uSub : ℝ) ^ 2 =
      ((((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2 : ℚ) : ℝ) - N := by
    have hq : uSub ^ 2 = ((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2 - (N : ℚ) := by
      rw [sq_abs, ← congruentCurve_dblX_sub_eq_sq two_ne_zero heq hy]
    simpa only [Rat.cast_pow, Rat.cast_sub, Rat.cast_natCast] using
      congrArg (Rat.cast : ℚ → ℝ) hq
  exact ⟨by rw [← huAdd_sq, Real.sqrt_sq (Rat.cast_nonneg.mpr (abs_nonneg _))],
    by rw [← huSub_sq, Real.sqrt_sq (Rat.cast_nonneg.mpr (abs_nonneg _))]⟩

/-- Real square-root representation $\alpha = \sqrt{x' + N} - \sqrt{x' - N}$ for
`congruentPointAlpha N x y` on $y^2 = x^3 - N^2 x$ with $y \neq 0$, where
$x' = ((x^2 + N^2) / (2 y))^2$ satisfies $x' \pm N \ge 0$. -/
theorem coe_congruentPointAlpha_eq_sqrt_sub_sqrt {N : ℕ} {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 - (N : ℚ) ^ 2 * x) (hy : y ≠ 0) :
    (congruentPointAlpha N x y : ℝ) =
      Real.sqrt (((((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2 : ℚ) : ℝ) + N) -
        Real.sqrt (((((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2 : ℚ) : ℝ) - N) := by
  obtain ⟨hadd, hsub⟩ := real_sqrt_shifted_dblX_eq heq hy
  rw [hadd, hsub, congruentPointAlpha_def, Rat.cast_sub]

/-- Real square-root representation $\beta = \sqrt{x' + N} + \sqrt{x' - N}$ for
`congruentPointBeta N x y` on $y^2 = x^3 - N^2 x$ with $y \neq 0$, where
$x' = ((x^2 + N^2) / (2 y))^2$ satisfies $x' \pm N \ge 0$. -/
theorem coe_congruentPointBeta_eq_sqrt_add_sqrt {N : ℕ} {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 - (N : ℚ) ^ 2 * x) (hy : y ≠ 0) :
    (congruentPointBeta N x y : ℝ) =
      Real.sqrt (((((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2 : ℚ) : ℝ) + N) +
        Real.sqrt (((((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2 : ℚ) : ℝ) - N) := by
  obtain ⟨hadd, hsub⟩ := real_sqrt_shifted_dblX_eq heq hy
  rw [hadd, hsub, congruentPointBeta_def, Rat.cast_add]

/-- For $N > 0$ and $(x, y) \in \mathbb{Q}^2$ on $y^2 = x^3 - N^2 x$ with $y \neq 0$, both real
radicands $x' - N$ and $x' + N$ ($x' = ((x^2 + N^2) / (2 y))^2$) are strictly positive and
`congruentPointAlpha N x y`, `congruentPointBeta N x y` equal $\sqrt{x' + N} \mp \sqrt{x' - N}$. -/
theorem congruentPoint_real_sqrt_spec {N : ℕ} {x y : ℚ} (hN : 0 < N)
    (heq : y ^ 2 = x ^ 3 - (N : ℚ) ^ 2 * x) (hy : y ≠ 0) :
    0 < ((((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2 : ℚ) : ℝ) - N ∧
      0 < ((((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2 : ℚ) : ℝ) + N ∧
      (congruentPointAlpha N x y : ℝ) =
        Real.sqrt (((((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2 : ℚ) : ℝ) + N) -
          Real.sqrt (((((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2 : ℚ) : ℝ) - N) ∧
      (congruentPointBeta N x y : ℝ) =
        Real.sqrt (((((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2 : ℚ) : ℝ) + N) +
          Real.sqrt (((((x ^ 2 + (N : ℚ) ^ 2) / (2 * y)) ^ 2 : ℚ) : ℝ) - N) := by
  refine ⟨?_, ?_, coe_congruentPointAlpha_eq_sqrt_sub_sqrt heq hy,
    coe_congruentPointBeta_eq_sqrt_add_sqrt heq hy⟩
  · simpa only [Rat.cast_sub, Rat.cast_natCast] using
      (Rat.cast_pos (K := ℝ)).mpr (congruentCurve_dblX_sub_pos hN heq hy)
  · simpa only [Rat.cast_add, Rat.cast_natCast] using
      (Rat.cast_pos (K := ℝ)).mpr (congruentCurve_dblX_add_pos hN heq hy)

/-! #### Converse Map from Rational Right Triangles to Points on $E_N(\mathbb{Q})$ -/

/-- Abscissa $x = N (\alpha + \gamma) / \beta$ on $E_N(\mathbb{Q})$ associated to a rational right
triangle $(\alpha, \beta, \gamma)$ of area $N$. -/
def congruentTrianglePointX (N : ℕ) (α β γ : ℚ) : ℚ :=
  (N : ℚ) * (α + γ) / β

/-- Defining formula for `PaperLib.WeierstrassCurve.congruentTrianglePointX`. -/
theorem congruentTrianglePointX_def (N : ℕ) (α β γ : ℚ) :
    congruentTrianglePointX N α β γ = (N : ℚ) * (α + γ) / β := by
  rfl

/-- Ordinate $y = 2 N^2 (\alpha + \gamma) / \beta^2$ on $E_N(\mathbb{Q})$ associated to a rational
right triangle $(\alpha, \beta, \gamma)$ of area $N$. -/
def congruentTrianglePointY (N : ℕ) (α β γ : ℚ) : ℚ :=
  2 * (N : ℚ) ^ 2 * (α + γ) / β ^ 2

/-- Defining formula for `PaperLib.WeierstrassCurve.congruentTrianglePointY`. -/
theorem congruentTrianglePointY_def (N : ℕ) (α β γ : ℚ) :
    congruentTrianglePointY N α β γ = 2 * (N : ℚ) ^ 2 * (α + γ) / β ^ 2 := by
  rfl

private lemma congruentTrianglePoint_xy_eq {N : ℕ} {α β : ℚ} (γ : ℚ) (hβ : β ≠ 0)
    (harea : α * β / 2 = (N : ℚ)) :
    congruentTrianglePointX N α β γ = α * (α + γ) / 2 ∧
      congruentTrianglePointY N α β γ = α ^ 2 * (α + γ) / 2 := by
  rw [congruentTrianglePointX_def, congruentTrianglePointY_def, ← harea]
  exact ⟨by field_simp [hβ], by field_simp [hβ]⟩

/-- For $N > 0$ and positive rational sides $\alpha, \beta, \gamma > 0$,
`congruentTrianglePointY N α β γ` is strictly positive. -/
theorem congruentTrianglePointY_pos {N : ℕ} {α β γ : ℚ} (hN : 0 < N)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    0 < congruentTrianglePointY N α β γ := by
  rw [congruentTrianglePointY_def]
  positivity

/-- Given $N > 0$ and $(\alpha, \beta, \gamma) \in \mathbb{Q}^3$ with $\beta > 0$,
$\alpha^2 + \beta^2 = \gamma^2$, and $\alpha \beta / 2 = N$, the pair
`(congruentTrianglePointX N α β γ, congruentTrianglePointY N α β γ)` is a nonsingular point on
`congruentCurve ℚ N`. -/
theorem nonsingular_congruentTrianglePoint {N : ℕ} {α β γ : ℚ} (hN : 0 < N) (hβ : 0 < β)
    (hpyth : α ^ 2 + β ^ 2 = γ ^ 2) (harea : α * β / 2 = (N : ℚ)) :
    (congruentCurve ℚ (N : ℚ)).toAffine.Nonsingular
      (congruentTrianglePointX N α β γ) (congruentTrianglePointY N α β γ) := by
  rw [congruentCurve_nonsingular_iff two_ne_zero (Nat.cast_ne_zero.mpr hN.ne')]
  obtain ⟨hx, hy⟩ := congruentTrianglePoint_xy_eq γ hβ.ne' harea
  rw [hx, hy, ← harea]
  linear_combination (α ^ 3 * (α + γ) / 8) * hpyth

/-- The nonsingular point on `congruentCurve ℚ N` associated to a positive rational right triangle
$(\alpha, \beta, \gamma)$ of area $N > 0$ is not $2$-torsion ($2 \cdot P \neq 0$). -/
theorem two_nsmul_congruentTrianglePoint_ne_zero {N : ℕ} {α β γ : ℚ} (hN : 0 < N)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : (congruentCurve ℚ (N : ℚ)).toAffine.Nonsingular
      (congruentTrianglePointX N α β γ) (congruentTrianglePointY N α β γ)) :
    2 • Affine.Point.some (congruentTrianglePointX N α β γ)
      (congruentTrianglePointY N α β γ) h ≠ 0 := by
  rw [ne_eq, two_nsmul_congruentCurve_some_eq_zero_iff two_ne_zero h]
  exact (congruentTrianglePointY_pos hN hα hβ hγ).ne'

/-- Under the triangle-to-curve map, the duplicated abscissa $((x^2 + N^2) / (2 y))^2$ equals
$(\gamma / 2)^2$. -/
theorem congruentTrianglePoint_dblX_eq {N : ℕ} {α β γ : ℚ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hpyth : α ^ 2 + β ^ 2 = γ ^ 2) (harea : α * β / 2 = (N : ℚ)) :
    (((congruentTrianglePointX N α β γ) ^ 2 + (N : ℚ) ^ 2) /
      (2 * congruentTrianglePointY N α β γ)) ^ 2 = (γ / 2) ^ 2 := by
  obtain ⟨hx, hy⟩ := congruentTrianglePoint_xy_eq γ hβ.ne' harea
  have h2y : 2 * congruentTrianglePointY N α β γ = α ^ 2 * (α + γ) := by
    rw [hy]
    ring
  have h2y_ne : α ^ 2 * (α + γ) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hα.ne') (by linarith)
  have hquot : ((congruentTrianglePointX N α β γ) ^ 2 + (N : ℚ) ^ 2) /
      (2 * congruentTrianglePointY N α β γ) = γ / 2 := by
    rw [hx, h2y, ← harea, div_eq_div_iff h2y_ne two_ne_zero]
    linear_combination (α ^ 2 / 2) * hpyth
  rw [hquot]

private lemma congruentTrianglePoint_quad_quotients {N : ℕ} {α β γ : ℚ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hpyth : α ^ 2 + β ^ 2 = γ ^ 2) (harea : α * β / 2 = (N : ℚ)) :
    ((congruentTrianglePointX N α β γ) ^ 2 + 2 * (N : ℚ) * congruentTrianglePointX N α β γ -
        (N : ℚ) ^ 2) / (2 * congruentTrianglePointY N α β γ) = (α + β) / 2 ∧
      ((congruentTrianglePointX N α β γ) ^ 2 - 2 * (N : ℚ) * congruentTrianglePointX N α β γ -
        (N : ℚ) ^ 2) / (2 * congruentTrianglePointY N α β γ) = (α - β) / 2 := by
  obtain ⟨hx, hy⟩ := congruentTrianglePoint_xy_eq γ hβ.ne' harea
  have h2y : 2 * congruentTrianglePointY N α β γ = α ^ 2 * (α + γ) := by
    rw [hy]
    ring
  have h2y_ne : α ^ 2 * (α + γ) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hα.ne') (by linarith)
  refine ⟨?_, ?_⟩
  · rw [hx, h2y, ← harea, div_eq_div_iff h2y_ne two_ne_zero]
    linear_combination -(α ^ 2 / 2) * hpyth
  · rw [hx, h2y, ← harea, div_eq_div_iff h2y_ne two_ne_zero]
    linear_combination -(α ^ 2 / 2) * hpyth

/-- Applying `congruentPointAlpha` to `(congruentTrianglePointX N α β γ,
congruentTrianglePointY N α β γ)` recovers `min α β`. -/
theorem congruentPointAlpha_congruentTrianglePoint {N : ℕ} {α β γ : ℚ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hpyth : α ^ 2 + β ^ 2 = γ ^ 2) (harea : α * β / 2 = (N : ℚ)) :
    congruentPointAlpha N (congruentTrianglePointX N α β γ)
      (congruentTrianglePointY N α β γ) = min α β := by
  obtain ⟨hadd, hsub⟩ := congruentTrianglePoint_quad_quotients hα hβ hγ hpyth harea
  rw [congruentPointAlpha_def, hadd, hsub, abs_of_pos (by positivity), abs_div,
    (abs_of_pos (zero_lt_two : (0 : ℚ) < 2))]
  rcases le_total α β with hle | hle
  · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    ring

/-- Applying `congruentPointBeta` to `(congruentTrianglePointX N α β γ,
congruentTrianglePointY N α β γ)` recovers `max α β`. -/
theorem congruentPointBeta_congruentTrianglePoint {N : ℕ} {α β γ : ℚ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hpyth : α ^ 2 + β ^ 2 = γ ^ 2) (harea : α * β / 2 = (N : ℚ)) :
    congruentPointBeta N (congruentTrianglePointX N α β γ)
      (congruentTrianglePointY N α β γ) = max α β := by
  obtain ⟨hadd, hsub⟩ := congruentTrianglePoint_quad_quotients hα hβ hγ hpyth harea
  rw [congruentPointBeta_def, hadd, hsub, abs_of_pos (by positivity), abs_div,
    (abs_of_pos (zero_lt_two : (0 : ℚ) < 2))]
  rcases le_total α β with hle | hle
  · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  · rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    ring

/-- Applying `congruentPointGamma` to `(congruentTrianglePointX N α β γ,
congruentTrianglePointY N α β γ)` recovers the hypotenuse `γ`. -/
theorem congruentPointGamma_congruentTrianglePoint {N : ℕ} {α β γ : ℚ}
    (hN : 0 < N) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hpyth : α ^ 2 + β ^ 2 = γ ^ 2) (harea : α * β / 2 = (N : ℚ)) :
    congruentPointGamma N (congruentTrianglePointX N α β γ)
      (congruentTrianglePointY N α β γ) = γ := by
  obtain ⟨hx, hy⟩ := congruentTrianglePoint_xy_eq γ hβ.ne' harea
  have hy_pos : 0 < congruentTrianglePointY N α β γ := congruentTrianglePointY_pos hN hα hβ hγ
  have hy_ne : α ^ 2 * (α + γ) / 2 ≠ 0 := hy ▸ hy_pos.ne'
  rw [congruentPointGamma_def, abs_of_pos hy_pos, hx, hy, ← harea, div_eq_iff hy_ne]
  linear_combination (α ^ 2 / 4) * hpyth

/-- Complete specification of the converse map `(congruentTrianglePointX N α β γ,
congruentTrianglePointY N α β γ)` from a rational right triangle $(\alpha, \beta, \gamma)$ of area
$N > 0$ to a non-$2$-torsion rational point on `congruentCurve ℚ N`. -/
theorem congruentTrianglePoint_spec {N : ℕ} {α β γ : ℚ}
    (hN : 0 < N) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hpyth : α ^ 2 + β ^ 2 = γ ^ 2) (harea : α * β / 2 = (N : ℚ)) :
    ∃ h : (congruentCurve ℚ (N : ℚ)).toAffine.Nonsingular
      (congruentTrianglePointX N α β γ) (congruentTrianglePointY N α β γ),
        0 < congruentTrianglePointY N α β γ ∧
          2 • Affine.Point.some (congruentTrianglePointX N α β γ)
            (congruentTrianglePointY N α β γ) h ≠ 0 ∧
          (((congruentTrianglePointX N α β γ) ^ 2 + (N : ℚ) ^ 2) /
            (2 * congruentTrianglePointY N α β γ)) ^ 2 = (γ / 2) ^ 2 ∧
          congruentPointAlpha N (congruentTrianglePointX N α β γ)
            (congruentTrianglePointY N α β γ) = min α β ∧
          congruentPointBeta N (congruentTrianglePointX N α β γ)
            (congruentTrianglePointY N α β γ) = max α β ∧
          congruentPointGamma N (congruentTrianglePointX N α β γ)
            (congruentTrianglePointY N α β γ) = γ :=
  ⟨nonsingular_congruentTrianglePoint hN hβ hpyth harea,
    congruentTrianglePointY_pos hN hα hβ hγ,
    two_nsmul_congruentTrianglePoint_ne_zero hN hα hβ hγ _,
    congruentTrianglePoint_dblX_eq hα hβ hγ hpyth harea,
    congruentPointAlpha_congruentTrianglePoint hα hβ hγ hpyth harea,
    congruentPointBeta_congruentTrianglePoint hα hβ hγ hpyth harea,
    congruentPointGamma_congruentTrianglePoint hN hα hβ hγ hpyth harea⟩

/-- **Koblitz's elliptic-curve criterion for congruent numbers**: for $N > 0$, there exists a
rational right triangle $(\alpha, \beta, \gamma)$ with $\alpha, \beta, \gamma > 0$,
$\alpha^2 + \beta^2 = \gamma^2$, and area $\alpha \beta / 2 = N$ if and only if there exists a
rational point $P \in E_N(\mathbb{Q})$ satisfying $2 \cdot P \neq 0$. -/
theorem exists_rightTriangle_iff_exists_point_two_nsmul_ne_zero {N : ℕ} (hN : 0 < N) :
    (∃ α β γ : ℚ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α ^ 2 + β ^ 2 = γ ^ 2 ∧ α * β / 2 = (N : ℚ)) ↔
      ∃ P : (congruentCurve ℚ (N : ℚ)).toAffine.Point, 2 • P ≠ 0 := by
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hpyth, harea⟩
    have hns := nonsingular_congruentTrianglePoint hN hβ hpyth harea
    exact ⟨Affine.Point.some _ _ hns, two_nsmul_congruentTrianglePoint_ne_zero hN hα hβ hγ hns⟩
  · rintro ⟨P, hP⟩
    obtain ⟨x, y, h, _, hy⟩ := (two_nsmul_congruentCurve_ne_zero_iff two_ne_zero P).mp hP
    have heq : y ^ 2 = x ^ 3 - (N : ℚ) ^ 2 * x :=
      (congruentCurve_equation_iff (N : ℚ) x y).mp h.1
    exact ⟨congruentPointAlpha N x y, congruentPointBeta N x y, congruentPointGamma N x y,
      congruentPointAlpha_pos hN heq hy, congruentPointBeta_pos hN hy,
      congruentPointGamma_pos hN hy, congruentPointAlpha_sq_add_congruentPointBeta_sq heq hy,
      congruentPointAlpha_mul_congruentPointBeta_div_two heq hy⟩

/-! #### Concrete Benchmark Witness ($N = 5$, $(x, y) = (-4, 6)$) -/

/-- Positive benchmark: $(-4, 6)$ is a nonsingular affine point on `congruentCurve ℚ 5`
($y^2 = x^3 - 25 x$). -/
theorem nonsingular_congruentCurve_five_neg_four_six :
    (congruentCurve ℚ 5).toAffine.Nonsingular (-4) 6 := by
  rw [congruentCurve_nonsingular_iff two_ne_zero (by norm_num)]
  norm_num

/-- Positive benchmark: the rational point $(-4, 6)$ on `congruentCurve ℚ 5` produces the rational
right triangle $(3 / 2, 20 / 3, 41 / 6)$ of area $5$. -/
theorem congruentPointSides_five_neg_four_six :
    (congruentPointAlpha 5 (-4) 6, congruentPointBeta 5 (-4) 6, congruentPointGamma 5 (-4) 6) =
      (3 / 2, 20 / 3, 41 / 6) := by
  rw [congruentPointAlpha_def, congruentPointBeta_def, congruentPointGamma_def]
  norm_num

end KoblitzCorrespondence

end PaperLib.WeierstrassCurve

end
