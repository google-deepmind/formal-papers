module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Integral
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.ValuationIntegrality
import TauCeti.AlgebraicGeometry.EllipticCurve.Integrality
import Mathlib.RingTheory.Localization.Rat
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.NagellLutz

/-!
# Coordinate Integrality, Pole Orders, and Non-Integral Torsion Denominators

Let `W` be a Weierstrass curve with integral coefficients over a base ring `R`. While the
Weierstrass equation is monic quadratic in `y` and monic cubic in `x`, `TauCeti` records only the
forward coordinate integrality implication `x` integral `⟹` `y` integral and the powerfulness bound
`q ∣ den x ⟹ q² ∣ den x`. This module completes the bidirectional integrality, valuation,
denominator, and rational `2`-torsion structure theory on integral Weierstrass models:

1. **Bidirectional coordinate integrality**: Over an arbitrary commutative `R`-algebra `A`, a
   solution `(x, y)` of `(W.baseChange A).toAffine.Equation x y` has `x` integral over `R` if and
   only if `y` is integral over `R`, with the corresponding `IsLocalization.IsInteger` equivalence
   whenever `R` is integrally closed in `A`.
2. **Valuation symmetry and discrete `(2e, 3e)` pole orders**: For a field valuation `v` admitting
   an integral model of `W`, `v x ≤ 1 ↔ v y ≤ 1`; when `v : Valuation F ℤᵐ⁰` is discrete, every
   non-integral affine solution admits a unique `e > 0` with `v x = exp (2e)` and `v y = exp (3e)`.
3. **Squared and cubed denominators over UFDs and `ℚ`**: Over the fraction field `K` of a UFD `R`,
   `den x` and `den y` share the exact same prime divisors with `3 v_q(den x) = 2 v_q(den y)`,
   `(den x)³ ~ᵤ (den y)²`, and `den x ~ᵤ d²`, `den y ~ᵤ d³` for a nonzero `d : R`. Over `ℤ`/`ℚ`,
   `x.den = d²` and `y.den = d³` for a unique `d = pointRootDen W h > 0`.
4. **Exact structure and uniqueness of non-integral rational torsion points**: On any integral long
   Weierstrass model `W : WeierstrassCurve ℤ`, a rational torsion point failing integrality must
   have exact order `2`, `x.den = 4`, `y.den = 8`, `Odd W.a₁`, and an odd integer `u = 4x` solving
   `u³ + b₂ u² + 8 b₄ u + 16 b₆ = 0`. Consequently, when `Even W.a₁` every nonzero torsion point is
   integral, and on any integral model there is **at most one** non-integral rational torsion point.
   The elliptic curve `y² + xy + y = x³ + 2x² - 3x - 1` (`Δ = 3025`) realizes this unique
   non-integral `2`-torsion point at `(-1/4, -3/8)` alongside two integral `2`-torsion points
   `(1, -1)` and `(-3, 1)`.

## Main declarations

- `PaperLib.WeierstrassCurve.isIntegral_x_of_equation_of_isIntegral_y`,
  `PaperLib.WeierstrassCurve.isIntegral_x_iff_isIntegral_y_of_equation`,
  `PaperLib.WeierstrassCurve.isInteger_x_of_equation_of_isInteger_y`,
  `PaperLib.WeierstrassCurve.isInteger_x_iff_isInteger_y_of_equation`:
  bidirectional coordinate integrality.
- `PaperLib.WeierstrassCurve.Affine.valuation_x_le_one_iff_valuation_y_le_one`,
  `PaperLib.WeierstrassCurve.Affine.existsUnique_pole_order_of_one_lt_valuation_x`,
  `PaperLib.WeierstrassCurve.Affine.valuation_le_one_or_existsUnique_pole_order`:
  valuation symmetry and unique `(2e, 3e)` discrete pole-order dichotomy.
- `PaperLib.WeierstrassCurve.prime_dvd_den_x_iff_dvd_den_y`,
  `PaperLib.WeierstrassCurve.three_mul_multiplicity_den_x_eq_two_mul_multiplicity_den_y`,
  `PaperLib.WeierstrassCurve.associated_den_x_cube_den_y_sq`,
  `PaperLib.WeierstrassCurve.exists_associated_den_sq_and_associated_den_cube`,
  `PaperLib.WeierstrassCurve.den_x_cube_eq_den_y_sq`,
  `PaperLib.WeierstrassCurve.existsUnique_pos_den_eq_sq_and_den_eq_cube`,
  `PaperLib.WeierstrassCurve.pointRootDen`: UFD and rational `(d², d³)` denominator structure.
- `PaperLib.WeierstrassCurve.non_isInteger_torsion_spec`,
  `PaperLib.WeierstrassCurve.isInteger_of_torsion_of_even_a₁`,
  `PaperLib.WeierstrassCurve.torsion_mem_integralPoints_of_even_a₁`,
  `PaperLib.WeierstrassCurve.eq_of_torsion_of_not_isInteger`,
  `PaperLib.WeierstrassCurve.subsingleton_torsion_diff_integralPoints`:
  exact characterization and uniqueness of non-integral rational torsion points.
- `PaperLib.WeierstrassCurve.nonIntegralTwoTorsionCurve`,
  `PaperLib.WeierstrassCurve.nonIntegralTwoTorsionPoint`,
  `PaperLib.WeierstrassCurve.integralTwoTorsionPoint`,
  `PaperLib.WeierstrassCurve.secondIntegralTwoTorsionPoint`,
  `PaperLib.WeierstrassCurve.exists_elliptic_torsion_notMem_integralPoints`:
  concrete elliptic curve witness exhibiting both non-integral and integral `2`-torsion points.
-/

public section

open IsFractionRing Polynomial WithZero

open _root_.WeierstrassCurve

/-! ### 1. Bidirectional Integrality of Weierstrass Coordinates -/

namespace PaperLib.WeierstrassCurve

section BidirectionalIntegrality

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- Over any commutative `R`-algebra `A`, if `(x, y)` satisfies the Weierstrass equation of `W`
and `y` is integral over `R`, then `x` is integral over `R`. -/
theorem isIntegral_x_of_equation_of_isIntegral_y
    {A : Type*} [CommRing A] [Algebra R A] {x y : A}
    (h : (W.baseChange A).toAffine.Equation x y) (hy : _root_.IsIntegral R y) :
    _root_.IsIntegral R x := by
  rw [Affine.equation_iff] at h
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at h
  set S := integralClosure R A
  let a : S := ⟨algebraMap R A W.a₂, isIntegral_algebraMap⟩
  let b : S := ⟨algebraMap R A W.a₄ - algebraMap R A W.a₁ * y,
    isIntegral_algebraMap.sub (isIntegral_algebraMap.mul hy)⟩
  let c : S := ⟨algebraMap R A W.a₆ - y ^ 2 - algebraMap R A W.a₃ * y,
    (isIntegral_algebraMap.sub (hy.pow 2)).sub (isIntegral_algebraMap.mul hy)⟩
  refine isIntegral_trans (A := S) x ⟨X ^ 3 + (C a * X ^ 2 + (C b * X + C c)), ?_, ?_⟩
  · refine monic_X_pow_add ((degree_add_le _ _).trans_lt (max_lt ?_
      ((degree_add_le _ _).trans_lt (max_lt ?_ ?_))))
    · exact (degree_C_mul_X_pow_le 2 a).trans_lt (WithBot.coe_lt_coe.mpr (by omega))
    · exact (degree_C_mul_X_le b).trans_lt (WithBot.coe_lt_coe.mpr (by omega))
    · exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega))
  · simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, Subalgebra.algebraMap_apply,
      a, b, c]
    linear_combination -h

/-- Over any commutative `R`-algebra `A`, a solution `(x, y)` of the Weierstrass equation of `W`
has `x` integral over `R` if and only if `y` is integral over `R`. -/
theorem isIntegral_x_iff_isIntegral_y_of_equation
    {A : Type*} [CommRing A] [Algebra R A] {x y : A}
    (h : (W.baseChange A).toAffine.Equation x y) :
    _root_.IsIntegral R x ↔ _root_.IsIntegral R y :=
  ⟨W.isIntegral_y_of_equation_of_isIntegral_x h,
    isIntegral_x_of_equation_of_isIntegral_y W h⟩

/-- Over any commutative `R`-algebra `A` in which `R` is integrally closed, a solution `(x, y)` of
the Weierstrass equation of `W` with `y` in the image of `R` also has `x` in the image of `R`. -/
theorem isInteger_x_of_equation_of_isInteger_y
    {A : Type*} [CommRing A] [Algebra R A] [IsIntegrallyClosedIn R A] {x y : A}
    (h : (W.baseChange A).toAffine.Equation x y)
    (hy : IsLocalization.IsInteger R y) : IsLocalization.IsInteger R x := by
  obtain ⟨y₀, hy₀⟩ := hy
  exact RingHom.mem_rangeS.mpr (IsIntegrallyClosedIn.isIntegral_iff.mp
    (isIntegral_x_of_equation_of_isIntegral_y W h (hy₀ ▸ isIntegral_algebraMap)))

/-- Over any commutative `R`-algebra `A` in which `R` is integrally closed, a solution `(x, y)` of
the Weierstrass equation of `W` has `x` in the image of `R` if and only if `y` lies in the image of
`R`. -/
theorem isInteger_x_iff_isInteger_y_of_equation
    {A : Type*} [CommRing A] [Algebra R A] [IsIntegrallyClosedIn R A] {x y : A}
    (h : (W.baseChange A).toAffine.Equation x y) :
    IsLocalization.IsInteger R x ↔ IsLocalization.IsInteger R y :=
  ⟨W.isInteger_y_of_equation_of_isInteger_x h, isInteger_x_of_equation_of_isInteger_y W h⟩

end BidirectionalIntegrality

end PaperLib.WeierstrassCurve

/-! ### 2. Valuation Symmetry and `(2e, 3e)` Pole-Order Dichotomy -/

namespace PaperLib.WeierstrassCurve.Affine

open _root_.WeierstrassCurve.Affine

section ValuationSymmetry

variable {F : Type*} [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation F Γ₀) {W : Affine F} [WeierstrassCurve.IsIntegral v.valuationSubring W]

/-- For a Weierstrass curve over `F` admitting an integral model over `v.valuationSubring`, an
integral `y`-coordinate forces an integral `x`-coordinate. -/
theorem valuation_x_le_one_of_valuation_y_le_one {x y : F} (hxy : W.Equation x y)
    (hy : v y ≤ 1) : v x ≤ 1 := by
  by_contra! hx
  exact hy.not_gt (hx.trans (valuation_x_lt_valuation_y v hxy hx))

/-- For a Weierstrass curve over `F` admitting an integral model over `v.valuationSubring`, the
`x`-coordinate of an affine solution is integral with respect to `v` if and only if its
`y`-coordinate is integral. -/
theorem valuation_x_le_one_iff_valuation_y_le_one {x y : F} (hxy : W.Equation x y) :
    v x ≤ 1 ↔ v y ≤ 1 :=
  ⟨valuation_y_le_one_of_valuation_x_le_one v hxy,
    valuation_x_le_one_of_valuation_y_le_one v hxy⟩

/-- For a Weierstrass curve over `F` admitting an integral model over `v.valuationSubring`, the
`x`-coordinate of an affine solution has a pole at `v` if and only if its `y`-coordinate has a pole
at `v`. -/
theorem one_lt_valuation_x_iff_one_lt_valuation_y {x y : F} (hxy : W.Equation x y) :
    1 < v x ↔ 1 < v y := by
  simp only [← not_le, valuation_x_le_one_iff_valuation_y_le_one v hxy]

end ValuationSymmetry

section DiscretePoleOrder

variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) {W : Affine F}
  [WeierstrassCurve.IsIntegral v.valuationSubring W]

/-- For a discrete valuation `v : Valuation F ℤᵐ⁰` and an affine solution `(x, y)` of `W` with
`1 < v x`, there exists a unique positive integer `e` such that `v x = exp (2e)` and
`v y = exp (3e)`. -/
theorem existsUnique_pole_order_of_one_lt_valuation_x {x y : F} (hxy : W.Equation x y)
    (hx : 1 < v x) :
    ∃! e : ℕ, 0 < e ∧ v x = exp ((2 * e : ℕ) : ℤ) ∧ v y = exp ((3 * e : ℕ) : ℤ) := by
  have hy : 1 < v y := (one_lt_valuation_x_iff_one_lt_valuation_y v hxy).mp hx
  have hvx0 : v x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hvy0 : v y ≠ 0 := (zero_lt_one.trans hy).ne'
  set a : ℤ := log (v x)
  set b : ℤ := log (v y)
  have hax : exp a = v x := exp_log hvx0
  have hby : exp b = v y := exp_log hvy0
  have ha_pos : 0 < a := one_lt_exp_iff.mp (hax.symm ▸ hx)
  have hrel : exp b ^ 2 = exp a ^ 3 := by
    rw [hby, hax]
    exact valuation_y_sq_eq_valuation_x_cube v hxy hx
  have hlog : 2 * b = 3 * a := by
    have h := congrArg log hrel
    simpa only [log_pow, log_exp, nsmul_eq_mul, Nat.cast_ofNat] using h
  set c : ℤ := b - a
  have hc_pos : 0 < c := by omega
  refine ⟨c.natAbs, ⟨Int.natAbs_pos.mpr hc_pos.ne', ?_, ?_⟩, ?_⟩
  · rw [← hax]
    congr 1
    omega
  · rw [← hby]
    congr 1
    omega
  · rintro e' ⟨-, hx', -⟩
    have heq := congrArg log (hx'.symm.trans hax.symm)
    simp only [log_exp] at heq
    omega

/-- Sharp valuation dichotomy for an affine solution `(x, y)` of an integral model over a
discretely valued field: either both coordinates lie in `v.valuationSubring` (`v x ≤ 1 ∧ v y ≤ 1`),
or there exists a unique `e > 0` with `v x = exp (2e)` and `v y = exp (3e)`. -/
theorem valuation_le_one_or_existsUnique_pole_order {x y : F} (hxy : W.Equation x y) :
    (v x ≤ 1 ∧ v y ≤ 1) ∨
      ∃! e : ℕ, 0 < e ∧ v x = exp ((2 * e : ℕ) : ℤ) ∧ v y = exp ((3 * e : ℕ) : ℤ) := by
  rcases le_or_gt (v x) 1 with hx | hx
  · exact Or.inl ⟨hx, valuation_y_le_one_of_valuation_x_le_one v hxy hx⟩
  · exact Or.inr (existsUnique_pole_order_of_one_lt_valuation_x v hxy hx)

end DiscretePoleOrder

end PaperLib.WeierstrassCurve.Affine

/-! ### 3. Squared and Cubed Denominators over UFDs and `ℚ` -/

namespace PaperLib.WeierstrassCurve

section UFDDenominators

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve R) {x y : K}

/-- Cleared-denominator form of the Weierstrass equation for `(x, y)` over a fraction field `K` of
`R`. -/
private lemma cleared_num_den_eq (h : (W.baseChange K).toAffine.Equation x y) :
    num R y ^ 2 * (den R x : R) ^ 3 +
        W.a₁ * num R x * num R y * (den R x : R) ^ 2 * (den R y : R) +
        W.a₃ * num R y * (den R x : R) ^ 3 * (den R y : R) =
      (den R y : R) ^ 2 * (num R x ^ 3 + W.a₂ * num R x ^ 2 * (den R x : R) +
        W.a₄ * num R x * (den R x : R) ^ 2 + W.a₆ * (den R x : R) ^ 3) := by
  have hdx := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) (den R x).property
  have hdy := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) (den R y).property
  apply IsFractionRing.injective R K
  rw [Affine.equation_iff, ← mk'_num_den' R x, ← mk'_num_den' R y] at h
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at h
  push_cast
  field_simp at h ⊢
  linear_combination h

/-- Over the fraction field `K` of a UFD `R`, a prime element `q : R` divides the reduced
denominator of `x` if and only if it divides the reduced denominator of `y`. -/
theorem prime_dvd_den_x_iff_dvd_den_y
    (h : (W.baseChange K).toAffine.Equation x y) {q : R} (hq : Prime q) :
    q ∣ (den R x : R) ↔ q ∣ (den R y : R) := by
  have heq := cleared_num_den_eq W h
  set nx := num R x
  set ny := num R y
  set dx : R := (den R x : R)
  set dy : R := (den R y : R)
  constructor
  · rintro ⟨u, hu⟩
    have hnx : ¬ q ∣ nx := fun hd ↦ hq.not_isUnit (num_den_reduced R x hd ⟨u, hu⟩)
    have hS : ¬ q ∣ nx ^ 3 + W.a₂ * nx ^ 2 * dx + W.a₄ * nx * dx ^ 2 + W.a₆ * dx ^ 3 := by
      intro hd
      have hd3 : q ∣ nx ^ 3 := by
        obtain ⟨v, hv⟩ := hd
        exact ⟨v - (W.a₂ * nx ^ 2 * u + W.a₄ * nx * u ^ 2 * q + W.a₆ * u ^ 3 * q ^ 2),
          by rw [hu] at hv; linear_combination hv⟩
      exact hnx (hq.dvd_of_dvd_pow hd3)
    have hrhs : q ∣ dy ^ 2 * (nx ^ 3 + W.a₂ * nx ^ 2 * dx + W.a₄ * nx * dx ^ 2 + W.a₆ * dx ^ 3) :=
      ⟨ny ^ 2 * q ^ 2 * u ^ 3 + W.a₁ * nx * ny * q * u ^ 2 * dy + W.a₃ * ny * q ^ 2 * u ^ 3 * dy,
        by rw [hu] at heq ⊢; linear_combination -heq⟩
    exact hq.dvd_of_dvd_pow ((hq.dvd_or_dvd hrhs).resolve_right hS)
  · rintro ⟨v, hv⟩
    have hny : ¬ q ∣ ny := fun hd ↦ hq.not_isUnit (num_den_reduced R y hd ⟨v, hv⟩)
    have hlhs : q ∣ ny ^ 2 * dx ^ 3 :=
      ⟨v * (q * v * (nx ^ 3 + W.a₂ * nx ^ 2 * dx + W.a₄ * nx * dx ^ 2 + W.a₆ * dx ^ 3) -
          W.a₁ * nx * ny * dx ^ 2 - W.a₃ * ny * dx ^ 3),
        by rw [hv] at heq; linear_combination heq⟩
    exact hq.dvd_of_dvd_pow
      ((hq.dvd_or_dvd hlhs).resolve_left fun hd ↦ hny (hq.dvd_of_dvd_pow hd))

/-- Over the fraction field `K` of a UFD `R`, every prime `q : R` satisfies
`3 * multiplicity q (den R x) = 2 * multiplicity q (den R y)` for any `K`-solution `(x, y)` of
`W`. -/
theorem three_mul_multiplicity_den_x_eq_two_mul_multiplicity_den_y
    (h : (W.baseChange K).toAffine.Equation x y) {q : R} (hq : Prime q) :
    3 * multiplicity q (den R x : R) = 2 * multiplicity q (den R y : R) := by
  set nx := num R x
  set ny := num R y
  set dx : R := (den R x : R)
  set dy : R := (den R y : R)
  by_cases hqdx : q ∣ dx
  · have hqdy : q ∣ dy := (prime_dvd_den_x_iff_dvd_den_y W h hq).mp hqdx
    have hfx : FiniteMultiplicity q dx := .of_prime_left hq (nonZeroDivisors.coe_ne_zero _)
    have hfy : FiniteMultiplicity q dy := .of_prime_left hq (nonZeroDivisors.coe_ne_zero _)
    set m := multiplicity q dx
    set n := multiplicity q dy
    have hnx : ¬ q ∣ nx := fun hd ↦ hq.not_isUnit (num_den_reduced R x hd hqdx)
    have hny : ¬ q ∣ ny := fun hd ↦ hq.not_isUnit (num_den_reduced R y hd hqdy)
    set S := nx ^ 3 + W.a₂ * nx ^ 2 * dx + W.a₄ * nx * dx ^ 2 + W.a₆ * dx ^ 3
    set T := W.a₁ * nx * ny * dx ^ 2 * dy + W.a₃ * ny * dx ^ 3 * dy
    have hS : ¬ q ∣ S := by
      obtain ⟨u, hu⟩ := hqdx
      intro ⟨v, hv⟩
      apply hnx (hq.dvd_of_dvd_pow (n := 3) _)
      exact ⟨v - (W.a₂ * nx ^ 2 * u + W.a₄ * nx * u ^ 2 * q + W.a₆ * u ^ 3 * q ^ 2),
        by dsimp [S] at hv; rw [hu] at hv; linear_combination hv⟩
    have heRHS : emultiplicity q (dy ^ 2 * S) = ((2 * n : ℕ) : ℕ∞) := by
      rw [emultiplicity_mul hq, emultiplicity_pow hq, hfy.emultiplicity_eq_multiplicity,
        emultiplicity_eq_zero.mpr hS, add_zero]
      norm_cast
    have heTerm1 : emultiplicity q (ny ^ 2 * dx ^ 3) = ((3 * m : ℕ) : ℕ∞) := by
      rw [emultiplicity_mul hq, emultiplicity_pow hq, emultiplicity_pow hq,
        emultiplicity_eq_zero.mpr hny, hfx.emultiplicity_eq_multiplicity, mul_zero, zero_add]
      norm_cast
    have heTerm2 : ((2 * m + n : ℕ) : ℕ∞) ≤ emultiplicity q T := by
      refine le_emultiplicity_of_pow_dvd ?_
      obtain ⟨ux, hux⟩ := pow_multiplicity_dvd q dx
      obtain ⟨uy, huy⟩ := pow_multiplicity_dvd q dy
      refine ⟨ux ^ 2 * uy * (W.a₁ * nx * ny + W.a₃ * ny * dx), ?_⟩
      change dx = q ^ m * ux at hux
      change dy = q ^ n * uy at huy
      dsimp only [T]
      rw [hux, huy]
      ring
    have heq : ny ^ 2 * dx ^ 3 + T = dy ^ 2 * S := by
      have key := cleared_num_den_eq W h
      dsimp [nx, ny, dx, dy, S, T] at key ⊢
      linear_combination key
    rcases lt_trichotomy (3 * m) (2 * n) with hlt | heq_mn | hgt
    · have hmn : ((3 * m : ℕ) : ℕ∞) < emultiplicity q T := by
        refine lt_of_lt_of_le ?_ heTerm2
        exact_mod_cast (by omega : 3 * m < 2 * m + n)
      have heLHS : emultiplicity q (ny ^ 2 * dx ^ 3 + T) = ((3 * m : ℕ) : ℕ∞) := by
        rw [add_comm, emultiplicity_add_of_gt (heTerm1 ▸ hmn), heTerm1]
      rw [heq, heRHS] at heLHS
      exact absurd (Nat.cast_injective heLHS) hlt.ne'
    · exact heq_mn
    · have hmin : ((2 * n + 1 : ℕ) : ℕ∞) ≤
          min (emultiplicity q (ny ^ 2 * dx ^ 3)) (emultiplicity q T) := by
        rw [le_min_iff, heTerm1]
        refine ⟨by exact_mod_cast hgt, le_trans ?_ heTerm2⟩
        exact_mod_cast (by omega : 2 * n + 1 ≤ 2 * m + n)
      have hle := hmin.trans (min_le_emultiplicity_add (p := q) (a := ny ^ 2 * dx ^ 3) (b := T))
      rw [heq, heRHS] at hle
      have hle_nat : 2 * n + 1 ≤ 2 * n := by exact_mod_cast hle
      omega
  · have hqdy : ¬ q ∣ dy := mt (prime_dvd_den_x_iff_dvd_den_y W h hq).mpr hqdx
    rw [multiplicity_eq_zero_of_not_dvd hqdx, multiplicity_eq_zero_of_not_dvd hqdy]

/-- Over the fraction field `K` of a UFD `R`, the cube of `den R x` and the square of `den R y` are
associated in `R` for every `K`-solution `(x, y)` of `W`. -/
theorem associated_den_x_cube_den_y_sq (h : (W.baseChange K).toAffine.Equation x y) :
    Associated ((den R x : R) ^ 3) ((den R y : R) ^ 2) := by
  have hdx0 : (den R x : R) ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have hdy0 : (den R y : R) ≠ 0 := nonZeroDivisors.coe_ne_zero _
  rw [UniqueFactorizationMonoid.associated_iff_multiplicity_eq
    (pow_ne_zero 3 hdx0) (pow_ne_zero 2 hdy0)]
  intro q hq
  rw [multiplicity_pow hq, multiplicity_pow hq]
  exact three_mul_multiplicity_den_x_eq_two_mul_multiplicity_den_y W h hq

/-- Over the fraction field `K` of a UFD `R`, for every `K`-solution `(x, y)` of `W` there exists a
nonzero `d : R` such that `den R x` is associated to `d ^ 2` and `den R y` is associated to
`d ^ 3`. -/
theorem exists_associated_den_sq_and_associated_den_cube
    (h : (W.baseChange K).toAffine.Equation x y) :
    ∃ d : R, d ≠ 0 ∧ Associated (den R x : R) (d ^ 2) ∧ Associated (den R y : R) (d ^ 3) := by
  set dx : R := (den R x : R)
  set dy : R := (den R y : R)
  have hdx0 : dx ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have hdy0 : dy ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have hdvd : dx ∣ dy := by
    rw [UniqueFactorizationMonoid.dvd_iff_multiplicity_le hdx0 hdy0]
    intro q hq
    have hm := three_mul_multiplicity_den_x_eq_two_mul_multiplicity_den_y W h hq
    change 3 * multiplicity q dx = 2 * multiplicity q dy at hm
    omega
  obtain ⟨d, hd⟩ := hdvd
  have hd0 : d ≠ 0 := right_ne_zero_of_mul (hd ▸ hdy0)
  have hassoc32 := associated_den_x_cube_den_y_sq W h
  change Associated (dx ^ 3) (dy ^ 2) at hassoc32
  obtain ⟨u, hu⟩ := hassoc32
  have hdx_sq : Associated dx (d ^ 2) := ⟨u, mul_left_cancel₀ (pow_ne_zero 2 hdx0) <| by
    rw [hd] at hu
    linear_combination hu⟩
  have hdy_cube : Associated dy (d ^ 3) := by
    rw [hd]
    simpa only [pow_succ] using hdx_sq.mul_right d
  exact ⟨d, hd0, hdx_sq, hdy_cube⟩

end UFDDenominators

section RatDenominators

variable (W : WeierstrassCurve ℤ) {x y : ℚ}

/-- For a rational point `(x, y)` of an integral Weierstrass curve `W : WeierstrassCurve ℤ`, the
natural denominators satisfy `x.den ^ 3 = y.den ^ 2`. -/
theorem den_x_cube_eq_den_y_sq (h : (W.baseChange ℚ).toAffine.Equation x y) :
    x.den ^ 3 = y.den ^ 2 := by
  have hassoc := Int.associated_iff_natAbs.mp (associated_den_x_cube_den_y_sq W h)
  simpa only [Int.natAbs_pow, Rat.isFractionRingDen] using hassoc

/-- For a rational point `(x, y)` of an integral Weierstrass curve `W : WeierstrassCurve ℤ`, there
exists a unique positive natural number `d` such that `x.den = d ^ 2` and `y.den = d ^ 3`. -/
theorem existsUnique_pos_den_eq_sq_and_den_eq_cube
    (h : (W.baseChange ℚ).toAffine.Equation x y) :
    ∃! d : ℕ, 0 < d ∧ x.den = d ^ 2 ∧ y.den = d ^ 3 := by
  obtain ⟨d₀, hd₀, hdx, hdy⟩ := exists_associated_den_sq_and_associated_den_cube W h
  refine ⟨d₀.natAbs, ⟨Int.natAbs_pos.mpr hd₀, ?_, ?_⟩, ?_⟩
  · simpa only [Int.natAbs_pow, Rat.isFractionRingDen] using Int.associated_iff_natAbs.mp hdx
  · simpa only [Int.natAbs_pow, Rat.isFractionRingDen] using Int.associated_iff_natAbs.mp hdy
  · rintro d' ⟨-, hx', -⟩
    have hx₀ : x.den = d₀.natAbs ^ 2 := by
      simpa only [Int.natAbs_pow, Rat.isFractionRingDen] using Int.associated_iff_natAbs.mp hdx
    have hsq : d' ^ 2 = d₀.natAbs ^ 2 := hx'.symm.trans hx₀
    exact (sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp hsq

/-- The canonical positive root denominator `d : ℕ` of a rational solution `(x, y)` of an integral
Weierstrass curve `W : WeierstrassCurve ℤ`, satisfying `d ^ 2 = x.den` and `d ^ 3 = y.den`. -/
@[expose] noncomputable def pointRootDen (h : (W.baseChange ℚ).toAffine.Equation x y) : ℕ :=
  (existsUnique_pos_den_eq_sq_and_den_eq_cube W h).choose

/-- Definitional unfolding of `PaperLib.WeierstrassCurve.pointRootDen`. -/
theorem pointRootDen_def (h : (W.baseChange ℚ).toAffine.Equation x y) :
    pointRootDen W h = (existsUnique_pos_den_eq_sq_and_den_eq_cube W h).choose :=
  rfl

/-- The root denominator `pointRootDen W h` is strictly positive. -/
theorem pointRootDen_pos (h : (W.baseChange ℚ).toAffine.Equation x y) :
    0 < pointRootDen W h :=
  (existsUnique_pos_den_eq_sq_and_den_eq_cube W h).choose_spec.1.1

/-- The square of the root denominator `pointRootDen W h` equals `x.den`. -/
@[simp, grind =]
theorem pointRootDen_sq (h : (W.baseChange ℚ).toAffine.Equation x y) :
    pointRootDen W h ^ 2 = x.den :=
  (existsUnique_pos_den_eq_sq_and_den_eq_cube W h).choose_spec.1.2.1.symm

/-- The cube of the root denominator `pointRootDen W h` equals `y.den`. -/
@[simp, grind =]
theorem pointRootDen_cube (h : (W.baseChange ℚ).toAffine.Equation x y) :
    pointRootDen W h ^ 3 = y.den :=
  (existsUnique_pos_den_eq_sq_and_den_eq_cube W h).choose_spec.1.2.2.symm

/-- `pointRootDen W h` agrees with the exact integer square root `x.den.sqrt`. -/
theorem pointRootDen_eq_sqrt (h : (W.baseChange ℚ).toAffine.Equation x y) :
    pointRootDen W h = x.den.sqrt := by
  rw [← pointRootDen_sq W h, sq, Nat.sqrt_eq]

/-- Helper identifying `IsLocalization.IsInteger ℤ q` with `q.den = 1` for `q : ℚ`. -/
private lemma isInteger_int_iff_den_eq_one (q : ℚ) :
    IsLocalization.IsInteger ℤ q ↔ q.den = 1 := by
  rw [← IsFractionRing.isUnit_den_iff, Int.isUnit_iff_natAbs_eq, Rat.isFractionRingDen]

/-- `pointRootDen W h = 1` if and only if the `x`-coordinate is an integer. -/
@[simp, grind =]
theorem pointRootDen_eq_one_iff (h : (W.baseChange ℚ).toAffine.Equation x y) :
    pointRootDen W h = 1 ↔ IsLocalization.IsInteger ℤ x := by
  rw [isInteger_int_iff_den_eq_one, ← pointRootDen_sq W h]
  have hpos := pointRootDen_pos W h
  exact ⟨fun h1 ↦ by rw [h1, one_pow], fun hsq ↦ by nlinarith⟩

/-- `pointRootDen W h = 1` if and only if the `y`-coordinate is an integer. -/
theorem pointRootDen_eq_one_iff_isInteger_y (h : (W.baseChange ℚ).toAffine.Equation x y) :
    pointRootDen W h = 1 ↔ IsLocalization.IsInteger ℤ y :=
  (pointRootDen_eq_one_iff W h).trans (isInteger_x_iff_isInteger_y_of_equation W h)

/-- Both `x.num.natAbs` and `y.num.natAbs` are coprime to `pointRootDen W h`. -/
theorem coprime_num_pointRootDen (h : (W.baseChange ℚ).toAffine.Equation x y) :
    x.num.natAbs.Coprime (pointRootDen W h) ∧ y.num.natAbs.Coprime (pointRootDen W h) := by
  have hx := x.reduced
  have hy := y.reduced
  rw [← pointRootDen_sq W h, Nat.coprime_pow_right_iff (by decide : 0 < 2)] at hx
  rw [← pointRootDen_cube W h, Nat.coprime_pow_right_iff (by decide : 0 < 3)] at hy
  exact ⟨hx, hy⟩

/-- Canonical lowest-terms presentation `x = x.num / d²` and `y = y.num / d³` in terms of
`d = pointRootDen W h`. -/
theorem eq_num_div_pointRootDen_sq_and_cube (h : (W.baseChange ℚ).toAffine.Equation x y) :
    x = x.num / (pointRootDen W h : ℚ) ^ 2 ∧ y = y.num / (pointRootDen W h : ℚ) ^ 3 := by
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← Rat.num_div_den x]
    rw [← pointRootDen_sq W h, Nat.cast_pow]
  · conv_lhs => rw [← Rat.num_div_den y]
    rw [← pointRootDen_cube W h, Nat.cast_pow]

end RatDenominators

/-! ### 4. Exact Structure and Uniqueness of Non-Integral Rational Torsion Points -/

section NonIntegralTorsion

/-- Exact characterization of a non-integral rational torsion point `(x, y)` on an integral
Weierstrass model `W : WeierstrassCurve ℤ`: the point has additive order `2`, denominators
`x.den = 4` and `y.den = 8`, `W.a₁` is odd, and `u = 4x` is an odd integer satisfying
`u³ + b₂ u² + 8 b₄ u + 16 b₆ = 0`. -/
theorem non_isInteger_torsion_spec {W : WeierstrassCurve ℤ} {x y : ℚ}
    (hns : (W.baseChange ℚ).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some _ _ hns))
    (hx : ¬ IsLocalization.IsInteger ℤ x) :
    addOrderOf (Affine.Point.some _ _ hns) = 2 ∧
      x.den = 4 ∧ y.den = 8 ∧ Odd W.a₁ ∧
      ∃ u : ℤ, Odd u ∧ (u : ℚ) = 4 * x ∧
        u ^ 3 + W.b₂ * u ^ 2 + 8 * W.b₄ * u + 16 * W.b₆ = 0 := by
  rcases isInteger_or_order_two_of_torsion_rat hns htor with ⟨hx_int, -⟩ | ⟨hord2, hx4, -⟩
  · exact absurd hx_int hx
  have hdvd4_int : (den ℤ x : ℤ) ∣ 4 := by
    refine IsFractionRing.den_dvd_iff_isInteger_mul.mpr ?_
    simpa only [map_ofNat] using hx4
  have hdvd4 : x.den ∣ 4 := by
    rw [← Rat.isFractionRingDen x, ← Int.natCast_dvd_natCast, Int.natAbs_dvd]
    exact hdvd4_int
  have hd_pos : 0 < pointRootDen W hns.left := pointRootDen_pos W hns.left
  have hd_ne_one : pointRootDen W hns.left ≠ 1 :=
    mt (pointRootDen_eq_one_iff W hns.left).mp hx
  have hd_sq_le : pointRootDen W hns.left ^ 2 ≤ 4 := by
    rw [pointRootDen_sq W hns.left]
    exact Nat.le_of_dvd (by decide) hdvd4
  have hd_le : pointRootDen W hns.left ≤ 2 := by nlinarith
  have hd_eq : pointRootDen W hns.left = 2 := by omega
  have hx_den : x.den = 4 := by
    rw [← pointRootDen_sq W hns.left, hd_eq]
    rfl
  have hy_den : y.den = 8 := by
    rw [← pointRootDen_cube W hns.left, hd_eq]
    rfl
  obtain ⟨u, hu_cast⟩ := hx4
  have hu : (u : ℚ) = 4 * x := hu_cast
  have hu_odd : Odd u := by
    rw [← Int.not_even_iff_odd]
    rintro ⟨k, rfl⟩
    have hk2 : IsLocalization.IsInteger ℤ (algebraMap ℤ ℚ 2 * x) :=
      ⟨k, by simp only [eq_intCast, Int.cast_add, Int.cast_ofNat] at hu_cast ⊢; linarith⟩
    have hdvd2_int : (den ℤ x : ℤ) ∣ 2 := IsFractionRing.den_dvd_iff_isInteger_mul.mpr hk2
    have hdvd2 : x.den ∣ 2 := by
      rw [← Rat.isFractionRingDen x, ← Int.natCast_dvd_natCast, Int.natAbs_dvd]
      exact hdvd2_int
    have hle2 : x.den ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    omega
  have hψ₂ : (W.baseChange ℚ).ψ₂.evalEval x y = 0 :=
    (addOrderOf_eq_two_iff_evalEval_ψ₂_eq_zero (W.baseChange ℚ) hns).mp hord2
  have hΨ : (W.baseChange ℚ).Ψ₂Sq.eval x = 0 := by
    rw [← evalEval_ψ₂_sq (W.baseChange ℚ) hns.left, hψ₂, zero_pow two_ne_zero]
  rw [WeierstrassCurve.Ψ₂Sq] at hΨ
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, baseChange,
    map_b₂, map_b₄, map_b₆, eq_intCast] at hΨ
  have hu_eq_rat :
      (u : ℚ) ^ 3 + (W.b₂ : ℚ) * (u : ℚ) ^ 2 + 8 * (W.b₄ : ℚ) * (u : ℚ) + 16 * (W.b₆ : ℚ) = 0 := by
    rw [hu]
    linear_combination 16 * hΨ
  have hu_eq : u ^ 3 + W.b₂ * u ^ 2 + 8 * W.b₄ * u + 16 * W.b₆ = 0 := by
    exact_mod_cast hu_eq_rat
  have ha₁_odd : Odd W.a₁ := by
    rw [← Int.not_even_iff_odd]
    rintro ⟨k, hk⟩
    obtain ⟨m, rfl⟩ := hu_odd
    have hpar : 2 ∣ (1 : ℤ) :=
      ⟨-(4 * m ^ 3 + 6 * m ^ 2 + 3 * m + 2 * (k ^ 2 + W.a₂) * (2 * m + 1) ^ 2 +
          4 * W.b₄ * (2 * m + 1) + 8 * W.b₆), by
        have hb₂ : W.b₂ = 4 * (k ^ 2 + W.a₂) := by rw [WeierstrassCurve.b₂, hk]; ring
        linear_combination hu_eq - (2 * m + 1) ^ 2 * hb₂⟩
    omega
  exact ⟨hord2, hx_den, hy_den, ha₁_odd, u, hu_odd, hu, hu_eq⟩

/-- When `W.a₁` is even, every nonzero rational torsion point of `W : WeierstrassCurve ℤ` has both
coordinates integral. -/
theorem isInteger_of_torsion_of_even_a₁ {W : WeierstrassCurve ℤ} (ha₁ : Even W.a₁) {x y : ℚ}
    (hns : (W.baseChange ℚ).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some _ _ hns)) :
    IsLocalization.IsInteger ℤ x ∧ IsLocalization.IsInteger ℤ y := by
  have hx : IsLocalization.IsInteger ℤ x := by
    by_contra hx_not
    obtain ⟨-, -, -, ha₁_odd, -⟩ := non_isInteger_torsion_spec hns htor hx_not
    obtain ⟨k, hk⟩ := ha₁
    obtain ⟨m, hm⟩ := ha₁_odd
    omega
  exact ⟨hx, W.isInteger_y_of_equation_of_isInteger_x hns.left hx⟩

/-- On an elliptic curve over `ℚ` given by an integral Weierstrass model `W : WeierstrassCurve ℤ`
with `Even W.a₁`, every nonzero torsion point lies in `W.integralPoints`. -/
theorem torsion_mem_integralPoints_of_even_a₁ {W : WeierstrassCurve ℤ}
    [(W.baseChange ℚ).IsElliptic] (ha₁ : Even W.a₁)
    {P : (W.baseChange ℚ).toAffine.Point}
    (hP : P ∈ AddCommGroup.torsion (W.baseChange ℚ).toAffine.Point) (hne : P ≠ 0) :
    P ∈ W.integralPoints := by
  obtain ⟨x, y, hns, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hne
  have htor : IsOfFinAddOrder (Affine.Point.some _ _ hns) :=
    (AddCommGroup.mem_torsion _).mp hP
  obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := isInteger_of_torsion_of_even_a₁ ha₁ hns htor
  rw [W.some_mem_integralPoints_iff]
  exact ⟨x₀, y₀, hx₀.symm, hy₀.symm⟩

/-- On an elliptic curve over `ℚ` given by an integral Weierstrass model `W : WeierstrassCurve ℤ`
with `Even W.a₁`, the torsion subgroup is contained in `insert 0 W.integralPoints`. -/
theorem torsion_subset_insert_zero_integralPoints_of_even_a₁ {W : WeierstrassCurve ℤ}
    [(W.baseChange ℚ).IsElliptic] (ha₁ : Even W.a₁) :
    (AddCommGroup.torsion (W.baseChange ℚ).toAffine.Point : Set _) ⊆
      insert 0 W.integralPoints := by
  intro P hP
  by_cases h0 : P = 0
  · exact Set.mem_insert_iff.mpr (Or.inl h0)
  · exact Set.mem_insert_of_mem 0 (torsion_mem_integralPoints_of_even_a₁ ha₁ hP h0)

/-- An integral Weierstrass model `W : WeierstrassCurve ℤ` admits **at most one** non-integral
rational torsion point. -/
theorem eq_of_torsion_of_not_isInteger {W : WeierstrassCurve ℤ} {x₁ y₁ x₂ y₂ : ℚ}
    (hns₁ : (W.baseChange ℚ).toAffine.Nonsingular x₁ y₁)
    (hns₂ : (W.baseChange ℚ).toAffine.Nonsingular x₂ y₂)
    (htor₁ : IsOfFinAddOrder (Affine.Point.some _ _ hns₁))
    (htor₂ : IsOfFinAddOrder (Affine.Point.some _ _ hns₂))
    (hx₁ : ¬ IsLocalization.IsInteger ℤ x₁)
    (hx₂ : ¬ IsLocalization.IsInteger ℤ x₂) :
    (Affine.Point.some _ _ hns₁ : (W.baseChange ℚ).toAffine.Point) =
      Affine.Point.some _ _ hns₂ := by
  obtain ⟨hord₁, -, -, -, u₁, hu₁_odd, hu₁, heq₁⟩ := non_isInteger_torsion_spec hns₁ htor₁ hx₁
  obtain ⟨hord₂, -, -, -, u₂, hu₂_odd, hu₂, heq₂⟩ := non_isInteger_torsion_spec hns₂ htor₂ hx₂
  have hfac : (u₁ - u₂) * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 + W.b₂ * (u₁ + u₂) + 8 * W.b₄) = 0 := by
    linear_combination heq₁ - heq₂
  have hodd_fac : u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 + W.b₂ * (u₁ + u₂) + 8 * W.b₄ ≠ 0 := by
    intro hzero
    obtain ⟨m₁, rfl⟩ := hu₁_odd
    obtain ⟨m₂, rfl⟩ := hu₂_odd
    have hpar : 2 ∣ (1 : ℤ) :=
      ⟨-(2 * m₁ ^ 2 + 2 * m₁ + 2 * m₁ * m₂ + m₁ + m₂ + 2 * m₂ ^ 2 + 2 * m₂ + 1 +
          W.b₂ * (m₁ + m₂ + 1) + 4 * W.b₄), by linear_combination hzero⟩
    omega
  have hu_eq : u₁ = u₂ := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hodd_fac)
  have hx_eq : x₁ = x₂ := by
    have h4 : (4 : ℚ) * x₁ = 4 * x₂ := by rw [← hu₁, ← hu₂, hu_eq]
    linarith
  have hψ₁ : (W.baseChange ℚ).ψ₂.evalEval x₁ y₁ = 0 :=
    (addOrderOf_eq_two_iff_evalEval_ψ₂_eq_zero (W.baseChange ℚ) hns₁).mp hord₁
  have hψ₂ : (W.baseChange ℚ).ψ₂.evalEval x₂ y₂ = 0 :=
    (addOrderOf_eq_two_iff_evalEval_ψ₂_eq_zero (W.baseChange ℚ) hns₂).mp hord₂
  rw [WeierstrassCurve.ψ₂, Affine.evalEval_polynomialY] at hψ₁ hψ₂
  have hy_eq : y₁ = y₂ := by
    rw [hx_eq] at hψ₁
    linarith
  rw [Affine.Point.some.injEq]
  exact ⟨hx_eq, hy_eq⟩

/-- On an elliptic curve over `ℚ` given by an integral Weierstrass model `W : WeierstrassCurve ℤ`,
the set of nonzero non-integral rational torsion points is a subsingleton. -/
theorem subsingleton_torsion_diff_integralPoints (W : WeierstrassCurve ℤ)
    [(W.baseChange ℚ).IsElliptic] :
    ((AddCommGroup.torsion (W.baseChange ℚ).toAffine.Point : Set _) \
      insert 0 W.integralPoints).Subsingleton := by
  rintro P₁ ⟨hP₁, hnot₁⟩ P₂ ⟨hP₂, hnot₂⟩
  have hne₁ : P₁ ≠ 0 := fun h ↦ hnot₁ (Set.mem_insert_iff.mpr (Or.inl h))
  have hne₂ : P₂ ≠ 0 := fun h ↦ hnot₂ (Set.mem_insert_iff.mpr (Or.inl h))
  obtain ⟨x₁, y₁, hns₁, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hne₁
  obtain ⟨x₂, y₂, hns₂, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hne₂
  have hx₁ : ¬ IsLocalization.IsInteger ℤ x₁ := by
    intro hx₁_int
    obtain ⟨x₀, hx₀⟩ := hx₁_int
    obtain ⟨y₀, hy₀⟩ := W.isInteger_y_of_equation_of_isInteger_x hns₁.left ⟨x₀, hx₀⟩
    apply hnot₁ (Set.mem_insert_of_mem 0 _)
    rw [W.some_mem_integralPoints_iff]
    exact ⟨x₀, y₀, hx₀.symm, hy₀.symm⟩
  have hx₂ : ¬ IsLocalization.IsInteger ℤ x₂ := by
    intro hx₂_int
    obtain ⟨x₀, hx₀⟩ := hx₂_int
    obtain ⟨y₀, hy₀⟩ := W.isInteger_y_of_equation_of_isInteger_x hns₂.left ⟨x₀, hx₀⟩
    apply hnot₂ (Set.mem_insert_of_mem 0 _)
    rw [W.some_mem_integralPoints_iff]
    exact ⟨x₀, y₀, hx₀.symm, hy₀.symm⟩
  exact eq_of_torsion_of_not_isInteger hns₁ hns₂
    ((AddCommGroup.mem_torsion _).mp hP₁) ((AddCommGroup.mem_torsion _).mp hP₂) hx₁ hx₂

end NonIntegralTorsion

/-! ### Concrete Elliptic Witness (`nonIntegralTwoTorsionCurve`) -/

section ConcreteWitness

/-- The integral Weierstrass curve `y² + x y + y = x³ + 2 x² - 3 x - 1` (`Δ = 3025 = 5² · 11²`),
whose rational `2`-torsion points consist of the unique non-integral torsion point `(-1/4, -3/8)`
together with the two integral `2`-torsion points `(1, -1)` and `(-3, 1)`. -/
@[expose] def nonIntegralTwoTorsionCurve : WeierstrassCurve ℤ :=
  ⟨1, 2, 1, -3, -1⟩

/-- Definitional unfolding of `PaperLib.WeierstrassCurve.nonIntegralTwoTorsionCurve`. -/
theorem nonIntegralTwoTorsionCurve_def :
    nonIntegralTwoTorsionCurve = (⟨1, 2, 1, -3, -1⟩ : WeierstrassCurve ℤ) :=
  rfl

/-- The discriminant of `nonIntegralTwoTorsionCurve` (`y² + x y + y = x³ + 2 x² - 3 x - 1`) equals
`3025 = 5² · 11²`. -/
@[simp]
theorem Δ_nonIntegralTwoTorsionCurve : nonIntegralTwoTorsionCurve.Δ = 3025 := by
  norm_num [nonIntegralTwoTorsionCurve_def, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- The rational base change of `nonIntegralTwoTorsionCurve` is an elliptic curve (`Δ = 3025 ≠ 0`).
-/
scoped instance instIsEllipticBaseChangeNonIntegralTwoTorsionCurve :
    (nonIntegralTwoTorsionCurve.baseChange ℚ).IsElliptic where
  isUnit := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, Δ_nonIntegralTwoTorsionCurve]

/-- Equation certificate for `(-1/4, -3/8)` on `nonIntegralTwoTorsionCurve` over `ℚ`. -/
theorem equation_nonIntegralTwoTorsionCoords :
    (nonIntegralTwoTorsionCurve.baseChange ℚ).toAffine.Equation (-1 / 4) (-3 / 8) := by
  rw [Affine.equation_iff]
  norm_num [nonIntegralTwoTorsionCurve_def, WeierstrassCurve.baseChange]

/-- Equation certificate for `(1, -1)` on `nonIntegralTwoTorsionCurve` over `ℤ`. -/
theorem equation_integralTwoTorsionCoords :
    nonIntegralTwoTorsionCurve.toAffine.Equation 1 (-1) := by
  rw [Affine.equation_iff]
  norm_num [nonIntegralTwoTorsionCurve_def]

/-- Equation certificate for `(-3, 1)` on `nonIntegralTwoTorsionCurve` over `ℤ`. -/
theorem equation_secondIntegralTwoTorsionCoords :
    nonIntegralTwoTorsionCurve.toAffine.Equation (-3) 1 := by
  rw [Affine.equation_iff]
  norm_num [nonIntegralTwoTorsionCurve_def]

/-- The unique non-integral rational torsion point `(-1/4, -3/8)` on
`nonIntegralTwoTorsionCurve`. -/
@[expose] noncomputable def nonIntegralTwoTorsionPoint :
    (nonIntegralTwoTorsionCurve.baseChange ℚ).toAffine.Point :=
  .some (-1 / 4) (-3 / 8) (Affine.equation_iff_nonsingular.mp equation_nonIntegralTwoTorsionCoords)

/-- Definitional unfolding of `PaperLib.WeierstrassCurve.nonIntegralTwoTorsionPoint`. -/
theorem nonIntegralTwoTorsionPoint_def :
    nonIntegralTwoTorsionPoint = .some (-1 / 4) (-3 / 8)
      (Affine.equation_iff_nonsingular.mp equation_nonIntegralTwoTorsionCoords) :=
  rfl

/-- The first integral `2`-torsion point `(1, -1)` on `nonIntegralTwoTorsionCurve`. -/
@[expose] noncomputable def integralTwoTorsionPoint :
    (nonIntegralTwoTorsionCurve.baseChange ℚ).toAffine.Point :=
  .some 1 (-1) (Affine.equation_iff_nonsingular.mp
    ((nonIntegralTwoTorsionCurve.equation_baseChange_iff_intCast (x := 1) (y := -1)).mpr
      equation_integralTwoTorsionCoords))

/-- Definitional unfolding of `PaperLib.WeierstrassCurve.integralTwoTorsionPoint`. -/
theorem integralTwoTorsionPoint_def :
    integralTwoTorsionPoint = .some 1 (-1) (Affine.equation_iff_nonsingular.mp
      ((nonIntegralTwoTorsionCurve.equation_baseChange_iff_intCast (x := 1) (y := -1)).mpr
        equation_integralTwoTorsionCoords)) :=
  rfl

/-- The second integral `2`-torsion point `(-3, 1)` on `nonIntegralTwoTorsionCurve`. -/
@[expose] noncomputable def secondIntegralTwoTorsionPoint :
    (nonIntegralTwoTorsionCurve.baseChange ℚ).toAffine.Point :=
  .some (-3) 1 (Affine.equation_iff_nonsingular.mp
    ((nonIntegralTwoTorsionCurve.equation_baseChange_iff_intCast (x := -3) (y := 1)).mpr
      equation_secondIntegralTwoTorsionCoords))

/-- Definitional unfolding of `PaperLib.WeierstrassCurve.secondIntegralTwoTorsionPoint`. -/
theorem secondIntegralTwoTorsionPoint_def :
    secondIntegralTwoTorsionPoint = .some (-3) 1 (Affine.equation_iff_nonsingular.mp
      ((nonIntegralTwoTorsionCurve.equation_baseChange_iff_intCast (x := -3) (y := 1)).mpr
        equation_secondIntegralTwoTorsionCoords)) :=
  rfl

/-- `nonIntegralTwoTorsionPoint` has exact additive order `2`. -/
theorem addOrderOf_nonIntegralTwoTorsionPoint :
    addOrderOf nonIntegralTwoTorsionPoint = 2 := by
  rw [nonIntegralTwoTorsionPoint, addOrderOf_eq_two_iff_evalEval_ψ₂_eq_zero,
    WeierstrassCurve.ψ₂, Affine.evalEval_polynomialY]
  norm_num [nonIntegralTwoTorsionCurve_def, WeierstrassCurve.baseChange]

/-- `integralTwoTorsionPoint` has exact additive order `2`. -/
theorem addOrderOf_integralTwoTorsionPoint :
    addOrderOf integralTwoTorsionPoint = 2 := by
  rw [integralTwoTorsionPoint, addOrderOf_eq_two_iff_evalEval_ψ₂_eq_zero,
    WeierstrassCurve.ψ₂, Affine.evalEval_polynomialY]
  norm_num [nonIntegralTwoTorsionCurve_def, WeierstrassCurve.baseChange]

/-- `secondIntegralTwoTorsionPoint` has exact additive order `2`. -/
theorem addOrderOf_secondIntegralTwoTorsionPoint :
    addOrderOf secondIntegralTwoTorsionPoint = 2 := by
  rw [secondIntegralTwoTorsionPoint, addOrderOf_eq_two_iff_evalEval_ψ₂_eq_zero,
    WeierstrassCurve.ψ₂, Affine.evalEval_polynomialY]
  norm_num [nonIntegralTwoTorsionCurve_def, WeierstrassCurve.baseChange]

/-- `nonIntegralTwoTorsionPoint` does not belong to `nonIntegralTwoTorsionCurve.integralPoints`. -/
theorem nonIntegralTwoTorsionPoint_notMem_integralPoints :
    nonIntegralTwoTorsionPoint ∉ nonIntegralTwoTorsionCurve.integralPoints := by
  rw [nonIntegralTwoTorsionPoint, nonIntegralTwoTorsionCurve.some_mem_integralPoints_iff]
  rintro ⟨x₀, -, hx₀, -⟩
  have h4 : (4 : ℤ) * x₀ = -1 := by
    have hq : (4 : ℚ) * (x₀ : ℚ) = -1 := by linarith
    exact_mod_cast hq
  omega

/-- `integralTwoTorsionPoint` belongs to `nonIntegralTwoTorsionCurve.integralPoints`. -/
theorem integralTwoTorsionPoint_mem_integralPoints :
    integralTwoTorsionPoint ∈ nonIntegralTwoTorsionCurve.integralPoints := by
  rw [integralTwoTorsionPoint, nonIntegralTwoTorsionCurve.some_mem_integralPoints_iff]
  exact ⟨1, -1, by norm_num, by norm_num⟩

/-- `secondIntegralTwoTorsionPoint` belongs to `nonIntegralTwoTorsionCurve.integralPoints`. -/
theorem secondIntegralTwoTorsionPoint_mem_integralPoints :
    secondIntegralTwoTorsionPoint ∈ nonIntegralTwoTorsionCurve.integralPoints := by
  rw [secondIntegralTwoTorsionPoint, nonIntegralTwoTorsionCurve.some_mem_integralPoints_iff]
  exact ⟨-3, 1, by norm_num, by norm_num⟩

/-- `nonIntegralTwoTorsionPoint` and `integralTwoTorsionPoint` are distinct. -/
theorem nonIntegralTwoTorsionPoint_ne_integralTwoTorsionPoint :
    nonIntegralTwoTorsionPoint ≠ integralTwoTorsionPoint := by
  intro h
  exact nonIntegralTwoTorsionPoint_notMem_integralPoints
    (h ▸ integralTwoTorsionPoint_mem_integralPoints)

/-- `nonIntegralTwoTorsionPoint` and `secondIntegralTwoTorsionPoint` are distinct. -/
theorem nonIntegralTwoTorsionPoint_ne_secondIntegralTwoTorsionPoint :
    nonIntegralTwoTorsionPoint ≠ secondIntegralTwoTorsionPoint := by
  intro h
  exact nonIntegralTwoTorsionPoint_notMem_integralPoints
    (h ▸ secondIntegralTwoTorsionPoint_mem_integralPoints)

/-- `integralTwoTorsionPoint` and `secondIntegralTwoTorsionPoint` are distinct. -/
theorem integralTwoTorsionPoint_ne_secondIntegralTwoTorsionPoint :
    integralTwoTorsionPoint ≠ secondIntegralTwoTorsionPoint := by
  rw [integralTwoTorsionPoint_def, secondIntegralTwoTorsionPoint_def, ne_eq,
    Affine.Point.some.injEq]
  norm_num

/-- The root denominator of `(-1/4, -3/8)` on `nonIntegralTwoTorsionCurve` is `2`. -/
@[simp]
theorem pointRootDen_nonIntegralTwoTorsionCoords :
    pointRootDen nonIntegralTwoTorsionCurve equation_nonIntegralTwoTorsionCoords = 2 := by
  rw [pointRootDen_eq_sqrt]
  have hden : ((-1 / 4 : ℚ)).den = 4 := by norm_num
  rw [hden]
  exact Nat.sqrt_eq 2

/-- The root denominator of `(1, -1)` on `nonIntegralTwoTorsionCurve` is `1`. -/
@[simp]
theorem pointRootDen_integralTwoTorsionCoords :
    pointRootDen nonIntegralTwoTorsionCurve
      ((nonIntegralTwoTorsionCurve.equation_baseChange_iff_intCast (x := 1) (y := -1)).mpr
        equation_integralTwoTorsionCoords) = 1 := by
  rw [pointRootDen_eq_sqrt]
  norm_num

/-- Non-vacuity and sharpness witness: there exists an elliptic integral Weierstrass curve over `ℤ`
carrying both a nonzero torsion point outside `W.integralPoints` and a nonzero torsion point inside
`W.integralPoints`. -/
theorem exists_elliptic_torsion_notMem_integralPoints :
    ∃ (W : WeierstrassCurve ℤ) (hE : (W.baseChange ℚ).IsElliptic)
      (P Q : (W.baseChange ℚ).toAffine.Point),
      P ∈ AddCommGroup.torsion (W.baseChange ℚ).toAffine.Point ∧ P ≠ 0 ∧
        P ∉ @integralPoints W hE ∧
      Q ∈ AddCommGroup.torsion (W.baseChange ℚ).toAffine.Point ∧ Q ≠ 0 ∧
        Q ∈ @integralPoints W hE := by
  refine ⟨nonIntegralTwoTorsionCurve, inferInstance,
    nonIntegralTwoTorsionPoint, integralTwoTorsionPoint, ?_, ?_,
    nonIntegralTwoTorsionPoint_notMem_integralPoints, ?_, ?_,
    integralTwoTorsionPoint_mem_integralPoints⟩
  · rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    exact ⟨2, by decide,
      addOrderOf_nonIntegralTwoTorsionPoint ▸ addOrderOf_nsmul_eq_zero nonIntegralTwoTorsionPoint⟩
  · exact Affine.Point.some_ne_zero _
  · rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    exact ⟨2, by decide,
      addOrderOf_integralTwoTorsionPoint ▸ addOrderOf_nsmul_eq_zero integralTwoTorsionPoint⟩
  · exact Affine.Point.some_ne_zero _

end ConcreteWitness

end PaperLib.WeierstrassCurve

end
