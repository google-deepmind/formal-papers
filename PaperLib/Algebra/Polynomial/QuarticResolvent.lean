module

public import PaperLib.Algebra.Polynomial.QuarticDiscriminant
public import Mathlib.Algebra.CubicDiscriminant

/-!
# Quartic Resolvent Cubics, Euler–Cayley Pairings, and Ferrari Quadratic Factorization

Building on `PaperLib.Algebra.Polynomial.QuarticDiscriminant`, this module defines the classical
$(I, J)$ invariant resolvent cubic (`Polynomial.quarticResolventCubic`,
`Polynomial.quarticPolyResolventCubic`) and the depressed Ferrari--Euler resolvent cubic
(`Polynomial.ferrariResolventCubic`), proves their cubic discriminant formulas, affine
change-of-variable equivalence, and Euler--Cayley root-pairing factorizations, and establishes
Tschirnhaus depression and Ferrari's factorization of depressed monic quartics into pairs of monic
quadratics.

## Main declarations

- `Polynomial.quarticResolventCubic`, `Polynomial.quarticPolyResolventCubic`,
  `Polynomial.ferrariResolventCubic`
- `Polynomial.discr_quarticResolventCubic`, `Polynomial.discr_quarticPolyResolventCubic`,
  `Polynomial.discr_ferrariResolventCubic`,
  `Polynomial.comp_toPoly_quarticResolventCubic_depressed`
- `Polynomial.toPoly_quarticResolventCubic_of_roots`,
  `Polynomial.toPoly_quarticPolyResolventCubic_C_mul_prod_X_sub_C`,
  `Polynomial.toPoly_quarticPolyResolventCubic_prod_X_sub_C`
- `Polynomial.mul_four_sq_depressed_quartic_eq`,
  `Polynomial.monic_quartic_comp_X_sub_C_quarter`,
  `Polynomial.depressed_quartic_eq_mul_quadratics_of_ferrari_root`,
  `Polynomial.exists_ne_zero_eval_sq_ferrariResolventCubic_eq_zero`,
  `Polynomial.exists_depressed_quartic_eq_mul_monic_quadratics`

## References

* Avinash Khare, Ayhan Duzgun, Avadh Saxena, *Explicit Kink Solutions in Several One-Parameter
  Family of Higher Order Field Theory Models*, arXiv:2103.05145 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Polynomial

section ResolventDefs

variable {R : Type*} [Ring R]

/-- The classical $(I, J)$ resolvent cubic $X^3 - 3 I X + J$ associated with a quartic coefficient
tuple $(a_4, a_3, a_2, a_1, a_0)$ over a ring $R$. -/
def quarticResolventCubic (a₄ a₃ a₂ a₁ a₀ : R) : Cubic R :=
  ⟨1, 0, -3 * quarticI a₄ a₃ a₂ a₁ a₀, quarticJ a₄ a₃ a₂ a₁ a₀⟩

/-- Definitional unfolding of `Polynomial.quarticResolventCubic` as
`⟨1, 0, -3 * quarticI a₄ a₃ a₂ a₁ a₀, quarticJ a₄ a₃ a₂ a₁ a₀⟩`. -/
lemma quarticResolventCubic_def (a₄ a₃ a₂ a₁ a₀ : R) :
    quarticResolventCubic a₄ a₃ a₂ a₁ a₀ =
      ⟨1, 0, -3 * quarticI a₄ a₃ a₂ a₁ a₀, quarticJ a₄ a₃ a₂ a₁ a₀⟩ := rfl

/-- The Ferrari--Euler resolvent cubic $X^3 + 2 p X^2 + (p^2 - 4 r) X - q^2$ associated with a
depressed monic quartic $X^4 + p X^2 + q X + r$ over a ring $R$. -/
def ferrariResolventCubic (p q r : R) : Cubic R := ⟨1, 2 * p, p ^ 2 - 4 * r, -q ^ 2⟩

/-- Definitional unfolding of `Polynomial.ferrariResolventCubic` as
`⟨1, 2 * p, p ^ 2 - 4 * r, -q ^ 2⟩`. -/
lemma ferrariResolventCubic_def (p q r : R) :
    ferrariResolventCubic p q r = ⟨1, 2 * p, p ^ 2 - 4 * r, -q ^ 2⟩ := rfl

/-- The $(I, J)$ resolvent cubic associated with $p \in R[X]$ via its coefficients in degrees
$4, 3, 2, 1, 0$. -/
def quarticPolyResolventCubic (p : R[X]) : Cubic R :=
  quarticResolventCubic (p.coeff 4) (p.coeff 3) (p.coeff 2) (p.coeff 1) (p.coeff 0)

/-- Definitional unfolding of `Polynomial.quarticPolyResolventCubic` in terms of the coefficients of
`p` in degrees `4, 3, 2, 1, 0`. -/
lemma quarticPolyResolventCubic_def (p : R[X]) :
    p.quarticPolyResolventCubic =
      quarticResolventCubic (p.coeff 4) (p.coeff 3) (p.coeff 2) (p.coeff 1) (p.coeff 0) := rfl

/-- The $(I, J)$ resolvent cubic of `Polynomial.quarticPoly a₄ a₃ a₂ a₁ a₀` equals
`Polynomial.quarticResolventCubic a₄ a₃ a₂ a₁ a₀`. -/
@[simp, grind =] lemma quarticPolyResolventCubic_quarticPoly (a₄ a₃ a₂ a₁ a₀ : R) :
    (quarticPoly a₄ a₃ a₂ a₁ a₀).quarticPolyResolventCubic =
      quarticResolventCubic a₄ a₃ a₂ a₁ a₀ := by
  simp [quarticPolyResolventCubic_def]

end ResolventDefs

section ResolventCommRing

variable {R : Type*} [CommRing R]

/-- Polynomial expansion of `Polynomial.quarticResolventCubic`:
$(1, 0, -3 I, J) \mapsto X^3 - 3 I X + J$. -/
theorem toPoly_quarticResolventCubic (a₄ a₃ a₂ a₁ a₀ : R) :
    (quarticResolventCubic a₄ a₃ a₂ a₁ a₀).toPoly =
      X ^ 3 - C (3 * quarticI a₄ a₃ a₂ a₁ a₀) * X + C (quarticJ a₄ a₃ a₂ a₁ a₀) := by
  simp only [quarticResolventCubic_def, Cubic.toPoly, C_0, C_1, C_neg, C_mul, C_ofNat]; ring1

/-- Polynomial expansion of `Polynomial.ferrariResolventCubic`:
$(1, 2 p, p^2 - 4 r, -q^2) \mapsto X^3 + 2 p X^2 + (p^2 - 4 r) X - q^2$. -/
theorem toPoly_ferrariResolventCubic (p q r : R) :
    (ferrariResolventCubic p q r).toPoly =
      X ^ 3 + C (2 * p) * X ^ 2 + C (p ^ 2 - 4 * r) * X - C (q ^ 2) := by
  simp only [ferrariResolventCubic_def, Cubic.toPoly, C_1, C_neg]; ring1

/-- Over any commutative ring $R$, the cubic discriminant of `Polynomial.quarticResolventCubic`
equals $27^2$ times `Polynomial.quarticDisc`. -/
theorem discr_quarticResolventCubic (a₄ a₃ a₂ a₁ a₀ : R) :
    (quarticResolventCubic a₄ a₃ a₂ a₁ a₀).discr = 27 ^ 2 * quarticDisc a₄ a₃ a₂ a₁ a₀ := by
  have hsyz := twenty_seven_mul_quarticDisc a₄ a₃ a₂ a₁ a₀
  simp only [quarticResolventCubic_def, Cubic.discr]
  linear_combination -27 * hsyz

/-- The discriminant of `Polynomial.quarticPolyResolventCubic` equals $27^2$ times
`Polynomial.quarticPolyDisc`. -/
theorem discr_quarticPolyResolventCubic (p : R[X]) :
    p.quarticPolyResolventCubic.discr = 27 ^ 2 * p.quarticPolyDisc := by
  rw [quarticPolyResolventCubic_def, quarticPolyDisc_def]
  exact discr_quarticResolventCubic _ _ _ _ _

/-- Over any commutative ring $R$, the cubic discriminant of `Polynomial.ferrariResolventCubic`
equals `Polynomial.quarticDisc` evaluated at $(1, 0, p, q, r)$. -/
theorem discr_ferrariResolventCubic (p q r : R) :
    (ferrariResolventCubic p q r).discr = quarticDisc 1 0 p q r := by
  simp only [ferrariResolventCubic_def, Cubic.discr, quarticDisc_depressed]; ring1

/-- Affine change of variables $Y = 3 X + 2 p$ relating the $(I, J)$ resolvent cubic of a depressed
monic quartic $X^4 + p X^2 + q X + r$ to $27$ times `Polynomial.ferrariResolventCubic`. -/
theorem comp_toPoly_quarticResolventCubic_depressed (p q r : R) :
    (quarticResolventCubic 1 0 p q r).toPoly.comp (C 3 * X + C (2 * p)) =
      C 27 * (ferrariResolventCubic p q r).toPoly := by
  rw [toPoly_quarticResolventCubic, toPoly_ferrariResolventCubic, quarticI_depressed,
    quarticJ_depressed]
  simp only [add_comp, sub_comp, mul_comp, pow_comp, ofNat_comp, C_comp, X_comp, C_add, C_sub,
    C_mul, C_pow, C_ofNat]
  ring1

/-- Euler--Cayley root-pairing factorization of `Polynomial.quarticResolventCubic` for a factored
quartic $a_4 (X - r_1)(X - r_2)(X - r_3)(X - r_4)$ over any commutative ring $R$. -/
theorem toPoly_quarticResolventCubic_of_roots (a₄ r₁ r₂ r₃ r₄ : R) :
    (quarticResolventCubic a₄
      (-a₄ * (r₁ + r₂ + r₃ + r₄))
      (a₄ * (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄))
      (-a₄ * (r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄))
      (a₄ * (r₁ * r₂ * r₃ * r₄))).toPoly =
      (X - C (a₄ * (2 * (r₁ * r₂ + r₃ * r₄) - (r₁ * r₃ + r₂ * r₄) - (r₁ * r₄ + r₂ * r₃)))) *
      (X - C (a₄ * (2 * (r₁ * r₃ + r₂ * r₄) - (r₁ * r₂ + r₃ * r₄) - (r₁ * r₄ + r₂ * r₃)))) *
      (X - C (a₄ * (2 * (r₁ * r₄ + r₂ * r₃) - (r₁ * r₂ + r₃ * r₄) - (r₁ * r₃ + r₂ * r₄)))) := by
  rw [toPoly_quarticResolventCubic, quarticI_def, quarticJ_def]
  simp only [C_add, C_sub, C_mul, C_neg, C_pow, C_ofNat]; ring1

/-- Euler--Cayley root-pairing factorization of `Polynomial.quarticPolyResolventCubic` for
$a_4 (X - r_1)(X - r_2)(X - r_3)(X - r_4)$. -/
theorem toPoly_quarticPolyResolventCubic_C_mul_prod_X_sub_C (a₄ r₁ r₂ r₃ r₄ : R) :
    (C a₄ * (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄)).quarticPolyResolventCubic.toPoly =
      (X - C (a₄ * (2 * (r₁ * r₂ + r₃ * r₄) - (r₁ * r₃ + r₂ * r₄) - (r₁ * r₄ + r₂ * r₃)))) *
      (X - C (a₄ * (2 * (r₁ * r₃ + r₂ * r₄) - (r₁ * r₂ + r₃ * r₄) - (r₁ * r₄ + r₂ * r₃)))) *
      (X - C (a₄ * (2 * (r₁ * r₄ + r₂ * r₃) - (r₁ * r₂ + r₃ * r₄) - (r₁ * r₃ + r₂ * r₄)))) := by
  rw [C_mul_prod_four_X_sub_C_eq, quarticPolyResolventCubic_quarticPoly,
    toPoly_quarticResolventCubic_of_roots]

/-- Monic Euler--Cayley root-pairing factorization of `Polynomial.quarticPolyResolventCubic`. -/
theorem toPoly_quarticPolyResolventCubic_prod_X_sub_C (r₁ r₂ r₃ r₄ : R) :
    ((X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄)).quarticPolyResolventCubic.toPoly =
      (X - C (2 * (r₁ * r₂ + r₃ * r₄) - (r₁ * r₃ + r₂ * r₄) - (r₁ * r₄ + r₂ * r₃))) *
      (X - C (2 * (r₁ * r₃ + r₂ * r₄) - (r₁ * r₂ + r₃ * r₄) - (r₁ * r₄ + r₂ * r₃))) *
      (X - C (2 * (r₁ * r₄ + r₂ * r₃) - (r₁ * r₂ + r₃ * r₄) - (r₁ * r₃ + r₂ * r₄))) := by
  simpa using toPoly_quarticPolyResolventCubic_C_mul_prod_X_sub_C 1 r₁ r₂ r₃ r₄

/-- Universal ring-level Ferrari identity expressing $4 s^2 (X^4 + p X^2 + q X + r)$ as a product
of two quadratic polynomials minus the evaluation of `Polynomial.ferrariResolventCubic` at $s^2$. -/
theorem mul_four_sq_depressed_quartic_eq (p q r s : R) :
    C (4 * s ^ 2) * (X ^ 4 + C p * X ^ 2 + C q * X + C r) =
      (C (2 * s) * X ^ 2 + C (2 * s ^ 2) * X + C (s ^ 3 + p * s - q)) *
        (C (2 * s) * X ^ 2 - C (2 * s ^ 2) * X + C (s ^ 3 + p * s + q)) -
        C ((ferrariResolventCubic p q r).toPoly.eval (s ^ 2)) := by
  rw [toPoly_ferrariResolventCubic]
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X, eval_C, C_add, C_sub,
    C_mul, C_pow, C_ofNat]; ring1

end ResolventCommRing

section FerrariField

variable {K : Type*} [Field K]

/-- Tschirnhaus depression of a monic quartic over a field $K$ with $\mathrm{char}(K) \neq 2$:
substituting $X - b_3 / 4$ eliminates the cubic term. -/
theorem monic_quartic_comp_X_sub_C_quarter [NeZero (2 : K)] (b₃ b₂ b₁ b₀ : K) :
    (X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀).comp (X - C (b₃ / 4)) =
      X ^ 4 + C (b₂ - 3 * b₃ ^ 2 / 8) * X ^ 2 +
        C (b₁ - b₃ * b₂ / 2 + b₃ ^ 3 / 8) * X +
        C (b₀ - b₃ * b₁ / 4 + b₃ ^ 2 * b₂ / 16 - 3 * b₃ ^ 4 / 256) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := by have h := pow_ne_zero 2 h2; norm_num at h; exact h
  have h8 : (8 : K) ≠ 0 := by have h := pow_ne_zero 3 h2; norm_num at h; exact h
  have h16 : (16 : K) ≠ 0 := by have h := pow_ne_zero 4 h2; norm_num at h; exact h
  have h256 : (256 : K) ≠ 0 := by have h := pow_ne_zero 8 h2; norm_num at h; exact h
  rw [show X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ = quarticPoly 1 b₃ b₂ b₁ b₀ by
      simp [quarticPoly_def],
    show X ^ 4 + C (b₂ - 3 * b₃ ^ 2 / 8) * X ^ 2 + C (b₁ - b₃ * b₂ / 2 + b₃ ^ 3 / 8) * X +
      C (b₀ - b₃ * b₁ / 4 + b₃ ^ 2 * b₂ / 16 - 3 * b₃ ^ 4 / 256) =
      quarticPoly 1 0 (b₂ - 3 * b₃ ^ 2 / 8) (b₁ - b₃ * b₂ / 2 + b₃ ^ 3 / 8)
        (b₀ - b₃ * b₁ / 4 + b₃ ^ 2 * b₂ / 16 - 3 * b₃ ^ 4 / 256) by simp [quarticPoly_def],
    sub_eq_add_neg, ← C_neg, quarticPoly_comp_X_add_C, quarticPoly_eq_iff]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> (field_simp; ring1)

/-- Ferrari's quadratic factorization of a depressed monic quartic over a field $K$ with
$\mathrm{char}(K) \neq 2$: if $s \neq 0$ and $s^2$ is a root of
`Polynomial.ferrariResolventCubic`, then $X^4 + p X^2 + q X + r$ factors into two explicit monic
quadratics. -/
theorem depressed_quartic_eq_mul_quadratics_of_ferrari_root [NeZero (2 : K)] {p q r s : K}
    (hs : s ≠ 0) (hroot : (ferrariResolventCubic p q r).toPoly.eval (s ^ 2) = 0) :
    X ^ 4 + C p * X ^ 2 + C q * X + C r =
      (X ^ 2 + C s * X + C ((s ^ 3 + p * s - q) / (2 * s))) *
        (X ^ 2 - C s * X + C ((s ^ 3 + p * s + q) / (2 * s))) := by
  have h2s : 2 * s ≠ 0 := mul_ne_zero (NeZero.ne (2 : K)) hs
  have h4s : 4 * s ^ 2 ≠ 0 := by
    have hsq : 4 * s ^ 2 = (2 * s) * (2 * s) := by ring1
    exact hsq ▸ mul_ne_zero h2s h2s
  have hmul := mul_four_sq_depressed_quartic_eq p q r s
  rw [hroot, C_0, sub_zero] at hmul
  apply mul_left_cancel₀ (C_ne_zero.mpr h4s)
  rw [hmul, ← show C (2 * s) * C ((s ^ 3 + p * s - q) / (2 * s)) = C (s ^ 3 + p * s - q) by
      rw [← C_mul, mul_div_cancel₀ _ h2s],
    ← show C (2 * s) * C ((s ^ 3 + p * s + q) / (2 * s)) = C (s ^ 3 + p * s + q) by
      rw [← C_mul, mul_div_cancel₀ _ h2s],
    show C (4 * s ^ 2) = C (2 * s) * C (2 * s) by rw [← C_mul]; exact congr_arg C (by ring1),
    show C (2 * s ^ 2) = C (2 * s) * C s by rw [← C_mul]; exact congr_arg C (by ring1)]
  ring1

/-- Over an algebraically closed field $K$ of arbitrary characteristic, for any $p, q, r \in K$
with $q \neq 0$, there exists $s \in K \setminus \{0\}$ such that $s^2$ is a root of
`Polynomial.ferrariResolventCubic`. -/
theorem exists_ne_zero_eval_sq_ferrariResolventCubic_eq_zero [IsAlgClosed K]
    {p q r : K} (hq : q ≠ 0) :
    ∃ s : K, s ≠ 0 ∧ (ferrariResolventCubic p q r).toPoly.eval (s ^ 2) = 0 := by
  have hdeg : (ferrariResolventCubic p q r).toPoly.degree = 3 :=
    Cubic.degree_of_a_ne_zero one_ne_zero
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ (by rw [hdeg]; decide)
  have hz_ne : z ≠ 0 := by
    rintro rfl
    rw [IsRoot.def, toPoly_ferrariResolventCubic] at hz
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hz
    exact hq ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by linear_combination -hz))
  have hdeg_sq : (X ^ 2 - C z : K[X]).degree = 2 := degree_X_pow_sub_C (by decide) z
  obtain ⟨s, hs_root⟩ := IsAlgClosed.exists_root (X ^ 2 - C z) (by rw [hdeg_sq]; decide)
  have hs_sq : s ^ 2 = z := by
    rwa [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hs_root
  exact ⟨s, by rintro rfl; exact hz_ne (by rw [← hs_sq]; ring1), by rwa [hs_sq]⟩

/-- Over an algebraically closed field $K$ of arbitrary characteristic, every depressed monic
quartic $X^4 + p X^2 + q X + r$ factors into two monic quadratics
$(X^2 + s X + c_0)(X^2 - s X + d_0)$ with opposite linear coefficients. -/
theorem exists_depressed_quartic_eq_mul_monic_quadratics [IsAlgClosed K] (p q r : K) :
    ∃ s c₀ d₀ : K,
      X ^ 4 + C p * X ^ 2 + C q * X + C r =
        (X ^ 2 + C s * X + C c₀) * (X ^ 2 - C s * X + C d₀) := by
  set f : K[X] := quarticPoly 1 0 p q r
  obtain ⟨r₁, r₂, r₃, r₄, -, hprod⟩ := exists_eq_C_mul_prod_four_roots_of_splits
    (natDegree_quarticPoly_of_ne_zero one_ne_zero 0 p q r) (IsAlgClosed.splits f)
  rw [coeff_quarticPoly_four] at hprod
  have hmatch : quarticPoly 1 0 p q r =
      quarticPoly 1 (-(r₁ + r₂ + r₃ + r₄))
        (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄)
        (-(r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄))
        (r₁ * r₂ * r₃ * r₄) := by
    rw [← prod_four_X_sub_C_eq]; simpa only [C_1, one_mul] using hprod
  obtain ⟨-, hsum, -, -, -⟩ := (quarticPoly_eq_iff _ _ _ _ _ _ _ _ _ _).mp hmatch
  have hc : C (r₃ + r₄) = C (-(r₁ + r₂)) := congr_arg C (by linear_combination hsum)
  refine ⟨-(r₁ + r₂), r₁ * r₂, r₃ * r₄, ?_⟩
  calc X ^ 4 + C p * X ^ 2 + C q * X + C r
      = f := by simp only [f, quarticPoly_def, C_1, C_0]; ring1
    _ = (X - C r₁) * (X - C r₂) * ((X - C r₃) * (X - C r₄)) := by
      simpa only [C_1, one_mul, mul_assoc] using hprod
    _ = (X ^ 2 + C (-(r₁ + r₂)) * X + C (r₁ * r₂)) *
          (X ^ 2 - C (-(r₁ + r₂)) * X + C (r₃ * r₄)) := by
      rw [show (X - C r₁) * (X - C r₂) = X ^ 2 + C (-(r₁ + r₂)) * X + C (r₁ * r₂) by
          simp only [C_neg, C_add, C_mul]; ring1,
        show (X - C r₃) * (X - C r₄) = X ^ 2 - C (r₃ + r₄) * X + C (r₃ * r₄) by
          simp only [C_add, C_mul]; ring1, hc]

end FerrariField

end Polynomial
