module

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Schur and von Neumann Stability Polynomials, Quadratic Criteria, and Two-Step Recurrences

Classical root-stability hierarchy for polynomials over $\mathbb{C}$-algebras, exact real quadratic
criteria, two-step scalar recurrence boundedness, and reciprocal spatial root splitting, proved
under standard Lean axioms:

1. **Stability hierarchy**: `LinearMultistep.IsSchurPolynomial` ($|\zeta| < 1$) implies
   `LinearMultistep.SatisfiesDahlquistRootCondition`, which implies
   `LinearMultistep.IsVonNeumannPolynomial` ($|\zeta| \le 1$).
2. **Real quadratic criteria**: for `LinearMultistep.quadraticStabilityPoly`
   $P_{b, c}(X) = X^2 - 2 b X + c$ ($b, c \in \mathbb{R}$), exact algebraic characterizations of
   Schur stability, von Neumann stability, and the Dahlquist root condition.
3. **Two-step recurrence boundedness**: uniform boundedness of all solutions of
   $u_{n + 2} - 2 b u_{n + 1} + c u_n = 0$ on $\mathbb{N}$ is equivalent to the Dahlquist root
   condition on $X^2 - 2 b X + c$ over both $\mathbb{C}$ and $\mathbb{R}$.
4. **Reciprocal spatial quadratics**: when $\kappa^2 - 2 b \kappa + 1 = 0$ has no unit-circle
   roots, there exists a root with $0 < |\kappa| < 1$ and $\kappa \ne \kappa^{-1}$, and bounded
   half-line solutions equal $\varphi_0 \kappa^m$.

## Main declarations

- `LinearMultistep.IsSchurPolynomial`, `LinearMultistep.IsVonNeumannPolynomial`,
  `LinearMultistep.IsSchurPolynomial.satisfiesDahlquistRootCondition`,
  `LinearMultistep.SatisfiesDahlquistRootCondition.isVonNeumannPolynomial`,
  `LinearMultistep.IsSchurPolynomial.isVonNeumannPolynomial`.
- `LinearMultistep.quadraticStabilityPoly`, `LinearMultistep.monic_quadraticStabilityPoly`,
  `LinearMultistep.natDegree_quadraticStabilityPoly`,
  `LinearMultistep.aeval_quadraticStabilityPoly`,
  `LinearMultistep.derivative_quadraticStabilityPoly`.
- `LinearMultistep.isSchurPolynomial_quadraticStabilityPoly_iff`,
  `LinearMultistep.satisfiesDahlquistRootCondition_quadraticStabilityPoly_iff`,
  `LinearMultistep.isVonNeumannPolynomial_quadraticStabilityPoly_iff`,
  `LinearMultistep.satisfiesDahlquistRootCondition_quadraticStabilityPoly_of_abs_lt_one`,
  `LinearMultistep.satisfiesDahlquistRootCondition_quadraticStabilityPoly_one_iff`,
  `LinearMultistep.norm_eq_one_of_quadratic_one`,
  `LinearMultistep.forall_norm_eq_one_quadratic_one_iff`.
- `LinearMultistep.bounded_twoStep_complex_iff_satisfiesDahlquistRootCondition`,
  `LinearMultistep.bounded_twoStep_iff_satisfiesDahlquistRootCondition`.
- `LinearMultistep.exists_subUnit_root_of_no_unit_root`,
  `LinearMultistep.eq_pow_of_bounded_right_twoStep`,
  `LinearMultistep.eq_pow_of_bounded_left_twoStep`.
- `LinearMultistep.exists_satisfiesDahlquistRootCondition_not_isSchurPolynomial`,
  `LinearMultistep.exists_isVonNeumannPolynomial_not_satisfiesDahlquistRootCondition`.

## References

- J. J. H. Miller, *On the location of zeros of certain classes of polynomials with applications
  to numerical analysis*, J. Inst. Math. Appl. **8** (1971), 397–406.
- J. C. Strikwerda, *Finite Difference Schemes and Partial Differential Equations*, Wadsworth &
  Brooks/Cole, 1989.
- B. Gustafsson, H.-O. Kreiss, and A. Sundström, *Stability theory of difference approximations
  for mixed initial boundary value problems. II*, Math. Comp. **26** (1972), 649–686.
* Allison M. Carson, Jeffrey W. Banks, William D. Henshaw, Donald W. Schwendeman, *High-order
  Accurate Implicit-Explicit Time-Stepping Schemes for Wave Equations on Overset Grids*,
  arXiv:2404.14592 (2024) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace LinearMultistep

/-! ### 1. Schur and von Neumann Polynomial Predicates -/

/-- A polynomial over an $R$-algebra structure on $\mathbb{C}$ is a *Schur polynomial* if every
complex root lies strictly inside the open unit disk ($|\zeta| < 1$). -/
def IsSchurPolynomial {R : Type*} [CommSemiring R] [Algebra R ℂ] (P : R[X]) : Prop :=
  ∀ ζ : ℂ, aeval ζ P = 0 → ‖ζ‖ < 1

/-- Definitional unfolding of `IsSchurPolynomial`. -/
theorem isSchurPolynomial_def {R : Type*} [CommSemiring R] [Algebra R ℂ] (P : R[X]) :
    IsSchurPolynomial P = (∀ ζ : ℂ, aeval ζ P = 0 → ‖ζ‖ < 1) := by rfl

/-- Characterization of `IsSchurPolynomial` via complex roots strictly inside the unit disk. -/
theorem isSchurPolynomial_iff {R : Type*} [CommSemiring R] [Algebra R ℂ] {P : R[X]} :
    IsSchurPolynomial P ↔ ∀ ζ : ℂ, aeval ζ P = 0 → ‖ζ‖ < 1 := by rfl

/-- A polynomial over an $R$-algebra structure on $\mathbb{C}$ is a *von Neumann polynomial* if
every complex root lies in the closed unit disk ($|\zeta| \le 1$). -/
def IsVonNeumannPolynomial {R : Type*} [CommSemiring R] [Algebra R ℂ] (P : R[X]) : Prop :=
  ∀ ζ : ℂ, aeval ζ P = 0 → ‖ζ‖ ≤ 1

/-- Definitional unfolding of `IsVonNeumannPolynomial`. -/
theorem isVonNeumannPolynomial_def {R : Type*} [CommSemiring R] [Algebra R ℂ] (P : R[X]) :
    IsVonNeumannPolynomial P = (∀ ζ : ℂ, aeval ζ P = 0 → ‖ζ‖ ≤ 1) := by rfl

/-- Characterization of `IsVonNeumannPolynomial` via complex roots in the closed unit disk. -/
theorem isVonNeumannPolynomial_iff {R : Type*} [CommSemiring R] [Algebra R ℂ] {P : R[X]} :
    IsVonNeumannPolynomial P ↔ ∀ ζ : ℂ, aeval ζ P = 0 → ‖ζ‖ ≤ 1 := by rfl

/-- Every Schur polynomial satisfies the Dahlquist root condition. -/
theorem IsSchurPolynomial.satisfiesDahlquistRootCondition {R : Type*} [CommSemiring R]
    [Algebra R ℂ] {P : R[X]} (h : IsSchurPolynomial P) : SatisfiesDahlquistRootCondition P := by
  rw [satisfiesDahlquistRootCondition_iff]
  exact fun ζ hζ ↦ ⟨(h ζ hζ).le, fun heq ↦ absurd heq (h ζ hζ).ne⟩

/-- Every polynomial satisfying the Dahlquist root condition is a von Neumann polynomial. -/
theorem SatisfiesDahlquistRootCondition.isVonNeumannPolynomial {R : Type*} [CommSemiring R]
    [Algebra R ℂ] {P : R[X]} (h : SatisfiesDahlquistRootCondition P) :
    IsVonNeumannPolynomial P := by
  rw [isVonNeumannPolynomial_iff]
  exact fun ζ hζ ↦ (satisfiesDahlquistRootCondition_iff.mp h ζ hζ).1

/-- Every Schur polynomial is a von Neumann polynomial. -/
theorem IsSchurPolynomial.isVonNeumannPolynomial {R : Type*} [CommSemiring R] [Algebra R ℂ]
    {P : R[X]} (h : IsSchurPolynomial P) : IsVonNeumannPolynomial P :=
  h.satisfiesDahlquistRootCondition.isVonNeumannPolynomial

/-! ### 2. Monic Quadratic Stability Polynomial $X^2 - 2 b X + c$ -/

/-- The monic quadratic characteristic polynomial $P_{b, c}(X) = X^2 - 2 b X + c$ associated with
the two-step linear recurrence $u_{n + 2} - 2 b u_{n + 1} + c u_n = 0$. -/
noncomputable def quadraticStabilityPoly {R : Type*} [CommRing R] (b c : R) : R[X] :=
  X ^ 2 - C (2 * b) * X + C c

/-- Definitional unfolding of `quadraticStabilityPoly`. -/
theorem quadraticStabilityPoly_def {R : Type*} [CommRing R] (b c : R) :
    quadraticStabilityPoly b c = X ^ 2 - C (2 * b) * X + C c := by rfl

private lemma degree_linear_tail_lt_two {R : Type*} [CommRing R] (b c : R) :
    (-C (2 * b) * X + C c).degree < ((2 : ℕ) : WithBot ℕ) := by
  refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ (lt_of_le_of_lt degree_C_le (by decide)))
  rw [neg_mul, degree_neg]
  exact lt_of_le_of_lt (degree_mul_le _ _)
    (lt_of_le_of_lt (add_le_add degree_C_le degree_X_le) (by decide))

/-- `quadraticStabilityPoly b c` is monic over every commutative ring. -/
theorem monic_quadraticStabilityPoly {R : Type*} [CommRing R] (b c : R) :
    (quadraticStabilityPoly b c).Monic := by
  have hrew : quadraticStabilityPoly b c = X ^ 2 + (-C (2 * b) * X + C c) := by
    rw [quadraticStabilityPoly_def]; ring
  rw [hrew]
  exact monic_X_pow_add (degree_linear_tail_lt_two b c)

/-- Over any nontrivial commutative ring, `quadraticStabilityPoly b c` has `natDegree` $2$. -/
theorem natDegree_quadraticStabilityPoly {R : Type*} [CommRing R] [Nontrivial R] (b c : R) :
    (quadraticStabilityPoly b c).natDegree = 2 := by
  have hrew : quadraticStabilityPoly b c = X ^ 2 + (-C (2 * b) * X + C c) := by
    rw [quadraticStabilityPoly_def]; ring
  have hlt : (-C (2 * b) * X + C c).degree < (X ^ 2 : R[X]).degree := by
    simpa [degree_X_pow] using degree_linear_tail_lt_two b c
  have hdeg : (X ^ 2 + (-C (2 * b) * X + C c)).degree = ((2 : ℕ) : WithBot ℕ) := by
    rw [degree_add_eq_left_of_degree_lt hlt, degree_X_pow]
  rw [hrew, natDegree_eq_of_degree_eq_some hdeg]

/-- Evaluation of `quadraticStabilityPoly b c` in any $R$-algebra $S$. -/
@[simp, grind =]
theorem aeval_quadraticStabilityPoly {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (b c : R) (ζ : S) :
    aeval ζ (quadraticStabilityPoly b c) =
      ζ ^ 2 - 2 * algebraMap R S b * ζ + algebraMap R S c := by
  simp [quadraticStabilityPoly, map_mul, map_ofNat]

/-- Evaluation of `quadraticStabilityPoly b c` in $R$. -/
@[simp, grind =]
theorem eval_quadraticStabilityPoly {R : Type*} [CommRing R] (b c x : R) :
    (quadraticStabilityPoly b c).eval x = x ^ 2 - 2 * b * x + c := by
  simp [quadraticStabilityPoly]

/-- Formal derivative of `quadraticStabilityPoly b c`. -/
@[simp]
theorem derivative_quadraticStabilityPoly {R : Type*} [CommRing R] (b c : R) :
    (quadraticStabilityPoly b c).derivative = C 2 * X - C (2 * b) := by
  rw [quadraticStabilityPoly_def]
  simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_mul, derivative_C,
    derivative_X, zero_mul, zero_add, mul_one, add_zero]
  norm_num

/-! ### 3. Exact Miller–Strikwerda Criteria for Real Quadratics -/

private lemma algebraMap_real_complex (x : ℝ) : algebraMap ℝ ℂ x = (x : ℂ) := by
  rw [Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]

private lemma aeval_quadratic_real_eq_zero_of_nonneg {b c : ℝ} (hdisc : 0 ≤ b ^ 2 - c) (ζ : ℂ) :
    aeval ζ (quadraticStabilityPoly b c) = 0 ↔
      ζ = ((b + √(b ^ 2 - c) : ℝ) : ℂ) ∨ ζ = ((b - √(b ^ 2 - c) : ℝ) : ℂ) := by
  set d : ℝ := √(b ^ 2 - c)
  have hd : d ^ 2 = b ^ 2 - c := Real.sq_sqrt hdisc
  have hc_eq : (c : ℂ) = (b : ℂ) ^ 2 - (d : ℂ) ^ 2 := by
    exact_mod_cast (by linarith : c = b ^ 2 - d ^ 2)
  have hfac : aeval ζ (quadraticStabilityPoly b c) =
      (ζ - ((b + d : ℝ) : ℂ)) * (ζ - ((b - d : ℝ) : ℂ)) := by
    rw [aeval_quadraticStabilityPoly, algebraMap_real_complex, algebraMap_real_complex, hc_eq]
    push_cast
    ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma aeval_quadratic_real_eq_zero_of_neg {b c : ℝ} (hdisc : b ^ 2 - c < 0) (ζ : ℂ) :
    aeval ζ (quadraticStabilityPoly b c) = 0 ↔
      ζ = (b : ℂ) + (√(c - b ^ 2) : ℂ) * Complex.I ∨
        ζ = (b : ℂ) - (√(c - b ^ 2) : ℂ) * Complex.I := by
  set s : ℝ := √(c - b ^ 2)
  have hs : s ^ 2 = c - b ^ 2 := Real.sq_sqrt (by linarith)
  have hc_eq : (c : ℂ) = (b : ℂ) ^ 2 + (s : ℂ) ^ 2 := by
    exact_mod_cast (by linarith : c = b ^ 2 + s ^ 2)
  have hfac : aeval ζ (quadraticStabilityPoly b c) =
      (ζ - ((b : ℂ) + (s : ℂ) * Complex.I)) * (ζ - ((b : ℂ) - (s : ℂ) * Complex.I)) := by
    rw [aeval_quadraticStabilityPoly, algebraMap_real_complex, algebraMap_real_complex, hc_eq]
    calc ζ ^ 2 - 2 * (b : ℂ) * ζ + ((b : ℂ) ^ 2 + (s : ℂ) ^ 2)
        = (ζ - (b : ℂ)) ^ 2 - (s : ℂ) ^ 2 * (-1) := by ring
      _ = (ζ - (b : ℂ)) ^ 2 - (s : ℂ) ^ 2 * Complex.I ^ 2 := by rw [Complex.I_sq]
      _ = (ζ - ((b : ℂ) + (s : ℂ) * Complex.I)) *
            (ζ - ((b : ℂ) - (s : ℂ) * Complex.I)) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma sq_norm_add_mul_I (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
  have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  rw [hre, him]
  ring

private lemma max_abs_roots_lt_one_iff {b c d : ℝ} (hd0 : 0 ≤ d) (hd2 : d ^ 2 = b ^ 2 - c) :
    (|b + d| < 1 ∧ |b - d| < 1) ↔ |c| < 1 ∧ |b| < (1 + c) / 2 := by
  rw [abs_lt, abs_lt, abs_lt, abs_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    constructor
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  · rintro ⟨⟨hc1, hc2⟩, ⟨hb1, hb2⟩⟩
    have hbm1 : b < 1 := by linarith
    have hbp1 : -1 < b := by linarith
    have hd_lt_sub : d < 1 - b := by nlinarith
    have hd_lt_add : d < 1 + b := by nlinarith
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma max_abs_roots_le_one_iff {b c d : ℝ} (hd0 : 0 ≤ d) (hd2 : d ^ 2 = b ^ 2 - c) :
    (|b + d| ≤ 1 ∧ |b - d| ≤ 1) ↔ |c| ≤ 1 ∧ |b| ≤ (1 + c) / 2 := by
  rw [abs_le, abs_le, abs_le, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    constructor
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  · rintro ⟨⟨hc1, hc2⟩, ⟨hb1, hb2⟩⟩
    have hbm1 : b ≤ 1 := by linarith
    have hbp1 : -1 ≤ b := by linarith
    have hd_le_sub : d ≤ 1 - b := by nlinarith
    have hd_le_add : d ≤ 1 + b := by nlinarith
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Exact Schur–Cohn / Miller criterion for real monic quadratics: all complex roots of
$X^2 - 2 b X + c$ satisfy $|\zeta| < 1$ if and only if $|c| < 1$ and $|b| < (1 + c) / 2$. -/
theorem isSchurPolynomial_quadraticStabilityPoly_iff (b c : ℝ) :
    IsSchurPolynomial (quadraticStabilityPoly b c) ↔ |c| < 1 ∧ |b| < (1 + c) / 2 := by
  rw [isSchurPolynomial_iff]
  rcases le_or_gt 0 (b ^ 2 - c) with hdisc | hdisc
  · have hroots : (∀ ζ : ℂ, aeval ζ (quadraticStabilityPoly b c) = 0 → ‖ζ‖ < 1) ↔
        |b + √(b ^ 2 - c)| < 1 ∧ |b - √(b ^ 2 - c)| < 1 := by
      constructor
      · intro h
        have h1 := h ((b + √(b ^ 2 - c) : ℝ) : ℂ)
          ((aeval_quadratic_real_eq_zero_of_nonneg hdisc _).mpr (Or.inl rfl))
        have h2 := h ((b - √(b ^ 2 - c) : ℝ) : ℂ)
          ((aeval_quadratic_real_eq_zero_of_nonneg hdisc _).mpr (Or.inr rfl))
        rw [Complex.norm_real, Real.norm_eq_abs] at h1 h2
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩ ζ hζ
        rcases (aeval_quadratic_real_eq_zero_of_nonneg hdisc ζ).mp hζ with rfl | rfl
        · rwa [Complex.norm_real, Real.norm_eq_abs]
        · rwa [Complex.norm_real, Real.norm_eq_abs]
    rw [hroots]
    exact max_abs_roots_lt_one_iff (Real.sqrt_nonneg _) (Real.sq_sqrt hdisc)
  · set s : ℝ := √(c - b ^ 2)
    have hs2 : s ^ 2 = c - b ^ 2 := Real.sq_sqrt (by linarith)
    let ζ₁ : ℂ := (b : ℂ) + (s : ℂ) * Complex.I
    let ζ₂ : ℂ := (b : ℂ) - (s : ℂ) * Complex.I
    have hnorm1 : ‖ζ₁‖ ^ 2 = c := by linarith [sq_norm_add_mul_I b s]
    have hnorm2 : ‖ζ₂‖ ^ 2 = c := by
      have hrew : ζ₂ = (b : ℂ) + ((-s : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew]; linarith [sq_norm_add_mul_I b (-s)]
    constructor
    · intro h
      have hlt : ‖ζ₁‖ < 1 :=
        h ζ₁ ((aeval_quadratic_real_eq_zero_of_neg hdisc ζ₁).mpr (Or.inl rfl))
      have hc_lt_one : c < 1 := by nlinarith [norm_nonneg ζ₁]
      rw [abs_lt, abs_lt]
      exact ⟨⟨by nlinarith, hc_lt_one⟩, ⟨by nlinarith, by nlinarith⟩⟩
    · rintro ⟨hc, _⟩ ζ hζ
      have hc_lt_one : c < 1 := (abs_lt.mp hc).2
      rcases (aeval_quadratic_real_eq_zero_of_neg hdisc ζ).mp hζ with rfl | rfl
      · nlinarith [norm_nonneg ζ₁]
      · nlinarith [norm_nonneg ζ₂]

/-- Exact von Neumann criterion for real monic quadratics: all complex roots of
$X^2 - 2 b X + c$ satisfy $|\zeta| \le 1$ if and only if $|c| \le 1$ and $|b| \le (1 + c) / 2$. -/
theorem isVonNeumannPolynomial_quadraticStabilityPoly_iff (b c : ℝ) :
    IsVonNeumannPolynomial (quadraticStabilityPoly b c) ↔ |c| ≤ 1 ∧ |b| ≤ (1 + c) / 2 := by
  rw [isVonNeumannPolynomial_iff]
  rcases le_or_gt 0 (b ^ 2 - c) with hdisc | hdisc
  · have hroots : (∀ ζ : ℂ, aeval ζ (quadraticStabilityPoly b c) = 0 → ‖ζ‖ ≤ 1) ↔
        |b + √(b ^ 2 - c)| ≤ 1 ∧ |b - √(b ^ 2 - c)| ≤ 1 := by
      constructor
      · intro h
        have h1 := h ((b + √(b ^ 2 - c) : ℝ) : ℂ)
          ((aeval_quadratic_real_eq_zero_of_nonneg hdisc _).mpr (Or.inl rfl))
        have h2 := h ((b - √(b ^ 2 - c) : ℝ) : ℂ)
          ((aeval_quadratic_real_eq_zero_of_nonneg hdisc _).mpr (Or.inr rfl))
        rw [Complex.norm_real, Real.norm_eq_abs] at h1 h2
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩ ζ hζ
        rcases (aeval_quadratic_real_eq_zero_of_nonneg hdisc ζ).mp hζ with rfl | rfl
        · rwa [Complex.norm_real, Real.norm_eq_abs]
        · rwa [Complex.norm_real, Real.norm_eq_abs]
    rw [hroots]
    exact max_abs_roots_le_one_iff (Real.sqrt_nonneg _) (Real.sq_sqrt hdisc)
  · set s : ℝ := √(c - b ^ 2)
    have hs2 : s ^ 2 = c - b ^ 2 := Real.sq_sqrt (by linarith)
    let ζ₁ : ℂ := (b : ℂ) + (s : ℂ) * Complex.I
    let ζ₂ : ℂ := (b : ℂ) - (s : ℂ) * Complex.I
    have hnorm1 : ‖ζ₁‖ ^ 2 = c := by linarith [sq_norm_add_mul_I b s]
    have hnorm2 : ‖ζ₂‖ ^ 2 = c := by
      have hrew : ζ₂ = (b : ℂ) + ((-s : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew]; linarith [sq_norm_add_mul_I b (-s)]
    constructor
    · intro h
      have hle : ‖ζ₁‖ ≤ 1 :=
        h ζ₁ ((aeval_quadratic_real_eq_zero_of_neg hdisc ζ₁).mpr (Or.inl rfl))
      have hc_le_one : c ≤ 1 := by nlinarith [norm_nonneg ζ₁]
      rw [abs_le, abs_le]
      exact ⟨⟨by nlinarith, hc_le_one⟩, ⟨by nlinarith, by nlinarith⟩⟩
    · rintro ⟨hc, _⟩ ζ hζ
      have hc_le_one : c ≤ 1 := (abs_le.mp hc).2
      rcases (aeval_quadratic_real_eq_zero_of_neg hdisc ζ).mp hζ with rfl | rfl
      · nlinarith [norm_nonneg ζ₁]
      · nlinarith [norm_nonneg ζ₂]

private lemma exists_double_unit_root_quadratic_real_iff (b c : ℝ) :
    (∃ ζ : ℂ, aeval ζ (quadraticStabilityPoly b c) = 0 ∧ ‖ζ‖ = 1 ∧
      aeval ζ (quadraticStabilityPoly b c).derivative = 0) ↔ |b| = 1 ∧ c = 1 := by
  constructor
  · rintro ⟨ζ, hP, hnorm, hderiv⟩
    have hderiv' : 2 * ζ - 2 * (b : ℂ) = 0 := by
      simpa [derivative_quadraticStabilityPoly, map_mul] using hderiv
    have hζb : ζ = (b : ℂ) := by
      have hsub : 2 * (ζ - (b : ℂ)) = 0 := by linear_combination hderiv'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left two_ne_zero)
    subst hζb
    have hb_abs : |b| = 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hnorm
    have hb2 : b ^ 2 = 1 := by rw [← sq_abs, hb_abs, one_pow]
    have hP_real : b ^ 2 - 2 * b * b + c = 0 := by
      have hP' : ((b ^ 2 - 2 * b * b + c : ℝ) : ℂ) = 0 := by
        simpa [aeval_quadraticStabilityPoly] using hP
      exact Complex.ofReal_eq_zero.mp hP'
    exact ⟨hb_abs, by linarith⟩
  · rintro ⟨hb_abs, rfl⟩
    have hb2 : b ^ 2 = 1 := by rw [← sq_abs, hb_abs, one_pow]
    refine ⟨(b : ℂ), ?_, by simpa [Complex.norm_real, Real.norm_eq_abs] using hb_abs,
      by simp [derivative_quadraticStabilityPoly, map_mul]⟩
    rw [aeval_quadraticStabilityPoly, algebraMap_real_complex, algebraMap_real_complex]
    exact_mod_cast (by linarith : b ^ 2 - 2 * b * b + 1 = 0)

/-- Exact Dahlquist root-condition characterization for real monic quadratics
$X^2 - 2 b X + c$: the closed triangle $|c| \le 1$, $|b| \le (1 + c) / 2$ minus its two top
corners $(b, c) = (\pm 1, 1)$ where a double root sits on the unit circle. -/
theorem satisfiesDahlquistRootCondition_quadraticStabilityPoly_iff (b c : ℝ) :
    SatisfiesDahlquistRootCondition (quadraticStabilityPoly b c) ↔
      (|c| < 1 ∧ |b| ≤ (1 + c) / 2) ∨ (c = 1 ∧ |b| < 1) ∨ (c = -1 ∧ b = 0) := by
  have hsplit : SatisfiesDahlquistRootCondition (quadraticStabilityPoly b c) ↔
      IsVonNeumannPolynomial (quadraticStabilityPoly b c) ∧
        ¬ (∃ ζ : ℂ, aeval ζ (quadraticStabilityPoly b c) = 0 ∧ ‖ζ‖ = 1 ∧
            aeval ζ (quadraticStabilityPoly b c).derivative = 0) := by
    rw [satisfiesDahlquistRootCondition_iff, isVonNeumannPolynomial_iff]
    exact ⟨fun h ↦ ⟨fun ζ hζ ↦ (h ζ hζ).1, fun ⟨ζ, hζ, h1, hd⟩ ↦ (h ζ hζ).2 h1 hd⟩,
      fun ⟨hvn, hno⟩ ζ hζ ↦ ⟨hvn ζ hζ, fun h1 hd ↦ hno ⟨ζ, hζ, h1, hd⟩⟩⟩
  rw [hsplit, isVonNeumannPolynomial_quadraticStabilityPoly_iff,
    exists_double_unit_root_quadratic_real_iff]
  constructor
  · rintro ⟨⟨hc, hb⟩, hnot⟩
    rcases lt_or_eq_of_le hc with hclt | hceq
    · exact Or.inl ⟨hclt, hb⟩
    · rcases eq_or_eq_neg_of_abs_eq hceq with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, lt_of_le_of_ne (by linarith) fun hb1 ↦ hnot ⟨hb1, rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨rfl, abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg b))⟩)
  · rintro (⟨hclt, hb⟩ | ⟨rfl, hblt⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨hclt.le, hb⟩, fun ⟨_, hc1⟩ ↦ by subst hc1; norm_num at hclt⟩
    · exact ⟨⟨by norm_num, by linarith⟩, fun ⟨hb1, _⟩ ↦ by linarith⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, fun ⟨_, h1⟩ ↦ by norm_num at h1⟩

/-- Sufficient condition for the Dahlquist root condition on $X^2 - 2 b X + c$ when $|c| < 1$
and $|b| \le |1 + c| / 2$. -/
theorem satisfiesDahlquistRootCondition_quadraticStabilityPoly_of_abs_lt_one {b c : ℝ}
    (hc : |c| < 1) (hb : |b| ≤ |1 + c| / 2) :
    SatisfiesDahlquistRootCondition (quadraticStabilityPoly b c) := by
  rw [satisfiesDahlquistRootCondition_quadraticStabilityPoly_iff]
  rw [abs_of_pos (by linarith [(abs_lt.mp hc).1] : 0 < 1 + c)] at hb
  exact Or.inl ⟨hc, hb⟩

/-- Specialization of the Dahlquist root condition to the reciprocal real quadratic
$X^2 - 2 b X + 1$. -/
theorem satisfiesDahlquistRootCondition_quadraticStabilityPoly_one_iff (b : ℝ) :
    SatisfiesDahlquistRootCondition (quadraticStabilityPoly b 1) ↔ |b| < 1 := by
  rw [satisfiesDahlquistRootCondition_quadraticStabilityPoly_iff]
  refine ⟨?_, fun hb ↦ Or.inr (Or.inl ⟨rfl, hb⟩)⟩
  rintro (⟨h, _⟩ | ⟨_, hb⟩ | ⟨h, _⟩) <;> first | exact hb | norm_num at h

/-- Every complex root of $a^2 - 2 b a + 1 = 0$ with $b \in [-1, 1]$ lies on the unit circle. -/
theorem norm_eq_one_of_quadratic_one {b : ℝ} (hb : |b| ≤ 1) {a : ℂ}
    (ha : a ^ 2 - 2 * (b : ℂ) * a + 1 = 0) : ‖a‖ = 1 := by
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have hvn : IsVonNeumannPolynomial (quadraticStabilityPoly b 1) :=
    (isVonNeumannPolynomial_quadraticStabilityPoly_iff b 1).mpr ⟨by norm_num, by linarith⟩
  have ha_le : ‖a‖ ≤ 1 := hvn a (by simpa [aeval_quadraticStabilityPoly] using ha)
  have hainv_root : (a⁻¹) ^ 2 - 2 * (b : ℂ) * a⁻¹ + 1 = 0 := by
    field_simp [ha0]; linear_combination ha
  have hainv_le : ‖a‖⁻¹ ≤ 1 := by
    simpa [norm_inv] using hvn a⁻¹ (by simpa [aeval_quadraticStabilityPoly] using hainv_root)
  exact le_antisymm ha_le ((inv_le_one₀ (norm_pos_iff.mpr ha0)).mp hainv_le)

/-- All complex roots of $a^2 - 2 b a + 1 = 0$ ($b \in \mathbb{R}$) have modulus $1$ if and only
if $|b| \le 1$. -/
theorem forall_norm_eq_one_quadratic_one_iff (b : ℝ) :
    (∀ a : ℂ, a ^ 2 - 2 * (b : ℂ) * a + 1 = 0 → ‖a‖ = 1) ↔ |b| ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hb a ha ↦ norm_eq_one_of_quadratic_one hb ha⟩
  have hvn : IsVonNeumannPolynomial (quadraticStabilityPoly b 1) := fun a ha ↦
    (h a (by simpa [aeval_quadraticStabilityPoly] using ha)).le
  linarith [(isVonNeumannPolynomial_quadraticStabilityPoly_iff b 1).mp hvn]

/-! ### 4. Two-Step Scalar Recurrence Boundedness Equivalence -/

private lemma exists_sq_eq_complex (w : ℂ) : ∃ δ : ℂ, δ ^ 2 = w := by
  let q : ℂ[X] := X ^ 2 - C w
  have hdeg : q.degree ≠ 0 := by
    intro h0
    have hnat : q.natDegree = 2 := natDegree_X_pow_sub_C (n := 2) w
    have hnat0 : q.natDegree = 0 := natDegree_eq_of_degree_eq_some h0
    omega
  rcases IsAlgClosed.exists_root q hdeg with ⟨δ, hδ⟩
  exact ⟨δ, sub_eq_zero.mp (by simpa [q, IsRoot] using hδ)⟩

private lemma bernoulli_linear_real {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    1 + (n : ℝ) * t ≤ (1 + t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg t)]

private lemma bernoulli_quadratic_real {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    1 + (n : ℝ) * t + (n : ℝ) * ((n : ℝ) - 1) / 2 * t ^ 2 ≤ (1 + t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : (1 + (n : ℝ) * t + (n : ℝ) * ((n : ℝ) - 1) / 2 * t ^ 2) * (1 + t) ≤
        (1 + t) ^ (n + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      rcases n with _ | m
      · simp
      · rw [Nat.cast_add, Nat.cast_one]
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hrem : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * t ^ 3 :=
      mul_nonneg (by linarith) (pow_nonneg ht 3)
    have hexp : (1 + (n : ℝ) * t + (n : ℝ) * ((n : ℝ) - 1) / 2 * t ^ 2) * (1 + t) =
        1 + ((n : ℝ) + 1) * t + ((n : ℝ) + 1) * (((n : ℝ) + 1) - 1) / 2 * t ^ 2 +
          (n : ℝ) * ((n : ℝ) - 1) / 2 * t ^ 3 := by ring
    rw [Nat.cast_add, Nat.cast_one]
    linarith

private lemma not_gt_one_of_pow_bounded {r : ℝ} (hbdd : ∃ M : ℝ, ∀ n : ℕ, r ^ n ≤ M) : r ≤ 1 := by
  by_contra hlt
  push Not at hlt
  rcases hbdd with ⟨M, hM⟩
  have ht : 0 < r - 1 := sub_pos.mpr hlt
  rcases exists_nat_gt ((M - 1) / (r - 1)) with ⟨n, hn⟩
  have h1 : M - 1 < (n : ℝ) * (r - 1) := (div_lt_iff₀ ht).mp hn
  have h2 : 1 + (n : ℝ) * (r - 1) ≤ r ^ n := by simpa using bernoulli_linear_real ht.le n
  linarith [hM n]

private lemma exists_bound_succ_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ B : ℝ, ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n ≤ B := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · refine ⟨1, fun n ↦ ?_⟩
    rcases n with _ | m <;> simp
  · set t : ℝ := r⁻¹ - 1
    have ht : 0 < t := sub_pos.mpr ((one_lt_inv₀ hrpos).mpr hr1)
    have h1t : 1 + t = r⁻¹ := add_sub_cancel 1 r⁻¹
    refine ⟨max 1 (2 * (1 + t) / t ^ 2), fun n ↦ ?_⟩
    rcases n with _ | m
    · simp
    · have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hquad := bernoulli_quadratic_real ht.le (m + 2)
      have hstep : (((m + 2 : ℕ) : ℝ) / 2) * t ^ 2 ≤ (1 + t) ^ (m + 2) := by
        have hcast2 : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        have hcast0 : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hprod : ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) :=
          le_mul_of_one_le_right hcast0 hm1
        have hnt : 0 ≤ ((m + 2 : ℕ) : ℝ) * t := mul_nonneg hcast0 ht.le
        rw [hcast2] at hquad
        nlinarith [sq_nonneg t]
      have hrpow_pos : 0 < r ^ (m + 1) := pow_pos hrpos (m + 1)
      have hmul := mul_le_mul_of_nonneg_right hstep hrpow_pos.le
      have hcancel : (1 + t) ^ (m + 2) * r ^ (m + 1) = 1 + t := by
        rw [h1t, pow_succ (r⁻¹) (m + 1), inv_pow, mul_comm ((r ^ (m + 1))⁻¹) (r⁻¹),
          mul_assoc, inv_mul_cancel₀ hrpow_pos.ne', mul_one]
      rw [hcancel] at hmul
      have hbound : ((m + 2 : ℕ) : ℝ) * r ^ (m + 1) ≤ 2 * (1 + t) / t ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos ht)]; linarith
      exact le_trans hbound (le_max_right _ _)

private lemma twoStep_solution_distinct {b c r₁ r₂ : ℂ} (hsum : r₁ + r₂ = 2 * b)
    (hprod : r₁ * r₂ = c) (hne : r₁ - r₂ ≠ 0) {u : ℕ → ℂ}
    (hu : ∀ n : ℕ, u (n + 2) - 2 * b * u (n + 1) + c * u n = 0) (n : ℕ) :
    u n = ((u 1 - r₂ * u 0) / (r₁ - r₂)) * r₁ ^ n +
      ((r₁ * u 0 - u 1) / (r₁ - r₂)) * r₂ ^ n := by
  set γ₁ : ℂ := (u 1 - r₂ * u 0) / (r₁ - r₂)
  set γ₂ : ℂ := (r₁ * u 0 - u 1) / (r₁ - r₂)
  suffices hpair : ∀ m : ℕ,
      (u m = γ₁ * r₁ ^ m + γ₂ * r₂ ^ m) ∧
        (u (m + 1) = γ₁ * r₁ ^ (m + 1) + γ₂ * r₂ ^ (m + 1)) from (hpair n).1
  intro m
  induction m with
  | zero =>
    constructor
    · simp only [pow_zero, mul_one, γ₁, γ₂]
      field_simp [hne]
      ring
    · simp only [zero_add, pow_one, γ₁, γ₂]
      field_simp [hne]
      ring
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hrec : u (m + 2) = 2 * b * u (m + 1) - c * u m := by
      linear_combination hu m
    rw [hrec, ih.1, ih.2, ← hsum, ← hprod]
    ring

private lemma twoStep_solution_double {b : ℂ} {u : ℕ → ℂ}
    (hu : ∀ n : ℕ, u (n + 2) - 2 * b * u (n + 1) + b ^ 2 * u n = 0) :
    ∀ n : ℕ, u (n + 1) = b ^ (n + 1) * u 0 + ((n + 1 : ℕ) : ℂ) * b ^ n * (u 1 - b * u 0) := by
  have hw : ∀ n : ℕ, u (n + 1) - b * u n = b ^ n * (u 1 - b * u 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : (u (n + 2) - b * u (n + 1)) - b * (u (n + 1) - b * u n) = 0 := by
        linear_combination hu n
      have hstep' : u (n + 2) - b * u (n + 1) = b * (u (n + 1) - b * u n) :=
        sub_eq_zero.mp hstep
      rw [hstep', ih, pow_succ']
      ring
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : u (n + 2) = b * u (n + 1) + b ^ (n + 1) * (u 1 - b * u 0) :=
      eq_add_of_sub_eq' (hw (n + 1))
    rw [hstep, ih]
    push_cast
    ring

/-- Over $\mathbb{C}$, every solution of the two-step linear recurrence
$u_{n + 2} - 2 b u_{n + 1} + c u_n = 0$ is bounded on $\mathbb{N}$ if and only if
$X^2 - 2 b X + c$ satisfies the Dahlquist root condition. -/
theorem bounded_twoStep_complex_iff_satisfiesDahlquistRootCondition (b c : ℂ) :
    (∀ u : ℕ → ℂ, (∀ n : ℕ, u (n + 2) - 2 * b * u (n + 1) + c * u n = 0) →
      ∃ M : ℝ, ∀ n : ℕ, ‖u n‖ ≤ M) ↔
      SatisfiesDahlquistRootCondition (quadraticStabilityPoly b c) := by
  rw [satisfiesDahlquistRootCondition_iff]
  constructor
  · intro hbdd ζ hζ
    have hζ_eq : ζ ^ 2 - 2 * b * ζ + c = 0 := by
      simpa [aeval_quadraticStabilityPoly] using hζ
    have hpow_rec : ∀ n : ℕ, ζ ^ (n + 2) - 2 * b * ζ ^ (n + 1) + c * ζ ^ n = 0 := by
      intro n
      calc ζ ^ (n + 2) - 2 * b * ζ ^ (n + 1) + c * ζ ^ n
          = ζ ^ n * (ζ ^ 2 - 2 * b * ζ + c) := by ring
        _ = 0 := by rw [hζ_eq, mul_zero]
    rcases hbdd (fun n ↦ ζ ^ n) hpow_rec with ⟨M, hM⟩
    have hle1 : ‖ζ‖ ≤ 1 :=
      not_gt_one_of_pow_bounded ⟨M, fun n ↦ by simpa [norm_pow] using hM n⟩
    refine ⟨hle1, fun hnorm1 hderiv ↦ ?_⟩
    have hderiv' : 2 * ζ - 2 * b = 0 := by
      simpa [derivative_quadraticStabilityPoly, map_mul] using hderiv
    have hζb : ζ = b := by
      have hsub : 2 * (ζ - b) = 0 := by linear_combination hderiv'
      rcases mul_eq_zero.mp hsub with h2 | h0
      · norm_num at h2
      · exact sub_eq_zero.mp h0
    subst hζb
    have hcb : c = ζ ^ 2 := by linear_combination hζ_eq
    subst hcb
    have hsec_rec : ∀ n : ℕ,
        (((n + 2 : ℕ) : ℂ) * ζ ^ (n + 2)) - 2 * ζ * (((n + 1 : ℕ) : ℂ) * ζ ^ (n + 1)) +
          ζ ^ 2 * ((n : ℂ) * ζ ^ n) = 0 := by
      intro n
      push_cast
      ring
    rcases hbdd (fun n ↦ (n : ℂ) * ζ ^ n) hsec_rec with ⟨M₂, hM₂⟩
    rcases exists_nat_gt M₂ with ⟨N, hN⟩
    have hN_le : (N : ℝ) ≤ M₂ := by
      simpa [norm_mul, norm_pow, hnorm1] using hM₂ N
    linarith
  · intro hD u hu
    rcases exists_sq_eq_complex (b ^ 2 - c) with ⟨δ, hδ⟩
    let r₁ : ℂ := b + δ
    let r₂ : ℂ := b - δ
    have hsum : r₁ + r₂ = 2 * b := by simp [r₁, r₂]; ring
    have hprod : r₁ * r₂ = c := by
      calc r₁ * r₂ = b ^ 2 - δ ^ 2 := by simp [r₁, r₂]; ring
        _ = c := by rw [hδ]; ring
    have hr₁_root : aeval r₁ (quadraticStabilityPoly b c) = 0 := by
      rw [aeval_quadraticStabilityPoly, Algebra.algebraMap_self, RingHom.id_apply,
        RingHom.id_apply, ← hsum, ← hprod]
      ring
    have hr₂_root : aeval r₂ (quadraticStabilityPoly b c) = 0 := by
      rw [aeval_quadraticStabilityPoly, Algebra.algebraMap_self, RingHom.id_apply,
        RingHom.id_apply, ← hsum, ← hprod]
      ring
    have hr₁_le : ‖r₁‖ ≤ 1 := (hD r₁ hr₁_root).1
    have hr₂_le : ‖r₂‖ ≤ 1 := (hD r₂ hr₂_root).1
    by_cases hδ0 : δ = 0
    · have hc_eq : c = b ^ 2 := by
        have h0 : b ^ 2 - c = 0 := by simpa [hδ0] using hδ.symm
        exact (sub_eq_zero.mp h0).symm
      subst hc_eq
      have hb_root : aeval b (quadraticStabilityPoly b (b ^ 2)) = 0 := by
        simp [aeval_quadraticStabilityPoly]
        ring
      have hb_deriv : aeval b (quadraticStabilityPoly b (b ^ 2)).derivative = 0 := by
        simp [derivative_quadraticStabilityPoly, map_mul]
      have hb_ne1 : ‖b‖ ≠ 1 := fun h1 ↦ (hD b hb_root).2 h1 hb_deriv
      have hb_lt1 : ‖b‖ < 1 := lt_of_le_of_ne (by simpa [r₁, hδ0] using hr₁_le) hb_ne1
      rcases exists_bound_succ_mul_pow (norm_nonneg b) hb_lt1 with ⟨B, hB⟩
      refine ⟨max ‖u 0‖ (‖u 0‖ + B * ‖u 1 - b * u 0‖), fun n ↦ ?_⟩
      rcases n with _ | m
      · exact le_max_left _ _
      · rw [twoStep_solution_double hu m]
        have hbp1 : ‖b ^ (m + 1)‖ ≤ 1 := by
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg b) hb_lt1.le
        have hsec : ‖((m + 1 : ℕ) : ℂ) * b ^ m * (u 1 - b * u 0)‖ ≤ B * ‖u 1 - b * u 0‖ := by
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
          exact mul_le_mul_of_nonneg_right (hB m) (norm_nonneg _)
        have htri : ‖b ^ (m + 1) * u 0 + ((m + 1 : ℕ) : ℂ) * b ^ m * (u 1 - b * u 0)‖ ≤
            ‖u 0‖ + B * ‖u 1 - b * u 0‖ := by
          calc ‖b ^ (m + 1) * u 0 + ((m + 1 : ℕ) : ℂ) * b ^ m * (u 1 - b * u 0)‖
              ≤ ‖b ^ (m + 1) * u 0‖ + ‖((m + 1 : ℕ) : ℂ) * b ^ m * (u 1 - b * u 0)‖ :=
                norm_add_le _ _
            _ ≤ 1 * ‖u 0‖ + B * ‖u 1 - b * u 0‖ := by
                rw [norm_mul]
                exact add_le_add (mul_le_mul_of_nonneg_right hbp1 (norm_nonneg _)) hsec
            _ = ‖u 0‖ + B * ‖u 1 - b * u 0‖ := by ring
        exact le_trans htri (le_max_right _ _)
    · have hne : r₁ - r₂ ≠ 0 := by
        have hdiff : r₁ - r₂ = 2 * δ := by simp [r₁, r₂]; ring
        rw [hdiff]
        exact mul_ne_zero two_ne_zero hδ0
      set γ₁ : ℂ := (u 1 - r₂ * u 0) / (r₁ - r₂)
      set γ₂ : ℂ := (r₁ * u 0 - u 1) / (r₁ - r₂)
      refine ⟨‖γ₁‖ + ‖γ₂‖, fun n ↦ ?_⟩
      rw [twoStep_solution_distinct hsum hprod hne hu n]
      calc ‖γ₁ * r₁ ^ n + γ₂ * r₂ ^ n‖
          ≤ ‖γ₁ * r₁ ^ n‖ + ‖γ₂ * r₂ ^ n‖ := norm_add_le _ _
        _ = ‖γ₁‖ * ‖r₁‖ ^ n + ‖γ₂‖ * ‖r₂‖ ^ n := by simp [norm_pow]
        _ ≤ ‖γ₁‖ * 1 + ‖γ₂‖ * 1 := add_le_add
            (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hr₁_le) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hr₂_le) (norm_nonneg _))
        _ = ‖γ₁‖ + ‖γ₂‖ := by ring

private lemma satisfiesDahlquist_quadratic_complex_ofReal_iff (b c : ℝ) :
    SatisfiesDahlquistRootCondition (quadraticStabilityPoly (b : ℂ) (c : ℂ)) ↔
      SatisfiesDahlquistRootCondition (quadraticStabilityPoly b c) := by
  simp [satisfiesDahlquistRootCondition_iff, derivative_quadraticStabilityPoly, map_mul]

/-- For real coefficients $b, c \in \mathbb{R}$, every complex sequence solving
$u_{n + 2} - 2 b u_{n + 1} + c u_n = 0$ is bounded on $\mathbb{N}$ if and only if
$X^2 - 2 b X + c \in \mathbb{R}[X]$ satisfies the Dahlquist root condition. -/
theorem bounded_twoStep_iff_satisfiesDahlquistRootCondition (b c : ℝ) :
    (∀ u : ℕ → ℂ, (∀ n : ℕ, u (n + 2) - 2 * (b : ℂ) * u (n + 1) + (c : ℂ) * u n = 0) →
      ∃ M : ℝ, ∀ n : ℕ, ‖u n‖ ≤ M) ↔
      SatisfiesDahlquistRootCondition (quadraticStabilityPoly b c) := by
  rw [bounded_twoStep_complex_iff_satisfiesDahlquistRootCondition (b : ℂ) (c : ℂ),
    satisfiesDahlquist_quadratic_complex_ofReal_iff]

/-! ### 5. Reciprocal Spatial Quadratics and Half-Line Recurrences -/

/-- Kreiss / Gustafsson–Kreiss–Sundström reciprocal quadratic root splitting: if
$\kappa^2 - 2 b \kappa + 1 = 0$ ($b \in \mathbb{C}$) has no roots on the unit circle, then it
admits a strictly sub-unit root $0 < |\kappa| < 1$ with $\kappa \ne \kappa^{-1}$. -/
theorem exists_subUnit_root_of_no_unit_root {b : ℂ}
    (hunit : ∀ κ : ℂ, κ ^ 2 - 2 * b * κ + 1 = 0 → ‖κ‖ ≠ 1) :
    ∃ κ : ℂ, κ ^ 2 - 2 * b * κ + 1 = 0 ∧ 0 < ‖κ‖ ∧ ‖κ‖ < 1 ∧ κ ≠ κ⁻¹ := by
  rcases exists_sq_eq_complex (b ^ 2 - 1) with ⟨δ, hδ⟩
  let κ₁ : ℂ := b + δ
  let κ₂ : ℂ := b - δ
  have hprod : κ₁ * κ₂ = 1 := by
    calc κ₁ * κ₂ = b ^ 2 - δ ^ 2 := by simp [κ₁, κ₂]; ring
      _ = 1 := by rw [hδ]; ring
  have hκ₁_root : κ₁ ^ 2 - 2 * b * κ₁ + 1 = 0 := by
    calc κ₁ ^ 2 - 2 * b * κ₁ + 1 = δ ^ 2 - (b ^ 2 - 1) := by simp [κ₁]; ring
      _ = 0 := sub_eq_zero.mpr hδ
  have hκ₂_root : κ₂ ^ 2 - 2 * b * κ₂ + 1 = 0 := by
    calc κ₂ ^ 2 - 2 * b * κ₂ + 1 = δ ^ 2 - (b ^ 2 - 1) := by simp [κ₂]; ring
      _ = 0 := sub_eq_zero.mpr hδ
  have hκ₁_ne0 : κ₁ ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hκ₂_ne0 : κ₂ ≠ 0 := right_ne_zero_of_mul_eq_one hprod
  have hnorm_prod : ‖κ₁‖ * ‖κ₂‖ = 1 := by rw [← norm_mul, hprod, norm_one]
  rcases lt_or_gt_of_ne (hunit κ₁ hκ₁_root) with hlt1 | hgt1
  · refine ⟨κ₁, hκ₁_root, norm_pos_iff.mpr hκ₁_ne0, hlt1, fun heq ↦ ?_⟩
    have hsq : κ₁ ^ 2 = 1 := by rw [sq]; nth_rw 2 [heq]; exact mul_inv_cancel₀ hκ₁_ne0
    have hn2 : ‖κ₁‖ ^ 2 = 1 := by rw [← norm_pow, hsq, norm_one]
    nlinarith [norm_nonneg κ₁]
  · have hlt2 : ‖κ₂‖ < 1 := by
      rw [eq_inv_of_mul_eq_one_right hnorm_prod]
      exact inv_lt_one_of_one_lt₀ hgt1
    refine ⟨κ₂, hκ₂_root, norm_pos_iff.mpr hκ₂_ne0, hlt2, fun heq ↦ ?_⟩
    have hsq : κ₂ ^ 2 = 1 := by rw [sq]; nth_rw 2 [heq]; exact mul_inv_cancel₀ hκ₂_ne0
    have hn2 : ‖κ₂‖ ^ 2 = 1 := by rw [← norm_pow, hsq, norm_one]
    nlinarith [norm_nonneg κ₂]

/-- Every bounded solution of the reciprocal spatial difference equation
$\varphi_{j + 1} - 2 b \varphi_j + \varphi_{j - 1} = 0$ on the right half-line $j > 0$ is given
by the pure sub-unit geometric mode $\varphi_m = \varphi_0 \kappa^m$ ($m \in \mathbb{N}$). -/
theorem eq_pow_of_bounded_right_twoStep {b κ : ℂ} (hκ : κ ^ 2 - 2 * b * κ + 1 = 0)
    (hnorm : ‖κ‖ < 1) {φ : ℤ → ℂ}
    (hrec : ∀ j : ℤ, 0 < j → φ (j + 1) - 2 * b * φ j + φ (j - 1) = 0)
    (hbdd : ∃ M : ℝ, ∀ m : ℕ, ‖φ (m : ℤ)‖ ≤ M) (m : ℕ) :
    φ (m : ℤ) = φ 0 * κ ^ m := by
  have hκ0 : κ ≠ 0 := by rintro rfl; norm_num at hκ
  let d : ℕ → ℂ := fun n ↦ φ ((n + 1 : ℕ) : ℤ) - κ * φ (n : ℤ)
  have hd_step : ∀ n : ℕ, d n = κ * d (n + 1) := by
    intro n
    have hj : φ (((n + 1 : ℕ) : ℤ) + 1) - 2 * b * φ ((n + 1 : ℕ) : ℤ) +
        φ (((n + 1 : ℕ) : ℤ) - 1) = 0 := hrec ((n + 1 : ℕ) : ℤ) (by omega)
    have hj' : φ ((n + 2 : ℕ) : ℤ) - 2 * b * φ ((n + 1 : ℕ) : ℤ) + φ (n : ℤ) = 0 := by
      have h1 : (((n + 1 : ℕ) : ℤ) + 1) = ((n + 2 : ℕ) : ℤ) := by omega
      have h2 : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by omega
      rwa [h1, h2] at hj
    refine sub_eq_zero.mp ?_
    simp only [d]
    linear_combination (-(κ : ℂ)) * hj' + φ ((n + 1 : ℕ) : ℤ) * hκ
  have hd_pow : ∀ n : ℕ, d 0 = κ ^ n * d n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [ih, hd_step n, pow_succ]; ring
  rcases hbdd with ⟨M, hM⟩
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hd0_eq : d 0 = 0 := by
    by_contra hd0_ne
    have hd0_pos : 0 < ‖d 0‖ := norm_pos_iff.mpr hd0_ne
    have hκ_pos : 0 < ‖κ‖ := norm_pos_iff.mpr hκ0
    have hinv_gt : 1 < ‖κ‖⁻¹ := (one_lt_inv₀ hκ_pos).mpr hnorm
    have hpow_bdd : ∃ K : ℝ, ∀ n : ℕ, (‖κ‖⁻¹) ^ n ≤ K := by
      refine ⟨2 * M / ‖d 0‖, fun n ↦ ?_⟩
      have hdn_le : ‖d n‖ ≤ 2 * M := by
        calc ‖d n‖ ≤ ‖φ ((n + 1 : ℕ) : ℤ)‖ + ‖κ * φ (n : ℤ)‖ := norm_sub_le _ _
          _ ≤ M + 1 * M := by
              rw [norm_mul]
              exact add_le_add (hM (n + 1))
                (mul_le_mul hnorm.le (hM n) (norm_nonneg _) zero_le_one)
          _ = 2 * M := by ring
      have hd0_le : ‖d 0‖ ≤ ‖κ‖ ^ n * (2 * M) := by
        calc ‖d 0‖ = ‖κ ^ n * d n‖ := congrArg norm (hd_pow n)
          _ = ‖κ‖ ^ n * ‖d n‖ := by rw [norm_mul, norm_pow]
          _ ≤ ‖κ‖ ^ n * (2 * M) := mul_le_mul_of_nonneg_left hdn_le (pow_nonneg hκ_pos.le n)
      have hmul := mul_le_mul_of_nonneg_left hd0_le (pow_nonneg (inv_nonneg.mpr hκ_pos.le) n)
      have hcancel : (‖κ‖⁻¹) ^ n * (‖κ‖ ^ n * (2 * M)) = 2 * M := by
        rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hκ_pos.ne'), one_mul]
      rw [hcancel] at hmul
      exact (le_div_iff₀ hd0_pos).mpr (by linarith)
    exact absurd (not_gt_one_of_pow_bounded hpow_bdd) (not_le_of_gt hinv_gt)
  have hd_zero : ∀ n : ℕ, φ ((n + 1 : ℕ) : ℤ) = κ * φ (n : ℤ) := by
    intro n
    have h0 : κ ^ n * d n = 0 := by rw [← hd_pow n, hd0_eq]
    have hdn : d n = 0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n hκ0)
    exact sub_eq_zero.mp hdn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [hd_zero m, ih, pow_succ]
    ring

/-- Every bounded solution of the reciprocal spatial difference equation
$\varphi_{j + 1} - 2 b \varphi_j + \varphi_{j - 1} = 0$ on the left half-line $j < 0$ is given
by the pure sub-unit geometric mode $\varphi_{-m} = \varphi_0 \kappa^m$ ($m \in \mathbb{N}$). -/
theorem eq_pow_of_bounded_left_twoStep {b κ : ℂ} (hκ : κ ^ 2 - 2 * b * κ + 1 = 0)
    (hnorm : ‖κ‖ < 1) {φ : ℤ → ℂ}
    (hrec : ∀ j : ℤ, j < 0 → φ (j + 1) - 2 * b * φ j + φ (j - 1) = 0)
    (hbdd : ∃ M : ℝ, ∀ m : ℕ, ‖φ (-(m : ℤ))‖ ≤ M) (m : ℕ) :
    φ (-(m : ℤ)) = φ 0 * κ ^ m := by
  let ψ : ℤ → ℂ := fun j ↦ φ (-j)
  have hrec_ψ : ∀ j : ℤ, 0 < j → ψ (j + 1) - 2 * b * ψ j + ψ (j - 1) = 0 := by
    intro j hj
    have hneg := hrec (-j) (by omega)
    have h1 : -(j + 1) = -j - 1 := by omega
    have h2 : -(j - 1) = -j + 1 := by omega
    simp only [ψ, h1, h2]
    linear_combination hneg
  simpa [ψ] using eq_pow_of_bounded_right_twoStep hκ hnorm hrec_ψ hbdd m

/-! ### 6. Strict Separation of Stability Classes -/

/-- The inclusion of Schur polynomials into polynomials satisfying the Dahlquist root condition is
strict over $\mathbb{R}$. -/
theorem exists_satisfiesDahlquistRootCondition_not_isSchurPolynomial :
    ∃ P : ℝ[X], SatisfiesDahlquistRootCondition P ∧ ¬ IsSchurPolynomial P := by
  refine ⟨quadraticStabilityPoly (0 : ℝ) (-1 : ℝ), ?_⟩
  rw [satisfiesDahlquistRootCondition_quadraticStabilityPoly_iff,
    isSchurPolynomial_quadraticStabilityPoly_iff]
  norm_num

/-- The inclusion of polynomials satisfying the Dahlquist root condition into von Neumann
polynomials is strict over $\mathbb{R}$. -/
theorem exists_isVonNeumannPolynomial_not_satisfiesDahlquistRootCondition :
    ∃ P : ℝ[X], IsVonNeumannPolynomial P ∧ ¬ SatisfiesDahlquistRootCondition P := by
  refine ⟨quadraticStabilityPoly (1 : ℝ) (1 : ℝ), ?_, ?_⟩
  · rw [isVonNeumannPolynomial_quadraticStabilityPoly_iff]
    norm_num
  · rw [satisfiesDahlquistRootCondition_quadraticStabilityPoly_one_iff]
    norm_num

end LinearMultistep
