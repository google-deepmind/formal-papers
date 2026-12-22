module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Quadratic Jury Root Location and Planar Fixed-Point Stability

This module formalizes the classical Jury root-location classification for real monic quadratic
polynomials $F(\lambda) = \lambda^2 + B \lambda + C$ relative to the complex unit circle
$|\lambda| = 1$, together with the $2 \times 2$ Jacobian matrix, characteristic polynomial, and
linearized fixed-point stability classification (hyperbolic, attracting, repelling, saddle, and
semi-attracting equilibria) for planar maps $W : \mathbb{R} \times \mathbb{R} \to \mathbb{R} \times
\mathbb{R}$.

## Main definitions

- `PaperLib.Dynamics.monicQuadraticEval`, `PaperLib.Dynamics.monicQuadraticPoly`,
  `PaperLib.Dynamics.IsQuadraticRootPair`: pointwise evaluation, polynomial representation, and
  Vieta root-pair relation for $\lambda^2 + B \lambda + C$.
- `PaperLib.Dynamics.planarJacobianMatrix`, `PaperLib.Dynamics.planarCharPolyB`,
  `PaperLib.Dynamics.planarCharPolyC`, `PaperLib.Dynamics.IsPlanarJacobianEigenvalue`: genuine
  $2 \times 2$ Jacobian matrix from `fderiv ℝ W z`, its trace/determinant coefficients, and
  complex characteristic roots.
- `PaperLib.Dynamics.IsPlanarHyperbolicFixedPt`, `PaperLib.Dynamics.IsPlanarAttractingFixedPt`,
  `PaperLib.Dynamics.IsPlanarRepellingFixedPt`, `PaperLib.Dynamics.IsPlanarSaddleFixedPt`,
  `PaperLib.Dynamics.IsPlanarSemiAttractingFixedPt`: differentiability-guarded planar equilibrium
  stability predicates.

## Main results

- `PaperLib.Dynamics.jury_norm_lt_one_iff`, `PaperLib.Dynamics.jury_neg_one_single_root_iff`,
  `PaperLib.Dynamics.jury_saddle_roots_of_pos_iff`,
  `PaperLib.Dynamics.jury_norm_gt_one_of_pos_iff`,
  `PaperLib.Dynamics.jury_nonreal_unit_circle_iff`,
  `PaperLib.Dynamics.jury_neg_one_double_root_iff`,
  `PaperLib.Dynamics.jury_one_root_other_eq`, `PaperLib.Dynamics.jury_real_roots_of_neg`,
  `PaperLib.Dynamics.jury_norm_gt_one_of_neg_iff`,
  `PaperLib.Dynamics.jury_saddle_roots_of_neg_iff`: complete Jury root-location classification
  across $F(1) > 0$, $F(1) = 0$, and $F(1) < 0$.
- `PaperLib.Dynamics.isPlanarAttractingFixedPt_iff_jury`,
  `PaperLib.Dynamics.isPlanarSemiAttractingFixedPt_iff_jury`,
  `PaperLib.Dynamics.isPlanarSaddleFixedPt_iff_of_eval_one_neg`,
  `PaperLib.Dynamics.not_isPlanarHyperbolicFixedPt_iff_of_eval_one_neg`,
  `PaperLib.Dynamics.isPlanarRepellingFixedPt_iff_of_eval_one_neg`: Jury characterizations of
  planar equilibrium types, together with canonical linear witnesses at $(0, 0)$.

## References

- Lawrence Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Texts in Applied
  Mathematics 7, Springer-Verlag, New York, 2001, DOI `10.1007/978-1-4613-0003-8`.
- Saber Elaydi, *An Introduction to Difference Equations*, Springer, 2005,
  DOI `10.1007/0-387-27602-5`.
- Robert H. Raible, *A simplification of Jury's tabular form*, IEEE Transactions on Automatic
  Control (1974), DOI `10.1109/tac.1974.1100574`.
* Z.S. Boxonov, *Global Dynamics of a Discrete Mosquito Model with Allee Effect*,
  arXiv:2407.01969 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

section QuadraticPolynomial

/-- Evaluates the real monic quadratic function $F(x) = x^2 + B x + C$ at $x \in \mathbb{R}$. -/
@[expose] def monicQuadraticEval (B C x : ℝ) : ℝ :=
  x ^ 2 + B * x + C

/-- Definitional unfolding of `PaperLib.Dynamics.monicQuadraticEval` as a function of
$x \in \mathbb{R}$. -/
lemma monicQuadraticEval_def (B C : ℝ) :
    monicQuadraticEval B C = fun x ↦ x ^ 2 + B * x + C := rfl

/-- Pointwise evaluation formula for `PaperLib.Dynamics.monicQuadraticEval`. -/
@[simp, grind =] lemma monicQuadraticEval_apply (B C x : ℝ) :
    monicQuadraticEval B C x = x ^ 2 + B * x + C := rfl

/-- Value of $x^2 + B x + C$ at $x = 1$. -/
theorem monicQuadraticEval_one (B C : ℝ) :
    monicQuadraticEval B C 1 = 1 + B + C := by
  rw [monicQuadraticEval_apply]; ring

/-- Value of $x^2 + B x + C$ at $x = -1$. -/
theorem monicQuadraticEval_neg_one (B C : ℝ) :
    monicQuadraticEval B C (-1) = 1 - B + C := by
  rw [monicQuadraticEval_apply]; ring

/-- Difference identity $F(1) - F(-1) = 2 B$ for $F(x) = x^2 + B x + C$. -/
theorem monicQuadraticEval_sub_neg_one (B C : ℝ) :
    monicQuadraticEval B C 1 - monicQuadraticEval B C (-1) = 2 * B := by
  rw [monicQuadraticEval_one, monicQuadraticEval_neg_one]; ring

/-- The real monic quadratic polynomial $X^2 + B X + C \in \mathbb{R}[X]$. -/
@[expose] noncomputable def monicQuadraticPoly (B C : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C

/-- Definitional unfolding of `PaperLib.Dynamics.monicQuadraticPoly`. -/
lemma monicQuadraticPoly_def (B C : ℝ) :
    monicQuadraticPoly B C =
      Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C := rfl

/-- Evaluating `PaperLib.Dynamics.monicQuadraticPoly B C` at $x \in \mathbb{R}$ agrees with
`PaperLib.Dynamics.monicQuadraticEval B C x`. -/
@[simp, grind =] theorem eval_monicQuadraticPoly (B C x : ℝ) :
    Polynomial.eval x (monicQuadraticPoly B C) = monicQuadraticEval B C x := by
  simp [monicQuadraticPoly_def]

/-- Algebra evaluation of `PaperLib.Dynamics.monicQuadraticPoly B C` at $a \in A$. -/
@[simp, grind =] lemma aeval_monicQuadraticPoly {A : Type*} [CommSemiring A] [Algebra ℝ A]
    (B C : ℝ) (a : A) :
    Polynomial.aeval a (monicQuadraticPoly B C) =
      a ^ 2 + algebraMap ℝ A B * a + algebraMap ℝ A C := by
  simp [monicQuadraticPoly_def]

private lemma degree_linear_part_lt_two (B C : ℝ) :
    (Polynomial.C B * Polynomial.X + Polynomial.C C).degree <
      (Polynomial.X ^ 2 : Polynomial ℝ).degree := by
  rw [Polynomial.degree_X_pow]
  have hlt1 : (Polynomial.C B * Polynomial.X).degree < (2 : WithBot ℕ) := by
    calc (Polynomial.C B * Polynomial.X).degree
        ≤ (Polynomial.C B).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])
      _ < 2 := by decide
  have hlt2 : (Polynomial.C C).degree < (2 : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hlt1 hlt2)

/-- For all $B, C \in \mathbb{R}$, `PaperLib.Dynamics.monicQuadraticPoly B C` has degree $2$. -/
theorem degree_monicQuadraticPoly (B C : ℝ) :
    (monicQuadraticPoly B C).degree = 2 := by
  rw [monicQuadraticPoly_def, add_assoc,
    Polynomial.degree_add_eq_left_of_degree_lt (degree_linear_part_lt_two B C),
    Polynomial.degree_X_pow]
  rfl

/-- For all $B, C \in \mathbb{R}$, `PaperLib.Dynamics.monicQuadraticPoly B C` is monic. -/
theorem monic_monicQuadraticPoly (B C : ℝ) :
    (monicQuadraticPoly B C).Monic := by
  rw [monicQuadraticPoly_def, add_assoc]
  exact (Polynomial.monic_X_pow 2).add_of_left (degree_linear_part_lt_two B C)

/-- Two complex numbers $z_1, z_2 \in \mathbb{C}$ form a root pair (counted with multiplicity) of
the real monic quadratic $\lambda^2 + B \lambda + C$ via Vieta's relations $z_1 + z_2 = -B$ and
$z_1 z_2 = C$. -/
@[expose] def IsQuadraticRootPair (B C : ℝ) (z₁ z₂ : ℂ) : Prop :=
  z₁ + z₂ = -(B : ℂ) ∧ z₁ * z₂ = (C : ℂ)

/-- Definitional unfolding of `PaperLib.Dynamics.IsQuadraticRootPair`. -/
lemma isQuadraticRootPair_def (B C : ℝ) (z₁ z₂ : ℂ) :
    IsQuadraticRootPair B C z₁ z₂ = (z₁ + z₂ = -(B : ℂ) ∧ z₁ * z₂ = (C : ℂ)) := rfl

/-- Characterization of `PaperLib.Dynamics.IsQuadraticRootPair` via Vieta's sum and product
equations. -/
@[simp, grind =] lemma isQuadraticRootPair_iff {B C : ℝ} {z₁ z₂ : ℂ} :
    IsQuadraticRootPair B C z₁ z₂ ↔ z₁ + z₂ = -(B : ℂ) ∧ z₁ * z₂ = (C : ℂ) := Iff.rfl

/-- Symmetry of `PaperLib.Dynamics.IsQuadraticRootPair` in the two complex roots. -/
theorem IsQuadraticRootPair.symm {B C : ℝ} {z₁ z₂ : ℂ}
    (h : IsQuadraticRootPair B C z₁ z₂) : IsQuadraticRootPair B C z₂ z₁ :=
  ⟨by rw [add_comm, h.1], by rw [mul_comm, h.2]⟩

private lemma algebraMap_real_complex (r : ℝ) : algebraMap ℝ ℂ r = (r : ℂ) := rfl

/-- Vieta's relations hold if and only if the complexification of
`PaperLib.Dynamics.monicQuadraticPoly B C` factors as $(X - z_1)(X - z_2)$ in $\mathbb{C}[X]$. -/
theorem isQuadraticRootPair_iff_map_eq {B C : ℝ} {z₁ z₂ : ℂ} :
    IsQuadraticRootPair B C z₁ z₂ ↔
      Polynomial.map (algebraMap ℝ ℂ) (monicQuadraticPoly B C) =
        (Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂) := by
  constructor
  · rintro ⟨hsum, hprod⟩
    have hB : (B : ℂ) = -(z₁ + z₂) := neg_eq_iff_eq_neg.mp hsum.symm
    rw [monicQuadraticPoly_def]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, algebraMap_real_complex, hB, ← hprod, map_neg, map_add, map_mul]
    ring
  · intro hfac
    have hc1 := congr_arg (fun p ↦ p.coeff 1) hfac
    have hc0 := congr_arg (fun p ↦ p.coeff 0) hfac
    have hprod : (C : ℂ) = z₁ * z₂ := by
      simpa [monicQuadraticPoly_def, sub_mul, mul_sub] using hc0
    have hc1' : (B : ℂ) = -z₁ - z₂ := by
      simpa [monicQuadraticPoly_def, sub_mul, mul_sub, sq, Polynomial.coeff_X_mul] using hc1
    exact ⟨by rw [hc1']; ring, hprod.symm⟩

/-- Pointwise complex polynomial factorization of $z^2 + B z + C$ from a root pair. -/
theorem IsQuadraticRootPair.eval_eq_mul_sub {B C : ℝ} {z₁ z₂ : ℂ}
    (h : IsQuadraticRootPair B C z₁ z₂) (z : ℂ) :
    z ^ 2 + (B : ℂ) * z + (C : ℂ) = (z - z₁) * (z - z₂) := by
  have hB : (B : ℂ) = -(z₁ + z₂) := neg_eq_iff_eq_neg.mp h.1.symm
  rw [hB, ← h.2]; ring

/-- Any complex number $\mu \in \mathbb{C}$ satisfies $\mu^2 + B \mu + C = 0$ if and only if it
equals one of the two roots in a root pair $(z_1, z_2)$. -/
theorem IsQuadraticRootPair.quad_eq_zero_iff {B C : ℝ} {z₁ z₂ : ℂ}
    (h : IsQuadraticRootPair B C z₁ z₂) {μ : ℂ} :
    μ ^ 2 + (B : ℂ) * μ + (C : ℂ) = 0 ↔ μ = z₁ ∨ μ = z₂ := by
  rw [h.eval_eq_mul_sub μ, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Two root pairs of the same quadratic $\lambda^2 + B \lambda + C$ agree up to permutation. -/
theorem IsQuadraticRootPair.eq_or_eq_swap {B C : ℝ} {z₁ z₂ μ₁ μ₂ : ℂ}
    (h : IsQuadraticRootPair B C z₁ z₂) (h' : IsQuadraticRootPair B C μ₁ μ₂) :
    (z₁ = μ₁ ∧ z₂ = μ₂) ∨ (z₁ = μ₂ ∧ z₂ = μ₁) := by
  have hzero : z₁ ^ 2 + (B : ℂ) * z₁ + (C : ℂ) = 0 := by
    rw [h.eval_eq_mul_sub, sub_self, zero_mul]
  rcases h'.quad_eq_zero_iff.mp hzero with rfl | rfl
  · exact Or.inl ⟨rfl, by linear_combination h.1 - h'.1⟩
  · exact Or.inr ⟨rfl, by linear_combination h.1 - h'.1⟩

/-- Every real monic quadratic polynomial $\lambda^2 + B \lambda + C$ admits a pair of complex roots
satisfying Vieta's relations. -/
theorem exists_isQuadraticRootPair (B C : ℝ) :
    ∃ z₁ z₂ : ℂ, IsQuadraticRootPair B C z₁ z₂ := by
  by_cases hΔ : 0 ≤ B ^ 2 - 4 * C
  · refine ⟨(((-B + Real.sqrt (B ^ 2 - 4 * C)) / 2 : ℝ) : ℂ),
      (((-B - Real.sqrt (B ^ 2 - 4 * C)) / 2 : ℝ) : ℂ), ?_, ?_⟩
    · exact_mod_cast (by ring :
        (-B + Real.sqrt (B ^ 2 - 4 * C)) / 2 + (-B - Real.sqrt (B ^ 2 - 4 * C)) / 2 = -B)
    · have hsq : Real.sqrt (B ^ 2 - 4 * C) ^ 2 = B ^ 2 - 4 * C := Real.sq_sqrt hΔ
      exact_mod_cast (by nlinarith [hsq] :
        ((-B + Real.sqrt (B ^ 2 - 4 * C)) / 2) * ((-B - Real.sqrt (B ^ 2 - 4 * C)) / 2) = C)
  · push Not at hΔ
    have hpos : 0 < 4 * C - B ^ 2 := by linarith
    let s : ℝ := Real.sqrt (4 * C - B ^ 2)
    have hs2 : s ^ 2 = 4 * C - B ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨⟨-B / 2, s / 2⟩, ⟨-B / 2, -s / 2⟩, ?_, ?_⟩
    · apply Complex.ext <;> simp [Complex.ofReal_re, Complex.ofReal_im]; ring
    · apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re]; nlinarith [hs2]
      · simp only [Complex.mul_im, Complex.ofReal_im]; ring

private lemma isQuadraticRootPair_dichotomy {B C : ℝ} {z₁ z₂ : ℂ}
    (hroots : IsQuadraticRootPair B C z₁ z₂) :
    (0 ≤ B ^ 2 - 4 * C ∧
        ∃ r₁ r₂ : ℝ, r₁ + r₂ = -B ∧ r₁ * r₂ = C ∧ z₁ = (r₁ : ℂ) ∧ z₂ = (r₂ : ℂ)) ∨
      (B ^ 2 - 4 * C < 0 ∧ z₁.im ≠ 0 ∧ z₂ = starRingEnd ℂ z₁ ∧
        ‖z₁‖ ^ 2 = C ∧ ‖z₂‖ ^ 2 = C ∧ 0 < C ∧
        0 < monicQuadraticEval B C 1 ∧ 0 < monicQuadraticEval B C (-1)) := by
  by_cases hΔ : 0 ≤ B ^ 2 - 4 * C
  · left
    let a : ℝ := (-B + Real.sqrt (B ^ 2 - 4 * C)) / 2
    let b : ℝ := (-B - Real.sqrt (B ^ 2 - 4 * C)) / 2
    have hsq : Real.sqrt (B ^ 2 - 4 * C) ^ 2 = B ^ 2 - 4 * C := Real.sq_sqrt hΔ
    have hab_sum : a + b = -B := by dsimp [a, b]; ring
    have hab_mul : a * b = C := by dsimp [a, b]; nlinarith [hsq]
    have hab_pair : IsQuadraticRootPair B C (a : ℂ) (b : ℂ) :=
      ⟨by exact_mod_cast hab_sum, by exact_mod_cast hab_mul⟩
    refine ⟨hΔ, ?_⟩
    rcases hroots.eq_or_eq_swap hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a, b, hab_sum, hab_mul, rfl, rfl⟩
    · exact ⟨b, a, by linarith, by linarith, rfl, rfl⟩
  · right
    push Not at hΔ
    have hpos : 0 < 4 * C - B ^ 2 := by linarith
    let s : ℝ := Real.sqrt (4 * C - B ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    have hs2 : s ^ 2 = 4 * C - B ^ 2 := Real.sq_sqrt hpos.le
    let w₁ : ℂ := ⟨-B / 2, s / 2⟩
    let w₂ : ℂ := ⟨-B / 2, -s / 2⟩
    have hw_pair : IsQuadraticRootPair B C w₁ w₂ := by
      refine ⟨?_, ?_⟩
      · apply Complex.ext <;> simp [w₁, w₂, Complex.ofReal_re, Complex.ofReal_im]; ring
      · apply Complex.ext
        · simp only [w₁, w₂, Complex.mul_re, Complex.ofReal_re]; nlinarith [hs2]
        · simp only [w₁, w₂, Complex.mul_im, Complex.ofReal_im]; ring
    have hw1_norm : ‖w₁‖ ^ 2 = C := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; nlinarith [hs2]
    have hw2_norm : ‖w₂‖ ^ 2 = C := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; nlinarith [hs2]
    have hC_pos : 0 < C := by nlinarith
    have hF1 : 0 < monicQuadraticEval B C 1 := by
      rw [monicQuadraticEval_one]; nlinarith [sq_nonneg (B + 2)]
    have hFm1 : 0 < monicQuadraticEval B C (-1) := by
      rw [monicQuadraticEval_neg_one]; nlinarith [sq_nonneg (B - 2)]
    rcases hroots.eq_or_eq_swap hw_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨hΔ, by simp [w₁]; linarith, ?_, hw1_norm, hw2_norm, hC_pos, hF1, hFm1⟩
      apply Complex.ext <;> simp [w₁, w₂]; ring
    · refine ⟨hΔ, by simp [w₂]; linarith, ?_, hw2_norm, hw1_norm, hC_pos, hF1, hFm1⟩
      apply Complex.ext <;> simp [w₁, w₂]; ring

private lemma real_rootPair_eval_one {B C r₁ r₂ : ℝ} (hsum : r₁ + r₂ = -B) (hmul : r₁ * r₂ = C) :
    monicQuadraticEval B C 1 = (1 - r₁) * (1 - r₂) := by
  rw [monicQuadraticEval_one]; nlinarith

private lemma real_rootPair_eval_neg_one {B C r₁ r₂ : ℝ}
    (hsum : r₁ + r₂ = -B) (hmul : r₁ * r₂ = C) :
    monicQuadraticEval B C (-1) = (1 + r₁) * (1 + r₂) := by
  rw [monicQuadraticEval_neg_one]; nlinarith

/-- Unconditional Jury stability criterion: both complex roots of $\lambda^2 + B \lambda + C$ lie
strictly inside the open unit disk if and only if $F(1) > 0$, $F(-1) > 0$, and $C < 1$. -/
theorem jury_norm_lt_one_unconditional_iff {B C : ℝ} {z₁ z₂ : ℂ}
    (hroots : IsQuadraticRootPair B C z₁ z₂) :
    ‖z₁‖ < 1 ∧ ‖z₂‖ < 1 ↔
      0 < monicQuadraticEval B C 1 ∧ 0 < monicQuadraticEval B C (-1) ∧ C < 1 := by
  rcases isQuadraticRootPair_dichotomy hroots with
    ⟨_, r₁, r₂, hsum, hmul, rfl, rfl⟩ | ⟨_, _, _, hn1, hn2, _, hF1, hFm1⟩
  · simp only [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    rw [real_rootPair_eval_one hsum hmul, real_rootPair_eval_neg_one hsum hmul, ← hmul]
    refine ⟨fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ ⟨by nlinarith, by nlinarith, by nlinarith⟩, ?_⟩
    rintro ⟨hp1, hpm1, hprod⟩
    exact ⟨⟨by by_contra hle; nlinarith, by by_contra hge; nlinarith⟩,
      ⟨by by_contra hle; nlinarith, by by_contra hge; nlinarith⟩⟩
  · refine ⟨fun ⟨_, _⟩ ↦ ⟨hF1, hFm1, by nlinarith [norm_nonneg z₁, hn1]⟩, fun ⟨_, _, _⟩ ↦ ?_⟩
    exact ⟨by by_contra hge; push Not at hge; nlinarith [hn1],
      by by_contra hge; push Not at hge; nlinarith [hn2]⟩

/-- Jury root-location criterion when $F(1) > 0$: both roots satisfy $|z_i| < 1$ if and only if
$F(-1) > 0$ and $C < 1$. -/
theorem jury_norm_lt_one_iff {B C : ℝ} {z₁ z₂ : ℂ}
    (hroots : IsQuadraticRootPair B C z₁ z₂) (hF1 : 0 < monicQuadraticEval B C 1) :
    ‖z₁‖ < 1 ∧ ‖z₂‖ < 1 ↔ 0 < monicQuadraticEval B C (-1) ∧ C < 1 := by
  rw [jury_norm_lt_one_unconditional_iff hroots]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hF1, h⟩⟩

/-- Jury criterion for $-1$ as a simple root of $\lambda^2 + B \lambda + C$: exactly one of
$z_1, z_2$ equals $-1$ if and only if $F(-1) = 0$ and $B \neq 2$. -/
theorem jury_neg_one_single_root_iff {B C : ℝ} {z₁ z₂ : ℂ}
    (hroots : IsQuadraticRootPair B C z₁ z₂) :
    (z₁ = -1 ∧ z₂ ≠ -1) ∨ (z₂ = -1 ∧ z₁ ≠ -1) ↔
      monicQuadraticEval B C (-1) = 0 ∧ B ≠ 2 := by
  constructor
  · have haux : ∀ {μ₁ μ₂ : ℂ}, IsQuadraticRootPair B C μ₁ μ₂ → μ₁ = -1 → μ₂ ≠ -1 →
        monicQuadraticEval B C (-1) = 0 ∧ B ≠ 2 := by
      intro μ₁ μ₂ hr h1 h2
      subst h1
      have hμ2 : μ₂ = (1 - B : ℂ) := by linear_combination hr.1
      have hC : (C : ℂ) = ((B - 1 : ℝ) : ℂ) := by
        push_cast; linear_combination -hr.2 - hr.1
      have hCreal : C = B - 1 := Complex.ofReal_injective hC
      refine ⟨by rw [monicQuadraticEval_neg_one]; linarith, fun hB2 ↦ h2 ?_⟩
      rw [hμ2, hB2]; norm_num
    rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
    · exact haux hroots h1 h2
    · exact haux hroots.symm h2 h1
  · rintro ⟨hFm1, hB2⟩
    have hC : C = B - 1 := by rw [monicQuadraticEval_neg_one] at hFm1; linarith
    have hpair : IsQuadraticRootPair B C (-1 : ℂ) ((1 - B : ℝ) : ℂ) :=
      ⟨by exact_mod_cast (by ring : (-1 : ℝ) + (1 - B) = -B),
       by rw [hC]; exact_mod_cast (by ring : (-1 : ℝ) * (1 - B) = B - 1)⟩
    have hne : ((1 - B : ℝ) : ℂ) ≠ -1 := fun heq ↦ by
      have hre := congr_arg Complex.re heq
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
      exact hB2 (by linarith)
    rcases hroots.eq_or_eq_swap hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, hne⟩
    · exact Or.inr ⟨rfl, hne⟩

/-- Jury saddle-root criterion when $F(1) > 0$: one root lies strictly inside the unit disk and the
other strictly outside if and only if $F(-1) < 0$. -/
theorem jury_saddle_roots_of_pos_iff {B C : ℝ} {z₁ z₂ : ℂ}
    (hroots : IsQuadraticRootPair B C z₁ z₂) (hF1 : 0 < monicQuadraticEval B C 1) :
    (‖z₁‖ < 1 ∧ 1 < ‖z₂‖) ∨ (‖z₂‖ < 1 ∧ 1 < ‖z₁‖) ↔
      monicQuadraticEval B C (-1) < 0 := by
  rcases isQuadraticRootPair_dichotomy hroots with
    ⟨_, r₁, r₂, hsum, hmul, rfl, rfl⟩ | ⟨_, _, _, hn1, hn2, _, _, hFm1⟩
  · simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [real_rootPair_eval_one hsum hmul] at hF1
    rw [real_rootPair_eval_neg_one hsum hmul]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
      · rw [abs_lt] at h1; rw [lt_abs] at h2; rcases h2 with hgt | hlt <;> nlinarith
      · rw [abs_lt] at h2; rw [lt_abs] at h1; rcases h1 with hgt | hlt <;> nlinarith
    · intro hFm1
      by_cases hp : 0 < 1 + r₁
      · have hm : 1 + r₂ < 0 := by nlinarith
        have hr1_lt1 : 0 < 1 - r₁ := by nlinarith
        exact Or.inl ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, lt_abs.mpr (Or.inr (by linarith))⟩
      · have hm : 1 + r₁ < 0 := lt_of_le_of_ne (le_of_not_gt hp) fun heq ↦ by
          rw [heq, zero_mul] at hFm1; exact lt_irrefl 0 hFm1
        have hp2 : 0 < 1 + r₂ := by nlinarith
        have hr2_lt1 : 0 < 1 - r₂ := by nlinarith
        exact Or.inr ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, lt_abs.mpr (Or.inr (by linarith))⟩
  · refine ⟨?_, fun hlt ↦ by linarith [hFm1]⟩
    rintro (⟨h1, h2⟩ | ⟨h2, h1⟩) <;>
      nlinarith [norm_nonneg z₁, norm_nonneg z₂, hn1, hn2]

/-- Jury exterior-root criterion when $F(1) > 0$: both roots satisfy $|z_i| > 1$ if and only if
$F(-1) > 0$ and $C > 1$. -/
theorem jury_norm_gt_one_of_pos_iff {B C : ℝ} {z₁ z₂ : ℂ}
    (hroots : IsQuadraticRootPair B C z₁ z₂) (hF1 : 0 < monicQuadraticEval B C 1) :
    1 < ‖z₁‖ ∧ 1 < ‖z₂‖ ↔ 0 < monicQuadraticEval B C (-1) ∧ 1 < C := by
  rcases isQuadraticRootPair_dichotomy hroots with
    ⟨_, r₁, r₂, hsum, hmul, rfl, rfl⟩ | ⟨_, _, _, hn1, hn2, _, _, hFm1⟩
  · simp only [Complex.norm_real, Real.norm_eq_abs, lt_abs]
    rw [real_rootPair_eval_one hsum hmul] at hF1
    rw [real_rootPair_eval_neg_one hsum hmul, ← hmul]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩ <;> exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hFm1, hprod⟩
      by_cases h1 : 1 < r₁
      · exact ⟨Or.inl h1, Or.inl (by nlinarith)⟩
      · have h1_lt : r₁ < 1 := lt_of_le_of_ne (le_of_not_gt h1) fun heq ↦ by
          rw [heq, sub_self, zero_mul] at hF1; exact lt_irrefl 0 hF1
        have h2_lt : r₂ < 1 := by nlinarith
        have h1_neg : r₁ < -1 := by
          by_contra hge
          push Not at hge
          have h2_pos : 0 < 1 + r₂ := by
            rcases lt_or_eq_of_le (by linarith : 0 ≤ 1 + r₁) with _ | heq
            · nlinarith
            · exfalso; rw [← heq, zero_mul] at hFm1; exact lt_irrefl 0 hFm1
          nlinarith
        exact ⟨Or.inr (by linarith), Or.inr (by nlinarith)⟩
  · refine ⟨fun ⟨_, _⟩ ↦ ⟨hFm1, by nlinarith [norm_nonneg z₁, hn1]⟩, fun ⟨_, _⟩ ↦ ?_⟩
    exact ⟨by by_contra hle; push Not at hle; nlinarith [norm_nonneg z₁, hn1],
      by by_contra hle; push Not at hle; nlinarith [norm_nonneg z₂, hn2]⟩

/-- Jury unit-circle conjugate-root criterion: $z_1, z_2$ are nonreal complex conjugates of modulus
$1$ if and only if $-2 < B < 2$ and $C = 1$. -/
theorem jury_nonreal_unit_circle_iff {B C : ℝ} {z₁ z₂ : ℂ}
    (hroots : IsQuadraticRootPair B C z₁ z₂) :
    z₁.im ≠ 0 ∧ z₂ = starRingEnd ℂ z₁ ∧ ‖z₁‖ = 1 ∧ ‖z₂‖ = 1 ↔
      -2 < B ∧ B < 2 ∧ C = 1 := by
  constructor
  · rintro ⟨him, hconj, hn1, _⟩
    have hprod_eq : (C : ℂ) = 1 := by
      calc (C : ℂ) = z₁ * z₂ := hroots.2.symm
        _ = z₁ * starRingEnd ℂ z₁ := by rw [hconj]
        _ = (‖z₁‖ ^ 2 : ℂ) := Complex.mul_conj' z₁
        _ = 1 := by rw [hn1]; norm_num
    have hC : C = 1 := Complex.ofReal_injective (by simpa using hprod_eq)
    have hB_re : -B = 2 * z₁.re := by
      have hre := congr_arg Complex.re hroots.1
      simp only [hconj, Complex.add_re, Complex.conj_re, Complex.neg_re, Complex.ofReal_re] at hre
      linarith
    have hnsq : z₁.re * z₁.re + z₁.im * z₁.im = 1 := by
      have hsq : Complex.normSq z₁ = 1 := by rw [Complex.normSq_eq_norm_sq, hn1, one_pow]
      simpa [Complex.normSq_apply] using hsq
    have him_pos : 0 < z₁.im * z₁.im := mul_self_pos.mpr him
    exact ⟨by nlinarith, by nlinarith, hC⟩
  · rintro ⟨hB1, hB2, rfl⟩
    rcases isQuadraticRootPair_dichotomy hroots with ⟨hge, _⟩ | ⟨_, him, hconj, hn1, hn2, _⟩
    · nlinarith
    · exact ⟨him, hconj, by nlinarith [norm_nonneg z₁], by nlinarith [norm_nonneg z₂]⟩

/-- Jury criterion for $-1$ as a double root of $\lambda^2 + B \lambda + C$: both roots equal $-1$
if and only if $F(-1) = 0$ and $B = 2$. -/
theorem jury_neg_one_double_root_iff {B C : ℝ} {z₁ z₂ : ℂ}
    (hroots : IsQuadraticRootPair B C z₁ z₂) :
    z₁ = -1 ∧ z₂ = -1 ↔ monicQuadraticEval B C (-1) = 0 ∧ B = 2 := by
  constructor
  · rintro ⟨rfl, rfl⟩
    have hB : B = 2 := by
      have hre := congr_arg Complex.re hroots.1; simp [Complex.ofReal_re] at hre; linarith
    have hC : C = 1 := by
      have hre := congr_arg Complex.re hroots.2; simp [Complex.ofReal_re] at hre; linarith
    exact ⟨by rw [monicQuadraticEval_neg_one, hB, hC]; ring, hB⟩
  · rintro ⟨hFm1, rfl⟩
    have hC : C = 1 := by rw [monicQuadraticEval_neg_one] at hFm1; linarith
    subst hC
    have hpair : IsQuadraticRootPair 2 1 (-1 : ℂ) (-1 : ℂ) := ⟨by norm_num, by norm_num⟩
    rcases hroots.eq_or_eq_swap hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- Jury root identification when $F(1) = 0$: one root of $\lambda^2 + B \lambda + C$ equals $1$
and the other root equals $C$. -/
theorem jury_one_root_other_eq {B C : ℝ} {z₁ z₂ : ℂ}
    (hroots : IsQuadraticRootPair B C z₁ z₂) (hF1 : monicQuadraticEval B C 1 = 0) :
    (z₁ = 1 ∧ z₂ = (C : ℂ)) ∨ (z₂ = 1 ∧ z₁ = (C : ℂ)) := by
  have hB : (1 : ℝ) + C = -B := by rw [monicQuadraticEval_one] at hF1; linarith
  have hpair : IsQuadraticRootPair B C 1 (C : ℂ) :=
    ⟨by exact_mod_cast hB, by simp⟩
  rcases hroots.eq_or_eq_swap hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private lemma jury_one_root_other_norm_pred_iff {B C : ℝ} {z₁ z₂ : ℂ} (P : ℝ → Prop)
    (hroots : IsQuadraticRootPair B C z₁ z₂) (hF1 : monicQuadraticEval B C 1 = 0) :
    (z₁ = 1 ∧ P ‖z₂‖) ∨ (z₂ = 1 ∧ P ‖z₁‖) ↔ P |C| := by
  constructor
  · rintro (⟨rfl, h2⟩ | ⟨rfl, h1⟩)
    · have hC : z₂ = (C : ℂ) := by simpa using hroots.2
      simpa [hC, Complex.norm_real, Real.norm_eq_abs] using h2
    · have hC : z₁ = (C : ℂ) := by simpa using hroots.2
      simpa [hC, Complex.norm_real, Real.norm_eq_abs] using h1
  · intro hC
    rcases jury_one_root_other_eq hroots hF1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, by simpa [Complex.norm_real, Real.norm_eq_abs] using hC⟩
    · exact Or.inr ⟨rfl, by simpa [Complex.norm_real, Real.norm_eq_abs] using hC⟩

/-- When $F(1) = 0$, one root equals $1$ and the other lies strictly inside the unit disk if and
only if $|C| < 1$. -/
theorem jury_one_root_other_norm_lt_one_iff {B C : ℝ} {z₁ z₂ : ℂ}
    (hroots : IsQuadraticRootPair B C z₁ z₂) (hF1 : monicQuadraticEval B C 1 = 0) :
    (z₁ = 1 ∧ ‖z₂‖ < 1) ∨ (z₂ = 1 ∧ ‖z₁‖ < 1) ↔ |C| < 1 :=
  jury_one_root_other_norm_pred_iff (· < 1) hroots hF1

/-- When $F(1) = 0$, one root equals $1$ and the other has modulus $1$ if and only if $|C| = 1$. -/
theorem jury_one_root_other_norm_eq_one_iff {B C : ℝ} {z₁ z₂ : ℂ}
    (hroots : IsQuadraticRootPair B C z₁ z₂) (hF1 : monicQuadraticEval B C 1 = 0) :
    (z₁ = 1 ∧ ‖z₂‖ = 1) ∨ (z₂ = 1 ∧ ‖z₁‖ = 1) ↔ |C| = 1 :=
  jury_one_root_other_norm_pred_iff (· = 1) hroots hF1

/-- When $F(1) = 0$, one root equals $1$ and the other lies strictly outside the unit disk if and
only if $1 < |C|$. -/
theorem jury_one_root_other_norm_gt_one_iff {B C : ℝ} {z₁ z₂ : ℂ}
    (hroots : IsQuadraticRootPair B C z₁ z₂) (hF1 : monicQuadraticEval B C 1 = 0) :
    (z₁ = 1 ∧ 1 < ‖z₂‖) ∨ (z₂ = 1 ∧ 1 < ‖z₁‖) ↔ 1 < |C| :=
  jury_one_root_other_norm_pred_iff (1 < ·) hroots hF1

/-- When $F(1) < 0$, both roots of $\lambda^2 + B \lambda + C$ are real, with one root strictly
greater than $1$ and the other root strictly less than $1$. -/
theorem jury_real_roots_of_neg {B C : ℝ} {z₁ z₂ : ℂ}
    (hroots : IsQuadraticRootPair B C z₁ z₂) (hF1 : monicQuadraticEval B C 1 < 0) :
    ∃ r₁ r₂ : ℝ, 1 < r₁ ∧ r₂ < 1 ∧
      ((z₁ = (r₁ : ℂ) ∧ z₂ = (r₂ : ℂ)) ∨ (z₂ = (r₁ : ℂ) ∧ z₁ = (r₂ : ℂ))) := by
  rcases isQuadraticRootPair_dichotomy hroots with
    ⟨_, a, b, hsum, hmul, rfl, rfl⟩ | ⟨_, _, _, _, _, _, hpos, _⟩
  · rw [real_rootPair_eval_one hsum hmul] at hF1
    by_cases ha : 1 < a
    · exact ⟨a, b, ha, by nlinarith, Or.inl ⟨rfl, rfl⟩⟩
    · have ha_lt : a < 1 := lt_of_le_of_ne (le_of_not_gt ha) fun heq ↦ by
        rw [heq, sub_self, zero_mul] at hF1; exact lt_irrefl 0 hF1
      exact ⟨b, a, by nlinarith, ha_lt, Or.inr ⟨rfl, rfl⟩⟩
  · linarith

/-- For a real root pair $(r_1, r_2)$ of $\lambda^2 + B \lambda + C$ with $1 < r_1$, the second root
satisfies $r_2 < -1$ if and only if $F(-1) < 0$. -/
theorem jury_second_root_lt_neg_one_iff {B C r₁ r₂ : ℝ}
    (hroots : IsQuadraticRootPair B C (r₁ : ℂ) (r₂ : ℂ)) (hr₁ : 1 < r₁) :
    r₂ < -1 ↔ monicQuadraticEval B C (-1) < 0 := by
  have hsum : r₁ + r₂ = -B := Complex.ofReal_injective (by simpa using hroots.1)
  have hmul : r₁ * r₂ = C := Complex.ofReal_injective (by simpa using hroots.2)
  rw [real_rootPair_eval_neg_one hsum hmul]
  exact ⟨fun hr₂ ↦ by nlinarith, fun hFm1 ↦ by nlinarith⟩

/-- For a real root pair $(r_1, r_2)$ of $\lambda^2 + B \lambda + C$ with $1 < r_1$, the second root
satisfies $r_2 = -1$ if and only if $F(-1) = 0$. -/
theorem jury_second_root_eq_neg_one_iff {B C r₁ r₂ : ℝ}
    (hroots : IsQuadraticRootPair B C (r₁ : ℂ) (r₂ : ℂ)) (hr₁ : 1 < r₁) :
    r₂ = -1 ↔ monicQuadraticEval B C (-1) = 0 := by
  have hsum : r₁ + r₂ = -B := Complex.ofReal_injective (by simpa using hroots.1)
  have hmul : r₁ * r₂ = C := Complex.ofReal_injective (by simpa using hroots.2)
  rw [real_rootPair_eval_neg_one hsum hmul]
  exact ⟨fun hr₂ ↦ by rw [hr₂]; ring, fun hFm1 ↦ by nlinarith⟩

/-- For a real root pair $(r_1, r_2)$ of $\lambda^2 + B \lambda + C$ with $1 < r_1$ and $r_2 < 1$,
the second root lies in $(-1, 1)$ if and only if $0 < F(-1)$. -/
theorem jury_second_root_mem_Ioo_iff {B C r₁ r₂ : ℝ}
    (hroots : IsQuadraticRootPair B C (r₁ : ℂ) (r₂ : ℂ)) (hr₁ : 1 < r₁) (hr₂ : r₂ < 1) :
    -1 < r₂ ∧ r₂ < 1 ↔ 0 < monicQuadraticEval B C (-1) := by
  have hsum : r₁ + r₂ = -B := Complex.ofReal_injective (by simpa using hroots.1)
  have hmul : r₁ * r₂ = C := Complex.ofReal_injective (by simpa using hroots.2)
  rw [real_rootPair_eval_neg_one hsum hmul]
  exact ⟨fun ⟨_, _⟩ ↦ by nlinarith, fun hFm1 ↦ ⟨by nlinarith, hr₂⟩⟩

/-- Jury exterior-root criterion when $F(1) < 0$: both roots satisfy $|z_i| > 1$ if and only if
$F(-1) < 0$. -/
theorem jury_norm_gt_one_of_neg_iff {B C : ℝ} {z₁ z₂ : ℂ}
    (hroots : IsQuadraticRootPair B C z₁ z₂) (hF1 : monicQuadraticEval B C 1 < 0) :
    1 < ‖z₁‖ ∧ 1 < ‖z₂‖ ↔ monicQuadraticEval B C (-1) < 0 := by
  have hreal : ∀ {r₁ r₂ : ℝ}, IsQuadraticRootPair B C (r₁ : ℂ) (r₂ : ℂ) → 1 < r₁ → r₂ < 1 →
      (1 < ‖(r₁ : ℂ)‖ ∧ 1 < ‖(r₂ : ℂ)‖ ↔ monicQuadraticEval B C (-1) < 0) := by
    intro r₁ r₂ hr hr₁ hr₂
    rw [← jury_second_root_lt_neg_one_iff hr hr₁]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    have hr₁_abs : 1 < |r₁| := lt_of_lt_of_le hr₁ (le_abs_self r₁)
    refine ⟨fun ⟨_, h2⟩ ↦ ?_, fun hlt ↦ ⟨hr₁_abs, lt_abs.mpr (Or.inr (by linarith))⟩⟩
    rcases lt_abs.mp h2 with hgt | hlt <;> linarith
  obtain ⟨r₁, r₂, hr₁, hr₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := jury_real_roots_of_neg hroots hF1
  · exact hreal hroots hr₁ hr₂
  · rw [and_comm]
    exact hreal hroots.symm hr₁ hr₂

/-- Jury saddle-root criterion when $F(1) < 0$: one root lies strictly inside the unit disk and the
other strictly outside if and only if $0 < F(-1)$. -/
theorem jury_saddle_roots_of_neg_iff {B C : ℝ} {z₁ z₂ : ℂ}
    (hroots : IsQuadraticRootPair B C z₁ z₂) (hF1 : monicQuadraticEval B C 1 < 0) :
    (‖z₁‖ < 1 ∧ 1 < ‖z₂‖) ∨ (‖z₂‖ < 1 ∧ 1 < ‖z₁‖) ↔
      0 < monicQuadraticEval B C (-1) := by
  have hreal : ∀ {r₁ r₂ : ℝ}, IsQuadraticRootPair B C (r₁ : ℂ) (r₂ : ℂ) → 1 < r₁ → r₂ < 1 →
      ((‖(r₁ : ℂ)‖ < 1 ∧ 1 < ‖(r₂ : ℂ)‖) ∨ (‖(r₂ : ℂ)‖ < 1 ∧ 1 < ‖(r₁ : ℂ)‖) ↔
        0 < monicQuadraticEval B C (-1)) := by
    intro r₁ r₂ hr hr₁ hr₂
    rw [← jury_second_root_mem_Ioo_iff hr hr₁ hr₂]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    have hr₁_abs : 1 < |r₁| := lt_of_lt_of_le hr₁ (le_abs_self r₁)
    refine ⟨?_, fun hmem ↦ Or.inr ⟨abs_lt.mpr hmem, hr₁_abs⟩⟩
    rintro (⟨h1, _⟩ | ⟨h2, _⟩)
    · linarith
    · exact abs_lt.mp h2
  obtain ⟨r₁, r₂, hr₁, hr₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := jury_real_roots_of_neg hroots hF1
  · exact hreal hroots hr₁ hr₂
  · rw [or_comm]
    exact hreal hroots.symm hr₁ hr₂

/-- When $F(1) < 0$, at least one root of $\lambda^2 + B \lambda + C$ lies on the unit circle if and
only if $F(-1) = 0$. -/
theorem jury_norm_eq_one_of_neg_iff {B C : ℝ} {z₁ z₂ : ℂ}
    (hroots : IsQuadraticRootPair B C z₁ z₂) (hF1 : monicQuadraticEval B C 1 < 0) :
    ‖z₁‖ = 1 ∨ ‖z₂‖ = 1 ↔ monicQuadraticEval B C (-1) = 0 := by
  have hreal : ∀ {r₁ r₂ : ℝ}, IsQuadraticRootPair B C (r₁ : ℂ) (r₂ : ℂ) → 1 < r₁ → r₂ < 1 →
      (‖(r₁ : ℂ)‖ = 1 ∨ ‖(r₂ : ℂ)‖ = 1 ↔ monicQuadraticEval B C (-1) = 0) := by
    intro r₁ r₂ hr hr₁ hr₂
    rw [← jury_second_root_eq_neg_one_iff hr hr₁]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    have hr₁_ne : |r₁| ≠ 1 := ne_of_gt (lt_of_lt_of_le hr₁ (le_abs_self r₁))
    refine ⟨?_, fun hr₂_eq ↦ Or.inr (by rw [hr₂_eq]; norm_num)⟩
    rintro (h1 | h2)
    · exact absurd h1 hr₁_ne
    · rcases eq_or_eq_neg_of_abs_eq h2 with rfl | hneg
      · linarith
      · exact hneg
  obtain ⟨r₁, r₂, hr₁, hr₂, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := jury_real_roots_of_neg hroots hF1
  · exact hreal hroots hr₁ hr₂
  · rw [or_comm]
    exact hreal hroots.symm hr₁ hr₂

end QuadraticPolynomial

section PlanarJacobianAndStability

/-- The $2 \times 2$ Jacobian matrix of a planar map $W : \mathbb{R} \times \mathbb{R} \to
\mathbb{R} \times \mathbb{R}$ at $z \in \mathbb{R} \times \mathbb{R}$, formed from the columns of
the Fréchet derivative `fderiv ℝ W z` along $(1, 0)$ and $(0, 1)$. -/
@[expose] noncomputable def planarJacobianMatrix (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then (fderiv ℝ W z (1, 0)).1 else (fderiv ℝ W z (0, 1)).1
    else
      if j = 0 then (fderiv ℝ W z (1, 0)).2 else (fderiv ℝ W z (0, 1)).2

/-- Definitional unfolding of `PaperLib.Dynamics.planarJacobianMatrix`. -/
lemma planarJacobianMatrix_def (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    planarJacobianMatrix W z =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then (fderiv ℝ W z (1, 0)).1 else (fderiv ℝ W z (0, 1)).1
        else
          if j = 0 then (fderiv ℝ W z (1, 0)).2 else (fderiv ℝ W z (0, 1)).2 := rfl

/-- Top-left entry $(0, 0)$ of `PaperLib.Dynamics.planarJacobianMatrix`. -/
@[simp, grind =] lemma planarJacobianMatrix_zero_zero (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    planarJacobianMatrix W z 0 0 = (fderiv ℝ W z (1, 0)).1 := rfl

/-- Top-right entry $(0, 1)$ of `PaperLib.Dynamics.planarJacobianMatrix`. -/
@[simp, grind =] lemma planarJacobianMatrix_zero_one (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    planarJacobianMatrix W z 0 1 = (fderiv ℝ W z (0, 1)).1 := rfl

/-- Bottom-left entry $(1, 0)$ of `PaperLib.Dynamics.planarJacobianMatrix`. -/
@[simp, grind =] lemma planarJacobianMatrix_one_zero (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    planarJacobianMatrix W z 1 0 = (fderiv ℝ W z (1, 0)).2 := rfl

/-- Bottom-right entry $(1, 1)$ of `PaperLib.Dynamics.planarJacobianMatrix`. -/
@[simp, grind =] lemma planarJacobianMatrix_one_one (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    planarJacobianMatrix W z 1 1 = (fderiv ℝ W z (0, 1)).2 := rfl

/-- Explicit matrix representation of `PaperLib.Dynamics.planarJacobianMatrix` from a Fréchet
derivative witness `HasFDerivAt W L z`. -/
theorem planarJacobianMatrix_of_hasFDerivAt {W : ℝ × ℝ → ℝ × ℝ} {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    {z : ℝ × ℝ} (hL : HasFDerivAt W L z) :
    planarJacobianMatrix W z =
      Matrix.of fun i j ↦
        if i = 0 then
          if j = 0 then (L (1, 0)).1 else (L (0, 1)).1
        else
          if j = 0 then (L (1, 0)).2 else (L (0, 1)).2 := by
  rw [planarJacobianMatrix_def, hL.fderiv]

/-- Top-left entry $(0, 0)$ of `PaperLib.Dynamics.planarJacobianMatrix` from
`HasFDerivAt W L z`. -/
lemma planarJacobianMatrix_zero_zero_of_hasFDerivAt
    {W : ℝ × ℝ → ℝ × ℝ} {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {z : ℝ × ℝ} (hL : HasFDerivAt W L z) :
    planarJacobianMatrix W z 0 0 = (L (1, 0)).1 := by
  rw [planarJacobianMatrix_zero_zero, hL.fderiv]

/-- Top-right entry $(0, 1)$ of `PaperLib.Dynamics.planarJacobianMatrix` from
`HasFDerivAt W L z`. -/
lemma planarJacobianMatrix_zero_one_of_hasFDerivAt
    {W : ℝ × ℝ → ℝ × ℝ} {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {z : ℝ × ℝ} (hL : HasFDerivAt W L z) :
    planarJacobianMatrix W z 0 1 = (L (0, 1)).1 := by
  rw [planarJacobianMatrix_zero_one, hL.fderiv]

/-- Bottom-left entry $(1, 0)$ of `PaperLib.Dynamics.planarJacobianMatrix` from
`HasFDerivAt W L z`. -/
lemma planarJacobianMatrix_one_zero_of_hasFDerivAt
    {W : ℝ × ℝ → ℝ × ℝ} {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {z : ℝ × ℝ} (hL : HasFDerivAt W L z) :
    planarJacobianMatrix W z 1 0 = (L (1, 0)).2 := by
  rw [planarJacobianMatrix_one_zero, hL.fderiv]

/-- Bottom-right entry $(1, 1)$ of `PaperLib.Dynamics.planarJacobianMatrix` from
`HasFDerivAt W L z`. -/
lemma planarJacobianMatrix_one_one_of_hasFDerivAt
    {W : ℝ × ℝ → ℝ × ℝ} {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {z : ℝ × ℝ} (hL : HasFDerivAt W L z) :
    planarJacobianMatrix W z 1 1 = (L (0, 1)).2 := by
  rw [planarJacobianMatrix_one_one, hL.fderiv]

/-- Trace of `PaperLib.Dynamics.planarJacobianMatrix` from `HasFDerivAt W L z`. -/
theorem trace_planarJacobianMatrix_of_hasFDerivAt
    {W : ℝ × ℝ → ℝ × ℝ} {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {z : ℝ × ℝ} (hL : HasFDerivAt W L z) :
    Matrix.trace (planarJacobianMatrix W z) = (L (1, 0)).1 + (L (0, 1)).2 := by
  rw [Matrix.trace_fin_two, planarJacobianMatrix_zero_zero_of_hasFDerivAt hL,
    planarJacobianMatrix_one_one_of_hasFDerivAt hL]

/-- Determinant of `PaperLib.Dynamics.planarJacobianMatrix` from `HasFDerivAt W L z`. -/
theorem det_planarJacobianMatrix_of_hasFDerivAt
    {W : ℝ × ℝ → ℝ × ℝ} {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {z : ℝ × ℝ} (hL : HasFDerivAt W L z) :
    Matrix.det (planarJacobianMatrix W z) =
      (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  rw [Matrix.det_fin_two, planarJacobianMatrix_zero_zero_of_hasFDerivAt hL,
    planarJacobianMatrix_zero_one_of_hasFDerivAt hL,
    planarJacobianMatrix_one_zero_of_hasFDerivAt hL,
    planarJacobianMatrix_one_one_of_hasFDerivAt hL]

/-- Linear coefficient $B = -\mathrm{tr}(D W(z))$ of the Jacobian characteristic polynomial of $W$
at $z$. -/
@[expose] noncomputable def planarCharPolyB (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : ℝ :=
  -Matrix.trace (planarJacobianMatrix W z)

/-- Definitional unfolding of `PaperLib.Dynamics.planarCharPolyB`. -/
lemma planarCharPolyB_def (W : ℝ × ℝ → ℝ × ℝ) :
    planarCharPolyB W = fun z ↦ -Matrix.trace (planarJacobianMatrix W z) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.planarCharPolyB` as $-\mathrm{tr}(J_W(z))$. -/
@[simp, grind =] lemma planarCharPolyB_apply (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    planarCharPolyB W z = -Matrix.trace (planarJacobianMatrix W z) := rfl

/-- Formula for `PaperLib.Dynamics.planarCharPolyB` from `HasFDerivAt W L z`. -/
theorem planarCharPolyB_of_hasFDerivAt
    {W : ℝ × ℝ → ℝ × ℝ} {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {z : ℝ × ℝ} (hL : HasFDerivAt W L z) :
    planarCharPolyB W z = -((L (1, 0)).1 + (L (0, 1)).2) := by
  rw [planarCharPolyB_apply, trace_planarJacobianMatrix_of_hasFDerivAt hL]

/-- Constant term $C = \det(D W(z))$ of the Jacobian characteristic polynomial of $W$ at $z$. -/
@[expose] noncomputable def planarCharPolyC (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : ℝ :=
  Matrix.det (planarJacobianMatrix W z)

/-- Definitional unfolding of `PaperLib.Dynamics.planarCharPolyC`. -/
lemma planarCharPolyC_def (W : ℝ × ℝ → ℝ × ℝ) :
    planarCharPolyC W = fun z ↦ Matrix.det (planarJacobianMatrix W z) := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.planarCharPolyC` as $\det(J_W(z))$. -/
@[simp, grind =] lemma planarCharPolyC_apply (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    planarCharPolyC W z = Matrix.det (planarJacobianMatrix W z) := rfl

/-- Formula for `PaperLib.Dynamics.planarCharPolyC` from `HasFDerivAt W L z`. -/
theorem planarCharPolyC_of_hasFDerivAt
    {W : ℝ × ℝ → ℝ × ℝ} {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {z : ℝ × ℝ} (hL : HasFDerivAt W L z) :
    planarCharPolyC W z = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  rw [planarCharPolyC_apply, det_planarJacobianMatrix_of_hasFDerivAt hL]

/-- The real characteristic polynomial of `PaperLib.Dynamics.planarJacobianMatrix W z` equals
`PaperLib.Dynamics.monicQuadraticPoly (planarCharPolyB W z) (planarCharPolyC W z)`. -/
theorem charpoly_planarJacobianMatrix (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    (planarJacobianMatrix W z).charpoly =
      monicQuadraticPoly (planarCharPolyB W z) (planarCharPolyC W z) := by
  rw [Matrix.charpoly_fin_two, monicQuadraticPoly_def, planarCharPolyB_apply,
    planarCharPolyC_apply, map_neg, neg_mul, sub_eq_add_neg]

/-- The characteristic polynomial of the complexified Jacobian matrix equals the complexification of
`PaperLib.Dynamics.monicQuadraticPoly (planarCharPolyB W z) (planarCharPolyC W z)`. -/
theorem charpoly_map_planarJacobianMatrix (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    Matrix.charpoly ((planarJacobianMatrix W z).map (algebraMap ℝ ℂ)) =
      Polynomial.map (algebraMap ℝ ℂ)
        (monicQuadraticPoly (planarCharPolyB W z) (planarCharPolyC W z)) := by
  rw [Matrix.charpoly_map, charpoly_planarJacobianMatrix]

/-- A complex number $\mu \in \mathbb{C}$ is an eigenvalue of the planar Jacobian of $W$ at $z$ if
it is a root of the complexified characteristic polynomial of `planarJacobianMatrix W z`. -/
@[expose] def IsPlanarJacobianEigenvalue (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) (μ : ℂ) : Prop :=
  (Matrix.charpoly ((planarJacobianMatrix W z).map (algebraMap ℝ ℂ))).IsRoot μ

/-- Definitional unfolding of `PaperLib.Dynamics.IsPlanarJacobianEigenvalue`. -/
lemma isPlanarJacobianEigenvalue_def (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) (μ : ℂ) :
    IsPlanarJacobianEigenvalue W z μ =
      (Matrix.charpoly ((planarJacobianMatrix W z).map (algebraMap ℝ ℂ))).IsRoot μ := rfl

/-- Characterization of `PaperLib.Dynamics.IsPlanarJacobianEigenvalue` as vanishing of the
complexified characteristic quadratic
`monicQuadraticPoly (planarCharPolyB W z) (planarCharPolyC W z)`. -/
@[simp, grind =] theorem isPlanarJacobianEigenvalue_iff
    {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} {μ : ℂ} :
    IsPlanarJacobianEigenvalue W z μ ↔
      Polynomial.eval μ (Polynomial.map (algebraMap ℝ ℂ)
        (monicQuadraticPoly (planarCharPolyB W z) (planarCharPolyC W z))) = 0 := by
  rw [isPlanarJacobianEigenvalue_def, charpoly_map_planarJacobianMatrix, Polynomial.IsRoot.def]

/-- Algebraic expansion of `PaperLib.Dynamics.IsPlanarJacobianEigenvalue W z μ` as
$\mu^2 + B \mu + C = 0$. -/
theorem isPlanarJacobianEigenvalue_iff_quad_eq_zero
    {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} {μ : ℂ} :
    IsPlanarJacobianEigenvalue W z μ ↔
      μ ^ 2 + (planarCharPolyB W z : ℂ) * μ + (planarCharPolyC W z : ℂ) = 0 := by
  rw [isPlanarJacobianEigenvalue_iff, Polynomial.eval_map_algebraMap, aeval_monicQuadraticPoly]
  rfl

/-- Given a Vieta root pair $(z_1, z_2)$ for the Jacobian characteristic polynomial at $z$, the
complex eigenvalues of $D W(z)$ are precisely $z_1$ and $z_2$. -/
theorem isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair
    {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} {z₁ z₂ μ : ℂ}
    (hroots : IsQuadraticRootPair (planarCharPolyB W z) (planarCharPolyC W z) z₁ z₂) :
    IsPlanarJacobianEigenvalue W z μ ↔ μ = z₁ ∨ μ = z₂ := by
  rw [isPlanarJacobianEigenvalue_iff_quad_eq_zero, hroots.quad_eq_zero_iff]

/-- A planar equilibrium $z$ of $W$ is hyperbolic if $W(z) = z$, $W$ is Fréchet differentiable at
$z$, and no complex eigenvalue of $D W(z)$ lies on the unit circle $|\mu| = 1$. -/
@[expose] def IsPlanarHyperbolicFixedPt (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : Prop :=
  Function.IsFixedPt W z ∧ DifferentiableAt ℝ W z ∧
    ∀ μ : ℂ, IsPlanarJacobianEigenvalue W z μ → ‖μ‖ ≠ 1

/-- Definitional unfolding of `PaperLib.Dynamics.IsPlanarHyperbolicFixedPt`. -/
lemma isPlanarHyperbolicFixedPt_def (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    IsPlanarHyperbolicFixedPt W z =
      (Function.IsFixedPt W z ∧ DifferentiableAt ℝ W z ∧
        ∀ μ : ℂ, IsPlanarJacobianEigenvalue W z μ → ‖μ‖ ≠ 1) := rfl

/-- Characterization of `PaperLib.Dynamics.IsPlanarHyperbolicFixedPt`. -/
@[grind =] lemma isPlanarHyperbolicFixedPt_iff {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} :
    IsPlanarHyperbolicFixedPt W z ↔
      Function.IsFixedPt W z ∧ DifferentiableAt ℝ W z ∧
        ∀ μ : ℂ, IsPlanarJacobianEigenvalue W z μ → ‖μ‖ ≠ 1 := Iff.rfl

/-- A hyperbolic planar fixed point is fixed by $W$. -/
lemma IsPlanarHyperbolicFixedPt.isFixedPt {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (h : IsPlanarHyperbolicFixedPt W z) : Function.IsFixedPt W z := h.1

/-- A hyperbolic planar fixed point is a point of Fréchet differentiability of $W$. -/
lemma IsPlanarHyperbolicFixedPt.differentiableAt {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (h : IsPlanarHyperbolicFixedPt W z) : DifferentiableAt ℝ W z := h.2.1

/-- A planar equilibrium $z$ of $W$ is attracting if $W(z) = z$, $W$ is Fréchet differentiable at
$z$, and every complex eigenvalue of $D W(z)$ satisfies $|\mu| < 1$. -/
@[expose] def IsPlanarAttractingFixedPt (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : Prop :=
  Function.IsFixedPt W z ∧ DifferentiableAt ℝ W z ∧
    ∀ μ : ℂ, IsPlanarJacobianEigenvalue W z μ → ‖μ‖ < 1

/-- Definitional unfolding of `PaperLib.Dynamics.IsPlanarAttractingFixedPt`. -/
lemma isPlanarAttractingFixedPt_def (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    IsPlanarAttractingFixedPt W z =
      (Function.IsFixedPt W z ∧ DifferentiableAt ℝ W z ∧
        ∀ μ : ℂ, IsPlanarJacobianEigenvalue W z μ → ‖μ‖ < 1) := rfl

/-- Characterization of `PaperLib.Dynamics.IsPlanarAttractingFixedPt`. -/
@[grind =] lemma isPlanarAttractingFixedPt_iff {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} :
    IsPlanarAttractingFixedPt W z ↔
      Function.IsFixedPt W z ∧ DifferentiableAt ℝ W z ∧
        ∀ μ : ℂ, IsPlanarJacobianEigenvalue W z μ → ‖μ‖ < 1 := Iff.rfl

/-- An attracting planar fixed point is fixed by $W$. -/
lemma IsPlanarAttractingFixedPt.isFixedPt {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (h : IsPlanarAttractingFixedPt W z) : Function.IsFixedPt W z := h.1

/-- An attracting planar fixed point is a point of Fréchet differentiability of $W$. -/
lemma IsPlanarAttractingFixedPt.differentiableAt {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (h : IsPlanarAttractingFixedPt W z) : DifferentiableAt ℝ W z := h.2.1

/-- Every attracting planar fixed point is hyperbolic. -/
theorem IsPlanarAttractingFixedPt.isPlanarHyperbolicFixedPt {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (h : IsPlanarAttractingFixedPt W z) : IsPlanarHyperbolicFixedPt W z :=
  ⟨h.1, h.2.1, fun μ hμ ↦ ne_of_lt (h.2.2 μ hμ)⟩

/-- A planar equilibrium $z$ of $W$ is repelling if $W(z) = z$, $W$ is Fréchet differentiable at
$z$, and every complex eigenvalue of $D W(z)$ satisfies $1 < |\mu|$. -/
@[expose] def IsPlanarRepellingFixedPt (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : Prop :=
  Function.IsFixedPt W z ∧ DifferentiableAt ℝ W z ∧
    ∀ μ : ℂ, IsPlanarJacobianEigenvalue W z μ → 1 < ‖μ‖

/-- Definitional unfolding of `PaperLib.Dynamics.IsPlanarRepellingFixedPt`. -/
lemma isPlanarRepellingFixedPt_def (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    IsPlanarRepellingFixedPt W z =
      (Function.IsFixedPt W z ∧ DifferentiableAt ℝ W z ∧
        ∀ μ : ℂ, IsPlanarJacobianEigenvalue W z μ → 1 < ‖μ‖) := rfl

/-- Characterization of `PaperLib.Dynamics.IsPlanarRepellingFixedPt`. -/
@[grind =] lemma isPlanarRepellingFixedPt_iff {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} :
    IsPlanarRepellingFixedPt W z ↔
      Function.IsFixedPt W z ∧ DifferentiableAt ℝ W z ∧
        ∀ μ : ℂ, IsPlanarJacobianEigenvalue W z μ → 1 < ‖μ‖ := Iff.rfl

/-- A repelling planar fixed point is fixed by $W$. -/
lemma IsPlanarRepellingFixedPt.isFixedPt {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (h : IsPlanarRepellingFixedPt W z) : Function.IsFixedPt W z := h.1

/-- A repelling planar fixed point is a point of Fréchet differentiability of $W$. -/
lemma IsPlanarRepellingFixedPt.differentiableAt {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (h : IsPlanarRepellingFixedPt W z) : DifferentiableAt ℝ W z := h.2.1

/-- Every repelling planar fixed point is hyperbolic. -/
theorem IsPlanarRepellingFixedPt.isPlanarHyperbolicFixedPt {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (h : IsPlanarRepellingFixedPt W z) : IsPlanarHyperbolicFixedPt W z :=
  ⟨h.1, h.2.1, fun μ hμ ↦ ne_of_gt (h.2.2 μ hμ)⟩

/-- An attracting planar fixed point is never repelling. -/
theorem IsPlanarAttractingFixedPt.not_isPlanarRepellingFixedPt {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (h : IsPlanarAttractingFixedPt W z) : ¬ IsPlanarRepellingFixedPt W z := by
  intro hrep
  obtain ⟨z₁, z₂, hroots⟩ := exists_isQuadraticRootPair (planarCharPolyB W z) (planarCharPolyC W z)
  have heig : IsPlanarJacobianEigenvalue W z z₁ :=
    (isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inl rfl)
  exact lt_irrefl (1 : ℝ) ((hrep.2.2 z₁ heig).trans (h.2.2 z₁ heig))

/-- A planar equilibrium $z$ of $W$ is a saddle if it is hyperbolic and neither attracting nor
repelling. -/
@[expose] def IsPlanarSaddleFixedPt (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : Prop :=
  IsPlanarHyperbolicFixedPt W z ∧ ¬ IsPlanarAttractingFixedPt W z ∧
    ¬ IsPlanarRepellingFixedPt W z

/-- Definitional unfolding of `PaperLib.Dynamics.IsPlanarSaddleFixedPt`. -/
lemma isPlanarSaddleFixedPt_def (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    IsPlanarSaddleFixedPt W z =
      (IsPlanarHyperbolicFixedPt W z ∧ ¬ IsPlanarAttractingFixedPt W z ∧
        ¬ IsPlanarRepellingFixedPt W z) := rfl

/-- Characterization of `PaperLib.Dynamics.IsPlanarSaddleFixedPt`. -/
@[grind =] lemma isPlanarSaddleFixedPt_iff {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} :
    IsPlanarSaddleFixedPt W z ↔
      IsPlanarHyperbolicFixedPt W z ∧ ¬ IsPlanarAttractingFixedPt W z ∧
        ¬ IsPlanarRepellingFixedPt W z := Iff.rfl

/-- Every saddle planar fixed point is hyperbolic. -/
theorem IsPlanarSaddleFixedPt.isPlanarHyperbolicFixedPt {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (h : IsPlanarSaddleFixedPt W z) : IsPlanarHyperbolicFixedPt W z := h.1

/-- A saddle planar fixed point is never attracting. -/
theorem IsPlanarSaddleFixedPt.not_isPlanarAttractingFixedPt {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (h : IsPlanarSaddleFixedPt W z) : ¬ IsPlanarAttractingFixedPt W z := h.2.1

/-- A saddle planar fixed point is never repelling. -/
theorem IsPlanarSaddleFixedPt.not_isPlanarRepellingFixedPt {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (h : IsPlanarSaddleFixedPt W z) : ¬ IsPlanarRepellingFixedPt W z := h.2.2

/-- Eigenvalue characterization of a planar saddle fixed point: $z$ is a saddle of $W$ if and only
if $W(z) = z$, $W$ is Fréchet differentiable at $z$, and $D W(z)$ admits one eigenvalue strictly
inside the unit disk and one eigenvalue strictly outside the unit disk. -/
theorem isPlanarSaddleFixedPt_iff_exists_eigenvalues {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} :
    IsPlanarSaddleFixedPt W z ↔
      Function.IsFixedPt W z ∧ DifferentiableAt ℝ W z ∧
        ∃ μ₁ μ₂ : ℂ, IsPlanarJacobianEigenvalue W z μ₁ ∧
          IsPlanarJacobianEigenvalue W z μ₂ ∧ ‖μ₁‖ < 1 ∧ 1 < ‖μ₂‖ := by
  obtain ⟨z₁, z₂, hroots⟩ := exists_isQuadraticRootPair (planarCharPolyB W z) (planarCharPolyC W z)
  have heig : ∀ μ, IsPlanarJacobianEigenvalue W z μ ↔ μ = z₁ ∨ μ = z₂ :=
    fun μ ↦ isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots
  constructor
  · rintro ⟨⟨hfix, hdiff, hhyp⟩, hnattr, hnrep⟩
    refine ⟨hfix, hdiff, ?_⟩
    have hn1 : ‖z₁‖ ≠ 1 := hhyp z₁ ((heig z₁).mpr (Or.inl rfl))
    have hn2 : ‖z₂‖ ≠ 1 := hhyp z₂ ((heig z₂).mpr (Or.inr rfl))
    rcases lt_or_gt_of_ne hn1 with h1_lt | h1_gt <;> rcases lt_or_gt_of_ne hn2 with h2_lt | h2_gt
    · exfalso; apply hnattr; refine ⟨hfix, hdiff, fun μ hμ ↦ ?_⟩
      rcases (heig μ).mp hμ with rfl | rfl <;> assumption
    · exact ⟨z₁, z₂, (heig z₁).mpr (Or.inl rfl), (heig z₂).mpr (Or.inr rfl), h1_lt, h2_gt⟩
    · exact ⟨z₂, z₁, (heig z₂).mpr (Or.inr rfl), (heig z₁).mpr (Or.inl rfl), h2_lt, h1_gt⟩
    · exfalso; apply hnrep; refine ⟨hfix, hdiff, fun μ hμ ↦ ?_⟩
      rcases (heig μ).mp hμ with rfl | rfl <;> assumption
  · rintro ⟨hfix, hdiff, μ₁, μ₂, hμ₁, hμ₂, hlt, hgt⟩
    have hne : μ₁ ≠ μ₂ := fun heq ↦ lt_irrefl (1 : ℝ) (hgt.trans (heq ▸ hlt))
    have hcases : (μ₁ = z₁ ∧ μ₂ = z₂) ∨ (μ₁ = z₂ ∧ μ₂ = z₁) := by
      rcases (heig μ₁).mp hμ₁ with rfl | rfl <;> rcases (heig μ₂).mp hμ₂ with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hne
    refine ⟨⟨hfix, hdiff, fun μ hμ ↦ ?_⟩,
      fun hattr ↦ lt_irrefl (1 : ℝ) (hgt.trans (hattr.2.2 μ₂ hμ₂)),
      fun hrep ↦ lt_irrefl (1 : ℝ) ((hrep.2.2 μ₁ hμ₁).trans hlt)⟩
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases (heig μ).mp hμ with rfl | rfl
    · exact ne_of_lt hlt
    · exact ne_of_gt hgt
    · exact ne_of_gt hgt
    · exact ne_of_lt hlt

/-- A planar equilibrium $z$ of $W$ is semi-attracting (at unit eigenvalue $1$) if $W(z) = z$, $W$
is Fréchet differentiable at $z$, and the Jacobian characteristic polynomial has root pair
$(1, z_2)$ with $|z_2| < 1$. -/
@[expose] def IsPlanarSemiAttractingFixedPt (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : Prop :=
  Function.IsFixedPt W z ∧ DifferentiableAt ℝ W z ∧
    ∃ z₂ : ℂ, IsQuadraticRootPair (planarCharPolyB W z) (planarCharPolyC W z) 1 z₂ ∧ ‖z₂‖ < 1

/-- Definitional unfolding of `PaperLib.Dynamics.IsPlanarSemiAttractingFixedPt`. -/
lemma isPlanarSemiAttractingFixedPt_def (W : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    IsPlanarSemiAttractingFixedPt W z =
      (Function.IsFixedPt W z ∧ DifferentiableAt ℝ W z ∧
        ∃ z₂ : ℂ, IsQuadraticRootPair (planarCharPolyB W z) (planarCharPolyC W z) 1 z₂ ∧
          ‖z₂‖ < 1) := rfl

/-- Characterization of `PaperLib.Dynamics.IsPlanarSemiAttractingFixedPt`. -/
@[grind =] lemma isPlanarSemiAttractingFixedPt_iff {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} :
    IsPlanarSemiAttractingFixedPt W z ↔
      Function.IsFixedPt W z ∧ DifferentiableAt ℝ W z ∧
        ∃ z₂ : ℂ, IsQuadraticRootPair (planarCharPolyB W z) (planarCharPolyC W z) 1 z₂ ∧
          ‖z₂‖ < 1 := Iff.rfl

/-- Every semi-attracting planar fixed point has unit eigenvalue $1$ and is therefore not
hyperbolic. -/
theorem IsPlanarSemiAttractingFixedPt.not_isPlanarHyperbolicFixedPt
    {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} (h : IsPlanarSemiAttractingFixedPt W z) :
    ¬ IsPlanarHyperbolicFixedPt W z := by
  intro hhyp
  obtain ⟨z₂, hroots, _⟩ := h.2.2
  have heig : IsPlanarJacobianEigenvalue W z 1 :=
    (isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inl rfl)
  exact hhyp.2.2 1 heig norm_one

/-- Jury characterization of attracting planar equilibria: a differentiable fixed point $z$ of $W$
is attracting if and only if $F(1) > 0$, $F(-1) > 0$, and $C < 1$. -/
theorem isPlanarAttractingFixedPt_iff_jury {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z) :
    IsPlanarAttractingFixedPt W z ↔
      0 < monicQuadraticEval (planarCharPolyB W z) (planarCharPolyC W z) 1 ∧
        0 < monicQuadraticEval (planarCharPolyB W z) (planarCharPolyC W z) (-1) ∧
          planarCharPolyC W z < 1 := by
  obtain ⟨z₁, z₂, hroots⟩ := exists_isQuadraticRootPair (planarCharPolyB W z) (planarCharPolyC W z)
  rw [← jury_norm_lt_one_unconditional_iff hroots, isPlanarAttractingFixedPt_iff]
  constructor
  · intro h
    exact ⟨h.2.2 z₁
        ((isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inl rfl)),
      h.2.2 z₂
        ((isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inr rfl))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hfix, hdiff, fun μ hμ ↦ ?_⟩
    rcases (isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mp hμ with rfl | rfl <;>
      assumption

/-- Jury characterization of semi-attracting planar equilibria: a differentiable fixed point $z$ of
$W$ is semi-attracting if and only if $F(1) = 0$ and $|C| < 1$. -/
theorem isPlanarSemiAttractingFixedPt_iff_jury {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z) :
    IsPlanarSemiAttractingFixedPt W z ↔
      monicQuadraticEval (planarCharPolyB W z) (planarCharPolyC W z) 1 = 0 ∧
        |planarCharPolyC W z| < 1 := by
  constructor
  · rintro ⟨_, _, z₂, hroots, hlt⟩
    have hC : z₂ = (planarCharPolyC W z : ℂ) := by simpa using hroots.2
    have hB : 1 + planarCharPolyC W z = -planarCharPolyB W z := by
      have hre := congr_arg Complex.re hroots.1
      rw [hC] at hre
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.neg_re] at hre
      linarith
    exact ⟨by rw [monicQuadraticEval_one]; linarith,
      by simpa [hC, Complex.norm_real, Real.norm_eq_abs] using hlt⟩
  · rintro ⟨hF1, hC⟩
    obtain ⟨z₁, z₂, hroots⟩ :=
      exists_isQuadraticRootPair (planarCharPolyB W z) (planarCharPolyC W z)
    rcases jury_one_root_other_eq hroots hF1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hfix, hdiff, (planarCharPolyC W z : ℂ), hroots,
        by simpa [Complex.norm_real, Real.norm_eq_abs] using hC⟩
    · exact ⟨hfix, hdiff, (planarCharPolyC W z : ℂ), hroots.symm,
        by simpa [Complex.norm_real, Real.norm_eq_abs] using hC⟩

/-- Jury saddle characterization when $F(1) < 0$: a differentiable fixed point $z$ of $W$ satisfying
$F(1) < 0$ is a saddle if and only if $0 < F(-1)$. -/
theorem isPlanarSaddleFixedPt_iff_of_eval_one_neg {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z)
    (hF1 : monicQuadraticEval (planarCharPolyB W z) (planarCharPolyC W z) 1 < 0) :
    IsPlanarSaddleFixedPt W z ↔
      0 < monicQuadraticEval (planarCharPolyB W z) (planarCharPolyC W z) (-1) := by
  obtain ⟨z₁, z₂, hroots⟩ := exists_isQuadraticRootPair (planarCharPolyB W z) (planarCharPolyC W z)
  rw [← jury_saddle_roots_of_neg_iff hroots hF1, isPlanarSaddleFixedPt_iff_exists_eigenvalues]
  constructor
  · rintro ⟨_, _, μ₁, μ₂, hμ₁, hμ₂, hlt, hgt⟩
    rcases (isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mp hμ₁ with rfl | rfl <;>
      rcases (isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mp hμ₂ with rfl | rfl
    · exact absurd (hgt.trans hlt) (lt_irrefl 1)
    · exact Or.inl ⟨hlt, hgt⟩
    · exact Or.inr ⟨hlt, hgt⟩
    · exact absurd (hgt.trans hlt) (lt_irrefl 1)
  · rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
    · exact ⟨hfix, hdiff, z₁, z₂,
        (isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inl rfl),
        (isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inr rfl), h1, h2⟩
    · exact ⟨hfix, hdiff, z₂, z₁,
        (isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inr rfl),
        (isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inl rfl), h2, h1⟩

/-- Jury non-hyperbolicity characterization when $F(1) < 0$: a differentiable fixed point $z$ of $W$
satisfying $F(1) < 0$ is non-hyperbolic if and only if $F(-1) = 0$. -/
theorem not_isPlanarHyperbolicFixedPt_iff_of_eval_one_neg {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z)
    (hF1 : monicQuadraticEval (planarCharPolyB W z) (planarCharPolyC W z) 1 < 0) :
    ¬ IsPlanarHyperbolicFixedPt W z ↔
      monicQuadraticEval (planarCharPolyB W z) (planarCharPolyC W z) (-1) = 0 := by
  obtain ⟨z₁, z₂, hroots⟩ := exists_isQuadraticRootPair (planarCharPolyB W z) (planarCharPolyC W z)
  rw [← jury_norm_eq_one_of_neg_iff hroots hF1, isPlanarHyperbolicFixedPt_iff]
  constructor
  · intro hnot
    by_contra hboth
    push Not at hboth
    apply hnot
    refine ⟨hfix, hdiff, fun μ hμ ↦ ?_⟩
    rcases (isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mp hμ with rfl | rfl
    · exact hboth.1
    · exact hboth.2
  · rintro (h1 | h2) hhyp
    · exact hhyp.2.2 z₁
        ((isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inl rfl)) h1
    · exact hhyp.2.2 z₂
        ((isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inr rfl)) h2

/-- Jury repelling characterization when $F(1) < 0$: a differentiable fixed point $z$ of $W$
satisfying $F(1) < 0$ is repelling if and only if $F(-1) < 0$. -/
theorem isPlanarRepellingFixedPt_iff_of_eval_one_neg {W : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hfix : Function.IsFixedPt W z) (hdiff : DifferentiableAt ℝ W z)
    (hF1 : monicQuadraticEval (planarCharPolyB W z) (planarCharPolyC W z) 1 < 0) :
    IsPlanarRepellingFixedPt W z ↔
      monicQuadraticEval (planarCharPolyB W z) (planarCharPolyC W z) (-1) < 0 := by
  obtain ⟨z₁, z₂, hroots⟩ := exists_isQuadraticRootPair (planarCharPolyB W z) (planarCharPolyC W z)
  rw [← jury_norm_gt_one_of_neg_iff hroots hF1, isPlanarRepellingFixedPt_iff]
  constructor
  · intro hrep
    exact ⟨hrep.2.2 z₁
        ((isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inl rfl)),
      hrep.2.2 z₂
        ((isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inr rfl))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hfix, hdiff, fun μ hμ ↦ ?_⟩
    rcases (isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mp hμ with rfl | rfl <;>
      assumption

private def planarDiagCLM (a d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (d • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma hasFDerivAt_planarDiag (a d : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ ↦ (a * w.1, d * w.2)) (planarDiagCLM a d) z :=
  (planarDiagCLM a d).hasFDerivAt

private lemma planarCharPolyB_of_hasFDerivAt_planarDiag {W : ℝ × ℝ → ℝ × ℝ} {a d : ℝ} {z : ℝ × ℝ}
    (hW : HasFDerivAt W (planarDiagCLM a d) z) :
    planarCharPolyB W z = -(a + d) := by
  rw [planarCharPolyB_of_hasFDerivAt hW]; simp [planarDiagCLM]

private lemma planarCharPolyC_of_hasFDerivAt_planarDiag {W : ℝ × ℝ → ℝ × ℝ} {a d : ℝ} {z : ℝ × ℝ}
    (hW : HasFDerivAt W (planarDiagCLM a d) z) :
    planarCharPolyC W z = a * d := by
  rw [planarCharPolyC_of_hasFDerivAt hW]; simp [planarDiagCLM]

/-- The linear contraction $(x, y) \mapsto (x / 2, y / 3)$ has $(0, 0)$ as an attracting planar
fixed point. -/
theorem isPlanarAttractingFixedPt_linear_half_third :
    IsPlanarAttractingFixedPt (fun z : ℝ × ℝ ↦ (z.1 / 2, z.2 / 3)) (0, 0) := by
  have hderiv : HasFDerivAt (fun z : ℝ × ℝ ↦ (z.1 / 2, z.2 / 3))
      (planarDiagCLM (1 / 2) (1 / 3)) (0, 0) := by
    have heq : (fun z : ℝ × ℝ ↦ (z.1 / 2, z.2 / 3)) =
        fun z : ℝ × ℝ ↦ ((1 / 2 : ℝ) * z.1, (1 / 3 : ℝ) * z.2) := by ext z <;> ring
    exact heq ▸ hasFDerivAt_planarDiag (1 / 2) (1 / 3) (0, 0)
  have hfix : Function.IsFixedPt (fun z : ℝ × ℝ ↦ (z.1 / 2, z.2 / 3)) (0, 0) := by
    simp [Function.IsFixedPt]
  rw [isPlanarAttractingFixedPt_iff_jury hfix hderiv.differentiableAt,
    planarCharPolyB_of_hasFDerivAt_planarDiag hderiv,
    planarCharPolyC_of_hasFDerivAt_planarDiag hderiv,
    monicQuadraticEval_one, monicQuadraticEval_neg_one]
  norm_num

/-- The linear expansion $(x, y) \mapsto (2 x, -3 y)$ has $(0, 0)$ as a repelling planar fixed
point. -/
theorem isPlanarRepellingFixedPt_linear_two_neg_three :
    IsPlanarRepellingFixedPt (fun z : ℝ × ℝ ↦ (2 * z.1, -3 * z.2)) (0, 0) := by
  have hderiv := hasFDerivAt_planarDiag 2 (-3) (0, 0)
  have hfix : Function.IsFixedPt (fun z : ℝ × ℝ ↦ (2 * z.1, -3 * z.2)) (0, 0) := by
    simp [Function.IsFixedPt]
  have hF1 : monicQuadraticEval
      (planarCharPolyB (fun z : ℝ × ℝ ↦ (2 * z.1, -3 * z.2)) (0, 0))
      (planarCharPolyC (fun z : ℝ × ℝ ↦ (2 * z.1, -3 * z.2)) (0, 0)) 1 < 0 := by
    rw [planarCharPolyB_of_hasFDerivAt_planarDiag hderiv,
      planarCharPolyC_of_hasFDerivAt_planarDiag hderiv, monicQuadraticEval_one]
    norm_num
  rw [isPlanarRepellingFixedPt_iff_of_eval_one_neg hfix hderiv.differentiableAt hF1,
    planarCharPolyB_of_hasFDerivAt_planarDiag hderiv,
    planarCharPolyC_of_hasFDerivAt_planarDiag hderiv, monicQuadraticEval_neg_one]
  norm_num

/-- The hyperbolic linear map $(x, y) \mapsto (2 x, y / 2)$ has $(0, 0)$ as a planar saddle fixed
point. -/
theorem isPlanarSaddleFixedPt_linear_two_half :
    IsPlanarSaddleFixedPt (fun z : ℝ × ℝ ↦ (2 * z.1, z.2 / 2)) (0, 0) := by
  have hderiv : HasFDerivAt (fun z : ℝ × ℝ ↦ (2 * z.1, z.2 / 2))
      (planarDiagCLM 2 (1 / 2)) (0, 0) := by
    have heq : (fun z : ℝ × ℝ ↦ (2 * z.1, z.2 / 2)) =
        fun z : ℝ × ℝ ↦ ((2 : ℝ) * z.1, (1 / 2 : ℝ) * z.2) := by ext z <;> ring
    exact heq ▸ hasFDerivAt_planarDiag 2 (1 / 2) (0, 0)
  have hfix : Function.IsFixedPt (fun z : ℝ × ℝ ↦ (2 * z.1, z.2 / 2)) (0, 0) := by
    simp [Function.IsFixedPt]
  have hF1 : monicQuadraticEval
      (planarCharPolyB (fun z : ℝ × ℝ ↦ (2 * z.1, z.2 / 2)) (0, 0))
      (planarCharPolyC (fun z : ℝ × ℝ ↦ (2 * z.1, z.2 / 2)) (0, 0)) 1 < 0 := by
    rw [planarCharPolyB_of_hasFDerivAt_planarDiag hderiv,
      planarCharPolyC_of_hasFDerivAt_planarDiag hderiv, monicQuadraticEval_one]
    norm_num
  rw [isPlanarSaddleFixedPt_iff_of_eval_one_neg hfix hderiv.differentiableAt hF1,
    planarCharPolyB_of_hasFDerivAt_planarDiag hderiv,
    planarCharPolyC_of_hasFDerivAt_planarDiag hderiv, monicQuadraticEval_neg_one]
  norm_num

/-- The non-hyperbolic linear map $(x, y) \mapsto (x, y / 2)$ has $(0, 0)$ as a semi-attracting
planar fixed point. -/
theorem isPlanarSemiAttractingFixedPt_linear_id_half :
    IsPlanarSemiAttractingFixedPt (fun z : ℝ × ℝ ↦ (z.1, z.2 / 2)) (0, 0) := by
  have hderiv : HasFDerivAt (fun z : ℝ × ℝ ↦ (z.1, z.2 / 2))
      (planarDiagCLM 1 (1 / 2)) (0, 0) := by
    have heq : (fun z : ℝ × ℝ ↦ (z.1, z.2 / 2)) =
        fun z : ℝ × ℝ ↦ ((1 : ℝ) * z.1, (1 / 2 : ℝ) * z.2) := by ext z <;> ring
    exact heq ▸ hasFDerivAt_planarDiag 1 (1 / 2) (0, 0)
  have hfix : Function.IsFixedPt (fun z : ℝ × ℝ ↦ (z.1, z.2 / 2)) (0, 0) := by
    simp [Function.IsFixedPt]
  rw [isPlanarSemiAttractingFixedPt_iff_jury hfix hderiv.differentiableAt,
    planarCharPolyB_of_hasFDerivAt_planarDiag hderiv,
    planarCharPolyC_of_hasFDerivAt_planarDiag hderiv, monicQuadraticEval_one]
  norm_num

end PlanarJacobianAndStability

end PaperLib.Dynamics
