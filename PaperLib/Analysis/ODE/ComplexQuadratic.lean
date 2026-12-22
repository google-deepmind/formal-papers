/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Complex-Coefficient Quadratic Hurwitz Criteria

This module establishes the Bilharz–Frank necessary and sufficient Hurwitz stability criterion for
monic quadratic polynomials with complex coefficients,
`p(s) = s ^ 2 + (a + b * I) * s + (c + d * I)` (`a, b, c, d : ℝ`), together with its real-damped
specialization `s ^ 2 + a * s + μ`, the Hopf boundary purely imaginary root formula, and sharp
positive and negative witnesses isolating each inequality:

1. **Complex Hurwitz stability and quadratic family** (`Polynomial.IsComplexHurwitz`,
   `Polynomial.complexQuadratic`): nonzero complex polynomials all of whose roots lie in the open
   left half-plane `{s : ℂ | s.re < 0}`, and the Vieta root-pair algebraic invariant identity
   `ODE.complexQuadratic_invariant_eq` expressing `a * b * d + a ^ 2 * c - d ^ 2` directly in terms
   of the real and imaginary parts of the two roots.
2. **Complex-coefficient quadratic Hurwitz criterion**
   (`ODE.forall_re_neg_of_complex_quadratic_iff`,
   `Polynomial.isComplexHurwitz_complexQuadratic_iff`):
   every root of `s ^ 2 + (a + b * I) * s + (c + d * I)` has strictly negative real part if and
   only if `0 < a ∧ 0 < a * b * d + a ^ 2 * c - d ^ 2`. Includes the real-damped specialization
   `ODE.forall_re_neg_of_real_damped_complex_quadratic_iff`
   (`0 < a ∧ μ.im ^ 2 < a ^ 2 * μ.re`) and the Hopf purely imaginary boundary root
   `ODE.exists_purelyImaginary_root_of_complex_quadratic_hopf`.
3. **Positive and sharpness witnesses** (`ODE.exists_complex_quadratic_witnesses`): an active
   complex Hurwitz witness `(2, 1, 1, 1)` together with boundary and failure witnesses, including
   `(-1, 0, 1, 0)` where `a * b * d + a ^ 2 * c - d ^ 2 = 1 > 0` holds yet `a = -1 < 0` yields the
   unstable root `(1 + √3 * I) / 2`.

## Main declarations

* `Polynomial.IsComplexHurwitz`, `Polynomial.isComplexHurwitz_def`,
  `Polynomial.isComplexHurwitz_iff`, `Polynomial.IsComplexHurwitz.ne_zero`,
  `Polynomial.IsComplexHurwitz.re_neg_of_isRoot`.
* `Polynomial.complexQuadratic`, `Polynomial.complexQuadratic_def`,
  `Polynomial.complexQuadratic_ne_zero`, `Polynomial.complexQuadratic_natDegree`,
  `Polynomial.eval_complexQuadratic`, `Polynomial.isRoot_complexQuadratic_iff`.
* `ODE.complexQuadratic_invariant_eq`, `ODE.forall_re_neg_of_complex_quadratic_iff`,
  `Polynomial.isComplexHurwitz_complexQuadratic_iff`,
  `ODE.forall_re_neg_of_real_damped_complex_quadratic_iff`,
  `ODE.forall_re_neg_of_real_damped_complex_quadratic_div_iff`,
  `ODE.exists_purelyImaginary_root_of_complex_quadratic_hopf`.
* `ODE.exists_complex_quadratic_witnesses`.

## References

* Minh Hoang Trinh, Dung Van Vu, Quoc Van Tran, Hyo-Sung Ahn, *Matrix-Scaled Consensus*,
  arXiv:2204.10723 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial

namespace Polynomial

section ComplexHurwitz

/-- A complex polynomial `p : ℂ[X]` is **complex Hurwitz stable** if it is nonzero and every
complex root of `p` has strictly negative real part. -/
def IsComplexHurwitz (p : ℂ[X]) : Prop :=
  p ≠ 0 ∧ ∀ s : ℂ, p.IsRoot s → s.re < 0

/-- Definitional unfolding of `Polynomial.IsComplexHurwitz`. -/
theorem isComplexHurwitz_def (p : ℂ[X]) :
    p.IsComplexHurwitz = (p ≠ 0 ∧ ∀ s : ℂ, p.IsRoot s → s.re < 0) := by rfl

/-- Equational characterization of `Polynomial.IsComplexHurwitz`. -/
@[simp, grind =]
theorem isComplexHurwitz_iff {p : ℂ[X]} :
    p.IsComplexHurwitz ↔ p ≠ 0 ∧ ∀ s : ℂ, p.IsRoot s → s.re < 0 := by rfl

/-- A complex Hurwitz-stable polynomial is nonzero. -/
theorem IsComplexHurwitz.ne_zero {p : ℂ[X]} (hp : p.IsComplexHurwitz) : p ≠ 0 := hp.1

/-- Every root of a complex Hurwitz-stable polynomial has strictly negative real part. -/
theorem IsComplexHurwitz.re_neg_of_isRoot {p : ℂ[X]} (hp : p.IsComplexHurwitz) {s : ℂ}
    (hs : p.IsRoot s) : s.re < 0 :=
  hp.2 s hs

/-- The monic complex-coefficient quadratic polynomial
`X ^ 2 + C ((a : ℂ) + (b : ℂ) * Complex.I) * X + C ((c : ℂ) + (d : ℂ) * Complex.I)`. -/
noncomputable def complexQuadratic (a b c d : ℝ) : ℂ[X] :=
  X ^ 2 + C ((a : ℂ) + (b : ℂ) * Complex.I) * X + C ((c : ℂ) + (d : ℂ) * Complex.I)

/-- Definitional unfolding of `Polynomial.complexQuadratic`. -/
theorem complexQuadratic_def (a b c d : ℝ) :
    complexQuadratic a b c d =
      X ^ 2 + C ((a : ℂ) + (b : ℂ) * Complex.I) * X + C ((c : ℂ) + (d : ℂ) * Complex.I) := by
  rfl

/-- Evaluation of `Polynomial.complexQuadratic a b c d` at `s : ℂ`. -/
@[simp, grind =]
theorem eval_complexQuadratic (a b c d : ℝ) (s : ℂ) :
    (complexQuadratic a b c d).eval s =
      s ^ 2 + ((a : ℂ) + (b : ℂ) * Complex.I) * s + ((c : ℂ) + (d : ℂ) * Complex.I) := by
  simp only [complexQuadratic_def, eval_add, eval_pow, eval_X, eval_mul, eval_C]

/-- Root characterization of `Polynomial.complexQuadratic a b c d`. -/
theorem isRoot_complexQuadratic_iff (a b c d : ℝ) (s : ℂ) :
    (complexQuadratic a b c d).IsRoot s ↔
      s ^ 2 + ((a : ℂ) + (b : ℂ) * Complex.I) * s + ((c : ℂ) + (d : ℂ) * Complex.I) = 0 := by
  simp only [IsRoot.def, eval_complexQuadratic]

/-- Every member of `Polynomial.complexQuadratic` has degree `2`. -/
theorem complexQuadratic_natDegree (a b c d : ℝ) :
    (complexQuadratic a b c d).natDegree = 2 := by
  have hlow : (C ((a : ℂ) + (b : ℂ) * Complex.I) * X +
      C ((c : ℂ) + (d : ℂ) * Complex.I) : ℂ[X]).natDegree < (X ^ 2 : ℂ[X]).natDegree := by
    rw [natDegree_X_pow]
    compute_degree!
  have hp : complexQuadratic a b c d = X ^ 2 +
      (C ((a : ℂ) + (b : ℂ) * Complex.I) * X + C ((c : ℂ) + (d : ℂ) * Complex.I)) := by
    rw [complexQuadratic_def, add_assoc]
  rw [hp, natDegree_add_eq_left_of_natDegree_lt hlow, natDegree_X_pow]

/-- Every member of `Polynomial.complexQuadratic` is nonzero. -/
theorem complexQuadratic_ne_zero (a b c d : ℝ) :
    complexQuadratic a b c d ≠ 0 := by
  intro h
  have hdeg := complexQuadratic_natDegree a b c d
  rw [h, natDegree_zero] at hdeg
  exact absurd hdeg (by decide)

end ComplexHurwitz

end Polynomial

namespace ODE

section ComplexQuadratic

/-- **Vieta invariant identity** for a complex quadratic `s ^ 2 + (a + b I) s + (c + d I)` with
roots `s₁` and `s₂`: `a = (-s₁.re) + (-s₂.re)` and the Bilharz–Frank determinant
`a * b * d + a ^ 2 * c - d ^ 2` factors exactly as
`(-s₁.re) * (-s₂.re) * ((s₁.re + s₂.re) ^ 2 + (s₁.im - s₂.im) ^ 2)`. -/
theorem complexQuadratic_invariant_eq {a b c d : ℝ} {s₁ s₂ : ℂ}
    (hsum : s₁ + s₂ = -((a : ℂ) + (b : ℂ) * Complex.I))
    (hprod : s₁ * s₂ = (c : ℂ) + (d : ℂ) * Complex.I) :
    a = (-s₁.re) + (-s₂.re) ∧
      a * b * d + a ^ 2 * c - d ^ 2 =
        (-s₁.re) * (-s₂.re) * ((s₁.re + s₂.re) ^ 2 + (s₁.im - s₂.im) ^ 2) := by
  have ha : a = (-s₁.re) + (-s₂.re) := by
    have hre := congrArg Complex.re hsum
    simp at hre
    linarith
  have hb : b = -(s₁.im + s₂.im) := by
    have him := congrArg Complex.im hsum
    simp at him
    linarith
  have hc : c = s₁.re * s₂.re - s₁.im * s₂.im := by
    have hre := congrArg Complex.re hprod
    simp at hre
    linarith
  have hd : d = s₁.re * s₂.im + s₁.im * s₂.re := by
    have him := congrArg Complex.im hprod
    simp at him
    linarith
  refine ⟨ha, ?_⟩
  rw [ha, hb, hc, hd]
  ring

private lemma exists_roots_factor_complexQuadratic (a b c d : ℝ) :
    ∃ s₁ s₂ : ℂ,
      s₁ + s₂ = -((a : ℂ) + (b : ℂ) * Complex.I) ∧
      s₁ * s₂ = (c : ℂ) + (d : ℂ) * Complex.I ∧
      ∀ s : ℂ, s ^ 2 + ((a : ℂ) + (b : ℂ) * Complex.I) * s + ((c : ℂ) + (d : ℂ) * Complex.I) =
        (s - s₁) * (s - s₂) := by
  let p : ℂ[X] := Polynomial.complexQuadratic a b c d
  have hdeg : p.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.complexQuadratic_ne_zero a b c d),
      Polynomial.complexQuadratic_natDegree]
    decide
  obtain ⟨s₁, hs₁⟩ := (IsAlgClosed.splits p).exists_eval_eq_zero hdeg
  rw [Polynomial.eval_complexQuadratic] at hs₁
  let s₂ : ℂ := -((a : ℂ) + (b : ℂ) * Complex.I) - s₁
  refine ⟨s₁, s₂, ?_, ?_, fun s ↦ ?_⟩
  · dsimp [s₂]; ring
  · dsimp [s₂]; linear_combination -hs₁
  · dsimp [s₂]; linear_combination hs₁

/-- **Complex-coefficient quadratic Hurwitz criterion**: every complex root `s` of
`s ^ 2 + (a + b * I) * s + (c + d * I) = 0` (`a, b, c, d : ℝ`) has strictly negative real part if
and only if `0 < a` and `0 < a * b * d + a ^ 2 * c - d ^ 2`. -/
theorem forall_re_neg_of_complex_quadratic_iff (a b c d : ℝ) :
    (∀ s : ℂ, s ^ 2 + ((a : ℂ) + (b : ℂ) * Complex.I) * s +
        ((c : ℂ) + (d : ℂ) * Complex.I) = 0 → s.re < 0) ↔
      0 < a ∧ 0 < a * b * d + a ^ 2 * c - d ^ 2 := by
  obtain ⟨s₁, s₂, hsum, hprod, hfac⟩ := exists_roots_factor_complexQuadratic a b c d
  obtain ⟨ha_eq, hdet_eq⟩ := complexQuadratic_invariant_eq hsum hprod
  constructor
  · intro hall
    have hx₁ : 0 < -s₁.re := neg_pos.mpr (hall s₁ (by rw [hfac s₁, sub_self, zero_mul]))
    have hx₂ : 0 < -s₂.re := neg_pos.mpr (hall s₂ (by rw [hfac s₂, sub_self, mul_zero]))
    refine ⟨by linarith [ha_eq], ?_⟩
    rw [hdet_eq]
    have hsq : 0 < (s₁.re + s₂.re) ^ 2 + (s₁.im - s₂.im) ^ 2 := by
      have ha_pos : 0 < (-s₁.re) + (-s₂.re) := add_pos hx₁ hx₂
      nlinarith [sq_nonneg (s₁.im - s₂.im)]
    exact mul_pos (mul_pos hx₁ hx₂) hsq
  · rintro ⟨ha_pos, hdet_pos⟩ s hs
    have hmul_pos : 0 < (-s₁.re) * (-s₂.re) := by
      rw [hdet_eq] at hdet_pos
      have hnonneg : 0 ≤ (s₁.re + s₂.re) ^ 2 + (s₁.im - s₂.im) ^ 2 := by positivity
      exact pos_of_mul_pos_left hdet_pos hnonneg
    have hsum_pos : 0 < (-s₁.re) + (-s₂.re) := ha_eq ▸ ha_pos
    have hx₁ : 0 < -s₁.re := by nlinarith
    have hx₂ : 0 < -s₂.re := by nlinarith
    rw [hfac s, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hs
    rcases hs with rfl | rfl <;> linarith

/-- **Real-damped complex quadratic Hurwitz criterion**: for `a : ℝ` and `μ : ℂ`, every root of
`s ^ 2 + (a : ℂ) * s + μ = 0` has strictly negative real part if and only if `0 < a` and
`μ.im ^ 2 < a ^ 2 * μ.re`. -/
theorem forall_re_neg_of_real_damped_complex_quadratic_iff (a : ℝ) (μ : ℂ) :
    (∀ s : ℂ, s ^ 2 + (a : ℂ) * s + μ = 0 → s.re < 0) ↔
      0 < a ∧ μ.im ^ 2 < a ^ 2 * μ.re := by
  have hμ : (μ.re : ℂ) + (μ.im : ℂ) * Complex.I = μ := Complex.re_add_im μ
  have heq :
      (∀ s : ℂ, s ^ 2 + (a : ℂ) * s + μ = 0 → s.re < 0) ↔
        (∀ s : ℂ, s ^ 2 + ((a : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) * s +
          ((μ.re : ℂ) + (μ.im : ℂ) * Complex.I) = 0 → s.re < 0) := by
    refine forall_congr' fun s ↦ ?_
    simp [hμ]
  rw [heq, forall_re_neg_of_complex_quadratic_iff]
  constructor <;> rintro ⟨ha, h⟩ <;> exact ⟨ha, by linarith⟩

/-- Division form of `ODE.forall_re_neg_of_real_damped_complex_quadratic_iff` for `0 < a`:
every root of `s ^ 2 + (a : ℂ) * s + μ = 0` has strictly negative real part if and only if
`μ.im ^ 2 / a ^ 2 < μ.re`. -/
theorem forall_re_neg_of_real_damped_complex_quadratic_div_iff {a : ℝ} (ha : 0 < a) (μ : ℂ) :
    (∀ s : ℂ, s ^ 2 + (a : ℂ) * s + μ = 0 → s.re < 0) ↔ μ.im ^ 2 / a ^ 2 < μ.re := by
  rw [forall_re_neg_of_real_damped_complex_quadratic_iff, div_lt_iff₀ (sq_pos_of_pos ha)]
  exact ⟨fun ⟨_, h⟩ ↦ by linarith, fun h ↦ ⟨ha, by linarith⟩⟩

/-- **Hopf boundary purely imaginary root**: when `a ≠ 0` and `a * b * d + a ^ 2 * c - d ^ 2 = 0`,
the complex quadratic `s ^ 2 + (a + b * I) * s + (c + d * I)` admits the purely imaginary root
`s = ⟨0, -d / a⟩` with `s.re = 0`. -/
theorem exists_purelyImaginary_root_of_complex_quadratic_hopf {a b c d : ℝ} (ha : a ≠ 0)
    (hhopf : a * b * d + a ^ 2 * c - d ^ 2 = 0) :
    ∃ s : ℂ, s.re = 0 ∧
      s ^ 2 + ((a : ℂ) + (b : ℂ) * Complex.I) * s + ((c : ℂ) + (d : ℂ) * Complex.I) = 0 := by
  let s : ℂ := ⟨0, -d / a⟩
  refine ⟨s, rfl, ?_⟩
  apply Complex.ext
  · simp [s, sq]
    field_simp [ha]
    linear_combination hhopf
  · simp [s, sq]
    field_simp [ha]
    ring

end ComplexQuadratic

section Witnesses

/-- Positive and sharpness witnesses for `ODE.forall_re_neg_of_complex_quadratic_iff`:
1. `(a, b, c, d) = (2, 1, 1, 1)` satisfies `0 < a` and `0 < a * b * d + a ^ 2 * c - d ^ 2 = 5`,
   so `complexQuadratic 2 1 1 1` is complex Hurwitz stable.
2. `(a, b, c, d) = (-1, 0, 1, 0)` satisfies `0 < a * b * d + a ^ 2 * c - d ^ 2 = 1`, yet
   `a = -1 < 0` and `s = ⟨1 / 2, Real.sqrt 3 / 2⟩` is a root with `s.re = 1 / 2 > 0`, showing
   `0 < a` is indispensable.
3. `(a, b, c, d) = (0, 0, 1, 0)` has zero damping and purely imaginary root `Complex.I`.
4. `(a, b, c, d) = (1, 0, 1, 1)` lies on the Hopf boundary (`a * b * d + a ^ 2 * c - d ^ 2 = 0`)
   with root `-Complex.I`.
5. `(a, b, c, d) = (1, 0, 1, 2)` satisfies `0 < a` yet `a * b * d + a ^ 2 * c - d ^ 2 = -3 < 0`,
   failing Hurwitz stability. -/
theorem exists_complex_quadratic_witnesses :
    (Polynomial.complexQuadratic 2 1 1 1).IsComplexHurwitz ∧
    (0 < (-1 : ℝ) * 0 * 0 + (-1 : ℝ) ^ 2 * 1 - 0 ^ 2 ∧
      ∃ s : ℂ, 0 < s.re ∧
        s ^ 2 + (((-1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) * s +
          (((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = 0 ∧
        ¬ (Polynomial.complexQuadratic (-1) 0 1 0).IsComplexHurwitz) ∧
    (∃ s : ℂ, s.re = 0 ∧ (Polynomial.complexQuadratic 0 0 1 0).IsRoot s) ∧
    (∃ s : ℂ, s.re = 0 ∧ (Polynomial.complexQuadratic 1 0 1 1).IsRoot s ∧
      ¬ (Polynomial.complexQuadratic 1 0 1 1).IsComplexHurwitz) ∧
    ¬ (Polynomial.complexQuadratic 1 0 1 2).IsComplexHurwitz := by
  have h1 : (Polynomial.complexQuadratic 2 1 1 1).IsComplexHurwitz := by
    rw [Polynomial.isComplexHurwitz_iff]
    refine ⟨Polynomial.complexQuadratic_ne_zero 2 1 1 1, fun s hs ↦ ?_⟩
    rw [Polynomial.isRoot_complexQuadratic_iff] at hs
    exact (forall_re_neg_of_complex_quadratic_iff 2 1 1 1).mpr (by norm_num) s hs
  have h2_root : (⟨(1 / 2 : ℝ), Real.sqrt 3 / 2⟩ : ℂ) ^ 2 +
      (((-1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) * ⟨(1 / 2 : ℝ), Real.sqrt 3 / 2⟩ +
      (((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = 0 := by
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    apply Complex.ext <;>
      simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.zero_re,
        Complex.zero_im, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, zero_mul,
        add_zero, neg_mul, one_mul]
    · linarith
    · ring
  have h2_nh : ¬ (Polynomial.complexQuadratic (-1) 0 1 0).IsComplexHurwitz := by
    intro h
    have hre := h.re_neg_of_isRoot
      ((Polynomial.isRoot_complexQuadratic_iff (-1) 0 1 0 _).mpr h2_root)
    norm_num at hre
  have h3_root : (Polynomial.complexQuadratic 0 0 1 0).IsRoot Complex.I := by
    rw [Polynomial.isRoot_complexQuadratic_iff]
    simp [Complex.I_sq]
  obtain ⟨s4, hs4_re, hs4_eq⟩ :=
    exists_purelyImaginary_root_of_complex_quadratic_hopf (a := 1) (b := 0) (c := 1) (d := 1)
      one_ne_zero (by norm_num)
  have h4_root : (Polynomial.complexQuadratic 1 0 1 1).IsRoot s4 :=
    (Polynomial.isRoot_complexQuadratic_iff 1 0 1 1 s4).mpr hs4_eq
  have h4_nh : ¬ (Polynomial.complexQuadratic 1 0 1 1).IsComplexHurwitz := by
    intro h
    have hre := h.re_neg_of_isRoot h4_root
    linarith
  have h5_nh : ¬ (Polynomial.complexQuadratic 1 0 1 2).IsComplexHurwitz := by
    intro h
    have hcond := (forall_re_neg_of_complex_quadratic_iff 1 0 1 2).mp fun s hs ↦
      h.re_neg_of_isRoot ((Polynomial.isRoot_complexQuadratic_iff 1 0 1 2 s).mpr hs)
    norm_num at hcond
  refine ⟨h1, ⟨by norm_num, ⟨⟨1 / 2, Real.sqrt 3 / 2⟩, by norm_num, h2_root, h2_nh⟩⟩,
    ⟨Complex.I, rfl, h3_root⟩, ⟨s4, hs4_re, h4_root, h4_nh⟩, h5_nh⟩

end Witnesses

end ODE

namespace Polynomial

/-- Polynomial Hurwitz form of `ODE.forall_re_neg_of_complex_quadratic_iff`:
`Polynomial.complexQuadratic a b c d` is complex Hurwitz stable if and only if
`0 < a ∧ 0 < a * b * d + a ^ 2 * c - d ^ 2`. -/
theorem isComplexHurwitz_complexQuadratic_iff (a b c d : ℝ) :
    (complexQuadratic a b c d).IsComplexHurwitz ↔
      0 < a ∧ 0 < a * b * d + a ^ 2 * c - d ^ 2 := by
  rw [isComplexHurwitz_iff]
  simp only [complexQuadratic_ne_zero, ne_eq, not_false_eq_true, true_and]
  simpa only [isRoot_complexQuadratic_iff] using
    ODE.forall_re_neg_of_complex_quadratic_iff a b c d

end Polynomial
