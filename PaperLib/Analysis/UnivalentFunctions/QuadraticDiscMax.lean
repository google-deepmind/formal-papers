module

public import Mathlib.Analysis.Complex.Basic

/-!
# Choi–Kim–Sugawa Quadratic Maximum on the Closed Unit Disc

This module establishes the closed-form evaluation due to J. H. Choi, Y. C. Kim, and T. Sugawa
(*A general approach to the Fekete–Szegö problem*, J. Math. Soc. Japan **59** (2007), 707–727) for
the constrained quadratic disc maximum
$$Y(A, B, C) := \max_{|z| \le 1} \bigl(|A + B z + C z^2| + 1 - |z|^2\bigr)$$
over the closed complex unit disc `Metric.closedBall (0 : ℂ) 1` for all real parameters
`A B C : ℝ`. This identity is the foundational extremal engine for sharp Fekete–Szegö, Hankel
determinant, and logarithmic or inverse coefficient inequalities on subclasses of univalent
functions parameterized via Schwarz or Carathéodory functions.

## Main declarations

- `Complex.choiKimSugawaR`: the auxiliary three-branch boundary functional $R(A, B, C)$ governing
  unit-circle attainment in the opposite-sign regime $A C < 0$, with definitional, branch, and sign
  symmetry lemmas.
- `Complex.choiKimSugawaY`: the complete piecewise closed-form maximum functional $Y(A, B, C)$ for
  all `A B C : ℝ`, with definitional, branch, and sign symmetry lemmas.
- `Complex.norm_quad_add_one_sub_norm_sq_le_choiKimSugawaY`: sharp upper bound
  `‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤ choiKimSugawaY A B C` for every
  `z ∈ closedBall (0 : ℂ) 1`.
- `Complex.exists_mem_closedBall_norm_quad_eq_choiKimSugawaY`: attainment of `choiKimSugawaY A B C`
  at some point `z ∈ closedBall (0 : ℂ) 1`.
- `Complex.isGreatest_norm_quad_closedBall`, `Complex.sSup_norm_quad_closedBall`: bundled
  `IsGreatest` and `sSup` formulations of the maximum over `closedBall (0 : ℂ) 1`.
- `Complex.choiKimSugawaY_benchmark_nonneg`, `Complex.choiKimSugawaY_benchmark_neg`: concrete
  evaluations in the same-sign and opposite-sign regimes.

## References

* Vasudevarao Allu, Amal Shaji, *Second Hankel determinant for logarithmic inverse coefficients
  of strongly convex and strongly starlike functions*, arXiv:2309.11760 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Metric Set

namespace Complex

/-! ### 1. The Choi–Kim–Sugawa functionals `R` and `Y` and their branch / symmetry API -/

/-- Auxiliary piecewise functional $R(A, B, C)$ appearing in the opposite-sign regime $A C < 0$
of the Choi–Kim–Sugawa quadratic maximum formula on the closed unit disc. -/
noncomputable def choiKimSugawaR (A B C : ℝ) : ℝ :=
  if |C| * (|B| + 4 * |A|) ≤ |A * B| then |A| + |B| - |C|
  else if |A * B| ≤ |C| * (|B| - 4 * |A|) then -|A| + |B| + |C|
  else (|A| + |C|) * Real.sqrt (1 - B ^ 2 / (4 * A * C))

/-- Definitional unfolding of `Complex.choiKimSugawaR`. -/
theorem choiKimSugawaR_def (A B C : ℝ) :
    choiKimSugawaR A B C =
      if |C| * (|B| + 4 * |A|) ≤ |A * B| then |A| + |B| - |C|
      else if |A * B| ≤ |C| * (|B| - 4 * |A|) then -|A| + |B| + |C|
      else (|A| + |C|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) := by
  rfl

/-- Evaluation of `Complex.choiKimSugawaR` in the upper boundary regime
`|C| * (|B| + 4 * |A|) ≤ |A * B|`. -/
theorem choiKimSugawaR_of_le_first {A B C : ℝ} (h : |C| * (|B| + 4 * |A|) ≤ |A * B|) :
    choiKimSugawaR A B C = |A| + |B| - |C| := by
  simp only [choiKimSugawaR_def, h, ↓reduceIte]

/-- Evaluation of `Complex.choiKimSugawaR` in the lower boundary regime
`|A * B| ≤ |C| * (|B| - 4 * |A|)` when `A * C < 0`. -/
theorem choiKimSugawaR_of_le_second {A B C : ℝ} (hAC : A * C < 0)
    (h : |A * B| ≤ |C| * (|B| - 4 * |A|)) :
    choiKimSugawaR A B C = -|A| + |B| + |C| := by
  have hA0 : A ≠ 0 := fun hA ↦ by subst hA; linarith
  have hC0 : C ≠ 0 := fun hC ↦ by subst hC; linarith
  have hA_pos : 0 < |A| := abs_pos.mpr hA0
  have hC_pos : 0 < |C| := abs_pos.mpr hC0
  have hlt : |C| * (|B| - 4 * |A|) < |C| * (|B| + 4 * |A|) := by nlinarith
  have hnot : ¬ |C| * (|B| + 4 * |A|) ≤ |A * B| := not_le_of_gt (h.trans_lt hlt)
  simp only [choiKimSugawaR_def, hnot, ↓reduceIte, h]

/-- Evaluation of `Complex.choiKimSugawaR` in the interior unit-circle regime
`|C| * (|B| - 4 * |A|) < |A * B|` and `|A * B| < |C| * (|B| + 4 * |A|)`. -/
theorem choiKimSugawaR_of_otherwise {A B C : ℝ}
    (h₁ : |A * B| < |C| * (|B| + 4 * |A|)) (h₂ : |C| * (|B| - 4 * |A|) < |A * B|) :
    choiKimSugawaR A B C = (|A| + |C|) * Real.sqrt (1 - B ^ 2 / (4 * A * C)) := by
  have hn₁ : ¬ |C| * (|B| + 4 * |A|) ≤ |A * B| := not_le_of_gt h₁
  have hn₂ : ¬ |A * B| ≤ |C| * (|B| - 4 * |A|) := not_le_of_gt h₂
  simp only [choiKimSugawaR_def, hn₁, hn₂, ↓reduceIte]

/-- Invariance of `Complex.choiKimSugawaR` under negating the middle coefficient `B`. -/
@[simp, grind =]
theorem choiKimSugawaR_neg_mid (A B C : ℝ) :
    choiKimSugawaR A (-B) C = choiKimSugawaR A B C := by
  simp only [choiKimSugawaR_def, abs_neg, mul_neg, neg_sq]

/-- Invariance of `Complex.choiKimSugawaR` under simultaneous negation of `(A, B, C)`. -/
@[grind =]
theorem choiKimSugawaR_neg (A B C : ℝ) :
    choiKimSugawaR (-A) (-B) (-C) = choiKimSugawaR A B C := by
  have hmul : 4 * -A * -C = 4 * A * C := by ring
  simp only [choiKimSugawaR_def, abs_neg, neg_mul_neg, neg_sq, hmul]

/-- Closed-form maximum functional $Y(A, B, C)$ of
`‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2` over `z ∈ closedBall (0 : ℂ) 1`
for real parameters `A`, `B`, `C`. -/
noncomputable def choiKimSugawaY (A B C : ℝ) : ℝ :=
  if 0 ≤ A * C then
    if 2 * (1 - |C|) ≤ |B| then |A| + |B| + |C|
    else 1 + |A| + B ^ 2 / (4 * (1 - |C|))
  else
    if -4 * A * C * (C ^ (-2 : ℤ) - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|) then
      1 - |A| + B ^ 2 / (4 * (1 - |C|))
    else if B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ (-2 : ℤ) - 1)) then
      1 + |A| + B ^ 2 / (4 * (1 + |C|))
    else choiKimSugawaR A B C

/-- Definitional unfolding of `Complex.choiKimSugawaY`. -/
theorem choiKimSugawaY_def (A B C : ℝ) :
    choiKimSugawaY A B C =
      if 0 ≤ A * C then
        if 2 * (1 - |C|) ≤ |B| then |A| + |B| + |C|
        else 1 + |A| + B ^ 2 / (4 * (1 - |C|))
      else
        if -4 * A * C * (C ^ (-2 : ℤ) - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|) then
          1 - |A| + B ^ 2 / (4 * (1 - |C|))
        else if B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ (-2 : ℤ) - 1)) then
          1 + |A| + B ^ 2 / (4 * (1 + |C|))
        else choiKimSugawaR A B C := by
  rfl

/-- Evaluation of `Complex.choiKimSugawaY` when `0 ≤ A * C` and `2 * (1 - |C|) ≤ |B|`. -/
theorem choiKimSugawaY_of_mul_nonneg_of_ge {A B C : ℝ} (hAC : 0 ≤ A * C)
    (hB : 2 * (1 - |C|) ≤ |B|) :
    choiKimSugawaY A B C = |A| + |B| + |C| := by
  simp only [choiKimSugawaY_def, hAC, hB, ↓reduceIte]

/-- Evaluation of `Complex.choiKimSugawaY` when `0 ≤ A * C` and `|B| < 2 * (1 - |C|)`. -/
theorem choiKimSugawaY_of_mul_nonneg_of_lt {A B C : ℝ} (hAC : 0 ≤ A * C)
    (hB : |B| < 2 * (1 - |C|)) :
    choiKimSugawaY A B C = 1 + |A| + B ^ 2 / (4 * (1 - |C|)) := by
  have hnB : ¬ 2 * (1 - |C|) ≤ |B| := not_le_of_gt hB
  simp only [choiKimSugawaY_def, hAC, hnB, ↓reduceIte]

/-- Evaluation of `Complex.choiKimSugawaY` in the first interior regime when `A * C < 0`. -/
theorem choiKimSugawaY_of_mul_neg_of_first {A B C : ℝ} (hAC : A * C < 0)
    (h₁ : -4 * A * C * (C ^ (-2 : ℤ) - 1) ≤ B ^ 2) (h₂ : |B| < 2 * (1 - |C|)) :
    choiKimSugawaY A B C = 1 - |A| + B ^ 2 / (4 * (1 - |C|)) := by
  have hnAC : ¬ 0 ≤ A * C := not_le_of_gt hAC
  simp only [choiKimSugawaY_def, hnAC, h₁, h₂, and_self, ↓reduceIte]

/-- Evaluation of `Complex.choiKimSugawaY` in the second interior regime when `A * C < 0`. -/
theorem choiKimSugawaY_of_mul_neg_of_second {A B C : ℝ} (hAC : A * C < 0)
    (h : B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ (-2 : ℤ) - 1))) :
    choiKimSugawaY A B C = 1 + |A| + B ^ 2 / (4 * (1 + |C|)) := by
  have hnAC : ¬ 0 ≤ A * C := not_le_of_gt hAC
  have hnot : ¬ (-4 * A * C * (C ^ (-2 : ℤ) - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)) := fun h' ↦
    (lt_min_iff.mp h).2.not_ge h'.1
  simp only [choiKimSugawaY_def, hnAC, hnot, h, ↓reduceIte]

/-- Evaluation of `Complex.choiKimSugawaY` in the unit-circle boundary regime when `A * C < 0`. -/
theorem choiKimSugawaY_of_mul_neg_of_otherwise {A B C : ℝ} (hAC : A * C < 0)
    (h₁ : ¬ (-4 * A * C * (C ^ (-2 : ℤ) - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)))
    (h₂ : min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ (-2 : ℤ) - 1)) ≤ B ^ 2) :
    choiKimSugawaY A B C = choiKimSugawaR A B C := by
  have hnAC : ¬ 0 ≤ A * C := not_le_of_gt hAC
  have hn₂ : ¬ B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C ^ (-2 : ℤ) - 1)) :=
    not_lt_of_ge h₂
  simp only [choiKimSugawaY_def, hnAC, h₁, hn₂, ↓reduceIte]

/-- Invariance of `Complex.choiKimSugawaY` under negating the middle coefficient `B`. -/
@[simp, grind =]
theorem choiKimSugawaY_neg_mid (A B C : ℝ) :
    choiKimSugawaY A (-B) C = choiKimSugawaY A B C := by
  simp only [choiKimSugawaY_def, abs_neg, neg_sq, choiKimSugawaR_neg_mid]

/-- Invariance of `Complex.choiKimSugawaY` under simultaneous negation of `(A, B, C)`. -/
@[grind =]
theorem choiKimSugawaY_neg (A B C : ℝ) :
    choiKimSugawaY (-A) (-B) (-C) = choiKimSugawaY A B C := by
  have hAC : -A * -C = A * C := by ring
  have h4AC : -4 * -A * -C = -4 * A * C := by ring
  have hzpow : (-C) ^ (-2 : ℤ) = C ^ (-2 : ℤ) := by
    change ((-C) ^ (2 : ℕ))⁻¹ = (C ^ (2 : ℕ))⁻¹
    rw [neg_sq]
  simp only [choiKimSugawaY_def, hAC, h4AC, hzpow, abs_neg, neg_sq, choiKimSugawaR_neg]

/-! ### 2. Cartesian quadratic reduction and disc witness construction -/

private noncomputable def quadObj (A B C : ℝ) (z : ℂ) : ℝ :=
  ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2

private lemma quadObj_neg_mid (A B C : ℝ) (z : ℂ) :
    quadObj A (-B) C (-z) = quadObj A B C z := by
  have hq : (A : ℂ) + ((-B : ℝ) : ℂ) * (-z) + (C : ℂ) * (-z) ^ 2 =
      (A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2 := by push_cast; ring
  simp only [quadObj, hq, norm_neg]

private lemma quadObj_neg (A B C : ℝ) (z : ℂ) :
    quadObj (-A) (-B) (-C) z = quadObj A B C z := by
  have hq : ((-A : ℝ) : ℂ) + ((-B : ℝ) : ℂ) * z + ((-C : ℝ) : ℂ) * z ^ 2 =
      -((A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2) := by push_cast; ring
  simp only [quadObj, hq, norm_neg]

private lemma norm_sq_quad_eq (A B C : ℝ) (z : ℂ) :
    ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ ^ 2 =
      4 * A * C * z.re ^ 2 + 2 * B * (A + C * ‖z‖ ^ 2) * z.re +
        B ^ 2 * ‖z‖ ^ 2 + (A - C * ‖z‖ ^ 2) ^ 2 := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  simp only [normSq_apply, sq, add_re, mul_re, ofReal_re, ofReal_im, add_im, mul_im,
    zero_mul, sub_zero, zero_add]
  ring

private lemma re_bounds_of_norm (z : ℂ) : -‖z‖ ≤ z.re ∧ z.re ≤ ‖z‖ :=
  abs_le.mp (abs_re_le_norm z)

private lemma exists_mem_closedBall_re_eq_norm_eq {r u : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hu1 : -r ≤ u) (hu2 : u ≤ r) :
    ∃ z ∈ closedBall (0 : ℂ) 1, z.re = u ∧ ‖z‖ = r := by
  have hsub : 0 ≤ r ^ 2 - u ^ 2 := by nlinarith
  have hnsq : ‖(⟨u, Real.sqrt (r ^ 2 - u ^ 2)⟩ : ℂ)‖ ^ 2 = r ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_mk, ← sq, ← sq, Real.sq_sqrt hsub]
    ring
  have hnorm : ‖(⟨u, Real.sqrt (r ^ 2 - u ^ 2)⟩ : ℂ)‖ = r := by
    nlinarith [norm_nonneg (⟨u, Real.sqrt (r ^ 2 - u ^ 2)⟩ : ℂ)]
  exact ⟨⟨u, Real.sqrt (r ^ 2 - u ^ 2)⟩, mem_closedBall_zero_iff.mpr (hnorm.trans_le hr1),
    rfl, hnorm⟩

private lemma exists_quadObj_eq_of_re_norm (A B C : ℝ) {r u t : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hu1 : -r ≤ u) (hu2 : u ≤ r) (ht0 : 0 ≤ t)
    (ht : 4 * A * C * u ^ 2 + 2 * B * (A + C * r ^ 2) * u + B ^ 2 * r ^ 2 +
      (A - C * r ^ 2) ^ 2 = t ^ 2) :
    ∃ z ∈ closedBall (0 : ℂ) 1, quadObj A B C z = t + 1 - r ^ 2 := by
  obtain ⟨z, hz, hre, hnorm⟩ := exists_mem_closedBall_re_eq_norm_eq hr0 hr1 hu1 hu2
  refine ⟨z, hz, ?_⟩
  have hsq : ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ ^ 2 = t ^ 2 := by
    rw [norm_sq_quad_eq, hre, hnorm, ht]
  have hval : ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ = t := by
    nlinarith [norm_nonneg ((A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2)]
  simp only [quadObj, hval, hnorm]

private lemma quadObj_le_of_norm_sq_le {A B C : ℝ} {z : ℂ} {t : ℝ} (ht0 : 0 ≤ t)
    (hsq : 4 * A * C * z.re ^ 2 + 2 * B * (A + C * ‖z‖ ^ 2) * z.re + B ^ 2 * ‖z‖ ^ 2 +
      (A - C * ‖z‖ ^ 2) ^ 2 ≤ t ^ 2) :
    quadObj A B C z ≤ t + 1 - ‖z‖ ^ 2 := by
  have hnsq : ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ ^ 2 ≤ t ^ 2 := by
    rwa [norm_sq_quad_eq]
  have hn : ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ ≤ t := by
    nlinarith [norm_nonneg ((A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2)]
  simp only [quadObj]
  linarith

private lemma quad_le_at_one {B d r : ℝ} (hB : 0 ≤ B) (hd : 2 * d ≤ B)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    B * r - d * r ^ 2 ≤ B - d := by
  have hfac : 0 ≤ B - d * (1 + r) := by
    rcases le_or_gt 0 d with hd0 | hd0
    · have hm : d * (1 + r) ≤ d * 2 := mul_le_mul_of_nonneg_left (by linarith) hd0
      linarith
    · have hm : d * (1 + r) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd0.le (by linarith)
      linarith
  have hprod : 0 ≤ (1 - r) * (B - d * (1 + r)) := mul_nonneg (by linarith) hfac
  linarith [show (B - d) - (B * r - d * r ^ 2) = (1 - r) * (B - d * (1 + r)) by ring]

/-! ### 3. Same-sign regime (`0 ≤ A, 0 ≤ B, 0 ≤ C`) -/

private lemma case_nonneg_upper {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    quadObj A B C z ≤ choiKimSugawaY A B C := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hAC : 0 ≤ A * C := mul_nonneg hA hC
  have htri : ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ ≤ A + B * ‖z‖ + C * ‖z‖ ^ 2 := by
    calc
      ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖
          ≤ ‖(A : ℂ) + (B : ℂ) * z‖ + ‖(C : ℂ) * z ^ 2‖ := norm_add_le _ _
      _ ≤ ‖(A : ℂ)‖ + ‖(B : ℂ) * z‖ + ‖(C : ℂ) * z ^ 2‖ := by
          linarith [norm_add_le (A : ℂ) ((B : ℂ) * z)]
      _ = |A| + |B| * ‖z‖ + |C| * ‖z‖ ^ 2 := by
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = A + B * ‖z‖ + C * ‖z‖ ^ 2 := by
          rw [abs_of_nonneg hA, abs_of_nonneg hB, abs_of_nonneg hC]
  have hq : quadObj A B C z ≤ 1 + A + B * ‖z‖ - (1 - C) * ‖z‖ ^ 2 := by
    simp only [quadObj]
    linarith
  simp only [choiKimSugawaY_def, hAC, ↓reduceIte,
    abs_of_nonneg hA, abs_of_nonneg hB, abs_of_nonneg hC]
  split_ifs with hge
  · linarith [quad_le_at_one hB hge hr0 hr1]
  · push Not at hge
    have h1C : 0 < 1 - C := by linarith
    have hdiff : 0 ≤ (1 - C) * (‖z‖ - B / (2 * (1 - C))) ^ 2 := by positivity
    have hid : 1 + A + B ^ 2 / (4 * (1 - C)) - (1 + A + B * ‖z‖ - (1 - C) * ‖z‖ ^ 2) =
        (1 - C) * (‖z‖ - B / (2 * (1 - C))) ^ 2 := by
      field_simp
      ring
    linarith

private lemma case_nonneg_exists {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ z ∈ closedBall (0 : ℂ) 1, quadObj A B C z = choiKimSugawaY A B C := by
  have hAC : 0 ≤ A * C := mul_nonneg hA hC
  simp only [choiKimSugawaY_def, hAC, ↓reduceIte,
    abs_of_nonneg hA, abs_of_nonneg hB, abs_of_nonneg hC]
  split_ifs with hge
  · obtain ⟨z, hz, hval⟩ := exists_quadObj_eq_of_re_norm A B C
      (r := 1) (u := 1) (t := A + B + C) zero_le_one le_rfl (by norm_num) le_rfl
      (by positivity) (by ring)
    exact ⟨z, hz, by linarith⟩
  · push Not at hge
    have h1C : 0 < 1 - C := by linarith
    let r : ℝ := B / (2 * (1 - C))
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    obtain ⟨z, hz, hval⟩ := exists_quadObj_eq_of_re_norm A B C
      (r := r) (u := r) (t := A + B * r + C * r ^ 2) hr0 hr1 (by linarith) le_rfl
      (by positivity) (by ring)
    refine ⟨z, hz, ?_⟩
    rw [hval]
    dsimp [r]
    field_simp
    ring

/-! ### 4. Opposite-sign regime (`0 < A, 0 ≤ B, C = -c < 0`) -/

private lemma neg_four_mul_zpow_eq (A : ℝ) {c : ℝ} (hc : c ≠ 0) :
    -4 * A * (-c) * ((-c) ^ (-2 : ℤ) - 1) = 4 * A * (1 - c ^ 2) / c := by
  have hz : (-c) ^ (-2 : ℤ) = (c ^ 2)⁻¹ := by
    change ((-c) ^ (2 : ℕ))⁻¹ = (c ^ 2)⁻¹
    rw [neg_sq]
  rw [hz]
  field_simp

private lemma one_le_sqrt_one_add_div {A c : ℝ} (B : ℝ) (hA : 0 < A) (hc : 0 < c) :
    1 ≤ Real.sqrt (1 + B ^ 2 / (4 * A * c)) :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))

private lemma quad_u_complete_sq {A c : ℝ} (B : ℝ) (hA : 0 < A) (hc : 0 < c) (r u : ℝ) :
    4 * A * (-c) * u ^ 2 + 2 * B * (A + (-c) * r ^ 2) * u + B ^ 2 * r ^ 2 +
        (A - (-c) * r ^ 2) ^ 2 =
      ((A + c * r ^ 2) * Real.sqrt (1 + B ^ 2 / (4 * A * c))) ^ 2 -
        4 * A * c * (u - B * (A - c * r ^ 2) / (4 * A * c)) ^ 2 := by
  have hrad : 0 ≤ 1 + B ^ 2 / (4 * A * c) := by positivity
  rw [mul_pow, Real.sq_sqrt hrad]
  field_simp
  ring

private lemma quadObj_le_vertex {A c : ℝ} (B : ℝ) (hA : 0 < A) (hc : 0 < c) (z : ℂ) :
    quadObj A B (-c) z ≤
      1 + Real.sqrt (1 + B ^ 2 / (4 * A * c)) * A +
        (Real.sqrt (1 + B ^ 2 / (4 * A * c)) * c - 1) * ‖z‖ ^ 2 := by
  let K := Real.sqrt (1 + B ^ 2 / (4 * A * c))
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hr2 : 0 ≤ A + c * ‖z‖ ^ 2 := by positivity
  have hsq : 4 * A * (-c) * z.re ^ 2 + 2 * B * (A + (-c) * ‖z‖ ^ 2) * z.re +
      B ^ 2 * ‖z‖ ^ 2 + (A - (-c) * ‖z‖ ^ 2) ^ 2 ≤ ((A + c * ‖z‖ ^ 2) * K) ^ 2 := by
    rw [quad_u_complete_sq B hA hc ‖z‖ z.re]
    have hnonneg : 0 ≤ 4 * A * c * (z.re - B * (A - c * ‖z‖ ^ 2) / (4 * A * c)) ^ 2 := by
      positivity
    linarith
  have hle := quadObj_le_of_norm_sq_le (mul_nonneg hr2 hK) hsq
  linarith [show (A + c * ‖z‖ ^ 2) * K + 1 - ‖z‖ ^ 2 =
    1 + K * A + (K * c - 1) * ‖z‖ ^ 2 by ring]

private lemma quadObj_le_right_of_le_u0 {A B c : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hc : 0 < c)
    (z : ℂ) (hu0 : ‖z‖ ≤ B * (A - c * ‖z‖ ^ 2) / (4 * A * c)) :
    quadObj A B (-c) z ≤ 1 + A + B * ‖z‖ - (1 + c) * ‖z‖ ^ 2 := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hre : z.re ≤ ‖z‖ := (re_bounds_of_norm z).2
  have h4Ac : 0 < 4 * A * c := by positivity
  have hBAc : 0 ≤ B * (A - c * ‖z‖ ^ 2) := by
    have hmul : ‖z‖ * (4 * A * c) ≤ B * (A - c * ‖z‖ ^ 2) := (le_div_iff₀ h4Ac).mp hu0
    nlinarith
  have ht0 : 0 ≤ A + B * ‖z‖ - c * ‖z‖ ^ 2 := by
    rcases eq_or_lt_of_le hB with rfl | hBpos
    · simp only [zero_mul, zero_div] at hu0
      have hz0 : ‖z‖ = 0 := le_antisymm hu0 hr0
      rw [hz0]
      linarith
    · have hAc : 0 ≤ A - c * ‖z‖ ^ 2 := nonneg_of_mul_nonneg_right hBAc hBpos
      nlinarith
  have hsq : 4 * A * (-c) * z.re ^ 2 + 2 * B * (A + (-c) * ‖z‖ ^ 2) * z.re +
      B ^ 2 * ‖z‖ ^ 2 + (A - (-c) * ‖z‖ ^ 2) ^ 2 ≤ (A + B * ‖z‖ - c * ‖z‖ ^ 2) ^ 2 := by
    have hid1 := quad_u_complete_sq B hA hc ‖z‖ z.re
    have hid2 := quad_u_complete_sq B hA hc ‖z‖ ‖z‖
    have hrhs : 4 * A * (-c) * ‖z‖ ^ 2 + 2 * B * (A + (-c) * ‖z‖ ^ 2) * ‖z‖ +
        B ^ 2 * ‖z‖ ^ 2 + (A - (-c) * ‖z‖ ^ 2) ^ 2 = (A + B * ‖z‖ - c * ‖z‖ ^ 2) ^ 2 := by
      ring
    have hdist : (‖z‖ - B * (A - c * ‖z‖ ^ 2) / (4 * A * c)) ^ 2 ≤
        (z.re - B * (A - c * ‖z‖ ^ 2) / (4 * A * c)) ^ 2 := by nlinarith
    nlinarith
  have hle := quadObj_le_of_norm_sq_le ht0 hsq
  linarith

private lemma quadObj_le_left_of_u0_le {A B c : ℝ} (hA : 0 < A) (hB : 0 < B) (hc : 0 < c)
    (z : ℂ) (hr_pos : 0 < ‖z‖) (hu0 : B * (A - c * ‖z‖ ^ 2) / (4 * A * c) ≤ -‖z‖) :
    quadObj A B (-c) z ≤ 1 - A + B * ‖z‖ - (1 - c) * ‖z‖ ^ 2 := by
  have hre : -‖z‖ ≤ z.re := (re_bounds_of_norm z).1
  have h4Ac : 0 < 4 * A * c := by positivity
  have hBAc : B * (A - c * ‖z‖ ^ 2) < 0 := by
    have h1 := (div_le_iff₀ h4Ac).mp hu0
    nlinarith
  have hcA : A - c * ‖z‖ ^ 2 < 0 := by nlinarith
  have ht0 : 0 ≤ c * ‖z‖ ^ 2 + B * ‖z‖ - A := by nlinarith
  have hsq : 4 * A * (-c) * z.re ^ 2 + 2 * B * (A + (-c) * ‖z‖ ^ 2) * z.re +
      B ^ 2 * ‖z‖ ^ 2 + (A - (-c) * ‖z‖ ^ 2) ^ 2 ≤ (c * ‖z‖ ^ 2 + B * ‖z‖ - A) ^ 2 := by
    have hid1 := quad_u_complete_sq B hA hc ‖z‖ z.re
    have hid2 := quad_u_complete_sq B hA hc ‖z‖ (-‖z‖)
    have hrhs : 4 * A * (-c) * (-‖z‖) ^ 2 + 2 * B * (A + (-c) * ‖z‖ ^ 2) * (-‖z‖) +
        B ^ 2 * ‖z‖ ^ 2 + (A - (-c) * ‖z‖ ^ 2) ^ 2 = (c * ‖z‖ ^ 2 + B * ‖z‖ - A) ^ 2 := by
      ring
    have hdist : (-‖z‖ - B * (A - c * ‖z‖ ^ 2) / (4 * A * c)) ^ 2 ≤
        (z.re - B * (A - c * ‖z‖ ^ 2) / (4 * A * c)) ^ 2 := by nlinarith
    nlinarith
  have hle := quadObj_le_of_norm_sq_le ht0 hsq
  linarith

private lemma threshold_iff_sqrt_mul_lt_one {A c : ℝ} (B : ℝ) (hA : 0 < A) (hc : 0 < c) :
    B ^ 2 < 4 * A * (1 - c ^ 2) / c ↔
      Real.sqrt (1 + B ^ 2 / (4 * A * c)) * c < 1 := by
  let K := Real.sqrt (1 + B ^ 2 / (4 * A * c))
  have hK0 : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hKc0 : 0 < K * c := mul_pos hK0 hc
  have hKsq : K ^ 2 = 1 + B ^ 2 / (4 * A * c) := Real.sq_sqrt (by positivity)
  have hid : 4 * A * (K * c) ^ 2 = 4 * A * c ^ 2 + B ^ 2 * c := by
    rw [mul_pow, hKsq]
    field_simp
  constructor
  · intro hlt
    have hmul : B ^ 2 * c < 4 * A * (1 - c ^ 2) := (lt_div_iff₀ hc).mp hlt
    have hsq_lt : (K * c) ^ 2 < 1 := by nlinarith
    nlinarith
  · intro hlt
    have hsq_lt : (K * c) ^ 2 < 1 := by nlinarith
    rw [lt_div_iff₀ hc]
    nlinarith

private lemma one_le_sqrt_mul_of_threshold {A B c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hM : 4 * A * (1 - c ^ 2) / c ≤ B ^ 2) :
    1 ≤ Real.sqrt (1 + B ^ 2 / (4 * A * c)) * c :=
  not_lt.mp (mt (threshold_iff_sqrt_mul_lt_one B hA hc).mpr (not_lt.mpr hM))

private lemma r1_quad_eq {A c : ℝ} (B : ℝ) (hA : 0 < A) (hc : 0 < c) :
    let K := Real.sqrt (1 + B ^ 2 / (4 * A * c))
    let r1 := B / (2 * c * (K + 1))
    B * c * r1 ^ 2 + 4 * A * c * r1 = A * B := by
  intro K r1
  have hK0 : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hK1 : 0 < K + 1 := by linarith
  have hKsq : B ^ 2 = 4 * A * c * (K ^ 2 - 1) := by
    have hs : K ^ 2 = 1 + B ^ 2 / (4 * A * c) := Real.sq_sqrt (by positivity)
    field_simp at hs
    linarith
  have hcalc : B * c * r1 ^ 2 + 4 * A * c * r1 - A * B =
      B * (B ^ 2 - 4 * A * c * (K ^ 2 - 1)) / (4 * c * (K + 1) ^ 2) := by
    dsimp [r1]
    field_simp
    ring
  linarith [show B * (B ^ 2 - 4 * A * c * (K ^ 2 - 1)) / (4 * c * (K + 1) ^ 2) = 0 by
    rw [hKsq, sub_self, mul_zero, zero_div]]

private lemma r2_quad_eq {A B c : ℝ} (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) :
    let K := Real.sqrt (1 + B ^ 2 / (4 * A * c))
    let r2 := 2 * A * (K + 1) / B
    B * c * r2 ^ 2 - 4 * A * c * r2 = A * B := by
  intro K r2
  have hKsq : B ^ 2 = 4 * A * c * (K ^ 2 - 1) := by
    have hs : K ^ 2 = 1 + B ^ 2 / (4 * A * c) := Real.sq_sqrt (by positivity)
    field_simp at hs
    linarith
  have hcalc : B * c * r2 ^ 2 - 4 * A * c * r2 - A * B =
      A * (4 * A * c * (K ^ 2 - 1) - B ^ 2) / B := by
    dsimp [r2]
    field_simp
    ring
  linarith [show A * (4 * A * c * (K ^ 2 - 1) - B ^ 2) / B = 0 by
    rw [hKsq, sub_self, mul_zero, zero_div]]

private lemma quadObj_le_of_left_bound {A B c U : ℝ} (hA : 0 < A) (hB : 0 < B) (hc : 0 < c)
    (hM : 4 * A * (1 - c ^ 2) / c ≤ B ^ 2)
    (z : ℂ)
    (hr2_bound : let K := Real.sqrt (1 + B ^ 2 / (4 * A * c));
      let r2 := 2 * A * (K + 1) / B;
      1 - A + B * r2 - (1 - c) * r2 ^ 2 ≤ U)
    (hz_bound : 1 - A + B * ‖z‖ - (1 - c) * ‖z‖ ^ 2 ≤ U) :
    quadObj A B (-c) z ≤ U := by
  let K := Real.sqrt (1 + B ^ 2 / (4 * A * c))
  have hK1 : 1 ≤ K := one_le_sqrt_one_add_div B hA hc
  have hKc : 1 ≤ K * c := one_le_sqrt_mul_of_threshold hA hc hM
  let r2 := 2 * A * (K + 1) / B
  have hr2_pos : 0 < r2 := by positivity
  have hr2_eq : B * c * r2 ^ 2 - 4 * A * c * r2 = A * B := r2_quad_eq hA hB hc
  by_cases hle : ‖z‖ ≤ r2
  · have hv := quadObj_le_vertex B hA hc z
    have hmono : (K * c - 1) * ‖z‖ ^ 2 ≤ (K * c - 1) * r2 ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg z]) hle) (by linarith)
    have hu0_r2 : B * (A - c * r2 ^ 2) / (4 * A * c) = -r2 := by
      rw [div_eq_iff (by positivity)]
      linarith
    have hid_r2 := quad_u_complete_sq B hA hc r2 (-r2)
    rw [hu0_r2, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero] at hid_r2
    have h_lhs_r2 : 4 * A * (-c) * (-r2) ^ 2 + 2 * B * (A + (-c) * r2 ^ 2) * (-r2) +
        B ^ 2 * r2 ^ 2 + (A - (-c) * r2 ^ 2) ^ 2 = (c * r2 ^ 2 + B * r2 - A) ^ 2 := by ring
    rw [h_lhs_r2] at hid_r2
    have ht_r2 : 0 ≤ c * r2 ^ 2 + B * r2 - A := by
      have hAc_neg : B * (A - c * r2 ^ 2) < 0 := by
        nlinarith [show 0 < 4 * A * c * r2 by positivity]
      have hAc : A - c * r2 ^ 2 < 0 := by nlinarith
      nlinarith
    have hK_r2 : 0 ≤ (A + c * r2 ^ 2) * K := by positivity
    have heq_r2 : c * r2 ^ 2 + B * r2 - A = (A + c * r2 ^ 2) * K := by nlinarith
    have hphi_eq : 1 + K * A + (K * c - 1) * r2 ^ 2 = 1 - A + B * r2 - (1 - c) * r2 ^ 2 := by
      linarith
    have hr2_U : 1 - A + B * r2 - (1 - c) * r2 ^ 2 ≤ U := hr2_bound
    linarith
  · push Not at hle
    have hslope : 0 ≤ B * c * ‖z‖ + B * c * r2 - 4 * A * c := by
      have hBc : B * c * r2 = 2 * A * c * (K + 1) := by
        dsimp [r2]
        field_simp
      have h1 : 0 ≤ B * c * ‖z‖ := by positivity
      nlinarith
    have hquad_ge : A * B ≤ B * c * ‖z‖ ^ 2 - 4 * A * c * ‖z‖ := by
      have hdiff : (B * c * ‖z‖ ^ 2 - 4 * A * c * ‖z‖) - (B * c * r2 ^ 2 - 4 * A * c * r2) =
          (‖z‖ - r2) * (B * c * ‖z‖ + B * c * r2 - 4 * A * c) := by ring
      nlinarith
    have hu0 : B * (A - c * ‖z‖ ^ 2) / (4 * A * c) ≤ -‖z‖ := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact (quadObj_le_left_of_u0_le hA hB hc z (hr2_pos.trans hle) hu0).trans hz_bound

private lemma case_neg_branch_first_upper {A B c : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hc : 0 < c)
    (hM : 4 * A * (1 - c ^ 2) / c ≤ B ^ 2) (hBlt : B < 2 * (1 - c))
    (z : ℂ) :
    quadObj A B (-c) z ≤ 1 - A + B ^ 2 / (4 * (1 - c)) := by
  have h1c : 0 < 1 - c := by linarith
  have hMpos : 0 < 4 * A * (1 - c ^ 2) / c := by
    have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
    positivity
  have hBpos : 0 < B := by nlinarith
  have hpeak : ∀ r : ℝ, 1 - A + B * r - (1 - c) * r ^ 2 ≤ 1 - A + B ^ 2 / (4 * (1 - c)) := by
    intro r
    have hsq : 0 ≤ (1 - c) * (r - B / (2 * (1 - c))) ^ 2 := by positivity
    have hid : 1 - A + B ^ 2 / (4 * (1 - c)) - (1 - A + B * r - (1 - c) * r ^ 2) =
        (1 - c) * (r - B / (2 * (1 - c))) ^ 2 := by
      field_simp
      ring
    linarith
  exact quadObj_le_of_left_bound hA hBpos hc hM z (hpeak _) (hpeak ‖z‖)

private lemma case_neg_branch_second_upper {A B c : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hc : 0 < c)
    (hM : B ^ 2 < 4 * A * (1 - c ^ 2) / c)
    (z : ℂ) :
    quadObj A B (-c) z ≤ 1 + A + B ^ 2 / (4 * (1 + c)) := by
  let K := Real.sqrt (1 + B ^ 2 / (4 * A * c))
  have hK0 : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hKc : K * c < 1 := (threshold_iff_sqrt_mul_lt_one B hA hc).mp hM
  let r1 := B / (2 * c * (K + 1))
  have hr1_0 : 0 ≤ r1 := by positivity
  have hr1_eq : B * c * r1 ^ 2 + 4 * A * c * r1 = A * B := r1_quad_eq B hA hc
  have hpeak : ∀ r : ℝ, 1 + A + B * r - (1 + c) * r ^ 2 ≤ 1 + A + B ^ 2 / (4 * (1 + c)) := by
    intro r
    have hsq : 0 ≤ (1 + c) * (r - B / (2 * (1 + c))) ^ 2 := by positivity
    have hid : 1 + A + B ^ 2 / (4 * (1 + c)) - (1 + A + B * r - (1 + c) * r ^ 2) =
        (1 + c) * (r - B / (2 * (1 + c))) ^ 2 := by
      field_simp
      ring
    linarith
  by_cases hle : ‖z‖ ≤ r1
  · have hquad_le : B * c * ‖z‖ ^ 2 + 4 * A * c * ‖z‖ ≤ A * B := by
      have hdiff : (B * c * r1 ^ 2 + 4 * A * c * r1) - (B * c * ‖z‖ ^ 2 + 4 * A * c * ‖z‖) =
          (r1 - ‖z‖) * (B * c * r1 + B * c * ‖z‖ + 4 * A * c) := by ring
      have hpos_fac : 0 ≤ B * c * r1 + B * c * ‖z‖ + 4 * A * c := by positivity
      nlinarith
    have hu0 : ‖z‖ ≤ B * (A - c * ‖z‖ ^ 2) / (4 * A * c) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact (quadObj_le_right_of_le_u0 hA hB hc z hu0).trans (hpeak ‖z‖)
  · push Not at hle
    have hv := quadObj_le_vertex B hA hc z
    have hmono : (K * c - 1) * ‖z‖ ^ 2 ≤ (K * c - 1) * r1 ^ 2 := by
      have hsq_ge : r1 ^ 2 ≤ ‖z‖ ^ 2 := sq_le_sq' (by linarith) hle.le
      nlinarith
    have hu0_r1 : B * (A - c * r1 ^ 2) / (4 * A * c) = r1 := by
      rw [div_eq_iff (by positivity)]
      linarith
    have hid_r1 := quad_u_complete_sq B hA hc r1 r1
    rw [hu0_r1, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero] at hid_r1
    have h_lhs_r1 : 4 * A * (-c) * r1 ^ 2 + 2 * B * (A + (-c) * r1 ^ 2) * r1 +
        B ^ 2 * r1 ^ 2 + (A - (-c) * r1 ^ 2) ^ 2 = (A + B * r1 - c * r1 ^ 2) ^ 2 := by ring
    rw [h_lhs_r1] at hid_r1
    have ht_r1 : 0 ≤ A + B * r1 - c * r1 ^ 2 := by
      rcases eq_or_lt_of_le hB with rfl | hBpos
      · have hr1_z : r1 = 0 := zero_div _
        rw [hr1_z]
        linarith
      · have hBAc : 0 ≤ B * (A - c * r1 ^ 2) := by
          have h1 : B * (A - c * r1 ^ 2) = 4 * A * c * r1 := by linarith
          rw [h1]
          positivity
        have hAc : 0 ≤ A - c * r1 ^ 2 := nonneg_of_mul_nonneg_right hBAc hBpos
        nlinarith
    have hK_r1 : 0 ≤ (A + c * r1 ^ 2) * K := by positivity
    have heq_r1 : A + B * r1 - c * r1 ^ 2 = (A + c * r1 ^ 2) * K := by nlinarith
    have hphi_eq : 1 + K * A + (K * c - 1) * r1 ^ 2 = 1 + A + B * r1 - (1 + c) * r1 ^ 2 := by
      linarith
    linarith [hpeak r1]

private lemma b_ge_two_one_add_c_of_r_first {A B c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hmin : min (4 * (1 + c) ^ 2) (4 * A * (1 - c ^ 2) / c) ≤ B ^ 2)
    (hB : 0 ≤ B) (hR1 : c * (B + 4 * A) ≤ A * B) :
    2 * (1 + c) ≤ B := by
  rcases le_total (4 * (1 + c) ^ 2) (4 * A * (1 - c ^ 2) / c) with hle | hle
  · rw [min_eq_left hle] at hmin
    nlinarith
  · rw [min_eq_right hle] at hmin
    have hBc : 0 ≤ B * c := mul_nonneg hB hc.le
    have hAB4 : 4 * A * c + B * c ≤ A * B := by linarith
    have hBpos : 0 < B := by
      by_contra hB0
      have hBeq : B = 0 := le_antisymm (not_lt.mp hB0) hB
      rw [hBeq] at hAB4
      nlinarith
    have hAB_strict : B * c ≤ A * (B - 4 * c) := by linarith
    have hB4c : 0 < B - 4 * c := by
      have hpos : 0 < A * (B - 4 * c) := by nlinarith
      nlinarith
    by_cases hc1 : 1 ≤ c
    · linarith
    · push Not at hc1
      have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
      have hMc : 4 * A * (1 - c ^ 2) ≤ B ^ 2 * c := (div_le_iff₀ hc).mp hmin
      have hstep1 : 4 * B * c * (1 - c ^ 2) ≤ 4 * A * (B - 4 * c) * (1 - c ^ 2) := by nlinarith
      have hstep2 : 4 * A * (B - 4 * c) * (1 - c ^ 2) ≤ B ^ 2 * c * (B - 4 * c) := by nlinarith
      have hstep3 : 4 * (1 - c ^ 2) ≤ B * (B - 4 * c) := by
        have hmul : B * c * (4 * (1 - c ^ 2)) ≤ B * c * (B * (B - 4 * c)) := by linarith
        exact le_of_mul_le_mul_left hmul (mul_pos hBpos hc)
      have hsq : 4 ≤ (B - 2 * c) ^ 2 := by nlinarith
      have hB2c : 0 < B - 2 * c := by linarith
      nlinarith

private lemma m_le_b_sq_of_not_r_first {A B c : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hc : 0 < c)
    (hmin : min (4 * (1 + c) ^ 2) (4 * A * (1 - c ^ 2) / c) ≤ B ^ 2)
    (hnotR1 : A * B < c * (B + 4 * A)) :
    4 * A * (1 - c ^ 2) / c ≤ B ^ 2 := by
  by_contra hlt
  push Not at hlt
  have hBsq_ge : 4 * (1 + c) ^ 2 ≤ B ^ 2 := (min_le_iff.mp hmin).resolve_right hlt.not_ge
  have hB2 : 2 * (1 + c) ≤ B := by nlinarith
  have h1c2_pos : 0 < 4 * A * (1 - c ^ 2) / c := lt_of_le_of_lt (sq_nonneg B) hlt
  have h1c2 : 0 < 1 - c ^ 2 := by
    have hnum : 0 < 4 * A * (1 - c ^ 2) := (div_pos_iff_of_pos_right hc).mp h1c2_pos
    nlinarith
  have hc1 : c < 1 := by nlinarith
  have hB4c : 0 < B - 4 * c := by linarith
  have hMc : B ^ 2 * c < 4 * A * (1 - c ^ 2) := (lt_div_iff₀ hc).mp hlt
  have hsq : 4 ≤ (B - 2 * c) ^ 2 := by nlinarith
  have hstep1 : 4 * (1 - c ^ 2) ≤ B * (B - 4 * c) := by linarith
  have hBpos : 0 < B := by linarith
  have hstep2 : 4 * B * c * (1 - c ^ 2) ≤ B ^ 2 * c * (B - 4 * c) := by nlinarith
  have hstep3 : B ^ 2 * c * (B - 4 * c) < 4 * A * (1 - c ^ 2) * (B - 4 * c) := by nlinarith
  have hstep4 : B * c < A * (B - 4 * c) := by nlinarith
  linarith

private lemma case_neg_upper {A B c : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hc : 0 < c)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    quadObj A B (-c) z ≤ choiKimSugawaY A B (-c) := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hnAC : ¬ 0 ≤ A * (-c) := not_le_of_gt (by nlinarith)
  have hM_eq := neg_four_mul_zpow_eq A hc.ne'
  simp only [choiKimSugawaY_def, hnAC, ↓reduceIte, hM_eq,
    abs_of_pos hA, abs_of_nonneg hB, abs_neg, abs_of_pos hc]
  split_ifs with h1 h2
  · exact case_neg_branch_first_upper hA hB hc h1.1 h1.2 z
  · exact case_neg_branch_second_upper hA hB hc (lt_min_iff.mp h2).2 z
  · push Not at h2
    rw [choiKimSugawaR_def, abs_of_pos hA, abs_of_nonneg hB, abs_neg, abs_of_pos hc,
      abs_of_nonneg (mul_nonneg hA.le hB)]
    split_ifs with hR1 hR2
    · have hB_ge := b_ge_two_one_add_c_of_r_first hA hc h2 hB hR1
      have hr2_le : ‖z‖ ^ 2 ≤ 1 := by nlinarith
      have hu0 : ‖z‖ ≤ B * (A - c * ‖z‖ ^ 2) / (4 * A * c) := by
        rw [le_div_iff₀ (by positivity)]
        have hm1 : ‖z‖ * (4 * A * c) ≤ 1 * (4 * A * c) :=
          mul_le_mul_of_nonneg_right hr1 (by positivity)
        have hm2 : B * c * ‖z‖ ^ 2 ≤ B * c * 1 :=
          mul_le_mul_of_nonneg_left hr2_le (by positivity)
        linarith
      have hright := quadObj_le_right_of_le_u0 hA hB hc z hu0
      linarith [quad_le_at_one hB hB_ge hr0 hr1]
    · push Not at hR1
      have hM_ge := m_le_b_sq_of_not_r_first hA hB hc h2 hR1
      have hB2_ge : 2 * (1 - c) ≤ B := by
        by_contra hlt
        exact h1 ⟨hM_ge, not_le.mp hlt⟩
      have hBpos : 0 < B := by
        have h0 : 0 ≤ A * B := mul_nonneg hA.le hB
        have h1' : 0 ≤ c * (B - 4 * A) := h0.trans hR2
        have h2' : 0 ≤ B - 4 * A := nonneg_of_mul_nonneg_right h1' hc
        linarith
      let K := Real.sqrt (1 + B ^ 2 / (4 * A * c))
      have hK1 : 1 ≤ K := one_le_sqrt_one_add_div B hA hc
      let r2 := 2 * A * (K + 1) / B
      have hr2_pos : 0 < r2 := by positivity
      have hr2_eq : B * c * r2 ^ 2 - 4 * A * c * r2 = A * B := r2_quad_eq hA hBpos hc
      have hr2_le_one : r2 ≤ 1 := by
        have hdiff : (B * c * 1 ^ 2 - 4 * A * c * 1) - (B * c * r2 ^ 2 - 4 * A * c * r2) =
            (1 - r2) * (B * c + B * c * r2 - 4 * A * c) := by ring
        have hBc_r2 : B * c * r2 = 2 * A * c * (K + 1) := by
          dsimp [r2]
          field_simp
        have hBc_pos : 0 < B * c := mul_pos hBpos hc
        have hfac_pos : 0 < B * c + B * c * r2 - 4 * A * c := by nlinarith
        have hlhs_nonneg : 0 ≤ (B * c * 1 ^ 2 - 4 * A * c * 1) -
            (B * c * r2 ^ 2 - 4 * A * c * r2) := by linarith
        nlinarith
      have h_end : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
          1 - A + B * r - (1 - c) * r ^ 2 ≤ -A + B + c := by
        intro r hr_0 hr_1
        linarith [quad_le_at_one hB hB2_ge hr_0 hr_1]
      exact quadObj_le_of_left_bound hA hBpos hc hM_ge z
        (h_end r2 hr2_pos.le hr2_le_one) (h_end ‖z‖ hr0 hr1)
    · push Not at hR1 hR2
      have hM_ge := m_le_b_sq_of_not_r_first hA hB hc h2 hR1
      have hrad_eq : 1 - B ^ 2 / (4 * A * -c) = 1 + B ^ 2 / (4 * A * c) := by ring
      rw [hrad_eq]
      have hKc : 1 ≤ Real.sqrt (1 + B ^ 2 / (4 * A * c)) * c :=
        one_le_sqrt_mul_of_threshold hA hc hM_ge
      have hv := quadObj_le_vertex B hA hc z
      have hr2_le : ‖z‖ ^ 2 ≤ 1 := by nlinarith
      nlinarith

private lemma case_neg_exists {A B c : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ z ∈ closedBall (0 : ℂ) 1, quadObj A B (-c) z = choiKimSugawaY A B (-c) := by
  have hnAC : ¬ 0 ≤ A * (-c) := not_le_of_gt (by nlinarith)
  have hM_eq := neg_four_mul_zpow_eq A hc.ne'
  simp only [choiKimSugawaY_def, hnAC, ↓reduceIte, hM_eq,
    abs_of_pos hA, abs_of_nonneg hB, abs_neg, abs_of_pos hc]
  split_ifs with h1 h2
  · obtain ⟨hM, hBlt⟩ := h1
    have h1c : 0 < 1 - c := by linarith
    let r : ℝ := B / (2 * (1 - c))
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have ht0 : 0 ≤ c * r ^ 2 + B * r - A := by
      have hid : 4 * c * (1 - c) ^ 2 * (c * r ^ 2 + B * r - A) =
          c * B ^ 2 * (2 - c) - 4 * A * c * (1 - c) ^ 2 := by
        dsimp [r]
        field_simp
        ring
      have hMc : 4 * A * (1 - c ^ 2) ≤ c * B ^ 2 := by
        have h' := (div_le_iff₀ hc).mp hM
        linarith
      have h2c : 0 < 2 - c := by linarith
      have hstep : 4 * A * (1 - c ^ 2) * (2 - c) ≤ c * B ^ 2 * (2 - c) := by nlinarith
      have hdiff : 4 * A * (1 - c ^ 2) * (2 - c) - 4 * A * c * (1 - c) ^ 2 =
          8 * A * (1 - c) := by ring
      have h8pos : 0 < 8 * A * (1 - c) := by positivity
      have hrhs_pos : 0 < 4 * c * (1 - c) ^ 2 * (c * r ^ 2 + B * r - A) := by linarith
      have hfac : 0 < 4 * c * (1 - c) ^ 2 := by positivity
      exact nonneg_of_mul_nonneg_right hrhs_pos.le hfac
    obtain ⟨z, hz, hval⟩ := exists_quadObj_eq_of_re_norm A B (-c)
      (r := r) (u := -r) (t := c * r ^ 2 + B * r - A) hr0 hr1 le_rfl (by linarith) ht0 (by ring)
    refine ⟨z, hz, ?_⟩
    rw [hval]
    dsimp [r]
    field_simp
    ring
  · have hB_sq : B ^ 2 < 4 * (1 + c) ^ 2 := (lt_min_iff.mp h2).1
    have hBlt : B < 2 * (1 + c) := by nlinarith
    let r : ℝ := B / (2 * (1 + c))
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have ht0 : 0 ≤ A + B * r - c * r ^ 2 := by
      have hid : 4 * (1 + c) ^ 2 * (A + B * r - c * r ^ 2) =
          4 * A * (1 + c) ^ 2 + B ^ 2 * (2 + c) := by
        dsimp [r]
        field_simp
        ring
      have hrhs : 0 ≤ 4 * A * (1 + c) ^ 2 + B ^ 2 * (2 + c) := by positivity
      have hfac : 0 < 4 * (1 + c) ^ 2 := by positivity
      exact nonneg_of_mul_nonneg_right (hid.symm ▸ hrhs) hfac
    obtain ⟨z, hz, hval⟩ := exists_quadObj_eq_of_re_norm A B (-c)
      (r := r) (u := r) (t := A + B * r - c * r ^ 2) hr0 hr1 (by linarith) le_rfl ht0 (by ring)
    refine ⟨z, hz, ?_⟩
    rw [hval]
    dsimp [r]
    field_simp
    ring
  · rw [choiKimSugawaR_def, abs_of_pos hA, abs_of_nonneg hB, abs_neg, abs_of_pos hc,
      abs_of_nonneg (mul_nonneg hA.le hB)]
    split_ifs with hR1 hR2
    · have ht0 : 0 ≤ A + B - c := by
        have hBAc : 4 * A * c ≤ B * (A - c) := by linarith
        have hBpos : 0 < B := by
          by_contra hB0
          have hBeq : B = 0 := le_antisymm (not_lt.mp hB0) hB
          rw [hBeq] at hBAc
          nlinarith
        have hAc : 0 < A - c := by nlinarith
        linarith
      obtain ⟨z, hz, hval⟩ := exists_quadObj_eq_of_re_norm A B (-c)
        (r := 1) (u := 1) (t := A + B - c) zero_le_one le_rfl (by norm_num) le_rfl ht0 (by ring)
      exact ⟨z, hz, by linarith⟩
    · have ht0 : 0 ≤ -A + B + c := by
        have h0 : 0 ≤ c * (B - 4 * A) := (mul_nonneg hA.le hB).trans hR2
        have hB4 : 0 ≤ B - 4 * A := nonneg_of_mul_nonneg_right h0 hc
        linarith
      obtain ⟨z, hz, hval⟩ := exists_quadObj_eq_of_re_norm A B (-c)
        (r := 1) (u := -1) (t := -A + B + c) zero_le_one le_rfl le_rfl (by norm_num) ht0 (by ring)
      exact ⟨z, hz, by linarith⟩
    · push Not at hR1 hR2
      have hrad_eq : 1 - B ^ 2 / (4 * A * -c) = 1 + B ^ 2 / (4 * A * c) := by ring
      rw [hrad_eq]
      let u : ℝ := B * (A - c) / (4 * A * c)
      let t : ℝ := (A + c) * Real.sqrt (1 + B ^ 2 / (4 * A * c))
      have hu1 : -1 ≤ u := by
        dsimp [u]
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hu2 : u ≤ 1 := by
        dsimp [u]
        rw [div_le_iff₀ (by positivity)]
        linarith
      have ht0 : 0 ≤ t := by positivity
      have ht_sq : 4 * A * (-c) * u ^ 2 + 2 * B * (A + (-c) * 1 ^ 2) * u + B ^ 2 * 1 ^ 2 +
          (A - (-c) * 1 ^ 2) ^ 2 = t ^ 2 := by
        have hid := quad_u_complete_sq B hA hc 1 u
        have hsub : u - B * (A - c * 1 ^ 2) / (4 * A * c) = 0 := by
          dsimp [u]
          ring
        rw [hid, hsub, zero_pow two_ne_zero, mul_zero, sub_zero]
        dsimp [t]
        ring
      obtain ⟨z, hz, hval⟩ := exists_quadObj_eq_of_re_norm A B (-c)
        zero_le_one le_rfl hu1 hu2 ht0 ht_sq
      exact ⟨z, hz, by linarith⟩

/-! ### 5. Symmetry reductions and main Choi–Kim–Sugawa maximum theorems -/

private lemma upper_of_sign_normalized {A B C : ℝ} (hB : 0 ≤ B)
    (hsign : (0 ≤ A ∧ 0 ≤ C) ∨ (0 < A ∧ C < 0))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    quadObj A B C z ≤ choiKimSugawaY A B C := by
  rcases hsign with ⟨hA, hC⟩ | ⟨hA, hC⟩
  · exact case_nonneg_upper hA hB hC hz
  · have hc : 0 < -C := neg_pos.mpr hC
    simpa only [neg_neg] using case_neg_upper hA hB hc (c := -C) (by simpa only [neg_neg] using hz)

private lemma exists_of_sign_normalized {A B C : ℝ} (hB : 0 ≤ B)
    (hsign : (0 ≤ A ∧ 0 ≤ C) ∨ (0 < A ∧ C < 0)) :
    ∃ z ∈ closedBall (0 : ℂ) 1, quadObj A B C z = choiKimSugawaY A B C := by
  rcases hsign with ⟨hA, hC⟩ | ⟨hA, hC⟩
  · exact case_nonneg_exists hA hB hC
  · have hc : 0 < -C := neg_pos.mpr hC
    simpa only [neg_neg] using case_neg_exists hA hB hc (c := -C)

private lemma upper_of_ac_sign {A B C : ℝ}
    (hsign : (0 ≤ A ∧ 0 ≤ C) ∨ (0 < A ∧ C < 0))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    quadObj A B C z ≤ choiKimSugawaY A B C := by
  rcases le_or_gt 0 B with hB | hB
  · exact upper_of_sign_normalized hB hsign hz
  · have hB' : 0 ≤ -B := by linarith
    have hz' : -z ∈ closedBall (0 : ℂ) 1 := by
      rwa [mem_closedBall_zero_iff, norm_neg, ← mem_closedBall_zero_iff]
    have hle := upper_of_sign_normalized hB' hsign hz'
    rwa [quadObj_neg_mid, choiKimSugawaY_neg_mid] at hle

private lemma exists_of_ac_sign {A B C : ℝ}
    (hsign : (0 ≤ A ∧ 0 ≤ C) ∨ (0 < A ∧ C < 0)) :
    ∃ z ∈ closedBall (0 : ℂ) 1, quadObj A B C z = choiKimSugawaY A B C := by
  rcases le_or_gt 0 B with hB | hB
  · exact exists_of_sign_normalized hB hsign
  · have hB' : 0 ≤ -B := by linarith
    obtain ⟨w, hw, heq⟩ := exists_of_sign_normalized (A := A) (B := -B) (C := C) hB' hsign
    refine ⟨-w, ?_, ?_⟩
    · rwa [mem_closedBall_zero_iff, norm_neg, ← mem_closedBall_zero_iff]
    · have hq := quadObj_neg_mid A B C (-w)
      rw [neg_neg] at hq
      rw [← hq, heq, choiKimSugawaY_neg_mid]

private lemma sign_dichotomy (A C : ℝ) :
    ((0 ≤ A ∧ 0 ≤ C) ∨ (0 < A ∧ C < 0)) ∨ ((0 ≤ -A ∧ 0 ≤ -C) ∨ (0 < -A ∧ -C < 0)) := by
  rcases lt_trichotomy A 0 with hA | rfl | hA
  · rcases le_or_gt C 0 with hC | hC
    · right; left; exact ⟨by linarith, by linarith⟩
    · right; right; exact ⟨by linarith, by linarith⟩
  · rcases le_or_gt 0 C with hC | hC
    · left; left; exact ⟨le_rfl, hC⟩
    · right; left; exact ⟨by linarith, by linarith⟩
  · rcases le_or_gt 0 C with hC | hC
    · left; left; exact ⟨hA.le, hC⟩
    · left; right; exact ⟨hA, hC⟩

/-- Upper bound in the Choi–Kim–Sugawa quadratic disc maximum theorem: for all `A B C : ℝ` and
every point `z` in the closed unit disc `closedBall (0 : ℂ) 1`,
`‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤ choiKimSugawaY A B C`. -/
theorem norm_quad_add_one_sub_norm_sq_le_choiKimSugawaY (A B C : ℝ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 ≤ choiKimSugawaY A B C := by
  change quadObj A B C z ≤ choiKimSugawaY A B C
  rcases sign_dichotomy A C with h | h
  · exact upper_of_ac_sign h hz
  · have hle := upper_of_ac_sign (B := -B) h hz
    rwa [quadObj_neg, choiKimSugawaY_neg] at hle

/-- Attainment in the Choi–Kim–Sugawa quadratic disc maximum theorem: for all `A B C : ℝ`, there
exists a point `z` in `closedBall (0 : ℂ) 1` at which
`‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2` equals `choiKimSugawaY A B C`. -/
theorem exists_mem_closedBall_norm_quad_eq_choiKimSugawaY (A B C : ℝ) :
    ∃ z ∈ closedBall (0 : ℂ) 1,
      ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2 = choiKimSugawaY A B C := by
  change ∃ z ∈ closedBall (0 : ℂ) 1, quadObj A B C z = choiKimSugawaY A B C
  rcases sign_dichotomy A C with h | h
  · exact exists_of_ac_sign (B := B) h
  · obtain ⟨z, hz, heq⟩ := exists_of_ac_sign (B := -B) h
    rw [quadObj_neg, choiKimSugawaY_neg] at heq
    exact ⟨z, hz, heq⟩

/-- Complete Choi–Kim–Sugawa quadratic disc maximum theorem (`IsGreatest` formulation): for all
`A B C : ℝ`, `choiKimSugawaY A B C` is the greatest value of
`z ↦ ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2` on `closedBall (0 : ℂ) 1`. -/
theorem isGreatest_norm_quad_closedBall (A B C : ℝ) :
    IsGreatest
      ((fun z : ℂ ↦ ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
        closedBall (0 : ℂ) 1)
      (choiKimSugawaY A B C) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz, heq⟩ := exists_mem_closedBall_norm_quad_eq_choiKimSugawaY A B C
    exact ⟨z, hz, heq⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact norm_quad_add_one_sub_norm_sq_le_choiKimSugawaY A B C hz

/-- Complete Choi–Kim–Sugawa quadratic disc maximum theorem (`sSup` formulation): for all
`A B C : ℝ`, the supremum of `z ↦ ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2`
over `closedBall (0 : ℂ) 1` equals `choiKimSugawaY A B C`. -/
theorem sSup_norm_quad_closedBall (A B C : ℝ) :
    sSup
      ((fun z : ℂ ↦ ‖(A : ℂ) + (B : ℂ) * z + (C : ℂ) * z ^ 2‖ + 1 - ‖z‖ ^ 2) ''
        closedBall (0 : ℂ) 1) =
      choiKimSugawaY A B C :=
  (isGreatest_norm_quad_closedBall A B C).csSup_eq

/-- Concrete benchmark in the same-sign regime `0 ≤ A * C`: `choiKimSugawaY 1 1 1 = 3`. -/
theorem choiKimSugawaY_benchmark_nonneg : choiKimSugawaY 1 1 1 = 3 := by
  rw [choiKimSugawaY_def]
  norm_num

/-- Concrete benchmark in the opposite-sign regime `A * C < 0`:
`choiKimSugawaY (-2) 3 (1 / 4) = 19 / 4`. -/
theorem choiKimSugawaY_benchmark_neg : choiKimSugawaY (-2) 3 (1 / 4) = 19 / 4 := by
  rw [choiKimSugawaY_def, choiKimSugawaR_def]
  norm_num

end Complex
end
