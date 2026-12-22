/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Complex Quadratic Schur–Cohn Stability and Two-Step Linear Recurrences

This module develops the root-location theory of general complex quadratic polynomials via the
Schur–Cohn Bezoutian determinant and applies it to the complete asymptotic classification of
homogeneous two-step complex linear recurrences:

1. **Schur–Cohn Bezoutian determinant and Vieta factorization (`Complex.schurCohnBezoutian`)**:
   the real-valued Bezoutian determinant
   `(‖p₂‖ ^ 2 - ‖p₀‖ ^ 2) ^ 2 - ‖star p₂ * p₁ - p₀ * star p₁‖ ^ 2` of a complex quadratic
   `p₂ * r ^ 2 + p₁ * r + p₀`, its complex degree-`4` homogeneity, quadratic root splitting over
   `ℂ`, and exact Vieta factorization
   `‖p₂‖ ^ 4 * (1 - ‖r₁‖ ^ 2) * (1 - ‖r₂‖ ^ 2) * ‖1 - r₁ * star r₂‖ ^ 2`.
2. **Bidirectional unit-disk stability, saddle instability, and unit-circle boundary criteria**:
   equivalence of `∀ r : ℂ, p₂ * r ^ 2 + p₁ * r + p₀ = 0 → ‖r‖ < 1` with
   `‖p₀‖ < ‖p₂‖ ∧ 0 < schurCohnBezoutian p₂ p₁ p₀` and with
   `‖star p₂ * p₁ - p₀ * star p₁‖ < ‖p₂‖ ^ 2 - ‖p₀‖ ^ 2`, distinct saddle-root splitting
   (`1 < ‖r₁‖` and `‖r₂‖ < 1`) whenever `schurCohnBezoutian p₂ p₁ p₀ < 0`, vanishing of the
   Bezoutian at any unit-circle root, and distinct unit-circle boundary splitting
   (`‖r₁‖ = 1` and `‖r₂‖ = ‖p₀‖ / ‖p₂‖ < 1`) when `‖p₀‖ < ‖p₂‖` and
   `schurCohnBezoutian p₂ p₁ p₀ = 0`.
3. **Homogeneous two-step complex linear recurrences (`Complex.twoStepState`, `Complex.twoStepRec`,
   `Complex.genericTwoStepSet`)**:
   companion state iteration on `ℂ × ℂ`, Binet's formula for distinct roots, the unconditional
   repeated-root formula at index `k + 1`, openness and density of the generic initial-data locus
   `{p | p.1 ≠ r₂ * p.2}`, universal convergence to `0` in the Schur-stable regime, semisimple
   unit-root convergence to `(z₀ - r₂ * w₀) / (1 - r₂)`, persistent non-convergence on the unit
   circle away from `1`, and supercritical geometric norm growth when `1 < ‖r₁‖` and `‖r₂‖ < 1`.
4. **Non-vacuity and sharpness witnesses**:
   explicit non-real complex quadratics (`p₂ = 1 + Complex.I`) realizing Schur stability, the
   unit-circle boundary, and saddle instability, alongside the repeated exterior-root polynomial
   `(r - 2) ^ 2 = r ^ 2 - 4 * r + 4` showing that `0 < schurCohnBezoutian p₂ p₁ p₀` alone without
   `‖p₀‖ < ‖p₂‖` fails to force unit-disk stability.

## Main declarations

* `Complex.schurCohnBezoutian`, `Complex.schurCohnBezoutian_def`,
  `Complex.schurCohnBezoutian_mul_left`, `Complex.schurCohnBezoutian_vieta`,
  `Complex.exists_quadratic_roots`.
* `Complex.forall_norm_lt_one_quadratic_iff`,
  `Complex.forall_norm_lt_one_quadratic_iff_norm_lt`,
  `Complex.exists_distinct_roots_saddle_of_schurCohnBezoutian_neg`,
  `Complex.schurCohnBezoutian_eq_zero_of_root_norm_eq_one`,
  `Complex.exists_distinct_roots_unitCircle_of_schurCohnBezoutian_eq_zero`.
* `Complex.twoStepState`, `Complex.twoStepRec`, `Complex.twoStepState_iterate_succ`,
  `Complex.twoStepRec_add_two`, `Complex.twoStepRec_eq_binet`, `Complex.twoStepRec_eq_repeated`.
* `Complex.genericTwoStepSet`, `Complex.isOpen_genericTwoStepSet`,
  `Complex.dense_genericTwoStepSet`, `Complex.mem_genericTwoStepSet_zero_right`,
  `Complex.mem_genericTwoStepSet_diag`.
* `Complex.tendsto_twoStepRec_zero_of_forall_norm_lt_one`,
  `Complex.tendsto_twoStepRec_zero_of_schurCohn`,
  `Complex.tendsto_twoStepRec_of_one_and_norm_lt_one`,
  `Complex.not_exists_tendsto_twoStepRec_of_unitCircle`,
  `Complex.not_tendsto_twoStepRec_zero_of_unitCircle`,
  `Complex.exists_geom_lower_bound_twoStepRec_of_saddle`,
  `Complex.tendsto_norm_twoStepRec_atTop_of_saddle`,
  `Complex.not_exists_tendsto_twoStepRec_of_saddle`.
* `Complex.exists_nonreal_quadratic_schurCohn_witnesses`,
  `Complex.schurCohnBezoutian_sharpness_norm_lt`.

## References

* Yekini Shehu, *The sharp step-size constant for one-call reflection splittings on monotone
  inclusions*, arXiv:2609.18373 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Polynomial
open scoped Topology

namespace Complex

/-! ### 1. Schur–Cohn Bezoutian Determinant and Vieta Root Factorization -/

/-- The **Schur–Cohn Bezoutian determinant** of a complex quadratic polynomial
`p₂ * r ^ 2 + p₁ * r + p₀`, defined by
`(‖p₂‖ ^ 2 - ‖p₀‖ ^ 2) ^ 2 - ‖star p₂ * p₁ - p₀ * star p₁‖ ^ 2`. -/
noncomputable def schurCohnBezoutian (p₂ p₁ p₀ : ℂ) : ℝ :=
  (‖p₂‖ ^ 2 - ‖p₀‖ ^ 2) ^ 2 - ‖star p₂ * p₁ - p₀ * star p₁‖ ^ 2

/-- Definitional equality for `Complex.schurCohnBezoutian`. -/
theorem schurCohnBezoutian_def (p₂ p₁ p₀ : ℂ) :
    schurCohnBezoutian p₂ p₁ p₀ =
      (‖p₂‖ ^ 2 - ‖p₀‖ ^ 2) ^ 2 - ‖star p₂ * p₁ - p₀ * star p₁‖ ^ 2 := rfl

/-- For `p₁ = 0` and `p₀ = 0`, `schurCohnBezoutian p₂ 0 0 = ‖p₂‖ ^ 4`. -/
@[simp, grind =]
theorem schurCohnBezoutian_zero_mid_zero_right (p₂ : ℂ) :
    schurCohnBezoutian p₂ 0 0 = ‖p₂‖ ^ 4 := by
  rw [schurCohnBezoutian_def]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    mul_zero, zero_mul, sub_self]
  ring

/-- `Complex.schurCohnBezoutian` is homogeneous of degree `4` in the modulus of a common complex
scalar factor `c`. -/
theorem schurCohnBezoutian_mul_left (c p₂ p₁ p₀ : ℂ) :
    schurCohnBezoutian (c * p₂) (c * p₁) (c * p₀) =
      ‖c‖ ^ 4 * schurCohnBezoutian p₂ p₁ p₀ := by
  have hc4 : ‖c‖ ^ 4 = (‖c‖ ^ 2) ^ 2 := by ring
  have hstar :
      star (c * p₂) * (c * p₁) - c * p₀ * star (c * p₁) =
        (star c * c) * (star p₂ * p₁ - p₀ * star p₁) := by
    simp only [star_mul]
    ring
  rw [schurCohnBezoutian_def, schurCohnBezoutian_def, hstar, norm_mul, norm_mul, norm_mul,
    norm_mul, norm_star, hc4]
  ring

/-- **Vieta root factorization of the complex quadratic Schur–Cohn Bezoutian**: for all
`p₂ r₁ r₂ : ℂ`,
`schurCohnBezoutian p₂ (-p₂ * (r₁ + r₂)) (p₂ * (r₁ * r₂)) =`
`‖p₂‖ ^ 4 * (1 - ‖r₁‖ ^ 2) * (1 - ‖r₂‖ ^ 2) * ‖1 - r₁ * star r₂‖ ^ 2`. -/
theorem schurCohnBezoutian_vieta (p₂ r₁ r₂ : ℂ) :
    schurCohnBezoutian p₂ (-p₂ * (r₁ + r₂)) (p₂ * (r₁ * r₂)) =
      ‖p₂‖ ^ 4 * (1 - ‖r₁‖ ^ 2) * (1 - ‖r₂‖ ^ 2) * ‖1 - r₁ * star r₂‖ ^ 2 := by
  have hp4 : ‖p₂‖ ^ 4 = (‖p₂‖ ^ 2) ^ 2 := by ring
  rw [schurCohnBezoutian_def, hp4]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **Linear splitting and Vieta relations for complex quadratics**: every quadratic
`p₂ * r ^ 2 + p₁ * r + p₀` with `p₂ ≠ 0` factors over `ℂ` as `p₂ * (r - r₁) * (r - r₂)` with
`p₁ = -p₂ * (r₁ + r₂)` and `p₀ = p₂ * (r₁ * r₂)`. -/
theorem exists_quadratic_roots {p₂ : ℂ} (hp₂ : p₂ ≠ 0) (p₁ p₀ : ℂ) :
    ∃ r₁ r₂ : ℂ,
      (∀ r : ℂ, p₂ * r ^ 2 + p₁ * r + p₀ = p₂ * (r - r₁) * (r - r₂)) ∧
      p₁ = -p₂ * (r₁ + r₂) ∧
      p₀ = p₂ * (r₁ * r₂) := by
  let P : ℂ[X] := Polynomial.C p₂ * Polynomial.X ^ 2 + Polynomial.C p₁ * Polynomial.X +
    Polynomial.C p₀
  have hdeg2 : P.degree = 2 := by
    dsimp [P]
    compute_degree!
  have hdeg : 0 < P.degree := by rw [hdeg2]; decide
  obtain ⟨r₁, hr₁⟩ := Complex.exists_root hdeg
  have hr₁_eq : p₂ * r₁ ^ 2 + p₁ * r₁ + p₀ = 0 := by
    simpa [P, Polynomial.IsRoot.def] using hr₁
  let r₂ : ℂ := -p₁ / p₂ - r₁
  have hp₁ : p₁ = -p₂ * (r₁ + r₂) := by
    dsimp [r₂]
    field_simp [hp₂]
    ring
  have hp₀ : p₀ = p₂ * (r₁ * r₂) := by
    have hp₀_eq : p₀ = -p₂ * r₁ ^ 2 - p₁ * r₁ := by linear_combination hr₁_eq
    rw [hp₀_eq, hp₁]
    ring
  refine ⟨r₁, r₂, fun r ↦ ?_, hp₁, hp₀⟩
  rw [hp₁, hp₀]
  ring

/-! ### 2. Unit-Disk Stability, Saddle Instability, and Boundary Criteria -/

/-- **Bidirectional complex quadratic Schur–Cohn stability criterion**: for `p₂ ≠ 0`, every complex
root `r` of `p₂ * r ^ 2 + p₁ * r + p₀ = 0` satisfies `‖r‖ < 1` if and only if `‖p₀‖ < ‖p₂‖` and
`0 < schurCohnBezoutian p₂ p₁ p₀`. -/
theorem forall_norm_lt_one_quadratic_iff {p₂ p₁ p₀ : ℂ} (hp₂ : p₂ ≠ 0) :
    (∀ r : ℂ, p₂ * r ^ 2 + p₁ * r + p₀ = 0 → ‖r‖ < 1) ↔
      ‖p₀‖ < ‖p₂‖ ∧ 0 < schurCohnBezoutian p₂ p₁ p₀ := by
  obtain ⟨r₁, r₂, hfac, hp₁, hp₀⟩ := exists_quadratic_roots hp₂ p₁ p₀
  have hp₂_pos : 0 < ‖p₂‖ := norm_pos_iff.mpr hp₂
  have hp₂4_pos : 0 < ‖p₂‖ ^ 4 := pow_pos hp₂_pos 4
  have hsc :
      schurCohnBezoutian p₂ p₁ p₀ =
        ‖p₂‖ ^ 4 * (1 - ‖r₁‖ ^ 2) * (1 - ‖r₂‖ ^ 2) * ‖1 - r₁ * star r₂‖ ^ 2 := by
    rw [hp₁, hp₀, schurCohnBezoutian_vieta]
  have hp₀_norm : ‖p₀‖ = ‖p₂‖ * (‖r₁‖ * ‖r₂‖) := by
    rw [hp₀, norm_mul, norm_mul]
  constructor
  · intro hall
    have hr₁ : ‖r₁‖ < 1 := hall r₁ (by rw [hfac r₁]; simp)
    have hr₂ : ‖r₂‖ < 1 := hall r₂ (by rw [hfac r₂]; simp)
    have hprod_lt : ‖r₁‖ * ‖r₂‖ < 1 := by
      nlinarith [norm_nonneg r₁, norm_nonneg r₂]
    have h02 : ‖p₀‖ < ‖p₂‖ := by
      rw [hp₀_norm]
      exact mul_lt_of_lt_one_right hp₂_pos hprod_lt
    have h1r₁ : 0 < 1 - ‖r₁‖ ^ 2 := by nlinarith [norm_nonneg r₁]
    have h1r₂ : 0 < 1 - ‖r₂‖ ^ 2 := by nlinarith [norm_nonneg r₂]
    have hres_ne : 1 - r₁ * star r₂ ≠ 0 := by
      intro hzero
      have heq : r₁ * star r₂ = 1 := (sub_eq_zero.mp hzero).symm
      have hnorm1 : ‖r₁‖ * ‖r₂‖ = 1 := by
        simpa [norm_mul, norm_star] using congrArg norm heq
      linarith
    have hres_pos : 0 < ‖1 - r₁ * star r₂‖ ^ 2 := pow_pos (norm_pos_iff.mpr hres_ne) 2
    rw [hsc]
    exact ⟨h02, mul_pos (mul_pos (mul_pos hp₂4_pos h1r₁) h1r₂) hres_pos⟩
  · rintro ⟨h02, hpos⟩
    rw [hsc] at hpos
    have hprod_lt : ‖r₁‖ * ‖r₂‖ < 1 := by
      rw [hp₀_norm] at h02
      exact (mul_lt_iff_lt_one_right hp₂_pos).mp h02
    have hres_nonneg : 0 ≤ ‖1 - r₁ * star r₂‖ ^ 2 := sq_nonneg _
    have hsign : 0 < (1 - ‖r₁‖ ^ 2) * (1 - ‖r₂‖ ^ 2) := by
      by_contra hle
      push Not at hle
      have hnonpos :
          ‖p₂‖ ^ 4 * (1 - ‖r₁‖ ^ 2) * (1 - ‖r₂‖ ^ 2) * ‖1 - r₁ * star r₂‖ ^ 2 ≤ 0 := by
        have h1 : ‖p₂‖ ^ 4 * ((1 - ‖r₁‖ ^ 2) * (1 - ‖r₂‖ ^ 2)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp₂4_pos) hle
        have h2 :
            ‖p₂‖ ^ 4 * ((1 - ‖r₁‖ ^ 2) * (1 - ‖r₂‖ ^ 2)) * ‖1 - r₁ * star r₂‖ ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg h1 hres_nonneg
        linarith
      linarith
    have h1r₁ : 0 < 1 - ‖r₁‖ ^ 2 := by
      by_contra hle
      push Not at hle
      have h1r₂_neg : 1 - ‖r₂‖ ^ 2 < 0 := by nlinarith
      have hr₁_ge : 1 ≤ ‖r₁‖ := by nlinarith [norm_nonneg r₁]
      have hr₂_gt : 1 < ‖r₂‖ := by nlinarith [norm_nonneg r₂]
      nlinarith
    have h1r₂ : 0 < 1 - ‖r₂‖ ^ 2 := by nlinarith
    have hr₁_lt : ‖r₁‖ < 1 := by nlinarith [norm_nonneg r₁]
    have hr₂_lt : ‖r₂‖ < 1 := by nlinarith [norm_nonneg r₂]
    intro r hr
    rw [hfac r, mul_assoc, mul_eq_zero] at hr
    rcases (hr.resolve_left hp₂ |> mul_eq_zero.mp) with hr1 | hr2
    · rwa [sub_eq_zero.mp hr1]
    · rwa [sub_eq_zero.mp hr2]

/-- **Single-inequality complex quadratic Schur–Cohn stability criterion**: for `p₂ ≠ 0`, every
complex root `r` of `p₂ * r ^ 2 + p₁ * r + p₀ = 0` satisfies `‖r‖ < 1` if and only if
`‖star p₂ * p₁ - p₀ * star p₁‖ < ‖p₂‖ ^ 2 - ‖p₀‖ ^ 2`. -/
theorem forall_norm_lt_one_quadratic_iff_norm_lt {p₂ p₁ p₀ : ℂ} (hp₂ : p₂ ≠ 0) :
    (∀ r : ℂ, p₂ * r ^ 2 + p₁ * r + p₀ = 0 → ‖r‖ < 1) ↔
      ‖star p₂ * p₁ - p₀ * star p₁‖ < ‖p₂‖ ^ 2 - ‖p₀‖ ^ 2 := by
  rw [forall_norm_lt_one_quadratic_iff hp₂, schurCohnBezoutian_def]
  constructor
  · rintro ⟨h02, hsc⟩
    have hdiff_pos : 0 < ‖p₂‖ ^ 2 - ‖p₀‖ ^ 2 := by
      nlinarith [norm_nonneg p₀, norm_nonneg p₂]
    have hsq : ‖star p₂ * p₁ - p₀ * star p₁‖ ^ 2 < (‖p₂‖ ^ 2 - ‖p₀‖ ^ 2) ^ 2 := by linarith
    exact (sq_lt_sq₀ (norm_nonneg _) (le_of_lt hdiff_pos)).mp hsq
  · intro hlt
    have hdiff_pos : 0 < ‖p₂‖ ^ 2 - ‖p₀‖ ^ 2 :=
      lt_of_le_of_lt (norm_nonneg _) hlt
    have h02 : ‖p₀‖ < ‖p₂‖ := by
      nlinarith [norm_nonneg p₀, norm_nonneg p₂]
    have hsq : ‖star p₂ * p₁ - p₀ * star p₁‖ ^ 2 < (‖p₂‖ ^ 2 - ‖p₀‖ ^ 2) ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (le_of_lt hdiff_pos)).mpr hlt
    exact ⟨h02, by linarith⟩

/-- **Saddle instability criterion for complex quadratics**: if `p₂ ≠ 0` and
`schurCohnBezoutian p₂ p₁ p₀ < 0`, then `p₂ * r ^ 2 + p₁ * r + p₀` splits into distinct linear
factors with one root strictly outside the closed unit disk (`1 < ‖r₁‖`) and one root strictly
inside the open unit disk (`‖r₂‖ < 1`). -/
theorem exists_distinct_roots_saddle_of_schurCohnBezoutian_neg {p₂ p₁ p₀ : ℂ} (hp₂ : p₂ ≠ 0)
    (hneg : schurCohnBezoutian p₂ p₁ p₀ < 0) :
    ∃ r₁ r₂ : ℂ,
      r₁ ≠ r₂ ∧
      (∀ r : ℂ, p₂ * r ^ 2 + p₁ * r + p₀ = p₂ * (r - r₁) * (r - r₂)) ∧
      1 < ‖r₁‖ ∧ ‖r₂‖ < 1 := by
  obtain ⟨r₁, r₂, hfac, hp₁, hp₀⟩ := exists_quadratic_roots hp₂ p₁ p₀
  rw [hp₁, hp₀, schurCohnBezoutian_vieta] at hneg
  have hp₂4_pos : 0 < ‖p₂‖ ^ 4 := pow_pos (norm_pos_iff.mpr hp₂) 4
  have hres_nonneg : 0 ≤ ‖1 - r₁ * star r₂‖ ^ 2 := sq_nonneg _
  have hprod_neg : (1 - ‖r₁‖ ^ 2) * (1 - ‖r₂‖ ^ 2) < 0 := by
    by_contra hge
    push Not at hge
    have hnonneg :
        0 ≤ ‖p₂‖ ^ 4 * ((1 - ‖r₁‖ ^ 2) * (1 - ‖r₂‖ ^ 2)) * ‖1 - r₁ * star r₂‖ ^ 2 :=
      mul_nonneg (mul_nonneg (le_of_lt hp₂4_pos) hge) hres_nonneg
    linarith
  rcases lt_or_gt_of_ne (by intro heq; nlinarith : 1 - ‖r₁‖ ^ 2 ≠ 0) with hr₁_neg | hr₁_pos
  · have hr₂_pos : 0 < 1 - ‖r₂‖ ^ 2 := by nlinarith
    have hr₁_gt : 1 < ‖r₁‖ := by nlinarith [norm_nonneg r₁]
    have hr₂_lt : ‖r₂‖ < 1 := by nlinarith [norm_nonneg r₂]
    refine ⟨r₁, r₂, ?_, hfac, hr₁_gt, hr₂_lt⟩
    intro heq
    rw [heq] at hr₁_gt
    linarith
  · have hr₂_neg : 1 - ‖r₂‖ ^ 2 < 0 := by nlinarith
    have hr₁_lt : ‖r₁‖ < 1 := by nlinarith [norm_nonneg r₁]
    have hr₂_gt : 1 < ‖r₂‖ := by nlinarith [norm_nonneg r₂]
    refine ⟨r₂, r₁, ?_, fun r ↦ by rw [hfac r]; ring, hr₂_gt, hr₁_lt⟩
    intro heq
    rw [heq] at hr₂_gt
    linarith

/-- If a complex quadratic with `p₂ ≠ 0` admits a root `r` on the unit circle (`‖r‖ = 1`), then its
Schur–Cohn Bezoutian determinant vanishes. -/
theorem schurCohnBezoutian_eq_zero_of_root_norm_eq_one {p₂ p₁ p₀ r : ℂ} (hp₂ : p₂ ≠ 0)
    (hroot : p₂ * r ^ 2 + p₁ * r + p₀ = 0) (hr : ‖r‖ = 1) :
    schurCohnBezoutian p₂ p₁ p₀ = 0 := by
  obtain ⟨r₁, r₂, hfac, hp₁, hp₀⟩ := exists_quadratic_roots hp₂ p₁ p₀
  rw [hfac r, mul_assoc, mul_eq_zero] at hroot
  rw [hp₁, hp₀, schurCohnBezoutian_vieta]
  rcases (hroot.resolve_left hp₂ |> mul_eq_zero.mp) with hr1 | hr2
  · have h1 : ‖r₁‖ = 1 := by rwa [← sub_eq_zero.mp hr1]
    simp [h1]
  · have h2 : ‖r₂‖ = 1 := by rwa [← sub_eq_zero.mp hr2]
    simp [h2]

/-- **Unit-circle boundary criterion for complex quadratics**: if `p₂ ≠ 0`, `‖p₀‖ < ‖p₂‖`, and
`schurCohnBezoutian p₂ p₁ p₀ = 0`, then `p₂ * r ^ 2 + p₁ * r + p₀` splits into distinct linear
factors with one root on the unit circle (`‖r₁‖ = 1`) and one root strictly inside the open unit
disk (`‖r₂‖ = ‖p₀‖ / ‖p₂‖ < 1`). -/
theorem exists_distinct_roots_unitCircle_of_schurCohnBezoutian_eq_zero {p₂ p₁ p₀ : ℂ}
    (hp₂ : p₂ ≠ 0) (h02 : ‖p₀‖ < ‖p₂‖) (hz : schurCohnBezoutian p₂ p₁ p₀ = 0) :
    ∃ r₁ r₂ : ℂ,
      r₁ ≠ r₂ ∧
      (∀ r : ℂ, p₂ * r ^ 2 + p₁ * r + p₀ = p₂ * (r - r₁) * (r - r₂)) ∧
      ‖r₁‖ = 1 ∧ ‖r₂‖ = ‖p₀‖ / ‖p₂‖ ∧ ‖r₂‖ < 1 := by
  obtain ⟨r₁, r₂, hfac, hp₁, hp₀⟩ := exists_quadratic_roots hp₂ p₁ p₀
  have hp₂_pos : 0 < ‖p₂‖ := norm_pos_iff.mpr hp₂
  have hp₀_norm : ‖p₀‖ = ‖p₂‖ * (‖r₁‖ * ‖r₂‖) := by rw [hp₀, norm_mul, norm_mul]
  have hprod_eq : ‖r₁‖ * ‖r₂‖ = ‖p₀‖ / ‖p₂‖ := by
    rw [hp₀_norm, mul_div_cancel_left₀ _ hp₂_pos.ne']
  have hprod_lt : ‖r₁‖ * ‖r₂‖ < 1 := by
    rw [hprod_eq]
    exact (div_lt_one hp₂_pos).mpr h02
  have hres_ne : 1 - r₁ * star r₂ ≠ 0 := by
    intro hzero
    have heq : r₁ * star r₂ = 1 := (sub_eq_zero.mp hzero).symm
    have hnorm1 : ‖r₁‖ * ‖r₂‖ = 1 := by
      simpa [norm_mul, norm_star] using congrArg norm heq
    linarith
  rw [hp₁, hp₀, schurCohnBezoutian_vieta] at hz
  have hp₂4_ne : ‖p₂‖ ^ 4 ≠ 0 := pow_ne_zero 4 hp₂_pos.ne'
  have hres2_ne : ‖1 - r₁ * star r₂‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hres_ne)
  have h12_zero : (1 - ‖r₁‖ ^ 2) * (1 - ‖r₂‖ ^ 2) = 0 := by
    have hmul : ‖p₂‖ ^ 4 * ((1 - ‖r₁‖ ^ 2) * (1 - ‖r₂‖ ^ 2)) = 0 :=
      (mul_eq_zero.mp (by linear_combination hz)).resolve_right hres2_ne
    exact (mul_eq_zero.mp hmul).resolve_left hp₂4_ne
  rcases mul_eq_zero.mp h12_zero with h1 | h2
  · have hr₁_norm : ‖r₁‖ = 1 := by nlinarith [norm_nonneg r₁]
    have hr₂_norm : ‖r₂‖ = ‖p₀‖ / ‖p₂‖ := by simpa [hr₁_norm] using hprod_eq
    have hr₂_lt : ‖r₂‖ < 1 := by simpa [hr₁_norm] using hprod_lt
    refine ⟨r₁, r₂, ?_, hfac, hr₁_norm, hr₂_norm, hr₂_lt⟩
    intro heq
    rw [heq, hr₂_norm] at hr₁_norm
    linarith [hr₂_lt, hr₁_norm]
  · have hr₂_norm : ‖r₂‖ = 1 := by nlinarith [norm_nonneg r₂]
    have hr₁_norm : ‖r₁‖ = ‖p₀‖ / ‖p₂‖ := by simpa [hr₂_norm] using hprod_eq
    have hr₁_lt : ‖r₁‖ < 1 := by simpa [hr₂_norm] using hprod_lt
    refine ⟨r₂, r₁, ?_, fun r ↦ by rw [hfac r]; ring, hr₂_norm, hr₁_norm, hr₁_lt⟩
    intro heq
    rw [heq] at hr₂_norm
    linarith

/-! ### 3. Homogeneous Two-Step Complex Linear Recurrences -/

/-- The **companion state map** `p ↦ (α * p.1 + β * p.2, p.1)` on `ℂ × ℂ` advancing the homogeneous
two-step linear recurrence `z_{k+2} = α * z_{k+1} + β * z_k` by one step. -/
def twoStepState (α β : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (α * p.1 + β * p.2, p.1)

/-- Definitional equality for `Complex.twoStepState`. -/
theorem twoStepState_def (α β : ℂ) :
    twoStepState α β = fun p ↦ (α * p.1 + β * p.2, p.1) := rfl

/-- Pointwise evaluation of `Complex.twoStepState`. -/
@[simp, grind =]
theorem twoStepState_apply (α β : ℂ) (p : ℂ × ℂ) :
    twoStepState α β p = (α * p.1 + β * p.2, p.1) := rfl

/-- The **homogeneous two-step complex linear recurrence** sequence `k ↦ z_k` generated from initial
pair `(z₀, w₀) : ℂ × ℂ` by iterating `Complex.twoStepState α β`. -/
def twoStepRec (α β z₀ w₀ : ℂ) (k : ℕ) : ℂ :=
  ((twoStepState α β)^[k] (z₀, w₀)).1

/-- Definitional equality for `Complex.twoStepRec`. -/
theorem twoStepRec_def (α β z₀ w₀ : ℂ) (k : ℕ) :
    twoStepRec α β z₀ w₀ k = ((twoStepState α β)^[k] (z₀, w₀)).1 := rfl

/-- At `k = 0`, `twoStepRec α β z₀ w₀ 0 = z₀`. -/
@[simp, grind =]
theorem twoStepRec_zero (α β z₀ w₀ : ℂ) :
    twoStepRec α β z₀ w₀ 0 = z₀ := rfl

/-- At `k = 1`, `twoStepRec α β z₀ w₀ 1 = α * z₀ + β * w₀`. -/
@[simp, grind =]
theorem twoStepRec_one (α β z₀ w₀ : ℂ) :
    twoStepRec α β z₀ w₀ 1 = α * z₀ + β * w₀ := rfl

/-- The `(k + 1)`-th state iterate of `Complex.twoStepState` stores consecutive recurrence values
`(z_{k+1}, z_k)`. -/
theorem twoStepState_iterate_succ (α β z₀ w₀ : ℂ) (k : ℕ) :
    (twoStepState α β)^[k + 1] (z₀, w₀) =
      (twoStepRec α β z₀ w₀ (k + 1), twoStepRec α β z₀ w₀ k) := by
  ext
  · rw [twoStepRec_def]
  · rw [Function.iterate_succ_apply', twoStepState_apply, twoStepRec_def]
    rfl

/-- Two-step recurrence relation `z_{k+2} = α * z_{k+1} + β * z_k` for `Complex.twoStepRec`. -/
@[simp, grind =]
theorem twoStepRec_add_two (α β z₀ w₀ : ℂ) (k : ℕ) :
    twoStepRec α β z₀ w₀ (k + 2) =
      α * twoStepRec α β z₀ w₀ (k + 1) + β * twoStepRec α β z₀ w₀ k := by
  change ((twoStepState α β)^[(k + 1) + 1] (z₀, w₀)).1 = _
  rw [Function.iterate_succ_apply', twoStepState_iterate_succ, twoStepState_apply]

/-- **Binet's formula** for `Complex.twoStepRec` when the characteristic polynomial
`r ^ 2 - α * r - β` has distinct roots `r₁ ≠ r₂` (`α = r₁ + r₂`, `β = -(r₁ * r₂)`). -/
theorem twoStepRec_eq_binet {α β r₁ r₂ : ℂ} (hne : r₁ ≠ r₂) (hα : α = r₁ + r₂)
    (hβ : β = -(r₁ * r₂)) (z₀ w₀ : ℂ) (k : ℕ) :
    twoStepRec α β z₀ w₀ k =
      ((r₁ * z₀ + β * w₀) / (r₁ - r₂)) * r₁ ^ k -
        ((r₂ * z₀ + β * w₀) / (r₁ - r₂)) * r₂ ^ k := by
  have hsub : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [twoStepRec_zero, pow_zero, pow_zero, mul_one, mul_one]
    field_simp [hsub]
    ring
  | one =>
    rw [twoStepRec_one, pow_one, pow_one, hα]
    field_simp [hsub]
    ring
  | more n ih0 ih1 =>
    rw [twoStepRec_add_two, ih0, ih1, hα, hβ]
    field_simp [hsub]
    ring

/-- **Repeated-root formula** for `Complex.twoStepRec` when the characteristic polynomial
`r ^ 2 - α * r - β` has a double root `r` (`α = 2 * r`, `β = -(r ^ 2)`), valid unconditionally for
all `r : ℂ` (including `r = 0`) at index `k + 1`. -/
theorem twoStepRec_eq_repeated {α β r : ℂ} (hα : α = 2 * r) (hβ : β = -(r ^ 2))
    (z₀ w₀ : ℂ) (k : ℕ) :
    twoStepRec α β z₀ w₀ (k + 1) =
      z₀ * r ^ (k + 1) + ((k + 1 : ℕ) : ℂ) * (r * z₀ + β * w₀) * r ^ k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [zero_add, twoStepRec_one, hα]
    push_cast
    ring
  | one =>
    rw [twoStepRec_add_two, twoStepRec_one, twoStepRec_zero, hα, hβ]
    push_cast
    ring
  | more n ih0 ih1 =>
    change twoStepRec α β z₀ w₀ ((n + 1) + 2) = _
    rw [twoStepRec_add_two, ih0, ih1, hα, hβ]
    push_cast
    ring

private lemma tendsto_natCast_mul_pow_zero {r : ℂ} (hr : ‖r‖ < 1) :
    Tendsto (fun k : ℕ ↦ (k : ℂ) * r ^ k) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hreal : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖r‖ ^ k) atTop (𝓝 0) := by
    simpa only [pow_one] using
      tendsto_pow_const_mul_const_pow_of_lt_one 1 (norm_nonneg r) hr
  refine hreal.congr fun k ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast]

/-- **Universal convergence of subcritical two-step recurrences**: if every complex root `r` of
`r ^ 2 - α * r - β = 0` satisfies `‖r‖ < 1`, then `twoStepRec α β z₀ w₀` converges to `0` for all
initial pairs `(z₀, w₀) : ℂ × ℂ`. -/
theorem tendsto_twoStepRec_zero_of_forall_norm_lt_one {α β : ℂ}
    (hroots : ∀ r : ℂ, r ^ 2 - α * r - β = 0 → ‖r‖ < 1) (z₀ w₀ : ℂ) :
    Tendsto (twoStepRec α β z₀ w₀) atTop (𝓝 0) := by
  obtain ⟨r₁, r₂, hfac, hp₁, hp₀⟩ := exists_quadratic_roots one_ne_zero (-α) (-β)
  have hchar (r : ℂ) : r ^ 2 - α * r - β = (r - r₁) * (r - r₂) := by
    have h1 := hfac r
    linear_combination h1
  have hα : α = r₁ + r₂ := by linear_combination -hp₁
  have hβ : β = -(r₁ * r₂) := by linear_combination -hp₀
  have hr₁ : ‖r₁‖ < 1 := hroots r₁ (by rw [hchar r₁]; simp)
  have hr₂ : ‖r₂‖ < 1 := hroots r₂ (by rw [hchar r₂]; simp)
  by_cases hne : r₁ = r₂
  · subst hne
    have hα2 : α = 2 * r₁ := by rw [hα]; ring
    have hβ2 : β = -(r₁ ^ 2) := by rw [hβ]; ring
    rw [← tendsto_add_atTop_iff_nat 1]
    have ht1 : Tendsto (fun k : ℕ ↦ z₀ * r₁ ^ (k + 1)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr₁).comp (tendsto_add_atTop_nat 1)).const_mul
          z₀
    have ht2 :
        Tendsto (fun k : ℕ ↦ (r₁ * z₀ + β * w₀) * (((k + 1 : ℕ) : ℂ) * r₁ ^ k)) atTop (𝓝 0) := by
      have hkp1 :
          Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * r₁ ^ k) atTop (𝓝 0) := by
        have hk : Tendsto (fun k : ℕ ↦ (k : ℂ) * r₁ ^ k) atTop (𝓝 0) :=
          tendsto_natCast_mul_pow_zero hr₁
        have h1 : Tendsto (fun k : ℕ ↦ r₁ ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr₁
        simpa only [add_zero] using (hk.add h1).congr fun k ↦ by push_cast; ring
      simpa only [mul_zero] using hkp1.const_mul (r₁ * z₀ + β * w₀)
    have hsum :
        Tendsto
          (fun k : ℕ ↦
            z₀ * r₁ ^ (k + 1) +
              (r₁ * z₀ + β * w₀) * (((k + 1 : ℕ) : ℂ) * r₁ ^ k))
          atTop (𝓝 0) := by
      simpa only [add_zero] using ht1.add ht2
    exact hsum.congr fun k ↦ by
      rw [twoStepRec_eq_repeated hα2 hβ2 z₀ w₀ k]
      ring
  · have ht1 :
        Tendsto (fun k : ℕ ↦ ((r₁ * z₀ + β * w₀) / (r₁ - r₂)) * r₁ ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr₁).const_mul
          ((r₁ * z₀ + β * w₀) / (r₁ - r₂))
    have ht2 :
        Tendsto (fun k : ℕ ↦ ((r₂ * z₀ + β * w₀) / (r₁ - r₂)) * r₂ ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr₂).const_mul
          ((r₂ * z₀ + β * w₀) / (r₁ - r₂))
    have hsub :
        Tendsto
          (fun k : ℕ ↦
            ((r₁ * z₀ + β * w₀) / (r₁ - r₂)) * r₁ ^ k -
              ((r₂ * z₀ + β * w₀) / (r₁ - r₂)) * r₂ ^ k)
          atTop (𝓝 0) := by
      simpa only [sub_zero] using ht1.sub ht2
    exact hsub.congr fun k ↦ (twoStepRec_eq_binet hne hα hβ z₀ w₀ k).symm

/-- **Schur–Cohn convergence criterion for two-step complex linear recurrences**: if `p₂ ≠ 0`,
`‖p₀‖ < ‖p₂‖`, and `0 < schurCohnBezoutian p₂ p₁ p₀`, then every trajectory of
`p₂ * z_{k+2} + p₁ * z_{k+1} + p₀ * z_k = 0` (`α = -p₁ / p₂`, `β = -p₀ / p₂`) converges to `0`. -/
theorem tendsto_twoStepRec_zero_of_schurCohn {p₂ p₁ p₀ : ℂ} (hp₂ : p₂ ≠ 0) (h02 : ‖p₀‖ < ‖p₂‖)
    (hsc : 0 < schurCohnBezoutian p₂ p₁ p₀) (z₀ w₀ : ℂ) :
    Tendsto (twoStepRec (-p₁ / p₂) (-p₀ / p₂) z₀ w₀) atTop (𝓝 0) := by
  have hall := (forall_norm_lt_one_quadratic_iff hp₂).mpr ⟨h02, hsc⟩
  refine tendsto_twoStepRec_zero_of_forall_norm_lt_one (fun r hr ↦ hall r ?_) z₀ w₀
  have hmul := congrArg (p₂ * ·) hr
  simp only [mul_zero] at hmul
  field_simp [hp₂] at hmul
  linear_combination hmul

/-- **Semisimple `r₁ = 1` convergence for two-step recurrences**: if `‖r₂‖ < 1`, then for every
initial pair `(z₀, w₀) : ℂ × ℂ`, `twoStepRec (1 + r₂) (-r₂) z₀ w₀` converges to
`(z₀ - r₂ * w₀) / (1 - r₂)`. -/
theorem tendsto_twoStepRec_of_one_and_norm_lt_one {r₂ : ℂ} (hr₂ : ‖r₂‖ < 1) (z₀ w₀ : ℂ) :
    Tendsto (twoStepRec (1 + r₂) (-r₂) z₀ w₀) atTop (𝓝 ((z₀ - r₂ * w₀) / (1 - r₂))) := by
  have hne : (1 : ℂ) ≠ r₂ := by
    intro heq
    rw [← heq, norm_one] at hr₂
    exact lt_irrefl 1 hr₂
  have ht2 :
      Tendsto (fun k : ℕ ↦ ((r₂ * z₀ + -r₂ * w₀) / (1 - r₂)) * r₂ ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr₂).const_mul
        ((r₂ * z₀ + -r₂ * w₀) / (1 - r₂))
  have hlim :
      Tendsto
        (fun k : ℕ ↦
          ((1 * z₀ + -r₂ * w₀) / (1 - r₂)) * (1 : ℂ) ^ k -
            ((r₂ * z₀ + -r₂ * w₀) / (1 - r₂)) * r₂ ^ k)
        atTop (𝓝 ((z₀ - r₂ * w₀) / (1 - r₂))) := by
    have hconst :
        Tendsto
          (fun _ : ℕ ↦ (z₀ - r₂ * w₀) / (1 - r₂))
          atTop (𝓝 ((z₀ - r₂ * w₀) / (1 - r₂))) := tendsto_const_nhds
    simpa only [sub_zero] using (hconst.sub ht2).congr fun k ↦ by ring
  exact hlim.congr fun k ↦
    (twoStepRec_eq_binet hne rfl (by ring) z₀ w₀ k).symm

/-! ### 4. Generic Initial-Data Locus, Unit-Circle Oscillation, and Saddle Divergence -/

/-- The **generic initial-data locus** `{p : ℂ × ℂ | p.1 ≠ r₂ * p.2}` where the leading `r₁`-mode
of Binet's formula is excited (`z₀ ≠ r₂ * w₀`). -/
def genericTwoStepSet (r₂ : ℂ) : Set (ℂ × ℂ) :=
  {p | p.1 ≠ r₂ * p.2}

/-- Definitional equality for `Complex.genericTwoStepSet`. -/
theorem genericTwoStepSet_def (r₂ : ℂ) :
    genericTwoStepSet r₂ = {p | p.1 ≠ r₂ * p.2} := rfl

/-- Membership in `Complex.genericTwoStepSet r₂` holds if and only if `p.1 ≠ r₂ * p.2`. -/
@[simp, grind =]
theorem mem_genericTwoStepSet_iff {r₂ : ℂ} {p : ℂ × ℂ} :
    p ∈ genericTwoStepSet r₂ ↔ p.1 ≠ r₂ * p.2 := Iff.rfl

/-- `Complex.genericTwoStepSet r₂` is an open subset of `ℂ × ℂ`. -/
theorem isOpen_genericTwoStepSet (r₂ : ℂ) : IsOpen (genericTwoStepSet r₂) :=
  isOpen_ne_fun continuous_fst (continuous_const.mul continuous_snd)

/-- `Complex.genericTwoStepSet r₂` is dense in `ℂ × ℂ`. -/
theorem dense_genericTwoStepSet (r₂ : ℂ) : Dense (genericTwoStepSet r₂) := by
  rw [Metric.dense_iff]
  intro p ε hε
  by_cases hp : p.1 ≠ r₂ * p.2
  · exact ⟨p, Metric.mem_ball_self hε, hp⟩
  · push Not at hp
    let δ : ℂ := ((ε / 2 : ℝ) : ℂ)
    have hδ_ne : δ ≠ 0 := by
      dsimp [δ]
      exact Complex.ofReal_ne_zero.mpr (half_pos hε).ne'
    refine ⟨(p.1 + δ, p.2), ?_, ?_⟩
    · rw [Metric.mem_ball, Prod.dist_eq]
      have hd1 : dist (p.1 + δ) p.1 < ε := by
        rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hε)]
        linarith
      exact max_lt hd1 (by simpa only [dist_self] using hε)
    · rw [mem_genericTwoStepSet_iff]
      dsimp
      rw [hp]
      intro heq
      exact hδ_ne (add_left_cancel (heq.trans (add_zero _).symm))

/-- Every initial pair `(z₀, 0)` with `z₀ ≠ 0` lies in `Complex.genericTwoStepSet r₂`. -/
theorem mem_genericTwoStepSet_zero_right {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (r₂ : ℂ) :
    (z₀, 0) ∈ genericTwoStepSet r₂ := by
  simpa [mem_genericTwoStepSet_iff] using hz₀

/-- Every diagonal initial pair `(z₀, z₀)` with `z₀ ≠ 0` lies in `Complex.genericTwoStepSet r₂`
whenever `r₂ ≠ 1`. -/
theorem mem_genericTwoStepSet_diag {z₀ r₂ : ℂ} (hz₀ : z₀ ≠ 0) (hr₂ : r₂ ≠ 1) :
    (z₀, z₀) ∈ genericTwoStepSet r₂ := by
  rw [mem_genericTwoStepSet_iff]
  dsimp
  intro heq
  have hzero : (1 - r₂) * z₀ = 0 := by linear_combination heq
  exact (sub_ne_zero.mpr hr₂.symm) ((mul_eq_zero.mp hzero).resolve_right hz₀)

private lemma binet_lead_coeff_ne_zero {β r₁ r₂ : ℂ} {p : ℂ × ℂ} (hr₁ : r₁ ≠ 0)
    (hne : r₁ ≠ r₂) (hβ : β = -(r₁ * r₂)) (hp : p ∈ genericTwoStepSet r₂) :
    (r₁ * p.1 + β * p.2) / (r₁ - r₂) ≠ 0 := by
  have hnum : r₁ * p.1 + β * p.2 = r₁ * (p.1 - r₂ * p.2) := by
    rw [hβ]
    ring
  rw [hnum]
  exact div_ne_zero (mul_ne_zero hr₁ (sub_ne_zero.mpr hp)) (sub_ne_zero.mpr hne)

/-- **Unit-circle non-convergence on the generic initial-data locus**: if `‖r₁‖ = 1`, `r₁ ≠ 1`,
`‖r₂‖ < 1`, `α = r₁ + r₂`, and `β = -(r₁ * r₂)`, then for every `p ∈ genericTwoStepSet r₂`, the
trajectory `twoStepRec α β p.1 p.2` fails to converge to any `w : ℂ`. -/
theorem not_exists_tendsto_twoStepRec_of_unitCircle {α β r₁ r₂ : ℂ} {p : ℂ × ℂ}
    (hr₁ : ‖r₁‖ = 1) (hr₁_ne : r₁ ≠ 1) (hr₂ : ‖r₂‖ < 1) (hα : α = r₁ + r₂)
    (hβ : β = -(r₁ * r₂)) (hp : p ∈ genericTwoStepSet r₂) :
    ¬ ∃ w : ℂ, Tendsto (twoStepRec α β p.1 p.2) atTop (𝓝 w) := by
  rintro ⟨w, hw⟩
  have hne : r₁ ≠ r₂ := by
    intro heq
    rw [heq] at hr₁
    linarith
  have hr₁_nz : r₁ ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hr₁
    norm_num at hr₁
  let c₁ : ℂ := (r₁ * p.1 + β * p.2) / (r₁ - r₂)
  let c₂ : ℂ := (r₂ * p.1 + β * p.2) / (r₁ - r₂)
  have hc₁ : c₁ ≠ 0 := binet_lead_coeff_ne_zero hr₁_nz hne hβ hp
  have ht2 : Tendsto (fun k : ℕ ↦ c₂ * r₂ ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr₂).const_mul c₂
  have hc₁_pow : Tendsto (fun k : ℕ ↦ c₁ * r₁ ^ k) atTop (𝓝 w) := by
    have hadd : Tendsto (fun k : ℕ ↦ twoStepRec α β p.1 p.2 k + c₂ * r₂ ^ k) atTop (𝓝 w) := by
      simpa only [add_zero] using hw.add ht2
    refine hadd.congr fun k ↦ ?_
    rw [twoStepRec_eq_binet hne hα hβ p.1 p.2 k]
    dsimp [c₁, c₂]
    ring
  have hr₁_pow : Tendsto (fun k : ℕ ↦ r₁ ^ k) atTop (𝓝 (w / c₁)) := by
    have hmul := hc₁_pow.const_mul c₁⁻¹
    refine (hmul.congr fun k ↦ inv_mul_cancel_left₀ hc₁ (r₁ ^ k)).trans ?_
    rw [div_eq_inv_mul]
  have hshift : Tendsto (fun k : ℕ ↦ r₁ ^ (k + 1)) atTop (𝓝 (w / c₁)) :=
    hr₁_pow.comp (tendsto_add_atTop_nat 1)
  have hmul_r₁ : Tendsto (fun k : ℕ ↦ r₁ ^ (k + 1)) atTop (𝓝 (r₁ * (w / c₁))) :=
    (hr₁_pow.const_mul r₁).congr fun k ↦ (pow_succ' r₁ k).symm
  have heq_lim : r₁ * (w / c₁) = w / c₁ := tendsto_nhds_unique hmul_r₁ hshift
  have hdiv_zero : w / c₁ = 0 := by
    have hsub_zero : (r₁ - 1) * (w / c₁) = 0 := by linear_combination heq_lim
    exact (mul_eq_zero.mp hsub_zero).resolve_left (sub_ne_zero.mpr hr₁_ne)
  have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖r₁ ^ k‖) atTop (𝓝 ‖w / c₁‖) := hr₁_pow.norm
  have hnorm_one : Tendsto (fun k : ℕ ↦ ‖r₁ ^ k‖) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun k ↦ ?_
    rw [norm_pow, hr₁, one_pow]
  have h10 : (1 : ℝ) = ‖w / c₁‖ := tendsto_nhds_unique hnorm_one hnorm_lim
  rw [hdiv_zero, norm_zero] at h10
  norm_num at h10

/-- In the unit-circle boundary regime with `‖r₁‖ = 1`, `r₁ ≠ 1`, and `‖r₂‖ < 1`, no trajectory
starting in `Complex.genericTwoStepSet r₂` converges to `0`. -/
theorem not_tendsto_twoStepRec_zero_of_unitCircle {α β r₁ r₂ : ℂ} {p : ℂ × ℂ}
    (hr₁ : ‖r₁‖ = 1) (hr₁_ne : r₁ ≠ 1) (hr₂ : ‖r₂‖ < 1) (hα : α = r₁ + r₂)
    (hβ : β = -(r₁ * r₂)) (hp : p ∈ genericTwoStepSet r₂) :
    ¬ Tendsto (twoStepRec α β p.1 p.2) atTop (𝓝 0) :=
  fun h0 ↦ not_exists_tendsto_twoStepRec_of_unitCircle hr₁ hr₁_ne hr₂ hα hβ hp ⟨0, h0⟩

/-- **Supercritical geometric norm lower bound**: in the saddle regime `1 < ‖r₁‖` and `‖r₂‖ < 1`
(`α = r₁ + r₂`, `β = -(r₁ * r₂)`), every trajectory starting in `Complex.genericTwoStepSet r₂`
satisfies `c * ‖r₁‖ ^ k ≤ ‖twoStepRec α β p.1 p.2 k‖` for some `c > 0` and all sufficiently large
`k`. -/
theorem exists_geom_lower_bound_twoStepRec_of_saddle {α β r₁ r₂ : ℂ} {p : ℂ × ℂ}
    (hr₁ : 1 < ‖r₁‖) (hr₂ : ‖r₂‖ < 1) (hα : α = r₁ + r₂) (hβ : β = -(r₁ * r₂))
    (hp : p ∈ genericTwoStepSet r₂) :
    ∃ c > 0, ∃ N : ℕ, ∀ k ≥ N, c * ‖r₁‖ ^ k ≤ ‖twoStepRec α β p.1 p.2 k‖ := by
  have hne : r₁ ≠ r₂ := by
    intro heq
    rw [heq] at hr₁
    linarith
  have hr₁_nz : r₁ ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hr₁
    linarith
  let c₁ : ℂ := (r₁ * p.1 + β * p.2) / (r₁ - r₂)
  let c₂ : ℂ := (r₂ * p.1 + β * p.2) / (r₁ - r₂)
  have hc₁_pos : 0 < ‖c₁‖ := norm_pos_iff.mpr (binet_lead_coeff_ne_zero hr₁_nz hne hβ hp)
  have ht2 : Tendsto (fun k : ℕ ↦ ‖c₂ * r₂ ^ k‖) atTop (𝓝 0) := by
    rw [← tendsto_zero_iff_norm_tendsto_zero]
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr₂).const_mul c₂
  have hev : ∀ᶠ k : ℕ in atTop, ‖c₂ * r₂ ^ k‖ < ‖c₁‖ / 2 :=
    ht2.eventually (gt_mem_nhds (half_pos hc₁_pos))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨‖c₁‖ / 2, half_pos hc₁_pos, N, fun k hk ↦ ?_⟩
  have h1k : (1 : ℝ) ≤ ‖r₁‖ ^ k := one_le_pow₀ (le_of_lt hr₁)
  have hsmall : ‖c₂ * r₂ ^ k‖ ≤ (‖c₁‖ / 2) * ‖r₁‖ ^ k :=
    le_trans (le_of_lt (hN k hk)) (le_mul_of_one_le_right (le_of_lt (half_pos hc₁_pos)) h1k)
  have hrev : ‖c₁‖ * ‖r₁‖ ^ k - ‖c₂ * r₂ ^ k‖ ≤ ‖twoStepRec α β p.1 p.2 k‖ := by
    rw [twoStepRec_eq_binet hne hα hβ p.1 p.2 k]
    have htri := norm_sub_norm_le (c₁ * r₁ ^ k) (c₂ * r₂ ^ k)
    simpa only [c₁, c₂, norm_mul, norm_pow] using htri
  linarith

/-- **Supercritical norm divergence to `+∞`**: in the saddle regime `1 < ‖r₁‖` and `‖r₂‖ < 1`
(`α = r₁ + r₂`, `β = -(r₁ * r₂)`), for every `p ∈ genericTwoStepSet r₂` the norms
`‖twoStepRec α β p.1 p.2 k‖` tend to `atTop`. -/
theorem tendsto_norm_twoStepRec_atTop_of_saddle {α β r₁ r₂ : ℂ} {p : ℂ × ℂ}
    (hr₁ : 1 < ‖r₁‖) (hr₂ : ‖r₂‖ < 1) (hα : α = r₁ + r₂) (hβ : β = -(r₁ * r₂))
    (hp : p ∈ genericTwoStepSet r₂) :
    Tendsto (fun k : ℕ ↦ ‖twoStepRec α β p.1 p.2 k‖) atTop atTop := by
  obtain ⟨c, hc, N, hN⟩ := exists_geom_lower_bound_twoStepRec_of_saddle hr₁ hr₂ hα hβ hp
  have hpow : Tendsto (fun k : ℕ ↦ c * ‖r₁‖ ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr₁).const_mul_atTop hc
  refine tendsto_atTop_mono' atTop ?_ hpow
  exact Filter.eventually_atTop.mpr ⟨N, hN⟩

/-- In the saddle regime `1 < ‖r₁‖` and `‖r₂‖ < 1`, no trajectory starting in
`Complex.genericTwoStepSet r₂` converges to any finite limit `w : ℂ`. -/
theorem not_exists_tendsto_twoStepRec_of_saddle {α β r₁ r₂ : ℂ} {p : ℂ × ℂ}
    (hr₁ : 1 < ‖r₁‖) (hr₂ : ‖r₂‖ < 1) (hα : α = r₁ + r₂) (hβ : β = -(r₁ * r₂))
    (hp : p ∈ genericTwoStepSet r₂) :
    ¬ ∃ w : ℂ, Tendsto (twoStepRec α β p.1 p.2) atTop (𝓝 w) := by
  rintro ⟨w, hw⟩
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_norm_twoStepRec_atTop_of_saddle hr₁ hr₂ hα hβ hp) _ hw.norm

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

/-- **Non-real complex quadratic benchmarks (`p₂ = 1 + Complex.I`)**: explicit non-real complex
quadratics realizing all three Schur–Cohn regimes and their associated two-step recurrence
asymptotics:
1. *Schur-stable*: `p₂ = 1 + I`, `p₁ = -I`, `p₀ = (-1 + I) / 4` (`Δ_SC = 153 / 64 > 0`, universal
   convergence to `0`).
2. *Unit-circle boundary*: `p₂ = 1 + I`, `p₁ = 1 / 2 - (3 / 2) * I`, `p₀ = (-1 + I) / 2`
   (`‖p₀‖ < ‖p₂‖`, `Δ_SC = 0`, non-convergent trajectory from `(1, 0)`).
3. *Saddle-unstable*: `p₂ = 1 + I`, `p₁ = 7 / 4 - (9 / 4) * I`, `p₀ = (-1 + I) / 2`
   (`‖p₀‖ < ‖p₂‖` yet `Δ_SC = -225 / 16 < 0`, geometric divergence from `(1, 0)`). -/
theorem exists_nonreal_quadratic_schurCohn_witnesses :
    let p₂ : ℂ := 1 + Complex.I
    p₂.im ≠ 0 ∧
    (let p₁ : ℂ := -Complex.I
      let p₀ : ℂ := (-1 + Complex.I) / 4
      ‖p₀‖ < ‖p₂‖ ∧ schurCohnBezoutian p₂ p₁ p₀ = 153 / 64 ∧
      (∀ r : ℂ, p₂ * r ^ 2 + p₁ * r + p₀ = 0 → ‖r‖ < 1) ∧
      (∀ z₀ w₀ : ℂ, Tendsto (twoStepRec (-p₁ / p₂) (-p₀ / p₂) z₀ w₀) atTop (𝓝 0))) ∧
    (let p₁ : ℂ := 1 / 2 - (3 / 2 : ℂ) * Complex.I
      let p₀ : ℂ := (-1 + Complex.I) / 2
      ‖p₀‖ < ‖p₂‖ ∧ schurCohnBezoutian p₂ p₁ p₀ = 0 ∧
      ¬ ∃ w : ℂ, Tendsto (twoStepRec (-p₁ / p₂) (-p₀ / p₂) 1 0) atTop (𝓝 w)) ∧
    (let p₁ : ℂ := 7 / 4 - (9 / 4 : ℂ) * Complex.I
      let p₀ : ℂ := (-1 + Complex.I) / 2
      ‖p₀‖ < ‖p₂‖ ∧ schurCohnBezoutian p₂ p₁ p₀ = -225 / 16 ∧
      Tendsto (fun k : ℕ ↦ ‖twoStepRec (-p₁ / p₂) (-p₀ / p₂) 1 0 k‖) atTop atTop) := by
  dsimp only
  set p₂ : ℂ := 1 + Complex.I
  have hp₂_im : p₂.im ≠ 0 := by simp [p₂]
  have hp₂_ne : p₂ ≠ 0 := by
    intro h0
    exact hp₂_im (by simp [h0])
  have hp₂_norm_sq : ‖p₂‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [p₂, add_re, one_re, I_re, add_im, one_im, I_im]
    norm_num
  refine ⟨hp₂_im, ?_, ?_, ?_⟩
  · set p₁ : ℂ := -Complex.I
    set p₀ : ℂ := (-1 + Complex.I) / 4
    have hp₁_v : p₁ = -p₂ * (Complex.I / 2 + 1 / 2) := by
      dsimp [p₂, p₁]
      linear_combination Complex.I_sq / 2
    have hp₀_v : p₀ = p₂ * ((Complex.I / 2) * (1 / 2)) := by
      dsimp [p₂, p₀]
      linear_combination -(Complex.I_sq) / 4
    have h02 : ‖p₀‖ < ‖p₂‖ := by
      have hsq : ‖p₀‖ ^ 2 < ‖p₂‖ ^ 2 := by
        rw [hp₂_norm_sq, Complex.sq_norm, Complex.normSq_apply]
        simp only [p₀, div_ofNat_re, add_re, neg_re, one_re, I_re, div_ofNat_im, add_im, neg_im,
          one_im, I_im]
        norm_num
      exact (sq_lt_sq₀ (norm_nonneg p₀) (norm_nonneg p₂)).mp hsq
    have hsc : schurCohnBezoutian p₂ p₁ p₀ = 153 / 64 := by
      rw [hp₁_v, hp₀_v, schurCohnBezoutian_vieta]
      have hp4 : ‖p₂‖ ^ 4 = (‖p₂‖ ^ 2) ^ 2 := by ring
      rw [hp4, hp₂_norm_sq]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
        sub_re, one_re, mul_re, div_ofNat_re, I_re, conj_re, div_ofNat_im, I_im, conj_im,
        sub_im, one_im, mul_im]
      norm_num
    have hsc_pos : 0 < schurCohnBezoutian p₂ p₁ p₀ := by rw [hsc]; norm_num
    exact ⟨h02, hsc, (forall_norm_lt_one_quadratic_iff hp₂_ne).mpr ⟨h02, hsc_pos⟩,
      tendsto_twoStepRec_zero_of_schurCohn hp₂_ne h02 hsc_pos⟩
  · set p₁ : ℂ := 1 / 2 - (3 / 2 : ℂ) * Complex.I
    set p₀ : ℂ := (-1 + Complex.I) / 2
    have hp₁_v : p₁ = -p₂ * (Complex.I + 1 / 2) := by
      dsimp [p₂, p₁]
      linear_combination Complex.I_sq
    have hp₀_v : p₀ = p₂ * (Complex.I * (1 / 2)) := by
      dsimp [p₂, p₀]
      linear_combination -(Complex.I_sq) / 2
    have h02 : ‖p₀‖ < ‖p₂‖ := by
      have hsq : ‖p₀‖ ^ 2 < ‖p₂‖ ^ 2 := by
        rw [hp₂_norm_sq, Complex.sq_norm, Complex.normSq_apply]
        simp only [p₀, div_ofNat_re, add_re, neg_re, one_re, I_re, div_ofNat_im, add_im, neg_im,
          one_im, I_im]
        norm_num
      exact (sq_lt_sq₀ (norm_nonneg p₀) (norm_nonneg p₂)).mp hsq
    have hsc : schurCohnBezoutian p₂ p₁ p₀ = 0 := by
      rw [hp₁_v, hp₀_v, schurCohnBezoutian_vieta]
      simp
    have hα : -p₁ / p₂ = Complex.I + 1 / 2 := by
      rw [hp₁_v]
      field_simp [hp₂_ne]
    have hβ : -p₀ / p₂ = -(Complex.I * (1 / 2)) := by
      rw [hp₀_v]
      field_simp [hp₂_ne]
    have hI_ne : Complex.I ≠ 1 := by
      intro heq
      have him := congrArg Complex.im heq
      simp at him
    have hr₂_lt : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
    refine ⟨h02, hsc, ?_⟩
    exact not_exists_tendsto_twoStepRec_of_unitCircle (p := (1, 0)) Complex.norm_I hI_ne hr₂_lt hα
      hβ (mem_genericTwoStepSet_zero_right one_ne_zero (1 / 2))
  · set p₁ : ℂ := 7 / 4 - (9 / 4 : ℂ) * Complex.I
    set p₀ : ℂ := (-1 + Complex.I) / 2
    have hp₁_v : p₁ = -p₂ * (2 * Complex.I + 1 / 4) := by
      dsimp [p₂, p₁]
      linear_combination 2 * Complex.I_sq
    have hp₀_v : p₀ = p₂ * ((2 * Complex.I) * (1 / 4)) := by
      dsimp [p₂, p₀]
      linear_combination -(Complex.I_sq) / 2
    have h02 : ‖p₀‖ < ‖p₂‖ := by
      have hsq : ‖p₀‖ ^ 2 < ‖p₂‖ ^ 2 := by
        rw [hp₂_norm_sq, Complex.sq_norm, Complex.normSq_apply]
        simp only [p₀, div_ofNat_re, add_re, neg_re, one_re, I_re, div_ofNat_im, add_im, neg_im,
          one_im, I_im]
        norm_num
      exact (sq_lt_sq₀ (norm_nonneg p₀) (norm_nonneg p₂)).mp hsq
    have hsc : schurCohnBezoutian p₂ p₁ p₀ = -225 / 16 := by
      rw [hp₁_v, hp₀_v, schurCohnBezoutian_vieta]
      have hp4 : ‖p₂‖ ^ 4 = (‖p₂‖ ^ 2) ^ 2 := by ring
      rw [hp4, hp₂_norm_sq]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
        sub_re, one_re, mul_re, div_ofNat_re, I_re, conj_re, div_ofNat_im, I_im, conj_im,
        sub_im, one_im, mul_im, re_ofNat, im_ofNat]
      norm_num
    have hα : -p₁ / p₂ = 2 * Complex.I + 1 / 4 := by
      rw [hp₁_v]
      field_simp [hp₂_ne]
    have hβ : -p₀ / p₂ = -((2 * Complex.I) * (1 / 4)) := by
      rw [hp₀_v]
      field_simp [hp₂_ne]
    have hr₁_gt : 1 < ‖(2 : ℂ) * Complex.I‖ := by simp
    have hr₂_lt : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
    refine ⟨h02, hsc, ?_⟩
    exact tendsto_norm_twoStepRec_atTop_of_saddle (p := (1, 0)) hr₁_gt hr₂_lt hα hβ
      (mem_genericTwoStepSet_zero_right one_ne_zero (1 / 4))

/-- **Sharpness of `‖p₀‖ < ‖p₂‖` in the complex quadratic Schur–Cohn criterion**: for the exterior
repeated-root quadratic `(r - 2) ^ 2 = 1 * r ^ 2 + (-4) * r + 4`, one has
`schurCohnBezoutian 1 (-4) 4 = 81 > 0`, yet `¬ ‖(4 : ℂ)‖ < ‖(1 : ℂ)‖` and `r = 2` is a root with
`‖(2 : ℂ)‖ ≥ 1`. Hence `0 < schurCohnBezoutian p₂ p₁ p₀` alone does not imply unit-disk
stability. -/
theorem schurCohnBezoutian_sharpness_norm_lt :
    schurCohnBezoutian 1 (-4) 4 = 81 ∧
    0 < schurCohnBezoutian 1 (-4) 4 ∧
    ¬ ‖(4 : ℂ)‖ < ‖(1 : ℂ)‖ ∧
    ¬ ∀ r : ℂ, (1 : ℂ) * r ^ 2 + (-4 : ℂ) * r + (4 : ℂ) = 0 → ‖r‖ < 1 := by
  have hsc : schurCohnBezoutian 1 (-4) 4 = 81 := by
    rw [schurCohnBezoutian_def]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
      sub_re, mul_re, neg_re, one_re, conj_re, re_ofNat,
      sub_im, mul_im, neg_im, one_im, conj_im, im_ofNat]
    norm_num
  refine ⟨hsc, by rw [hsc]; norm_num, by norm_num, ?_⟩
  intro hall
  have hlt := hall 2 (by norm_num)
  norm_num at hlt

end Complex
