/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Foundations of Generalized Circles in `ℂ`

Algebraic parametrization, geometric classification, projective uniqueness, Lebesgue nullness,
Möbius transformations (reciprocal image and translation), and pairwise intersection finiteness
for generalized circles (Euclidean circles and straight lines) in the complex plane `ℂ`.

## Main declarations

- `Complex.genCircleQuad`, `Complex.genCircle`, `Complex.genCircleNeg`, `Complex.genCirclePos`,
  `Complex.IsGeneralizedCircle`.
- `Complex.mem_genCircle_zero_iff`, `Complex.mem_genCircle_zero_iff_exists_add_smul`,
  `Complex.genCircle_zero_eq_affineSubspace`, `Complex.not_isBounded_genCircle_zero`,
  `Complex.genCircleQuad_eq_mul_norm_sq_sub`, `Complex.genCircleCenter`, `Complex.genCircleRadius`,
  `Complex.genCircle_eq_sphere`, `Complex.genCircleNeg_eq_ball_of_pos`,
  `Complex.genCirclePos_eq_ball_of_neg`, `Complex.genCirclePos_eq_compl_closedBall_of_pos`,
  `Complex.genCircleNeg_eq_compl_closedBall_of_neg`, `Complex.isCompact_genCircle_of_ne_zero`,
  `Complex.genCircle_eq_genCircle_iff`, `Complex.IsGeneralizedCircle.isClosed`,
  `Complex.IsGeneralizedCircle.nonempty`, `Complex.IsGeneralizedCircle.volume_eq_zero`,
  `Complex.IsGeneralizedCircle.interior_eq_empty`.
- `Complex.genCircleQuad_inv`, `Complex.image_inv_sdiff_zero_genCircle`,
  `Complex.image_inv_sdiff_zero_genCircle_eq_iff`, `Complex.IsGeneralizedCircle.genCircle_inv`,
  `Complex.genCircle_translate_discriminant`, `Complex.genCircleQuad_add`,
  `Complex.image_sub_genCircle`, `Complex.IsGeneralizedCircle.image_sub`.
- `Complex.IsGeneralizedCircle.finite_inter`.

## References

* Charlene Kalle, Fanni M. Sélley, Jörg M. Thuswaldner, *A finiteness condition for complex
  continued fraction algorithms*, arXiv:2406.18689 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Set

/-! ### Quadratic defining function and generalized circles -/

/-- The quadratic defining function $\Phi_{a,b,c}(z) = a|z|^2 - 2\mathrm{Re}(\bar{b} z) + c$
of a generalized circle in `ℂ`. -/
noncomputable def genCircleQuad (a : ℝ) (b : ℂ) (c : ℝ) (z : ℂ) : ℝ :=
  a * ‖z‖ ^ 2 - 2 * (star b * z).re + c

/-- Definitional formula for `Complex.genCircleQuad`. -/
theorem genCircleQuad_def (a : ℝ) (b : ℂ) (c : ℝ) (z : ℂ) :
    genCircleQuad a b c z = a * ‖z‖ ^ 2 - 2 * (star b * z).re + c := rfl

/-- Coordinate expansion of `Complex.genCircleQuad`. -/
theorem genCircleQuad_apply (a : ℝ) (b : ℂ) (c : ℝ) (z : ℂ) :
    genCircleQuad a b c z =
      a * (z.re ^ 2 + z.im ^ 2) - 2 * (b.re * z.re + b.im * z.im) + c := by
  rw [genCircleQuad_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Complex Hermitian expansion $\Phi_{a,b,c}(z) = a z \bar{z} - \bar{b} z - b \bar{z} + c$. -/
theorem ofReal_genCircleQuad (a : ℝ) (b : ℂ) (c : ℝ) (z : ℂ) :
    (genCircleQuad a b c z : ℂ) =
      (a : ℂ) * z * star z - star b * z - b * star z + c := by
  apply Complex.ext
  · rw [Complex.ofReal_re, genCircleQuad_apply]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  · rw [Complex.ofReal_im]
    simp [Complex.mul_im, Complex.mul_re]
    ring

/-- Projective scaling law $\Phi_{t a, t b, t c}(z) = t\,\Phi_{a, b, c}(z)$ for `t : ℝ`. -/
@[simp, grind =]
theorem genCircleQuad_smul (t a : ℝ) (b : ℂ) (c : ℝ) (z : ℂ) :
    genCircleQuad (t * a) ((t : ℂ) * b) (t * c) z = t * genCircleQuad a b c z := by
  simp only [genCircleQuad_apply, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- Continuity of the quadratic defining function `Complex.genCircleQuad a b c`. -/
theorem continuous_genCircleQuad (a : ℝ) (b : ℂ) (c : ℝ) : Continuous (genCircleQuad a b c) :=
  ((continuous_const.mul (continuous_norm.pow 2)).sub
    (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul continuous_id)))).add
    continuous_const

/-- The generalized circle $M(a, b, c) = \{z \in \mathbb{C} : \Phi_{a,b,c}(z) = 0\}$. -/
def genCircle (a : ℝ) (b : ℂ) (c : ℝ) : Set ℂ :=
  {z : ℂ | genCircleQuad a b c z = 0}

/-- The strict negative half-region $M^-(a, b, c) = \{z \in \mathbb{C} : \Phi_{a,b,c}(z) < 0\}$. -/
def genCircleNeg (a : ℝ) (b : ℂ) (c : ℝ) : Set ℂ :=
  {z : ℂ | genCircleQuad a b c z < 0}

/-- The strict positive half-region $M^+(a, b, c) = \{z \in \mathbb{C} : \Phi_{a,b,c}(z) > 0\}$. -/
def genCirclePos (a : ℝ) (b : ℂ) (c : ℝ) : Set ℂ :=
  {z : ℂ | 0 < genCircleQuad a b c z}

/-- Definitional formula for `Complex.genCircle`. -/
theorem genCircle_def (a : ℝ) (b : ℂ) (c : ℝ) :
    genCircle a b c = {z : ℂ | genCircleQuad a b c z = 0} := rfl

/-- Definitional formula for `Complex.genCircleNeg`. -/
theorem genCircleNeg_def (a : ℝ) (b : ℂ) (c : ℝ) :
    genCircleNeg a b c = {z : ℂ | genCircleQuad a b c z < 0} := rfl

/-- Definitional formula for `Complex.genCirclePos`. -/
theorem genCirclePos_def (a : ℝ) (b : ℂ) (c : ℝ) :
    genCirclePos a b c = {z : ℂ | 0 < genCircleQuad a b c z} := rfl

/-- Membership characterization for `Complex.genCircle`. -/
@[simp, grind =]
theorem mem_genCircle_iff {a : ℝ} {b : ℂ} {c : ℝ} {z : ℂ} :
    z ∈ genCircle a b c ↔ genCircleQuad a b c z = 0 := Iff.rfl

/-- Membership characterization for `Complex.genCircleNeg`. -/
@[simp, grind =]
theorem mem_genCircleNeg_iff {a : ℝ} {b : ℂ} {c : ℝ} {z : ℂ} :
    z ∈ genCircleNeg a b c ↔ genCircleQuad a b c z < 0 := Iff.rfl

/-- Membership characterization for `Complex.genCirclePos`. -/
@[simp, grind =]
theorem mem_genCirclePos_iff {a : ℝ} {b : ℂ} {c : ℝ} {z : ℂ} :
    z ∈ genCirclePos a b c ↔ 0 < genCircleQuad a b c z := Iff.rfl

/-- Rescaling all parameters of `genCircle` by `t ≠ 0` preserves its zero locus. -/
@[simp]
theorem genCircle_smul {t : ℝ} (ht : t ≠ 0) (a : ℝ) (b : ℂ) (c : ℝ) :
    genCircle (t * a) ((t : ℂ) * b) (t * c) = genCircle a b c := by
  ext z; simp [mul_eq_zero, ht]

/-- `genCircle a b c` is closed in `ℂ`. -/
theorem isClosed_genCircle (a : ℝ) (b : ℂ) (c : ℝ) : IsClosed (genCircle a b c) :=
  isClosed_singleton.preimage (continuous_genCircleQuad a b c)

/-- `genCircleNeg a b c` is open in `ℂ`. -/
theorem isOpen_genCircleNeg (a : ℝ) (b : ℂ) (c : ℝ) : IsOpen (genCircleNeg a b c) :=
  isOpen_Iio.preimage (continuous_genCircleQuad a b c)

/-- `genCirclePos a b c` is open in `ℂ`. -/
theorem isOpen_genCirclePos (a : ℝ) (b : ℂ) (c : ℝ) : IsOpen (genCirclePos a b c) :=
  isOpen_Ioi.preimage (continuous_genCircleQuad a b c)

/-- A subset `G : Set ℂ` is a *generalized circle* if `G = genCircle a b c` for some
`a, c : ℝ` and `b : ℂ` with positive discriminant `a * c < ‖b‖ ^ 2`. -/
def IsGeneralizedCircle (G : Set ℂ) : Prop :=
  ∃ (a : ℝ) (b : ℂ) (c : ℝ), a * c < ‖b‖ ^ 2 ∧ G = genCircle a b c

/-- Definitional equality for `Complex.IsGeneralizedCircle`. -/
theorem isGeneralizedCircle_def (G : Set ℂ) :
    IsGeneralizedCircle G =
      ∃ (a : ℝ) (b : ℂ) (c : ℝ), a * c < ‖b‖ ^ 2 ∧ G = genCircle a b c := rfl

/-- Logical characterization of `Complex.IsGeneralizedCircle`. -/
@[simp, grind =]
theorem isGeneralizedCircle_iff {G : Set ℂ} :
    IsGeneralizedCircle G ↔
      ∃ (a : ℝ) (b : ℂ) (c : ℝ), a * c < ‖b‖ ^ 2 ∧ G = genCircle a b c := Iff.rfl

/-- Any parameter triple with `a * c < ‖b‖ ^ 2` defines a generalized circle. -/
theorem isGeneralizedCircle_genCircle {a : ℝ} {b : ℂ} {c : ℝ} (h : a * c < ‖b‖ ^ 2) :
    IsGeneralizedCircle (genCircle a b c) :=
  ⟨a, b, c, h, rfl⟩

/-! ### Geometric classification, projective uniqueness, and Lebesgue measure zero -/

/-- When `a = 0`, `z ∈ genCircle 0 b c` holds iff `(star b * z).re = c / 2`. -/
theorem mem_genCircle_zero_iff {b : ℂ} {c : ℝ} {z : ℂ} :
    z ∈ genCircle 0 b c ↔ (star b * z).re = c / 2 := by
  rw [mem_genCircle_iff, genCircleQuad_def, zero_mul, zero_sub]
  constructor <;> intro h <;> linarith

private lemma star_mul_self (b : ℂ) : star b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  apply Complex.ext
  · rw [Complex.ofReal_re, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · rw [Complex.ofReal_im, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring

private lemma re_star_mul_self (b : ℂ) : (star b * b).re = ‖b‖ ^ 2 := by
  rw [star_mul_self, Complex.ofReal_re]

private lemma line_basePoint_mem {b : ℂ} (hb : b ≠ 0) (c : ℝ) :
    ((c / (2 * ‖b‖ ^ 2)) : ℝ) • b ∈ genCircle 0 b c := by
  have hbn : (0 : ℝ) < ‖b‖ ^ 2 := pow_pos (norm_pos_iff.mpr hb) 2
  rw [mem_genCircle_zero_iff, Complex.real_smul, mul_left_comm, Complex.re_ofReal_mul,
    re_star_mul_self]
  field_simp [hbn.ne']

private lemma re_star_mul_I_mul_self (b : ℂ) : (star b * (Complex.I * b)).re = 0 := by
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_mul_re,
    Complex.I_mul_im]
  ring

/-- Parametric description of a generalized line `genCircle 0 b c` (`b ≠ 0`) through the
base point `(c / (2 * ‖b‖ ^ 2)) • b` with tangent direction `I * b`. -/
theorem mem_genCircle_zero_iff_exists_add_smul {b : ℂ} (hb : b ≠ 0) (c : ℝ) (z : ℂ) :
    z ∈ genCircle 0 b c ↔
      ∃ t : ℝ, z = ((c / (2 * ‖b‖ ^ 2)) : ℝ) • b + t • (Complex.I * b) := by
  let z₀ : ℂ := ((c / (2 * ‖b‖ ^ 2)) : ℝ) • b
  have hb2 : 0 < ‖b‖ ^ 2 := pow_pos (norm_pos_iff.mpr hb) 2
  constructor
  · intro hz
    have horth : (star b * (z - z₀)).re = 0 := by
      rw [mul_sub, Complex.sub_re, mem_genCircle_zero_iff.mp hz,
        mem_genCircle_zero_iff.mp (line_basePoint_mem hb c), sub_self]
    let w : ℂ := star b * (z - z₀)
    have hw : w = ((w.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [horth]; simp
      · simp
    have hmul := congrArg (b * ·) hw
    have hb_mul : b * (starRingEnd ℂ) b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.star_def, mul_comm b]
      exact star_mul_self b
    have hleft : b * w = ((‖b‖ ^ 2 : ℝ) : ℂ) * (z - z₀) := by
      dsimp [w]; rw [← mul_assoc, hb_mul]
    have hright : b * (((w.im : ℝ) : ℂ) * Complex.I) = ((w.im : ℝ) : ℂ) * (Complex.I * b) := by
      ring
    rw [hleft, hright] at hmul
    have hb2C : ((‖b‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb2.ne'
    let t : ℝ := w.im / ‖b‖ ^ 2
    refine ⟨t, ?_⟩
    have hdiv : z - z₀ = t • (Complex.I * b) := by
      rw [Complex.real_smul]
      dsimp [t]
      rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hb2C, mul_comm (z - z₀), hmul]
    exact sub_eq_iff_eq_add'.mp hdiv
  · rintro ⟨t, rfl⟩
    rw [mem_genCircle_zero_iff, mul_add, Complex.add_re,
      mem_genCircle_zero_iff.mp (line_basePoint_mem hb c), Complex.real_smul, mul_left_comm,
      Complex.re_ofReal_mul, re_star_mul_I_mul_self, mul_zero, add_zero]

/-- Every line `genCircle 0 b c` with `b ≠ 0` is a proper real affine subspace of `ℂ`. -/
theorem genCircle_zero_eq_affineSubspace {b : ℂ} (hb : b ≠ 0) (c : ℝ) :
    ∃ S : AffineSubspace ℝ ℂ, S ≠ ⊤ ∧ (S : Set ℂ) = genCircle 0 b c := by
  let S : AffineSubspace ℝ ℂ :=
    { carrier := genCircle 0 b c
      smul_vsub_vadd_mem' := by
        intro t p₁ p₂ p₃ hp₁ hp₂ hp₃
        rw [mem_genCircle_zero_iff] at hp₁ hp₂ hp₃ ⊢
        change (star b * (t • (p₁ - p₂) + p₃)).re = c / 2
        rw [Complex.real_smul,
          show star b * ((t : ℂ) * (p₁ - p₂) + p₃) =
            (t : ℂ) * (star b * p₁ - star b * p₂) + star b * p₃ by ring,
          Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, hp₁, hp₂, hp₃]
        ring }
  refine ⟨S, ?_, rfl⟩
  intro htop
  let z₀ : ℂ := ((c / (2 * ‖b‖ ^ 2)) : ℝ) • b
  have hmem : z₀ + b ∈ (⊤ : AffineSubspace ℝ ℂ) := AffineSubspace.mem_top ℝ ℂ (z₀ + b)
  rw [← htop] at hmem
  change z₀ + b ∈ genCircle 0 b c at hmem
  have hz₀ := mem_genCircle_zero_iff.mp (line_basePoint_mem hb c)
  rw [mem_genCircle_zero_iff, mul_add, Complex.add_re, hz₀] at hmem
  have hbn : (0 : ℝ) < ‖b‖ ^ 2 := pow_pos (norm_pos_iff.mpr hb) 2
  linarith [hmem, re_star_mul_self b, hbn]

/-- Every line `genCircle 0 b c` with `0 < ‖b‖ ^ 2` is unbounded in `ℂ`. -/
theorem not_isBounded_genCircle_zero {b : ℂ} (hb : 0 < ‖b‖ ^ 2) (c : ℝ) :
    ¬ Bornology.IsBounded (genCircle 0 b c) := by
  have hbne : b ≠ 0 := norm_pos_iff.mp (by nlinarith [norm_nonneg b])
  intro hbdd
  rcases hbdd.subset_closedBall (0 : ℂ) with ⟨R, hR⟩
  let z₀ : ℂ := ((c / (2 * ‖b‖ ^ 2)) : ℝ) • b
  let t : ℝ := (max R 0 + ‖z₀‖ + 1) / ‖b‖
  have hz_mem : z₀ + (t : ℝ) • (Complex.I * b) ∈ genCircle 0 b c :=
    (mem_genCircle_zero_iff_exists_add_smul hbne c _).mpr ⟨t, rfl⟩
  have hle := hR hz_mem
  rw [Metric.mem_closedBall, dist_zero_right] at hle
  have hnorm_tib : ‖(t : ℝ) • (Complex.I * b)‖ = max R 0 + ‖z₀‖ + 1 := by
    have ht_nn : 0 ≤ t := by positivity
    rw [norm_smul, Real.norm_of_nonneg ht_nn, norm_mul, Complex.norm_I, one_mul]
    have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hbne
    dsimp [t]; field_simp [hbn]
  have htri : ‖(t : ℝ) • (Complex.I * b)‖ ≤ ‖z₀ + (t : ℝ) • (Complex.I * b)‖ + ‖z₀‖ := by
    simpa [add_sub_cancel_left] using norm_sub_le (z₀ + (t : ℝ) • (Complex.I * b)) z₀
  linarith [le_max_left R 0]

/-- Completing-the-square identity for `Complex.genCircleQuad` when `a ≠ 0`. -/
theorem genCircleQuad_eq_mul_norm_sq_sub {a : ℝ} (ha : a ≠ 0) (b : ℂ) (c : ℝ) (z : ℂ) :
    genCircleQuad a b c z =
      a * (‖z - b / (a : ℂ)‖ ^ 2 - (‖b‖ ^ 2 - a * c) / a ^ 2) := by
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [genCircleQuad_apply, hsq (z - b / (a : ℂ)), hsq b]
  simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofReal_re, Complex.div_ofReal_im]
  field_simp [ha]
  ring

/-- Canonical center $b/a$ of a Euclidean circle `genCircle a b c` with `a ≠ 0`. -/
noncomputable def genCircleCenter (a : ℝ) (b : ℂ) : ℂ := b / (a : ℂ)

/-- Canonical radius $\sqrt{\|b\|^2 - a c} / |a|$ of a Euclidean circle with `a ≠ 0`. -/
noncomputable def genCircleRadius (a : ℝ) (b : ℂ) (c : ℝ) : ℝ :=
  Real.sqrt (‖b‖ ^ 2 - a * c) / |a|

/-- Definitional formula for `Complex.genCircleCenter`. -/
theorem genCircleCenter_def (a : ℝ) (b : ℂ) : genCircleCenter a b = b / (a : ℂ) := rfl

/-- Definitional formula for `Complex.genCircleRadius`. -/
theorem genCircleRadius_def (a : ℝ) (b : ℂ) (c : ℝ) :
    genCircleRadius a b c = Real.sqrt (‖b‖ ^ 2 - a * c) / |a| := rfl

/-- Positivity of `genCircleRadius a b c` when `a ≠ 0` and `a * c < ‖b‖ ^ 2`. -/
theorem genCircleRadius_pos {a : ℝ} {b : ℂ} {c : ℝ} (ha : a ≠ 0) (h : a * c < ‖b‖ ^ 2) :
    0 < genCircleRadius a b c :=
  div_pos (Real.sqrt_pos.mpr (sub_pos.mpr h)) (abs_pos.mpr ha)

private lemma genCircleRadius_sq {a : ℝ} {b : ℂ} {c : ℝ} (h : a * c < ‖b‖ ^ 2) :
    genCircleRadius a b c ^ 2 = (‖b‖ ^ 2 - a * c) / a ^ 2 := by
  rw [genCircleRadius_def, div_pow, Real.sq_sqrt (sub_pos.mpr h).le, sq_abs]

/-- When `a ≠ 0` and `a * c < ‖b‖ ^ 2`, `genCircle a b c` is a Euclidean circle `Metric.sphere`. -/
theorem genCircle_eq_sphere {a : ℝ} {b : ℂ} {c : ℝ} (ha : a ≠ 0) (h : a * c < ‖b‖ ^ 2) :
    genCircle a b c = Metric.sphere (genCircleCenter a b) (genCircleRadius a b c) := by
  ext z
  rw [mem_genCircle_iff, genCircleQuad_eq_mul_norm_sq_sub ha, mul_eq_zero, or_iff_right ha,
    sub_eq_zero, ← genCircleRadius_sq h, ← genCircleCenter_def, ← dist_eq_norm,
    Metric.mem_sphere]
  exact ⟨fun hsq ↦ by
    nlinarith [dist_nonneg (x := z) (y := genCircleCenter a b), (genCircleRadius_pos ha h).le],
    fun hd ↦ by rw [hd]⟩

/-- When `a > 0` and `a * c < ‖b‖ ^ 2`, `genCircleNeg a b c` is the open disk `Metric.ball`. -/
theorem genCircleNeg_eq_ball_of_pos {a : ℝ} {b : ℂ} {c : ℝ} (ha : 0 < a) (h : a * c < ‖b‖ ^ 2) :
    genCircleNeg a b c = Metric.ball (genCircleCenter a b) (genCircleRadius a b c) := by
  ext z
  rw [mem_genCircleNeg_iff, genCircleQuad_eq_mul_norm_sq_sub ha.ne', mul_neg_iff]
  simp only [ha, ha.not_gt, true_and, false_and, or_false, sub_lt_zero, ← genCircleRadius_sq h,
    ← genCircleCenter_def, ← dist_eq_norm, Metric.mem_ball]
  have hr := genCircleRadius_pos ha.ne' h
  exact ⟨fun hlt ↦ by nlinarith [dist_nonneg (x := z) (y := genCircleCenter a b)],
    fun hd ↦ by nlinarith [dist_nonneg (x := z) (y := genCircleCenter a b)]⟩

/-- When `a < 0` and `a * c < ‖b‖ ^ 2`, `genCirclePos a b c` is the open disk `Metric.ball`. -/
theorem genCirclePos_eq_ball_of_neg {a : ℝ} {b : ℂ} {c : ℝ} (ha : a < 0) (h : a * c < ‖b‖ ^ 2) :
    genCirclePos a b c = Metric.ball (genCircleCenter a b) (genCircleRadius a b c) := by
  ext z
  rw [mem_genCirclePos_iff, genCircleQuad_eq_mul_norm_sq_sub ha.ne, mul_pos_iff]
  simp only [ha, ha.not_gt, false_and, true_and, false_or, sub_lt_zero, ← genCircleRadius_sq h,
    ← genCircleCenter_def, ← dist_eq_norm, Metric.mem_ball]
  have hr := genCircleRadius_pos ha.ne h
  exact ⟨fun hlt ↦ by nlinarith [dist_nonneg (x := z) (y := genCircleCenter a b)],
    fun hd ↦ by nlinarith [dist_nonneg (x := z) (y := genCircleCenter a b)]⟩

/-- When `a > 0` and `a * c < ‖b‖ ^ 2`, `genCirclePos a b c` is the exterior of `closedBall`. -/
theorem genCirclePos_eq_compl_closedBall_of_pos {a : ℝ} {b : ℂ} {c : ℝ} (ha : 0 < a)
    (h : a * c < ‖b‖ ^ 2) :
    genCirclePos a b c = (Metric.closedBall (genCircleCenter a b) (genCircleRadius a b c))ᶜ := by
  ext z
  rw [mem_genCirclePos_iff, genCircleQuad_eq_mul_norm_sq_sub ha.ne', mul_pos_iff]
  simp only [ha, ha.not_gt, true_and, false_and, or_false, sub_pos, ← genCircleRadius_sq h,
    ← genCircleCenter_def, ← dist_eq_norm, Set.mem_compl_iff, Metric.mem_closedBall, not_le]
  have hr := genCircleRadius_pos ha.ne' h
  exact ⟨fun hgt ↦ by nlinarith [dist_nonneg (x := z) (y := genCircleCenter a b)],
    fun hd ↦ by nlinarith [dist_nonneg (x := z) (y := genCircleCenter a b)]⟩

/-- When `a < 0` and `a * c < ‖b‖ ^ 2`, `genCircleNeg a b c` is the exterior of `closedBall`. -/
theorem genCircleNeg_eq_compl_closedBall_of_neg {a : ℝ} {b : ℂ} {c : ℝ} (ha : a < 0)
    (h : a * c < ‖b‖ ^ 2) :
    genCircleNeg a b c = (Metric.closedBall (genCircleCenter a b) (genCircleRadius a b c))ᶜ := by
  ext z
  rw [mem_genCircleNeg_iff, genCircleQuad_eq_mul_norm_sq_sub ha.ne, mul_neg_iff]
  simp only [ha, ha.not_gt, false_and, true_and, false_or, sub_pos, ← genCircleRadius_sq h,
    ← genCircleCenter_def, ← dist_eq_norm, Set.mem_compl_iff, Metric.mem_closedBall, not_le]
  have hr := genCircleRadius_pos ha.ne h
  exact ⟨fun hgt ↦ by nlinarith [dist_nonneg (x := z) (y := genCircleCenter a b)],
    fun hd ↦ by nlinarith [dist_nonneg (x := z) (y := genCircleCenter a b)]⟩

/-- Any generalized circle `genCircle a b c` with `a ≠ 0` and `a * c < ‖b‖ ^ 2` is compact. -/
theorem isCompact_genCircle_of_ne_zero {a : ℝ} {b : ℂ} {c : ℝ} (ha : a ≠ 0)
    (h : a * c < ‖b‖ ^ 2) : IsCompact (genCircle a b c) := by
  rw [genCircle_eq_sphere ha h]; exact isCompact_sphere _ _

private lemma sphere_eq_sphere_iff {m₁ m₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) :
    Metric.sphere m₁ r₁ = Metric.sphere m₂ r₂ ↔ m₁ = m₂ ∧ r₁ = r₂ := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  by_cases hm : m₁ = m₂
  · subst hm
    have hp : m₁ + (r₁ : ℂ) ∈ Metric.sphere m₁ r₂ := by
      rw [← heq, Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg hr₁.le]
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg hr₁.le] at hp
    exact ⟨rfl, hp⟩
  · let u : ℂ := (‖m₁ - m₂‖⁻¹ : ℝ) • (m₁ - m₂)
    have hnorm : ‖m₁ - m₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hm)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hnorm]
    have hm_u : m₁ - m₂ = ‖m₁ - m₂‖ • u := by
      dsimp [u]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hnorm, Complex.ofReal_one, one_mul]
    have hp_add : m₁ + r₁ • u ∈ Metric.sphere m₂ r₂ := by
      rw [← heq, Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr₁.le, hu, mul_one]
    have hp_sub : m₁ - r₁ • u ∈ Metric.sphere m₂ r₂ := by
      rw [← heq, Metric.mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hr₁.le, hu, mul_one]
    rw [Metric.mem_sphere, dist_eq_norm] at hp_add hp_sub
    have hadd_eq : m₁ + r₁ • u - m₂ = (‖m₁ - m₂‖ + r₁) • u := by
      conv_lhs => rw [add_sub_right_comm, hm_u]
      rw [← add_smul]
    have hsub_eq : m₁ - r₁ • u - m₂ = (‖m₁ - m₂‖ - r₁) • u := by
      conv_lhs => rw [sub_right_comm, hm_u]
      rw [← sub_smul]
    rw [hadd_eq, norm_smul, Real.norm_of_nonneg (by linarith [norm_nonneg (m₁ - m₂)]), hu,
      mul_one] at hp_add
    rw [hsub_eq, norm_smul, Real.norm_eq_abs, hu, mul_one] at hp_sub
    have hpos : 0 < ‖m₁ - m₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hm)
    rcases abs_cases (‖m₁ - m₂‖ - r₁) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> linarith

private lemma exists_smul_eq_of_re_star_mul_I_eq_zero {b₁ b₂ : ℂ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (horth : (star b₂ * (Complex.I * b₁)).re = 0) :
    ∃ t : ℝ, t ≠ 0 ∧ b₂ = (t : ℂ) * b₁ := by
  have him : (b₂ * star b₁).im = 0 := by
    have h := horth
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_mul_re,
      Complex.I_mul_im] at h
    rw [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linarith
  let r₀ : ℝ := (b₂ * star b₁).re
  have hreal : b₂ * star b₁ = (r₀ : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
    · rw [him, Complex.ofReal_im]
  have hmul := congrArg (· * b₁) hreal
  rw [mul_assoc, star_mul_self] at hmul
  have hb2 : 0 < ‖b₁‖ ^ 2 := pow_pos (norm_pos_iff.mpr hb₁) 2
  have hb2C : ((‖b₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb2.ne'
  let t : ℝ := r₀ / ‖b₁‖ ^ 2
  have hb_eq : b₂ = (t : ℂ) * b₁ := by
    dsimp [t]
    rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hb2C, hmul]
  refine ⟨t, fun ht0 ↦ hb₂ ?_, hb_eq⟩
  rw [hb_eq, ht0, Complex.ofReal_zero, zero_mul]

/-- **Projective parameter uniqueness**: two valid parameter triples define the same point set in
`ℂ` if and only if they differ by multiplication by a nonzero real scalar. -/
theorem genCircle_eq_genCircle_iff {a₁ a₂ : ℝ} {b₁ b₂ : ℂ} {c₁ c₂ : ℝ}
    (h₁ : a₁ * c₁ < ‖b₁‖ ^ 2) (h₂ : a₂ * c₂ < ‖b₂‖ ^ 2) :
    genCircle a₁ b₁ c₁ = genCircle a₂ b₂ c₂ ↔
      ∃ t : ℝ, t ≠ 0 ∧ a₂ = t * a₁ ∧ b₂ = (t : ℂ) * b₁ ∧ c₂ = t * c₁ := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_cases ha₁ : a₁ = 0 <;> by_cases ha₂ : a₂ = 0
    · subst ha₁ ha₂
      have hb₁ : b₁ ≠ 0 := norm_pos_iff.mp (by nlinarith [norm_nonneg b₁])
      have hb₂ : b₂ ≠ 0 := norm_pos_iff.mp (by nlinarith [norm_nonneg b₂])
      let z₀ : ℂ := ((c₁ / (2 * ‖b₁‖ ^ 2)) : ℝ) • b₁
      have hz₀_mem : z₀ ∈ genCircle 0 b₁ c₁ := line_basePoint_mem hb₁ c₁
      have htan_mem : z₀ + Complex.I * b₁ ∈ genCircle 0 b₁ c₁ := by
        rw [mem_genCircle_zero_iff, mul_add, Complex.add_re, re_star_mul_I_mul_self, add_zero]
        exact mem_genCircle_zero_iff.mp hz₀_mem
      have hz₀_2 : (star b₂ * z₀).re = c₂ / 2 := mem_genCircle_zero_iff.mp (heq ▸ hz₀_mem)
      have htan_2 : (star b₂ * (z₀ + Complex.I * b₁)).re = c₂ / 2 :=
        mem_genCircle_zero_iff.mp (heq ▸ htan_mem)
      have horth : (star b₂ * (Complex.I * b₁)).re = 0 := by
        rw [mul_add, Complex.add_re, hz₀_2] at htan_2; linarith
      obtain ⟨t, ht_ne, hb_eq⟩ := exists_smul_eq_of_re_star_mul_I_eq_zero hb₁ hb₂ horth
      have hc_eq : c₂ = t * c₁ := by
        have h1 := mem_genCircle_zero_iff.mp hz₀_mem
        have h2 := hz₀_2
        rw [hb_eq, Complex.star_def, map_mul, Complex.conj_ofReal, mul_assoc,
          Complex.re_ofReal_mul, ← Complex.star_def, h1] at h2
        linarith
      exact ⟨t, ht_ne, by simp, hb_eq, hc_eq⟩
    · exfalso
      rw [ha₁] at heq h₁
      exact not_isBounded_genCircle_zero (by simpa using h₁) c₁
        (heq ▸ (isCompact_genCircle_of_ne_zero ha₂ h₂).isBounded)
    · exfalso
      rw [ha₂] at heq h₂
      exact not_isBounded_genCircle_zero (by simpa using h₂) c₂
        (heq.symm ▸ (isCompact_genCircle_of_ne_zero ha₁ h₁).isBounded)
    · rw [genCircle_eq_sphere ha₁ h₁, genCircle_eq_sphere ha₂ h₂,
        sphere_eq_sphere_iff (genCircleRadius_pos ha₁ h₁)] at heq
      rcases heq with ⟨hm, hr⟩
      let t : ℝ := a₂ / a₁
      have ht : t ≠ 0 := div_ne_zero ha₂ ha₁
      have ha_eq : a₂ = t * a₁ := (div_mul_cancel₀ a₂ ha₁).symm
      have hb_eq : b₂ = (t : ℂ) * b₁ := by
        rw [genCircleCenter_def, genCircleCenter_def] at hm
        have ha₂C : (a₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₂
        have hmul := congrArg (· * (a₂ : ℂ)) hm
        rw [div_mul_cancel₀ _ ha₂C, div_mul_eq_mul_div] at hmul
        rw [← hmul]; dsimp [t]; rw [Complex.ofReal_div]; ring
      have hc_eq : c₂ = t * c₁ := by
        have hsq := congrArg (· ^ 2) hr
        rw [genCircleRadius_sq h₁, genCircleRadius_sq h₂] at hsq
        have hnorm2 : ‖b₂‖ ^ 2 = t ^ 2 * ‖b₁‖ ^ 2 := by
          rw [hb_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rw [hnorm2, ha_eq] at hsq
        have hmul := congrArg (· * (t * a₁) ^ 2) hsq
        have hta₁ : (t * a₁) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero ht ha₁)
        rw [div_mul_cancel₀ _ hta₁] at hmul
        have hdiv : (‖b₁‖ ^ 2 - a₁ * c₁) / a₁ ^ 2 * (t * a₁) ^ 2 =
            t ^ 2 * (‖b₁‖ ^ 2 - a₁ * c₁) := by
          field_simp [ha₁]
        have hprod : t * a₁ * c₂ = t * a₁ * (t * c₁) := by
          have hcm := hmul.symm.trans hdiv
          linarith
        exact mul_left_cancel₀ (mul_ne_zero ht ha₁) hprod
      exact ⟨t, ht, ha_eq, hb_eq, hc_eq⟩
  · rintro ⟨t, ht, rfl, rfl, rfl⟩
    exact (genCircle_smul ht a₁ b₁ c₁).symm

/-- Every generalized circle in `ℂ` is closed. -/
theorem IsGeneralizedCircle.isClosed {G : Set ℂ} (hG : IsGeneralizedCircle G) : IsClosed G := by
  rcases hG with ⟨a, b, c, _, rfl⟩
  exact isClosed_genCircle a b c

/-- Every generalized circle in `ℂ` is nonempty. -/
theorem IsGeneralizedCircle.nonempty {G : Set ℂ} (hG : IsGeneralizedCircle G) : G.Nonempty := by
  rcases hG with ⟨a, b, c, h, rfl⟩
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := norm_pos_iff.mp (by nlinarith [norm_nonneg b])
    exact ⟨_, line_basePoint_mem hb c⟩
  · refine ⟨genCircleCenter a b + (genCircleRadius a b c : ℂ), ?_⟩
    rw [genCircle_eq_sphere ha h, Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left,
      Complex.norm_real, Real.norm_of_nonneg (genCircleRadius_pos ha h).le]

/-- Every generalized circle in `ℂ` has two-dimensional Lebesgue measure zero. -/
theorem IsGeneralizedCircle.volume_eq_zero {G : Set ℂ} (hG : IsGeneralizedCircle G) :
    volume G = 0 := by
  rcases hG with ⟨a, b, c, h, rfl⟩
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := norm_pos_iff.mp (by nlinarith [norm_nonneg b])
    rcases genCircle_zero_eq_affineSubspace hb c with ⟨S, hS_ne, hS_eq⟩
    rw [← hS_eq]
    exact Measure.addHaar_affineSubspace volume S hS_ne
  · rw [genCircle_eq_sphere ha h]
    exact Measure.addHaar_sphere volume _ _

/-- Every generalized circle in `ℂ` has empty interior. -/
theorem IsGeneralizedCircle.interior_eq_empty {G : Set ℂ} (hG : IsGeneralizedCircle G) :
    interior G = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
  rcases Metric.isOpen_iff.mp isOpen_interior z hz with ⟨r, hr, hsub⟩
  have hvol_pos : 0 < volume (Metric.ball z r) := Metric.measure_ball_pos volume z hr
  have hvol_zero : volume (Metric.ball z r) = 0 :=
    measure_mono_null (hsub.trans interior_subset) hG.volume_eq_zero
  exact hvol_pos.ne' hvol_zero

/-! ### Möbius operations (reciprocal image and translation) -/

/-- Reciprocal transformation law for `Complex.genCircleQuad` on `ℂ \ {0}`. -/
theorem genCircleQuad_inv (a : ℝ) (b : ℂ) (c : ℝ) {z : ℂ} (hz : z ≠ 0) :
    genCircleQuad c (star b) a z⁻¹ = genCircleQuad a b c z / ‖z‖ ^ 2 := by
  have hz_pos : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) 2
  have hre : (star (star b) * z⁻¹).re = (star b * z).re / ‖z‖ ^ 2 := by
    have hzinv : z⁻¹ = star z / ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hz_pos.ne')]
      calc z⁻¹ * ((‖z‖ ^ 2 : ℝ) : ℂ) = z⁻¹ * (z * star z) := by
            rw [mul_comm z, star_mul_self]
        _ = star z := by rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    rw [star_star, hzinv, ← mul_div_assoc, Complex.div_ofReal_re]
    have hconj : (b * star z).re = (star b * z).re := by
      simp [Complex.mul_re]
    rw [hconj]
  rw [genCircleQuad_def, genCircleQuad_def, norm_inv, inv_pow, hre]
  field_simp [hz_pos.ne']
  ring

/-- Punctured reciprocal image of `genCircle a b c`. -/
theorem image_inv_sdiff_zero_genCircle (a : ℝ) (b : ℂ) (c : ℝ) :
    (fun z : ℂ ↦ z⁻¹) '' (genCircle a b c \ {0}) = genCircle c (star b) a \ {0} := by
  ext w; refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨hzG, hz0⟩, rfl⟩
    refine ⟨?_, inv_ne_zero hz0⟩
    rw [mem_genCircle_iff, genCircleQuad_inv a b c hz0, mem_genCircle_iff.mp hzG, zero_div]
  · rintro ⟨hwG, hw0⟩
    have hwi : w⁻¹ ≠ 0 := inv_ne_zero hw0
    refine ⟨w⁻¹, ⟨?_, hwi⟩, inv_inv w⟩
    rw [mem_genCircle_iff]
    have hq := genCircleQuad_inv c (star b) a hw0
    rw [star_star, mem_genCircle_iff.mp hwG, zero_div] at hq
    exact hq

/-- Unpunctured equality `(·)⁻¹ '' (M(a,b,c) \ {0}) = M(c, \bar b, a)` holds iff `a ≠ 0`. -/
theorem image_inv_sdiff_zero_genCircle_eq_iff (a : ℝ) (b : ℂ) (c : ℝ) :
    (fun z : ℂ ↦ z⁻¹) '' (genCircle a b c \ {0}) = genCircle c (star b) a ↔ a ≠ 0 := by
  rw [image_inv_sdiff_zero_genCircle]
  refine ⟨fun heq ha ↦ ?_, fun ha ↦ Set.sdiff_singleton_eq_self fun h0 ↦ ?_⟩
  · have h0 : (0 : ℂ) ∈ genCircle c (star b) a := by simp [genCircleQuad_def, ha]
    rw [← heq] at h0; exact h0.2 rfl
  · rw [mem_genCircle_iff, genCircleQuad_def, norm_zero, sq, zero_mul, mul_zero,
      mul_zero, Complex.zero_re, mul_zero, sub_zero, zero_add] at h0
    exact ha h0

/-- The reciprocal generalized circle `genCircle c (star b) a` satisfies `IsGeneralizedCircle`. -/
theorem IsGeneralizedCircle.genCircle_inv {a : ℝ} {b : ℂ} {c : ℝ} (h : a * c < ‖b‖ ^ 2) :
    IsGeneralizedCircle (genCircle c (star b) a) :=
  isGeneralizedCircle_genCircle (by simpa [mul_comm, norm_star] using h)

/-- Discriminant invariance under translation by `w : ℂ`. -/
theorem genCircle_translate_discriminant (a : ℝ) (b : ℂ) (c : ℝ) (w : ℂ) :
    a * genCircleQuad a b c w < ‖b - (a : ℂ) * w‖ ^ 2 ↔ a * c < ‖b‖ ^ 2 := by
  have hsq : ‖b - (a : ℂ) * w‖ ^ 2 - a * genCircleQuad a b c w = ‖b‖ ^ 2 - a * c := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply, genCircleQuad_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  constructor <;> intro h <;> linarith

/-- Translation identity $\Phi_{a, b - a w, \Phi_{a,b,c}(w)}(z) = \Phi_{a,b,c}(z + w)$. -/
theorem genCircleQuad_add (a : ℝ) (b : ℂ) (c : ℝ) (w z : ℂ) :
    genCircleQuad a (b - (a : ℂ) * w) (genCircleQuad a b c w) z = genCircleQuad a b c (z + w) := by
  simp only [genCircleQuad_apply, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.add_re, Complex.add_im]
  ring

/-- Translation of `genCircle a b c` by `-w` (`z ↦ z - w`). -/
theorem image_sub_genCircle (a : ℝ) (b : ℂ) (c : ℝ) (w : ℂ) :
    (fun z : ℂ ↦ z - w) '' genCircle a b c =
      genCircle a (b - (a : ℂ) * w) (genCircleQuad a b c w) := by
  ext z; constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_genCircle_iff, genCircleQuad_add, sub_add_cancel]
    exact mem_genCircle_iff.mp hy
  · intro hz
    refine ⟨z + w, ?_, add_sub_cancel_right z w⟩
    rw [mem_genCircle_iff, ← genCircleQuad_add]
    exact mem_genCircle_iff.mp hz

/-- Translation invariance of `Complex.IsGeneralizedCircle`. -/
theorem IsGeneralizedCircle.image_sub {G : Set ℂ} (hG : IsGeneralizedCircle G) (w : ℂ) :
    IsGeneralizedCircle ((fun z : ℂ ↦ z - w) '' G) := by
  rcases hG with ⟨a, b, c, h, rfl⟩
  rw [image_sub_genCircle]
  exact isGeneralizedCircle_genCircle ((genCircle_translate_discriminant a b c w).mpr h)

/-! ### Pairwise intersection finiteness -/

private lemma genCircleQuad_elim {a₁ a₂ : ℝ} {b₁ b₂ : ℂ} {c₁ c₂ : ℝ} {z : ℂ}
    (hz₁ : z ∈ genCircle a₁ b₁ c₁) (hz₂ : z ∈ genCircle a₂ b₂ c₂) :
    2 * (star (a₂ • b₁ - a₁ • b₂) * z).re = a₂ * c₁ - a₁ * c₂ := by
  have h1 := mem_genCircle_iff.mp hz₁
  have h2 := mem_genCircle_iff.mp hz₂
  rw [genCircleQuad_apply] at h1 h2
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im,
    Complex.im_ofReal_mul]
  linear_combination a₁ * h2 - a₂ * h1

private lemma finite_inter_sphere_line {m z₀ v : ℂ} {r : ℝ} (hv : v ≠ 0) :
    ({z : ℂ | ‖z - m‖ ^ 2 = r ^ 2} ∩ {z : ℂ | ∃ s : ℝ, z = z₀ + (s : ℂ) * v}).Finite := by
  let u : ℂ := z₀ - m
  have hv_sq : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
  let k : ℝ := -(star v * u).re / ‖v‖ ^ 2
  let D : ℝ := (r ^ 2 - (‖u‖ ^ 2 - (star v * u).re ^ 2 / ‖v‖ ^ 2)) / ‖v‖ ^ 2
  have hroots : ∀ s : ℝ, ‖(z₀ + (s : ℂ) * v) - m‖ ^ 2 = r ^ 2 →
      s = k + Real.sqrt D ∨ s = k - Real.sqrt D := fun s hs ↦ by
    have hsq_re_im : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hv_re_im : v.re ^ 2 + v.im ^ 2 ≠ 0 := by
      rw [← hsq_re_im v]; exact hv_sq.ne'
    have hexpand : ‖u + (s : ℂ) * v‖ ^ 2 = ‖v‖ ^ 2 * ((s - k) ^ 2 - D) + r ^ 2 := by
      dsimp [D, k, u]
      rw [hsq_re_im (z₀ - m + (s : ℂ) * v), hsq_re_im v, hsq_re_im (z₀ - m)]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.im_ofReal_mul,
        Complex.conj_re, Complex.conj_im]
      field_simp [hv_re_im]; ring
    have hdiff : ‖v‖ ^ 2 * ((s - k) ^ 2 - D) = 0 := by
      have : z₀ + (s : ℂ) * v - m = u + (s : ℂ) * v := by dsimp [u]; ring
      rw [← this] at hexpand; linarith
    have hsq : (s - k) ^ 2 = D := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hv_sq.ne')
    have hD : 0 ≤ D := by rw [← hsq]; exact sq_nonneg _
    have hfac : (s - k - Real.sqrt D) * (s - k + Real.sqrt D) = 0 := by
      linear_combination hsq - Real.sq_sqrt hD
    rcases mul_eq_zero.mp hfac with h | h
    · left; linarith
    · right; linarith
  refine Set.Finite.subset (s := {z₀ + ((k + Real.sqrt D) : ℝ) * v,
      z₀ + ((k - Real.sqrt D) : ℝ) * v}) (by simp) fun z ⟨hz1, s, hs_eq⟩ ↦ ?_
  subst hs_eq
  rcases hroots s hz1 with rfl | rfl <;> simp

/-- **Pairwise intersection finiteness**: two distinct generalized circles in `ℂ` intersect in a
finite set. -/
theorem IsGeneralizedCircle.finite_inter {G₁ G₂ : Set ℂ} (h₁ : IsGeneralizedCircle G₁)
    (h₂ : IsGeneralizedCircle G₂) (hne : G₁ ≠ G₂) : (G₁ ∩ G₂).Finite := by
  rcases h₁ with ⟨a₁, b₁, c₁, hd₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, c₂, hd₂, rfl⟩
  wlog ha₁ : a₁ ≠ 0
  · have ha₁0 : a₁ = 0 := not_not.mp ha₁
    subst ha₁0
    by_cases ha₂ : a₂ = 0
    · subst ha₂
      have hb₁ : b₁ ≠ 0 := norm_pos_iff.mp (by nlinarith [norm_nonneg b₁])
      have hb₂ : b₂ ≠ 0 := norm_pos_iff.mp (by nlinarith [norm_nonneg b₂])
      by_cases horth : (star b₂ * (Complex.I * b₁)).re = 0
      · by_cases hne_inter : (genCircle 0 b₁ c₁ ∩ genCircle 0 b₂ c₂).Nonempty
        · rcases hne_inter with ⟨z, hz₁, hz₂⟩
          obtain ⟨t, ht_ne, hb_eq⟩ := exists_smul_eq_of_re_star_mul_I_eq_zero hb₁ hb₂ horth
          rw [mem_genCircle_zero_iff] at hz₁ hz₂
          have hc_eq : c₂ = t * c₁ := by
            rw [hb_eq, Complex.star_def, map_mul, Complex.conj_ofReal, mul_assoc,
              Complex.re_ofReal_mul, ← Complex.star_def, hz₁] at hz₂
            linarith
          exact absurd ((genCircle_eq_genCircle_iff hd₁ hd₂).mpr
            ⟨t, ht_ne, by simp, hb_eq, hc_eq⟩) hne
        · rw [Set.not_nonempty_iff_eq_empty.mp hne_inter]; exact Set.finite_empty
      · let det : ℝ := b₁.re * b₂.im - b₁.im * b₂.re
        have hdet : det ≠ 0 := fun h0 ↦ horth <| by
          rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.I_mul_re,
            Complex.I_mul_im]
          linarith [show b₁.re * b₂.im - b₁.im * b₂.re = 0 from h0]
        let w₀ : ℂ :=
          ⟨(c₁ / 2 * b₂.im - b₁.im * (c₂ / 2)) / det,
           (b₁.re * (c₂ / 2) - c₁ / 2 * b₂.re) / det⟩
        refine Set.Finite.subset (s := {w₀}) (Set.finite_singleton w₀) fun z ⟨hz₁, hz₂⟩ ↦ ?_
        rw [mem_genCircle_zero_iff] at hz₁ hz₂
        rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hz₁ hz₂
        rw [Set.mem_singleton_iff]
        apply Complex.ext
        · dsimp [w₀]; rw [eq_div_iff hdet]
          linear_combination b₂.im * hz₁ - b₁.im * hz₂
        · dsimp [w₀]; rw [eq_div_iff hdet]
          linear_combination b₁.re * hz₂ - b₂.re * hz₁
    · rw [Set.inter_comm]
      exact this a₂ b₂ c₂ hd₂ 0 b₁ c₁ hd₁ hne.symm ha₂
  · let B : ℂ := a₂ • b₁ - a₁ • b₂
    let C : ℝ := a₂ * c₁ - a₁ * c₂
    by_cases hB : B = 0
    · have hC : C ≠ 0 := by
        intro hC0
        have ha₂ : a₂ ≠ 0 := by
          intro ha₂0
          have hb₂0 : b₂ = 0 := by
            have hB' : (0 : ℝ) • b₁ - a₁ • b₂ = 0 := by simpa [B, ha₂0] using hB
            rw [zero_smul, zero_sub, neg_eq_zero, smul_eq_zero] at hB'
            exact hB'.resolve_left ha₁
          simp [ha₂0, hb₂0] at hd₂
        let t : ℝ := a₂ / a₁
        have ht : t ≠ 0 := div_ne_zero ha₂ ha₁
        have ha_eq : a₂ = t * a₁ := (div_mul_cancel₀ a₂ ha₁).symm
        have hb_eq : b₂ = (t : ℂ) * b₁ := by
          have hB' := sub_eq_zero.mp hB
          rw [eq_comm, Complex.real_smul, Complex.real_smul] at hB'
          have ha₁C : (a₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₁
          dsimp [t]; rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff ha₁C, mul_comm b₂]
          exact hB'
        have hc_eq : c₂ = t * c₁ := by
          dsimp [t]; field_simp [ha₁]; linarith [show a₂ * c₁ - a₁ * c₂ = 0 from hC0]
        exact hne ((genCircle_eq_genCircle_iff hd₁ hd₂).mpr ⟨t, ht, ha_eq, hb_eq, hc_eq⟩)
      refine Set.Finite.subset (s := ∅) Set.finite_empty fun z ⟨hz₁, hz₂⟩ ↦ ?_
      have helim := genCircleQuad_elim hz₁ hz₂
      change 2 * (star B * z).re = C at helim
      rw [hB, star_zero, zero_mul, Complex.zero_re, mul_zero] at helim
      exact hC helim.symm
    · let z₀ : ℂ := ((C / (2 * ‖B‖ ^ 2)) : ℝ) • B
      let v : ℂ := Complex.I * B
      have hv : v ≠ 0 := mul_ne_zero Complex.I_ne_zero hB
      refine (finite_inter_sphere_line (m := genCircleCenter a₁ b₁)
        (r := genCircleRadius a₁ b₁ c₁) (z₀ := z₀) hv).subset ?_
      intro z ⟨hz₁, hz₂⟩
      refine ⟨?_, ?_⟩
      · have hs : z ∈ Metric.sphere (genCircleCenter a₁ b₁) (genCircleRadius a₁ b₁ c₁) := by
          rwa [← genCircle_eq_sphere ha₁ hd₁]
        rw [Metric.mem_sphere, dist_eq_norm] at hs
        change ‖z - genCircleCenter a₁ b₁‖ ^ 2 = genCircleRadius a₁ b₁ c₁ ^ 2
        rw [hs]
      · have hz_line : z ∈ genCircle 0 B C := by
          rw [mem_genCircle_zero_iff]
          have helim := genCircleQuad_elim hz₁ hz₂
          linarith
        rcases (mem_genCircle_zero_iff_exists_add_smul hB C z).mp hz_line with ⟨s, hs⟩
        exact ⟨s, by rw [hs, Complex.real_smul]; rfl⟩

end Complex
