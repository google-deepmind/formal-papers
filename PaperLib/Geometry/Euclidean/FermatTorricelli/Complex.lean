module

public import PaperLib.Geometry.Euclidean.FermatTorricelli.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Convex.Segment

/-!
# Complex Torricelli Coordinates and Planar Fermat--Torricelli Construction

This module develops the planar complex-analytic construction of the Fermat--Torricelli point and
Steiner segments via the sixth root of unity `ζ₆ = exp (iπ / 3)`:

1. **External equilateral apices and rotation identities**: `EuclideanGeometry.torricelliRoot`,
   `EuclideanGeometry.torricelliPoint z w = ζ₆ z + \bar{ζ₆} w`,
   `EuclideanGeometry.torricelliApexAB`, `torricelliApexCA`, `torricelliApexBC`, equilateral
   distance properties, `2π / 3` rotational identities, segment length equality, and
   `‖torricelliPoint z w‖ ^ 2`.
2. **Torricelli barycentric coordinates and exact angular criteria**: `torricelliCoordS`,
   `torricelliCoordT1`, `torricelliCoordT2`, unit-sum and leg decompositions
   `z = (s + t₁ \bar{ζ₆}) u`, `w = (s + t₂ ζ₆) u`, and exact equivalences between
   `AllAnglesLtTwoPiDivThree` / `AllAnglesLeTwoPiDivThree` and strict positivity / nonnegativity of
   `(s, t₁, t₂)`.
3. **Strict Fermat point, minimal length, and argument equality**:
   `torricelliFermatPoint`, segment concurrence, `isStrictFermatPoint_torricelliFermatPoint`,
   `fermatObj_torricelliFermatPoint_eq_norm`, `arg_torricelliFermatPoint_sub_eq_arg`, and
   `fermatObj_le_of_allAnglesLeTwoPiDivThree`.

## Main declarations

- `EuclideanGeometry.torricelliRoot`, `EuclideanGeometry.torricelliPoint`,
  `EuclideanGeometry.torricelliApexAB`, `EuclideanGeometry.torricelliApexCA`,
  `EuclideanGeometry.torricelliApexBC`.
- `EuclideanGeometry.torricelliCoordS`, `EuclideanGeometry.torricelliCoordT1`,
  `EuclideanGeometry.torricelliCoordT2`,
  `EuclideanGeometry.allAnglesLtTwoPiDivThree_zero_iff_torricelliCoords`,
  `EuclideanGeometry.allAnglesLeTwoPiDivThree_zero_iff_torricelliCoords`.
- `EuclideanGeometry.torricelliFermatPoint`,
  `EuclideanGeometry.torricelliFermatPoint_mem_segments`,
  `EuclideanGeometry.isStrictFermatPoint_torricelliFermatPoint`,
  `EuclideanGeometry.fermatObj_torricelliFermatPoint_eq_norm`,
  `EuclideanGeometry.arg_torricelliFermatPoint_sub_eq_arg`,
  `EuclideanGeometry.fermatObj_le_of_allAnglesLeTwoPiDivThree`.

## References

* Jayadev S. Athreya, David Aulicino, Harry Richman, *Counting Tripods on the Torus*,
  arXiv:2111.01891 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped EuclideanGeometry RealInnerProductSpace Real ComplexConjugate

namespace EuclideanGeometry

section ComplexTorricelli

/-- The primitive sixth root of unity `ζ₆ = exp (iπ / 3) = 1 / 2 + i √3 / 2`. -/
noncomputable def torricelliRoot : ℂ :=
  Complex.exp (((π / 3 : ℝ) : ℂ) * Complex.I)

/-- Definitional unfolding of `EuclideanGeometry.torricelliRoot`. -/
theorem torricelliRoot_def :
    torricelliRoot = Complex.exp (((π / 3 : ℝ) : ℂ) * Complex.I) :=
  rfl

/-- Cartesian formula `torricelliRoot = ((1 / 2 : ℝ) : ℂ) + ((√3 / 2 : ℝ) : ℂ) * Complex.I`. -/
theorem torricelliRoot_eq :
    torricelliRoot = ((1 / 2 : ℝ) : ℂ) + ((√3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [torricelliRoot_def, Complex.exp_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_three,
    ← Complex.ofReal_sin, Real.sin_pi_div_three]

@[simp] theorem torricelliRoot_re : torricelliRoot.re = 1 / 2 := by
  rw [torricelliRoot_eq]; simp

@[simp] theorem torricelliRoot_im : torricelliRoot.im = √3 / 2 := by
  rw [torricelliRoot_eq]; simp

@[simp] theorem norm_torricelliRoot : ‖torricelliRoot‖ = 1 := by
  rw [torricelliRoot_def, Complex.norm_exp_ofReal_mul_I]

/-- Conjugate of `torricelliRoot` equals `1 / 2 - (√3 / 2) * I`. -/
theorem conj_torricelliRoot_eq :
    starRingEnd ℂ torricelliRoot = ((1 / 2 : ℝ) : ℂ) - ((√3 / 2 : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]

theorem conj_torricelliRoot_re : (starRingEnd ℂ torricelliRoot).re = 1 / 2 := by
  simp [Complex.conj_re]

theorem conj_torricelliRoot_im : (starRingEnd ℂ torricelliRoot).im = -(√3 / 2) := by
  simp [Complex.conj_im]

theorem norm_conj_torricelliRoot : ‖starRingEnd ℂ torricelliRoot‖ = 1 := by simp

/-- Fundamental unit sum `ζ₆ + \bar{ζ₆} = 1`. -/
@[simp] theorem torricelliRoot_add_conj :
    torricelliRoot + starRingEnd ℂ torricelliRoot = 1 := by
  apply Complex.ext
  · simp; norm_num
  · simp

/-- Inverse of `torricelliRoot` equals its conjugate. -/
@[simp] theorem torricelliRoot_mul_conj :
    torricelliRoot * starRingEnd ℂ torricelliRoot = 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  apply Complex.ext
  · simp; ring_nf; rw [h3]; norm_num
  · simp; ring

@[simp] theorem conj_mul_torricelliRoot :
    starRingEnd ℂ torricelliRoot * torricelliRoot = 1 := by
  rw [mul_comm, torricelliRoot_mul_conj]

/-- Minimal polynomial identity `ζ₆ ^ 2 - ζ₆ + 1 = 0`, written `ζ₆ ^ 2 = - \bar{ζ₆}`. -/
@[simp] theorem torricelliRoot_sq :
    torricelliRoot ^ 2 = -starRingEnd ℂ torricelliRoot := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  apply Complex.ext
  · simp [pow_two]; ring_nf; rw [h3]; norm_num
  · simp [pow_two]; ring

@[simp] theorem conj_torricelliRoot_sq :
    (starRingEnd ℂ torricelliRoot) ^ 2 = -torricelliRoot := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  apply Complex.ext
  · simp [pow_two]; ring_nf; rw [h3]; norm_num
  · simp [pow_two]; ring

@[simp] theorem torricelliRoot_cubed : torricelliRoot ^ 3 = -1 := by
  rw [pow_succ, torricelliRoot_sq, neg_mul, conj_mul_torricelliRoot]

/-- The Torricelli point `u = ζ₆ z + \bar{ζ₆} w` associated to `(z, w) ∈ ℂ × ℂ` (`e^{iπ/3} z +
e^{-iπ/3} w`). -/
noncomputable def torricelliPoint (z w : ℂ) : ℂ :=
  torricelliRoot * z + starRingEnd ℂ torricelliRoot * w

/-- Definitional unfolding of `EuclideanGeometry.torricelliPoint`. -/
theorem torricelliPoint_def (z w : ℂ) :
    torricelliPoint z w = torricelliRoot * z + starRingEnd ℂ torricelliRoot * w :=
  rfl

/-- Inverse formula recovering `w` from `(z, torricelliPoint z w)`. -/
theorem eq_of_torricelliPoint_eq {z w u : ℂ} (h : torricelliPoint z w = u) :
    w = starRingEnd ℂ torricelliRoot * z + torricelliRoot * u := by
  calc w = torricelliRoot * (starRingEnd ℂ torricelliRoot * w) := by
        rw [← mul_assoc, torricelliRoot_mul_conj, one_mul]
    _ = torricelliRoot * (u - torricelliRoot * z) := by
        rw [← h, torricelliPoint_def, add_sub_cancel_left]
    _ = torricelliRoot * u - torricelliRoot ^ 2 * z := by ring
    _ = starRingEnd ℂ torricelliRoot * z + torricelliRoot * u := by
        rw [torricelliRoot_sq]; ring

/-- Direct check that `torricelliPoint z (\bar{ζ₆} z + ζ₆ u) = u`. -/
@[simp] theorem torricelliPoint_inv (z u : ℂ) :
    torricelliPoint z (starRingEnd ℂ torricelliRoot * z + torricelliRoot * u) = u := by
  simp only [torricelliPoint_def]
  calc torricelliRoot * z + starRingEnd ℂ torricelliRoot *
          (starRingEnd ℂ torricelliRoot * z + torricelliRoot * u)
      = (torricelliRoot + (starRingEnd ℂ torricelliRoot) ^ 2) * z +
          (starRingEnd ℂ torricelliRoot * torricelliRoot) * u := by ring
    _ = u := by rw [conj_torricelliRoot_sq, add_neg_cancel, zero_mul, zero_add,
        conj_mul_torricelliRoot, one_mul]

/-- The outer equilateral apex `D = ζ₆ A + \bar{ζ₆} B` on side `AB` of a positively oriented
triangle `(A, B, C)` in `ℂ`. -/
noncomputable def torricelliApexAB (A B : ℂ) : ℂ :=
  torricelliRoot * A + starRingEnd ℂ torricelliRoot * B

/-- The outer equilateral apex `E = ζ₆ C + \bar{ζ₆} A` on side `CA`. -/
noncomputable def torricelliApexCA (A C : ℂ) : ℂ :=
  torricelliRoot * C + starRingEnd ℂ torricelliRoot * A

/-- The outer equilateral apex `F = ζ₆ B + \bar{ζ₆} C` on side `BC`. -/
noncomputable def torricelliApexBC (B C : ℂ) : ℂ :=
  torricelliRoot * B + starRingEnd ℂ torricelliRoot * C

theorem torricelliApexAB_def (A B : ℂ) :
    torricelliApexAB A B = torricelliRoot * A + starRingEnd ℂ torricelliRoot * B := rfl

theorem torricelliApexCA_def (A C : ℂ) :
    torricelliApexCA A C = torricelliRoot * C + starRingEnd ℂ torricelliRoot * A := rfl

theorem torricelliApexBC_def (B C : ℂ) :
    torricelliApexBC B C = torricelliRoot * B + starRingEnd ℂ torricelliRoot * C := rfl

/-- The external apex `D = torricelliApexAB A B` forms an equilateral triple with `A` and `B`. -/
theorem dist_torricelliApexAB (A B : ℂ) :
    dist A (torricelliApexAB A B) = dist A B ∧ dist B (torricelliApexAB A B) = dist A B := by
  have h1 : A - torricelliApexAB A B = starRingEnd ℂ torricelliRoot * (A - B) := by
    calc A - torricelliApexAB A B
        = (torricelliRoot + starRingEnd ℂ torricelliRoot) * A -
            (torricelliRoot * A + starRingEnd ℂ torricelliRoot * B) := by
          rw [torricelliRoot_add_conj, one_mul, torricelliApexAB_def]
      _ = starRingEnd ℂ torricelliRoot * (A - B) := by ring
  have h2 : B - torricelliApexAB A B = (-torricelliRoot) * (A - B) := by
    calc B - torricelliApexAB A B
        = (torricelliRoot + starRingEnd ℂ torricelliRoot) * B -
            (torricelliRoot * A + starRingEnd ℂ torricelliRoot * B) := by
          rw [torricelliRoot_add_conj, one_mul, torricelliApexAB_def]
      _ = (-torricelliRoot) * (A - B) := by ring
  refine ⟨?_, ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, h1, norm_mul, norm_conj_torricelliRoot, one_mul]
  · rw [dist_eq_norm, dist_eq_norm, h2, norm_mul, norm_neg, norm_torricelliRoot, one_mul]

/-- The external apex `E = torricelliApexCA A C` forms an equilateral triple with `A` and `C`. -/
theorem dist_torricelliApexCA (A C : ℂ) :
    dist A (torricelliApexCA A C) = dist A C ∧ dist C (torricelliApexCA A C) = dist A C := by
  have h := dist_torricelliApexAB C A
  change dist C (torricelliApexCA A C) = dist C A ∧ dist A (torricelliApexCA A C) = dist C A at h
  exact ⟨h.2.trans (dist_comm _ _), h.1.trans (dist_comm _ _)⟩

/-- The external apex `F = torricelliApexBC B C` forms an equilateral triple with `B` and `C`. -/
theorem dist_torricelliApexBC (B C : ℂ) :
    dist B (torricelliApexBC B C) = dist B C ∧ dist C (torricelliApexBC B C) = dist B C :=
  dist_torricelliApexAB B C

/-- The Torricelli vector `F - A` equals `torricelliPoint (B - A) (C - A)`. -/
theorem torricelliApexBC_sub_eq (A B C : ℂ) :
    torricelliApexBC B C - A = torricelliPoint (B - A) (C - A) := by
  simp only [torricelliApexBC_def, torricelliPoint_def]
  calc torricelliRoot * B + starRingEnd ℂ torricelliRoot * C - A
      = torricelliRoot * B + starRingEnd ℂ torricelliRoot * C -
          (torricelliRoot + starRingEnd ℂ torricelliRoot) * A := by
        rw [torricelliRoot_add_conj, one_mul]
    _ = torricelliRoot * (B - A) + starRingEnd ℂ torricelliRoot * (C - A) := by ring

/-- The three Torricelli segments `D - C`, `E - B`, and `F - A` differ by `2π / 3` rotations
(multiplication by `\bar{ζ₆} ^ 2` and `ζ₆ ^ 2`), hence have identical lengths. -/
theorem torricelliSegments_rotation (A B C : ℂ) :
    torricelliApexAB A B - C =
        (starRingEnd ℂ torricelliRoot) ^ 2 * (torricelliApexBC B C - A) ∧
      torricelliApexCA A C - B =
        torricelliRoot ^ 2 * (torricelliApexBC B C - A) := by
  constructor
  · simp only [torricelliApexAB_def, torricelliApexBC_def, conj_torricelliRoot_sq]
    have h1 : (-torricelliRoot) * torricelliRoot = starRingEnd ℂ torricelliRoot := by
      calc (-torricelliRoot) * torricelliRoot = -torricelliRoot ^ 2 := by ring
        _ = starRingEnd ℂ torricelliRoot := by rw [torricelliRoot_sq, neg_neg]
    have h2 : (-torricelliRoot) * starRingEnd ℂ torricelliRoot = -1 := by
      rw [neg_mul, torricelliRoot_mul_conj]
    calc torricelliRoot * A + starRingEnd ℂ torricelliRoot * B - C
        = ((-torricelliRoot) * torricelliRoot) * B +
            ((-torricelliRoot) * starRingEnd ℂ torricelliRoot) * C + torricelliRoot * A := by
          rw [h1, h2]; ring
      _ = (-torricelliRoot) * (torricelliRoot * B + starRingEnd ℂ torricelliRoot * C - A) := by
          ring
  · simp only [torricelliApexCA_def, torricelliApexBC_def, torricelliRoot_sq]
    have h1 : (-starRingEnd ℂ torricelliRoot) * torricelliRoot = -1 := by
      rw [neg_mul, conj_mul_torricelliRoot]
    have h2 : (-starRingEnd ℂ torricelliRoot) * starRingEnd ℂ torricelliRoot = torricelliRoot := by
      calc (-starRingEnd ℂ torricelliRoot) * starRingEnd ℂ torricelliRoot
          = -(starRingEnd ℂ torricelliRoot) ^ 2 := by ring
        _ = torricelliRoot := by rw [conj_torricelliRoot_sq, neg_neg]
    calc torricelliRoot * C + starRingEnd ℂ torricelliRoot * A - B
        = ((-starRingEnd ℂ torricelliRoot) * torricelliRoot) * B +
            ((-starRingEnd ℂ torricelliRoot) * starRingEnd ℂ torricelliRoot) * C +
            starRingEnd ℂ torricelliRoot * A := by
          rw [h1, h2]; ring
      _ = (-starRingEnd ℂ torricelliRoot) *
            (torricelliRoot * B + starRingEnd ℂ torricelliRoot * C - A) := by ring

/-- Length equality `|D C| = |B E| = |A F| = ‖torricelliPoint (B - A) (C - A)‖`. -/
theorem dist_torricelliSegments_eq (A B C : ℂ) :
    dist (torricelliApexAB A B) C = ‖torricelliPoint (B - A) (C - A)‖ ∧
      dist B (torricelliApexCA A C) = ‖torricelliPoint (B - A) (C - A)‖ ∧
      dist A (torricelliApexBC B C) = ‖torricelliPoint (B - A) (C - A)‖ := by
  obtain ⟨hDC, hEB⟩ := torricelliSegments_rotation A B C
  have hFA := torricelliApexBC_sub_eq A B C
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_eq_norm, hDC, norm_mul, norm_pow, norm_conj_torricelliRoot, one_pow, one_mul, hFA]
  · rw [dist_comm, dist_eq_norm, hEB, norm_mul, norm_pow, norm_torricelliRoot, one_pow, one_mul,
      hFA]
  · rw [dist_comm, dist_eq_norm, hFA]

/-- Norm-squared formula `‖torricelliPoint z w‖² = ‖z‖² + ‖w‖² - ⟪z, w⟫ + √3 Im(\bar{z} w)`. -/
theorem normSq_torricelliPoint (z w : ℂ) :
    ‖torricelliPoint z w‖ ^ 2 =
      ‖z‖ ^ 2 + ‖w‖ ^ 2 - ⟪z, w⟫ + √3 * (starRingEnd ℂ z * w).im := by
  have hre : ⟪z, w⟫ = z.re * w.re + z.im * w.im := by
    rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have him : (starRingEnd ℂ z * w).im = z.re * w.im - z.im * w.re := by
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    hre, him]
  simp only [torricelliPoint_def, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, torricelliRoot_re, torricelliRoot_im,
    conj_torricelliRoot_re, conj_torricelliRoot_im]
  apply sub_eq_zero.mp
  ring_nf
  rw [h3]
  ring

/-- Whenever `0 < (starRingEnd ℂ z * w).im`, `torricelliPoint z w ≠ 0`. -/
theorem torricelliPoint_ne_zero_of_im_pos {z w : ℂ} (hzw : 0 < (starRingEnd ℂ z * w).im) :
    torricelliPoint z w ≠ 0 := by
  intro h0
  have hsq : ‖torricelliPoint z w‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
  rw [normSq_torricelliPoint] at hsq
  have hhalf : 0 ≤ ‖z‖ ^ 2 + ‖w‖ ^ 2 - ⟪z, w⟫ := by
    have hcs : ⟪z, w⟫ ≤ ‖z‖ * ‖w‖ := real_inner_le_norm z w
    nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
  have hs3 : 0 < √3 * (starRingEnd ℂ z * w).im := by positivity
  linarith

private lemma neg_norm_mul_add_two_inner_pos_iff {R D : ℝ} (hD : 0 < D) :
    -(√(R ^ 2 + D ^ 2)) < 2 * R ↔ 0 < R + D / √3 := by
  have hsqrt3_pos : (0 : ℝ) < √3 := by positivity
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  by_cases hR : 0 ≤ R
  · constructor <;> intro _
    · positivity
    · have hpos : 0 < √(R ^ 2 + D ^ 2) := Real.sqrt_pos.mpr (by positivity)
      linarith
  · have hRn : R < 0 := lt_of_not_ge hR
    have h1 : -(√(R ^ 2 + D ^ 2)) < 2 * R ↔ -(2 * R) < √(R ^ 2 + D ^ 2) :=
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have h2 : -(2 * R) < √(R ^ 2 + D ^ 2) ↔ (-(2 * R)) ^ 2 < R ^ 2 + D ^ 2 := by
      have hs := (sq_lt_sq₀ (a := -(2 * R)) (b := √(R ^ 2 + D ^ 2))
        (by linarith) (Real.sqrt_nonneg _)).symm
      rwa [Real.sq_sqrt (by positivity)] at hs
    have h3iff : (-(2 * R)) ^ 2 < R ^ 2 + D ^ 2 ↔ (-(√3 * R)) ^ 2 < D ^ 2 := by
      have hsq : (-(√3 * R)) ^ 2 = 3 * R ^ 2 := by
        calc (-(√3 * R)) ^ 2 = √3 ^ 2 * R ^ 2 := by ring
          _ = 3 * R ^ 2 := by rw [h3]
      rw [hsq]
      constructor <;> intro h <;> linarith
    have h4 : (-(√3 * R)) ^ 2 < D ^ 2 ↔ -(√3 * R) < D :=
      sq_lt_sq₀ (a := -(√3 * R)) (b := D) (by nlinarith) hD.le
    have h5 : -(√3 * R) < D ↔ 0 < R + D / √3 := by
      have heq : R + D / √3 = (√3 * R + D) / √3 := by field_simp [hsqrt3_pos.ne']
      rw [heq, div_pos_iff_of_pos_right hsqrt3_pos]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    exact h1.trans (h2.trans (h3iff.trans (h4.trans h5)))

private lemma neg_norm_mul_add_two_inner_nonneg_iff {R D : ℝ} (hD : 0 < D) :
    -(√(R ^ 2 + D ^ 2)) ≤ 2 * R ↔ 0 ≤ R + D / √3 := by
  have hsqrt3_pos : (0 : ℝ) < √3 := by positivity
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  by_cases hR : 0 ≤ R
  · constructor <;> intro _
    · positivity
    · have hnn : 0 ≤ √(R ^ 2 + D ^ 2) := Real.sqrt_nonneg _
      linarith
  · have hRn : R < 0 := lt_of_not_ge hR
    have h1 : -(√(R ^ 2 + D ^ 2)) ≤ 2 * R ↔ -(2 * R) ≤ √(R ^ 2 + D ^ 2) :=
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have h2 : -(2 * R) ≤ √(R ^ 2 + D ^ 2) ↔ (-(2 * R)) ^ 2 ≤ R ^ 2 + D ^ 2 := by
      have hs := (sq_le_sq₀ (a := -(2 * R)) (b := √(R ^ 2 + D ^ 2))
        (by linarith) (Real.sqrt_nonneg _)).symm
      rwa [Real.sq_sqrt (by positivity)] at hs
    have h3iff : (-(2 * R)) ^ 2 ≤ R ^ 2 + D ^ 2 ↔ (-(√3 * R)) ^ 2 ≤ D ^ 2 := by
      have hsq : (-(√3 * R)) ^ 2 = 3 * R ^ 2 := by
        calc (-(√3 * R)) ^ 2 = √3 ^ 2 * R ^ 2 := by ring
          _ = 3 * R ^ 2 := by rw [h3]
      rw [hsq]
      constructor <;> intro h <;> linarith
    have h4 : (-(√3 * R)) ^ 2 ≤ D ^ 2 ↔ -(√3 * R) ≤ D :=
      sq_le_sq₀ (a := -(√3 * R)) (b := D) (by nlinarith) hD.le
    have h5 : -(√3 * R) ≤ D ↔ 0 ≤ R + D / √3 := by
      have heq : R + D / √3 = (√3 * R + D) / √3 := by field_simp [hsqrt3_pos.ne']
      rw [heq]
      exact ⟨fun h ↦ div_nonneg (by linarith) hsqrt3_pos.le,
        fun h ↦ by
          have hmul : 0 ≤ (√3 * R + D) / √3 * √3 := mul_nonneg h hsqrt3_pos.le
          rw [div_mul_cancel₀ _ hsqrt3_pos.ne'] at hmul
          linarith⟩
    exact h1.trans (h2.trans (h3iff.trans (h4.trans h5)))

private lemma norm_mul_norm_eq_sqrt_inner_sq_add_im_sq (a b : ℂ) :
    ‖a‖ * ‖b‖ = √(⟪a, b⟫ ^ 2 + (starRingEnd ℂ a * b).im ^ 2) := by
  have hsq : (‖a‖ * ‖b‖) ^ 2 = ⟪a, b⟫ ^ 2 + (starRingEnd ℂ a * b).im ^ 2 := by
    have him : (starRingEnd ℂ a * b).im = a.re * b.im - a.im * b.re := by
      rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    have hre : ⟪a, b⟫ = a.re * b.re + a.im * b.im := by
      rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hre, him,
      Complex.normSq_apply, Complex.normSq_apply]
    ring
  rw [← hsq, Real.sqrt_sq (mul_nonneg (norm_nonneg a) (norm_nonneg b))]

private lemma cos_two_pi_div_three_c : Real.cos (2 * π / 3) = -(1 / 2) := by
  rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma angle_lt_two_pi_div_three_iff_torricelliExpr {a b : ℂ}
    (hD : 0 < (starRingEnd ℂ a * b).im) :
    InnerProductGeometry.angle a b < 2 * π / 3 ↔ 0 < ⟪a, b⟫ + (starRingEnd ℂ a * b).im / √3 := by
  have ha : a ≠ 0 := by rintro rfl; simp at hD
  have hb : b ≠ 0 := by rintro rfl; simp at hD
  have hπ_mem : 2 * π / 3 ∈ Set.Icc (0 : ℝ) π := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hAng_mem : InnerProductGeometry.angle a b ∈ Set.Icc (0 : ℝ) π :=
    ⟨InnerProductGeometry.angle_nonneg a b, InnerProductGeometry.angle_le_pi a b⟩
  have hcos_lt : InnerProductGeometry.angle a b < 2 * π / 3 ↔
      -(1 / 2 : ℝ) < Real.cos (InnerProductGeometry.angle a b) := by
    rw [← cos_two_pi_div_three_c]
    exact (Real.strictAntiOn_cos.lt_iff_gt hπ_mem hAng_mem).symm
  have hnorm_pos : 0 < ‖a‖ * ‖b‖ := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
  have hinner_lt : -(1 / 2 : ℝ) < Real.cos (InnerProductGeometry.angle a b) ↔
      -(‖a‖ * ‖b‖) < 2 * ⟪a, b⟫ := by
    rw [InnerProductGeometry.cos_angle, lt_div_iff₀ hnorm_pos]
    constructor <;> intro h <;> linarith
  rw [hcos_lt, hinner_lt, norm_mul_norm_eq_sqrt_inner_sq_add_im_sq,
    neg_norm_mul_add_two_inner_pos_iff hD]

private lemma angle_le_two_pi_div_three_iff_torricelliExpr {a b : ℂ}
    (hD : 0 < (starRingEnd ℂ a * b).im) :
    InnerProductGeometry.angle a b ≤ 2 * π / 3 ↔ 0 ≤ ⟪a, b⟫ + (starRingEnd ℂ a * b).im / √3 := by
  have ha : a ≠ 0 := by rintro rfl; simp at hD
  have hb : b ≠ 0 := by rintro rfl; simp at hD
  have hπ_mem : 2 * π / 3 ∈ Set.Icc (0 : ℝ) π := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hAng_mem : InnerProductGeometry.angle a b ∈ Set.Icc (0 : ℝ) π :=
    ⟨InnerProductGeometry.angle_nonneg a b, InnerProductGeometry.angle_le_pi a b⟩
  have hcos_le : InnerProductGeometry.angle a b ≤ 2 * π / 3 ↔
      -(1 / 2 : ℝ) ≤ Real.cos (InnerProductGeometry.angle a b) := by
    rw [← cos_two_pi_div_three_c]
    exact (Real.strictAntiOn_cos.le_iff_ge hπ_mem hAng_mem).symm
  have hnorm_pos : 0 < ‖a‖ * ‖b‖ := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
  have hinner_le : -(1 / 2 : ℝ) ≤ Real.cos (InnerProductGeometry.angle a b) ↔
      -(‖a‖ * ‖b‖) ≤ 2 * ⟪a, b⟫ := by
    rw [InnerProductGeometry.cos_angle, le_div_iff₀ hnorm_pos]
    constructor <;> intro h <;> linarith
  rw [hcos_le, hinner_le, norm_mul_norm_eq_sqrt_inner_sq_add_im_sq,
    neg_norm_mul_add_two_inner_nonneg_iff hD]

/-- First Torricelli barycentric coordinate `s = (⟪z, w⟫ + Im(\bar{z} w)/√3) / ‖u‖²`,
giving `‖P₀‖ / ‖u‖` when all angles are at most `2π / 3`. -/
noncomputable def torricelliCoordS (z w : ℂ) : ℝ :=
  (⟪z, w⟫ + (starRingEnd ℂ z * w).im / √3) / ‖torricelliPoint z w‖ ^ 2

/-- Definitional unfolding of `EuclideanGeometry.torricelliCoordS`. -/
theorem torricelliCoordS_def (z w : ℂ) :
    torricelliCoordS z w =
      (⟪z, w⟫ + (starRingEnd ℂ z * w).im / √3) / ‖torricelliPoint z w‖ ^ 2 :=
  rfl

/-- Second Torricelli barycentric coordinate `t₁`, giving `‖z - P₀‖ / ‖u‖` when all angles are at
most `2π / 3`. -/
noncomputable def torricelliCoordT1 (z w : ℂ) : ℝ :=
  (⟪-z, w - z⟫ + (starRingEnd ℂ z * w).im / √3) / ‖torricelliPoint z w‖ ^ 2

/-- Definitional unfolding of `EuclideanGeometry.torricelliCoordT1`. -/
theorem torricelliCoordT1_def (z w : ℂ) :
    torricelliCoordT1 z w =
      (⟪-z, w - z⟫ + (starRingEnd ℂ z * w).im / √3) / ‖torricelliPoint z w‖ ^ 2 :=
  rfl

/-- Third Torricelli barycentric coordinate `t₂`, giving `‖w - P₀‖ / ‖u‖` when all angles are at
most `2π / 3`. -/
noncomputable def torricelliCoordT2 (z w : ℂ) : ℝ :=
  (⟪-w, z - w⟫ + (starRingEnd ℂ z * w).im / √3) / ‖torricelliPoint z w‖ ^ 2

/-- Definitional unfolding of `EuclideanGeometry.torricelliCoordT2`. -/
theorem torricelliCoordT2_def (z w : ℂ) :
    torricelliCoordT2 z w =
      (⟪-w, z - w⟫ + (starRingEnd ℂ z * w).im / √3) / ‖torricelliPoint z w‖ ^ 2 :=
  rfl

/-- The three Torricelli barycentric coordinates sum to `1` whenever `torricelliPoint z w ≠ 0`. -/
theorem torricelliCoordS_add_t1_add_t2 {z w : ℂ} (hu : torricelliPoint z w ≠ 0) :
    torricelliCoordS z w + torricelliCoordT1 z w + torricelliCoordT2 z w = 1 := by
  have hu2 : ‖torricelliPoint z w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hsum : ⟪z, w⟫ + ⟪-z, w - z⟫ + ⟪-w, z - w⟫ = ‖z‖ ^ 2 + ‖w‖ ^ 2 - ⟪z, w⟫ := by
    rw [inner_neg_left, inner_neg_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm w z]
    ring
  have hsqrt3 : (0 : ℝ) < √3 := by positivity
  have h3 : (3 : ℝ) / √3 = √3 := by
    rw [div_eq_iff hsqrt3.ne', Real.mul_self_sqrt (by positivity)]
  simp only [torricelliCoordS, torricelliCoordT1, torricelliCoordT2]
  rw [← add_div, ← add_div, div_eq_one_iff_eq hu2, normSq_torricelliPoint]
  have hD : (starRingEnd ℂ z * w).im / √3 + (starRingEnd ℂ z * w).im / √3 +
      (starRingEnd ℂ z * w).im / √3 = √3 * (starRingEnd ℂ z * w).im := by
    calc (starRingEnd ℂ z * w).im / √3 + (starRingEnd ℂ z * w).im / √3 +
          (starRingEnd ℂ z * w).im / √3
        = ((3 : ℝ) / √3) * (starRingEnd ℂ z * w).im := by ring
      _ = √3 * (starRingEnd ℂ z * w).im := by rw [h3]
  linarith

/-- Decomposition `z = (s + t₁ \bar{ζ₆}) u` when `0 < (starRingEnd ℂ z * w).im`. -/
theorem eq_torricelliCoord_mul_torricelliPoint_fst {z w : ℂ}
    (hzw : 0 < (starRingEnd ℂ z * w).im) :
    z = ((torricelliCoordS z w : ℂ) +
        (torricelliCoordT1 z w : ℂ) * starRingEnd ℂ torricelliRoot) * torricelliPoint z w := by
  let u := torricelliPoint z w
  have hu : u ≠ 0 := torricelliPoint_ne_zero_of_im_pos hzw
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have husq : u * starRingEnd ℂ u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre : ⟪z, w⟫ = z.re * w.re + z.im * w.im := by
    rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have him : (starRingEnd ℂ z * w).im = z.re * w.im - z.im * w.re := by
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hinner : ⟪-z, w - z⟫ = z.re ^ 2 + z.im ^ 2 - (z.re * w.re + z.im * w.im) := by
    rw [inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, hre,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h1 : √3 * (‖u‖ ^ 2 * torricelliCoordT1 z w) =
      √3 * ⟪-z, w - z⟫ + (starRingEnd ℂ z * w).im := by
    simp only [torricelliCoordT1, u]
    rw [mul_div_cancel₀ _ hu2, mul_add, mul_div_cancel₀ _ (by positivity : √3 ≠ 0)]
  have h2 : √3 * (‖u‖ ^ 2 * torricelliCoordS z w) =
      √3 * ⟪z, w⟫ + (starRingEnd ℂ z * w).im := by
    simp only [torricelliCoordS, u]
    rw [mul_div_cancel₀ _ hu2, mul_add, mul_div_cancel₀ _ (by positivity : √3 ≠ 0)]
  have hsqrt3 : √3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hLHS_im : (starRingEnd ℂ u * z).im = -(√3 / 2) * (‖u‖ ^ 2 * torricelliCoordT1 z w) := by
    have hscaled : 2 * (starRingEnd ℂ u * z).im = -(√3 * (‖u‖ ^ 2 * torricelliCoordT1 z w)) := by
      rw [h1, hinner, him]
      simp only [u, torricelliPoint_def, Complex.mul_im, Complex.mul_re, Complex.add_re,
        Complex.add_im, Complex.conj_re, Complex.conj_im, torricelliRoot_re, torricelliRoot_im]
      apply sub_eq_zero.mp
      ring_nf
    linarith
  have hLHS_re : (starRingEnd ℂ u * z).re =
      ‖u‖ ^ 2 * (torricelliCoordS z w + (1 / 2) * torricelliCoordT1 z w) := by
    have hscaled : 2 * √3 * (starRingEnd ℂ u * z).re =
        2 * (√3 * (‖u‖ ^ 2 * torricelliCoordS z w)) + √3 * (‖u‖ ^ 2 * torricelliCoordT1 z w) := by
      rw [h1, h2, hinner, hre, him]
      simp only [u, torricelliPoint_def, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.conj_re, Complex.conj_im, torricelliRoot_re, torricelliRoot_im]
      apply sub_eq_zero.mp
      ring_nf
      rw [hsqrt3]
      ring
    have hscaled' : 2 * √3 * (starRingEnd ℂ u * z).re =
        2 * √3 * (‖u‖ ^ 2 * (torricelliCoordS z w + (1 / 2) * torricelliCoordT1 z w)) := by
      linarith
    exact mul_left_cancel₀ (by positivity : (2 * √3 : ℝ) ≠ 0) hscaled'
  have hprod : starRingEnd ℂ u * z = ((‖u‖ ^ 2 : ℝ) : ℂ) * ((torricelliCoordS z w : ℂ) +
      (torricelliCoordT1 z w : ℂ) * starRingEnd ℂ torricelliRoot) := by
    apply Complex.ext
    · rw [hLHS_re]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.add_im, conj_torricelliRoot_re, conj_torricelliRoot_im]
      ring
    · rw [hLHS_im]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.add_im, conj_torricelliRoot_re, conj_torricelliRoot_im]
      ring
  have hmul := congrArg (fun x ↦ u * x) hprod
  have hleft : u * (starRingEnd ℂ u * z) = ((‖u‖ ^ 2 : ℝ) : ℂ) * z := by
    rw [← mul_assoc, husq]
  have hright : u * (((‖u‖ ^ 2 : ℝ) : ℂ) * ((torricelliCoordS z w : ℂ) +
      (torricelliCoordT1 z w : ℂ) * starRingEnd ℂ torricelliRoot)) =
      ((‖u‖ ^ 2 : ℝ) : ℂ) * (((torricelliCoordS z w : ℂ) +
        (torricelliCoordT1 z w : ℂ) * starRingEnd ℂ torricelliRoot) * u) := by ring
  rw [hleft, hright] at hmul
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hu2) hmul

/-- Decomposition `w = (s + t₂ ζ₆) u` when `0 < (starRingEnd ℂ z * w).im`. -/
theorem eq_torricelliCoord_mul_torricelliPoint_snd {z w : ℂ}
    (hzw : 0 < (starRingEnd ℂ z * w).im) :
    w = ((torricelliCoordS z w : ℂ) +
        (torricelliCoordT2 z w : ℂ) * torricelliRoot) * torricelliPoint z w := by
  have hu : torricelliPoint z w ≠ 0 := torricelliPoint_ne_zero_of_im_pos hzw
  have hsum : (torricelliCoordT2 z w : ℂ) =
      1 - (torricelliCoordS z w : ℂ) - (torricelliCoordT1 z w : ℂ) := by
    have := torricelliCoordS_add_t1_add_t2 hu
    exact_mod_cast (by linarith : torricelliCoordT2 z w =
      1 - torricelliCoordS z w - torricelliCoordT1 z w)
  have hz := eq_torricelliCoord_mul_torricelliPoint_fst hzw
  have hw := eq_of_torricelliPoint_eq (rfl : torricelliPoint z w = torricelliPoint z w)
  calc w = starRingEnd ℂ torricelliRoot * z + torricelliRoot * torricelliPoint z w := hw
    _ = starRingEnd ℂ torricelliRoot * (((torricelliCoordS z w : ℂ) +
            (torricelliCoordT1 z w : ℂ) * starRingEnd ℂ torricelliRoot) * torricelliPoint z w) +
          torricelliRoot * torricelliPoint z w := by nth_rw 1 [hz]
    _ = (starRingEnd ℂ torricelliRoot * ((torricelliCoordS z w : ℂ) +
            (torricelliCoordT1 z w : ℂ) * starRingEnd ℂ torricelliRoot) + torricelliRoot) *
          torricelliPoint z w := by ring
    _ = ((torricelliCoordS z w : ℂ) +
          (1 - (torricelliCoordS z w : ℂ) - (torricelliCoordT1 z w : ℂ)) * torricelliRoot) *
          torricelliPoint z w := by
        congr 1
        have hcr : starRingEnd ℂ torricelliRoot = 1 - torricelliRoot := by
          rw [← torricelliRoot_add_conj]; ring
        calc starRingEnd ℂ torricelliRoot * ((torricelliCoordS z w : ℂ) +
                (torricelliCoordT1 z w : ℂ) * starRingEnd ℂ torricelliRoot) + torricelliRoot
            = (torricelliCoordS z w : ℂ) * starRingEnd ℂ torricelliRoot +
                (torricelliCoordT1 z w : ℂ) * (starRingEnd ℂ torricelliRoot) ^ 2 +
                torricelliRoot := by ring
          _ = (torricelliCoordS z w : ℂ) * (1 - torricelliRoot) +
                (torricelliCoordT1 z w : ℂ) * (-torricelliRoot) + torricelliRoot := by
              rw [conj_torricelliRoot_sq, hcr]
          _ = (torricelliCoordS z w : ℂ) +
                (1 - (torricelliCoordS z w : ℂ) - (torricelliCoordT1 z w : ℂ)) *
                  torricelliRoot := by ring
    _ = ((torricelliCoordS z w : ℂ) + (torricelliCoordT2 z w : ℂ) * torricelliRoot) *
          torricelliPoint z w := by rw [← hsum]

private lemma im_fst_sub_neg_eq {z w : ℂ} :
    (starRingEnd ℂ (w - z) * (-z)).im = (starRingEnd ℂ z * w).im := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im, Complex.neg_re, Complex.neg_im]
  ring

private lemma im_neg_snd_sub_eq {z w : ℂ} :
    (starRingEnd ℂ (-w) * (z - w)).im = (starRingEnd ℂ z * w).im := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im, Complex.neg_re, Complex.neg_im]
  ring

/-- **Complex-coordinate equivalence for strict `2π / 3` angles**: for `0 < Im(\bar{z} w)`,
`AllAnglesLtTwoPiDivThree 0 z w` holds if and only if all three Torricelli coordinates are
strictly positive. -/
theorem allAnglesLtTwoPiDivThree_zero_iff_torricelliCoords {z w : ℂ}
    (hzw : 0 < (starRingEnd ℂ z * w).im) :
    AllAnglesLtTwoPiDivThree 0 z w ↔
      0 < torricelliCoordS z w ∧ 0 < torricelliCoordT1 z w ∧ 0 < torricelliCoordT2 z w := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hzw
  have hw0 : w ≠ 0 := by rintro rfl; simp at hzw
  have hzw_ne : z ≠ w := by
    rintro rfl
    simp [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hzw
    linarith
  have hu2pos : 0 < ‖torricelliPoint z w‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (torricelliPoint_ne_zero_of_im_pos hzw))
  have hD_wz : 0 < (starRingEnd ℂ (w - z) * (-z)).im := by rwa [im_fst_sub_neg_eq]
  have hD_zw : 0 < (starRingEnd ℂ (-w) * (z - w)).im := by rwa [im_neg_snd_sub_eq]
  have hAng0 : ∠ z 0 w < 2 * π / 3 ↔ 0 < torricelliCoordS z w := by
    change InnerProductGeometry.angle (z - 0) (w - 0) < 2 * π / 3 ↔ _
    rw [sub_zero, sub_zero, angle_lt_two_pi_div_three_iff_torricelliExpr hzw, torricelliCoordS]
    exact (div_pos_iff_of_pos_right hu2pos).symm
  have hAngZ : ∠ (0 : ℂ) z w < 2 * π / 3 ↔ 0 < torricelliCoordT1 z w := by
    change InnerProductGeometry.angle (0 - z) (w - z) < 2 * π / 3 ↔ _
    rw [zero_sub, InnerProductGeometry.angle_comm (-z) (w - z),
      angle_lt_two_pi_div_three_iff_torricelliExpr hD_wz, torricelliCoordT1,
      real_inner_comm (w - z) (-z), im_fst_sub_neg_eq]
    exact (div_pos_iff_of_pos_right hu2pos).symm
  have hAngW : ∠ (0 : ℂ) w z < 2 * π / 3 ↔ 0 < torricelliCoordT2 z w := by
    change InnerProductGeometry.angle (0 - w) (z - w) < 2 * π / 3 ↔ _
    rw [zero_sub, angle_lt_two_pi_div_three_iff_torricelliExpr hD_zw, torricelliCoordT2,
      im_neg_snd_sub_eq]
    exact (div_pos_iff_of_pos_right hu2pos).symm
  simp only [allAnglesLtTwoPiDivThree_def]
  exact ⟨fun h ↦ ⟨hAng0.mp h.2.2.2.1, hAngZ.mp h.2.2.2.2.1, hAngW.mp h.2.2.2.2.2⟩,
    fun h ↦ ⟨hz0.symm, hzw_ne, hw0.symm, hAng0.mpr h.1, hAngZ.mpr h.2.1, hAngW.mpr h.2.2⟩⟩

/-- **Complex-coordinate equivalence for weak `2π / 3` angles**: for `0 < Im(\bar{z} w)`,
`AllAnglesLeTwoPiDivThree 0 z w` holds if and only if all three Torricelli coordinates are
nonnegative. -/
theorem allAnglesLeTwoPiDivThree_zero_iff_torricelliCoords {z w : ℂ}
    (hzw : 0 < (starRingEnd ℂ z * w).im) :
    AllAnglesLeTwoPiDivThree 0 z w ↔
      0 ≤ torricelliCoordS z w ∧ 0 ≤ torricelliCoordT1 z w ∧ 0 ≤ torricelliCoordT2 z w := by
  have hu2pos : 0 < ‖torricelliPoint z w‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (torricelliPoint_ne_zero_of_im_pos hzw))
  have hD_wz : 0 < (starRingEnd ℂ (w - z) * (-z)).im := by rwa [im_fst_sub_neg_eq]
  have hD_zw : 0 < (starRingEnd ℂ (-w) * (z - w)).im := by rwa [im_neg_snd_sub_eq]
  have hAng0 : ∠ z 0 w ≤ 2 * π / 3 ↔ 0 ≤ torricelliCoordS z w := by
    change InnerProductGeometry.angle (z - 0) (w - 0) ≤ 2 * π / 3 ↔ _
    rw [sub_zero, sub_zero, angle_le_two_pi_div_three_iff_torricelliExpr hzw, torricelliCoordS]
    exact ⟨fun h ↦ div_nonneg h hu2pos.le,
      fun h ↦ by have h' := mul_nonneg h hu2pos.le; rwa [div_mul_cancel₀ _ hu2pos.ne'] at h'⟩
  have hAngZ : ∠ (0 : ℂ) z w ≤ 2 * π / 3 ↔ 0 ≤ torricelliCoordT1 z w := by
    change InnerProductGeometry.angle (0 - z) (w - z) ≤ 2 * π / 3 ↔ _
    rw [zero_sub, InnerProductGeometry.angle_comm (-z) (w - z),
      angle_le_two_pi_div_three_iff_torricelliExpr hD_wz, torricelliCoordT1,
      real_inner_comm (w - z) (-z), im_fst_sub_neg_eq]
    exact ⟨fun h ↦ div_nonneg h hu2pos.le,
      fun h ↦ by have h' := mul_nonneg h hu2pos.le; rwa [div_mul_cancel₀ _ hu2pos.ne'] at h'⟩
  have hAngW : ∠ (0 : ℂ) w z ≤ 2 * π / 3 ↔ 0 ≤ torricelliCoordT2 z w := by
    change InnerProductGeometry.angle (0 - w) (z - w) ≤ 2 * π / 3 ↔ _
    rw [zero_sub, angle_le_two_pi_div_three_iff_torricelliExpr hD_zw, torricelliCoordT2,
      im_neg_snd_sub_eq]
    exact ⟨fun h ↦ div_nonneg h hu2pos.le,
      fun h ↦ by have h' := mul_nonneg h hu2pos.le; rwa [div_mul_cancel₀ _ hu2pos.ne'] at h'⟩
  simp only [allAnglesLeTwoPiDivThree_def]
  exact ⟨fun h ↦ ⟨hAng0.mp h.1, hAngZ.mp h.2.1, hAngW.mp h.2.2⟩,
    fun h ↦ ⟨hAng0.mpr h.1, hAngZ.mpr h.2.1, hAngW.mpr h.2.2⟩⟩

/-- Explicit planar Fermat--Torricelli point `A + s • torricelliPoint (B - A) (C - A)` for a
positively oriented triangle `(A, B, C)` in `ℂ`. -/
noncomputable def torricelliFermatPoint (A B C : ℂ) : ℂ :=
  A + (torricelliCoordS (B - A) (C - A) : ℂ) * torricelliPoint (B - A) (C - A)

/-- Definitional unfolding of `EuclideanGeometry.torricelliFermatPoint`. -/
theorem torricelliFermatPoint_def (A B C : ℂ) :
    torricelliFermatPoint A B C =
      A + (torricelliCoordS (B - A) (C - A) : ℂ) * torricelliPoint (B - A) (C - A) :=
  rfl

/-- Translation covariance of `torricelliFermatPoint`. -/
@[simp]
theorem torricelliFermatPoint_sub_self (A B C : ℂ) :
    torricelliFermatPoint A B C - A =
      (torricelliCoordS (B - A) (C - A) : ℂ) * torricelliPoint (B - A) (C - A) := by
  simp only [torricelliFermatPoint_def, add_sub_cancel_left]

/-- Exact leg vectors from `P₀ = torricelliFermatPoint A B C` to `A, B, C` in terms of
`u = torricelliPoint (B - A) (C - A)`. -/
theorem torricelliFermatPoint_legs {A B C : ℂ}
    (hABC : 0 < (starRingEnd ℂ (B - A) * (C - A)).im) :
    let u := torricelliPoint (B - A) (C - A)
    let P₀ := torricelliFermatPoint A B C
    A - P₀ = (-(torricelliCoordS (B - A) (C - A) : ℂ)) * u ∧
      B - P₀ = (torricelliCoordT1 (B - A) (C - A) : ℂ) * (starRingEnd ℂ torricelliRoot * u) ∧
      C - P₀ = (torricelliCoordT2 (B - A) (C - A) : ℂ) * (torricelliRoot * u) := by
  dsimp only
  have hz := eq_torricelliCoord_mul_torricelliPoint_fst hABC
  have hw := eq_torricelliCoord_mul_torricelliPoint_snd hABC
  refine ⟨?_, ?_, ?_⟩
  · simp only [torricelliFermatPoint_def]; ring
  · calc B - (A + (torricelliCoordS (B - A) (C - A) : ℂ) * torricelliPoint (B - A) (C - A))
        = (B - A) - (torricelliCoordS (B - A) (C - A) : ℂ) *
            torricelliPoint (B - A) (C - A) := by ring
      _ = (torricelliCoordT1 (B - A) (C - A) : ℂ) *
            (starRingEnd ℂ torricelliRoot * torricelliPoint (B - A) (C - A)) := by
          nth_rw 1 [hz]; ring
  · calc C - (A + (torricelliCoordS (B - A) (C - A) : ℂ) * torricelliPoint (B - A) (C - A))
        = (C - A) - (torricelliCoordS (B - A) (C - A) : ℂ) *
            torricelliPoint (B - A) (C - A) := by ring
      _ = (torricelliCoordT2 (B - A) (C - A) : ℂ) *
            (torricelliRoot * torricelliPoint (B - A) (C - A)) := by
          nth_rw 1 [hw]; ring

private lemma allAnglesLe_translate_zero {A B C : ℂ} (h : AllAnglesLeTwoPiDivThree A B C) :
    AllAnglesLeTwoPiDivThree 0 (B - A) (C - A) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [← sub_self A, angle_sub_const] using h.1
  · simpa only [← sub_self A, angle_sub_const] using h.2.1
  · simpa only [← sub_self A, angle_sub_const] using h.2.2

private lemma allAnglesLt_translate_zero {A B C : ℂ} (h : AllAnglesLtTwoPiDivThree A B C) :
    AllAnglesLtTwoPiDivThree 0 (B - A) (C - A) := by
  refine ⟨(sub_ne_zero.mpr h.1.symm).symm, fun heq ↦ h.2.1 (by linear_combination heq),
    (sub_ne_zero.mpr h.2.2.1.symm).symm, ?_, ?_, ?_⟩
  · simpa only [← sub_self A, angle_sub_const] using h.2.2.2.1
  · simpa only [← sub_self A, angle_sub_const] using h.2.2.2.2.1
  · simpa only [← sub_self A, angle_sub_const] using h.2.2.2.2.2

/-- Concurrence of the three Torricelli segments `[C, D]`, `[B, E]`, `[A, F]` at `P₀` whenever all
interior angles are at most `2π / 3`. -/
theorem torricelliFermatPoint_mem_segments {A B C : ℂ}
    (hABC : 0 < (starRingEnd ℂ (B - A) * (C - A)).im)
    (hAng : AllAnglesLeTwoPiDivThree A B C) :
    let P₀ := torricelliFermatPoint A B C
    P₀ ∈ segment ℝ A (torricelliApexBC B C) ∧
      P₀ ∈ segment ℝ C (torricelliApexAB A B) ∧
      P₀ ∈ segment ℝ B (torricelliApexCA A C) := by
  obtain ⟨hs, ht1, ht2⟩ :=
    (allAnglesLeTwoPiDivThree_zero_iff_torricelliCoords hABC).mp (allAnglesLe_translate_zero hAng)
  have hu : torricelliPoint (B - A) (C - A) ≠ 0 := torricelliPoint_ne_zero_of_im_pos hABC
  have hsum := torricelliCoordS_add_t1_add_t2 hu
  have hFA := torricelliApexBC_sub_eq A B C
  obtain ⟨hDC, hEB⟩ := torricelliSegments_rotation A B C
  obtain ⟨_, hBP, hCP⟩ := torricelliFermatPoint_legs hABC
  refine ⟨?_, ?_, ?_⟩
  · rw [segment_eq_image_lineMap]
    refine ⟨torricelliCoordS (B - A) (C - A), ⟨hs, by linarith⟩, ?_⟩
    rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, hFA, Complex.real_smul]
    simp [torricelliFermatPoint_def, add_comm]
  · rw [segment_eq_image_lineMap]
    refine ⟨torricelliCoordT2 (B - A) (C - A), ⟨ht2, by linarith⟩, ?_⟩
    rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, Complex.real_smul, hDC,
      hFA, conj_torricelliRoot_sq]
    have hPeq : torricelliFermatPoint A B C =
        C - (torricelliCoordT2 (B - A) (C - A) : ℂ) *
          (torricelliRoot * torricelliPoint (B - A) (C - A)) := by
      rw [← hCP]; ring
    rw [hPeq]; ring
  · rw [segment_eq_image_lineMap]
    refine ⟨torricelliCoordT1 (B - A) (C - A), ⟨ht1, by linarith⟩, ?_⟩
    rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, Complex.real_smul, hEB,
      hFA, torricelliRoot_sq]
    have hPeq : torricelliFermatPoint A B C =
        B - (torricelliCoordT1 (B - A) (C - A) : ℂ) *
          (starRingEnd ℂ torricelliRoot * torricelliPoint (B - A) (C - A)) := by
      rw [← hBP]; ring
    rw [hPeq]; ring

/-- Whenever `0 < Im((B - A)̄ (C - A))` and all angles of `(A, B, C)` are strictly less than
`2π / 3`, `torricelliFermatPoint A B C` is a strict Fermat point of `(A, B, C)`. -/
theorem isStrictFermatPoint_torricelliFermatPoint {A B C : ℂ}
    (hABC : 0 < (starRingEnd ℂ (B - A) * (C - A)).im)
    (hAng : AllAnglesLtTwoPiDivThree A B C) :
    IsStrictFermatPoint A B C (torricelliFermatPoint A B C) := by
  obtain ⟨hs, ht1, ht2⟩ :=
    (allAnglesLtTwoPiDivThree_zero_iff_torricelliCoords hABC).mp (allAnglesLt_translate_zero hAng)
  let u := torricelliPoint (B - A) (C - A)
  have hu : u ≠ 0 := torricelliPoint_ne_zero_of_im_pos hABC
  obtain ⟨hAP, hBP, hCP⟩ := torricelliFermatPoint_legs hABC
  have hPA : torricelliFermatPoint A B C ≠ A := fun h ↦ by
    have h0 : A - torricelliFermatPoint A B C = 0 := sub_eq_zero.mpr h.symm
    rw [hAP] at h0
    rcases mul_eq_zero.mp h0 with hneg | hu0
    · exact hs.ne' (Complex.ofReal_eq_zero.mp (neg_eq_zero.mp hneg))
    · exact hu hu0
  have hPB : torricelliFermatPoint A B C ≠ B := fun h ↦ by
    have h0 : B - torricelliFermatPoint A B C = 0 := sub_eq_zero.mpr h.symm
    rw [hBP] at h0
    rcases mul_eq_zero.mp h0 with ht | hru
    · exact ht1.ne' (Complex.ofReal_eq_zero.mp ht)
    · rcases mul_eq_zero.mp hru with hr | hu0
      · exact absurd (congrArg norm hr) (by simp)
      · exact hu hu0
  have hPC : torricelliFermatPoint A B C ≠ C := fun h ↦ by
    have h0 : C - torricelliFermatPoint A B C = 0 := sub_eq_zero.mpr h.symm
    rw [hCP] at h0
    rcases mul_eq_zero.mp h0 with ht | hru
    · exact ht2.ne' (Complex.ofReal_eq_zero.mp ht)
    · rcases mul_eq_zero.mp hru with hr | hu0
      · exact absurd (congrArg norm hr) (by simp)
      · exact hu hu0
  have hangle_unit : ∀ (a b : ℂ), ‖a‖ = 1 → ‖b‖ = 1 → ⟪a, b⟫ = -(1 / 2) →
      InnerProductGeometry.angle (a * u) (b * u) = 2 * π / 3 := by
    intro a b ha hb hab
    have h1 : InnerProductGeometry.angle (a * u) (b * u) ∈ Set.Icc (0 : ℝ) π :=
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    have h2 : 2 * π / 3 ∈ Set.Icc (0 : ℝ) π := ⟨by positivity, by linarith [Real.pi_pos]⟩
    refine Real.strictAntiOn_cos.injOn h1 h2 ?_
    rw [cos_two_pi_div_three_c, InnerProductGeometry.cos_angle, norm_mul, norm_mul, ha, hb,
      one_mul]
    have hin : ⟪a * u, b * u⟫ = ‖u‖ ^ 2 * ⟪a, b⟫ := by
      rw [Complex.inner, Complex.inner, map_mul,
        show (b * u) * (starRingEnd ℂ a * starRingEnd ℂ u) =
            ((u * starRingEnd ℂ u) : ℂ) * (b * starRingEnd ℂ a) by ring,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]
    have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    rw [hin, hab, ← sq, div_eq_iff hu2]
    ring
  have h_neg_one : ‖(-1 : ℂ)‖ = 1 := by simp
  have h_inv_neg : ⟪(-1 : ℂ), starRingEnd ℂ torricelliRoot⟫ = -(1 / 2) := by
    rw [Complex.inner]; simp
  have h_conj_root : ⟪starRingEnd ℂ torricelliRoot, torricelliRoot⟫ = -(1 / 2) := by
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    rw [Complex.inner]; simp; ring_nf; rw [h3]; norm_num
  have h_root_neg : ⟪torricelliRoot, (-1 : ℂ)⟫ = -(1 / 2) := by
    rw [Complex.inner]; simp
  have hAPB : ∠ A (torricelliFermatPoint A B C) B = 2 * π / 3 := by
    change InnerProductGeometry.angle (A - _) (B - _) = 2 * π / 3
    rw [hAP, hBP, show (-(torricelliCoordS (B - A) (C - A) : ℂ)) * u =
        (torricelliCoordS (B - A) (C - A) : ℝ) • ((-1 : ℂ) * u) by rw [Complex.real_smul]; ring,
      show (torricelliCoordT1 (B - A) (C - A) : ℂ) * (starRingEnd ℂ torricelliRoot * u) =
        (torricelliCoordT1 (B - A) (C - A) : ℝ) • (starRingEnd ℂ torricelliRoot * u) by
          rw [Complex.real_smul],
      InnerProductGeometry.angle_smul_left_of_pos _ _ hs,
      InnerProductGeometry.angle_smul_right_of_pos _ _ ht1]
    exact hangle_unit (-1) (starRingEnd ℂ torricelliRoot) h_neg_one norm_conj_torricelliRoot
      h_inv_neg
  have hBPC : ∠ B (torricelliFermatPoint A B C) C = 2 * π / 3 := by
    change InnerProductGeometry.angle (B - _) (C - _) = 2 * π / 3
    rw [hBP, hCP,
      show (torricelliCoordT1 (B - A) (C - A) : ℂ) * (starRingEnd ℂ torricelliRoot * u) =
        (torricelliCoordT1 (B - A) (C - A) : ℝ) • (starRingEnd ℂ torricelliRoot * u) by
          rw [Complex.real_smul],
      show (torricelliCoordT2 (B - A) (C - A) : ℂ) * (torricelliRoot * u) =
        (torricelliCoordT2 (B - A) (C - A) : ℝ) • (torricelliRoot * u) by rw [Complex.real_smul],
      InnerProductGeometry.angle_smul_left_of_pos _ _ ht1,
      InnerProductGeometry.angle_smul_right_of_pos _ _ ht2]
    exact hangle_unit (starRingEnd ℂ torricelliRoot) torricelliRoot norm_conj_torricelliRoot
      norm_torricelliRoot h_conj_root
  have hCPA : ∠ C (torricelliFermatPoint A B C) A = 2 * π / 3 := by
    change InnerProductGeometry.angle (C - _) (A - _) = 2 * π / 3
    rw [hCP, hAP,
      show (torricelliCoordT2 (B - A) (C - A) : ℂ) * (torricelliRoot * u) =
        (torricelliCoordT2 (B - A) (C - A) : ℝ) • (torricelliRoot * u) by rw [Complex.real_smul],
      show (-(torricelliCoordS (B - A) (C - A) : ℂ)) * u =
        (torricelliCoordS (B - A) (C - A) : ℝ) • ((-1 : ℂ) * u) by rw [Complex.real_smul]; ring,
      InnerProductGeometry.angle_smul_left_of_pos _ _ ht2,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hs]
    exact hangle_unit torricelliRoot (-1) norm_torricelliRoot h_neg_one h_root_neg
  exact ⟨hPA, hPB, hPC, hAPB, hBPC, hCPA⟩

/-- Exact length formula `fermatObj A B C (torricelliFermatPoint A B C) =
‖torricelliPoint (B - A) (C - A)‖`, valid for all triangles with `AllAnglesLeTwoPiDivThree A B C`
(including the boundary `2π / 3` cases). -/
theorem fermatObj_torricelliFermatPoint_eq_norm {A B C : ℂ}
    (hABC : 0 < (starRingEnd ℂ (B - A) * (C - A)).im)
    (hAng : AllAnglesLeTwoPiDivThree A B C) :
    fermatObj A B C (torricelliFermatPoint A B C) = ‖torricelliPoint (B - A) (C - A)‖ := by
  obtain ⟨hs, ht1, ht2⟩ :=
    (allAnglesLeTwoPiDivThree_zero_iff_torricelliCoords hABC).mp (allAnglesLe_translate_zero hAng)
  have hu : torricelliPoint (B - A) (C - A) ≠ 0 := torricelliPoint_ne_zero_of_im_pos hABC
  have hsum := torricelliCoordS_add_t1_add_t2 hu
  obtain ⟨hAP, hBP, hCP⟩ := torricelliFermatPoint_legs hABC
  simp only [fermatObj_def, dist_eq_norm, hAP, hBP, hCP, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht2,
    norm_conj_torricelliRoot, norm_torricelliRoot, one_mul]
  calc torricelliCoordS (B - A) (C - A) * ‖torricelliPoint (B - A) (C - A)‖ +
        torricelliCoordT1 (B - A) (C - A) * ‖torricelliPoint (B - A) (C - A)‖ +
        torricelliCoordT2 (B - A) (C - A) * ‖torricelliPoint (B - A) (C - A)‖
      = (torricelliCoordS (B - A) (C - A) + torricelliCoordT1 (B - A) (C - A) +
          torricelliCoordT2 (B - A) (C - A)) * ‖torricelliPoint (B - A) (C - A)‖ := by ring
    _ = ‖torricelliPoint (B - A) (C - A)‖ := by rw [hsum, one_mul]

/-- Argument identity `Complex.arg (P₀ - A) = Complex.arg (torricelliPoint (B - A) (C - A))` when
the angle at `A` is strictly less than `2π / 3` (hence `P₀ ≠ A`). -/
theorem arg_torricelliFermatPoint_sub_eq_arg {A B C : ℂ}
    (hABC : 0 < (starRingEnd ℂ (B - A) * (C - A)).im)
    (hAngleA : ∠ B A C < 2 * π / 3) :
    Complex.arg (torricelliFermatPoint A B C - A) =
      Complex.arg (torricelliPoint (B - A) (C - A)) := by
  have hu2pos : 0 < ‖torricelliPoint (B - A) (C - A)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (torricelliPoint_ne_zero_of_im_pos hABC))
  have hAng' : InnerProductGeometry.angle (B - A) (C - A) < 2 * π / 3 := hAngleA
  have hpos := (angle_lt_two_pi_div_three_iff_torricelliExpr hABC).mp hAng'
  rw [torricelliFermatPoint_sub_self]
  exact Complex.arg_ofReal_mul (div_pos hpos hu2pos) _

/-- Specialization of `arg_torricelliFermatPoint_sub_eq_arg` when all three angles are strictly
less than `2π / 3`. -/
theorem arg_torricelliFermatPoint_sub_eq_arg_of_allAnglesLt {A B C : ℂ}
    (hABC : 0 < (starRingEnd ℂ (B - A) * (C - A)).im)
    (hAng : AllAnglesLtTwoPiDivThree A B C) :
    Complex.arg (torricelliFermatPoint A B C - A) =
      Complex.arg (torricelliPoint (B - A) (C - A)) :=
  arg_torricelliFermatPoint_sub_eq_arg hABC hAng.2.2.2.1

/-- Conversely, for `0 < Im((B - A)̄ (C - A))`, `torricelliFermatPoint` recovers the unique Fermat
minimizer whenever `AllAnglesLeTwoPiDivThree A B C`, collapsing to the `2π / 3` vertex at
equality. -/
theorem fermatObj_le_of_allAnglesLeTwoPiDivThree {A B C : ℂ}
    (hABC : 0 < (starRingEnd ℂ (B - A) * (C - A)).im)
    (hAng : AllAnglesLeTwoPiDivThree A B C) (Q : ℂ) :
    fermatObj A B C (torricelliFermatPoint A B C) ≤ fermatObj A B C Q := by
  by_cases hlt : AllAnglesLtTwoPiDivThree A B C
  · exact fermatObj_le_of_isStrictFermatPoint (isStrictFermatPoint_torricelliFermatPoint hABC hlt) Q
  · have hA_ne_B : A ≠ B := fun h ↦ by subst h; simp at hABC
    have hA_ne_C : A ≠ C := fun h ↦ by subst h; simp at hABC
    have hzw : B ≠ C := fun h ↦ by
      subst h
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hABC
      linarith
    have hCases : ∠ B A C = 2 * π / 3 ∨ ∠ A B C = 2 * π / 3 ∨ ∠ A C B = 2 * π / 3 := by
      rcases hAng with ⟨hA, hB, hC⟩
      by_contra! hnot
      exact hlt ⟨hA_ne_B, hzw, hA_ne_C,
        lt_of_le_of_ne hA hnot.1, lt_of_le_of_ne hB hnot.2.1, lt_of_le_of_ne hC hnot.2.2⟩
    obtain ⟨hs, ht1, ht2⟩ := (allAnglesLeTwoPiDivThree_zero_iff_torricelliCoords hABC).mp
      (allAnglesLe_translate_zero hAng)
    have hu2 : 0 < ‖torricelliPoint (B - A) (C - A)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (torricelliPoint_ne_zero_of_im_pos hABC))
    obtain ⟨_, hBP, hCP⟩ := torricelliFermatPoint_legs hABC
    rcases hCases with hAe | hBe | hCe
    · have hs0 : torricelliCoordS (B - A) (C - A) = 0 := by
        refine le_antisymm (not_lt.mp fun hpos ↦ ?_) hs
        have hpos' : 0 < ⟪B - A, C - A⟫ + (starRingEnd ℂ (B - A) * (C - A)).im / √3 := by
          have h' := mul_pos hpos hu2
          rwa [torricelliCoordS, div_mul_cancel₀ _ hu2.ne'] at h'
        have hltA : InnerProductGeometry.angle (B - A) (C - A) < 2 * π / 3 :=
          (angle_lt_two_pi_div_three_iff_torricelliExpr hABC).mpr hpos'
        exact hltA.ne hAe
      have hPA : torricelliFermatPoint A B C = A := by simp [torricelliFermatPoint_def, hs0]
      rw [hPA]
      exact fermatObj_le_vertex_of_two_pi_div_three_le (Or.inr (Or.inr hAe.ge)) Q
    · have ht10 : torricelliCoordT1 (B - A) (C - A) = 0 := by
        refine le_antisymm (not_lt.mp fun hpos ↦ ?_) ht1
        have hD_wz : 0 < (starRingEnd ℂ ((C - A) - (B - A)) * (-(B - A))).im := by
          rwa [im_fst_sub_neg_eq]
        have hpos' : 0 < ⟪(C - A) - (B - A), -(B - A)⟫ +
            (starRingEnd ℂ ((C - A) - (B - A)) * (-(B - A))).im / √3 := by
          have h' := mul_pos hpos hu2
          rw [torricelliCoordT1, div_mul_cancel₀ _ hu2.ne'] at h'
          rwa [im_fst_sub_neg_eq, real_inner_comm]
        have hltB : InnerProductGeometry.angle ((C - A) - (B - A)) (-(B - A)) < 2 * π / 3 :=
          (angle_lt_two_pi_div_three_iff_torricelliExpr hD_wz).mpr hpos'
        have hBe' : InnerProductGeometry.angle ((C - A) - (B - A)) (-(B - A)) = 2 * π / 3 := by
          change InnerProductGeometry.angle (A - B) (C - B) = 2 * π / 3 at hBe
          rw [InnerProductGeometry.angle_comm] at hBe
          have h1 : (C - A) - (B - A) = C - B := by ring
          have h2 : -(B - A) = A - B := by ring
          rwa [h1, h2]
        exact hltB.ne hBe'
      have hPB : torricelliFermatPoint A B C = B := by
        have h0 : B - torricelliFermatPoint A B C = 0 := by rw [hBP, ht10]; simp
        exact (sub_eq_zero.mp h0).symm
      rw [hPB, ← fermatObj_cycle A B C B, ← fermatObj_cycle A B C Q]
      have hBe' : 2 * π / 3 ≤ ∠ C B A := by rw [angle_comm]; exact hBe.ge
      exact fermatObj_le_vertex_of_two_pi_div_three_le (Or.inr (Or.inr hBe')) Q
    · have ht20 : torricelliCoordT2 (B - A) (C - A) = 0 := by
        refine le_antisymm (not_lt.mp fun hpos ↦ ?_) ht2
        have hD_zw : 0 < (starRingEnd ℂ (-(C - A)) * ((B - A) - (C - A))).im := by
          rwa [im_neg_snd_sub_eq]
        have hpos' : 0 < ⟪-(C - A), (B - A) - (C - A)⟫ +
            (starRingEnd ℂ (-(C - A)) * ((B - A) - (C - A))).im / √3 := by
          have h' := mul_pos hpos hu2
          rw [torricelliCoordT2, div_mul_cancel₀ _ hu2.ne'] at h'
          rwa [im_neg_snd_sub_eq]
        have hltC : InnerProductGeometry.angle (-(C - A)) ((B - A) - (C - A)) < 2 * π / 3 :=
          (angle_lt_two_pi_div_three_iff_torricelliExpr hD_zw).mpr hpos'
        have hCe' : InnerProductGeometry.angle (-(C - A)) ((B - A) - (C - A)) = 2 * π / 3 := by
          change InnerProductGeometry.angle (A - C) (B - C) = 2 * π / 3 at hCe
          have h1 : -(C - A) = A - C := by ring
          have h2 : (B - A) - (C - A) = B - C := by ring
          rwa [h1, h2]
        exact hltC.ne hCe'
      have hPC : torricelliFermatPoint A B C = C := by
        have h0 : C - torricelliFermatPoint A B C = 0 := by rw [hCP, ht20]; simp
        exact (sub_eq_zero.mp h0).symm
      rw [hPC, ← fermatObj_cycle A B C C, ← fermatObj_cycle B C A C,
        ← fermatObj_cycle A B C Q, ← fermatObj_cycle B C A Q]
      exact fermatObj_le_vertex_of_two_pi_div_three_le (Or.inr (Or.inr hCe.ge)) Q

end ComplexTorricelli

end EuclideanGeometry
