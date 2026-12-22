module

public import PaperLib.Topology.SurfaceMappingClass.HyperbolicCuffs
public import PaperLib.Topology.SurfaceMappingClass.PolygonQuotientModel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Sides

/-!
# Euclidean Chord Geometry and `Γ_g`-Orbit Separation on the Regular `4g`-gon Disk

This module provides the geometric engine mapping straight Euclidean chords and segments on the
closed unit disk `closedBall (0 : ℂ) 1` into `ℍ` via `regularSurfacePolygonHomeomorphClosedBall hg`:

- `diskBoundaryPt`, `diskChord`, `diskSegment`: boundary points, chords, and general Euclidean
  segments in `closedBall (0 : ℂ) 1`.
- `affineChordSep` and `disjoint_diskChord_of_nonInterleaving`: affine functional separating
  non-interleaving chords and convex combinations on `closedBall (0 : ℂ) 1`.
- `diskBoundaryPair`: side-pairing involution on non-vertex boundary points.
- `eq_or_eq_sideGen_of_smul_eq` and `disjoint_orbit_of_disjoint_paired_subsets`: exact
  classification of `hyperbolicSurfaceGroup hg`-identifications on `closedBall (0 : ℂ) 1` via
  `ConvexPolygon.SidePairing.mem_orbit_iff_of_mem_carrier`.
- `extendEquivariantPath`: periodic continuous extension of a fundamental path `ω : [0, 1] → ℍ`
  with `ω 1 = γ • ω 0` to a `γ`-equivariant curve `ℝ → ℍ`.
-/

public section

noncomputable section

open Filter Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace TauCeti.UpperHalfPlane

/-! ### 1. Boundary Points, Chords, and Affine Separation on `closedBall (0 : ℂ) 1` -/

section DiskChords

/-- Boundary point at arc parameter `x : ℝ` along a regular `N`-gon circle (`N ≥ 1`). -/
def diskBoundaryPt (N : ℕ) (x : ℝ) : closedBall (0 : ℂ) 1 :=
  ⟨Complex.exp (2 * Real.pi * Complex.I * x / (N : ℝ)), by
    rw [mem_closedBall_zero_iff]
    have heq : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / ((N : ℝ) : ℂ)) =
        (((2 * Real.pi * x / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]⟩

/-- Coercion formula for `diskBoundaryPt`. -/
@[simp]
theorem diskBoundaryPt_val (N : ℕ) (x : ℝ) :
    (diskBoundaryPt N x : ℂ) = Complex.exp (2 * Real.pi * Complex.I * x / (N : ℝ)) := by rfl

/-- `diskBoundaryPt N ((k : ℝ) + t)` agrees identically with `polygonArc N k t`. -/
theorem diskBoundaryPt_eq_polygonArc (N : ℕ) (k : Fin N) (t : Icc (0 : ℝ) 1) :
    diskBoundaryPt N ((k : ℝ) + (t : ℝ)) = Homeomorph.MappingClassGroup.polygonArc N k t := by
  apply Subtype.ext
  rw [diskBoundaryPt_val, Homeomorph.MappingClassGroup.polygonArc_val]
  push_cast; rfl

/-- Straight Euclidean segment in `closedBall (0 : ℂ) 1` between any two points `p, q`. -/
def diskSegment (p q : closedBall (0 : ℂ) 1) (u : Icc (0 : ℝ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨((1 - (u : ℝ) : ℝ) : ℂ) * (p : ℂ) + ((u : ℝ) : ℂ) * (q : ℂ), by
    rw [mem_closedBall_zero_iff]
    have h1 : 0 ≤ 1 - (u : ℝ) := sub_nonneg.2 u.property.2
    have h2 : 0 ≤ (u : ℝ) := u.property.1
    have hnp : ‖(p : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.property
    have hnq : ‖(q : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 q.property
    calc
      ‖((1 - (u : ℝ) : ℝ) : ℂ) * (p : ℂ) + ((u : ℝ) : ℂ) * (q : ℂ)‖
        ≤ ‖((1 - (u : ℝ) : ℝ) : ℂ) * (p : ℂ)‖ + ‖((u : ℝ) : ℂ) * (q : ℂ)‖ := norm_add_le _ _
      _ = (1 - (u : ℝ)) * ‖(p : ℂ)‖ + (u : ℝ) * ‖(q : ℂ)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h1,
            Real.norm_of_nonneg h2]
      _ ≤ (1 - (u : ℝ)) * 1 + (u : ℝ) * 1 := by nlinarith
      _ = 1 := by ring⟩

/-- Coercion formula for `diskSegment`. -/
@[simp]
theorem diskSegment_val (p q : closedBall (0 : ℂ) 1) (u : Icc (0 : ℝ) 1) :
    (diskSegment p q u : ℂ) = ((1 - (u : ℝ) : ℝ) : ℂ) * (p : ℂ) + ((u : ℝ) : ℂ) * (q : ℂ) := by
  rfl

/-- `diskSegment` is continuous on `[0, 1]`. -/
theorem continuous_diskSegment (p q : closedBall (0 : ℂ) 1) : Continuous (diskSegment p q) := by
  refine Continuous.subtype_mk ?_ _
  exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtypeVal)).mul
    continuous_const).add ((Complex.continuous_ofReal.comp continuous_subtypeVal).mul
    continuous_const)

/-- `diskSegment` at `u = 0` equals `p`. -/
@[simp]
theorem diskSegment_zero (p q : closedBall (0 : ℂ) 1) :
    diskSegment p q ⟨0, le_rfl, zero_le_one⟩ = p := by
  apply Subtype.ext; simp [diskSegment_val]

/-- `diskSegment` at `u = 1` equals `q`. -/
@[simp]
theorem diskSegment_one (p q : closedBall (0 : ℂ) 1) :
    diskSegment p q ⟨1, zero_le_one, le_rfl⟩ = q := by
  apply Subtype.ext; simp [diskSegment_val]

/-- Straight Euclidean chord in `closedBall (0 : ℂ) 1` between `diskBoundaryPt N a` and
`diskBoundaryPt N b`. -/
def diskChord (N : ℕ) (a b : ℝ) (u : Icc (0 : ℝ) 1) : closedBall (0 : ℂ) 1 :=
  diskSegment (diskBoundaryPt N a) (diskBoundaryPt N b) u

/-- Coercion formula for `diskChord`. -/
theorem diskChord_val (N : ℕ) (a b : ℝ) (u : Icc (0 : ℝ) 1) :
    (diskChord N a b u : ℂ) =
      ((1 - (u : ℝ) : ℝ) : ℂ) * (diskBoundaryPt N a : ℂ) +
        ((u : ℝ) : ℂ) * (diskBoundaryPt N b : ℂ) := by rfl

/-- `diskChord` is continuous on `[0, 1]`. -/
theorem continuous_diskChord (N : ℕ) (a b : ℝ) : Continuous (diskChord N a b) :=
  continuous_diskSegment _ _

/-- `diskChord` at `u = 0` equals `diskBoundaryPt N a`. -/
@[simp]
theorem diskChord_zero (N : ℕ) (a b : ℝ) :
    diskChord N a b ⟨0, le_rfl, zero_le_one⟩ = diskBoundaryPt N a :=
  diskSegment_zero _ _

/-- `diskChord` at `u = 1` equals `diskBoundaryPt N b`. -/
@[simp]
theorem diskChord_one (N : ℕ) (a b : ℝ) :
    diskChord N a b ⟨1, zero_le_one, le_rfl⟩ = diskBoundaryPt N b :=
  diskSegment_one _ _

/-- Reversing `diskChord N a b` equals `diskChord N b a`. -/
theorem diskChord_flipUnit (N : ℕ) (a b : ℝ) (u : Icc (0 : ℝ) 1) :
    diskChord N a b (Homeomorph.MappingClassGroup.flipUnit u) = diskChord N b a u := by
  apply Subtype.ext
  simp only [diskChord_val, Homeomorph.MappingClassGroup.flipUnit_val]
  push_cast; ring

/-- Interior points of a non-degenerate chord lie strictly inside `ball (0 : ℂ) 1`. -/
theorem diskChord_mem_ball {N : ℕ} {a b : ℝ}
    (hne : diskBoundaryPt N a ≠ diskBoundaryPt N b)
    {u : Icc (0 : ℝ) 1} (hu0 : 0 < (u : ℝ)) (hu1 : (u : ℝ) < 1) :
    (diskChord N a b u : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, diskChord_val]
  set za : ℂ := (diskBoundaryPt N a : ℂ)
  set zb : ℂ := (diskBoundaryPt N b : ℂ)
  have hna : ‖za‖ = 1 := by
    rw [show za = (diskBoundaryPt N a : ℂ) from rfl, diskBoundaryPt_val,
      show (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / ((N : ℝ) : ℂ)) =
        (((2 * Real.pi * a / (N : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hnb : ‖zb‖ = 1 := by
    rw [show zb = (diskBoundaryPt N b : ℂ) from rfl, diskBoundaryPt_val,
      show (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) / ((N : ℝ) : ℂ)) =
        (((2 * Real.pi * b / (N : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hzab : za ≠ zb := fun h ↦ hne (Subtype.ext h)
  have hsub_pos : 0 < ‖za - zb‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hzab))
  have hsq : ‖((1 - (u : ℝ) : ℝ) : ℂ) * za + ((u : ℝ) : ℂ) * zb‖ ^ 2 =
      1 - (1 - (u : ℝ)) * (u : ℝ) * ‖za - zb‖ ^ 2 := by
    have hnormSq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hnormSq, hnormSq]
    have ha2 : za.re ^ 2 + za.im ^ 2 = 1 := by
      have := hnormSq za; rw [hna, one_pow] at this; exact this.symm
    have hb2 : zb.re ^ 2 + zb.im ^ 2 = 1 := by
      have := hnormSq zb; rw [hnb, one_pow] at this; exact this.symm
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul, sub_zero,
      add_zero]
    nlinarith
  have hlt1 : ‖((1 - (u : ℝ) : ℝ) : ℂ) * za + ((u : ℝ) : ℂ) * zb‖ ^ 2 < 1 ^ 2 := by
    rw [hsq, one_pow]; nlinarith [mul_pos (sub_pos.2 hu1) hu0]
  nlinarith [norm_nonneg (((1 - (u : ℝ) : ℝ) : ℂ) * za + ((u : ℝ) : ℂ) * zb)]

/-- Real-valued affine functional on `ℂ` vanishing on the chord `[e^{iφ₁}, e^{iφ₂}]`, positive on
the open arc `(φ₁, φ₂)`, and negative on the complementary open arc `(φ₂, φ₁ + 2π)`. -/
def affineChordSep (φ₁ φ₂ : ℝ) (z : ℂ) : ℝ :=
  (z * Complex.exp (-(((φ₁ + φ₂) / 2 : ℝ) : ℂ) * Complex.I)).re - Real.cos ((φ₂ - φ₁) / 2)

/-- `affineChordSep` is affine under convex combinations. -/
theorem affineChordSep_convex (φ₁ φ₂ u : ℝ) (z₁ z₂ : ℂ) :
    affineChordSep φ₁ φ₂ (((1 - u : ℝ) : ℂ) * z₁ + (u : ℂ) * z₂) =
      (1 - u) * affineChordSep φ₁ φ₂ z₁ + u * affineChordSep φ₁ φ₂ z₂ := by
  simp only [affineChordSep, add_mul, mul_assoc, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Value of `affineChordSep` on the unit circle. -/
theorem affineChordSep_exp (φ₁ φ₂ θ : ℝ) :
    affineChordSep φ₁ φ₂ (Complex.exp ((θ : ℂ) * Complex.I)) =
      Real.cos (θ - (φ₁ + φ₂) / 2) - Real.cos ((φ₂ - φ₁) / 2) := by
  simp only [affineChordSep, ← Complex.exp_add]
  have heq : (θ : ℂ) * Complex.I + -(((φ₁ + φ₂) / 2 : ℝ) : ℂ) * Complex.I =
      (((θ - (φ₁ + φ₂) / 2 : ℝ) : ℂ)) * Complex.I := by push_cast; ring
  rw [heq, Complex.exp_ofReal_mul_I_re]

/-- `affineChordSep` vanishes at the left endpoint `e^{iφ₁}`. -/
@[simp]
theorem affineChordSep_exp_left (φ₁ φ₂ : ℝ) :
    affineChordSep φ₁ φ₂ (Complex.exp ((φ₁ : ℂ) * Complex.I)) = 0 := by
  rw [affineChordSep_exp, show φ₁ - (φ₁ + φ₂) / 2 = -((φ₂ - φ₁) / 2) by ring, Real.cos_neg,
    sub_self]

/-- `affineChordSep` vanishes at the right endpoint `e^{iφ₂}`. -/
@[simp]
theorem affineChordSep_exp_right (φ₁ φ₂ : ℝ) :
    affineChordSep φ₁ φ₂ (Complex.exp ((φ₂ : ℂ) * Complex.I)) = 0 := by
  rw [affineChordSep_exp, show φ₂ - (φ₁ + φ₂) / 2 = (φ₂ - φ₁) / 2 by ring, sub_self]

/-- `affineChordSep` is strictly positive on the open arc `(φ₁, φ₂)`. -/
theorem affineChordSep_exp_pos {φ₁ φ₂ θ : ℝ} (h1 : φ₁ < θ) (h2 : θ < φ₂)
    (hspan : φ₂ - φ₁ < 2 * Real.pi) :
    0 < affineChordSep φ₁ φ₂ (Complex.exp ((θ : ℂ) * Complex.I)) := by
  rw [affineChordSep_exp, sub_pos, ← Real.cos_abs (θ - (φ₁ + φ₂) / 2)]
  refine Real.strictAntiOn_cos ?_ ?_ ?_
  · exact ⟨abs_nonneg _, by rw [abs_le]; constructor <;> linarith⟩
  · exact ⟨by linarith, by linarith⟩
  · rw [abs_lt]; constructor <;> linarith

/-- `affineChordSep` is strictly negative on `(φ₂, φ₁ + 2π)`. -/
theorem affineChordSep_exp_neg {φ₁ φ₂ θ : ℝ} (h12 : φ₁ < φ₂)
    (hgt : φ₂ < θ) (hlt : θ < φ₁ + 2 * Real.pi) :
    affineChordSep φ₁ φ₂ (Complex.exp ((θ : ℂ) * Complex.I)) < 0 := by
  rw [affineChordSep_exp, sub_neg]
  by_cases hpi : θ - (φ₁ + φ₂) / 2 ≤ Real.pi
  · exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, hpi⟩ (by linarith)
  · rw [← Real.cos_two_pi_sub (θ - (φ₁ + φ₂) / 2)]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-- `affineChordSep` is strictly negative on `(φ₂ - 2π, φ₁)`. -/
theorem affineChordSep_exp_neg_of_lt {φ₁ φ₂ θ : ℝ} (h12 : φ₁ < φ₂)
    (hgt : φ₂ - 2 * Real.pi < θ) (hlt : θ < φ₁) :
    affineChordSep φ₁ φ₂ (Complex.exp ((θ : ℂ) * Complex.I)) < 0 := by
  have hper : Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
    push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hper]
  exact affineChordSep_exp_neg h12 (by linarith) (by linarith)

/-- `diskBoundaryPt N x` written as `exp ((2π x / N) * I)`. -/
theorem diskBoundaryPt_eq_exp (N : ℕ) (x : ℝ) :
    (diskBoundaryPt N x : ℂ) =
      Complex.exp (((2 * Real.pi * x / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [diskBoundaryPt_val]; congr 1; push_cast; ring

/-- `affineChordSep` at the scaled chord endpoints `(2π x₁ / N, 2π y₁ / N)` vanishes identically on
`diskChord N x₁ y₁`. -/
theorem affineChordSep_diskChord_eq_zero (N : ℕ) (x₁ y₁ : ℝ) (u : Icc (0 : ℝ) 1) :
    affineChordSep (2 * Real.pi * x₁ / N) (2 * Real.pi * y₁ / N)
      (diskChord N x₁ y₁ u : ℂ) = 0 := by
  rw [diskChord_val, affineChordSep_convex, diskBoundaryPt_eq_exp, diskBoundaryPt_eq_exp,
    affineChordSep_exp_left, affineChordSep_exp_right]
  ring

/-- `affineChordSep` at scaled endpoints `(2π x₁ / N, 2π y₁ / N)` is strictly negative at any
boundary point `x ∈ [0, N)` outside `[x₁, y₁]`. -/
theorem affineChordSep_diskBoundaryPt_neg {N : ℕ} (hN : 0 < N)
    {x₁ y₁ x : ℝ} (hx1 : 0 ≤ x₁) (hxy1 : x₁ < y₁) (hy1 : y₁ < N)
    (hx0 : 0 ≤ x) (hxN : x < N) (hout : y₁ < x ∨ x < x₁) :
    affineChordSep (2 * Real.pi * x₁ / N) (2 * Real.pi * y₁ / N)
      (diskBoundaryPt N x : ℂ) < 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hscale : ∀ a b : ℝ, a < b → 2 * Real.pi * a / N < 2 * Real.pi * b / N :=
    fun a b hab ↦ div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab (by positivity)) hNpos
  have h12 : 2 * Real.pi * x₁ / N < 2 * Real.pi * y₁ / N := hscale x₁ y₁ hxy1
  rw [diskBoundaryPt_eq_exp]
  rcases hout with hgt | hlt
  · refine affineChordSep_exp_neg h12 (hscale _ _ hgt) ?_
    have : 2 * Real.pi * x₁ / N + 2 * Real.pi = 2 * Real.pi * (x₁ + N) / N := by
      field_simp [hNpos.ne']
    rw [this]; exact hscale x (x₁ + N) (by linarith)
  · refine affineChordSep_exp_neg_of_lt h12 ?_ (hscale _ _ hlt)
    have : 2 * Real.pi * y₁ / N - 2 * Real.pi = 2 * Real.pi * (y₁ - N) / N := by
      field_simp [hNpos.ne']
    rw [this]; exact hscale (y₁ - N) x (by linarith)

/-- `affineChordSep` at scaled endpoints `(2π x₁ / N, 2π y₁ / N)` is strictly positive at any
boundary point `x ∈ (x₁, y₁)`. -/
theorem affineChordSep_diskBoundaryPt_pos {N : ℕ} (hN : 0 < N)
    {x₁ y₁ x : ℝ} (hx1 : 0 ≤ x₁) (hy1 : y₁ < N) (h1 : x₁ < x) (h2 : x < y₁) :
    0 < affineChordSep (2 * Real.pi * x₁ / N) (2 * Real.pi * y₁ / N)
      (diskBoundaryPt N x : ℂ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hscale : ∀ a b : ℝ, a < b → 2 * Real.pi * a / N < 2 * Real.pi * b / N :=
    fun a b hab ↦ div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab (by positivity)) hNpos
  have hspan : 2 * Real.pi * y₁ / N - 2 * Real.pi * x₁ / N < 2 * Real.pi := by
    have hdiff : 2 * Real.pi * y₁ / N - 2 * Real.pi * x₁ / N =
        2 * Real.pi * (y₁ - x₁) / N := by ring
    rw [hdiff, div_lt_iff₀ hNpos]; nlinarith
  rw [diskBoundaryPt_eq_exp]
  exact affineChordSep_exp_pos (hscale _ _ h1) (hscale _ _ h2) hspan

/-- **Golden chord-disjointness criterion**: two chords `[a₁, b₁]` and `[a₂, b₂]` of the regular
`N`-gon disk (`N > 0`, `0 ≤ aᵢ < bᵢ < N`) whose endpoints do not interleave on `[0, N)` are
disjoint in `closedBall (0 : ℂ) 1`. -/
theorem disjoint_diskChord_of_nonInterleaving {N : ℕ} (hN : 0 < N)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ < N)
    (ha₂ : 0 ≤ a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ < N)
    (hni : b₁ < a₂ ∨ b₂ < a₁ ∨ (a₁ < a₂ ∧ b₂ < b₁) ∨ (a₂ < a₁ ∧ b₁ < b₂)) :
    Disjoint (Set.range (diskChord N a₁ b₁)) (Set.range (diskChord N a₂ b₂)) := by
  have hsep (x₁ y₁ x₂ y₂ : ℝ) (hx1 : 0 ≤ x₁) (hxy1 : x₁ < y₁) (hy1 : y₁ < N)
      (hx2 : 0 ≤ x₂) (hxy2 : x₂ < y₂) (hy2 : y₂ < N)
      (hcase : (x₁ < x₂ ∧ y₂ < y₁) ∨ (y₁ < x₂)) :
      Disjoint (Set.range (diskChord N x₁ y₁)) (Set.range (diskChord N x₂ y₂)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    have hv0 : affineChordSep (2 * Real.pi * x₁ / N) (2 * Real.pi * y₁ / N)
        (diskChord N x₂ y₂ v : ℂ) = 0 := by
      rw [hv]; exact affineChordSep_diskChord_eq_zero N x₁ y₁ u
    rw [diskChord_val, affineChordSep_convex] at hv0
    have hv1 : 0 ≤ 1 - (v : ℝ) := sub_nonneg.2 v.property.2
    have hv2 : 0 ≤ (v : ℝ) := v.property.1
    rcases hcase with ⟨h1, h2⟩ | hgt
    · have ha := affineChordSep_diskBoundaryPt_pos hN hx1 hy1 h1 (lt_trans hxy2 h2)
      have hb := affineChordSep_diskBoundaryPt_pos hN hx1 hy1 (lt_trans h1 hxy2) h2
      by_cases hv0' : (v : ℝ) = 0
      · rw [hv0'] at hv0; linarith
      · have hvpos : 0 < (v : ℝ) := lt_of_le_of_ne hv2 (Ne.symm hv0')
        nlinarith
    · have ha := affineChordSep_diskBoundaryPt_neg hN hx1 hxy1 hy1 hx2 (lt_trans hxy2 hy2)
        (Or.inl hgt)
      have hb := affineChordSep_diskBoundaryPt_neg hN hx1 hxy1 hy1 (le_trans hx2 hxy2.le) hy2
        (Or.inl (lt_trans hgt hxy2))
      by_cases hv0' : (v : ℝ) = 0
      · rw [hv0'] at hv0; linarith
      · have hvpos : 0 < (v : ℝ) := lt_of_le_of_ne hv2 (Ne.symm hv0')
        nlinarith
  rcases hni with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hsep a₁ b₁ a₂ b₂ ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ (Or.inr h)
  · exact (hsep a₂ b₂ a₁ b₁ ha₂ hab₂ hb₂ ha₁ hab₁ hb₁ (Or.inr h)).symm
  · exact hsep a₁ b₁ a₂ b₂ ha₁ hab₁ hb₁ ha₂ hab₂ hb₂ (Or.inl ⟨h1, h2⟩)
  · exact (hsep a₂ b₂ a₁ b₁ ha₂ hab₂ hb₂ ha₁ hab₁ hb₁ (Or.inl ⟨h1, h2⟩)).symm

/-- Injectivity of `diskBoundaryPt N` on `[0, N)`. -/
theorem diskBoundaryPt_injective_on {N : ℕ} (hN : 0 < N) {x y : ℝ}
    (hx0 : 0 ≤ x) (hxN : x < N) (hy0 : 0 ≤ y) (hyN : y < N)
    (heq : diskBoundaryPt N x = diskBoundaryPt N y) : x = y := by
  have hval := congrArg Subtype.val heq
  rw [diskBoundaryPt_eq_exp, diskBoundaryPt_eq_exp, Complex.exp_eq_exp_iff_exists_int] at hval
  obtain ⟨m, hm⟩ := hval
  have him := congrArg Complex.im hm
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, sub_zero,
    Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hreal : x / (N : ℝ) = y / (N : ℝ) + (m : ℝ) := by
    have hmul : 2 * Real.pi * (x / N) = 2 * Real.pi * (y / N + (m : ℝ)) := by
      calc 2 * Real.pi * (x / N) = 2 * Real.pi * x / N := by ring
        _ = 2 * Real.pi * y / N + (m : ℝ) * (2 * Real.pi) := him
        _ = 2 * Real.pi * (y / N + (m : ℝ)) := by ring
    exact mul_left_cancel₀ h2pi.ne' hmul
  have hm0 : m = 0 := by
    have h1 : (m : ℝ) < 1 := by
      have : x / (N : ℝ) < 1 := (div_lt_one hNpos).2 hxN
      have : 0 ≤ y / (N : ℝ) := div_nonneg hy0 hNpos.le
      linarith
    have h2 : (-1 : ℝ) < (m : ℝ) := by
      have : 0 ≤ x / (N : ℝ) := div_nonneg hx0 hNpos.le
      have : y / (N : ℝ) < 1 := (div_lt_one hNpos).2 hyN
      linarith
    have hlt : m < 1 := by exact_mod_cast h1
    have hgt : -1 < m := by exact_mod_cast h2
    omega
  rw [hm0, Int.cast_zero, add_zero] at hreal
  exact (div_left_inj₀ hNpos.ne').1 hreal

end DiskChords

/-! ### 2. Side-Pairing Identification and `Γ_g`-Orbit Classification on `closedBall (0 : ℂ) 1` -/

section OrbitClassification

/-- Embedded image of a point of `closedBall (0 : ℂ) 1` in `ℍ` via
`regularSurfacePolygonHomeomorphClosedBall hg`. -/
def diskToH {g : ℕ} (hg : 2 ≤ g) (x : closedBall (0 : ℂ) 1) : ℍ :=
  have : NeZero g := ⟨by omega⟩
  (regularSurfacePolygonHomeomorphClosedBall hg x : ℍ)

/-- Continuity of `diskToH hg`. -/
theorem continuous_diskToH {g : ℕ} (hg : 2 ≤ g) : Continuous (diskToH hg) := by
  have : NeZero g := ⟨by omega⟩
  exact continuous_subtypeVal.comp (regularSurfacePolygonHomeomorphClosedBall hg).continuous

/-- Injectivity of `diskToH hg`. -/
theorem diskToH_injective {g : ℕ} (hg : 2 ≤ g) : Function.Injective (diskToH hg) := by
  have : NeZero g := ⟨by omega⟩
  intro x y hxy
  exact (regularSurfacePolygonHomeomorphClosedBall hg).injective (Subtype.ext hxy)

/-- `diskToH hg x` lies in `(regularSurfacePolygon hg).carrier`. -/
theorem diskToH_mem_carrier {g : ℕ} [NeZero g] (hg : 2 ≤ g) (x : closedBall (0 : ℂ) 1) :
    diskToH hg x ∈ (regularSurfacePolygon hg).carrier :=
  (regularSurfacePolygonHomeomorphClosedBall hg x).property

/-- Side-pairing compatibility of `diskToH hg` on boundary points
`diskBoundaryPt (4 * g) (k + t)`. -/
theorem surfaceSideGen_smul_diskToH {g : ℕ} (hg : 2 ≤ g) (k : Fin (4 * g)) (t : Icc (0 : ℝ) 1) :
    (surfaceSideGen hg k : PSL(2, ℝ)) • diskToH hg (diskBoundaryPt (4 * g) ((k : ℝ) + (t : ℝ))) =
      diskToH hg (diskBoundaryPt (4 * g)
        (((commutatorPair g k : Fin (4 * g)) : ℝ) + (1 - (t : ℝ)))) := by
  have : NeZero g := ⟨by omega⟩
  rw [diskBoundaryPt_eq_polygonArc, surfaceSideGen_val]
  have hflip : diskBoundaryPt (4 * g)
      (((commutatorPair g k : Fin (4 * g)) : ℝ) + (1 - (t : ℝ))) =
      Homeomorph.MappingClassGroup.polygonArc (4 * g) (commutatorPair g k)
        (Homeomorph.MappingClassGroup.flipUnit t) := by
    rw [← diskBoundaryPt_eq_polygonArc, Homeomorph.MappingClassGroup.flipUnit_val]
  rw [hflip]
  exact regularSurfacePolygonHomeomorphClosedBall_pair_compatibility hg k t

/-- Side-pairing involution on non-vertex boundary points of `closedBall (0 : ℂ) 1`
for genus `g`. -/
def diskBoundaryPair (g : ℕ) (x : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 := by
  classical
  exact if h : ∃ (k : Fin (4 * g)) (t : Icc (0 : ℝ) 1),
      0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ x = Homeomorph.MappingClassGroup.polygonArc (4 * g) k t then
    Homeomorph.MappingClassGroup.polygonArc (4 * g)
      (commutatorPair g h.choose) (Homeomorph.MappingClassGroup.flipUnit h.choose_spec.choose)
  else x

/-- Unfolding `diskBoundaryPair` at a non-vertex side point `polygonArc (4 * g) k t`. -/
theorem diskBoundaryPair_polygonArc {g : ℕ} (hg : 2 ≤ g) (k : Fin (4 * g))
    {t : Icc (0 : ℝ) 1} (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    diskBoundaryPair g (Homeomorph.MappingClassGroup.polygonArc (4 * g) k t) =
      Homeomorph.MappingClassGroup.polygonArc (4 * g)
        (commutatorPair g k) (Homeomorph.MappingClassGroup.flipUnit t) := by
  have hex : ∃ (k' : Fin (4 * g)) (t' : Icc (0 : ℝ) 1),
      0 < (t' : ℝ) ∧ (t' : ℝ) < 1 ∧
      Homeomorph.MappingClassGroup.polygonArc (4 * g) k t =
        Homeomorph.MappingClassGroup.polygonArc (4 * g) k' t' := ⟨k, t, ht0, ht1, rfl⟩
  classical
  dsimp only [diskBoundaryPair]
  rw [dite_eq_left hex]
  set k' : Fin (4 * g) := hex.choose
  set t' : Icc (0 : ℝ) 1 := hex.choose_spec.choose
  obtain ⟨ht0', ht1', heq⟩ := hex.choose_spec.choose_spec
  change 0 < (t' : ℝ) at ht0'
  change (t' : ℝ) < 1 at ht1'
  have heq' : diskBoundaryPt (4 * g) ((k : ℝ) + (t : ℝ)) =
      diskBoundaryPt (4 * g) ((k' : ℝ) + (t' : ℝ)) := by
    rw [diskBoundaryPt_eq_polygonArc, diskBoundaryPt_eq_polygonArc]; exact heq
  have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
  have hk'0 : (0 : ℝ) ≤ (k'.val : ℝ) := Nat.cast_nonneg k'.val
  have hkl : (k.val : ℝ) + 1 ≤ ((4 * g : ℕ) : ℝ) := by exact_mod_cast k.isLt
  have hk'l : (k'.val : ℝ) + 1 ≤ ((4 * g : ℕ) : ℝ) := by exact_mod_cast k'.isLt
  have hkt : (k : ℝ) + (t : ℝ) = (k' : ℝ) + (t' : ℝ) :=
    diskBoundaryPt_injective_on (by omega) (by linarith) (by linarith) (by linarith) (by linarith)
      heq'
  have hk_eq : k = k' := by
    apply Fin.ext; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k.val : ℝ) + 1 ≤ (k'.val : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (k'.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hgt
      linarith
  have ht_eq : t = t' := by
    apply Subtype.ext; rw [hk_eq] at hkt; linarith
  congr 1
  · exact congrArg (commutatorPair g) hk_eq.symm
  · exact congrArg Homeomorph.MappingClassGroup.flipUnit ht_eq.symm

/-- `diskBoundaryPair` fixes every point in the open disk `ball (0 : ℂ) 1`. -/
theorem diskBoundaryPair_of_mem_ball {g : ℕ} {x : closedBall (0 : ℂ) 1}
    (hx : (x : ℂ) ∈ ball (0 : ℂ) 1) : diskBoundaryPair g x = x := by
  classical
  dsimp only [diskBoundaryPair]
  have hno : ¬ ∃ (k : Fin (4 * g)) (t : Icc (0 : ℝ) 1),
      0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ x = Homeomorph.MappingClassGroup.polygonArc (4 * g) k t := by
    rintro ⟨k, t, -, -, rfl⟩
    rw [mem_ball_zero_iff, Homeomorph.MappingClassGroup.polygonArc_val] at hx
    have heq : (2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) + (t : ℝ)) / ((4 * g : ℕ) : ℝ)) =
        (((2 * Real.pi * ((k : ℝ) + (t : ℝ)) / (4 * g : ℕ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I] at hx
    linarith
  exact dite_eq_right hno

/-- **Exact `Γ_g`-identification classification on `closedBall (0 : ℂ) 1`**: if `x` is not a vertex
of the `4g`-gon and `γ₁ • diskToH hg x = γ₂ • diskToH hg y`, then either:
1. `y = x` and `γ₁ = γ₂`, OR
2. `x = polygonArc (4 * g) k t` (`0 < t < 1`), `y = diskBoundaryPair g x`, and
   `γ₂⁻¹ * γ₁ = surfaceSideGen hg k`. -/
theorem eq_or_eq_sideGen_of_smul_eq {g : ℕ} (hg : 2 ≤ g)
    {x y : closedBall (0 : ℂ) 1}
    (hnonv : ∀ k : Fin (4 * g), x ≠ Homeomorph.MappingClassGroup.polygonArc (4 * g) k
      ⟨0, le_rfl, zero_le_one⟩)
    {γ₁ γ₂ : hyperbolicSurfaceGroup hg}
    (heq : (γ₁ : PSL(2, ℝ)) • diskToH hg x = (γ₂ : PSL(2, ℝ)) • diskToH hg y) :
    (y = x ∧ γ₁ = γ₂) ∨
      ∃ (k : Fin (4 * g)) (t : Icc (0 : ℝ) 1),
        0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧
        x = Homeomorph.MappingClassGroup.polygonArc (4 * g) k t ∧
        y = diskBoundaryPair g x ∧
        γ₂⁻¹ * γ₁ = surfaceSideGen hg k := by
  have : NeZero g := ⟨by omega⟩
  set P := regularSurfacePolygon hg
  set σ := regularSurfaceSidePairing hg
  have hrel : (γ₂⁻¹ * γ₁ : hyperbolicSurfaceGroup hg) • diskToH hg x = diskToH hg y := by
    change ((γ₂⁻¹ * γ₁ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) • diskToH hg x = diskToH hg y
    rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, heq, inv_smul_smul]
  have horb : diskToH hg y ∈ orbit (hyperbolicSurfaceGroup hg) (diskToH hg x) :=
    ⟨γ₂⁻¹ * γ₁, hrel⟩
  have hiff := σ.mem_orbit_iff_of_mem_carrier (regularSurfaceSidePairing_map_mem hg)
    (disjoint_smul_interior_regularSurfacePolygon hg)
    (by rw [CompactConvexPolygon.carrier_toConvexPolygon]; exact diskToH_mem_carrier hg x)
    (by rw [CompactConvexPolygon.carrier_toConvexPolygon]; exact diskToH_mem_carrier hg y)
  rcases hiff.1 horb with hyx | ⟨k, hxk, hsmul⟩ | ⟨j, _, hj, -, -⟩
  · have hxy : y = x := diskToH_injective hg hyx
    subst hxy
    have hg1 : γ₂⁻¹ * γ₁ = 1 :=
      IsCancelSMul.right_cancel _ _ (diskToH hg y) (hrel.trans (one_smul _ _).symm)
    exact Or.inl ⟨rfl, (inv_mul_eq_one.1 hg1).symm⟩
  · have hside : diskToH hg x ∈ P.toConvexPolygon.side k := hxk
    have hseg : geodesicSegment (P.vertex k) (P.vertex (k + 1)) =
        geodesicLine (geodesicBetween (P.vertex k) (P.vertex (k + 1))) ''
          Icc 0 (dist (P.vertex k) (P.vertex (k + 1))) := by
      have h := geodesicSegment_geodesicLine
        (g := geodesicBetween (P.vertex k) (P.vertex (k + 1)))
        (s := 0) (t := dist (P.vertex k) (P.vertex (k + 1)))
      rwa [geodesicLine_geodesicBetween_zero, geodesicLine_geodesicBetween_dist,
        Set.uIcc_of_le dist_nonneg] at h
    rw [ConvexPolygon.side_def, CompactConvexPolygon.vertex_toConvexPolygon,
      CompactConvexPolygon.vertex_toConvexPolygon, extGeodesicSegment_inl_inl, hseg,
      regularSurfacePolygon_dist_side hg k] at hside
    obtain ⟨s, ⟨hs0, hsL⟩, hs_eq⟩ := hside
    have hLpos : 0 < regularSurfaceSideLen hg := regularSurfaceSideLen_pos hg
    let t : Icc (0 : ℝ) 1 := ⟨s / regularSurfaceSideLen hg,
      div_nonneg hs0 hLpos.le, (div_le_one hLpos).2 hsL⟩
    have hparam : (regularSurfaceSideParam hg k t : ℍ) = diskToH hg x := by
      rw [coe_regularSurfaceSideParam]
      change geodesicLine _ ((s / regularSurfaceSideLen hg) * regularSurfaceSideLen hg) = _
      rw [div_mul_cancel₀ _ hLpos.ne']; exact hs_eq
    have hx_arc : x = Homeomorph.MappingClassGroup.polygonArc (4 * g) k t := by
      apply diskToH_injective hg
      change (regularSurfacePolygonHomeomorphClosedBall hg x : ℍ) =
        (regularSurfacePolygonHomeomorphClosedBall hg
          (Homeomorph.MappingClassGroup.polygonArc (4 * g) k t) : ℍ)
      rw [regularSurfacePolygonHomeomorphClosedBall_polygonArc]
      exact hparam.symm
    have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 fun h0 ↦
      hnonv k (hx_arc.trans (congrArg _ (Subtype.ext h0.symm)))
    have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 fun h1 ↦ by
      have ht_one : t = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext h1
      have hkx : diskToH hg x = P.vertex (k + 1) := by
        rw [← hparam, ht_one, regularSurfaceSideParam_one]
      have hk1 : x = Homeomorph.MappingClassGroup.polygonArc (4 * g) (k + 1)
          ⟨0, le_rfl, zero_le_one⟩ := by
        apply diskToH_injective hg
        rw [hkx]
        change P.vertex (k + 1) = (regularSurfacePolygonHomeomorphClosedBall hg
          (Homeomorph.MappingClassGroup.polygonArc (4 * g) (k + 1) ⟨0, le_rfl, zero_le_one⟩) : ℍ)
        rw [regularSurfacePolygonHomeomorphClosedBall_polygonArc, regularSurfaceSideParam_zero]
      exact hnonv (k + 1) hk1
    have hy_pair : y = diskBoundaryPair g x := by
      rw [hx_arc, diskBoundaryPair_polygonArc hg k ht0 ht1]
      apply diskToH_injective hg
      rw [← hsmul, hx_arc]
      exact regularSurfacePolygonHomeomorphClosedBall_pair_compatibility hg k t
    have hgen : γ₂⁻¹ * γ₁ = surfaceSideGen hg k := by
      apply IsCancelSMul.right_cancel _ _ (diskToH hg x)
      rw [hrel]
      change diskToH hg y = (surfaceSideGen hg k : PSL(2, ℝ)) • diskToH hg x
      rw [surfaceSideGen_val]; exact hsmul.symm
    exact Or.inr ⟨k, t, ht0, ht1, hx_arc, hy_pair, hgen⟩
  · exfalso
    have hxj : diskToH hg x = P.vertex j := by
      rw [CompactConvexPolygon.vertex_toConvexPolygon] at hj
      exact (Sum.inl.inj hj).symm
    have hx0 : x = Homeomorph.MappingClassGroup.polygonArc (4 * g) j
        ⟨0, le_rfl, zero_le_one⟩ := by
      apply diskToH_injective hg
      rw [hxj]
      change P.vertex j = (regularSurfacePolygonHomeomorphClosedBall hg
        (Homeomorph.MappingClassGroup.polygonArc (4 * g) j ⟨0, le_rfl, zero_le_one⟩) : ℍ)
      rw [regularSurfacePolygonHomeomorphClosedBall_polygonArc, regularSurfaceSideParam_zero]
    exact hnonv j hx0

/-- **Universal `Γ_g`-orbit disjointness from disk disjointness**: if `A, B ⊆ closedBall 0 1` are
disjoint, `A` contains no polygon vertex, and `A` is invariant under `diskBoundaryPair g`, then
the `hyperbolicSurfaceGroup hg`-orbits of `diskToH hg '' A` and `diskToH hg '' B` are disjoint. -/
theorem disjoint_orbit_of_disjoint_paired_subsets {g : ℕ} (hg : 2 ≤ g)
    {A B : Set (closedBall (0 : ℂ) 1)} (hAB : Disjoint A B)
    (hnonv : ∀ x ∈ A, ∀ k : Fin (4 * g), x ≠ Homeomorph.MappingClassGroup.polygonArc (4 * g) k
      ⟨0, le_rfl, zero_le_one⟩)
    (hpair : ∀ x ∈ A, diskBoundaryPair g x ∈ A)
    {γ₁ γ₂ : hyperbolicSurfaceGroup hg} {x y : closedBall (0 : ℂ) 1}
    (hx : x ∈ A) (hy : y ∈ B) :
    (γ₁ : PSL(2, ℝ)) • diskToH hg x ≠ (γ₂ : PSL(2, ℝ)) • diskToH hg y := by
  intro heq
  rcases eq_or_eq_sideGen_of_smul_eq hg (hnonv x hx) heq with ⟨rfl, _⟩ | ⟨_, _, _, _, _, rfl, _⟩
  · exact Set.disjoint_left.1 hAB hx hy
  · exact Set.disjoint_left.1 hAB (hpair x hx) hy

end OrbitClassification

/-! ### 3. Periodic Equivariant Path Extension -/

section EquivariantExtension

/-- Periodic equivariant curve extension: given a path `ω : [0, 1] → ℍ` with `ω 1 = γ • ω 0`,
extend `ω` to a `γ`-equivariant curve `ℝ → ℍ` via `t ↦ (γ ^ ⌊t⌋) • ω (t - ⌊t⌋)`. -/
def extendEquivariantPath (γ : PSL(2, ℝ)) (ω : Icc (0 : ℝ) 1 → ℍ) : ℝ → ℍ :=
  fun t ↦ (γ ^ ⌊t⌋) • ω ⟨t - (⌊t⌋ : ℝ),
    sub_nonneg.2 (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩

/-- Evaluation helper avoiding dependent-motive rewrites on `⌊t⌋`. -/
theorem extendEquivariantPath_eq (γ : PSL(2, ℝ)) (ω : Icc (0 : ℝ) 1 → ℍ)
    {t : ℝ} {n : ℤ} (hfl : ⌊t⌋ = n) {u : Icc (0 : ℝ) 1} (hu : (u : ℝ) = t - (n : ℝ)) :
    extendEquivariantPath γ ω t = (γ ^ n) • ω u := by
  dsimp only [extendEquivariantPath]
  have hu' : (⟨t - (⌊t⌋ : ℝ), sub_nonneg.2 (Int.floor_le t),
      by linarith [Int.lt_floor_add_one t]⟩ : Icc (0 : ℝ) 1) = u := by
    apply Subtype.ext; change t - (⌊t⌋ : ℝ) = (u : ℝ); rw [hfl, hu]
  rw [hu', hfl]

/-- Value of `extendEquivariantPath` at `t ∈ [0, 1)`. -/
theorem extendEquivariantPath_of_mem_Ico (γ : PSL(2, ℝ)) (ω : Icc (0 : ℝ) 1 → ℍ)
    {u : Icc (0 : ℝ) 1} (hu1 : (u : ℝ) < 1) :
    extendEquivariantPath γ ω (u : ℝ) = ω u := by
  have hfl : ⌊(u : ℝ)⌋ = 0 := Int.floor_eq_iff.2 ⟨by simpa using u.property.1, by simpa using hu1⟩
  rw [extendEquivariantPath_eq γ ω hfl (u := u) (by simp), zpow_zero, one_smul]

/-- Equivariance of `extendEquivariantPath`. -/
theorem extendEquivariantPath_add_one (γ : PSL(2, ℝ)) (ω : Icc (0 : ℝ) 1 → ℍ) (t : ℝ) :
    extendEquivariantPath γ ω (t + 1) = γ • extendEquivariantPath γ ω t := by
  have hfl : ⌊t + 1⌋ = ⌊t⌋ + 1 := Int.floor_add_one t
  let u : Icc (0 : ℝ) 1 := ⟨t - (⌊t⌋ : ℝ), sub_nonneg.2 (Int.floor_le t),
    by linarith [Int.lt_floor_add_one t]⟩
  rw [extendEquivariantPath_eq γ ω hfl (u := u) (by change t - (⌊t⌋ : ℝ) = _; push_cast; ring),
    extendEquivariantPath_eq γ ω rfl (u := u) rfl, add_comm ⌊t⌋ 1, zpow_one_add, mul_smul]

/-- Range of `extendEquivariantPath` is contained in the union of `⟨γ⟩`-translates of `range ω`. -/
theorem range_extendEquivariantPath_subset (γ : PSL(2, ℝ)) (ω : Icc (0 : ℝ) 1 → ℍ) :
    Set.range (extendEquivariantPath γ ω) ⊆ ⋃ (n : ℤ), (γ ^ n) • Set.range ω := by
  rintro _ ⟨t, rfl⟩
  exact mem_iUnion.2 ⟨⌊t⌋, ⟨ω _, mem_range_self _, rfl⟩⟩

/-- Continuity of `extendEquivariantPath` when `ω` is continuous and `ω 1 = γ • ω 0`. -/
theorem continuous_extendEquivariantPath {γ : PSL(2, ℝ)} {ω : Icc (0 : ℝ) 1 → ℍ}
    (hω : Continuous ω)
    (hend : ω ⟨1, zero_le_one, le_rfl⟩ = γ • ω ⟨0, le_rfl, zero_le_one⟩) :
    Continuous (extendEquivariantPath γ ω) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let clamp : ℝ → Icc (0 : ℝ) 1 := fun s ↦
    ⟨max 0 (min 1 s), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk
      (continuous_const.max (continuous_const.min continuous_id)) _
  by_cases hint : ∃ n : ℤ, t₀ = (n : ℝ)
  · obtain ⟨n, rfl⟩ := hint
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · have hleft_eq : ∀ᶠ t : ℝ in 𝓝[<] (n : ℝ),
          extendEquivariantPath γ ω t = (γ ^ (n - 1)) • ω (clamp (t - ((n - 1 : ℤ) : ℝ))) := by
        have hgt : ∀ᶠ t : ℝ in 𝓝 (n : ℝ), ((n - 1 : ℤ) : ℝ) < t :=
          Ioi_mem_nhds (by push_cast; linarith)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hgt] with t htlt htgt
        have hlt' : t < (n : ℝ) := htlt
        have hfl : ⌊t⌋ = n - 1 := Int.floor_eq_iff.2 ⟨htgt.le, by push_cast at *; linarith⟩
        refine extendEquivariantPath_eq γ ω hfl ?_
        dsimp [clamp]
        have h1 : t - ((n - 1 : ℤ) : ℝ) ≤ 1 := by push_cast; linarith
        have h0 : 0 ≤ t - ((n - 1 : ℤ) : ℝ) := by linarith
        rw [min_eq_right h1, max_eq_right h0]
      have hcontL : Continuous (fun t : ℝ ↦ (γ ^ (n - 1)) • ω (clamp (t - ((n - 1 : ℤ) : ℝ)))) :=
        (continuous_const_smul _).comp
          (hω.comp (hclamp_cont.comp (continuous_id.sub continuous_const)))
      have hvalL : (γ ^ (n - 1)) • ω (clamp ((n : ℝ) - ((n - 1 : ℤ) : ℝ))) =
          extendEquivariantPath γ ω (n : ℝ) := by
        have hsub : clamp ((n : ℝ) - ((n - 1 : ℤ) : ℝ)) = ⟨1, zero_le_one, le_rfl⟩ := by
          apply Subtype.ext; dsimp [clamp]; push_cast; norm_num
        rw [hsub, hend, ← mul_smul, ← zpow_add_one, sub_add_cancel]
        exact (extendEquivariantPath_eq γ ω (Int.floor_intCast n)
          (u := ⟨0, le_rfl, zero_le_one⟩) (by simp)).symm
      rw [ContinuousWithinAt, ← hvalL]
      exact (hcontL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (hleft_eq.mono fun _ h ↦ h.symm)
    · have hright_eq : ∀ᶠ t : ℝ in 𝓝[>] (n : ℝ),
          extendEquivariantPath γ ω t = (γ ^ n) • ω (clamp (t - (n : ℝ))) := by
        have hlt : ∀ᶠ t : ℝ in 𝓝 (n : ℝ), t < (n : ℝ) + 1 := Iio_mem_nhds (by linarith)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt] with t htgt htlt
        have hgt' : (n : ℝ) < t := htgt
        have hfl : ⌊t⌋ = n := Int.floor_eq_iff.2 ⟨hgt'.le, htlt⟩
        refine extendEquivariantPath_eq γ ω hfl ?_
        dsimp [clamp]
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      have hcontR : Continuous (fun t : ℝ ↦ (γ ^ n) • ω (clamp (t - (n : ℝ)))) :=
        (continuous_const_smul _).comp
          (hω.comp (hclamp_cont.comp (continuous_id.sub continuous_const)))
      have hvalR : (γ ^ n) • ω (clamp ((n : ℝ) - (n : ℝ))) =
          extendEquivariantPath γ ω (n : ℝ) := by
        have hsub : clamp ((n : ℝ) - (n : ℝ)) = ⟨0, le_rfl, zero_le_one⟩ := by
          apply Subtype.ext; dsimp [clamp]; norm_num
        rw [hsub]
        exact (extendEquivariantPath_eq γ ω (Int.floor_intCast n)
          (u := ⟨0, le_rfl, zero_le_one⟩) (by simp)).symm
      rw [ContinuousWithinAt, ← hvalR]
      exact (hcontR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (hright_eq.mono fun _ h ↦ h.symm)
  · push Not at hint
    set n := ⌊t₀⌋
    have hgt : (n : ℝ) < t₀ := lt_of_le_of_ne (Int.floor_le t₀) (Ne.symm (hint n))
    have hlt : t₀ < (n : ℝ) + 1 := Int.lt_floor_add_one t₀
    have hcontN : Continuous (fun t : ℝ ↦ (γ ^ n) • ω (clamp (t - (n : ℝ)))) :=
      (continuous_const_smul _).comp
        (hω.comp (hclamp_cont.comp (continuous_id.sub continuous_const)))
    refine hcontN.continuousAt.congr ?_
    filter_upwards [Ioo_mem_nhds hgt hlt] with t ⟨ht1, ht2⟩
    have hfl : ⌊t⌋ = n := Int.floor_eq_iff.2 ⟨ht1.le, ht2⟩
    refine (extendEquivariantPath_eq γ ω hfl ?_).symm
    dsimp [clamp]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]

end EquivariantExtension

end TauCeti.UpperHalfPlane
