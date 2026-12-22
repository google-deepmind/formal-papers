module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Basic
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Stability
public import TauCeti.Geometry.Polygon.Simple
public import TauCeti.Topology.FilledHull

import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.LocalSeparation
import TauCeti.Analysis.Contour.Cycle.Polygon

/-!
# Counterclockwise Sector Angles, Positive Orientation, and Local Interior Sectors

Counterclockwise sector geometry, additive sector measures on triangles, positive orientation of
simple planar polygons in `ℂ`, the local interior-sector characterization at every vertex, and the
lexicographically leftmost extreme-vertex orientation criterion.

## Main declarations

* `Polygon.ccwAngle`, `Polygon.InOpenCCWSector`, `Polygon.ccwAngle_add_ccwAngle`,
  `Polygon.ccwAngle_add_symm`, `Polygon.triangle_sectorMeasure_sum`.
* `Polygon.outVec`, `Polygon.inVec`, `Polygon.interiorAngle`, `Polygon.interiorRegion`,
  `Polygon.IsPositivelyOriented`, `Polygon.IsSimple.isPositivelyOriented_iff_jordanSign_eq_one`,
  `Polygon.IsSimple.isPositivelyOriented_or_reverse`, `Polygon.IsPositivelyOriented.not_reverse`,
  `Polygon.isPositivelyOriented_rotate_iff`,
  `Polygon.IsPositivelyOriented.inOpenCCWSector_of_openSegment_subset`,
  `Polygon.IsPositivelyOriented.eventually_add_smul_mem_interiorRegion`,
  `Polygon.IsSimple.isPositivelyOriented_iff_im_div_pos_at_lexMin`.

## References

* Ian Doust, Michael Leinert, Alan Stoneham, *Approximation in $AC(\sigma)$*, arXiv:1312.1806
  (2013) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Metric Set Topology TauCeti
open scoped Real

namespace Polygon

/-! ### Section 1: Counterclockwise Sector Angle and Additive Sector Measures -/

section CCWAngle

/-- Counterclockwise angle from `u : ℂ` to `v : ℂ` in `[0, 2π)`. -/
noncomputable def ccwAngle (u v : ℂ) : ℝ :=
  if 0 ≤ (v / u).arg then (v / u).arg else (v / u).arg + 2 * π

/-- Definitional unfolding of `Polygon.ccwAngle`. -/
theorem ccwAngle_def (u v : ℂ) :
    ccwAngle u v = if 0 ≤ (v / u).arg then (v / u).arg else (v / u).arg + 2 * π := by rfl

/-- `Polygon.ccwAngle u v` is always nonnegative. -/
theorem ccwAngle_nonneg (u v : ℂ) : 0 ≤ ccwAngle u v := by
  rw [ccwAngle_def]; split_ifs with h <;> [exact h; linarith [Complex.neg_pi_lt_arg (v / u)]]

/-- `Polygon.ccwAngle u v` is always strictly less than `2π`. -/
theorem ccwAngle_lt_two_pi (u v : ℂ) : ccwAngle u v < 2 * π := by
  rw [ccwAngle_def]; split_ifs with h
  · linarith [Complex.arg_le_pi (v / u), Real.pi_pos]
  · linarith [not_le.mp h]

/-- The counterclockwise angle from a vector to itself is `0`. -/
@[simp, grind =] theorem ccwAngle_self (u : ℂ) : ccwAngle u u = 0 := by
  rw [ccwAngle_def]; by_cases hu : u = 0 <;> simp [hu]

/-- The counterclockwise angle from a nonzero vector to its negation is `π`. -/
@[simp, grind =] theorem ccwAngle_neg_right {u : ℂ} (hu : u ≠ 0) : ccwAngle u (-u) = π := by
  rw [ccwAngle_def, neg_div, div_self hu, Complex.arg_neg_one]; simp [Real.pi_pos.le]

/-- Central symmetry: negating both vectors preserves `Polygon.ccwAngle`. -/
@[simp, grind =] theorem ccwAngle_neg_neg (u v : ℂ) : ccwAngle (-u) (-v) = ccwAngle u v := by
  rw [ccwAngle_def, ccwAngle_def, neg_div_neg_eq]

/-- Positive real scaling in either argument preserves `Polygon.ccwAngle`. -/
theorem ccwAngle_smul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (u v : ℂ) :
    ccwAngle (r • u) (s • v) = ccwAngle u v := by
  rw [ccwAngle_def, ccwAngle_def, show (s • v) / (r • u) = ((s / r : ℝ) : ℂ) * (v / u) by
      simp only [Complex.real_smul, Complex.ofReal_div]; ring,
    Complex.arg_ofReal_mul (div_pos hs hr) _]

/-- `ccwAngle u v = 0` for nonzero `u, v` iff `v` is a positive real multiple of `u`. -/
theorem ccwAngle_eq_zero_iff {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ccwAngle u v = 0 ↔ ∃ r : ℝ, 0 < r ∧ v = r • u := by
  rw [ccwAngle_def]; constructor
  · intro h; split_ifs at h with harg
    · have h0 := Complex.arg_eq_zero_iff.mp h
      refine ⟨(v / u).re, lt_of_le_of_ne h0.1 fun he =>
        div_ne_zero hv hu (Complex.ext he.symm h0.2), ?_⟩
      rw [Complex.real_smul, ← (Complex.ext rfl (by simp [h0.2]) : v / u = ((v / u).re : ℂ)),
        div_mul_cancel₀ _ hu]
    · linarith [Complex.neg_pi_lt_arg (v / u), Real.pi_pos]
  · rintro ⟨r, hr, rfl⟩
    rw [show (r • u) / u = (r : ℂ) by rw [Complex.real_smul, mul_div_cancel_right₀ _ hu],
      Complex.arg_ofReal_of_nonneg hr.le]; simp

private theorem arg_mem_Ioo_pi_iff (z : ℂ) : (0 < z.arg ∧ z.arg < π) ↔ 0 < z.im :=
  ⟨fun ⟨h0, hpi⟩ => (Complex.arg_nonneg_iff.mp h0.le).lt_of_ne' fun him =>
    (le_or_gt 0 z.re).elim (fun hre => h0.ne' (Complex.arg_eq_zero_iff.mpr ⟨hre, him⟩))
      (fun hre => hpi.ne (Complex.arg_eq_pi_iff.mpr ⟨hre, him⟩)),
   fun him => ⟨(Complex.arg_nonneg_iff.mpr him.le).lt_of_ne'
      fun h => him.ne' (Complex.arg_eq_zero_iff.mp h).2,
    (Complex.arg_le_pi z).lt_of_ne fun h => him.ne' (Complex.arg_eq_pi_iff.mp h).2⟩⟩

/-- Unconditionally, `0 < ccwAngle u v ∧ ccwAngle u v < π` iff `0 < (v / u).im`. -/
theorem ccwAngle_mem_Ioo_pi_iff (u v : ℂ) :
    (0 < ccwAngle u v ∧ ccwAngle u v < π) ↔ 0 < (v / u).im := by
  rw [ccwAngle_def]; split_ifs with h
  · exact arg_mem_Ioo_pi_iff (v / u)
  · exact ⟨fun ⟨_, hpi⟩ => by linarith [Complex.neg_pi_lt_arg (v / u)],
      fun him => absurd ((arg_mem_Ioo_pi_iff (v / u)).mpr him).1.le h⟩

/-- Unconditionally, `π < ccwAngle u v` iff `(v / u).im < 0`. -/
theorem pi_lt_ccwAngle_iff (u v : ℂ) : π < ccwAngle u v ↔ (v / u).im < 0 := by
  rw [ccwAngle_def]; split_ifs with h
  · exact ⟨fun hpi => by linarith [Complex.arg_le_pi (v / u)],
      fun him => absurd (Complex.arg_neg_iff.mpr him) (not_lt.mpr h)⟩
  · exact ⟨fun _ => Complex.arg_neg_iff.mp (not_le.mp h),
      fun _ => by linarith [Complex.neg_pi_lt_arg (v / u)]⟩

/-- `ccwAngle u v = π` for nonzero `u` iff `v` is a negative real multiple of `u`. -/
theorem ccwAngle_eq_pi_iff {u v : ℂ} (hu : u ≠ 0) :
    ccwAngle u v = π ↔ ∃ r : ℝ, 0 < r ∧ v = -(r • u) := by
  rw [ccwAngle_def]; constructor
  · intro h; split_ifs at h with harg
    · have hpi := Complex.arg_eq_pi_iff.mp h
      refine ⟨-(v / u).re, neg_pos.mpr hpi.1, ?_⟩
      rw [Complex.real_smul, Complex.ofReal_neg, neg_mul, neg_neg,
        ← (Complex.ext rfl (by simp [hpi.2]) : v / u = ((v / u).re : ℂ)), div_mul_cancel₀ _ hu]
    · linarith [Complex.neg_pi_lt_arg (v / u)]
  · rintro ⟨r, hr, rfl⟩
    rw [show -(r • u) / u = ((-r : ℝ) : ℂ) by
        rw [Complex.real_smul, Complex.ofReal_neg, neg_div, mul_div_cancel_right₀ _ hu],
      Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hr)]
    simp [Real.pi_pos.le]

/-- Polar exponential identity: `‖v / u‖ * exp (ccwAngle u v * I) = v / u`. -/
theorem norm_mul_exp_ccwAngle_mul_I (u v : ℂ) :
    (‖v / u‖ : ℂ) * Complex.exp ((ccwAngle u v : ℂ) * I) = v / u := by
  rw [ccwAngle_def]; split_ifs with h
  · exact Complex.norm_mul_exp_arg_mul_I (v / u)
  · rw [show Complex.exp ((((v / u).arg + 2 * π : ℝ) : ℂ) * I) =
        Complex.exp (((v / u).arg : ℂ) * I) by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]; push_cast
      rw [Complex.exp_two_pi_mul_I, mul_one]]
    exact Complex.norm_mul_exp_arg_mul_I (v / u)

/-- Unit complex exponential of `ccwAngle u v` equals `(v / u) / ‖v / u‖`. -/
theorem exp_ccwAngle_mul_I {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    Complex.exp ((ccwAngle u v : ℂ) * I) = (v / u) / (‖v / u‖ : ℂ) := by
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (div_ne_zero hv hu))), mul_comm,
    norm_mul_exp_ccwAngle_mul_I]

/-- Counterclockwise angle of `ρ • (u * exp (θ * I))` equals `θ` for `θ ∈ [0, 2π)`. -/
theorem ccwAngle_smul_mul_exp {u : ℂ} (hu : u ≠ 0) {ρ θ : ℝ} (hρ : 0 < ρ)
    (hθ0 : 0 ≤ θ) (hθ2 : θ < 2 * π) :
    ccwAngle u (ρ • (u * Complex.exp ((θ : ℂ) * I))) = θ := by
  rw [ccwAngle_def, show ρ • (u * Complex.exp ((θ : ℂ) * I)) / u =
      (ρ : ℂ) * Complex.exp ((θ : ℂ) * I) by rw [Complex.real_smul]; field_simp [hu],
    Complex.arg_ofReal_mul hρ _]
  rcases le_or_gt θ π with hle | hgt
  · have harg : (Complex.exp ((θ : ℂ) * I)).arg = θ := by
      rw [Complex.exp_mul_I]; exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hle⟩
    rw [harg]; simp [hθ0]
  · have harg : (Complex.exp ((θ : ℂ) * I)).arg = θ - 2 * π := by
      rw [show Complex.exp ((θ : ℂ) * I) = Complex.exp (((θ - 2 * π : ℝ) : ℂ) * I) by
          rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]; push_cast
          rw [Complex.exp_two_pi_mul_I, div_one], Complex.exp_mul_I]
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩
    rw [harg, ite_eq_right_iff.mpr (fun _ => by linarith)]; ring

private theorem eq_mul_two_pi_of_exp_eq_one {x : ℝ}
    (hx : Complex.exp ((x : ℂ) * I) = 1) : ∃ k : ℤ, x = k * (2 * π) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hx
  have h := congrArg (fun z : ℂ => (z / I).re) hk
  simp only [mul_div_cancel_right₀ _ I_ne_zero, ofReal_re] at h
  rw [← mul_assoc, mul_div_cancel_right₀ _ I_ne_zero] at h
  exact ⟨k, by have hre : ((k : ℂ) * (2 * (π : ℂ))).re = (k : ℝ) * (2 * π) := by norm_cast
               linarith⟩

/-- Complementarity: `ccwAngle u v + ccwAngle v u = 2π` when `u, v ≠ 0` and `ccwAngle u v ≠ 0`. -/
theorem ccwAngle_add_symm {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (h0 : ccwAngle u v ≠ 0) :
    ccwAngle u v + ccwAngle v u = 2 * π := by
  have hpos : 0 < ccwAngle u v := (ccwAngle_nonneg u v).lt_of_ne' h0
  have hpos' : 0 < ccwAngle v u := (ccwAngle_nonneg v u).lt_of_ne' fun hvu => h0 <| by
    obtain ⟨r, hr, rfl⟩ := (ccwAngle_eq_zero_iff hv hu).mp hvu
    exact (ccwAngle_eq_zero_iff hu hv).mpr
      ⟨r⁻¹, inv_pos.mpr hr, by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩
  obtain ⟨k, hk⟩ := eq_mul_two_pi_of_exp_eq_one (x := ccwAngle u v + ccwAngle v u) <| by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, exp_ccwAngle_mul_I hu hv,
      exp_ccwAngle_mul_I hv hu, div_mul_div_comm, show (v / u) * (u / v) = 1 by field_simp,
      ← Complex.ofReal_mul, ← norm_mul, div_mul_div_cancel₀ hu, div_self hv, norm_one,
      Complex.ofReal_one, div_one]
  have h1 : (0 : ℤ) < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : (0 : ℝ) < k)
  have h2 : k < (2 : ℤ) := by
    exact_mod_cast (by nlinarith [ccwAngle_lt_two_pi u v, ccwAngle_lt_two_pi v u, Real.pi_pos] :
      (k : ℝ) < 2)
  rw [hk, show k = 1 by omega, Int.cast_one, one_mul]

/-- Exact additivity: `0 ≤ ccwAngle u w ≤ ccwAngle u v` implies
`ccwAngle u w + ccwAngle w v = ccwAngle u v`. -/
theorem ccwAngle_add_ccwAngle {u v w : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hle : ccwAngle u w ≤ ccwAngle u v) :
    ccwAngle u w + ccwAngle w v = ccwAngle u v := by
  obtain ⟨k, hk⟩ :=
    eq_mul_two_pi_of_exp_eq_one (x := ccwAngle u w + ccwAngle w v - ccwAngle u v) <| by
    rw [Complex.ofReal_sub, Complex.ofReal_add, sub_mul, add_mul, Complex.exp_sub, Complex.exp_add,
      exp_ccwAngle_mul_I hu hw, exp_ccwAngle_mul_I hw hv, exp_ccwAngle_mul_I hu hv]
    have h1 : (w / u) * (v / w) = v / u := by field_simp
    have h3 : (v / u) / (‖v / u‖ : ℂ) ≠ 0 := div_ne_zero (div_ne_zero hv hu)
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (div_ne_zero hv hu)))
    rw [div_mul_div_comm, h1, ← Complex.ofReal_mul, ← norm_mul, h1, div_self h3]
  have h1 : (-1 : ℤ) < k := by
    exact_mod_cast (by nlinarith [ccwAngle_nonneg u w, ccwAngle_nonneg w v,
      ccwAngle_lt_two_pi u v, Real.pi_pos] : -(1 : ℝ) < k)
  have h2 : k < (1 : ℤ) := by
    exact_mod_cast (by nlinarith [ccwAngle_lt_two_pi w v, Real.pi_pos] : (k : ℝ) < 1)
  rw [show k = 0 by omega, Int.cast_zero, zero_mul] at hk; linarith

/-- Strict open counterclockwise sector membership: `w` lies strictly in the CCW sector `(u, v)`. -/
def InOpenCCWSector (u v w : ℂ) : Prop :=
  w ≠ 0 ∧ 0 < ccwAngle u w ∧ ccwAngle u w < ccwAngle u v

/-- Definitional unfolding of `Polygon.InOpenCCWSector`. -/
theorem inOpenCCWSector_def (u v w : ℂ) :
    InOpenCCWSector u v w ↔ w ≠ 0 ∧ 0 < ccwAngle u w ∧ ccwAngle u w < ccwAngle u v := by rfl

/-- Characterization of `Polygon.InOpenCCWSector`. -/
@[simp, grind =] theorem inOpenCCWSector_iff {u v w : ℂ} :
    InOpenCCWSector u v w ↔ w ≠ 0 ∧ 0 < ccwAngle u w ∧ ccwAngle u w < ccwAngle u v := by rfl

/-- Straight-angle sector characterization: `InOpenCCWSector u (-u) w ↔ 0 < (w / u).im`. -/
theorem inOpenCCWSector_neg_iff {u w : ℂ} (hu : u ≠ 0) :
    InOpenCCWSector u (-u) w ↔ 0 < (w / u).im := by
  rw [inOpenCCWSector_iff, ccwAngle_neg_right hu]
  exact ⟨fun ⟨_, h1, h2⟩ => (ccwAngle_mem_Ioo_pi_iff u w).mp ⟨h1, h2⟩,
    fun him => ⟨fun h => by simp [h] at him, (ccwAngle_mem_Ioo_pi_iff u w).mpr him⟩⟩

/-- Positive linear combinations lie in the open CCW sector `(u, v)` when `0 < (v / u).im`. -/
theorem inOpenCCWSector_of_pos_comb {u v : ℂ} (huv : 0 < (v / u).im) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) : InOpenCCWSector u v (r • u + s • v) := by
  have hu : u ≠ 0 := fun h => by simp [h] at huv
  have hv : v ≠ 0 := fun h => by simp [h] at huv
  have him_uw : 0 < ((r • u + s • v) / u).im := by
    rw [show (r • u + s • v) / u = (r : ℂ) + (s : ℂ) * (v / u) by
      simp only [Complex.real_smul, add_div, mul_div_cancel_right₀ _ hu, mul_div_assoc]]
    simpa [add_im, mul_im] using mul_pos hs huv
  have hw : r • u + s • v ≠ 0 := fun h => by rw [h, zero_div, zero_im] at him_uw; exact him_uw.false
  have him_wv : 0 < (v / (r • u + s • v)).im := by
    have hvu : 0 < v.im * u.re - v.re * u.im := by
      rw [Complex.div_im, ← sub_div] at huv
      exact (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hu)).mp huv
    rw [Complex.div_im, ← sub_div, show v.im * (r • u + s • v).re - v.re * (r • u + s • v).im =
      r * (v.im * u.re - v.re * u.im) by simp [Complex.real_smul]; ring]
    exact div_pos (mul_pos hr hvu) (Complex.normSq_pos.mpr hw)
  have h1 := (ccwAngle_mem_Ioo_pi_iff u (r • u + s • v)).mpr him_uw
  have h2 := (ccwAngle_mem_Ioo_pi_iff (r • u + s • v) v).mpr him_wv
  have h3 := (ccwAngle_mem_Ioo_pi_iff u v).mpr huv
  refine ⟨hw, h1.1, by_contra fun hge => ?_⟩
  push Not at hge; linarith [ccwAngle_add_ccwAngle hu hw hv hge, ccwAngle_add_symm hw hv h2.1.ne']

/-- **Generalized triangle angle-sum theorem**: for any centrally symmetric additive sector measure
`Φ : ℂ → ℂ → ℝ`, the three interior `Φ`-angles of a positively oriented triangle sum to `π`. -/
theorem triangle_sectorMeasure_sum {Φ : ℂ → ℂ → ℝ}
    (h_straight : ∀ u : ℂ, u ≠ 0 → Φ u (-u) = π)
    (h_add : ∀ u v w : ℂ, u ≠ 0 → v ≠ 0 → w ≠ 0 →
      0 < ccwAngle u w → ccwAngle u w < ccwAngle u v → Φ u w + Φ w v = Φ u v)
    (h_neg : ∀ u v : ℂ, u ≠ 0 → v ≠ 0 → Φ (-u) (-v) = Φ u v)
    {a b c : ℂ} (hpos : 0 < ((c - a) / (b - a)).im) :
    Φ (b - a) (c - a) + Φ (c - b) (a - b) + Φ (a - c) (b - c) = π := by
  set u := b - a; set v := c - b; set w := a - c
  have hu : u ≠ 0 := fun h => by simp [u, h] at hpos
  have huv_im : 0 < (v / u).im := by
    have hpos' : 0 < ((c - a) / u).im := hpos
    rw [show (c - a) / u = 1 + v / u by
      rw [show c - a = u + v by simp [u, v], add_div, div_self hu]] at hpos'
    simpa using hpos'
  have hv : v ≠ 0 := fun h => by simp [h] at huv_im
  have hsec : InOpenCCWSector u v (-w) := by
    simpa [show -w = u + v by simp [u, v, w], one_smul] using
      inOpenCCWSector_of_pos_comb huv_im zero_lt_one zero_lt_one
  have hw : w ≠ 0 := neg_ne_zero.mp hsec.1
  have huv_ioo := (ccwAngle_mem_Ioo_pi_iff u v).mpr huv_im
  have h1 : Φ u v + Φ v (-u) = π := by
    rw [h_add u (-u) v hu (neg_ne_zero.mpr hu) hv huv_ioo.1
      (by rw [ccwAngle_neg_right hu]; exact huv_ioo.2), h_straight u hu]
  have h2 := h_add u v (-w) hu hv (neg_ne_zero.mpr hw) hsec.2.1 hsec.2.2
  have h3 : Φ (-w) v = Φ w (-v) := by
    simpa only [neg_neg] using h_neg w (-v) hw (neg_ne_zero.mpr hv)
  rw [show c - a = -w by simp [w], show a - b = -u by simp [u], show b - c = -v by simp [v]]
  linarith

end CCWAngle

/-! ### Section 2: Vertex Geometry, Interior Region, and Positive Orientation -/

section Orientation

variable {n : ℕ}

/-- Outgoing edge displacement vector `poly (finRotate n i) - poly i` at vertex `i`. -/
def outVec (poly : Polygon ℂ n) (i : Fin n) : ℂ := poly (finRotate n i) - poly i

/-- Definitional unfolding of `Polygon.outVec`. -/
theorem outVec_def (poly : Polygon ℂ n) (i : Fin n) :
    poly.outVec i = poly (finRotate n i) - poly i := by rfl

/-- Incoming edge displacement vector `poly ((finRotate n).symm i) - poly i` at vertex `i`. -/
def inVec (poly : Polygon ℂ n) (i : Fin n) : ℂ := poly ((finRotate n).symm i) - poly i

/-- Definitional unfolding of `Polygon.inVec`. -/
theorem inVec_def (poly : Polygon ℂ n) (i : Fin n) :
    poly.inVec i = poly ((finRotate n).symm i) - poly i := by rfl

/-- Interior angle at vertex `i`, measured counterclockwise from `outVec i` to `inVec i`. -/
noncomputable def interiorAngle (poly : Polygon ℂ n) (i : Fin n) : ℝ :=
  ccwAngle (poly.outVec i) (poly.inVec i)

/-- Definitional unfolding of `Polygon.interiorAngle`. -/
theorem interiorAngle_def (poly : Polygon ℂ n) (i : Fin n) :
    poly.interiorAngle i = ccwAngle (poly.outVec i) (poly.inVec i) := by rfl

/-- Bounded Jordan interior `TauCeti.filledHull (poly.boundary ℝ) \ poly.boundary ℝ`. -/
noncomputable def interiorRegion (poly : Polygon ℂ n) : Set ℂ :=
  filledHull (poly.boundary ℝ) \ poly.boundary ℝ

/-- Definitional unfolding of `Polygon.interiorRegion`. -/
theorem interiorRegion_def (poly : Polygon ℂ n) :
    poly.interiorRegion = filledHull (poly.boundary ℝ) \ poly.boundary ℝ := by rfl

/-- Membership criterion for `Polygon.interiorRegion`. -/
@[simp, grind =] theorem mem_interiorRegion_iff {poly : Polygon ℂ n} {z : ℂ} :
    z ∈ poly.interiorRegion ↔ z ∈ filledHull (poly.boundary ℝ) ∧ z ∉ poly.boundary ℝ := by rfl

@[simp, grind =] theorem interiorRegion_rotate (poly : Polygon ℂ n) :
    poly.rotate.interiorRegion = poly.interiorRegion := by simp [interiorRegion_def]

@[simp, grind =] theorem interiorRegion_reverse (poly : Polygon ℂ n) :
    poly.reverse.interiorRegion = poly.interiorRegion := by simp [interiorRegion_def]

@[simp, grind =] theorem outVec_rotate (poly : Polygon ℂ n) (i : Fin n) :
    poly.rotate.outVec i = poly.outVec (finRotate n i) := by simp [outVec_def, rotate_apply]

@[simp, grind =] theorem inVec_rotate (poly : Polygon ℂ n) (i : Fin n) :
    poly.rotate.inVec i = poly.inVec (finRotate n i) := by
  simp only [inVec_def, rotate_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

@[simp, grind =] theorem interiorAngle_rotate (poly : Polygon ℂ n) (i : Fin n) :
    poly.rotate.interiorAngle i = poly.interiorAngle (finRotate n i) := by simp [interiorAngle_def]

@[simp, grind =] theorem outVec_reverse (poly : Polygon ℂ n) (i : Fin n) :
    poly.reverse.outVec i = poly.inVec (-i) := by
  rw [outVec_def, inVec_def, reverse_apply, reverse_apply]; congr 2
  exact ((finRotate n).symm_apply_eq.mpr (Fin.finRotate_neg_finRotate i).symm).symm

@[simp, grind =] theorem inVec_reverse (poly : Polygon ℂ n) (i : Fin n) :
    poly.reverse.inVec i = poly.outVec (-i) := by
  simpa using (outVec_reverse poly.reverse (-i)).symm

/-- The vertices of a simple planar polygon are pairwise distinct. -/
theorem IsSimple.injective {poly : Polygon ℂ n} (h : poly.IsSimple ℝ) :
    Function.Injective poly := fun i j hij => by_contra fun hne =>
  (h.eq_vertex_of_mem_edgeSet hne (poly.apply_mem_edgeSet_self ℝ i)
      (hij ▸ poly.apply_mem_edgeSet_self ℝ j)).elim
    (fun ⟨hji, _⟩ => h.hasNondegenerateEdges i (hji ▸ hij))
    (fun ⟨hij', _⟩ => h.hasNondegenerateEdges j (hij' ▸ hij.symm))

/-- Every outgoing edge vector of a simple polygon is nonzero. -/
theorem IsSimple.outVec_ne_zero {poly : Polygon ℂ n} (h : poly.IsSimple ℝ) (i : Fin n) :
    poly.outVec i ≠ 0 := sub_ne_zero.mpr (h.hasNondegenerateEdges i).symm

/-- Every incoming edge vector of a simple polygon is nonzero. -/
theorem IsSimple.inVec_ne_zero {poly : Polygon ℂ n} (h : poly.IsSimple ℝ) (i : Fin n) :
    poly.inVec i ≠ 0 := by
  have := h.hasNondegenerateEdges ((finRotate n).symm i)
  rw [Equiv.apply_symm_apply] at this; exact sub_ne_zero.mpr this

/-- At every vertex of a simple polygon, the interior angle lies strictly in `(0, 2π)`. -/
theorem IsSimple.ccwAngle_outVec_inVec_pos {poly : Polygon ℂ n} (h : poly.IsSimple ℝ) (i : Fin n) :
    0 < ccwAngle (poly.outVec i) (poly.inVec i) := by
  refine (ccwAngle_nonneg _ _).lt_of_ne' fun h0 => ?_
  obtain ⟨r, hr, hrel⟩ := (ccwAngle_eq_zero_iff (h.outVec_ne_zero i) (h.inVec_ne_zero i)).mp h0
  set t : ℝ := min (1 / 2) (r / 2); have ht0 : 0 < t := lt_min (by norm_num) (half_pos hr)
  set z : ℂ := poly i + t • poly.outVec i; set i' := (finRotate n).symm i
  have hz_out : z ∈ poly.edgeSet ℝ i := ⟨t, ⟨ht0.le, (min_le_left _ _).trans (by norm_num)⟩, by
    simp [AffineMap.lineMap_apply_module', outVec_def, z, add_comm]⟩
  have hi'_ne : i' ≠ i := fun he => by
    have := h.hasNondegenerateEdges i'; rw [Equiv.apply_symm_apply, he] at this; exact this rfl
  have hz_in : z ∈ poly.edgeSet ℝ i' := by
    have htr : t / r ≤ 1 := (div_le_one hr).mpr (by linarith [min_le_right (1 / 2) (r / 2)])
    refine ⟨1 - t / r, ⟨by linarith, by linarith [div_pos ht0 hr]⟩, ?_⟩
    rw [AffineMap.lineMap_apply_module', Equiv.apply_symm_apply,
      show (1 - t / r) • (poly i - poly i') + poly i' = poly i + (t / r) • poly.inVec i by
        rw [inVec_def]; simp only [i', Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
        ring, hrel, smul_smul, div_mul_cancel₀ _ hr.ne']
  rcases h.eq_vertex_of_mem_edgeSet hi'_ne.symm hz_out hz_in with ⟨he, _⟩ | ⟨_, hz⟩
  · have : NeZero n := ⟨i.pos.ne'⟩; have h3 := h.three_le
    have h2 : finRotate n (finRotate n i') = i' := by rw [Equiv.apply_symm_apply, ← he]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [finRotate_apply, finRotate_apply, add_assoc, add_eq_left, Fin.ext_iff] at h2
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)] at h2
  · exact (smul_eq_zero.mp (by simpa [z] using hz)).elim ht0.ne' (h.outVec_ne_zero i)

/-- A planar polygon `poly : Polygon ℂ n` is **positively oriented** (counterclockwise) if `3 ≤ n`,
`poly.IsSimple ℝ`, and left-normal rays at interior edge points enter `poly.interiorRegion`. -/
structure IsPositivelyOriented (poly : Polygon ℂ n) : Prop where
  /-- A positively oriented simple polygon has at least three vertices. -/
  three_le : 3 ≤ n
  /-- The polygon is simple. -/
  isSimple : poly.IsSimple ℝ
  /-- Immediately to the left of every interior edge point lies the bounded Jordan interior. -/
  left_eventually_mem_interiorRegion : ∀ (i : Fin n) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 →
    ∀ᶠ h : ℝ in 𝓝[>] 0, poly.edgePath ℝ i s + h • (I * poly.outVec i) ∈ poly.interiorRegion

/-- Characterization of `Polygon.IsPositivelyOriented`. -/
@[grind =] theorem isPositivelyOriented_iff {poly : Polygon ℂ n} :
    poly.IsPositivelyOriented ↔
      3 ≤ n ∧ poly.IsSimple ℝ ∧ ∀ (i : Fin n) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 →
        ∀ᶠ h : ℝ in 𝓝[>] 0,
          poly.edgePath ℝ i s + h • (I * poly.outVec i) ∈ poly.interiorRegion :=
  ⟨fun h => ⟨h.three_le, h.isSimple, h.left_eventually_mem_interiorRegion⟩, fun ⟨h1, h2, h3⟩ => ⟨h1,
    h2, h3⟩⟩

private theorem eventually_normal_of_edge [NeZero n] {poly : Polygon ℂ n} (h : poly.IsSimple ℝ)
    (i : Fin n) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      poly.edgePath ℝ i s + ε • ((TauCeti.Contour.jordanSign poly.boundaryParam 0 n : ℝ) •
        (I * poly.outVec i)) ∈ poly.interiorRegion ∧
      poly.edgePath ℝ i s - ε • ((TauCeti.Contour.jordanSign poly.boundaryParam 0 n : ℝ) •
        (I * poly.outVec i)) ∉ filledHull (poly.boundary ℝ) := by
  have ht0 : ((i : ℕ) : ℝ) + s ∈ Ioo (0 : ℝ) n := by
    have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    exact ⟨by positivity [hs.1], by linarith [hs.2]⟩
  have hd : HasDerivAt poly.boundaryParam (poly.outVec i) ((i : ℕ) + s) := by
    refine (by simpa using (((hasDerivAt_id ((i : ℕ) + s)).sub_const ((i : ℕ) : ℝ)).smul_const
      (poly.outVec i)).add_const (poly i) :
      HasDerivAt (fun u : ℝ => (u - (i : ℕ)) • poly.outVec i + poly i) _ _).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds (by linarith [hs.1] : ((i : ℕ) : ℝ) < (i : ℕ) + s)
      (by linarith [hs.2] : (i : ℕ) + s < (i : ℕ) + 1)] with u hu
    have hbp := poly.boundaryParam_natCast_add i (s := u - (i : ℕ))
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [add_sub_cancel] at hbp; rw [hbp, edgePath, AffineMap.lineMap_apply_module', outVec_def]
  have hev := poly.isPolygonalOnInterval_boundaryParam.absolutelyContinuousOnInterval
    |>.eventually_mem_filledHull_sdiff_and_notMem_of_hasDerivAt
      (by simpa using (poly.periodic_boundaryParam 0).symm) h.injOn_boundaryParam ht0 hd
      (h.outVec_ne_zero i)
  rwa [poly.image_boundaryParam, poly.boundaryParam_natCast_add i ⟨hs.1.le, hs.2.le⟩] at hev

private theorem jordanSign_eq_one_or_neg_one [NeZero n] {poly : Polygon ℂ n}
    (h : poly.IsSimple ℝ) :
    TauCeti.Contour.jordanSign poly.boundaryParam 0 n = 1 ∨
      TauCeti.Contour.jordanSign poly.boundaryParam 0 n = -1 :=
  poly.isPolygonalOnInterval_boundaryParam.absolutelyContinuousOnInterval
    |>.jordanSign_eq_one_or_neg_one (Nat.cast_pos.mpr (NeZero.pos n))
      (by simpa using (poly.periodic_boundaryParam 0).symm) h.injOn_boundaryParam

private theorem neg_jordanSign_contradiction [NeZero n] {poly : Polygon ℂ n}
    (h : poly.IsSimple ℝ) (i : Fin n) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hm1 : TauCeti.Contour.jordanSign poly.boundaryParam 0 n = -1)
    (hfreq : ∃ᶠ ε : ℝ in 𝓝[>] 0,
      poly.edgePath ℝ i s + ε • (I * poly.outVec i) ∈ poly.interiorRegion) : False := by
  have hev := eventually_normal_of_edge h i hs; rw [hm1, Int.cast_neg, Int.cast_one] at hev
  obtain ⟨ε, hε1, hε2⟩ := (hfreq.and_eventually hev).exists
  exact hε2.2 (by simpa [smul_neg, neg_smul, sub_eq_add_neg] using hε1.1)

/-- Bridge to `TauCeti.Contour.jordanSign`: positive orientation iff `jordanSign = 1`. -/
theorem IsSimple.isPositivelyOriented_iff_jordanSign_eq_one [NeZero n] {poly : Polygon ℂ n}
    (h : poly.IsSimple ℝ) :
    poly.IsPositivelyOriented ↔ TauCeti.Contour.jordanSign poly.boundaryParam 0 n = 1 := by
  refine ⟨fun hpos => (jordanSign_eq_one_or_neg_one h).resolve_right fun hm1 =>
      neg_jordanSign_contradiction h ⟨0, NeZero.pos n⟩ ⟨by norm_num, by norm_num⟩ hm1
        (hpos.left_eventually_mem_interiorRegion ⟨0, NeZero.pos n⟩ (1 / 2)
          ⟨by norm_num, by norm_num⟩).frequently,
    fun hjs => ⟨h.three_le, h, fun i s hs => ?_⟩⟩
  have hev := eventually_normal_of_edge h i hs
  rw [hjs, Int.cast_one, one_smul] at hev; exact hev.mono fun _ hh => hh.1

/-- Single-edge criterion: arbitrarily small left-normal steps entering `interiorRegion` imply
positive orientation. -/
theorem IsSimple.isPositivelyOriented_of_frequently_left_mem [NeZero n] {poly : Polygon ℂ n}
    (h : poly.IsSimple ℝ) (i : Fin n) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hfreq : ∃ᶠ ε : ℝ in 𝓝[>] 0,
      poly.edgePath ℝ i s + ε • (I * poly.outVec i) ∈ poly.interiorRegion) :
    poly.IsPositivelyOriented :=
  h.isPositivelyOriented_iff_jordanSign_eq_one.mpr <|
    (jordanSign_eq_one_or_neg_one h).resolve_right (neg_jordanSign_contradiction h i hs · hfreq)

/-- Right-normal steps at any interior edge point of a positively oriented polygon exit
`filledHull (poly.boundary ℝ)`. -/
theorem IsPositivelyOriented.right_eventually_notMem_filledHull {poly : Polygon ℂ n}
    (hpos : poly.IsPositivelyOriented) (i : Fin n) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      poly.edgePath ℝ i s - h • (I * poly.outVec i) ∉ filledHull (poly.boundary ℝ) := by
  have : NeZero n := ⟨by have := hpos.three_le; omega⟩
  have hev := eventually_normal_of_edge hpos.isSimple i hs
  rw [hpos.isSimple.isPositivelyOriented_iff_jordanSign_eq_one.mp hpos, Int.cast_one, one_smul]
    at hev
  exact hev.mono fun _ hh => hh.2

/-- If `poly` is simple and not positively oriented, then right-normal steps at any interior edge
point enter `poly.interiorRegion`. -/
theorem IsSimple.right_eventually_mem_interiorRegion_of_not_pos [NeZero n] {poly : Polygon ℂ n}
    (h : poly.IsSimple ℝ) (hneg : ¬ poly.IsPositivelyOriented) (i : Fin n) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      poly.edgePath ℝ i s - ε • (I * poly.outVec i) ∈ poly.interiorRegion := by
  have hm1 : TauCeti.Contour.jordanSign poly.boundaryParam 0 n = -1 :=
    (jordanSign_eq_one_or_neg_one h).resolve_left
      (mt h.isPositivelyOriented_iff_jordanSign_eq_one.mpr hneg)
  have hev := eventually_normal_of_edge h i hs
  rw [hm1, Int.cast_neg, Int.cast_one] at hev
  exact hev.mono fun _ hh => by simpa [smul_neg, neg_smul, sub_eq_add_neg] using hh.1

private theorem jordanSign_reverse [NeZero n] (poly : Polygon ℂ n) :
    TauCeti.Contour.jordanSign poly.reverse.boundaryParam 0 n =
      -TauCeti.Contour.jordanSign poly.boundaryParam 0 n := by
  rw [show poly.reverse.boundaryParam = fun t => poly.boundaryParam (0 + (n : ℝ) - t) from
    funext fun t => by
      rw [boundaryParam_reverse, zero_add, sub_eq_add_neg, add_comm]
      exact (poly.periodic_boundaryParam (-t)).symm]
  exact poly.isPolygonalOnInterval_boundaryParam.absolutelyContinuousOnInterval.jordanSign_comp_sub

/-- **Orientation dichotomy**: every simple polygon with `NeZero n` or its reversal is positively
oriented. -/
theorem IsSimple.isPositivelyOriented_or_reverse [NeZero n] {poly : Polygon ℂ n}
    (h : poly.IsSimple ℝ) : poly.IsPositivelyOriented ∨ poly.reverse.IsPositivelyOriented :=
  (jordanSign_eq_one_or_neg_one h).imp h.isPositivelyOriented_iff_jordanSign_eq_one.mpr fun hm1 =>
    h.reverse.isPositivelyOriented_iff_jordanSign_eq_one.mpr
      (by rw [jordanSign_reverse, hm1, neg_neg])

/-- Reversing a positively oriented simple polygon yields a non-positively oriented polygon. -/
theorem IsPositivelyOriented.not_reverse {poly : Polygon ℂ n} (hpos : poly.IsPositivelyOriented) :
    ¬ poly.reverse.IsPositivelyOriented := by
  have : NeZero n := ⟨by have := hpos.three_le; omega⟩
  rw [hpos.isSimple.reverse.isPositivelyOriented_iff_jordanSign_eq_one, jordanSign_reverse,
    hpos.isSimple.isPositivelyOriented_iff_jordanSign_eq_one.mp hpos]; norm_num

/-- Cyclic vertex relabelling preserves and reflects positive orientation. -/
@[simp] theorem isPositivelyOriented_rotate_iff (poly : Polygon ℂ n) :
    poly.rotate.IsPositivelyOriented ↔ poly.IsPositivelyOriented := by
  simp only [isPositivelyOriented_iff, isSimple_rotate_iff, interiorRegion_rotate,
    edgePath_rotate, outVec_rotate]
  exact ⟨fun ⟨h3, hs, hleft⟩ => ⟨h3, hs, fun i s hst => by
    have := hleft ((finRotate n).symm i) s hst; rwa [Equiv.apply_symm_apply] at this⟩,
    fun ⟨h3, hs, hleft⟩ => ⟨h3, hs, fun i s hst => hleft (finRotate n i) s hst⟩⟩

/-- Iterated cyclic relabelling preserves positive orientation. -/
theorem IsPositivelyOriented.iterate_rotate {poly : Polygon ℂ n}
    (hpos : poly.IsPositivelyOriented) (k : ℕ) :
    (Polygon.rotate^[k] poly).IsPositivelyOriented := by
  induction k generalizing poly with
  | zero => exact hpos
  | succ k ih =>
    simpa only [Function.iterate_succ_apply] using ih ((isPositivelyOriented_rotate_iff _).mpr hpos)

/-! ### Local Interior Sector and Extreme-Vertex Orientation -/

private theorem polar_ray_eq {u w : ℂ} (hu : u ≠ 0) (t : ℝ) :
    t • w = (t * ‖w‖ / ‖u‖) • (u * Complex.exp ((ccwAngle u w : ℂ) * I)) := by
  simpa [Complex.real_smul] using (show ((t * ‖w‖ / ‖u‖ : ℝ) : ℂ) *
      (u * Complex.exp ((ccwAngle u w : ℂ) * I)) = (t : ℂ) * w by
    rw [show ((t * ‖w‖ / ‖u‖ : ℝ) : ℂ) * (u * Complex.exp ((ccwAngle u w : ℂ) * I)) =
      (t : ℂ) * (((‖w / u‖ : ℂ) * Complex.exp ((ccwAngle u w : ℂ) * I)) * u) by
        rw [norm_div]; push_cast; ring,
      norm_mul_exp_ccwAngle_mul_I, div_mul_cancel₀ w hu]).symm

private theorem isClosed_iUnion_edgeSet (poly : Polygon ℂ n) (P : Fin n → Prop) :
    IsClosed (⋃ (j : Fin n) (_ : P j), poly.edgeSet ℝ j) :=
  isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ =>
    (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed

private theorem exists_ball_inter_boundary_at_vertex {poly : Polygon ℂ n} (h : poly.IsSimple ℝ)
    (i : Fin n) :
    ∃ r > 0, r < ‖poly.outVec i‖ ∧ r < ‖poly.inVec i‖ ∧
      ∀ z ∈ ball (poly i) r,
        z ∈ poly.boundary ℝ ↔ z ∈ poly.edgeSet ℝ i ∨ z ∈ poly.edgeSet ℝ ((finRotate n).symm i) := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp
    (isClosed_iUnion_edgeSet poly fun j => j ≠ i ∧ j ≠ (finRotate n).symm i).isOpen_compl
    (poly i) (by
      simp only [mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
      exact fun j ⟨h1, h2⟩ =>
        h.apply_notMem_edgeSet h1.symm fun e => h2 ((finRotate n).symm_apply_eq.mpr e).symm)
  have hu : 0 < ‖poly.outVec i‖ := norm_pos_iff.mpr (h.outVec_ne_zero i)
  have hv : 0 < ‖poly.inVec i‖ := norm_pos_iff.mpr (h.inVec_ne_zero i)
  refine ⟨min r₀ (min (‖poly.outVec i‖ / 2) (‖poly.inVec i‖ / 2)), by positivity,
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hu)),
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hv)), fun z hz =>
      ⟨fun hzb => ?_, fun h12 =>
        h12.elim (fun h1 => mem_iUnion.mpr ⟨i, h1⟩) (fun h2 => mem_iUnion.mpr ⟨_, h2⟩)⟩⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hzb
  by_cases h1 : j = i
  · exact Or.inl (h1 ▸ hj)
  · by_cases h2 : j = (finRotate n).symm i
    · exact Or.inr (h2 ▸ hj)
    · exact absurd (mem_iUnion₂.mpr ⟨j, ⟨h1, h2⟩, hj⟩)
        (hball (ball_subset_ball (min_le_left _ _) hz))

private theorem exists_ball_boundary_subset_line_at_edge {poly : Polygon ℂ n} (h : poly.IsSimple ℝ)
    (i : Fin n) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ δ > 0, ∀ z ∈ ball (poly.edgePath ℝ i s) δ,
      z ∈ poly.boundary ℝ → ((poly.outVec i)⁻¹ * (z - poly.edgePath ℝ i s)).im = 0 := by
  set m := poly.edgePath ℝ i s
  have hm_open : m ∈ openSegment ℝ (poly i) (poly (finRotate n i)) := by
    rw [openSegment_eq_image']
    exact ⟨s, hs, by simp [m, edgePath, AffineMap.lineMap_apply_module', add_comm]⟩
  have hne0 : m ≠ poly i := fun he => hs.1.ne' (AffineMap.lineMap_injective ℝ
    (h.hasNondegenerateEdges i) (he.trans (AffineMap.lineMap_apply_zero _ _).symm))
  have hne1 : m ≠ poly (finRotate n i) := fun he => hs.2.ne (AffineMap.lineMap_injective ℝ
    (h.hasNondegenerateEdges i) (he.trans (AffineMap.lineMap_apply_one _ _).symm))
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp
    (isClosed_iUnion_edgeSet poly (· ≠ i)).isOpen_compl m (by
      simp only [mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
      intro j hji hmj
      exact (h.eq_vertex_of_mem_edgeSet hji hmj
        (poly.edgePath_mem_edgeSet i ⟨hs.1.le, hs.2.le⟩)).elim
        (fun ⟨_, hm⟩ => hne0 hm) (fun ⟨hj, hm⟩ => hne1 (hj ▸ hm)))
  obtain ⟨δ₂, hδ₂, hline⟩ :=
    TauCeti.exists_ball_openSegment_eq_line (h.hasNondegenerateEdges i) hm_open
  refine ⟨min (min δ₁ δ₂) (min (dist m (poly i)) (dist m (poly (finRotate n i)))),
    lt_min (lt_min hδ₁ hδ₂) (lt_min (dist_pos.mpr hne0) (dist_pos.mpr hne1)), fun z hz hzb => ?_⟩
  have hze : z ∈ poly.edgeSet ℝ i := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hzb
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact absurd (mem_iUnion₂.mpr ⟨j, hji, hj⟩)
        (hball₁ (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz))
  obtain ⟨t, ht, htz⟩ := (edgeSet_eq_image_edgePath ℝ poly i) ▸ hze
  have ht0 : 0 < t := ht.1.lt_of_ne' fun h0 => by
    have hlt := (mem_ball.mp hz).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [← htz, h0, edgePath, AffineMap.lineMap_apply_zero, dist_comm] at hlt; exact hlt.false
  have ht1 : t < 1 := ht.2.lt_of_ne fun h1 => by
    have hlt := (mem_ball.mp hz).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [← htz, h1, edgePath, AffineMap.lineMap_apply_one, dist_comm] at hlt; exact hlt.false
  refine (hline z (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz)).mp ?_
  rw [openSegment_eq_image']
  exact ⟨t, ⟨ht0, ht1⟩, by simpa [edgePath, AffineMap.lineMap_apply_module', add_comm] using htz⟩

private theorem sector_arcs_inside_outside {poly : Polygon ℂ n} (hpos : poly.IsPositivelyOriented)
    (i : Fin n) :
    ∃ r > 0, r < ‖poly.outVec i‖ ∧ r < ‖poly.inVec i‖ ∧
      ∀ ρ ∈ Ioo (0 : ℝ) r,
        (∀ θ ∈ Ioo (0 : ℝ) (poly.interiorAngle i),
          poly i + (ρ / ‖poly.outVec i‖) • (poly.outVec i * Complex.exp ((θ : ℂ) * I)) ∈
            poly.interiorRegion) ∧
        (∀ θ ∈ Ioo (poly.interiorAngle i) (2 * π),
          poly i + (ρ / ‖poly.outVec i‖) • (poly.outVec i * Complex.exp ((θ : ℂ) * I)) ∉
            filledHull (poly.boundary ℝ)) := by
  set p := poly i; set u := poly.outVec i; set v := poly.inVec i; set α := poly.interiorAngle i
  have hu : u ≠ 0 := hpos.isSimple.outVec_ne_zero i
  have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hα_pos : 0 < α := hpos.isSimple.ccwAngle_outVec_inVec_pos i
  have hα_lt : α < 2 * π := ccwAngle_lt_two_pi u v
  obtain ⟨r, hr, hru, hrv, hloc⟩ := exists_ball_inter_boundary_at_vertex hpos.isSimple i
  refine ⟨r, hr, hru, hrv, fun ρ hρ => ?_⟩
  let c : ℝ → ℂ := fun θ => p + (ρ / ‖u‖) • (u * Complex.exp ((θ : ℂ) * I))
  have hc_cont : Continuous c := by fun_prop
  have hc_norm : ∀ θ : ℝ, ‖c θ - p‖ = ρ := fun θ => by
    simp only [c, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hρ.1 hu_norm), norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      div_mul_cancel₀ _ hu_norm.ne']
  have hc_not_bdry : ∀ θ : ℝ, 0 < θ → θ < 2 * π → θ ≠ α → c θ ∉ poly.boundary ℝ := by
    intro θ hθ0 hθ2 hθα hbd
    have hccw : ccwAngle u (c θ - p) = θ := by
      simpa [c] using ccwAngle_smul_mul_exp hu (div_pos hρ.1 hu_norm) hθ0.le hθ2
    rcases (hloc (c θ) (by rw [mem_ball, dist_eq_norm, hc_norm]; exact hρ.2)).mp hbd with h1 | h2
    · obtain ⟨t, ht, htz⟩ := (edgeSet_eq_image_edgePath ℝ poly i) ▸ h1
      have ht_pos : 0 < t := ht.1.lt_of_ne' fun h0 => by
        have := hc_norm θ; rw [show c θ = p by simpa [h0, edgePath] using htz.symm,
          sub_self, norm_zero] at this; linarith [hρ.1]
      rw [show c θ - p = t • u by rw [← htz, edgePath, AffineMap.lineMap_apply_module',
            add_sub_cancel_right]; rfl,
        (ccwAngle_eq_zero_iff hu (smul_ne_zero ht_pos.ne' hu)).mpr ⟨t, ht_pos, rfl⟩] at hccw
      linarith
    · set i' := (finRotate n).symm i
      obtain ⟨t, ht, htz⟩ := (edgeSet_eq_image_edgePath ℝ poly i') ▸ h2
      have hrot : poly (finRotate n i') = p := congrArg poly (Equiv.apply_symm_apply _ _)
      have h1t : 0 < 1 - t := (sub_nonneg.mpr ht.2).lt_of_ne' fun h0 => by
        have := hc_norm θ; rw [show c θ = p by
          rw [← htz, show t = 1 by linarith, edgePath, AffineMap.lineMap_apply_one, hrot],
          sub_self, norm_zero] at this; linarith [hρ.1]
      rw [show c θ - p = (1 - t) • v by
            rw [← htz, edgePath, AffineMap.lineMap_apply_module', hrot, show v = poly i' - p from
              rfl]; simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring,
          show ccwAngle u ((1 - t) • v) = α by
            simpa [one_smul, α, interiorAngle_def] using ccwAngle_smul zero_lt_one h1t u v] at hccw
      exact hθα hccw.symm
  set s := ρ / ‖u‖; set m := poly.edgePath ℝ i s
  have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hρ.1 hu_norm, (div_lt_one hu_norm).mpr (hρ.2.trans hru)⟩
  have hc0 : c 0 = m := by
    simp [c, m, edgePath, AffineMap.lineMap_apply_module', outVec_def, p, u, s, add_comm]
  have hc2pi : c (2 * π) = m := by
    rw [← hc0]; simp only [c, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [show Complex.exp (((2 * π : ℝ) : ℂ) * I) = 1 by push_cast; exact Complex.exp_two_pi_mul_I,
      mul_one]
  obtain ⟨δ, hδ, hline⟩ := exists_ball_boundary_subset_line_at_edge hpos.isSimple i hs
  have hsub_c : ∀ θ : ℝ, (u⁻¹ * (c θ - m)).im = s * Real.sin θ := fun θ => by
    rw [show u⁻¹ * (c θ - m) = (s : ℂ) * (Complex.exp ((θ : ℂ) * I) - 1) by
      rw [show c θ - m = (s : ℂ) * u * (Complex.exp ((θ : ℂ) * I) - 1) by
        rw [← hc0]; simp only [c, Complex.real_smul, Complex.ofReal_zero, zero_mul,
          Complex.exp_zero, mul_one, s]; ring]; field_simp [hu]]
    simp [Complex.exp_ofReal_mul_I_im]
  have hb_dir : ∀ d : ℂ, ∀ᶠ ε : ℝ in 𝓝[>] 0, m + ε • d ∈ ball m δ := fun d =>
    nhdsWithin_le_nhds ((by fun_prop : Continuous fun ε : ℝ => m + ε • d).continuousAt
      |>.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa using hδ)))
  constructor
  · obtain ⟨ε, hε_in, hε_ball, hε_pos⟩ := ((hpos.left_eventually_mem_interiorRegion i s hs).and
      ((hb_dir (I * u)).and self_mem_nhdsWithin)).exists
    have hb_c0 : ∀ᶠ θ : ℝ in 𝓝[>] 0, c θ ∈ ball m δ := nhdsWithin_le_nhds
      (hc_cont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (hc0 ▸ mem_ball_self hδ)))
    obtain ⟨θ₀, hθ₀_ball, hθ₀_ioo⟩ :=
      (hb_c0.and (Ioo_mem_nhdsGT (lt_min hα_pos Real.pi_pos))).exists
    have hθ₀_fh : c θ₀ ∈ filledHull (poly.boundary ℝ) :=
      (mem_filledHull_iff_of_mem_connectedComponentIn
        (TauCeti.mem_connectedComponentIn_of_locally_subset_line_of_im_pos hline hε_ball hθ₀_ball
          (by rw [add_sub_cancel_left, Complex.real_smul,
            show u⁻¹ * ((ε : ℂ) * (I * u)) = (ε : ℂ) * I by field_simp [hu]]; simpa using hε_pos)
          (by rw [hsub_c]; exact mul_pos hs.1 (Real.sin_pos_of_pos_of_lt_pi hθ₀_ioo.1
                (hθ₀_ioo.2.trans_le (min_le_right _ _)))))).mpr hε_in.1
    have hsub := (isPreconnected_Ioo.image c hc_cont.continuousOn).subset_filledHull
      (disjoint_left.mpr fun _ ⟨θ, hθ, hEq⟩ => hEq ▸ hc_not_bdry θ hθ.1 (hθ.2.trans hα_lt) hθ.2.ne)
      ⟨c θ₀, ⟨θ₀, ⟨hθ₀_ioo.1, hθ₀_ioo.2.trans_le (min_le_left _ _)⟩, rfl⟩, hθ₀_fh⟩
    exact fun θ hθ => ⟨hsub ⟨θ, hθ, rfl⟩, hc_not_bdry θ hθ.1 (hθ.2.trans hα_lt) hθ.2.ne⟩
  · obtain ⟨ε, hε_out, hε_ball, hε_pos⟩ := ((hpos.right_eventually_notMem_filledHull i hs).and
      (((hb_dir (-(I * u))).mono fun _ h => by rwa [smul_neg, ← sub_eq_add_neg] at h).and
        self_mem_nhdsWithin)).exists
    have hb_c2 : ∀ᶠ θ : ℝ in 𝓝[<] (2 * π), c θ ∈ ball m δ := nhdsWithin_le_nhds
      (hc_cont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (hc2pi ▸ mem_ball_self hδ)))
    obtain ⟨θ₁, hθ₁_ball, hθ₁_ioo⟩ := (hb_c2.and
      (Ioo_mem_nhdsLT (a := max α π) (max_lt hα_lt (by linarith [Real.pi_pos])))).exists
    have hθ₁_out : c θ₁ ∉ filledHull (poly.boundary ℝ) :=
      mt (mem_filledHull_iff_of_mem_connectedComponentIn
        (TauCeti.mem_connectedComponentIn_of_locally_subset_line_of_im_pos
          (fun z hz hb => by rw [neg_mul, neg_im, hline z hz hb, neg_zero]) hε_ball hθ₁_ball
          (by rw [sub_sub_cancel_left, Complex.real_smul,
            show (-u⁻¹) * -((ε : ℂ) * (I * u)) = (ε : ℂ) * I by field_simp [hu]]
              simpa using hε_pos)
          (by rw [neg_mul, neg_im, hsub_c]
              have hsin' := Real.sin_pos_of_pos_of_lt_pi
                (show 0 < θ₁ - π by linarith [le_max_right α π, hθ₁_ioo.1])
                (by linarith [hθ₁_ioo.2])
              rw [Real.sin_sub_pi] at hsin'; nlinarith [hs.1]))).mp hε_out
    intro θ hθ hfh
    exact hθ₁_out ((isPreconnected_Ioo.image c hc_cont.continuousOn).subset_filledHull
      (disjoint_left.mpr fun _ ⟨θ, hθ, hEq⟩ =>
        hEq ▸ hc_not_bdry θ (hα_pos.trans hθ.1) hθ.2 hθ.1.ne')
      ⟨c θ, ⟨θ, hθ, rfl⟩, hfh⟩ ⟨θ₁, ⟨(le_max_left α π).trans_lt hθ₁_ioo.1, hθ₁_ioo.2⟩, rfl⟩)

/-- **Local interior sector theorem (forward)**: if `openSegment ℝ (poly i) q ⊆ poly.interiorRegion`
then `q - poly i` lies strictly in the open CCW interior sector `(poly.outVec i, poly.inVec i)`. -/
theorem IsPositivelyOriented.inOpenCCWSector_of_openSegment_subset {poly : Polygon ℂ n}
    (hpos : poly.IsPositivelyOriented) (i : Fin n) {q : ℂ} (hq : q ≠ poly i)
    (hseg : openSegment ℝ (poly i) q ⊆ poly.interiorRegion) :
    InOpenCCWSector (poly.outVec i) (poly.inVec i) (q - poly i) := by
  set p := poly i; set u := poly.outVec i; set w := q - p
  have hw : w ≠ 0 := sub_ne_zero.mpr hq; have hu : u ≠ 0 := hpos.isSimple.outVec_ne_zero i
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  obtain ⟨r, hr, hru, hrv, harcs⟩ := sector_arcs_inside_outside hpos i
  set ρ := min (r / 2) (‖w‖ / 2); set t := ρ / ‖w‖; set z := p + t • w
  have hρ_pos : 0 < ρ := lt_min (half_pos hr) (half_pos hwn)
  have hρ_r : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hz_in : z ∈ poly.interiorRegion := hseg (by
    rw [openSegment_eq_image']; exact ⟨t, ⟨div_pos hρ_pos hwn,
      (div_lt_one hwn).mpr ((min_le_right _ _).trans_lt (half_lt_self hwn))⟩, by simp [z, w]⟩)
  have htc_of : ∀ {v : ℂ} {c : ℝ}, v ≠ 0 → 0 < c → w = c • v → t * c = ρ / ‖v‖ :=
    fun {v c} hv hc hwc => by
    have hn : ‖w‖ = c * ‖v‖ := by rw [hwc, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    simp only [t, hn]; field_simp [hc.ne', (norm_pos_iff.mpr hv).ne']
  refine ⟨hw, (ccwAngle_nonneg u w).lt_of_ne' fun h0 => hz_in.2 ?_, by_contra fun hge => ?_⟩
  · obtain ⟨c, hc, hwc⟩ := (ccwAngle_eq_zero_iff hu hw).mp h0
    have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
    refine mem_iUnion.mpr ⟨i, ρ / ‖u‖,
      ⟨(div_pos hρ_pos hun).le, (div_le_one hun).mpr (hρ_r.trans hru).le⟩, ?_⟩
    rw [AffineMap.lineMap_apply_module', add_comm, ← outVec_def, ← htc_of hu hc hwc,
      mul_smul, ← hwc]
  · push Not at hge
    rcases hge.eq_or_lt with heq | hgt
    · apply hz_in.2
      have hvw : ccwAngle (poly.inVec i) w = 0 := by
        linarith [ccwAngle_add_ccwAngle hu hw (hpos.isSimple.inVec_ne_zero i) heq.le]
      obtain ⟨c, hc, hwc⟩ := (ccwAngle_eq_zero_iff (hpos.isSimple.inVec_ne_zero i) hw).mp hvw
      have hvn : 0 < ‖poly.inVec i‖ := norm_pos_iff.mpr (hpos.isSimple.inVec_ne_zero i)
      refine mem_iUnion.mpr ⟨(finRotate n).symm i, 1 - ρ / ‖poly.inVec i‖,
        ⟨by linarith [(div_lt_one hvn).mpr (hρ_r.trans hrv)], by linarith [div_pos hρ_pos hvn]⟩, ?_⟩
      rw [AffineMap.lineMap_apply_module', Equiv.apply_symm_apply,
        show z = p + (ρ / ‖poly.inVec i‖) • poly.inVec i by
          rw [show z = p + (t * c) • poly.inVec i by dsimp only [z]; rw [hwc, smul_smul],
            htc_of (hpos.isSimple.inVec_ne_zero i) hc hwc], inVec_def]
      simp only [p, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    · exact (harcs ρ ⟨hρ_pos, hρ_r⟩).2 (ccwAngle u w) ⟨hgt, ccwAngle_lt_two_pi u w⟩
        ((show z = p + (ρ / ‖u‖) • (u * Complex.exp ((ccwAngle u w : ℂ) * I)) by
          rw [show z = p + t • w from rfl, polar_ray_eq hu t, div_mul_cancel₀ ρ hwn.ne']) ▸
          hz_in.1)

/-- **Local interior sector theorem (converse)**: every ray in the open CCW interior sector at
vertex `i` immediately enters `poly.interiorRegion`. -/
theorem IsPositivelyOriented.eventually_add_smul_mem_interiorRegion {poly : Polygon ℂ n}
    (hpos : poly.IsPositivelyOriented) (i : Fin n) {w : ℂ}
    (hw : InOpenCCWSector (poly.outVec i) (poly.inVec i) w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, poly i + t • w ∈ poly.interiorRegion := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw.1
  obtain ⟨r, hr, _, _, harcs⟩ := sector_arcs_inside_outside hpos i
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr hwn)] with t ht
  rw [polar_ray_eq (hpos.isSimple.outVec_ne_zero i) t]
  exact (harcs (t * ‖w‖) ⟨mul_pos ht.1 hwn, (lt_div_iff₀ hwn).mp ht.2⟩).1
    (ccwAngle (poly.outVec i) w) ⟨hw.2.1, hw.2.2⟩

/-- **Strict convexity at a lexicographically minimal vertex**:
`0 < (poly.inVec i / poly.outVec i).im`. -/
theorem IsPositivelyOriented.im_div_pos_of_lexMin {poly : Polygon ℂ n}
    (hpos : poly.IsPositivelyOriented) {i : Fin n}
    (hmin : ∀ k : Fin n, (poly i).re ≤ (poly k).re ∧
      ((poly k).re = (poly i).re → (poly i).im ≤ (poly k).im)) :
    0 < (poly.inVec i / poly.outVec i).im := by
  set u := poly.outVec i; set v := poly.inVec i
  have hu : u ≠ 0 := hpos.isSimple.outVec_ne_zero i
  have hv : v ≠ 0 := hpos.isSimple.inVec_ne_zero i
  have hnI : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
  have hangle_I : ∀ w : ℂ, w ≠ 0 → 0 ≤ w.re → (w.re = 0 → 0 ≤ w.im) →
      0 < ccwAngle (-I) w ∧ ccwAngle (-I) w ≤ π := fun w hw hre him => by
    rcases hre.eq_or_lt with hre0 | hre_pos
    · have him_pos : 0 < w.im := (him hre0.symm).lt_of_ne' fun h0 => hw (Complex.ext hre0.symm h0)
      rw [(ccwAngle_eq_pi_iff hnI).mpr ⟨w.im, him_pos,
        Complex.ext (by simp [Complex.real_smul, hre0.symm]) (by simp [Complex.real_smul])⟩]
      exact ⟨Real.pi_pos, le_rfl⟩
    · have hioo := (ccwAngle_mem_Ioo_pi_iff (-I) w).mpr
        (by rw [div_neg, div_I, neg_neg]; simpa using hre_pos)
      exact ⟨hioo.1, hioo.2.le⟩
  have hα := hangle_I u hu (sub_nonneg.mpr (hmin (finRotate n i)).1)
    (fun h0 => sub_nonneg.mpr ((hmin (finRotate n i)).2 (sub_eq_zero.mp h0)))
  have hβ := hangle_I v hv (sub_nonneg.mpr (hmin ((finRotate n).symm i)).1)
    (fun h0 => sub_nonneg.mpr ((hmin ((finRotate n).symm i)).2 (sub_eq_zero.mp h0)))
  by_contra hle; push Not at hle
  have hβ_lt_α : ccwAngle (-I) v < ccwAngle (-I) u := by_contra fun hge => by
    push Not at hge; linarith [(ccwAngle_mem_Ioo_pi_iff u v).mp
      ⟨hpos.isSimple.ccwAngle_outVec_inVec_pos i,
        by linarith [ccwAngle_add_ccwAngle hnI hv hu hge]⟩]
  have hpi2 : ccwAngle (-1) (-I) = π / 2 := by
    rw [ccwAngle_def, neg_div_neg_eq, div_one, Complex.arg_I, ite_eq_left_iff]
    intro h; linarith [Real.pi_pos]
  have h3pi2 : ccwAngle (-I) (-1) = 3 * π / 2 := by
    linarith [ccwAngle_add_symm (neg_ne_zero.mpr one_ne_zero) hnI (by linarith [Real.pi_pos])]
  have hu_neg1 : ccwAngle u (-1) = 3 * π / 2 - ccwAngle (-I) u := by
    linarith [ccwAngle_add_ccwAngle hnI (neg_ne_zero.mpr one_ne_zero) hu
      (by rw [h3pi2]; linarith [hα.2, Real.pi_pos])]
  have hvu := ccwAngle_add_ccwAngle hnI hu hv hβ_lt_α.le
  have huv := ccwAngle_add_symm hu hv (hpos.isSimple.ccwAngle_outVec_inVec_pos i).ne'
  obtain ⟨t, ht_in, ht_pos⟩ := ((hpos.eventually_add_smul_mem_interiorRegion i
      ⟨neg_ne_zero.mpr one_ne_zero, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).and
      self_mem_nhdsWithin).exists
  have hle' : (poly i).re ≤ (poly i + t • (-1 : ℂ)).re := closedConvexHull_min
      (t := {z : ℂ | (poly i).re ≤ z.re}) (fun z hz => by
        obtain ⟨j, s, hs, rfl⟩ := mem_boundary_iff.mp hz
        simp only [mem_ofPred_eq, edgePath, AffineMap.lineMap_apply_module', Complex.add_re,
          Complex.smul_re, Complex.sub_re, smul_eq_mul]
        nlinarith [hs.1, hs.2, (hmin j).1, (hmin (finRotate n j)).1])
      (convex_halfSpace_ge Complex.reLm.isLinear (poly i).re)
      (isClosed_le continuous_const Complex.continuous_re)
      (TauCeti.filledHull_subset_closedConvexHull ⟨poly i, poly.apply_mem_boundary ℝ i⟩ ht_in.1)
  simp only [Complex.add_re, Complex.smul_re, Complex.neg_re, Complex.one_re,
    smul_eq_mul, mul_neg, mul_one] at hle'
  linarith

/-- **Extreme-vertex orientation characterization**: at a lexicographically minimal vertex `i`,
`poly.IsPositivelyOriented ↔ 0 < (poly.inVec i / poly.outVec i).im`. -/
theorem IsSimple.isPositivelyOriented_iff_im_div_pos_at_lexMin [NeZero n] {poly : Polygon ℂ n}
    (h : poly.IsSimple ℝ) {i : Fin n}
    (hmin : ∀ k : Fin n, (poly i).re ≤ (poly k).re ∧
      ((poly k).re = (poly i).re → (poly i).im ≤ (poly k).im)) :
    poly.IsPositivelyOriented ↔ 0 < (poly.inVec i / poly.outVec i).im := by
  refine ⟨fun hpos => hpos.im_div_pos_of_lexMin hmin, fun him =>
    h.isPositivelyOriented_or_reverse.resolve_right fun hrev => ?_⟩
  have him_rev := hrev.im_div_pos_of_lexMin (i := -i) fun k => by
    simpa [reverse_apply] using hmin (-k)
  rw [inVec_reverse, outVec_reverse, neg_neg, ← inv_div, Complex.inv_im] at him_rev
  linarith [(div_pos_iff_of_pos_right (Complex.normSq_pos.mpr
    (div_ne_zero (h.inVec_ne_zero i) (h.outVec_ne_zero i)))).mp him_rev]

end Orientation

end Polygon
