module

public import PaperLib.NumberTheory.Modular.FordCircle
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint

import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.SpecialFunctions.Exp.Half

/-!
# Real Horocycles, Busemann Signed Distance, and Geodesic Excursion

This module develops real horoballs and horocycles in the upper half-plane `ℍ` attached to lax
real vectors `(p, q) ∈ ℝ²`, the geometric signed distance from points and sets to horocycles, the
Busemann–metric identity, exact geodesic–horocycle signed-distance formulas for vertical lines and
hyperbolic companions, and strict separation monotonicity for geodesics separating another
geodesic from the ideal center of a horocycle.

## Main declarations

- `ModularGroup.realHoroball`, `ModularGroup.closedRealHoroball`, `ModularGroup.realHorocycle`:
  open horoballs, closed horoballs, and horocycles attached to real pairs `(p, q) ∈ ℝ²`,
  generalizing `ModularGroup.fordHoroball` and `ModularGroup.inftyHoroball`
- `ModularGroup.smul_realHoroball`, `ModularGroup.smul_closedRealHoroball`,
  `ModularGroup.smul_realHorocycle`: unconditional $\mathrm{SL}_2(\mathbb{R})$ covariance
- `ModularGroup.signedDistHorocycle`: geometric point-to-horocycle signed distance defined from
  `Metric.infDist` in the Poincaré metric on `ℍ`
- `ModularGroup.signedDistHorocycle_eq_log`: the fundamental Busemann–metric identity
  `signedDistHorocycle p q τ = Real.log (Complex.normSq ((q : ℂ) * τ - p) / τ.im)` for
  `(p, q) ≠ (0, 0)`
- `ModularGroup.signedDistSetHorocycle`, `ModularGroup.verticalGeodesic`: infimal signed distance
  from a subset of `ℍ` to a horocycle, and vertical geodesics `{τ : ℍ | τ.re = x}`
- `ModularGroup.signedDistSetHorocycle_verticalGeodesic`: Springborn's vertical geodesic signed
  distance `Real.log (2 * q ^ 2 * |x - p / q|)`
- `ModularGroup.signedDistSetHorocycle_companions`,
  `ModularGroup.exp_signedDistSetHorocycle_companions`: hyperbolic companion signed-distance
  formula `Real.log (2 / Real.sinh t₀ * (Real.cosh t₀ - Real.cosh t))`
- `ModularGroup.horocycleCenter`, `ModularGroup.SeparatesGeodesicPoint`,
  `ModularGroup.signedDistSetHorocycle_lt_of_separatesGeodesicPoint`: ideal centers,
  $\mathrm{PSL}_2(\mathbb{R})$-equivariant separation of a geodesic from an ideal point, and
  strict separation monotonicity of signed distance

## References

* Boris Springborn, *The worst approximable rational numbers*, arXiv:2209.15542 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open UpperHalfPlane TauCeti.UpperHalfPlane
open scoped MatrixGroups Pointwise OnePoint

namespace ModularGroup

/-! ### Real Horoballs, Closed Real Horoballs, and Real Horocycles -/

/-- The open real horoball `{τ : ℍ | Complex.normSq ((q : ℂ) * τ - p) < τ.im}` in `ℍ` attached
to a real pair `(p, q) ∈ ℝ²`. -/
def realHoroball (p q : ℝ) : Set ℍ :=
  {τ : ℍ | Complex.normSq ((q : ℂ) * τ - p) < τ.im}

/-- Explicit set-builder formula for `ModularGroup.realHoroball`. -/
theorem realHoroball_def (p q : ℝ) :
    realHoroball p q = {τ : ℍ | Complex.normSq ((q : ℂ) * τ - p) < τ.im} := by rfl

/-- Membership characterization for `ModularGroup.realHoroball`. -/
@[simp, grind =]
theorem mem_realHoroball_iff {p q : ℝ} {τ : ℍ} :
    τ ∈ realHoroball p q ↔ Complex.normSq ((q : ℂ) * τ - p) < τ.im := Iff.rfl

/-- The closed real horoball `{τ : ℍ | Complex.normSq ((q : ℂ) * τ - p) ≤ τ.im}` in `ℍ` attached
to a real pair `(p, q) ∈ ℝ²`. -/
def closedRealHoroball (p q : ℝ) : Set ℍ :=
  {τ : ℍ | Complex.normSq ((q : ℂ) * τ - p) ≤ τ.im}

/-- Explicit set-builder formula for `ModularGroup.closedRealHoroball`. -/
theorem closedRealHoroball_def (p q : ℝ) :
    closedRealHoroball p q = {τ : ℍ | Complex.normSq ((q : ℂ) * τ - p) ≤ τ.im} := by rfl

/-- Membership characterization for `ModularGroup.closedRealHoroball`. -/
@[simp, grind =]
theorem mem_closedRealHoroball_iff {p q : ℝ} {τ : ℍ} :
    τ ∈ closedRealHoroball p q ↔ Complex.normSq ((q : ℂ) * τ - p) ≤ τ.im := Iff.rfl

/-- The real horocycle `{τ : ℍ | Complex.normSq ((q : ℂ) * τ - p) = τ.im}` in `ℍ` attached to
a real pair `(p, q) ∈ ℝ²`. -/
def realHorocycle (p q : ℝ) : Set ℍ :=
  {τ : ℍ | Complex.normSq ((q : ℂ) * τ - p) = τ.im}

/-- Explicit set-builder formula for `ModularGroup.realHorocycle`. -/
theorem realHorocycle_def (p q : ℝ) :
    realHorocycle p q = {τ : ℍ | Complex.normSq ((q : ℂ) * τ - p) = τ.im} := by rfl

/-- Membership characterization for `ModularGroup.realHorocycle`. -/
@[simp, grind =]
theorem mem_realHorocycle_iff {p q : ℝ} {τ : ℍ} :
    τ ∈ realHorocycle p q ↔ Complex.normSq ((q : ℂ) * τ - p) = τ.im := Iff.rfl

/-- Every open real horoball is contained in its closed counterpart. -/
theorem realHoroball_subset_closedRealHoroball (p q : ℝ) :
    realHoroball p q ⊆ closedRealHoroball p q :=
  fun _ h ↦ le_of_lt (mem_realHoroball_iff.mp h)

/-- Every real horocycle is contained in the corresponding closed real horoball. -/
theorem realHorocycle_subset_closedRealHoroball (p q : ℝ) :
    realHorocycle p q ⊆ closedRealHoroball p q :=
  fun _ h ↦ le_of_eq (mem_realHorocycle_iff.mp h)

/-- For integer parameters `(p, q) ∈ ℤ²`, `realHoroball (p : ℝ) (q : ℝ)` equals
`ModularGroup.fordHoroball p q`. -/
theorem realHoroball_intCast (p q : ℤ) : realHoroball (p : ℝ) (q : ℝ) = fordHoroball p q := by
  ext τ; simp [Complex.ofReal_intCast]

/-- For integer parameters `(p, q) ∈ ℤ²`, `closedRealHoroball (p : ℝ) (q : ℝ)` equals
`ModularGroup.closedFordHoroball p q`. -/
theorem closedRealHoroball_intCast (p q : ℤ) :
    closedRealHoroball (p : ℝ) (q : ℝ) = closedFordHoroball p q := by
  ext τ; simp [Complex.ofReal_intCast]

/-- For integer parameters `(p, q) ∈ ℤ²`, `realHorocycle (p : ℝ) (q : ℝ)` equals
`ModularGroup.fordHorocycle p q`. -/
theorem realHorocycle_intCast (p q : ℤ) : realHorocycle (p : ℝ) (q : ℝ) = fordHorocycle p q := by
  ext τ; simp [Complex.ofReal_intCast]

/-- At `q = 0`, `realHoroball p 0` equals the cusp horoball `inftyHoroball (p ^ 2)`. -/
@[simp]
theorem realHoroball_zero (p : ℝ) : realHoroball p 0 = inftyHoroball (p ^ 2) := by
  ext τ; simp [Complex.normSq_ofReal, sq]

/-- At `q = 0`, `closedRealHoroball p 0` equals the closed cusp horoball
`closedInftyHoroball (p ^ 2)`. -/
@[simp]
theorem closedRealHoroball_zero (p : ℝ) :
    closedRealHoroball p 0 = closedInftyHoroball (p ^ 2) := by
  ext τ; simp [Complex.normSq_ofReal, sq]

/-- At `q = 0`, `realHorocycle p 0` equals the cusp horocycle `inftyHorocycle (p ^ 2)`. -/
@[simp]
theorem realHorocycle_zero (p : ℝ) : realHorocycle p 0 = inftyHorocycle (p ^ 2) := by
  ext τ; simp [Complex.normSq_ofReal, sq, eq_comm]

private lemma normSq_neg_linearForm (p q : ℝ) (τ : ℍ) :
    Complex.normSq (((-q : ℝ) : ℂ) * τ - ((-p : ℝ) : ℂ)) =
      Complex.normSq ((q : ℂ) * τ - p) := by
  have h : (((-q : ℝ) : ℂ) * τ - ((-p : ℝ) : ℂ)) = -((q : ℂ) * τ - p) := by push_cast; ring
  rw [h, Complex.normSq_neg]

/-- Open real horoballs depend only on the lax vector `(p, q) / {±1}`:
`realHoroball (-p) (-q) = realHoroball p q`. -/
@[simp]
theorem realHoroball_neg (p q : ℝ) : realHoroball (-p) (-q) = realHoroball p q := by
  ext τ; rw [mem_realHoroball_iff, mem_realHoroball_iff, normSq_neg_linearForm]

/-- Closed real horoballs depend only on the lax vector `(p, q) / {±1}`:
`closedRealHoroball (-p) (-q) = closedRealHoroball p q`. -/
@[simp]
theorem closedRealHoroball_neg (p q : ℝ) :
    closedRealHoroball (-p) (-q) = closedRealHoroball p q := by
  ext τ; rw [mem_closedRealHoroball_iff, mem_closedRealHoroball_iff, normSq_neg_linearForm]

/-- Real horocycles depend only on the lax vector `(p, q) / {±1}`:
`realHorocycle (-p) (-q) = realHorocycle p q`. -/
@[simp]
theorem realHorocycle_neg (p q : ℝ) : realHorocycle (-p) (-q) = realHorocycle p q := by
  ext τ; rw [mem_realHorocycle_iff, mem_realHorocycle_iff, normSq_neg_linearForm]

/-- For `q ≠ 0` and any `z : ℂ`,
`Complex.normSq (z - ((p : ℂ) / q + Complex.I / (2 * (q : ℂ) ^ 2))) - (1 / (2 * q ^ 2)) ^ 2 =
(Complex.normSq ((q : ℂ) * z - p) - z.im) / q ^ 2`. -/
theorem normSq_sub_realHorocycle_center {p q : ℝ} (hq : q ≠ 0) (z : ℂ) :
    Complex.normSq (z - ((p : ℂ) / q + Complex.I / (2 * (q : ℂ) ^ 2))) - (1 / (2 * q ^ 2)) ^ 2 =
      (Complex.normSq ((q : ℂ) * z - p) - z.im) / q ^ 2 := by
  have hqC : (2 * (q : ℂ) ^ 2) = ((2 * q ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have h1 : ((p : ℂ) / q + Complex.I / (2 * (q : ℂ) ^ 2)).re = p / q := by
    rw [Complex.add_re, ← Complex.ofReal_div, Complex.ofReal_re, hqC, Complex.div_ofReal_re,
      Complex.I_re, zero_div, add_zero]
  have h2 : ((p : ℂ) / q + Complex.I / (2 * (q : ℂ) ^ 2)).im = 1 / (2 * q ^ 2) := by
    rw [Complex.add_im, ← Complex.ofReal_div, Complex.ofReal_im, zero_add, hqC,
      Complex.div_ofReal_im, Complex.I_im]
  rw [Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, h1, h2]
  field_simp; ring

/-- For `q ≠ 0` and `τ : ℍ`, `τ ∈ realHorocycle p q` if and only if `(τ : ℂ)` lies on the
Euclidean circle centered at `(p : ℂ) / q + Complex.I / (2 * (q : ℂ) ^ 2)` of radius
`1 / (2 * q ^ 2)`. -/
theorem mem_realHorocycle_iff_normSq_eq {p q : ℝ} (hq : q ≠ 0) {τ : ℍ} :
    τ ∈ realHorocycle p q ↔
      Complex.normSq ((τ : ℂ) - ((p : ℂ) / q + Complex.I / (2 * (q : ℂ) ^ 2))) =
        (1 / (2 * q ^ 2)) ^ 2 := by
  rw [mem_realHorocycle_iff, ← sub_eq_zero,
    ← sub_eq_zero (a := Complex.normSq ((τ : ℂ) - ((p : ℂ) / q + Complex.I / (2 * (q : ℂ) ^ 2)))),
    normSq_sub_realHorocycle_center hq, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hq),
    UpperHalfPlane.coe_im]

/-! ### Unconditional $\mathrm{SL}_2(\mathbb{R})$ Covariance -/

/-- For `g : SL(2, ℝ)`, `p, q : ℝ`, and `τ : ℍ`, setting `(p', q') = (g 0 0 * p + g 0 1 * q,
g 1 0 * p + g 1 1 * q)` yields `q' * (g • τ) - p' = (q * τ - p) / denom (mapGL ℝ g) τ`. -/
theorem realLinearForm_smul (g : SL(2, ℝ)) (p q : ℝ) (τ : ℍ) :
    ((g 1 0 * p + g 1 1 * q : ℝ) : ℂ) * (g • τ : ℍ) - (g 0 0 * p + g 0 1 * q : ℝ) =
      ((q : ℂ) * τ - p) / UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ := by
  have hdet : (g 0 0 : ℂ) * g 1 1 - (g 0 1 : ℂ) * g 1 0 = 1 := by
    have h := g.det_coe
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ≠ 0 :=
    UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) τ
  have hden_eq : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ =
      (g 1 0 : ℂ) * τ + g 1 1 := by
    simp [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [← hden_eq]
  field_simp [hden]
  rw [hden_eq]
  push_cast
  linear_combination ((q : ℂ) * τ - p) * hdet

private lemma im_sl2R_smul (g : SL(2, ℝ)) (τ : ℍ) :
    (g • τ).im =
      τ.im / Complex.normSq (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ) := by
  have h := UpperHalfPlane.im_smul_eq_div_normSq (Matrix.SpecialLinearGroup.mapGL ℝ g) τ
  rw [Matrix.SpecialLinearGroup.mapGL_smul] at h
  simpa [Matrix.SpecialLinearGroup.mapGL_coe_matrix] using h

/-- Exact $\mathrm{SL}_2(\mathbb{R})$ invariance of the horocycle defining ratio
`Complex.normSq ((q : ℂ) * τ - p) / τ.im`. -/
theorem normSq_realLinearForm_smul_div_im (g : SL(2, ℝ)) (p q : ℝ) (τ : ℍ) :
    Complex.normSq
        (((g 1 0 * p + g 1 1 * q : ℝ) : ℂ) * (g • τ : ℍ) - (g 0 0 * p + g 0 1 * q : ℝ)) /
      (g • τ).im =
      Complex.normSq ((q : ℂ) * τ - p) / τ.im := by
  have hden :
      Complex.normSq (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ) ≠ 0 :=
    (UpperHalfPlane.normSq_denom_pos (Matrix.SpecialLinearGroup.mapGL ℝ g) τ.im_ne_zero).ne'
  rw [realLinearForm_smul, map_div₀, im_sl2R_smul, div_div_div_cancel_right₀ hden]

private lemma inv_normSq_realLinearForm_div_im (g : SL(2, ℝ)) (p q : ℝ) (τ : ℍ) :
    Complex.normSq ((q : ℂ) * (g⁻¹ • τ : ℍ) - p) / (g⁻¹ • τ).im =
      Complex.normSq
          (((g 1 0 * p + g 1 1 * q : ℝ) : ℂ) * τ - (g 0 0 * p + g 0 1 * q : ℝ)) /
        τ.im := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.det_coe
  have h0 : g⁻¹ 0 0 * (g 0 0 * p + g 0 1 * q) + g⁻¹ 0 1 * (g 1 0 * p + g 1 1 * q) = p := by
    simp only [Matrix.SpecialLinearGroup.inv_apply_zero_zero,
      Matrix.SpecialLinearGroup.inv_apply_zero_one]
    linear_combination p * hdet
  have h1 : g⁻¹ 1 0 * (g 0 0 * p + g 0 1 * q) + g⁻¹ 1 1 * (g 1 0 * p + g 1 1 * q) = q := by
    simp only [Matrix.SpecialLinearGroup.inv_apply_one_zero,
      Matrix.SpecialLinearGroup.inv_apply_one_one]
    linear_combination q * hdet
  have hrel := normSq_realLinearForm_smul_div_im g⁻¹
    (g 0 0 * p + g 0 1 * q) (g 1 0 * p + g 1 1 * q) τ
  rwa [h0, h1] at hrel

/-- Unconditional $\mathrm{SL}_2(\mathbb{R})$ covariance of open real horoballs:
`g • realHoroball p q = realHoroball (g 0 0 * p + g 0 1 * q) (g 1 0 * p + g 1 1 * q)`. -/
theorem smul_realHoroball (g : SL(2, ℝ)) (p q : ℝ) :
    g • realHoroball p q = realHoroball (g 0 0 * p + g 0 1 * q) (g 1 0 * p + g 1 1 * q) := by
  ext τ
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_realHoroball_iff, mem_realHoroball_iff,
    ← div_lt_one (g⁻¹ • τ).im_pos, ← div_lt_one τ.im_pos, inv_normSq_realLinearForm_div_im]

/-- Unconditional $\mathrm{SL}_2(\mathbb{R})$ covariance of closed real horoballs:
`g • closedRealHoroball p q =
closedRealHoroball (g 0 0 * p + g 0 1 * q) (g 1 0 * p + g 1 1 * q)`. -/
theorem smul_closedRealHoroball (g : SL(2, ℝ)) (p q : ℝ) :
    g • closedRealHoroball p q =
      closedRealHoroball (g 0 0 * p + g 0 1 * q) (g 1 0 * p + g 1 1 * q) := by
  ext τ
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_closedRealHoroball_iff, mem_closedRealHoroball_iff,
    ← div_le_one (g⁻¹ • τ).im_pos, ← div_le_one τ.im_pos, inv_normSq_realLinearForm_div_im]

/-- Unconditional $\mathrm{SL}_2(\mathbb{R})$ covariance of real horocycles:
`g • realHorocycle p q = realHorocycle (g 0 0 * p + g 0 1 * q) (g 1 0 * p + g 1 1 * q)`. -/
theorem smul_realHorocycle (g : SL(2, ℝ)) (p q : ℝ) :
    g • realHorocycle p q =
      realHorocycle (g 0 0 * p + g 0 1 * q) (g 1 0 * p + g 1 1 * q) := by
  ext τ
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_realHorocycle_iff, mem_realHorocycle_iff,
    ← div_eq_one_iff_eq (g⁻¹ • τ).im_ne_zero, ← div_eq_one_iff_eq τ.im_ne_zero,
    inv_normSq_realLinearForm_div_im]

/-- Every nonzero pair `(p, q) ≠ (0, 0)` in `ℝ²` appears as the first column of some matrix
`g : SL(2, ℝ)`. -/
theorem exists_sl2R_apply_one_zero {p q : ℝ} (hpq : (p, q) ≠ (0, 0)) :
    ∃ g : SL(2, ℝ), g 0 0 = p ∧ g 1 0 = q := by
  have hd : p ^ 2 + q ^ 2 ≠ 0 := fun h ↦ hpq <| Prod.ext
    (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg q]) (sq_nonneg p)))
    (sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg p]) (sq_nonneg q)))
  refine ⟨⟨Matrix.of ![![p, -q / (p ^ 2 + q ^ 2)], ![q, p / (p ^ 2 + q ^ 2)]], ?_⟩, rfl, rfl⟩
  rw [Matrix.det_fin_two_of]; field_simp; ring

/-- Every $\mathrm{SL}_2(\mathbb{R})$-translate of `inftyHoroball 1` equals
`realHoroball (g 0 0) (g 1 0)`. -/
theorem smul_inftyHoroball_one_eq_realHoroball (g : SL(2, ℝ)) :
    g • inftyHoroball 1 = realHoroball (g 0 0) (g 1 0) := by
  rw [← show realHoroball 1 0 = inftyHoroball 1 by simp, smul_realHoroball]; simp

/-- Every $\mathrm{SL}_2(\mathbb{R})$-translate of `inftyHorocycle 1` equals
`realHorocycle (g 0 0) (g 1 0)`. -/
theorem smul_inftyHorocycle_one_eq_realHorocycle (g : SL(2, ℝ)) :
    g • inftyHorocycle 1 = realHorocycle (g 0 0) (g 1 0) := by
  rw [← show realHorocycle 1 0 = inftyHorocycle 1 by simp, smul_realHorocycle]; simp

/-- Every real horocycle attached to a nonzero pair `(p, q) ≠ (0, 0)` is nonempty. -/
theorem realHorocycle_nonempty {p q : ℝ} (hpq : (p, q) ≠ (0, 0)) :
    (realHorocycle p q).Nonempty := by
  obtain ⟨g, rfl, rfl⟩ := exists_sl2R_apply_one_zero hpq
  rw [← smul_inftyHorocycle_one_eq_realHorocycle g]
  exact ⟨g • UpperHalfPlane.I, Set.smul_mem_smul_set (by simp)⟩

/-- Every open real horoball attached to a nonzero pair `(p, q) ≠ (0, 0)` is nonempty. -/
theorem realHoroball_nonempty {p q : ℝ} (hpq : (p, q) ≠ (0, 0)) :
    (realHoroball p q).Nonempty := by
  obtain ⟨g, rfl, rfl⟩ := exists_sl2R_apply_one_zero hpq
  rw [← smul_inftyHoroball_one_eq_realHoroball g]
  exact ⟨g • UpperHalfPlane.mk ⟨0, 2⟩ two_pos, Set.smul_mem_smul_set (by simp)⟩

/-! ### Geometric Signed Distance and the Busemann–Metric Identity -/

section SignedDist

attribute [local instance 10] Classical.propDecidable

/-- The geometric signed distance from `τ : ℍ` to the real horocycle `realHorocycle p q`,
defined directly from the Poincaré metric distance via `Metric.infDist` and signed negatively on
the open horoball `realHoroball p q`. -/
noncomputable def signedDistHorocycle (p q : ℝ) (τ : ℍ) : ℝ :=
  if τ ∈ realHoroball p q then -Metric.infDist τ (realHorocycle p q)
  else Metric.infDist τ (realHorocycle p q)

/-- Explicit defining formula for `ModularGroup.signedDistHorocycle`. -/
theorem signedDistHorocycle_def (p q : ℝ) (τ : ℍ) :
    signedDistHorocycle p q τ =
      if τ ∈ realHoroball p q then -Metric.infDist τ (realHorocycle p q)
      else Metric.infDist τ (realHorocycle p q) := by rfl

/-- Inside the open horoball `realHoroball p q`, `signedDistHorocycle p q τ` equals
`-Metric.infDist τ (realHorocycle p q)`. -/
theorem signedDistHorocycle_of_mem_realHoroball {p q : ℝ} {τ : ℍ} (hτ : τ ∈ realHoroball p q) :
    signedDistHorocycle p q τ = -Metric.infDist τ (realHorocycle p q) := by
  simp [signedDistHorocycle_def, hτ]

/-- Outside the open horoball `realHoroball p q`, `signedDistHorocycle p q τ` equals
`Metric.infDist τ (realHorocycle p q)`. -/
theorem signedDistHorocycle_of_notMem_realHoroball {p q : ℝ} {τ : ℍ}
    (hτ : τ ∉ realHoroball p q) :
    signedDistHorocycle p q τ = Metric.infDist τ (realHorocycle p q) := by
  simp [signedDistHorocycle_def, hτ]

/-- Negating `(p, q)` leaves `signedDistHorocycle` unchanged. -/
@[simp]
theorem signedDistHorocycle_neg (p q : ℝ) (τ : ℍ) :
    signedDistHorocycle (-p) (-q) τ = signedDistHorocycle p q τ := by
  simp [signedDistHorocycle_def]

/-- Unconditional $\mathrm{SL}_2(\mathbb{R})$ covariance of `signedDistHorocycle`:
`signedDistHorocycle (g 0 0 * p + g 0 1 * q) (g 1 0 * p + g 1 1 * q) (g • τ) =
signedDistHorocycle p q τ`. -/
theorem signedDistHorocycle_smul (g : SL(2, ℝ)) (p q : ℝ) (τ : ℍ) :
    signedDistHorocycle (g 0 0 * p + g 0 1 * q) (g 1 0 * p + g 1 1 * q) (g • τ) =
      signedDistHorocycle p q τ := by
  rw [signedDistHorocycle_def, signedDistHorocycle_def, ← smul_realHoroball g p q,
    ← smul_realHorocycle g p q]
  simp only [Set.smul_mem_smul_set_iff]
  have him :
      Metric.infDist (g • τ) (g • realHorocycle p q) = Metric.infDist τ (realHorocycle p q) :=
    Metric.infDist_image (isometry_smul ℍ g)
  rw [him]

/-- The absolute value of `signedDistHorocycle p q τ` equals the Poincaré metric distance
`Metric.infDist τ (realHorocycle p q)`. -/
theorem abs_signedDistHorocycle_eq_infDist (p q : ℝ) (τ : ℍ) :
    |signedDistHorocycle p q τ| = Metric.infDist τ (realHorocycle p q) := by
  rw [signedDistHorocycle_def]; split_ifs <;> simp [abs_of_nonneg Metric.infDist_nonneg]

end SignedDist

/-- The Poincaré metric distance from `τ : ℍ` to the standard height-`1` horocycle
`realHorocycle 1 0` is `|Real.log τ.im|`. -/
theorem infDist_realHorocycle_one_zero (τ : ℍ) :
    Metric.infDist τ (realHorocycle 1 0) = |Real.log τ.im| := by
  let w₀ : ℍ := UpperHalfPlane.mk ⟨τ.re, 1⟩ one_pos
  have hw₀ : w₀ ∈ realHorocycle 1 0 := by simp [w₀]
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem hw₀).trans_eq ?_
    rw [UpperHalfPlane.dist_of_re_eq (by simp [w₀] : τ.re = w₀.re), Real.dist_eq]
    simp [w₀]
  · refine (Metric.le_infDist ⟨w₀, hw₀⟩).mpr fun w hw ↦ ?_
    have hw1 : w.im = 1 := by simpa using hw
    simpa [Real.dist_eq, hw1] using UpperHalfPlane.dist_log_im_le τ w

/-- At `(p, q) = (1, 0)`, `signedDistHorocycle 1 0 τ = Real.log (1 / τ.im)`. -/
theorem signedDistHorocycle_one_zero (τ : ℍ) :
    signedDistHorocycle 1 0 τ = Real.log (1 / τ.im) := by
  rw [Real.log_div one_ne_zero τ.im_ne_zero, Real.log_one, zero_sub]
  by_cases hτ : τ ∈ realHoroball 1 0
  · rw [signedDistHorocycle_of_mem_realHoroball hτ, infDist_realHorocycle_one_zero,
      abs_of_pos (Real.log_pos (by simpa using hτ))]
  · rw [signedDistHorocycle_of_notMem_realHoroball hτ, infDist_realHorocycle_one_zero,
      abs_of_nonpos (Real.log_nonpos τ.im_pos.le (by simpa using hτ))]

/-- **Fundamental Busemann–Metric Identity.** For every nonzero real pair `(p, q) ≠ (0, 0)` and
every `τ : ℍ`, `signedDistHorocycle p q τ = Real.log (Complex.normSq ((q : ℂ) * τ - p) / τ.im)`. -/
theorem signedDistHorocycle_eq_log {p q : ℝ} (hpq : (p, q) ≠ (0, 0)) (τ : ℍ) :
    signedDistHorocycle p q τ = Real.log (Complex.normSq ((q : ℂ) * τ - p) / τ.im) := by
  obtain ⟨g, hp, hq⟩ := exists_sl2R_apply_one_zero hpq
  have hsmul := signedDistHorocycle_smul g 1 0 (g⁻¹ • τ)
  have hnorm := normSq_realLinearForm_smul_div_im g 1 0 (g⁻¹ • τ)
  simp only [mul_one, mul_zero, add_zero, hp, hq, smul_inv_smul] at hsmul hnorm
  rw [hsmul, signedDistHorocycle_one_zero]
  exact congrArg Real.log (by simpa [Complex.normSq_neg] using hnorm.symm)

private lemma normSq_linearForm_div_im_pos {p q : ℝ} (hpq : (p, q) ≠ (0, 0)) (τ : ℍ) :
    0 < Complex.normSq ((q : ℂ) * τ - p) / τ.im := by
  refine div_pos (Complex.normSq_pos.mpr fun h ↦ hpq ?_) τ.im_pos
  have h0 : (q : ℂ) * τ + ((-p : ℝ) : ℂ) = 0 := by push_cast; linear_combination h
  rw [UpperHalfPlane.ofReal_mul_add_eq_zero_iff] at h0
  exact Prod.ext (neg_eq_zero.mp h0.2) h0.1

/-- For `(p, q) ≠ (0, 0)`, `signedDistHorocycle p q τ < 0 ↔ τ ∈ realHoroball p q`. -/
theorem signedDistHorocycle_lt_zero_iff {p q : ℝ} (hpq : (p, q) ≠ (0, 0)) (τ : ℍ) :
    signedDistHorocycle p q τ < 0 ↔ τ ∈ realHoroball p q := by
  rw [signedDistHorocycle_eq_log hpq, mem_realHoroball_iff,
    Real.log_neg_iff (normSq_linearForm_div_im_pos hpq τ), div_lt_one τ.im_pos]

/-- For `(p, q) ≠ (0, 0)`, `signedDistHorocycle p q τ ≤ 0 ↔ τ ∈ closedRealHoroball p q`. -/
theorem signedDistHorocycle_le_zero_iff {p q : ℝ} (hpq : (p, q) ≠ (0, 0)) (τ : ℍ) :
    signedDistHorocycle p q τ ≤ 0 ↔ τ ∈ closedRealHoroball p q := by
  rw [signedDistHorocycle_eq_log hpq, mem_closedRealHoroball_iff,
    Real.log_nonpos_iff (normSq_linearForm_div_im_pos hpq τ).le, div_le_one τ.im_pos]

/-- For `(p, q) ≠ (0, 0)`, `signedDistHorocycle p q τ = 0 ↔ τ ∈ realHorocycle p q`. -/
theorem signedDistHorocycle_eq_zero_iff {p q : ℝ} (hpq : (p, q) ≠ (0, 0)) (τ : ℍ) :
    signedDistHorocycle p q τ = 0 ↔ τ ∈ realHorocycle p q := by
  rw [le_antisymm_iff, signedDistHorocycle_le_zero_iff hpq, ← not_lt,
    signedDistHorocycle_lt_zero_iff hpq, mem_closedRealHoroball_iff, mem_realHoroball_iff,
    mem_realHorocycle_iff, not_lt, le_antisymm_iff]

/-! ### Signed Distance Between a Geodesic and a Horocycle -/

/-- The infimal signed distance from a subset `S ⊆ ℍ` to the real horocycle `realHorocycle p q`. -/
noncomputable def signedDistSetHorocycle (S : Set ℍ) (p q : ℝ) : ℝ :=
  sInf (signedDistHorocycle p q '' S)

/-- Explicit defining formula for `ModularGroup.signedDistSetHorocycle`. -/
theorem signedDistSetHorocycle_def (S : Set ℍ) (p q : ℝ) :
    signedDistSetHorocycle S p q = sInf (signedDistHorocycle p q '' S) := by rfl

/-- Negating `(p, q)` leaves `signedDistSetHorocycle` unchanged. -/
@[simp]
theorem signedDistSetHorocycle_neg (S : Set ℍ) (p q : ℝ) :
    signedDistSetHorocycle S (-p) (-q) = signedDistSetHorocycle S p q := by
  simp [signedDistSetHorocycle]

/-- The image of `g • S` under the translated `signedDistHorocycle` equals the image of `S` under
`signedDistHorocycle p q`. -/
theorem image_signedDistHorocycle_smul (g : SL(2, ℝ)) (p q : ℝ) (S : Set ℍ) :
    signedDistHorocycle (g 0 0 * p + g 0 1 * q) (g 1 0 * p + g 1 1 * q) '' (g • S) =
      signedDistHorocycle p q '' S := by
  ext y; constructor
  · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩; exact ⟨τ, hτ, (signedDistHorocycle_smul g p q τ).symm⟩
  · rintro ⟨τ, hτ, rfl⟩; exact ⟨g • τ, Set.smul_mem_smul_set hτ, signedDistHorocycle_smul g p q τ⟩

/-- $\mathrm{SL}_2(\mathbb{R})$ covariance of `signedDistSetHorocycle`. -/
theorem signedDistSetHorocycle_smul (g : SL(2, ℝ)) (p q : ℝ) (S : Set ℍ) :
    signedDistSetHorocycle (g • S) (g 0 0 * p + g 0 1 * q) (g 1 0 * p + g 1 1 * q) =
      signedDistSetHorocycle S p q := by
  rw [signedDistSetHorocycle_def, signedDistSetHorocycle_def, image_signedDistHorocycle_smul]

/-- $\mathrm{SL}_2(\mathbb{R})$ covariance of `signedDistSetHorocycle` along geodesic lines. -/
theorem signedDistSetHorocycle_geodesicLine_smul (g : SL(2, ℝ)) (k : PSL(2, ℝ)) (p q : ℝ) :
    signedDistSetHorocycle (Set.range (geodesicLine ((g : PSL(2, ℝ)) * k)))
        (g 0 0 * p + g 0 1 * q) (g 1 0 * p + g 1 1 * q) =
      signedDistSetHorocycle (Set.range (geodesicLine k)) p q := by
  rw [← smul_range_geodesicLine, Matrix.SpecialLinearGroup.pslMk_smul_set,
    signedDistSetHorocycle_smul]

/-- The vertical geodesic `{τ : ℍ | τ.re = x}` in `ℍ` with real part `x : ℝ`. -/
def verticalGeodesic (x : ℝ) : Set ℍ := {τ : ℍ | τ.re = x}

/-- Explicit set-builder formula for `ModularGroup.verticalGeodesic`. -/
theorem verticalGeodesic_def (x : ℝ) : verticalGeodesic x = {τ : ℍ | τ.re = x} := by rfl

/-- Membership characterization for `ModularGroup.verticalGeodesic`. -/
@[simp, grind =]
theorem mem_verticalGeodesic_iff {x : ℝ} {τ : ℍ} : τ ∈ verticalGeodesic x ↔ τ.re = x := Iff.rfl

/-- Every vertical geodesic `verticalGeodesic x` is nonempty. -/
theorem verticalGeodesic_nonempty (x : ℝ) : (verticalGeodesic x).Nonempty :=
  ⟨UpperHalfPlane.mk ⟨x, 1⟩ one_pos, rfl⟩

/-- The vertical geodesic `verticalGeodesic x` is the image of `geodesicLine (upperRightHom x)`. -/
theorem verticalGeodesic_eq_range_geodesicLine (x : ℝ) :
    verticalGeodesic x =
      Set.range (geodesicLine (Matrix.ProjectiveSpecialLinearGroup.upperRightHom x)) := by
  rw [← mul_one (Matrix.ProjectiveSpecialLinearGroup.upperRightHom x), ← smul_range_geodesicLine,
    range_geodesicLine_one]
  ext τ
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_verticalGeodesic_iff, Set.mem_ofPred_eq,
    ← AddChar.map_neg_eq_inv, TauCeti.UpperHalfPlane.upperRightHom_smul, vadd_re,
    neg_add_eq_sub, sub_eq_zero, eq_comm]

/-- **Vertical Geodesic Signed Distance (Minimum Attainment).** For `x, p, q : ℝ` with `q ≠ 0`
and `p / q ≠ x`, the signed distance `signedDistHorocycle p q` attains its minimum on
`verticalGeodesic x` at height `|x - p / q|`, with value `Real.log (2 * q ^ 2 * |x - p / q|)`. -/
theorem isLeast_signedDistHorocycle_verticalGeodesic {x p q : ℝ} (hq : q ≠ 0) (hne : p / q ≠ x) :
    IsLeast (signedDistHorocycle p q '' verticalGeodesic x)
      (Real.log (2 * q ^ 2 * |x - p / q|)) := by
  have hpq : (p, q) ≠ (0, 0) := fun h ↦ hq (congrArg Prod.snd h)
  have hdx : 0 < |x - p / q| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hpos : 0 < 2 * q ^ 2 * |x - p / q| := by positivity
  have hcalc (τ : ℍ) (hx : τ.re = x) :
      Complex.normSq ((q : ℂ) * τ - p) / τ.im - 2 * q ^ 2 * |x - p / q| =
        q ^ 2 * (τ.im - |x - p / q|) ^ 2 / τ.im := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hx,
      zero_mul, sub_zero, add_zero]
    have hsq : (q * x - p) ^ 2 = q ^ 2 * |x - p / q| ^ 2 := by
      rw [sq_abs, show x - p / q = (q * x - p) / q by field_simp, div_pow]; field_simp
    have hsub : (q * x - p) * (q * x - p) = (q * x - p) ^ 2 := by ring
    rw [hsub, hsq]; field_simp [τ.im_ne_zero]; ring
  refine ⟨⟨UpperHalfPlane.mk ⟨x, |x - p / q|⟩ hdx, rfl, ?_⟩, ?_⟩
  · rw [signedDistHorocycle_eq_log hpq]
    have h0 := hcalc (UpperHalfPlane.mk ⟨x, |x - p / q|⟩ hdx) rfl
    simp only [UpperHalfPlane.mk_im, sub_self, zero_pow two_ne_zero, mul_zero, zero_div,
      sub_eq_zero] at h0
    exact congrArg Real.log h0
  · rintro _ ⟨τ, hτ, rfl⟩
    rw [signedDistHorocycle_eq_log hpq]
    refine Real.log_le_log hpos ?_
    have h0 : 0 ≤ q ^ 2 * (τ.im - |x - p / q|) ^ 2 / τ.im := by positivity
    linarith [hcalc τ hτ]

/-- **Vertical Geodesic Signed Distance.** For `x, p, q : ℝ` with `q ≠ 0` and `p / q ≠ x`,
`signedDistSetHorocycle (verticalGeodesic x) p q = Real.log (2 * q ^ 2 * |x - p / q|)`. -/
theorem signedDistSetHorocycle_verticalGeodesic {x p q : ℝ} (hq : q ≠ 0) (hne : p / q ≠ x) :
    signedDistSetHorocycle (verticalGeodesic x) p q = Real.log (2 * q ^ 2 * |x - p / q|) :=
  (isLeast_signedDistHorocycle_verticalGeodesic hq hne).csInf_eq

private lemma isLeast_signedDistHorocycle_one_zero_semicircle {g : PSL(2, ℝ)} {a₀ a₁ : ℝ}
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = a₀) (h₁ : g • (∞ : OnePoint ℝ) = a₁) (hne : a₀ ≠ a₁) :
    IsLeast (signedDistHorocycle 1 0 '' Set.range (geodesicLine g))
      (-Real.log (|a₁ - a₀| / 2)) := by
  let m : ℝ := (a₀ + a₁) / 2
  let r : ℝ := |a₁ - a₀| / 2
  have hr : 0 < r := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) two_pos
  have hr_sq : r ^ 2 = ((a₁ - a₀) / 2) ^ 2 := by simp only [r, div_pow, sq_abs]
  obtain ⟨κ, hκ, hsf⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty h₀ h₁
  have hmem_iff (z : ℍ) :
      z ∈ Set.range (geodesicLine g) ↔ Complex.normSq ((z : ℂ) - m) = r ^ 2 := by
    rw [mem_range_geodesicLine_iff_sideForm_eq_zero, hsf, ← hr_sq, mul_eq_zero, mul_eq_zero,
      sub_eq_zero]
    simp only [m, hκ.ne', hne.symm, false_or]
    rw [sub_eq_zero, eq_comm]
  refine ⟨⟨UpperHalfPlane.mk ⟨m, r⟩ hr, (hmem_iff _).mpr ?_, ?_⟩, ?_⟩
  · simp [Complex.normSq_apply, sq]
  · rw [signedDistHorocycle_one_zero, Real.log_div one_ne_zero (by simp [hr.ne']), Real.log_one,
      zero_sub]
    rfl
  · rintro _ ⟨z, hz, rfl⟩
    have hnorm := (hmem_iff z).mp hz
    have him_sq : z.im ^ 2 ≤ r ^ 2 := by
      rw [Complex.normSq_apply] at hnorm
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sub_zero] at hnorm
      nlinarith [sq_nonneg (z.re - m)]
    have him_le : z.im ≤ r := by nlinarith [z.im_pos, hr]
    rw [signedDistHorocycle_one_zero, Real.log_div one_ne_zero z.im_ne_zero, Real.log_one, zero_sub,
      neg_le_neg_iff]
    exact Real.log_le_log z.im_pos him_le

private lemma isLeast_signedDistHorocycle_companions_ordered {t₀ t : ℝ} (ht₀ : 0 < t₀)
    (ht : t ∈ Set.Ioo (-t₀) t₀) {g : PSL(2, ℝ)}
    (h₀ : g • ((0 : ℝ) : OnePoint ℝ) = Real.exp (-t₀))
    (h₁ : g • (∞ : OnePoint ℝ) = Real.exp t₀) :
    IsLeast
      (signedDistHorocycle (Real.exp (t / 2)) (Real.exp (-t / 2)) '' Set.range (geodesicLine g))
      (Real.log (2 / Real.sinh t₀ * (Real.cosh t₀ - Real.cosh t))) := by
  have hsinh : 0 < Real.sinh t₀ := Real.sinh_pos_iff.mpr ht₀
  let s : ℝ := Real.sqrt (2 * Real.sinh t₀)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * Real.sinh t₀ := Real.sq_sqrt (by positivity)
  have hexp_diff : Real.exp t₀ - Real.exp (-t₀) = 2 * Real.sinh t₀ := by rw [Real.sinh_eq]; ring
  let M : SL(2, ℝ) :=
    ⟨Matrix.of ![![1 / s, -Real.exp (-t₀) / s], ![-1 / s, Real.exp t₀ / s]], by
      rw [Matrix.det_fin_two_of]
      have h : (1 / s) * (Real.exp t₀ / s) - (-Real.exp (-t₀) / s) * (-1 / s) =
          (Real.exp t₀ - Real.exp (-t₀)) / s ^ 2 := by ring
      rw [h, hexp_diff, hs_sq, div_self (by positivity)]⟩
  have hM0 : (M : PSL(2, ℝ)) • (Real.exp (-t₀) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
    rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    have hden : (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.exp (-t₀) +
        (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 := by
      have h : -1 / s * Real.exp (-t₀) + Real.exp t₀ / s =
          (Real.exp t₀ - Real.exp (-t₀)) / s := by ring
      simpa [M, h, hexp_diff] using div_ne_zero (by positivity) hs_pos.ne'
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, hden, ↓reduceIte,
      OnePoint.coe_eq_coe]
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
  have hM1 : (M : PSL(2, ℝ)) • (Real.exp t₀ : OnePoint ℝ) = ∞ := by
    rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_infty_iff]
    change M 1 0 * Real.exp t₀ + M 1 1 = 0
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  obtain ⟨r, hr⟩ := exists_eq_dilation_of_smul_zero_of_smul_infty
    (k := (M : PSL(2, ℝ)) * g) (by rw [mul_smul, h₀, hM0]) (by rw [mul_smul, h₁, hM1])
  have hM_range : M • Set.range (geodesicLine g) = verticalGeodesic 0 := by
    rw [← Matrix.SpecialLinearGroup.pslMk_smul_set, smul_range_geodesicLine, hr,
      ← one_mul (↑(Matrix.SpecialLinearGroup.dilation r) : PSL(2, ℝ)),
      range_geodesicLine_mul_dilation, verticalGeodesic_eq_range_geodesicLine,
      AddChar.map_zero_eq_one]
  let p' : ℝ := M 0 0 * Real.exp (t / 2) + M 0 1 * Real.exp (-t / 2)
  let q' : ℝ := M 1 0 * Real.exp (t / 2) + M 1 1 * Real.exp (-t / 2)
  have hp'_eq : p' = (Real.exp (t / 2) - Real.exp (-t₀ - t / 2)) / s := by
    have hsum : Real.exp (-t₀) * Real.exp (-t / 2) = Real.exp (-t₀ - t / 2) := by
      rw [← Real.exp_add]; ring_nf
    simp only [p', M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -(hsum / s)
  have hq'_eq : q' = (Real.exp (t₀ - t / 2) - Real.exp (t / 2)) / s := by
    have hsum : Real.exp t₀ * Real.exp (-t / 2) = Real.exp (t₀ - t / 2) := by
      rw [← Real.exp_add]; ring_nf
    simp only [q', M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hsum / s
  have hp'_pos : 0 < p' :=
    hp'_eq ▸ div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [ht.1]))) hs_pos
  have hq'_pos : 0 < q' :=
    hq'_eq ▸ div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [ht.2]))) hs_pos
  have hval : 2 * q' ^ 2 * |0 - p' / q'| = 2 / Real.sinh t₀ * (Real.cosh t₀ - Real.cosh t) := by
    rw [zero_sub, abs_neg, abs_of_pos (div_pos hp'_pos hq'_pos),
      show 2 * q' ^ 2 * (p' / q') = 2 * (p' * q') by field_simp [hq'_pos.ne'], hp'_eq, hq'_eq]
    have h1 : (Real.exp (t / 2) - Real.exp (-t₀ - t / 2)) *
        (Real.exp (t₀ - t / 2) - Real.exp (t / 2)) =
        2 * (Real.cosh t₀ - Real.cosh t) := by
      rw [mul_sub, sub_mul, sub_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add, show t / 2 + (t₀ - t / 2) = t₀ by ring, show t / 2 + t / 2 = t by ring,
        show (-t₀ - t / 2) + (t₀ - t / 2) = -t by ring, show (-t₀ - t / 2) + t / 2 = -t₀ by ring,
        Real.cosh_eq, Real.cosh_eq]
      ring
    calc 2 * ((Real.exp (t / 2) - Real.exp (-t₀ - t / 2)) / s *
          ((Real.exp (t₀ - t / 2) - Real.exp (t / 2)) / s))
        = 2 * ((Real.exp (t / 2) - Real.exp (-t₀ - t / 2)) *
            (Real.exp (t₀ - t / 2) - Real.exp (t / 2))) / s ^ 2 := by ring
      _ = 2 / Real.sinh t₀ * (Real.cosh t₀ - Real.cosh t) := by
        rw [h1, hs_sq]; field_simp [hsinh.ne']
  have his := isLeast_signedDistHorocycle_verticalGeodesic (x := 0) hq'_pos.ne'
    (div_ne_zero hp'_pos.ne' hq'_pos.ne')
  rwa [← hM_range, image_signedDistHorocycle_smul, hval] at his

/-- **Hyperbolic Companion Signed Distance (Minimum Attainment).** For `0 < t₀`,
`t ∈ Set.Ioo (-t₀) t₀`, and any geodesic line `g : PSL(2, ℝ)` with ideal endpoints
`{Real.exp (-t₀), Real.exp t₀}` (in either orientation), the signed distance
`signedDistHorocycle (Real.exp (t / 2)) (Real.exp (-t / 2))` attains its minimum on
`Set.range (geodesicLine g)`, with value
`Real.log (2 / Real.sinh t₀ * (Real.cosh t₀ - Real.cosh t))`. -/
theorem isLeast_signedDistHorocycle_companions {t₀ t : ℝ} (ht₀ : 0 < t₀)
    (ht : t ∈ Set.Ioo (-t₀) t₀) {g : PSL(2, ℝ)}
    (hg : (g • ((0 : ℝ) : OnePoint ℝ) = Real.exp (-t₀) ∧ g • (∞ : OnePoint ℝ) = Real.exp t₀) ∨
      (g • ((0 : ℝ) : OnePoint ℝ) = Real.exp t₀ ∧ g • (∞ : OnePoint ℝ) = Real.exp (-t₀))) :
    IsLeast
      (signedDistHorocycle (Real.exp (t / 2)) (Real.exp (-t / 2)) '' Set.range (geodesicLine g))
      (Real.log (2 / Real.sinh t₀ * (Real.cosh t₀ - Real.cosh t))) := by
  rcases hg with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · exact isLeast_signedDistHorocycle_companions_ordered ht₀ ht h₀ h₁
  · rw [← range_geodesicLine_mul_pslS g]
    exact isLeast_signedDistHorocycle_companions_ordered ht₀ ht
      (by rw [mul_smul, pslS_smul_zero, h₁]) (by rw [mul_smul, pslS_smul_infty, h₀])

/-- **Hyperbolic Companion Signed Distance Formula.** Under the hypotheses of
`isLeast_signedDistHorocycle_companions`,
`signedDistSetHorocycle (Set.range (geodesicLine g)) (Real.exp (t / 2)) (Real.exp (-t / 2)) =
Real.log (2 / Real.sinh t₀ * (Real.cosh t₀ - Real.cosh t))`. -/
theorem signedDistSetHorocycle_companions {t₀ t : ℝ} (ht₀ : 0 < t₀)
    (ht : t ∈ Set.Ioo (-t₀) t₀) {g : PSL(2, ℝ)}
    (hg : (g • ((0 : ℝ) : OnePoint ℝ) = Real.exp (-t₀) ∧ g • (∞ : OnePoint ℝ) = Real.exp t₀) ∨
      (g • ((0 : ℝ) : OnePoint ℝ) = Real.exp t₀ ∧ g • (∞ : OnePoint ℝ) = Real.exp (-t₀))) :
    signedDistSetHorocycle (Set.range (geodesicLine g)) (Real.exp (t / 2)) (Real.exp (-t / 2)) =
      Real.log (2 / Real.sinh t₀ * (Real.cosh t₀ - Real.cosh t)) :=
  (isLeast_signedDistHorocycle_companions ht₀ ht hg).csInf_eq

/-- **Exponential Companion Signed Distance Formula.** Under the hypotheses of
`isLeast_signedDistHorocycle_companions`,
`Real.exp (signedDistSetHorocycle (Set.range (geodesicLine g)) (Real.exp (t / 2))
(Real.exp (-t / 2))) = 2 / Real.sinh t₀ * (Real.cosh t₀ - Real.cosh t)`. -/
theorem exp_signedDistSetHorocycle_companions {t₀ t : ℝ} (ht₀ : 0 < t₀)
    (ht : t ∈ Set.Ioo (-t₀) t₀) {g : PSL(2, ℝ)}
    (hg : (g • ((0 : ℝ) : OnePoint ℝ) = Real.exp (-t₀) ∧ g • (∞ : OnePoint ℝ) = Real.exp t₀) ∨
      (g • ((0 : ℝ) : OnePoint ℝ) = Real.exp t₀ ∧ g • (∞ : OnePoint ℝ) = Real.exp (-t₀))) :
    Real.exp
        (signedDistSetHorocycle (Set.range (geodesicLine g)) (Real.exp (t / 2))
          (Real.exp (-t / 2))) =
      2 / Real.sinh t₀ * (Real.cosh t₀ - Real.cosh t) := by
  have hpos : 0 < 2 / Real.sinh t₀ * (Real.cosh t₀ - Real.cosh t) :=
    mul_pos (div_pos two_pos (Real.sinh_pos_iff.mpr ht₀))
      (sub_pos.mpr (Real.cosh_lt_cosh.mpr (by rw [abs_of_pos ht₀]; exact abs_lt.mpr ht)))
  rw [signedDistSetHorocycle_companions ht₀ ht hg, Real.exp_log hpos]

/-! ### Ideal Centers, Separation, and Strict Separation Monotonicity -/

/-- The ideal basepoint `horocycleCenter p q ∈ OnePoint ℝ` of the horocycle `realHorocycle p q`,
equal to `∞` when `q = 0` and `(p / q : ℝ)` when `q ≠ 0`. -/
noncomputable def horocycleCenter (p q : ℝ) : OnePoint ℝ :=
  if q = 0 then ∞ else ((p / q : ℝ) : OnePoint ℝ)

/-- Explicit defining formula for `ModularGroup.horocycleCenter`. -/
theorem horocycleCenter_def (p q : ℝ) :
    horocycleCenter p q = if q = 0 then ∞ else ((p / q : ℝ) : OnePoint ℝ) := by rfl

/-- At `q = 0`, `horocycleCenter p 0 = ∞`. -/
@[simp]
theorem horocycleCenter_zero (p : ℝ) : horocycleCenter p 0 = ∞ := by simp [horocycleCenter_def]

/-- When `q ≠ 0`, `horocycleCenter p q = ((p / q : ℝ) : OnePoint ℝ)`. -/
theorem horocycleCenter_of_ne_zero {p q : ℝ} (hq : q ≠ 0) :
    horocycleCenter p q = ((p / q : ℝ) : OnePoint ℝ) := by simp [horocycleCenter_def, hq]

/-- Negating `(p, q)` leaves `horocycleCenter` unchanged. -/
@[simp]
theorem horocycleCenter_neg (p q : ℝ) : horocycleCenter (-p) (-q) = horocycleCenter p q := by
  by_cases hq : q = 0 <;> simp [horocycleCenter_def, hq, neg_div_neg_eq]

/-- $\mathrm{SL}_2(\mathbb{R})$ equivariance of `horocycleCenter`: for `(p, q) ≠ (0, 0)` and
`g : SL(2, ℝ)`, `(g : PSL(2, ℝ)) • horocycleCenter p q =
horocycleCenter (g 0 0 * p + g 0 1 * q) (g 1 0 * p + g 1 1 * q)`. -/
theorem smul_horocycleCenter (g : SL(2, ℝ)) {p q : ℝ} (hpq : (p, q) ≠ (0, 0)) :
    (g : PSL(2, ℝ)) • horocycleCenter p q =
      horocycleCenter (g 0 0 * p + g 0 1 * q) (g 1 0 * p + g 1 1 * q) := by
  by_cases hq : q = 0
  · have hp : p ≠ 0 := fun h ↦ hpq (Prod.ext h hq)
    subst hq
    rw [horocycleCenter_zero, OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, mul_zero, add_zero]
    by_cases hg : g 1 0 = 0
    · simp [hg]
    · simp [hg, horocycleCenter_of_ne_zero (mul_ne_zero hg hp), mul_div_mul_right _ _ hp]
  · rw [horocycleCenter_of_ne_zero hq, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    change (if g 1 0 * (p / q) + g 1 1 = 0 then ∞
      else (((g 0 0 * (p / q) + g 0 1) / (g 1 0 * (p / q) + g 1 1) : ℝ) : OnePoint ℝ)) = _
    have hfrac : g 1 0 * (p / q) + g 1 1 = (g 1 0 * p + g 1 1 * q) / q := by field_simp [hq]
    by_cases hq' : g 1 0 * p + g 1 1 * q = 0
    · simp [hfrac, hq']
    · have hden : g 1 0 * (p / q) + g 1 1 ≠ 0 := hfrac ▸ div_ne_zero hq' hq
      rw [ite_eq_right (fun h ↦ absurd h hden), horocycleCenter_of_ne_zero hq',
        OnePoint.coe_eq_coe]
      field_simp [hq]

/-- A geodesic line `geodesicLine g'` separates a subset `S ⊆ ℍ` from an ideal point
`ξ ∈ OnePoint ℝ` if `S` lies in one open half-plane bounded by `geodesicLine g'` while `ξ` lies
on the open ideal boundary arc of the opposite half-plane. -/
def SeparatesGeodesicPoint (g' : PSL(2, ℝ)) (S : Set ℍ) (ξ : OnePoint ℝ) : Prop :=
  (S ⊆ leftHalfPlane g' ∧ ξ ∈ boundaryLeftHalfPlane (g' * TauCeti.pslS)) ∨
    (S ⊆ rightHalfPlane g' ∧ ξ ∈ boundaryLeftHalfPlane g')

/-- Explicit disjunction formula for `ModularGroup.SeparatesGeodesicPoint`. -/
theorem separatesGeodesicPoint_def (g' : PSL(2, ℝ)) (S : Set ℍ) (ξ : OnePoint ℝ) :
    SeparatesGeodesicPoint g' S ξ ↔
      (S ⊆ leftHalfPlane g' ∧ ξ ∈ boundaryLeftHalfPlane (g' * TauCeti.pslS)) ∨
        (S ⊆ rightHalfPlane g' ∧ ξ ∈ boundaryLeftHalfPlane g') := Iff.rfl

/-- Replacing `g'` by `g' * pslS` preserves `SeparatesGeodesicPoint`. -/
@[simp]
theorem separatesGeodesicPoint_mul_pslS (g' : PSL(2, ℝ)) (S : Set ℍ) (ξ : OnePoint ℝ) :
    SeparatesGeodesicPoint (g' * TauCeti.pslS) S ξ ↔ SeparatesGeodesicPoint g' S ξ := by
  rw [separatesGeodesicPoint_def, separatesGeodesicPoint_def, leftHalfPlane_mul_pslS,
    rightHalfPlane_mul_pslS, mul_assoc, TauCeti.pslS_mul_self, mul_one, or_comm]

/-- Reparametrizing `g'` by a dilation preserves `SeparatesGeodesicPoint`. -/
@[simp]
theorem separatesGeodesicPoint_mul_dilation (g' : PSL(2, ℝ)) (s : ℝ) (S : Set ℍ)
    (ξ : OnePoint ℝ) :
    SeparatesGeodesicPoint (g' * ↑(Matrix.SpecialLinearGroup.dilation s)) S ξ ↔
      SeparatesGeodesicPoint g' S ξ := by
  have hd : (↑(Matrix.SpecialLinearGroup.dilation s) : PSL(2, ℝ)) * TauCeti.pslS =
      TauCeti.pslS * ↑(Matrix.SpecialLinearGroup.dilation (-s)) := by
    rw [← pslS_mul_dilation_mul_pslS s]
    calc (↑(Matrix.SpecialLinearGroup.dilation s) : PSL(2, ℝ)) * TauCeti.pslS
        = (TauCeti.pslS * TauCeti.pslS) *
            (↑(Matrix.SpecialLinearGroup.dilation s) * TauCeti.pslS) := by
          rw [TauCeti.pslS_mul_self, one_mul]
      _ = TauCeti.pslS * (TauCeti.pslS * ↑(Matrix.SpecialLinearGroup.dilation s) * TauCeti.pslS) :=
        by simp only [mul_assoc]
  have hconj : (g' * ↑(Matrix.SpecialLinearGroup.dilation s)) * TauCeti.pslS =
      g' * TauCeti.pslS * ↑(Matrix.SpecialLinearGroup.dilation (-s)) := by
    rw [mul_assoc, hd, ← mul_assoc]
  rw [separatesGeodesicPoint_def, separatesGeodesicPoint_def, leftHalfPlane_mul_dilation,
    rightHalfPlane_mul_dilation, boundaryLeftHalfPlane_mul_dilation, hconj,
    boundaryLeftHalfPlane_mul_dilation]

/-- $\mathrm{PSL}_2(\mathbb{R})$ equivariance of `SeparatesGeodesicPoint`. -/
@[simp]
theorem separatesGeodesicPoint_smul (h g' : PSL(2, ℝ)) (S : Set ℍ) (ξ : OnePoint ℝ) :
    SeparatesGeodesicPoint (h * g') (h • S) (h • ξ) ↔ SeparatesGeodesicPoint g' S ξ := by
  simp only [separatesGeodesicPoint_def, ← smul_leftHalfPlane, ← smul_rightHalfPlane,
    mul_assoc h g' TauCeti.pslS, ← smul_boundaryLeftHalfPlane,
    Set.smul_set_subset_smul_set_iff, Set.smul_mem_smul_set_iff]

/-- Positive non-vacuity witness for `ModularGroup.SeparatesGeodesicPoint`: the imaginary axis
separates the vertical line `{τ : ℍ | τ.re = 1}` from `-1`. -/
theorem separatesGeodesicPoint_witness_pos :
    SeparatesGeodesicPoint (1 : PSL(2, ℝ)) (verticalGeodesic 1) ((-1 : ℝ) : OnePoint ℝ) := by
  refine Or.inr ⟨fun τ hτ ↦ ?_, ?_⟩
  · rw [mem_rightHalfPlane_iff, inv_one, one_smul]; linarith [show τ.re = 1 from hτ]
  · rw [coe_mem_boundaryLeftHalfPlane_iff, sideForm_one, Complex.ofReal_re]; norm_num

/-- Negative non-tautology witness for `ModularGroup.SeparatesGeodesicPoint`: the imaginary axis
does not separate `{τ : ℍ | τ.re = 1}` from `1`, which lies on the same side. -/
theorem separatesGeodesicPoint_witness_neg :
    ¬ SeparatesGeodesicPoint (1 : PSL(2, ℝ)) (verticalGeodesic 1) ((1 : ℝ) : OnePoint ℝ) := by
  rintro (⟨hsub, _⟩ | ⟨_, hmem⟩)
  · have h : UpperHalfPlane.mk ⟨1, 1⟩ one_pos ∈ leftHalfPlane (1 : PSL(2, ℝ)) :=
      hsub (rfl : (UpperHalfPlane.mk ⟨1, 1⟩ one_pos).re = 1)
    rw [mem_leftHalfPlane_iff, inv_one, one_smul] at h; norm_num at h
  · rw [coe_mem_boundaryLeftHalfPlane_iff, sideForm_one, Complex.ofReal_re] at hmem
    norm_num at hmem

private lemma exists_isLeast_signedDistHorocycle_one_zero_of_separates {g' g : PSL(2, ℝ)}
    (hsep : SeparatesGeodesicPoint g' (Set.range (geodesicLine g)) ∞) :
    ∃ d' d : ℝ,
      IsLeast (signedDistHorocycle 1 0 '' Set.range (geodesicLine g')) d' ∧
      IsLeast (signedDistHorocycle 1 0 '' Set.range (geodesicLine g)) d ∧
      d' < d := by
  suffices h : ∀ k : PSL(2, ℝ),
      Set.range (geodesicLine g) ⊆ rightHalfPlane k →
      (∞ : OnePoint ℝ) ∈ boundaryLeftHalfPlane k →
      ∃ d' d : ℝ,
        IsLeast (signedDistHorocycle 1 0 '' Set.range (geodesicLine k)) d' ∧
        IsLeast (signedDistHorocycle 1 0 '' Set.range (geodesicLine g)) d ∧
        d' < d by
    rcases hsep with ⟨hL, hB⟩ | ⟨hR, hB⟩
    · rw [← rightHalfPlane_mul_pslS] at hL
      obtain ⟨d', d, hd', hd, hlt⟩ := h (g' * TauCeti.pslS) hL hB
      rw [range_geodesicLine_mul_pslS] at hd'
      exact ⟨d', d, hd', hd, hlt⟩
    · exact h g' hR hB
  intro k hSub hInf
  have hk0_ne : k • ((0 : ℝ) : OnePoint ℝ) ≠ ∞ := fun h ↦
    smul_zero_notMem_boundaryLeftHalfPlane k (by rwa [← h] at hInf)
  have hk1_ne : k • (∞ : OnePoint ℝ) ≠ ∞ := fun h ↦
    smul_infty_notMem_boundaryLeftHalfPlane k (by rwa [← h] at hInf)
  obtain ⟨e₀, he₀⟩ := OnePoint.ne_infty_iff_exists.mp hk0_ne
  obtain ⟨e₁, he₁⟩ := OnePoint.ne_infty_iff_exists.mp hk1_ne
  have he_lt : e₀ < e₁ := (infty_mem_boundaryLeftHalfPlane_iff he₀.symm he₁.symm).mp hInf
  let m' : ℝ := (e₀ + e₁) / 2
  let r' : ℝ := (e₁ - e₀) / 2
  have hr' : 0 < r' := div_pos (sub_pos.mpr he_lt) two_pos
  obtain ⟨κ, hκ, hsf⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty he₀.symm he₁.symm
  have hR_iff (z : ℍ) : z ∈ rightHalfPlane k ↔ Complex.normSq ((z : ℂ) - m') < r' ^ 2 := by
    rw [mem_rightHalfPlane_iff_sideForm_pos, hsf, mul_pos_iff_of_pos_left
      (mul_pos hκ (sub_pos.mpr he_lt)), sub_pos]
  have not_smul_infty (l : PSL(2, ℝ)) (hL : Set.range (geodesicLine l) ⊆ rightHalfPlane k) :
      l • (∞ : OnePoint ℝ) ≠ ∞ := by
    intro hl
    obtain ⟨a, s, rfl⟩ := exists_eq_upperRightHom_mul_dilation hl
    have hrange : Set.range (geodesicLine (Matrix.ProjectiveSpecialLinearGroup.upperRightHom a *
        ↑(Matrix.SpecialLinearGroup.dilation s))) = verticalGeodesic a := by
      rw [range_geodesicLine_mul_dilation, ← verticalGeodesic_eq_range_geodesicLine]
    let w : ℍ := UpperHalfPlane.mk ⟨a, r' + 1⟩ (by linarith)
    have hnorm := (hR_iff w).mp (hL (hrange ▸ rfl))
    rw [Complex.normSq_apply] at hnorm
    simp only [w, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      sub_zero] at hnorm
    nlinarith [sq_nonneg (a - m')]
  have hg1_ne : g • (∞ : OnePoint ℝ) ≠ ∞ := not_smul_infty g hSub
  have hg0_ne : g • ((0 : ℝ) : OnePoint ℝ) ≠ ∞ := by
    simpa [mul_smul] using not_smul_infty (g * TauCeti.pslS) (by simpa using hSub)
  obtain ⟨a₀, ha₀⟩ := OnePoint.ne_infty_iff_exists.mp hg0_ne
  obtain ⟨a₁, ha₁⟩ := OnePoint.ne_infty_iff_exists.mp hg1_ne
  have ha_ne : a₀ ≠ a₁ := fun h ↦
    OnePoint.coe_ne_infty 0 (MulAction.injective g (ha₀.symm.trans (by rw [h, ha₁])))
  let m : ℝ := (a₀ + a₁) / 2
  let r : ℝ := |a₁ - a₀| / 2
  have hr : 0 < r := div_pos (abs_pos.mpr (sub_ne_zero.mpr ha_ne.symm)) two_pos
  have hr_sq : r ^ 2 = ((a₁ - a₀) / 2) ^ 2 := by simp only [r, div_pow, sq_abs]
  obtain ⟨κg, hκg, hsfg⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty ha₀.symm ha₁.symm
  let w : ℍ := UpperHalfPlane.mk ⟨m, r⟩ hr
  have hw_mem : w ∈ Set.range (geodesicLine g) := by
    rw [mem_range_geodesicLine_iff_sideForm_eq_zero, hsfg, ← hr_sq]
    simp [w, m, Complex.normSq_apply, sq]
  have hw_R : Complex.normSq ((w : ℂ) - m') < r' ^ 2 := (hR_iff w).mp (hSub hw_mem)
  have hr_lt_r' : r < r' := by
    rw [Complex.normSq_apply] at hw_R
    simp only [w, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      sub_zero] at hw_R
    have hsq : r ^ 2 < r' ^ 2 := by nlinarith [sq_nonneg (m - m')]
    nlinarith
  refine ⟨-Real.log r', -Real.log r, ?_, ?_, neg_lt_neg (Real.log_lt_log hr hr_lt_r')⟩
  · simpa only [show |e₁ - e₀| / 2 = r' from by rw [abs_of_pos (sub_pos.mpr he_lt)]] using
      isLeast_signedDistHorocycle_one_zero_semicircle he₀.symm he₁.symm he_lt.ne
  · exact isLeast_signedDistHorocycle_one_zero_semicircle ha₀.symm ha₁.symm ha_ne

private lemma exists_isLeast_signedDistHorocycle_of_separates {p q : ℝ} (hpq : (p, q) ≠ (0, 0))
    {g' g : PSL(2, ℝ)}
    (hsep : SeparatesGeodesicPoint g' (Set.range (geodesicLine g)) (horocycleCenter p q)) :
    ∃ d' d : ℝ,
      IsLeast (signedDistHorocycle p q '' Set.range (geodesicLine g')) d' ∧
      IsLeast (signedDistHorocycle p q '' Set.range (geodesicLine g)) d ∧
      d' < d := by
  obtain ⟨A, hp, hq⟩ := exists_sl2R_apply_one_zero hpq
  let h : PSL(2, ℝ) := (A : PSL(2, ℝ))⁻¹
  have hcent : (A : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = horocycleCenter p q := by
    simpa [hp, hq] using smul_horocycleCenter A (p := 1) (q := 0) (by simp)
  have hsep' : SeparatesGeodesicPoint (h * g') (Set.range (geodesicLine (h * g))) ∞ := by
    rw [← smul_range_geodesicLine, ← show h • horocycleCenter p q = ∞ by
      rw [← hcent, inv_smul_smul]]
    exact (separatesGeodesicPoint_smul h g' (Set.range (geodesicLine g))
      (horocycleCenter p q)).mpr hsep
  obtain ⟨d', d, hd', hd, hlt⟩ :=
    exists_isLeast_signedDistHorocycle_one_zero_of_separates hsep'
  have him_eq (k : PSL(2, ℝ)) :
      signedDistHorocycle 1 0 '' Set.range (geodesicLine (h * k)) =
        signedDistHorocycle p q '' Set.range (geodesicLine k) := by
    have hsm := image_signedDistHorocycle_smul A 1 0 (Set.range (geodesicLine (h * k)))
    simp only [mul_one, mul_zero, add_zero, hp, hq, ← Matrix.SpecialLinearGroup.pslMk_smul_set,
      smul_range_geodesicLine, ← mul_assoc, h, mul_inv_cancel, one_mul] at hsm
    exact hsm.symm
  rw [him_eq g'] at hd'
  rw [him_eq g] at hd
  exact ⟨d', d, hd', hd, hlt⟩

/-- When `geodesicLine g'` separates `geodesicLine g` from `horocycleCenter p q`
(`(p, q) ≠ (0, 0)`), the signed-distance image of `geodesicLine g'` is nonempty. -/
theorem nonempty_signedDistHorocycle_of_separatesGeodesicPoint {p q : ℝ} (hpq : (p, q) ≠ (0, 0))
    {g' g : PSL(2, ℝ)}
    (hsep : SeparatesGeodesicPoint g' (Set.range (geodesicLine g)) (horocycleCenter p q)) :
    (signedDistHorocycle p q '' Set.range (geodesicLine g')).Nonempty :=
  let ⟨d', _, hd', _, _⟩ := exists_isLeast_signedDistHorocycle_of_separates hpq hsep
  ⟨d', hd'.1⟩

/-- When `geodesicLine g'` separates `geodesicLine g` from `horocycleCenter p q`
(`(p, q) ≠ (0, 0)`), the signed-distance images of both `geodesicLine g'` and `geodesicLine g` are
bounded below. -/
theorem bddBelow_signedDistHorocycle_of_separatesGeodesicPoint {p q : ℝ} (hpq : (p, q) ≠ (0, 0))
    {g' g : PSL(2, ℝ)}
    (hsep : SeparatesGeodesicPoint g' (Set.range (geodesicLine g)) (horocycleCenter p q)) :
    BddBelow (signedDistHorocycle p q '' Set.range (geodesicLine g')) ∧
      BddBelow (signedDistHorocycle p q '' Set.range (geodesicLine g)) :=
  let ⟨_, _, hd', hd, _⟩ := exists_isLeast_signedDistHorocycle_of_separates hpq hsep
  ⟨hd'.bddBelow, hd.bddBelow⟩

/-- **Strict Separation Monotonicity.** If `(p, q) ≠ (0, 0)` and `geodesicLine g'` separates
`geodesicLine g` from the ideal center `horocycleCenter p q` of `realHorocycle p q`, then the
infimal signed distance from `geodesicLine g'` to `realHorocycle p q` is strictly less than that
from `geodesicLine g`. -/
theorem signedDistSetHorocycle_lt_of_separatesGeodesicPoint {p q : ℝ} (hpq : (p, q) ≠ (0, 0))
    {g' g : PSL(2, ℝ)}
    (hsep : SeparatesGeodesicPoint g' (Set.range (geodesicLine g)) (horocycleCenter p q)) :
    signedDistSetHorocycle (Set.range (geodesicLine g')) p q <
      signedDistSetHorocycle (Set.range (geodesicLine g)) p q := by
  obtain ⟨d', d, hd', hd, hlt⟩ := exists_isLeast_signedDistHorocycle_of_separates hpq hsep
  rwa [signedDistSetHorocycle_def, signedDistSetHorocycle_def, hd'.csInf_eq, hd.csInf_eq]

end ModularGroup

end
