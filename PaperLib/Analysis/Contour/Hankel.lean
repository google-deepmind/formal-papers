/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SectorialCalculus.Sector
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Hankel Contours, Exponential-Power Estimates, and Strip Substitutions

Hankel contour geometry, oriented Banach-space contour integrals along full and radially
truncated Hankel contours with arbitrary cutoff radius $R$, exponential-power contour estimates,
logarithmic upper and lower sharpness bounds, and the Cauchy circle-to-vertical-strip change of
variables at arbitrary abscissa $\sigma$, built on `Complex.openSector` and `Complex.closedSector`
(`PaperLib.Analysis.SectorialCalculus.Sector`) under standard Lean axioms.

## Main declarations

- `PaperLib.Complex.puncturedSector`, `PaperLib.Complex.closedTruncatedSector`,
  `PaperLib.Complex.hankelContour`, `PaperLib.Complex.truncatedHankelContour`,
  `PaperLib.Complex.tailHankelContour`: punctured sectors, Hankel contours, and radial
  truncation/tail decompositions with parameterizations `PaperLib.Complex.hankelRayPoint`,
  `PaperLib.Complex.hankelArcPoint`, `PaperLib.Complex.hankelRayTangent`, and
  `PaperLib.Complex.hankelArcTangent`.
- `PaperLib.Complex.hankelContourIntegral`, `PaperLib.Complex.truncatedHankelContourIntegral`,
  `PaperLib.Complex.tailHankelContourIntegral`, `PaperLib.Complex.hankelContourArcIntegral`,
  `PaperLib.Complex.truncatedHankelContourArcIntegral`,
  `PaperLib.Complex.tailHankelContourArcIntegral`, `PaperLib.Complex.IsHankelContourIntegrable`,
  `PaperLib.Complex.IsTruncatedHankelContourIntegrable`: oriented contour integrals, scalar
  arclength integrals, linearity, splitting, norm-by-arclength bounds, and positive/negative
  integrability witnesses.
- `PaperLib.Complex.integral_Ioi_exp_mul_inv_tail_le`,
  `PaperLib.Complex.integral_Ioi_exp_mul_inv_sq_tail_le`,
  `PaperLib.Complex.integral_Ioi_exp_mul_inv_cube_tail_le`,
  `PaperLib.Complex.hankelContourArcIntegral_exp_mul_rpow_le`,
  `PaperLib.Complex.hankelContourArcIntegral_exp_mul_rpow_rescaled_le`,
  `PaperLib.Complex.truncatedHankelContourArcIntegral_exp_mul_norm_le`,
  `PaperLib.Complex.truncatedHankelContourArcIntegral_exp_mul_norm_le_of_mul_le`,
  `PaperLib.Complex.truncatedHankelContourArcIntegral_exp_le`,
  `PaperLib.Complex.truncatedHankelContourArcIntegral_exp_mul_inv_norm_le`,
  `PaperLib.Complex.truncatedHankelContourArcIntegral_exp_mul_inv_norm_le_log`,
  `PaperLib.Complex.integral_Icc_exp_mul_inv_ge_log`: tail ray estimates, fixed/rescaled full and
  truncated Hankel contour bounds, and logarithmic sharpness.
- `PaperLib.Complex.verticalStripPoint`, `PaperLib.Complex.cauchyCirclePoint`,
  `PaperLib.Complex.cauchyCircleIntegral`, `PaperLib.Complex.verticalStripContourIntegral`,
  `PaperLib.Complex.cauchyCircleIntegral_eq_verticalStripContourIntegral`: Cauchy circle to vertical
  strip substitution at arbitrary abscissa $\sigma$.

## References

- A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer New York, 1983, DOI: `10.1007/978-1-4612-5561-1`.
- M. Haase, *The Functional Calculus for Sectorial Operators*, Birkhäuser Basel, 2006,
  DOI: `10.1007/3-7643-7698-8`.
- A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*,
  Springer Nature, 1995, DOI: `10.1007/978-3-0348-0557-5`.
- W. Arendt, C. J. K. Batty, M. Hieber, and F. Neubrander, *Vector-valued Laplace Transforms and
  Cauchy Problems*, Springer Nature, 2001, DOI: `10.1007/978-3-0348-5075-9`.
- K.-J. Engel and R. J. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Springer Nature, 2000, DOI: `10.1007/b97696`.
-/

public section

open MeasureTheory Set Filter

namespace PaperLib.Complex

/-! ### Punctured sectors, Hankel contours, and parameterizations -/

section SectorsAndContours

/-- Punctured closed sector $\overline{\Sigma}_\theta \setminus \{0\}$. -/
def puncturedSector (θ : ℝ) : Set ℂ := _root_.Complex.closedSector θ \ {0}

@[simp, grind =]
lemma mem_puncturedSector_iff {θ : ℝ} {z : ℂ} :
    z ∈ puncturedSector θ ↔ z ≠ 0 ∧ |z.arg| ≤ θ := by
  change z ∈ _root_.Complex.closedSector θ \ {0} ↔ _
  simp only [Set.mem_sdiff, _root_.Complex.mem_closedSector_iff, mem_singleton_iff]; tauto

lemma openSector_subset_puncturedSector (θ : ℝ) :
    _root_.Complex.openSector θ ⊆ puncturedSector θ := fun _ hz ↦
  mem_puncturedSector_iff.mpr
    ⟨(_root_.Complex.mem_openSector_iff.mp hz).1,
     (_root_.Complex.mem_openSector_iff.mp hz).2.le⟩

lemma puncturedSector_subset_closedSector (θ : ℝ) :
    puncturedSector θ ⊆ _root_.Complex.closedSector θ :=
  sdiff_subset

lemma one_mem_puncturedSector {θ : ℝ} (hθ : 0 ≤ θ) : (1 : ℂ) ∈ puncturedSector θ := by
  simp [hθ]

lemma zero_notMem_puncturedSector (θ : ℝ) : (0 : ℂ) ∉ puncturedSector θ := by simp

lemma neg_one_notMem_puncturedSector {θ : ℝ} (hθ : θ < Real.pi) :
    (-1 : ℂ) ∉ puncturedSector θ := by
  simp [_root_.Complex.arg_neg_one, abs_of_pos Real.pi_pos, hθ]

/-- Closed truncated sector $\{z : \kappa \le \|z\|,\ |\arg z| \le \theta\}$. -/
def closedTruncatedSector (θ κ : ℝ) : Set ℂ := {z : ℂ | κ ≤ ‖z‖ ∧ |z.arg| ≤ θ}

@[simp, grind =]
lemma mem_closedTruncatedSector_iff {θ κ : ℝ} {z : ℂ} :
    z ∈ closedTruncatedSector θ κ ↔ κ ≤ ‖z‖ ∧ |z.arg| ≤ θ := by rfl

lemma ne_zero_of_mem_closedTruncatedSector {θ κ : ℝ} {z : ℂ} (hκ : 0 < κ)
    (hz : z ∈ closedTruncatedSector θ κ) : z ≠ 0 := by
  rintro rfl; simp only [mem_closedTruncatedSector_iff, norm_zero] at hz; linarith

lemma closedTruncatedSector_subset_puncturedSector {θ κ : ℝ} (hκ : 0 < κ) :
    closedTruncatedSector θ κ ⊆ puncturedSector θ := fun _ hz ↦ mem_puncturedSector_iff.mpr
  ⟨ne_zero_of_mem_closedTruncatedSector hκ hz, (mem_closedTruncatedSector_iff.mp hz).2⟩

lemma ofReal_mem_closedTruncatedSector {θ κ r : ℝ} (hθ : 0 ≤ θ) (hκ : 0 ≤ κ) (hr : κ ≤ r) :
    (r : ℂ) ∈ closedTruncatedSector θ κ := by
  have hr₀ := hκ.trans hr
  simp [abs_of_nonneg hr₀, hr, _root_.Complex.arg_ofReal_of_nonneg hr₀, hθ]

lemma zero_notMem_closedTruncatedSector {θ κ : ℝ} (hκ : 0 < κ) :
    (0 : ℂ) ∉ closedTruncatedSector θ κ := by simp [hκ.not_ge]

/-- Hankel contour $\Gamma_{\theta,\kappa}$. -/
def hankelContour (θ κ : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ = κ ∧ |z.arg| ≤ θ} ∪ {z : ℂ | κ ≤ ‖z‖ ∧ |z.arg| = θ}

@[simp, grind =]
lemma mem_hankelContour_iff {θ κ : ℝ} {z : ℂ} :
    z ∈ hankelContour θ κ ↔ (‖z‖ = κ ∧ |z.arg| ≤ θ) ∨ (κ ≤ ‖z‖ ∧ |z.arg| = θ) := by rfl

/-- Radially truncated Hankel contour $\Gamma_{\theta,\kappa}^R$ with cutoff radius $R$. -/
def truncatedHankelContour (θ κ R : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ = κ ∧ |z.arg| ≤ θ} ∪ {z : ℂ | κ ≤ ‖z‖ ∧ ‖z‖ ≤ R ∧ |z.arg| = θ}

@[simp, grind =]
lemma mem_truncatedHankelContour_iff {θ κ R : ℝ} {z : ℂ} :
    z ∈ truncatedHankelContour θ κ R ↔
      (‖z‖ = κ ∧ |z.arg| ≤ θ) ∨ (κ ≤ ‖z‖ ∧ ‖z‖ ≤ R ∧ |z.arg| = θ) := by rfl

/-- Tail Hankel contour $\{z \in \mathbb{C} : R \le \|z\|,\ |\arg z| = \theta\}$. -/
def tailHankelContour (θ R : ℝ) : Set ℂ :=
  {z : ℂ | R ≤ ‖z‖ ∧ |z.arg| = θ}

@[simp, grind =]
lemma mem_tailHankelContour_iff {θ R : ℝ} {z : ℂ} :
    z ∈ tailHankelContour θ R ↔ R ≤ ‖z‖ ∧ |z.arg| = θ := by rfl

lemma hankelContour_subset_closedTruncatedSector (θ κ : ℝ) :
    hankelContour θ κ ⊆ closedTruncatedSector θ κ := fun _ hz ↦ mem_closedTruncatedSector_iff.mpr <|
  (mem_hankelContour_iff.mp hz).elim (fun h ↦ ⟨h.1.ge, h.2⟩) (fun h ↦ ⟨h.1, h.2.le⟩)

lemma truncatedHankelContour_subset_hankelContour (θ κ R : ℝ) :
    truncatedHankelContour θ κ R ⊆ hankelContour θ κ := fun _ hz ↦ mem_hankelContour_iff.mpr <|
  (mem_truncatedHankelContour_iff.mp hz).imp_right fun h ↦ ⟨h.1, h.2.2⟩

lemma ofReal_mem_hankelContour {θ κ : ℝ} (hθ : 0 ≤ θ) (hκ : 0 ≤ κ) :
    (κ : ℂ) ∈ hankelContour θ κ := mem_hankelContour_iff.mpr <| Or.inl
  ⟨by simp [abs_of_nonneg hκ], by simp [_root_.Complex.arg_ofReal_of_nonneg hκ, hθ]⟩

lemma zero_notMem_hankelContour {θ κ : ℝ} (hκ : 0 < κ) : (0 : ℂ) ∉ hankelContour θ κ :=
  fun hz ↦ zero_notMem_closedTruncatedSector hκ (hankelContour_subset_closedTruncatedSector θ κ hz)

/-- Splitting $\Gamma_{\theta,\kappa} = \Gamma_{\theta,\kappa}^R \cup \Gamma_{\theta}^{\ge R}$
when $\kappa \le R$. -/
theorem hankelContour_eq_union_tailHankelContour {θ κ R : ℝ} (hκ : κ ≤ R) :
    hankelContour θ κ = truncatedHankelContour θ κ R ∪ tailHankelContour θ R := by
  ext z; simp only [mem_union, mem_hankelContour_iff, mem_truncatedHankelContour_iff,
    mem_tailHankelContour_iff]
  refine ⟨fun h ↦ h.elim (fun h ↦ Or.inl (Or.inl h)) (fun ⟨h1, h2⟩ ↦
    (le_total ‖z‖ _).imp (fun hle ↦ Or.inr ⟨h1, hle, h2⟩) (fun hge ↦ ⟨hge, h2⟩)), ?_⟩
  rintro ((h | ⟨h1, _, h3⟩) | ⟨h1, h2⟩)
  exacts [Or.inl h, Or.inr ⟨h1, h3⟩, Or.inr ⟨hκ.trans h1, h2⟩]

/-- Ray point $r e^{i\theta}$. -/
noncomputable def hankelRayPoint (θ r : ℝ) : ℂ :=
  (r : ℂ) * _root_.Complex.exp (_root_.Complex.I * (θ : ℂ))

lemma hankelRayPoint_def (θ r : ℝ) :
    hankelRayPoint θ r = (r : ℂ) * _root_.Complex.exp (_root_.Complex.I * (θ : ℂ)) := by rfl

/-- Circular arc point $\kappa e^{i\varphi}$. -/
noncomputable def hankelArcPoint (κ φ : ℝ) : ℂ :=
  (κ : ℂ) * _root_.Complex.exp (_root_.Complex.I * (φ : ℂ))

lemma hankelArcPoint_def (κ φ : ℝ) :
    hankelArcPoint κ φ = (κ : ℂ) * _root_.Complex.exp (_root_.Complex.I * (φ : ℂ)) := by rfl

/-- Unit ray tangent $e^{i\theta}$. -/
noncomputable def hankelRayTangent (θ : ℝ) : ℂ :=
  _root_.Complex.exp (_root_.Complex.I * (θ : ℂ))

lemma hankelRayTangent_def (θ : ℝ) :
    hankelRayTangent θ = _root_.Complex.exp (_root_.Complex.I * (θ : ℂ)) := by rfl

/-- Circular arc tangent $i \kappa e^{i\varphi}$. -/
noncomputable def hankelArcTangent (κ φ : ℝ) : ℂ :=
  _root_.Complex.I * (κ : ℂ) * _root_.Complex.exp (_root_.Complex.I * (φ : ℂ))

lemma hankelArcTangent_def (κ φ : ℝ) :
    hankelArcTangent κ φ =
      _root_.Complex.I * (κ : ℂ) * _root_.Complex.exp (_root_.Complex.I * (φ : ℂ)) := by rfl

@[simp, grind =]
lemma norm_hankelRayPoint (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖hankelRayPoint θ r‖ = r := by
  rw [hankelRayPoint_def, norm_mul, mul_comm _root_.Complex.I,
    _root_.Complex.norm_exp_ofReal_mul_I, mul_one,
    _root_.Complex.norm_real, Real.norm_of_nonneg hr]

@[simp, grind =]
lemma re_hankelRayPoint (θ r : ℝ) : (hankelRayPoint θ r).re = r * Real.cos θ := by
  rw [hankelRayPoint_def, mul_comm _root_.Complex.I]; simp [_root_.Complex.exp_ofReal_mul_I_re]

@[simp, grind =]
lemma norm_hankelArcPoint {κ : ℝ} (φ : ℝ) (hκ : 0 ≤ κ) :
    ‖hankelArcPoint κ φ‖ = κ := norm_hankelRayPoint φ hκ

@[simp, grind =]
lemma re_hankelArcPoint (κ φ : ℝ) : (hankelArcPoint κ φ).re = κ * Real.cos φ :=
  re_hankelRayPoint φ κ

@[simp, grind =]
lemma norm_hankelRayTangent (θ : ℝ) : ‖hankelRayTangent θ‖ = 1 := by
  rw [hankelRayTangent_def, mul_comm _root_.Complex.I, _root_.Complex.norm_exp_ofReal_mul_I]

@[simp, grind =]
lemma norm_hankelArcTangent {κ : ℝ} (φ : ℝ) (hκ : 0 ≤ κ) :
    ‖hankelArcTangent κ φ‖ = κ := by
  rw [hankelArcTangent_def, norm_mul, norm_mul, _root_.Complex.norm_I, one_mul,
    mul_comm _root_.Complex.I, _root_.Complex.norm_exp_ofReal_mul_I, mul_one,
    _root_.Complex.norm_real, Real.norm_of_nonneg hκ]

lemma arg_hankelRayPoint {θ r : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    (hankelRayPoint θ r).arg = θ := by
  rw [hankelRayPoint_def, mul_comm _root_.Complex.I, _root_.Complex.exp_mul_I,
    _root_.Complex.arg_mul_cos_add_sin_mul_I hr hθ]

lemma arg_hankelArcPoint {κ φ : ℝ} (hκ : 0 < κ) (hφ : φ ∈ Ioc (-Real.pi) Real.pi) :
    (hankelArcPoint κ φ).arg = φ := arg_hankelRayPoint hκ hφ

private lemma rayPoint_abs_arg {θ φ r : ℝ} (hθ₀ : 0 ≤ θ) (hθπ : θ < Real.pi) (hφ : |φ| = θ)
    (hr : 0 < r) : |(hankelRayPoint φ r).arg| = θ := by
  have hmem : φ ∈ Ioc (-Real.pi) Real.pi := by
    rcases (abs_eq hθ₀).mp hφ with rfl | rfl <;> exact ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [arg_hankelRayPoint hr hmem, hφ]

lemma hankelRayPoint_mem_hankelContour {θ κ φ r : ℝ} (hκ : 0 < κ) (hθ₀ : 0 ≤ θ)
    (hθπ : θ < Real.pi) (hφ : |φ| = θ) (hr : κ ≤ r) :
    hankelRayPoint φ r ∈ hankelContour θ κ :=
  mem_hankelContour_iff.mpr <| Or.inr ⟨by rwa [norm_hankelRayPoint φ (hκ.trans_le hr).le],
    rayPoint_abs_arg hθ₀ hθπ hφ (hκ.trans_le hr)⟩

lemma hankelArcPoint_mem_hankelContour {θ κ φ : ℝ} (hκ : 0 < κ) (hφ : |φ| ≤ θ)
    (hθπ : θ < Real.pi) : hankelArcPoint κ φ ∈ hankelContour θ κ :=
  mem_hankelContour_iff.mpr <| Or.inl ⟨norm_hankelArcPoint φ hκ.le, by
    have h := abs_le.mp hφ; rwa [arg_hankelArcPoint hκ ⟨by linarith, by linarith⟩]⟩

lemma hankelRayPoint_mem_truncatedHankelContour {θ κ R φ r : ℝ} (hκ : 0 < κ) (hθ₀ : 0 ≤ θ)
    (hθπ : θ < Real.pi) (hφ : |φ| = θ) (hr : r ∈ Icc κ R) :
    hankelRayPoint φ r ∈ truncatedHankelContour θ κ R :=
  mem_truncatedHankelContour_iff.mpr <| Or.inr
    ⟨by simpa [norm_hankelRayPoint φ (hκ.trans_le hr.1).le] using hr.1,
      by simpa [norm_hankelRayPoint φ (hκ.trans_le hr.1).le] using hr.2,
      rayPoint_abs_arg hθ₀ hθπ hφ (hκ.trans_le hr.1)⟩

lemma hankelArcPoint_mem_truncatedHankelContour {θ κ R φ : ℝ} (hκ : 0 < κ) (hθπ : θ < Real.pi)
    (hφ : φ ∈ Icc (-θ) θ) : hankelArcPoint κ φ ∈ truncatedHankelContour θ κ R :=
  mem_truncatedHankelContour_iff.mpr <| Or.inl ⟨norm_hankelArcPoint φ hκ.le,
    by rw [arg_hankelArcPoint hκ ⟨by linarith [hφ.1], by linarith [hφ.2]⟩]; exact abs_le.mpr hφ⟩

lemma hankelRayPoint_mem_tailHankelContour {θ R φ r : ℝ} (hθ₀ : 0 ≤ θ) (hθπ : θ < Real.pi)
    (hφ : |φ| = θ) (hr₀ : 0 < r) (hr : R ≤ r) :
    hankelRayPoint φ r ∈ tailHankelContour θ R :=
  mem_tailHankelContour_iff.mpr ⟨by rwa [norm_hankelRayPoint φ hr₀.le],
    rayPoint_abs_arg hθ₀ hθπ hφ hr₀⟩

end SectorsAndContours

/-! ### Oriented Hankel contour integrals and integrability -/

section ContourIntegrals

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Oriented contour integral $\int_{\Gamma_{\theta,\kappa}} F(z)\,dz$. -/
noncomputable def hankelContourIntegral (θ κ : ℝ) (F : ℂ → H) : H :=
  (∫ r in Ici κ, (-hankelRayTangent (-θ)) • F (hankelRayPoint (-θ) r)) +
    (∫ φ in Icc (-θ) θ, hankelArcTangent κ φ • F (hankelArcPoint κ φ)) +
    (∫ r in Ici κ, hankelRayTangent θ • F (hankelRayPoint θ r))

lemma hankelContourIntegral_def (θ κ : ℝ) (F : ℂ → H) : hankelContourIntegral θ κ F =
    (∫ r in Ici κ, (-hankelRayTangent (-θ)) • F (hankelRayPoint (-θ) r)) +
      (∫ φ in Icc (-θ) θ, hankelArcTangent κ φ • F (hankelArcPoint κ φ)) +
      (∫ r in Ici κ, hankelRayTangent θ • F (hankelRayPoint θ r)) := by rfl

/-- Oriented contour integral $\int_{\Gamma_{\theta,\kappa}^R} F(z)\,dz$ with radial cutoff
$R$. -/
noncomputable def truncatedHankelContourIntegral (θ κ R : ℝ) (F : ℂ → H) : H :=
  (∫ r in Icc κ R, (-hankelRayTangent (-θ)) • F (hankelRayPoint (-θ) r)) +
    (∫ φ in Icc (-θ) θ, hankelArcTangent κ φ • F (hankelArcPoint κ φ)) +
    (∫ r in Icc κ R, hankelRayTangent θ • F (hankelRayPoint θ r))

lemma truncatedHankelContourIntegral_def (θ κ R : ℝ) (F : ℂ → H) :
    truncatedHankelContourIntegral θ κ R F =
      (∫ r in Icc κ R, (-hankelRayTangent (-θ)) • F (hankelRayPoint (-θ) r)) +
      (∫ φ in Icc (-θ) θ, hankelArcTangent κ φ • F (hankelArcPoint κ φ)) +
      (∫ r in Icc κ R, hankelRayTangent θ • F (hankelRayPoint θ r)) := by rfl

/-- Oriented tail ray integral over $\{z \in \mathbb{C} : R < \|z\|,\ |\arg z| = \theta\}$,
parameterized by $r \in (R, \infty)$ along the lower and upper rays. -/
noncomputable def tailHankelContourIntegral (θ R : ℝ) (F : ℂ → H) : H :=
  (∫ r in Ioi R, (-hankelRayTangent (-θ)) • F (hankelRayPoint (-θ) r)) +
    (∫ r in Ioi R, hankelRayTangent θ • F (hankelRayPoint θ r))

lemma tailHankelContourIntegral_def (θ R : ℝ) (F : ℂ → H) : tailHankelContourIntegral θ R F =
    (∫ r in Ioi R, (-hankelRayTangent (-θ)) • F (hankelRayPoint (-θ) r)) +
      (∫ r in Ioi R, hankelRayTangent θ • F (hankelRayPoint θ r)) := by rfl

/-- Scalar arclength integral $\int_{\Gamma_{\theta,\kappa}} g(z)\,|dz|$. -/
noncomputable def hankelContourArcIntegral (θ κ : ℝ) (g : ℂ → ℝ) : ℝ :=
  (∫ r in Ici κ, g (hankelRayPoint (-θ) r)) + (∫ φ in Icc (-θ) θ, κ * g (hankelArcPoint κ φ)) +
    (∫ r in Ici κ, g (hankelRayPoint θ r))

lemma hankelContourArcIntegral_def (θ κ : ℝ) (g : ℂ → ℝ) : hankelContourArcIntegral θ κ g =
    (∫ r in Ici κ, g (hankelRayPoint (-θ) r)) + (∫ φ in Icc (-θ) θ, κ * g (hankelArcPoint κ φ)) +
      (∫ r in Ici κ, g (hankelRayPoint θ r)) := by rfl

/-- Scalar arclength integral $\int_{\Gamma_{\theta,\kappa}^R} g(z)\,|dz|$ with radial cutoff
$R$. -/
noncomputable def truncatedHankelContourArcIntegral (θ κ R : ℝ) (g : ℂ → ℝ) : ℝ :=
  (∫ r in Icc κ R, g (hankelRayPoint (-θ) r)) +
    (∫ φ in Icc (-θ) θ, κ * g (hankelArcPoint κ φ)) +
    (∫ r in Icc κ R, g (hankelRayPoint θ r))

lemma truncatedHankelContourArcIntegral_def (θ κ R : ℝ) (g : ℂ → ℝ) :
    truncatedHankelContourArcIntegral θ κ R g =
      (∫ r in Icc κ R, g (hankelRayPoint (-θ) r)) +
        (∫ φ in Icc (-θ) θ, κ * g (hankelArcPoint κ φ)) +
        (∫ r in Icc κ R, g (hankelRayPoint θ r)) := by rfl

/-- Scalar tail ray arclength integral over $r \in (R, \infty)$ along both rays at angle
$\pm\theta$. -/
noncomputable def tailHankelContourArcIntegral (θ R : ℝ) (g : ℂ → ℝ) : ℝ :=
  (∫ r in Ioi R, g (hankelRayPoint (-θ) r)) +
    (∫ r in Ioi R, g (hankelRayPoint θ r))

lemma tailHankelContourArcIntegral_def (θ R : ℝ) (g : ℂ → ℝ) : tailHankelContourArcIntegral θ R g =
    (∫ r in Ioi R, g (hankelRayPoint (-θ) r)) +
      (∫ r in Ioi R, g (hankelRayPoint θ r)) := by rfl

/-- Branchwise Bochner integrability along $\Gamma_{\theta,\kappa}$. -/
def IsHankelContourIntegrable (θ κ : ℝ) (F : ℂ → H) : Prop :=
  IntegrableOn (fun r ↦ (-hankelRayTangent (-θ)) • F (hankelRayPoint (-θ) r)) (Ici κ) ∧
    IntegrableOn (fun φ ↦ hankelArcTangent κ φ • F (hankelArcPoint κ φ)) (Icc (-θ) θ) ∧
    IntegrableOn (fun r ↦ hankelRayTangent θ • F (hankelRayPoint θ r)) (Ici κ)

lemma isHankelContourIntegrable_iff (θ κ : ℝ) (F : ℂ → H) :
    IsHankelContourIntegrable θ κ F ↔
      IntegrableOn (fun r ↦ (-hankelRayTangent (-θ)) • F (hankelRayPoint (-θ) r)) (Ici κ) ∧
      IntegrableOn (fun φ ↦ hankelArcTangent κ φ • F (hankelArcPoint κ φ)) (Icc (-θ) θ) ∧
      IntegrableOn (fun r ↦ hankelRayTangent θ • F (hankelRayPoint θ r)) (Ici κ) := by rfl

/-- Branchwise Bochner integrability along $\Gamma_{\theta,\kappa}^R$. -/
def IsTruncatedHankelContourIntegrable (θ κ R : ℝ) (F : ℂ → H) : Prop :=
  IntegrableOn (fun r ↦ (-hankelRayTangent (-θ)) • F (hankelRayPoint (-θ) r)) (Icc κ R) ∧
    IntegrableOn (fun φ ↦ hankelArcTangent κ φ • F (hankelArcPoint κ φ)) (Icc (-θ) θ) ∧
    IntegrableOn (fun r ↦ hankelRayTangent θ • F (hankelRayPoint θ r)) (Icc κ R)

lemma isTruncatedHankelContourIntegrable_iff (θ κ R : ℝ) (F : ℂ → H) :
    IsTruncatedHankelContourIntegrable θ κ R F ↔
      IntegrableOn (fun r ↦ (-hankelRayTangent (-θ)) • F (hankelRayPoint (-θ) r)) (Icc κ R) ∧
        IntegrableOn (fun φ ↦ hankelArcTangent κ φ • F (hankelArcPoint κ φ)) (Icc (-θ) θ) ∧
        IntegrableOn (fun r ↦ hankelRayTangent θ • F (hankelRayPoint θ r)) (Icc κ R) := by rfl

lemma IsHankelContourIntegrable.isTruncatedHankelContourIntegrable {θ κ R : ℝ} {F : ℂ → H}
    (hF : IsHankelContourIntegrable θ κ F) : IsTruncatedHankelContourIntegrable θ κ R F :=
  ⟨hF.1.mono_set Icc_subset_Ici_self, hF.2.1, hF.2.2.mono_set Icc_subset_Ici_self⟩

@[simp]
lemma hankelContourIntegral_zero (θ κ : ℝ) :
    hankelContourIntegral θ κ (fun _ : ℂ ↦ (0 : H)) = 0 := by simp [hankelContourIntegral_def]

@[simp]
lemma truncatedHankelContourIntegral_zero (θ κ R : ℝ) :
    truncatedHankelContourIntegral θ κ R (fun _ : ℂ ↦ (0 : H)) = 0 := by
  simp [truncatedHankelContourIntegral_def]

@[simp]
lemma tailHankelContourIntegral_zero (θ R : ℝ) :
    tailHankelContourIntegral θ R (fun _ : ℂ ↦ (0 : H)) = 0 := by
  simp [tailHankelContourIntegral_def]

lemma hankelContourIntegral_smul (θ κ : ℝ) (c : ℂ) (F : ℂ → H) :
    hankelContourIntegral θ κ (fun z ↦ c • F z) = c • hankelContourIntegral θ κ F := by
  simp only [hankelContourIntegral_def, smul_comm _ c, integral_smul, smul_add]

lemma truncatedHankelContourIntegral_smul (θ κ R : ℝ) (c : ℂ) (F : ℂ → H) :
    truncatedHankelContourIntegral θ κ R (fun z ↦ c • F z) =
      c • truncatedHankelContourIntegral θ κ R F := by
  simp only [truncatedHankelContourIntegral_def, smul_comm _ c, integral_smul, smul_add]

lemma tailHankelContourIntegral_smul (θ R : ℝ) (c : ℂ) (F : ℂ → H) :
    tailHankelContourIntegral θ R (fun z ↦ c • F z) = c • tailHankelContourIntegral θ R F := by
  simp only [tailHankelContourIntegral_def, smul_comm _ c, integral_smul, smul_add]

lemma hankelContourIntegral_add {θ κ : ℝ} {F₁ F₂ : ℂ → H}
    (h₁ : IsHankelContourIntegrable θ κ F₁) (h₂ : IsHankelContourIntegrable θ κ F₂) :
    hankelContourIntegral θ κ (fun z ↦ F₁ z + F₂ z) =
      hankelContourIntegral θ κ F₁ + hankelContourIntegral θ κ F₂ := by
  simp only [hankelContourIntegral_def, smul_add, integral_add h₁.1 h₂.1,
    integral_add h₁.2.1 h₂.2.1, integral_add h₁.2.2 h₂.2.2]; abel

lemma hankelContourIntegral_sub {θ κ : ℝ} {F₁ F₂ : ℂ → H}
    (h₁ : IsHankelContourIntegrable θ κ F₁) (h₂ : IsHankelContourIntegrable θ κ F₂) :
    hankelContourIntegral θ κ (fun z ↦ F₁ z - F₂ z) =
      hankelContourIntegral θ κ F₁ - hankelContourIntegral θ κ F₂ := by
  simp only [hankelContourIntegral_def, smul_sub, integral_sub h₁.1 h₂.1,
    integral_sub h₁.2.1 h₂.2.1, integral_sub h₁.2.2 h₂.2.2]; abel

lemma truncatedHankelContourIntegral_add {θ κ R : ℝ} {F₁ F₂ : ℂ → H}
    (h₁ : IsTruncatedHankelContourIntegrable θ κ R F₁)
    (h₂ : IsTruncatedHankelContourIntegrable θ κ R F₂) :
    truncatedHankelContourIntegral θ κ R (fun z ↦ F₁ z + F₂ z) =
      truncatedHankelContourIntegral θ κ R F₁ + truncatedHankelContourIntegral θ κ R F₂ := by
  simp only [truncatedHankelContourIntegral_def, smul_add, integral_add h₁.1 h₂.1,
    integral_add h₁.2.1 h₂.2.1, integral_add h₁.2.2 h₂.2.2]; abel

lemma truncatedHankelContourIntegral_sub {θ κ R : ℝ} {F₁ F₂ : ℂ → H}
    (h₁ : IsTruncatedHankelContourIntegrable θ κ R F₁)
    (h₂ : IsTruncatedHankelContourIntegrable θ κ R F₂) :
    truncatedHankelContourIntegral θ κ R (fun z ↦ F₁ z - F₂ z) =
      truncatedHankelContourIntegral θ κ R F₁ - truncatedHankelContourIntegral θ κ R F₂ := by
  simp only [truncatedHankelContourIntegral_def, smul_sub, integral_sub h₁.1 h₂.1,
    integral_sub h₁.2.1 h₂.2.1, integral_sub h₁.2.2 h₂.2.2]; abel

lemma truncatedHankelContourIntegral_congr {θ κ R : ℝ} (hκ : 0 < κ) (hθ₀ : 0 ≤ θ)
    (hθπ : θ < Real.pi) {F₁ F₂ : ℂ → H} (h : ∀ z ∈ truncatedHankelContour θ κ R, F₁ z = F₂ z) :
    truncatedHankelContourIntegral θ κ R F₁ = truncatedHankelContourIntegral θ κ R F₂ := by
  simp only [truncatedHankelContourIntegral_def]
  have hneg : |-θ| = θ := by rw [abs_neg, abs_of_nonneg hθ₀]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (setIntegral_congr_fun measurableSet_Icc fun r hr ↦ by
      rw [h _ (hankelRayPoint_mem_truncatedHankelContour hκ hθ₀ hθπ hneg hr)])
    (setIntegral_congr_fun measurableSet_Icc fun φ hφ ↦ by
      rw [h _ (hankelArcPoint_mem_truncatedHankelContour hκ hθπ hφ)]))
    (setIntegral_congr_fun measurableSet_Icc fun r hr ↦ by
      rw [h _ (hankelRayPoint_mem_truncatedHankelContour hκ hθ₀ hθπ (abs_of_nonneg hθ₀) hr)])

/-- Continuous $\mathbb{C}$-linear maps commute with the Hankel contour integral. -/
theorem map_hankelContourIntegral {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℂ H']
    [CompleteSpace H] [CompleteSpace H'] (L : H →L[ℂ] H') {θ κ : ℝ} {F : ℂ → H}
    (hF : IsHankelContourIntegrable θ κ F) :
    L (hankelContourIntegral θ κ F) = hankelContourIntegral θ κ (fun z ↦ L (F z)) := by
  simp only [hankelContourIntegral_def, map_add, ← L.integral_comp_comm hF.1,
    ← L.integral_comp_comm hF.2.1, ← L.integral_comp_comm hF.2.2, map_smul]

private lemma split_Ici_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ R : ℝ} (hκ : κ ≤ R) {f : ℝ → E} (hf : IntegrableOn f (Ici κ)) :
    (∫ r in Ici κ, f r) = (∫ r in Icc κ R, f r) + ∫ r in Ioi R, f r := by
  have hdisj : Disjoint (Icc κ R) (Ioi R) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  rw [← Icc_union_Ioi_eq_Ici hκ, setIntegral_union hdisj measurableSet_Ioi
    (hf.mono_set Icc_subset_Ici_self) (hf.mono_set (Ioi_subset_Ici hκ))]

/-- Splitting $\int_{\Gamma_{\theta,\kappa}} F(z)\,dz$ into truncated and tail parts at cutoff
$R \ge \kappa$. -/
theorem hankelContourIntegral_eq_truncated_add_tail {θ κ R : ℝ} (hκ : κ ≤ R) {F : ℂ → H}
    (h_lo : IntegrableOn (fun r ↦ (-hankelRayTangent (-θ)) • F (hankelRayPoint (-θ) r)) (Ici κ))
    (h_hi : IntegrableOn (fun r ↦ hankelRayTangent θ • F (hankelRayPoint θ r)) (Ici κ)) :
    hankelContourIntegral θ κ F =
      truncatedHankelContourIntegral θ κ R F + tailHankelContourIntegral θ R F := by
  simp only [hankelContourIntegral_def, truncatedHankelContourIntegral_def,
    tailHankelContourIntegral_def, split_Ici_integral hκ h_lo, split_Ici_integral hκ h_hi]; abel

lemma hankelContourArcIntegral_eq_truncated_add_tail {θ κ R : ℝ} (hκ : κ ≤ R) {g : ℂ → ℝ}
    (h_lo : IntegrableOn (fun r ↦ g (hankelRayPoint (-θ) r)) (Ici κ))
    (h_hi : IntegrableOn (fun r ↦ g (hankelRayPoint θ r)) (Ici κ)) :
    hankelContourArcIntegral θ κ g =
      truncatedHankelContourArcIntegral θ κ R g + tailHankelContourArcIntegral θ R g := by
  simp only [hankelContourArcIntegral_def, truncatedHankelContourArcIntegral_def,
    tailHankelContourArcIntegral_def, split_Ici_integral hκ h_lo, split_Ici_integral hκ h_hi]; ring

private lemma norm_unit_smul_integral_le {s : Set ℝ} {c : ℂ} (hc : ‖c‖ = 1) (f : ℝ → H) :
    ‖∫ r in s, c • f r‖ ≤ ∫ r in s, ‖f r‖ :=
  (norm_integral_le_integral_norm _).trans_eq <| by congr 1 with r; simp [norm_smul, hc]

private lemma norm_arc_smul_integral_le {θ κ : ℝ} (hκ : 0 ≤ κ) (F : ℂ → H) :
    ‖∫ φ in Icc (-θ) θ, hankelArcTangent κ φ • F (hankelArcPoint κ φ)‖ ≤
      ∫ φ in Icc (-θ) θ, κ * ‖F (hankelArcPoint κ φ)‖ :=
  (norm_integral_le_integral_norm _).trans_eq <| by
    congr 1 with φ; simp [norm_smul, norm_hankelArcTangent φ hκ]

/-- Norm-by-arclength bound for the full Hankel contour integral. -/
theorem norm_hankelContourIntegral_le {θ κ : ℝ} (hκ : 0 ≤ κ) (F : ℂ → H) :
    ‖hankelContourIntegral θ κ F‖ ≤ hankelContourArcIntegral θ κ (fun z ↦ ‖F z‖) :=
  norm_add₃_le.trans <| add_le_add_three (norm_unit_smul_integral_le (by simp) _)
    (norm_arc_smul_integral_le hκ F) (norm_unit_smul_integral_le (norm_hankelRayTangent θ) _)

/-- Norm-by-arclength bound for the truncated Hankel contour integral. -/
theorem norm_truncatedHankelContourIntegral_le {θ κ R : ℝ} (hκ : 0 ≤ κ) (F : ℂ → H) :
    ‖truncatedHankelContourIntegral θ κ R F‖ ≤
      truncatedHankelContourArcIntegral θ κ R (fun z ↦ ‖F z‖) :=
  norm_add₃_le.trans <| add_le_add_three (norm_unit_smul_integral_le (by simp) _)
    (norm_arc_smul_integral_le hκ F) (norm_unit_smul_integral_le (norm_hankelRayTangent θ) _)

/-- Norm-by-arclength bound for the tail Hankel contour integral. -/
theorem norm_tailHankelContourIntegral_le (θ R : ℝ) (F : ℂ → H) :
    ‖tailHankelContourIntegral θ R F‖ ≤ tailHankelContourArcIntegral θ R (fun z ↦ ‖F z‖) :=
  (norm_add_le _ _).trans <| add_le_add (norm_unit_smul_integral_le (by simp) _)
    (norm_unit_smul_integral_le (norm_hankelRayTangent θ) _)

private lemma continuous_hankelRayPoint (φ : ℝ) : Continuous (hankelRayPoint φ) :=
  _root_.Complex.continuous_ofReal.mul continuous_const

private lemma continuous_hankelArcPoint (κ : ℝ) : Continuous (hankelArcPoint κ) :=
  continuous_const.mul
    (_root_.Complex.continuous_exp.comp (continuous_const.mul _root_.Complex.continuous_ofReal))

/-- Positive witness: $z \mapsto e^{zt} v$ is integrable along $\Gamma_{\theta,\kappa}$. -/
theorem isHankelContourIntegrable_exp_mul_smul {θ κ t : ℝ} (hθ₁ : Real.pi / 2 < θ)
    (hθ₂ : θ < Real.pi) (ht : 0 < t) (v : H) :
    IsHankelContourIntegrable θ κ (fun z ↦ _root_.Complex.exp (z * (t : ℂ)) • v) := by
  have ha : Real.cos θ * t < 0 :=
    mul_neg_of_neg_of_pos (Real.cos_neg_of_pi_div_two_lt_of_lt hθ₁ (by linarith [Real.pi_pos])) ht
  have h_ray : ∀ (φ : ℝ) (c : ℂ), Real.cos φ = Real.cos θ →
      IntegrableOn
        (fun r ↦ c • (_root_.Complex.exp (hankelRayPoint φ r * (t : ℂ)) • v)) (Ici κ) :=
    fun φ c hφ ↦ (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      ((integrableOn_exp_mul_Ioi ha κ).const_mul (‖c‖ * ‖v‖))).mono'
      (continuous_const.smul ((_root_.Complex.continuous_exp.comp
        ((continuous_hankelRayPoint φ).mul continuous_const)).smul
          continuous_const)).aestronglyMeasurable <| by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with r _
      rw [norm_smul, norm_smul, _root_.Complex.norm_exp, _root_.Complex.mul_re,
        _root_.Complex.ofReal_re, _root_.Complex.ofReal_im, mul_zero, sub_zero,
        re_hankelRayPoint, hφ]
      exact le_of_eq (by ring_nf)
  exact ⟨h_ray (-θ) (-hankelRayTangent (-θ)) (Real.cos_neg θ),
    ((continuous_const.mul (_root_.Complex.continuous_exp.comp
      (continuous_const.mul _root_.Complex.continuous_ofReal))).smul
      ((_root_.Complex.continuous_exp.comp
        ((continuous_hankelArcPoint κ).mul continuous_const)).smul
          continuous_const)).integrableOn_Icc, h_ray θ (hankelRayTangent θ) rfl⟩

/-- Positive witness: $z \mapsto e^{zt} v$ is integrable along $\Gamma_{\theta,\kappa}^R$. -/
theorem isTruncatedHankelContourIntegrable_exp_mul_smul {θ κ R t : ℝ} (hθ₁ : Real.pi / 2 < θ)
    (hθ₂ : θ < Real.pi) (ht : 0 < t) (v : H) :
    IsTruncatedHankelContourIntegrable θ κ R (fun z ↦ _root_.Complex.exp (z * (t : ℂ)) • v) :=
  (isHankelContourIntegrable_exp_mul_smul hθ₁ hθ₂ ht v).isTruncatedHankelContourIntegrable

/-- Negative witness: a nonzero constant is not integrable along $\Gamma_{\theta,\kappa}$. -/
theorem not_isHankelContourIntegrable_const {θ κ : ℝ} {v : H} (hv : v ≠ 0) :
    ¬ IsHankelContourIntegrable θ κ (fun _ ↦ v) := by
  intro h; have h3 := h.2.2; rw [integrableOn_const_iff] at h3
  have hc : hankelRayTangent θ • v ≠ 0 :=
    smul_ne_zero (by rw [← norm_ne_zero_iff, norm_hankelRayTangent]; exact one_ne_zero) hv
  exact h3.elim (fun h0 ↦ hc (eNorm_eq_zero.mp h0)) (fun hlt ↦ by simp [Real.volume_Ici] at hlt)

/-- Negative witness: $(\|z\| - \kappa)^{-1} v$ ($v \ne 0$) is not integrable along
$\Gamma_{\theta,\kappa}^R$ when $0 \le \kappa < R$. -/
theorem not_isTruncatedHankelContourIntegrable_sub_inv_smul {θ κ R : ℝ} {v : H}
    (hκ₀ : 0 ≤ κ) (hκ : κ < R) (hv : v ≠ 0) :
    ¬ IsTruncatedHankelContourIntegrable θ κ R (fun z ↦ (((‖z‖ - κ)⁻¹ : ℝ) : ℂ) • v) := by
  intro h
  have h_inv : IntegrableOn (fun r ↦ (r - κ)⁻¹) (Icc κ R) :=
    IntegrableOn.congr_fun (h.2.2.norm.mul_const ‖v‖⁻¹) (fun r hr ↦ by
      dsimp only; rw [norm_smul, norm_hankelRayTangent, one_mul, norm_smul,
        _root_.Complex.norm_real, norm_hankelRayPoint θ (hκ₀.trans hr.1),
        Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hr.1)),
        mul_inv_cancel_right₀ (norm_ne_zero_iff.mpr hv)]) measurableSet_Icc
  have h_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hκ.le).mpr h_inv
  rw [intervalIntegrable_sub_inv_iff] at h_int; exact h_int.elim hκ.ne (· left_mem_uIcc)

end ContourIntegrals

/-! ### Exponential-power Hankel contour estimates and Cauchy strip change of variables -/

section ContourEstimates

private lemma sin_pos_cos_neg {θ : ℝ} (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) :
    0 < Real.sin θ ∧ Real.cos θ < 0 :=
  ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hθ₂,
    Real.cos_neg_of_pi_div_two_lt_of_lt hθ₁ (by linarith [Real.pi_pos])⟩

private lemma norm_exp_hankelRayPoint_mul (φ r t : ℝ) :
    ‖_root_.Complex.exp (hankelRayPoint φ r * (t : ℂ))‖ = Real.exp (r * t * Real.cos φ) := by
  rw [_root_.Complex.norm_exp, _root_.Complex.mul_re, _root_.Complex.ofReal_re,
    _root_.Complex.ofReal_im, mul_zero, sub_zero, re_hankelRayPoint]; ring_nf

private lemma norm_exp_hankelArcPoint_mul (κ φ t : ℝ) :
    ‖_root_.Complex.exp (hankelArcPoint κ φ * (t : ℂ))‖ = Real.exp (κ * t * Real.cos φ) :=
  norm_exp_hankelRayPoint_mul φ κ t

private lemma continuous_norm_exp_hankelArcPoint_mul (κ t : ℝ) :
    Continuous (fun φ : ℝ ↦ ‖_root_.Complex.exp (hankelArcPoint κ φ * (t : ℂ))‖) :=
  continuous_norm.comp (_root_.Complex.continuous_exp.comp
    ((continuous_hankelArcPoint κ).mul continuous_const))

private lemma setIntegral_sub_Ioi_le {s : Set ℝ} {f : ℝ → ℝ} (hsub : s ⊆ Ioi 0)
    (hint : IntegrableOn f (Ioi 0)) (hnn : ∀ r > 0, 0 ≤ f r) :
    ∫ r in s, f r ≤ ∫ r in Ioi 0, f r :=
  setIntegral_mono_set hint (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr; exact hnn r hr)
    (Eventually.of_forall hsub)

private lemma integrableOn_and_integral_rpow_mul_exp_Ioi {γ a : ℝ} (hγ : 0 < γ) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ r ^ (γ - 1) * Real.exp (-a * r)) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), r ^ (γ - 1) * Real.exp (-a * r) = Real.Gamma γ * a ^ (-γ) := by
  refine ⟨IntegrableOn.congr_fun
    (((integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ ↦ Real.exp (-x) * x ^ (γ - 1)) 0 ha).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent hγ)).const_mul (a ^ (1 - γ)))
      (fun r hr ↦ by
        rw [Real.mul_rpow ha.le hr.le, ← neg_mul]
        have hca : a ^ (1 - γ) * a ^ (γ - 1) = 1 := by
          rw [← Real.rpow_add ha, show (1 - γ) + (γ - 1) = 0 by ring, Real.rpow_zero]
        linear_combination Real.exp (-a * r) * r ^ (γ - 1) * hca) measurableSet_Ioi, ?_⟩
  have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := γ - 1) (b := a)
    zero_lt_one (by linarith) ha
  rw [setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [Real.rpow_one]] at h
  simpa [div_one, sub_add_cancel, mul_comm] using h

private lemma integral_Ioi_exp_mul_le {s a : ℝ} (hs : s < 0) (ha : 0 ≤ a) :
    ∫ r in Ioi a, Real.exp (s * r) ≤ (-s)⁻¹ := by
  rw [integral_exp_mul_Ioi hs a, neg_div, ← div_neg, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith)) (by linarith)

private lemma setIntegral_exp_mul_pow_inv_le {R t c : ℝ} (hR : 0 < R) (k : ℕ) {dom : ℝ → ℝ}
    (hdom : IntegrableOn dom (Ioi R))
    (hle : ∀ r ∈ Ioi R, Real.exp (r * t * c) * (r ^ k)⁻¹ ≤ dom r) :
    ∫ r in Ioi R, Real.exp (r * t * c) * (r ^ k)⁻¹ ≤ ∫ r in Ioi R, dom r := by
  have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ Real.exp (r * t * c) * (r ^ k)⁻¹)
      (volume.restrict (Ioi R)) :=
    ContinuousOn.aestronglyMeasurable (fun r hr ↦ ((Real.continuous_exp.comp
      ((continuous_id.mul continuous_const).mul continuous_const)).continuousAt.mul
      ((continuousAt_id.pow k).inv₀ (pow_ne_zero k (hR.trans hr).ne'))).continuousWithinAt)
      measurableSet_Ioi
  refine setIntegral_mono_on (hdom.mono' hmeas ?_) hdom measurableSet_Ioi hle
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr₀ := hR.trans hr; rw [Real.norm_of_nonneg (by positivity)]; exact hle r hr

private lemma gamma_two : Real.Gamma 2 = 1 := by
  rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
    one_mul]

/-- Tail ray integral bound for $e^{r t \cos\theta} r^{-1}$ over $(R, \infty)$. -/
theorem integral_Ioi_exp_mul_inv_tail_le {θ R t : ℝ} (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi)
    (hR : 0 < R) (ht : 0 < t) :
    ∫ r in Ioi R, Real.exp (r * t * Real.cos θ) * r⁻¹ ≤
      (R ^ 2 * Real.cos θ ^ 2)⁻¹ * t ^ (-2 : ℝ) := by
  obtain ⟨_, hcos⟩ := sin_pos_cos_neg hθ₁ hθ₂
  set a := -Real.cos θ * t; have ha : 0 < a := mul_pos (neg_pos.mpr hcos) ht
  obtain ⟨hg_int, hg_val⟩ := integrableOn_and_integral_rpow_mul_exp_Ioi (γ := 2) two_pos ha
  have hsub : Ioi R ⊆ Ioi 0 := fun _ hr ↦ hR.trans hr
  have h1 := setIntegral_exp_mul_pow_inv_le (t := t) (c := Real.cos θ) hR 1
    ((hg_int.mono_set hsub).const_mul (R ^ 2)⁻¹) fun r hr ↦ by
      have hinv : r⁻¹ ≤ (R ^ 2)⁻¹ * r := (inv_le_iff_one_le_mul₀ (hR.trans hr)).mpr <| by
        have : R ^ 2 ≤ r * r := by nlinarith [hr.le]
        nlinarith [inv_mul_cancel₀ (sq_pos_of_pos hR).ne', inv_nonneg.mpr (sq_nonneg R)]
      rw [pow_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
        show r * t * Real.cos θ = -a * r by dsimp [a]; ring, mul_comm (Real.exp _)]
      exact (mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le).trans_eq (by ring)
  simp only [pow_one] at h1; refine h1.trans ?_; rw [integral_const_mul]
  have h2 := (setIntegral_sub_Ioi_le hsub hg_int fun _ hr ↦
    mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le).trans_eq hg_val
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  rw [gamma_two, one_mul, Real.rpow_neg ha.le, Real.rpow_two, Real.rpow_neg ht.le, Real.rpow_two]
  dsimp [a]; field_simp [hcos.ne, ht.ne', hR.ne']

/-- Tail ray integral bound for $e^{r t \cos\theta} r^{-2}$ over $(R, \infty)$. -/
theorem integral_Ioi_exp_mul_inv_sq_tail_le {θ R t : ℝ} (hθ₁ : Real.pi / 2 < θ)
    (hθ₂ : θ < Real.pi) (hR : 0 < R) (ht : 0 < t) :
    ∫ r in Ioi R, Real.exp (r * t * Real.cos θ) * (r ^ 2)⁻¹ ≤
      (R ^ 2)⁻¹ * (-Real.cos θ)⁻¹ * t⁻¹ := by
  obtain ⟨_, hcos⟩ := sin_pos_cos_neg hθ₁ hθ₂
  set s := Real.cos θ * t; have hs : s < 0 := mul_neg_of_neg_of_pos hcos ht
  refine (setIntegral_exp_mul_pow_inv_le (t := t) (c := Real.cos θ) hR 2
    ((integrableOn_exp_mul_Ioi hs R).const_mul (R ^ 2)⁻¹) fun r hr ↦ by
      rw [show r * t * Real.cos θ = s * r by dsimp [s]; ring, mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (sq_pos_of_pos hR) (by nlinarith [hr.le])) (Real.exp_pos _).le).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (integral_Ioi_exp_mul_le hs hR.le) (by positivity)).trans_eq ?_
  dsimp [s]; field_simp [hcos.ne, ht.ne', hR.ne']

/-- Tail ray integral bound for $e^{r t \cos\theta} r^{-3}$ over $(R, \infty)$. -/
theorem integral_Ioi_exp_mul_inv_cube_tail_le {θ R t : ℝ} (hθ₁ : Real.pi / 2 < θ)
    (hθ₂ : θ < Real.pi) (hR : 0 < R) (ht : 0 ≤ t) :
    ∫ r in Ioi R, Real.exp (r * t * Real.cos θ) * (r ^ 3)⁻¹ ≤ (2 * R ^ 2)⁻¹ := by
  obtain ⟨_, hcos⟩ := sin_pos_cos_neg hθ₁ hθ₂
  refine (setIntegral_exp_mul_pow_inv_le (t := t) (c := Real.cos θ) hR 3
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hR) fun r hr ↦ by
      have hr₀ := hR.trans hr
      rw [show (r ^ 3)⁻¹ = r ^ (-3 : ℝ) by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr₀.le, Real.rpow_natCast]]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hr₀.le _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr₀.le ht) hcos.le))).trans ?_
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hR,
    show (-3 : ℝ) + 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR.le, Real.rpow_natCast]
  exact le_of_eq (by push_cast; field_simp [hR.ne'])

private lemma arc_const_integral_le {θ M : ℝ} (hθ : 0 ≤ θ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (-θ) θ)) (hle : ∀ φ ∈ Icc (-θ) θ, f φ ≤ M) :
    ∫ φ in Icc (-θ) θ, f φ ≤ 2 * θ * M := by
  refine (setIntegral_mono_on hf (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    measurableSet_Icc hle).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (by linarith)]; ring

private lemma truncatedArc_combine {θ κ R B_ray M_arc : ℝ} {g : ℂ → ℝ} (hθ : 0 ≤ θ)
    (h_ray : ∀ φ, Real.cos φ = Real.cos θ →
      ∫ r in Icc κ R, g (hankelRayPoint φ r) ≤ B_ray)
    (h_arc_int : IntegrableOn (fun φ ↦ κ * g (hankelArcPoint κ φ)) (Icc (-θ) θ))
    (h_arc : ∀ φ ∈ Icc (-θ) θ, κ * g (hankelArcPoint κ φ) ≤ M_arc) :
    truncatedHankelContourArcIntegral θ κ R g ≤ 2 * B_ray + 2 * θ * M_arc := by
  rw [truncatedHankelContourArcIntegral_def]
  exact (add_le_add_three (h_ray (-θ) (Real.cos_neg θ))
    (arc_const_integral_le hθ h_arc_int h_arc) (h_ray θ rfl)).trans_eq (by ring)

private lemma exp_hankelArc_le {κ φ t T : ℝ} (hκ : 0 < κ) (ht₀ : 0 ≤ t) (htT : t ≤ T) :
    Real.exp (κ * t * Real.cos φ) ≤ Real.exp (κ * T) :=
  Real.exp_le_exp.mpr <| (mul_le_of_le_one_right (by positivity) (Real.cos_le_one φ)).trans
    (by nlinarith)

private lemma integral_Icc_inv_eq_log {κ R : ℝ} (hκ : 0 < κ) (hκR : κ ≤ R) :
    ∫ r in Icc κ R, r⁻¹ = Real.log (R / κ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hκR,
    integral_inv_of_pos hκ (hκ.trans_le hκR)]

/-- Monotonicity of nonnegative arclength integrals from $\Gamma_{\theta,\kappa}^R$ to
$\Gamma_{\theta,\kappa}$. -/
lemma truncatedHankelContourArcIntegral_le_hankelContourArcIntegral {θ κ R : ℝ} {g : ℂ → ℝ}
    (hnn : ∀ z, 0 ≤ g z) (h_lo : IntegrableOn (fun r ↦ g (hankelRayPoint (-θ) r)) (Ici κ))
    (h_hi : IntegrableOn (fun r ↦ g (hankelRayPoint θ r)) (Ici κ)) :
    truncatedHankelContourArcIntegral θ κ R g ≤ hankelContourArcIntegral θ κ g := by
  rw [truncatedHankelContourArcIntegral_def, hankelContourArcIntegral_def]
  exact add_le_add_three
    (setIntegral_mono_set h_lo (Eventually.of_forall fun _ ↦ hnn _)
      (Eventually.of_forall Icc_subset_Ici_self)) le_rfl
    (setIntegral_mono_set h_hi (Eventually.of_forall fun _ ↦ hnn _)
      (Eventually.of_forall Icc_subset_Ici_self))

/-- Fixed-contour arclength bound for $\|e^{zt}\| \|z\|^{\gamma - 1}$ ($\gamma > 0$,
$0 < t \le T$). -/
theorem hankelContourArcIntegral_exp_mul_rpow_le {θ κ T γ t : ℝ} (hκ : 0 < κ)
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) (hγ : 0 < γ) (ht₀ : 0 < t) (htT : t ≤ T) :
    hankelContourArcIntegral θ κ (fun z ↦ ‖_root_.Complex.exp (z * (t : ℂ))‖ * ‖z‖ ^ (γ - 1)) ≤
      2 * (Real.Gamma γ * (-Real.cos θ) ^ (-γ) + θ * (κ * T) ^ γ) *
        Real.exp (κ * t) * t ^ (-γ) := by
  have hcos : 0 < -Real.cos θ := neg_pos.mpr (sin_pos_cos_neg hθ₁ hθ₂).2
  set a := -Real.cos θ * t; have ha : 0 < a := mul_pos hcos ht₀
  obtain ⟨h_gamma_int, h_gamma_val⟩ := integrableOn_and_integral_rpow_mul_exp_Ioi hγ ha
  have h_ray : ∀ φ, Real.cos φ = Real.cos θ →
      ∫ r in Ici κ,
          ‖_root_.Complex.exp (hankelRayPoint φ r * (t : ℂ))‖ * ‖hankelRayPoint φ r‖ ^ (γ - 1) ≤
        Real.Gamma γ * (-Real.cos θ) ^ (-γ) * Real.exp (κ * t) * t ^ (-γ) := fun φ hφ ↦ by
    rw [setIntegral_congr_fun measurableSet_Ici (g := fun r ↦ r ^ (γ - 1) * Real.exp (-a * r))
      (fun r hr ↦ by
        rw [norm_exp_hankelRayPoint_mul, hφ, norm_hankelRayPoint φ (hκ.le.trans hr), mul_comm]
        congr 2; dsimp [a]; ring)]
    have h1 := (setIntegral_sub_Ioi_le (s := Ici κ) (fun _ hr ↦ hκ.trans_le hr) h_gamma_int
      fun _ hr ↦ mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le).trans_eq h_gamma_val
    rw [Real.mul_rpow hcos.le ht₀.le] at h1
    have hG := (Real.Gamma_pos_of_pos hγ).le
    have hexp : 1 ≤ Real.exp (κ * t) := Real.one_le_exp (by positivity)
    exact h1.trans <| (by linarith : Real.Gamma γ * ((-Real.cos θ) ^ (-γ) * t ^ (-γ)) ≤
      Real.Gamma γ * (-Real.cos θ) ^ (-γ) * 1 * t ^ (-γ)).trans (by gcongr)
  have h_arc_int : IntegrableOn (fun φ ↦
      κ * (‖_root_.Complex.exp (hankelArcPoint κ φ * (t : ℂ))‖ * ‖hankelArcPoint κ φ‖ ^ (γ - 1)))
      (Icc (-θ) θ) :=
    (continuous_const.mul ((continuous_norm_exp_hankelArcPoint_mul κ t).mul
      ((continuous_norm.comp (continuous_hankelArcPoint κ)).rpow_const fun φ ↦ Or.inl (by
        rw [Function.comp_apply, norm_hankelArcPoint φ hκ.le]; exact hκ.ne')))).integrableOn_Icc
  have h_arc : ∀ φ ∈ Icc (-θ) θ,
      κ * (‖_root_.Complex.exp (hankelArcPoint κ φ * (t : ℂ))‖ * ‖hankelArcPoint κ φ‖ ^ (γ - 1)) ≤
        (κ * T) ^ γ * Real.exp (κ * t) * t ^ (-γ) := fun φ _ ↦ by
    rw [norm_exp_hankelArcPoint_mul, norm_hankelArcPoint φ hκ.le]
    have hκpow : κ * κ ^ (γ - 1) = κ ^ γ := by
      simpa [Real.rpow_one] using (Real.rpow_add hκ 1 (γ - 1)).symm
    have ht1 : 1 ≤ T ^ γ * t ^ (-γ) := by
      rw [Real.rpow_neg ht₀.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos ht₀ γ)]
      exact Real.rpow_le_rpow ht₀.le htT hγ.le
    refine ((show κ * (Real.exp (κ * t * Real.cos φ) * κ ^ (γ - 1)) =
        κ ^ γ * Real.exp (κ * t * Real.cos φ) by rw [← hκpow]; ring).trans_le <|
      (mul_le_mul_of_nonneg_left (exp_hankelArc_le hκ ht₀.le le_rfl)
        (Real.rpow_nonneg hκ.le _)).trans <| (mul_one _).symm.trans_le <|
      mul_le_mul_of_nonneg_left ht1 (by positivity)).trans_eq
      (by rw [Real.mul_rpow hκ.le (ht₀.le.trans htT)]; ring)
  rw [hankelContourArcIntegral_def]
  exact (add_le_add_three (h_ray (-θ) (Real.cos_neg θ))
    (arc_const_integral_le (by linarith [Real.pi_pos]) h_arc_int h_arc) (h_ray θ rfl)).trans_eq
    (by ring)

/-- Rescaled Hankel contour arclength bound on $\Gamma_{\theta, \kappa T / t}$ ($\gamma > 0$). -/
theorem hankelContourArcIntegral_exp_mul_rpow_rescaled_le {θ κ T γ t : ℝ} (hκ : 0 < κ)
    (hT : 0 < T) (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) (hγ : 0 < γ) (ht : 0 < t) :
    hankelContourArcIntegral θ (κ * T / t)
        (fun z ↦ ‖_root_.Complex.exp (z * (t : ℂ))‖ * ‖z‖ ^ (γ - 1)) ≤
      2 * (Real.Gamma γ * (-Real.cos θ) ^ (-γ) + θ * (κ * T) ^ γ) *
        Real.exp (κ * T) * t ^ (-γ) := by
  simpa [div_mul_cancel₀ _ ht.ne'] using hankelContourArcIntegral_exp_mul_rpow_le
    (div_pos (mul_pos hκ hT) ht) hθ₁ hθ₂ hγ ht le_rfl

private lemma truncatedHankelContourArcIntegral_exp_mul_rpow_le {θ κ R T γ t : ℝ} (hκ : 0 < κ)
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) (hγ : 0 < γ) (ht₀ : 0 < t) (htT : t ≤ T) :
    truncatedHankelContourArcIntegral θ κ R
        (fun z ↦ ‖_root_.Complex.exp (z * (t : ℂ))‖ * ‖z‖ ^ (γ - 1)) ≤
      2 * (Real.Gamma γ * (-Real.cos θ) ^ (-γ) + θ * (κ * T) ^ γ) *
        Real.exp (κ * T) * t ^ (-γ) := by
  have hcos_pos : 0 < -Real.cos θ := neg_pos.mpr (sin_pos_cos_neg hθ₁ hθ₂).2
  have hray : ∀ φ, Real.cos φ = Real.cos θ → IntegrableOn
      (fun r ↦ ‖_root_.Complex.exp (hankelRayPoint φ r * (t : ℂ))‖ * ‖hankelRayPoint φ r‖ ^ (γ - 1))
      (Ici κ) := fun φ hφ ↦
    ((integrableOn_and_integral_rpow_mul_exp_Ioi hγ (mul_pos hcos_pos ht₀)).1.mono_set
      fun _ hr ↦ hκ.trans_le hr).congr_fun (fun r hr ↦ by
        rw [norm_exp_hankelRayPoint_mul, hφ, norm_hankelRayPoint φ (hκ.le.trans hr),
          mul_comm (Real.exp _), show r * t * Real.cos θ = -(-Real.cos θ * t) * r by ring])
      measurableSet_Ici
  refine (truncatedHankelContourArcIntegral_le_hankelContourArcIntegral (fun _ ↦ by positivity)
    (hray (-θ) (Real.cos_neg θ)) (hray θ rfl)).trans <|
    (hankelContourArcIntegral_exp_mul_rpow_le hκ hθ₁ hθ₂ hγ ht₀ htT).trans ?_
  have hθ₀ : 0 ≤ θ := by linarith [Real.pi_pos]
  have hT₀ := ht₀.le.trans htT; have hG := (Real.Gamma_pos_of_pos hγ).le
  have hexp : Real.exp (κ * t) ≤ Real.exp (κ * T) := Real.exp_le_exp.mpr (by nlinarith); gcongr

/-- Truncated Hankel contour arclength bound for $p = 1$ on $0 < t \le T$. -/
theorem truncatedHankelContourArcIntegral_exp_mul_norm_le {θ κ R T t : ℝ} (hκ : 0 < κ)
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) (ht₀ : 0 < t) (htT : t ≤ T) :
    truncatedHankelContourArcIntegral θ κ R (fun z ↦ ‖_root_.Complex.exp (z * (t : ℂ))‖ * ‖z‖) ≤
      2 * ((Real.cos θ ^ 2)⁻¹ + θ * (κ * T) ^ 2) * Real.exp (κ * T) * t ^ (-2 : ℝ) := by
  have hcos := (sin_pos_cos_neg hθ₁ hθ₂).2
  have h := truncatedHankelContourArcIntegral_exp_mul_rpow_le (R := R) hκ hθ₁ hθ₂ two_pos ht₀ htT
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at h
  simpa [gamma_two, Real.rpow_neg (neg_pos.mpr hcos).le, Real.rpow_two] using h

/-- Scale-invariant truncated Hankel contour arclength bound for $p = 1$ under $\kappa t \le c$. -/
theorem truncatedHankelContourArcIntegral_exp_mul_norm_le_of_mul_le {θ κ R c t : ℝ} (hκ : 0 < κ)
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) (ht₀ : 0 < t) (hκt : κ * t ≤ c) :
    truncatedHankelContourArcIntegral θ κ R (fun z ↦ ‖_root_.Complex.exp (z * (t : ℂ))‖ * ‖z‖) ≤
      2 * ((Real.cos θ ^ 2)⁻¹ + θ * c ^ 2) * Real.exp c * t ^ (-2 : ℝ) := by
  refine (truncatedHankelContourArcIntegral_exp_mul_norm_le (R := R) hκ hθ₁ hθ₂ ht₀ le_rfl).trans ?_
  have hθ₀ : 0 ≤ θ := by linarith [Real.pi_pos]
  have hsq : (κ * t) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by positivity) hκt 2
  have hexp : Real.exp (κ * t) ≤ Real.exp c := Real.exp_le_exp.mpr hκt; gcongr

/-- Truncated Hankel contour arclength bound for $p = 0$ on $0 < t \le T$. -/
theorem truncatedHankelContourArcIntegral_exp_le {θ κ R T t : ℝ} (hκ : 0 < κ)
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) (ht₀ : 0 < t) (htT : t ≤ T) :
    truncatedHankelContourArcIntegral θ κ R (fun z ↦ ‖_root_.Complex.exp (z * (t : ℂ))‖) ≤
      2 * ((-Real.cos θ)⁻¹ + θ * (κ * T)) * Real.exp (κ * T) * t⁻¹ := by
  have h := truncatedHankelContourArcIntegral_exp_mul_rpow_le (R := R) hκ hθ₁ hθ₂ one_pos ht₀ htT
  simpa [Real.Gamma_one, Real.rpow_neg_one] using h

private lemma continuousOn_exp_mul_inv_ray {κ R φ t : ℝ} (hκ : 0 < κ) : ContinuousOn
    (fun r ↦ ‖_root_.Complex.exp (hankelRayPoint φ r * (t : ℂ))‖ * ‖hankelRayPoint φ r‖⁻¹)
    (Icc κ R) :=
  (continuous_norm.comp (_root_.Complex.continuous_exp.comp
    ((continuous_hankelRayPoint φ).mul continuous_const))).continuousOn.mul <|
    (continuous_norm.comp (continuous_hankelRayPoint φ)).continuousOn.inv₀ fun r hr ↦ by
      rw [Function.comp_apply, norm_hankelRayPoint φ (hκ.le.trans hr.1)]
      exact (hκ.trans_le hr.1).ne'

private lemma arc_exp_mul_inv_bound {θ κ T t : ℝ} (hκ : 0 < κ) (ht₀ : 0 ≤ t) (htT : t ≤ T) :
    IntegrableOn
      (fun φ ↦
        κ * (‖_root_.Complex.exp (hankelArcPoint κ φ * (t : ℂ))‖ * ‖hankelArcPoint κ φ‖⁻¹))
      (Icc (-θ) θ) ∧
    ∀ φ ∈ Icc (-θ) θ,
      κ * (‖_root_.Complex.exp (hankelArcPoint κ φ * (t : ℂ))‖ * ‖hankelArcPoint κ φ‖⁻¹) ≤
        Real.exp (κ * T) := by
  refine ⟨(continuous_const.mul ((continuous_norm_exp_hankelArcPoint_mul κ t).mul
    ((continuous_norm.comp (continuous_hankelArcPoint κ)).inv₀ fun φ ↦ by
      rw [Function.comp_apply, norm_hankelArcPoint φ hκ.le]; exact hκ.ne'))).integrableOn_Icc,
    fun φ _ ↦ ?_⟩
  rw [norm_exp_hankelArcPoint_mul, norm_hankelArcPoint φ hκ.le,
    mul_comm (Real.exp _), ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
  exact exp_hankelArc_le hκ ht₀ htT

/-- Uniform truncated Hankel contour arclength bound for $p = -1$ under $c_0 \le \kappa t$. -/
theorem truncatedHankelContourArcIntegral_exp_mul_inv_norm_le {θ κ R T c₀ t : ℝ} (hκ : 0 < κ)
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) (hc₀ : 0 < c₀) (ht₀ : 0 < t) (htT : t ≤ T)
    (hκt : c₀ ≤ κ * t) :
    truncatedHankelContourArcIntegral θ κ R (fun z ↦ ‖_root_.Complex.exp (z * (t : ℂ))‖ * ‖z‖⁻¹) ≤
      2 * ((c₀ * (-Real.cos θ))⁻¹ + θ * Real.exp (κ * T)) := by
  have hcos := (sin_pos_cos_neg hθ₁ hθ₂).2
  have hs : Real.cos θ * t < 0 := mul_neg_of_neg_of_pos hcos ht₀
  obtain ⟨h_arc_int, h_arc⟩ := arc_exp_mul_inv_bound (θ := θ) hκ ht₀.le htT
  refine (truncatedArc_combine (B_ray := (c₀ * (-Real.cos θ))⁻¹) (M_arc := Real.exp (κ * T))
    (by linarith [Real.pi_pos]) (fun φ hφ ↦ ?_) h_arc_int h_arc).trans_eq (by ring)
  have hsub : Icc κ R ⊆ Ioi 0 := fun _ hr ↦ hκ.trans_le hr.1
  refine (setIntegral_mono_on (continuousOn_exp_mul_inv_ray hκ).integrableOn_Icc
    (((integrableOn_exp_mul_Ioi hs 0).mono_set hsub).const_mul κ⁻¹) measurableSet_Icc fun r hr ↦ by
      rw [norm_exp_hankelRayPoint_mul, hφ, norm_hankelRayPoint φ (hκ.le.trans hr.1),
        mul_comm (Real.exp _), show r * t * Real.cos θ = (Real.cos θ * t) * r by ring]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hκ hr.1) (Real.exp_pos _).le).trans ?_
  rw [integral_const_mul]
  have h2 := (setIntegral_sub_Ioi_le hsub (integrableOn_exp_mul_Ioi hs 0)
    fun _ _ ↦ (Real.exp_pos _).le).trans (integral_Ioi_exp_mul_le hs le_rfl)
  have hcp := neg_pos.mpr hcos
  exact ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq
    (by rw [← neg_mul, mul_inv, mul_inv, mul_inv]; ring)).trans <|
    inv_anti₀ (mul_pos hc₀ hcp) (mul_le_mul_of_nonneg_right hκt hcp.le)

/-- Explicit logarithmic upper bound on $\Gamma_{\theta,\kappa}^R$ for $p = -1$ and
$0 < \kappa \le R$. -/
theorem truncatedHankelContourArcIntegral_exp_mul_inv_norm_le_log {θ κ R T t : ℝ} (hκ : 0 < κ)
    (hθ₁ : Real.pi / 2 < θ) (hθ₂ : θ < Real.pi) (ht₀ : 0 ≤ t) (htT : t ≤ T) (hκR : κ ≤ R) :
    truncatedHankelContourArcIntegral θ κ R (fun z ↦ ‖_root_.Complex.exp (z * (t : ℂ))‖ * ‖z‖⁻¹) ≤
      2 * Real.log (R / κ) + 2 * θ * Real.exp (κ * T) := by
  obtain ⟨_, hcos⟩ := sin_pos_cos_neg hθ₁ hθ₂
  obtain ⟨h_arc_int, h_arc⟩ := arc_exp_mul_inv_bound (θ := θ) hκ ht₀ htT
  refine truncatedArc_combine (B_ray := Real.log (R / κ))
    (M_arc := Real.exp (κ * T)) (by linarith [Real.pi_pos]) (fun φ hφ ↦ ?_) h_arc_int h_arc
  rw [← integral_Icc_inv_eq_log hκ hκR]
  refine setIntegral_mono_on (continuousOn_exp_mul_inv_ray hκ).integrableOn_Icc
    (continuousOn_inv₀.mono fun r (hr : r ∈ Icc κ _) ↦ (hκ.trans_le hr.1).ne').integrableOn_Icc
    measurableSet_Icc fun r hr ↦ ?_
  have hr₀ := hκ.trans_le hr.1; rw [norm_exp_hankelRayPoint_mul, hφ, norm_hankelRayPoint φ hr₀.le]
  exact mul_le_of_le_one_left (inv_nonneg.mpr hr₀.le) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr₀.le ht₀) hcos.le))

/-- Sharpness logarithmic lower bound on the truncated Hankel ray integral for $0 < \kappa \le R$
and $t \ge 0$. -/
theorem integral_Icc_exp_mul_inv_ge_log {θ κ R t : ℝ} (hκ : 0 < κ) (hθ₁ : Real.pi / 2 < θ)
    (hθ₂ : θ < Real.pi) (ht : 0 ≤ t) (hκR : κ ≤ R) :
    Real.exp (R * t * Real.cos θ) * Real.log (R / κ) ≤
      ∫ r in Icc κ R, Real.exp (r * t * Real.cos θ) * r⁻¹ := by
  obtain ⟨_, hcos⟩ := sin_pos_cos_neg hθ₁ hθ₂
  have h_inv : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc κ R) :=
    continuousOn_inv₀.mono fun r hr ↦ (hκ.trans_le hr.1).ne'
  have h_exp : ContinuousOn (fun r : ℝ ↦ Real.exp (r * t * Real.cos θ)) (Icc κ R) :=
    (Real.continuous_exp.comp
      ((continuous_id.mul continuous_const).mul continuous_const)).continuousOn
  have h_mono := setIntegral_mono_on
    (h_inv.const_mul (Real.exp (R * t * Real.cos θ))).integrableOn_Icc (μ := volume)
    (h_exp.mul h_inv).integrableOn_Icc measurableSet_Icc fun r hr ↦ by
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (inv_nonneg.mpr (hκ.trans_le hr.1).le)
    rw [mul_assoc R, mul_assoc r]
    exact mul_le_mul_of_nonpos_right hr.2 (mul_nonpos_of_nonneg_of_nonpos ht hcos.le)
  rwa [integral_const_mul, integral_Icc_inv_eq_log hκ hκR] at h_mono

/-- Vertical strip point $z(y) = \sigma + i y$. -/
def verticalStripPoint (σ y : ℝ) : ℂ := (σ : ℂ) + (y : ℂ) * _root_.Complex.I

lemma verticalStripPoint_def (σ y : ℝ) :
    verticalStripPoint σ y = (σ : ℂ) + (y : ℂ) * _root_.Complex.I := by rfl

/-- Parameterization $\zeta(y) = e^{-(\sigma + i y)\tau}$ of $|\zeta| = e^{-\tau \sigma}$. -/
noncomputable def cauchyCirclePoint (σ τ y : ℝ) : ℂ :=
  _root_.Complex.exp (-(verticalStripPoint σ y * (τ : ℂ)))

lemma cauchyCirclePoint_def (σ τ y : ℝ) :
    cauchyCirclePoint σ τ y = _root_.Complex.exp (-(verticalStripPoint σ y * (τ : ℂ))) := by rfl

@[simp, grind =]
lemma norm_cauchyCirclePoint (σ τ y : ℝ) :
    ‖cauchyCirclePoint σ τ y‖ = Real.exp (-τ * σ) := by
  rw [cauchyCirclePoint_def, verticalStripPoint_def, _root_.Complex.norm_exp]
  congr 1; simp [_root_.Complex.mul_re]; ring

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Parameterized Cauchy circle integral
$\frac{1}{2\pi i} \int_{|\zeta| = e^{-\tau \sigma}} \zeta^{-n - 1} F(\zeta)\,d\zeta$. -/
noncomputable def cauchyCircleIntegral (σ τ : ℝ) (n : ℕ) (F : ℂ → H) : H :=
  (2 * Real.pi * _root_.Complex.I)⁻¹ • ∫ y in Icc (-(Real.pi / τ)) (Real.pi / τ),
    ((cauchyCirclePoint σ τ y ^ (n + 1))⁻¹ *
      (_root_.Complex.I * (τ : ℂ) * cauchyCirclePoint σ τ y)) • F (cauchyCirclePoint σ τ y)

lemma cauchyCircleIntegral_def (σ τ : ℝ) (n : ℕ) (F : ℂ → H) :
    cauchyCircleIntegral σ τ n F =
      (2 * Real.pi * _root_.Complex.I)⁻¹ • ∫ y in Icc (-(Real.pi / τ)) (Real.pi / τ),
        ((cauchyCirclePoint σ τ y ^ (n + 1))⁻¹ *
          (_root_.Complex.I * (τ : ℂ) * cauchyCirclePoint σ τ y)) •
          F (cauchyCirclePoint σ τ y) := by rfl

/-- Parameterized vertical strip integral
$\frac{1}{2\pi i} \int_{\sigma - i\pi/\tau}^{\sigma + i\pi/\tau} G(z)\,dz$. -/
noncomputable def verticalStripContourIntegral (σ τ : ℝ) (G : ℂ → H) : H :=
  (2 * Real.pi * _root_.Complex.I)⁻¹ •
    ∫ y in Icc (-(Real.pi / τ)) (Real.pi / τ), _root_.Complex.I • G (verticalStripPoint σ y)

lemma verticalStripContourIntegral_def (σ τ : ℝ) (G : ℂ → H) :
    verticalStripContourIntegral σ τ G =
      (2 * Real.pi * _root_.Complex.I)⁻¹ •
        ∫ y in Icc (-(Real.pi / τ)) (Real.pi / τ),
          _root_.Complex.I • G (verticalStripPoint σ y) := by rfl

/-- Change of variables $\zeta = e^{-z\tau}$ from the Cauchy circle integral to the vertical strip
contour integral at abscissa $\sigma$. -/
theorem cauchyCircleIntegral_eq_verticalStripContourIntegral (σ τ : ℝ) (n : ℕ) (F : ℂ → H) :
    cauchyCircleIntegral σ τ n F = verticalStripContourIntegral σ τ (fun z ↦
      (_root_.Complex.exp (z * (((n : ℝ) * τ : ℝ) : ℂ)) * (τ : ℂ)) •
        F (_root_.Complex.exp (-(z * (τ : ℂ))))) := by
  rw [cauchyCircleIntegral_def, verticalStripContourIntegral_def]
  congr 2 with y; rw [cauchyCirclePoint_def, smul_smul]; congr 1; set z := verticalStripPoint σ y
  have hpow : (_root_.Complex.exp (-(z * (τ : ℂ))) ^ n)⁻¹ =
      _root_.Complex.exp (z * (((n : ℝ) * τ : ℝ) : ℂ)) := by
    rw [← Complex.exp_natCast_mul, ← _root_.Complex.exp_neg]; congr 1; push_cast; ring
  rw [pow_succ, mul_inv, mul_assoc, mul_left_comm (_root_.Complex.exp (-(z * (τ : ℂ))))⁻¹,
    inv_mul_cancel₀ (_root_.Complex.exp_ne_zero _), mul_one, hpow]; ring

end ContourEstimates

end PaperLib.Complex
