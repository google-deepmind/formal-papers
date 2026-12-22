module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# The Grushin Operator, Anisotropic Dilations, and Pointwise Calculus

On the split Euclidean space `ℝ^{N₁} × ℝ^{N₂}`, represented directly as
`EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)`, the Grushin operator of degeneracy
parameter `s ≥ 0` is the second-order degenerate elliptic differential operator
`Δ_s u (x, y) = Δ_x u (x, y) + ‖x‖ ^ (2 * s) * Δ_y u (x, y)`, associated with the horizontal
vector fields `∂_{x_i}` and `‖x‖ ^ s ∂_{y_j}` and the anisotropic dilation group
`δ_r (x, y) = (r • x, r ^ (1 + s) • y)` of homogeneous dimension `N_s = N₁ + (1 + s) * N₂`.

This file defines the homogeneous dimension, anisotropic dilations, Korányi–Grushin homogeneous
gauge, anisotropic Grushin boxes, Grushin gradient, bilinear energy form, squared gradient norm,
and Grushin Laplacian, and establishes their scaling, volume, continuity, compact-support,
Leibniz, chain-rule, local-maximum, and benchmark properties.

## Main definitions

* `PaperLib.PDE.grushinHomogeneousDim`: the homogeneous dimension `N₁ + (1 + s) * N₂`.
* `PaperLib.PDE.grushinDilate`, `PaperLib.PDE.grushinDilateCLE`: the anisotropic dilation
  `(x, y) ↦ (r • x, r ^ (1 + s) • y)` and its continuous linear equivalence for `0 < r`.
* `PaperLib.PDE.grushinGauge`: the `1`-homogeneous Grushin gauge
  `(‖x‖ ^ (2 * (s + 1)) + ‖y‖ ^ 2) ^ (1 / (2 * (s + 1)))`.
* `PaperLib.PDE.grushinBox`: the anisotropic open box `B(0, R) × B(0, R ^ (1 + s))`.
* `PaperLib.PDE.grushinGrad`, `PaperLib.PDE.grushinInner`, `PaperLib.PDE.grushinGradSq`,
  `PaperLib.PDE.grushinLaplacian`: the Grushin gradient, symmetric energy density, squared gradient
  norm, and degenerate elliptic Laplacian `Δ_s`.

## Main results

* `PaperLib.PDE.volume_real_grushinBox_eq`, `PaperLib.PDE.le_grushinGauge_of_notMem_grushinBox`,
  `PaperLib.PDE.grushinGauge_le_of_mem_grushinBox`: Lebesgue volume scaling and gauge comparison
  bounds for `grushinBox`.
* `PaperLib.PDE.continuous_grushinInner`, `PaperLib.PDE.continuous_grushinGradSq`,
  `PaperLib.PDE.continuous_grushinLaplacian`: global continuity for `0 ≤ s`.
* `PaperLib.PDE.grushinLaplacian_comp_grushinDilate`,
  `PaperLib.PDE.grushinGradSq_comp_grushinDilate`, `PaperLib.PDE.integral_comp_grushinDilate`:
  degree-`2` homogeneity under `δ_r` and Lebesgue Jacobian scaling `r ^ (-N_s)`.
* `PaperLib.PDE.grushinLaplacian_mul`, `PaperLib.PDE.grushinGradSq_mul`,
  `PaperLib.PDE.grushinInner_rpow_pos`, `PaperLib.PDE.grushinLaplacian_rpow_pos`,
  `PaperLib.PDE.grushinLaplacian_nonpos_of_isLocalMax`: Leibniz rules, power rules, and the
  second-derivative local-maximum test for `Δ_s`.
* `PaperLib.PDE.grushinLaplacian_norm_sq_zero`, `PaperLib.PDE.grushinLaplacian_snd_norm_sq`:
  isotropic (`s = 0`) and degenerate-locus (`x = 0`) benchmark witnesses.

## References

* B. Franchi, C. E. Gutiérrez, and R. L. Wheeden, *Weighted Sobolev-Poincaré inequalities for
  Grushin type operators*, Comm. Partial Differential Equations 19 (1994), DOI:
  `10.1080/03605309408821025`.
* R. Monti and D. Morbidelli, *Kelvin transform for Grushin operators and critical semilinear
  equations*, Duke Math. J. 131 (2006), DOI: `10.1215/s0012-7094-05-13115-5`.
* L. D'Ambrosio and S. Lucente, *Nonlinear Liouville theorems for Grushin and Tricomi operators*,
  J. Differential Equations 193 (2003), DOI: `10.1016/s0022-0396(03)00138-4`.
* M. Bramanti, *An Invitation to Hypoelliptic Operators and Hörmander's Vector Fields*,
  SpringerBriefs in Mathematics, Springer, Cham, 2014, DOI: `10.1007/978-3-319-02087-7`.
* Mtiri Foued, *Liouville type theorems for stable solutions of the weighted system involving
  the Grushin operator with negative exponents*, arXiv:2505.05637 (2025) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace

/-! ### Homogeneous dimension and anisotropic dilations -/

section Dilation

/-- The homogeneous dimension `N_s = N₁ + (1 + s) * N₂` of `ℝ^{N₁} × ℝ^{N₂}` with respect to
the Grushin dilation `(x, y) ↦ (r • x, r ^ (1 + s) • y)`. -/
@[expose] def grushinHomogeneousDim (N₁ N₂ : ℕ) (s : ℝ) : ℝ :=
  (N₁ : ℝ) + (1 + s) * (N₂ : ℝ)

/-- Definitional unfolding of `grushinHomogeneousDim`. -/
theorem grushinHomogeneousDim_def (N₁ N₂ : ℕ) (s : ℝ) :
    grushinHomogeneousDim N₁ N₂ s = (N₁ : ℝ) + (1 + s) * (N₂ : ℝ) :=
  rfl

@[simp, grind =]
theorem grushinHomogeneousDim_zero (N₁ N₂ : ℕ) :
    grushinHomogeneousDim N₁ N₂ 0 = (N₁ : ℝ) + (N₂ : ℝ) := by
  simp [grushinHomogeneousDim_def]

/-- For `0 ≤ s`, the Grushin homogeneous dimension is nonnegative. -/
theorem grushinHomogeneousDim_nonneg {N₁ N₂ : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ grushinHomogeneousDim N₁ N₂ s := by
  rw [grushinHomogeneousDim_def]
  positivity

/-- For `0 < N₁ + N₂` and `0 ≤ s`, the Grushin homogeneous dimension `N_s` is strictly
positive. -/
theorem grushinHomogeneousDim_pos {N₁ N₂ : ℕ} {s : ℝ} (hN : 0 < N₁ + N₂) (hs : 0 ≤ s) :
    0 < grushinHomogeneousDim N₁ N₂ s := by
  rw [grushinHomogeneousDim_def]
  rcases Nat.eq_zero_or_pos N₁ with rfl | hN₁
  · have hN₂ : 0 < N₂ := by omega
    have : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr hN₂
    positivity
  · have : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr hN₁
    have h2 : 0 ≤ (1 + s) * (N₂ : ℝ) := by positivity
    linarith

/-- The anisotropic Grushin dilation `δ_r(x, y) = (r • x, r ^ (1 + s) • y)` on
`EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)`. -/
@[expose] def grushinDilate {N₁ N₂ : ℕ} (s r : ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) :=
  (r • z.1, (r ^ (1 + s)) • z.2)

/-- Definitional unfolding of `grushinDilate`. -/
theorem grushinDilate_def {N₁ N₂ : ℕ} (s r : ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinDilate s r z = (r • z.1, (r ^ (1 + s)) • z.2) := rfl

@[simp, grind =] theorem grushinDilate_fst {N₁ N₂ : ℕ} (s r : ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    (grushinDilate s r z).1 = r • z.1 := rfl

@[simp, grind =] theorem grushinDilate_snd {N₁ N₂ : ℕ} (s r : ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    (grushinDilate s r z).2 = (r ^ (1 + s)) • z.2 := rfl

@[simp, grind =] theorem grushinDilate_one {N₁ N₂ : ℕ} (s : ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinDilate s 1 z = z := by
  ext <;> simp [grushinDilate_def]

/-- Multiplicative semigroup law for `grushinDilate` at nonnegative dilation factors. -/
theorem grushinDilate_mul {N₁ N₂ : ℕ} {s r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinDilate s (r₁ * r₂) z = grushinDilate s r₁ (grushinDilate s r₂ z) := by
  ext <;> simp [grushinDilate_def, mul_smul, Real.mul_rpow hr₁ hr₂]

/-- For `0 < r`, the anisotropic Grushin dilation `grushinDilate s r` bundled as a continuous
linear equivalence of `EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)`. -/
@[expose] def grushinDilateCLE {N₁ N₂ : ℕ} (s : ℝ) {r : ℝ} (hr : 0 < r) :
    (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (r ^ (1 + s)) (Real.rpow_pos_of_pos hr _).ne'))

@[simp, grind =] theorem grushinDilateCLE_apply {N₁ N₂ : ℕ} (s : ℝ) {r : ℝ} (hr : 0 < r)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinDilateCLE s hr z = grushinDilate s r z := rfl

@[simp, grind =] theorem grushinDilateCLE_symm_apply {N₁ N₂ : ℕ} (s : ℝ) {r : ℝ} (hr : 0 < r)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    (grushinDilateCLE s hr).symm z = grushinDilate s r⁻¹ z := by
  rw [ContinuousLinearEquiv.symm_apply_eq, grushinDilateCLE_apply]
  have hrs : (r ^ (1 + s)) * (r⁻¹) ^ (1 + s) = 1 := by
    rw [← Real.mul_rpow hr.le (inv_nonneg.mpr hr.le), mul_inv_cancel₀ hr.ne', Real.one_rpow]
  ext
  · simp [grushinDilate_def, smul_smul, mul_inv_cancel₀ hr.ne']
  · simp [grushinDilate_def, smul_smul, hrs]

end Dilation

/-! ### Homogeneous Grushin gauge and anisotropic boxes -/

section GaugeAndBox

/-- The Korányi–Grushin homogeneous gauge
`‖z‖_s = (‖z.1‖ ^ (2 * (s + 1)) + ‖z.2‖ ^ 2) ^ (1 / (2 * (s + 1)))` on
`EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)`. -/
@[expose] def grushinGauge {N₁ N₂ : ℕ} (s : ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) : ℝ :=
  (‖z.1‖ ^ (2 * (s + 1)) + ‖z.2‖ ^ 2) ^ (1 / (2 * (s + 1)))

/-- Definitional unfolding of `grushinGauge`. -/
theorem grushinGauge_def {N₁ N₂ : ℕ} (s : ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinGauge s z = (‖z.1‖ ^ (2 * (s + 1)) + ‖z.2‖ ^ 2) ^ (1 / (2 * (s + 1))) := rfl

/-- The Grushin gauge is everywhere nonnegative. -/
theorem grushinGauge_nonneg {N₁ N₂ : ℕ} (s : ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    0 ≤ grushinGauge s z := by rw [grushinGauge_def]; positivity

/-- Raising `grushinGauge s z` to the power `2 * (s + 1)` recovers
`‖z.1‖ ^ (2 * (s + 1)) + ‖z.2‖ ^ 2` when `0 ≤ s`. -/
theorem grushinGauge_rpow_two_mul_add_one {N₁ N₂ : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    (grushinGauge s z) ^ (2 * (s + 1)) = ‖z.1‖ ^ (2 * (s + 1)) + ‖z.2‖ ^ 2 := by
  have hexp : (2 : ℝ) * (s + 1) ≠ 0 := by positivity
  rw [grushinGauge_def, ← Real.rpow_mul (by positivity), one_div_mul_cancel hexp, Real.rpow_one]

/-- For `0 ≤ s`, `grushinGauge s z = 0` if and only if `z = 0`. -/
theorem grushinGauge_eq_zero_iff {N₁ N₂ : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)} :
    grushinGauge s z = 0 ↔ z = 0 := by
  have hexp : (0 : ℝ) < 2 * (s + 1) := by positivity
  rw [grushinGauge_def, Real.rpow_eq_zero (by positivity) (one_div_ne_zero hexp.ne')]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 : ‖z.1‖ ^ (2 * (s + 1)) = 0 := by
      nlinarith [Real.rpow_nonneg (norm_nonneg z.1) (2 * (s + 1)), sq_nonneg ‖z.2‖]
    have h2 : ‖z.2‖ ^ 2 = 0 := by linarith
    exact Prod.ext (norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hexp.ne').mp h1))
      (norm_eq_zero.mp (sq_eq_zero_iff.mp h2))
  · rintro rfl; simp [Real.zero_rpow hexp.ne']

/-- The Grushin gauge is `1`-homogeneous with respect to `grushinDilate` for `0 ≤ s` and
`0 ≤ r`. -/
theorem grushinGauge_grushinDilate {N₁ N₂ : ℕ} {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinGauge s (grushinDilate s r z) = r * grushinGauge s z := by
  have hexp : (0 : ℝ) < 2 * (s + 1) := by positivity
  rw [grushinGauge_def, grushinGauge_def, grushinDilate_fst, grushinDilate_snd, norm_smul,
    norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr,
    abs_of_nonneg (Real.rpow_nonneg hr _), Real.mul_rpow hr (norm_nonneg _), mul_pow]
  have hr2 : (r ^ (1 + s)) ^ 2 = r ^ (2 * (s + 1)) := by
    rw [← Real.rpow_natCast (r ^ (1 + s)) 2, ← Real.rpow_mul hr]; congr 1; ring
  rw [hr2, ← mul_add, Real.mul_rpow (Real.rpow_nonneg hr _) (by positivity),
    ← Real.rpow_mul hr, mul_one_div_cancel hexp.ne', Real.rpow_one]

/-- The open anisotropic Grushin box `B(0, R) × B(0, R ^ (1 + s))` in
`EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)`. -/
@[expose] def grushinBox (N₁ N₂ : ℕ) (s R : ℝ) :
    Set (EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :=
  Metric.ball 0 R ×ˢ Metric.ball 0 (R ^ (1 + s))

/-- Definitional unfolding of `grushinBox`. -/
theorem grushinBox_def (N₁ N₂ : ℕ) (s R : ℝ) :
    grushinBox N₁ N₂ s R = Metric.ball 0 R ×ˢ Metric.ball 0 (R ^ (1 + s)) := rfl

@[simp, grind =] theorem mem_grushinBox {N₁ N₂ : ℕ} {s R : ℝ}
    {z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)} :
    z ∈ grushinBox N₁ N₂ s R ↔ ‖z.1‖ < R ∧ ‖z.2‖ < R ^ (1 + s) := by simp [grushinBox_def]

/-- Every Grushin box `grushinBox N₁ N₂ s R` is an open set. -/
theorem isOpen_grushinBox (N₁ N₂ : ℕ) (s R : ℝ) : IsOpen (grushinBox N₁ N₂ s R) :=
  isOpen_ball.prod isOpen_ball

/-- Monotonicity of `grushinBox N₁ N₂ s r` in the radius `r ≥ 0` when `0 ≤ s`. -/
theorem grushinBox_subset_grushinBox {N₁ N₂ : ℕ} {s r₁ r₂ : ℝ}
    (hs : 0 ≤ s) (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    grushinBox N₁ N₂ s r₁ ⊆ grushinBox N₁ N₂ s r₂ := fun _ hz ↦ by
  rw [mem_grushinBox] at hz ⊢
  exact ⟨hz.1.trans_le hr, hz.2.trans_le (Real.rpow_le_rpow hr₁ hr (by linarith))⟩

/-- Anisotropic dilation `grushinDilate s r` (`0 < r`) maps `grushinBox N₁ N₂ s R` (`0 < R`) onto
`grushinBox N₁ N₂ s (r * R)`. -/
theorem image_grushinDilate_grushinBox {N₁ N₂ : ℕ} {s r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    grushinDilate s r '' grushinBox N₁ N₂ s R = grushinBox N₁ N₂ s (r * R) := by
  have hrs : 0 < r ^ (1 + s) := Real.rpow_pos_of_pos hr _
  ext z; constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_grushinBox] at hw ⊢
    refine ⟨?_, ?_⟩
    · rw [grushinDilate_fst, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_lt_mul_of_pos_left hw.1 hr
    · rw [grushinDilate_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hrs,
        Real.mul_rpow hr.le hR.le]
      exact mul_lt_mul_of_pos_left hw.2 hrs
  · intro hz; rw [mem_grushinBox] at hz
    refine ⟨grushinDilate s r⁻¹ z, ?_, by simpa using (grushinDilateCLE s hr).apply_symm_apply z⟩
    rw [mem_grushinBox]
    refine ⟨?_, ?_⟩
    · rw [grushinDilate_fst, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      exact (inv_mul_lt_iff₀ hr).mpr hz.1
    · rw [grushinDilate_snd, norm_smul, Real.norm_eq_abs, Real.inv_rpow hr.le,
        abs_of_pos (inv_pos.mpr hrs)]
      exact (inv_mul_lt_iff₀ hrs).mpr (by simpa [Real.mul_rpow hr.le hR.le] using hz.2)

/-- Real Lebesgue volume scaling of `grushinBox N₁ N₂ s R` for `0 < R`:
`volume.real (grushinBox N₁ N₂ s R) = volume.real (grushinBox N₁ N₂ s 1) * R ^ N_s`. -/
theorem volume_real_grushinBox_eq {N₁ N₂ : ℕ} {s R : ℝ} (hR : 0 < R) :
    volume.real (grushinBox N₁ N₂ s R) =
      volume.real (grushinBox N₁ N₂ s 1) * R ^ grushinHomogeneousDim N₁ N₂ s := by
  have hRs : 0 < R ^ (1 + s) := Real.rpow_pos_of_pos hR _
  have hprod (r : ℝ) : volume.real (grushinBox N₁ N₂ s r) =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin N₁)) r) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin N₂)) (r ^ (1 + s))) := by
    rw [grushinBox_def, Measure.real, Measure.volume_eq_prod, Measure.prod_prod,
      ENNReal.toReal_mul, Measure.real, Measure.real]
  have hb1 : volume.real (ball (0 : EuclideanSpace ℝ (Fin N₁)) R) =
      R ^ N₁ * volume.real (ball (0 : EuclideanSpace ℝ (Fin N₁)) 1) := by
    rw [Measure.real, Measure.addHaar_ball_of_pos _ _ hR, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hR.le _), finrank_euclideanSpace, Fintype.card_fin,
      Measure.real]
  have hb2 : volume.real (ball (0 : EuclideanSpace ℝ (Fin N₂)) (R ^ (1 + s))) =
      (R ^ (1 + s)) ^ N₂ * volume.real (ball (0 : EuclideanSpace ℝ (Fin N₂)) 1) := by
    rw [Measure.real, Measure.addHaar_ball_of_pos _ _ hRs, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hRs.le _), finrank_euclideanSpace, Fintype.card_fin,
      Measure.real]
  have hexp : R ^ N₁ * (R ^ (1 + s)) ^ N₂ = R ^ grushinHomogeneousDim N₁ N₂ s := by
    rw [← Real.rpow_natCast R N₁, ← Real.rpow_natCast (R ^ (1 + s)) N₂,
      ← Real.rpow_mul hR.le, ← Real.rpow_add hR, grushinHomogeneousDim_def]
  rw [hprod R, hprod 1, Real.one_rpow, hb1, hb2]
  linear_combination (volume.real (ball (0 : EuclideanSpace ℝ (Fin N₁)) 1) *
    volume.real (ball (0 : EuclideanSpace ℝ (Fin N₂)) 1)) * hexp

/-- Every Grushin box of positive radius has strictly positive finite Lebesgue volume. -/
theorem volume_real_grushinBox_pos {N₁ N₂ : ℕ} {s R : ℝ} (hR : 0 < R) :
    0 < volume.real (grushinBox N₁ N₂ s R) := by
  have hRs : 0 < R ^ (1 + s) := Real.rpow_pos_of_pos hR _
  rw [grushinBox_def, Measure.real, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
  exact mul_pos
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hR).ne' measure_ball_lt_top.ne)
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hRs).ne' measure_ball_lt_top.ne)

/-- Any point outside `grushinBox N₁ N₂ s R` has Grushin gauge at least `R` (for `0 ≤ s` and
`0 ≤ R`). -/
theorem le_grushinGauge_of_notMem_grushinBox {N₁ N₂ : ℕ} {s R : ℝ}
    {z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)}
    (hs : 0 ≤ s) (hR : 0 ≤ R) (hz : z ∉ grushinBox N₁ N₂ s R) :
    R ≤ grushinGauge s z := by
  rcases hR.eq_or_lt with rfl | _
  · exact grushinGauge_nonneg s z
  have hexp : (0 : ℝ) < 2 * (s + 1) := by positivity
  have hr2 : (R ^ (1 + s)) ^ 2 = R ^ (2 * (s + 1)) := by
    rw [← Real.rpow_natCast (R ^ (1 + s)) 2, ← Real.rpow_mul hR]; congr 1; ring
  rw [mem_grushinBox, not_and_or, not_lt, not_lt] at hz
  have hpow : R ^ (2 * (s + 1)) ≤ ‖z.1‖ ^ (2 * (s + 1)) + ‖z.2‖ ^ 2 := by
    rcases hz with hz1 | hz2
    · exact (Real.rpow_le_rpow hR hz1 hexp.le).trans (le_add_of_nonneg_right (sq_nonneg _))
    · exact (hr2 ▸ pow_le_pow_left₀ (Real.rpow_nonneg hR _) hz2 2).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _))
  calc
    R = (R ^ (2 * (s + 1))) ^ (1 / (2 * (s + 1))) := by
      rw [← Real.rpow_mul hR, mul_one_div_cancel hexp.ne', Real.rpow_one]
    _ ≤ grushinGauge s z := by
      rw [grushinGauge_def]; exact Real.rpow_le_rpow (by positivity) hpow (by positivity)

/-- Any point inside `grushinBox N₁ N₂ s R` has Grushin gauge at most
`2 ^ (1 / (2 * (s + 1))) * R` (for `0 ≤ s` and `0 ≤ R`). -/
theorem grushinGauge_le_of_mem_grushinBox {N₁ N₂ : ℕ} {s R : ℝ}
    {z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)}
    (hs : 0 ≤ s) (hR : 0 ≤ R) (hz : z ∈ grushinBox N₁ N₂ s R) :
    grushinGauge s z ≤ (2 : ℝ) ^ (1 / (2 * (s + 1))) * R := by
  rw [mem_grushinBox] at hz
  have hexp : (0 : ℝ) < 2 * (s + 1) := by positivity
  have hr2 : (R ^ (1 + s)) ^ 2 = R ^ (2 * (s + 1)) := by
    rw [← Real.rpow_natCast (R ^ (1 + s)) 2, ← Real.rpow_mul hR]; congr 1; ring
  have h1 : ‖z.1‖ ^ (2 * (s + 1)) ≤ R ^ (2 * (s + 1)) :=
    Real.rpow_le_rpow (norm_nonneg _) hz.1.le hexp.le
  have h2 : ‖z.2‖ ^ 2 ≤ R ^ (2 * (s + 1)) :=
    (pow_le_pow_left₀ (norm_nonneg _) hz.2.le 2).trans_eq hr2
  calc
    grushinGauge s z ≤ (2 * R ^ (2 * (s + 1))) ^ (1 / (2 * (s + 1))) := by
      rw [grushinGauge_def]; exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    _ = (2 : ℝ) ^ (1 / (2 * (s + 1))) * R := by
      rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hR _), ← Real.rpow_mul hR,
        mul_one_div_cancel hexp.ne', Real.rpow_one]

end GaugeAndBox

/-! ### Grushin gradient, energy inner product, squared gradient, and Laplacian -/

section Operators

/-- The Grushin gradient `∇_s u (x, y) = (∇_x u (x, y), ‖x‖ ^ s • ∇_y u (x, y))` on
`EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)`. -/
@[expose] def grushinGrad {N₁ N₂ : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) :=
  (∇ (fun x ↦ u (x, z.2)) z.1, (‖z.1‖ ^ s) • ∇ (fun y ↦ u (z.1, y)) z.2)

/-- Definitional unfolding of `grushinGrad`. -/
theorem grushinGrad_def {N₁ N₂ : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinGrad s u z =
      (∇ (fun x ↦ u (x, z.2)) z.1, (‖z.1‖ ^ s) • ∇ (fun y ↦ u (z.1, y)) z.2) := rfl

@[simp, grind =] theorem grushinGrad_fst {N₁ N₂ : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    (grushinGrad s u z).1 = ∇ (fun x ↦ u (x, z.2)) z.1 := rfl

@[simp, grind =] theorem grushinGrad_snd {N₁ N₂ : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    (grushinGrad s u z).2 = (‖z.1‖ ^ s) • ∇ (fun y ↦ u (z.1, y)) z.2 := rfl

/-- The pointwise Grushin energy inner product
`⟪∇_x u, ∇_x v⟫ + ‖x‖ ^ (2 * s) * ⟪∇_y u, ∇_y v⟫`. -/
@[expose] def grushinInner {N₁ N₂ : ℕ} (s : ℝ)
    (u v : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) : ℝ :=
  ⟪∇ (fun x ↦ u (x, z.2)) z.1, ∇ (fun x ↦ v (x, z.2)) z.1⟫_ℝ +
    ‖z.1‖ ^ (2 * s) * ⟪∇ (fun y ↦ u (z.1, y)) z.2, ∇ (fun y ↦ v (z.1, y)) z.2⟫_ℝ

/-- Definitional unfolding of `grushinInner`. -/
theorem grushinInner_def {N₁ N₂ : ℕ} (s : ℝ)
    (u v : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinInner s u v z =
      ⟪∇ (fun x ↦ u (x, z.2)) z.1, ∇ (fun x ↦ v (x, z.2)) z.1⟫_ℝ +
        ‖z.1‖ ^ (2 * s) * ⟪∇ (fun y ↦ u (z.1, y)) z.2, ∇ (fun y ↦ v (z.1, y)) z.2⟫_ℝ := rfl

/-- The squared norm of the Grushin gradient `|∇_s u|² = ‖∇_x u‖² + ‖x‖ ^ (2 * s) * ‖∇_y u‖²`. -/
@[expose] def grushinGradSq {N₁ N₂ : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) : ℝ :=
  ‖∇ (fun x ↦ u (x, z.2)) z.1‖ ^ 2 + ‖z.1‖ ^ (2 * s) * ‖∇ (fun y ↦ u (z.1, y)) z.2‖ ^ 2

/-- Definitional unfolding of `grushinGradSq`. -/
theorem grushinGradSq_def {N₁ N₂ : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinGradSq s u z =
      ‖∇ (fun x ↦ u (x, z.2)) z.1‖ ^ 2 + ‖z.1‖ ^ (2 * s) * ‖∇ (fun y ↦ u (z.1, y)) z.2‖ ^ 2 := rfl

/-- The Grushin Laplacian `Δ_s u (x, y) = Δ_x u (x, y) + ‖x‖ ^ (2 * s) * Δ_y u (x, y)`. -/
@[expose] def grushinLaplacian {N₁ N₂ : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) : ℝ :=
  Δ (fun x ↦ u (x, z.2)) z.1 + ‖z.1‖ ^ (2 * s) * Δ (fun y ↦ u (z.1, y)) z.2

/-- Definitional unfolding of `grushinLaplacian`. -/
theorem grushinLaplacian_def {N₁ N₂ : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinLaplacian s u z =
      Δ (fun x ↦ u (x, z.2)) z.1 + ‖z.1‖ ^ (2 * s) * Δ (fun y ↦ u (z.1, y)) z.2 := rfl

/-- The squared Grushin gradient `grushinGradSq s u z` is everywhere nonnegative. -/
theorem grushinGradSq_nonneg {N₁ N₂ : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    0 ≤ grushinGradSq s u z := by rw [grushinGradSq_def]; positivity

/-- Symmetry of the Grushin energy inner product `grushinInner`. -/
theorem grushinInner_comm {N₁ N₂ : ℕ} (s : ℝ)
    (u v : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinInner s u v z = grushinInner s v u z := by
  simp only [grushinInner_def, real_inner_comm]

@[simp, grind =] theorem grushinInner_self_eq_grushinGradSq {N₁ N₂ : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinInner s u u z = grushinGradSq s u z := by
  simp only [grushinInner_def, grushinGradSq_def, real_inner_self_eq_norm_sq]

/-- Cauchy–Schwarz and Young's inequality for `grushinInner`: for `0 < ε`,
`2 * |grushinInner s u v z| ≤ ε * grushinGradSq s u z + ε⁻¹ * grushinGradSq s v z`. -/
theorem two_mul_abs_grushinInner_le {N₁ N₂ : ℕ} {s ε : ℝ}
    {u v : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    {z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)} (hε : 0 < ε) :
    2 * |grushinInner s u v z| ≤ ε * grushinGradSq s u z + ε⁻¹ * grushinGradSq s v z := by
  have hyoung (a b : ℝ) : 2 * (a * b) ≤ ε * a ^ 2 + ε⁻¹ * b ^ 2 := by
    have hsq : 0 ≤ (ε * a - b) ^ 2 := sq_nonneg (ε * a - b)
    have hmul : 0 ≤ ε * (ε * a ^ 2 + ε⁻¹ * b ^ 2 - 2 * (a * b)) := by
      have : ε * (ε * a ^ 2 + ε⁻¹ * b ^ 2 - 2 * (a * b)) = (ε * a - b) ^ 2 := by
        field_simp
        ring
      linarith
    have := nonneg_of_mul_nonneg_right hmul hε
    linarith
  rw [grushinInner_def, grushinGradSq_def, grushinGradSq_def]
  set gx_u := ∇ (fun x ↦ u (x, z.2)) z.1
  set gx_v := ∇ (fun x ↦ v (x, z.2)) z.1
  set gy_u := ∇ (fun y ↦ u (z.1, y)) z.2
  set gy_v := ∇ (fun y ↦ v (z.1, y)) z.2
  set w := ‖z.1‖ ^ (2 * s)
  have hw : 0 ≤ w := Real.rpow_nonneg (norm_nonneg _) _
  have habs :
      |⟪gx_u, gx_v⟫_ℝ + w * ⟪gy_u, gy_v⟫_ℝ| ≤
        ‖gx_u‖ * ‖gx_v‖ + w * (‖gy_u‖ * ‖gy_v‖) := by
    calc
      |⟪gx_u, gx_v⟫_ℝ + w * ⟪gy_u, gy_v⟫_ℝ|
        ≤ |⟪gx_u, gx_v⟫_ℝ| + |w * ⟪gy_u, gy_v⟫_ℝ| := abs_add_le _ _
      _ = |⟪gx_u, gx_v⟫_ℝ| + w * |⟪gy_u, gy_v⟫_ℝ| := by rw [abs_mul, abs_of_nonneg hw]
      _ ≤ ‖gx_u‖ * ‖gx_v‖ + w * (‖gy_u‖ * ‖gy_v‖) := by
        gcongr
        · exact abs_real_inner_le_norm _ _
        · exact abs_real_inner_le_norm _ _
  have hx := hyoung ‖gx_u‖ ‖gx_v‖
  have hy := mul_le_mul_of_nonneg_left (hyoung ‖gy_u‖ ‖gy_v‖) hw
  linarith

/-! ### Continuity and compact support of slice operators -/

private theorem continuous_gradient_fst_slice {N₁ N₂ : ℕ}
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (fun z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
      ∇ (fun x ↦ u (x, z.2)) z.1) := by
  have hud := hu.differentiable one_ne_zero
  have hfun : (fun z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
      ∇ (fun x ↦ u (x, z.2)) z.1) = fun z ↦ (toDual ℝ (EuclideanSpace ℝ (Fin N₁))).symm
        ((fderiv ℝ u z).comp (ContinuousLinearMap.inl ℝ _ _)) := by
    funext z
    have hc : HasFDerivAt (fun x ↦ u (x, z.2))
        ((fderiv ℝ u z).comp (ContinuousLinearMap.inl ℝ _ _)) z.1 :=
      (hud z).hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
    rw [gradient, hc.fderiv]
  rw [hfun]
  exact (toDual ℝ _).symm.continuous.comp
    ((hu.continuous_fderiv one_ne_zero).clm_comp continuous_const)

private theorem continuous_gradient_snd_slice {N₁ N₂ : ℕ}
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (fun z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
      ∇ (fun y ↦ u (z.1, y)) z.2) := by
  have hud := hu.differentiable one_ne_zero
  have hfun : (fun z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
      ∇ (fun y ↦ u (z.1, y)) z.2) = fun z ↦ (toDual ℝ (EuclideanSpace ℝ (Fin N₂))).symm
        ((fderiv ℝ u z).comp (ContinuousLinearMap.inr ℝ _ _)) := by
    funext z
    have hc : HasFDerivAt (fun y ↦ u (z.1, y))
        ((fderiv ℝ u z).comp (ContinuousLinearMap.inr ℝ _ _)) z.2 :=
      (hud z).hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
    rw [gradient, hc.fderiv]
  rw [hfun]
  exact (toDual ℝ _).symm.continuous.comp
    ((hu.continuous_fderiv one_ne_zero).clm_comp continuous_const)

private theorem continuous_laplacian_fst_slice {N₁ N₂ : ℕ}
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (fun z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
      Δ (fun x ↦ u (x, z.2)) z.1) := by
  have hu1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hud : Differentiable ℝ u := (hu.of_le one_le_two).differentiable one_ne_zero
  have hu1d : Differentiable ℝ (fderiv ℝ u) := hu1.differentiable one_ne_zero
  let inlL := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin N₁)) (EuclideanSpace ℝ (Fin N₂))
  let compInl : ((EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin N₁) →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ _ _ ℝ).flip inlL
  have hfun : (fun z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
      Δ (fun x ↦ u (x, z.2)) z.1) =
      fun z ↦ TauCeti.traceL (compInl.comp ((fderiv ℝ (fderiv ℝ u) z).comp inlL)) := by
    funext z; rw [TauCeti.laplacian_eq_traceL]; congr 1
    have hf1 : fderiv ℝ (fun x ↦ u (x, z.2)) = fun x ↦ compInl (fderiv ℝ u (x, z.2)) := by
      ext x v
      exact DFunLike.congr_fun
        ((hud (x, z.2)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x z.2)).fderiv v
    have hf2 : HasFDerivAt (fun x ↦ compInl (fderiv ℝ u (x, z.2)))
        (compInl.comp ((fderiv ℝ (fderiv ℝ u) z).comp inlL)) z.1 :=
      compInl.hasFDerivAt.comp z.1
        ((hu1d z).hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2))
    rw [hf1, hf2.fderiv]
  rw [hfun]
  exact TauCeti.traceL.continuous.comp
    (continuous_const.clm_comp ((hu1.continuous_fderiv one_ne_zero).clm_comp continuous_const))

private theorem continuous_laplacian_snd_slice {N₁ N₂ : ℕ}
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (fun z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
      Δ (fun y ↦ u (z.1, y)) z.2) := by
  have hu1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hud : Differentiable ℝ u := (hu.of_le one_le_two).differentiable one_ne_zero
  have hu1d : Differentiable ℝ (fderiv ℝ u) := hu1.differentiable one_ne_zero
  let inrL := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin N₁)) (EuclideanSpace ℝ (Fin N₂))
  let compInr : ((EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin N₂) →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ _ _ ℝ).flip inrL
  have hfun : (fun z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
      Δ (fun y ↦ u (z.1, y)) z.2) =
      fun z ↦ TauCeti.traceL (compInr.comp ((fderiv ℝ (fderiv ℝ u) z).comp inrL)) := by
    funext z; rw [TauCeti.laplacian_eq_traceL]; congr 1
    have hf1 : fderiv ℝ (fun y ↦ u (z.1, y)) = fun y ↦ compInr (fderiv ℝ u (z.1, y)) := by
      ext y v
      exact DFunLike.congr_fun
        ((hud (z.1, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 y)).fderiv v
    have hf2 : HasFDerivAt (fun y ↦ compInr (fderiv ℝ u (z.1, y)))
        (compInr.comp ((fderiv ℝ (fderiv ℝ u) z).comp inrL)) z.2 :=
      compInr.hasFDerivAt.comp z.2
        ((hu1d z).hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2))
    rw [hf1, hf2.fderiv]
  rw [hfun]
  exact TauCeti.traceL.continuous.comp
    (continuous_const.clm_comp ((hu1.continuous_fderiv one_ne_zero).clm_comp continuous_const))

/-- For `0 ≤ s` and a `C¹` function `u`, the Grushin gradient `grushinGrad s u` is continuous on
`ℝ^{N₁} × ℝ^{N₂}`. -/
theorem continuous_grushinGrad {N₁ N₂ : ℕ} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    (hs : 0 ≤ s) (hu : ContDiff ℝ 1 u) :
    Continuous (grushinGrad s u) := by
  have hw : Continuous (fun z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
      ‖z.1‖ ^ s) := (continuous_norm.comp continuous_fst).rpow_const fun _ ↦ Or.inr hs
  exact (continuous_gradient_fst_slice hu).prodMk (hw.smul (continuous_gradient_snd_slice hu))

/-- For `0 ≤ s` and `C¹` functions `u, v`, the Grushin energy density `grushinInner s u v` is
continuous on `ℝ^{N₁} × ℝ^{N₂}` (including along `x = 0`). -/
theorem continuous_grushinInner {N₁ N₂ : ℕ} {s : ℝ}
    {u v : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    (hs : 0 ≤ s) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    Continuous (grushinInner s u v) := by
  have hw : Continuous (fun z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
      ‖z.1‖ ^ (2 * s)) :=
    (continuous_norm.comp continuous_fst).rpow_const fun _ ↦ Or.inr (mul_nonneg zero_le_two hs)
  exact ((continuous_gradient_fst_slice hu).inner (continuous_gradient_fst_slice hv)).add
    (hw.mul ((continuous_gradient_snd_slice hu).inner (continuous_gradient_snd_slice hv)))

/-- For `0 ≤ s` and a `C¹` function `u`, the squared Grushin gradient `grushinGradSq s u` is
continuous on `ℝ^{N₁} × ℝ^{N₂}`. -/
theorem continuous_grushinGradSq {N₁ N₂ : ℕ} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    (hs : 0 ≤ s) (hu : ContDiff ℝ 1 u) :
    Continuous (grushinGradSq s u) := by
  have hEq : grushinGradSq s u = grushinInner s u u :=
    funext fun z ↦ (grushinInner_self_eq_grushinGradSq s u z).symm
  exact hEq ▸ continuous_grushinInner hs hu hu

/-- For `0 ≤ s` and a `C²` function `u`, the Grushin Laplacian `grushinLaplacian s u` is
continuous on `ℝ^{N₁} × ℝ^{N₂}` (including along the degenerate locus `x = 0`). -/
theorem continuous_grushinLaplacian {N₁ N₂ : ℕ} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    (hs : 0 ≤ s) (hu : ContDiff ℝ 2 u) :
    Continuous (grushinLaplacian s u) := by
  have hw : Continuous (fun z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
      ‖z.1‖ ^ (2 * s)) :=
    (continuous_norm.comp continuous_fst).rpow_const fun _ ↦ Or.inr (mul_nonneg zero_le_two hs)
  exact (continuous_laplacian_fst_slice hu).add (hw.mul (continuous_laplacian_snd_slice hu))

private theorem gradient_fst_eq_zero_of_notMem_tsupport {N₁ N₂ : ℕ}
    {φ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    {z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)} (hz : z ∉ tsupport φ) :
    ∇ (fun x ↦ φ (x, z.2)) z.1 = 0 :=
  TauCeti.gradient_of_notMem_tsupport <| notMem_tsupport_iff_eventuallyEq.mpr <|
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hz)

private theorem gradient_snd_eq_zero_of_notMem_tsupport {N₁ N₂ : ℕ}
    {φ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    {z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)} (hz : z ∉ tsupport φ) :
    ∇ (fun y ↦ φ (z.1, y)) z.2 = 0 :=
  TauCeti.gradient_of_notMem_tsupport <| notMem_tsupport_iff_eventuallyEq.mpr <|
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hz)

private theorem laplacian_fst_eq_zero_of_notMem_tsupport {N₁ N₂ : ℕ}
    {φ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    {z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)} (hz : z ∉ tsupport φ) :
    Δ (fun x ↦ φ (x, z.2)) z.1 = 0 := by
  have hslice : (fun x ↦ φ (x, z.2)) =ᶠ[𝓝 z.1] fun _ ↦ (0 : ℝ) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hz)
  simpa using (laplacian_congr_nhds hslice).eq_of_nhds

private theorem laplacian_snd_eq_zero_of_notMem_tsupport {N₁ N₂ : ℕ}
    {φ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    {z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)} (hz : z ∉ tsupport φ) :
    Δ (fun y ↦ φ (z.1, y)) z.2 = 0 := by
  have hslice : (fun y ↦ φ (z.1, y)) =ᶠ[𝓝 z.2] fun _ ↦ (0 : ℝ) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp hz)
  simpa using (laplacian_congr_nhds hslice).eq_of_nhds

/-- If `φ` has compact support, then `grushinGrad s φ` has compact support. -/
theorem hasCompactSupport_grushinGrad {N₁ N₂ : ℕ} (s : ℝ)
    {φ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (grushinGrad s φ) :=
  hφ.mono' fun _ hz ↦ by_contra fun hnot ↦ hz (by
    simp [grushinGrad_def, gradient_fst_eq_zero_of_notMem_tsupport hnot,
      gradient_snd_eq_zero_of_notMem_tsupport hnot])

/-- If `φ` has compact support, then `grushinInner s u φ` has compact support for any `u`. -/
theorem hasCompactSupport_grushinInner_right {N₁ N₂ : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    {φ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (grushinInner s u φ) :=
  hφ.mono' fun _ hz ↦ by_contra fun hnot ↦ hz (by
    simp [grushinInner_def, gradient_fst_eq_zero_of_notMem_tsupport hnot,
      gradient_snd_eq_zero_of_notMem_tsupport hnot])

/-- If `φ` has compact support, then `grushinInner s φ v` has compact support for any `v`. -/
theorem hasCompactSupport_grushinInner_left {N₁ N₂ : ℕ} (s : ℝ)
    {φ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ} (hφ : HasCompactSupport φ)
    (v : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ) :
    HasCompactSupport (grushinInner s φ v) :=
  funext (grushinInner_comm s φ v) ▸ hasCompactSupport_grushinInner_right s v hφ

/-- If `φ` has compact support, then `grushinGradSq s φ` has compact support. -/
theorem hasCompactSupport_grushinGradSq {N₁ N₂ : ℕ} (s : ℝ)
    {φ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (grushinGradSq s φ) :=
  (funext fun z ↦ (grushinInner_self_eq_grushinGradSq s φ z).symm) ▸
    hasCompactSupport_grushinInner_right s φ hφ

/-- If `φ` has compact support, then `grushinLaplacian s φ` has compact support. -/
theorem hasCompactSupport_grushinLaplacian {N₁ N₂ : ℕ} (s : ℝ)
    {φ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (grushinLaplacian s φ) :=
  hφ.mono' fun _ hz ↦ by_contra fun hnot ↦ hz (by
    simp [grushinLaplacian_def, laplacian_fst_eq_zero_of_notMem_tsupport hnot,
      laplacian_snd_eq_zero_of_notMem_tsupport hnot])

/-! ### Dilation homogeneity and Jacobian scaling -/

private theorem gradient_comp_smul_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (g : E → ℝ) (x : E) :
    ∇ (fun w ↦ g (c • w)) x = c • ∇ g (c • x) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [gradient]
  · let e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
    have hf : fderiv ℝ (g ∘ e) x = (fderiv ℝ g (e x)).comp (e : E →L[ℝ] E) :=
      e.comp_right_fderiv (f := g) (x := x)
    have hEq : (fderiv ℝ g (e x)).comp (e : E →L[ℝ] E) = c • fderiv ℝ g (c • x) := by
      ext v
      simp [e]
    change ∇ (g ∘ e) x = c • ∇ g (c • x)
    rw [gradient, hf, hEq, map_smul, gradient]

/-- Degree-`2` homogeneity of `grushinLaplacian` with respect to `grushinDilate s r` (`0 < r`). -/
theorem grushinLaplacian_comp_grushinDilate {N₁ N₂ : ℕ} {s r : ℝ} (hr : 0 < r)
    (u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinLaplacian s (fun w ↦ u (grushinDilate s r w)) z =
      r ^ 2 * grushinLaplacian s u (grushinDilate s r z) := by
  rw [grushinLaplacian_def, grushinLaplacian_def]
  simp only [grushinDilate_def]
  have hx := congrFun (TauCeti.laplacian_comp_smul_right r
    (fun x ↦ u (x, (r ^ (1 + s)) • z.2))) z.1
  have hy := congrFun (TauCeti.laplacian_comp_smul_right (r ^ (1 + s))
    (fun y ↦ u (r • z.1, y))) z.2
  dsimp only [smul_eq_mul] at hx hy
  rw [hx, hy, norm_smul, Real.norm_eq_abs, abs_of_pos hr, Real.mul_rpow hr.le (norm_nonneg _)]
  have hrpow : (r ^ (1 + s)) ^ 2 = r ^ 2 * r ^ (2 * s) := by
    rw [← Real.rpow_natCast (r ^ (1 + s)) 2, ← Real.rpow_mul hr.le,
      show (1 + s) * (2 : ℕ) = 2 + 2 * s by push_cast; ring,
      Real.rpow_add hr, Real.rpow_two]
  rw [hrpow]
  ring

/-- Degree-`2` homogeneity of `grushinGradSq` with respect to `grushinDilate s r` (`0 < r`). -/
theorem grushinGradSq_comp_grushinDilate {N₁ N₂ : ℕ} {s r : ℝ} (hr : 0 < r)
    (u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinGradSq s (fun w ↦ u (grushinDilate s r w)) z =
      r ^ 2 * grushinGradSq s u (grushinDilate s r z) := by
  have hrs : 0 < r ^ (1 + s) := Real.rpow_pos_of_pos hr _
  rw [grushinGradSq_def, grushinGradSq_def]
  simp only [grushinDilate_def]
  have hx := gradient_comp_smul_right r (fun x ↦ u (x, (r ^ (1 + s)) • z.2)) z.1
  have hy := gradient_comp_smul_right (r ^ (1 + s)) (fun y ↦ u (r • z.1, y)) z.2
  rw [hx, hy, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hr, abs_of_pos hrs, mul_pow, mul_pow, Real.mul_rpow hr.le (norm_nonneg _)]
  have hrpow : (r ^ (1 + s)) ^ 2 = r ^ 2 * r ^ (2 * s) := by
    rw [← Real.rpow_natCast (r ^ (1 + s)) 2, ← Real.rpow_mul hr.le,
      show (1 + s) * (2 : ℕ) = 2 + 2 * s by push_cast; ring,
      Real.rpow_add hr, Real.rpow_two]
  rw [hrpow]
  ring

/-- Lebesgue change-of-variables scaling for `grushinDilate s r` (`0 < r`):
`∫ z, f (grushinDilate s r z) = r ^ (-grushinHomogeneousDim N₁ N₂ s) * ∫ z, f z`. -/
theorem integral_comp_grushinDilate {N₁ N₂ : ℕ} {s r : ℝ} (hr : 0 < r)
    (f : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ) :
    ∫ z, f (grushinDilate s r z) = r ^ (-grushinHomogeneousDim N₁ N₂ s) * ∫ z, f z := by
  have hrs : 0 < r ^ (1 + s) := Real.rpow_pos_of_pos hr _
  let e₁ : EuclideanSpace ℝ (Fin N₁) ≃ᵐ EuclideanSpace ℝ (Fin N₁) :=
    (Homeomorph.smul (Units.mk0 r hr.ne')).toMeasurableEquiv
  let e₂ : EuclideanSpace ℝ (Fin N₂) ≃ᵐ EuclideanSpace ℝ (Fin N₂) :=
    (Homeomorph.smul (Units.mk0 (r ^ (1 + s)) hrs.ne')).toMeasurableEquiv
  let e := e₁.prodCongr e₂
  have hcomp : (fun z ↦ f (grushinDilate s r z)) = fun z ↦ f (e z) := rfl
  rw [hcomp, Measure.volume_eq_prod, ← integral_map_equiv e f]
  have hmap : Measure.map e (volume.prod volume) =
      (Measure.map e₁ volume).prod (Measure.map e₂ volume) :=
    (Measure.map_prod_map volume volume e₁.measurable e₂.measurable).symm
  have hm1 : Measure.map e₁ (volume : Measure (EuclideanSpace ℝ (Fin N₁))) =
      ENNReal.ofReal |(r ^ N₁)⁻¹| • volume := by
    change Measure.map (fun x ↦ r • x) volume = _
    simpa [finrank_euclideanSpace, Fintype.card_fin] using
      Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin N₁))) hr.ne'
  have hm2 : Measure.map e₂ (volume : Measure (EuclideanSpace ℝ (Fin N₂))) =
      ENNReal.ofReal |((r ^ (1 + s)) ^ N₂)⁻¹| • volume := by
    change Measure.map (fun y ↦ (r ^ (1 + s)) • y) volume = _
    simpa [finrank_euclideanSpace, Fintype.card_fin] using
      Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin N₂))) hrs.ne'
  rw [hmap, hm1, hm2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    integral_smul_measure, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr (pow_pos hr _)),
    abs_of_pos (inv_pos.mpr (pow_pos hrs _)), smul_eq_mul]
  congr 1
  rw [← mul_inv, ← Real.rpow_natCast r N₁, ← Real.rpow_natCast (r ^ (1 + s)) N₂,
    ← Real.rpow_mul hr.le, ← Real.rpow_add hr, ← Real.rpow_neg hr.le, grushinHomogeneousDim_def]

/-! ### Pointwise calculus for `grushinLaplacian`, `grushinInner`, and `grushinGradSq` -/

private theorem contDiffAt_fst_slice {N₁ N₂ : ℕ} {n : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    {z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)} (hu : ContDiffAt ℝ n u z) :
    ContDiffAt ℝ n (fun x ↦ u (x, z.2)) z.1 :=
  hu.comp z.1 (contDiff_id.prodMk contDiff_const).contDiffAt

private theorem contDiffAt_snd_slice {N₁ N₂ : ℕ} {n : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    {z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)} (hu : ContDiffAt ℝ n u z) :
    ContDiffAt ℝ n (fun y ↦ u (z.1, y)) z.2 :=
  hu.comp z.2 (contDiff_const.prodMk contDiff_id).contDiffAt

private theorem differentiableAt_fst_slice {N₁ N₂ : ℕ}
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    {z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)} (hu : DifferentiableAt ℝ u z) :
    DifferentiableAt ℝ (fun x ↦ u (x, z.2)) z.1 :=
  hu.comp z.1 (differentiableAt_id.prodMk (differentiableAt_const _))

private theorem differentiableAt_snd_slice {N₁ N₂ : ℕ}
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    {z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)} (hu : DifferentiableAt ℝ u z) :
    DifferentiableAt ℝ (fun y ↦ u (z.1, y)) z.2 :=
  hu.comp z.2 ((differentiableAt_const _).prodMk differentiableAt_id)

@[simp] theorem grushinLaplacian_const {N₁ N₂ : ℕ} (s c : ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinLaplacian s (fun _ ↦ c) z = 0 := by simp [grushinLaplacian_def]

/-- Additivity of `grushinLaplacian` for functions twice continuously differentiable at `z`. -/
theorem grushinLaplacian_add {N₁ N₂ : ℕ} {s : ℝ}
    {u v : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    {z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    grushinLaplacian s (fun w ↦ u w + v w) z =
      grushinLaplacian s u z + grushinLaplacian s v z := by
  rw [grushinLaplacian_def, grushinLaplacian_def, grushinLaplacian_def]
  change Δ ((fun x ↦ u (x, z.2)) + (fun x ↦ v (x, z.2))) z.1 +
      ‖z.1‖ ^ (2 * s) * Δ ((fun y ↦ u (z.1, y)) + (fun y ↦ v (z.1, y))) z.2 = _
  rw [(contDiffAt_fst_slice hu).laplacian_add (contDiffAt_fst_slice hv),
    (contDiffAt_snd_slice hu).laplacian_add (contDiffAt_snd_slice hv)]; ring

/-- Negation commutes unconditionally with `grushinLaplacian`. -/
@[simp] theorem grushinLaplacian_neg {N₁ N₂ : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinLaplacian s (fun w ↦ -u w) z = -grushinLaplacian s u z := by
  rw [grushinLaplacian_def, grushinLaplacian_def]
  change Δ (-(fun x ↦ u (x, z.2))) z.1 + ‖z.1‖ ^ (2 * s) * Δ (-(fun y ↦ u (z.1, y))) z.2 = _
  rw [laplacian_neg, laplacian_neg, Pi.neg_apply, Pi.neg_apply]; ring

/-- Subtraction rule for `grushinLaplacian` for functions twice continuously differentiable at
`z`. -/
theorem grushinLaplacian_sub {N₁ N₂ : ℕ} {s : ℝ}
    {u v : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    {z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    grushinLaplacian s (fun w ↦ u w - v w) z =
      grushinLaplacian s u z - grushinLaplacian s v z := by
  simpa only [sub_eq_add_neg, grushinLaplacian_neg] using grushinLaplacian_add hu hv.neg

/-- Constant scalar multiplication commutes unconditionally with `grushinLaplacian`. -/
theorem grushinLaplacian_const_mul {N₁ N₂ : ℕ} (s c : ℝ)
    (u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinLaplacian s (fun w ↦ c * u w) z = c * grushinLaplacian s u z := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · let l : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun t ↦ c * t, map_add' := mul_add c,
        map_smul' := fun a t ↦ by simp [mul_left_comm], invFun := fun t ↦ c⁻¹ * t,
        left_inv := inv_mul_cancel_left₀ hc, right_inv := mul_inv_cancel_left₀ hc,
        continuous_toFun := continuous_const.mul continuous_id,
        continuous_invFun := continuous_const.mul continuous_id }
    rw [grushinLaplacian_def, grushinLaplacian_def]
    have hx := congrFun (laplacian_CLE_comp_left (l := l) (f := fun x ↦ u (x, z.2))) z.1
    have hy := congrFun (laplacian_CLE_comp_left (l := l) (f := fun y ↦ u (z.1, y))) z.2
    change Δ (⇑l ∘ fun x ↦ u (x, z.2)) z.1 + ‖z.1‖ ^ (2 * s) * Δ (⇑l ∘ fun y ↦ u (z.1, y)) z.2 = _
    rw [hx, hy]
    change c * Δ (fun x ↦ u (x, z.2)) z.1 + ‖z.1‖ ^ (2 * s) * (c * Δ (fun y ↦ u (z.1, y)) z.2) = _
    ring

/-- Product rule for `grushinLaplacian`:
`Δ_s (u * v) = u * Δ_s v + 2 * grushinInner s u v + v * Δ_s u`. -/
theorem grushinLaplacian_mul {N₁ N₂ : ℕ} {s : ℝ}
    {u v : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    {z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)}
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    grushinLaplacian s (fun w ↦ u w * v w) z =
      u z * grushinLaplacian s v z + 2 * grushinInner s u v z + v z * grushinLaplacian s u z := by
  rw [grushinLaplacian_def, grushinLaplacian_def, grushinLaplacian_def, grushinInner_def,
    (contDiffAt_fst_slice hu).laplacian_fun_mul (contDiffAt_fst_slice hv),
    (contDiffAt_snd_slice hu).laplacian_fun_mul (contDiffAt_snd_slice hv)]; ring

private theorem gradient_fun_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y * g y) x = f x • ∇ g x + g x • ∇ f x := by
  apply (toDual ℝ E).injective; simp only [toDual_gradient, map_add, map_smul, fderiv_fun_mul hf hg]

/-- Leibniz rule in the right slot of `grushinInner`. -/
theorem grushinInner_mul_right {N₁ N₂ : ℕ} {s : ℝ}
    (u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    {v w : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    {z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)}
    (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z) :
    grushinInner s u (fun p ↦ v p * w p) z =
      v z * grushinInner s u w z + w z * grushinInner s u v z := by
  rw [grushinInner_def, grushinInner_def, grushinInner_def,
    gradient_fun_mul (differentiableAt_fst_slice hv) (differentiableAt_fst_slice hw),
    gradient_fun_mul (differentiableAt_snd_slice hv) (differentiableAt_snd_slice hw),
    inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right]; ring

/-- Squared Grushin gradient of a product `u * v` at a point of differentiability. -/
theorem grushinGradSq_mul {N₁ N₂ : ℕ} {s : ℝ}
    {u v : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    {z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    grushinGradSq s (fun w ↦ u w * v w) z =
      (u z) ^ 2 * grushinGradSq s v z + 2 * u z * v z * grushinInner s u v z +
        (v z) ^ 2 * grushinGradSq s u z := by
  rw [← grushinInner_self_eq_grushinGradSq, grushinInner_mul_right _ hu hv,
    grushinInner_comm s _ v, grushinInner_comm s _ u,
    grushinInner_mul_right v hu hv, grushinInner_mul_right u hu hv,
    grushinInner_self_eq_grushinGradSq, grushinInner_self_eq_grushinGradSq, grushinInner_comm s v u]
  ring

/-- Chain rule for `grushinInner` on a positive real power `(u ·) ^ σ`. -/
theorem grushinInner_rpow_pos {N₁ N₂ : ℕ} {s σ : ℝ}
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    (v : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ)
    {z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)}
    (hu : DifferentiableAt ℝ u z) (hu_pos : 0 < u z) :
    grushinInner s (fun w ↦ (u w) ^ σ) v z = σ * (u z) ^ (σ - 1) * grushinInner s u v z := by
  have hF := Real.hasDerivAt_rpow_const (p := σ) (Or.inl hu_pos.ne')
  have hgx := (HasDerivAt.comp_hasGradientAt (g := fun x ↦ u (x, z.2)) (x := z.1) hF
    (differentiableAt_fst_slice hu).hasGradientAt).gradient
  have hgy := (HasDerivAt.comp_hasGradientAt (g := fun y ↦ u (z.1, y)) (x := z.2) hF
    (differentiableAt_snd_slice hu).hasGradientAt).gradient
  rw [grushinInner_def, grushinInner_def]
  change ⟪∇ ((fun t : ℝ ↦ t ^ σ) ∘ fun x ↦ u (x, z.2)) z.1, _⟫_ℝ +
    ‖z.1‖ ^ (2 * s) * ⟪∇ ((fun t : ℝ ↦ t ^ σ) ∘ fun y ↦ u (z.1, y)) z.2, _⟫_ℝ = _
  rw [hgx, hgy, real_inner_smul_left, real_inner_smul_left]; ring

/-- Squared Grushin gradient of a positive real power `(u ·) ^ σ`. -/
theorem grushinGradSq_rpow_pos {N₁ N₂ : ℕ} {s σ : ℝ}
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    {z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)}
    (hu : DifferentiableAt ℝ u z) (hu_pos : 0 < u z) :
    grushinGradSq s (fun w ↦ (u w) ^ σ) z =
      σ ^ 2 * (u z) ^ (2 * (σ - 1)) * grushinGradSq s u z := by
  rw [← grushinInner_self_eq_grushinGradSq, grushinInner_rpow_pos _ hu hu_pos,
    grushinInner_comm, grushinInner_rpow_pos _ hu hu_pos, grushinInner_self_eq_grushinGradSq]
  have hpow : (u z) ^ (σ - 1) * (u z) ^ (σ - 1) = (u z) ^ (2 * (σ - 1)) := by
    rw [← Real.rpow_add hu_pos]; congr 1; ring
  calc
    σ * (u z) ^ (σ - 1) * (σ * (u z) ^ (σ - 1) * grushinGradSq s u z)
      = σ ^ 2 * ((u z) ^ (σ - 1) * (u z) ^ (σ - 1)) * grushinGradSq s u z := by ring
    _ = σ ^ 2 * (u z) ^ (2 * (σ - 1)) * grushinGradSq s u z := by rw [hpow]

/-- Positive power rule for `grushinLaplacian`: for a positive `C²` function `u`,
`Δ_s (u ^ σ) = σ * u ^ (σ - 1) * Δ_s u + σ * (σ - 1) * u ^ (σ - 2) * |∇_s u|²`. -/
theorem grushinLaplacian_rpow_pos {N₁ N₂ : ℕ} {s σ : ℝ}
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    (hu : ContDiff ℝ 2 u) (hu_pos : ∀ z, 0 < u z)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinLaplacian s (fun w ↦ (u w) ^ σ) z =
      σ * (u z) ^ (σ - 1) * grushinLaplacian s u z +
        σ * (σ - 1) * (u z) ^ (σ - 2) * grushinGradSq s u z := by
  set t₀ := u z
  have ht₀ : 0 < t₀ := hu_pos z
  let F : ℝ → ℝ := fun t ↦ t ^ σ
  have hF : ContDiffAt ℝ 2 F t₀ := contDiffAt_id.rpow_const_of_ne ht₀.ne'
  have hd1_nhds : deriv F =ᶠ[𝓝 t₀] fun t ↦ σ * t ^ (σ - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht₀] with t ht
    exact (Real.hasDerivAt_rpow_const (p := σ) (Or.inl (ne_of_gt ht))).deriv
  have hd1 : deriv F t₀ = σ * t₀ ^ (σ - 1) := hd1_nhds.self_of_nhds
  have hd2 : deriv (deriv F) t₀ = σ * (σ - 1) * t₀ ^ (σ - 2) := by
    rw [hd1_nhds.deriv_eq]
    have hd := (Real.hasDerivAt_rpow_const (x := t₀) (p := σ - 1) (Or.inl ht₀.ne')).const_mul σ
    simpa [show σ - 1 - 1 = σ - 2 by ring, mul_assoc] using hd.deriv
  rw [grushinLaplacian_def, grushinLaplacian_def, grushinGradSq_def]
  change Δ (F ∘ fun x ↦ u (x, z.2)) z.1 + ‖z.1‖ ^ (2 * s) * Δ (F ∘ fun y ↦ u (z.1, y)) z.2 = _
  rw [ContDiffAt.laplacian_comp (q := fun x ↦ u (x, z.2)) (x := z.1) hF
      (contDiffAt_fst_slice hu.contDiffAt),
    ContDiffAt.laplacian_comp (q := fun y ↦ u (z.1, y)) (x := z.2) hF
      (contDiffAt_snd_slice hu.contDiffAt)]
  change (deriv (deriv F) t₀ * ‖∇ (fun x ↦ u (x, z.2)) z.1‖ ^ 2 +
      deriv F t₀ * Δ (fun x ↦ u (x, z.2)) z.1) +
    ‖z.1‖ ^ (2 * s) * (deriv (deriv F) t₀ * ‖∇ (fun y ↦ u (z.1, y)) z.2‖ ^ 2 +
      deriv F t₀ * Δ (fun y ↦ u (z.1, y)) z.2) = _
  rw [hd1, hd2]; ring

/-- **Second-derivative maximum principle for `grushinLaplacian`.** At an interior local maximum
`z₀` of a function `u` that is `C²` at `z₀`, `grushinLaplacian s u z₀ ≤ 0`. -/
theorem grushinLaplacian_nonpos_of_isLocalMax {N₁ N₂ : ℕ} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) → ℝ}
    {z₀ : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)}
    (hu : ContDiffAt ℝ 2 u z₀) (hmax : IsLocalMax u z₀) :
    grushinLaplacian s u z₀ ≤ 0 := by
  have hmaxx : IsLocalMax (fun x ↦ u (x, z₀.2)) z₀.1 :=
    (continuous_id.prodMk (continuous_const (y := z₀.2))).continuousAt.eventually hmax
  have hmaxy : IsLocalMax (fun y ↦ u (z₀.1, y)) z₀.2 :=
    ((continuous_const (y := z₀.1)).prodMk continuous_id).continuousAt.eventually hmax
  rw [grushinLaplacian_def]
  exact add_nonpos (TauCeti.laplacian_nonpos_of_isLocalMax (contDiffAt_fst_slice hu) hmaxx)
    (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg _) _)
      (TauCeti.laplacian_nonpos_of_isLocalMax (contDiffAt_snd_slice hu) hmaxy))

/-! ### Benchmark witnesses -/

/-- Isotropic benchmark (`s = 0`): on `‖z.1‖ ^ 2 + ‖z.2‖ ^ 2`, `grushinLaplacian 0` equals
`2 * (N₁ + N₂)`, matching the Euclidean Laplacian on `ℝ^{N₁ + N₂}`. -/
theorem grushinLaplacian_norm_sq_zero {N₁ N₂ : ℕ}
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinLaplacian 0 (fun w ↦ ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) z = 2 * ((N₁ : ℝ) + (N₂ : ℝ)) := by
  have hu1 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
      ‖w.1‖ ^ 2) := contDiff_fst.norm_sq ℝ
  have hu2 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂) ↦
      ‖w.2‖ ^ 2) := contDiff_snd.norm_sq ℝ
  rw [grushinLaplacian_add hu1.contDiffAt hu2.contDiffAt, grushinLaplacian_def,
    grushinLaplacian_def]
  simp [TauCeti.laplacian_norm_sq]; ring

/-- Degenerate-locus benchmark: `grushinLaplacian s (fun w ↦ ‖w.2‖ ^ 2) z` equals
`‖z.1‖ ^ (2 * s) * (2 * N₂)`, vanishing along the degenerate manifold `{0} × ℝ^{N₂}` whenever
`0 < s`. -/
theorem grushinLaplacian_snd_norm_sq {N₁ N₂ : ℕ} (s : ℝ)
    (z : EuclideanSpace ℝ (Fin N₁) × EuclideanSpace ℝ (Fin N₂)) :
    grushinLaplacian s (fun w ↦ ‖w.2‖ ^ 2) z = ‖z.1‖ ^ (2 * s) * (2 * (N₂ : ℝ)) := by
  rw [grushinLaplacian_def]; simp [TauCeti.laplacian_norm_sq]

end Operators

end PaperLib.PDE
