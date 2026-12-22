/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.BidiscWeightedBergman

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Carleson Balls, Product Carleson Boxes, and Weighted Volume Estimates

Defines one-dimensional Carleson balls $S(\zeta, \delta)$ in the open unit disc $\mathbb{D}$ and
product Carleson boxes $S(\zeta, \delta) = S(\zeta_1, \delta_1) \times S(\zeta_2, \delta_2)$ in
the open unit bidisc $\mathbb{D}^2$, establishes rotation invariance and product volume
factorization, and proves sharp two-sided weighted area bounds
$V_\alpha^{(1)}(S(\zeta, \delta)) \asymp \delta^{\alpha + 2}$ and
$V_\alpha(S(\zeta, \delta)) \asymp \delta_1^{\alpha + 2} \delta_2^{\alpha + 2}$ for all
$\alpha > -1$ and $\delta, \delta_1, \delta_2 \in (0, 2)$.

## Main declarations

* `Complex.diskCarlesonBall`, `Complex.bidiscCarlesonBox`,
  `Complex.weightedDiskAreaMeasure_diskCarlesonBall_rot`,
  `Complex.weightedBidiscMeasure_bidiscCarlesonBox`:
  Carleson balls on the unit disc, product Carleson boxes on the bidisc, rotation invariance,
  and product volume factorization.
* `Complex.weightedDiskAreaMeasure_diskCarlesonBall_bounds`,
  `Complex.weightedBidiscMeasure_bidiscCarlesonBox_bounds`:
  two-sided volume estimates $V_\alpha^{(1)}(S(\zeta, \delta)) \asymp \delta^{\alpha + 2}$ and
  $V_\alpha(S(\zeta_1, \delta_1) \times S(\zeta_2, \delta_2)) \asymp
  \delta_1^{\alpha + 2} \delta_2^{\alpha + 2}$ for all $\alpha > -1$ and
  $\delta, \delta_1, \delta_2 \in (0, 2)$.

## References

* Athanasios Beslikas, *Composition Operators and Rational Inner Functions II: Boundedness
  between two different Bergman Spaces*, arXiv:2509.04366 (2025) (source licensed under CC0
  1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Complex

/-! ### Carleson Balls and Product Carleson Boxes -/

section CarlesonGeometry

/-- The Carleson ball $S(\zeta, \delta) = \{z \in \mathbb{D} : |z - \zeta| < \delta\}$ in the
open unit disc `Metric.ball (0 : ℂ) 1`. -/
def diskCarlesonBall (ζ : ℂ) (δ : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | ‖z - ζ‖ < δ}

/-- Definitional expansion of `Complex.diskCarlesonBall`. -/
theorem diskCarlesonBall_def (ζ : ℂ) (δ : ℝ) :
    diskCarlesonBall ζ δ = {z ∈ ball (0 : ℂ) 1 | ‖z - ζ‖ < δ} := by rfl

/-- Membership characterization for `Complex.diskCarlesonBall`. -/
@[simp, grind =]
theorem mem_diskCarlesonBall_iff {ζ : ℂ} {δ : ℝ} {z : ℂ} :
    z ∈ diskCarlesonBall ζ δ ↔ ‖z‖ < 1 ∧ ‖z - ζ‖ < δ := by
  simp [diskCarlesonBall, Metric.mem_ball, dist_zero_right]

/-- `Complex.diskCarlesonBall ζ δ` is open in `ℂ`. -/
theorem isOpen_diskCarlesonBall (ζ : ℂ) (δ : ℝ) : IsOpen (diskCarlesonBall ζ δ) := by
  have heq : diskCarlesonBall ζ δ = ball (0 : ℂ) 1 ∩ ball ζ δ := by
    ext z; simp [Metric.mem_ball, dist_eq_norm]
  rw [heq]
  exact isOpen_ball.inter isOpen_ball

/-- `Complex.diskCarlesonBall ζ δ` is measurable. -/
theorem measurableSet_diskCarlesonBall (ζ : ℂ) (δ : ℝ) :
    MeasurableSet (diskCarlesonBall ζ δ) :=
  (isOpen_diskCarlesonBall ζ δ).measurableSet

/-- Every Carleson ball `Complex.diskCarlesonBall ζ δ` is a subset of `Metric.ball (0 : ℂ) 1`. -/
theorem diskCarlesonBall_subset_ball (ζ : ℂ) (δ : ℝ) :
    diskCarlesonBall ζ δ ⊆ ball (0 : ℂ) 1 :=
  fun _ hz ↦ hz.1

/-- Rotation invariance of weighted area measure on `Complex.diskCarlesonBall`: for `‖ζ‖ = 1`,
`weightedDiskAreaMeasure α (diskCarlesonBall ζ δ) =
weightedDiskAreaMeasure α (diskCarlesonBall 1 δ)`. -/
theorem weightedDiskAreaMeasure_diskCarlesonBall_rot (α : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (δ : ℝ) :
    weightedDiskAreaMeasure α (diskCarlesonBall ζ δ) =
      weightedDiskAreaMeasure α (diskCarlesonBall 1 δ) := by
  have hpre : (fun z : ℂ ↦ ζ * z) ⁻¹' diskCarlesonBall ζ δ = diskCarlesonBall 1 δ := by
    ext z
    simp only [mem_preimage, mem_diskCarlesonBall_iff, norm_mul, hζ, one_mul]
    have hsub : ζ * z - ζ = ζ * (z - 1) := by ring
    rw [hsub, norm_mul, hζ, one_mul]
  rw [← hpre]
  exact ((measurePreserving_rot_weightedDiskAreaMeasure α hζ).measure_preimage
    (measurableSet_diskCarlesonBall ζ δ).nullMeasurableSet).symm

/-- The product Carleson box $S(\zeta, \delta) = S(\zeta_1, \delta_1) \times S(\zeta_2, \delta_2)$
in the open unit bidisc `Complex.bidisc`. -/
def bidiscCarlesonBox (ζ : ℂ × ℂ) (δ : ℝ × ℝ) : Set (ℂ × ℂ) :=
  diskCarlesonBall ζ.1 δ.1 ×ˢ diskCarlesonBall ζ.2 δ.2

/-- Definitional expansion of `Complex.bidiscCarlesonBox`. -/
theorem bidiscCarlesonBox_def (ζ : ℂ × ℂ) (δ : ℝ × ℝ) :
    bidiscCarlesonBox ζ δ = diskCarlesonBall ζ.1 δ.1 ×ˢ diskCarlesonBall ζ.2 δ.2 := by rfl

/-- Membership characterization for `Complex.bidiscCarlesonBox`. -/
@[simp, grind =]
theorem mem_bidiscCarlesonBox_iff {ζ : ℂ × ℂ} {δ : ℝ × ℝ} {z : ℂ × ℂ} :
    z ∈ bidiscCarlesonBox ζ δ ↔
      (‖z.1‖ < 1 ∧ ‖z.1 - ζ.1‖ < δ.1) ∧ ‖z.2‖ < 1 ∧ ‖z.2 - ζ.2‖ < δ.2 := by
  simp [bidiscCarlesonBox]

/-- `Complex.bidiscCarlesonBox ζ δ` is open in `ℂ × ℂ`. -/
theorem isOpen_bidiscCarlesonBox (ζ : ℂ × ℂ) (δ : ℝ × ℝ) : IsOpen (bidiscCarlesonBox ζ δ) :=
  (isOpen_diskCarlesonBall ζ.1 δ.1).prod (isOpen_diskCarlesonBall ζ.2 δ.2)

/-- `Complex.bidiscCarlesonBox ζ δ` is measurable. -/
theorem measurableSet_bidiscCarlesonBox (ζ : ℂ × ℂ) (δ : ℝ × ℝ) :
    MeasurableSet (bidiscCarlesonBox ζ δ) :=
  (isOpen_bidiscCarlesonBox ζ δ).measurableSet

/-- Every product Carleson box `Complex.bidiscCarlesonBox ζ δ` lies in `Complex.bidisc`. -/
theorem bidiscCarlesonBox_subset_bidisc (ζ : ℂ × ℂ) (δ : ℝ × ℝ) :
    bidiscCarlesonBox ζ δ ⊆ bidisc := by
  rw [bidiscCarlesonBox_def, bidisc_def]
  exact Set.prod_mono (diskCarlesonBall_subset_ball ζ.1 δ.1) (diskCarlesonBall_subset_ball ζ.2 δ.2)

/-- Product factorization of `Complex.weightedBidiscMeasure α` on `Complex.bidiscCarlesonBox`. -/
theorem weightedBidiscMeasure_bidiscCarlesonBox (α : ℝ) [Fact (-1 < α)]
    (ζ : ℂ × ℂ) (δ : ℝ × ℝ) :
    weightedBidiscMeasure α (bidiscCarlesonBox ζ δ) =
      weightedDiskAreaMeasure α (diskCarlesonBall ζ.1 δ.1) *
        weightedDiskAreaMeasure α (diskCarlesonBall ζ.2 δ.2) := by
  rw [weightedBidiscMeasure_eq_prod α, bidiscCarlesonBox_def, Measure.prod_prod]

end CarlesonGeometry

/-! ### Two-Sided Carleson Volume Estimates -/

section CarlesonVolumeBounds

private lemma diskCarlesonBall_one_lower (α : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    ENNReal.ofReal ((min ((1 / 4 : ℝ) ^ α) ((3 / 2 : ℝ) ^ α) / 16) * δ ^ (α + 2)) ≤
      weightedDiskAreaMeasure α (diskCarlesonBall 1 δ) := by
  let c : ℂ := ((1 - δ / 2 : ℝ) : ℂ)
  let B : Set ℂ := ball c (δ / 4)
  have hc_pos : 0 < 1 - δ / 2 := by linarith
  have hB_prop : ∀ z ∈ B,
      ‖z‖ < 1 - δ / 4 ∧ ‖z - 1‖ < 3 * δ / 4 ∧ δ / 4 < 1 - ‖z‖ ^ 2 ∧
        1 - ‖z‖ ^ 2 < (3 / 2) * δ := fun z hz ↦ by
    have hzc : ‖z - c‖ < δ / 4 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hz
    have hz_norm : ‖z‖ < 1 - δ / 4 := by
      have h1 : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by simpa [sub_add_cancel] using norm_add_le (z - c) c
      have h2 : ‖c‖ = 1 - δ / 2 := Complex.norm_of_nonneg hc_pos.le
      linarith
    have hz1 : ‖z - 1‖ < 3 * δ / 4 := by
      have hsub : z - 1 = (z - c) - ((δ / 2 : ℝ) : ℂ) := by
        dsimp only [c]; push_cast; ring
      have h1 : ‖z - 1‖ ≤ ‖z - c‖ + ‖((δ / 2 : ℝ) : ℂ)‖ := by
        rw [hsub]; exact norm_sub_le _ _
      have h2 : ‖((δ / 2 : ℝ) : ℂ)‖ = δ / 2 := Complex.norm_of_nonneg (by linarith)
      linarith
    have h1z_lo : δ / 4 < 1 - ‖z‖ ^ 2 := by
      have hlt : 1 - ‖z‖ > δ / 4 := by linarith
      nlinarith [norm_nonneg z]
    have h1z_hi : 1 - ‖z‖ ^ 2 < (3 / 2) * δ := by
      have h1 : ‖(1 : ℂ)‖ - ‖z‖ ≤ ‖(1 : ℂ) - z‖ := norm_sub_norm_le 1 z
      rw [norm_one, norm_sub_rev] at h1
      have hlt : 1 - ‖z‖ < 3 * δ / 4 := h1.trans_lt hz1
      have hz_lt1 : ‖z‖ < 1 := by linarith
      nlinarith [norm_nonneg z]
    exact ⟨hz_norm, hz1, h1z_lo, h1z_hi⟩
  have hB_sub : B ⊆ diskCarlesonBall 1 δ := fun z hz ↦ by
    obtain ⟨hn, h1, _, _⟩ := hB_prop z hz
    rw [mem_diskCarlesonBall_iff]
    exact ⟨by linarith, by linarith⟩
  have hB_sub_ball : B ⊆ ball (0 : ℂ) 1 := hB_sub.trans (diskCarlesonBall_subset_ball 1 δ)
  let m : ℝ := min ((1 / 4 : ℝ) ^ α) ((3 / 2 : ℝ) ^ α)
  have hm_pos : 0 < m :=
    lt_min (Real.rpow_pos_of_pos (by norm_num) α) (Real.rpow_pos_of_pos (by norm_num) α)
  have hweight_lb : ∀ z ∈ B, m * δ ^ α ≤ (1 - ‖z‖ ^ 2) ^ α := fun z hz ↦ by
    obtain ⟨_, _, hlo, hhi⟩ := hB_prop z hz
    by_cases hα : 0 ≤ α
    · calc m * δ ^ α ≤ (1 / 4 : ℝ) ^ α * δ ^ α :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hδ0.le α)
        _ = (δ / 4) ^ α := by
            rw [← Real.mul_rpow (by norm_num) hδ0.le]; ring_nf
        _ ≤ (1 - ‖z‖ ^ 2) ^ α := Real.rpow_le_rpow (by linarith) hlo.le hα
    · push Not at hα
      calc m * δ ^ α ≤ (3 / 2 : ℝ) ^ α * δ ^ α :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hδ0.le α)
        _ = ((3 / 2) * δ) ^ α := by rw [← Real.mul_rpow (by norm_num) hδ0.le]
        _ ≤ (1 - ‖z‖ ^ 2) ^ α := Real.rpow_le_rpow_of_nonpos (by linarith) hhi.le hα.le
  have hvol_B : diskAreaMeasure B = ENNReal.ofReal (δ ^ 2 / 16) := by
    rw [diskAreaMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply isOpen_ball.measurableSet, inter_eq_left.mpr hB_sub_ball,
      Complex.volume_ball, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
      ← ENNReal.ofReal_pow (by linarith : 0 ≤ δ / 4),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (inv_pos.mpr Real.pi_pos).le]
    congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    ring
  calc ENNReal.ofReal ((m / 16) * δ ^ (α + 2))
      = ENNReal.ofReal (m * δ ^ α) * ENNReal.ofReal (δ ^ 2 / 16) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hm_pos.le (Real.rpow_nonneg hδ0.le α))]
        congr 1
        rw [Real.rpow_add hδ0, Real.rpow_two]
        ring
    _ = ∫⁻ _ in B, ENNReal.ofReal (m * δ ^ α) ∂diskAreaMeasure := by
        rw [setLIntegral_const, hvol_B]
    _ ≤ ∫⁻ z in B, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α) ∂diskAreaMeasure :=
        setLIntegral_mono' isOpen_ball.measurableSet fun z hz ↦
          ENNReal.ofReal_le_ofReal (hweight_lb z hz)
    _ = weightedDiskAreaMeasure α B := by
        rw [weightedDiskAreaMeasure_def, withDensity_apply _ isOpen_ball.measurableSet]
    _ ≤ weightedDiskAreaMeasure α (diskCarlesonBall 1 δ) := measure_mono hB_sub

private lemma norm_circleMap_sub_one_sq (r θ : ℝ) :
    ‖circleMap 0 r θ - 1‖ ^ 2 = (1 - r) ^ 2 + 4 * r * (Real.sin (θ / 2)) ^ 2 := by
  have hcm : circleMap 0 r θ - 1 =
      ((r * Real.cos θ - 1 : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    simp only [circleMap_zero, Complex.exp_mul_I]
    push_cast
    ring
  rw [hcm, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    have hsq : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (θ / 2)]
    linarith
  calc (r * Real.cos θ - 1) * (r * Real.cos θ - 1) + r * Real.sin θ * (r * Real.sin θ)
      = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) - 2 * r * Real.cos θ + 1 := by ring
    _ = r ^ 2 * 1 - 2 * r * (1 - 2 * (Real.sin (θ / 2)) ^ 2) + 1 := by rw [hcs, hcos]
    _ = (1 - r) ^ 2 + 4 * r * (Real.sin (θ / 2)) ^ 2 := by ring

private lemma setLIntegral_Ioo_tail_two_mul_r (α R : ℝ) (hα : -1 < α)
    (hR0 : 0 < R) (hR1 : R < 1) :
    ∫⁻ r in Ioo R 1, ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α) =
      ENNReal.ofReal ((1 - R ^ 2) ^ (α + 1) / (α + 1)) := by
  have hα1 : 0 < α + 1 := by linarith
  let f : ℝ → ℝ := fun r ↦ 2 * r * (1 - r ^ 2) ^ α
  have hhead : ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (f r) =
      ENNReal.ofReal ((1 - (1 - R ^ 2) ^ (α + 1)) / (α + 1)) := by
    have hcont : ContinuousOn f (Icc 0 R) :=
      (continuous_const.mul continuous_id).continuousOn.mul
        ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun r hr ↦
          Or.inl (by nlinarith [hr.1, hr.2, hR1] : 0 < 1 - r ^ 2).ne')
    have hnn : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) R), 0 ≤ f r :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
        mul_nonneg (by linarith [hr.1])
          (Real.rpow_nonneg (by nlinarith [hr.1, hr.2, hR1]) α)
    rw [← setIntegral_Ioo_two_mul_r_mul_one_sub_sq_rpow hα hR0 hR1,
      ofReal_integral_eq_lintegral_ofReal
        ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self) hnn]
  have hsplit : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (f r) =
      (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (f r)) +
        ∫⁻ r in Ioo R 1, ENNReal.ofReal (f r) := by
    have hunion : Ioo (0 : ℝ) 1 = Ioc (0 : ℝ) R ∪ Ioo R 1 := by
      ext r; constructor
      · rintro ⟨hr0, hr1⟩
        by_cases hle : r ≤ R
        · exact Or.inl ⟨hr0, hle⟩
        · exact Or.inr ⟨lt_of_not_ge hle, hr1⟩
      · rintro (⟨hr0, hrR⟩ | ⟨hRr, hr1⟩)
        · exact ⟨hr0, hrR.trans_lt hR1⟩
        · exact ⟨hR0.trans hRr, hr1⟩
    have hdisj : Disjoint (Ioc (0 : ℝ) R) (Ioo R 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    rw [hunion, lintegral_union measurableSet_Ioo hdisj,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have htot := setLIntegral_two_mul_r_mul_one_sub_sq_rpow hα
  change ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (f r) = ENNReal.ofReal (α + 1)⁻¹ at htot
  rw [hsplit, hhead] at htot
  have h1R_pos : 0 < 1 - R ^ 2 := by nlinarith
  have h1R_le1 : (1 - R ^ 2) ^ (α + 1) ≤ 1 :=
    Real.rpow_le_one h1R_pos.le (by nlinarith) hα1.le
  have hadd_eq : ENNReal.ofReal ((1 - (1 - R ^ 2) ^ (α + 1)) / (α + 1)) +
        ENNReal.ofReal ((1 - R ^ 2) ^ (α + 1) / (α + 1)) =
      ENNReal.ofReal (α + 1)⁻¹ := by
    rw [← ENNReal.ofReal_add (div_nonneg (by linarith) hα1.le)
      (div_nonneg (Real.rpow_nonneg h1R_pos.le _) hα1.le)]
    congr 1
    field_simp [hα1.ne']
    ring
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (htot.trans hadd_eq.symm)

private lemma diskCarlesonBall_one_upper (α : ℝ) [Fact (-1 < α)] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    weightedDiskAreaMeasure α (diskCarlesonBall 1 δ) ≤
      ENNReal.ofReal ((2 ^ (α + 2) / (α + 1)) * δ ^ (α + 2)) := by
  have hα : -1 < α := Fact.out
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  by_cases hδhalf : (1 / 2 : ℝ) ≤ δ
  · calc weightedDiskAreaMeasure α (diskCarlesonBall 1 δ)
        ≤ weightedDiskAreaMeasure α univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal (1 / (α + 1)) := weightedDiskAreaMeasure_univ α
      _ ≤ ENNReal.ofReal ((2 ^ (α + 2) / (α + 1)) * δ ^ (α + 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h2δ : (1 : ℝ) ≤ (2 * δ) ^ (α + 2) :=
          Real.one_le_rpow (by linarith) hα2.le
        have hmul : (2 * δ) ^ (α + 2) = 2 ^ (α + 2) * δ ^ (α + 2) :=
          Real.mul_rpow zero_le_two hδ0.le
        rw [div_mul_eq_mul_div, ← hmul]
        exact div_le_div_of_nonneg_right h2δ hα1.le
  · push Not at hδhalf
    have hR0 : 0 < 1 - δ := by linarith
    have hR1 : 1 - δ < 1 := by linarith
    have hw_meas : Measurable (fun z : ℂ ↦
        (diskCarlesonBall 1 δ).indicator (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α)) z) :=
      (((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const
        α).ennreal_ofReal).indicator (measurableSet_diskCarlesonBall 1 δ)
    have hpolar : weightedDiskAreaMeasure α (diskCarlesonBall 1 δ) =
        ENNReal.ofReal Real.pi⁻¹ *
          ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r *
            ∫⁻ θ in Ioo (-Real.pi) Real.pi,
              (diskCarlesonBall 1 δ).indicator
                (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α)) (circleMap 0 r θ) := by
      rw [weightedDiskAreaMeasure_def, withDensity_apply _ (measurableSet_diskCarlesonBall 1 δ),
        ← lintegral_indicator (measurableSet_diskCarlesonBall 1 δ),
        lintegral_diskAreaMeasure_eq_polar _ hw_meas]
    have hinner : ∀ r ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal r *
            ∫⁻ θ in Ioo (-Real.pi) Real.pi,
              (diskCarlesonBall 1 δ).indicator
                (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α)) (circleMap 0 r θ) ≤
          (Ioo (1 - δ) 1).indicator
            (fun r ↦ ENNReal.ofReal (Real.pi * δ) *
              ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α)) r := fun r ⟨hr0, hr1⟩ ↦ by
      by_cases hr_hi : 1 - δ < r
      · rw [indicator_of_mem (show r ∈ Ioo (1 - δ) 1 from ⟨hr_hi, hr1⟩)]
        have hθ_sub : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
            (diskCarlesonBall 1 δ).indicator
              (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α)) (circleMap 0 r θ) ≤
            (Ioo (-(Real.pi * δ)) (Real.pi * δ)).indicator
              (fun _ ↦ ENNReal.ofReal ((1 - r ^ 2) ^ α)) θ := fun θ ⟨hθlo, hθhi⟩ ↦ by
          by_cases hmem : circleMap 0 r θ ∈ diskCarlesonBall 1 δ
          · have hcm_norm : ‖circleMap 0 r θ‖ = r := by
              rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hr0.le,
                norm_exp_ofReal_mul_I, mul_one]
            have hdist : ‖circleMap 0 r θ - 1‖ < δ := (mem_diskCarlesonBall_iff.mp hmem).2
            have hsq := norm_circleMap_sub_one_sq r θ
            have hr_gt_half : (1 / 2 : ℝ) < r := by linarith
            have hsin_sq : 2 * (Real.sin (θ / 2)) ^ 2 < δ ^ 2 := by
              have hlt : ‖circleMap 0 r θ - 1‖ ^ 2 < δ ^ 2 :=
                sq_lt_sq' (by linarith [norm_nonneg (circleMap 0 r θ - 1)]) hdist
              nlinarith [sq_nonneg (1 - r), sq_nonneg (Real.sin (θ / 2))]
            have hsin_lt : |Real.sin (θ / 2)| < δ := by
              have h1 : (Real.sin (θ / 2)) ^ 2 < δ ^ 2 := by
                nlinarith [sq_nonneg (Real.sin (θ / 2))]
              simpa [abs_of_pos hδ0] using sq_lt_sq.mp h1
            have habs_half : |θ / 2| ≤ Real.pi / 2 := by
              rw [abs_le]; constructor <;> linarith
            have hmul_sin := Real.mul_le_sin (abs_nonneg (θ / 2)) habs_half
            have hsin_abs : Real.sin |θ / 2| = |Real.sin (θ / 2)| := by
              rcases le_or_gt 0 (θ / 2) with h | h
              · have hnn : 0 ≤ Real.sin (θ / 2) :=
                  Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos])
                rw [abs_of_nonneg h, abs_of_nonneg hnn]
              · have hnn : 0 ≤ Real.sin (-(θ / 2)) :=
                  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
                rw [Real.sin_neg] at hnn
                rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos (by linarith)]
            rw [hsin_abs] at hmul_sin
            have hθ_abs : |θ| < Real.pi * δ := by
              have hpi := Real.pi_pos
              have h1 : 2 / Real.pi * (|θ| / 2) < δ := by
                have habs_div : |θ / 2| = |θ| / 2 := by
                  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                rw [habs_div] at hmul_sin
                exact hmul_sin.trans_lt hsin_lt
              have h2 : |θ| / Real.pi = 2 / Real.pi * (|θ| / 2) := by
                field_simp [hpi.ne']
              rw [← h2] at h1
              linarith [(div_lt_iff₀ hpi).mp h1]
            have hθ_mem : θ ∈ Ioo (-(Real.pi * δ)) (Real.pi * δ) := abs_lt.mp hθ_abs
            rw [indicator_of_mem hmem, indicator_of_mem hθ_mem, hcm_norm]
          · rw [indicator_of_notMem hmem]; exact zero_le
        have hθ_le : ∫⁻ θ in Ioo (-Real.pi) Real.pi,
              (diskCarlesonBall 1 δ).indicator
                (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α)) (circleMap 0 r θ) ≤
            ENNReal.ofReal ((1 - r ^ 2) ^ α) * ENNReal.ofReal (2 * Real.pi * δ) := by
          calc ∫⁻ θ in Ioo (-Real.pi) Real.pi,
                (diskCarlesonBall 1 δ).indicator
                  (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α)) (circleMap 0 r θ)
              ≤ ∫⁻ θ in Ioo (-Real.pi) Real.pi,
                  (Ioo (-(Real.pi * δ)) (Real.pi * δ)).indicator
                    (fun _ ↦ ENNReal.ofReal ((1 - r ^ 2) ^ α)) θ :=
                setLIntegral_mono' measurableSet_Ioo hθ_sub
            _ ≤ ∫⁻ θ, (Ioo (-(Real.pi * δ)) (Real.pi * δ)).indicator
                  (fun _ ↦ ENNReal.ofReal ((1 - r ^ 2) ^ α)) θ :=
                setLIntegral_le_lintegral _ _
            _ = ENNReal.ofReal ((1 - r ^ 2) ^ α) * ENNReal.ofReal (2 * Real.pi * δ) := by
                rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
                congr 2; ring
        have h1r_nn : 0 ≤ (1 - r ^ 2) ^ α := Real.rpow_nonneg (by nlinarith) α
        calc ENNReal.ofReal r *
              ∫⁻ θ in Ioo (-Real.pi) Real.pi,
                (diskCarlesonBall 1 δ).indicator
                  (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α)) (circleMap 0 r θ)
            ≤ ENNReal.ofReal r *
                (ENNReal.ofReal ((1 - r ^ 2) ^ α) * ENNReal.ofReal (2 * Real.pi * δ)) :=
              mul_le_mul_of_nonneg_left hθ_le zero_le
          _ = ENNReal.ofReal (Real.pi * δ) * ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α) := by
              rw [← ENNReal.ofReal_mul h1r_nn, ← ENNReal.ofReal_mul hr0.le,
                ← ENNReal.ofReal_mul (mul_nonneg Real.pi_pos.le hδ0.le)]
              congr 1; ring
      · have hnot : ∀ θ : ℝ, circleMap 0 r θ ∉ diskCarlesonBall 1 δ := fun θ hmem ↦ by
          have hdist : ‖circleMap 0 r θ - 1‖ < δ := (mem_diskCarlesonBall_iff.mp hmem).2
          have hcm_norm : ‖circleMap 0 r θ‖ = r := by
            rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hr0.le,
              norm_exp_ofReal_mul_I, mul_one]
          have h1 : ‖(1 : ℂ)‖ - ‖circleMap 0 r θ‖ ≤ ‖(1 : ℂ) - circleMap 0 r θ‖ :=
            norm_sub_norm_le 1 _
          rw [norm_one, hcm_norm, norm_sub_rev] at h1
          linarith
        have hzero : ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            (diskCarlesonBall 1 δ).indicator
              (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α)) (circleMap 0 r θ) = 0 := by
          simp [hnot]
        rw [hzero, mul_zero]
        exact zero_le
    have hmeas_r : Measurable (fun r : ℝ ↦ ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α)) :=
      ((continuous_const.mul continuous_id).measurable.mul
        ((continuous_const.sub (continuous_pow 2)).measurable.pow_const α)).ennreal_ofReal
    calc weightedDiskAreaMeasure α (diskCarlesonBall 1 δ)
        = ENNReal.ofReal Real.pi⁻¹ *
            ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r *
              ∫⁻ θ in Ioo (-Real.pi) Real.pi,
                (diskCarlesonBall 1 δ).indicator
                  (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α)) (circleMap 0 r θ) := hpolar
      _ ≤ ENNReal.ofReal Real.pi⁻¹ *
            ∫⁻ r in Ioo (0 : ℝ) 1,
              (Ioo (1 - δ) 1).indicator
                (fun r ↦ ENNReal.ofReal (Real.pi * δ) *
                  ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α)) r :=
          mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioo hinner) zero_le
      _ = ENNReal.ofReal Real.pi⁻¹ *
            (ENNReal.ofReal (Real.pi * δ) *
              ∫⁻ r in Ioo (1 - δ) 1, ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α)) := by
          rw [setLIntegral_indicator measurableSet_Ioo,
            inter_eq_left.mpr (Ioo_subset_Ioo_left hR0.le),
            lintegral_const_mul _ hmeas_r]
      _ = ENNReal.ofReal δ * ENNReal.ofReal ((1 - (1 - δ) ^ 2) ^ (α + 1) / (α + 1)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr Real.pi_pos).le,
            show Real.pi⁻¹ * (Real.pi * δ) = δ by field_simp [Real.pi_ne_zero],
            setLIntegral_Ioo_tail_two_mul_r α (1 - δ) hα hR0 hR1]
      _ ≤ ENNReal.ofReal ((2 ^ (α + 2) / (α + 1)) * δ ^ (α + 2)) := by
          rw [← ENNReal.ofReal_mul hδ0.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1d_nn : 0 ≤ 1 - (1 - δ) ^ 2 := by nlinarith
          have h1d_le : 1 - (1 - δ) ^ 2 ≤ 2 * δ := by nlinarith
          have hpow1 : (1 - (1 - δ) ^ 2) ^ (α + 1) ≤ 2 ^ (α + 1) * δ ^ (α + 1) := by
            calc (1 - (1 - δ) ^ 2) ^ (α + 1)
                ≤ (2 * δ) ^ (α + 1) := Real.rpow_le_rpow h1d_nn h1d_le hα1.le
              _ = 2 ^ (α + 1) * δ ^ (α + 1) := Real.mul_rpow zero_le_two hδ0.le
          have h2le : (2 : ℝ) ^ (α + 1) ≤ (2 : ℝ) ^ (α + 2) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          have hδpow : δ * δ ^ (α + 1) = δ ^ (α + 2) := by
            calc δ * δ ^ (α + 1) = δ ^ (1 : ℝ) * δ ^ (α + 1) := by rw [Real.rpow_one]
              _ = δ ^ (1 + (α + 1)) := (Real.rpow_add hδ0 1 (α + 1)).symm
              _ = δ ^ (α + 2) := by ring_nf
          calc δ * ((1 - (1 - δ) ^ 2) ^ (α + 1) / (α + 1))
              ≤ δ * ((2 ^ (α + 1) * δ ^ (α + 1)) / (α + 1)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hpow1 hα1.le) hδ0.le
            _ = (2 ^ (α + 1) / (α + 1)) * δ ^ (α + 2) := by
                rw [← hδpow]; ring
            _ ≤ (2 ^ (α + 2) / (α + 1)) * δ ^ (α + 2) :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2le hα1.le)
                  (Real.rpow_nonneg hδ0.le _)

/-- Two-sided weighted area estimate for one-dimensional Carleson balls: for every `α > -1`,
there exist constants `c₁, c₂ > 0` such that for all `ζ ∈ sphere 0 1` and `δ ∈ (0, 2)`,
`c₁ * δ ^ (α + 2) ≤ weightedDiskAreaMeasure α (diskCarlesonBall ζ δ) ≤ c₂ * δ ^ (α + 2)`. -/
theorem weightedDiskAreaMeasure_diskCarlesonBall_bounds (α : ℝ) [Fact (-1 < α)] :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ δ ∈ Ioo (0 : ℝ) 2,
        ENNReal.ofReal (c₁ * δ ^ (α + 2)) ≤ weightedDiskAreaMeasure α (diskCarlesonBall ζ δ) ∧
        weightedDiskAreaMeasure α (diskCarlesonBall ζ δ) ≤ ENNReal.ofReal (c₂ * δ ^ (α + 2)) := by
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  refine ⟨min ((1 / 4 : ℝ) ^ α) ((3 / 2 : ℝ) ^ α) / 16, 2 ^ (α + 2) / (α + 1), ?_, ?_, ?_⟩
  · exact div_pos
      (lt_min (Real.rpow_pos_of_pos (by norm_num) α) (Real.rpow_pos_of_pos (by norm_num) α))
      (by norm_num)
  · exact div_pos (Real.rpow_pos_of_pos two_pos _) hα1
  · intro ζ hζ δ ⟨hδ0, hδ2⟩
    rw [weightedDiskAreaMeasure_diskCarlesonBall_rot α hζ δ]
    exact ⟨diskCarlesonBall_one_lower α hδ0 hδ2, diskCarlesonBall_one_upper α hδ0 hδ2⟩

/-- Two-sided weighted bidisc volume estimate for product Carleson boxes: for every `α > -1`,
there exist constants `c₁, c₂ > 0` such that for all `ζ ∈ distinguishedBoundary` and
`δ₁, δ₂ ∈ (0, 2)`,
`c₁ * (δ₁ ^ (α + 2) * δ₂ ^ (α + 2)) ≤ weightedBidiscMeasure α (bidiscCarlesonBox ζ δ) ≤
c₂ * (δ₁ ^ (α + 2) * δ₂ ^ (α + 2))`. -/
theorem weightedBidiscMeasure_bidiscCarlesonBox_bounds (α : ℝ) [Fact (-1 < α)] :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ ζ ∈ distinguishedBoundary, ∀ δ : ℝ × ℝ,
        δ.1 ∈ Ioo (0 : ℝ) 2 → δ.2 ∈ Ioo (0 : ℝ) 2 →
          ENNReal.ofReal (c₁ * (δ.1 ^ (α + 2) * δ.2 ^ (α + 2))) ≤
            weightedBidiscMeasure α (bidiscCarlesonBox ζ δ) ∧
          weightedBidiscMeasure α (bidiscCarlesonBox ζ δ) ≤
            ENNReal.ofReal (c₂ * (δ.1 ^ (α + 2) * δ.2 ^ (α + 2))) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h1D⟩ := weightedDiskAreaMeasure_diskCarlesonBall_bounds α
  refine ⟨c₁ * c₁, c₂ * c₂, mul_pos hc₁ hc₁, mul_pos hc₂ hc₂, fun ζ hζ δ hδ1 hδ2 ↦ ?_⟩
  rw [mem_distinguishedBoundary_iff] at hζ
  obtain ⟨hlo1, hhi1⟩ := h1D ζ.1 hζ.1 δ.1 hδ1
  obtain ⟨hlo2, hhi2⟩ := h1D ζ.2 hζ.2 δ.2 hδ2
  rw [weightedBidiscMeasure_bidiscCarlesonBox α ζ δ]
  have h1nn : 0 ≤ c₁ * δ.1 ^ (α + 2) := mul_nonneg hc₁.le (Real.rpow_nonneg hδ1.1.le _)
  have h2nn : 0 ≤ c₂ * δ.1 ^ (α + 2) := mul_nonneg hc₂.le (Real.rpow_nonneg hδ1.1.le _)
  constructor
  · calc ENNReal.ofReal (c₁ * c₁ * (δ.1 ^ (α + 2) * δ.2 ^ (α + 2)))
        = ENNReal.ofReal (c₁ * δ.1 ^ (α + 2)) * ENNReal.ofReal (c₁ * δ.2 ^ (α + 2)) := by
          rw [← ENNReal.ofReal_mul h1nn]; congr 1; ring
      _ ≤ weightedDiskAreaMeasure α (diskCarlesonBall ζ.1 δ.1) *
            weightedDiskAreaMeasure α (diskCarlesonBall ζ.2 δ.2) := mul_le_mul' hlo1 hlo2
  · calc weightedDiskAreaMeasure α (diskCarlesonBall ζ.1 δ.1) *
            weightedDiskAreaMeasure α (diskCarlesonBall ζ.2 δ.2)
        ≤ ENNReal.ofReal (c₂ * δ.1 ^ (α + 2)) * ENNReal.ofReal (c₂ * δ.2 ^ (α + 2)) :=
          mul_le_mul' hhi1 hhi2
      _ = ENNReal.ofReal (c₂ * c₂ * (δ.1 ^ (α + 2) * δ.2 ^ (α + 2))) := by
          rw [← ENNReal.ofReal_mul h2nn]; congr 1; ring

end CarlesonVolumeBounds

end Complex
