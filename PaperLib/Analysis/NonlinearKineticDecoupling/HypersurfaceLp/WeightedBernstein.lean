module

public import PaperLib.Analysis.HarmonicAnalysis.FourierLocalization
public import PaperLib.Analysis.HarmonicAnalysis.PolynomialWeight
public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceGeometry
public import PaperLib.Analysis.NonlinearKineticDecoupling.LpDecoupling
public import TauCeti.Analysis.Convolution.Young
public import TauCeti.Analysis.Fourier.ChangeOfVariables
public import TauCeti.Analysis.Fourier.Convolution
public import TauCeti.Analysis.Fourier.Decay
public import TauCeti.Analysis.Fourier.LpSpace

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Weighted Localization, $L^2$ Orthogonality, Weighted Bernstein, and Anisotropic Tube Constancy

Under standard Lean axioms, weighted $L^p$ localization, weighted $L^2$ orthogonality, weighted
Bernstein
$L^p \le L^2$ estimates without radius-ratio loss, and anisotropic $L^2$ tube constancy built on
`FourierLocalization`.

## Main declarations

* `MeasureTheory.weighted_lp_localization`: lifts global $\ell^p(L^p)$ decoupling for
  `locBump`-localized pieces to `hpPolyWt10`-weighted $\ell^p(L^p)$ decoupling with the same
  weight on both sides.
* `MeasureTheory.weighted_l2_orthogonality`: weighted $L^2$ almost-orthogonality under bounded
  pointwise overlap of `R⁻¹`-thickened Fourier supports.
* `MeasureTheory.weighted_lp_le_weighted_l2`: weighted Bernstein $L^p \le L^2$ inequality for
  frequency-localized Schwartz functions without radius-ratio loss.
* `MeasureTheory.tubeWeight`, `MeasureTheory.tubeWeight_def`, `MeasureTheory.tubeWeight_pos`,
  `MeasureTheory.tubeWeight_nonneg`, `MeasureTheory.tubeWeight_symm`,
  `MeasureTheory.tubeWeight_peetre`: anisotropic polynomial tube weight and its positivity,
  symmetry, and Peetre submultiplicativity API.
* `MeasureTheory.anisotropic_l2_constancy`: controls isotropic `hpPolyWt10`-averaged $L^2$ energy
  by the dual anisotropic `tubeWeight`-averaged $L^2$ energy for plate-localized Schwartz
  functions.
-/

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

open scoped ENNReal ContDiff FourierTransform RealInnerProductSpace Convolution Pointwise
open scoped SchwartzMap
open Complex Real

section WeightedLocalizationAndBernstein

variable {d : ℕ}

private lemma lintegral_ball_polyWeight_ge {N : ℕ} {R : ℝ} (hR : 0 < R)
    (y x : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ)) * R ^ d) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) ≤
      ∫⁻ z in Metric.closedBall x R, ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z) := by
  have hpt : ∀ z ∈ Metric.closedBall x R,
      ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ)) * hpPolyWt10 (N : ℝ) R y x) ≤
        ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    refine ENNReal.ofReal_le_ofReal ?_
    have hp := polyWeight_peetre_le (r := (N : ℝ)) (Nat.cast_nonneg N) hR x z y
    rw [polyWeight_symm _ _ x y, polyWeight_symm _ _ z y, norm_sub_rev x z] at hp
    have hdiv : 1 + ‖z - x‖ / R ≤ 2 := by
      have : ‖z - x‖ / R ≤ 1 := (div_le_one hR).mpr hz
      linarith
    have hpow : (1 + ‖z - x‖ / R) ^ (N : ℝ) ≤ (2 : ℝ) ^ (N : ℝ) :=
      Real.rpow_le_rpow (by positivity) hdiv (Nat.cast_nonneg N)
    rw [Real.rpow_neg zero_le_two, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    calc hpPolyWt10 (N : ℝ) R y x
        ≤ (1 + ‖z - x‖ / R) ^ (N : ℝ) * hpPolyWt10 (N : ℝ) R y z := hp
      _ ≤ (2 : ℝ) ^ (N : ℝ) * hpPolyWt10 (N : ℝ) R y z := by
          gcongr; exact hpPolyWt10_nonneg hR y z
      _ = hpPolyWt10 (N : ℝ) R y z * (2 : ℝ) ^ (N : ℝ) := mul_comm _ _
  have hvol : volume (Metric.closedBall x R) =
      ENNReal.ofReal (R ^ d) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [Measure.addHaar_closedBall volume x hR.le,
      Measure.addHaar_closedBall volume (0 : EuclideanSpace ℝ (Fin d)) zero_le_one,
      finrank_euclideanSpace_fin, one_pow, ENNReal.ofReal_one, one_mul]
  calc ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ)) * R ^ d) *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)
      = ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ)) * hpPolyWt10 (N : ℝ) R y x) *
          volume (Metric.closedBall x R) := by
        rw [hvol, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        ring
    _ = ∫⁻ _ in Metric.closedBall x R,
          ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ)) * hpPolyWt10 (N : ℝ) R y x) := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ z in Metric.closedBall x R, ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z) :=
        setLIntegral_mono' measurableSet_closedBall hpt

private lemma lintegral_polyWeight_conv_le {N : ℕ} (hN : (d : ℝ) < (N : ℝ)) {R : ℝ} (hR : 0 < R)
    (y x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ z : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z) *
          ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) R z x) ≤
      ENNReal.ofReal (R ^ d * hpPolyWtMass14 d N) *
        ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) := by
  have hpt : ∀ z, ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z) *
        ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) R z x) ≤
      ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) *
        ENNReal.ofReal (hpPolyWt10 (N : ℝ) R x z) := by
    intro z
    rw [← ENNReal.ofReal_mul (hpPolyWt10_nonneg hR y z),
      ← ENNReal.ofReal_mul (hpPolyWt10_nonneg hR y x)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc hpPolyWt10 (N : ℝ) R y z * hpPolyWt10 (2 * (N : ℝ)) R z x
        = (hpPolyWt10 (N : ℝ) R y z * hpPolyWt10 (N : ℝ) R z x) *
            hpPolyWt10 (N : ℝ) R z x := by
          rw [show 2 * (N : ℝ) = (N : ℝ) + (N : ℝ) by ring, ← polyWeight_mul hR z x, ← mul_assoc]
      _ ≤ hpPolyWt10 (N : ℝ) R y x * hpPolyWt10 (N : ℝ) R z x :=
          mul_le_mul_of_nonneg_right
            (hpPolyWt10_peetre (Nat.cast_nonneg N) hR y z x) (hpPolyWt10_nonneg hR z x)
      _ = hpPolyWt10 (N : ℝ) R y x * hpPolyWt10 (N : ℝ) R x z := by
          rw [polyWeight_symm (N : ℝ) R z x]
  calc ∫⁻ z, ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z) *
          ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) R z x)
      ≤ ∫⁻ z, ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R x z) := lintegral_mono hpt
    _ = ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) *
          ∫⁻ z, ENNReal.ofReal (hpPolyWt10 (N : ℝ) R x z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (R ^ d * hpPolyWtMass14 d N) *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) := by
        rw [lintegral_hpPolyWt20 hN hR x, mul_comm]

private lemma volume_unitClosedBall_pos (d : ℕ) :
    0 < (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
  have hpos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one |>.trans_le
      (measure_mono Metric.ball_subset_closedBall)
  exact ENNReal.toReal_pos hpos.ne' measure_closedBall_lt_top.ne

/-- **Weighted $L^p$ localization**: for `N > d` and `p ≥ 1`, there exists `C > 0` depending
only on `d`, `p`, and `N` such that for any scale `R > 0`, constant `D ≥ 0`, center `y`, and
finite family of Schwartz functions `f` whose localizations `schwartzMul (locBump hR z) (f c)`
satisfy the global $\ell^p(L^p)$ decoupling bound with constant `D` for every `z`, the family
satisfies the `hpPolyWt10 (N : ℝ) R y`-weighted $\ell^p(L^p)$ bound with constant
`C * D ^ p`. -/
theorem weighted_lp_localization {d N : ℕ} (hN : (d : ℝ) < (N : ℝ)) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} {R D : ℝ} (hR : 0 < R), 0 ≤ D →
      ∀ (y : EuclideanSpace ℝ (Fin d)) (s : Finset ι)
      (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      (∀ z : EuclideanSpace ℝ (Fin d),
        ∫⁻ x, ‖∑ c ∈ s, (schwartzMul (locBump hR z) (f c) :
            EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p ≤
          ENNReal.ofReal (D ^ p) *
            ∑ c ∈ s, ∫⁻ x, ‖(schwartzMul (locBump hR z) (f c) :
              EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p) →
      ∫⁻ x, ‖∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) ≤
        ENNReal.ofReal (C * D ^ p) *
          ∑ c ∈ s, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
            ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) := by
  have hp0 : 0 < p := by linarith
  let M : ℕ := ⌈(2 * (N : ℝ)) / p⌉₊
  have hMp : 2 * (N : ℝ) ≤ (M : ℝ) * p := (div_le_iff₀ hp0).mp (Nat.le_ceil _)
  obtain ⟨Cb, hCb_pos, hCb⟩ := exists_norm_locBump_le d M
  let V : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hV_pos : 0 < V := volume_unitClosedBall_pos d
  have hV_eq : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
  have hmass_pos : 0 < hpPolyWtMass14 d N := hpPolyWtMass14_pos hN
  let C : ℝ := 2 ^ (N : ℝ) * hpPolyWtMass14 d N * Cb ^ p / V
  refine ⟨C, by positivity, fun {ι} {R D} hR hD y s f hloc ↦ ?_⟩
  have hball_le : ∀ z : EuclideanSpace ℝ (Fin d),
      ∫⁻ x in Metric.closedBall z R,
          ‖∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p ≤
        ENNReal.ofReal (Cb ^ p * D ^ p) *
          ∑ c ∈ s, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
            ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) R z x) := by
    intro z
    have h1 : ∫⁻ x in Metric.closedBall z R,
          ‖∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p ≤
        ∫⁻ x, ‖∑ c ∈ s, (schwartzMul (locBump hR z) (f c) :
            EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p := by
      refine (setLIntegral_mono' measurableSet_closedBall fun x hx ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      have hge := one_le_norm_locBump hR (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx)
      have hsum : ∑ c ∈ s, (schwartzMul (locBump hR z) (f c) :
            EuclideanSpace ℝ (Fin d) → ℂ) x =
          locBump hR z x * ∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ) x := by
        simp [Finset.mul_sum]
      rw [hsum, eNorm_mul]
      refine ENNReal.rpow_le_rpow ?_ hp0.le
      calc ‖∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ
          = 1 * ‖∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ := (one_mul _).symm
        _ ≤ ‖locBump hR z x‖ₑ * ‖∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ := by
            gcongr
            rw [← ofReal_norm, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal hge
    refine h1.trans ((hloc z).trans ?_)
    have hterm : ∀ c ∈ s,
        ∫⁻ x, ‖(schwartzMul (locBump hR z) (f c) :
              EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p ≤
          ENNReal.ofReal (Cb ^ p) *
            ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
              ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) R z x) := fun c _ ↦ by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x ↦ ?_
      simp only [schwartzMul_apply, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      have hloc_le : ‖locBump hR z x‖ₑ ^ p ≤
          ENNReal.ofReal (Cb ^ p) * ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) R z x) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖locBump hR z x‖ ^ p
            ≤ (Cb * hpPolyWt10 (M : ℝ) R z x) ^ p :=
              Real.rpow_le_rpow (norm_nonneg _) (hCb hR z x) hp0.le
          _ = Cb ^ p * hpPolyWt10 ((M : ℝ) * p) R z x := by
              rw [Real.mul_rpow hCb_pos.le (hpPolyWt10_nonneg hR z x), polyWeight_rpow hR]
          _ ≤ Cb ^ p * hpPolyWt10 (2 * (N : ℝ)) R z x := by
              gcongr
              exact polyWeight_antitone_exp hMp hR z x
      calc ‖locBump hR z x‖ₑ ^ p * ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p
          ≤ (ENNReal.ofReal (Cb ^ p) * ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) R z x)) *
              ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p :=
            mul_le_mul_left hloc_le _
        _ = ENNReal.ofReal (Cb ^ p) * (‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
              ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) R z x)) := by ring
    calc ENNReal.ofReal (D ^ p) *
            ∑ c ∈ s, ∫⁻ x, ‖(schwartzMul (locBump hR z) (f c) :
              EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p
        ≤ ENNReal.ofReal (D ^ p) *
            ∑ c ∈ s, (ENNReal.ofReal (Cb ^ p) *
              ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
                ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) R z x)) :=
          mul_le_mul_right (Finset.sum_le_sum hterm) _
      _ = ENNReal.ofReal (Cb ^ p * D ^ p) *
            ∑ c ∈ s, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
              ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) R z x) := by
          rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm (D ^ p)]
  -- Integrate `hball_le z` against `hpPolyWt10 N R y z dz`.
  let F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun x ↦ ‖∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p
  have hF_meas : Measurable F :=
    (continuous_finsetSum s fun c _ ↦ (f c).continuous).eNorm.measurable.pow_const p
  have hind_meas : Measurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y q.1) *
          (Metric.closedBall q.1 R).indicator F q.2) := by
    have hset : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        ‖q.2 - q.1‖ ≤ R} :=
      isClosed_le (continuous_snd.sub continuous_fst).norm continuous_const |>.measurableSet
    have heq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y q.1) *
            (Metric.closedBall q.1 R).indicator F q.2) =
        fun q ↦ ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y q.1) *
          {q | ‖q.2 - q.1‖ ≤ R}.indicator (fun q ↦ F q.2) q := by
      ext ⟨z, x⟩
      by_cases h : ‖x - z‖ ≤ R <;> simp [Set.indicator, Metric.mem_closedBall, dist_eq_norm, h]
    rw [heq]
    exact (ENNReal.continuous_ofReal.comp ((continuous_hpPolyWt21 hR).comp
      (continuous_const.prodMk continuous_fst))).measurable.mul
      ((hF_meas.comp measurable_snd).indicator hset)
  have hlhs_swap :
      ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ)) * R ^ d * V) *
          ∫⁻ x, F x * ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) ≤
        ∫⁻ z, ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z) *
          ∫⁻ x in Metric.closedBall z R, F x := by
    have hsw : ∫⁻ z, ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z) *
          ∫⁻ x in Metric.closedBall z R, F x =
        ∫⁻ x, F x * ∫⁻ z in Metric.closedBall x R, ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z) := by
      calc ∫⁻ z, ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z) *
              ∫⁻ x in Metric.closedBall z R, F x
          = ∫⁻ z, ∫⁻ x, ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z) *
              (Metric.closedBall z R).indicator F x := by
            refine lintegral_congr fun z ↦ ?_
            rw [← lintegral_indicator measurableSet_closedBall,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ = ∫⁻ x, ∫⁻ z, ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z) *
              (Metric.closedBall z R).indicator F x :=
            lintegral_lintegral_swap hind_meas.aemeasurable
        _ = ∫⁻ x, F x * ∫⁻ z in Metric.closedBall x R,
              ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z) := by
            refine lintegral_congr fun x ↦ ?_
            rw [← lintegral_indicator measurableSet_closedBall, ← lintegral_const_mul'' _]
            · refine lintegral_congr fun z ↦ ?_
              by_cases h : ‖x - z‖ ≤ R
              · have h' : ‖z - x‖ ≤ R := by rwa [norm_sub_rev]
                simp [Set.indicator, Metric.mem_closedBall, dist_eq_norm, h, h', mul_comm]
              · have h' : ¬ ‖z - x‖ ≤ R := by rwa [norm_sub_rev]
                simp [Set.indicator, Metric.mem_closedBall, dist_eq_norm, h, h']
            · exact ((ENNReal.continuous_ofReal.comp ((continuous_hpPolyWt21 hR).comp
                (continuous_const.prodMk continuous_id))).measurable.indicator
                measurableSet_closedBall).aemeasurable
    rw [hsw, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    have hge := lintegral_ball_polyWeight_ge (N := N) hR y x
    rw [hV_eq, ← ENNReal.ofReal_mul (by positivity)] at hge
    calc ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ)) * R ^ d * V) *
            (F x * ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x))
        = F x * (ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ)) * R ^ d * V) *
            ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)) := by ring
      _ ≤ F x * ∫⁻ z in Metric.closedBall x R, ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z) :=
          mul_le_mul_right hge _
  have hrhs_swap :
      ∫⁻ z, ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z) *
          (ENNReal.ofReal (Cb ^ p * D ^ p) *
            ∑ c ∈ s, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
              ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) R z x)) ≤
        ENNReal.ofReal (Cb ^ p * D ^ p * (R ^ d * hpPolyWtMass14 d N)) *
          ∑ c ∈ s, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
            ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) := by
    have hrew : ∀ z, ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z) *
          (ENNReal.ofReal (Cb ^ p * D ^ p) *
            ∑ c ∈ s, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
              ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) R z x)) =
        ENNReal.ofReal (Cb ^ p * D ^ p) *
          ∑ c ∈ s, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
            (ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z) *
              ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) R z x)) := fun z ↦ by
      rw [← mul_assoc, mul_comm (ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z)), mul_assoc,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun x ↦ by ring
    simp_rw [hrew]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum s (fun c _ ↦ ?_)]
    · have hterm : ∀ c ∈ s,
          ∫⁻ z, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
              (ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z) *
                ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) R z x)) ≤
            ENNReal.ofReal (R ^ d * hpPolyWtMass14 d N) *
              ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
                ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) := fun c _ ↦ by
        have hm : Measurable
            (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) q.2‖ₑ ^ p *
                (ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y q.1) *
                  ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) R q.1 q.2))) :=
          (((f c).continuous.comp continuous_snd).eNorm.measurable.pow_const p).mul
            ((ENNReal.continuous_ofReal.comp ((continuous_hpPolyWt21 hR).comp
              (continuous_const.prodMk continuous_fst))).measurable.mul
              (ENNReal.continuous_ofReal.comp (continuous_hpPolyWt21 hR)).measurable)
        rw [lintegral_lintegral_swap hm.aemeasurable,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x ↦ ?_
        have hmeas_z : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
            ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z) *
              ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) R z x)) :=
          (ENNReal.continuous_ofReal.comp ((continuous_hpPolyWt21 hR).comp
            (continuous_const.prodMk continuous_id))).measurable.mul
            (ENNReal.continuous_ofReal.comp ((continuous_hpPolyWt21 hR).comp
              (continuous_id.prodMk continuous_const))).measurable
        rw [lintegral_const_mul'' _ hmeas_z.aemeasurable]
        calc ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
                ∫⁻ z, ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z) *
                  ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) R z x)
            ≤ ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
                (ENNReal.ofReal (R ^ d * hpPolyWtMass14 d N) *
                  ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)) :=
              mul_le_mul_right (lintegral_polyWeight_conv_le hN hR y x) _
          _ = ENNReal.ofReal (R ^ d * hpPolyWtMass14 d N) *
                (‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
                  ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)) := by ring
      calc ENNReal.ofReal (Cb ^ p * D ^ p) *
              ∑ c ∈ s, ∫⁻ z, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
                (ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y z) *
                  ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) R z x))
          ≤ ENNReal.ofReal (Cb ^ p * D ^ p) *
              ∑ c ∈ s, (ENNReal.ofReal (R ^ d * hpPolyWtMass14 d N) *
                ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
                  ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)) :=
            mul_le_mul_right (Finset.sum_le_sum hterm) _
        _ = ENNReal.ofReal (Cb ^ p * D ^ p * (R ^ d * hpPolyWtMass14 d N)) *
              ∑ c ∈ s, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
                ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) := by
            rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    · have hm : Measurable
          (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) q.2‖ₑ ^ p *
              (ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y q.1) *
                ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ)) R q.1 q.2))) :=
        (((f c).continuous.comp continuous_snd).eNorm.measurable.pow_const p).mul
          ((ENNReal.continuous_ofReal.comp ((continuous_hpPolyWt21 hR).comp
            (continuous_const.prodMk continuous_fst))).measurable.mul
            (ENNReal.continuous_ofReal.comp (continuous_hpPolyWt21 hR)).measurable)
      exact hm.lintegral_prod_right'
  have hcomb : ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ)) * R ^ d * V) *
        ∫⁻ x, F x * ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) ≤
      ENNReal.ofReal (Cb ^ p * D ^ p * (R ^ d * hpPolyWtMass14 d N)) *
        ∑ c ∈ s, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) := by
    refine hlhs_swap.trans ((lintegral_mono fun z ↦ ?_).trans hrhs_swap)
    exact mul_le_mul_right (hball_le z) _
  have hscale_pos : 0 < (2 : ℝ) ^ (-(N : ℝ)) * R ^ d * V := by positivity
  have hcancel : Cb ^ p * D ^ p * (R ^ d * hpPolyWtMass14 d N) =
      ((2 : ℝ) ^ (-(N : ℝ)) * R ^ d * V) * (C * D ^ p) := by
    have h2 : (2 : ℝ) ^ (-(N : ℝ)) * (2 : ℝ) ^ (N : ℝ) = 1 := by
      rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
    dsimp only [C]
    field_simp [hV_pos.ne']
    rw [mul_assoc, h2, mul_one]
  rw [hcancel, ENNReal.ofReal_mul hscale_pos.le,
    mul_assoc (ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ)) * R ^ d * V))] at hcomb
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hscale_pos).ne'
    ENNReal.ofReal_ne_top).mp hcomb

/-- **Weighted $L^2$ orthogonality**: for `N > d`, there exists `C > 0` depending only on `d`
and `N` such that for any `R > 0`, overlap bound `B : ℕ`, center `y`, and finite family of
Schwartz functions `f` whose `R⁻¹`-thickened Fourier supports have pointwise overlap at most `B`,
the squared `hpPolyWt10 (N : ℝ) R y`-weighted $L^2$ norm of `∑ c ∈ s, f c` is bounded by
`C * B` times the sum of the squared weighted $L^2$ norms of `f c`. -/
theorem weighted_l2_orthogonality {d N : ℕ} (hN : (d : ℝ) < (N : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} {R : ℝ}, 0 < R → ∀ (B : ℕ)
      (y : EuclideanSpace ℝ (Fin d)) (s : Finset ι)
      (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      (∀ ξ : EuclideanSpace ℝ (Fin d), ∃ t : Finset ι, t ⊆ s ∧ t.card ≤ B ∧
        ∀ c ∈ s,
          ξ ∈ tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin d) → ℂ)) + Metric.closedBall 0 R⁻¹ →
            c ∈ t) →
      ∫⁻ x, ‖∑ c ∈ s, (f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ (2 : ℝ) *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) ≤
        ENNReal.ofReal (C * (B : ℝ)) *
          ∑ c ∈ s, ∫⁻ x, ‖(f c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ (2 : ℝ) *
            ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x) := by
  obtain ⟨C, hC0, hloc⟩ := weighted_lp_localization (d := d) hN (p := 2) (by norm_num)
  refine ⟨C, hC0, fun {ι} {R} hR B y s f hov ↦ ?_⟩
  have hB : 0 ≤ Real.sqrt (B : ℝ) := Real.sqrt_nonneg _
  have hsqB : Real.sqrt (B : ℝ) ^ (2 : ℝ) = (B : ℝ) := by
    rw [Real.rpow_two, Real.sq_sqrt (Nat.cast_nonneg B)]
  suffices hstep : ∀ z : EuclideanSpace ℝ (Fin d),
      ∫⁻ x, ‖∑ c ∈ s, (schwartzMul (locBump hR z) (f c) : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^
          (2 : ℝ) ≤
        ENNReal.ofReal (Real.sqrt (B : ℝ) ^ (2 : ℝ)) *
          ∑ c ∈ s, ∫⁻ x,
            ‖(schwartzMul (locBump hR z) (f c) : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ (2 : ℝ) by
    simpa only [hsqB] using hloc hR hB y s f hstep
  intro z
  -- Global Plancherel `L²` orthogonality for `g c = locBump hR z * f c`.
  let g : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun c ↦ schwartzMul (locBump hR z) (f c)
  have hpl_sum : ∫⁻ x, ‖∑ c ∈ s, (g c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ (2 : ℝ) =
      ∫⁻ ξ, ‖∑ c ∈ s, 𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ₑ ^ (2 : ℝ) := by
    let G : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := ∑ c ∈ s, g c
    have hG_coe : (G : EuclideanSpace ℝ (Fin d) → ℂ) =
        ∑ c ∈ s, (g c : EuclideanSpace ℝ (Fin d) → ℂ) := by
      ext x; simp [G]
    have hFG_coe : 𝓕 (G : EuclideanSpace ℝ (Fin d) → ℂ) =
        ∑ c ∈ s, 𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) := by
      ext ξ
      rw [hG_coe]
      have hterm_int : ∀ c, Integrable
          (fun x : EuclideanSpace ℝ (Fin d) ↦ 𝐞 (-⟪x, ξ⟫) • (g c : _ → ℂ) x) volume := fun c ↦ by
        refine (g c).integrable.norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
        · exact ((Real.continuous_fourierChar.comp (continuous_inner.comp
            (continuous_id.prodMk continuous_const)).neg).smul
            (g c).continuous).aestronglyMeasurable
        · simp [Circle.norm_smul]
      have hsum_int : ∀ t : Finset ι,
          Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
            ∑ c ∈ t, 𝐞 (-⟪x, ξ⟫) • (g c : _ → ℂ) x) volume := fun t ↦
        Finset.cons_induction (by simp)
          (fun a t' ha ih ↦ by
            simp only [Finset.sum_cons]
            exact (hterm_int a).add ih) t
      have hlin : ∀ t : Finset ι,
          ∫ x : EuclideanSpace ℝ (Fin d),
              (∑ c ∈ t, 𝐞 (-⟪x, ξ⟫) • (g c : _ → ℂ) x) =
            ∑ c ∈ t, ∫ x : EuclideanSpace ℝ (Fin d), 𝐞 (-⟪x, ξ⟫) • (g c : _ → ℂ) x := fun t ↦
        Finset.cons_induction (by simp) (fun a t' ha ih ↦ by
          simp only [Finset.sum_cons]
          rw [integral_add (hterm_int a) (hsum_int t'), ih]) t
      simp only [Real.fourier_eq, Finset.sum_apply, Finset.smul_sum]
      exact hlin s
    have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have hpl := G.integrable.eLpNorm_fourier_two_eq (G.memLp 2 h20 volume)
    have h2t : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := by norm_num
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h20 h2t
        (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 G).continuous.aestronglyMeasurable),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal h20 h2t G.continuous.aestronglyMeasurable] at hpl
    have hpow := congrArg (fun t : ℝ≥0∞ ↦ t ^ (2 : ℝ)) hpl
    simp only [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hpow
    rw [hFG_coe, hG_coe] at hpow
    simpa only [Finset.sum_apply] using hpow.symm
  have hpl_each : ∀ c ∈ s,
      ∫⁻ ξ, ‖𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ₑ ^ (2 : ℝ) =
        ∫⁻ x, ‖(g c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ (2 : ℝ) := fun c _ ↦ by
    have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have hpl := (g c).integrable.eLpNorm_fourier_two_eq ((g c).memLp 2 h20 volume)
    have h2t : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := by norm_num
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h20 h2t
        (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 (g c)).continuous.aestronglyMeasurable),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal h20 h2t (g c).continuous.aestronglyMeasurable] at hpl
    have hpow := congrArg (fun t : ℝ≥0∞ ↦ t ^ (2 : ℝ)) hpl
    simp only [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hpow
    exact hpow
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖∑ c ∈ s, 𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (B : ℝ) *
          ∑ c ∈ s, ‖𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ₑ ^ (2 : ℝ) := by
    intro ξ
    obtain ⟨sξ, hsξ_sub, hsξ_card, hsξ_mem⟩ := hov ξ
    have hsum_eq : ∑ c ∈ s, 𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ =
        ∑ c ∈ sξ, 𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ := by
      refine (Finset.sum_subset hsξ_sub fun c hc hnot ↦ ?_).symm
      have hnot' :
          ξ ∉ tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin d) → ℂ)) + Metric.closedBall 0 R⁻¹ :=
        fun hm ↦ hnot (hsξ_mem c hc hm)
      exact image_eq_zero_of_notMem_tsupport
        (fun hm ↦ hnot' (tsupport_fourier_locBump_mul_subset hR z (f c) hm))
    rw [hsum_eq]
    have hcs : ‖∑ c ∈ sξ, 𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ^ 2 ≤
        (sξ.card : ℝ) * ∑ c ∈ sξ, ‖𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ^ 2 := by
      calc ‖∑ c ∈ sξ, 𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ^ 2
          ≤ (∑ c ∈ sξ, ‖𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (sξ.card : ℝ) * ∑ c ∈ sξ, ‖𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ^ 2 := by
            simpa using Finset.sum_mul_sq_le_sq_mul_sq sξ (fun _ ↦ (1 : ℝ))
              (fun c ↦ ‖𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖)
    have hle : ‖∑ c ∈ sξ, 𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ^ 2 ≤
        (B : ℝ) * ∑ c ∈ s, ‖𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ^ 2 := by
      calc ‖∑ c ∈ sξ, 𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ^ 2
          ≤ (sξ.card : ℝ) * ∑ c ∈ sξ, ‖𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ^ 2 := hcs
        _ ≤ (B : ℝ) * ∑ c ∈ s, ‖𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ^ 2 :=
            mul_le_mul (Nat.cast_le.mpr hsξ_card)
              (Finset.sum_le_sum_of_subset_of_nonneg hsξ_sub fun _ _ _ ↦ sq_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg B)
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      Real.rpow_two]
    calc ENNReal.ofReal (‖∑ c ∈ sξ, 𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ^ 2)
        ≤ ENNReal.ofReal ((B : ℝ) * ∑ c ∈ s, ‖𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (B : ℝ) *
            ∑ c ∈ s, ‖𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ₑ ^ (2 : ℝ) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg B),
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
          congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
            Real.rpow_two]
  rw [hpl_sum, hsqB]
  calc ∫⁻ ξ, ‖∑ c ∈ s, 𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ ξ, ENNReal.ofReal (B : ℝ) *
          ∑ c ∈ s, ‖𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ₑ ^ (2 : ℝ) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (B : ℝ) *
          ∑ c ∈ s, ∫⁻ ξ, ‖𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ₑ ^ (2 : ℝ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum s]
        intro c _
        have hc : Continuous (𝓕 (g c : EuclideanSpace ℝ (Fin d) → ℂ)) := by
          rw [← SchwartzMap.fourier_coe]; exact (𝓕 (g c)).continuous
        exact hc.eNorm.measurable.pow_const (2 : ℝ)
    _ = ENNReal.ofReal (B : ℝ) *
          ∑ c ∈ s, ∫⁻ x, ‖(g c : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ (2 : ℝ) := by
        congr 1; exact Finset.sum_congr rfl hpl_each

/-- **Weighted Bernstein $L^p \le L^2$ inequality** with zero radius-ratio loss: for `N > d`
and `2 ≤ p`, there exists `C > 0` depending only on `d`, `p`, and `N` such that for all
`r₀ > 0`, `R > 0` with `1 ≤ r₀ * R`, centers `ξ₀` and `y`, and any Schwartz function `f` with
`tsupport (𝓕 f) ⊆ Metric.closedBall ξ₀ (4 * r₀)`, the `hpPolyWt10 (N : ℝ) R y`-weighted $L^p$
norm of `f` is at most `C * r₀ ^ (d * (1 / 2 - 1 / p))` times its
`hpPolyWt10 (2 * N / p) R y`-weighted $L^2$ norm. -/
theorem weighted_lp_le_weighted_l2 {d N : ℕ} (hN : (d : ℝ) < (N : ℝ)) {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r₀ R : ℝ}, 0 < r₀ → 0 < R → 1 ≤ r₀ * R →
      ∀ (ξ₀ y : EuclideanSpace ℝ (Fin d)) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      tsupport (𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ)) ⊆ Metric.closedBall ξ₀ (4 * r₀) →
      (∫⁻ x, ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
          ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)) ^ (1 / p) ≤
        ENNReal.ofReal (C * r₀ ^ ((d : ℝ) * (1 / 2 - 1 / p))) *
          (∫⁻ x, ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ (2 : ℝ) *
            ENNReal.ofReal (hpPolyWt10 (2 * (N : ℝ) / p) R y x)) ^ (1 / 2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  let M : ℕ := 2 * N + d + 1
  obtain ⟨Ck, hCk0, hCk⟩ := norm_sq_le_reproducing_kernel d M
  have hq : 1 ≤ p / 2 := by linarith
  have hMp_gt : (d : ℝ) < ((N + d + 1 : ℕ) : ℝ) * (p / 2) := by
    have h1 : (d : ℝ) < ((N + d + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  have hmass_pos : 0 < hpPolyWtMass14 d (((N + d + 1 : ℕ) : ℝ) * (p / 2)) :=
    hpPolyWtMass14_pos hMp_gt
  let C : ℝ := Real.sqrt (Ck * (hpPolyWtMass14 d (((N + d + 1 : ℕ) : ℝ) * (p / 2))) ^ (2 / p))
  refine ⟨C, by positivity, fun {r₀ R} hr₀ hR hrR ξ₀ y f hsupp ↦ ?_⟩
  let A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 r₀ hr₀.ne')
  have hA_adj : ∀ u, cleAdjoint A u = r₀ • u := by
    intro u
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [cleAdjoint_inner_left]
    simp [A, real_inner_smul_left, real_inner_smul_right]
  have hdetA : |(cleAdjoint A).toLinearEquiv.toLinearMap.det| = r₀ ^ d := by
    have hlm : (cleAdjoint A).toLinearEquiv.toLinearMap = r₀ • LinearMap.id :=
      LinearMap.ext fun u ↦ hA_adj u
    rw [hlm, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos hr₀ d)]
  have hsuppA : ∀ ξ ∈ tsupport (𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ)), ‖A.symm (ξ - ξ₀)‖ ≤ 4 := by
    intro ξ hξ
    have hm := hsupp hξ
    rw [Metric.mem_closedBall, dist_eq_norm] at hm
    change ‖r₀⁻¹ • (ξ - ξ₀)‖ ≤ 4
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₀), ← div_eq_inv_mul]
    exact (div_le_iff₀ hr₀).mpr (by linarith)
  -- Pointwise convolution domination for `‖f x‖² * w_{2N/p, R, y}(x)`.
  let w2 : ℝ := 2 * (N : ℝ) / p
  have hw2_nn : 0 ≤ w2 := by positivity
  have hw2_le_N : w2 ≤ (N : ℝ) := by
    have h1 : 2 / p ≤ 1 := (div_le_one hp0).mpr hp
    have h2 : 2 * (N : ℝ) / p = (N : ℝ) * (2 / p) := by ring
    dsimp only [w2]
    rw [h2]; nlinarith [Nat.cast_nonneg (α := ℝ) N]
  let hker : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun u ↦ ENNReal.ofReal (r₀ ^ d * (1 + r₀ * ‖u‖) ^ (-((N + d + 1 : ℕ) : ℝ)))
  let gfun : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun z ↦ ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) z‖ₑ ^ (2 : ℝ) *
      ENNReal.ofReal (hpPolyWt10 w2 R y z)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ (2 : ℝ) *
          ENNReal.ofReal (hpPolyWt10 w2 R y x) ≤
        ENNReal.ofReal Ck * (hker ⋆ₗ[volume] gfun) x := by
    intro x
    have hk := hCk A ξ₀ f hsuppA x
    rw [hdetA] at hk
    have hpeetre : ∀ z : EuclideanSpace ℝ (Fin d),
        hpPolyWt10 w2 R y x * (1 + ‖cleAdjoint A (x - z)‖) ^ (-(M : ℝ)) ≤
          (1 + r₀ * ‖x - z‖) ^ (-((N + d + 1 : ℕ) : ℝ)) * hpPolyWt10 w2 R y z := by
      intro z
      rw [hA_adj, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
      have hpe := polyWeight_peetre_le hw2_nn hR x z y
      rw [polyWeight_symm _ _ x y, polyWeight_symm _ _ z y] at hpe
      have hcmp : 1 + ‖x - z‖ / R ≤ 1 + r₀ * ‖x - z‖ := by
        have h1 : ‖x - z‖ / R ≤ r₀ * ‖x - z‖ := by
          rw [div_le_iff₀ hR]
          nlinarith [norm_nonneg (x - z)]
        linarith
      have hpow1 : (1 + ‖x - z‖ / R) ^ w2 ≤ (1 + r₀ * ‖x - z‖) ^ (N : ℝ) := by
        calc (1 + ‖x - z‖ / R) ^ w2
            ≤ (1 + r₀ * ‖x - z‖) ^ w2 := Real.rpow_le_rpow (by positivity) hcmp hw2_nn
          _ ≤ (1 + r₀ * ‖x - z‖) ^ (N : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le
                (by linarith [mul_nonneg hr₀.le (norm_nonneg (x - z))]) hw2_le_N
      have hM : (N : ℝ) - (M : ℝ) = -((N + d + 1 : ℕ) : ℝ) := by
        dsimp only [M]; push_cast; ring
      calc hpPolyWt10 w2 R y x * (1 + r₀ * ‖x - z‖) ^ (-(M : ℝ))
          ≤ ((1 + ‖x - z‖ / R) ^ w2 * hpPolyWt10 w2 R y z) *
              (1 + r₀ * ‖x - z‖) ^ (-(M : ℝ)) := by gcongr
        _ ≤ ((1 + r₀ * ‖x - z‖) ^ (N : ℝ) * hpPolyWt10 w2 R y z) *
              (1 + r₀ * ‖x - z‖) ^ (-(M : ℝ)) := by
            gcongr; exact hpPolyWt10_nonneg hR y z
        _ = (1 + r₀ * ‖x - z‖) ^ ((N : ℝ) + (-(M : ℝ))) * hpPolyWt10 w2 R y z := by
            rw [Real.rpow_add (by positivity)]; ring
        _ = (1 + r₀ * ‖x - z‖) ^ (-((N + d + 1 : ℕ) : ℝ)) * hpPolyWt10 w2 R y z := by
            rw [← sub_eq_add_neg, hM]
    have hreal : ‖f x‖ ^ 2 * hpPolyWt10 w2 R y x ≤
        Ck * ∫ z : EuclideanSpace ℝ (Fin d),
          (r₀ ^ d * (1 + r₀ * ‖x - z‖) ^ (-((N + d + 1 : ℕ) : ℝ))) *
            (‖f z‖ ^ 2 * hpPolyWt10 w2 R y z) := by
      have h1 : ‖f x‖ ^ 2 * hpPolyWt10 w2 R y x ≤
          Ck * r₀ ^ d * ∫ z, hpPolyWt10 w2 R y x *
            (1 + ‖cleAdjoint A (x - z)‖) ^ (-(M : ℝ)) * ‖f z‖ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hk (hpPolyWt10_nonneg (r := w2) hR y x)
        have heq : Ck * r₀ ^ d *
              (∫ z, (1 + ‖cleAdjoint A (x - z)‖) ^ (-(M : ℝ)) * ‖f z‖ ^ 2) *
              hpPolyWt10 w2 R y x =
            Ck * r₀ ^ d * ∫ z, hpPolyWt10 w2 R y x *
              (1 + ‖cleAdjoint A (x - z)‖) ^ (-(M : ℝ)) * ‖f z‖ ^ 2 := by
          rw [mul_assoc (Ck * r₀ ^ d), mul_comm _ (hpPolyWt10 w2 R y x),
            ← integral_const_mul]
          congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
        linarith
      have hint1 : Integrable (fun z ↦ hpPolyWt10 w2 R y x *
          (1 + ‖cleAdjoint A (x - z)‖) ^ (-(M : ℝ)) * ‖f z‖ ^ 2) volume := by
        have hf2 : Integrable (fun z ↦ ‖f z‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq f.continuous.norm.aestronglyMeasurable).mp
            (f.memLp 2 (by norm_num) volume).norm
        refine (hf2.const_mul (hpPolyWt10 w2 R y x)).mono' ?_
          (Filter.Eventually.of_forall fun z ↦ ?_)
        · exact ((continuous_const.mul (Continuous.rpow (continuous_const.add
            ((cleAdjoint A).continuous.comp (continuous_const.sub continuous_id)).norm)
            continuous_const
            (fun _ ↦ Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)).ne'))).mul
            (f.continuous.norm.pow 2)).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hpPolyWt10_nonneg hR y x)
            (Real.rpow_nonneg (by positivity) _)) (sq_nonneg _))]
          have hle1 : (1 + ‖cleAdjoint A (x - z)‖) ^ (-(M : ℝ)) ≤ 1 := by
            rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
            exact inv_le_one_of_one_le₀
              (one_le_pow₀ (by linarith [norm_nonneg (cleAdjoint A (x - z))]))
          have hnn : 0 ≤ hpPolyWt10 w2 R y x * ‖f z‖ ^ 2 :=
            mul_nonneg (hpPolyWt10_nonneg hR y x) (sq_nonneg _)
          nlinarith
      have hint2 : Integrable (fun z ↦
          (1 + r₀ * ‖x - z‖) ^ (-((N + d + 1 : ℕ) : ℝ)) *
            (‖f z‖ ^ 2 * hpPolyWt10 w2 R y z)) volume := by
        have hf2 : Integrable (fun z ↦ ‖f z‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq f.continuous.norm.aestronglyMeasurable).mp
            (f.memLp 2 (by norm_num) volume).norm
        refine hf2.mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
        · exact ((Continuous.rpow (continuous_const.add
            (continuous_const.mul (continuous_const.sub continuous_id).norm))
            continuous_const
            (fun _ ↦ Or.inl (add_pos_of_pos_of_nonneg zero_lt_one
              (mul_nonneg hr₀.le (norm_nonneg _))).ne')).mul
            ((f.continuous.norm.pow 2).mul ((continuous_hpPolyWt21 hR).comp
              (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (mul_nonneg (sq_nonneg _) (hpPolyWt10_nonneg hR y z)))]
          have hle1 : (1 + r₀ * ‖x - z‖) ^ (-((N + d + 1 : ℕ) : ℝ)) ≤ 1 := by
            rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
            exact inv_le_one_of_one_le₀
              (one_le_pow₀ (by linarith [mul_nonneg hr₀.le (norm_nonneg (x - z))]))
          have hle2 : hpPolyWt10 w2 R y z ≤ 1 := hpPolyWt10_le_one hw2_nn hR y z
          calc (1 + r₀ * ‖x - z‖) ^ (-((N + d + 1 : ℕ) : ℝ)) *
                (‖f z‖ ^ 2 * hpPolyWt10 w2 R y z)
              ≤ 1 * (‖f z‖ ^ 2 * 1) :=
                mul_le_mul hle1 (mul_le_mul_of_nonneg_left hle2 (sq_nonneg _))
                  (mul_nonneg (sq_nonneg _) (hpPolyWt10_nonneg (r := w2) hR y z)) zero_le_one
            _ = ‖f z‖ ^ 2 := by ring
      calc ‖f x‖ ^ 2 * hpPolyWt10 w2 R y x
          ≤ Ck * r₀ ^ d * ∫ z, hpPolyWt10 w2 R y x *
              (1 + ‖cleAdjoint A (x - z)‖) ^ (-(M : ℝ)) * ‖f z‖ ^ 2 := h1
        _ ≤ Ck * r₀ ^ d * ∫ z, (1 + r₀ * ‖x - z‖) ^ (-((N + d + 1 : ℕ) : ℝ)) *
              (‖f z‖ ^ 2 * hpPolyWt10 w2 R y z) := by
            refine mul_le_mul_of_nonneg_left (integral_mono hint1 hint2 fun z ↦ ?_) (by positivity)
            have hpz := hpeetre z
            have hmul := mul_le_mul_of_nonneg_right hpz (sq_nonneg ‖f z‖)
            linarith
        _ = Ck * ∫ z, (r₀ ^ d * (1 + r₀ * ‖x - z‖) ^ (-((N + d + 1 : ℕ) : ℝ))) *
              (‖f z‖ ^ 2 * hpPolyWt10 w2 R y z) := by
            rw [mul_assoc Ck, ← integral_const_mul]
            congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
    have hlconv : ENNReal.ofReal (∫ z : EuclideanSpace ℝ (Fin d),
          (r₀ ^ d * (1 + r₀ * ‖x - z‖) ^ (-((N + d + 1 : ℕ) : ℝ))) *
            (‖f z‖ ^ 2 * hpPolyWt10 w2 R y z)) =
        (hker ⋆ₗ[volume] gfun) x := by
      have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
          (r₀ ^ d * (1 + r₀ * ‖x - z‖) ^ (-((N + d + 1 : ℕ) : ℝ))) *
            (‖f z‖ ^ 2 * hpPolyWt10 w2 R y z)) volume := by
        have hf2 : Integrable (fun z ↦ ‖f z‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq f.continuous.norm.aestronglyMeasurable).mp
            (f.memLp 2 (by norm_num) volume).norm
        refine (hf2.const_mul (r₀ ^ d)).mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
        · exact ((continuous_const.mul (Continuous.rpow (continuous_const.add
            (continuous_const.mul (continuous_const.sub continuous_id).norm))
            continuous_const
            (fun _ ↦ Or.inl (add_pos_of_pos_of_nonneg zero_lt_one
              (mul_nonneg hr₀.le (norm_nonneg _))).ne'))).mul
            ((f.continuous.norm.pow 2).mul ((continuous_hpPolyWt21 hR).comp
              (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg
            (mul_nonneg (pow_nonneg hr₀.le d) (Real.rpow_nonneg (by positivity) _))
            (mul_nonneg (sq_nonneg _) (hpPolyWt10_nonneg hR y z)))]
          have hle1 : (1 + r₀ * ‖x - z‖) ^ (-((N + d + 1 : ℕ) : ℝ)) ≤ 1 := by
            rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
            exact inv_le_one_of_one_le₀
              (one_le_pow₀ (by linarith [mul_nonneg hr₀.le (norm_nonneg (x - z))]))
          have hle2 : hpPolyWt10 w2 R y z ≤ 1 := hpPolyWt10_le_one hw2_nn hR y z
          calc r₀ ^ d * (1 + r₀ * ‖x - z‖) ^ (-((N + d + 1 : ℕ) : ℝ)) *
                (‖f z‖ ^ 2 * hpPolyWt10 w2 R y z)
              ≤ (r₀ ^ d * 1) * (‖f z‖ ^ 2 * 1) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hle1 (pow_nonneg hr₀.le d))
                  (mul_le_mul_of_nonneg_left hle2 (sq_nonneg _))
                  (mul_nonneg (sq_nonneg _) (hpPolyWt10_nonneg (r := w2) hR y z))
                  (by positivity)
            _ = r₀ ^ d * ‖f z‖ ^ 2 := by ring
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun z ↦ mul_nonneg
          (mul_nonneg (pow_nonneg hr₀.le d) (Real.rpow_nonneg (by positivity) _))
          (mul_nonneg (sq_nonneg _) (hpPolyWt10_nonneg hR y z)))]
      rw [lconvolution_def, ← lintegral_sub_left_eq_self (fun u ↦ hker u * gfun (-u + x)) x]
      refine lintegral_congr fun z ↦ ?_
      have hsub : -(x - z) + x = z := by abel
      rw [hsub, ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr₀.le d)
          (Real.rpow_nonneg (by positivity) _)),
        ENNReal.ofReal_mul (sq_nonneg _)]
      dsimp only [hker, gfun]
      congr 2
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      Real.rpow_two, ← ENNReal.ofReal_mul (sq_nonneg _), ← hlconv,
      ← ENNReal.ofReal_mul hCk0.le]
    exact ENNReal.ofReal_le_ofReal hreal
  -- Apply Young `L^(p/2) ⋆ L^1 → L^(p/2)` (`eLpNorm_lconvolution_le`).
  set q : ℝ≥0∞ := ENNReal.ofReal (p / 2)
  have hq1 : 1 ≤ q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hqtop : q ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hqtoReal : q.toReal = p / 2 := ENNReal.toReal_ofReal (by linarith)
  have hhker_meas : AEMeasurable hker volume := by
    have hc : Continuous hker := ENNReal.continuous_ofReal.comp (continuous_const.mul
      (Continuous.rpow (continuous_const.add (continuous_const.mul continuous_norm))
        continuous_const
        (fun _ ↦ Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (by positivity)).ne')))
    exact hc.measurable.aemeasurable
  have hgfun_meas : AEMeasurable gfun volume :=
    ((f.continuous.eNorm.measurable.pow_const (2 : ℝ)).mul (ENNReal.continuous_ofReal.comp
      ((continuous_hpPolyWt21 hR).comp
        (continuous_const.prodMk continuous_id))).measurable).aemeasurable
  have hyoung := eLpNorm_lconvolution_le (p := q) (q := q) (r := 1) hq1 le_rfl
    (by simp [add_comm]) hhker_meas hgfun_meas
  have hlhs_eq : eLpNorm gfun q volume =
      (∫⁻ x, ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
        ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)) ^ (2 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hgfun_meas.aestronglyMeasurable, hqtoReal,
      one_div_div]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    simp only [gfun, eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ p / 2),
      ← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring]
    rw [ENNReal.ofReal_rpow_of_nonneg (hpPolyWt10_nonneg hR y x) (by positivity : 0 ≤ p / 2),
      polyWeight_rpow hR, show w2 * (p / 2) = (N : ℝ) by dsimp only [w2]; field_simp]
  have hhker_norm : eLpNorm hker q volume =
      ENNReal.ofReal (r₀ ^ ((d : ℝ) * (1 - 2 / p)) *
        (hpPolyWtMass14 d (((N + d + 1 : ℕ) : ℝ) * (p / 2))) ^ (2 / p)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hhker_meas.aestronglyMeasurable, hqtoReal,
      one_div_div]
    have hint_eq : ∫⁻ u : EuclideanSpace ℝ (Fin d), ‖hker u‖ₑ ^ (p / 2) =
        ENNReal.ofReal ((r₀ ^ d) ^ (p / 2) *
          (r₀⁻¹ ^ d * hpPolyWtMass14 d (((N + d + 1 : ℕ) : ℝ) * (p / 2)))) := by
      have hterm : ∀ u : EuclideanSpace ℝ (Fin d), ‖hker u‖ₑ ^ (p / 2) =
          ENNReal.ofReal ((r₀ ^ d) ^ (p / 2)) *
            ENNReal.ofReal (hpPolyWt10 (((N + d + 1 : ℕ) : ℝ) * (p / 2)) r₀⁻¹ 0 u) := fun u ↦ by
        have h1nn : 0 ≤ (1 + r₀ * ‖u‖) ^ (-((N + d + 1 : ℕ) : ℝ)) :=
          Real.rpow_nonneg (by positivity) _
        have hprod_nn : 0 ≤ r₀ ^ d * (1 + r₀ * ‖u‖) ^ (-((N + d + 1 : ℕ) : ℝ)) :=
          mul_nonneg (pow_nonneg hr₀.le d) h1nn
        simp only [hker, eNorm_eq_self]
        rw [ENNReal.ofReal_rpow_of_nonneg hprod_nn (by positivity : 0 ≤ p / 2),
          Real.mul_rpow (pow_nonneg hr₀.le d) h1nn,
          ← Real.rpow_mul (by positivity),
          ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg hr₀.le d) _)]
        rw [hpPolyWt10_def]
        simp only [sub_zero, div_inv_eq_mul, mul_comm ‖u‖ r₀, neg_mul]
      simp_rw [hterm]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_hpPolyWt20 hMp_gt (inv_pos.mpr hr₀) 0, ← ENNReal.ofReal_mul (by positivity)]
    rw [hint_eq, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    congr 1
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hmass_pos.le, ← Real.rpow_mul (by positivity),
      show (p / 2) * (2 / p) = 1 by field_simp, Real.rpow_one, ← mul_assoc,
      inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hr₀.le, ← Real.rpow_neg hr₀.le, ← Real.rpow_add hr₀]
    congr 2; ring
  have hgfun_L1 : eLpNorm gfun 1 volume =
      ∫⁻ x, ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ (2 : ℝ) *
        ENNReal.ofReal (hpPolyWt10 w2 R y x) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hgfun_meas.aestronglyMeasurable]
    simp only [eNorm_eq_self]
    rfl
  have hmain_sq : (∫⁻ x, ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
        ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)) ^ (2 / p) ≤
      ENNReal.ofReal (C ^ 2 * r₀ ^ ((d : ℝ) * (1 - 2 / p))) *
        ∫⁻ x, ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ (2 : ℝ) *
          ENNReal.ofReal (hpPolyWt10 w2 R y x) := by
    calc (∫⁻ x, ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ p *
            ENNReal.ofReal (hpPolyWt10 (N : ℝ) R y x)) ^ (2 / p)
        = eLpNorm gfun q volume := hlhs_eq.symm
      _ ≤ eLpNorm (fun x ↦ ENNReal.ofReal Ck * (hker ⋆ₗ[volume] gfun) x) q volume := by
          refine eLpNorm_mono_eNorm hgfun_meas.aestronglyMeasurable fun x ↦ ?_
          simpa only [gfun, eNorm_eq_self] using hpt x
      _ = ENNReal.ofReal Ck * eLpNorm (hker ⋆ₗ[volume] gfun) q volume := by
          have hhker_m : Measurable hker := by
            have hbase_k : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ 1 + r₀ * ‖u‖) := by
              fun_prop
            have hpow_k : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
                (1 + r₀ * ‖u‖) ^ (-((N + d + 1 : ℕ) : ℝ))) :=
              hbase_k.rpow continuous_const (fun _ ↦ Or.inl (by positivity))
            exact (ENNReal.continuous_ofReal.comp (continuous_const.mul hpow_k)).measurable
          have hgfun_m : Measurable gfun :=
            (f.continuous.eNorm.measurable.pow_const 2).mul
              (ENNReal.continuous_ofReal.comp ((continuous_hpPolyWt21 hR).comp
                (continuous_const.prodMk continuous_id))).measurable
          have hconv_m : Measurable (hker ⋆ₗ[volume] gfun) := by
            have hprod_m : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
                EuclideanSpace ℝ (Fin d) ↦ hker p.2 * gfun (-p.2 + p.1)) :=
              (hhker_m.comp measurable_snd).mul
                (hgfun_m.comp (measurable_snd.neg.add measurable_fst))
            have heq : (hker ⋆ₗ[volume] gfun) =
                fun x ↦ ∫⁻ y, hker y * gfun (-y + x) ∂volume := by
              ext x; exact lconvolution_def
            rw [heq]
            exact hprod_m.lintegral_prod_right'
          have hcm : AEStronglyMeasurable (hker ⋆ₗ[volume] gfun) volume :=
            hconv_m.aestronglyMeasurable
          have hcm' : AEStronglyMeasurable
              (fun x ↦ ENNReal.ofReal Ck * (hker ⋆ₗ[volume] gfun) x) volume :=
            (measurable_const.mul hconv_m).aestronglyMeasurable
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hcm',
            eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hcm, hqtoReal]
          have hptm : ∀ x, ‖ENNReal.ofReal Ck * (hker ⋆ₗ[volume] gfun) x‖ₑ ^ (p / 2) =
              ENNReal.ofReal Ck ^ (p / 2) * ‖(hker ⋆ₗ[volume] gfun) x‖ₑ ^ (p / 2) := fun x ↦ by
            simp only [eNorm_eq_self]
            exact ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
          simp_rw [hptm]
          rw [lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel (by positivity : p / 2 ≠ 0), ENNReal.rpow_one]
      _ ≤ ENNReal.ofReal Ck * (eLpNorm hker q volume * eLpNorm gfun 1 volume) :=
          mul_le_mul_right hyoung _
      _ = ENNReal.ofReal (C ^ 2 * r₀ ^ ((d : ℝ) * (1 - 2 / p))) *
            ∫⁻ x, ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ (2 : ℝ) *
              ENNReal.ofReal (hpPolyWt10 w2 R y x) := by
          rw [hhker_norm, hgfun_L1, ← mul_assoc, ← ENNReal.ofReal_mul hCk0.le]
          congr 2
          dsimp only [C]
          rw [Real.sq_sqrt (by positivity)]
          ring
  have hroot := ENNReal.rpow_le_rpow hmain_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, show (2 / p) * (1 / 2) = 1 / p by field_simp,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at hroot
  refine hroot.trans_eq ?_
  congr 2
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hr₀.le]
  congr 1
  · norm_num
  · congr 1; ring

/-- Anisotropic polynomial tube weight adapted to a direction vector `n` (for unit `n`,
representing cross-section `ρ⁻¹` and length `ρ⁻²`):
`tubeWeight N ρ n y z = (1 + ρ * ‖(z - y) - ⟪z - y, n⟫ • n‖ + ρ ^ 2 * |⟪z - y, n⟫|) ^ (-N)`. -/
noncomputable def tubeWeight (N : ℝ) (ρ : ℝ) (n y z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ρ * ‖(z - y) - ⟪z - y, n⟫ • n‖ + ρ ^ 2 * |⟪z - y, n⟫|) ^ (-N)

/-- Definitional unfolding of `tubeWeight`. -/
lemma tubeWeight_def (N : ℝ) (ρ : ℝ) (n y z : EuclideanSpace ℝ (Fin d)) :
    tubeWeight N ρ n y z =
      (1 + ρ * ‖(z - y) - ⟪z - y, n⟫ • n‖ + ρ ^ 2 * |⟪z - y, n⟫|) ^ (-N) := rfl

/-- Positivity of `tubeWeight N ρ n y z` whenever `ρ > 0`. -/
lemma tubeWeight_pos {N ρ : ℝ} (hρ : 0 < ρ) (n y z : EuclideanSpace ℝ (Fin d)) :
    0 < tubeWeight N ρ n y z :=
  Real.rpow_pos_of_pos (by positivity) _

/-- Nonnegativity of `tubeWeight N ρ n y z` whenever `ρ > 0`. -/
lemma tubeWeight_nonneg {N ρ : ℝ} (hρ : 0 < ρ) (n y z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ tubeWeight N ρ n y z :=
  (tubeWeight_pos hρ n y z).le

/-- Symmetry of `tubeWeight N ρ n y z` in the spatial variables `y` and `z`. -/
lemma tubeWeight_symm (N ρ : ℝ) (n y z : EuclideanSpace ℝ (Fin d)) :
    tubeWeight N ρ n y z = tubeWeight N ρ n z y := by
  unfold tubeWeight
  have h1 : (y - z) - ⟪y - z, n⟫ • n = -((z - y) - ⟪z - y, n⟫ • n) := by
    rw [← neg_sub z y, inner_neg_left, neg_smul, sub_neg_eq_add]
    abel
  have h2 : |⟪y - z, n⟫| = |⟪z - y, n⟫| := by
    rw [← neg_sub z y, inner_neg_left, abs_neg]
  rw [h1, norm_neg, h2]

/-- Submultiplicative Peetre inequality
`tubeWeight N ρ n x y * tubeWeight N ρ n y z ≤ tubeWeight N ρ n x z` for `N ≥ 0` and `ρ > 0`. -/
lemma tubeWeight_peetre {N ρ : ℝ} (hN : 0 ≤ N) (hρ : 0 < ρ)
    (n x y z : EuclideanSpace ℝ (Fin d)) :
    tubeWeight N ρ n x y * tubeWeight N ρ n y z ≤ tubeWeight N ρ n x z := by
  have hperp : ‖(z - x) - ⟪z - x, n⟫ • n‖ ≤
      ‖(y - x) - ⟪y - x, n⟫ • n‖ + ‖(z - y) - ⟪z - y, n⟫ • n‖ := by
    have heq : (z - x) - ⟪z - x, n⟫ • n =
        ((y - x) - ⟪y - x, n⟫ • n) + ((z - y) - ⟪z - y, n⟫ • n) := by
      have hs : z - x = (y - x) + (z - y) := by abel
      rw [hs, inner_add_left, add_smul]; abel
    rw [heq]; exact norm_add_le _ _
  have hpar : |⟪z - x, n⟫| ≤ |⟪y - x, n⟫| + |⟪z - y, n⟫| := by
    have hs : z - x = (y - x) + (z - y) := by abel
    rw [hs, inner_add_left]; exact abs_add_le _ _
  have hprod : 1 + ρ * ‖(z - x) - ⟪z - x, n⟫ • n‖ + ρ ^ 2 * |⟪z - x, n⟫| ≤
      (1 + ρ * ‖(y - x) - ⟪y - x, n⟫ • n‖ + ρ ^ 2 * |⟪y - x, n⟫|) *
        (1 + ρ * ‖(z - y) - ⟪z - y, n⟫ • n‖ + ρ ^ 2 * |⟪z - y, n⟫|) := by
    nlinarith [mul_nonneg hρ.le (norm_nonneg ((y - x) - ⟪y - x, n⟫ • n)),
      mul_nonneg hρ.le (norm_nonneg ((z - y) - ⟪z - y, n⟫ • n)),
      mul_nonneg (sq_nonneg ρ) (abs_nonneg ⟪y - x, n⟫),
      mul_nonneg (sq_nonneg ρ) (abs_nonneg ⟪z - y, n⟫)]
  unfold tubeWeight
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity), ← mul_inv, ← Real.mul_rpow (by positivity) (by positivity)]
  exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hprod hN)

/-- **Anisotropic $L^2$ tube constancy**: for `N > d` and `C₀ > 0`, there exists `C > 0`
depending only on `d`, `N`, and `C₀` such that for any `0 < ρ ≤ 1`, unit vector `n`
(`‖n‖ = 1`), points `ξ₀` and `x₀`, and Schwartz function `f` whose Fourier support lies in the
plate `{ξ | ‖(ξ - ξ₀) - ⟪ξ - ξ₀, n⟫ • n‖ ≤ C₀ * ρ ∧ |⟪ξ - ξ₀, n⟫| ≤ C₀ * ρ ^ 2}`, the
normalized `hpPolyWt10 (2 * N) ρ⁻¹ x₀`-averaged $L^2$ energy of `f` is bounded by
`C * ρ ^ (d + 1)` times its `tubeWeight N ρ n x₀`-weighted $L^2$ energy. -/
theorem anisotropic_l2_constancy {d N : ℕ} (hN : (d : ℝ) < (N : ℝ)) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 →
      ∀ (n ξ₀ x₀ : EuclideanSpace ℝ (Fin d)), ‖n‖ = 1 →
      ∀ (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      (∀ ξ ∈ tsupport (𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ)),
        ‖(ξ - ξ₀) - ⟪ξ - ξ₀, n⟫ • n‖ ≤ C₀ * ρ ∧ |⟪ξ - ξ₀, n⟫| ≤ C₀ * ρ ^ 2) →
      (ρ ^ d / hpPolyWtMass14 d (2 * (N : ℝ))) *
          ∫ x : EuclideanSpace ℝ (Fin d),
            ‖f x‖ ^ 2 * hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x ≤
        C * ρ ^ (d + 1) *
          ∫ z : EuclideanSpace ℝ (Fin d),
            ‖f z‖ ^ 2 * tubeWeight (N : ℝ) ρ n x₀ z := by
  obtain ⟨Ck, hCk0, hCk⟩ := norm_sq_le_reproducing_kernel d N
  have h2N : (d : ℝ) < 2 * (N : ℝ) := by linarith
  have hmass_pos : 0 < hpPolyWtMass14 d (2 * (N : ℝ)) := hpPolyWtMass14_pos h2N
  have hmassN_pos : 0 < hpPolyWtMass14 d N := hpPolyWtMass14_pos hN
  let Kscale : ℝ := max (2 * (2 / C₀)) 2
  have hKs_pos : 0 < Kscale := by positivity
  let C : ℝ := Ck * C₀ ^ d * Kscale ^ (N : ℝ) * 2 ^ (N : ℝ) *
    (hpPolyWtMass14 d N / hpPolyWtMass14 d (2 * (N : ℝ)))
  refine ⟨C, by positivity, fun {ρ} hρ hρ1 n ξ₀ x₀ hn f hsupp ↦ ?_⟩
  -- Build the self-adjoint scaling operator `A v = (C₀ ρ) v_⊥ + (C₀ ρ²) ⟪v, n⟫ n`.
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  let P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (innerSL ℝ n).smulRight n
  let L_fwd : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (C₀ * ρ) • (ContinuousLinearMap.id ℝ _ - P) + (C₀ * ρ ^ 2) • P
  let L_inv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (C₀ * ρ)⁻¹ • (ContinuousLinearMap.id ℝ _ - P) + (C₀ * ρ ^ 2)⁻¹ • P
  have hP_idem : ∀ v, P (P v) = P v := fun v ↦ by
    simp [P, hn]
  have hL_left : ∀ v, L_inv (L_fwd v) = v := fun v ↦ by
    simp only [L_inv, L_fwd, add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      map_add, map_smul, map_sub, hP_idem, sub_self, smul_zero, zero_add]
    rw [add_sub_cancel_right, smul_smul, mul_inv_cancel₀ (by positivity), one_smul,
      smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    abel
  have hL_right : ∀ v, L_fwd (L_inv v) = v := fun v ↦ by
    simp only [L_inv, L_fwd, add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      map_add, map_smul, map_sub, hP_idem, sub_self, smul_zero, zero_add]
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ (by positivity), one_smul,
      smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    abel
  let A : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toLinearEquiv :=
        { toFun := L_fwd
          invFun := L_inv
          map_add' := map_add L_fwd
          map_smul' := map_smul L_fwd
          left_inv := hL_left
          right_inv := hL_right }
      continuous_toFun := L_fwd.continuous
      continuous_invFun := L_inv.continuous }
  have hA_selfAdj : ∀ u, cleAdjoint A u = A u := fun u ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [cleAdjoint_inner_left]
    change ⟪u, L_fwd v⟫ = ⟪L_fwd u, v⟫
    simp only [L_fwd, P, add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      conj_trivial]
    rw [real_inner_comm v u, real_inner_comm u n]
    ring
  -- Compute `|det A| = C₀^d * ρ^(d + 1)` when `d ≥ 1` (and `d = 0` cannot happen since `‖n‖ = 1`).
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have hn0 : n = 0 := Subsingleton.elim n 0
    simp [hn0] at hn
  have hdetA : |(cleAdjoint A).toLinearEquiv.toLinearMap.det| = C₀ ^ d * ρ ^ (d + 1) := by
    have hEqA : (cleAdjoint A).toLinearEquiv.toLinearMap = L_fwd.toLinearMap :=
      LinearMap.ext fun u ↦ hA_selfAdj u
    rw [hEqA]
    -- Extend `{n}` to an orthonormal basis `b` indexed by `Fin d` with `b i₀ = n`.
    let i₀ : Fin d := ⟨0, hd_pos⟩
    have hv : Orthonormal ℝ (({i₀} : Set (Fin d)).domRestrict (fun _ ↦ n)) := by
      rw [orthonormal_iff_ite]
      intro ⟨i, hi⟩ ⟨j, hj⟩
      have hi' : i = i₀ := Set.mem_singleton_iff.mp hi
      have hj' : j = i₀ := Set.mem_singleton_iff.mp hj
      subst hi'; subst hj'
      simp [hn]
    obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
      (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
    have hbi₀ : b i₀ = n := hb i₀ rfl
    let lam : Fin d → ℝ := fun k ↦ if k = i₀ then C₀ * ρ ^ 2 else C₀ * ρ
    rw [← LinearMap.det_toMatrix b.toBasis]
    have hdiag :
        LinearMap.toMatrix b.toBasis b.toBasis L_fwd.toLinearMap = Matrix.diagonal lam := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      have hact : L_fwd (b.toBasis j) = lam j • b.toBasis j := by
        rw [OrthonormalBasis.coe_toBasis]
        by_cases hj : j = i₀
        · subst hj
          simp only [lam, ↓reduceIte, hbi₀, L_fwd, P, add_apply, smul_apply, sub_apply,
            ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
            innerSL_apply_apply, hnn, one_smul, sub_self, smul_zero, zero_add]
        · have hne : i₀ ≠ j := Ne.symm hj
          have hkj : ⟪n, b j⟫ = 0 := by rw [← hbi₀]; exact b.orthonormal.2 hne
          simp only [lam, hj, ↓reduceIte, L_fwd, P, add_apply, smul_apply, sub_apply,
            ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
            innerSL_apply_apply, hkj, zero_smul, sub_zero, smul_zero, add_zero]
      rw [ContinuousLinearMap.coe_coe, hact, map_smul,
        smul_apply, smul_eq_mul, b.toBasis.repr_self, Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hdiag, Matrix.det_diagonal]
    have hprod : ∏ k : Fin d, lam k = C₀ ^ d * ρ ^ (d + 1) := by
      rw [← Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ i₀)]
      have hconst : ∀ k ∈ Finset.univ.erase i₀, lam k = C₀ * ρ := fun k hk ↦ by
        simp [lam, (Finset.mem_erase.mp hk).1]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
      simp only [lam, ↓reduceIte, mul_pow]
      have hpow_add : d - 1 + 1 = d := by omega
      calc C₀ * ρ ^ 2 * (C₀ ^ (d - 1) * ρ ^ (d - 1))
          = (C₀ ^ (d - 1) * C₀) * (ρ ^ (d - 1) * ρ ^ 2) := by ring
        _ = C₀ ^ d * ρ ^ (d + 1) := by
            rw [← pow_succ, hpow_add, ← pow_add, show d - 1 + 2 = d + 1 by omega]
    rw [hprod, abs_of_pos (by positivity)]
  -- Check `‖A.symm (ξ - ξ₀)‖ ≤ 4` on `tsupport (𝓕 f)`.
  have hsuppA : ∀ ξ ∈ tsupport (𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ)), ‖A.symm (ξ - ξ₀)‖ ≤ 4 := by
    intro ξ hξ
    obtain ⟨h1, h2⟩ := hsupp ξ hξ
    change ‖L_inv (ξ - ξ₀)‖ ≤ 4
    have heq : L_inv (ξ - ξ₀) = (C₀ * ρ)⁻¹ • ((ξ - ξ₀) - ⟪ξ - ξ₀, n⟫ • n) +
        (C₀ * ρ ^ 2)⁻¹ • (⟪ξ - ξ₀, n⟫ • n) := by
      simp only [L_inv, P, add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm n (ξ - ξ₀)]
    rw [heq]
    calc ‖(C₀ * ρ)⁻¹ • ((ξ - ξ₀) - ⟪ξ - ξ₀, n⟫ • n) + (C₀ * ρ ^ 2)⁻¹ • (⟪ξ - ξ₀, n⟫ • n)‖
        ≤ ‖(C₀ * ρ)⁻¹ • ((ξ - ξ₀) - ⟪ξ - ξ₀, n⟫ • n)‖ +
            ‖(C₀ * ρ ^ 2)⁻¹ • (⟪ξ - ξ₀, n⟫ • n)‖ := norm_add_le _ _
      _ = (C₀ * ρ)⁻¹ * ‖(ξ - ξ₀) - ⟪ξ - ξ₀, n⟫ • n‖ +
            (C₀ * ρ ^ 2)⁻¹ * |⟪ξ - ξ₀, n⟫| := by
          simp only [norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (mul_pos hC₀ hρ)),
            abs_of_pos (inv_pos.mpr (mul_pos hC₀ (sq_pos_of_pos hρ))), hn, mul_one]
      _ ≤ (C₀ * ρ)⁻¹ * (C₀ * ρ) + (C₀ * ρ ^ 2)⁻¹ * (C₀ * ρ ^ 2) := by gcongr
      _ = 2 := by rw [inv_mul_cancel₀ (by positivity), inv_mul_cancel₀ (by positivity)]; norm_num
      _ ≤ 4 := by norm_num
  -- Lower bound `1 + ‖A u‖ ≥ Kscale⁻¹ * (1 + ρ ‖u_⊥‖ + ρ² |⟪u, n⟫|)`.
  have hnormA_ge : ∀ u : EuclideanSpace ℝ (Fin d),
      (1 + ‖cleAdjoint A u‖) ^ (-(N : ℝ)) ≤
        Kscale ^ (N : ℝ) * tubeWeight (N : ℝ) ρ n 0 u := by
    intro u
    rw [hA_selfAdj]
    have hu_orth : ⟪u - ⟪u, n⟫ • n, ⟪u, n⟫ • n⟫ = 0 := by
      rw [inner_smul_right, inner_sub_left, inner_smul_left, hnn]
      simp
    have hpyth : ‖L_fwd u‖ ^ 2 = (C₀ * ρ) ^ 2 * ‖u - ⟪u, n⟫ • n‖ ^ 2 +
        (C₀ * ρ ^ 2) ^ 2 * |⟪u, n⟫| ^ 2 := by
      have heq : L_fwd u = (C₀ * ρ) • (u - ⟪u, n⟫ • n) + (C₀ * ρ ^ 2) • (⟪u, n⟫ • n) := by
        simp only [L_fwd, P, add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm n u]
      rw [heq, norm_add_sq_real]
      have horth2 : ⟪(C₀ * ρ) • (u - ⟪u, n⟫ • n), (C₀ * ρ ^ 2) • (⟪u, n⟫ • n)⟫ = 0 := by
        rw [inner_smul_left, inner_smul_right, hu_orth, mul_zero, mul_zero]
      rw [horth2, mul_zero, add_zero, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos hC₀ hρ),
        abs_of_pos (mul_pos hC₀ (sq_pos_of_pos hρ)), hn, mul_one, mul_pow, mul_pow]
      ring
    have hge1 : C₀ * ρ * ‖u - ⟪u, n⟫ • n‖ ≤ ‖L_fwd u‖ := by
      have hsq : (C₀ * ρ * ‖u - ⟪u, n⟫ • n‖) ^ 2 ≤ ‖L_fwd u‖ ^ 2 := by
        rw [hpyth, mul_pow]; linarith [sq_nonneg ((C₀ * ρ ^ 2) * |⟪u, n⟫|)]
      nlinarith [norm_nonneg (L_fwd u),
        mul_nonneg (mul_nonneg hC₀.le hρ.le) (norm_nonneg (u - ⟪u, n⟫ • n))]
    have hge2 : C₀ * ρ ^ 2 * |⟪u, n⟫| ≤ ‖L_fwd u‖ := by
      have hsq : (C₀ * ρ ^ 2 * |⟪u, n⟫|) ^ 2 ≤ ‖L_fwd u‖ ^ 2 := by
        rw [hpyth, mul_pow]; linarith [sq_nonneg ((C₀ * ρ) * ‖u - ⟪u, n⟫ • n‖)]
      nlinarith [norm_nonneg (L_fwd u),
        mul_nonneg (mul_nonneg hC₀.le (sq_nonneg ρ)) (abs_nonneg ⟪u, n⟫)]
    have hsum_le : 1 + ρ * ‖u - ⟪u, n⟫ • n‖ + ρ ^ 2 * |⟪u, n⟫| ≤ Kscale * (1 + ‖L_fwd u‖) := by
      have hK1 : 2 ≤ Kscale := le_max_right _ _
      have hK2 : 2 * (2 / C₀) ≤ Kscale := le_max_left _ _
      have hsum2 : ρ * ‖u - ⟪u, n⟫ • n‖ + ρ ^ 2 * |⟪u, n⟫| ≤ (2 / C₀) * ‖L_fwd u‖ := by
        have h1' : ρ * ‖u - ⟪u, n⟫ • n‖ ≤ (1 / C₀) * ‖L_fwd u‖ := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hC₀]; linarith
        have h2' : ρ ^ 2 * |⟪u, n⟫| ≤ (1 / C₀) * ‖L_fwd u‖ := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hC₀]; linarith
        have hadd : (1 / C₀) * ‖L_fwd u‖ + (1 / C₀) * ‖L_fwd u‖ = (2 / C₀) * ‖L_fwd u‖ := by ring
        linarith
      nlinarith [norm_nonneg (L_fwd u)]
    have hpow := Real.rpow_le_rpow (by positivity) hsum_le (Nat.cast_nonneg N)
    rw [Real.mul_rpow hKs_pos.le (by positivity)] at hpow
    change (1 + ‖L_fwd u‖) ^ (-(N : ℝ)) ≤ Kscale ^ (N : ℝ) * tubeWeight (N : ℝ) ρ n 0 u
    unfold tubeWeight
    simp only [sub_zero]
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  -- Integrate `‖f x‖² * hpPolyWt10 (2N) ρ⁻¹ x₀ x` using `norm_sq_le_reproducing_kernel` and Peetre.
  have hpt_x : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖f x‖ ^ 2 * hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x ≤
        (Ck * C₀ ^ d * ρ ^ (d + 1) * Kscale ^ (N : ℝ) * 2 ^ (N : ℝ)) *
          hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x *
            ∫ z : EuclideanSpace ℝ (Fin d),
              ‖f z‖ ^ 2 * tubeWeight (N : ℝ) ρ n x₀ z := by
    intro x
    have hk := hCk A ξ₀ f hsuppA x
    rw [hdetA] at hk
    have hle_tw : hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x ≤ 2 ^ (N : ℝ) * tubeWeight (N : ℝ) ρ n x₀ x := by
      have h1 : ‖(x - x₀) - ⟪x - x₀, n⟫ • n‖ ≤ ‖x - x₀‖ := by
        have hsq : ‖(x - x₀) - ⟪x - x₀, n⟫ • n‖ ^ 2 + |⟪x - x₀, n⟫| ^ 2 = ‖x - x₀‖ ^ 2 := by
          have heq : x - x₀ = ((x - x₀) - ⟪x - x₀, n⟫ • n) + ⟪x - x₀, n⟫ • n := by abel
          have horth : ⟪(x - x₀) - ⟪x - x₀, n⟫ • n, ⟪x - x₀, n⟫ • n⟫ = 0 := by
            rw [inner_smul_right, inner_sub_left (x - x₀), inner_smul_left, hnn]; simp
          conv_rhs => rw [heq, norm_add_sq_real]
          rw [horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hn, mul_one]
        nlinarith [norm_nonneg ((x - x₀) - ⟪x - x₀, n⟫ • n), norm_nonneg (x - x₀),
          sq_nonneg |⟪x - x₀, n⟫|]
      have h2 : |⟪x - x₀, n⟫| ≤ ‖x - x₀‖ := by
        simpa [hn, mul_one] using abs_real_inner_le_norm (x - x₀) n
      have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith
      have hbase : 1 + ρ * ‖(x - x₀) - ⟪x - x₀, n⟫ • n‖ + ρ ^ 2 * |⟪x - x₀, n⟫| ≤
          2 * (1 + ρ * ‖x - x₀‖) := by
        have ha : ρ * ‖(x - x₀) - ⟪x - x₀, n⟫ • n‖ ≤ ρ * ‖x - x₀‖ :=
          mul_le_mul_of_nonneg_left h1 hρ.le
        have hb : ρ ^ 2 * |⟪x - x₀, n⟫| ≤ ρ * ‖x - x₀‖ :=
          (mul_le_mul hρ2 h2 (abs_nonneg _) hρ.le)
        linarith
      have hpow := Real.rpow_le_rpow (by positivity) hbase (Nat.cast_nonneg N)
      rw [Real.mul_rpow zero_le_two (by positivity)] at hpow
      rw [hpPolyWt10_def, tubeWeight_def]
      rw [div_inv_eq_mul, mul_comm ‖x - x₀‖ ρ, Real.rpow_neg (by positivity),
        Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity),
        mul_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have hcmp_wt : ∀ z : EuclideanSpace ℝ (Fin d),
        hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x * (1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ)) ≤
          Kscale ^ (N : ℝ) * 2 ^ (N : ℝ) * tubeWeight (N : ℝ) ρ n x₀ z := by
      intro z
      have hA_z : (1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ)) ≤
          Kscale ^ (N : ℝ) * tubeWeight (N : ℝ) ρ n x z := by
        have h0 := hnormA_ge (x - z)
        have htw : tubeWeight (N : ℝ) ρ n 0 (x - z) = tubeWeight (N : ℝ) ρ n x z := by
          rw [tubeWeight_symm (N : ℝ) ρ n x z]
          simp [tubeWeight]
        rwa [htw] at h0
      calc hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x * (1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ))
          ≤ (2 ^ (N : ℝ) * tubeWeight (N : ℝ) ρ n x₀ x) *
              (Kscale ^ (N : ℝ) * tubeWeight (N : ℝ) ρ n x z) :=
            mul_le_mul hle_tw hA_z (Real.rpow_nonneg (by positivity) _)
              (mul_nonneg (Real.rpow_nonneg zero_le_two _) (tubeWeight_nonneg hρ n x₀ x))
        _ = Kscale ^ (N : ℝ) * 2 ^ (N : ℝ) *
              (tubeWeight (N : ℝ) ρ n x₀ x * tubeWeight (N : ℝ) ρ n x z) := by ring
        _ ≤ Kscale ^ (N : ℝ) * 2 ^ (N : ℝ) * tubeWeight (N : ℝ) ρ n x₀ z :=
            mul_le_mul_of_nonneg_left (tubeWeight_peetre (Nat.cast_nonneg N) hρ n x₀ x z)
              (mul_nonneg (Real.rpow_nonneg hKs_pos.le _) (Real.rpow_nonneg zero_le_two _))
    have hf2_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖f z‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq f.continuous.norm.aestronglyMeasurable).mp
        (f.memLp 2 (by norm_num) volume).norm
    have hint1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x * (1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ)) *
          ‖f z‖ ^ 2) volume := by
      refine (hf2_int.const_mul (hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x)).mono' ?_
        (Filter.Eventually.of_forall fun z ↦ ?_)
      · have hbase1 : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
            1 + ‖cleAdjoint A (x - z)‖) := by fun_prop
        have hrp1 : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
            (1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ))) :=
          hbase1.rpow continuous_const (fun _ ↦ Or.inl (by positivity))
        exact ((continuous_const.mul hrp1).mul (f.continuous.norm.pow 2)).aestronglyMeasurable
      · have hnn1 : 0 ≤ hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x *
            (1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ)) * ‖f z‖ ^ 2 :=
          mul_nonneg (mul_nonneg (hpPolyWt10_nonneg (inv_pos.mpr hρ) x₀ x)
            (Real.rpow_nonneg (by positivity) _)) (sq_nonneg _)
        rw [Real.norm_of_nonneg hnn1]
        have hle1 : (1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀
            (by linarith [norm_nonneg (cleAdjoint A (x - z))]))
        have hnn : 0 ≤ hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x * ‖f z‖ ^ 2 :=
          mul_nonneg (hpPolyWt10_nonneg (inv_pos.mpr hρ) x₀ x) (sq_nonneg _)
        nlinarith
    have hint2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        ‖f z‖ ^ 2 * tubeWeight (N : ℝ) ρ n x₀ z) volume := by
      refine hf2_int.mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
      · have hbase_cont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
            1 + ρ * ‖(z - x₀) - ⟪z - x₀, n⟫ • n‖ + ρ ^ 2 * |⟪z - x₀, n⟫|) := by
          fun_prop
        have htw_cont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
            tubeWeight (N : ℝ) ρ n x₀ z) :=
          hbase_cont.rpow continuous_const (fun _ ↦ Or.inl (by positivity))
        exact ((f.continuous.norm.pow 2).mul htw_cont).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (tubeWeight_nonneg hρ n x₀ z))]
        have hle1 : tubeWeight (N : ℝ) ρ n x₀ z ≤ 1 := by
          unfold tubeWeight
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
          have hge1 : 1 ≤ 1 + ρ * ‖(z - x₀) - ⟪z - x₀, n⟫ • n‖ + ρ ^ 2 * |⟪z - x₀, n⟫| := by
            linarith [mul_nonneg hρ.le (norm_nonneg ((z - x₀) - ⟪z - x₀, n⟫ • n)),
              mul_nonneg (sq_nonneg ρ) (abs_nonneg ⟪z - x₀, n⟫)]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ hge1)
        nlinarith [sq_nonneg ‖f z‖]
    have hsplit : hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x =
        hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x * hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x := by
      rw [polyWeight_mul (inv_pos.mpr hρ)]; congr 1; ring
    rw [hsplit]
    calc ‖f x‖ ^ 2 * (hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x * hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x)
        = hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x * (‖f x‖ ^ 2 * hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x) := by ring
      _ ≤ hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x *
            ((Ck * (C₀ ^ d * ρ ^ (d + 1)) *
              ∫ z, (1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ)) * ‖f z‖ ^ 2) *
              hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x) := by
            gcongr
            · exact hpPolyWt10_nonneg (inv_pos.mpr hρ) x₀ x
            · exact hpPolyWt10_nonneg (inv_pos.mpr hρ) x₀ x
      _ = (Ck * C₀ ^ d * ρ ^ (d + 1)) * hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x *
            ∫ z, hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x *
              (1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ)) * ‖f z‖ ^ 2 := by
            rw [show (Ck * (C₀ ^ d * ρ ^ (d + 1)) *
                ∫ z, (1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ)) * ‖f z‖ ^ 2) *
                hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x =
                (Ck * C₀ ^ d * ρ ^ (d + 1)) *
                (hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x *
                  ∫ z, (1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ)) * ‖f z‖ ^ 2) by ring,
              ← integral_const_mul]
            have heq : (fun z ↦ hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x *
                ((1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ)) * ‖f z‖ ^ 2)) =
                fun z ↦ hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x *
                  (1 + ‖cleAdjoint A (x - z)‖) ^ (-(N : ℝ)) * ‖f z‖ ^ 2 := by
              ext z; ring
            rw [heq]; ring
      _ ≤ (Ck * C₀ ^ d * ρ ^ (d + 1)) * hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x *
            ∫ z, (Kscale ^ (N : ℝ) * 2 ^ (N : ℝ)) *
              (‖f z‖ ^ 2 * tubeWeight (N : ℝ) ρ n x₀ z) := by
            refine mul_le_mul_of_nonneg_left (integral_mono hint1 (hint2.const_mul _) fun z ↦ ?_)
              (mul_nonneg (by positivity) (hpPolyWt10_nonneg (inv_pos.mpr hρ) x₀ x))
            have hcz := hcmp_wt z
            have hm := mul_le_mul_of_nonneg_right hcz (sq_nonneg ‖f z‖)
            linarith
      _ = (Ck * C₀ ^ d * ρ ^ (d + 1) * Kscale ^ (N : ℝ) * 2 ^ (N : ℝ)) *
            hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x *
              ∫ z, ‖f z‖ ^ 2 * tubeWeight (N : ℝ) ρ n x₀ z := by
            rw [integral_const_mul]; ring
  -- Integrate `hpt_x` over `x ∈ ℝ^d`!
  have hf2_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖f x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq f.continuous.norm.aestronglyMeasurable).mp
      (f.memLp 2 (by norm_num) volume).norm
  have hlhs_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖f x‖ ^ 2 * hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x) volume := by
    refine hf2_int.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact ((f.continuous.norm.pow 2).mul ((continuous_hpPolyWt21 (inv_pos.mpr hρ)).comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hpPolyWt10_nonneg (inv_pos.mpr hρ) x₀ x))]
      have hle1 := hpPolyWt10_le_one (by positivity : 0 ≤ 2 * (N : ℝ)) (inv_pos.mpr hρ) x₀ x
      nlinarith [sq_nonneg ‖f x‖, hpPolyWt10_nonneg (r := 2 * (N : ℝ)) (inv_pos.mpr hρ) x₀ x]
  let Iz : ℝ := ∫ z : EuclideanSpace ℝ (Fin d), ‖f z‖ ^ 2 * tubeWeight (N : ℝ) ρ n x₀ z
  have hrhs_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (Ck * C₀ ^ d * ρ ^ (d + 1) * Kscale ^ (N : ℝ) * 2 ^ (N : ℝ)) *
        hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x * Iz) volume := by
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (Ck * C₀ ^ d * ρ ^ (d + 1) * Kscale ^ (N : ℝ) * 2 ^ (N : ℝ)) *
          hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x * Iz) =
        fun x ↦ (Ck * C₀ ^ d * ρ ^ (d + 1) * Kscale ^ (N : ℝ) * 2 ^ (N : ℝ) * Iz) *
          hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x := by ext x; ring
    rw [heq]
    exact (integrable_polyWeight hN (inv_pos.mpr hρ) x₀).const_mul _
  have hint_le := integral_mono hlhs_int hrhs_int hpt_x
  have hrhs_eval : ∫ x : EuclideanSpace ℝ (Fin d),
        (Ck * C₀ ^ d * ρ ^ (d + 1) * Kscale ^ (N : ℝ) * 2 ^ (N : ℝ)) *
          hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x * Iz =
      (Ck * C₀ ^ d * ρ ^ (d + 1) * Kscale ^ (N : ℝ) * 2 ^ (N : ℝ)) *
        ((ρ⁻¹) ^ d * hpPolyWtMass14 d N) * Iz := by
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (Ck * C₀ ^ d * ρ ^ (d + 1) * Kscale ^ (N : ℝ) * 2 ^ (N : ℝ)) *
          hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x * Iz) =
        fun x ↦ (Ck * C₀ ^ d * ρ ^ (d + 1) * Kscale ^ (N : ℝ) * 2 ^ (N : ℝ) * Iz) *
          hpPolyWt10 (N : ℝ) ρ⁻¹ x₀ x := by ext x; ring
    rw [heq, integral_const_mul, integral_polyWeight hN (inv_pos.mpr hρ) x₀]
    ring
  rw [hrhs_eval] at hint_le
  calc (ρ ^ d / hpPolyWtMass14 d (2 * (N : ℝ))) *
          ∫ x, ‖f x‖ ^ 2 * hpPolyWt10 (2 * (N : ℝ)) ρ⁻¹ x₀ x
      ≤ (ρ ^ d / hpPolyWtMass14 d (2 * (N : ℝ))) *
          ((Ck * C₀ ^ d * ρ ^ (d + 1) * Kscale ^ (N : ℝ) * 2 ^ (N : ℝ)) *
            ((ρ⁻¹) ^ d * hpPolyWtMass14 d N) * Iz) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = C * ρ ^ (d + 1) * Iz := by
        dsimp only [C]
        rw [inv_pow]
        field_simp [hρ.ne', hmass_pos.ne']

end WeightedLocalizationAndBernstein

end MeasureTheory
