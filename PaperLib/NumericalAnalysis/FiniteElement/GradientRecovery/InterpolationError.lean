module

public import PaperLib.NumericalAnalysis.FiniteElement.GradientRecovery.TensorLagrange

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sobolev Embedding and Tensor-Product `Q_r` Lagrange Interpolation Error Estimates

Develops the supercritical Sobolev-to-$C^0$ embedding on the reference unit hypercube `(0, 1)^d`
for `d < 2 * m`, Bramble–Hilbert / Ciarlet interpolation error bounds for arbitrary-degree
tensor-product `Q_r` Lagrange elements on shape-regular Cartesian hyperrectangle meshes in both
`L^2` and `H^1`, and a-priori nodal perturbation `H^1` interpolation bounds,
together with non-vacuity and sharpness witnesses.

## Main declarations

* Unit cube Sobolev embedding (`d < 2 * m`):
  `FiniteElement.exists_unitCube_sup_le_sobolevNorm_smooth`,
  `FiniteElement.exists_unitCube_sup_le_sobolevNorm`.
* Tensor-product `Q_r` interpolation error:
  `FiniteElement.exists_unitCube_tensorLagrangeInterp_error_const`,
  `FiniteElement.exists_tensorLagrangeInterp_cell_error_const`,
  `FiniteElement.exists_tensorLagrangeInterp_error_const`,
  `FiniteElement.exists_tensorLagrangeInterp_h1_error_const`.
* A-priori nodal perturbation `H^1` interpolation bounds:
  `FiniteElement.sobolevSeminorm_zero_tensorLagrangeInterp_sub_le`,
  `FiniteElement.exists_tensorLagrangeInterp_sub_h1_const`,
  `FiniteElement.exists_tensorLagrange_nodal_approx_h1_const`.
* Non-vacuity & sharpness witnesses:
  `FiniteElement.exists_interpolationError_unitSquare_witness`,
  `FiniteElement.exists_interpolation_vanishes_on_linear_witness`.

## References

* Ferhat Sindy, Annalisa Buffa, Marco Picasso, *A Recovery-Based Error Indicator for Finite
  Difference Methods*, arXiv:2601.11308 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal BigOperators NNReal ContDiff

namespace FiniteElement

/-! ### 1. Reference Unit Cube Sobolev-to-$C^0$ Embedding (`d < 2 * m`) -/

section UnitCubeSobolevEmbedding

private lemma norm_sub_le_sqrt_dim_unitCube {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openBox (0 : Fin d → ℝ) 1) (hy : y ∈ openBox (0 : Fin d → ℝ) 1) :
    ‖x - y‖ ≤ √(d : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖(x - y) i‖ ^ 2 ≤ (d : ℝ) := by
    calc ∑ i : Fin d, ‖(x - y) i‖ ^ 2
        ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ ?_
      _ = (d : ℝ) := by simp
    have hxi := (mem_openBox_iff.mp hx) i
    have hyi := (mem_openBox_iff.mp hy) i
    simp only [Pi.zero_apply, Pi.one_apply] at hxi hyi
    have habs : |x i - y i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using
      pow_le_one₀ (n := 2) (abs_nonneg (x i - y i)) habs
  exact Real.sqrt_le_sqrt hsum

private lemma volume_unitCube_eq_one (d : ℕ) :
    volume (openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d))) = 1 := by
  rw [volume_openBox_of_le (fun _ ↦ by simp)]
  simp

private lemma lintegral_unitCube_one_sub_rpow {α : ℝ} (hα : -1 < α) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ α) = ENNReal.ofReal ((α + 1)⁻¹) := by
  have hint0 : IntervalIntegrable (fun s : ℝ ↦ s ^ α) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hα
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ α) volume 0 1 := by
    simpa using (hint0.comp_sub_left 1).symm
  have hintIoo : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ α) (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint
  have hval : ∫ t in Ioo (0 : ℝ) 1, (1 - t) ^ α = (α + 1)⁻¹ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ α) 1, sub_zero, sub_self,
      integral_rpow (Or.inl hα), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, one_div]
  rw [← hval]
  refine (ofReal_integral_eq_lintegral_ofReal hintIoo ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) α

private lemma lintegral_norm_iteratedFDeriv_unitCube_comp_le {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (u : TauCeti.Wkp volume (openBox (0 : Fin d → ℝ) 1) 2 m)
    (hf : ContDiffOn ℝ m f (openBox (0 : Fin d → ℝ) 1))
    (hu : (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (openBox (0 : Fin d → ℝ) 1 : Set _)] f)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openBox (0 : Fin d → ℝ) 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ y in (openBox (0 : Fin d → ℝ) 1 : Set _),
        ENNReal.ofReal ((1 - t) ^ (m - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖) ≤
      ENNReal.ofReal ((1 - t) ^ ((m - 1 : ℕ) : ℝ) * (1 - t) ^ (-(d : ℝ) / 2) * ‖u‖) := by
  let Q₀ := openBox (0 : Fin d → ℝ) 1
  have hs_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hvol : volume (Q₀ : Set (EuclideanSpace ℝ (Fin d))) = 1 := volume_unitCube_eq_one d
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ x + (1 - t) • (y - x)
  have hT_eq : ∀ y, y + t • (x - y) = T y := fun y ↦ by
    dsimp [T]; module
  have hT_maps : MapsTo T (Q₀ : Set _) (Q₀ : Set _) := fun y hy ↦ by
    have hconv := convex_openBox (0 : Fin d → ℝ) 1 hy hx hs_pos.le ht.1.le (by linarith)
    have hpt : (1 - t) • y + t • x = T y := by dsimp [T]; module
    rwa [hpt] at hconv
  have hcont_m : ContinuousOn (iteratedFDeriv ℝ m f) (Q₀ : Set _) :=
    ContinuousOn.continuousOn_iteratedFDeriv hf Q₀.isOpen le_rfl
  have hcont_T : Continuous T := by dsimp [T]; fun_prop
  have hmeas_comp : AEStronglyMeasurable (fun y ↦ ‖iteratedFDeriv ℝ m f (T y)‖)
      (volume.restrict (Q₀ : Set _)) :=
    ((hcont_m.comp hcont_T.continuousOn hT_maps).norm).aestronglyMeasurable
      Q₀.isOpen.measurableSet
  have hL1_le_L2 :
      ∫⁻ y in (Q₀ : Set _), ENNReal.ofReal ‖iteratedFDeriv ℝ m f (T y)‖ ≤
        (∫⁻ y in (Q₀ : Set _), (ENNReal.ofReal ‖iteratedFDeriv ℝ m f (T y)‖) ^ (2 : ℝ)) ^
          ((1 : ℝ) / 2) := by
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hmeas_comp
    have hL1 : eLpNorm (fun y ↦ ‖iteratedFDeriv ℝ m f (T y)‖) 1
        (volume.restrict (Q₀ : Set _)) =
        ∫⁻ y in (Q₀ : Set _), ENNReal.ofReal ‖iteratedFDeriv ℝ m f (T y)‖ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hmeas_comp]
      refine lintegral_congr fun y ↦ ?_
      simp [Real.eNorm_eq_ofReal_abs]
    have hL2 : eLpNorm (fun y ↦ ‖iteratedFDeriv ℝ m f (T y)‖) 2
        (volume.restrict (Q₀ : Set _)) =
        (∫⁻ y in (Q₀ : Set _), (ENNReal.ofReal ‖iteratedFDeriv ℝ m f (T y)‖) ^ (2 : ℝ)) ^
          ((1 : ℝ) / 2) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas_comp]
      simp [Real.eNorm_eq_ofReal_abs]
    have hmeas1 : (volume.restrict (Q₀ : Set (EuclideanSpace ℝ (Fin d)))) Set.univ ^
        (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = 1 := by
      rw [Measure.restrict_apply_univ, hvol, ENNReal.one_rpow]
    simpa only [hL1, hL2, hmeas1, mul_one] using h1
  let φ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦
    (ENNReal.ofReal ‖iteratedFDeriv ℝ m f z‖) ^ (2 : ℝ)
  have hφ_aem : AEMeasurable ((Q₀ : Set _).indicator φ) volume := by
    rw [aemeasurable_indicator_iff Q₀.isOpen.measurableSet]
    have haesm_m : AEStronglyMeasurable (fun x ↦ ‖iteratedFDeriv ℝ m f x‖)
        (volume.restrict (Q₀ : Set _)) :=
      hcont_m.norm.aestronglyMeasurable Q₀.isOpen.measurableSet
    exact haesm_m.aemeasurable.ennreal_ofReal.pow_const 2
  have hmap_T : Measure.map T volume =
      ENNReal.ofReal ((1 - t) ^ d)⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    let T1 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ y + (-x)
    let T2 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ (1 - t) • z
    let T3 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun w ↦ x + w
    have hcomp : T = T3 ∘ T2 ∘ T1 := funext fun y ↦ by dsimp [T, T1, T2, T3]; module
    have mT1 : Measurable T1 := measurable_id.add_const _
    have mT2 : Measurable T2 := measurable_const_smul _
    have mT3 : Measurable T3 := measurable_const_add _
    rw [hcomp, ← Measure.map_map mT3 (mT2.comp mT1),
      ← Measure.map_map mT2 mT1,
      (measurePreserving_add_right volume (-x)).map_eq,
      Measure.map_addHaar_smul volume hs_pos.ne', Measure.map_smul,
      (measurePreserving_add_left volume x).map_eq, finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (pow_pos hs_pos d))]
    exact mT3.aemeasurable
  have hcov :
      ∫⁻ y in (Q₀ : Set _), (ENNReal.ofReal ‖iteratedFDeriv ℝ m f (T y)‖) ^ (2 : ℝ) ≤
        ENNReal.ofReal ((1 - t) ^ d)⁻¹ *
          ∫⁻ z in (Q₀ : Set _), (ENNReal.ofReal ‖iteratedFDeriv ℝ m f z‖) ^ (2 : ℝ) := by
    rw [← lintegral_indicator Q₀.isOpen.measurableSet]
    calc ∫⁻ y, (Q₀ : Set _).indicator (fun y ↦ φ (T y)) y
        ≤ ∫⁻ y, (Q₀ : Set _).indicator φ (T y) := lintegral_mono fun y ↦ by
          by_cases hy : y ∈ (Q₀ : Set _)
          · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (hT_maps hy)]
          · simp [Set.indicator_of_notMem hy]
      _ = ∫⁻ z, (Q₀ : Set _).indicator φ z ∂(Measure.map T volume) := by
          refine (lintegral_map' ?_ hcont_T.measurable.aemeasurable).symm
          rw [hmap_T]; exact hφ_aem.smul_measure _
      _ = ENNReal.ofReal ((1 - t) ^ d)⁻¹ *
            ∫⁻ z in (Q₀ : Set _), (ENNReal.ofReal ‖iteratedFDeriv ℝ m f z‖) ^ (2 : ℝ) := by
          rw [hmap_T, lintegral_smul_measure, smul_eq_mul,
            lintegral_indicator Q₀.isOpen.measurableSet]
  have hL2_u :
      (∫⁻ z in (Q₀ : Set _), (ENNReal.ofReal ‖iteratedFDeriv ℝ m f z‖) ^ (2 : ℝ)) ^
          ((1 : ℝ) / 2) ≤
        ENNReal.ofReal ‖u‖ := by
    have hmem := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn m u hf hu m le_rfl
    have hlp := TauCeti.Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn m u hf hu m le_rfl
    have heq : (∫⁻ z in (Q₀ : Set _), (ENNReal.ofReal ‖iteratedFDeriv ℝ m f z‖) ^ (2 : ℝ)) ^
        ((1 : ℝ) / 2) = eLpNorm (iteratedFDeriv ℝ m f) 2 (volume.restrict (Q₀ : Set _)) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hmem.aestronglyMeasurable]
      dsimp only [Q₀]
      simp
    rw [heq, ← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hlp
  have h1m : ENNReal.ofReal ((1 - t) ^ (m - 1)) =
      ENNReal.ofReal ((1 - t) ^ ((m - 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast]
  calc ∫⁻ y in (Q₀ : Set _),
        ENNReal.ofReal ((1 - t) ^ (m - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖)
      = ENNReal.ofReal ((1 - t) ^ (m - 1)) *
          ∫⁻ y in (Q₀ : Set _), ENNReal.ofReal ‖iteratedFDeriv ℝ m f (T y)‖ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y ↦ ?_
        rw [hT_eq y, ENNReal.ofReal_mul (pow_nonneg hs_pos.le _)]
    _ ≤ ENNReal.ofReal ((1 - t) ^ (m - 1)) *
          (ENNReal.ofReal ((1 - t) ^ d)⁻¹ *
            ∫⁻ z in (Q₀ : Set _), (ENNReal.ofReal ‖iteratedFDeriv ℝ m f z‖) ^ (2 : ℝ)) ^
            ((1 : ℝ) / 2) := by
        gcongr; exact hL1_le_L2.trans (ENNReal.rpow_le_rpow hcov (by norm_num))
    _ = ENNReal.ofReal ((1 - t) ^ (m - 1)) *
          ((ENNReal.ofReal ((1 - t) ^ d)⁻¹) ^ ((1 : ℝ) / 2) *
            (∫⁻ z in (Q₀ : Set _), (ENNReal.ofReal ‖iteratedFDeriv ℝ m f z‖) ^ (2 : ℝ)) ^
              ((1 : ℝ) / 2)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    _ ≤ ENNReal.ofReal ((1 - t) ^ (m - 1)) *
          (ENNReal.ofReal ((1 - t) ^ (-(d : ℝ) / 2)) * ENNReal.ofReal ‖u‖) := by
        have hrpow : (ENNReal.ofReal ((1 - t) ^ d)⁻¹) ^ ((1 : ℝ) / 2) =
            ENNReal.ofReal ((1 - t) ^ (-(d : ℝ) / 2)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (pow_nonneg hs_pos.le d))
            (by norm_num), ← Real.rpow_natCast, ← Real.rpow_neg hs_pos.le,
            ← Real.rpow_mul hs_pos.le]
          ring_nf
        rw [hrpow]; gcongr
    _ = ENNReal.ofReal ((1 - t) ^ ((m - 1 : ℕ) : ℝ) * (1 - t) ^ (-(d : ℝ) / 2) * ‖u‖) := by
        rw [h1m, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- Supercritical Sobolev-to-`C^0` embedding on the unit cube `(0, 1)^d` (`d < 2 * m`) for `C^m`
representatives: `sup_{x ∈ (0, 1)^d} |f x| ≤ C * ‖u‖_{W^{m,2}((0, 1)^d)}`. -/
theorem exists_unitCube_sup_le_sobolevNorm_smooth {d m : ℕ} (hd : 0 < d) (hm : 1 ≤ m)
    (hdm : d < 2 * m) :
    ∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}
      (u : TauCeti.Wkp volume (openBox (0 : Fin d → ℝ) 1) 2 m),
      ContDiffOn ℝ m f (openBox (0 : Fin d → ℝ) 1) →
      (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (openBox (0 : Fin d → ℝ) 1 : Set _)] f →
      ∀ x ∈ openBox (0 : Fin d → ℝ) 1, |f x| ≤ C * ‖u‖ := by
  let α : ℝ := ((m - 1 : ℕ) : ℝ) - (d : ℝ) / 2
  have hα : -1 < α := by
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
    have hdm' : (d : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hdm
    dsimp [α]; linarith
  have hα1_pos : 0 < α + 1 := by linarith
  let C : ℝ := (∑ k ∈ Finset.range m, (k.factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ k) +
    ((m - 1).factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ m * (α + 1)⁻¹
  have hC_pos : 0 < C := by
    have h0 : 0 ∈ Finset.range m := Finset.mem_range.mpr hm
    have h1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range m, (k.factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ k := by
      simpa using Finset.single_le_sum (f := fun k ↦ (k.factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ k)
        (fun k _ ↦ by positivity) h0
    have h2 : 0 ≤ ((m - 1).factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ m * (α + 1)⁻¹ := by positivity
    linarith
  refine ⟨C, hC_pos, fun {f} u hf hu x hx ↦ ?_⟩
  let Q₀ := openBox (0 : Fin d → ℝ) 1
  have hvol : volume (Q₀ : Set (EuclideanSpace ℝ (Fin d))) = 1 := volume_unitCube_eq_one d
  have hpt : ∀ y ∈ (Q₀ : Set _), ENNReal.ofReal |f x| ≤
      (∑ k ∈ Finset.range m, ENNReal.ofReal ((k.factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ k *
        ‖iteratedFDeriv ℝ k f y‖)) +
      ENNReal.ofReal (((m - 1).factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ m) *
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((1 - t) ^ (m - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖) := by
    intro y hy
    have horder : ((m - 1 : ℕ) : WithTop ℕ∞) + 1 = (m : WithTop ℕ∞) := by
      exact_mod_cast Nat.sub_add_cancel hm
    have htay := map_add_eq_sum_add_integral_iteratedFDeriv (n := m - 1) (f := f) (x := y)
      (y := x - y) fun t ht ↦ by
      have hconv : y + t • (x - y) ∈ (Q₀ : Set _) := by
        have hc := convex_openBox (0 : Fin d → ℝ) 1 hy hx (sub_nonneg.mpr ht.2) ht.1 (by linarith)
        have hpt' : (1 - t) • y + t • x = y + t • (x - y) := by module
        rwa [← hpt']
      have hcd := hf.contDiffAt (Q₀.isOpen.mem_nhds hconv)
      rwa [horder]
    rw [add_sub_cancel, Nat.sub_add_cancel hm] at htay
    have hnorm_x : |f x| ≤
        (∑ k ∈ Finset.range m, (k.factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ k * ‖iteratedFDeriv ℝ k f y‖) +
        ((m - 1).factorial : ℝ)⁻¹ *
          ‖∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) •
            iteratedFDeriv ℝ m f (y + t • (x - y)) (fun _ ↦ x - y)‖ := by
      have h1 : |f x| = ‖f x‖ := (Real.norm_eq_abs _).symm
      rw [h1, htay]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hop : ‖iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ x - y)‖ ≤
            ‖iteratedFDeriv ℝ k f y‖ * (√(d : ℝ)) ^ k := by
          refine ((iteratedFDeriv ℝ k f y).le_opNorm (fun _ ↦ x - y)).trans ?_
          rw [Finset.prod_const, Finset.card_fin]
          gcongr; exact norm_sub_le_sqrt_dim_unitCube hx hy
        calc (k.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k f y (fun _ : Fin k ↦ x - y)‖
            ≤ (k.factorial : ℝ)⁻¹ * (‖iteratedFDeriv ℝ k f y‖ * (√(d : ℝ)) ^ k) := by
              gcongr
          _ = (k.factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ k * ‖iteratedFDeriv ℝ k f y‖ := by ring
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hrem : ENNReal.ofReal (((m - 1).factorial : ℝ)⁻¹ *
          ‖∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) •
            iteratedFDeriv ℝ m f (y + t • (x - y)) (fun _ ↦ x - y)‖) ≤
        ENNReal.ofReal (((m - 1).factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ m) *
          ∫⁻ t in Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((1 - t) ^ (m - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      have hint_le := norm_integral_le_lintegral_norm
        (μ := volume.restrict (Ioo (0 : ℝ) 1))
        (fun t ↦ (1 - t) ^ (m - 1) • iteratedFDeriv ℝ m f (y + t • (x - y)) (fun _ ↦ x - y))
      have hof : ENNReal.ofReal ‖∫ t in Ioo (0 : ℝ) 1, (1 - t) ^ (m - 1) •
            iteratedFDeriv ℝ m f (y + t • (x - y)) (fun _ ↦ x - y)‖ ≤
          ENNReal.ofReal ((√(d : ℝ)) ^ m) *
            ∫⁻ t in Ioo (0 : ℝ) 1,
              ENNReal.ofReal ((1 - t) ^ (m - 1) *
                ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖) := by
        calc ENNReal.ofReal _ ≤ ENNReal.ofReal (ENNReal.toReal (∫⁻ t in Ioo (0 : ℝ) 1,
                ENNReal.ofReal ‖(1 - t) ^ (m - 1) •
                  iteratedFDeriv ℝ m f (y + t • (x - y)) (fun _ ↦ x - y)‖)) :=
              ENNReal.ofReal_le_ofReal hint_le
          _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1,
                ENNReal.ofReal ‖(1 - t) ^ (m - 1) •
                  iteratedFDeriv ℝ m f (y + t • (x - y)) (fun _ ↦ x - y)‖ :=
              ENNReal.ofReal_toReal_le
          _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1,
                ENNReal.ofReal ((√(d : ℝ)) ^ m) *
                  ENNReal.ofReal ((1 - t) ^ (m - 1) *
                    ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖) := by
              refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
              rw [← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2.le) _)]
              have hop : ‖iteratedFDeriv ℝ m f (y + t • (x - y)) (fun _ : Fin m ↦ x - y)‖ ≤
                  ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖ * (√(d : ℝ)) ^ m := by
                refine ((iteratedFDeriv ℝ m f _).le_opNorm _).trans ?_
                rw [Finset.prod_const, Finset.card_fin]
                gcongr; exact norm_sub_le_sqrt_dim_unitCube hx hy
              nlinarith [pow_nonneg (sub_nonneg.mpr ht.2.le) (m - 1)]
          _ = ENNReal.ofReal ((√(d : ℝ)) ^ m) *
                ∫⁻ t in Ioo (0 : ℝ) 1,
                  ENNReal.ofReal ((1 - t) ^ (m - 1) *
                    ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left hof (by positivity)
    calc ENNReal.ofReal |f x|
        ≤ ENNReal.ofReal
            ((∑ k ∈ Finset.range m, (k.factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ k *
              ‖iteratedFDeriv ℝ k f y‖) +
            ((m - 1).factorial : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) •
              iteratedFDeriv ℝ m f (y + t • (x - y)) (fun _ ↦ x - y)‖) :=
          ENNReal.ofReal_le_ofReal hnorm_x
      _ = (∑ k ∈ Finset.range m, ENNReal.ofReal ((k.factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ k *
            ‖iteratedFDeriv ℝ k f y‖)) +
            ENNReal.ofReal (((m - 1).factorial : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) •
              iteratedFDeriv ℝ m f (y + t • (x - y)) (fun _ ↦ x - y)‖) := by
          rw [ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity),
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      _ ≤ _ := add_le_add le_rfl hrem
  have hlint_le :
      ENNReal.ofReal |f x| ≤
        (∑ k ∈ Finset.range m, ∫⁻ y in (Q₀ : Set _),
          ENNReal.ofReal ((k.factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ k * ‖iteratedFDeriv ℝ k f y‖)) +
        ENNReal.ofReal (((m - 1).factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ m) *
          ∫⁻ y in (Q₀ : Set _), ∫⁻ t in Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((1 - t) ^ (m - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖) := by
    have hLHS : ENNReal.ofReal |f x| =
        ∫⁻ _y in (Q₀ : Set (EuclideanSpace ℝ (Fin d))), ENNReal.ofReal |f x| := by
      rw [setLIntegral_const (Q₀ : Set (EuclideanSpace ℝ (Fin d))), hvol, mul_one]
    rw [hLHS]
    refine (setLIntegral_mono' Q₀.isOpen.measurableSet hpt).trans ?_
    have hsum_aem : ∀ k ∈ Finset.range m, AEMeasurable
        (fun y ↦ ENNReal.ofReal ((k.factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ k *
          ‖iteratedFDeriv ℝ k f y‖))
        (volume.restrict (Q₀ : Set _)) := fun k hk ↦ by
      have hk_le : k ≤ m := (Finset.mem_range.mp hk).le
      have hcd := ContinuousOn.continuousOn_iteratedFDeriv hf Q₀.isOpen (by exact_mod_cast hk_le)
      exact ((continuous_const.continuousOn.mul hcd.norm).aestronglyMeasurable
        Q₀.isOpen.measurableSet).aemeasurable.ennreal_ofReal
    have hrem_aem : AEMeasurable (fun y ↦ ENNReal.ofReal
          (((m - 1).factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ m) *
          ∫⁻ t in Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((1 - t) ^ (m - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖))
        (volume.restrict (Q₀ : Set _)) := by
      refine AEMeasurable.const_mul ?_ _
      have hprod_aem : AEMeasurable (Function.uncurry fun y t ↦
            ENNReal.ofReal ((1 - t) ^ (m - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖))
          ((volume.restrict (Q₀ : Set _)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
        rw [Measure.prod_restrict]
        have hcont_m := ContinuousOn.continuousOn_iteratedFDeriv hf Q₀.isOpen le_rfl
        have hmaps : MapsTo (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.1 + p.2 • (x - p.1))
            ((Q₀ : Set _) ×ˢ Ioo (0 : ℝ) 1) (Q₀ : Set _) := fun ⟨y, t⟩ ⟨hy, ht⟩ ↦ by
          have hc := convex_openBox (0 : Fin d → ℝ) 1 hy hx (sub_nonneg.mpr ht.2.le) ht.1.le
            (by linarith)
          have hpt' : (1 - t) • y + t • x = y + t • (x - y) := by module
          dsimp only; rwa [← hpt']
        have hcont_prod : ContinuousOn
            (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
              (1 - p.2) ^ (m - 1) * ‖iteratedFDeriv ℝ m f (p.1 + p.2 • (x - p.1))‖)
            ((Q₀ : Set _) ×ˢ Ioo (0 : ℝ) 1) :=
          ((continuous_const.sub continuous_snd).pow (m - 1)).continuousOn.mul
            (hcont_m.comp (continuous_fst.add (continuous_snd.smul
              (continuous_const.sub continuous_fst))).continuousOn hmaps).norm
        exact ((hcont_prod.aestronglyMeasurable
          (Q₀.isOpen.measurableSet.prod measurableSet_Ioo)).aemeasurable).ennreal_ofReal
      exact hprod_aem.lintegral_prod_right'
    have hsum_int : ∀ s : Finset ℕ, (∀ k ∈ s, k ∈ Finset.range m) →
        ∫⁻ y in (Q₀ : Set _), ∑ k ∈ s,
          ENNReal.ofReal ((k.factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ k * ‖iteratedFDeriv ℝ k f y‖) =
        ∑ k ∈ s, ∫⁻ y in (Q₀ : Set _),
          ENNReal.ofReal ((k.factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ k * ‖iteratedFDeriv ℝ k f y‖) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert k s hk ih =>
        intro hs
        simp only [Finset.sum_insert hk]
        rw [lintegral_add_left' (hsum_aem k (hs k (Finset.mem_insert_self k s))),
          ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)]
    rw [lintegral_add_right' _ hrem_aem, hsum_int (Finset.range m) (fun _ hk ↦ hk),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hlow : ∀ k ∈ Finset.range m,
      ∫⁻ y in (Q₀ : Set _),
        ENNReal.ofReal ((k.factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ k * ‖iteratedFDeriv ℝ k f y‖) ≤
      ENNReal.ofReal ((k.factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ k * ‖u‖) := fun k hk ↦ by
    have hk_le : k ≤ m := (Finset.mem_range.mp hk).le
    have hcd := ContinuousOn.continuousOn_iteratedFDeriv hf Q₀.isOpen (by exact_mod_cast hk_le)
    have haesm_k : AEStronglyMeasurable (iteratedFDeriv ℝ k f) (volume.restrict (Q₀ : Set _)) :=
      hcd.aestronglyMeasurable Q₀.isOpen.measurableSet
    have hmeas : AEStronglyMeasurable (fun y ↦ ‖iteratedFDeriv ℝ k f y‖)
        (volume.restrict (Q₀ : Set _)) := haesm_k.norm
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hmeas
    have hL1 : eLpNorm (fun y ↦ ‖iteratedFDeriv ℝ k f y‖) 1 (volume.restrict (Q₀ : Set _)) =
        ∫⁻ y in (Q₀ : Set _), ENNReal.ofReal ‖iteratedFDeriv ℝ k f y‖ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hmeas]
      exact lintegral_congr fun _ ↦ by simp [Real.eNorm_eq_ofReal_abs]
    have hL2 : eLpNorm (fun y ↦ ‖iteratedFDeriv ℝ k f y‖) 2 (volume.restrict (Q₀ : Set _)) =
        eLpNorm (iteratedFDeriv ℝ k f) 2 (volume.restrict (Q₀ : Set _)) :=
      eLpNorm_norm (iteratedFDeriv ℝ k f) haesm_k
    have hmeas1 : (volume.restrict (Q₀ : Set (EuclideanSpace ℝ (Fin d)))) Set.univ ^
        (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = 1 := by
      rw [Measure.restrict_apply_univ, hvol, ENNReal.one_rpow]
    rw [hL1, hL2, hmeas1, mul_one] at h1
    have hmem := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn m u hf hu k hk_le
    have hlp := TauCeti.Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn m u hf hu k hk_le
    have hL2_u : eLpNorm (iteratedFDeriv ℝ k f) 2 (volume.restrict (Q₀ : Set _)) ≤
        ENNReal.ofReal ‖u‖ := by
      rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal hlp
    calc ∫⁻ y in (Q₀ : Set _),
          ENNReal.ofReal ((k.factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ k * ‖iteratedFDeriv ℝ k f y‖)
        = ENNReal.ofReal ((k.factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ k) *
            ∫⁻ y in (Q₀ : Set _), ENNReal.ofReal ‖iteratedFDeriv ℝ k f y‖ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun _ ↦ by rw [ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((k.factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ k) * ENNReal.ofReal ‖u‖ := by
          gcongr; exact h1.trans hL2_u
      _ = ENNReal.ofReal ((k.factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ k * ‖u‖) :=
          (ENNReal.ofReal_mul (by positivity)).symm
  have hrem_swap :
      ∫⁻ y in (Q₀ : Set _), ∫⁻ t in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - t) ^ (m - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖) ≤
      ENNReal.ofReal ((α + 1)⁻¹ * ‖u‖) := by
    have : IsFiniteMeasure (volume.restrict (Q₀ : Set (EuclideanSpace ℝ (Fin d)))) :=
      ⟨by rw [Measure.restrict_apply_univ, hvol]; exact ENNReal.one_lt_top⟩
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
          exact ENNReal.one_lt_top⟩
    have hprod_aem : AEMeasurable (Function.uncurry fun y t ↦
          ENNReal.ofReal ((1 - t) ^ (m - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖))
        ((volume.restrict (Q₀ : Set _)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict]
      have hcont_m := ContinuousOn.continuousOn_iteratedFDeriv hf Q₀.isOpen le_rfl
      have hmaps : MapsTo (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.1 + p.2 • (x - p.1))
          ((Q₀ : Set _) ×ˢ Ioo (0 : ℝ) 1) (Q₀ : Set _) := fun ⟨y, t⟩ ⟨hy, ht⟩ ↦ by
        have hc := convex_openBox (0 : Fin d → ℝ) 1 hy hx (sub_nonneg.mpr ht.2.le) ht.1.le
          (by linarith)
        have hpt' : (1 - t) • y + t • x = y + t • (x - y) := by module
        dsimp only; rwa [← hpt']
      have hcont_prod : ContinuousOn
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
            (1 - p.2) ^ (m - 1) * ‖iteratedFDeriv ℝ m f (p.1 + p.2 • (x - p.1))‖)
          ((Q₀ : Set _) ×ˢ Ioo (0 : ℝ) 1) :=
        ((continuous_const.sub continuous_snd).pow (m - 1)).continuousOn.mul
          (hcont_m.comp (continuous_fst.add (continuous_snd.smul
            (continuous_const.sub continuous_fst))).continuousOn hmaps).norm
      exact ((hcont_prod.aestronglyMeasurable
        (Q₀.isOpen.measurableSet.prod measurableSet_Ioo)).aemeasurable).ennreal_ofReal
    rw [lintegral_lintegral_swap hprod_aem]
    calc ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ y in (Q₀ : Set _),
          ENNReal.ofReal ((1 - t) ^ (m - 1) * ‖iteratedFDeriv ℝ m f (y + t • (x - y))‖)
        ≤ ∫⁻ t in Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((1 - t) ^ ((m - 1 : ℕ) : ℝ) * (1 - t) ^ (-(d : ℝ) / 2) * ‖u‖) :=
          setLIntegral_mono' measurableSet_Ioo fun t ht ↦
            lintegral_norm_iteratedFDeriv_unitCube_comp_le u hf hu hx ht
      _ = (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ α)) * ENNReal.ofReal ‖u‖ := by
          rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          have hs_pos : 0 < 1 - t := sub_pos.mpr ht.2
          rw [← Real.rpow_add hs_pos, ENNReal.ofReal_mul (Real.rpow_nonneg hs_pos.le _)]
          congr 3; dsimp [α]; ring
      _ = ENNReal.ofReal ((α + 1)⁻¹ * ‖u‖) := by
          rw [lintegral_unitCube_one_sub_rpow hα,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hα1_pos.le)]
  have hfinal : ENNReal.ofReal |f x| ≤ ENNReal.ofReal (C * ‖u‖) := by
    calc ENNReal.ofReal |f x|
        ≤ (∑ k ∈ Finset.range m, ENNReal.ofReal ((k.factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ k * ‖u‖)) +
            ENNReal.ofReal (((m - 1).factorial : ℝ)⁻¹ * (√(d : ℝ)) ^ m) *
              ENNReal.ofReal ((α + 1)⁻¹ * ‖u‖) :=
          hlint_le.trans (add_le_add (Finset.sum_le_sum fun k hk ↦ hlow k hk)
            (mul_le_mul_of_nonneg_left hrem_swap (by positivity)))
      _ = ENNReal.ofReal (C * ‖u‖) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)]
          congr 1; dsimp [C]; rw [add_mul, Finset.sum_mul]; ring
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le (norm_nonneg u))).mp hfinal

/-- Supercritical Sobolev-to-`C^0` embedding on the unit cube `(0, 1)^d` (`d < 2 * m`) for all
representatives continuous on the closed unit cube `closure ((0, 1)^d)`:
`sup_{x ∈ [0, 1]^d} |f x| ≤ C * ‖u‖_{W^{m,2}((0, 1)^d)}`. -/
theorem exists_unitCube_sup_le_sobolevNorm {d m : ℕ} (hd : 0 < d) (hm : 1 ≤ m)
    (hdm : d < 2 * m) :
    ∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}
      (u : TauCeti.Wkp volume (openBox (0 : Fin d → ℝ) 1) 2 m),
      ContinuousOn f (closure (openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d)))) →
      (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (openBox (0 : Fin d → ℝ) 1 : Set _)] f →
      ∀ x ∈ closure (openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d))),
        |f x| ≤ C * ‖u‖ := by
  obtain ⟨C, hC, hsmooth⟩ := exists_unitCube_sup_le_sobolevNorm_smooth hd hm hdm
  refine ⟨C, hC, fun {f} u hf hu x hx ↦ ?_⟩
  let Q₀ := openBox (0 : Fin d → ℝ) 1
  obtain ⟨v, g, hg, hvg, hvlim⟩ := TauCeti.Wkp.exists_contDiffOn_approximation
    (mu := volume) (Omega := Q₀) (p := 2) (by norm_num) m u
  have hv_lp : Filter.Tendsto (fun j ↦ TauCeti.Wkp.value m (v j)) Filter.atTop
      (nhds (TauCeti.Wkp.value m u)) := by
    simpa only [Function.comp_def, TauCeti.Wkp.valueL_apply] using
      ((TauCeti.Wkp.valueL (mu := volume) (Omega := Q₀) (p := 2) m).continuous.tendsto u).comp
        hvlim
  obtain ⟨ns, hns, hlim_ae⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hv_lp).exists_seq_tendsto_ae
  have hg_lim_ae : ∀ᵐ y ∂volume.restrict (Q₀ : Set _),
      Filter.Tendsto (fun k ↦ g (ns k) y) Filter.atTop (nhds (f y)) := by
    filter_upwards [hlim_ae, hu, ae_all_iff.mpr hvg] with y hy hfy hvg_y
    have h1 : (fun k ↦ g (ns k) y) = (fun k ↦ TauCeti.Wkp.value m (v (ns k)) y) :=
      funext fun k ↦ (hvg_y (ns k)).symm
    rw [h1, ← hfy]; exact hy
  have hdiff_smooth : ∀ j l, ∀ y ∈ (Q₀ : Set _), |g j y - g l y| ≤ C * ‖v j - v l‖ := by
    intro j l y hy
    have hcd : ContDiffOn ℝ m (fun z ↦ g j z - g l z) Q₀ :=
      ((hg j).sub (hg l)).of_le (by simp)
    have hae : (TauCeti.Wkp.value m (v j - v l) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Q₀ : Set _)] (fun z ↦ g j z - g l z) := by
      have hs : TauCeti.Wkp.value m (v j - v l) =
          TauCeti.Wkp.value m (v j) - TauCeti.Wkp.value m (v l) := by
        simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL m) (v j) (v l)
      rw [hs]
      filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value m (v j)) (TauCeti.Wkp.value m (v l)),
        hvg j, hvg l] with z hz h1 h2
      rw [hz, Pi.sub_apply, h1, h2]
    exact hsmooth (v j - v l) hcd hae y hy
  have hdiff_ae : ∀ k, ∀ᵐ y ∂volume.restrict (Q₀ : Set _),
      |g (ns k) y - f y| ≤ C * ‖v (ns k) - u‖ := fun k ↦ by
    filter_upwards [hg_lim_ae, ae_restrict_mem Q₀.isOpen.measurableSet] with y hy_lim hyQ
    have htL : Filter.Tendsto (fun l ↦ |g (ns k) y - g (ns l) y|) Filter.atTop
        (nhds |g (ns k) y - f y|) :=
      ((tendsto_const_nhds.sub hy_lim).abs)
    have htR : Filter.Tendsto (fun l ↦ C * ‖v (ns k) - v (ns l)‖) Filter.atTop
        (nhds (C * ‖v (ns k) - u‖)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.sub (hvlim.comp hns.tendsto_atTop)).norm)
    exact le_of_tendsto_of_tendsto htL htR
      (Filter.Eventually.of_forall fun l ↦ hdiff_smooth (ns k) (ns l) y hyQ)
  have hdiff_Q₀ : ∀ k, ∀ y ∈ (Q₀ : Set _), |g (ns k) y - f y| ≤ C * ‖v (ns k) - u‖ := by
    intro k y hy
    by_contra hlt
    push Not at hlt
    have hcont_g : ContinuousAt (g (ns k)) y :=
      ((hg (ns k)).continuousOn.continuousAt (Q₀.isOpen.mem_nhds hy))
    have hcont_f : ContinuousAt f y :=
      (hf.mono subset_closure).continuousAt (Q₀.isOpen.mem_nhds hy)
    have hcont_diff : ContinuousAt (fun z ↦ |g (ns k) z - f z|) y := (hcont_g.sub hcont_f).abs
    have hnhds : {z | C * ‖v (ns k) - u‖ < |g (ns k) z - f z|} ∈ nhds y :=
      hcont_diff.preimage_mem_nhds (Ioi_mem_nhds hlt)
    obtain ⟨U, hU_sub, hU_open, hyU⟩ := mem_nhds_iff.mp hnhds
    have hpos : 0 < volume (U ∩ (Q₀ : Set _)) :=
      (hU_open.inter Q₀.isOpen).measure_pos volume ⟨y, hyU, hy⟩
    have hae_k := hdiff_ae k
    rw [ae_restrict_iff' Q₀.isOpen.measurableSet] at hae_k
    have hnull_set :
        volume {z | z ∈ (Q₀ : Set _) ∧ ¬ |g (ns k) z - f z| ≤ C * ‖v (ns k) - u‖} = 0 := by
      simpa [ae_iff, not_imp] using hae_k
    have hsub_null :
        U ∩ (Q₀ : Set _) ⊆ {z | z ∈ (Q₀ : Set _) ∧ ¬ |g (ns k) z - f z| ≤ C * ‖v (ns k) - u‖} :=
      fun z hz ↦ ⟨hz.2, not_le_of_gt (hU_sub hz.1)⟩
    exact hpos.ne' (measure_mono_null hsub_null hnull_set)
  have hQ₀ : ∀ y ∈ (Q₀ : Set _), |f y| ≤ C * ‖u‖ := by
    intro y hy
    have hk_bound : ∀ k, |f y| ≤ C * ‖v (ns k)‖ + C * ‖v (ns k) - u‖ := fun k ↦ by
      have hg_bd : |g (ns k) y| ≤ C * ‖v (ns k)‖ :=
        hsmooth (v (ns k)) ((hg (ns k)).of_le (by simp)) (hvg (ns k)) y hy
      have htri : |f y| ≤ |g (ns k) y| + |g (ns k) y - f y| := by
        simpa [abs_sub_comm] using abs_add_le (g (ns k) y) (f y - g (ns k) y)
      linarith [hdiff_Q₀ k y hy]
    have htR : Filter.Tendsto (fun k ↦ C * ‖v (ns k)‖ + C * ‖v (ns k) - u‖) Filter.atTop
        (nhds (C * ‖u‖)) := by
      have h1 : Filter.Tendsto (fun k ↦ C * ‖v (ns k)‖) Filter.atTop (nhds (C * ‖u‖)) :=
        tendsto_const_nhds.mul ((hvlim.comp hns.tendsto_atTop).norm)
      have h2 : Filter.Tendsto (fun k ↦ C * ‖v (ns k) - u‖) Filter.atTop (nhds (C * ‖u - u‖)) :=
        tendsto_const_nhds.mul (((hvlim.comp hns.tendsto_atTop).sub tendsto_const_nhds).norm)
      simpa [sub_self, norm_zero, mul_zero, add_zero] using h1.add h2
    exact ge_of_tendsto htR (Filter.Eventually.of_forall hk_bound)
  have hclosed : IsClosed ((closure (Q₀ : Set _)) ∩
      (fun y ↦ |f y|) ⁻¹' Set.Iic (C * ‖u‖)) :=
    hf.abs.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  have hsub : (Q₀ : Set _) ⊆ (closure (Q₀ : Set _)) ∩
      (fun y ↦ |f y|) ⁻¹' Set.Iic (C * ‖u‖) :=
    fun y hy ↦ ⟨subset_closure hy, hQ₀ y hy⟩
  exact (closure_minimal hsub hclosed hx).2

end UnitCubeSobolevEmbedding

/-! ### 2. Ciarlet Tensor-Product `Q_r` Interpolation Error (`H^1` and `L^2`) -/

section TensorLagrangeInterpolationError

private lemma sobolevSeminorm_lowerOrderN_eq {d : ℕ} (U : Opens (EuclideanSpace ℝ (Fin d)))
    {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) (u : TauCeti.Wkp volume U 2 m) :
    sobolevSeminorm U k l hkl (lowerOrderN U hlm u) =
      sobolevSeminorm U k m (hkl.trans hlm) u := by
  cases k with
  | zero => simp [sobolevSeminorm_zero_order, value_lowerOrderN]
  | succ j =>
    simp only [sobolevSeminorm_succ_order]
    congr 2
    apply TauCeti.Wkp.ext (j + 1)
    simp [value_lowerOrderN]

private lemma sobolevSeminorm_sub_le {d : ℕ} (U : Opens (EuclideanSpace ℝ (Fin d)))
    (k m : ℕ) (hkm : k ≤ m) (u v : TauCeti.Wkp volume U 2 m) :
    sobolevSeminorm U k m hkm (u - v) ≤
      sobolevSeminorm U k m hkm u + sobolevSeminorm U k m hkm v := by
  rw [sub_eq_add_neg]
  exact (sobolevSeminorm_add_le U k m hkm u (-v)).trans_eq (by rw [sobolevSeminorm_neg])

/-- Reference unit-cube `L^2` and `H^1` interpolation error estimate for tensor-product `Q_r`
Lagrange elements (`1 ≤ m ≤ r + 1`, `d < 2 * m`). -/
theorem exists_unitCube_tensorLagrangeInterp_error_const {d r m : ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    (hm1 : 1 ≤ m) (hmr : m ≤ r + 1) (hdm : d < 2 * m) :
    ∃ C > 0, ∀ (u : TauCeti.Wkp volume (openBox (0 : Fin d → ℝ) 1) 2 m)
      (f : EuclideanSpace ℝ (Fin d) → ℝ),
      ContinuousOn f (closure (openBox (0 : Fin d → ℝ) 1 : Set (EuclideanSpace ℝ (Fin d)))) →
      (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (openBox (0 : Fin d → ℝ) 1 : Set _)] f →
      ∀ k (hk1 : k ≤ 1),
        sobolevSeminorm (openBox (0 : Fin d → ℝ) 1) k 1 hk1
            (lowerOrderN (openBox (0 : Fin d → ℝ) 1) hm1 u -
              tensorLagrangeToWkp (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r
                (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) hr
                (fun ν ↦ f (cartesianNode (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r ν))) ≤
          C * sobolevSeminorm (openBox (0 : Fin d → ℝ) 1) m m le_rfl u := by
  obtain ⟨C_bh, hC_bh, hbh⟩ := exists_unit_cube_poly_approx_const d m
  obtain ⟨C_emb, hC_emb, hemb⟩ := exists_unitCube_sup_le_sobolevNorm hd hm1 hdm
  obtain ⟨C_inv, hC_inv, hinv⟩ := exists_tensorLagrange_inverse_ineq_const (r := r) hd hr le_rfl
  let C_norm : ℝ := √((m + 1 : ℕ) : ℝ) * C_bh
  let C : ℝ := C_bh + max 1 C_inv * (refLebesgueConst r ^ d * (C_emb * C_norm))
  have hC_pos : 0 < C := by
    have hL : 0 < refLebesgueConst r ^ d := pow_pos (refLebesgueConst_pos r) d
    have hM : 0 < max 1 C_inv := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hCN : 0 ≤ C_norm := by positivity
    positivity
  refine ⟨C, hC_pos, fun u f hf hu k hk1 ↦ ?_⟩
  let Q₀ := openBox (0 : Fin d → ℝ) 1
  obtain ⟨q, hq⟩ := hbh u
  let q_m_coord : coordPolySubmodule (fun _ : Fin d ↦ m - 1) :=
    ⟨q.val, totalDegreePolySubmodule_le_coordPolySubmodule (fun _ ↦ le_rfl) q.property⟩
  let q_r_coord : coordPolySubmodule (fun _ : Fin d ↦ r) :=
    ⟨q.val, totalDegreePolySubmodule_le_coordPolySubmodule (fun _ ↦ by omega) q.property⟩
  let q_m := polyToWkp Q₀ (isBounded_openBox 0 1) m q_m_coord
  let q_1 := polyToWkp Q₀ (isBounded_openBox 0 1) 1 q_r_coord
  have hqm_low : lowerOrderN Q₀ hm1 q_m = q_1 := by
    apply TauCeti.Wkp.ext 1; apply Lp.ext; rw [value_lowerOrderN]
    exact (value_polyToWkp_ae Q₀ (isBounded_openBox 0 1) m q_m_coord).trans
      (value_polyToWkp_ae Q₀ (isBounded_openBox 0 1) 1 q_r_coord).symm
  have hI₀_q :
      tensorLagrangeToWkp (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r
          (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) hr
          (fun ν ↦ q.val (cartesianNode (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r ν)) =
        q_1 :=
    tensorLagrangeToWkp_interp_eq_polyToWkp (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) hr q_r_coord
  let I₀ : (EuclideanSpace ℝ (Fin d) → ℝ) → TauCeti.Wkp volume Q₀ 2 1 := fun g ↦
    tensorLagrangeToWkp (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r
      (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) hr
      (fun ν ↦ g (cartesianNode (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r ν))
  have herr_split : lowerOrderN Q₀ hm1 u - I₀ f =
      lowerOrderN Q₀ hm1 (u - q_m) - I₀ (fun x ↦ f x - q.val x) := by
    have h1 : lowerOrderN Q₀ hm1 (u - q_m) = lowerOrderN Q₀ hm1 u - q_1 := by
      rw [lowerOrderN_sub, hqm_low]
    have h2 : I₀ (fun x ↦ f x - q.val x) = I₀ f - q_1 := by
      have hs : (fun ν ↦ f (cartesianNode (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r ν) -
            q.val (cartesianNode (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r ν)) =
          (fun ν ↦ f (cartesianNode (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r ν)) -
            (fun ν ↦ q.val (cartesianNode (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r ν)) := rfl
      dsimp only [I₀]; rw [hs, map_sub, hI₀_q]
    rw [h1, h2]; abel
  have hnorm_diff : ‖u - q_m‖ ≤ C_norm * sobolevSeminorm Q₀ m m le_rfl u := by
    have hsq : ‖u - q_m‖ ^ 2 ≤ (C_norm * sobolevSeminorm Q₀ m m le_rfl u) ^ 2 := by
      rw [norm_sq_eq_sum_sobolevSeminorm_sq Q₀ m (u - q_m)]
      calc ∑ j : Fin (m + 1),
            (sobolevSeminorm Q₀ j.val m (Nat.le_of_lt_succ j.isLt) (u - q_m)) ^ 2
          ≤ ∑ _j : Fin (m + 1), (C_bh * sobolevSeminorm Q₀ m m le_rfl u) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (sobolevSeminorm_nonneg _ _ _ _ _)
              (hq j.val (Nat.le_of_lt_succ j.isLt)) 2
        _ = ((m + 1 : ℕ) : ℝ) * (C_bh * sobolevSeminorm Q₀ m m le_rfl u) ^ 2 := by
            simp
        _ = (C_norm * sobolevSeminorm Q₀ m m le_rfl u) ^ 2 := by
            have hsq_rt : (√((m + 1 : ℕ) : ℝ)) ^ 2 = ((m + 1 : ℕ) : ℝ) :=
              Real.sq_sqrt (Nat.cast_nonneg _)
            dsimp [C_norm]
            calc ((m + 1 : ℕ) : ℝ) * (C_bh * sobolevSeminorm Q₀ m m le_rfl u) ^ 2
                = (√((m + 1 : ℕ) : ℝ)) ^ 2 * (C_bh * sobolevSeminorm Q₀ m m le_rfl u) ^ 2 := by
                  rw [hsq_rt]
              _ = (√((m + 1 : ℕ) : ℝ) * C_bh * sobolevSeminorm Q₀ m m le_rfl u) ^ 2 := by ring
    refine le_of_pow_le_pow_left₀ two_ne_zero ?_ hsq
    exact mul_nonneg (by positivity) (sobolevSeminorm_nonneg _ _ _ _ _)
  have hsup_diff : ∀ ν : CartesianNodeIdx (fun _ : Fin d ↦ 1) r,
      |(fun x ↦ f x - q.val x) (cartesianNode (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r ν)| ≤
        C_emb * (C_norm * sobolevSeminorm Q₀ m m le_rfl u) := by
    intro ν
    have hf_cont : ContinuousOn (fun x ↦ f x - q.val x) (closure (Q₀ : Set _)) :=
      hf.sub (contDiff_of_mem_totalDegreePolySubmodule q.property).continuous.continuousOn
    have hu_ae : (TauCeti.Wkp.value m (u - q_m) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Q₀ : Set _)] (fun x ↦ f x - q.val x) := by
      have hs : TauCeti.Wkp.value m (u - q_m) =
          TauCeti.Wkp.value m u - TauCeti.Wkp.value m q_m := by
        simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL m) u q_m
      rw [hs]
      filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value m u) (TauCeti.Wkp.value m q_m), hu,
        value_polyToWkp_ae Q₀ (isBounded_openBox 0 1) m q_m_coord] with x hsub hx1 hx2
      rw [hsub, Pi.sub_apply, hx1, hx2]
    have hbd := hemb (u - q_m) hf_cont hu_ae (cartesianNode (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r ν)
      (cartesianNode_mem_closure_openBox (fun _ ↦ zero_lt_one) (fun _ ↦ 1) r ν)
    exact hbd.trans (mul_le_mul_of_nonneg_left hnorm_diff hC_emb.le)
  have hI_L2 : sobolevSeminorm Q₀ 0 1 (Nat.zero_le 1) (I₀ (fun x ↦ f x - q.val x)) ≤
      refLebesgueConst r ^ d * (C_emb * C_norm * sobolevSeminorm Q₀ m m le_rfl u) := by
    have h0 := sobolevSeminorm_zero_tensorLagrangeToWkp_le (a := (0 : Fin d → ℝ)) (b := 1)
      (M := fun _ ↦ 1) (r := r) (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) hr
      (fun ν ↦ f (cartesianNode (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r ν) -
        q.val (cartesianNode (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r ν)) hsup_diff
    have hvol1 :
        (∏ _k : Fin d, ((1 : Fin d → ℝ) _k - (0 : Fin d → ℝ) _k)) ^ ((1 : ℝ) / 2) = 1 := by
      simp
    rw [hvol1, mul_one, ← mul_assoc] at h0
    simpa only [I₀, Q₀, mul_assoc] using h0
  have hI_k : sobolevSeminorm Q₀ k 1 hk1 (I₀ (fun x ↦ f x - q.val x)) ≤
      max 1 C_inv * (refLebesgueConst r ^ d * (C_emb * C_norm)) *
        sobolevSeminorm Q₀ m m le_rfl u := by
    have hsem_nn : 0 ≤ sobolevSeminorm Q₀ 0 1 (Nat.zero_le 1) (I₀ (fun x ↦ f x - q.val x)) :=
      sobolevSeminorm_nonneg _ _ _ _ _
    have hk_le : sobolevSeminorm Q₀ k 1 hk1 (I₀ (fun x ↦ f x - q.val x)) ≤
        max 1 C_inv * sobolevSeminorm Q₀ 0 1 (Nat.zero_le 1) (I₀ (fun x ↦ f x - q.val x)) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
      · exact le_mul_of_one_le_left hsem_nn (le_max_left 1 C_inv)
      · have hγ : HasBoundedAspectRatio (fun _ : Fin d ↦ (0 : ℝ))
            (fun k ↦ ((1 : Fin d → ℝ) k - (0 : Fin d → ℝ) k) / ((1 : ℕ) : ℝ)) 1 := by
          have h01 := hasBoundedAspectRatio_zero_one (n := d) (γ := 1) le_rfl
          have heq : (fun k : Fin d ↦ ((1 : Fin d → ℝ) k - (0 : Fin d → ℝ) k) / ((1 : ℕ) : ℝ)) =
              (1 : Fin d → ℝ) := funext fun k ↦ by simp
          rw [heq]; exact h01
        have h1 := hinv (0 : Fin d → ℝ) 1 (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) hγ
          (fun ν ↦ f (cartesianNode (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r ν) -
            q.val (cartesianNode (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r ν))
        have hmesh1 : cartesianMeshSize (0 : Fin d → ℝ) (1 : Fin d → ℝ) (fun _ ↦ 1) = 1 := by
          rw [cartesianMeshSize_def]
          have heq : (fun k : Fin d ↦ ((1 : Fin d → ℝ) k - (0 : Fin d → ℝ) k) / ((1 : ℕ) : ℝ)) =
              (1 : Fin d → ℝ) := funext fun k ↦ by simp
          rw [heq]; exact boxMeshSize_zero_one hd
        rw [hmesh1, inv_one, mul_one] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C_inv) hsem_nn)
    calc sobolevSeminorm Q₀ k 1 hk1 (I₀ (fun x ↦ f x - q.val x))
        ≤ max 1 C_inv * sobolevSeminorm Q₀ 0 1 (Nat.zero_le 1) (I₀ (fun x ↦ f x - q.val x)) :=
          hk_le
      _ ≤ max 1 C_inv *
            (refLebesgueConst r ^ d * (C_emb * C_norm * sobolevSeminorm Q₀ m m le_rfl u)) :=
          mul_le_mul_of_nonneg_left hI_L2 (le_trans zero_le_one (le_max_left 1 C_inv))
      _ = max 1 C_inv * (refLebesgueConst r ^ d * (C_emb * C_norm)) *
            sobolevSeminorm Q₀ m m le_rfl u := by ring
  have hterm1 : sobolevSeminorm Q₀ k 1 hk1 (lowerOrderN Q₀ hm1 (u - q_m)) ≤
      C_bh * sobolevSeminorm Q₀ m m le_rfl u := by
    rw [sobolevSeminorm_lowerOrderN_eq Q₀ hk1 hm1]
    exact hq k (hk1.trans hm1)
  rw [herr_split]
  calc sobolevSeminorm Q₀ k 1 hk1 (lowerOrderN Q₀ hm1 (u - q_m) - I₀ (fun x ↦ f x - q.val x))
      ≤ sobolevSeminorm Q₀ k 1 hk1 (lowerOrderN Q₀ hm1 (u - q_m)) +
          sobolevSeminorm Q₀ k 1 hk1 (I₀ (fun x ↦ f x - q.val x)) :=
        sobolevSeminorm_sub_le Q₀ k 1 hk1 _ _
    _ ≤ C_bh * sobolevSeminorm Q₀ m m le_rfl u +
          max 1 C_inv * (refLebesgueConst r ^ d * (C_emb * C_norm)) *
            sobolevSeminorm Q₀ m m le_rfl u :=
        add_le_add hterm1 hI_k
    _ = C * sobolevSeminorm Q₀ m m le_rfl u := by dsimp [C]; ring

private lemma sobolevSeminorm_restrictL_congr {d : ℕ} {U V W : Opens (EuclideanSpace ℝ (Fin d))}
    (hUV : U = V) (hUW : U ≤ W) (hVW : V ≤ W) (k m : ℕ) (hkm : k ≤ m)
    (u : TauCeti.Wkp volume W 2 m) :
    sobolevSeminorm U k m hkm (TauCeti.Wkp.restrictL hUW m u) =
      sobolevSeminorm V k m hkm (TauCeti.Wkp.restrictL hVW m u) := by
  subst hUV; rfl

/-- Cellwise tensor-product `Q_r` Lagrange interpolation error estimate on each open element
`meshCell a b M α` of a shape-regular Cartesian hyperrectangle mesh (`1 ≤ m ≤ r + 1`,
`d < 2 * m`). -/
theorem exists_tensorLagrangeInterp_cell_error_const {d r m : ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    (hm1 : 1 ≤ m) (hmr : m ≤ r + 1) (hdm : d < 2 * m) {γ : ℝ} (hγ1 : 1 ≤ γ) :
    ∃ C > 0, ∀ (a b : Fin d → ℝ) (M : Fin d → ℕ) (hab : ∀ k, a k < b k)
      (hM : ∀ k, 1 ≤ M k),
      HasBoundedAspectRatio (fun _ ↦ 0) (fun k ↦ (b k - a k) / (M k : ℝ)) γ →
      ∀ (u : TauCeti.Wkp volume (openBox a b) 2 m) (f : EuclideanSpace ℝ (Fin d) → ℝ),
        ContinuousOn f (closure (openBox a b : Set (EuclideanSpace ℝ (Fin d)))) →
        (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (openBox a b : Set _)] f →
        ∀ (α : CartesianCellIdx M) (k : ℕ) (hk1 : k ≤ 1),
          sobolevSeminorm (meshCell a b M α) k 1 hk1
              (TauCeti.Wkp.restrictL (meshCell_le hab α) 1
                (lowerOrderN (openBox a b) hm1 u -
                  tensorLagrangeToWkp a b M r hab hM hr
                    (fun ν ↦ f (cartesianNode a b M r ν)))) ≤
            C * (cartesianMeshSize a b M) ^ (m - k) *
              sobolevSeminorm (meshCell a b M α) m m le_rfl
                (TauCeti.Wkp.restrictL (meshCell_le hab α) m u) := by
  obtain ⟨C₀, hC₀, hcube⟩ := exists_unitCube_tensorLagrangeInterp_error_const hd hr hm1 hmr hdm
  refine ⟨C₀ * γ, mul_pos hC₀ (lt_of_lt_of_le zero_lt_one hγ1),
    fun a b M hab hM hγ u f hf hu α k hk1 ↦ ?_⟩
  let Q₀ := openBox (0 : Fin d → ℝ) 1
  let a' := cellLower a b M α
  let b' := cellUpper a b M α
  let Q_α := openBox a' b'
  have hQ_α_eq : meshCell a b M α = Q_α := meshCell_def a b M α
  have hγ_cell : HasBoundedAspectRatio a' b' γ :=
    (hasBoundedAspectRatio_meshCell_iff a b M α γ).mpr hγ
  have hab_cell : ∀ i, a' i < b' i := (hasBoundedAspectRatio_iff.mp hγ_cell).2.1
  have hJ_pos : 0 < ∏ i : Fin d, (b' i - a' i) :=
    Finset.prod_pos fun i _ ↦ sub_pos.mpr (hab_cell i)
  have hmesh_cell : boxMeshSize a' b' = cartesianMeshSize a b M := boxMeshSize_meshCell a b M α
  have hh_pos : 0 < cartesianMeshSize a b M := cartesianMeshSize_pos hd hab hM
  let u_α : TauCeti.Wkp volume Q_α 2 m :=
    TauCeti.Wkp.restrictL (hQ_α_eq ▸ meshCell_le hab α) m u
  obtain ⟨w, hw_ae, hfwd_w, _⟩ := exists_pullback_openBox hd hγ_cell m u_α
  let fhat : EuclideanSpace ℝ (Fin d) → ℝ := fun xhat ↦ f (boxAffineMap a' b' xhat)
  have hfhat_cont : ContinuousOn fhat (closure (Q₀ : Set _)) := by
    refine hf.comp (boxAffineMap a' b').continuous.continuousOn fun xhat hxhat ↦ ?_
    dsimp only [Q₀] at hxhat
    have h01_eq : openBox (0 : Fin d → ℝ) 1 =
        openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)) := by
      congr 1
    rw [h01_eq, closure_openBox (fun _ ↦ zero_lt_one)] at hxhat
    rw [closure_openBox hab]
    intro i
    have hxi := hxhat i
    have ha_i : a i ≤ a' i := by
      dsimp only [a']; rw [cellLower_apply]
      exact (coarseKnot1D_mem_Icc (hab i).le (M i) (α i).castSucc).1
    have hb_i : b' i ≤ b i := by
      dsimp only [b']; rw [cellUpper_apply]
      exact (coarseKnot1D_mem_Icc (hab i).le (M i) (α i).succ).2
    have hcell_i : a' i ≤ b' i := (hab_cell i).le
    rw [boxAffineMap_apply]
    exact ⟨ha_i.trans (by nlinarith [hxi.1]),
      (by nlinarith [hxi.2] : a' i + (b' i - a' i) * xhat i ≤ b' i).trans hb_i⟩
  have hfun : ∀ x, boxLinearEquiv hab_cell x + WithLp.toLp 2 a' = boxAffineMap a' b' x :=
    fun x ↦ (boxAffineMap_eq_boxLinearEquiv_add hab_cell x).symm
  have hUV : (Q₀ : Set _) =
      (fun x ↦ boxLinearEquiv hab_cell x + WithLp.toLp 2 a') ⁻¹' (Q_α : Set _) := by
    have hEq : (fun x ↦ boxLinearEquiv hab_cell x + WithLp.toLp 2 a') = boxAffineMap a' b' :=
      funext hfun
    dsimp only [Q₀, Q_α]
    rw [hEq]; exact (preimage_boxAffineMap_openBox hab_cell).symm
  have hqmp := qmp_affine_restrict (boxLinearEquiv hab_cell) (WithLp.toLp 2 a') hUV
  have hu_α_ae : (TauCeti.Wkp.value m u_α : EuclideanSpace ℝ (Fin d) → ℝ)
    =ᵐ[volume.restrict (Q_α : Set _)] f :=
    (TauCeti.Wkp.value_restrictL_ae (hQ_α_eq ▸ meshCell_le hab α) m u).trans
      (ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (hQ_α_eq ▸ meshCell_le hab α)) hu)
  have hw_fhat_ae : (TauCeti.Wkp.value m w : EuclideanSpace ℝ (Fin d) → ℝ)
    =ᵐ[volume.restrict (Q₀ : Set _)] fhat := by
    refine hw_ae.trans ((hqmp.ae hu_α_ae).mono fun xhat hx ↦ ?_)
    dsimp only [fhat]; rw [← hfun xhat]; exact hx
  let err := lowerOrderN (openBox a b) hm1 u -
    tensorLagrangeToWkp a b M r hab hM hr (fun ν ↦ f (cartesianNode a b M r ν))
  let err_α : TauCeti.Wkp volume Q_α 2 1 :=
    TauCeti.Wkp.restrictL (hQ_α_eq ▸ meshCell_le hab α) 1 err
  obtain ⟨w_err, hw_err_ae, _, hrev_err⟩ := exists_pullback_openBox hd hγ_cell 1 err_α
  have hw_err_eq : w_err =
      lowerOrderN Q₀ hm1 w -
        tensorLagrangeToWkp (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r
          (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) hr
          (fun ν ↦ fhat (cartesianNode (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r ν)) := by
    let I₀ := tensorLagrangeToWkp (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r
      (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) hr
      (fun ν ↦ fhat (cartesianNode (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r ν))
    have herr_α_ae : (TauCeti.Wkp.value 1 err_α : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Q_α : Set _)] (fun y ↦ f y - tensorLagrangeInterp a b M r f y) := by
      have hs : TauCeti.Wkp.value 1 err =
          TauCeti.Wkp.value m u -
            TauCeti.Wkp.value 1
              (tensorLagrangeToWkp a b M r hab hM hr (fun ν ↦ f (cartesianNode a b M r ν))) := by
        dsimp only [err]
        rw [← TauCeti.Wkp.valueL_apply (mu := volume) (Omega := openBox a b) (p := 2) 1,
          map_sub, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply, value_lowerOrderN]
      have herr_global : (TauCeti.Wkp.value 1 err : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (openBox a b : Set _)]
          (fun y ↦ f y - tensorLagrangeInterp a b M r f y) := by
        rw [hs]
        filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value m u)
            (TauCeti.Wkp.value 1 (tensorLagrangeToWkp a b M r hab hM hr
              (fun ν ↦ f (cartesianNode a b M r ν)))),
          hu, value_tensorLagrangeToWkp_ae hab hM hr (fun ν ↦ f (cartesianNode a b M r ν))] with
          y hy h1 h2
        rw [hy, Pi.sub_apply, h1, h2, tensorLagrangeInterp_apply]
      exact (TauCeti.Wkp.value_restrictL_ae (hQ_α_eq ▸ meshCell_le hab α) 1 err).trans
        (ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.mpr (hQ_α_eq ▸ meshCell_le hab α)) herr_global)
    have hpull_ae : (TauCeti.Wkp.value 1 w_err : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Q₀ : Set _)]
        (fun xhat ↦ fhat xhat -
          tensorLagrangeInterp (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r fhat xhat) := by
      filter_upwards [hw_err_ae, hqmp.ae herr_α_ae,
        ae_restrict_mem Q₀.isOpen.measurableSet] with xhat h1 h2 hxhat
      have h2' : TauCeti.Wkp.value 1 err_α (boxAffineMap a' b' xhat) =
          fhat xhat - tensorLagrangeInterp a b M r f (boxAffineMap a' b' xhat) := by
        dsimp only [fhat]; rw [← hfun xhat]; exact h2
      rw [h1, h2',
        tensorLagrangeInterp_comp_boxAffineMap_cell hab hM hr f α (subset_closure hxhat)]
      rfl
    have hrhs_ae : (TauCeti.Wkp.value 1 (lowerOrderN Q₀ hm1 w - I₀) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Q₀ : Set _)]
        (fun xhat ↦ fhat xhat -
          tensorLagrangeInterp (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r fhat xhat) := by
      have hs : TauCeti.Wkp.value 1 (lowerOrderN Q₀ hm1 w - I₀) =
          TauCeti.Wkp.value m w - TauCeti.Wkp.value 1 I₀ := by
        rw [← TauCeti.Wkp.valueL_apply (mu := volume) (Omega := Q₀) (p := 2) 1,
          map_sub, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply, value_lowerOrderN]
      rw [hs]
      filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value m w) (TauCeti.Wkp.value 1 I₀),
        hw_fhat_ae, value_tensorLagrangeToWkp_ae (a := (0 : Fin d → ℝ)) (b := 1)
          (M := fun _ ↦ 1) (r := r) (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl) hr
          (fun ν ↦ fhat (cartesianNode (0 : Fin d → ℝ) 1 (fun _ ↦ 1) r ν))] with xhat h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, tensorLagrangeInterp_apply]
    exact TauCeti.Wkp.ext 1 (Lp.ext (hpull_ae.trans hrhs_ae.symm))
  have hunit := hcube w fhat hfhat_cont hw_fhat_ae k hk1
  rw [← hw_err_eq] at hunit
  have hJ_cancel : (∏ i : Fin d, (b' i - a' i)) ^ ((1 : ℝ) / 2) *
      (∏ i : Fin d, (b' i - a' i)) ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hJ_pos]; norm_num
  have hh_pow : (cartesianMeshSize a b M) ^ m / (cartesianMeshSize a b M) ^ k =
      (cartesianMeshSize a b M) ^ (m - k) := by
    rw [div_eq_iff (pow_ne_zero k hh_pos.ne'), ← pow_add, Nat.sub_add_cancel (hk1.trans hm1)]
  have hγ_le : γ ^ k ≤ γ := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
    · simpa using hγ1
    · simp
  have hfac_nn : 0 ≤ (γ / cartesianMeshSize a b M) ^ k *
      (∏ i : Fin d, (b' i - a' i)) ^ ((1 : ℝ) / 2) :=
    mul_nonneg (pow_nonneg (div_nonneg (lt_of_lt_of_le zero_lt_one hγ1).le hh_pos.le) k)
      (Real.rpow_nonneg hJ_pos.le _)
  suffices hgoal : sobolevSeminorm Q_α k 1 hk1 err_α ≤
      (C₀ * γ) * (cartesianMeshSize a b M) ^ (m - k) * sobolevSeminorm Q_α m m le_rfl u_α by
    rw [sobolevSeminorm_restrictL_congr hQ_α_eq (meshCell_le hab α)
        (hQ_α_eq ▸ meshCell_le hab α) k 1 hk1 err,
      sobolevSeminorm_restrictL_congr hQ_α_eq (meshCell_le hab α)
        (hQ_α_eq ▸ meshCell_le hab α) m m le_rfl u]
    exact hgoal
  calc sobolevSeminorm Q_α k 1 hk1 err_α
      ≤ (γ / boxMeshSize a' b') ^ k * (∏ i : Fin d, (b' i - a' i)) ^ ((1 : ℝ) / 2) *
          sobolevSeminorm Q₀ k 1 hk1 w_err := hrev_err k hk1
    _ = (γ / cartesianMeshSize a b M) ^ k * (∏ i : Fin d, (b' i - a' i)) ^ ((1 : ℝ) / 2) *
          sobolevSeminorm Q₀ k 1 hk1 w_err := by rw [hmesh_cell]
    _ ≤ (γ / cartesianMeshSize a b M) ^ k * (∏ i : Fin d, (b' i - a' i)) ^ ((1 : ℝ) / 2) *
          (C₀ * sobolevSeminorm Q₀ m m le_rfl w) :=
        mul_le_mul_of_nonneg_left hunit hfac_nn
    _ ≤ (γ / cartesianMeshSize a b M) ^ k * (∏ i : Fin d, (b' i - a' i)) ^ ((1 : ℝ) / 2) *
          (C₀ * ((boxMeshSize a' b') ^ m * (∏ i : Fin d, (b' i - a' i)) ^ (-(1 : ℝ) / 2) *
            sobolevSeminorm Q_α m m le_rfl u_α)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hfwd_w m le_rfl) hC₀.le) hfac_nn
    _ = C₀ * γ ^ k * (cartesianMeshSize a b M) ^ (m - k) *
          sobolevSeminorm Q_α m m le_rfl u_α := by
        rw [hmesh_cell, div_pow, ← hh_pow]
        have h1 :
            γ ^ k / cartesianMeshSize a b M ^ k * (∏ i : Fin d, (b' i - a' i)) ^ ((1 : ℝ) / 2) *
              (C₀ * (cartesianMeshSize a b M ^ m *
                (∏ i : Fin d, (b' i - a' i)) ^ (-(1 : ℝ) / 2) *
                  sobolevSeminorm Q_α m m le_rfl u_α)) =
            C₀ * γ ^ k * (cartesianMeshSize a b M ^ m / cartesianMeshSize a b M ^ k) *
              ((∏ i : Fin d, (b' i - a' i)) ^ ((1 : ℝ) / 2) *
                (∏ i : Fin d, (b' i - a' i)) ^ (-(1 : ℝ) / 2)) *
              sobolevSeminorm Q_α m m le_rfl u_α := by ring
        rw [h1, hJ_cancel, mul_one]
    _ ≤ (C₀ * γ) * (cartesianMeshSize a b M) ^ (m - k) * sobolevSeminorm Q_α m m le_rfl u_α := by
        have hsem_nn : 0 ≤ sobolevSeminorm Q_α m m le_rfl u_α := sobolevSeminorm_nonneg _ _ _ _ _
        have hm_nn : 0 ≤ (cartesianMeshSize a b M) ^ (m - k) := pow_nonneg hh_pos.le _
        gcongr

/-- Global tensor-product `Q_r` Lagrange interpolation error estimate in `L^2` (`k = 0`) and `H^1`
(`k = 1`) on shape-regular Cartesian hyperrectangle meshes (`1 ≤ m ≤ r + 1`, `d < 2 * m`). -/
theorem exists_tensorLagrangeInterp_error_const {d r m : ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    (hm1 : 1 ≤ m) (hmr : m ≤ r + 1) (hdm : d < 2 * m) {γ : ℝ} (hγ1 : 1 ≤ γ) :
    ∃ C > 0, ∀ (a b : Fin d → ℝ) (M : Fin d → ℕ) (hab : ∀ k, a k < b k)
      (hM : ∀ k, 1 ≤ M k),
      HasBoundedAspectRatio (fun _ ↦ 0) (fun k ↦ (b k - a k) / (M k : ℝ)) γ →
      ∀ (u : TauCeti.Wkp volume (openBox a b) 2 m) (f : EuclideanSpace ℝ (Fin d) → ℝ),
        ContinuousOn f (closure (openBox a b : Set (EuclideanSpace ℝ (Fin d)))) →
        (TauCeti.Wkp.value m u : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (openBox a b : Set _)] f →
        ∀ (k : ℕ) (hk1 : k ≤ 1),
          sobolevSeminorm (openBox a b) k 1 hk1
              (lowerOrderN (openBox a b) hm1 u -
                tensorLagrangeToWkp a b M r hab hM hr
                  (fun ν ↦ f (cartesianNode a b M r ν))) ≤
            C * (cartesianMeshSize a b M) ^ (m - k) *
              sobolevSeminorm (openBox a b) m m le_rfl u := by
  obtain ⟨C, hC, hcell⟩ := exists_tensorLagrangeInterp_cell_error_const hd hr hm1 hmr hdm hγ1
  refine ⟨C, hC, fun a b M hab hM hγ u f hf hu k hk1 ↦ ?_⟩
  let err := lowerOrderN (openBox a b) hm1 u -
    tensorLagrangeToWkp a b M r hab hM hr (fun ν ↦ f (cartesianNode a b M r ν))
  have hh_nn : 0 ≤ cartesianMeshSize a b M := (cartesianMeshSize_pos hd hab hM).le
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (mul_nonneg hC.le (pow_nonneg hh_nn _)) (sobolevSeminorm_nonneg _ _ _ _ _)) ?_
  rw [sobolevSeminorm_sq_eq_sum_meshCell hab hM k 1 hk1 err,
    mul_pow, sobolevSeminorm_sq_eq_sum_meshCell hab hM m m le_rfl u, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (sobolevSeminorm_nonneg _ _ _ _ _)
    (hcell a b M hab hM hγ u f hf hu α k hk1) 2

/-- Specialization of `exists_tensorLagrangeInterp_error_const` to optimal-order `H^1`
interpolation (`m = r + 1`, `k = 1`, requiring `d < 2 * (r + 1)`):
`|u - I_h^r u|_{H^1(Ω)} ≤ C * h ^ r * |u|_{H^{r+1}(Ω)}`. -/
theorem exists_tensorLagrangeInterp_h1_error_const {d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    (hdm : d < 2 * (r + 1)) {γ : ℝ} (hγ1 : 1 ≤ γ) :
    ∃ C > 0, ∀ (a b : Fin d → ℝ) (M : Fin d → ℕ) (hab : ∀ k, a k < b k)
      (hM : ∀ k, 1 ≤ M k),
      HasBoundedAspectRatio (fun _ ↦ 0) (fun k ↦ (b k - a k) / (M k : ℝ)) γ →
      ∀ (u : TauCeti.Wkp volume (openBox a b) 2 (r + 1)) (f : EuclideanSpace ℝ (Fin d) → ℝ),
        ContinuousOn f (closure (openBox a b : Set (EuclideanSpace ℝ (Fin d)))) →
        (TauCeti.Wkp.value (r + 1) u : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (openBox a b : Set _)] f →
        sobolevSeminorm (openBox a b) 1 1 le_rfl
            (lowerOrderN (openBox a b) (Nat.le_add_left 1 r) u -
              tensorLagrangeToWkp a b M r hab hM hr
                (fun ν ↦ f (cartesianNode a b M r ν))) ≤
          C * (cartesianMeshSize a b M) ^ r *
            sobolevSeminorm (openBox a b) (r + 1) (r + 1) le_rfl u := by
  obtain ⟨C, hC, herr⟩ :=
    exists_tensorLagrangeInterp_error_const hd hr (Nat.le_add_left 1 r) le_rfl hdm hγ1
  refine ⟨C, hC, fun a b M hab hM hγ u f hf hu ↦ ?_⟩
  simpa only [Nat.add_sub_cancel] using herr a b M hab hM hγ u f hf hu 1 le_rfl

end TensorLagrangeInterpolationError

/-! ### 3. Nodal Perturbation & A-Priori FDM Interpolation Bounds -/

section NodalPerturbation

/-- `L^2` stability under nodal perturbations: `‖I_h^r f - v_h[c]‖_{L^2(Ω)} ≤ Λ_r^d |Ω|^{1/2} δ`
whenever `|c ν - f(z_ν)| ≤ δ` at all nodes. -/
theorem sobolevSeminorm_zero_tensorLagrangeInterp_sub_le {d : ℕ} {a b : Fin d → ℝ}
    {M : Fin d → ℕ} {r : ℕ} (hab : ∀ k, a k < b k) (hM : ∀ k, 1 ≤ M k) (hr : 1 ≤ r)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : CartesianNodeIdx M r → ℝ) {δ : ℝ}
    (hc : ∀ ν, |c ν - f (cartesianNode a b M r ν)| ≤ δ) :
    sobolevSeminorm (openBox a b) 0 1 (Nat.zero_le 1)
        (tensorLagrangeToWkp a b M r hab hM hr (fun ν ↦ f (cartesianNode a b M r ν)) -
          tensorLagrangeToWkp a b M r hab hM hr c) ≤
      (refLebesgueConst r) ^ d * (∏ k : Fin d, (b k - a k)) ^ ((1 : ℝ) / 2) * δ := by
  rw [← map_sub]
  refine sobolevSeminorm_zero_tensorLagrangeToWkp_le hab hM hr _ fun ν ↦ ?_
  rw [Pi.sub_apply, abs_sub_comm]
  exact hc ν

/-- `H^1` stability under nodal perturbations on shape-regular Cartesian hyperrectangle meshes:
`|I_h^r f - v_h[c]|_{H^1(Ω)} ≤ C * h^{-1} * |Ω|^{1/2} * δ` whenever `|c ν - f(z_ν)| ≤ δ`. -/
theorem exists_tensorLagrangeInterp_sub_h1_const {d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    {γ : ℝ} (hγ1 : 1 ≤ γ) :
    ∃ C > 0, ∀ (a b : Fin d → ℝ) (M : Fin d → ℕ) (hab : ∀ k, a k < b k)
      (hM : ∀ k, 1 ≤ M k),
      HasBoundedAspectRatio (fun _ ↦ 0) (fun k ↦ (b k - a k) / (M k : ℝ)) γ →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : CartesianNodeIdx M r → ℝ) {δ : ℝ},
        (∀ ν, |c ν - f (cartesianNode a b M r ν)| ≤ δ) →
        sobolevSeminorm (openBox a b) 1 1 le_rfl
            (tensorLagrangeToWkp a b M r hab hM hr (fun ν ↦ f (cartesianNode a b M r ν)) -
              tensorLagrangeToWkp a b M r hab hM hr c) ≤
          C * (cartesianMeshSize a b M)⁻¹ *
            (∏ k : Fin d, (b k - a k)) ^ ((1 : ℝ) / 2) * δ := by
  obtain ⟨C_inv, hC_inv, hinv⟩ := exists_tensorLagrange_inverse_ineq_const (r := r) hd hr hγ1
  refine ⟨C_inv * (refLebesgueConst r) ^ d,
    mul_pos hC_inv (pow_pos (refLebesgueConst_pos r) d),
    fun a b M hab hM hγ f c {δ} hc ↦ ?_⟩
  have hh_nn : 0 ≤ (cartesianMeshSize a b M)⁻¹ :=
    inv_nonneg.mpr (cartesianMeshSize_pos hd hab hM).le
  have h1 : sobolevSeminorm (openBox a b) 1 1 le_rfl
        (tensorLagrangeToWkp a b M r hab hM hr
          ((fun ν ↦ f (cartesianNode a b M r ν)) - c)) ≤
      C_inv * (cartesianMeshSize a b M)⁻¹ *
        sobolevSeminorm (openBox a b) 0 1 (Nat.zero_le 1)
          (tensorLagrangeToWkp a b M r hab hM hr
            ((fun ν ↦ f (cartesianNode a b M r ν)) - c)) :=
    hinv a b M hab hM hγ _
  have h2 := sobolevSeminorm_zero_tensorLagrangeInterp_sub_le hab hM hr f c hc
  rw [map_sub] at h1
  calc sobolevSeminorm (openBox a b) 1 1 le_rfl
        (tensorLagrangeToWkp a b M r hab hM hr (fun ν ↦ f (cartesianNode a b M r ν)) -
          tensorLagrangeToWkp a b M r hab hM hr c)
      ≤ C_inv * (cartesianMeshSize a b M)⁻¹ *
          ((refLebesgueConst r) ^ d * (∏ k : Fin d, (b k - a k)) ^ ((1 : ℝ) / 2) * δ) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC_inv.le hh_nn))
    _ = (C_inv * (refLebesgueConst r) ^ d) * (cartesianMeshSize a b M)⁻¹ *
          (∏ k : Fin d, (b k - a k)) ^ ((1 : ℝ) / 2) * δ := by ring

/-- Combined a-priori `H^1` approximation error for discrete nodal vectors `c` approximating
`u ∈ H^{r+1}(Ω)` at nodes (`d < 2 * (r + 1)`):
`|u - v_h[c]|_{H^1(Ω)} ≤ C₁ * h ^ r * |u|_{H^{r+1}(Ω)} + C₂ * h⁻¹ * |Ω|^{1/2} * δ`. -/
theorem exists_tensorLagrange_nodal_approx_h1_const {d r : ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    (hdm : d < 2 * (r + 1)) {γ : ℝ} (hγ1 : 1 ≤ γ) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (a b : Fin d → ℝ) (M : Fin d → ℕ) (hab : ∀ k, a k < b k)
      (hM : ∀ k, 1 ≤ M k),
      HasBoundedAspectRatio (fun _ ↦ 0) (fun k ↦ (b k - a k) / (M k : ℝ)) γ →
      ∀ (u : TauCeti.Wkp volume (openBox a b) 2 (r + 1)) (f : EuclideanSpace ℝ (Fin d) → ℝ),
        ContinuousOn f (closure (openBox a b : Set (EuclideanSpace ℝ (Fin d)))) →
        (TauCeti.Wkp.value (r + 1) u : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (openBox a b : Set _)] f →
        ∀ (c : CartesianNodeIdx M r → ℝ) {δ : ℝ},
          (∀ ν, |c ν - f (cartesianNode a b M r ν)| ≤ δ) →
          sobolevSeminorm (openBox a b) 1 1 le_rfl
              (lowerOrderN (openBox a b) (Nat.le_add_left 1 r) u -
                tensorLagrangeToWkp a b M r hab hM hr c) ≤
            C₁ * (cartesianMeshSize a b M) ^ r *
                sobolevSeminorm (openBox a b) (r + 1) (r + 1) le_rfl u +
              C₂ * (cartesianMeshSize a b M)⁻¹ *
                (∏ k : Fin d, (b k - a k)) ^ ((1 : ℝ) / 2) * δ := by
  obtain ⟨C₁, hC₁, herr⟩ := exists_tensorLagrangeInterp_h1_error_const hd hr hdm hγ1
  obtain ⟨C₂, hC₂, hsub⟩ := exists_tensorLagrangeInterp_sub_h1_const (r := r) hd hr hγ1
  refine ⟨C₁, hC₁, C₂, hC₂, fun a b M hab hM hγ u f hf hu c {δ} hc ↦ ?_⟩
  let I_f := tensorLagrangeToWkp a b M r hab hM hr (fun ν ↦ f (cartesianNode a b M r ν))
  let v_c := tensorLagrangeToWkp a b M r hab hM hr c
  have hsplit : lowerOrderN (openBox a b) (Nat.le_add_left 1 r) u - v_c =
      (lowerOrderN (openBox a b) (Nat.le_add_left 1 r) u - I_f) + (I_f - v_c) := by
    abel
  rw [hsplit]
  exact (sobolevSeminorm_add_le (openBox a b) 1 1 le_rfl _ _).trans
    (add_le_add (herr a b M hab hM hγ u f hf hu) (hsub a b M hab hM hγ f c hc))

end NodalPerturbation

/-! ### 4. Non-Vacuity & Sharpness Witnesses -/

section Witnesses

private lemma norm_ae_ne_zero_openBox_ie {d : ℕ} {a b : Fin d → ℝ} {F : Type*}
    [NormedAddCommGroup F] (f : EuclideanSpace ℝ (Fin d) → F) (hf : Continuous f)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ openBox a b) (hne : f x₀ ≠ 0)
    (hae : f =ᵐ[volume.restrict (openBox a b : Set (EuclideanSpace ℝ (Fin d)))] 0) : False := by
  have hpos :=
    ((openBox a b).isOpen.inter (isOpen_ne.preimage hf)).measure_pos volume ⟨x₀, hx₀, hne⟩
  have hae' : ∀ᵐ x ∂volume.restrict (openBox a b : Set _), f x = 0 := hae
  rw [ae_restrict_iff' (openBox a b).isOpen.measurableSet] at hae'
  exact hpos.ne' (by simpa [ae_iff, not_imp, Set.inter_def] using hae')

private lemma second_diff_coordPoly_unit_eq_zero
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} (hp : p ∈ coordPolySubmodule (fun _ : Fin 2 ↦ 1)) :
    p (WithLp.toLp 2 ![1 / 8, 1 / 4]) - 2 * p (WithLp.toLp 2 ![1 / 4, 1 / 4]) +
      p (WithLp.toLp 2 ![3 / 8, 1 / 4]) = 0 := by
  rw [coordPolySubmodule_def] at hp
  refine Submodule.span_induction ?_ ?_ (fun _ _ _ _ ha hb ↦ ?_) (fun c _ _ ha ↦ ?_) hp
  · rintro _ ⟨α, hα, rfl⟩
    have h0 : α 0 = 0 ∨ α 0 = 1 := by have := hα 0; omega
    rcases h0 with h | h <;> simp [monomialFun_def, Fin.prod_univ_two, h] <;> ring
  · simp
  · simp only [Pi.add_apply]; linarith
  · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * ha

/-- Non-vacuity witness on `(0, 1)^2` with `r = 1`, `M = ![2, 2]`: the quadratic function `x₀^2`
satisfies the `H^1` interpolation error estimate with strictly positive `|u - I_h^1 u|_{H^1}`
and strictly positive `|u|_{H^2}`. -/
theorem exists_interpolationError_unitSquare_witness :
    let a : Fin 2 → ℝ := 0
    let b : Fin 2 → ℝ := 1
    let M : Fin 2 → ℕ := ![2, 2]
    let hab : ∀ k : Fin 2, a k < b k := fun _ ↦ zero_lt_one
    let hM : ∀ k : Fin 2, 1 ≤ M k := fun k ↦ by fin_cases k <;> decide
    let Q := openBox a b
    let q : coordPolySubmodule (fun _ : Fin 2 ↦ 2) :=
      ⟨monomialFun ![2, 0], monomialFun_mem_coordPolySubmodule fun i ↦ by fin_cases i <;> decide⟩
    let u : TauCeti.Wkp volume Q 2 2 := polyToWkp Q (isBounded_openBox a b) 2 q
    let err : TauCeti.Wkp volume Q 2 1 :=
      lowerOrderN Q (Nat.le_add_left 1 1) u -
        tensorLagrangeToWkp a b M 1 hab hM le_rfl (fun ν ↦ q.val (cartesianNode a b M 1 ν))
    ∃ C > 0,
      sobolevSeminorm Q 1 1 le_rfl err ≤
        C * (cartesianMeshSize a b M) ^ 1 * sobolevSeminorm Q 2 2 le_rfl u ∧
      0 < sobolevSeminorm Q 1 1 le_rfl err ∧
      0 < sobolevSeminorm Q 2 2 le_rfl u := by
  intro a b M hab hM Q q u err
  obtain ⟨C, hC, herr⟩ :=
    exists_tensorLagrangeInterp_h1_error_const (d := 2) (r := 1) (by decide) le_rfl (by decide)
      (γ := 1) le_rfl
  have hγ : HasBoundedAspectRatio (fun _ ↦ 0) (fun k ↦ (b k - a k) / (M k : ℝ)) 1 := by
    have hmesh : cartesianMeshSize a b M = 1 / 2 := by
      rw [cartesianMeshSize_def, boxMeshSize_def]; split_ifs with h
      · exact le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by fin_cases k <;> norm_num [a, b, M])
          (le_trans (by norm_num [a, b, M])
            (Finset.le_sup' (fun k : Fin 2 ↦ (b k - a k) / (M k : ℝ) - 0) (Finset.mem_univ 0)))
      · exact absurd ⟨0, Finset.mem_univ _⟩ h
    rw [hasBoundedAspectRatio_iff, ← cartesianMeshSize_def, hmesh]
    exact ⟨zero_lt_one, fun k ↦ by fin_cases k <;> norm_num [a, b, M],
      fun k ↦ by fin_cases k <;> norm_num [a, b, M]⟩
  have hbound := herr a b M hab hM hγ u q.val
    (contDiff_of_mem_coordPolySubmodule q.property).continuous.continuousOn
    (value_polyToWkp_ae Q (isBounded_openBox a b) 2 q)
  have hq_eq : q.val = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 := by
    ext x; simp [q, monomialFun_def, Fin.prod_univ_two]
  have hpos2 : 0 < sobolevSeminorm Q 2 2 le_rfl u := by
    refine lt_of_le_of_ne (sobolevSeminorm_nonneg _ _ _ _ _) (Ne.symm fun h0 ↦ ?_)
    have hcd : ContDiffOn ℝ 2 q.val Q :=
      ((contDiff_of_mem_coordPolySubmodule q.property).of_le (by simp)).contDiffOn
    rw [sobolevSeminorm_of_contDiffOn Q 2 2 le_rfl u hcd
      (value_polyToWkp_ae Q (isBounded_openBox a b) 2 q)] at h0
    have hcont : Continuous (iteratedFDeriv ℝ 2 q.val) :=
      (contDiff_of_mem_coordPolySubmodule q.property).continuous_iteratedFDeriv (m := 2) (by simp)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    have hx₀ : x₀ ∈ Q := mem_openBox_iff.mpr fun _ ↦ by norm_num [x₀, a, b]
    have hfinQ : IsFiniteMeasure (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (volume_openBox_ne_top a b).lt_top⟩
    have hmem2 : MemLp (iteratedFDeriv ℝ 2 q.val) 2 (volume.restrict (Q : Set _)) := by
      obtain ⟨y₀, _, hy₀⟩ := (isBounded_openBox a b).isCompact_closure.exists_isMaxOn
        ⟨x₀, subset_closure hx₀⟩ hcont.norm.continuousOn
      exact MemLp.of_bound hcont.aestronglyMeasurable ‖iteratedFDeriv ℝ 2 q.val y₀‖
        ((ae_restrict_mem Q.isOpen.measurableSet).mono fun x hx ↦ hy₀ (subset_closure hx))
    have hae0 : iteratedFDeriv ℝ 2 q.val =ᵐ[volume.restrict (Q : Set _)] 0 :=
      (eLpNorm_eq_zero_iff (p := 2) (by norm_num)).mp
        ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hmem2.eLpNorm_ne_top)
    have hne : iteratedFDeriv ℝ 2 q.val x₀ ≠ 0 := fun hzero ↦ by
      let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
      let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have h1 : iteratedFDeriv ℝ 2 q.val x₀ (fun _ ↦ e0) = 0 := by rw [hzero]; simp
      have hfd1 : fderiv ℝ q.val = fun x ↦ (2 * x 0) • p0 := by
        ext x w
        have hhas : HasFDerivAt q.val ((2 * x 0) • p0) x := by
          have hc := (hasDerivAt_pow 2 (p0 x)).comp_hasFDerivAt x p0.hasFDerivAt
          have hfn : ((fun t : ℝ ↦ t ^ 2) ∘ p0) = q.val := by ext y; simp [hq_eq, p0]
          rw [hfn] at hc
          simpa [p0] using hc
        rw [hhas.fderiv]
      have hfd2 : HasFDerivAt (fderiv ℝ q.val) (((2 : ℝ) • p0).smulRight p0) x₀ := by
        have hlin : fderiv ℝ q.val =
            fun x : EuclideanSpace ℝ (Fin 2) ↦ (((2 : ℝ) • p0) x) • p0 := by
          rw [hfd1]; ext x w; simp [p0]
        rw [hlin]
        exact ((2 : ℝ) • p0).hasFDerivAt.smul_const p0
      have h2 : iteratedFDeriv ℝ 2 q.val x₀ (fun _ ↦ e0) = 2 := by
        rw [iteratedFDeriv_two_apply, hfd2.fderiv]
        simp [p0, e0]
      linarith
    exact norm_ae_ne_zero_openBox_ie (iteratedFDeriv ℝ 2 q.val) hcont hx₀ hne hae0
  have hpos1 : 0 < sobolevSeminorm Q 1 1 le_rfl err := by
    refine lt_of_le_of_ne (sobolevSeminorm_nonneg _ _ _ _ _) (Ne.symm fun h0 ↦ ?_)
    let α : CartesianCellIdx M := fun k ↦ ⟨0, by dsimp [M]; fin_cases k <;> decide⟩
    let Q₀₀ := meshCell a b M α
    let c := fun ν ↦ q.val (cartesianNode a b M 1 ν)
    let p_cell := cellCoordPoly a b M 1 c α
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ q.val x - p_cell.val x
    have hcell0 : sobolevSeminorm Q₀₀ 1 1 le_rfl
        (TauCeti.Wkp.restrictL (meshCell_le hab α) 1 err) = 0 :=
      le_antisymm ((sobolevSeminorm_restrictL_le (meshCell_le hab α) 1 1 le_rfl err).trans_eq h0)
        (sobolevSeminorm_nonneg _ _ _ _ _)
    have hg_cd_all : ContDiff ℝ (⊤ : ℕ∞) g :=
      (contDiff_of_mem_coordPolySubmodule q.property).sub
          (contDiff_of_mem_coordPolySubmodule p_cell.property)
    have hg_cd : ContDiffOn ℝ 1 g Q₀₀ := (hg_cd_all.of_le (by simp)).contDiffOn
    have hae_g : (TauCeti.Wkp.value 1 (TauCeti.Wkp.restrictL (meshCell_le hab α) 1 err) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Q₀₀ : Set _)] g := by
      have hs : TauCeti.Wkp.value 1 err =
          TauCeti.Wkp.value 2 u -
            TauCeti.Wkp.value 1 (tensorLagrangeToWkp a b M 1 hab hM le_rfl c) := by
        dsimp only [err]
        rw [← TauCeti.Wkp.valueL_apply (mu := volume) (Omega := Q) (p := 2) 1,
          map_sub, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply, value_lowerOrderN]
      have hae_Q : (TauCeti.Wkp.value 1 err : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (Q : Set _)] (fun x ↦ q.val x - tensorLagrangeFun a b M 1 c x) := by
        rw [hs]
        filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value 2 u)
            (TauCeti.Wkp.value 1 (tensorLagrangeToWkp a b M 1 hab hM le_rfl c)),
          value_polyToWkp_ae Q (isBounded_openBox a b) 2 q,
          value_tensorLagrangeToWkp_ae hab hM le_rfl c] with x hx h1 h2
        rw [hx, Pi.sub_apply, h1, h2]
      have hsub_ae := ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (meshCell_le hab α)) hae_Q
      filter_upwards [TauCeti.Wkp.value_restrictL_ae (meshCell_le hab α) 1 err,
        hsub_ae, ae_restrict_mem Q₀₀.isOpen.measurableSet] with x h1 h2 hmem
      rw [h1, h2]
      dsimp only [g]
      rw [cellCoordPoly_eq_tensorLagrangeFun hab hM le_rfl c α hmem]
    rw [sobolevSeminorm_of_contDiffOn Q₀₀ 1 1 le_rfl _ hg_cd hae_g] at hcell0
    have hcont : Continuous (iteratedFDeriv ℝ 1 g) :=
      hg_cd_all.continuous_iteratedFDeriv (m := 1) (by simp)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]
    have hx₀ : x₀ ∈ Q₀₀ := mem_meshCell_iff.mpr fun k ↦ by
      fin_cases k <;>
        norm_num [x₀, cellLower_apply, cellUpper_apply, coarseKnot1D_apply, a, b, M, α]
    have hfinQ₀₀ : IsFiniteMeasure (volume.restrict (Q₀₀ : Set (EuclideanSpace ℝ (Fin 2)))) :=
      ⟨by dsimp only [Q₀₀]; rw [Measure.restrict_apply_univ, meshCell_def]
          exact (volume_openBox_ne_top _ _).lt_top⟩
    have hmem1 : MemLp (iteratedFDeriv ℝ 1 g) 2 (volume.restrict (Q₀₀ : Set _)) := by
      obtain ⟨y₀, _, hy₀⟩ :=
        (meshCell_def a b M α ▸ isBounded_openBox _ _).isCompact_closure.exists_isMaxOn
          ⟨x₀, subset_closure hx₀⟩ hcont.norm.continuousOn
      exact MemLp.of_bound hcont.aestronglyMeasurable ‖iteratedFDeriv ℝ 1 g y₀‖
        ((ae_restrict_mem Q₀₀.isOpen.measurableSet).mono fun x hx ↦ hy₀ (subset_closure hx))
    have hae0 : iteratedFDeriv ℝ 1 g =ᵐ[volume.restrict (Q₀₀ : Set _)] 0 :=
      (eLpNorm_eq_zero_iff (p := 2) (by norm_num)).mp
        ((ENNReal.toReal_eq_zero_iff _).mp hcell0 |>.resolve_right hmem1.eLpNorm_ne_top)
    have hzero_on : ∀ x ∈ Q₀₀, iteratedFDeriv ℝ 1 g x = 0 := fun x hx ↦ by
      by_contra hne
      dsimp only [Q₀₀] at hx hae0
      rw [meshCell_def] at hx hae0
      exact norm_ae_ne_zero_openBox_ie (iteratedFDeriv ℝ 1 g) hcont hx hne hae0
    let φ : ℝ → ℝ := fun t ↦ g (WithLp.toLp 2 ![t, 1 / 4])
    have hderiv_zero : ∀ t ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), HasDerivAt φ 0 t := fun t ht ↦ by
      let pt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 1 / 4]
      have hpt_mem : pt ∈ Q₀₀ := mem_meshCell_iff.mpr fun k ↦ by
        fin_cases k
        · norm_num [pt, cellLower_apply, cellUpper_apply, coarseKnot1D_apply, a, b, M, α]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        · norm_num [pt, cellLower_apply, cellUpper_apply, coarseKnot1D_apply, a, b, M, α]
      have hfd_zero : fderiv ℝ g pt = 0 := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        have h1 : iteratedFDeriv ℝ 1 g pt (fun _ ↦ v) = 0 := by rw [hzero_on pt hpt_mem]; simp
        rwa [iteratedFDeriv_one_apply] at h1
      have hg_at : HasFDerivAt g (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) pt := by
        rw [← hfd_zero]; exact (hg_cd_all.differentiable (by simp) pt).hasFDerivAt
      let v0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
      let w0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1 / 4]
      have hline : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 ![s, (1 / 4 : ℝ)]) v0 t := by
        have hlin : (fun s : ℝ ↦ WithLp.toLp 2 ![s, (1 / 4 : ℝ)]) = fun s ↦ s • v0 + w0 := by
          funext s; ext k; fin_cases k <;> simp [v0, w0]
        rw [hlin]
        simpa [v0] using ((hasDerivAt_id t).smul_const v0).add_const w0
      have htend : Filter.Tendsto (fun s ↦ ‖s - t‖⁻¹ * ‖φ s - φ t‖) (nhds t) (nhds 0) := by
        simpa [φ] using hasFDerivAt_iff_tendsto.mp (hg_at.comp t hline.hasFDerivAt)
      exact hasDerivAt_iff_hasFDerivAt.mpr (hasFDerivAt_iff_tendsto.mpr (by simpa using htend))
    have heq_14 : φ (1 / 4) - φ (1 / 8) = 0 := by
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (1 / 8 : ℝ)) (b := (1 / 4 : ℝ))
        (fun t ht ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at ht
          exact hderiv_zero t ⟨ht.1, ht.2.trans (by norm_num)⟩)
        (intervalIntegrable_const)
      simpa using hi.symm
    have heq_38 : φ (3 / 8) - φ (1 / 8) = 0 := by
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (1 / 8 : ℝ)) (b := (3 / 8 : ℝ))
        (fun t ht ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at ht
          exact hderiv_zero t ht)
        (intervalIntegrable_const)
      simpa using hi.symm
    have hp_diff := second_diff_coordPoly_unit_eq_zero p_cell.property
    have hq_diff : q.val (WithLp.toLp 2 ![1 / 8, 1 / 4]) -
        2 * q.val (WithLp.toLp 2 ![1 / 4, 1 / 4]) +
        q.val (WithLp.toLp 2 ![3 / 8, 1 / 4]) = 1 / 32 := by
      simp only [hq_eq, Matrix.cons_val_zero]; norm_num
    have hφ_diff : φ (1 / 8) - 2 * φ (1 / 4) + φ (3 / 8) = 0 := by linarith
    dsimp [φ, g] at hφ_diff
    linarith
  exact ⟨C, hC, hbound, hpos1, hpos2⟩

/-- Sharpness witness on `(0, 1)^2` with `r = 1`, `M = ![2, 2]`: for the linear function `x₀`,
the `H^2` seminorm vanishes and the `Q_1` Lagrange interpolation error is identically zero. -/
theorem exists_interpolation_vanishes_on_linear_witness :
    let a : Fin 2 → ℝ := 0
    let b : Fin 2 → ℝ := 1
    let M : Fin 2 → ℕ := ![2, 2]
    let hab : ∀ k : Fin 2, a k < b k := fun _ ↦ zero_lt_one
    let hM : ∀ k : Fin 2, 1 ≤ M k := fun k ↦ by fin_cases k <;> decide
    let Q := openBox a b
    let q : coordPolySubmodule (fun _ : Fin 2 ↦ 1) :=
      ⟨monomialFun ![1, 0], monomialFun_mem_coordPolySubmodule fun i ↦ by fin_cases i <;> decide⟩
    let q₂ : coordPolySubmodule (fun _ : Fin 2 ↦ 2) :=
      ⟨q.val, totalDegreePolySubmodule_le_coordPolySubmodule (fun _ ↦ by decide)
        (monomialFun_mem_totalDegreePolySubmodule (d := 1) (α := ![1, 0]) (by decide))⟩
    let u : TauCeti.Wkp volume Q 2 2 := polyToWkp Q (isBounded_openBox a b) 2 q₂
    let err : TauCeti.Wkp volume Q 2 1 :=
      lowerOrderN Q (Nat.le_add_left 1 1) u -
        tensorLagrangeToWkp a b M 1 hab hM le_rfl (fun ν ↦ q.val (cartesianNode a b M 1 ν))
    sobolevSeminorm Q 2 2 le_rfl u = 0 ∧
      err = 0 ∧
      sobolevSeminorm Q 0 1 (Nat.zero_le 1) err = 0 ∧
      sobolevSeminorm Q 1 1 le_rfl err = 0 := by
  intro a b M hab hM Q q q₂ u err
  have hq_eq : q.val = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := by
    ext x; simp [q, monomialFun_def, Fin.prod_univ_two]
  have hu2 : sobolevSeminorm Q 2 2 le_rfl u = 0 := by
    have hcd : ContDiffOn ℝ 2 q.val Q :=
      ((contDiff_of_mem_coordPolySubmodule q.property).of_le (by simp)).contDiffOn
    rw [sobolevSeminorm_of_contDiffOn Q 2 2 le_rfl u hcd
      (value_polyToWkp_ae Q (isBounded_openBox a b) 2 q₂)]
    have hD2 : iteratedFDeriv ℝ 2 q.val = 0 := by
      ext x v
      let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
      have hfd1 : fderiv ℝ q.val = fun _ ↦ p0 := by
        ext y w
        have hq_p0 : q.val = p0 := by ext z; simp [hq_eq, p0]
        rw [hq_p0, p0.fderiv]
      rw [iteratedFDeriv_two_apply, hfd1, fderiv_const_apply]; simp
    simp [lpNorm, hD2]
  have herr0 : err = 0 := by
    have hu1 : lowerOrderN Q (Nat.le_add_left 1 1) u =
        polyToWkp Q (isBounded_openBox a b) 1 q := by
      apply TauCeti.Wkp.ext 1; apply Lp.ext; rw [value_lowerOrderN]
      exact (value_polyToWkp_ae Q (isBounded_openBox a b) 2 q₂).trans
        (value_polyToWkp_ae Q (isBounded_openBox a b) 1 q).symm
    have hI1 : tensorLagrangeToWkp a b M 1 hab hM le_rfl (fun ν ↦ q.val (cartesianNode a b M 1 ν)) =
        polyToWkp Q (isBounded_openBox a b) 1 q :=
      tensorLagrangeToWkp_interp_eq_polyToWkp hab hM le_rfl q
    dsimp [err]
    rw [hu1, hI1, sub_self]
  refine ⟨hu2, herr0, ?_, ?_⟩
  · rw [herr0, sobolevSeminorm_zero]
  · rw [herr0, sobolevSeminorm_zero]

end Witnesses

end FiniteElement

end
