module

public import PaperLib.MeasureTheory.RadialProjection.HeatSemigroup
public import PaperLib.MeasureTheory.RadialProjection.HyperplaneAverage

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Calderón Heat-Window Energy Bounds and the Mattila–Orponen Radial Visibility Theorem

This module proves the Mattila–Orponen radial visibility theorem
(`dimH_radialProj_hausdorffMeasure_zero_le`) under standard Lean axioms by combining Frostman
measure separation (`CompactVisibility`), orthogonal-group hyperplane averaging
(`HyperplaneAverage`), and Euclidean heat-semigroup subordination (`HeatSemigroup`) with a
positive-scale Calderón heat window on `EuclideanSpace ℝ (Fin m)`:

- **Calderón heat window and telescoping identity**: `calderonHeatWindow m ε v` integrates the
  positive heat-kernel density `K_u v / u` over `Ioc (2 * ε ^ 2) (3 * ε ^ 2)`. On the spatial side
  it is everywhere nonnegative, vanishes faster than `ε ^ (m + 2)` off compact sets as `ε → 0⁺`, and
  satisfies a uniform `ε ^ (-m)` lower bound on `{‖v‖ ≤ ε}`; on the scale side, rescaling
  `u = 2 * t` and `u = 3 * t` on `(ε ^ 2, ∞)` expresses measure convolutions with
  `calderonHeatWindow m ε` as `∫_{ε ^ 2}^∞ ((μ * K_t - μ * K_{2 t}) * K_t) dt / t`.
- **Weighted AM–GM domination and asymptotic contradiction**: weighted AM–GM bounds the `ε`-uniform
  maximal dominator integrated against `ν_Q` by the sum of the frequency `charFun` difference
  subordination bound and the physical Riesz `β`-energy subordination identity from
  `HeatSemigroup`. Averaging over `orthogonalHaarProbMeasure (m + 1)` yields a finite global
  dominator, so two applications of Lebesgue's dominated convergence theorem send the double
  expectation to `0` along `ε_k = δ / (k + 1)`, contradicting the uniform positive tube lower bound.

## Main definitions

- `MeasureTheory.calderonHeatWindow`, `MeasureTheory.calderonHeatWindow_def`: positive-scale
  Calderón heat window on `EuclideanSpace ℝ (Fin m)`.

## Main results

- `MeasureTheory.dimH_radialProj_hausdorffMeasure_zero_le`: unconditional standard-Lean-axiom proof
  of the Mattila–Orponen Hausdorff dimension bound on `{y | μH[d - 1] (radialProjSet y E) = 0}` for
  every Borel set `E ⊆ EuclideanSpace ℝ (Fin d)` with `ENNReal.ofReal (d - 1) < dimH E`.

## Implementation notes

Mattila and Orponen (2016, Section 2) pass to distributional limits of projected measures via
smooth Littlewood–Paley frequency cutoffs and Sobolev duality. Replacing frequency cutoffs by the
manifestly positive Calderón heat window `∫_{2 ε^2}^{3 ε^2} K_u du / u` keeps every spatial
quantity nonnegative and smooth while reproducing the exact fractional Sobolev pairing via heat
semigroup telescoping and `HeatSemigroup`.

## References

- P. Mattila and T. Orponen, *Hausdorff dimension, intersections of projections and exceptional
  plane sections*, Proc. Amer. Math. Soc. 144(8) (2016), 3419–3430, Section 2 & Theorem 1.1.
* Paige Bright, Ben Lund, Thang Pham, *On a radial projection conjecture and pinned directions
  in finite spaces*, arXiv:2311.05127 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Calderón heat window, telescoping dominator, and weighted AM–GM bound -/

/-- The positive-scale Calderón heat window
`∫ u in Ioc (2 * ε ^ 2) (3 * ε ^ 2), euclideanHeatKernel m u v / u` on
`EuclideanSpace ℝ (Fin m)`. -/
def calderonHeatWindow (m : ℕ) (ε : ℝ) (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ u in Ioc (2 * ε ^ 2) (3 * ε ^ 2), euclideanHeatKernel m u v / u

/-- Explicit integral formula for `MeasureTheory.calderonHeatWindow`. -/
lemma calderonHeatWindow_def (m : ℕ) (ε : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    calderonHeatWindow m ε v =
      ∫ u in Ioc (2 * ε ^ 2) (3 * ε ^ 2), euclideanHeatKernel m u v / u := by
  unfold calderonHeatWindow
  rfl

private lemma calderonHeatWindow_nonneg (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin m)) :
    0 ≤ calderonHeatWindow m ε v := by
  rw [calderonHeatWindow_def]
  refine setIntegral_nonneg measurableSet_Ioc fun u hu ↦ ?_
  have hu_pos : 0 < u := (by positivity : 0 < 2 * ε ^ 2).trans hu.1
  exact div_nonneg (euclideanHeatKernel_nonneg m hu_pos v) hu_pos.le

private lemma calderonHeatWindow_neg (m : ℕ) (ε : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    calderonHeatWindow m ε (-v) = calderonHeatWindow m ε v := by
  simp only [calderonHeatWindow_def, euclideanHeatKernel_neg]

private lemma measurable_calderonHeatWindow (m : ℕ) (ε : ℝ) :
    Measurable (calderonHeatWindow m ε) := by
  have hm : Measurable fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
      euclideanHeatKernel m p.2 p.1 / p.2 :=
    ((measurable_euclideanHeatKernel_uncurry m).comp
      (measurable_snd.prodMk measurable_fst)).div measurable_snd
  exact (hm.stronglyMeasurable.integral_prod_right').measurable

private lemma neg_div_two_nonpos (m : ℕ) : -(m : ℝ) / 2 ≤ 0 := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

private lemma calderonHeatWindow_le_all (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin m)) :
    calderonHeatWindow m ε v ≤ (1 / 2 : ℝ) * (8 * Real.pi * ε ^ 2) ^ (-(m : ℝ) / 2) := by
  let C : ℝ := (8 * Real.pi * ε ^ 2) ^ (-(m : ℝ) / 2) / (2 * ε ^ 2)
  have hpt : ∀ u ∈ Ioc (2 * ε ^ 2) (3 * ε ^ 2),
      euclideanHeatKernel m u v / u ≤ C := fun u hu ↦ by
    have hu_pos : 0 < u := (by positivity : 0 < 2 * ε ^ 2).trans hu.1
    have h1 : euclideanHeatKernel m u v ≤ (8 * Real.pi * ε ^ 2) ^ (-(m : ℝ) / 2) :=
      (euclideanHeatKernel_le m hu_pos v).trans
        (Real.rpow_le_rpow_of_nonpos (by positivity)
          (by nlinarith [hu.1, Real.pi_pos]) (neg_div_two_nonpos m))
    exact (div_le_div_of_nonneg_right h1 hu_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hu.1.le)
  rw [calderonHeatWindow_def]
  have hle_int : (∫ u in Ioc (2 * ε ^ 2) (3 * ε ^ 2), euclideanHeatKernel m u v / u) ≤
      ∫ _ in Ioc (2 * ε ^ 2) (3 * ε ^ 2), C := by
    by_cases hi : IntegrableOn (fun u ↦ euclideanHeatKernel m u v / u)
        (Ioc (2 * ε ^ 2) (3 * ε ^ 2))
    · exact setIntegral_mono_on hi (integrableOn_const (hs := by simp)) measurableSet_Ioc hpt
    · rw [integral_undef hi]
      exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity
  refine hle_int.trans_eq ?_
  rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by nlinarith : 0 ≤ 3 * ε ^ 2 - 2 * ε ^ 2)]
  dsimp [C]
  have hε_ne : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
  field_simp
  ring

private lemma calderonHeatWindow_le_of_norm_ge (m : ℕ) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ)
    {v : EuclideanSpace ℝ (Fin m)} (hv : ρ ≤ ‖v‖) :
    calderonHeatWindow m ε v ≤
      (1 / 2 : ℝ) * (8 * Real.pi * ε ^ 2) ^ (-(m : ℝ) / 2) *
        Real.exp (-ρ ^ 2 / (12 * ε ^ 2)) := by
  let C : ℝ := (8 * Real.pi * ε ^ 2) ^ (-(m : ℝ) / 2) *
    Real.exp (-ρ ^ 2 / (12 * ε ^ 2)) / (2 * ε ^ 2)
  have hpt : ∀ u ∈ Ioc (2 * ε ^ 2) (3 * ε ^ 2),
      euclideanHeatKernel m u v / u ≤ C := fun u hu ↦ by
    have hu_pos : 0 < u := (by positivity : 0 < 2 * ε ^ 2).trans hu.1
    have hpref : (4 * Real.pi * u) ^ (-(m : ℝ) / 2) ≤
        (8 * Real.pi * ε ^ 2) ^ (-(m : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (by nlinarith [hu.1, Real.pi_pos]) (neg_div_two_nonpos m)
    have hexp : Real.exp (-‖v‖ ^ 2 / (4 * u)) ≤ Real.exp (-ρ ^ 2 / (12 * ε ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hv_sq : ρ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ hρ.le hv 2
      have h4u : 4 * u ≤ 12 * ε ^ 2 := by linarith [hu.2]
      have hdiv : ρ ^ 2 / (12 * ε ^ 2) ≤ ‖v‖ ^ 2 / (4 * u) :=
        (div_le_div_of_nonneg_left (sq_nonneg ρ) (by positivity) h4u).trans
          (div_le_div_of_nonneg_right hv_sq (by positivity))
      rw [neg_div, neg_div]
      linarith
    have hnum : euclideanHeatKernel m u v ≤
        (8 * Real.pi * ε ^ 2) ^ (-(m : ℝ) / 2) * Real.exp (-ρ ^ 2 / (12 * ε ^ 2)) := by
      rw [euclideanHeatKernel_def]
      exact mul_le_mul hpref hexp (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)
    calc euclideanHeatKernel m u v / u
        ≤ ((8 * Real.pi * ε ^ 2) ^ (-(m : ℝ) / 2) * Real.exp (-ρ ^ 2 / (12 * ε ^ 2))) / u :=
          div_le_div_of_nonneg_right hnum hu_pos.le
      _ ≤ C := div_le_div_of_nonneg_left (by positivity) (by positivity) hu.1.le
  rw [calderonHeatWindow_def]
  have hle_int : (∫ u in Ioc (2 * ε ^ 2) (3 * ε ^ 2), euclideanHeatKernel m u v / u) ≤
      ∫ _ in Ioc (2 * ε ^ 2) (3 * ε ^ 2), C := by
    by_cases hi : IntegrableOn (fun u ↦ euclideanHeatKernel m u v / u)
        (Ioc (2 * ε ^ 2) (3 * ε ^ 2))
    · exact setIntegral_mono_on hi (integrableOn_const (hs := by simp)) measurableSet_Ioc hpt
    · rw [integral_undef hi]
      exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity
  refine hle_int.trans_eq ?_
  rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (by nlinarith : 0 ≤ 3 * ε ^ 2 - 2 * ε ^ 2)]
  dsimp [C]
  have hε_ne : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
  field_simp
  ring

private lemma le_calderonHeatWindow_of_norm_le (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    {v : EuclideanSpace ℝ (Fin m)} (hv : ‖v‖ ≤ ε) :
    ((1 / 3 : ℝ) * (12 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-1 / 8)) * ε ^ (-(m : ℝ)) ≤
      calderonHeatWindow m ε v := by
  let c₀ : ℝ := (12 * Real.pi * ε ^ 2) ^ (-(m : ℝ) / 2) * Real.exp (-1 / 8) / (3 * ε ^ 2)
  have hpt : ∀ u ∈ Ioc (2 * ε ^ 2) (3 * ε ^ 2),
      c₀ ≤ euclideanHeatKernel m u v / u := fun u hu ↦ by
    have hu_pos : 0 < u := (by positivity : 0 < 2 * ε ^ 2).trans hu.1
    have hpref : (12 * Real.pi * ε ^ 2) ^ (-(m : ℝ) / 2) ≤
        (4 * Real.pi * u) ^ (-(m : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (by nlinarith [hu.2, Real.pi_pos]) (neg_div_two_nonpos m)
    have hexp : Real.exp (-1 / 8) ≤ Real.exp (-‖v‖ ^ 2 / (4 * u)) := by
      refine Real.exp_le_exp.mpr ?_
      have hv_sq : ‖v‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
      have h8 : 8 * ε ^ 2 ≤ 4 * u := by linarith [hu.1]
      have hdiv : ‖v‖ ^ 2 / (4 * u) ≤ 1 / 8 := by
        calc ‖v‖ ^ 2 / (4 * u) ≤ ε ^ 2 / (4 * u) :=
              div_le_div_of_nonneg_right hv_sq (by positivity)
          _ ≤ ε ^ 2 / (8 * ε ^ 2) :=
              div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) h8
          _ = 1 / 8 := by
              have hε_ne : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
              field_simp
      rw [neg_div, neg_div]
      linarith
    have hnum : (12 * Real.pi * ε ^ 2) ^ (-(m : ℝ) / 2) * Real.exp (-1 / 8) ≤
        euclideanHeatKernel m u v := by
      rw [euclideanHeatKernel_def]
      exact mul_le_mul hpref hexp (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)
    calc c₀ ≤ euclideanHeatKernel m u v / (3 * ε ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ euclideanHeatKernel m u v / u :=
          div_le_div_of_nonneg_left (euclideanHeatKernel_nonneg m hu_pos v) hu_pos hu.2
  let C_hi : ℝ := (8 * Real.pi * ε ^ 2) ^ (-(m : ℝ) / 2) / (2 * ε ^ 2)
  have hint : IntegrableOn (fun u ↦ euclideanHeatKernel m u v / u)
      (Ioc (2 * ε ^ 2) (3 * ε ^ 2)) := by
    have hm_u : Measurable fun u : ℝ ↦ euclideanHeatKernel m u v / u :=
      ((measurable_euclideanHeatKernel_uncurry m).comp
        (measurable_id.prodMk measurable_const)).div measurable_id
    refine (integrableOn_const (C := C_hi) (hs := by simp)).mono'
      hm_u.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_pos : 0 < u := (by positivity : 0 < 2 * ε ^ 2).trans hu.1
    simp only [Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg (euclideanHeatKernel_nonneg m hu_pos v) hu_pos.le)]
    have h1 : euclideanHeatKernel m u v ≤ (8 * Real.pi * ε ^ 2) ^ (-(m : ℝ) / 2) :=
      (euclideanHeatKernel_le m hu_pos v).trans
        (Real.rpow_le_rpow_of_nonpos (by positivity)
          (by nlinarith [hu.1, Real.pi_pos]) (neg_div_two_nonpos m))
    exact (div_le_div_of_nonneg_right h1 hu_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hu.1.le)
  rw [calderonHeatWindow_def]
  calc ((1 / 3 : ℝ) * (12 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-1 / 8)) * ε ^ (-(m : ℝ))
      = volume.real (Ioc (2 * ε ^ 2) (3 * ε ^ 2)) * c₀ := by
        rw [Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by nlinarith : 0 ≤ 3 * ε ^ 2 - 2 * ε ^ 2)]
        dsimp [c₀]
        have h12 : (12 * Real.pi * ε ^ 2) ^ (-(m : ℝ) / 2) =
            (12 * Real.pi) ^ (-(m : ℝ) / 2) * ε ^ (-(m : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (sq_nonneg ε), ← Real.rpow_natCast ε 2,
            ← Real.rpow_mul hε.le]
          congr 2; push_cast; ring
        rw [h12]
        have hε_ne : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
        field_simp
        ring
    _ = ∫ _ in Ioc (2 * ε ^ 2) (3 * ε ^ 2), c₀ := (setIntegral_const c₀).symm
    _ ≤ ∫ u in Ioc (2 * ε ^ 2) (3 * ε ^ 2), euclideanHeatKernel m u v / u :=
        setIntegral_mono_on (integrableOn_const (hs := by simp)) hint measurableSet_Ioc hpt

private def calderonConv (m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m))) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin m), calderonHeatWindow m ε (w - x) ∂μ

private lemma measurable_calderonConv (m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m)))
    [IsFiniteMeasure μ] (ε : ℝ) :
    Measurable (calderonConv m μ ε) := by
  have hm : Measurable fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      calderonHeatWindow m ε (p.1 - p.2) :=
    (measurable_calderonHeatWindow m ε).comp (measurable_fst.sub measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right').measurable

private lemma integrableOn_heatConv_div_Ioi {m : ℕ} (hm : 1 ≤ m)
    (μ : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0 < a) (w : EuclideanSpace ℝ (Fin m)) :
    IntegrableOn (fun u : ℝ ↦ euclideanHeatConv m μ u w / u) (Ioi a) := by
  have hlt : -(m : ℝ) / 2 - 1 < -1 := by
    have hm_r : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hdom : IntegrableOn (fun u : ℝ ↦
      (μ.real univ * (4 * Real.pi) ^ (-(m : ℝ) / 2)) * u ^ (-(m : ℝ) / 2 - 1)) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt hlt ha).const_mul _
  have hm_fn : Measurable fun u : ℝ ↦ euclideanHeatConv m μ u w / u :=
    ((measurable_euclideanHeatConv_uncurry m μ).comp
      (measurable_id.prodMk measurable_const)).div measurable_id
  refine hdom.mono' hm_fn.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : a < u)
  have hu_pos : 0 < u := ha.trans hu
  simp only [Real.norm_eq_abs, abs_of_nonneg
    (div_nonneg (euclideanHeatConv_nonneg m μ hu_pos w) hu_pos.le)]
  calc euclideanHeatConv m μ u w / u
      ≤ (μ.real univ * (4 * Real.pi * u) ^ (-(m : ℝ) / 2)) / u :=
        div_le_div_of_nonneg_right (euclideanHeatConv_le m μ hu_pos w) hu_pos.le
    _ = (μ.real univ * (4 * Real.pi) ^ (-(m : ℝ) / 2)) * u ^ (-(m : ℝ) / 2 - 1) := by
        rw [Real.mul_rpow (by positivity) hu_pos.le, ← mul_assoc, mul_div_assoc]
        congr 1
        rw [div_eq_mul_inv, ← Real.rpow_neg_one u, ← Real.rpow_add hu_pos, ← sub_eq_add_neg]

private lemma calderonConv_eq_setIntegral_Ioi {m : ℕ} (hm : 1 ≤ m)
    (μ : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) (w : EuclideanSpace ℝ (Fin m)) :
    calderonConv m μ ε w =
      ∫ t in Ioi (ε ^ 2),
        (euclideanHeatConv m μ (2 * t) w - euclideanHeatConv m μ (3 * t) w) / t := by
  have hlt_exp : -(m : ℝ) / 2 - 1 < -1 := by
    have hm_r : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  let S : Set ℝ := Ioc (2 * ε ^ 2) (3 * ε ^ 2)
  have hS_fin : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let H : EuclideanSpace ℝ (Fin m) → ℝ → ℝ := fun x u ↦ euclideanHeatKernel m u (w - x) / u
  have hH_meas : Measurable (Function.uncurry H) :=
    ((measurable_euclideanHeatKernel_uncurry m).comp
      (measurable_snd.prodMk (measurable_const.sub measurable_fst))).div measurable_snd
  let C_hi : ℝ := (8 * Real.pi * ε ^ 2) ^ (-(m : ℝ) / 2) / (2 * ε ^ 2)
  have hH_int : Integrable (Function.uncurry H) (μ.prod (volume.restrict S)) := by
    refine (integrable_const C_hi).mono' hH_meas.aestronglyMeasurable ?_
    have hprod_ae : ∀ᵐ p : EuclideanSpace ℝ (Fin m) × ℝ ∂(μ.prod (volume.restrict S)),
        p.2 ∈ S := by
      rw [ae_iff]
      have heq_set : {p : EuclideanSpace ℝ (Fin m) × ℝ | ¬ p.2 ∈ S} = univ ×ˢ Sᶜ := by
        ext p; simp
      rw [heq_set, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc.compl,
        compl_inter_self, measure_empty, mul_zero]
    filter_upwards [hprod_ae] with p hp
    have hu_pos : 0 < p.2 := (by positivity : 0 < 2 * ε ^ 2).trans hp.1
    dsimp [Function.uncurry, H]
    simp only [abs_of_nonneg
      (div_nonneg (euclideanHeatKernel_nonneg m hu_pos _) hu_pos.le)]
    have h1 : euclideanHeatKernel m p.2 (w - p.1) ≤ (8 * Real.pi * ε ^ 2) ^ (-(m : ℝ) / 2) :=
      (euclideanHeatKernel_le m hu_pos _).trans
        (Real.rpow_le_rpow_of_nonpos (by positivity)
          (by nlinarith [hp.1, Real.pi_pos]) (neg_div_two_nonpos m))
    exact (div_le_div_of_nonneg_right h1 hu_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hp.1.le)
  have hswap : calderonConv m μ ε w = ∫ u in S, euclideanHeatConv m μ u w / u := by
    unfold calderonConv calderonHeatWindow
    calc (∫ x, (∫ u in S, H x u) ∂μ)
        = ∫ u in S, ∫ x, H x u ∂μ := integral_integral_swap hH_int
      _ = ∫ u in S, euclideanHeatConv m μ u w / u := by
          refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
          dsimp only [H]
          rw [euclideanHeatConv_def]
          exact integral_div u _
  rw [hswap]
  have hi2 := integrableOn_heatConv_div_Ioi hm μ (a := 2 * ε ^ 2) (by positivity) w
  have hi3 := integrableOn_heatConv_div_Ioi hm μ (a := 3 * ε ^ 2) (by positivity) w
  have hiS : IntegrableOn (fun u ↦ euclideanHeatConv m μ u w / u) S :=
    hi2.mono_set fun u hu ↦ hu.1
  have hunion : Ioi (2 * ε ^ 2) = S ∪ Ioi (3 * ε ^ 2) :=
    (Ioc_union_Ioi_eq_Ioi (by nlinarith : 2 * ε ^ 2 ≤ 3 * ε ^ 2)).symm
  have hadd_split : (∫ u in Ioi (2 * ε ^ 2), euclideanHeatConv m μ u w / u) =
      (∫ u in S, euclideanHeatConv m μ u w / u) +
        ∫ u in Ioi (3 * ε ^ 2), euclideanHeatConv m μ u w / u := by
    rw [hunion]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hiS hi3
  have hdiff_split : (∫ u in S, euclideanHeatConv m μ u w / u) =
      (∫ u in Ioi (2 * ε ^ 2), euclideanHeatConv m μ u w / u) -
        ∫ u in Ioi (3 * ε ^ 2), euclideanHeatConv m μ u w / u := by linarith
  have hscale : ∀ (c : ℝ), 0 < c →
      (∫ u in Ioi (c * ε ^ 2), euclideanHeatConv m μ u w / u) =
        ∫ t in Ioi (ε ^ 2), euclideanHeatConv m μ (c * t) w / t := fun c hc ↦ by
    have himg : (c * ·) '' Ioi (ε ^ 2) = Ioi (c * ε ^ 2) := by
      ext y
      simp only [mem_image, mem_Ioi]
      refine ⟨fun ⟨t, ht, hty⟩ ↦ hty ▸ mul_lt_mul_of_pos_left ht hc, fun hy ↦ ?_⟩
      exact ⟨y / c, (lt_div_iff₀' hc).mpr hy, mul_div_cancel₀ y hc.ne'⟩
    have hderiv : ∀ t ∈ Ioi (ε ^ 2), HasDerivWithinAt (c * ·) c (Ioi (ε ^ 2)) t := fun t _ ↦ by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt
    have hinj : InjOn (c * ·) (Ioi (ε ^ 2)) := (mul_right_injective₀ hc.ne').injOn
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [abs_of_pos hc, smul_eq_mul]
    have hc_ne := hc.ne'
    field_simp
  have ht_scaled : ∀ (c : ℝ), 0 < c →
      IntegrableOn (fun t : ℝ ↦ euclideanHeatConv m μ (c * t) w / t) (Ioi (ε ^ 2)) :=
    fun c hc ↦ by
      have hdom := (integrableOn_Ioi_rpow_of_lt hlt_exp (sq_pos_of_pos hε)).const_mul
        (μ.real univ * (4 * Real.pi * c) ^ (-(m : ℝ) / 2))
      have hm_t : Measurable fun t : ℝ ↦ euclideanHeatConv m μ (c * t) w / t :=
        ((measurable_euclideanHeatConv_uncurry m μ).comp
          ((measurable_const.mul measurable_id).prodMk measurable_const)).div measurable_id
      refine hdom.mono' hm_t.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : ε ^ 2 < t)
      have ht_pos : 0 < t := (sq_pos_of_pos hε).trans ht
      have hct_pos : 0 < c * t := mul_pos hc ht_pos
      simp only [Real.norm_eq_abs, abs_of_nonneg
        (div_nonneg (euclideanHeatConv_nonneg m μ hct_pos w) ht_pos.le)]
      calc euclideanHeatConv m μ (c * t) w / t
          ≤ (μ.real univ * (4 * Real.pi * (c * t)) ^ (-(m : ℝ) / 2)) / t :=
            div_le_div_of_nonneg_right (euclideanHeatConv_le m μ hct_pos w) ht_pos.le
        _ = (μ.real univ * (4 * Real.pi * c) ^ (-(m : ℝ) / 2)) * t ^ (-(m : ℝ) / 2 - 1) := by
            rw [show 4 * Real.pi * (c * t) = (4 * Real.pi * c) * t by ring,
              Real.mul_rpow (by positivity) ht_pos.le, ← mul_assoc, mul_div_assoc]
            congr 1
            rw [div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add ht_pos,
              ← sub_eq_add_neg]
  rw [hdiff_split, hscale 2 zero_lt_two, hscale 3 (by positivity),
    ← integral_sub (ht_scaled 2 zero_lt_two) (ht_scaled 3 (by positivity))]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  exact (sub_div _ _ _).symm

private def calderonDom (m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m)))
    (w : EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ),
    ∫⁻ z : EuclideanSpace ℝ (Fin m),
      ENNReal.ofReal (|euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z| *
        euclideanHeatKernel m t (w - z) / t)

private lemma measurable_calderonDom (m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin m)))
    [IsFiniteMeasure μ] :
    Measurable (calderonDom m μ) := by
  have hm_joint : Measurable fun q :
      (EuclideanSpace ℝ (Fin m) × ℝ) × EuclideanSpace ℝ (Fin m) ↦
      ENNReal.ofReal (|euclideanHeatConv m μ q.1.2 q.2 -
        euclideanHeatConv m μ (2 * q.1.2) q.2| *
        euclideanHeatKernel m q.1.2 (q.1.1 - q.2) / q.1.2) := by
    have h1 : Measurable fun q :
        (EuclideanSpace ℝ (Fin m) × ℝ) × EuclideanSpace ℝ (Fin m) ↦
        euclideanHeatConv m μ q.1.2 q.2 :=
      (measurable_euclideanHeatConv_uncurry m μ).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable fun q :
        (EuclideanSpace ℝ (Fin m) × ℝ) × EuclideanSpace ℝ (Fin m) ↦
        euclideanHeatConv m μ (2 * q.1.2) q.2 :=
      (measurable_euclideanHeatConv_uncurry m μ).comp
        ((measurable_const.mul (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
    have h3 : Measurable fun q :
        (EuclideanSpace ℝ (Fin m) × ℝ) × EuclideanSpace ℝ (Fin m) ↦
        euclideanHeatKernel m q.1.2 (q.1.1 - q.2) :=
      (measurable_euclideanHeatKernel_uncurry m).comp
        ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_fst).sub measurable_snd))
    exact ENNReal.measurable_ofReal.comp
      ((((continuous_abs.measurable.comp (h1.sub h2))).mul h3).div
        (measurable_snd.comp measurable_fst))
  exact Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' hm_joint)

private lemma ofReal_calderonConv_le_calderonDom {m : ℕ} (hm : 1 ≤ m)
    (μ : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) (w : EuclideanSpace ℝ (Fin m)) :
    ENNReal.ofReal (calderonConv m μ ε w) ≤ calderonDom m μ w := by
  rw [calderonConv_eq_setIntegral_Ioi hm μ hε w]
  calc ENNReal.ofReal
        (∫ t in Ioi (ε ^ 2),
          (euclideanHeatConv m μ (2 * t) w - euclideanHeatConv m μ (3 * t) w) / t)
      ≤ ‖∫ t in Ioi (ε ^ 2),
          (euclideanHeatConv m μ (2 * t) w - euclideanHeatConv m μ (3 * t) w) / t‖ₑ := by
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ t in Ioi (ε ^ 2),
          ‖(euclideanHeatConv m μ (2 * t) w - euclideanHeatConv m μ (3 * t) w) / t‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ t in Ioi (ε ^ 2),
          ∫⁻ z : EuclideanSpace ℝ (Fin m),
            ENNReal.ofReal (|euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z| *
              euclideanHeatKernel m t (w - z) / t) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : ε ^ 2 < t) ↦ ?_
        have ht_pos : 0 < t := (sq_pos_of_pos hε).trans ht
        have ht2_pos : 0 < 2 * t := by positivity
        have hi1 := integrable_euclideanHeatConv_mul_kernel m μ ht_pos ht_pos w
        have hi2 := integrable_euclideanHeatConv_mul_kernel m μ ht2_pos ht_pos w
        have h2t : euclideanHeatConv m μ (2 * t) w =
            ∫ z, euclideanHeatConv m μ t z * euclideanHeatKernel m t (w - z) := by
          simpa only [two_mul] using
            (integral_euclideanHeatConv_mul_kernel_eq m μ ht_pos ht_pos w).symm
        have h3t : euclideanHeatConv m μ (3 * t) w =
            ∫ z, euclideanHeatConv m μ (2 * t) z * euclideanHeatKernel m t (w - z) := by
          rw [show (3 : ℝ) * t = 2 * t + t by ring]
          exact (integral_euclideanHeatConv_mul_kernel_eq m μ ht2_pos ht_pos w).symm
        have hsub_eq : (euclideanHeatConv m μ (2 * t) w - euclideanHeatConv m μ (3 * t) w) / t =
            ∫ z : EuclideanSpace ℝ (Fin m),
              (euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z) *
                euclideanHeatKernel m t (w - z) / t := by
          rw [h2t, h3t, ← integral_sub hi1 hi2, ← integral_div]
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [sub_mul]
        rw [hsub_eq]
        refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z ↦ ?_)
        rw [← ofReal_norm, Real.norm_eq_abs, abs_div, abs_mul,
          abs_of_pos (euclideanHeatKernel_pos m ht_pos _), abs_of_pos ht_pos]
    _ ≤ calderonDom m μ w :=
        lintegral_mono_set (Ioi_subset_Ioi (sq_nonneg ε))

private lemma lintegral_calderonDom_le (m : ℕ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ_pos : 0 < (m : ℝ) - 2 * α) :
    let β : ℝ := (m : ℝ) - 2 * α
    (∫⁻ w : EuclideanSpace ℝ (Fin m), calderonDom m μ w ∂ν) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * (2 * Real.pi) ^ (-(m : ℝ)) * (1 + α⁻¹)) *
          (∫⁻ η : EuclideanSpace ℝ (Fin m), ‖charFun μ η‖ₑ ^ 2 * ‖η‖ₑ ^ (2 * α)) +
        ENNReal.ofReal ((1 / 2 : ℝ) * (8 * Real.pi) ^ (-(m : ℝ) / 2) *
            (8 : ℝ) ^ (β / 2) * Real.Gamma (β / 2)) *
          rieszEnergy β ν := by
  intro β
  let G : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m) → ℝ≥0∞ :=
    fun w t z ↦ ENNReal.ofReal (|euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z| *
      euclideanHeatKernel m t (w - z) / t)
  have hmG_all : Measurable fun q :
      EuclideanSpace ℝ (Fin m) × (ℝ × EuclideanSpace ℝ (Fin m)) ↦ G q.1 q.2.1 q.2.2 := by
    have h1 : Measurable fun q :
        EuclideanSpace ℝ (Fin m) × (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        euclideanHeatConv m μ q.2.1 q.2.2 :=
      (measurable_euclideanHeatConv_uncurry m μ).comp measurable_snd
    have h2 : Measurable fun q :
        EuclideanSpace ℝ (Fin m) × (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        euclideanHeatConv m μ (2 * q.2.1) q.2.2 :=
      (measurable_euclideanHeatConv_uncurry m μ).comp
        ((measurable_const.mul (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))
    have h3 : Measurable fun q :
        EuclideanSpace ℝ (Fin m) × (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        euclideanHeatKernel m q.2.1 (q.1 - q.2.2) :=
      (measurable_euclideanHeatKernel_uncurry m).comp
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.sub (measurable_snd.comp measurable_snd)))
    exact ENNReal.measurable_ofReal.comp
      ((((continuous_abs.measurable.comp (h1.sub h2))).mul h3).div
        (measurable_fst.comp measurable_snd))
  have hm_outer : Measurable (Function.uncurry fun w t ↦ ∫⁻ z, G w t z) := by
    have hm_shuf : Measurable fun q :
        (EuclideanSpace ℝ (Fin m) × ℝ) × EuclideanSpace ℝ (Fin m) ↦ G q.1.1 q.1.2 q.2 :=
      hmG_all.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact Measurable.lintegral_prod_right' hm_shuf
  have htonelli : (∫⁻ w : EuclideanSpace ℝ (Fin m), calderonDom m μ w ∂ν) =
      ∫⁻ t in Ioi (0 : ℝ),
        ∫⁻ z : EuclideanSpace ℝ (Fin m),
          ENNReal.ofReal (|euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z| *
            euclideanHeatConv m ν t z / t) := by
    unfold calderonDom
    change (∫⁻ w, (∫⁻ t in Ioi (0 : ℝ), ∫⁻ z, G w t z) ∂ν) = _
    rw [lintegral_lintegral_swap hm_outer.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hm_t : Measurable (Function.uncurry fun w z ↦ G w t z) :=
      hmG_all.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    rw [lintegral_lintegral_swap hm_t.aemeasurable]
    refine lintegral_congr fun z ↦ ?_
    have hint_w : Integrable (fun w : EuclideanSpace ℝ (Fin m) ↦
        euclideanHeatKernel m t (z - w)) ν := by
      refine (integrable_const ((4 * Real.pi * t) ^ (-(m : ℝ) / 2))).mono'
        ((continuous_euclideanHeatKernel m t).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun w ↦ ?_)
      simp only [Real.norm_eq_abs, abs_of_nonneg (euclideanHeatKernel_nonneg m ht _)]
      exact euclideanHeatKernel_le m ht _
    have hnn_w : 0 ≤ᵐ[ν] fun w : EuclideanSpace ℝ (Fin m) ↦
        euclideanHeatKernel m t (z - w) :=
      Eventually.of_forall fun _ ↦ euclideanHeatKernel_nonneg m ht _
    have hc_nn : 0 ≤ |euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z| / t :=
      div_nonneg (abs_nonneg _) ht.le
    calc (∫⁻ w : EuclideanSpace ℝ (Fin m), G w t z ∂ν)
        = ∫⁻ w : EuclideanSpace ℝ (Fin m),
            ENNReal.ofReal
              (|euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z| / t) *
              ENNReal.ofReal (euclideanHeatKernel m t (z - w)) ∂ν := by
          refine lintegral_congr fun w ↦ ?_
          dsimp [G]
          rw [euclideanHeatKernel_sub_comm m t w z, mul_div_right_comm,
            ENNReal.ofReal_mul hc_nn]
      _ = ENNReal.ofReal (|euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z| / t) *
            ∫⁻ w : EuclideanSpace ℝ (Fin m),
              ENNReal.ofReal (euclideanHeatKernel m t (z - w)) ∂ν :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (|euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z| *
            euclideanHeatConv m ν t z / t) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_w hnn_w,
            ← euclideanHeatConv_def m ν t z, ← ENNReal.ofReal_mul hc_nn, div_mul_eq_mul_div]
  rw [htonelli]
  have hamgm : ∀ t ∈ Ioi (0 : ℝ),
      (∫⁻ z : EuclideanSpace ℝ (Fin m),
          ENNReal.ofReal (|euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z| *
            euclideanHeatConv m ν t z / t)) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (-α - 1)) *
            (∫⁻ z : EuclideanSpace ℝ (Fin m),
              ENNReal.ofReal
                ((euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z) ^ 2)) +
          ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (α - 1)) *
            ∫⁻ z : EuclideanSpace ℝ (Fin m), ENNReal.ofReal ((euclideanHeatConv m ν t z) ^ 2) :=
    fun t (ht : 0 < t) ↦ by
      have hm1 : Measurable fun z : EuclideanSpace ℝ (Fin m) ↦
          ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (-α - 1)) *
            ENNReal.ofReal
              ((euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z) ^ 2) :=
        measurable_const.mul
          (ENNReal.measurable_ofReal.comp
            (((measurable_euclideanHeatConv m μ t).sub
              (measurable_euclideanHeatConv m μ (2 * t))).pow_const 2))
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hm1]
      refine lintegral_mono fun z ↦ ?_
      set A : ℝ := |euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z|
      set B : ℝ := euclideanHeatConv m ν t z
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hx : 0 ≤ (t ^ (-α / 2) * A - t ^ (α / 2) * B) ^ 2 := sq_nonneg _
      have hprod : (t ^ (-α / 2) * A) * (t ^ (α / 2) * B) = A * B := by
        calc (t ^ (-α / 2) * A) * (t ^ (α / 2) * B)
            = (t ^ (-α / 2) * t ^ (α / 2)) * (A * B) := by ring
          _ = A * B := by
              rw [← Real.rpow_add ht]
              have : -α / 2 + α / 2 = 0 := by ring
              rw [this, Real.rpow_zero, one_mul]
      have hx_sq1 : (t ^ (-α / 2) * A) ^ 2 = t ^ (-α) * A ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (t ^ (-α / 2)) 2, ← Real.rpow_mul ht.le]
        congr 2; push_cast; ring
      have hx_sq2 : (t ^ (α / 2) * B) ^ 2 = t ^ α * B ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (t ^ (α / 2)) 2, ← Real.rpow_mul ht.le]
        congr 2; push_cast; ring
      have hab_le : A * B ≤ (1 / 2 : ℝ) * t ^ (-α) * A ^ 2 + (1 / 2 : ℝ) * t ^ α * B ^ 2 := by
        have hexpand : (t ^ (-α / 2) * A - t ^ (α / 2) * B) ^ 2 =
            t ^ (-α) * A ^ 2 - 2 * (A * B) + t ^ α * B ^ 2 := by
          calc (t ^ (-α / 2) * A - t ^ (α / 2) * B) ^ 2
              = (t ^ (-α / 2) * A) ^ 2 - 2 * ((t ^ (-α / 2) * A) * (t ^ (α / 2) * B)) +
                  (t ^ (α / 2) * B) ^ 2 := by ring
            _ = t ^ (-α) * A ^ 2 - 2 * (A * B) + t ^ α * B ^ 2 := by
                rw [hx_sq1, hx_sq2, hprod]
        linarith
      have hdiv := div_le_div_of_nonneg_right hab_le ht.le
      have ht1 : t ^ (-α) / t = t ^ (-α - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add ht, ← sub_eq_add_neg]
      have ht2 : t ^ α / t = t ^ (α - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add ht, ← sub_eq_add_neg]
      have hrhs : ((1 / 2 : ℝ) * t ^ (-α) * A ^ 2 + (1 / 2 : ℝ) * t ^ α * B ^ 2) / t =
          (1 / 2 : ℝ) * t ^ (-α - 1) *
              (euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z) ^ 2 +
            (1 / 2 : ℝ) * t ^ (α - 1) * B ^ 2 := by
        have hAsq : A ^ 2 = (euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z) ^ 2 :=
          sq_abs _
        rw [add_div, mul_div_right_comm ((1 / 2 : ℝ) * t ^ (-α)),
          mul_div_assoc (1 / 2 : ℝ) (t ^ (-α)), ht1, hAsq,
          mul_div_right_comm ((1 / 2 : ℝ) * t ^ α),
          mul_div_assoc (1 / 2 : ℝ) (t ^ α), ht2]
      exact hdiv.trans_eq hrhs
  have hm_term1 : Measurable fun t : ℝ ↦
      ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (-α - 1)) *
        ∫⁻ z : EuclideanSpace ℝ (Fin m),
          ENNReal.ofReal ((euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z) ^ 2) := by
    have hm_int : Measurable fun t : ℝ ↦
        ∫⁻ z : EuclideanSpace ℝ (Fin m),
          ENNReal.ofReal
            ((euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z) ^ 2) := by
      have hm_p : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
          ENNReal.ofReal
            ((euclideanHeatConv m μ p.1 p.2 - euclideanHeatConv m μ (2 * p.1) p.2) ^ 2) := by
        have h1 := measurable_euclideanHeatConv_uncurry m μ
        have h2 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
            euclideanHeatConv m μ (2 * p.1) p.2 :=
          (measurable_euclideanHeatConv_uncurry m μ).comp
            ((measurable_const.mul measurable_fst).prodMk measurable_snd)
        exact ENNReal.measurable_ofReal.comp ((h1.sub h2).pow_const 2)
      exact Measurable.lintegral_prod_right' hm_p
    exact (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (measurable_id.pow_const _))).mul hm_int
  calc (∫⁻ t in Ioi (0 : ℝ),
        ∫⁻ z : EuclideanSpace ℝ (Fin m),
          ENNReal.ofReal (|euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z| *
            euclideanHeatConv m ν t z / t))
      ≤ ∫⁻ t in Ioi (0 : ℝ),
          (ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (-α - 1)) *
              (∫⁻ z : EuclideanSpace ℝ (Fin m),
                ENNReal.ofReal
                  ((euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z) ^ 2)) +
            ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (α - 1)) *
              ∫⁻ z : EuclideanSpace ℝ (Fin m),
                ENNReal.ofReal ((euclideanHeatConv m ν t z) ^ 2)) :=
        setLIntegral_mono' measurableSet_Ioi hamgm
    _ = (∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (-α - 1)) *
            ∫⁻ z : EuclideanSpace ℝ (Fin m),
              ENNReal.ofReal
                ((euclideanHeatConv m μ t z - euclideanHeatConv m μ (2 * t) z) ^ 2)) +
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal ((1 / 2 : ℝ) * t ^ (α - 1)) *
            ∫⁻ z : EuclideanSpace ℝ (Fin m), ENNReal.ofReal ((euclideanHeatConv m ν t z) ^ 2) :=
        lintegral_add_left hm_term1 _
    _ ≤ _ := add_le_add
        (lintegral_euclideanHeatConv_diff_sq_subordination_le m μ hα0 hα1)
        (lintegral_euclideanHeatConv_sq_subordination_eq ν hβ_pos).le

/-! ### 2. Pointwise convergence off compact shadows and tube lower bound -/

private lemma tendsto_calderonConv_zero_of_notMem (m : ℕ)
    {K_Q : Set (EuclideanSpace ℝ (Fin m))} (hKQ : IsCompact K_Q)
    (μ_Q : Measure (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure μ_Q]
    (hsupp : μ_Q K_Qᶜ = 0) {δ : ℝ} (hδ : 0 < δ)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∉ K_Q) :
    Tendsto (fun k : ℕ ↦ ENNReal.ofReal (calderonConv m μ_Q (δ / ((k : ℝ) + 1)) w))
      atTop (𝓝 0) := by
  obtain ⟨ρ, hρ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hKQ.isClosed.isOpen_compl w hw
  have hdist : ∀ x ∈ K_Q, ρ ≤ ‖w - x‖ := fun x hxK ↦ by
    by_contra hlt
    push Not at hlt
    have hmem_ball : x ∈ Metric.ball w ρ := by
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
      exact hlt
    exact hball_sub hmem_ball hxK
  let ε : ℕ → ℝ := fun k ↦ δ / ((k : ℝ) + 1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  let B : ℕ → ℝ := fun k ↦
    μ_Q.real univ * ((1 / 2 : ℝ) * (8 * Real.pi) ^ (-(m : ℝ) / 2) *
      ((12 * ((m : ℝ) + 1)) / ρ ^ 2) ^ (m + 1)) * (ε k) ^ (m + 2)
  have hbound : ∀ k : ℕ, calderonConv m μ_Q (ε k) w ≤ B k := fun k ↦ by
    let M_k : ℝ := (1 / 2 : ℝ) * (8 * Real.pi * (ε k) ^ 2) ^ (-(m : ℝ) / 2) *
      Real.exp (-ρ ^ 2 / (12 * (ε k) ^ 2))
    have hae_le : ∀ᵐ x ∂μ_Q, calderonHeatWindow m (ε k) (w - x) ≤ M_k := by
      have hae_K : ∀ᵐ x ∂μ_Q, x ∈ K_Q := by
        rw [ae_iff]
        exact hsupp
      filter_upwards [hae_K] with x hxK
      exact calderonHeatWindow_le_of_norm_ge m (hε_pos k) hρ_pos (hdist x hxK)
    have hint_k : Integrable (fun x ↦ calderonHeatWindow m (ε k) (w - x)) μ_Q := by
      refine (integrable_const ((1 / 2 : ℝ) *
          (8 * Real.pi * (ε k) ^ 2) ^ (-(m : ℝ) / 2))).mono'
        ((measurable_calderonHeatWindow m (ε k)).comp
          (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      simp only [Real.norm_eq_abs, abs_of_nonneg (calderonHeatWindow_nonneg m (hε_pos k) _)]
      exact calderonHeatWindow_le_all m (hε_pos k) _
    have hconv_le : calderonConv m μ_Q (ε k) w ≤ μ_Q.real univ * M_k := by
      calc calderonConv m μ_Q (ε k) w
          ≤ ∫ _, M_k ∂μ_Q := integral_mono_ae hint_k (integrable_const M_k) hae_le
        _ = μ_Q.real univ * M_k := integral_const M_k
    refine hconv_le.trans ?_
    set X : ℝ := ρ ^ 2 / (12 * (ε k) ^ 2)
    have hX_pos : 0 < X := by dsimp [X]; positivity
    have hexp_ge : (X / ((m : ℝ) + 1)) ^ (m + 1) ≤ Real.exp X := by
      have h1 : X / ((m : ℝ) + 1) ≤ Real.exp (X / ((m : ℝ) + 1)) := by
        linarith [Real.add_one_le_exp (X / ((m : ℝ) + 1))]
      calc (X / ((m : ℝ) + 1)) ^ (m + 1)
          ≤ (Real.exp (X / ((m : ℝ) + 1))) ^ (m + 1) :=
            pow_le_pow_left₀ (by positivity) h1 (m + 1)
        _ = Real.exp (((m + 1 : ℕ) : ℝ) * (X / ((m : ℝ) + 1))) := (Real.exp_natCast_mul _ _).symm
        _ = Real.exp X := by
            congr 1; push_cast
            exact mul_div_cancel₀ X (by positivity)
    have hexp_neg_le : Real.exp (-X) ≤
        ((12 * ((m : ℝ) + 1)) / ρ ^ 2) ^ (m + 1) * (ε k) ^ (2 * m + 2) := by
      rw [Real.exp_neg]
      have hinv := inv_anti₀ (by positivity) hexp_ge
      refine hinv.trans_eq ?_
      have hrat : (X / ((m : ℝ) + 1))⁻¹ =
          ((12 * ((m : ℝ) + 1)) / ρ ^ 2) * (ε k) ^ 2 := by
        dsimp [X]
        have hρ_ne : ρ ^ 2 ≠ 0 := (sq_pos_of_pos hρ_pos).ne'
        have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
        have hε_ne : (ε k) ^ 2 ≠ 0 := (sq_pos_of_pos (hε_pos k)).ne'
        field_simp
      rw [← inv_pow, hrat, mul_pow, ← pow_mul, show 2 * (m + 1) = 2 * m + 2 by omega]
    have h8pi : (8 * Real.pi * (ε k) ^ 2) ^ (-(m : ℝ) / 2) =
        (8 * Real.pi) ^ (-(m : ℝ) / 2) * (ε k) ^ (-(m : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast (ε k) 2,
        ← Real.rpow_mul (hε_pos k).le]
      congr 2; push_cast; ring
    have hpow_comb : (ε k) ^ (-(m : ℝ)) * (ε k) ^ (2 * m + 2) = (ε k) ^ (m + 2) := by
      rw [← Real.rpow_natCast (ε k) (2 * m + 2), ← Real.rpow_natCast (ε k) (m + 2),
        ← Real.rpow_add (hε_pos k)]
      congr 1; push_cast; ring
    dsimp [M_k, B]
    have hneg_X : -ρ ^ 2 / (12 * (ε k) ^ 2) = -X := by dsimp [X]; ring
    rw [hneg_X, h8pi]
    calc μ_Q.real univ * ((1 / 2 : ℝ) *
          ((8 * Real.pi) ^ (-(m : ℝ) / 2) * (ε k) ^ (-(m : ℝ))) * Real.exp (-X))
        ≤ μ_Q.real univ * ((1 / 2 : ℝ) *
            ((8 * Real.pi) ^ (-(m : ℝ) / 2) * (ε k) ^ (-(m : ℝ))) *
            (((12 * ((m : ℝ) + 1)) / ρ ^ 2) ^ (m + 1) * (ε k) ^ (2 * m + 2))) := by
          gcongr
      _ = μ_Q.real univ * ((1 / 2 : ℝ) * (8 * Real.pi) ^ (-(m : ℝ) / 2) *
            ((12 * ((m : ℝ) + 1)) / ρ ^ 2) ^ (m + 1)) *
            ((ε k) ^ (-(m : ℝ)) * (ε k) ^ (2 * m + 2)) := by ring
      _ = μ_Q.real univ * ((1 / 2 : ℝ) * (8 * Real.pi) ^ (-(m : ℝ) / 2) *
            ((12 * ((m : ℝ) + 1)) / ρ ^ 2) ^ (m + 1)) * (ε k) ^ (m + 2) := by
          rw [hpow_comb]
  have hB_tendsto : Tendsto (fun k ↦ ENNReal.ofReal (B k)) atTop (𝓝 0) := by
    have h1 : Tendsto B atTop (𝓝 0) := by
      dsimp [B]
      simpa using (hε_tendsto.pow (m + 2)).const_mul
        (μ_Q.real univ * ((1 / 2 : ℝ) * (8 * Real.pi) ^ (-(m : ℝ) / 2) *
          ((12 * ((m : ℝ) + 1)) / ρ ^ 2) ^ (m + 1)))
    rw [← ENNReal.ofReal_zero]
    exact ((ENNReal.continuous_ofReal.tendsto 0).comp h1).congr fun _ ↦ rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_tendsto
    (fun _ ↦ zero_le) (fun k ↦ ENNReal.ofReal_le_ofReal (hbound k))

private lemma le_lintegral_calderonConv_of_separated {m : ℕ} (hm : 1 ≤ m)
    {K₁ F₁ : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hK₁ : IsCompact K₁) (hF₁ : IsCompact F₁)
    {δ R₀ : ℝ} (hδ : 0 < δ) (hδR : 2 * δ ≤ R₀)
    {μ₁ ν₁ : Measure (EuclideanSpace ℝ (Fin (m + 1)))}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁]
    (hsep : ∀ x ∈ K₁, ∀ y ∈ F₁, 2 * δ ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ R₀) :
    ∃ c₀ : ℝ≥0∞, 0 < c₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ δ →
      c₀ * μ₁ K₁ * ν₁ F₁ ≤
        ∫⁻ Q, ∫⁻ w,
          ENNReal.ofReal (calderonConv m (μ₁.map (orthHyperplaneProj m Q)) ε w)
            ∂(ν₁.map (orthHyperplaneProj m Q))
          ∂orthogonalHaarProbMeasure (m + 1) := by
  have hR₀ : 0 < R₀ := by linarith
  obtain ⟨c_tube, hc_tube_pos, htube⟩ := le_measure_orthHyperplaneProj_norm_le hm hR₀
  let c_win : ℝ := (1 / 3 : ℝ) * (12 * Real.pi) ^ (-(m : ℝ) / 2) * Real.exp (-1 / 8)
  have hc_win_pos : 0 < c_win := by dsimp [c_win]; positivity
  let c₀ : ℝ≥0∞ := ENNReal.ofReal (c_win * c_tube)
  refine ⟨c₀, ENNReal.ofReal_pos.mpr (mul_pos hc_win_pos hc_tube_pos), fun {ε} hε hεδ ↦ ?_⟩
  let μH := orthogonalHaarProbMeasure (m + 1)
  have hProj_meas : Measurable fun q :
      Matrix.orthogonalGroup (Fin (m + 1)) ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
      orthHyperplaneProj m q.1 q.2 :=
    (continuous_orthHyperplaneProj_uncurry m).measurable
  have hrew_Q : ∀ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      (∫⁻ w, ENNReal.ofReal (calderonConv m (μ₁.map (orthHyperplaneProj m Q)) ε w)
          ∂(ν₁.map (orthHyperplaneProj m Q))) =
        ∫⁻ p : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)),
          ENNReal.ofReal (calderonHeatWindow m ε (orthHyperplaneProj m Q (p.1 - p.2)))
          ∂(μ₁.prod ν₁) := fun Q ↦ by
    let P := orthHyperplaneProj m Q
    have hP_meas : Measurable P := P.continuous.measurable
    have hconv_w : ∀ w : EuclideanSpace ℝ (Fin m),
        ENNReal.ofReal (calderonConv m (μ₁.map P) ε w) =
          ∫⁻ x, ENNReal.ofReal (calderonHeatWindow m ε (w - P x)) ∂μ₁ := fun w ↦ by
      have hm_w : StronglyMeasurable (fun u ↦ calderonHeatWindow m ε (w - u)) :=
        ((measurable_calderonHeatWindow m ε).comp
          (continuous_const.sub continuous_id).measurable).stronglyMeasurable
      have hint_x : Integrable (fun x ↦ calderonHeatWindow m ε (w - P x)) μ₁ := by
        refine (integrable_const ((1 / 2 : ℝ) * (8 * Real.pi * ε ^ 2) ^ (-(m : ℝ) / 2))).mono'
          (hm_w.measurable.comp hP_meas).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        simp only [Real.norm_eq_abs, abs_of_nonneg (calderonHeatWindow_nonneg m hε _)]
        exact calderonHeatWindow_le_all m hε _
      have hnn_x : 0 ≤ᵐ[μ₁] fun x ↦ calderonHeatWindow m ε (w - P x) :=
        Eventually.of_forall fun _ ↦ calderonHeatWindow_nonneg m hε _
      unfold calderonConv
      rw [integral_map_of_stronglyMeasurable hP_meas hm_w,
        ofReal_integral_eq_lintegral_ofReal hint_x hnn_x]
    have hm_outer : Measurable fun w : EuclideanSpace ℝ (Fin m) ↦
        ENNReal.ofReal (calderonConv m (μ₁.map P) ε w) :=
      ENNReal.measurable_ofReal.comp (measurable_calderonConv m (μ₁.map P) ε)
    rw [lintegral_map hm_outer hP_meas]
    simp_rw [hconv_w]
    have hm_xy_p : Measurable fun p :
        EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)) ↦
        ENNReal.ofReal (calderonHeatWindow m ε (P p.2 - P p.1)) :=
      ENNReal.measurable_ofReal.comp ((measurable_calderonHeatWindow m ε).comp
        ((hP_meas.comp measurable_snd).sub (hP_meas.comp measurable_fst)))
    have hm_yx : Measurable (Function.uncurry fun y x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        ENNReal.ofReal (calderonHeatWindow m ε (P y - P x))) :=
      ENNReal.measurable_ofReal.comp ((measurable_calderonHeatWindow m ε).comp
        ((hP_meas.comp measurable_fst).sub (hP_meas.comp measurable_snd)))
    rw [lintegral_lintegral_swap hm_yx.aemeasurable, ← lintegral_prod _ hm_xy_p.aemeasurable]
    refine lintegral_congr fun p ↦ ?_
    have hneg_eq : P p.2 - P p.1 = -(P (p.1 - p.2)) := by rw [map_sub, neg_sub]
    rw [hneg_eq, calderonHeatWindow_neg]
  simp_rw [hrew_Q]
  have hm_Qxy : Measurable (Function.uncurry fun (Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
      (p : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) ↦
      ENNReal.ofReal (calderonHeatWindow m ε (orthHyperplaneProj m Q (p.1 - p.2)))) := by
    have hm_sub : Measurable fun q :
        Matrix.orthogonalGroup (Fin (m + 1)) ℝ ×
          (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) ↦
        orthHyperplaneProj m q.1 (q.2.1 - q.2.2) :=
      hProj_meas.comp (measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)))
    exact ENNReal.measurable_ofReal.comp ((measurable_calderonHeatWindow m ε).comp hm_sub)
  rw [lintegral_lintegral_swap hm_Qxy.aemeasurable]
  have hp_bound : ∀ p ∈ K₁ ×ˢ F₁,
      c₀ ≤ ∫⁻ Q, ENNReal.ofReal (calderonHeatWindow m ε (orthHyperplaneProj m Q (p.1 - p.2)))
        ∂μH := fun p hp ↦ by
    obtain ⟨hz_lo, hz_hi⟩ := hsep p.1 hp.1 p.2 hp.2
    have hεz : ε ≤ ‖p.1 - p.2‖ := by linarith
    let T : Set (Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :=
      {Q | ‖orthHyperplaneProj m Q (p.1 - p.2)‖ ≤ ε}
    have hT_meas : MeasurableSet T :=
      measurableSet_le
        (continuous_norm.measurable.comp (hProj_meas.comp (measurable_id.prodMk measurable_const)))
        measurable_const
    calc c₀
        = ENNReal.ofReal (c_win * ε ^ (-(m : ℝ))) * ENNReal.ofReal (c_tube * ε ^ m) := by
          have hpow1 : ε ^ (-(m : ℝ)) * ε ^ m = 1 := by
            rw [← Real.rpow_natCast ε m, ← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
          have hmul_eq : c_win * c_tube = (c_win * ε ^ (-(m : ℝ))) * (c_tube * ε ^ m) := by
            rw [mul_mul_mul_comm, hpow1, mul_one]
          dsimp [c₀]
          rw [hmul_eq, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (c_win * ε ^ (-(m : ℝ))) * μH T :=
          mul_le_mul_right (htube (p.1 - p.2) ε hε hεz hz_hi) _
      _ = ∫⁻ _ in T, ENNReal.ofReal (c_win * ε ^ (-(m : ℝ))) ∂μH :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ Q in T,
            ENNReal.ofReal (calderonHeatWindow m ε (orthHyperplaneProj m Q (p.1 - p.2))) ∂μH :=
          setLIntegral_mono' hT_meas fun Q hQ ↦
            ENNReal.ofReal_le_ofReal (le_calderonHeatWindow_of_norm_le m hε hQ)
      _ ≤ ∫⁻ Q, ENNReal.ofReal (calderonHeatWindow m ε (orthHyperplaneProj m Q (p.1 - p.2))) ∂μH :=
          setLIntegral_le_lintegral _ _
  calc c₀ * μ₁ K₁ * ν₁ F₁
      = c₀ * (μ₁.prod ν₁) (K₁ ×ˢ F₁) := by rw [Measure.prod_prod, mul_assoc]
    _ = ∫⁻ _ in K₁ ×ˢ F₁, c₀ ∂(μ₁.prod ν₁) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ p in K₁ ×ˢ F₁,
          (∫⁻ Q, ENNReal.ofReal (calderonHeatWindow m ε (orthHyperplaneProj m Q (p.1 - p.2))) ∂μH)
          ∂(μ₁.prod ν₁) :=
        setLIntegral_mono' (hK₁.measurableSet.prod hF₁.measurableSet) hp_bound
    _ ≤ ∫⁻ p,
          (∫⁻ Q, ENNReal.ofReal (calderonHeatWindow m ε (orthHyperplaneProj m Q (p.1 - p.2))) ∂μH)
          ∂(μ₁.prod ν₁) :=
        setLIntegral_le_lintegral _ _

/-! ### 3. Proof of the Mattila–Orponen radial visibility theorem -/

private lemma hausdorffMeasure_pos_of_lt_dimH {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} {s : ℝ} (hs : 0 ≤ s)
    (hlt : ENNReal.ofReal s < dimH E) :
    0 < μH[s] E := by
  let s₀ : ℝ≥0 := NNReal.mk s hs
  have hs₀_lt : (s₀ : ℝ≥0∞) < dimH E := by
    simpa [s₀, ENNReal.ofReal_eq_coe_nnreal hs] using hlt
  have htop : μH[(s₀ : ℝ)] E = ⊤ := hausdorffMeasure_of_lt_dimH hs₀_lt
  change 0 < μH[(s₀ : ℝ)] E
  rw [htop]
  exact ENNReal.zero_lt_top

private lemma dimH_radialProj_hausdorffMeasure_zero_le_succ {m : ℕ} (hm : 1 ≤ m)
    {E : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hBorel : MeasurableSet E)
    (hdim : ENNReal.ofReal (m : ℝ) < dimH E) :
    dimH {y : EuclideanSpace ℝ (Fin (m + 1)) |
        μH[(m : ℝ)] (EuclideanSpace.radialProjSet y E) = 0} ≤
      ENNReal.ofReal (2 * (m : ℝ) - (dimH E).toReal) := by
  let A : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {y | μH[(m : ℝ)] (EuclideanSpace.radialProjSet y E) = 0}
  change dimH A ≤ ENNReal.ofReal (2 * (m : ℝ) - (dimH E).toReal)
  by_contra! hlt_A
  let αE : ℝ := (dimH E).toReal
  let βA : ℝ := (dimH A).toReal
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hE_fin : dimH E ≠ ⊤ := (dimH_euclidean_lt_top E).ne
  have hA_fin : dimH A ≠ ⊤ := (dimH_euclidean_lt_top A).ne
  have hαE_le : αE ≤ (m : ℝ) + 1 := by
    have hle := ENNReal.toReal_mono (ENNReal.natCast_ne_top (m + 1)) (dimH_euclidean_le E)
    rw [ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one] at hle
    exact hle
  have hm_lt_αE : (m : ℝ) < αE :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg m)).mp
      ((ENNReal.ofReal_toReal hE_fin).symm ▸ hdim)
  have hbound_nn : 0 ≤ 2 * (m : ℝ) - αE := by linarith
  have hβA_gt : 2 * (m : ℝ) - αE < βA :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hbound_nn).mp
      ((ENNReal.ofReal_toReal hA_fin).symm ▸ hlt_A)
  let L : ℝ := max (m : ℝ) (2 * (m : ℝ) - βA)
  have hm_le_L : (m : ℝ) ≤ L := le_max_left _ _
  have h2m_le_L : 2 * (m : ℝ) - βA ≤ L := le_max_right _ _
  have hL_lt_αE : L < αE := max_lt hm_lt_αE (by linarith)
  let s' : ℝ := (L + αE) / 2
  let s : ℝ := (s' + αE) / 2
  have hs'_def : s' = (L + αE) / 2 := rfl
  have hs_def : s = (s' + αE) / 2 := rfl
  have hm_lt_s' : (m : ℝ) < s' := by linarith
  have hs'_lt_s : s' < s := by linarith
  have hs_lt_αE : s < αE := by linarith
  have hs'_lt_m1 : s' < (m : ℝ) + 1 := by linarith
  let α : ℝ := (s' - (m : ℝ)) / 2
  let β : ℝ := (m : ℝ) - 2 * α
  have hα_def : α = (s' - (m : ℝ)) / 2 := rfl
  have hβ_def : β = (m : ℝ) - 2 * α := rfl
  have hα_pos : 0 < α := by linarith
  have hα_half : α < 1 / 2 := by linarith
  have hβ_eq : β = 2 * (m : ℝ) - s' := by linarith
  have hβ_pos : 0 < β := by linarith
  have hβ_lt_m : β < (m : ℝ) := by linarith
  have hβ_lt_βA : β < βA := by linarith
  let t : ℝ := (β + βA) / 2
  have ht_def : t = (β + βA) / 2 := rfl
  have hβ_lt_t : β < t := by linarith
  have ht_lt_βA : t < βA := by linarith
  -- Extract compact `K ⊆ E` and `s`-Frostman measure `μ`
  have hs_nn : 0 ≤ s := by linarith
  have hs_dim : ENNReal.ofReal s < dimH E := by
    calc ENNReal.ofReal s < ENNReal.ofReal αE :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hs_lt_αE
      _ = dimH E := ENNReal.ofReal_toReal hE_fin
  obtain ⟨K, hK_comp, hKE, hK_Hpos⟩ :=
    exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet hs_nn hBorel.analyticSet
      (hausdorffMeasure_pos_of_lt_dimH hs_nn hs_dim)
  obtain ⟨μ, Cμ, hμ_fin, hμ_supp, hμK_pos, hμ_frost⟩ :=
    exists_frostmanMeasure_of_isCompact hs_nn hK_comp hK_Hpos
  -- Enclose `A` in the Borel invisibility locus `AK` of `K`
  let AK : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {y | (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
      (EuclideanSpace.radialProjSet y K) = 0}
  have hA_sub_AK : A ⊆ AK := fun y hyA ↦ by
    have hK_zero : μH[(m : ℝ)] (EuclideanSpace.radialProjSet y K) = 0 :=
      nonpos_iff_eq_zero.mp
        ((measure_mono (EuclideanSpace.radialProjSet_mono hKE)).trans hyA.le)
    exact toSphere_eq_zero_of_hausdorffMeasure_eq_zero hK_zero
  have hAK_meas : MeasurableSet AK :=
    measurableSet_radialProj_toSphere_eq_zero_of_isCompact hK_comp
  have ht_nn : 0 ≤ t := by linarith
  have ht_dim : ENNReal.ofReal t < dimH AK := by
    calc ENNReal.ofReal t < ENNReal.ofReal βA :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr ht_lt_βA
      _ = dimH A := ENNReal.ofReal_toReal hA_fin
      _ ≤ dimH AK := dimH_mono hA_sub_AK
  obtain ⟨F, hF_comp, hFAK, hF_Hpos⟩ :=
    exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet ht_nn hAK_meas.analyticSet
      (hausdorffMeasure_pos_of_lt_dimH ht_nn ht_dim)
  obtain ⟨ν, Cν, hν_fin, hν_supp, hνF_pos, hν_frost⟩ :=
    exists_frostmanMeasure_of_isCompact ht_nn hF_comp hF_Hpos
  -- Separate into `K₁ ⊆ K` and `F₁ ⊆ F` with `2 * δ ≤ ‖x - y‖ ≤ R₀`
  have hs_pos : 0 < s := by linarith
  obtain ⟨K₁, F₁, δ, R₀, hK₁_comp, hK₁K, hF₁_comp, hF₁F, hδ_pos, hδR,
      hμ₁_pos, hν₁_pos, hμ₁_frost, hν₁_frost, hsep⟩ :=
    exists_separated_frostman_measures (μ := μ) (ν := ν) hs_pos hK_comp hF_comp
      hμK_pos hνF_pos hμ_frost hν_frost
  let μ₁ := μ.restrict K₁
  let ν₁ := ν.restrict F₁
  have hμ₁_supp : μ₁ K₁ᶜ = 0 := by
    rw [Measure.restrict_apply hK₁_comp.measurableSet.compl, compl_inter_self, measure_empty]
  have hν₁_supp : ν₁ F₁ᶜ = 0 := by
    rw [Measure.restrict_apply hF₁_comp.measurableSet.compl, compl_inter_self, measure_empty]
  have hdisj : Disjoint K₁ F₁ := Set.disjoint_left.mpr fun x hxK₁ hxF₁ ↦ by
    have h2δ := (hsep x hxK₁ x hxF₁).1
    rw [sub_self, norm_zero] at h2δ
    linarith
  have hvis_F₁ : ∀ y ∈ F₁,
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
        (EuclideanSpace.radialProjSet y K₁) = 0 := fun y hyF₁ ↦ by
    have hyAK : y ∈ AK := hFAK (hF₁F hyF₁)
    exact measure_mono_null (EuclideanSpace.radialProjSet_mono hK₁K) hyAK
  have hE_μ₁ : rieszEnergy s' μ₁ < ⊤ :=
    hμ₁_frost.rieszEnergy_lt_top (by linarith) hs'_lt_s
  have hE_ν₁ : rieszEnergy β ν₁ < ⊤ :=
    hν₁_frost.rieszEnergy_lt_top hβ_pos.le hβ_lt_t
  -- Integrate maximal dominator over `Q ∈ O(m + 1)`
  let μH := orthogonalHaarProbMeasure (m + 1)
  have hProj_meas : Measurable fun q :
      Matrix.orthogonalGroup (Fin (m + 1)) ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦
      orthHyperplaneProj m q.1 q.2 :=
    (continuous_orthHyperplaneProj_uncurry m).measurable
  have hEmbed_meas : Measurable fun q :
      Matrix.orthogonalGroup (Fin (m + 1)) ℝ × EuclideanSpace ℝ (Fin m) ↦
      orthHyperplaneEmbed m q.1 q.2 :=
    (continuous_orthHyperplaneEmbed_uncurry m).measurable
  let G_dom : Matrix.orthogonalGroup (Fin (m + 1)) ℝ → ℝ≥0∞ := fun Q ↦
    ∫⁻ w, calderonDom m (μ₁.map (orthHyperplaneProj m Q)) w
      ∂(ν₁.map (orthHyperplaneProj m Q))
  have hG_meas : Measurable G_dom := by
    have hG_eq : G_dom = fun Q ↦
        ∫⁻ y : EuclideanSpace ℝ (Fin (m + 1)),
          calderonDom m (μ₁.map (orthHyperplaneProj m Q)) (orthHyperplaneProj m Q y) ∂ν₁ := by
      ext Q
      exact lintegral_map (measurable_calderonDom m _)
        (orthHyperplaneProj m Q).continuous.measurable
    rw [hG_eq]
    have hm_hc : Measurable fun q :
        Matrix.orthogonalGroup (Fin (m + 1)) ℝ × (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        euclideanHeatConv m (μ₁.map (orthHyperplaneProj m q.1)) q.2.1 q.2.2 := by
      have heq_hc : (fun q :
            Matrix.orthogonalGroup (Fin (m + 1)) ℝ × (ℝ × EuclideanSpace ℝ (Fin m)) ↦
            euclideanHeatConv m (μ₁.map (orthHyperplaneProj m q.1)) q.2.1 q.2.2) =
          fun q ↦ ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
            euclideanHeatKernel m q.2.1 (q.2.2 - orthHyperplaneProj m q.1 x) ∂μ₁ := by
        ext q
        rw [euclideanHeatConv_def]
        exact integral_map_of_stronglyMeasurable
          (orthHyperplaneProj m q.1).continuous.measurable
          ((continuous_euclideanHeatKernel m q.2.1).comp
            (continuous_const.sub continuous_id)).stronglyMeasurable
      rw [heq_hc]
      have hm_kern : Measurable fun r :
          (Matrix.orthogonalGroup (Fin (m + 1)) ℝ × (ℝ × EuclideanSpace ℝ (Fin m))) ×
            EuclideanSpace ℝ (Fin (m + 1)) ↦
          euclideanHeatKernel m r.1.2.1 (r.1.2.2 - orthHyperplaneProj m r.1.1 r.2) :=
        (measurable_euclideanHeatKernel_uncurry m).comp
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
            ((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub
              (hProj_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
      exact (hm_kern.stronglyMeasurable.integral_prod_right').measurable
    let R4 := ((Matrix.orthogonalGroup (Fin (m + 1)) ℝ × EuclideanSpace ℝ (Fin (m + 1))) × ℝ) ×
      EuclideanSpace ℝ (Fin m)
    have hm_4 : Measurable fun r : R4 ↦
        ENNReal.ofReal (|euclideanHeatConv m (μ₁.map (orthHyperplaneProj m r.1.1.1)) r.1.2 r.2 -
          euclideanHeatConv m (μ₁.map (orthHyperplaneProj m r.1.1.1)) (2 * r.1.2) r.2| *
          euclideanHeatKernel m r.1.2 (orthHyperplaneProj m r.1.1.1 r.1.1.2 - r.2) / r.1.2) := by
      have h_t1 : Measurable fun r : R4 ↦
          euclideanHeatConv m (μ₁.map (orthHyperplaneProj m r.1.1.1)) r.1.2 r.2 :=
        hm_hc.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have h_t2 : Measurable fun r : R4 ↦
          euclideanHeatConv m (μ₁.map (orthHyperplaneProj m r.1.1.1)) (2 * r.1.2) r.2 :=
        hm_hc.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          ((measurable_const.mul (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
      have h_k : Measurable fun r : R4 ↦
          euclideanHeatKernel m r.1.2 (orthHyperplaneProj m r.1.1.1 r.1.1.2 - r.2) :=
        (measurable_euclideanHeatKernel_uncurry m).comp
          ((measurable_snd.comp measurable_fst).prodMk
            ((hProj_meas.comp (measurable_fst.comp measurable_fst)).sub measurable_snd))
      exact ENNReal.measurable_ofReal.comp
        ((((continuous_abs.measurable.comp (h_t1.sub h_t2))).mul h_k).div
          (measurable_snd.comp measurable_fst))
    exact Measurable.lintegral_prod_right'
      (Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' hm_4))
  have hG_lt_top : (∫⁻ Q, G_dom Q ∂μH) < ⊤ := by
    have hα1 : α < 1 := by linarith
    let c₁ : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) * (2 * Real.pi) ^ (-(m : ℝ)) * (1 + α⁻¹))
    let c₂ : ℝ≥0∞ := ENNReal.ofReal ((1 / 2 : ℝ) * (8 * Real.pi) ^ (-(m : ℝ) / 2) *
      (8 : ℝ) ^ (β / 2) * Real.Gamma (β / 2))
    let H_freq : EuclideanSpace ℝ (Fin (m + 1)) → ℝ≥0∞ :=
      fun ξ ↦ ‖charFun μ₁ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (2 * α)
    have hH_freq_meas : Measurable H_freq :=
      ((measurable_charFun (μ := μ₁)).eNorm.pow_const 2).mul
        (continuous_eNorm.measurable.pow_const (2 * α))
    have hM1_Q : ∀ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
        (∫⁻ η : EuclideanSpace ℝ (Fin m),
            ‖charFun (μ₁.map (orthHyperplaneProj m Q)) η‖ₑ ^ 2 * ‖η‖ₑ ^ (2 * α)) =
          ∫⁻ η : EuclideanSpace ℝ (Fin m), H_freq (orthHyperplaneEmbed m Q η) := fun Q ↦ by
      refine lintegral_congr fun η ↦ ?_
      dsimp [H_freq]
      rw [charFun_map_orthHyperplaneProj, LinearIsometry.eNorm_map]
    have hpt_Q : ∀ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
        G_dom Q ≤
          c₁ * (∫⁻ η : EuclideanSpace ℝ (Fin m), H_freq (orthHyperplaneEmbed m Q η)) +
            c₂ * rieszEnergy β (ν₁.map (orthHyperplaneProj m Q)) := fun Q ↦ by
      rw [← hM1_Q Q]
      exact lintegral_calderonDom_le m (μ₁.map (orthHyperplaneProj m Q))
        (ν₁.map (orthHyperplaneProj m Q)) hα_pos hα1 hβ_pos
    have hm_freq_Q : Measurable fun Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
        c₁ * ∫⁻ η : EuclideanSpace ℝ (Fin m), H_freq (orthHyperplaneEmbed m Q η) :=
      measurable_const.mul (Measurable.lintegral_prod_right' (hH_freq_meas.comp hEmbed_meas))
    have hfreq_lt : c₁ * (∫⁻ Q, ∫⁻ η : EuclideanSpace ℝ (Fin m),
          H_freq (orthHyperplaneEmbed m Q η) ∂volume ∂μH) < ⊤ := by
      rw [lintegral_orthHyperplaneEmbed_eq hm hH_freq_meas]
      have hσ_pos : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere univ ≠ 0 := by
        intro h0
        exact Measure.toSphere_ne_zero
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))))
          (Measure.measure_univ_eq_zero.mp h0)
      have hratio_lt :
          (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere univ /
            (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere univ < ⊤ :=
        ENNReal.div_lt_top (measure_ne_top _ _) hσ_pos
      have hcomb_ξ : (∫⁻ ξ : EuclideanSpace ℝ (Fin (m + 1)),
            H_freq ξ * ‖ξ‖ₑ ^ (-1 : ℝ)) =
          ∫⁻ ξ : EuclideanSpace ℝ (Fin (m + 1)),
            ‖charFun μ₁ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s' - (Module.finrank ℝ
              (EuclideanSpace ℝ (Fin (m + 1))) : ℝ)) := by
        rw [finrank_euclideanSpace_fin]
        have hae_ne0 : ∀ᵐ ξ : EuclideanSpace ℝ (Fin (m + 1)) ∂volume, ξ ≠ 0 := by
          rw [ae_iff, show {ξ : EuclideanSpace ℝ (Fin (m + 1)) | ¬ ξ ≠ 0} = {0} by ext; simp]
          exact measure_singleton 0
        refine lintegral_congr_ae (hae_ne0.mono fun ξ hξ ↦ ?_)
        dsimp [H_freq]
        have hξ_ne0 : ‖ξ‖ₑ ≠ 0 := eNorm_ne_zero.mpr hξ
        have hξ_ntop : ‖ξ‖ₑ ≠ ⊤ := eNorm_ne_top
        rw [mul_assoc, ← ENNReal.rpow_add _ _ hξ_ne0 hξ_ntop]
        congr 2
        rw [hα_def]; push_cast; ring
      have hcf_lt : (∫⁻ ξ : EuclideanSpace ℝ (Fin (m + 1)),
            ‖charFun μ₁ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s' - (Module.finrank ℝ
              (EuclideanSpace ℝ (Fin (m + 1))) : ℝ))) < ⊤ :=
        (rieszEnergy_lt_top_iff_lintegral_charFun_lt_top μ₁ (by linarith)
          (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hs'_lt_m1)).mp hE_μ₁
      rw [hcomb_ξ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hratio_lt hcf_lt)
    obtain ⟨C_re, hC_re_ntop, hre_le⟩ :=
      lintegral_rieszEnergy_map_orthHyperplaneProj_le hm hβ_pos hβ_lt_m ν₁
    have hphys_lt : c₂ * (∫⁻ Q, rieszEnergy β (ν₁.map (orthHyperplaneProj m Q)) ∂μH) < ⊤ :=
      (mul_le_mul_right hre_le c₂).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top hC_re_ntop.lt_top hE_ν₁))
    calc (∫⁻ Q, G_dom Q ∂μH)
        ≤ ∫⁻ Q, (c₁ * (∫⁻ η, H_freq (orthHyperplaneEmbed m Q η)) +
            c₂ * rieszEnergy β (ν₁.map (orthHyperplaneProj m Q))) ∂μH :=
          lintegral_mono hpt_Q
      _ = c₁ * (∫⁻ Q, ∫⁻ η, H_freq (orthHyperplaneEmbed m Q η) ∂volume ∂μH) +
            c₂ * ∫⁻ Q, rieszEnergy β (ν₁.map (orthHyperplaneProj m Q)) ∂μH := by
          rw [lintegral_add_left hm_freq_Q, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hfreq_lt, hphys_lt⟩
  -- Apply Dominated Convergence twice along `ε_k = δ / (k + 1)`
  let ε : ℕ → ℝ := fun k ↦ δ / ((k : ℝ) + 1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hε_le_δ : ∀ k : ℕ, ε k ≤ δ := fun k ↦ by
    dsimp [ε]
    exact div_le_self hδ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let F_seq : ℕ → Matrix.orthogonalGroup (Fin (m + 1)) ℝ → ℝ≥0∞ := fun k Q ↦
    ∫⁻ w, ENNReal.ofReal (calderonConv m (μ₁.map (orthHyperplaneProj m Q)) (ε k) w)
      ∂(ν₁.map (orthHyperplaneProj m Q))
  have hF_meas : ∀ k : ℕ, Measurable (F_seq k) := fun k ↦ by
    have heq_Fk : F_seq k = fun Q ↦
        ∫⁻ y : EuclideanSpace ℝ (Fin (m + 1)),
          ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin (m + 1)),
            calderonHeatWindow m (ε k)
              (orthHyperplaneProj m Q y - orthHyperplaneProj m Q x) ∂μ₁) ∂ν₁ := by
      ext Q
      dsimp only [F_seq]
      let P := orthHyperplaneProj m Q
      have hm_w : Measurable fun w ↦ ENNReal.ofReal (calderonConv m (μ₁.map P) (ε k) w) :=
        ENNReal.measurable_ofReal.comp (measurable_calderonConv m (μ₁.map P) (ε k))
      rw [lintegral_map hm_w P.continuous.measurable]
      refine lintegral_congr fun y ↦ ?_
      congr 1
      unfold calderonConv
      exact integral_map_of_stronglyMeasurable P.continuous.measurable
        ((measurable_calderonHeatWindow m (ε k)).comp
          (continuous_const.sub continuous_id).measurable).stronglyMeasurable
    rw [heq_Fk]
    have hm_3 : Measurable fun r :
        (Matrix.orthogonalGroup (Fin (m + 1)) ℝ × EuclideanSpace ℝ (Fin (m + 1))) ×
          EuclideanSpace ℝ (Fin (m + 1)) ↦
        calderonHeatWindow m (ε k)
          (orthHyperplaneProj m r.1.1 r.1.2 - orthHyperplaneProj m r.1.1 r.2) :=
      (measurable_calderonHeatWindow m (ε k)).comp
        ((hProj_meas.comp measurable_fst).sub
          (hProj_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
    exact Measurable.lintegral_prod_right'
      (ENNReal.measurable_ofReal.comp
        (hm_3.stronglyMeasurable.integral_prod_right').measurable)
  have hF_le_G : ∀ k : ℕ, F_seq k ≤ᵐ[μH] G_dom := fun k ↦
    Eventually.of_forall fun Q ↦
      lintegral_mono fun w ↦
        ofReal_calderonConv_le_calderonDom hm (μ₁.map (orthHyperplaneProj m Q)) (hε_pos k) w
  have hae_null :=
    ae_map_orthHyperplaneProj_image_eq_zero hK₁_comp hdisj hν₁_supp hvis_F₁
  have hae_G_fin : ∀ᵐ Q ∂μH, G_dom Q < ⊤ := ae_lt_top hG_meas hG_lt_top.ne
  have hae_F_lim : ∀ᵐ Q ∂μH, Tendsto (fun k ↦ F_seq k Q) atTop (𝓝 0) := by
    filter_upwards [hae_null, hae_G_fin] with Q hQ_null hQ_fin
    let P := orthHyperplaneProj m Q
    let K_Q := P '' K₁
    have hKQ_comp : IsCompact K_Q := hK₁_comp.image P.continuous
    have hμQ_supp : (μ₁.map P) K_Qᶜ = 0 := by
      rw [Measure.map_apply P.continuous.measurable hKQ_comp.isClosed.measurableSet.compl]
      refine measure_mono_null (fun x hx ↦ ?_) hμ₁_supp
      exact fun hxK₁ ↦ hx ⟨x, hxK₁, rfl⟩
    have hae_w_lim : ∀ᵐ w ∂(ν₁.map P),
        Tendsto (fun k ↦ ENNReal.ofReal (calderonConv m (μ₁.map P) (ε k) w))
          atTop (𝓝 (0 : ℝ≥0∞)) := by
      have hae_notMem : ∀ᵐ w ∂(ν₁.map P), w ∉ K_Q := by
        have heq_s : {a : EuclideanSpace ℝ (Fin m) | ¬ a ∉ K_Q} = K_Q := by ext; simp
        rw [ae_iff, heq_s]
        exact hQ_null
      filter_upwards [hae_notMem] with w hw
      exact tendsto_calderonConv_zero_of_notMem m hKQ_comp (μ₁.map P) hμQ_supp hδ_pos hw
    have hlim_Q :=
      tendsto_lintegral_of_dominated_convergence
        (μ := ν₁.map P)
        (F := fun k w ↦ ENNReal.ofReal (calderonConv m (μ₁.map P) (ε k) w))
        (f := fun _ ↦ 0)
        (calderonDom m (μ₁.map P))
        (fun k ↦ ENNReal.measurable_ofReal.comp (measurable_calderonConv m (μ₁.map P) (ε k)))
        (fun k ↦ Eventually.of_forall fun w ↦
          ofReal_calderonConv_le_calderonDom hm (μ₁.map P) (hε_pos k) w)
        hQ_fin.ne hae_w_lim
    rw [lintegral_zero] at hlim_Q
    exact hlim_Q
  have houter_lim : Tendsto (fun k ↦ ∫⁻ Q, F_seq k Q ∂μH) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence G_dom hF_meas hF_le_G hG_lt_top.ne hae_F_lim
  obtain ⟨c₀, hc₀_pos, hlo_all⟩ :=
    le_lintegral_calderonConv_of_separated (μ₁ := μ₁) (ν₁ := ν₁)
      hm hK₁_comp hF₁_comp hδ_pos hδR hsep
  have hpos_lb : 0 < c₀ * μ₁ K₁ * ν₁ F₁ :=
    ENNReal.mul_pos (ENNReal.mul_pos hc₀_pos.ne' hμ₁_pos.ne').ne' hν₁_pos.ne'
  have hle_zero : c₀ * μ₁ K₁ * ν₁ F₁ ≤ 0 :=
    ge_of_tendsto' houter_lim fun k ↦ hlo_all (hε_pos k) (hε_le_δ k)
  exact (hpos_lb.trans_le hle_zero).false

/-- **Mattila–Orponen radial visibility theorem**: for any Borel subset `E` of
`EuclideanSpace ℝ (Fin d)` satisfying `ENNReal.ofReal ((d : ℝ) - 1) < dimH E`, the set of centers
`y` from which `EuclideanSpace.radialProjSet y E` has `(d - 1)`-dimensional Hausdorff measure zero
has Hausdorff dimension at most `ENNReal.ofReal (2 * ((d : ℝ) - 1) - (dimH E).toReal)`. -/
theorem dimH_radialProj_hausdorffMeasure_zero_le {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hdim : ENNReal.ofReal ((d : ℝ) - 1) < dimH E) :
    dimH {y : EuclideanSpace ℝ (Fin d) |
        μH[(d : ℝ) - 1] (EuclideanSpace.radialProjSet y E) = 0} ≤
      ENNReal.ofReal (2 * ((d : ℝ) - 1) - (dimH E).toReal) := by
  rcases d with _ | _ | n
  · -- `d = 0`: vacuous since `dimH E ≤ 0`
    have h0 : ENNReal.ofReal (((0 : ℕ) : ℝ) - 1) = 0 :=
      ENNReal.ofReal_of_nonpos (by norm_num)
    have hle0 : dimH E ≤ 0 := by simpa using dimH_euclidean_le E
    exact False.elim ((h0 ▸ hdim).trans_le hle0).false
  · -- `d = 1`: exceptional set is empty by `radialProj_hausdorffMeasure_zero_eq_empty_fin_one`
    have h0 : (((1 : ℕ) : ℝ) - 1) = 0 := by norm_num
    rw [h0, ENNReal.ofReal_zero] at hdim
    rw [h0, radialProj_hausdorffMeasure_zero_eq_empty_fin_one hdim, dimH_empty]
    exact zero_le
  · -- `d = (n + 1) + 1 ≥ 2`
    let m : ℕ := n + 1
    have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le n)
    have hsub : (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by push_cast; ring
    change dimH {y : EuclideanSpace ℝ (Fin (m + 1)) |
        μH[(((m + 1 : ℕ) : ℝ) - 1)] (EuclideanSpace.radialProjSet y E) = 0} ≤
      ENNReal.ofReal (2 * (((m + 1 : ℕ) : ℝ) - 1) - (dimH E).toReal)
    rw [hsub] at hdim ⊢
    exact dimH_radialProj_hausdorffMeasure_zero_le_succ hm hBorel hdim

end MeasureTheory
