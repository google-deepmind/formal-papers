/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BonnetMyers
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromov
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Corner

/-!
# Quantitative Bishop–Gromov Doubling and Local Poincaré Inequalities

Proves quantitative Bishop–Gromov volume doubling and Buser–Saloff-Coste local `(1, 1)`- and
`(2, 2)`-Poincaré inequalities on geodesic balls of a complete boundaryless smooth Riemannian
manifold `(M, g)` of dimension `n ≥ 2` with `Ric ≥ -(n - 1) κ g` (`κ ≥ 0`), via polar
integration from `BishopGromov` and `BishopGromovPolar`.

## Main declarations

* `riemannianVolume_ball_doubling_neg`, `riemannianVolume_ball_doubling_neg_ennreal`:
  explicit Bishop–Gromov doubling on balls under `Ric ≥ -(n - 1) κ g`.
* `lintegral_abs_sub_avg_ball_le`, `integral_abs_sub_avg_ball_le`: local `(1, 1)`-Poincaré.
* `integral_sq_sub_avg_ball_le`: local `(2, 2)`-Poincaré.

## References

* Zhen Qiu, Youde Wang, Jun Yang, *Gradient estimates for $p$-Laplacian equation with cubic
  polynomial nonlinearity on Riemannian manifolds*, arXiv:2603.00933 (2026) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 1. Quantitative Bishop–Gromov doubling for `Ric ≥ -(n - 1) κ g` -/

section ModelComparison

private theorem sinh_le_mul_exp {x : ℝ} : Real.sinh x ≤ x * Real.exp x := by
  rw [Real.sinh_eq]
  have h2 := mul_le_mul_of_nonneg_right
    (show 1 - 2 * x ≤ Real.exp (-2 * x) by linarith [Real.add_one_le_exp (-2 * x)])
    (Real.exp_pos x).le
  rw [← Real.exp_add, show -2 * x + x = -x by ring] at h2; linarith

/-- Lower bound `r ≤ s_{-κ}(r)` for `κ ≥ 0` and `r ≥ 0`. -/
private theorem self_le_modelSine_neg {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) :
    r ≤ modelSine (-κ) r := by
  rcases hκ.eq_or_lt with rfl | hκpos
  · simp
  · have hsq : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκpos
    rw [modelSine_of_neg (neg_lt_zero.mpr hκpos), neg_neg, le_div_iff₀ hsq, mul_comm]
    exact Real.self_le_sinh_iff.mpr (mul_nonneg hsq.le hr)

/-- Upper bound `s_{-κ}(r) ≤ r * exp(√κ · r)` for `κ ≥ 0` and `r : ℝ`. -/
private theorem modelSine_neg_le_mul_exp {κ : ℝ} (hκ : 0 ≤ κ) (r : ℝ) :
    modelSine (-κ) r ≤ r * Real.exp (Real.sqrt κ * r) := by
  rcases hκ.eq_or_lt with rfl | hκpos
  · simp
  · have hsq : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκpos
    rw [modelSine_of_neg (neg_lt_zero.mpr hκpos), neg_neg, div_le_iff₀ hsq]
    linarith [sinh_le_mul_exp (x := Real.sqrt κ * r)]

/-- Quantitative ratio bound
`(s_{-κ}(t) / s_{-κ}(s))^(n - 1) ≤ (t / s)^(n - 1) * exp((n - 1) √κ t)`
for `n ≥ 1`, `κ ≥ 0`, and `0 < s ≤ t`. -/
private theorem modelSine_neg_div_pow_le {n : ℕ} (hn : 1 ≤ n) {κ s t : ℝ} (hκ : 0 ≤ κ)
    (hs : 0 < s) (hst : s ≤ t) :
    (modelSine (-κ) t / modelSine (-κ) s) ^ (n - 1) ≤
      (t / s) ^ (n - 1) * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * t) := by
  have ht : 0 ≤ t := hs.le.trans hst
  have hs_le : s ≤ modelSine (-κ) s := self_le_modelSine_neg hκ hs.le
  have hs_pos : 0 < modelSine (-κ) s := hs.trans_le hs_le
  have ht_nn : 0 ≤ modelSine (-κ) t := ht.trans (self_le_modelSine_neg hκ ht)
  have ht_le : modelSine (-κ) t ≤ t * Real.exp (Real.sqrt κ * t) :=
    modelSine_neg_le_mul_exp hκ t
  have hdiv : modelSine (-κ) t / modelSine (-κ) s ≤
      (t / s) * Real.exp (Real.sqrt κ * t) := by
    calc modelSine (-κ) t / modelSine (-κ) s
        ≤ (t * Real.exp (Real.sqrt κ * t)) / s :=
          div_le_div₀ (mul_nonneg ht (Real.exp_pos _).le) ht_le hs hs_le
      _ = (t / s) * Real.exp (Real.sqrt κ * t) := by ring
  calc (modelSine (-κ) t / modelSine (-κ) s) ^ (n - 1)
      ≤ ((t / s) * Real.exp (Real.sqrt κ * t)) ^ (n - 1) :=
        pow_le_pow_left₀ (div_nonneg ht_nn hs_pos.le) hdiv _
    _ = (t / s) ^ (n - 1) * (Real.exp (Real.sqrt κ * t)) ^ (n - 1) := mul_pow _ _ _
    _ = (t / s) ^ (n - 1) * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * t) := by
        congr 1; rw [← Real.exp_natCast_mul]; congr 1; rw [Nat.cast_sub hn, Nat.cast_one]; ring

/-- Quantitative model-ball volume ratio bound
`V_{-κ}(R) / V_{-κ}(r) ≤ (R / r)^n * exp((n - 1) √κ R)`
for `n ≥ 1`, `κ ≥ 0`, and `0 < r ≤ R`. -/
private theorem modelBallVolume_neg_div_le {n : ℕ} (hn : 1 ≤ n) {κ r R : ℝ} (hκ : 0 ≤ κ)
    (hr : 0 < r) (hrR : r ≤ R) :
    modelBallVolume n (-κ) R / modelBallVolume n (-κ) r ≤
      (R / r) ^ n * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R) := by
  have hR : 0 ≤ R := hr.le.trans hrR
  have hK : -κ ≤ 0 := neg_nonpos.mpr hκ
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn1
  have hpow_int : ∀ ρ : ℝ, 0 ≤ ρ →
      ∫ t in (0 : ℝ)..ρ, t ^ (n - 1) = ρ ^ n / (n : ℝ) := fun ρ _ ↦ by
    rw [integral_pow, hn1, zero_pow (by omega), sub_zero, hn_cast]
  have hlow : r ^ n / (n : ℝ) ≤ ∫ t in (0 : ℝ)..r, (modelSine (-κ) t) ^ (n - 1) := by
    rw [← hpow_int r hr.le]
    exact intervalIntegral.integral_mono_on hr.le
      ((continuous_pow (n - 1)).intervalIntegrable 0 r)
      (((continuous_modelSine (-κ)).pow (n - 1)).intervalIntegrable 0 r)
      fun t ht ↦ pow_le_pow_left₀ ht.1 (self_le_modelSine_neg hκ ht.1) _
  have hup : ∫ t in (0 : ℝ)..R, (modelSine (-κ) t) ^ (n - 1) ≤
      (R ^ n / (n : ℝ)) * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R) := by
    have hmul : ∫ t in (0 : ℝ)..R,
        t ^ (n - 1) * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R) =
        (R ^ n / (n : ℝ)) * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R) := by
      rw [intervalIntegral.integral_mul_const, hpow_int R hR]
    rw [← hmul]
    refine intervalIntegral.integral_mono_on hR
      (((continuous_modelSine (-κ)).pow (n - 1)).intervalIntegrable 0 R)
      (((continuous_pow (n - 1)).mul continuous_const).intervalIntegrable 0 R)
      fun t ht ↦ ?_
    have hle : modelSine (-κ) t ≤ t * Real.exp (Real.sqrt κ * R) :=
      (modelSine_neg_le_mul_exp hκ t).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (Real.sqrt_nonneg κ))) ht.1)
    calc (modelSine (-κ) t) ^ (n - 1)
        ≤ (t * Real.exp (Real.sqrt κ * R)) ^ (n - 1) :=
          pow_le_pow_left₀ (ht.1.trans (self_le_modelSine_neg hκ ht.1)) hle _
      _ = t ^ (n - 1) * (Real.exp (Real.sqrt κ * R)) ^ (n - 1) := mul_pow _ _ _
      _ = t ^ (n - 1) * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R) := by
          congr 1; rw [← Real.exp_natCast_mul]; congr 1; rw [Nat.cast_sub hn, Nat.cast_one]; ring
  have hrn_pos : 0 < r ^ n / (n : ℝ) := div_pos (pow_pos hr n) (by exact_mod_cast hn)
  have hus_pos : 0 < unitSphereVolume n := unitSphereVolume_pos hn
  rw [modelBallVolume_def, modelBallVolume_def, modelBallRadius_of_nonpos hK hR,
    modelBallRadius_of_nonpos hK hr.le, mul_div_mul_left _ _ hus_pos.ne']
  calc (∫ t in (0 : ℝ)..R, (modelSine (-κ) t) ^ (n - 1)) /
        (∫ t in (0 : ℝ)..r, (modelSine (-κ) t) ^ (n - 1))
      ≤ ((R ^ n / (n : ℝ)) * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R)) /
          (r ^ n / (n : ℝ)) :=
        div_le_div₀ (mul_nonneg (div_nonneg (pow_nonneg hR n) (Nat.cast_nonneg n))
          (Real.exp_pos _).le) hup hrn_pos hlow
    _ = (R / r) ^ n * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R) := by
        rw [div_pow]; field_simp [hn0, hr.ne']

end ModelComparison

section Helpers

private theorem lintegral_Ioo_comp_mul_right {L : ℝ} (hL : 0 < L) {a b : ℝ}
    (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ENNReal.ofReal L * ∫⁻ t in Ioo a b, φ (t * L) ∂volume =
      ∫⁻ s in Ioo (a * L) (b * L), φ s ∂volume := by
  have heq_f : ∫⁻ t in Ioo a b, φ (t * L) ∂volume =
      ∫⁻ s in Ioo (a * L) (b * L), φ s ∂(Measure.map (· * L) volume) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      lintegral_map (hφ.indicator measurableSet_Ioo) (measurable_mul_const L)]
    congr 1; ext t; by_cases ht : t ∈ Ioo a b
    · have : t * L ∈ Ioo (a * L) (b * L) :=
        ⟨mul_lt_mul_of_pos_right ht.1 hL, mul_lt_mul_of_pos_right ht.2 hL⟩
      simp [indicator_of_mem ht, indicator_of_mem this]
    · have hnot : t * L ∉ Ioo (a * L) (b * L) := fun h ↦ ht
        ⟨(mul_lt_mul_iff_of_pos_right hL).mp h.1, (mul_lt_mul_iff_of_pos_right hL).mp h.2⟩
      simp [indicator_of_notMem ht, indicator_of_notMem hnot]
  rw [heq_f, ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  have hsmul := Real.smul_map_volume_mul_right hL.ne'
  rw [abs_of_pos hL] at hsmul
  rw [← smul_eq_mul, ← lintegral_smul_measure, hsmul]

private theorem lintegral_Ioo_split_mid {L : ℝ} (hL : 0 < L) (φ : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioo (0 : ℝ) L, φ s ∂volume =
      ∫⁻ s in Ioo (0 : ℝ) (L / 2), φ s ∂volume +
        ∫⁻ s in Ioo (L / 2) L, φ s ∂volume := by
  have hcov : Ioo (0 : ℝ) L = Ioo (0 : ℝ) (L / 2) ∪ ({L / 2} ∪ Ioo (L / 2) L) := by
    ext s; simp only [mem_Ioo, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hs0, hsL⟩
      rcases lt_trichotomy s (L / 2) with h | rfl | h
      · exact Or.inl ⟨hs0, h⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨h, hsL⟩)
    · rintro (⟨hs0, hs2⟩ | rfl | ⟨hs2, hsL⟩)
      · exact ⟨hs0, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, hsL⟩
  have hdisj1 : Disjoint (Ioo (0 : ℝ) (L / 2)) ({L / 2} ∪ Ioo (L / 2) L) :=
    Set.disjoint_left.mpr fun s hs h2 ↦ by
      rcases h2 with rfl | h2
      · linarith [hs.2]
      · linarith [hs.2, h2.1]
  have hdisj2 : Disjoint ({L / 2} : Set ℝ) (Ioo (L / 2) L) :=
    Set.disjoint_singleton_left.mpr fun h ↦ (lt_irrefl _ h.1)
  rw [hcov, lintegral_union (measurableSet_singleton _ |>.union measurableSet_Ioo) hdisj1,
    lintegral_union measurableSet_Ioo hdisj2, setLIntegral_measure_zero _ _ (measure_singleton _),
    zero_add]

private theorem sq_integral_le_mul_integral_sq {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] {u : α → ℝ} (hu_nn : ∀ a, 0 ≤ u a)
    (hu_m : AEStronglyMeasurable u ν) (hu_sq : Integrable (fun a ↦ u a ^ 2) ν) :
    (∫ a, u a ∂ν) ^ 2 ≤ (∫ a, u a ^ 2 ∂ν) * ν.real univ := by
  have hmem_u : MemLp u (ENNReal.ofReal 2) ν := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq hu_m).mpr hu_sq
  have hmem_1 : MemLp (fun _ : α ↦ (1 : ℝ)) (ENNReal.ofReal 2) ν := memLp_const (1 : ℝ)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) Real.HolderConjugate.two_two
    (Eventually.of_forall hu_nn) (Eventually.of_forall fun _ ↦ zero_le_one) hmem_u hmem_1
  have hcs1 : ∫ a, u a ∂ν ≤
      (∫ a, u a ^ 2 ∂ν) ^ (1 / 2 : ℝ) * (ν.real univ) ^ (1 / 2 : ℝ) := by
    simpa only [mul_one, Real.rpow_two, one_pow, integral_const, smul_eq_mul,
      Measure.real_def] using hcs
  have hnn : 0 ≤ ∫ a, u a ^ 2 ∂ν := integral_nonneg fun a ↦ sq_nonneg (u a)
  have hsq := pow_le_pow_left₀ (integral_nonneg hu_nn) hcs1 2
  rw [mul_pow, ← Real.rpow_natCast ((∫ a, u a ^ 2 ∂ν) ^ (1 / 2 : ℝ)),
    ← Real.rpow_mul hnn, ← Real.rpow_natCast ((ν.real univ) ^ (1 / 2 : ℝ)),
    ← Real.rpow_mul measureReal_nonneg] at hsq
  simpa only [Nat.cast_ofNat, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one] using hsq

end Helpers

section BishopGromovNeg

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Quantitative Bishop–Gromov volume doubling** under `Ric ≥ -(n - 1) κ g` (`κ ≥ 0`):
for `0 < r ≤ R`, `Vol(B(p, R)) ≤ (R / r)^n * exp((n - 1) √κ R) * Vol(B(p, r))`. -/
theorem riemannianVolume_ball_doubling_neg (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ}
    (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (TauCeti.riemannianVolume I M).real (Metric.ball p R) ≤
      (R / r) ^ Module.finrank ℝ E *
        Real.exp (((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt κ * R) *
        (TauCeti.riemannianVolume I M).real (Metric.ball p r) := by
  have hRic' : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * (-κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w := fun x w ↦ by
    have h := hRic x w; linarith
  have hdub := riemannianVolume_ball_doubling hdim hRic' p hr hrR
  have hmod := modelBallVolume_neg_div_le (n := Module.finrank ℝ E) (by omega) hκ hr hrR
  exact hdub.trans (mul_le_mul_of_nonneg_right hmod measureReal_nonneg)

/-- **Quantitative Bishop–Gromov volume doubling** in `ℝ≥0∞` under
`Ric ≥ -(n - 1) κ g`. -/
theorem riemannianVolume_ball_doubling_neg_ennreal (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ}
    (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    TauCeti.riemannianVolume I M (Metric.ball p R) ≤
      ENNReal.ofReal ((R / r) ^ Module.finrank ℝ E *
        Real.exp (((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt κ * R)) *
        TauCeti.riemannianVolume I M (Metric.ball p r) := by
  have : ProperSpace M := properSpace_of_completeSpace I
  have hfin_R : TauCeti.riemannianVolume I M (Metric.ball p R) ≠ ⊤ := measure_ball_lt_top.ne
  have hfin_r : TauCeti.riemannianVolume I M (Metric.ball p r) ≠ ⊤ := measure_ball_lt_top.ne
  have hC_nn : 0 ≤ (R / r) ^ Module.finrank ℝ E *
      Real.exp (((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt κ * R) :=
    mul_nonneg (pow_nonneg (div_nonneg (hr.trans_le hrR).le hr.le) _) (Real.exp_pos _).le
  rw [← ofReal_measureReal hfin_R, ← ofReal_measureReal hfin_r, ← ENNReal.ofReal_mul hC_nn]
  exact ENNReal.ofReal_le_ofReal (riemannianVolume_ball_doubling_neg hdim hκ hRic p hr hrR)

end BishopGromovNeg

/-! ### 2. Uniqueness of minimizing geodesics to non-cut points and half-segment bound -/

section GeodesicSegment

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem maximalGeodesic_cast_eq {q₁ q₂ : M} (hq : q₁ = q₂)
    (u : TangentSpace I q₁) (s : ℝ) :
    maximalGeodesic I M q₁ u s = maximalGeodesic I M q₂ (hq ▸ u) s := by subst hq; rfl

/-- **Uniqueness of minimizing geodesics to non-cut points**: if `w₁ ∈ cutDomain I M p`,
`exp_p w₁ = exp_p w₂`, and `w₂` is minimizing (`dist p (exp_p w₂) = ‖w₂‖`),
then `w₁ = w₂`. -/
private theorem eq_of_mem_cutDomain_of_riemannianExp_eq {p : M} {w₁ w₂ : TangentSpace I p}
    (hw₁ : w₁ ∈ cutDomain I M p) (heq : riemannianExp I M p w₁ = riemannianExp I M p w₂)
    (hmin₂ : dist p (riemannianExp I M p w₂) = ‖w₂‖) :
    w₁ = w₂ := by
  have hn : ‖w₁‖ = ‖w₂‖ := by
    rw [← dist_riemannianExp_eq_norm_of_mem_cutDomain hw₁, ← hmin₂, heq]
  rcases eq_or_ne w₁ 0 with rfl | hw₁0
  · rw [norm_zero] at hn; exact (norm_eq_zero.mp hn.symm).symm
  rcases hw₁ with h0 | hlt; · exact absurd h0 hw₁0
  obtain ⟨r', hrr', hmin⟩ := exists_gt_dist_eq_of_lt_cutTime (norm_nonneg w₁) hlt
  let r : ℝ := ‖w₁‖; have hr : 0 < r := norm_pos_iff.mpr hw₁0
  let v₁ := r⁻¹ • w₁; let v₂ := r⁻¹ • w₂
  have hv₁ : ‖v₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hv₂ : ‖v₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← hn, inv_mul_cancel₀ hr.ne']
  have hw₁_eq : r • v₁ = w₁ := by simp [v₁, smul_smul, mul_inv_cancel₀ hr.ne']
  have hw₂_eq : r • v₂ = w₂ := by simp [v₂, smul_smul, mul_inv_cancel₀ hr.ne']
  have hgeo : ∀ (x : M) (u : TangentSpace I x), geodesicInterval I M x u = univ := fun x u ↦ by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace, preimage_univ]
  let q : M := riemannianExp I M p w₁
  have hγ₁ : maximalGeodesic I M p v₁ r = q := by rw [← riemannianExp_smul, hw₁_eq]
  have hγ₂ : maximalGeodesic I M p v₂ r = q := by
    rw [← riemannianExp_smul, hw₂_eq, ← heq]
  let u₁q : TangentSpace I q :=
    hγ₁ ▸ curveVelocityWithin I (maximalGeodesic I M p v₁) (geodesicInterval I M p v₁) r
  let u₂q : TangentSpace I q :=
    hγ₂ ▸ curveVelocityWithin I (maximalGeodesic I M p v₂) (geodesicInterval I M p v₂) r
  have hnc : ∀ {q₁ q₂ : M} (hq : q₁ = q₂) (u : TangentSpace I q₁),
      ‖(hq ▸ u : TangentSpace I q₂)‖ = ‖u‖ := fun {q₁ q₂} hq _ ↦ by subst hq; rfl
  have hnu1 : ‖u₁q‖ = 1 := (hnc hγ₁ _).trans <| by
    simpa [hv₁] using norm_curveVelocityWithin_maximalGeodesic (I := I) (p := p) (v := v₁)
      (hgeo p v₁ ▸ mem_univ r)
  have hnu2 : ‖u₂q‖ = 1 := (hnc hγ₂ _).trans <| by
    simpa [hv₂] using norm_curveVelocityWithin_maximalGeodesic (I := I) (p := p) (v := v₂)
      (hgeo p v₂ ▸ mem_univ r)
  have hsame : SameRay ℝ ((-r) • u₂q) (-((r' - r) • u₁q)) := by
    by_contra hnot
    have hlt' := dist_riemannianExp_lt_norm_add_norm
      (expDomain_eq_univ_of_completeSpace (I := I) q ▸ mem_univ ((-r) • u₂q))
      (expDomain_eq_univ_of_completeSpace (I := I) q ▸ mem_univ ((r' - r) • u₁q)) hnot
    have hf2 := maximalGeodesic_add (I := I) (p := p) (v := v₂) (t := r) (s := -r)
      (hgeo p v₂ ▸ mem_univ _) (hgeo p v₂ ▸ mem_univ _)
    have hf1 := maximalGeodesic_add (I := I) (p := p) (v := v₁) (t := r) (s := r' - r)
      (hgeo p v₁ ▸ mem_univ _) (hgeo p v₁ ▸ mem_univ _)
    rw [add_neg_cancel, maximalGeodesic_zero, maximalGeodesic_cast_eq hγ₂] at hf2
    rw [add_sub_cancel, ← riemannianExp_smul, maximalGeodesic_cast_eq hγ₁] at hf1
    rw [riemannianExp_smul, ← hf2, riemannianExp_smul, ← hf1, hmin, norm_smul, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos hr, Real.norm_of_nonneg (sub_pos.mpr hrr').le,
      hnu1, hnu2, mul_one, mul_one] at hlt'; linarith
  have hu_eq : u₁q = u₂q := by
    rw [show (-r) • u₂q = r • (-u₂q) by rw [smul_neg, neg_smul],
      show -((r' - r) • u₁q) = (r' - r) • (-u₁q) by rw [smul_neg]] at hsame
    rcases hsame with h0 | h0 | ⟨c₁, c₂, hc₁, hc₂, hce⟩
    · have hu2z : u₂q = 0 := neg_eq_zero.mp ((smul_eq_zero_iff_right hr.ne').mp h0)
      rw [hu2z, norm_zero] at hnu2; exact absurd hnu2 zero_ne_one
    · have hu1z : u₁q = 0 :=
        neg_eq_zero.mp ((smul_eq_zero_iff_right (sub_pos.mpr hrr').ne').mp h0)
      rw [hu1z, norm_zero] at hnu1; exact absurd hnu1 zero_ne_one
    · rw [smul_smul, smul_smul] at hce
      have hrr'_pos : 0 < r' - r := sub_pos.mpr hrr'
      have hc : c₁ * r = c₂ * (r' - r) := by
        simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hc₁, abs_of_pos hr, abs_of_pos hc₂,
          abs_of_pos hrr'_pos, hnu1, hnu2] using congrArg norm hce
      rw [← hc] at hce; have hneg := congrArg ((c₁ * r)⁻¹ • ·) hce
      simp only [smul_smul, inv_mul_cancel₀ (mul_pos hc₁ hr).ne', one_smul] at hneg
      exact (neg_inj.mp hneg).symm
  have hfun : (fun s : ℝ ↦ riemannianExp I M p (s • v₁)) =
      fun s : ℝ ↦ riemannianExp I M p (s • v₂) := funext fun s ↦ by
    have hf1 := maximalGeodesic_add (I := I) (p := p) (v := v₁) (t := r) (s := s - r)
      (hgeo p v₁ ▸ mem_univ _) (hgeo p v₁ ▸ mem_univ _)
    have hf2 := maximalGeodesic_add (I := I) (p := p) (v := v₂) (t := r) (s := s - r)
      (hgeo p v₂ ▸ mem_univ _) (hgeo p v₂ ▸ mem_univ _)
    rw [add_sub_cancel, maximalGeodesic_cast_eq hγ₁] at hf1
    rw [add_sub_cancel, maximalGeodesic_cast_eq hγ₂] at hf2
    rw [riemannianExp_smul, riemannianExp_smul, hf1, hf2]
    change maximalGeodesic I M q u₁q (s - r) = maximalGeodesic I M q u₂q (s - r); rw [hu_eq]
  rw [← hw₁_eq, ← hw₂_eq, ← curveVelocity_riemannianExp_smul_zero (I := I) p v₁,
    ← curveVelocity_riemannianExp_smul_zero (I := I) p v₂, hfun]

private theorem dist_riemannianExp_smul_eq_of_lt_cutTime {p : M} {w : TangentSpace I p}
    (hw : ‖w‖ = 1) {s : ℝ} (hs : 0 < s) (hcut : ENNReal.ofReal s < cutTime I M p w) :
    dist p (riemannianExp I M p (s • w)) = s := by
  have hmem : s • w ∈ cutDomain I M p := Or.inr (by
    rw [norm_smul, Real.norm_of_nonneg hs.le, hw, mul_one,
      show s⁻¹ • (s • w) = w by rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]]
    exact hcut)
  rw [dist_riemannianExp_eq_norm_of_mem_cutDomain hmem, norm_smul, Real.norm_of_nonneg hs.le, hw,
    mul_one]

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Half-segment polar integral bound** on a geodesic ball `B(x, r)` under
`Ric ≥ -(d - 1) κ g` (`κ ≥ 0`): for any `p : M`, integrating the upper-half-ray integral
of `g` along rays from `p` terminating in `B(x, r)` is bounded by
`2^d * r * exp(2 (d - 1) √κ r) * ∫_{B(x, 2r)} g`. -/
private theorem lintegral_segment_half_ball_le (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ}
    (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {g : M → ℝ≥0∞} (hg : Measurable g) (x : M) {r : ℝ} (hr : 0 < r) (p : M) :
    let d := Module.finrank ℝ E
    ∫⁻ v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∫⁻ t in Ioo (0 : ℝ) (2 * r),
        (if ENNReal.ofReal t < cutTime I M p (tangentEquivEuclidean (I := I) p v.val)
         then (Metric.ball x r).indicator (fun _ ↦
             ENNReal.ofReal
               (radialAreaDensity I M p (tangentEquivEuclidean (I := I) p v.val) t) *
             ∫⁻ s in Ioo (t / 2) t,
               g (riemannianExp I M p (s • tangentEquivEuclidean (I := I) p v.val)) ∂volume)
           (riemannianExp I M p (t • tangentEquivEuclidean (I := I) p v.val))
         else 0)
      ∂volume ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere ≤
      ENNReal.ofReal (2 ^ d * r * Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r)) *
        ∫⁻ y in Metric.ball x (2 * r), g y ∂TauCeti.riemannianVolume I M := by
  intro d
  have hRic' : ∀ (y : M) (w : TangentSpace I y),
      ((Module.finrank ℝ E : ℝ) - 1) * (-κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor y w w := fun y w ↦ by
    have h := hRic y w; linarith
  set C : ℝ := 2 ^ (d - 1) * Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r)
  have hC_nn : 0 ≤ C := mul_nonneg (pow_nonneg zero_le_two _) (Real.exp_pos _).le
  set e := tangentEquivEuclidean (I := I) p
  have hexp_u : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
  have hexp_cont : Continuous (riemannianExp I M p) := by
    rw [← continuousOn_univ, ← hexp_u]; exact (contMDiffOn_riemannianExp p).continuousOn
  have hmeas_ind : Measurable fun y : M ↦ (Metric.ball x (2 * r)).indicator g y :=
    hg.indicator Metric.isOpen_ball.measurableSet
  set C_ball : ℝ := 2 ^ d * r * Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r)
  have hmeas_mul : Measurable fun y : M ↦
      ENNReal.ofReal C_ball * (Metric.ball x (2 * r)).indicator g y :=
    measurable_const.mul hmeas_ind
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
    ← lintegral_const_mul (ENNReal.ofReal C_ball) hmeas_ind,
    lintegral_riemannianVolume_eq_polar (I := I) (by omega) p hmeas_mul]
  refine lintegral_mono fun v ↦ ?_
  set w := e v.val
  have hw : ‖w‖ = 1 := by
    rw [show w = e v.val from rfl, e.norm_map, mem_sphere_zero_iff_norm.mp v.property]
  have hγ_cont : Continuous fun s : ℝ ↦ riemannianExp I M p (s • w) :=
    hexp_cont.comp (continuous_id.smul continuous_const)
  have hA_cont : Continuous fun s : ℝ ↦ radialAreaDensity I M p w s := by
    have heq : (fun s : ℝ ↦ radialAreaDensity I M p w s) = fun s ↦
        s ^ (d - 1) * LinearMap.normDet (mfderiv 𝓘(ℝ, TangentSpace I p) I
          (riemannianExp I M p) (e (s • v.val))).toLinearMap :=
      funext fun s ↦ by rw [radialAreaDensity_def, map_smul]
    rw [heq]
    exact (continuous_pow _).mul ((continuous_normDet_mfderiv_riemannianExp (I := I) p).comp
      (continuous_id.smul continuous_const))
  let S_K2 : Set (ℝ × ℝ) := {ts : ℝ × ℝ |
      0 < ts.1 ∧ ts.1 < 2 * r ∧ ts.1 / 2 < ts.2 ∧ ts.2 < ts.1 ∧
      riemannianExp I M p (ts.1 • w) ∈ Metric.ball x r ∧
        ENNReal.ofReal ts.1 < cutTime I M p w}
  let K2 : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ S_K2.indicator (fun ts ↦
      ENNReal.ofReal (radialAreaDensity I M p w ts.1) * g (riemannianExp I M p (ts.2 • w))) (t, s)
  have hK2_meas : Measurable (Function.uncurry K2) := by
    have hset : MeasurableSet S_K2 :=
      ((isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          ((isOpen_lt (continuous_fst.div_const 2) continuous_snd).inter
            ((isOpen_lt continuous_snd continuous_fst).inter
              ((Metric.isOpen_ball.preimage (hγ_cont.comp continuous_fst)).inter
                (isOpen_lt (ENNReal.continuous_ofReal.comp continuous_fst)
                  continuous_const)))))).measurableSet
    exact ((ENNReal.continuous_ofReal.measurable.comp
      (hA_cont.comp continuous_fst).measurable).mul
      (hg.comp (hγ_cont.comp continuous_snd).measurable)).indicator hset
  have hanti := antitoneOn_radialAreaDensity_div_modelSine_pow hdim hRic' p hw
  have h_lhs : ∫⁻ t in Ioo (0 : ℝ) (2 * r),
        (if ENNReal.ofReal t < cutTime I M p w
         then (Metric.ball x r).indicator (fun _ ↦
             ENNReal.ofReal (radialAreaDensity I M p w t) *
             ∫⁻ s in Ioo (t / 2) t, g (riemannianExp I M p (s • w)) ∂volume)
           (riemannianExp I M p (t • w))
         else 0) ∂volume =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), K2 t s ∂volume ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht0 : 0 < t
    · by_cases ht2r : t < 2 * r
      · simp only [indicator_of_mem (show t ∈ Ioo 0 (2 * r) from ⟨ht0, ht2r⟩),
          indicator_of_mem (show t ∈ Ioi 0 from ht0)]
        split_ifs with hcut
        · by_cases hball : riemannianExp I M p (t • w) ∈ Metric.ball x r
          · have hgγ : Measurable fun s : ℝ ↦ g (riemannianExp I M p (s • w)) :=
              hg.comp hγ_cont.measurable
            rw [indicator_of_mem hball, ← lintegral_const_mul _ hgγ,
              ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
            refine lintegral_congr fun s ↦ ?_
            by_cases hs0 : 0 < s
            · by_cases hst : t / 2 < s ∧ s < t
              · have hmem : (t, s) ∈ S_K2 := ⟨ht0, ht2r, hst.1, hst.2, hball, hcut⟩
                simp only [indicator_of_mem (show s ∈ Ioo (t / 2) t from hst),
                  indicator_of_mem (show s ∈ Ioi 0 from hs0), K2, indicator_of_mem hmem]
              · have hnot : (t, s) ∉ S_K2 := fun h ↦ hst ⟨h.2.2.1, h.2.2.2.1⟩
                simp only [indicator_of_mem (show s ∈ Ioi 0 from hs0),
                  indicator_of_notMem (show s ∉ Ioo (t / 2) t from hst), K2,
                  indicator_of_notMem hnot]
            · simp [indicator_of_notMem
                  (fun h : s ∈ Ioo (t / 2) t ↦ hs0 ((half_pos ht0).trans h.1)),
                indicator_of_notMem (fun h : s ∈ Ioi 0 ↦ hs0 h)]
          · rw [indicator_of_notMem hball, ← lintegral_indicator measurableSet_Ioi]
            refine (lintegral_congr fun s ↦ ?_).trans lintegral_zero |>.symm
            by_cases hs0 : 0 < s
            · have hnot : (t, s) ∉ S_K2 := fun h ↦ hball h.2.2.2.2.1
              simp [indicator_of_mem (show s ∈ Ioi 0 from hs0), K2, indicator_of_notMem hnot]
            · simp [indicator_of_notMem (fun h : s ∈ Ioi 0 ↦ hs0 h)]
        · rw [← lintegral_indicator measurableSet_Ioi]
          refine (lintegral_congr fun s ↦ ?_).trans lintegral_zero |>.symm
          by_cases hs0 : 0 < s
          · have hnot : (t, s) ∉ S_K2 := fun h ↦ hcut h.2.2.2.2.2
            simp [indicator_of_mem (show s ∈ Ioi 0 from hs0), K2, indicator_of_notMem hnot]
          · simp [indicator_of_notMem (fun h : s ∈ Ioi 0 ↦ hs0 h)]
      · simp only [indicator_of_notMem (fun h : t ∈ Ioo 0 (2 * r) ↦ ht2r h.2),
          indicator_of_mem (show t ∈ Ioi 0 from ht0)]
        rw [← lintegral_indicator measurableSet_Ioi]
        refine (lintegral_congr fun s ↦ ?_).trans lintegral_zero |>.symm
        by_cases hs0 : 0 < s
        · have hnot : (t, s) ∉ S_K2 := fun h ↦ ht2r h.2.1
          simp [indicator_of_mem (show s ∈ Ioi 0 from hs0), K2, indicator_of_notMem hnot]
        · simp [indicator_of_notMem (fun h : s ∈ Ioi 0 ↦ hs0 h)]
    · simp only [indicator_of_notMem (fun h : t ∈ Ioo 0 (2 * r) ↦ ht0 h.1),
        indicator_of_notMem (fun h : t ∈ Ioi 0 ↦ ht0 h)]
  rw [h_lhs, lintegral_lintegral_swap hK2_meas.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun s (hs0 : 0 < s) ↦ ?_
  by_cases hcut_s : ENNReal.ofReal s < cutTime I M p w
  · by_cases hs_ball : riemannianExp I M p (s • w) ∈ Metric.ball x (2 * r)
    · have hpt : ∀ t, K2 t s ≤
          (Ioo (0 : ℝ) (2 * r)).indicator (fun _ ↦ ENNReal.ofReal C *
            (ENNReal.ofReal (radialAreaDensity I M p w s) *
              g (riemannianExp I M p (s • w)))) t := fun t ↦ by
        by_cases hcond : (t, s) ∈ S_K2
        · dsimp only [K2]; rw [indicator_of_mem hcond]
          rcases hcond with ⟨ht0, ht2r, hts1, hts2, _, hcut_t⟩
          rw [indicator_of_mem (show t ∈ Ioo 0 (2 * r) from ⟨ht0, ht2r⟩)]
          have hbg := hanti ⟨hs0, hcut_s⟩ ⟨ht0, hcut_t⟩ hts2.le
          dsimp only at hbg
          have hms_s : 0 < modelSine (-κ) s := modelSine_pos hs0 fun h ↦ absurd h (by linarith)
          have hms_t : 0 < modelSine (-κ) t := modelSine_pos ht0 fun h ↦ absurd h (by linarith)
          have hAt_s : radialAreaDensity I M p w t ≤
              (modelSine (-κ) t / modelSine (-κ) s) ^ (d - 1) * radialAreaDensity I M p w s := by
            rw [div_le_div_iff₀ (pow_pos hms_t _) (pow_pos hms_s _)] at hbg
            rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hms_s _)]; linarith
          have hmod := modelSine_neg_div_pow_le (n := d) (by omega) hκ hs0 hts2.le
          have hts_pow : (t / s) ^ (d - 1) ≤ (2 : ℝ) ^ (d - 1) :=
            pow_le_pow_left₀ (div_nonneg ht0.le hs0.le)
              ((div_le_iff₀ hs0).mpr (by linarith)) _
          have hexp_le : Real.exp (((d : ℝ) - 1) * Real.sqrt κ * t) ≤
              Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r) := by
            refine Real.exp_le_exp.mpr ?_
            have hd1 : (0 : ℝ) ≤ ((d : ℝ) - 1) * Real.sqrt κ :=
              mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ d by omega)))
                (Real.sqrt_nonneg κ)
            nlinarith
          have hAt_C : radialAreaDensity I M p w t ≤ C * radialAreaDensity I M p w s :=
            hAt_s.trans (mul_le_mul_of_nonneg_right
              (hmod.trans (mul_le_mul hts_pow hexp_le
                (Real.exp_pos _).le (pow_nonneg zero_le_two _)))
              (radialAreaDensity_nonneg p w hs0.le))
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC_nn]
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hAt_C) bot_le
        · dsimp only [K2]; rw [indicator_of_notMem hcond]; exact bot_le
      calc ∫⁻ t in Ioi (0 : ℝ), K2 t s ∂volume
          ≤ ∫⁻ t in Ioi (0 : ℝ),
              (Ioo (0 : ℝ) (2 * r)).indicator (fun _ ↦ ENNReal.ofReal C *
                (ENNReal.ofReal (radialAreaDensity I M p w s) *
                  g (riemannianExp I M p (s • w)))) t ∂volume :=
            setLIntegral_mono' measurableSet_Ioi fun t _ ↦ hpt t
        _ ≤ ∫⁻ t, (Ioo (0 : ℝ) (2 * r)).indicator (fun _ ↦ ENNReal.ofReal C *
              (ENNReal.ofReal (radialAreaDensity I M p w s) *
                g (riemannianExp I M p (s • w)))) t ∂volume :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (2 * r) * (ENNReal.ofReal C *
              (ENNReal.ofReal (radialAreaDensity I M p w s) *
                g (riemannianExp I M p (s • w)))) := by
            rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
              sub_zero, mul_comm]
        _ = ENNReal.ofReal (radialAreaDensity I M p w s) *
              (ENNReal.ofReal C_ball *
                (Metric.ball x (2 * r)).indicator g (riemannianExp I M p (s • w))) := by
            rw [indicator_of_mem hs_ball, ← mul_assoc (ENNReal.ofReal (2 * r)) (ENNReal.ofReal C),
              ← ENNReal.ofReal_mul (by positivity),
              show 2 * r * C = C_ball by
                dsimp only [C, C_ball]
                rw [show 2 * r * (2 ^ (d - 1) * Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r)) =
                  (2 * 2 ^ (d - 1)) * r * Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r) by ring,
                  ← pow_succ', Nat.sub_add_cancel (by omega)]]
            exact mul_left_comm _ _ _
        _ = if ENNReal.ofReal s < cutTime I M p w
            then ENNReal.ofReal (radialAreaDensity I M p w s) *
              (ENNReal.ofReal C_ball *
                (Metric.ball x (2 * r)).indicator g (riemannianExp I M p (s • w)))
            else 0 := by
            simp [hcut_s]
    · have hzero : ∀ t, K2 t s = 0 := fun t ↦ by
        dsimp only [K2]; refine indicator_of_notMem ?_ _
        intro hmem
        rcases hmem with ⟨ht0, _, _, hts2, hball_t, hcut_t⟩
        dsimp only at ht0 hts2 hball_t hcut_t
        have hs_mem : s ∈ Icc 0 t := ⟨hs0.le, hts2.le⟩
        have ht_mem : t ∈ Icc 0 t := ⟨ht0.le, le_rfl⟩
        have hmin_t : dist p (riemannianExp I M p (t • w)) = ‖t • w‖ := by
          rw [dist_riemannianExp_smul_eq_of_lt_cutTime hw ht0 hcut_t, norm_smul,
            Real.norm_of_nonneg ht0.le, hw, mul_one]
        have hdist_st := dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc hmin_t hs_mem ht_mem
        rw [hw, mul_one, abs_sub_comm, abs_of_pos (sub_pos.mpr hts2)] at hdist_st
        have hdist_x : dist (riemannianExp I M p (s • w)) x < 2 * r := by
          calc dist (riemannianExp I M p (s • w)) x
              ≤ dist (riemannianExp I M p (s • w)) (riemannianExp I M p (t • w)) +
                  dist (riemannianExp I M p (t • w)) x := dist_triangle _ _ _
            _ < (t - s) + r := by rw [hdist_st]; linarith [mem_ball.mp hball_t]
            _ < 2 * r := by linarith
        exact hs_ball (mem_ball.mpr hdist_x)
      simp [hzero]
  · have hzero : ∀ t, K2 t s = 0 := fun t ↦ by
      dsimp only [K2]; refine indicator_of_notMem ?_ _
      intro hmem; rcases hmem with ⟨ht0, _, _, hts2, _, hcut_t⟩
      dsimp only at ht0 hts2 hcut_t
      exact hcut_s (((ENNReal.ofReal_lt_ofReal_iff ht0).mpr hts2).trans hcut_t)
    simp [hzero]

end GeodesicSegment

/-! ### 3. Local `(1, 1)`- and `(2, 2)`-Poincaré inequalities on geodesic balls -/

section LocalPoincare

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem continuous_riemannianExp_ray (p : M) (v : TangentSpace I p) :
    Continuous fun s : ℝ ↦ riemannianExp I M p (s • v) :=
  ((by rw [← contMDiffOn_univ, ← expDomain_eq_univ_of_completeSpace p]
       exact contMDiffOn_riemannianExp p :
      ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p)).continuous).comp
    (continuous_id.smul continuous_const)

private theorem abs_sub_le_integral_mgradient_along_ray {p : M} {v : TangentSpace I p}
    (hv : ‖v‖ = 1) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) {t : ℝ} (ht : 0 ≤ t) :
    |f p - f (riemannianExp I M p (t • v))| ≤
      ∫ s in (0 : ℝ)..t, ‖mgradient I f (riemannianExp I M p (s • v))‖ := by
  have hexp_univ : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
  have hgeo_univ : geodesicInterval I M p v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hexp_univ, preimage_univ]
  let γ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  have hγ_eq : γ = maximalGeodesic I M p v := funext fun s ↦ riemannianExp_smul p v s
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
    have hexp_sm : ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) := by
      rw [← contMDiffOn_univ, ← hexp_univ]; exact contMDiffOn_riemannianExp p
    exact hexp_sm.comp (contMDiff_id.smul contMDiff_const)
  have hderiv : ∀ s : ℝ, HasDerivAt (f ∘ γ)
      (⟪mgradient I f (γ s), curveVelocity I γ s⟫_ℝ) s := fun s ↦ by
    rw [inner_mgradient]
    exact hasDerivAt_comp_curve (hf.mdifferentiable (by simp) (γ s))
      (hasMFDerivAt_curveVelocity (hγ_smooth.mdifferentiable (by simp) s))
  have hspeed : ∀ s : ℝ, ‖curveVelocity I γ s‖ = 1 := fun s ↦ by
    have h1 := norm_curveVelocityWithin_maximalGeodesic (I := I) (p := p) (v := v)
      (hgeo_univ ▸ mem_univ s)
    rw [hgeo_univ, curveVelocityWithin_univ, ← hγ_eq] at h1
    exact h1.trans hv
  have hbound : ∀ s : ℝ, |⟪mgradient I f (γ s), curveVelocity I γ s⟫_ℝ| ≤
      ‖mgradient I f (γ s)‖ := fun s ↦ by
    calc |⟪mgradient I f (γ s), curveVelocity I γ s⟫_ℝ|
        ≤ ‖mgradient I f (γ s)‖ * ‖curveVelocity I γ s‖ := abs_real_inner_le_norm _ _
      _ = ‖mgradient I f (γ s)‖ := by rw [hspeed s, mul_one]
  have hcont_g : Continuous fun s ↦ ‖mgradient I f (γ s)‖ :=
    (continuous_norm_mgradient hf).comp hγ_smooth.continuous
  have hcont_d : Continuous fun s ↦ ⟪mgradient I f (γ s), curveVelocity I γ s⟫_ℝ := by
    have h2 : Continuous fun s ↦ deriv (f ∘ γ) s := by
      have hcomp : ContDiff ℝ 1 (f ∘ γ) := by
        rw [← contMDiff_iff_contDiff]; exact hf.comp (hγ_smooth.of_le (by simp))
      exact hcomp.continuous_deriv le_rfl
    exact h2.congr fun s ↦ (hderiv s).deriv
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    (hcont_d.intervalIntegrable 0 t)
  rw [Function.comp_apply, Function.comp_apply, show γ 0 = p by simp [γ]] at hsub
  calc |f p - f (γ t)|
      = |∫ s in (0 : ℝ)..t, ⟪mgradient I f (γ s), curveVelocity I γ s⟫_ℝ| := by
        rw [abs_sub_comm, hsub]
    _ ≤ ∫ s in (0 : ℝ)..t, |⟪mgradient I f (γ s), curveVelocity I γ s⟫_ℝ| :=
        intervalIntegral.abs_integral_le_integral_abs ht
    _ ≤ ∫ s in (0 : ℝ)..t, ‖mgradient I f (γ s)‖ :=
        intervalIntegral.integral_mono_on ht (hcont_d.abs.intervalIntegrable 0 t)
          (hcont_g.intervalIntegrable 0 t) fun s _ ↦ hbound s

private theorem abs_sub_le_lintegral_mgradient_along_ray {p : M} {v : TangentSpace I p}
    (hv : ‖v‖ = 1) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal |f p - f (riemannianExp I M p (t • v))| ≤
      ∫⁻ s in Ioo (0 : ℝ) t,
        ENNReal.ofReal ‖mgradient I f (riemannianExp I M p (s • v))‖ ∂volume := by
  have hcont_g : Continuous fun s ↦ ‖mgradient I f (riemannianExp I M p (s • v))‖ :=
    (continuous_norm_mgradient hf).comp (continuous_riemannianExp_ray p v)
  calc ENNReal.ofReal |f p - f (riemannianExp I M p (t • v))|
      ≤ ENNReal.ofReal
          (∫ s in (0 : ℝ)..t, ‖mgradient I f (riemannianExp I M p (s • v))‖) :=
        ENNReal.ofReal_le_ofReal (abs_sub_le_integral_mgradient_along_ray hv hf ht)
    _ = ∫⁻ s in Ioc (0 : ℝ) t,
          ENNReal.ofReal ‖mgradient I f (riemannianExp I M p (s • v))‖ ∂volume := by
        rw [intervalIntegral.integral_of_le ht,
          ofReal_integral_eq_lintegral_ofReal (hcont_g.continuousOn.intervalIntegrable_of_Icc ht).1
            (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ norm_nonneg _)]
    _ = ∫⁻ s in Ioo (0 : ℝ) t,
          ENNReal.ofReal ‖mgradient I f (riemannianExp I M p (s • v))‖ ∂volume := by
        rw [restrict_Ioo_eq_restrict_Ioc]

private theorem sq_sub_le_mul_lintegral_sq_mgradient_along_ray {p : M} {v : TangentSpace I p}
    (hv : ‖v‖ = 1) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal ((f p - f (riemannianExp I M p (t • v))) ^ 2) ≤
      ENNReal.ofReal t * ∫⁻ s in Ioo (0 : ℝ) t,
        ENNReal.ofReal (‖mgradient I f (riemannianExp I M p (s • v))‖ ^ 2) ∂volume := by
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  have hcont_g : Continuous fun s ↦ ‖mgradient I f (riemannianExp I M p (s • v))‖ :=
    (continuous_norm_mgradient hf).comp (continuous_riemannianExp_ray p v)
  have hcont_g2 : Continuous fun s ↦ ‖mgradient I f (riemannianExp I M p (s • v))‖ ^ 2 :=
    hcont_g.pow 2
  have hfin : volume (Ioc (0 : ℝ) t) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hsq_int :
      (∫ s in (0 : ℝ)..t, ‖mgradient I f (riemannianExp I M p (s • v))‖) ^ 2 ≤
        t * ∫ s in Ioc (0 : ℝ) t,
          ‖mgradient I f (riemannianExp I M p (s • v))‖ ^ 2 ∂volume := by
    rw [intervalIntegral.integral_of_le ht]
    have hcs := sq_integral_le_mul_integral_sq (volume.restrict (Ioc (0 : ℝ) t))
      (fun _ ↦ norm_nonneg _) hcont_g.aestronglyMeasurable
      ((hcont_g2.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal ht, mul_comm] at hcs
    exact hcs
  have hsq_sub : (f p - f (riemannianExp I M p (t • v))) ^ 2 ≤
      t * ∫ s in Ioc (0 : ℝ) t,
        ‖mgradient I f (riemannianExp I M p (s • v))‖ ^ 2 ∂volume := by
    calc (f p - f (riemannianExp I M p (t • v))) ^ 2
        = |f p - f (riemannianExp I M p (t • v))| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ s in (0 : ℝ)..t, ‖mgradient I f (riemannianExp I M p (s • v))‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_integral_mgradient_along_ray hv hf ht) 2
      _ ≤ t * ∫ s in Ioc (0 : ℝ) t,
            ‖mgradient I f (riemannianExp I M p (s • v))‖ ^ 2 ∂volume :=
          hsq_int
  calc ENNReal.ofReal ((f p - f (riemannianExp I M p (t • v))) ^ 2)
      ≤ ENNReal.ofReal (t * ∫ s in Ioc (0 : ℝ) t,
          ‖mgradient I f (riemannianExp I M p (s • v))‖ ^ 2 ∂volume) :=
        ENNReal.ofReal_le_ofReal hsq_sub
    _ = ENNReal.ofReal t * ∫⁻ s in Ioo (0 : ℝ) t,
          ENNReal.ofReal (‖mgradient I f (riemannianExp I M p (s • v))‖ ^ 2) ∂volume := by
        rw [ENNReal.ofReal_mul ht, ofReal_integral_eq_lintegral_ofReal
          (hcont_g2.continuousOn.intervalIntegrable_of_Icc ht).1
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ ↦ sq_nonneg _),
          restrict_Ioo_eq_restrict_Ioc]

private def midSet (p q : M) (t : ℝ) : Set M :=
  {y : M | dist p y = t * dist p q ∧ dist y q = (1 - t) * dist p q}

private def segVal (g : M → ℝ≥0∞) (p q : M) (t : ℝ) : ℝ≥0∞ :=
  ⨆ y ∈ midSet p q t, g y

private def halfSegKernel (x : M) (r : ℝ) (g : M → ℝ≥0∞) (p q : M) : ℝ≥0∞ :=
  (Metric.ball x r ×ˢ Metric.ball x r).indicator
    (fun pq : M × M ↦ ENNReal.ofReal (dist pq.1 pq.2) *
      ∫⁻ t in Ioo (1 / 2 : ℝ) 1, segVal g pq.1 pq.2 t ∂volume) (p, q)

omit [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem midSet_symm (p q : M) (t : ℝ) : midSet q p t = midSet p q (1 - t) := by
  ext y; simp only [midSet, mem_ofPred_eq, dist_comm, sub_sub_cancel]; tauto

omit [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem segVal_symm (g : M → ℝ≥0∞) (p q : M) (t : ℝ) :
    segVal g q p t = segVal g p q (1 - t) := by
  rw [segVal, midSet_symm, segVal]

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
include I in
private theorem midSet_nonempty (p q : M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (midSet p q t).Nonempty := by
  obtain ⟨w, hw_exp, hw_norm⟩ :=
    exists_riemannianExp_eq_and_norm_eq_dist (expDomain_eq_univ_of_completeSpace (I := I) p) q
  have hmin : dist p (riemannianExp I M p w) = ‖w‖ := by rw [hw_exp, hw_norm]
  refine ⟨riemannianExp I M p (t • w), ?_, ?_⟩
  · have h := dist_riemannianExp_smul_riemannianExp_smul (I := I) (p := p) (v := w)
      hmin.ge (left_mem_Icc.mpr zero_le_one) ht
    simpa [abs_of_nonneg ht.1, hw_norm] using h
  · have h := dist_riemannianExp_smul_riemannianExp_smul (I := I) (p := p) (v := w)
      hmin.ge ht (right_mem_Icc.mpr zero_le_one)
    rw [one_smul, hw_exp, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2), hw_norm] at h
    exact h

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem midSet_eq_singleton_of_notMem_cutLocus {p q : M}
    {w : TangentSpace I p} (hw : w ∈ cutDomain I M p) (hq : riemannianExp I M p w = q)
    (hpq : p ≠ q) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    midSet p q t = {riemannianExp I M p (t • w)} := by
  ext y; constructor
  · rintro ⟨hpy, hyq⟩
    have hw_norm : ‖w‖ = dist p q := by
      rw [← dist_riemannianExp_eq_norm_of_mem_cutDomain hw, hq]
    have hL_pos : 0 < dist p q := dist_pos.mpr hpq
    obtain ⟨u₁, hu₁_exp, hu₁_norm⟩ :=
      exists_riemannianExp_eq_and_norm_eq_dist (expDomain_eq_univ_of_completeSpace (I := I) p) y
    obtain ⟨u₂, hu₂_exp, hu₂_norm⟩ :=
      exists_riemannianExp_eq_and_norm_eq_dist (expDomain_eq_univ_of_completeSpace (I := I) y) q
    have hu₁_pos : 0 < ‖u₁‖ := by rw [hu₁_norm, hpy]; exact mul_pos ht.1 hL_pos
    have hu₂_pos : 0 < ‖u₂‖ := by
      rw [hu₂_norm, hyq]; exact mul_pos (sub_pos.mpr ht.2) hL_pos
    let v₁ := ‖u₁‖⁻¹ • u₁
    have hv₁ : ‖v₁‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hu₁_pos)
    have hu₁_eq : ‖u₁‖ • v₁ = u₁ := smul_inv_smul₀ hu₁_pos.ne' u₁
    have hgeo : ∀ (a : M) (u : TangentSpace I a), geodesicInterval I M a u = univ :=
      fun a u ↦ by
        rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace,
          preimage_univ]
    have hγy : maximalGeodesic I M p v₁ ‖u₁‖ = y := by
      rw [← riemannianExp_smul, hu₁_eq, hu₁_exp]
    let Vy : TangentSpace I y := hγy ▸
      curveVelocityWithin I (maximalGeodesic I M p v₁) (geodesicInterval I M p v₁) ‖u₁‖
    have hVy_norm : ‖Vy‖ = 1 := by
      have hnc : ∀ {q₁ q₂ : M} (h : q₁ = q₂) (u : TangentSpace I q₁),
          ‖(h ▸ u : TangentSpace I q₂)‖ = ‖u‖ := fun {q₁ q₂} h _ ↦ by subst h; rfl
      exact (hnc hγy _).trans (by
        simpa [hv₁] using norm_curveVelocityWithin_maximalGeodesic (I := I) (p := p) (v := v₁)
          (hgeo p v₁ ▸ mem_univ ‖u₁‖))
    have hback : riemannianExp I M y ((-‖u₁‖) • Vy) = p := by
      have hf := maximalGeodesic_add (I := I) (p := p) (v := v₁) (t := ‖u₁‖)
        (s := -‖u₁‖) (hgeo p v₁ ▸ mem_univ _) (hgeo p v₁ ▸ mem_univ _)
      rw [add_neg_cancel, maximalGeodesic_zero, maximalGeodesic_cast_eq hγy] at hf
      rw [riemannianExp_smul, ← hf]
    have hsame : SameRay ℝ ((-‖u₁‖) • Vy) (-u₂) := by
      by_contra hnot
      have hlt := dist_riemannianExp_lt_norm_add_norm
        (expDomain_eq_univ_of_completeSpace (I := I) y ▸ mem_univ ((-‖u₁‖) • Vy))
        (expDomain_eq_univ_of_completeSpace (I := I) y ▸ mem_univ u₂) hnot
      rw [hback, hu₂_exp, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hu₁_pos, hVy_norm,
        mul_one, hu₁_norm, hu₂_norm, hpy, hyq] at hlt
      linarith
    have hu₂_eq : u₂ = ‖u₂‖ • Vy := by
      rw [show (-‖u₁‖) • Vy = ‖u₁‖ • (-Vy) by rw [smul_neg, neg_smul]] at hsame
      have h1 := hsame.pos_smul_left (inv_pos.mpr hu₁_pos)
      rw [smul_smul, inv_mul_cancel₀ hu₁_pos.ne', one_smul, sameRay_neg_iff] at h1
      rcases h1 with h0 | h0 | ⟨r₁, r₂, hr₁, hr₂, hre⟩
      · exact absurd (h0 ▸ hVy_norm) (by norm_num)
      · exact absurd (h0 ▸ hu₂_pos) (by simp)
      · have hnr : r₁ = r₂ * ‖u₂‖ := by
          simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hr₁, abs_of_pos hr₂, hVy_norm] using
            congrArg norm hre
        rw [hnr, mul_smul] at hre
        exact (smul_right_injective _ hr₂.ne' hre).symm
    have hsum_norm : ‖u₁‖ + ‖u₂‖ = dist p q := by
      rw [hu₁_norm, hu₂_norm, hpy, hyq]; ring
    have hexp_q : riemannianExp I M p (dist p q • v₁) = q := by
      have hf := maximalGeodesic_add (I := I) (p := p) (v := v₁) (t := ‖u₁‖)
        (s := ‖u₂‖) (hgeo p v₁ ▸ mem_univ _) (hgeo p v₁ ▸ mem_univ _)
      rw [hsum_norm, maximalGeodesic_cast_eq hγy] at hf
      rw [riemannianExp_smul, hf, ← riemannianExp_smul, ← hu₂_eq, hu₂_exp]
    have hmin₂ : dist p (riemannianExp I M p (dist p q • v₁)) = ‖dist p q • v₁‖ := by
      rw [hexp_q, norm_smul, Real.norm_of_nonneg hL_pos.le, hv₁, mul_one]
    have hw_eq : w = dist p q • v₁ :=
      eq_of_mem_cutDomain_of_riemannianExp_eq hw (hq.trans hexp_q.symm) hmin₂
    have htu : t • w = u₁ := by
      rw [hw_eq, smul_smul, ← hpy, ← hu₁_norm, hu₁_eq]
    rw [mem_singleton_iff, htu, hu₁_exp]
  · intro hy; rw [mem_singleton_iff.mp hy]
    have hmin_w : dist p (riemannianExp I M p w) = ‖w‖ :=
      dist_riemannianExp_eq_norm_of_mem_cutDomain hw
    have hdist_pq : dist p q = ‖w‖ := hq ▸ hmin_w
    refine ⟨?_, ?_⟩
    · have h := dist_riemannianExp_smul_riemannianExp_smul (I := I) (p := p) (v := w)
        hmin_w.ge (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self ht)
      simpa [hq, abs_of_nonneg ht.1.le, ← hdist_pq] using h
    · have h := dist_riemannianExp_smul_riemannianExp_smul (I := I) (p := p) (v := w)
        hmin_w.ge (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr zero_le_one)
      rw [one_smul, hq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2.le), ← hdist_pq] at h
      exact h

variable [MeasurableSpace M] [BorelSpace M]

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
include I in
private theorem measurable_halfSegKernel (x : M) {r : ℝ} (hr : 0 < r)
    {g : M → ℝ≥0∞} (hg : Continuous g) :
    Measurable (Function.uncurry (halfSegKernel x r g)) := by
  have : ProperSpace M := properSpace_of_completeSpace I
  let B := Metric.ball x r
  let K₀ := Metric.closedBall x (3 * r)
  have hK₀_comp : IsCompact K₀ := isCompact_closedBall x (3 * r)
  have : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀_comp
  let U : Set ((M × M) × ℝ) := (B ×ˢ B) ×ˢ Ioo (1 / 2 : ℝ) 1
  let Φ : (M × M) × ℝ → ℝ≥0∞ := U.indicator fun pqt ↦ segVal g pqt.1.1 pqt.1.2 pqt.2
  have hΦ_meas : Measurable Φ := by
    refine measurable_of_Ici fun c ↦ ?_
    rcases eq_or_ne c 0 with rfl | hc0
    · rw [show Φ ⁻¹' Ici 0 = univ by ext; simp]
      exact MeasurableSet.univ
    · have hc_pos : 0 < c := pos_iff_ne_zero.mpr hc0
      let S : Set (((M × M) × ℝ) × K₀) :=
        {z | dist z.1.1.1 z.2.val = z.1.2 * dist z.1.1.1 z.1.1.2 ∧
          dist z.2.val z.1.1.2 = (1 - z.1.2) * dist z.1.1.1 z.1.1.2 ∧ c ≤ g z.2.val}
      have hS_closed : IsClosed S := by
        have h1 : Continuous fun z : ((M × M) × ℝ) × K₀ ↦ dist z.1.1.1 z.2.val :=
          continuous_fst.fst.fst.dist (continuous_subtypeVal.comp continuous_snd)
        have h2 : Continuous fun z : ((M × M) × ℝ) × K₀ ↦
            z.1.2 * dist z.1.1.1 z.1.1.2 :=
          continuous_fst.snd.mul (continuous_fst.fst.fst.dist continuous_fst.fst.snd)
        have h3 : Continuous fun z : ((M × M) × ℝ) × K₀ ↦ dist z.2.val z.1.1.2 :=
          (continuous_subtypeVal.comp continuous_snd).dist continuous_fst.fst.snd
        have h4 : Continuous fun z : ((M × M) × ℝ) × K₀ ↦
            (1 - z.1.2) * dist z.1.1.1 z.1.1.2 :=
          (continuous_const.sub continuous_fst.snd).mul
            (continuous_fst.fst.fst.dist continuous_fst.fst.snd)
        exact (isClosed_eq h1 h2).inter ((isClosed_eq h3 h4).inter
          (isClosed_Ici.preimage (hg.comp (continuous_subtypeVal.comp continuous_snd))))
      have hfst_closed : IsClosed (Prod.fst '' S) :=
        isClosedMap_fst_of_compactSpace S hS_closed
      have hU_open : IsOpen U := (Metric.isOpen_ball.prod Metric.isOpen_ball).prod isOpen_Ioo
      have heq : Φ ⁻¹' Ici c = U ∩ Prod.fst '' S := by
        ext pqt; simp only [mem_preimage, mem_Ici, mem_inter_iff, Φ, U]
        constructor
        · intro hle
          have hpqt : pqt ∈ (B ×ˢ B) ×ˢ Ioo (1 / 2 : ℝ) 1 := by
            by_contra hnot
            rw [indicator_of_notMem hnot] at hle
            exact absurd (hc_pos.trans_le hle) (lt_irrefl 0)
          rw [indicator_of_mem hpqt] at hle
          refine ⟨hpqt, ?_⟩
          have hne := midSet_nonempty (I := I) pqt.1.1 pqt.1.2
            ⟨by linarith [hpqt.2.1], hpqt.2.2.le⟩
          have hsub : midSet pqt.1.1 pqt.1.2 pqt.2 ⊆ K₀ := fun y hy ↦ by
            have hlt_pq : dist pqt.1.1 pqt.1.2 < 2 * r := by
              calc dist pqt.1.1 pqt.1.2 ≤ dist pqt.1.1 x + dist x pqt.1.2 := dist_triangle _ _ _
                _ < r + r := add_lt_add (mem_ball.mp hpqt.1.1) (mem_ball'.mp hpqt.1.2)
                _ = 2 * r := by ring
            have hlt_py : dist pqt.1.1 y < 2 * r := by
              rw [hy.1]
              nlinarith [hpqt.2.1, hpqt.2.2, dist_nonneg (x := pqt.1.1) (y := pqt.1.2)]
            have hlt_xy : dist y x < 3 * r := by
              calc dist y x ≤ dist y pqt.1.1 + dist pqt.1.1 x := dist_triangle _ _ _
                _ < 2 * r + r := add_lt_add (by rw [dist_comm]; exact hlt_py)
                    (mem_ball.mp hpqt.1.1)
                _ = 3 * r := by ring
            exact mem_closedBall.mpr hlt_xy.le
          have hms_closed : IsClosed (midSet pqt.1.1 pqt.1.2 pqt.2) :=
            (isClosed_eq (continuous_const.dist continuous_id) continuous_const).inter
              (isClosed_eq (continuous_id.dist continuous_const) continuous_const)
          have hms_comp : IsCompact (midSet pqt.1.1 pqt.1.2 pqt.2) :=
            hK₀_comp.of_isClosed_subset hms_closed hsub
          obtain ⟨y, hy_mem, hy_sup⟩ := (hms_comp.image hg).sSup_mem (hne.image g)
          have hseg_eq : sSup (g '' midSet pqt.1.1 pqt.1.2 pqt.2) =
              segVal g pqt.1.1 pqt.1.2 pqt.2 := by
            rw [segVal, sSup_image]
          refine ⟨⟨pqt, ⟨y, hsub hy_mem⟩⟩, ⟨hy_mem.1, hy_mem.2, ?_⟩, rfl⟩
          exact hle.trans (hseg_eq ▸ hy_sup.symm).le
        · rintro ⟨hpqt, ⟨⟨_, y⟩, hyS, rfl⟩⟩
          rw [indicator_of_mem hpqt]
          exact hyS.2.2.trans (le_iSup₂ (f := fun z _ ↦ g z) y.val ⟨hyS.1, hyS.2.1⟩)
      rw [heq]
      exact hU_open.measurableSet.inter hfst_closed.measurableSet
  have hker_eq : Function.uncurry (halfSegKernel x r g) =
      (B ×ˢ B).indicator (fun pq : M × M ↦ ENNReal.ofReal (dist pq.1 pq.2) *
        ∫⁻ t in Ioo (1 / 2 : ℝ) 1, Φ (pq, t) ∂volume) := by
    ext ⟨p, q⟩
    dsimp only [Function.uncurry_apply_pair, halfSegKernel]
    by_cases hpq : (p, q) ∈ B ×ˢ B
    · rw [indicator_of_mem hpq, indicator_of_mem hpq]
      congr 1; refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      dsimp only [Φ]; rw [indicator_of_mem (mk_mem_prod hpq ht)]
    · rw [indicator_of_notMem hpq, indicator_of_notMem hpq]
  rw [hker_eq]
  refine Measurable.indicator ?_ (Metric.isOpen_ball.prod Metric.isOpen_ball).measurableSet
  exact (ENNReal.continuous_ofReal.measurable.comp continuous_dist.measurable).mul
    (hΦ_meas.lintegral_prod_right' (ν := volume.restrict (Ioo (1 / 2 : ℝ) 1)))

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem halfSegKernel_eq_lintegral_ray (x : M) (r : ℝ) {g : M → ℝ≥0∞}
    (hg : Measurable g) {p q : M} (hp : p ∈ Metric.ball x r) (hq : q ∈ Metric.ball x r)
    {w : TangentSpace I p} (hw : w ∈ cutDomain I M p) (hexp : riemannianExp I M p w = q)
    (hpq : p ≠ q) :
    let L := ‖w‖
    let v := L⁻¹ • w
    halfSegKernel x r g p q =
      ∫⁻ s in Ioo (L / 2) L, g (riemannianExp I M p (s • v)) ∂volume := by
  intro L v
  have hγ_meas : Measurable fun s : ℝ ↦ g (riemannianExp I M p (s • v)) :=
    hg.comp (continuous_riemannianExp_ray p v).measurable
  have hL_eq : dist p q = L := by rw [← hexp, dist_riemannianExp_eq_norm_of_mem_cutDomain hw]
  have hL_pos : 0 < L := hL_eq ▸ dist_pos.mpr hpq
  have hcongr : ∫⁻ t in Ioo (1 / 2 : ℝ) 1, segVal g p q t ∂volume =
      ∫⁻ t in Ioo (1 / 2 : ℝ) 1, g (riemannianExp I M p ((t * L) • v)) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [segVal, midSet_eq_singleton_of_notMem_cutLocus hw hexp hpq ⟨by linarith [ht.1], ht.2⟩]
    simp [v, smul_smul, mul_assoc, mul_inv_cancel₀ hL_pos.ne']
  rw [halfSegKernel, indicator_of_mem (mk_mem_prod hp hq), hL_eq, hcongr,
    lintegral_Ioo_comp_mul_right hL_pos _ hγ_meas]
  simp [div_eq_inv_mul]

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem halfSegKernel_symm_eq_lintegral_ray (x : M) (r : ℝ) {g : M → ℝ≥0∞}
    (hg : Measurable g) {p q : M} (hp : p ∈ Metric.ball x r) (hq : q ∈ Metric.ball x r)
    {w : TangentSpace I p} (hw : w ∈ cutDomain I M p) (hexp : riemannianExp I M p w = q)
    (hpq : p ≠ q) :
    let L := ‖w‖
    let v := L⁻¹ • w
    halfSegKernel x r g q p =
      ∫⁻ s in Ioo (0 : ℝ) (L / 2), g (riemannianExp I M p (s • v)) ∂volume := by
  intro L v
  have hγ_meas : Measurable fun s : ℝ ↦ g (riemannianExp I M p (s • v)) :=
    hg.comp (continuous_riemannianExp_ray p v).measurable
  have hL_eq : dist q p = L := by
    rw [dist_comm, ← hexp, dist_riemannianExp_eq_norm_of_mem_cutDomain hw]
  have hL_pos : 0 < L := hL_eq ▸ dist_pos.mpr hpq.symm
  have hsub_eq : ∫⁻ t in Ioo (1 / 2 : ℝ) 1, segVal g q p t ∂volume =
      ∫⁻ u in Ioo (0 : ℝ) (1 / 2), g (riemannianExp I M p ((u * L) • v)) ∂volume := by
    have h1 : ∫⁻ t in Ioo (1 / 2 : ℝ) 1, segVal g q p t ∂volume =
        ∫⁻ t in Ioo (1 / 2 : ℝ) 1,
          g (riemannianExp I M p (((1 - t) * L) • v)) ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [segVal_symm, segVal, midSet_eq_singleton_of_notMem_cutLocus hw hexp hpq
        ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      simp [v, smul_smul, mul_assoc, mul_inv_cancel₀ hL_pos.ne']
    rw [h1, ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    have hmp : ∫⁻ t, (Ioo (0 : ℝ) (1 / 2)).indicator
          (fun u ↦ g (riemannianExp I M p ((u * L) • v))) (1 - t) ∂volume =
        ∫⁻ u, (Ioo (0 : ℝ) (1 / 2)).indicator
          (fun u ↦ g (riemannianExp I M p ((u * L) • v))) u ∂volume :=
      (volume.measurePreserving_sub_left 1).lintegral_comp
        ((hγ_meas.comp (measurable_mul_const L)).indicator measurableSet_Ioo)
    rw [← hmp]
    congr 1; ext t; by_cases ht : t ∈ Ioo (1 / 2 : ℝ) 1
    · have h1t : 1 - t ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [indicator_of_mem ht, indicator_of_mem h1t]
    · have hnot : 1 - t ∉ Ioo (0 : ℝ) (1 / 2) :=
        fun h ↦ ht ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [indicator_of_notMem ht, indicator_of_notMem hnot]
  rw [halfSegKernel, indicator_of_mem (mk_mem_prod hq hp), hL_eq, hsub_eq,
    lintegral_Ioo_comp_mul_right hL_pos _ hγ_meas]
  simp [div_eq_inv_mul]

variable [LindelofSpace M]

private theorem lintegral_halfSegKernel_ball_le (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ}
    (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {g : M → ℝ≥0∞} (hg_cont : Continuous g) (x : M) {r : ℝ} (hr : 0 < r) :
    let d := Module.finrank ℝ E
    let μ := TauCeti.riemannianVolume I M
    ∫⁻ p in Metric.ball x r,
        ∫⁻ q in Metric.ball x r, halfSegKernel x r g p q ∂μ ∂μ ≤
      μ (Metric.ball x r) *
        ENNReal.ofReal (2 ^ d * r * Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r)) *
        ∫⁻ y in Metric.ball x (2 * r), g y ∂μ := by
  intro d μ
  have hsingle : ∀ p ∈ Metric.ball x r,
      ∫⁻ q in Metric.ball x r, halfSegKernel x r g p q ∂μ ≤
        ENNReal.ofReal (2 ^ d * r * Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r)) *
          ∫⁻ y in Metric.ball x (2 * r), g y ∂μ := fun p hp ↦ by
    have hmeas_q : Measurable fun q : M ↦ (Metric.ball x r).indicator (halfSegKernel x r g p) q :=
      ((measurable_halfSegKernel (I := I) x hr hg_cont).comp
        (measurable_const.prodMk measurable_id)).indicator Metric.isOpen_ball.measurableSet
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
      lintegral_riemannianVolume_eq_polar (I := I) (by omega) p hmeas_q]
    refine (lintegral_mono fun v ↦ ?_).trans
      (lintegral_segment_half_ball_le hdim hκ hRic hg_cont.measurable x hr p)
    set e := tangentEquivEuclidean (I := I) p
    set w := e v.val
    have hw : ‖w‖ = 1 := by
      rw [show w = e v.val from rfl, e.norm_map, mem_sphere_zero_iff_norm.mp v.property]
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun t ↦ ?_
    by_cases ht0 : 0 < t
    · rw [indicator_of_mem (show t ∈ Ioi 0 from ht0)]
      split_ifs with hcut
      · by_cases hball_t : riemannianExp I M p (t • w) ∈ Metric.ball x r
        · have ht2r : t < 2 * r := by
            have hdist_t : dist p (riemannianExp I M p (t • w)) = t :=
              dist_riemannianExp_smul_eq_of_lt_cutTime hw ht0 hcut
            calc t = dist p (riemannianExp I M p (t • w)) := hdist_t.symm
              _ ≤ dist p x + dist x (riemannianExp I M p (t • w)) := dist_triangle _ _ _
              _ < r + r := add_lt_add (mem_ball.mp hp) (mem_ball'.mp hball_t)
              _ = 2 * r := by ring
          have hmem_cd : t • w ∈ cutDomain I M p := Or.inr (by
            rw [norm_smul, Real.norm_of_nonneg ht0.le, hw, mul_one,
              show t⁻¹ • (t • w) = w by rw [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]]
            exact hcut)
          have hpq : p ≠ riemannianExp I M p (t • w) := by
            intro h
            have h0 := dist_riemannianExp_smul_eq_of_lt_cutTime hw ht0 hcut
            rw [← h, dist_self] at h0; linarith
          have hker_ray := halfSegKernel_eq_lintegral_ray x r hg_cont.measurable hp hball_t hmem_cd
            rfl hpq
          have hL : ‖t • w‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht0.le, hw, mul_one]
          have hv_eq : (‖t • w‖)⁻¹ • (t • w) = w := by
            rw [hL, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
          dsimp only at hker_ray
          rw [hv_eq, hL] at hker_ray
          simp only [indicator_of_mem (show t ∈ Ioo 0 (2 * r) from ⟨ht0, ht2r⟩),
            hcut, ↓reduceIte, indicator_of_mem hball_t, hker_ray]
          exact le_refl _
        · simp [indicator_of_notMem hball_t]
      · exact bot_le
    · simp [indicator_of_notMem (fun h : t ∈ Ioi 0 ↦ ht0 h),
        indicator_of_notMem (fun h : t ∈ Ioo 0 (2 * r) ↦ ht0 h.1)]
  calc ∫⁻ p in Metric.ball x r, ∫⁻ q in Metric.ball x r, halfSegKernel x r g p q ∂μ ∂μ
      ≤ ∫⁻ _ in Metric.ball x r,
          ENNReal.ofReal (2 ^ d * r * Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r)) *
            ∫⁻ y in Metric.ball x (2 * r), g y ∂μ ∂μ :=
        setLIntegral_mono' Metric.isOpen_ball.measurableSet hsingle
    _ = μ (Metric.ball x r) *
          (ENNReal.ofReal (2 ^ d * r * Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r)) *
            ∫⁻ y in Metric.ball x (2 * r), g y ∂μ) :=
        (setLIntegral_const _ _).trans (mul_comm _ _)
    _ = _ := by rw [← mul_assoc]

private theorem lintegral_double_halfSegKernel_sum_le (hdim : 2 ≤ Module.finrank ℝ E)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {g : M → ℝ≥0∞} (hg_cont : Continuous g) (x : M) {r : ℝ} (hr : 0 < r) :
    let d := Module.finrank ℝ E
    let μ := TauCeti.riemannianVolume I M
    let B := Metric.ball x r
    ∫⁻ p in B,
        ∫⁻ q in B, (halfSegKernel x r g q p + halfSegKernel x r g p q) ∂μ ∂μ ≤
      2 * (μ B * ENNReal.ofReal (2 ^ d * r * Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r)) *
        ∫⁻ y in Metric.ball x (2 * r), g y ∂μ) := by
  intro d μ B
  have : ProperSpace M := properSpace_of_completeSpace I
  have hB_lt : μ B < ⊤ := measure_ball_lt_top
  have hm1 : Measurable fun pq : M × M ↦ halfSegKernel x r g pq.2 pq.1 :=
    (measurable_halfSegKernel (I := I) x hr hg_cont).comp measurable_swap
  have hm_int : Measurable fun p : M ↦ ∫⁻ q in B, halfSegKernel x r g q p ∂μ :=
    hm1.lintegral_prod_right' (ν := μ.restrict B)
  have hsplit :
      ∫⁻ p in B,
          ∫⁻ q in B, (halfSegKernel x r g q p + halfSegKernel x r g p q) ∂μ ∂μ =
      (∫⁻ p in B, ∫⁻ q in B, halfSegKernel x r g q p ∂μ ∂μ) +
        (∫⁻ p in B, ∫⁻ q in B, halfSegKernel x r g p q ∂μ ∂μ) := by
    have h1 : ∀ p, ∫⁻ q in B, (halfSegKernel x r g q p + halfSegKernel x r g p q) ∂μ =
        (∫⁻ q in B, halfSegKernel x r g q p ∂μ) +
          (∫⁻ q in B, halfSegKernel x r g p q ∂μ) := fun p ↦
      lintegral_add_left (hm1.comp (measurable_const.prodMk measurable_id)) _
    simp_rw [h1]
    exact lintegral_add_left hm_int _
  have hswap : ∫⁻ p in B, ∫⁻ q in B, halfSegKernel x r g q p ∂μ ∂μ =
      ∫⁻ p in B, ∫⁻ q in B, halfSegKernel x r g p q ∂μ ∂μ := by
    have : IsFiniteMeasure (μ.restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hB_lt⟩
    exact lintegral_lintegral_swap hm1.aemeasurable
  rw [hsplit, hswap, ← two_mul]
  exact mul_le_mul_of_nonneg_left
    (lintegral_halfSegKernel_ball_le hdim hκ hRic hg_cont x hr) bot_le

private theorem setLIntegral_le_of_notMem_cutLocus {B : Set M} (hB : MeasurableSet B)
    (p : M) {φ ψ : M → ℝ≥0∞} (hpt : ∀ q ∈ B, q ∉ cutLocus I M p → φ q ≤ ψ q) :
    ∫⁻ q in B, φ q ∂TauCeti.riemannianVolume I M ≤
      ∫⁻ q in B, ψ q ∂TauCeti.riemannianVolume I M := by
  refine lintegral_mono_ae ?_
  have h1 : ∀ᵐ q ∂((TauCeti.riemannianVolume I M).restrict B), q ∈ B := ae_restrict_mem hB
  have h2 : ∀ᵐ q ∂((TauCeti.riemannianVolume I M).restrict B), q ∉ cutLocus I M p :=
    ae_restrict_of_ae
      (MeasureTheory.ae_iff.mpr (by simpa using riemannianVolume_cutLocus_eq_zero (I := I) p))
  filter_upwards [h1, h2] with q hq hq_nc
  exact hpt q hq hq_nc

/-- **Local `(1, 1)`-Poincaré inequality (in `ℝ≥0∞`)** on a geodesic ball `B(x, r)` under
`Ric ≥ -(d - 1) κ g` (`κ ≥ 0`):
`∫⁻_{B(x, r)} |f - f_B| ≤ 2^(d + 1) r exp(2 (d - 1) √κ r) ∫⁻_{B(x, 2r)} ‖∇f‖`. -/
theorem lintegral_abs_sub_avg_ball_le (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ}
    (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (x : M) {r : ℝ} (hr : 0 < r) :
    let d := Module.finrank ℝ E
    let μ := TauCeti.riemannianVolume I M
    let B := Metric.ball x r
    let f_B := (μ.real B)⁻¹ * ∫ y in B, f y ∂μ
    ∫⁻ p in B, ENNReal.ofReal |f p - f_B| ∂μ ≤
      ENNReal.ofReal (2 ^ (d + 1) * r * Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r)) *
        ∫⁻ y in Metric.ball x (2 * r), ENNReal.ofReal ‖mgradient I f y‖ ∂μ := by
  intro d μ B f_B
  have : ProperSpace M := properSpace_of_completeSpace I
  have hB_lt : μ B < ⊤ := measure_ball_lt_top
  have hB_pos : 0 < μ B := Metric.measure_ball_pos μ x hr
  have hV_pos : 0 < μ.real B := ENNReal.toReal_pos hB_pos.ne' hB_lt.ne
  have hV_eq : ENNReal.ofReal (μ.real B) = μ B := ofReal_measureReal hB_lt.ne
  have hint_f : IntegrableOn f B μ :=
    (hf.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  let g₁ : M → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ‖mgradient I f y‖
  have hg₁_cont : Continuous g₁ := ENNReal.continuous_ofReal.comp (continuous_norm_mgradient hf)
  have havg_pt : ∀ p : M, ENNReal.ofReal (μ.real B) * ENNReal.ofReal |f p - f_B| ≤
      ∫⁻ q in B, ENNReal.ofReal |f p - f q| ∂μ := fun p ↦ by
    have hV_sub : μ.real B * (f p - f_B) = ∫ q in B, (f p - f q) ∂μ := by
      rw [integral_sub (integrableOn_const hB_lt.ne) hint_f, setIntegral_const, smul_eq_mul,
        mul_sub, ← mul_assoc, mul_inv_cancel₀ hV_pos.ne', one_mul]
    have hle : μ.real B * |f p - f_B| ≤ ∫ q in B, |f p - f q| ∂μ := by
      calc μ.real B * |f p - f_B| = |μ.real B * (f p - f_B)| := by rw [abs_mul, abs_of_pos hV_pos]
        _ = |∫ q in B, (f p - f q) ∂μ| := by rw [hV_sub]
        _ ≤ ∫ q in B, |f p - f q| ∂μ := abs_integral_le_integral_abs
    rw [← ENNReal.ofReal_mul hV_pos.le]
    refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
    exact ofReal_integral_eq_lintegral_ofReal
      (((continuous_const.sub hf.continuous).abs.continuousOn.integrableOn_compact
        (isCompact_closedBall x r)).mono_set ball_subset_closedBall)
      (ae_of_all _ fun _ ↦ abs_nonneg _)
  have hpt_pair : ∀ p ∈ B, ∀ q ∈ B, q ∉ cutLocus I M p →
      ENNReal.ofReal |f p - f q| ≤ halfSegKernel x r g₁ q p + halfSegKernel x r g₁ p q := by
    intro p hp q hq hq_nc
    rcases eq_or_ne p q with rfl | hpq
    · simp
    · obtain ⟨w, hw, hw_exp⟩ : ∃ w ∈ cutDomain I M p, riemannianExp I M p w = q :=
        Classical.not_not.mp hq_nc
      have hw0 : w ≠ 0 := by rintro rfl; exact hpq (by simpa using hw_exp)
      let L := ‖w‖
      have hL_pos : 0 < L := norm_pos_iff.mpr hw0
      let v := L⁻¹ • w
      have hv : ‖v‖ = 1 := norm_smul_inv_norm hw0
      have hLv : L • v = w := smul_inv_smul₀ hL_pos.ne' w
      have h1 := abs_sub_le_lintegral_mgradient_along_ray hv hf hL_pos.le
      rw [hLv, hw_exp, lintegral_Ioo_split_mid hL_pos] at h1
      rw [← halfSegKernel_symm_eq_lintegral_ray x r hg₁_cont.measurable hp hq hw hw_exp hpq,
        ← halfSegKernel_eq_lintegral_ray x r hg₁_cont.measurable hp hq hw hw_exp hpq] at h1
      exact h1
  have hmeas_lhs : Measurable fun p : M ↦ ENNReal.ofReal |f p - f_B| :=
    ENNReal.continuous_ofReal.measurable.comp (hf.continuous.sub continuous_const).abs.measurable
  have h_double : μ B * ∫⁻ p in B, ENNReal.ofReal |f p - f_B| ∂μ ≤
      ∫⁻ p in B,
        ∫⁻ q in B, (halfSegKernel x r g₁ q p + halfSegKernel x r g₁ p q) ∂μ ∂μ := by
    calc μ B * ∫⁻ p in B, ENNReal.ofReal |f p - f_B| ∂μ
        = ∫⁻ p in B, ENNReal.ofReal (μ.real B) * ENNReal.ofReal |f p - f_B| ∂μ := by
          rw [← hV_eq, lintegral_const_mul (ENNReal.ofReal (μ.real B)) hmeas_lhs]
      _ ≤ ∫⁻ p in B, ∫⁻ q in B, ENNReal.ofReal |f p - f q| ∂μ ∂μ :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet fun p _ ↦ havg_pt p
      _ ≤ ∫⁻ p in B,
            ∫⁻ q in B, (halfSegKernel x r g₁ q p + halfSegKernel x r g₁ p q) ∂μ ∂μ :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet fun p hp ↦
            setLIntegral_le_of_notMem_cutLocus Metric.isOpen_ball.measurableSet p (hpt_pair p hp)
  have hbound : μ B * ∫⁻ p in B, ENNReal.ofReal |f p - f_B| ∂μ ≤
      μ B * (ENNReal.ofReal (2 ^ (d + 1) * r * Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r)) *
        ∫⁻ y in Metric.ball x (2 * r), g₁ y ∂μ) := by
    refine (h_double.trans
      (lintegral_double_halfSegKernel_sum_le hdim hκ hRic hg₁_cont x hr)).trans_eq ?_
    calc (2 : ℝ≥0∞) * (μ B * ENNReal.ofReal (2 ^ d * r *
            Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r)) *
            ∫⁻ y in Metric.ball x (2 * r), g₁ y ∂μ)
        = μ B * ((ENNReal.ofReal 2 * ENNReal.ofReal (2 ^ d * r *
            Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r))) *
            ∫⁻ y in Metric.ball x (2 * r), g₁ y ∂μ) := by
          rw [ENNReal.ofReal_ofNat 2]; ring
      _ = _ := by
          rw [← ENNReal.ofReal_mul zero_le_two,
            show 2 * (2 ^ d * r * Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r)) =
              2 ^ (d + 1) * r * Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r) by
              rw [pow_succ]; ring]
  exact (ENNReal.mul_le_mul_iff_right hB_pos.ne' hB_lt.ne).mp hbound

/-- **Local `(1, 1)`-Poincaré inequality (Bochner integral form)** on a geodesic ball `B(x, r)`
under `Ric ≥ -(d - 1) κ g` (`κ ≥ 0`):
`∫_{B(x, r)} |f - f_B| ≤ 2^(d + 1) * r * exp(2 (d - 1) √κ r) * ∫_{B(x, 2r)} ‖∇f‖`. -/
theorem integral_abs_sub_avg_ball_le (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (x : M) {r : ℝ} (hr : 0 < r) :
    let d := Module.finrank ℝ E
    let μ := TauCeti.riemannianVolume I M
    let B := Metric.ball x r
    let f_B := (μ.real B)⁻¹ * ∫ y in B, f y ∂μ
    ∫ p in B, |f p - f_B| ∂μ ≤
      2 ^ (d + 1) * r * Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r) *
        ∫ y in Metric.ball x (2 * r), ‖mgradient I f y‖ ∂μ := by
  intro d μ B f_B
  have : ProperSpace M := properSpace_of_completeSpace I
  have hint_lhs : IntegrableOn (fun p ↦ |f p - f_B|) B μ :=
    ((hf.continuous.sub continuous_const).abs.continuousOn.integrableOn_compact
      (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hint_rhs : IntegrableOn (fun y ↦ ‖mgradient I f y‖) (Metric.ball x (2 * r)) μ :=
    ((continuous_norm_mgradient hf).continuousOn.integrableOn_compact
      (isCompact_closedBall x (2 * r))).mono_set ball_subset_closedBall
  have hC_nn : 0 ≤ 2 ^ (d + 1) * r * Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r) := by
    positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nn (setIntegral_nonneg
      Metric.isOpen_ball.measurableSet fun _ _ ↦ norm_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ fun _ ↦ abs_nonneg _),
    ENNReal.ofReal_mul hC_nn,
    ofReal_integral_eq_lintegral_ofReal hint_rhs (ae_of_all _ fun _ ↦ norm_nonneg _)]
  exact lintegral_abs_sub_avg_ball_le hdim hκ hRic hf x hr

/-- **Local `(2, 2)`-Poincaré inequality** on a geodesic ball `B(x, r)` under
`Ric ≥ -(d - 1) κ g` (`κ ≥ 0`):
`∫_{B(x, r)} (f - f_B)² ≤ 2^(d + 2) r² exp(2 (d - 1) √κ r) ∫_{B(x, 2r)} ‖∇f‖²`. -/
theorem integral_sq_sub_avg_ball_le (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (x : M) {r : ℝ} (hr : 0 < r) :
    let d := Module.finrank ℝ E
    let μ := TauCeti.riemannianVolume I M
    let B := Metric.ball x r
    let f_B := (μ.real B)⁻¹ * ∫ y in B, f y ∂μ
    ∫ p in B, (f p - f_B) ^ 2 ∂μ ≤
      2 ^ (d + 2) * r ^ 2 * Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r) *
        ∫ y in Metric.ball x (2 * r), ‖mgradient I f y‖ ^ 2 ∂μ := by
  intro d μ B f_B
  have : ProperSpace M := properSpace_of_completeSpace I
  have hB_lt : μ B < ⊤ := measure_ball_lt_top
  have hB_pos : 0 < μ B := Metric.measure_ball_pos μ x hr
  have hV_pos : 0 < μ.real B := ENNReal.toReal_pos hB_pos.ne' hB_lt.ne
  have hV_eq : ENNReal.ofReal (μ.real B) = μ B := ofReal_measureReal hB_lt.ne
  have hint_f : IntegrableOn f B μ :=
    (hf.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      ball_subset_closedBall
  have hint_lhs : IntegrableOn (fun p ↦ (f p - f_B) ^ 2) B μ :=
    (((hf.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hint_rhs : IntegrableOn (fun y ↦ ‖mgradient I f y‖ ^ 2) (Metric.ball x (2 * r)) μ :=
    (((continuous_norm_mgradient hf).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall x (2 * r))).mono_set ball_subset_closedBall
  let g₂ : M → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (‖mgradient I f y‖ ^ 2)
  have hg₂_cont : Continuous g₂ :=
    ENNReal.continuous_ofReal.comp ((continuous_norm_mgradient hf).pow 2)
  have hjensen : ∀ p : M, ENNReal.ofReal (μ.real B) * ENNReal.ofReal ((f p - f_B) ^ 2) ≤
      ∫⁻ q in B, ENNReal.ofReal ((f p - f q) ^ 2) ∂μ := fun p ↦ by
    have hV_sub : μ.real B * (f p - f_B) = ∫ q in B, (f p - f q) ∂μ := by
      rw [integral_sub (integrableOn_const hB_lt.ne) hint_f, setIntegral_const, smul_eq_mul,
        mul_sub, ← mul_assoc, mul_inv_cancel₀ hV_pos.ne', one_mul]
    have hsq_int_pq : IntegrableOn (fun q ↦ |f p - f q| ^ 2) B μ :=
      (((continuous_const.sub hf.continuous).abs.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall x r)).mono_set ball_subset_closedBall
    have : IsFiniteMeasure (μ.restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hB_lt⟩
    have hcs := sq_integral_le_mul_integral_sq (μ.restrict B) (fun _ ↦ abs_nonneg _)
      (continuous_const.sub hf.continuous).abs.aestronglyMeasurable hsq_int_pq
    simp only [sq_abs, Measure.real_def, Measure.restrict_apply_univ] at hcs
    have h1 : μ.real B * |f p - f_B| ≤ ∫ q in B, |f p - f q| ∂μ := by
      calc μ.real B * |f p - f_B| = |μ.real B * (f p - f_B)| := by rw [abs_mul, abs_of_pos hV_pos]
        _ = |∫ q in B, (f p - f q) ∂μ| := by rw [hV_sub]
        _ ≤ ∫ q in B, |f p - f q| ∂μ := abs_integral_le_integral_abs
    have hsq_abs : (μ.real B * |f p - f_B|) ^ 2 ≤
        (∫ q in B, (f p - f q) ^ 2 ∂μ) * μ.real B :=
      (pow_le_pow_left₀ (mul_nonneg hV_pos.le (abs_nonneg _)) h1 2).trans hcs
    have hle : μ.real B * (f p - f_B) ^ 2 ≤ ∫ q in B, (f p - f q) ^ 2 ∂μ := by
      rw [mul_pow, sq_abs] at hsq_abs
      nlinarith [mul_le_mul_of_nonneg_right hsq_abs (inv_nonneg.mpr hV_pos.le),
        mul_inv_cancel₀ hV_pos.ne']
    rw [← ENNReal.ofReal_mul hV_pos.le]
    refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
    exact ofReal_integral_eq_lintegral_ofReal
      ((((continuous_const.sub hf.continuous).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall x r)).mono_set ball_subset_closedBall)
      (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hpt_pair : ∀ p ∈ B, ∀ q ∈ B, q ∉ cutLocus I M p →
      ENNReal.ofReal ((f p - f q) ^ 2) ≤
        ENNReal.ofReal (2 * r) * (halfSegKernel x r g₂ q p + halfSegKernel x r g₂ p q) := by
    intro p hp q hq hq_nc
    rcases eq_or_ne p q with rfl | hpq
    · simp
    · obtain ⟨w, hw, hw_exp⟩ : ∃ w ∈ cutDomain I M p, riemannianExp I M p w = q :=
        Classical.not_not.mp hq_nc
      have hw0 : w ≠ 0 := by rintro rfl; exact hpq (by simpa using hw_exp)
      let L := ‖w‖
      have hL_pos : 0 < L := norm_pos_iff.mpr hw0
      have hL_le : L ≤ 2 * r := by
        have h1 : L = dist p q := by rw [← hw_exp, dist_riemannianExp_eq_norm_of_mem_cutDomain hw]
        calc L = dist p q := h1
          _ ≤ dist p x + dist x q := dist_triangle _ _ _
          _ ≤ r + r := add_le_add (mem_ball.mp hp).le (mem_ball'.mp hq).le
          _ = 2 * r := by ring
      let v := L⁻¹ • w
      have hv : ‖v‖ = 1 := norm_smul_inv_norm hw0
      have hLv : L • v = w := smul_inv_smul₀ hL_pos.ne' w
      have h1 := sq_sub_le_mul_lintegral_sq_mgradient_along_ray hv hf hL_pos.le
      rw [hLv, hw_exp, lintegral_Ioo_split_mid hL_pos] at h1
      rw [← halfSegKernel_symm_eq_lintegral_ray x r hg₂_cont.measurable hp hq hw hw_exp hpq,
        ← halfSegKernel_eq_lintegral_ray x r hg₂_cont.measurable hp hq hw hw_exp hpq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hL_le) bot_le)
  have hm_sum : Measurable (Function.uncurry fun p q : M ↦
      halfSegKernel x r g₂ q p + halfSegKernel x r g₂ p q) :=
    ((measurable_halfSegKernel (I := I) x hr hg₂_cont).comp measurable_swap).add
      (measurable_halfSegKernel (I := I) x hr hg₂_cont)
  have hm_int : Measurable fun p : M ↦
      ∫⁻ q in B, (halfSegKernel x r g₂ q p + halfSegKernel x r g₂ p q) ∂μ :=
    hm_sum.lintegral_prod_right' (ν := μ.restrict B)
  have h_cut_step : ∀ p ∈ B,
      ∫⁻ q in B, ENNReal.ofReal ((f p - f q) ^ 2) ∂μ ≤
        ENNReal.ofReal (2 * r) *
          ∫⁻ q in B, (halfSegKernel x r g₂ q p + halfSegKernel x r g₂ p q) ∂μ :=
    fun p hp ↦ by
      have hm_q :
          Measurable fun q : M ↦ halfSegKernel x r g₂ q p + halfSegKernel x r g₂ p q :=
        hm_sum.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_const_mul (ENNReal.ofReal (2 * r)) hm_q]
      exact setLIntegral_le_of_notMem_cutLocus Metric.isOpen_ball.measurableSet p (hpt_pair p hp)
  have hmeas_lhs : Measurable fun p : M ↦ ENNReal.ofReal ((f p - f_B) ^ 2) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((hf.continuous.sub continuous_const).pow 2).measurable
  have h_double : μ B * ∫⁻ p in B, ENNReal.ofReal ((f p - f_B) ^ 2) ∂μ ≤
      ENNReal.ofReal (2 * r) *
        ∫⁻ p in B,
          ∫⁻ q in B, (halfSegKernel x r g₂ q p + halfSegKernel x r g₂ p q) ∂μ ∂μ := by
    calc μ B * ∫⁻ p in B, ENNReal.ofReal ((f p - f_B) ^ 2) ∂μ
        = ∫⁻ p in B, ENNReal.ofReal (μ.real B) * ENNReal.ofReal ((f p - f_B) ^ 2) ∂μ := by
          rw [← hV_eq, lintegral_const_mul (ENNReal.ofReal (μ.real B)) hmeas_lhs]
      _ ≤ ∫⁻ p in B, ∫⁻ q in B, ENNReal.ofReal ((f p - f q) ^ 2) ∂μ ∂μ :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet fun p _ ↦ hjensen p
      _ ≤ ∫⁻ p in B, ENNReal.ofReal (2 * r) *
            ∫⁻ q in B, (halfSegKernel x r g₂ q p + halfSegKernel x r g₂ p q) ∂μ ∂μ :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet h_cut_step
      _ = ENNReal.ofReal (2 * r) * ∫⁻ p in B,
            ∫⁻ q in B, (halfSegKernel x r g₂ q p + halfSegKernel x r g₂ p q) ∂μ ∂μ :=
          lintegral_const_mul (μ := μ.restrict B) (ENNReal.ofReal (2 * r)) hm_int
  have henn : ∫⁻ p in B, ENNReal.ofReal ((f p - f_B) ^ 2) ∂μ ≤
      ENNReal.ofReal (2 ^ (d + 2) * r ^ 2 * Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r)) *
        ∫⁻ y in Metric.ball x (2 * r), ENNReal.ofReal (‖mgradient I f y‖ ^ 2) ∂μ := by
    have h1 := h_double.trans (mul_le_mul_of_nonneg_left
      (lintegral_double_halfSegKernel_sum_le hdim hκ hRic hg₂_cont x hr) bot_le)
    have h2 : μ B * ∫⁻ p in B, ENNReal.ofReal ((f p - f_B) ^ 2) ∂μ ≤
        μ B * (ENNReal.ofReal (2 ^ (d + 2) * r ^ 2 *
          Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r)) *
            ∫⁻ y in Metric.ball x (2 * r), g₂ y ∂μ) := by
      refine h1.trans_eq ?_
      calc ENNReal.ofReal (2 * r) * ((2 : ℝ≥0∞) * (μ B * ENNReal.ofReal (2 ^ d * r *
              Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r)) *
              ∫⁻ y in Metric.ball x (2 * r), g₂ y ∂μ))
          = μ B * ((ENNReal.ofReal (2 * r) * (ENNReal.ofReal 2 * ENNReal.ofReal (2 ^ d * r *
              Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r)))) *
              ∫⁻ y in Metric.ball x (2 * r), g₂ y ∂μ) := by
            rw [ENNReal.ofReal_ofNat 2]; ring
        _ = _ := by
            rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity),
              show 2 * r * (2 * (2 ^ d * r * Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r))) =
                2 ^ (d + 2) * r ^ 2 * Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r) by
                rw [pow_add]; ring]
    exact (ENNReal.mul_le_mul_iff_right hB_pos.ne' hB_lt.ne).mp h2
  have hC_nn : 0 ≤ 2 ^ (d + 2) * r ^ 2 * Real.exp (2 * ((d : ℝ) - 1) * Real.sqrt κ * r) := by
    positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nn (setIntegral_nonneg
      Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ fun _ ↦ sq_nonneg _),
    ENNReal.ofReal_mul hC_nn,
    ofReal_integral_eq_lintegral_ofReal hint_rhs (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact henn

end LocalPoincare

end TauCeti.Manifold
