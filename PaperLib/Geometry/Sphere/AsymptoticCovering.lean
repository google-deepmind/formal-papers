module

public import PaperLib.Geometry.Sphere.Cap
public import PaperLib.Geometry.Sphere.CapVolume
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.Sphere.Covering
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Beta.Symmetric
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Exact Spherical Cap Measure, Asymptotic Covering, and Greedy Packing

Exact uniform-sphere cap measure, asymptotic spherical cap covering, and Blachman's greedy
spherical packing lower bound on `S^{n - 1} ⊆ ℝ^n`:

1. **Exact cap measure & exponential rate (`n ≥ 3`)**: pushing forward
   `TauCeti.Probability.uniformSphereMeasure` along a unit linear functional gives a centered
   symmetric Beta law matching `Metric.capVolume (d - 2)`, yielding dimension-uniform two-sided
   bounds and `(1 / n) log σ(C(a, t)) → (1 / 2) log (1 - t ^ 2)` for `t ∈ [0, 1)`.
2. **Asymptotic covering (`0 < α < π`)**: random unit vectors covering a finite chordal net give
   cap coverings of size `≤ exp(n * (log(1 / sin α) + ε))`, and diagonalization yields a sequence
   with vanishing excess exponential rate.
3. **Greedy packing & Blachman's bound**: maximal `r`-separated subsets of `S^{n - 1}` satisfy
   `1 ≤ |C| * capVolume (n - 2) (1 - r ^ 2 / 2)`, rescaling to Blachman's (1962) bound on the
   sphere of radius `√(n P)` with minimum separation `2 √(n N)` (`0 < N ≤ P / 2`).
4. **Concrete `S^2 ⊆ ℝ^3` witnesses**: Archimedes' hat-box formula `(1 - t) / 2` and `1 / 4` at
   threshold `t = 1 / 2`.

## Main declarations

* `Metric.uniformSphereMeasure_closedSphericalCap_eq_capVolume_finrank`,
  `Metric.uniformSphereMeasure_closedSphericalCap_eq_capVolume`,
  `Metric.uniformSphereMeasure_closedBall_eq_capVolume`.
* `Metric.uniformSphereMeasure_closedSphericalCap_asymp`, `Metric.tendsto_log_capVolume`,
  `Metric.tendsto_log_uniformSphereMeasure_closedSphericalCap`.
* `Metric.exists_sphericalCap_cover_limsup_le`, `Metric.exists_sphericalCap_cover_asymp`.
* `Metric.exists_greedy_spherical_packing_unitSphere`, `Metric.exists_blachman_spherical_packing`.
* `Metric.uniformSphereMeasure_closedSphericalCap_euclideanFinThree`,
  `Metric.uniformSphereMeasure_closedSphericalCap_euclideanFinThree_half`.

## References

* N. M. Blachman, *On the capacity of a band-limited channel perturbed by statistically dependent
  interference*, IRE Trans. Inform. Theory 8 (1962), 48–55.
* C. A. Rogers, *Covering a sphere with spheres*, Mathematika 10 (1963), 157–164.
* Yihan Zhang, Shashank Vatedka, *Multiple Packing: Lower and Upper Bounds*, arXiv:2211.04406
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Metric

/-! ### Exact Spherical Cap Measure and Exponential Rate -/

private lemma inv_beta_half_eq_unitBallVolume_ratio {m : ℕ} (hm : 1 ≤ m) :
    (ProbabilityTheory.beta (1 / 2) (((m : ℝ) + 1) / 2))⁻¹ =
      unitBallVolume (m - 1) / unitBallVolume m := by
  have hm_pos : (0 : ℝ) < ((m : ℝ) + 1) / 2 := by positivity
  have hm2_pos : (0 : ℝ) < (m : ℝ) / 2 + 1 := by positivity
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hG1 : Real.Gamma (((m : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hm_pos).ne'
  have hG2 : Real.Gamma ((m : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos hm2_pos).ne'
  rw [unitBallVolume_pred_div_unitBallVolume hm, ProbabilityTheory.beta, Real.Gamma_one_half_eq,
    show (1 / 2 : ℝ) + ((m : ℝ) + 1) / 2 = (m : ℝ) / 2 + 1 by ring]
  field_simp [hpi.ne', hG1, hG2]

private lemma ici_inter_Ioo_ae_eq_Ioc {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (Ici t ∩ Ioo (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioc t 1 := by
  rw [MeasureTheory.ae_eq_set]
  constructor
  · refine measure_mono_null (t := ({t} : Set ℝ)) ?_ (by simp)
    intro x hx
    simp only [Set.mem_sdiff, mem_inter_iff, mem_Ici, mem_Ioo, mem_Ioc, not_and, not_le] at hx
    simp only [mem_singleton_iff]
    by_contra hne
    exact (not_lt_of_ge hx.1.2.2.le) (hx.2 (lt_of_le_of_ne hx.1.1 (Ne.symm hne)))
  · refine measure_mono_null (t := ({1} : Set ℝ)) ?_ (by simp)
    intro x hx
    simp only [Set.mem_sdiff, mem_Ioc, mem_inter_iff, mem_Ici, mem_Ioo, not_and, not_lt] at hx
    simp only [mem_singleton_iff]
    exact le_antisymm hx.1.2 (hx.2 hx.1.1.le (lt_of_le_of_lt ht.1 hx.1.1))

section ExactCapMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In any finite-dimensional real inner product space `E` of dimension `d ≥ 3`, the uniform
sphere measure of the closed spherical cap `closedSphericalCap (a : E) t` for `a ∈ sphere 0 1`
and `t ∈ [-1, 1]` equals `capVolume (d - 2) t`. -/
theorem uniformSphereMeasure_closedSphericalCap_eq_capVolume_finrank
    (hd : 3 ≤ Module.finrank ℝ E) (a : sphere (0 : E) 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (TauCeti.Probability.uniformSphereMeasure E (closedSphericalCap (a : E) t)).toReal =
      capVolume (Module.finrank ℝ E - 2) t := by
  set d : ℕ := Module.finrank ℝ E
  set m : ℕ := d - 2
  have hm : 1 ≤ m := by omega
  set p : ℝ := ((d : ℝ) - 1) / 2
  have hp_eq : p = ((m : ℝ) + 1) / 2 := by
    have hd2 : 2 ≤ d := by omega
    simp only [p, m, Nat.cast_sub hd2, Nat.cast_ofNat]; ring
  have hp_sub : p - 1 = ((m : ℝ) - 1) / 2 := by rw [hp_eq]; ring
  have hmeas : Measurable (fun u : sphere (0 : E) 1 ↦ ⟪(a : E), (u : E)⟫) := by fun_prop
  have hset : closedSphericalCap (a : E) t =
      (fun u : sphere (0 : E) 1 ↦ ⟪(a : E), (u : E)⟫) ⁻¹' Ici t := by
    ext x; simp only [mem_closedSphericalCap, mem_preimage, mem_Ici, real_inner_comm]
  have hlaw : (TauCeti.Probability.uniformSphereMeasure E).map
        (fun u : sphere (0 : E) 1 ↦ ⟪(a : E), (u : E)⟫) =
      (betaMeasure p p).map (fun x ↦ -1 + 2 * x) := by
    rw [TauCeti.Probability.map_inner_uniformSphereMeasure (by omega) (a : E),
      norm_eq_of_mem_sphere a]
    simp only [one_mul, p, d]
  set c : ℝ := unitBallVolume (m - 1) / unitBallVolume m
  have hc_pos : 0 < c := div_pos (unitBallVolume_pos _) (unitBallVolume_pos _)
  have hc_eq : (ProbabilityTheory.beta (1 / 2) p)⁻¹ = c :=
    hp_eq ▸ inv_beta_half_eq_unitBallVolume_ratio hm
  set f : ℝ → ℝ := fun z ↦ c * (1 - z ^ 2) ^ (((m : ℝ) - 1) / 2)
  have hf_cont : Continuous f := by
    have hexp : 0 ≤ ((m : ℝ) - 1) / 2 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    rcases eq_or_lt_of_le hexp with h0 | hpos
    · simp only [f, ← h0, Real.rpow_zero, mul_one]; exact continuous_const
    · exact continuous_const.mul
        ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr hpos.le)
  have hf_nonneg : ∀ z ∈ Ioc t 1, 0 ≤ f z := fun z hz ↦
    mul_nonneg hc_pos.le (Real.rpow_nonneg (by nlinarith [le_trans ht.1 hz.1.le, hz.2]) _)
  have hmeas_eq : TauCeti.Probability.uniformSphereMeasure E (closedSphericalCap (a : E) t) =
      ENNReal.ofReal (∫ z in Ioc t 1, f z) := by
    rw [hset, ← Measure.map_apply hmeas measurableSet_Ici, hlaw,
      TauCeti.Probability.betaMeasure_map_centered_eq_withDensity,
      withDensity_apply _ measurableSet_Ici, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_comm,
      Measure.restrict_congr_set (ici_inter_Ioo_ae_eq_Ioc ht)]
    have hfun : (fun z : ℝ ↦ ENNReal.ofReal
        ((1 - z ^ 2) ^ (p - 1) / ProbabilityTheory.beta (1 / 2) p)) =
        fun z ↦ ENNReal.ofReal (f z) := by
      ext z; rw [div_eq_mul_inv, hc_eq, hp_sub, mul_comm]
    rw [hfun]
    have hint : IntegrableOn f (Ioc t 1) volume :=
      hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hae : 0 ≤ᵐ[volume.restrict (Ioc t 1)] f :=
      (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hf_nonneg)
    exact (ofReal_integral_eq_lintegral_ofReal hint hae).symm
  rw [hmeas_eq, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc hf_nonneg),
    ← intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_const_mul, capVolume_def]

end ExactCapMeasure

/-- On `EuclideanSpace ℝ (Fin n)` with `n ≥ 3`, the uniform sphere measure of
`closedSphericalCap (a : EuclideanSpace ℝ (Fin n)) t` for `a ∈ sphere 0 1` and `t ∈ [-1, 1]`
equals `capVolume (n - 2) t`. -/
theorem uniformSphereMeasure_closedSphericalCap_eq_capVolume {n : ℕ} (hn : 3 ≤ n)
    (a : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
      (closedSphericalCap (a : EuclideanSpace ℝ (Fin n)) t)).toReal =
      capVolume (n - 2) t := by
  have hd : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn
  simpa [finrank_euclideanSpace_fin] using
    uniformSphereMeasure_closedSphericalCap_eq_capVolume_finrank hd a ht

/-- On `EuclideanSpace ℝ (Fin n)` with `n ≥ 3`, the uniform sphere measure of the closed metric
ball `closedBall a r` on `sphere 0 1` for `r ∈ [0, 2]` equals
`capVolume (n - 2) (1 - r ^ 2 / 2)`. -/
theorem uniformSphereMeasure_closedBall_eq_capVolume {n : ℕ} (hn : 3 ≤ n)
    (a : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
      (closedBall a r)).toReal =
      capVolume (n - 2) (1 - r ^ 2 / 2) := by
  rw [closedBall_unitSphere_eq_closedSphericalCap a hr.1]
  exact uniformSphereMeasure_closedSphericalCap_eq_capVolume hn a
    ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1]⟩

/-- Dimension-uniform two-sided asymptotics for the uniform sphere measure of closed spherical
caps on `S^{n - 1} ⊆ ℝ^n` for all `n ≥ 3` and `t ∈ [0, 1]`. -/
theorem uniformSphereMeasure_closedSphericalCap_asymp {n : ℕ} (hn : 3 ≤ n)
    (a : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi))) *
        ((1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) / (t * Real.sqrt ((n : ℝ) - 2) + 1)) ≤
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
        (closedSphericalCap (a : EuclideanSpace ℝ (Fin n)) t)).toReal ∧
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
      (closedSphericalCap (a : EuclideanSpace ℝ (Fin n)) t)).toReal ≤
      (65 / (2 * Real.sqrt Real.pi)) *
        ((1 - t ^ 2) ^ (((n : ℝ) - 1) / 2) / (t * Real.sqrt ((n : ℝ) - 2) + 1)) := by
  rw [uniformSphereMeasure_closedSphericalCap_eq_capVolume hn a ⟨by linarith [ht.1], ht.2⟩]
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
  have h := capVolume_asymp (by omega : 1 ≤ n - 2) ht
  rwa [hcast, show ((n : ℝ) - 2 + 1) / 2 = ((n : ℝ) - 1) / 2 by ring] at h

private lemma tendsto_inv_mul_log_nat_zero :
    Tendsto (fun d : ℕ ↦ (d : ℝ)⁻¹ * Real.log (d : ℝ)) atTop (nhds 0) := by
  have hupper : Tendsto (fun d : ℕ ↦ 2 / Real.sqrt (d : ℝ)) atTop (nhds 0) := by
    have hsqrt : Tendsto (fun d : ℕ ↦ Real.sqrt (d : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using tendsto_const_nhds.div_atTop hsqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.log_nonneg hd1)
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    have hlog_sq : Real.log (d : ℝ) = 2 * Real.log (Real.sqrt (d : ℝ)) := by
      have hsq : (d : ℝ) = Real.sqrt (d : ℝ) ^ 2 := (Real.sq_sqrt hd_pos.le).symm
      rw [hsq, Real.log_pow]; norm_num
    have hlog_le : Real.log (Real.sqrt (d : ℝ)) ≤ Real.sqrt (d : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hsd_pos]
    calc (d : ℝ)⁻¹ * Real.log (d : ℝ)
        ≤ (d : ℝ)⁻¹ * (2 * Real.sqrt (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hd_pos.le)
      _ = 2 / Real.sqrt (d : ℝ) := by
          field_simp [hd_pos.ne', hsd_pos.ne']
          rw [Real.sq_sqrt hd_pos.le]

/-- Exact exponential decay rate of `Metric.capVolume`: for every `t ∈ [0, 1)`,
`(d : ℝ)⁻¹ * log (capVolume d t) → (1 / 2) * log (1 - t ^ 2)` as `d → ∞`. -/
theorem tendsto_log_capVolume {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun d : ℕ ↦ (d : ℝ)⁻¹ * Real.log (capVolume d t))
      atTop (nhds ((1 / 2 : ℝ) * Real.log (1 - t ^ 2))) := by
  set c₁ : ℝ := Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi))
  set c₂ : ℝ := 65 / (2 * Real.sqrt Real.pi)
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hinv_zero : Tendsto (fun d : ℕ ↦ (d : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hmain : Tendsto (fun d : ℕ ↦
      (d : ℝ)⁻¹ * (((d : ℝ) + 1) / 2 * Real.log (1 - t ^ 2)))
      atTop (nhds ((1 / 2 : ℝ) * Real.log (1 - t ^ 2))) := by
    have hcoeff : Tendsto (fun d : ℕ ↦ ((1 : ℝ) + (d : ℝ)⁻¹) / 2) atTop (nhds (1 / 2 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).add hinv_zero).div_const (2 : ℝ)
    refine (hcoeff.mul_const (Real.log (1 - t ^ 2))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hd_ne]
  have hden_zero : Tendsto (fun d : ℕ ↦ (d : ℝ)⁻¹ * Real.log (t * Real.sqrt (d : ℝ) + 1))
      atTop (nhds 0) := by
    have hupper : Tendsto (fun d : ℕ ↦ (d : ℝ)⁻¹ * (Real.log 2 + Real.log (d : ℝ)))
        atTop (nhds 0) := by
      simpa [mul_add] using (hinv_zero.mul_const (Real.log 2)).add tendsto_inv_mul_log_nat_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with d _
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d))
        (Real.log_nonneg (by linarith [mul_nonneg ht.1 (Real.sqrt_nonneg (d : ℝ))]))
    · filter_upwards [eventually_ge_atTop 1] with d hd
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
      have hsd_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) :=
        (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hd_pos.le)
      have hden_pos : 0 < t * Real.sqrt (d : ℝ) + 1 := by
        linarith [mul_nonneg ht.1 (Real.sqrt_nonneg (d : ℝ))]
      have hlog_le : Real.log (t * Real.sqrt (d : ℝ) + 1) ≤ Real.log 2 + Real.log (d : ℝ) := by
        rw [← Real.log_mul (by norm_num) hd_pos.ne']
        exact Real.log_le_log hden_pos (by nlinarith [ht.1, ht.2, hsd_le, hd1])
      exact mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hd_pos.le)
  have hlim_aux : ∀ c : ℝ, Tendsto (fun d : ℕ ↦
      (d : ℝ)⁻¹ * (Real.log c +
        (((d : ℝ) + 1) / 2 * Real.log (1 - t ^ 2) - Real.log (t * Real.sqrt (d : ℝ) + 1))))
      atTop (nhds ((1 / 2 : ℝ) * Real.log (1 - t ^ 2))) := fun c ↦ by
    have h0 : Tendsto (fun d : ℕ ↦
        (d : ℝ)⁻¹ * Real.log c +
          (d : ℝ)⁻¹ * (((d : ℝ) + 1) / 2 * Real.log (1 - t ^ 2)) -
          (d : ℝ)⁻¹ * Real.log (t * Real.sqrt (d : ℝ) + 1))
        atTop (nhds ((1 / 2 : ℝ) * Real.log (1 - t ^ 2))) := by
      simpa using ((hinv_zero.mul_const (Real.log c)).add hmain).sub hden_zero
    exact h0.congr fun d ↦ by ring
  have hlog_expand : ∀ {c : ℝ}, 0 < c → ∀ d : ℕ,
      Real.log (c * ((1 - t ^ 2) ^ (((d : ℝ) + 1) / 2) / (t * Real.sqrt (d : ℝ) + 1))) =
      Real.log c + (((d : ℝ) + 1) / 2 * Real.log (1 - t ^ 2) -
        Real.log (t * Real.sqrt (d : ℝ) + 1)) := fun {c} hc d ↦ by
    have hden : 0 < t * Real.sqrt (d : ℝ) + 1 := by
      linarith [mul_nonneg ht.1 (Real.sqrt_nonneg (d : ℝ))]
    have hpow : 0 < (1 - t ^ 2) ^ (((d : ℝ) + 1) / 2) := Real.rpow_pos_of_pos h1t _
    rw [Real.log_mul hc.ne' (div_pos hpow hden).ne', Real.log_div hpow.ne' hden.ne',
      Real.log_rpow h1t]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim_aux c₁) (hlim_aux c₂) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hden : 0 < t * Real.sqrt (d : ℝ) + 1 := by
      linarith [mul_nonneg ht.1 (Real.sqrt_nonneg (d : ℝ))]
    have hlog := Real.log_le_log (mul_pos hc₁ (div_pos (Real.rpow_pos_of_pos h1t _) hden))
      (capVolume_asymp hd ⟨ht.1, ht.2.le⟩).1
    rw [hlog_expand hc₁ d] at hlog
    exact mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr (Nat.cast_nonneg d))
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hlog := Real.log_le_log (capVolume_pos hd ⟨by linarith [ht.1], ht.2⟩)
      (capVolume_asymp hd ⟨ht.1, ht.2.le⟩).2
    rw [hlog_expand hc₂ d] at hlog
    exact mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr (Nat.cast_nonneg d))

private lemma tendsto_log_capVolume_sub_two {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (capVolume (n - 2) t))
      atTop (nhds ((1 / 2 : ℝ) * Real.log (1 - t ^ 2))) := by
  have hshift : Tendsto (fun n : ℕ ↦ ((n - 2 : ℕ) : ℝ)⁻¹ * Real.log (capVolume (n - 2) t))
      atTop (nhds ((1 / 2 : ℝ) * Real.log (1 - t ^ 2))) :=
    (tendsto_log_capVolume ht).comp (tendsto_sub_atTop_nat 2)
  have hratio : Tendsto (fun n : ℕ ↦ ((n - 2 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 2 * (n : ℝ)⁻¹) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hn, Nat.cast_ofNat]; field_simp [hn_ne]
  have hprod := hratio.mul hshift
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hm_ne : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm_ne, hn_ne]

/-- Exact exponential decay rate of the uniform sphere measure of a closed spherical cap on
`S^{n - 1} ⊆ ℝ^n`: for any eventually unit sequence `a n ∈ ℝ^n` and any `t ∈ [0, 1)`,
`(n : ℝ)⁻¹ * log (uniformSphereMeasure (closedSphericalCap (a n) t)).toReal →
(1 / 2) * log (1 - t ^ 2)`. -/
theorem tendsto_log_uniformSphereMeasure_closedSphericalCap
    (a : ∀ n : ℕ, EuclideanSpace ℝ (Fin n))
    (ha : ∀ᶠ n : ℕ in atTop, ‖a n‖ = 1)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
          (closedSphericalCap (a n) t)).toReal)
      atTop (nhds ((1 / 2 : ℝ) * Real.log (1 - t ^ 2))) := by
  refine (tendsto_log_capVolume_sub_two ht).congr' ?_
  filter_upwards [eventually_ge_atTop 3, ha] with n hn han
  have hmem : a n ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simpa [mem_sphere_zero_iff_norm] using han
  rw [uniformSphereMeasure_closedSphericalCap_eq_capVolume hn ⟨a n, hmem⟩
    ⟨by linarith [ht.1], ht.2.le⟩]

/-! ### Asymptotic Spherical Cap Covering -/

private lemma one_sub_two_sin_half_sq_div_two (α : ℝ) :
    1 - (2 * Real.sin (α / 2)) ^ 2 / 2 = Real.cos α := by
  have h2 : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
    conv_lhs => rw [show α = 2 * (α / 2) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  linarith

private lemma exists_random_net_ball_cover {n : ℕ} (hn : 3 ≤ n)
    {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hr₀_le : r₀ ≤ 2) (hδ : 0 < δ) :
    ∃ C : Finset (sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆
        ⋃ u ∈ C, closedBall u (r₀ + δ) ∧
      (C.card : ℝ) ≤
        Real.log (((⌊2 * √(n : ℝ) / δ⌋₊ + 1) ^ n : ℕ) : ℝ) /
          capVolume (n - 2) (1 - r₀ ^ 2 / 2) + 1 := by
  classical
  let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let σ : Measure S := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨N, -, hN_cov, hN_card⟩ := exists_finset_closedBall_sphere_cover (n := n) Set.univ hδ
  have hN_pos : 0 < N.card := by
    let x₀ : S := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp [S]⟩
    rcases mem_iUnion₂.mp (hN_cov (mem_univ x₀)) with ⟨y, hy, -⟩
    exact Finset.card_pos.mpr ⟨y, hy⟩
  set t₀ : ℝ := 1 - r₀ ^ 2 / 2
  have ht₀_mem : t₀ ∈ Ico (-1 : ℝ) 1 := by
    dsimp only [t₀]; exact ⟨by nlinarith [hr₀, hr₀_le], by nlinarith [hr₀]⟩
  set p : ℝ := capVolume (n - 2) t₀
  have hp_pos : 0 < p := capVolume_pos (by omega) ht₀_mem
  have hp_le : p ≤ 1 := capVolume_le_one (by omega) ⟨ht₀_mem.1, ht₀_mem.2.le⟩
  set M : ℕ := ⌊Real.log (N.card : ℝ) / p⌋₊ + 1
  let μ : Measure (Fin M → S) := Measure.pi (fun _ : Fin M ↦ σ)
  let bad : S → Set (Fin M → S) := fun y ↦ Set.univ.pi (fun _ : Fin M ↦ (closedBall y r₀)ᶜ)
  have hcompl_meas : ∀ y : S, σ (closedBall y r₀)ᶜ = ENNReal.ofReal (1 - p) := fun y ↦ by
    have hball : σ (closedBall y r₀) = ENNReal.ofReal p := by
      have htoReal : (σ (closedBall y r₀)).toReal = p :=
        uniformSphereMeasure_closedBall_eq_capVolume hn y ⟨hr₀.le, hr₀_le⟩
      rw [← htoReal, ENNReal.ofReal_toReal (measure_ne_top σ _)]
    rw [prob_compl_eq_one_sub isClosed_closedBall.measurableSet, hball,
      ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hp_pos.le]
  have hbad_meas : ∀ y : S, μ (bad y) = ENNReal.ofReal ((1 - p) ^ M) := fun y ↦ by
    rw [Measure.pi_pi]
    simp only [hcompl_meas, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (by linarith : 0 ≤ 1 - p)]
  have hreal_lt : (N.card : ℝ) * (1 - p) ^ M < 1 := by
    have hN_cast_pos : (0 : ℝ) < (N.card : ℝ) := Nat.cast_pos.mpr hN_pos
    have hpow_le : (1 - p) ^ M ≤ Real.exp (-(M : ℝ) * p) := by
      calc (1 - p) ^ M ≤ (Real.exp (-p)) ^ M :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) M
        _ = Real.exp (-(M : ℝ) * p) := by rw [← Real.exp_natCast_mul]; ring_nf
    have hMp : Real.log (N.card : ℝ) < (M : ℝ) * p := (div_lt_iff₀ hp_pos).mp <| by
      simpa [M] using Nat.lt_floor_add_one (Real.log (N.card : ℝ) / p)
    have hexp_lt : Real.exp (-(M : ℝ) * p) < ((N.card : ℝ))⁻¹ := by
      calc Real.exp (-(M : ℝ) * p) < Real.exp (-Real.log (N.card : ℝ)) :=
            Real.exp_lt_exp.mpr (by linarith)
        _ = ((N.card : ℝ))⁻¹ := by rw [Real.exp_neg, Real.exp_log hN_cast_pos]
    calc (N.card : ℝ) * (1 - p) ^ M
        ≤ (N.card : ℝ) * Real.exp (-(M : ℝ) * p) :=
          mul_le_mul_of_nonneg_left hpow_le hN_cast_pos.le
      _ < (N.card : ℝ) * ((N.card : ℝ))⁻¹ := mul_lt_mul_of_pos_left hexp_lt hN_cast_pos
      _ = 1 := mul_inv_cancel₀ hN_cast_pos.ne'
  have hunion_lt : μ (⋃ y ∈ N, bad y) < 1 := by
    calc μ (⋃ y ∈ N, bad y) ≤ ∑ y ∈ N, μ (bad y) := measure_biUnion_finset_le N bad
      _ = ∑ _y ∈ N, ENNReal.ofReal ((1 - p) ^ M) := Finset.sum_congr rfl fun y _ ↦ hbad_meas y
      _ = (N.card : ℝ≥0∞) * ENNReal.ofReal ((1 - p) ^ M) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((N.card : ℝ) * (1 - p) ^ M) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ < ENNReal.ofReal 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hreal_lt
      _ = 1 := ENNReal.ofReal_one
  obtain ⟨X, hX⟩ : ∃ X : Fin M → S, X ∉ ⋃ y ∈ N, bad y := by
    by_contra hall; push Not at hall
    rw [eq_univ_iff_forall.mpr hall, measure_univ] at hunion_lt
    exact lt_irrefl 1 hunion_lt
  refine ⟨Finset.univ.image X, ?_, ?_⟩
  · intro x _
    rcases mem_iUnion₂.mp (hN_cov (mem_univ x)) with ⟨y, hyN, hxy⟩
    have hXy : X ∉ bad y := fun hmem ↦ hX (mem_iUnion₂.mpr ⟨y, hyN, hmem⟩)
    obtain ⟨i, hi⟩ : ∃ i : Fin M, X i ∈ closedBall y r₀ := by
      by_contra hno; push Not at hno; exact hXy fun i _ ↦ hno i
    refine mem_iUnion₂.mpr ⟨X i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, ?_⟩
    rw [mem_closedBall] at hxy hi ⊢
    calc dist x (X i) ≤ dist x y + dist y (X i) := dist_triangle x y (X i)
      _ = dist x y + dist (X i) y := by rw [dist_comm y (X i)]
      _ ≤ δ + r₀ := add_le_add hxy hi
      _ = r₀ + δ := add_comm _ _
  · have hC_le : ((Finset.univ.image X).card : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (Finset.card_image_le.trans (by simp))
    have hM_le : (M : ℝ) ≤ Real.log (N.card : ℝ) / p + 1 := by
      simp only [M, Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le
        (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hN_pos)) hp_pos.le)]
    have hlog_mono : Real.log (N.card : ℝ) ≤
        Real.log (((⌊2 * √(n : ℝ) / δ⌋₊ + 1) ^ n : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hN_pos) (by exact_mod_cast hN_card)
    linarith [div_le_div_of_nonneg_right hlog_mono hp_pos.le]

/-- Asymptotic spherical cap covering upper bound (exponential-rate form): for every angular
radius `0 < α < π` and every `ε > 0`, for all sufficiently large dimensions `n`, the unit sphere
`S^{n - 1} ⊆ ℝ^n` is covered by a finite collection `C` of closed spherical caps of angular
radius `α` with `|C| ≤ exp(n * (log(1 / sin α) + ε))`. -/
theorem exists_sphericalCap_cover_limsup_le {α : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∃ C : Finset (sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
        (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆
          ⋃ u ∈ C, closedSphericalCap (u : EuclideanSpace ℝ (Fin n)) (Real.cos α) ∧
        (C.card : ℝ) ≤ Real.exp ((n : ℝ) * (Real.log (1 / Real.sin α) + ε)) := by
  classical
  intro ε hε
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαπ
  by_cases hα_half : Real.pi / 2 ≤ α
  · have hcos_le : Real.cos α ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hα_half (by linarith [Real.pi_pos])
    have hlog_nn : 0 ≤ Real.log (1 / Real.sin α) :=
      Real.log_nonneg ((one_le_div hsin_pos).mpr (Real.sin_le_one α))
    have hexp_atTop : Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) * ε)) atTop atTop :=
      Real.tendsto_exp_atTop.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hε)
    filter_upwards [eventually_ge_atTop 1, hexp_atTop.eventually_ge_atTop 2] with n hn h2le
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
    refine ⟨{e₀, -e₀}, ?_, ?_⟩
    · intro x _
      rcases le_total 0 ⟪(x : EuclideanSpace ℝ (Fin n)), (e₀ : EuclideanSpace ℝ (Fin n))⟫ with
        hge | hle
      · refine mem_iUnion₂.mpr ⟨e₀, Finset.mem_insert_self _ _, ?_⟩
        rw [mem_closedSphericalCap]; linarith
      · refine mem_iUnion₂.mpr ⟨-e₀, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
        rw [mem_closedSphericalCap, coe_neg_sphere, inner_neg_right]; linarith
    · have hcard : (({e₀, -e₀} : Finset (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).card : ℝ) ≤
          2 := by exact_mod_cast (Finset.card_insert_le _ _).trans (by simp)
      refine hcard.trans (h2le.trans (Real.exp_le_exp.mpr ?_))
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · push Not at hα_half
    have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_half⟩
    set r₁ : ℝ := 2 * Real.sin (α / 2)
    have hr₁_pos : 0 < r₁ :=
      mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    have hr₁_sq : 1 - r₁ ^ 2 / 2 = Real.cos α := one_sub_two_sin_half_sq_div_two α
    have hr₁_le2 : r₁ ≤ 2 := by linarith [Real.sin_le_one (α / 2)]
    let g : ℝ → ℝ := fun r ↦ -(1 / 2 : ℝ) * Real.log (1 - (1 - r ^ 2 / 2) ^ 2)
    have hg_at_r₁ : g r₁ = Real.log (1 / Real.sin α) := by
      have hsq : 1 - (1 - r₁ ^ 2 / 2) ^ 2 = Real.sin α ^ 2 := by
        rw [hr₁_sq]; linarith [Real.sin_sq_add_cos_sq α]
      simp only [g, hsq, Real.log_pow, Nat.cast_ofNat, one_div, Real.log_inv]; ring
    have hg_cont : ContinuousAt g r₁ := by
      have harg_ne : 1 - (1 - r₁ ^ 2 / 2) ^ 2 ≠ 0 := by
        rw [hr₁_sq,
          show 1 - Real.cos α ^ 2 = Real.sin α ^ 2 by linarith [Real.sin_sq_add_cos_sq α]]
        exact pow_ne_zero 2 hsin_pos.ne'
      exact continuousAt_const.mul ((by fun_prop : ContinuousAt
        (fun r : ℝ ↦ 1 - (1 - r ^ 2 / 2) ^ 2) r₁).log harg_ne)
    have hgt_mem : g ⁻¹' Iio (Real.log (1 / Real.sin α) + ε / 2) ∈ nhds r₁ :=
      hg_cont.preimage_mem_nhds (by rw [hg_at_r₁]; exact Iio_mem_nhds (by linarith))
    obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.mem_nhds_iff.mp hgt_mem
    set r₀ : ℝ := max (r₁ / 2) (r₁ - δ' / 2)
    have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (half_pos hr₁_pos) (le_max_left _ _)
    have hr₀_lt : r₀ < r₁ := max_lt (by linarith) (by linarith)
    set δ : ℝ := r₁ - r₀
    have hδ_pos : 0 < δ := sub_pos.mpr hr₀_lt
    have hgr₀ : g r₀ < Real.log (1 / Real.sin α) + ε / 2 := hδ'_sub <| by
      rw [mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      linarith [le_max_right (r₁ / 2) (r₁ - δ' / 2)]
    set t₀ : ℝ := 1 - r₀ ^ 2 / 2
    have ht₀_mem : t₀ ∈ Ico (0 : ℝ) 1 := by
      have hlt_sq : r₀ ^ 2 < r₁ ^ 2 := pow_lt_pow_left₀ hr₀_lt hr₀_pos.le two_ne_zero
      dsimp only [t₀]; exact ⟨by linarith, by nlinarith [hr₀_pos]⟩
    have hrate : Tendsto (fun n : ℕ ↦ -(n : ℝ)⁻¹ * Real.log (capVolume (n - 2) t₀))
        atTop (nhds (g r₀)) := by
      simpa only [g, t₀, neg_mul] using (tendsto_log_capVolume_sub_two ht₀_mem).neg
    have hpoly_zero : Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * Real.log ((2 / δ + 1) * (n : ℝ) ^ 2)) atTop (nhds 0) := by
      have hconst : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (2 / δ + 1)) atTop (nhds 0) := by
        simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (Real.log (2 / δ + 1))
      have hsum : Tendsto (fun n : ℕ ↦
          (n : ℝ)⁻¹ * Real.log (2 / δ + 1) + 2 * ((n : ℝ)⁻¹ * Real.log (n : ℝ)))
          atTop (nhds 0) := by
        simpa using hconst.add (tendsto_inv_mul_log_nat_zero.const_mul 2)
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.log_mul (by positivity) (pow_ne_zero 2 hn_pos.ne'), Real.log_pow, Nat.cast_ofNat]
      ring
    have htot : Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ * Real.log ((2 / δ + 1) * (n : ℝ) ^ 2) +
          -(n : ℝ)⁻¹ * Real.log (capVolume (n - 2) t₀))
        atTop (nhds (g r₀)) := by
      simpa using hpoly_zero.add hrate
    filter_upwards [eventually_ge_atTop 3,
      htot.eventually (Iio_mem_nhds (lt_trans hgr₀ (by linarith :
        Real.log (1 / Real.sin α) + ε / 2 < Real.log (1 / Real.sin α) + ε)))] with n hn hlt
    obtain ⟨C, hC_cov, hC_card⟩ :=
      exists_random_net_ball_cover hn hr₀_pos (hr₀_lt.le.trans hr₁_le2) hδ_pos
    refine ⟨C, ?_, ?_⟩
    · intro x hx
      rcases mem_iUnion₂.mp (hC_cov hx) with ⟨u, huC, hxu⟩
      refine mem_iUnion₂.mpr ⟨u, huC, ?_⟩
      rwa [show r₀ + δ = r₁ by dsimp only [δ]; ring,
        closedBall_unitSphere_eq_closedSphericalCap u hr₁_pos.le, hr₁_sq] at hxu
    · have hp_pos : 0 < capVolume (n - 2) t₀ :=
        capVolume_pos (by omega) ⟨by linarith [ht₀_mem.1], ht₀_mem.2⟩
      have hp_le : capVolume (n - 2) t₀ ≤ 1 :=
        capVolume_le_one (by omega) ⟨by linarith [ht₀_mem.1], ht₀_mem.2.le⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hsd_le : √(n : ℝ) ≤ (n : ℝ) :=
        (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hn_pos.le)
      have hlog_grid : Real.log (((⌊2 * √(n : ℝ) / δ⌋₊ + 1) ^ n : ℕ) : ℝ) ≤
          (n : ℝ) * (2 * √(n : ℝ) / δ) := by
        rw [Nat.cast_pow, Real.log_pow]
        refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
        have hfl : ((⌊2 * √(n : ℝ) / δ⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * √(n : ℝ) / δ + 1 := by
          push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 2 * √(n : ℝ) / δ)]
        exact (Real.log_le_log (by positivity) hfl).trans
          (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * √(n : ℝ) / δ + 1)])
      have hnum_le : Real.log (((⌊2 * √(n : ℝ) / δ⌋₊ + 1) ^ n : ℕ) : ℝ) + 1 ≤
          (2 / δ + 1) * (n : ℝ) ^ 2 := by
        have hmul : (n : ℝ) * (2 * √(n : ℝ) / δ) ≤ (2 / δ) * (n : ℝ) ^ 2 := by
          rw [show (n : ℝ) * (2 * √(n : ℝ) / δ) = (2 / δ) * ((n : ℝ) * √(n : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_left (by nlinarith [hsd_le, hn_pos]) (by positivity)
        nlinarith [hlog_grid, hmul, hn1]
      have hcard_le_div : (C.card : ℝ) ≤ (2 / δ + 1) * (n : ℝ) ^ 2 / capVolume (n - 2) t₀ := by
        have h1 : Real.log (((⌊2 * √(n : ℝ) / δ⌋₊ + 1) ^ n : ℕ) : ℝ) / capVolume (n - 2) t₀ + 1 ≤
            (Real.log (((⌊2 * √(n : ℝ) / δ⌋₊ + 1) ^ n : ℕ) : ℝ) + 1) / capVolume (n - 2) t₀ := by
          rw [add_div]; linarith [(one_le_div hp_pos).mpr hp_le]
        exact hC_card.trans (h1.trans (div_le_div_of_nonneg_right hnum_le hp_pos.le))
      have hlog_rhs : Real.log ((2 / δ + 1) * (n : ℝ) ^ 2 / capVolume (n - 2) t₀) ≤
          (n : ℝ) * (Real.log (1 / Real.sin α) + ε) := by
        rw [Real.log_div (by positivity) hp_pos.ne']
        have hmul := mul_le_mul_of_nonneg_left hlt.le hn_pos.le
        have hid : (n : ℝ) * ((n : ℝ)⁻¹ * Real.log ((2 / δ + 1) * (n : ℝ) ^ 2) +
            -(n : ℝ)⁻¹ * Real.log (capVolume (n - 2) t₀)) =
            Real.log ((2 / δ + 1) * (n : ℝ) ^ 2) - Real.log (capVolume (n - 2) t₀) := by
          field_simp [hn_pos.ne']; ring
        linarith
      exact hcard_le_div.trans <| (Real.exp_log (by positivity)).symm.trans_le
        (Real.exp_le_exp.mpr hlog_rhs)

/-- Asymptotic spherical cap covering theorem (diagonalized sequence form): for every angular
radius `0 < α < π`, there exists a sequence of finite subsets `C n ⊆ S^{n - 1}` covering
`S^{n - 1}` for all `n ≥ 3` by closed spherical caps of angular radius `α` whose excess
exponential rate `max 0 ((1 / n) log |C n| - log (1 / sin α))` converges to `0`. -/
theorem exists_sphericalCap_cover_asymp {α : ℝ} (hα0 : 0 < α) (hαπ : α < Real.pi) :
    ∃ C : ∀ n : ℕ, Finset (sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      (∀ n, 3 ≤ n →
        (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆
          ⋃ u ∈ C n, closedSphericalCap (u : EuclideanSpace ℝ (Fin n)) (Real.cos α)) ∧
      Tendsto
        (fun n : ℕ ↦
          max 0 ((n : ℝ)⁻¹ * Real.log ((C n).card : ℝ) - Real.log (1 / Real.sin α)))
        atTop (nhds 0) := by
  classical
  have hex_thresh : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ∃ C : Finset (sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
        (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆
          ⋃ u ∈ C, closedSphericalCap (u : EuclideanSpace ℝ (Fin n)) (Real.cos α) ∧
        (C.card : ℝ) ≤ Real.exp ((n : ℝ) * (Real.log (1 / Real.sin α) + 1 / ((k : ℝ) + 1))) :=
    fun k ↦ eventually_atTop.mp
      (exists_sphericalCap_cover_limsup_le hα0 hαπ (1 / ((k : ℝ) + 1)) (by positivity))
  let N₀ : ℕ → ℕ := fun k ↦ Classical.choose (hex_thresh k)
  have hN₀ : ∀ k n, N₀ k ≤ n →
      ∃ C : Finset (sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
        (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆
          ⋃ u ∈ C, closedSphericalCap (u : EuclideanSpace ℝ (Fin n)) (Real.cos α) ∧
        (C.card : ℝ) ≤ Real.exp ((n : ℝ) * (Real.log (1 / Real.sin α) + 1 / ((k : ℝ) + 1))) :=
    fun k ↦ Classical.choose_spec (hex_thresh k)
  let N : ℕ → ℕ := Nat.rec (max 3 (N₀ 0)) fun k prev ↦ max (prev + 1) (N₀ (k + 1))
  have hN_strict : StrictMono N :=
    strictMono_nat_of_lt_succ fun k ↦ lt_of_lt_of_le (Nat.lt_succ_self (N k)) (le_max_left _ _)
  have hN_ge3 : ∀ k, 3 ≤ N k := fun k ↦
    le_trans (le_max_left 3 (N₀ 0)) (hN_strict.monotone (Nat.zero_le k))
  have hN_ge_N₀ : ∀ k, N₀ k ≤ N k := fun k ↦ by
    cases k with
    | zero => exact le_max_right 3 (N₀ 0)
    | succ k => exact le_max_right _ _
  have hbasic_cov : ∀ n : ℕ, ∃ C : Finset (sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆
        ⋃ u ∈ C, closedSphericalCap (u : EuclideanSpace ℝ (Fin n)) (Real.cos α) := fun n ↦ by
    set r₁ : ℝ := 2 * Real.sin (α / 2)
    have hr₁_pos : 0 < r₁ :=
      mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    obtain ⟨C, -, hcov, -⟩ := exists_finset_closedBall_sphere_cover (n := n) Set.univ hr₁_pos
    refine ⟨C, fun x hx ↦ ?_⟩
    rcases mem_iUnion₂.mp (hcov hx) with ⟨u, huC, hxu⟩
    refine mem_iUnion₂.mpr ⟨u, huC, ?_⟩
    rwa [closedBall_unitSphere_eq_closedSphericalCap u hr₁_pos.le,
      one_sub_two_sin_half_sq_div_two α] at hxu
  let idx : ℕ → ℕ := Nat.rec 0 fun n prev ↦ if N (prev + 1) ≤ n + 1 then prev + 1 else prev
  have hidx_bound : ∀ n, N (idx n) ≤ max n (N 0) := fun n ↦ by
    induction n with
    | zero => exact le_max_right 0 (N 0)
    | succ n ih =>
      change N (if N (idx n + 1) ≤ n + 1 then idx n + 1 else idx n) ≤ max (n + 1) (N 0)
      split_ifs with h
      · exact h.trans (le_max_left _ _)
      · exact ih.trans (max_le_max_right (N 0) (Nat.le_succ n))
  have hidx_gt : ∀ n, n < N (idx n + 1) := fun n ↦ by
    induction n with
    | zero => exact lt_of_lt_of_le (by omega : 0 < 3) (hN_ge3 1)
    | succ n ih =>
      change n + 1 < N ((if N (idx n + 1) ≤ n + 1 then idx n + 1 else idx n) + 1)
      split_ifs with h
      · exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) (hN_strict (Nat.lt_succ_self (idx n + 1)))
      · exact Nat.lt_of_not_le h
  have hidx_le : ∀ n, N 0 ≤ n → N₀ (idx n) ≤ n := fun n hn ↦
    (hN_ge_N₀ (idx n)).trans ((hidx_bound n).trans (max_le le_rfl hn))
  have hexC : ∀ n : ℕ, ∃ C : Finset (sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      ((Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) ⊆
        ⋃ u ∈ C, closedSphericalCap (u : EuclideanSpace ℝ (Fin n)) (Real.cos α)) ∧
      (N 0 ≤ n → (C.card : ℝ) ≤
        Real.exp ((n : ℝ) * (Real.log (1 / Real.sin α) + 1 / ((Nat.cast (idx n) : ℝ) + 1)))) :=
    fun n ↦ by
      by_cases h : N 0 ≤ n
      · obtain ⟨C, hcov, hcard⟩ := hN₀ (idx n) n (hidx_le n h)
        exact ⟨C, hcov, fun _ ↦ hcard⟩
      · obtain ⟨C, hcov⟩ := hbasic_cov n
        exact ⟨C, hcov, fun hn ↦ (h hn).elim⟩
  refine ⟨fun n ↦ Classical.choose (hexC n), fun n _ ↦ (Classical.choose_spec (hexC n)).1, ?_⟩
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
  refine ⟨N m, fun n hn ↦ ?_⟩
  have hN0_le : N 0 ≤ n := (hN_strict.monotone (Nat.zero_le m)).trans hn
  have h3_le : 3 ≤ n := (hN_ge3 m).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_le_idx : m ≤ idx n :=
    Nat.lt_succ_iff.mp (hN_strict.lt_iff_lt.mp (lt_of_le_of_lt hn (hidx_gt n)))
  have hspec := Classical.choose_spec (hexC n)
  have hC_pos : 0 < (Classical.choose (hexC n)).card := by
    let x₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
    rcases mem_iUnion₂.mp (hspec.1 (mem_univ x₀)) with ⟨u, huC, -⟩
    exact Finset.card_pos.mpr ⟨u, huC⟩
  have hlog_le : Real.log ((Classical.choose (hexC n)).card : ℝ) ≤
      (n : ℝ) * (Real.log (1 / Real.sin α) + 1 / ((Nat.cast (idx n) : ℝ) + 1)) :=
    (Real.log_le_log (Nat.cast_pos.mpr hC_pos) (hspec.2 hN0_le)).trans_eq (Real.log_exp _)
  have hrate_le : (n : ℝ)⁻¹ * Real.log ((Classical.choose (hexC n)).card : ℝ) -
      Real.log (1 / Real.sin α) ≤ 1 / ((Nat.cast (idx n) : ℝ) + 1) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hn_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hmul; linarith
  have hinv_le : 1 / ((Nat.cast (idx n) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr hm_le_idx])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left 0 _)]
  exact max_lt hη (lt_of_le_of_lt (hrate_le.trans hinv_le) hm)

/-! ### Greedy Spherical Packing and Blachman's Lower Bound -/

/-- Greedy maximal spherical packing on the unit sphere `S^{n - 1} ⊆ ℝ^n`: for every `n ≥ 3` and
every separation radius `r ∈ (0, 2]`, there exists a finite set `C ⊆ S^{n - 1}` whose distinct
points have pairwise distance strictly greater than `r` and whose cardinality satisfies
`1 ≤ |C| * capVolume (n - 2) (1 - r ^ 2 / 2)`. -/
theorem exists_greedy_spherical_packing_unitSphere {n : ℕ} (hn : 3 ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hr2 : r ≤ 2) :
    ∃ C : Finset (sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → r < dist u v) ∧
      1 ≤ (C.card : ℝ) * capVolume (n - 2) (1 - r ^ 2 / 2) := by
  classical
  let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨B, -, hB_cov, -⟩ :=
    exists_finset_closedBall_sphere_cover (n := n) Set.univ (half_pos hr0)
  have hcard_le : ∀ A : Finset S,
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → r < dist u v) → A.card ≤ B.card := fun A hA_sep ↦ by
    have hpick : ∀ u : S, ∃ b ∈ B, dist u b ≤ r / 2 := fun u ↦ by
      rcases mem_iUnion₂.mp (hB_cov (mem_univ u)) with ⟨b, hbB, hub⟩
      exact ⟨b, hbB, mem_closedBall.mp hub⟩
    let f : S → S := fun u ↦ Classical.choose (hpick u)
    refine Finset.card_le_card_of_injOn f (fun u _ ↦ (Classical.choose_spec (hpick u)).1) ?_
    intro u hu v hv hfeq
    by_contra hne
    have hgt : r < dist u v := hA_sep u hu v hv hne
    have hle : dist u v ≤ r := by
      calc dist u v ≤ dist u (f u) + dist (f u) v := dist_triangle u (f u) v
        _ = dist u (f u) + dist v (f v) := by rw [hfeq, dist_comm (f v) v]
        _ ≤ r / 2 + r / 2 :=
            add_le_add (Classical.choose_spec (hpick u)).2 (Classical.choose_spec (hpick v)).2
        _ = r := add_halves r
    linarith
  let P : ℕ → Prop := fun k ↦
    ∃ A : Finset S, (∀ u ∈ A, ∀ v ∈ A, u ≠ v → r < dist u v) ∧ A.card = k
  have hP0 : P 0 := ⟨∅, by simp, rfl⟩
  let k₀ : ℕ := Nat.findGreatest P B.card
  obtain ⟨C, hC_sep, hC_card⟩ := Nat.findGreatest_spec (Nat.zero_le B.card) hP0
  have hC_cov : (Set.univ : Set S) ⊆ ⋃ u ∈ C, closedBall u r := by
    intro x _
    by_contra hnot
    have hgt : ∀ u ∈ C, r < dist x u := fun u huC ↦ by
      by_contra hle; push Not at hle
      exact hnot (mem_iUnion₂.mpr ⟨u, huC, mem_closedBall.mpr hle⟩)
    have hx_notMem : x ∉ C := fun hxC ↦ by
      have := hgt x hxC; rw [dist_self] at this; linarith
    let C' : Finset S := insert x C
    have hC'_sep : ∀ u ∈ C', ∀ v ∈ C', u ≠ v → r < dist u v := by
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | huC <;>
        rcases Finset.mem_insert.mp hv with rfl | hvC
      · exact (huv rfl).elim
      · exact hgt v hvC
      · rw [dist_comm]; exact hgt u huC
      · exact hC_sep u huC v hvC huv
    have hC'_card : C'.card = k₀ + 1 := by rw [Finset.card_insert_of_notMem hx_notMem, hC_card]
    have hle_B : k₀ + 1 ≤ B.card := by rw [← hC'_card]; exact hcard_le C' hC'_sep
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k₀) hle_B ⟨C', hC'_sep, hC'_card⟩
  let σ : Measure S := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hball_meas : ∀ u : S, σ (closedBall u r) =
      ENNReal.ofReal (capVolume (n - 2) (1 - r ^ 2 / 2)) := fun u ↦ by
    have htoReal := uniformSphereMeasure_closedBall_eq_capVolume hn u ⟨hr0.le, hr2⟩
    rw [← htoReal, ENNReal.ofReal_toReal (measure_ne_top σ _)]
  have hone_le :
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((C.card : ℝ) * capVolume (n - 2) (1 - r ^ 2 / 2)) := by
    calc (1 : ℝ≥0∞) = σ Set.univ := measure_univ.symm
      _ ≤ σ (⋃ u ∈ C, closedBall u r) := measure_mono hC_cov
      _ ≤ ∑ u ∈ C, σ (closedBall u r) := measure_biUnion_finset_le C (fun u ↦ closedBall u r)
      _ = ∑ _u ∈ C, ENNReal.ofReal (capVolume (n - 2) (1 - r ^ 2 / 2)) :=
          Finset.sum_congr rfl fun u _ ↦ hball_meas u
      _ = (C.card : ℝ≥0∞) * ENNReal.ofReal (capVolume (n - 2) (1 - r ^ 2 / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((C.card : ℝ) * capVolume (n - 2) (1 - r ^ 2 / 2)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hnn : 0 ≤ (C.card : ℝ) * capVolume (n - 2) (1 - r ^ 2 / 2) :=
    mul_nonneg (Nat.cast_nonneg _)
      (capVolume_nonneg (n - 2) ⟨by nlinarith [hr0, hr2], by nlinarith [hr0]⟩)
  rw [← ENNReal.ofReal_one] at hone_le
  exact ⟨C, hC_sep, (ENNReal.ofReal_le_ofReal_iff hnn).mp hone_le⟩

/-- Blachman's (1962) greedy spherical packing lower bound: for `0 < N ≤ P / 2` and every `ε > 0`,
for all sufficiently large dimensions `n`, there exists a finite subset `C ⊆ ℝ^n` on the sphere of
radius `√(n P)` with minimum pairwise distance strictly exceeding `2 √(n N)` and cardinality at
least `exp(n * ((1 / 2) log(P ^ 2 / (4 N (P - N))) - ε))`. -/
theorem exists_blachman_spherical_packing {P N : ℝ} (hP : 0 < P) (hN : 0 < N) (hNP : N ≤ P / 2) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∃ C : Finset (EuclideanSpace ℝ (Fin n)),
        (∀ x ∈ C, ‖x‖ = Real.sqrt ((n : ℝ) * P)) ∧
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * Real.sqrt ((n : ℝ) * N) < ‖x - y‖) ∧
        Real.exp ((n : ℝ) * ((1 / 2 : ℝ) * Real.log (P ^ 2 / (4 * N * (P - N))) - ε)) ≤
          (C.card : ℝ) := by
  classical
  intro ε hε
  set r : ℝ := 2 * Real.sqrt (N / P)
  have hr_pos : 0 < r := mul_pos two_pos (Real.sqrt_pos.mpr (div_pos hN hP))
  have hr_sq : r ^ 2 = 4 * (N / P) := by
    simp only [r, mul_pow, Real.sq_sqrt (div_nonneg hN.le hP.le)]; norm_num
  have hr_le2 : r ≤ 2 := (sq_le_sq₀ hr_pos.le two_pos.le).mp <| by
    rw [hr_sq]; linarith [(div_le_iff₀ hP).mpr (by linarith : N ≤ 1 / 2 * P)]
  set t : ℝ := 1 - r ^ 2 / 2
  have ht_eq : t = 1 - 2 * N / P := by simp only [t, hr_sq]; ring
  have ht_mem : t ∈ Ico (0 : ℝ) 1 := by
    rw [ht_eq]
    exact ⟨by linarith [(div_le_one hP).mpr (by linarith : 2 * N ≤ P)],
      by linarith [div_pos (by linarith : 0 < 2 * N) hP]⟩
  have hPN : 0 < P - N := by linarith
  set R : ℝ := (1 / 2 : ℝ) * Real.log (P ^ 2 / (4 * N * (P - N)))
  have hlog_eq : (1 / 2 : ℝ) * Real.log (1 - t ^ 2) = -R := by
    have h1t : 1 - t ^ 2 = 4 * N * (P - N) / P ^ 2 := by rw [ht_eq]; field_simp [hP.ne']; ring
    dsimp only [R]
    rw [h1t, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]
    ring
  have hrate := tendsto_log_capVolume_sub_two ht_mem
  rw [hlog_eq] at hrate
  filter_upwards [eventually_ge_atTop 3,
    hrate.eventually (Iio_mem_nhds (by linarith : -R < -R + ε))] with n hn hlt
  obtain ⟨C₀, hC₀_sep, hC₀_card⟩ := exists_greedy_spherical_packing_unitSphere hn hr_pos hr_le2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set s : ℝ := Real.sqrt ((n : ℝ) * P)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hn_pos hP)
  let scale : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ s • (u : EuclideanSpace ℝ (Fin n))
  have hscale_inj : Function.Injective scale := fun u v huv ↦
    Subtype.ext (smul_right_injective _ hs_pos.ne' huv)
  refine ⟨C₀.image scale, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, -, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le, norm_eq_of_mem_sphere u, mul_one]
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    have hnorm_eq : ‖scale u - scale v‖ = s * dist u v := by
      simp only [scale, ← smul_sub, norm_smul, Real.norm_of_nonneg hs_pos.le,
        Subtype.dist_eq, dist_eq_norm]
    have hsr : s * r = 2 * Real.sqrt ((n : ℝ) * N) := by
      simp only [s, r]
      rw [← mul_assoc, mul_comm (Real.sqrt ((n : ℝ) * P)) 2, mul_assoc,
        ← Real.sqrt_mul (mul_nonneg hn_pos.le hP.le)]
      congr 2; field_simp [hP.ne']
    rw [hnorm_eq, ← hsr]
    exact mul_lt_mul_of_pos_left (hC₀_sep u hu v hv fun h ↦ hxy (congrArg scale h)) hs_pos
  · rw [Finset.card_image_of_injective C₀ hscale_inj]
    have hp_pos : 0 < capVolume (n - 2) t :=
      capVolume_pos (by omega) ⟨by linarith [ht_mem.1], ht_mem.2⟩
    have hp_ub : capVolume (n - 2) t ≤ Real.exp ((n : ℝ) * (-R + ε)) := by
      have hmul := mul_le_mul_of_nonneg_left hlt.le hn_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
      exact (Real.exp_log hp_pos).symm.trans_le (Real.exp_le_exp.mpr hmul)
    have hinv_le : Real.exp ((n : ℝ) * (R - ε)) * capVolume (n - 2) t ≤ 1 :=
      (mul_le_mul_of_nonneg_left hp_ub (Real.exp_pos _).le).trans_eq <| by
        rw [← Real.exp_add, show (n : ℝ) * (R - ε) + (n : ℝ) * (-R + ε) = 0 by ring,
          Real.exp_zero]
    exact le_of_mul_le_mul_right (hinv_le.trans hC₀_card) hp_pos

/-! ### Concrete Witnesses on `S^2 ⊆ ℝ^3` -/

/-- Archimedes' hat-box formula on `S^2 ⊆ ℝ^3`: for every unit vector `a ∈ sphere 0 1` and every
`t ∈ [-1, 1]`, the uniform sphere measure of `closedSphericalCap (a : EuclideanSpace ℝ (Fin 3)) t`
equals `(1 - t) / 2`. -/
theorem uniformSphereMeasure_closedSphericalCap_euclideanFinThree
    (a : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
      (closedSphericalCap (a : EuclideanSpace ℝ (Fin 3)) t)).toReal = (1 - t) / 2 := by
  rw [uniformSphereMeasure_closedSphericalCap_eq_capVolume (by decide : 3 ≤ 3) a ht,
    show 3 - 2 = 1 by decide, capVolume_def, Nat.sub_self, unitBallVolume_zero,
    unitBallVolume_one, show (((1 : ℕ) : ℝ) - 1) / 2 = 0 by norm_num]
  simp only [Real.rpow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring

/-- Concrete witness on `S^2 ⊆ ℝ^3`: the closed spherical cap around the first standard basis
vector at height threshold `1 / 2` (colatitude `π / 3`) has uniform sphere measure `1 / 4`. -/
theorem uniformSphereMeasure_closedSphericalCap_euclideanFinThree_half :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
      (closedSphericalCap (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (1 / 2))).toReal =
      1 / 4 := by
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩
  have h := uniformSphereMeasure_closedSphericalCap_euclideanFinThree e₀
    (t := 1 / 2) (by norm_num)
  simpa [e₀] using h.trans (by norm_num)

end Metric
