module

public import PaperLib.Analysis.Nevanlinna.Defs

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.Nevanlinna.PoissonJensen
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.PSeries

/-!
# Chen's Pointwise Modulus Sandwich for Finite-Order Meromorphic Functions

This module proves Chen's pointwise modulus sandwich theorem for meromorphic functions of finite
Nevanlinna order on `ℂ`, establishing `exp (-‖z‖ ^ (ρ + ε)) ≤ ‖f z‖ ≤ exp (‖z‖ ^ (ρ + ε))`
together with analyticity and nonvanishing away from an exceptional radial set `E ⊆ Set.Ioi 1`
having both finite Lebesgue measure and finite logarithmic measure.

## Main declarations

* `ValueDistribution.exists_hasFiniteLogMeasure_norm_le_exp`: Chen's pointwise modulus sandwich
  for finite-order meromorphic functions on `ℂ` outside a measurable subset of `Set.Ioi 1` of
  finite Lebesgue and logarithmic measure.

## References

* Rachid Bellaama, Benharrat Belaïdi, *Lower Bound Estimates of the Order of Meromorphic
  Solutions to Non-Homogeneous Linear Differential-Difference Equations*, arXiv:2106.00101
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory MeromorphicOn Real Set Topology
open scoped ENNReal

namespace ValueDistribution

/-! ### Private Codiscrete, Measure, and Poisson–Jensen Bounds -/

private lemma countable_not_of_eventually_codiscrete {P : ℂ → Prop}
    (hP : ∀ᶠ z in codiscrete ℂ, P z) : {z : ℂ | ¬ P z}.Countable := by
  have hloc : ∀ x : ℂ, ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ U ∩ {z : ℂ | ¬ P z} ⊆ {x} := by
    intro x
    have hx : ∀ᶠ y in 𝓝[≠] x, P y := mem_codiscrete_iff_forall_mem_nhdsNE.mp hP x
    rw [eventually_nhdsWithin_iff, eventually_nhds_iff] at hx
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := hx
    exact ⟨U, hU_open, hxU, fun z ⟨hzU, hnz⟩ ↦ by_contra fun hzx ↦ hnz (hU_sub z hzU hzx)⟩
  choose U hU_open hxU hU_sub using hloc
  have hfin : ∀ n : ℕ, (Metric.closedBall (0 : ℂ) n ∩ {z : ℂ | ¬ P z}).Finite := fun n ↦ by
    obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : ℂ) n).elim_finite_subcover U hU_open
      fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩
    refine t.finite_toSet.subset fun z ⟨hz_cb, hz_not⟩ ↦ ?_
    obtain ⟨x, hxt, hzUx⟩ := Set.mem_iUnion₂.mp (ht hz_cb)
    have hzx : z = x := Set.mem_singleton_iff.mp (hU_sub x ⟨hzUx, hz_not⟩)
    exact hzx ▸ hxt
  have hcov : {z : ℂ | ¬ P z} ⊆ ⋃ n : ℕ, Metric.closedBall (0 : ℂ) n ∩ {z : ℂ | ¬ P z} := by
    intro z hz
    obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
    exact Set.mem_iUnion.mpr ⟨n, by simpa [Metric.mem_closedBall, dist_zero_right] using hn, hz⟩
  exact (Set.countable_iUnion fun n ↦ (hfin n).countable).mono hcov

private lemma volume_dyadicExclusion_le (S : Finset ℂ) (m : ℕ) :
    let δ : ℝ := 1 / (((m : ℝ) + 1) ^ 2 * ((S.card : ℝ) + 1))
    volume (Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)) ∩
      ⋃ a ∈ S, Set.Ioo (‖a‖ - δ) (‖a‖ + δ)) ≤ ENNReal.ofReal (2 / ((m : ℝ) + 1) ^ 2) := by
  intro δ
  calc volume (Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)) ∩
        ⋃ a ∈ S, Set.Ioo (‖a‖ - δ) (‖a‖ + δ))
      ≤ volume (⋃ a ∈ S, Set.Ioo (‖a‖ - δ) (‖a‖ + δ)) := measure_mono Set.inter_subset_right
    _ ≤ ∑ a ∈ S, volume (Set.Ioo (‖a‖ - δ) (‖a‖ + δ)) := measure_biUnion_finset_le S _
    _ = ∑ _ ∈ S, ENNReal.ofReal (2 * δ) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Real.volume_Ioo, show ‖a‖ + δ - (‖a‖ - δ) = 2 * δ by ring]
    _ = ENNReal.ofReal ((S.card : ℝ) * (2 * δ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (2 / ((m : ℝ) + 1) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (S.card : ℝ) / ((S.card : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        calc (S.card : ℝ) * (2 * δ)
            = ((S.card : ℝ) / ((S.card : ℝ) + 1)) * (2 / ((m : ℝ) + 1) ^ 2) := by
              dsimp only [δ]; field_simp
          _ ≤ 1 * (2 / ((m : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 2 / ((m : ℝ) + 1) ^ 2 := one_mul _

private lemma summable_two_div_add_sq (m₀ : ℕ) :
    Summable (fun k : ℕ ↦ (2 : ℝ) / (((m₀ + k : ℕ) : ℝ) + 1) ^ 2) := by
  have h1 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + (m₀ + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (m₀ + 1)).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  exact (h1.mul_left 2).congr fun k ↦ by push_cast; ring

private lemma abs_planarPoissonIntegral_log_norm_le {f : ℂ → ℂ} (hf : Meromorphic f)
    {R : ℝ} {z : ℂ} (hR : 1 ≤ R) (hzR : 2 * ‖z‖ ≤ R) :
    |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R z| ≤
      6 * characteristic f ⊤ R +
        3 * max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hz_lt : ‖z‖ < R := by linarith
  have hz_ball : z ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr hz_lt
  have hz_not_sph : z ∉ Metric.sphere (0 : ℂ) |R| := by
    rw [abs_of_pos hR_pos]
    exact Set.disjoint_right.mp Metric.sphere_disjoint_ball hz_ball
  have hf_log_int : CircleIntegrable (fun ζ ↦ Real.log ‖f ζ‖) 0 R :=
    hf.meromorphicOn.circleIntegrable_log_norm
  have hK : ContinuousOn (poissonKernel 0 z) (Metric.sphere (0 : ℂ) |R|) :=
    TauCeti.continuousOn_poissonKernel hz_not_sph
  have hsmul_int : CircleIntegrable (poissonKernel 0 z • fun ζ ↦ Real.log ‖f ζ‖) 0 R :=
    hf_log_int.continuousOn_smul hK
  have hker_bound : ∀ ζ ∈ Metric.sphere (0 : ℂ) |R|,
      |(poissonKernel 0 z • fun ζ ↦ Real.log ‖f ζ‖) ζ| ≤ 3 * |Real.log ‖f ζ‖| := by
    intro ζ hζ
    have hζ_sph : ζ ∈ Metric.sphere (0 : ℂ) R := by rwa [abs_of_pos hR_pos] at hζ
    have hζ_norm : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ_sph
    have hK_nn : 0 ≤ poissonKernel 0 z ζ :=
      TauCeti.poissonKernel_nonneg (by rw [sub_zero, sub_zero, hζ_norm]; exact hz_lt.le)
    have hK_le : poissonKernel 0 z ζ ≤ (R + ‖z‖) / (R - ‖z‖) := by
      rw [poissonKernel_eq_re_herglotzRieszKernel]
      simpa [herglotzRieszKernel_def] using re_herglotzRieszKernel_le hζ_sph hz_ball
    have hratio : (R + ‖z‖) / (R - ‖z‖) ≤ 3 := by
      rw [div_le_iff₀ (sub_pos.mpr hz_lt)]
      linarith
    change |poissonKernel 0 z ζ * Real.log ‖f ζ‖| ≤ 3 * |Real.log ‖f ζ‖|
    rw [abs_mul, abs_of_nonneg hK_nn]
    exact mul_le_mul_of_nonneg_right (hK_le.trans hratio) (abs_nonneg _)
  have h3_int : CircleIntegrable (fun ζ ↦ 3 * |Real.log ‖f ζ‖|) 0 R :=
    hf_log_int.abs.const_smul (a := (3 : ℝ))
  have havg_le : |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R z| ≤
      3 * circleAverage (fun ζ ↦ |Real.log ‖f ζ‖|) 0 R := by
    rw [TauCeti.planarPoissonIntegral_def]
    refine abs_circleAverage_le_circleAverage_abs.trans ?_
    refine (circleAverage_mono hsmul_int.abs h3_int hker_bound).trans_eq ?_
    simpa [smul_eq_mul] using
      circleAverage_fun_smul (a := (3 : ℝ)) (f := fun ζ ↦ |Real.log ‖f ζ‖|)
        (c := (0 : ℂ)) (R := R)
  rw [circleAverage_abs_log_norm_eq hf, ← proximity_inv] at havg_le
  have hm1 : proximity f ⊤ R ≤ characteristic f ⊤ R :=
    le_add_of_nonneg_right (logCounting_nonneg hR)
  have hm2 : proximity f⁻¹ ⊤ R ≤ characteristic f⁻¹ ⊤ R :=
    le_add_of_nonneg_right (logCounting_nonneg hR)
  have hfmt := (abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := R))).1
  linarith

private lemma abs_log_norm_blaschkeFactor_le {R δ : ℝ} {a z : ℂ} (hR : 0 < R) (ha : ‖a‖ < R)
    (hz : ‖z‖ ≤ R) (hδ : 0 < δ) (hza : δ ≤ ‖z - a‖) :
    |Real.log ‖blaschkeFactor R a z‖| ≤ Real.log (2 * R / δ) := by
  have hne : z ≠ a := fun heq ↦ by
    have h0 : ‖z - a‖ = 0 := by simp [heq]
    linarith
  have hbf_pos : 0 < ‖blaschkeFactor R a z‖ :=
    norm_pos_iff.mpr (blaschkeFactor_ne_zero hR ha hz hne)
  have hbf_le1 : ‖blaschkeFactor R a z‖ ≤ 1 :=
    norm_blaschkeFactor_le_one_of_mem_closedBall hR ha hz
  rw [abs_of_nonpos (Real.log_nonpos hbf_pos.le hbf_le1), ← Real.log_inv]
  refine Real.log_le_log (inv_pos.mpr hbf_pos) ?_
  rw [blaschkeFactor_def, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hR.le, inv_div]
  have hnum : ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ ≤ 2 * R ^ 2 := by
    calc ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖
        ≤ ‖(R : ℂ) ^ 2‖ + ‖starRingEnd ℂ a * z‖ := norm_sub_le _ _
      _ = R ^ 2 + ‖a‖ * ‖z‖ := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj]
      _ ≤ R ^ 2 + R * R := by gcongr
      _ = 2 * R ^ 2 := by ring
  have hden : R * δ ≤ R * ‖z - a‖ := mul_le_mul_of_nonneg_left hza hR.le
  exact (div_le_div₀ (by positivity) hnum (mul_pos hR hδ) hden).trans_eq (by
    field_simp [hR.ne', hδ.ne'])

/-! ### Chen's Pointwise Modulus Sandwich -/

/-- **Chen's pointwise modulus sandwich**: for every meromorphic function `f : ℂ → ℂ` of finite
Nevanlinna order `nevanlinnaOrder f < ⊤` not codiscretely zero, and every `ε > 0`, there exists a
measurable subset `E ⊆ Set.Ioi 1` of finite Lebesgue measure (`volume E < ⊤`) and finite
logarithmic measure (`MeasureTheory.HasFiniteLogMeasure E`) such that for every `z : ℂ` with
`1 < ‖z‖` and `‖z‖ ∉ E`, `f` is analytic and nonzero at `z` and satisfies
`Real.exp (-‖z‖ ^ ((nevanlinnaOrder f).toReal + ε)) ≤ ‖f z‖` and
`‖f z‖ ≤ Real.exp (‖z‖ ^ ((nevanlinnaOrder f).toReal + ε))`. -/
theorem exists_hasFiniteLogMeasure_norm_le_exp
    {f : ℂ → ℂ} (hf : Meromorphic f) (hne : ¬ (f =ᶠ[codiscrete ℂ] 0))
    (hfin : nevanlinnaOrder f < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi 1 ∧ MeasurableSet E ∧ volume E < ⊤ ∧
      MeasureTheory.HasFiniteLogMeasure E ∧
      ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ ∉ E →
        AnalyticAt ℂ f z ∧ f z ≠ 0 ∧
          Real.exp (-‖z‖ ^ ((nevanlinnaOrder f).toReal + ε)) ≤ ‖f z‖ ∧
          ‖f z‖ ≤ Real.exp (‖z‖ ^ ((nevanlinnaOrder f).toReal + ε)) := by
  have hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤ := fun u htop ↦
    hne (hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨u, htop⟩)
  have han : ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ f z :=
    hf.meromorphicOn.analyticAt_mem_codiscreteWithin
  have hne0 : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
    hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun u _ ↦ hntop u
  have hgood : ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ f z ∧ f z ≠ 0 := han.and hne0
  let E₀ : Set ℝ :=
    ((fun z : ℂ ↦ ‖z‖) '' {z : ℂ | ¬ (AnalyticAt ℂ f z ∧ f z ≠ 0)}) ∩ Set.Ioi 1
  have hE₀_cnt : E₀.Countable :=
    ((countable_not_of_eventually_codiscrete hgood).image _).mono Set.inter_subset_left
  have hE₀_meas : MeasurableSet E₀ := hE₀_cnt.measurableSet
  have hE₀_vol : volume E₀ = 0 := hE₀_cnt.measure_zero volume
  let ρ : ℝ := (nevanlinnaOrder f).toReal
  let η : ℝ := ε / 2
  have hρ_nn : 0 ≤ ρ := ENNReal.toReal_nonneg
  have hη_pos : 0 < η := half_pos hε
  have hρη_pos : 0 < ρ + η := add_pos_of_nonneg_of_pos hρ_nn hη_pos
  obtain ⟨Rstar, hRstar⟩ := eventually_atTop.mp (eventually_characteristic_le_rpow hfin hη_pos)
  let m₁ : ℕ := ⌈max Rstar 2⌉₊ + 1
  have hm₁_ge1 : 1 ≤ m₁ := by dsimp only [m₁]; omega
  have hm₁_pow : max Rstar 2 ≤ (2 : ℝ) ^ m₁ := by
    have h1 : max Rstar 2 ≤ (m₁ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 : (m₁ : ℝ) ≤ (2 : ℝ) ^ m₁ := by exact_mod_cast Nat.lt_two_pow_self.le
    exact h1.trans h2
  have hR_ex : ∀ m : ℕ, ∃ R ∈ Set.Ioo (4 * (2 : ℝ) ^ m) (5 * (2 : ℝ) ^ m),
      ∀ ζ ∈ Metric.sphere (0 : ℂ) R, MeromorphicOn.divisor f Set.univ ζ = 0 := fun m ↦
    exists_radius_no_divisor_on_sphere hf (by positivity) (by
      have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      linarith)
  choose R hR_mem hR_sph using hR_ex
  have hD_fin : ∀ m : ℕ, (divisor f (Metric.closedBall (0 : ℂ) (R m))).support.Finite :=
    fun m ↦ (divisor f (Metric.closedBall (0 : ℂ) (R m))).finiteSupport
      (isCompact_closedBall 0 (R m))
  let S : ℕ → Finset ℂ := fun m ↦ (hD_fin m).toFinset
  let δ : ℕ → ℝ := fun m ↦ 1 / (((m : ℝ) + 1) ^ 2 * (((S m).card : ℝ) + 1))
  let B : ℕ → Set ℝ := fun m ↦
    Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)) ∩ ⋃ a ∈ S m, Set.Ioo (‖a‖ - δ m) (‖a‖ + δ m)
  let K_f : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  have hKf_nn : 0 ≤ K_f := (abs_nonneg _).trans (le_max_left _ _)
  let C₁ : ℝ := 4 * (10 : ℝ) ^ (ρ + η) + 2 * K_f + 1
  have hC₁_ge1 : 1 ≤ C₁ := by
    dsimp only [C₁]
    linarith [show (0 : ℝ) ≤ 4 * (10 : ℝ) ^ (ρ + η) by positivity]
  let C₂ : ℝ := (6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f) / Real.log 2 +
    C₁ * (Real.log (10 * C₁) / Real.log 2 + (ρ + η + 3))
  have hbound_m : ∀ (m : ℕ), m₁ ≤ m → ∀ z : ℂ, (2 : ℝ) ^ m ≤ ‖z‖ → ‖z‖ ≤ (2 : ℝ) ^ (m + 1) →
      ‖z‖ ∉ B m → AnalyticAt ℂ f z → f z ≠ 0 →
      |Real.log ‖f z‖| ≤ C₂ * Real.log ‖z‖ * ‖z‖ ^ (ρ + η) := by
    intro m hm z hzm_lo hzm_hi hz_notB hfz hfz0
    have h2m_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ m :=
      (le_max_right Rstar 2).trans (hm₁_pow.trans (pow_le_pow_right₀ (by norm_num) hm))
    have h2m_geR : Rstar ≤ (2 : ℝ) ^ m :=
      (le_max_left Rstar 2).trans (hm₁_pow.trans (pow_le_pow_right₀ (by norm_num) hm))
    have hz_ge2 : (2 : ℝ) ≤ ‖z‖ := h2m_ge2.trans hzm_lo
    have hz_pos : 0 < ‖z‖ := by linarith
    have hz_ge1 : (1 : ℝ) ≤ ‖z‖ := by linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_le : Real.log 2 ≤ Real.log ‖z‖ := Real.log_le_log zero_lt_two hz_ge2
    have hone_le_div : 1 ≤ Real.log ‖z‖ / Real.log 2 :=
      (one_le_div hlog2_pos).mpr hlog2_le
    have hpow_ge1 : 1 ≤ ‖z‖ ^ (ρ + η) := Real.one_le_rpow hz_ge1 hρη_pos.le
    have h2m_pow_ge1 : 1 ≤ ((2 : ℝ) ^ m) ^ (ρ + η) :=
      Real.one_le_rpow (by linarith) hρη_pos.le
    have h2m_rpow_le : ((2 : ℝ) ^ m) ^ (ρ + η) ≤ ‖z‖ ^ (ρ + η) :=
      Real.rpow_le_rpow (by positivity) hzm_lo hρη_pos.le
    have hRm_lo : 4 * (2 : ℝ) ^ m < R m := (hR_mem m).1
    have hRm_hi : R m < 5 * (2 : ℝ) ^ m := (hR_mem m).2
    have hRm_pos : 0 < R m := by linarith
    have hRm_ge1 : 1 ≤ R m := by linarith
    have hRm_geR : Rstar ≤ R m := h2m_geR.trans (by linarith)
    have h2Rm_geR : Rstar ≤ 2 * R m := by linarith
    have h2z_le_Rm : 2 * ‖z‖ ≤ R m := by
      have h2pow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
      linarith
    have hz_ball : z ∈ Metric.ball (0 : ℂ) (R m) := mem_ball_zero_iff.mpr (by linarith)
    have hsph : ∀ ζ ∈ Metric.sphere (0 : ℂ) (R m),
        divisor f (Metric.closedBall (0 : ℂ) (R m)) ζ = 0 := fun ζ hζ ↦ by
      have hf_cb : MeromorphicOn f (Metric.closedBall (0 : ℂ) (R m)) := fun w _ ↦ hf w
      rw [MeromorphicOn.divisor_apply hf_cb (Metric.sphere_subset_closedBall hζ),
        ← MeromorphicOn.divisor_apply hf.meromorphicOn (Set.mem_univ ζ)]
      exact hR_sph m ζ hζ
    have hpj := poisson_jensen_formula hRm_pos (fun w _ ↦ hf w)
      (fun u _ ↦ hntop u) hsph hz_ball hfz hfz0
    have hTRm_le : characteristic f ⊤ (R m) ≤ (5 : ℝ) ^ (ρ + η) * ‖z‖ ^ (ρ + η) := by
      have h1 := hRstar (R m) hRm_geR
      have h2 : (R m) ^ (ρ + η) ≤ (5 * ‖z‖) ^ (ρ + η) :=
        Real.rpow_le_rpow hRm_pos.le (hRm_hi.le.trans (by linarith)) hρη_pos.le
      exact h1.trans (h2.trans_eq (Real.mul_rpow (by norm_num) hz_pos.le))
    have hP_le : |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 (R m) z| ≤
        ((6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f) / Real.log 2) * Real.log ‖z‖ * ‖z‖ ^ (ρ + η) := by
      have hP0 := abs_planarPoissonIntegral_log_norm_le hf hRm_ge1 h2z_le_Rm
      have hP1 : 6 * characteristic f ⊤ (R m) + 3 * K_f ≤
          (6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f) * ‖z‖ ^ (ρ + η) := by
        have hK_le : K_f ≤ K_f * ‖z‖ ^ (ρ + η) := le_mul_of_one_le_right hKf_nn hpow_ge1
        linarith
      have hP2 : (6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f) * ‖z‖ ^ (ρ + η) ≤
          ((6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f) / Real.log 2) * Real.log ‖z‖ * ‖z‖ ^ (ρ + η) := by
        have hc_nn : 0 ≤ 6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f := by positivity
        calc (6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f) * ‖z‖ ^ (ρ + η)
            ≤ (6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f) *
                ((Real.log ‖z‖ / Real.log 2) * ‖z‖ ^ (ρ + η)) :=
              mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_left (Real.rpow_nonneg hz_pos.le _) hone_le_div) hc_nn
          _ = ((6 * (5 : ℝ) ^ (ρ + η) + 3 * K_f) / Real.log 2) * Real.log ‖z‖ *
                ‖z‖ ^ (ρ + η) := by ring
      exact hP0.trans (hP1.trans hP2)
    let W : ℝ := ∑ u ∈ S m, |(divisor f (Metric.closedBall (0 : ℂ) (R m)) u : ℝ)|
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hT2Rm_le : characteristic f ⊤ (2 * R m) ≤
        (10 : ℝ) ^ (ρ + η) * ((2 : ℝ) ^ m) ^ (ρ + η) := by
      have h1 := hRstar (2 * R m) h2Rm_geR
      have h2 : (2 * R m) ^ (ρ + η) ≤ (10 * (2 : ℝ) ^ m) ^ (ρ + η) :=
        Real.rpow_le_rpow (by positivity) (by linarith) hρη_pos.le
      exact h1.trans (h2.trans_eq (Real.mul_rpow (by norm_num) (by positivity)))
    have hW_le : W ≤ (4 * (10 : ℝ) ^ (ρ + η) + 2 * K_f) * ((2 : ℝ) ^ m) ^ (ρ + η) := by
      have hsum := (sum_abs_divisor_closedBall_le_characteristic hf hRm_ge1
        (by linarith : R m < 2 * R m) (hD_fin m)).2
      have hratio : 2 * R m / (2 * R m - R m) = 2 := by field_simp [hRm_pos.ne']; ring
      rw [hratio] at hsum
      have hK_le : K_f ≤ K_f * ((2 : ℝ) ^ m) ^ (ρ + η) := le_mul_of_one_le_right hKf_nn h2m_pow_ge1
      linarith
    have hcard_le_W : ((S m).card : ℝ) ≤ W := by
      calc ((S m).card : ℝ)
          = ∑ _ ∈ S m, (1 : ℝ) := by simp
        _ ≤ ∑ u ∈ S m, |(divisor f (Metric.closedBall (0 : ℂ) (R m)) u : ℝ)| := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            have hu_ne : divisor f (Metric.closedBall (0 : ℂ) (R m)) u ≠ 0 :=
              (hD_fin m).mem_toFinset.mp hu
            exact_mod_cast Int.one_le_abs hu_ne
    have hS1_le : ((S m).card : ℝ) + 1 ≤ C₁ * ‖z‖ ^ (ρ + η) := by
      have h1 : ((S m).card : ℝ) + 1 ≤ C₁ * ((2 : ℝ) ^ m) ^ (ρ + η) := by
        dsimp only [C₁]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2m_rpow_le (by linarith))
    have hW_le_z : W ≤ C₁ * ‖z‖ ^ (ρ + η) := by
      have h1 : W ≤ C₁ * ((2 : ℝ) ^ m) ^ (ρ + η) := by
        dsimp only [C₁]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2m_rpow_le (by linarith))
    have hS_ball : ∀ a ∈ S m, ‖a‖ < R m := fun a ha ↦ by
      have ha_supp : a ∈ (divisor f (Metric.closedBall (0 : ℂ) (R m))).support :=
        (hD_fin m).mem_toFinset.mp ha
      have ha_le : ‖a‖ ≤ R m := by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          (divisor f (Metric.closedBall (0 : ℂ) (R m))).supportWithinDomain ha_supp
      refine lt_of_le_of_ne ha_le fun heq ↦ ha_supp ?_
      exact hsph a (by simpa [Metric.mem_sphere, dist_zero_right] using heq)
    have hδ_pos : 0 < δ m := by dsimp only [δ]; positivity
    have hza_ge : ∀ a ∈ S m, δ m ≤ ‖z - a‖ := fun a ha ↦ by
      have hnot_iUnion : ‖z‖ ∉ ⋃ b ∈ S m, Set.Ioo (‖b‖ - δ m) (‖b‖ + δ m) := fun hmem ↦
        hz_notB ⟨⟨hzm_lo, hzm_hi⟩, hmem⟩
      have hnot_Ioo : ‖z‖ ∉ Set.Ioo (‖a‖ - δ m) (‖a‖ + δ m) := fun hmem ↦
        hnot_iUnion (Set.mem_biUnion ha hmem)
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot_Ioo
      have habs : δ m ≤ |‖z‖ - ‖a‖| := by
        rcases hnot_Ioo with hle | hge
        · exact (by linarith : δ m ≤ -(‖z‖ - ‖a‖)).trans (neg_le_abs _)
        · exact (by linarith : δ m ≤ ‖z‖ - ‖a‖).trans (le_abs_self _)
      exact habs.trans (abs_norm_sub_norm_le z a)
    have hm_le_z : (m : ℝ) + 1 ≤ ‖z‖ := by
      have h1 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
      exact h1.trans hzm_lo
    have hlog_arg_le : 2 * R m / δ m ≤ (10 * C₁) * ‖z‖ ^ (ρ + η + 3) := by
      have h_eq : 2 * R m / δ m = 2 * R m * ((m : ℝ) + 1) ^ 2 * (((S m).card : ℝ) + 1) := by
        dsimp only [δ]
        rw [div_div_eq_mul_div, div_one]
        ring
      have hRm_5z : R m ≤ 5 * ‖z‖ := hRm_hi.le.trans (by linarith)
      have hm_sq : ((m : ℝ) + 1) ^ 2 ≤ ‖z‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hm_le_z 2
      have hprod : 2 * R m * ((m : ℝ) + 1) ^ 2 * (((S m).card : ℝ) + 1) ≤
          2 * (5 * ‖z‖) * ‖z‖ ^ 2 * (C₁ * ‖z‖ ^ (ρ + η)) := by
        gcongr
      have hrpow_id : ‖z‖ * ‖z‖ ^ 2 * ‖z‖ ^ (ρ + η) = ‖z‖ ^ (ρ + η + 3) := by
        calc ‖z‖ * ‖z‖ ^ 2 * ‖z‖ ^ (ρ + η)
            = ‖z‖ ^ (3 : ℕ) * ‖z‖ ^ (ρ + η) := by ring
          _ = ‖z‖ ^ ((3 : ℕ) : ℝ) * ‖z‖ ^ (ρ + η) := by rw [Real.rpow_natCast]
          _ = ‖z‖ ^ (((3 : ℕ) : ℝ) + (ρ + η)) := (Real.rpow_add hz_pos _ _).symm
          _ = ‖z‖ ^ (ρ + η + 3) := by congr 1; norm_num; ring
      rw [h_eq]
      exact hprod.trans_eq (by linear_combination (10 * C₁) * hrpow_id)
    have hlog_bd : Real.log (2 * R m / δ m) ≤
        (Real.log (10 * C₁) / Real.log 2 + (ρ + η + 3)) * Real.log ‖z‖ := by
      have h1 : Real.log (2 * R m / δ m) ≤ Real.log ((10 * C₁) * ‖z‖ ^ (ρ + η + 3)) :=
        Real.log_le_log (div_pos (by linarith) hδ_pos) hlog_arg_le
      rw [Real.log_mul (by linarith : 10 * C₁ ≠ 0) (Real.rpow_pos_of_pos hz_pos _).ne',
        Real.log_rpow hz_pos] at h1
      have hlogC : Real.log (10 * C₁) ≤ (Real.log (10 * C₁) / Real.log 2) * Real.log ‖z‖ :=
        (le_mul_of_one_le_right (Real.log_nonneg (by linarith : 1 ≤ 10 * C₁))
          hone_le_div).trans_eq (by ring)
      linarith
    have hB_eq :
        ∑ᶠ a ∈ Metric.ball (0 : ℂ) (R m),
          (divisor f (Metric.closedBall (0 : ℂ) (R m)) a : ℝ) *
            Real.log ‖blaschkeFactor (R m) a z‖ =
        ∑ a ∈ S m,
          (divisor f (Metric.closedBall (0 : ℂ) (R m)) a : ℝ) *
            Real.log ‖blaschkeFactor (R m) a z‖ := by
      refine finsum_mem_eq_sum_of_subset _ (fun a ha ↦ ?_)
        (fun a ha ↦ mem_ball_zero_iff.mpr (hS_ball a ha))
      simp only [Set.mem_inter_iff, Function.mem_support, mul_ne_zero_iff, Int.cast_ne_zero] at ha
      exact (hD_fin m).mem_toFinset.mpr ha.2.1
    have hB_le :
        |∑ᶠ a ∈ Metric.ball (0 : ℂ) (R m),
            (divisor f (Metric.closedBall (0 : ℂ) (R m)) a : ℝ) *
              Real.log ‖blaschkeFactor (R m) a z‖| ≤
          C₁ * (Real.log (10 * C₁) / Real.log 2 + (ρ + η + 3)) * Real.log ‖z‖ *
            ‖z‖ ^ (ρ + η) := by
      rw [hB_eq]
      have htri :
          |∑ a ∈ S m,
              (divisor f (Metric.closedBall (0 : ℂ) (R m)) a : ℝ) *
                Real.log ‖blaschkeFactor (R m) a z‖| ≤
            ∑ a ∈ S m,
              |(divisor f (Metric.closedBall (0 : ℂ) (R m)) a : ℝ)| *
                |Real.log ‖blaschkeFactor (R m) a z‖| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun a _ ↦ abs_mul _ _
      have hterm :
          ∑ a ∈ S m,
              |(divisor f (Metric.closedBall (0 : ℂ) (R m)) a : ℝ)| *
                |Real.log ‖blaschkeFactor (R m) a z‖| ≤
            W * ((Real.log (10 * C₁) / Real.log 2 + (ρ + η + 3)) * Real.log ‖z‖) := by
        calc ∑ a ∈ S m,
                |(divisor f (Metric.closedBall (0 : ℂ) (R m)) a : ℝ)| *
                  |Real.log ‖blaschkeFactor (R m) a z‖|
            ≤ ∑ a ∈ S m,
                |(divisor f (Metric.closedBall (0 : ℂ) (R m)) a : ℝ)| *
                  Real.log (2 * R m / δ m) := by
              refine Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact abs_log_norm_blaschkeFactor_le hRm_pos (hS_ball a ha)
                (mem_ball_zero_iff.mp hz_ball).le hδ_pos (hza_ge a ha)
          _ = W * Real.log (2 * R m / δ m) := (Finset.sum_mul _ _ _).symm
          _ ≤ W * ((Real.log (10 * C₁) / Real.log 2 + (ρ + η + 3)) * Real.log ‖z‖) :=
              mul_le_mul_of_nonneg_left hlog_bd hW_nn
      have hlog_coef_nn : 0 ≤ (Real.log (10 * C₁) / Real.log 2 + (ρ + η + 3)) * Real.log ‖z‖ :=
        mul_nonneg (add_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le)
          (by linarith)) (hlog2_pos.le.trans hlog2_le)
      calc |∑ a ∈ S m,
              (divisor f (Metric.closedBall (0 : ℂ) (R m)) a : ℝ) *
                Real.log ‖blaschkeFactor (R m) a z‖|
          ≤ W * ((Real.log (10 * C₁) / Real.log 2 + (ρ + η + 3)) * Real.log ‖z‖) :=
            htri.trans hterm
        _ ≤ (C₁ * ‖z‖ ^ (ρ + η)) *
              ((Real.log (10 * C₁) / Real.log 2 + (ρ + η + 3)) * Real.log ‖z‖) :=
            mul_le_mul_of_nonneg_right hW_le_z hlog_coef_nn
        _ = C₁ * (Real.log (10 * C₁) / Real.log 2 + (ρ + η + 3)) * Real.log ‖z‖ *
              ‖z‖ ^ (ρ + η) := by ring
    rw [hpj]
    calc |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 (R m) z +
            ∑ᶠ a ∈ Metric.ball (0 : ℂ) (R m),
              (divisor f (Metric.closedBall (0 : ℂ) (R m)) a : ℝ) *
                Real.log ‖blaschkeFactor (R m) a z‖|
        ≤ |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 (R m) z| +
            |∑ᶠ a ∈ Metric.ball (0 : ℂ) (R m),
              (divisor f (Metric.closedBall (0 : ℂ) (R m)) a : ℝ) *
                Real.log ‖blaschkeFactor (R m) a z‖| := abs_add_le _ _
      _ ≤ C₂ * Real.log ‖z‖ * ‖z‖ ^ (ρ + η) := by
          dsimp only [C₂]
          linarith
  have hlim : Tendsto (fun r : ℝ ↦ C₂ * Real.log r / r ^ η) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using
      ((isLittleO_log_rpow_atTop hη_pos).tendsto_div_nhds_zero).const_mul C₂
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hlim.eventually (Iic_mem_nhds zero_lt_one))
  let m₀ : ℕ := max m₁ (⌈R₀⌉₊ + 1)
  have hm₁_m₀ : m₁ ≤ m₀ := le_max_left _ _
  have hm₀_ge1 : 1 ≤ m₀ := hm₁_ge1.trans hm₁_m₀
  have hR₀_pow : R₀ ≤ (2 : ℝ) ^ m₀ := by
    have h1 : R₀ ≤ (m₀ : ℝ) :=
      (Nat.le_ceil R₀).trans (by exact_mod_cast (Nat.le_succ _).trans (le_max_right m₁ _))
    exact h1.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  let E : Set ℝ := E₀ ∪ Set.Ioc (1 : ℝ) ((2 : ℝ) ^ m₀) ∪ ⋃ k : ℕ, B (m₀ + k)
  have hE_sub : E ⊆ Set.Ioi 1 := by
    intro r hr
    rcases hr with (hr0 | hr1) | hr2
    · exact hr0.2
    · exact hr1.1
    · obtain ⟨k, hkr⟩ := Set.mem_iUnion.mp hr2
      have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (m₀ + k) := by
        have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (m₀ + k) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      exact Set.mem_Ioi.mpr (by linarith [hkr.1.1])
  have hE_meas : MeasurableSet E := by
    refine (hE₀_meas.union measurableSet_Ioc).union (MeasurableSet.iUnion fun k ↦ ?_)
    exact measurableSet_Icc.inter (Finset.measurableSet_biUnion (S (m₀ + k)) fun _ _ ↦
      measurableSet_Ioo)
  have hE₂_vol : volume (⋃ k : ℕ, B (m₀ + k)) < ⊤ := by
    have hsum_le : volume (⋃ k : ℕ, B (m₀ + k)) ≤
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) / (((m₀ + k : ℕ) : ℝ) + 1) ^ 2) := by
      refine (measure_iUnion_le _).trans (tsum_le_tsum fun k ↦ ?_)
      exact volume_dyadicExclusion_le (S (m₀ + k)) (m₀ + k)
    have htsum_lt : (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) / (((m₀ + k : ℕ) : ℝ) + 1) ^ 2)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (summable_two_div_add_sq m₀)]
      exact ENNReal.ofReal_lt_top
    exact hsum_le.trans_lt htsum_lt
  have hE_vol : volume E < ⊤ := by
    have hE₁_vol : volume (Set.Ioc (1 : ℝ) ((2 : ℝ) ^ m₀)) < ⊤ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    calc volume E
        ≤ volume (E₀ ∪ Set.Ioc (1 : ℝ) ((2 : ℝ) ^ m₀)) + volume (⋃ k : ℕ, B (m₀ + k)) :=
          measure_union_le _ _
      _ ≤ (volume E₀ + volume (Set.Ioc (1 : ℝ) ((2 : ℝ) ^ m₀))) + volume (⋃ k : ℕ, B (m₀ + k)) :=
          add_le_add (measure_union_le _ _) le_rfl
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hE₀_vol ▸ ENNReal.zero_lt_top,
          hE₁_vol⟩, hE₂_vol⟩
  refine ⟨E, hE_sub, hE_meas, hE_vol, MeasureTheory.hasFiniteLogMeasure_of_volume_lt_top hE_vol, ?_⟩
  intro z hz1 hz_notE
  have hz_notE₀ : ‖z‖ ∉ E₀ := fun h ↦ hz_notE (Or.inl (Or.inl h))
  have hz_notE₁ : ‖z‖ ∉ Set.Ioc (1 : ℝ) ((2 : ℝ) ^ m₀) := fun h ↦ hz_notE (Or.inl (Or.inr h))
  have hz_notE₂ : ‖z‖ ∉ ⋃ k : ℕ, B (m₀ + k) := fun h ↦ hz_notE (Or.inr h)
  have hfz_good : AnalyticAt ℂ f z ∧ f z ≠ 0 := by
    by_contra hbad
    exact hz_notE₀ ⟨⟨z, hbad, rfl⟩, hz1⟩
  have hz_gt_m₀ : (2 : ℝ) ^ m₀ < ‖z‖ := by
    by_contra! hle
    exact hz_notE₁ ⟨hz1, hle⟩
  have hex_pow : ∃ n : ℕ, ‖z‖ < (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact ⟨n, hn.trans_le (by exact_mod_cast Nat.lt_two_pow_self.le)⟩
  let n : ℕ := Nat.find hex_pow
  have hn_gt : ‖z‖ < (2 : ℝ) ^ n := Nat.find_spec hex_pow
  have hm₀_lt_n : m₀ < n := by
    by_contra! hle
    have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ m₀ := pow_le_pow_right₀ (by norm_num) hle
    linarith
  let m : ℕ := n - 1
  have hm₀_m : m₀ ≤ m := by omega
  have hm_succ : m + 1 = n := by omega
  have hzm_lo : (2 : ℝ) ^ m ≤ ‖z‖ := by
    by_contra! hlt
    exact Nat.find_min hex_pow (by omega : m < n) hlt
  have hzm_hi : ‖z‖ ≤ (2 : ℝ) ^ (m + 1) := (hm_succ ▸ hn_gt).le
  have hz_notB : ‖z‖ ∉ B m := fun hmem ↦ by
    apply hz_notE₂
    refine Set.mem_iUnion.mpr ⟨m - m₀, ?_⟩
    simpa [Nat.add_sub_cancel' hm₀_m] using hmem
  have hlog_le_1 : |Real.log ‖f z‖| ≤ C₂ * Real.log ‖z‖ * ‖z‖ ^ (ρ + η) :=
    hbound_m m (hm₁_m₀.trans hm₀_m) z hzm_lo hzm_hi hz_notB hfz_good.1 hfz_good.2
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz1
  have hzη_pos : 0 < ‖z‖ ^ η := Real.rpow_pos_of_pos hz_pos η
  have hC₂_log_le : C₂ * Real.log ‖z‖ ≤ ‖z‖ ^ η := by
    have hle1 := hR₀ ‖z‖ (hR₀_pow.trans hz_gt_m₀.le)
    exact (div_le_one hzη_pos).mp hle1
  have hlog_le_rpow : |Real.log ‖f z‖| ≤ ‖z‖ ^ (ρ + ε) := by
    calc |Real.log ‖f z‖|
        ≤ (C₂ * Real.log ‖z‖) * ‖z‖ ^ (ρ + η) := hlog_le_1
      _ ≤ ‖z‖ ^ η * ‖z‖ ^ (ρ + η) :=
          mul_le_mul_of_nonneg_right hC₂_log_le (Real.rpow_nonneg hz_pos.le _)
      _ = ‖z‖ ^ (ρ + ε) := by
          rw [← Real.rpow_add hz_pos]
          congr 1
          dsimp only [η]
          ring
  have hbounds := abs_le.mp hlog_le_rpow
  have hfz_pos : 0 < ‖f z‖ := norm_pos_iff.mpr hfz_good.2
  refine ⟨hfz_good.1, hfz_good.2, ?_, ?_⟩
  · simpa [Real.exp_log hfz_pos] using Real.exp_le_exp.mpr hbounds.1
  · simpa [Real.exp_log hfz_pos] using Real.exp_le_exp.mpr hbounds.2

end ValueDistribution
