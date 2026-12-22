module

public import PaperLib.Analysis.Polynomial.RudinShapiro.ContinuousEquidistribution

/-!
# Saffari's Uniform Squared-Modulus Distribution and Eventual Concentration

This module proves the distribution-function form of Saffari's Conjecture (established by
B. Rodgers) for the Rudin–Shapiro polynomials $P_k, Q_k$ and their normalized unit-circle functions
$u_k(t) = P_k(e^{it}) / \sqrt{2^{k+1}}$ and $v_k(t) = Q_k(e^{it}) / \sqrt{2^{k+1}}$, together with
the eventual measure concentration bound around $|P_k(e^{it})|^2 = 2^k$:

1. **Uniform squared-modulus distribution on $[0, 2\pi)$ and `AddCircle (2 * π)`**: approximates
   $\mathbf{1}_{[\alpha, \beta]}$ above and below by continuous piecewise-linear tent functions and
   applies closed-unit-disk continuous equidistribution together with
   `Polynomial.integral_closedBall_comp_norm_sq` to prove
   $m(\{t \in [0, 2\pi) : |u_k(t)|^2 \in [\alpha, \beta]\}) \to 2\pi(\beta - \alpha)$ for all
   $0 \le \alpha \le \beta \le 1$ (and identically for $v_k$, in both `toReal` and `ENNReal`
   measure forms and on `AddCircle (2 * Real.pi)`).
2. **Eventual concentration around $2^k$**: specializes uniform squared-modulus distribution to the
   symmetric band $[(1 - |\eta|)/2, (1 + |\eta|)/2]$ ($|\eta| \le 1$, $\eta \ne 0$) to prove that
   for every $\varepsilon > 0$, eventually
   $m(\{t \in [0, 2\pi) : ||P_k(e^{it})|^2 - 2^k| \le |\eta|\, 2^k\}) < 2\pi(1 + \varepsilon)|\eta|$
   (and identically for $Q_k$ and on `AddCircle (2 * Real.pi)`).

## Main declarations

- `Polynomial.tendsto_volume_rudinShapiroNormP_sq_mem_Icc`,
  `Polynomial.tendsto_volume_rudinShapiroNormQ_sq_mem_Icc`,
  `Polynomial.tendsto_volume_rudinShapiroNormP_sq_mem_Icc_ennreal`,
  `Polynomial.tendsto_volume_rudinShapiroNormQ_sq_mem_Icc_ennreal`.
- `Polynomial.tendsto_volume_addCircle_rudinShapiroP_sq_mem_Icc`,
  `Polynomial.tendsto_volume_addCircle_rudinShapiroQ_sq_mem_Icc`,
  `Polynomial.tendsto_volume_addCircle_rudinShapiroP_sq_mem_Icc_ennreal`,
  `Polynomial.tendsto_volume_addCircle_rudinShapiroQ_sq_mem_Icc_ennreal`.
- `Polynomial.eventually_volume_norm_eval_rudinShapiroP_sq_sub_le`,
  `Polynomial.eventually_volume_norm_eval_rudinShapiroQ_sq_sub_le`,
  `Polynomial.eventually_volume_addCircle_norm_rudinShapiroP_sq_sub_le`,
  `Polynomial.eventually_volume_addCircle_norm_rudinShapiroQ_sq_sub_le`.

## References

* Tamás Erdélyi, *Improved results on the oscillation of the modulus of the Rudin-Shapiro
  polynomials on the unit circle*, arXiv:1802.02906 (2018) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open scoped Polynomial Real ENNReal

namespace Polynomial

/-! ### Tent Approximations and Squared-Modulus Distribution on $[0, 2\pi)$ -/

section SaffariInterval

private def tentUpper (α β δ r : ℝ) : ℝ :=
  max 0 (min 1 (min ((r - (α - δ)) / δ) ((β + δ - r) / δ)))

private lemma continuous_tentUpper (α β δ : ℝ) : Continuous (tentUpper α β δ) := by
  change Continuous fun r ↦ max 0 (min 1 (min ((r - (α - δ)) / δ) ((β + δ - r) / δ)))
  fun_prop

private lemma tentUpper_eq_one_of_mem_Icc {α β δ r : ℝ} (hδ : 0 < δ) (hr : r ∈ Set.Icc α β) :
    tentUpper α β δ r = 1 := by
  have h1 : 1 ≤ (r - (α - δ)) / δ := (one_le_div hδ).mpr (by linarith [hr.1])
  have h2 : 1 ≤ (β + δ - r) / δ := (one_le_div hδ).mpr (by linarith [hr.2])
  rw [tentUpper, min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

private lemma tentUpper_eq_zero_of_notMem_Ioo {α β δ r : ℝ} (hδ : 0 < δ)
    (hr : r ∉ Set.Ioo (α - δ) (β + δ)) : tentUpper α β δ r = 0 := by
  have hle : min ((r - (α - δ)) / δ) ((β + δ - r) / δ) ≤ 0 := by
    rcases le_or_gt r (α - δ) with h1 | h1
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
        (by linarith [not_lt.mp fun hlt ↦ hr ⟨h1, hlt⟩]) hδ.le)
  rw [tentUpper, max_eq_left ((min_le_right _ _).trans hle)]

private lemma integral_tentUpper_le {α β δ : ℝ} (hαβ : α ≤ β) (hδ : 0 < δ) :
    ∫ u in (0 : ℝ)..1, tentUpper α β δ u ≤ β - α + 2 * δ := by
  have hint1 : MeasureTheory.IntegrableOn (tentUpper α β δ) (Set.Ioc 0 1) MeasureTheory.volume :=
    (continuous_tentUpper α β δ).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint2 : MeasureTheory.IntegrableOn
      ((Set.Icc (α - δ) (β + δ)).indicator (fun _ ↦ (1 : ℝ)))
      (Set.Ioc 0 1) MeasureTheory.volume :=
    (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator
      isClosed_Icc.measurableSet
  calc ∫ u in (0 : ℝ)..1, tentUpper α β δ u
      = ∫ u in Set.Ioc (0 : ℝ) 1, tentUpper α β δ u := intervalIntegral.integral_of_le zero_le_one
    _ ≤ ∫ u in Set.Ioc (0 : ℝ) 1,
          (Set.Icc (α - δ) (β + δ)).indicator (fun _ ↦ (1 : ℝ)) u :=
        MeasureTheory.setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun u _ ↦ by
          by_cases hu : u ∈ Set.Icc (α - δ) (β + δ)
          · rw [Set.indicator_of_mem hu]; exact max_le zero_le_one (min_le_left _ _)
          · rw [Set.indicator_of_notMem hu]
            exact (tentUpper_eq_zero_of_notMem_Ioo hδ fun h ↦ hu (Set.Ioo_subset_Icc_self h)).le
    _ = (MeasureTheory.volume (Set.Ioc (0 : ℝ) 1 ∩ Set.Icc (α - δ) (β + δ))).toReal := by
        rw [MeasureTheory.setIntegral_indicator isClosed_Icc.measurableSet,
          MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def]
    _ ≤ (MeasureTheory.volume (Set.Icc (α - δ) (β + δ))).toReal :=
        ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
          (MeasureTheory.measure_mono Set.inter_subset_right)
    _ = β - α + 2 * δ := by rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring

private lemma le_integral_tentLower {α β δ : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1)
    (hδ : 0 < δ) (hgap : 2 * δ < β - α) :
    β - α - 2 * δ ≤ ∫ u in (0 : ℝ)..1, tentUpper (α + δ) (β - δ) δ u := by
  have hsub : Set.Icc (α + δ) (β - δ) ⊆ Set.Ioc 0 1 := fun _ hu ↦
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  calc β - α - 2 * δ
      = (MeasureTheory.volume (Set.Icc (α + δ) (β - δ))).toReal := by
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    _ = ∫ u in Set.Icc (α + δ) (β - δ), tentUpper (α + δ) (β - δ) δ u := by
        symm
        rw [MeasureTheory.setIntegral_congr_fun isClosed_Icc.measurableSet fun u hu ↦
          tentUpper_eq_one_of_mem_Icc hδ hu, MeasureTheory.setIntegral_const, smul_eq_mul,
          mul_one, MeasureTheory.measureReal_def]
    _ ≤ ∫ u in Set.Ioc (0 : ℝ) 1, tentUpper (α + δ) (β - δ) δ u :=
        MeasureTheory.setIntegral_mono_set
          ((continuous_tentUpper (α + δ) (β - δ) δ).continuousOn.integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self)
          (Filter.Eventually.of_forall fun _ ↦ le_max_left _ _) hsub.eventuallySubset
    _ = ∫ u in (0 : ℝ)..1, tentUpper (α + δ) (β - δ) δ u :=
        (intervalIntegral.integral_of_le zero_le_one).symm

private lemma toReal_volume_Ico_eq_integral_indicator {S : Set ℝ} (hS : MeasurableSet S) :
    (MeasureTheory.volume (Set.Ico (0 : ℝ) (2 * Real.pi) ∩ S)).toReal =
      ∫ t in (0 : ℝ)..(2 * Real.pi), S.indicator (fun _ ↦ (1 : ℝ)) t := by
  have hae : Set.Ico (0 : ℝ) (2 * Real.pi) ∩ S =ᵐ[MeasureTheory.volume]
      Set.Ioc (0 : ℝ) (2 * Real.pi) ∩ S :=
    MeasureTheory.Ico_ae_eq_Ioc.inter (Filter.EventuallyEqSet.refl _ _)
  rw [MeasureTheory.measure_congr hae, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    MeasureTheory.setIntegral_indicator hS, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
    MeasureTheory.measureReal_def]

private lemma intervalIntegrable_indicator_Ioc {S : Set ℝ} (hS : MeasurableSet S) :
    IntervalIntegrable (S.indicator (fun _ ↦ (1 : ℝ))) MeasureTheory.volume 0 (2 * Real.pi) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
  exact (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hS

private lemma tendsto_two_pi_integral_comp {u : ℕ → ℝ → ℂ} {g : ℝ → ℝ} (hg : Continuous g)
    (hu_eq : ∀ {f : ℂ → ℝ}, ContinuousOn f (Metric.closedBall 0 1) →
      Filter.Tendsto
        (fun k : ℕ ↦ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f (u k t))
        Filter.atTop
        (nhds (Real.pi⁻¹ * ∫ z in Metric.closedBall (0 : ℂ) 1, f z))) :
    Filter.Tendsto
      (fun k : ℕ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi), g (‖u k t‖ ^ 2))
      Filter.atTop (nhds (2 * Real.pi * ∫ s in (0 : ℝ)..1, g s)) := by
  have hcont : Continuous fun z : ℂ ↦ g (‖z‖ ^ 2) := hg.comp (by fun_prop)
  have ht := (hu_eq hcont.continuousOn).const_mul (2 * Real.pi)
  have hlhs : ∀ k : ℕ,
      2 * Real.pi * ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), g (‖u k t‖ ^ 2)) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), g (‖u k t‖ ^ 2) := fun k ↦ by
    rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  simpa only [hlhs, integral_closedBall_comp_norm_sq hg] using ht

private lemma tendsto_volume_sq_mem_Icc_of_equidist {u : ℕ → ℝ → ℂ}
    (hu_cont : ∀ k, Continuous (u k))
    (hu_eq : ∀ {f : ℂ → ℝ}, ContinuousOn f (Metric.closedBall 0 1) →
      Filter.Tendsto
        (fun k : ℕ ↦ (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f (u k t))
        Filter.atTop
        (nhds (Real.pi⁻¹ * ∫ z in Metric.closedBall (0 : ℂ) 1, f z)))
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto
      (fun k : ℕ ↦ (MeasureTheory.volume
        {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | ‖u k t‖ ^ 2 ∈ Set.Icc α β}).toReal)
      Filter.atTop (nhds (2 * Real.pi * (β - α))) := by
  have hmeas : ∀ k : ℕ, MeasurableSet {t : ℝ | ‖u k t‖ ^ 2 ∈ Set.Icc α β} := fun k ↦
    (isClosed_Icc.preimage (by fun_prop : Continuous fun t ↦ ‖u k t‖ ^ 2)).measurableSet
  have ha_eq : ∀ k : ℕ,
      (MeasureTheory.volume
        {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | ‖u k t‖ ^ 2 ∈ Set.Icc α β}).toReal =
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          {t : ℝ | ‖u k t‖ ^ 2 ∈ Set.Icc α β}.indicator (fun _ ↦ (1 : ℝ)) t := fun k ↦
    toReal_volume_Ico_eq_integral_indicator (hmeas k)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (8 * Real.pi)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hε_δ : 2 * Real.pi * (2 * δ) = ε / 2 := by
    dsimp only [δ]; field_simp [Real.pi_pos.ne']; ring
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_two_pi_integral_comp (continuous_tentUpper α β δ) hu_eq) (ε / 2) (by positivity)
  have hupper : ∀ k ≥ N₁, (MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
      ‖u k t‖ ^ 2 ∈ Set.Icc α β}).toReal < 2 * Real.pi * (β - α) + ε := fun k hk ↦ by
    rw [ha_eq k]
    have hmono : ∫ t in (0 : ℝ)..(2 * Real.pi),
          {t : ℝ | ‖u k t‖ ^ 2 ∈ Set.Icc α β}.indicator (fun _ ↦ (1 : ℝ)) t ≤
        ∫ t in (0 : ℝ)..(2 * Real.pi), tentUpper α β δ (‖u k t‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (intervalIntegrable_indicator_Ioc (hmeas k)) (((continuous_tentUpper α β δ).comp
          (by fun_prop : Continuous fun t ↦ ‖u k t‖ ^ 2)).intervalIntegrable 0 (2 * Real.pi))
        fun t _ ↦ ?_
      by_cases ht : ‖u k t‖ ^ 2 ∈ Set.Icc α β
      · rw [Set.indicator_of_mem (by exact ht)]; exact (tentUpper_eq_one_of_mem_Icc hδ ht).ge
      · rw [Set.indicator_of_notMem (by exact ht)]; exact le_max_left _ _
    have hclose := hN₁ k hk; rw [Real.dist_eq, abs_lt] at hclose
    have hbd : 2 * Real.pi * ∫ s in (0 : ℝ)..1, tentUpper α β δ s ≤
        2 * Real.pi * (β - α) + ε / 2 :=
      (mul_le_mul_of_nonneg_left (integral_tentUpper_le hαβ hδ) Real.two_pi_pos.le).trans_eq
        (by rw [mul_add, hε_δ])
    linarith
  by_cases hsmall : 2 * Real.pi * (β - α) < ε
  · refine ⟨N₁, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ENNReal.toReal_nonneg (a := MeasureTheory.volume
        {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | ‖u k t‖ ^ 2 ∈ Set.Icc α β})],
      by linarith [hupper k hk]⟩
  · have hgap : 2 * δ < β - α := by
      have hge : ε ≤ 2 * Real.pi * (β - α) := not_lt.mp hsmall
      have h2δ : 2 * δ = ε / (4 * Real.pi) := by dsimp only [δ]; ring
      have hlt : ε / (4 * Real.pi) < β - α := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
      linarith
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
      (tendsto_two_pi_integral_comp (continuous_tentUpper (α + δ) (β - δ) δ) hu_eq)
      (ε / 2) (by positivity)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hmono : ∫ t in (0 : ℝ)..(2 * Real.pi), tentUpper (α + δ) (β - δ) δ (‖u k t‖ ^ 2) ≤
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          {t : ℝ | ‖u k t‖ ^ 2 ∈ Set.Icc α β}.indicator (fun _ ↦ (1 : ℝ)) t := by
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
        (((continuous_tentUpper (α + δ) (β - δ) δ).comp
          (by fun_prop : Continuous fun t ↦ ‖u k t‖ ^ 2)).intervalIntegrable 0 (2 * Real.pi))
        (intervalIntegrable_indicator_Ioc (hmeas k)) fun t _ ↦ ?_
      by_cases ht : ‖u k t‖ ^ 2 ∈ Set.Icc α β
      · rw [Set.indicator_of_mem (by exact ht)]; exact max_le zero_le_one (min_le_left _ _)
      · rw [Set.indicator_of_notMem (by exact ht)]
        exact (tentUpper_eq_zero_of_notMem_Ioo hδ fun h ↦ by
          simp only [add_sub_cancel_right, sub_add_cancel] at h
          exact ht (Set.Ioo_subset_Icc_self h)).le
    have hclose := hN₂ k ((le_max_right N₁ N₂).trans hk); rw [Real.dist_eq, abs_lt] at hclose
    have hbd : 2 * Real.pi * (β - α) - ε / 2 ≤
        2 * Real.pi * ∫ s in (0 : ℝ)..1, tentUpper (α + δ) (β - δ) δ s := by
      calc 2 * Real.pi * (β - α) - ε / 2
          = 2 * Real.pi * (β - α - 2 * δ) := by dsimp only [δ]; field_simp [Real.pi_pos.ne']; ring
        _ ≤ 2 * Real.pi * ∫ s in (0 : ℝ)..1, tentUpper (α + δ) (β - δ) δ s :=
            mul_le_mul_of_nonneg_left (le_integral_tentLower hα hβ hδ hgap) Real.two_pi_pos.le
    have hlo : 2 * Real.pi * (β - α) - ε < (MeasureTheory.volume
        {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | ‖u k t‖ ^ 2 ∈ Set.Icc α β}).toReal := by
      rw [ha_eq k]; linarith
    exact ⟨by linarith, by linarith [hupper k ((le_max_left N₁ N₂).trans hk)]⟩

/-- **Saffari's uniform squared-modulus distribution** on `[0, 2π)` for $u_k$:
for all `0 ≤ α ≤ β ≤ 1`,
`m({t ∈ [0, 2π) : |u_k(t)|^2 ∈ [α, β]}) → 2π (β - α)` as `k → ∞`. -/
theorem tendsto_volume_rudinShapiroNormP_sq_mem_Icc {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        ‖rudinShapiroNormP k t‖ ^ 2 ∈ Set.Icc α β}).toReal)
      Filter.atTop (nhds (2 * Real.pi * (β - α))) :=
  tendsto_volume_sq_mem_Icc_of_equidist continuous_rudinShapiroNormP
    (fun hf ↦ tendsto_circleAverage_real_comp_rudinShapiroNormP hf) hα hαβ hβ

/-- **Saffari's uniform squared-modulus distribution** on `[0, 2π)` for $v_k$:
for all `0 ≤ α ≤ β ≤ 1`,
`m({t ∈ [0, 2π) : |v_k(t)|^2 ∈ [α, β]}) → 2π (β - α)` as `k → ∞`. -/
theorem tendsto_volume_rudinShapiroNormQ_sq_mem_Icc {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        ‖rudinShapiroNormQ k t‖ ^ 2 ∈ Set.Icc α β}).toReal)
      Filter.atTop (nhds (2 * Real.pi * (β - α))) :=
  tendsto_volume_sq_mem_Icc_of_equidist continuous_rudinShapiroNormQ
    (fun hf ↦ tendsto_circleAverage_real_comp_rudinShapiroNormQ hf) hα hαβ hβ

private lemma tendsto_ennreal_ofReal_volume_Ico {S : ℕ → Set ℝ} {L : ℝ}
    (hsub : ∀ k, S k ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (ht : Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume (S k)).toReal)
      Filter.atTop (nhds L)) :
    Filter.Tendsto (fun k : ℕ ↦ MeasureTheory.volume (S k))
      Filter.atTop (nhds (ENNReal.ofReal L)) :=
  (ENNReal.tendsto_ofReal ht).congr fun k ↦ ENNReal.ofReal_toReal
    ((MeasureTheory.measure_mono (hsub k)).trans_lt
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne

/-- `ENNReal` measure form of **Saffari's uniform squared-modulus distribution** on `[0, 2π)` for
$u_k$. -/
theorem tendsto_volume_rudinShapiroNormP_sq_mem_Icc_ennreal {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ MeasureTheory.volume
        {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | ‖rudinShapiroNormP k t‖ ^ 2 ∈ Set.Icc α β})
      Filter.atTop (nhds (ENNReal.ofReal (2 * Real.pi * (β - α)))) :=
  tendsto_ennreal_ofReal_volume_Ico (fun _ _ h ↦ h.1)
    (tendsto_volume_rudinShapiroNormP_sq_mem_Icc hα hαβ hβ)

/-- `ENNReal` measure form of **Saffari's uniform squared-modulus distribution** on `[0, 2π)` for
$v_k$. -/
theorem tendsto_volume_rudinShapiroNormQ_sq_mem_Icc_ennreal {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ MeasureTheory.volume
        {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | ‖rudinShapiroNormQ k t‖ ^ 2 ∈ Set.Icc α β})
      Filter.atTop (nhds (ENNReal.ofReal (2 * Real.pi * (β - α)))) :=
  tendsto_ennreal_ofReal_volume_Ico (fun _ _ h ↦ h.1)
    (tendsto_volume_rudinShapiroNormQ_sq_mem_Icc hα hαβ hβ)

end SaffariInterval

/-! ### Quotient Distribution on `AddCircle (2 * π)` and Eventual Concentration -/

section AddCircleAndConcentration

local instance instFactTwoPiPosSaffari : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma volume_addCircle_eq_Ico {A : Set (AddCircle (2 * Real.pi))} (hA : MeasurableSet A) :
    MeasureTheory.volume A =
      MeasureTheory.volume
        {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | (t : AddCircle (2 * Real.pi)) ∈ A} := by
  have hmp := AddCircle.measurePreserving_mk (2 * Real.pi) 0
  rw [← hmp.measure_preimage hA.nullMeasurableSet,
    MeasureTheory.Measure.restrict_apply (AddCircle.measurable_mk' hA), zero_add, Set.inter_comm]
  exact MeasureTheory.measure_congr
    (Filter.EventuallyEqSet.inter MeasureTheory.Ico_ae_eq_Ioc.symm
      (Filter.EventuallyEqSet.refl _ _))

private lemma tendsto_volume_addCircle_sq_mem_Icc_ennreal_of (p : ℕ → ℂ[X]) (u : ℕ → ℝ → ℂ)
    (hp_coe : ∀ k (t : ℝ),
      (p k).toAddCircle (t : AddCircle (2 * Real.pi)) / (√((2 : ℝ) ^ (k + 1)) : ℂ) = u k t)
    {α β : ℝ} (ht : Filter.Tendsto (fun k : ℕ ↦ MeasureTheory.volume
        {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | ‖u k t‖ ^ 2 ∈ Set.Icc α β})
      Filter.atTop (nhds (ENNReal.ofReal (2 * Real.pi * (β - α))))) :
    Filter.Tendsto
      (fun k : ℕ ↦ MeasureTheory.volume
        {x : AddCircle (2 * Real.pi) |
          ‖(p k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ)‖ ^ 2 ∈ Set.Icc α β})
      Filter.atTop (nhds (ENNReal.ofReal (2 * Real.pi * (β - α)))) := by
  refine ht.congr fun k ↦ ?_
  have hmeas : MeasurableSet {x : AddCircle (2 * Real.pi) |
      ‖(p k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ)‖ ^ 2 ∈ Set.Icc α β} :=
    (isClosed_Icc.preimage (by fun_prop)).measurableSet
  rw [volume_addCircle_eq_Ico hmeas]
  congr 1; ext t; simp only [Set.mem_ofPred_eq, hp_coe]

/-- **Saffari's uniform squared-modulus distribution** on `AddCircle (2 * π)` for $P_k$
(`ENNReal` measure form). -/
theorem tendsto_volume_addCircle_rudinShapiroP_sq_mem_Icc_ennreal {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        ‖(rudinShapiroP k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ)‖ ^ 2 ∈ Set.Icc α β})
      Filter.atTop (nhds (ENNReal.ofReal (2 * Real.pi * (β - α)))) :=
  tendsto_volume_addCircle_sq_mem_Icc_ennreal_of rudinShapiroP rudinShapiroNormP
    (fun k t ↦ by rw [toAddCircle_coe_eq_eval_exp, ← rudinShapiroNormP_def])
    (tendsto_volume_rudinShapiroNormP_sq_mem_Icc_ennreal hα hαβ hβ)

/-- **Saffari's uniform squared-modulus distribution** on `AddCircle (2 * π)` for $Q_k$
(`ENNReal` measure form). -/
theorem tendsto_volume_addCircle_rudinShapiroQ_sq_mem_Icc_ennreal {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        ‖(rudinShapiroQ k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ)‖ ^ 2 ∈ Set.Icc α β})
      Filter.atTop (nhds (ENNReal.ofReal (2 * Real.pi * (β - α)))) :=
  tendsto_volume_addCircle_sq_mem_Icc_ennreal_of rudinShapiroQ rudinShapiroNormQ
    (fun k t ↦ by rw [toAddCircle_coe_eq_eval_exp, ← rudinShapiroNormQ_def])
    (tendsto_volume_rudinShapiroNormQ_sq_mem_Icc_ennreal hα hαβ hβ)

private lemma tendsto_volume_addCircle_sq_mem_Icc_of (p : ℕ → ℂ[X]) {α β : ℝ} (hαβ : α ≤ β)
    (ht : Filter.Tendsto (fun k : ℕ ↦ MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        ‖(p k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ)‖ ^ 2 ∈ Set.Icc α β})
      Filter.atTop (nhds (ENNReal.ofReal (2 * Real.pi * (β - α))))) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        ‖(p k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ)‖ ^ 2 ∈
          Set.Icc α β}).toReal) Filter.atTop (nhds (2 * Real.pi * (β - α))) := by
  simpa only [Function.comp_def, ENNReal.toReal_ofReal
    (mul_nonneg Real.two_pi_pos.le (sub_nonneg.mpr hαβ))] using
    (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp ht

/-- **Saffari's uniform squared-modulus distribution** on `AddCircle (2 * π)` for $P_k$
(`toReal` form). -/
theorem tendsto_volume_addCircle_rudinShapiroP_sq_mem_Icc {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        ‖(rudinShapiroP k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ)‖ ^ 2 ∈
          Set.Icc α β}).toReal) Filter.atTop (nhds (2 * Real.pi * (β - α))) :=
  tendsto_volume_addCircle_sq_mem_Icc_of rudinShapiroP hαβ
    (tendsto_volume_addCircle_rudinShapiroP_sq_mem_Icc_ennreal hα hαβ hβ)

/-- **Saffari's uniform squared-modulus distribution** on `AddCircle (2 * π)` for $Q_k$
(`toReal` form). -/
theorem tendsto_volume_addCircle_rudinShapiroQ_sq_mem_Icc {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        ‖(rudinShapiroQ k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ)‖ ^ 2 ∈
          Set.Icc α β}).toReal) Filter.atTop (nhds (2 * Real.pi * (β - α))) :=
  tendsto_volume_addCircle_sq_mem_Icc_of rudinShapiroQ hαβ
    (tendsto_volume_addCircle_rudinShapiroQ_sq_mem_Icc_ennreal hα hαβ hβ)

private lemma norm_sq_div_two_pow_sub_one_iff (k : ℕ) (η : ℝ) (z : ℂ) :
    |‖z‖ ^ 2 - (2 ^ k : ℝ)| ≤ |η| * (2 ^ k : ℝ) ↔
      ‖z / (√((2 : ℝ) ^ (k + 1)) : ℂ)‖ ^ 2 ∈ Set.Icc ((1 - |η|) / 2) ((1 + |η|) / 2) := by
  have hnorm : ‖z / (√((2 : ℝ) ^ (k + 1)) : ℂ)‖ ^ 2 = ‖z‖ ^ 2 / (2 * (2 ^ k : ℝ)) := by
    rw [norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (by positivity), pow_succ' 2 k]
  rw [hnorm, Set.mem_Icc, abs_le]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(div_le_div_iff₀ two_pos (by positivity)).mpr (by linarith),
      (div_le_div_iff₀ (by positivity) two_pos).mpr (by linarith)⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  rw [div_le_div_iff₀ two_pos (by positivity)] at h1
  rw [div_le_div_iff₀ (by positivity) two_pos] at h2
  exact ⟨by linarith, by linarith⟩

private lemma eventually_lt_of_tendsto_saffari_band {M : Type*} [MeasurableSpace M]
    (μ : MeasureTheory.Measure M) (base : Set M) (val : ℕ → M → ℂ) {η ε : ℝ}
    (hη0 : η ≠ 0) (hε : 0 < ε)
    (ht : Filter.Tendsto (fun k : ℕ ↦ (μ {x ∈ base |
        ‖val k x / (√((2 : ℝ) ^ (k + 1)) : ℂ)‖ ^ 2 ∈
          Set.Icc ((1 - |η|) / 2) ((1 + |η|) / 2)}).toReal)
      Filter.atTop (nhds (2 * Real.pi * ((1 + |η|) / 2 - (1 - |η|) / 2)))) :
    ∀ᶠ k in Filter.atTop,
      (μ {x ∈ base | |‖val k x‖ ^ 2 - (2 ^ k : ℝ)| ≤ |η| * (2 ^ k : ℝ)}).toReal <
        2 * Real.pi * (1 + ε) * |η| := by
  rw [show 2 * Real.pi * ((1 + |η|) / 2 - (1 - |η|) / 2) = 2 * Real.pi * |η| by ring] at ht
  have hlt : 2 * Real.pi * |η| < 2 * Real.pi * (1 + ε) * |η| := by
    rw [mul_assoc 2 Real.pi (1 + ε), mul_assoc 2 Real.pi _]
    have hmul : Real.pi * |η| < Real.pi * ((1 + ε) * |η|) :=
      mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left (abs_pos.mpr hη0) (by linarith : 1 < 1 + ε))
        Real.pi_pos
    linarith
  refine (ht.eventually (eventually_lt_nhds hlt)).mono fun k hk ↦ ?_
  convert hk using 3; ext x; simp only [Set.mem_ofPred_eq, norm_sq_div_two_pow_sub_one_iff]

/-- Eventual Saffari concentration bound for `‖P_k(e^{it})‖^2` around `2^k`: for every
`η` with `|η| ≤ 1` and `η ≠ 0` and every `ε > 0`, eventually
`m({t ∈ [0, 2π) : ||P_k(e^{it})|^2 - 2^k| ≤ |η| 2^k}) < 2π(1 + ε)|η|`. -/
theorem eventually_volume_norm_eval_rudinShapiroP_sq_sub_le {η ε : ℝ}
    (hη : |η| ≤ 1) (hη0 : η ≠ 0) (hε : 0 < ε) :
    ∀ᶠ k in Filter.atTop, (MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        |‖(rudinShapiroP k).eval (Complex.exp (Complex.I * t))‖ ^ 2 - (2 ^ k : ℝ)| ≤
          |η| * (2 ^ k : ℝ)}).toReal < 2 * Real.pi * (1 + ε) * |η| := by
  refine eventually_lt_of_tendsto_saffari_band MeasureTheory.volume (Set.Ico 0 (2 * Real.pi))
    (fun k t ↦ (rudinShapiroP k).eval (Complex.exp (Complex.I * t))) hη0 hε ?_
  simpa only [← rudinShapiroNormP_def] using tendsto_volume_rudinShapiroNormP_sq_mem_Icc
    (α := (1 - |η|) / 2) (β := (1 + |η|) / 2)
    (by linarith [hη]) (by linarith [abs_nonneg η]) (by linarith [hη])

/-- Eventual Saffari concentration bound for `‖Q_k(e^{it})‖^2` around `2^k`: for every
`η` with `|η| ≤ 1` and `η ≠ 0` and every `ε > 0`, eventually
`m({t ∈ [0, 2π) : ||Q_k(e^{it})|^2 - 2^k| ≤ |η| 2^k}) < 2π(1 + ε)|η|`. -/
theorem eventually_volume_norm_eval_rudinShapiroQ_sq_sub_le {η ε : ℝ}
    (hη : |η| ≤ 1) (hη0 : η ≠ 0) (hε : 0 < ε) :
    ∀ᶠ k in Filter.atTop, (MeasureTheory.volume {t ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        |‖(rudinShapiroQ k).eval (Complex.exp (Complex.I * t))‖ ^ 2 - (2 ^ k : ℝ)| ≤
          |η| * (2 ^ k : ℝ)}).toReal < 2 * Real.pi * (1 + ε) * |η| := by
  refine eventually_lt_of_tendsto_saffari_band MeasureTheory.volume (Set.Ico 0 (2 * Real.pi))
    (fun k t ↦ (rudinShapiroQ k).eval (Complex.exp (Complex.I * t))) hη0 hε ?_
  simpa only [← rudinShapiroNormQ_def] using tendsto_volume_rudinShapiroNormQ_sq_mem_Icc
    (α := (1 - |η|) / 2) (β := (1 + |η|) / 2)
    (by linarith [hη]) (by linarith [abs_nonneg η]) (by linarith [hη])

private lemma eventually_addCircle_band_of_tendsto (p : ℕ → ℂ[X]) {η ε : ℝ}
    (hη0 : η ≠ 0) (hε : 0 < ε)
    (ht : Filter.Tendsto (fun k : ℕ ↦ (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        ‖(p k).toAddCircle x / (√((2 : ℝ) ^ (k + 1)) : ℂ)‖ ^ 2 ∈
          Set.Icc ((1 - |η|) / 2) ((1 + |η|) / 2)}).toReal)
      Filter.atTop (nhds (2 * Real.pi * ((1 + |η|) / 2 - (1 - |η|) / 2)))) :
    ∀ᶠ k in Filter.atTop, (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        |‖(p k).toAddCircle x‖ ^ 2 - (2 ^ k : ℝ)| ≤ |η| * (2 ^ k : ℝ)}).toReal <
        2 * Real.pi * (1 + ε) * |η| := by
  have h1 : ∀ k : ℕ, {x : AddCircle (2 * Real.pi) |
      |‖(p k).toAddCircle x‖ ^ 2 - (2 ^ k : ℝ)| ≤ |η| * (2 ^ k : ℝ)} =
      {x ∈ Set.univ | |‖(p k).toAddCircle x‖ ^ 2 - (2 ^ k : ℝ)| ≤ |η| * (2 ^ k : ℝ)} :=
    fun _ ↦ by ext x; simp
  simp_rw [h1]
  refine eventually_lt_of_tendsto_saffari_band MeasureTheory.volume Set.univ
    (fun k x ↦ (p k).toAddCircle x) hη0 hε ?_
  simpa only [Set.mem_univ, true_and] using ht

/-- Eventual Saffari concentration bound on `AddCircle (2 * π)` for `‖P_k.toAddCircle x‖^2`. -/
theorem eventually_volume_addCircle_norm_rudinShapiroP_sq_sub_le {η ε : ℝ}
    (hη : |η| ≤ 1) (hη0 : η ≠ 0) (hε : 0 < ε) :
    ∀ᶠ k in Filter.atTop, (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        |‖(rudinShapiroP k).toAddCircle x‖ ^ 2 - (2 ^ k : ℝ)| ≤
          |η| * (2 ^ k : ℝ)}).toReal < 2 * Real.pi * (1 + ε) * |η| :=
  eventually_addCircle_band_of_tendsto rudinShapiroP hη0 hε
    (tendsto_volume_addCircle_rudinShapiroP_sq_mem_Icc
      (by linarith [hη]) (by linarith [abs_nonneg η]) (by linarith [hη]))

/-- Eventual Saffari concentration bound on `AddCircle (2 * π)` for `‖Q_k.toAddCircle x‖^2`. -/
theorem eventually_volume_addCircle_norm_rudinShapiroQ_sq_sub_le {η ε : ℝ}
    (hη : |η| ≤ 1) (hη0 : η ≠ 0) (hε : 0 < ε) :
    ∀ᶠ k in Filter.atTop, (MeasureTheory.volume {x : AddCircle (2 * Real.pi) |
        |‖(rudinShapiroQ k).toAddCircle x‖ ^ 2 - (2 ^ k : ℝ)| ≤
          |η| * (2 ^ k : ℝ)}).toReal < 2 * Real.pi * (1 + ε) * |η| :=
  eventually_addCircle_band_of_tendsto rudinShapiroQ hη0 hε
    (tendsto_volume_addCircle_rudinShapiroQ_sq_mem_Icc
      (by linarith [hη]) (by linarith [abs_nonneg η]) (by linarith [hη]))

end AddCircleAndConcentration

end Polynomial
