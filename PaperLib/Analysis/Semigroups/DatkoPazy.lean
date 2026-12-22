module

public import PaperLib.Analysis.Semigroups.Spectral
public import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
public import TauCeti.Analysis.Semigroups.Multiplication.Lp.BoundedBelow

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# The Datko–Pazy Stability Theorem and Canonical Bounded Perturbations

This module establishes the Datko–Pazy `Lᵖ` integrability characterization of uniform exponential
stability (`1 ≤ p < ∞`) for strongly continuous one-parameter semigroups (`C₀`-semigroups) on
Banach spaces, together with canonical bounded and complex-linear bounded perturbations and
infinite-dimensional witnesses on `ℓ²(ℕ, ℝ)`.

## Main declarations

* `StronglyContinuousSemigroup.HasGrowthBound.integrableOn_norm_rpow`,
  `StronglyContinuousSemigroup.HasGrowthBound.setIntegral_Ioi_norm_rpow_le`,
  `StronglyContinuousSemigroup.HasGrowthBound.integrableOn_norm_sq`,
  `StronglyContinuousSemigroup.HasGrowthBound.setIntegral_Ioi_norm_sq_le`,
  `StronglyContinuousSemigroup.IsUniformlyExponentiallyStable.integrableOn_norm_rpow`,
  `StronglyContinuousSemigroup.IsUniformlyExponentiallyStable.integrableOn_norm_sq` — forward `Lᵖ`
  and `L²` orbit integrability and explicit bounds under negative exponential growth bounds or
  uniform exponential stability.
* `StronglyContinuousSemigroup.isUniformlyExponentiallyStable_of_setIntegral_Ioc_norm_rpow_le`,
  `StronglyContinuousSemigroup.isUniformlyExponentiallyStable_of_setIntegral_Ioc_norm_sq_le` — the
  quantitative Datko–Pazy theorem: a uniform finite-horizon `Lᵖ` or `L²` orbit bound implies
  uniform exponential stability.
* `StronglyContinuousSemigroup.exists_setIntegral_Ioc_norm_rpow_le_of_integrableOn`,
  `StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_integrableOn_norm_rpow`,
  `StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_integrableOn_norm_sq`,
  `StronglyContinuousSemigroup.isUniformlyExponentiallyStable_datkoPazy_tfae` — the full
  unconditional Datko–Pazy theorem via dominated convergence and the Baire category theorem.
* `StronglyContinuousSemigroup.boundedPerturb`, `StronglyContinuousSemigroup.boundedPerturb_def`,
  `StronglyContinuousSemigroup.boundedPerturb_generator`,
  `StronglyContinuousSemigroup.eq_boundedPerturb_iff_generator_eq`,
  `StronglyContinuousSemigroup.HasGrowthBound.boundedPerturb` — canonical bounded perturbations
  of `C₀`-semigroups on real Banach spaces.
* `StronglyContinuousSemigroup.complexPerturb`, `StronglyContinuousSemigroup.complexPerturb_def`,
  `StronglyContinuousSemigroup.complexPerturb_generator`,
  `StronglyContinuousSemigroup.isComplexLinear_complexPerturb`,
  `StronglyContinuousSemigroup.complexGenerator_complexPerturb`,
  `StronglyContinuousSemigroup.eq_complexPerturb_iff_complexGenerator_eq`,
  `StronglyContinuousSemigroup.HasGrowthBound.complexPerturb` — canonical complex-linear bounded
  perturbations on complex Banach spaces.
* `ofLpMultiplication_const_one_integrableOn_norm_sq`, `not_integrableOn_norm_sq_id_lp_two` —
  infinite-dimensional positive and negative benchmark witnesses on `lp (fun _ : ℕ ↦ ℝ) 2`.

## References

* Belabbas Madani, Zohra Bendaoud, *Exponential stability of c0-semigroup via Lyapunov
  inequality in Banach space*, arXiv:2104.01424 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace TauCeti.Semigroups

namespace StronglyContinuousSemigroup

/-! ### Section 1: Forward `Lᵖ` orbit integrability -/

section ForwardIntegrability

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma norm_realOperator_apply_rpow_le {S : StronglyContinuousSemigroup X} {ε M p : ℝ}
    (hb : S.HasGrowthBound (-ε) M) (hp : 0 < p) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    ‖S.realOperator t x‖ ^ p ≤ (M * ‖x‖) ^ p * Real.exp (-(p * ε) * t) := by
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  have hnorm : ‖S.realOperator t x‖ ≤ (M * ‖x‖) * Real.exp (-ε * t) := by
    calc ‖S.realOperator t x‖
        ≤ ‖S.realOperator t‖ * ‖x‖ := (S.realOperator t).le_opNorm x
      _ ≤ (M * Real.exp (-ε * t)) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg x)
      _ = (M * ‖x‖) * Real.exp (-ε * t) := by ring
  have hrpow : ‖S.realOperator t x‖ ^ p ≤ ((M * ‖x‖) * Real.exp (-ε * t)) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) hnorm hp.le
  rw [Real.mul_rpow (mul_nonneg hM (norm_nonneg x)) (Real.exp_nonneg _), ← Real.exp_mul] at hrpow
  simpa only [show (-ε * t) * p = -(p * ε) * t by ring] using hrpow

variable [CompleteSpace X]

/-- Under a negative growth bound `S.HasGrowthBound (-ε) M` (`ε > 0`), every `p`-th power orbit
norm `t ↦ ‖S.realOperator t x‖ ^ p` (`p > 0`) is integrable on `(0, ∞)`. -/
theorem HasGrowthBound.integrableOn_norm_rpow {S : StronglyContinuousSemigroup X} {ε M p : ℝ}
    (hb : S.HasGrowthBound (-ε) M) (hε : 0 < ε) (hp : 0 < p) (x : X) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ p) (Set.Ioi 0) := by
  have hcont : Continuous (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ p) :=
    (S.continuous_realOperator_apply x).norm.rpow_const fun _ ↦ Or.inr hp.le
  have hdom : IntegrableOn (fun t : ℝ ↦ (M * ‖x‖) ^ p * Real.exp (-(p * ε) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(p * ε)) (by nlinarith) 0).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact norm_realOperator_apply_rpow_le hb hp x ht.le

/-- Explicit `Lᵖ` orbit integral bound under a negative growth bound `S.HasGrowthBound (-ε) M`
(`ε > 0`, `p > 0`): `∫ t in (0, ∞), ‖S.realOperator t x‖ ^ p ≤ M ^ p / (p * ε) * ‖x‖ ^ p`. -/
theorem HasGrowthBound.setIntegral_Ioi_norm_rpow_le {S : StronglyContinuousSemigroup X}
    {ε M p : ℝ} (hb : S.HasGrowthBound (-ε) M) (hε : 0 < ε) (hp : 0 < p) (x : X) :
    ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ p ≤ M ^ p / (p * ε) * ‖x‖ ^ p := by
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  have hint_lhs : IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ p) (Set.Ioi 0) :=
    hb.integrableOn_norm_rpow hε hp x
  have hint_rhs : IntegrableOn
      (fun t : ℝ ↦ (M * ‖x‖) ^ p * Real.exp (-(p * ε) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(p * ε)) (by nlinarith) 0).const_mul _
  calc ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ p
      ≤ ∫ t in Set.Ioi (0 : ℝ), (M * ‖x‖) ^ p * Real.exp (-(p * ε) * t) :=
        setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun t ht ↦
          norm_realOperator_apply_rpow_le hb hp x ht.le
    _ = (M * ‖x‖) ^ p * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(p * ε) * t) :=
        integral_const_mul _ _
    _ = (M * ‖x‖) ^ p * (-Real.exp (-(p * ε) * 0) / (-(p * ε))) := by
        rw [integral_exp_mul_Ioi (a := -(p * ε)) (by nlinarith) 0]
    _ = M ^ p / (p * ε) * ‖x‖ ^ p := by
        rw [mul_zero, Real.exp_zero, Real.mul_rpow hM (norm_nonneg x)]
        have hpe : p * ε ≠ 0 := by positivity
        field_simp

/-- Under a negative growth bound `S.HasGrowthBound (-ε) M` (`ε > 0`), every squared orbit norm
`t ↦ ‖S.realOperator t x‖ ^ 2` is integrable on `(0, ∞)`. -/
theorem HasGrowthBound.integrableOn_norm_sq {S : StronglyContinuousSemigroup X} {ε M : ℝ}
    (hb : S.HasGrowthBound (-ε) M) (hε : 0 < ε) (x : X) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ 2) (Set.Ioi 0) := by
  simpa only [← Real.rpow_two] using hb.integrableOn_norm_rpow hε (by norm_num) x

/-- Explicit `L²` orbit integral bound under a negative growth bound `S.HasGrowthBound (-ε) M`
(`ε > 0`): `∫ t in (0, ∞), ‖S.realOperator t x‖ ^ 2 ≤ M ^ 2 / (2 * ε) * ‖x‖ ^ 2`. -/
theorem HasGrowthBound.setIntegral_Ioi_norm_sq_le {S : StronglyContinuousSemigroup X} {ε M : ℝ}
    (hb : S.HasGrowthBound (-ε) M) (hε : 0 < ε) (x : X) :
    ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ 2 ≤ M ^ 2 / (2 * ε) * ‖x‖ ^ 2 := by
  simpa only [← Real.rpow_two] using hb.setIntegral_Ioi_norm_rpow_le hε (by norm_num) x

/-- Every uniformly exponentially stable `C₀`-semigroup on a Banach space has `Lᵖ`-integrable
orbit norms on `(0, ∞)` for every `p > 0`. -/
theorem IsUniformlyExponentiallyStable.integrableOn_norm_rpow
    {S : StronglyContinuousSemigroup X} (h : S.IsUniformlyExponentiallyStable)
    {p : ℝ} (hp : 0 < p) (x : X) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ p) (Set.Ioi 0) := by
  obtain ⟨ε, hε, M, hb⟩ := S.isUniformlyExponentiallyStable_iff.mp h
  exact hb.integrableOn_norm_rpow hε hp x

/-- Every uniformly exponentially stable `C₀`-semigroup on a Banach space has `L²`-integrable
orbit norms on `(0, ∞)`. -/
theorem IsUniformlyExponentiallyStable.integrableOn_norm_sq
    {S : StronglyContinuousSemigroup X} (h : S.IsUniformlyExponentiallyStable) (x : X) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ 2) (Set.Ioi 0) := by
  obtain ⟨ε, hε, M, hb⟩ := S.isUniformlyExponentiallyStable_iff.mp h
  exact hb.integrableOn_norm_sq hε x

end ForwardIntegrability

/-! ### Section 2: Quantitative Datko–Pazy Theorem -/

section QuantitativeDatkoPazy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma integrableOn_Ioc_norm_rpow (S : StronglyContinuousSemigroup X) {p : ℝ}
    (hp : 0 ≤ p) (x : X) (a b : ℝ) :
    IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ p) (Set.Ioc a b) := by
  have hcont : Continuous (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ p) :=
    (S.continuous_realOperator_apply x).norm.rpow_const fun _ ↦ Or.inr hp
  exact (hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

private lemma hasGrowthBound_zero_of_setIntegral_Ioc_norm_rpow_le
    (S : StronglyContinuousSemigroup X) {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    (hint : ∀ (x : X) (s : ℝ), 0 < s →
      ∫ t in Set.Ioc 0 s, ‖S.realOperator t x‖ ^ p ≤ C * ‖x‖ ^ p) :
    ∃ K : ℝ, S.HasGrowthBound 0 K := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  set B : ℝ := M * Real.exp (max ω 0 * 1)
  have hB_one : 1 ≤ B := by
    have h1 : 1 ≤ Real.exp (max ω 0 * 1) :=
      Real.one_le_exp (mul_nonneg (le_max_right ω 0) zero_le_one)
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ M * Real.exp (max ω 0 * 1) :=
          mul_le_mul hb.one_le h1 zero_le_one (by linarith [hb.one_le])
  set K : ℝ := max B ((B ^ p * C) ^ (1 / p))
  have hK_one : 1 ≤ K := hB_one.trans (le_max_left _ _)
  have hBpC_le : B ^ p * C ≤ K ^ p := by
    have hpow : (B ^ p * C) ^ (1 / p) ≤ K := le_max_right _ _
    have hle := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hpow hp_pos.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hle
  refine ⟨K, hasGrowthBound_of_bound hK_one fun t ht ↦ ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one]
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x ↦ ?_
  rcases le_or_gt t 1 with ht1 | ht1
  · have hBt : ‖S.realOperator t‖ ≤ B := hb.norm_le_mul_exp_max_zero_mul_of_le ht ht1
    exact ((S.realOperator t).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hBt.trans (le_max_left _ _)) (norm_nonneg x))
  · have ht_pos : 0 < t := lt_trans zero_lt_one ht1
    have ht1_nn : 0 ≤ t - 1 := sub_nonneg.mpr ht1.le
    have hsub : Set.Ioc (t - 1) t ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc_left ht1_nn
    have hpoint : ∀ u ∈ Set.Ioc (t - 1) t,
        ‖S.realOperator t x‖ ^ p ≤ B ^ p * ‖S.realOperator u x‖ ^ p := by
      intro u hu
      have hu_nn : 0 ≤ u := ht1_nn.trans hu.1.le
      have htu_nn : 0 ≤ t - u := sub_nonneg.mpr hu.2
      have htu_le : t - u ≤ 1 := by linarith [hu.1]
      have hcomp : S.realOperator t x = S.realOperator (t - u) (S.realOperator u x) := by
        rw [← S.realOperator_add_apply (t - u) u htu_nn hu_nn, sub_add_cancel]
      have hBu : ‖S.realOperator (t - u)‖ ≤ B :=
        hb.norm_le_mul_exp_max_zero_mul_of_le htu_nn htu_le
      have hle : ‖S.realOperator t x‖ ≤ B * ‖S.realOperator u x‖ := by
        rw [hcomp]
        exact ((S.realOperator (t - u)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hBu (norm_nonneg _))
      calc ‖S.realOperator t x‖ ^ p
          ≤ (B * ‖S.realOperator u x‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) hle hp_pos.le
        _ = B ^ p * ‖S.realOperator u x‖ ^ p := Real.mul_rpow (by linarith) (norm_nonneg _)
    have hint_const : ∫ _u in Set.Ioc (t - 1) t, ‖S.realOperator t x‖ ^ p =
        ‖S.realOperator t x‖ ^ p := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith), sub_sub_cancel,
        one_mul]
    have hint_sub : IntegrableOn (fun u : ℝ ↦ ‖S.realOperator u x‖ ^ p) (Set.Ioc (t - 1) t) :=
      integrableOn_Ioc_norm_rpow S hp_pos.le x (t - 1) t
    have hint_full : IntegrableOn (fun u : ℝ ↦ ‖S.realOperator u x‖ ^ p) (Set.Ioc 0 t) :=
      integrableOn_Ioc_norm_rpow S hp_pos.le x 0 t
    have hpow_le : ‖S.realOperator t x‖ ^ p ≤ (K * ‖x‖) ^ p := by
      calc ‖S.realOperator t x‖ ^ p
          = ∫ _u in Set.Ioc (t - 1) t, ‖S.realOperator t x‖ ^ p := hint_const.symm
        _ ≤ ∫ u in Set.Ioc (t - 1) t, B ^ p * ‖S.realOperator u x‖ ^ p :=
            setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              (hint_sub.const_mul _) measurableSet_Ioc hpoint
        _ = B ^ p * ∫ u in Set.Ioc (t - 1) t, ‖S.realOperator u x‖ ^ p := integral_const_mul _ _
        _ ≤ B ^ p * ∫ u in Set.Ioc 0 t, ‖S.realOperator u x‖ ^ p := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact setIntegral_mono_set hint_full
              (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsub.eventuallySubset
        _ ≤ B ^ p * (C * ‖x‖ ^ p) := mul_le_mul_of_nonneg_left (hint x t ht_pos) (by positivity)
        _ = (B ^ p * C) * ‖x‖ ^ p := by ring
        _ ≤ K ^ p * ‖x‖ ^ p :=
            mul_le_mul_of_nonneg_right hBpC_le (Real.rpow_nonneg (norm_nonneg _) _)
        _ = (K * ‖x‖) ^ p := (Real.mul_rpow (by linarith) (norm_nonneg x)).symm
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp_pos).mp hpow_le

/-- **Quantitative Datko–Pazy Theorem (`Lᵖ`, `1 ≤ p`)**: if a `C₀`-semigroup `S` on a Banach
space satisfies a uniform finite-horizon `Lᵖ` orbit bound
`∫ t in (0, s], ‖S.realOperator t x‖ ^ p ≤ C * ‖x‖ ^ p` for all `x : X` and `s > 0`, then `S` is
uniformly exponentially stable. -/
theorem isUniformlyExponentiallyStable_of_setIntegral_Ioc_norm_rpow_le
    (S : StronglyContinuousSemigroup X) {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    (hint : ∀ (x : X) (s : ℝ), 0 < s →
      ∫ t in Set.Ioc 0 s, ‖S.realOperator t x‖ ^ p ≤ C * ‖x‖ ^ p) :
    S.IsUniformlyExponentiallyStable := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨K, hb⟩ := hasGrowthBound_zero_of_setIntegral_Ioc_norm_rpow_le S hp hC hint
  have hK_one : 1 ≤ K := hb.one_le
  set T₀ : ℝ := 2 ^ p * K ^ p * C + 1
  have hT₀_pos : 0 < T₀ := by positivity
  have hnorm_T₀ : ‖S.realOperator T₀‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hint_T₀ : IntegrableOn (fun u : ℝ ↦ ‖S.realOperator u x‖ ^ p) (Set.Ioc 0 T₀) :=
      integrableOn_Ioc_norm_rpow S hp_pos.le x 0 T₀
    have hpoint : ∀ u ∈ Set.Ioc (0 : ℝ) T₀,
        ‖S.realOperator T₀ x‖ ^ p ≤ K ^ p * ‖S.realOperator u x‖ ^ p := by
      intro u hu
      have hTu_nn : 0 ≤ T₀ - u := sub_nonneg.mpr hu.2
      have hcomp : S.realOperator T₀ x = S.realOperator (T₀ - u) (S.realOperator u x) := by
        rw [← S.realOperator_add_apply (T₀ - u) u hTu_nn hu.1.le, sub_add_cancel]
      have hK_bd : ‖S.realOperator (T₀ - u)‖ ≤ K := by
        simpa [zero_mul] using hb.bound (T₀ - u) hTu_nn
      have hle : ‖S.realOperator T₀ x‖ ≤ K * ‖S.realOperator u x‖ := by
        rw [hcomp]
        exact ((S.realOperator (T₀ - u)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hK_bd (norm_nonneg _))
      calc ‖S.realOperator T₀ x‖ ^ p
          ≤ (K * ‖S.realOperator u x‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) hle hp_pos.le
        _ = K ^ p * ‖S.realOperator u x‖ ^ p := Real.mul_rpow (by linarith) (norm_nonneg _)
    have hint_const : ∫ _u in Set.Ioc (0 : ℝ) T₀, ‖S.realOperator T₀ x‖ ^ p =
        T₀ * ‖S.realOperator T₀ x‖ ^ p := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT₀_pos.le, sub_zero]
    have hcoeff : K ^ p * C ≤ T₀ / 2 ^ p := by
      rw [le_div_iff₀ (by positivity)]
      dsimp only [T₀]
      linarith
    have hmul_le : T₀ * ‖S.realOperator T₀ x‖ ^ p ≤ T₀ * ((1 / 2 : ℝ) * ‖x‖) ^ p := by
      calc T₀ * ‖S.realOperator T₀ x‖ ^ p
          = ∫ _u in Set.Ioc (0 : ℝ) T₀, ‖S.realOperator T₀ x‖ ^ p := hint_const.symm
        _ ≤ ∫ u in Set.Ioc (0 : ℝ) T₀, K ^ p * ‖S.realOperator u x‖ ^ p :=
            setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              (hint_T₀.const_mul _) measurableSet_Ioc hpoint
        _ = K ^ p * ∫ u in Set.Ioc (0 : ℝ) T₀, ‖S.realOperator u x‖ ^ p := integral_const_mul _ _
        _ ≤ K ^ p * (C * ‖x‖ ^ p) := mul_le_mul_of_nonneg_left (hint x T₀ hT₀_pos) (by positivity)
        _ = (K ^ p * C) * ‖x‖ ^ p := by ring
        _ ≤ (T₀ / 2 ^ p) * ‖x‖ ^ p :=
            mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (norm_nonneg _) _)
        _ = T₀ * ((1 / 2 : ℝ) * ‖x‖) ^ p := by
            rw [Real.mul_rpow (by norm_num) (norm_nonneg x), one_div, Real.inv_rpow (by norm_num)]
            ring
    have hrpow_le : ‖S.realOperator T₀ x‖ ^ p ≤ ((1 / 2 : ℝ) * ‖x‖) ^ p :=
      le_of_mul_le_mul_left hmul_le hT₀_pos
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp_pos).mp hrpow_le
  refine S.isUniformlyExponentiallyStable_iff_exists_norm_lt_one.mpr
    ⟨T₀.toNNReal, Real.toNNReal_pos.mpr hT₀_pos, ?_⟩
  rw [← S.realOperator_def T₀]
  exact hnorm_T₀.trans_lt (by norm_num)

/-- **Quantitative Datko–Pazy Theorem (`L²`)**: if a `C₀`-semigroup `S` on a Banach space
satisfies a uniform finite-horizon `L²` orbit bound
`∫ t in (0, s], ‖S.realOperator t x‖ ^ 2 ≤ C * ‖x‖ ^ 2` for all `x : X` and `s > 0`, then `S` is
uniformly exponentially stable. -/
theorem isUniformlyExponentiallyStable_of_setIntegral_Ioc_norm_sq_le
    (S : StronglyContinuousSemigroup X) {C : ℝ} (hC : 0 ≤ C)
    (hint : ∀ (x : X) (s : ℝ), 0 < s →
      ∫ t in Set.Ioc 0 s, ‖S.realOperator t x‖ ^ 2 ≤ C * ‖x‖ ^ 2) :
    S.IsUniformlyExponentiallyStable := by
  refine S.isUniformlyExponentiallyStable_of_setIntegral_Ioc_norm_rpow_le (p := 2) (by norm_num)
    hC fun x s hs ↦ ?_
  simpa only [← Real.rpow_two] using hint x s hs

end QuantitativeDatkoPazy

/-! ### Section 3: Full Unconditional Datko–Pazy Theorem via Baire Category -/

section DatkoPazyBaire

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma continuous_setIntegral_Ioc_norm_rpow (S : StronglyContinuousSemigroup X)
    {p : ℝ} (hp : 1 ≤ p) (m : ℕ) :
    Continuous (fun x : X ↦ ∫ t in Set.Ioc (0 : ℝ) (m : ℝ), ‖S.realOperator t x‖ ^ p) := by
  have hp_nn : 0 ≤ p := zero_le_one.trans hp
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  set B : ℝ := M * Real.exp (max ω 0 * (m : ℝ))
  rw [continuous_iff_continuousAt]
  intro x₀
  refine continuousAt_of_dominated (μ := volume.restrict (Set.Ioc (0 : ℝ) (m : ℝ)))
    (bound := fun _ : ℝ ↦ (B * (‖x₀‖ + 1)) ^ p) ?_ ?_ ?_ ?_
  · refine .of_forall fun x ↦ ?_
    exact ((S.continuous_realOperator_apply x).norm.rpow_const
      fun _ ↦ Or.inr hp_nn).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hx_le : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have hdist : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      linarith [norm_sub_norm_le x x₀]
    have hBt : ‖S.realOperator t‖ ≤ B := hb.norm_le_mul_exp_max_zero_mul_of_le ht.1.le ht.2
    have hnorm : ‖S.realOperator t x‖ ≤ B * (‖x₀‖ + 1) := by
      calc ‖S.realOperator t x‖
          ≤ ‖S.realOperator t‖ * ‖x‖ := (S.realOperator t).le_opNorm x
        _ ≤ B * (‖x₀‖ + 1) := mul_le_mul hBt hx_le (norm_nonneg x) (by positivity [hb.one_le])
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm hp_nn
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · refine .of_forall fun t ↦ ?_
    exact ((S.realOperator t).continuous.continuousAt.norm.rpow_const (Or.inr hp_nn))

private lemma add_rpow_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ p
      ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) hmax hp
    _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two (le_max_of_le_left ha)
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two p)
        rcases le_total a b with hab | hab
        · rw [max_eq_right hab]
          exact le_add_of_nonneg_left (Real.rpow_nonneg ha p)
        · rw [max_eq_left hab]
          exact le_add_of_nonneg_right (Real.rpow_nonneg hb p)

/-- **Uniform `Lᵖ` finite-horizon bound from pointwise orbit integrability**: if a `C₀`-semigroup
`S` on a Banach space satisfies `IntegrableOn (fun t ↦ ‖S.realOperator t x‖ ^ p) (Ioi 0)`
(`1 ≤ p`) for every `x : X`, then there exists `C ≥ 0` such that
`∫ t in (0, s], ‖S.realOperator t x‖ ^ p ≤ C * ‖x‖ ^ p` for all `x : X` and `s > 0`. -/
theorem exists_setIntegral_Ioc_norm_rpow_le_of_integrableOn
    (S : StronglyContinuousSemigroup X) {p : ℝ} (hp : 1 ≤ p)
    (hint : ∀ x : X, MeasureTheory.IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ p)
      (Set.Ioi 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : X) (s : ℝ), 0 < s →
      ∫ t in Set.Ioc 0 s, ‖S.realOperator t x‖ ^ p ≤ C * ‖x‖ ^ p := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let φ : ℕ → X → ℝ := fun m x ↦ ∫ t in Set.Ioc (0 : ℝ) (m : ℝ), ‖S.realOperator t x‖ ^ p
  let F : ℕ → Set X := fun k ↦ ⋂ m : ℕ, {x : X | φ m x ≤ (k : ℝ)}
  have hF_closed : ∀ k : ℕ, IsClosed (F k) := fun k ↦
    isClosed_iInter fun m ↦
      isClosed_le (continuous_setIntegral_Ioc_norm_rpow S hp m) continuous_const
  have hF_union : ⋃ k : ℕ, F k = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ?_
    set I_x : ℝ := ∫ t in Set.Ioi (0 : ℝ), ‖S.realOperator t x‖ ^ p
    refine ⟨⌈I_x⌉₊, Set.mem_iInter.mpr fun m ↦ ?_⟩
    have hle_I : φ m x ≤ I_x := setIntegral_mono_set (hint x)
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        Set.Ioc_subset_Ioi_self.eventuallySubset
    exact hle_I.trans (Nat.le_ceil I_x)
  obtain ⟨k₀, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_union
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  set r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hclosedBall : Metric.closedBall x₀ r ⊆ F k₀ := by
    intro y hy
    have hlt : dist y x₀ < ε := (Metric.mem_closedBall.mp hy).trans_lt (half_lt_self hε)
    exact interior_subset (hball (Metric.mem_ball.mpr hlt))
  have hφ_x₀ : ∀ m : ℕ, φ m x₀ ≤ (k₀ : ℝ) := fun m ↦
    Set.mem_iInter.mp (hclosedBall (Metric.mem_closedBall_self hr.le)) m
  have hφ_ball : ∀ (m : ℕ) {z : X}, ‖z‖ ≤ r → φ m z ≤ 2 ^ (p + 1) * (k₀ : ℝ) := by
    intro m z hz
    have hxz : x₀ + z ∈ Metric.closedBall x₀ r := by
      rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have hφ_xz : φ m (x₀ + z) ≤ (k₀ : ℝ) := Set.mem_iInter.mp (hclosedBall hxz) m
    have hint_z : IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t z‖ ^ p) (Set.Ioc 0 (m : ℝ)) :=
      integrableOn_Ioc_norm_rpow S hp_pos.le z 0 m
    have hint_xz : IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t (x₀ + z)‖ ^ p)
        (Set.Ioc 0 (m : ℝ)) := integrableOn_Ioc_norm_rpow S hp_pos.le (x₀ + z) 0 m
    have hint_x₀ : IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x₀‖ ^ p) (Set.Ioc 0 (m : ℝ)) :=
      integrableOn_Ioc_norm_rpow S hp_pos.le x₀ 0 m
    have hpoint : ∀ t ∈ Set.Ioc (0 : ℝ) (m : ℝ), ‖S.realOperator t z‖ ^ p ≤
        2 ^ p * (‖S.realOperator t (x₀ + z)‖ ^ p + ‖S.realOperator t x₀‖ ^ p) := by
      intro t _
      have htri : ‖S.realOperator t z‖ ≤
          ‖S.realOperator t (x₀ + z)‖ + ‖S.realOperator t x₀‖ := by
        have heq : S.realOperator t z = S.realOperator t (x₀ + z) - S.realOperator t x₀ := by
          rw [(S.realOperator t).map_add, add_sub_cancel_left]
        rw [heq]
        exact norm_sub_le _ _
      exact (Real.rpow_le_rpow (norm_nonneg _) htri hp_pos.le).trans
        (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hp_pos.le)
    calc φ m z
        ≤ ∫ t in Set.Ioc (0 : ℝ) (m : ℝ),
            2 ^ p * (‖S.realOperator t (x₀ + z)‖ ^ p + ‖S.realOperator t x₀‖ ^ p) :=
          setIntegral_mono_on hint_z ((hint_xz.add hint_x₀).const_mul _) measurableSet_Ioc hpoint
      _ = 2 ^ p * (φ m (x₀ + z) + φ m x₀) := by
          rw [integral_const_mul, integral_add hint_xz hint_x₀]
      _ ≤ 2 ^ p * ((k₀ : ℝ) + (k₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hφ_xz (hφ_x₀ m)) (Real.rpow_nonneg zero_le_two p)
      _ = 2 ^ (p + 1) * (k₀ : ℝ) := by
          rw [Real.rpow_add_one two_ne_zero p]
          ring
  refine ⟨(2 ^ (p + 1) * (k₀ : ℝ)) / r ^ p, by positivity, fun x s hs ↦ ?_⟩
  set m : ℕ := ⌈s⌉₊
  have hs_le_m : s ≤ (m : ℝ) := Nat.le_ceil s
  have hsub : Set.Ioc (0 : ℝ) s ⊆ Set.Ioc 0 (m : ℝ) := Set.Ioc_subset_Ioc_right hs_le_m
  have hle_m : ∫ t in Set.Ioc 0 s, ‖S.realOperator t x‖ ^ p ≤ φ m x :=
    setIntegral_mono_set (integrableOn_Ioc_norm_rpow S hp_pos.le x 0 m)
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsub.eventuallySubset
  rcases eq_or_ne x 0 with rfl | hx_ne
  · simp only [_root_.map_zero, norm_zero, Real.zero_rpow hp_pos.ne', integral_zero, mul_zero,
      le_refl]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    set z : X := (r / ‖x‖) • x
    have hz_norm : ‖z‖ ≤ r := by
      dsimp only [z]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hx_pos.le),
        div_mul_cancel₀ _ hx_pos.ne']
    have hscale : φ m z = (r ^ p / ‖x‖ ^ p) * φ m x := by
      dsimp only [φ, z]
      have hfun : (fun t : ℝ ↦ ‖S.realOperator t ((r / ‖x‖) • x)‖ ^ p) =
          fun t : ℝ ↦ (r ^ p / ‖x‖ ^ p) * ‖S.realOperator t x‖ ^ p := by
        ext t
        rw [map_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hx_pos.le),
          Real.mul_rpow (div_nonneg hr.le hx_pos.le) (norm_nonneg _),
          Real.div_rpow hr.le hx_pos.le]
      rw [hfun, integral_const_mul]
    have hbd_z := hφ_ball m hz_norm
    rw [hscale] at hbd_z
    have hφ_m_le : φ m x ≤ ((2 ^ (p + 1) * (k₀ : ℝ)) / r ^ p) * ‖x‖ ^ p := by
      have hrp : 0 < r ^ p := Real.rpow_pos_of_pos hr p
      have hxp : 0 < ‖x‖ ^ p := Real.rpow_pos_of_pos hx_pos p
      have hmul := mul_le_mul_of_nonneg_right hbd_z (div_nonneg hxp.le hrp.le)
      calc φ m x = (r ^ p / ‖x‖ ^ p) * φ m x * (‖x‖ ^ p / r ^ p) := by
            field_simp [hrp.ne', hxp.ne']
        _ ≤ (2 ^ (p + 1) * (k₀ : ℝ)) * (‖x‖ ^ p / r ^ p) := hmul
        _ = ((2 ^ (p + 1) * (k₀ : ℝ)) / r ^ p) * ‖x‖ ^ p := by ring
    exact hle_m.trans hφ_m_le

/-- **Datko–Pazy Theorem (`Lᵖ`, `1 ≤ p`)**: a `C₀`-semigroup `S` on a Banach space is uniformly
exponentially stable if and only if every orbit norm `t ↦ ‖S.realOperator t x‖ ^ p` is
integrable on `(0, ∞)`. -/
theorem isUniformlyExponentiallyStable_iff_integrableOn_norm_rpow
    (S : StronglyContinuousSemigroup X) {p : ℝ} (hp : 1 ≤ p) :
    S.IsUniformlyExponentiallyStable ↔
      ∀ x : X, MeasureTheory.IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ p) (Set.Ioi 0) := by
  refine ⟨fun h x ↦ h.integrableOn_norm_rpow (lt_of_lt_of_le zero_lt_one hp) x, fun hint ↦ ?_⟩
  obtain ⟨C, hC, hbd⟩ := S.exists_setIntegral_Ioc_norm_rpow_le_of_integrableOn hp hint
  exact S.isUniformlyExponentiallyStable_of_setIntegral_Ioc_norm_rpow_le hp hC hbd

/-- **Datko–Pazy Theorem (`L²`)**: a `C₀`-semigroup `S` on a Banach space is uniformly
exponentially stable if and only if every squared orbit norm `t ↦ ‖S.realOperator t x‖ ^ 2` is
integrable on `(0, ∞)`. -/
theorem isUniformlyExponentiallyStable_iff_integrableOn_norm_sq
    (S : StronglyContinuousSemigroup X) :
    S.IsUniformlyExponentiallyStable ↔
      ∀ x : X, MeasureTheory.IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ 2) (Set.Ioi 0) := by
  simpa only [← Real.rpow_two] using S.isUniformlyExponentiallyStable_iff_integrableOn_norm_rpow
    (p := 2) (by norm_num)

/-- Four-way Datko–Pazy equivalence for a `C₀`-semigroup `S` on a Banach space (`1 ≤ p`):
(1) `S.IsUniformlyExponentiallyStable`;
(2) uniform finite-horizon `Lᵖ` orbit bound `∫ t in (0, s], ‖S.realOperator t x‖ ^ p ≤ C * ‖x‖ ^ p`;
(3) pointwise `Lᵖ` orbit integrability on `(0, ∞)`;
(4) pointwise `L²` orbit integrability on `(0, ∞)`. -/
theorem isUniformlyExponentiallyStable_datkoPazy_tfae
    (S : StronglyContinuousSemigroup X) {p : ℝ} (hp : 1 ≤ p) :
    List.TFAE
      [ S.IsUniformlyExponentiallyStable,
        ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : X) (s : ℝ), 0 < s →
          ∫ t in Set.Ioc 0 s, ‖S.realOperator t x‖ ^ p ≤ C * ‖x‖ ^ p,
        ∀ x : X, MeasureTheory.IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ p) (Set.Ioi 0),
        ∀ x : X, MeasureTheory.IntegrableOn
          (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ 2) (Set.Ioi 0) ] := by
  tfae_have 1 → 3 := (S.isUniformlyExponentiallyStable_iff_integrableOn_norm_rpow hp).mp
  tfae_have 3 → 2 := S.exists_setIntegral_Ioc_norm_rpow_le_of_integrableOn hp
  tfae_have 2 → 1 := fun ⟨C, hC, hint⟩ ↦
    S.isUniformlyExponentiallyStable_of_setIntegral_Ioc_norm_rpow_le hp hC hint
  tfae_have 1 ↔ 4 := S.isUniformlyExponentiallyStable_iff_integrableOn_norm_sq
  tfae_finish

end DatkoPazyBaire

/-! ### Section 4: Canonical Bounded and Complex-Linear Bounded Perturbations -/

section BoundedPerturbation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The canonical bounded perturbation of a `C₀`-semigroup `S` on a real Banach space `X` by a
bounded linear operator `B : X →L[ℝ] X`, generated by `(B : X →ₗ[ℝ] X) +ᵥ S.generator`. -/
noncomputable def boundedPerturb (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) :
    StronglyContinuousSemigroup X :=
  (S.exists_generator_eq_vadd S.existsGrowthBound.choose_spec.choose_spec B).choose

/-- Definitional unfolding of `StronglyContinuousSemigroup.boundedPerturb`. -/
theorem boundedPerturb_def (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) :
    S.boundedPerturb B =
      (S.exists_generator_eq_vadd S.existsGrowthBound.choose_spec.choose_spec B).choose :=
  (rfl)

/-- The infinitesimal generator of `S.boundedPerturb B` is `(B : X →ₗ[ℝ] X) +ᵥ S.generator`. -/
@[simp]
theorem boundedPerturb_generator (S : StronglyContinuousSemigroup X) (B : X →L[ℝ] X) :
    (S.boundedPerturb B).generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator :=
  (S.exists_generator_eq_vadd S.existsGrowthBound.choose_spec.choose_spec B).choose_spec.1

/-- Uniqueness characterization of `S.boundedPerturb B` by its generator. -/
theorem eq_boundedPerturb_iff_generator_eq {S T : StronglyContinuousSemigroup X}
    {B : X →L[ℝ] X} :
    T = S.boundedPerturb B ↔ T.generator = (B : X →ₗ[ℝ] X) +ᵥ S.generator := by
  constructor
  · rintro rfl
    exact S.boundedPerturb_generator B
  · intro hgen
    exact eq_of_generator_eq (hgen.trans (S.boundedPerturb_generator B).symm)

/-- A growth bound `(ω, M)` of `S` yields the growth bound `(ω + M * ‖B‖, M)` for
`S.boundedPerturb B`. -/
theorem HasGrowthBound.boundedPerturb {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (B : X →L[ℝ] X) :
    (S.boundedPerturb B).HasGrowthBound (ω + M * ‖B‖) M := by
  obtain ⟨T, hTgen, hTbound⟩ := S.exists_generator_eq_vadd hb B
  have hEq : S.boundedPerturb B = T := (eq_boundedPerturb_iff_generator_eq.mpr hTgen).symm
  rwa [hEq]

end BoundedPerturbation

section ComplexBoundedPerturbation

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]

/-- The canonical complex-linear bounded perturbation of a `C₀`-semigroup `S` on a complex Banach
space `Z` by a bounded `ℂ`-linear operator `B : Z →L[ℂ] Z`. -/
noncomputable def complexPerturb (S : StronglyContinuousSemigroup Z) (B : Z →L[ℂ] Z) :
    StronglyContinuousSemigroup Z :=
  S.boundedPerturb (B.restrictScalars ℝ)

/-- Definitional unfolding of `StronglyContinuousSemigroup.complexPerturb`. -/
theorem complexPerturb_def (S : StronglyContinuousSemigroup Z) (B : Z →L[ℂ] Z) :
    S.complexPerturb B = S.boundedPerturb (B.restrictScalars ℝ) :=
  (rfl)

/-- The real infinitesimal generator of `S.complexPerturb B` is
`((B.restrictScalars ℝ : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z) +ᵥ S.generator`. -/
@[simp]
theorem complexPerturb_generator (S : StronglyContinuousSemigroup Z) (B : Z →L[ℂ] Z) :
    (S.complexPerturb B).generator =
      ((B.restrictScalars ℝ : Z →L[ℝ] Z) : Z →ₗ[ℝ] Z) +ᵥ S.generator := by
  rw [complexPerturb_def, boundedPerturb_generator]

private lemma complexPerturb_generator_eq_restrictScalars
    (S : StronglyContinuousSemigroup Z) (hS : S.IsComplexLinear) (B : Z →L[ℂ] Z) :
    (S.complexPerturb B).generator =
      ((B : Z →ₗ[ℂ] Z) +ᵥ S.complexGenerator hS).restrictScalars ℝ := by
  rw [complexPerturb_generator]
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · ext y
    simp only [LinearPMap.vadd_domain, LinearPMap.mem_restrictScalars_domain,
      S.complexGenerator_domain hS, S.mem_complexDomain_iff hS, S.generator_domain]
  · have hxC : x ∈ (S.complexGenerator hS).domain := by
      simpa only [LinearPMap.mem_restrictScalars_domain, LinearPMap.vadd_domain] using hx₂
    rw [LinearPMap.vadd_apply, LinearPMap.restrictScalars_apply, LinearPMap.vadd_apply]
    have hgen : S.generator ⟨x, hx₁⟩ = S.complexGenerator hS ⟨x, hxC⟩ := by
      exact (S.complexGenerator_apply hS ⟨x, hxC⟩).symm
    rw [hgen]
    rfl

/-- Complex-linearity is preserved under complex-linear bounded perturbations
`S.complexPerturb B`. -/
theorem isComplexLinear_complexPerturb (S : StronglyContinuousSemigroup Z)
    (hS : S.IsComplexLinear) (B : Z →L[ℂ] Z) :
    (S.complexPerturb B).IsComplexLinear :=
  isComplexLinear_of_generator_eq_restrictScalars (S.complexPerturb B)
    (complexPerturb_generator_eq_restrictScalars S hS B)

/-- The complex infinitesimal generator of `S.complexPerturb B` is
`(B : Z →ₗ[ℂ] Z) +ᵥ S.complexGenerator hS`. -/
@[simp]
theorem complexGenerator_complexPerturb (S : StronglyContinuousSemigroup Z)
    (hS : S.IsComplexLinear) (B : Z →L[ℂ] Z) :
    (S.complexPerturb B).complexGenerator (S.isComplexLinear_complexPerturb hS B) =
      (B : Z →ₗ[ℂ] Z) +ᵥ S.complexGenerator hS :=
  complexGenerator_eq_of_generator_eq_restrictScalars (S.complexPerturb B)
    (S.isComplexLinear_complexPerturb hS B)
    (complexPerturb_generator_eq_restrictScalars S hS B)

/-- Uniqueness characterization of `S.complexPerturb B` via its complex infinitesimal generator. -/
theorem eq_complexPerturb_iff_complexGenerator_eq {S T : StronglyContinuousSemigroup Z}
    (hS : S.IsComplexLinear) (hT : T.IsComplexLinear) {B : Z →L[ℂ] Z} :
    T = S.complexPerturb B ↔ T.complexGenerator hT = (B : Z →ₗ[ℂ] Z) +ᵥ S.complexGenerator hS := by
  constructor
  · rintro rfl
    exact S.complexGenerator_complexPerturb hS B
  · intro hgen
    refine eq_of_generator_eq ?_
    rw [← T.complexGenerator_restrictScalars hT, hgen,
      ← (S.complexPerturb B).complexGenerator_restrictScalars
        (S.isComplexLinear_complexPerturb hS B),
      S.complexGenerator_complexPerturb hS B]

/-- A growth bound `(ω, M)` of `S` yields the growth bound `(ω + M * ‖B‖, M)` for
`S.complexPerturb B`. -/
theorem HasGrowthBound.complexPerturb {S : StronglyContinuousSemigroup Z} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (B : Z →L[ℂ] Z) :
    (S.complexPerturb B).HasGrowthBound (ω + M * ‖B‖) M := by
  rw [complexPerturb_def]
  simpa only [ContinuousLinearMap.norm_restrictScalars] using
    hb.boundedPerturb (B.restrictScalars ℝ)

end ComplexBoundedPerturbation

end StronglyContinuousSemigroup

/-! ### Section 5: Infinite-Dimensional Benchmark Witnesses on `ℓ²(ℕ, ℝ)` -/

section Witnesses

/-- Positive infinite-dimensional witness on `lp (fun _ : ℕ ↦ ℝ) 2`: the damped multiplication
semigroup with constant multiplier `m ≡ 1` has `L²`-integrable orbits for every initial vector. -/
theorem ofLpMultiplication_const_one_integrableOn_norm_sq
    (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦
        ‖(StronglyContinuousSemigroup.ofLpMultiplication (ι := ℕ) (p := 2)
          (by norm_num) (fun _ ↦ (1 : ℝ)) 1 (fun _ ↦ le_rfl)).realOperator t x‖ ^ 2)
      (Set.Ioi 0) :=
  (StronglyContinuousSemigroup.ofLpMultiplication_hasGrowthBound (ι := ℕ) (p := 2)
    (by norm_num) (fun _ ↦ (1 : ℝ)) 1 (fun _ ↦ le_rfl)).integrableOn_norm_sq zero_lt_one x

/-- Negative infinite-dimensional witness on `lp (fun _ : ℕ ↦ ℝ) 2`: the identity semigroup fails
universal `L²` orbit integrability on `(0, ∞)`. -/
theorem not_integrableOn_norm_sq_id_lp_two :
    ¬ ∀ x : lp (fun _ : ℕ ↦ ℝ) 2,
      MeasureTheory.IntegrableOn
        (fun t : ℝ ↦
          ‖(StronglyContinuousSemigroup.id (lp (fun _ : ℕ ↦ ℝ) 2)).realOperator t x‖ ^ 2)
        (Set.Ioi 0) := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) :=
    ⟨⟨lp.single 2 0 1, 0, fun h ↦ by
      have hnorm : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)‖ = 1 := by
        rw [lp.norm_single (by norm_num), norm_one]
      rw [h, norm_zero] at hnorm
      exact zero_ne_one hnorm⟩⟩
  rw [← (StronglyContinuousSemigroup.id
    (lp (fun _ : ℕ ↦ ℝ) 2)).isUniformlyExponentiallyStable_iff_integrableOn_norm_sq]
  exact not_id_isUniformlyExponentiallyStable

end Witnesses

end TauCeti.Semigroups

end
