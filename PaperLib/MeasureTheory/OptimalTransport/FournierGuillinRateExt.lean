/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import PaperLib.MeasureTheory.OptimalTransport.FournierGuillinHaar
public import PaperLib.MeasureTheory.OptimalTransport.MomentCompactness

import Mathlib.MeasureTheory.Integral.Pi
import PaperLib.MeasureTheory.OptimalTransport.EmpiricalWassersteinRate
import PaperLib.MeasureTheory.OptimalTransport.FournierGuillinSeries
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Fournier–Guillin Empirical $W_1$ Moment Convergence Rates

Quantitative non-asymptotic convergence rates for the expected $1$-Wasserstein distance between
a Borel probability measure $\mu$ on $\mathbb{R}^d$ with finite $q$-th moment ($q > 1$) and its
empirical measure $\hat{\mu}_n$ (Theorem 1 for $p = 1$ of Fournier and Guillin, 2015), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) by
combining the dyadic Haar-telescoping Kantorovich–Rubinstein bound, sharp binomial $L^1$
estimates, dyadic double-series bounds, and $1$-homogeneous rescaling:

1. **Uniform moment-scaled and per-law empirical $W_1$ rates**:
   `MeasureTheory.exists_fournierGuillinConst_empiricalMeasureOfFintype`,
   `MeasureTheory.exists_integral_wassersteinEDist_one_empiricalMeasureOfFintype_le_fournierGuillin`
   and `MeasureTheory.exists_fournierGuillinConst_empiricalMeasureOfFintype_succ`.
2. **Transfer to arbitrary i.i.d. sequences**:
   `MeasureTheory.exists_fournierGuillinConst_empiricalMeasure_iid` and
   `MeasureTheory.exists_integral_wassersteinEDist_one_empiricalMeasure_iid_le_fournierGuillin`.
3. **Non-vacuity and sharpness checks**: concrete witnesses on `EuclideanSpace ℝ (Fin 1)` and
   `EuclideanSpace ℝ (Fin 0)`, plus critical-exponent exclusions.

## Main results

* `MeasureTheory.exists_fournierGuillinConst_empiricalMeasureOfFintype`: uniform moment-explicit
  rate for `TauCeti.Probability.empiricalMeasureOfFintype` under `Measure.pi`.
* `MeasureTheory.exists_integral_wassersteinEDist_one_empiricalMeasureOfFintype_le_fournierGuillin`:
  per-law product-measure empirical $W_1$ rate.
* `MeasureTheory.exists_fournierGuillinConst_empiricalMeasureOfFintype_succ`: moment-explicit
  successor-sample rate for `Fin (n + 1)` samples.
* `MeasureTheory.exists_fournierGuillinConst_empiricalMeasure_iid` and
  `MeasureTheory.exists_integral_wassersteinEDist_one_empiricalMeasure_iid_le_fournierGuillin`:
  transfer to arbitrary i.i.d. sequences `TauCeti.Probability.empiricalMeasure`.
* `MeasureTheory.exists_euclidean_finOne_fournierGuillin_witness`,
  `MeasureTheory.exists_euclidean_finZero_fournierGuillin_witness`,
  `MeasureTheory.not_fournierGuillinExponentCond_one_two`, and
  `MeasureTheory.not_fournierGuillinExponentCond_three_three_halves`: non-vacuity and sharpness.

## References

* N. Fournier and A. Guillin, *On the rate of convergence in Wasserstein distance of the empirical
  measure*, Probab. Theory Relat. Fields **162** (2015), 707–738, Theorem 1 ($p = 1$),
  doi:10.1007/s00440-014-0583-7.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  **338**, Springer-Verlag, Berlin, 2009, Ch. 6, doi:10.1007/978-3-540-71050-9,
  ISBN 978-3-540-71049-3.
* R. M. Dudley, *Real Analysis and Probability*, 2nd ed., Cambridge University Press, 2002,
  doi:10.1017/cbo9780511755347.
* Yichen Zhou, Yanglei Song, Serdar Yüksel, *Robustness to Model Approximation, Model Learning
  From Data, and Sample Complexity in Wasserstein Regular MDPs*, arXiv:2410.14116 (2026) (source
  licensed under CC BY 4.0).

## Tags

optimal transport, Wasserstein distance, empirical measure, Fournier-Guillin rate
-/

public section

noncomputable section

open Filter Function ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Fournier–Guillin Theorem 1 ($p = 1$) on $\mathbb{R}^d$ and i.i.d. transfer -/

section MainTheorem

private lemma hasFiniteMoment_one_of_ofReal {X : Type*} [MeasurableSpace X]
    [EDist X] {q : ℝ} (hq : 1 ≤ q) {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ) :
    TauCeti.HasFiniteMoment 1 μ :=
  hasFiniteMoment_mono_exponent
    (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq) hμ

private lemma hasFiniteMoment_one_empiricalMeasureOfFintype {d n : ℕ} [NeZero n]
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasFiniteMoment 1
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨s, hs⟩ := TauCeti.Probability.exists_finset_ae_mem_empiricalMeasureOfFintype x
  exact TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : EuclideanSpace ℝ (Fin d)) hs

private lemma empiricalMeasureOfFintype_finZero_eq {n : ℕ} [NeZero n]
    (μ : Measure (EuclideanSpace ℝ (Fin 0))) [IsProbabilityMeasure μ]
    (x : Fin n → EuclideanSpace ℝ (Fin 0)) :
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin 0))) = μ :=
  Measure.ext_of_singleton fun y ↦ by
    have huniv : ({y} : Set (EuclideanSpace ℝ (Fin 0))) = Set.univ := by
      ext z
      simp [Subsingleton.elim z y]
    rw [huniv, measure_univ, measure_univ]

private lemma markov_dyadicAnnulus_real_le {d : ℕ} {q : ℝ} (hq : 0 < q)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ) (k : ℕ) :
    μ.real (fournierGuillinAnnulus d k) ≤
      max 1 (moment q μ) * ((2 : ℝ) ^ q * (2 : ℝ) ^ (-(q * k))) := by
  have hq0 : 0 ≤ q := hq.le
  have hmoment_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q) μ :=
    integrable_norm_rpow_of_hasFiniteMoment hμ hq0 (ENNReal.toReal_ofReal hq0).ge
  cases k with
  | zero =>
    have h1 : μ.real (fournierGuillinAnnulus d 0) ≤ 1 := by
      simpa only [Measure.real_def, measure_univ, ENNReal.toReal_one] using
        measureReal_mono (μ := μ) (subset_univ _)
    have hpow : (2 : ℝ) ^ q * (2 : ℝ) ^ (-(q * ((0 : ℕ) : ℝ))) = (2 : ℝ) ^ q := by simp
    have h2q : (1 : ℝ) ≤ (2 : ℝ) ^ q := Real.one_le_rpow one_le_two hq0
    calc μ.real (fournierGuillinAnnulus d 0) ≤ 1 := h1
      _ ≤ max 1 (moment q μ) * 1 := by linarith [le_max_left (1 : ℝ) (moment q μ)]
      _ ≤ max 1 (moment q μ) * ((2 : ℝ) ^ q * (2 : ℝ) ^ (-(q * ((0 : ℕ) : ℝ)))) := by
          rw [hpow]
          exact mul_le_mul_of_nonneg_left h2q (by positivity)
  | succ k =>
    let B := fournierGuillinAnnulus d (k + 1)
    have hB : MeasurableSet B := measurableSet_fournierGuillinAnnulus d (k + 1)
    have hpt : ∀ x ∈ B, (2 : ℝ) ^ (q * k) ≤ ‖x‖ ^ q := fun x hx ↦ by
      have hpow := Real.rpow_le_rpow (by positivity)
        (two_pow_le_norm_of_mem_fournierGuillinAnnulus_succ hx) hq0
      simpa only [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two, mul_comm q] using hpow
    have hset : (2 : ℝ) ^ (q * k) * μ.real B ≤ moment q μ := by
      calc (2 : ℝ) ^ (q * k) * μ.real B
          = ∫ _ in B, (2 : ℝ) ^ (q * k) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in B, ‖x‖ ^ q ∂μ :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
              hmoment_int.integrableOn hB hpt
        _ ≤ ∫ x, ‖x‖ ^ q ∂μ :=
            setIntegral_le_integral hmoment_int (ae_of_all _ fun _ ↦ by positivity)
        _ = moment q μ := (moment_def q μ).symm
    have hdiv : μ.real B ≤ moment q μ * (2 : ℝ) ^ (-(q * k)) := by
      rw [Real.rpow_neg zero_le_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    have hpow_succ :
        (2 : ℝ) ^ q * (2 : ℝ) ^ (-(q * ((k + 1 : ℕ) : ℝ))) = (2 : ℝ) ^ (-(q * k)) := by
      rw [← Real.rpow_add two_pos]
      congr 1
      push_cast
      ring
    rw [hpow_succ]
    exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (moment q μ)) (by positivity))

private lemma measurable_fournierGuillinHaarTerm (d n k ℓ : ℕ) [NeZero n]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (F : Fin d → Fin (2 ^ (ℓ + 1))) :
    Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal
        |(TauCeti.Probability.empiricalMeasureOfFintype x :
            Measure (EuclideanSpace ℝ (Fin d))).real
            (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) -
          μ.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)| := by
  have hS := (measurableSet_fournierGuillinCell d k (ℓ + 1) F).inter
    (measurableSet_fournierGuillinAnnulus d k)
  have heq : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal
        |(TauCeti.Probability.empiricalMeasureOfFintype x :
            Measure (EuclideanSpace ℝ (Fin d))).real
            (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) -
          μ.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)|) =
      fun x ↦ ENNReal.ofReal
        |((n : ℝ)⁻¹ * ∑ j : Fin n,
            (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k).indicator 1 (x j)) -
          μ.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)| := by
    ext x
    rw [empiricalMeasureOfFintype_real_eq hS x, Fintype.card_fin]
  rw [heq]
  exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
    (((Finset.measurable_sum _ fun j _ ↦
      (measurable_const.indicator hS).comp (measurable_pi_apply j)).const_mul _).sub
      measurable_const))

private lemma sum_measureReal_fournierGuillinCell_inter_annulus {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] (k ℓ : ℕ) :
    ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
      μ.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) =
      μ.real (fournierGuillinAnnulus d k) := by
  have hdisj : Pairwise (Disjoint on fun F : Fin d → Fin (2 ^ (ℓ + 1)) ↦
      fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) := fun F G hFG ↦
    (pairwise_disjoint_fournierGuillinCell d k (ℓ + 1) hFG).mono
      inter_subset_left inter_subset_left
  have hmeas : ∀ F : Fin d → Fin (2 ^ (ℓ + 1)),
      MeasurableSet (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) := fun F ↦
    (measurableSet_fournierGuillinCell d k (ℓ + 1) F).inter
      (measurableSet_fournierGuillinAnnulus d k)
  have hU : (⋃ F : Fin d → Fin (2 ^ (ℓ + 1)),
      fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) =
      fournierGuillinAnnulus d k := by
    rw [← Set.iUnion_inter, iUnion_fournierGuillinCell]
    exact Set.inter_eq_right.2 (fournierGuillinAnnulus_subset_cube d k)
  simp only [Measure.real_def]
  rw [← ENNReal.toReal_sum (fun F _ ↦ measure_ne_top μ _),
    ← measure_biUnion_finset (fun F _ G _ hFG ↦ hdisj hFG) (fun F _ ↦ hmeas F)]
  simp only [Finset.mem_univ, Set.iUnion_true, hU]

private lemma lintegral_fournierGuillinHaarScale_le {d n : ℕ} [NeZero n] {q : ℝ} (hq0 : 0 < q)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ) (hmom : moment q μ ≤ 1) (k ℓ : ℕ) :
    ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ (ℓ + 1))) *
        ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
          ∫⁻ x : Fin n → EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal
              |(TauCeti.Probability.empiricalMeasureOfFintype x :
                  Measure (EuclideanSpace ℝ (Fin d))).real
                  (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) -
                μ.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)|
            ∂Measure.pi (fun _ : Fin n ↦ μ) ≤
      ENNReal.ofReal
        (Real.sqrt d * (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ (ℓ + 1)) *
          min (2 * ((2 : ℝ) ^ q * (2 : ℝ) ^ (-(q * k))))
            (Real.sqrt ((2 : ℝ) ^ (d * (ℓ + 1))) *
              Real.sqrt ((2 : ℝ) ^ q * (2 : ℝ) ^ (-(q * k)) / n))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsum_lint :
      ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
        ∫⁻ x : Fin n → EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal
            |(TauCeti.Probability.empiricalMeasureOfFintype x :
                Measure (EuclideanSpace ℝ (Fin d))).real
                (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) -
              μ.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)|
          ∂Measure.pi (fun _ : Fin n ↦ μ) ≤
      ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
        ENNReal.ofReal
          (min
            (2 * μ.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k))
            (Real.sqrt
              (μ.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) / n))) := by
    refine Finset.sum_le_sum fun F _ ↦ ?_
    have hS := (measurableSet_fournierGuillinCell d k (ℓ + 1) F).inter
      (measurableSet_fournierGuillinAnnulus d k)
    simpa only [Fintype.card_fin] using
      lintegral_ofReal_abs_empiricalMeasureOfFintype_sub_le μ (ι := Fin n) hS
  refine (mul_le_mul_right hsum_lint _).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
  let pF : (Fin d → Fin (2 ^ (ℓ + 1))) → ℝ := fun F ↦
    μ.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)
  have hcs := sum_min_two_mul_sqrt_div_le (p := pF) (fun _ ↦ measureReal_nonneg) n
  rw [sum_measureReal_fournierGuillinCell_inter_annulus μ k ℓ] at hcs
  have hcard : (Fintype.card (Fin d → Fin (2 ^ (ℓ + 1))) : ℝ) = (2 : ℝ) ^ (d * (ℓ + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
    push_cast
    rw [mul_comm]
  rw [hcard] at hcs
  have ha_le : μ.real (fournierGuillinAnnulus d k) ≤ (2 : ℝ) ^ q * (2 : ℝ) ^ (-(q * k)) := by
    have hm := markov_dyadicAnnulus_real_le hq0 μ hμ k
    rwa [max_eq_left hmom, one_mul] at hm
  refine hcs.trans (min_le_min (by gcongr) ?_)
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ha_le hn_pos.le))
    (Real.sqrt_nonneg _)

private lemma exists_fournierGuillinConst_unitScale {d : ℕ} {q : ℝ}
    (hq : FournierGuillinExponentCond d q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n]
      (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ],
      TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ →
      moment q μ ≤ 1 →
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype x :
            Measure (EuclideanSpace ℝ (Fin d)))).toReal
        ∂Measure.pi (fun _ : Fin n ↦ μ)
      ≤ C * fournierGuillinRate d q n := by
  have hq1 : 1 < q := (fournierGuillinExponentCond_iff d q).1 hq |>.1
  have hq0 : 0 < q := by linarith
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, one_pos, fun n _ μ _ _ _ ↦ ?_⟩
    have hzero : ∀ x : Fin n → EuclideanSpace ℝ (Fin 0),
        (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype x :
            Measure (EuclideanSpace ℝ (Fin 0)))).toReal = 0 := fun x ↦ by
      rw [empiricalMeasureOfFintype_finZero_eq μ x, TauCeti.wassersteinEDist_self,
        ENNReal.toReal_zero]
    simp_rw [hzero, integral_zero]
    exact mul_nonneg zero_le_one (fournierGuillinRate_nonneg 0 q n)
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    obtain ⟨C, hC_pos, hC_bound⟩ := exists_tsum_fournierGuillin_dyadic_le d hd1 hq
    refine ⟨C, hC_pos, fun n hn μ _ hμ hmom ↦ ?_⟩
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hμ1 : TauCeti.HasFiniteMoment 1 μ := hasFiniteMoment_one_of_ofReal hq1.le hμ
    let P : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin n ↦ μ
    let g : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun x ↦
      TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d)))
    have hg_meas : Measurable g := measurable_wassersteinEDist_empiricalMeasureOfFintype 1 μ
    have hg_lt_top : ∀ x, g x < ∞ := fun x ↦ lt_top_iff_ne_top.2
      ((TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
        hμ1).1 (hasFiniteMoment_one_empiricalMeasureOfFintype x))
    -- Step 1: Establish measurability of each dyadic Haar summand and pointwise domination.
    have hA_meas : ∀ k ℓ : ℕ,
        Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ (ℓ + 1))) *
            ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
              ENNReal.ofReal
                |μ.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) -
                  (TauCeti.Probability.empiricalMeasureOfFintype x :
                    Measure (EuclideanSpace ℝ (Fin d))).real
                    (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)| :=
      fun k ℓ ↦ by
        simp_rw [abs_sub_comm (μ.real _)]
        exact (Finset.measurable_sum _ fun F _ ↦
          measurable_fournierGuillinHaarTerm d n k ℓ μ F).const_mul _
    have hk_meas : ∀ k : ℕ,
        Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
          ∑' ℓ : ℕ,
            ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ (ℓ + 1))) *
              ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
                ENNReal.ofReal
                  |μ.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) -
                    (TauCeti.Probability.empiricalMeasureOfFintype x :
                      Measure (EuclideanSpace ℝ (Fin d))).real
                      (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)| :=
      fun k ↦ Measurable.tsum fun ℓ ↦ hA_meas k ℓ
    have hpt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
        g x ≤ ∑' k : ℕ, ∑' ℓ : ℕ,
          ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ (ℓ + 1))) *
            ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
              ENNReal.ofReal
                |μ.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) -
                  (TauCeti.Probability.empiricalMeasureOfFintype x :
                    Measure (EuclideanSpace ℝ (Fin d))).real
                    (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)| := fun x ↦
      wassersteinEDist_one_le_fournierGuillin_haar_tsum d μ _ hμ1
        (hasFiniteMoment_one_empiricalMeasureOfFintype x)
    -- Step 2: Integrate via Tonelli, apply cellwise L^1 and Markov bounds, and sum the series.
    have hlint : ∫⁻ x : Fin n → EuclideanSpace ℝ (Fin d), g x ∂P ≤
        ENNReal.ofReal (C * fournierGuillinRate d q n) := by
      calc ∫⁻ x, g x ∂P
          ≤ ∫⁻ x, ∑' k : ℕ, ∑' ℓ : ℕ,
              ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ (ℓ + 1))) *
                ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
                  ENNReal.ofReal
                    |μ.real (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) -
                      (TauCeti.Probability.empiricalMeasureOfFintype x :
                        Measure (EuclideanSpace ℝ (Fin d))).real
                        (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)| ∂P :=
            lintegral_mono hpt
        _ = ∑' k : ℕ, ∑' ℓ : ℕ,
              ENNReal.ofReal (Real.sqrt d * (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ (ℓ + 1))) *
                ∑ F : Fin d → Fin (2 ^ (ℓ + 1)),
                  ∫⁻ x, ENNReal.ofReal
                    |(TauCeti.Probability.empiricalMeasureOfFintype x :
                        Measure (EuclideanSpace ℝ (Fin d))).real
                        (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k) -
                      μ.real
                        (fournierGuillinCell d k (ℓ + 1) F ∩ fournierGuillinAnnulus d k)| ∂P := by
            rw [lintegral_tsum fun k ↦ (hk_meas k).aemeasurable]
            refine tsum_congr fun k ↦ ?_
            rw [lintegral_tsum fun ℓ ↦ (hA_meas k ℓ).aemeasurable]
            refine tsum_congr fun ℓ ↦ ?_
            rw [lintegral_const_mul _ (Finset.measurable_sum _ fun F _ ↦ by
              simp_rw [abs_sub_comm (μ.real _)]
              exact measurable_fournierGuillinHaarTerm d n k ℓ μ F)]
            congr 1
            simp_rw [abs_sub_comm (μ.real _)]
            exact lintegral_finsetSum _ fun F _ ↦ measurable_fournierGuillinHaarTerm d n k ℓ μ F
        _ ≤ ∑' k : ℕ, ∑' ℓ : ℕ,
              ENNReal.ofReal
                (Real.sqrt d * (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ (ℓ + 1)) *
                  min (2 * ((2 : ℝ) ^ q * (2 : ℝ) ^ (-(q * k))))
                    (Real.sqrt ((2 : ℝ) ^ (d * (ℓ + 1))) *
                      Real.sqrt ((2 : ℝ) ^ q * (2 : ℝ) ^ (-(q * k)) / n))) :=
            tsum_le_tsum fun k ↦ tsum_le_tsum fun ℓ ↦
              lintegral_fournierGuillinHaarScale_le hq0 μ hμ hmom k ℓ
        _ ≤ ENNReal.ofReal (C * fournierGuillinRate d q n) := hC_bound n hn1
    -- Step 3: Pass from the extended integral to the Bochner integral.
    rw [integral_toReal hg_meas.aemeasurable (ae_of_all _ hg_lt_top)]
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hC_pos.le (fournierGuillinRate_nonneg d q n)) hlint

private lemma wassersteinEDist_one_smul_space {d : ℕ} {c : ℝ} (hc : 0 < c)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 (μ.map fun x ↦ c • x) (ν.map fun x ↦ c • x) ≤
      ENNReal.ofReal c * TauCeti.wassersteinEDist 1 μ ν := by
  have hc0 : 0 ≤ c := hc.le
  let K : ℝ≥0 := ⟨c, hc0⟩
  have hlip : LipschitzWith K (fun x : EuclideanSpace ℝ (Fin d) ↦ c • x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc0]
      rfl
  have h := TauCeti.wassersteinEDist_map_le_mul (p := 1) measurable_edist
    (continuous_const_smul c).measurable hlip μ ν
  rw [ENNReal.ofReal_eq_coe_nnreal hc0]
  exact h

private lemma hasFiniteMoment_scale_down {d : ℕ} {q : ℝ} {c : ℝ} (hc : 0 < c)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ) :
    TauCeti.HasFiniteMoment (ENNReal.ofReal q) (μ.map fun x ↦ c⁻¹ • x) := by
  let K : ℝ≥0 := ⟨c⁻¹, inv_nonneg.2 hc.le⟩
  have hlip : LipschitzWith K (fun x : EuclideanSpace ℝ (Fin d) ↦ c⁻¹ • x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
      rfl
  exact hμ.map (fun _ ↦ measurable_const.edist measurable_id)
    (continuous_const_smul c⁻¹).measurable hlip

private lemma moment_map_inv_smul_le_one {d : ℕ} {q : ℝ} (hq0 : 0 < q)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    let s : ℝ := max 1 (moment q μ) ^ (1 / q)
    moment q (μ.map fun y : EuclideanSpace ℝ (Fin d) ↦ s⁻¹ • y) ≤ 1 := by
  intro s
  have hs_pos : 0 < s := by positivity
  have hsc_meas : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ s⁻¹ • y :=
    (continuous_const_smul s⁻¹).measurable
  rw [moment_def, integral_map hsc_meas.aemeasurable
    (continuous_norm.rpow_const fun _ ↦ Or.inr hq0.le).aestronglyMeasurable]
  have hpt : ∀ y : EuclideanSpace ℝ (Fin d), ‖s⁻¹ • y‖ ^ q = (s ^ q)⁻¹ * ‖y‖ ^ q := fun y ↦ by
    simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs_pos.le),
      Real.mul_rpow (inv_nonneg.2 hs_pos.le) (norm_nonneg y), Real.inv_rpow hs_pos.le]
  simp_rw [hpt, integral_const_mul, ← moment_def]
  have hsq : s ^ q = max 1 (moment q μ) := by
    dsimp only [s]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq0.ne', Real.rpow_one]
  rw [hsq, ← div_eq_inv_mul, div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact le_max_right 1 (moment q μ)

private lemma integrable_wassersteinEDist_one_empiricalMeasureOfFintype {d n : ℕ} [NeZero n]
    {q : ℝ} (hq1 : 1 ≤ q) (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment (ENNReal.ofReal q) ν) :
    Integrable (fun z : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (TauCeti.wassersteinEDist 1 ν
        (TauCeti.Probability.empiricalMeasureOfFintype z :
          Measure (EuclideanSpace ℝ (Fin d)))).toReal)
      (Measure.pi fun _ : Fin n ↦ ν) := by
  have hν1 : TauCeti.HasFiniteMoment 1 ν := hasFiniteMoment_one_of_ofReal hq1 hν
  have hf_meas : Measurable fun z : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (TauCeti.wassersteinEDist 1 ν
        (TauCeti.Probability.empiricalMeasureOfFintype z :
          Measure (EuclideanSpace ℝ (Fin d)))).toReal :=
    measurable_wassersteinEDist_toReal_empiricalMeasureOfFintype 1 ν
  have hdir0 :
      TauCeti.wassersteinEDist 1 ν (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) ≠ ∞ := by
    rw [TauCeti.wassersteinEDist_dirac_right measurable_edist]
    have hmem : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ edist y 0) 1 ν := by
      simpa only [edist_comm] using
        hν1.memLp (x := 0) (measurable_const.edist measurable_id).aestronglyMeasurable
    exact hmem.eLpNorm_ne_top
  let C0 := (TauCeti.wassersteinEDist 1 ν (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))).toReal
  have hpt0 : ∀ z : Fin n → EuclideanSpace ℝ (Fin d),
      (TauCeti.wassersteinEDist 1 ν
        (TauCeti.Probability.empiricalMeasureOfFintype z :
          Measure (EuclideanSpace ℝ (Fin d)))).toReal ≤ C0 + (∑ j : Fin n, ‖z j‖) / n :=
    fun z ↦ by
      have htri := TauCeti.wassersteinEDist_triangle (X := EuclideanSpace ℝ (Fin d))
        measurable_edist le_rfl ν (Measure.dirac 0)
        (TauCeti.Probability.empiricalMeasureOfFintype z : Measure (EuclideanSpace ℝ (Fin d)))
      have hemp0 : (TauCeti.Probability.empiricalMeasureOfFintype
          (fun _ : Fin n ↦ (0 : EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) = Measure.dirac 0 := by
        rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, ← Finset.sum_smul,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (NeZero.ne n)) (ENNReal.natCast_ne_top n),
          one_smul]
      have hb2 : TauCeti.wassersteinEDist 1 (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))
          (TauCeti.Probability.empiricalMeasureOfFintype z : Measure (EuclideanSpace ℝ (Fin d))) ≤
          ENNReal.ofReal ((∑ j : Fin n, ‖z j‖) / n) := by
        rw [← hemp0]
        simpa only [zero_sub, norm_neg] using
          wassersteinEDist_one_empiricalMeasureOfFintype_fin_le n
            (fun _ : Fin n ↦ (0 : EuclideanSpace ℝ (Fin d))) z
      have hc0 : 0 ≤ (∑ j : Fin n, ‖z j‖) / n :=
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg _)
      refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg hc0) (htri.trans ?_)
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hc0]
      exact add_le_add (by rw [ENNReal.ofReal_toReal hdir0]) hb2
  have hnorm_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) ν := by
    simpa only [Real.rpow_one] using
      integrable_norm_rpow_of_hasFiniteMoment hν1 zero_le_one (by simp)
  have hrhs_int : Integrable (fun z : Fin n → EuclideanSpace ℝ (Fin d) ↦
      C0 + (∑ j : Fin n, ‖z j‖) / n) (Measure.pi fun _ : Fin n ↦ ν) :=
    (integrable_const _).add ((integrable_finsetSum Finset.univ fun j _ ↦
      integrable_comp_eval hnorm_int).div_const _)
  exact hrhs_int.mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact hpt0 z)

/-- **Fournier–Guillin empirical $W_1$ rate with moment-explicit constant.** For every dimension `d`
and exponent `q` satisfying `MeasureTheory.FournierGuillinExponentCond d q`, there exists a
universal constant `C_dq > 0` depending only on `(d, q)` such that for every sample size `n ≥ 1`
and every Borel probability measure `μ` on `EuclideanSpace ℝ (Fin d)` with finite `q`-th moment,
the expected empirical $1$-Wasserstein distance is at most
`C_dq * max 1 (moment q μ) ^ (1 / q) * fournierGuillinRate d q n`. -/
theorem exists_fournierGuillinConst_empiricalMeasureOfFintype (d : ℕ) {q : ℝ}
    (hq : FournierGuillinExponentCond d q) :
    ∃ C_dq : ℝ, 0 < C_dq ∧ ∀ (n : ℕ) [NeZero n]
      (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ],
      TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ →
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype x :
            Measure (EuclideanSpace ℝ (Fin d)))).toReal
        ∂Measure.pi (fun _ : Fin n ↦ μ)
      ≤ C_dq * max 1 (moment q μ) ^ (1 / q) * fournierGuillinRate d q n := by
  have hq1 : 1 < q := (fournierGuillinExponentCond_iff d q).1 hq |>.1
  have hq0 : 0 < q := by linarith
  obtain ⟨C, hC_pos, hC⟩ := exists_fournierGuillinConst_unitScale hq
  refine ⟨C, hC_pos, fun n hn μ _ hμ ↦ ?_⟩
  -- Step 1: Normalize μ by s = max 1 (moment q μ) ^ (1 / q) so the q-th moment is at most 1.
  let s : ℝ := max 1 (moment q μ) ^ (1 / q)
  have hs_pos : 0 < s := by positivity
  let sc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ s⁻¹ • y
  let usc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ s • y
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := μ.map sc
  have hsc_meas : Measurable sc := (continuous_const_smul s⁻¹).measurable
  have husc_meas : Measurable usc := (continuous_const_smul s).measurable
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hsc_meas.aemeasurable).2 inferInstance
  have hν_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal q) ν := hasFiniteMoment_scale_down hs_pos hμ
  have hmom_ν : moment q ν ≤ 1 := moment_map_inv_smul_le_one hq0 μ
  have hunit := hC n ν hν_mom hmom_ν
  -- Step 2: Relate W₁(μ, μ̂_x) to s * W₁(ν, ν̂_{sc ∘ x}) via 1-homogeneity.
  have hpush_id : usc ∘ sc = id := funext fun y ↦ by
    simp only [Function.comp_apply, usc, sc, id_eq, smul_smul, mul_inv_cancel₀ hs_pos.ne',
      one_smul]
  have hμ_eq : ν.map usc = μ := by
    rw [Measure.map_map husc_meas hsc_meas, hpush_id, Measure.map_id]
  have hpi_map : (Measure.pi (fun _ : Fin n ↦ μ)).map (fun x (i : Fin n) ↦ sc (x i)) =
      Measure.pi (fun _ : Fin n ↦ ν) := by
    rw [Measure.pi_map_pi (fun _ ↦ hsc_meas.aemeasurable)]
  have hscale_pt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype x :
          Measure (EuclideanSpace ℝ (Fin d)))).toReal ≤
        s * (TauCeti.wassersteinEDist 1 ν
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ sc (x i)) :
            Measure (EuclideanSpace ℝ (Fin d)))).toReal := fun x ↦ by
    have hemp_eq : (TauCeti.Probability.empiricalMeasureOfFintype x :
        Measure (EuclideanSpace ℝ (Fin d))) =
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ sc (x i)) :
          Measure (EuclideanSpace ℝ (Fin d))).map usc := by
      rw [← ProbabilityMeasure.toMeasure_map,
        TauCeti.Probability.map_empiricalMeasureOfFintype husc_meas]
      congr 1
      apply congrArg TauCeti.Probability.empiricalMeasureOfFintype
      funext i
      exact (congrFun hpush_id (x i)).symm
    have hw := wassersteinEDist_one_smul_space hs_pos ν
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ sc (x i)) :
        Measure (EuclideanSpace ℝ (Fin d)))
    have hlt_top : TauCeti.wassersteinEDist 1 ν
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ sc (x i)) :
          Measure (EuclideanSpace ℝ (Fin d))) ≠ ∞ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
        (hasFiniteMoment_one_of_ofReal hq1.le hν_mom)).1
          (hasFiniteMoment_one_empiricalMeasureOfFintype _)
    have hle_toReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt_top) hw
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs_pos.le] at hle_toReal
    simpa only [usc, hμ_eq, ← hemp_eq] using hle_toReal
  -- Step 3: Change variables along the product map and apply the unit-scale bound.
  let f_emp : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun z ↦
    (TauCeti.wassersteinEDist 1 ν
      (TauCeti.Probability.empiricalMeasureOfFintype z :
        Measure (EuclideanSpace ℝ (Fin d)))).toReal
  have hf_meas : Measurable f_emp :=
    measurable_wassersteinEDist_toReal_empiricalMeasureOfFintype 1 ν
  have hpi_meas :
      Measurable (fun (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) ↦ sc (x i)) :=
    .of_eval fun i ↦ hsc_meas.comp (measurable_pi_apply i)
  have hf_int_ν : Integrable f_emp (Measure.pi fun _ : Fin n ↦ ν) :=
    integrable_wassersteinEDist_one_empiricalMeasureOfFintype hq1.le ν hν_mom
  have hf_int_μ : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      s * f_emp (fun i ↦ sc (x i))) (Measure.pi fun _ : Fin n ↦ μ) := by
    have hcomp : Integrable (f_emp ∘ fun x (i : Fin n) ↦ sc (x i))
        (Measure.pi fun _ : Fin n ↦ μ) :=
      (hpi_map.symm ▸ hf_int_ν).comp_measurable hpi_meas
    exact hcomp.const_mul s
  have hf_map : ∫ x : Fin n → EuclideanSpace ℝ (Fin d), s * f_emp (fun i ↦ sc (x i))
      ∂Measure.pi (fun _ : Fin n ↦ μ) =
      s * ∫ z : Fin n → EuclideanSpace ℝ (Fin d), f_emp z ∂Measure.pi (fun _ : Fin n ↦ ν) := by
    rw [integral_const_mul, ← hpi_map, integral_map hpi_meas.aemeasurable
      hf_meas.aestronglyMeasurable]
  calc ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype x :
            Measure (EuclideanSpace ℝ (Fin d)))).toReal
        ∂Measure.pi (fun _ : Fin n ↦ μ)
      ≤ ∫ x : Fin n → EuclideanSpace ℝ (Fin d), s * f_emp (fun i ↦ sc (x i))
          ∂Measure.pi (fun _ : Fin n ↦ μ) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
          hf_int_μ (ae_of_all _ hscale_pt)
    _ = s * ∫ z : Fin n → EuclideanSpace ℝ (Fin d), f_emp z
          ∂Measure.pi (fun _ : Fin n ↦ ν) := hf_map
    _ ≤ s * (C * fournierGuillinRate d q n) := mul_le_mul_of_nonneg_left hunit hs_pos.le
    _ = C * s * fournierGuillinRate d q n := by ring

/-- **Per-law Fournier–Guillin empirical $W_1$ rate (product-measure form).** For every dimension
`d`, exponent `q` satisfying `MeasureTheory.FournierGuillinExponentCond d q`, and Borel probability
measure `μ` on `EuclideanSpace ℝ (Fin d)` with finite `q`-th moment, there exists `C > 0` such that
for all `n ≥ 1` (`[NeZero n]`), the expected empirical $1$-Wasserstein distance under
`Measure.pi (fun _ : Fin n ↦ μ)` is at most `C * fournierGuillinRate d q n`. -/
theorem exists_integral_wassersteinEDist_one_empiricalMeasureOfFintype_le_fournierGuillin
    (d : ℕ) {q : ℝ} (hq : FournierGuillinExponentCond d q)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n],
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype x :
            Measure (EuclideanSpace ℝ (Fin d)))).toReal
        ∂Measure.pi (fun _ : Fin n ↦ μ)
      ≤ C * fournierGuillinRate d q n := by
  obtain ⟨C_dq, hC_pos, hC⟩ := exists_fournierGuillinConst_empiricalMeasureOfFintype d hq
  have hmax_pos : 0 < max 1 (moment q μ) ^ (1 / q) := by positivity
  exact ⟨C_dq * max 1 (moment q μ) ^ (1 / q), mul_pos hC_pos hmax_pos, fun n _ ↦ hC n μ hμ⟩

/-- **Moment-explicit successor-sample corollary** for `Fin (n + 1)` samples under `Measure.pi`,
using `fournierGuillinRate d q n` directly for `1 ≤ n`. -/
theorem exists_fournierGuillinConst_empiricalMeasureOfFintype_succ (d : ℕ) {q : ℝ}
    (hq : FournierGuillinExponentCond d q) :
    ∃ C_dq : ℝ, 0 < C_dq ∧ ∀ (n : ℕ), 1 ≤ n →
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ],
        TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ →
        ∫ x : Fin (n + 1) → EuclideanSpace ℝ (Fin d),
          (TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype x :
              Measure (EuclideanSpace ℝ (Fin d)))).toReal
          ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ)
        ≤ C_dq * max 1 (moment q μ) ^ (1 / q) * fournierGuillinRate d q n := by
  obtain ⟨C_dq, hC_pos, hC⟩ := exists_fournierGuillinConst_empiricalMeasureOfFintype d hq
  have hq1 : 1 < q := (fournierGuillinExponentCond_iff d q).1 hq |>.1
  refine ⟨2 * C_dq, mul_pos two_pos hC_pos, fun n hn μ _ hμ ↦ ?_⟩
  have hsucc := fournierGuillinRate_succ_le d hq1 hn
  have hscale : 0 ≤ C_dq * max 1 (moment q μ) ^ (1 / q) := by positivity
  calc ∫ x : Fin (n + 1) → EuclideanSpace ℝ (Fin d),
        (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype x :
            Measure (EuclideanSpace ℝ (Fin d)))).toReal
        ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ)
      ≤ C_dq * max 1 (moment q μ) ^ (1 / q) * fournierGuillinRate d q (n + 1) := hC (n + 1) μ hμ
    _ ≤ C_dq * max 1 (moment q μ) ^ (1 / q) * (2 * fournierGuillinRate d q n) :=
        mul_le_mul_of_nonneg_left hsucc hscale
    _ = 2 * C_dq * max 1 (moment q μ) ^ (1 / q) * fournierGuillinRate d q n := by ring

/-- **Moment-explicit i.i.d. transfer theorem** for arbitrary i.i.d. sequences
`W : ℕ → Ω → EuclideanSpace ℝ (Fin d)` on `(Ω, P)` and `TauCeti.Probability.empiricalMeasure W n`.
-/
theorem exists_fournierGuillinConst_empiricalMeasure_iid (d : ℕ) {q : ℝ}
    (hq : FournierGuillinExponentCond d q) :
    ∃ C_dq : ℝ, 0 < C_dq ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {μ : Measure (EuclideanSpace ℝ (Fin d))}
      [IsProbabilityMeasure μ], TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ →
      ∀ {W : ℕ → Ω → EuclideanSpace ℝ (Fin d)}, (∀ t, Measurable (W t)) →
      ProbabilityTheory.iIndepFun W P → (∀ t, P.map (W t) = μ) →
      ∀ (n : ℕ), 1 ≤ n →
      ∫ ω, (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasure (fun t ↦ W t ω) n :
          Measure (EuclideanSpace ℝ (Fin d)))).toReal ∂P
      ≤ C_dq * max 1 (moment q μ) ^ (1 / q) * fournierGuillinRate d q n := by
  obtain ⟨C_dq, hC_pos, hC⟩ := exists_fournierGuillinConst_empiricalMeasureOfFintype_succ d hq
  refine ⟨C_dq, hC_pos, fun {Ω} _ {P} _ {μ} _ hμ {W} hW_meas hW_indep hW_law n hn ↦ ?_⟩
  let φ : Ω → Fin (n + 1) → EuclideanSpace ℝ (Fin d) := fun ω i ↦ W i ω
  have hφ_meas : Measurable φ := .of_eval fun i ↦ hW_meas i
  have hW_fin : ProbabilityTheory.iIndepFun (fun i : Fin (n + 1) ↦ W i) P :=
    hW_indep.precomp Fin.val_injective
  have hmap : P.map φ = Measure.pi (fun _ : Fin (n + 1) ↦ μ) := by
    rw [show P.map φ = Measure.pi fun i : Fin (n + 1) ↦ P.map (W i.val) from
      hW_fin.map_fun_eq_pi_map fun i ↦ (hW_meas i.val).aemeasurable]
    simp_rw [hW_law]
  let f : (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦
    (TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype x :
        Measure (EuclideanSpace ℝ (Fin d)))).toReal
  have hf_meas : Measurable f := measurable_wassersteinEDist_toReal_empiricalMeasureOfFintype 1 μ
  have hint_eq : ∫ ω, (TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasure (fun t ↦ W t ω) n :
        Measure (EuclideanSpace ℝ (Fin d)))).toReal ∂P =
      ∫ x : Fin (n + 1) → EuclideanSpace ℝ (Fin d), f x
        ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) := by
    rw [← hmap, integral_map hφ_meas.aemeasurable hf_meas.aestronglyMeasurable]
    congr 1
    ext ω
    have hemp_seq : (TauCeti.Probability.empiricalMeasure (fun t ↦ W t ω) n :
        Measure (EuclideanSpace ℝ (Fin d))) =
        (TauCeti.Probability.empiricalMeasureOfFintype (φ ω) :
          Measure (EuclideanSpace ℝ (Fin d))) := by
      rw [TauCeti.Probability.empiricalMeasure_toMeasure,
        TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin,
        Fin.sum_univ_eq_sum_range (fun t ↦ (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (W t ω)))]
    simp only [f, hemp_seq]
  rw [hint_eq]
  exact hC n hn μ hμ

/-- **Per-law Fournier–Guillin empirical $W_1$ rate (i.i.d. sequence form).** For any probability
space `(Ω, P)`, i.i.d. random variables `W : ℕ → Ω → EuclideanSpace ℝ (Fin d)` with common law `μ`
having finite `q`-th moment (`FournierGuillinExponentCond d q`), there exists `C > 0` such that
for all `n ≥ 1`, the expected $1$-Wasserstein distance between `μ` and
`TauCeti.Probability.empiricalMeasure (fun t ↦ W t ω) n` is at most `C * fournierGuillinRate d q n`.
-/
theorem exists_integral_wassersteinEDist_one_empiricalMeasure_iid_le_fournierGuillin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {q : ℝ} (hq : FournierGuillinExponentCond d q)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment (ENNReal.ofReal q) μ)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hW_meas : ∀ t, Measurable (W t))
    (hW_indep : ProbabilityTheory.iIndepFun W P) (hW_law : ∀ t, P.map (W t) = μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∫ ω, (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasure (fun t ↦ W t ω) n :
          Measure (EuclideanSpace ℝ (Fin d)))).toReal ∂P
      ≤ C * fournierGuillinRate d q n := by
  obtain ⟨C_dq, hC_pos, hC⟩ := exists_fournierGuillinConst_empiricalMeasure_iid d hq
  refine ⟨C_dq * max 1 (moment q μ) ^ (1 / q), by positivity, fun n hn ↦
    hC hμ hW_meas hW_indep hW_law n hn⟩

end MainTheorem

/-! ### 2. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Active `d = 1` witness on `EuclideanSpace ℝ (Fin 1)`.** The symmetric two-point measure
`μ = (1/2) δ_0 + (1/2) δ_{e_0}` has finite `3`-rd moment, satisfies
`FournierGuillinExponentCond 1 3`, attains a strictly positive empirical $W_1$ expectation `1 / 2`
at `n = 1`, and satisfies the Fournier–Guillin bound with some `C > 0`. -/
theorem exists_euclidean_finOne_fournierGuillin_witness :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 1))),
      IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment (ENNReal.ofReal 3) μ ∧
      FournierGuillinExponentCond 1 3 ∧
      (∫ x : Fin 1 → EuclideanSpace ℝ (Fin 1),
        (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype x :
            Measure (EuclideanSpace ℝ (Fin 1)))).toReal
        ∂Measure.pi (fun _ : Fin 1 ↦ μ)) = 1 / 2 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n],
        ∫ x : Fin n → EuclideanSpace ℝ (Fin 1),
          (TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype x :
              Measure (EuclideanSpace ℝ (Fin 1)))).toReal
          ∂Measure.pi (fun _ : Fin n ↦ μ)
        ≤ C * fournierGuillinRate 1 3 n := by
  -- Step 1: Define the symmetric two-point law μ = (1/2) δ_0 + (1/2) δ_{e_0} and verify moments.
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have he₀_dist : dist (0 : EuclideanSpace ℝ (Fin 1)) e₀ = 1 := by
    rw [dist_zero_left, (EuclideanSpace.basisFun (Fin 1) ℝ).norm_eq_one 0]
  let a : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have ha_ne : a ≠ ∞ := by simp [a]
  have ha_toReal : a.toReal = 1 / 2 := by simp [a]
  have ha_add : a + a = 1 := by simpa only [a, one_div] using ENNReal.add_halves (1 : ℝ≥0∞)
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := a • Measure.dirac 0 + a • Measure.dirac e₀
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ha_add]⟩
  have hmom : TauCeti.HasFiniteMoment (ENNReal.ofReal 3) μ := by
    have : IsFiniteMeasure (a • Measure.dirac e₀) := Measure.smul_finite _ ha_ne
    exact ((TauCeti.hasFiniteMoment_dirac _ 0).smul_measure ha_ne).add_measure
      ((TauCeti.hasFiniteMoment_dirac _ e₀).smul_measure ha_ne)
  have hcond : FournierGuillinExponentCond 1 3 := by
    rw [fournierGuillinExponentCond_iff]
    norm_num
  -- Step 2: Evaluate W₁(μ, δ_z) explicitly and compute the n = 1 expectation.
  have hw_dirac : ∀ z : EuclideanSpace ℝ (Fin 1),
      (TauCeti.wassersteinEDist 1 μ (Measure.dirac z)).toReal =
        a.toReal * dist 0 z + a.toReal * dist e₀ z := fun z ↦ by
    have hf_meas : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ edist x z :=
      measurable_id.edist measurable_const
    rw [TauCeti.wassersteinEDist_dirac_right (X := EuclideanSpace ℝ (Fin 1)) measurable_edist,
      eLpNorm_one_eq_lintegral_eNorm hf_meas.aestronglyMeasurable]
    simp only [eNorm_eq_self]
    rw [show μ = a • Measure.dirac 0 + a • Measure.dirac e₀ from rfl, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac' _ hf_meas,
      lintegral_dirac' _ hf_meas, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ha_ne (edist_ne_top 0 z))
        (ENNReal.mul_ne_top ha_ne (edist_ne_top e₀ z)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, edist_dist, edist_dist,
      ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_ofReal dist_nonneg]
  have hn1 : (∫ x : Fin 1 → EuclideanSpace ℝ (Fin 1),
      (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype x :
          Measure (EuclideanSpace ℝ (Fin 1)))).toReal
      ∂Measure.pi (fun _ : Fin 1 ↦ μ)) = 1 / 2 := by
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦
      (TauCeti.wassersteinEDist 1 μ (Measure.dirac y)).toReal
    have hfn : ∀ x : Fin 1 → EuclideanSpace ℝ (Fin 1),
        (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype x :
            Measure (EuclideanSpace ℝ (Fin 1)))).toReal =
          g (MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ (Fin 1)) x) := fun x ↦ by
      rw [show (TauCeti.Probability.empiricalMeasureOfFintype x :
          Measure (EuclideanSpace ℝ (Fin 1))) = Measure.dirac (x 0) by
        rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fin.sum_univ_one]
        simp]
      rfl
    simp_rw [hfn]
    have hmp : ∫ x : Fin 1 → EuclideanSpace ℝ (Fin 1),
        g (MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ (Fin 1)) x)
        ∂Measure.pi (fun _ : Fin 1 ↦ μ) = ∫ y : EuclideanSpace ℝ (Fin 1), g y ∂μ :=
      (measurePreserving_funUnique μ (Fin 1)).integral_comp' g
    rw [hmp]
    have hg0 : g 0 = 1 / 2 := by
      dsimp only [g]
      rw [hw_dirac 0, dist_self, dist_comm, he₀_dist, ha_toReal]
      norm_num
    have hge : g e₀ = 1 / 2 := by
      dsimp only [g]
      rw [hw_dirac e₀, dist_self, he₀_dist, ha_toReal]
      norm_num
    rw [show μ = a • Measure.dirac 0 + a • Measure.dirac e₀ from rfl,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure ha_ne)
        ((integrable_dirac (by simp)).smul_measure ha_ne),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul, ha_toReal, hg0, hge]
    norm_num
  refine ⟨μ, hprob, hmom, hcond, hn1, ?_⟩
  exact exists_integral_wassersteinEDist_one_empiricalMeasureOfFintype_le_fournierGuillin 1 hcond
    μ hmom

/-- **Concrete `d = 0` witness on `EuclideanSpace ℝ (Fin 0)`.** Every probability measure has
exact empirical $W_1$ expectation `0` while satisfying the Fournier–Guillin bound. -/
theorem exists_euclidean_finZero_fournierGuillin_witness :
    ∃ (μ : Measure (EuclideanSpace ℝ (Fin 0))),
      IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment (ENNReal.ofReal 3) μ ∧
      FournierGuillinExponentCond 0 3 ∧
      ∀ (n : ℕ) [NeZero n],
        ∫ x : Fin n → EuclideanSpace ℝ (Fin 0),
          (TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype x :
              Measure (EuclideanSpace ℝ (Fin 0)))).toReal
          ∂Measure.pi (fun _ : Fin n ↦ μ) = 0 := by
  let μ : Measure (EuclideanSpace ℝ (Fin 0)) := Measure.dirac 0
  refine ⟨μ, inferInstance, TauCeti.hasFiniteMoment_dirac _ 0,
    by rw [fournierGuillinExponentCond_iff]; norm_num, fun n _ ↦ ?_⟩
  have hzero : ∀ x : Fin n → EuclideanSpace ℝ (Fin 0),
      (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype x :
          Measure (EuclideanSpace ℝ (Fin 0)))).toReal = 0 := fun x ↦ by
    rw [empiricalMeasureOfFintype_finZero_eq μ x, TauCeti.wassersteinEDist_self,
      ENNReal.toReal_zero]
  simp_rw [hzero, integral_zero]

/-- **Critical exponent exclusion (`d = 1, q = 2`).** -/
theorem not_fournierGuillinExponentCond_one_two : ¬ FournierGuillinExponentCond 1 2 := by
  rw [fournierGuillinExponentCond_iff]
  norm_num

/-- **Critical exponent exclusion (`d = 3, q = 3 / 2`).** -/
theorem not_fournierGuillinExponentCond_three_three_halves :
    ¬ FournierGuillinExponentCond 3 (3 / 2) := by
  rw [fournierGuillinExponentCond_iff]
  norm_num

end Witnesses

end MeasureTheory
