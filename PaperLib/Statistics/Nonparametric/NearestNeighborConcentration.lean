/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Statistics.Nonparametric.NearestNeighborOrdering

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Probability.EmpiricalProcess.VCRelativeDeviation

/-!
# Nearest-Neighbor Quantile Ball Radii and Uniform Noise Concentration

Reusable non-asymptotic concentration infrastructure for $k$-nearest-neighbor estimators on
Euclidean spaces $\mathbb{R}^d$, building on
`PaperLib.Statistics.Nonparametric.NearestNeighborOrdering` and
`PaperLib.Probability.EmpiricalProcess.VCRelativeDeviation`:
1. **Quantile ball radius and $k$-NN radius concentration**: `quantileBallRadius` ($\zeta_h^P$),
   exact ball mass under `P ≪ volume`, and fixed- and variable-$k$ high-probability bounds.
2. **Sub-exponential MGF bridge and $k$-NN noise concentration**: quadratic MGF to two-sided
   sub-gamma, Borel measurability of `nnOrder` cells, and Bernstein / $\sqrt{\log n}$ bounds.
3. **Concrete non-vacuity witnesses**: pushed-forward Laplace `quantileBallRadius` and
   non-sub-Gaussian Laplace noise concentration.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ProbabilityTheory.quantileBallRadius`: population quantile ball radius
  $\zeta_h^P(x) = \inf\{r > 0 \mid P(\overline{B}(x, r)) \ge h\}$ in `ℝ≥0∞`.

## Main results

* `ProbabilityTheory.quantileBallRadius_mono`,
  `ProbabilityTheory.quantileBallRadius_eq_top_of_one_lt`,
  `ProbabilityTheory.quantileBallRadius_lt_top_of_lt_one`,
  `ProbabilityTheory.measureReal_closedBall_quantileBallRadius_ge`,
  `ProbabilityTheory.quantileBallRadius_pos_of_absCont`,
  `ProbabilityTheory.measureReal_closedBall_quantileBallRadius_eq`: monotonicity, finiteness,
  positivity, and exact closed-ball mass attainment under absolute continuity.
* `ProbabilityTheory.measureReal_exists_nnDist_gt_quantileBallRadius_le`,
  `ProbabilityTheory.measureReal_exists_var_nnDist_gt_quantileBallRadius_le`,
  `ProbabilityTheory.measureReal_exists_nnDist_le_quantileBallRadius_le`,
  `ProbabilityTheory.measureReal_exists_var_nnDist_le_quantileBallRadius_le`: uniform fixed- and
  variable-$k$ upper and lower $k$-NN radius concentration bounds.
* `ProbabilityTheory.hasTwoSidedSubGammaMGF_of_mgf_le_exp_sq`,
  `ProbabilityTheory.measurableSet_mem_range_nnOrder`,
  `ProbabilityTheory.measureReal_exists_sqrt_mul_nnEstimator_sub_le`,
  `ProbabilityTheory.measureReal_exists_sqrt_mul_nnEstimator_sub_log_le`: local quadratic MGF
  sub-gamma bridge, Borel measurability of realized permutation cells, and uniform $k$-NN Bernstein
  and logarithmic noise concentration bounds.
* `ProbabilityTheory.exists_witness_quantileBallRadius_laplace`,
  `ProbabilityTheory.exists_witness_subExponential_nnConcentration`: concrete Laplace non-vacuity
  and sub-exponential separation witnesses.

## References

* Gérard Biau and Luc Devroye, *Lectures on the Nearest Neighbor Method*, Chapter 8 (*The nearest
  neighbor regression function estimate*), Springer, Cham, 2015,
  `doi:10.1007/978-3-319-25388-6_8`.
* László Györfi, Michael Kohler, Adam Krzyżak, and Harro Walk, *A Distribution-Free Theory of
  Nonparametric Regression*, Springer Series in Statistics, Springer-Verlag, New York, 2002,
  `doi:10.1007/b97848`.
* Stéphane Boucheron, Gábor Lugosi, and Pascal Massart, *Concentration Inequalities: A
  Nonasymptotic Theory of Independence*, Oxford University Press, 2013,
  `doi:10.1093/acprof:oso/9780199535255.001.0001`, ISBN `978-0-19-953525-5`.
* Petr Zamolodtchikov, *A Minimax Theory of Nonparametric Regression Under Covariate Shift*,
  arXiv:2603.05897 (2026) (source licensed under CC BY 4.0).

## Tags

nearest neighbor, quantile ball radius, concentration inequality, VC relative deviation, sub-gamma
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Quantile Ball Radius and Uniform $k$-NN Radius Concentration -/

section QuantileBallRadius

/-- Quantile ball radius $\zeta_h^P(x) := \inf\{r > 0 \mid P(\overline{B}(x, r)) \ge h\}$
in `ℝ≥0∞` (equal to `⊤` when no such radius exists). -/
@[expose]
noncomputable def quantileBallRadius {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (P : Measure E) (h : ℝ) (x : E) : ℝ≥0∞ :=
  ⨅ r ∈ {r : ℝ | 0 < r ∧ h ≤ P.real (Metric.closedBall x r)}, ENNReal.ofReal r

/-- Definitional unfolding of `ProbabilityTheory.quantileBallRadius`. -/
lemma quantileBallRadius_def {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (P : Measure E) (h : ℝ) (x : E) :
    quantileBallRadius P h x =
      ⨅ r ∈ {r : ℝ | 0 < r ∧ h ≤ P.real (Metric.closedBall x r)}, ENNReal.ofReal r := rfl

/-- Monotonicity of `quantileBallRadius` in the probability level `h`. -/
@[gcongr]
theorem quantileBallRadius_mono {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (P : Measure E) {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) (x : E) :
    quantileBallRadius P h₁ x ≤ quantileBallRadius P h₂ x :=
  le_iInf₂ fun r hr ↦ iInf₂_le r ⟨hr.1, hh.trans hr.2⟩

/-- When `1 < h`, no ball under a probability measure has mass `≥ h`, so
`quantileBallRadius P h x = ⊤`. -/
theorem quantileBallRadius_eq_top_of_one_lt {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P] {h : ℝ} (hh : 1 < h) (x : E) :
    quantileBallRadius P h x = ⊤ := by
  rw [quantileBallRadius_def, show {r : ℝ | 0 < r ∧ h ≤ P.real (Metric.closedBall x r)} = ∅ from
    by ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
       exact fun _ ↦ ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans_lt hh]
  simp

private lemma tendsto_measureReal_of_tendsto {α β : Type*} [MeasurableSpace β] {l : Filter α}
    (P : Measure β) [IsFiniteMeasure P] {f : α → Set β} {s : Set β}
    (ht : Tendsto (fun a ↦ P (f a)) l (𝓝 (P s))) :
    Tendsto (fun a ↦ P.real (f a)) l (𝓝 (P.real s)) :=
  (ENNReal.continuousAt_toReal (measure_ne_top P s)).tendsto.comp ht

/-- When `h < 1`, every probability measure admits a finite `quantileBallRadius P h x < ⊤`. -/
theorem quantileBallRadius_lt_top_of_lt_one {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P] {h : ℝ} (hh : h < 1) (x : E) :
    quantileBallRadius P h x < ⊤ := by
  have ht : Tendsto (fun m : ℕ ↦ P (Metric.closedBall x (m : ℝ))) atTop
      (𝓝 (P (⋃ m : ℕ, Metric.closedBall x (m : ℝ)))) :=
    tendsto_measure_iUnion_atTop fun _ _ hm ↦
      Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hm)
  rw [Metric.iUnion_closedBall_nat x] at ht
  have htend_real := tendsto_measureReal_of_tendsto P ht; rw [probReal_univ] at htend_real
  obtain ⟨m, hm1, hm_le⟩ :=
    ((eventually_ge_atTop (1 : ℕ)).and (htend_real.eventually (le_mem_nhds hh))).exists
  exact (iInf₂_le (m : ℝ) ⟨Nat.cast_pos.mpr hm1, hm_le⟩).trans_lt ENNReal.ofReal_lt_top

/-- Right-continuity of closed-ball probabilities implies `h ≤ P.real (closedBall x r₀)`
at `r₀ = (quantileBallRadius P h x).toReal` whenever `quantileBallRadius P h x < ⊤`. -/
theorem measureReal_closedBall_quantileBallRadius_ge {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
    {h : ℝ} (x : E) (hlt : quantileBallRadius P h x < ⊤) :
    h ≤ P.real (Metric.closedBall x (quantileBallRadius P h x).toReal) := by
  let r₀ : ℝ := (quantileBallRadius P h x).toReal
  have hr₀_eq : ENNReal.ofReal r₀ = quantileBallRadius P h x := ENNReal.ofReal_toReal hlt.ne
  have hgt : ∀ r > r₀, h ≤ P.real (Metric.closedBall x r) := fun r hr ↦ by
    have hlt_enn : quantileBallRadius P h x < ENNReal.ofReal r := by
      rw [← hr₀_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hr)).mpr hr
    rw [quantileBallRadius_def, iInf_lt_iff] at hlt_enn; obtain ⟨r', hr'⟩ := hlt_enn
    rw [iInf_lt_iff] at hr'
    exact hr'.1.2.trans (measureReal_mono (Metric.closedBall_subset_closedBall
      ((ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hr)).mp hr'.2).le))
  have hinter : (⋂ r > r₀, Metric.closedBall x r) = Metric.closedBall x r₀ := by
    ext y; simp only [Set.mem_iInter, Metric.mem_closedBall]
    exact ⟨fun hy ↦ le_of_forall_gt_imp_ge_of_dense fun r hr ↦ hy r hr,
      fun hy _ hr ↦ hy.trans hr.le⟩
  have htend : Tendsto (fun r ↦ P (Metric.closedBall x r)) (𝓝[Ioi r₀] r₀)
      (𝓝 (P (Metric.closedBall x r₀))) := by
    rw [← hinter]; exact tendsto_measure_biInter_gt
      (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet)
      (fun _ _ _ hle ↦ Metric.closedBall_subset_closedBall hle)
      ⟨r₀ + 1, by linarith, measure_ne_top P _⟩
  exact ge_of_tendsto (tendsto_measureReal_of_tendsto P htend)
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hgt))

/-- Under `P ≪ volume` on `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`), `quantileBallRadius P h x > 0`
for every `h > 0`. -/
theorem quantileBallRadius_pos_of_absCont {d : ℕ} (hd : 1 ≤ d)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (hP : P ≪ volume)
    {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) :
    0 < quantileBallRadius P h x := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hsingle : P ({x} : Set (EuclideanSpace ℝ (Fin d))) = 0 := hP (measure_singleton x)
  have hinter : (⋂ k : ℕ, Metric.closedBall x ((k : ℝ) + 1)⁻¹) = {x} := by
    ext y; simp only [Set.mem_iInter, Metric.mem_closedBall, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ dist_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      dist_nonneg), by rintro rfl k; rw [dist_self]; positivity⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; rw [one_div] at hk; linarith [hy k]
  have htend : Tendsto (fun k : ℕ ↦ P (Metric.closedBall x ((k : ℝ) + 1)⁻¹)) atTop (𝓝 (P {x})) := by
    rw [← hinter]; exact tendsto_measure_iInter_atTop (μ := P)
      (fun _ ↦ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet)
      (fun _ _ hab ↦ Metric.closedBall_subset_closedBall
        (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)))
      ⟨0, measure_ne_top P _⟩
  have htend_real := tendsto_measureReal_of_tendsto P htend
  rw [measureReal_def, hsingle, ENNReal.toReal_zero] at htend_real
  obtain ⟨k₀, _⟩ := (htend_real.eventually (gt_mem_nhds hh)).exists
  refine (ENNReal.ofReal_pos.mpr (by positivity : 0 < ((k₀ : ℝ) + 1)⁻¹)).trans_le
    (le_iInf₂ fun r hr ↦ ENNReal.ofReal_le_ofReal ?_)
  by_contra! hr_lt
  linarith [hr.2, measureReal_mono (μ := P) (Metric.closedBall_subset_closedBall hr_lt.le)]

/-- Under `P ≪ volume` on `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`), for every `0 < h < 1`,
`P.real (Metric.closedBall x (quantileBallRadius P h x).toReal) = h`. -/
theorem measureReal_closedBall_quantileBallRadius_eq {d : ℕ} (hd : 1 ≤ d)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (hP : P ≪ volume)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (x : EuclideanSpace ℝ (Fin d)) :
    P.real (Metric.closedBall x (quantileBallRadius P h x).toReal) = h := by
  -- Step 1: Establish `0 < r₀ < ∞` and the lower bound `h ≤ P.real (closedBall x r₀)`.
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hlt := quantileBallRadius_lt_top_of_lt_one P hh1 x
  have hpos := quantileBallRadius_pos_of_absCont hd P hP hh0 x
  let r₀ : ℝ := (quantileBallRadius P h x).toReal
  have hr₀_pos : 0 < r₀ := ENNReal.toReal_pos hpos.ne' hlt.ne
  have hr₀_eq : ENNReal.ofReal r₀ = quantileBallRadius P h x := ENNReal.ofReal_toReal hlt.ne
  have hge := measureReal_closedBall_quantileBallRadius_ge P x hlt
  -- Step 2: Exhaust the open ball `ball x r₀` from within to deduce `P.real (ball x r₀) ≤ h`.
  let seq : ℕ → ℝ := fun m ↦ r₀ * (1 - ((m : ℝ) + 2)⁻¹)
  have hseq_pos : ∀ m : ℕ, 0 < seq m := fun m ↦ mul_pos hr₀_pos (by
    have hinv : ((m : ℝ) + 2)⁻¹ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ (by positivity)).mpr
      (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
    linarith)
  have hseq_lt : ∀ m : ℕ, seq m < r₀ := fun m ↦
    mul_lt_of_lt_one_right hr₀_pos (sub_lt_self 1 (by positivity))
  have hunion : (⋃ m : ℕ, Metric.closedBall x (seq m)) = Metric.ball x r₀ := by
    ext y; simp only [Set.mem_iUnion, Metric.mem_closedBall, Metric.mem_ball]
    refine ⟨fun ⟨m, hm⟩ ↦ hm.trans_lt (hseq_lt m), fun hy ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hy) hr₀_pos)
    have hm1 : ((m : ℝ) + 2)⁻¹ < 1 / ((m : ℝ) + 1) := by
      rw [one_div]; exact inv_strictAnti₀ (by positivity) (by linarith)
    have hmul := (mul_lt_mul_of_pos_left (hm1.trans hm) hr₀_pos).le
    rw [mul_div_cancel₀ _ hr₀_pos.ne'] at hmul; exact ⟨m, by dsimp only [seq]; linarith⟩
  have hseq_le_h : ∀ m : ℕ, P.real (Metric.closedBall x (seq m)) ≤ h := fun m ↦ by
    by_contra! hgt
    have hle : quantileBallRadius P h x ≤ ENNReal.ofReal (seq m) :=
      iInf₂_le (seq m) ⟨hseq_pos m, hgt.le⟩
    rw [← hr₀_eq, ENNReal.ofReal_le_ofReal_iff (hseq_pos m).le] at hle; exact (hseq_lt m).not_ge hle
  have htend : Tendsto (fun m : ℕ ↦ P (Metric.closedBall x (seq m))) atTop
      (𝓝 (P (Metric.ball x r₀))) := by
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop fun a b hab ↦ Metric.closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (inv_anti₀ (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hab 2)) 1) hr₀_pos.le)
  have hball_le : P.real (Metric.ball x r₀) ≤ h :=
    le_of_tendsto (tendsto_measureReal_of_tendsto P htend) (Eventually.of_forall hseq_le_h)
  -- Step 3: Use `P (sphere x r₀) = 0` from `P ≪ volume` to close `closedBall x r₀`.
  have hsphere : P (Metric.sphere x r₀) = 0 := hP (Measure.addHaar_sphere volume x r₀)
  have hsub : Metric.closedBall x r₀ ⊆ Metric.ball x r₀ ∪ Metric.sphere x r₀ := fun y hy ↦
    (Metric.mem_closedBall.mp hy).eq_or_lt.elim (fun h ↦ Or.inr (Metric.mem_sphere.mpr h))
      (fun h ↦ Or.inl (Metric.mem_ball.mpr h))
  have hle := (measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_union_le (μ := P) (Metric.ball x r₀) (Metric.sphere x r₀))
  rw [measureReal_def (s := Metric.sphere x r₀), hsphere, ENNReal.toReal_zero, add_zero] at hle
  linarith

private lemma real_log_ge_one_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) :=
  (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.trans_le (by exact_mod_cast hn)).le

private lemma two_mul_add_one_sq_mul_exp_le {n d : ℕ} (hn : 3 ≤ n) {u τ : ℝ}
    (hu : u ≤ -(2 * (d : ℝ) + 3 + τ) * Real.log (n : ℝ)) :
    2 * (2 * (n : ℝ) + 1) ^ (d + 1) * Real.exp u ≤ (n : ℝ) ^ (-τ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n1 : 2 * (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
  have h2_le_n : (2 : ℝ) ≤ (n : ℝ) := by linarith
  have hpoly : 2 * (2 * (n : ℝ) + 1) ^ (d + 1) ≤ (n : ℝ) ^ (2 * d + 3) :=
    calc 2 * (2 * (n : ℝ) + 1) ^ (d + 1) ≤ (n : ℝ) * ((n : ℝ) ^ 2) ^ (d + 1) := by gcongr
      _ = (n : ℝ) ^ (2 * d + 3) := by rw [← pow_mul]; ring
  have hexp_le : Real.exp u ≤ (n : ℝ) ^ (-(2 * (d : ℝ) + 3 + τ)) := by
    rw [Real.rpow_def_of_pos hn_pos]; exact Real.exp_le_exp.mpr (by linarith)
  calc 2 * (2 * (n : ℝ) + 1) ^ (d + 1) * Real.exp u
      ≤ (n : ℝ) ^ (2 * d + 3) * (n : ℝ) ^ (-(2 * (d : ℝ) + 3 + τ)) :=
        mul_le_mul hpoly hexp_le (Real.exp_pos _).le (by positivity)
    _ = (n : ℝ) ^ (-τ) := by
        rw [← Real.rpow_natCast (n : ℝ) (2 * d + 3), ← Real.rpow_add hn_pos]
        congr 1; push_cast; ring

private lemma union_bound_Icc_rpow {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {a n : ℕ} (ha : 1 ≤ a) (hn_pos : 0 < (n : ℝ))
    {τ : ℝ} (f : ℕ → Set α) (hf : ∀ ℓ ∈ Finset.Icc a n, μ.real (f ℓ) ≤ (n : ℝ) ^ (-τ)) :
    μ.real (⋃ ℓ ∈ Finset.Icc a n, f ℓ) ≤ (n : ℝ) ^ (1 - τ) := by
  have hcard : ((Finset.Icc a n).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.Icc_subset_Icc_left ha)).trans_eq (by simp)
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc ∑ ℓ ∈ Finset.Icc a n, μ.real (f ℓ)
      ≤ ∑ _ ∈ Finset.Icc a n, (n : ℝ) ^ (-τ) := Finset.sum_le_sum hf
    _ = ((Finset.Icc a n).card : ℝ) * (n : ℝ) ^ (-τ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (n : ℝ) ^ (-τ) := by gcongr
    _ = (n : ℝ) ^ (1 - τ) := by
        nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos, sub_eq_add_neg]

private lemma filter_closedBall_eq_dist {E : Type*} [PseudoMetricSpace E] {n : ℕ}
    (X : Fin n → E) (x : E) (r : ℝ)
    [DecidablePred fun i : Fin n ↦ X i ∈ Metric.closedBall x r]
    [DecidablePred fun i : Fin n ↦ dist x (X i) ≤ r] :
    (Finset.univ.filter fun i : Fin n ↦ X i ∈ Metric.closedBall x r) =
      Finset.univ.filter fun i : Fin n ↦ dist x (X i) ≤ r := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Metric.mem_closedBall, dist_comm]

/-- **Uniform $k$-NN upper radius concentration**: on $\mathbb{R}^d$ ($d \ge 1$) with
$P \ll \mathrm{volume}$, $n \ge \max(3, 2d)$, $\tau > 0$, $\lceil \log n \rceil \le k \le n$, and
$h_+ = B_\tau k / n$ with $B_\tau = 128(2d + 3 + \tau)$,
$P^{\otimes n}(\exists x : \mathrm{nnDist}(X, x, k) > \zeta_{h_+}^P(x)) \le n^{-\tau}$. -/
theorem measureReal_exists_nnDist_gt_quantileBallRadius_le
    {d n k : ℕ} (hd : 1 ≤ d) (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (hP : P ≪ volume) (hn : max 3 (2 * d) ≤ n)
    {τ : ℝ} (hτ : 0 < τ) (hk_lo : Nat.ceil (Real.log n) ≤ k) (hk_hi : k ≤ n) :
    let Bτ : ℝ := 128 * (2 * (d : ℝ) + 3 + τ)
    let hplus : ℝ := Bτ * (k : ℝ) / (n : ℝ)
    (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → EuclideanSpace ℝ (Fin d) | ∃ x : EuclideanSpace ℝ (Fin d),
        quantileBallRadius P hplus x < ENNReal.ofReal (nnDist X x k)} ≤ (n : ℝ) ^ (-τ) := by
  classical
  have hn3 : 3 ≤ n := (le_max_left 3 (2 * d)).trans hn
  have hlog_ge : 1 ≤ Real.log (n : ℝ) := real_log_ge_one_of_three_le hn3
  have hk1 : 1 ≤ k := (Nat.one_le_ceil_iff.mpr (by linarith)).trans hk_lo
  have hn_pos : (0 : ℝ) < n := by positivity
  let Bτ : ℝ := 128 * (2 * (d : ℝ) + 3 + τ); let hplus : ℝ := Bτ * (k : ℝ) / (n : ℝ)
  have hhplus_pos : 0 < hplus := by positivity
  by_cases hh1 : 1 < hplus
  · refine (measureReal_mono (s₂ := ∅) (fun _ hx ↦ by
      obtain ⟨x, hx⟩ := hx
      rw [quantileBallRadius_eq_top_of_one_lt P hh1 x] at hx; exact hx.not_ge le_top)
      (measure_ne_top _ _)).trans (by rw [measureReal_empty]; positivity)
  · push Not at hh1
    have hsub : {X : Fin n → EuclideanSpace ℝ (Fin d) | ∃ x : EuclideanSpace ℝ (Fin d),
          quantileBallRadius P hplus x < ENNReal.ofReal (nnDist X x k)} ⊆
        {X : Fin n → EuclideanSpace ℝ (Fin d) |
          ∃ B ∈ closedBallFamily (EuclideanSpace ℝ (Fin d)), hplus ≤ P.real B ∧
            ((Finset.univ.filter fun i : Fin n ↦ X i ∈ B).card : ℝ) <
              (1 - (1 / 2 : ℝ)) / 2 * (n : ℝ) * hplus} := by
      rintro X ⟨x, hx⟩
      have hlt_top : quantileBallRadius P hplus x < ⊤ := lt_of_lt_of_le hx le_top
      let r₀ : ℝ := (quantileBallRadius P hplus x).toReal
      have hr₀_pos : 0 < r₀ :=
        ENNReal.toReal_pos (quantileBallRadius_pos_of_absCont hd P hP hhplus_pos x).ne' hlt_top.ne
      have hr₀_lt_nn : r₀ < nnDist X x k := by
        by_contra! hle
        exact hx.not_ge ((ENNReal.ofReal_toReal hlt_top.ne) ▸ ENNReal.ofReal_le_ofReal hle)
      have hcard_lt : ((Finset.univ.filter fun i : Fin n ↦ dist x (X i) ≤ r₀).card : ℝ) <
          (k : ℝ) := by exact_mod_cast (lt_nnDist_iff_card_filter_lt hk1 hk_hi r₀).mp hr₀_lt_nn
      have hEq : (1 - (1 / 2 : ℝ)) / 2 * (n : ℝ) * hplus =
          32 * (2 * (d : ℝ) + 3 + τ) * (k : ℝ) := by
        dsimp only [hplus, Bτ]; field_simp [hn_pos.ne']; ring
      have hcnt : ((Finset.univ.filter fun i : Fin n ↦ X i ∈ Metric.closedBall x r₀).card : ℝ) <
          (1 - (1 / 2 : ℝ)) / 2 * (n : ℝ) * hplus := by
        rw [filter_closedBall_eq_dist]
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have : (0 : ℝ) < k := by positivity
        exact hcard_lt.trans_le (hEq ▸ by nlinarith)
      exact ⟨Metric.closedBall x r₀, closedBall_mem_closedBallFamily x hr₀_pos,
        measureReal_closedBall_quantileBallRadius_ge P x hlt_top, hcnt⟩
    have hcond : 8 * Real.log 2 ≤ (n : ℝ) * hplus * (1 / 2 : ℝ) ^ 2 := by
      have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      have hnh : (n : ℝ) * hplus * (1 / 2 : ℝ) ^ 2 = 32 * (2 * (d : ℝ) + 3 + τ) * (k : ℝ) := by
        dsimp only [hplus, Bτ]; field_simp [hn_pos.ne']; ring
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      rw [hnh]; nlinarith
    have hvc := measureReal_exists_closedBall_empiricalCount_lt P (by omega : 1 ≤ n)
      hhplus_pos hh1 (by norm_num) (by norm_num) hcond
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      (hvc.trans (two_mul_add_one_sq_mul_exp_le hn3 ?_))
    have hexp_eq : -((n : ℝ) * hplus * (1 / 2 : ℝ) ^ 2) / 32 =
        -(2 * (d : ℝ) + 3 + τ) * (k : ℝ) := by
      dsimp only [hplus, Bτ]; field_simp [hn_pos.ne']; ring
    have hk_log : Real.log (n : ℝ) ≤ (k : ℝ) :=
      (Nat.le_ceil (Real.log (n : ℝ))).trans (by exact_mod_cast hk_lo)
    rw [hexp_eq]; nlinarith [show 0 ≤ 2 * (d : ℝ) + 3 + τ by positivity]

/-- Variable-$k$ union bound for uniform $k$-NN upper radius concentration. -/
theorem measureReal_exists_var_nnDist_gt_quantileBallRadius_le
    {d n : ℕ} (hd : 1 ≤ d) (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (hP : P ≪ volume) (hn : max 3 (2 * d) ≤ n)
    {τ : ℝ} (hτ : 0 < τ) (k : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℕ) :
    let Bτ : ℝ := 128 * (2 * (d : ℝ) + 3 + τ)
    (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → EuclideanSpace ℝ (Fin d) | ∃ x : EuclideanSpace ℝ (Fin d),
        Nat.ceil (Real.log n) ≤ k X x ∧ k X x ≤ n ∧
        quantileBallRadius P (Bτ * (k X x : ℝ) / (n : ℝ)) x <
          ENNReal.ofReal (nnDist X x (k X x))} ≤ (n : ℝ) ^ (1 - τ) := by
  have hn3 : 3 ≤ n := (le_max_left 3 (2 * d)).trans hn
  have hlog_ge : 1 ≤ Real.log (n : ℝ) := real_log_ge_one_of_three_le hn3
  let Bτ : ℝ := 128 * (2 * (d : ℝ) + 3 + τ)
  have hsub : {X : Fin n → EuclideanSpace ℝ (Fin d) | ∃ x : EuclideanSpace ℝ (Fin d),
        Nat.ceil (Real.log n) ≤ k X x ∧ k X x ≤ n ∧
        quantileBallRadius P (Bτ * (k X x : ℝ) / (n : ℝ)) x <
          ENNReal.ofReal (nnDist X x (k X x))} ⊆
      ⋃ ℓ ∈ Finset.Icc (Nat.ceil (Real.log (n : ℝ))) n,
        {X : Fin n → EuclideanSpace ℝ (Fin d) | ∃ x : EuclideanSpace ℝ (Fin d),
          quantileBallRadius P (Bτ * (ℓ : ℝ) / (n : ℝ)) x < ENNReal.ofReal (nnDist X x ℓ)} :=
    fun _ ⟨x, hlo, hhi, hx⟩ ↦ Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hlo, hhi⟩) ⟨x, hx⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    (union_bound_Icc_rpow _ (Nat.one_le_ceil_iff.mpr (by linarith)) (by positivity) _ fun ℓ hℓ ↦
      measureReal_exists_nnDist_gt_quantileBallRadius_le hd P hP hn hτ
        (Finset.mem_Icc.mp hℓ).1 (Finset.mem_Icc.mp hℓ).2)

/-- **Uniform $k$-NN lower radius concentration**: on $\mathbb{R}^d$ ($d \ge 1$) with
$P \ll \mathrm{volume}$, $n \ge \max(3, 2d)$, $\tau > 0$, $V_\tau = 12(2d + 3 + \tau)$,
$\lceil V_\tau \log n \rceil \le k \le n$, and $h_- = \frac{1}{2 + \sqrt{10}} k / n$,
$P^{\otimes n}(\exists x : \mathrm{nnDist}(X, x, k) \le \zeta_{h_-}^P(x)) \le n^{-\tau}$. -/
theorem measureReal_exists_nnDist_le_quantileBallRadius_le
    {d n k : ℕ} (hd : 1 ≤ d) (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (hP : P ≪ volume) (hn : max 3 (2 * d) ≤ n)
    {τ : ℝ} (hτ : 0 < τ)
    (hk_lo : Nat.ceil (12 * (2 * (d : ℝ) + 3 + τ) * Real.log n) ≤ k) (hk_hi : k ≤ n) :
    let c₁ : ℝ := 1 / (2 + √10)
    let hminus : ℝ := c₁ * (k : ℝ) / (n : ℝ)
    (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → EuclideanSpace ℝ (Fin d) | ∃ x : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (nnDist X x k) ≤ quantileBallRadius P hminus x} ≤ (n : ℝ) ^ (-τ) := by
  classical
  have hn3 : 3 ≤ n := (le_max_left 3 (2 * d)).trans hn
  have hlog_ge : 1 ≤ Real.log (n : ℝ) := real_log_ge_one_of_three_le hn3
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk1 : 1 ≤ k := (Nat.one_le_ceil_iff.mpr (mul_pos (by linarith) (by linarith))).trans hk_lo
  have hn_pos : (0 : ℝ) < n := by positivity
  let c₁ : ℝ := 1 / (2 + √10); let lam : ℝ := √(5 / 2); let hminus : ℝ := c₁ * (k : ℝ) / (n : ℝ)
  have hc₁_lt : c₁ < 1 := by
    dsimp only [c₁]; rw [div_lt_one (by positivity)]; linarith [Real.sqrt_nonneg 10]
  have hhminus_pos : 0 < hminus := by positivity
  have hhminus_lt : hminus < 1 := by
    have hkn : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hk_hi)
    dsimp only [hminus]; rw [mul_div_assoc]; nlinarith [show 0 < c₁ by positivity]
  have hlam1 : 1 ≤ lam := by
    dsimp only [lam]; rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
  have h2lam : 2 * (1 + lam) = 2 + √10 := by
    have hsq : (2 * lam) ^ 2 = 10 := by
      dsimp only [lam]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith [show 2 * lam = √10 by rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * lam), hsq]]
  have h2lam_c1 : 2 * (1 + lam) * c₁ = 1 := by
    rw [h2lam]; dsimp only [c₁]; rw [mul_one_div_cancel (by positivity)]
  have hsub : {X : Fin n → EuclideanSpace ℝ (Fin d) | ∃ x : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (nnDist X x k) ≤ quantileBallRadius P hminus x} ⊆
      {X : Fin n → EuclideanSpace ℝ (Fin d) |
        ∃ B ∈ closedBallFamily (EuclideanSpace ℝ (Fin d)), P.real B ≤ hminus ∧
          2 * (1 + lam) * (n : ℝ) * hminus ≤
            ((Finset.univ.filter fun i : Fin n ↦ X i ∈ B).card : ℝ)} := by
    rintro X ⟨x, hx⟩
    have hlt_top := quantileBallRadius_lt_top_of_lt_one P hhminus_lt x
    let r₀ : ℝ := (quantileBallRadius P hminus x).toReal
    have hr₀_pos : 0 < r₀ :=
      ENNReal.toReal_pos (quantileBallRadius_pos_of_absCont hd P hP hhminus_pos x).ne' hlt_top.ne
    have hnn_le : nnDist X x k ≤ r₀ :=
      (ENNReal.ofReal_le_ofReal_iff hr₀_pos.le).mp ((ENNReal.ofReal_toReal hlt_top.ne).symm ▸ hx)
    have hcard_ge : (k : ℝ) ≤
        ((Finset.univ.filter fun i : Fin n ↦ dist x (X i) ≤ r₀).card : ℝ) := by
      exact_mod_cast (nnDist_le_iff_card_filter_ge hk1 hk_hi r₀).mp hnn_le
    have hthresh : 2 * (1 + lam) * (n : ℝ) * hminus = (k : ℝ) := by
      dsimp only [hminus]; rw [show 2 * (1 + lam) * (n : ℝ) * (c₁ * (k : ℝ) / (n : ℝ)) =
        (2 * (1 + lam) * c₁) * (k : ℝ) * ((n : ℝ) / (n : ℝ)) by ring,
        h2lam_c1, div_self hn_pos.ne']; ring
    exact ⟨Metric.closedBall x r₀, closedBall_mem_closedBallFamily x hr₀_pos,
      (measureReal_closedBall_quantileBallRadius_eq hd P hP hhminus_pos hhminus_lt x).le,
      by rw [filter_closedBall_eq_dist, hthresh]; exact hcard_ge⟩
  have hvc := measureReal_exists_closedBall_empiricalCount_ge P (by omega : 1 ≤ n)
    hhminus_pos hhminus_lt.le (by linarith) (Or.inl hlam1)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    (hvc.trans (two_mul_add_one_sq_mul_exp_le hn3 ?_))
  have hexp_eq : -((1 + lam) * (n : ℝ) * hminus) / 6 = -(k : ℝ) / 12 := by
    have h1 : (1 + lam) * c₁ = 1 / 2 := by linarith
    dsimp only [hminus]; rw [show -((1 + lam) * (n : ℝ) * (c₁ * (k : ℝ) / (n : ℝ))) / 6 =
      -(((1 + lam) * c₁) * (k : ℝ) * ((n : ℝ) / (n : ℝ))) / 6 by ring,
      h1, div_self hn_pos.ne']; ring
  have hk_log : 12 * (2 * (d : ℝ) + 3 + τ) * Real.log (n : ℝ) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk_lo)
  rw [hexp_eq]; linarith

/-- Variable-$k$ union bound for uniform $k$-NN lower radius concentration. -/
theorem measureReal_exists_var_nnDist_le_quantileBallRadius_le
    {d n : ℕ} (hd : 1 ≤ d) (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] (hP : P ≪ volume) (hn : max 3 (2 * d) ≤ n)
    {τ : ℝ} (hτ : 0 < τ) (k : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℕ) :
    let c₁ : ℝ := 1 / (2 + √10)
    let Vτ : ℝ := 12 * (2 * (d : ℝ) + 3 + τ)
    (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → EuclideanSpace ℝ (Fin d) | ∃ x : EuclideanSpace ℝ (Fin d),
        Nat.ceil (Vτ * Real.log n) ≤ k X x ∧ k X x ≤ n ∧
        ENNReal.ofReal (nnDist X x (k X x)) ≤
          quantileBallRadius P (c₁ * (k X x : ℝ) / (n : ℝ)) x} ≤ (n : ℝ) ^ (1 - τ) := by
  have hn3 : 3 ≤ n := (le_max_left 3 (2 * d)).trans hn
  have hlog_ge : 1 ≤ Real.log (n : ℝ) := real_log_ge_one_of_three_le hn3
  let c₁ : ℝ := 1 / (2 + √10); let Vτ : ℝ := 12 * (2 * (d : ℝ) + 3 + τ)
  have hsub : {X : Fin n → EuclideanSpace ℝ (Fin d) | ∃ x : EuclideanSpace ℝ (Fin d),
        Nat.ceil (Vτ * Real.log n) ≤ k X x ∧ k X x ≤ n ∧
        ENNReal.ofReal (nnDist X x (k X x)) ≤
          quantileBallRadius P (c₁ * (k X x : ℝ) / (n : ℝ)) x} ⊆
      ⋃ ℓ ∈ Finset.Icc (Nat.ceil (Vτ * Real.log (n : ℝ))) n,
        {X : Fin n → EuclideanSpace ℝ (Fin d) | ∃ x : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (nnDist X x ℓ) ≤ quantileBallRadius P (c₁ * (ℓ : ℝ) / (n : ℝ)) x} :=
    fun _ ⟨x, hlo, hhi, hx⟩ ↦ Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hlo, hhi⟩) ⟨x, hx⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    (union_bound_Icc_rpow _ (Nat.one_le_ceil_iff.mpr (by positivity)) (by positivity) _ fun ℓ hℓ ↦
      measureReal_exists_nnDist_le_quantileBallRadius_le hd P hP hn hτ
        (Finset.mem_Icc.mp hℓ).1 (Finset.mem_Icc.mp hℓ).2)

end QuantileBallRadius

/-! ### 2. Sub-Exponential MGF Bridge and Uniform $k$-NN Variance Concentration -/

section SubExponentialNNConcentration

/-- **Local quadratic MGF to two-sided sub-gamma bridge**: if `0 < α`, `0 ≤ ν`, and for all
`|t| ≤ α⁻¹`, `exp (t * ε)` is `μ`-integrable with `mgf ε μ t ≤ exp (ν ^ 2 * t ^ 2 / 2)`, then
`HasTwoSidedSubGammaMGF ε ⟨ν ^ 2, sq_nonneg ν⟩ ⟨α, hα.le⟩ μ`. -/
theorem hasTwoSidedSubGammaMGF_of_mgf_le_exp_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : Ω → ℝ} {ν α : ℝ} (hα : 0 < α) (_hν : 0 ≤ ν)
    (hmgf : ∀ t : ℝ, |t| ≤ α⁻¹ →
      Integrable (fun ω ↦ Real.exp (t * ε ω)) μ ∧ mgf ε μ t ≤ Real.exp (ν ^ 2 * t ^ 2 / 2)) :
    HasTwoSidedSubGammaMGF ε ⟨ν ^ 2, sq_nonneg ν⟩ ⟨α, hα.le⟩ μ := by
  have hle : ∀ {t : ℝ}, (⟨α, hα.le⟩ : ℝ≥0) * |t| < 1 → |t| ≤ α⁻¹ := fun {t} hct ↦ by
    rw [← one_div]; exact (le_div_iff₀ hα).mpr (by change α * |t| < 1 at hct; linarith)
  refine hasTwoSidedSubGammaMGF_iff_abs.mpr ⟨fun t hct ↦ (hmgf t (hle hct)).1, fun t hct ↦ ?_⟩
  refine (hmgf t (hle hct)).2.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by positivity)
    (by have hct' : α * |t| < 1 := hct; change 0 < 2 * (1 - α * |t|); linarith [hct'])
    (by change 2 * (1 - α * |t|) ≤ 2; linarith [mul_nonneg hα.le (abs_nonneg t)])))

/-- Borel measurability of the set of design tuples `x : Fin n → E` realizing a given permutation
`σ : Equiv.Perm (Fin n)` via an $F_\sigma$ union of compact-fiber projections. -/
@[measurability]
theorem measurableSet_mem_range_nnOrder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {x : Fin n → E | σ ∈ Set.range (nnOrder x)} := by
  -- Step 1: Express `{x | σ ∈ range (nnOrder x)}` as a countable union of projections `K R m`.
  let K : ℕ → ℕ → Set ((Fin n → E) × E) := fun R m ↦ {p | ‖p.2‖ ≤ (R : ℝ) ∧ ∀ i j : Fin n,
    i < j → if σ i < σ j then dist p.2 (p.1 (σ i)) ≤ dist p.2 (p.1 (σ j))
    else dist p.2 (p.1 (σ i)) + ((m : ℝ) + 1)⁻¹ ≤ dist p.2 (p.1 (σ j))}
  have hunion : {x : Fin n → E | σ ∈ Set.range (nnOrder x)} =
      ⋃ (R : ℕ) (m : ℕ), Prod.fst '' K R m := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_range, Set.mem_iUnion, Set.mem_image, Prod.exists]
    constructor
    · rintro ⟨z, hz⟩; rw [nnOrder_eq_iff] at hz; obtain ⟨R, hR⟩ := exists_nat_ge ‖z‖
      have hm_pair : ∀ p : Fin n × Fin n, ∃ m : ℕ, p.1 < p.2 → ¬ σ p.1 < σ p.2 →
          dist z (x (σ p.1)) + ((m : ℝ) + 1)⁻¹ ≤ dist z (x (σ p.2)) := fun ⟨i, j⟩ ↦ by
        by_cases hlt : i < j
        · by_cases hσ : σ i < σ j; · exact ⟨0, fun _ hnot ↦ (hnot hσ).elim⟩
          · have hlt_dist : dist z (x (σ i)) < dist z (x (σ j)) := by
              rcases (nnKeyLt_iff x z (σ i) (σ j)).mp (hz i j hlt) with hdist | ⟨_, hσlt⟩
              · exact hdist
              · exact (hσ hσlt).elim
            obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt_dist)
            exact ⟨m, fun _ _ ↦ by rw [one_div] at hm; linarith⟩
        · exact ⟨0, fun h _ ↦ (hlt h).elim⟩
      choose m_fn hm_fn using hm_pair; let m : ℕ := Finset.univ.sup m_fn
      refine ⟨R, m, x, z, ⟨hR, fun i j hij ↦ ?_⟩, rfl⟩
      split_ifs with hσ; · exact nnKeyLt_dist_le (hz i j hij)
      · have hinv : ((m : ℝ) + 1)⁻¹ ≤ ((m_fn (i, j) : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ (i, j))) 1)
        linarith [hm_fn (i, j) hij hσ]
    · rintro ⟨R, m, x', z, ⟨_, hcond⟩, rfl⟩
      refine ⟨z, (nnOrder_eq_iff x' z σ).mpr fun i j hij ↦ ?_⟩
      have hc := hcond i j hij; split_ifs at hc with hσ
      · exact hc.eq_or_lt.elim (fun h ↦ Or.inr ⟨h, hσ⟩) Or.inl
      · exact Or.inl (by linarith [show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity])
  -- Step 2: Show each `K R m` is closed and its first projection is closed by compactness.
  have hclosed_K : ∀ R m : ℕ, IsClosed (K R m) := fun R m ↦ by
    change IsClosed ({p : (Fin n → E) × E | ‖p.2‖ ≤ (R : ℝ)} ∩
      {p : (Fin n → E) × E | ∀ i j : Fin n, i < j →
        if σ i < σ j then dist p.2 (p.1 (σ i)) ≤ dist p.2 (p.1 (σ j))
        else dist p.2 (p.1 (σ i)) + ((m : ℝ) + 1)⁻¹ ≤ dist p.2 (p.1 (σ j))})
    refine (isClosed_le continuous_snd.norm continuous_const).inter ?_
    rw [show {p : (Fin n → E) × E | ∀ i j : Fin n, i < j →
        if σ i < σ j then dist p.2 (p.1 (σ i)) ≤ dist p.2 (p.1 (σ j))
        else dist p.2 (p.1 (σ i)) + ((m : ℝ) + 1)⁻¹ ≤ dist p.2 (p.1 (σ j))} =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i < j, {p : (Fin n → E) × E |
          if σ i < σ j then dist p.2 (p.1 (σ i)) ≤ dist p.2 (p.1 (σ j))
          else dist p.2 (p.1 (σ i)) + ((m : ℝ) + 1)⁻¹ ≤ dist p.2 (p.1 (σ j))} from by ext p; simp]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
    split_ifs
    · exact isClosed_le (continuous_snd.dist ((continuous_apply _).comp continuous_fst))
        (continuous_snd.dist ((continuous_apply _).comp continuous_fst))
    · exact isClosed_le
        ((continuous_snd.dist ((continuous_apply _).comp continuous_fst)).add continuous_const)
        (continuous_snd.dist ((continuous_apply _).comp continuous_fst))
  have hclosed_proj : ∀ R m : ℕ, IsClosed (Prod.fst '' K R m) := fun R m ↦ by
    have : CompactSpace (Metric.closedBall (0 : E) (R : ℝ)) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) (R : ℝ))
    let ι : (Fin n → E) × Metric.closedBall (0 : E) (R : ℝ) → (Fin n → E) × E :=
      Prod.map id Subtype.val
    rw [show Prod.fst '' K R m = Prod.fst '' (ι ⁻¹' K R m) from by
      ext x; simp only [Set.mem_image, Set.mem_preimage, Prod.exists, ι, Prod.map_apply, id_eq]
      exact ⟨fun ⟨a, b, hz, ha⟩ ↦ ⟨a, ⟨b, Metric.mem_closedBall.mpr
        (by rw [dist_zero_right]; exact hz.1)⟩, hz, ha⟩, fun ⟨a, ⟨b, _⟩, hz, ha⟩ ↦ ⟨a, b, hz, ha⟩⟩]
    exact isClosedMap_fst_of_compactSpace _
      ((hclosed_K R m).preimage (continuous_id.prodMap continuous_subtypeVal))
  rw [hunion]; exact MeasurableSet.iUnion fun R ↦ MeasurableSet.iUnion fun m ↦
    (hclosed_proj R m).measurableSet

private lemma nnEstimator_sub_badSet_decomp
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {n k_min : ℕ}
    (hd : 1 ≤ Module.finrank ℝ E) (hn : 2 * Module.finrank ℝ E ≤ n) (hk_min1 : 1 ≤ k_min)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin n → E} {ε : Fin n → Ω → ℝ}
    (hX : Measurable X) (hε_meas : ∀ i, Measurable (ε i)) (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ i j, IdentDistrib (ε i) (ε j) P P) (hXε : IndepFun X (fun ω i ↦ ε i ω) P)
    {v c : ℝ≥0} (hsg : HasTwoSidedSubGammaMGF (ε ⟨0, by omega⟩) v c P)
    (k : (Fin n → E) → E → ℕ) (η : ℝ) :
    let i₀ : Fin n := ⟨0, by omega⟩; let με : Measure ℝ := P.map (ε i₀)
    let πμε : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ με
    let c_eff : ℝ≥0 := ⟨(c : ℝ) / √(k_min : ℝ), by positivity⟩
    (∀ (σ : Equiv.Perm (Fin n)) (ℓ : ℕ), ℓ ∈ Finset.Icc k_min n → HasTwoSidedSubGammaMGF
      (fun e : Fin n → ℝ ↦ (√(ℓ : ℝ))⁻¹ * ∑ i : Fin n, if (i : ℕ) < ℓ then e (σ i) else 0)
      v c_eff πμε) ∧
    (∀ B : ℝ, (∀ (σ : Equiv.Perm (Fin n)) (ℓ : ℕ), ℓ ∈ Finset.Icc k_min n → πμε.real
        {e : Fin n → ℝ | η ≤ |(√(ℓ : ℝ))⁻¹ *
          ∑ i : Fin n, if (i : ℕ) < ℓ then e (σ i) else 0|} ≤ B) →
      0 ≤ B → P.real {ω | ∃ z : E, k_min ≤ k (X ω) z ∧ k (X ω) z ≤ n ∧
        η ≤ √(k (X ω) z : ℝ) * |nnEstimator (k (X ω)) (X ω) (fun i ↦ ε i ω) z|} ≤
        ((25 : ℝ) / (Module.finrank ℝ E : ℝ)) ^ Module.finrank ℝ E *
          (n : ℝ) ^ (2 * Module.finrank ℝ E + 1) * B) := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩; let μX := P.map X
  let με := P.map (ε i₀); let πμε := Measure.pi fun _ : Fin n ↦ με
  let c_eff : ℝ≥0 := ⟨(c : ℝ) / √(k_min : ℝ), by positivity⟩
  -- Step 1: Every normalized sum over `ℓ ∈ [k_min, n]` is two-sided `(v, c_eff)`-sub-gamma.
  have hsg_sum : ∀ (σ : Equiv.Perm (Fin n)) (ℓ : ℕ), ℓ ∈ Finset.Icc k_min n → HasTwoSidedSubGammaMGF
      (fun e : Fin n → ℝ ↦ (√(ℓ : ℝ))⁻¹ * ∑ i : Fin n, if (i : ℕ) < ℓ then e (σ i) else 0)
      v c_eff πμε := fun σ ℓ hℓ ↦ by
    rw [Finset.mem_Icc] at hℓ
    let sℓ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < ℓ
    have hsℓ_card : sℓ.card = ℓ := by
      have himg : sℓ = Finset.univ.image (Fin.castLE hℓ.2 : Fin ℓ → Fin n) := by
        ext i; simp only [sℓ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hi ↦ ⟨⟨i, hi⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩
      rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hℓ.2),
        Finset.card_univ, Fintype.card_fin]
    have hsℓ_ne : sℓ.Nonempty := Finset.card_pos.mp (hsℓ_card.symm ▸ by omega)
    have hcoord_sg : ∀ i ∈ sℓ, HasTwoSidedSubGammaMGF (fun e : Fin n → ℝ ↦ e (σ i)) v c πμε :=
      fun i _ ↦ (HasTwoSidedSubGammaMGF.id_map_iff (measurable_pi_apply (σ i)).aemeasurable).mp
        ((measurePreserving_eval (fun _ : Fin n ↦ με) (σ i)).map_eq.symm ▸
          (HasTwoSidedSubGammaMGF.id_map_iff (hε_meas i₀).aemeasurable).mpr hsg)
    have hscaled := (HasTwoSidedSubGammaMGF.sum_of_iIndepFun
      ((iIndepFun_pi fun _ ↦ aemeasurable_id).precomp σ.injective) hcoord_sg).const_mul (√(ℓ : ℝ))⁻¹
    have hv_eq : ‖(√(ℓ : ℝ))⁻¹‖₊ ^ 2 * (∑ _ ∈ sℓ, v) ≤ v := by
      rw [Finset.sum_const, nsmul_eq_mul, hsℓ_card, ← NNReal.coe_le_coe]; push_cast
      have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
      rw [Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt hℓ_pos.le]
      field_simp [hℓ_pos.ne']; exact le_rfl
    have hc_eq : ‖(√(ℓ : ℝ))⁻¹‖₊ * (sℓ.sup fun _ ↦ c) ≤ c_eff := by
      rw [Finset.sup_const hsℓ_ne c, ← NNReal.coe_le_coe]; push_cast
      rw [Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
      exact div_le_div_of_nonneg_left c.coe_nonneg (Real.sqrt_pos.mpr (by exact_mod_cast hk_min1))
        (Real.sqrt_le_sqrt (by exact_mod_cast hℓ.1))
    exact (hscaled.mono hv_eq hc_eq).congr (ae_of_all _ fun e ↦ by simp [sℓ, Finset.sum_filter])
  refine ⟨hsg_sum, fun B hB hB0 ↦ ?_⟩
  -- Step 2: Cover the sample event by a Borel product set `Ebad` and bound its `x`-slices.
  let Ebad : Set ((Fin n → E) × (Fin n → ℝ)) := {p | ∃ σ ∈ Set.range (nnOrder p.1),
    ∃ ℓ ∈ Finset.Icc k_min n,
      η ≤ |(√(ℓ : ℝ))⁻¹ * ∑ i : Fin n, if (i : ℕ) < ℓ then p.2 (σ i) else 0|}
  have hE_meas : MeasurableSet Ebad := by
    rw [show Ebad = ⋃ σ : Equiv.Perm (Fin n), ⋃ ℓ ∈ Finset.Icc k_min n,
        {x : Fin n → E | σ ∈ Set.range (nnOrder x)} ×ˢ
        {e : Fin n → ℝ | η ≤ |(√(ℓ : ℝ))⁻¹ * ∑ i : Fin n, if (i : ℕ) < ℓ then e (σ i) else 0|} from
      by ext ⟨x, e⟩; simp only [Ebad, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, exists_prop]
         exact ⟨fun ⟨σ, hσ, ℓ, hℓ, hle⟩ ↦ ⟨σ, ℓ, hℓ, hσ, hle⟩,
           fun ⟨σ, ℓ, hℓ, hσ, hle⟩ ↦ ⟨σ, hσ, ℓ, hℓ, hle⟩⟩]
    refine MeasurableSet.iUnion fun σ ↦ MeasurableSet.iUnion fun ℓ ↦ MeasurableSet.iUnion fun _ ↦
      (measurableSet_mem_range_nnOrder σ).prod ?_
    have hm_i : ∀ i : Fin n, Measurable fun e : Fin n → ℝ ↦
        if (i : ℕ) < ℓ then e (σ i) else 0 := fun i ↦ by
      by_cases hi : (i : ℕ) < ℓ <;> simp [hi, measurable_pi_apply, measurable_const]
    exact (continuous_abs.measurable.comp (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ ↦ hm_i i))) measurableSet_Ici
  have hsub_pre : {ω | ∃ z : E, k_min ≤ k (X ω) z ∧ k (X ω) z ≤ n ∧ η ≤ √(k (X ω) z : ℝ) *
      |nnEstimator (k (X ω)) (X ω) (fun i ↦ ε i ω) z|} ⊆
      (fun ω ↦ (X ω, fun i ↦ ε i ω)) ⁻¹' Ebad := by
    rintro ω ⟨z, hk1, hkn, hη⟩
    refine ⟨nnOrder (X ω) z, ⟨z, rfl⟩, k (X ω) z, Finset.mem_Icc.mpr ⟨hk1, hkn⟩, ?_⟩
    have hk_pos : (0 : ℝ) < k (X ω) z := by exact_mod_cast hk_min1.trans hk1
    have hs : 0 < √(k (X ω) z : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hsqrt_eq : √(k (X ω) z : ℝ) * ((k (X ω) z : ℝ)⁻¹) = (√(k (X ω) z : ℝ))⁻¹ := by
      calc √(k (X ω) z : ℝ) * ((k (X ω) z : ℝ)⁻¹)
          = √(k (X ω) z : ℝ) * (√(k (X ω) z : ℝ) * √(k (X ω) z : ℝ))⁻¹ := by
              rw [Real.mul_self_sqrt hk_pos.le]
        _ = (√(k (X ω) z : ℝ))⁻¹ := by field_simp [hs.ne']
    rw [nnEstimator_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr hk_pos.le), ← mul_assoc, hsqrt_eq,
      Finset.sum_filter, ← abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← abs_mul] at hη
    exact hη
  have hε_vec : Measurable (fun ω i ↦ ε i ω) := Measurable.of_eval hε_meas
  have hprod_law : P.map (fun ω ↦ (X ω, fun i ↦ ε i ω)) = μX.prod πμε := by
    rw [hXε.map_prod_eq_prod_map_map hX.aemeasurable hε_vec.aemeasurable,
      hε_indep.map_fun_eq_pi_map fun i ↦ (hε_meas i).aemeasurable,
      congrArg Measure.pi (funext fun i ↦ (hε_ident i i₀).map_eq)]
  have hmeas_eq : P.real ((fun ω ↦ (X ω, fun i ↦ ε i ω)) ⁻¹' Ebad) =
      ∫ x, πμε.real (Prod.mk x ⁻¹' Ebad) ∂μX := by
    rw [measureReal_def, ← Measure.map_apply (hX.prodMk hε_vec) hE_meas, hprod_law,
      Measure.prod_apply hE_meas]
    have hlin : ∫⁻ x, πμε (Prod.mk x ⁻¹' Ebad) ∂μX =
        ENNReal.ofReal (∫ x, πμε.real (Prod.mk x ⁻¹' Ebad) ∂μX) := by
      rw [ofReal_integral_eq_lintegral_ofReal (Measure.integrable_measure_prodMk_left
        (μ := μX) (ν := πμε) hE_meas (measure_ne_top _ _)) (ae_of_all _ fun _ ↦ measureReal_nonneg)]
      exact lintegral_congr fun x ↦ by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top πμε _)]
    rw [hlin, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  have hslice_le : ∀ x : Fin n → E, πμε.real (Prod.mk x ⁻¹' Ebad) ≤
      ((25 : ℝ) / (Module.finrank ℝ E : ℝ)) ^ Module.finrank ℝ E *
        (n : ℝ) ^ (2 * Module.finrank ℝ E + 1) * B := fun x ↦ by
    let Sord : Finset (Equiv.Perm (Fin n)) := (Set.toFinite (Set.range (nnOrder x))).toFinset
    have hsub_x : Prod.mk x ⁻¹' Ebad ⊆ ⋃ p ∈ (Sord ×ˢ Finset.Icc k_min n), {e : Fin n → ℝ |
        η ≤ |(√(p.2 : ℝ))⁻¹ * ∑ i : Fin n, if (i : ℕ) < p.2 then e (p.1 i) else 0|} := by
      rintro e ⟨σ, hσ, ℓ, hℓ, hle⟩
      refine Set.mem_iUnion₂.mpr ⟨(σ, ℓ),
        Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr hσ, hℓ⟩, ?_⟩
      simpa [Finset.sum_filter] using hle
    have hSord_card : (Sord.card : ℝ) ≤
        ((25 : ℝ) / (Module.finrank ℝ E : ℝ)) ^ Module.finrank ℝ E *
          (n : ℝ) ^ (2 * Module.finrank ℝ E) := by
      rw [show Sord.card = Nat.card (Set.range (nnOrder x)) from by
        rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]; congr 1; ext σ; simp [Sord]]
      exact card_range_nnOrder_le_biauDevroye x hd hn
    have hI_card : ((Finset.Icc k_min n).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.Icc_subset_Icc_left hk_min1)).trans_eq (by simp)
    refine (measureReal_mono hsub_x (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    have hsum_le : ∑ p ∈ (Sord ×ˢ Finset.Icc k_min n), πμε.real
        {e : Fin n → ℝ | η ≤ |(√(p.2 : ℝ))⁻¹ *
          ∑ i : Fin n, if (i : ℕ) < p.2 then e (p.1 i) else 0|} ≤
        ((Sord ×ˢ Finset.Icc k_min n).card : ℝ) * B :=
      (Finset.sum_le_sum fun p hp ↦ hB p.1 p.2 (Finset.mem_product.mp hp).2).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    refine hsum_le.trans ?_; rw [Finset.card_product, Nat.cast_mul]
    have hprod_le : (Sord.card : ℝ) * ((Finset.Icc k_min n).card : ℝ) ≤
        ((25 : ℝ) / (Module.finrank ℝ E : ℝ)) ^ Module.finrank ℝ E *
          (n : ℝ) ^ (2 * Module.finrank ℝ E + 1) :=
      (mul_le_mul hSord_card hI_card (Nat.cast_nonneg _) (by positivity)).trans_eq
        (by rw [pow_succ]; ring)
    exact mul_le_mul_of_nonneg_right hprod_le hB0
  have hint_slice : Integrable (fun x ↦ πμε.real (Prod.mk x ⁻¹' Ebad)) μX :=
    (integrable_const (1 : ℝ)).mono'
      (measurable_measure_prodMk_left hE_meas).ennreal_toReal.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  refine (measureReal_mono hsub_pre (measure_ne_top _ _)).trans ?_; rw [hmeas_eq]
  exact (integral_mono hint_slice (integrable_const _) hslice_le).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

/-- **Uniform $k$-NN Bernstein noise concentration**:
for a design `X` independent of an i.i.d. two-sided sub-gamma noise array `ε` with parameters
`(v, c)` on a `d`-dimensional real inner product space (`1 ≤ d`, `2 * d ≤ n`), any
sample-dependent neighborhood size `k : (Fin n → E) → E → ℕ`, `1 ≤ k_min ≤ n`, and `η ≥ 0`,
`P(|√k(X, z) * nnEstimator k(X) X ε z| ≥ η for some z with k_min ≤ k(X, z) ≤ n) ≤
  2 * (25 / d)^d * n^(2d + 1) * exp (-η^2 / (2 * (v + c / √k_min * η)))`. -/
theorem measureReal_exists_sqrt_mul_nnEstimator_sub_le
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {n k_min : ℕ}
    (hd : 1 ≤ Module.finrank ℝ E) (hn : 2 * Module.finrank ℝ E ≤ n)
    (hk_min1 : 1 ≤ k_min) (_hk_min_n : k_min ≤ n)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin n → E} {ε : Fin n → Ω → ℝ}
    (hX : Measurable X) (hε_meas : ∀ i, Measurable (ε i)) (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ i j, IdentDistrib (ε i) (ε j) P P) (hXε : IndepFun X (fun ω i ↦ ε i ω) P)
    {v c : ℝ≥0} (hsg : HasTwoSidedSubGammaMGF (ε ⟨0, by omega⟩) v c P)
    (k : (Fin n → E) → E → ℕ) {η : ℝ} (hη : 0 ≤ η) :
    P.real {ω | ∃ z : E, k_min ≤ k (X ω) z ∧ k (X ω) z ≤ n ∧
        η ≤ √(k (X ω) z : ℝ) * |nnEstimator (k (X ω)) (X ω) (fun i ↦ ε i ω) z|} ≤
      2 * ((25 : ℝ) / (Module.finrank ℝ E : ℝ)) ^ Module.finrank ℝ E *
        (n : ℝ) ^ (2 * Module.finrank ℝ E + 1) *
        Real.exp (-η ^ 2 / (2 * ((v : ℝ) + (c : ℝ) / √(k_min : ℝ) * η))) := by
  obtain ⟨hsg_sum, hbound⟩ := nnEstimator_sub_badSet_decomp hd hn hk_min1 hX hε_meas hε_indep
    hε_ident hXε hsg k η
  let B : ℝ := 2 * Real.exp (-η ^ 2 / (2 * ((v : ℝ) + (c : ℝ) / √(k_min : ℝ) * η)))
  exact (hbound B (fun σ ℓ hℓ ↦ ((hsg_sum σ ℓ hℓ).measureReal_abs_ge_le hη).trans_eq rfl)
    (by positivity)).trans_eq (by dsimp only [B]; ring)

/-- **Uniform $k$-NN logarithmic noise concentration**:
when `n ≥ max 3 (2 * d)`, `0 < ν` or `0 < α`, `τ > 0`, and
`A_{d, τ} = log 2 + max (log ((25 / d)^d)) 0 + 2 * d + 1 + τ`,
`C_τ = (√(2 * ν^2 * A_{d, τ}) + α * A_{d, τ})^2`, the probability that
`√k(X, z) * |nnEstimator k(X) X ε z| ≥ √(C_τ * log n)` for some `z` with
`⌈log n⌉ ≤ k(X, z) ≤ n` is at most `n^(-τ)`. -/
theorem measureReal_exists_sqrt_mul_nnEstimator_sub_log_le
    {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω] {n : ℕ}
    (hd : 1 ≤ Module.finrank ℝ E) (hn : max 3 (2 * Module.finrank ℝ E) ≤ n)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin n → E} {ε : Fin n → Ω → ℝ}
    (hX : Measurable X) (hε_meas : ∀ i, Measurable (ε i)) (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ i j, IdentDistrib (ε i) (ε j) P P) (hXε : IndepFun X (fun ω i ↦ ε i ω) P)
    {ν α τ : ℝ} (hν : 0 ≤ ν) (hα : 0 ≤ α) (hpos : 0 < ν ∨ 0 < α) (hτ : 0 < τ)
    (hsg : HasTwoSidedSubGammaMGF (ε ⟨0, by omega⟩) ⟨ν ^ 2, sq_nonneg ν⟩ ⟨α, hα⟩ P)
    (k : (Fin n → E) → E → ℕ) :
    let d := Module.finrank ℝ E
    let A : ℝ := Real.log 2 + max (Real.log (((25 : ℝ) / (d : ℝ)) ^ d)) 0 + 2 * (d : ℝ) + 1 + τ
    let Cτ : ℝ := (√(2 * ν ^ 2 * A) + α * A) ^ 2
    P.real {ω | ∃ z : E, Nat.ceil (Real.log n) ≤ k (X ω) z ∧ k (X ω) z ≤ n ∧
        √(Cτ * Real.log n) ≤ √(k (X ω) z : ℝ) * |nnEstimator (k (X ω)) (X ω) (fun i ↦ ε i ω) z|} ≤
      (n : ℝ) ^ (-τ) := by
  let d := Module.finrank ℝ E
  let A : ℝ := Real.log 2 + max (Real.log (((25 : ℝ) / (d : ℝ)) ^ d)) 0 + 2 * (d : ℝ) + 1 + τ
  let Cτ : ℝ := (√(2 * ν ^ 2 * A) + α * A) ^ 2
  have hn3 : 3 ≤ n := (le_max_left 3 (2 * d)).trans hn
  have hnd : 2 * d ≤ n := (le_max_right 3 (2 * d)).trans hn
  have hlog_ge : 1 ≤ Real.log (n : ℝ) := real_log_ge_one_of_three_le hn3
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hk_min1 : 1 ≤ Nat.ceil (Real.log (n : ℝ)) := Nat.one_le_ceil_iff.mpr hlog_pos
  obtain ⟨hsg_sum, hbound⟩ := nnEstimator_sub_badSet_decomp hd hnd hk_min1 hX hε_meas hε_indep
    hε_ident hXε hsg k (√(Cτ * Real.log (n : ℝ)))
  let v : ℝ≥0 := ⟨ν ^ 2, pow_nonneg hν 2⟩
  let c_eff : ℝ≥0 := ⟨α / √(Nat.ceil (Real.log (n : ℝ)) : ℝ), div_nonneg hα (Real.sqrt_nonneg _)⟩
  have hvc : 0 < v ∨ 0 < c_eff := hpos.elim
    (fun h ↦ Or.inl (NNReal.coe_pos.mp (by dsimp [v]; exact sq_pos_of_pos h)))
    (fun h ↦ Or.inr (NNReal.coe_pos.mp (by
      change 0 < α / √(Nat.ceil (Real.log (n : ℝ)) : ℝ)
      exact div_pos h (Real.sqrt_pos.mpr (by exact_mod_cast hk_min1)))))
  let s : ℝ := A * Real.log (n : ℝ); let B : ℝ := 2 * Real.exp (-s)
  have hB : ∀ (σ : Equiv.Perm (Fin n)) (ℓ : ℕ), ℓ ∈ Finset.Icc (Nat.ceil (Real.log n)) n →
      (Measure.pi fun _ : Fin n ↦ P.map (ε ⟨0, by omega⟩)).real
        {e : Fin n → ℝ | √(Cτ * Real.log (n : ℝ)) ≤
          |(√(ℓ : ℝ))⁻¹ * ∑ i : Fin n, if (i : ℕ) < ℓ then e (σ i) else 0|} ≤ B :=
    fun σ ℓ hℓ ↦ by
      have hq := (hsg_sum σ ℓ hℓ).measureReal_abs_ge_quantile_le hvc (by positivity : 0 ≤ s)
      have hquant_le : √(2 * (v : ℝ) * s) + (c_eff : ℝ) * s ≤ √(Cτ * Real.log (n : ℝ)) := by
        have hC_eq : √(Cτ * Real.log (n : ℝ)) =
            (√(2 * ν ^ 2 * A) + α * A) * √(Real.log (n : ℝ)) := by
          dsimp only [Cτ]; rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        have hv_eq : √(2 * (v : ℝ) * s) = √(2 * ν ^ 2 * A) * √(Real.log (n : ℝ)) := by
          change √(2 * ν ^ 2 * (A * Real.log (n : ℝ))) = _
          rw [← mul_assoc, Real.sqrt_mul (by positivity)]
        have hc_le : (c_eff : ℝ) * s ≤ (α * A) * √(Real.log (n : ℝ)) := by
          have hsqrt_pos : 0 < √(Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
          change (α / √(Nat.ceil (Real.log (n : ℝ)) : ℝ)) * (A * Real.log (n : ℝ)) ≤ _
          calc (α / √(Nat.ceil (Real.log (n : ℝ)) : ℝ)) * (A * Real.log (n : ℝ))
              ≤ (α / √(Real.log (n : ℝ))) * (A * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left hα hsqrt_pos (Real.sqrt_le_sqrt (Nat.le_ceil _)))
                (by positivity)
            _ = (α * A) * (Real.log (n : ℝ) / √(Real.log (n : ℝ))) := by ring
            _ = (α * A) * √(Real.log (n : ℝ)) := by
                congr 1; rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hlog_pos.le]
        linarith
      exact (measureReal_mono (fun e he ↦ hquant_le.trans he) (measure_ne_top _ _)).trans hq
  refine (hbound B hB (by positivity)).trans ?_
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpos_base : 0 < ((25 : ℝ) / (d : ℝ)) ^ d :=
    pow_pos (div_pos (by norm_num) (by exact_mod_cast hd)) _
  have hpref_pos : 0 < ((25 : ℝ) / (d : ℝ)) ^ d * (n : ℝ) ^ (2 * d + 1) * 2 := by positivity
  have hlog_pref : Real.log (((25 : ℝ) / (d : ℝ)) ^ d * (n : ℝ) ^ (2 * d + 1) * 2) ≤
      (Real.log 2 + max (Real.log (((25 : ℝ) / (d : ℝ)) ^ d)) 0 + 2 * (d : ℝ) + 1) *
        Real.log (n : ℝ) := by
    rw [Real.log_mul (mul_pos hpos_base (pow_pos hn_pos _)).ne' two_ne_zero,
      Real.log_mul hpos_base.ne' (pow_pos hn_pos _).ne',
      show Real.log ((n : ℝ) ^ (2 * d + 1)) = (2 * (d : ℝ) + 1) * Real.log (n : ℝ) from by
        rw [Real.log_pow]; push_cast; ring]
    linarith [le_mul_of_one_le_right (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le hlog_ge,
      (le_max_left (Real.log (((25 : ℝ) / (d : ℝ)) ^ d)) 0).trans
        (le_mul_of_one_le_right (le_max_right _ 0) hlog_ge)]
  calc ((25 : ℝ) / (d : ℝ)) ^ d * (n : ℝ) ^ (2 * d + 1) * B
      = (((25 : ℝ) / (d : ℝ)) ^ d * (n : ℝ) ^ (2 * d + 1) * 2) * Real.exp (-s) := by
        dsimp only [B]; ring
    _ ≤ Real.exp ((Real.log 2 + max (Real.log (((25 : ℝ) / (d : ℝ)) ^ d)) 0 + 2 * (d : ℝ) + 1) *
          Real.log (n : ℝ)) * Real.exp (-(A * Real.log (n : ℝ))) := by
        have hexp := Real.exp_le_exp.mpr hlog_pref; rw [Real.exp_log hpref_pos] at hexp; gcongr
    _ = Real.exp (-τ * Real.log (n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [A]; ring
    _ = (n : ℝ) ^ (-τ) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]

end SubExponentialNNConcentration

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness for `quantileBallRadius` and `measureReal_closedBall_quantileBallRadius_eq`
on `EuclideanSpace ℝ (Fin 1)` via the pushed-forward standard Laplace law:
`P₁ = (laplaceMeasure 0 1).map (fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t))` satisfies
`P₁ ≪ volume`, `quantileBallRadius P₁ (1 / 2) 0 = ENNReal.ofReal (Real.log 2)`, and
`P₁.real (Metric.closedBall 0 (quantileBallRadius P₁ (1 / 2) 0).toReal) = 1 / 2`. -/
theorem exists_witness_quantileBallRadius_laplace :
    let ψ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ t
    let P₁ : Measure (EuclideanSpace ℝ (Fin 1)) := (TauCeti.Probability.laplaceMeasure 0 1).map ψ
    IsProbabilityMeasure P₁ ∧ P₁ ≪ volume ∧
      quantileBallRadius P₁ (1 / 2) 0 = ENNReal.ofReal (Real.log 2) ∧
      0 < quantileBallRadius P₁ (1 / 2) 0 ∧ quantileBallRadius P₁ (1 / 2) 0 < ⊤ ∧
      P₁.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1))
        (quantileBallRadius P₁ (1 / 2) 0).toReal) = 1 / 2 := by
  intro ψ P₁
  have hψ_meas : Measurable ψ := ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ ↦ continuous_id)).measurable
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have hP₁_prob : IsProbabilityMeasure P₁ := inferInstance
  have hmp_vol : MeasurePreserving ψ volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp ((volume_preserving_funUnique (Fin 1) ℝ).symm _)
  have hlap_ac : TauCeti.Probability.laplaceMeasure 0 1 ≪ volume := by
    rw [TauCeti.Probability.laplaceMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _
  have hP₁_ac : P₁ ≪ volume := by rw [← hmp_vol.map_eq]; exact hlap_ac.map hψ_meas
  have hball_mass : ∀ {r : ℝ}, 0 ≤ r →
      P₁.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r) = 1 - Real.exp (-r) :=
    fun {r} hr ↦ by
      have hpre : ψ ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r = Set.Icc (-r) r := by
        ext t; simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, Set.mem_Icc,
          EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
          Real.sqrt_sq_eq_abs, ψ, abs_le]
      rw [measureReal_def, Measure.map_apply hψ_meas Metric.isClosed_closedBall.measurableSet,
        hpre, ← measureReal_def]
      have hcompl : (Set.Icc (-r) r)ᶜ = Set.Iio (-r) ∪ Set.Ioi r := by
        ext t; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio,
          Set.mem_Ioi, not_and, not_le]
        by_cases h1 : -r ≤ t <;> by_cases h2 : t ≤ r <;> simp_all
      have hdisj : Disjoint (Set.Iio (-r)) (Set.Ioi r) := Set.disjoint_left.mpr fun t h1 h2 ↦ by
        simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2; linarith
      have hadd_compl := measureReal_add_measureReal_compl
        (μ := TauCeti.Probability.laplaceMeasure 0 1) (measurableSet_Icc (a := -r) (b := r))
      rw [probReal_univ, hcompl, measureReal_union hdisj measurableSet_Ioi] at hadd_compl
      have hIoi : (TauCeti.Probability.laplaceMeasure 0 1).real (Set.Ioi r) = Real.exp (-r) / 2 :=
        by simpa using TauCeti.Probability.measureReal_Ioi_laplaceMeasure zero_lt_one (μ := 0) hr
      have hIio : (TauCeti.Probability.laplaceMeasure 0 1).real (Set.Iio (-r)) =
          Real.exp (-r) / 2 := by
        have hsingle : (TauCeti.Probability.laplaceMeasure 0 1).real ({-r} : Set ℝ) = 0 := by
          rw [measureReal_def, hlap_ac Real.volume_singleton, ENNReal.toReal_zero]
        have hdisj' : Disjoint (Set.Iio (-r)) ({-r} : Set ℝ) :=
          Set.disjoint_left.mpr fun t h1 h2 ↦ by
            simp only [Set.mem_Iio, Set.mem_singleton_iff] at h1 h2; linarith
        have h1 := measureReal_union (μ := TauCeti.Probability.laplaceMeasure 0 1) hdisj'
          (measurableSet_singleton (-r))
        rw [← (by ext t; simp [le_iff_lt_or_eq] : Set.Iic (-r) = Set.Iio (-r) ∪ {-r}),
          hsingle, add_zero] at h1
        rw [← h1]; simpa using TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le
          (b := 1) (μ := 0) zero_lt_one (x := -r) (by linarith)
      linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq_eq : quantileBallRadius P₁ (1 / 2) 0 = ENNReal.ofReal (Real.log 2) := by
    refine le_antisymm (iInf₂_le (Real.log 2) ⟨hlog2_pos, by
        rw [hball_mass hlog2_pos.le, Real.exp_neg, Real.exp_log two_pos]; norm_num⟩)
      (le_iInf₂ fun r hr ↦ ENNReal.ofReal_le_ofReal ?_)
    change 0 < r ∧ 1 / 2 ≤ P₁.real (Metric.closedBall 0 r) at hr; rw [hball_mass hr.1.le] at hr
    have hexp : Real.exp (-r) ≤ (2 : ℝ)⁻¹ := by linarith
    rw [Real.exp_neg] at hexp
    exact (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mpr
      ((inv_le_inv₀ (Real.exp_pos r) two_pos).mp hexp)
  exact ⟨hP₁_prob, hP₁_ac, hq_eq, hq_eq ▸ ENNReal.ofReal_pos.mpr hlog2_pos,
    hq_eq ▸ ENNReal.ofReal_lt_top,
    measureReal_closedBall_quantileBallRadius_eq le_rfl P₁ hP₁_ac (by norm_num) (by norm_num) 0⟩

/-- Non-vacuity witness combining `hasTwoSidedSubGammaMGF_of_mgf_le_exp_sq`,
`not_hasSubgaussianMGF_sub_laplaceMeasure`, and `measureReal_exists_sqrt_mul_nnEstimator_sub_log_le`
on genuine sub-exponential (non-sub-Gaussian) Laplace noise and continuous
`EuclideanSpace ℝ (Fin 1)` design for `n = 3` and `k _ _ = 2`. -/
theorem exists_witness_subExponential_nnConcentration :
    HasTwoSidedSubGammaMGF (id : ℝ → ℝ) ⟨2 ^ 2, by norm_num⟩ ⟨2, by norm_num⟩
      (TauCeti.Probability.laplaceMeasure 0 1) ∧
    (∀ σ : ℝ≥0, ¬ HasSubgaussianMGF (id : ℝ → ℝ) σ (TauCeti.Probability.laplaceMeasure 0 1)) ∧
    let ψ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ t
    let P₁ : Measure (EuclideanSpace ℝ (Fin 1)) := (TauCeti.Probability.laplaceMeasure 0 1).map ψ
    let Ω := (Fin 3 → EuclideanSpace ℝ (Fin 1)) × (Fin 3 → ℝ)
    let P : Measure Ω :=
      (Measure.pi fun _ : Fin 3 ↦ P₁).prod
        (Measure.pi fun _ : Fin 3 ↦ TauCeti.Probability.laplaceMeasure 0 1)
    let X : Ω → Fin 3 → EuclideanSpace ℝ (Fin 1) := Prod.fst
    let ε : Fin 3 → Ω → ℝ := fun i ω ↦ ω.2 i
    let k : (Fin 3 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) → ℕ := fun _ _ ↦ 2
    let A : ℝ := Real.log 2 + max (Real.log (((25 : ℝ) / 1) ^ 1)) 0 + 2 * 1 + 1 + 1
    let C₁ : ℝ := (√(2 * 2 ^ 2 * A) + 2 * A) ^ 2
    P.real {ω | ∃ z : EuclideanSpace ℝ (Fin 1),
        Nat.ceil (Real.log 3) ≤ k (X ω) z ∧ k (X ω) z ≤ 3 ∧
        √(C₁ * Real.log 3) ≤ √(k (X ω) z : ℝ) * |nnEstimator (k (X ω)) (X ω) (fun i ↦ ε i ω) z|} ≤
      (3 : ℝ) ^ (-1 : ℝ) := by
  have : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have hsg_lap : HasTwoSidedSubGammaMGF (id : ℝ → ℝ) ⟨2 ^ 2, by norm_num⟩ ⟨2, by norm_num⟩
      (TauCeti.Probability.laplaceMeasure 0 1) := by
    refine hasTwoSidedSubGammaMGF_of_mgf_le_exp_sq (ν := 2) (α := 2) (by norm_num) (by norm_num)
      fun t ht ↦ ?_
    have ht_oo : t ∈ Set.Ioo (-(1 : ℝ)⁻¹) (1 : ℝ)⁻¹ := by
      rw [Set.mem_Ioo, inv_one, ← abs_lt]; exact ht.trans_lt (by norm_num)
    refine ⟨(TauCeti.Probability.integrable_exp_mul_laplaceMeasure_iff zero_lt_one 0 t).mpr ht_oo,
      ?_⟩
    rw [TauCeti.Probability.mgf_id_laplaceMeasure 0 ht_oo, zero_mul, Real.exp_zero, one_pow,
      one_mul]
    have ht2 : t ^ 2 ≤ 1 / 4 := by
      have h1 : |t| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) (by simpa using ht) 2
      rw [sq_abs] at h1; linarith
    calc 1 / (1 - t ^ 2) ≤ 2 * t ^ 2 + 1 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg t]
      _ ≤ Real.exp (2 * t ^ 2) := Real.add_one_le_exp _
      _ = Real.exp (2 ^ 2 * t ^ 2 / 2) := by congr 1; ring
  have hnot_subG : ∀ σ : ℝ≥0,
      ¬ HasSubgaussianMGF (id : ℝ → ℝ) σ (TauCeti.Probability.laplaceMeasure 0 1) := fun σ ↦ by
    rw [show (id : ℝ → ℝ) = fun x ↦ x - 0 from funext fun x ↦ (sub_zero x).symm]
    exact not_hasSubgaussianMGF_sub_laplaceMeasure 0 (b := 1) zero_lt_one σ
  refine ⟨hsg_lap, hnot_subG, ?_⟩
  intro ψ P₁ Ω P X ε k A C₁
  have hX_meas : Measurable X := measurable_fst
  have hε_meas : ∀ i : Fin 3, Measurable (ε i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_snd
  have hlaw : ∀ m : Fin 3, P.map (ε m) = TauCeti.Probability.laplaceMeasure 0 1 := fun m ↦
    ((measurePreserving_eval (fun _ : Fin 3 ↦ TauCeti.Probability.laplaceMeasure 0 1) m).comp
      measurePreserving_snd).map_eq
  have hε_indep : iIndepFun ε P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hε_meas i).aemeasurable]
    change P.map Prod.snd = Measure.pi fun i : Fin 3 ↦ P.map (ε i)
    rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact congrArg Measure.pi (funext fun i ↦ (hlaw i).symm)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hconc := measureReal_exists_sqrt_mul_nnEstimator_sub_log_le
    (E := EuclideanSpace ℝ (Fin 1)) (n := 3) (by rw [hfin]) (by rw [hfin]; decide)
    hX_meas hε_meas hε_indep
    (fun i j ↦ ⟨(hε_meas i).aemeasurable, (hε_meas j).aemeasurable, (hlaw i).trans (hlaw j).symm⟩)
    (indepFun_prod measurable_id measurable_id) (ν := 2) (α := 2) (τ := 1)
    (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num)
    ((HasTwoSidedSubGammaMGF.id_map_iff (hε_meas ⟨0, by decide⟩).aemeasurable).mp
      ((hlaw ⟨0, by decide⟩) ▸ hsg_lap)) k
  dsimp only [C₁]; dsimp only at hconc; rw [hfin] at hconc
  simpa only [Nat.cast_one, Nat.cast_ofNat] using hconc

end NonVacuityWitnesses

end ProbabilityTheory
