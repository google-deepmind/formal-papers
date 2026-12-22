module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.Renyi.Hellinger
public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.Probability.HypoellipticDiffusion.GaussianSteinFisher
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Duality
public import TauCeti.MeasureTheory.Integral.Entropy.Finite.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Finite.Comparison
public import TauCeti.MeasureTheory.Integral.Entropy.Finite.Perturbation
public import TauCeti.MeasureTheory.Integral.Entropy.Han
public import TauCeti.MeasureTheory.Integral.Entropy.Pi
public import TauCeti.MeasureTheory.Integral.Entropy.Product
public import TauCeti.MeasureTheory.Integral.Entropy.RelativeEntropy

/-!
# Cross-Stack Hellinger, KL Divergence, and Entropy Conversion Bridges

This module provides exact algebraic and measure-theoretic interoperability identities bridging
the multiple Hellinger, Kullback--Leibler, Csiszár $f$-divergence, and entropy formalizations
across `Mathlib`, `TauCeti`, and `PaperLib`:

1. **Factor-of-2 Hellinger & Bhattacharyya affinity bridges**: relates unnormalized squared
   Hellinger distance `InformationTheory.hellingerSq` (range `[0, 2]`), half-normalized real
   squared Hellinger distance `InformationTheory.sqHellingerDist` (range `[0, 1]`),
   half-normalized `ℝ≥0∞`-valued `InformationTheory.ehellingerSq` (range `[0, 1]`), and the
   Bhattacharyya affinity integrals `InformationTheory.hellingerAffinity` and
   `InformationTheory.ehellingerAffinity`.
2. **Csiszár $f$-divergence specializations**: aligns `InformationTheory.fDiv` at the
   half-normalized Hellinger generator $t \mapsto (\sqrt{t} - 1)^2 / 2$, the unnormalized
   Hellinger generator $t \mapsto (\sqrt{t} - 1)^2$, and the total-variation generator
   $t \mapsto |t - 1| / 2$ with `ehellingerSq`, `sqHellingerDist`, and `etvDist`.
3. **Discrete KL, measure KL, `ProbabilityTheory.relativeEntropy`, and `Measure.entropy` bridges**:
   relates `InformationTheory.discreteKLDiv` on finite spaces, Mathlib's `InformationTheory.klDiv`,
   `ProbabilityTheory.relativeEntropy`, `TauCeti`'s `MeasureTheory.Measure.entropy`, and
   `InformationTheory.pmfShannonEntropyReal`.

## Main results

- `InformationTheory.DivergenceInterop.hellingerSq_eq_two_mul_ehellingerSq`:
  `hellingerSq μ ν = 2 * (ehellingerSq μ ν).toReal` for finite measures.
- `InformationTheory.DivergenceInterop.sqHellingerDist_eq_half_hellingerSq`:
  `sqHellingerDist P Q = (1 / 2) * hellingerSq P Q`.
- `InformationTheory.DivergenceInterop.bhattacharyyaCoeff_eq_one_sub_ehellingerSq`:
  `hellingerAffinity μ ν = 1 - (ehellingerSq μ ν).toReal` for probability measures.
- `InformationTheory.DivergenceInterop.discreteKLDiv_eq_klDiv`:
  `ENNReal.ofReal (discreteKLDiv (fun x ↦ μ.real {x}) (fun x ↦ ν.real {x})) = klDiv μ ν`
  for absolutely continuous probability measures on a finite measurable singleton space.
- `InformationTheory.DivergenceInterop.relativeEntropy_eq_measureEntropy_bridge`:
  `ProbabilityTheory.relativeEntropy ν f = ν.entropy f` whenever `∫ x, f x ∂ν = 1`.
- `InformationTheory.DivergenceInterop.exists_bool_hellinger_kl_bridge_witness`:
  non-degenerate witness on `Bool` where all bridged divergences are strictly positive and finite.

## References

* Ananth Balashankar, Ziteng Sun, Jonathan Berant, Jacob Eisenstein, Michael Collins, et al.,
  *InfAlign: Inference-aware language model alignment*, arXiv:2412.19792 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory Set

namespace InformationTheory.DivergenceInterop

/-! ### Factor-of-2 Hellinger and Bhattacharyya Affinity Bridges -/

/-- The half-normalized real squared Hellinger distance `sqHellingerDist` (range `[0, 1]`) equals
one half of the unnormalized squared Hellinger distance `hellingerSq` (range `[0, 2]`). -/
theorem sqHellingerDist_eq_half_hellingerSq {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) :
    sqHellingerDist P Q = (1 / 2) * hellingerSq P Q := by
  rw [sqHellingerDist_def, hellingerSq_def]

/-- The unnormalized squared Hellinger distance `hellingerSq` equals twice `sqHellingerDist`. -/
theorem hellingerSq_eq_two_mul_sqHellingerDist {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) :
    hellingerSq P Q = 2 * sqHellingerDist P Q := by
  rw [sqHellingerDist_eq_half_hellingerSq]
  ring

/-- For finite measures, the extended half-normalized squared Hellinger distance `ehellingerSq`
is finite. -/
theorem ehellingerSq_ne_top {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ehellingerSq μ ν ≠ ∞ := by
  intro htop
  have h := two_mul_ehellingerSq_eq_ofReal_hellingerSq (μ := μ) (ν := ν)
  rw [htop, ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)] at h
  exact ENNReal.top_ne_ofReal h

/-- For finite measures, `ehellingerSq μ ν < ∞`. -/
theorem ehellingerSq_lt_top {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ehellingerSq μ ν < ∞ :=
  lt_top_iff_ne_top.mpr (ehellingerSq_ne_top μ ν)

/-- Exact factor-of-2 bridge between unnormalized `hellingerSq` and extended half-normalized
`ehellingerSq` on finite measures: `hellingerSq μ ν = 2 * (ehellingerSq μ ν).toReal`. -/
theorem hellingerSq_eq_two_mul_ehellingerSq {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerSq μ ν = 2 * (ehellingerSq μ ν).toReal := by
  have h := congrArg ENNReal.toReal
    (two_mul_ehellingerSq_eq_ofReal_hellingerSq (μ := μ) (ν := ν))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (hellingerSq_nonneg μ ν)] at h
  exact h.symm

/-- Real-valued half-normalized `ehellingerSq` equals one half of `hellingerSq`. -/
theorem toReal_ehellingerSq_eq_half_hellingerSq {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (ehellingerSq μ ν).toReal = (1 / 2) * hellingerSq μ ν := by
  rw [hellingerSq_eq_two_mul_ehellingerSq μ ν]
  ring

/-- On finite measures, `ENNReal.ofReal (sqHellingerDist P Q) = ehellingerSq P Q`. -/
theorem ofReal_sqHellingerDist_eq_ehellingerSq {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ENNReal.ofReal (sqHellingerDist P Q) = ehellingerSq P Q := by
  have h2 := two_mul_ehellingerSq_eq_ofReal_hellingerSq (μ := P) (ν := Q)
  rw [hellingerSq_eq_two_mul_sqHellingerDist, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat] at h2
  have hcancel : (2 : ℝ≥0∞)⁻¹ * (2 * ehellingerSq P Q) =
      (2 : ℝ≥0∞)⁻¹ * (2 * ENNReal.ofReal (sqHellingerDist P Q)) := congrArg (2⁻¹ * ·) h2
  rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
    one_mul, one_mul] at hcancel
  exact hcancel.symm

/-- On finite measures, `sqHellingerDist P Q = (ehellingerSq P Q).toReal`. -/
theorem sqHellingerDist_eq_toReal_ehellingerSq {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    sqHellingerDist P Q = (ehellingerSq P Q).toReal := by
  rw [← ofReal_sqHellingerDist_eq_ehellingerSq P Q,
    ENNReal.toReal_ofReal (sqHellingerDist_nonneg P Q)]

/-- For probability measures, `ehellingerSq μ ν ≤ 1`. -/
theorem ehellingerSq_le_one {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ehellingerSq μ ν ≤ 1 := by
  rw [← ofReal_sqHellingerDist_eq_ehellingerSq]
  exact ENNReal.ofReal_le_one.mpr (sqHellingerDist_le_one μ ν)

/-- On finite measures, `(ehellingerAffinity μ ν).toReal = hellingerAffinity μ ν`. -/
theorem toReal_ehellingerAffinity_eq_hellingerAffinity {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (ehellingerAffinity μ ν).toReal = hellingerAffinity μ ν := by
  rw [ehellingerAffinity_eq_ofReal_hellingerAffinity,
    ENNReal.toReal_ofReal (hellingerAffinity_nonneg μ ν)]

/-- For probability measures, the Bhattacharyya affinity integral satisfies
`hellingerAffinity μ ν = 1 - (ehellingerSq μ ν).toReal`. -/
theorem bhattacharyyaCoeff_eq_one_sub_ehellingerSq {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hellingerAffinity μ ν = 1 - (ehellingerSq μ ν).toReal := by
  have hsum := congrArg ENNReal.toReal
    (ehellingerSq_add_ehellingerAffinity (μ := μ) (ν := ν))
  have hne : ehellingerAffinity μ ν ≠ ∞ := by
    rw [ehellingerAffinity_eq_ofReal_hellingerAffinity]
    exact ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_add (ehellingerSq_ne_top μ ν) hne, ENNReal.toReal_one,
    toReal_ehellingerAffinity_eq_hellingerAffinity] at hsum
  linarith

/-- In `ℝ≥0∞`, `ehellingerAffinity μ ν = 1 - ehellingerSq μ ν` for probability measures. -/
theorem ehellingerAffinity_eq_one_sub_ehellingerSq {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ehellingerAffinity μ ν = 1 - ehellingerSq μ ν := by
  have hsum : ehellingerAffinity μ ν + ehellingerSq μ ν = 1 := by
    rw [add_comm]
    exact ehellingerSq_add_ehellingerAffinity
  exact ENNReal.eq_sub_of_add_eq (ehellingerSq_ne_top μ ν) hsum

/-- For probability measures, `hellingerAffinity μ ν = 1 - sqHellingerDist μ ν`. -/
theorem hellingerAffinity_eq_one_sub_sqHellingerDist {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hellingerAffinity μ ν = 1 - sqHellingerDist μ ν := by
  rw [bhattacharyyaCoeff_eq_one_sub_ehellingerSq, sqHellingerDist_eq_toReal_ehellingerSq]

/-- For probability measures, `hellingerAffinity μ ν = 1 - (1 / 2) * hellingerSq μ ν`. -/
theorem hellingerAffinity_eq_one_sub_half_hellingerSq {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hellingerAffinity μ ν = 1 - (1 / 2) * hellingerSq μ ν := by
  rw [hellingerAffinity_eq_one_sub_sqHellingerDist, sqHellingerDist_eq_half_hellingerSq]

/-- For probability measures, `sqHellingerDist μ ν + hellingerAffinity μ ν = 1`. -/
theorem sqHellingerDist_add_hellingerAffinity {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sqHellingerDist μ ν + hellingerAffinity μ ν = 1 := by
  rw [hellingerAffinity_eq_one_sub_sqHellingerDist]
  ring

/-! ### Csiszár $f$-Divergence Specializations -/

/-- The Csiszár $f$-divergence with generator $t \mapsto (\sqrt{t} - 1)^2$ equals
`2 * ehellingerSq μ ν` for absolutely continuous probability measures. -/
theorem fDiv_sqrt_sub_one_sq_eq_two_mul_ehellingerSq {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    fDiv (fun t : ℝ ↦ (√t - 1) ^ 2) μ ν = 2 * ehellingerSq μ ν := by
  rw [fDiv_sqrt_sub_one_sq hμν, two_mul_ehellingerSq_eq_ofReal_hellingerSq]

private lemma convexOn_half_sqrt_sub_one_sq :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (√t - 1) ^ 2 / 2) := by
  have hsqrt : ConcaveOn ℝ (Set.Ici (0 : ℝ)) Real.sqrt := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hnn : 0 ≤ a * √x + b * √y := by positivity
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    have hsqx : √x ^ 2 = x := Real.sq_sqrt hx
    have hsqy : √y ^ 2 = y := Real.sq_sqrt hy
    have hdiff : a * x + b * y - (a * √x + b * √y) ^ 2 = a * b * (√x - √y) ^ 2 := by
      have : a * x + b * y = (a + b) * (a * √x ^ 2 + b * √y ^ 2) := by rw [hab, one_mul, hsqx, hsqy]
      rw [this]
      ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (√x - √y))]
  have hneg : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ -Real.sqrt t) :=
    (hsqrt.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).neg
  have hlin : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (1 / 2 : ℝ) * t + (1 / 2 : ℝ)) :=
    (convexOn_id (convex_Ioi 0)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.add
      (convexOn_const (1 / 2 : ℝ) (convex_Ioi 0))
  have hsum := hlin.add hneg
  refine hsum.congr (fun t ht ↦ ?_)
  simp only [Pi.add_apply]
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
  nlinarith

/-- The Csiszár $f$-divergence with half-normalized Hellinger generator
$t \mapsto (\sqrt{t} - 1)^2 / 2$ equals `ehellingerSq μ ν` for absolutely continuous
probability measures. -/
theorem fDiv_half_sqrt_sub_one_sq_eq_ehellingerSq {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    fDiv (fun t : ℝ ↦ (√t - 1) ^ 2 / 2) μ ν = ehellingerSq μ ν := by
  have hf1 : ((√(1 : ℝ) - 1) ^ 2 / 2) = 0 := by norm_num
  have hnn : ∀ t > (0 : ℝ), 0 ≤ (√t - 1) ^ 2 / 2 := fun t _ ↦ by positivity
  have hcont0 : Tendsto (fun t : ℝ ↦ (√t - 1) ^ 2 / 2) (𝓝[>] 0)
      (𝓝 ((√(0 : ℝ) - 1) ^ 2 / 2)) := by
    have hc : Continuous (fun t : ℝ ↦ (√t - 1) ^ 2 / 2) := by fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [fDiv_eq_lintegral_of_nonneg convexOn_half_sqrt_sub_one_sq hf1 hnn hcont0 hμν]
  have h2 : fDiv (fun t : ℝ ↦ (√t - 1) ^ 2) μ ν =
      ∫⁻ x, ENNReal.ofReal ((√((μ.rnDeriv ν x).toReal) - 1) ^ 2) ∂ν := by
    have hconv2 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (√t - 1) ^ 2) := by
      have h := convexOn_half_sqrt_sub_one_sq.smul (by norm_num : (0 : ℝ) ≤ 2)
      exact h.congr (fun t _ ↦ by simp only [smul_eq_mul]; ring)
    have hc2 : Continuous (fun t : ℝ ↦ (√t - 1) ^ 2) := by fun_prop
    exact fDiv_eq_lintegral_of_nonneg hconv2 (by norm_num) (fun t _ ↦ sq_nonneg _)
      (hc2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hμν
  have hdiv : ∫⁻ x, ENNReal.ofReal ((√((μ.rnDeriv ν x).toReal) - 1) ^ 2 / 2) ∂ν =
      (2 : ℝ≥0∞)⁻¹ * ∫⁻ x, ENNReal.ofReal ((√((μ.rnDeriv ν x).toReal) - 1) ^ 2) ∂ν := by
    rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ∞)]
    refine lintegral_congr (fun x ↦ ?_)
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    congr 1
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  rw [hdiv, ← h2, fDiv_sqrt_sub_one_sq_eq_two_mul_ehellingerSq hμν, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- The Csiszár $f$-divergence with generator $t \mapsto (\sqrt{t} - 1)^2 / 2$ equals
`ENNReal.ofReal (sqHellingerDist μ ν)` for absolutely continuous probability measures. -/
theorem fDiv_half_sqrt_sub_one_sq_eq_ofReal_sqHellingerDist {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    fDiv (fun t : ℝ ↦ (√t - 1) ^ 2 / 2) μ ν = ENNReal.ofReal (sqHellingerDist μ ν) := by
  rw [fDiv_half_sqrt_sub_one_sq_eq_ehellingerSq hμν, ofReal_sqHellingerDist_eq_ehellingerSq]

/-- The Csiszár $f$-divergence with total-variation generator $t \mapsto |t - 1| / 2$ equals
`etvDist μ ν / 2` for absolutely continuous probability measures. -/
theorem fDiv_abs_sub_one_div_two_eq_half_etvDist {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    fDiv (fun t : ℝ ↦ |t - 1| / 2) μ ν = etvDist μ ν / 2 := by
  rw [fDiv_abs_sub_one_div_two hμν, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_ofNat, ofReal_tvDist]

/-! ### Discrete KL, Measure KL, `ProbabilityTheory.relativeEntropy`, and `Measure.entropy` -/

private lemma rnDeriv_singleton_toReal {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    {x : X} (hνx : ν {x} ≠ 0) :
    (μ.rnDeriv ν x).toReal = μ.real {x} / ν.real {x} := by
  have hset := Measure.setLIntegral_rnDeriv hμν {x}
  rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul] at hset
  have hνtop : ν {x} ≠ ∞ := measure_ne_top ν {x}
  have hμtop : μ {x} ≠ ∞ := measure_ne_top μ {x}
  have htop : μ.rnDeriv ν x ≠ ∞ := by
    intro hinf
    rw [hinf, ENNReal.mul_top hνx] at hset
    exact hμtop hset.symm
  have hreal := congrArg ENNReal.toReal hset
  rw [ENNReal.toReal_mul, mul_comm] at hreal
  have hνpos : 0 < ν.real {x} := ENNReal.toReal_pos hνx hνtop
  rw [eq_div_iff (ne_of_gt hνpos)]
  exact hreal

/-- Exact bridge between `discreteKLDiv` and Mathlib's `klDiv` on a finite measurable singleton
space for absolutely continuous probability measures. -/
theorem discreteKLDiv_eq_klDiv {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    ENNReal.ofReal (discreteKLDiv (fun x ↦ μ.real {x}) (fun x ↦ ν.real {x})) = klDiv μ ν := by
  have hint : Integrable (llr μ ν) μ := Integrable.of_finite
  rw [klDiv_eq_integral_klFun]
  simp only [hμν, hint, and_self, ↓reduceIte]
  congr 1
  rw [discreteKLDiv_eq_sum, integral_fintype Integrable.of_finite]
  have hsum_μ : ∑ x : X, μ.real {x} = 1 := by
    have h1 := sum_measureReal_singleton (μ := μ) (s := Finset.univ)
    simpa [Measure.real] using h1
  have hsum_ν : ∑ x : X, ν.real {x} = 1 := by
    have h1 := sum_measureReal_singleton (μ := ν) (s := Finset.univ)
    simpa [Measure.real] using h1
  have hterm : ∀ x : X,
      ν.real {x} • klFun (μ.rnDeriv ν x).toReal =
        μ.real {x} * Real.log (μ.real {x} / ν.real {x}) + ν.real {x} - μ.real {x} := by
    intro x
    rw [smul_eq_mul]
    by_cases hνx : ν {x} = 0
    · have hμx : μ {x} = 0 := hμν hνx
      simp [Measure.real, hνx, hμx]
    · have hνpos : 0 < ν.real {x} := ENNReal.toReal_pos hνx (measure_ne_top ν {x})
      have hνne : ν.real {x} ≠ 0 := ne_of_gt hνpos
      rw [rnDeriv_singleton_toReal hμν hνx, klFun_apply]
      field_simp [hνne]
  calc
    ∑ x : X, μ.real {x} * Real.log (μ.real {x} / ν.real {x})
        = (∑ x : X, μ.real {x} * Real.log (μ.real {x} / ν.real {x})) +
            (∑ x : X, ν.real {x}) - (∑ x : X, μ.real {x}) := by
          rw [hsum_μ, hsum_ν]; ring
    _ = ∑ x : X, (μ.real {x} * Real.log (μ.real {x} / ν.real {x}) +
          ν.real {x} - μ.real {x}) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = ∑ x : X, ν.real {x} • klFun (μ.rnDeriv ν x).toReal :=
          Finset.sum_congr rfl (fun x _ ↦ (hterm x).symm)

/-- Real-valued bridge between `discreteKLDiv` and `(klDiv μ ν).toReal` on a finite space. -/
theorem discreteKLDiv_eq_toReal_klDiv {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    discreteKLDiv (fun x ↦ μ.real {x}) (fun x ↦ ν.real {x}) = (klDiv μ ν).toReal := by
  have h := congrArg ENNReal.toReal (discreteKLDiv_eq_klDiv hμν)
  have hnn : 0 ≤ discreteKLDiv (fun x ↦ μ.real {x}) (fun x ↦ ν.real {x}) := by
    refine discreteKLDiv_nonneg (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg) ?_ ?_ ?_
    · have h1 := sum_measureReal_singleton (μ := μ) (s := Finset.univ)
      simpa [Measure.real] using h1
    · have h1 := sum_measureReal_singleton (μ := ν) (s := Finset.univ)
      simpa [Measure.real] using h1
    · intro x hq
      have hνx : ν {x} = 0 := by
        have htop : ν {x} ≠ ∞ := measure_ne_top ν {x}
        exact (ENNReal.toReal_eq_zero_iff (ν {x})).mp hq |>.resolve_right htop
      have hμx : μ {x} = 0 := hμν hνx
      simp [Measure.real, hμx]
  rwa [ENNReal.toReal_ofReal hnn] at h

/-- Bridge between `discreteKLDiv` on PMFs and `klDiv` on their induced measures. -/
theorem discreteKLDiv_pmf_eq_klDiv {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p q : PMF X} (hsupp : p.support ⊆ q.support) :
    ENNReal.ofReal (discreteKLDiv (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal)) =
      klDiv p.toMeasure q.toMeasure := by
  have hac : p.toMeasure ≪ q.toMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_
    rw [PMF.toMeasure_apply_fintype p s] at ⊢
    rw [PMF.toMeasure_apply_fintype q s] at hqs
    rw [Finset.sum_eq_zero_iff] at hqs ⊢
    intro x hx
    have hqx : s.indicator (⇑q) x = 0 := hqs x hx
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs] at hqx ⊢
      by_contra hpx
      have hqne : q x ≠ 0 := hsupp hpx
      exact hqne hqx
    · rw [indicator_of_notMem hxs]
  have hbridge := discreteKLDiv_eq_klDiv (μ := p.toMeasure) (ν := q.toMeasure) hac
  have hp : (fun x ↦ p.toMeasure.real {x}) = (fun x ↦ (p x).toReal) := by
    ext x
    rw [Measure.real, PMF.toMeasure_apply_singleton p x (measurableSet_singleton x)]
  have hq : (fun x ↦ q.toMeasure.real {x}) = (fun x ↦ (q x).toReal) := by
    ext x
    rw [Measure.real, PMF.toMeasure_apply_singleton q x (measurableSet_singleton x)]
  rwa [hp, hq] at hbridge

/-- Bridge between `discreteKLDiv` on real probability vectors and `klDiv` on counting-measure
densities `Measure.count.withDensity`. -/
theorem discreteKLDiv_eq_klDiv_withDensity_count {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p q : X → ℝ} (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ x, q x = 1) (hsupp : ∀ x, q x = 0 → p x = 0) :
    ENNReal.ofReal (discreteKLDiv p q) =
      klDiv (Measure.count.withDensity (fun x ↦ ENNReal.ofReal (p x)))
        (Measure.count.withDensity (fun x ↦ ENNReal.ofReal (q x))) := by
  let μ : Measure X := Measure.count.withDensity (fun x ↦ ENNReal.ofReal (p x))
  let ν : Measure X := Measure.count.withDensity (fun x ↦ ENNReal.ofReal (q x))
  have hμ_sing : ∀ x : X, μ {x} = ENNReal.ofReal (p x) := fun x ↦ by
    simp [μ, withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton]
  have hν_sing : ∀ x : X, ν {x} = ENNReal.ofReal (q x) := fun x ↦ by
    simp [ν, withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton]
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hp₀ x), hp₁, ENNReal.ofReal_one]⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hq₀ x), hq₁, ENNReal.ofReal_one]⟩
  have hac : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_
    rw [withDensity_apply _ hs] at hνs ⊢
    rw [← lintegral_indicator hs, lintegral_count, tsum_eq_zero_iff] at hνs ⊢
    intro x
    have hx := hνs x
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs] at hx ⊢
      rw [ENNReal.ofReal_eq_zero] at hx
      rw [hsupp x (le_antisymm hx (hq₀ x)), ENNReal.ofReal_zero]
    · rw [indicator_of_notMem hxs]
  have hbridge := discreteKLDiv_eq_klDiv (μ := μ) (ν := ν) hac
  have hμ_real : (fun x ↦ μ.real {x}) = p := by
    ext x; simp [Measure.real, hμ_sing x, ENNReal.toReal_ofReal (hp₀ x)]
  have hν_real : (fun x ↦ ν.real {x}) = q := by
    ext x; simp [Measure.real, hν_sing x, ENNReal.toReal_ofReal (hq₀ x)]
  rwa [hμ_real, hν_real] at hbridge

/-- General identity relating `TauCeti`'s `Measure.entropy` and
`ProbabilityTheory.relativeEntropy` for any measure and density function. -/
theorem measureEntropy_eq_relativeEntropy_sub {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (f : Ω → ℝ) :
    ν.entropy f =
      ProbabilityTheory.relativeEntropy ν f - (∫ x, f x ∂ν) * Real.log (∫ x, f x ∂ν) := by
  rw [Measure.entropy_def, ProbabilityTheory.relativeEntropy_apply]

/-- Exact bridge equating `ProbabilityTheory.relativeEntropy ν f` with `TauCeti`'s
`Measure.entropy ν f` whenever `f` integrates to `1` against `ν`. -/
theorem relativeEntropy_eq_measureEntropy_bridge {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {f : Ω → ℝ} (hf_mass : ∫ x, f x ∂ν = 1) :
    ProbabilityTheory.relativeEntropy ν f = ν.entropy f := by
  rw [measureEntropy_eq_relativeEntropy_sub, hf_mass, Real.log_one, mul_zero, sub_zero]

/-- Bridge equating Mathlib's `klDiv (ν.withDensity (ofReal ∘ f)) ν` with
`ENNReal.ofReal (ν.entropy f)` for a normalized nonnegative density `f`. -/
theorem klDiv_withDensity_eq_ofReal_measureEntropy {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {f : Ω → ℝ} (hf_nn : 0 ≤ᵐ[ν] f)
    (hflog_int : Integrable (fun x ↦ f x * Real.log (f x)) ν)
    (hf_mass : ∫ x, f x ∂ν = 1) :
    klDiv (ν.withDensity (fun x ↦ ENNReal.ofReal (f x))) ν = ENNReal.ofReal (ν.entropy f) := by
  rw [← relativeEntropy_eq_measureEntropy_bridge hf_mass]
  exact ProbabilityTheory.klDiv_withDensity_eq_ofReal_relativeEntropy hf_nn hflog_int hf_mass

/-- Bridge equating `(klDiv μ ν).toReal` with `ProbabilityTheory.relativeEntropy` of the
Radon--Nikodym derivative for absolutely continuous probability measures. -/
theorem toReal_klDiv_eq_relativeEntropy_rnDeriv {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) (hint : Integrable (llr μ ν) μ) :
    (klDiv μ ν).toReal =
      ProbabilityTheory.relativeEntropy ν (fun x ↦ (μ.rnDeriv ν x).toReal) := by
  have hrn_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν :=
    Measure.integrable_toReal_rnDeriv
  have hrn_mass : ∫ x, (μ.rnDeriv ν x).toReal ∂ν = 1 := by
    rw [Measure.integral_toReal_rnDeriv hμν]
    simp [Measure.real]
  rw [toReal_klDiv_eq_integral_klFun hμν, ProbabilityTheory.relativeEntropy_apply]
  have hkl : Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν :=
    (integrable_klFun_rnDeriv_iff hμν).mpr hint
  have hsub : (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) =
      fun x ↦ klFun (μ.rnDeriv ν x).toReal + ((μ.rnDeriv ν x).toReal - 1) := by
    ext x
    rw [klFun_apply]
    ring
  have hdiff_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal - 1) ν :=
    hrn_int.sub (integrable_const (1 : ℝ))
  have hadd := integral_add hkl hdiff_int
  have hsub_int : ∫ x, ((μ.rnDeriv ν x).toReal - 1) ∂ν = 0 := by
    rw [integral_sub hrn_int (integrable_const (1 : ℝ)), hrn_mass, integral_const]
    simp [Measure.real]
  rw [hsub, hadd, hsub_int, add_zero]

/-- Bridge equating `(klDiv μ ν).toReal` with `TauCeti`'s `Measure.entropy` of the
Radon--Nikodym derivative for absolutely continuous probability measures. -/
theorem toReal_klDiv_eq_measureEntropy_rnDeriv {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) (hint : Integrable (llr μ ν) μ) :
    (klDiv μ ν).toReal = ν.entropy (fun x ↦ (μ.rnDeriv ν x).toReal) := by
  have hrn_mass : ∫ x, (μ.rnDeriv ν x).toReal ∂ν = 1 := by
    rw [Measure.integral_toReal_rnDeriv hμν]
    simp [Measure.real]
  rw [← relativeEntropy_eq_measureEntropy_bridge hrn_mass]
  exact toReal_klDiv_eq_relativeEntropy_rnDeriv hμν hint

/-- On a finite space with counting measure, `TauCeti`'s `Measure.entropy` of a PMF equals the
negation of `pmfShannonEntropyReal`. -/
theorem measureEntropy_count_pmf_eq_neg_shannonEntropyReal {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (p : PMF X) :
    (Measure.count : Measure X).entropy (fun x ↦ (p x).toReal) =
      -pmfShannonEntropyReal p := by
  have : IsFiniteMeasure (Measure.count : Measure X) := ⟨by simp⟩
  have hsum : ∑ x : X, (p x).toReal = 1 := by
    have htsum := p.tsum_coe
    rw [tsum_fintype] at htsum
    have h := congrArg ENNReal.toReal htsum
    rw [ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top p x), ENNReal.toReal_one] at h
    exact h
  have hint_mass : ∫ x, (p x).toReal ∂(Measure.count : Measure X) = 1 := by
    rw [integral_fintype Integrable.of_finite]
    simp [Measure.real, hsum]
  rw [Measure.entropy_def, hint_mass, Real.log_one, mul_zero, sub_zero,
    integral_fintype Integrable.of_finite, pmfShannonEntropyReal_def]
  simp [Measure.real, Real.negMulLog, Finset.sum_neg_distrib]

/-! ### Non-Vacuity Witness -/

/-- Non-degenerate witness on `Bool` demonstrating that all bridged Hellinger, affinity,
discrete KL, measure KL, and `Measure.entropy` quantities are simultaneously strictly positive,
finite, and satisfy the exact cross-stack conversion identities. -/
theorem exists_bool_hellinger_kl_bridge_witness :
    ∃ μ ν : Measure Bool,
      IsProbabilityMeasure μ ∧
      IsProbabilityMeasure ν ∧
      μ ≪ ν ∧
      0 < sqHellingerDist μ ν ∧
      hellingerSq μ ν = 2 * sqHellingerDist μ ν ∧
      hellingerSq μ ν = 2 * (ehellingerSq μ ν).toReal ∧
      hellingerAffinity μ ν = 1 - (ehellingerSq μ ν).toReal ∧
      0 < (klDiv μ ν).toReal ∧
      klDiv μ ν ≠ ∞ ∧
      discreteKLDiv (fun x ↦ μ.real {x}) (fun x ↦ ν.real {x}) = (klDiv μ ν).toReal ∧
      (klDiv μ ν).toReal = ν.entropy (fun x ↦ (μ.rnDeriv ν x).toReal) := by
  let μ : Measure Bool := (1 / 4 : ℝ≥0∞) • Measure.dirac true +
    (3 / 4 : ℝ≥0∞) • Measure.dirac false
  let ν : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [show (1 / 4 : ℝ≥0∞) + 3 / 4 = (1 + 3) / 4 by rw [ENNReal.add_div],
      show (1 + 3 : ℝ≥0∞) = 4 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]⟩
  have hν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [show (1 / 2 : ℝ≥0∞) + 1 / 2 = (1 + 1) / 2 by rw [ENNReal.add_div],
      show (1 + 1 : ℝ≥0∞) = 2 by norm_num, ENNReal.div_self (by norm_num) (by norm_num)]⟩
  have hne : μ ≠ ν := by
    intro h
    have ht := congrArg (fun m : Measure Bool ↦ m {true}) h
    simp [μ, ν] at ht
  have hhalf_pos : (0 : ℝ≥0∞) < 1 / 2 := ENNReal.div_pos (by norm_num) (by norm_num)
  have hac : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hνs ↦ ?_
    have htrue : true ∉ s := by
      intro ht
      have hpos : (0 : ℝ≥0∞) < ν s := by
        calc (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) := hhalf_pos
          _ ≤ ν s := by
            simp only [ν, add_apply, smul_apply, Measure.dirac_apply,
              smul_eq_mul, indicator_of_mem ht, Pi.one_apply, mul_one]
            exact le_self_add
      exact ne_of_gt hpos hνs
    have hfalse : false ∉ s := by
      intro hf
      have hpos : (0 : ℝ≥0∞) < ν s := by
        calc (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) := hhalf_pos
          _ ≤ ν s := by
            simp only [ν, add_apply, smul_apply, Measure.dirac_apply,
              smul_eq_mul, indicator_of_mem hf, Pi.one_apply, mul_one]
            exact le_add_self
      exact ne_of_gt hpos hνs
    have hs : s = ∅ := by
      ext b; cases b <;> simp [htrue, hfalse]
    simp [hs]
  have hsq_pos : 0 < sqHellingerDist μ ν := by
    have hnn := sqHellingerDist_nonneg μ ν
    have hne0 : sqHellingerDist μ ν ≠ 0 := by
      intro h0
      exact hne ((sqHellingerDist_eq_zero_iff).mp h0)
    exact lt_of_le_of_ne hnn hne0.symm
  have hkl_fin : klDiv μ ν ≠ ∞ := klDiv_ne_top hac Integrable.of_finite
  have hkl_pos : 0 < (klDiv μ ν).toReal := by
    have hkl_ne0 : klDiv μ ν ≠ 0 := by
      intro h0
      exact hne ((klDiv_eq_zero_iff).mp h0)
    exact ENNReal.toReal_pos hkl_ne0 hkl_fin
  exact ⟨μ, ν, hμ, hν, hac, hsq_pos,
    hellingerSq_eq_two_mul_sqHellingerDist μ ν,
    hellingerSq_eq_two_mul_ehellingerSq μ ν,
    bhattacharyyaCoeff_eq_one_sub_ehellingerSq μ ν,
    hkl_pos, hkl_fin,
    discreteKLDiv_eq_toReal_klDiv hac,
    toReal_klDiv_eq_measureEntropy_rnDeriv hac Integrable.of_finite⟩

end InformationTheory.DivergenceInterop
