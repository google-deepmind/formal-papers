module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Exponential Linear-Threshold Laws and Complex Rayleigh Fading

This module develops reusable probability and integration results for squared moduli of centered
complex Gaussian variables (Rayleigh fading power gains) and bivariate linear-threshold events
involving independent exponential random variables:

- **Complex Gaussian and Rayleigh power laws**:
  `ProbabilityTheory.hasLaw_normSq_properComplexGaussian`,
  `ProbabilityTheory.indepFun_eval_properComplexGaussian_of_diagonal`,
  `ProbabilityTheory.indepFun_normSq_properComplexGaussian_of_diagonal`, and
  `ProbabilityTheory.hasLaw_normSq_complexGaussian`.
- **Closed-form exponential threshold integrals**:
  `ProbabilityTheory.integral_exp_sub_mul_intervalIntegral`,
  `ProbabilityTheory.integrableOn_exp_sub_mul_Ioi`, and
  `ProbabilityTheory.integral_exp_sub_mul_Ioi`.
- **Bivariate independent exponential linear-threshold probabilities**:
  `ProbabilityTheory.measureReal_mul_lt_of_indepFun`,
  `ProbabilityTheory.measureReal_mul_lt_eq_add_of_indepFun`, the three affine-denominator regimes
  (`ProbabilityTheory.measureReal_mul_sub_lt_of_pos_of_pos`,
  `ProbabilityTheory.measureReal_mul_sub_lt_eq_add_of_pos_of_pos`,
  `ProbabilityTheory.measureReal_mul_sub_lt_of_pos_of_nonpos`,
  `ProbabilityTheory.measureReal_mul_sub_lt_eq_of_pos_of_nonpos`,
  `ProbabilityTheory.measureReal_mul_sub_lt_of_nonpos_of_nonneg`,
  `ProbabilityTheory.measureReal_mul_sub_lt_eq_of_nonpos_of_nonneg`), proportional-numerator
  closed forms (`ProbabilityTheory.measureReal_mul_lt_proportional_Ioc`,
  `ProbabilityTheory.measureReal_mul_lt_proportional_Ioi`), and non-vacuity and sharpness
  witnesses (`ProbabilityTheory.exists_exponentialThreshold_witness`,
  `ProbabilityTheory.exponentialThreshold_nonpos_intercept_sharpness`).

## Main declarations

- `ProbabilityTheory.hasLaw_normSq_properComplexGaussian`,
  `ProbabilityTheory.indepFun_eval_properComplexGaussian_of_diagonal`,
  `ProbabilityTheory.indepFun_normSq_properComplexGaussian_of_diagonal`,
  `ProbabilityTheory.hasLaw_normSq_complexGaussian`,
  `ProbabilityTheory.integral_exp_sub_mul_intervalIntegral`,
  `ProbabilityTheory.integrableOn_exp_sub_mul_Ioi`,
  `ProbabilityTheory.integral_exp_sub_mul_Ioi`,
  `ProbabilityTheory.measureReal_mul_lt_of_indepFun`,
  `ProbabilityTheory.measureReal_mul_lt_eq_add_of_indepFun`,
  `ProbabilityTheory.measureReal_mul_sub_lt_of_pos_of_pos`,
  `ProbabilityTheory.measureReal_mul_sub_lt_of_pos_of_nonpos`,
  `ProbabilityTheory.measureReal_mul_sub_lt_of_nonpos_of_nonneg`,
  `ProbabilityTheory.measureReal_mul_lt_proportional_Ioc`,
  `ProbabilityTheory.measureReal_mul_lt_proportional_Ioi`,
  `ProbabilityTheory.exists_exponentialThreshold_witness`,
  `ProbabilityTheory.exponentialThreshold_nonpos_intercept_sharpness`.

## References

* Sapna Thapar, Insha Amin, Deepak Mishra, Ravikant Saini, *Secrecy Outage Probability Analysis
  for Downlink NOMA with Imperfect SIC at Untrusted Users*, arXiv:2308.08811 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped ComplexOrder ENNReal NNReal

namespace ProbabilityTheory

/-! ### Complex Gaussian and Rayleigh Fading Power Laws -/

/-- The squared modulus of a centered proper complex Gaussian coordinate with positive complex
variance `v = (C i i).re` obeys an exponential law with rate `v⁻¹` (mean `v`). -/
theorem hasLaw_normSq_properComplexGaussian {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ι → ℂ} {C : Matrix ι ι ℂ}
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0 C) P)
    (hC : C.PosSemidef) (i : ι) (hi : 0 < (C i i).re) :
    HasLaw (fun ω ↦ ‖Z ω i‖ ^ 2) (expMeasure (C i i).re⁻¹) P := by
  have hlaw := hZ.norm_sq_sub_eval_properComplexGaussianMeasure hC i
  simp only [Pi.zero_apply, sub_zero] at hlaw
  rw [TauCeti.Probability.expMeasure_map_const_mul hi, one_div] at hlaw
  exact hlaw

private noncomputable def complexPairCLM {ι : Type*} (i j : ι) :
    EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ] (Fin 2 → ℝ) × (Fin 2 → ℝ) where
  toFun x :=
    (fun k : Fin 2 ↦ if k = 0 then x (Sum.inl i) else x (Sum.inr i),
     fun k : Fin 2 ↦ if k = 0 then x (Sum.inl j) else x (Sum.inr j))
  map_add' x y := by
    refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;> fin_cases k <;> rfl
  map_smul' r x := by
    refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_) <;> fin_cases k <;> rfl
  cont := by
    refine Continuous.prodMk ?_ ?_ <;> refine continuous_pi fun k ↦ ?_ <;>
      split_ifs <;> exact (EuclideanSpace.proj _).continuous

/-- Distinct coordinates `i ≠ j` of a centered proper complex Gaussian vector with diagonal
covariance `C` (`C i j = 0`) are independent complex-valued random variables. -/
theorem indepFun_eval_properComplexGaussian_of_diagonal {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ι → ℂ} {C : Matrix ι ι ℂ}
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0 C) P)
    (hC : C.PosSemidef) {i j : ι} (hCij : C i j = 0) :
    IndepFun (fun ω ↦ Z ω i) (fun ω ↦ Z ω j) P := by
  have _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let μ := multivariateGaussian
    (TauCeti.complexToRealEuclidean ι 0)
    (TauCeti.Probability.complexGaussianRealCovariance C)
  have hS := (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff C).2 hC
  have hgauss : HasGaussianLaw (complexPairCLM i j) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map (complexPairCLM i j)
  have hind_pair : IndepFun (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ (complexPairCLM i j x).1)
      (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ (complexPairCLM i j x).2) μ := by
    refine hgauss.indepFun_of_covariance_eval fun a b ↦ ?_
    fin_cases a <;> fin_cases b
    · simpa [complexPairCLM, μ, hCij] using
        covariance_eval_multivariateGaussian hS (Sum.inl i) (Sum.inl j)
    · simpa [complexPairCLM, μ, hCij] using
        covariance_eval_multivariateGaussian hS (Sum.inl i) (Sum.inr j)
    · simpa [complexPairCLM, μ, hCij] using
        covariance_eval_multivariateGaussian hS (Sum.inr i) (Sum.inl j)
    · simpa [complexPairCLM, μ, hCij] using
        covariance_eval_multivariateGaussian hS (Sum.inr i) (Sum.inr j)
  let toComplex : (Fin 2 → ℝ) → ℂ := fun v ↦ (v 0 : ℂ) + v 1 * Complex.I
  have hmeas_toComplex : Measurable toComplex := by fun_prop
  have hind_c : IndepFun
      (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ toComplex (complexPairCLM i j x).1)
      (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ toComplex (complexPairCLM i j x).2) μ :=
    hind_pair.comp hmeas_toComplex hmeas_toComplex
  have hmap : P.map (fun ω ↦ (Z ω i, Z ω j)) =
      μ.map (fun x ↦ (toComplex (complexPairCLM i j x).1,
        toComplex (complexPairCLM i j x).2)) := by
    have hZ_eq : P.map Z = μ.map (TauCeti.complexToRealEuclidean ι).symm :=
      hZ.map_eq.trans (TauCeti.Probability.properComplexGaussianMeasure_def 0 C)
    have hcomp1 : (fun ω ↦ (Z ω i, Z ω j)) = (fun z : ι → ℂ ↦ (z i, z j)) ∘ Z := rfl
    rw [hcomp1, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable, hZ_eq,
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    ext <;> simp [toComplex, complexPairCLM, TauCeti.complexToRealEuclidean_symm_apply]
  have h_prod : IndepFun (fun p : ℂ × ℂ ↦ p.1) (fun p : ℂ × ℂ ↦ p.2)
      (P.map (fun ω ↦ (Z ω i, Z ω j))) := by
    rw [hmap, indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    have h_ind_map := (indepFun_iff_map_prod_eq_prod_map_map
      (by fun_prop : Measurable fun x ↦ toComplex (complexPairCLM i j x).1).aemeasurable
      (by fun_prop : Measurable fun x ↦ toComplex (complexPairCLM i j x).2).aemeasurable).1
      hind_c
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def] using h_ind_map
  exact (indepFun_iff_map_prod_eq_prod_map_map (hZ.aemeasurable.eval i)
    (hZ.aemeasurable.eval j)).2 (by
      have hmeas_pair : AEMeasurable (fun ω ↦ (Z ω i, Z ω j)) P :=
        (hZ.aemeasurable.eval i).prodMk (hZ.aemeasurable.eval j)
      have h_eq := (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable).1 h_prod
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hmeas_pair,
        AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hmeas_pair] at h_eq
      simpa [Function.comp_def] using h_eq)

/-- Squared moduli of distinct coordinates `i ≠ j` of a centered proper complex Gaussian vector
with diagonal covariance `C` (`C i j = 0`) are independent real random variables. -/
theorem indepFun_normSq_properComplexGaussian_of_diagonal {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ι → ℂ} {C : Matrix ι ι ℂ}
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0 C) P)
    (hC : C.PosSemidef) {i j : ι} (hCij : C i j = 0) :
    IndepFun (fun ω ↦ ‖Z ω i‖ ^ 2) (fun ω ↦ ‖Z ω j‖ ^ 2) P :=
  (indepFun_eval_properComplexGaussian_of_diagonal hZ hC hCij).comp
    (continuous_norm.measurable.pow_const 2) (continuous_norm.measurable.pow_const 2)

/-- A centered complex random variable whose real and imaginary parts are independent real Gaussians
of variance `v / 2` (`0 < v`) has squared modulus distributed as `expMeasure v⁻¹` (mean `v`). -/
theorem hasLaw_normSq_complexGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → ℂ} {v : ℝ} (hv : 0 < v)
    (hind : IndepFun (fun ω ↦ (h ω).re) (fun ω ↦ (h ω).im) P)
    (hre : HasLaw (fun ω ↦ (h ω).re) (gaussianReal 0 (v / 2).toNNReal) P)
    (him : HasLaw (fun ω ↦ (h ω).im) (gaussianReal 0 (v / 2).toNNReal) P) :
    HasLaw (fun ω ↦ ‖h ω‖ ^ 2) (expMeasure v⁻¹) P := by
  let s : ℝ≥0 := (v / 2).toNNReal
  have hs : (s : ℝ) = v / 2 := Real.coe_toNNReal _ (by positivity)
  have hpair : HasLaw (fun ω ↦ ![(h ω).re, (h ω).im])
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 s) P := by
    have h1 := hind.hasLaw_prod hre him
    have h2 := (measurePreserving_finTwoArrow (gaussianReal 0 s)).symm.hasLaw
    simpa [Function.comp_def, MeasurableEquiv.finTwoArrow] using h2.comp h1
  have hsum : HasLaw (fun y : Fin 2 → ℝ ↦ y 0 ^ 2 + y 1 ^ 2)
      ((Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 s).map (fun y ↦ y 0 ^ 2 + y 1 ^ 2))
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 s) :=
    HasLaw.mk (by fun_prop) rfl
  have hmap : (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 s).map (fun y ↦ y 0 ^ 2 + y 1 ^ 2) =
      expMeasure v⁻¹ := by
    have hraw := TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin 2) s
    simp only [Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat,
      TauCeti.Probability.chiSquaredMeasure_two] at hraw
    rw [← TauCeti.Probability.expMeasure_map_const_mul (r := 1) (c := 2) (by norm_num),
      Measure.map_map (by fun_prop) (by fun_prop)] at hraw
    have hmul : ((fun x : ℝ ↦ (s : ℝ) * x) ∘ fun x : ℝ ↦ 2 * x) = (fun x : ℝ ↦ v * x) := by
      funext x
      simp only [Function.comp_apply, hs]
      ring
    rw [hraw, hmul, TauCeti.Probability.expMeasure_map_const_mul hv, one_div]
  have hcomp : HasLaw (fun ω ↦ (h ω).re ^ 2 + (h ω).im ^ 2) (expMeasure v⁻¹) P := by
    rw [← hmap]
    simpa [Function.comp_def] using hsum.comp hpair
  refine hcomp.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-! ### Closed-Form Exponential Threshold Integrals -/

/-- Closed-form exponential integral over `[0, T]`: for `r ≠ 0`,
`r * ∫ y in (0 : ℝ)..T, Real.exp (c - r * y) = (1 - Real.exp (-(r * T))) * Real.exp c`. -/
theorem integral_exp_sub_mul_intervalIntegral (c : ℝ) {r : ℝ} (hr : r ≠ 0) (T : ℝ) :
    r * ∫ y in (0 : ℝ)..T, Real.exp (c - r * y) =
      (1 - Real.exp (-(r * T))) * Real.exp c := by
  let F : ℝ → ℝ := fun y ↦ -(Real.exp (c - r * y) / r)
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F (Real.exp (c - r * y)) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ ↦ c - r * t) (-r) y := by
      simpa using (hasDerivAt_id y).const_mul r |>.const_sub c
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (c - r * t))
        (Real.exp (c - r * y) * (-r)) y := h1.exp
    convert (h2.div_const r).neg using 1
    field_simp [hr]
  have hint : IntervalIntegrable (fun y : ℝ ↦ Real.exp (c - r * y)) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_zero, sub_zero]
  have hsub : c - r * T = c + -(r * T) := by ring
  rw [hsub, Real.exp_add]
  field_simp [hr]
  ring

/-- For `0 < r`, `y ↦ Real.exp (c - r * y)` is Lebesgue integrable on `(0, ∞)`. -/
theorem integrableOn_exp_sub_mul_Ioi (c : ℝ) {r : ℝ} (hr : 0 < r) :
    MeasureTheory.IntegrableOn (fun y : ℝ ↦ Real.exp (c - r * y)) (Set.Ioi 0) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h1 : MeasureTheory.IntegrableOn (fun y : ℝ ↦ r * Real.exp (-(r * y))) (Set.Ioi 0) := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
        (fun _ : ℝ ↦ (1 : ℝ))).1 (integrable_const (1 : ℝ))
  have h2 := h1.const_mul (Real.exp c / r)
  refine h2.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hsub : c - r * y = c + -(r * y) := by ring
  rw [hsub, Real.exp_add]
  field_simp [hr.ne']

/-- Closed-form exponential integral over `(0, ∞)`: for `0 < r`,
`r * ∫ y in Set.Ioi (0 : ℝ), Real.exp (c - r * y) = Real.exp c`. -/
theorem integral_exp_sub_mul_Ioi (c : ℝ) {r : ℝ} (hr : 0 < r) :
    r * ∫ y in Set.Ioi (0 : ℝ), Real.exp (c - r * y) = Real.exp c := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h1 : ∫ y in Set.Ioi (0 : ℝ), r * Real.exp (-(r * y)) = 1 := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr (fun _ : ℝ ↦ (1 : ℝ))).symm
  have h_eq : (fun y : ℝ ↦ r * Real.exp (c - r * y)) =
      fun y : ℝ ↦ Real.exp c * (r * Real.exp (-(r * y))) := by
    funext y
    have hsub : c - r * y = c + -(r * y) := by ring
    rw [hsub, Real.exp_add]
    ring
  rw [← integral_const_mul, h_eq, integral_const_mul, h1, mul_one]

/-! ### Bivariate Independent Exponential Linear-Threshold Probabilities -/

private lemma measureReal_Ici_eq_Ioi_expMeasure {r T : ℝ} (hr : 0 < r) :
    (expMeasure r).real (Set.Ici T) = (expMeasure r).real (Set.Ioi T) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have _ : NullSingletonClass (expMeasure r) := TauCeti.Probability.nullSingletonClass_expMeasure r
  rw [← Set.Ioi_union_left,
    measureReal_union (Set.disjoint_singleton_right.2 (Set.notMem_Ioi.2 le_rfl))
      (measurableSet_singleton T)]
  simp [measureReal_def]

private lemma measureReal_Iio_expMeasure {r T : ℝ} (hr : 0 < r) (hT : 0 < T) :
    (expMeasure r).real (Set.Iio T) = 1 - Real.exp (-(r * T)) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ,
    measureReal_Ici_eq_Ioi_expMeasure hr,
    TauCeti.Probability.measureReal_Ioi_expMeasure hr T, ite_eq_left hT.le]

private lemma inner_slice_prob_pos {r₁ d n : ℝ} (hr₁ : 0 < r₁) (hd : 0 < d) (hn : 0 < n) :
    (expMeasure r₁).real {x : ℝ | x * d < n} = 1 - Real.exp (-(r₁ * (n / d))) := by
  have hset : {x : ℝ | x * d < n} = Set.Iio (n / d) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    exact (lt_div_iff₀ hd).symm
  rw [hset, measureReal_Iio_expMeasure hr₁ (div_pos hn hd)]

private lemma inner_slice_prob_nonpos {r₁ d n : ℝ} (hr₁ : 0 < r₁) (hd : d ≤ 0) (hn : 0 < n) :
    (expMeasure r₁).real {x : ℝ | x * d < n} = 1 := by
  have _ : IsProbabilityMeasure (expMeasure r₁) := isProbabilityMeasure_expMeasure hr₁
  have hsub : Set.Ioi (0 : ℝ) ⊆ {x : ℝ | x * d < n} := by
    intro x hx
    simp only [mem_Ioi, Set.mem_ofPred_eq] at hx ⊢
    have hmul : x * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx.le hd
    linarith
  have hle : (expMeasure r₁).real (Set.Ioi 0) ≤ (expMeasure r₁).real {x : ℝ | x * d < n} :=
    measureReal_mono hsub (measure_ne_top _ _)
  rw [TauCeti.Probability.measureReal_Ioi_expMeasure hr₁ 0, ite_eq_left le_rfl] at hle
  simp only [mul_zero, neg_zero, Real.exp_zero] at hle
  exact le_antisymm measureReal_le_one hle

/-- Master Fubini disintegration identity for independent exponential random variables
`X ~ expMeasure r₁` and `Y ~ expMeasure r₂`: for any measurable functions `D, N : ℝ → ℝ` with
`0 < N y` on `(0, ∞)`, `P.real {ω | X ω * D (Y ω) < N (Y ω)}` equals
`1 - r₂ * ∫ y in {y | 0 < y ∧ 0 < D y}, exp (-(r₁ * (N y / D y)) - r₂ * y)`. -/
theorem measureReal_mul_lt_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {r₁ r₂ : ℝ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (expMeasure r₁) P)
    (hY : HasLaw Y (expMeasure r₂) P)
    {D N : ℝ → ℝ} (hD : Measurable D) (hN : Measurable N)
    (hN_pos : ∀ y, 0 < y → 0 < N y) :
    P.real {ω | X ω * D (Y ω) < N (Y ω)} =
      1 - r₂ * ∫ y in {y : ℝ | 0 < y ∧ 0 < D y},
        Real.exp (-(r₁ * (N y / D y)) - r₂ * y) := by
  have hr₁ : 0 < r₁ := TauCeti.Probability.pos_of_hasLaw_expMeasure hX
  have hr₂ : 0 < r₂ := TauCeti.Probability.pos_of_hasLaw_expMeasure hY
  have _ : IsProbabilityMeasure (expMeasure r₁) := isProbabilityMeasure_expMeasure hr₁
  have _ : IsProbabilityMeasure (expMeasure r₂) := isProbabilityMeasure_expMeasure hr₂
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 * D z.2 < N z.2}
  have hS : MeasurableSet S :=
    measurableSet_lt (measurable_fst.mul (hD.comp measurable_snd)) (hN.comp measurable_snd)
  have hpair := hXY.hasLaw_prod hX hY
  have hpre : P.real {ω | X ω * D (Y ω) < N (Y ω)} =
      ((expMeasure r₁).prod (expMeasure r₂)).real S := by
    rw [measureReal_def, measureReal_def, ← hpair.map_eq,
      Measure.map_apply_of_aemeasurable hpair.aemeasurable hS]
    rfl
  rw [hpre, ← integral_indicator_one hS]
  have hint_ind : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) ((expMeasure r₁).prod (expMeasure r₂)) :=
    (integrable_const (1 : ℝ)).indicator hS
  rw [integral_prod_symm _ hint_ind]
  have hinner : ∀ y : ℝ, (∫ x : ℝ, S.indicator (1 : ℝ × ℝ → ℝ) (x, y) ∂expMeasure r₁) =
      (expMeasure r₁).real {x : ℝ | x * D y < N y} := by
    intro y
    have hslice : MeasurableSet {x : ℝ | x * D y < N y} :=
      measurableSet_lt (measurable_id.mul_const (D y)) measurable_const
    have hind_eq : (fun x : ℝ ↦ S.indicator (1 : ℝ × ℝ → ℝ) (x, y)) =
        {x : ℝ | x * D y < N y}.indicator 1 := by
      funext x
      simp [S, Set.indicator_apply]
    rw [hind_eq, integral_indicator_one hslice]
  simp_rw [hinner]
  have hint_slice : Integrable (fun y : ℝ ↦ (expMeasure r₁).real {x : ℝ | x * D y < N y})
      (expMeasure r₂) := by
    simpa [hinner] using hint_ind.integral_prod_right
  have hsub1 : (∫ y : ℝ, (expMeasure r₁).real {x : ℝ | x * D y < N y} ∂expMeasure r₂) =
      1 - ∫ y : ℝ, (1 - (expMeasure r₁).real {x : ℝ | x * D y < N y}) ∂expMeasure r₂ := by
    rw [integral_sub (integrable_const (1 : ℝ)) hint_slice]
    simp
  rw [hsub1]
  congr 1
  have hae : (fun y : ℝ ↦ 1 - (expMeasure r₁).real {x : ℝ | x * D y < N y}) =ᵐ[expMeasure r₂]
      {y : ℝ | 0 < D y}.indicator (fun y ↦ Real.exp (-(r₁ * (N y / D y)))) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r₂] with y hy
    by_cases hDy : 0 < D y
    · have hy_mem : y ∈ {y : ℝ | 0 < D y} := hDy
      rw [inner_slice_prob_pos hr₁ hDy (hN_pos y hy), Set.indicator_of_mem hy_mem]
      ring
    · have hy_nmem : y ∉ {y : ℝ | 0 < D y} := hDy
      rw [inner_slice_prob_nonpos hr₁ (not_lt.1 hDy) (hN_pos y hy),
        Set.indicator_of_notMem hy_nmem, sub_self]
  rw [integral_congr_ae hae,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr₂]
  have hD_meas : MeasurableSet {y : ℝ | 0 < D y} := measurableSet_lt measurable_const hD
  have h_ind_mul : (fun y : ℝ ↦ (r₂ * Real.exp (-(r₂ * y))) •
      {y : ℝ | 0 < D y}.indicator (fun y ↦ Real.exp (-(r₁ * (N y / D y)))) y) =
      {y : ℝ | 0 < D y}.indicator
        (fun y ↦ r₂ * Real.exp (-(r₁ * (N y / D y)) - r₂ * y)) := by
    funext y
    by_cases hDy : 0 < D y
    · have hy_mem : y ∈ {y : ℝ | 0 < D y} := hDy
      simp only [Set.indicator_of_mem hy_mem, smul_eq_mul]
      have hexp : -(r₁ * (N y / D y)) - r₂ * y = -(r₁ * (N y / D y)) + -(r₂ * y) := by ring
      rw [hexp, Real.exp_add]
      ring
    · have hy_nmem : y ∉ {y : ℝ | 0 < D y} := hDy
      simp [Set.indicator_of_notMem hy_nmem]
  rw [h_ind_mul, setIntegral_indicator hD_meas]
  have hinter : Set.Ioi (0 : ℝ) ∩ {y : ℝ | 0 < D y} = {y : ℝ | 0 < y ∧ 0 < D y} := by
    ext y
    simp
  rw [hinter, integral_const_mul]

/-- Two-integral probability density representation for independent exponential random variables
`X ~ expMeasure r₁` and `Y ~ expMeasure r₂`. -/
theorem measureReal_mul_lt_eq_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {r₁ r₂ : ℝ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (expMeasure r₁) P)
    (hY : HasLaw Y (expMeasure r₂) P)
    {D N : ℝ → ℝ} (hD : Measurable D) (hN : Measurable N)
    (hN_pos : ∀ y, 0 < y → 0 < N y) :
    P.real {ω | X ω * D (Y ω) < N (Y ω)} =
      (∫ y in {y : ℝ | 0 < y ∧ 0 < D y},
        (1 - Real.exp (-(r₁ * (N y / D y)))) * (r₂ * Real.exp (-(r₂ * y)))) +
      ∫ y in {y : ℝ | 0 < y ∧ D y ≤ 0}, r₂ * Real.exp (-(r₂ * y)) := by
  have hr₁ : 0 < r₁ := TauCeti.Probability.pos_of_hasLaw_expMeasure hX
  have hr₂ : 0 < r₂ := TauCeti.Probability.pos_of_hasLaw_expMeasure hY
  have _ : IsProbabilityMeasure (expMeasure r₂) := isProbabilityMeasure_expMeasure hr₂
  rw [measureReal_mul_lt_of_indepFun hXY hX hY hD hN hN_pos]
  let S₁ : Set ℝ := {y : ℝ | 0 < y ∧ 0 < D y}
  let S₂ : Set ℝ := {y : ℝ | 0 < y ∧ D y ≤ 0}
  have hS₁ : MeasurableSet S₁ :=
    measurableSet_Ioi.inter (measurableSet_lt measurable_const hD)
  have hS₂ : MeasurableSet S₂ :=
    measurableSet_Ioi.inter (measurableSet_le hD measurable_const)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    exact (not_le.2 hy₁.2) hy₂.2
  have hunion : S₁ ∪ S₂ = Set.Ioi 0 := by
    ext y
    simp only [S₁, S₂, mem_union, Set.mem_ofPred_eq, mem_Ioi]
    constructor
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    · intro hy
      by_cases hDy : 0 < D y
      · exact Or.inl ⟨hy, hDy⟩
      · exact Or.inr ⟨hy, not_lt.1 hDy⟩
  have hint_dens : IntegrableOn (fun y : ℝ ↦ r₂ * Real.exp (-(r₂ * y))) (Set.Ioi 0) := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr₂
        (fun _ : ℝ ↦ (1 : ℝ))).1 (integrable_const (1 : ℝ))
  have hint_dens₁ : IntegrableOn (fun y : ℝ ↦ r₂ * Real.exp (-(r₂ * y))) S₁ :=
    hint_dens.mono_set (hunion ▸ subset_union_left)
  have hint_dens₂ : IntegrableOn (fun y : ℝ ↦ r₂ * Real.exp (-(r₂ * y))) S₂ :=
    hint_dens.mono_set (hunion ▸ subset_union_right)
  have htot : ∫ y in Set.Ioi (0 : ℝ), r₂ * Real.exp (-(r₂ * y)) = 1 := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr₂ (fun _ : ℝ ↦ (1 : ℝ))).symm
  have hsplit := setIntegral_union hdisj hS₂ hint_dens₁ hint_dens₂
  rw [hunion, htot] at hsplit
  have hint_exp : IntegrableOn
      (fun y : ℝ ↦ Real.exp (-(r₁ * (N y / D y))) * (r₂ * Real.exp (-(r₂ * y)))) S₁ := by
    refine hint_dens₁.bdd_mul (c := (1 : ℝ)) ?_ ?_
    · exact (Measurable.exp
        (Measurable.neg (measurable_const.mul (hN.div hD)))).aestronglyMeasurable
    · refine (ae_restrict_iff' hS₁).2 (ae_of_all _ fun y hy ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg hr₁.le (div_nonneg (hN_pos y hy.1).le hy.2.le)
  have hsub := integral_sub hint_dens₁ hint_exp
  have h_rw1 : (fun y : ℝ ↦ r₂ * Real.exp (-(r₂ * y)) -
      Real.exp (-(r₁ * (N y / D y))) * (r₂ * Real.exp (-(r₂ * y)))) =
      fun y : ℝ ↦ (1 - Real.exp (-(r₁ * (N y / D y)))) * (r₂ * Real.exp (-(r₂ * y))) := by
    funext y
    ring
  have h_rw2 : (∫ y in S₁, Real.exp (-(r₁ * (N y / D y))) * (r₂ * Real.exp (-(r₂ * y)))) =
      r₂ * ∫ y in S₁, Real.exp (-(r₁ * (N y / D y)) - r₂ * y) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hS₁ fun y _ ↦ ?_
    have hexp : -(r₁ * (N y / D y)) - r₂ * y = -(r₁ * (N y / D y)) + -(r₂ * y) := by ring
    rw [hexp, Real.exp_add]
    ring
  rw [h_rw1] at hsub
  rw [h_rw2] at hsub
  linarith

/-! ### Affine-Denominator Specializations -/

/-- Regime 1 (`0 < a`, `0 < b`) simplified integral formula for
`P.real {ω | X ω * (a - b * Y ω) < N (Y ω)}`. -/
theorem measureReal_mul_sub_lt_of_pos_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {r₁ r₂ a b : ℝ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (expMeasure r₁) P)
    (hY : HasLaw Y (expMeasure r₂) P)
    (ha : 0 < a) (hb : 0 < b) {N : ℝ → ℝ} (hN : Measurable N)
    (hN_pos : ∀ y, 0 < y → 0 < N y) :
    P.real {ω | X ω * (a - b * Y ω) < N (Y ω)} =
      1 - r₂ * ∫ y in (0 : ℝ)..(a / b),
        Real.exp (-(r₁ * (N y / (a - b * y))) - r₂ * y) := by
  have hD : Measurable (fun y : ℝ ↦ a - b * y) :=
    measurable_const.sub (measurable_const.mul measurable_id)
  rw [measureReal_mul_lt_of_indepFun hXY hX hY hD hN hN_pos]
  have hset : {y : ℝ | 0 < y ∧ 0 < a - b * y} = Set.Ioo 0 (a / b) := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_Ioo, sub_pos, lt_div_iff₀ hb, mul_comm b y]
  rw [hset, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (div_pos ha hb).le]

/-- Regime 1 (`0 < a`, `0 < b`) two-integral probability density representation for
`P.real {ω | X ω * (a - b * Y ω) < N (Y ω)}`. -/
theorem measureReal_mul_sub_lt_eq_add_of_pos_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {r₁ r₂ a b : ℝ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (expMeasure r₁) P)
    (hY : HasLaw Y (expMeasure r₂) P)
    (ha : 0 < a) (hb : 0 < b) {N : ℝ → ℝ} (hN : Measurable N)
    (hN_pos : ∀ y, 0 < y → 0 < N y) :
    P.real {ω | X ω * (a - b * Y ω) < N (Y ω)} =
      (∫ y in (0 : ℝ)..(a / b),
        (1 - Real.exp (-(r₁ * (N y / (a - b * y))))) * (r₂ * Real.exp (-(r₂ * y)))) +
      ∫ y in Set.Ioi (a / b), r₂ * Real.exp (-(r₂ * y)) := by
  have hD : Measurable (fun y : ℝ ↦ a - b * y) :=
    measurable_const.sub (measurable_const.mul measurable_id)
  rw [measureReal_mul_lt_eq_add_of_indepFun hXY hX hY hD hN hN_pos]
  have hset₁ : {y : ℝ | 0 < y ∧ 0 < a - b * y} = Set.Ioo 0 (a / b) := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_Ioo, sub_pos, lt_div_iff₀ hb, mul_comm b y]
  have hset₂ : {y : ℝ | 0 < y ∧ a - b * y ≤ 0} = Set.Ici (a / b) := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_Ici, sub_nonpos]
    constructor
    · intro h
      exact (div_le_iff₀ hb).2 (by linarith [h.2])
    · intro h
      have hy_ab : a / b ≤ y := h
      exact ⟨lt_of_lt_of_le (div_pos ha hb) hy_ab, by linarith [(div_le_iff₀ hb).1 hy_ab]⟩
  rw [hset₁, hset₂, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (div_pos ha hb).le, MeasureTheory.integral_Ici_eq_integral_Ioi]

/-- Regime 2 (`0 < a`, `b ≤ 0`) simplified integral formula for
`P.real {ω | X ω * (a - b * Y ω) < N (Y ω)}`. -/
theorem measureReal_mul_sub_lt_of_pos_of_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {r₁ r₂ a b : ℝ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (expMeasure r₁) P)
    (hY : HasLaw Y (expMeasure r₂) P)
    (ha : 0 < a) (hb : b ≤ 0) {N : ℝ → ℝ} (hN : Measurable N)
    (hN_pos : ∀ y, 0 < y → 0 < N y) :
    P.real {ω | X ω * (a - b * Y ω) < N (Y ω)} =
      1 - r₂ * ∫ y in Set.Ioi (0 : ℝ),
        Real.exp (-(r₁ * (N y / (a - b * y))) - r₂ * y) := by
  have hD : Measurable (fun y : ℝ ↦ a - b * y) :=
    measurable_const.sub (measurable_const.mul measurable_id)
  rw [measureReal_mul_lt_of_indepFun hXY hX hY hD hN hN_pos]
  have hset : {y : ℝ | 0 < y ∧ 0 < a - b * y} = Set.Ioi 0 := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_Ioi]
    refine ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, ?_⟩⟩
    have hby : b * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb hy.le
    linarith
  rw [hset]

/-- Regime 2 (`0 < a`, `b ≤ 0`) probability density representation for
`P.real {ω | X ω * (a - b * Y ω) < N (Y ω)}`. -/
theorem measureReal_mul_sub_lt_eq_of_pos_of_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {r₁ r₂ a b : ℝ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (expMeasure r₁) P)
    (hY : HasLaw Y (expMeasure r₂) P)
    (ha : 0 < a) (hb : b ≤ 0) {N : ℝ → ℝ} (hN : Measurable N)
    (hN_pos : ∀ y, 0 < y → 0 < N y) :
    P.real {ω | X ω * (a - b * Y ω) < N (Y ω)} =
      ∫ y in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-(r₁ * (N y / (a - b * y))))) * (r₂ * Real.exp (-(r₂ * y))) := by
  have hD : Measurable (fun y : ℝ ↦ a - b * y) :=
    measurable_const.sub (measurable_const.mul measurable_id)
  rw [measureReal_mul_lt_eq_add_of_indepFun hXY hX hY hD hN hN_pos]
  have hset₁ : {y : ℝ | 0 < y ∧ 0 < a - b * y} = Set.Ioi 0 := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_Ioi]
    refine ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, ?_⟩⟩
    have hby : b * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb hy.le
    linarith
  have hset₂ : {y : ℝ | 0 < y ∧ a - b * y ≤ 0} = ∅ := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    intro hy
    have hby : b * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb hy.le
    linarith
  rw [hset₁, hset₂]
  simp

/-- Regime 3 (`a ≤ 0`, `0 ≤ b`): `P.real {ω | X ω * (a - b * Y ω) < N (Y ω)} = 1`. -/
theorem measureReal_mul_sub_lt_of_nonpos_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {r₁ r₂ a b : ℝ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (expMeasure r₁) P)
    (hY : HasLaw Y (expMeasure r₂) P)
    (ha : a ≤ 0) (hb : 0 ≤ b) {N : ℝ → ℝ} (hN : Measurable N)
    (hN_pos : ∀ y, 0 < y → 0 < N y) :
    P.real {ω | X ω * (a - b * Y ω) < N (Y ω)} = 1 := by
  have hD : Measurable (fun y : ℝ ↦ a - b * y) :=
    measurable_const.sub (measurable_const.mul measurable_id)
  rw [measureReal_mul_lt_of_indepFun hXY hX hY hD hN hN_pos]
  have hset : {y : ℝ | 0 < y ∧ 0 < a - b * y} = ∅ := by
    ext y
    simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    intro hy
    have hby : 0 ≤ b * y := mul_nonneg hb hy.le
    linarith
  rw [hset]
  simp

/-- Regime 3 (`a ≤ 0`, `0 ≤ b`) integral representation for
`P.real {ω | X ω * (a - b * Y ω) < N (Y ω)}`. -/
theorem measureReal_mul_sub_lt_eq_of_nonpos_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {r₁ r₂ a b : ℝ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (expMeasure r₁) P)
    (hY : HasLaw Y (expMeasure r₂) P)
    (ha : a ≤ 0) (hb : 0 ≤ b) {N : ℝ → ℝ} (hN : Measurable N)
    (hN_pos : ∀ y, 0 < y → 0 < N y) :
    P.real {ω | X ω * (a - b * Y ω) < N (Y ω)} =
      ∫ y in Set.Ioi (0 : ℝ), 1 * (r₂ * Real.exp (-(r₂ * y))) := by
  have hr₂ : 0 < r₂ := TauCeti.Probability.pos_of_hasLaw_expMeasure hY
  have _ : IsProbabilityMeasure (expMeasure r₂) := isProbabilityMeasure_expMeasure hr₂
  rw [measureReal_mul_sub_lt_of_nonpos_of_nonneg hXY hX hY ha hb hN hN_pos]
  simpa [smul_eq_mul] using
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr₂ (fun _ : ℝ ↦ (1 : ℝ))

/-! ### Proportional-Numerator Closed Forms and Non-Vacuity Witnesses -/

/-- Closed-form proportional-numerator integral over `(0, T]`. -/
theorem measureReal_mul_lt_proportional_Ioc (r₁ r₂ p c T : ℝ) (hr₂ : r₂ ≠ 0) :
    1 - r₂ * ∫ y in (0 : ℝ)..T, Real.exp (-(r₁ * ((p * y) / (c * y))) - r₂ * y) =
      1 - (1 - Real.exp (-(r₂ * T))) * Real.exp (-(r₁ * (p / c))) := by
  have hcongr : Set.EqOn
      (fun y : ℝ ↦ Real.exp (-(r₁ * ((p * y) / (c * y))) - r₂ * y))
      (fun y : ℝ ↦ Real.exp (-(r₁ * (p / c)) - r₂ * y)) (Set.uIoo 0 T) := by
    intro y hy
    dsimp only
    have hy_ne : y ≠ 0 := by
      rcases le_total 0 T with hle | hle
      · rw [Set.uIoo_of_le hle] at hy
        exact hy.1.ne'
      · rw [Set.uIoo_of_ge hle] at hy
        exact hy.2.ne
    rw [mul_div_mul_right p c hy_ne]
  rw [intervalIntegral.integral_congr_uIoo hcongr,
    integral_exp_sub_mul_intervalIntegral (-(r₁ * (p / c))) hr₂ T]

/-- Closed-form proportional-numerator integral over `(0, ∞)` for `0 < r₂`. -/
theorem measureReal_mul_lt_proportional_Ioi (r₁ r₂ p c : ℝ) (hr₂ : 0 < r₂) :
    1 - r₂ * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(r₁ * ((p * y) / (c * y))) - r₂ * y) =
      1 - Real.exp (-(r₁ * (p / c))) := by
  have hcongr : Set.EqOn
      (fun y : ℝ ↦ Real.exp (-(r₁ * ((p * y) / (c * y))) - r₂ * y))
      (fun y : ℝ ↦ Real.exp (-(r₁ * (p / c)) - r₂ * y)) (Set.Ioi 0) := by
    intro y hy
    dsimp only
    rw [mul_div_mul_right p c (ne_of_gt hy)]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_exp_sub_mul_Ioi (-(r₁ * (p / c))) hr₂]

private lemma measureReal_Ioo_expMeasure {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) :
    0 < (expMeasure r).real (Set.Ioo a b) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hdiff : Set.Ioo a b = Set.Ioi a \ Set.Ici b := by
    ext x; simp
  rw [hdiff, measureReal_sdiff (fun x hx ↦ lt_of_lt_of_le hab hx)
    measurableSet_Ici (measure_ne_top _ _),
    measureReal_Ici_eq_Ioi_expMeasure hr,
    TauCeti.Probability.measureReal_Ioi_expMeasure hr a,
    TauCeti.Probability.measureReal_Ioi_expMeasure hr b,
    ite_eq_left ha, ite_eq_left (ha.trans hab.le)]
  simp only [sub_pos, Real.exp_lt_exp]
  nlinarith

/-- Intended-domain non-vacuity witness for bivariate independent exponential linear-threshold
events: on `((expMeasure 2).prod (expMeasure 3))`, the event `{ω | ω.1 * (2 - ω.2) < 1}` has
non-trivial probability strictly inside `(0, 1)`. -/
theorem exists_exponentialThreshold_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : Ω → ℝ), IndepFun X Y P ∧ HasLaw X (expMeasure 2) P ∧ HasLaw Y (expMeasure 3) P ∧
        0 < P.real {ω | X ω * (2 - Y ω) < 1} ∧ P.real {ω | X ω * (2 - Y ω) < 1} < 1 := by
  let P : Measure (ℝ × ℝ) := (expMeasure 2).prod (expMeasure 3)
  have _ : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  have _ : IsProbabilityMeasure (expMeasure (3 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  have _ : IsProbabilityMeasure P := inferInstance
  have hmeas : MeasurableSet {ω : ℝ × ℝ | ω.1 * (2 - ω.2) < 1} :=
    measurableSet_lt (measurable_fst.mul (measurable_const.sub measurable_snd)) measurable_const
  have hX : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (expMeasure 2) P :=
    ⟨measurable_fst.aemeasurable, by simp [P]⟩
  have hY : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (expMeasure 3) P :=
    ⟨measurable_snd.aemeasurable, by simp [P]⟩
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, hX.map_eq, hY.map_eq]
    exact Measure.map_id
  refine ⟨ℝ × ℝ, inferInstance, P, inferInstance, Prod.fst, Prod.snd, hind, hX, hY, ?_, ?_⟩
  · have hsub : Set.Ioo (0 : ℝ) (1 / 4) ×ˢ Set.Ioo (0 : ℝ) 1 ⊆
        {ω : ℝ × ℝ | ω.1 * (2 - ω.2) < 1} := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      simp only [mem_Ioo, Set.mem_ofPred_eq] at hx hy ⊢
      have h2y : 2 - y ≤ 2 := by linarith
      have hmul : x * (2 - y) ≤ (1 / 4) * 2 :=
        mul_le_mul hx.2.le h2y (by linarith) (by norm_num)
      linarith
    refine lt_of_lt_of_le ?_ (measureReal_mono hsub (measure_ne_top P _))
    rw [measureReal_prod_prod]
    exact mul_pos (measureReal_Ioo_expMeasure (by norm_num) le_rfl (by norm_num))
      (measureReal_Ioo_expMeasure (by norm_num) le_rfl zero_lt_one)
  · have hsub : Set.Ioi (2 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1 ⊆
        {ω : ℝ × ℝ | ω.1 * (2 - ω.2) < 1}ᶜ := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      simp only [mem_Ioi, mem_Ioo, mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hx hy ⊢
      nlinarith
    have hcomp_pos : 0 < P.real {ω : ℝ × ℝ | ω.1 * (2 - ω.2) < 1}ᶜ := by
      refine lt_of_lt_of_le ?_ (measureReal_mono hsub (measure_ne_top P _))
      rw [measureReal_prod_prod, TauCeti.Probability.measureReal_Ioi_expMeasure (by norm_num) 2,
        ite_eq_left (by norm_num)]
      exact mul_pos (Real.exp_pos _)
        (measureReal_Ioo_expMeasure (by norm_num) le_rfl zero_lt_one)
    rw [measureReal_compl hmeas, probReal_univ] at hcomp_pos
    linarith

/-- Hypothesis-sharpness witness for the non-positive intercept regime: when `a ≤ 0` and `0 ≤ b`
(here `a = -1`, `b = 1`), the threshold event `{ω | X ω * (-1 - Y ω) < 1}` has probability `1`. -/
theorem exponentialThreshold_nonpos_intercept_sharpness {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {r₁ r₂ : ℝ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (expMeasure r₁) P)
    (hY : HasLaw Y (expMeasure r₂) P) :
    P.real {ω | X ω * (-1 - Y ω) < 1} = 1 := by
  have h := measureReal_mul_sub_lt_of_nonpos_of_nonneg (a := -1) (b := 1)
    hXY hX hY (by norm_num) (by norm_num) measurable_const (fun _ _ ↦ zero_lt_one)
  simpa using h

end ProbabilityTheory
