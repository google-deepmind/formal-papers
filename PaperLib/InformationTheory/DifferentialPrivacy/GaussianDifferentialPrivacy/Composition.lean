module

public import PaperLib.InformationTheory.DifferentialPrivacy.GaussianDifferentialPrivacy.Gaussian
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Adaptive Composition of Gaussian Differential Privacy

This module formalizes the binary Gaussian tensor tradeoff identity, two-step adaptive
semidirect-product composition via Gaussian quantile indicators and reduction to $\mathbb{R}^2$,
and inductive $k$-fold adaptive composition for Gaussian differential privacy:

1. **Binary Gaussian tensor identity**:
   `PaperLib.InformationTheory.tradeoff_prod_gaussianReal_one` establishes
   $T(\mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1),\, \mathcal{N}(\mu_1, 1) \otimes
   \mathcal{N}(\mu_2, 1))(\alpha) = G_{\sqrt{\mu_1^2 + \mu_2^2}}(\alpha)$ for all
   $\mu_1, \mu_2 \in \mathbb{R}$ and $\alpha \in [0, 1]$.
2. **Two-step adaptive semidirect-product composition**:
   `PaperLib.InformationTheory.compProd_tradeoff_ge_gaussianTradeoff` (and its raw-family and
   mechanism forms `PaperLib.InformationTheory.compProd_tradeoff_ge_gaussianTradeoff'`,
   `PaperLib.InformationTheory.IsGDP.compProd_kernel`, and
   `PaperLib.InformationTheory.IsGDP.compProd`) shows that if $T(P, Q) \ge G_{\mu_1}$ and
   $T(\kappa_1(x), \kappa_2(x)) \ge G_{\mu_2}$ for every $x \in X$ ($\mu_1, \mu_2 \ge 0$), then $T(P
   \otimes \kappa_1,\, Q \otimes \kappa_2) \ge G_{\sqrt{\mu_1^2 + \mu_2^2}}$ on $[0, 1]$.
3. **Inductive $k$-fold adaptive composition**:
   `PaperLib.InformationTheory.finSnocMeasurableEquiv`,
   `PaperLib.InformationTheory.adaptiveKernelCompose`, and
   `PaperLib.InformationTheory.adaptiveCompose` construct the $k$-step adaptive transcript measure
   on `Fin k → Y`, and
   `PaperLib.InformationTheory.adaptiveKernelCompose_tradeoff_ge_gaussianTradeoff`,
   `PaperLib.InformationTheory.adaptiveCompose_tradeoff_ge_gaussianTradeoff`,
   `PaperLib.InformationTheory.isGDP_adaptiveProcess`,
   `PaperLib.InformationTheory.IsGDP.adaptiveCompose`,
   `PaperLib.InformationTheory.isGDP_adaptiveCompose_gaussianScalar`, and
   `PaperLib.InformationTheory.isGDP_adaptiveCompose_gaussianMechanism` prove the Pythagorean
   privacy composition law $\mu = \sqrt{\sum_{i=0}^{k-1} \mu_i^2}$, paired with positive and
   negative sharpness witnesses on adaptive mechanisms.

## Main declarations

- `PaperLib.InformationTheory.tradeoff_prod_gaussianReal_one`: binary product Gaussian tradeoff
  formula $T(\mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1),\, \mathcal{N}(\mu_1, 1) \otimes
  \mathcal{N}(\mu_2, 1)) = G_{\sqrt{\mu_1^2 + \mu_2^2}}$.
- `PaperLib.InformationTheory.compProd_tradeoff_ge_gaussianTradeoff`,
  `PaperLib.InformationTheory.compProd_tradeoff_ge_gaussianTradeoff'`,
  `PaperLib.InformationTheory.IsGDP.compProd_kernel`, `PaperLib.InformationTheory.IsGDP.compProd`:
  two-step adaptive semidirect-product Gaussian tradeoff and $\mu$-GDP composition theorems.
- `PaperLib.InformationTheory.finSnocMeasurableEquiv`,
  `PaperLib.InformationTheory.adaptiveKernelCompose`, `PaperLib.InformationTheory.adaptiveCompose`:
  measurable prefix-append equivalence $(\mathrm{Fin}\,k \to Y) \times Y \simeq^m (\mathrm{Fin}\,(k
  + 1) \to Y)$ and inductive $k$-step adaptive composition of kernels and measurable mechanism
  families.
- `PaperLib.InformationTheory.adaptiveKernelCompose_tradeoff_ge_gaussianTradeoff`,
  `PaperLib.InformationTheory.adaptiveCompose_tradeoff_ge_gaussianTradeoff`,
  `PaperLib.InformationTheory.isGDP_adaptiveProcess`,
  `PaperLib.InformationTheory.IsGDP.adaptiveCompose`,
  `PaperLib.InformationTheory.isGDP_adaptiveCompose_gaussianScalar`,
  `PaperLib.InformationTheory.isGDP_adaptiveCompose_gaussianMechanism`,
  `PaperLib.InformationTheory.isDifferentiallyPrivate_adaptiveCompose_gaussianScalar`: inductive
  $k$-fold adaptive Gaussian differential privacy composition, adaptive scalar and multivariate
  Gaussian mechanisms, and $(\varepsilon, \delta)$-differential privacy conversion.
- `PaperLib.InformationTheory.boolAdaptiveTwoStepQuery`,
  `PaperLib.InformationTheory.isGDP_bool_adaptive_twoStep_gaussianScalar`,
  `PaperLib.InformationTheory.not_isGDP_bool_adaptive_twoStep_gaussianScalar_one`,
  `PaperLib.InformationTheory.isGDP_bool_const_kFold_gaussianScalar`: positive and negative
  sharpness witnesses for genuinely adaptive two-step and $k$-fold Gaussian mechanisms.

## References

* E Chen, Yang Cao, Yifei Ge, *Renyi Differential Privacy in the Shuffle Model: Enhanced
  Amplification Bounds*, arXiv:2401.04306 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

open InformationTheory

namespace PaperLib.InformationTheory

/-! ### Binary Gaussian product tradeoff identity and threshold test calibration -/

section BinaryGaussianTensor

private noncomputable def gaussianThresholdTest (a : ℝ) (z : ℝ) : ℝ :=
  if 1 - a < cdf (gaussianReal 0 1) z then 1 else 0

private lemma measurableSet_one_sub_lt_cdf_gaussianReal (a : ℝ) :
    MeasurableSet {z : ℝ | 1 - a < cdf (gaussianReal 0 1) z} :=
  measurableSet_lt measurable_const (monotone_cdf (gaussianReal 0 1)).measurable

private lemma gaussianThresholdTest_eq_indicator (a : ℝ) :
    gaussianThresholdTest a =
      {z : ℝ | 1 - a < cdf (gaussianReal 0 1) z}.indicator (1 : ℝ → ℝ) := by
  ext z
  simp [gaussianThresholdTest, Set.indicator_apply]

private lemma testPower_gaussianThresholdTest_zero {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    testPower (gaussianThresholdTest a) (gaussianReal 0 1) = a := by
  rw [gaussianThresholdTest_eq_indicator,
    testPower_indicator_one (measurableSet_one_sub_lt_cdf_gaussianReal a)]
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · have hEmpty : {z : ℝ | 1 - (0 : ℝ) < cdf (gaussianReal 0 1) z} = ∅ := by
      ext z
      simp only [sub_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z).le
    rw [hEmpty]
    simp
  · rcases eq_or_lt_of_le ha.2 with rfl | ha1
    · have hUniv : {z : ℝ | 1 - (1 : ℝ) < cdf (gaussianReal 0 1) z} = Set.univ := by
        ext z
        simp only [sub_self, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z
      rw [hUniv]
      simp
    · set t := stdNormalQuantile (1 - a)
      have ht_cdf : 1 - a = cdf (gaussianReal 0 1) t :=
        (cdf_gaussianReal_stdNormalQuantile (sub_pos.mpr ha1) (sub_lt_self 1 ha0)).symm
      have hSet : {z : ℝ | 1 - a < cdf (gaussianReal 0 1) z} = Ioi t := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_Ioi, ht_cdf]
        exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt
      rw [hSet, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero t]
      simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg, ← ht_cdf]
      ring

private lemma one_sub_testPower_gaussianThresholdTest (m : ℝ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    1 - testPower (gaussianThresholdTest a) (gaussianReal m 1) = gaussianTradeoff m a := by
  rw [gaussianThresholdTest_eq_indicator,
    testPower_indicator_one (measurableSet_one_sub_lt_cdf_gaussianReal a)]
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · have hEmpty : {z : ℝ | 1 - (0 : ℝ) < cdf (gaussianReal 0 1) z} = ∅ := by
      ext z
      simp only [sub_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z).le
    rw [hEmpty]
    simp
  · rcases eq_or_lt_of_le ha.2 with rfl | ha1
    · have hUniv : {z : ℝ | 1 - (1 : ℝ) < cdf (gaussianReal 0 1) z} = Set.univ := by
        ext z
        simp only [sub_self, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z
      rw [hUniv]
      simp
    · set t := stdNormalQuantile (1 - a)
      have ht_cdf : 1 - a = cdf (gaussianReal 0 1) t :=
        (cdf_gaussianReal_stdNormalQuantile (sub_pos.mpr ha1) (sub_lt_self 1 ha0)).symm
      have hSet : {z : ℝ | 1 - a < cdf (gaussianReal 0 1) z} = Ioi t := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_Ioi, ht_cdf]
        exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt
      rw [hSet, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m one_ne_zero t]
      simp only [NNReal.coe_one, Real.sqrt_one, div_one]
      rw [show m - t = -(t - m) by ring, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
        gaussianTradeoff_eq_cdf_of_mem_Ioo m ⟨ha0, ha1⟩]
      ring

private lemma prod_gaussianReal_one_eq_map_finTwo (m₁ m₂ : ℝ) :
    ((gaussianReal m₁ 1).prod (gaussianReal m₂ 1)).map
        (MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) =
      multivariateGaussian (WithLp.toLp 2 ![m₁, m₂]) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let e₁ : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) := MeasurableEquiv.finTwoArrow.symm
  let e₂ : (Fin 2 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
  have hcomp : ((gaussianReal m₁ 1).prod (gaussianReal m₂ 1)).map (e₁.trans e₂) =
      (((gaussianReal m₁ 1).prod (gaussianReal m₂ 1)).map e₁).map e₂ :=
    (Measure.map_map e₂.measurable e₁.measurable).symm
  have hfin : ((gaussianReal m₁ 1).prod (gaussianReal m₂ 1)).map e₁ =
      Measure.pi ![gaussianReal m₁ 1, gaussianReal m₂ 1] := by
    have hmp := measurePreserving_finTwoArrow_vec (gaussianReal m₁ 1) (gaussianReal m₂ 1)
    rw [← hmp.map_eq, Measure.map_map e₁.measurable MeasurableEquiv.finTwoArrow.measurable]
    have hid : (⇑e₁ ∘ ⇑(MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)) = id := by
      ext x i
      exact congr_fun (MeasurableEquiv.finTwoArrow.symm_apply_apply x) i
    rw [hid, Measure.map_id]
  have hpi : (Measure.pi ![gaussianReal m₁ 1, gaussianReal m₂ 1] : Measure (Fin 2 → ℝ)) =
      Measure.pi fun i : Fin 2 ↦ gaussianReal ((WithLp.toLp 2 ![m₁, m₂]) i) 1 := by
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [hcomp, hfin, hpi]
  exact (TauCeti.Probability.multivariateGaussian_one_eq_map_pi (WithLp.toLp 2 ![m₁, m₂])).symm

/-- **Binary Gaussian tensor tradeoff identity**: for all means $\mu_1, \mu_2 \in \mathbb{R}$ and
every significance level $\alpha \in [0, 1]$,
$$T\bigl(\mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1),\,
  \mathcal{N}(\mu_1, 1) \otimes \mathcal{N}(\mu_2, 1)\bigr)(\alpha)
  = G_{\sqrt{\mu_1^2 + \mu_2^2}}(\alpha).$$ -/
theorem tradeoff_prod_gaussianReal_one (μ₁ μ₂ : ℝ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    tradeoff ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal μ₁ 1).prod (gaussianReal μ₂ 1)) α =
      gaussianTradeoff √(μ₁ ^ 2 + μ₂ ^ 2) α := by
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmap := tradeoff_map_measurableEquiv ((gaussianReal 0 1).prod (gaussianReal 0 1))
    ((gaussianReal μ₁ 1).prod (gaussianReal μ₂ 1)) e α
  rw [← hmap, prod_gaussianReal_one_eq_map_finTwo 0 0, prod_gaussianReal_one_eq_map_finTwo μ₁ μ₂]
  have hzero : WithLp.toLp 2 ![0, 0] = (0 : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> rfl
  have hcov : (1 : Matrix (Fin 2) (Fin 2) ℝ) = ((1 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp
  rw [hzero, hcov, tradeoff_multivariateGaussian_smul_one _ _ zero_lt_one hα]
  congr 1
  have hnorm : ‖WithLp.toLp 2 ![μ₁, μ₂] - (0 : EuclideanSpace ℝ (Fin 2))‖ = √(μ₁ ^ 2 + μ₂ ^ 2) := by
    rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  rw [hnorm, div_one]

end BinaryGaussianTensor

/-! ### Two-step adaptive semidirect-product composition -/

section TwoStepAdaptiveComposition

/-- **Two-step adaptive semidirect-product Gaussian composition**: if $P, Q$ are probability
measures on $X$ with $T(P, Q) \ge G_{\mu_1}$ ($\mu_1 \ge 0$) and $\kappa_1, \kappa_2$ are Markov
kernels from $X$ to $Y$ with $T(\kappa_1(x), \kappa_2(x)) \ge G_{\mu_2}$ for every $x \in X$
($\mu_2 \ge 0$), then on $X \times Y$,
$$T(P \otimes \kappa_1,\, Q \otimes \kappa_2)(\alpha) \ge G_{\sqrt{\mu_1^2 + \mu_2^2}}(\alpha)
  \qquad (\forall \alpha \in [0, 1]).$$ -/
theorem compProd_tradeoff_ge_gaussianTradeoff {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ₁ κ₂ : Kernel X Y) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {μ₁ μ₂ : ℝ} (_ : 0 ≤ μ₁) (_ : 0 ≤ μ₂)
    (hPQ : ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeoff μ₁ α ≤ tradeoff P Q α)
    (hκ : ∀ x, ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeoff μ₂ α ≤ tradeoff (κ₁ x) (κ₂ x) α) :
    ∀ α ∈ Icc (0 : ℝ) 1,
      gaussianTradeoff √(μ₁ ^ 2 + μ₂ ^ 2) α ≤ tradeoff (P.compProd κ₁) (Q.compProd κ₂) α := by
  intro α hα
  rw [tradeoff_def]
  refine le_csInf ⟨1, 0, ⟨isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, by simpa using hα.1⟩,
      by simp⟩ ?_
  rintro _ ⟨φ, ⟨hφ, hφP⟩, rfl⟩
  let α₁ : X → ℝ := fun x ↦ testPower (fun y ↦ φ (x, y)) (κ₁ x)
  have hα₁_meas : Measurable α₁ := by
    simp_rw [α₁, testPower_def]
    exact hφ.measurable.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hφx : ∀ x : X, IsRandomizedTest (fun y ↦ φ (x, y)) := fun x ↦
    isRandomizedTest_iff.mpr ⟨hφ.measurable.comp measurable_prodMk_left, fun y ↦ hφ.mem_Icc (x, y)⟩
  have hα₁_mem : ∀ x : X, α₁ x ∈ Icc (0 : ℝ) 1 := fun x ↦ (hφx x).testPower_mem_Icc (κ₁ x)
  have hκ_pt : ∀ x : X, gaussianTradeoff μ₂ (α₁ x) ≤ 1 - ∫ y, φ (x, y) ∂(κ₂ x) := fun x ↦ by
    have htr := hκ x (α₁ x) (hα₁_mem x)
    have hle := tradeoff_le_one_sub_testPower (κ₁ x) (κ₂ x) (hφx x) (le_rfl : α₁ x ≤ α₁ x)
    exact htr.trans (by simpa [testPower_def] using hle)
  let θ : X × ℝ → ℝ := fun p ↦ gaussianThresholdTest (α₁ p.1) p.2
  have hθ_meas : Measurable θ := by
    have hm : MeasurableSet {p : X × ℝ | 1 - α₁ p.1 < cdf (gaussianReal 0 1) p.2} :=
      measurableSet_lt (measurable_const.sub (hα₁_meas.comp measurable_fst))
        ((monotone_cdf (gaussianReal 0 1)).measurable.comp measurable_snd)
    exact Measurable.ite hm measurable_const measurable_const
  have hθ : IsRandomizedTest θ := isRandomizedTest_iff.mpr ⟨hθ_meas, fun p ↦ by
    dsimp only [θ, gaussianThresholdTest]
    split_ifs <;> norm_num⟩
  have hθ_P_inner : ∀ x : X, ∫ z₂, θ (x, z₂) ∂(gaussianReal 0 1) = α₁ x := fun x ↦ by
    rw [← testPower_def]
    exact testPower_gaussianThresholdTest_zero (hα₁_mem x)
  have hθ_Q_inner : ∀ x : X,
      1 - ∫ z₂, θ (x, z₂) ∂(gaussianReal μ₂ 1) = gaussianTradeoff μ₂ (α₁ x) := fun x ↦ by
    rw [← testPower_def]
    exact one_sub_testPower_gaussianThresholdTest μ₂ (hα₁_mem x)
  let α₀ : ℝ → ℝ := fun z₂ ↦ testPower (fun x ↦ θ (x, z₂)) P
  have hα₀_meas : Measurable α₀ := by
    simp_rw [α₀, testPower_def]
    exact hθ.measurable.stronglyMeasurable.integral_prod_left'.measurable
  have hθz : ∀ z₂ : ℝ, IsRandomizedTest (fun x ↦ θ (x, z₂)) := fun z₂ ↦
    isRandomizedTest_iff.mpr
      ⟨hθ.measurable.comp measurable_prodMk_right, fun x ↦ hθ.mem_Icc (x, z₂)⟩
  have hα₀_mem : ∀ z₂ : ℝ, α₀ z₂ ∈ Icc (0 : ℝ) 1 := fun z₂ ↦ (hθz z₂).testPower_mem_Icc P
  have hPQ_pt : ∀ z₂ : ℝ, gaussianTradeoff μ₁ (α₀ z₂) ≤ 1 - ∫ x, θ (x, z₂) ∂Q := fun z₂ ↦ by
    have htr := hPQ (α₀ z₂) (hα₀_mem z₂)
    have hle := tradeoff_le_one_sub_testPower P Q (hθz z₂) (le_rfl : α₀ z₂ ≤ α₀ z₂)
    exact htr.trans (by simpa [testPower_def] using hle)
  let ψ : ℝ × ℝ → ℝ := fun p ↦ gaussianThresholdTest (α₀ p.2) p.1
  have hψ_meas : Measurable ψ := by
    have hm : MeasurableSet {p : ℝ × ℝ | 1 - α₀ p.2 < cdf (gaussianReal 0 1) p.1} :=
      measurableSet_lt (measurable_const.sub (hα₀_meas.comp measurable_snd))
        ((monotone_cdf (gaussianReal 0 1)).measurable.comp measurable_fst)
    exact Measurable.ite hm measurable_const measurable_const
  have hψ : IsRandomizedTest ψ := isRandomizedTest_iff.mpr ⟨hψ_meas, fun p ↦ by
    dsimp only [ψ, gaussianThresholdTest]
    split_ifs <;> norm_num⟩
  have hψ_P_inner : ∀ z₂ : ℝ, ∫ z₁, ψ (z₁, z₂) ∂(gaussianReal 0 1) = α₀ z₂ := fun z₂ ↦ by
    rw [← testPower_def]
    exact testPower_gaussianThresholdTest_zero (hα₀_mem z₂)
  have hψ_Q_inner : ∀ z₂ : ℝ,
      1 - ∫ z₁, ψ (z₁, z₂) ∂(gaussianReal μ₁ 1) = gaussianTradeoff μ₁ (α₀ z₂) := fun z₂ ↦ by
    rw [← testPower_def]
    exact one_sub_testPower_gaussianThresholdTest μ₁ (hα₀_mem z₂)
  have hψP : testPower ψ ((gaussianReal 0 1).prod (gaussianReal 0 1)) ≤ α := by
    calc
      testPower ψ ((gaussianReal 0 1).prod (gaussianReal 0 1))
        = ∫ p, ψ p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := testPower_def _ _
      _ = ∫ z₂, ∫ z₁, ψ (z₁, z₂) ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) :=
          integral_prod_symm ψ (hψ.integrable _)
      _ = ∫ z₂, ∫ x, θ (x, z₂) ∂P ∂(gaussianReal 0 1) := by
          simp_rw [hψ_P_inner, α₀, testPower_def]
      _ = ∫ p, θ p ∂(P.prod (gaussianReal 0 1)) :=
          (integral_prod_symm θ (hθ.integrable _)).symm
      _ = ∫ x, ∫ z₂, θ (x, z₂) ∂(gaussianReal 0 1) ∂P :=
          integral_prod θ (hθ.integrable _)
      _ = ∫ x, α₁ x ∂P := by simp_rw [hθ_P_inner]
      _ = ∫ x, ∫ y, φ (x, y) ∂(κ₁ x) ∂P := by simp_rw [α₁, testPower_def]
      _ = ∫ p, φ p ∂(P.compProd κ₁) := (Measure.integral_compProd (hφ.integrable _)).symm
      _ = testPower φ (P.compProd κ₁) := (testPower_def _ _).symm
      _ ≤ α := hφP
  have hint_ψQ : Integrable (fun z₂ ↦ ∫ z₁, ψ (z₁, z₂) ∂(gaussianReal μ₁ 1)) (gaussianReal μ₂ 1) :=
    (hψ.integrable ((gaussianReal μ₁ 1).prod (gaussianReal μ₂ 1))).integral_prod_right
  have hint_θQ_right : Integrable (fun z₂ ↦ ∫ x, θ (x, z₂) ∂Q) (gaussianReal μ₂ 1) :=
    (hθ.integrable (Q.prod (gaussianReal μ₂ 1))).integral_prod_right
  have hint_θQ_left : Integrable (fun x ↦ ∫ z₂, θ (x, z₂) ∂(gaussianReal μ₂ 1)) Q :=
    (hθ.integrable (Q.prod (gaussianReal μ₂ 1))).integral_prod_left
  have hint_φQ : Integrable (fun x ↦ ∫ y, φ (x, y) ∂(κ₂ x)) Q :=
    (hφ.integrable (Q.compProd κ₂)).integral_compProd
  have hstep1 : 1 - testPower ψ ((gaussianReal μ₁ 1).prod (gaussianReal μ₂ 1)) ≤
      1 - testPower θ (Q.prod (gaussianReal μ₂ 1)) := by
    rw [testPower_def, integral_prod_symm ψ (hψ.integrable _)]
    have h1 : 1 - ∫ z₂, ∫ z₁, ψ (z₁, z₂) ∂(gaussianReal μ₁ 1) ∂(gaussianReal μ₂ 1) =
        ∫ z₂, (1 - ∫ z₁, ψ (z₁, z₂) ∂(gaussianReal μ₁ 1)) ∂(gaussianReal μ₂ 1) := by
      rw [integral_sub (integrable_const 1) hint_ψQ, integral_const, probReal_univ, smul_eq_mul,
        mul_one]
    have h2 : 1 - testPower θ (Q.prod (gaussianReal μ₂ 1)) =
        ∫ z₂, (1 - ∫ x, θ (x, z₂) ∂Q) ∂(gaussianReal μ₂ 1) := by
      rw [testPower_def, integral_prod_symm θ (hθ.integrable _),
        integral_sub (integrable_const 1) hint_θQ_right, integral_const, probReal_univ,
        smul_eq_mul, mul_one]
    rw [h1, h2]
    refine integral_mono ((integrable_const 1).sub hint_ψQ) ((integrable_const 1).sub hint_θQ_right)
      fun z₂ ↦ ?_
    rw [hψ_Q_inner z₂]
    exact hPQ_pt z₂
  have hstep2 : 1 - testPower θ (Q.prod (gaussianReal μ₂ 1)) ≤ 1 - testPower φ (Q.compProd κ₂) := by
    have h1 : 1 - testPower θ (Q.prod (gaussianReal μ₂ 1)) =
        ∫ x, (1 - ∫ z₂, θ (x, z₂) ∂(gaussianReal μ₂ 1)) ∂Q := by
      rw [testPower_def, integral_prod θ (hθ.integrable _),
        integral_sub (integrable_const 1) hint_θQ_left, integral_const, probReal_univ, smul_eq_mul,
        mul_one]
    have h2 : 1 - testPower φ (Q.compProd κ₂) = ∫ x, (1 - ∫ y, φ (x, y) ∂(κ₂ x)) ∂Q := by
      rw [testPower_def, Measure.integral_compProd (hφ.integrable _),
        integral_sub (integrable_const 1) hint_φQ, integral_const, probReal_univ, smul_eq_mul,
        mul_one]
    rw [h1, h2]
    refine integral_mono ((integrable_const 1).sub hint_θQ_left) ((integrable_const 1).sub hint_φQ)
      fun x ↦ ?_
    rw [hθ_Q_inner x]
    exact hκ_pt x
  have hmain := tradeoff_le_one_sub_testPower ((gaussianReal 0 1).prod (gaussianReal 0 1))
    ((gaussianReal μ₁ 1).prod (gaussianReal μ₂ 1)) hψ hψP
  rw [tradeoff_prod_gaussianReal_one μ₁ μ₂ hα] at hmain
  exact hmain.trans (hstep1.trans hstep2)

/-- Convenient wrapper of `PaperLib.InformationTheory.compProd_tradeoff_ge_gaussianTradeoff` for raw
measurable families $\kappa_1, \kappa_2 : X \to \mathrm{Measure}\,Y$ of probability measures. -/
theorem compProd_tradeoff_ge_gaussianTradeoff' {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {κ₁ κ₂ : X → Measure Y} (hκ₁ : Measurable κ₁) (hκ₂ : Measurable κ₂)
    (hProb₁ : ∀ x, IsProbabilityMeasure (κ₁ x)) (hProb₂ : ∀ x, IsProbabilityMeasure (κ₂ x))
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (hPQ : ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeoff μ₁ α ≤ tradeoff P Q α)
    (hκ : ∀ x, ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeoff μ₂ α ≤ tradeoff (κ₁ x) (κ₂ x) α) :
    ∀ α ∈ Icc (0 : ℝ) 1,
      gaussianTradeoff √(μ₁ ^ 2 + μ₂ ^ 2) α ≤
        tradeoff (P.compProd ⟨κ₁, hκ₁⟩) (Q.compProd ⟨κ₂, hκ₂⟩) α := by
  have hm₁ : IsMarkovKernel ⟨κ₁, hκ₁⟩ := ⟨hProb₁⟩
  have hm₂ : IsMarkovKernel ⟨κ₂, hκ₂⟩ := ⟨hProb₂⟩
  exact compProd_tradeoff_ge_gaussianTradeoff P Q ⟨κ₁, hκ₁⟩ ⟨κ₂, hκ₂⟩ hμ₁ hμ₂ hPQ hκ

/-- **Two-step adaptive $\mu$-GDP composition (kernel form)**: if $M_1$ is $\mu_1$-GDP and
$M_2$ is a Markov-kernel mechanism such that $S \mapsto M_2(S)(y_1)$ is $\mu_2$-GDP for every
first-stage output $y_1 \in Y_1$, then the adaptive pair $S \mapsto M_1(S) \otimes M_2(S)$ is
$\sqrt{\mu_1^2 + \mu_2^2}$-GDP. -/
theorem IsGDP.compProd_kernel {Z Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {n : ℕ}
    {μ₁ μ₂ : ℝ} {M₁ : (Fin n → Z) → Measure Y₁} [∀ S, IsProbabilityMeasure (M₁ S)]
    {M₂ : (Fin n → Z) → Kernel Y₁ Y₂} [∀ S, IsMarkovKernel (M₂ S)]
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (h₁ : IsGDP μ₁ M₁) (h₂ : ∀ y₁ : Y₁, IsGDP μ₂ (fun S ↦ M₂ S y₁)) :
    IsGDP √(μ₁ ^ 2 + μ₂ ^ 2) (fun S ↦ (M₁ S).compProd (M₂ S)) := by
  refine isGDP_iff.mpr fun S S' hAdj ↦ compProd_tradeoff_ge_gaussianTradeoff (M₁ S) (M₁ S')
    (M₂ S) (M₂ S') hμ₁ hμ₂ ((isGDP_iff.mp h₁) hAdj) fun y₁ ↦ (isGDP_iff.mp (h₂ y₁)) hAdj

/-- **Two-step adaptive $\mu$-GDP composition (raw measurable family form)**: if $M_1$ is
$\mu_1$-GDP and $M_2(y_1)$ is $\mu_2$-GDP for every first-stage output $y_1 \in Y_1$ with
$y_1 \mapsto M_2(y_1, S)$ measurable for each dataset $S$, then
$S \mapsto M_1(S) \otimes M_2(\cdot, S)$ is $\sqrt{\mu_1^2 + \mu_2^2}$-GDP. -/
theorem IsGDP.compProd {Z Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {n : ℕ}
    {μ₁ μ₂ : ℝ} {M₁ : (Fin n → Z) → Measure Y₁} [∀ S, IsProbabilityMeasure (M₁ S)]
    {M₂ : Y₁ → (Fin n → Z) → Measure Y₂}
    (hM₂ : ∀ S, Measurable (fun y₁ ↦ M₂ y₁ S))
    (hProb₂ : ∀ y₁ S, IsProbabilityMeasure (M₂ y₁ S))
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (h₁ : IsGDP μ₁ M₁) (h₂ : ∀ y₁ : Y₁, IsGDP μ₂ (M₂ y₁)) :
    IsGDP √(μ₁ ^ 2 + μ₂ ^ 2) (fun S ↦ (M₁ S).compProd ⟨fun y₁ ↦ M₂ y₁ S, hM₂ S⟩) := by
  refine isGDP_iff.mpr fun S S' hAdj ↦ compProd_tradeoff_ge_gaussianTradeoff' (M₁ S) (M₁ S')
    (hM₂ S) (hM₂ S') (fun y₁ ↦ hProb₂ y₁ S) (fun y₁ ↦ hProb₂ y₁ S') hμ₁ hμ₂
    ((isGDP_iff.mp h₁) hAdj) fun y₁ ↦ (isGDP_iff.mp (h₂ y₁)) hAdj

end TwoStepAdaptiveComposition

/-! ### Inductive $k$-fold adaptive composition -/

section KFoldAdaptiveComposition

/-- Measurable equivalence $(\mathrm{Fin}\,k \to Y) \times Y \simeq^m (\mathrm{Fin}\,(k + 1) \to Y)$
given by appending a new outcome via `Fin.snoc` and splitting via `(Fin.init ·, · (Fin.last k))`. -/
@[expose] def finSnocMeasurableEquiv (Y : Type*) [MeasurableSpace Y] (k : ℕ) :
    (Fin k → Y) × Y ≃ᵐ (Fin (k + 1) → Y) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last k))
  left_inv p := by
    cases p with
    | mk h y =>
      refine Prod.ext ?_ ?_
      · simp
      · simp
  right_inv f := Fin.snoc_init_self f
  measurable_toFun := by
    rw [measurable_pi_iff]
    intro i
    cases i using Fin.lastCases with
    | last => simpa using measurable_snd
    | cast j =>
      convert (measurable_pi_apply j).comp measurable_fst using 1
      funext p
      exact Fin.snoc_castSucc (α := fun _ ↦ Y) p.2 p.1 j
  measurable_invFun :=
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castSucc j)).prodMk
      (measurable_pi_apply (Fin.last k))

/-- Forward evaluation of `PaperLib.InformationTheory.finSnocMeasurableEquiv`. -/
@[simp, grind =] lemma finSnocMeasurableEquiv_apply {Y : Type*} [MeasurableSpace Y] (k : ℕ)
    (p : (Fin k → Y) × Y) :
    finSnocMeasurableEquiv Y k p = Fin.snoc p.1 p.2 := (rfl)

/-- Inverse evaluation of `PaperLib.InformationTheory.finSnocMeasurableEquiv`. -/
@[simp, grind =] lemma finSnocMeasurableEquiv_symm_apply {Y : Type*} [MeasurableSpace Y] (k : ℕ)
    (f : Fin (k + 1) → Y) :
    (finSnocMeasurableEquiv Y k).symm f = (Fin.init f, f (Fin.last k)) := (rfl)

/-- Inductive $k$-step adaptive composition of a dependent sequence of Markov kernels
$\kappa_i : (\mathrm{Fin}\,i \to Y) \to \mathrm{Measure}\,Y$ into a joint transcript measure on
$\mathrm{Fin}\,k \to Y$. -/
noncomputable def adaptiveKernelCompose {Y : Type*} [MeasurableSpace Y] :
    (k : ℕ) → ((i : Fin k) → Kernel (Fin i → Y) Y) → Measure (Fin k → Y)
  | 0, _ => Measure.dirac Fin.elim0
  | k + 1, κ =>
    ((adaptiveKernelCompose k fun i : Fin k ↦ κ i.castSucc).compProd (κ (Fin.last k))).map
      (finSnocMeasurableEquiv Y k)

/-- Base case $k = 0$ for `PaperLib.InformationTheory.adaptiveKernelCompose`. -/
@[simp, grind =] lemma adaptiveKernelCompose_zero {Y : Type*} [MeasurableSpace Y]
    (κ : (i : Fin 0) → Kernel (Fin i → Y) Y) :
    adaptiveKernelCompose 0 κ = Measure.dirac Fin.elim0 := (rfl)

/-- Inductive step $k + 1$ for `PaperLib.InformationTheory.adaptiveKernelCompose`. -/
@[simp, grind =] lemma adaptiveKernelCompose_succ {Y : Type*} [MeasurableSpace Y] (k : ℕ)
    (κ : (i : Fin (k + 1)) → Kernel (Fin i → Y) Y) :
    adaptiveKernelCompose (k + 1) κ =
      ((adaptiveKernelCompose k fun i : Fin k ↦ κ i.castSucc).compProd (κ (Fin.last k))).map
        (finSnocMeasurableEquiv Y k) := (rfl)

/-- The $k$-step adaptive kernel composition of Markov kernels is a probability measure. -/
instance isProbabilityMeasure_adaptiveKernelCompose {Y : Type*} [MeasurableSpace Y]
    (k : ℕ) (κ : (i : Fin k) → Kernel (Fin i → Y) Y) [∀ i, IsMarkovKernel (κ i)] :
    IsProbabilityMeasure (adaptiveKernelCompose k κ) := by
  induction k with
  | zero =>
    rw [adaptiveKernelCompose_zero]
    infer_instance
  | succ k ih =>
    rw [adaptiveKernelCompose_succ]
    have hPrev : IsProbabilityMeasure (adaptiveKernelCompose k fun i : Fin k ↦ κ i.castSucc) :=
      ih fun i ↦ κ i.castSucc
    infer_instance

/-- Inductive $k$-step adaptive composition of raw measurable families
$\kappa_i : (\mathrm{Fin}\,i \to Y) \to \mathrm{Measure}\,Y$ into a joint transcript measure on
$\mathrm{Fin}\,k \to Y$. -/
noncomputable def adaptiveCompose {Y : Type*} [MeasurableSpace Y] (k : ℕ)
    (κ : (i : Fin k) → (Fin i → Y) → Measure Y) (hκ : ∀ i, Measurable (κ i)) :
    Measure (Fin k → Y) :=
  adaptiveKernelCompose k fun i ↦ ⟨κ i, hκ i⟩

/-- Definitional unfolding of `PaperLib.InformationTheory.adaptiveCompose` into
`PaperLib.InformationTheory.adaptiveKernelCompose`. -/
lemma adaptiveCompose_def {Y : Type*} [MeasurableSpace Y] (k : ℕ)
    (κ : (i : Fin k) → (Fin i → Y) → Measure Y) (hκ : ∀ i, Measurable (κ i)) :
    adaptiveCompose k κ hκ = adaptiveKernelCompose k fun i ↦ ⟨κ i, hκ i⟩ := (rfl)

/-- Base case $k = 0$ for `PaperLib.InformationTheory.adaptiveCompose`. -/
@[simp, grind =] lemma adaptiveCompose_zero {Y : Type*} [MeasurableSpace Y]
    (κ : (i : Fin 0) → (Fin i → Y) → Measure Y) (hκ : ∀ i, Measurable (κ i)) :
    adaptiveCompose 0 κ hκ = Measure.dirac Fin.elim0 := (rfl)

/-- Inductive step $k + 1$ for `PaperLib.InformationTheory.adaptiveCompose`. -/
@[simp, grind =] lemma adaptiveCompose_succ {Y : Type*} [MeasurableSpace Y] (k : ℕ)
    (κ : (i : Fin (k + 1)) → (Fin i → Y) → Measure Y) (hκ : ∀ i, Measurable (κ i)) :
    adaptiveCompose (k + 1) κ hκ =
      ((adaptiveCompose k (fun i : Fin k ↦ κ i.castSucc) (fun i ↦ hκ i.castSucc)).compProd
        ⟨κ (Fin.last k), hκ (Fin.last k)⟩).map (finSnocMeasurableEquiv Y k) := (rfl)

/-- The $k$-step adaptive composition of measurable probability-measure families is a probability
measure. -/
lemma isProbabilityMeasure_adaptiveCompose {Y : Type*} [MeasurableSpace Y] (k : ℕ)
    (κ : (i : Fin k) → (Fin i → Y) → Measure Y) (hκ : ∀ i, Measurable (κ i))
    (hProb : ∀ i h, IsProbabilityMeasure (κ i h)) :
    IsProbabilityMeasure (adaptiveCompose k κ hκ) := by
  have hMarkov : ∀ i : Fin k, IsMarkovKernel ⟨κ i, hκ i⟩ := fun i ↦ ⟨hProb i⟩
  rw [adaptiveCompose_def]
  infer_instance

/-- **Inductive $k$-fold adaptive Gaussian composition (kernel form)**: if $\kappa_1, \kappa_2$
are sequences of Markov kernels satisfying $T(\kappa_{1, i}(h), \kappa_{2, i}(h)) \ge G_{\mu_i}$
($\mu_i \ge 0$) for every step $i < k$ and history $h : \mathrm{Fin}\,i \to Y$, then their
$k$-step adaptive transcript measures satisfy
$$T(\mathrm{adaptiveKernelCompose}\,k\,\kappa_1,\,
  \mathrm{adaptiveKernelCompose}\,k\,\kappa_2)(\alpha)
  \ge G_{\sqrt{\sum_{i=0}^{k-1} \mu_i^2}}(\alpha) \qquad (\forall \alpha \in [0, 1]).$$ -/
theorem adaptiveKernelCompose_tradeoff_ge_gaussianTradeoff {Y : Type*} [MeasurableSpace Y]
    (k : ℕ) (κ₁ κ₂ : (i : Fin k) → Kernel (Fin i → Y) Y)
    [∀ i, IsMarkovKernel (κ₁ i)] [∀ i, IsMarkovKernel (κ₂ i)]
    {μ : Fin k → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (hκ : ∀ i h, ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeoff (μ i) α ≤ tradeoff (κ₁ i h) (κ₂ i h) α) :
    ∀ α ∈ Icc (0 : ℝ) 1,
      gaussianTradeoff √(∑ i : Fin k, (μ i) ^ 2) α ≤
        tradeoff (adaptiveKernelCompose k κ₁) (adaptiveKernelCompose k κ₂) α := by
  induction k with
  | zero =>
    intro α hα
    simp [tradeoff_self _ hα, gaussianTradeoff_zero_left hα]
  | succ k ih =>
    intro α hα
    let κ₁' : (i : Fin k) → Kernel (Fin i → Y) Y := fun i ↦ κ₁ i.castSucc
    let κ₂' : (i : Fin k) → Kernel (Fin i → Y) Y := fun i ↦ κ₂ i.castSucc
    let μ' : Fin k → ℝ := fun i ↦ μ i.castSucc
    have ih' := ih κ₁' κ₂' (fun i ↦ hμ i.castSucc) (fun i h ↦ hκ i.castSucc h)
    have hP₁ : IsProbabilityMeasure (adaptiveKernelCompose k κ₁') := inferInstance
    have hP₂ : IsProbabilityMeasure (adaptiveKernelCompose k κ₂') := inferInstance
    have hcomp := compProd_tradeoff_ge_gaussianTradeoff
      (adaptiveKernelCompose k κ₁') (adaptiveKernelCompose k κ₂')
      (κ₁ (Fin.last k)) (κ₂ (Fin.last k))
      (Real.sqrt_nonneg _) (hμ (Fin.last k)) ih' (fun h ↦ hκ (Fin.last k) h) α hα
    have hsum : √(∑ i : Fin k, (μ i.castSucc) ^ 2) ^ 2 + (μ (Fin.last k)) ^ 2 =
        ∑ i : Fin (k + 1), (μ i) ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), Fin.sum_univ_castSucc]
    rw [hsum] at hcomp
    rwa [adaptiveKernelCompose_succ, adaptiveKernelCompose_succ,
      tradeoff_map_measurableEquiv _ _ (finSnocMeasurableEquiv Y k) α]

/-- **Inductive $k$-fold adaptive Gaussian composition (raw measurable family form)**. -/
theorem adaptiveCompose_tradeoff_ge_gaussianTradeoff {Y : Type*} [MeasurableSpace Y]
    (k : ℕ) (κ₁ κ₂ : (i : Fin k) → (Fin i → Y) → Measure Y)
    (hκ₁ : ∀ i, Measurable (κ₁ i)) (hκ₂ : ∀ i, Measurable (κ₂ i))
    (hProb₁ : ∀ i h, IsProbabilityMeasure (κ₁ i h))
    (hProb₂ : ∀ i h, IsProbabilityMeasure (κ₂ i h))
    {μ : Fin k → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (hκ : ∀ i h, ∀ α ∈ Icc (0 : ℝ) 1, gaussianTradeoff (μ i) α ≤ tradeoff (κ₁ i h) (κ₂ i h) α) :
    ∀ α ∈ Icc (0 : ℝ) 1,
      gaussianTradeoff √(∑ i : Fin k, (μ i) ^ 2) α ≤
        tradeoff (adaptiveCompose k κ₁ hκ₁) (adaptiveCompose k κ₂ hκ₂) α := by
  have hm₁ : ∀ i, IsMarkovKernel ⟨κ₁ i, hκ₁ i⟩ := fun i ↦ ⟨hProb₁ i⟩
  have hm₂ : ∀ i, IsMarkovKernel ⟨κ₂ i, hκ₂ i⟩ := fun i ↦ ⟨hProb₂ i⟩
  exact adaptiveKernelCompose_tradeoff_ge_gaussianTradeoff k
    (fun i ↦ ⟨κ₁ i, hκ₁ i⟩) (fun i ↦ ⟨κ₂ i, hκ₂ i⟩) hμ hκ

/-- **$k$-fold adaptive $\mu$-GDP composition (kernel form)**: if $M$ is an adaptive sequence of
Markov-kernel mechanisms such that $S \mapsto M_i(S)(h)$ is $\mu_i$-GDP ($\mu_i \ge 0$) for every
step $i < k$ and every history $h : \mathrm{Fin}\,i \to Y$, then the $k$-step adaptive transcript
mechanism $S \mapsto \mathrm{adaptiveKernelCompose}\,k\,(fun\,i \mapsto M_i(S))$ is
$\sqrt{\sum_{i=0}^{k-1} \mu_i^2}$-GDP. -/
theorem isGDP_adaptiveProcess {Z Y : Type*} [MeasurableSpace Y] {n k : ℕ}
    (M : (i : Fin k) → (Fin n → Z) → Kernel (Fin i → Y) Y)
    [∀ i S, IsMarkovKernel (M i S)]
    {μ : Fin k → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (hM : ∀ i h, IsGDP (μ i) (fun S ↦ M i S h)) :
    IsGDP √(∑ i : Fin k, (μ i) ^ 2) (fun S ↦ adaptiveKernelCompose k fun i ↦ M i S) :=
  isGDP_iff.mpr fun S S' hAdj ↦
    adaptiveKernelCompose_tradeoff_ge_gaussianTradeoff k (fun i ↦ M i S) (fun i ↦ M i S') hμ
      fun i h ↦ (isGDP_iff.mp (hM i h)) hAdj

/-- **$k$-fold adaptive $\mu$-GDP composition (raw mechanism family form)**: if
$M_i : (\mathrm{Fin}\,i \to Y) \to (\mathrm{Fin}\,n \to Z) \to \mathrm{Measure}\,Y$ is
$\mu_i$-GDP ($\mu_i \ge 0$) for every step $i < k$ and history $h$, measurable in $h$, and
probability-measure-valued, then its $k$-step adaptive transcript mechanism is
$\sqrt{\sum_{i=0}^{k-1} \mu_i^2}$-GDP. -/
theorem IsGDP.adaptiveCompose {Z Y : Type*} [MeasurableSpace Y] {n k : ℕ}
    (M : (i : Fin k) → (Fin i → Y) → (Fin n → Z) → Measure Y)
    (hM : ∀ i S, Measurable (fun h ↦ M i h S))
    (hProb : ∀ i h S, IsProbabilityMeasure (M i h S))
    {μ : Fin k → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (hGDP : ∀ i h, IsGDP (μ i) (M i h)) :
    IsGDP √(∑ i : Fin k, (μ i) ^ 2)
      (fun S ↦ adaptiveCompose k (fun i h ↦ M i h S) (fun i ↦ hM i S)) :=
  isGDP_iff.mpr fun S S' hAdj ↦
    adaptiveCompose_tradeoff_ge_gaussianTradeoff k (fun i h ↦ M i h S) (fun i h ↦ M i h S')
      (fun i ↦ hM i S) (fun i ↦ hM i S') (fun i h ↦ hProb i h S) (fun i h ↦ hProb i h S')
      hμ fun i h ↦ (isGDP_iff.mp (hGDP i h)) hAdj

/-- **$k$-fold adaptive scalar Gaussian mechanism**: if an adaptive sequence of scalar queries
$q_i : (\mathrm{Fin}\,i \to \mathbb{R}) \to (\mathrm{Fin}\,n \to Z) \to \mathbb{R}$ is
measurable in the history $h$ for each dataset $S$, has sensitivity at most $\Delta_i \ge 0$
uniformly in $h$, and is perturbed by independent Gaussian noise of scale $\sigma_i > 0$, then the
$k$-step adaptive transcript mechanism is
$\sqrt{\sum_{i=0}^{k-1} (\Delta_i / \sigma_i)^2}$-GDP. -/
theorem isGDP_adaptiveCompose_gaussianScalar {Z : Type*} {n k : ℕ}
    (q : (i : Fin k) → (Fin i → ℝ) → (Fin n → Z) → ℝ)
    (hq_meas : ∀ i S, Measurable (fun h ↦ q i h S))
    {Δ σ : Fin k → ℝ} (hΔ : ∀ i, 0 ≤ Δ i) (hσ : ∀ i, 0 < σ i)
    (hq : ∀ i h (S S' : Fin n → Z), AdjacentDatasets S S' → |q i h S - q i h S'| ≤ Δ i) :
    IsGDP √(∑ i : Fin k, (Δ i / σ i) ^ 2)
      (fun S ↦ adaptiveCompose k
        (fun i h ↦ gaussianReal (q i h S) (.mk (σ i ^ 2) (sq_nonneg (σ i))))
        (fun i ↦ measurable_gaussianReal.comp ((hq_meas i S).prodMk measurable_const))) :=
  IsGDP.adaptiveCompose
    (fun i h S ↦ gaussianReal (q i h S) (.mk (σ i ^ 2) (sq_nonneg (σ i))))
    (fun i S ↦ measurable_gaussianReal.comp ((hq_meas i S).prodMk measurable_const))
    (fun _ _ _ ↦ inferInstance)
    (fun i ↦ div_nonneg (hΔ i) (hσ i).le)
    (fun i h ↦ isGDP_gaussianScalar (hσ i) (hq i h))

/-- **$k$-fold adaptive multivariate Gaussian mechanism**: if an adaptive sequence of
$\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$-valued queries is measurable in the history $h$ for
each dataset $S$, has $\ell_2$-sensitivity at most $\Delta_i \ge 0$ uniformly in $h$, and is
perturbed by isotropic Gaussian noise $\sigma_i^2 I$ ($\sigma_i > 0$), then the $k$-step adaptive
transcript mechanism is $\sqrt{\sum_{i=0}^{k-1} (\Delta_i / \sigma_i)^2}$-GDP. -/
theorem isGDP_adaptiveCompose_gaussianMechanism {Z ι : Type*} [Fintype ι] [DecidableEq ι]
    {n k : ℕ}
    (q : (i : Fin k) → (Fin i → EuclideanSpace ℝ ι) → (Fin n → Z) → EuclideanSpace ℝ ι)
    (hq_meas : ∀ i S, Measurable (fun h ↦ q i h S))
    {Δ σ : Fin k → ℝ} (hΔ : ∀ i, 0 ≤ Δ i) (hσ : ∀ i, 0 < σ i)
    (hq : ∀ i h (S S' : Fin n → Z), AdjacentDatasets S S' → ‖q i h S - q i h S'‖ ≤ Δ i) :
    IsGDP √(∑ i : Fin k, (Δ i / σ i) ^ 2)
      (fun S ↦ adaptiveCompose k
        (fun i h ↦ multivariateGaussian (q i h S) ((σ i ^ 2) • (1 : Matrix ι ι ℝ)))
        (fun i ↦ measurable_multivariateGaussian.comp ((hq_meas i S).prodMk measurable_const))) :=
  IsGDP.adaptiveCompose
    (fun i h S ↦ multivariateGaussian (q i h S) ((σ i ^ 2) • (1 : Matrix ι ι ℝ)))
    (fun i S ↦ measurable_multivariateGaussian.comp ((hq_meas i S).prodMk measurable_const))
    (fun _ _ _ ↦ inferInstance)
    (fun i ↦ div_nonneg (hΔ i) (hσ i).le)
    (fun i h ↦ isGDP_gaussianMechanism (hσ i) (hq i h))

/-- **$k$-fold adaptive scalar Gaussian $(\varepsilon, \delta)$-DP corollary**: under the
hypotheses of `PaperLib.InformationTheory.isGDP_adaptiveCompose_gaussianScalar`, the $k$-step
adaptive scalar Gaussian transcript mechanism is $(\varepsilon,
\delta_\mu(\varepsilon))$-differentially private for $\mu = \sqrt{\sum_{i=0}^{k-1} (\Delta_i /
\sigma_i)^2}$ and every $\varepsilon \ge 0$. -/
theorem isDifferentiallyPrivate_adaptiveCompose_gaussianScalar {Z : Type*} {n k : ℕ}
    (q : (i : Fin k) → (Fin i → ℝ) → (Fin n → Z) → ℝ)
    (hq_meas : ∀ i S, Measurable (fun h ↦ q i h S))
    {Δ σ : Fin k → ℝ} (hΔ : ∀ i, 0 ≤ Δ i) (hσ : ∀ i, 0 < σ i)
    (hq : ∀ i h (S S' : Fin n → Z), AdjacentDatasets S S' → |q i h S - q i h S'| ≤ Δ i)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsDifferentiallyPrivate
      (fun S ↦ adaptiveCompose k
        (fun i h ↦ gaussianReal (q i h S) (.mk (σ i ^ 2) (sq_nonneg (σ i))))
        (fun i ↦ measurable_gaussianReal.comp ((hq_meas i S).prodMk measurable_const)))
      ε (gdpDelta √(∑ i : Fin k, (Δ i / σ i) ^ 2) ε) := by
  have hProb : ∀ S : Fin n → Z,
      IsProbabilityMeasure (adaptiveCompose k
        (fun i h ↦ gaussianReal (q i h S) (.mk (σ i ^ 2) (sq_nonneg (σ i))))
        (fun i ↦ measurable_gaussianReal.comp ((hq_meas i S).prodMk measurable_const))) := fun S ↦
    isProbabilityMeasure_adaptiveCompose k _ _ fun _ _ ↦ inferInstance
  exact (isGDP_iff_isDifferentiallyPrivate (Real.sqrt_nonneg _)).mp
    (isGDP_adaptiveCompose_gaussianScalar q hq_meas hΔ hσ hq) ε hε

end KFoldAdaptiveComposition

/-! ### Concrete adaptive composition and sharpness witnesses -/

section ConcreteWitnesses

/-- A concrete two-step output-adaptive scalar query on `Fin 2 → Bool`: step 0 queries `S 0`, and
step 1 queries `S 0` with sign chosen according to whether the first noisy release is
nonnegative. -/
@[expose] noncomputable def boolAdaptiveTwoStepQuery
    (i : Fin 2) (h : Fin i → ℝ) (S : Fin 2 → Bool) : ℝ :=
  if hi : 0 < (i : ℕ) then
    (if 0 ≤ h ⟨0, hi⟩ then (1 : ℝ) else -1) * (if S 0 then 1 else 0)
  else if S 0 then 1 else 0

/-- Measurability of `PaperLib.InformationTheory.boolAdaptiveTwoStepQuery` in the transcript
history. -/
@[fun_prop] lemma measurable_boolAdaptiveTwoStepQuery (i : Fin 2) (S : Fin 2 → Bool) :
    Measurable (fun h ↦ boolAdaptiveTwoStepQuery i h S) := by
  by_cases hi : 0 < (i : ℕ)
  · simp only [boolAdaptiveTwoStepQuery, hi, ↓reduceDIte]
    exact (Measurable.ite
      (measurableSet_le measurable_const (measurable_pi_apply (⟨0, hi⟩ : Fin (i : ℕ))))
      measurable_const measurable_const).mul measurable_const
  · simp only [boolAdaptiveTwoStepQuery, hi, ↓reduceDIte]
    exact measurable_const

private lemma abs_sub_boolAdaptiveTwoStepQuery_le (i : Fin 2) (h : Fin i → ℝ)
    (S S' : Fin 2 → Bool) :
    |boolAdaptiveTwoStepQuery i h S - boolAdaptiveTwoStepQuery i h S'| ≤ 1 := by
  by_cases hi : 0 < (i : ℕ)
  · simp only [boolAdaptiveTwoStepQuery, hi, ↓reduceDIte]
    rw [← mul_sub, abs_mul]
    have hsign : |(if 0 ≤ h ⟨0, hi⟩ then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
    rw [hsign, one_mul]
    cases S 0 <;> cases S' 0 <;> norm_num
  · simp only [boolAdaptiveTwoStepQuery, hi, ↓reduceDIte]
    cases S 0 <;> cases S' 0 <;> norm_num

/-- Positive witness: a genuinely output-adaptive $2$-step scalar Gaussian mechanism on
`Fin 2 → Bool`, whose second query reverses the sign of `S 0` when the first noisy output is
negative, is $\sqrt{(1 / \sigma_0)^2 + (1 / \sigma_1)^2}$-GDP for all $\sigma_0, \sigma_1 > 0$. -/
lemma isGDP_bool_adaptive_twoStep_gaussianScalar {σ : Fin 2 → ℝ} (hσ : ∀ i, 0 < σ i) :
    IsGDP √((1 / σ 0) ^ 2 + (1 / σ 1) ^ 2)
      (fun S : Fin 2 → Bool ↦ adaptiveCompose 2
        (fun i h ↦ gaussianReal (boolAdaptiveTwoStepQuery i h S)
          (.mk (σ i ^ 2) (sq_nonneg (σ i))))
        (fun i ↦ measurable_gaussianReal.comp
          ((measurable_boolAdaptiveTwoStepQuery i S).prodMk measurable_const))) := by
  have hGDP := isGDP_adaptiveCompose_gaussianScalar boolAdaptiveTwoStepQuery
    measurable_boolAdaptiveTwoStepQuery (fun _ ↦ zero_le_one) hσ
    (fun i h S S' _ ↦ abs_sub_boolAdaptiveTwoStepQuery_le i h S S')
  rwa [Fin.sum_univ_two] at hGDP

private lemma adaptiveCompose_one {Y : Type*} [MeasurableSpace Y]
    (κ : (i : Fin 1) → (Fin i → Y) → Measure Y) (hκ : ∀ i, Measurable (κ i))
    (hProb : ∀ h, IsProbabilityMeasure (κ (Fin.last 0) h)) :
    adaptiveCompose 1 κ hκ =
      (κ (Fin.last 0) Fin.elim0).map (fun y : Y ↦ Fin.snoc Fin.elim0 y) := by
  have hMarkov : IsMarkovKernel (⟨κ (Fin.last 0), hκ (Fin.last 0)⟩ : Kernel (Fin 0 → Y) Y) :=
    ⟨hProb⟩
  rw [adaptiveCompose_succ, adaptiveCompose_zero]
  ext s hs
  rw [Measure.map_apply (finSnocMeasurableEquiv Y 0).measurable hs,
    Measure.dirac_compProd_apply _,
    Measure.map_apply (by
      rw [measurable_pi_iff]
      intro i
      cases i using Fin.lastCases with
      | last => exact measurable_id
      | cast j => exact j.elim0) hs]
  rfl

private lemma adaptiveTwoStep_unit_map_rectify_eq (S : Fin 2 → Bool) :
    (adaptiveCompose 2
        (fun i h ↦ gaussianReal (boolAdaptiveTwoStepQuery i h S) 1)
        (fun i ↦ measurable_gaussianReal.comp
          ((measurable_boolAdaptiveTwoStepQuery i S).prodMk measurable_const))).map
      (fun x : Fin 2 → ℝ ↦ (x 0, if 0 ≤ x 0 then x 1 else -x 1)) =
      (gaussianReal (if S 0 then (1 : ℝ) else 0) 1).prod
        (gaussianReal (if S 0 then (1 : ℝ) else 0) 1) := by
  let g : (Fin 2 → ℝ) → ℝ × ℝ := fun x ↦ (x 0, if 0 ≤ x 0 then x 1 else -x 1)
  have hg : Measurable g :=
    (measurable_pi_apply 0).prodMk (Measurable.ite (measurableSet_le measurable_const
      (measurable_pi_apply 0)) (measurable_pi_apply 1) (measurable_pi_apply 1).neg)
  let κ : (i : Fin 2) → (Fin i → ℝ) → Measure ℝ :=
    fun i h ↦ gaussianReal (boolAdaptiveTwoStepQuery i h S) 1
  have hκ : ∀ i, Measurable (κ i) := fun i ↦
    measurable_gaussianReal.comp ((measurable_boolAdaptiveTwoStepQuery i S).prodMk measurable_const)
  have hProb : IsProbabilityMeasure (adaptiveCompose 2 κ hκ) :=
    isProbabilityMeasure_adaptiveCompose 2 κ hκ fun _ _ ↦ inferInstance
  have hMarkov₁ : IsMarkovKernel (⟨κ (Fin.last 1), hκ (Fin.last 1)⟩ : Kernel (Fin 1 → ℝ) ℝ) :=
    ⟨fun _ ↦ by dsimp [κ]; infer_instance⟩
  have hProb₀ : IsProbabilityMeasure (adaptiveCompose 1 (fun i : Fin 1 ↦ κ i.castSucc)
      (fun i ↦ hκ i.castSucc)) :=
    isProbabilityMeasure_adaptiveCompose 1 _ _ fun _ _ ↦ inferInstance
  change (adaptiveCompose 2 κ hκ).map g = _
  refine (Measure.ext_prod fun {A B} hA hB ↦ ?_).symm
  rw [Measure.map_apply hg (hA.prod hB), Measure.prod_prod]
  rw [adaptiveCompose_succ, Measure.map_apply (finSnocMeasurableEquiv ℝ 1).measurable
    ((hA.prod hB).preimage hg)]
  rw [adaptiveCompose_one _ _ (fun _ ↦ by dsimp [κ]; infer_instance)]
  rw [Measure.compProd_apply (((hA.prod hB).preimage hg).preimage
    (finSnocMeasurableEquiv ℝ 1).measurable)]
  rw [lintegral_map _ (by
      rw [measurable_pi_iff]
      intro i
      cases i using Fin.lastCases with
      | last => exact measurable_id
      | cast j => exact j.elim0)]
  · have hfn : ∀ y₀ : ℝ,
        κ (Fin.last 1) (Fin.snoc Fin.elim0 y₀)
          (Prod.mk (Fin.snoc Fin.elim0 y₀) ⁻¹'
            ((finSnocMeasurableEquiv ℝ 1) ⁻¹' (g ⁻¹' (A ×ˢ B)))) =
        A.indicator (fun _ ↦ gaussianReal (if S 0 then (1 : ℝ) else 0) 1 B) y₀ := by
      intro y₀
      have hset : Prod.mk (Fin.snoc Fin.elim0 y₀) ⁻¹'
          ((finSnocMeasurableEquiv ℝ 1) ⁻¹' (g ⁻¹' (A ×ˢ B))) =
          {y₁ : ℝ | y₀ ∈ A ∧ (if 0 ≤ y₀ then y₁ else -y₁) ∈ B} := by
        ext y₁
        simp only [Set.mem_preimage, Set.mem_prod, finSnocMeasurableEquiv_apply, g]
        rfl
      rw [hset]
      by_cases hyA : y₀ ∈ A
      · rw [Set.indicator_of_mem hyA]
        by_cases hy0 : 0 ≤ y₀
        · have hsetB : {y₁ : ℝ | y₀ ∈ A ∧ (if 0 ≤ y₀ then y₁ else -y₁) ∈ B} = B := by
            ext y₁; simp [hyA, hy0]
          rw [hsetB]
          simp [κ, boolAdaptiveTwoStepQuery, Fin.snoc_zero, hy0]
        · have hsetB : {y₁ : ℝ | y₀ ∈ A ∧ (if 0 ≤ y₀ then y₁ else -y₁) ∈ B} = Neg.neg ⁻¹' B := by
            ext y₁; simp [hyA, hy0]
          rw [hsetB, ← Measure.map_apply measurable_neg hB, gaussianReal_map_neg]
          simp only [boolAdaptiveTwoStepQuery, Fin.snoc_zero, hy0]
          cases S 0 <;> simp
      · have hset0 : {y₁ : ℝ | y₀ ∈ A ∧ (if 0 ≤ y₀ then y₁ else -y₁) ∈ B} = ∅ := by
          ext y₁; simp [hyA]
        rw [hset0, Set.indicator_of_notMem hyA, measure_empty]
    have h0 : κ (Fin.castSucc (Fin.last 0)) Fin.elim0 =
        gaussianReal (if S 0 then (1 : ℝ) else 0) 1 := by
      dsimp only [κ, boolAdaptiveTwoStepQuery]
      rw [dite_eq_right_iff.mpr fun hi ↦ absurd hi (by decide)]
    simp_rw [Kernel.coe_mk, hfn]
    rw [h0, lintegral_indicator hA, setLIntegral_const, mul_comm]
  · refine Kernel.measurable_kernel_prodMk_left ?_
    exact ((hA.prod hB).preimage hg).preimage (finSnocMeasurableEquiv ℝ 1).measurable

/-- Negative sharpness witness: at unit noise scales $\sigma_0 = \sigma_1 = 1$, the genuinely
adaptive $2$-step Gaussian mechanism `isGDP_bool_adaptive_twoStep_gaussianScalar` (which is
$\sqrt{2}$-GDP) fails $1$-GDP. -/
lemma not_isGDP_bool_adaptive_twoStep_gaussianScalar_one :
    ¬ IsGDP 1
      (fun S : Fin 2 → Bool ↦ adaptiveCompose 2
        (fun i h ↦ gaussianReal (boolAdaptiveTwoStepQuery i h S) 1)
        (fun i ↦ measurable_gaussianReal.comp
          ((measurable_boolAdaptiveTwoStepQuery i S).prodMk measurable_const))) := by
  intro hGDP
  let S : Fin 2 → Bool := fun _ ↦ true
  let S' : Fin 2 → Bool := Function.update S 0 false
  have hle := (isGDP_iff.mp hGDP) (adjacentDatasets_update S 0 false).symm (1 / 2)
    ⟨by norm_num, by norm_num⟩
  let g : (Fin 2 → ℝ) → ℝ × ℝ := fun x ↦ (x 0, if 0 ≤ x 0 then x 1 else -x 1)
  have hg : Measurable g :=
    (measurable_pi_apply 0).prodMk (Measurable.ite (measurableSet_le measurable_const
      (measurable_pi_apply 0)) (measurable_pi_apply 1) (measurable_pi_apply 1).neg)
  let M : (Fin 2 → Bool) → Measure (Fin 2 → ℝ) := fun T ↦ adaptiveCompose 2
    (fun i h ↦ gaussianReal (boolAdaptiveTwoStepQuery i h T) 1)
    (fun i ↦ measurable_gaussianReal.comp
      ((measurable_boolAdaptiveTwoStepQuery i T).prodMk measurable_const))
  have hP1 : IsProbabilityMeasure (M S') :=
    isProbabilityMeasure_adaptiveCompose 2 _ _ fun _ _ ↦ inferInstance
  have hP2 : IsProbabilityMeasure (M S) :=
    isProbabilityMeasure_adaptiveCompose 2 _ _ fun _ _ ↦ inferInstance
  have hmap := tradeoff_le_tradeoff_map (M S') (M S) hg (1 / 2)
  change tradeoff (M S') (M S) (1 / 2) ≤ tradeoff ((M S').map g) ((M S).map g) (1 / 2) at hmap
  dsimp only [M] at hmap
  rw [adaptiveTwoStep_unit_map_rectify_eq S', adaptiveTwoStep_unit_map_rectify_eq S] at hmap
  have hS'0 : (if S' 0 then (1 : ℝ) else 0) = 0 := by simp [S']
  have hS0 : (if S 0 then (1 : ℝ) else 0) = 1 := by simp [S]
  rw [hS'0, hS0, tradeoff_prod_gaussianReal_one 1 1 ⟨by norm_num, by norm_num⟩] at hmap
  have hlt : (1 : ℝ) < √(1 ^ 2 + 1 ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  exact absurd (hle.trans hmap)
    (not_le_of_gt (gaussianTradeoff_strictAnti_param ⟨by norm_num, by norm_num⟩ hlt))

/-- Positive $k$-fold witness: on `Fin 2 → Bool`, $k$ adaptive repetitions of scalar
unit-sensitivity queries with equal noise scale $\sigma > 0$ achieve $(\sqrt{k} / \sigma)$-GDP. -/
lemma isGDP_bool_const_kFold_gaussianScalar (k : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (q : (i : Fin k) → (Fin i → ℝ) → (Fin 2 → Bool) → ℝ)
    (hq_meas : ∀ i S, Measurable (fun h ↦ q i h S))
    (hq : ∀ i h (S S' : Fin 2 → Bool), AdjacentDatasets S S' → |q i h S - q i h S'| ≤ 1) :
    IsGDP (√(k : ℝ) / σ)
      (fun S ↦ adaptiveCompose k
        (fun i h ↦ gaussianReal (q i h S) (.mk (σ ^ 2) (sq_nonneg σ)))
        (fun i ↦ measurable_gaussianReal.comp ((hq_meas i S).prodMk measurable_const))) := by
  have hGDP := isGDP_adaptiveCompose_gaussianScalar q hq_meas (Δ := fun _ ↦ 1) (σ := fun _ ↦ σ)
    (fun _ ↦ zero_le_one) (fun _ ↦ hσ) hq
  have hparam : √(∑ _ : Fin k, ((1 : ℝ) / σ) ^ 2) = √(k : ℝ) / σ := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg k),
      Real.sqrt_sq (div_nonneg zero_le_one hσ.le), mul_one_div]
  rwa [hparam] at hGDP

end ConcreteWitnesses

end PaperLib.InformationTheory
