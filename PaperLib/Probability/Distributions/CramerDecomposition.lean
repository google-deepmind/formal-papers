module

public import PaperLib.Analysis.Complex.ZeroFreeOrder
public import PaperLib.Probability.Moments.LukacsCharFun
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Moments.ComplexMGF

/-!
# Cramér's Decomposition Theorem and Orthogonal-Complement Subspace Support Criteria

This module develops Cramér's decomposition theorem on `ℝ` and finite-dimensional real
inner-product spaces, together with orthogonal-complement support characterizations for Borel
probability measures and symmetric Gaussians:

1. **One-dimensional and multivariate Cramér decomposition theorems**: if `μ₁` and `μ₂` are
   probability measures on `ℝ` whose convolution `μ₁ ∗ μ₂` equals `gaussianReal m v`, then both
   `μ₁` and `μ₂` are Gaussian, with means summing to `m` and variances summing to `v`. Applying
   linear projections extends this to any finite-dimensional real inner-product space `E`: if
   `IsGaussian (μ₁ ∗ μ₂)`, then `IsGaussian μ₁` and `IsGaussian μ₂`.
2. **Subspace support criteria for measures and symmetric Gaussians**: characterization of
   `ω (K : Set E)ᶜ = 0` via `∀ y ∈ Kᗮ, charFun ω y = 1`, spectral/operator representation
   `charFun γ y = Complex.exp (-⟪A y, y⟫_ℝ)` for symmetric Gaussians, and
   `γ (G : Set E)ᶜ = 0 ↔ ∀ y ∈ Gᗮ, A y = 0`.
3. **Non-degenerate examples and counterexample**: an explicit Gaussian convolution decomposition
   and a Poisson decomposition counterexample (`Po(ℝ, 1) ∗ Po(ℝ, 2) = Po(ℝ, 3)`) showing that
   the Gaussian target hypothesis in Cramér's theorem cannot be relaxed to infinitely divisible
   laws.

## Main declarations

* `ProbabilityTheory.isGaussian_of_conv_eq_gaussianReal`,
  `ProbabilityTheory.exists_params_of_conv_eq_gaussianReal`,
  `ProbabilityTheory.IndepFun.hasGaussianLaw_of_hasLaw_add_gaussianReal`: one-dimensional Cramér
  decomposition theorem for measures and independent random variables.
* `ProbabilityTheory.isGaussian_of_conv_eq_isGaussian`: multivariate Cramér decomposition theorem
  on finite-dimensional real inner-product spaces.
* `MeasureTheory.measure_compl_submodule_eq_zero_iff_charFun_eq_one`,
  `ProbabilityTheory.isGaussian_charFun_exp_neg_inner_self`,
  `ProbabilityTheory.existsUnique_isGaussian_charFun_exp_neg_inner_self`,
  `ProbabilityTheory.isGaussian_measure_compl_submodule_eq_zero_iff`: orthogonal-complement
  support criteria and symmetric Gaussian characteristic-function representations.
* `ProbabilityTheory.exists_conv_eq_gaussianReal_witness`,
  `ProbabilityTheory.exists_not_isGaussian_conv_eq_poisson_witness`: explicit Gaussian
  decomposition and Poisson counterexample.

## References

* G. M. Feldman, *On a characterization theorem in the space $\mathbb{R}^n$*, arXiv:2307.01132
  (2023) (source licensed under CC0 1.0).
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

section CramerOneDim

private lemma differentiable_complexMGF_of_forall_integrable_exp {μ : Measure ℝ}
    (hexp : ∀ r : ℝ, Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) μ) :
    Differentiable ℂ (ProbabilityTheory.complexMGF id μ) := by
  have huniv : interior (integrableExpSet id μ) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro t
    have hset : integrableExpSet id μ = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro s
      simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
      refine (hexp |s|).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      calc s * x ≤ |s * x| := le_abs_self _
        _ = |s| * |x| := abs_mul s x
    rw [hset, interior_univ]
    trivial
  have hd : DifferentiableOn ℂ (ProbabilityTheory.complexMGF id μ)
      (Complex.re ⁻¹' interior (integrableExpSet id μ)) :=
    differentiableOn_complexMGF
  rw [huniv, Set.preimage_univ, differentiableOn_univ] at hd
  exact hd

private lemma exists_median_split (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ a : ℝ, ENNReal.ofReal (1 / 2) ≤ μ (Set.Iic a) ∧ ENNReal.ofReal (1 / 2) ≤ μ (Set.Ici a) := by
  let S : Set ℝ := {x : ℝ | ENNReal.ofReal (1 / 2) ≤ μ (Set.Iic x)}
  have hhalf_lt : ENNReal.ofReal (1 / 2) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr (by norm_num)
  have hS_ne : S.Nonempty := by
    have hlim : Tendsto (fun n : ℕ ↦ μ (Set.Iic (n : ℝ))) atTop (𝓝 (μ Set.univ)) := by
      have hunion : (⋃ n : ℕ, Set.Iic (n : ℝ)) = Set.univ := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
        exact exists_nat_ge x
      rw [← hunion]
      exact tendsto_measure_iUnion_atTop fun a b hab ↦ Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hab)
    rw [measure_univ] at hlim
    obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hhalf_lt)).exists
    exact ⟨(n : ℝ), hn.le⟩
  have hS_bdd : BddBelow S := by
    have hlim : Tendsto (fun n : ℕ ↦ μ (Set.Iic (-(n : ℝ)))) atTop (𝓝 0) := by
      have hinter : (⋂ n : ℕ, Set.Iic (-(n : ℝ))) = ∅ := by
        ext x
        simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_forall,
          not_le]
        obtain ⟨n, hn⟩ := exists_nat_gt (-x)
        exact ⟨n, by linarith⟩
      have hmeas : μ (⋂ n : ℕ, Set.Iic (-(n : ℝ))) = 0 := by rw [hinter, measure_empty]
      rw [← hmeas]
      exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
        (fun a b hab ↦ Set.Iic_subset_Iic.mpr (by gcongr)) ⟨0, measure_ne_top μ _⟩
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
    refine ⟨-(n : ℝ), fun x hx ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hle : μ (Set.Iic x) ≤ μ (Set.Iic (-(n : ℝ))) :=
      measure_mono (Set.Iic_subset_Iic.mpr hlt.le)
    exact not_lt_of_ge (hx.trans hle) hn
  refine ⟨sInf S, ?_, ?_⟩
  · have hinter : (⋂ n : ℕ, Set.Iic (sInf S + 1 / ((n : ℝ) + 1))) = Set.Iic (sInf S) := by
      ext x
      simp only [Set.mem_iInter, Set.mem_Iic]
      refine ⟨fun h ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_,
        fun hx n ↦ hx.trans (le_add_of_nonneg_right (by positivity))⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
      have hn1 : 1 < ε * (n : ℝ) := by
        have := (div_lt_iff₀ hε).mp hn
        linarith
      have hn' : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      linarith [h n]
    rw [← hinter]
    have hlim :
        Tendsto (fun n : ℕ ↦ μ (Set.Iic (sInf S + 1 / ((n : ℝ) + 1)))) atTop
          (𝓝 (μ (⋂ n : ℕ, Set.Iic (sInf S + 1 / ((n : ℝ) + 1))))) :=
      tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
        (fun a b hab ↦ Set.Iic_subset_Iic.mpr (by gcongr)) ⟨0, measure_ne_top μ _⟩
    refine ge_of_tendsto' hlim fun n ↦ ?_
    have hstep : sInf S < sInf S + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨x, hxS, hxlt⟩ := exists_lt_of_csInf_lt hS_ne hstep
    exact hxS.trans (measure_mono (Set.Iic_subset_Iic.mpr hxlt.le))
  · have hinter : (⋂ n : ℕ, Set.Ioi (sInf S - 1 / ((n : ℝ) + 1))) = Set.Ici (sInf S) := by
      ext x
      simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_Ici]
      refine ⟨fun h ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_,
        fun hx n ↦ by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
      have hn1 : 1 < ε * (n : ℝ) := by
        have := (div_lt_iff₀ hε).mp hn
        linarith
      have hn' : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      linarith [h n]
    rw [← hinter]
    have hlim :
        Tendsto (fun n : ℕ ↦ μ (Set.Ioi (sInf S - 1 / ((n : ℝ) + 1)))) atTop
          (𝓝 (μ (⋂ n : ℕ, Set.Ioi (sInf S - 1 / ((n : ℝ) + 1))))) :=
      tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ioi.nullMeasurableSet)
        (fun a b hab x hx ↦ Set.mem_Ioi.mpr (lt_of_le_of_lt (by gcongr) hx))
        ⟨0, measure_ne_top μ _⟩
    refine ge_of_tendsto' hlim fun n ↦ ?_
    have hnot : ¬ ENNReal.ofReal (1 / 2) ≤ μ (Set.Iic (sInf S - 1 / ((n : ℝ) + 1))) := by
      intro hmem
      have hle : sInf S ≤ sInf S - 1 / ((n : ℝ) + 1) := csInf_le hS_bdd hmem
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [not_le] at hnot
    have hcompl : μ (Set.Iic (sInf S - 1 / ((n : ℝ) + 1))) +
        μ (Set.Ioi (sInf S - 1 / ((n : ℝ) + 1))) = 1 := by
      rw [← Set.compl_Iic, measure_add_measure_compl measurableSet_Iic, measure_univ]
    have hhalf_add : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    by_contra hlt
    push Not at hlt
    have hsum_lt :
        μ (Set.Iic (sInf S - 1 / ((n : ℝ) + 1))) +
          μ (Set.Ioi (sInf S - 1 / ((n : ℝ) + 1))) <
        ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) :=
      ENNReal.add_lt_add hnot hlt
    rw [hcompl, hhalf_add] at hsum_lt
    exact lt_irrefl 1 hsum_lt

private lemma integrable_exp_mul_abs_of_conv_eq_gaussianReal_zero
    {ν₁ ν₂ : Measure ℝ} [IsProbabilityMeasure ν₂]
    {v : ℝ≥0} (hconv : ν₁ ∗ ν₂ = gaussianReal 0 v)
    (hmed : ENNReal.ofReal (1 / 2) ≤ ν₁ (Set.Iic 0) ∧ ENNReal.ofReal (1 / 2) ≤ ν₁ (Set.Ici 0))
    (r : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) ν₂ := by
  let a : ℝ := |r| + 1
  have ha0 : 0 < a := by positivity
  have htail_pos : ∀ R : ℝ,
      ENNReal.ofReal (1 / 2) * ν₂ (Set.Ioi R) ≤ (gaussianReal 0 v) (Set.Ioi R) := by
    intro R
    rw [← hconv, Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Ioi,
      Measure.prod_apply (measurableSet_Ioi.preimage (by fun_prop))]
    calc ENNReal.ofReal (1 / 2) * ν₂ (Set.Ioi R)
      _ ≤ ν₁ (Set.Ici 0) * ν₂ (Set.Ioi R) := mul_le_mul_left hmed.2 _
      _ = ∫⁻ _ in Set.Ici (0 : ℝ), ν₂ (Set.Ioi R) ∂ν₁ := by
          rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ ≤ ∫⁻ x in Set.Ici (0 : ℝ),
            ν₂ (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Ioi R)) ∂ν₁ := by
          refine setLIntegral_mono' measurableSet_Ici fun x hx ↦ measure_mono fun y hy ↦ ?_
          simp only [Set.mem_preimage, Set.mem_Ioi] at hy ⊢
          linarith [show (0 : ℝ) ≤ x from hx]
      _ ≤ ∫⁻ x, ν₂ (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Ioi R)) ∂ν₁ :=
          setLIntegral_le_lintegral _ _
  have htail_neg : ∀ R : ℝ,
      ENNReal.ofReal (1 / 2) * ν₂ (Set.Iic (-R)) ≤ (gaussianReal 0 v) (Set.Iic (-R)) := by
    intro R
    rw [← hconv, Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Iic,
      Measure.prod_apply (measurableSet_Iic.preimage (by fun_prop))]
    calc ENNReal.ofReal (1 / 2) * ν₂ (Set.Iic (-R))
      _ ≤ ν₁ (Set.Iic 0) * ν₂ (Set.Iic (-R)) := mul_le_mul_left hmed.1 _
      _ = ∫⁻ _ in Set.Iic (0 : ℝ), ν₂ (Set.Iic (-R)) ∂ν₁ := by
          rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ ≤ ∫⁻ x in Set.Iic (0 : ℝ),
            ν₂ (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Iic (-R))) ∂ν₁ := by
          refine setLIntegral_mono' measurableSet_Iic fun x hx ↦ measure_mono fun y hy ↦ ?_
          simp only [Set.mem_preimage, Set.mem_Iic] at hy ⊢
          linarith [show x ≤ (0 : ℝ) from hx]
      _ ≤ ∫⁻ x, ν₂ (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Iic (-R))) ∂ν₁ :=
          setLIntegral_le_lintegral _ _
  have hgauss_exp : Integrable (fun x : ℝ ↦ Real.exp ((a + 1) * |x|)) (gaussianReal 0 v) := by
    have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := v) (a + 1)
    have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-(a + 1))
    refine (h1.add h2).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-(a + 1) * x)]
    · rw [abs_of_nonpos hx, show (a + 1) * -x = -(a + 1) * x by ring]
      linarith [Real.exp_pos ((a + 1) * x)]
  let M : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (Real.exp ((a + 1) * |x|)) ∂(gaussianReal 0 v)
  have hM_lt : M < ⊤ := by
    dsimp [M]
    rw [← ofReal_integral_eq_lintegral_ofReal hgauss_exp
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hmarkov : ∀ T : ℝ,
      (gaussianReal 0 v) {y : ℝ | T ≤ |y|} ≤ ENNReal.ofReal (Real.exp (-(a + 1) * T)) * M := by
    intro T
    have hsub : {y : ℝ | T ≤ |y|} ⊆
        {y : ℝ | ENNReal.ofReal (Real.exp ((a + 1) * T)) ≤
          ENNReal.ofReal (Real.exp ((a + 1) * |y|))} := by
      intro y hy
      exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy (by positivity)))
    have hm := mul_meas_ge_le_lintegral (μ := gaussianReal 0 v)
      (f := fun y : ℝ ↦ ENNReal.ofReal (Real.exp ((a + 1) * |y|)))
      (by fun_prop) (ENNReal.ofReal (Real.exp ((a + 1) * T)))
    calc (gaussianReal 0 v) {y : ℝ | T ≤ |y|}
      _ ≤ (gaussianReal 0 v) {y : ℝ | ENNReal.ofReal (Real.exp ((a + 1) * T)) ≤
            ENNReal.ofReal (Real.exp ((a + 1) * |y|))} := measure_mono hsub
      _ = ENNReal.ofReal (Real.exp (-(a + 1) * T)) *
            (ENNReal.ofReal (Real.exp ((a + 1) * T)) *
              (gaussianReal 0 v) {y : ℝ | ENNReal.ofReal (Real.exp ((a + 1) * T)) ≤
                ENNReal.ofReal (Real.exp ((a + 1) * |y|))}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          have h0 : -(a + 1) * T + (a + 1) * T = 0 := by ring
          rw [h0, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-(a + 1) * T)) * M := mul_le_mul_right hm _
  have hlayer : ∀ x : ℝ,
      ENNReal.ofReal (Real.exp (a * |x|)) ≤
        ENNReal.ofReal (Real.exp a) +
          ∑' m : ℕ, ENNReal.ofReal (Real.exp (a * ((m + 2 : ℕ) : ℝ))) *
            ({y : ℝ | ((m + 1 : ℕ) : ℝ) ≤ |y|}.indicator 1 x) := by
    intro x
    cases hfl : ⌊|x|⌋₊ with
    | zero =>
        have hx1 : |x| < 1 := by
          have := Nat.lt_floor_add_one |x|
          rw [hfl] at this
          simpa using this
        have hle : Real.exp (a * |x|) ≤ Real.exp a :=
          Real.exp_le_exp.mpr (mul_le_of_le_one_right ha0.le hx1.le)
        exact (ENNReal.ofReal_le_ofReal hle).trans le_self_add
    | succ m =>
        have hm1 : ((m + 1 : ℕ) : ℝ) ≤ |x| := by
          have := Nat.floor_le (abs_nonneg x)
          rw [hfl] at this
          exact this
        have hm2 : |x| ≤ ((m + 2 : ℕ) : ℝ) := by
          have := Nat.lt_floor_add_one |x|
          rw [hfl] at this
          push_cast at this ⊢
          linarith
        have hterm :
            ENNReal.ofReal (Real.exp (a * |x|)) ≤
              ENNReal.ofReal (Real.exp (a * ((m + 2 : ℕ) : ℝ))) *
                ({y : ℝ | ((m + 1 : ℕ) : ℝ) ≤ |y|}.indicator 1 x) := by
          rw [Set.indicator_of_mem (show x ∈ {y : ℝ | ((m + 1 : ℕ) : ℝ) ≤ |y|} from hm1),
            Pi.one_apply, mul_one]
          exact ENNReal.ofReal_le_ofReal
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm2 ha0.le))
        exact hterm.trans ((le_tsum
          (f := fun m : ℕ ↦ ENNReal.ofReal (Real.exp (a * ((m + 2 : ℕ) : ℝ))) *
            ({y : ℝ | ((m + 1 : ℕ) : ℝ) ≤ |y|}.indicator 1 x)) m).trans le_add_self)
  have hmeas_ind : ∀ m : ℕ,
      Measurable ({y : ℝ | ((m + 1 : ℕ) : ℝ) ≤ |y|}.indicator (1 : ℝ → ℝ≥0∞)) := by
    intro m
    exact measurable_const.indicator (measurableSet_le measurable_const continuous_abs.measurable)
  have hterm_bound : ∀ m : ℕ,
      ENNReal.ofReal (Real.exp (a * ((m + 2 : ℕ) : ℝ))) *
          ν₂ {y : ℝ | ((m + 1 : ℕ) : ℝ) ≤ |y|} ≤
        ENNReal.ofReal (4 * Real.exp (2 * a - (a + 1) / 2)) * M *
          ENNReal.ofReal (Real.exp (-1)) ^ m := by
    intro m
    let R : ℝ := ((m + 1 : ℕ) : ℝ)
    have hsplit : {y : ℝ | R ≤ |y|} ⊆ Set.Iic (-R) ∪ Set.Ioi (R - 1 / 2) := by
      intro y hy
      simp only [Set.mem_ofPred_eq, le_abs] at hy
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
      rcases hy with hy | hy
      · right; linarith
      · left; linarith
    have hnu_le : ν₂ {y : ℝ | R ≤ |y|} ≤
        ENNReal.ofReal 4 * (gaussianReal 0 v) {y : ℝ | R - 1 / 2 ≤ |y|} := by
      have h1 : ENNReal.ofReal (1 / 2) * ν₂ {y : ℝ | R ≤ |y|} ≤
          (gaussianReal 0 v) (Set.Iic (-R)) + (gaussianReal 0 v) (Set.Ioi (R - 1 / 2)) := by
        calc ENNReal.ofReal (1 / 2) * ν₂ {y : ℝ | R ≤ |y|}
          _ ≤ ENNReal.ofReal (1 / 2) * (ν₂ (Set.Iic (-R)) + ν₂ (Set.Ioi (R - 1 / 2))) :=
              mul_le_mul_right ((measure_mono hsplit).trans (measure_union_le _ _)) _
          _ = ENNReal.ofReal (1 / 2) * ν₂ (Set.Iic (-R)) +
                ENNReal.ofReal (1 / 2) * ν₂ (Set.Ioi (R - 1 / 2)) := mul_add _ _ _
          _ ≤ (gaussianReal 0 v) (Set.Iic (-R)) + (gaussianReal 0 v) (Set.Ioi (R - 1 / 2)) :=
              add_le_add (htail_neg R) (htail_pos (R - 1 / 2))
      have h2 : (gaussianReal 0 v) (Set.Iic (-R)) + (gaussianReal 0 v) (Set.Ioi (R - 1 / 2)) ≤
          ENNReal.ofReal 2 * (gaussianReal 0 v) {y : ℝ | R - 1 / 2 ≤ |y|} := by
        have hs1 : Set.Iic (-R) ⊆ {y : ℝ | R - 1 / 2 ≤ |y|} := fun y hy ↦ by
          simp only [Set.mem_Iic] at hy
          simp only [Set.mem_ofPred_eq, le_abs]
          right; linarith
        have hs2 : Set.Ioi (R - 1 / 2) ⊆ {y : ℝ | R - 1 / 2 ≤ |y|} := fun y hy ↦ by
          simp only [Set.mem_Ioi] at hy
          simp only [Set.mem_ofPred_eq, le_abs]
          left; linarith
        have htwo : ENNReal.ofReal 2 = 1 + 1 := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one]
          norm_num
        rw [htwo, add_mul, one_mul]
        exact add_le_add (measure_mono hs1) (measure_mono hs2)
      calc ν₂ {y : ℝ | R ≤ |y|}
        _ = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2) * ν₂ {y : ℝ | R ≤ |y|}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
              show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal 2 * (gaussianReal 0 v) {y : ℝ | R - 1 / 2 ≤ |y|}) :=
            mul_le_mul_right (h1.trans h2) _
        _ = ENNReal.ofReal 4 * (gaussianReal 0 v) {y : ℝ | R - 1 / 2 ≤ |y|} := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
              show (2 : ℝ) * 2 = 4 by norm_num]
    calc ENNReal.ofReal (Real.exp (a * ((m + 2 : ℕ) : ℝ))) *
          ν₂ {y : ℝ | ((m + 1 : ℕ) : ℝ) ≤ |y|}
      _ ≤ ENNReal.ofReal (Real.exp (a * (R + 1))) *
            (ENNReal.ofReal 4 * (ENNReal.ofReal (Real.exp (-(a + 1) * (R - 1 / 2))) * M)) := by
          have hR1 : ((m + 2 : ℕ) : ℝ) = R + 1 := by dsimp [R]; push_cast; ring
          rw [hR1]
          exact mul_le_mul_right (hnu_le.trans (mul_le_mul_right (hmarkov (R - 1 / 2)) _)) _
      _ = ENNReal.ofReal (4 * Real.exp (2 * a - (a + 1) / 2)) * M *
            ENNReal.ofReal (Real.exp (-1)) ^ m := by
          rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_natCast_mul]
          have hcomm :
              ENNReal.ofReal (Real.exp (a * (R + 1))) *
                (ENNReal.ofReal 4 * (ENNReal.ofReal (Real.exp (-(a + 1) * (R - 1 / 2))) * M)) =
              ENNReal.ofReal (4 * (Real.exp (a * (R + 1)) * Real.exp (-(a + 1) * (R - 1 / 2)))) *
                M := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (Real.exp_nonneg _)]
            ring
          rw [hcomm, ← Real.exp_add, mul_right_comm _ M, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          dsimp [R]
          push_cast
          ring
  have hgeom : (∑' m : ℕ, ENNReal.ofReal (Real.exp (-1)) ^ m) < ⊤ := by
    rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top]
    exact tsub_pos_of_lt ((ENNReal.ofReal_lt_one).mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  have hlt : ∫⁻ x, ENNReal.ofReal (Real.exp (r * |x|)) ∂ν₂ < ⊤ := by
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (r * |x|)) ∂ν₂
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (a * |x|)) ∂ν₂ := by
          refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          exact mul_le_mul_of_nonneg_right ((le_abs_self r).trans (by linarith)) (abs_nonneg x)
      _ ≤ ∫⁻ x, (ENNReal.ofReal (Real.exp a) +
            ∑' m : ℕ, ENNReal.ofReal (Real.exp (a * ((m + 2 : ℕ) : ℝ))) *
              ({y : ℝ | ((m + 1 : ℕ) : ℝ) ≤ |y|}.indicator 1 x)) ∂ν₂ :=
          lintegral_mono hlayer
      _ = ENNReal.ofReal (Real.exp a) +
            ∑' m : ℕ, ENNReal.ofReal (Real.exp (a * ((m + 2 : ℕ) : ℝ))) *
              ν₂ {y : ℝ | ((m + 1 : ℕ) : ℝ) ≤ |y|} := by
          rw [lintegral_add_left (by fun_prop), lintegral_const, measure_univ, mul_one,
            lintegral_tsum fun m ↦ ((hmeas_ind m).const_mul _).aemeasurable]
          congr 1
          refine tsum_congr fun m ↦ ?_
          rw [lintegral_const_mul _ (hmeas_ind m),
            lintegral_indicator (measurableSet_le measurable_const continuous_abs.measurable)]
          simp
      _ ≤ ENNReal.ofReal (Real.exp a) +
            ∑' m : ℕ, ENNReal.ofReal (4 * Real.exp (2 * a - (a + 1) / 2)) * M *
              ENNReal.ofReal (Real.exp (-1)) ^ m :=
          add_le_add_right (tsum_le_tsum hterm_bound) _
      _ = ENNReal.ofReal (Real.exp a) +
            ENNReal.ofReal (4 * Real.exp (2 * a - (a + 1) / 2)) * M *
              ∑' m : ℕ, ENNReal.ofReal (Real.exp (-1)) ^ m := by
          rw [ENNReal.tsum_mul_left]
      _ < ⊤ :=
          ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
            ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM_lt) hgeom⟩
  refine ⟨by fun_prop, ?_⟩
  rw [HasFiniteIntegral]
  simpa only [Real.eNorm_eq_ofReal (Real.exp_nonneg _)] using hlt

private lemma charFun_map_add_const_real (μ : Measure ℝ) (c t : ℝ) :
    charFun (μ.map (· + c)) t = charFun μ t * Complex.exp ((c : ℂ) * (t : ℂ) * I) := by
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma isGaussian_of_conv_eq_gaussianReal_zero_pos
    {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {v : ℝ≥0} (hconv : μ₁ ∗ μ₂ = gaussianReal 0 v) :
    IsGaussian μ₂ := by
  obtain ⟨a, ha⟩ := exists_median_split μ₁
  let ν₁ : Measure ℝ := μ₁.map (· + (-a))
  let ν₂ : Measure ℝ := μ₂.map (· + a)
  have _ : IsProbabilityMeasure ν₁ := inferInstance
  have _ : IsProbabilityMeasure ν₂ := inferInstance
  have hconv_nu : ν₁ ∗ ν₂ = gaussianReal 0 v := by
    have hcf : ν₁ ∗ ν₂ = μ₁ ∗ μ₂ := by
      apply Measure.ext_of_charFun
      ext t
      dsimp [ν₁, ν₂]
      rw [charFun_conv, charFun_conv, charFun_map_add_const_real μ₁ (-a) t,
        charFun_map_add_const_real μ₂ a t]
      rw [mul_assoc, mul_left_comm (Complex.exp _), ← mul_assoc, ← Complex.exp_add]
      have harg : ((-a : ℝ) : ℂ) * (t : ℂ) * I + (a : ℂ) * (t : ℂ) * I = 0 := by push_cast; ring
      rw [harg, Complex.exp_zero, mul_one]
    exact hcf.trans hconv
  have hmed_nu :
      ENNReal.ofReal (1 / 2) ≤ ν₁ (Set.Iic 0) ∧ ENNReal.ofReal (1 / 2) ≤ ν₁ (Set.Ici 0) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
      have hsub : Set.Iic a ⊆ (· + (-a)) ⁻¹' Set.Iic 0 := fun x hx ↦ by
        simp only [Set.mem_Iic, Set.mem_preimage] at hx ⊢; linarith
      exact ha.1.trans (measure_mono hsub)
    · rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
      have hsub : Set.Ici a ⊆ (· + (-a)) ⁻¹' Set.Ici 0 := fun x hx ↦ by
        simp only [Set.mem_Ici, Set.mem_preimage] at hx ⊢; linarith
      exact ha.2.trans (measure_mono hsub)
  have hexp2 : ∀ r : ℝ, Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) ν₂ :=
    integrable_exp_mul_abs_of_conv_eq_gaussianReal_zero hconv_nu hmed_nu
  obtain ⟨b, hb⟩ := exists_median_split ν₂
  let ρ₂ : Measure ℝ := ν₂.map (· + (-b))
  let ρ₁ : Measure ℝ := ν₁.map (· + b)
  have _ : IsProbabilityMeasure ρ₂ := inferInstance
  have _ : IsProbabilityMeasure ρ₁ := inferInstance
  have hconv_rho : ρ₂ ∗ ρ₁ = gaussianReal 0 v := by
    have hcf : ρ₂ ∗ ρ₁ = ν₁ ∗ ν₂ := by
      apply Measure.ext_of_charFun
      ext t
      dsimp [ρ₂, ρ₁]
      rw [Measure.conv_comm ν₁ ν₂, charFun_conv, charFun_conv,
        charFun_map_add_const_real ν₂ (-b) t, charFun_map_add_const_real ν₁ b t]
      rw [mul_assoc, mul_left_comm (Complex.exp _), ← mul_assoc, ← Complex.exp_add]
      have harg : ((-b : ℝ) : ℂ) * (t : ℂ) * I + (b : ℂ) * (t : ℂ) * I = 0 := by push_cast; ring
      rw [harg, Complex.exp_zero, mul_one]
    exact hcf.trans hconv_nu
  have hmed_rho :
      ENNReal.ofReal (1 / 2) ≤ ρ₂ (Set.Iic 0) ∧ ENNReal.ofReal (1 / 2) ≤ ρ₂ (Set.Ici 0) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
      have hsub : Set.Iic b ⊆ (· + (-b)) ⁻¹' Set.Iic 0 := fun x hx ↦ by
        simp only [Set.mem_Iic, Set.mem_preimage] at hx ⊢; linarith
      exact hb.1.trans (measure_mono hsub)
    · rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
      have hsub : Set.Ici b ⊆ (· + (-b)) ⁻¹' Set.Ici 0 := fun x hx ↦ by
        simp only [Set.mem_Ici, Set.mem_preimage] at hx ⊢; linarith
      exact hb.2.trans (measure_mono hsub)
  have hexp_rho1 : ∀ r : ℝ, Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) ρ₁ :=
    integrable_exp_mul_abs_of_conv_eq_gaussianReal_zero hconv_rho hmed_rho
  have hexp1 : ∀ r : ℝ, Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) ν₁ := by
    intro r
    have hr := ((integrable_map_measure (by fun_prop) (by fun_prop : AEMeasurable (· + b) ν₁)).mp
      (hexp_rho1 |r|)).const_mul (Real.exp (|r| * |b|))
    refine hr.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    calc r * |x| ≤ |r| * |x| := mul_le_mul_of_nonneg_right (le_abs_self r) (abs_nonneg x)
      _ = |r| * |(x + b) + (-b)| := by ring_nf
      _ ≤ |r| * (|x + b| + |b|) := by
          gcongr
          simpa [abs_neg] using abs_add_le (x + b) (-b)
      _ = |r| * |b| + |r| * |x + b| := by ring
  let F₁ : ℂ → ℂ := fun z ↦ ProbabilityTheory.complexMGF id ν₁ (z * I)
  let F₂ : ℂ → ℂ := fun z ↦ ProbabilityTheory.complexMGF id ν₂ (z * I)
  have hF₁ : Differentiable ℂ F₁ :=
    (differentiable_complexMGF_of_forall_integrable_exp hexp1).comp (differentiable_id.mul_const I)
  have hF₂ : Differentiable ℂ F₂ :=
    (differentiable_complexMGF_of_forall_integrable_exp hexp2).comp (differentiable_id.mul_const I)
  let G : ℂ → ℂ := fun z ↦ Complex.exp (-(v : ℂ) * z ^ 2 / 2)
  have hG : Differentiable ℂ G := by dsimp [G]; fun_prop
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), F₁ z * F₂ z = G z := by
    have hofReal : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
    refine hofReal.frequently (Eventually.of_forall fun t ↦ ?_).frequently
    dsimp [F₁, F₂, G]
    rw [complexMGF_id_mul_I, complexMGF_id_mul_I, ← charFun_conv, hconv_nu, charFun_gaussianReal]
    push_cast
    ring_nf
  have hprod : ∀ z : ℂ, F₁ z * F₂ z = G z := fun z ↦
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr
      (hF₁.mul hF₂)).eqOn_of_preconnected_of_frequently_eq
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hG)
      isPreconnected_univ (Set.mem_univ (0 : ℂ)) hfreq (Set.mem_univ z)
  have hF₂_ne : ∀ z : ℂ, F₂ z ≠ 0 := by
    intro z hz
    have h0 := hprod z
    rw [hz, mul_zero] at h0
    exact Complex.exp_ne_zero _ h0.symm
  have hF₁_imag : ∀ s : ℝ, 1 / 2 ≤ (F₁ (s * I)).re := by
    intro s
    have hrew : (s : ℂ) * I * I = ((-s : ℝ) : ℂ) := by
      calc (s : ℂ) * I * I = (s : ℂ) * (I * I) := mul_assoc _ _ _
        _ = (s : ℂ) * (-1) := by rw [I_mul_I]
        _ = ((-s : ℝ) : ℂ) := by push_cast; ring
    dsimp [F₁]
    rw [hrew, complexMGF_ofReal]
    have hint_neg : Integrable (fun x : ℝ ↦ Real.exp (-s * x)) ν₁ := by
      refine (hexp1 |s|).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self (-s * x)).trans (by rw [abs_mul, abs_neg]))
    have hge := mul_meas_ge_le_integral_of_nonneg (f := fun x : ℝ ↦ Real.exp (-s * x))
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _) hint_neg 1
    rw [one_mul] at hge
    rcases le_total 0 (-s) with hs | hs
    · have hset : Set.Ici (0 : ℝ) ⊆ {x : ℝ | (1 : ℝ) ≤ Real.exp (-s * x)} := fun x hx ↦
        Real.one_le_exp (mul_nonneg hs hx)
      have hhalf : (1 / 2 : ℝ) ≤ ν₁.real (Set.Ici 0) := by
        rw [Measure.real, ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top ν₁ _)).mpr hmed_nu.2
      exact hhalf.trans ((ENNReal.toReal_mono (measure_ne_top ν₁ _) (measure_mono hset)).trans hge)
    · have hset : Set.Iic (0 : ℝ) ⊆ {x : ℝ | (1 : ℝ) ≤ Real.exp (-s * x)} := fun x hx ↦
        Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos hs hx)
      have hhalf : (1 / 2 : ℝ) ≤ ν₁.real (Set.Iic 0) := by
        rw [Measure.real, ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top ν₁ _)).mpr hmed_nu.1
      exact hhalf.trans ((ENNReal.toReal_mono (measure_ne_top ν₁ _) (measure_mono hset)).trans hge)
  have hF₂_growth : ∀ z : ℂ, ‖F₂ z‖ ≤ 2 * Real.exp (((v : ℝ) / 2) * ‖z‖ ^ 2) := by
    intro z
    have hz_decomp : z * I = ((-z.im : ℝ) : ℂ) + ((z.re : ℝ) : ℂ) * I := by
      nth_rw 1 [← Complex.re_add_im z]
      push_cast
      calc ((z.re : ℂ) + (z.im : ℂ) * I) * I = (z.re : ℂ) * I + (z.im : ℂ) * (I * I) := by ring
        _ = (z.re : ℂ) * I + (z.im : ℂ) * (-1) := by rw [I_mul_I]
        _ = (-(z.im : ℂ)) + (z.re : ℂ) * I := by ring
    have hnorm_le : ‖F₂ z‖ ≤ (F₂ ((z.im : ℂ) * I)).re := by
      dsimp [F₂]
      have hrew : (z.im : ℂ) * I * I = ((-z.im : ℝ) : ℂ) := by
        calc (z.im : ℂ) * I * I = (z.im : ℂ) * (I * I) := mul_assoc _ _ _
          _ = (z.im : ℂ) * (-1) := by rw [I_mul_I]
          _ = ((-z.im : ℝ) : ℂ) := by push_cast; ring
      rw [hrew, re_complexMGF_ofReal]
      calc ‖ProbabilityTheory.complexMGF id ν₂ (z * I)‖
        _ ≤ mgf id ν₂ (z * I).re := norm_complexMGF_le_mgf
        _ = mgf id ν₂ (-z.im) := by rw [hz_decomp]; simp
    have hprod_im := hprod ((z.im : ℂ) * I)
    have hG_im : (G ((z.im : ℂ) * I)).re = Real.exp (((v : ℝ) / 2) * z.im ^ 2) := by
      dsimp [G]
      have hexp_arg : -(v : ℂ) * ((z.im : ℂ) * I) ^ 2 / 2 = (((v : ℝ) / 2) * z.im ^ 2 : ℝ) := by
        calc -(v : ℂ) * ((z.im : ℂ) * I) ^ 2 / 2
          _ = -(v : ℂ) * ((z.im : ℂ) ^ 2 * (I * I)) / 2 := by ring
          _ = -(v : ℂ) * ((z.im : ℂ) ^ 2 * (-1)) / 2 := by rw [I_mul_I]
          _ = (((v : ℝ) / 2) * z.im ^ 2 : ℝ) := by push_cast; ring
      rw [hexp_arg, ← Complex.ofReal_exp, Complex.ofReal_re]
    have hF₁_real : (F₁ ((z.im : ℂ) * I)).im = 0 := by
      dsimp [F₁]
      have hrew : (z.im : ℂ) * I * I = ((-z.im : ℝ) : ℂ) := by
        calc (z.im : ℂ) * I * I = (z.im : ℂ) * (I * I) := mul_assoc _ _ _
          _ = (z.im : ℂ) * (-1) := by rw [I_mul_I]
          _ = ((-z.im : ℝ) : ℂ) := by push_cast; ring
      rw [hrew, complexMGF_ofReal, Complex.ofReal_im]
    have hF₂_real : (F₂ ((z.im : ℂ) * I)).im = 0 := by
      dsimp [F₂]
      have hrew : (z.im : ℂ) * I * I = ((-z.im : ℝ) : ℂ) := by
        calc (z.im : ℂ) * I * I = (z.im : ℂ) * (I * I) := mul_assoc _ _ _
          _ = (z.im : ℂ) * (-1) := by rw [I_mul_I]
          _ = ((-z.im : ℝ) : ℂ) := by push_cast; ring
      rw [hrew, complexMGF_ofReal, Complex.ofReal_im]
    have hmul_re : (F₁ ((z.im : ℂ) * I)).re * (F₂ ((z.im : ℂ) * I)).re =
        Real.exp (((v : ℝ) / 2) * z.im ^ 2) := by
      have hre := congrArg Complex.re hprod_im
      rw [Complex.mul_re, hF₁_real, hF₂_real, mul_zero, sub_zero, hG_im] at hre
      exact hre
    have hF₂_nonneg : 0 ≤ (F₂ ((z.im : ℂ) * I)).re := by
      dsimp [F₂]
      have hrew : (z.im : ℂ) * I * I = ((-z.im : ℝ) : ℂ) := by
        calc (z.im : ℂ) * I * I = (z.im : ℂ) * (I * I) := mul_assoc _ _ _
          _ = (z.im : ℂ) * (-1) := by rw [I_mul_I]
          _ = ((-z.im : ℝ) : ℂ) := by push_cast; ring
      rw [hrew, re_complexMGF_ofReal]
      exact mgf_nonneg
    have hhalf_mul :
        (1 / 2 : ℝ) * (F₂ ((z.im : ℂ) * I)).re ≤ Real.exp (((v : ℝ) / 2) * z.im ^ 2) := by
      calc (1 / 2 : ℝ) * (F₂ ((z.im : ℂ) * I)).re
        _ ≤ (F₁ ((z.im : ℂ) * I)).re * (F₂ ((z.im : ℂ) * I)).re :=
            mul_le_mul_of_nonneg_right (hF₁_imag z.im) hF₂_nonneg
        _ = Real.exp (((v : ℝ) / 2) * z.im ^ 2) := hmul_re
    have him_sq : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith
    calc ‖F₂ z‖ ≤ (F₂ ((z.im : ℂ) * I)).re := hnorm_le
      _ ≤ 2 * Real.exp (((v : ℝ) / 2) * z.im ^ 2) := by linarith
      _ ≤ 2 * Real.exp (((v : ℝ) / 2) * ‖z‖ ^ 2) := by
          gcongr
  have hF₂_zero : F₂ 0 = 1 := by
    simp [F₂, complexMGF]
  obtain ⟨a₁, a₂, ha_quad⟩ := hF₂.exists_eq_cexp_quadratic_of_norm_le_exp_sq_of_map_zero
    hF₂_ne hF₂_zero ⟨2, (v : ℝ) / 2, hF₂_growth⟩
  have hchar2 : ∀ t : ℝ, charFun ν₂ t = Complex.exp (a₁ * (t : ℂ) + a₂ * (t : ℂ) ^ 2) := by
    intro t
    have ht := ha_quad (t : ℂ)
    dsimp [F₂] at ht
    rwa [complexMGF_id_mul_I] at ht
  have ha1_re : a₁.re = 0 := by
    have hquad_le : ∀ t : ℝ, a₁.re * t + a₂.re * t ^ 2 ≤ 0 := by
      intro t
      have hn : ‖charFun ν₂ t‖ ≤ 1 := norm_charFun_le_one (μ := ν₂) t
      rw [hchar2 t, Complex.norm_exp, Real.exp_le_one_iff] at hn
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, sq, mul_im, zero_mul, add_zero] at hn ⊢
      exact hn
    by_contra hne
    have hden : 0 < |a₂.re| + 1 := by positivity
    have hsq_pos : 0 < a₁.re ^ 2 := sq_pos_of_ne_zero hne
    have hcontra := hquad_le (a₁.re / (|a₂.re| + 1))
    have h1 : a₁.re * (a₁.re / (|a₂.re| + 1)) = a₁.re ^ 2 / (|a₂.re| + 1) := by ring
    have h2 : (-a₂.re) * (a₁.re / (|a₂.re| + 1)) ^ 2 ≤
        |a₂.re| * (a₁.re / (|a₂.re| + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_right (neg_le_abs a₂.re) (sq_nonneg _)
    have h3 : |a₂.re| * (a₁.re / (|a₂.re| + 1)) ^ 2 < a₁.re ^ 2 / (|a₂.re| + 1) := by
      rw [div_pow, ← mul_div_assoc, div_lt_div_iff₀ (sq_pos_of_pos hden) hden]
      nlinarith
    have hsum_pos : a₁.re ^ 2 / (|a₂.re| + 1) + a₂.re * (a₁.re / (|a₂.re| + 1)) ^ 2 ≤ 0 := by
      linarith [hcontra, h1]
    linarith [hsum_pos, h2, h3]
  have ha2_re : a₂.re ≤ 0 := by
    have hn : ‖charFun ν₂ 1‖ ≤ 1 := norm_charFun_le_one (μ := ν₂) 1
    rw [hchar2 1, Complex.norm_exp, Real.exp_le_one_iff] at hn
    simp only [Complex.ofReal_one, mul_one, one_pow, Complex.add_re, ha1_re, zero_add] at hn
    exact hn
  have ha2_im : a₂.im = 0 := by
    have hconj : ∀ t : ℝ, Complex.exp (2 * (a₂.im : ℂ) * (t : ℂ) ^ 2 * I) = 1 := by
      intro t
      have hneg : charFun ν₂ (-t) = (starRingEnd ℂ) (charFun ν₂ t) := by
        simp [charFun_neg]
      rw [hchar2 (-t), hchar2 t, ← Complex.exp_conj] at hneg
      have hmul := congrArg
        (· * Complex.exp (-((starRingEnd ℂ) (a₁ * (t : ℂ) + a₂ * (t : ℂ) ^ 2)))) hneg
      simp only [← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at hmul
      have harg :
          a₁ * ((-t : ℝ) : ℂ) + a₂ * ((-t : ℝ) : ℂ) ^ 2 +
            -(starRingEnd ℂ) (a₁ * (t : ℂ) + a₂ * (t : ℂ) ^ 2) =
          2 * (a₂.im : ℂ) * (t : ℂ) ^ 2 * I := by
        have ht2_neg : ((-t : ℝ) : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_pow, neg_sq]
        have ht2 : (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_pow]
        rw [ht2_neg, ht2]
        apply Complex.ext
        · simp [-Complex.ofReal_pow, ha1_re]
        · simp [-Complex.ofReal_pow]
          ring
      rwa [harg] at hmul
    by_contra hne
    let t : ℝ := Real.sqrt (Real.pi / (2 * |a₂.im|))
    have ht_sq : t ^ 2 = Real.pi / (2 * |a₂.im|) :=
      Real.sq_sqrt (by positivity)
    have h1 := hconj t
    have harg : (2 : ℂ) * (a₂.im : ℂ) * (t : ℂ) ^ 2 * I =
        ((2 * a₂.im * t ^ 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.exp_mul_I] at h1
    have hcos : Real.cos (2 * a₂.im * t ^ 2) = 1 := by
      have hre := congrArg Complex.re h1
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.one_re,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre
      exact hre
    have habs_cos : Real.cos (2 * |a₂.im| * t ^ 2) = 1 := by
      rcases le_total 0 a₂.im with hpos | hneg
      · rwa [abs_of_nonneg hpos]
      · rw [abs_of_nonpos hneg, show 2 * -a₂.im * t ^ 2 = -(2 * a₂.im * t ^ 2) by ring,
          Real.cos_neg, hcos]
    have hpi : 2 * |a₂.im| * t ^ 2 = Real.pi := by
      rw [ht_sq]
      field_simp [abs_ne_zero.mpr hne]
    rw [hpi, Real.cos_pi] at habs_cos
    norm_num at habs_cos
  let v₂ : ℝ≥0 := ⟨-2 * a₂.re, by linarith⟩
  have hν₂_eq : ν₂ = gaussianReal a₁.im v₂ := by
    apply Measure.ext_of_charFun
    ext t
    rw [hchar2 t, charFun_gaussianReal]
    congr 1
    have ht2 : (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) := by rw [← Complex.ofReal_pow]
    rw [ht2]
    have hv₂ : (v₂ : ℝ) = -2 * a₂.re := rfl
    apply Complex.ext
    · simp [-Complex.ofReal_pow, ha1_re, hv₂]
      ring
    · simp [-Complex.ofReal_pow, ha2_im, hv₂]
      ring
  have hμ₂_eq : μ₂ = gaussianReal (a₁.im - a) v₂ := by
    have hback : μ₂ = ν₂.map (· + (-a)) := by
      dsimp [ν₂]
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have hid : ((· + (-a)) ∘ (· + a)) = id := by
        funext x
        dsimp
        ring
      rw [hid, Measure.map_id]
    have hsub_eq : ν₂.map (· + (-a)) = ν₂.map (· - a) := by
      congr 1
    rw [hback, hsub_eq, hν₂_eq, gaussianReal_map_sub_const]
  rw [hμ₂_eq]
  infer_instance

/-- **One-dimensional Cramér decomposition theorem (Gaussianity of summands).** If `μ₁` and `μ₂`
are Borel probability measures on `ℝ` whose convolution `μ₁ ∗ μ₂` equals `gaussianReal m v`, then
both `μ₁` and `μ₂` are Gaussian measures (`IsGaussian μ₁` and `IsGaussian μ₂`). -/
theorem ProbabilityTheory.isGaussian_of_conv_eq_gaussianReal
    {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {m : ℝ} {v : ℝ≥0} (hconv : μ₁ ∗ μ₂ = gaussianReal m v) :
    IsGaussian μ₁ ∧ IsGaussian μ₂ := by
  have hshift2 : μ₁ ∗ (μ₂.map (· - m)) = gaussianReal 0 v := by
    have hsub_eq : ∀ ν : Measure ℝ, ν.map (· - m) = ν.map (· + (-m)) := fun ν ↦ by
      congr 1
    have hcf : μ₁ ∗ (μ₂.map (· - m)) = (μ₁ ∗ μ₂).map (· - m) := by
      apply Measure.ext_of_charFun
      ext t
      rw [hsub_eq μ₂, hsub_eq (μ₁ ∗ μ₂), charFun_conv, charFun_map_add_const_real,
        charFun_map_add_const_real, charFun_conv]
      ring
    rw [hcf, hconv, gaussianReal_map_sub_const, sub_self]
  have _ : IsProbabilityMeasure (μ₂.map (· - m)) := inferInstance
  have hg2_shift : IsGaussian (μ₂.map (· - m)) :=
    isGaussian_of_conv_eq_gaussianReal_zero_pos hshift2
  have hg2 : IsGaussian μ₂ := by
    have hback : μ₂ = (μ₂.map (· - m)).map (· + m) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have hid : ((· + m) ∘ (· - m)) = id := by
        funext x
        dsimp
        ring
      rw [hid, Measure.map_id]
    rw [hback, hg2_shift.eq_gaussianReal, gaussianReal_map_add_const]
    infer_instance
  have hshift1 : (μ₂.map (· - m)) ∗ μ₁ = gaussianReal 0 v := by
    rw [Measure.conv_comm]
    exact hshift2
  have hg1 : IsGaussian μ₁ := isGaussian_of_conv_eq_gaussianReal_zero_pos hshift1
  exact ⟨hg1, hg2⟩

/-- **One-dimensional Cramér decomposition theorem (parameter identification).** If `μ₁` and `μ₂`
are Borel probability measures on `ℝ` with `μ₁ ∗ μ₂ = gaussianReal m v`, then there exist means
`m₁, m₂ : ℝ` and variances `v₁, v₂ : ℝ≥0` such that `m₁ + m₂ = m`, `v₁ + v₂ = v`,
`μ₁ = gaussianReal m₁ v₁`, and `μ₂ = gaussianReal m₂ v₂`. -/
theorem ProbabilityTheory.exists_params_of_conv_eq_gaussianReal
    {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {m : ℝ} {v : ℝ≥0} (hconv : μ₁ ∗ μ₂ = gaussianReal m v) :
    ∃ (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0),
      m₁ + m₂ = m ∧ v₁ + v₂ = v ∧ μ₁ = gaussianReal m₁ v₁ ∧ μ₂ = gaussianReal m₂ v₂ := by
  obtain ⟨hg1, hg2⟩ := isGaussian_of_conv_eq_gaussianReal hconv
  let m₁ : ℝ := ∫ x, x ∂μ₁
  let m₂ : ℝ := ∫ x, x ∂μ₂
  let v₁ : ℝ≥0 := (variance id μ₁).toNNReal
  let v₂ : ℝ≥0 := (variance id μ₂).toNNReal
  have h1 : μ₁ = gaussianReal m₁ v₁ := hg1.eq_gaussianReal
  have h2 : μ₂ = gaussianReal m₂ v₂ := hg2.eq_gaussianReal
  have hcf_all : ∀ t : ℝ,
      Complex.exp (((m₁ + m₂ : ℝ) : ℂ) * t * I - (((v₁ + v₂ : ℝ≥0) : ℝ) : ℂ) * t ^ 2 / 2) =
        Complex.exp ((m : ℂ) * t * I - (v : ℂ) * t ^ 2 / 2) := by
    intro t
    have hcf := congrArg (fun ν : Measure ℝ ↦ charFun ν t) hconv
    rw [charFun_conv, h1, h2, charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal,
      ← Complex.exp_add] at hcf
    rw [show (t : ℂ) * (m : ℂ) * I = (m : ℂ) * (t : ℂ) * I by ring] at hcf
    rw [← hcf]
    congr 1
    simp only [NNReal.coe_add]
    push_cast
    ring
  have hv_eq : v₁ + v₂ = v := by
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) (hcf_all 1)
    rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp] at hnorm
    have hre1 :
        (((m₁ + m₂ : ℝ) : ℂ) * (1 : ℝ) * I - (((v₁ + v₂ : ℝ≥0) : ℝ) : ℂ) * (1 : ℝ) ^ 2 / 2).re =
          -(((v₁ + v₂ : ℝ≥0) : ℝ)) / 2 := by
      simp
      ring
    have hre2 :
        ((m : ℂ) * (1 : ℝ) * I - (v : ℂ) * (1 : ℝ) ^ 2 / 2).re = -(v : ℝ) / 2 := by
      simp
      ring
    rw [hre1, hre2] at hnorm
    ext
    linarith
  have hm_eq : m₁ + m₂ = m := by
    let t : ℝ := 1 / (|m₁ + m₂ - m| + 1)
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_lt : |m₁ + m₂ - m| * t < 1 := by
      dsimp [t]
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    have hexp_im : Complex.exp (((m₁ + m₂ - m) * t : ℝ) * I) = 1 := by
      have h1 := hcf_all t
      rw [hv_eq] at h1
      have hmul := congrArg (· * Complex.exp ((v : ℂ) * t ^ 2 / 2 - (m : ℂ) * t * I)) h1
      simp only [← Complex.exp_add] at hmul
      have harg_lhs :
          ((m₁ + m₂ : ℝ) : ℂ) * t * I - (v : ℂ) * t ^ 2 / 2 +
            ((v : ℂ) * t ^ 2 / 2 - (m : ℂ) * t * I) =
          (((m₁ + m₂ - m) * t : ℝ) : ℂ) * I := by
        push_cast
        ring
      have harg_rhs :
          (m : ℂ) * t * I - (v : ℂ) * t ^ 2 / 2 +
            ((v : ℂ) * t ^ 2 / 2 - (m : ℂ) * t * I) = 0 := by
        ring
      rw [harg_lhs, harg_rhs, Complex.exp_zero] at hmul
      exact hmul
    rw [Complex.exp_eq_one_iff] at hexp_im
    obtain ⟨k, hk⟩ := hexp_im
    have hk_real : ((m₁ + m₂ - m) * t : ℝ) = (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simpa using him
    have hk_zero : k = 0 := by
      by_contra hkne
      have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have habs_eq : |(m₁ + m₂ - m) * t| = |(k : ℝ)| * (2 * Real.pi) := by
        rw [hk_real, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      rw [abs_mul, abs_of_pos ht_pos] at habs_eq
      nlinarith
    rw [hk_zero, Int.cast_zero, zero_mul] at hk_real
    have hdiff0 : m₁ + m₂ - m = 0 := (mul_eq_zero.mp hk_real).resolve_right ht_pos.ne'
    linarith
  exact ⟨m₁, m₂, v₁, v₂, hm_eq, hv_eq, h1, h2⟩

/-- **Random-variable form of Cramér's decomposition theorem.** If `X` and `Y` are independent
measurable real-valued random variables on a probability space `P` whose sum `X + Y` has a
Gaussian distribution `gaussianReal m v`, then both `X` and `Y` have Gaussian laws. -/
theorem ProbabilityTheory.IndepFun.hasGaussianLaw_of_hasLaw_add_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hXY : IndepFun X Y P) (hX : Measurable X) (hY : Measurable Y)
    {m : ℝ} {v : ℝ≥0} (hadd : HasLaw (X + Y) (gaussianReal m v) P) :
    HasGaussianLaw X P ∧ HasGaussianLaw Y P := by
  have hconv : P.map X ∗ P.map Y = gaussianReal m v := by
    rw [← hXY.map_add_eq_map_conv_map hX hY]
    exact hadd.map_eq
  have _ : IsProbabilityMeasure (P.map X) := inferInstance
  have _ : IsProbabilityMeasure (P.map Y) := inferInstance
  obtain ⟨hgX, hgY⟩ := ProbabilityTheory.isGaussian_of_conv_eq_gaussianReal hconv
  exact ⟨hgX.hasGaussianLaw hX.aemeasurable, hgY.hasGaussianLaw hY.aemeasurable⟩

end CramerOneDim

section CramerMultivariate

/-- **Multivariate Cramér decomposition theorem.** If `μ₁` and `μ₂` are Borel probability
measures on a finite-dimensional real inner-product space `E` whose convolution `μ₁ ∗ μ₂` is
Gaussian, then both `μ₁` and `μ₂` are Gaussian. -/
theorem ProbabilityTheory.isGaussian_of_conv_eq_isGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ₁ μ₂ : Measure E} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hconv : IsGaussian (μ₁ ∗ μ₂)) :
    IsGaussian μ₁ ∧ IsGaussian μ₂ := by
  have hproj : ∀ L : StrongDual ℝ E, IsGaussian (μ₁.map L) ∧ IsGaussian (μ₂.map L) := by
    intro L
    have hmap_conv : (μ₁ ∗ μ₂).map L = μ₁.map L ∗ μ₂.map L := by
      apply Measure.ext_of_charFun
      ext t
      rw [charFun_conv, charFun_eq_charFunDual_toDualMap, charFun_eq_charFunDual_toDualMap,
        charFun_eq_charFunDual_toDualMap, charFunDual_map, charFunDual_map, charFunDual_map,
        charFunDual_conv]
    have hgL : IsGaussian ((μ₁ ∗ μ₂).map L) := isGaussian_map L
    rw [hmap_conv] at hgL
    have _ : IsProbabilityMeasure (μ₁.map L) := inferInstance
    have _ : IsProbabilityMeasure (μ₂.map L) := inferInstance
    exact ProbabilityTheory.isGaussian_of_conv_eq_gaussianReal hgL.eq_gaussianReal
  exact ⟨isGaussian_of_map_eq_gaussianReal fun L ↦
      ⟨_, _, (hproj L).1.eq_gaussianReal⟩,
    isGaussian_of_map_eq_gaussianReal fun L ↦
      ⟨_, _, (hproj L).2.eq_gaussianReal⟩⟩

end CramerMultivariate

section SubspaceSupport

/-- **Orthogonal-complement support criterion for probability measures.** A Borel probability
measure `ω` on a finite-dimensional real inner-product space `E` is supported in a linear
subspace `K : Submodule ℝ E` (`ω (K : Set E)ᶜ = 0`) if and only if its characteristic function
equals `1` identically on `Kᗮ`. -/
theorem MeasureTheory.measure_compl_submodule_eq_zero_iff_charFun_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (ω : Measure E) [IsProbabilityMeasure ω] (K : Submodule ℝ E) :
    ω (K : Set E)ᶜ = 0 ↔ ∀ y ∈ Kᗮ, charFun ω y = 1 := by
  constructor
  · intro hsupp y hy
    have hae : ∀ᵐ x ∂ω, x ∈ K := by
      rwa [ae_iff]
    rw [charFun_apply]
    have hcongr : (fun x : E ↦ Complex.exp ((⟪x, y⟫) * I)) =ᵐ[ω] fun _ ↦ (1 : ℂ) := by
      filter_upwards [hae] with x hx
      have h0 : ⟪x, y⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hx hy
      simp [h0]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
  · intro hcf
    let b := Module.finBasis ℝ Kᗮ
    have hnull_basis : ∀ i : Fin (Module.finrank ℝ Kᗮ), ω {x : E | ⟪(b i : E), x⟫ ≠ 0} = 0 := by
      intro i
      let L : E → ℝ := fun x ↦ ⟪(b i : E), x⟫
      have hmap_eq : ω.map L = Measure.dirac 0 := by
        apply Measure.ext_of_charFun
        ext t
        have hmap_cf : charFun (ω.map L) t = charFun ω (t • (b i : E)) := by
          rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          simp only [L, RCLike.inner_apply, conj_trivial, real_inner_smul_right,
            real_inner_comm (b i : E) x]
        rw [hmap_cf, charFun_dirac]
        have hmem : t • (b i : E) ∈ Kᗮ := Kᗮ.smul_mem t (b i).property
        rw [hcf (t • (b i : E)) hmem]
        simp
      have hmeas_set : MeasurableSet ({0} : Set ℝ)ᶜ := (measurableSet_singleton 0).compl
      have h0 := congrArg (fun ν : Measure ℝ ↦ ν ({0} : Set ℝ)ᶜ) hmap_eq
      rw [Measure.map_apply (by fun_prop) hmeas_set, Measure.dirac_apply' _ hmeas_set] at h0
      simpa [L, Set.preimage, Set.mem_compl_iff, Set.mem_singleton_iff] using h0
    have hsub : (K : Set E)ᶜ ⊆ ⋃ i : Fin (Module.finrank ℝ Kᗮ), {x : E | ⟪(b i : E), x⟫ ≠ 0} := by
      intro x hx
      rw [Set.mem_compl_iff, SetLike.mem_coe, ← Submodule.orthogonal_orthogonal K,
        Submodule.mem_orthogonal] at hx
      push Not at hx
      obtain ⟨y, hyK, hyx⟩ := hx
      by_contra hnone
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hnone
      have hy_expand := b.sum_repr ⟨y, hyK⟩
      have hval : ⟪y, x⟫ = 0 := by
        have hy_coe : y = ∑ i, b.repr ⟨y, hyK⟩ i • (b i : E) := by
          have hv := congrArg Subtype.val hy_expand.symm
          simpa only [Submodule.coe_sum, SetLike.val_smul] using hv
        rw [hy_coe, sum_inner]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [real_inner_smul_left, hnone i, mul_zero]
      exact hyx hval
    exact measure_mono_null hsub (measure_iUnion_null hnull_basis)

/-- **Symmetric Gaussian characteristic function operator representation.** Every symmetric
Gaussian measure `γ` (`IsGaussian γ` and `γ.map (-id) = γ`) on a finite-dimensional real
inner-product space `E` has characteristic function `charFun γ y = Complex.exp (-⟪A y, y⟫)` for
a symmetric positive-semidefinite linear operator `A : E →ₗ[ℝ] E`. -/
theorem ProbabilityTheory.isGaussian_charFun_exp_neg_inner_self
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (γ : Measure E) [IsGaussian γ] (hsymm : γ.map (-id) = γ) :
    ∃ A : E →ₗ[ℝ] E, A.IsSymmetric ∧ (∀ y : E, 0 ≤ ⟪A y, y⟫) ∧
      ∀ y : E, charFun γ y = Complex.exp (-⟪A y, y⟫) := by
  have hmean : (∫ x, x ∂γ) = 0 := by
    have h1 : ∫ x, x ∂(γ.map (-id)) = -∫ x, x ∂γ := by
      rw [integral_map (by fun_prop) (by fun_prop)]
      simpa using integral_neg (fun x : E ↦ x)
    rw [hsymm] at h1
    have hadd : (2 : ℝ) • (∫ x, x ∂γ) = 0 := by
      rw [two_smul]
      nth_rw 2 [h1]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp hadd).resolve_left (by norm_num)
  let A : E →ₗ[ℝ] E :=
    { toFun := fun y ↦ (1 / 2 : ℝ) • (InnerProductSpace.toDual ℝ E).symm (covarianceBilin γ y)
      map_add' := fun x y ↦ by simp [smul_add]
      map_smul' := fun r x ↦ by simp [smul_smul, mul_comm] }
  have hA_inner : ∀ u v : E, ⟪A u, v⟫ = (1 / 2 : ℝ) * covarianceBilin γ u v := by
    intro u v
    simp [A, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
  have hA_symm : A.IsSymmetric := by
    intro u v
    have hcov_symm := (isPosSemidef_covarianceBilin (μ := γ)).isSymm
    rw [← real_inner_comm u (A v), hA_inner u v, hA_inner v u]
    congr 1
    exact hcov_symm.eq u v
  have hA_pos : ∀ y : E, 0 ≤ ⟪A y, y⟫ := by
    intro y
    rw [hA_inner]
    exact mul_nonneg (by norm_num) (isPosSemidef_covarianceBilin.nonneg y)
  refine ⟨A, hA_symm, hA_pos, fun y ↦ ?_⟩
  rw [IsGaussian.charFun_eq']
  simp only [id_eq]
  rw [hmean, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hA_inner]
  congr 1
  push_cast
  ring

/-- **Existence and uniqueness of symmetric Gaussian measures with prescribed quadratic form.**
For every symmetric positive-semidefinite operator `A : E →ₗ[ℝ] E` on a finite-dimensional real
inner-product space `E`, there exists a unique symmetric Gaussian measure `γ` on `E` whose
characteristic function is `charFun γ y = Complex.exp (-⟪A y, y⟫)`. -/
theorem ProbabilityTheory.existsUnique_isGaussian_charFun_exp_neg_inner_self
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (A : E →ₗ[ℝ] E) (hA_symm : A.IsSymmetric) (hA_pos : ∀ y : E, 0 ≤ ⟪A y, y⟫) :
    ∃! γ : Measure E, IsGaussian γ ∧ γ.map (-id) = γ ∧
      ∀ y : E, charFun γ y = Complex.exp (-⟪A y, y⟫) := by
  let b := stdOrthonormalBasis ℝ E
  let d : ℕ := Module.finrank ℝ E
  let S : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ 2 * ⟪A (b j), b i⟫
  have hS_symm : S.IsSymm := by
    ext i j
    simp only [S, Matrix.transpose_apply, Matrix.of_apply]
    rw [hA_symm (b i) (b j), real_inner_comm]
  have hS_pos : S.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hS_symm, fun x ↦ ?_⟩
    let v : E := ∑ i, star (x i) • b i
    have hdot : star x ⬝ᵥ S.mulVec x = 2 * ⟪A v, v⟫ := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, S, Matrix.of_apply, v, map_sum,
        map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdot]
    exact mul_nonneg (by norm_num) (hA_pos v)
  let γ₀ : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 S
  let γ : Measure E := γ₀.map b.repr.symm
  have hγ_gauss : IsGaussian γ := isGaussian_map b.repr.symm.toContinuousLinearMap
  have hγ_cf : ∀ y : E, charFun γ y = Complex.exp (-⟪A y, y⟫) := by
    intro y
    have hmap : charFun γ y = charFun γ₀ (b.repr y) := by
      rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply]
      congr with x
      have hinner : ⟪b.repr.symm x, y⟫ = ⟪x, b.repr y⟫ := by
        calc ⟪b.repr.symm x, y⟫ = ⟪b.repr (b.repr.symm x), b.repr y⟫ :=
              (b.repr.inner_map_map _ _).symm
          _ = ⟪x, b.repr y⟫ := by rw [b.repr.apply_symm_apply]
      rw [hinner]
    rw [hmap, charFun_multivariateGaussian hS_pos]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    congr 2
    have hy : y = ∑ i, (b.repr y).ofLp i • b i := (b.sum_repr y).symm
    have hquad : (b.repr y).ofLp ⬝ᵥ S.mulVec (b.repr y).ofLp = 2 * ⟪A y, y⟫ := by
      calc (b.repr y).ofLp ⬝ᵥ S.mulVec (b.repr y).ofLp
        _ = 2 * ⟪A (∑ j, (b.repr y).ofLp j • b j), ∑ i, (b.repr y).ofLp i • b i⟫ := by
            simp only [dotProduct, Matrix.mulVec, S, Matrix.of_apply, map_sum, map_smul,
              sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
        _ = 2 * ⟪A y, y⟫ := by rw [← hy]
    rw [hquad]
    push_cast
    ring
  have hγ_symm : γ.map (-id) = γ := by
    apply Measure.ext_of_charFun
    ext y
    have hneg_map : charFun (γ.map (-id)) y = charFun γ (-y) := by
      rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply]
      congr with x
      simp [inner_neg_left, inner_neg_right]
    rw [hneg_map, hγ_cf (-y), hγ_cf y]
    simp [map_neg, inner_neg_left, inner_neg_right]
  refine ⟨γ, ⟨hγ_gauss, hγ_symm, hγ_cf⟩, fun γ' ⟨_, _, hγ'_cf⟩ ↦ ?_⟩
  apply Measure.ext_of_charFun
  ext y
  rw [hγ'_cf y, hγ_cf y]

/-- **Subspace support characterization for symmetric Gaussians.** Let `γ` be a symmetric
Gaussian measure on a finite-dimensional real inner-product space `E` with characteristic function
`charFun γ y = Complex.exp (-⟪A y, y⟫)` for a symmetric positive-semidefinite operator
`A : E →ₗ[ℝ] E`. Then `γ` is supported in a subspace `G : Submodule ℝ E` (`γ (G : Set E)ᶜ = 0`)
if and only if `Gᗮ ⊆ LinearMap.ker A`. -/
theorem ProbabilityTheory.isGaussian_measure_compl_submodule_eq_zero_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (γ : Measure E) [IsGaussian γ] (A : E →ₗ[ℝ] E)
    (hA_symm : A.IsSymmetric) (hA_pos : ∀ y : E, 0 ≤ ⟪A y, y⟫)
    (hcf : ∀ y : E, charFun γ y = Complex.exp (-⟪A y, y⟫))
    (G : Submodule ℝ E) :
    γ (G : Set E)ᶜ = 0 ↔ ∀ y ∈ Gᗮ, A y = 0 := by
  rw [MeasureTheory.measure_compl_submodule_eq_zero_iff_charFun_eq_one γ G]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ by simp [hcf y, h y hy]⟩
  have h1 := h y hy
  rw [hcf y] at h1
  have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) h1
  simp only [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, norm_one,
    Real.exp_eq_one_iff, neg_eq_zero] at hnorm
  have horth : ∀ z : E, ⟪A y, z⟫ = 0 := by
    intro z
    let t : ℝ := -⟪A y, z⟫ / (⟪A z, z⟫ + 1)
    have hden : 0 < ⟪A z, z⟫ + 1 := by linarith [hA_pos z]
    have hquad : 0 ≤ ⟪A (y + t • z), y + t • z⟫ := hA_pos (y + t • z)
    have hexp :
        ⟪A (y + t • z), y + t • z⟫ =
          2 * t * ⟪A y, z⟫ + t ^ 2 * ⟪A z, z⟫ := by
      calc ⟪A (y + t • z), y + t • z⟫
        _ = ⟪A y, y⟫ + t * ⟪A y, z⟫ + t * ⟪A z, y⟫ + t ^ 2 * ⟪A z, z⟫ := by
            simp only [map_add, map_smul, inner_add_left, inner_add_right,
              real_inner_smul_left, real_inner_smul_right]
            ring
        _ = 2 * t * ⟪A y, z⟫ + t ^ 2 * ⟪A z, z⟫ := by
            rw [hnorm, hA_symm z y, real_inner_comm z (A y)]
            ring
    rw [hexp] at hquad
    have hnum :
        2 * t * ⟪A y, z⟫ + t ^ 2 * ⟪A z, z⟫ =
          -(⟪A y, z⟫ ^ 2 * (⟪A z, z⟫ + 2)) / (⟪A z, z⟫ + 1) ^ 2 := by
      dsimp [t]
      field_simp [hden.ne']
      ring
    rw [hnum, div_nonneg_iff] at hquad
    have hden_sq : 0 < (⟪A z, z⟫ + 1) ^ 2 := sq_pos_of_pos hden
    have hnum_nonneg : 0 ≤ -(⟪A y, z⟫ ^ 2 * (⟪A z, z⟫ + 2)) := by
      rcases hquad with ⟨hn, _⟩ | ⟨_, hd⟩
      · exact hn
      · linarith
    have hpos_fac : 0 < ⟪A z, z⟫ + 2 := by linarith [hA_pos z]
    have hsq_le : ⟪A y, z⟫ ^ 2 ≤ 0 := by nlinarith
    nlinarith [sq_nonneg ⟪A y, z⟫]
  have hself : ⟪A y, A y⟫ = 0 := horth (A y)
  exact inner_self_eq_zero.mp hself

end SubspaceSupport

section Witnesses

/-- **Non-vacuity witness for Cramér's decomposition theorem.** Non-degenerate Gaussian laws
`gaussianReal 1 2` and `gaussianReal (-1) 3` convolve to `gaussianReal 0 5`. -/
theorem ProbabilityTheory.exists_conv_eq_gaussianReal_witness :
    ∃ (μ₁ μ₂ : Measure ℝ) (_ : IsProbabilityMeasure μ₁) (_ : IsProbabilityMeasure μ₂),
      μ₁ ≠ Measure.dirac 1 ∧ μ₂ ≠ Measure.dirac (-1) ∧
      μ₁ ∗ μ₂ = gaussianReal 0 5 := by
  refine ⟨gaussianReal 1 2, gaussianReal (-1) 3, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun ν : Measure ℝ ↦ charFun ν 1) h
    rw [charFun_gaussianReal, charFun_dirac] at h1
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) h1
    rw [Complex.norm_exp, Complex.norm_exp] at hnorm
    have hre1 : (((1 : ℝ) : ℂ) * (1 : ℝ) * I - ((2 : ℝ≥0) : ℂ) * (1 : ℝ) ^ 2 / 2).re = -1 := by simp
    have hre2 : ((⟪(1 : ℝ), (1 : ℝ)⟫ : ℂ) * I).re = 0 := by simp
    rw [hre1, hre2, Real.exp_zero] at hnorm
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  · intro h
    have h1 := congrArg (fun ν : Measure ℝ ↦ charFun ν 1) h
    rw [charFun_gaussianReal, charFun_dirac] at h1
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) h1
    rw [Complex.norm_exp, Complex.norm_exp] at hnorm
    have hre1 : (((1 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) * I - ((3 : ℝ≥0) : ℂ) * (1 : ℝ) ^ 2 / 2).re =
        -(3 : ℝ) / 2 := by
      simp
      ring
    have hre2 : ((⟪(-1 : ℝ), (1 : ℝ)⟫ : ℂ) * I).re = 0 := by simp
    rw [hre1, hre2, Real.exp_zero] at hnorm
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(3 : ℝ) / 2 < 0)]
  · apply Measure.ext_of_charFun
    ext t
    rw [charFun_conv, charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring

private lemma not_isGaussian_map_cast_poissonMeasure {r : ℝ≥0} (hr : 0 < r) :
    ¬ IsGaussian (Po(ℝ, r)) := by
  intro hg
  let m₁ : ℝ := ∫ x, x ∂Po(ℝ, r)
  let v₁ : ℝ≥0 := (variance id Po(ℝ, r)).toNNReal
  have hpo : Po(ℝ, r) = gaussianReal m₁ v₁ := hg.eq_gaussianReal
  have h2pi := congrArg (fun ν : Measure ℝ ↦ charFun ν (2 * Real.pi)) hpo
  rw [charFun_map_cast_poissonMeasure, charFun_gaussianReal] at h2pi
  have hexp_2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * I) = 1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨1, ?_⟩
    push_cast
    ring
  rw [hexp_2pi, sub_self, mul_zero, Complex.exp_zero] at h2pi
  have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) h2pi
  rw [norm_one, Complex.norm_exp] at hnorm
  have hpi2 : (((2 * Real.pi : ℝ) : ℂ) ^ 2) = (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hre :
      (((2 * Real.pi : ℝ) : ℂ) * (m₁ : ℂ) * I - (v₁ : ℂ) * ((2 * Real.pi : ℝ) : ℂ) ^ 2 / 2).re =
        -(v₁ : ℝ) * (2 * Real.pi) ^ 2 / 2 := by
    rw [hpi2]
    have h1 : (((2 * Real.pi : ℝ) : ℂ) * (m₁ : ℂ) * I).re = 0 := by simp
    have h2 : ((v₁ : ℂ) * (((2 * Real.pi) ^ 2 : ℝ) : ℂ) / 2) =
        (((v₁ : ℝ) * (2 * Real.pi) ^ 2 / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [Complex.sub_re, h1, h2, Complex.ofReal_re]
    ring
  rw [hre, eq_comm, Real.exp_eq_one_iff] at hnorm
  have hv1_zero : (v₁ : ℝ) = 0 := by
    have hpi_ne : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
    have hnorm2 : -(v₁ : ℝ) * (2 * Real.pi) ^ 2 = 0 := by linarith
    exact neg_eq_zero.mp ((mul_eq_zero.mp hnorm2).resolve_right hpi_ne)
  have hv1 : v₁ = 0 := NNReal.coe_eq_zero.mp hv1_zero
  rw [hv1, gaussianReal_zero_var] at hpo
  have hpi := congrArg (fun ν : Measure ℝ ↦ ‖charFun ν Real.pi‖) hpo
  rw [charFun_map_cast_poissonMeasure, charFun_dirac, Complex.norm_exp, Complex.norm_exp] at hpi
  have hexp_pi : Complex.exp ((Real.pi : ℂ) * I) = -1 := Complex.exp_pi_mul_I
  rw [hexp_pi] at hpi
  have hre_po : ((r : ℂ) * (-1 - 1)).re = -2 * (r : ℝ) := by simp; ring
  have hre_dir : ((⟪m₁, Real.pi⟫ : ℂ) * I).re = 0 := by simp
  rw [hre_po, hre_dir, Real.exp_zero] at hpi
  have hr0 : -2 * (r : ℝ) = 0 := by simpa [Real.exp_eq_one_iff] using hpi
  linarith [show (0 : ℝ) < r from hr]

/-- **Sharpness witness for Cramér's decomposition theorem.** The real Poisson measures
`Po(ℝ, 1)` and `Po(ℝ, 2)` satisfy `Po(ℝ, 1) ∗ Po(ℝ, 2) = Po(ℝ, 3)` while neither summand is
Gaussian, showing that the Gaussian target hypothesis cannot be weakened to infinitely divisible
laws. -/
theorem ProbabilityTheory.exists_not_isGaussian_conv_eq_poisson_witness :
    ∃ (μ₁ μ₂ : Measure ℝ) (_ : IsProbabilityMeasure μ₁) (_ : IsProbabilityMeasure μ₂),
      ¬ IsGaussian μ₁ ∧ ¬ IsGaussian μ₂ ∧ μ₁ ∗ μ₂ = Po(ℝ, 3) := by
  refine ⟨Po(ℝ, 1), Po(ℝ, 2), inferInstance, inferInstance,
    not_isGaussian_map_cast_poissonMeasure zero_lt_one,
    not_isGaussian_map_cast_poissonMeasure zero_lt_two, ?_⟩
  rw [map_cast_poissonMeasure_conv]
  norm_num

end Witnesses
