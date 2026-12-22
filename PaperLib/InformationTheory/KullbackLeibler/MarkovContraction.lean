module

public import PaperLib.InformationTheory.KullbackLeibler.MarkovTensorization
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Moments.Covariance

import PaperLib.InformationTheory.KullbackLeibler.Talagrand
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Basic
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Power-Law Contraction, Invariant-Law $T_1$, and Correlation Decay for Markov Kernels

This module builds on Djellout–Guillin–Wu trajectory tensorization
(`PaperLib.InformationTheory.KullbackLeibler.MarkovTensorization`) to establish power-law
`T₁` and `W₁` propagation along Markov kernel powers, an automatic stationary `T₁` inequality for
invariant probability measures, exponential covariance decay for Lipschitz observables, and
concrete Gaussian AR(1) and two-state lazy flip chain witnesses:

1. **Power-law contraction and `T₁` propagation**:
   `ProbabilityTheory.Kernel.hasTransportEntropy_pow`,
   `ProbabilityTheory.Kernel.hasTransportEntropy_pow_uniform`,
   `ProbabilityTheory.Kernel.wassersteinEDist_one_pow_le`,
   `ProbabilityTheory.Kernel.lipschitzWith_integral_pow`,
   `ProbabilityTheory.Kernel.hasTransportEntropy_pow_geometric`,
   `ProbabilityTheory.Kernel.hasTransportEntropy_pow_le_geom`,
   `ProbabilityTheory.Kernel.hasTransportEntropy_comp_pow`, and
   `ProbabilityTheory.Kernel.hasTransportEntropy_comp_pow_uniform`.
2. **Stationary `T₁` inequality for invariant measures**:
   `ProbabilityTheory.Kernel.hasTransportEntropy_of_invariant` proves that every `κ`-invariant
   probability measure `μ_inv` (`κ.Invariant μ_inv`) under uniform one-step `T₁(c)` and
   `1`-Wasserstein contraction `γ < 1` automatically satisfies
   `HasTransportEntropy μ_inv (c / (1 - γ ^ 2))`
   with no extra moment hypothesis.
3. **Exponential correlation decay for Lipschitz observables**:
   `ProbabilityTheory.Kernel.abs_covariance_markovChainLaw_dirac_le`,
   `ProbabilityTheory.Kernel.abs_covariance_markovChainLaw_dirac_le_geom`,
   `ProbabilityTheory.Kernel.abs_covariance_markovChainLaw_le`, and
   `ProbabilityTheory.Kernel.abs_covariance_markovChainLaw_invariant_le`.
4. **Concrete non-vacuity witnesses**:
   `ProbabilityTheory.Kernel.ar1Kernel` (contracting Gaussian AR(1) chains on `ℝ` with stationary
   law `gaussianReal 0 (v / (1 - a ^ 2))`) and `ProbabilityTheory.Kernel.twoStateFlipKernel`
   (lazy two-state flip chains on `{-1, 1} ⊂ ℝ`).

## Main declarations

* `ProbabilityTheory.Kernel.hasTransportEntropy_pow`,
  `ProbabilityTheory.Kernel.hasTransportEntropy_pow_uniform`,
  `ProbabilityTheory.Kernel.wassersteinEDist_one_pow_le`,
  `ProbabilityTheory.Kernel.lipschitzWith_integral_pow`,
  `ProbabilityTheory.Kernel.hasTransportEntropy_pow_geometric`,
  `ProbabilityTheory.Kernel.hasTransportEntropy_pow_le_geom`,
  `ProbabilityTheory.Kernel.hasTransportEntropy_comp_pow`,
  `ProbabilityTheory.Kernel.hasTransportEntropy_comp_pow_uniform`.
* `ProbabilityTheory.Kernel.hasTransportEntropy_of_invariant`.
* `ProbabilityTheory.Kernel.abs_covariance_markovChainLaw_dirac_le`,
  `ProbabilityTheory.Kernel.abs_covariance_markovChainLaw_dirac_le_geom`,
  `ProbabilityTheory.Kernel.abs_covariance_markovChainLaw_le`,
  `ProbabilityTheory.Kernel.abs_covariance_markovChainLaw_invariant_le`.
* `ProbabilityTheory.Kernel.ar1Kernel`,
  `ProbabilityTheory.Kernel.wassersteinEDist_one_ar1Kernel_le`,
  `ProbabilityTheory.Kernel.ar1Kernel_invariant_gaussianReal`,
  `ProbabilityTheory.Kernel.twoStateFlipKernel`,
  `ProbabilityTheory.Kernel.hasTransportEntropy_twoStateFlipKernel`,
  `ProbabilityTheory.Kernel.wassersteinEDist_one_twoStateFlipKernel_le`,
  `ProbabilityTheory.Kernel.abs_covariance_markovChainLaw_twoStateFlipKernel_le`.

## References

* Muhammad Abdullah Naeem, Miroslav Pajic, *Transportation-Inequalities, Lyapunov Stability and
  Sampling for Dynamical Systems on Continuous State Space*, arXiv:2205.12448 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.Kernel

private lemma comp_dirac_eq {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) (x : X) :
    κ ∘ₘ Measure.dirac x = κ x := by
  ext s hs; rw [Measure.bind_apply hs κ.aemeasurable, lintegral_dirac' x (κ.measurable_coe hs)]

private lemma lipschitzWith_abs_comp {α : Type*} [PseudoMetricSpace α] {K : ℝ≥0} {f : α → ℝ}
    (hf : LipschitzWith K f) : LipschitzWith K (fun x ↦ |f x|) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [Real.dist_eq] using
      (abs_abs_sub_abs_le_abs_sub (f x) (f y)).trans
        (by rw [← Real.dist_eq]; exact hf.dist_le_mul x y)

private lemma abs_integral_sub_integral_le_of_wassersteinEDist_one_le {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {K M : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith K f) (hμ : Integrable f μ) (hν : Integrable f ν)
    (hW : TauCeti.wassersteinEDist 1 μ ν ≤ (M : ℝ≥0∞)) :
    |∫ z, f z ∂μ - ∫ z, f z ∂ν| ≤ (K : ℝ) * (M : ℝ) := by
  by_cases hK : K = 0
  · subst hK
    have hconst : ∀ z₁ z₂ : X, f z₁ = f z₂ := fun z₁ z₂ ↦ by
      have hd := hf.dist_le_mul z₁ z₂
      simp only [NNReal.coe_zero, zero_mul, dist_le_zero] at hd
      exact hd
    obtain ⟨z₀⟩ := μ.nonempty_of_neZero
    have h1 : ∫ z, f z ∂μ = f z₀ := by
      rw [integral_congr_ae (.of_forall fun z ↦ hconst z z₀), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    have h2 : ∫ z, f z ∂ν = f z₀ := by
      rw [integral_congr_ae (.of_forall fun z ↦ hconst z z₀), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    simp [h1, h2]
  · have hK_pos : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK)
    let g : X → ℝ := fun z ↦ (K : ℝ)⁻¹ * f z
    have hg : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hK_pos), ← Real.dist_eq, inv_mul_le_iff₀ hK_pos]
      exact hf.dist_le_mul z₁ z₂
    have hpos_le : (K : ℝ)⁻¹ * (∫ z, f z ∂μ - ∫ z, f z ∂ν) ≤ (M : ℝ) := by
      have h1 := (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg
        (hμ.const_mul _) (hν.const_mul _)).trans hW
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff M.coe_nonneg] at h1
      simpa [g, integral_const_mul, mul_sub] using h1
    have hneg_le : -((K : ℝ)⁻¹ * (∫ z, f z ∂μ - ∫ z, f z ∂ν)) ≤ (M : ℝ) := by
      have h1 := (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg.neg
        (hμ.const_mul _).neg (hν.const_mul _).neg).trans hW
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff M.coe_nonneg] at h1
      simp only [g, Pi.neg_apply, integral_neg, integral_const_mul] at h1
      linarith
    have habs : |(K : ℝ)⁻¹ * (∫ z, f z ∂μ - ∫ z, f z ∂ν)| ≤ (M : ℝ) :=
      abs_le.mpr ⟨by linarith, hpos_le⟩
    rwa [abs_mul, abs_of_pos (inv_pos.mpr hK_pos), inv_mul_le_iff₀ hK_pos] at habs

private lemma hasSubgaussianMGF_compProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {η : Kernel α β} [IsMarkovKernel η]
    {X : α → ℝ} {Y : α → β → ℝ} {cX cY : ℝ≥0}
    (hX_meas : Measurable X) (hY_meas : Measurable (Function.uncurry Y))
    (hX : ProbabilityTheory.HasSubgaussianMGF X cX μ)
    (hY : ∀ a, ProbabilityTheory.HasSubgaussianMGF (Y a) cY (η a)) :
    ProbabilityTheory.HasSubgaussianMGF
      (fun p : α × β ↦ X p.1 + Y p.1 p.2) (cX + cY) (μ ⊗ₘ η) := by
  have hint : ∀ t : ℝ, Integrable (fun p : α × β ↦ Real.exp (t * (X p.1 + Y p.1 p.2))) (μ ⊗ₘ η) :=
    fun t ↦ by
    have heq : (fun p : α × β ↦ Real.exp (t * (X p.1 + Y p.1 p.2))) =
        (fun p : α × β ↦ Real.exp (t * X p.1)) * (fun p : α × β ↦ Real.exp (t * Y p.1 p.2)) := by
      funext p; rw [Pi.mul_apply, mul_add, Real.exp_add]
    rw [heq]
    have h1 : MemLp (fun p : α × β ↦ Real.exp (t * X p.1)) 2 (μ ⊗ₘ η) :=
      (hX.memLp_exp_mul t 2).comp_measurePreserving ⟨measurable_fst, Measure.fst_compProd μ η⟩
    have h2 : MemLp (fun p : α × β ↦ Real.exp (t * Y p.1 p.2)) 2 (μ ⊗ₘ η) := by
      have hm2 : Measurable (fun p : α × β ↦ Real.exp (t * Y p.1 p.2)) :=
        Real.measurable_exp.comp (measurable_const.mul hY_meas)
      rw [memLp_two_iff_integrable_sq hm2.aestronglyMeasurable]
      have hsq_eq : (fun p : α × β ↦ Real.exp (t * Y p.1 p.2) ^ 2) =
          Function.uncurry (fun a b ↦ Real.exp ((2 * t) * Y a b)) := by
        funext p; rw [Function.uncurry_apply_pair, ← exp_natCast_mul]; congr 1; ring
      have hm_sq : Measurable (Function.uncurry (fun a b ↦ Real.exp ((2 * t) * Y a b))) :=
        Real.measurable_exp.comp (measurable_const.mul hY_meas)
      rw [hsq_eq, Measure.integrable_compProd_iff hm_sq.aestronglyMeasurable]
      refine ⟨.of_forall fun a ↦ (hY a).integrable_exp_mul (2 * t), ?_⟩
      refine Integrable.mono' (integrable_const (Real.exp ((cY : ℝ) * (2 * t) ^ 2 / 2)))
        hm_sq.norm.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable
        (.of_forall fun a ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hnorm : ∫ b, ‖Real.exp ((2 * t) * Y a b)‖ ∂(η a) = mgf (Y a) (η a) (2 * t) := by
        rw [mgf]
        refine integral_congr_ae (.of_forall fun b ↦ ?_)
        dsimp only; rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      simp only [Function.uncurry_apply_pair, hnorm]; exact (hY a).mgf_le (2 * t)
    exact h1.integrable_mul h2
  refine ⟨hint, fun t ↦ ?_⟩
  rw [mgf, Measure.integral_compProd (hint t)]
  have hinner : ∀ a : α, ∫ b, Real.exp (t * (X a + Y a b)) ∂(η a) =
      Real.exp (t * X a) * mgf (Y a) (η a) t := fun a ↦ by
    have heq : (fun b ↦ Real.exp (t * (X a + Y a b))) =
        fun b ↦ Real.exp (t * X a) * Real.exp (t * Y a b) := by
      funext b; rw [mul_add, Real.exp_add]
    rw [heq, integral_const_mul, mgf]
  simp_rw [hinner]
  have hm_exp : Measurable (Function.uncurry fun a b ↦ Real.exp (t * Y a b)) :=
    Real.measurable_exp.comp (measurable_const.mul hY_meas)
  have hmgf_meas : Measurable (fun a : α ↦ mgf (Y a) (η a) t) := by
    simpa only [mgf, Function.uncurry_apply_pair] using
      hm_exp.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hlhs_int : Integrable (fun a : α ↦ Real.exp (t * X a) * mgf (Y a) (η a) t) μ := by
    refine ((hX.integrable_exp_mul t).mul_const (Real.exp ((cY : ℝ) * t ^ 2 / 2))).mono'
      ((Real.measurable_exp.comp
        (measurable_const.mul hX_meas)).mul hmgf_meas).aestronglyMeasurable
      (.of_forall fun a ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg mgf_nonneg]
    exact mul_le_mul_of_nonneg_left ((hY a).mgf_le t) (Real.exp_pos _).le
  calc ∫ a, Real.exp (t * X a) * mgf (Y a) (η a) t ∂μ
      ≤ ∫ a, Real.exp (t * X a) * Real.exp ((cY : ℝ) * t ^ 2 / 2) ∂μ :=
        integral_mono hlhs_int
          ((hX.integrable_exp_mul t).mul_const (Real.exp ((cY : ℝ) * t ^ 2 / 2))) fun a ↦
            mul_le_mul_of_nonneg_left ((hY a).mgf_le t) (Real.exp_pos _).le
    _ = mgf X μ t * Real.exp ((cY : ℝ) * t ^ 2 / 2) := by rw [integral_mul_const, mgf]
    _ ≤ Real.exp ((cX : ℝ) * t ^ 2 / 2) * Real.exp ((cY : ℝ) * t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (hX.mgf_le t) (Real.exp_pos _).le
    _ = Real.exp (((cX + cY : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
        rw [← Real.exp_add, NNReal.coe_add]; ring_nf

private lemma hasSubgaussianMGF_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {Y : Ω → Ω'} {X : Ω' → ℝ} {c : ℝ≥0}
    (hY : Measurable Y) (hX : Measurable X) (h : ProbabilityTheory.HasSubgaussianMGF (X ∘ Y) c μ) :
    ProbabilityTheory.HasSubgaussianMGF X c (μ.map Y) := by
  rw [← ProbabilityTheory.HasSubgaussianMGF.id_map_iff hX.aemeasurable, Measure.map_map hX hY]
  exact (ProbabilityTheory.HasSubgaussianMGF.id_map_iff (hX.comp hY).aemeasurable).mpr h

/-! ### Power-law contraction, invariant-law $T_1$, correlation decay, and witnesses -/

section PowerContractionAndCorrelationDecay

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [StandardBorelSpace X]

/-- **`N`-step marginal `T₁` inequality**: for every `x : X` and `N : ℕ`, the `N`-step transition
law `(κ ^ N) x` satisfies `HasTransportEntropy` with constant `dgwSubgaussianConst c γ N`. -/
theorem hasTransportEntropy_pow (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    (x : X) (N : ℕ) :
    InformationTheory.HasTransportEntropy ((κ ^ N) x) (dgwSubgaussianConst c γ N) := by
  cases N with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, dgwSubgaussianConst_zero]
    exact InformationTheory.hasTransportEntropy_dirac_zero measurable_edist x
  | succ N =>
    have hproj_lip :
        LipschitzWith 1 (fun w : PiLp 1 (fun _ : Fin (N + 1) ↦ X) ↦ (w (Fin.last N) : X)) :=
      LipschitzWith.of_edist_le fun w w' ↦ by simpa using PiLp.edist_apply_le w w' (Fin.last N)
    have hproj_meas :
        Measurable (fun w : PiLp 1 (fun _ : Fin (N + 1) ↦ X) ↦ (w (Fin.last N) : X)) :=
      (measurable_pi_apply (Fin.last N)).comp (WithLp.measurable_ofLp 1 _)
    have hpref_meas : Measurable (fun ω : ℕ → X ↦ fun i : Fin (N + 1) ↦ ω (i.val + 1)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i.val + 1)
    have hmap : ((TauCeti.Probability.markovChainLaw (Measure.dirac x) κ).map
        (fun ω ↦ WithLp.toLp 1 (fun i : Fin (N + 1) ↦ ω (i.val + 1)))).map
        (fun w : PiLp 1 (fun _ : Fin (N + 1) ↦ X) ↦ (w (Fin.last N) : X)) = (κ ^ (N + 1)) x := by
      have hcomp_lp : (fun ω : ℕ → X ↦ WithLp.toLp 1 (fun i : Fin (N + 1) ↦ ω (i.val + 1))) =
          (WithLp.toLp 1) ∘ (fun ω : ℕ → X ↦ fun i : Fin (N + 1) ↦ ω (i.val + 1)) := rfl
      rw [hcomp_lp, Measure.map_map hproj_meas ((WithLp.measurable_toLp 1 _).comp hpref_meas)]
      have hκN : (κ ^ (N + 1)) x =
          (TauCeti.Probability.markovChainLaw (Measure.dirac x) κ).map (fun ω ↦ ω (N + 1)) :=
        ((Measure.markovChainLaw_map_eval (Measure.dirac x) κ (N + 1)).trans
          (comp_dirac_eq (κ ^ (N + 1)) x)).symm
      have hfun_eq : ((fun w : PiLp 1 (fun _ : Fin (N + 1) ↦ X) ↦ (w (Fin.last N) : X)) ∘
          (WithLp.toLp 1) ∘ (fun ω : ℕ → X ↦ fun i : Fin (N + 1) ↦ ω (i.val + 1))) =
          fun ω : ℕ → X ↦ ω (N + 1) := by
        ext ω; simp [Fin.last]
      rw [hκN, hfun_eq]
    simpa [hmap] using (hasTransportEntropy_markovChainLaw_prefix_succ κ hT hW x (N + 1)).map
      measurable_edist hproj_meas hproj_lip

/-- Linear-in-horizon uniform `N`-step `T₁` bound for `γ < 1`:
`HasTransportEntropy ((κ ^ N) x) (N * c / (1 - γ) ^ 2)`. -/
theorem hasTransportEntropy_pow_uniform (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    (hγ : γ < 1) (x : X) (N : ℕ) :
    InformationTheory.HasTransportEntropy ((κ ^ N) x)
      ⟨(N : ℝ) * (c : ℝ) / (1 - (γ : ℝ)) ^ 2, by
        have hpos : (0 : ℝ) < 1 - (γ : ℝ) := sub_pos.mpr hγ; positivity⟩ := by
  refine (hasTransportEntropy_pow κ hT hW x N).mono ?_
  exact_mod_cast coe_dgwSubgaussianConst_le c hγ N

private lemma kernel_pow_succ_apply {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) (n : ℕ) (z : α) :
    (κ ^ (n + 1)) z = (κ ^ n : Kernel α α) ∘ₘ (κ z) := by
  rw [pow_succ]; exact Kernel.comp_apply (κ ^ n) κ z

/-- **`n`-step `1`-Wasserstein contraction**: `W₁((κ ^ n) x, (κ ^ n) y) ≤ γ ^ n * d(x, y)` for
all `n : ℕ` and `x, y : X`. -/
theorem wassersteinEDist_one_pow_le (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    (n : ℕ) (x y : X) :
    TauCeti.wassersteinEDist 1 ((κ ^ n) x) ((κ ^ n) y) ≤
      ((γ ^ n : ℝ≥0) : ℝ≥0∞) * edist x y := by
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, Kernel.id_apply, pow_zero, ENNReal.coe_one,
      one_mul, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero]
  | succ n ih =>
    rw [kernel_pow_succ_apply κ n x, kernel_pow_succ_apply κ n y]
    have hmom_x : TauCeti.HasFiniteMoment 1 ((κ ^ n : Kernel X X) ∘ₘ (κ x)) := by
      rw [← kernel_pow_succ_apply κ n x]
      exact (hasTransportEntropy_pow κ hT hW x (n + 1)).hasFiniteMoment_one
    have hmom_y : TauCeti.HasFiniteMoment 1 ((κ ^ n : Kernel X X) ∘ₘ (κ y)) := by
      rw [← kernel_pow_succ_apply κ n y]
      exact (hasTransportEntropy_pow κ hT hW y (n + 1)).hasFiniteMoment_one
    calc TauCeti.wassersteinEDist 1 ((κ ^ n : Kernel X X) ∘ₘ (κ x)) ((κ ^ n : Kernel X X) ∘ₘ (κ y))
        ≤ ((γ ^ n : ℝ≥0) : ℝ≥0∞) * TauCeti.wassersteinEDist 1 (κ x) (κ y) :=
          TauCeti.wassersteinEDist_comp_le_mul le_rfl ENNReal.one_ne_top hmom_x hmom_y ih
      _ ≤ ((γ ^ n : ℝ≥0) : ℝ≥0∞) * ((γ : ℝ≥0∞) * edist x y) := mul_le_mul_right (hW x y) _
      _ = ((γ ^ (n + 1) : ℝ≥0) : ℝ≥0∞) * edist x y := by
          rw [← mul_assoc, ← ENNReal.coe_mul, pow_succ]

/-- `n`-step Markov semigroup Lipschitz contraction: if `g : X → ℝ` is `K`-Lipschitz, then
`x ↦ ∫ z, g z ∂((κ ^ n) x)` is `(K * γ ^ n)`-Lipschitz. -/
theorem lipschitzWith_integral_pow (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    (n : ℕ) {K : ℝ≥0} {g : X → ℝ} (hg : LipschitzWith K g) :
    LipschitzWith (K * γ ^ n) (fun x ↦ ∫ z, g z ∂((κ ^ n) x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq]
  have hint_x := (hasTransportEntropy_pow κ hT hW x n).integrable_of_lipschitzWith hg
  have hint_y := (hasTransportEntropy_pow κ hT hW y n).integrable_of_lipschitzWith hg
  have hW_xy : TauCeti.wassersteinEDist 1 ((κ ^ n) x) ((κ ^ n) y) ≤
      ((γ ^ n * nnDist x y : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul, coe_nnreal_ennreal_nnDist]
    exact wassersteinEDist_one_pow_le κ hT hW n x y
  refine (abs_integral_sub_integral_le_of_wassersteinEDist_one_le hg hint_x hint_y hW_xy).trans_eq
    ?_
  simp only [NNReal.coe_mul, NNReal.coe_pow, coe_nnDist]; ring

private lemma hasSubgaussianMGF_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {c : ℝ≥0} (hX : ProbabilityTheory.HasSubgaussianMGF X c μ) (hXY : X =ᵐ[μ] Y) :
    ProbabilityTheory.HasSubgaussianMGF Y c μ where
  integrable_exp_mul t := (hX.integrable_exp_mul t).congr (hXY.mono fun ω hω ↦ by simp [hω])
  mgf_le t := by
    have heq : mgf Y μ t = mgf X μ t :=
      integral_congr_ae (hXY.mono fun ω hω ↦ by dsimp only; rw [hω])
    rw [heq]; exact hX.mgf_le t

/-- Sharp geometric `n`-step `T₁` bound along kernel powers:
`HasTransportEntropy ((κ ^ n) x) (c * ∑ j ∈ Finset.range n, (γ ^ 2) ^ j)`. -/
theorem hasTransportEntropy_pow_geometric (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    (x : X) (n : ℕ) :
    InformationTheory.HasTransportEntropy ((κ ^ n) x)
      (c * ∑ j ∈ Finset.range n, (γ ^ 2) ^ j) := by
  refine InformationTheory.hasTransportEntropy_iff_forall_lipschitzWith_hasSubgaussianMGF'.mpr
    fun f hf ↦ ?_
  induction n generalizing x with
  | zero =>
    have h0 : (κ ^ 0) x = Measure.dirac x := by rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    rw [h0, integral_dirac' _ _ hf.continuous.stronglyMeasurable,
      Finset.range_zero, Finset.sum_empty, mul_zero]
    refine hasSubgaussianMGF_congr_ae ProbabilityTheory.HasSubgaussianMGF.fun_zero ?_
    filter_upwards [ae_eq_dirac' hf.continuous.measurable] with z hz; simp [hz]
  | succ n ih =>
    let Pn : X → ℝ := fun y ↦ ∫ z, f z ∂((κ ^ n) y)
    have hPn_lip : LipschitzWith (γ ^ n) Pn := by
      simpa using lipschitzWith_integral_pow κ hT hW n hf
    have hf_int_n1 : Integrable f ((κ ^ (n + 1)) x) :=
      (hasTransportEntropy_pow κ hT hW x (n + 1)).integrable_of_lipschitzWith hf
    have hf_int_k : Integrable f (((κ ^ n : Kernel X X) ∘ₖ Kernel.const Unit (κ x)) ()) := by
      rwa [← Measure.comp_eq_comp_const_apply, ← kernel_pow_succ_apply κ n x]
    have hmean_eq : ∫ z, f z ∂((κ ^ (n + 1)) x) = ∫ y, Pn y ∂(κ x) := by
      rw [kernel_pow_succ_apply κ n x, Measure.comp_eq_comp_const_apply,
        Kernel.integral_comp hf_int_k, Kernel.const_apply]
    have hprod_sub := hasSubgaussianMGF_compProd
      (hPn_lip.continuous.measurable.sub measurable_const)
      ((hf.continuous.measurable.comp measurable_snd).sub
        (hPn_lip.continuous.measurable.comp measurable_fst))
      ((hT x).hasSubgaussianMGF_of_lipschitzWith' hPn_lip) ih
    have hvar_eq : (γ ^ n) ^ 2 * c + c * ∑ j ∈ Finset.range n, (γ ^ 2) ^ j =
        c * ∑ j ∈ Finset.range (n + 1), (γ ^ 2) ^ j := by
      rw [Finset.sum_range_succ, mul_add, add_comm, ← pow_mul, mul_comm n 2, pow_mul]; ring
    have hfun_eq : (fun p : X × X ↦
        (Pn p.1 - ∫ y', Pn y' ∂(κ x)) + (f p.2 - ∫ y, f y ∂((κ ^ n) p.1))) =
        (fun z ↦ f z - ∫ w, f w ∂((κ ^ (n + 1)) x)) ∘ Prod.snd := by
      funext p; simp only [Function.comp_apply, hmean_eq]; dsimp only [Pn]; ring
    rw [hvar_eq] at hprod_sub
    have hprod_sub' : ProbabilityTheory.HasSubgaussianMGF
        ((fun z ↦ f z - ∫ w, f w ∂((κ ^ (n + 1)) x)) ∘ Prod.snd)
        (c * ∑ j ∈ Finset.range (n + 1), (γ ^ 2) ^ j) ((κ x) ⊗ₘ (κ ^ n)) := by
      simpa only [Pi.sub_apply, hfun_eq] using hprod_sub
    have hsnd : (κ x ⊗ₘ (κ ^ n)).map Prod.snd = (κ ^ (n + 1)) x :=
      (Measure.snd_compProd (κ x) (κ ^ n)).trans (kernel_pow_succ_apply κ n x).symm
    have hres := hasSubgaussianMGF_map measurable_snd
      (hf.continuous.measurable.sub measurable_const) hprod_sub'
    rwa [hsnd] at hres

private lemma geom_sum_mul_one_sub {r : ℝ} (n : ℕ) :
    (∑ j ∈ Finset.range n, r ^ j) * (1 - r) = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

private lemma geom_sum_le_one_div_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (sub_pos.mpr hr1), geom_sum_mul_one_sub]
  linarith [pow_nonneg hr0 n]

/-- Uniform-in-time geometric `n`-step `T₁` bound for `γ < 1`:
`HasTransportEntropy ((κ ^ n) x) (c / (1 - γ ^ 2))`. -/
theorem hasTransportEntropy_pow_le_geom (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    (hγ : γ < 1) (x : X) (n : ℕ) :
    InformationTheory.HasTransportEntropy ((κ ^ n) x)
      ⟨(c : ℝ) / (1 - (γ : ℝ) ^ 2), by
        have hpos : (0 : ℝ) < 1 - (γ : ℝ) ^ 2 := by
          nlinarith [show (γ : ℝ) < 1 from hγ, γ.coe_nonneg]
        positivity⟩ := by
  refine (hasTransportEntropy_pow_geometric κ hT hW x n).mono (NNReal.coe_le_coe.mp ?_)
  push_cast
  have hγ2 : (γ : ℝ) ^ 2 < 1 := by nlinarith [show (γ : ℝ) < 1 from hγ, γ.coe_nonneg]
  calc (c : ℝ) * ∑ j ∈ Finset.range n, ((γ : ℝ) ^ 2) ^ j
      ≤ (c : ℝ) * (1 / (1 - (γ : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (geom_sum_le_one_div_sub (sq_nonneg _) hγ2 n) c.coe_nonneg
    _ = (c : ℝ) / (1 - (γ : ℝ) ^ 2) := by ring

/-- `T₁` propagation from an initial law `ν` satisfying `HasTransportEntropy ν c₀`
to `(κ ^ n) ∘ₘ ν`:
`HasTransportEntropy ((κ ^ n) ∘ₘ ν) (c₀ * (γ ^ 2) ^ n + c * ∑ j ∈ Finset.range n, (γ ^ 2) ^ j)`. -/
theorem hasTransportEntropy_comp_pow (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    {ν : Measure X} [IsProbabilityMeasure ν] {c₀ : ℝ≥0}
    (hν : InformationTheory.HasTransportEntropy ν c₀) (n : ℕ) :
    InformationTheory.HasTransportEntropy ((κ ^ n : Kernel X X) ∘ₘ ν)
      (c₀ * (γ ^ 2) ^ n + c * ∑ j ∈ Finset.range n, (γ ^ 2) ^ j) := by
  refine InformationTheory.hasTransportEntropy_iff_forall_lipschitzWith_hasSubgaussianMGF'.mpr
    fun f hf ↦ ?_
  let Pn : X → ℝ := fun y ↦ ∫ z, f z ∂((κ ^ n) y)
  have hPn_lip : LipschitzWith (γ ^ n) Pn := by simpa using lipschitzWith_integral_pow κ hT hW n hf
  have hmean_eq : ∫ z, f z ∂((κ ^ n : Kernel X X) ∘ₘ ν) = ∫ y, Pn y ∂ν := by
    have hf_int_k : Integrable f (((κ ^ n : Kernel X X) ∘ₖ Kernel.const Unit ν) ()) := by
      rw [← Measure.comp_eq_comp_const_apply,
        Measure.integrable_comp_iff hf.continuous.aestronglyMeasurable]
      refine ⟨.of_forall fun y ↦
        (hasTransportEntropy_pow κ hT hW y n).integrable_of_lipschitzWith hf, ?_⟩
      have habs_lip : LipschitzWith (γ ^ n) (fun y ↦ ∫ z, |f z| ∂((κ ^ n) y)) := by
        simpa using lipschitzWith_integral_pow κ hT hW n (lipschitzWith_abs_comp hf)
      simpa only [Real.norm_eq_abs] using hν.integrable_of_lipschitzWith habs_lip
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hf_int_k, Kernel.const_apply]
  have hprod_sub := hasSubgaussianMGF_compProd
    (hPn_lip.continuous.measurable.sub measurable_const)
    ((hf.continuous.measurable.comp measurable_snd).sub
      (hPn_lip.continuous.measurable.comp measurable_fst))
    (hν.hasSubgaussianMGF_of_lipschitzWith' hPn_lip)
    (fun y ↦ by simpa [Pn] using
      (hasTransportEntropy_pow_geometric κ hT hW y n).hasSubgaussianMGF_of_lipschitzWith' hf)
  have hvar_eq : (γ ^ n) ^ 2 * c₀ + c * ∑ j ∈ Finset.range n, (γ ^ 2) ^ j =
      c₀ * (γ ^ 2) ^ n + c * ∑ j ∈ Finset.range n, (γ ^ 2) ^ j := by
    rw [← pow_mul, mul_comm n 2, pow_mul, mul_comm c₀]
  have hfun_eq : (fun p : X × X ↦
      (Pn p.1 - ∫ y', Pn y' ∂ν) + (f p.2 - ∫ y, f y ∂((κ ^ n) p.1))) =
      (fun z ↦ f z - ∫ w, f w ∂((κ ^ n : Kernel X X) ∘ₘ ν)) ∘ Prod.snd := by
    funext p; simp only [Function.comp_apply, hmean_eq]; dsimp only [Pn]; ring
  rw [hvar_eq] at hprod_sub
  have hprod_sub' : ProbabilityTheory.HasSubgaussianMGF
      ((fun z ↦ f z - ∫ w, f w ∂((κ ^ n : Kernel X X) ∘ₘ ν)) ∘ Prod.snd)
      (c₀ * (γ ^ 2) ^ n + c * ∑ j ∈ Finset.range n, (γ ^ 2) ^ j) (ν ⊗ₘ (κ ^ n)) := by
    simpa only [Pi.sub_apply, hfun_eq] using hprod_sub
  have hsnd : (ν ⊗ₘ (κ ^ n)).map Prod.snd = (κ ^ n : Kernel X X) ∘ₘ ν :=
    Measure.snd_compProd ν (κ ^ n)
  have hres := hasSubgaussianMGF_map measurable_snd
    (hf.continuous.measurable.sub measurable_const) hprod_sub'
  rwa [hsnd] at hres

/-- Uniform-in-time `T₁` bound for `(κ ^ n) ∘ₘ ν` when `γ < 1` and `HasTransportEntropy ν c₀`:
`HasTransportEntropy ((κ ^ n) ∘ₘ ν) (c₀ + c / (1 - γ) ^ 2)`. -/
theorem hasTransportEntropy_comp_pow_uniform (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    (hγ : γ < 1) {ν : Measure X} [IsProbabilityMeasure ν] {c₀ : ℝ≥0}
    (hν : InformationTheory.HasTransportEntropy ν c₀) (n : ℕ) :
    InformationTheory.HasTransportEntropy ((κ ^ n : Kernel X X) ∘ₘ ν)
      (⟨(c₀ : ℝ) + (c : ℝ) / (1 - (γ : ℝ)) ^ 2, by
        have hpos : (0 : ℝ) < 1 - (γ : ℝ) := sub_pos.mpr hγ; positivity⟩ : ℝ≥0) := by
  refine (hasTransportEntropy_comp_pow κ hT hW hν n).mono (NNReal.coe_le_coe.mp ?_)
  push_cast
  have hγ_lt : (γ : ℝ) < 1 := hγ
  have hγ2 : (γ : ℝ) ^ 2 < 1 := by nlinarith [γ.coe_nonneg]
  have hpow_le : ((γ : ℝ) ^ 2) ^ n ≤ 1 := pow_le_one₀ (sq_nonneg _) hγ2.le
  have hgeom := geom_sum_le_one_div_sub (sq_nonneg _) hγ2 n
  have h2 : 1 / (1 - (γ : ℝ) ^ 2) ≤ 1 / (1 - (γ : ℝ)) ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos (sub_pos.mpr hγ_lt))
      (by nlinarith [γ.coe_nonneg])
  calc (c₀ : ℝ) * ((γ : ℝ) ^ 2) ^ n + (c : ℝ) * ∑ j ∈ Finset.range n, ((γ : ℝ) ^ 2) ^ j
      ≤ (c₀ : ℝ) * 1 + (c : ℝ) * (1 / (1 - (γ : ℝ)) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hpow_le c₀.coe_nonneg)
          (mul_le_mul_of_nonneg_left (hgeom.trans h2) c.coe_nonneg)
    _ = (c₀ : ℝ) + (c : ℝ) / (1 - (γ : ℝ)) ^ 2 := by ring

private def clampReal (M : ℝ) (y : ℝ) : ℝ := max (-M) (min M y)

private lemma abs_max_left_sub_le (a x y : ℝ) : |max a x - max a y| ≤ |x - y| := by
  rcases le_total a x with hax | hax <;> rcases le_total a y with hay | hay
  · rw [max_eq_right hax, max_eq_right hay]
  · rw [max_eq_right hax, max_eq_left hay, abs_of_nonneg (sub_nonneg.mpr hax)]
    exact (by linarith : x - a ≤ x - y).trans (le_abs_self _)
  · rw [max_eq_left hax, max_eq_right hay, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hay)]
    exact (by linarith : y - a ≤ y - x).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · rw [max_eq_left hax, max_eq_left hay, sub_self, abs_zero]; exact abs_nonneg _

private lemma abs_min_left_sub_le (a x y : ℝ) : |min a x - min a y| ≤ |x - y| := by
  rcases le_total a x with hax | hax <;> rcases le_total a y with hay | hay
  · rw [min_eq_left hax, min_eq_left hay, sub_self, abs_zero]; exact abs_nonneg _
  · rw [min_eq_left hax, min_eq_right hay, abs_of_nonneg (sub_nonneg.mpr hay)]
    exact (by linarith : a - y ≤ x - y).trans (le_abs_self _)
  · rw [min_eq_right hax, min_eq_left hay, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hax)]
    exact (by linarith : a - x ≤ y - x).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · rw [min_eq_right hax, min_eq_right hay]

private lemma lipschitzWith_clampReal {M : ℝ} (_hM : 0 ≤ M) : LipschitzWith 1 (clampReal M) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    exact (abs_max_left_sub_le (-M) (min M y₁) (min M y₂)).trans (abs_min_left_sub_le M y₁ y₂)

private lemma abs_clampReal_le {M : ℝ} (hM : 0 ≤ M) (y : ℝ) : |clampReal M y| ≤ M := by
  dsimp [clampReal]; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_clampReal_le_abs {M : ℝ} (hM : 0 ≤ M) (y : ℝ) : |clampReal M y| ≤ |y| := by
  dsimp [clampReal]
  rcases le_or_gt y M with h1 | h1
  · rw [min_eq_right h1]; rcases le_or_gt (-M) y with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2.le, abs_neg, abs_of_nonneg hM]
      exact (le_abs_self (-y)).trans_eq (abs_neg _) |>.trans' (by linarith)
  · rw [min_eq_left h1.le, max_eq_right (by linarith), abs_of_nonneg hM]
    exact h1.le.trans (le_abs_self _)

private lemma tendsto_clampReal (y : ℝ) : Tendsto (fun M : ℕ ↦ clampReal M y) atTop (𝓝 y) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈|y|⌉₊] with M hM
  have hbounds := abs_le.mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hM))
  dsimp [clampReal]; rw [min_eq_right hbounds.2, max_eq_right hbounds.1]

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEMeasurable f μ) {M : ℝ} (hb : ∀ x, |f x| ≤ M) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hb x)

private lemma integrable_exp_mul_sub_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEMeasurable f μ) {M : ℝ} (hb : ∀ x, |f x| ≤ M)
    (m t : ℝ) : Integrable (fun x ↦ Real.exp (t * (f x - m))) μ := by
  refine integrable_of_abs_le
    (Real.measurable_exp.comp_aemeasurable ((hf.sub_const m).const_mul t))
    (M := Real.exp (|t| * (M + |m|))) fun x ↦ ?_
  rw [abs_of_pos (Real.exp_pos _)]; refine Real.exp_le_exp.mpr ?_
  calc t * (f x - m) ≤ |t * (f x - m)| := le_abs_self _
    _ = |t| * |f x - m| := abs_mul _ _
    _ ≤ |t| * (|f x| + |m|) := mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
    _ ≤ |t| * (M + |m|) := mul_le_mul_of_nonneg_left (add_le_add_left (hb x) |m|) (abs_nonneg _)

private lemma invariant_mgf_le_of_bdd (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    (hγ : γ < 1) {μ_inv : Measure X} [IsProbabilityMeasure μ_inv] (hinv : κ.Invariant μ_inv)
    {M : ℝ} (hM : 0 ≤ M) {h : X → ℝ} (hh : LipschitzWith 1 h) (hb : ∀ x, |h x| ≤ M) (t : ℝ) :
    ∫ x, Real.exp (t * (h x - ∫ y, h y ∂μ_inv)) ∂μ_inv ≤
      Real.exp (((c : ℝ) / (1 - (γ : ℝ) ^ 2)) * t ^ 2 / 2) := by
  have hγ_lt : (γ : ℝ) < 1 := hγ
  have hh_int : Integrable h μ_inv := integrable_of_abs_le hh.continuous.aemeasurable hb
  let Pn : ℕ → X → ℝ := fun n x ↦ ∫ z, h z ∂((κ ^ n) x)
  have hPn_lip : ∀ n : ℕ, LipschitzWith (γ ^ n) (Pn n) := fun n ↦ by
    simpa using lipschitzWith_integral_pow κ hT hW n hh
  have hPn_bdd : ∀ n : ℕ, ∀ x : X, |Pn n x| ≤ M := fun n x ↦ (abs_integral_le_integral_abs).trans
    ((integral_mono ((hasTransportEntropy_pow κ hT hW x n).integrable_of_lipschitzWith hh).abs
      (integrable_const M) hb).trans_eq (by simp))
  have hPn_int : ∀ n : ℕ, Integrable (Pn n) μ_inv := fun n ↦
    integrable_of_abs_le (hPn_lip n).continuous.aemeasurable (hPn_bdd n)
  have hPn_mean : ∀ n : ℕ, ∫ x, Pn n x ∂μ_inv = ∫ y, h y ∂μ_inv := fun n ↦ by
    have hcomp_eq : (κ ^ n : Kernel X X) ∘ₘ μ_inv = μ_inv := Kernel.Invariant.pow_comp hinv n
    have hh_int_k : Integrable h (((κ ^ n : Kernel X X) ∘ₖ Kernel.const Unit μ_inv) ()) := by
      rwa [← Measure.comp_eq_comp_const_apply, hcomp_eq]
    have h1 : ∫ x, Pn n x ∂μ_inv = ∫ z, h z ∂((κ ^ n : Kernel X X) ∘ₘ μ_inv) := by
      rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hh_int_k, Kernel.const_apply]
    rw [h1, hcomp_eq]
  have hPn_tend : ∀ x : X, Tendsto (fun n ↦ Pn n x) atTop (𝓝 (∫ y, h y ∂μ_inv)) := fun x ↦ by
    have hdom_tend :
        Tendsto (fun n : ℕ ↦ ∫ y, min (2 * M) ((γ : ℝ) ^ n * dist x y) ∂μ_inv) atTop (𝓝 0) := by
      simpa using tendsto_integral_of_dominated_convergence (μ := μ_inv)
        (F := fun n y ↦ min (2 * M) ((γ : ℝ) ^ n * dist x y))
        (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ 2 * M)
        (fun n ↦ (continuous_const.min (continuous_const.mul
          (continuous_const.dist continuous_id))).aestronglyMeasurable)
        (integrable_const _)
        (fun n ↦ .of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by positivity)
            (mul_nonneg (pow_nonneg γ.coe_nonneg n) dist_nonneg))]
          exact min_le_left _ _)
        (.of_forall fun y ↦ by
          have hpow : Tendsto (fun n : ℕ ↦ (γ : ℝ) ^ n * dist x y) atTop (𝓝 (0 * dist x y)) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one γ.coe_nonneg hγ_lt).mul_const _
          rw [zero_mul] at hpow
          simpa [min_eq_right (by positivity : (0 : ℝ) ≤ 2 * M)] using
            ((tendsto_const_nhds (x := 2 * M)).min hpow))
    refine tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom_tend
        (fun _ ↦ dist_nonneg) fun n ↦ ?_)
    rw [Real.dist_eq, ← hPn_mean n]
    have hsub_eq : Pn n x - ∫ y, Pn n y ∂μ_inv = ∫ y, (Pn n x - Pn n y) ∂μ_inv := by
      rw [integral_sub (integrable_const _) (hPn_int n), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    rw [hsub_eq]; refine (abs_integral_le_integral_abs).trans (integral_mono
      ((integrable_const _).sub (hPn_int n)).abs ?_ fun y ↦ ?_)
    · exact integrable_of_abs_le (continuous_const.min (continuous_const.mul
        (continuous_const.dist continuous_id))).aemeasurable fun y ↦ by
          rw [abs_of_nonneg (le_min (by positivity)
            (mul_nonneg (pow_nonneg γ.coe_nonneg n) dist_nonneg))]
          exact min_le_left _ _
    · refine le_min ?_ ?_
      · calc |Pn n x - Pn n y| ≤ |Pn n x| + |Pn n y| := abs_sub _ _
          _ ≤ M + M := add_le_add (hPn_bdd n x) (hPn_bdd n y)
          _ = 2 * M := by ring
      · simpa only [Real.dist_eq, NNReal.coe_pow] using (hPn_lip n).dist_le_mul x y
  let m : ℝ := ∫ y, h y ∂μ_inv
  have hstep_n : ∀ n : ℕ, ∫ z, Real.exp (t * (h z - m)) ∂μ_inv ≤
      ∫ x, Real.exp (((c : ℝ) / (1 - (γ : ℝ) ^ 2)) * t ^ 2 / 2) *
        Real.exp (t * (Pn n x - m)) ∂μ_inv := by
    intro n
    have hcomp_eq : (κ ^ n : Kernel X X) ∘ₘ μ_inv = μ_inv := Kernel.Invariant.pow_comp hinv n
    have hexp_int :
        Integrable (fun z ↦ Real.exp (t * (h z - m))) ((κ ^ n : Kernel X X) ∘ₘ μ_inv) := by
      rw [hcomp_eq]; exact integrable_exp_mul_sub_of_abs_le hh.continuous.aemeasurable hb m t
    have hexp_int_k : Integrable (fun z ↦ Real.exp (t * (h z - m)))
        (((κ ^ n : Kernel X X) ∘ₖ Kernel.const Unit μ_inv) ()) := by
      rwa [← Measure.comp_eq_comp_const_apply]
    have hiter : ∫ z, Real.exp (t * (h z - m)) ∂μ_inv =
        ∫ x, (∫ z, Real.exp (t * (h z - m)) ∂((κ ^ n) x)) ∂μ_inv := by
      conv_lhs => rw [← hcomp_eq]
      rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hexp_int_k, Kernel.const_apply]
    rw [hiter]; refine integral_mono ?_ ?_ fun x ↦ ?_
    · rw [Measure.integrable_comp_iff hexp_int.aestronglyMeasurable] at hexp_int
      exact hexp_int.2.congr (.of_forall fun x ↦ integral_congr_ae
        (.of_forall fun z ↦ by dsimp only; rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]))
    · exact (integrable_exp_mul_sub_of_abs_le (hPn_lip n).continuous.aemeasurable
        (hPn_bdd n) m t).const_mul _
    · have hmgf_x : ∫ z, Real.exp (t * (h z - Pn n x)) ∂((κ ^ n) x) ≤
          Real.exp (((c : ℝ) / (1 - (γ : ℝ) ^ 2)) * t ^ 2 / 2) := by
        have h1 :=
          ((hasTransportEntropy_pow_le_geom κ hT hW hγ x n).hasSubgaussianMGF_of_lipschitzWith'
            hh).mgf_le t
        exact h1.trans_eq (by congr 3; rw [one_pow]; exact congrArg NNReal.toReal (one_mul _))
      have heq_z : (fun z ↦ Real.exp (t * (h z - m))) =
          fun z ↦ Real.exp (t * (h z - Pn n x)) * Real.exp (t * (Pn n x - m)) := by
        funext z; rw [← Real.exp_add]; congr 1; ring
      rw [heq_z, integral_mul_const]; exact mul_le_mul_of_nonneg_right hmgf_x (Real.exp_pos _).le
  have htend_rhs : Tendsto (fun n ↦ ∫ x, Real.exp (((c : ℝ) / (1 - (γ : ℝ) ^ 2)) * t ^ 2 / 2) *
      Real.exp (t * (Pn n x - m)) ∂μ_inv) atTop
      (𝓝 (Real.exp (((c : ℝ) / (1 - (γ : ℝ) ^ 2)) * t ^ 2 / 2))) := by
    have hconst_int :
        (∫ _ : X, Real.exp (((c : ℝ) / (1 - (γ : ℝ) ^ 2)) * t ^ 2 / 2) ∂μ_inv) =
        Real.exp (((c : ℝ) / (1 - (γ : ℝ) ^ 2)) * t ^ 2 / 2) := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    refine (tendsto_integral_of_dominated_convergence (μ := μ_inv)
      (F := fun n x ↦ Real.exp (((c : ℝ) / (1 - (γ : ℝ) ^ 2)) * t ^ 2 / 2) *
        Real.exp (t * (Pn n x - m)))
      (f := fun _ ↦ Real.exp (((c : ℝ) / (1 - (γ : ℝ) ^ 2)) * t ^ 2 / 2))
      (fun _ ↦ Real.exp (((c : ℝ) / (1 - (γ : ℝ) ^ 2)) * t ^ 2 / 2) * Real.exp (|t| * (M + |m|)))
      (fun n ↦ (integrable_exp_mul_sub_of_abs_le (hPn_lip n).continuous.aemeasurable
        (hPn_bdd n) m t).const_mul _ |>.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        calc t * (Pn n x - m) ≤ |t * (Pn n x - m)| := le_abs_self _
          _ = |t| * |Pn n x - m| := abs_mul _ _
          _ ≤ |t| * (|Pn n x| + |m|) := mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
          _ ≤ |t| * (M + |m|) :=
            mul_le_mul_of_nonneg_left (add_le_add_left (hPn_bdd n x) |m|) (abs_nonneg _))
      (.of_forall fun x ↦ by
        have ht1 : Tendsto (fun n ↦ t * (Pn n x - m)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.mul ((hPn_tend x).sub tendsto_const_nhds) :
            Tendsto (fun n ↦ t * (Pn n x - m)) atTop (𝓝 (t * (m - m))))
        simpa using tendsto_const_nhds.mul ((Real.continuous_exp.tendsto 0).comp ht1))).trans_eq
      (congrArg 𝓝 hconst_int)
  exact ge_of_tendsto' htend_rhs hstep_n

private lemma invariant_hasFiniteMoment_one (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    (hγ : γ < 1) {μ_inv : Measure X} [IsProbabilityMeasure μ_inv] (hinv : κ.Invariant μ_inv) :
    TauCeti.HasFiniteMoment 1 μ_inv := by
  obtain ⟨x₀⟩ := μ_inv.nonempty_of_neZero
  have huniv : (⋃ R : ℕ, Metric.closedBall x₀ (R : ℝ)) = univ := by
    ext x; simp only [mem_iUnion, Metric.mem_closedBall, mem_univ, iff_true]
    obtain ⟨R, hR⟩ := exists_nat_ge (dist x₀ x); exact ⟨R, by rw [dist_comm]; exact hR⟩
  have hex_R : ∃ R : ℕ, μ_inv (Metric.closedBall x₀ (R : ℝ)) ≠ 0 := by
    by_contra! hzero
    have hnull : μ_inv univ = 0 := by rw [← huniv, measure_iUnion_null_iff]; exact hzero
    rw [measure_univ] at hnull; exact one_ne_zero hnull
  obtain ⟨R, hR0⟩ := hex_R
  set S : Set X := Metric.closedBall x₀ (R : ℝ)
  have hS_meas : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hS_pos : 0 < μ_inv.real S := ENNReal.toReal_pos hR0 (measure_ne_top μ_inv S)
  let B : ℝ := (R : ℝ) + Real.log (Real.exp (((c : ℝ) / (1 - (γ : ℝ) ^ 2)) / 2) / μ_inv.real S)
  have hclamp_eq :
      ∀ (M : ℕ) (y : X), clampReal M (dist x₀ y) = min (dist x₀ y) (M : ℝ) := fun M y ↦ by
    dsimp [clampReal]
    rw [max_eq_right (le_trans (neg_nonpos.mpr (Nat.cast_nonneg M))
      (le_min (Nat.cast_nonneg M) dist_nonneg)), min_comm]
  have hd_trunc_bound : ∀ M : ℕ, ∫ y, clampReal M (dist x₀ y) ∂μ_inv ≤ B := fun M ↦ by
    let dM : X → ℝ := fun y ↦ clampReal M (dist x₀ y)
    have hdM_lip : LipschitzWith 1 dM := by
      have hcomp := (lipschitzWith_clampReal (Nat.cast_nonneg M)).comp (LipschitzWith.dist_right x₀)
      rw [one_mul] at hcomp; exact hcomp
    have hdM_bdd : ∀ y : X, |dM y| ≤ (M : ℝ) := fun y ↦ abs_clampReal_le (Nat.cast_nonneg M) _
    have hmgf' : ∫ x, Real.exp ((∫ y, dM y ∂μ_inv) - dM x) ∂μ_inv ≤
        Real.exp (((c : ℝ) / (1 - (γ : ℝ) ^ 2)) / 2) := by
      simpa [neg_mul, neg_sub] using
        invariant_mgf_le_of_bdd κ hT hW hγ hinv (Nat.cast_nonneg M) hdM_lip hdM_bdd (-1)
    have hexp_int : Integrable (fun x ↦ Real.exp ((∫ y, dM y ∂μ_inv) - dM x)) μ_inv := by
      simpa [neg_sub] using integrable_exp_mul_sub_of_abs_le hdM_lip.continuous.aemeasurable
        hdM_bdd (∫ y, dM y ∂μ_inv) (-1)
    have hset_le : ∫ x in S, Real.exp ((∫ y, dM y ∂μ_inv) - (R : ℝ)) ∂μ_inv ≤
        ∫ x, Real.exp ((∫ y, dM y ∂μ_inv) - dM x) ∂μ_inv := by
      refine (setIntegral_mono_on (integrableOn_const (measure_ne_top μ_inv S))
        hexp_int.integrableOn hS_meas fun x hxS ↦ ?_).trans
        (setIntegral_le_integral hexp_int (.of_forall fun _ ↦ (Real.exp_pos _).le))
      refine Real.exp_le_exp.mpr ?_
      have hxR : dM x ≤ (R : ℝ) := by
        change clampReal M (dist x₀ x) ≤ (R : ℝ)
        rw [hclamp_eq]
        exact (min_le_left _ _).trans (by rw [dist_comm]; exact Metric.mem_closedBall.mp hxS)
      linarith
    rw [setIntegral_const, smul_eq_mul] at hset_le
    have hprod_le : Real.exp ((∫ y, dM y ∂μ_inv) - (R : ℝ)) * μ_inv.real S ≤
        Real.exp (((c : ℝ) / (1 - (γ : ℝ) ^ 2)) / 2) := by
      simpa only [mul_comm] using hset_le.trans hmgf'
    have hlog := Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hS_pos).mpr hprod_le)
    rw [Real.log_exp] at hlog; dsimp [B]; linarith
  refine TauCeti.hasFiniteMoment_def.mpr ⟨x₀, ?_⟩
  have hsup_eq : (fun y : X ↦ ENNReal.ofReal (dist x₀ y)) =
      fun y ↦ ⨆ M : ℕ, ENNReal.ofReal (clampReal M (dist x₀ y)) := funext fun y ↦ by
    refine le_antisymm ?_
      (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal (by rw [hclamp_eq]; exact min_le_left _ _))
    obtain ⟨M, hM⟩ := exists_nat_ge (dist x₀ y)
    exact le_iSup_of_le M (by rw [hclamp_eq, min_eq_left hM])
  have hmono : Monotone (fun (M : ℕ) (y : X) ↦ ENNReal.ofReal (clampReal M (dist x₀ y))) :=
    fun M N hMN y ↦ ENNReal.ofReal_le_ofReal
      (by rw [hclamp_eq, hclamp_eq]; exact min_le_min_left _ (Nat.cast_le.mpr hMN))
  have hlint_lt : ∫⁻ y, ENNReal.ofReal (dist x₀ y) ∂μ_inv < ∞ := by
    have hlint_eq : (∫⁻ y, ⨆ M : ℕ, ENNReal.ofReal (clampReal M (dist x₀ y)) ∂μ_inv) =
        ⨆ M : ℕ, ∫⁻ y, ENNReal.ofReal (clampReal M (dist x₀ y)) ∂μ_inv :=
      lintegral_iSup (fun M ↦ ENNReal.measurable_ofReal.comp
        ((lipschitzWith_clampReal (Nat.cast_nonneg M)).comp
          (LipschitzWith.dist_right x₀)).continuous.measurable) hmono
    rw [hsup_eq, hlint_eq]
    refine (iSup_le fun M ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := B))
    have hdM_int : Integrable (fun y ↦ clampReal M (dist x₀ y)) μ_inv :=
      integrable_of_abs_le ((lipschitzWith_clampReal (Nat.cast_nonneg M)).comp
        (LipschitzWith.dist_right x₀)).continuous.aemeasurable
        (fun y ↦ abs_clampReal_le (Nat.cast_nonneg M) _)
    rw [← ofReal_integral_eq_lintegral_ofReal hdM_int (.of_forall fun y ↦ by
      dsimp only; rw [hclamp_eq]; exact le_min dist_nonneg (Nat.cast_nonneg M))]
    exact ENNReal.ofReal_le_ofReal (hd_trunc_bound M)
  have hd_int : Integrable (fun y : X ↦ dist y x₀) μ_inv := by
    refine ⟨(LipschitzWith.dist_left x₀).continuous.aestronglyMeasurable, ?_⟩
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal dist_nonneg, dist_comm _ x₀] using hlint_lt
  exact memLp_dist_iff_memLp_edist.mp (memLp_one_iff_integrable.mpr hd_int)

/-- **Stationary `T₁` inequality for invariant measures**: every `κ`-invariant probability
measure `μ_inv` (`κ.Invariant μ_inv`) automatically satisfies
`HasTransportEntropy μ_inv (c / (1 - γ ^ 2))` with no extra moment assumption. -/
theorem hasTransportEntropy_of_invariant (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    (hγ : γ < 1) {μ_inv : Measure X} [IsProbabilityMeasure μ_inv] (hinv : κ.Invariant μ_inv) :
    InformationTheory.HasTransportEntropy μ_inv
      ⟨(c : ℝ) / (1 - (γ : ℝ) ^ 2), by
        have hpos : (0 : ℝ) < 1 - (γ : ℝ) ^ 2 := by
          nlinarith [show (γ : ℝ) < 1 from hγ, γ.coe_nonneg]
        positivity⟩ := by
  have hmom_π := invariant_hasFiniteMoment_one κ hT hW hγ hinv
  let Cg : ℝ≥0 := ⟨(c : ℝ) / (1 - (γ : ℝ) ^ 2), by
    have hpos : (0 : ℝ) < 1 - (γ : ℝ) ^ 2 := by
      nlinarith [show (γ : ℝ) < 1 from hγ, γ.coe_nonneg]
    positivity⟩
  refine InformationTheory.hasTransportEntropy_iff_forall_lipschitzWith_hasSubgaussianMGF'.mpr
    fun f hf ↦ ?_
  have hf_int := hmom_π.integrable_of_lipschitzWith hf
  let fM : ℕ → X → ℝ := fun M x ↦ clampReal M (f x)
  have hfM_lip : ∀ M : ℕ, LipschitzWith 1 (fM M) := fun M ↦ by
    have hcomp := (lipschitzWith_clampReal (Nat.cast_nonneg M)).comp hf
    rw [one_mul] at hcomp; exact hcomp
  have hm_tend : Tendsto (fun M : ℕ ↦ ∫ y, fM M y ∂μ_inv) atTop (𝓝 (∫ y, f y ∂μ_inv)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ |f x|)
      (fun M ↦ (hfM_lip M).continuous.aestronglyMeasurable) hf_int.abs
      (fun M ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_clampReal_le_abs (Nat.cast_nonneg M) _)
      (.of_forall fun x ↦ tendsto_clampReal (f x))
  let m : ℝ := ∫ y, f y ∂μ_inv
  have hfatou : ∀ t : ℝ, ∫⁻ x, ENNReal.ofReal (Real.exp (t * (f x - m))) ∂μ_inv ≤
      ENNReal.ofReal (Real.exp ((Cg : ℝ) * t ^ 2 / 2)) := fun t ↦ by
    let G : ℕ → X → ℝ≥0∞ :=
      fun M x ↦ ENNReal.ofReal (Real.exp (t * (fM M x - ∫ y, fM M y ∂μ_inv)))
    have hG_meas : ∀ M : ℕ, Measurable (G M) := fun M ↦ ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp
        (measurable_const.mul ((hfM_lip M).continuous.measurable.sub measurable_const)))
    have hG_lim : ∀ x : X,
        liminf (fun M ↦ G M x) atTop = ENNReal.ofReal (Real.exp (t * (f x - m))) := fun x ↦
      Tendsto.liminf_eq ((ENNReal.continuous_ofReal.tendsto _).comp
        ((Real.continuous_exp.tendsto _).comp
          (tendsto_const_nhds.mul ((tendsto_clampReal (f x)).sub hm_tend))))
    have hG_int_le : ∀ M : ℕ,
        ∫⁻ x, G M x ∂μ_inv ≤ ENNReal.ofReal (Real.exp ((Cg : ℝ) * t ^ 2 / 2)) := fun M ↦ by
      have hfM_bdd : ∀ x : X, |fM M x| ≤ (M : ℝ) :=
        fun x ↦ abs_clampReal_le (Nat.cast_nonneg M) _
      have hfM_exp_int :
          Integrable (fun x ↦ Real.exp (t * (fM M x - ∫ y, fM M y ∂μ_inv))) μ_inv :=
        integrable_exp_mul_sub_of_abs_le (hfM_lip M).continuous.aemeasurable
          hfM_bdd (∫ y, fM M y ∂μ_inv) t
      dsimp only [G, Cg]
      have hG_eq : (∫⁻ x, ENNReal.ofReal (Real.exp (t * (fM M x - ∫ y, fM M y ∂μ_inv))) ∂μ_inv) =
          ENNReal.ofReal (∫ x, Real.exp (t * (fM M x - ∫ y, fM M y ∂μ_inv)) ∂μ_inv) :=
        (ofReal_integral_eq_lintegral_ofReal hfM_exp_int
          (.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
      rw [hG_eq]
      exact ENNReal.ofReal_le_ofReal
        (invariant_mgf_le_of_bdd κ hT hW hγ hinv (Nat.cast_nonneg M) (hfM_lip M) hfM_bdd t)
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (t * (f x - m))) ∂μ_inv
        = ∫⁻ x, liminf (fun M ↦ G M x) atTop ∂μ_inv := by simp_rw [hG_lim]
      _ ≤ liminf (fun M ↦ ∫⁻ x, G M x ∂μ_inv) atTop := lintegral_liminf_le hG_meas
      _ ≤ ENNReal.ofReal (Real.exp ((Cg : ℝ) * t ^ 2 / 2)) :=
          liminf_le_of_frequently_le' (Eventually.of_forall hG_int_le).frequently
  have hint_exp : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * (f x - m))) μ_inv := fun t ↦ by
    refine ⟨(Real.measurable_exp.comp (measurable_const.mul
      (hf.continuous.measurable.sub measurable_const))).aestronglyMeasurable, ?_⟩
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.exp_pos _).le] using
      (hfatou t).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_exp, fun t ↦ ?_⟩
  have hle := hfatou t
  dsimp only [Cg] at hle
  rw [← ofReal_integral_eq_lintegral_ofReal (hint_exp t)
      (.of_forall fun _ ↦ (Real.exp_pos _).le),
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at hle
  exact hle

private lemma abs_covariance_le_of_variance_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U V : Ω → ℝ} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hvarU : ProbabilityTheory.variance U μ ≤ A ^ 2)
    (hvarV : ProbabilityTheory.variance V μ ≤ B ^ 2) :
    |ProbabilityTheory.covariance U V μ| ≤ A * B := by
  let U₀ : Ω → ℝ := fun ω ↦ U ω - ∫ z, U z ∂μ
  let V₀ : Ω → ℝ := fun ω ↦ V ω - ∫ z, V z ∂μ
  have hU₀ : MemLp U₀ 2 μ := hU.sub (memLp_const _)
  have hV₀ : MemLp V₀ 2 μ := hV.sub (memLp_const _)
  have hUV₀ : Integrable (fun ω ↦ |U₀ ω| * |V₀ ω|) μ := hU₀.abs.integrable_mul hV₀.abs
  let I : ℝ := ∫ ω, |U₀ ω| * |V₀ ω| ∂μ
  have hcs : I ^ 2 ≤ ProbabilityTheory.variance U μ * ProbabilityTheory.variance V μ := by
    by_cases hV0 : ProbabilityTheory.variance V μ = 0
    · have hI0 : I = 0 := integral_eq_zero_of_ae
        ((ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hV hV0).mono
          fun ω hω ↦ by simp [V₀, hω])
      simp [hI0, hV0]
    · have hV_pos : 0 < ProbabilityTheory.variance V μ :=
        lt_of_le_of_ne (ProbabilityTheory.variance_nonneg V μ) (Ne.symm hV0)
      let t : ℝ := I / ProbabilityTheory.variance V μ
      have hquad : 0 ≤ ∫ ω, (|U₀ ω| - t * |V₀ ω|) ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun ω ↦ (|U₀ ω| - t * |V₀ ω|) ^ 2) =
          fun ω ↦ (U₀ ω ^ 2 - 2 * t * (|U₀ ω| * |V₀ ω|)) + t ^ 2 * V₀ ω ^ 2 := by
        funext ω
        calc (|U₀ ω| - t * |V₀ ω|) ^ 2
            = |U₀ ω| ^ 2 - 2 * t * (|U₀ ω| * |V₀ ω|) + t ^ 2 * |V₀ ω| ^ 2 := by ring
          _ = U₀ ω ^ 2 - 2 * t * (|U₀ ω| * |V₀ ω|) + t ^ 2 * V₀ ω ^ 2 := by rw [sq_abs, sq_abs]
      have hint1 : Integrable (fun ω ↦ U₀ ω ^ 2 - 2 * t * (|U₀ ω| * |V₀ ω|)) μ :=
        hU₀.integrable_sq.sub (hUV₀.const_mul (2 * t))
      have hint2 : Integrable (fun ω ↦ t ^ 2 * V₀ ω ^ 2) μ :=
        hV₀.integrable_sq.const_mul (t ^ 2)
      rw [hexp, integral_add hint1 hint2,
        integral_sub hU₀.integrable_sq (hUV₀.const_mul (2 * t)),
        integral_const_mul, integral_const_mul,
        ← ProbabilityTheory.variance_eq_integral hU.aemeasurable,
        ← ProbabilityTheory.variance_eq_integral hV.aemeasurable] at hquad
      have hmul := mul_le_mul_of_nonneg_left hquad hV_pos.le
      have halg : ProbabilityTheory.variance V μ *
          (ProbabilityTheory.variance U μ - 2 * t * I + t ^ 2 * ProbabilityTheory.variance V μ) =
          ProbabilityTheory.variance U μ * ProbabilityTheory.variance V μ - I ^ 2 := by
        dsimp [t]; field_simp [hV0]; ring
      linarith
  have habs_cov : |ProbabilityTheory.covariance U V μ| ≤ I := by
    rw [ProbabilityTheory.covariance]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono (hU₀.integrable_mul hV₀).abs hUV₀ fun ω ↦ (abs_mul _ _).le)
  have hsq_le : |ProbabilityTheory.covariance U V μ| ^ 2 ≤ (A * B) ^ 2 := by
    calc |ProbabilityTheory.covariance U V μ| ^ 2 ≤ I ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs_cov 2
      _ ≤ ProbabilityTheory.variance U μ * ProbabilityTheory.variance V μ := hcs
      _ ≤ A ^ 2 * B ^ 2 :=
        mul_le_mul hvarU hvarV (ProbabilityTheory.variance_nonneg V μ) (sq_nonneg A)
      _ = (A * B) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hsq_le (mul_nonneg hA hB)).2

private theorem abs_covariance_markovChainLaw_of_hasTransportEntropy_marginal
    (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    {ν : Measure X} [IsProbabilityMeasure ν] {n : ℕ} {Cn : ℝ≥0}
    (hCn : InformationTheory.HasTransportEntropy ((κ ^ n : Kernel X X) ∘ₘ ν) Cn)
    {Kf Kg : ℝ≥0} {f g : X → ℝ} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) (k : ℕ) :
    |ProbabilityTheory.covariance (fun ω ↦ f (ω n)) (fun ω ↦ g (ω (n + k)))
        (TauCeti.Probability.markovChainLaw ν κ)| ≤
      (Cn : ℝ) * (Kf : ℝ) * (Kg : ℝ) * (γ : ℝ) ^ k := by
  let μn : Measure X := (κ ^ n : Kernel X X) ∘ₘ ν
  let hk : X → ℝ := fun y ↦ ∫ z, g z ∂((κ ^ k) y)
  have hhk_lip : LipschitzWith (Kg * γ ^ k) hk := lipschitzWith_integral_pow κ hT hW k hg
  have hf_mem : MemLp f 2 μn := hCn.memLp_two_of_lipschitzWith hf
  have hhk_mem : MemLp hk 2 μn := hCn.memLp_two_of_lipschitzWith hhk_lip
  have hg_mem_nk : MemLp g 2 ((κ ^ k : Kernel X X) ∘ₘ μn) :=
    (hasTransportEntropy_comp_pow κ hT hW hCn k).memLp_two_of_lipschitzWith hg
  have hmean_g : ∫ z, g z ∂((κ ^ k : Kernel X X) ∘ₘ μn) = ∫ y, hk y ∂μn := by
    have hg_int_k : Integrable g (((κ ^ k : Kernel X X) ∘ₖ Kernel.const Unit μn) ()) := by
      rw [← Measure.comp_eq_comp_const_apply]
      exact hg_mem_nk.integrable one_le_two
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hg_int_k, Kernel.const_apply]
  have hcov_eq : ProbabilityTheory.covariance (fun ω ↦ f (ω n)) (fun ω ↦ g (ω (n + k)))
      (TauCeti.Probability.markovChainLaw ν κ) = ProbabilityTheory.covariance f hk μn := by
    have hm_pair : Measurable (fun ω : ℕ → X ↦ (ω n, ω (n + k))) :=
      (measurable_pi_apply n).prodMk (measurable_pi_apply (n + k))
    have hcov_map : ProbabilityTheory.covariance (fun ω ↦ f (ω n)) (fun ω ↦ g (ω (n + k)))
        (TauCeti.Probability.markovChainLaw ν κ) =
        ProbabilityTheory.covariance (fun p : X × X ↦ f p.1) (fun p : X × X ↦ g p.2)
          (μn ⊗ₘ (κ ^ k : Kernel X X)) := by
      rw [← ProbabilityTheory.covariance_map_fun
        (X := fun p : X × X ↦ f p.1) (Y := fun p : X × X ↦ g p.2)
        (hf.continuous.comp continuous_fst).aestronglyMeasurable
        (hg.continuous.comp continuous_snd).aestronglyMeasurable hm_pair.aemeasurable,
        markovChainLaw_map_pair_add κ ν n k]
    rw [hcov_map, ProbabilityTheory.covariance, ProbabilityTheory.covariance]
    have hmean_fst : ∫ p : X × X, f p.1 ∂(μn ⊗ₘ (κ ^ k : Kernel X X)) = ∫ y, f y ∂μn := by
      have hfst_eq : (μn ⊗ₘ (κ ^ k : Kernel X X)).map Prod.fst = μn :=
        Measure.fst_compProd μn (κ ^ k)
      have h := (integral_map measurable_fst.aemeasurable
        (by rw [hfst_eq]; exact hf.continuous.aestronglyMeasurable :
          AEStronglyMeasurable f ((μn ⊗ₘ (κ ^ k : Kernel X X)).map Prod.fst))).symm
      rwa [hfst_eq] at h
    have hmean_snd : ∫ p : X × X, g p.2 ∂(μn ⊗ₘ (κ ^ k : Kernel X X)) = ∫ y, hk y ∂μn := by
      have hsnd_eq : (μn ⊗ₘ (κ ^ k : Kernel X X)).map Prod.snd = (κ ^ k : Kernel X X) ∘ₘ μn :=
        Measure.snd_compProd μn (κ ^ k)
      have h := (integral_map measurable_snd.aemeasurable
        (by rw [hsnd_eq]; exact hg.continuous.aestronglyMeasurable :
          AEStronglyMeasurable g ((μn ⊗ₘ (κ ^ k : Kernel X X)).map Prod.snd))).symm
      rwa [hsnd_eq, hmean_g] at h
    rw [hmean_fst, hmean_snd]
    have hfst_mp : MeasurePreserving Prod.fst (μn ⊗ₘ (κ ^ k : Kernel X X)) μn :=
      ⟨measurable_fst, Measure.fst_compProd μn (κ ^ k)⟩
    have hsnd_mp :
        MeasurePreserving Prod.snd (μn ⊗ₘ (κ ^ k : Kernel X X)) ((κ ^ k : Kernel X X) ∘ₘ μn) :=
      ⟨measurable_snd, Measure.snd_compProd μn (κ ^ k)⟩
    let mf : ℝ := ∫ y, f y ∂μn; let mgv : ℝ := ∫ y, hk y ∂μn
    have h1_mem : MemLp (fun p : X × X ↦ f p.1 - mf) 2 (μn ⊗ₘ (κ ^ k : Kernel X X)) :=
      (hf_mem.comp_measurePreserving hfst_mp).sub (memLp_const mf)
    have h2_mem : MemLp (fun p : X × X ↦ g p.2 - mgv) 2 (μn ⊗ₘ (κ ^ k : Kernel X X)) :=
      (hg_mem_nk.comp_measurePreserving hsnd_mp).sub (memLp_const mgv)
    have hprod_eq : (fun p : X × X ↦ (f p.1 - ∫ y, f y ∂μn) * (g p.2 - ∫ y, hk y ∂μn)) =
        (fun p ↦ f p.1 - mf) * (fun p ↦ g p.2 - mgv) := rfl
    rw [hprod_eq, Measure.integral_compProd (h1_mem.integrable_mul h2_mem)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hsub := integral_sub ((hasTransportEntropy_pow κ hT hW y k).integrable_of_lipschitzWith hg)
      (integrable_const mgv)
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hsub
    change (∫ z, (f y - mf) * (g z - mgv) ∂((κ ^ k) y)) = (f y - mf) * (hk y - mgv)
    rw [integral_const_mul, hsub]
  rw [hcov_eq]
  have hvar_f : ProbabilityTheory.variance f μn ≤ (Real.sqrt (Cn : ℝ) * (Kf : ℝ)) ^ 2 := by
    refine (hCn.variance_le_of_lipschitzWith hf).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt Cn.coe_nonneg]
  have hvar_hk : ProbabilityTheory.variance hk μn ≤
      (Real.sqrt (Cn : ℝ) * ((Kg : ℝ) * (γ : ℝ) ^ k)) ^ 2 := by
    refine (hCn.variance_le_of_lipschitzWith hhk_lip).trans_eq ?_
    simp only [NNReal.coe_mul, NNReal.coe_pow]
    rw [mul_pow, mul_pow, Real.sq_sqrt Cn.coe_nonneg]; ring
  refine (abs_covariance_le_of_variance_le hf_mem hhk_mem
    (mul_nonneg (Real.sqrt_nonneg _) Kf.coe_nonneg)
    (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg Kg.coe_nonneg (pow_nonneg γ.coe_nonneg k)))
    hvar_f hvar_hk).trans_eq ?_
  calc Real.sqrt (Cn : ℝ) * (Kf : ℝ) * (Real.sqrt (Cn : ℝ) * ((Kg : ℝ) * (γ : ℝ) ^ k))
      = (Real.sqrt (Cn : ℝ) * Real.sqrt (Cn : ℝ)) * (Kf : ℝ) * (Kg : ℝ) * (γ : ℝ) ^ k := by ring
    _ = (Cn : ℝ) * (Kf : ℝ) * (Kg : ℝ) * (γ : ℝ) ^ k := by
        rw [← Real.sqrt_mul Cn.coe_nonneg, Real.sqrt_mul_self Cn.coe_nonneg]

/-- **Exponential correlation decay for point-started contracting Markov chains**:
for `f` `Kf`-Lipschitz and `g` `Kg`-Lipschitz,
`|cov(f(X_n), g(X_{n+k}); markovChainLaw (dirac x) κ)| ≤ V_n * Kf * Kg * γ ^ k`. -/
theorem abs_covariance_markovChainLaw_dirac_le (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    (x : X) {Kf Kg : ℝ≥0} {f g : X → ℝ} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (n k : ℕ) :
    |ProbabilityTheory.covariance (fun ω ↦ f (ω n)) (fun ω ↦ g (ω (n + k)))
        (TauCeti.Probability.markovChainLaw (Measure.dirac x) κ)| ≤
      (dgwSubgaussianConst c γ n : ℝ) * (Kf : ℝ) * (Kg : ℝ) * (γ : ℝ) ^ k := by
  have hCn : InformationTheory.HasTransportEntropy ((κ ^ n : Kernel X X) ∘ₘ Measure.dirac x)
      (dgwSubgaussianConst c γ n) := by
    rw [comp_dirac_eq]; exact hasTransportEntropy_pow κ hT hW x n
  exact abs_covariance_markovChainLaw_of_hasTransportEntropy_marginal κ hT hW hCn hf hg k

/-- **Uniform-in-time exponential correlation decay for point-started contracting Markov chains**:
for `f` `Kf`-Lipschitz, `g` `Kg`-Lipschitz, and `γ < 1`,
`|cov(f(X_n), g(X_{n+k}); markovChainLaw (dirac x) κ)| ≤ (c / (1 - γ ^ 2)) * Kf * Kg * γ ^ k`. -/
theorem abs_covariance_markovChainLaw_dirac_le_geom (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    (hγ : γ < 1) (x : X) {Kf Kg : ℝ≥0} {f g : X → ℝ}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) (n k : ℕ) :
    |ProbabilityTheory.covariance (fun ω ↦ f (ω n)) (fun ω ↦ g (ω (n + k)))
        (TauCeti.Probability.markovChainLaw (Measure.dirac x) κ)| ≤
      ((c : ℝ) / (1 - (γ : ℝ) ^ 2)) * (Kf : ℝ) * (Kg : ℝ) * (γ : ℝ) ^ k := by
  have hCn : InformationTheory.HasTransportEntropy ((κ ^ n : Kernel X X) ∘ₘ Measure.dirac x)
      ⟨(c : ℝ) / (1 - (γ : ℝ) ^ 2), by
        have hpos : (0 : ℝ) < 1 - (γ : ℝ) ^ 2 := by
          nlinarith [show (γ : ℝ) < 1 from hγ, γ.coe_nonneg]
        positivity⟩ := by
    rw [comp_dirac_eq]; exact hasTransportEntropy_pow_le_geom κ hT hW hγ x n
  exact abs_covariance_markovChainLaw_of_hasTransportEntropy_marginal κ hT hW hCn hf hg k

/-- **Exponential correlation decay with general `T₁(c₀)` initial law**: if `ν` satisfies
`HasTransportEntropy ν c₀` and `γ < 1`, then
`|cov(f(X_n), g(X_{n+k}); markovChainLaw ν κ)| ≤ (c₀ + c / (1 - γ) ^ 2) * Kf * Kg * γ ^ k`. -/
theorem abs_covariance_markovChainLaw_le (κ : Kernel X X) [IsMarkovKernel κ] {c γ : ℝ≥0}
    (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    (hγ : γ < 1) {ν : Measure X} [IsProbabilityMeasure ν] {c₀ : ℝ≥0}
    (hν : InformationTheory.HasTransportEntropy ν c₀)
    {Kf Kg : ℝ≥0} {f g : X → ℝ} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) (n k : ℕ) :
    |ProbabilityTheory.covariance (fun ω ↦ f (ω n)) (fun ω ↦ g (ω (n + k)))
        (TauCeti.Probability.markovChainLaw ν κ)| ≤
      ((c₀ : ℝ) + (c : ℝ) / (1 - (γ : ℝ)) ^ 2) * (Kf : ℝ) * (Kg : ℝ) * (γ : ℝ) ^ k := by
  have hCn := hasTransportEntropy_comp_pow_uniform κ hT hW hγ hν n
  exact abs_covariance_markovChainLaw_of_hasTransportEntropy_marginal κ hT hW hCn hf hg k

/-- **Stationary exponential correlation decay**: for an invariant probability measure `μ_inv`
(`κ.Invariant μ_inv`) with `γ < 1`,
`|cov(f(X_n), g(X_{n+k}); markovChainLaw μ_inv κ)| ≤ (c / (1 - γ ^ 2)) * Kf * Kg * γ ^ k`. -/
theorem abs_covariance_markovChainLaw_invariant_le (κ : Kernel X X) [IsMarkovKernel κ]
    {c γ : ℝ≥0} (hT : ∀ x, InformationTheory.HasTransportEntropy (κ x) c)
    (hW : ∀ x y, TauCeti.wassersteinEDist 1 (κ x) (κ y) ≤ (γ : ℝ≥0∞) * edist x y)
    (hγ : γ < 1) {μ_inv : Measure X} [IsProbabilityMeasure μ_inv] (hinv : κ.Invariant μ_inv)
    {Kf Kg : ℝ≥0} {f g : X → ℝ} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) (n k : ℕ) :
    |ProbabilityTheory.covariance (fun ω ↦ f (ω n)) (fun ω ↦ g (ω (n + k)))
        (TauCeti.Probability.markovChainLaw μ_inv κ)| ≤
      ((c : ℝ) / (1 - (γ : ℝ) ^ 2)) * (Kf : ℝ) * (Kg : ℝ) * (γ : ℝ) ^ k := by
  have hCn : InformationTheory.HasTransportEntropy ((κ ^ n : Kernel X X) ∘ₘ μ_inv)
      ⟨(c : ℝ) / (1 - (γ : ℝ) ^ 2), by
        have hpos : (0 : ℝ) < 1 - (γ : ℝ) ^ 2 := by
          nlinarith [show (γ : ℝ) < 1 from hγ, γ.coe_nonneg]
        positivity⟩ := by
    rw [Kernel.Invariant.pow_comp hinv n]; exact hasTransportEntropy_of_invariant κ hT hW hγ hinv
  exact abs_covariance_markovChainLaw_of_hasTransportEntropy_marginal κ hT hW hCn hf hg k

end PowerContractionAndCorrelationDecay

/-! ### Concrete non-vacuity witnesses: Gaussian AR(1) and two-state Markov chains -/

section ConcreteWitnesses

/-- The Gaussian AR(1) transition kernel `x ↦ gaussianReal (a * x) v` on `ℝ`. -/
@[expose] noncomputable def ar1Kernel (a : ℝ) (v : ℝ≥0) : Kernel ℝ ℝ where
  toFun x := gaussianReal (a * x) v
  measurable' :=
    measurable_gaussianReal.comp ((measurable_const_mul a).prodMk measurable_const)

/-- Pointwise evaluation of `ar1Kernel a v`. -/
@[simp] theorem ar1Kernel_apply (a : ℝ) (v : ℝ≥0) (x : ℝ) :
    ar1Kernel a v x = gaussianReal (a * x) v := rfl

/-- `ar1Kernel a v` is a Markov kernel on `ℝ`. -/
instance instIsMarkovKernelAr1Kernel (a : ℝ) (v : ℝ≥0) : IsMarkovKernel (ar1Kernel a v) :=
  ⟨fun x ↦ by rw [ar1Kernel_apply]; infer_instance⟩

/-- Every transition law `ar1Kernel a v x` satisfies `HasTransportEntropy (ar1Kernel a v x) v`. -/
theorem hasTransportEntropy_ar1Kernel (a : ℝ) (v : ℝ≥0) (x : ℝ) :
    InformationTheory.HasTransportEntropy (ar1Kernel a v x) v := by
  rw [ar1Kernel_apply]
  exact
    (InformationTheory.hasQuadraticTransportEntropy_gaussianReal (a * x) v).hasTransportEntropy

/-- One-step `1`-Wasserstein contraction for the Gaussian AR(1) kernel:
`W₁(ar1Kernel a v x, ar1Kernel a v y) ≤ ‖a‖₊ * edist x y`. -/
theorem wassersteinEDist_one_ar1Kernel_le (a : ℝ) (v : ℝ≥0) (x y : ℝ) :
    TauCeti.wassersteinEDist 1 (ar1Kernel a v x) (ar1Kernel a v y) ≤
      (‖a‖₊ : ℝ≥0∞) * edist x y := by
  rw [ar1Kernel_apply, ar1Kernel_apply]
  have hshift : gaussianReal (a * x) v = (gaussianReal (a * y) v).map (· + a * (x - y)) := by
    rw [gaussianReal_map_add_const]; congr 1; ring
  rw [hshift, TauCeti.wassersteinEDist_comm measurable_edist 1]
  refine (TauCeti.wassersteinEDist_map_add_right_le_enorm measurable_edist
    (gaussianReal (a * y) v) (a * (x - y))).trans_eq ?_
  rw [eNorm_mul, eNorm_eq_nnNorm, eDist_eq_eNorm_sub, eNorm_eq_nnNorm]

/-- `N`-step `T₁` bound for the Gaussian AR(1) kernel:
`HasTransportEntropy ((ar1Kernel a v ^ N) x) (dgwSubgaussianConst v ‖a‖₊ N)`. -/
theorem hasTransportEntropy_ar1Kernel_pow (a : ℝ) (v : ℝ≥0) (x : ℝ) (N : ℕ) :
    InformationTheory.HasTransportEntropy
      ((ar1Kernel a v ^ N) x) (dgwSubgaussianConst v ‖a‖₊ N) :=
  hasTransportEntropy_pow (ar1Kernel a v) (hasTransportEntropy_ar1Kernel a v)
    (wassersteinEDist_one_ar1Kernel_le a v) x N

/-- Exponential correlation decay for Lipschitz observables of a contracting Gaussian AR(1)
Markov chain (`|a| < 1`). -/
theorem abs_covariance_markovChainLaw_ar1Kernel_le {a : ℝ} (ha : |a| < 1) (v : ℝ≥0) (x : ℝ)
    {Kf Kg : ℝ≥0} {f g : ℝ → ℝ} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) (n k : ℕ) :
    |ProbabilityTheory.covariance (fun ω ↦ f (ω n)) (fun ω ↦ g (ω (n + k)))
        (TauCeti.Probability.markovChainLaw (Measure.dirac x) (ar1Kernel a v))| ≤
      ((n : ℝ) * (v : ℝ) / (1 - |a|) ^ 2) * (Kf : ℝ) * (Kg : ℝ) * |a| ^ k := by
  have ha_nn : ‖a‖₊ < 1 := by simpa [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs] using ha
  have h1 := abs_covariance_markovChainLaw_dirac_le (ar1Kernel a v)
    (hasTransportEntropy_ar1Kernel a v) (wassersteinEDist_one_ar1Kernel_le a v) x hf hg n k
  have hV : (dgwSubgaussianConst v ‖a‖₊ n : ℝ) ≤ (n : ℝ) * (v : ℝ) / (1 - |a|) ^ 2 := by
    simpa [coe_nnNorm, Real.norm_eq_abs] using coe_dgwSubgaussianConst_le v ha_nn n
  have hcoef : (dgwSubgaussianConst v ‖a‖₊ n : ℝ) * (Kf : ℝ) * (Kg : ℝ) * |a| ^ k ≤
      ((n : ℝ) * (v : ℝ) / (1 - |a|) ^ 2) * (Kf : ℝ) * (Kg : ℝ) * |a| ^ k := by gcongr
  simpa [coe_nnNorm, Real.norm_eq_abs] using h1.trans hcoef

/-- Stationary Gaussian law `gaussianReal 0 (v / (1 - a ^ 2))` is invariant under `ar1Kernel a v`
whenever `|a| < 1`. -/
theorem ar1Kernel_invariant_gaussianReal {a : ℝ} (ha : |a| < 1) (v : ℝ≥0) :
    (ar1Kernel a v).Invariant (gaussianReal 0 ⟨(v : ℝ) / (1 - a ^ 2), by
      have hpos : 0 < 1 - a ^ 2 := by nlinarith [(abs_lt.mp ha).1, (abs_lt.mp ha).2]
      positivity⟩) := by
  let σ2 : ℝ≥0 := ⟨(v : ℝ) / (1 - a ^ 2), by
    have hpos : 0 < 1 - a ^ 2 := by nlinarith [(abs_lt.mp ha).1, (abs_lt.mp ha).2]
    positivity⟩
  change (ar1Kernel a v).Invariant (gaussianReal 0 σ2)
  rw [Kernel.Invariant]; ext s hs
  rw [Measure.bind_apply hs (ar1Kernel a v).aemeasurable]
  have hstep : ∀ x : ℝ, ar1Kernel a v x s = ((gaussianReal 0 v).map (fun z ↦ a * x + z)) s :=
    fun x ↦ by rw [ar1Kernel_apply, gaussianReal_map_const_add, zero_add]
  simp_rw [hstep]
  have hconv : ((gaussianReal 0 σ2).map (fun x ↦ a * x) ∗ gaussianReal 0 v) s =
      ∫⁻ x, ((gaussianReal 0 v).map (fun z ↦ a * x + z)) s ∂(gaussianReal 0 σ2) := by
    have hadd_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_add
    rw [Measure.conv, Measure.map_apply hadd_meas hs,
      Measure.prod_apply (hs.preimage hadd_meas),
      MeasureTheory.lintegral_map (measurable_measure_prodMk_left (hs.preimage hadd_meas))
        (measurable_const_mul a)]
    refine lintegral_congr fun x ↦ ?_
    rw [Measure.map_apply (measurable_const_add (a * x)) hs]; rfl
  rw [← hconv, gaussianReal_map_const_mul, mul_zero, gaussianReal_conv_gaussianReal, zero_add]
  congr 1; rw [gaussianReal_ext_iff]; refine ⟨rfl, ?_⟩; ext
  have hpos : 1 - a ^ 2 ≠ 0 := by nlinarith [(abs_lt.mp ha).1, (abs_lt.mp ha).2]
  rw [NNReal.coe_add, NNReal.coe_mul]
  change a ^ 2 * ((v : ℝ) / (1 - a ^ 2)) + (v : ℝ) = (v : ℝ) / (1 - a ^ 2)
  field_simp [hpos]; ring

/-- The two-point Rademacher support `{-1, 1} ⊂ ℝ`. -/
abbrev RademacherSupport : Type := {x : ℝ // x = -1 ∨ x = 1}

private instance instPolishSpaceRademacherSupport : PolishSpace RademacherSupport :=
  (isClosed_singleton.union isClosed_singleton).polishSpace

private instance instStandardBorelSpaceRademacherSupport : StandardBorelSpace RademacherSupport :=
  standardBorel_of_polish

/-- Negation involution on `RademacherSupport = {-1, 1}`. -/
@[expose] def RademacherSupport.negPoint (x : RademacherSupport) : RademacherSupport :=
  ⟨-x.val, by
    rcases x.property with h | h
    · right; linarith
    · left; linarith⟩

/-- Underlying real value of `RademacherSupport.negPoint`. -/
@[simp] theorem RademacherSupport.negPoint_val (x : RademacherSupport) :
    x.negPoint.val = -x.val := rfl

private lemma RademacherSupport.eq_or_eq_negPoint (x y : RademacherSupport) :
    y = x ∨ y = x.negPoint := by
  rcases x.property with hx | hx <;> rcases y.property with hy | hy
  · left; exact Subtype.ext (by linarith)
  · right; exact Subtype.ext (by simp only [negPoint_val]; linarith)
  · right; exact Subtype.ext (by simp only [negPoint_val]; linarith)
  · left; exact Subtype.ext (by linarith)

private lemma RademacherSupport.dist_le_two (x y : RademacherSupport) : dist x y ≤ 2 := by
  rw [Subtype.dist_eq, Real.dist_eq]
  rcases x.property with hx | hx <;> rcases y.property with hy | hy <;> (rw [hx, hy]; norm_num)

/-- Lazy two-state Markov kernel on `RademacherSupport = {-1, 1}` that flips sign with
probability `p ∈ [0, 1]` and stays put with probability `1 - p`. -/
@[expose] noncomputable def twoStateFlipKernel (p : ℝ≥0) (_hp : p ≤ 1) :
    Kernel RademacherSupport RademacherSupport where
  toFun x := (1 - p) • Measure.dirac x + p • Measure.dirac x.negPoint
  measurable' := by
    have _ : DiscreteMeasurableSpace RademacherSupport := ⟨fun s ↦ by
      have hsub : s ⊆ {⟨-1, Or.inl rfl⟩, ⟨1, Or.inr rfl⟩} := by
        rintro ⟨val, rfl | rfl⟩ _
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      exact ((Set.Finite.insert _ (Set.finite_singleton _)).subset hsub).measurableSet⟩
    have _ : Countable RademacherSupport :=
      ⟨⟨fun x ↦ if x.val = -1 then 0 else 1, by
        rintro ⟨x, rfl | rfl⟩ ⟨y, rfl | rfl⟩ hxy
        · rfl
        · norm_num at hxy
        · norm_num at hxy
        · rfl⟩⟩
    exact measurable_of_countable _

/-- Pointwise evaluation of `twoStateFlipKernel p hp`. -/
@[simp] theorem twoStateFlipKernel_apply (p : ℝ≥0) (hp : p ≤ 1) (x : RademacherSupport) :
    twoStateFlipKernel p hp x = (1 - p) • Measure.dirac x + p • Measure.dirac x.negPoint := rfl

/-- `twoStateFlipKernel p hp` is a Markov kernel on `RademacherSupport`. -/
instance instIsMarkovKernelTwoStateFlipKernel (p : ℝ≥0) (hp : p ≤ 1) :
    IsMarkovKernel (twoStateFlipKernel p hp) := ⟨fun x ↦ ⟨by
  rw [twoStateFlipKernel_apply, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.coe_add, tsub_add_cancel_of_le hp, ENNReal.coe_one]⟩⟩

/-- Every transition law of `twoStateFlipKernel p hp` satisfies `HasTransportEntropy _ 1`
by Marton's bounded-diameter inequality (`D = 2`). -/
theorem hasTransportEntropy_twoStateFlipKernel (p : ℝ≥0) (hp : p ≤ 1) (x : RademacherSupport) :
    InformationTheory.HasTransportEntropy (twoStateFlipKernel p hp x) 1 := by
  have h1 := InformationTheory.hasTransportEntropy_of_measure_diff_eq_zero_of_dist_le
    (ν := twoStateFlipKernel p hp x) (S := univ) (D := 2) (by simp)
    fun u _ v _ ↦ RademacherSupport.dist_le_two u v
  have hconst : ((2 : ℝ≥0) ^ 2 / 4) = 1 := by ext; norm_num
  rwa [hconst] at h1

private lemma isCoupling_dirac_triple {α : Type*} [MeasurableSpace α] (a b : α)
    {p q r : ℝ≥0∞} (hpr : p + r = q) :
    TauCeti.IsCoupling
      (p • Measure.dirac (a, a) + p • Measure.dirac (b, b) + r • Measure.dirac (a, b))
      (q • Measure.dirac a + p • Measure.dirac b) (q • Measure.dirac b + p • Measure.dirac a) := by
  classical
  refine ⟨?_, ?_⟩
  · ext s hs
    have hfst : MeasurableSet (Prod.fst ⁻¹' s : Set (α × α)) := hs.preimage measurable_fst
    simp only [Measure.fst_apply hs, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hfst, Measure.dirac_apply' _ hs,
      Set.mem_preimage, Set.indicator_apply, Pi.one_apply, ← hpr]
    split_ifs <;> ring
  · ext s hs
    have hsnd : MeasurableSet (Prod.snd ⁻¹' s : Set (α × α)) := hs.preimage measurable_snd
    simp only [Measure.snd_apply hs, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hsnd, Measure.dirac_apply' _ hs,
      Set.mem_preimage, Set.indicator_apply, Pi.one_apply, ← hpr]
    split_ifs <;> ring

private lemma eLpNorm_edist_dirac_triple {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α] (a b : α) (p r : ℝ≥0) :
    eLpNorm (fun z : α × α ↦ edist z.1 z.2) 1
      ((p : ℝ≥0∞) • Measure.dirac (a, a) + (p : ℝ≥0∞) • Measure.dirac (b, b) +
        (r : ℝ≥0∞) • Measure.dirac (a, b)) = (r : ℝ≥0∞) * edist a b := by
  rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable,
    lintegral_add_measure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' (a, a) measurable_edist.eNorm,
    lintegral_dirac' (b, b) measurable_edist.eNorm,
    lintegral_dirac' (a, b) measurable_edist.eNorm]
  simp

/-- One-step `1`-Wasserstein contraction for `twoStateFlipKernel p hp`:
`W₁(κ x, κ y) ≤ ‖1 - 2 * p‖₊ * edist x y`. -/
theorem wassersteinEDist_one_twoStateFlipKernel_le (p : ℝ≥0) (hp : p ≤ 1)
    (x y : RademacherSupport) :
    TauCeti.wassersteinEDist 1 (twoStateFlipKernel p hp x) (twoStateFlipKernel p hp y) ≤
      (‖1 - 2 * (p : ℝ)‖₊ : ℝ≥0∞) * edist x y := by
  rcases RademacherSupport.eq_or_eq_negPoint x y with rfl | rfl
  · simp [TauCeti.wassersteinEDist_self]
  · set r : ℝ≥0 := ‖1 - 2 * (p : ℝ)‖₊
    have h1p_real : ((1 - p : ℝ≥0) : ℝ) = 1 - (p : ℝ) := NNReal.coe_sub hp
    have hneg_neg : x.negPoint.negPoint = x := Subtype.ext (by simp)
    by_cases hp_half : p ≤ 1 - p
    · have hp_real : (p : ℝ) ≤ 1 - (p : ℝ) := by
        simpa [h1p_real] using NNReal.coe_le_coe.mpr hp_half
      have hpr : (p : ℝ≥0∞) + r = ((1 - p : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.coe_add]; congr 1; ext; push_cast
        have hr : (r : ℝ) = 1 - 2 * (p : ℝ) := by
          simp only [r, coe_nnNorm, Real.norm_eq_abs]; exact abs_of_nonneg (by linarith)
        rw [hr, h1p_real]; ring
      have hcoup : TauCeti.IsCoupling
          ((p : ℝ≥0∞) • Measure.dirac (x, x) +
            (p : ℝ≥0∞) • Measure.dirac (x.negPoint, x.negPoint) +
            (r : ℝ≥0∞) • Measure.dirac (x, x.negPoint))
          (twoStateFlipKernel p hp x) (twoStateFlipKernel p hp x.negPoint) := by
        rw [twoStateFlipKernel_apply, twoStateFlipKernel_apply, hneg_neg]
        exact isCoupling_dirac_triple x x.negPoint hpr
      exact (TauCeti.wassersteinEDist_le hcoup 1).trans_eq
        (eLpNorm_edist_dirac_triple x x.negPoint p r)
    · have hp_real : 1 - (p : ℝ) < (p : ℝ) := by
        have := not_le.mp hp_half; simpa [h1p_real] using NNReal.coe_lt_coe.mpr this
      have h1pr : ((1 - p : ℝ≥0) : ℝ≥0∞) + r = p := by
        rw [← ENNReal.coe_add]; congr 1; ext; push_cast
        have hr : (r : ℝ) = 2 * (p : ℝ) - 1 := by
          simp only [r, coe_nnNorm, Real.norm_eq_abs]; rw [abs_of_neg (by linarith)]; ring
        rw [hr, h1p_real]; ring
      have hcoup : TauCeti.IsCoupling
          (((1 - p : ℝ≥0) : ℝ≥0∞) • Measure.dirac (x.negPoint, x.negPoint) +
            ((1 - p : ℝ≥0) : ℝ≥0∞) • Measure.dirac (x, x) +
            (r : ℝ≥0∞) • Measure.dirac (x.negPoint, x))
          (twoStateFlipKernel p hp x) (twoStateFlipKernel p hp x.negPoint) := by
        rw [twoStateFlipKernel_apply, twoStateFlipKernel_apply, hneg_neg,
          add_comm ((1 - p) • Measure.dirac x), add_comm ((1 - p) • Measure.dirac x.negPoint)]
        exact isCoupling_dirac_triple x.negPoint x h1pr
      exact (TauCeti.wassersteinEDist_le hcoup 1).trans_eq
        ((eLpNorm_edist_dirac_triple x.negPoint x (1 - p) r).trans (by rw [edist_comm]))

/-- Exponential correlation decay for Lipschitz observables of the two-state lazy flip chain
when `0 < p` and `p < 1` (`|1 - 2 * p| < 1`). -/
theorem abs_covariance_markovChainLaw_twoStateFlipKernel_le {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p < 1)
    (x : RademacherSupport) {Kf Kg : ℝ≥0} {f g : RademacherSupport → ℝ}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) (n k : ℕ) :
    |ProbabilityTheory.covariance (fun ω ↦ f (ω n)) (fun ω ↦ g (ω (n + k)))
        (TauCeti.Probability.markovChainLaw (Measure.dirac x) (twoStateFlipKernel p hp1.le))| ≤
      ((n : ℝ) / (1 - |1 - 2 * (p : ℝ)|) ^ 2) * (Kf : ℝ) * (Kg : ℝ) * |1 - 2 * (p : ℝ)| ^ k := by
  have hp0' : (0 : ℝ) < (p : ℝ) := hp0
  have hp1' : (p : ℝ) < 1 := hp1
  have habs_lt : |1 - 2 * (p : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hγ_lt : ‖1 - 2 * (p : ℝ)‖₊ < 1 := by
    simpa [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs] using habs_lt
  have h1 := abs_covariance_markovChainLaw_dirac_le (twoStateFlipKernel p hp1.le)
    (hasTransportEntropy_twoStateFlipKernel p hp1.le)
    (wassersteinEDist_one_twoStateFlipKernel_le p hp1.le) x hf hg n k
  have hV : (dgwSubgaussianConst 1 ‖1 - 2 * (p : ℝ)‖₊ n : ℝ) ≤
      (n : ℝ) / (1 - |1 - 2 * (p : ℝ)|) ^ 2 := by
    simpa [coe_nnNorm, Real.norm_eq_abs] using coe_dgwSubgaussianConst_le 1 hγ_lt n
  have hcoef : (dgwSubgaussianConst 1 ‖1 - 2 * (p : ℝ)‖₊ n : ℝ) * (Kf : ℝ) * (Kg : ℝ) *
      |1 - 2 * (p : ℝ)| ^ k ≤
      ((n : ℝ) / (1 - |1 - 2 * (p : ℝ)|) ^ 2) * (Kf : ℝ) * (Kg : ℝ) *
        |1 - 2 * (p : ℝ)| ^ k := by gcongr
  simpa [coe_nnNorm, Real.norm_eq_abs] using h1.trans hcoef

end ConcreteWitnesses

end ProbabilityTheory.Kernel
