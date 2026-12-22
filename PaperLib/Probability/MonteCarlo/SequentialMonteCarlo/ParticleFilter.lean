module

public import PaperLib.Probability.Filtering.FeynmanKacSemigroup
public import PaperLib.Probability.MonteCarlo.SequentialMonteCarlo.Resampling
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Moments.Pi

/-!
# Variable-Population Feynman–Kac Particle Filters

Self-normalized particle weights on the standard simplex, predictive and
Boltzmann–Gibbs-updated empirical particle measures, variable-population sequential Monte Carlo
(SMC) transition kernels and marginal particle laws over time-indexed measurable spaces
$(E_t, \mathcal{E}_t)_{t \in \mathbb{N}}$, deterministic Boltzmann–Gibbs perturbation-ratio
bounds, non-asymptotic $L^2$ error recursion $\kappa_t$ for arbitrary $L^2$-consistent resampling
schemes, asymptotic convergence ($L^2$, in probability, and in expectation) along diverging
particle schedules, a private variable-population funnel witness on `Bool`, and an
unbounded-potential integrability counterexample on `ℝ`.

## Main declarations

All public declarations live in `namespace PaperLib.ProbabilityTheory`:

- Normalized weights & empirical measures: `smcNormalizedWeights`, `smcNormalizedWeights_def`,
  `smcNormalizedWeights_weights_of_pos`, `smcNormalizedWeights_weights_of_nonpos`,
  `measurable_smcNormalizedWeights`, `smcPredictiveEmpirical`, `smcPredictiveEmpirical_def`,
  `smcUpdatedEmpirical`, `smcUpdatedEmpirical_def`, `measureEval_smcPredictiveEmpirical`,
  `measureEval_smcUpdatedEmpirical_eq_simplexEval`.
- SMC kernels & marginal laws: `smcStepKernel`, `smcStepKernel_of_measurable`,
  `integral_smcStepKernel`, `smcMarginalLaw`, `smcMarginalLaw_zero`, `smcMarginalLaw_succ`.
- Non-asymptotic $L^2$ error propagation: `smcL2Bound`, `smcL2Bound_zero`, `smcL2Bound_succ`,
  `boltzmannGibbs_ratio_error_le`, `l2_measureEval_smcPredictiveEmpirical_sub_feynmanKacFlow_le`,
  `l2_measureEval_smcUpdatedEmpirical_sub_boltzmannGibbs_le`.
- Asymptotic convergence: `tendsto_smcL2Bound_zero`,
  `tendsto_l2_measureEval_smcPredictiveEmpirical`,
  `tendsto_inProbability_measureEval_smcPredictiveEmpirical`,
  `tendsto_mean_smcPredictiveEmpirical`, `tendsto_l2_measureEval_smcUpdatedEmpirical`,
  `tendsto_inProbability_measureEval_smcUpdatedEmpirical`, `tendsto_mean_smcUpdatedEmpirical`.
- Concrete counterexample: `unbounded_potential_not_integrable_counterexample`.

## References

* Xun Su, Jianming Huang, Yang Yusen, Zhongxi Fang, Hiroyuki Kasai, *Navigating the
  Exploration-Exploitation Tradeoff in Inference-Time Scaling of Diffusion Models*,
  arXiv:2508.12361 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Convexity Filter Finset Set
open scoped ENNReal NNReal ProbabilityTheory BigOperators Topology

namespace PaperLib.ProbabilityTheory

/-! ### Self-Normalized Weights and Empirical Particle Measures -/
section WeightsAndEmpirical

/-- Self-normalized particle weights $w_i^N(x) = G(x_i) / \sum_{j=0}^n G(x_j)$ on the standard
simplex when every $G(x_j) \ge 0$ and $\sum_{j=0}^n G(x_j) > 0$, defaulting to uniform weights
$1/(n+1)$ otherwise. -/
@[expose] noncomputable def smcNormalizedWeights {X : Type*} (G : X → ℝ) {n : ℕ}
    (x : Fin (n + 1) → X) : StdSimplex ℝ≥0 (Fin (n + 1)) :=
  let _ := Classical.propDecidable
  if h : (∀ j : Fin (n + 1), 0 ≤ G (x j)) ∧ 0 < ∑ j : Fin (n + 1), G (x j) then
    { weights := Finsupp.equivFunOnFinite.symm fun i ↦
        Real.toNNReal (G (x i) / ∑ j : Fin (n + 1), G (x j))
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.coe_equivFunOnFinite_symm]
        apply NNReal.eq
        push_cast
        have hsum_pos : 0 < ∑ j : Fin (n + 1), G (x j) := h.2
        have hnn : ∀ i : Fin (n + 1), 0 ≤ G (x i) / ∑ j : Fin (n + 1), G (x j) :=
          fun i ↦ div_nonneg (h.1 i) hsum_pos.le
        simp_rw [Real.coe_toNNReal _ (hnn _), ← Finset.sum_div]
        exact div_self hsum_pos.ne' }
  else
    { weights := Finsupp.equivFunOnFinite.symm fun _ ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) }

/-- Definitional unfolding of `smcNormalizedWeights`. -/
lemma smcNormalizedWeights_def {X : Type*} (G : X → ℝ) {n : ℕ} (x : Fin (n + 1) → X) :
    smcNormalizedWeights G x =
      let _ := Classical.propDecidable
      if h : (∀ j : Fin (n + 1), 0 ≤ G (x j)) ∧ 0 < ∑ j : Fin (n + 1), G (x j) then
        { weights := Finsupp.equivFunOnFinite.symm fun i ↦
            Real.toNNReal (G (x i) / ∑ j : Fin (n + 1), G (x j))
          nonneg := fun _ ↦ bot_le
          total := by
            rw [Finsupp.sum_fintype _ _ (by simp)]
            simp only [Finsupp.coe_equivFunOnFinite_symm]
            apply NNReal.eq; push_cast
            simp_rw [Real.coe_toNNReal _ (div_nonneg (h.1 _) h.2.le), ← Finset.sum_div]
            exact div_self h.2.ne' }
      else
        { weights := Finsupp.equivFunOnFinite.symm fun _ ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹
          nonneg := fun _ ↦ bot_le
          total := by
            rw [Finsupp.sum_fintype _ _ (by simp)]
            simp only [Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul]
            exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) } := rfl

/-- Component formula for `smcNormalizedWeights` when all particle potentials are nonnegative and
their sum is positive. -/
lemma smcNormalizedWeights_weights_of_pos {X : Type*} {G : X → ℝ} {n : ℕ}
    {x : Fin (n + 1) → X} (hnonneg : ∀ j : Fin (n + 1), 0 ≤ G (x j))
    (hpos : 0 < ∑ j : Fin (n + 1), G (x j)) (i : Fin (n + 1)) :
    ((smcNormalizedWeights G x).weights i : ℝ) = G (x i) / ∑ j : Fin (n + 1), G (x j) := by
  classical
  have h : (∀ j : Fin (n + 1), 0 ≤ G (x j)) ∧ 0 < ∑ j : Fin (n + 1), G (x j) := ⟨hnonneg, hpos⟩
  simp only [smcNormalizedWeights_def, dite_eq_left h, Finsupp.coe_equivFunOnFinite_symm,
    Real.coe_toNNReal _ (div_nonneg (hnonneg i) hpos.le)]

/-- Uniform fallback formula for `smcNormalizedWeights` when the positivity condition fails. -/
lemma smcNormalizedWeights_weights_of_nonpos {X : Type*} {G : X → ℝ} {n : ℕ}
    {x : Fin (n + 1) → X}
    (h : ¬ ((∀ j : Fin (n + 1), 0 ≤ G (x j)) ∧ 0 < ∑ j : Fin (n + 1), G (x j)))
    (i : Fin (n + 1)) :
    ((smcNormalizedWeights G x).weights i : ℝ) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
  classical
  simp [smcNormalizedWeights_def, dite_eq_right h]

/-- Measurability of `smcNormalizedWeights G` for a measurable potential $G : X \to \mathbb{R}$. -/
@[fun_prop]
theorem measurable_smcNormalizedWeights {X : Type*} [MeasurableSpace X] {G : X → ℝ}
    (hG : Measurable G) {n : ℕ} :
    Measurable (smcNormalizedWeights G (n := n)) := by
  refine Convexity.StdSimplex.measurable_iff_toFun_comp_weights.mpr
    (measurable_pi_iff.mpr fun i ↦ ?_)
  have hcoord : Measurable fun x : Fin (n + 1) → X ↦
      ((smcNormalizedWeights G x).weights i : ℝ) := by
    have hset : MeasurableSet
        {x : Fin (n + 1) → X |
          (∀ j : Fin (n + 1), 0 ≤ G (x j)) ∧ 0 < ∑ j : Fin (n + 1), G (x j)} := by
      rw [Set.ofPred_and, Set.ofPred_forall]
      exact (MeasurableSet.iInter fun j : Fin (n + 1) ↦
        measurableSet_le measurable_const (hG.comp (measurable_pi_apply j))).inter
        (measurableSet_lt measurable_const
          (Finset.measurable_sum _ fun j _ ↦ hG.comp (measurable_pi_apply j)))
    have heq : (fun x : Fin (n + 1) → X ↦ ((smcNormalizedWeights G x).weights i : ℝ)) =
        fun x ↦
          let _ := Classical.propDecidable
          if (∀ j : Fin (n + 1), 0 ≤ G (x j)) ∧ 0 < ∑ j : Fin (n + 1), G (x j) then
            G (x i) / ∑ j : Fin (n + 1), G (x j)
          else ((n + 1 : ℕ) : ℝ)⁻¹ := by
      ext x; dsimp only
      by_cases hx : (∀ j : Fin (n + 1), 0 ≤ G (x j)) ∧ 0 < ∑ j : Fin (n + 1), G (x j)
      · rw [smcNormalizedWeights_weights_of_pos hx.1 hx.2 i]; split_ifs; rfl
      · rw [smcNormalizedWeights_weights_of_nonpos hx i]; split_ifs; rfl
    rw [heq]
    exact Measurable.ite hset
      ((hG.comp (measurable_pi_apply i)).div
        (Finset.measurable_sum _ fun j _ ↦ hG.comp (measurable_pi_apply j)))
      measurable_const
  exact hcoord.nnreal_mk

/-- Predictive empirical measure $\eta^N(x) = \frac{1}{n+1} \sum_{i=0}^n \delta_{x_i}$ associated
with a particle tuple $x : \mathrm{Fin}\,(n + 1) \to X$. -/
@[expose] noncomputable def smcPredictiveEmpirical {X : Type*} [MeasurableSpace X] {n : ℕ}
    (x : Fin (n + 1) → X) : Measure X :=
  (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)

/-- Definitional unfolding of `smcPredictiveEmpirical`. -/
lemma smcPredictiveEmpirical_def {X : Type*} [MeasurableSpace X] {n : ℕ} (x : Fin (n + 1) → X) :
    smcPredictiveEmpirical x = (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) := rfl

instance instIsProbabilityMeasureSmcPredictiveEmpirical {X : Type*} [MeasurableSpace X] {n : ℕ}
    (x : Fin (n + 1) → X) : IsProbabilityMeasure (smcPredictiveEmpirical x) := by
  rw [smcPredictiveEmpirical_def]; infer_instance

/-- Updated empirical measure $\widehat{\eta}^N(x) = \Psi_G(\eta^N(x))$ when
$\eta^N(x)(G) > 0$, defaulting to $\eta^N(x)$ otherwise. -/
@[expose] noncomputable def smcUpdatedEmpirical {X : Type*} [MeasurableSpace X] (G : X → ℝ) {n : ℕ}
    (x : Fin (n + 1) → X) : Measure X :=
  if 0 < measureEval (smcPredictiveEmpirical x) G then
    boltzmannGibbs G (smcPredictiveEmpirical x)
  else
    smcPredictiveEmpirical x

/-- Definitional unfolding of `smcUpdatedEmpirical`. -/
lemma smcUpdatedEmpirical_def {X : Type*} [MeasurableSpace X] (G : X → ℝ) {n : ℕ}
    (x : Fin (n + 1) → X) :
    smcUpdatedEmpirical G x = if 0 < measureEval (smcPredictiveEmpirical x) G then
      boltzmannGibbs G (smcPredictiveEmpirical x) else smcPredictiveEmpirical x := rfl

/-- Evaluation of a measurable observable $\varphi$ against the predictive empirical measure
$\eta^N(x) = \frac{1}{n+1} \sum_{i=0}^n \delta_{x_i}$. -/
theorem measureEval_smcPredictiveEmpirical {X : Type*} [MeasurableSpace X] {n : ℕ}
    (x : Fin (n + 1) → X) {φ : X → ℝ} (hφ : Measurable φ) :
    measureEval (smcPredictiveEmpirical x) φ =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), φ (x i) := by
  rw [smcPredictiveEmpirical_def, measureEval_apply,
    TauCeti.Probability.integral_empiricalMeasureOfFintype hφ.stronglyMeasurable,
    Fintype.card_fin, smul_eq_mul]

/-- Under nonnegative particle weights with positive total sum, evaluating a measurable observable
$\varphi$ against the updated empirical measure equals the simplex expectation under
`smcNormalizedWeights G x`. -/
theorem measureEval_smcUpdatedEmpirical_eq_simplexEval {X : Type*} [MeasurableSpace X]
    {G : X → ℝ} (hG : Measurable G) {n : ℕ} {x : Fin (n + 1) → X}
    (hG_nonneg : ∀ j : Fin (n + 1), 0 ≤ G (x j)) (hpos : 0 < ∑ j : Fin (n + 1), G (x j))
    {φ : X → ℝ} (hφ : Measurable φ) :
    measureEval (smcUpdatedEmpirical G x) φ =
      simplexEval (smcNormalizedWeights G x) (fun i ↦ φ (x i)) := by
  have hpred_pos : 0 < measureEval (smcPredictiveEmpirical x) G := by
    rw [measureEval_smcPredictiveEmpirical x hG]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))) hpos
  have hupd : smcUpdatedEmpirical G x = boltzmannGibbs G (smcPredictiveEmpirical x) := by
    rw [smcUpdatedEmpirical_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpred_pos))]
  rw [hupd, boltzmannGibbs_of_pos hpred_pos, measureEval_apply, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hG.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hpred_pos.le, smul_eq_mul, inv_mul_eq_div]
  have hsmul : (fun z ↦ (ENNReal.ofReal (G z)).toReal • φ z) =
      (fun z ↦ (ENNReal.ofReal (G z)).toReal) • φ := rfl
  have hnum : ∫ z, (ENNReal.ofReal (G z)).toReal • φ z ∂(smcPredictiveEmpirical x) =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), G (x i) * φ (x i) := by
    rw [smcPredictiveEmpirical_def, hsmul,
      TauCeti.Probability.integral_empiricalMeasureOfFintype
        ((hG.ennreal_ofReal.ennreal_toReal).smul hφ).stronglyMeasurable,
      Fintype.card_fin, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ENNReal.toReal_ofReal (hG_nonneg i)]
  rw [hnum, measureEval_smcPredictiveEmpirical x hG,
    mul_div_mul_left _ _ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))),
    simplexEval_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smcNormalizedWeights_weights_of_pos hG_nonneg hpos i, div_mul_eq_mul_div]

end WeightsAndEmpirical

/-! ### Variable-Population SMC Transition Kernels and Marginal Laws -/
section StepKernelAndMarginalLaw

private lemma measurable_finCons {α : Type*} [MeasurableSpace α] {m : ℕ} :
    Measurable fun q : α × (Fin m → α) ↦ (Fin.cons q.1 q.2 : Fin (m + 1) → α) := by
  refine measurable_pi_iff.mpr fun k ↦ Fin.cases ?_ ?_ k
  · simp only [Fin.cons_zero]; exact measurable_fst
  · intro j; simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd

private lemma map_finCons_prod {α : Type*} [MeasurableSpace α] {m : ℕ}
    (μ : Fin (m + 1) → Measure α) [∀ k, IsProbabilityMeasure (μ k)] :
    ((μ 0).prod (Measure.pi fun j : Fin m ↦ μ j.succ)).map
        (fun q : α × (Fin m → α) ↦ (Fin.cons q.1 q.2 : Fin (m + 1) → α)) =
      Measure.pi μ := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply measurable_finCons (MeasurableSet.univ_pi hs)]
  have hpre : (fun q : α × (Fin m → α) ↦ (Fin.cons q.1 q.2 : Fin (m + 1) → α)) ⁻¹'
      Set.univ.pi s = s 0 ×ˢ Set.univ.pi (fun j : Fin m ↦ s j.succ) := by
    ext ⟨y₀, y'⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    exact ⟨fun h ↦ ⟨by simpa using h 0, fun j ↦ by simpa using h j.succ⟩,
      fun h k ↦ Fin.cases (by simpa using h.1) (fun j ↦ by simpa using h.2 j) k⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_succ]

private noncomputable def smcSingleOffspringKernel {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (M : Kernel X Y) (n : ℕ) :
    Kernel ((Fin (n + 1) → X) × Fin (n + 1)) Y where
  toFun p := M (p.1 p.2)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun p : (Fin (n + 1) → X) × Fin (n + 1) ↦ M (p.1 p.2) s) =
        fun p ↦ ∑ j : Fin (n + 1), if p.2 = j then M (p.1 j) s else 0 := by
      ext ⟨x, j₀⟩
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro hj; exact False.elim (hj (Finset.mem_univ j₀))
    rw [heq]
    exact Finset.measurable_sum _ fun j _ ↦
      Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
        ((M.measurable_coe hs).comp ((measurable_pi_apply j).comp measurable_fst)) measurable_const

private instance instIsMarkovKernelSmcSingleOffspring {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (M : Kernel X Y) [IsMarkovKernel M] (n : ℕ) :
    IsMarkovKernel (smcSingleOffspringKernel M n) :=
  ⟨fun p ↦ by change IsProbabilityMeasure (M (p.1 p.2)); infer_instance⟩

private noncomputable def smcOffspringKernelAux {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (M : Kernel X Y) [IsMarkovKernel M] (n : ℕ) :
    ∀ m : ℕ, Kernel ((Fin (n + 1) → X) × (Fin m → Fin (n + 1))) (Fin m → Y)
  | 0 => Kernel.const _ (Measure.dirac Fin.elim0)
  | m + 1 =>
      let kHead : Kernel ((Fin (n + 1) → X) × (Fin (m + 1) → Fin (n + 1))) Y :=
        (smcSingleOffspringKernel M n).comap (fun p ↦ (p.1, p.2 0))
          (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
      let kTail : Kernel ((Fin (n + 1) → X) × (Fin (m + 1) → Fin (n + 1))) (Fin m → Y) :=
        (smcOffspringKernelAux M n m).comap (fun p ↦ (p.1, fun k ↦ p.2 k.succ))
          (measurable_fst.prodMk (measurable_pi_iff.mpr fun k ↦
            (measurable_pi_apply k.succ).comp measurable_snd))
      (kHead ×ₖ kTail).map (fun q ↦ (Fin.cons q.1 q.2 : Fin (m + 1) → Y))

private instance instIsMarkovKernelSmcOffspringAux {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (M : Kernel X Y) [IsMarkovKernel M] (n m : ℕ) :
    IsMarkovKernel (smcOffspringKernelAux M n m) := by
  induction m with
  | zero => dsimp only [smcOffspringKernelAux]; infer_instance
  | succ m _ =>
    dsimp only [smcOffspringKernelAux]
    exact Kernel.IsMarkovKernel.map _ measurable_finCons

private lemma smcOffspringKernelAux_apply {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (M : Kernel X Y) [IsMarkovKernel M] (n m : ℕ)
    (p : (Fin (n + 1) → X) × (Fin m → Fin (n + 1))) :
    smcOffspringKernelAux M n m p = Measure.pi fun k : Fin m ↦ M (p.1 (p.2 k)) := by
  induction m with
  | zero =>
    dsimp only [smcOffspringKernelAux]; rw [Kernel.const_apply]; ext s hs
    have huniv : ∀ f : Fin 0 → Y, f = Fin.elim0 := fun f ↦ funext fun i ↦ Fin.elim0 i
    by_cases h0 : Fin.elim0 ∈ s
    · have hs_eq : s = Set.univ := Set.eq_univ_of_forall fun f ↦ huniv f ▸ h0
      rw [hs_eq, measure_univ, measure_univ]
    · have hs_eq : s = ∅ := Set.eq_empty_of_forall_notMem fun f hf ↦ h0 (huniv f ▸ hf)
      rw [hs_eq, measure_empty, measure_empty]
  | succ m ih =>
    rw [← map_finCons_prod (fun k : Fin (m + 1) ↦ M (p.1 (p.2 k)))]
    dsimp only [smcOffspringKernelAux]
    rw [Kernel.map_apply _ measurable_finCons, Kernel.prod_apply,
      Kernel.comap_apply, Kernel.comap_apply, ih]; rfl

/-- One-step SMC transition kernel $K^{\mathrm{SMC}}_{n,m}$ on particle clouds: given
$x \in X^{n+1}$, draws an ancestor tuple $a \sim R(w^N(x))$ (defaulting to the constant
zero-ancestor Dirac law when $G$ is not measurable) and conditionally independent offspring
$y_k \sim M(x_{a_k})$ for $k \in \{0, \dots, m\}$. -/
noncomputable def smcStepKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (M : Kernel X Y) (G : X → ℝ) {n m : ℕ}
    (R : Kernel (StdSimplex ℝ≥0 (Fin (n + 1))) (Fin (m + 1) → Fin (n + 1))) :
    Kernel (Fin (n + 1) → X) (Fin (m + 1) → Y) :=
  let _ := Classical.propDecidable
  if _hM : IsMarkovKernel M then
    if hG : Measurable G then
      smcOffspringKernelAux M n (m + 1) ∘ₖ
        (Kernel.id ×ₖ R.comap (smcNormalizedWeights G) (measurable_smcNormalizedWeights hG))
    else
      smcOffspringKernelAux M n (m + 1) ∘ₖ
        (Kernel.id ×ₖ Kernel.const _ (Measure.dirac (fun _ : Fin (m + 1) ↦ (0 : Fin (n + 1)))))
  else 0

instance instIsMarkovKernelSmcStepKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (M : Kernel X Y) [hM : IsMarkovKernel M] (G : X → ℝ) {n m : ℕ}
    (R : Kernel (StdSimplex ℝ≥0 (Fin (n + 1))) (Fin (m + 1) → Fin (n + 1))) [IsMarkovKernel R] :
    IsMarkovKernel (smcStepKernel M G R) := by
  classical
  dsimp only [smcStepKernel]
  rw [dite_eq_left hM]
  split_ifs with hG <;> infer_instance

private lemma dirac_prod_eq_map_prodMk {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (x : α) (μ : Measure β) [IsProbabilityMeasure μ] :
    (Measure.dirac x).prod μ = μ.map (Prod.mk x) := by
  ext s hs
  rw [Measure.prod_apply hs, lintegral_dirac' _ (measurable_measure_prodMk_left hs),
    Measure.map_apply measurable_prodMk_left hs]

/-- Evaluation of `smcStepKernel` when $G$ is measurable:
$K^{\mathrm{SMC}}(x, \cdot) =
\int \bigl(\bigotimes_{k=0}^m M(x_{a_k})\bigr)\,R(w^N(x), \mathrm{d}a)$. -/
theorem smcStepKernel_of_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (M : Kernel X Y) [hM : IsMarkovKernel M] {G : X → ℝ} (hG : Measurable G) {n m : ℕ}
    (R : Kernel (StdSimplex ℝ≥0 (Fin (n + 1))) (Fin (m + 1) → Fin (n + 1)))
    [IsMarkovKernel R] (x : Fin (n + 1) → X) :
    smcStepKernel M G R x =
      (R (smcNormalizedWeights G x)).bind
        fun a ↦ Measure.pi fun k : Fin (m + 1) ↦ M (x (a k)) := by
  classical
  have hdef : smcStepKernel M G R x =
      (smcOffspringKernelAux M n (m + 1) ∘ₖ
        (Kernel.id ×ₖ R.comap (smcNormalizedWeights G)
          (measurable_smcNormalizedWeights hG))) x := by
    dsimp only [smcStepKernel]
    rw [dite_eq_left hM, dite_eq_left hG]
  rw [hdef, Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply,
    dirac_prod_eq_map_prodMk, Measure.bind_map measurable_prodMk_left.aemeasurable
      (Kernel.aemeasurable _)]
  simp_rw [smcOffspringKernelAux_apply]

/-- Integral evaluation against `smcStepKernel` when $G$ is measurable:
$\int F(y)\,K^{\mathrm{SMC}}(x, \mathrm{d}y) =
\int \Bigl(\int F(y)\,\bigl(\bigotimes_{k=0}^m M(x_{a_k})\bigr)(\mathrm{d}y)\Bigr)\,
R(w^N(x), \mathrm{d}a)$. -/
theorem integral_smcStepKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (M : Kernel X Y) [IsMarkovKernel M] {G : X → ℝ} (hG : Measurable G) {n m : ℕ}
    (R : Kernel (StdSimplex ℝ≥0 (Fin (n + 1))) (Fin (m + 1) → Fin (n + 1)))
    [IsMarkovKernel R] (x : Fin (n + 1) → X) {F : (Fin (m + 1) → Y) → ℝ}
    (hF : IsBoundedMeasurable F) :
    ∫ y, F y ∂(smcStepKernel M G R x) =
      ∫ a, (∫ y, F y ∂(Measure.pi fun k : Fin (m + 1) ↦ M (x (a k))))
        ∂(R (smcNormalizedWeights G x)) := by
  classical
  have hk_def : smcStepKernel M G R x =
      (smcOffspringKernelAux M n (m + 1) ∘ₖ
        (Kernel.id ×ₖ R.comap (smcNormalizedWeights G)
          (measurable_smcNormalizedWeights hG))) x := by
    dsimp only [smcStepKernel]
    rw [dite_eq_left ‹IsMarkovKernel M›, dite_eq_left hG]
  have hbind : smcStepKernel M G R x =
      smcOffspringKernelAux M n (m + 1) ∘ₘ ((R (smcNormalizedWeights G x)).map (Prod.mk x)) := by
    rw [hk_def, Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply,
      dirac_prod_eq_map_prodMk]
  have hF_int : Integrable F
      (smcOffspringKernelAux M n (m + 1) ∘ₘ ((R (smcNormalizedWeights G x)).map (Prod.mk x))) := by
    rw [← hbind]; exact hF.integrable_finite
  rw [hbind, ← measureEval_apply, measureEval_bind hF_int, measureEval_apply,
    integral_map measurable_prodMk_left.aemeasurable
      (isBoundedMeasurable_kernelMarkovOp _ hF).1.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  dsimp only
  rw [kernelMarkovOp_apply, smcOffspringKernelAux_apply]

variable {E : ℕ → Type*} [∀ t, MeasurableSpace (E t)]

/-- Marginal law $\mathbb{P}_t^N$ of the particle system $(X_t^0, \dots, X_t^{N_t})$ at time $t$,
initialized with i.i.d. particles from $\eta_0$ and propagated by `smcStepKernel`. -/
@[expose] noncomputable def smcMarginalLaw
    (η₀ : Measure (E 0)) (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (N : ℕ → ℕ)
    (R : ∀ t, Kernel (StdSimplex ℝ≥0 (Fin (N t + 1))) (Fin (N (t + 1) + 1) → Fin (N t + 1))) :
    ∀ t, Measure (Fin (N t + 1) → E t)
  | 0 =>
      let _ := Classical.propDecidable
      if _h0 : SigmaFinite η₀ then Measure.pi fun _ : Fin (N 0 + 1) ↦ η₀ else 0
  | t + 1 => smcStepKernel (M t) (G t) (R t) ∘ₘ smcMarginalLaw η₀ M G N R t

/-- Initial particle law $\mathbb{P}_0^N = \eta_0^{\otimes (N_0 + 1)}$ for a $\sigma$-finite
initial distribution $\eta_0$. -/
@[simp] lemma smcMarginalLaw_zero
    (η₀ : Measure (E 0)) [h0 : SigmaFinite η₀] (M : ∀ t, Kernel (E t) (E (t + 1)))
    (G : ∀ t, E t → ℝ) (N : ℕ → ℕ)
    (R : ∀ t, Kernel (StdSimplex ℝ≥0 (Fin (N t + 1))) (Fin (N (t + 1) + 1) → Fin (N t + 1))) :
    smcMarginalLaw η₀ M G N R 0 = Measure.pi fun _ : Fin (N 0 + 1) ↦ η₀ := by
  classical
  dsimp only [smcMarginalLaw]
  exact dite_eq_left h0

/-- Step recursion $\mathbb{P}_{t+1}^N = K^{\mathrm{SMC}}_{t+1} \circ_m \mathbb{P}_t^N$. -/
@[simp] lemma smcMarginalLaw_succ
    (η₀ : Measure (E 0)) (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ) (N : ℕ → ℕ)
    (R : ∀ t, Kernel (StdSimplex ℝ≥0 (Fin (N t + 1))) (Fin (N (t + 1) + 1) → Fin (N t + 1)))
    (t : ℕ) :
    smcMarginalLaw η₀ M G N R (t + 1) =
      smcStepKernel (M t) (G t) (R t) ∘ₘ smcMarginalLaw η₀ M G N R t := rfl

instance instIsProbabilityMeasureSmcMarginalLaw
    (η₀ : Measure (E 0)) [IsProbabilityMeasure η₀]
    (M : ∀ t, Kernel (E t) (E (t + 1))) [∀ t, IsMarkovKernel (M t)]
    (G : ∀ t, E t → ℝ) (N : ℕ → ℕ)
    (R : ∀ t, Kernel (StdSimplex ℝ≥0 (Fin (N t + 1))) (Fin (N (t + 1) + 1) → Fin (N t + 1)))
    [∀ t, IsMarkovKernel (R t)] (t : ℕ) :
    IsProbabilityMeasure (smcMarginalLaw η₀ M G N R t) := by
  induction t with
  | zero => rw [smcMarginalLaw_zero]; infer_instance
  | succ t _ => rw [smcMarginalLaw_succ]; infer_instance

end StepKernelAndMarginalLaw

/-! ### Non-Asymptotic $L^2$ Error Recursion and Perturbation-Ratio Bound -/
section NonAsymptoticL2
variable {E : ℕ → Type*} [∀ t, MeasurableSpace (E t)]

/-- Non-asymptotic $L^2$ error bound recursion $(\kappa_t)_{t \ge 0}$ for a variable-population
Feynman–Kac particle filter with particle schedule $(N_t)_{t \ge 0}$ and resampling consistency
constants $(C_t)_{t \ge 0}$. -/
@[expose] noncomputable def smcL2Bound
    (η₀ : Measure (E 0)) (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (N : ℕ → ℕ) (C : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 / Real.sqrt ((N 0 + 1 : ℕ) : ℝ)
  | s + 1 =>
      (1 + Real.sqrt (C s)) / Real.sqrt ((N (s + 1) + 1 : ℕ) : ℝ) +
        (4 * supNorm (G s) / measureEval (feynmanKacFlow η₀ M G s) (G s)) *
          smcL2Bound η₀ M G N C s

/-- Initial value $\kappa_0 = (N_0 + 1)^{-1/2}$ of `smcL2Bound`. -/
@[simp] lemma smcL2Bound_zero
    (η₀ : Measure (E 0)) (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (N : ℕ → ℕ) (C : ℕ → ℝ) :
    smcL2Bound η₀ M G N C 0 = 1 / Real.sqrt ((N 0 + 1 : ℕ) : ℝ) := rfl

/-- Step recursion for `smcL2Bound`. -/
@[simp] lemma smcL2Bound_succ
    (η₀ : Measure (E 0)) (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ)
    (N : ℕ → ℕ) (C : ℕ → ℝ) (s : ℕ) :
    smcL2Bound η₀ M G N C (s + 1) =
      (1 + Real.sqrt (C s)) / Real.sqrt ((N (s + 1) + 1 : ℕ) : ℝ) +
        (4 * supNorm (G s) / measureEval (feynmanKacFlow η₀ M G s) (G s)) *
          smcL2Bound η₀ M G N C s := rfl

/-- Deterministic perturbation-ratio bound for the Boltzmann–Gibbs operator: for probability
measures $\eta, \mu$ with $\eta(G) > 0$ and $\mu(G) > 0$,
$|\Psi_G(\eta)(\varphi) - \Psi_G(\mu)(\varphi)| \le
\mu(G)^{-1} \bigl(|\eta(h_\mu) - \mu(h_\mu)| + 2 \|\varphi\|_\infty |\eta(G) - \mu(G)|\bigr)$,
where $h_\mu(x) = G(x)(\varphi(x) - \Psi_G(\mu)(\varphi))$. -/
theorem boltzmannGibbs_ratio_error_le {X : Type*} [MeasurableSpace X] {G : X → ℝ}
    (hG : IsBoundedMeasurable G) (hG_nonneg : ∀ x, 0 ≤ G x)
    {η μ : Measure X} [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
    (hη : 0 < measureEval η G) (hμ : 0 < measureEval μ G)
    {φ : X → ℝ} (hφ : IsBoundedMeasurable φ) :
    |measureEval (boltzmannGibbs G η) φ - measureEval (boltzmannGibbs G μ) φ| ≤
      (1 / measureEval μ G) *
        (|measureEval η (fun x ↦ G x * (φ x - measureEval (boltzmannGibbs G μ) φ)) -
            measureEval μ (fun x ↦ G x * (φ x - measureEval (boltzmannGibbs G μ) φ))| +
          2 * supNorm φ * |measureEval η G - measureEval μ G|) := by
  have := isProbabilityMeasure_boltzmannGibbs hG_nonneg hG.integrable_finite hη
  have := isProbabilityMeasure_boltzmannGibbs hG_nonneg hG.integrable_finite hμ
  have hcent := measureEval_mul_sub_measureEval_boltzmannGibbs_eq_zero hG hG_nonneg hμ hφ
  have hη_split :
      measureEval η (fun x ↦ G x * (φ x - measureEval (boltzmannGibbs G μ) φ)) =
        measureEval η G *
          (measureEval (boltzmannGibbs G η) φ - measureEval (boltzmannGibbs G μ) φ) := by
    rw [show (fun x ↦ G x * (φ x - measureEval (boltzmannGibbs G μ) φ)) =
        fun x ↦ G x * φ x - measureEval (boltzmannGibbs G μ) φ * G x by ext x; ring,
      measureEval_sub (f := fun x ↦ G x * φ x)
        (g := fun x ↦ measureEval (boltzmannGibbs G μ) φ * G x)
        (hG.mul hφ).integrable_finite (hG.const_mul _).integrable_finite,
      measureEval_const_mul, measureEval_boltzmannGibbs hG.1 hG_nonneg hη φ]
    have hη_ne : measureEval η G ≠ 0 := hη.ne'
    field_simp [hη_ne]
  have hid :
      measureEval (boltzmannGibbs G η) φ - measureEval (boltzmannGibbs G μ) φ =
        (1 / measureEval μ G) *
          ((measureEval η (fun x ↦ G x * (φ x - measureEval (boltzmannGibbs G μ) φ)) -
              measureEval μ (fun x ↦ G x * (φ x - measureEval (boltzmannGibbs G μ) φ))) +
            (measureEval μ G - measureEval η G) *
              (measureEval (boltzmannGibbs G η) φ - measureEval (boltzmannGibbs G μ) φ)) := by
    rw [hcent, sub_zero, hη_split]
    have hμ_ne : measureEval μ G ≠ 0 := hμ.ne'
    field_simp [hμ_ne]; ring
  have hdiff_le :
      |measureEval (boltzmannGibbs G η) φ - measureEval (boltzmannGibbs G μ) φ| ≤
        2 * supNorm φ :=
    (abs_sub _ _).trans ((add_le_add (abs_measureEval_le_supNorm _ hφ.bddAbove_abs)
      (abs_measureEval_le_supNorm _ hφ.bddAbove_abs)).trans_eq (by ring))
  rw [hid, abs_mul, abs_of_pos (one_div_pos.mpr hμ)]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add_right ?_ _))
    (one_div_nonneg.mpr hμ.le)
  rw [abs_mul, abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)).trans_eq (by ring)

private lemma isBoundedMeasurable_measureEval_smcPredictiveEmpirical {X : Type*}
    [MeasurableSpace X] (n : ℕ) {φ : X → ℝ} (hφ : IsBoundedMeasurable φ) :
    IsBoundedMeasurable fun x : Fin (n + 1) → X ↦ measureEval (smcPredictiveEmpirical x) φ := by
  have heq : (fun x : Fin (n + 1) → X ↦ measureEval (smcPredictiveEmpirical x) φ) =
      fun x ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), φ (x i) :=
    funext fun x ↦ measureEval_smcPredictiveEmpirical x hφ.1
  rw [heq]
  refine IsBoundedMeasurable.const_mul ?_ _
  refine ⟨Finset.measurable_sum _ fun i _ ↦ hφ.1.comp (measurable_pi_apply i),
    ((n + 1 : ℕ) : ℝ) * supNorm φ, fun x ↦ ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ abs_le_supNorm hφ.bddAbove_abs (x i)).trans_eq (by simp))

private lemma isBoundedMeasurable_measureEval_smcUpdatedEmpirical_sub {X : Type*}
    [MeasurableSpace X] {G : X → ℝ} (hG : IsBoundedMeasurable G) (hG_pos : ∀ x, 0 < G x)
    (n : ℕ) {φ : X → ℝ} (hφ : IsBoundedMeasurable φ) (c : ℝ) :
    IsBoundedMeasurable fun x : Fin (n + 1) → X ↦
      measureEval (smcUpdatedEmpirical G x) φ - c := by
  have heq : ∀ x : Fin (n + 1) → X, measureEval (smcUpdatedEmpirical G x) φ =
      simplexEval (smcNormalizedWeights G x) (fun i ↦ φ (x i)) := fun x ↦
    measureEval_smcUpdatedEmpirical_eq_simplexEval hG.1 (fun j ↦ (hG_pos (x j)).le)
      (Finset.sum_pos (fun j _ ↦ hG_pos (x j)) Finset.univ_nonempty) hφ.1
  refine ⟨?_, supNorm φ + |c|, fun x ↦ ?_⟩
  · simp_rw [heq, simplexEval_def]
    refine Measurable.sub (Finset.measurable_sum _ fun i _ ↦ ?_) measurable_const
    have hcomp : Measurable fun w : StdSimplex ℝ≥0 (Fin (n + 1)) ↦ (w.weights i : ℝ) := by fun_prop
    exact (hcomp.comp (measurable_smcNormalizedWeights hG.1)).mul
      (hφ.1.comp (measurable_pi_apply i))
  · have hpred_pos : 0 < measureEval (smcPredictiveEmpirical x) G := by
      rw [measureEval_smcPredictiveEmpirical x hG.1]
      exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))
        (Finset.sum_pos (fun j _ ↦ hG_pos (x j)) Finset.univ_nonempty)
    have hprob_u : IsProbabilityMeasure (smcUpdatedEmpirical G x) := by
      rw [smcUpdatedEmpirical_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpred_pos))]
      exact isProbabilityMeasure_boltzmannGibbs (fun z ↦ (hG_pos z).le)
        hG.integrable_finite hpred_pos
    have hle := abs_measureEval_le_supNorm (smcUpdatedEmpirical G x) hφ.bddAbove_abs
    exact (abs_sub _ _).trans (by linarith)

private lemma memLp_two_of_isBoundedMeasurable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} (hf : IsBoundedMeasurable f) :
    MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq hf.1.aestronglyMeasurable).2 (hf.pow 2).integrable_finite

private lemma integral_eval_pi {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Fin (n + 1) → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    {φ : X → ℝ} (hφ : Measurable φ) (i : Fin (n + 1)) :
    ∫ x, φ (x i) ∂(Measure.pi μ) = measureEval (μ i) φ := by
  have hmap : ∫ x, φ (x i) ∂(Measure.pi μ) = ∫ z, φ z ∂((Measure.pi μ).map (Function.eval i)) :=
    (integral_map (measurable_pi_apply i).aemeasurable hφ.aestronglyMeasurable).symm
  rw [hmap, (measurePreserving_eval μ i).map_eq, measureEval_apply]

private lemma mse_pi_empirical_le {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ : Fin (n + 1) → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    {φ : X → ℝ} (hφ : IsBoundedMeasurable φ) :
    ∫ x, (measureEval (smcPredictiveEmpirical x) φ -
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), measureEval (μ i) φ) ^ 2 ∂(Measure.pi μ) ≤
      (supNorm φ) ^ 2 / ((n + 1 : ℕ) : ℝ) := by
  have hmean :
      ∫ x, measureEval (smcPredictiveEmpirical x) φ ∂(Measure.pi μ) =
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), measureEval (μ i) φ := by
    simp_rw [measureEval_smcPredictiveEmpirical _ hφ.1]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ by
      have hφi : IsBoundedMeasurable fun x : Fin (n + 1) → X ↦ φ (x i) :=
        ⟨hφ.1.comp (measurable_pi_apply i), hφ.2.imp fun M hM x ↦ hM (x i)⟩
      exact hφi.integrable_finite]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_eval_pi μ hφ.1 i
  rw [show ∫ x, (measureEval (smcPredictiveEmpirical x) φ -
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), measureEval (μ i) φ) ^ 2 ∂(Measure.pi μ) =
    variance (fun x ↦ measureEval (smcPredictiveEmpirical x) φ) (Measure.pi μ) by
      rw [variance_eq_integral
        (isBoundedMeasurable_measureEval_smcPredictiveEmpirical n hφ).1.aemeasurable, hmean]]
  have hfn : (fun x : Fin (n + 1) → X ↦ measureEval (smcPredictiveEmpirical x) φ) =
      fun x ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), φ (x i) :=
    funext fun x ↦ measureEval_smcPredictiveEmpirical x hφ.1
  rw [hfn, variance_const_mul,
    show (fun x : Fin (n + 1) → X ↦ ∑ i : Fin (n + 1), φ (x i)) =
      ∑ i : Fin (n + 1), fun x ↦ φ (x i) by ext x; simp,
    variance_sum_pi (μ := μ) (X := fun _ z ↦ φ z)
      (fun i ↦ memLp_two_of_isBoundedMeasurable (μ i) hφ)]
  have hvar_each : ∀ i : Fin (n + 1), variance φ (μ i) ≤ (supNorm φ) ^ 2 := fun i ↦
    (variance_le_expectation_sq hφ.1.aestronglyMeasurable).trans
      ((integral_mono (hφ.pow 2).integrable_finite (integrable_const _) fun z ↦ by
        simpa [sq_abs] using
          pow_le_pow_left₀ (abs_nonneg (φ z)) (abs_le_supNorm hφ.bddAbove_abs z) 2
      ).trans_eq (by simp))
  have hsum_le : ∑ i : Fin (n + 1), variance φ (μ i) ≤ ((n + 1 : ℕ) : ℝ) * (supNorm φ) ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hvar_each i).trans_eq (by simp)
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  exact (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)).trans_eq (by field_simp [hne])

private lemma isProbabilityMeasure_feynmanKacFlow
    {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ) :
    IsProbabilityMeasure (feynmanKacFlow η₀ M G t) := by
  have := hreg.1
  rw [feynmanKacFlow_eq_semigroup η₀ M G (Nat.zero_le t), feynmanKacFlow_zero]
  exact isProbabilityMeasure_feynmanKacSemigroup hreg (Nat.zero_le t) η₀

private lemma measureEval_feynmanKacFlow_pos
    {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (t : ℕ) :
    0 < measureEval (feynmanKacFlow η₀ M G t) (G t) := by
  have := isProbabilityMeasure_feynmanKacFlow hreg t
  simpa only [feynmanKacCompPotential_succ hreg t] using
    measureEval_feynmanKacCompPotential_pos hreg (Nat.le_succ t) (feynmanKacFlow η₀ M G t)

private lemma real_sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b), ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma real_sqrt_one_add_le_one_add_sqrt {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (1 + c) ≤ 1 + Real.sqrt c := by
  simpa using real_sqrt_add_le_add_sqrt zero_le_one hc

private lemma mse_smcStepKernel_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (M : Kernel X Y) [IsMarkovKernel M] {G : X → ℝ} (hG : Measurable G)
    (hG_pos : ∀ x, 0 < G x) {n m : ℕ}
    (R : Kernel (StdSimplex ℝ≥0 (Fin (n + 1))) (Fin (m + 1) → Fin (n + 1)))
    {C : ℝ} (hR : IsConsistentResamplingKernel R C)
    (x : Fin (n + 1) → X) {φ : Y → ℝ} (hφ : IsBoundedMeasurable φ) (target : ℝ) :
    ∫ y, (measureEval (smcPredictiveEmpirical y) φ - target) ^ 2
        ∂(smcStepKernel M G R x) ≤
      (1 + C) * (supNorm φ) ^ 2 / ((m + 1 : ℕ) : ℝ) +
        (measureEval (smcUpdatedEmpirical G x) (kernelMarkovOp M φ) - target) ^ 2 := by
  have := hR.1
  let ψ : Fin (n + 1) → ℝ := fun i ↦ kernelMarkovOp M φ (x i)
  let F : (Fin (m + 1) → Y) → ℝ := fun y ↦ (measureEval (smcPredictiveEmpirical y) φ - target) ^ 2
  have hF : IsBoundedMeasurable F :=
    ((isBoundedMeasurable_measureEval_smcPredictiveEmpirical m hφ).sub
      (isBoundedMeasurable_const target)).pow 2
  rw [integral_smcStepKernel M hG R x hF]
  have hinner : ∀ a : Fin (m + 1) → Fin (n + 1),
      ∫ y, F y ∂(Measure.pi fun k : Fin (m + 1) ↦ M (x (a k))) ≤
        (supNorm φ) ^ 2 / ((m + 1 : ℕ) : ℝ) + (resampledMean a ψ - target) ^ 2 := fun a ↦ by
    let μa : Fin (m + 1) → Measure Y := fun k ↦ M (x (a k))
    have hmean_eq : ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (m + 1), measureEval (μa k) φ =
        resampledMean a ψ := by rw [resampledMean_def]; rfl
    let Δ₁ : (Fin (m + 1) → Y) → ℝ := fun y ↦
      measureEval (smcPredictiveEmpirical y) φ - resampledMean a ψ
    have hΔ₁_bm : IsBoundedMeasurable Δ₁ :=
      (isBoundedMeasurable_measureEval_smcPredictiveEmpirical m hφ).sub
        (isBoundedMeasurable_const _)
    have hΔ₁_mean : ∫ y, Δ₁ y ∂(Measure.pi μa) = 0 := by
      dsimp only [Δ₁]
      rw [integral_sub (f := fun y ↦ measureEval (smcPredictiveEmpirical y) φ)
          (g := fun _ ↦ resampledMean a ψ)
          (isBoundedMeasurable_measureEval_smcPredictiveEmpirical m hφ).integrable_finite
          (integrable_const _)]
      have hm1 : ∫ y, measureEval (smcPredictiveEmpirical y) φ ∂(Measure.pi μa) =
          resampledMean a ψ := by
        simp_rw [measureEval_smcPredictiveEmpirical _ hφ.1]
        rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ by
          have hφk : IsBoundedMeasurable fun y : Fin (m + 1) → Y ↦ φ (y k) :=
            ⟨hφ.1.comp (measurable_pi_apply k), hφ.2.imp fun M hM y ↦ hM (y k)⟩
          exact hφk.integrable_finite, resampledMean_def]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_eval_pi μa hφ.1 k
      rw [hm1, integral_const, probReal_univ, one_smul, sub_self]
    have hsq_eq : F = fun y ↦ (Δ₁ y ^ 2 + 2 * (resampledMean a ψ - target) * Δ₁ y) +
        (resampledMean a ψ - target) ^ 2 := by ext y; dsimp only [F, Δ₁]; ring
    rw [hsq_eq,
      integral_add (f := fun y ↦ Δ₁ y ^ 2 + 2 * (resampledMean a ψ - target) * Δ₁ y)
        (g := fun _ ↦ (resampledMean a ψ - target) ^ 2)
        ((hΔ₁_bm.pow 2).add (hΔ₁_bm.const_mul _)).integrable_finite (integrable_const _),
      integral_add (f := fun y ↦ Δ₁ y ^ 2) (g := fun y ↦ 2 * (resampledMean a ψ - target) * Δ₁ y)
        (hΔ₁_bm.pow 2).integrable_finite (hΔ₁_bm.const_mul _).integrable_finite,
      integral_const_mul, hΔ₁_mean, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
    have hmse1 := mse_pi_empirical_le μa hφ
    rw [hmean_eq] at hmse1
    exact add_le_add_left hmse1 _
  let w := smcNormalizedWeights G x
  have houter_le :
      ∫ a, (∫ y, F y ∂(Measure.pi fun k : Fin (m + 1) ↦ M (x (a k)))) ∂(R w) ≤
        ∫ a, ((supNorm φ) ^ 2 / ((m + 1 : ℕ) : ℝ) + (resampledMean a ψ - target) ^ 2) ∂(R w) :=
    integral_mono Integrable.of_finite Integrable.of_finite hinner
  refine houter_le.trans ?_
  rw [integral_add (f := fun _ ↦ (supNorm φ) ^ 2 / ((m + 1 : ℕ) : ℝ))
      (g := fun a ↦ (resampledMean a ψ - target) ^ 2) (integrable_const _) Integrable.of_finite,
    integral_const, probReal_univ, one_smul]
  have hΔ₂_mean : ∫ a, (resampledMean a ψ - simplexEval w ψ) ∂(R w) = 0 := by
    rw [integral_sub Integrable.of_finite (integrable_const _),
      hR.2.2.1 w ψ, integral_const, probReal_univ, one_smul, sub_self]
  have hsq2 : (fun a : Fin (m + 1) → Fin (n + 1) ↦ (resampledMean a ψ - target) ^ 2) =
      fun a ↦ ((resampledMean a ψ - simplexEval w ψ) ^ 2 +
        2 * (simplexEval w ψ - target) * (resampledMean a ψ - simplexEval w ψ)) +
        (simplexEval w ψ - target) ^ 2 := by ext a; ring
  rw [hsq2,
    integral_add (f := fun a ↦ (resampledMean a ψ - simplexEval w ψ) ^ 2 +
        2 * (simplexEval w ψ - target) * (resampledMean a ψ - simplexEval w ψ))
      (g := fun _ ↦ (simplexEval w ψ - target) ^ 2) Integrable.of_finite (integrable_const _),
    integral_add (f := fun a ↦ (resampledMean a ψ - simplexEval w ψ) ^ 2)
      (g := fun a ↦ 2 * (simplexEval w ψ - target) * (resampledMean a ψ - simplexEval w ψ))
      Integrable.of_finite Integrable.of_finite,
    integral_const_mul, hΔ₂_mean, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  have hψ_sup : supNorm ψ ≤ supNorm φ :=
    supNorm_le_of_forall_abs_le fun i ↦ abs_measureEval_le_supNorm (M (x i)) hφ.bddAbove_abs
  have hres_le : ∫ a, (resampledMean a ψ - simplexEval w ψ) ^ 2 ∂(R w) ≤
      C * (supNorm φ) ^ 2 / ((m + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (hR.2.2.2 w ψ).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (supNorm_nonneg ψ) hψ_sup 2) hR.2.1)
      (by positivity))
  have hsum_pos : 0 < ∑ j : Fin (n + 1), G (x j) :=
    Finset.sum_pos (fun j _ ↦ hG_pos (x j)) Finset.univ_nonempty
  have hupd_eq : simplexEval w ψ = measureEval (smcUpdatedEmpirical G x) (kernelMarkovOp M φ) :=
    (measureEval_smcUpdatedEmpirical_eq_simplexEval hG (fun j ↦ (hG_pos (x j)).le) hsum_pos
      (isBoundedMeasurable_kernelMarkovOp M hφ).1).symm
  rw [← hupd_eq]
  exact (add_le_add_right (add_le_add_left hres_le _) _).trans_eq (by ring)

private lemma mse_smcUpdatedEmpirical_le {X : Type*} [MeasurableSpace X] {G : X → ℝ}
    (hG : IsBoundedMeasurable G) (hG_pos : ∀ x, 0 < G x) {n : ℕ}
    (P : Measure (Fin (n + 1) → X)) [IsProbabilityMeasure P]
    {μ : Measure X} [IsProbabilityMeasure μ] {κ : ℝ} (hκ : 0 ≤ κ)
    (hP : ∀ {ψ : X → ℝ}, IsBoundedMeasurable ψ →
      Real.sqrt (∫ x, (measureEval (smcPredictiveEmpirical x) ψ - measureEval μ ψ) ^ 2 ∂P) ≤
        κ * supNorm ψ)
    {φ : X → ℝ} (hφ : IsBoundedMeasurable φ) :
    Real.sqrt (∫ x, (measureEval (smcUpdatedEmpirical G x) φ -
        measureEval (boltzmannGibbs G μ) φ) ^ 2 ∂P) ≤
      (4 * supNorm G / measureEval μ G) * κ * supNorm φ := by
  have hμG : 0 < measureEval μ G := by
    rw [measureEval_apply]
    refine (integral_pos_iff_support_of_nonneg (fun x ↦ (hG_pos x).le) hG.integrable_finite).mpr ?_
    rw [show Function.support G = Set.univ from Set.eq_univ_of_forall fun x ↦ (hG_pos x).ne',
      measure_univ]
    exact zero_lt_one
  let h₁ : X → ℝ := fun x ↦ G x * (φ x - measureEval (boltzmannGibbs G μ) φ)
  have hh₁_bm : IsBoundedMeasurable h₁ := hG.mul (hφ.sub (isBoundedMeasurable_const _))
  have hh₁_sup : supNorm h₁ ≤ 2 * supNorm G * supNorm φ :=
    (supNorm_mul_sub_measureEval_boltzmannGibbs_le hG (fun x ↦ (hG_pos x).le) hμG hφ).trans
      ((mul_le_mul_of_nonneg_left (osc_le_two_mul_supNorm hφ.bddAbove_abs)
        (supNorm_nonneg G)).trans_eq (by ring))
  have hpt : ∀ x : Fin (n + 1) → X,
      |measureEval (smcUpdatedEmpirical G x) φ - measureEval (boltzmannGibbs G μ) φ| ≤
        (1 / measureEval μ G) *
          (|measureEval (smcPredictiveEmpirical x) h₁ - measureEval μ h₁| +
            2 * supNorm φ * |measureEval (smcPredictiveEmpirical x) G - measureEval μ G|) := by
    intro x
    have hpred_pos : 0 < measureEval (smcPredictiveEmpirical x) G := by
      rw [measureEval_smcPredictiveEmpirical x hG.1]
      exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))
        (Finset.sum_pos (fun j _ ↦ hG_pos (x j)) Finset.univ_nonempty)
    rw [smcUpdatedEmpirical_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpred_pos))]
    exact boltzmannGibbs_ratio_error_le hG (fun x ↦ (hG_pos x).le) hpred_pos hμG hφ
  let A : (Fin (n + 1) → X) → ℝ := fun x ↦
    |measureEval (smcPredictiveEmpirical x) h₁ - measureEval μ h₁|
  let B : (Fin (n + 1) → X) → ℝ := fun x ↦
    2 * supNorm φ * |measureEval (smcPredictiveEmpirical x) G - measureEval μ G|
  have hA₀ : IsBoundedMeasurable fun x : Fin (n + 1) → X ↦
      measureEval (smcPredictiveEmpirical x) h₁ - measureEval μ h₁ :=
    (isBoundedMeasurable_measureEval_smcPredictiveEmpirical n hh₁_bm).sub
      (isBoundedMeasurable_const (measureEval μ h₁))
  have hB₀ : IsBoundedMeasurable fun x : Fin (n + 1) → X ↦
      measureEval (smcPredictiveEmpirical x) G - measureEval μ G :=
    (isBoundedMeasurable_measureEval_smcPredictiveEmpirical n hG).sub
      (isBoundedMeasurable_const (measureEval μ G))
  have hA_bm : IsBoundedMeasurable A :=
    ⟨continuous_abs.measurable.comp hA₀.1,
      hA₀.2.imp fun M hM x ↦ by dsimp only [A]; rw [abs_abs]; exact hM x⟩
  have hB₁ : IsBoundedMeasurable fun x : Fin (n + 1) → X ↦
      |measureEval (smcPredictiveEmpirical x) G - measureEval μ G| :=
    ⟨continuous_abs.measurable.comp hB₀.1, hB₀.2.imp fun M hM x ↦ by rw [abs_abs]; exact hM x⟩
  have hB_bm : IsBoundedMeasurable B := hB₁.const_mul _
  have hupd_bm := isBoundedMeasurable_measureEval_smcUpdatedEmpirical_sub hG hG_pos n hφ
    (measureEval (boltzmannGibbs G μ) φ)
  have hsq_pt : ∀ x : Fin (n + 1) → X,
      (measureEval (smcUpdatedEmpirical G x) φ - measureEval (boltzmannGibbs G μ) φ) ^ 2 ≤
        (1 / measureEval μ G) ^ 2 * (2 * (A x ^ 2 + B x ^ 2)) := fun x ↦ by
    have h3 : |measureEval (smcUpdatedEmpirical G x) φ - measureEval (boltzmannGibbs G μ) φ| ^ 2 ≤
        ((1 / measureEval μ G) * (A x + B x)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hpt x) 2
    rw [sq_abs, mul_pow] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    nlinarith [sq_nonneg (A x - B x)]
  have hint_le :
      ∫ x, (measureEval (smcUpdatedEmpirical G x) φ - measureEval (boltzmannGibbs G μ) φ) ^ 2 ∂P ≤
        (1 / measureEval μ G) ^ 2 * (2 * (∫ x, A x ^ 2 ∂P + ∫ x, B x ^ 2 ∂P)) := by
    calc
      ∫ x, (measureEval (smcUpdatedEmpirical G x) φ - measureEval (boltzmannGibbs G μ) φ) ^ 2 ∂P
          ≤ ∫ x, (1 / measureEval μ G) ^ 2 * (2 * (A x ^ 2 + B x ^ 2)) ∂P :=
        integral_mono (hupd_bm.pow 2).integrable_finite
          (((hA_bm.pow 2).add (hB_bm.pow 2)).const_mul 2 |>.const_mul _).integrable_finite hsq_pt
      _ = (1 / measureEval μ G) ^ 2 * (2 * (∫ x, A x ^ 2 ∂P + ∫ x, B x ^ 2 ∂P)) := by
        rw [integral_const_mul, integral_const_mul,
          integral_add (f := fun x ↦ A x ^ 2) (g := fun x ↦ B x ^ 2)
            (hA_bm.pow 2).integrable_finite (hB_bm.pow 2).integrable_finite]
  have hA_sq : ∫ x, A x ^ 2 ∂P ≤ (κ * (2 * supNorm G * supNorm φ)) ^ 2 := by
    have hA1 : Real.sqrt (∫ x, A x ^ 2 ∂P) ≤ κ * supNorm h₁ := by
      simpa only [A, sq_abs] using hP hh₁_bm
    exact (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (hA1.trans (mul_le_mul_of_nonneg_left hh₁_sup hκ)) 2)
  have hB_sq : ∫ x, B x ^ 2 ∂P ≤ (κ * (2 * supNorm G * supNorm φ)) ^ 2 := by
    rw [show (fun x ↦ B x ^ 2) = fun x ↦ (2 * supNorm φ) ^ 2 *
        (measureEval (smcPredictiveEmpirical x) G - measureEval μ G) ^ 2 by
          ext x; dsimp only [B]; rw [mul_pow, sq_abs], integral_const_mul]
    have hG_sq : ∫ x, (measureEval (smcPredictiveEmpirical x) G - measureEval μ G) ^ 2 ∂P ≤
        (κ * supNorm G) ^ 2 :=
      (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hP hG) 2)
    exact (mul_le_mul_of_nonneg_left hG_sq (sq_nonneg _)).trans_eq (by ring)
  have htot :
      ∫ x, (measureEval (smcUpdatedEmpirical G x) φ - measureEval (boltzmannGibbs G μ) φ) ^ 2 ∂P ≤
        ((4 * supNorm G / measureEval μ G) * κ * supNorm φ) ^ 2 :=
    hint_le.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add hA_sq hB_sq) zero_le_two) (sq_nonneg _)).trans_eq
        (by ring))
  rw [Real.sqrt_le_iff]
  exact ⟨mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (supNorm_nonneg G)) hμG.le)
    hκ) (supNorm_nonneg φ), htot⟩

private lemma smcL2Bound_nonneg
    {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (N : ℕ → ℕ) (C : ℕ → ℝ) (t : ℕ) :
    0 ≤ smcL2Bound η₀ M G N C t := by
  induction t with
  | zero => rw [smcL2Bound_zero]; positivity
  | succ s _ =>
    rw [smcL2Bound_succ]
    have := (measureEval_feynmanKacFlow_pos hreg s).le; have := supNorm_nonneg (G s); positivity

/-- Non-asymptotic $L^2$ error bound for the predictive empirical flow:
$\bigl(\mathbb{E}_{\mathbb{P}_t^N}[(\eta_t^N(\varphi) - \eta_t(\varphi))^2]\bigr)^{1/2} \le
\kappa_t \|\varphi\|_\infty$. -/
theorem l2_measureEval_smcPredictiveEmpirical_sub_feynmanKacFlow_le
    {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (N : ℕ → ℕ)
    (R : ∀ t, Kernel (StdSimplex ℝ≥0 (Fin (N t + 1))) (Fin (N (t + 1) + 1) → Fin (N t + 1)))
    (C : ℕ → ℝ) (hR : ∀ t, IsConsistentResamplingKernel (R t) (C t))
    (t : ℕ) {φ : E t → ℝ} (hφ : IsBoundedMeasurable φ) :
    Real.sqrt (∫ x, (measureEval (smcPredictiveEmpirical x) φ -
        measureEval (feynmanKacFlow η₀ M G t) φ) ^ 2 ∂(smcMarginalLaw η₀ M G N R t)) ≤
      smcL2Bound η₀ M G N C t * supNorm φ := by
  have := hreg.1; have := hreg.2.1; have : ∀ s, IsMarkovKernel (R s) := fun s ↦ (hR s).1
  induction t with
  | zero =>
    rw [smcMarginalLaw_zero, smcL2Bound_zero]
    have hN0 : ((N 0 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmean : ((N 0 + 1 : ℕ) : ℝ)⁻¹ * ∑ _ : Fin (N 0 + 1), measureEval η₀ φ =
        measureEval η₀ φ := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hN0, one_mul]
    have hmse := mse_pi_empirical_le (fun _ : Fin (N 0 + 1) ↦ η₀) hφ
    rw [hmean] at hmse
    rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg (by positivity) (supNorm_nonneg φ), hmse.trans_eq ?_⟩
    rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_eq_inv_mul]
  | succ s ih =>
    have := isProbabilityMeasure_feynmanKacFlow hreg s
    have hstep_flow : measureEval (feynmanKacFlow η₀ M G (s + 1)) φ =
        measureEval (boltzmannGibbs (G s) (feynmanKacFlow η₀ M G s))
          (kernelMarkovOp (M s) φ) := by
      rw [feynmanKacFlow_succ, feynmanKacStep_def]
      have : IsProbabilityMeasure (boltzmannGibbs (G s) (feynmanKacFlow η₀ M G s)) :=
        isProbabilityMeasure_boltzmannGibbs (fun z ↦ (hreg.2.2.2 s z).le)
          (hreg.2.2.1 s).integrable_finite (measureEval_feynmanKacFlow_pos hreg s)
      exact measureEval_bind hφ.integrable_finite
    let F : (Fin (N (s + 1) + 1) → E (s + 1)) → ℝ := fun y ↦
      (measureEval (smcPredictiveEmpirical y) φ -
        measureEval (feynmanKacFlow η₀ M G (s + 1)) φ) ^ 2
    have hF : IsBoundedMeasurable F :=
      ((isBoundedMeasurable_measureEval_smcPredictiveEmpirical (N (s + 1)) hφ).sub
        (isBoundedMeasurable_const _)).pow 2
    rw [smcMarginalLaw_succ, ← measureEval_apply, measureEval_bind hF.integrable_finite,
      measureEval_apply]
    let R_upd : (Fin (N s + 1) → E s) → ℝ := fun x ↦
      (measureEval (smcUpdatedEmpirical (G s) x) (kernelMarkovOp (M s) φ) -
        measureEval (boltzmannGibbs (G s) (feynmanKacFlow η₀ M G s))
          (kernelMarkovOp (M s) φ)) ^ 2
    have hinner : ∀ x : Fin (N s + 1) → E s,
        kernelMarkovOp (smcStepKernel (M s) (G s) (R s)) F x ≤
          (1 + C s) * (supNorm φ) ^ 2 / ((N (s + 1) + 1 : ℕ) : ℝ) + R_upd x := fun x ↦ by
      dsimp only [F, R_upd]; rw [kernelMarkovOp_apply, hstep_flow]
      exact mse_smcStepKernel_le (M s) (hreg.2.2.1 s).1 (hreg.2.2.2 s) (R s) (hR s) x hφ _
    have hupd_bm := isBoundedMeasurable_measureEval_smcUpdatedEmpirical_sub
      (hreg.2.2.1 s) (hreg.2.2.2 s) (N s) (isBoundedMeasurable_kernelMarkovOp (M s) hφ)
      (measureEval (boltzmannGibbs (G s) (feynmanKacFlow η₀ M G s)) (kernelMarkovOp (M s) φ))
    have houter :
        ∫ x, kernelMarkovOp (smcStepKernel (M s) (G s) (R s)) F x
            ∂(smcMarginalLaw η₀ M G N R s) ≤
          (1 + C s) * (supNorm φ) ^ 2 / ((N (s + 1) + 1 : ℕ) : ℝ) +
            ∫ x, R_upd x ∂(smcMarginalLaw η₀ M G N R s) := by
      calc
        ∫ x, kernelMarkovOp (smcStepKernel (M s) (G s) (R s)) F x
            ∂(smcMarginalLaw η₀ M G N R s)
            ≤ ∫ x, ((1 + C s) * (supNorm φ) ^ 2 / ((N (s + 1) + 1 : ℕ) : ℝ) + R_upd x)
                ∂(smcMarginalLaw η₀ M G N R s) :=
          integral_mono (isBoundedMeasurable_kernelMarkovOp _ hF).integrable_finite
            ((isBoundedMeasurable_const _).add (hupd_bm.pow 2)).integrable_finite hinner
        _ = (1 + C s) * (supNorm φ) ^ 2 / ((N (s + 1) + 1 : ℕ) : ℝ) +
              ∫ x, R_upd x ∂(smcMarginalLaw η₀ M G N R s) := by
          rw [integral_add
              (f := fun _ ↦ (1 + C s) * (supNorm φ) ^ 2 / ((N (s + 1) + 1 : ℕ) : ℝ))
              (g := R_upd) (integrable_const _) (hupd_bm.pow 2).integrable_finite,
            integral_const, probReal_univ, one_smul]
    have hupd_l2 := mse_smcUpdatedEmpirical_le (hreg.2.2.1 s) (hreg.2.2.2 s)
      (smcMarginalLaw η₀ M G N R s) (smcL2Bound_nonneg hreg N C s)
      (fun hψ ↦ ih hψ) (isBoundedMeasurable_kernelMarkovOp (M s) hφ)
    have : Nonempty (E s) := nonempty_of_isProbabilityMeasure (feynmanKacFlow η₀ M G s)
    have hMφ_sup : supNorm (kernelMarkovOp (M s) φ) ≤ supNorm φ :=
      supNorm_le_of_forall_abs_le fun z ↦ abs_measureEval_le_supNorm (M s z) hφ.bddAbove_abs
    have hupd_sq :
        ∫ x, R_upd x ∂(smcMarginalLaw η₀ M G N R s) ≤
          ((4 * supNorm (G s) / measureEval (feynmanKacFlow η₀ M G s) (G s)) *
            smcL2Bound η₀ M G N C s * supNorm φ) ^ 2 := by
      have h1 :
          Real.sqrt (∫ x, R_upd x ∂(smcMarginalLaw η₀ M G N R s)) ≤
            (4 * supNorm (G s) / measureEval (feynmanKacFlow η₀ M G s) (G s)) *
              smcL2Bound η₀ M G N C s * supNorm φ :=
        hupd_l2.trans (mul_le_mul_of_nonneg_left hMφ_sup (by
          have := (measureEval_feynmanKacFlow_pos hreg s).le; have := supNorm_nonneg (G s)
          have := smcL2Bound_nonneg hreg N C s; positivity))
      exact (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2)
    have hCs := (hR s).2.1
    have hNs1 : (0 : ℝ) < ((N (s + 1) + 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.succ_pos (N (s + 1)))
    have hterm1 : Real.sqrt ((1 + C s) * (supNorm φ) ^ 2 / ((N (s + 1) + 1 : ℕ) : ℝ)) ≤
        ((1 + Real.sqrt (C s)) / Real.sqrt ((N (s + 1) + 1 : ℕ) : ℝ)) * supNorm φ := by
      rw [Real.sqrt_div (mul_nonneg (by linarith) (sq_nonneg _)),
        Real.sqrt_mul (by linarith), Real.sqrt_sq (supNorm_nonneg φ), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (real_sqrt_one_add_le_one_add_sqrt hCs) (supNorm_nonneg φ))
        (Real.sqrt_nonneg _)
    calc
      Real.sqrt (∫ x, kernelMarkovOp (smcStepKernel (M s) (G s) (R s)) F x
          ∂(smcMarginalLaw η₀ M G N R s))
          ≤ Real.sqrt ((1 + C s) * (supNorm φ) ^ 2 / ((N (s + 1) + 1 : ℕ) : ℝ) +
              ((4 * supNorm (G s) / measureEval (feynmanKacFlow η₀ M G s) (G s)) *
                smcL2Bound η₀ M G N C s * supNorm φ) ^ 2) :=
        Real.sqrt_le_sqrt (houter.trans (add_le_add_right hupd_sq _))
      _ ≤ Real.sqrt ((1 + C s) * (supNorm φ) ^ 2 / ((N (s + 1) + 1 : ℕ) : ℝ)) +
            Real.sqrt (((4 * supNorm (G s) / measureEval (feynmanKacFlow η₀ M G s) (G s)) *
              smcL2Bound η₀ M G N C s * supNorm φ) ^ 2) :=
        real_sqrt_add_le_add_sqrt (div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hNs1.le)
          (sq_nonneg _)
      _ ≤ ((1 + Real.sqrt (C s)) / Real.sqrt ((N (s + 1) + 1 : ℕ) : ℝ)) * supNorm φ +
            (4 * supNorm (G s) / measureEval (feynmanKacFlow η₀ M G s) (G s)) *
              smcL2Bound η₀ M G N C s * supNorm φ := by
        rw [Real.sqrt_sq (by
          have := (measureEval_feynmanKacFlow_pos hreg s).le; have := supNorm_nonneg (G s)
          have := smcL2Bound_nonneg hreg N C s; have := supNorm_nonneg φ; positivity)]
        exact add_le_add_left hterm1 _
      _ = smcL2Bound η₀ M G N C (s + 1) * supNorm φ := by rw [smcL2Bound_succ]; ring

/-- Non-asymptotic $L^2$ error bound for the updated empirical flow:
$\bigl(\mathbb{E}_{\mathbb{P}_t^N}[(\widehat{\eta}_t^N(\varphi) -
\Psi_{G_t}(\eta_t)(\varphi))^2]\bigr)^{1/2} \le
\frac{4 \|G_t\|_\infty}{\eta_t(G_t)} \kappa_t \|\varphi\|_\infty$. -/
theorem l2_measureEval_smcUpdatedEmpirical_sub_boltzmannGibbs_le
    {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (hreg : IsRegularFeynmanKac η₀ M G) (N : ℕ → ℕ)
    (R : ∀ t, Kernel (StdSimplex ℝ≥0 (Fin (N t + 1))) (Fin (N (t + 1) + 1) → Fin (N t + 1)))
    (C : ℕ → ℝ) (hR : ∀ t, IsConsistentResamplingKernel (R t) (C t))
    (t : ℕ) {φ : E t → ℝ} (hφ : IsBoundedMeasurable φ) :
    Real.sqrt (∫ x, (measureEval (smcUpdatedEmpirical (G t) x) φ -
        measureEval (boltzmannGibbs (G t) (feynmanKacFlow η₀ M G t)) φ) ^ 2
      ∂(smcMarginalLaw η₀ M G N R t)) ≤
      (4 * supNorm (G t) / measureEval (feynmanKacFlow η₀ M G t) (G t)) *
        smcL2Bound η₀ M G N C t * supNorm φ := by
  have := isProbabilityMeasure_feynmanKacFlow hreg t
  have := hreg.1; have := hreg.2.1; have : ∀ s, IsMarkovKernel (R s) := fun s ↦ (hR s).1
  exact mse_smcUpdatedEmpirical_le (hreg.2.2.1 t) (hreg.2.2.2 t)
    (smcMarginalLaw η₀ M G N R t) (smcL2Bound_nonneg hreg N C t)
    (fun hψ ↦ l2_measureEval_smcPredictiveEmpirical_sub_feynmanKacFlow_le hreg N R C hR t hψ) hφ

end NonAsymptoticL2

/-! ### Asymptotic Convergence Along Diverging Particle Schedules -/
section AsymptoticConvergence

private lemma tendsto_inv_sqrt_nat_succ_atTop {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun k ↦ 1 / Real.sqrt ((f k + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
  have hcast : Tendsto (fun k ↦ (f k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hf
  have h1 : Tendsto (fun k ↦ ((f k + 1 : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_add, Nat.cast_one] using tendsto_atTop_add_const_right atTop (1 : ℝ) hcast
  exact (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)).congr
    fun _ ↦ (one_div _).symm

private lemma tendsto_inProbability_of_tendsto_l2 {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (X : ∀ k, Ω k → ℝ) (hX : ∀ k, IsBoundedMeasurable (X k))
    (hl2 : Tendsto (fun k ↦ Real.sqrt (∫ ω, (X k ω) ^ 2 ∂(μ k))) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (μ k).real {ω | ε ≤ |X k ω|}) atTop (nhds 0) := by
  have hmse : Tendsto (fun k ↦ ∫ ω, (X k ω) ^ 2 ∂(μ k)) atTop (nhds 0) :=
    (by simpa only [zero_pow two_ne_zero] using hl2.pow 2 :
      Tendsto (fun k ↦ Real.sqrt (∫ ω, (X k ω) ^ 2 ∂(μ k)) ^ 2) atTop (nhds 0)).congr
      fun k ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_div] using hmse.div_const (ε ^ 2)) (fun _ ↦ measureReal_nonneg) fun k ↦ ?_
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ k)
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) ((hX k).pow 2).integrable_finite (ε ^ 2)
  have hsub : {ω | ε ≤ |X k ω|} ⊆ {ω | ε ^ 2 ≤ (X k ω) ^ 2} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; simpa only [sq_abs] using pow_le_pow_left₀ hε.le hω 2
  exact (measureReal_mono hsub).trans ((le_div_iff₀ (sq_pos_of_pos hε)).mpr (by linarith))

private lemma tendsto_mean_of_tendsto_l2 {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (Y : ∀ k, Ω k → ℝ) (hY : ∀ k, IsBoundedMeasurable (Y k)) (c : ℝ)
    (hl2 : Tendsto (fun k ↦ Real.sqrt (∫ ω, (Y k ω - c) ^ 2 ∂(μ k))) atTop (nhds 0)) :
    Tendsto (fun k ↦ ∫ ω, Y k ω ∂(μ k)) atTop (nhds c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl2
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hdiff : (∫ ω, Y k ω ∂(μ k)) - c = ∫ ω, (Y k ω - c) ∂(μ k) := by
    rw [integral_sub (hY k).integrable_finite (integrable_const _), integral_const,
      probReal_univ, one_smul]
  rw [Real.norm_eq_abs, hdiff, Real.le_sqrt (abs_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _),
    sq_abs]
  have hvar := variance_nonneg (fun ω ↦ Y k ω - c) (μ k)
  rw [variance_eq_sub (X := fun ω ↦ Y k ω - c)
    (memLp_two_of_isBoundedMeasurable (μ k) ((hY k).sub (isBoundedMeasurable_const c)))] at hvar
  simp only [Pi.pow_apply] at hvar; linarith

/-- Convergence of the non-asymptotic $L^2$ recursion bound $\kappa_t^{(k)} \to 0$ along any
schedule where $\min_{s \le t} N_s^{(k)} \to \infty$ and $0 \le C_s^{(k)} \le \bar{C}_s$. -/
theorem tendsto_smcL2Bound_zero {E : ℕ → Type*} [∀ t, MeasurableSpace (E t)]
    {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
    (N : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℝ) (C_bar : ℕ → ℝ)
    (t : ℕ) (hN : ∀ s ≤ t, Tendsto (fun k ↦ N k s) atTop atTop)
    (hC : ∀ k, ∀ s ≤ t, 0 ≤ C k s ∧ C k s ≤ C_bar s) :
    Tendsto (fun k ↦ smcL2Bound η₀ M G (N k) (C k) t) atTop (nhds 0) := by
  induction t with
  | zero => simp_rw [smcL2Bound_zero]; exact tendsto_inv_sqrt_nat_succ_atTop (hN 0 le_rfl)
  | succ s ih =>
    simp_rw [smcL2Bound_succ]
    have hfirst : Tendsto (fun k ↦
        (1 + Real.sqrt (C k s)) / Real.sqrt ((N k (s + 1) + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      have hub := Tendsto.const_mul (1 + Real.sqrt (C_bar s))
        (tendsto_inv_sqrt_nat_succ_atTop (hN (s + 1) le_rfl))
      rw [mul_zero] at hub
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
        (fun _ ↦ by positivity) fun k ↦ ?_
      have hle := add_le_add_right (Real.sqrt_le_sqrt (hC k s (Nat.le_succ s)).2) 1
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)
    have hsecond : Tendsto (fun k ↦
        (4 * supNorm (G s) / measureEval (feynmanKacFlow η₀ M G s) (G s)) *
          smcL2Bound η₀ M G (N k) (C k) s) atTop (nhds 0) := by
      have hsub := Tendsto.const_mul
        (4 * supNorm (G s) / measureEval (feynmanKacFlow η₀ M G s) (G s))
        (ih (fun r hr ↦ hN r (hr.trans (Nat.le_succ s)))
          (fun k r hr ↦ hC k r (hr.trans (Nat.le_succ s))))
      rwa [mul_zero] at hsub
    simpa only [add_zero] using hfirst.add hsecond

section DivergingSchedule

variable {E : ℕ → Type*} [∀ t, MeasurableSpace (E t)]
variable {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}
variable (hreg : IsRegularFeynmanKac η₀ M G) (N : ℕ → ℕ → ℕ)
variable (R : ∀ k t, Kernel (StdSimplex ℝ≥0 (Fin (N k t + 1)))
  (Fin (N k (t + 1) + 1) → Fin (N k t + 1)))
variable (C : ℕ → ℕ → ℝ) (C_bar : ℕ → ℝ)
variable (hR : ∀ k t, IsConsistentResamplingKernel (R k t) (C k t))
variable (t : ℕ) (hN : ∀ s ≤ t, Tendsto (fun k ↦ N k s) atTop atTop)
variable (hC : ∀ k, ∀ s ≤ t, C k s ≤ C_bar s)

include hreg C C_bar hR hN hC

/-- $L^2$ convergence of the predictive empirical flow
$\eta_t^{N^{(k)}}(\varphi) \to \eta_t(\varphi)$ along diverging particle schedules. -/
theorem tendsto_l2_measureEval_smcPredictiveEmpirical {φ : E t → ℝ} (hφ : IsBoundedMeasurable φ) :
    Tendsto (fun k ↦ Real.sqrt (∫ x, (measureEval (smcPredictiveEmpirical x) φ -
        measureEval (feynmanKacFlow η₀ M G t) φ) ^ 2 ∂(smcMarginalLaw η₀ M G (N k) (R k) t)))
      atTop (nhds 0) := by
  have hκ0 := tendsto_smcL2Bound_zero (η₀ := η₀) (M := M) (G := G) N C C_bar t hN
    (fun k s hs ↦ ⟨(hR k s).2.1, hC k s hs⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using hκ0.mul_const (supNorm φ)) (fun _ ↦ Real.sqrt_nonneg _)
    (fun k ↦ l2_measureEval_smcPredictiveEmpirical_sub_feynmanKacFlow_le
      hreg (N k) (R k) (C k) (hR k) t hφ)

/-- Convergence in probability of the predictive empirical flow
$\eta_t^{N^{(k)}}(\varphi) \to \eta_t(\varphi)$ along diverging particle schedules. -/
theorem tendsto_inProbability_measureEval_smcPredictiveEmpirical
    {φ : E t → ℝ} (hφ : IsBoundedMeasurable φ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (smcMarginalLaw η₀ M G (N k) (R k) t).real
        {x | ε ≤ |measureEval (smcPredictiveEmpirical x) φ -
          measureEval (feynmanKacFlow η₀ M G t) φ|}) atTop (nhds 0) := by
  have := hreg.1; have := hreg.2.1; have : ∀ k s, IsMarkovKernel (R k s) := fun k s ↦ (hR k s).1
  exact tendsto_inProbability_of_tendsto_l2 (fun k ↦ smcMarginalLaw η₀ M G (N k) (R k) t)
    (fun k x ↦ measureEval (smcPredictiveEmpirical x) φ - measureEval (feynmanKacFlow η₀ M G t) φ)
    (fun k ↦ (isBoundedMeasurable_measureEval_smcPredictiveEmpirical (N k t) hφ).sub
      (isBoundedMeasurable_const _))
    (tendsto_l2_measureEval_smcPredictiveEmpirical hreg N R C C_bar hR t hN hC hφ) hε

/-- Convergence in expectation of the predictive empirical flow
$\mathbb{E}[\eta_t^{N^{(k)}}(\varphi)] \to \eta_t(\varphi)$ along diverging particle schedules. -/
theorem tendsto_mean_smcPredictiveEmpirical {φ : E t → ℝ} (hφ : IsBoundedMeasurable φ) :
    Tendsto (fun k ↦ ∫ x, measureEval (smcPredictiveEmpirical x) φ
        ∂(smcMarginalLaw η₀ M G (N k) (R k) t))
      atTop (nhds (measureEval (feynmanKacFlow η₀ M G t) φ)) := by
  have := hreg.1; have := hreg.2.1; have : ∀ k s, IsMarkovKernel (R k s) := fun k s ↦ (hR k s).1
  exact tendsto_mean_of_tendsto_l2 (fun k ↦ smcMarginalLaw η₀ M G (N k) (R k) t)
    (fun k x ↦ measureEval (smcPredictiveEmpirical x) φ)
    (fun k ↦ isBoundedMeasurable_measureEval_smcPredictiveEmpirical (N k t) hφ)
    (measureEval (feynmanKacFlow η₀ M G t) φ)
    (tendsto_l2_measureEval_smcPredictiveEmpirical hreg N R C C_bar hR t hN hC hφ)

/-- $L^2$ convergence of the updated empirical flow
$\widehat{\eta}_t^{N^{(k)}}(\varphi) \to \Psi_{G_t}(\eta_t)(\varphi)$ along diverging particle
schedules. -/
theorem tendsto_l2_measureEval_smcUpdatedEmpirical {φ : E t → ℝ} (hφ : IsBoundedMeasurable φ) :
    Tendsto (fun k ↦ Real.sqrt (∫ x, (measureEval (smcUpdatedEmpirical (G t) x) φ -
        measureEval (boltzmannGibbs (G t) (feynmanKacFlow η₀ M G t)) φ) ^ 2
      ∂(smcMarginalLaw η₀ M G (N k) (R k) t))) atTop (nhds 0) := by
  have hκ0 := tendsto_smcL2Bound_zero (η₀ := η₀) (M := M) (G := G) N C C_bar t hN
    (fun k s hs ↦ ⟨(hR k s).2.1, hC k s hs⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero, zero_mul] using (hκ0.const_mul _).mul_const (supNorm φ))
    (fun _ ↦ Real.sqrt_nonneg _)
    (fun k ↦ l2_measureEval_smcUpdatedEmpirical_sub_boltzmannGibbs_le
      hreg (N k) (R k) (C k) (hR k) t hφ)

/-- Convergence in probability of the updated empirical flow
$\widehat{\eta}_t^{N^{(k)}}(\varphi) \to \Psi_{G_t}(\eta_t)(\varphi)$ along diverging particle
schedules. -/
theorem tendsto_inProbability_measureEval_smcUpdatedEmpirical
    {φ : E t → ℝ} (hφ : IsBoundedMeasurable φ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (smcMarginalLaw η₀ M G (N k) (R k) t).real
        {x | ε ≤ |measureEval (smcUpdatedEmpirical (G t) x) φ -
          measureEval (boltzmannGibbs (G t) (feynmanKacFlow η₀ M G t)) φ|}) atTop (nhds 0) := by
  have := hreg.1; have := hreg.2.1; have : ∀ k s, IsMarkovKernel (R k s) := fun k s ↦ (hR k s).1
  exact tendsto_inProbability_of_tendsto_l2 (fun k ↦ smcMarginalLaw η₀ M G (N k) (R k) t)
    (fun k x ↦ measureEval (smcUpdatedEmpirical (G t) x) φ -
      measureEval (boltzmannGibbs (G t) (feynmanKacFlow η₀ M G t)) φ)
    (fun k ↦ isBoundedMeasurable_measureEval_smcUpdatedEmpirical_sub
      (hreg.2.2.1 t) (hreg.2.2.2 t) (N k t) hφ _)
    (tendsto_l2_measureEval_smcUpdatedEmpirical hreg N R C C_bar hR t hN hC hφ) hε

/-- Convergence in expectation of the updated empirical flow
$\mathbb{E}[\widehat{\eta}_t^{N^{(k)}}(\varphi)] \to \Psi_{G_t}(\eta_t)(\varphi)$ along diverging
particle schedules. -/
theorem tendsto_mean_smcUpdatedEmpirical {φ : E t → ℝ} (hφ : IsBoundedMeasurable φ) :
    Tendsto (fun k ↦ ∫ x, measureEval (smcUpdatedEmpirical (G t) x) φ
        ∂(smcMarginalLaw η₀ M G (N k) (R k) t))
      atTop (nhds (measureEval (boltzmannGibbs (G t) (feynmanKacFlow η₀ M G t)) φ)) := by
  have := hreg.1; have := hreg.2.1; have : ∀ k s, IsMarkovKernel (R k s) := fun k s ↦ (hR k s).1
  exact tendsto_mean_of_tendsto_l2 (fun k ↦ smcMarginalLaw η₀ M G (N k) (R k) t)
    (fun k x ↦ measureEval (smcUpdatedEmpirical (G t) x) φ)
    (fun k ↦ by
      simpa only [sub_zero] using isBoundedMeasurable_measureEval_smcUpdatedEmpirical_sub
        (hreg.2.2.1 t) (hreg.2.2.2 t) (N k t) hφ 0)
    (measureEval (boltzmannGibbs (G t) (feynmanKacFlow η₀ M G t)) φ)
    (tendsto_l2_measureEval_smcUpdatedEmpirical hreg N R C C_bar hR t hN hC hφ)

end DivergingSchedule
end AsymptoticConvergence

/-! ### Concrete Variable-Population Witness and Unbounded-Potential Counterexample -/
section Witnesses

/-- Concrete variable-population funnel SMC witness on `Bool` with strictly decreasing population
sizes $N_t^{(k)} = (k + 1)(10 - \min(t, 9)) - 1$ for $t \le 9$, potential $G_t(\mathrm{true}) = 2$
and $G_t(\mathrm{false}) = 1$, and multinomial resampling kernels, verifying regularity, strict
funnel monotonicity, and $L^2$ convergence. -/
private theorem exists_funnel_smc_witness :
    ∃ (η₀ : Measure Bool) (M : ∀ _ : ℕ, Kernel Bool Bool) (G : ∀ _ : ℕ, Bool → ℝ)
      (N : ℕ → ℕ → ℕ)
      (R : ∀ k t, Kernel (StdSimplex ℝ≥0 (Fin (N k t + 1)))
        (Fin (N k (t + 1) + 1) → Fin (N k t + 1))),
      IsRegularFeynmanKac η₀ M G ∧
      (∀ k t, N k t = (k + 1) * (10 - min t 9) - 1) ∧
      (∀ k, ∀ t < 9, N k (t + 1) < N k t) ∧
      (∀ t, Tendsto (fun k ↦ N k t) atTop atTop) ∧
      (∀ k t, IsConsistentResamplingKernel (R k t) 1) ∧
      (∀ t (φ : Bool → ℝ), Tendsto (fun k ↦ Real.sqrt (∫ x,
        (measureEval (smcPredictiveEmpirical x) φ -
          measureEval (feynmanKacFlow η₀ M G t) φ) ^ 2
        ∂(smcMarginalLaw η₀ M G (N k) (R k) t))) atTop (nhds 0)) := by
  let μ₀ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      one_div, ENNReal.inv_two_add_inv_two]⟩
  let M : ∀ _ : ℕ, Kernel Bool Bool := fun _ ↦ Kernel.const Bool μ₀
  let G : ∀ _ : ℕ, Bool → ℝ := fun _ b ↦ if b then 2 else 1
  let N : ℕ → ℕ → ℕ := fun k t ↦ (k + 1) * (10 - min t 9) - 1
  let R : ∀ k t, Kernel (StdSimplex ℝ≥0 (Fin (N k t + 1)))
      (Fin (N k (t + 1) + 1) → Fin (N k t + 1)) :=
    fun k t ↦ multinomialResampleKernel (N k t) (N k (t + 1))
  have hreg : IsRegularFeynmanKac μ₀ M G := by
    refine ⟨hμ₀, fun _ ↦ inferInstance, fun _ ↦ ⟨measurable_of_countable _, 2, fun b ↦ ?_⟩,
      fun _ b ↦ ?_⟩ <;> cases b <;> norm_num [G]
  have hfunnel : ∀ k, ∀ t < 9, N k (t + 1) < N k t := by
    intro k t ht; dsimp only [N]
    rw [Nat.min_eq_left (by omega : t + 1 ≤ 9), Nat.min_eq_left (by omega : t ≤ 9)]
    have hmul : (k + 1) * (10 - (t + 1)) < (k + 1) * (10 - t) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega : 0 < k + 1)
    have hge1 : 1 ≤ (k + 1) * (10 - (t + 1)) := Nat.mul_pos (by omega : 0 < k + 1) (by omega)
    omega
  have hdiv : ∀ t, Tendsto (fun k ↦ N k t) atTop atTop := fun t ↦ by
    refine tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun k hk ↦ ?_⟩
    dsimp only [N]
    have hmul : (k + 1) * 1 ≤ (k + 1) * (10 - min t 9) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hR_cons : ∀ k t, IsConsistentResamplingKernel (R k t) 1 :=
    fun k t ↦ isConsistentResamplingKernel_multinomial (N k t) (N k (t + 1))
  refine ⟨μ₀, M, G, N, R, hreg, fun _ _ ↦ rfl, hfunnel, hdiv, hR_cons, fun t φ ↦
    tendsto_l2_measureEval_smcPredictiveEmpirical (E := fun _ : ℕ ↦ Bool)
      hreg N R (fun _ _ ↦ 1) (fun _ ↦ 1) hR_cons t (fun s _ ↦ hdiv s) (fun _ _ _ ↦ le_rfl)
      ⟨measurable_of_countable φ, supNorm φ,
        fun b ↦ abs_le_supNorm (Set.finite_range _).bddAbove b⟩⟩

/-- Concrete failure of Feynman–Kac regularity and potential integrability on `ℝ` when an
unbounded potential $G_1(x) = \exp(x^2)$ is paired with the standard Gaussian distribution
$\eta_0 = \mathcal{N}(0, 1)$, even though $G_t > 0$ everywhere and $G_0 \equiv 1$,
$G_2(x) = \exp(-x^2)$ are bounded measurable. -/
theorem unbounded_potential_not_integrable_counterexample :
    ∃ (η₀ : Measure ℝ) (M : ∀ _ : ℕ, Kernel ℝ ℝ) (G : ℕ → ℝ → ℝ),
      IsProbabilityMeasure η₀ ∧
      (∀ t, IsMarkovKernel (M t)) ∧
      (∀ t x, 0 < G t x) ∧
      IsBoundedMeasurable (G 0) ∧
      IsBoundedMeasurable (G 2) ∧
      feynmanKacFlow η₀ M G 1 = stdGaussian ℝ ∧
      ¬ Integrable (G 1) (feynmanKacFlow η₀ M G 1) ∧
      ¬ IsRegularFeynmanKac η₀ M G := by
  let η₀ : Measure ℝ := stdGaussian ℝ
  let M : ∀ _ : ℕ, Kernel ℝ ℝ := fun _ ↦ Kernel.const ℝ (stdGaussian ℝ)
  let G : ℕ → ℝ → ℝ
    | 0 => fun _ ↦ 1
    | 1 => fun x ↦ Real.exp (x ^ 2)
    | _ + 2 => fun x ↦ Real.exp (-x ^ 2)
  have hflow1 : feynmanKacFlow η₀ M G 1 = stdGaussian ℝ := by
    rw [feynmanKacFlow_succ, feynmanKacFlow_zero, feynmanKacStep_def,
      show G 0 = fun _ ↦ (1 : ℝ) from rfl, boltzmannGibbs_const zero_lt_one]
    ext s hs; rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp only [M, Kernel.const_apply]; rw [lintegral_const, measure_univ, mul_one]
  have hnot_int : ¬ Integrable (fun x : ℝ ↦ Real.exp (x ^ 2)) (stdGaussian ℝ) := by
    intro hint
    have hfin := hint.hasFiniteIntegral
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm ℝ, hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun x ↦ (Real.exp_pos (x ^ 2)).le),
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)] at hfin
    let c : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
    have hlb : ∀ x : ℝ, ENNReal.ofReal c ≤
        ENNReal.ofReal (c * Real.exp (-‖x‖ ^ 2 / 2)) *
          ENNReal.ofReal (Real.exp (x ^ 2)) := fun x ↦ by
      rw [← ENNReal.ofReal_mul (mul_nonneg hc_pos.le (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs, sq_abs, mul_assoc, ← Real.exp_add]
      nlinarith [Real.one_le_exp (by nlinarith [sq_nonneg x] : 0 ≤ -x ^ 2 / 2 + x ^ 2)]
    have htop : (∫⁻ _ : ℝ, ENNReal.ofReal c ∂volume) = ⊤ := by
      rw [lintegral_const, Real.volume_univ, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
    exact not_lt_of_ge (htop ▸ lintegral_mono (μ := volume) hlb) hfin
  refine ⟨η₀, M, G, inferInstance, fun _ ↦ inferInstance, fun t x ↦ ?_,
    isBoundedMeasurable_const 1,
    ⟨by dsimp only [G]; fun_prop, 1, fun x ↦ by
      dsimp only [G]; rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])⟩,
    hflow1, hflow1 ▸ hnot_int, fun hreg ↦ ?_⟩
  · rcases t with _ | _ | t <;> [norm_num [G]; exact Real.exp_pos _; exact Real.exp_pos _]
  · have : IsProbabilityMeasure (feynmanKacFlow η₀ M G 1) := hflow1 ▸ inferInstance
    exact hnot_int (hflow1 ▸ (hreg.2.2.1 1).integrable_finite)
end Witnesses
end PaperLib.ProbabilityTheory
