/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Filtering.FeynmanKacSemigroup
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Multilevel Feynman–Kac Interacting Particle Systems and Exact Unbiasedness

Universe-polymorphic discrete-time Feynman–Kac interacting particle systems with variable
population sizes $(N_p)_{p \in \mathbb{N}}$, selection-mutation transition kernels with fallback
under empirical extinction, empirical particle flows, backward potential operators, empirical
product-measure $L^2$ orthogonality, and exact martingale unbiasedness for nonnegative bounded
potentials under standard Lean axioms.

## Main declarations

* Selection-mutation kernels:
  `ProbabilityTheory.measureEval_empiricalFiniteMeasure`,
  `ProbabilityTheory.boltzmannGibbs_empiricalFiniteMeasure_of_pos`,
  `ProbabilityTheory.feynmanKacParticleStepOne`,
  `ProbabilityTheory.feynmanKacParticleStepKernel`.
* Multilevel trajectory space & law: `ProbabilityTheory.FeynmanKacParticleTraj`,
  `ProbabilityTheory.feynmanKacParticleZeroEquiv`,
  `ProbabilityTheory.feynmanKacParticleSnocEquiv`,
  `ProbabilityTheory.feynmanKacParticlePrefix`, `ProbabilityTheory.feynmanKacParticleMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_feynmanKacParticleMeasure`,
  `ProbabilityTheory.measurePreserving_feynmanKacParticlePrefix`,
  `ProbabilityTheory.integral_feynmanKacParticleMeasure_succ`.
* Empirical estimators & backward potential operator:
  `ProbabilityTheory.feynmanKacParticleEmpMeasure`, `ProbabilityTheory.feynmanKacParticleUnnorm`,
  `ProbabilityTheory.isBoundedMeasurable_feynmanKacParticleUnnorm`,
  `ProbabilityTheory.feynmanKacBackwardPotentialOp`,
  `ProbabilityTheory.measureEval_feynmanKacBackwardPotentialOp_zero`,
  `ProbabilityTheory.measureEval_unnormFlow_feynmanKacBackwardPotentialOp`.
* Empirical product $L^2$ bound & exact unbiasedness:
  `ProbabilityTheory.integral_empiricalFiniteMeasure_pi`,
  `ProbabilityTheory.integral_sq_empiricalFiniteMeasure_sub_pi_le`,
  `ProbabilityTheory.integral_feynmanKacParticleUnnorm_eq`.

## References

* Rubén Aylwin, José Pinto, *A Multilevel Interacting Particle System Method for the estimation
  of Failure Probabilities*, arXiv:2608.27275 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory BigOperators

universe u

namespace ProbabilityTheory

/-! ### 1. Independent $n$-fold product kernel -/

section IidKernel
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The $n$-fold independent product kernel $\kappa^{\otimes n}$ from $\alpha$ to $\beta^n$. -/
private noncomputable def iidProductKernel (κ : Kernel α β) : (n : ℕ) → Kernel α (Fin n → β)
  | 0 => Kernel.const α (Measure.pi fun _ : Fin 0 ↦ (0 : Measure β))
  | n + 1 =>
    (κ ×ₖ iidProductKernel κ n).map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ β) 0).symm

private lemma iidProductKernel_zero (κ : Kernel α β) :
    iidProductKernel κ 0 = Kernel.const α (Measure.pi fun _ : Fin 0 ↦ (0 : Measure β)) := (rfl)

private lemma iidProductKernel_succ (κ : Kernel α β) (n : ℕ) :
    iidProductKernel κ (n + 1) = (κ ×ₖ iidProductKernel κ n).map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ β) 0).symm := (rfl)

/-- When $\kappa$ is a Markov kernel, $\kappa^{\otimes n}$ is a Markov kernel for all $n$. -/
private lemma isMarkovKernel_iidProductKernel (κ : Kernel α β) [IsMarkovKernel κ] (n : ℕ) :
    IsMarkovKernel (iidProductKernel κ n) := by
  induction n with
  | zero => rw [iidProductKernel_zero, Measure.pi_of_empty]; infer_instance
  | succ n ih =>
    rw [iidProductKernel_succ]
    exact Kernel.IsMarkovKernel.map _ (MeasurableEquiv.measurable _)

/-- Evaluation of $\kappa^{\otimes n}$ as the $n$-fold product measure $(\kappa a)^{\otimes n}$. -/
private theorem iidProductKernel_apply (κ : Kernel α β) [IsMarkovKernel κ] (n : ℕ) (a : α) :
    iidProductKernel κ n a = Measure.pi (fun _ : Fin n ↦ κ a) := by
  induction n with
  | zero =>
    rw [iidProductKernel_zero, Kernel.const_apply]
    exact congrArg Measure.pi (funext fun i ↦ i.elim0)
  | succ n ih =>
    have := isMarkovKernel_iidProductKernel κ n
    rw [iidProductKernel_succ, Kernel.map_apply _ (MeasurableEquiv.measurable _),
      Kernel.prod_apply, ih]
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ κ a) 0).symm.map_eq

end IidKernel

/-! ### 2. Selection-mutation particle transition kernels -/

section ParticleStepKernel
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private lemma finset_sum_measure_apply {Z ι : Type*} [MeasurableSpace Z] (s : Finset ι)
    (μ : ι → Measure Z) (A : Set Z) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma kernel_comp_finset_sum_dirac (M : Kernel X Y) {n : ℕ} (w : Fin n → ℝ≥0∞)
    (x : Fin n → X) :
    M ∘ₘ ∑ i : Fin n, w i • Measure.dirac (x i) = ∑ i : Fin n, w i • M (x i) := by
  have hdir : ∀ y : X, M ∘ₘ Measure.dirac y = M y := fun y ↦ by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_dirac' y (M.measurable_coe hs)]
  have hsum : ∀ s : Finset (Fin n),
      M ∘ₘ ∑ i ∈ s, w i • Measure.dirac (x i) = ∑ i ∈ s, w i • M (x i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Measure.comp_add, Measure.comp_smul, hdir, ih, Finset.sum_insert ha]
  exact hsum Finset.univ

/-- Integration of a measurable real function against an empirical finite measure. -/
theorem measureEval_empiricalFiniteMeasure {G : X → ℝ} (hG : Measurable G) {n : ℕ}
    (x : Fin n → X) :
    measureEval (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) G =
      (n : ℝ)⁻¹ * ∑ j : Fin n, G (x j) := by
  by_cases hn0 : n = 0
  · subst hn0; simp [TauCeti.Probability.empiricalFiniteMeasure_of_isEmpty]
  · rw [measureEval_apply,
      TauCeti.Probability.integral_empiricalFiniteMeasure hG.stronglyMeasurable]
    simp [smul_eq_mul]

private lemma pos_of_measureEval_emp_pos {G : X → ℝ} (hG : Measurable G) {n : ℕ} {x : Fin n → X}
    (hpos : 0 < measureEval (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) G) :
    0 < n ∧ 0 < ∑ j : Fin n, G (x j) := by
  have hn : 0 < n := by
    by_contra h0; obtain rfl := Nat.eq_zero_of_not_pos h0
    rw [TauCeti.Probability.empiricalFiniteMeasure_of_isEmpty] at hpos; simp at hpos
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h := mul_pos hnR (measureEval_empiricalFiniteMeasure hG x ▸ hpos)
  rw [← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul] at h
  exact ⟨hn, h⟩

/-- Boltzmann–Gibbs transform of an empirical measure with strictly positive potential mean. -/
theorem boltzmannGibbs_empiricalFiniteMeasure_of_pos {G : X → ℝ} (hG : Measurable G) {n : ℕ}
    {x : Fin n → X}
    (hpos : 0 < measureEval (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) G) :
    boltzmannGibbs G (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) =
      ∑ i : Fin n, ENNReal.ofReal (G (x i) / ∑ j : Fin n, G (x j)) • Measure.dirac (x i) := by
  obtain ⟨hn, hS⟩ := pos_of_measureEval_emp_pos hG hpos
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have heval := measureEval_empiricalFiniteMeasure hG x
  ext s hs
  rw [boltzmannGibbs_of_pos hpos, smul_apply, smul_eq_mul, withDensity_apply _ hs,
    ← lintegral_indicator hs,
    TauCeti.Probability.lintegral_empiricalFiniteMeasure (hG.ennreal_ofReal.indicator hs),
    finset_sum_measure_apply]
  simp only [Fintype.card_fin, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, ← mul_assoc,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxi : x i ∈ s
  · simp only [hxi, indicator_of_mem, Pi.one_apply, mul_one]
    by_cases hGi : 0 < G (x i)
    · have hc : ((n : ℝ≥0∞))⁻¹ = ENNReal.ofReal (n : ℝ)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos hnR, ENNReal.ofReal_natCast]
      have hp' : 0 < (n : ℝ)⁻¹ * ∑ j : Fin n, G (x j) := heval ▸ hpos
      rw [heval, ← ENNReal.ofReal_inv_of_pos hp', hc,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hp'.le),
        ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hp'.le) (inv_nonneg.mpr hnR.le))]
      congr 1; field_simp [hnR.ne', hS.ne']
    · have hGi' : G (x i) ≤ 0 := not_lt.mp hGi
      rw [ENNReal.ofReal_eq_zero.mpr hGi', mul_zero,
        ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hGi' hS.le)]
  · simp [hxi]

private lemma feynmanKacStep_empiricalFiniteMeasure_of_pos (M : Kernel X Y) {G : X → ℝ}
    (hG : Measurable G) {n : ℕ} {x : Fin n → X}
    (hpos : 0 < measureEval (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) G) :
    feynmanKacStep M G (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) =
      ∑ i : Fin n, ENNReal.ofReal (G (x i) / ∑ j : Fin n, G (x j)) • M (x i) := by
  rw [feynmanKacStep_def, boltzmannGibbs_empiricalFiniteMeasure_of_pos hG hpos,
    kernel_comp_finset_sum_dirac]

private noncomputable def feynmanKacParticleStepOneAux (M : Kernel X Y) {G : X → ℝ}
    (hG : Measurable G) (μFallback : Measure Y) (n : ℕ) : Kernel (Fin n → X) Y where
  toFun x :=
    if 0 < measureEval (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) G then
      feynmanKacStep M G (TauCeti.Probability.empiricalFiniteMeasure x : Measure X)
    else μFallback
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    have hmEval : Measurable fun x : Fin n → X ↦
        measureEval (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) G := by
      simp_rw [measureEval_empiricalFiniteMeasure hG]
      exact measurable_const.mul
        (Finset.measurable_sum _ fun j _ ↦ hG.comp (measurable_pi_apply j))
    have hSumMeas : Measurable fun x : Fin n → X ↦
        ∑ i : Fin n, ENNReal.ofReal (G (x i) / ∑ j : Fin n, G (x j)) * M (x i) s :=
      Finset.measurable_sum _ fun i _ ↦ (((hG.comp (measurable_pi_apply i)).div
        (Finset.measurable_sum _ fun j _ ↦
          hG.comp (measurable_pi_apply j))).ennreal_ofReal).mul
        ((M.measurable_coe hs).comp (measurable_pi_apply i))
    have hcongr : (fun x : Fin n → X ↦
        (if 0 < measureEval (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) G then
          feynmanKacStep M G (TauCeti.Probability.empiricalFiniteMeasure x : Measure X)
        else μFallback) s) = fun x ↦
          if 0 < measureEval (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) G then
            ∑ i : Fin n, ENNReal.ofReal (G (x i) / ∑ j : Fin n, G (x j)) * M (x i) s
          else μFallback s := by
      ext x; split_ifs with hp
      · rw [feynmanKacStep_empiricalFiniteMeasure_of_pos M hG hp, finset_sum_measure_apply]
        simp [smul_eq_mul]
      · rfl
    rw [hcongr]
    exact Measurable.ite (measurableSet_lt measurable_const hmEval) hSumMeas measurable_const

/-- One-particle Feynman–Kac selection-mutation transition kernel with fallback $\mu_{\mathrm{fb}}$
when the empirical potential mean is nonpositive (or if $G$ is not measurable). -/
noncomputable def feynmanKacParticleStepOne (M : Kernel X Y) (G : X → ℝ) (μFallback : Measure Y)
    (n : ℕ) : Kernel (Fin n → X) Y := by
  classical
  exact if hG : Measurable G then feynmanKacParticleStepOneAux M hG μFallback n
    else Kernel.const (Fin n → X) μFallback

/-- Pointwise evaluation of `feynmanKacParticleStepOne` for measurable $G$. -/
theorem feynmanKacParticleStepOne_apply (M : Kernel X Y) {G : X → ℝ} (hG : Measurable G)
    (μFallback : Measure Y) (n : ℕ) (x : Fin n → X) :
    feynmanKacParticleStepOne M G μFallback n x =
      if 0 < measureEval (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) G then
        feynmanKacStep M G (TauCeti.Probability.empiricalFiniteMeasure x : Measure X)
      else μFallback := by
  classical
  simp only [feynmanKacParticleStepOne, hG, ↓reduceDIte]; rfl

/-- Evaluation of `feynmanKacParticleStepOne` when the empirical potential mean is positive. -/
theorem feynmanKacParticleStepOne_of_pos (M : Kernel X Y) {G : X → ℝ} (hG : Measurable G)
    (μFallback : Measure Y) {n : ℕ} {x : Fin n → X}
    (hpos : 0 < measureEval (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) G) :
    feynmanKacParticleStepOne M G μFallback n x =
      feynmanKacStep M G (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) := by
  rw [feynmanKacParticleStepOne_apply M hG, ite_eq_left_iff.mpr fun h ↦ absurd hpos h]

/-- Mixture representation of `feynmanKacParticleStepOne` when the empirical potential mean is
positive. -/
theorem feynmanKacParticleStepOne_eq_sum_of_pos (M : Kernel X Y) {G : X → ℝ} (hG : Measurable G)
    (μFallback : Measure Y) {n : ℕ} {x : Fin n → X}
    (hpos : 0 < measureEval (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) G) :
    feynmanKacParticleStepOne M G μFallback n x =
      ∑ i : Fin n, ENNReal.ofReal (G (x i) / ∑ j : Fin n, G (x j)) • M (x i) := by
  rw [feynmanKacParticleStepOne_of_pos M hG μFallback hpos,
    feynmanKacStep_empiricalFiniteMeasure_of_pos M hG hpos]

/-- Extinction fallback of `feynmanKacParticleStepOne` when the empirical potential mean is
nonpositive. -/
theorem feynmanKacParticleStepOne_of_nonpos (M : Kernel X Y) (G : X → ℝ) (μFallback : Measure Y)
    {n : ℕ} {x : Fin n → X}
    (hnp : measureEval (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) G ≤ 0) :
    feynmanKacParticleStepOne M G μFallback n x = μFallback := by
  classical
  by_cases hG : Measurable G
  · rw [feynmanKacParticleStepOne_apply M hG, ite_eq_right_iff.mpr fun h ↦ absurd h hnp.not_gt]
  · simp [feynmanKacParticleStepOne, hG]

/-- Fallback of `feynmanKacParticleStepOne` when $G$ is not measurable. -/
theorem feynmanKacParticleStepOne_of_not_measurable (M : Kernel X Y) {G : X → ℝ}
    (hG : ¬ Measurable G) (μFallback : Measure Y) (n : ℕ) :
    feynmanKacParticleStepOne M G μFallback n = Kernel.const (Fin n → X) μFallback := by
  classical
  simp [feynmanKacParticleStepOne, hG]

/-- Under a Markov kernel $M$, a nonnegative measurable potential $G$, and a fallback probability
measure $\mu_{\mathrm{fb}}$, `feynmanKacParticleStepOne` is a Markov kernel. -/
theorem isMarkovKernel_feynmanKacParticleStepOne (M : Kernel X Y) [IsMarkovKernel M] {G : X → ℝ}
    (hG : Measurable G) (hG_nonneg : ∀ x, 0 ≤ G x) (μFallback : Measure Y)
    [IsProbabilityMeasure μFallback] (n : ℕ) :
    IsMarkovKernel (feynmanKacParticleStepOne M G μFallback n) := ⟨fun x ↦ by
  by_cases hpos : 0 < measureEval (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) G
  · refine ⟨?_⟩
    obtain ⟨_, hS⟩ := pos_of_measureEval_emp_pos hG hpos
    rw [feynmanKacParticleStepOne_eq_sum_of_pos M hG μFallback hpos, finset_sum_measure_apply]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (hG_nonneg (x i)) hS.le,
      ← Finset.sum_div, div_self hS.ne', ENNReal.ofReal_one]
  · rw [feynmanKacParticleStepOne_of_nonpos M G μFallback (not_lt.mp hpos)]; infer_instance⟩

/-- The $m$-particle Feynman–Kac selection-mutation transition kernel from $X^n$ to $Y^m$. -/
noncomputable def feynmanKacParticleStepKernel (M : Kernel X Y) (G : X → ℝ) (μFallback : Measure Y)
    (n m : ℕ) : Kernel (Fin n → X) (Fin m → Y) :=
  iidProductKernel (feynmanKacParticleStepOne M G μFallback n) m

private lemma feynmanKacParticleStepKernel_def (M : Kernel X Y) (G : X → ℝ) (μFallback : Measure Y)
    (n m : ℕ) : feynmanKacParticleStepKernel M G μFallback n m =
      iidProductKernel (feynmanKacParticleStepOne M G μFallback n) m := (rfl)

/-- Markov property of the $m$-particle transition kernel `feynmanKacParticleStepKernel`. -/
theorem isMarkovKernel_feynmanKacParticleStepKernel (M : Kernel X Y) [IsMarkovKernel M] {G : X → ℝ}
    (hG : Measurable G) (hG_nonneg : ∀ x, 0 ≤ G x) (μFallback : Measure Y)
    [IsProbabilityMeasure μFallback] (n m : ℕ) :
    IsMarkovKernel (feynmanKacParticleStepKernel M G μFallback n m) := by
  have := isMarkovKernel_feynmanKacParticleStepOne M hG hG_nonneg μFallback n
  rw [feynmanKacParticleStepKernel_def]; exact isMarkovKernel_iidProductKernel _ m

/-- Product-measure evaluation of `feynmanKacParticleStepKernel`. -/
theorem feynmanKacParticleStepKernel_apply (M : Kernel X Y) [IsMarkovKernel M] {G : X → ℝ}
    (hG : Measurable G) (hG_nonneg : ∀ x, 0 ≤ G x) (μFallback : Measure Y)
    [IsProbabilityMeasure μFallback] (n m : ℕ) (x : Fin n → X) :
    feynmanKacParticleStepKernel M G μFallback n m x =
      Measure.pi (fun _ : Fin m ↦ feynmanKacParticleStepOne M G μFallback n x) := by
  have := isMarkovKernel_feynmanKacParticleStepOne M hG hG_nonneg μFallback n
  rw [feynmanKacParticleStepKernel_def]; exact iidProductKernel_apply _ m x

end ParticleStepKernel

/-! ### 3. Variable-sample-size particle trajectory space, law, and empirical estimators -/

/-- Multilevel particle trajectory space $\Omega_{N, L} = \prod_{p=0}^L E_p^{N_p}$ up to horizon
$L$. -/
abbrev FeynmanKacParticleTraj (E : ℕ → Type u) (N : ℕ → ℕ) (L : ℕ) : Type u :=
  ∀ p : Fin (L + 1), Fin (N p.val) → E p.val

/-- Prefix coordinate restriction $\pi_{K, L} : \Omega_{N, L} \to \Omega_{N, K}$ for $K \le L$. -/
noncomputable def feynmanKacParticlePrefix {E : ℕ → Type u} {N : ℕ → ℕ} {K L : ℕ} (hKL : K ≤ L)
    (ω : FeynmanKacParticleTraj E N L) : FeynmanKacParticleTraj E N K :=
  fun p ↦ ω ⟨p.val, Nat.lt_succ_of_le ((Nat.le_of_lt_succ p.isLt).trans hKL)⟩

lemma feynmanKacParticlePrefix_def {E : ℕ → Type u} {N : ℕ → ℕ} {K L : ℕ} (hKL : K ≤ L) :
    feynmanKacParticlePrefix (E := E) (N := N) hKL =
      fun ω p ↦ ω ⟨p.val, Nat.lt_succ_of_le ((Nat.le_of_lt_succ p.isLt).trans hKL)⟩ := (rfl)

@[simp, grind =] lemma feynmanKacParticlePrefix_apply {E : ℕ → Type u} {N : ℕ → ℕ} {K L : ℕ}
    (hKL : K ≤ L) (ω : FeynmanKacParticleTraj E N L) (p : Fin (K + 1)) :
    feynmanKacParticlePrefix hKL ω p =
      ω ⟨p.val, Nat.lt_succ_of_le ((Nat.le_of_lt_succ p.isLt).trans hKL)⟩ := (rfl)

@[simp, grind =] lemma feynmanKacParticlePrefix_rfl {E : ℕ → Type u} {N : ℕ → ℕ} {L : ℕ}
    (ω : FeynmanKacParticleTraj E N L) : feynmanKacParticlePrefix le_rfl ω = ω := (rfl)

section TrajectorySpace
variable {E : ℕ → Type u} [∀ t, MeasurableSpace (E t)]

/-- Canonical measurable equivalence between $E_0^{N_0}$ and $\Omega_{N, 0}$. -/
noncomputable def feynmanKacParticleZeroEquiv (E : ℕ → Type u) [∀ t, MeasurableSpace (E t)]
    (N : ℕ → ℕ) : (Fin (N 0) → E 0) ≃ᵐ FeynmanKacParticleTraj E N 0 :=
  (MeasurableEquiv.piUnique (fun p : Fin 1 ↦ Fin (N p.val) → E p.val)).symm

@[simp, grind =] lemma feynmanKacParticleZeroEquiv_apply {N : ℕ → ℕ} (x : Fin (N 0) → E 0)
    (p : Fin 1) : feynmanKacParticleZeroEquiv E N x p = Subsingleton.elim (0 : Fin 1) p ▸ x := by
  fin_cases p; rfl

@[simp, grind =] lemma feynmanKacParticleZeroEquiv_symm_apply {N : ℕ → ℕ}
    (ω : FeynmanKacParticleTraj E N 0) :
    (feynmanKacParticleZeroEquiv E N).symm ω = ω 0 := by
  rw [MeasurableEquiv.symm_apply_eq]
  ext p i
  fin_cases p
  simp

/-- Canonical measurable `Fin.snoc` equivalence
$\Omega_{N, L} \times E_{L+1}^{N_{L+1}} \simeq_{\mathrm{m}} \Omega_{N, L+1}$. -/
noncomputable def feynmanKacParticleSnocEquiv (E : ℕ → Type u) [∀ t, MeasurableSpace (E t)]
    (N : ℕ → ℕ) (L : ℕ) :
    (FeynmanKacParticleTraj E N L × (Fin (N (L + 1)) → E (L + 1))) ≃ᵐ
      FeynmanKacParticleTraj E N (L + 1) where
  toEquiv := (Equiv.prodComm _ _).trans
    (Fin.snocEquiv (fun p : Fin (L + 2) ↦ Fin (N p.val) → E p.val))
  measurable_toFun := measurable_pi_iff.mpr fun p ↦ p.lastCases
    (by simpa [Fin.snocEquiv] using measurable_snd)
    (fun i ↦ by
      have hm : Measurable ((fun f : FeynmanKacParticleTraj E N L ↦ f i) ∘
          (Prod.fst : FeynmanKacParticleTraj E N L × (Fin (N (L + 1)) → E (L + 1)) → _)) :=
        (measurable_pi_apply i).comp measurable_fst
      simpa [Fin.snocEquiv, Function.comp_def] using hm)
  measurable_invFun := Measurable.prodMk
    (measurable_pi_iff.mpr fun p : Fin (L + 1) ↦ measurable_pi_apply p.castSucc)
    (measurable_pi_apply (Fin.last (L + 1)))

@[simp, grind =] lemma feynmanKacParticleSnocEquiv_apply_castSucc {N : ℕ → ℕ} {L : ℕ}
    (q : FeynmanKacParticleTraj E N L × (Fin (N (L + 1)) → E (L + 1))) (p : Fin (L + 1)) :
    feynmanKacParticleSnocEquiv E N L q p.castSucc = q.1 p := by
  simp [feynmanKacParticleSnocEquiv, Fin.snocEquiv]

@[simp, grind =] lemma feynmanKacParticleSnocEquiv_apply_last {N : ℕ → ℕ} {L : ℕ}
    (q : FeynmanKacParticleTraj E N L × (Fin (N (L + 1)) → E (L + 1))) :
    feynmanKacParticleSnocEquiv E N L q (Fin.last (L + 1)) = q.2 := by
  simp [feynmanKacParticleSnocEquiv, Fin.snocEquiv]

@[simp, grind =] lemma feynmanKacParticleSnocEquiv_symm_apply {N : ℕ → ℕ} {L : ℕ}
    (ω : FeynmanKacParticleTraj E N (L + 1)) :
    (feynmanKacParticleSnocEquiv E N L).symm ω =
      (feynmanKacParticlePrefix (Nat.le_succ L) ω, ω (Fin.last (L + 1))) := by
  rw [MeasurableEquiv.symm_apply_eq]
  funext p
  refine Fin.lastCases ?_ ?_ p
  · simp
  · intro q
    simp [feynmanKacParticleSnocEquiv_apply_castSucc]; rfl

@[simp, grind =] lemma feynmanKacParticlePrefix_snocEquiv {N : ℕ → ℕ} {L : ℕ}
    (q : FeynmanKacParticleTraj E N L × (Fin (N (L + 1)) → E (L + 1))) :
    feynmanKacParticlePrefix (Nat.le_succ L) (feynmanKacParticleSnocEquiv E N L q) = q.1 := by
  ext p i; exact congrFun (feynmanKacParticleSnocEquiv_apply_castSucc q p) i

private lemma measurable_feynmanKacParticlePrefix {N : ℕ → ℕ} {K L : ℕ} (hKL : K ≤ L) :
    Measurable (feynmanKacParticlePrefix (E := E) (N := N) hKL) :=
  measurable_pi_iff.mpr fun p : Fin (K + 1) ↦
    measurable_pi_apply (⟨p.val, Nat.lt_succ_of_le ((Nat.le_of_lt_succ p.isLt).trans hKL)⟩ : Fin
        (L + 1))

/-- Law $\mathbb{P}_{N, L}$ of the variable-sample-size Feynman–Kac particle system up to horizon
$L$, using fallback measure $\eta_0 M_{0, t+1}$ on particle extinction. -/
noncomputable def feynmanKacParticleMeasure (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ) (N : ℕ → ℕ) :
    ∀ L : ℕ, Measure (FeynmanKacParticleTraj E N L)
  | 0 => (Measure.pi fun _ : Fin (N 0) ↦ η₀).map (feynmanKacParticleZeroEquiv E N)
  | L + 1 =>
    (((Kernel.id ×ₖ
        (feynmanKacParticleStepKernel (M L) (G L)
          (feynmanKacCompKernel M 0 (L + 1) ∘ₘ η₀) (N L) (N (L + 1))).comap
          (fun ω : FeynmanKacParticleTraj E N L ↦ ω (Fin.last L))
          (measurable_pi_apply (Fin.last L))) ∘ₘ
      feynmanKacParticleMeasure η₀ M G N L)).map (feynmanKacParticleSnocEquiv E N L)

@[simp, grind =] lemma feynmanKacParticleMeasure_zero (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ) (N : ℕ → ℕ) :
    feynmanKacParticleMeasure η₀ M G N 0 =
      (Measure.pi fun _ : Fin (N 0) ↦ η₀).map (feynmanKacParticleZeroEquiv E N) := (rfl)

@[simp, grind =] lemma feynmanKacParticleMeasure_succ (η₀ : Measure (E 0))
    (M : ∀ t, Kernel (E t) (E (t + 1))) (G : ∀ t, E t → ℝ) (N : ℕ → ℕ) (L : ℕ) :
    feynmanKacParticleMeasure η₀ M G N (L + 1) =
      (((Kernel.id ×ₖ
          (feynmanKacParticleStepKernel (M L) (G L)
            (feynmanKacCompKernel M 0 (L + 1) ∘ₘ η₀) (N L) (N (L + 1))).comap
            (fun ω : FeynmanKacParticleTraj E N L ↦ ω (Fin.last L))
            (measurable_pi_apply (Fin.last L))) ∘ₘ
        feynmanKacParticleMeasure η₀ M G N L)).map (feynmanKacParticleSnocEquiv E N L) := (rfl)

section ParticleMeasureProps
variable {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ} {N : ℕ → ℕ}

private lemma isProbabilityMeasure_fallback [IsProbabilityMeasure η₀]
    (hM : ∀ t, IsMarkovKernel (M t)) (t : ℕ) :
    IsProbabilityMeasure (feynmanKacCompKernel M 0 t ∘ₘ η₀) := by
  have := isMarkovKernel_feynmanKacCompKernel hM (Nat.zero_le t); infer_instance

private lemma isMarkovKernel_trajStep [IsProbabilityMeasure η₀] (hM : ∀ t, IsMarkovKernel (M t))
    (hG_meas : ∀ t, Measurable (G t)) (hG_nonneg : ∀ t x, 0 ≤ G t x) (L : ℕ) :
    IsMarkovKernel ((feynmanKacParticleStepKernel (M L) (G L)
      (feynmanKacCompKernel M 0 (L + 1) ∘ₘ η₀) (N L) (N (L + 1))).comap
      (fun ω : FeynmanKacParticleTraj E N L ↦ ω (Fin.last L))
      (measurable_pi_apply (Fin.last L))) := by
  have := hM L; have := isProbabilityMeasure_fallback (η₀ := η₀) hM (L + 1)
  have := isMarkovKernel_feynmanKacParticleStepKernel (M L) (hG_meas L) (hG_nonneg L)
    (feynmanKacCompKernel M 0 (L + 1) ∘ₘ η₀) (N L) (N (L + 1))
  infer_instance

/-- Under a probability initial law, Markov transitions, and nonnegative measurable potentials,
`feynmanKacParticleMeasure` is a probability measure at every horizon $L$. -/
theorem isProbabilityMeasure_feynmanKacParticleMeasure [IsProbabilityMeasure η₀]
    (hM : ∀ t, IsMarkovKernel (M t)) (hG_meas : ∀ t, Measurable (G t))
    (hG_nonneg : ∀ t x, 0 ≤ G t x) (L : ℕ) :
    IsProbabilityMeasure (feynmanKacParticleMeasure η₀ M G N L) := by
  induction L with
  | zero =>
    rw [feynmanKacParticleMeasure_zero]
    exact (Measure.isProbabilityMeasure_map_iff (MeasurableEquiv.measurable _).aemeasurable).mpr
      inferInstance
  | succ L _ =>
    rw [feynmanKacParticleMeasure_succ]
    have := isMarkovKernel_trajStep (η₀ := η₀) (N := N) hM hG_meas hG_nonneg L
    exact (Measure.isProbabilityMeasure_map_iff (MeasurableEquiv.measurable _).aemeasurable).mpr
      inferInstance

/-- Exact projective consistency of `feynmanKacParticleMeasure` under `feynmanKacParticlePrefix`. -/
theorem measurePreserving_feynmanKacParticlePrefix [IsProbabilityMeasure η₀]
    (hM : ∀ t, IsMarkovKernel (M t)) (hG_meas : ∀ t, Measurable (G t))
    (hG_nonneg : ∀ t x, 0 ≤ G t x) {K L : ℕ} (hKL : K ≤ L) :
    MeasurePreserving (feynmanKacParticlePrefix hKL)
      (feynmanKacParticleMeasure η₀ M G N L) (feynmanKacParticleMeasure η₀ M G N K) := by
  induction L, hKL using Nat.le_induction with
  | base =>
    rw [show feynmanKacParticlePrefix (E := E) (N := N) (le_rfl : K ≤ K) = id by ext ω p i; simp]
    exact MeasurePreserving.id _
  | succ L hKL ih =>
    rw [show feynmanKacParticlePrefix (E := E) (N := N) (Nat.le_succ_of_le hKL) =
      feynmanKacParticlePrefix hKL ∘ feynmanKacParticlePrefix (Nat.le_succ L) by ext ω p i; simp]
    refine ih.comp ⟨measurable_feynmanKacParticlePrefix (Nat.le_succ L), ?_⟩
    have := isProbabilityMeasure_feynmanKacParticleMeasure (η₀ := η₀) (N := N)
      hM hG_meas hG_nonneg L
    have := isMarkovKernel_trajStep (η₀ := η₀) (N := N) hM hG_meas hG_nonneg L
    rw [feynmanKacParticleMeasure_succ,
      Measure.map_map (measurable_feynmanKacParticlePrefix _) (MeasurableEquiv.measurable _),
      show feynmanKacParticlePrefix (Nat.le_succ L) ∘ feynmanKacParticleSnocEquiv E N L =
        Prod.fst from funext feynmanKacParticlePrefix_snocEquiv,
      ← Measure.compProd_eq_comp_prod]
    exact Measure.fst_compProd _ _

/-- One-step disintegration formula for Bochner integrals under
`feynmanKacParticleMeasure η₀ M G N (L + 1)`. -/
theorem integral_feynmanKacParticleMeasure_succ [IsProbabilityMeasure η₀]
    (hM : ∀ t, IsMarkovKernel (M t)) (hG_meas : ∀ t, Measurable (G t))
    (hG_nonneg : ∀ t x, 0 ≤ G t x) (L : ℕ)
    {F : FeynmanKacParticleTraj E N (L + 1) → ℝ}
    (hF : Integrable F (feynmanKacParticleMeasure η₀ M G N (L + 1))) :
    ∫ ω', F ω' ∂feynmanKacParticleMeasure η₀ M G N (L + 1) =
      ∫ ω, (∫ xNext, F (feynmanKacParticleSnocEquiv E N L (ω, xNext))
          ∂feynmanKacParticleStepKernel (M L) (G L)
            (feynmanKacCompKernel M 0 (L + 1) ∘ₘ η₀) (N L) (N (L + 1)) (ω (Fin.last L)))
        ∂feynmanKacParticleMeasure η₀ M G N L := by
  have := isProbabilityMeasure_feynmanKacParticleMeasure (η₀ := η₀) (N := N) hM hG_meas hG_nonneg L
  have := isMarkovKernel_trajStep (η₀ := η₀) (N := N) hM hG_meas hG_nonneg L
  let κStep := (feynmanKacParticleStepKernel (M L) (G L)
    (feynmanKacCompKernel M 0 (L + 1) ∘ₘ η₀) (N L) (N (L + 1))).comap
    (fun ω : FeynmanKacParticleTraj E N L ↦ ω (Fin.last L)) (measurable_pi_apply (Fin.last L))
  have hF' : Integrable (fun q ↦ F (feynmanKacParticleSnocEquiv E N L q))
      (feynmanKacParticleMeasure η₀ M G N L ⊗ₘ κStep) := by
    rw [Measure.compProd_eq_comp_prod]
    exact (integrable_map_equiv (feynmanKacParticleSnocEquiv E N L) F).mp hF
  rw [feynmanKacParticleMeasure_succ, integral_map_equiv, ← Measure.compProd_eq_comp_prod,
    Measure.integral_compProd hF']
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [κStep]; rw [Kernel.comap_apply]

end ParticleMeasureProps

/-- Empirical particle measure $\eta_p^N(\omega)$ at level $p$ of trajectory $\omega$. -/
noncomputable def feynmanKacParticleEmpMeasure {N : ℕ → ℕ} {L : ℕ}
    (ω : FeynmanKacParticleTraj E N L) (p : Fin (L + 1)) : Measure (E p.val) :=
  (TauCeti.Probability.empiricalFiniteMeasure (ω p) : Measure (E p.val))

lemma feynmanKacParticleEmpMeasure_def {N : ℕ → ℕ} {L : ℕ} :
    feynmanKacParticleEmpMeasure (E := E) (N := N) (L := L) =
      fun (ω : FeynmanKacParticleTraj E N L) (p : Fin (L + 1)) ↦
        (TauCeti.Probability.empiricalFiniteMeasure (ω p) : Measure (E p.val)) := (rfl)

@[simp, grind =] lemma feynmanKacParticleEmpMeasure_apply {N : ℕ → ℕ} {L : ℕ}
    (ω : FeynmanKacParticleTraj E N L) (p : Fin (L + 1)) :
    feynmanKacParticleEmpMeasure ω p =
      (TauCeti.Probability.empiricalFiniteMeasure (ω p) : Measure (E p.val)) := (rfl)

/-- Prefix invariance of `feynmanKacParticleEmpMeasure`. -/
theorem feynmanKacParticleEmpMeasure_prefix {N : ℕ → ℕ} {K L : ℕ} (hKL : K ≤ L)
    (ω : FeynmanKacParticleTraj E N L) (p : Fin (K + 1)) :
    feynmanKacParticleEmpMeasure (feynmanKacParticlePrefix hKL ω) p =
      feynmanKacParticleEmpMeasure ω
        ⟨p.val, Nat.lt_succ_of_le ((Nat.le_of_lt_succ p.isLt).trans hKL)⟩ := (rfl)

/-- Unnormalized empirical Feynman–Kac estimator
$\gamma_\ell^N(\omega)(f) = \eta_\ell^N(\omega)(f) \prod_{p < \ell} \eta_p^N(\omega)(G_p)$. -/
noncomputable def feynmanKacParticleUnnorm (G : ∀ t, E t → ℝ) {N : ℕ → ℕ} {L : ℕ}
    (ω : FeynmanKacParticleTraj E N L) (ℓ : Fin (L + 1)) (f : E ℓ.val → ℝ) : ℝ :=
  measureEval (feynmanKacParticleEmpMeasure ω ℓ) f *
    ∏ p : Fin ℓ.val, measureEval (feynmanKacParticleEmpMeasure ω ⟨p.val, p.isLt.trans ℓ.isLt⟩)
        (G p.val)

lemma feynmanKacParticleUnnorm_def (G : ∀ t, E t → ℝ) {N : ℕ → ℕ} {L : ℕ} :
    feynmanKacParticleUnnorm (E := E) G (N := N) (L := L) =
      fun (ω : FeynmanKacParticleTraj E N L) (ℓ : Fin (L + 1)) (f : E ℓ.val → ℝ) ↦
        measureEval (feynmanKacParticleEmpMeasure ω ℓ) f *
          ∏ p : Fin ℓ.val,
            measureEval (feynmanKacParticleEmpMeasure ω ⟨p.val, p.isLt.trans ℓ.isLt⟩)
                (G p.val) := (rfl)

@[simp, grind =] lemma feynmanKacParticleUnnorm_apply (G : ∀ t, E t → ℝ) {N : ℕ → ℕ} {L : ℕ}
    (ω : FeynmanKacParticleTraj E N L) (ℓ : Fin (L + 1)) (f : E ℓ.val → ℝ) :
    feynmanKacParticleUnnorm G ω ℓ f =
      measureEval (feynmanKacParticleEmpMeasure ω ℓ) f *
        ∏ p : Fin ℓ.val,
          measureEval (feynmanKacParticleEmpMeasure ω ⟨p.val, p.isLt.trans ℓ.isLt⟩) (G p.val) :=
              (rfl)

/-- Compatibility of `feynmanKacParticleUnnorm` with `feynmanKacParticlePrefix`. -/
theorem feynmanKacParticleUnnorm_prefix (G : ∀ t, E t → ℝ) {N : ℕ → ℕ} {ℓ L : ℕ} (hℓL : ℓ ≤ L)
    (ω : FeynmanKacParticleTraj E N L) (f : E ℓ → ℝ) :
    feynmanKacParticleUnnorm G ω ⟨ℓ, Nat.lt_succ_of_le hℓL⟩ f =
      feynmanKacParticleUnnorm G (feynmanKacParticlePrefix hℓL ω) (Fin.last ℓ) f := (rfl)

/-! ### 4. Backward potential operator and duality -/

/-- Backward unnormalized potential operator $Q_{p, \ell}(f) : E_p \to \mathbb{R}$ ($0$ for
$\ell < p$). -/
noncomputable def feynmanKacBackwardPotentialOp (M : ∀ t, Kernel (E t) (E (t + 1)))
    (G : ∀ t, E t → ℝ) (p ℓ : ℕ) (f : E ℓ → ℝ) : E p → ℝ :=
  if hp : p = ℓ then hp ▸ f
  else if p < ℓ then
    fun x ↦ G p x * kernelMarkovOp (M p) (feynmanKacBackwardPotentialOp M G (p + 1) ℓ f) x
  else 0
termination_by ℓ - p

lemma feynmanKacBackwardPotentialOp_def (M : ∀ t, Kernel (E t) (E (t + 1)))
    (G : ∀ t, E t → ℝ) (p ℓ : ℕ) (f : E ℓ → ℝ) :
    feynmanKacBackwardPotentialOp M G p ℓ f =
      if hp : p = ℓ then hp ▸ f
      else if p < ℓ then
        fun x ↦ G p x * kernelMarkovOp (M p) (feynmanKacBackwardPotentialOp M G (p + 1) ℓ f) x
      else 0 := by rw [feynmanKacBackwardPotentialOp]

@[simp, grind =] lemma feynmanKacBackwardPotentialOp_self (M : ∀ t, Kernel (E t) (E (t + 1)))
    (G : ∀ t, E t → ℝ) (ℓ : ℕ) (f : E ℓ → ℝ) :
    feynmanKacBackwardPotentialOp M G ℓ ℓ f = f := by rw [feynmanKacBackwardPotentialOp]; simp

/-- Backward recursion $Q_{p, \ell}(f)(x) = G_p(x) M_p(Q_{p+1, \ell}(f))(x)$ for $p < \ell$. -/
theorem feynmanKacBackwardPotentialOp_of_lt (M : ∀ t, Kernel (E t) (E (t + 1)))
    (G : ∀ t, E t → ℝ) {p ℓ : ℕ} (h : p < ℓ) (f : E ℓ → ℝ) :
    feynmanKacBackwardPotentialOp M G p ℓ f =
      fun x ↦ G p x * kernelMarkovOp (M p) (feynmanKacBackwardPotentialOp M G (p + 1) ℓ f) x := by
  rw [feynmanKacBackwardPotentialOp]; simp [h.ne, h]

/-- Zero convention $Q_{p, \ell}(f) = 0$ for $\ell < p$. -/
theorem feynmanKacBackwardPotentialOp_of_gt (M : ∀ t, Kernel (E t) (E (t + 1)))
    (G : ∀ t, E t → ℝ) {p ℓ : ℕ} (h : ℓ < p) (f : E ℓ → ℝ) :
    feynmanKacBackwardPotentialOp M G p ℓ f = 0 := by
  rw [feynmanKacBackwardPotentialOp]; simp [h.ne', not_lt.mpr h.le]

section BackwardPotentialProps
variable {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ}

/-- Semigroup composition $Q_{p, \ell}(f) = Q_{p, q}(Q_{q, \ell}(f))$ for $p \le q \le \ell$. -/
theorem feynmanKacBackwardPotentialOp_comp {p q ℓ : ℕ} (hpq : p ≤ q) (hqℓ : q ≤ ℓ)
    (f : E ℓ → ℝ) : feynmanKacBackwardPotentialOp M G p ℓ f =
      feynmanKacBackwardPotentialOp M G p q (feynmanKacBackwardPotentialOp M G q ℓ f) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpq
  induction d generalizing p with
  | zero =>
    obtain rfl : p = q := by omega
    simp
  | succ d ih =>
    have hlt_pq : p < q := by omega
    rw [feynmanKacBackwardPotentialOp_of_lt M G (lt_of_lt_of_le hlt_pq hqℓ),
      feynmanKacBackwardPotentialOp_of_lt M G hlt_pq, ih (p := p + 1) (by omega) (by omega)]

/-- Bounded measurability of $Q_{p, \ell}(f)$ for Markov kernels and bounded measurable
potentials. -/
theorem isBoundedMeasurable_feynmanKacBackwardPotentialOp (hM : ∀ t, IsMarkovKernel (M t))
    (hG_bm : ∀ t, IsBoundedMeasurable (G t)) (p ℓ : ℕ) {f : E ℓ → ℝ} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (feynmanKacBackwardPotentialOp M G p ℓ f) := by
  by_cases hpℓ : p ≤ ℓ
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpℓ
    induction d generalizing p with
    | zero =>
      obtain rfl : p = ℓ := by omega
      simpa using hf
    | succ d ih =>
      have := hM p; rw [feynmanKacBackwardPotentialOp_of_lt M G (by omega)]
      exact (hG_bm p).mul
        (isBoundedMeasurable_kernelMarkovOp (M p) (ih (p := p + 1) (by omega) (by omega)))
  · rw [feynmanKacBackwardPotentialOp_of_gt M G (not_le.mp hpℓ)]; exact isBoundedMeasurable_zero

/-- Pointwise nonnegativity of $Q_{p, \ell}(f)$ for nonnegative potentials and test functions. -/
theorem feynmanKacBackwardPotentialOp_nonneg (hM : ∀ t, IsMarkovKernel (M t))
    (hG_nonneg : ∀ t x, 0 ≤ G t x) (p ℓ : ℕ) {f : E ℓ → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) (x : E p) :
    0 ≤ feynmanKacBackwardPotentialOp M G p ℓ f x := by
  by_cases hpℓ : p ≤ ℓ
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpℓ
    induction d generalizing p with
    | zero =>
      obtain rfl : p = ℓ := by omega
      simpa using hf_nonneg x
    | succ d ih =>
      have := hM p; rw [feynmanKacBackwardPotentialOp_of_lt M G (by omega)]
      refine mul_nonneg (hG_nonneg p x) ?_
      rw [kernelMarkovOp_apply]
      exact integral_nonneg fun y ↦ ih (p := p + 1) y (by omega) (by omega)
  · rw [feynmanKacBackwardPotentialOp_of_gt M G (not_le.mp hpℓ)]; simp

/-- Pointwise bound $|Q_{p, \ell}(f)(x)| \le \|f\|_\infty Q_{p, \ell}(\mathbf{1})(x)$. -/
theorem abs_feynmanKacBackwardPotentialOp_le_mul_one (hM : ∀ t, IsMarkovKernel (M t))
    (hG_bm : ∀ t, IsBoundedMeasurable (G t)) (hG_nonneg : ∀ t x, 0 ≤ G t x) (p ℓ : ℕ)
    {f : E ℓ → ℝ} (hf : IsBoundedMeasurable f) (x : E p) :
    |feynmanKacBackwardPotentialOp M G p ℓ f x| ≤
      supNorm f * feynmanKacBackwardPotentialOp M G p ℓ (fun _ ↦ 1) x := by
  by_cases hpℓ : p ≤ ℓ
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpℓ
    induction d generalizing p with
    | zero =>
      obtain rfl : p = ℓ := by omega
      simpa using abs_le_supNorm hf.bddAbove_abs x
    | succ d ih =>
      have := hM p; have hlt : p < ℓ := by omega
      rw [feynmanKacBackwardPotentialOp_of_lt M G hlt, feynmanKacBackwardPotentialOp_of_lt M G hlt,
        abs_mul, abs_of_nonneg (hG_nonneg p x), mul_left_comm (supNorm f)]
      refine mul_le_mul_of_nonneg_left ?_ (hG_nonneg p x)
      rw [kernelMarkovOp_apply, kernelMarkovOp_apply, ← integral_const_mul]
      exact abs_integral_le_integral_abs.trans (integral_mono
        (isBoundedMeasurable_feynmanKacBackwardPotentialOp hM hG_bm (p + 1)
          ℓ hf).integrable_finite.abs
        ((isBoundedMeasurable_feynmanKacBackwardPotentialOp hM hG_bm (p + 1) ℓ
          (isBoundedMeasurable_const 1)).const_mul (supNorm f)).integrable_finite
        fun y ↦ ih (p := p + 1) y (by omega) (by omega))
  · rw [feynmanKacBackwardPotentialOp_of_gt M G (not_le.mp hpℓ),
      feynmanKacBackwardPotentialOp_of_gt M G (not_le.mp hpℓ)]; simp

/-- Supremum-norm bound
$\|Q_{p, \ell}(f)\|_\infty \le \|f\|_\infty \|Q_{p, \ell}(\mathbf{1})\|_\infty$. -/
theorem supNorm_feynmanKacBackwardPotentialOp_le (hM : ∀ t, IsMarkovKernel (M t))
    (hG_bm : ∀ t, IsBoundedMeasurable (G t)) (hG_nonneg : ∀ t x, 0 ≤ G t x) (p ℓ : ℕ)
    {f : E ℓ → ℝ} (hf : IsBoundedMeasurable f) :
    supNorm (feynmanKacBackwardPotentialOp M G p ℓ f) ≤
      supNorm f * supNorm (feynmanKacBackwardPotentialOp M G p ℓ (fun _ ↦ 1)) :=
  supNorm_le_of_nonneg (mul_nonneg (supNorm_nonneg _) (supNorm_nonneg _)) fun x ↦
    (abs_feynmanKacBackwardPotentialOp_le_mul_one hM hG_bm hG_nonneg p ℓ hf x).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_le_supNorm
        (isBoundedMeasurable_feynmanKacBackwardPotentialOp hM hG_bm p ℓ
          (isBoundedMeasurable_const 1)).bddAbove_abs x)) (supNorm_nonneg f))

private lemma isFiniteMeasure_feynmanKacUnnormFlow_of_nonneg [IsFiniteMeasure η₀]
    (hM : ∀ t, IsMarkovKernel (M t)) (hG_bm : ∀ t, IsBoundedMeasurable (G t)) (t : ℕ) :
    IsFiniteMeasure (feynmanKacUnnormFlow η₀ M G t) := by
  induction t with
  | zero => rw [feynmanKacUnnormFlow_zero]; infer_instance
  | succ t _ =>
    have := hM t; rw [feynmanKacUnnormFlow_succ]
    rcases (hG_bm t).exists_abs_le with ⟨B, hB⟩
    have : IsFiniteMeasure
        ((feynmanKacUnnormFlow η₀ M G t).withDensity (fun x ↦ ENNReal.ofReal (G t x))) := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      exact ((lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
        (((le_abs_self _).trans (hB x)).trans (le_max_left B 0))).trans_eq
        (lintegral_const _)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩
    infer_instance

/-- Duality $\eta_0(Q_{0, \ell}(f)) = \gamma_\ell(f)$ between the backward potential operator and
the unnormalized Feynman–Kac flow. -/
theorem measureEval_feynmanKacBackwardPotentialOp_zero [IsFiniteMeasure η₀]
    (hM : ∀ t, IsMarkovKernel (M t)) (hG_bm : ∀ t, IsBoundedMeasurable (G t))
    (hG_nonneg : ∀ t x, 0 ≤ G t x) (ℓ : ℕ) {f : E ℓ → ℝ} (hf : IsBoundedMeasurable f) :
    measureEval η₀ (feynmanKacBackwardPotentialOp M G 0 ℓ f) =
      measureEval (feynmanKacUnnormFlow η₀ M G ℓ) f := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have := hM ℓ
    have := isFiniteMeasure_feynmanKacUnnormFlow_of_nonneg (η₀ := η₀) hM hG_bm ℓ
    have hfin1 := isFiniteMeasure_feynmanKacUnnormFlow_of_nonneg (η₀ := η₀) hM hG_bm (ℓ + 1)
    have hint : Integrable f
        (M ℓ ∘ₘ (feynmanKacUnnormFlow η₀ M G ℓ).withDensity (fun x ↦ ENNReal.ofReal (G ℓ x))) := by
      rw [← feynmanKacUnnormFlow_succ]; exact hf.integrable_finite
    rw [feynmanKacBackwardPotentialOp_comp (Nat.zero_le ℓ) (Nat.le_succ ℓ),
      ih (isBoundedMeasurable_feynmanKacBackwardPotentialOp hM hG_bm ℓ (ℓ + 1) hf),
      feynmanKacUnnormFlow_succ, measureEval_bind hint,
      feynmanKacBackwardPotentialOp_of_lt M G (Nat.lt_succ_self ℓ),
      measureEval_apply, measureEval_apply,
      integral_withDensity_eq_integral_toReal_smul (hG_bm ℓ).measurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [feynmanKacBackwardPotentialOp_self, smul_eq_mul, ENNReal.toReal_ofReal (hG_nonneg ℓ x)]

/-- Flow duality $\gamma_p(Q_{p, \ell}(f)) = \gamma_\ell(f)$ for all $p \le \ell$. -/
theorem measureEval_unnormFlow_feynmanKacBackwardPotentialOp [IsFiniteMeasure η₀]
    (hM : ∀ t, IsMarkovKernel (M t)) (hG_bm : ∀ t, IsBoundedMeasurable (G t))
    (hG_nonneg : ∀ t x, 0 ≤ G t x) {p ℓ : ℕ} (hpℓ : p ≤ ℓ)
    {f : E ℓ → ℝ} (hf : IsBoundedMeasurable f) :
    measureEval (feynmanKacUnnormFlow η₀ M G p) (feynmanKacBackwardPotentialOp M G p ℓ f) =
      measureEval (feynmanKacUnnormFlow η₀ M G ℓ) f := by
  rw [← measureEval_feynmanKacBackwardPotentialOp_zero hM hG_bm hG_nonneg p
      (isBoundedMeasurable_feynmanKacBackwardPotentialOp hM hG_bm p ℓ hf),
    ← feynmanKacBackwardPotentialOp_comp (Nat.zero_le p) hpℓ,
    measureEval_feynmanKacBackwardPotentialOp_zero hM hG_bm hG_nonneg ℓ hf]

/-- Nonnegativity of the unnormalized normalizing constant $\gamma_t(\mathbf{1}) \ge 0$. -/
theorem measureEval_feynmanKacUnnormFlow_one_nonneg [IsFiniteMeasure η₀]
    (hM : ∀ t, IsMarkovKernel (M t)) (hG_bm : ∀ t, IsBoundedMeasurable (G t))
    (hG_nonneg : ∀ t x, 0 ≤ G t x) (t : ℕ) :
    0 ≤ measureEval (feynmanKacUnnormFlow η₀ M G t) (fun _ ↦ 1) := by
  rw [← measureEval_feynmanKacBackwardPotentialOp_zero hM hG_bm hG_nonneg t
    (isBoundedMeasurable_const 1), measureEval_apply]
  exact integral_nonneg fun x ↦
    feynmanKacBackwardPotentialOp_nonneg hM hG_nonneg 0 t (fun _ ↦ zero_le_one) x

/-- Under `IsRegularFeynmanKac`, $Q_{p, k}(\mathbf{1})$ coincides with `feynmanKacCompPotential`
for all $p \le k$. -/
theorem feynmanKacBackwardPotentialOp_one_eq_compPotential (hreg : IsRegularFeynmanKac η₀ M G)
    {p k : ℕ} (hpk : p ≤ k) :
    feynmanKacBackwardPotentialOp M G p k (fun _ ↦ 1) = feynmanKacCompPotential M G p k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hpk
  induction d generalizing p with
  | zero =>
    obtain rfl : p = k := by omega
    ext x; simp [feynmanKacCompPotential_def, feynmanKacCompPotentialKernel_def]
  | succ d ih =>
    have hlt : p < k := by omega
    have hp1k : p + 1 ≤ k := by omega
    have := hreg.2.1 p
    rw [feynmanKacBackwardPotentialOp_of_lt M G hlt, ih (p := p + 1) hp1k (by omega)]
    ext x
    rw [feynmanKacCompPotential_def, feynmanKacCompPotentialKernel_def,
      feynmanKacCompKernel_eq_comp_left _ hlt, ← feynmanKacCompPotentialKernel_def,
      Measure.real, Kernel.comp_apply' _ _ _ MeasurableSet.univ,
      feynmanKacPotentialKernel_apply (M p) (hreg.2.2.1 p).1 x, lintegral_smul_measure,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hreg.2.2.2 p x).le]
    congr 1
    have hconv : (fun y ↦ feynmanKacCompPotentialKernel M G (p + 1) k y Set.univ) =
        fun y ↦ ENNReal.ofReal (feynmanKacCompPotential M G (p + 1) k y) :=
      funext fun y ↦ (ofReal_feynmanKacCompPotential hreg hp1k y).symm
    rw [hconv, kernelMarkovOp_apply, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun y ↦ (feynmanKacCompPotential_pos hreg hp1k y).le)
      (isBoundedMeasurable_feynmanKacCompPotential hreg hp1k).measurable.aestronglyMeasurable]

end BackwardPotentialProps
end TrajectorySpace

/-! ### 5. Empirical product $L^2$ orthogonality and exact martingale unbiasedness -/

section UnbiasedAndOrthogonalL2

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp [Finset.sum_insert ha])

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs_int := integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun _ ↦ Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s)) hs_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma integral_sub_const_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : IsBoundedMeasurable Z) (c : ℝ) :
    ∫ ω, (Z ω - c) ^ 2 ∂μ = (∫ ω, (Z ω) ^ 2 ∂μ) - 2 * c * (∫ ω, Z ω ∂μ) + c ^ 2 := by
  have hZ2 : Integrable (fun ω ↦ (Z ω) ^ 2) μ := (hZ.pow 2).integrable_finite
  have hZc : Integrable (fun ω ↦ 2 * c * Z ω) μ := (hZ.const_mul (2 * c)).integrable_finite
  have hZsub : Integrable (fun ω ↦ (Z ω) ^ 2 - 2 * c * Z ω) μ :=
    (hZ2.sub hZc).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hexp : (fun ω ↦ (Z ω - c) ^ 2) = fun ω ↦ ((Z ω) ^ 2 - 2 * c * Z ω) + c ^ 2 := by
    ext ω; ring
  rw [hexp, integral_add hZsub (integrable_const _), integral_sub hZ2 hZc,
    integral_const_mul, integral_const]
  simp [probReal_univ]

/-- Unbiasedness of empirical averages under i.i.d. product probability measures $\nu^{\otimes m}$
($m \ge 1$). -/
theorem integral_empiricalFiniteMeasure_pi {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {m : ℕ} (hm : 0 < m)
    {h : Y → ℝ} (hh : IsBoundedMeasurable h) :
    ∫ x : Fin m → Y, measureEval (TauCeti.Probability.empiricalFiniteMeasure x : Measure Y) h
      ∂Measure.pi (fun _ : Fin m ↦ ν) = measureEval ν h := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp_rw [measureEval_empiricalFiniteMeasure hh.measurable]
  rw [integral_const_mul, integral_sum_finset _ fun i _ ↦ integrable_comp_eval hh.integrable_finite]
  have hi : ∀ i : Fin m,
      ∫ x : Fin m → Y, h (x i) ∂Measure.pi (fun _ : Fin m ↦ ν) = measureEval ν h :=
    fun i ↦ integral_comp_eval hh.measurable.aestronglyMeasurable
  simp [hi, hmR]

/-- Orthogonal variance bound
$\mathbb{E}_{\nu^{\otimes m}}[(\mathfrak{m}_m(x)(h) - \nu(h))^2] \le \|h\|_\infty^2 / m$ for
$m \ge 1$. -/
theorem integral_sq_empiricalFiniteMeasure_sub_pi_le {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {m : ℕ} (hm : 0 < m)
    {h : Y → ℝ} (hh : IsBoundedMeasurable h) :
    ∫ x : Fin m → Y, (measureEval (TauCeti.Probability.empiricalFiniteMeasure x : Measure Y) h -
      measureEval ν h) ^ 2 ∂Measure.pi (fun _ : Fin m ↦ ν) ≤ (supNorm h) ^ 2 / (m : ℝ) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let g : Y → ℝ := fun y ↦ h y - measureEval ν h
  have hg : IsBoundedMeasurable g := hh.sub (isBoundedMeasurable_const _)
  have hg_zero : ∫ y, g y ∂ν = 0 := by
    rw [integral_sub hh.integrable_finite (integrable_const _), integral_const]
    simp [measureEval_apply]
  have hcongr : (fun x : Fin m → Y ↦
      (measureEval (TauCeti.Probability.empiricalFiniteMeasure x : Measure Y) h -
        measureEval ν h) ^ 2) =
      fun x ↦ ((m : ℝ) ^ 2)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, g (x i) * g (x j) := by
    ext x; rw [measureEval_empiricalFiniteMeasure hh.measurable x]
    have hdiff : (m : ℝ)⁻¹ * (∑ i : Fin m, h (x i)) - measureEval ν h =
        (m : ℝ)⁻¹ * ∑ i : Fin m, g (x i) := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [hmR.ne']
    rw [hdiff, mul_pow, inv_pow, sq (∑ i : Fin m, g (x i)), Fintype.sum_mul_sum]
  have hint_ij : ∀ i j : Fin m,
      Integrable (fun x : Fin m → Y ↦ g (x i) * g (x j)) (Measure.pi fun _ : Fin m ↦ ν) := by
    intro i j; rcases hg.exists_abs_le with ⟨B, hB⟩
    refine Integrable.of_bound (((hg.measurable.comp (measurable_pi_apply i)).mul
      (hg.measurable.comp (measurable_pi_apply j))).aestronglyMeasurable) (B * B)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB (x i)) (hB (x j)) (abs_nonneg _) ((abs_nonneg _).trans (hB (x i)))
  rw [hcongr, integral_const_mul,
    integral_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦ hint_ij i j]
  have hrow : ∀ i : Fin m,
      ∫ x : Fin m → Y, (∑ j : Fin m, g (x i) * g (x j)) ∂Measure.pi (fun _ : Fin m ↦ ν) ≤
        (supNorm h) ^ 2 := by
    intro i; rw [integral_sum_finset _ fun j _ ↦ hint_ij i j]
    have hoff : ∀ j : Fin m, j ≠ i →
        ∫ x : Fin m → Y, g (x i) * g (x j) ∂Measure.pi (fun _ : Fin m ↦ ν) = 0 := by
      intro j hji
      have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin m ↦ ν) hji.symm
      have hm2 : AEStronglyMeasurable (fun z : Y × Y ↦ g z.1 * g z.2)
          ((Measure.pi fun _ : Fin m ↦ ν).map fun x : Fin m → Y ↦ (x i, x j)) :=
        ((hg.measurable.comp measurable_fst).mul
          (hg.measurable.comp measurable_snd)).aestronglyMeasurable
      rw [← integral_map hmp.measurable.aemeasurable hm2, hmp.map_eq, integral_prod_mul,
        hg_zero, mul_zero]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ hoff j hji) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    have hdiag : ∫ x : Fin m → Y, g (x i) * g (x i) ∂Measure.pi (fun _ : Fin m ↦ ν) =
        ∫ y, (g y) ^ 2 ∂ν := by
      simpa [sq] using integral_comp_eval (μ := fun _ : Fin m ↦ ν) (i := i)
        (hg.pow 2).measurable.aestronglyMeasurable
    rw [hdiag]
    have hsub : ∫ y, (g y) ^ 2 ∂ν ≤ ∫ y, (h y) ^ 2 ∂ν := by
      rw [integral_sub_const_sq ν hh (measureEval ν h), ← measureEval_apply ν h]
      nlinarith [sq_nonneg (measureEval ν h)]
    have hsup : ∫ y, (h y) ^ 2 ∂ν ≤ (supNorm h) ^ 2 := by
      have hle : ∀ y, (h y) ^ 2 ≤ (supNorm h) ^ 2 := fun y ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_supNorm hh.bddAbove_abs y) 2
      have hm := integral_mono (μ := ν) (hh.pow 2).integrable_finite (integrable_const _) hle
      simpa [probReal_univ] using hm
    exact hsub.trans hsup
  have hsum : ∑ i : Fin m,
      ∫ x : Fin m → Y, (∑ j : Fin m, g (x i) * g (x j)) ∂Measure.pi (fun _ : Fin m ↦ ν) ≤
      (m : ℝ) * (supNorm h) ^ 2 := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hrow i
  calc ((m : ℝ) ^ 2)⁻¹ * ∑ i : Fin m,
        ∫ x : Fin m → Y, (∑ j : Fin m, g (x i) * g (x j)) ∂Measure.pi (fun _ : Fin m ↦ ν)
    _ ≤ ((m : ℝ) ^ 2)⁻¹ * ((m : ℝ) * (supNorm h) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (sq_nonneg _))
    _ = (supNorm h) ^ 2 / (m : ℝ) := by field_simp [hmR.ne']

section TrajectoryAlgebra
variable {E : ℕ → Type u} [∀ t, MeasurableSpace (E t)]
  {η₀ : Measure (E 0)} {M : ∀ t, Kernel (E t) (E (t + 1))} {G : ∀ t, E t → ℝ} {N : ℕ → ℕ}

private lemma isBoundedMeasurable_empMeasureEval {L : ℕ} (p : Fin (L + 1))
    {h : E p.val → ℝ} (hh : IsBoundedMeasurable h) :
    IsBoundedMeasurable (fun ω : FeynmanKacParticleTraj E N L ↦
      measureEval (feynmanKacParticleEmpMeasure ω p) h) := by
  simp_rw [feynmanKacParticleEmpMeasure_apply, measureEval_empiricalFiniteMeasure hh.measurable]
  rcases hh.exists_abs_le with ⟨B, hB⟩
  have hterm : ∀ i : Fin (N p.val),
      IsBoundedMeasurable (fun ω : FeynmanKacParticleTraj E N L ↦ h (ω p i)) := fun i ↦
    ⟨hh.measurable.comp ((measurable_pi_apply i).comp (measurable_pi_apply p)), B,
      fun ω ↦ hB (ω p i)⟩
  exact (IsBoundedMeasurable.finset_sum _ fun i _ ↦ hterm i).const_mul _

/-- Bounded measurability of the unnormalized empirical Feynman–Kac estimator $\gamma_\ell^N(f)$ on
$\Omega_{N, L}$. -/
theorem isBoundedMeasurable_feynmanKacParticleUnnorm (hG_bm : ∀ t, IsBoundedMeasurable (G t))
    {L : ℕ} (ℓ : Fin (L + 1)) {f : E ℓ.val → ℝ} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable
      (fun ω : FeynmanKacParticleTraj E N L ↦ feynmanKacParticleUnnorm G ω ℓ f) := by
  have hprod : ∀ s : Finset (Fin ℓ.val),
      IsBoundedMeasurable (fun ω : FeynmanKacParticleTraj E N L ↦
        ∏ p ∈ s, measureEval (feynmanKacParticleEmpMeasure ω ⟨p.val, p.isLt.trans ℓ.isLt⟩)
            (G p.val)) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using isBoundedMeasurable_const (1 : ℝ)
    | insert a s ha ih =>
      rw [show (fun ω : FeynmanKacParticleTraj E N L ↦
          ∏ p ∈ insert a s,
            measureEval (feynmanKacParticleEmpMeasure ω ⟨p.val, p.isLt.trans ℓ.isLt⟩) (G p.val)) =
        (fun ω ↦ measureEval (feynmanKacParticleEmpMeasure ω ⟨a.val, a.isLt.trans ℓ.isLt⟩)
            (G a.val)) *
          fun ω ↦ ∏ p ∈ s,
            measureEval (feynmanKacParticleEmpMeasure ω ⟨p.val, p.isLt.trans ℓ.isLt⟩) (G p.val)
        from funext fun _ ↦ Finset.prod_insert ha]
      exact (isBoundedMeasurable_empMeasureEval _ (hG_bm a.val)).mul ih
  rw [show (fun ω : FeynmanKacParticleTraj E N L ↦ feynmanKacParticleUnnorm G ω ℓ f) =
    (fun ω ↦ measureEval (feynmanKacParticleEmpMeasure ω ℓ) f) *
      fun ω ↦ ∏ p ∈ (Finset.univ : Finset (Fin ℓ.val)),
        measureEval (feynmanKacParticleEmpMeasure ω ⟨p.val, p.isLt.trans ℓ.isLt⟩) (G p.val)
    from funext fun ω ↦ feynmanKacParticleUnnorm_apply G ω ℓ f]
  exact (isBoundedMeasurable_empMeasureEval ℓ hf).mul (hprod Finset.univ)

/-- Algebraic factorization of `feynmanKacParticleUnnorm` along `feynmanKacParticleSnocEquiv`. -/
theorem feynmanKacParticleUnnorm_snoc {L : ℕ} (ω : FeynmanKacParticleTraj E N L)
    (xNext : Fin (N (L + 1)) → E (L + 1)) (f : E (L + 1) → ℝ) :
    feynmanKacParticleUnnorm G (feynmanKacParticleSnocEquiv E N L (ω, xNext)) (Fin.last (L + 1)) f =
      feynmanKacParticleUnnorm G ω (Fin.last L) (G L) *
        measureEval (TauCeti.Probability.empiricalFiniteMeasure xNext : Measure (E (L + 1))) f := by
  rw [feynmanKacParticleUnnorm_apply, feynmanKacParticleEmpMeasure_apply,
    feynmanKacParticleSnocEquiv_apply_last]
  have hcast : ∀ p : Fin (L + 1),
      feynmanKacParticleEmpMeasure (feynmanKacParticleSnocEquiv E N L (ω, xNext))
        ⟨p.val, p.isLt.trans (Fin.last (L + 1)).isLt⟩ = feynmanKacParticleEmpMeasure ω p :=
            fun p ↦ by
    change feynmanKacParticleEmpMeasure
      (feynmanKacParticleSnocEquiv E N L (ω, xNext)) p.castSucc = _
    rw [feynmanKacParticleEmpMeasure_apply, feynmanKacParticleSnocEquiv_apply_castSucc,
      ← feynmanKacParticleEmpMeasure_apply]
  change measureEval (TauCeti.Probability.empiricalFiniteMeasure xNext : Measure (E (L + 1))) f *
      ∏ p : Fin (L + 1),
        measureEval (feynmanKacParticleEmpMeasure
          (feynmanKacParticleSnocEquiv E N L (ω, xNext))
          ⟨p.val, p.isLt.trans (Fin.last (L + 1)).isLt⟩) (G p.val) =
    feynmanKacParticleUnnorm G ω (Fin.last L) (G L) *
      measureEval (TauCeti.Probability.empiricalFiniteMeasure xNext : Measure (E (L + 1))) f
  simp_rw [hcast]
  rw [Fin.prod_univ_castSucc, feynmanKacParticleUnnorm_apply]
  change _ * ((∏ x : Fin L,
      measureEval (feynmanKacParticleEmpMeasure ω x.castSucc) (G x.val)) *
      measureEval (feynmanKacParticleEmpMeasure ω (Fin.last L)) (G L)) =
    (measureEval (feynmanKacParticleEmpMeasure ω (Fin.last L)) (G L) *
      ∏ p : Fin L,
        measureEval (feynmanKacParticleEmpMeasure ω p.castSucc) (G p.val)) * _
  ring

/-- Normalization of `feynmanKacParticleUnnorm` at constant `1` along `feynmanKacParticleSnocEquiv`
for positive sample size $N_{L+1} \ge 1$. -/
theorem feynmanKacParticleUnnorm_snoc_one {L : ℕ} (hN1 : 0 < N (L + 1))
    (ω : FeynmanKacParticleTraj E N L) (xNext : Fin (N (L + 1)) → E (L + 1)) :
    feynmanKacParticleUnnorm G (feynmanKacParticleSnocEquiv E N L (ω, xNext))
      (Fin.last (L + 1)) (fun _ ↦ 1) = feynmanKacParticleUnnorm G ω (Fin.last L) (G L) := by
  have : Nonempty (Fin (N (L + 1))) := Fin.pos_iff_nonempty.mp hN1
  have : IsProbabilityMeasure
    (TauCeti.Probability.empiricalFiniteMeasure xNext : Measure (E (L + 1))) := inferInstance
  have h1 : measureEval
      (TauCeti.Probability.empiricalFiniteMeasure xNext : Measure (E (L + 1)))
      (fun _ ↦ (1 : ℝ)) = 1 :=
    measureEval_const (TauCeti.Probability.empiricalFiniteMeasure xNext : Measure (E (L + 1))) 1
  rw [feynmanKacParticleUnnorm_snoc]
  change feynmanKacParticleUnnorm G ω (Fin.last L) (G L) *
    measureEval (TauCeti.Probability.empiricalFiniteMeasure xNext : Measure (E (L + 1)))
      (fun _ ↦ 1) = _
  rw [h1, mul_one]

/-- Normalization of `feynmanKacParticleUnnorm` at horizon $0$ on constant `1` when $N_0 \ge 1$. -/
theorem feynmanKacParticleUnnorm_zero_one_eq {x : FeynmanKacParticleTraj E N 0}
    (hN0 : 0 < N 0) : feynmanKacParticleUnnorm G x (Fin.last 0) (fun _ ↦ 1) = 1 := by
  have : Nonempty (Fin (N 0)) := Fin.pos_iff_nonempty.mp hN0
  rw [feynmanKacParticleUnnorm_apply, feynmanKacParticleEmpMeasure_apply]
  let x0 : Fin (N 0) → E 0 := x (Fin.last 0)
  have : IsProbabilityMeasure
    (TauCeti.Probability.empiricalFiniteMeasure x0 : Measure (E 0)) := inferInstance
  have h1 : measureEval (TauCeti.Probability.empiricalFiniteMeasure x0 : Measure (E 0))
      (fun _ ↦ (1 : ℝ)) = 1 :=
    measureEval_const (TauCeti.Probability.empiricalFiniteMeasure x0 : Measure (E 0)) 1
  change measureEval (TauCeti.Probability.empiricalFiniteMeasure x0 : Measure (E 0))
      (fun _ ↦ (1 : ℝ)) * _ = 1
  rw [h1, one_mul]
  exact Finset.prod_empty

/-- One-step selection-mutation cancellation identity connecting $\gamma_L^N(G_L)\,\nu_L(f)$ to
$\gamma_L^N(Q_{L, L+1}(f))$ on both survival and extinction events. -/
theorem feynmanKacParticleUnnorm_stepOne_mul_eval_eq (hM : ∀ t, IsMarkovKernel (M t))
    (hG_bm : ∀ t, IsBoundedMeasurable (G t)) (hG_nonneg : ∀ t x, 0 ≤ G t x)
    {L : ℕ} (hNL : 0 < N L) (μFallback : Measure (E (L + 1))) (ω : FeynmanKacParticleTraj E N L)
    {f : E (L + 1) → ℝ} (hf : IsBoundedMeasurable f) :
    feynmanKacParticleUnnorm G ω (Fin.last L) (G L) *
        measureEval (feynmanKacParticleStepOne (M L) (G L) μFallback (N L) (ω (Fin.last L))) f =
      feynmanKacParticleUnnorm G ω (Fin.last L)
        (feynmanKacBackwardPotentialOp M G L (L + 1) f) := by
  have := hM L
  let xL : Fin (N L) → E L := ω (Fin.last L)
  let νL : Measure (E L) := (TauCeti.Probability.empiricalFiniteMeasure xL : Measure (E L))
  by_cases hpos : 0 < measureEval νL (G L)
  · rw [show ω (Fin.last L) = xL from rfl,
      feynmanKacParticleStepOne_of_pos (M L) (hG_bm L).measurable μFallback hpos,
      feynmanKacStep_def]
    have : IsProbabilityMeasure (boltzmannGibbs (G L) νL) :=
      isProbabilityMeasure_boltzmannGibbs (hG_nonneg L) (hG_bm L).integrable_finite hpos
    rw [measureEval_bind hf.integrable_finite,
      measureEval_boltzmannGibbs (hG_bm L).measurable (hG_nonneg L) hpos,
      feynmanKacParticleUnnorm_apply, feynmanKacParticleUnnorm_apply,
      feynmanKacBackwardPotentialOp_of_lt M G (Nat.lt_succ_self L)]
    simp only [feynmanKacBackwardPotentialOp_self, feynmanKacParticleEmpMeasure_apply]
    change (measureEval νL (G L) * _) * (measureEval νL _ / measureEval νL (G L)) =
      measureEval νL _ * _
    field_simp [hpos.ne']
  · have hNLR : (0 : ℝ) < N L := Nat.cast_pos.mpr hNL
    have hevalG := measureEval_empiricalFiniteMeasure (hG_bm L).measurable xL
    have hsum0 : ∑ i : Fin (N L), G L (xL i) = 0 := by
      have hle0 : ∑ i : Fin (N L), G L (xL i) ≤ 0 := by
        have h := mul_nonpos_of_nonneg_of_nonpos hNLR.le (hevalG ▸ not_lt.mp hpos)
        rwa [← mul_assoc, mul_inv_cancel₀ hNLR.ne', one_mul] at h
      exact le_antisymm hle0 (Finset.sum_nonneg fun i _ ↦ hG_nonneg L (xL i))
    have hGi0 : ∀ i : Fin (N L), G L (xL i) = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hG_nonneg L (xL j)).mp hsum0 i
        (Finset.mem_univ i)
    have hGL0 : measureEval νL (G L) = 0 := by rw [hevalG, hsum0, mul_zero]
    have hQ0 : measureEval νL (feynmanKacBackwardPotentialOp M G L (L + 1) f) = 0 := by
      rw [measureEval_empiricalFiniteMeasure
        (isBoundedMeasurable_feynmanKacBackwardPotentialOp hM hG_bm L (L + 1) hf).measurable xL]
      simp [feynmanKacBackwardPotentialOp_of_lt M G (Nat.lt_succ_self L), hGi0]
    rw [feynmanKacParticleUnnorm_apply, feynmanKacParticleUnnorm_apply]
    simp only [feynmanKacParticleEmpMeasure_apply]
    change (measureEval νL (G L) * _) * _ =
      measureEval νL (feynmanKacBackwardPotentialOp M G L (L + 1) f) * _
    simp only [hGL0, hQ0, zero_mul]

/-- Exact martingale unbiasedness $\mathbb{E}[\gamma_\ell^N(f)] = \gamma_\ell(f)$ for nonnegative
bounded measurable potentials and positive sample sizes $N_p \ge 1$ ($0 \le p \le \ell$). -/
theorem integral_feynmanKacParticleUnnorm_eq [IsProbabilityMeasure η₀]
    (hM : ∀ t, IsMarkovKernel (M t)) (hG_bm : ∀ t, IsBoundedMeasurable (G t))
    (hG_nonneg : ∀ t x, 0 ≤ G t x) {ℓ : ℕ} (hN : ∀ p ≤ ℓ, 0 < N p)
    {f : E ℓ → ℝ} (hf : IsBoundedMeasurable f) :
    ∫ ω, feynmanKacParticleUnnorm G ω (Fin.last ℓ) f
      ∂feynmanKacParticleMeasure η₀ M G N ℓ = measureEval (feynmanKacUnnormFlow η₀ M G ℓ) f := by
  induction ℓ with
  | zero =>
    rw [feynmanKacParticleMeasure_zero, integral_map_equiv]
    have hc : (fun x : Fin (N 0) → E 0 ↦
        feynmanKacParticleUnnorm G (feynmanKacParticleZeroEquiv E N x) (Fin.last 0) f) =
        fun x ↦ measureEval (TauCeti.Probability.empiricalFiniteMeasure x : Measure (E 0)) f := by
      ext x; simp [Fin.last]
    rw [hc, integral_empiricalFiniteMeasure_pi η₀ (hN 0 le_rfl) hf, feynmanKacUnnormFlow_zero]
  | succ L ih =>
    have hG_meas : ∀ t, Measurable (G t) := fun t ↦ (hG_bm t).measurable
    have := isProbabilityMeasure_feynmanKacParticleMeasure (η₀ := η₀) (N := N)
      hM hG_meas hG_nonneg (L + 1)
    have hint := (isBoundedMeasurable_feynmanKacParticleUnnorm (N := N) hG_bm
      (Fin.last (L + 1)) hf).integrable_finite (μ := feynmanKacParticleMeasure η₀ M G N (L + 1))
    rw [integral_feynmanKacParticleMeasure_succ hM hG_meas hG_nonneg L hint]
    have hinner : ∀ ω : FeynmanKacParticleTraj E N L,
        (∫ xNext, feynmanKacParticleUnnorm G (feynmanKacParticleSnocEquiv E N L (ω, xNext))
            (Fin.last (L + 1)) f
          ∂feynmanKacParticleStepKernel (M L) (G L)
            (feynmanKacCompKernel M 0 (L + 1) ∘ₘ η₀) (N L) (N (L + 1)) (ω (Fin.last L))) =
          feynmanKacParticleUnnorm G ω (Fin.last L)
            (feynmanKacBackwardPotentialOp M G L (L + 1) f) := fun ω ↦ by
      have := hM L; have := isProbabilityMeasure_fallback (η₀ := η₀) hM (L + 1)
      have := isMarkovKernel_feynmanKacParticleStepOne (M L) (hG_meas L) (hG_nonneg L)
        (feynmanKacCompKernel M 0 (L + 1) ∘ₘ η₀) (N L)
      simp_rw [feynmanKacParticleUnnorm_snoc]
      rw [feynmanKacParticleStepKernel_apply (M L) (hG_meas L) (hG_nonneg L),
        integral_const_mul, integral_empiricalFiniteMeasure_pi _ (hN (L + 1) le_rfl) hf]
      exact feynmanKacParticleUnnorm_stepOne_mul_eval_eq hM hG_bm hG_nonneg
        (hN L (Nat.le_succ L)) _ ω hf
    simp_rw [hinner]
    have hQbm := isBoundedMeasurable_feynmanKacBackwardPotentialOp hM hG_bm L (L + 1) hf
    rw [ih (fun p hp ↦ hN p (Nat.le_succ_of_le hp)) hQbm,
      measureEval_unnormFlow_feynmanKacBackwardPotentialOp hM hG_bm hG_nonneg (Nat.le_succ L) hf]

end TrajectoryAlgebra
end UnbiasedAndOrthogonalL2

end ProbabilityTheory
