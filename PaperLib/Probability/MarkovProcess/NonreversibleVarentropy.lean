/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MixingCutoff.ContinuousChain

/-!
# Non-Reversible Varentropy Mixing-Window Bounds and Cutoff Criteria

Extends the single-trajectory non-reversible bounds of
`PaperLib.Probability.MixingCutoff.ContinuousChain` to **worst-case** continuous-time
total-variation mixing (`Matrix.ctmcMaxTvDist`), worst-case relative varentropy
(`ProbabilityTheory.ctmcMaxRelVarentropy`), mixing-time window bounds (`Matrix.ctmcMixingTime`),
and a non-reversible varentropy cutoff criterion (`ProbabilityTheory.HasContCutoff`) for arbitrary
finite-state Markov kernels $\kappa$ admitting a strictly positive invariant probability measure
$\pi$, together with finite-measure adjoint semigroup identities and a directed $3$-cycle witness.

## Main declarations

* `ProbabilityTheory.Kernel.Invariant.mul_toMatrix_pow_timeReversed`,
  `ProbabilityTheory.Kernel.Invariant.mul_exp_smul_rateOneGenerator_mulVec_timeReversed`,
  `ProbabilityTheory.stationaryMean_poissonSemigroup_timeReversed`: $k$-step flux duality,
  adjoint matrix-vector identity, and $\pi$-mean preservation.
* `ProbabilityTheory.ctmcMaxTvDist_le_exp_of_spectralGap_pos_of_invariant`,
  `ProbabilityTheory.tendsto_ctmcMaxTvDist_zero_of_spectralGap_pos_of_invariant`,
  `ProbabilityTheory.exists_ctmcMaxTvDist_le_of_spectralGap_pos_of_invariant`: non-reversible
  worst-case exponential mixing bound and convergence.
* `ProbabilityTheory.ctmcMaxRelVarentropy`, `ProbabilityTheory.ctmcMaxRelVarentropy_def`,
  `ProbabilityTheory.ctmcMaxRelVarentropy_nonneg`,
  `ProbabilityTheory.ctmcMaxRelVarentropy_eq_zero_of_isEmpty`,
  `ProbabilityTheory.bddAbove_ctmcMaxRelVarentropy_set`,
  `ProbabilityTheory.relVarentropy_ctmcRowMeasure_le_ctmcMaxRelVarentropy`,
  `ProbabilityTheory.ctmcMaxRelVarentropy_eq_sup'`: worst-case relative varentropy.
* `ProbabilityTheory.ctmcMixingTime_sub_le_of_ctmcMaxRelVarentropy`,
  `ProbabilityTheory.ctmcMixingTime_sub_le_two_div_sq_of_ctmcMaxRelVarentropy`,
  `ProbabilityTheory.hasContCutoff_of_mixingTime_div_relaxationTime_ctmcMaxRelVarentropy`:
  non-reversible, non-transitive Salez bounds and varentropy cutoff criterion.
* `ProbabilityTheory.not_isReversible_cycleKernel_three_uniformOn`,
  `ProbabilityTheory.spectralGap_cycleKernel_three_uniformOn`,
  `ProbabilityTheory.spectralGap_pos_cycleKernel_three_uniformOn`,
  `ProbabilityTheory.ctmcMixingTime_sub_le_cycleKernel_three`: directed $3$-cycle witness.

## References

* Kazuki Okamura, *Cutoff on non-negatively curved chains without symmetric support condition*,
  arXiv:2609.28518 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal Matrix Topology ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Adjoint semigroup density propagation and non-reversible $L^2(\pi)$ contraction -/

section AdjointDensityPropagation

variable {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

omit [Fintype S] [DiscreteMeasurableSpace S] in
private lemma Kernel.Invariant.measureReal_mul_timeReversed_apply_singleton
    [Countable S] [MeasurableSingletonClass S] {κ : Kernel S S}
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) (x y : S) :
    π.real {x} * ((κ.timeReversed π) x).real {y} = π.real {y} * (κ y).real {x} := by
  simpa only [Measure.real_def, ENNReal.toReal_mul] using
    congrArg ENNReal.toReal (hπ.mul_timeReversed_apply_singleton x y)

omit [Fintype S] [DiscreteMeasurableSpace S] in
private lemma Kernel.toMatrix_real_eq {κ : Kernel S S} (x y : S) :
    ((κ.toMatrix x y : ℝ≥0) : ℝ) = (κ x).real {y} := by
  rw [Kernel.toMatrix_apply, Measure.real_def]; rfl

/-- **$k$-step matrix flux duality**: for any finite-state kernel $\kappa$ with finite invariant
measure $\pi$, the $k$-step transition matrices satisfy
$\pi(\{y\})\,((P^{*,\pi})^k)_{y, x} = \pi(\{x\})\,(P^k)_{x, y}$. -/
theorem Kernel.Invariant.mul_toMatrix_pow_timeReversed [DecidableEq S]
    {κ : Kernel S S} {π : Measure S} [IsFiniteMeasure π]
    (hπ : κ.Invariant π) (k : ℕ) (x y : S) :
    π.real {y} * (((κ.timeReversed π).toMatrix ^ k) y x : ℝ) =
      π.real {x} * ((κ.toMatrix ^ k) x y : ℝ) := by
  induction k generalizing x y with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]; by_cases hxy : x = y <;> simp [hxy, Ne.symm]
  | succ k ih =>
    rw [pow_succ', pow_succ, Matrix.mul_apply, Matrix.mul_apply,
      NNReal.coe_sum, NNReal.coe_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [NNReal.coe_mul, NNReal.coe_mul]
    have h1 : π.real {y} * (((κ.timeReversed π).toMatrix y z : ℝ≥0) : ℝ) =
        π.real {z} * ((κ.toMatrix z y : ℝ≥0) : ℝ) := by
      rw [Kernel.toMatrix_real_eq, Kernel.toMatrix_real_eq]
      exact hπ.measureReal_mul_timeReversed_apply_singleton y z
    linear_combination (((κ.timeReversed π).toMatrix ^ k) z x : ℝ) * h1 +
      ((κ.toMatrix z y : ℝ≥0) : ℝ) * ih x z

omit [DiscreteMeasurableSpace S] in
private lemma uniformizedChain_rateOneGenerator_pow_eq [DecidableEq S]
    (η : Kernel S S) (n : ℕ) (a b : S) :
    (Matrix.uniformizedChain (rateOneGenerator η) 1 ^ n) a b = ((η.toMatrix ^ n) a b : ℝ) := by
  have hunif : Matrix.uniformizedChain (rateOneGenerator η) 1 = η.toMatrix.map NNReal.toReal := by
    ext i j
    rw [Matrix.uniformizedChain_apply, rateOneGenerator_apply, Matrix.map_apply,
      Kernel.toMatrix_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, inv_one, one_mul, add_sub_cancel, Measure.real_def]; rfl
    · rw [Matrix.one_apply_ne hij, sub_zero, zero_add, inv_one, one_mul, Measure.real_def]; rfl
  have hmap_pow : (η.toMatrix.map NNReal.toReal) ^ n = (η.toMatrix ^ n).map NNReal.toReal := by
    induction n with
    | zero => ext i j; by_cases hij : i = j <;> simp [hij]
    | succ k ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]
  rw [hunif, hmap_pow, Matrix.map_apply]

private lemma Kernel.Invariant.mul_exp_smul_rateOneGenerator_apply [DecidableEq S]
    {κ : Kernel S S} {π : Measure S} [IsFiniteMeasure π]
    (hπ : κ.Invariant π) (s : ℝ) (x y : S) :
    π.real {y} * NormedSpace.exp (s • rateOneGenerator (κ.timeReversed π)) y x =
      π.real {x} * NormedSpace.exp (s • rateOneGenerator κ) x y := by
  have hsum_rev := (Matrix.hasSum_exp_smul_uniformizedChain_apply
    (rateOneGenerator (κ.timeReversed π)) (by norm_num : (1 : ℝ) ≠ 0) s y x).mul_left
    (π.real {y})
  have hsum_fwd := (Matrix.hasSum_exp_smul_uniformizedChain_apply
    (rateOneGenerator κ) (by norm_num : (1 : ℝ) ≠ 0) s x y).mul_left (π.real {x})
  simp only [one_mul] at hsum_rev hsum_fwd
  refine hsum_rev.unique (hsum_fwd.congr_fun fun n ↦ ?_)
  rw [uniformizedChain_rateOneGenerator_pow_eq, uniformizedChain_rateOneGenerator_pow_eq]
  linear_combination (Real.exp (-s) * (s ^ n / (n.factorial : ℝ))) *
    hπ.mul_toMatrix_pow_timeReversed n x y

/-- **Adjoint semigroup matrix-vector identity**: for any finite-state kernel $\kappa$ with finite
invariant measure $\pi$ and any observable $h : S \to \mathbb{R}$,
$\pi(\{y\})\,(\exp(s Q^{*,\pi}) h)(y) = \bigl((\pi \cdot h) \exp(s Q)\bigr)(y)$. -/
theorem Kernel.Invariant.mul_exp_smul_rateOneGenerator_mulVec_timeReversed [DecidableEq S]
    {κ : Kernel S S} {π : Measure S} [IsFiniteMeasure π]
    (hπ : κ.Invariant π) (s : ℝ) (h : S → ℝ) (y : S) :
    π.real {y} * (NormedSpace.exp (s • rateOneGenerator (κ.timeReversed π)) *ᵥ h) y =
      ((fun x ↦ π.real {x} * h x) ᵥ* NormedSpace.exp (s • rateOneGenerator κ)) y := by
  rw [Matrix.mulVec, Matrix.vecMul, dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  linear_combination h x * hπ.mul_exp_smul_rateOneGenerator_apply s x y

/-- **Invariance of the stationary mean under the time-reversed Poisson semigroup**:
$\mathbb{E}_\pi[\mathcal{P}_s^{*,\pi} u] = \mathbb{E}_\pi[u]$ for all $s \in \mathbb{R}$ and
$u : S \to \mathbb{R}$. -/
theorem stationaryMean_poissonSemigroup_timeReversed {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) (s : ℝ) (u : S → ℝ) :
    Kernel.stationaryMean π (poissonSemigroup (κ.timeReversed π) s u) =
      Kernel.stationaryMean π u := by
  classical
  have := hπ.isMarkovKernel_timeReversed
  have hQ := isMarkovGenerator_toMatrix_sub_one κ
  rw [Kernel.stationaryMean_def, Kernel.stationaryMean_def]
  have hpt : ∀ y : S, π.real {y} * poissonSemigroup (κ.timeReversed π) s u y =
      ((fun x ↦ π.real {x} * u x) ᵥ* NormedSpace.exp (s • rateOneGenerator κ)) y := fun y ↦ by
    rw [poissonSemigroup_eq_mulVec_exp (κ.timeReversed π) s u,
      hπ.mul_exp_smul_rateOneGenerator_mulVec_timeReversed s u y]
  simp_rw [hpt, Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.mul_sum, Matrix.sum_exp_smul_row_eq_one hQ.row_sum s, mul_one]

private lemma nonempty_of_isProb {T : Type*} [MeasurableSpace T] (π : Measure T)
    [IsProbabilityMeasure π] : Nonempty T := by
  by_contra h
  have h1 := probReal_univ (μ := π)
  rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), measureReal_empty] at h1; norm_num at h1

/-- **Non-reversible worst-case exponential mixing bound** from positive spectral gap. -/
theorem ctmcMaxTvDist_le_exp_of_spectralGap_pos_of_invariant [DecidableEq S]
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hπ_pos : ∀ x : S, 0 < π.real {x}) {t : ℝ} (ht : 0 ≤ t) :
    (rateOneGenerator κ).ctmcMaxTvDist (fun x ↦ π.real {x}) t ≤
      (1 / 2 : ℝ) * Real.exp (-(κ.spectralGap π) * t) *
        Real.sqrt (Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr (by
            by_contra h; have h1 := probReal_univ (μ := π)
            rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), measureReal_empty] at h1
            norm_num at h1))
          (fun x : S ↦ (1 - π.real {x}) / π.real {x})) := by
  have : Nonempty S := nonempty_of_isProb π
  rw [Matrix.ctmcMaxTvDist_eq_sup']
  refine Finset.sup'_le _ _ fun x _ ↦ ?_
  have hrow : NormedSpace.exp (t • rateOneGenerator κ) x =
      (Pi.single x (1 : ℝ) : S → ℝ) ᵥ* NormedSpace.exp (t • rateOneGenerator κ) := by
    ext y; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  rw [hrow]
  refine (tvDistVec_vecMul_exp_smul_le_of_invariant hπ hπ_pos
    (isProbDist_pi_single x) ht).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by
      positivity))
  have hmean : (∑ y : S, π.real {y} * ((Pi.single x (1 : ℝ) : S → ℝ) y / π.real {y})) = 1 := by
    rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [hyx]) (by simp), Pi.single_eq_same,
      mul_div_cancel₀ _ (hπ_pos x).ne']
  have hsq : (∑ y : S, π.real {y} * ((Pi.single x (1 : ℝ) : S → ℝ) y / π.real {y}) *
      ((Pi.single x (1 : ℝ) : S → ℝ) y / π.real {y})) = (π.real {x})⁻¹ := by
    rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [hyx]) (by simp), Pi.single_eq_same]
    simp [mul_inv_cancel₀ (hπ_pos x).ne']
  have hvar : Kernel.stationaryVar π (fun y ↦ (Pi.single x (1 : ℝ) : S → ℝ) y / π.real {y}) =
      (1 - π.real {x}) / π.real {x} := by
    rw [Kernel.stationaryVar_eq_sub_sq_mean, Kernel.stationaryInner_def, Kernel.stationaryMean_def,
      hmean, hsq]; field_simp [(hπ_pos x).ne']
  exact hvar.le.trans (Finset.le_sup' (fun z : S ↦ (1 - π.real {z}) / π.real {z})
    (Finset.mem_univ x))

/-- Every finite-state CTMC with a strictly positive invariant probability measure and strictly
positive spectral gap mixes to $0$ in total variation as $t \to \infty$ (without reversibility). -/
theorem tendsto_ctmcMaxTvDist_zero_of_spectralGap_pos_of_invariant [DecidableEq S]
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hπ_pos : ∀ x : S, 0 < π.real {x}) (hγ : 0 < κ.spectralGap π) :
    Tendsto ((rateOneGenerator κ).ctmcMaxTvDist (fun x ↦ π.real {x})) atTop (𝓝 0) := by
  have : Nonempty S := nonempty_of_isProb π
  set C := (1 / 2 : ℝ) *
    Real.sqrt (Finset.univ.sup' Finset.univ_nonempty (fun x : S ↦ (1 - π.real {x}) / π.real {x}))
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(κ.spectralGap π) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ) tendsto_id)
  have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (-(κ.spectralGap π) * t)) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := C)).mul hexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun t ↦ Matrix.ctmcMaxTvDist_nonneg _ _ _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (ctmcMaxTvDist_le_exp_of_spectralGap_pos_of_invariant hπ hπ_pos ht).trans_eq (by ring)

/-- For every $\varepsilon > 0$, a finite-state CTMC with strictly positive invariant probability
measure and strictly positive spectral gap attains total-variation distance $\le \varepsilon$ in
finite time (without reversibility). -/
theorem exists_ctmcMaxTvDist_le_of_spectralGap_pos_of_invariant [DecidableEq S]
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hπ_pos : ∀ x : S, 0 < π.real {x}) (hγ : 0 < κ.spectralGap π)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 ≤ t ∧ (rateOneGenerator κ).ctmcMaxTvDist (fun x ↦ π.real {x}) t ≤ ε := by
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp
    (tendsto_ctmcMaxTvDist_zero_of_spectralGap_pos_of_invariant hπ hπ_pos hγ)) ε hε
  refine ⟨max T 0, le_max_right T 0, ?_⟩
  simpa [Real.dist_eq, abs_of_nonneg
    (Matrix.ctmcMaxTvDist_nonneg (rateOneGenerator κ) (fun x ↦ π.real {x}) (max T 0))] using
    (hT (max T 0) (le_max_left T 0)).le

end AdjointDensityPropagation

/-! ### 2. Worst-case relative varentropy, Salez's Theorem 5, and non-reversible cutoff -/

section NonreversibleSalez

variable {S : Type*}

/-- Worst-case continuous-time relative varentropy at time $t$ across all initial states $o \in S$:
$\sup_{o \in S} \mathrm{relVarentropy}(e^{t Q}_o, \pi)$ (returning $0$ when $S$ is empty). -/
noncomputable def ctmcMaxRelVarentropy [Fintype S] [DecidableEq S] [MeasurableSpace S]
    (Q : Matrix S S ℝ) (π : Measure S) (t : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ o : S, r = InformationTheory.relVarentropy (ctmcRowMeasure Q o t) π}

/-- Definitional unfolding of `ProbabilityTheory.ctmcMaxRelVarentropy`. -/
lemma ctmcMaxRelVarentropy_def [Fintype S] [DecidableEq S] [MeasurableSpace S]
    (Q : Matrix S S ℝ) (π : Measure S) (t : ℝ) :
    ctmcMaxRelVarentropy Q π t =
      sSup {r : ℝ | ∃ o : S, r = InformationTheory.relVarentropy (ctmcRowMeasure Q o t) π} := by
  rfl

/-- `ProbabilityTheory.ctmcMaxRelVarentropy` is always nonnegative (including when $S$ is empty).
-/
@[simp]
lemma ctmcMaxRelVarentropy_nonneg [Fintype S] [DecidableEq S] [MeasurableSpace S]
    (Q : Matrix S S ℝ) (π : Measure S) (t : ℝ) :
    0 ≤ ctmcMaxRelVarentropy Q π t :=
  Real.sSup_nonneg fun _ ⟨_, hr⟩ ↦ hr ▸ InformationTheory.relVarentropy_nonneg _ _

/-- On an empty state space, `ProbabilityTheory.ctmcMaxRelVarentropy` vanishes. -/
lemma ctmcMaxRelVarentropy_eq_zero_of_isEmpty [Fintype S] [IsEmpty S] [DecidableEq S]
    [MeasurableSpace S] (Q : Matrix S S ℝ) (π : Measure S) (t : ℝ) :
    ctmcMaxRelVarentropy Q π t = 0 := by
  rw [ctmcMaxRelVarentropy_def, show {r : ℝ | ∃ o : S,
    r = InformationTheory.relVarentropy (ctmcRowMeasure Q o t) π} = ∅ from by ext r; simp,
    Real.sSup_empty]

/-- Boundedness above of the set defining `ProbabilityTheory.ctmcMaxRelVarentropy`. -/
theorem bddAbove_ctmcMaxRelVarentropy_set [Fintype S] [DecidableEq S] [MeasurableSpace S]
    (Q : Matrix S S ℝ) (π : Measure S) (t : ℝ) :
    BddAbove {r : ℝ | ∃ o : S, r = InformationTheory.relVarentropy (ctmcRowMeasure Q o t) π} :=
  (show {r : ℝ | ∃ o : S, r = InformationTheory.relVarentropy (ctmcRowMeasure Q o t) π} =
      Set.range fun o : S ↦ InformationTheory.relVarentropy (ctmcRowMeasure Q o t) π from by
    ext r; simp [eq_comm]) ▸ (Set.finite_range _).bddAbove

/-- Every initial state $o \in S$ satisfies
$\mathrm{relVarentropy}(e^{t Q}_o, \pi) \le \mathrm{ctmcMaxRelVarentropy}(Q, \pi, t)$. -/
theorem relVarentropy_ctmcRowMeasure_le_ctmcMaxRelVarentropy
    [Fintype S] [DecidableEq S] [MeasurableSpace S]
    (Q : Matrix S S ℝ) (π : Measure S) (t : ℝ) (o : S) :
    InformationTheory.relVarentropy (ctmcRowMeasure Q o t) π ≤ ctmcMaxRelVarentropy Q π t :=
  le_csSup (bddAbove_ctmcMaxRelVarentropy_set Q π t) ⟨o, rfl⟩

/-- On a nonempty finite state space, `ProbabilityTheory.ctmcMaxRelVarentropy` equals the finite
maximum over $o \in S$. -/
theorem ctmcMaxRelVarentropy_eq_sup' [Fintype S] [Nonempty S] [DecidableEq S] [MeasurableSpace S]
    (Q : Matrix S S ℝ) (π : Measure S) (t : ℝ) :
    ctmcMaxRelVarentropy Q π t = Finset.univ.sup' Finset.univ_nonempty
      (fun o : S ↦ InformationTheory.relVarentropy (ctmcRowMeasure Q o t) π) :=
  le_antisymm (Real.sSup_le (fun _ ⟨o, hr⟩ ↦ hr ▸ Finset.le_sup'
    (fun z : S ↦ InformationTheory.relVarentropy (ctmcRowMeasure Q z t) π) (Finset.mem_univ o))
    (Finset.le_sup'_of_le (fun z : S ↦ InformationTheory.relVarentropy (ctmcRowMeasure Q z t) π)
      (Finset.mem_univ (Classical.arbitrary S)) (InformationTheory.relVarentropy_nonneg _ _)))
    (Finset.sup'_le _ _ fun o _ ↦ relVarentropy_ctmcRowMeasure_le_ctmcMaxRelVarentropy Q π t o)

variable [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- **General finite-state mixing-time window bound from worst-case relative varentropy**: for
every finite-state Markov kernel $\kappa$ with strictly positive invariant probability measure
$\pi$, spectral gap $\gamma(\kappa, \pi) > 0$, and $0 < \varepsilon < 1$, writing
$t_1 = t_{\mathrm{mix}}(1 - \varepsilon)$,
$$t_{\mathrm{mix}}(\varepsilon) - t_1 \le \frac{1}{\gamma(\kappa, \pi)}
  \left(\frac{1}{2}\log\left(\frac{2}{\varepsilon}\right)
  + \log\left(\frac{1}{\varepsilon}\right)
  + \sqrt{\frac{2\,\mathrm{ctmcMaxRelVarentropy}(Q, \pi, t_1)}{\varepsilon}}\right)$$
with neither reversibility nor transitivity assumed. -/
theorem ctmcMixingTime_sub_le_of_ctmcMaxRelVarentropy [DecidableEq S]
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hπ_pos : ∀ x : S, 0 < π.real {x})
    (hγ : 0 < κ.spectralGap π) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    let Q := rateOneGenerator κ
    let πVec : S → ℝ := fun x ↦ π.real {x}
    let t₁ := Q.ctmcMixingTime πVec (1 - ε)
    Q.ctmcMixingTime πVec ε - t₁ ≤
      (1 / κ.spectralGap π) *
        ((1 / 2 : ℝ) * Real.log (2 / ε) + Real.log (1 / ε) +
          Real.sqrt (2 * ctmcMaxRelVarentropy Q π t₁ / ε)) := by
  intro Q πVec t₁
  have : Nonempty S := nonempty_of_isProb π
  have hQ := isMarkovGenerator_toMatrix_sub_one κ
  have ht₁_nn : 0 ≤ t₁ := Matrix.ctmcMixingTime_nonneg Q πVec (1 - ε)
  have hmix_1ε : ∃ s : ℝ, 0 ≤ s ∧ Q.ctmcMaxTvDist πVec s ≤ 1 - ε :=
    exists_ctmcMaxTvDist_le_of_spectralGap_pos_of_invariant hπ hπ_pos hγ (sub_pos.mpr hε₁)
  set s := (1 / κ.spectralGap π) * ((1 / 2 : ℝ) * Real.log (2 / ε) + Real.log (1 / ε) +
    Real.sqrt (2 * ctmcMaxRelVarentropy Q π t₁ / ε))
  have hs_nn : 0 ≤ s := by
    have hlog2 : 0 < Real.log (2 / ε) := Real.log_pos ((one_lt_div hε₀).2 (by linarith))
    have hlog1 : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε₀).2 hε₁)
    dsimp only [s]; positivity
  have hmax_add : Q.ctmcMaxTvDist πVec (t₁ + s) ≤ ε := by
    rw [Matrix.ctmcMaxTvDist_eq_sup']
    refine Finset.sup'_le _ _ fun o _ ↦ ?_
    rw [show NormedSpace.exp ((t₁ + s) • Q) o =
        (Pi.single o (1 : ℝ) : S → ℝ) ᵥ* NormedSpace.exp ((t₁ + s) • Q) by
      ext y; simp [Matrix.vecMul, dotProduct, Pi.single_apply]]
    have htv_o : tvDistVec (Pi.single o (1 : ℝ) ᵥ* NormedSpace.exp (t₁ • Q)) πVec ≤ 1 - ε :=
      (Matrix.tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist Q πVec t₁ (isProbDist_pi_single o)).trans
        (Matrix.ctmcMaxTvDist_ctmcMixingTime_le hmix_1ε)
    have hmeas_eq :
        (Matrix.isProbDist_vecMul_exp_smul hQ ht₁_nn (isProbDist_pi_single o)).toPMF.toMeasure =
          ctmcRowMeasure Q o t₁ := by
      apply Measure.ext_iff_singleton.mpr; intro y
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), IsProbDist.toPMF_apply,
        ctmcRowMeasure_apply_singleton]
      congr 1; simp [Matrix.vecMul, dotProduct, Pi.single_apply, Q]
    have hrel_le := hmeas_eq ▸ relVarentropy_ctmcRowMeasure_le_ctmcMaxRelVarentropy Q π t₁ o
    exact tvDistVec_vecMul_exp_add_le_of_invariant hπ hπ_pos
      (isProbDist_pi_single o) ht₁_nn hε₀ hε₁ hγ htv_o
      (mul_le_mul_of_nonneg_left (by gcongr) (one_div_nonneg.2 hγ.le))
  linarith [Matrix.ctmcMixingTime_le_of_ctmcMaxTvDist_le (add_nonneg ht₁_nn hs_nn) hmax_add]

/-- **Salez (2024), Theorem 5 (polynomial $2/\varepsilon^2$ non-reversible mixing-window bound)**:
for any finite-state Markov kernel $\kappa$ with strictly positive invariant probability measure
$\pi$, spectral gap $\gamma(\kappa, \pi) > 0$, and $0 < \varepsilon < 1/2$, writing
$t_1 = t_{\mathrm{mix}}(1 - \varepsilon)$,
$$t_{\mathrm{mix}}(\varepsilon) - t_1 \le \frac{2}{\varepsilon^2\,\gamma(\kappa, \pi)}
  \left(1 + \sqrt{\mathrm{ctmcMaxRelVarentropy}(Q, \pi, t_1)}\right).$$ -/
theorem ctmcMixingTime_sub_le_two_div_sq_of_ctmcMaxRelVarentropy [DecidableEq S]
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (hπ_pos : ∀ x : S, 0 < π.real {x})
    (hγ : 0 < κ.spectralGap π) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    let Q := rateOneGenerator κ
    let πVec : S → ℝ := fun x ↦ π.real {x}
    let t₁ := Q.ctmcMixingTime πVec (1 - ε)
    Q.ctmcMixingTime πVec ε - t₁ ≤
      (2 / ε ^ 2) * (1 / κ.spectralGap π) * (1 + Real.sqrt (ctmcMaxRelVarentropy Q π t₁)) := by
  intro Q πVec t₁
  have hwin := ctmcMixingTime_sub_le_of_ctmcMaxRelVarentropy hπ hπ_pos hγ hε₀ (by linarith)
  set u : ℝ := 1 / ε
  have hu_gt : 2 < u := by rw [lt_div_iff₀ hε₀]; linarith
  have hlog2 : Real.log (2 / ε) ≤ 2 * u - 1 :=
    (Real.log_le_sub_one_of_pos (by positivity : 0 < 2 / ε)).trans_eq (by dsimp only [u]; ring)
  have hlog1 : Real.log (1 / ε) ≤ u - 1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / ε)
  have hlog_sum : (1 / 2 : ℝ) * Real.log (2 / ε) + Real.log (1 / ε) ≤ 2 / ε ^ 2 := by
    have hu_sq : u ≤ u ^ 2 := by nlinarith
    have h2 : 2 * u ^ 2 = 2 / ε ^ 2 := by dsimp only [u]; ring
    linarith
  have hsqrt_coeff : Real.sqrt (2 / ε) ≤ 2 / ε ^ 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hu2 : 1 ≤ u ^ 2 := by nlinarith
    have hu3 : u ≤ u ^ 3 := by nlinarith
    have hu4 : u ≤ u ^ 4 := by nlinarith
    rw [show 2 / ε = 2 * u by dsimp only [u]; ring,
      show (2 / ε ^ 2) ^ 2 = 4 * u ^ 4 by dsimp only [u]; ring]; linarith
  set V := ctmcMaxRelVarentropy Q π t₁
  have hsqrt_V : Real.sqrt (2 * V / ε) ≤ (2 / ε ^ 2) * Real.sqrt V := by
    rw [show 2 * V / ε = (2 / ε) * V by ring, Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right hsqrt_coeff (Real.sqrt_nonneg V)
  calc Q.ctmcMixingTime πVec ε - t₁
      ≤ (1 / κ.spectralGap π) *
          ((1 / 2 : ℝ) * Real.log (2 / ε) + Real.log (1 / ε) + Real.sqrt (2 * V / ε)) := hwin
    _ ≤ (1 / κ.spectralGap π) * ((2 / ε ^ 2) * (1 + Real.sqrt V)) :=
        mul_le_mul_of_nonneg_left (by linarith [hlog_sum, hsqrt_V]) (one_div_nonneg.2 hγ.le)
    _ = (2 / ε ^ 2) * (1 / κ.spectralGap π) * (1 + Real.sqrt V) := by ring

end NonreversibleSalez

section NonreversibleCutoff

/-- **Non-reversible varentropy cutoff criterion**: for any family $(\kappa_n, \pi_n)$ of
finite-state Markov kernels with strictly positive invariant probability measures $\pi_n$, spectral
gaps $\gamma_n > 0$ (relaxation times $t_{\mathrm{rel},n} = 1 / \gamma_n$), generators
$Q_n = \mathrm{rateOneGenerator}(\kappa_n)$, and uniform worst-case relative varentropy bounds
$V_n$ at $t_{\mathrm{mix}, n}(1 - \varepsilon)$ for $\varepsilon \in (0, 1/4]$, if
$$\frac{t_{\mathrm{mix}, n}(1/4)}{t_{\mathrm{rel}, n}\,(1 + \sqrt{V_n})} \longrightarrow \infty,$$
then the family exhibits continuous-time total-variation cutoff at scale $t_{\mathrm{mix}, n}(1/4)$
(with neither reversibility nor transitivity assumed). -/
theorem hasContCutoff_of_mixingTime_div_relaxationTime_ctmcMaxRelVarentropy
    {S : ℕ → Type*} [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, MeasurableSpace (S n)] [∀ n, DiscreteMeasurableSpace (S n)]
    (κ : ∀ n, Kernel (S n) (S n)) [∀ n, IsMarkovKernel (κ n)]
    (π : ∀ n, Measure (S n)) [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n, (κ n).Invariant (π n))
    (hπ_pos : ∀ n (x : S n), 0 < (π n).real {x})
    (hγ : ∀ n, 0 < (κ n).spectralGap (π n))
    (V : ℕ → ℝ)
    (hV : ∀ n (ε : ℝ), 0 < ε → ε ≤ 1 / 4 →
      ctmcMaxRelVarentropy (rateOneGenerator (κ n)) (π n)
        ((rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 - ε)) ≤ V n)
    (hratio : Tendsto (fun n ↦
      (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 / 4) /
        ((1 / (κ n).spectralGap (π n)) * (1 + Real.sqrt (V n)))) atTop atTop) :
    HasContCutoff
      (fun n t ↦ (rateOneGenerator (κ n)).ctmcMaxTvDist (fun x ↦ (π n).real {x}) t)
      (fun n ↦ (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 / 4)) := by
  let Q := fun n ↦ rateOneGenerator (κ n)
  let πVec := fun n (x : S n) ↦ (π n).real {x}
  let d := fun n (t : ℝ) ↦ (Q n).ctmcMaxTvDist (πVec n) t
  let t_mix := fun n (ε : ℝ) ↦ (Q n).ctmcMixingTime (πVec n) ε
  let W := fun n ↦ (1 / (κ n).spectralGap (π n)) * (1 + Real.sqrt (V n))
  have hπ_dist : ∀ n, IsProbDist (πVec n) := fun n ↦
    ⟨fun _ ↦ measureReal_nonneg, by simp [πVec, MeasureTheory.sum_measureReal_singleton]⟩
  have hW_ge : ∀ n, (1 / 2 : ℝ) ≤ W n := fun n ↦
    (mul_one (1 / 2 : ℝ)).symm.trans_le (mul_le_mul
      (one_div_le_one_div_of_le (hγ n) (hπ n).spectralGap_le_two)
      (by linarith [Real.sqrt_nonneg (V n)]) zero_le_one (one_div_nonneg.2 (hγ n).le))
  have ht_top : Tendsto (fun n ↦ t_mix n (1 / 4)) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) (hratio.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    have hW_pos : 0 < W n := lt_of_lt_of_le (by norm_num) (hW_ge n)
    exact (mul_le_mul_of_nonneg_right (hW_ge n)
      (div_nonneg (Matrix.ctmcMixingTime_nonneg _ _ _) hW_pos.le)).trans_eq
      (mul_div_cancel₀ _ hW_pos.ne')
  have hiff_n : ∀ n ε t, 0 < ε → ε < 1 → 0 ≤ t → (d n t ≤ ε ↔ t_mix n ε ≤ t) :=
    fun n _ _ hε₀ _ ht ↦ (Matrix.ctmcMixingTime_le_iff (isMarkovGenerator_toMatrix_sub_one (κ n))
      (vecMul_toMatrix_sub_one_eq_zero (hπ n))
      (exists_ctmcMaxTvDist_le_of_spectralGap_pos_of_invariant (hπ n) (hπ_pos n) (hγ n) hε₀)
      ht).symm
  refine hasContCutoff_of_window_ratio_tendsto_zero (t_mix := t_mix)
    (fun n t ht ↦ ⟨Matrix.ctmcMaxTvDist_nonneg _ _ _, Matrix.ctmcMaxTvDist_le_one
      (isMarkovGenerator_toMatrix_sub_one (κ n)) (hπ_dist n) ht⟩)
    (fun n ε ↦ Matrix.ctmcMixingTime_nonneg _ _ _) hiff_n ht_top fun ε hε₀ hε_le ↦ ?_
  let C : ℝ := 2 / ε ^ 2
  have hbound : ∀ᶠ n in atTop,
      (t_mix n ε - t_mix n (1 - ε)) / t_mix n (1 / 4) ≤ C / (t_mix n (1 / 4) / W n) := by
    filter_upwards [ht_top.eventually (eventually_gt_atTop 0)] with n htn
    have hwin_n := ctmcMixingTime_sub_le_two_div_sq_of_ctmcMaxRelVarentropy
      (hπ n) (hπ_pos n) (hγ n) hε₀ (hε_le.trans_lt (by norm_num))
    have hW_le : (1 / (κ n).spectralGap (π n)) *
          (1 + Real.sqrt (ctmcMaxRelVarentropy (Q n) (π n) (t_mix n (1 - ε)))) ≤ W n := by
      dsimp only [W]; gcongr; exacts [one_div_nonneg.2 (hγ n).le, hV n ε hε₀ hε_le]
    have hnum_le : t_mix n ε - t_mix n (1 - ε) ≤ C * W n :=
      (hwin_n.trans_eq (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left hW_le (by positivity))
    have hW_pos : 0 < W n := lt_of_lt_of_le (by norm_num) (hW_ge n)
    exact (div_le_div_of_nonneg_right hnum_le htn.le).trans_eq (by field_simp [htn.ne', hW_pos.ne'])
  have hzero_nn : ∀ᶠ n in atTop, 0 ≤ (t_mix n ε - t_mix n (1 - ε)) / t_mix n (1 / 4) := by
    filter_upwards [ht_top.eventually (eventually_gt_atTop 0)] with n htn
    have h1 := (hiff_n n ε (t_mix n ε) hε₀ (hε_le.trans_lt (by norm_num))
      (Matrix.ctmcMixingTime_nonneg _ _ _)).mpr le_rfl
    exact div_nonneg (sub_nonneg.mpr (Matrix.ctmcMixingTime_le_of_ctmcMaxTvDist_le
      (Matrix.ctmcMixingTime_nonneg _ _ _) (h1.trans (by linarith)))) htn.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop hratio) hzero_nn hbound

end NonreversibleCutoff

/-! ### 3. Concrete non-reversible witness: directed $3$-cycle on `Fin 3` -/

section NonreversibleWitness

private lemma uniformOn_fin_three_real_singleton (x : Fin 3) :
    (uniformOn (Set.univ : Set (Fin 3))).real {x} = 1 / 3 := by
  rw [Measure.real, uniformOn_univ, ENNReal.toReal_div,
    Measure.count_singleton' (measurableSet_singleton x),
    ENNReal.toReal_one, ENNReal.toReal_natCast, Fintype.card_fin, Nat.cast_ofNat]

private lemma cycleKernel_three_real_singleton (x y : Fin 3) :
    (TauCeti.Probability.cycleKernel 3 x).real {y} =
      if (x.val + 1) % 3 = y.val then 1 else 0 := by
  rw [Measure.real_def, TauCeti.Probability.cycleKernel_apply,
    Measure.dirac_apply' _ (measurableSet_singleton y)]
  fin_cases x <;> fin_cases y <;> simp [Set.indicator]

/-- **Non-reversibility of the directed $3$-cycle**: `TauCeti.Probability.cycleKernel 3` is not
reversible with respect to `uniformOn Set.univ`. -/
theorem not_isReversible_cycleKernel_three_uniformOn :
    ¬ (TauCeti.Probability.cycleKernel 3).IsReversible (uniformOn (Set.univ : Set (Fin 3))) := by
  intro hrev
  have hne := TauCeti.Probability.cycleKernel_three_timeReversed_uniformOn_ne
  exact hne.2.2 ((hne.2.1.isReversible_iff_timeReversed_eq fun x ↦ by
    rw [uniformOn_univ]; simp).mp hrev)

/-- **Exact spectral gap of the directed $3$-cycle**:
$\gamma(\mathrm{cycleKernel}(3), \mathrm{unif}(\mathrm{Fin}\ 3)) = 3 / 2$. -/
theorem spectralGap_cycleKernel_three_uniformOn :
    (TauCeti.Probability.cycleKernel 3).spectralGap
      (uniformOn (Set.univ : Set (Fin 3))) = 3 / 2 := by
  let κ := TauCeti.Probability.cycleKernel 3; let π : Measure (Fin 3) := uniformOn Set.univ
  have hinv : κ.Invariant π := TauCeti.Probability.cycleKernel_invariant_uniformOn 3
  have hE_eq : ∀ f : Fin 3 → ℝ, κ.dirichletEnergy π f = (3 / 2 : ℝ) * Kernel.stationaryVar π f := by
    intro f; rw [hinv.dirichletEnergy_eq_half_sum_sq_sub, Kernel.stationaryVar_eq_half_sum_sq_sub]
    dsimp only [κ, π]; simp only [Fin.sum_univ_three, uniformOn_fin_three_real_singleton,
      cycleKernel_three_real_singleton, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; ring
  have hne : {A : Set (Fin 3) | 0 < π.real A ∧ π.real A ≤ 1 / 2}.Nonempty :=
    ⟨{0}, by rw [uniformOn_fin_three_real_singleton]; norm_num,
      by rw [uniformOn_fin_three_real_singleton]; norm_num⟩
  obtain ⟨f₀, hf₀⟩ := (Kernel.exists_stationaryVar_pos_iff_nonempty_cut π).mpr hne
  refine le_antisymm ?_ ?_
  · have hpoinc := hinv.isPoincareConstant_spectralGap f₀
    rw [hE_eq f₀] at hpoinc; exact le_of_mul_le_mul_right hpoinc hf₀
  · rw [hinv.le_spectralGap_iff_isPoincareConstant ⟨f₀, hf₀⟩, Kernel.isPoincareConstant_iff]
    intro f; rw [hE_eq f]

/-- **Spectral-gap positivity for the directed $3$-cycle**:
$\gamma(\mathrm{cycleKernel}(3), \mathrm{unif}(\mathrm{Fin}\ 3)) > 0$. -/
theorem spectralGap_pos_cycleKernel_three_uniformOn :
    0 < (TauCeti.Probability.cycleKernel 3).spectralGap (uniformOn (Set.univ : Set (Fin 3))) := by
  rw [spectralGap_cycleKernel_three_uniformOn]; norm_num

/-- **Concrete non-reversible window bound**: the directed $3$-cycle `cycleKernel 3` with
stationary distribution `uniformOn Set.univ` satisfies the Salez $2/\varepsilon^2$ varentropy
mixing-window bound with explicit relaxation time $1 / \gamma = 2 / 3$, despite failing detailed
balance. -/
theorem ctmcMixingTime_sub_le_cycleKernel_three {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    let Q := rateOneGenerator (TauCeti.Probability.cycleKernel 3)
    let π : Measure (Fin 3) := uniformOn Set.univ
    let πVec : Fin 3 → ℝ := fun x ↦ π.real {x}
    let t₁ := Q.ctmcMixingTime πVec (1 - ε)
    Q.ctmcMixingTime πVec ε - t₁ ≤
      (2 / ε ^ 2) * (2 / 3 : ℝ) * (1 + Real.sqrt (ctmcMaxRelVarentropy Q π t₁)) := by
  intro Q π πVec t₁
  have hwin := ctmcMixingTime_sub_le_two_div_sq_of_ctmcMaxRelVarentropy
    (TauCeti.Probability.cycleKernel_invariant_uniformOn 3)
    (fun x ↦ by rw [uniformOn_fin_three_real_singleton]; norm_num)
    spectralGap_pos_cycleKernel_three_uniformOn hε₀ hε₁
  rwa [spectralGap_cycleKernel_three_uniformOn,
    show (1 / (3 / 2 : ℝ)) = (2 / 3 : ℝ) by norm_num] at hwin

end NonreversibleWitness

end ProbabilityTheory
