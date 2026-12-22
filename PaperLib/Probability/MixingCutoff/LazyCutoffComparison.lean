/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MixingCutoff.ContCutoffCriteria
public import PaperLib.Probability.MixingCutoff.LazyStepRegularity

import PaperLib.Probability.MixingCutoff.ContinuousChain
import PaperLib.Probability.MixingCutoff.PoissonTauberian
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Cutoff Comparison Between Continuous-Time Semigroups and Lazy Markov Chains

Establishes the continuous-time time-scaling identity, Poisson uniformization upper tail split,
and Tauberian cutoff and mixing-time comparison between a continuous-time Markov semigroup
$\exp(t(Q - I))$ and its $\delta$-lazy discrete-time walk $P = \delta I + (1 - \delta) Q$
($\delta \in (0, 1)$) on finite state spaces, following Guan-Yu Chen and Laurent Saloff-Coste
(2013), *"Comparison of cutoffs between lazy walks and Markovian semigroups"*, *J. Appl. Probab.*
**50**(4), 943–959 (Theorem 3.1).

## Main declarations

* `ProbabilityTheory.ctmcMaxTvDist_deltaLazyMatrix_eq`:
  continuous-time time-scaling identity relating `deltaLazyMatrix δ Q - 1` and `Q - 1`.
* `ProbabilityTheory.ctmcMaxTvDist_sub_one_le_poisson_split`:
  Poisson uniformization split bounding continuous-time total variation by discrete worst-case
  total variation at step $N$ plus the lower Poisson tail.
* `ProbabilityTheory.hasCutoff_deltaLazyMatrix_of_hasContCutoff`,
  `ProbabilityTheory.hasCutoff_of_eq_deltaLazyMatrix_of_hasContCutoff`,
  `ProbabilityTheory.tendsto_ctmcMixingTime_div_mixingTime_deltaLazyMatrix`,
  `ProbabilityTheory.tendsto_mixingTime_deltaLazyMatrix_div_ctmcMixingTime`,
  `ProbabilityTheory.tendsto_ctmcMixingTime_div_mixingTime_of_eq_deltaLazyMatrix`:
  continuous-to-lazy-discrete cutoff transfer and asymptotic $(1 - \delta)$ mixing-time ratio.

## References

* Kazuki Okamura, *Cutoff on non-negatively curved chains without symmetric support condition*,
  arXiv:2609.28518 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u

open MeasureTheory Filter Set Finset
open scoped BigOperators ENNReal NNReal Matrix Topology ProbabilityTheory unitInterval
  BoundedContinuousFunction

namespace ProbabilityTheory

section LazyCutoffTransfer

open PaperLib.ProbabilityTheory

/-- Poisson uniformization bound for `P - 1`: for any row-stochastic matrix `P`, stationary
probability distribution `π`, real time `u ≥ 0`, and integer threshold `N`,
`(P - 1).ctmcMaxTvDist π u ≤ P.maxTvDist π N + ∑ n < N, exp (-u) * u^n / n!`. -/
theorem ctmcMaxTvDist_sub_one_le_poisson_split {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℝ} (hP : IsStochasticMatrix P) {π : α → ℝ} (hπ : IsStationaryMeasure P π)
    (hπ_prob : IsProbDist π) {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    (P - 1).ctmcMaxTvDist π u ≤ P.maxTvDist π N +
      ∑ n ∈ Finset.range N, Real.exp (-u) * (u ^ n / (n.factorial : ℝ)) := by
  have h := Matrix.ctmcMaxTvDist_le_poisson_split hP.isMarkovGenerator_sub_one zero_lt_one
    hP.departureRate_sub_one_le_one hπ.vecMul_sub_one_eq_zero hπ_prob hu N
  simpa [Matrix.uniformizedChain_sub_one_one, one_mul] using h

private lemma deltaLazyMatrix_sub_one_exp_eq {α : Type*} [Fintype α] [DecidableEq α]
    (δ : ℝ) (Q : Matrix α α ℝ) (u : ℝ) :
    NormedSpace.exp (u • (deltaLazyMatrix δ Q - 1)) =
      NormedSpace.exp ((u * (1 - δ)) • (Q - 1)) := by
  rw [deltaLazyMatrix_sub_one, smul_smul]

/-- Time-scaling identity for the continuous-time worst-case total-variation distance of a
$\delta$-lazy transition matrix: `ctmcMaxTvDist (deltaLazyMatrix δ Q - 1) π u` equals
`ctmcMaxTvDist (Q - 1) π (u * (1 - δ))`. -/
theorem ctmcMaxTvDist_deltaLazyMatrix_eq {α : Type*} [Fintype α] [DecidableEq α]
    (δ : ℝ) (Q : Matrix α α ℝ) (π : α → ℝ) (u : ℝ) :
    (deltaLazyMatrix δ Q - 1).ctmcMaxTvDist π u = (Q - 1).ctmcMaxTvDist π (u * (1 - δ)) := by
  simp_rw [Matrix.ctmcMaxTvDist_def, deltaLazyMatrix_sub_one_exp_eq]

private lemma expectation_poisson_pow_sub_eq {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℝ} (hP : IsStochasticMatrix P) {π : α → ℝ} (hπ_prob : IsProbDist π)
    (A : Finset α) (x : α) {u : ℝ} (hu : 0 ≤ u) :
    |∫ m : ℕ, (∑ y ∈ A, ((P ^ m) x y - π y)) ∂poissonMeasure ⟨u, hu⟩| ≤
      (P - 1).ctmcMaxTvDist π u := by
  let r : ℝ≥0 := ⟨u, hu⟩
  let f : ℕ → ℝ := fun m ↦ ∑ y ∈ A, ((P ^ m) x y - π y)
  have hf_bdd (m : ℕ) : |f m| ≤ 1 := by
    have heq_row : ∑ y : α, (P ^ m) x y = ∑ y : α, π y := by
      rw [(hP.pow m).row_sum x, hπ_prob.sum_eq_one]
    have hprob : IsProbDist ((P ^ m) x) :=
      ⟨fun y ↦ (hP.pow m).nonneg x y, (hP.pow m).row_sum x⟩
    exact (abs_sum_sub_le_tvDistVec heq_row A).trans (tvDistVec_le_one hprob hπ_prob)
  have hf_int : Integrable f (poissonMeasure r) :=
    Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable 1 (ae_of_all _ hf_bdd)
  have hsum_int : HasSum (fun m : ℕ ↦ (Real.exp (-u) * (u ^ m / (m.factorial : ℝ))) * f m)
      (∫ m : ℕ, f m ∂poissonMeasure r) := by
    have h := hasSum_integral_poissonMeasure (E := ℝ) hf_int
    exact h.congr_fun fun m ↦ by
      simp only [smul_eq_mul]
      have hr : (r : ℝ) = u := rfl
      rw [hr]; ring
  have hexp_sum (y : α) :
      HasSum (fun m : ℕ ↦
        (Real.exp (-u) * (u ^ m / (m.factorial : ℝ))) * ((P ^ m) x y - π y))
        (NormedSpace.exp (u • (P - 1)) x y - π y) := by
    have h1 := (Matrix.hasSum_exp_smul_uniformizedChain_apply (P - 1) (one_ne_zero : (1 : ℝ) ≠ 0)
      u x y).congr_fun fun m ↦ by
      rw [Matrix.uniformizedChain_sub_one_one, one_mul]
    have h2 : HasSum (fun m : ℕ ↦ (Real.exp (-u) * (u ^ m / (m.factorial : ℝ))) * π y) (π y) := by
      have hw : HasSum (fun m : ℕ ↦ Real.exp (-u) * (u ^ m / (m.factorial : ℝ))) 1 := by
        have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) u).mul_left (Real.exp (-u))
        rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
        exact h.congr_fun fun n ↦ by simp only [smul_eq_mul]; ring
      simpa using hw.mul_right (π y)
    simpa [mul_sub] using h1.sub h2
  have hA_sum : HasSum (fun m : ℕ ↦ (Real.exp (-u) * (u ^ m / (m.factorial : ℝ))) * f m)
      (∑ y ∈ A, (NormedSpace.exp (u • (P - 1)) x y - π y)) := by
    have hs := hasSum_sum fun y (_ : y ∈ A) ↦ hexp_sum y
    refine hs.congr_fun fun m ↦ ?_
    dsimp only [f]
    rw [Finset.mul_sum]
  change |∫ m : ℕ, f m ∂poissonMeasure r| ≤ (P - 1).ctmcMaxTvDist π u
  rw [hsum_int.unique hA_sum]
  have hprob_exp : IsProbDist (NormedSpace.exp (u • (P - 1)) x) := by
    have hst := Matrix.isStochasticMatrix_exp_smul hP.isMarkovGenerator_sub_one hu
    exact ⟨fun y ↦ hst.nonneg x y, hst.row_sum x⟩
  have heq_sum : ∑ y : α, NormedSpace.exp (u • (P - 1)) x y = ∑ y : α, π y := by
    rw [hprob_exp.sum_eq_one, hπ_prob.sum_eq_one]
  have hle_tv : |∑ y ∈ A, (NormedSpace.exp (u • (P - 1)) x y - π y)| ≤
      tvDistVec (NormedSpace.exp (u • (P - 1)) x) π :=
    abs_sum_sub_le_tvDistVec heq_sum A
  have hrow : NormedSpace.exp (u • (P - 1)) x =
      Pi.single x (1 : ℝ) ᵥ* NormedSpace.exp (u • (P - 1)) := by
    ext y; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  refine hle_tv.trans ?_
  rw [hrow]
  exact Matrix.tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist (P - 1) π u (isProbDist_pi_single x)

/-- **Chen–Saloff-Coste continuous-to-lazy-discrete cutoff transfer (Theorem 3.1)**:
if a family of row-stochastic matrices `Q n` with stationary probability distributions `π n`
exhibits continuous-time cutoff for `Q n - 1` at scale `t_c n`, then for every
$\delta \in (0, 1)$, the $\delta$-lazy chain `deltaLazyMatrix δ (Q n)` exhibits discrete-time
cutoff at scale `t_c n / (1 - δ)`. -/
theorem hasCutoff_deltaLazyMatrix_of_hasContCutoff {S : ℕ → Type u}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    {Q : ∀ n, Matrix (S n) (S n) ℝ} (hQ : ∀ n, IsStochasticMatrix (Q n))
    {π : ∀ n, S n → ℝ} (hπ_prob : ∀ n, IsProbDist (π n))
    (hπ_stat : ∀ n, IsStationaryMeasure (Q n) (π n))
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {t_c : ℕ → ℝ}
    (hc : HasContCutoff (fun n t ↦ (Q n - 1).ctmcMaxTvDist (π n) t) t_c) :
    HasCutoff (fun n k ↦ (deltaLazyMatrix δ (Q n)).maxTvDist (π n) k)
      (fun n ↦ t_c n / (1 - δ)) := by
  let P (n : ℕ) : Matrix (S n) (S n) ℝ := deltaLazyMatrix δ (Q n)
  let t (n : ℕ) : ℝ := t_c n / (1 - δ)
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ₁
  have hP : ∀ n, IsStochasticMatrix (P n) := fun n ↦
    isStochasticMatrix_deltaLazyMatrix hδ₀.le hδ₁.le (hQ n)
  have hπ_P : ∀ n, IsStationaryMeasure (P n) (π n) := fun n ↦
    isStationaryMeasure_deltaLazyMatrix δ (hπ_stat n)
  have hd_bounds (n k : ℕ) : 0 ≤ (P n).maxTvDist (π n) k ∧ (P n).maxTvDist (π n) k ≤ 1 :=
    ⟨Matrix.maxTvDist_nonneg _ _ _, Matrix.maxTvDist_le_of_forall zero_le_one fun ν hν ↦
      tvDistVec_le_one (((hP n).pow k).vecMul_isProbDist hν) (hπ_prob n)⟩
  have ht_top : Tendsto t atTop atTop :=
    (hc.tendsto_atTop.atTop_mul_const (inv_pos.mpr h1δ)).congr fun n ↦ (div_eq_mul_inv _ _).symm
  refine ⟨ht_top, fun ε hε₀ hε₁ ↦ ?_, fun ε hε₀ hε₁ ↦ ?_⟩
  · by_contra hnot_tend
    obtain ⟨η₀, hη₀, hfreq⟩ :
        ∃ η₀ > 0, ∀ N : ℕ, ∃ n ≥ N, η₀ ≤ (P n).maxTvDist (π n) ⌊(1 + ε) * t n⌋₊ := by
      rw [Metric.tendsto_atTop] at hnot_tend
      push Not at hnot_tend
      obtain ⟨η₀, hη₀, hN⟩ := hnot_tend
      refine ⟨η₀, hη₀, fun N ↦ ?_⟩
      obtain ⟨n, hn, hle⟩ := hN N
      refine ⟨n, hn, ?_⟩
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd_bounds n _).1] at hle
    let k (n : ℕ) : ℕ := ⌊(1 + ε) * t n⌋₊
    have hk_top : Tendsto (fun n ↦ (k n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_nat_floor_atTop.comp (ht_top.const_mul_atTop (by linarith)))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      ((hk_top.eventually (eventually_ge_atTop (4 : ℝ))).and
        (hc.tendsto_atTop.eventually (eventually_gt_atTop 0)))
    let φ : ℕ → ℕ := Nat.rec (hfreq N₀).choose
      (fun _ prev ↦ (hfreq (max N₀ (prev + 1))).choose)
    have hφ_ge : ∀ ℓ, N₀ ≤ φ ℓ := by
      intro ℓ
      cases ℓ with
      | zero => exact (hfreq N₀).choose_spec.1
      | succ ℓ => exact le_trans (le_max_left _ _) (hfreq (max N₀ (φ ℓ + 1))).choose_spec.1
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun ℓ ↦
      lt_of_lt_of_le (Nat.lt_succ_self (φ ℓ))
        (le_trans (le_max_right N₀ (φ ℓ + 1)) (hfreq (max N₀ (φ ℓ + 1))).choose_spec.1)
    have hφ_η₀ : ∀ ℓ, η₀ ≤ (P (φ ℓ)).maxTvDist (π (φ ℓ)) (k (φ ℓ)) := by
      intro ℓ
      cases ℓ with
      | zero => exact (hfreq N₀).choose_spec.2
      | succ ℓ => exact (hfreq (max N₀ (φ ℓ + 1))).choose_spec.2
    have hφ_k4 : ∀ ℓ, 4 ≤ k (φ ℓ) := fun ℓ ↦ by
      exact_mod_cast (hN₀ (φ ℓ) (hφ_ge ℓ)).1
    have hpick : ∀ ℓ, ∃ x : S (φ ℓ),
        η₀ ≤ tvDistVec (((P (φ ℓ)) ^ (k (φ ℓ))) x) (π (φ ℓ)) := by
      intro ℓ
      have hne : Nonempty (S (φ ℓ)) := (hπ_prob (φ ℓ)).nonempty
      obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' (@Finset.univ_nonempty _ _ hne)
        (fun x : S (φ ℓ) ↦ tvDistVec (((P (φ ℓ)) ^ (k (φ ℓ))) x) (π (φ ℓ)))
      refine ⟨x, (hφ_η₀ ℓ).trans_eq ?_⟩
      rw [Matrix.maxTvDist_eq_sup', hx]
    choose x hx_tv using hpick
    let A (ℓ : ℕ) : Finset (S (φ ℓ)) :=
      Finset.univ.filter (fun y ↦ π (φ ℓ) y ≤ ((P (φ ℓ)) ^ (k (φ ℓ))) (x ℓ) y)
    let f (ℓ : ℕ) (m : ℕ) : ℝ := ∑ y ∈ A ℓ, (((P (φ ℓ)) ^ m) (x ℓ) y - π (φ ℓ) y)
    have hf_bdd (ℓ m : ℕ) : |f ℓ m| ≤ 1 := by
      have heq_row : ∑ y : S (φ ℓ), ((P (φ ℓ)) ^ m) (x ℓ) y = ∑ y : S (φ ℓ), π (φ ℓ) y := by
        rw [((hP (φ ℓ)).pow m).row_sum (x ℓ), (hπ_prob (φ ℓ)).sum_eq_one]
      refine (abs_sum_sub_le_tvDistVec heq_row (A ℓ)).trans (tvDistVec_le_one ?_ (hπ_prob (φ ℓ)))
      exact ⟨fun y ↦ ((hP (φ ℓ)).pow m).nonneg (x ℓ) y, ((hP (φ ℓ)).pow m).row_sum (x ℓ)⟩
    have hf_k0 (ℓ : ℕ) : η₀ ≤ f ℓ (k (φ ℓ)) := by
      have heq : ∑ y : S (φ ℓ), ((P (φ ℓ)) ^ (k (φ ℓ))) (x ℓ) y = ∑ y : S (φ ℓ), π (φ ℓ) y := by
        rw [((hP (φ ℓ)).pow (k (φ ℓ))).row_sum (x ℓ), (hπ_prob (φ ℓ)).sum_eq_one]
      have htv := tvDistVec_eq_sum_filter_le heq
      change tvDistVec (((P (φ ℓ)) ^ (k (φ ℓ))) (x ℓ)) (π (φ ℓ)) = f ℓ (k (φ ℓ)) at htv
      exact (hx_tv ℓ).trans_eq htv
    let L : ℝ := 20002 / δ
    have hL : 0 ≤ L := by positivity
    let g (ℓ : ℕ) (z : ℝ) : ℝ :=
      linInterpClamp (f ℓ) ((k (φ ℓ) : ℝ) / 2) (3 * (k (φ ℓ) : ℝ) / 2) 1
        ((k (φ ℓ) : ℝ) + z * Real.sqrt (k (φ ℓ)))
    have hg_lip (ℓ : ℕ) : LipschitzWith ⟨L, hL⟩ (g ℓ) := by
      have hk4 : 4 ≤ k (φ ℓ) := hφ_k4 ℓ
      have hsqrt_k_pos : 0 < Real.sqrt (k (φ ℓ)) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k (φ ℓ)))
      have hL' : 0 ≤ L / Real.sqrt (k (φ ℓ)) := div_nonneg hL hsqrt_k_pos.le
      have hclamp_lip : LipschitzWith ⟨L / Real.sqrt (k (φ ℓ)), hL'⟩
          (linInterpClamp (f ℓ) ((k (φ ℓ) : ℝ) / 2) (3 * (k (φ ℓ) : ℝ) / 2) 1) := by
        refine lipschitzWith_linInterpClamp hL' (f ℓ) _ _ 1 fun j hj_lo _hj_hi ↦ ?_
        have hj_lo_nat : k (φ ℓ) < 2 * j + 2 := by
          exact_mod_cast (by linarith : (k (φ ℓ) : ℝ) < 2 * (j : ℝ) + 2)
        have hj1 : 1 ≤ j := by omega
        have hdiff_eq : f ℓ (j + 1) - f ℓ j = ∑ y ∈ A ℓ,
            ((Pi.single (x ℓ) (1 : ℝ) ᵥ* (P (φ ℓ)) ^ (j + 1)) y -
              (Pi.single (x ℓ) (1 : ℝ) ᵥ* (P (φ ℓ)) ^ j) y) := by
          dsimp only [f]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp only [Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        have hprob1 : IsProbDist (Pi.single (x ℓ) (1 : ℝ) ᵥ* (P (φ ℓ)) ^ (j + 1)) :=
          ((hP (φ ℓ)).pow (j + 1)).vecMul_isProbDist (isProbDist_pi_single (x ℓ))
        have hprob0 : IsProbDist (Pi.single (x ℓ) (1 : ℝ) ᵥ* (P (φ ℓ)) ^ j) :=
          ((hP (φ ℓ)).pow j).vecMul_isProbDist (isProbDist_pi_single (x ℓ))
        have hsum_eq : ∑ y : S (φ ℓ), (Pi.single (x ℓ) (1 : ℝ) ᵥ* (P (φ ℓ)) ^ (j + 1)) y =
            ∑ y : S (φ ℓ), (Pi.single (x ℓ) (1 : ℝ) ᵥ* (P (φ ℓ)) ^ j) y := by
          rw [hprob1.sum_eq_one, hprob0.sum_eq_one]
        have htv_le : |f ℓ (j + 1) - f ℓ j| ≤ (10001 / δ) / Real.sqrt j := by
          rw [hdiff_eq]
          exact (abs_sum_sub_le_tvDistVec hsum_eq (A ℓ)).trans
            (tvDistVec_vecMul_pow_succ_deltaLazyMatrix_le hδ₀ hδ₁ (hQ (φ ℓ)) hj1
              (isProbDist_pi_single (x ℓ)))
        have hk_le_4j : (k (φ ℓ) : ℝ) ≤ 4 * (j : ℝ) := by
          have hnat : k (φ ℓ) ≤ 4 * j := by omega
          exact_mod_cast hnat
        have hsqrt_le : Real.sqrt (k (φ ℓ)) ≤ 2 * Real.sqrt j := by
          calc Real.sqrt (k (φ ℓ)) ≤ Real.sqrt (4 * (j : ℝ)) := Real.sqrt_le_sqrt hk_le_4j
            _ = Real.sqrt (2 ^ 2 * (j : ℝ)) := by norm_num
            _ = 2 * Real.sqrt j := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        have hsqrt_j_pos : 0 < Real.sqrt j := Real.sqrt_pos.mpr (by exact_mod_cast hj1)
        refine htv_le.trans ?_
        rw [div_le_div_iff₀ hsqrt_j_pos hsqrt_k_pos]
        calc (10001 / δ) * Real.sqrt (k (φ ℓ))
            ≤ (10001 / δ) * (2 * Real.sqrt j) := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
          _ = L * Real.sqrt j := by dsimp only [L]; ring
      have haff_lip : LipschitzWith ⟨Real.sqrt (k (φ ℓ)), Real.sqrt_nonneg _⟩
          (fun z : ℝ ↦ (k (φ ℓ) : ℝ) + z * Real.sqrt (k (φ ℓ))) := by
        refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
        rw [Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub, ← sub_mul, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
        exact le_rfl
      refine (hclamp_lip.comp haff_lip).weaken ?_
      exact_mod_cast (div_mul_cancel₀ L hsqrt_k_pos.ne').le
    have hg_bdd (ℓ : ℕ) (z : ℝ) : |g ℓ z| ≤ 1 :=
      abs_linInterpClamp_le _ _ _ zero_le_one _
    obtain ⟨ψ, G, hψ_mono, hG_bdd, _hG_lip, hG_unif⟩ :=
      exists_subseq_tendstoUniformlyOn_Icc hL hg_lip hg_bdd
    have hg_zero (ℓ : ℕ) : g ℓ 0 = f ℓ (k (φ ℓ)) := by
      have hk_nonneg : (0 : ℝ) ≤ (k (φ ℓ) : ℝ) := Nat.cast_nonneg _
      dsimp only [g]
      rw [zero_mul, add_zero]
      exact linInterpClamp_eq_of_mem_Icc (hf_bdd ℓ (k (φ ℓ))) (by linarith) (by linarith)
    have hG_zero : η₀ ≤ G 0 := by
      have hconv0 : Tendsto (fun ℓ ↦ g (ψ ℓ) 0) atTop (𝓝 (G 0)) := by
        refine Metric.tendsto_atTop.mpr fun τ hτ ↦ ?_
        obtain ⟨N, hN⟩ := eventually_atTop.mp
          (Metric.tendstoUniformlyOn_iff.mp (hG_unif (-1) 1) τ hτ)
        refine ⟨N, fun ℓ hℓ ↦ ?_⟩
        rw [dist_comm]
        exact hN ℓ hℓ 0 ⟨by norm_num, by norm_num⟩
      exact ge_of_tendsto hconv0 (Eventually.of_forall fun ℓ ↦
        (hf_k0 (ψ ℓ)).trans_eq (hg_zero (ψ ℓ)).symm)
    have hG_int_zero : ∀ w : ℝ, ∫ z : ℝ, G z * gaussianPDFReal 0 1 (z - w) = 0 := by
      intro w
      let φ' : ℕ → ℕ := φ ∘ ψ
      let k' (ℓ : ℕ) : ℝ := (k (φ' ℓ) : ℝ)
      let u (ℓ : ℕ) : ℝ := k' ℓ + w * Real.sqrt (k' ℓ)
      let X (ℓ : ℕ) (m : ℕ) : ℝ := ((m : ℝ) - k' ℓ) / Real.sqrt (k' ℓ)
      have hφ'_top : Tendsto φ' atTop atTop := (hφ_mono.comp hψ_mono).tendsto_atTop
      have hk'_top : Tendsto k' atTop atTop := hk_top.comp hφ'_top
      have hsqrt'_top : Tendsto (fun ℓ ↦ Real.sqrt (k' ℓ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp hk'_top
      have hu_top : Tendsto u atTop atTop := by
        have h1 : Tendsto (fun ℓ ↦ Real.sqrt (k' ℓ) + w) atTop atTop :=
          hsqrt'_top.atTop_add tendsto_const_nhds
        refine (hsqrt'_top.atTop_mul_atTop₀ h1).congr' ?_
        filter_upwards [hk'_top.eventually (eventually_ge_atTop 0)] with ℓ hℓk
        dsimp only [u]
        rw [mul_add, Real.mul_self_sqrt hℓk]
        ring
      have huk : Tendsto (fun ℓ ↦ (u ℓ - k' ℓ) / Real.sqrt (k' ℓ)) atTop (𝓝 w) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hk'_top.eventually (eventually_gt_atTop 0)] with ℓ hℓk
        have hs_ne : Real.sqrt (k' ℓ) ≠ 0 := (Real.sqrt_pos.mpr hℓk).ne'
        dsimp only [u]
        rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hs_ne]
      have hdist : TendstoInDistribution X atTop id
          (fun ℓ ↦ poissonMeasure (Real.toNNReal (u ℓ))) (gaussianReal w 1) :=
        tendstoInDistribution_poisson_standardize hk'_top w huk
      let G_bcf : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound G 2
        (fun x y ↦ by
          rw [Real.dist_eq]
          exact (abs_sub _ _).trans (by linarith [hG_bdd x, hG_bdd y]))
      have hG_gauss_tend :=
        (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
          (fun _ ↦ (measurable_of_countable (α := ℕ) _).aemeasurable)
          aemeasurable_id).mp hdist G_bcf
      have hG_gauss_eq : ∫ z : ℝ, G_bcf (id z) ∂gaussianReal w 1 =
          ∫ z : ℝ, G z * gaussianPDFReal 0 1 (z - w) := by
        rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        simp only [G_bcf, BoundedContinuousFunction.mkOfBound_coe, id_eq, smul_eq_mul, mul_comm,
          gaussianPDFReal_sub z w, zero_add]
      have hG_po_zero : Tendsto (fun ℓ ↦
          ∫ m : ℕ, G_bcf (X ℓ m) ∂poissonMeasure (Real.toNNReal (u ℓ))) atTop (𝓝 0) := by
        refine Metric.tendsto_atTop.mpr fun τ hτ ↦ ?_
        have hτ3 : 0 < τ / 3 := by positivity
        have hτ6 : 0 < τ / 6 := by positivity
        have hN_ex : ∃ N : ℕ, |w| + 1 < (N : ℝ) + 1 ∧
            4 / ((N : ℝ) + 1 - |w|) ^ 2 < τ / 6 := by
          obtain ⟨M, hM⟩ := exists_nat_gt (|w| + Real.sqrt (24 / τ) + 1)
          have hM_gt : |w| + Real.sqrt (24 / τ) < (M : ℝ) := by linarith
          have hc_gt : Real.sqrt (24 / τ) < (M : ℝ) + 1 - |w| := by linarith
          have hc_pos : 0 < (M : ℝ) + 1 - |w| :=
            lt_of_le_of_lt (Real.sqrt_nonneg _) hc_gt
          have hc_sq : 24 / τ < ((M : ℝ) + 1 - |w|) ^ 2 := by
            have h1 := Real.sq_sqrt (by positivity : 0 ≤ 24 / τ)
            nlinarith [Real.sqrt_nonneg (24 / τ)]
          refine ⟨M, by linarith [Real.sqrt_nonneg (24 / τ)], ?_⟩
          rw [div_lt_iff₀ (sq_pos_of_pos hc_pos)]
          have h24 : (τ / 6) * (24 / τ) = 4 := by field_simp [hτ.ne']; norm_num
          nlinarith
        obtain ⟨N, hNw, hN_tail⟩ := hN_ex
        set c_tail : ℝ := (N : ℝ) + 1 - |w|
        have hc_tail_pos : 0 < c_tail := by dsimp only [c_tail]; linarith
        have hu_pos : ∀ᶠ ℓ in atTop, 0 < u ℓ := hu_top.eventually (eventually_gt_atTop 0)
        have hk'_pos : ∀ᶠ ℓ in atTop, 0 < k' ℓ := hk'_top.eventually (eventually_gt_atTop 0)
        have hu_div_k : Tendsto (fun ℓ ↦ u ℓ / k' ℓ) atTop (𝓝 1) := by
          have h1 : Tendsto (fun ℓ ↦ 1 + w / Real.sqrt (k' ℓ)) atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsqrt'_top)
          rw [add_zero] at h1
          refine h1.congr' ?_
          filter_upwards [hk'_pos] with ℓ hℓk
          dsimp only [u]
          have hsq : Real.sqrt (k' ℓ) * Real.sqrt (k' ℓ) = k' ℓ := Real.mul_self_sqrt hℓk.le
          symm
          calc (k' ℓ + w * Real.sqrt (k' ℓ)) / k' ℓ
              = k' ℓ / k' ℓ + (w * Real.sqrt (k' ℓ)) / (Real.sqrt (k' ℓ) * Real.sqrt (k' ℓ)) := by
                rw [add_div, hsq]
            _ = 1 + w / Real.sqrt (k' ℓ) := by
                rw [div_self hℓk.ne', mul_div_mul_right _ _ (Real.sqrt_pos.mpr hℓk).ne']
        have hterm1 : ∀ᶠ ℓ in atTop,
            |∫ m : ℕ, (G (X ℓ m) - g (ψ ℓ) (X ℓ m)) ∂poissonMeasure (Real.toNNReal (u ℓ))| <
              τ / 3 := by
          filter_upwards [hu_pos, hk'_pos,
            Metric.tendstoUniformlyOn_iff.mp
              (hG_unif (-(N : ℝ) - 1) ((N : ℝ) + 1)) (τ / 6) hτ6,
            hu_div_k.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with
            ℓ hℓu hℓk hℓ_unif hℓ_rat
          have hr_eq : Real.toNNReal (u ℓ) = ⟨u ℓ, hℓu.le⟩ := by
            ext; exact Real.coe_toNNReal _ hℓu.le
          let K_set : Set ℝ := Set.Icc (-(N : ℝ) - 1) ((N : ℝ) + 1)
          let Bad₁ : Set ℕ := {m : ℕ | X ℓ m ∉ K_set}
          have hpt : ∀ m, |G (X ℓ m) - g (ψ ℓ) (X ℓ m)| ≤
              τ / 6 + Bad₁.indicator (fun _ ↦ (2 : ℝ)) m := by
            intro m
            by_cases hm : X ℓ m ∈ K_set
            · have hm_not : m ∉ Bad₁ := fun h ↦ h hm
              rw [Set.indicator_of_notMem hm_not, add_zero, ← Real.dist_eq]
              exact (hℓ_unif (X ℓ m) hm).le
            · have hm_mem : m ∈ Bad₁ := hm
              rw [Set.indicator_of_mem hm_mem]
              have htri : |G (X ℓ m) - g (ψ ℓ) (X ℓ m)| ≤ |G (X ℓ m)| + |g (ψ ℓ) (X ℓ m)| :=
                abs_sub _ _
              linarith [hG_bdd (X ℓ m), hg_bdd (ψ ℓ) (X ℓ m)]
          have hcheb_sub : Bad₁ ⊆ {m : ℕ | c_tail * Real.sqrt (k' ℓ) ≤ |(m : ℝ) - u ℓ|} := by
            intro m hm
            rw [Set.mem_ofPred_eq]
            have hm_abs : (N : ℝ) + 1 < |X ℓ m| := by
              by_contra! hle
              exact hm (abs_le.mp hle |> fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩)
            have hx_sub : c_tail < |X ℓ m - w| := by
              have htri : |X ℓ m| ≤ |X ℓ m - w| + |w| := by
                simpa only [sub_add_cancel] using abs_add_le (X ℓ m - w) w
              dsimp only [c_tail]
              linarith
            have hs_pos : 0 < Real.sqrt (k' ℓ) := Real.sqrt_pos.mpr hℓk
            have hmul : c_tail * Real.sqrt (k' ℓ) ≤ |X ℓ m - w| * Real.sqrt (k' ℓ) :=
              mul_le_mul_of_nonneg_right hx_sub.le hs_pos.le
            have heq_abs : |X ℓ m - w| * Real.sqrt (k' ℓ) = |(m : ℝ) - u ℓ| := by
              rw [← abs_of_pos hs_pos, ← abs_mul]
              congr 1
              dsimp only [X, u]
              field_simp [hs_pos.ne']
              ring
            exact hmul.trans_eq heq_abs
          have hbad_le : (poissonMeasure (Real.toNNReal (u ℓ))).real Bad₁ ≤ 2 / c_tail ^ 2 := by
            let r : ℝ≥0 := ⟨u ℓ, hℓu.le⟩
            have h_eq : Real.toNNReal (u ℓ) = r := hr_eq
            rw [h_eq]
            calc (poissonMeasure r).real Bad₁
                ≤ (poissonMeasure r).real
                    {m : ℕ | c_tail * Real.sqrt (k' ℓ) ≤ |(m : ℝ) - u ℓ|} :=
                  measureReal_mono hcheb_sub
              _ ≤ u ℓ / (c_tail * Real.sqrt (k' ℓ)) ^ 2 :=
                  poissonMeasure_abs_sub_ge_le hℓu.le (mul_pos hc_tail_pos (Real.sqrt_pos.mpr hℓk))
              _ = (u ℓ / k' ℓ) / c_tail ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt hℓk.le, mul_comm (c_tail ^ 2), ← div_div]
              _ ≤ 2 / c_tail ^ 2 :=
                  div_le_div_of_nonneg_right hℓ_rat.le (sq_nonneg _)
          have hint_le := integral_abs_le_add_indicator_nat
            (poissonMeasure (Real.toNNReal (u ℓ))) Bad₁ hpt
          have h2_le : 2 * (poissonMeasure (Real.toNNReal (u ℓ))).real Bad₁ < τ / 6 := by
            calc 2 * (poissonMeasure (Real.toNNReal (u ℓ))).real Bad₁
                ≤ 2 * (2 / c_tail ^ 2) := mul_le_mul_of_nonneg_left hbad_le (by norm_num)
              _ = 4 / c_tail ^ 2 := by ring
              _ < τ / 6 := hN_tail
          linarith
        have hterm2 : ∀ᶠ ℓ in atTop,
            |∫ m : ℕ, (g (ψ ℓ) (X ℓ m) - f (ψ ℓ) m) ∂poissonMeasure (Real.toNNReal (u ℓ))| <
              τ / 3 := by
          have hk8 : ∀ᶠ ℓ in atTop, (8 : ℝ) ≤ k' ℓ :=
            hk'_top.eventually (eventually_ge_atTop (8 : ℝ))
          have hw8 : ∀ᶠ ℓ in atTop, |w| / Real.sqrt (k' ℓ) ≤ 1 / 8 := by
            have hdiv : Tendsto (fun ℓ ↦ |w| / Real.sqrt (k' ℓ)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop hsqrt'_top
            exact hdiv.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
          have h_o1 : Tendsto (fun ℓ ↦ 2 * (16 * (u ℓ / k' ℓ) / k' ℓ)) atTop (𝓝 0) := by
            have hinv : Tendsto (fun ℓ ↦ (1 : ℝ) / k' ℓ) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop hk'_top
            have hlim := ((hu_div_k.const_mul 16).mul hinv).const_mul 2
            simpa only [mul_zero, mul_one_div, mul_assoc] using hlim
          filter_upwards [hu_pos, hk'_pos, hk8, hw8, h_o1.eventually (Iio_mem_nhds hτ3)] with
            ℓ hℓu hℓk hℓk8 hℓw8 hℓ_small
          have hr_eq : Real.toNNReal (u ℓ) = ⟨u ℓ, hℓu.le⟩ := by
            ext; exact Real.coe_toNNReal _ hℓu.le
          let Bad₂ : Set ℕ :=
            {m : ℕ | ¬ (k (φ' ℓ) / 2 + 1 ≤ m ∧ m ≤ 3 * k (φ' ℓ) / 2)}
          have hpt : ∀ m, |g (ψ ℓ) (X ℓ m) - f (ψ ℓ) m| ≤
              0 + Bad₂.indicator (fun _ ↦ (2 : ℝ)) m := by
            intro m
            by_cases hm : k (φ' ℓ) / 2 + 1 ≤ m ∧ m ≤ 3 * k (φ' ℓ) / 2
            · have hm_not : m ∉ Bad₂ := fun h ↦ h hm
              rw [Set.indicator_of_notMem hm_not, zero_add]
              have harg : (k (φ (ψ ℓ)) : ℝ) +
                  (((m : ℝ) - (k (φ (ψ ℓ)) : ℝ)) / Real.sqrt (k (φ (ψ ℓ)))) *
                    Real.sqrt (k (φ (ψ ℓ))) = (m : ℝ) := by
                have hs_ne : Real.sqrt (k (φ (ψ ℓ))) ≠ 0 :=
                  (Real.sqrt_pos.mpr hℓk).ne'
                rw [div_mul_cancel₀ _ hs_ne, add_sub_cancel]
              have hm_lo : (k (φ (ψ ℓ)) : ℝ) / 2 ≤ (m : ℝ) := by
                have h2 : k (φ' ℓ) ≤ 2 * m := by omega
                have h2R : (k (φ (ψ ℓ)) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h2
                linarith
              have hm_hi : (m : ℝ) ≤ 3 * (k (φ (ψ ℓ)) : ℝ) / 2 := by
                have h3 : 2 * m ≤ 3 * k (φ' ℓ) := by omega
                have h3R : 2 * (m : ℝ) ≤ 3 * (k (φ (ψ ℓ)) : ℝ) := by exact_mod_cast h3
                linarith
              have hlin := linInterpClamp_eq_of_mem_Icc (hf_bdd (ψ ℓ) m) hm_lo hm_hi
              dsimp only [g, X, k', φ', Function.comp_def]
              rw [harg, hlin, sub_self, abs_zero]
            · have hm_mem : m ∈ Bad₂ := hm
              rw [Set.indicator_of_mem hm_mem, zero_add]
              have htri : |g (ψ ℓ) (X ℓ m) - f (ψ ℓ) m| ≤ |g (ψ ℓ) (X ℓ m)| + |f (ψ ℓ) m| :=
                abs_sub _ _
              linarith [hg_bdd (ψ ℓ) (X ℓ m), hf_bdd (ψ ℓ) m]
          have hcheb_sub : Bad₂ ⊆ {m : ℕ | k' ℓ / 4 ≤ |(m : ℝ) - u ℓ|} := by
            intro m hm
            rw [Set.mem_ofPred_eq]
            have hw_bound : |w * Real.sqrt (k' ℓ)| ≤ k' ℓ / 8 := by
              rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              have hs_pos : 0 < Real.sqrt (k' ℓ) := Real.sqrt_pos.mpr hℓk
              have h1 := mul_le_mul_of_nonneg_right hℓw8 hs_pos.le
              have h2 : |w| / Real.sqrt (k' ℓ) * Real.sqrt (k' ℓ) = |w| :=
                div_mul_cancel₀ _ hs_pos.ne'
              rw [h2] at h1
              have h3 := mul_le_mul_of_nonneg_right h1 hs_pos.le
              rw [mul_assoc, Real.mul_self_sqrt hℓk.le] at h3
              linarith
            have hw_abs := abs_le.mp hw_bound
            have hnot := not_and_or.mp hm
            rcases hnot with hlo | hhi
            · have hm_le : m ≤ k (φ' ℓ) / 2 := by omega
              have hm_real : (m : ℝ) ≤ k' ℓ / 2 := by
                have h2m : 2 * m ≤ k (φ' ℓ) := by omega
                have h2mR : (2 : ℝ) * (m : ℝ) ≤ (k (φ' ℓ) : ℝ) := by exact_mod_cast h2m
                exact by dsimp only [k']; linarith
              have hneg : (m : ℝ) - u ℓ < 0 := by dsimp only [u]; linarith
              rw [abs_of_neg hneg]
              dsimp only [u]; linarith
            · have hm_gt : 3 * k (φ' ℓ) / 2 + 1 ≤ m := by omega
              have hm_real : (3 / 2 : ℝ) * k' ℓ ≤ (m : ℝ) := by
                have h3k : 3 * k (φ' ℓ) ≤ 2 * m := by omega
                have h3kR : (3 : ℝ) * (k (φ' ℓ) : ℝ) ≤ (2 : ℝ) * (m : ℝ) := by exact_mod_cast h3k
                exact by dsimp only [k']; linarith
              have hpos : 0 ≤ (m : ℝ) - u ℓ := by dsimp only [u]; linarith
              rw [abs_of_nonneg hpos]
              dsimp only [u]; linarith
          have hbad_le : (poissonMeasure (Real.toNNReal (u ℓ))).real Bad₂ ≤
              16 * (u ℓ / k' ℓ) / k' ℓ := by
            let r : ℝ≥0 := ⟨u ℓ, hℓu.le⟩
            have h_eq : Real.toNNReal (u ℓ) = r := hr_eq
            rw [h_eq]
            calc (poissonMeasure r).real Bad₂
                ≤ (poissonMeasure r).real {m : ℕ | k' ℓ / 4 ≤ |(m : ℝ) - u ℓ|} :=
                  measureReal_mono hcheb_sub
              _ ≤ u ℓ / (k' ℓ / 4) ^ 2 := poissonMeasure_abs_sub_ge_le hℓu.le (by positivity)
              _ = 16 * (u ℓ / k' ℓ) / k' ℓ := by field_simp [hℓk.ne']; ring
          have hint_le := integral_abs_le_add_indicator_nat
            (poissonMeasure (Real.toNNReal (u ℓ))) Bad₂ hpt
          rw [zero_add] at hint_le
          exact hint_le.trans_lt (lt_of_le_of_lt
            (mul_le_mul_of_nonneg_left hbad_le (by norm_num)) hℓ_small)
        have hterm3 : ∀ᶠ ℓ in atTop,
            |∫ m : ℕ, f (ψ ℓ) m ∂poissonMeasure (Real.toNNReal (u ℓ))| < τ / 3 := by
          have hct_tend : Tendsto (fun ℓ ↦
              (Q (φ' ℓ) - 1).ctmcMaxTvDist (π (φ' ℓ)) ((1 + ε / 2) * t_c (φ' ℓ)))
              atTop (𝓝 0) :=
            (hc.tendsto_upper (half_pos hε₀)).comp hφ'_top
          have hu_ge_tc : ∀ᶠ ℓ in atTop, (1 + ε / 2) * t_c (φ' ℓ) ≤ u ℓ * (1 - δ) := by
            have hrat_lim : Tendsto (fun ℓ ↦
                (1 + w / Real.sqrt (k' ℓ)) * (1 - (1 - δ) / ((1 + ε) * t_c (φ' ℓ))))
                atTop (𝓝 ((1 + 0) * (1 - 0))) := by
              have h1 : Tendsto (fun ℓ ↦ 1 + w / Real.sqrt (k' ℓ)) atTop (𝓝 (1 + 0)) :=
                tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsqrt'_top)
              have h2 : Tendsto (fun ℓ ↦ 1 - (1 - δ) / ((1 + ε) * t_c (φ' ℓ)))
                  atTop (𝓝 (1 - 0)) :=
                tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
                  ((hc.tendsto_atTop.comp hφ'_top).const_mul_atTop (by linarith)))
              exact h1.mul h2
            have hthr : (1 + ε / 2) / (1 + ε) < (1 + 0) * (1 - 0 : ℝ) := by
              rw [add_zero, sub_zero, mul_one, div_lt_one (by linarith)]
              linarith
            filter_upwards [(hc.tendsto_atTop.comp hφ'_top).eventually (eventually_gt_atTop 1),
              hk'_pos, hrat_lim.eventually (Ioi_mem_nhds hthr)] with ℓ htc_gt1 hℓk hrat
            change 1 < t_c (φ' ℓ) at htc_gt1
            have htc_pos : 0 < t_c (φ' ℓ) := by linarith
            have hk_floor_gt : (1 + ε) * t (φ' ℓ) - 1 < k' ℓ := by
              exact_mod_cast Nat.sub_one_lt_floor ((1 + ε) * t (φ' ℓ))
            have h_k1d : (1 + ε) * t_c (φ' ℓ) - (1 - δ) < k' ℓ * (1 - δ) := by
              have hmul := mul_lt_mul_of_pos_right hk_floor_gt h1δ
              have heq : ((1 + ε) * t (φ' ℓ) - 1) * (1 - δ) =
                  (1 + ε) * t_c (φ' ℓ) - (1 - δ) := by
                dsimp only [t]; field_simp [h1δ.ne']
              linarith
            have hfac_u : u ℓ = k' ℓ * (1 + w / Real.sqrt (k' ℓ)) := by
              dsimp only [u]
              have hs_ne : Real.sqrt (k' ℓ) ≠ 0 := (Real.sqrt_pos.mpr hℓk).ne'
              have hsq : Real.sqrt (k' ℓ) * Real.sqrt (k' ℓ) = k' ℓ := Real.mul_self_sqrt hℓk.le
              field_simp [hs_ne, hℓk.ne']
              linear_combination w * hsq
            have hmul_pos : 0 < 1 + ε := by linarith
            have h1_mul : (1 + ε / 2) / (1 + ε) * ((1 + ε) * t_c (φ' ℓ)) =
                (1 + ε / 2) * t_c (φ' ℓ) := by
              field_simp [hmul_pos.ne']
            have h2_mul : (1 - (1 - δ) / ((1 + ε) * t_c (φ' ℓ))) * ((1 + ε) * t_c (φ' ℓ)) =
                (1 + ε) * t_c (φ' ℓ) - (1 - δ) := by
              field_simp [hmul_pos.ne', htc_pos.ne']
            have hpos_rhs : 0 ≤ 1 + w / Real.sqrt (k' ℓ) := by
              have hneg_lt : 0 < 1 - (1 - δ) / ((1 + ε) * t_c (φ' ℓ)) := by
                rw [sub_pos, div_lt_one (mul_pos hmul_pos htc_pos)]
                nlinarith
              by_contra! hle
              have := mul_nonpos_of_nonpos_of_nonneg hle.le hneg_lt.le
              linarith [div_pos (by linarith : 0 < 1 + ε / 2) hmul_pos]
            calc (1 + ε / 2) * t_c (φ' ℓ)
                = ((1 + ε / 2) / (1 + ε)) * ((1 + ε) * t_c (φ' ℓ)) := h1_mul.symm
              _ ≤ ((1 + w / Real.sqrt (k' ℓ)) * (1 - (1 - δ) / ((1 + ε) * t_c (φ' ℓ)))) *
                    ((1 + ε) * t_c (φ' ℓ)) :=
                  mul_le_mul_of_nonneg_right hrat.le (mul_pos hmul_pos htc_pos).le
              _ = (1 + w / Real.sqrt (k' ℓ)) * ((1 + ε) * t_c (φ' ℓ) - (1 - δ)) := by
                  rw [mul_assoc, h2_mul]
              _ ≤ (1 + w / Real.sqrt (k' ℓ)) * (k' ℓ * (1 - δ)) :=
                  mul_le_mul_of_nonneg_left h_k1d.le hpos_rhs
              _ = u ℓ * (1 - δ) := by rw [hfac_u]; ring
          filter_upwards
            [hu_pos, (hc.tendsto_atTop.comp hφ'_top).eventually (eventually_gt_atTop 0),
              hu_ge_tc, eventually_atTop.mpr ((Metric.tendsto_atTop.mp hct_tend) (τ / 3) hτ3)] with
            ℓ hℓu htc_pos hge hct_lt
          have hr_eq : Real.toNNReal (u ℓ) = ⟨u ℓ, hℓu.le⟩ := by
            ext; exact Real.coe_toNNReal _ hℓu.le
          have h1 := expectation_poisson_pow_sub_eq (hP (φ' ℓ)) (hπ_prob (φ' ℓ))
            (A (ψ ℓ)) (x (ψ ℓ)) hℓu.le
          rw [← hr_eq] at h1
          have h2 : (P (φ' ℓ) - 1).ctmcMaxTvDist (π (φ' ℓ)) (u ℓ) =
              (Q (φ' ℓ) - 1).ctmcMaxTvDist (π (φ' ℓ)) (u ℓ * (1 - δ)) :=
            ctmcMaxTvDist_deltaLazyMatrix_eq δ (Q (φ' ℓ)) (π (φ' ℓ)) (u ℓ)
          have h3 : (Q (φ' ℓ) - 1).ctmcMaxTvDist (π (φ' ℓ)) (u ℓ * (1 - δ)) ≤
              (Q (φ' ℓ) - 1).ctmcMaxTvDist (π (φ' ℓ)) ((1 + ε / 2) * t_c (φ' ℓ)) :=
            Matrix.ctmcMaxTvDist_antitone (hQ (φ' ℓ)).isMarkovGenerator_sub_one
              (hπ_stat (φ' ℓ)).vecMul_sub_one_eq_zero hge
          have hct_nonneg :
              0 ≤ (Q (φ' ℓ) - 1).ctmcMaxTvDist (π (φ' ℓ)) ((1 + ε / 2) * t_c (φ' ℓ)) :=
            Matrix.ctmcMaxTvDist_nonneg _ _ _
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hct_nonneg] at hct_lt
          exact h1.trans_lt (h2.trans_le h3 |>.trans_lt hct_lt)
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hterm1.and (hterm2.and hterm3))
        refine ⟨N₀, fun ℓ hℓ ↦ ?_⟩
        obtain ⟨h1, h2, h3⟩ := hN₀ ℓ hℓ
        let P_ℓ := poissonMeasure (Real.toNNReal (u ℓ))
        have hi1 : Integrable (fun m ↦ G (X ℓ m) - g (ψ ℓ) (X ℓ m)) P_ℓ :=
          Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 2
            (ae_of_all _ fun m ↦ by
              simpa only [Real.norm_eq_abs] using
                (abs_sub _ _).trans (by linarith [hG_bdd (X ℓ m), hg_bdd (ψ ℓ) (X ℓ m)]))
        have hi2 : Integrable (fun m ↦ g (ψ ℓ) (X ℓ m) - f (ψ ℓ) m) P_ℓ :=
          Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 2
            (ae_of_all _ fun m ↦ by
              simpa only [Real.norm_eq_abs] using
                (abs_sub _ _).trans (by linarith [hg_bdd (ψ ℓ) (X ℓ m), hf_bdd (ψ ℓ) m]))
        have hi3 : Integrable (fun m ↦ f (ψ ℓ) m) P_ℓ :=
          Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
            (ae_of_all _ fun m ↦ by simpa only [Real.norm_eq_abs] using hf_bdd (ψ ℓ) m)
        have hdecomp : ∫ m : ℕ, G_bcf (X ℓ m) ∂P_ℓ =
            (∫ m : ℕ, (G (X ℓ m) - g (ψ ℓ) (X ℓ m)) ∂P_ℓ) +
              (∫ m : ℕ, (g (ψ ℓ) (X ℓ m) - f (ψ ℓ) m) ∂P_ℓ) +
              (∫ m : ℕ, f (ψ ℓ) m ∂P_ℓ) := by
          have hint12 : (∫ m : ℕ, (G (X ℓ m) - g (ψ ℓ) (X ℓ m)) ∂P_ℓ) +
                (∫ m : ℕ, (g (ψ ℓ) (X ℓ m) - f (ψ ℓ) m) ∂P_ℓ) =
              ∫ m : ℕ, ((G (X ℓ m) - g (ψ ℓ) (X ℓ m)) +
                (g (ψ ℓ) (X ℓ m) - f (ψ ℓ) m)) ∂P_ℓ :=
            (integral_add hi1 hi2).symm
          have hint123 : (∫ m : ℕ, ((G (X ℓ m) - g (ψ ℓ) (X ℓ m)) +
                  (g (ψ ℓ) (X ℓ m) - f (ψ ℓ) m)) ∂P_ℓ) +
                (∫ m : ℕ, f (ψ ℓ) m ∂P_ℓ) =
              ∫ m : ℕ, (((G (X ℓ m) - g (ψ ℓ) (X ℓ m)) +
                (g (ψ ℓ) (X ℓ m) - f (ψ ℓ) m)) + f (ψ ℓ) m) ∂P_ℓ :=
            (integral_add (hi1.add hi2) hi3).symm
          rw [hint12, hint123]
          refine integral_congr_ae (ae_of_all _ fun m ↦ ?_)
          change G (X ℓ m) = (G (X ℓ m) - g (ψ ℓ) (X ℓ m)) +
            (g (ψ ℓ) (X ℓ m) - f (ψ ℓ) m) + f (ψ ℓ) m
          ring
        rw [Real.dist_eq, sub_zero, hdecomp]
        have htri := abs_add_le
          ((∫ m : ℕ, (G (X ℓ m) - g (ψ ℓ) (X ℓ m)) ∂P_ℓ) +
            (∫ m : ℕ, (g (ψ ℓ) (X ℓ m) - f (ψ ℓ) m) ∂P_ℓ))
          (∫ m : ℕ, f (ψ ℓ) m ∂P_ℓ)
        have htri2 := abs_add_le
          (∫ m : ℕ, (G (X ℓ m) - g (ψ ℓ) (X ℓ m)) ∂P_ℓ)
          (∫ m : ℕ, (g (ψ ℓ) (X ℓ m) - f (ψ ℓ) m) ∂P_ℓ)
        linarith
      rw [← hG_gauss_eq]
      exact tendsto_nhds_unique hG_gauss_tend hG_po_zero
    have hG0 :=
      gaussianPDFReal_shift_integral_eq_zero_implies_zero G ⟨1, hG_bdd⟩ hG_int_zero 0
    linarith
  · refine Metric.tendsto_atTop.mpr fun η hη ↦ ?_
    let u (n : ℕ) : ℝ := (1 - ε / 2) * t_c n / (1 - δ)
    have hconst_tend :
        Tendsto (fun n ↦ ((1 - ε / 2) / (ε / 2) ^ 2) / t n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht_top
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hc.tendsto_atTop.eventually (eventually_gt_atTop 0)).and
        (((hc.tendsto_lower (half_pos hε₀) (by linarith)).eventually
            (Ioi_mem_nhds (show 1 - η / 2 < 1 by linarith))).and
          (hconst_tend.eventually (Iio_mem_nhds (half_pos hη)))))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨htc_pos, hlo_ct, htail⟩ := hN n hn
    have ht_pos : 0 < t n := div_pos htc_pos h1δ
    have hu_pos : 0 < u n := by
      dsimp only [u]
      exact div_pos (mul_pos (by linarith) htc_pos) h1δ
    have hk_le : (⌊(1 - ε) * t n⌋₊ : ℝ) ≤ (1 - ε) * t n :=
      Nat.floor_le (mul_nonneg (by linarith) ht_pos.le)
    have hdiff_ge : (ε / 2) * t n ≤ u n - (⌊(1 - ε) * t n⌋₊ : ℝ) := by
      have hu_eq : u n = (1 - ε / 2) * t n := by dsimp only [u, t]; ring
      linarith
    have hk_lt_u : (⌊(1 - ε) * t n⌋₊ : ℝ) < u n := by
      have : 0 < (ε / 2) * t n := mul_pos (half_pos hε₀) ht_pos
      linarith
    have hsplit := ctmcMaxTvDist_sub_one_le_poisson_split (hP n) (hπ_P n) (hπ_prob n)
      hu_pos.le ⌊(1 - ε) * t n⌋₊
    have hsum_eq : ∑ m ∈ Finset.range ⌊(1 - ε) * t n⌋₊,
        Real.exp (-(u n)) * (u n ^ m / (m.factorial : ℝ)) =
        (poissonMeasure ⟨u n, hu_pos.le⟩).real {m : ℕ | m < ⌊(1 - ε) * t n⌋₊} :=
      (poissonMeasure_Iio_real_eq_sum (u n) hu_pos.le ⌊(1 - ε) * t n⌋₊).symm
    have hcheb : (poissonMeasure ⟨u n, hu_pos.le⟩).real {m : ℕ | m < ⌊(1 - ε) * t n⌋₊} ≤
        ((1 - ε / 2) / (ε / 2) ^ 2) / t n := by
      refine (poissonMeasure_Iio_real_le_chebyshev hu_pos.le hk_lt_u).trans ?_
      have hu_eq : u n = (1 - ε / 2) * t n := by dsimp only [u, t]; ring
      have hsq : ((ε / 2) * t n) ^ 2 ≤ ((1 - ε / 2) * t n - (⌊(1 - ε) * t n⌋₊ : ℝ)) ^ 2 := by
        rw [← hu_eq]
        exact sq_le_sq' (by linarith [mul_pos (half_pos hε₀) ht_pos]) hdiff_ge
      calc u n / (u n - (⌊(1 - ε) * t n⌋₊ : ℝ)) ^ 2
          ≤ ((1 - ε / 2) * t n) / ((ε / 2) * t n) ^ 2 := by
            rw [hu_eq]
            exact div_le_div_of_nonneg_left (mul_nonneg (by linarith) ht_pos.le)
              (sq_pos_of_pos (mul_pos (half_pos hε₀) ht_pos)) hsq
        _ = ((1 - ε / 2) / (ε / 2) ^ 2) / t n := by
            field_simp [ht_pos.ne']
    have hct_eq : (P n - 1).ctmcMaxTvDist (π n) (u n) =
        (Q n - 1).ctmcMaxTvDist (π n) ((1 - ε / 2) * t_c n) := by
      rw [ctmcMaxTvDist_deltaLazyMatrix_eq]
      congr 1
      dsimp only [u]
      field_simp [h1δ.ne']
    have hlo_disc : 1 - η < (P n).maxTvDist (π n) ⌊(1 - ε) * t n⌋₊ := by
      linarith [hsplit, hsum_eq, hcheb, hct_eq, hlo_ct, htail]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [(hd_bounds n ⌊(1 - ε) * t n⌋₊).2]⟩

/-- Variant of `ProbabilityTheory.hasCutoff_deltaLazyMatrix_of_hasContCutoff` for a family `P`
explicitly equal to `deltaLazyMatrix δ (Q n)`. -/
theorem hasCutoff_of_eq_deltaLazyMatrix_of_hasContCutoff {S : ℕ → Type u}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    {P Q : ∀ n, Matrix (S n) (S n) ℝ} (hQ : ∀ n, IsStochasticMatrix (Q n))
    {π : ∀ n, S n → ℝ} (hπ_prob : ∀ n, IsProbDist (π n))
    (hπ_stat : ∀ n, IsStationaryMeasure (Q n) (π n))
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hPQ : ∀ n, P n = deltaLazyMatrix δ (Q n))
    {t_c : ℕ → ℝ}
    (hc : HasContCutoff (fun n t ↦ (Q n - 1).ctmcMaxTvDist (π n) t) t_c) :
    HasCutoff (fun n k ↦ (P n).maxTvDist (π n) k) (fun n ↦ t_c n / (1 - δ)) := by
  simpa only [hPQ] using
    hasCutoff_deltaLazyMatrix_of_hasContCutoff hQ hπ_prob hπ_stat hδ₀ hδ₁ hc

/-- Asymptotic mixing-time ratio under continuous-time cutoff: for every $\varepsilon \in (0, 1)$,
`ctmcMixingTime (Q n - 1) (π n) ε / ((deltaLazyMatrix δ (Q n)).mixingTime (π n) ε : ℝ) → 1 - δ`.
-/
theorem tendsto_ctmcMixingTime_div_mixingTime_deltaLazyMatrix {S : ℕ → Type u}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    {Q : ∀ n, Matrix (S n) (S n) ℝ} (hQ : ∀ n, IsStochasticMatrix (Q n))
    {π : ∀ n, S n → ℝ} (hπ_prob : ∀ n, IsProbDist (π n))
    (hπ_stat : ∀ n, IsStationaryMeasure (Q n) (π n))
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {t_c : ℕ → ℝ}
    (hc : HasContCutoff (fun n t ↦ (Q n - 1).ctmcMaxTvDist (π n) t) t_c)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Tendsto (fun n ↦
        (Q n - 1).ctmcMixingTime (π n) ε / ((deltaLazyMatrix δ (Q n)).mixingTime (π n) ε : ℝ))
      atTop (𝓝 (1 - δ)) := by
  have hc_ct := hc.tendsto_ctmcMixingTime_div (fun n ↦ (hQ n).isMarkovGenerator_sub_one)
    (fun n ↦ (hπ_stat n).vecMul_sub_one_eq_zero) hε₀ hε₁
  have hc_dt := hasCutoff_deltaLazyMatrix_of_hasContCutoff hQ hπ_prob hπ_stat hδ₀ hδ₁ hc
  have hd_anti : ∀ n, Antitone (fun k ↦ (deltaLazyMatrix δ (Q n)).maxTvDist (π n) k) := fun n ↦
    Matrix.maxTvDist_antitone (isStochasticMatrix_deltaLazyMatrix hδ₀.le hδ₁.le (hQ n))
      (isStationaryMeasure_deltaLazyMatrix δ (hπ_stat n))
  have hc_mix := (hc_dt.tendsto_profileMixingTime_div hd_anti hε₀ hε₁).congr fun n ↦ by
    rw [profileMixingTime_maxTvDist_eq_mixingTime]
  have hdiv : Tendsto (fun n ↦
      ((Q n - 1).ctmcMixingTime (π n) ε / t_c n) /
        (((deltaLazyMatrix δ (Q n)).mixingTime (π n) ε : ℝ) / (t_c n / (1 - δ))) * (1 - δ))
      atTop (𝓝 ((1 / 1) * (1 - δ))) :=
    (hc_ct.div hc_mix one_ne_zero).mul_const (1 - δ)
  rw [div_one, one_mul] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hc.tendsto_atTop.eventually (eventually_gt_atTop 0),
    hc_mix.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n htc_pos hmix_pos
  have h1δ_ne : 1 - δ ≠ 0 := sub_ne_zero.mpr hδ₁.ne.symm
  have hmix_ne : ((deltaLazyMatrix δ (Q n)).mixingTime (π n) ε : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hmix_pos
    linarith
  field_simp [htc_pos.ne', h1δ_ne, hmix_ne]

/-- Reciprocal asymptotic mixing-time ratio under continuous-time cutoff: for every
$\varepsilon \in (0, 1)$,
`((deltaLazyMatrix δ (Q n)).mixingTime (π n) ε : ℝ) / (Q n - 1).ctmcMixingTime (π n) ε →
(1 - δ)⁻¹`. -/
theorem tendsto_mixingTime_deltaLazyMatrix_div_ctmcMixingTime {S : ℕ → Type u}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    {Q : ∀ n, Matrix (S n) (S n) ℝ} (hQ : ∀ n, IsStochasticMatrix (Q n))
    {π : ∀ n, S n → ℝ} (hπ_prob : ∀ n, IsProbDist (π n))
    (hπ_stat : ∀ n, IsStationaryMeasure (Q n) (π n))
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {t_c : ℕ → ℝ}
    (hc : HasContCutoff (fun n t ↦ (Q n - 1).ctmcMaxTvDist (π n) t) t_c)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Tendsto (fun n ↦
        ((deltaLazyMatrix δ (Q n)).mixingTime (π n) ε : ℝ) / (Q n - 1).ctmcMixingTime (π n) ε)
      atTop (𝓝 ((1 - δ)⁻¹)) :=
  ((tendsto_ctmcMixingTime_div_mixingTime_deltaLazyMatrix hQ hπ_prob hπ_stat hδ₀ hδ₁ hc hε₀
    hε₁).inv₀ (sub_ne_zero.mpr hδ₁.ne.symm)).congr fun _ ↦ inv_div _ _

/-- Variant of `ProbabilityTheory.tendsto_ctmcMixingTime_div_mixingTime_deltaLazyMatrix` for a
family `P` explicitly equal to `deltaLazyMatrix δ (Q n)`. -/
theorem tendsto_ctmcMixingTime_div_mixingTime_of_eq_deltaLazyMatrix {S : ℕ → Type u}
    [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    {P Q : ∀ n, Matrix (S n) (S n) ℝ} (hQ : ∀ n, IsStochasticMatrix (Q n))
    {π : ∀ n, S n → ℝ} (hπ_prob : ∀ n, IsProbDist (π n))
    (hπ_stat : ∀ n, IsStationaryMeasure (Q n) (π n))
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hPQ : ∀ n, P n = deltaLazyMatrix δ (Q n))
    {t_c : ℕ → ℝ}
    (hc : HasContCutoff (fun n t ↦ (Q n - 1).ctmcMaxTvDist (π n) t) t_c)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Tendsto (fun n ↦ (Q n - 1).ctmcMixingTime (π n) ε / ((P n).mixingTime (π n) ε : ℝ))
      atTop (𝓝 (1 - δ)) := by
  simpa only [hPQ] using
    tendsto_ctmcMixingTime_div_mixingTime_deltaLazyMatrix hQ hπ_prob hπ_stat hδ₀ hδ₁ hc hε₀ hε₁

end LazyCutoffTransfer

end ProbabilityTheory

end
