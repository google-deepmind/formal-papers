module

public import PaperLib.Probability.ExtremeValue.JaeschkeSupremum

import PaperLib.Probability.ExtremeValue.JaeschkeBridgeReduction
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Independence.InfinitePi

/-!
# Jaeschke's Extreme-Value Theorem for the Standardized Uniform Empirical Process

Formalizes Jaeschke's (1979) Gumbel extreme-value limit theorem for the supremum
$$V_n = \sup_{0 < t < 1} \frac{\sqrt{n}\,|\hat{F}_n(t) - t|}{\sqrt{t(1 - t)}}$$
of the standardized (Anderson–Darling / Chibisov-weighted) uniform empirical process over $(0, 1)$,
together with almost-everywhere measurability and product-law reduction of the normalized Jaeschke
statistic $a_n V_n - b_n$, the exact degenerate $n = 1$ distribution law, a constant-sample-size
sharpness counterexample, and weak-convergence, cumulative distribution function,
iterated-logarithm concentration, Chibisov divergence, and infinite-product corollaries, all proved
unconditionally under standard Lean axioms.

## Main results

* `ProbabilityTheory.aemeasurable_jaeschke_stat`,
  `ProbabilityTheory.hasLaw_jaeschke_stat_eq_map_pi`: almost-everywhere measurability of the
  normalized Jaeschke statistic $a_n V_n - b_n$ and canonical pushforward law identification on
  $\mathrm{Uniform}(0, 1)^{\otimes n}$.
* `ProbabilityTheory.measureReal_jaeschke_stat_fin_one`,
  `ProbabilityTheory.not_tendsto_jaeschke_of_const_sample_size_one`: exact degenerate $n = 1$
  distribution law at $\frac{1}{2} \log \pi$ and sharpness counterexample refuting the Gumbel
  limit when the row sample size $k_m \equiv 1$ fails to diverge.
* `ProbabilityTheory.jaeschke_weighted_empirical_supremum_limit`: unconditional proof of
  D. Jaeschke, *The asymptotic distribution of the supremum of the standardized empirical
  distribution function on subintervals*, *Ann. Statist.* **7** (1979), no. 1, 108–115, Theorem 1,
  establishing $a_{k_m} V_{k_m} - b_{k_m} \xrightarrow{d} \mathrm{Gumbel}(\log 2, 1)$ as
  $k_m \to \infty$ for triangular arrays of mutually independent $\mathrm{Uniform}(0, 1)$
  observations.
* `ProbabilityTheory.jaeschke_weighted_empirical_supremum_limit_hasLaw`,
  `ProbabilityTheory.cdf_tendsto_jaeschke_weighted_empirical_supremum_limit`,
  `ProbabilityTheory.tendsto_measureReal_inv_jaeschkeScale_mul_stdUniformEmpiricalSup_sub_one`,
  `ProbabilityTheory.chibisov_tendsto_measureReal_stdUniformEmpiricalSup_le`,
  `ProbabilityTheory.jaeschke_weighted_empirical_supremum_limit_infinitePi`:
  consequences transferring the limit to arbitrary $\mathrm{Gumbel}(\log 2, 1)$ targets, pointwise
  CDF convergence $\to \exp(-2 e^{-x})$, iterated-logarithm concentration
  $a_{k_m}^{-1} V_{k_m} \xrightarrow{P} 1$, Chibisov's divergence $V_{k_m} \xrightarrow{P} +\infty$,
  and realization on the countable product space $\mathrm{Uniform}(0, 1)^{\otimes \mathbb{N}}$.

## References

* D. Jaeschke, *The asymptotic distribution of the supremum of the standardized empirical
  distribution function on subintervals*, *Ann. Statist.* **7** (1979), no. 1, 108–115, Theorem 1.
* Dietmar Ferger, *On the supremum and its location of the standardized uniform empirical
  process*, arXiv:2512.17674 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Probability
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Measurability, canonical product law, `n = 1` base case, and sample-size sharpness -/

section StatApi

universe u

/-- Almost-everywhere measurability of the normalized Jaeschke statistic
`ω ↦ jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n` whenever each
coordinate `X i` is `P`-almost-everywhere measurable, proved under standard Lean axioms. -/
theorem aemeasurable_jaeschke_stat
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) :
    AEMeasurable
      (fun ω ↦ jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n)
      P :=
  (aemeasurable_const.mul
    ((measurable_stdUniformEmpiricalSup n).comp_aemeasurable (aemeasurable_pi_iff.mpr hX))).sub
    aemeasurable_const

/-- For any mutually independent family `X : Fin n → Ω → ℝ` of `uniformMeasure 0 1` random
variables under `P`, the normalized Jaeschke statistic has the pushforward law of
`x ↦ jaeschkeScale n * stdUniformEmpiricalSup n x - jaeschkeShift n` under the product measure
`Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1`, proved under standard Lean axioms. -/
theorem hasLaw_jaeschke_stat_eq_map_pi
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P) :
    HasLaw
      (fun ω ↦ jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n)
      ((Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).map
        (fun x ↦ jaeschkeScale n * stdUniformEmpiricalSup n x - jaeschkeShift n))
      P := by
  have hf : Measurable
      (fun x : Fin n → ℝ ↦ jaeschkeScale n * stdUniformEmpiricalSup n x - jaeschkeShift n) :=
    (measurable_const.mul (measurable_stdUniformEmpiricalSup n)).sub measurable_const
  exact (hasLaw_map hf.aemeasurable).comp (hX_indep.hasLaw_pi hX_law)

end StatApi

section BaseCaseAndSharpness

private lemma jaeschkeShift_one_eq : jaeschkeShift 1 = -(1 / 2 : ℝ) * Real.log Real.pi := by
  simp [jaeschkeShift_def]

private lemma jaeschke_stat_one_eq {α : Type*} (x : Fin 1 → α → ℝ) (ω : α) :
    jaeschkeScale 1 * stdUniformEmpiricalSup 1 (fun i ↦ x i ω) - jaeschkeShift 1 =
      (1 / 2 : ℝ) * Real.log Real.pi := by
  rw [jaeschkeScale_one, zero_mul, zero_sub, jaeschkeShift_one_eq]
  ring

/-- **Exact `n = 1` base case for the normalized Jaeschke statistic**: because `jaeschkeScale 1 = 0`
and `jaeschkeShift 1 = -(1 / 2) * Real.log Real.pi`, the normalized statistic at sample size
`n = 1` collapses identically to the positive constant `(1 / 2) * Real.log Real.pi`, yielding a
degenerate step cumulative distribution function under standard Lean axioms. -/
theorem measureReal_jaeschke_stat_fin_one (y : ℝ) :
    (Measure.pi fun _ : Fin 1 ↦ uniformMeasure 0 1).real
      {x : Fin 1 → ℝ | jaeschkeScale 1 * stdUniformEmpiricalSup 1 x - jaeschkeShift 1 ≤ y} =
      if y < (1 / 2 : ℝ) * Real.log Real.pi then 0 else 1 := by
  have hval : ∀ x : Fin 1 → ℝ,
      jaeschkeScale 1 * stdUniformEmpiricalSup 1 x - jaeschkeShift 1 =
        (1 / 2 : ℝ) * Real.log Real.pi := fun x ↦ by
    rw [jaeschkeScale_one, zero_mul, zero_sub, jaeschkeShift_one_eq]
    ring
  simp_rw [hval]
  split_ifs with hy
  · have hemp : {x : Fin 1 → ℝ | (1 / 2 : ℝ) * Real.log Real.pi ≤ y} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      linarith
    rw [hemp, measureReal_empty]
  · have huniv : {x : Fin 1 → ℝ | (1 / 2 : ℝ) * Real.log Real.pi ≤ y} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      linarith
    rw [huniv, probReal_univ]

/-- **Sharpness of the diverging sample-size hypothesis `Tendsto k atTop atTop`**: on the countable
product probability space `(ℕ → ℝ, Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1)` with
constant sample-size sequence `k m = 1` and single-observation rows `X m i ω = ω 0`, every row is
mutually independent with exact `uniformMeasure 0 1` marginals, yet `k` fails to diverge to `atTop`
and the normalized Jaeschke statistic fails to converge in distribution to
`gumbelMeasure (Real.log 2) 1`, proved under standard Lean axioms. -/
theorem not_tendsto_jaeschke_of_const_sample_size_one :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
    let k : ℕ → ℕ := fun _ ↦ 1
    let X : (m : ℕ) → Fin (k m) → (ℕ → ℝ) → ℝ := fun _ _ ω ↦ ω 0
    ¬ Tendsto k atTop atTop ∧
      (∀ m, iIndepFun (X m) P) ∧
      (∀ m i, HasLaw (X m i) (uniformMeasure 0 1) P) ∧
      ¬ TendstoInDistribution
        (fun m ω ↦
          jaeschkeScale (k m) * stdUniformEmpiricalSup (k m) (fun i ↦ X m i ω) -
            jaeschkeShift (k m))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gumbelMeasure (Real.log 2) 1) := by
  intro P k X
  have hnot_k : ¬ Tendsto k atTop atTop := by
    intro hk
    obtain ⟨m, hm⟩ := (hk.eventually_ge_atTop 2).exists
    change 2 ≤ 1 at hm
    omega
  have hindep : ∀ m, iIndepFun (X m) P := fun _ ↦
    (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1)).precomp
      (Function.injective_of_subsingleton (fun _ : Fin 1 ↦ 0))
  have hlaw : ∀ m i, HasLaw (X m i) (uniformMeasure 0 1) P := fun _ _ ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1) 0).hasLaw
  have hnot_dist : ¬ TendstoInDistribution
      (fun m ω ↦
        jaeschkeScale (k m) * stdUniformEmpiricalSup (k m) (fun i ↦ X m i ω) -
          jaeschkeShift (k m))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gumbelMeasure (Real.log 2) 1) := by
    intro hdist
    have hcdf0 := cdf_tendsto_of_tendstoInDistribution_gumbel_log_two hdist 0
    have hpos : 0 < (1 / 2 : ℝ) * Real.log Real.pi := by
      have hlog : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.two_le_pi])
      positivity
    have hzero : (fun m : ℕ ↦ P.real
        {ω : ℕ → ℝ |
          jaeschkeScale (k m) * stdUniformEmpiricalSup (k m) (fun i ↦ X m i ω) -
            jaeschkeShift (k m) ≤ 0}) = fun _ ↦ 0 := by
      ext m
      have hconst : ∀ ω : ℕ → ℝ,
          jaeschkeScale (k m) * stdUniformEmpiricalSup (k m) (fun i ↦ X m i ω) -
            jaeschkeShift (k m) = (1 / 2 : ℝ) * Real.log Real.pi :=
        jaeschke_stat_one_eq (X m)
      simp_rw [hconst]
      have hemp : {ω : ℕ → ℝ | (1 / 2 : ℝ) * Real.log Real.pi ≤ 0} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        linarith
      rw [hemp, measureReal_empty]
    rw [hzero] at hcdf0
    exact (Real.exp_pos _).ne' (tendsto_nhds_unique hcdf0 tendsto_const_nhds)
  exact ⟨hnot_k, hindep, hlaw, hnot_dist⟩

end BaseCaseAndSharpness

/-! ### 2. Jaeschke's (1979) extreme-value theorem and weak-limit corollaries -/

section JaeschkeMainTheorem

universe u v

/-- **Jaeschke's Extreme-Value Limit for the Standardized Uniform Empirical Process**
(D. Jaeschke, *The asymptotic distribution of the supremum of the standardized empirical
distribution function on subintervals*, *Ann. Statist.* **7** (1979), no. 1, 108–115, Theorem 1):
for any sequence of probability spaces `(Ω m, P m)`, sample sizes `k m → ∞`, and triangular array
`X m : Fin (k m) → Ω m → ℝ` of row-wise mutually independent random variables with marginal law
`uniformMeasure 0 1`, the affinely normalized standardized empirical supremum
`jaeschkeScale (k m) * stdUniformEmpiricalSup (k m) (fun i ↦ X m i ω) - jaeschkeShift (k m)`
converges in distribution as `m → ∞` to `gumbelMeasure (Real.log 2) 1` (with cumulative
distribution function `x ↦ exp (-2 * exp (-x))`). -/
theorem jaeschke_weighted_empirical_supremum_limit
    {Ω : ℕ → Type u} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {X : (m : ℕ) → Fin (k m) → Ω m → ℝ}
    (hX_indep : ∀ m, iIndepFun (X m) (P m))
    (hX_law : ∀ m i, HasLaw (X m i) (uniformMeasure 0 1) (P m)) :
    TendstoInDistribution
      (fun m ω ↦
        jaeschkeScale (k m) * stdUniformEmpiricalSup (k m) (fun i ↦ X m i ω) -
          jaeschkeShift (k m))
      atTop (id : ℝ → ℝ) P (gumbelMeasure (Real.log 2) 1) := by
  have hX_meas : ∀ m, AEMeasurable
      (fun ω ↦ jaeschkeScale (k m) * stdUniformEmpiricalSup (k m) (fun i ↦ X m i ω) -
        jaeschkeShift (k m)) (P m) := fun m ↦
    aemeasurable_jaeschke_stat (fun i ↦ (hX_law m i).aemeasurable)
  refine TendstoInDistribution.of_tendsto_cdf hX_meas aemeasurable_id fun x ↦ ?_
  have htarget :
      cdf ((gumbelMeasure (Real.log 2) 1).map (id : ℝ → ℝ)) x = Real.exp (-2 * Real.exp (-x)) := by
    rw [Measure.map_id, cdf_eq_real, measureReal_def, gumbelMeasure_Iic zero_lt_one,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    congr 1
    rw [div_one, neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [htarget]
  refine ((PaperLib.ProbabilityTheory.tendsto_cdf_jaeschke_canonical x).comp hk).congr fun m ↦ ?_
  dsimp only [Function.comp_def]
  have hlaw_m := hasLaw_jaeschke_stat_eq_map_pi (hX_indep m) (hX_law m)
  have hmeas_g : Measurable
      (fun z : Fin (k m) → ℝ ↦
        jaeschkeScale (k m) * stdUniformEmpiricalSup (k m) z - jaeschkeShift (k m)) :=
    (measurable_const.mul (measurable_stdUniformEmpiricalSup (k m))).sub measurable_const
  rw [cdf_eq_real, hlaw_m.map_eq, measureReal_def, measureReal_def,
    Measure.map_apply hmeas_g measurableSet_Iic]
  rfl

/-- Transfer of Jaeschke's extreme-value limit to any target random variable `Y : Ω' → ℝ` having
law `gumbelMeasure (Real.log 2) 1` under `P'`. -/
theorem jaeschke_weighted_empirical_supremum_limit_hasLaw
    {Ω : ℕ → Type u} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {X : (m : ℕ) → Fin (k m) → Ω m → ℝ}
    (hX_indep : ∀ m, iIndepFun (X m) (P m))
    (hX_law : ∀ m i, HasLaw (X m i) (uniformMeasure 0 1) (P m))
    {Ω' : Type v} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gumbelMeasure (Real.log 2) 1) P') :
    TendstoInDistribution
      (fun m ω ↦
        jaeschkeScale (k m) * stdUniformEmpiricalSup (k m) (fun i ↦ X m i ω) -
          jaeschkeShift (k m))
      atTop Y P P' := by
  have hmain := jaeschke_weighted_empirical_supremum_limit hk hX_indep hX_law
  refine ⟨hmain.forall_aemeasurable, hY.aemeasurable, ?_⟩
  have hlim_eq :
      (P'.map Y).toProbabilityMeasure =
        ((gumbelMeasure (Real.log 2) 1).map id).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).mpr (hY.map_eq.trans Measure.map_id.symm)
  rw [hlim_eq]
  exact hmain.tendsto

/-- Pointwise convergence of the cumulative distribution functions of the normalized standardized
uniform empirical supremum to `x ↦ exp (-2 * exp (-x))` for every `x : ℝ`. -/
theorem cdf_tendsto_jaeschke_weighted_empirical_supremum_limit
    {Ω : ℕ → Type u} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {X : (m : ℕ) → Fin (k m) → Ω m → ℝ}
    (hX_indep : ∀ m, iIndepFun (X m) (P m))
    (hX_law : ∀ m i, HasLaw (X m i) (uniformMeasure 0 1) (P m))
    (x : ℝ) :
    Tendsto
      (fun m ↦
        (P m).real
          {ω | jaeschkeScale (k m) * stdUniformEmpiricalSup (k m) (fun i ↦ X m i ω) -
            jaeschkeShift (k m) ≤ x})
      atTop (𝓝 (Real.exp (-2 * Real.exp (-x)))) :=
  cdf_tendsto_of_tendstoInDistribution_gumbel_log_two
    (jaeschke_weighted_empirical_supremum_limit hk hX_indep hX_law) x

/-- Weak law of large numbers at the iterated-logarithm scale `√(2 log log k_m)` for the
standardized uniform empirical supremum: for every `ε > 0`,
`P_m(|(jaeschkeScale (k m))⁻¹ * V_{k_m} - 1| ≥ ε) → 0` as `m → ∞`, without requiring strict
measurability of the coordinates beyond `HasLaw`. -/
theorem tendsto_measureReal_inv_jaeschkeScale_mul_stdUniformEmpiricalSup_sub_one
    {Ω : ℕ → Type u} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)}
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {X : (m : ℕ) → Fin (k m) → Ω m → ℝ}
    (hX_indep : ∀ m, iIndepFun (X m) (P m))
    (hX_law : ∀ m i, HasLaw (X m i) (uniformMeasure 0 1) (P m))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun m ↦
        (P m).real
          {ω | ε ≤ |(jaeschkeScale (k m))⁻¹ *
            stdUniformEmpiricalSup (k m) (fun i ↦ X m i ω) - 1|})
      atTop (𝓝 0) := by
  let unifPi : (m : ℕ) → Measure (Fin (k m) → ℝ) :=
    fun m ↦ Measure.pi fun _ : Fin (k m) ↦ uniformMeasure 0 1
  let coord : (m : ℕ) → Fin (k m) → (Fin (k m) → ℝ) → ℝ := fun _ i x ↦ x i
  have hcoord_law : ∀ m i, HasLaw (coord m i) (uniformMeasure 0 1) (unifPi m) := fun m i ↦
    (measurePreserving_eval (fun _ : Fin (k m) ↦ uniformMeasure 0 1) i).hasLaw
  have hcoord_indep : ∀ m, iIndepFun (coord m) (unifPi m) := fun m ↦
    (iIndepFun_iff_hasLaw_pi_pi (hcoord_law m)).mpr HasLaw.id
  have hdist_pi :=
    jaeschke_weighted_empirical_supremum_limit hk hcoord_indep hcoord_law
  have hlim_pi :=
    tendsto_measureReal_inv_jaeschkeScale_mul_sub_one_of_jaeschke_limit
      hk (fun m ↦ measurable_stdUniformEmpiricalSup (k m)) hdist_pi hε
  refine hlim_pi.congr fun m ↦ ?_
  have hpi_law : HasLaw (fun ω i ↦ X m i ω) (unifPi m) (P m) :=
    (hX_indep m).hasLaw_pi (hX_law m)
  have hm_set : MeasurableSet
      {x : Fin (k m) → ℝ |
        ε ≤ |(jaeschkeScale (k m))⁻¹ * stdUniformEmpiricalSup (k m) x - 1|} := by
    have hm_fn : Measurable
        (fun x : Fin (k m) → ℝ ↦
          |(jaeschkeScale (k m))⁻¹ * stdUniformEmpiricalSup (k m) x - 1|) :=
      continuous_abs.measurable.comp
        ((measurable_const.mul (measurable_stdUniformEmpiricalSup (k m))).sub measurable_const)
    exact hm_fn measurableSet_Ici
  exact (hpi_law.measureReal_eq hm_set).symm

/-- **Chibisov's divergence in probability** for triangular arrays of mutually independent
`uniformMeasure 0 1` random variables: as `k m → ∞`, for every real threshold `M : ℝ`,
`P_m(stdUniformEmpiricalSup (k m) (fun i ↦ X m i ω) ≤ M) → 0`. -/
theorem chibisov_tendsto_measureReal_stdUniformEmpiricalSup_le
    {Ω : ℕ → Type u} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {X : (m : ℕ) → Fin (k m) → Ω m → ℝ}
    (hX_indep : ∀ m, iIndepFun (X m) (P m))
    (hX_law : ∀ m i, HasLaw (X m i) (uniformMeasure 0 1) (P m))
    (M : ℝ) :
    Tendsto
      (fun m ↦ (P m).real {ω | stdUniformEmpiricalSup (k m) (fun i ↦ X m i ω) ≤ M})
      atTop (𝓝 0) :=
  chibisov_tendsto_measureReal_le_of_jaeschke_limit hk
    (jaeschke_weighted_empirical_supremum_limit hk hX_indep hX_law) M

end JaeschkeMainTheorem

section InfinitePiRealization

/-- Concrete realization of Jaeschke's extreme-value theorem on the canonical countable product
space `(ℕ → ℝ, Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1)` along `n → ∞`, certifying
joint non-vacuity of all hypotheses on an intended infinite-sample probability space. -/
theorem jaeschke_weighted_empirical_supremum_limit_infinitePi :
    TendstoInDistribution
      (fun n (ω : ℕ → ℝ) ↦
        jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ ω i) - jaeschkeShift n)
      atTop (id : ℝ → ℝ)
      (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1)
      (gumbelMeasure (Real.log 2) 1) :=
  jaeschke_weighted_empirical_supremum_limit (k := id) tendsto_id
    (fun _ ↦ (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1)).precomp
      Fin.val_injective)
    (fun _ i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1) i).hasLaw)

end InfinitePiRealization

end ProbabilityTheory
