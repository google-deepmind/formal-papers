/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.BernoulliConvolution
import PaperLib.MeasureTheory.Measure.L2DensityCriterion
import PaperLib.Probability.Distributions.BernoulliTransversality
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Solomyak's Theorem on Almost-Everywhere Absolute Continuity of Bernoulli Convolutions

This module proves Boris Solomyak's theorem (1995) resolving the Erdős--Kahane--Salem problem for
symmetric Bernoulli convolutions `ProbabilityTheory.bernoulliConvolution c`: for Lebesgue-almost
every contraction parameter $c \in (1/2, 1)$, the measure $\nu_c$ is absolutely continuous with
respect to Lebesgue measure on `ℝ` and its Radon--Nikodym derivative lies in $L^2(\mathbb{R})$.

The proof follows the Peres--Solomyak transversality method under standard Lean axioms:
1. Using Fatou's lemma, Tonelli's theorem, and the diagonal $L^2$ density criterion
   (`MeasureTheory.ac_and_memLp_two_of_liminf_diagonal_lt_top`), any thinned Bernoulli convolution
   satisfying a uniform power-series transversality bound with a summable series of sublevel
   weights has an $L^2(\mathbb{R})$ density almost everywhere on `[a, b]`.
2. Applying this to the unthinned series on `[a, 16 / 25]` (for `1 / 2 < a ≤ 16 / 25`) and the
   modulo-$3$ thinned series on `[635 / 1000, 71 / 100]` (together with additive convolution
   stability `MeasureTheory.map_add_ac_and_memLp_two_of_left`) establishes the result on
   `(1 / 2, 71 / 100)`.
3. Power-splitting (`thinnedBernoulliConvolution_mod_eq_pow`) together with differentiability of
   $x \mapsto x^{1 / m}$ extends almost-everywhere absolute continuity with $L^2$ density from
   `(1 / 2, 71 / 100)` to the full supercritical interval `(1 / 2, 1)`.

We also prove direct consequences (almost-everywhere non-singularity and concrete existence of
parameters in `(1 / 2, 1)` with square-integrable density) alongside three boundary and sharpness
results: absolute continuity with $L^2$ density at the critical boundary $c = 1 / 2$, failure of
almost-everywhere absolute continuity on the subcritical interval `(0, 1 / 2)`, and failure of
universal (`∀ c`) absolute continuity on `(1 / 2, 1)` witnessed by the reciprocal golden ratio.

## Main declarations

* `ProbabilityTheory.solomyak_bernoulliConvolution_ae_ac_memLp_two`: Solomyak's theorem giving
  Lebesgue-almost-everywhere absolute continuity and $L^2(\mathbb{R})$ Radon--Nikodym density of
  `bernoulliConvolution c` on `Set.Ioo (1 / 2 : ℝ) 1`.
* `ProbabilityTheory.ae_bernoulliConvolution_absolutelyContinuous_Ioo`,
  `ProbabilityTheory.exists_mem_Ioo_half_one_bernoulliConvolution_ac_memLp_two`:
  consequences for non-singularity and parameter existence in `(1 / 2, 1)`.
* `ProbabilityTheory.bernoulliConvolution_half_ac_and_memLp_two`,
  `ProbabilityTheory.not_ae_bernoulliConvolution_ac_Ioo_zero_half`,
  `ProbabilityTheory.not_forall_mem_Ioo_half_one_bernoulliConvolution_ac`: boundary and
  hypothesis-sharpness theorems.

## References

* Delia Coculescu, Médéric Motte, Huyên Pham, *Opinion dynamics in communities with major
  influencers and implicit social influence via mean-field approximation*, arXiv:2306.16553
  (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Step 1: Fatou--Tonelli diagonal energy bound for thinned Bernoulli convolutions -/

private lemma measurable_thinnedBernoulliSeries_uncurry (P : ℕ → Bool) :
    Measurable (fun q : ℝ × (ℕ → Bool) ↦ thinnedBernoulliSeries P q.1 q.2) := by
  let term : ℕ → ℝ × (ℕ → Bool) → ℝ := fun k q ↦
    if P k then q.1 ^ (k + 1) * (if q.2 k then (1 : ℝ) else -1) else 0
  have hterm_meas : ∀ k : ℕ, Measurable (term k) := by
    intro k
    by_cases hPk : P k = true
    · have hsign : Measurable (fun q : ℝ × (ℕ → Bool) ↦ if q.2 k then (1 : ℝ) else (-1 : ℝ)) :=
        (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).measurable
          |>.comp ((measurable_pi_apply k).comp measurable_snd)
      have hpow : Measurable (fun q : ℝ × (ℕ → Bool) ↦ q.1 ^ (k + 1)) :=
        (continuous_pow (k + 1)).measurable.comp measurable_fst
      have hmul : Measurable (fun q : ℝ × (ℕ → Bool) ↦
          q.1 ^ (k + 1) * (if q.2 k then (1 : ℝ) else -1)) := hpow.mul hsign
      simpa only [term, hPk, ↓reduceIte] using hmul
    · simp [term, hPk]
  let S : ℕ → ℝ × (ℕ → Bool) → ℝ := fun N q ↦
    if |q.1| < 1 then ∑ k ∈ Finset.range N, term k q else 0
  have hS_meas : ∀ N : ℕ, Measurable (S N) := by
    intro N
    have hset : MeasurableSet {q : ℝ × (ℕ → Bool) | |q.1| < 1} :=
      measurableSet_lt (continuous_abs.measurable.comp measurable_fst) measurable_const
    exact Measurable.ite hset (Finset.measurable_sum (Finset.range N) fun k _ ↦ hterm_meas k)
      measurable_const
  have hS_tendsto : ∀ q : ℝ × (ℕ → Bool),
      Tendsto (fun N ↦ S N q) atTop (𝓝 (thinnedBernoulliSeries P q.1 q.2)) := by
    intro q
    by_cases hq : |q.1| < 1
    · have hsum : Summable (fun k : ℕ ↦ term k q) := by
        refine Summable.of_norm_bounded (g := fun k : ℕ ↦ |q.1| ^ (k + 1)) ?_ fun k ↦ ?_
        · exact (summable_geometric_of_lt_one (abs_nonneg q.1) hq).mul_left |q.1|
            |>.congr fun k ↦ by rw [pow_succ']
        · dsimp only [term]
          by_cases hPk : P k = true
          · simp only [hPk, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_pow]
            cases q.2 k <;> simp
          · simp [hPk, pow_nonneg (abs_nonneg q.1)]
      simpa only [S, hq, ↓reduceIte, thinnedBernoulliSeries_of_abs_lt_one P hq, term] using
        hsum.hasSum.tendsto_sum_nat
    · have h1 : 1 ≤ |q.1| := not_lt.mp hq
      simp [S, hq, thinnedBernoulliSeries_of_one_le_abs P h1]
  exact measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr hS_tendsto)

private lemma measurable_thinnedBernoulliSeries_diff (P : ℕ → Bool) :
    Measurable (fun x : ℝ × ((ℕ → Bool) × (ℕ → Bool)) ↦
      thinnedBernoulliSeries P x.1 x.2.1 - thinnedBernoulliSeries P x.1 x.2.2) := by
  have h1 : Measurable (fun x : ℝ × ((ℕ → Bool) × (ℕ → Bool)) ↦
      thinnedBernoulliSeries P x.1 x.2.1) :=
    (measurable_thinnedBernoulliSeries_uncurry P).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable (fun x : ℝ × ((ℕ → Bool) × (ℕ → Bool)) ↦
      thinnedBernoulliSeries P x.1 x.2.2) :=
    (measurable_thinnedBernoulliSeries_uncurry P).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact h1.sub h2

private lemma prod_thinnedBernoulliConvolution_diag (P : ℕ → Bool) (c ρ : ℝ) :
    ((thinnedBernoulliConvolution P c).prod (thinnedBernoulliConvolution P c))
        {q : ℝ × ℝ | |q.1 - q.2| < 2 * ρ} =
      (MeasureTheory.cantorUniformMeasure.prod MeasureTheory.cantorUniformMeasure)
        {p : (ℕ → Bool) × (ℕ → Bool) |
          |thinnedBernoulliSeries P c p.1 - thinnedBernoulliSeries P c p.2| < 2 * ρ} := by
  have hmeas : Measurable (thinnedBernoulliSeries P c) := measurable_thinnedBernoulliSeries P c
  have hprod : (thinnedBernoulliConvolution P c).prod (thinnedBernoulliConvolution P c) =
      (MeasureTheory.cantorUniformMeasure.prod MeasureTheory.cantorUniformMeasure).map
        (Prod.map (thinnedBernoulliSeries P c) (thinnedBernoulliSeries P c)) := by
    rw [thinnedBernoulliConvolution_def]
    exact Measure.map_prod_map _ _ hmeas hmeas
  have hset : MeasurableSet {q : ℝ × ℝ | |q.1 - q.2| < 2 * ρ} :=
    measurableSet_lt (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
      measurable_const
  rw [hprod, Measure.map_apply (hmeas.prodMap hmeas) hset]
  rfl

private lemma measurableSet_firstDiff_event (P : ℕ → Bool) (k : ℕ) :
    MeasurableSet
      {p : (ℕ → Bool) × (ℕ → Bool) |
        (∀ j < k, P j = true → p.1 j = p.2 j) ∧ p.1 k ≠ p.2 k} := by
  have hpre : MeasurableSet
      {p : (ℕ → Bool) × (ℕ → Bool) | ∀ j < k, P j = true → p.1 j = p.2 j} := by
    have heq : {p : (ℕ → Bool) × (ℕ → Bool) | ∀ j < k, P j = true → p.1 j = p.2 j} =
        ⋂ j ∈ (Finset.range k).filter (fun j ↦ P j = true),
          {p : (ℕ → Bool) × (ℕ → Bool) | p.1 j = p.2 j} := by
      ext p; simp
    rw [heq]
    exact Finset.measurableSet_biInter _ fun j _ ↦
      measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_fst)
        ((measurable_pi_apply j).comp measurable_snd)
  have hne : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 k ≠ p.2 k} :=
    (measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst)
      ((measurable_pi_apply k).comp measurable_snd)).compl
  exact hpre.inter hne

private lemma ae_thinned_ac_memLp_two_of_transversal (P : ℕ → Bool)
    (hP_inf : ∀ N, ∃ k ≥ N, P k = true) {a b C : ℝ} (ha : 0 < a) (hb : b < 1)
    (hC : 0 < C)
    (htrans : ∀ k, P k = true → ∀ ω₁ ω₂ : ℕ → Bool,
      (∀ j < k, P j = true → ω₁ j = ω₂ j) → ω₁ k ≠ ω₂ k → ∀ r > 0,
        volume {c ∈ Set.Icc a b |
          |thinnedBernoulliSeries P c ω₁ - thinnedBernoulliSeries P c ω₂| < 2 * r} ≤
          ENNReal.ofReal (C * r / a ^ (k + 1)))
    (hsum : ∑' k : ℕ,
      (if P k = true then
        (2 : ℝ≥0∞)⁻¹ ^ (countTrueBefore P k + 1) * ENNReal.ofReal (C / (2 * a ^ (k + 1)))
      else 0) < ⊤) :
    ∀ᵐ c ∂(Measure.restrict volume (Set.Icc a b)),
      thinnedBernoulliConvolution P c ≪ volume ∧
        MemLp (fun x : ℝ ↦ ((thinnedBernoulliConvolution P c).rnDeriv volume x).toReal)
          2 volume := by
  let ν : Measure ℝ := Measure.restrict volume (Set.Icc a b)
  let μ2 : Measure ((ℕ → Bool) × (ℕ → Bool)) :=
    MeasureTheory.cantorUniformMeasure.prod MeasureTheory.cantorUniformMeasure
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by positivity
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hadd
  let S : ℕ → Set (ℝ × ((ℕ → Bool) × (ℕ → Bool))) := fun n ↦
    {x | |thinnedBernoulliSeries P x.1 x.2.1 - thinnedBernoulliSeries P x.1 x.2.2| < 2 * r n}
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦
    measurableSet_lt (continuous_abs.measurable.comp (measurable_thinnedBernoulliSeries_diff P))
      measurable_const
  let Φ : ℕ → ℝ × ((ℕ → Bool) × (ℕ → Bool)) → ℝ≥0∞ := fun n ↦ (S n).indicator 1
  have hΦ_meas : ∀ n : ℕ, Measurable (Φ n) := fun n ↦ measurable_const.indicator (hS_meas n)
  let g : ℕ → ℝ → ℝ≥0∞ := fun n c ↦
    ENNReal.ofReal (1 / (2 * r n)) *
      ((thinnedBernoulliConvolution P c).prod (thinnedBernoulliConvolution P c))
        {q : ℝ × ℝ | |q.1 - q.2| < 2 * r n}
  have hg_eq : ∀ n c, g n c = ENNReal.ofReal (1 / (2 * r n)) * ∫⁻ p, Φ n (c, p) ∂μ2 := by
    intro n c
    dsimp only [g]
    rw [prod_thinnedBernoulliConvolution_diag P c (r n)]
    congr 1
    have hsec : MeasurableSet (Prod.mk c ⁻¹' S n) :=
      (measurable_const.prodMk measurable_id) (hS_meas n)
    have hind : (fun p ↦ Φ n (c, p)) = (Prod.mk c ⁻¹' S n).indicator 1 := by
      funext p; by_cases hp : (c, p) ∈ S n <;> simp [Φ, hp]
    rw [hind, lintegral_indicator_one hsec]
    rfl
  have hg_meas : ∀ n : ℕ, Measurable (g n) := by
    intro n
    have hfun : g n = fun c ↦ ENNReal.ofReal (1 / (2 * r n)) * ∫⁻ p, Φ n (c, p) ∂μ2 :=
      funext (hg_eq n)
    rw [hfun]
    exact measurable_const.mul (hΦ_meas n).lintegral_prod_right'
  let B : ℝ≥0∞ := ∑' k : ℕ,
    if P k = true then
      (2 : ℝ≥0∞)⁻¹ ^ (countTrueBefore P k + 1) * ENNReal.ofReal (C / (2 * a ^ (k + 1)))
    else 0
  let E : ℕ → Set ((ℕ → Bool) × (ℕ → Bool)) := fun k ↦
    if P k = true then
      {p | (∀ j < k, P j = true → p.1 j = p.2 j) ∧ p.1 k ≠ p.2 k}
    else ∅
  have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := by
    intro k
    dsimp only [E]
    split_ifs
    · exact measurableSet_firstDiff_event P k
    · exact MeasurableSet.empty
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp1 hp2
    dsimp only [E] at hp1 hp2
    split_ifs at hp1 hp2 with h1 h2
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hp1.2 (hp2.1 k₁ hlt h1)
      · exact hp2.2 (hp1.1 k₂ hgt h2)
    · exact hp2
    · exact hp1
    · exact hp1
  have hcompl_null : μ2 (⋃ k : ℕ, E k)ᶜ = 0 := by
    refine measure_mono_null (fun p hp ↦ ?_) (cantorUniformMeasure_prod_eq_on_pred_eq_zero P hP_inf)
    intro k hPk
    by_contra hne
    have hex : ∃ j : ℕ, P j = true ∧ p.1 j ≠ p.2 j := ⟨k, hPk, hne⟩
    classical
    let k₀ := Nat.find hex
    have hk₀ : P k₀ = true ∧ p.1 k₀ ≠ p.2 k₀ := Nat.find_spec hex
    have hpE : p ∈ E k₀ := by
      dsimp only [E]
      simp only [hk₀.1, ↓reduceIte]
      refine ⟨fun j hjk hPj ↦ ?_, hk₀.2⟩
      by_contra hneq
      exact Nat.find_min hex hjk ⟨hPj, hneq⟩
    exact hp (Set.mem_iUnion.mpr ⟨k₀, hpE⟩)
  have hint_le : ∀ n : ℕ, ∫⁻ c, g n c ∂ν ≤ B := by
    intro n
    have hswap : ∫⁻ c, g n c ∂ν =
        ENNReal.ofReal (1 / (2 * r n)) * ∫⁻ p, (∫⁻ c, Φ n (c, p) ∂ν) ∂μ2 := by
      calc ∫⁻ c, g n c ∂ν
          = ∫⁻ c, ENNReal.ofReal (1 / (2 * r n)) * ∫⁻ p, Φ n (c, p) ∂μ2 ∂ν :=
            lintegral_congr (hg_eq n)
        _ = ENNReal.ofReal (1 / (2 * r n)) * ∫⁻ c, ∫⁻ p, Φ n (c, p) ∂μ2 ∂ν :=
            lintegral_const_mul _ (hΦ_meas n).lintegral_prod_right'
        _ = ENNReal.ofReal (1 / (2 * r n)) * ∫⁻ p, ∫⁻ c, Φ n (c, p) ∂ν ∂μ2 := by
            rw [lintegral_lintegral_swap (f := fun c p ↦ Φ n (c, p)) (hΦ_meas n).aemeasurable]
    rw [hswap]
    have hinner : ∀ p : (ℕ → Bool) × (ℕ → Bool),
        ∫⁻ c, Φ n (c, p) ∂ν =
          volume {c ∈ Set.Icc a b |
            |thinnedBernoulliSeries P c p.1 - thinnedBernoulliSeries P c p.2| < 2 * r n} := by
      intro p
      have hsec : MeasurableSet {c : ℝ | (c, p) ∈ S n} :=
        (measurable_id.prodMk measurable_const) (hS_meas n)
      have hind : (fun c ↦ Φ n (c, p)) = {c : ℝ | (c, p) ∈ S n}.indicator 1 := by
        funext c; by_cases hc : (c, p) ∈ S n <;> simp [Φ, hc]
      rw [hind, lintegral_indicator_one hsec, Measure.restrict_apply hsec]
      congr 1; ext c; simp [S, and_comm]
    have hsplit : ∫⁻ p, (∫⁻ c, Φ n (c, p) ∂ν) ∂μ2 =
        ∑' k : ℕ, ∫⁻ p in E k, (∫⁻ c, Φ n (c, p) ∂ν) ∂μ2 := by
      have hae_univ : (⋃ k : ℕ, E k : Set ((ℕ → Bool) × (ℕ → Bool))) =ᵐ[μ2] Set.univ :=
        ae_eq_univ.mpr hcompl_null
      rw [← setLIntegral_univ, ← setLIntegral_congr hae_univ, lintegral_iUnion hE_meas hE_disj]
    rw [hsplit, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k ↦ ?_
    by_cases hPk : P k = true
    · simp only [hPk, ↓reduceIte]
      have hterm_le : ∫⁻ p in E k, (∫⁻ c, Φ n (c, p) ∂ν) ∂μ2 ≤
          ENNReal.ofReal (C * r n / a ^ (k + 1)) * μ2 (E k) := by
        calc ∫⁻ p in E k, (∫⁻ c, Φ n (c, p) ∂ν) ∂μ2
            ≤ ∫⁻ _ in E k, ENNReal.ofReal (C * r n / a ^ (k + 1)) ∂μ2 := by
              refine setLIntegral_mono' (hE_meas k) fun p hp ↦ ?_
              rw [hinner p]
              dsimp only [E] at hp
              simp only [hPk, ↓reduceIte] at hp
              exact htrans k hPk p.1 p.2 hp.1 hp.2 (r n) (hr_pos n)
          _ = ENNReal.ofReal (C * r n / a ^ (k + 1)) * μ2 (E k) := setLIntegral_const _ _
      have hμ2E : μ2 (E k) = (2 : ℝ≥0∞)⁻¹ ^ (countTrueBefore P k + 1) := by
        dsimp only [E]
        simp only [hPk, ↓reduceIte]
        exact cantorUniformMeasure_prod_firstDiff_eq P hPk
      calc ENNReal.ofReal (1 / (2 * r n)) * ∫⁻ p in E k, (∫⁻ c, Φ n (c, p) ∂ν) ∂μ2
          ≤ ENNReal.ofReal (1 / (2 * r n)) *
              (ENNReal.ofReal (C * r n / a ^ (k + 1)) * μ2 (E k)) :=
            mul_le_mul_right hterm_le _
        _ = (2 : ℝ≥0∞)⁻¹ ^ (countTrueBefore P k + 1) *
              (ENNReal.ofReal (1 / (2 * r n)) * ENNReal.ofReal (C * r n / a ^ (k + 1))) := by
            rw [hμ2E]; ring
        _ = (2 : ℝ≥0∞)⁻¹ ^ (countTrueBefore P k + 1) *
              ENNReal.ofReal (C / (2 * a ^ (k + 1))) := by
            congr 1
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hr_ne : r n ≠ 0 := (hr_pos n).ne'
            have ha_ne : a ^ (k + 1) ≠ 0 := (pow_pos ha _).ne'
            field_simp [hr_ne, ha_ne]
    · simp [E, hPk]
  have hliminf_int : ∫⁻ c, liminf (fun n ↦ g n c) atTop ∂ν < ⊤ := by
    calc ∫⁻ c, liminf (fun n ↦ g n c) atTop ∂ν
        ≤ liminf (fun n ↦ ∫⁻ c, g n c ∂ν) atTop := lintegral_liminf_le hg_meas
      _ ≤ liminf (fun _ : ℕ ↦ B) atTop := liminf_le_liminf (Eventually.of_forall hint_le)
      _ = B := liminf_const B
      _ < ⊤ := hsum
  have hae_fin : ∀ᵐ c ∂ν, liminf (fun n ↦ g n c) atTop < ⊤ :=
    ae_lt_top (Measurable.liminf hg_meas) hliminf_int.ne
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae_fin] with c hc hfin
  have hc0 : 0 < c := ha.trans_le hc.1
  have hc1 : c < 1 := hc.2.trans_lt hb
  have hc_abs : |c| < 1 := by rwa [abs_of_pos hc0]
  have hR_nonneg : 0 ≤ |c| / (1 - |c|) := div_nonneg (abs_nonneg c) (by linarith)
  exact MeasureTheory.ac_and_memLp_two_of_liminf_diagonal_lt_top hR_nonneg
    (thinnedBernoulliConvolution_compl_Icc_eq_zero P hc_abs) hr_pos hr_tendsto hfin

/-! ### Step 2: Unthinned and 3-thinned intervals covering `(1 / 2, 71 / 100)` -/

private lemma ae_bernoulliConvolution_ac_memLp_two_Icc_unthinned {a : ℝ} (ha : 1 / 2 < a)
    (hab : a ≤ 16 / 25) :
    ∀ᵐ c ∂(Measure.restrict volume (Set.Icc a (16 / 25))),
      bernoulliConvolution c ≪ volume ∧
        MemLp (fun x : ℝ ↦ ((bernoulliConvolution c).rnDeriv volume x).toReal) 2 volume := by
  have ha0 : 0 < a := by linarith
  have hC : 0 < 20 / a ^ 4 := by positivity
  have hthinned := ae_thinned_ac_memLp_two_of_transversal (fun _ ↦ true)
    (fun N ↦ ⟨N, le_rfl, rfl⟩) ha0 (by norm_num : (16 / 25 : ℝ) < 1) hC ?_ ?_
  · filter_upwards [hthinned] with c hc
    simpa only [thinnedBernoulliConvolution_true] using hc
  · intro k _ ω₁ ω₂ hpre hne r hr
    let f : ℕ → ℝ := fun m ↦
      (if ω₁ k then (1 : ℝ) else -1) *
        ((if ω₁ (k + m) then (1 : ℝ) else -1) - (if ω₂ (k + m) then (1 : ℝ) else -1)) / 2
    have hf : ∀ m : ℕ, |f m| ≤ 1 := fun m ↦ by
      simpa [f] using abs_thinnedBernoulliDiffCoeff_le_one (fun _ ↦ true) ω₁ ω₂ k m
    have hsub : {c ∈ Set.Icc a (16 / 25) |
        |thinnedBernoulliSeries (fun _ ↦ true) c ω₁ -
          thinnedBernoulliSeries (fun _ ↦ true) c ω₂| < 2 * r} ⊆
        {c ∈ Set.Icc a (16 / 25) | |1 + ∑' n : ℕ, f (n + 1) * c ^ (n + 1)| < r / a ^ (k + 1)} := by
      rintro c ⟨hc, hlt⟩
      refine ⟨hc, ?_⟩
      have hc0 : 0 < c := ha0.trans_le hc.1
      have hc1 : c < 1 := hc.2.trans_lt (by norm_num)
      have hc_abs : |c| < 1 := by rwa [abs_of_pos hc0]
      rw [thinnedBernoulliSeries_sub_eq_factor (fun _ ↦ true) hc_abs ω₁ ω₂ rfl hpre hne] at hlt
      simp only [↓reduceIte] at hlt
      have hpow_le : a ^ (k + 1) ≤ |c| ^ (k + 1) := by
        rw [abs_of_pos hc0]
        exact pow_le_pow_left₀ ha0.le hc.1 (k + 1)
      have hterm_nonneg : 0 ≤ |1 + ∑' n : ℕ, f (n + 1) * c ^ (n + 1)| := abs_nonneg _
      have hmul_lt : 2 * a ^ (k + 1) * |1 + ∑' n : ℕ, f (n + 1) * c ^ (n + 1)| < 2 * r := by
        calc 2 * a ^ (k + 1) * |1 + ∑' n : ℕ, f (n + 1) * c ^ (n + 1)|
            ≤ 2 * |c| ^ (k + 1) * |1 + ∑' n : ℕ, f (n + 1) * c ^ (n + 1)| := by
              gcongr
          _ < 2 * r := by
              simpa [f, add_assoc] using hlt
      rw [lt_div_iff₀ (pow_pos ha0 (k + 1))]
      linarith
    calc volume {c ∈ Set.Icc a (16 / 25) |
            |thinnedBernoulliSeries (fun _ ↦ true) c ω₁ -
              thinnedBernoulliSeries (fun _ ↦ true) c ω₂| < 2 * r}
        ≤ volume {c ∈ Set.Icc a (16 / 25) |
            |1 + ∑' n : ℕ, f (n + 1) * c ^ (n + 1)| < r / a ^ (k + 1)} := measure_mono hsub
      _ ≤ ENNReal.ofReal (20 * (r / a ^ (k + 1)) / a ^ 4) :=
          volume_sublevel_powerSeries_unthinned ha0 hab hf (div_pos hr (pow_pos ha0 _))
      _ = ENNReal.ofReal ((20 / a ^ 4) * r / a ^ (k + 1)) := by congr 1; ring
  · have hq_lt : ENNReal.ofReal (1 / (2 * a)) < 1 := by
      rw [ENNReal.ofReal_lt_one]
      rw [div_lt_one (by linarith)]
      linarith
    have hterm : ∀ k : ℕ,
        (2 : ℝ≥0∞)⁻¹ ^ (countTrueBefore (fun _ ↦ true) k + 1) *
          ENNReal.ofReal ((20 / a ^ 4) / (2 * a ^ (k + 1))) ≤
          ENNReal.ofReal ((20 / a ^ 4) / 2) * (ENNReal.ofReal (1 / (2 * a))) ^ k := by
      intro k
      have hcnt : countTrueBefore (fun _ ↦ true) k = k := by
        rw [countTrueBefore_def]; simp
      rw [hcnt]
      have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
          one_div]
      rw [h2inv, ← ENNReal.ofReal_pow (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (1 / 2 : ℝ) ^ (k + 1) * (20 / a ^ 4 / (2 * a ^ (k + 1))) =
          (20 / a ^ 4 / 2) * (1 / (2 * a)) ^ k * (1 / (2 * a)) := by
        rw [one_div_pow, one_div_pow, mul_pow, pow_succ (2 : ℝ) k, pow_succ a k]
        have ha_ne : a ≠ 0 := ha0.ne'
        field_simp [ha_ne]
      rw [h1]
      have hfac : 1 / (2 * a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      exact mul_le_of_le_one_right (by positivity) hfac
    calc ∑' k : ℕ,
          (if (true : Bool) = true then
            (2 : ℝ≥0∞)⁻¹ ^ (countTrueBefore (fun _ ↦ true) k + 1) *
              ENNReal.ofReal ((20 / a ^ 4) / (2 * a ^ (k + 1)))
          else 0)
        ≤ ∑' k : ℕ, ENNReal.ofReal ((20 / a ^ 4) / 2) * (ENNReal.ofReal (1 / (2 * a))) ^ k := by
          refine tsum_le_tsum fun k ↦ ?_
          simpa only [↓reduceIte] using hterm k
      _ = ENNReal.ofReal ((20 / a ^ 4) / 2) * ∑' k : ℕ, (ENNReal.ofReal (1 / (2 * a))) ^ k :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal ((20 / a ^ 4) / 2) * (1 - ENNReal.ofReal (1 / (2 * a)))⁻¹ := by
          rw [ENNReal.tsum_geometric]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq_lt))

private lemma two_mul_div_three_le_countTrueBefore_mod3 (k : ℕ) :
    2 * (k / 3) ≤ countTrueBefore (fun j ↦ decide (j % 3 ≠ 2)) k := by
  let P3 : ℕ → Bool := fun j ↦ decide (j % 3 ≠ 2)
  have hmul : ∀ q : ℕ, 2 * q ≤ countTrueBefore P3 (3 * q) := by
    intro q
    induction q with
    | zero => simp [countTrueBefore_def]
    | succ q ih =>
        rw [countTrueBefore_def] at ih ⊢
        have hstep : 3 * (q + 1) = 3 * q + 1 + 1 + 1 := by omega
        rw [hstep, Finset.range_add_one, Finset.range_add_one, Finset.range_add_one,
          Finset.filter_insert, Finset.filter_insert, Finset.filter_insert]
        have hm0 : P3 (3 * q) = true := by simp [P3]
        have hm1 : P3 (3 * q + 1) = true := by simp [P3]
        have hm2 : P3 (3 * q + 2) = false := by simp [P3]
        simp only [hm0, hm1, hm2, Bool.false_eq_true, ↓reduceIte]
        have hnot0 : 3 * q ∉ Finset.filter (fun j ↦ P3 j = true) (Finset.range (3 * q)) := by simp
        have hnot1' : 3 * q + 1 ∉
            insert (3 * q) (Finset.filter (fun j ↦ P3 j = true) (Finset.range (3 * q))) := by
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
          omega
        rw [Finset.card_insert_of_notMem hnot1', Finset.card_insert_of_notMem hnot0]
        omega
  have hmono : countTrueBefore P3 (3 * (k / 3)) ≤ countTrueBefore P3 k := by
    rw [countTrueBefore_def, countTrueBefore_def]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
  exact (hmul (k / 3)).trans hmono

private lemma ae_bernoulliConvolution_ac_memLp_two_Icc_mod3 :
    ∀ᵐ c ∂(Measure.restrict volume (Set.Icc (635 / 1000 : ℝ) (71 / 100))),
      bernoulliConvolution c ≪ volume ∧
        MemLp (fun x : ℝ ↦ ((bernoulliConvolution c).rnDeriv volume x).toReal) 2 volume := by
  let P3 : ℕ → Bool := fun j ↦ decide (j % 3 ≠ 2)
  let a : ℝ := 635 / 1000
  have ha0 : 0 < a := by norm_num [a]
  have hab : a ≤ 71 / 100 := by norm_num [a]
  have hC : 0 < 20 / a ^ 6 := by positivity
  have hthinned := ae_thinned_ac_memLp_two_of_transversal P3
    (fun N ↦ ⟨3 * N, by omega, by simp [P3]⟩) ha0 (by norm_num : (71 / 100 : ℝ) < 1) hC ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hthinned] with c hc hth
    have hc_abs : |c| < 1 := by
      rw [abs_of_pos (ha0.trans_le hc.1)]
      exact hc.2.trans_lt (by norm_num)
    rw [bernoulliConvolution_eq_map_add_thinned P3 hc_abs]
    exact MeasureTheory.map_add_ac_and_memLp_two_of_left hth.1 hth.2
  · intro k hPk ω₁ ω₂ hpre hne r hr
    let f : ℕ → ℝ := fun m ↦
      if P3 (k + m) then
        (if ω₁ k then (1 : ℝ) else -1) *
          ((if ω₁ (k + m) then (1 : ℝ) else -1) - (if ω₂ (k + m) then (1 : ℝ) else -1)) / 2
      else 0
    have hf : ∀ m : ℕ, |f m| ≤ 1 := fun m ↦ abs_thinnedBernoulliDiffCoeff_le_one P3 ω₁ ω₂ k m
    have hsub : {c ∈ Set.Icc a (71 / 100) |
        |thinnedBernoulliSeries P3 c ω₁ - thinnedBernoulliSeries P3 c ω₂| < 2 * r} ⊆
        {c ∈ Set.Icc a (71 / 100) | |1 + ∑' n : ℕ, f (n + 1) * c ^ (n + 1)| < r / a ^ (k + 1)} := by
      rintro c ⟨hc, hlt⟩
      refine ⟨hc, ?_⟩
      have hc0 : 0 < c := ha0.trans_le hc.1
      have hc1 : c < 1 := hc.2.trans_lt (by norm_num)
      have hc_abs : |c| < 1 := by rwa [abs_of_pos hc0]
      rw [thinnedBernoulliSeries_sub_eq_factor P3 hc_abs ω₁ ω₂ hPk hpre hne] at hlt
      have hpow_le : a ^ (k + 1) ≤ |c| ^ (k + 1) := by
        rw [abs_of_pos hc0]
        exact pow_le_pow_left₀ ha0.le hc.1 (k + 1)
      have hmul_lt : 2 * a ^ (k + 1) * |1 + ∑' n : ℕ, f (n + 1) * c ^ (n + 1)| < 2 * r := by
        calc 2 * a ^ (k + 1) * |1 + ∑' n : ℕ, f (n + 1) * c ^ (n + 1)|
            ≤ 2 * |c| ^ (k + 1) * |1 + ∑' n : ℕ, f (n + 1) * c ^ (n + 1)| := by
              gcongr
          _ < 2 * r := by
              simpa [f, add_assoc] using hlt
      rw [lt_div_iff₀ (pow_pos ha0 (k + 1))]
      linarith
    have hk_mod : k % 3 = 0 ∨ k % 3 = 1 := by
      have hne2 : k % 3 ≠ 2 := by simpa [P3] using hPk
      omega
    have hvol : volume {c ∈ Set.Icc a (71 / 100) |
        |1 + ∑' n : ℕ, f (n + 1) * c ^ (n + 1)| < r / a ^ (k + 1)} ≤
        ENNReal.ofReal (20 * (r / a ^ (k + 1)) / a ^ 6) := by
      rcases hk_mod with h0 | h1
      · refine volume_sublevel_powerSeries_mod3_ne_two ha0 hab hf ?_ (div_pos hr (pow_pos ha0 _))
        intro m hm
        have hfalse : P3 (k + m) = false := by simp [P3]; omega
        simp [f, hfalse]
      · refine volume_sublevel_powerSeries_mod3_ne_one ha0 hab hf ?_ (div_pos hr (pow_pos ha0 _))
        intro m hm
        have hfalse : P3 (k + m) = false := by simp [P3]; omega
        simp [f, hfalse]
    calc volume {c ∈ Set.Icc a (71 / 100) |
            |thinnedBernoulliSeries P3 c ω₁ - thinnedBernoulliSeries P3 c ω₂| < 2 * r}
        ≤ volume {c ∈ Set.Icc a (71 / 100) |
            |1 + ∑' n : ℕ, f (n + 1) * c ^ (n + 1)| < r / a ^ (k + 1)} := measure_mono hsub
      _ ≤ ENNReal.ofReal (20 * (r / a ^ (k + 1)) / a ^ 6) := hvol
      _ = ENNReal.ofReal ((20 / a ^ 6) * r / a ^ (k + 1)) := by congr 1; ring
  · let q : ℝ≥0∞ := ENNReal.ofReal (1 / (4 * a ^ 3))
    have hq_lt : q < 1 := by
      dsimp only [q, a]
      rw [ENNReal.ofReal_lt_one]
      norm_num
    let M : ℝ≥0∞ := ENNReal.ofReal ((20 / a ^ 6) / (2 * a ^ 3))
    have hterm : ∀ k : ℕ,
        (if P3 k = true then
          (2 : ℝ≥0∞)⁻¹ ^ (countTrueBefore P3 k + 1) *
            ENNReal.ofReal ((20 / a ^ 6) / (2 * a ^ (k + 1)))
        else 0) ≤ M * q ^ (k / 3) := by
      intro k
      split_ifs with hPk
      · have hcnt : 2 * (k / 3) ≤ countTrueBefore P3 k + 1 :=
          (two_mul_div_three_le_countTrueBefore_mod3 k).trans (Nat.le_succ _)
        have hpow_le : (2 : ℝ≥0∞)⁻¹ ^ (countTrueBefore P3 k + 1) ≤
            (2 : ℝ≥0∞)⁻¹ ^ (2 * (k / 3)) :=
          pow_le_pow_right_of_le_one (by norm_num) hcnt
        have hpow_a : a ^ (3 * (k / 3) + 3) ≤ a ^ (k + 1) :=
          pow_le_pow_of_le_one ha0.le (by norm_num [a]) (by omega)
        have hdiv_le : (20 / a ^ 6) / (2 * a ^ (k + 1)) ≤
            (20 / a ^ 6) / (2 * a ^ (3 * (k / 3) + 3)) := by
          gcongr
        calc (2 : ℝ≥0∞)⁻¹ ^ (countTrueBefore P3 k + 1) *
              ENNReal.ofReal ((20 / a ^ 6) / (2 * a ^ (k + 1)))
            ≤ (2 : ℝ≥0∞)⁻¹ ^ (2 * (k / 3)) *
                ENNReal.ofReal ((20 / a ^ 6) / (2 * a ^ (3 * (k / 3) + 3))) :=
              mul_le_mul' hpow_le (ENNReal.ofReal_le_ofReal hdiv_le)
          _ = M * q ^ (k / 3) := by
              have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
                rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one,
                  ENNReal.ofReal_ofNat, one_div]
              dsimp only [M, q]
              rw [h2inv, ← ENNReal.ofReal_pow (by norm_num),
                ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_pow (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [pow_add, pow_mul, pow_mul]
              have ha_ne : a ≠ 0 := ha0.ne'
              have h14 : ((1 / 2 : ℝ) ^ 2) ^ (k / 3) = (1 / 4 : ℝ) ^ (k / 3) := by norm_num
              rw [h14, one_div_pow, one_div_pow, mul_pow]
              field_simp [ha_ne]
      · exact bot_le
    let e : ℕ × Fin 3 ≃ ℕ :=
      { toFun := fun p ↦ 3 * p.1 + p.2.val
        invFun := fun k ↦ (k / 3, ⟨k % 3, Nat.mod_lt k (by norm_num)⟩)
        left_inv := fun ⟨m, ⟨r, hr⟩⟩ ↦ by
          ext <;> dsimp <;> omega
        right_inv := fun k ↦ by dsimp; omega }
    have hsum_div : ∑' k : ℕ, q ^ (k / 3) = 3 * ∑' m : ℕ, q ^ m := by
      rw [← e.tsum_eq]
      have hcongr : (fun p : ℕ × Fin 3 ↦ q ^ (e p / 3)) = fun p : ℕ × Fin 3 ↦ q ^ p.1 := by
        funext ⟨m, ⟨r, hr⟩⟩
        dsimp [e]
        congr 1
        omega
      rw [hcongr, tsum_prod']
      simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [ENNReal.tsum_mul_left]
      simp
    calc ∑' k : ℕ,
          (if P3 k = true then
            (2 : ℝ≥0∞)⁻¹ ^ (countTrueBefore P3 k + 1) *
              ENNReal.ofReal ((20 / a ^ 6) / (2 * a ^ (k + 1)))
          else 0)
        ≤ ∑' k : ℕ, M * q ^ (k / 3) := tsum_le_tsum hterm
      _ = M * ∑' k : ℕ, q ^ (k / 3) := ENNReal.tsum_mul_left
      _ = M * (3 * (1 - q)⁻¹) := by rw [hsum_div, ENNReal.tsum_geometric]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top (by simp) (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq_lt)))

private lemma volume_bad_inter_Ioo_half_seventyOne_eq_zero :
    volume {c ∈ Set.Ioo (1 / 2 : ℝ) (71 / 100) |
      ¬ (bernoulliConvolution c ≪ volume ∧
        MemLp (fun x : ℝ ↦ ((bernoulliConvolution c).rnDeriv volume x).toReal) 2 volume)} = 0 := by
  let Q : ℝ → Prop := fun c ↦
    bernoulliConvolution c ≪ volume ∧
      MemLp (fun x : ℝ ↦ ((bernoulliConvolution c).rnDeriv volume x).toReal) 2 volume
  let Bad : Set ℝ := {c | ¬ Q c}
  have hmod3 : volume (Bad ∩ Set.Icc (635 / 1000 : ℝ) (71 / 100)) = 0 := by
    have hae := ae_bernoulliConvolution_ac_memLp_two_Icc_mod3
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hae
    convert hae using 2
    ext c; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Bad, Q, not_imp]; tauto
  have hunth : ∀ n : ℕ,
      volume (Bad ∩ Set.Icc (1 / 2 + 1 / ((n : ℝ) + 10)) (16 / 25)) = 0 := by
    intro n
    have ha : (1 / 2 : ℝ) < 1 / 2 + 1 / ((n : ℝ) + 10) := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 10) := by positivity
      linarith
    have hab : 1 / 2 + 1 / ((n : ℝ) + 10) ≤ (16 / 25 : ℝ) := by
      have hden : (10 : ℝ) ≤ (n : ℝ) + 10 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hle : 1 / ((n : ℝ) + 10) ≤ (1 / 10 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) hden
      linarith
    have hae := ae_bernoulliConvolution_ac_memLp_two_Icc_unthinned ha hab
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hae
    convert hae using 2
    ext c; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Bad, Q, not_imp]; tauto
  have hsub : {c ∈ Set.Ioo (1 / 2 : ℝ) (71 / 100) | ¬ Q c} ⊆
      (Bad ∩ Set.Icc (635 / 1000 : ℝ) (71 / 100)) ∪
        ⋃ n : ℕ, Bad ∩ Set.Icc (1 / 2 + 1 / ((n : ℝ) + 10)) (16 / 25) := by
    rintro c ⟨⟨hc1, hc2⟩, hbad⟩
    by_cases hge : (635 / 1000 : ℝ) ≤ c
    · exact Or.inl ⟨hbad, hge, hc2.le⟩
    · refine Or.inr ?_
      have hpos : 0 < c - 1 / 2 := by linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      refine Set.mem_iUnion.mpr ⟨n, hbad, ?_, by linarith⟩
      have hden : (n : ℝ) + 1 ≤ (n : ℝ) + 10 := by linarith
      have hle : 1 / ((n : ℝ) + 10) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hden
      linarith
  exact measure_mono_null hsub (measure_union_null hmod3 (measure_iUnion_null hunth))

/-! ### Step 3: Power-splitting extension from `(1 / 2, 71 / 100)` to `(1 / 2, 1)` -/

private lemma exists_pow_mem_Ioo_half_seventyOne {c : ℝ} (hc1 : 1 / 2 < c) (hc2 : c < 1) :
    ∃ m : ℕ, c ^ (m + 1) ∈ Set.Ioo (1 / 2 : ℝ) (71 / 100) := by
  by_cases hlt : c < 71 / 100
  · exact ⟨0, by rw [zero_add, pow_one]; exact ⟨hc1, hlt⟩⟩
  · push Not at hlt
    have hc0 : 0 ≤ c := by linarith
    have htend : Tendsto (fun n : ℕ ↦ c ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc2
    have hev : ∀ᶠ n : ℕ in atTop, c ^ n < 1 / 2 :=
      htend.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨N, hN⟩ := hev.exists
    have hex : ∃ n : ℕ, c ^ n ≤ 1 / 2 := ⟨N, hN.le⟩
    classical
    let k := Nat.find hex
    have hk_le : c ^ k ≤ 1 / 2 := Nat.find_spec hex
    have hk_ne0 : k ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hk_le; norm_num at hk_le
    have hk_ne1 : k ≠ 1 := by
      intro h1; rw [h1, pow_one] at hk_le; linarith
    have hk_ge2 : 2 ≤ k := by omega
    refine ⟨k - 2, ?_, ?_⟩
    · have hkm1 : k - 2 + 1 < k := by omega
      exact not_le.mp (Nat.find_min hex hkm1)
    · have heq : k - 2 + 1 + 1 = k := by omega
      have hmul : c ^ (k - 2 + 1) * (71 / 100) ≤ 1 / 2 := by
        calc c ^ (k - 2 + 1) * (71 / 100)
            ≤ c ^ (k - 2 + 1) * c := by gcongr
          _ = c ^ k := by rw [← pow_succ, heq]
          _ ≤ 1 / 2 := hk_le
      linarith

private lemma bernoulliConvolution_ac_memLp_two_of_pow {c : ℝ} (hc1 : 0 < c) (hc2 : c < 1)
    {m : ℕ} (hm : 1 ≤ m)
    (hpow : bernoulliConvolution (c ^ m) ≪ volume ∧
      MemLp (fun x : ℝ ↦ ((bernoulliConvolution (c ^ m)).rnDeriv volume x).toReal) 2 volume) :
    bernoulliConvolution c ≪ volume ∧
      MemLp (fun x : ℝ ↦ ((bernoulliConvolution c).rnDeriv volume x).toReal) 2 volume := by
  have hc_abs : |c| < 1 := by rwa [abs_of_pos hc1]
  rw [bernoulliConvolution_eq_map_add_thinned (fun k ↦ decide ((k + 1) % m = 0)) hc_abs,
    thinnedBernoulliConvolution_mod_eq_pow hm hc_abs]
  exact MeasureTheory.map_add_ac_and_memLp_two_of_left hpow.1 hpow.2

/-! ### Main theorems and sharpness results -/

private lemma not_ac_and_mutuallySingular_probabilityMeasure {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hac : μ ≪ ν) (hsing : μ ⟂ₘ ν) : False := by
  rcases hsing with ⟨S, _, hμS, hνSc⟩
  have hμSc : μ Sᶜ = 0 := hac hνSc
  have huniv : μ Set.univ = 0 := by
    rw [← Set.union_compl_self S]
    exact measure_union_null hμS hμSc
  rw [measure_univ] at huniv
  exact one_ne_zero huniv

/-- **Solomyak's theorem on Bernoulli convolutions** (Solomyak 1995): for Lebesgue-almost every
parameter $c \in (1/2, 1)$, the symmetric Bernoulli convolution $\nu_c$ is absolutely continuous
with respect to Lebesgue measure on $\mathbb{R}$ and its Radon--Nikodym density belongs to
$L^2(\mathbb{R})$. -/
theorem solomyak_bernoulliConvolution_ae_ac_memLp_two :
    ∀ᵐ c ∂(Measure.restrict volume (Set.Ioo (1 / 2 : ℝ) 1)),
      bernoulliConvolution c ≪ volume ∧
        MemLp (fun x : ℝ ↦ ((bernoulliConvolution c).rnDeriv volume x).toReal) 2 volume := by
  let Q : ℝ → Prop := fun c ↦
    bernoulliConvolution c ≪ volume ∧
      MemLp (fun x : ℝ ↦ ((bernoulliConvolution c).rnDeriv volume x).toReal) 2 volume
  let Bad : Set ℝ := {c ∈ Set.Ioo (1 / 2 : ℝ) 1 | ¬ Q c}
  let Bad₀ : Set ℝ := {c ∈ Set.Ioo (1 / 2 : ℝ) (71 / 100) | ¬ Q c}
  have hBad₀_null : volume Bad₀ = 0 := volume_bad_inter_Ioo_half_seventyOne_eq_zero
  have himg_null : ∀ m : ℕ,
      volume ((fun x : ℝ ↦ x ^ (1 / ((m + 1 : ℕ) : ℝ))) '' Bad₀) = 0 := by
    intro m
    let f : ℝ → ℝ := fun x ↦ x ^ (1 / ((m + 1 : ℕ) : ℝ))
    have hdiff : DifferentiableOn ℝ f Bad₀ := by
      intro x hx
      have hx_ne : x ≠ 0 := by linarith [hx.1.1]
      exact (Real.hasDerivAt_rpow_const (Or.inl hx_ne)).differentiableAt.differentiableWithinAt
    have hH : μH[(1 : ℝ)] Bad₀ = 0 := by
      simpa only [MeasureTheory.hausdorffMeasure_real] using hBad₀_null
    simpa only [f, MeasureTheory.hausdorffMeasure_real] using
      hdiff.hausdorffMeasure_image_eq_zero (by norm_num : (0 : ℝ) ≤ 1) hH
  have hBad_sub : Bad ⊆ ⋃ m : ℕ, (fun x : ℝ ↦ x ^ (1 / ((m + 1 : ℕ) : ℝ))) '' Bad₀ := by
    rintro c ⟨⟨hc1, hc2⟩, hbad⟩
    obtain ⟨m, hmem⟩ := exists_pow_mem_Ioo_half_seventyOne hc1 hc2
    refine Set.mem_iUnion.mpr ⟨m, c ^ (m + 1), ⟨hmem, fun hpow ↦ hbad ?_⟩, ?_⟩
    · exact bernoulliConvolution_ac_memLp_two_of_pow (by linarith) hc2 (Nat.succ_pos m) hpow
    · dsimp only
      have hc0 : 0 ≤ c := by linarith
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0, mul_one_div_cancel hm_ne, Real.rpow_one]
  have hBad_null : volume Bad = 0 :=
    measure_mono_null hBad_sub (measure_iUnion_null himg_null)
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
  convert hBad_null using 2
  ext c; simp only [Set.mem_ofPred_eq, Bad, Q, not_imp]

/-- For Lebesgue-almost every $c \in (1/2, 1)$, `bernoulliConvolution c` is absolutely continuous
and not mutually singular with respect to Lebesgue measure. -/
theorem ae_bernoulliConvolution_absolutelyContinuous_Ioo :
    ∀ᵐ c ∂(Measure.restrict volume (Set.Ioo (1 / 2 : ℝ) 1)),
      bernoulliConvolution c ≪ volume ∧ ¬ bernoulliConvolution c ⟂ₘ volume := by
  filter_upwards [solomyak_bernoulliConvolution_ae_ac_memLp_two] with c hc
  exact ⟨hc.1, fun hsing ↦ not_ac_and_mutuallySingular_probabilityMeasure hc.1 hsing⟩

/-- There exists $c \in (1/2, 1)$ for which `bernoulliConvolution c` is absolutely continuous with
respect to Lebesgue measure and has an $L^2(\mathbb{R})$ Radon--Nikodym density. -/
theorem exists_mem_Ioo_half_one_bernoulliConvolution_ac_memLp_two :
    ∃ c ∈ Set.Ioo (1 / 2 : ℝ) 1,
      bernoulliConvolution c ≪ volume ∧
        MemLp (fun x : ℝ ↦ ((bernoulliConvolution c).rnDeriv volume x).toReal) 2 volume := by
  let μ := Measure.restrict volume (Set.Ioo (1 / 2 : ℝ) 1)
  have hne : μ ≠ 0 := by
    intro h0
    have hu : μ Set.univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hu
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - (1 / 2 : ℝ)) :=
      ENNReal.ofReal_pos.mpr (by norm_num)
    exact hpos.ne' hu
  have _ : NeZero μ := ⟨hne⟩
  have hae : ∀ᵐ c ∂μ, c ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
      (bernoulliConvolution c ≪ volume ∧
        MemLp (fun x : ℝ ↦ ((bernoulliConvolution c).rnDeriv volume x).toReal) 2 volume) :=
    (ae_restrict_mem measurableSet_Ioo).and solomyak_bernoulliConvolution_ae_ac_memLp_two
  rcases hae.exists with ⟨c, hc_mem, hc_ac⟩
  exact ⟨c, hc_mem, hc_ac⟩

/-- Unconditional boundary base case at $c = 1/2$: `bernoulliConvolution (1 / 2)` is absolutely
continuous with respect to Lebesgue measure and its Radon--Nikodym density lies in
$L^2(\mathbb{R})$. -/
theorem bernoulliConvolution_half_ac_and_memLp_two :
    bernoulliConvolution (1 / 2) ≪ volume ∧
      MemLp (fun x : ℝ ↦ ((bernoulliConvolution (1 / 2)).rnDeriv volume x).toReal) 2 volume :=
  ⟨bernoulliConvolution_half_absolutelyContinuous, memLp_two_rnDeriv_bernoulliConvolution_half⟩

/-- Hypothesis sharpness on the subcritical interval $(0, 1/2)$: almost-everywhere absolute
continuity fails when $(1/2, 1)$ is replaced by $(0, 1/2)$. -/
theorem not_ae_bernoulliConvolution_ac_Ioo_zero_half :
    ¬ ∀ᵐ c ∂(Measure.restrict volume (Set.Ioo (0 : ℝ) (1 / 2))),
      bernoulliConvolution c ≪ volume := by
  intro hae
  let μ := Measure.restrict volume (Set.Ioo (0 : ℝ) (1 / 2))
  have hne : μ ≠ 0 := by
    intro h0
    have hu : μ Set.univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hu
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 2 : ℝ) - 0) :=
      ENNReal.ofReal_pos.mpr (by norm_num)
    exact hpos.ne' hu
  have _ : NeZero μ := ⟨hne⟩
  rcases ((ae_restrict_mem measurableSet_Ioo).and hae).exists with ⟨c, ⟨hc0, hc1⟩, hac⟩
  exact not_ac_and_mutuallySingular_probabilityMeasure hac
    (mutuallySingular_bernoulliConvolution_of_lt_half hc0 hc1)

/-- Hypothesis sharpness of the almost-everywhere quantifier on $(1/2, 1)$: `bernoulliConvolution c`
is not absolutely continuous for *every* $c \in (1/2, 1)$. -/
theorem not_forall_mem_Ioo_half_one_bernoulliConvolution_ac :
    ¬ ∀ c ∈ Set.Ioo (1 / 2 : ℝ) 1, bernoulliConvolution c ≪ volume := by
  intro hall
  exact not_ac_and_mutuallySingular_probabilityMeasure
    (hall invGoldenRatio invGoldenRatio_mem_Ioo)
    mutuallySingular_bernoulliConvolution_invGoldenRatio

end ProbabilityTheory
