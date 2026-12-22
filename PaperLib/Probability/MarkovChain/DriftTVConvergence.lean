/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Coupling.RosenthalDrift
public import Mathlib.Probability.Kernel.Invariance

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.Jordan
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Total-Variation Limit Measures and Geometric Ergodicity from Univariate Drift

Banach–Cauchy total-variation limit measures, probability-scale integral comparison for bounded
measurable test functions via Jordan decomposition, finite-horizon Lyapunov moment propagation,
and explicit geometric total-variation ergodicity (existence, uniqueness, stationary Lyapunov bound,
and `V`-weighted geometric mixing) from univariate Foster–Lyapunov drift and small-set Doeblin
minorization on arbitrary nonempty measurable spaces.

## Main declarations

* `ProbabilityTheory.exists_tvDist_limit_measure`: Banach–Cauchy limit probability measure from
  quantitative Cauchy total-variation bounds.
* `ProbabilityTheory.abs_integral_sub_le_tvDist_div_two_mul`:
  `|∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ M * (tvDist μ ν / 2)` for measurable `0 ≤ g ≤ M` and finite
  equal-mass measures `μ, ν`.
* `ProbabilityTheory.SatisfiesUnivariateDrift.integrable_pow_apply`,
  `ProbabilityTheory.SatisfiesUnivariateDrift.integral_pow_apply_le`: `n`-step propagation of
  Lyapunov integrability and `∫ y, V y ∂((κ ^ n) x) ≤ lam ^ n * V x + b / (1 - lam)`.
* `SatisfiesUnivariateDrift.tvDist_div_two_pow_comp_le_of_isSmallSetDoeblinMinorized`:
  constructive geometric total-variation contraction rate `ρ ∈ [0, 1)` for distributions with
  finite `V`-moment under univariate drift and small-set Doeblin minorization.
* `SatisfiesUnivariateDrift.exists_tvDist_geometric_of_isSmallSetDoeblinMinorized`:
  existence, moment-free uniqueness, stationary Lyapunov bound `∫ x, V x ∂π ≤ b / (1 - lam)`, and
  geometric total-variation convergence toward `π`.
* `ProbabilityTheory.exists_nontrivial_univariateDrift_tvDist_geometric`,
  `ProbabilityTheory.exists_nontrivial_univariateDrift_not_unique_invariant`: `[Nontrivial]`
  positive and sharpness witnesses showing necessity of minorization.

## References

* Ibrahim Merad, Stéphane Gaïffas, *Convergence and concentration properties of constant
  step-size SGD through Markov chains*, arXiv:2306.11497 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter TauCeti
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ProbabilityTheory

/-! ### Total-Variation Limit Measures and Bounded Integral Comparison -/

section LimitAndIntegral

variable {E : Type*} [MeasurableSpace E]

private lemma tendsto_sum_range {g : ℕ → ℕ → ℝ} {a : ℕ → ℝ}
    (hg : ∀ i, Tendsto (fun n ↦ g n i) atTop (𝓝 (a i))) (N : ℕ) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range N, g n i) atTop (𝓝 (∑ i ∈ Finset.range N, a i)) := by
  induction N with
  | zero => simp
  | succ N ih => simpa only [Finset.sum_range_succ] using ih.add (hg N)

/-- **Banach–Cauchy total-variation limit measure**: every sequence of probability measures `μ n`
satisfying `tvDist (μ n) (μ m) / 2 ≤ b n` for `n ≤ m` with `b n → 0` converges in total variation
to a probability measure `π` satisfying `tvDist (μ n) π / 2 ≤ b n` for all `n`. -/
theorem exists_tvDist_limit_measure {μ : ℕ → Measure E} [∀ n, IsProbabilityMeasure (μ n)]
    {b : ℕ → ℝ} (hb0 : ∀ n, 0 ≤ b n) (hbt : Tendsto b atTop (𝓝 0))
    (hcauchy : ∀ n m, n ≤ m → tvDist (μ n) (μ m) / 2 ≤ b n) :
    ∃ π : Measure E, IsProbabilityMeasure π ∧ ∀ n, tvDist (μ n) π / 2 ≤ b n := by
  classical
  have hconv : ∀ (A : Set E), MeasurableSet A →
      ∃ l : ℝ, Tendsto (fun n ↦ (μ n).real A) atTop (𝓝 l) := fun A hA ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun δ hδ ↦ ?_)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbt) (δ / 2) (half_pos hδ)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have h1 := (abs_measureReal_sub_le_tvDist_div_two (μ := μ m) (ν := μ n) (by simp) hA).trans
      (hcauchy m n hmn)
    have h2 := hN m hm; rw [Real.dist_eq, sub_zero, abs_of_nonneg (hb0 m)] at h2
    rw [Real.dist_eq]; linarith
  let L : ∀ (A : Set E), MeasurableSet A → ℝ := fun A hA ↦ (hconv A hA).choose
  have hL : ∀ A hA, Tendsto (fun n ↦ (μ n).real A) atTop (𝓝 (L A hA)) :=
    fun A hA ↦ (hconv A hA).choose_spec
  have hL0 : ∀ A hA, 0 ≤ L A hA := fun A hA ↦
    ge_of_tendsto (hL A hA) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
  have hLunif : ∀ n A hA, |(μ n).real A - L A hA| ≤ b n := fun n A hA ↦
    le_of_tendsto (tendsto_const_nhds.sub (hL A hA)).abs
      (eventually_atTop.mpr ⟨n, fun m hnm ↦
        (abs_measureReal_sub_le_tvDist_div_two (μ := μ n) (ν := μ m) (by simp) hA).trans
          (hcauchy n m hnm)⟩)
  have hL_empty : L ∅ .empty = 0 := tendsto_nhds_unique (hL ∅ .empty) (by simp)
  have hL_univ : L univ .univ = 1 := tendsto_nhds_unique (hL univ .univ) (by simp [Measure.real])
  let π : Measure E := Measure.ofMeasurable (fun A hA ↦ ENNReal.ofReal (L A hA))
    (by simp [hL_empty]) (by
      intro f hf hdisj
      have hU : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hf
      let T : ℕ → Set E := fun N ↦ ⋃ i : ℕ, f (i + N)
      have hTm : ∀ N, MeasurableSet (T N) := fun N ↦ MeasurableSet.iUnion fun i ↦ hf (i + N)
      have hpartial : ∀ N,
          L (⋃ i, f i) hU = (∑ i ∈ Finset.range N, L (f i) (hf i)) + L (T N) (hTm N) := fun N ↦ by
        let S : Set E := ⋃ i ∈ Finset.range N, f i
        have hST_u : S ∪ T N = ⋃ i, f i := by
          ext x; simp only [S, T, mem_union, mem_iUnion, Finset.mem_range]
          refine ⟨by rintro (⟨i, _, hi⟩ | ⟨i, hi⟩); exacts [⟨i, hi⟩, ⟨i + N, hi⟩], ?_⟩
          rintro ⟨i, hi⟩
          by_cases hlt : i < N
          · exact Or.inl ⟨i, hlt, hi⟩
          · exact Or.inr ⟨i - N, by rwa [Nat.sub_add_cancel (not_lt.mp hlt)]⟩
        have hST_d : Disjoint S (T N) := Set.disjoint_left.mpr fun x hxS hxT ↦ by
          simp only [S, T, mem_iUnion, Finset.mem_range] at hxS hxT
          obtain ⟨i, _, hxi⟩ := hxS; obtain ⟨j, hxj⟩ := hxT
          exact (hdisj (by omega : i ≠ j + N)).le_bot ⟨hxi, hxj⟩
        have heq_n : ∀ n, (μ n).real (⋃ i, f i) =
            (∑ i ∈ Finset.range N, (μ n).real (f i)) + (μ n).real (T N) := fun n ↦ by
          have : IsProbabilityMeasure (μ n) := inferInstance
          rw [← hST_u, measureReal_union (h₁ := measure_ne_top (μ n) S)
            (h₂ := measure_ne_top (μ n) (T N)) hST_d (hTm N),
            measureReal_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hf i)]
        exact tendsto_nhds_unique (hL (⋃ i, f i) hU)
          (by simpa only [← heq_n] using
            (tendsto_sum_range (fun i ↦ hL (f i) (hf i)) N).add (hL (T N) (hTm N)))
      have htail : Tendsto (fun N ↦ L (T N) (hTm N)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro δ hδ
        obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hbt) (δ / 2) (half_pos hδ)
        have hbn : b n < δ / 2 := by
          have h := hn n le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hb0 n)] at h
        have hT_anti : Antitone T := fun a b hab x hx ↦ by
          simp only [T, mem_iUnion] at hx ⊢; obtain ⟨i, hi⟩ := hx
          exact ⟨i + (b - a), by rwa [Nat.add_assoc, Nat.sub_add_cancel hab]⟩
        have hT_inter : (⋂ N : ℕ, T N) = ∅ := by
          ext x; simp only [T, mem_iInter, mem_iUnion, mem_empty_iff_false, iff_false, not_forall]
          by_cases hx : ∃ i, x ∈ f i
          · obtain ⟨i, hxi⟩ := hx
            exact ⟨i + 1, fun ⟨j, hxj⟩ ↦ (hdisj (by omega : i ≠ j + (i + 1))).le_bot ⟨hxi, hxj⟩⟩
          · push Not at hx; exact ⟨0, fun ⟨j, hxj⟩ ↦ hx j (by simpa using hxj)⟩
        have hμ_t : Tendsto (fun N ↦ (μ n).real (T N)) atTop (𝓝 0) := by
          have ht1 : Tendsto (fun N ↦ μ n (T N)) atTop (𝓝 0) := by
            simpa only [Function.comp_def, hT_inter, measure_empty] using
              tendsto_measure_iInter_atTop (fun N ↦ (hTm N).nullMeasurableSet) hT_anti
                ⟨0, measure_ne_top (μ n) _⟩
          simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
            (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht1
        obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hμ_t) (δ / 2) (half_pos hδ)
        refine ⟨N₀, fun N hN ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hL0 (T N) (hTm N))]
        have h1 := hN₀ N hN; rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1
        have h2 := hLunif n (T N) (hTm N); rw [abs_sub_comm] at h2
        linarith [(abs_sub_le_iff.mp h2).1]
      have hhasSum : HasSum (fun i ↦ L (f i) (hf i)) (L (⋃ i, f i) hU) := by
        rw [hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ hL0 (f i) (hf i))]
        have hsub : (fun N ↦ ∑ i ∈ Finset.range N, L (f i) (hf i)) =
            fun N ↦ L (⋃ i, f i) hU - L (T N) (hTm N) := by ext N; linarith [hpartial N]
        rw [hsub]; simpa only [sub_zero] using tendsto_const_nhds.sub htail
      rw [← hhasSum.tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hL0 (f i) (hf i)) hhasSum.summable])
  have hπ_prob : IsProbabilityMeasure π :=
    ⟨by rw [Measure.ofMeasurable_apply univ .univ, hL_univ, ENNReal.ofReal_one]⟩
  refine ⟨π, hπ_prob, fun n ↦
    (tvDist_div_two_le_iff (μ := μ n) (ν := π) (by simp) (hb0 n)).mpr fun A hA ↦ ?_⟩
  have hπA : π.real A = L A hA := by
    rw [measureReal_def, Measure.ofMeasurable_apply A hA, ENNReal.toReal_ofReal (hL0 A hA)]
  rw [hπA]; exact hLunif n A hA

/-- **Probability-scale integral comparison**: for finite equal-mass measures `μ, ν` and any
measurable `g : E → ℝ` bounded by `0 ≤ g x ≤ M`,
`|∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ M * (tvDist μ ν / 2)`. -/
theorem abs_integral_sub_le_tvDist_div_two_mul {μ ν : Measure E} [IsFiniteMeasure μ]
    (h : μ univ = ν univ) {g : E → ℝ} (hg_meas : Measurable g) {M : ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg_le : ∀ x, g x ≤ M) :
    |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ M * (tvDist μ ν / 2) := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  set s : SignedMeasure E := μ.toSignedMeasure - ν.toSignedMeasure
  set j : JordanDecomposition E := s.toJordanDecomposition
  have hmeas_eq : μ + j.negPart = ν + j.posPart := by
    ext A hA
    have hsA := s.apply_eq_posPart_real_sub_negPart_real hA
    rw [show s A = μ.real A - ν.real A from Measure.toSignedMeasure_sub_apply hA] at hsA
    have hreal : μ.real A + j.negPart.real A = ν.real A + j.posPart.real A := by linarith
    have hof := congrArg ENNReal.ofReal hreal
    rwa [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
      ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg, ofReal_measureReal,
      ofReal_measureReal, ofReal_measureReal, ofReal_measureReal] at hof
  have hint_eq : ∀ (ρ : Measure E) [IsFiniteMeasure ρ], Integrable g ρ := fun ρ _ ↦
    Integrable.of_bound hg_meas.aestronglyMeasurable M (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg x)]; exact hg_le x)
  have hsum : ∫ x, g x ∂μ + ∫ x, g x ∂j.negPart = ∫ x, g x ∂ν + ∫ x, g x ∂j.posPart := by
    rw [← integral_add_measure (hint_eq μ) (hint_eq j.negPart),
      ← integral_add_measure (hint_eq ν) (hint_eq j.posPart), hmeas_eq]
  have hpos_eq_neg : j.posPart univ = j.negPart univ :=
    Measure.toJordanDecomposition_toSignedMeasure_sub_posPart_univ_eq_negPart_univ_iff.mpr h
  have hetv : etvDist μ ν = 2 * j.posPart univ := by
    rw [etvDist_eq_posPart_univ_add_negPart_univ]
    dsimp only [j, s]
    rw [← hpos_eq_neg, two_mul]
  have hmass : j.posPart.real univ = tvDist μ ν / 2 := by
    have htr := congrArg ENNReal.toReal hetv
    rw [← tvDist, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def] at htr
    linarith
  have hmass_neg : j.negPart.real univ = tvDist μ ν / 2 := by
    simpa only [Measure.real, hpos_eq_neg] using hmass
  have hpos_nonneg : 0 ≤ ∫ x, g x ∂j.posPart := integral_nonneg hg_nonneg
  have hneg_nonneg : 0 ≤ ∫ x, g x ∂j.negPart := integral_nonneg hg_nonneg
  have hpos_le : ∫ x, g x ∂j.posPart ≤ M * (tvDist μ ν / 2) := by
    calc ∫ x, g x ∂j.posPart ≤ ∫ _, M ∂j.posPart :=
          integral_mono (hint_eq j.posPart) (integrable_const M) hg_le
      _ = M * (tvDist μ ν / 2) := by simp [hmass, smul_eq_mul, mul_comm]
  have hneg_le : ∫ x, g x ∂j.negPart ≤ M * (tvDist μ ν / 2) := by
    calc ∫ x, g x ∂j.negPart ≤ ∫ _, M ∂j.negPart :=
          integral_mono (hint_eq j.negPart) (integrable_const M) hg_le
      _ = M * (tvDist μ ν / 2) := by simp [hmass_neg, smul_eq_mul, mul_comm]
  have hdiff : ∫ x, g x ∂μ - ∫ x, g x ∂ν = ∫ x, g x ∂j.posPart - ∫ x, g x ∂j.negPart := by
    linarith
  rw [hdiff, abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩

end LimitAndIntegral

/-! ### Lyapunov Moment Propagation and Geometric TV Ergodicity -/

section UnivariateDriftErgodicity

variable {E : Type*} [MeasurableSpace E]

private lemma kernel_pow_succ_left (κ : Kernel E E) (m : ℕ) :
    (κ ^ (m + 1) : Kernel E E) = κ ∘ₖ (κ ^ m) := by
  simpa only [Nat.add_comm m 1, pow_one] using Kernel.pow_add κ 1 m

private lemma integrable_dirac_of_measurable {f : E → ℝ} (hf : Measurable f) (x : E) :
    Integrable f (Measure.dirac x) := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_dirac' _ hf.eNorm]
  exact eNorm_lt_top

private lemma integrable_and_integral_comp_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {K : Kernel α β} {μ : Measure α}
    {f : β → ℝ} {g : α → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ y, 0 ≤ f y)
    (hK_int : ∀ᵐ x ∂μ, Integrable f (K x)) (hK_le : ∀ᵐ x ∂μ, ∫ y, f y ∂(K x) ≤ g x)
    (hg_int : Integrable g μ) :
    Integrable f (K ∘ₘ μ) ∧ ∫ y, f y ∂(K ∘ₘ μ) ≤ ∫ x, g x ∂μ := by
  have hnorm_eq : ∀ x, ∫ y, ‖f y‖ ∂(K x) = ∫ y, f y ∂(K x) := fun x ↦
    integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg y)])
  have hint_inner : Integrable (fun x ↦ ∫ y, ‖f y‖ ∂(K x)) μ := by
    refine Integrable.mono' hg_int
      (hf_meas.norm.stronglyMeasurable.integral_kernel).aestronglyMeasurable ?_
    filter_upwards [hK_le] with x hx
    rw [hnorm_eq x, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hf_nonneg)]; exact hx
  have hcomp_int : Integrable f ((K ∘ₖ Kernel.const Unit μ) ()) :=
    (ProbabilityTheory.integrable_comp_iff hf_meas.aestronglyMeasurable).mpr
      (by simpa [Kernel.const_apply] using ⟨hK_int, hint_inner⟩)
  refine ⟨by rwa [Measure.comp_eq_comp_const_apply], ?_⟩
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hcomp_int, Kernel.const_apply]
  exact integral_mono_ae (by simpa only [hnorm_eq] using hint_inner) hg_int hK_le

private lemma comp_dirac_apply (η : Kernel E E) (x : E) :
    η ∘ₘ Measure.dirac x = η x := by
  ext A hA; rw [Measure.bind_apply hA η.aemeasurable, lintegral_dirac' _ (η.measurable_coe hA)]

/-- **Finite-horizon Lyapunov integrability**: under `SatisfiesUnivariateDrift`, `V` is
integrable against every `n`-step transition law `(κ ^ n) x`. -/
theorem SatisfiesUnivariateDrift.integrable_pow_apply {κ : Kernel E E} [IsMarkovKernel κ]
    {C : Set E} {V : E → ℝ} {lam b : ℝ} (h : SatisfiesUnivariateDrift κ C V lam b) (n : ℕ)
    (x : E) : Integrable V ((κ ^ n : Kernel E E) x) := by
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    exact integrable_dirac_of_measurable h.measurable x
  | succ n ih =>
    rw [kernel_pow_succ_left, Kernel.comp_apply]
    refine (integrable_and_integral_comp_le (K := κ) (μ := (κ ^ n) x) h.measurable
      (fun y ↦ zero_le_one.trans (h.one_le y)) (Eventually.of_forall h.integrable)
      (Eventually.of_forall h.integral_le_add) ((ih.const_mul lam).add (integrable_const b))).1

/-- **Finite-horizon Lyapunov moment bound**: under `SatisfiesUnivariateDrift`,
`∫ y, V y ∂((κ ^ n) x) ≤ lam ^ n * V x + b / (1 - lam)` for every `n : ℕ` and `x : E`. -/
theorem SatisfiesUnivariateDrift.integral_pow_apply_le {κ : Kernel E E} [IsMarkovKernel κ]
    {C : Set E} {V : E → ℝ} {lam b : ℝ} (h : SatisfiesUnivariateDrift κ C V lam b) (n : ℕ)
    (x : E) : ∫ y, V y ∂((κ ^ n : Kernel E E) x) ≤ lam ^ n * V x + b / (1 - lam) := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr h.lam_lt_one
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      integral_dirac' _ _ h.measurable.stronglyMeasurable, pow_zero, one_mul]
    exact le_add_of_nonneg_right (div_nonneg h.b_nonneg h1lam.le)
  | succ n ih =>
    rw [kernel_pow_succ_left, Kernel.comp_apply]
    have hstep := (integrable_and_integral_comp_le (K := κ) (μ := (κ ^ n) x) h.measurable
      (fun y ↦ zero_le_one.trans (h.one_le y)) (Eventually.of_forall h.integrable)
      (Eventually.of_forall h.integral_le_add)
      (((h.integrable_pow_apply n x).const_mul lam).add (integrable_const b))).2
    have hlin : ∫ z, (lam * V z + b) ∂((κ ^ n : Kernel E E) x) =
        lam * ∫ z, V z ∂((κ ^ n : Kernel E E) x) + b := by
      rw [integral_add ((h.integrable_pow_apply n x).const_mul lam) (integrable_const b),
        integral_const_mul, integral_const, probReal_univ, one_smul]
    have hmul : lam * ∫ z, V z ∂((κ ^ n : Kernel E E) x) + b ≤
        lam * (lam ^ n * V x + b / (1 - lam)) + b := by
      gcongr; exact h.lam_nonneg
    have halg : lam * (lam ^ n * V x + b / (1 - lam)) + b =
        lam ^ (n + 1) * V x + b / (1 - lam) := by
      have hne : 1 - lam ≠ 0 := h1lam.ne'
      field_simp; ring
    exact hstep.trans (hlin.le.trans (hmul.trans_eq halg))

private lemma doeblinResidualMeasure_eq_zero_of_smul_one_le {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hdom : ENNReal.ofReal 1 • ν ≤ μ) :
    doeblinResidualMeasure μ ν 1 = 0 := by
  rw [ENNReal.ofReal_one, one_smul] at hdom
  have heq : ν = μ := by
    refine Measure.ext fun A hA ↦ ?_
    by_contra hne
    have h1 := Measure.measure_mono_left hdom A
    have h2 := Measure.measure_mono_left hdom Aᶜ
    have hsum : ν A + ν Aᶜ = μ A + μ Aᶜ := by
      rw [measure_add_measure_compl hA, measure_add_measure_compl hA, measure_univ, measure_univ]
    exact (ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _)
      (lt_of_le_of_ne h1 hne) h2).ne hsum
  ext A _; rw [doeblinResidualMeasure_apply, heq, ENNReal.ofReal_one, one_smul, sub_self]; simp

private lemma integrable_bivariateResidual_of_drift {κ : Kernel E E} [IsMarkovKernel κ]
    {C : Set E} {V : E → ℝ} {lam b ε K_C : ℝ} {ν : Measure E}
    (h : SatisfiesUnivariateDrift κ C V lam b)
    (hmin : IsSmallSetDoeblinMinorized κ C ε ν) (hC_bdd : ∀ x ∈ C, V x ≤ K_C) :
    let M : ℝ := if ε < 1 then max 0 ((lam * K_C + b) / (1 - ε)) else 0
    (∀ x ∈ C, ∀ y ∈ C, Integrable (fun p : E × E ↦ (V p.1 + V p.2) / 2)
      ((doeblinResidualMeasure (κ x) ν ε).prod (doeblinResidualMeasure (κ y) ν ε))) ∧
      (∀ x ∈ C, ∀ y ∈ C, Kernel.bivariateResidualApply κ 1 ν ε
        (fun p : E × E ↦ (V p.1 + V p.2) / 2) x y ≤ M) := by
  have := hmin.isProbabilityMeasure
  intro M
  have hres_one : ∀ x ∈ C, Integrable V (doeblinResidualMeasure (κ x) ν ε) ∧
      (ε < 1 → ∫ z, V z ∂(doeblinResidualMeasure (κ x) ν ε) ≤ M) := fun x hx ↦ by
    rcases eq_or_lt_of_le (hmin.eps_le_one ⟨x, hx⟩) with rfl | hε_lt
    · rw [doeblinResidualMeasure_eq_zero_of_smul_one_le (hmin.smul_le hx)]
      exact ⟨integrable_zero_measure, fun hlt ↦ (lt_irrefl 1 hlt).elim⟩
    · have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε_lt
      set qx := doeblinResidualMeasure (κ x) ν ε
      have : IsProbabilityMeasure qx :=
        isProbabilityMeasure_doeblinResidualMeasure hmin.eps_nonneg hε_lt (hmin.smul_le hx)
      have hsplit := smul_add_smul_doeblinResidualMeasure hε_lt.le (hmin.smul_le hx)
      have hle : ENNReal.ofReal (1 - ε) • qx ≤ κ x := by
        rw [← hsplit]; exact Measure.le_iff.2 fun B _ ↦ le_add_self
      have hint_smul : Integrable V (ENNReal.ofReal (1 - ε) • qx) :=
        (h.integrable x).mono_measure hle
      have hc0 : ENNReal.ofReal (1 - ε) ≠ 0 := (ENNReal.ofReal_pos.mpr h1ε_pos).ne'
      have hint_q : Integrable V qx :=
        (integrable_smul_measure hc0 ENNReal.ofReal_ne_top).mp hint_smul
      refine ⟨hint_q, fun _ ↦ ?_⟩
      have h_nonneg : 0 ≤ᵐ[κ x] V := ae_of_all _ fun z ↦ zero_le_one.trans (h.one_le z)
      have hle_int : ∫ z, V z ∂(ENNReal.ofReal (1 - ε) • qx) ≤ ∫ z, V z ∂(κ x) :=
        integral_mono_measure hle h_nonneg (h.integrable x)
      rw [integral_smul_measure, ENNReal.toReal_ofReal h1ε_pos.le, smul_eq_mul] at hle_int
      have hcx : ∫ z, V z ∂(κ x) ≤ lam * K_C + b :=
        (h.integral_le_of_mem hx).trans (by
          have := hC_bdd x hx
          have := h.lam_nonneg
          nlinarith)
      have hq_le : ∫ z, V z ∂qx ≤ (lam * K_C + b) / (1 - ε) :=
        (le_div_iff₀ h1ε_pos).mpr (by linarith)
      exact hq_le.trans (by dsimp [M]; simp [hε_lt])
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have h1 : Integrable V (doeblinResidualMeasure (κ x) ν ε) := (hres_one x hx).1
    have h2 : Integrable V (doeblinResidualMeasure (κ y) ν ε) := (hres_one y hy).1
    rcases eq_or_lt_of_le (hmin.eps_le_one ⟨x, hx⟩) with rfl | hε_lt
    · rw [doeblinResidualMeasure_eq_zero_of_smul_one_le (hmin.smul_le hx), Measure.zero_prod]
      exact integrable_zero_measure
    · have := isProbabilityMeasure_doeblinResidualMeasure hmin.eps_nonneg hε_lt (hmin.smul_le hx)
      have := isProbabilityMeasure_doeblinResidualMeasure hmin.eps_nonneg hε_lt (hmin.smul_le hy)
      exact ((h1.comp_fst _).add (h2.comp_snd _)).div_const 2
  · rcases eq_or_lt_of_le (hmin.eps_le_one ⟨x, hx⟩) with rfl | hε_lt
    · rw [Kernel.bivariateResidualApply_def, pow_one,
        doeblinResidualMeasure_eq_zero_of_smul_one_le (hmin.smul_le hx), Measure.zero_prod,
        integral_zero_measure]
      dsimp [M]; simp
    · have := isProbabilityMeasure_doeblinResidualMeasure hmin.eps_nonneg hε_lt (hmin.smul_le hx)
      have := isProbabilityMeasure_doeblinResidualMeasure hmin.eps_nonneg hε_lt (hmin.smul_le hy)
      have h1 : Integrable V (doeblinResidualMeasure (κ x) ν ε) := (hres_one x hx).1
      have h2 : Integrable V (doeblinResidualMeasure (κ y) ν ε) := (hres_one y hy).1
      rw [Kernel.bivariateResidualApply_def, pow_one, integral_div,
        integral_add (h1.comp_fst _) (h2.comp_snd _), integral_prod _ (h1.comp_fst _),
        integral_prod _ (h2.comp_snd _)]
      simp only [probReal_univ, integral_const, one_smul]
      have hb1 := (hres_one x hx).2 hε_lt
      have hb2 := (hres_one y hy).2 hε_lt
      linarith

/-- **Constructive geometric total-variation contraction from univariate drift**: if a Markov
kernel `κ` on a nonempty measurable space satisfies `SatisfiesUnivariateDrift κ C V lam b` and
`IsSmallSetDoeblinMinorized κ C ε ν` for a measurable set `C` with `0 < ε`, `V ≤ K_C` on `C`, and
`b / (1 - lam) - 1 < d ≤ V` outside `C`, then there exists `ρ ∈ [0, 1)` such that for all
probability measures `μ₁, μ₂` with finite `V`-moments and all `n : ℕ`,
`tvDist ((κ ^ n) ∘ₘ μ₁) ((κ ^ n) ∘ₘ μ₂) / 2 ≤ ρ ^ n * (1 + ∫ x, V x ∂μ₁ + ∫ x, V x ∂μ₂)`. -/
theorem SatisfiesUnivariateDrift.tvDist_div_two_pow_comp_le_of_isSmallSetDoeblinMinorized
    [Nonempty E] {κ : Kernel E E} [IsMarkovKernel κ] {C : Set E} {V : E → ℝ}
    {lam b ε K_C d : ℝ} {ν : Measure E} (h : SatisfiesUnivariateDrift κ C V lam b)
    (hC : MeasurableSet C) (hmin : IsSmallSetDoeblinMinorized κ C ε ν) (hε : 0 < ε)
    (hC_bdd : ∀ x ∈ C, V x ≤ K_C) (hd : ∀ x ∉ C, d ≤ V x) (hd_gt : b / (1 - lam) - 1 < d) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (μ₁ μ₂ : Measure E) [IsProbabilityMeasure μ₁]
      [IsProbabilityMeasure μ₂], Integrable V μ₁ → Integrable V μ₂ → ∀ n : ℕ,
        tvDist ((κ ^ n : Kernel E E) ∘ₘ μ₁) ((κ ^ n : Kernel E E) ∘ₘ μ₂) / 2 ≤
          ρ ^ n * (1 + ∫ x, V x ∂μ₁ + ∫ x, V x ∂μ₂) := by
  obtain ⟨hr_lt1, hα_gt1, hbiv⟩ := h.satisfiesBivariateDrift hd hd_gt
  set α : ℝ := (lam + b / (1 + d))⁻¹
  set r : ℝ := lam + b / (1 + d)
  have hr_pos : 0 < r := inv_pos.mp (zero_lt_one.trans hα_gt1)
  have hr_eq : α⁻¹ = r := inv_inv _
  set M : ℝ := if ε < 1 then max 0 ((lam * K_C + b) / (1 - ε)) else 0
  set B : ℝ := rosenthalDriftConst α 1 ε M
  have hB1 : 1 ≤ B := one_le_rosenthalDriftConst α 1 ε M
  obtain ⟨m, hm_gt⟩ := pow_unbounded_of_one_lt B hα_gt1
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    subst hm_zero; rw [pow_zero] at hm_gt; linarith
  have hrmB : r ^ m * B < 1 := by
    have hm_pos' : 0 < α ^ m := pow_pos (zero_lt_one.trans hα_gt1) m
    rw [← hr_eq, inv_pow, ← div_eq_inv_mul, div_lt_one hm_pos']; exact hm_gt
  set q : ℝ := max (1 / 2) (max (1 - ε) (r ^ m * B))
  have hq_ge : 1 / 2 ≤ q := le_max_left _ _
  have hq_pos : 0 < q := by linarith
  have hq_lt1 : q < 1 := max_lt (by norm_num) (max_lt (by linarith) hrmB)
  have h1ε_le_q : 1 - ε ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have hrmB_le_q : r ^ m * B ≤ q := (le_max_right _ _).trans (le_max_right _ _)
  set ρ : ℝ := q ^ ((m : ℝ)⁻¹)
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hq_pos _
  have hρ_lt1 : ρ < 1 :=
    Real.rpow_lt_one hq_pos.le hq_lt1 (inv_pos.mpr hm_real_pos)
  refine ⟨ρ, hρ_pos.le, hρ_lt1, fun μ₁ μ₂ _ _ hV₁ hV₂ n ↦ ?_⟩
  have hres := integrable_bivariateResidual_of_drift h hmin hC_bdd
  have hprod_int : Integrable (fun p : E × E ↦ (V p.1 + V p.2) / 2) (μ₁.prod μ₂) :=
    ((hV₁.comp_fst μ₂).add (hV₂.comp_snd μ₁)).div_const 2
  have hprod_eq : ∫ p : E × E, (V p.1 + V p.2) / 2 ∂(μ₁.prod μ₂) =
      (∫ x, V x ∂μ₁ + ∫ x, V x ∂μ₂) / 2 := by
    rw [integral_div, integral_add (hV₁.comp_fst _) (hV₂.comp_snd _),
      integral_prod _ (hV₁.comp_fst _), integral_prod _ (hV₂.comp_snd _)]
    simp [probReal_univ]
  have hI_nonneg : 0 ≤ (∫ x, V x ∂μ₁ + ∫ x, V x ∂μ₂) / 2 :=
    div_nonneg (add_nonneg (integral_nonneg fun x ↦ zero_le_one.trans (h.one_le x))
      (integral_nonneg fun x ↦ zero_le_one.trans (h.one_le x))) zero_le_two
  set j : ℕ := n / m + 1
  have hj1 : 1 ≤ j := Nat.succ_le_succ (Nat.zero_le _)
  have hros := rosenthal_tvDist_div_two_pow_comp_le_one hC hmin hbiv hres.1 hres.2 hprod_int n j hj1
  rw [hr_eq, hprod_eq] at hros
  have hρ_pow_eq : ρ ^ n = q ^ ((n : ℝ) / m) := by
    rw [← Real.rpow_natCast ρ n, ← Real.rpow_mul hq_pos.le, inv_mul_eq_div]
  have hnmj : (n : ℝ) / m ≤ (j : ℝ) := by
    rw [div_le_iff₀ hm_real_pos]
    have hnat : n < j * m := by
      have hdiv := Nat.div_add_mod n m
      have hmod := Nat.mod_lt n (by omega : 0 < m)
      dsimp [j]; nlinarith
    exact_mod_cast hnat.le
  have hqj_le : q ^ j ≤ ρ ^ n := by
    rw [hρ_pow_eq, ← Real.rpow_natCast q j]
    exact Real.rpow_le_rpow_of_exponent_ge hq_pos hq_lt1.le hnmj
  have hqjm1_le : q ^ (j - 1) ≤ 2 * ρ ^ n := by
    have h1 : q ^ (j - 1) * q = q ^ j := by
      conv_rhs => rw [← Nat.sub_add_cancel hj1, pow_succ]
    have h2 : q ^ (j - 1) = q⁻¹ * q ^ j := eq_inv_mul_iff_mul_eq₀ hq_pos.ne' |>.mpr (by linarith)
    have hqinv : q⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hq_pos]; linarith
    rw [h2]; exact (mul_le_mul_of_nonneg_right hqinv (pow_nonneg hq_pos.le j)).trans
      (mul_le_mul_of_nonneg_left hqj_le zero_le_two)
  have h1ε_nonneg : 0 ≤ 1 - ε := sub_nonneg.mpr (hmin.eps_le_one hbiv.nonempty_smallSet)
  have hterm1 : (1 - ε) ^ j ≤ ρ ^ n :=
    (pow_le_pow_left₀ h1ε_nonneg h1ε_le_q j).trans hqj_le
  have hterm2_coeff : r ^ n * B ^ (j - 1) ≤ 2 * ρ ^ n := by
    have hrn_le : r ^ n ≤ r ^ (m * (j - 1)) := by
      refine pow_le_pow_of_le_one hr_pos.le hr_lt1.le ?_
      simpa [j, Nat.add_sub_cancel] using Nat.mul_div_le n m
    calc r ^ n * B ^ (j - 1)
        ≤ (r ^ m) ^ (j - 1) * B ^ (j - 1) := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right hrn_le (pow_nonneg (zero_le_one.trans hB1) _)
      _ = (r ^ m * B) ^ (j - 1) := (mul_pow _ _ _).symm
      _ ≤ q ^ (j - 1) := pow_le_pow_left₀
          (mul_nonneg (pow_nonneg hr_pos.le _) (zero_le_one.trans hB1)) hrmB_le_q _
      _ ≤ 2 * ρ ^ n := hqjm1_le
  have hterm2 : r ^ n * B ^ (j - 1) * ((∫ x, V x ∂μ₁ + ∫ x, V x ∂μ₂) / 2) ≤
      ρ ^ n * (∫ x, V x ∂μ₁ + ∫ x, V x ∂μ₂) := by
    calc r ^ n * B ^ (j - 1) * ((∫ x, V x ∂μ₁ + ∫ x, V x ∂μ₂) / 2)
        ≤ (2 * ρ ^ n) * ((∫ x, V x ∂μ₁ + ∫ x, V x ∂μ₂) / 2) :=
          mul_le_mul_of_nonneg_right hterm2_coeff hI_nonneg
      _ = ρ ^ n * (∫ x, V x ∂μ₁ + ∫ x, V x ∂μ₂) := by ring
  linarith

/-- **Existence, uniqueness, stationary moment bound, and geometric TV ergodicity**: under
`SatisfiesUnivariateDrift κ C V lam b` and `IsSmallSetDoeblinMinorized κ C ε ν` for a measurable
set `C` with `0 < ε`, `V ≤ K_C` on `C`, and `b / (1 - lam) - 1 < d ≤ V` outside `C` on any nonempty
measurable space (without countably generated assumptions), `κ` admits a unique invariant
probability measure `π` satisfying `Integrable V π`, `∫ x, V x ∂π ≤ b / (1 - lam)`, and geometric
total-variation convergence at rate `ρ < 1`. -/
theorem SatisfiesUnivariateDrift.exists_tvDist_geometric_of_isSmallSetDoeblinMinorized
    [Nonempty E] {κ : Kernel E E} [IsMarkovKernel κ] {C : Set E} {V : E → ℝ}
    {lam b ε K_C d : ℝ} {ν : Measure E} (h : SatisfiesUnivariateDrift κ C V lam b)
    (hC : MeasurableSet C) (hmin : IsSmallSetDoeblinMinorized κ C ε ν) (hε : 0 < ε)
    (hC_bdd : ∀ x ∈ C, V x ≤ K_C) (hd : ∀ x ∉ C, d ≤ V x) (hd_gt : b / (1 - lam) - 1 < d) :
    ∃ (π : Measure E) (ρ : ℝ), IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π' : Measure E, IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      Integrable V π ∧ ∫ x, V x ∂π ≤ b / (1 - lam) ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      (∀ (μ : Measure E) [IsProbabilityMeasure μ], Integrable V μ → ∀ n : ℕ,
        tvDist ((κ ^ n : Kernel E E) ∘ₘ μ) π / 2 ≤
          ρ ^ n * (1 + ∫ x, V x ∂μ + b / (1 - lam))) ∧
      (∀ x : E, ∀ n : ℕ,
        tvDist ((κ ^ n : Kernel E E) x) π / 2 ≤ ρ ^ n * (1 + V x + b / (1 - lam))) := by
  obtain ⟨ρ, hρ0, hρ1, hrate⟩ :=
    h.tvDist_div_two_pow_comp_le_of_isSmallSetDoeblinMinorized hC hmin hε hC_bdd hd hd_gt
  obtain ⟨x₀⟩ := ‹Nonempty E›
  let μ : ℕ → Measure E := fun n ↦ (κ ^ n : Kernel E E) x₀
  have hμ_prob : ∀ n, IsProbabilityMeasure (μ n) := fun n ↦ IsMarkovKernel.isProbabilityMeasure x₀
  have h1lam : 0 < 1 - lam := sub_pos.mpr h.lam_lt_one
  set M₀ : ℝ := 1 + 2 * V x₀ + b / (1 - lam)
  have hM₀_nonneg : 0 ≤ M₀ := by
    have hx₀ : 1 ≤ V x₀ := h.one_le x₀
    have hb : 0 ≤ b / (1 - lam) := div_nonneg h.b_nonneg h1lam.le
    linarith
  have hμ_cauchy : ∀ n m, n ≤ m → tvDist (μ n) (μ m) / 2 ≤ ρ ^ n * M₀ := fun n m hnm ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hcomp_n : μ n = (κ ^ n : Kernel E E) ∘ₘ Measure.dirac x₀ :=
      (comp_dirac_apply (κ ^ n) x₀).symm
    have hcomp_nk : μ (n + k) = (κ ^ n : Kernel E E) ∘ₘ μ k := by
      simp only [μ, Kernel.pow_add, ← comp_dirac_apply _ x₀, Measure.comp_assoc]
    rw [hcomp_n, hcomp_nk]
    have hdir_int : Integrable V (Measure.dirac x₀) :=
      integrable_dirac_of_measurable h.measurable x₀
    have hdir_eq : ∫ x, V x ∂(Measure.dirac x₀) = V x₀ :=
      integral_dirac' _ _ h.measurable.stronglyMeasurable
    have hk_le : ∫ x, V x ∂(μ k) ≤ V x₀ + b / (1 - lam) := by
      refine (h.integral_pow_apply_le k x₀).trans ?_
      have hlamk : lam ^ k ≤ 1 := pow_le_one₀ h.lam_nonneg h.lam_lt_one.le
      nlinarith [h.one_le x₀]
    refine (hrate (Measure.dirac x₀) (μ k) hdir_int (h.integrable_pow_apply k x₀) n).trans ?_
    rw [hdir_eq]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hρ0 n)
  have hbt : Tendsto (fun n : ℕ ↦ ρ ^ n * M₀) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const M₀
  obtain ⟨π, hπ_prob, hμ_to_π⟩ := exists_tvDist_limit_measure (μ := μ)
    (fun n ↦ mul_nonneg (pow_nonneg hρ0 n) hM₀_nonneg) hbt hμ_cauchy
  have hπ_inv : κ.Invariant π := by
    rw [Kernel.Invariant]
    have hzero : tvDist (κ ∘ₘ π) π ≤ 0 := by
      have ht : Tendsto (fun n : ℕ ↦ 2 * (ρ ^ n * M₀) + 2 * (ρ ^ (n + 1) * M₀))
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero, add_zero] using
          (hbt.const_mul 2).add ((hbt.comp (tendsto_add_atTop_nat 1)).const_mul 2)
      refine ge_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
      have hstep : κ ∘ₘ μ n = μ (n + 1) := by
        simp only [μ, kernel_pow_succ_left, ← comp_dirac_apply _ x₀, Measure.comp_assoc]
      have h1 := tvDist_triangle (κ ∘ₘ π) (κ ∘ₘ μ n) π
      have h2 : tvDist (κ ∘ₘ π) (κ ∘ₘ μ n) ≤ tvDist π (μ n) :=
        ProbabilityTheory.tvDist_comp_le κ (by simp)
      rw [hstep] at h1 h2; rw [tvDist_comm π (μ n)] at h2
      linarith [hμ_to_π n, hμ_to_π (n + 1)]
    exact tvDist_eq_zero_iff.mp (le_antisymm hzero tvDist_nonneg)
  have htrunc_le : ∀ K : ℝ, 0 ≤ K → ∫ x, min (V x) K ∂π ≤ b / (1 - lam) := fun K hK ↦ by
    have hmin_meas : Measurable (fun x ↦ min (V x) K) := h.measurable.min measurable_const
    have hmin_nonneg : ∀ x, 0 ≤ min (V x) K := fun x ↦
      le_min (zero_le_one.trans (h.one_le x)) hK
    have ht_lim : Tendsto (fun n : ℕ ↦
        (lam ^ n * V x₀ + b / (1 - lam)) + K * (ρ ^ n * M₀)) atTop (𝓝 (b / (1 - lam))) := by
      have hlam_t : Tendsto (fun n : ℕ ↦ lam ^ n * V x₀) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one h.lam_nonneg h.lam_lt_one).mul_const (V x₀)
      simpa only [zero_add, add_zero, mul_zero] using
        (hlam_t.add tendsto_const_nhds).add (hbt.const_mul K)
    refine ge_of_tendsto ht_lim (Eventually.of_forall fun n ↦ ?_)
    have hcomp := abs_integral_sub_le_tvDist_div_two_mul (μ := π) (ν := μ n) (by simp)
      hmin_meas hmin_nonneg (fun x ↦ min_le_right _ _)
    rw [tvDist_comm] at hcomp
    have h1 : ∫ x, min (V x) K ∂π ≤ ∫ x, min (V x) K ∂(μ n) + K * (tvDist (μ n) π / 2) := by
      linarith [(abs_sub_le_iff.mp hcomp).1]
    have hmin_int : Integrable (fun x ↦ min (V x) K) (μ n) :=
      Integrable.of_bound hmin_meas.aestronglyMeasurable K (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hmin_nonneg x)]; exact min_le_right _ _)
    have h2 : ∫ x, min (V x) K ∂(μ n) ≤ lam ^ n * V x₀ + b / (1 - lam) :=
      (integral_mono hmin_int (h.integrable_pow_apply n x₀) fun x ↦ min_le_left _ _).trans
        (h.integral_pow_apply_le n x₀)
    have h3 : K * (tvDist (μ n) π / 2) ≤ K * (ρ ^ n * M₀) :=
      mul_le_mul_of_nonneg_left (hμ_to_π n) hK
    linarith
  have hlint_le : ∫⁻ x, ENNReal.ofReal (V x) ∂π ≤ ENNReal.ofReal (b / (1 - lam)) := by
    let f : ℕ → E → ℝ≥0∞ := fun k x ↦ ENNReal.ofReal (min (V x) (k : ℝ))
    have hf_meas : ∀ k, Measurable (f k) := fun k ↦
      (h.measurable.min measurable_const).ennreal_ofReal
    have hf_mono : Monotone f := fun a b hab x ↦
      ENNReal.ofReal_le_ofReal (min_le_min_left (V x) (Nat.cast_le.mpr hab))
    have hf_sup : ∀ x, (⨆ k : ℕ, f k x) = ENNReal.ofReal (V x) := fun x ↦ by
      refine le_antisymm (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
      obtain ⟨k, hk⟩ := exists_nat_ge (V x)
      exact le_iSup_of_le k (ENNReal.ofReal_le_ofReal (le_min le_rfl hk))
    have hsup_eq : ∫⁻ x, ENNReal.ofReal (V x) ∂π = ⨆ k : ℕ, ∫⁻ x, f k x ∂π := by
      simp_rw [← hf_sup]; exact lintegral_iSup hf_meas hf_mono
    rw [hsup_eq]
    refine iSup_le fun k ↦ ?_
    have hmin_meas : Measurable (fun x ↦ min (V x) (k : ℝ)) := h.measurable.min measurable_const
    have hmin_nonneg : ∀ x, 0 ≤ min (V x) (k : ℝ) := fun x ↦
      le_min (zero_le_one.trans (h.one_le x)) (Nat.cast_nonneg k)
    have hmin_int : Integrable (fun x ↦ min (V x) (k : ℝ)) π :=
      Integrable.of_bound hmin_meas.aestronglyMeasurable k (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hmin_nonneg x)]; exact min_le_right _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hmin_int (ae_of_all _ hmin_nonneg)]
    exact ENNReal.ofReal_le_ofReal (htrunc_le k (Nat.cast_nonneg k))
  have hV_pi_int : Integrable V π := by
    refine ⟨h.measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have h_enorm : (fun x ↦ ‖V x‖ₑ) = fun x ↦ ENNReal.ofReal (V x) := by
      ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (zero_le_one.trans (h.one_le x))]
    rw [h_enorm]; exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hV_pi_le : ∫ x, V x ∂π ≤ b / (1 - lam) :=
    h.integral_le_of_invariant hπ_inv hV_pi_int
  have huniq : ∀ π' : Measure E, IsProbabilityMeasure π' → κ.Invariant π' → π' = π := by
    intro π' _ hπ'_inv
    refine Measure.ext fun A hA ↦ ?_
    have hreal_eq : π'.real A = π.real A := by
      have hconst : ∀ n : ℕ, ∫ x, ((κ ^ n : Kernel E E) x).real A ∂π' = π'.real A := fun n ↦ by
        simp_rw [measureReal_def]
        rw [integral_toReal ((κ ^ n).measurable_coe hA).aemeasurable
          (ae_of_all _ fun x ↦ measure_lt_top _ _)]
        conv_rhs => rw [← hπ'_inv.pow_comp n, Measure.bind_apply hA (κ ^ n).aemeasurable]
      have hpt : ∀ x : E, Tendsto (fun n : ℕ ↦ ((κ ^ n : Kernel E E) x).real A) atTop
          (𝓝 (π.real A)) := fun x ↦ by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hbx : Tendsto (fun n : ℕ ↦ ρ ^ n * (1 + V x + b / (1 - lam))) atTop (𝓝 0) := by
          simpa only [zero_mul] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const _
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbx
        rw [Real.norm_eq_abs]
        have habs := abs_measureReal_sub_le_tvDist_div_two
          (μ := (κ ^ n : Kernel E E) x) (ν := π) (by simp) hA
        have hcomp_dir : (κ ^ n : Kernel E E) x = (κ ^ n : Kernel E E) ∘ₘ Measure.dirac x :=
          (comp_dirac_apply (κ ^ n) x).symm
        have hrate_x := hrate (Measure.dirac x) π
          (integrable_dirac_of_measurable h.measurable x) hV_pi_int n
        rw [← hcomp_dir, hπ_inv.pow_comp n,
          integral_dirac' _ _ h.measurable.stronglyMeasurable] at hrate_x
        exact habs.trans
          (hrate_x.trans (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hρ0 n)))
      have hdom := tendsto_integral_of_dominated_convergence (μ := π') (fun _ : E ↦ (1 : ℝ))
        (fun n ↦ (((κ ^ n : Kernel E E).measurable_coe hA).ennreal_toReal).aestronglyMeasurable)
        (integrable_const (1 : ℝ)) (fun n ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact (ENNReal.toReal_mono ENNReal.one_ne_top
            ((measure_mono (subset_univ A)).trans_eq measure_univ)).trans_eq ENNReal.toReal_one)
        (ae_of_all _ fun x ↦ by simpa only [measureReal_def] using hpt x)
      rw [integral_const, probReal_univ, one_smul] at hdom
      simp_rw [← measureReal_def] at hdom
      exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hconst n).symm) hdom
    rw [measureReal_def, measureReal_def] at hreal_eq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top π' A) (measure_ne_top π A)).mp hreal_eq
  refine ⟨π, ρ, hπ_prob, hπ_inv, huniq, hV_pi_int, hV_pi_le, hρ0, hρ1, ?_, ?_⟩
  · intro μ' _ hμ'_int n
    have hcomp := hrate μ' π hμ'_int hV_pi_int n
    rw [hπ_inv.pow_comp n] at hcomp
    exact hcomp.trans (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hρ0 n))
  · intro x n
    have hcomp := hrate (Measure.dirac x) π
      (integrable_dirac_of_measurable h.measurable x) hV_pi_int n
    rw [comp_dirac_apply, hπ_inv.pow_comp n,
      integral_dirac' _ _ h.measurable.stronglyMeasurable] at hcomp
    exact hcomp.trans (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hρ0 n))

end UnivariateDriftErgodicity

/-! ### Nontrivial Positive and Sharpness Witnesses -/

section Witnesses

/-- **Nontrivial positive witness**: on every nontrivial measurable space with measurable
singletons, `resetMixtureKernel (1 / 2) (Measure.dirac x₀)` satisfies all univariate drift and
small-set Doeblin minorization hypotheses with a proper small set `{x₀}` and a non-constant kernel,
and converges geometrically in total variation to its unique invariant measure `Measure.dirac x₀`.
-/
theorem exists_nontrivial_univariateDrift_tvDist_geometric {X : Type*} [MeasurableSpace X]
    [Nontrivial X] [MeasurableSingletonClass X] :
    ∃ (κ : Kernel X X) (C : Set X) (V : X → ℝ) (lam b ε K_C d : ℝ) (ν π : Measure X)
      (ρ : ℝ),
      IsMarkovKernel κ ∧ C.Nonempty ∧ C ≠ univ ∧ MeasurableSet C ∧ (∃ x y, κ x ≠ κ y) ∧
      SatisfiesUnivariateDrift κ C V lam b ∧ IsSmallSetDoeblinMinorized κ C ε ν ∧ 0 < ε ∧
      (∀ x ∈ C, V x ≤ K_C) ∧ (∀ x ∉ C, d ≤ V x) ∧ b / (1 - lam) - 1 < d ∧
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π' : Measure X, IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      0 ≤ ρ ∧ ρ < 1 ∧
      ∀ x : X, ∀ n : ℕ,
        tvDist ((κ ^ n : Kernel X X) x) π / 2 ≤ ρ ^ n * (1 + V x + b / (1 - lam)) := by
  classical
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  let ν : Measure X := Measure.dirac x₀
  let κ : Kernel X X := resetMixtureKernel (1 / 2) ν
  let C : Set X := {x₀}
  let V : X → ℝ := fun x ↦ if x = x₀ then 1 else 4
  have hmk : IsMarkovKernel κ := isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) ν
  have hC_meas : MeasurableSet C := measurableSet_singleton x₀
  have hκ_ne : κ x₀ ≠ κ x₁ := by
    intro heq
    have h2 := congrArg (fun m : Measure X ↦ m {x₀}) heq
    have h0 : (Measure.dirac x₀) {x₀} = 1 := by simp
    have h1 : (Measure.dirac x₁) {x₀} = 0 := by simp [hne.symm]
    have hx₀' : κ x₀ {x₀} = 1 := by
      dsimp only [κ, ν]
      rw [resetMixtureKernel_apply' (1 / 2) (Measure.dirac x₀) x₀ {x₀}, h0, mul_one, mul_one,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hx₁' : κ x₁ {x₀} = ENNReal.ofReal (1 / 2 : ℝ) := by
      dsimp only [κ, ν]
      rw [resetMixtureKernel_apply' (1 / 2) (Measure.dirac x₀) x₁ {x₀}, h0, h1, mul_zero,
        zero_add, mul_one]
    rw [hx₀', hx₁'] at h2
    have hlt : ENNReal.ofReal (1 / 2 : ℝ) < 1 := ENNReal.ofReal_lt_one.mpr (by norm_num)
    exact hlt.ne h2.symm
  have hV_meas : Measurable V :=
    Measurable.ite (measurableSet_singleton x₀) measurable_const measurable_const
  have hint_κ : ∀ x, Integrable V (κ x) := fun x ↦
    Integrable.of_bound hV_meas.aestronglyMeasurable 4 (ae_of_all _ fun y ↦ by
      dsimp [V]; split_ifs <;> norm_num)
  have hint_val : ∀ x, ∫ y, V y ∂(κ x) = (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * V x := fun x ↦ by
    have hmix : κ x = ENNReal.ofReal (1 / 2 : ℝ) • ν +
        ENNReal.ofReal (1 - (1 / 2 : ℝ)) • Measure.dirac x := by
      ext B _
      dsimp only [κ]
      rw [resetMixtureKernel_apply', _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
        smul_eq_mul, smul_eq_mul, add_comm]
    have hV_sub : ∫ y, V y ∂(ENNReal.ofReal (1 / 2 : ℝ) • ν) = (1 / 2 : ℝ) * 1 := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
      simp [ν, V]
    have hV_dir : ∫ y, V y ∂(ENNReal.ofReal (1 - (1 / 2 : ℝ)) • Measure.dirac x) =
        (1 / 2 : ℝ) * V x := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul,
        integral_dirac' _ _ hV_meas.stronglyMeasurable]
      norm_num
    have hi1 : Integrable V (ENNReal.ofReal (1 / 2 : ℝ) • ν) :=
      ((integrable_dirac_of_measurable hV_meas x₀).smul_measure ENNReal.ofReal_ne_top)
    have hi2 : Integrable V (ENNReal.ofReal (1 - (1 / 2 : ℝ)) • Measure.dirac x) :=
      ((integrable_dirac_of_measurable hV_meas x).smul_measure ENNReal.ofReal_ne_top)
    rw [hmix, integral_add_measure hi1 hi2, hV_sub, hV_dir]
  have hdrift : SatisfiesUnivariateDrift κ C V (3 / 4) 1 := by
    refine ⟨by norm_num, by norm_num, by norm_num, hV_meas,
      fun x ↦ by dsimp [V]; split_ifs <;> norm_num, hint_κ, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hx0 : x = x₀ := hx; rw [hx0, hint_val x₀]; simp [V]; norm_num
    · have hx0 : x ≠ x₀ := hx; rw [hint_val x]; simp [V, hx0]; norm_num
  have hmin : IsSmallSetDoeblinMinorized κ C (1 / 2) ν :=
    isSmallSetDoeblinMinorized_resetMixtureKernel (by norm_num) C ν
  have hC_bdd : ∀ x ∈ C, V x ≤ (1 : ℝ) := fun x hx ↦ by
    have hx0 : x = x₀ := hx; rw [hx0]; simp [V]
  have hd : ∀ x ∉ C, (4 : ℝ) ≤ V x := fun x hx ↦ by
    have hx0 : x ≠ x₀ := hx; simp [V, hx0]
  obtain ⟨π, ρ, _, hπ_inv, huniq, _, _, hρ0, hρ1, _, hpt⟩ :=
    hdrift.exists_tvDist_geometric_of_isSmallSetDoeblinMinorized hC_meas hmin (by norm_num)
      hC_bdd hd (by norm_num)
  refine ⟨κ, C, V, 3 / 4, 1, 1 / 2, 1, 4, ν, π, ρ, hmk, ⟨x₀, rfl⟩,
    fun hCu ↦ hne.symm (show x₁ ∈ C from hCu.symm ▸ mem_univ x₁), hC_meas,
    ⟨x₀, x₁, hκ_ne⟩, hdrift, hmin, by norm_num, hC_bdd, hd, by norm_num, inferInstance, hπ_inv,
    huniq, hρ0, hρ1, hpt⟩

/-- **Sharpness witness for minorization**: on every nontrivial measurable space with measurable
singletons, `Kernel.id` satisfies global univariate drift (`C = univ`, `lam = 1 / 2`, `b = 1`) yet
admits distinct invariant probability measures (`Measure.dirac x₀ ≠ Measure.dirac x₁`), showing that
positive minorization (`0 < ε`) cannot be dropped from
`exists_tvDist_geometric_of_isSmallSetDoeblinMinorized`. -/
theorem exists_nontrivial_univariateDrift_not_unique_invariant {X : Type*} [MeasurableSpace X]
    [Nontrivial X] [MeasurableSingletonClass X] :
    ∃ (κ : Kernel X X) (C : Set X) (V : X → ℝ) (lam b : ℝ) (π₁ π₂ : Measure X),
      IsMarkovKernel κ ∧ SatisfiesUnivariateDrift κ C V lam b ∧
      IsProbabilityMeasure π₁ ∧ IsProbabilityMeasure π₂ ∧
      κ.Invariant π₁ ∧ κ.Invariant π₂ ∧ π₁ ≠ π₂ := by
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  refine ⟨Kernel.id, univ, fun _ ↦ 1, 1 / 2, 1, Measure.dirac x₀, Measure.dirac x₁, inferInstance,
    ⟨by norm_num, by norm_num, by norm_num, measurable_const, fun _ ↦ le_rfl,
      fun _ ↦ integrable_const 1, fun x _ ↦ by simp, fun x hx ↦ (hx (mem_univ x)).elim⟩,
    inferInstance, inferInstance, ?_, ?_, fun heq ↦ ?_⟩
  · rw [Kernel.Invariant]; ext A hA; simp
  · rw [Kernel.Invariant]; ext A hA; simp
  · have h1 := congrArg (fun m : Measure X ↦ m {x₀}) heq
    simp [Measure.dirac_apply' _ (measurableSet_singleton x₀), hne.symm] at h1

end Witnesses

end ProbabilityTheory

end
