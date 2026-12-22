module

public import PaperLib.Probability.Independence.Kronecker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Independence.CesaroStrongLaw.KolmogorovSLLN
import PaperLib.Probability.Independence.CesaroStrongLaw.Summation
import Mathlib.Analysis.PSeries

/-!
# Kolmogorov's Strong Law of Large Numbers

Linear-weight (`b k = k + 1` and `n⁻¹`-normalized) forms of Kolmogorov's strong law of large
numbers for mutually independent (not necessarily identically distributed) random vectors in
$\mathbb{R}^d$ and real-valued random variables under standard Lean axioms, factored onto the
general-weight theory in `PaperLib.Probability.Independence.CesaroStrongLaw.KolmogorovSLLN` and
`PaperLib.Probability.Independence.Kronecker`.

## Main declarations

* `ProbabilityTheory.strong_law_ae_of_summable_variance_div_sq`,
  `ProbabilityTheory.strong_law_ae_sub_mean_of_summable_variance_div_sq`,
  `ProbabilityTheory.strong_law_ae_of_bdd_norm_sq`: Kolmogorov's strong law of large numbers in
  $\mathbb{R}^d$ under summable scaled second moments
  $\sum_{k = 0}^\infty (k + 1)^{-2} \mathbb{E}[\|X_k - \mathbb{E}[X_k]\|^2] < \infty$, and its
  uniformly bounded second-moment corollary.
* `ProbabilityTheory.strong_law_ae_real_of_summable_variance_div_sq`,
  `ProbabilityTheory.strong_law_ae_real_of_summable_var_div_sq`,
  `ProbabilityTheory.strong_law_ae_real_of_bdd_variance`,
  `ProbabilityTheory.strong_law_ae_real_of_uniform_bdd`: scalar real specializations under
  summable scaled variances, uniformly bounded variances, and uniform pointwise bounds.
* `ProbabilityTheory.tendsto_inv_mul_sum_rademacher_infinitePi_ae`,
  `ProbabilityTheory.exists_indep_not_summable_variance_div_sq_not_tendsto_zero`: coordinate strong
  law on the infinite Rademacher product space and sharpness counterexample showing that the
  condition $\sum_{k = 0}^\infty (k + 1)^{-2} \mathrm{Var}(X_k) < \infty$ cannot be dropped.

## References

* V. Kadets, O. Zavarzina, *Strong Law of Large Numbers for Random Sets in Banach spaces*,
  arXiv:2410.04832 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Kolmogorov's Strong Law in `EuclideanSpace ℝ (Fin d)` -/

section EuclideanStrongLaw

private lemma summable_const_div_nat_succ_sq (C : ℝ) :
    Summable fun k : ℕ ↦ C / ((k : ℝ) + 1) ^ 2 := by
  have h1 : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa only [div_eq_mul_inv, one_mul] using h1.mul_left C

private lemma tendsto_inv_smul_of_tendsto_add_one_inv_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : ℕ → E}
    (hs : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • s n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • s n) atTop (𝓝 0) := by
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine hinv.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hsmul : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / (n : ℝ)) •
      (((n : ℝ) + 1)⁻¹ • s n)) atTop (𝓝 ((1 : ℝ) • (0 : E))) :=
    hratio.smul hs
  rw [one_smul] at hsmul
  refine hsmul.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [smul_smul]
  congr 1
  field_simp [hn0, hn1]

/-- **Kolmogorov's Strong Law of Large Numbers** for centered mutually independent random vectors
in $\mathbb{R}^d$: if $(X_k)_{k \in \mathbb{N}}$ are mutually independent, mean-zero, and
square-integrable with $\sum_{k = 0}^\infty (k + 1)^{-2} \int_\Omega \|X_k\|^2\,\mathrm{d}\mu
< \infty$, then $n^{-1} \sum_{k < n} X_k(\omega) \to 0$ as $n \to \infty$ almost surely. -/
theorem strong_law_ae_of_summable_variance_div_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun X μ) (hLp : ∀ k, MemLp (X k) 2 μ)
    (hmean : ∀ k, ∫ ω, X k ω ∂μ = 0)
    (hsum : Summable fun k : ℕ ↦ (∫ ω, ‖X k ω‖ ^ 2 ∂μ) / ((k : ℝ) + 1) ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hb0 : 0 < b 0 := by norm_num [b]
  have hb_mono : Monotone b := fun _ _ hjk ↦ add_le_add_left (Nat.cast_le.mpr hjk) 1
  have hb_top : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  filter_upwards
    [PaperLib.ProbabilityTheory.ae_tendsto_inv_smul_sum_range_zero_of_summable_norm_sq_div
      hind hLp hmean hb0 hb_mono hb_top hsum] with ω hω
  exact tendsto_inv_smul_of_tendsto_add_one_inv_smul hω

/-- **Kolmogorov's Strong Law of Large Numbers** in $\mathbb{R}^d$ for not necessarily centered
mutually independent square-integrable random vectors: if
$\sum_{k = 0}^\infty (k + 1)^{-2} \int_\Omega \|X_k - \mathbb{E}[X_k]\|^2\,\mathrm{d}\mu
< \infty$, then $n^{-1} \sum_{k < n} (X_k(\omega) - \mathbb{E}[X_k]) \to 0$ almost surely. -/
theorem strong_law_ae_sub_mean_of_summable_variance_div_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun X μ) (hLp : ∀ k, MemLp (X k) 2 μ)
    (hsum : Summable fun k : ℕ ↦
      (∫ ω, ‖X k ω - ∫ ω', X k ω' ∂μ‖ ^ 2 ∂μ) / ((k : ℝ) + 1) ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂μ))
      atTop (𝓝 0) := by
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ X k ω - ∫ ω', X k ω' ∂μ
  have hY_ind : iIndepFun Y μ :=
    hind.comp (fun k (v : EuclideanSpace ℝ (Fin d)) ↦ v - ∫ ω', X k ω' ∂μ)
      fun k ↦ (continuous_id.sub continuous_const).measurable
  have hY_Lp : ∀ k, MemLp (Y k) 2 μ := fun k ↦ (hLp k).sub (memLp_const _)
  have hY_mean : ∀ k, ∫ ω, Y k ω ∂μ = 0 := fun k ↦ by
    simp only [Y]
    rw [integral_sub ((hLp k).integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  exact strong_law_ae_of_summable_variance_div_sq hY_ind hY_Lp hY_mean hsum

/-- Uniformly bounded second-moment corollary of **Kolmogorov's Strong Law** in $\mathbb{R}^d$:
if $(X_k)_{k \in \mathbb{N}}$ are mutually independent, mean-zero, and satisfy
$\int_\Omega \|X_k\|^2\,\mathrm{d}\mu \le V$ for all $k$, then
$n^{-1} \sum_{k < n} X_k(\omega) \to 0$ almost surely. -/
theorem strong_law_ae_of_bdd_norm_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun X μ) (hLp : ∀ k, MemLp (X k) 2 μ)
    (hmean : ∀ k, ∫ ω, X k ω ∂μ = 0)
    {V : ℝ} (hbdd : ∀ k, ∫ ω, ‖X k ω‖ ^ 2 ∂μ ≤ V) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0) := by
  refine strong_law_ae_of_summable_variance_div_sq hind hLp hmean ?_
  refine Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))
    (fun k ↦ div_le_div_of_nonneg_right (hbdd k) (sq_nonneg _))
    (summable_const_div_nat_succ_sq V)

end EuclideanStrongLaw

/-! ### 2. Scalar Real Specializations -/

section RealStrongLaw

/-- **Kolmogorov's Strong Law of Large Numbers** for mutually independent square-integrable real
random variables: if $\sum_{k = 0}^\infty (k + 1)^{-2} \mathrm{Var}(X_k) < \infty$, then
$n^{-1} \sum_{k < n} (X_k(\omega) - \mathbb{E}[X_k]) \to 0$ as $n \to \infty$ almost surely. -/
theorem strong_law_ae_real_of_summable_variance_div_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) (hLp : ∀ k, MemLp (X k) 2 μ)
    (hsum : Summable fun k : ℕ ↦
      (∫ ω, (X k ω - ∫ ω', X k ω' ∂μ) ^ 2 ∂μ) / ((k : ℝ) + 1) ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂μ))
      atTop (𝓝 0) := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ X k ω - ∫ ω', X k ω' ∂μ
  have hY_ind : iIndepFun Y μ :=
    hind.comp (fun k (x : ℝ) ↦ x - ∫ ω', X k ω' ∂μ) fun _ ↦ measurable_id.sub_const _
  have hY_Lp : ∀ k, MemLp (Y k) 2 μ := fun k ↦ (hLp k).sub (memLp_const _)
  have hY_mean : ∀ k, ∫ ω, Y k ω ∂μ = 0 := fun k ↦ by
    dsimp only [Y]
    rw [integral_sub ((hLp k).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  let b : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hb0 : 0 < b 0 := by norm_num [b]
  have hb_mono : Monotone b := fun _ _ hjk ↦ add_le_add_left (Nat.cast_le.mpr hjk) 1
  have hb_top : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  filter_upwards
    [PaperLib.ProbabilityTheory.ae_tendsto_inv_mul_sum_range_zero_of_summable_sq_div
      hY_ind hY_Lp hY_mean hb0 hb_mono hb_top hsum] with ω hω
  simpa only [smul_eq_mul] using tendsto_inv_smul_of_tendsto_add_one_inv_smul (E := ℝ) hω

/-- Variance-notation form of `strong_law_ae_real_of_summable_variance_div_sq`. -/
theorem strong_law_ae_real_of_summable_var_div_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) (hLp : ∀ k, MemLp (X k) 2 μ)
    (hsum : Summable fun k : ℕ ↦ variance (X k) μ / ((k : ℝ) + 1) ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂μ))
      atTop (𝓝 0) := by
  refine strong_law_ae_real_of_summable_variance_div_sq hind hLp ?_
  refine hsum.congr fun k ↦ ?_
  rw [variance_eq_integral (hLp k).aestronglyMeasurable.aemeasurable]

/-- Uniformly bounded variance corollary of **Kolmogorov's Strong Law** for real random
variables: if $\mathrm{Var}(X_k) \le V$ for all $k$, then
$n^{-1} \sum_{k < n} (X_k(\omega) - \mathbb{E}[X_k]) \to 0$ almost surely. -/
theorem strong_law_ae_real_of_bdd_variance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) (hLp : ∀ k, MemLp (X k) 2 μ)
    {V : ℝ} (hvar : ∀ k, ∫ ω, (X k ω - ∫ ω', X k ω' ∂μ) ^ 2 ∂μ ≤ V) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂μ))
      atTop (𝓝 0) := by
  refine strong_law_ae_real_of_summable_variance_div_sq hind hLp ?_
  refine Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))
    (fun k ↦ div_le_div_of_nonneg_right (hvar k) (sq_nonneg _))
    (summable_const_div_nat_succ_sq V)

/-- Uniformly bounded corollary of **Kolmogorov's Strong Law** for real random variables: if
$(X_k)_{k \in \mathbb{N}}$ are mutually independent, almost surely measurable, and uniformly
bounded $|X_k(\omega)| \le M$ for all $k$ and $\omega$, then
$n^{-1} \sum_{k < n} (X_k(\omega) - \mathbb{E}[X_k]) \to 0$ almost surely. -/
theorem strong_law_ae_real_of_uniform_bdd
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) (hmeas : ∀ k, AEMeasurable (X k) μ)
    (hbdd : ∃ M : ℝ, ∀ k ω, |X k ω| ≤ M) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂μ))
      atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  have hLp : ∀ k, MemLp (X k) 2 μ := fun k ↦
    MemLp.of_bound (hmeas k).aestronglyMeasurable M (ae_of_all μ (hM k))
  refine strong_law_ae_real_of_bdd_variance hind hLp (V := M ^ 2) fun k ↦ ?_
  rw [← variance_eq_integral (hmeas k)]
  calc
    variance (X k) μ ≤ ((M - -M) / 2) ^ 2 :=
      variance_le_sq_of_bounded (ae_of_all μ fun ω ↦ abs_le.mp (hM k ω)) (hmeas k)
    _ = M ^ 2 := by ring

end RealStrongLaw

/-! ### 3. Non-Vacuity Witness and Sharpness Counterexample -/

section WitnessAndSharpness

-- Non-vacuity witness on the infinite Rademacher product space
-- `Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)` for
-- `strong_law_ae_real_of_uniform_bdd`.
example :
    ∃ X : ℕ → (ℕ → ℝ) → ℝ,
      let μ := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
      iIndepFun X μ ∧ (∀ k, AEMeasurable (X k) μ) ∧ (∃ M : ℝ, ∀ k ω, |X k ω| ≤ M) ∧
        (∀ k, ∫ ω, X k ω ∂μ = 0) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0)) := by
  let μ := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  let c : ℝ → ℝ := fun x ↦ max (-1 : ℝ) (min 1 x)
  have hc_meas : Measurable c := by unfold c; fun_prop
  have hc_bdd : ∀ x, |c x| ≤ 1 := fun x ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ c (ω k)
  have hind : iIndepFun X μ := iIndepFun_infinitePi (X := fun _ ↦ c) fun _ ↦ hc_meas
  have hmeas : ∀ k, AEMeasurable (X k) μ := fun k ↦
    (hc_meas.comp (measurable_pi_apply k)).aemeasurable
  have hbdd : ∃ M : ℝ, ∀ k ω, |X k ω| ≤ M := ⟨1, fun _ ω ↦ hc_bdd (ω _)⟩
  have hmean : ∀ k, ∫ ω, X k ω ∂μ = 0 := fun k ↦ by
    dsimp only [X]
    rw [← integral_map (measurable_pi_apply k).aemeasurable hc_meas.aestronglyMeasurable,
      Measure.infinitePi_map_eval, TauCeti.Probability.integral_rademacherMeasure]
    norm_num [c]
  have hslln := strong_law_ae_real_of_uniform_bdd hind hmeas hbdd
  refine ⟨X, hind, hmeas, hbdd, hmean, ?_⟩
  filter_upwards [hslln] with ω hω
  simpa only [X, hmean, sub_zero] using hω

/-- Almost-sure strong law of large numbers for the canonical coordinate process on the infinite
Rademacher product measure
`Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)`. -/
theorem tendsto_inv_mul_sum_rademacher_infinitePi_ae :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ω k) atTop (𝓝 0) := by
  let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  filter_upwards [(ae_tendsto_rademacher_smul_div_atTop v).1] with ω hω
  have hcoord :
      Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range N, ω k) atTop (𝓝 0) := by
    have h := (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).continuousAt.tendsto.comp hω
    simpa [v, Function.comp_def, smul_eq_mul] using h
  simpa only [smul_eq_mul] using tendsto_inv_smul_of_tendsto_add_one_inv_smul (E := ℝ) hcoord

/-- Sharpness witness for Kolmogorov's Strong Law: the scaled Rademacher process
$X_k = (k + 1)\varepsilon_k$ on the infinite Rademacher product space is mutually independent,
centered, and square-integrable, yet fails $\sum_{k = 0}^\infty (k + 1)^{-2} \mathrm{Var}(X_k)
< \infty$ and fails $n^{-1} \sum_{k < n} (X_k - \mathbb{E}[X_k]) \to 0$ almost surely (indeed,
on a full-measure event). -/
theorem exists_indep_not_summable_variance_div_sq_not_tendsto_zero :
    ∃ (μ : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ k, MemLp (X k) 2 μ) ∧
      (∀ k, ∫ ω, X k ω ∂μ = 0) ∧
      ¬ Summable (fun k : ℕ ↦
        (∫ ω, (X k ω - ∫ ω', X k ω' ∂μ) ^ 2 ∂μ) / ((k : ℝ) + 1) ^ 2) ∧
      (∀ᵐ ω ∂μ, ¬ Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂μ))
        atTop (𝓝 0)) ∧
      ¬ ∀ᵐ ω ∂μ, Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂μ))
        atTop (𝓝 0) := by
  let μ := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ (k : ℝ) * ω k
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ Z (k + 1) ω
  obtain ⟨hindZ, hLpZ, hmeanZ, hvarZ, _, hdivZ⟩ :=
    PaperLib.ProbabilityTheory.rademacher_mul_not_summable_var_div
  have hind : iIndepFun X μ := hindZ.precomp (g := (· + 1)) (add_left_injective 1)
  have hLp : ∀ k, MemLp (X k) 2 μ := fun k ↦ hLpZ (k + 1)
  have hmean : ∀ k, ∫ ω, X k ω ∂μ = 0 := fun k ↦ hmeanZ (k + 1)
  have hvar : ∀ k, (∫ ω, (X k ω - ∫ ω', X k ω' ∂μ) ^ 2 ∂μ) / ((k : ℝ) + 1) ^ 2 = 1 := fun k ↦ by
    simpa only [X, Z, Nat.cast_add, Nat.cast_one] using hvarZ (k + 1) (Nat.le_add_left 1 k)
  have hnot_sum : ¬ Summable (fun k : ℕ ↦
      (∫ ω, (X k ω - ∫ ω', X k ω' ∂μ) ^ 2 ∂μ) / ((k : ℝ) + 1) ^ 2) := by
    simp_rw [hvar]
    intro hsum
    exact one_ne_zero (tendsto_const_nhds_iff.mp hsum.tendsto_atTop_zero)
  have hnot_tendsto_ae : ∀ᵐ ω ∂μ, ¬ Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂μ))
      atTop (𝓝 0) := by
    filter_upwards [hdivZ] with ω hω hT
    refine hω 0 (hT.congr fun n ↦ ?_)
    rw [PaperLib.ProbabilityTheory.cesaroMean_real_eq]
    congr 1
    have hIcc : ∑ l ∈ Finset.Icc 1 n, (l : ℝ) * ω l =
        ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * ω (k + 1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih, Finset.sum_range_succ]
    rw [hIcc]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [X, Z, hmean k, sub_zero]
  have hnot_ae : ¬ ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂μ))
      atTop (𝓝 0) := by
    intro hae
    have hfalse : ∀ᵐ _ ∂μ, False := by
      filter_upwards [hae, hnot_tendsto_ae] with ω h1 h2
      exact h2 h1
    rw [ae_iff] at hfalse
    simp only [not_false_eq_true, ofPred_true, measure_univ] at hfalse
    exact one_ne_zero hfalse
  exact ⟨μ, X, inferInstance, hind, hLp, hmean, hnot_sum, hnot_tendsto_ae, hnot_ae⟩

end WitnessAndSharpness

end ProbabilityTheory
