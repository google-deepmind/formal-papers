module

public import PaperLib.Probability.BranchingProcess.BellmanHarris
public import TauCeti.Probability.Renewal.Equation

import PaperLib.Probability.Distributions.CountConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Bellman–Harris Renewal Equations, Analytic PGFs, and Monotonicity

This module develops the renewal-theoretic mean and probability-generating-function theory for
age-dependent Bellman–Harris branching processes on `ProbabilityTheory.bhTreeMeasure`:

1. **Mean population and probability generating function**:
   `ProbabilityTheory.bhMean` and `ProbabilityTheory.bhPGF`, with $[0, 1]$-bounds, monotonicity,
   series expansion, and non-explosive `lintegral` identification.
2. **Renewal equations and contraction uniqueness**:
   `ProbabilityTheory.bhMean_eq_renewalConv_add` and `ProbabilityTheory.bhPGF_eq_renewal` via root
   disintegration (`ProbabilityTheory.bhTreeMeasure_map_root_shift`), Lipschitz PGF estimate
   `ProbabilityTheory.abs_pgf_sub_pgf_le`, weighted `sSup` contraction uniqueness under the sharp
   nonexplosion condition $m(\nu)\,\mu(\{0\}) < 1$, and pathwise monotonicity / PGF antitonicity
   when $\nu(\{0\}) = 0$.
3. **Analyticity, series differentiation, and $[0, 1]$ density integration**:
   continuity on $[-1, 1]$, analyticity on $(-1, 1)$, power-series derivative expansion
   `ProbabilityTheory.hasSum_deriv_bhPGF`, left-hand limit $\lim_{s \uparrow 1} F_T'(s) = M(T)$,
   and Tonelli integration $\int_0^1 F_T'(s)\,\mathrm{d}s = 1 - F_T(0)$ with no moment hypotheses.

## Main declarations

- `ProbabilityTheory.bhMean`, `ProbabilityTheory.bhPGF`, `ProbabilityTheory.abs_pgf_sub_pgf_le`.
- `ProbabilityTheory.bhMean_eq_renewalConv_add`, `ProbabilityTheory.bhPGF_eq_renewal`,
  `ProbabilityTheory.eq_zero_of_abs_le_offspringMean_integral`,
  `ProbabilityTheory.eq_bhMean_of_renewalEq`, `ProbabilityTheory.eq_bhPGF_of_renewalEq`,
  `ProbabilityTheory.bhPGF_zero_of_null_zero`.
- `ProbabilityTheory.bhPopSize_mono_of_one_le_offspring`,
  `ProbabilityTheory.ae_forall_bhPopSize_mono_of_null_zero`,
  `ProbabilityTheory.antitone_bhPGF_of_null_zero`.
- `ProbabilityTheory.continuousOn_bhPGF_Icc`, `ProbabilityTheory.analyticOnNhd_bhPGF`,
  `ProbabilityTheory.hasSum_deriv_bhPGF`, `ProbabilityTheory.deriv_bhPGF_nonneg`,
  `ProbabilityTheory.tendsto_deriv_bhPGF_nhdsLT_one`,
  `ProbabilityTheory.integrableOn_mul_deriv_bhPGF_Ioo`,
  `ProbabilityTheory.integrableOn_deriv_bhPGF_Ioo`,
  `ProbabilityTheory.integral_mul_deriv_bhPGF_Ioo_eq_tsum`,
  `ProbabilityTheory.integral_deriv_bhPGF_Ioo`.

## References

* Jan Lukas Igelbrink, Jasper Ischebeck, *Ancestral reproductive bias in continuous time
  branching trees under various sampling schemes*, arXiv:2309.05998 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal MeasureTheory

namespace ProbabilityTheory

open TauCeti.Probability

/-! ### 1. Mean population size and probability generating function -/

section MeanAndPGF

/-- Mean population size $M(t) = \mathbb{E}[N_t]$ of the Bellman–Harris process with offspring
law $\nu$ and lifetime law $\mu$ at time $t \in \mathbb{R}_{\ge 0}$. -/
def bhMean (ν : Measure ℕ) (μ : Measure ℝ≥0) (t : ℝ≥0) : ℝ :=
  ∫ ω, (bhPopSize ω t : ℝ) ∂bhTreeMeasure ν μ

/-- Definitional unfolding of `ProbabilityTheory.bhMean`. -/
theorem bhMean_def (ν : Measure ℕ) (μ : Measure ℝ≥0) (t : ℝ≥0) :
    bhMean ν μ t = ∫ ω, (bhPopSize ω t : ℝ) ∂bhTreeMeasure ν μ := rfl

/-- `ProbabilityTheory.bhMean` is everywhere nonnegative. -/
theorem bhMean_nonneg (ν : Measure ℕ) (μ : Measure ℝ≥0) (t : ℝ≥0) : 0 ≤ bhMean ν μ t :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Probability generating function $F_t(s) = \mathbb{E}[s^{N_t}]$ of the Bellman–Harris process
at time $t \in \mathbb{R}_{\ge 0}$. -/
def bhPGF (ν : Measure ℕ) (μ : Measure ℝ≥0) (t : ℝ≥0) (s : ℝ) : ℝ :=
  TauCeti.Probability.pgf (fun ω ↦ bhPopSize ω t) (bhTreeMeasure ν μ) s

/-- Definitional unfolding of `ProbabilityTheory.bhPGF`. -/
theorem bhPGF_def (ν : Measure ℕ) (μ : Measure ℝ≥0) (t : ℝ≥0) (s : ℝ) :
    bhPGF ν μ t s = TauCeti.Probability.pgf (fun ω ↦ bhPopSize ω t) (bhTreeMeasure ν μ) s := rfl

/-- Evaluation of `ProbabilityTheory.bhPGF` at `s = 0` yields the extinction probability
at time `t`. -/
@[simp, grind =]
theorem bhPGF_zero_arg (ν : Measure ℕ) (μ : Measure ℝ≥0) (t : ℝ≥0) :
    bhPGF ν μ t 0 = (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = 0} := by
  rw [bhPGF_def, ← pgf_map (measurable_bhPopSize t).aemeasurable, pgf_zero,
    map_measureReal_apply (measurable_bhPopSize t) (measurableSet_singleton 0)]
  rfl

/-- Evaluation of `ProbabilityTheory.bhPGF` at `s = 1` equals `1`. -/
@[simp, grind =]
theorem bhPGF_one_arg (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (t : ℝ≥0) : bhPGF ν μ t 1 = 1 := by
  rw [bhPGF_def, pgf_one, probReal_univ]

/-- On `[-1, 1]`, `|bhPGF ν μ t s| ≤ 1`. -/
theorem abs_bhPGF_le_one (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (t : ℝ≥0) {s : ℝ} (hs : |s| ≤ 1) :
    |bhPGF ν μ t s| ≤ 1 := by
  rw [bhPGF_def, ← pgf_map (measurable_bhPopSize t).aemeasurable]
  exact abs_pgf_le_one ((bhTreeMeasure ν μ).map (fun ω ↦ bhPopSize ω t)) hs

/-- On `[0, 1]`, `bhPGF ν μ t s` takes values in `[0, 1]`. -/
theorem bhPGF_mem_Icc (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (t : ℝ≥0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    bhPGF ν μ t s ∈ Icc (0 : ℝ) 1 :=
  ⟨by rw [bhPGF_def, pgf_def]; exact integral_nonneg fun _ ↦ pow_nonneg hs.1 _,
    (le_abs_self _).trans (abs_bhPGF_le_one ν μ t (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩))⟩

/-- `ProbabilityTheory.bhPGF ν μ t` is monotone nondecreasing on `[0, 1]`. -/
theorem monotoneOn_bhPGF_Icc (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (t : ℝ≥0) : MonotoneOn (bhPGF ν μ t) (Icc (0 : ℝ) 1) := by
  intro s₁ hs₁ s₂ hs₂ hle
  have habs₁ : |s₁| ≤ 1 := abs_le.mpr ⟨by linarith [hs₁.1], hs₁.2⟩
  have habs₂ : |s₂| ≤ 1 := abs_le.mpr ⟨by linarith [hs₂.1], hs₂.2⟩
  rw [bhPGF_def, bhPGF_def, pgf_def, pgf_def]
  exact integral_mono
    (integrable_pow_of_abs_le_one (measurable_bhPopSize t).aemeasurable habs₁)
    (integrable_pow_of_abs_le_one (measurable_bhPopSize t).aemeasurable habs₂)
    fun ω ↦ pow_le_pow_left₀ hs₁.1 hle _

/-- Power-series expansion of `ProbabilityTheory.bhPGF` on `[-1, 1]`. -/
theorem hasSum_bhPGF (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (t : ℝ≥0) {s : ℝ} (hs : |s| ≤ 1) :
    HasSum (fun n : ℕ ↦ (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n} * s ^ n)
      (bhPGF ν μ t s) := by
  have hm := measurable_bhPopSize t
  rw [bhPGF_def, ← pgf_map hm.aemeasurable s]
  have hsum := hasSum_pgf ((bhTreeMeasure ν μ).map (fun ω ↦ bhPopSize ω t)) hs
  have hfn : (fun n : ℕ ↦ ((bhTreeMeasure ν μ).map (fun ω ↦ bhPopSize ω t)).real {n} * s ^ n) =
      fun n : ℕ ↦ (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n} * s ^ n := by
    funext n
    rw [map_measureReal_apply hm (measurableSet_singleton n)]
    rfl
  rwa [hfn] at hsum

/-- Power-series `tsum` formula for `ProbabilityTheory.bhPGF` on `[-1, 1]`. -/
theorem bhPGF_eq_tsum (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (t : ℝ≥0) {s : ℝ} (hs : |s| ≤ 1) :
    bhPGF ν μ t s = ∑' n : ℕ, (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n} * s ^ n :=
  (hasSum_bhPGF ν μ t hs).tsum_eq.symm

/-- Measurability of `t ↦ bhPGF ν μ t s` in time. -/
@[fun_prop]
theorem measurable_bhPGF (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (s : ℝ) :
    Measurable (fun t : ℝ≥0 ↦ bhPGF ν μ t s) := by
  have hstr : StronglyMeasurable
      (Function.uncurry fun (t : ℝ≥0) (ω : List ℕ → ℕ × ℝ≥0) ↦ s ^ bhPopSize ω t) :=
    (Measurable.pow measurable_const
      (measurable_uncurry_bhPopSize.comp measurable_swap)).stronglyMeasurable
  simpa only [bhPGF_def, pgf_def] using
    (hstr.integral_prod_right (ν := bhTreeMeasure ν μ)).measurable

/-- Under the nonexplosion condition, `bhMean ν μ t` equals `(∫⁻ ω, bhPopCount ω t).toReal`. -/
theorem bhMean_eq_toReal_lintegral_bhPopCount (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [HasFiniteOffspringMean ν] [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1)
    (t : ℝ≥0) :
    bhMean ν μ t = (∫⁻ ω, bhPopCount ω t ∂bhTreeMeasure ν μ).toReal := by
  have hnn : 0 ≤ᵐ[bhTreeMeasure ν μ] fun ω ↦ (bhPopSize ω t : ℝ) :=
    ae_of_all _ fun _ ↦ Nat.cast_nonneg _
  have heq := ofReal_integral_eq_lintegral_ofReal (integrable_bhPopSize ν μ h0 t) hnn
  have hnonneg : 0 ≤ bhMean ν μ t := bhMean_nonneg ν μ t
  rw [← ENNReal.toReal_ofReal hnonneg, bhMean_def, heq]
  congr 1
  calc ∫⁻ ω, ENNReal.ofReal (bhPopSize ω t : ℝ) ∂bhTreeMeasure ν μ
      = ∫⁻ ω, (bhPopSize ω t : ℝ≥0∞) ∂bhTreeMeasure ν μ :=
        lintegral_congr fun _ ↦ ENNReal.ofReal_natCast _
    _ = ∫⁻ ω, bhPopCount ω t ∂bhTreeMeasure ν μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_forall_natCast_bhPopSize_eq ν μ h0] with ω hω
        exact hω t

/-- Under the nonexplosion condition, `bhMean ν μ t` is bounded exponentially in time. -/
theorem bhMean_le_exp_div (ν : Measure ℕ) (μ : Measure ℝ≥0) [HasFiniteOffspringMean ν]
    [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hr : offspringMean ν * (∫ x : ℝ≥0, Real.exp (-θ * (x : ℝ)) ∂μ) < 1) (t : ℝ≥0) :
    bhMean ν μ t ≤ Real.exp (θ * (t : ℝ)) /
      (1 - offspringMean ν * ∫ x : ℝ≥0, Real.exp (-θ * (x : ℝ)) ∂μ) := by
  rw [bhMean_eq_toReal_lintegral_bhPopCount ν μ h0 t]
  have hlin : ∫⁻ ω, bhPopCount ω t ∂bhTreeMeasure ν μ ≤
      ENNReal.ofReal (Real.exp (θ * (t : ℝ)) /
        (1 - offspringMean ν * ∫ x : ℝ≥0, Real.exp (-θ * (x : ℝ)) ∂μ)) :=
    (lintegral_mono fun ω ↦ bhPopCount_le_bhBornCount ω t).trans
      (lintegral_bhBornCount_le ν μ hθ hr t)
  exact ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (Real.exp_pos _).le (sub_pos.mpr hr).le) hlin

/-- Under the nonexplosion condition, `ProbabilityTheory.bhMean ν μ` is locally bounded on every
compact interval `[0, T]`. -/
theorem exists_bound_bhMean (ν : Measure ℕ) (μ : Measure ℝ≥0) [HasFiniteOffspringMean ν]
    [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1) (T : ℝ≥0) :
    ∃ C : ℝ, ∀ t ≤ T, |bhMean ν μ t| ≤ C := by
  obtain ⟨θ, hθ, hr⟩ := exists_exp_decay_lt_one μ h0
  let r := offspringMean ν * ∫ x : ℝ≥0, Real.exp (-θ * (x : ℝ)) ∂μ
  refine ⟨Real.exp (θ * (T : ℝ)) / (1 - r), fun t ht ↦ ?_⟩
  rw [abs_of_nonneg (bhMean_nonneg ν μ t)]
  refine (bhMean_le_exp_div ν μ h0 hθ.le hr t).trans ?_
  refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hr).le
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hθ.le)

/-- Under the nonexplosion condition, `ProbabilityTheory.bhMean ν μ` is measurable in time. -/
@[fun_prop]
theorem measurable_bhMean (ν : Measure ℕ) (μ : Measure ℝ≥0) [HasFiniteOffspringMean ν]
    [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1) :
    Measurable (bhMean ν μ) := by
  have heq : bhMean ν μ = fun t : ℝ≥0 ↦ (∫⁻ ω, bhPopCount ω t ∂bhTreeMeasure ν μ).toReal :=
    funext (bhMean_eq_toReal_lintegral_bhPopCount ν μ h0)
  rw [heq]
  have hm_swap : Measurable (fun p : ℝ≥0 × (List ℕ → ℕ × ℝ≥0) ↦ bhPopCount p.2 p.1) :=
    measurable_uncurry_bhPopCount.comp measurable_swap
  exact hm_swap.lintegral_prod_right'.ennreal_toReal

end MeanAndPGF

/-! ### 2. Renewal equations, Lipschitz PGF estimate, and contraction uniqueness -/

section RenewalAndUniqueness

/-- For a finite-mean offspring law `ν` on `ℕ`, the probability generating function `pgf id ν` is
`offspringMean ν`-Lipschitz on `[-1, 1]`. -/
theorem abs_pgf_sub_pgf_le (ν : Measure ℕ) [HasFiniteOffspringMean ν] {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |TauCeti.Probability.pgf id ν a - TauCeti.Probability.pgf id ν b| ≤
      offspringMean ν * |a - b| := by
  have hpow_le : ∀ k : ℕ, |a ^ k - b ^ k| ≤ (k : ℝ) * |a - b| := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
      rw [hsplit]
      calc |a * (a ^ k - b ^ k) + (a - b) * b ^ k|
          ≤ |a * (a ^ k - b ^ k)| + |(a - b) * b ^ k| := abs_add_le _ _
        _ = |a| * |a ^ k - b ^ k| + |a - b| * |b| ^ k := by rw [abs_mul, abs_mul, abs_pow]
        _ ≤ 1 * ((k : ℝ) * |a - b|) + |a - b| * (1 : ℝ) ^ k := by gcongr
        _ = ((k + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring
  have hint_a : Integrable (fun k : ℕ ↦ a ^ k) ν := by
    simpa only [id_eq] using integrable_pow_of_abs_le_one (μ := ν) aemeasurable_id ha
  have hint_b : Integrable (fun k : ℕ ↦ b ^ k) ν := by
    simpa only [id_eq] using integrable_pow_of_abs_le_one (μ := ν) aemeasurable_id hb
  have hint_k : Integrable (fun k : ℕ ↦ (k : ℝ) * |a - b|) ν :=
    (HasFiniteOffspringMean.integrable_natCast (μ := ν)).mul_const _
  rw [pgf_def, pgf_def]
  simp only [id_eq]
  rw [← integral_sub hint_a hint_b, ← Real.norm_eq_abs]
  calc ‖∫ k : ℕ, (a ^ k - b ^ k) ∂ν‖
      ≤ ∫ k : ℕ, ‖a ^ k - b ^ k‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ k : ℕ, (k : ℝ) * |a - b| ∂ν := by
        refine integral_mono (hint_a.sub hint_b).norm hint_k fun k ↦ ?_
        simpa only [Real.norm_eq_abs] using hpow_le k
    _ = offspringMean ν * |a - b| := by rw [integral_mul_const, offspringMean_def]

private lemma measurable_bhRootTuple :
    Measurable (fun ω : List ℕ → ℕ × ℝ≥0 ↦ (ω [], fun i : ℕ ↦ bhShift [i] ω)) :=
  (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_bhShift [i])

private lemma measurable_prod_range {β : Type*} [MeasurableSpace β] (n : β → ℕ)
    (hn : Measurable n) (F : β → ℕ → ℝ) (hF : ∀ i : ℕ, Measurable fun x : β ↦ F x i) :
    Measurable fun x : β ↦ ∏ i ∈ Finset.range (n x), F x i := by
  intro A hA
  have hpre : (fun x : β ↦ ∏ i ∈ Finset.range (n x), F x i) ⁻¹' A =
      ⋃ k : ℕ, {x : β | n x = k} ∩ ((fun x : β ↦ ∏ i ∈ Finset.range k, F x i) ⁻¹' A) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      exists_eq_left']
  rw [hpre]
  refine MeasurableSet.iUnion fun k ↦ ?_
  exact (hn (measurableSet_singleton k)).inter
    (hA.preimage (Finset.measurable_prod _ fun i _ ↦ hF i))

/-- Renewal equation for `ProbabilityTheory.bhMean`:
`bhMean ν μ t = μ.real (Ioi t) + offspringMean ν * renewalConv (bhMean ν μ) μ t`. -/
theorem bhMean_eq_renewalConv_add (ν : Measure ℕ) (μ : Measure ℝ≥0) [HasFiniteOffspringMean ν]
    [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1) (t : ℝ≥0) :
    bhMean ν μ t = μ.real (Ioi t) + offspringMean ν * renewalConv (bhMean ν μ) μ t := by
  let P := bhTreeMeasure ν μ
  let Q := Measure.infinitePi fun _ : ℕ ↦ P
  let M : ℝ≥0 → ℝ≥0∞ := fun s ↦ ∫⁻ ω, bhPopCount ω s ∂P
  have hM_meas : Measurable M :=
    (measurable_uncurry_bhPopCount.comp measurable_swap).lintegral_prod_right'
  let F : (ℕ × ℝ≥0) × (ℕ → List ℕ → ℕ × ℝ≥0) → ℝ≥0∞ := fun z ↦
    if t < z.1.2 then 1 else ∑' i : ℕ, if i < z.1.1 then bhPopCount (z.2 i) (t - z.1.2) else 0
  have hF_meas : Measurable F := by
    refine Measurable.ite (measurableSet_lt measurable_const (measurable_snd.comp measurable_fst))
      measurable_const (Measurable.tsum fun i ↦ Measurable.ite
        (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)) ?_
        measurable_const)
    have hm1 : Measurable (fun z : (ℕ × ℝ≥0) × (ℕ → List ℕ → ℕ × ℝ≥0) ↦ z.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hm2 : Measurable (fun z : (ℕ × ℝ≥0) × (ℕ → List ℕ → ℕ × ℝ≥0) ↦ t - z.1.2) :=
      measurable_const.sub (measurable_snd.comp measurable_fst)
    exact measurable_uncurry_bhPopCount.comp (hm1.prodMk hm2)
  have hcomp : (fun ω : List ℕ → ℕ × ℝ≥0 ↦ bhPopCount ω t) =
      fun ω ↦ F (ω [], fun i ↦ bhShift [i] ω) := by
    funext ω
    dsimp [F]
    by_cases ht : t < (ω []).2
    · simp only [ht, ↓reduceIte, bhPopCount_of_lt_rootLifetime ht]
    · simp only [ht, ↓reduceIte]
      rw [bhPopCount_of_rootLifetime_le (not_lt.mp ht),
        tsum_eq_sum (s := Finset.range (ω []).1) fun i hi ↦ by simp [Finset.mem_range.not.mp hi]]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]
  have hinner : ∀ p : ℕ × ℝ≥0,
      ∫⁻ g, F (p, g) ∂Q = if t < p.2 then 1 else (p.1 : ℝ≥0∞) * M (t - p.2) := fun p ↦ by
    dsimp [F]
    by_cases hp : t < p.2
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      have hm_summand : ∀ i : ℕ, Measurable (fun g : ℕ → List ℕ → ℕ × ℝ≥0 ↦
          if i < p.1 then bhPopCount (g i) (t - p.2) else 0) := fun i ↦
        Measurable.ite (measurableSet_lt measurable_const measurable_const)
          ((measurable_bhPopCount (t - p.2)).comp (measurable_pi_apply i)) measurable_const
      rw [lintegral_tsum (f := fun (i : ℕ) (g : ℕ → List ℕ → ℕ × ℝ≥0) ↦
          if i < p.1 then bhPopCount (g i) (t - p.2) else 0)
        fun i ↦ (hm_summand i).aemeasurable]
      rw [tsum_eq_sum (s := Finset.range p.1) fun i hi ↦ by simp [Finset.mem_range.not.mp hi]]
      have hterm : ∀ i ∈ Finset.range p.1,
          (∫⁻ g, (if i < p.1 then bhPopCount (g i) (t - p.2) else 0) ∂Q) = M (t - p.2) := by
        intro i hi
        simp only [Finset.mem_range.mp hi, ↓reduceIte]
        rw [← lintegral_map (measurable_bhPopCount (t - p.2)) (measurable_pi_apply i),
          (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) i).map_eq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hM_rec : M t = μ (Ioi t) +
      (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) * ∫⁻ τ in Iic t, M (t - τ) ∂μ := by
    calc M t = ∫⁻ ω, F (ω [], fun i ↦ bhShift [i] ω) ∂P := by rw [← hcomp]
      _ = ∫⁻ z, F z ∂((ν.prod μ).prod Q) := by
          rw [← lintegral_map hF_meas measurable_bhRootTuple, bhTreeMeasure_map_root_shift]
      _ = ∫⁻ p : ℕ × ℝ≥0, ∫⁻ g, F (p, g) ∂Q ∂(ν.prod μ) :=
          lintegral_prod F hF_meas.aemeasurable
      _ = ∫⁻ p : ℕ × ℝ≥0, (if t < p.2 then 1 else (p.1 : ℝ≥0∞) * M (t - p.2)) ∂(ν.prod μ) :=
          lintegral_congr hinner
      _ = ∫⁻ k : ℕ, ∫⁻ τ : ℝ≥0,
            ((Ioi t).indicator (fun _ ↦ (1 : ℝ≥0∞)) τ +
              (Iic t).indicator (fun τ ↦ (k : ℝ≥0∞) * M (t - τ)) τ) ∂μ ∂ν := by
          have hpm : Measurable (fun p : ℕ × ℝ≥0 ↦
              if t < p.2 then (1 : ℝ≥0∞) else (p.1 : ℝ≥0∞) * M (t - p.2)) :=
            Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const
              (((measurable_of_countable fun k : ℕ ↦ (k : ℝ≥0∞)).comp measurable_fst).mul
                (hM_meas.comp (measurable_const.sub measurable_snd)))
          rw [lintegral_prod _ hpm.aemeasurable]
          refine lintegral_congr fun k ↦ lintegral_congr fun τ ↦ ?_
          by_cases hτ : t < τ
          · have hn : τ ∉ Iic t := not_le.mpr hτ
            simp [hτ, Set.mem_Ioi.mpr hτ, hn]
          · have hm : τ ∈ Iic t := not_lt.mp hτ
            simp [hτ, hm]
      _ = ∫⁻ k : ℕ, (μ (Ioi t) + (k : ℝ≥0∞) * ∫⁻ τ in Iic t, M (t - τ) ∂μ) ∂ν := by
          refine lintegral_congr fun k ↦ ?_
          have hm1 : Measurable (fun τ : ℝ≥0 ↦ (Ioi t).indicator (fun _ ↦ (1 : ℝ≥0∞)) τ) :=
            measurable_const.indicator measurableSet_Ioi
          have hm2 : Measurable (fun τ : ℝ≥0 ↦ M (t - τ)) :=
            hM_meas.comp (measurable_const.sub measurable_id)
          rw [lintegral_add_left hm1, lintegral_indicator measurableSet_Ioi, setLIntegral_const,
            one_mul, lintegral_indicator measurableSet_Iic, lintegral_const_mul _ hm2]
      _ = μ (Ioi t) + (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) * ∫⁻ τ in Iic t, M (t - τ) ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_mul_const _ (measurable_of_countable fun k : ℕ ↦ (k : ℝ≥0∞))]
  have hν_eq : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν) = ENNReal.ofReal (offspringMean ν) := by
    simp_rw [← ENNReal.ofReal_natCast]
    rw [← ofReal_integral_eq_lintegral_ofReal (HasFiniteOffspringMean.integrable_natCast (μ := ν))
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _), ← offspringMean_def]
  have hIic_eq :
      (∫⁻ τ in Iic t, M (t - τ) ∂μ) = ENNReal.ofReal (renewalConv (bhMean ν μ) μ t) := by
    obtain ⟨C, hC⟩ := exists_bound_bhMean ν μ h0 t
    have hint_conv : IntegrableOn (fun τ ↦ bhMean ν μ (t - τ)) (Iic t) μ :=
      integrableOn_Iic_sub (measurable_bhMean ν μ h0) hC (measure_ne_top μ (Iic t))
    conv_rhs => rw [renewalConv_def]
    rw [ofReal_integral_eq_lintegral_ofReal hint_conv
      (Eventually.of_forall fun _ ↦ bhMean_nonneg ν μ _)]
    refine setLIntegral_congr_fun measurableSet_Iic fun τ _ ↦ ?_
    rw [bhMean_eq_toReal_lintegral_bhPopCount ν μ h0 (t - τ), ENNReal.ofReal_toReal]
    obtain ⟨θ, hθ, hr⟩ := exists_exp_decay_lt_one μ h0
    exact ((lintegral_mono fun ω ↦ bhPopCount_le_bhBornCount ω (t - τ)).trans
      (lintegral_bhBornCount_le ν μ hθ.le hr (t - τ))).trans_lt ENNReal.ofReal_lt_top |>.ne
  rw [bhMean_eq_toReal_lintegral_bhPopCount ν μ h0 t]
  change (M t).toReal = μ.real (Ioi t) + offspringMean ν * renewalConv (bhMean ν μ) μ t
  rw [hM_rec, hν_eq, hIic_eq, ← ENNReal.ofReal_mul (offspringMean_nonneg ν)]
  have hμ_eq : μ (Ioi t) = ENNReal.ofReal (μ.real (Ioi t)) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hnonneg_rhs : 0 ≤ offspringMean ν * renewalConv (bhMean ν μ) μ t := by
    rw [renewalConv_def]
    exact mul_nonneg (offspringMean_nonneg ν) (integral_nonneg fun _ ↦ bhMean_nonneg ν μ _)
  rw [hμ_eq, ← ENNReal.ofReal_add measureReal_nonneg hnonneg_rhs,
    ENNReal.toReal_ofReal (add_nonneg measureReal_nonneg hnonneg_rhs)]

/-- Nonlinear renewal equation for `ProbabilityTheory.bhPGF`: for `|s| ≤ 1`,
`bhPGF ν μ t s = s * μ.real (Ioi t) + ∫ x in Iic t, pgf id ν (bhPGF ν μ (t - x) s) ∂μ`. -/
theorem bhPGF_eq_renewal (ν : Measure ℕ) (μ : Measure ℝ≥0) [HasFiniteOffspringMean ν]
    [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1) (t : ℝ≥0) {s : ℝ}
    (hs : |s| ≤ 1) :
    bhPGF ν μ t s =
      s * μ.real (Ioi t) +
        ∫ x in Iic t, TauCeti.Probability.pgf id ν (bhPGF ν μ (t - x) s) ∂μ := by
  let P := bhTreeMeasure ν μ
  let Q := Measure.infinitePi fun _ : ℕ ↦ P
  let G : (ℕ × ℝ≥0) × (ℕ → List ℕ → ℕ × ℝ≥0) → ℝ := fun z ↦
    if t < z.1.2 then s else ∏ i ∈ Finset.range z.1.1, s ^ bhPopSize (z.2 i) (t - z.1.2)
  have hG_meas : Measurable G := by
    refine Measurable.ite (measurableSet_lt measurable_const (measurable_snd.comp measurable_fst))
      measurable_const ?_
    refine measurable_prod_range (fun z : (ℕ × ℝ≥0) × (ℕ → List ℕ → ℕ × ℝ≥0) ↦ z.1.1)
      (measurable_fst.comp measurable_fst) (fun z i ↦ s ^ bhPopSize (z.2 i) (t - z.1.2))
      fun i ↦ ?_
    have hm1 : Measurable (fun z : (ℕ × ℝ≥0) × (ℕ → List ℕ → ℕ × ℝ≥0) ↦ z.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hm2 : Measurable (fun z : (ℕ × ℝ≥0) × (ℕ → List ℕ → ℕ × ℝ≥0) ↦ t - z.1.2) :=
      measurable_const.sub (measurable_snd.comp measurable_fst)
    exact measurable_const.pow (measurable_uncurry_bhPopSize.comp (hm1.prodMk hm2))
  have hG_bound : ∀ z, ‖G z‖ ≤ (1 : ℝ) := fun z ↦ by
    dsimp [G]
    split_ifs
    · simpa [Real.norm_eq_abs] using hs
    · simp only [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
        simpa [abs_pow] using pow_le_one₀ (abs_nonneg s) hs
  have hG_int : Integrable G ((ν.prod μ).prod Q) :=
    (integrable_const (1 : ℝ)).mono' hG_meas.aestronglyMeasurable (ae_of_all _ hG_bound)
  have hcomp_ae : (fun ω : List ℕ → ℕ × ℝ≥0 ↦ s ^ bhPopSize ω t) =ᵐ[P]
      fun ω ↦ G (ω [], fun i ↦ bhShift [i] ω) := by
    filter_upwards [ae_forall_bhPopCount_lt_top ν μ h0] with ω hfin
    dsimp [G]
    by_cases ht : t < (ω []).2
    · simp only [ht, ↓reduceIte, bhPopSize_of_lt_rootLifetime ht, pow_one]
    · simp only [ht, ↓reduceIte, bhPopSize_of_rootLifetime_le_of_lt_top (not_lt.mp ht) (hfin t),
        Finset.prod_pow_eq_pow_sum]
  have hQ_ind : iIndepFun (fun (i : ℕ) (g : ℕ → List ℕ → ℕ × ℝ≥0) ↦ g i) Q :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hinner : ∀ p : ℕ × ℝ≥0,
      ∫ g, G (p, g) ∂Q = if t < p.2 then s else (bhPGF ν μ (t - p.2) s) ^ p.1 := fun p ↦ by
    dsimp [G]
    by_cases hp : t < p.2
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      let Y : Finset.range p.1 → (ℕ → List ℕ → ℕ × ℝ≥0) → ℝ :=
        fun i g ↦ s ^ bhPopSize (g i.val) (t - p.2)
      have hY_ind : iIndepFun Y Q := by
        have hsub : iIndepFun (fun i : Finset.range p.1 ↦ fun g ↦ g i.val) Q :=
          hQ_ind.precomp Subtype.val_injective
        exact hsub.comp (fun (_ : Finset.range p.1) ω ↦ s ^ bhPopSize ω (t - p.2))
          fun _ ↦ measurable_const.pow (measurable_bhPopSize (t - p.2))
      have hY_meas : ∀ i : Finset.range p.1, AEStronglyMeasurable (Y i) Q :=
        fun i ↦ (measurable_const.pow
          ((measurable_bhPopSize (t - p.2)).comp (measurable_pi_apply i.val))).aestronglyMeasurable
      have hprod_eq : (fun g ↦ ∏ i ∈ Finset.range p.1, s ^ bhPopSize (g i) (t - p.2)) =
          fun g ↦ ∏ i : Finset.range p.1, Y i g := by
        funext g
        exact (Finset.prod_coe_sort (Finset.range p.1)
          fun i ↦ s ^ bhPopSize (g i) (t - p.2)).symm
      have hY_int : ∀ i : Finset.range p.1, ∫ g, Y i g ∂Q = bhPGF ν μ (t - p.2) s := fun i ↦ by
        have hm1 : AEMeasurable (fun g : ℕ → List ℕ → ℕ × ℝ≥0 ↦ g i.val) Q :=
          (measurable_pi_apply i.val).aemeasurable
        have hm2 : AEStronglyMeasurable (fun ω : List ℕ → ℕ × ℝ≥0 ↦ s ^ bhPopSize ω (t - p.2))
            (Q.map fun g : ℕ → List ℕ → ℕ × ℝ≥0 ↦ g i.val) :=
          (measurable_const.pow (measurable_bhPopSize (t - p.2))).aestronglyMeasurable
        exact (integral_map hm1 hm2).symm.trans (by
          rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) i.val).map_eq,
            bhPGF_def, pgf_def])
      rw [hprod_eq, hY_ind.integral_fun_prod_eq_prod_integral hY_meas]
      simp_rw [hY_int, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_range]
  have hf_eq : bhPGF ν μ t s =
      ∫ p : ℕ × ℝ≥0, (if t < p.2 then s else (bhPGF ν μ (t - p.2) s) ^ p.1) ∂(ν.prod μ) := by
    rw [bhPGF_def, pgf_def, integral_congr_ae hcomp_ae,
      ← integral_map measurable_bhRootTuple.aemeasurable hG_meas.aestronglyMeasurable,
      bhTreeMeasure_map_root_shift, integral_prod _ hG_int]
    exact integral_congr_ae (ae_of_all _ hinner)
  have hfn_bound : ∀ p : ℕ × ℝ≥0,
      ‖if t < p.2 then s else (bhPGF ν μ (t - p.2) s) ^ p.1‖ ≤ (1 : ℝ) := fun p ↦ by
    split_ifs
    · simpa [Real.norm_eq_abs] using hs
    · rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_bhPGF_le_one ν μ (t - p.2) hs)
  have hfn_meas : Measurable
      (fun p : ℕ × ℝ≥0 ↦ if t < p.2 then s else (bhPGF ν μ (t - p.2) s) ^ p.1) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const
      (((measurable_bhPGF ν μ s).comp (measurable_const.sub measurable_snd)).pow measurable_fst)
  have hfn_int : Integrable
      (fun p : ℕ × ℝ≥0 ↦ if t < p.2 then s else (bhPGF ν μ (t - p.2) s) ^ p.1) (ν.prod μ) :=
    (integrable_const (1 : ℝ)).mono' hfn_meas.aestronglyMeasurable (ae_of_all _ hfn_bound)
  rw [hf_eq, integral_prod_symm _ hfn_int]
  have hsplit : (∫ τ : ℝ≥0, ∫ k : ℕ, (if t < τ then s else (bhPGF ν μ (t - τ) s) ^ k) ∂ν ∂μ) =
      (∫ τ in Iic t, ∫ k : ℕ, (if t < τ then s else (bhPGF ν μ (t - τ) s) ^ k) ∂ν ∂μ) +
        ∫ τ in (Iic t)ᶜ, ∫ k : ℕ, (if t < τ then s else (bhPGF ν μ (t - τ) s) ^ k) ∂ν ∂μ := by
    refine (integral_add_compl measurableSet_Iic ?_).symm
    exact hfn_int.integral_prod_right
  rw [hsplit, compl_Iic]
  have hleft : (∫ τ in Iic t, ∫ k : ℕ, (if t < τ then s else (bhPGF ν μ (t - τ) s) ^ k) ∂ν ∂μ) =
      ∫ τ in Iic t, TauCeti.Probability.pgf id ν (bhPGF ν μ (t - τ) s) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Iic fun τ hτ ↦ ?_
    simp [not_lt.mpr (Set.mem_Iic.mp hτ), pgf_def]
  have hright : (∫ τ in Ioi t, ∫ k : ℕ, (if t < τ then s else (bhPGF ν μ (t - τ) s) ^ k) ∂ν ∂μ) =
      s * μ.real (Ioi t) := by
    have hcon : Set.EqOn
        (fun τ : ℝ≥0 ↦ ∫ k : ℕ, (if t < τ then s else (bhPGF ν μ (t - τ) s) ^ k) ∂ν)
        (fun _ ↦ s) (Ioi t) := fun τ hτ ↦ by
      simp [Set.mem_Ioi.mp hτ]
    rw [setIntegral_congr_fun measurableSet_Ioi hcon, setIntegral_const, smul_eq_mul, mul_comm]
  rw [hleft, hright, add_comm]

/-- When `μ {0} = 0` and `[HasFiniteOffspringMean ν]`, `bhPGF ν μ 0 s = s` for all
`|s| ≤ 1`. -/
theorem bhPGF_zero_of_null_zero (ν : Measure ℕ) (μ : Measure ℝ≥0) [HasFiniteOffspringMean ν]
    [IsProbabilityMeasure μ] (hμ0 : μ {0} = 0) {s : ℝ} (hs : |s| ≤ 1) :
    bhPGF ν μ 0 s = s := by
  have h0 : offspringMean ν * μ.real {0} < 1 := by simp [Measure.real, hμ0]
  rw [bhPGF_eq_renewal ν μ h0 0 hs]
  have heq : ({0} : Set ℝ≥0)ᶜ = Ioi 0 := by ext x; simp [pos_iff_ne_zero]
  have hIoi : μ.real (Ioi (0 : ℝ≥0)) = 1 := by
    rw [← heq, probReal_compl_eq_one_sub (measurableSet_singleton 0), Measure.real, hμ0,
      ENNReal.toReal_zero, sub_zero]
  have hIic : μ (Iic (0 : ℝ≥0)) = 0 := by
    rw [show Iic (0 : ℝ≥0) = {0} by ext x; simp, hμ0]
  rw [hIoi, mul_one, setIntegral_measure_zero _ hIic, add_zero]

/-- Exponentially weighted `sSup` contraction uniqueness: under `offspringMean ν * μ.real {0} < 1`,
any locally bounded measurable `d : ℝ≥0 → ℝ` satisfying `|d t| ≤ m(ν) * ∫_{Iic t} |d (t - x)| dμ`
vanishes everywhere. -/
theorem eq_zero_of_abs_le_offspringMean_integral (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1)
    {d : ℝ≥0 → ℝ} (hd_meas : Measurable d) (hd_bdd : ∀ T, ∃ C, ∀ t ≤ T, |d t| ≤ C)
    (hle : ∀ t, |d t| ≤ offspringMean ν * ∫ x in Iic t, |d (t - x)| ∂μ) (t : ℝ≥0) : d t = 0 := by
  obtain ⟨θ, hθ, hr⟩ := exists_exp_decay_lt_one μ h0
  let r := offspringMean ν * ∫ x : ℝ≥0, Real.exp (-θ * (x : ℝ)) ∂μ
  let w : ℝ≥0 → ℝ := fun u ↦ Real.exp (-θ * (u : ℝ)) * |d u|
  let M := sSup (w '' Iic t)
  obtain ⟨C, hC⟩ := hd_bdd t
  have hbdd : BddAbove (w '' Iic t) := ⟨C, by
    rintro _ ⟨u, hu, rfl⟩
    refine (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans (hC u hu)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) u.coe_nonneg⟩
  have hM_nonneg : 0 ≤ M := by
    have hw0 : 0 ≤ w 0 := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    exact hw0.trans (le_csSup hbdd ⟨0, by simp, rfl⟩)
  have hM_le : M ≤ r * M := by
    refine csSup_le (Set.Nonempty.image w ⟨(0 : ℝ≥0), by simp⟩) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hw_int : IntegrableOn (fun x : ℝ≥0 ↦ |d (u - x)|) (Iic u) μ :=
      integrableOn_Iic_sub (continuous_abs.measurable.comp hd_meas) (fun s hs ↦ by
        change |(|d s|)| ≤ C
        rw [abs_abs]
        exact hC s (hs.trans hu)) (measure_ne_top μ (Iic u))
    have hm_exp : Measurable (fun x : ℝ≥0 ↦ Real.exp (-θ * (x : ℝ)) * M) := by fun_prop
    have hM_int : IntegrableOn (fun x : ℝ≥0 ↦ Real.exp (-θ * (x : ℝ)) * M) (Iic u) μ :=
      Measure.integrableOn_of_bounded (measure_ne_top μ (Iic u)) hm_exp.aestronglyMeasurable
        (M := M) (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hM_nonneg)]
          exact mul_le_of_le_one_left hM_nonneg (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) x.coe_nonneg)))
    have hmono : ∫ x in Iic u, Real.exp (-θ * (u : ℝ)) * |d (u - x)| ∂μ ≤
        ∫ x in Iic u, Real.exp (-θ * (x : ℝ)) * M ∂μ := by
      refine setIntegral_mono_on (hw_int.const_mul _) hM_int measurableSet_Iic fun x hx ↦ ?_
      have hx_le_t : u - x ≤ t := tsub_le_self.trans hu
      have hw_ux : w (u - x) ≤ M := le_csSup hbdd ⟨u - x, hx_le_t, rfl⟩
      have hexp_eq : Real.exp (-θ * (u : ℝ)) =
          Real.exp (-θ * (x : ℝ)) * Real.exp (-θ * ((u - x : ℝ≥0) : ℝ)) := by
        rw [← Real.exp_add, NNReal.coe_sub (Set.mem_Iic.mp hx)]
        congr 1; ring
      calc Real.exp (-θ * (u : ℝ)) * |d (u - x)|
          = Real.exp (-θ * (x : ℝ)) * (Real.exp (-θ * ((u - x : ℝ≥0) : ℝ)) * |d (u - x)|) := by
            rw [hexp_eq, mul_assoc]
        _ ≤ Real.exp (-θ * (x : ℝ)) * M := by gcongr
    calc w u = Real.exp (-θ * (u : ℝ)) * |d u| := rfl
      _ ≤ Real.exp (-θ * (u : ℝ)) * (offspringMean ν * ∫ x in Iic u, |d (u - x)| ∂μ) :=
          mul_le_mul_of_nonneg_left (hle u) (Real.exp_pos _).le
      _ = offspringMean ν * ∫ x in Iic u, Real.exp (-θ * (u : ℝ)) * |d (u - x)| ∂μ := by
          rw [integral_const_mul]; ring
      _ ≤ offspringMean ν * ∫ x in Iic u, Real.exp (-θ * (x : ℝ)) * M ∂μ :=
          mul_le_mul_of_nonneg_left hmono (offspringMean_nonneg ν)
      _ ≤ offspringMean ν * ∫ x : ℝ≥0, Real.exp (-θ * (x : ℝ)) * M ∂μ := by
          refine mul_le_mul_of_nonneg_left ?_ (offspringMean_nonneg ν)
          refine setIntegral_le_integral ?_ (ae_of_all _ fun x ↦
            mul_nonneg (Real.exp_pos _).le hM_nonneg)
          refine (integrable_const M).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hM_nonneg)]
          exact mul_le_of_le_one_left hM_nonneg (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) x.coe_nonneg))
      _ = r * M := by rw [integral_mul_const]; ring
  have hM0 : M = 0 := by
    have h1r : (0 : ℝ) < 1 - r := sub_pos.mpr hr
    have hle0 : M ≤ 0 := by nlinarith
    exact le_antisymm hle0 hM_nonneg
  have hwt0 : w t ≤ 0 := by
    have hwtM : w t ≤ M := le_csSup hbdd ⟨t, le_rfl, rfl⟩
    rwa [hM0] at hwtM
  have hdt0 : |d t| ≤ 0 :=
    (mul_nonpos_iff.mp hwt0).elim (fun h ↦ h.2)
      fun ⟨h, _⟩ ↦ absurd h (Real.exp_pos (-θ * (t : ℝ))).not_ge
  exact abs_nonpos_iff.mp hdt0

/-- Uniqueness of locally bounded measurable solutions to the Bellman–Harris mean renewal
equation under `offspringMean ν * μ.real {0} < 1`. -/
theorem eq_bhMean_of_renewalEq (ν : Measure ℕ) (μ : Measure ℝ≥0) [HasFiniteOffspringMean ν]
    [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1) {f : ℝ≥0 → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ T, ∃ C, ∀ t ≤ T, |f t| ≤ C)
    (hfeq : ∀ t, f t = μ.real (Ioi t) + offspringMean ν * renewalConv f μ t) (t : ℝ≥0) :
    f t = bhMean ν μ t := by
  refine sub_eq_zero.mp (eq_zero_of_abs_le_offspringMean_integral ν μ h0
    (hf_meas.sub (measurable_bhMean ν μ h0)) (fun T ↦ ?_) (fun u ↦ ?_) t)
  · obtain ⟨C₁, hC₁⟩ := hf_bdd T
    obtain ⟨C₂, hC₂⟩ := exists_bound_bhMean ν μ h0 T
    exact ⟨C₁ + C₂, fun u hu ↦ (abs_sub _ _).trans (add_le_add (hC₁ u hu) (hC₂ u hu))⟩
  · obtain ⟨C₁, hC₁⟩ := hf_bdd u
    obtain ⟨C₂, hC₂⟩ := exists_bound_bhMean ν μ h0 u
    have hi1 : IntegrableOn (fun x ↦ f (u - x)) (Iic u) μ :=
      integrableOn_Iic_sub hf_meas hC₁ (measure_ne_top μ (Iic u))
    have hi2 : IntegrableOn (fun x ↦ bhMean ν μ (u - x)) (Iic u) μ :=
      integrableOn_Iic_sub (measurable_bhMean ν μ h0) hC₂ (measure_ne_top μ (Iic u))
    rw [Pi.sub_apply, hfeq u, bhMean_eq_renewalConv_add ν μ h0 u, show μ.real (Ioi u) +
        offspringMean ν * renewalConv f μ u -
        (μ.real (Ioi u) + offspringMean ν * renewalConv (bhMean ν μ) μ u) =
        offspringMean ν * renewalConv (f - bhMean ν μ) μ u by
      rw [renewalConv_sub hi1 hi2]; ring]
    rw [abs_mul, abs_of_nonneg (offspringMean_nonneg ν), renewalConv_def]
    refine mul_le_mul_of_nonneg_left ?_ (offspringMean_nonneg ν)
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun x ↦ (f - bhMean ν μ) (u - x))

private lemma measurable_pgf_comp {α : Type*} [MeasurableSpace α] (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {h : α → ℝ} (hh_meas : Measurable h) (hh_le : ∀ x, |h x| ≤ 1) :
    Measurable fun x ↦ TauCeti.Probability.pgf id ν (h x) :=
  (continuousOn_pgf ν).domRestrict.measurable.comp
    (hh_meas.codRestrict fun x ↦ abs_le.mp (hh_le x))

private lemma integrableOn_pgf_comp_Iic (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {h : ℝ≥0 → ℝ} (hh_meas : Measurable h)
    (hh_le : ∀ t, |h t| ≤ 1) (u : ℝ≥0) :
    IntegrableOn (fun x ↦ TauCeti.Probability.pgf id ν (h (u - x))) (Iic u) μ :=
  Measure.integrableOn_of_bounded (measure_ne_top μ (Iic u))
    (measurable_pgf_comp ν (hh_meas.comp (measurable_const.sub measurable_id))
      (fun x ↦ hh_le (u - x))).aestronglyMeasurable
    (M := 1) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_pgf_le_one ν (hh_le (u - x)))

/-- Uniqueness of measurable `[-1, 1]`-valued solutions to the Bellman–Harris PGF renewal
equation under `offspringMean ν * μ.real {0} < 1`. -/
theorem eq_bhPGF_of_renewalEq (ν : Measure ℕ) (μ : Measure ℝ≥0) [HasFiniteOffspringMean ν]
    [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1) {s : ℝ} (hs : |s| ≤ 1)
    {g : ℝ≥0 → ℝ} (hg_meas : Measurable g) (hg_le : ∀ t, |g t| ≤ 1)
    (hgeq : ∀ t,
      g t = s * μ.real (Ioi t) + ∫ x in Iic t, TauCeti.Probability.pgf id ν (g (t - x)) ∂μ)
    (t : ℝ≥0) : g t = bhPGF ν μ t s := by
  refine sub_eq_zero.mp (eq_zero_of_abs_le_offspringMean_integral ν μ h0
    (hg_meas.sub (measurable_bhPGF ν μ s)) (fun _ ↦ ⟨2, fun u _ ↦ (abs_sub _ _).trans (by
      linarith [hg_le u, abs_bhPGF_le_one ν μ u hs])⟩) (fun u ↦ ?_) t)
  rw [Pi.sub_apply, hgeq u, bhPGF_eq_renewal ν μ h0 u hs, add_sub_add_left_eq_sub]
  have hint1 := integrableOn_pgf_comp_Iic ν μ hg_meas hg_le u
  have hint2 := integrableOn_pgf_comp_Iic ν μ (measurable_bhPGF ν μ s)
    (fun v ↦ abs_bhPGF_le_one ν μ v hs) u
  rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
  have hint_diff : IntegrableOn (fun x ↦ offspringMean ν * |g (u - x) - bhPGF ν μ (u - x) s|)
      (Iic u) μ :=
    Measure.integrableOn_of_bounded (measure_ne_top μ (Iic u))
      (measurable_const.mul (continuous_abs.measurable.comp
        ((hg_meas.sub (measurable_bhPGF ν μ s)).comp
          (measurable_const.sub measurable_id)))).aestronglyMeasurable
      (M := offspringMean ν * 2) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (offspringMean_nonneg ν) (abs_nonneg _))]
        refine mul_le_mul_of_nonneg_left ?_ (offspringMean_nonneg ν)
        exact (abs_sub _ _).trans (by linarith [hg_le (u - x), abs_bhPGF_le_one ν μ (u - x) hs]))
  calc ‖∫ x in Iic u, (TauCeti.Probability.pgf id ν (g (u - x)) -
          TauCeti.Probability.pgf id ν (bhPGF ν μ (u - x) s)) ∂μ‖
      ≤ ∫ x in Iic u, ‖TauCeti.Probability.pgf id ν (g (u - x)) -
          TauCeti.Probability.pgf id ν (bhPGF ν μ (u - x) s)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Iic u, offspringMean ν * |g (u - x) - bhPGF ν μ (u - x) s| ∂μ := by
        refine setIntegral_mono_on (hint1.sub hint2).norm hint_diff measurableSet_Iic fun x _ ↦ ?_
        rw [Real.norm_eq_abs]
        exact abs_pgf_sub_pgf_le ν (hg_le (u - x)) (abs_bhPGF_le_one ν μ (u - x) hs)
    _ = offspringMean ν * ∫ x in Iic u, |g (u - x) - bhPGF ν μ (u - x) s| ∂μ :=
        integral_const_mul _ _

private lemma bhAliveAtSet_incomparable {ω : List ℕ → ℕ × ℝ≥0} {s : ℝ≥0} {u v : List ℕ}
    (hu : u ∈ bhAliveAtSet ω s) (hv : v ∈ bhAliveAtSet ω s) (hpref : u <+: v) : u = v := by
  by_contra hne
  rcases hpref with ⟨w, rfl⟩
  cases w with
  | nil => simp at hne
  | cons i r =>
    have hdeath : bhDeathTime ω u ≤ bhBirthTime ω (u ++ i :: r) := by
      rw [bhDeathTime_def, bhBirthTime_append, bhBirthTime_cons, bhShift_apply, List.append_nil,
        ← add_assoc]
      exact le_self_add
    exact (hv.2.1.trans_lt hu.2.2).not_ge hdeath

/-- When every node in `ω` has at least one child and the born-by-`t` set is finite,
`bhPopSize ω s ≤ bhPopSize ω t` for all `s ≤ t`. -/
theorem bhPopSize_mono_of_one_le_offspring {ω : List ℕ → ℕ × ℝ≥0}
    (hpos : ∀ u : List ℕ, 1 ≤ (ω u).1) {s t : ℝ≥0} (hst : s ≤ t)
    (hfin : bhBornCount ω t < ⊤) : bhPopSize ω s ≤ bhPopSize ω t := by
  have hfin_s : bhPopCount ω s < ⊤ :=
    (bhPopCount_le_bhBornCount ω s).trans_lt ((bhBornCount_mono ω hst).trans_lt hfin)
  have hfin_t : bhPopCount ω t < ⊤ := (bhPopCount_le_bhBornCount ω t).trans_lt hfin
  rw [← card_bhAliveFinset_eq_bhPopSize hfin_s, ← card_bhAliveFinset_eq_bhPopSize hfin_t]
  have hborn_fin : (bhBornBySet ω t).Finite := (bhBornCount_lt_top_iff_finite ω t).mp hfin
  have hex_alive : ∀ u ∈ bhAliveFinset ω s, ∃ v ∈ bhAliveFinset ω t, u <+: v := by
    intro u hu
    rw [mem_bhAliveFinset hfin_s] at hu
    let F : Finset (List ℕ) := hborn_fin.toFinset.filter (u <+: ·)
    have hFu : u ∈ F := Finset.mem_filter.mpr
      ⟨hborn_fin.mem_toFinset.mpr (bhBornBySet_mono hst (bhAliveAtSet_subset_bhBornBySet ω s hu)),
        List.prefix_rfl⟩
    obtain ⟨v, hvF, hv_max⟩ := F.exists_max_image List.length ⟨u, hFu⟩
    have hv_born : v ∈ bhBornBySet ω t :=
      hborn_fin.mem_toFinset.mp (Finset.mem_filter.mp hvF).1
    have huv : u <+: v := (Finset.mem_filter.mp hvF).2
    have hv_death : t < bhDeathTime ω v := by
      by_contra hle
      have hchild_mem : v ++ [0] ∈ F := by
        refine Finset.mem_filter.mpr
          ⟨hborn_fin.mem_toFinset.mpr ?_, huv.trans (List.prefix_append v [0])⟩
        refine ⟨?_, ?_⟩
        · rw [ulamHarrisAlive_snoc, hv_born.1, Bool.true_and, decide_eq_true_eq]
          exact hpos v
        · rw [bhBirthTime_snoc, ← bhDeathTime_def]
          exact not_lt.mp hle
      have hlt_len : v.length < (v ++ [0]).length := by simp
      exact hlt_len.not_ge (hv_max _ hchild_mem)
    exact ⟨v, (mem_bhAliveFinset hfin_t).mpr ⟨hv_born.1, hv_born.2, hv_death⟩, huv⟩
  choose f hf_mem hf_pref using hex_alive
  refine Finset.card_le_card_of_injOn (fun u ↦ if hu : u ∈ bhAliveFinset ω s then f u hu else [])
    (fun u hu ↦ by
      simp only [Finset.mem_coe] at hu ⊢; simp only [hu, ↓reduceDIte]; exact hf_mem u hu)
    ?_
  intro u₁ hu₁ u₂ hu₂ heq
  simp only [Finset.mem_coe] at hu₁ hu₂
  simp only [hu₁, hu₂, ↓reduceDIte] at heq
  have hp1 : u₁ <+: f u₁ hu₁ := hf_pref u₁ hu₁
  have hp2 : u₂ <+: f u₁ hu₁ := heq ▸ hf_pref u₂ hu₂
  rcases List.prefix_or_prefix_of_prefix hp1 hp2 with h12 | h21
  · exact bhAliveAtSet_incomparable ((mem_bhAliveFinset hfin_s).mp hu₁)
      ((mem_bhAliveFinset hfin_s).mp hu₂) h12
  · exact (bhAliveAtSet_incomparable ((mem_bhAliveFinset hfin_s).mp hu₂)
      ((mem_bhAliveFinset hfin_s).mp hu₁) h21).symm

/-- Without deaths (`ν {0} = 0`) and under nonexplosion, almost every sample path of
`t ↦ bhPopSize ω t` is monotone nondecreasing on `ℝ≥0`. -/
theorem ae_forall_bhPopSize_mono_of_null_zero (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [HasFiniteOffspringMean ν] [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1)
    (hν0 : ν {0} = 0) :
    ∀ᵐ ω ∂bhTreeMeasure ν μ, Monotone (bhPopSize ω) := by
  have hpos_all : ∀ u : List ℕ, ∀ᵐ ω ∂bhTreeMeasure ν μ, 1 ≤ (ω u).1 := fun u ↦ by
    rw [ae_iff]
    have hpre : {ω : List ℕ → ℕ × ℝ≥0 | ¬ 1 ≤ (ω u).1} =
        (fun ω : List ℕ → ℕ × ℝ≥0 ↦ ω u) ⁻¹' (Prod.fst ⁻¹' {0}) := by
      ext ω; simp
    rw [hpre, ← Measure.map_apply (measurable_pi_apply u)
        (measurable_fst (measurableSet_singleton 0)),
      bhTreeMeasure_map_eval ν μ u,
      ← Measure.map_apply measurable_fst (measurableSet_singleton 0), Measure.map_fst_prod]
    simp [hν0]
  filter_upwards [ae_forall_bhBornCount_lt_top ν μ h0, ae_all_iff.mpr hpos_all] with ω hb hpos
  exact fun _ _ hst ↦ bhPopSize_mono_of_one_le_offspring hpos hst (hb _)

/-- Without deaths (`ν {0} = 0`) and under nonexplosion, `t ↦ bhPGF ν μ t s` is antitone
(monotone nonincreasing) on `ℝ≥0` for every `s ∈ [0, 1]`. -/
theorem antitone_bhPGF_of_null_zero (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [HasFiniteOffspringMean ν] [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1)
    (hν0 : ν {0} = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Antitone (fun t : ℝ≥0 ↦ bhPGF ν μ t s) := by
  intro t₁ t₂ ht
  dsimp only
  rw [bhPGF_def, bhPGF_def, pgf_def, pgf_def]
  have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  refine integral_mono_ae
    (integrable_pow_of_abs_le_one (measurable_bhPopSize t₂).aemeasurable habs)
    (integrable_pow_of_abs_le_one (measurable_bhPopSize t₁).aemeasurable habs) ?_
  filter_upwards [ae_forall_bhPopSize_mono_of_null_zero ν μ h0 hν0] with ω hmono
  exact pow_le_pow_of_le_one hs.1 hs.2 (hmono ht)

end RenewalAndUniqueness

/-! ### 3. Analyticity, derivative series, and `[0, 1]` density integration -/

section AnalyticAndDerivative

/-- `bhPGF ν μ t` is continuous on `[-1, 1]`. -/
theorem continuousOn_bhPGF_Icc (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (t : ℝ≥0) : ContinuousOn (bhPGF ν μ t) (Icc (-1 : ℝ) 1) := by
  have heq : bhPGF ν μ t = TauCeti.Probability.pgf id
      ((bhTreeMeasure ν μ).map (fun ω ↦ bhPopSize ω t)) :=
    funext fun s ↦ (pgf_map (measurable_bhPopSize t).aemeasurable s).symm
  rw [heq]
  exact continuousOn_pgf _

/-- `bhPGF ν μ t` is real-analytic on `(-1, 1)`. -/
theorem analyticOnNhd_bhPGF (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (t : ℝ≥0) : AnalyticOnNhd ℝ (bhPGF ν μ t) (Ioo (-1 : ℝ) 1) := by
  have heq : bhPGF ν μ t = TauCeti.Probability.pgf id
      ((bhTreeMeasure ν μ).map (fun ω ↦ bhPopSize ω t)) :=
    funext fun s ↦ (pgf_map (measurable_bhPopSize t).aemeasurable s).symm
  rw [heq]
  exact analyticOnNhd_pgf _

/-- Termwise derivative series for `bhPGF ν μ t` at every `s ∈ (-1, 1)`:
`HasSum (fun n ↦ (n + 1 : ℝ) * P(N_t = n + 1) * s ^ n) (deriv (bhPGF ν μ t) s)`. -/
theorem hasSum_deriv_bhPGF (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (t : ℝ≥0) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
        (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n + 1} * s ^ n)
      (deriv (bhPGF ν μ t) s) := by
  let P_T := (bhTreeMeasure ν μ).map (fun ω ↦ bhPopSize ω t)
  have heq : bhPGF ν μ t = TauCeti.Probability.pgf id P_T :=
    funext fun x ↦ (pgf_map (measurable_bhPopSize t).aemeasurable x).symm
  have hs_ball : ‖s‖ₑ < (1 : ℝ≥0∞) := by
    rw [← ofReal_norm, ENNReal.ofReal_lt_one, Real.norm_eq_abs, abs_lt]
    exact hs
  have hiter :=
    (hasFPowerSeriesOnBall_pgf P_T).iteratedDeriv_eq_tsum_descFactorial_mul_pow hs_ball 1
  rw [iteratedDeriv_one, ← heq] at hiter
  have hs_abs : |s| < 1 := abs_lt.mpr hs
  have hsum_maj : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * |s| ^ n) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := |s|)
      (by simpa [Real.norm_eq_abs] using hs_abs)
    have h2 := summable_geometric_of_lt_one (abs_nonneg s) hs_abs
    simpa only [pow_one, add_mul, one_mul, Nat.cast_add, Nat.cast_one] using h1.add h2
  have hmap_n : ∀ n : ℕ,
      P_T.real {n + 1} = (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n + 1} := fun n ↦ by
    rw [map_measureReal_apply (measurable_bhPopSize t) (measurableSet_singleton (n + 1))]; rfl
  have hsummable_shift : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
      (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n + 1} * s ^ n) := by
    refine .of_norm_bounded hsum_maj fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (n + 1)),
      abs_of_nonneg measureReal_nonneg, abs_pow, ← hmap_n n]
    calc ((n + 1 : ℕ) : ℝ) * P_T.real {n + 1} * |s| ^ n
        ≤ ((n + 1 : ℕ) : ℝ) * 1 * |s| ^ n := by gcongr; exact measureReal_le_one
      _ = ((n + 1 : ℕ) : ℝ) * |s| ^ n := by ring
  have hsum_raw : Summable (fun k : ℕ ↦ (k.descFactorial 1 : ℝ) * P_T.real {k} * s ^ (k - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine hsummable_shift.congr fun n ↦ ?_
    simp [hmap_n n]
  rw [hiter, hsum_raw.tsum_eq_zero_add]
  have hzero : ((0 : ℕ).descFactorial 1 : ℝ) * P_T.real {0} * s ^ (0 - 1) = 0 := by simp
  rw [hzero, zero_add]
  have htsum_eq :
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) *
        (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n + 1} * s ^ n) =
      ∑' n : ℕ, ((n + 1).descFactorial 1 : ℝ) * P_T.real {n + 1} * s ^ (n + 1 - 1) :=
    tsum_congr fun n ↦ by simp [hmap_n n]
  rw [← htsum_eq]
  exact hsummable_shift.hasSum

/-- On `[0, 1)`, `deriv (bhPGF ν μ t) s ≥ 0`. -/
theorem deriv_bhPGF_nonneg (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (t : ℝ≥0) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    0 ≤ deriv (bhPGF ν μ t) s := by
  have hsum := hasSum_deriv_bhPGF ν μ t ⟨by linarith [hs.1], hs.2⟩
  rw [← hsum.tsum_eq]
  exact tsum_nonneg fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
    (pow_nonneg hs.1 n)

/-- Under the nonexplosion condition, `deriv (bhPGF ν μ t) s → bhMean ν μ t` as `s ↑ 1`. -/
theorem tendsto_deriv_bhPGF_nhdsLT_one (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [HasFiniteOffspringMean ν] [IsProbabilityMeasure μ] (h0 : offspringMean ν * μ.real {0} < 1)
    (t : ℝ≥0) :
    Tendsto (deriv (bhPGF ν μ t)) (𝓝[<] 1) (𝓝 (bhMean ν μ t)) := by
  let P_T := (bhTreeMeasure ν μ).map (fun ω ↦ bhPopSize ω t)
  have heq : bhPGF ν μ t = TauCeti.Probability.pgf id P_T :=
    funext fun x ↦ (pgf_map (measurable_bhPopSize t).aemeasurable x).symm
  have hm1 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 1) P_T := by
    rw [integrable_map_measure (by fun_prop) (measurable_bhPopSize t).aemeasurable]
    simpa only [Function.comp_def, pow_one] using integrable_bhPopSize ν μ h0 t
  have htend := tendsto_iteratedDeriv_pgf_nhdsLT_one_of_integrable_pow_natCast hm1
  have hint_eq : ∫ k : ℕ, (k.descFactorial 1 : ℝ) ∂P_T = bhMean ν μ t := by
    rw [integral_map (measurable_bhPopSize t).aemeasurable (by fun_prop), bhMean_def]
    simp
  rw [hint_eq] at htend
  simpa only [iteratedDeriv_one, ← heq] using htend

private lemma integral_Ioo_zero_one_const_mul_succ_pow (c : ℝ) (n : ℕ) :
    ∫ s in Ioo (0 : ℝ) 1, c * ((n + 1 : ℕ) : ℝ) * s ^ n = c := by
  simp_rw [mul_assoc c ((n + 1 : ℕ) : ℝ)]
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero n), sub_zero, one_pow, Nat.cast_succ]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn]

private lemma summable_bhPopSize_real_succ (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (t : ℝ≥0) :
    Summable (fun n : ℕ ↦ (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n + 1}) := by
  let P_T := (bhTreeMeasure ν μ).map (fun ω ↦ bhPopSize ω t)
  have hsumm : Summable (fun k : ℕ ↦ P_T.real {k}) := by
    simpa only [mul_one, norm_one] using
      summable_measureReal_mul_norm_of_integrable (integrable_const (μ := P_T) (1 : ℝ))
  refine (hsumm.comp_injective Nat.succ_injective).congr fun n ↦ ?_
  rw [Function.comp_apply,
    map_measureReal_apply (measurable_bhPopSize t) (measurableSet_singleton _)]
  rfl

/-- For any bounded Borel measurable `g` on `(0, 1)`, `s ↦ g s * deriv (bhPGF ν μ t) s` is
integrable on `(0, 1)` (requiring no finite-mean assumption). -/
theorem integrableOn_mul_deriv_bhPGF_Ioo (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (t : ℝ≥0) {g : ℝ → ℝ}
    (hg_meas : Measurable g) {C : ℝ} (hg_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, |g s| ≤ C) :
    IntegrableOn (fun s ↦ g s * deriv (bhPGF ν μ t) s) (Ioo (0 : ℝ) 1) := by
  have hnorm_meas : Measurable (deriv (bhPGF ν μ t)) := measurable_deriv (bhPGF ν μ t)
  have hd_int : IntegrableOn (deriv (bhPGF ν μ t)) (Ioo (0 : ℝ) 1) := by
    refine ⟨hnorm_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    let f : ℕ → ℝ → ℝ≥0∞ := fun n s ↦
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n + 1} *
        s ^ n)
    have hf_meas : ∀ n, Measurable (f n) := fun n ↦
      (measurable_const.mul (measurable_id.pow_const n)).ennreal_ofReal
    have hlint : ∫⁻ s in Ioo (0 : ℝ) 1, ‖deriv (bhPGF ν μ t) s‖ₑ =
        ∑' n : ℕ, ∫⁻ s in Ioo (0 : ℝ) 1, f n s := by
      calc ∫⁻ s in Ioo (0 : ℝ) 1, ‖deriv (bhPGF ν μ t) s‖ₑ
          = ∫⁻ s in Ioo (0 : ℝ) 1, ∑' n : ℕ, f n s := by
            refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
            have hnn := deriv_bhPGF_nonneg ν μ t ⟨hs.1.le, hs.2⟩
            rw [Real.eNorm_of_nonneg hnn, ← (hasSum_deriv_bhPGF ν μ t
              ⟨by linarith [hs.1], hs.2⟩).tsum_eq]
            have hterm_nn : ∀ n, 0 ≤ ((n + 1 : ℕ) : ℝ) *
                (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n + 1} * s ^ n := fun n ↦
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) (pow_nonneg hs.1.le _)
            exact ENNReal.ofReal_tsum_of_nonneg hterm_nn
              (hasSum_deriv_bhPGF ν μ t ⟨by linarith [hs.1], hs.2⟩).summable
        _ = ∑' n : ℕ, ∫⁻ s in Ioo (0 : ℝ) 1, f n s :=
            lintegral_tsum fun n ↦ (hf_meas n).aemeasurable
    have hterm_eval : ∀ n : ℕ, (∫⁻ s in Ioo (0 : ℝ) 1, f n s) =
        ENNReal.ofReal ((bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n + 1}) := fun n ↦ by
      let p := (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n + 1}
      have hf_eq : f n = fun s ↦ ENNReal.ofReal (p * ((n + 1 : ℕ) : ℝ) * s ^ n) := by
        funext s; dsimp only [f, p]; congr 1; ring
      have hint_term : IntegrableOn (fun s : ℝ ↦ p * ((n + 1 : ℕ) : ℝ) * s ^ n) (Ioo 0 1) :=
        ((continuous_const.mul (continuous_pow n)).continuousOn.integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          fun s : ℝ ↦ p * ((n + 1 : ℕ) : ℝ) * s ^ n := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact mul_nonneg (mul_nonneg measureReal_nonneg (Nat.cast_nonneg _)) (pow_nonneg hs.1.le _)
      rw [hf_eq, ← ofReal_integral_eq_lintegral_ofReal hint_term hnn_ae,
        integral_Ioo_zero_one_const_mul_succ_pow p n]
    rw [hlint]
    simp_rw [hterm_eval]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg)
      (summable_bhPopSize_real_succ ν μ t)]
    exact ENNReal.ofReal_lt_top
  refine (hd_int.const_mul C).mono' ((hg_meas.mul hnorm_meas).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hnn := deriv_bhPGF_nonneg ν μ t ⟨hs.1.le, hs.2⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_right (hg_bdd s hs) hnn

/-- `deriv (bhPGF ν μ t)` is integrable on `(0, 1)`. -/
theorem integrableOn_deriv_bhPGF_Ioo (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (t : ℝ≥0) :
    IntegrableOn (deriv (bhPGF ν μ t)) (Ioo (0 : ℝ) 1) := by
  simpa only [one_mul] using integrableOn_mul_deriv_bhPGF_Ioo ν μ t (g := fun _ ↦ (1 : ℝ))
    measurable_const (C := 1) fun _ _ ↦ by norm_num

/-- Termwise integration against `deriv (bhPGF ν μ t)` on `(0, 1)` for bounded measurable `g`. -/
theorem integral_mul_deriv_bhPGF_Ioo_eq_tsum (ν : Measure ℕ) (μ : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (t : ℝ≥0) {g : ℝ → ℝ}
    (hg_meas : Measurable g) {C : ℝ} (hg_bdd : ∀ s ∈ Ioo (0 : ℝ) 1, |g s| ≤ C) :
    ∫ s in Ioo (0 : ℝ) 1, g s * deriv (bhPGF ν μ t) s =
      ∑' n : ℕ, (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n + 1} *
        ∫ s in Ioo (0 : ℝ) 1, ((n + 1 : ℕ) : ℝ) * g s * s ^ n := by
  let h : ℕ → ℝ → ℝ := fun n s ↦
    ((n + 1 : ℕ) : ℝ) * (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n + 1} * g s * s ^ n
  have h_sum_pt : ∀ s ∈ Ioo (0 : ℝ) 1, HasSum (fun n ↦ h n s) (g s * deriv (bhPGF ν μ t) s) :=
    fun s hs ↦ by
      have hs' := (hasSum_deriv_bhPGF ν μ t ⟨by linarith [hs.1], hs.2⟩).mul_left (g s)
      have heq_s : (fun n : ℕ ↦ g s * (((n + 1 : ℕ) : ℝ) *
          (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n + 1} * s ^ n)) = fun n ↦ h n s :=
        funext fun n ↦ by dsimp [h]; ring
      rwa [heq_s] at hs'
  have hC_nn : 0 ≤ C := (abs_nonneg (g (1 / 2))).trans (hg_bdd (1 / 2) (by norm_num))
  have hnorm_bound : ∀ (n : ℕ) {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
      ‖h n s‖ ≤ ((n + 1 : ℕ) : ℝ) *
        (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n + 1} * C * s ^ n := by
    intro n s hs
    have hnn_p : (0 : ℝ) ≤ (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n + 1} :=
      measureReal_nonneg
    simp only [h, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1)), abs_of_nonneg hnn_p,
      abs_pow, abs_of_nonneg hs.1.le]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hg_bdd s hs) (by positivity)) (pow_nonneg hs.1.le n)
  have hint_norm : Summable (fun n ↦ ∫ s in Ioo (0 : ℝ) 1, ‖h n s‖) := by
    have hnorm_le : ∀ n : ℕ, ∫ s in Ioo (0 : ℝ) 1, ‖h n s‖ ≤
        C * (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n + 1} := fun n ↦ by
      let p := (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n + 1}
      have hi1 : IntegrableOn (fun s ↦ ‖h n s‖) (Ioo 0 1) := by
        refine (IntegrableOn.mono_set (f := fun _ : ℝ ↦ ((n + 1 : ℕ) : ℝ) * p * C)
          (continuous_const.continuousOn.integrableOn_Icc) Ioo_subset_Icc_self).mono'
          ((continuous_norm.measurable.comp (((measurable_const.mul hg_meas).mul
            (measurable_id.pow_const n)))).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [norm_norm]
        exact (hnorm_bound n hs).trans
          (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            measureReal_nonneg) hC_nn) (pow_le_one₀ hs.1.le hs.2.le))
      have hi2 : IntegrableOn (fun s : ℝ ↦ C * p * ((n + 1 : ℕ) : ℝ) * s ^ n) (Ioo 0 1) :=
        ((continuous_const.mul (continuous_pow n)).continuousOn.integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      calc ∫ s in Ioo (0 : ℝ) 1, ‖h n s‖
          ≤ ∫ s in Ioo (0 : ℝ) 1, C * p * ((n + 1 : ℕ) : ℝ) * s ^ n := by
            refine setIntegral_mono_on hi1 hi2 measurableSet_Ioo fun s hs ↦ ?_
            exact (hnorm_bound n hs).trans_eq (by ring)
        _ = C * p := integral_Ioo_zero_one_const_mul_succ_pow (C * p) n
    exact ((summable_bhPopSize_real_succ ν μ t).mul_left C).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_le
  have hint_h : ∀ n : ℕ, IntegrableOn (h n) (Ioo (0 : ℝ) 1) := fun n ↦ by
    refine (IntegrableOn.mono_set (f := fun _ : ℝ ↦
        ((n + 1 : ℕ) : ℝ) * (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n + 1} * C)
      (continuous_const.continuousOn.integrableOn_Icc) Ioo_subset_Icc_self).mono'
      (((measurable_const.mul hg_meas).mul (measurable_id.pow_const n)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (hnorm_bound n hs).trans
      (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        measureReal_nonneg) hC_nn) (pow_le_one₀ hs.1.le hs.2.le))
  have htsum_eq :
      ∫ s in Ioo (0 : ℝ) 1, (∑' n : ℕ, h n s) = ∑' n : ℕ, ∫ s in Ioo (0 : ℝ) 1, h n s :=
    (integral_tsum_of_summable_integral_norm hint_h hint_norm).symm
  calc ∫ s in Ioo (0 : ℝ) 1, g s * deriv (bhPGF ν μ t) s
      = ∫ s in Ioo (0 : ℝ) 1, ∑' n : ℕ, h n s :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ (h_sum_pt s hs).tsum_eq.symm
    _ = ∑' n : ℕ, ∫ s in Ioo (0 : ℝ) 1, h n s := htsum_eq
    _ = ∑' n : ℕ, (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n + 1} *
          ∫ s in Ioo (0 : ℝ) 1, ((n + 1 : ℕ) : ℝ) * g s * s ^ n := by
        refine tsum_congr fun n ↦ ?_
        have hpull : (fun s : ℝ ↦ h n s) = fun s ↦
            (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n + 1} *
              (((n + 1 : ℕ) : ℝ) * g s * s ^ n) := by
          funext s; simp only [h]; ring
        rw [hpull, integral_const_mul]

/-- The Lebesgue integral of `deriv (bhPGF ν μ t)` over `(0, 1)` equals `1 - bhPGF ν μ t 0`
(with no finite-mean hypothesis). -/
theorem integral_deriv_bhPGF_Ioo (ν : Measure ℕ) (μ : Measure ℝ≥0) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (t : ℝ≥0) :
    ∫ s in Ioo (0 : ℝ) 1, deriv (bhPGF ν μ t) s = 1 - bhPGF ν μ t 0 := by
  have heq := integral_mul_deriv_bhPGF_Ioo_eq_tsum ν μ t (g := fun _ ↦ (1 : ℝ)) measurable_const
    (C := 1) fun _ _ ↦ by norm_num
  simp only [one_mul, mul_one] at heq
  rw [heq]
  have hterm : ∀ n : ℕ, (∫ s in Ioo (0 : ℝ) 1, ((n + 1 : ℕ) : ℝ) * s ^ n) = 1 := fun n ↦ by
    simpa only [one_mul] using integral_Ioo_zero_one_const_mul_succ_pow (1 : ℝ) n
  simp_rw [hterm, mul_one]
  let P_T := (bhTreeMeasure ν μ).map (fun ω ↦ bhPopSize ω t)
  have hsumm : Summable (fun k : ℕ ↦ P_T.real {k}) := by
    simpa only [mul_one, norm_one] using
      summable_measureReal_mul_norm_of_integrable (integrable_const (μ := P_T) (1 : ℝ))
  have htsum_one : ∑' k : ℕ, P_T.real {k} = 1 := by
    simpa only [one_pow, mul_one, pgf_one, probReal_univ] using
      (hasSum_pgf P_T (abs_le.mpr ⟨by norm_num, le_rfl⟩ : |(1 : ℝ)| ≤ 1)).tsum_eq
  have htsum_split := hsumm.tsum_eq_zero_add
  have hP0 : P_T.real {0} = bhPGF ν μ t 0 := by
    rw [map_measureReal_apply (measurable_bhPopSize t) (measurableSet_singleton 0), bhPGF_zero_arg]
    rfl
  have hmap_n : ∀ n : ℕ, (bhTreeMeasure ν μ).real {ω | bhPopSize ω t = n + 1} = P_T.real {n + 1} :=
    fun n ↦ by rw [map_measureReal_apply (measurable_bhPopSize t) (measurableSet_singleton _)]; rfl
  simp_rw [hmap_n]
  linarith [htsum_one, htsum_split, hP0]

end AnalyticAndDerivative

end ProbabilityTheory
