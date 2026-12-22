module

public import PaperLib.Probability.Diffusion.PropagationOfChaos.ExchangeableSample
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.Probability.FunctionalLimit.ConvergenceModes
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.UniformOn
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.Probability.PopulationSampling.Finite

/-!
# Classical Propagation of Chaos and Empirical Tightness

This module establishes Sznitman's classical propagation of chaos on Polish Borel spaces, together
with almost-everywhere extensionality of random probability measures, empirical tightness for
index-excluding exchangeable arrays, and the joint empirical measure and conditional joint law
constructions used in `PaperLib.Probability.Diffusion.PropagationOfChaos.Conditional`, built upon
`PaperLib.Probability.Diffusion.PropagationOfChaos.ExchangeableSample` and TauCeti's canonical
`TauCeti.Probability.empiricalMeasureOfFintype`.

## Main definitions

* `PaperLib.ProbabilityTheory.jointEmpiricalMeasure`: joint empirical probability measure
  `(card κ)⁻¹ ∑ⱼ δ_{(x, yⱼ)} = δ_x ⊗ ((card κ)⁻¹ ∑ⱼ δ_{yⱼ})`.
* `PaperLib.ProbabilityTheory.condJointLaw`: conditional joint law `x ↦ δ_x ⊗ η(x)` associated
  with a probability kernel `η : α → ProbabilityMeasure β`.

## Main results

* `PaperLib.ProbabilityTheory.ae_eq_probabilityMeasure_of_forall_integral_ae_eq`,
  `PaperLib.ProbabilityTheory.isTightMeasureSet_empiricalMeasure_of_excluding`:
  almost-everywhere extensionality of random probability measures from bounded continuous test
  integrals, and tightness of empirical-measure laws for index-excluding exchangeable arrays from
  tightness of a single non-excluded marginal.
* `PaperLib.ProbabilityTheory.jointEmpiricalMeasure_eq_diracProba_prod`,
  `PaperLib.ProbabilityTheory.condJointLaw_eq_map`,
  `PaperLib.ProbabilityTheory.measurable_condJointLaw`,
  `PaperLib.ProbabilityTheory.continuousAt_condJointLaw`:
  product factorization, pushforward characterization, measurability, and pointwise continuity of
  joint empirical measures and conditional joint laws.
* `PaperLib.ProbabilityTheory.abs_integral_boundedContinuousFunction_le_norm`,
  `PaperLib.ProbabilityTheory.tendsto_probabilityMeasure_of_isTightMeasureSet_of_ultrafilter`:
  uniform integral bound for bounded continuous functions and Prokhorov's ultrafilter convergence
  criterion on Hausdorff Borel spaces.
* `PaperLib.ProbabilityTheory.tendstoInDistribution_empiricalMeasure_of_pair`,
  `PaperLib.ProbabilityTheory.tendstoInMeasure_empiricalMeasure_of_pair`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_prefix_of_empiricalMeasure`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_empiricalMeasure_iff_forall_marginals`:
  Sznitman's classical propagation of chaos: pairwise (`k = 2`) sufficiency in distribution and in
  probability (Lévy–Prokhorov metric), empirical-to-`r`-marginal convergence, and full equivalence
  between empirical-measure convergence to a deterministic law `η` and `r`-marginal convergence to
  `η^{⊗ Fin r}` for all `r : ℕ`.

## References

* Patrick Billingsley, *Convergence of Probability Measures*, 2nd ed., John Wiley & Sons, 1999.
  DOI: `10.1002/9780470316962`.
* Alain-Sol Sznitman, *Topics in Propagation of Chaos*, in École d'Été de Probabilités de
  Saint-Flour XIX — 1989, Lecture Notes in Mathematics 1464, Springer, 1991, pp. 165–251.
  DOI: `10.1007/bfb0085169`.
* Nicolas Fournier and Arnaud Guillin, *On the rate of convergence in Wasserstein distance of the
  empirical measure*, Probability Theory and Related Fields 162 (2014), no. 3–4, 707–738.
  DOI: `10.1007/s00440-014-0583-7`.
* Olav Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021.
  DOI: `10.1007/978-3-030-61871-1`.
* Matteo Tanzi, *Mean-Field Coupled Systems and Self-Consistent Transfer Operators: A Review*,
  arXiv:2211.11245 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Topology BoundedContinuousFunction TopologicalSpace Set
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### 1. Probability-Measure Extensionality and Empirical Tightness -/

section ProbabilityMeasureHelpers

/-- Almost-everywhere equality of random probability measures on a second-countable Borel space
with outer approximation of closed sets follows from almost-everywhere equality of their integrals
against every bounded continuous real-valued function. -/
theorem ae_eq_probabilityMeasure_of_forall_integral_ae_eq
    {Ξ β : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ}
    [TopologicalSpace β] [SecondCountableTopology β] [HasOuterApproxClosed β]
    [MeasurableSpace β] [BorelSpace β]
    {ν₁ ν₂ : Ξ → ProbabilityMeasure β}
    (h : ∀ f : β →ᵇ ℝ, (fun ξ ↦ ∫ y, f y ∂(ν₁ ξ : Measure β)) =ᵐ[Q]
      fun ξ ↦ ∫ y, f y ∂(ν₂ ξ : Measure β)) :
    ν₁ =ᵐ[Q] ν₂ := by
  obtain ⟨B, hB_basis⟩ := TopologicalSpace.exists_seq_basis β
  let T : Finset ℕ → Set β := fun s ↦ ⋂ i ∈ s, B i
  have hT_open : ∀ s, IsOpen (T s) := fun s ↦
    isOpen_biInter_finset fun i _ ↦ hB_basis.isOpen (mem_range_self i)
  have hT_closed_compl : ∀ s, IsClosed (T s)ᶜ := fun s ↦ (hT_open s).isClosed_compl
  have h_nnreal (g : β →ᵇ ℝ≥0) :
      (fun ξ ↦ ∫⁻ y, (g y : ℝ≥0∞) ∂(ν₁ ξ : Measure β)) =ᵐ[Q]
        fun ξ ↦ ∫⁻ y, (g y : ℝ≥0∞) ∂(ν₂ ξ : Measure β) := by
    let gR : β →ᵇ ℝ :=
      ⟨⟨fun y ↦ (g y : ℝ), NNReal.continuous_coe.comp g.continuous⟩, g.map_bounded'⟩
    filter_upwards [h gR] with ξ hξ
    apply (ENNReal.toReal_eq_toReal_iff'
      (lintegral_lt_top_of_nnreal (ν₁ ξ : Measure β) g).ne
      (lintegral_lt_top_of_nnreal (ν₂ ξ : Measure β) g).ne).mp
    rw [toReal_lintegral_coe_eq_integral g (ν₁ ξ : Measure β),
      toReal_lintegral_coe_eq_integral g (ν₂ ξ : Measure β)]
    exact hξ
  have hall_appr : ∀ᵐ ξ ∂Q, ∀ (s : Finset ℕ) (k : ℕ),
      ∫⁻ y, ((hT_closed_compl s).apprSeq k y : ℝ≥0∞) ∂(ν₁ ξ : Measure β) =
        ∫⁻ y, ((hT_closed_compl s).apprSeq k y : ℝ≥0∞) ∂(ν₂ ξ : Measure β) := by
    rw [ae_all_iff]
    intro s
    rw [ae_all_iff]
    intro k
    exact h_nnreal ((hT_closed_compl s).apprSeq k)
  filter_upwards [hall_appr] with ξ hξ
  apply ProbabilityMeasure.toMeasure_injective
  have hT_compl_eq : ∀ s : Finset ℕ, (ν₁ ξ : Measure β) (T s)ᶜ = (ν₂ ξ : Measure β) (T s)ᶜ := by
    intro s
    have h1 := HasOuterApproxClosed.tendsto_lintegral_apprSeq (hT_closed_compl s) (ν₁ ξ : Measure β)
    have h2 := HasOuterApproxClosed.tendsto_lintegral_apprSeq (hT_closed_compl s) (ν₂ ξ : Measure β)
    simp_rw [hξ s] at h1
    exact tendsto_nhds_unique h1 h2
  have hT_eq : ∀ s : Finset ℕ, (ν₁ ξ : Measure β) (T s) = (ν₂ ξ : Measure β) (T s) := by
    intro s
    have hprob1 : (ν₁ ξ : Measure β) (T s) + (ν₁ ξ : Measure β) (T s)ᶜ = 1 := by
      rw [measure_add_measure_compl (hT_open s).measurableSet, measure_univ]
    have hprob2 : (ν₂ ξ : Measure β) (T s) + (ν₂ ξ : Measure β) (T s)ᶜ = 1 := by
      rw [measure_add_measure_compl (hT_open s).measurableSet, measure_univ]
    rw [hT_compl_eq s] at hprob1
    exact (ENNReal.add_left_inj (measure_ne_top _ _)).mp (hprob1.trans hprob2.symm)
  let C : Set (Set β) := range T
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ _
    refine ⟨s₁ ∪ s₂, ?_⟩
    ext y
    simp only [T, mem_iInter, Finset.mem_union, mem_inter_iff]
    exact ⟨fun hy ↦ ⟨fun i hi ↦ hy i (Or.inl hi), fun i hi ↦ hy i (Or.inr hi)⟩,
      fun ⟨hy₁, hy₂⟩ i hi ↦ hi.elim (hy₁ i) (hy₂ i)⟩
  have hC_gen : (inferInstance : MeasurableSpace β) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · rw [BorelSpace.measurable_eq (α := β),
        borel_eq_generateFrom_of_subbasis hB_basis.eq_generateFrom]
      refine MeasurableSpace.generateFrom_mono fun U hU ↦ ?_
      obtain ⟨i, rfl⟩ := hU
      refine ⟨{i}, ?_⟩
      ext y
      simp [T]
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨s, rfl⟩
      exact (hT_open s).measurableSet
  refine ext_of_generate_finite C hC_gen hC_pi ?_ (by simp)
  rintro _ ⟨s, rfl⟩
  exact hT_eq s

/-- Tightness of laws of empirical measures `empiricalMeasureOfFintype (Yn n · ω)` when `m n → ∞`,
`(Xn n, Yn n)` is exchangeable excluding a single index `i₀ n`, and a single non-excluded marginal
`Yn n (j₁ n)` has tight laws. -/
theorem isTightMeasureSet_empiricalMeasure_of_excluding
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {m : ℕ → ℕ} [∀ n, NeZero (m n)] (hm : Tendsto m atTop atTop)
    {α β : Type*} [MeasurableSpace α]
    [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    {Xn : (n : ℕ) → Ω n → α}
    {Yn : (n : ℕ) → Fin (m n) → Ω n → β}
    {i₀ j₁ : (n : ℕ) → Fin (m n)}
    (hX : ∀ n, AEMeasurable (Xn n) (μ n))
    (hY : ∀ n j, AEMeasurable (Yn n j) (μ n))
    (hexch : ∀ n, IsExchangeableExcluding (Xn n) (Yn n) (i₀ n) (μ n))
    (hne : ∀ᶠ n in atTop, j₁ n ≠ i₀ n)
    (hTightY : IsTightMeasureSet (range fun n ↦ (μ n).map (Yn n (j₁ n)))) :
    IsTightMeasureSet (range fun n ↦
      (μ n).map (fun ω ↦ TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Yn n j ω))) := by
  let L : (n : ℕ) → Ω n → ProbabilityMeasure β :=
    fun n ω ↦ TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Yn n j ω)
  have hL_ae : ∀ n, AEMeasurable (L n) (μ n) := fun n ↦
    TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp_aemeasurable
      (AEMeasurable.of_eval (hY n))
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨N₀, hN₀_ne⟩ := eventually_atTop.mp hne
  let r : ℝ := if ε = ∞ then 1 / 2 else min (ε.toReal / 2) (1 / 2)
  have hr_pos : 0 < r := by
    dsimp only [r]
    split_ifs with htop
    · norm_num
    · exact lt_min (half_pos (ENNReal.toReal_pos hε.ne' htop)) (by norm_num)
  have hr_le_ε : ENNReal.ofReal r ≤ ε := by
    dsimp only [r]
    split_ifs with htop
    · simp [htop]
    · calc
        ENNReal.ofReal (min (ε.toReal / 2) (1 / 2))
            ≤ ENNReal.ofReal (ε.toReal / 2) := ENNReal.ofReal_le_ofReal (min_le_left _ _)
        _ ≤ ENNReal.ofReal ε.toReal :=
            ENNReal.ofReal_le_ofReal (by linarith [ENNReal.toReal_nonneg (a := ε)])
        _ = ε := ENNReal.ofReal_toReal htop
  let u : ℕ → ℝ≥0 := fun k ↦ (1 / 2 : ℝ≥0) ^ (k + 1)
  have hu_pos : ∀ k, (0 : ℝ) < (u k : ℝ) := fun k ↦ by
    dsimp only [u]
    push_cast
    positivity
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    have h1 : (fun k : ℕ ↦ (u k : ℝ)) = fun k ↦ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := by
      funext k
      dsimp only [u]
      push_cast
      exact pow_succ (1 / 2 : ℝ) k
    rw [h1]
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using hpow.mul_const (1 / 2 : ℝ)
  have hδ_pos : ∀ k : ℕ, (0 : ℝ≥0∞) < ENNReal.ofReal ((u k : ℝ) * (r * (1 / 2 : ℝ) ^ (k + 2))) :=
    fun k ↦ ENNReal.ofReal_pos.mpr (mul_pos (hu_pos k) (mul_pos hr_pos (by positivity)))
  choose K₀ hK₀_comp hK₀_le using fun k : ℕ ↦
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTightY _ (hδ_pos k)
  choose M_k hM_k using fun k : ℕ ↦
    eventually_atTop.mp (hm.eventually (eventually_ge_atTop (Nat.ceil (2 / (u k : ℝ)) + 1)))
  let Ncut : ℕ → ℕ := fun k ↦ max (M_k k) N₀
  have hfin_tight (k : ℕ) :
      ∃ Kfin : Set β, IsCompact Kfin ∧
        ∀ n < Ncut k, ((μ n).map (L n)) {ν : ProbabilityMeasure β | (u k : ℝ) < (ν Kfinᶜ : ℝ)} ≤
          ENNReal.ofReal (r * (1 / 2 : ℝ) ^ (k + 2)) := by
    have hS_fin : Set.Finite (⋃ n ∈ Finset.range (Ncut k),
        range fun j : Fin (m n) ↦ (μ n).map (Yn n j)) :=
      (Finset.finite_toSet _).biUnion fun n _ ↦ Set.finite_range _
    have hS_tight : IsTightMeasureSet (⋃ n ∈ Finset.range (Ncut k),
        range fun j : Fin (m n) ↦ (μ n).map (Yn n j)) := by
      refine TauCeti.isTightMeasureSet_of_finite hS_fin fun ρ hρ ↦ ?_
      simp only [mem_iUnion, Finset.mem_range, mem_range] at hρ
      obtain ⟨n, _, j, rfl⟩ := hρ
      infer_instance
    obtain ⟨Kfin, hKfin_comp, hKfin_le⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hS_tight
        (ENNReal.ofReal ((u k : ℝ) * (r * (1 / 2 : ℝ) ^ (k + 2)))) (hδ_pos k)
    refine ⟨Kfin, hKfin_comp, fun n hn ↦ ?_⟩
    have hmeas_ev : MeasurableSet {ν : ProbabilityMeasure β | (u k : ℝ) < (ν Kfinᶜ : ℝ)} :=
      measurableSet_lt measurable_const
        (TauCeti.MeasureTheory.measurable_probabilityMeasure_apply_real
          hKfin_comp.isClosed.measurableSet.compl)
    rw [Measure.map_apply_of_aemeasurable (hL_ae n) hmeas_ev]
    let g : Ω n → ℝ≥0∞ := fun ω ↦ (L n ω : Measure β) Kfinᶜ
    have hg_meas : AEMeasurable g (μ n) :=
      (TauCeti.MeasureTheory.measurable_probabilityMeasure_toMeasure_apply
        hKfin_comp.isClosed.measurableSet.compl).comp_aemeasurable (hL_ae n)
    have hsub : {ω | (u k : ℝ) < (L n ω Kfinᶜ : ℝ)} ⊆ {ω | (u k : ℝ≥0∞) ≤ g ω} := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω ⊢
      have h1 : (u k : ℝ≥0) < L n ω Kfinᶜ := by exact_mod_cast hω
      exact le_of_lt (by simpa [g, ProbabilityMeasure.coeFn_def] using ENNReal.coe_lt_coe.mpr h1)
    calc
      (μ n) {ω | (u k : ℝ) < (L n ω Kfinᶜ : ℝ)}
          ≤ (μ n) {ω | (u k : ℝ≥0∞) ≤ g ω} := measure_mono hsub
      _ ≤ (∫⁻ ω, g ω ∂(μ n)) / (u k : ℝ≥0∞) :=
          meas_ge_le_lintegral_div hg_meas (by exact_mod_cast (hu_pos k).ne') ENNReal.coe_ne_top
      _ ≤ ENNReal.ofReal (r * (1 / 2 : ℝ) ^ (k + 2)) := by
          let f_ind : Fin (m n) → Ω n → ℝ≥0∞ :=
            fun j ω ↦ Kfinᶜ.indicator (1 : β → ℝ≥0∞) (Yn n j ω)
          have hf_ind_meas : ∀ j, AEMeasurable (f_ind j) (μ n) := fun j ↦
            (measurable_const.indicator hKfin_comp.isClosed.measurableSet.compl).comp_aemeasurable
              (hY n j)
          have hlint : ∫⁻ ω, g ω ∂(μ n) ≤
              ENNReal.ofReal ((u k : ℝ) * (r * (1 / 2 : ℝ) ^ (k + 2))) := by
            have hg_eq : g = fun ω ↦ ((m n : ℕ) : ℝ≥0∞)⁻¹ * ∑ j : Fin (m n), f_ind j ω := by
              funext ω
              simpa [g, L, f_ind] using TauCeti.Probability.empiricalMeasureOfFintype_apply
                (x := fun j ↦ Yn n j ω) hKfin_comp.isClosed.measurableSet.compl
            rw [hg_eq, lintegral_const_mul'' _
                (Finset.aemeasurable_fun_sum _ fun j _ ↦ hf_ind_meas j),
              lintegral_finsetSum' _ fun j _ ↦ hf_ind_meas j]
            have hj_le (j : Fin (m n)) :
                ∫⁻ ω, f_ind j ω ∂(μ n) ≤
                  ENNReal.ofReal ((u k : ℝ) * (r * (1 / 2 : ℝ) ^ (k + 2))) := by
              have hmap_j : ∫⁻ ω, f_ind j ω ∂(μ n) = ((μ n).map (Yn n j)) Kfinᶜ := by
                have hcomp : f_ind j = (Yn n j ⁻¹' Kfinᶜ).indicator (1 : Ω n → ℝ≥0∞) := rfl
                rw [hcomp, lintegral_indicator_one₀
                  ((hY n j).nullMeasurableSet_preimage hKfin_comp.isClosed.measurableSet.compl),
                  ← Measure.map_apply_of_aemeasurable (hY n j)
                    hKfin_comp.isClosed.measurableSet.compl]
              rw [hmap_j]
              exact hKfin_le _ (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, j, rfl⟩)
            calc
              ((m n : ℕ) : ℝ≥0∞)⁻¹ * ∑ j : Fin (m n), ∫⁻ ω, f_ind j ω ∂(μ n)
                  ≤ ((m n : ℕ) : ℝ≥0∞)⁻¹ * ∑ _ : Fin (m n),
                      ENNReal.ofReal ((u k : ℝ) * (r * (1 / 2 : ℝ) ^ (k + 2))) := by
                    gcongr with j
                    exact hj_le j
              _ = ENNReal.ofReal ((u k : ℝ) * (r * (1 / 2 : ℝ) ^ (k + 2))) := by
                    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                      ← mul_assoc]
                    rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne (m n)))
                      (ENNReal.natCast_ne_top (m n)), one_mul]
          rw [ENNReal.div_le_iff_le_mul (Or.inl (by exact_mod_cast (hu_pos k).ne'))
            (Or.inl ENNReal.coe_ne_top)]
          refine hlint.trans ?_
          rw [ENNReal.ofReal_mul (hu_pos k).le, mul_comm, ENNReal.ofReal_coe_nnreal]
  choose Kfin hKfin_comp hKfin_le using hfin_tight
  let Kraw : ℕ → Set β := fun k ↦ K₀ k ∪ Kfin k
  have hKraw_comp : ∀ k, IsCompact (Kraw k) := fun k ↦ (hK₀_comp k).union (hKfin_comp k)
  let K : ℕ → Set β := fun k ↦ ⋃ j ∈ Finset.range (k + 1), Kraw j
  have hK_comp : ∀ k, IsCompact (K k) := fun k ↦
    (Finset.finite_toSet _).isCompact_biUnion fun j _ ↦ hKraw_comp j
  have hK_mono : Monotone K := by
    intro a b hab y hy
    simp only [K, mem_iUnion, Finset.mem_range] at hy ⊢
    obtain ⟨j, hj, hyj⟩ := hy
    exact ⟨j, by omega, hyj⟩
  let 𝒞 : Set (ProbabilityMeasure β) := {ν | ∀ k, ν (K k)ᶜ ≤ u k}
  have h𝒞_comp : IsCompact 𝒞 :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hu_tendsto hK_comp
      (Or.inr hK_mono)
  refine ⟨𝒞, h𝒞_comp, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hcompl_sub : 𝒞ᶜ ⊆ ⋃ k : ℕ, {ν : ProbabilityMeasure β | (u k : ℝ) < (ν (K k)ᶜ : ℝ)} := by
    intro ν hν
    simp only [𝒞, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hν
    obtain ⟨k, hk⟩ := hν
    exact mem_iUnion.mpr ⟨k, by exact_mod_cast hk⟩
  have htail_bound (k : ℕ) :
      ((μ n).map (L n)) {ν : ProbabilityMeasure β | (u k : ℝ) < (ν (K k)ᶜ : ℝ)} ≤
        ENNReal.ofReal (r * (1 / 2 : ℝ) ^ (k + 1)) := by
    have hKraw_sub : Kraw k ⊆ K k :=
      subset_biUnion_of_mem (u := Kraw) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    by_cases hn_lt : n < Ncut k
    · have hsub_fin : {ν : ProbabilityMeasure β | (u k : ℝ) < (ν (K k)ᶜ : ℝ)} ⊆
          {ν : ProbabilityMeasure β | (u k : ℝ) < (ν (Kfin k)ᶜ : ℝ)} := by
        intro ν hν
        simp only [mem_ofPred_eq] at hν ⊢
        have hle : (ν : Measure β) (K k)ᶜ ≤ (ν : Measure β) (Kfin k)ᶜ :=
          measure_mono (compl_subset_compl.mpr (subset_union_right.trans hKraw_sub))
        have hle' : ν (K k)ᶜ ≤ ν (Kfin k)ᶜ := ENNReal.coe_le_coe.mp (by simpa using hle)
        exact lt_of_lt_of_le hν (by exact_mod_cast hle')
      refine (measure_mono hsub_fin).trans ((hKfin_le k n hn_lt).trans ?_)
      refine ENNReal.ofReal_le_ofReal ?_
      have : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]
      exact mul_le_mul_of_nonneg_left this hr_pos.le
    · have hn_ge : Ncut k ≤ n := Nat.le_of_not_lt hn_lt
      have hm_large : Nat.ceil (2 / (u k : ℝ)) + 1 ≤ m n :=
        hM_k k n ((le_max_left _ _).trans hn_ge)
      have hn_N₀ : N₀ ≤ n := (le_max_right _ _).trans hn_ge
      have hj₁_ne : j₁ n ≠ i₀ n := hN₀_ne n hn_N₀
      have hK₀_sub : K₀ k ⊆ K k := subset_union_left.trans hKraw_sub
      have hmeas_ev : MeasurableSet {ν : ProbabilityMeasure β | (u k : ℝ) < (ν (K k)ᶜ : ℝ)} :=
        measurableSet_lt measurable_const
          (TauCeti.MeasureTheory.measurable_probabilityMeasure_apply_real
            (hK_comp k).isClosed.measurableSet.compl)
      rw [Measure.map_apply_of_aemeasurable (hL_ae n) hmeas_ev]
      let f_ind0 : Fin (m n) → Ω n → ℝ≥0∞ :=
        fun j ω ↦ (K₀ k)ᶜ.indicator (1 : β → ℝ≥0∞) (Yn n j ω)
      have hf_ind0_meas : ∀ j, AEMeasurable (f_ind0 j) (μ n) := fun j ↦
        (measurable_const.indicator
          (hK₀_comp k).isClosed.measurableSet.compl).comp_aemeasurable (hY n j)
      let g_rem : Ω n → ℝ≥0∞ := fun ω ↦
        ((m n : ℕ) : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase (i₀ n), f_ind0 j ω
      have hg_rem_meas : AEMeasurable g_rem (μ n) :=
        (Finset.aemeasurable_fun_sum _ fun j _ ↦ hf_ind0_meas j).const_mul _
      have hu_half_pos : (0 : ℝ) < (u k : ℝ) / 2 := half_pos (hu_pos k)
      have hinv_le : ((m n : ℝ))⁻¹ ≤ (u k : ℝ) / 2 := by
        have hceil_le : 2 / (u k : ℝ) < (m n : ℝ) := by
          calc
            2 / (u k : ℝ) ≤ (Nat.ceil (2 / (u k : ℝ)) : ℝ) := Nat.le_ceil _
            _ < ((Nat.ceil (2 / (u k : ℝ)) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self _
            _ ≤ (m n : ℝ) := by exact_mod_cast hm_large
        have hm_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (NeZero.pos (m n))
        rw [inv_eq_one_div, div_le_iff₀ hm_pos]
        have hmul := (div_lt_iff₀ (hu_pos k)).mp hceil_le
        linarith
      have hsub_rem : {ω | (u k : ℝ) < (L n ω (K k)ᶜ : ℝ)} ⊆
          {ω | ENNReal.ofReal ((u k : ℝ) / 2) ≤ g_rem ω} := by
        intro ω hω
        simp only [mem_ofPred_eq] at hω ⊢
        have hLK₀ : (L n ω (K k)ᶜ : ℝ) ≤ (L n ω (K₀ k)ᶜ : ℝ) := by
          have hle : (L n ω : Measure β) (K k)ᶜ ≤ (L n ω : Measure β) (K₀ k)ᶜ :=
            measure_mono (compl_subset_compl.mpr hK₀_sub)
          have hle' : L n ω (K k)ᶜ ≤ L n ω (K₀ k)ᶜ := ENNReal.coe_le_coe.mp (by simpa using hle)
          exact_mod_cast hle'
        have hLK₀_val : (L n ω (K₀ k)ᶜ : ℝ) =
            ((m n : ℝ))⁻¹ * ∑ j : Fin (m n), (K₀ k)ᶜ.indicator (1 : β → ℝ) (Yn n j ω) := by
          have happ := TauCeti.Probability.empiricalMeasureOfFintype_apply
            (x := fun j ↦ Yn n j ω) (hK₀_comp k).isClosed.measurableSet.compl
          have htoReal := congrArg ENNReal.toReal happ
          rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            ENNReal.toReal_sum (fun j _ ↦ by
              by_cases hy : Yn n j ω ∈ (K₀ k)ᶜ <;> simp [hy])] at htoReal
          have hind_eq : ∀ j : Fin (m n),
              ((K₀ k)ᶜ.indicator (1 : β → ℝ≥0∞) (Yn n j ω)).toReal =
                (K₀ k)ᶜ.indicator (1 : β → ℝ) (Yn n j ω) := fun j ↦ by
            by_cases hy : Yn n j ω ∈ (K₀ k)ᶜ <;> simp [hy]
          simp_rw [hind_eq] at htoReal
          rw [show (L n ω (K₀ k)ᶜ : ℝ) = ((L n ω : Measure β) (K₀ k)ᶜ).toReal by
            rw [ProbabilityMeasure.coeFn_def]; rfl]
          simpa only [L, Fintype.card_fin] using htoReal
        have hsplit : ∑ j : Fin (m n), (K₀ k)ᶜ.indicator (1 : β → ℝ) (Yn n j ω) ≤
            1 + ∑ j ∈ Finset.univ.erase (i₀ n), (K₀ k)ᶜ.indicator (1 : β → ℝ) (Yn n j ω) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i₀ n))]
          have hi₀_le : (K₀ k)ᶜ.indicator (1 : β → ℝ) (Yn n (i₀ n) ω) ≤ 1 := by
            by_cases hy : Yn n (i₀ n) ω ∈ (K₀ k)ᶜ <;> simp [hy]
          linarith
        have hrem_gt : (u k : ℝ) / 2 ≤
            ((m n : ℝ))⁻¹ *
              ∑ j ∈ Finset.univ.erase (i₀ n), (K₀ k)ᶜ.indicator (1 : β → ℝ) (Yn n j ω) := by
          have h1 : (u k : ℝ) <
              ((m n : ℝ))⁻¹ *
                (1 + ∑ j ∈ Finset.univ.erase (i₀ n), (K₀ k)ᶜ.indicator (1 : β → ℝ) (Yn n j ω)) := by
            calc
              (u k : ℝ) < (L n ω (K₀ k)ᶜ : ℝ) := lt_of_lt_of_le hω hLK₀
              _ = ((m n : ℝ))⁻¹ * ∑ j : Fin (m n), (K₀ k)ᶜ.indicator (1 : β → ℝ) (Yn n j ω) :=
                  hLK₀_val
              _ ≤ ((m n : ℝ))⁻¹ *
                    (1 + ∑ j ∈ Finset.univ.erase (i₀ n),
                      (K₀ k)ᶜ.indicator (1 : β → ℝ) (Yn n j ω)) :=
                  mul_le_mul_of_nonneg_left hsplit (by positivity)
          linarith
        have hg_rem_toReal : (g_rem ω).toReal =
            ((m n : ℝ))⁻¹ *
              ∑ j ∈ Finset.univ.erase (i₀ n), (K₀ k)ᶜ.indicator (1 : β → ℝ) (Yn n j ω) := by
          dsimp only [g_rem, f_ind0]
          rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            ENNReal.toReal_sum (fun j _ ↦ by
              by_cases hy : Yn n j ω ∈ (K₀ k)ᶜ <;> simp [hy])]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hy : Yn n j ω ∈ (K₀ k)ᶜ <;> simp [hy]
        have hg_rem_ne_top : g_rem ω ≠ ∞ := by
          dsimp only [g_rem, f_ind0]
          refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne _))) ?_
          refine ENNReal.sum_ne_top.mpr fun j _ ↦ ?_
          by_cases hy : Yn n j ω ∈ (K₀ k)ᶜ <;> simp [hy]
        rw [← hg_rem_toReal] at hrem_gt
        exact (ENNReal.ofReal_le_ofReal hrem_gt).trans (by rw [ENNReal.ofReal_toReal hg_rem_ne_top])
      calc
        (μ n) {ω | (u k : ℝ) < (L n ω (K k)ᶜ : ℝ)}
            ≤ (μ n) {ω | ENNReal.ofReal ((u k : ℝ) / 2) ≤ g_rem ω} := measure_mono hsub_rem
        _ ≤ (∫⁻ ω, g_rem ω ∂(μ n)) / ENNReal.ofReal ((u k : ℝ) / 2) :=
            meas_ge_le_lintegral_div hg_rem_meas (ENNReal.ofReal_pos.mpr hu_half_pos).ne'
              ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (r * (1 / 2 : ℝ) ^ (k + 1)) := by
            have hlint : ∫⁻ ω, g_rem ω ∂(μ n) ≤
                ENNReal.ofReal ((u k : ℝ) * (r * (1 / 2 : ℝ) ^ (k + 2))) := by
              dsimp only [g_rem]
              rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun j _ ↦ hf_ind0_meas j),
                lintegral_finsetSum' _ fun j _ ↦ hf_ind0_meas j]
              have hj_eq (j : Fin (m n)) (hj : j ∈ Finset.univ.erase (i₀ n)) :
                  ∫⁻ ω, f_ind0 j ω ∂(μ n) = ((μ n).map (Yn n (j₁ n))) (K₀ k)ᶜ := by
                have hj_ne : j ≠ i₀ n := (Finset.mem_erase.mp hj).1
                have hmap_eq : (μ n).map (Yn n j) = (μ n).map (Yn n (j₁ n)) := by
                  have hpair := (hexch n).map_pair_eq (hX n) (hY n) hj_ne hj₁_ne
                  have hsnd := congrArg (Measure.map Prod.snd) hpair
                  simpa [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
                    ((hX n).prodMk (hY n j)),
                    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
                    ((hX n).prodMk (hY n (j₁ n))), Function.comp_def] using hsnd
                have hcomp : f_ind0 j = (Yn n j ⁻¹' (K₀ k)ᶜ).indicator (1 : Ω n → ℝ≥0∞) := rfl
                rw [hcomp, lintegral_indicator_one₀
                  ((hY n j).nullMeasurableSet_preimage (hK₀_comp k).isClosed.measurableSet.compl),
                  ← Measure.map_apply_of_aemeasurable (hY n j)
                    (hK₀_comp k).isClosed.measurableSet.compl, hmap_eq]
              calc
                ((m n : ℕ) : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase (i₀ n), ∫⁻ ω, f_ind0 j ω ∂(μ n)
                    = ((m n : ℕ) : ℝ≥0∞)⁻¹ * ∑ _ ∈ Finset.univ.erase (i₀ n),
                        ((μ n).map (Yn n (j₁ n))) (K₀ k)ᶜ := by
                      congr 1
                      exact Finset.sum_congr rfl hj_eq
                _ ≤ ((m n : ℕ) : ℝ≥0∞)⁻¹ * ∑ _ : Fin (m n),
                      ENNReal.ofReal ((u k : ℝ) * (r * (1 / 2 : ℝ) ^ (k + 2))) := by
                      refine mul_le_mul_right ?_ _
                      refine (Finset.sum_le_sum fun _ _ ↦ hK₀_le k _ ⟨n, rfl⟩).trans ?_
                      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
                _ = ENNReal.ofReal ((u k : ℝ) * (r * (1 / 2 : ℝ) ^ (k + 2))) := by
                      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                        nsmul_eq_mul, ← mul_assoc]
                      rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne (m n)))
                        (ENNReal.natCast_ne_top (m n)), one_mul]
            rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hu_half_pos).ne')
              (Or.inl ENNReal.ofReal_ne_top)]
            refine hlint.trans ?_
            rw [← ENNReal.ofReal_mul (mul_nonneg hr_pos.le (by positivity))]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [pow_succ (1 / 2 : ℝ) (k + 1)]
            linarith
  calc
    ((μ n).map (L n)) 𝒞ᶜ
        ≤ ((μ n).map (L n)) (⋃ k : ℕ, {ν : ProbabilityMeasure β | (u k : ℝ) < (ν (K k)ᶜ : ℝ)}) :=
          measure_mono hcompl_sub
    _ ≤ ∑' k : ℕ, ((μ n).map (L n)) {ν : ProbabilityMeasure β | (u k : ℝ) < (ν (K k)ᶜ : ℝ)} :=
          measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (r * (1 / 2 : ℝ) ^ (k + 1)) :=
          tsum_le_tsum htail_bound
    _ = ENNReal.ofReal r := by
          have hsum_real : Summable (fun k : ℕ ↦ r * (1 / 2 : ℝ) ^ (k + 1)) := by
            simp_rw [pow_succ, ← mul_assoc]
            exact (summable_geometric_two.mul_left r).mul_right (1 / 2)
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun k ↦ mul_nonneg hr_pos.le (by positivity)) hsum_real]
          congr 1
          have hgeom : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
            simp_rw [pow_succ, tsum_mul_right, tsum_geometric_two]
            norm_num
          rw [tsum_mul_left, hgeom, mul_one]
    _ ≤ ε := hr_le_ε

end ProbabilityMeasureHelpers

/-! ### 2. Joint Empirical Measure and Conditional Joint Law -/

section JointEmpiricalDefs

/-- The joint empirical probability measure `(card κ)⁻¹ ∑ⱼ δ_{(x, yⱼ)}` pairing a macro/tagged
state `x : α` with the empirical distribution of a nonempty finite family `y : κ → β`. -/
def jointEmpiricalMeasure {α β κ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype κ] [Nonempty κ] (x : α) (y : κ → β) : ProbabilityMeasure (α × β) :=
  TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ (x, y j))

theorem jointEmpiricalMeasure_def {α β κ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype κ] [Nonempty κ] (x : α) (y : κ → β) :
    jointEmpiricalMeasure x y =
      TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ (x, y j)) := by
  rfl

/-- `jointEmpiricalMeasure x y` factors as the product `(diracProba x).prod` with
`empiricalMeasureOfFintype y`. -/
@[simp]
theorem jointEmpiricalMeasure_eq_diracProba_prod {α β κ : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    [Fintype κ] [Nonempty κ] (x : α) (y : κ → β) :
    jointEmpiricalMeasure x y =
      (diracProba x).prod (TauCeti.Probability.empiricalMeasureOfFintype y) := by
  apply ProbabilityMeasure.toMeasure_injective
  have hd : (diracProba x).toMeasure = Measure.dirac x := rfl
  rw [ProbabilityMeasure.toMeasure_prod, hd, Measure.dirac_prod, jointEmpiricalMeasure_def]
  have hmap := TauCeti.Probability.map_empiricalMeasureOfFintype
    (f := Prod.mk x) measurable_prodMk_left y
  exact (congrArg ProbabilityMeasure.toMeasure hmap).symm

/-- The conditional joint probability measure `δ_x ⊗ η(x)` on `α × β` associated with a kernel
`η : α → ProbabilityMeasure β`. -/
def condJointLaw {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (η : α → ProbabilityMeasure β) (x : α) : ProbabilityMeasure (α × β) :=
  (diracProba x).prod (η x)

theorem condJointLaw_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (η : α → ProbabilityMeasure β) (x : α) :
    condJointLaw η x = (diracProba x).prod (η x) := by
  rfl

/-- `condJointLaw η x` is the pushforward of `η x` under `y ↦ (x, y)`. -/
@[simp]
theorem condJointLaw_eq_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (η : α → ProbabilityMeasure β) (x : α) :
    condJointLaw η x = (η x).map (Prod.mk x) := by
  apply ProbabilityMeasure.toMeasure_injective
  have hd : (diracProba x).toMeasure = Measure.dirac x := rfl
  rw [condJointLaw_def, ProbabilityMeasure.toMeasure_prod, hd, Measure.dirac_prod,
    ProbabilityMeasure.toMeasure_map]

/-- Measurability of `condJointLaw η` when `η` is measurable. -/
@[fun_prop]
theorem measurable_condJointLaw {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {η : α → ProbabilityMeasure β} (hη : Measurable η) :
    Measurable (condJointLaw η) := by
  have hd : Measurable (diracProba : α → ProbabilityMeasure α) :=
    Measure.measurable_dirac.subtype_mk
  exact (ProbabilityMeasure.measurable_fun_prod.comp (hd.prodMk hη)).subtype_mk

/-- Pointwise continuity of `condJointLaw η` at any point of continuity of `η`. -/
theorem continuousAt_condJointLaw {α β : Type*} [TopologicalSpace α] [SecondCountableTopology α]
    [PseudoMetrizableSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [SecondCountableTopology β] [PseudoMetrizableSpace β]
    [MeasurableSpace β] [OpensMeasurableSpace β] {η : α → ProbabilityMeasure β} {x : α}
    (hη : ContinuousAt η x) :
    ContinuousAt (condJointLaw η) x := by
  have hprod : Continuous
      (fun p : ProbabilityMeasure α × ProbabilityMeasure β ↦ p.1.prod p.2) :=
    ProbabilityMeasure.continuous_prod
  exact hprod.continuousAt.comp (continuous_diracProba.continuousAt.prodMk hη)

end JointEmpiricalDefs

/-! ### 3. Classical Sznitman Propagation of Chaos -/

section ClassicalPropagationOfChaos

/-- Helper: tuple exchangeability of `Xn` implies exchangeability excluding `i₀` against a constant
dummy macro state. -/
private lemma isExchangeableExcluding_const_of_isTupleExchangeable
    {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Countable ι]
    {X : ι → Ω → β} {μ : Measure Ω} (hexch : IsTupleExchangeable X μ)
    (hX : ∀ i, AEMeasurable (X i) μ) (i₀ : ι) :
    IsExchangeableExcluding (fun _ : Ω ↦ ()) X i₀ μ := by
  rw [isExchangeableExcluding_iff]
  intro σ _hσ
  let Φ : (ι → β) → Unit × (ι → β) := fun y ↦ ((), y)
  have hΦ : Measurable Φ := measurable_const.prodMk measurable_id
  have key := congrArg (Measure.map Φ) ((isTupleExchangeable_iff X μ).mp hexch σ)
  rw [AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable
      (AEMeasurable.of_eval fun i ↦ hX (σ i)),
    AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (AEMeasurable.of_eval hX)] at key
  exact key

/-- Helper: `TendstoInMeasure` in `LevyProkhorov (ProbabilityMeasure β)` to a deterministic measure
`η` is equivalent to `TendstoInDistribution` in `ProbabilityMeasure β` to the constant `η`. -/
private lemma tendstoInMeasure_levyProkhorov_iff_tendstoInDistribution_const
    {Ω β : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    {L : ℕ → Ω → ProbabilityMeasure β} {η : ProbabilityMeasure β}
    (hL : ∀ n, AEMeasurable (L n) P) :
    TendstoInMeasure P (fun n ω ↦ LevyProkhorov.ofMeasure (L n ω)) atTop
        (fun _ ↦ LevyProkhorov.ofMeasure η) ↔
      TendstoInDistribution L atTop (fun _ : Ω ↦ η) (fun _ ↦ P) P := by
  let _ : MeasurableSpace (LevyProkhorov (ProbabilityMeasure β)) :=
    borel (LevyProkhorov (ProbabilityMeasure β))
  have _ : BorelSpace (LevyProkhorov (ProbabilityMeasure β)) := ⟨rfl⟩
  have hLP_ae : ∀ n, AEMeasurable (fun ω ↦ LevyProkhorov.ofMeasure (L n ω)) P := fun n ↦
    LevyProkhorov.continuous_ofMeasure_probabilityMeasure.measurable.comp_aemeasurable (hL n)
  rw [tendstoInMeasure_iff_tendstoInDistribution_of_ae_const (l := atTop)
    (X := fun _ : Ω ↦ LevyProkhorov.ofMeasure η) hLP_ae
    ⟨LevyProkhorov.ofMeasure η, EventuallyEq.rfl⟩]
  refine ⟨fun h ↦ h.continuous_comp (g := LevyProkhorov.toMeasure)
      LevyProkhorov.continuous_toMeasure_probabilityMeasure,
    fun h ↦ h.continuous_comp (g := LevyProkhorov.ofMeasure)
      LevyProkhorov.continuous_ofMeasure_probabilityMeasure⟩

/-- `|∫ x, f x ∂ν| ≤ ‖f‖` for any bounded continuous real function `f` and probability measure
`ν`. -/
theorem abs_integral_boundedContinuousFunction_le_norm {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] (f : E →ᵇ ℝ) :
    |∫ x, f x ∂ν| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
    (integrable_const ‖f‖) (ae_of_all _ fun x ↦ f.norm_coe_le_norm x)).trans ?_
  simp [probReal_univ]

/-- Helper: the bounded continuous map `ν ↦ ∫ f dν - c` on `ProbabilityMeasure β`. -/
private def bcfIntegralSub {β : Type*} [TopologicalSpace β] [MeasurableSpace β]
    [OpensMeasurableSpace β] (f : β →ᵇ ℝ) (c : ℝ) : ProbabilityMeasure β →ᵇ ℝ :=
  ⟨⟨fun ν ↦ ∫ y, f y ∂(ν : Measure β) - c,
      (ProbabilityMeasure.continuous_integral f).sub continuous_const⟩,
    2 * (‖f‖ + |c|),
    fun ν₁ ν₂ ↦ by
      have h1 := abs_integral_boundedContinuousFunction_le_norm (ν₁ : Measure β) f
      have h2 := abs_integral_boundedContinuousFunction_le_norm (ν₂ : Measure β) f
      rw [Real.dist_eq]
      linarith [abs_sub (∫ y, f y ∂(ν₁ : Measure β) - c) (∫ y, f y ∂(ν₂ : Measure β) - c),
        abs_sub (∫ y, f y ∂(ν₁ : Measure β)) c, abs_sub (∫ y, f y ∂(ν₂ : Measure β)) c,
        abs_nonneg c]⟩

/-- Helper: variance expansion bound for an empirical average of a tuple-exchangeable array. -/
private lemma abs_integral_empirical_sub_sq_le
    {Ω β : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [TopologicalSpace β] [SecondCountableTopology β] [MeasurableSpace β] [OpensMeasurableSpace β]
    {m : ℕ} [NeZero m] {X : Fin m → Ω → β} {j₁ j₂ : Fin m}
    (hX : ∀ i, AEMeasurable (X i) μ) (hexch : IsTupleExchangeable X μ) (hne : j₁ ≠ j₂)
    (f : β →ᵇ ℝ) (c : ℝ) :
    |∫ ω, (∫ y, f y ∂(TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ X j ω) : Measure β) -
        c) ^ 2 ∂μ -
      (∫ z, f z.1 * f z.2 ∂(μ.map (fun ω ↦ (X j₁ ω, X j₂ ω))) -
        2 * c * (∫ y, f y ∂(μ.map (X j₁))) + c ^ 2)| ≤
      2 * ‖f‖ ^ 2 / (m : ℝ) := by
  let S : Ω → ℝ := fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, f (X i ω)
  have hS_eq : ∀ ω,
      ∫ y, f y ∂(TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ X j ω) : Measure β) =
        S ω := fun ω ↦ by
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype f.continuous.stronglyMeasurable]
    simp [S, Fintype.card_fin]
  simp_rw [hS_eq]
  have hf_ae (i : Fin m) : AEMeasurable (fun ω ↦ f (X i ω)) μ :=
    f.continuous.measurable.comp_aemeasurable (hX i)
  have hf_int (i : Fin m) : Integrable (fun ω ↦ f (X i ω)) μ :=
    Integrable.of_bound (hf_ae i).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun ω ↦ f.norm_coe_le_norm _)
  have hprod_int (i₁ i₂ : Fin m) : Integrable (fun ω ↦ f (X i₁ ω) * f (X i₂ ω)) μ :=
    Integrable.of_bound ((hf_ae i₁).mul (hf_ae i₂)).aestronglyMeasurable (‖f‖ * ‖f‖)
      (ae_of_all _ fun ω ↦ by
        change ‖f (X i₁ ω) * f (X i₂ ω)‖ ≤ ‖f‖ * ‖f‖
        rw [norm_mul]
        exact mul_le_mul (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
          (norm_nonneg _) (norm_nonneg _))
  have hS_int : Integrable S μ := (integrable_finsetSum _ fun i _ ↦ hf_int i).const_mul _
  have hS2_pt : (fun ω ↦ (S ω) ^ 2) = fun ω ↦
      ((m : ℝ)⁻¹) ^ 2 * ∑ i₁ : Fin m, ∑ i₂ : Fin m, f (X i₁ ω) * f (X i₂ ω) := by
    funext ω
    dsimp only [S]
    rw [mul_pow, sq (∑ i : Fin m, f (X i ω)), Finset.sum_mul_sum]
  have hS2_int : Integrable (fun ω ↦ (S ω) ^ 2) μ := by
    rw [hS2_pt]
    exact (integrable_finsetSum _ fun i₁ _ ↦
      integrable_finsetSum _ fun i₂ _ ↦ hprod_int i₁ i₂).const_mul _
  have hexpand : ∫ ω, (S ω - c) ^ 2 ∂μ =
      ∫ ω, (S ω) ^ 2 ∂μ - 2 * c * ∫ ω, S ω ∂μ + c ^ 2 := by
    have h1 : ∀ ω, (S ω - c) ^ 2 = ((S ω) ^ 2 - 2 * c * S ω) + c ^ 2 := fun ω ↦ by ring
    simp_rw [h1]
    have hadd : ∫ ω, ((S ω) ^ 2 - 2 * c * S ω) + c ^ 2 ∂μ =
        ∫ ω, ((S ω) ^ 2 - 2 * c * S ω) ∂μ + ∫ _, c ^ 2 ∂μ :=
      integral_add (hS2_int.sub (hS_int.const_mul _)) (integrable_const _)
    have hsub : ∫ ω, ((S ω) ^ 2 - 2 * c * S ω) ∂μ =
        ∫ ω, (S ω) ^ 2 ∂μ - ∫ ω, 2 * c * S ω ∂μ :=
      integral_sub hS2_int (hS_int.const_mul _)
    rw [hadd, hsub, integral_const_mul, integral_const]
    simp [probReal_univ]
  have hIS : ∫ ω, S ω ∂μ = ∫ y, f y ∂(μ.map (X j₁)) := by
    dsimp only [S]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hf_int i]
    have hi_eq (i : Fin m) : ∫ ω, f (X i ω) ∂μ = ∫ y, f y ∂(μ.map (X j₁)) := by
      rw [← integral_map (hX i) f.continuous.aestronglyMeasurable, hexch.map_single_eq hX i j₁]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    simp_rw [hi_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
  let p : ℝ := ∫ z, f z.1 * f z.2 ∂(μ.map (fun ω ↦ (X j₁ ω, X j₂ ω)))
  have hprod_cont : Continuous (fun z : β × β ↦ f z.1 * f z.2) :=
    (f.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)
  have hp_bound : |p| ≤ ‖f‖ ^ 2 := by
    dsimp only [p]
    rw [integral_map ((hX j₁).prodMk (hX j₂)) hprod_cont.aestronglyMeasurable, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      (integrable_const (‖f‖ ^ 2)) (ae_of_all _ fun ω ↦ ?_)).trans ?_
    · change ‖f (X j₁ ω) * f (X j₂ ω)‖ ≤ ‖f‖ ^ 2
      rw [norm_mul, sq]
      exact mul_le_mul (f.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
    · simp [probReal_univ]
  have hS2_eval : ∫ ω, (S ω) ^ 2 ∂μ =
      ((m : ℝ)⁻¹) ^ 2 * ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∫ ω, f (X i₁ ω) * f (X i₂ ω) ∂μ := by
    rw [hS2_pt, integral_const_mul, integral_finsetSum _ fun i₁ _ ↦
      integrable_finsetSum _ fun i₂ _ ↦ hprod_int i₁ i₂]
    congr 1
    exact Finset.sum_congr rfl fun i₁ _ ↦ integral_finsetSum _ fun i₂ _ ↦ hprod_int i₁ i₂
  have hoff (i₁ i₂ : Fin m) (hij : i₁ ≠ i₂) : ∫ ω, f (X i₁ ω) * f (X i₂ ω) ∂μ = p := by
    rw [← integral_map ((hX i₁).prodMk (hX i₂)) hprod_cont.aestronglyMeasurable,
      hexch.map_pair_eq hX hij hne]
  have hdiag_le (i : Fin m) : |∫ ω, f (X i ω) * f (X i ω) ∂μ - p| ≤ 2 * ‖f‖ ^ 2 := by
    have hd : |∫ ω, f (X i ω) * f (X i ω) ∂μ| ≤ ‖f‖ ^ 2 := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const (‖f‖ ^ 2)) (ae_of_all _ fun ω ↦ ?_)).trans ?_
      · change ‖f (X i ω) * f (X i ω)‖ ≤ ‖f‖ ^ 2
        rw [norm_mul, sq]
        exact mul_le_mul (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
          (norm_nonneg _) (norm_nonneg _)
      · simp [probReal_univ]
    linarith [abs_sub (∫ ω, f (X i ω) * f (X i ω) ∂μ) p, hd, hp_bound]
  have hp_rewrite : p = ((m : ℝ)⁻¹) ^ 2 * ∑ _i₁ : Fin m, ∑ _i₂ : Fin m, p := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    field_simp [hm_ne]
  have hIS2_diff : |∫ ω, (S ω) ^ 2 ∂μ - p| ≤ 2 * ‖f‖ ^ 2 / (m : ℝ) := by
    rw [hS2_eval]
    conv_lhs => rw [← sub_zero p, hp_rewrite, sub_zero, ← mul_sub, ← Finset.sum_sub_distrib]
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
    have hrow (i₁ : Fin m) :
        |∑ i₂ : Fin m, ∫ ω, f (X i₁ ω) * f (X i₂ ω) ∂μ - ∑ _i₂ : Fin m, p| ≤ 2 * ‖f‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
      have herase : ∑ i₂ ∈ Finset.univ.erase i₁, (∫ ω, f (X i₁ ω) * f (X i₂ ω) ∂μ - p) = 0 :=
        Finset.sum_eq_zero fun i₂ hi₂ ↦ by
          rw [hoff i₁ i₂ (Finset.mem_erase.mp hi₂).1.symm, sub_self]
      rw [herase, add_zero]
      exact hdiag_le i₁
    calc
      ((m : ℝ)⁻¹) ^ 2 * ∑ i₁ : Fin m,
          |∑ i₂ : Fin m, ∫ ω, f (X i₁ ω) * f (X i₂ ω) ∂μ - ∑ _i₂ : Fin m, p|
          ≤ ((m : ℝ)⁻¹) ^ 2 * ∑ _i₁ : Fin m, (2 * ‖f‖ ^ 2) := by
            gcongr with i₁
            exact hrow i₁
      _ = 2 * ‖f‖ ^ 2 / (m : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
            field_simp [hm_ne]
  rw [hexpand, hIS]
  have halg : ∫ ω, S ω ^ 2 ∂μ - 2 * c * ∫ y, f y ∂(μ.map (X j₁)) + c ^ 2 -
      (p - 2 * c * ∫ y, f y ∂(μ.map (X j₁)) + c ^ 2) = ∫ ω, S ω ^ 2 ∂μ - p := by ring
  rwa [halg]

/-- Helper: under pairwise convergence `(Xn n (j₁ n), Xn n (j₂ n)) →ᵈ η ⊗ η`, the `L²` empirical
centering error `E[(∫ f dL_n - ∫ f dη)^2]` converges to `0` for every `f : β →ᵇ ℝ`. -/
private lemma tendsto_integral_empirical_sub_sq_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {m : ℕ → ℕ} [∀ n, NeZero (m n)] (hm : Tendsto m atTop atTop)
    {β : Type*} [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    {Xn : (n : ℕ) → Fin (m n) → Ω n → β}
    {j₁ j₂ : (n : ℕ) → Fin (m n)}
    {η : ProbabilityMeasure β}
    (hX : ∀ n j, AEMeasurable (Xn n j) (μ n))
    (hexch : ∀ n, IsTupleExchangeable (Xn n) (μ n))
    (hne : ∀ᶠ n in atTop, j₁ n ≠ j₂ n)
    (hpair : TendstoInDistribution (fun n ω ↦ (Xn n (j₁ n) ω, Xn n (j₂ n) ω)) atTop
      (id : β × β → β × β) μ (η.prod η : Measure (β × β)))
    (f : β →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ ν, (bcfIntegralSub f (∫ y, f y ∂(η : Measure β)) *
        bcfIntegralSub f (∫ y, f y ∂(η : Measure β))) ν
        ∂((μ n).map (fun ω ↦ TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Xn n j ω))))
      atTop (𝓝 0) := by
  let L : (n : ℕ) → Ω n → ProbabilityMeasure β :=
    fun n ω ↦ TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Xn n j ω)
  have hL_ae : ∀ n, AEMeasurable (L n) (μ n) := fun n ↦
    TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp_aemeasurable
      (AEMeasurable.of_eval (hX n))
  let c : ℝ := ∫ y, f y ∂(η : Measure β)
  let ψf : ProbabilityMeasure β →ᵇ ℝ := bcfIntegralSub f c
  let Φsq : ProbabilityMeasure β →ᵇ ℝ := ψf * ψf
  have hterm_n : ∀ᶠ n in atTop,
      |∫ ν, Φsq ν ∂((μ n).map (L n)) -
        (∫ z, f z.1 * f z.2 ∂((μ n).map (fun ω ↦ (Xn n (j₁ n) ω, Xn n (j₂ n) ω))) -
        2 * c * (∫ y, f y ∂((μ n).map (Xn n (j₁ n)))) + c ^ 2)| ≤
      2 * ‖f‖ ^ 2 / (m n : ℝ) := by
    filter_upwards [hne] with n hn_ne
    rw [integral_map (hL_ae n) Φsq.continuous.aestronglyMeasurable]
    have hsq : ∀ ω, Φsq (L n ω) = (∫ y, f y ∂(L n ω : Measure β) - c) ^ 2 := fun ω ↦ by
      simp [Φsq, ψf, bcfIntegralSub, sq]
    simp_rw [hsq]
    exact abs_integral_empirical_sub_sq_le (hX n) (hexch n) hn_ne f c
  let f₂ : (β × β) →ᵇ ℝ :=
    (f.compContinuous ⟨Prod.fst, continuous_fst⟩) * (f.compContinuous ⟨Prod.snd, continuous_snd⟩)
  have hf₂_tend : Tendsto (fun n ↦ ∫ z, f z.1 * f z.2
      ∂((μ n).map (fun ω ↦ (Xn n (j₁ n) ω, Xn n (j₂ n) ω)))) atTop (𝓝 (c ^ 2)) := by
    have h1 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hpair.forall_aemeasurable hpair.aemeasurable_limit).mp hpair f₂
    have hlim_prod : ∫ z, f₂ z ∂(η.prod η : Measure (β × β)) = c ^ 2 := by
      rw [ProbabilityMeasure.toMeasure_prod]
      change ∫ z, f z.1 * f z.2 ∂(η : Measure β).prod (η : Measure β) = _
      rw [integral_prod_mul, sq]
    rw [show ∫ z, f₂ (id z) ∂(η.prod η : Measure (β × β)) = c ^ 2 from hlim_prod] at h1
    refine h1.congr fun n ↦ ?_
    exact (integral_map ((hX n (j₁ n)).prodMk (hX n (j₂ n)))
      f₂.continuous.aestronglyMeasurable).symm
  have hfst : TendstoInDistribution (fun n ω ↦ Xn n (j₁ n) ω) atTop
      (Prod.fst : β × β → β) μ (η.prod η : Measure (β × β)) :=
    hpair.continuous_comp continuous_fst
  have hf₁_tend : Tendsto (fun n ↦ ∫ y, f y ∂((μ n).map (Xn n (j₁ n)))) atTop (𝓝 c) := by
    have h1 := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hfst.forall_aemeasurable hfst.aemeasurable_limit).mp hfst f
    have hfst_prod : ∫ z : β × β, f z.1 ∂(η.prod η : Measure (β × β)) = c := by
      rw [← integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable,
        ProbabilityMeasure.toMeasure_prod, Measure.map_fst_prod, measure_univ, one_smul]
    rw [hfst_prod] at h1
    exact h1.congr fun n ↦ (integral_map (hX n (j₁ n)) f.continuous.aestronglyMeasurable).symm
  have hmain_zero : Tendsto (fun n ↦
      ∫ z, f z.1 * f z.2 ∂((μ n).map (fun ω ↦ (Xn n (j₁ n) ω, Xn n (j₂ n) ω))) -
      2 * c * (∫ y, f y ∂((μ n).map (Xn n (j₁ n)))) + c ^ 2) atTop (𝓝 0) := by
    have hlim := (hf₂_tend.sub (hf₁_tend.const_mul (2 * c))).add (tendsto_const_nhds (x := c ^ 2))
    have hval : c ^ 2 - 2 * c * c + c ^ 2 = 0 := by ring
    rwa [hval] at hlim
  have herr_zero : Tendsto (fun n ↦ 2 * ‖f‖ ^ 2 / (m n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hmain_zero.sub herr_zero) (by simpa using hmain_zero.add herr_zero)
    (hterm_n.mono fun n hn ↦ by linarith [(abs_sub_le_iff.mp hn).2])
    (hterm_n.mono fun n hn ↦ by linarith [(abs_sub_le_iff.mp hn).1])

/-- Prokhorov ultrafilter convergence criterion on any Hausdorff Borel space `E`: a tight sequence
of probability measures converges weakly to `μ` provided every ultrafilter weak cluster limit below
`atTop` equals `μ`. -/
theorem tendsto_probabilityMeasure_of_isTightMeasureSet_of_ultrafilter
    {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    {μs : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (hTight : IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure E)))
    (hU : ∀ (U : Ultrafilter ℕ) (Λ : ProbabilityMeasure E),
      (U : Filter ℕ) ≤ atTop → Tendsto μs (U : Filter ℕ) (𝓝 Λ) → Λ = μ) :
    Tendsto μs atTop (𝓝 μ) := by
  have hcomp : IsCompact (closure (Set.range μs)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    refine hTight.subset ?_
    rintro - ⟨ν, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  rw [tendsto_iff_ultrafilter]
  intro U hU_le
  have hmem : ((U.map μs : Ultrafilter (ProbabilityMeasure E)) : Filter (ProbabilityMeasure E)) ≤
      Filter.principal (closure (Set.range μs)) := by
    rw [Filter.le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact Filter.univ_mem' fun n ↦ subset_closure (mem_range_self n)
  obtain ⟨Λ, -, hΛ_tend⟩ := hcomp.ultrafilter_le_nhds (U.map μs) hmem
  have hΛ_tend' : Tendsto μs (U : Filter ℕ) (𝓝 Λ) := hΛ_tend
  rwa [← hU U Λ hU_le hΛ_tend']

/-- Helper: if `Λ` is a probability measure on `ProbabilityMeasure β` whose squared centered
integral `∫ ν, (∫ f dν - ∫ f dη)^2 ∂Λ` vanishes for every `f : β →ᵇ ℝ`, then `Λ = diracProba η`. -/
private lemma eq_diracProba_of_forall_integral_sub_sq_zero
    {β : Type*} [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    {Λ : ProbabilityMeasure (ProbabilityMeasure β)} {η : ProbabilityMeasure β}
    (hzero : ∀ f : β →ᵇ ℝ,
      ∫ ν, (bcfIntegralSub f (∫ y, f y ∂(η : Measure β)) *
        bcfIntegralSub f (∫ y, f y ∂(η : Measure β))) ν ∂Λ.toMeasure = 0) :
    Λ = diracProba η := by
  have hΛ_eq : (fun ν : ProbabilityMeasure β ↦ ν) =ᵐ[Λ.toMeasure] fun _ ↦ η := by
    refine ae_eq_probabilityMeasure_of_forall_integral_ae_eq fun f ↦ ?_
    let ψf : ProbabilityMeasure β →ᵇ ℝ := bcfIntegralSub f (∫ y, f y ∂(η : Measure β))
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun ν ↦ by
        change 0 ≤ ψf ν * ψf ν
        exact mul_self_nonneg _)
      ((ψf * ψf).integrable Λ.toMeasure)).mp (hzero f)
    filter_upwards [hae0] with ν hν
    have hmul0 : ψf ν * ψf ν = 0 := hν
    exact sub_eq_zero.mp (mul_self_eq_zero.mp hmul0)
  apply ProbabilityMeasure.toMeasure_injective
  have hd : (diracProba η).toMeasure = Measure.dirac η := rfl
  rw [hd]
  ext s hs
  rw [Measure.dirac_apply' η hs]
  by_cases hηs : η ∈ s
  · have hae_mem : ∀ᵐ ν ∂Λ.toMeasure, ν ∈ s :=
      hΛ_eq.mono fun ν (hν : ν = η) ↦ hν.symm ▸ hηs
    have hcompl0 : Λ.toMeasure sᶜ = 0 := ae_iff.mp hae_mem
    have hprob : Λ.toMeasure s + Λ.toMeasure sᶜ = 1 := by
      rw [measure_add_measure_compl hs, measure_univ]
    rw [hcompl0, add_zero] at hprob
    simpa [Set.indicator_of_mem hηs] using hprob
  · have hae_nmem : ∀ᵐ ν ∂Λ.toMeasure, ν ∉ s :=
      hΛ_eq.mono fun ν (hν : ν = η) hνs ↦ hηs (hν ▸ hνs)
    have hs0 : Λ.toMeasure s = 0 := by simpa [compl_compl] using ae_iff.mp hae_nmem
    simpa [Set.indicator_of_notMem hηs] using hs0

/-- Helper: tightness of the first marginal `Xn n (j₁ n)` from pairwise convergence in distribution
`(Xn n (j₁ n), Xn n (j₂ n)) →ᵈ η ⊗ η`. -/
private lemma isTightMeasureSet_fst_of_pair
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {β : Type*} [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    {m : ℕ → ℕ} {Xn : (n : ℕ) → Fin (m n) → Ω n → β} {j₁ j₂ : (n : ℕ) → Fin (m n)}
    {η : ProbabilityMeasure β}
    (hX : ∀ n j, AEMeasurable (Xn n j) (μ n))
    (hpair : TendstoInDistribution (fun n ω ↦ (Xn n (j₁ n) ω, Xn n (j₂ n) ω)) atTop
      (id : β × β → β × β) μ (η.prod η : Measure (β × β))) :
    IsTightMeasureSet (range fun n ↦ (μ n).map (Xn n (j₁ n))) := by
  let μX : ℕ → ProbabilityMeasure β := fun n ↦
    ⟨(μ n).map (Xn n (j₁ n)),
      (Measure.isProbabilityMeasure_map_iff (hX n (j₁ n))).mpr inferInstance⟩
  have hμX_tend : Tendsto μX atTop (𝓝 η) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    let f₁ : (β × β) →ᵇ ℝ := f.compContinuous ⟨Prod.fst, continuous_fst⟩
    have hf₁ := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hpair.forall_aemeasurable hpair.aemeasurable_limit).mp hpair f₁
    have hlim_fst : ∫ z : β × β, f₁ (id z) ∂(η.prod η : Measure (β × β)) =
        ∫ y, f y ∂(η : Measure β) := by
      change ∫ z : β × β, f z.1 ∂(η.prod η : Measure (β × β)) = _
      rw [← integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable,
        ProbabilityMeasure.toMeasure_prod, Measure.map_fst_prod, measure_univ, one_smul]
    rw [hlim_fst] at hf₁
    exact hf₁.congr fun n ↦ (integral_map (hX n (j₁ n)) f.continuous.aestronglyMeasurable).symm
  have hT := TauCeti.isTightMeasureSet_range_of_tendsto hμX_tend
  exact hT.subset fun ρ hρ ↦ by
    obtain ⟨n, rfl⟩ := hρ
    exact ⟨n, rfl⟩

/-- **Sznitman's Propagation of Chaos (pairwise sufficiency in distribution)**: for a triangular
array `Xn n : Fin (m n) → Ω n → β` of tuple-exchangeable random elements on a Polish Borel space `β`
with `m n → ∞`, if a single pair `(Xn n (j₁ n), Xn n (j₂ n))` of eventually distinct coordinates
converges in distribution to `η ⊗ η`, then the empirical measure
`empiricalMeasureOfFintype (Xn n · ω)` converges in distribution to the deterministic measure `η`.
-/
theorem tendstoInDistribution_empiricalMeasure_of_pair
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {m : ℕ → ℕ} [∀ n, NeZero (m n)] (hm : Tendsto m atTop atTop)
    {β : Type*} [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    {Xn : (n : ℕ) → Fin (m n) → Ω n → β}
    {j₁ j₂ : (n : ℕ) → Fin (m n)}
    {η : ProbabilityMeasure β}
    (hX : ∀ n j, AEMeasurable (Xn n j) (μ n))
    (hexch : ∀ n, IsTupleExchangeable (Xn n) (μ n))
    (hne : ∀ᶠ n in atTop, j₁ n ≠ j₂ n)
    (hpair : TendstoInDistribution (fun n ω ↦ (Xn n (j₁ n) ω, Xn n (j₂ n) ω)) atTop
      (id : β × β → β × β) μ (η.prod η : Measure (β × β))) :
    TendstoInDistribution
      (fun n ω ↦ TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Xn n j ω))
      atTop (fun _ : Ω' ↦ η) μ μ' := by
  let L : (n : ℕ) → Ω n → ProbabilityMeasure β :=
    fun n ω ↦ TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Xn n j ω)
  have hL_ae : ∀ n, AEMeasurable (L n) (μ n) := fun n ↦
    TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp_aemeasurable
      (AEMeasurable.of_eval (hX n))
  have hTightL : IsTightMeasureSet (range fun n ↦ (μ n).map (L n)) :=
    isTightMeasureSet_empiricalMeasure_of_excluding hm (fun _ ↦ aemeasurable_const) hX
      (fun n ↦ isExchangeableExcluding_const_of_isTupleExchangeable (hexch n) (hX n) (j₂ n))
      hne (isTightMeasureSet_fst_of_pair hX hpair)
  let μs : ℕ → ProbabilityMeasure (ProbabilityMeasure β) := fun n ↦
    ⟨(μ n).map (L n), (Measure.isProbabilityMeasure_map_iff (hL_ae n)).mpr inferInstance⟩
  have hμs_tend : Tendsto μs atTop (𝓝 (diracProba η)) := by
    refine tendsto_probabilityMeasure_of_isTightMeasureSet_of_ultrafilter hTightL
      fun U Λ hU_le hΛ ↦ eq_diracProba_of_forall_integral_sub_sq_zero fun f ↦ ?_
    let ψf : ProbabilityMeasure β →ᵇ ℝ := bcfIntegralSub f (∫ y, f y ∂(η : Measure β))
    exact tendsto_nhds_unique
      ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hΛ) (ψf * ψf))
      ((tendsto_integral_empirical_sub_sq_zero hm hX hexch hne hpair f).mono_left hU_le)
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hL_ae aemeasurable_const]
  intro G
  have hG := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμs_tend) G
  have hG_lim : ∫ ν, G ν ∂(diracProba η).toMeasure = ∫ _ : Ω', G η ∂μ' := by
    have hd : (diracProba η).toMeasure = Measure.dirac η := rfl
    rw [hd, integral_dirac, integral_const, probReal_univ, one_smul]
  rw [hG_lim] at hG
  exact hG.congr fun n ↦ integral_map (hL_ae n) G.continuous.aestronglyMeasurable

/-- **Sznitman's Propagation of Chaos (pairwise sufficiency in probability)**: on a common
probability space `(Ω, P)` and a Polish metric Borel space `β`, pairwise convergence in distribution
`(Xn n (j₁ n), Xn n (j₂ n)) →ᵈ η ⊗ η` of a tuple-exchangeable array implies convergence in
probability of `empiricalMeasureOfFintype (Xn n · ω)` to `η` in the Lévy–Prokhorov metric. -/
theorem tendstoInMeasure_empiricalMeasure_of_pair
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ → ℕ} [∀ n, NeZero (m n)] (hm : Tendsto m atTop atTop)
    {β : Type*} [MetricSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    {Xn : (n : ℕ) → Fin (m n) → Ω → β}
    {j₁ j₂ : (n : ℕ) → Fin (m n)}
    {η : ProbabilityMeasure β}
    (hX : ∀ n j, AEMeasurable (Xn n j) P)
    (hexch : ∀ n, IsTupleExchangeable (Xn n) P)
    (hne : ∀ᶠ n in atTop, j₁ n ≠ j₂ n)
    (hpair : TendstoInDistribution (fun n ω ↦ (Xn n (j₁ n) ω, Xn n (j₂ n) ω)) atTop
      (id : β × β → β × β) (fun _ ↦ P) (η.prod η : Measure (β × β))) :
    TendstoInMeasure P
      (fun n ω ↦ LevyProkhorov.ofMeasure
        (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Xn n j ω)))
      atTop (fun _ ↦ LevyProkhorov.ofMeasure η) := by
  have hL_ae : ∀ n, AEMeasurable
      (fun ω ↦ TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Xn n j ω)) P := fun n ↦
    TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp_aemeasurable
      (AEMeasurable.of_eval (hX n))
  rw [tendstoInMeasure_levyProkhorov_iff_tendstoInDistribution_const hL_ae]
  exact tendstoInDistribution_empiricalMeasure_of_pair (Ω' := Ω) (μ' := P) hm hX hexch hne hpair

/-- **Sznitman's Propagation of Chaos (empirical-to-prefix marginal convergence)**: if `Xn n` is
tuple-exchangeable with `m n → ∞` and its empirical measure converges in distribution to a
deterministic probability measure `η`, then for every `r : ℕ` and any eventually injective tuple of
indices `k n : Fin r → Fin (m n)`, the `r`-marginal `(Xn n (k n j))_{j : Fin r}` converges in
distribution to the i.i.d. product law `η^{⊗ Fin r}`. -/
theorem tendstoInDistribution_prefix_of_empiricalMeasure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {m : ℕ → ℕ} [∀ n, NeZero (m n)] (hm : Tendsto m atTop atTop)
    {β : Type*} [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    {Xn : (n : ℕ) → Fin (m n) → Ω n → β}
    {η : ProbabilityMeasure β}
    (hX : ∀ n j, AEMeasurable (Xn n j) (μ n))
    (hexch : ∀ n, IsTupleExchangeable (Xn n) (μ n))
    (hemp : TendstoInDistribution
      (fun n ω ↦ TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Xn n j ω))
      atTop (fun _ : Ω' ↦ η) μ μ')
    {r : ℕ} {k : (n : ℕ) → Fin r → Fin (m n)}
    (hk : ∀ᶠ n in atTop, Function.Injective (k n)) :
    TendstoInDistribution (fun n ω (j : Fin r) ↦ Xn n (k n j) ω) atTop
      (id : (Fin r → β) → (Fin r → β)) μ
      ((ProbabilityMeasure.pi fun _ : Fin r ↦ η) : Measure (Fin r → β)) := by
  have hae_k : ∀ n, AEMeasurable (fun ω (j : Fin r) ↦ Xn n (k n j) ω) (μ n) := fun n ↦
    AEMeasurable.of_eval fun j ↦ hX n (k n j)
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hae_k aemeasurable_id]
  intro f
  let ψ : ProbabilityMeasure β →ᵇ ℝ :=
    ⟨⟨fun ν ↦ ∫ z, f z ∂((ProbabilityMeasure.pi fun _ : Fin r ↦ ν) : Measure (Fin r → β)),
        (ProbabilityMeasure.continuous_integral f).comp
          (ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ ↦ continuous_id))⟩,
      2 * ‖f‖,
      fun ν₁ ν₂ ↦ by
        have h1 := abs_integral_boundedContinuousFunction_le_norm
          ((ProbabilityMeasure.pi fun _ : Fin r ↦ ν₁) : Measure (Fin r → β)) f
        have h2 := abs_integral_boundedContinuousFunction_le_norm
          ((ProbabilityMeasure.pi fun _ : Fin r ↦ ν₂) : Measure (Fin r → β)) f
        rw [Real.dist_eq]
        linarith [abs_sub
          (∫ z, f z ∂((ProbabilityMeasure.pi fun _ : Fin r ↦ ν₁) : Measure (Fin r → β)))
          (∫ z, f z ∂((ProbabilityMeasure.pi fun _ : Fin r ↦ ν₂) : Measure (Fin r → β))), h1, h2]⟩
  have hψ_tend :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hemp.forall_aemeasurable hemp.aemeasurable_limit).mp hemp ψ
  have hψ_lim : ∫ _ : Ω', ψ η ∂μ' =
      ∫ z, f z ∂((ProbabilityMeasure.pi fun _ : Fin r ↦ η) : Measure (Fin r → β)) := by
    simp [ψ, probReal_univ]
  rw [hψ_lim] at hψ_tend
  have hdiff : ∀ᶠ n in atTop,
      |∫ ω, f (fun j ↦ Xn n (k n j) ω) ∂(μ n) -
        ∫ ω, ψ (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Xn n j ω)) ∂(μ n)| ≤
      2 * ‖f‖ * ((r * r : ℝ) / (m n : ℝ)) := by
    filter_upwards [hk] with n hkn_inj
    let U : Measure (Fin r → Fin (m n)) :=
      Measure.pi fun _ : Fin r ↦ uniformOn (Set.univ : Set (Fin (m n)))
    have hU_unif : U = uniformOn (Set.univ : Set (Fin r → Fin (m n))) := by
      dsimp only [U]
      rw [← uniformOn_pi, Set.pi_univ]
    have hU_prob : IsProbabilityMeasure U := by
      rw [hU_unif]
      infer_instance
    have hwr_int :
        ∫ ω, ψ (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Xn n j ω)) ∂(μ n) =
          ∫ idx, (∫ ω, f (fun j ↦ Xn n (idx j) ω) ∂(μ n)) ∂U := by
      have hpt (ω : Ω n) :
          ψ (TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Xn n j ω)) =
            ∫ idx, f (fun j ↦ Xn n (idx j) ω) ∂U := by
        change ∫ z, f z ∂((ProbabilityMeasure.pi fun _ : Fin r ↦
          TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Xn n j ω)).toMeasure) = _
        rw [TauCeti.Probability.pi_empiricalMeasureOfFintype_eq_map_uniformOn, ← hU_unif,
          integral_map (measurable_of_countable _).aemeasurable f.continuous.aestronglyMeasurable]
      simp_rw [hpt]
      have hprod_meas : AEStronglyMeasurable
          (fun p : Ω n × (Fin r → Fin (m n)) ↦ f (fun j ↦ Xn n (p.2 j) p.1))
          ((μ n).prod U) := by
        have hread : Measurable (fun p : (Fin (m n) → β) × (Fin r → Fin (m n)) ↦
            fun j : Fin r ↦ p.1 (p.2 j)) :=
          Measurable.of_eval fun j ↦
            (measurable_from_prod_countable_left (f := fun q : (Fin (m n) → β) × Fin (m n) ↦
              q.1 q.2) measurable_pi_apply).comp
              (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
        have h1 : AEMeasurable (fun p : Ω n × (Fin r → Fin (m n)) ↦
            (fun i ↦ Xn n i p.1, p.2)) ((μ n).prod U) :=
          ((AEMeasurable.of_eval (hX n)).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable
        exact f.continuous.aestronglyMeasurable.comp_aemeasurable (hread.comp_aemeasurable h1)
      have hprod_int : Integrable
          (fun p : Ω n × (Fin r → Fin (m n)) ↦ f (fun j ↦ Xn n (p.2 j) p.1))
          ((μ n).prod U) :=
        Integrable.of_bound hprod_meas ‖f‖ (ae_of_all _ fun _ ↦ f.norm_coe_le_norm _)
      exact integral_integral_swap hprod_int
    let c : ℝ := ∫ ω, f (fun j ↦ Xn n (k n j) ω) ∂(μ n)
    let g : (Fin r → Fin (m n)) → ℝ := fun idx ↦ ∫ ω, f (fun j ↦ Xn n (idx j) ω) ∂(μ n)
    have hg_eq (idx : Fin r → Fin (m n)) (hidx : Function.Injective idx) : g idx = c := by
      dsimp only [g, c]
      rw [← integral_map (AEMeasurable.of_eval fun j ↦ hX n (idx j))
          f.continuous.aestronglyMeasurable,
        ← integral_map (hae_k n) f.continuous.aestronglyMeasurable,
        (hexch n).map_comp_eq_of_injective (hX n) hidx hkn_inj]
    have hg_bound (idx : Fin r → Fin (m n)) : |g idx| ≤ ‖f‖ := by
      dsimp only [g]
      rw [← integral_map (AEMeasurable.of_eval fun j ↦ hX n (idx j))
        f.continuous.aestronglyMeasurable]
      have _ : IsProbabilityMeasure ((μ n).map (fun ω j ↦ Xn n (idx j) ω)) :=
        (Measure.isProbabilityMeasure_map_iff (AEMeasurable.of_eval fun j ↦ hX n (idx j))).mpr
          inferInstance
      exact abs_integral_boundedContinuousFunction_le_norm _ f
    have hc_bound : |c| ≤ ‖f‖ := hg_bound (k n)
    have hg_int : Integrable g U :=
      Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun idx ↦ by simpa only [Real.norm_eq_abs] using hg_bound idx)
    have hS_meas : MeasurableSet {idx : Fin r → Fin (m n) | ¬ Function.Injective idx} :=
      (Set.toFinite _).measurableSet
    rw [hwr_int, abs_sub_comm]
    change |∫ idx, g idx ∂U - c| ≤ 2 * ‖f‖ * ((r * r : ℝ) / (m n : ℝ))
    have hc_int : ∫ _ : Fin r → Fin (m n), c ∂U = c := by simp [probReal_univ]
    rw [← hc_int, ← integral_sub hg_int (integrable_const c), ← Real.norm_eq_abs]
    calc
      ‖∫ idx, (g idx - c) ∂U‖ ≤ ∫ idx, |g idx - c| ∂U := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun idx ↦ g idx - c)
      _ = ∫ idx in {idx | ¬ Function.Injective idx}, |g idx - c| ∂U +
            ∫ idx in {idx | ¬ Function.Injective idx}ᶜ, |g idx - c| ∂U :=
        (integral_add_compl hS_meas (hg_int.sub (integrable_const c)).norm).symm
      _ = ∫ idx in {idx | ¬ Function.Injective idx}, |g idx - c| ∂U := by
        have hzero : ∫ idx in {idx | ¬ Function.Injective idx}ᶜ, |g idx - c| ∂U = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun idx hidx ↦ ?_
          simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hidx
          simp [hg_eq idx hidx]
        rw [hzero, add_zero]
      _ ≤ ∫ _ in {idx | ¬ Function.Injective idx}, (2 * ‖f‖) ∂U := by
        refine setIntegral_mono_on (hg_int.sub (integrable_const c)).norm.integrableOn
          integrableOn_const hS_meas fun idx _ ↦ ?_
        linarith [abs_sub (g idx) c, hg_bound idx, hc_bound]
      _ = 2 * ‖f‖ * U.real {idx | ¬ Function.Injective idx} := by
        simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
          smul_eq_mul, mul_comm]
      _ ≤ 2 * ‖f‖ * ((r * r : ℝ) / (m n : ℝ)) := by
        gcongr
        have hM_law : U.map id =
            Measure.pi fun _ : Fin r ↦ uniformOn (Set.univ : Set (Fin (m n))) := by
          rw [Measure.map_id]
        exact measureReal_not_injective_le measurable_id.aemeasurable hM_law
  have herr_zero : Tendsto (fun n ↦ 2 * ‖f‖ * ((r * r : ℝ) / (m n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hm)).const_mul
      (2 * ‖f‖)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hψ_tend.sub herr_zero)
    (by simpa using hψ_tend.add herr_zero)
    (hdiff.mono fun n hn ↦ by linarith [(abs_sub_le_iff.mp hn).2])
    (hdiff.mono fun n hn ↦ by linarith [(abs_sub_le_iff.mp hn).1])

/-- **Sznitman's Propagation of Chaos (full equivalence)**: for a tuple-exchangeable triangular
array `Xn n : Fin (m n) → Ω n → β` on a Polish Borel space `β` with `m n → ∞`, convergence in
distribution of the empirical measure `empiricalMeasureOfFintype (Xn n · ω)` to a deterministic
probability measure `η` is equivalent to `r`-marginal convergence to `η^{⊗ Fin r}` for every `r : ℕ`
and every eventually injective tuple of indices `k n : Fin r → Fin (m n)`. -/
theorem tendstoInDistribution_empiricalMeasure_iff_forall_marginals
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {m : ℕ → ℕ} [∀ n, NeZero (m n)] (hm : Tendsto m atTop atTop)
    {β : Type*} [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    {Xn : (n : ℕ) → Fin (m n) → Ω n → β}
    {η : ProbabilityMeasure β}
    (hX : ∀ n j, AEMeasurable (Xn n j) (μ n))
    (hexch : ∀ n, IsTupleExchangeable (Xn n) (μ n)) :
    TendstoInDistribution
        (fun n ω ↦ TauCeti.Probability.empiricalMeasureOfFintype (fun j ↦ Xn n j ω))
        atTop (fun _ : Ω' ↦ η) μ μ' ↔
      ∀ (r : ℕ) (k : (n : ℕ) → Fin r → Fin (m n)),
        (∀ᶠ n in atTop, Function.Injective (k n)) →
          TendstoInDistribution (fun n ω (j : Fin r) ↦ Xn n (k n j) ω) atTop
            (id : (Fin r → β) → (Fin r → β)) μ
            ((ProbabilityMeasure.pi fun _ : Fin r ↦ η) : Measure (Fin r → β)) := by
  refine ⟨fun hemp r k hk ↦ tendstoInDistribution_prefix_of_empiricalMeasure hm hX hexch hemp hk,
    fun hall ↦ ?_⟩
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hm.eventually (eventually_ge_atTop 2))
  let j₁ : (n : ℕ) → Fin (m n) := fun n ↦ ⟨0, NeZero.pos (m n)⟩
  let j₂ : (n : ℕ) → Fin (m n) := fun n ↦
    if h : 2 ≤ m n then ⟨1, by omega⟩ else ⟨0, NeZero.pos (m n)⟩
  have hne : ∀ᶠ n in atTop, j₁ n ≠ j₂ n := by
    filter_upwards [eventually_ge_atTop N₂] with n hn heq
    have h2 : 2 ≤ m n := hN₂ n hn
    have hval := congrArg Fin.val heq
    simp [j₁, j₂, h2] at hval
  let k₂ : (n : ℕ) → Fin 2 → Fin (m n) := fun n a ↦ if a = 0 then j₁ n else j₂ n
  have hk₂_inj : ∀ᶠ n in atTop, Function.Injective (k₂ n) := by
    filter_upwards [hne] with n hn a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd (by simpa [k₂] using hab) hn
    · exact absurd (by simpa [k₂] using hab.symm) hn
    · rfl
  have hfin2 := hall 2 k₂ hk₂_inj
  let Φ : (Fin 2 → β) → β × β := fun z ↦ (z 0, z 1)
  have hΦ : Continuous Φ := (continuous_apply 0).prodMk (continuous_apply 1)
  have hpair0 := hfin2.continuous_comp hΦ
  have hmap_Φ : ((ProbabilityMeasure.pi fun _ : Fin 2 ↦ η) : Measure (Fin 2 → β)).map Φ =
      (η.prod η : Measure (β × β)) := by
    have heq_meas : (MeasurableEquiv.finTwoArrow : (Fin 2 → β) ≃ᵐ β × β).toFun = Φ := rfl
    rw [← heq_meas, ProbabilityMeasure.toMeasure_pi, ProbabilityMeasure.toMeasure_prod]
    exact MeasureTheory.measurePreserving_finTwoArrow (η : Measure β) |>.map_eq
  refine tendstoInDistribution_empiricalMeasure_of_pair hm hX hexch hne ?_
  refine ⟨fun n ↦ (hX n (j₁ n)).prodMk (hX n (j₂ n)), aemeasurable_id, ?_⟩
  have hlim_eq :
      (((ProbabilityMeasure.pi fun _ : Fin 2 ↦ η) : Measure (Fin 2 → β)).map
          (Φ ∘ id)).toProbabilityMeasure =
        ((η.prod η : Measure (β × β)).map id).toProbabilityMeasure := by
    rw [Measure.toProbabilityMeasure_inj]
    simpa [Measure.map_id] using hmap_Φ
  have hfun_eq : (fun n ↦ ((μ n).map (Φ ∘ fun ω j ↦ Xn n (k₂ n j) ω)).toProbabilityMeasure) =
      fun n ↦ ((μ n).map (fun ω ↦ (Xn n (j₁ n) ω, Xn n (j₂ n) ω))).toProbabilityMeasure := by
    funext n
    rw [Measure.toProbabilityMeasure_inj]
    rfl
  simpa only [hfun_eq, hlim_eq] using hpair0.tendsto

end ClassicalPropagationOfChaos

end PaperLib.ProbabilityTheory
