module

public import PaperLib.Probability.Coupling.MonotoneCoupling

import TauCeti.Probability.StochasticOrder.Basic
import TauCeti.Probability.StochasticOrder.Conditional
import TauCeti.Probability.StochasticOrder.Coupling
import TauCeti.Probability.StochasticOrder.Density
import TauCeti.Probability.StochasticOrder.Dispersive
import TauCeti.Probability.StochasticOrder.HazardRate
import TauCeti.Probability.StochasticOrder.Integral
import TauCeti.Probability.StochasticOrder.LikelihoodRatio
import TauCeti.Probability.StochasticOrder.Mixture
import TauCeti.Probability.StochasticOrder.Sequential
import TauCeti.Probability.StochasticOrder.UpperSets
import TauCeti.Probability.StochasticOrder.WeakLimit

/-!
# Real-Line Stochastic Dominance, Convolution Order, and Likelihood-Ratio Dominance

Building on `PaperLib.Probability.Coupling.MonotoneCoupling`, this module develops real-line
calculus for `IsStochasticallyDominated` (upper-tail characterizations, convolution, finite
independent products and coordinate sums, affine maps, mean ordering, a five-way `List.TFAE`
equivalence, and restricted-domain Markov kernel mixtures), convolution dominance
`IsConvolutionDominated` (preorder, independent-sum and affine calculus, implication to stochastic
dominance, independent nonnegative summand characterization, atom-at-zero rigidity, and additive
Markov kernel mixtures), likelihood-ratio dominance `IsLikelihoodRatioDominated` (ratio-monotonicity
criteria and unified density-to-stochastic-dominance theorem specializing to Lebesgue densities and
`ℕ`-PMFs), and concrete non-vacuity and separation witnesses (`≤_st ⇏ ≤_conv`).

## Main declarations

* `ProbabilityTheory.isStochasticallyDominated_iff_Ioi_le`,
  `ProbabilityTheory.isStochasticallyDominated_iff_Ici_le`,
  `ProbabilityTheory.IsStochasticallyDominated.conv`,
  `ProbabilityTheory.IsStochasticallyDominated.pi`,
  `ProbabilityTheory.IsStochasticallyDominated.map_sum_pi`,
  `ProbabilityTheory.IsStochasticallyDominated.map_add_const`,
  `ProbabilityTheory.IsStochasticallyDominated.map_const_mul`,
  `ProbabilityTheory.IsStochasticallyDominated.integral_id_le`,
  `ProbabilityTheory.tfae_isStochasticallyDominated_real_five`,
  `ProbabilityTheory.IsMonotoneCoupling.bind_of_monotoneOn`,
  `ProbabilityTheory.isStochasticallyDominated_bind_of_monotoneOn_upperSet`,
  `ProbabilityTheory.isStochasticallyDominated_bind_of_monotoneOn`
* `ProbabilityTheory.IsConvolutionDominated`,
  `ProbabilityTheory.IsConvolutionDominated.refl`,
  `ProbabilityTheory.IsConvolutionDominated.trans`,
  `ProbabilityTheory.IsConvolutionDominated.conv`,
  `ProbabilityTheory.IsConvolutionDominated.map_sum_pi`,
  `ProbabilityTheory.IsConvolutionDominated.isStochasticallyDominated`,
  `ProbabilityTheory.isConvolutionDominated_dirac_add`,
  `ProbabilityTheory.isConvolutionDominated_iff_exists_indepFun_add_nonneg`,
  `ProbabilityTheory.eq_of_isConvolutionDominated_of_atom_zero_eq`,
  `ProbabilityTheory.bind_conv_of_additive`,
  `ProbabilityTheory.IsConvolutionDominated.bind_of_additive`
* `ProbabilityTheory.IsLikelihoodRatioDominated`,
  `ProbabilityTheory.isLikelihoodRatioDominated_of_monotoneOn_div`,
  `ProbabilityTheory.IsLikelihoodRatioDominated.isStochasticallyDominated_withDensity`,
  `ProbabilityTheory.IsLikelihoodRatioDominated.isStochasticallyDominated_volume_withDensity`,
  `ProbabilityTheory.isStochasticallyDominated_map_cast_of_pmf_lr`
* `ProbabilityTheory.exists_ne_isConvolutionDominated`,
  `ProbabilityTheory.exists_isStochasticallyDominated_not_isConvolutionDominated`,
  `ProbabilityTheory.exists_ne_isLikelihoodRatioDominated`,
  `ProbabilityTheory.exists_not_isLikelihoodRatioDominated`
-/

public section

open MeasureTheory Set TauCeti
open scoped ENNReal BigOperators

namespace ProbabilityTheory

/-! ### Real-Line Calculus for First-Order Stochastic Dominance -/

section RealLineCalculus

private lemma ae_nonneg_of_measure_Iio_zero {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  have hset : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by ext x; simp
  rw [ae_iff, hset]
  exact hμ

private lemma measure_Iio_zero_conv_eq_zero {μ η : Measure ℝ} [SFinite η]
    (hμ : μ (Iio 0) = 0) (hη : η (Iio 0) = 0) : (μ ∗ η) (Iio 0) = 0 := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Iio]
  have hsub : (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Iio 0 ⊆ (Iio 0 ×ˢ univ) ∪ (univ ×ˢ Iio 0) := by
    intro p hp
    simp only [mem_preimage, mem_Iio, mem_union, mem_prod, mem_univ, and_true, true_and] at hp ⊢
    by_contra! hge
    linarith [hge.1, hge.2]
  exact measure_mono_null hsub <|
    measure_union_null (by simp [Measure.prod_prod, hμ]) (by simp [Measure.prod_prod, hη])

private lemma map_sum_pi_fin_zero (μ : Fin 0 → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.pi μ).map (fun x : Fin 0 → ℝ ↦ ∑ i, x i) = Measure.dirac 0 := by
  have hconst : (fun x : Fin 0 → ℝ ↦ ∑ i, x i) = fun _ ↦ (0 : ℝ) := by ext x; simp
  rw [hconst, Measure.map_const, measure_univ, one_smul]

private lemma map_sum_pi_fin_succ {n : ℕ} (μ : Fin (n + 1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.pi μ).map (fun x : Fin (n + 1) → ℝ ↦ ∑ i, x i) =
      μ 0 ∗ (Measure.pi fun i : Fin n ↦ μ i.succ).map (fun x ↦ ∑ i, x i) := by
  have hm_sum : Measurable (fun x : Fin n → ℝ ↦ ∑ i, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove μ 0).symm
  have hcomp :
      (fun x : Fin (n + 1) → ℝ ↦ ∑ i, x i) ∘ (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm =
        (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ Prod.map id (fun x : Fin n → ℝ ↦ ∑ i, x i) := by
    ext ⟨a, x⟩
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.sum_univ_succ]
  rw [← hmp.map_eq, Measure.map_map (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
    hmp.measurable, hcomp, ← Measure.map_map measurable_add (measurable_id.prodMap hm_sum),
    ← Measure.map_prod_map _ _ measurable_id hm_sum, Measure.map_id]
  rfl

private lemma map_sum_pi_congr {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (μ : ι₂ → Measure ℝ) [∀ i, SigmaFinite (μ i)] :
    (Measure.pi μ).map (fun x : ι₂ → ℝ ↦ ∑ i, x i) =
      (Measure.pi (μ ∘ e)).map (fun x : ι₁ → ℝ ↦ ∑ i, x i) := by
  have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun i : ι₂ ↦ μ i) e
  have hm₂ : Measurable (fun x : ι₂ → ℝ ↦ ∑ i, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  rw [← hmp.map_eq, Measure.map_map hm₂ hmp.measurable]
  congr 1
  ext x
  simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft]
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Equiv.piCongrLeft_apply_apply]

/-- For Borel probability measures `μ` and `ν` on `ℝ`, `IsStochasticallyDominated μ ν` holds if
and only if `μ (Ioi x) ≤ ν (Ioi x)` for every `x : ℝ`. -/
theorem isStochasticallyDominated_iff_Ioi_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsStochasticallyDominated μ ν ↔ ∀ x : ℝ, μ (Ioi x) ≤ ν (Ioi x) := by
  refine ⟨fun h x ↦ h.measure_upperSet_le measurableSet_Ioi (IsUpperSet.Ioi x), fun h ↦ ?_⟩
  rw [isStochasticallyDominated_iff_cdf_le]
  intro x
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top μ (Iic x)) ?_
  have h1 : ∀ m : Measure ℝ, IsProbabilityMeasure m → m (Iic x) + m (Ioi x) = 1 := fun m _ ↦ by
    rw [← compl_Iic, measure_add_measure_compl measurableSet_Iic, measure_univ]
  have hsum : ν (Iic x) + μ (Ioi x) ≤ μ (Iic x) + μ (Ioi x) :=
    (add_le_add_right (h x) _).trans_eq ((h1 ν ‹_›).trans (h1 μ ‹_›).symm)
  exact (ENNReal.add_le_add_iff_right (measure_ne_top μ (Ioi x))).1 hsum

/-- For Borel probability measures `μ` and `ν` on `ℝ`, `IsStochasticallyDominated μ ν` holds if
and only if `μ (Ici x) ≤ ν (Ici x)` for every `x : ℝ`. -/
theorem isStochasticallyDominated_iff_Ici_le (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsStochasticallyDominated μ ν ↔ ∀ x : ℝ, μ (Ici x) ≤ ν (Ici x) := by
  refine ⟨fun h x ↦ h.measure_upperSet_le measurableSet_Ici (IsUpperSet.Ici x), fun h ↦ ?_⟩
  rw [isStochasticallyDominated_iff_Ioi_le]
  intro x
  have hU : Ioi x = ⋃ n : ℕ, Ici (x + 1 / ((n : ℝ) + 1)) := by
    ext y
    simp only [mem_Ioi, mem_iUnion, mem_Ici]
    refine ⟨fun hxy ↦ ?_, fun ⟨n, hn⟩ ↦
      (lt_add_of_pos_right x (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).trans_le hn⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hxy)
    exact ⟨n, by linarith⟩
  have hmono : Monotone fun n : ℕ ↦ Ici (x + 1 / ((n : ℝ) + 1)) := fun m n hmn ↦
    Ici_subset_Ici.2 (add_le_add_right
      (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1) (by gcongr)) x)
  rw [hU, hmono.measure_iUnion, hmono.measure_iUnion]
  exact iSup_mono fun n ↦ h (x + 1 / ((n : ℝ) + 1))

/-- Every Borel probability measure `η` on `ℝ` supported on `[0, ∞)` (`η (Iio 0) = 0`)
stochastically dominates `Measure.dirac 0`. -/
theorem isStochasticallyDominated_dirac_zero_of_Iio_zero {η : Measure ℝ}
    [IsProbabilityMeasure η] (hη : η (Iio 0) = 0) :
    IsStochasticallyDominated (Measure.dirac 0) η := by
  rw [isStochasticallyDominated_iff_cdf_le]
  intro x
  by_cases hx : 0 ≤ x
  · rw [cdf_eq_real (Measure.dirac 0), measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
      indicator_of_mem (mem_Iic.2 hx), Pi.one_apply, ENNReal.toReal_one]
    exact cdf_le_one η x
  · rw [cdf_eq_real, measureReal_def,
      measure_mono_null (Iic_subset_Iio.2 (not_le.1 hx)) hη, ENNReal.toReal_zero]
    exact cdf_nonneg (Measure.dirac 0) x

/-- Convolution preserves first-order stochastic dominance for Borel probability measures on `ℝ`. -/
protected theorem IsStochasticallyDominated.conv {μ₁ ν₁ μ₂ ν₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : IsStochasticallyDominated μ₁ ν₁) (h₂ : IsStochasticallyDominated μ₂ ν₂) :
    IsStochasticallyDominated (μ₁ ∗ μ₂) (ν₁ ∗ ν₂) := by
  let _ : IsProbabilityMeasure ν₁ := h₁.isProbabilityMeasure_right
  let _ : IsProbabilityMeasure ν₂ := h₂.isProbabilityMeasure_right
  rw [isStochasticallyDominated_iff_cdf_le] at h₁ h₂ ⊢
  exact Measure.cdf_conv_le_cdf_conv h₁ h₂

private lemma map_add_const_neg (μ : Measure ℝ) (c : ℝ) :
    (μ.map (· + c)).map (· + -c) = μ := by
  rw [Measure.map_map (measurable_add_const (-c)) (measurable_add_const c),
    show ((· + -c) ∘ (· + c) : ℝ → ℝ) = id from funext fun x ↦ add_neg_cancel_right x c,
    Measure.map_id]

/-- Finite products of independent Borel probability measures on `ℝ` preserve first-order
stochastic dominance with respect to the coordinatewise order on `ι → ℝ`. -/
protected theorem IsStochasticallyDominated.pi {ι : Type*} [Fintype ι] {μ ν : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (h : ∀ i, IsStochasticallyDominated (μ i) (ν i)) :
    IsStochasticallyDominated (Measure.pi μ) (Measure.pi ν) := by
  let _ : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ (h i).isProbabilityMeasure_right
  choose π hπ using fun i ↦
    (exists_isMonotoneCoupling_iff_isStochasticallyDominated_real (μ i) (ν i)).2 (h i)
  let _ : ∀ i, IsProbabilityMeasure (π i) := fun i ↦ (hπ i).isCoupling.isProbabilityMeasure
  let P : Measure (ι → ℝ × ℝ) := Measure.pi π
  let φ : (ι → ℝ × ℝ) → (ι → ℝ) × (ι → ℝ) := fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)
  have hφ : Measurable φ :=
    (measurable_pi_iff.2 fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.2 fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  have hcoupl : IsMonotoneCoupling (P.map φ) (Measure.pi μ) (Measure.pi ν) := by
    refine isMonotoneCoupling_iff.2 ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hφ]
      exact (MeasureTheory.measurePreserving_pi π μ
        fun i ↦ (hπ i).isCoupling.measurePreserving_fst).map_eq
    · rw [Measure.snd, Measure.map_map measurable_snd hφ]
      exact (MeasureTheory.measurePreserving_pi π ν
        fun i ↦ (hπ i).isCoupling.measurePreserving_snd).map_eq
    · have hmeas_le : MeasurableSet {p : (ι → ℝ) × (ι → ℝ) | p.1 ≤ p.2} := by
        rw [show {p : (ι → ℝ) × (ι → ℝ) | p.1 ≤ p.2} =
            ⋂ i : ι, {p : (ι → ℝ) × (ι → ℝ) | p.1 i ≤ p.2 i} by ext p; simp [Pi.le_def]]
        exact MeasurableSet.iInter fun i ↦
          measurableSet_le ((measurable_pi_apply i).comp measurable_fst)
            ((measurable_pi_apply i).comp measurable_snd)
      rw [ae_map_iff hφ.aemeasurable hmeas_le]
      have hae_coord : ∀ i : ι, ∀ᵐ z ∂P, (z i).1 ≤ (z i).2 := fun i ↦ by
        have heval := MeasureTheory.measurePreserving_eval π i
        exact (ae_map_iff heval.measurable.aemeasurable
          (measurableSet_le measurable_fst measurable_snd)).1 (heval.map_eq ▸ (hπ i).ae_le)
      filter_upwards [ae_all_iff.2 hae_coord] with z hz i using hz i
  exact hcoupl.isStochasticallyDominated

/-- Coordinate sums of finite products of independent Borel probability measures on `ℝ` preserve
first-order stochastic dominance. -/
protected theorem IsStochasticallyDominated.map_sum_pi {ι : Type*} [Fintype ι]
    {μ ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∀ i, IsStochasticallyDominated (μ i) (ν i)) :
    IsStochasticallyDominated ((Measure.pi μ).map fun x ↦ ∑ i, x i)
      ((Measure.pi ν).map fun x ↦ ∑ i, x i) :=
  (IsStochasticallyDominated.pi h).map
    (fun _ _ hxy ↦ Finset.sum_le_sum fun i _ ↦ hxy i)
    (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)

/-- Translation preserves first-order stochastic dominance on `ℝ`. -/
protected theorem IsStochasticallyDominated.map_add_const {μ ν : Measure ℝ}
    (h : IsStochasticallyDominated μ ν) (c : ℝ) :
    IsStochasticallyDominated (μ.map (· + c)) (ν.map (· + c)) :=
  h.map (fun _ _ hxy ↦ by linarith) (measurable_add_const c)

/-- Translation by a real constant is an order isomorphism for `IsStochasticallyDominated` on
`ℝ`. -/
theorem isStochasticallyDominated_map_add_const_iff {μ ν : Measure ℝ} (c : ℝ) :
    IsStochasticallyDominated (μ.map (· + c)) (ν.map (· + c)) ↔ IsStochasticallyDominated μ ν :=
  ⟨fun h ↦ by simpa only [map_add_const_neg] using h.map_add_const (-c),
    fun h ↦ h.map_add_const c⟩

/-- Nonnegative scalar multiplication preserves first-order stochastic dominance on `ℝ`. -/
protected theorem IsStochasticallyDominated.map_const_mul {μ ν : Measure ℝ}
    (h : IsStochasticallyDominated μ ν) {c : ℝ} (hc : 0 ≤ c) :
    IsStochasticallyDominated (μ.map (c * ·)) (ν.map (c * ·)) :=
  h.map (fun _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy hc) (measurable_const_mul c)

/-- First-order stochastic dominance of integrable finite measures on `ℝ` implies ordering of
expectations: `∫ x, x ∂μ ≤ ∫ x, x ∂ν`. -/
theorem IsStochasticallyDominated.integral_id_le {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    (h : IsStochasticallyDominated μ ν) (hμ : Integrable id μ) (hν : Integrable id ν) :
    ∫ x, x ∂μ ≤ ∫ x, x ∂ν :=
  h.integral_le_of_monotone monotone_id measurable_id hμ hν

/-- **Five-way equivalence of first-order stochastic dominance on `ℝ`.** For Borel probability
measures `μ` and `ν` on `ℝ`, upper-set stochastic dominance, closed upper-tail inequalities
`μ [x, ∞) ≤ ν [x, ∞)`, Bochner expectation inequalities for all monotone measurable integrable
functions, existence of a monotone coupling on `ℝ × ℝ`, and existence of almost-surely ordered
random variables on a common probability space are all equivalent. -/
theorem tfae_isStochasticallyDominated_real_five (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    [IsStochasticallyDominated μ ν,
      ∀ x : ℝ, μ (Ici x) ≤ ν (Ici x),
      ∀ f : ℝ → ℝ, Monotone f → Measurable f → Integrable f μ → Integrable f ν →
        ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν,
      ∃ π : Measure (ℝ × ℝ), IsMonotoneCoupling π μ ν,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ ∃ X Y : Ω → ℝ,
          Measurable X ∧ Measurable Y ∧ P.map X = μ ∧ P.map Y = ν ∧
          ∀ᵐ ω ∂P, X ω ≤ Y ω].TFAE := by
  tfae_have 1 ↔ 2 := isStochasticallyDominated_iff_Ici_le μ ν
  tfae_have 1 ↔ 3 := by
    rw [isStochasticallyDominated_iff_forall_integral_le_of_isFiniteMeasure]
    simp [measure_univ]
  tfae_have 1 ↔ 4 := (exists_isMonotoneCoupling_iff_isStochasticallyDominated_real μ ν).symm
  tfae_have 4 → 5 := by
    rintro ⟨π, hπ⟩
    exact ⟨ℝ × ℝ, inferInstance, π, hπ.isCoupling.isProbabilityMeasure, Prod.fst, Prod.snd,
      measurable_fst, measurable_snd, hπ.isCoupling.measurePreserving_fst.map_eq,
      hπ.isCoupling.measurePreserving_snd.map_eq, hπ.ae_le⟩
  tfae_have 5 → 4 := by
    rintro ⟨Ω, _, P, _, X, Y, hX, hY, hmapX, hmapY, hle⟩
    refine ⟨P.map fun ω ↦ (X ω, Y ω), isMonotoneCoupling_iff.2 ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rw [Measure.fst, Measure.map_map measurable_fst (hX.prodMk hY)]
      exact hmapX
    · rw [Measure.snd, Measure.map_map measurable_snd (hX.prodMk hY)]
      exact hmapY
    · rw [ae_map_iff (hX.prodMk hY).aemeasurable (measurableSet_le measurable_fst measurable_snd)]
      exact hle
  tfae_finish

end RealLineCalculus

/-! ### Restricted-Domain Kernel Mixtures -/

section RestrictedKernelMixtures

variable {E F : Type*} [MeasurableSpace E] [Preorder E] [MeasurableSpace F] [Preorder F]

/-- Pushing a monotone coupling `π` of `μ` and `ν` (concentrated on a measurable set `S`) through
a Markov kernel `κ` that is stochastically monotone on `S` yields
`IsStochasticallyDominated (μ.bind κ) (ν.bind κ)` (equivalently
`IsStochasticallyDominated (κ ∘ₘ μ) (κ ∘ₘ ν)`). -/
theorem IsMonotoneCoupling.bind_of_monotoneOn {π : Measure (E × E)} {μ ν : Measure E}
    (hπ : IsMonotoneCoupling π μ ν) {κ : Kernel E F} [IsMarkovKernel κ] {S : Set E}
    (hS : MeasurableSet S) (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0)
    (hκ : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → IsStochasticallyDominated (κ x) (κ y)) :
    IsStochasticallyDominated (μ.bind κ) (ν.bind κ) := by
  refine isStochasticallyDominated_iff.2 ⟨?_, fun V hV_meas hV_upper ↦ ?_⟩
  · rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable,
      Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
    simp only [measure_univ, lintegral_one, hπ.isCoupling.measure_univ_eq]
  · rw [Measure.bind_apply hV_meas κ.aemeasurable, Measure.bind_apply hV_meas κ.aemeasurable,
      ← hπ.isCoupling.measurePreserving_fst.map_eq, ← hπ.isCoupling.measurePreserving_snd.map_eq,
      lintegral_map (κ.measurable_coe hV_meas) measurable_fst,
      lintegral_map (κ.measurable_coe hV_meas) measurable_snd]
    have hae₁ : ∀ᵐ z ∂π, z.1 ∈ S := by
      have hset : {z : E × E | z.1 ∉ S} = Sᶜ ×ˢ univ := by ext z; simp
      rw [ae_iff, hset, hπ.isCoupling.measure_prod_univ hS.compl, hμS]
    have hae₂ : ∀ᵐ z ∂π, z.2 ∈ S := by
      have hset : {z : E × E | z.2 ∉ S} = univ ×ˢ Sᶜ := by ext z; simp
      rw [ae_iff, hset, hπ.isCoupling.measure_univ_prod hS.compl, hνS]
    refine lintegral_mono_ae ?_
    filter_upwards [hae₁, hae₂, hπ.ae_le] with z hz₁ hz₂ hle
    exact (hκ z.1 hz₁ z.2 hz₂ hle).measure_upperSet_le hV_meas hV_upper

/-- On an arbitrary preordered measurable space `E`, if `μ` and `ν` are concentrated on a
measurable upper set `S`, satisfy `IsStochasticallyDominated μ ν`, and `κ : Kernel E F` is a
Markov kernel stochastically monotone on `S`, then
`IsStochasticallyDominated (μ.bind κ) (ν.bind κ)` (equivalently `κ ∘ₘ μ` and `κ ∘ₘ ν`). -/
theorem isStochasticallyDominated_bind_of_monotoneOn_upperSet {μ ν : Measure E}
    (hμν : IsStochasticallyDominated μ ν) {κ : Kernel E F} [IsMarkovKernel κ] {S : Set E}
    (hS_meas : MeasurableSet S) (hS_upper : IsUpperSet S) (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0)
    (hκ : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → IsStochasticallyDominated (κ x) (κ y)) :
    IsStochasticallyDominated (μ.bind κ) (ν.bind κ) := by
  refine isStochasticallyDominated_iff.2 ⟨?_, fun V hV_meas hV_upper ↦ ?_⟩
  · rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable,
      Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
    simp only [measure_univ, lintegral_one, hμν.measure_univ_eq]
  · rw [Measure.bind_apply hV_meas κ.aemeasurable, Measure.bind_apply hV_meas κ.aemeasurable]
    let f : E → ℝ≥0∞ := S.indicator fun x ↦ κ x V
    have hf_meas : Measurable f := (κ.measurable_coe hV_meas).indicator hS_meas
    have hf_mono : Monotone f := fun x y hxy ↦ by
      by_cases hx : x ∈ S
      · have hy : y ∈ S := hS_upper hxy hx
        simpa only [f, indicator_of_mem hx, indicator_of_mem hy] using
          (hκ x hx y hy hxy).measure_upperSet_le hV_meas hV_upper
      · simp only [f, indicator_of_notMem hx, zero_le]
    have hμ_eq : ∫⁻ x, κ x V ∂μ = ∫⁻ x, f x ∂μ :=
      lintegral_congr_ae (by filter_upwards [ae_iff.2 hμS] with x hx; simp [f, hx])
    have hν_eq : ∫⁻ y, κ y V ∂ν = ∫⁻ y, f y ∂ν :=
      lintegral_congr_ae (by filter_upwards [ae_iff.2 hνS] with y hy; simp [f, hy])
    rw [hμ_eq, hν_eq]
    exact hμν.lintegral_le_of_monotone hf_mono hf_meas

/-- **Restricted-domain kernel mixture preservation on `ℝ`.** If `μ` and `ν` are finite Borel
measures on `ℝ` concentrated on an arbitrary measurable set `S : Set ℝ` (`μ Sᶜ = 0`, `ν Sᶜ = 0`)
with `IsStochasticallyDominated μ ν`, and `κ : Kernel ℝ F` is a Markov kernel stochastically
monotone on `S`, then `IsStochasticallyDominated (μ.bind κ) (ν.bind κ)` (equivalently
`IsStochasticallyDominated (κ ∘ₘ μ) (κ ∘ₘ ν)`). -/
theorem isStochasticallyDominated_bind_of_monotoneOn {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    (hμν : IsStochasticallyDominated μ ν) {κ : Kernel ℝ F} [IsMarkovKernel κ] {S : Set ℝ}
    (hS : MeasurableSet S) (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0)
    (hκ : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → IsStochasticallyDominated (κ x) (κ y)) :
    IsStochasticallyDominated (μ.bind κ) (ν.bind κ) := by
  let _ : IsFiniteMeasure ν := hμν.isFiniteMeasure_right
  set m : ℝ≥0∞ := μ univ
  have hm_top : m ≠ ⊤ := measure_ne_top μ univ
  rcases eq_or_ne m 0 with hm0 | hm0
  · have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.1 hm0
    have hν0 : ν = 0 := Measure.measure_univ_eq_zero.1 (hμν.measure_univ_eq.symm.trans hm0)
    rw [hμ0, hν0, Measure.bind_zero_left]
    exact IsStochasticallyDominated.refl 0
  · let μ₀ : Measure ℝ := m⁻¹ • μ
    let ν₀ : Measure ℝ := m⁻¹ • ν
    have hinv : m⁻¹ * m = 1 := ENNReal.inv_mul_cancel hm0 hm_top
    let _ : IsProbabilityMeasure μ₀ := ⟨by simpa only [μ₀, smul_apply, smul_eq_mul] using hinv⟩
    let _ : IsProbabilityMeasure ν₀ :=
      ⟨by simpa only [ν₀, smul_apply, smul_eq_mul, ← hμν.measure_univ_eq] using hinv⟩
    obtain ⟨π₀, hπ₀⟩ := (exists_isMonotoneCoupling_iff_isStochasticallyDominated_real μ₀ ν₀).2
      (hμν.smul m⁻¹)
    have hmul : m * m⁻¹ = 1 := ENNReal.mul_inv_cancel hm0 hm_top
    have hπ : IsMonotoneCoupling (m • π₀) μ ν := by
      simpa only [μ₀, ν₀, smul_smul, hmul, one_smul] using hπ₀.smul m
    exact hπ.bind_of_monotoneOn hS hμS hνS hκ

end RestrictedKernelMixtures

/-! ### Convolution Order on the Real Line -/

section ConvolutionOrder

/-- A measure `μ` on `ℝ` is **convolution-dominated** by `ν` if there exists a Borel probability
measure `η` supported on `[0, ∞)` (`η (Iio 0) = 0`) such that `ν = μ ∗ η`. -/
def IsConvolutionDominated (μ ν : Measure ℝ) : Prop :=
  ∃ η : Measure ℝ, IsProbabilityMeasure η ∧ η (Iio 0) = 0 ∧ ν = μ ∗ η

/-- Definitional unfolding of `IsConvolutionDominated`. -/
theorem isConvolutionDominated_def (μ ν : Measure ℝ) :
    IsConvolutionDominated μ ν =
      (∃ η : Measure ℝ, IsProbabilityMeasure η ∧ η (Iio 0) = 0 ∧ ν = μ ∗ η) := by rfl

/-- Defining characterization of `IsConvolutionDominated`. -/
@[simp, grind =]
theorem isConvolutionDominated_iff {μ ν : Measure ℝ} :
    IsConvolutionDominated μ ν ↔
      ∃ η : Measure ℝ, IsProbabilityMeasure η ∧ η (Iio 0) = 0 ∧ ν = μ ∗ η := by rfl

/-- A measure convolution-dominating a probability measure is a probability measure. -/
theorem IsConvolutionDominated.isProbabilityMeasure_right {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (h : IsConvolutionDominated μ ν) : IsProbabilityMeasure ν := by
  obtain ⟨η, hη, _, rfl⟩ := h
  infer_instance

/-- Convolution dominance is reflexive for `SFinite` measures on `ℝ`. -/
@[simp high]
protected theorem IsConvolutionDominated.refl (μ : Measure ℝ) [SFinite μ] :
    IsConvolutionDominated μ μ :=
  ⟨Measure.dirac 0, inferInstance, by simp, (Measure.conv_dirac_zero μ).symm⟩

/-- Convolution dominance is transitive on `ℝ`. -/
protected theorem IsConvolutionDominated.trans {μ ν ρ : Measure ℝ}
    (h₁ : IsConvolutionDominated μ ν) (h₂ : IsConvolutionDominated ν ρ) :
    IsConvolutionDominated μ ρ := by
  obtain ⟨η₁, hη₁, hη₁0, rfl⟩ := h₁
  obtain ⟨η₂, hη₂, hη₂0, rfl⟩ := h₂
  exact ⟨η₁ ∗ η₂, inferInstance, measure_Iio_zero_conv_eq_zero hη₁0 hη₂0,
    Measure.conv_assoc μ η₁ η₂⟩

/-- Convolution preserves `IsConvolutionDominated` in both arguments. -/
protected theorem IsConvolutionDominated.conv {μ₁ ν₁ μ₂ ν₂ : Measure ℝ} [SFinite μ₂]
    (h₁ : IsConvolutionDominated μ₁ ν₁) (h₂ : IsConvolutionDominated μ₂ ν₂) :
    IsConvolutionDominated (μ₁ ∗ μ₂) (ν₁ ∗ ν₂) := by
  obtain ⟨η₁, hη₁, hη₁0, rfl⟩ := h₁
  obtain ⟨η₂, hη₂, hη₂0, rfl⟩ := h₂
  refine ⟨η₁ ∗ η₂, inferInstance, measure_Iio_zero_conv_eq_zero hη₁0 hη₂0, ?_⟩
  rw [Measure.conv_assoc, ← Measure.conv_assoc η₁ μ₂ η₂, Measure.conv_comm η₁ μ₂,
    Measure.conv_assoc μ₂ η₁ η₂, ← Measure.conv_assoc]

/-- Coordinate sums of finite products of independent Borel probability measures on `ℝ` preserve
convolution dominance. -/
protected theorem IsConvolutionDominated.map_sum_pi {ι : Type*} [Fintype ι]
    {μ ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∀ i, IsConvolutionDominated (μ i) (ν i)) :
    IsConvolutionDominated ((Measure.pi μ).map fun x ↦ ∑ i, x i)
      ((Measure.pi ν).map fun x ↦ ∑ i, x i) := by
  let _ : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ (h i).isProbabilityMeasure_right
  have hfin : ∀ (n : ℕ) (μ' ν' : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ' i)]
      [∀ i, IsProbabilityMeasure (ν' i)],
      (∀ i, IsConvolutionDominated (μ' i) (ν' i)) →
      IsConvolutionDominated ((Measure.pi μ').map fun x ↦ ∑ i, x i)
        ((Measure.pi ν').map fun x ↦ ∑ i, x i) := by
    intro n
    induction n with
    | zero =>
      intro μ' ν' _ _ _
      rw [map_sum_pi_fin_zero, map_sum_pi_fin_zero]
      exact IsConvolutionDominated.refl (Measure.dirac 0)
    | succ n ih =>
      intro μ' ν' _ _ h'
      rw [map_sum_pi_fin_succ, map_sum_pi_fin_succ]
      exact (h' 0).conv (ih (fun i ↦ μ' i.succ) (fun i ↦ ν' i.succ) fun i ↦ h' i.succ)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let _ : ∀ i, IsProbabilityMeasure ((μ ∘ e) i) :=
    fun i ↦ inferInstanceAs (IsProbabilityMeasure (μ (e i)))
  let _ : ∀ i, IsProbabilityMeasure ((ν ∘ e) i) :=
    fun i ↦ inferInstanceAs (IsProbabilityMeasure (ν (e i)))
  rw [map_sum_pi_congr e μ, map_sum_pi_congr e ν]
  exact hfin (Fintype.card ι) (μ ∘ e) (ν ∘ e) fun i ↦ h (e i)

/-- Adding a nonnegative deterministic shift `c ≥ 0` yields a convolution-dominating law:
`IsConvolutionDominated μ (μ.map (· + c))`. -/
theorem isConvolutionDominated_dirac_add {μ : Measure ℝ} [SFinite μ] {c : ℝ} (hc : 0 ≤ c) :
    IsConvolutionDominated μ (μ.map (· + c)) :=
  ⟨Measure.dirac c, inferInstance, by simp [not_lt.2 hc], (Measure.conv_dirac μ c).symm⟩

/-- Translation preserves convolution dominance on `ℝ`. -/
protected theorem IsConvolutionDominated.map_add_const {μ ν : Measure ℝ} [SFinite μ]
    (h : IsConvolutionDominated μ ν) (c : ℝ) :
    IsConvolutionDominated (μ.map (· + c)) (ν.map (· + c)) := by
  obtain ⟨η, hη, hη0, rfl⟩ := h
  refine ⟨η, hη, hη0, ?_⟩
  rw [← Measure.conv_dirac (μ ∗ η) c, Measure.conv_assoc, Measure.conv_comm η (Measure.dirac c),
    ← Measure.conv_assoc, Measure.conv_dirac μ c]

/-- Translation by a real constant is an order isomorphism for `IsConvolutionDominated` on `ℝ`. -/
theorem isConvolutionDominated_map_add_const_iff {μ ν : Measure ℝ} [SFinite μ] (c : ℝ) :
    IsConvolutionDominated (μ.map (· + c)) (ν.map (· + c)) ↔ IsConvolutionDominated μ ν :=
  ⟨fun h ↦ by simpa only [map_add_const_neg] using h.map_add_const (-c),
    fun h ↦ h.map_add_const c⟩

/-- Nonnegative scalar multiplication preserves convolution dominance on `ℝ`. -/
protected theorem IsConvolutionDominated.map_const_mul {μ ν : Measure ℝ}
    (h : IsConvolutionDominated μ ν) {c : ℝ} (hc : 0 ≤ c) :
    IsConvolutionDominated (μ.map (c * ·)) (ν.map (c * ·)) := by
  obtain ⟨η, hη, hη0, rfl⟩ := h
  have hprob : IsProbabilityMeasure (η.map (c * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul c).aemeasurable).2 inferInstance
  have h0 : (η.map (c * ·)) (Iio 0) = 0 := by
    rw [Measure.map_apply (measurable_const_mul c) measurableSet_Iio]
    refine measure_mono_null (fun x hx ↦ ?_) hη0
    simp only [mem_preimage, mem_Iio] at hx ⊢
    by_contra! hx0
    exact not_lt_of_ge (mul_nonneg hc hx0) hx
  refine ⟨η.map (c * ·), hprob, h0, ?_⟩
  simpa only [AddMonoidHom.coe_mulLeft] using
    Measure.map_conv_addMonoidHom (μ := μ) (ν := η) (AddMonoidHom.mulLeft c)
      (measurable_const_mul c)

/-- **Convolution dominance implies first-order stochastic dominance.** For a Borel probability
measure `μ` on `ℝ`, `IsConvolutionDominated μ ν` implies `IsStochasticallyDominated μ ν`. -/
theorem IsConvolutionDominated.isStochasticallyDominated {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (h : IsConvolutionDominated μ ν) :
    IsStochasticallyDominated μ ν := by
  obtain ⟨η, hη, hη0, rfl⟩ := h
  simpa only [Measure.conv_dirac_zero] using
    (IsStochasticallyDominated.refl μ).conv (isStochasticallyDominated_dirac_zero_of_Iio_zero hη0)

/-- If `X` and `Z` are independent measurable real random variables on a probability space with
`Z ≥ 0` almost everywhere, then the law of `X` is convolution-dominated by the law of `X + Z`. -/
theorem isConvolutionDominated_of_indepFun_add_ae_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hind : IndepFun X Z P) (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω) :
    IsConvolutionDominated (P.map X) (P.map (X + Z)) := by
  have hprobZ : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  have hZ_Iio : (P.map Z) (Iio 0) = 0 := by
    rw [Measure.map_apply hZ measurableSet_Iio]
    exact measure_mono_null (fun _ hω ↦ not_le.2 hω) (ae_iff.1 hZ0)
  refine ⟨P.map Z, hprobZ, hZ_Iio, ?_⟩
  rw [Measure.conv, ← hind.map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable,
    Measure.map_map measurable_add (hX.prodMk hZ)]
  rfl

/-- **Random-variable characterization of convolution dominance.** For Borel probability measures
`μ` and `ν` on `ℝ`, `IsConvolutionDominated μ ν` holds if and only if there exist a probability
space `(Ω, P)` and independent measurable random variables `X, Z : Ω → ℝ` with `Z ≥ 0` pointwise
such that `P.map X = μ` and `P.map (X + Z) = ν`. -/
theorem isConvolutionDominated_iff_exists_indepFun_add_nonneg {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] :
    IsConvolutionDominated μ ν ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
        IsProbabilityMeasure P ∧ ∃ X Z : Ω → ℝ,
          Measurable X ∧ Measurable Z ∧ IndepFun X Z P ∧ (∀ ω, 0 ≤ Z ω) ∧
          P.map X = μ ∧ P.map (X + Z) = ν := by
  refine ⟨?_, ?_⟩
  · rintro ⟨η, hη, hη0, rfl⟩
    let P : Measure (ℝ × ℝ) := μ.prod η
    let X : ℝ × ℝ → ℝ := Prod.fst
    let Z : ℝ × ℝ → ℝ := fun z ↦ max z.2 0
    have hZ_ae : Z =ᵐ[P] Prod.snd := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (t := univ ×ˢ Iio 0) (fun z hz ↦ ?_)
        (by simp [P, Measure.prod_prod, hη0])
      simp only [mem_prod, mem_univ, mem_Iio, true_and]
      by_contra! hle
      exact hz (max_eq_left hle)
    refine ⟨ℝ × ℝ, inferInstance, P, inferInstance, X, Z, measurable_fst,
      measurable_snd.max measurable_const,
      indepFun_prod measurable_id (measurable_id.max measurable_const),
      fun z ↦ le_max_right z.2 0, by simp [P, X, Measure.map_fst_prod], ?_⟩
    exact Measure.map_congr (by filter_upwards [hZ_ae] with z hz; simp [X, hz])
  · rintro ⟨Ω, _, P, _, X, Z, hX, hZ, hind, hZ0, rfl, rfl⟩
    exact isConvolutionDominated_of_indepFun_add_ae_nonneg hX hZ hind (.of_forall hZ0)

/-- **Atom-at-zero rigidity for convolution dominance.** If `μ` is a Borel probability measure on
`ℝ` supported on `[0, ∞)` (`μ (Iio 0) = 0`) and `ν` satisfies `IsConvolutionDominated μ ν`,
`μ {0} = ν {0}`, and `μ {0} ≠ 0`, then `μ = ν`. -/
theorem eq_of_isConvolutionDominated_of_atom_zero_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ0 : μ (Iio 0) = 0)
    (hconv : IsConvolutionDominated μ ν) (hatom : μ {0} = ν {0}) (hne : μ {0} ≠ 0) :
    μ = ν := by
  obtain ⟨η, hη, hη0, rfl⟩ := hconv
  have hzero : (μ ∗ η) {0} = μ {0} * η {0} := by
    rw [Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton 0),
      ← Measure.prod_prod]
    refine measure_congr ?_
    have hae₁ : ∀ᵐ p ∂(μ.prod η), 0 ≤ p.1 := by
      rw [ae_iff, show {p : ℝ × ℝ | ¬ 0 ≤ p.1} = Iio 0 ×ˢ univ by ext p; simp]
      simp [Measure.prod_prod, hμ0]
    have hae₂ : ∀ᵐ p ∂(μ.prod η), 0 ≤ p.2 := by
      rw [ae_iff, show {p : ℝ × ℝ | ¬ 0 ≤ p.2} = univ ×ˢ Iio 0 by ext p; simp]
      simp [Measure.prod_prod, hη0]
    filter_upwards [hae₁, hae₂] with p hp₁ hp₂
    simp only [mem_preimage, mem_singleton_iff, mem_prod]
    exact ⟨fun hsum ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩
  have heq_mul : μ {0} * 1 = μ {0} * η {0} :=
    calc μ {0} * 1 = μ {0} := mul_one _
      _ = (μ ∗ η) {0} := hatom
      _ = μ {0} * η {0} := hzero
  have hη_atom : η {0} = 1 :=
    ((ENNReal.mul_right_inj hne (measure_ne_top μ {0})).1 heq_mul).symm
  have hη_compl : η ({0}ᶜ) = 0 := (prob_compl_eq_zero_iff (measurableSet_singleton 0)).2 hη_atom
  have hη_dirac : η = Measure.dirac 0 := by
    ext s hs
    rw [Measure.dirac_apply' 0 hs]
    by_cases h0 : (0 : ℝ) ∈ s
    · rw [indicator_of_mem h0, Pi.one_apply]
      exact le_antisymm prob_le_one (hη_atom ▸ measure_mono (singleton_subset_iff.2 h0))
    · rw [indicator_of_notMem h0]
      exact measure_mono_null (subset_compl_singleton_iff.2 h0) hη_compl
  rw [hη_dirac, Measure.conv_dirac_zero]

/-- **Convolution factorization for additive Markov kernels on `[0, ∞)`.** If `κ : Kernel ℝ ℝ` is
a Markov kernel satisfying `κ (x + z) = κ x ∗ κ z` for all `x, z ≥ 0`, and `μ, η` are measures on
`ℝ` with `SFinite η`, `μ (Iio 0) = 0`, and `η (Iio 0) = 0`, then
`(μ ∗ η).bind κ = (μ.bind κ) ∗ (η.bind κ)` (equivalently
`κ ∘ₘ (μ ∗ η) = (κ ∘ₘ μ) ∗ (κ ∘ₘ η)`). -/
theorem bind_conv_of_additive {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    (hadd : ∀ ⦃x z : ℝ⦄, 0 ≤ x → 0 ≤ z → κ (x + z) = κ x ∗ κ z)
    {μ η : Measure ℝ} [SFinite η] (hμ0 : μ (Iio 0) = 0) (hη0 : η (Iio 0) = 0) :
    (μ ∗ η).bind κ = (μ.bind κ) ∗ (η.bind κ) := by
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable, Measure.lintegral_conv (κ.measurable_coe hs)]
  have hinner : ∀ᵐ x ∂μ, ∀ᵐ z ∂η, κ (x + z) s = (κ x ∗ κ z) s := by
    filter_upwards [ae_nonneg_of_measure_Iio_zero hμ0] with x hx
    filter_upwards [ae_nonneg_of_measure_Iio_zero hη0] with z hz
    rw [hadd hx hz]
  rw [lintegral_congr_ae (by filter_upwards [hinner] with x hx using lintegral_congr_ae hx)]
  have hm_ind : Measurable fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (p.1 + p.2) :=
    (measurable_one.indicator hs).comp measurable_add
  have hconv_eval : ∀ x z : ℝ, (κ x ∗ κ z) s =
      ∫⁻ u, ∫⁻ v, s.indicator 1 (u + v) ∂(κ z) ∂(κ x) := fun x z ↦ by
    rw [← lintegral_indicator_one hs, Measure.lintegral_conv (measurable_one.indicator hs)]
  simp_rw [hconv_eval]
  have hm_z : Measurable fun p : ℝ × ℝ ↦
      ∫⁻ v, s.indicator (1 : ℝ → ℝ≥0∞) (p.2 + v) ∂(κ p.1) := by
    have hm_pair : Measurable fun q : (ℝ × ℝ) × ℝ ↦
        s.indicator (1 : ℝ → ℝ≥0∞) (q.1.2 + q.2) :=
      (measurable_one.indicator hs).comp (measurable_fst.snd.add measurable_snd)
    simpa [Kernel.comap_apply] using
      Measurable.lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst) hm_pair
  simp_rw [fun x : ℝ ↦ lintegral_lintegral_swap (μ := η) (ν := κ x)
    (f := fun z u ↦ ∫⁻ v, s.indicator (1 : ℝ → ℝ≥0∞) (u + v) ∂(κ z)) hm_z.aemeasurable]
  have hbind_η : ∀ u : ℝ,
      ∫⁻ z, ∫⁻ v, s.indicator (1 : ℝ → ℝ≥0∞) (u + v) ∂(κ z) ∂η =
      ∫⁻ v, s.indicator (1 : ℝ → ℝ≥0∞) (u + v) ∂(η.bind κ) := fun u ↦
    (Measure.lintegral_bind κ.aemeasurable
      ((measurable_one.indicator hs).comp (measurable_const_add u)).aemeasurable).symm
  simp_rw [hbind_η]
  have hm_u : Measurable fun u : ℝ ↦ ∫⁻ v, s.indicator (1 : ℝ → ℝ≥0∞) (u + v) ∂(η.bind κ) :=
    Measurable.lintegral_prod_right' hm_ind
  rw [← Measure.lintegral_bind κ.aemeasurable hm_u.aemeasurable,
    ← Measure.lintegral_conv (measurable_one.indicator hs), lintegral_indicator_one hs]

/-- **Mixture preservation of convolution dominance under additive Markov kernels.** If
`κ : Kernel ℝ ℝ` is a Markov kernel satisfying `κ (x + z) = κ x ∗ κ z` for all `x, z ≥ 0` and
`κ z (Iio 0) = 0` for all `z ≥ 0`, and `IsConvolutionDominated μ ν` with `μ (Iio 0) = 0`, then
`IsConvolutionDominated (μ.bind κ) (ν.bind κ)` (equivalently
`IsConvolutionDominated (κ ∘ₘ μ) (κ ∘ₘ ν)`). -/
theorem IsConvolutionDominated.bind_of_additive {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    (hadd : ∀ ⦃x z : ℝ⦄, 0 ≤ x → 0 ≤ z → κ (x + z) = κ x ∗ κ z)
    (hsupp : ∀ ⦃z : ℝ⦄, 0 ≤ z → κ z (Iio 0) = 0)
    {μ ν : Measure ℝ} (hμ0 : μ (Iio 0) = 0) (hconv : IsConvolutionDominated μ ν) :
    IsConvolutionDominated (μ.bind κ) (ν.bind κ) := by
  obtain ⟨η, hη, hη0, rfl⟩ := hconv
  have hη_bind_0 : (η.bind κ) (Iio 0) = 0 := by
    rw [Measure.bind_apply measurableSet_Iio κ.aemeasurable]
    have hae : ∀ᵐ z ∂η, κ z (Iio 0) = 0 := by
      filter_upwards [ae_nonneg_of_measure_Iio_zero hη0] with z hz using hsupp hz
    rw [lintegral_congr_ae hae, lintegral_zero]
  exact ⟨η.bind κ, inferInstance, hη_bind_0, bind_conv_of_additive hadd hμ0 hη0⟩

end ConvolutionOrder

/-! ### Likelihood-Ratio Order and Implication to Stochastic Dominance -/

section LikelihoodRatioOrder

section PreorderAPI

variable {α β : Type*} [Preorder α] [Preorder β]

/-- A density or mass function `f : α → ℝ` is **likelihood-ratio dominated** by `g : α → ℝ` if
both are everywhere nonnegative and `f y * g x ≤ f x * g y` whenever `x ≤ y`. -/
def IsLikelihoodRatioDominated (f g : α → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧ ∀ ⦃x y : α⦄, x ≤ y → f y * g x ≤ f x * g y

/-- Definitional unfolding of `IsLikelihoodRatioDominated`. -/
theorem isLikelihoodRatioDominated_def (f g : α → ℝ) :
    IsLikelihoodRatioDominated f g =
      ((∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧ ∀ ⦃x y : α⦄, x ≤ y → f y * g x ≤ f x * g y) := by rfl

/-- Defining characterization of `IsLikelihoodRatioDominated`. -/
@[simp, grind =]
theorem isLikelihoodRatioDominated_iff {f g : α → ℝ} :
    IsLikelihoodRatioDominated f g ↔
      (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧ ∀ ⦃x y : α⦄, x ≤ y → f y * g x ≤ f x * g y := by rfl

/-- Nonnegativity of the left function in `IsLikelihoodRatioDominated f g`. -/
theorem IsLikelihoodRatioDominated.nonneg_left {f g : α → ℝ}
    (h : IsLikelihoodRatioDominated f g) (x : α) : 0 ≤ f x := h.1 x

/-- Nonnegativity of the right function in `IsLikelihoodRatioDominated f g`. -/
theorem IsLikelihoodRatioDominated.nonneg_right {f g : α → ℝ}
    (h : IsLikelihoodRatioDominated f g) (x : α) : 0 ≤ g x := h.2.1 x

/-- Cross-multiplication inequality `f y * g x ≤ f x * g y` for `x ≤ y`. -/
theorem IsLikelihoodRatioDominated.mul_le_mul {f g : α → ℝ}
    (h : IsLikelihoodRatioDominated f g) {x y : α} (hxy : x ≤ y) :
    f y * g x ≤ f x * g y := h.2.2 hxy

/-- Every nonnegative function is likelihood-ratio dominated by itself. -/
protected theorem IsLikelihoodRatioDominated.refl {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    IsLikelihoodRatioDominated f f :=
  ⟨hf, hf, fun _ _ _ ↦ le_of_eq (mul_comm _ _)⟩

/-- Transitivity of `IsLikelihoodRatioDominated` when the intermediate function is strictly
positive everywhere. -/
theorem IsLikelihoodRatioDominated.trans_of_pos {f g h : α → ℝ}
    (hfg : IsLikelihoodRatioDominated f g) (hgh : IsLikelihoodRatioDominated g h)
    (hg_pos : ∀ x, 0 < g x) : IsLikelihoodRatioDominated f h := by
  refine ⟨hfg.nonneg_left, hgh.nonneg_right, fun x y hxy ↦ ?_⟩
  have h1 : f y * g x * h x ≤ f x * g y * h x :=
    mul_le_mul_of_nonneg_right (hfg.mul_le_mul hxy) (hgh.nonneg_right x)
  have h2 : f x * (g y * h x) ≤ f x * (g x * h y) :=
    mul_le_mul_of_nonneg_left (hgh.mul_le_mul hxy) (hfg.nonneg_left x)
  exact le_of_mul_le_mul_left (by linarith : g x * (f y * h x) ≤ g x * (f x * h y)) (hg_pos x)

/-- Composing a likelihood-ratio ordered pair on the right with a monotone map preserves
`IsLikelihoodRatioDominated`. -/
protected theorem IsLikelihoodRatioDominated.comp_monotone {f g : β → ℝ}
    (h : IsLikelihoodRatioDominated f g) {φ : α → β} (hφ : Monotone φ) :
    IsLikelihoodRatioDominated (f ∘ φ) (g ∘ φ) :=
  ⟨fun x ↦ h.nonneg_left (φ x), fun x ↦ h.nonneg_right (φ x),
    fun _ _ hxy ↦ h.mul_le_mul (hφ hxy)⟩

/-- Scaling the left density by a nonnegative constant preserves `IsLikelihoodRatioDominated`. -/
theorem IsLikelihoodRatioDominated.smul_left {f g : α → ℝ}
    (h : IsLikelihoodRatioDominated f g) {c : ℝ} (hc : 0 ≤ c) :
    IsLikelihoodRatioDominated (fun x ↦ c * f x) g :=
  ⟨fun x ↦ mul_nonneg hc (h.nonneg_left x), h.nonneg_right, fun _ _ hxy ↦ by
    linarith [mul_le_mul_of_nonneg_left (h.mul_le_mul hxy) hc]⟩

/-- Scaling the right density by a nonnegative constant preserves `IsLikelihoodRatioDominated`. -/
theorem IsLikelihoodRatioDominated.smul_right {f g : α → ℝ}
    (h : IsLikelihoodRatioDominated f g) {c : ℝ} (hc : 0 ≤ c) :
    IsLikelihoodRatioDominated f (fun x ↦ c * g x) :=
  ⟨h.nonneg_left, fun x ↦ mul_nonneg hc (h.nonneg_right x), fun _ _ hxy ↦ by
    linarith [mul_le_mul_of_nonneg_left (h.mul_le_mul hxy) hc]⟩

/-- **Ratio-monotonicity criterion on a common support set `S`.** If `f, g ≥ 0` vanish outside `S`,
`f > 0` on `S`, and the ratio `x ↦ g x / f x` is monotone on `S`, then
`IsLikelihoodRatioDominated f g`. -/
theorem isLikelihoodRatioDominated_of_monotoneOn_div {f g : α → ℝ} {S : Set α}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hf_zero : ∀ x ∉ S, f x = 0) (hg_zero : ∀ x ∉ S, g x = 0)
    (hf_pos : ∀ x ∈ S, 0 < f x) (hmono : MonotoneOn (fun x ↦ g x / f x) S) :
    IsLikelihoodRatioDominated f g := by
  refine ⟨hf, hg, fun x y hxy ↦ ?_⟩
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · have hmul := (div_le_div_iff₀ (hf_pos x hx) (hf_pos y hy)).1 (hmono hx hy hxy)
      linarith
    · rw [hf_zero y hy, zero_mul]
      exact mul_nonneg (hf x) (hg y)
  · rw [hg_zero x hx, mul_zero]
    exact mul_nonneg (hf x) (hg y)

/-- **Global ratio-monotonicity criterion.** If `f > 0` everywhere, `g ≥ 0` everywhere, and
`x ↦ g x / f x` is monotone, then `IsLikelihoodRatioDominated f g`. -/
theorem isLikelihoodRatioDominated_of_monotone_div {f g : α → ℝ}
    (hf_pos : ∀ x, 0 < f x) (hg : ∀ x, 0 ≤ g x) (hmono : Monotone fun x ↦ g x / f x) :
    IsLikelihoodRatioDominated f g :=
  isLikelihoodRatioDominated_of_monotoneOn_div (S := univ)
    (fun x ↦ (hf_pos x).le) hg (fun _ h ↦ (h (mem_univ _)).elim) (fun _ h ↦ (h (mem_univ _)).elim)
    (fun x _ ↦ hf_pos x) (hmono.monotoneOn univ)

end PreorderAPI

section DensityToStochasticDominance

/-- **Unified likelihood-ratio to stochastic-dominance theorem.** On any linearly ordered
measurable space `α` with an arbitrary reference measure `ρ : Measure α`, if measurable functions
`f, g : α → ℝ` satisfy `IsLikelihoodRatioDominated f g` and the weighted measures
`μ = ρ.withDensity (fun x ↦ ENNReal.ofReal (f x))` and
`ν = ρ.withDensity (fun x ↦ ENNReal.ofReal (g x))` are finite with equal total mass
`μ univ = ν univ`, then `IsStochasticallyDominated μ ν`. -/
theorem IsLikelihoodRatioDominated.isStochasticallyDominated_withDensity
    {α : Type*} [MeasurableSpace α] [LinearOrder α] {ρ : Measure α} {f g : α → ℝ}
    (hlr : IsLikelihoodRatioDominated f g) (hf_meas : Measurable f) (hg_meas : Measurable g)
    [IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))]
    (hmass : (ρ.withDensity fun x ↦ ENNReal.ofReal (f x)) univ =
      (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) univ) :
    IsStochasticallyDominated (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))
      (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
  set μ : Measure α := ρ.withDensity fun x ↦ ENNReal.ofReal (f x)
  set ν : Measure α := ρ.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hf_enn : Measurable fun x ↦ ENNReal.ofReal (f x) := hf_meas.ennreal_ofReal
  have hg_enn : Measurable fun x ↦ ENNReal.ofReal (g x) := hg_meas.ennreal_ofReal
  refine isStochasticallyDominated_iff.2 ⟨hmass, fun U hU_meas hU_upper ↦ ?_⟩
  have hcross : μ U * ν Uᶜ ≤ μ Uᶜ * ν U := by
    rw [withDensity_apply _ hU_meas, withDensity_apply _ hU_meas.compl,
      withDensity_apply _ hU_meas.compl, withDensity_apply _ hU_meas]
    calc (∫⁻ y in U, ENNReal.ofReal (f y) ∂ρ) * ∫⁻ x in Uᶜ, ENNReal.ofReal (g x) ∂ρ
        = ∫⁻ x in Uᶜ, (∫⁻ y in U, ENNReal.ofReal (f y) ∂ρ) * ENNReal.ofReal (g x) ∂ρ :=
            (lintegral_const_mul _ hg_enn).symm
      _ = ∫⁻ x in Uᶜ, ∫⁻ y in U, ENNReal.ofReal (f y) * ENNReal.ofReal (g x) ∂ρ ∂ρ := by
            refine lintegral_congr fun x ↦ (lintegral_mul_const _ hf_enn).symm
      _ ≤ ∫⁻ x in Uᶜ, ∫⁻ y in U, ENNReal.ofReal (f x) * ENNReal.ofReal (g y) ∂ρ ∂ρ := by
            refine setLIntegral_mono' hU_meas.compl fun x hx ↦
              setLIntegral_mono' hU_meas fun y hy ↦ ?_
            have hxy : x ≤ y := by
              by_contra! hyx
              exact hx (hU_upper hyx.le hy)
            rw [← ENNReal.ofReal_mul (hlr.nonneg_left y),
              ← ENNReal.ofReal_mul (hlr.nonneg_left x)]
            exact ENNReal.ofReal_le_ofReal (hlr.mul_le_mul hxy)
      _ = ∫⁻ x in Uᶜ, ENNReal.ofReal (f x) * ∫⁻ y in U, ENNReal.ofReal (g y) ∂ρ ∂ρ := by
            refine lintegral_congr fun x ↦ lintegral_const_mul _ hg_enn
      _ = (∫⁻ x in Uᶜ, ENNReal.ofReal (f x) ∂ρ) * ∫⁻ y in U, ENNReal.ofReal (g y) ∂ρ :=
            lintegral_mul_const _ hf_enn
  have hmul : μ U * ν univ ≤ μ univ * ν U := by
    calc μ U * ν univ = μ U * (ν U + ν Uᶜ) := by rw [measure_add_measure_compl hU_meas]
      _ = μ U * ν U + μ U * ν Uᶜ := mul_add _ _ _
      _ ≤ μ U * ν U + μ Uᶜ * ν U := add_le_add_right hcross _
      _ = (μ U + μ Uᶜ) * ν U := (add_mul _ _ _).symm
      _ = μ univ * ν U := by rw [measure_add_measure_compl hU_meas]
  rw [← hmass] at hmul
  rcases eq_or_ne (μ univ) 0 with h0 | h0
  · rw [measure_mono_null (subset_univ U) h0]
    exact zero_le
  · rw [mul_comm (μ U) (μ univ)] at hmul
    exact (ENNReal.mul_le_mul_iff_right h0 (measure_ne_top μ univ)).1 hmul

/-- **Lebesgue-density likelihood-ratio to stochastic-dominance theorem on `ℝ`.** If measurable
Lebesgue probability densities `f, g : ℝ → ℝ` satisfy `IsLikelihoodRatioDominated f g`, then
`IsStochasticallyDominated (volume.withDensity (ENNReal.ofReal ∘ f))
(volume.withDensity (ENNReal.ofReal ∘ g))`. -/
theorem IsLikelihoodRatioDominated.isStochasticallyDominated_volume_withDensity
    {f g : ℝ → ℝ} (hlr : IsLikelihoodRatioDominated f g)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x))] :
    IsStochasticallyDominated (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) :=
  hlr.isStochasticallyDominated_withDensity hf_meas hg_meas (by rw [measure_univ, measure_univ])

/-- **Discrete `ℕ`-PMF likelihood-ratio to stochastic-dominance theorem.** If probability mass
functions `p, q : ℕ → ℝ` satisfy `HasSum p 1`, `HasSum q 1`, and `IsLikelihoodRatioDominated p q`,
then the pushforwards along `Nat.cast : ℕ → ℝ` of the counting-measure densities satisfy
`IsStochasticallyDominated`. -/
theorem isStochasticallyDominated_map_cast_of_pmf_lr {p q : ℕ → ℝ}
    (hp1 : HasSum p 1) (hq1 : HasSum q 1) (hlr : IsLikelihoodRatioDominated p q) :
    IsStochasticallyDominated
      (((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (p k)).map
        (Nat.cast : ℕ → ℝ))
      (((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (q k)).map
        (Nat.cast : ℕ → ℝ)) := by
  have hsum_eq : ∀ r : ℕ → ℝ, (∀ k, 0 ≤ r k) → HasSum r 1 →
      ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (r k)) univ = 1 :=
    fun r hr0 hr1 ↦ by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
        ← ENNReal.ofReal_one, ← hr1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hr0 hr1.summable]
  have hμ_univ := hsum_eq p hlr.nonneg_left hp1
  have hν_univ := hsum_eq q hlr.nonneg_right hq1
  let _ : IsFiniteMeasure ((Measure.count : Measure ℕ).withDensity fun k ↦ ENNReal.ofReal (p k)) :=
    ⟨by rw [hμ_univ]; exact ENNReal.one_lt_top⟩
  exact (hlr.isStochasticallyDominated_withDensity Measurable.of_discrete Measurable.of_discrete
    (hμ_univ.trans hν_univ.symm)).map Nat.mono_cast Measurable.of_discrete

end DensityToStochasticDominance

end LikelihoodRatioOrder

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Nontrivial positive witness for `IsConvolutionDominated`: `δ_0` and `δ_1` are distinct Borel
probability measures on `ℝ` with `IsConvolutionDominated (Measure.dirac 0) (Measure.dirac 1)`. -/
theorem exists_ne_isConvolutionDominated :
    ∃ μ ν : Measure ℝ,
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧ IsConvolutionDominated μ ν := by
  refine ⟨Measure.dirac 0, Measure.dirac 1, inferInstance, inferInstance, ?_, ?_⟩
  · intro heq
    have h1 := congrArg (fun m : Measure ℝ ↦ m {0}) heq
    rw [Measure.dirac_apply_of_mem (mem_singleton (0 : ℝ)),
      Measure.dirac_apply' _ (measurableSet_singleton 0),
      indicator_of_notMem (by norm_num : (1 : ℝ) ∉ ({0} : Set ℝ))] at h1
    exact one_ne_zero h1
  · have hshift : (Measure.dirac (0 : ℝ)).map (· + 1) = Measure.dirac 1 := by
      rw [Measure.map_dirac' (measurable_add_const 1), zero_add]
    exact hshift ▸ isConvolutionDominated_dirac_add (μ := Measure.dirac 0) zero_le_one

/-- **Separation witness (`≤_st ⇏ ≤_conv`).** There exist Borel probability measures `μ` and `ν`
on `ℝ` satisfying `IsStochasticallyDominated μ ν` while refuting `IsConvolutionDominated μ ν`.
Explicitly, `μ = (1/2) δ_0 + (1/2) δ_1` and `ν = (1/2) δ_0 + (1/2) δ_2` are stochastically
ordered via `(1/2) δ_{(0, 0)} + (1/2) δ_{(1, 2)}`, yet share the nonzero atom `1/2` at `0` while
differing at `{1}`, contradicting atom-at-zero rigidity. -/
theorem exists_isStochasticallyDominated_not_isConvolutionDominated :
    ∃ μ ν : Measure ℝ,
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        IsStochasticallyDominated μ ν ∧ ¬ IsConvolutionDominated μ ν := by
  let half : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have hhalf_add : half + half = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hhalf_ne : half ≠ 0 := ENNReal.inv_ne_zero.2 (by norm_num)
  let μ : Measure ℝ := half • Measure.dirac 0 + half • Measure.dirac 1
  let ν : Measure ℝ := half • Measure.dirac 0 + half • Measure.dirac 2
  have hμ_prob : IsProbabilityMeasure μ := ⟨by simp [μ, hhalf_add]⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, hhalf_add]⟩
  refine ⟨μ, ν, hμ_prob, hν_prob, ?_, fun hconv ↦ ?_⟩
  · have hπ : IsMonotoneCoupling (half • Measure.dirac (0, 0) + half • Measure.dirac (1, 2)) μ ν :=
      ((isMonotoneCoupling_dirac_of_le (le_refl (0 : ℝ))).smul half).add
        ((isMonotoneCoupling_dirac_of_le (by norm_num : (1 : ℝ) ≤ 2)).smul half)
    exact hπ.isStochasticallyDominated
  · have heq : μ = ν := eq_of_isConvolutionDominated_of_atom_zero_eq (by simp [μ]) hconv
      (by simp [μ, ν]) (by simp [μ, hhalf_ne])
    exact hhalf_ne <| by
      simpa [μ, ν, (by norm_num : (2 : ℝ) ≠ 1)] using congrArg (fun m : Measure ℝ ↦ m {1}) heq

/-- Nontrivial positive witness for `IsLikelihoodRatioDominated` on `ℝ`: the uniform density
`1_{[0, 1]}` is likelihood-ratio dominated by the triangular density `2x · 1_{[0, 1]}`. -/
theorem exists_ne_isLikelihoodRatioDominated :
    ∃ f g : ℝ → ℝ, Measurable f ∧ Measurable g ∧ f ≠ g ∧ IsLikelihoodRatioDominated f g := by
  let f : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun _ ↦ 1
  let g : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun x ↦ 2 * x
  refine ⟨f, g, measurable_const.indicator measurableSet_Icc,
    (measurable_const.mul measurable_id).indicator measurableSet_Icc,
    fun heq ↦ by simpa [f, g] using congrFun heq 0,
    isLikelihoodRatioDominated_of_monotoneOn_div (S := Icc 0 1)
      (indicator_nonneg fun _ _ ↦ zero_le_one)
      (indicator_nonneg fun _ hx ↦ by linarith [hx.1])
      (fun x hx ↦ by simp [f, hx]) (fun x hx ↦ by simp [g, hx])
      (fun x hx ↦ by simp [f, hx])
      (fun x hx y hy hxy ↦ by
        simp only [f, g, indicator_of_mem hx, indicator_of_mem hy, div_one]
        linarith)⟩

/-- Nontrivial negative witness for `IsLikelihoodRatioDominated` on `ℝ`: reversing the uniform and
triangular densities on `[0, 1]` fails `IsLikelihoodRatioDominated`. -/
theorem exists_not_isLikelihoodRatioDominated :
    ∃ f g : ℝ → ℝ,
      Measurable f ∧ Measurable g ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧
        ¬ IsLikelihoodRatioDominated f g := by
  let f : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun x ↦ 2 * x
  let g : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator fun _ ↦ 1
  refine ⟨f, g, (measurable_const.mul measurable_id).indicator measurableSet_Icc,
    measurable_const.indicator measurableSet_Icc,
    indicator_nonneg fun _ hx ↦ by linarith [hx.1],
    indicator_nonneg fun _ _ ↦ zero_le_one, fun hlr ↦ ?_⟩
  have h01 := hlr.mul_le_mul (zero_le_one : (0 : ℝ) ≤ 1)
  simp only [f, g, mem_Icc, le_refl, zero_le_one, and_self, indicator_of_mem] at h01
  linarith

end Witnesses

end ProbabilityTheory
