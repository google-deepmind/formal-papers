module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.MeasureTheory.Measure.ProductKernel
public import TauCeti.Probability.Kernel.ProbabilityMeasure
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.PointProcess.Poisson.Sampling.Mecke
import TauCeti.Probability.RandomMeasure.LaplaceFunctional

/-!
# Scheduled Marked Poisson Cluster Processes and Multi-Slot Shot-Noise Calculus

This module develops multi-slot i.i.d. kernel marking for Poisson point processes, Campbell
first-moment and Kingman Laplace-functional disintegrations for additive multi-slot cluster
shot-noise fields, Slivnyak–Palm reference-cluster shift identities, and concrete positive
and negative witnesses on `ℝ` and `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- `ProbabilityTheory.multiSlotMarkKernel`, `ProbabilityTheory.multiSlotMarkKernel_def`,
  `ProbabilityTheory.multiSlotMarkKernel_apply`,
  `ProbabilityTheory.lintegral_multiSlotMarkKernel_prod`,
  `ProbabilityTheory.integral_multiSlotMarkKernel_prod`: Markov kernel lifting a single-slot
  Markov kernel `κ : Kernel X M` to `L` independent and identically distributed mark coordinates
  `Fin L → M` via `TauCeti.MeasureTheory.iidBlockKernel`.
- `ProbabilityTheory.markedClusterIntensity`, `ProbabilityTheory.markedClusterIntensity_def`,
  `ProbabilityTheory.markedClusterLaw`, `ProbabilityTheory.markedClusterLaw_def`,
  `ProbabilityTheory.isPoissonRandomMeasure_markedClusterLaw`: semidirect-product intensity
  `Λ ⊗ₘ multiSlotMarkKernel κ L` on `X × (Fin L → M)` and its Poisson random measure law.
- `ProbabilityTheory.clusterSlotSum`, `ProbabilityTheory.clusterSlotSum_def`,
  `ProbabilityTheory.clusterSlotSum_apply`,
  `ProbabilityTheory.clusterShotNoise`, `ProbabilityTheory.clusterShotNoise_def`,
  `ProbabilityTheory.clusterShotNoise_apply`,
  `ProbabilityTheory.integral_clusterShotNoise`,
  `ProbabilityTheory.laplace_clusterShotNoise`,
  `ProbabilityTheory.markedClusterLaw_zero_intensity`,
  `ProbabilityTheory.clusterShotNoise_ae_eq_zero_of_zero_intensity`,
  `ProbabilityTheory.integral_clusterShotNoise_zero_intensity`,
  `ProbabilityTheory.laplace_clusterShotNoise_zero_intensity`: Campbell first-moment identity,
  Kingman Laplace functional disintegration, and zero-intensity limits for additive multi-slot
  cluster shot noise.
- `ProbabilityTheory.lintegral_map_addDirac_zero`,
  `ProbabilityTheory.lintegral_palm_homogeneous_volume_zero`: Slivnyak–Palm reference-cluster
  insertion at `0` for general Poisson random measures and homogeneous Lebesgue Poisson processes.
- `ProbabilityTheory.scheduledClusterExponentialWitness_real`,
  `ProbabilityTheory.scheduledClusterZeroIntensityWitness_euclidean`: concrete positive and
  negative witnesses on `ℝ` and `EuclideanSpace ℝ (Fin 3)`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Private Poisson Campbell, Laplace, and Mecke helpers -/

section PrivatePoissonHelpers

private lemma prm_bind_eq {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ) :
    P.bind N = Λ := by
  ext s hs
  rw [Measure.bind_apply hs h.measurable.aemeasurable,
    ← lintegral_map (Measure.measurable_coe hs) h.measurable,
    h.hasLaw_poissonLaw.map_eq, ← Measure.join_apply hs, Measure.join_poissonLaw]

private lemma prm_lintegral_lintegral_eq {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f x ∂N ω ∂P = ∫⁻ x, f x ∂Λ := by
  have hbind : P.bind N = Λ := prm_bind_eq h
  rw [← Measure.lintegral_bind h.measurable.aemeasurable (hbind ▸ hf.aemeasurable), hbind]

private lemma prm_integral_integral_eq {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {u : X → ℝ} (hu : Measurable u) (hu0 : ∀ x, 0 ≤ u x) (huint : Integrable u Λ) :
    ∫ ω, (∫ x, u x ∂N ω) ∂P = ∫ x, u x ∂Λ := by
  let F : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ x, ENNReal.ofReal (u x) ∂N ω
  have hF_meas : Measurable F :=
    (Measure.measurable_lintegral hu.ennreal_ofReal).comp h.measurable
  have heq_u : ∀ x, ENNReal.ofReal (u x) = ‖u x‖ₑ := fun x ↦ by
    rw [← ofReal_norm, Real.norm_of_nonneg (hu0 x)]
  have hF_lt : ∫⁻ ω, F ω ∂P < ∞ := by
    dsimp [F]
    rw [prm_lintegral_lintegral_eq h hu.ennreal_ofReal]
    simpa only [heq_u] using (show ∫⁻ x, ‖u x‖ₑ ∂Λ < ∞ from huint.2)
  have hpoint (ω : Ω) : ∫ x, u x ∂N ω = (F ω).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu0) hu.aestronglyMeasurable
  simp_rw [hpoint]
  rw [integral_toReal hF_meas.aemeasurable (MeasureTheory.ae_lt_top hF_meas hF_lt.ne)]
  dsimp [F]
  rw [prm_lintegral_lintegral_eq h hu.ennreal_ofReal,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu0) hu.aestronglyMeasurable]

private lemma one_sub_expNeg_ofReal {y : ℝ} (hy : 0 ≤ y) :
    1 - (ENNReal.expNeg (ENNReal.ofReal y) : ℝ≥0∞) = ENNReal.ofReal (1 - Real.exp (-y)) := by
  have hcoe : ENNReal.ofReal y = (Real.toNNReal y : ℝ≥0∞) := rfl
  rw [hcoe, ENNReal.expNeg_coe, ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one]
  simp [Real.coe_toNNReal y hy, ENNReal.ofReal]

private lemma expNeg_ofReal_eq {y : ℝ} (hy : 0 ≤ y) :
    (ENNReal.expNeg (ENNReal.ofReal y) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-y)) := by
  have hcoe : ENNReal.ofReal y = (Real.toNNReal y : ℝ≥0∞) := rfl
  rw [hcoe, ENNReal.expNeg_coe]
  simp [Real.coe_toNNReal y hy, ENNReal.ofReal]

private lemma prm_ae_lintegral_lt_top {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {f : X → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hint : Integrable (fun x ↦ 1 - Real.exp (-f x)) Λ) :
    ∀ᵐ ω ∂P, ∫⁻ x, ENNReal.ofReal (f x) ∂N ω < ∞ := by
  let := h.isProbabilityMeasure
  let I : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂N ω
  have hI_meas : Measurable I :=
    (Measure.measurable_lintegral hf.ennreal_ofReal).comp h.measurable
  let c : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hc_pos (n : ℕ) : 0 < c n := by positivity
  have hc_le_one (n : ℕ) : c n ≤ 1 := by
    dsimp [c]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hc_tendsto : Tendsto c atTop (𝓝 0) := by
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp hadd
  let L : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal (c n) * I ω) : ℝ≥0∞) ∂P
  let R : ℕ → ℝ≥0∞ := fun n ↦
    (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (1 - Real.exp (-(c n * f x))) ∂Λ) : ℝ≥0∞)
  have hLR (n : ℕ) : L n = R n := by
    have hlap := h.laplaceFunctional_eq_expNeg (hf.const_mul (c n)).ennreal_ofReal
    rw [Measure.laplaceFunctional_def] at hlap
    have hlhs : ∫⁻ ω, (ENNReal.expNeg (∫⁻ x, ENNReal.ofReal (c n * f x) ∂N ω) : ℝ≥0∞) ∂P = L n := by
      refine lintegral_congr fun ω ↦ ?_
      dsimp [I]
      have hmul : (fun x ↦ ENNReal.ofReal (c n * f x)) =
          fun x ↦ ENNReal.ofReal (c n) * ENNReal.ofReal (f x) :=
        funext fun x ↦ ENNReal.ofReal_mul (hc_pos n).le
      rw [hmul, lintegral_const_mul _ hf.ennreal_ofReal]
    have hrhs : (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (ENNReal.ofReal (c n * f x)) : ℝ≥0∞)
        ∂Λ) : ℝ≥0∞) = R n := by
      congr 2
      refine lintegral_congr fun x ↦ ?_
      exact one_sub_expNeg_ofReal (mul_nonneg (hc_pos n).le (hf0 x))
    rw [← hlhs, hlap, hrhs]
  have hL_tendsto : Tendsto L atTop (𝓝 (P {ω | I ω < ∞})) := by
    have hfin : ∫⁻ _ω, (1 : ℝ≥0∞) ∂P ≠ ∞ := by simp
    have hdom := MeasureTheory.tendsto_lintegral_of_dominated_convergence
      (μ := P) (F := fun n ω ↦ (ENNReal.expNeg (ENNReal.ofReal (c n) * I ω) : ℝ≥0∞))
      (f := {ω | I ω < ∞}.indicator 1) (bound := fun _ ↦ 1)
      (fun n ↦ (ENNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_expNeg.comp (measurable_const.mul hI_meas))))
      (fun n ↦ ae_of_all _ fun ω ↦
        ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))
      hfin
      (ae_of_all _ fun ω ↦ ?_)
    · simpa [L, lintegral_indicator_one (measurableSet_lt hI_meas measurable_const)] using hdom
    · by_cases hlt : I ω < ∞
      · simp only [mem_ofPred_eq, hlt, indicator_of_mem, Pi.one_apply]
        have hmul0 : Tendsto (fun n ↦ ENNReal.ofReal (c n) * I ω) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n ↦ ENNReal.ofReal (c n)) atTop (𝓝 0) := by
            simpa only [Function.comp_def, ENNReal.ofReal_zero] using
              (ENNReal.continuous_ofReal.tendsto 0).comp hc_tendsto
          simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hlt.ne)
        have hexp := (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).tendsto 0
        simpa only [Function.comp_def, ENNReal.expNeg_zero, ENNReal.coe_one] using hexp.comp hmul0
      · have htop : I ω = ∞ := top_unique (not_lt.mp hlt)
        simp only [mem_ofPred_eq, hlt, not_false_eq_true, indicator_of_notMem]
        have hconst : (fun n ↦ (ENNReal.expNeg (ENNReal.ofReal (c n) * I ω) : ℝ≥0∞)) =
            fun _ ↦ 0 := by
          funext n
          rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hc_pos n)).ne', ENNReal.expNeg_top]
          simp
        rw [hconst]
        exact tendsto_const_nhds
  have hR_tendsto : Tendsto R atTop (𝓝 1) := by
    have hbound_fin : ∫⁻ x, ENNReal.ofReal (1 - Real.exp (-f x)) ∂Λ ≠ ∞ := by
      have heq : (fun x ↦ ENNReal.ofReal (1 - Real.exp (-f x))) =
          fun x ↦ ‖1 - Real.exp (-f x)‖ₑ := by
        funext x
        have hnn : 0 ≤ 1 - Real.exp (-f x) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 x)))
        rw [← ofReal_norm, Real.norm_of_nonneg hnn]
      rw [heq]
      exact hint.2.ne
    have hint_zero : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (1 - Real.exp (-(c n * f x))) ∂Λ)
        atTop (𝓝 0) := by
      have hdom := MeasureTheory.tendsto_lintegral_of_dominated_convergence
        (μ := Λ) (F := fun n x ↦ ENNReal.ofReal (1 - Real.exp (-(c n * f x))))
        (f := fun _ ↦ 0) (bound := fun x ↦ ENNReal.ofReal (1 - Real.exp (-f x)))
        (fun n ↦ (measurable_const.sub (hf.const_mul (c n)).neg.exp).ennreal_ofReal)
        (fun n ↦ ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal <| by
          have hle : c n * f x ≤ f x := mul_le_of_le_one_left (hf0 x) (hc_le_one n)
          linarith [Real.exp_le_exp.mpr (neg_le_neg hle)])
        hbound_fin
        (ae_of_all _ fun x ↦ by
          have hmul0 : Tendsto (fun n ↦ -(c n * f x)) atTop (𝓝 0) := by
            simpa using (hc_tendsto.mul_const (f x)).neg
          have hexp_tend : Tendsto (fun n ↦ Real.exp (-(c n * f x))) atTop (𝓝 1) := by
            simpa only [Function.comp_def, Real.exp_zero] using
              (Real.continuous_exp.tendsto 0).comp hmul0
          have h1 : Tendsto (fun n ↦ 1 - Real.exp (-(c n * f x))) atTop (𝓝 0) := by
            simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp_tend
          simpa only [Function.comp_def, ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp h1)
      simpa using hdom
    have hexp := (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).tendsto 0
    simpa only [R, Function.comp_def, ENNReal.expNeg_zero, ENNReal.coe_one] using
      hexp.comp hint_zero
  have hP1 : P {ω | I ω < ∞} = 1 := by
    rw [show L = R from funext hLR] at hL_tendsto
    exact tendsto_nhds_unique hL_tendsto hR_tendsto
  rw [ae_iff]
  have hmeas_lt : MeasurableSet {ω | I ω < ∞} := measurableSet_lt hI_meas measurable_const
  change P {ω | I ω < ∞}ᶜ = 0
  rw [measure_compl hmeas_lt (measure_ne_top P _), measure_univ, hP1, tsub_self]

private lemma prm_laplace_eq_neg {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {f : X → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hint : Integrable (fun x ↦ 1 - Real.exp (-f x)) Λ) :
    ∫ ω, Real.exp (- ∫ x, f x ∂N ω) ∂P =
      Real.exp (- ∫ x, (1 - Real.exp (-f x)) ∂Λ) := by
  let := h.isProbabilityMeasure
  let I : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂N ω
  have hI_meas : Measurable I :=
    (Measure.measurable_lintegral hf.ennreal_ofReal).comp h.measurable
  have hae_lt : ∀ᵐ ω ∂P, I ω < ∞ := prm_ae_lintegral_lt_top h hf hf0 hint
  have hpoint (ω : Ω) : ∫ x, f x ∂N ω = (I ω).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable
  have hint_exp : Integrable (fun ω ↦ Real.exp (- ∫ x, f x ∂N ω)) P := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω ↦ ?_)
    · have hmeas_int : Measurable (fun ω ↦ ∫ x, f x ∂N ω) := by
        simpa only [hpoint] using hI_meas.ennreal_toReal
      exact hmeas_int.neg.exp.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf0))
  have hlap := h.laplaceFunctional_eq_expNeg hf.ennreal_ofReal
  rw [Measure.laplaceFunctional_def] at hlap
  have hlhs : ∫⁻ ω, (ENNReal.expNeg (I ω) : ℝ≥0∞) ∂P =
      ENNReal.ofReal (∫ ω, Real.exp (- ∫ x, f x ∂N ω) ∂P) := by
    have hae_eq : (fun ω ↦ (ENNReal.expNeg (I ω) : ℝ≥0∞)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (Real.exp (- ∫ x, f x ∂N ω)) := by
      filter_upwards [hae_lt] with ω hω
      have hof : ENNReal.ofReal (∫ x, f x ∂N ω) = I ω := by
        rw [hpoint ω, ENNReal.ofReal_toReal hω.ne]
      rw [← hof, expNeg_ofReal_eq (integral_nonneg hf0)]
    rw [lintegral_congr_ae hae_eq,
      ← ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have hrhs : (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (ENNReal.ofReal (f x)) : ℝ≥0∞) ∂Λ) :
      ℝ≥0∞) = ENNReal.ofReal (Real.exp (- ∫ x, (1 - Real.exp (-f x)) ∂Λ)) := by
    have hfun : (fun x ↦ 1 - (ENNReal.expNeg (ENNReal.ofReal (f x)) : ℝ≥0∞)) =
        fun x ↦ ENNReal.ofReal (1 - Real.exp (-f x)) :=
      funext fun x ↦ one_sub_expNeg_ofReal (hf0 x)
    have hnn : ∀ x, 0 ≤ 1 - Real.exp (-f x) := fun x ↦
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 x)))
    rw [hfun, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
      expNeg_ofReal_eq (integral_nonneg hnn)]
  have heq : ENNReal.ofReal (∫ ω, Real.exp (- ∫ x, f x ∂N ω) ∂P) =
      ENNReal.ofReal (Real.exp (- ∫ x, (1 - Real.exp (-f x)) ∂Λ)) := by
    rw [← hlhs, ← hrhs]
    exact hlap
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (Real.exp_pos _).le).mp heq

private lemma lintegral_mecke_const_finitePoissonLaw {X : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (Q : Measure X) [IsProbabilityMeasure Q]
    {F : Measure X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ, F ξ * ξ Set.univ ∂TauCeti.Probability.finitePoissonLaw r Q =
      (r : ℝ≥0∞) * ∫⁻ y, ∫⁻ ξ, F (ξ + Measure.dirac y)
        ∂TauCeti.Probability.finitePoissonLaw r Q ∂Q := by
  have hΨ : Measurable (fun ξ : Measure X ↦ F ξ * ξ Set.univ) :=
    hF.mul (Measure.measurable_coe MeasurableSet.univ)
  rw [TauCeti.Probability.lintegral_finitePoissonLaw r Q hΨ]
  have hpref (n : ℕ) : (Measure.infinitePi fun _ : ℕ ↦ Q).map
      (fun x : ℕ → X ↦ fun i : Fin n ↦ x i) = Measure.pi (fun _ : Fin n ↦ Q) := by
    simpa only [ProbabilityMeasure.coe_mk] using
      TauCeti.MeasureTheory.map_prefixProj_infinitePi_const ⟨Q, inferInstance⟩ n
  have hstep (n : ℕ) :
      (∫⁻ x : ℕ → X, F (∑ i ∈ Finset.range n, Measure.dirac (x i)) *
          (∑ i ∈ Finset.range n, Measure.dirac (x i)) Set.univ
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) =
      ∫⁻ z : Fin n → X, ∫⁻ _y, F (∑ i, Measure.dirac (z i))
        ∂(∑ i, Measure.dirac (z i)) ∂Measure.pi (fun _ : Fin n ↦ Q) := by
    let G : (Fin n → X) → ℝ≥0∞ := fun z ↦
      F (∑ i : Fin n, Measure.dirac (z i)) * (∑ i : Fin n, Measure.dirac (z i)) Set.univ
    have hsum_meas : Measurable (fun z : Fin n → X ↦ ∑ i : Fin n, Measure.dirac (z i)) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        Measure.measurable_dirac.comp (measurable_pi_apply i)
    have hG : Measurable G := hΨ.comp hsum_meas
    have hpt (x : ℕ → X) :
        F (∑ i ∈ Finset.range n, Measure.dirac (x i)) *
          (∑ i ∈ Finset.range n, Measure.dirac (x i)) Set.univ =
        G (fun i : Fin n ↦ x i) := by
      simp [G, (Fin.sum_univ_eq_sum_range _ n).symm]
    simp_rw [hpt, lintegral_const]
    rw [← hpref n, lintegral_map hG (by fun_prop)]
  simp_rw [hstep]
  have hmecke := Q.lintegral_finsetSum_dirac_poissonMeasure_pi
    (g := fun p : X × Measure X ↦ F p.2) r (hF.comp measurable_snd)
  dsimp only at hmecke
  rw [hmecke]
  congr 1
  refine lintegral_congr fun y ↦ ?_
  have hF_y : Measurable fun ξ : Measure X ↦ F (ξ + Measure.dirac y) :=
    hF.comp (measurable_id.add measurable_const)
  rw [TauCeti.Probability.lintegral_finitePoissonLaw r Q hF_y]
  refine lintegral_congr fun n ↦ ?_
  let H : (Fin n → X) → ℝ≥0∞ := fun z ↦ F (Measure.dirac y + ∑ i : Fin n, Measure.dirac (z i))
  have hsum_meas : Measurable (fun z : Fin n → X ↦ ∑ i : Fin n, Measure.dirac (z i)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      Measure.measurable_dirac.comp (measurable_pi_apply i)
  have hH : Measurable H := hF.comp (measurable_const.add hsum_meas)
  rw [← hpref n, lintegral_map hH (by fun_prop)]
  refine lintegral_congr fun x ↦ ?_
  dsimp [H]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ Measure.dirac (x i)) n, add_comm (Measure.dirac y)]

private lemma lintegral_mecke_const_finitePoissonLawOf {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {F : Measure X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ, F ξ * ξ Set.univ ∂μ.finitePoissonLawOf =
      ∫⁻ y, ∫⁻ ξ, F (ξ + Measure.dirac y) ∂μ.finitePoissonLawOf ∂μ := by
  by_cases hμ : μ = 0
  · subst hμ
    have hdir := lintegral_dirac' (0 : Measure X) (f := fun ξ : Measure X ↦ F ξ * ξ Set.univ)
      (hF.mul (Measure.measurable_coe MeasurableSet.univ))
    rw [Measure.finitePoissonLawOf_zero, lintegral_zero_measure, hdir]
    simp
  · let : NeZero μ := ⟨hμ⟩
    rw [Measure.finitePoissonLawOf_def, lintegral_mecke_const_finitePoissonLaw _ _ hF,
      ← smul_eq_mul, ← lintegral_smul_measure, smul_smul,
      ENNReal.coe_toNNReal (measure_ne_top μ Set.univ),
      ENNReal.mul_inv_cancel (NeZero.ne (μ Set.univ)) (measure_ne_top μ Set.univ), one_smul]

private lemma sum_eq_add_domRestrict_compl {X : Type*} [MeasurableSpace X]
    (ξ : ℕ → Measure X) (k : ℕ) :
    Measure.sum ξ = ξ k + Measure.sum (({k}ᶜ : Set ℕ).domRestrict ξ) := by
  ext s hs
  rw [Measure.sum_apply _ hs, add_apply, Measure.sum_apply _ hs, tsum_eq_add_tsum_ite k]
  congr 1
  rw [← tsum_subtype_eq_of_support_subset (s := ({k}ᶜ : Set ℕ))
    (fun n hn ↦ by by_contra hnk; exact hn (by simp [show n = k by simpa using hnk]))]
  exact tsum_congr fun j ↦ by simp [show (j : ℕ) ≠ k from j.property, Set.domRestrict]

private lemma lintegral_mecke_const_poissonLaw {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] {F : Measure X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ν, F ν * ν Set.univ ∂Λ.poissonLaw =
      ∫⁻ x, ∫⁻ ν, F (ν + Measure.dirac x) ∂Λ.poissonLaw ∂Λ := by
  let M : ℕ → Measure (Measure X) := fun k ↦ (Λ.poissonPiece k).finitePoissonLawOf
  let P_pi : Measure (ℕ → Measure X) := Measure.infinitePi M
  rw [Measure.lintegral_poissonLaw Λ (g := fun ξ : Measure X ↦ F ξ * ξ Set.univ)
    (hF.mul (Measure.measurable_coe MeasurableSet.univ))]
  let rest (k : ℕ) (ξ : ℕ → Measure X) : Measure X :=
    Measure.sum (({k}ᶜ : Set ℕ).domRestrict ξ)
  have hrest_meas (k : ℕ) : Measurable (rest k) :=
    Measure.measurable_sum.comp (Set.measurable_restrict ({k}ᶜ : Set ℕ))
  let Φ : Measure X × Measure X → ℝ≥0∞ := fun p ↦ F (p.1 + p.2) * p.1 Set.univ
  have hΦ_meas : Measurable Φ :=
    (hF.comp measurable_add).mul ((Measure.measurable_coe MeasurableSet.univ).comp measurable_fst)
  have hsplit (ξ : ℕ → Measure X) :
      F (Measure.sum ξ) * (Measure.sum ξ) Set.univ = ∑' k, Φ (ξ k, rest k ξ) := by
    rw [Measure.sum_apply _ MeasurableSet.univ, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp [Φ, rest]
    rw [← sum_eq_add_domRestrict_compl ξ k]
  change ∫⁻ ξ, F (Measure.sum ξ) * (Measure.sum ξ) Set.univ ∂P_pi = _
  simp_rw [hsplit]
  have hΦ_aem (k : ℕ) : AEMeasurable (fun ξ : ℕ → Measure X ↦ Φ (ξ k, rest k ξ)) P_pi :=
    (hΦ_meas.comp ((measurable_pi_apply k).prodMk (hrest_meas k))).aemeasurable
  rw [lintegral_tsum hΦ_aem]
  have hpiece (k : ℕ) :
      ∫⁻ ξ, Φ (ξ k, rest k ξ) ∂P_pi =
        ∫⁻ x, ∫⁻ ν, F (ν + Measure.dirac x) ∂Λ.poissonLaw ∂Λ.poissonPiece k := by
    have hind : IndepFun (fun ξ : ℕ → Measure X ↦ ξ k) (rest k) P_pi := by
      have hdom := TauCeti.Probability.indepFun_domRestrict_infinitePi M
        (S := ({k} : Set ℕ)) (T := ({k}ᶜ : Set ℕ)) disjoint_compl_right
      have h1 : Measurable fun y : ↥({k} : Set ℕ) → Measure X ↦ y ⟨k, rfl⟩ :=
        measurable_pi_apply _
      exact hdom.comp h1 Measure.measurable_sum
    have hpair : P_pi.map (fun ξ : ℕ → Measure X ↦ (ξ k, rest k ξ)) =
        (M k).prod (P_pi.map (rest k)) := by
      rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply k).aemeasurable
        (hrest_meas k).aemeasurable, Measure.infinitePi_map_eval]
    rw [← lintegral_map hΦ_meas ((measurable_pi_apply k).prodMk (hrest_meas k)), hpair,
      lintegral_prod_symm _ hΦ_meas.aemeasurable]
    have dinner (η : Measure X) :
        ∫⁻ μ, Φ (μ, η) ∂M k =
          ∫⁻ x, ∫⁻ μ, F (μ + Measure.dirac x + η) ∂M k ∂Λ.poissonPiece k :=
      lintegral_mecke_const_finitePoissonLawOf (Λ.poissonPiece k)
        (hF.comp (measurable_id.add measurable_const))
    simp_rw [dinner]
    have hswap_m : Measurable fun q : Measure X × X ↦
        ∫⁻ μ, F (μ + Measure.dirac q.2 + q.1) ∂M k :=
      Measurable.lintegral_prod_right'
        (hF.comp ((measurable_snd.add
          (Measure.measurable_dirac.comp (measurable_snd.comp measurable_fst))).add
          (measurable_fst.comp measurable_fst)))
    rw [lintegral_lintegral_swap (f := fun η x ↦
      ∫⁻ μ, F (μ + Measure.dirac x + η) ∂M k) hswap_m.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    let H : Measure X × Measure X → ℝ≥0∞ := fun p ↦ F ((p.1 + p.2) + Measure.dirac x)
    have hH : Measurable H := hF.comp (measurable_add.add measurable_const)
    have hinner (η : Measure X) :
        (∫⁻ μ, F (μ + Measure.dirac x + η) ∂M k) = ∫⁻ μ, H (μ, η) ∂M k :=
      lintegral_congr fun μ ↦ by dsimp [H]; rw [add_right_comm]
    simp_rw [hinner]
    rw [← lintegral_prod_symm _ hH.aemeasurable, ← hpair,
      lintegral_map hH ((measurable_pi_apply k).prodMk (hrest_meas k)),
      Measure.lintegral_poissonLaw Λ (g := fun ν ↦ F (ν + Measure.dirac x))
        (hF.comp (measurable_id.add measurable_const))]
    exact lintegral_congr fun ξ ↦ by dsimp [H]; rw [← sum_eq_add_domRestrict_compl ξ k]
  simp_rw [hpiece]
  rw [← lintegral_sum_measure, Measure.sum_poissonPiece]

private lemma prm_lintegral_mecke_const {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N Λ)
    {F : Measure X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, ∫⁻ _x, F (N ω) ∂N ω ∂P =
      ∫⁻ x, ∫⁻ ω, F (N ω + Measure.dirac x) ∂P ∂Λ := by
  simp_rw [lintegral_const]
  rw [← lintegral_map (f := fun ξ : Measure X ↦ F ξ * ξ Set.univ)
      (hF.mul (Measure.measurable_coe MeasurableSet.univ)) h.measurable,
    h.hasLaw_poissonLaw.map_eq, lintegral_mecke_const_poissonLaw Λ hF]
  refine lintegral_congr fun x ↦ ?_
  rw [← h.hasLaw_poissonLaw.map_eq,
    lintegral_map (f := fun ξ : Measure X ↦ F (ξ + Measure.dirac x))
      (hF.comp (measurable_id.add measurable_const)) h.measurable]

end PrivatePoissonHelpers

/-! ### Multi-slot i.i.d. mark kernel and marked Poisson cluster law -/

section MultiSlotKernel

variable {X M : Type*} [MeasurableSpace X] [MeasurableSpace M]

/-- The Markov kernel assigning to each parent point `x : X` the `L`-fold i.i.d. product
distribution `(κ x)^{⊗ Fin L}` of marks in `Fin L → M` for a single-slot Markov kernel
`κ : Kernel X M`. -/
def multiSlotMarkKernel (κ : Kernel X M) [IsMarkovKernel κ] (L : ℕ) :
    Kernel X (Fin L → M) :=
  (TauCeti.MeasureTheory.iidBlockKernel (Fin L)).comap κ.probabilityMeasure
    (Kernel.measurable_probabilityMeasure κ)

/-- Unapplied defining equation for `ProbabilityTheory.multiSlotMarkKernel`. -/
theorem multiSlotMarkKernel_def (κ : Kernel X M) [IsMarkovKernel κ] (L : ℕ) :
    multiSlotMarkKernel κ L =
      (TauCeti.MeasureTheory.iidBlockKernel (Fin L)).comap κ.probabilityMeasure
        (Kernel.measurable_probabilityMeasure κ) := (rfl)

/-- `multiSlotMarkKernel κ L` is a Markov kernel whenever `κ` is a Markov kernel. -/
instance instIsMarkovKernelMultiSlotMarkKernel (κ : Kernel X M) [IsMarkovKernel κ] (L : ℕ) :
    IsMarkovKernel (multiSlotMarkKernel κ L) := by
  rw [multiSlotMarkKernel_def]
  infer_instance

/-- Fiber evaluation of `multiSlotMarkKernel κ L` at `x : X`: the finite product measure
`Measure.pi fun _ : Fin L ↦ κ x`. -/
@[simp]
theorem multiSlotMarkKernel_apply (κ : Kernel X M) [IsMarkovKernel κ] (L : ℕ) (x : X) :
    multiSlotMarkKernel κ L x = Measure.pi fun _ : Fin L ↦ κ x := by
  rw [multiSlotMarkKernel_def, Kernel.comap_apply, TauCeti.MeasureTheory.iidBlockKernel_apply,
    ProbabilityMeasure.toMeasure_pi]
  simp only [Kernel.probabilityMeasure_toMeasure]

/-- Product factorization of the lower Lebesgue integral against `multiSlotMarkKernel κ L x`. -/
theorem lintegral_multiSlotMarkKernel_prod (κ : Kernel X M) [IsMarkovKernel κ] (L : ℕ) (x : X)
    {g : Fin L → M → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    ∫⁻ m : Fin L → M, (∏ i : Fin L, g i (m i)) ∂(multiSlotMarkKernel κ L x) =
      ∏ i : Fin L, ∫⁻ y : M, g i y ∂(κ x) := by
  rw [multiSlotMarkKernel_apply]
  exact TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin L ↦ κ x) hg

/-- Product factorization of the Bochner integral against `multiSlotMarkKernel κ L x`. -/
theorem integral_multiSlotMarkKernel_prod (κ : Kernel X M) [IsMarkovKernel κ] (L : ℕ) (x : X)
    {𝕜 : Type*} [RCLike 𝕜] (g : Fin L → M → 𝕜) :
    ∫ m : Fin L → M, (∏ i : Fin L, g i (m i)) ∂(multiSlotMarkKernel κ L x) =
      ∏ i : Fin L, ∫ y : M, g i y ∂(κ x) := by
  rw [multiSlotMarkKernel_apply]
  exact MeasureTheory.integral_fintype_prod_eq_prod g (μ := fun _ : Fin L ↦ κ x)

end MultiSlotKernel

section MarkedClusterLaw

variable {X M : Type*} [MeasurableSpace X] [MeasurableSpace M]

/-- The intensity measure `Λ ⊗ₘ multiSlotMarkKernel κ L` on `X × (Fin L → M)` for a parent
intensity `Λ` and single-slot Markov kernel `κ`. -/
def markedClusterIntensity (Λ : Measure X) (κ : Kernel X M) [IsMarkovKernel κ] (L : ℕ) :
    Measure (X × (Fin L → M)) :=
  Λ ⊗ₘ multiSlotMarkKernel κ L

/-- Unapplied defining equation for `ProbabilityTheory.markedClusterIntensity`. -/
theorem markedClusterIntensity_def (Λ : Measure X) (κ : Kernel X M) [IsMarkovKernel κ] (L : ℕ) :
    markedClusterIntensity Λ κ L = Λ ⊗ₘ multiSlotMarkKernel κ L := (rfl)

/-- Sigma-finiteness of `markedClusterIntensity Λ κ L` when `Λ` is sigma-finite. -/
instance instSigmaFiniteMarkedClusterIntensity (Λ : Measure X) [SigmaFinite Λ]
    (κ : Kernel X M) [IsMarkovKernel κ] (L : ℕ) :
    SigmaFinite (markedClusterIntensity Λ κ L) := by
  rw [markedClusterIntensity_def]
  exact ⟨⟨{
    set := fun n ↦ spanningSets Λ n ×ˢ Set.univ
    set_mem := fun _ ↦ Set.mem_univ _
    finite := fun n ↦ by
      rw [Measure.compProd_apply_prod (measurableSet_spanningSets Λ n) MeasurableSet.univ]
      have hprob : ∀ x, multiSlotMarkKernel κ L x Set.univ = 1 := fun x ↦ measure_univ
      simp_rw [hprob]
      rw [setLIntegral_one]
      exact measure_spanningSets_lt_top Λ n
    spanning := by
      ext p
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, and_true, iff_true]
      exact (Set.iUnion_eq_univ_iff.mp (iUnion_spanningSets Λ)) p.1 }⟩⟩

/-- The canonical Poisson random measure law `(markedClusterIntensity Λ κ L).poissonLaw` on
`Measure (X × (Fin L → M))`. -/
def markedClusterLaw (Λ : Measure X) [SigmaFinite Λ] (κ : Kernel X M) [IsMarkovKernel κ]
    (L : ℕ) : Measure (Measure (X × (Fin L → M))) :=
  (markedClusterIntensity Λ κ L).poissonLaw

/-- Unapplied defining equation for `ProbabilityTheory.markedClusterLaw`. -/
theorem markedClusterLaw_def (Λ : Measure X) [SigmaFinite Λ] (κ : Kernel X M) [IsMarkovKernel κ]
    (L : ℕ) :
    markedClusterLaw Λ κ L = (markedClusterIntensity Λ κ L).poissonLaw := (rfl)

/-- `markedClusterLaw Λ κ L` is a probability measure whenever `Λ` is sigma-finite and `κ` is a
Markov kernel. -/
instance instIsProbabilityMeasureMarkedClusterLaw (Λ : Measure X) [SigmaFinite Λ]
    (κ : Kernel X M) [IsMarkovKernel κ] (L : ℕ) :
    IsProbabilityMeasure (markedClusterLaw Λ κ L) := by
  rw [markedClusterLaw_def]
  infer_instance

/-- Under `ProbabilityTheory.markedClusterLaw Λ κ L`, the identity map on
`Measure (X × (Fin L → M))` is a Poisson random measure with intensity
`ProbabilityTheory.markedClusterIntensity Λ κ L`. -/
theorem isPoissonRandomMeasure_markedClusterLaw (Λ : Measure X) [SigmaFinite Λ]
    (κ : Kernel X M) [IsMarkovKernel κ] (L : ℕ) :
    TauCeti.Probability.IsPoissonRandomMeasure (markedClusterLaw Λ κ L) id
      (markedClusterIntensity Λ κ L) := by
  rw [markedClusterLaw_def]
  exact Measure.isPoissonRandomMeasure_poissonLaw (markedClusterIntensity Λ κ L)

end MarkedClusterLaw

/-! ### Additive multi-slot cluster shot noise: Campbell mean, Laplace functional, zero limit -/

section ClusterShotNoise

/-- Per-cluster additive mark `∑ i : Fin L, h (i.1 + 1) (p.2 i)` on `X × (Fin L → M)`. -/
def clusterSlotSum {X M : Type*} (h : ℕ → M → ℝ) (L : ℕ) (p : X × (Fin L → M)) : ℝ :=
  ∑ i : Fin L, h (i.val + 1) (p.2 i)

/-- Unapplied defining equation for `ProbabilityTheory.clusterSlotSum`. -/
theorem clusterSlotSum_def {X M : Type*} (h : ℕ → M → ℝ) (L : ℕ) :
    clusterSlotSum (X := X) h L =
      fun p : X × (Fin L → M) ↦ ∑ i : Fin L, h (i.val + 1) (p.2 i) := (rfl)

/-- Applied evaluation equation for `ProbabilityTheory.clusterSlotSum`. -/
@[simp]
theorem clusterSlotSum_apply {X M : Type*} (h : ℕ → M → ℝ) (L : ℕ) (p : X × (Fin L → M)) :
    clusterSlotSum h L p = ∑ i : Fin L, h (i.val + 1) (p.2 i) := (rfl)

variable {X M : Type*} [MeasurableSpace X] [MeasurableSpace M]

/-- Total additive cluster shot-noise functional `∫ p, clusterSlotSum h L p ∂N` evaluated on a
point measure `N : Measure (X × (Fin L → M))`. -/
def clusterShotNoise (h : ℕ → M → ℝ) (L : ℕ) (N : Measure (X × (Fin L → M))) : ℝ :=
  ∫ p, clusterSlotSum h L p ∂N

/-- Unapplied defining equation for `ProbabilityTheory.clusterShotNoise`. -/
theorem clusterShotNoise_def (h : ℕ → M → ℝ) (L : ℕ) :
    clusterShotNoise (X := X) h L = fun N : Measure (X × (Fin L → M)) ↦
      ∫ p, clusterSlotSum h L p ∂N := (rfl)

/-- Applied evaluation equation for `ProbabilityTheory.clusterShotNoise`. -/
@[simp]
theorem clusterShotNoise_apply (h : ℕ → M → ℝ) (L : ℕ) (N : Measure (X × (Fin L → M))) :
    clusterShotNoise h L N = ∫ p, clusterSlotSum h L p ∂N := (rfl)

private lemma measurable_clusterSlotSum {h : ℕ → M → ℝ} (hh : ∀ i, Measurable (h i)) (L : ℕ) :
    Measurable (clusterSlotSum h L : X × (Fin L → M) → ℝ) := by
  rw [clusterSlotSum_def]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact (hh (i.val + 1)).comp ((measurable_pi_apply i).comp measurable_snd)

private lemma integrable_coord_pi (κ : Kernel X M) [IsMarkovKernel κ] (L : ℕ)
    {g : M → ℝ} (x : X) (hg_int : Integrable g (κ x)) (i : Fin L) :
    Integrable (fun m : Fin L → M ↦ g (m i)) (Measure.pi fun _ : Fin L ↦ κ x) := by
  have hmp : MeasurePreserving (Function.eval i)
      (Measure.pi fun _ : Fin L ↦ κ x) (κ x) :=
    measurePreserving_eval (fun _ : Fin L ↦ κ x) i
  exact hmp.integrable_comp_of_integrable hg_int

private lemma integrable_clusterSlotSum_fiber (κ : Kernel X M) [IsMarkovKernel κ] (L : ℕ)
    {h : ℕ → M → ℝ}
    (hint : ∀ (x : X) (i : Fin L), Integrable (h (i.val + 1)) (κ x)) (x : X) :
    Integrable (fun m : Fin L → M ↦ clusterSlotSum h L (x, m))
      (multiSlotMarkKernel κ L x) := by
  rw [multiSlotMarkKernel_apply]
  simp only [clusterSlotSum_apply]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_coord_pi κ L x (hint x i) i

private lemma integral_clusterSlotSum_fiber (κ : Kernel X M) [IsMarkovKernel κ] (L : ℕ)
    {h : ℕ → M → ℝ} (hh : ∀ i, Measurable (h i))
    (hint : ∀ (x : X) (i : Fin L), Integrable (h (i.val + 1)) (κ x)) (x : X) :
    ∫ m : Fin L → M, clusterSlotSum h L (x, m) ∂(multiSlotMarkKernel κ L x) =
      ∑ i : Fin L, ∫ y : M, h (i.val + 1) y ∂(κ x) := by
  rw [multiSlotMarkKernel_apply]
  simp only [clusterSlotSum_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_coord_pi κ L x (hint x i) i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmp : MeasurePreserving (Function.eval i)
      (Measure.pi fun _ : Fin L ↦ κ x) (κ x) :=
    measurePreserving_eval (fun _ : Fin L ↦ κ x) i
  calc
    (∫ m : Fin L → M, h (i.val + 1) (m i) ∂(Measure.pi fun _ : Fin L ↦ κ x))
        = ∫ y : M, h (i.val + 1) y ∂((Measure.pi fun _ : Fin L ↦ κ x).map (Function.eval i)) :=
          (integral_map hmp.aemeasurable
            (hh (i.val + 1)).aestronglyMeasurable).symm
    _ = ∫ y : M, h (i.val + 1) y ∂(κ x) := by rw [hmp.map_eq]

/-- **Campbell first-moment disintegration for multi-slot cluster shot noise.** Under
measurability of each slot payoff `h i`, nonnegative slot payoffs, fiberwise integrability
`∀ x i, Integrable (h (i.1 + 1)) (κ x)`, and `Λ`-integrability of the expected cluster sum
`x ↦ ∑ i : Fin L, ∫ m, h (i.1 + 1) m ∂κ x`, the expected cluster shot noise under
`markedClusterLaw Λ κ L` equals `∫ x, (∑ i : Fin L, ∫ m, h (i.1 + 1) m ∂κ x) ∂Λ`. -/
theorem integral_clusterShotNoise (Λ : Measure X) [SigmaFinite Λ]
    (κ : Kernel X M) [IsMarkovKernel κ] (L : ℕ) {h : ℕ → M → ℝ}
    (hh : ∀ i, Measurable (h i)) (h0 : ∀ i m, 0 ≤ h i m)
    (hint_fiber : ∀ (x : X) (i : Fin L), Integrable (h (i.val + 1)) (κ x))
    (hint_base : Integrable (fun x : X ↦ ∑ i : Fin L, ∫ m : M, h (i.val + 1) m ∂(κ x)) Λ) :
    ∫ N, clusterShotNoise h L N ∂markedClusterLaw Λ κ L =
      ∫ x, (∑ i : Fin L, ∫ m, h (i.val + 1) m ∂(κ x)) ∂Λ := by
  have hmeas : Measurable (clusterSlotSum h L : X × (Fin L → M) → ℝ) :=
    measurable_clusterSlotSum hh L
  have hsum_nonneg (p : X × (Fin L → M)) : 0 ≤ clusterSlotSum h L p :=
    Finset.sum_nonneg fun i _ ↦ h0 (i.val + 1) (p.2 i)
  have hnorm_eq : (fun x : X ↦ ∫ m : Fin L → M, ‖clusterSlotSum h L (x, m)‖
      ∂(multiSlotMarkKernel κ L x)) =
      fun x : X ↦ ∑ i : Fin L, ∫ m : M, h (i.val + 1) m ∂(κ x) := by
    ext x
    simp_rw [Real.norm_of_nonneg (hsum_nonneg (x, _))]
    exact integral_clusterSlotSum_fiber κ L hh hint_fiber x
  have hint_prod : Integrable (clusterSlotSum h L) (markedClusterIntensity Λ κ L) := by
    rw [markedClusterIntensity_def,
      Measure.integrable_compProd_iff hmeas.aestronglyMeasurable]
    refine ⟨ae_of_all _ (integrable_clusterSlotSum_fiber κ L hint_fiber), ?_⟩
    rw [hnorm_eq]
    exact hint_base
  have hprm := isPoissonRandomMeasure_markedClusterLaw Λ κ L
  have hcamp : ∫ N, (∫ p, clusterSlotSum h L p ∂(id N)) ∂markedClusterLaw Λ κ L =
      ∫ p, clusterSlotSum h L p ∂markedClusterIntensity Λ κ L :=
    prm_integral_integral_eq hprm hmeas hsum_nonneg hint_prod
  calc
    ∫ N, clusterShotNoise h L N ∂markedClusterLaw Λ κ L
        = ∫ N, (∫ p, clusterSlotSum h L p ∂(id N)) ∂markedClusterLaw Λ κ L := rfl
    _ = ∫ p, clusterSlotSum h L p ∂markedClusterIntensity Λ κ L := hcamp
    _ = ∫ x, (∫ m : Fin L → M, clusterSlotSum h L (x, m) ∂(multiSlotMarkKernel κ L x)) ∂Λ := by
          rw [markedClusterIntensity_def]
          exact Measure.integral_compProd (by simpa [markedClusterIntensity_def] using hint_prod)
    _ = ∫ x, (∑ i : Fin L, ∫ m, h (i.val + 1) m ∂(κ x)) ∂Λ :=
          integral_congr_ae (ae_of_all _ (integral_clusterSlotSum_fiber κ L hh hint_fiber))

/-- **PGFL / Kingman Laplace-functional disintegration for multi-slot cluster shot noise.**
For `s ≥ 0` and nonnegative measurable payoffs `h`, when
`x ↦ 1 - ∏ i : Fin L, ∫ m, Real.exp (-s * h (i.1 + 1) m) ∂κ x` is `Λ`-integrable, the Laplace
transform `∫ N, Real.exp (-s * clusterShotNoise h L N) ∂markedClusterLaw Λ κ L` factors into
`Real.exp (- ∫ x, (1 - ∏ i : Fin L, ∫ m, Real.exp (-s * h (i.1 + 1) m) ∂κ x) ∂Λ)`. -/
theorem laplace_clusterShotNoise (Λ : Measure X) [SigmaFinite Λ]
    (κ : Kernel X M) [IsMarkovKernel κ] (L : ℕ) {h : ℕ → M → ℝ}
    (hh : ∀ i, Measurable (h i)) (h0 : ∀ i m, 0 ≤ h i m) {s : ℝ} (hs : 0 ≤ s)
    (hint : Integrable
      (fun x : X ↦ 1 - ∏ i : Fin L, ∫ m : M, Real.exp (-s * h (i.val + 1) m) ∂(κ x)) Λ) :
    ∫ N, Real.exp (-s * clusterShotNoise h L N) ∂markedClusterLaw Λ κ L =
      Real.exp (- ∫ x,
        (1 - ∏ i : Fin L, ∫ m, Real.exp (-s * h (i.val + 1) m) ∂(κ x)) ∂Λ) := by
  let f : X × (Fin L → M) → ℝ := fun p ↦ s * clusterSlotSum h L p
  have hf_meas : Measurable f := measurable_const.mul (measurable_clusterSlotSum hh L)
  have hf0 : ∀ p, 0 ≤ f p := fun p ↦
    mul_nonneg hs (Finset.sum_nonneg fun i _ ↦ h0 (i.val + 1) (p.2 i))
  have hfiber_exp (x : X) :
      ∫ m : Fin L → M, (1 - Real.exp (-f (x, m))) ∂(multiSlotMarkKernel κ L x) =
        1 - ∏ i : Fin L, ∫ m : M, Real.exp (-s * h (i.val + 1) m) ∂(κ x) := by
    have hprod_fun :
        (fun m : Fin L → M ↦ Real.exp (-f (x, m))) =
          fun m : Fin L → M ↦ ∏ i : Fin L, Real.exp (-s * h (i.val + 1) (m i)) := by
      ext m
      simp only [f, clusterSlotSum_apply, Finset.mul_sum, ← Finset.sum_neg_distrib,
        Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [neg_mul]
    have hint_prod_exp :
        Integrable (fun m : Fin L → M ↦ Real.exp (-f (x, m)))
          (multiSlotMarkKernel κ L x) := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun m ↦ ?_)
      · exact (hf_meas.comp measurable_prodMk_left).neg.exp.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 (x, m)))
    rw [integral_sub (integrable_const 1) hint_prod_exp, integral_const,
      probReal_univ, one_smul, hprod_fun,
      integral_multiSlotMarkKernel_prod κ L x (fun i m ↦ Real.exp (-s * h (i.val + 1) m))]
  have hone_sub_meas : Measurable (fun p : X × (Fin L → M) ↦ 1 - Real.exp (-f p)) :=
    measurable_const.sub hf_meas.neg.exp
  have hone_sub_int :
      Integrable (fun p : X × (Fin L → M) ↦ 1 - Real.exp (-f p))
        (markedClusterIntensity Λ κ L) := by
    rw [markedClusterIntensity_def,
      Measure.integrable_compProd_iff hone_sub_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
    · refine Integrable.of_bound
        ((hone_sub_meas.comp measurable_prodMk_left).aestronglyMeasurable) 1
        (ae_of_all _ fun m ↦ ?_)
      have hnn : 0 ≤ 1 - Real.exp (-f (x, m)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 (x, m))))
      rw [Real.norm_of_nonneg hnn]
      exact sub_le_self 1 (Real.exp_nonneg _)
    · have hnorm : (fun x : X ↦ ∫ m : Fin L → M, ‖1 - Real.exp (-f (x, m))‖
          ∂(multiSlotMarkKernel κ L x)) =
          fun x : X ↦ 1 - ∏ i : Fin L, ∫ m : M, Real.exp (-s * h (i.val + 1) m) ∂(κ x) := by
        ext x
        have hnn (m : Fin L → M) : 0 ≤ 1 - Real.exp (-f (x, m)) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf0 (x, m))))
        simp_rw [Real.norm_of_nonneg (hnn _)]
        exact hfiber_exp x
      rw [hnorm]
      exact hint
  have hprm := isPoissonRandomMeasure_markedClusterLaw Λ κ L
  have hlap := prm_laplace_eq_neg hprm hf_meas hf0 hone_sub_int
  have hlhs_eq :
      (∫ N, Real.exp (-s * clusterShotNoise h L N) ∂markedClusterLaw Λ κ L) =
        ∫ N, Real.exp (- ∫ p, f p ∂(id N)) ∂markedClusterLaw Λ κ L := by
    refine integral_congr_ae (ae_of_all _ fun N ↦ ?_)
    simp only [id_eq, clusterShotNoise_apply, f, integral_const_mul]
    rw [neg_mul]
  have hrhs_int :
      (∫ p, (1 - Real.exp (-f p)) ∂markedClusterIntensity Λ κ L) =
        ∫ x, (1 - ∏ i : Fin L, ∫ m : M, Real.exp (-s * h (i.val + 1) m) ∂(κ x)) ∂Λ := by
    calc
      (∫ p, (1 - Real.exp (-f p)) ∂markedClusterIntensity Λ κ L)
          = ∫ x, (∫ m : Fin L → M, (1 - Real.exp (-f (x, m)))
              ∂(multiSlotMarkKernel κ L x)) ∂Λ := by
            rw [markedClusterIntensity_def]
            exact Measure.integral_compProd
              (by simpa [markedClusterIntensity_def] using hone_sub_int)
      _ = ∫ x, (1 - ∏ i : Fin L, ∫ m : M, Real.exp (-s * h (i.val + 1) m) ∂(κ x)) ∂Λ :=
            integral_congr_ae (ae_of_all _ hfiber_exp)
  rw [hlhs_eq, hlap, hrhs_int]

/-- When the parent intensity measure vanishes (`Λ = 0`), the marked cluster intensity vanishes. -/
theorem markedClusterIntensity_zero_intensity (κ : Kernel X M) [IsMarkovKernel κ] (L : ℕ) :
    markedClusterIntensity (0 : Measure X) κ L = 0 := by
  rw [markedClusterIntensity_def, Measure.compProd_zero_left]

/-- When the parent intensity measure vanishes (`Λ = 0`), the marked cluster law reduces to
`Measure.dirac 0`. -/
theorem markedClusterLaw_zero_intensity (κ : Kernel X M) [IsMarkovKernel κ] (L : ℕ) :
    markedClusterLaw (0 : Measure X) κ L = Measure.dirac 0 := by
  have hint0 : markedClusterIntensity (0 : Measure X) κ L = 0 :=
    markedClusterIntensity_zero_intensity κ L
  have hprm := isPoissonRandomMeasure_markedClusterLaw (0 : Measure X) κ L
  rw [hint0] at hprm
  simpa [Measure.map_id, Measure.poissonLaw_zero] using hprm.hasLaw_poissonLaw.map_eq

/-- **Zero-intensity almost-sure vanishing:** when `Λ = 0`, `clusterShotNoise h L N = 0` for
`markedClusterLaw (0 : Measure X) κ L`-almost every realization `N`. -/
theorem clusterShotNoise_ae_eq_zero_of_zero_intensity (κ : Kernel X M) [IsMarkovKernel κ]
    (L : ℕ) (h : ℕ → M → ℝ) :
    ∀ᵐ N ∂markedClusterLaw (0 : Measure X) κ L, clusterShotNoise h L N = 0 := by
  rw [markedClusterLaw_zero_intensity]
  refine ae_iff.mpr (measure_mono_null (t := {N : Measure (X × (Fin L → M)) | N Set.univ ≠ 0})
    (fun N hN huniv ↦ hN ?_) ?_)
  · have hzero : N = 0 := Measure.measure_univ_eq_zero.mp huniv
    simp [clusterShotNoise_apply, hzero]
  · have hmeas_ne :
        MeasurableSet {N : Measure (X × (Fin L → M)) | N Set.univ ≠ 0} :=
      (measurableSet_singleton (0 : ℝ≥0∞)).compl.preimage
        (Measure.measurable_coe MeasurableSet.univ)
    rw [Measure.dirac_apply' _ hmeas_ne]
    simp

/-- **Zero-intensity expectation limit:** when `Λ = 0`, the expected cluster shot noise equals
`0`. -/
theorem integral_clusterShotNoise_zero_intensity (κ : Kernel X M) [IsMarkovKernel κ]
    (L : ℕ) (h : ℕ → M → ℝ) :
    ∫ N, clusterShotNoise h L N ∂markedClusterLaw (0 : Measure X) κ L = 0 := by
  have hae := clusterShotNoise_ae_eq_zero_of_zero_intensity κ L h
  rw [integral_congr_ae hae, integral_zero]

/-- **Zero-intensity Laplace transform limit:** when `Λ = 0`, the Laplace transform of
`clusterShotNoise h L N` equals `1` for every `s : ℝ`. -/
theorem laplace_clusterShotNoise_zero_intensity (κ : Kernel X M) [IsMarkovKernel κ]
    (L : ℕ) (h : ℕ → M → ℝ) (s : ℝ) :
    ∫ N, Real.exp (-s * clusterShotNoise h L N) ∂markedClusterLaw (0 : Measure X) κ L = 1 := by
  have hae : (fun N ↦ Real.exp (-s * clusterShotNoise h L N)) =ᵐ[markedClusterLaw 0 κ L]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [clusterShotNoise_ae_eq_zero_of_zero_intensity κ L h] with N hN
    rw [hN]
    simp
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

end ClusterShotNoise

/-! ### Palm / Slivnyak reference-cluster decomposition at `0` -/

section PalmReferenceCluster

/-- **Palm reference-point insertion at `0` for Poisson random measures.** Let `X` be a
measurable space with `0 : X`, let `Λ` be a `σ`-finite measure on `X`, and let
`F : Measure X → ℝ≥0∞` be measurable. Then integrating `F` against the Dirac-insertion pushforward
`Λ.poissonLaw.map (fun μ ↦ μ + Measure.dirac 0)` equals
`∫⁻ N, F (N + Measure.dirac 0) ∂Λ.poissonLaw`. -/
theorem lintegral_map_addDirac_zero {X : Type*} [MeasurableSpace X] [Zero X]
    (Λ : Measure X) [SigmaFinite Λ] {F : Measure X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ N, F N ∂(Λ.poissonLaw.map (fun μ ↦ μ + Measure.dirac 0)) =
      ∫⁻ N, F (N + Measure.dirac 0) ∂Λ.poissonLaw :=
  lintegral_map hF (measurable_id.add measurable_const)

/-- **Slivnyak–Mecke shift identity for homogeneous Poisson random measures.** For a Poisson
random measure `N` on `(Ω, P)` with `σ`-finite left-invariant intensity `c • μ` on a measurable
additive commutative group `X`, integrating `F (N ω)` over `N ω` and `P` equals integrating
`F (N ω + Measure.dirac x)` against `c • μ` and `P`, and for every `x : X` the translated and
origin-shifted point processes `(N ω).map (fun y ↦ x + y) + Measure.dirac x` and
`N ω + Measure.dirac x` are identically distributed. -/
theorem lintegral_palm_homogeneous_volume_zero {Ω X : Type*} [MeasurableSpace Ω]
    [AddCommGroup X] [MeasurableSpace X] [MeasurableAdd₂ X]
    {P : Measure Ω} {N : Ω → Measure X} (c : ℝ≥0∞) (μ : Measure X)
    [μ.IsAddLeftInvariant] [SigmaFinite (c • μ)]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (c • μ))
    {F : Measure X → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, ∫⁻ _x, F (N ω) ∂N ω ∂P =
      ∫⁻ x, ∫⁻ ω, F (N ω + Measure.dirac x) ∂P ∂(c • μ)) ∧
      (∀ x : X, IdentDistrib (fun ω ↦ (N ω).map (fun y ↦ x + y) + Measure.dirac x)
        (fun ω ↦ N ω + Measure.dirac x) P P) := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  refine ⟨prm_lintegral_mecke_const hN hF, fun x ↦ ?_⟩
  have hinv : (c • μ).map (fun y : X ↦ x + y) = c • μ :=
    (measurePreserving_add_left (c • μ) x).map_eq
  have hmap_prm :
      TauCeti.Probability.IsPoissonRandomMeasure P
        (fun ω ↦ (N ω).map (fun y ↦ x + y)) (c • μ) := by
    rw [← hinv]
    exact hN.map (measurable_const_add x)
  have hid : IdentDistrib (fun ω ↦ (N ω).map (fun y ↦ x + y)) N P P :=
    hmap_prm.identDistrib hN
  have hadd_meas : Measurable (fun ν : Measure X ↦ ν + Measure.dirac x) :=
    measurable_id.add measurable_const
  exact hid.comp hadd_meas

end PalmReferenceCluster

/-! ### Concrete witnesses on `ℝ` and `EuclideanSpace ℝ (Fin 3)` -/

section ConcreteWitnesses

/-- **Positive witness on `ℝ`:** for parent intensity `Λ = volume.restrict (Icc 0 1)`,
exponential mark kernel `κ x = expMeasure 1`, slot count `L = 2`, and slot payoff
`h i m = max m 0`, the law `markedClusterLaw Λ κ 2` is a probability measure with closed-form
Campbell mean `2` and Laplace transform `Real.exp (-3 / 4)` at `s = 1`. -/
theorem scheduledClusterExponentialWitness_real :
    let Λ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc 0 1)
    let κ : Kernel ℝ ℝ := Kernel.const ℝ (expMeasure 1)
    let _hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    let h : ℕ → ℝ → ℝ := fun _ m ↦ max m 0
    IsProbabilityMeasure (markedClusterLaw Λ κ 2) ∧
      ∫ N, clusterShotNoise h 2 N ∂markedClusterLaw Λ κ 2 = 2 ∧
      ∫ N, Real.exp (-1 * clusterShotNoise h 2 N) ∂markedClusterLaw Λ κ 2 =
        Real.exp (-(3 / 4 : ℝ)) := by
  intro Λ κ _hprob h
  have hfin : IsFiniteMeasure Λ :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Icc])
  have hh : ∀ i, Measurable (h i) := fun _ ↦ measurable_id.max measurable_const
  have h0 : ∀ i m, 0 ≤ h i m := fun _ m ↦ le_max_right m 0
  have hexp_mean : ∫ m : ℝ, max m 0 ∂(expMeasure 1) = 1 := by
    have hae : (fun m : ℝ ↦ max m 0) =ᵐ[expMeasure 1] id := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with m hm
      simp [hm.le]
    rw [integral_congr_ae hae]
    simp
  have hexp_int : Integrable (fun m : ℝ ↦ max m 0) (expMeasure 1) := by
    have hae : (fun m : ℝ ↦ m ^ 1) =ᵐ[expMeasure 1] fun m : ℝ ↦ max m 0 := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with m hm
      simp [hm.le]
    exact (TauCeti.Probability.integrable_pow_expMeasure one_pos 1).congr hae
  have hexp_lap : ∫ m : ℝ, Real.exp (-1 * max m 0) ∂(expMeasure 1) = 1 / 2 := by
    have hae : (fun m : ℝ ↦ Real.exp (-1 * max m 0)) =ᵐ[expMeasure 1]
        fun m : ℝ ↦ Real.exp ((-1 : ℝ) * m) := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with m hm
      simp [hm.le]
    have hmgf := TauCeti.Probability.mgf_id_expMeasure (r := (1 : ℝ)) (t := (-1 : ℝ))
      one_pos (by norm_num)
    rw [integral_congr_ae hae]
    have hmgf' : ∫ x : ℝ, Real.exp ((-1 : ℝ) * x) ∂(expMeasure 1) = 1 / (1 - (-1 : ℝ)) := by
      simpa [ProbabilityTheory.mgf] using hmgf
    rw [hmgf']
    norm_num
  refine ⟨inferInstance, ?_, ?_⟩
  · have hint_fiber : ∀ (x : ℝ) (i : Fin 2), Integrable (h (i.val + 1)) (κ x) :=
      fun _ _ ↦ hexp_int
    have hint_base : Integrable (fun x : ℝ ↦ ∑ i : Fin 2, ∫ m : ℝ, h (i.val + 1) m ∂(κ x)) Λ :=
      integrable_const (∑ i : Fin 2, ∫ m : ℝ, h (i.val + 1) m ∂(expMeasure 1))
    rw [integral_clusterShotNoise Λ κ 2 hh h0 hint_fiber hint_base]
    simp [κ, h, hexp_mean, Λ]
  · have hint_lap : Integrable
        (fun x : ℝ ↦ 1 - ∏ i : Fin 2, ∫ m : ℝ, Real.exp (-1 * h (i.val + 1) m) ∂(κ x)) Λ :=
      integrable_const (1 - ∏ i : Fin 2, ∫ m : ℝ, Real.exp (-1 * h (i.val + 1) m) ∂(expMeasure 1))
    rw [laplace_clusterShotNoise Λ κ 2 hh h0 zero_le_one hint_lap]
    simp only [κ, Kernel.const_apply, h, hexp_lap, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [integral_const]
    simp [Λ]
    norm_num

/-- **Negative / zero-intensity witness on `EuclideanSpace ℝ (Fin 3)`:** when the parent spatial
intensity on `EuclideanSpace ℝ (Fin 3)` vanishes (`Λ = 0`), the marked cluster shot noise vanishes
almost surely, has expectation `0`, and has unit Laplace transform `1`. -/
theorem scheduledClusterZeroIntensityWitness_euclidean
    (κ : Kernel (EuclideanSpace ℝ (Fin 3)) ℝ) [IsMarkovKernel κ]
    (L : ℕ) (h : ℕ → ℝ → ℝ) (s : ℝ) :
    (∀ᵐ N ∂markedClusterLaw (0 : Measure (EuclideanSpace ℝ (Fin 3))) κ L,
      clusterShotNoise h L N = 0) ∧
      ∫ N, clusterShotNoise h L N ∂markedClusterLaw (0 : Measure (EuclideanSpace ℝ (Fin 3))) κ L =
        0 ∧
      ∫ N, Real.exp (-s * clusterShotNoise h L N)
        ∂markedClusterLaw (0 : Measure (EuclideanSpace ℝ (Fin 3))) κ L = 1 :=
  ⟨clusterShotNoise_ae_eq_zero_of_zero_intensity κ L h,
    integral_clusterShotNoise_zero_intensity κ L h,
    laplace_clusterShotNoise_zero_intensity κ L h s⟩

end ConcreteWitnesses

end ProbabilityTheory
