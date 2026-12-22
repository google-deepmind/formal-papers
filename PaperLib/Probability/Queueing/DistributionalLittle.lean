module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.Probability.Distributions.Poisson.Mixed.Basic
public import TauCeti.Probability.GeneratingFunction
public import TauCeti.Probability.Renewal.Exponential.Basic

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Exponential.Measure
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.Independence.InfinitePi

/-!
# Keilson–Servi Distributional Form of Little's Law

This module formalizes the distributional form of Little's law due to J. Keilson and L. D. Servi,
"A distributional form of Little's law", *Operations Research Letters* 7(5):223–227, 1988,
Theorem 1, and its Laplace-inversion and classical mean corollaries under standard Lean axioms:
1. **Mixed-Poisson PGF and Laplace–Stieltjes bridge**: for $\mu_T$ on $\mathbb{R}_{\ge 0}$ and
   $\lambda \ge 0$, the PGF of $\mathrm{MixedPoisson}((\lambda \cdot)_{\#}\mu_T)$ equals
   $\mathcal{L}\mu_T(\lambda (1 - z))$, with first moment $\lambda\,\mathbb{E}[T]$.
2. **Sample-path Poisson-arrival FIFO queues (`IsPoissonFIFOQueue`)**: under rate-$\lambda$
   Poisson arrivals, $D =^{\mathrm{a.s.}} N_T$, independence of $T$ from post-arrival increments,
   and $D \stackrel{d}{=} X$, $X \sim \mathrm{MixedPoisson}((\lambda \cdot)_{\#}(T_{\#}P))$,
   yielding Keilson–Servi's PGF law and $\mathbb{E}[X] = \lambda\,\mathbb{E}[T]$.
3. **M/M/1 instantiation and independence sharpness**: a stable M/M/1 queue ($0 < \lambda < \mu$)
   with $\mathrm{Exp}(\mu - \lambda)$ sojourn and $\mathrm{Geom}(1 - \lambda / \mu)$ count
   witnesses `IsPoissonFIFOQueue`, whereas $T = E_0$ refutes the PGF law on $[0, 1)$ while
   preserving $\mathbb{E}[D] = \lambda\,\mathbb{E}[T]$.

## Main declarations
* `ProbabilityTheory.pgf_mixedPoissonMeasure_of_abs_le_one`,
  `ProbabilityTheory.pgf_mixedPoissonMeasure_map_smul_of_abs_le_one`,
  `ProbabilityTheory.pgf_mixedPoissonMeasure_map_smul`,
  `ProbabilityTheory.laplaceTransform_eq_pgf_mixedPoissonMeasure_map_smul`,
  `ProbabilityTheory.lintegral_mixedPoissonMeasure_map_smul`,
  `ProbabilityTheory.integrable_natCast_mixedPoissonMeasure_map_smul_iff`,
  `ProbabilityTheory.integral_natCast_mixedPoissonMeasure_map_smul`,
  `ProbabilityTheory.distributional_little_law_of_hasLaw_mixedPoisson`.
* `ProbabilityTheory.measurable_uncurry_renewalCountNat`, `ProbabilityTheory.IsPoissonFIFOQueue`,
  `ProbabilityTheory.IsPoissonFIFOQueue.map_stationary_eq_mixedPoisson`,
  `ProbabilityTheory.IsPoissonFIFOQueue.hasLaw_stationary_mixedPoisson`,
  `ProbabilityTheory.IsPoissonFIFOQueue.pgf_eq_laplace_sojourn`,
  `ProbabilityTheory.IsPoissonFIFOQueue.laplace_sojourn_eq_pgf`,
  `ProbabilityTheory.IsPoissonFIFOQueue.lintegral_stationary_eq_rate_mul_lintegral_sojourn`,
  `ProbabilityTheory.IsPoissonFIFOQueue.integrable_stationary_iff_integrable_sojourn`,
  `ProbabilityTheory.IsPoissonFIFOQueue.integral_stationary_eq_rate_mul_integral_sojourn`.
* `ProbabilityTheory.mm1IdleProb`, `ProbabilityTheory.mm1PoissonFIFOMeasure`,
  `ProbabilityTheory.mixedPoissonMeasure_map_smul_nnrealExpMeasure`,
  `ProbabilityTheory.isPoissonFIFOQueue_mm1`, `ProbabilityTheory.mm1_pgf_eq_laplace_sojourn`,
  `ProbabilityTheory.mm1_stationary_real_singleton_pos`,
  `ProbabilityTheory.mm1_integral_stationary_eq`,
  `ProbabilityTheory.coupledFirstArrival_pgf_ne_laplace`,
  `ProbabilityTheory.coupledFirstArrival_mean_little_law`.

## References

* Céline Comte, *Stochastic Non-Bipartite Matching Models and Order-Independent Loss Queues*,
  arXiv:2012.00851 (2020) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory
private lemma isProbMap {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → β} (hf : AEMeasurable f P) :
    IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-! ### 1. Mixed-Poisson PGF and Laplace–Stieltjes Bridge -/
section MixedPoissonBridge

/-- PGF of `mixedPoissonMeasure ρ` on `|z| ≤ 1` for a finite mixing measure `ρ`. -/
theorem pgf_mixedPoissonMeasure_of_abs_le_one (ρ : Measure ℝ≥0) [IsFiniteMeasure ρ] {z : ℝ}
    (hz : |z| ≤ 1) :
    pgf id (mixedPoissonMeasure ρ) z = mgf (fun x : ℝ≥0 ↦ (x : ℝ)) ρ (z - 1) := by
  have hint : Integrable (fun k : ℕ ↦ z ^ k) (ρ.bind poissonMeasure) :=
    mixedPoissonMeasure_def ρ ▸ integrable_pow_of_abs_le_one measurable_id.aemeasurable hz
  have hpoiss : ∀ x : ℝ≥0, (∫ k : ℕ, z ^ k ∂poissonMeasure x) = Real.exp ((x : ℝ) * (z - 1)) :=
    fun x ↦ by simpa only [pgf_def, id_eq] using pgf_poissonMeasure x z
  rw [pgf_def, mixedPoissonMeasure_def]; simp only [id_eq]
  rw [Measure.integral_bind (K := poissonMeasure) measurable_poissonMeasure.aemeasurable hint]
  simp_rw [hpoiss]; rw [mgf]; congr 1 with x; ring_nf

/-- PGF of `mixedPoissonMeasure (μT.map (lam • ·))` on `|z| ≤ 1` for finite `μT`. -/
theorem pgf_mixedPoissonMeasure_map_smul_of_abs_le_one (μT : Measure ℝ≥0) [IsFiniteMeasure μT]
    (lam : ℝ≥0) {z : ℝ} (hz : |z| ≤ 1) :
    pgf id (mixedPoissonMeasure (μT.map (lam • ·))) z =
      TauCeti.laplaceTransform μT ((lam : ℝ) * (1 - z)) := by
  have : IsFiniteMeasure (μT.map (lam • ·)) := Measure.isFiniteMeasure_map μT (lam • ·)
  rw [pgf_mixedPoissonMeasure_of_abs_le_one (μT.map (lam • ·)) hz,
    TauCeti.laplaceTransform_eq_mgf, mgf, mgf,
    integral_map (measurable_const_smul lam).aemeasurable (by fun_prop)]
  congr 1 with t; simp only [smul_eq_mul, NNReal.coe_mul]; ring_nf

/-- PGF-to-Laplace bridge for `mixedPoissonMeasure (μT.map (lam • ·))` on `z ∈ [0, 1]`. -/
theorem pgf_mixedPoissonMeasure_map_smul (μT : Measure ℝ≥0) [IsProbabilityMeasure μT]
    (lam : ℝ≥0) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    pgf id (mixedPoissonMeasure (μT.map (lam • ·))) z =
      TauCeti.laplaceTransform μT ((lam : ℝ) * (1 - z)) :=
  pgf_mixedPoissonMeasure_map_smul_of_abs_le_one μT lam (abs_le.mpr ⟨by linarith [hz.1], hz.2⟩)

/-- Laplace-inversion bridge for `mixedPoissonMeasure (μT.map (lam • ·))` on `u ∈ [0, lam]`. -/
theorem laplaceTransform_eq_pgf_mixedPoissonMeasure_map_smul (μT : Measure ℝ≥0)
    [IsProbabilityMeasure μT] {lam : ℝ≥0} (hlam : 0 < lam) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) (lam : ℝ)) :
    TauCeti.laplaceTransform μT u =
      pgf id (mixedPoissonMeasure (μT.map (lam • ·))) (1 - u / (lam : ℝ)) := by
  have hlam' : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  have hz : 1 - u / (lam : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [(div_le_one hlam').mpr hu.2], by linarith [div_nonneg hu.1 hlam'.le]⟩
  rw [pgf_mixedPoissonMeasure_map_smul μT lam hz]; congr 1; field_simp [hlam'.ne']; ring

/-- Lower-Lebesgue first moment of `mixedPoissonMeasure (μT.map (lam • ·))`. -/
theorem lintegral_mixedPoissonMeasure_map_smul (μT : Measure ℝ≥0) (lam : ℝ≥0) :
    ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂mixedPoissonMeasure (μT.map (lam • ·)) =
      (lam : ℝ≥0∞) * ∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ∂μT := by
  have hdesc := lintegral_descFactorial_mixedPoissonMeasure (μT.map (lam • ·)) 1
  simp only [Nat.descFactorial_one, pow_one] at hdesc
  rw [hdesc, lintegral_map (by fun_prop) (measurable_const_smul lam)]
  simp_rw [smul_eq_mul, ENNReal.coe_mul]; exact lintegral_const_mul (lam : ℝ≥0∞) (by fun_prop)

/-- Integrability equivalence for `mixedPoissonMeasure (μT.map (lam • ·))` when `0 < lam`. -/
theorem integrable_natCast_mixedPoissonMeasure_map_smul_iff {μT : Measure ℝ≥0} {lam : ℝ≥0}
    (hlam : 0 < lam) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (mixedPoissonMeasure (μT.map (lam • ·))) ↔
      Integrable (fun t : ℝ≥0 ↦ (t : ℝ)) μT := by
  have hlam' : (lam : ℝ) ≠ 0 := by exact_mod_cast hlam.ne'
  rw [integrable_natCast_mixedPoissonMeasure_iff,
    integrable_map_measure (by fun_prop) (measurable_const_smul lam).aemeasurable]
  change Integrable (fun t : ℝ≥0 ↦ ((lam • t : ℝ≥0) : ℝ)) μT ↔ _
  simp_rw [smul_eq_mul, NNReal.coe_mul]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hlam') (fun t : ℝ≥0 ↦ (t : ℝ))

/-- Bochner first moment of `mixedPoissonMeasure (μT.map (lam • ·))`. -/
theorem integral_natCast_mixedPoissonMeasure_map_smul (μT : Measure ℝ≥0) (lam : ℝ≥0) :
    ∫ k : ℕ, (k : ℝ) ∂mixedPoissonMeasure (μT.map (lam • ·)) =
      (lam : ℝ) * ∫ t : ℝ≥0, (t : ℝ) ∂μT := by
  rw [integral_natCast_mixedPoissonMeasure,
    integral_map (measurable_const_smul lam).aemeasurable (by fun_prop)]
  simp_rw [smul_eq_mul, NNReal.coe_mul]
  exact integral_const_mul (lam : ℝ) (fun t : ℝ≥0 ↦ (t : ℝ))

/-- Measure-level distributional Little's law from mixed-Poisson count law on `z ∈ [0, 1]`. -/
theorem distributional_little_law_of_hasLaw_mixedPoisson {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    {lam : ℝ≥0} {T : Ω → ℝ≥0} (hT : AEMeasurable T P) {X : Ω' → ℕ}
    (hX : HasLaw X (mixedPoissonMeasure ((P.map T).map (lam • ·))) P') {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    pgf X P' z = ∫ ω, Real.exp (-(lam : ℝ) * (1 - z) * (T ω : ℝ)) ∂P := by
  have : IsProbabilityMeasure (P.map T) := isProbMap hT
  rw [TauCeti.Probability.HasLaw.pgf_eq hX z, pgf_mixedPoissonMeasure_map_smul (P.map T) lam hz,
    TauCeti.laplaceTransform_apply, integral_map hT (by fun_prop)]; congr 1 with ω; ring_nf
end MixedPoissonBridge

/-! ### 2. Sample-Path Poisson-Arrival FIFO Queue Formulation (`IsPoissonFIFOQueue`) -/
section PoissonFIFOQueue

/-- Joint measurability of `(t, w) ↦ renewalCountNat (fun n u ↦ u n) t w`. -/
theorem measurable_uncurry_renewalCountNat :
    Measurable fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦ renewalCountNat (fun n w ↦ w n) p.1 p.2 := by
  let coord : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun n w ↦ w n
  have hcoord : ∀ n, Measurable (coord n) := fun n ↦ measurable_pi_apply n
  let S : Set (ℕ → ℝ≥0) := {w | Tendsto (fun n ↦ arrival coord n w) atTop atTop}
  have hS_eq : S = ⋂ k : ℕ, ⋃ n : ℕ, {w : ℕ → ℝ≥0 | (k : ℝ≥0) ≤ arrival coord n w} := by
    ext w; simp only [S, mem_ofPred_eq, mem_iInter, mem_iUnion]
    refine ⟨fun hw k ↦ ((tendsto_atTop.mp hw) (k : ℝ≥0)).exists, fun hw ↦ tendsto_atTop.mpr ?_⟩
    intro b; obtain ⟨k, hk⟩ := exists_nat_ge b; obtain ⟨n, hn⟩ := hw k
    exact eventually_atTop.mpr
      ⟨n, fun m hm ↦ hk.trans (hn.trans (monotone_arrival (T := coord) w hm))⟩
  have hS_meas : MeasurableSet S := hS_eq ▸ MeasurableSet.iInter fun k ↦
    MeasurableSet.iUnion fun n ↦ measurableSet_le measurable_const (measurable_arrival hcoord n)
  have hIci : ∀ k : ℕ,
      MeasurableSet {p : ℝ≥0 × (ℕ → ℝ≥0) | k ≤ renewalCountNat coord p.1 p.2} := fun k ↦ by
    cases k with
    | zero => simp
    | succ m =>
      have heq : {p : ℝ≥0 × (ℕ → ℝ≥0) | m + 1 ≤ renewalCountNat coord p.1 p.2} =
          (Prod.snd ⁻¹' S) ∩ {p | arrival coord (m + 1) p.2 ≤ p.1} := by
        ext p; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, S]
        by_cases hp : Tendsto (fun n ↦ arrival coord n p.2) atTop atTop
        · simp [hp, le_renewalCountNat_iff hp]
        · simp [hp]
      exact heq ▸ (measurable_snd hS_meas).inter
        (measurableSet_le ((measurable_arrival hcoord (m + 1)).comp measurable_snd)
          measurable_fst)
  refine measurable_to_countable' fun n ↦ ?_
  have hsingle : (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦ renewalCountNat coord p.1 p.2) ⁻¹' {n} =
      {p | n ≤ renewalCountNat coord p.1 p.2} \ {p | n + 1 ≤ renewalCountNat coord p.1 p.2} := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq, not_le]; omega
  exact hsingle ▸ (hIci n).diff (hIci (n + 1))

/-- Hypothesis bundle modeling Keilson and Servi's Poisson-arrival FIFO queue across
tagged-customer space `(Ω, P)` and stationary-count space `(Ω', P')`. -/
structure IsPoissonFIFOQueue {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (lam : ℝ≥0) (E : ℕ → Ω → ℝ≥0) (T : Ω → ℝ≥0) (D : Ω → ℕ) (P : Measure Ω)
    (X : Ω' → ℕ) (P' : Measure Ω') : Prop where
  /-- Strictly positive Poisson arrival rate. -/
  rate_pos : 0 < lam
  /-- Measurability of each post-arrival interarrival time `E n`. -/
  measurable_interarrival : ∀ n, Measurable (E n)
  /-- Mutual independence of the post-arrival interarrival sequence `E`. -/
  indep_interarrival : iIndepFun E P
  /-- Exponential marginal law of rate `lam` for each interarrival time `E n`. -/
  hasLaw_interarrival : ∀ n, HasLaw (fun ω ↦ (E n ω : ℝ)) (expMeasure lam) P
  /-- Measurability of the tagged customer's sojourn time `T`. -/
  measurable_sojourn : Measurable T
  /-- Almost-sure FIFO identity equating departures left behind `D` to arrivals during `T`. -/
  departure_eq_arrivals_during : D =ᵐ[P] fun ω ↦ renewalCountNat E (T ω) ω
  /-- Independence of the sojourn time `T` from the post-arrival interarrival sequence `E`. -/
  indep_sojourn_arrivals : IndepFun T (fun ω n ↦ E n ω) P
  /-- Ergodic equality between the departure-epoch count law and the stationary count law. -/
  hasLaw_departure_stationary : HasLaw D (P'.map X) P
  /-- Almost-everywhere measurability of the stationary count `X` under `P'`. -/
  aemeasurable_stationary : AEMeasurable X P'

namespace IsPoissonFIFOQueue

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {lam : ℝ≥0} {E : ℕ → Ω → ℝ≥0} {T : Ω → ℝ≥0} {D : Ω → ℕ} {P : Measure Ω}
  {X : Ω' → ℕ} {P' : Measure Ω'}

/-- The tagged-customer measure `P` in `IsPoissonFIFOQueue` is a probability measure. -/
theorem isProbabilityMeasure (h : IsPoissonFIFOQueue lam E T D P X P') :
    IsProbabilityMeasure P := h.indep_interarrival.isProbabilityMeasure

/-- The stationary-count measure `P'` in `IsPoissonFIFOQueue` is a probability measure. -/
theorem isProbabilityMeasure_stationary (h : IsPoissonFIFOQueue lam E T D P X P') :
    IsProbabilityMeasure P' := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  refine ⟨?_⟩; rw [← preimage_univ (f := X),
    ← Measure.map_apply_of_aemeasurable h.aemeasurable_stationary MeasurableSet.univ,
    ← h.hasLaw_departure_stationary.map_eq,
    Measure.map_apply_of_aemeasurable h.hasLaw_departure_stationary.aemeasurable
      MeasurableSet.univ]
  simp only [preimage_univ, measure_univ]

/-- In any `IsPoissonFIFOQueue`, `P'.map X = mixedPoissonMeasure ((P.map T).map (lam • ·))`. -/
theorem map_stationary_eq_mixedPoisson (h : IsPoissonFIFOQueue lam E T D P X P') :
    P'.map X = mixedPoissonMeasure ((P.map T).map (lam • ·)) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  let W : Ω → (ℕ → ℝ≥0) := fun ω n ↦ E n ω
  have hW_meas : Measurable W := Measurable.of_eval h.measurable_interarrival
  let F : ℝ≥0 × (ℕ → ℝ≥0) → ℕ := fun p ↦ renewalCountNat (fun n w ↦ w n) p.1 p.2
  have hF_meas : Measurable F := measurable_uncurry_renewalCountNat
  have : IsProbabilityMeasure (P.map T) := isProbMap h.measurable_sojourn.aemeasurable
  have : IsProbabilityMeasure (P.map W) := isProbMap hW_meas.aemeasurable
  have hprod : P.map (fun ω ↦ (T ω, W ω)) = (P.map T).prod (P.map W) :=
    (indepFun_iff_map_prod_eq_prod_map_map h.measurable_sojourn.aemeasurable
      hW_meas.aemeasurable).mp h.indep_sojourn_arrivals
  have hDF : D =ᵐ[P] fun ω ↦ F (T ω, W ω) := h.departure_eq_arrivals_during.trans
    (Filter.Eventually.of_forall fun ω ↦ renewalCountNat_comp (T := fun n w ↦ w n) W (T ω) ω)
  have hD_map : P'.map X = ((P.map T).prod (P.map W)).map F :=
    h.hasLaw_departure_stationary.map_eq.symm.trans <| (Measure.map_congr hDF).trans <|
      (Measure.map_map hF_meas (h.measurable_sojourn.prodMk hW_meas)).symm.trans (by rw [hprod])
  have hpoiss_k : ∀ k : ℕ, Measurable fun a : ℝ≥0 ↦ poissonMeasure a {k} := fun k ↦
    (Measure.measurable_coe (measurableSet_singleton k)).comp measurable_poissonMeasure
  rw [hD_map]; refine Measure.ext_iff_singleton.mpr fun k ↦ ?_
  rw [Measure.map_apply hF_meas (measurableSet_singleton k),
    Measure.prod_apply (hF_meas (measurableSet_singleton k)), mixedPoissonMeasure_def,
    Measure.bind_apply (measurableSet_singleton k) measurable_poissonMeasure.aemeasurable,
    lintegral_map (hpoiss_k k) (measurable_const_smul lam)]
  refine lintegral_congr fun t ↦ ?_
  have hFt : Measurable fun w : ℕ → ℝ≥0 ↦ F (t, w) :=
    hF_meas.comp (measurable_const.prodMk measurable_id)
  have hpre : Prod.mk t ⁻¹' (F ⁻¹' {k}) = (fun w : ℕ → ℝ≥0 ↦ F (t, w)) ⁻¹' {k} := rfl
  rw [hpre, Measure.map_apply hW_meas (hFt (measurableSet_singleton k))]
  have hlaw_t := hasLaw_renewalCountNat_poissonMeasure
    h.indep_interarrival h.hasLaw_interarrival t
  have hcomp_t : ((fun w : ℕ → ℝ≥0 ↦ F (t, w)) ∘ W) = renewalCountNat E t := by
    ext ω; exact (renewalCountNat_comp (T := fun n w ↦ w n) W t ω).symm
  rw [← preimage_comp, hcomp_t,
    ← Measure.map_apply (measurable_renewalCountNat h.measurable_interarrival t)
      (measurableSet_singleton k), hlaw_t.map_eq, smul_eq_mul]

/-- In any `IsPoissonFIFOQueue`, `HasLaw X (mixedPoissonMeasure ((P.map T).map (lam • ·))) P'`. -/
theorem hasLaw_stationary_mixedPoisson (h : IsPoissonFIFOQueue lam E T D P X P') :
    HasLaw X (mixedPoissonMeasure ((P.map T).map (lam • ·))) P' :=
  ⟨h.aemeasurable_stationary, h.map_stationary_eq_mixedPoisson⟩

/-- Keilson–Servi distributional form of Little's law on `z ∈ [0, 1]`. -/
theorem pgf_eq_laplace_sojourn (h : IsPoissonFIFOQueue lam E T D P X P') {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    pgf X P' z = ∫ ω, Real.exp (-(lam : ℝ) * (1 - z) * (T ω : ℝ)) ∂P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  exact distributional_little_law_of_hasLaw_mixedPoisson h.measurable_sojourn.aemeasurable
    h.hasLaw_stationary_mixedPoisson hz

/-- Laplace-inversion form of Keilson–Servi's distributional Little's law on `u ∈ [0, lam]`. -/
theorem laplace_sojourn_eq_pgf (h : IsPoissonFIFOQueue lam E T D P X P') {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) (lam : ℝ)) :
    ∫ ω, Real.exp (-u * (T ω : ℝ)) ∂P = pgf X P' (1 - u / (lam : ℝ)) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map T) := isProbMap h.measurable_sojourn.aemeasurable
  rw [TauCeti.Probability.HasLaw.pgf_eq h.hasLaw_stationary_mixedPoisson,
    ← laplaceTransform_eq_pgf_mixedPoissonMeasure_map_smul (P.map T) h.rate_pos hu,
    TauCeti.laplaceTransform_apply, integral_map h.measurable_sojourn.aemeasurable (by fun_prop)]
  congr 1 with ω; ring_nf

/-- Lower-Lebesgue classical Little's law: `∫⁻ ω', X ω' ∂P' = lam * ∫⁻ ω, T ω ∂P`. -/
theorem lintegral_stationary_eq_rate_mul_lintegral_sojourn
    (h : IsPoissonFIFOQueue lam E T D P X P') :
    ∫⁻ ω', (X ω' : ℝ≥0∞) ∂P' = (lam : ℝ≥0∞) * ∫⁻ ω, (T ω : ℝ≥0∞) ∂P := by
  rw [show ∫⁻ ω', (X ω' : ℝ≥0∞) ∂P' =
      ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂mixedPoissonMeasure ((P.map T).map (lam • ·)) by
        rw [← h.map_stationary_eq_mixedPoisson, lintegral_map' (by fun_prop)
          h.aemeasurable_stationary],
    lintegral_mixedPoissonMeasure_map_smul,
    lintegral_map' (by fun_prop) h.measurable_sojourn.aemeasurable]

/-- In any `IsPoissonFIFOQueue`, `X` is integrable under `P'` iff `T` is integrable under `P`. -/
theorem integrable_stationary_iff_integrable_sojourn
    (h : IsPoissonFIFOQueue lam E T D P X P') :
    Integrable (fun ω' ↦ (X ω' : ℝ)) P' ↔ Integrable (fun ω ↦ (T ω : ℝ)) P := by
  have hX : Integrable (fun ω' ↦ (X ω' : ℝ)) P' ↔
      Integrable (fun k : ℕ ↦ (k : ℝ)) (mixedPoissonMeasure ((P.map T).map (lam • ·))) := by
    rw [← h.map_stationary_eq_mixedPoisson,
      integrable_map_measure (by fun_prop) h.aemeasurable_stationary]; rfl
  have hT : Integrable (fun t : ℝ≥0 ↦ (t : ℝ)) (P.map T) ↔ Integrable (fun ω ↦ (T ω : ℝ)) P := by
    rw [integrable_map_measure (by fun_prop) h.measurable_sojourn.aemeasurable]; rfl
  exact hX.trans ((integrable_natCast_mixedPoissonMeasure_map_smul_iff h.rate_pos).trans hT)

/-- Classical Little's law (`E[X] = λ E[T]`) deduced from Keilson–Servi's mixed-Poisson law. -/
theorem integral_stationary_eq_rate_mul_integral_sojourn
    (h : IsPoissonFIFOQueue lam E T D P X P') :
    ∫ ω', (X ω' : ℝ) ∂P' = (lam : ℝ) * ∫ ω, (T ω : ℝ) ∂P := by
  rw [show ∫ ω', (X ω' : ℝ) ∂P' =
      ∫ k : ℕ, (k : ℝ) ∂mixedPoissonMeasure ((P.map T).map (lam • ·)) by
        rw [← h.map_stationary_eq_mixedPoisson,
          integral_map h.aemeasurable_stationary (by fun_prop)],
    integral_natCast_mixedPoissonMeasure_map_smul,
    integral_map h.measurable_sojourn.aemeasurable (by fun_prop)]
end IsPoissonFIFOQueue
end PoissonFIFOQueue

/-! ### 3. Concrete M/M/1 Instantiation and Independence Sharpness -/
section MM1AndSharpness

private lemma map_coe_nnrealExpMeasure (r : ℝ) :
    (nnrealExpMeasure r).map ((↑) : ℝ≥0 → ℝ) = expMeasure r := by
  rw [nnrealExpMeasure_def, Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  have hae : (((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal) =ᵐ[expMeasure r] id := by
    filter_upwards [ae_pos_expMeasure r] with x hx; exact Real.coe_toNNReal x hx.le
  rw [Measure.map_congr hae, Measure.map_id]

private lemma hasLaw_eval_infinitePi_nnrealExp {lam : ℝ≥0} (hlam : 0 < lam) (n : ℕ) :
    HasLaw (fun ω : ℕ → ℝ≥0 ↦ (ω n : ℝ)) (expMeasure (lam : ℝ))
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (lam : ℝ)) := by
  have : IsProbabilityMeasure (nnrealExpMeasure (lam : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure (by exact_mod_cast hlam)
  refine ⟨(measurable_coe_nnreal_real.comp (measurable_pi_apply n)).aemeasurable, ?_⟩
  have hcomp : (fun ω : ℕ → ℝ≥0 ↦ (ω n : ℝ)) = ((↑) : ℝ≥0 → ℝ) ∘ (fun ω ↦ ω n) := rfl
  rw [hcomp, ← Measure.map_map measurable_coe_nnreal_real (measurable_pi_apply n),
    Measure.infinitePi_map_eval, map_coe_nnrealExpMeasure]

/-- Idle probability `1 - lam / mu ∈ [0, 1]` of a stable M/M/1 queue (`lam ≤ mu`). -/
def mm1IdleProb (lam mu : ℝ≥0) (h : lam ≤ mu) : unitInterval :=
  ⟨1 - (lam : ℝ) / (mu : ℝ), by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ mu) with hmu0 | hmu
    · have hmu_eq : mu = 0 := hmu0.symm; simp [nonpos_iff_eq_zero.mp (hmu_eq ▸ h), hmu_eq]
    · have hmu' : (0 : ℝ) < (mu : ℝ) := by exact_mod_cast hmu
      have hle' : (lam : ℝ) ≤ (mu : ℝ) := by exact_mod_cast h
      exact ⟨by linarith [(div_le_one hmu').mpr hle'],
        by linarith [div_nonneg lam.coe_nonneg hmu'.le]⟩⟩

/-- Real coercion of `mm1IdleProb`. -/
@[simp, grind =]
theorem coe_mm1IdleProb (lam mu : ℝ≥0) (h : lam ≤ mu) :
    ((mm1IdleProb lam mu h : unitInterval) : ℝ) = 1 - (lam : ℝ) / (mu : ℝ) := by rfl

private lemma mm1IdleProb_ne_zero {lam mu : ℝ≥0} (hlam : 0 < lam) (hlam_mu : lam < mu) :
    mm1IdleProb lam mu hlam_mu.le ≠ 0 := fun hp ↦ by
  have hmu' : (0 : ℝ) < (mu : ℝ) := by exact_mod_cast hlam.trans hlam_mu
  have hlt' : (lam : ℝ) < (mu : ℝ) := by exact_mod_cast hlam_mu
  have hp' : ((mm1IdleProb lam mu hlam_mu.le : unitInterval) : ℝ) = 0 := by rw [hp]; rfl
  rw [coe_mm1IdleProb] at hp'; linarith [(div_lt_one hmu').mpr hlt']

/-- Rate-`lam` Poisson mixture over `Exp(mu - lam)` equals `geometricMeasure (1 - lam / mu)`. -/
theorem mixedPoissonMeasure_map_smul_nnrealExpMeasure {lam mu : ℝ≥0} (hlam : 0 < lam)
    (hlam_mu : lam < mu) :
    mixedPoissonMeasure ((nnrealExpMeasure ((mu : ℝ) - (lam : ℝ))).map (lam • ·)) =
      geometricMeasure (mm1IdleProb lam mu hlam_mu.le) := by
  have hlam' : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  have hlt' : (lam : ℝ) < (mu : ℝ) := by exact_mod_cast hlam_mu
  have hmu' : (0 : ℝ) < (mu : ℝ) := hlam'.trans hlt'
  have hsub : 0 < (mu : ℝ) - (lam : ℝ) := sub_pos.mpr hlt'
  have hrho_pos : 0 < (lam : ℝ) / (mu : ℝ) := div_pos hlam' hmu'
  have hrho_lt : (lam : ℝ) / (mu : ℝ) < 1 := (div_lt_one hmu').mpr hlt'
  have : IsProbabilityMeasure (nnrealExpMeasure ((mu : ℝ) - (lam : ℝ))) :=
    isProbabilityMeasure_nnrealExpMeasure hsub
  have : IsProbabilityMeasure ((nnrealExpMeasure ((mu : ℝ) - (lam : ℝ))).map (lam • ·)) :=
    isProbMap (measurable_const_smul lam).aemeasurable
  refine measure_eq_of_pgf_eqOn fun z hz ↦ ?_
  have hz_abs : |z| ≤ 1 := abs_le.mpr ⟨hz.1.le, hz.2.le⟩
  have hprod_lt : |(1 - (mm1IdleProb lam mu hlam_mu.le : ℝ)) * z| < 1 := by
    simp only [coe_mm1IdleProb, sub_sub_cancel]; rw [abs_mul, abs_of_pos hrho_pos]
    nlinarith [abs_lt.mpr hz, abs_nonneg z]
  rw [pgf_mixedPoissonMeasure_map_smul_of_abs_le_one _ lam hz_abs,
    TauCeti.laplaceTransform_nnrealExpMeasure hsub (by nlinarith [hz.2]),
    pgf_geometricMeasure (mm1IdleProb_ne_zero hlam hlam_mu) hprod_lt]
  simp only [coe_mm1IdleProb, sub_sub_cancel]
  have hden1 : (mu : ℝ) - (lam : ℝ) + (lam : ℝ) * (1 - z) ≠ 0 := by nlinarith [hz.2]
  have hden2 : 1 - (lam : ℝ) / (mu : ℝ) * z ≠ 0 := by
    simp only [coe_mm1IdleProb, sub_sub_cancel] at hprod_lt; linarith [(abs_lt.mp hprod_lt).2]
  rw [div_eq_div_iff hden1 hden2]; field_simp [hmu'.ne']; ring

/-- Product measure coupling M/M/1 sojourn `Exp(mu - lam)` and i.i.d. `Exp(lam)` arrivals. -/
def mm1PoissonFIFOMeasure (lam mu : ℝ≥0) : Measure (ℝ≥0 × (ℕ → ℝ≥0)) :=
  (nnrealExpMeasure ((mu : ℝ) - (lam : ℝ))).prod
    (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (lam : ℝ))

/-- Definitional unfolding of `mm1PoissonFIFOMeasure`. -/
theorem mm1PoissonFIFOMeasure_def (lam mu : ℝ≥0) :
    mm1PoissonFIFOMeasure lam mu = (nnrealExpMeasure ((mu : ℝ) - (lam : ℝ))).prod
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (lam : ℝ)) := by rfl

/-- For `0 < lam < mu`, `mm1PoissonFIFOMeasure lam mu` is a probability measure. -/
theorem isProbabilityMeasure_mm1PoissonFIFOMeasure {lam mu : ℝ≥0} (hlam : 0 < lam)
    (hlam_mu : lam < mu) : IsProbabilityMeasure (mm1PoissonFIFOMeasure lam mu) := by
  have : IsProbabilityMeasure (nnrealExpMeasure ((mu : ℝ) - (lam : ℝ))) :=
    isProbabilityMeasure_nnrealExpMeasure (sub_pos.mpr (by exact_mod_cast hlam_mu))
  have : IsProbabilityMeasure (nnrealExpMeasure (lam : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure (by exact_mod_cast hlam)
  rw [mm1PoissonFIFOMeasure_def]; infer_instance

private lemma map_fst_mm1 {lam mu : ℝ≥0} (hlam : 0 < lam) (hlam_mu : lam < mu) :
    (mm1PoissonFIFOMeasure lam mu).map Prod.fst = nnrealExpMeasure ((mu : ℝ) - (lam : ℝ)) := by
  have : IsProbabilityMeasure (nnrealExpMeasure ((mu : ℝ) - (lam : ℝ))) :=
    isProbabilityMeasure_nnrealExpMeasure (sub_pos.mpr (by exact_mod_cast hlam_mu))
  have : IsProbabilityMeasure (nnrealExpMeasure (lam : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure (by exact_mod_cast hlam)
  rw [mm1PoissonFIFOMeasure_def]; exact (measurePreserving_fst (ν := _)).map_eq

/-- Concrete M/M/1 instantiation of `IsPoissonFIFOQueue` (`0 < lam < mu`). -/
theorem isPoissonFIFOQueue_mm1 {lam mu : ℝ≥0} (hlam : 0 < lam) (hlam_mu : lam < mu) :
    IsPoissonFIFOQueue lam (fun n ω ↦ ω.2 n) Prod.fst
      (fun ω ↦ renewalCountNat (fun n u ↦ u.2 n) ω.1 ω) (mm1PoissonFIFOMeasure lam mu)
      id (geometricMeasure (mm1IdleProb lam mu hlam_mu.le)) := by
  let μ₁ := nnrealExpMeasure ((mu : ℝ) - (lam : ℝ))
  let ν := nnrealExpMeasure (lam : ℝ)
  let μ₂ := Measure.infinitePi fun _ : ℕ ↦ ν
  have : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_nnrealExpMeasure (sub_pos.mpr (by exact_mod_cast hlam_mu))
  have : IsProbabilityMeasure ν := isProbabilityMeasure_nnrealExpMeasure (by exact_mod_cast hlam)
  have : IsProbabilityMeasure μ₂ := inferInstance
  let E : ℕ → ℝ≥0 × (ℕ → ℝ≥0) → ℝ≥0 := fun n ω ↦ ω.2 n
  let D : ℝ≥0 × (ℕ → ℝ≥0) → ℕ := fun ω ↦ renewalCountNat E ω.1 ω
  have hE_meas : ∀ n, Measurable (E n) := fun n ↦ (measurable_pi_apply n).comp measurable_snd
  have hD_eq : D = fun ω : ℝ≥0 × (ℕ → ℝ≥0) ↦ renewalCountNat (fun n w ↦ w n) ω.1 ω.2 := by
    ext ω; exact renewalCountNat_comp (T := fun n w ↦ w n) Prod.snd ω.1 ω
  have hD_meas : Measurable D :=
    hD_eq ▸ measurable_uncurry_renewalCountNat.comp (measurable_fst.prodMk measurable_snd)
  have hmap_snd : (μ₁.prod μ₂).map Prod.snd = μ₂ := (measurePreserving_snd (μ := μ₁)).map_eq
  have hmap_fst : (μ₁.prod μ₂).map Prod.fst = μ₁ := (measurePreserving_fst (ν := μ₂)).map_eq
  have hmap_En : ∀ n, (μ₁.prod μ₂).map (E n) = ν := fun n ↦ by
    have hcomp : E n = (fun w : ℕ → ℝ≥0 ↦ w n) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply n) measurable_snd, hmap_snd,
      Measure.infinitePi_map_eval]
  have hindep_E : iIndepFun E (μ₁.prod μ₂) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hE_meas]
    change (μ₁.prod μ₂).map Prod.snd = Measure.infinitePi fun i ↦ (μ₁.prod μ₂).map (E i)
    simp_rw [hmap_snd, hmap_En, μ₂]
  have hlaw_E : ∀ n, HasLaw (fun ω ↦ (E n ω : ℝ)) (expMeasure (lam : ℝ)) (μ₁.prod μ₂) :=
    fun n ↦ ⟨(measurable_coe_nnreal_real.comp (hE_meas n)).aemeasurable, by
      have hcomp : (fun ω : ℝ≥0 × (ℕ → ℝ≥0) ↦ (E n ω : ℝ)) = ((↑) : ℝ≥0 → ℝ) ∘ E n := rfl
      rw [hcomp, ← Measure.map_map measurable_coe_nnreal_real (hE_meas n), hmap_En,
        map_coe_nnrealExpMeasure]⟩
  have hindep_TE : IndepFun Prod.fst (fun ω : ℝ≥0 × (ℕ → ℝ≥0) ↦ fun n ↦ E n ω) (μ₁.prod μ₂) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    change (μ₁.prod μ₂).map id = ((μ₁.prod μ₂).map Prod.fst).prod ((μ₁.prod μ₂).map Prod.snd)
    rw [Measure.map_id, hmap_fst, hmap_snd]
  have hself : IsPoissonFIFOQueue lam E Prod.fst D (μ₁.prod μ₂) D (μ₁.prod μ₂) :=
    ⟨hlam, hE_meas, hindep_E, hlaw_E, measurable_fst, EventuallyEq.rfl, hindep_TE,
      ⟨hD_meas.aemeasurable, rfl⟩, hD_meas.aemeasurable⟩
  have hD_law : HasLaw D ((geometricMeasure (mm1IdleProb lam mu hlam_mu.le)).map id)
      (μ₁.prod μ₂) := ⟨hD_meas.aemeasurable, by
    rw [Measure.map_id, hself.map_stationary_eq_mixedPoisson, hmap_fst,
      mixedPoissonMeasure_map_smul_nnrealExpMeasure hlam hlam_mu]⟩
  rw [mm1PoissonFIFOMeasure_def]
  exact ⟨hlam, hE_meas, hindep_E, hlaw_E, measurable_fst, EventuallyEq.rfl, hindep_TE, hD_law,
    measurable_id.aemeasurable⟩

/-- Every count `k : ℕ` has positive stationary mass under the M/M/1 queue (`0 < lam < mu`). -/
theorem mm1_stationary_real_singleton_pos {lam mu : ℝ≥0} (hlam : 0 < lam) (hlam_mu : lam < mu)
    (k : ℕ) : 0 < (geometricMeasure (mm1IdleProb lam mu hlam_mu.le)).real {k} := by
  have hlam' : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  have hmu' : (0 : ℝ) < (mu : ℝ) := by exact_mod_cast hlam.trans hlam_mu
  have hp0 := mm1IdleProb_ne_zero hlam hlam_mu
  have hp1 : mm1IdleProb lam mu hlam_mu.le ≠ 1 := fun hp ↦ by
    have hp' : ((mm1IdleProb lam mu hlam_mu.le : unitInterval) : ℝ) = 1 := by rw [hp]; rfl
    rw [coe_mm1IdleProb] at hp'; linarith [div_pos hlam' hmu']
  have hpos := geometricMeasure_pos hp0 hp1 k
  rw [measureReal_def, geometricMeasure_singleton hp0 k, ENNReal.toReal_ofReal hpos.le]
  exact hpos

/-- Specialization of Keilson–Servi's distributional Little's law to the M/M/1 queue. -/
theorem mm1_pgf_eq_laplace_sojourn {lam mu : ℝ≥0} (hlam : 0 < lam) (hlam_mu : lam < mu)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    pgf id (geometricMeasure (mm1IdleProb lam mu hlam_mu.le)) z =
      (1 - (lam : ℝ) / (mu : ℝ)) / (1 - ((lam : ℝ) / (mu : ℝ)) * z) := by
  have hlam' : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  have hlt' : (lam : ℝ) < (mu : ℝ) := by exact_mod_cast hlam_mu
  have hmu' : (0 : ℝ) < (mu : ℝ) := hlam'.trans hlt'
  have hsub : 0 < (mu : ℝ) - (lam : ℝ) := sub_pos.mpr hlt'
  rw [(isPoissonFIFOQueue_mm1 hlam hlam_mu).pgf_eq_laplace_sojourn hz]
  have hint_eq :
      (∫ ω, Real.exp (-(lam : ℝ) * (1 - z) * (ω.1 : ℝ)) ∂mm1PoissonFIFOMeasure lam mu) =
        TauCeti.laplaceTransform (nnrealExpMeasure ((mu : ℝ) - (lam : ℝ)))
          ((lam : ℝ) * (1 - z)) := by
    rw [TauCeti.laplaceTransform_apply, ← map_fst_mm1 hlam hlam_mu,
      integral_map measurable_fst.aemeasurable (by fun_prop)]; congr 1 with ω; ring_nf
  rw [hint_eq, TauCeti.laplaceTransform_nnrealExpMeasure hsub (by nlinarith [hz.2])]
  have hden1 : (mu : ℝ) - (lam : ℝ) + (lam : ℝ) * (1 - z) ≠ 0 := by nlinarith [hz.2]
  have hden2 : 1 - (lam : ℝ) / (mu : ℝ) * z ≠ 0 := by
    nlinarith [hz.1, hz.2, div_pos hlam' hmu', (div_lt_one hmu').mpr hlt']
  rw [div_eq_div_iff hden1 hden2]; field_simp [hmu'.ne']; ring

/-- Specialization of classical Little's law to the M/M/1 queue (`lam / (mu - lam)`). -/
theorem mm1_integral_stationary_eq {lam mu : ℝ≥0} (hlam : 0 < lam) (hlam_mu : lam < mu) :
    ∫ k : ℕ, (k : ℝ) ∂geometricMeasure (mm1IdleProb lam mu hlam_mu.le) =
      (lam : ℝ) / ((mu : ℝ) - (lam : ℝ)) := by
  have hsub : 0 < (mu : ℝ) - (lam : ℝ) := sub_pos.mpr (by exact_mod_cast hlam_mu)
  have hint :=
    (isPoissonFIFOQueue_mm1 hlam hlam_mu).integral_stationary_eq_rate_mul_integral_sojourn
  simp only [id_eq] at hint; rw [hint]
  have hlaw_fst : HasLaw (fun ω : ℝ≥0 × (ℕ → ℝ≥0) ↦ (ω.1 : ℝ))
      (expMeasure ((mu : ℝ) - (lam : ℝ))) (mm1PoissonFIFOMeasure lam mu) :=
    ⟨(measurable_coe_nnreal_real.comp measurable_fst).aemeasurable, by
      have hcomp : (fun ω : ℝ≥0 × (ℕ → ℝ≥0) ↦ (ω.1 : ℝ)) = ((↑) : ℝ≥0 → ℝ) ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map measurable_coe_nnreal_real measurable_fst,
        map_fst_mm1 hlam hlam_mu, map_coe_nnrealExpMeasure]⟩
  rw [hlaw_fst.integral_eq, integral_id_expMeasure hsub, ← div_eq_mul_inv]

private lemma ae_renewalCountNat_coupledFirstArrival {lam : ℝ≥0} (hlam : 0 < lam) :
    (fun ω : ℕ → ℝ≥0 ↦ renewalCountNat (fun n u ↦ u n) (ω 0) ω) =ᵐ[
      Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (lam : ℝ)] fun _ ↦ 1 := by
  have : IsProbabilityMeasure (nnrealExpMeasure (lam : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure (by exact_mod_cast hlam)
  have hindep := iIndepFun_eval_infinitePi fun _ : ℕ ↦ nnrealExpMeasure (lam : ℝ)
  have hlaw := hasLaw_eval_infinitePi_nnrealExp hlam
  filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw,
    ae_pos_of_hasLaw_expMeasure (hlaw 1)] with ω hω hpos1
  have hpos1' : 0 < ω 1 := by exact_mod_cast hpos1
  rw [renewalCountNat_eq_iff hω]; simp [arrival_succ, arrival_zero, hpos1']

/-- Sharpness of independence in Keilson–Servi's distributional Little's law: coupling `T ω = ω 0`
gives `pgf D P z = z ≠ 1 / (2 - z) = ∫ exp (-lam * (1 - z) * T)` at every `z ∈ [0, 1)`. -/
theorem coupledFirstArrival_pgf_ne_laplace {lam : ℝ≥0} (hlam : 0 < lam) {z : ℝ}
    (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    let P := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (lam : ℝ)
    let D : (ℕ → ℝ≥0) → ℕ := fun ω ↦ renewalCountNat (fun n u ↦ u n) (ω 0) ω
    pgf D P z = z ∧ (∫ ω, Real.exp (-(lam : ℝ) * (1 - z) * (ω 0 : ℝ)) ∂P) = 1 / (2 - z) ∧
      pgf D P z ≠ ∫ ω, Real.exp (-(lam : ℝ) * (1 - z) * (ω 0 : ℝ)) ∂P := by
  intro P D; have hlam' : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  have : IsProbabilityMeasure (nnrealExpMeasure (lam : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure hlam'
  have : IsProbabilityMeasure P := inferInstance
  have hpgf : pgf D P z = z := by
    rw [congrFun (pgf_congr_ae (ae_renewalCountNat_coupledFirstArrival hlam)) z, pgf_const]; simp
  have hlaw0 := hasLaw_eval_infinitePi_nnrealExp hlam 0
  have hlap : (∫ ω, Real.exp (-(lam : ℝ) * (1 - z) * (ω 0 : ℝ)) ∂P) = 1 / (2 - z) := by
    have hmgf : (∫ ω, Real.exp (-(lam : ℝ) * (1 - z) * (ω 0 : ℝ)) ∂P) =
        mgf id (expMeasure (lam : ℝ)) (-(lam : ℝ) * (1 - z)) := by
      rw [mgf, ← hlaw0.map_eq, integral_map hlaw0.aemeasurable (by fun_prop)]; rfl
    rw [hmgf, mgf_id_expMeasure hlam' (by nlinarith [hz.2]),
      div_eq_div_iff (by nlinarith [hz.2]) (by linarith [hz.2])]; ring
  refine ⟨hpgf, hlap, ?_⟩; rw [hpgf, hlap]; intro heq
  have hmul : z * (2 - z) = 1 := (eq_div_iff (by linarith [hz.2] : 2 - z ≠ 0)).mp heq
  linarith [sq_eq_zero_iff.mp (by linarith : (1 - z) ^ 2 = 0), hz.2]

/-- In the coupled-arrival counterexample `T ω = ω 0`, classical first-moment Little's law
`∫ D ∂P = lam * ∫ T ∂P` still holds (both sides equal `1`). -/
theorem coupledFirstArrival_mean_little_law {lam : ℝ≥0} (hlam : 0 < lam) :
    let P := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (lam : ℝ)
    let D : (ℕ → ℝ≥0) → ℕ := fun ω ↦ renewalCountNat (fun n u ↦ u n) (ω 0) ω
    ∫ ω, (D ω : ℝ) ∂P = (lam : ℝ) * ∫ ω, (ω 0 : ℝ) ∂P := by
  intro P D; have hlam' : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  have : IsProbabilityMeasure (nnrealExpMeasure (lam : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure hlam'
  have : IsProbabilityMeasure P := inferInstance
  have hae : (fun ω ↦ (D ω : ℝ)) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_renewalCountNat_coupledFirstArrival hlam] with ω hω; simp [D, hω]
  have hD : ∫ ω, (D ω : ℝ) ∂P = 1 := by rw [integral_congr_ae hae]; simp
  rw [hD, (hasLaw_eval_infinitePi_nnrealExp hlam 0).integral_eq, integral_id_expMeasure hlam',
    mul_inv_cancel₀ hlam'.ne']
end MM1AndSharpness
end ProbabilityTheory
